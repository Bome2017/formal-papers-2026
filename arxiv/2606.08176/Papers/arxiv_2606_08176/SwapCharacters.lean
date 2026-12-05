module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Misselbeck-Wessel, Iosif Petrakis,
   "Constructive Stone representations for separated swap and Boolean algebras",
   arXiv:2606.08176, https://arxiv.org/abs/2606.08176. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2606_08176.SwapAlgebras
import Mathlib.Data.Nat.Squarefree

/-!
# Swap Characters and Separated Swap Algebras

Section 7 of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone representations
for separated swap and Boolean algebras* (`arXiv:2606.08176`), formalized under standard Lean
axioms.

## Main declarations

- `IsFieldOfElems`, `IsFieldOfElemsI`: fields of elements in swap algebras of type `(II)` and
  type `(I)`, closure under `0`, `∧`, `1_-`, `0_-`, intersections, and collapse to the whole
  algebra in swap algebras of type `(I)` and setoid Boolean algebras.
- `WeakPartSwapHom`, `PartSwapHom`, `TotalSwapHom`, `SwapChar`, `swapCharSetExtIneq`, `SwapCharI`:
  partial, strongly extensional partial, and total swap homomorphisms, swap characters `Â` with
  their induced `SetExtIneq` structure, and swap characters for type-`(I)` swap algebras.
- `complSetEvalDom`, `pointedSwapChar`: evaluation fields `ℰ^)( (X, x₀)` and pointed swap
  characters `x̂₀` on the type-`(II)` swap algebra of complemented subsets `ℰ^)( (X)`.
- `SwapAlgebraII.IsPhiSeparated`, `SwapAlgebraII.IsSeparated`, `complSetSwapAlgebraII_isSeparated`,
  `divisorSwapAlgebraI_isSeparated_of_squarefree`: separation by partial Boolean duals and swap
  characters, separation of `ℰ^)( (X)` via pointed swap characters, counterexample to value-only
  separation, and prime-character separation of `D_m` for squarefree `m > 1`.
- `PartSwapHom.id`, `PartSwapHom.comp`, `PartSwapHomHom`, `instCategorySwapAlgebraII`: identity
  and composition of partial swap homomorphisms and the category `(SwapAlg_II, PartSwapHom)`.

## Source correspondence

- Section 7: `\label{def: partialshomo}`,
  `\label{prp: compswap}`.

## Formalization Notes

In the footnote accompanying `\label{def: sep}` (`arXiv:2606.08176`), the unique swap character
on `D_{p^2} = {1, p, p^2}` is described as defined on `{1, p}` rather than `{1, p^2}` (after
correctly listing `{1, p^2}` and `D_{p^2}` as the two fields of elements). Because `-p = p` in
`D_{p^2}`, no swap character can contain `p` in its domain
(`SwapCharI.not_mem_dom_of_eqv_compl_self`), whereas `{1, p^2}` carries the unique swap character
mapping `1 ↦ 0` and `p^2 ↦ 1`.
-/

@[expose] public section
namespace Papers.arxiv_2606_08176
universe u v w

/-! ### Fields of elements in swap algebras -/

/-- A field of elements in a swap algebra `A` of type `(II)` is an extensional subset `F` of `A`
containing `1`, closed under `-`, and satisfying `a ∨ b ∈ F ↔ a ∈ F ∧ b ∈ F`. -/
def IsFieldOfElems (A : SwapAlgebraII.{u}) (F : ExtSet A.toBSet) : Prop :=
  A.one ∈ F ∧ (∀ ⦃a : A⦄, a ∈ F → A.compl a ∈ F) ∧ (∀ ⦃a b : A⦄, A.sup a b ∈ F ↔ a ∈ F ∧ b ∈ F)

section FieldOfElemsAPI
variable {A : SwapAlgebraII.{u}} {F G : ExtSet A.toBSet}
/-- Every field of elements contains the global unit `1`. -/
theorem IsFieldOfElems.one_mem (hF : IsFieldOfElems A F) : A.one ∈ F := hF.1
/-- Every field of elements is closed under swap complement `-a`. -/
theorem IsFieldOfElems.compl_mem (hF : IsFieldOfElems A F) {a : A} (ha : a ∈ F) :
    A.compl a ∈ F := hF.2.1 ha
/-- Membership of `-a` in a field of elements `F` is equivalent to membership of `a`. -/
theorem IsFieldOfElems.compl_mem_iff (hF : IsFieldOfElems A F) {a : A} :
    A.compl a ∈ F ↔ a ∈ F :=
  ⟨fun hca ↦ F.mem_of_eqv (A.compl_compl a) (hF.compl_mem hca), fun ha ↦ hF.compl_mem ha⟩
/-- Join characterization `a ∨ b ∈ F ↔ a ∈ F ∧ b ∈ F` for a field of elements `F`. -/
theorem IsFieldOfElems.sup_mem_iff (hF : IsFieldOfElems A F) {a b : A} :
    A.sup a b ∈ F ↔ a ∈ F ∧ b ∈ F := @hF.2.2 a b
/-- Closure of a field of elements `F` under binary join `∨`. -/
theorem IsFieldOfElems.sup_mem (hF : IsFieldOfElems A F) {a b : A} (ha : a ∈ F) (hb : b ∈ F) :
    A.sup a b ∈ F := hF.sup_mem_iff.mpr ⟨ha, hb⟩
/-- Every field of elements contains the global zero `0`. -/
theorem IsFieldOfElems.zero_mem (hF : IsFieldOfElems A F) : A.zero ∈ F :=
  F.mem_of_eqv A.compl_one (hF.compl_mem hF.one_mem)
/-- Meet characterization `a ∧ b ∈ F ↔ a ∈ F ∧ b ∈ F` for a field of elements `F`. -/
theorem IsFieldOfElems.inf_mem_iff (hF : IsFieldOfElems A F) {a b : A} :
    A.inf a b ∈ F ↔ a ∈ F ∧ b ∈ F := by
  rw [← hF.compl_mem_iff, F.mem_congr (A.compl_inf a b), hF.sup_mem_iff,
    hF.compl_mem_iff, hF.compl_mem_iff]
/-- Closure of a field of elements `F` under binary meet `∧`. -/
theorem IsFieldOfElems.inf_mem (hF : IsFieldOfElems A F) {a b : A} (ha : a ∈ F) (hb : b ∈ F) :
    A.inf a b ∈ F := hF.inf_mem_iff.mpr ⟨ha, hb⟩
/-- Every field of elements contains the local unit `1_a` whenever it contains `a`. -/
theorem IsFieldOfElems.oneOf_mem (hF : IsFieldOfElems A F) {a : A} (ha : a ∈ F) :
    A.oneOf a ∈ F :=
  F.mem_of_eqv (A.sup_compl_self a) (hF.sup_mem ha (hF.compl_mem ha))
/-- Every field of elements contains the local zero `0_a` whenever it contains `a`. -/
theorem IsFieldOfElems.zeroOf_mem (hF : IsFieldOfElems A F) {a : A} (ha : a ∈ F) :
    A.zeroOf a ∈ F :=
  F.mem_of_eqv (A.compl_oneOf a) (hF.compl_mem (hF.oneOf_mem ha))
/-- In a swap algebra of type `(II)`, `1_a ∈ F ↔ a ∈ F` for any field of elements `F`. -/
theorem IsFieldOfElems.oneOf_mem_iff (hF : IsFieldOfElems A F) {a : A} :
    A.oneOf a ∈ F ↔ a ∈ F :=
  ⟨fun h1a ↦ (hF.sup_mem_iff.mp (F.mem_of_eqv (A.eqv_symm (A.one_sup_eq_oneOf a)) h1a)).2,
   fun ha ↦ hF.oneOf_mem ha⟩
/-- In a swap algebra of type `(II)`, `0_a ∈ F ↔ a ∈ F` for any field of elements `F`. -/
theorem IsFieldOfElems.zeroOf_mem_iff (hF : IsFieldOfElems A F) {a : A} :
    A.zeroOf a ∈ F ↔ a ∈ F := by
  rw [← hF.compl_mem_iff, F.mem_congr (A.compl_zeroOf a), hF.oneOf_mem_iff]
/-- The whole swap algebra `A` is a field of elements in `A`. -/
theorem isFieldOfElems_univ (A : SwapAlgebraII.{u}) : IsFieldOfElems A (ExtSet.univ A.toBSet) :=
  ⟨A.eqv_refl A.one, fun a _ ↦ A.eqv_refl (A.compl a),
   fun a b ↦ ⟨fun _ ↦ ⟨A.eqv_refl a, A.eqv_refl b⟩, fun _ ↦ A.eqv_refl (A.sup a b)⟩⟩
/-- The intersection `F ∩ G` of two fields of elements in `A` is a field of elements in `A`. -/
theorem IsFieldOfElems.inter (hF : IsFieldOfElems A F) (hG : IsFieldOfElems A G) :
    IsFieldOfElems A (F ∩ G) :=
  ⟨⟨hF.one_mem, hG.one_mem⟩, fun _ ⟨haF, haG⟩ ↦ ⟨hF.compl_mem haF, hG.compl_mem haG⟩,
   fun _ _ ↦ ⟨fun ⟨hF', hG'⟩ ↦ ⟨⟨(hF.sup_mem_iff.mp hF').1, (hG.sup_mem_iff.mp hG').1⟩,
     ⟨(hF.sup_mem_iff.mp hF').2, (hG.sup_mem_iff.mp hG').2⟩⟩,
     fun ⟨⟨haF, haG⟩, ⟨hbF, hbG⟩⟩ ↦ ⟨hF.sup_mem haF hbF, hG.sup_mem haG hbG⟩⟩⟩
end FieldOfElemsAPI

/-- In a swap algebra `A` of type `(I)`, any extensional subset `F` containing `1` and satisfying
`a ∨ b ∈ F ↔ a ∈ F ∧ b ∈ F` equals the whole carrier `A`. -/
theorem SwapAlgebraI.eq_univ_of_one_mem_of_sup_iff (A : SwapAlgebraI.{u}) (F : ExtSet A.toBSet)
    (h1 : A.one ∈ F) (hsup : ∀ ⦃a b : A⦄, A.sup a b ∈ F ↔ a ∈ F ∧ b ∈ F) :
    ExtSet.Eqv F (ExtSet.univ A.toBSet) :=
  ⟨fun a _ ↦ A.eqv_refl a, fun a _ ↦ (hsup.mp (F.mem_of_eqv (A.eqv_symm (A.one_sup a)) h1)).2⟩

/-- In a setoid Boolean algebra `B`, every field of elements in `B.toSwapAlgebraII` equals `B`. -/
theorem SetoidBooleanAlgebra.eq_univ_of_isFieldOfElems (B : SetoidBooleanAlgebra.{u})
    {F : ExtSet B.toBSet} (hF : IsFieldOfElems B.toSwapAlgebraII F) :
    ExtSet.Eqv F (ExtSet.univ B.toBSet) :=
  ⟨fun a _ ↦ B.eqv_refl a, fun a _ ↦
    (hF.sup_mem_iff.mp (F.mem_of_eqv (B.eqv_symm (B.sup_compl_eq_one a)) hF.one_mem)).1⟩

/-- A field of elements in a swap algebra `A` of type `(I)` is an extensional subset `F` containing
`1` and closed under `-` and `∨`. -/
def IsFieldOfElemsI (A : SwapAlgebraI.{u}) (F : ExtSet A.toBSet) : Prop :=
  A.one ∈ F ∧ (∀ ⦃a : A⦄, a ∈ F → A.compl a ∈ F) ∧ (∀ ⦃a b : A⦄, a ∈ F → b ∈ F → A.sup a b ∈ F)

section FieldOfElemsIAPI
variable {A : SwapAlgebraI.{u}} {F : ExtSet A.toBSet}
/-- Every type-`(I)` field of elements contains `1`. -/
theorem IsFieldOfElemsI.one_mem (hF : IsFieldOfElemsI A F) : A.one ∈ F := hF.1
/-- Closure of a type-`(I)` field of elements under `-`. -/
theorem IsFieldOfElemsI.compl_mem (hF : IsFieldOfElemsI A F) {a : A} (ha : a ∈ F) :
    A.compl a ∈ F := hF.2.1 ha
/-- Closure of a type-`(I)` field of elements under `∨`. -/
theorem IsFieldOfElemsI.sup_mem (hF : IsFieldOfElemsI A F) {a b : A} (ha : a ∈ F) (hb : b ∈ F) :
    A.sup a b ∈ F := hF.2.2 ha hb
/-- Every type-`(I)` field of elements contains `0`. -/
theorem IsFieldOfElemsI.zero_mem (hF : IsFieldOfElemsI A F) : A.zero ∈ F :=
  F.mem_of_eqv A.compl_one (hF.compl_mem hF.one_mem)
/-- Closure of a type-`(I)` field of elements under `∧`. -/
theorem IsFieldOfElemsI.inf_mem (hF : IsFieldOfElemsI A F) {a b : A} (ha : a ∈ F) (hb : b ∈ F) :
    A.inf a b ∈ F :=
  F.mem_of_eqv (A.compl_compl (A.inf a b))
    (hF.compl_mem (F.mem_of_eqv (A.eqv_symm (A.compl_inf a b))
      (hF.sup_mem (hF.compl_mem ha) (hF.compl_mem hb))))
end FieldOfElemsIAPI

/-! ### Partial, weak, and total swap homomorphisms and swap characters -/

/-- A partial swap homomorphism `f : A ⇀ B` between swap algebras of type `(II)` (without requiring
strong extensionality), defined on a field of elements and preserving `1`, `-`, and `∨`. -/
structure WeakPartSwapHom (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) :
    Type (max u v) extends PartialMap A.toBSet B.toBSet where
  /-- The domain `dom(f)` is a field of elements in `A`. -/
  dom_isField : IsFieldOfElems A dom
  /-- Preservation of the global unit `1`. -/
  map_one' : ∀ (h1 : A.one ∈ dom), B.eqv (toPartialMap.apply A.one h1) B.one
  /-- Preservation of swap complement `-`. -/
  map_compl' : ∀ (a : A) (ha : a ∈ dom) (hca : A.compl a ∈ dom),
    B.eqv (toPartialMap.apply (A.compl a) hca) (B.compl (toPartialMap.apply a ha))
  /-- Preservation of binary join `∨`. -/
  map_sup' : ∀ (a b : A) (ha : a ∈ dom) (hb : b ∈ dom) (hab : A.sup a b ∈ dom),
    B.eqv (toPartialMap.apply (A.sup a b) hab)
      (B.sup (toPartialMap.apply a ha) (toPartialMap.apply b hb))

section WeakPartSwapHomAPI
variable {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
/-- Evaluation of a `WeakPartSwapHom` at `a ∈ dom(f)`. -/
def WeakPartSwapHom.apply (f : WeakPartSwapHom A B) (a : A) (ha : a ∈ f.dom) : B :=
  f.toPartialMap.apply a ha
/-- Congruence of `WeakPartSwapHom.apply` with respect to setoid equality. -/
theorem WeakPartSwapHom.apply_eqv (f : WeakPartSwapHom A B) {a b : A}
    (ha : a ∈ f.dom) (hb : b ∈ f.dom) (hab : A.eqv a b) : B.eqv (f.apply a ha) (f.apply b hb) :=
  f.toPartialMap.apply_eqv ha hb hab
/-- Preservation of `1` by a `WeakPartSwapHom`. -/
theorem WeakPartSwapHom.map_one (f : WeakPartSwapHom A B) (h1 : A.one ∈ f.dom) :
    B.eqv (f.apply A.one h1) B.one := f.map_one' h1
/-- Preservation of `-` by a `WeakPartSwapHom`. -/
theorem WeakPartSwapHom.map_compl (f : WeakPartSwapHom A B) {a : A}
    (ha : a ∈ f.dom) (hca : A.compl a ∈ f.dom) :
    B.eqv (f.apply (A.compl a) hca) (B.compl (f.apply a ha)) := f.map_compl' a ha hca
/-- Preservation of `∨` by a `WeakPartSwapHom`. -/
theorem WeakPartSwapHom.map_sup (f : WeakPartSwapHom A B) {a b : A}
    (ha : a ∈ f.dom) (hb : b ∈ f.dom) (hab : A.sup a b ∈ f.dom) :
    B.eqv (f.apply (A.sup a b) hab) (B.sup (f.apply a ha) (f.apply b hb)) :=
  f.map_sup' a b ha hb hab
/-- Preservation of `0` by a `WeakPartSwapHom`. -/
theorem WeakPartSwapHom.map_zero (f : WeakPartSwapHom A B) (h0 : A.zero ∈ f.dom) :
    B.eqv (f.apply A.zero h0) B.zero := by
  have h1 : A.one ∈ f.dom := f.dom_isField.one_mem
  have hc1 : A.compl A.one ∈ f.dom := f.dom_isField.compl_mem h1
  exact B.eqv_trans (f.apply_eqv h0 hc1 (A.eqv_symm A.compl_one)) <|
    B.eqv_trans (f.map_compl h1 hc1) (B.eqv_trans (B.compl_congr (f.map_one h1)) B.compl_one)
/-- Preservation of `∧` by a `WeakPartSwapHom`. -/
theorem WeakPartSwapHom.map_inf (f : WeakPartSwapHom A B) {a b : A}
    (ha : a ∈ f.dom) (hb : b ∈ f.dom) (hab : A.inf a b ∈ f.dom) :
    B.eqv (f.apply (A.inf a b) hab) (B.inf (f.apply a ha) (f.apply b hb)) := by
  have hca := f.dom_isField.compl_mem ha; have hcb := f.dom_isField.compl_mem hb
  have hsup := f.dom_isField.sup_mem hca hcb; have hcsup := f.dom_isField.compl_mem hsup
  have heq : A.eqv (A.inf a b) (A.compl (A.sup (A.compl a) (A.compl b))) :=
    A.eqv_trans (A.eqv_symm (A.compl_compl (A.inf a b))) (A.compl_congr (A.compl_inf a b))
  refine B.eqv_trans (f.apply_eqv hab hcsup heq) <| B.eqv_trans (f.map_compl hsup hcsup) ?_
  refine B.eqv_trans (B.compl_congr (B.eqv_trans (f.map_sup hca hcb hsup)
    (B.sup_congr (f.map_compl ha hca) (f.map_compl hb hcb)))) ?_
  exact B.eqv_trans (B.compl_sup _ _)
    (B.inf_congr (B.compl_compl (f.apply a ha)) (B.compl_compl (f.apply b hb)))
/-- Preservation of local units `1_a` by a `WeakPartSwapHom`. -/
theorem WeakPartSwapHom.map_oneOf (f : WeakPartSwapHom A B) {a : A}
    (ha : a ∈ f.dom) (h1a : A.oneOf a ∈ f.dom) :
    B.eqv (f.apply (A.oneOf a) h1a) (B.oneOf (f.apply a ha)) := by
  have hca := f.dom_isField.compl_mem ha; have hsup := f.dom_isField.sup_mem ha hca
  exact B.eqv_trans (f.apply_eqv h1a hsup (A.eqv_symm (A.sup_compl_self a))) <|
    B.eqv_trans (f.map_sup ha hca hsup) <|
      B.eqv_trans (B.sup_congr (B.eqv_refl _) (f.map_compl ha hca)) (B.sup_compl_self _)
/-- Preservation of local zeros `0_a` by a `WeakPartSwapHom`. -/
theorem WeakPartSwapHom.map_zeroOf (f : WeakPartSwapHom A B) {a : A}
    (ha : a ∈ f.dom) (h0a : A.zeroOf a ∈ f.dom) :
    B.eqv (f.apply (A.zeroOf a) h0a) (B.zeroOf (f.apply a ha)) := by
  have h1a := f.dom_isField.oneOf_mem ha; have hc1a := f.dom_isField.compl_mem h1a
  exact B.eqv_trans (f.apply_eqv h0a hc1a (A.eqv_symm (A.compl_oneOf a))) <|
    B.eqv_trans (f.map_compl h1a hc1a) <|
      B.eqv_trans (B.compl_congr (f.map_oneOf ha h1a)) (B.compl_oneOf _)
/-- Equality on `WeakPartSwapHom A B` inherited from `PartialMap.Eqv`. -/
def WeakPartSwapHom.Eqv (f g : WeakPartSwapHom A B) : Prop :=
  PartialMap.Eqv f.toPartialMap g.toPartialMap
/-- Setoid on `WeakPartSwapHom A B` induced by `WeakPartSwapHom.Eqv`. -/
def WeakPartSwapHom.setoid (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) :
    Setoid (WeakPartSwapHom A B) :=
  ⟨WeakPartSwapHom.Eqv, ⟨fun f ↦ PartialMap.eqv_refl f.toPartialMap,
    PartialMap.eqv_symm, PartialMap.eqv_trans⟩⟩
/-- Bishop set of weak partial swap homomorphisms from `A` to `B`. -/
abbrev WeakPartSwapHom.bset (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) : BSet.{max u v} :=
  ⟨WeakPartSwapHom A B, WeakPartSwapHom.setoid A B⟩
end WeakPartSwapHomAPI

/-- A strongly extensional partial swap homomorphism `𝒇 ∈ (𝑨, 𝑩)^` between swap algebras of type
`(II)`, defined on a field of elements in `A` and preserving `1`, `-`, and `∨`. -/
structure PartSwapHom (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) :
    Type (max u v) extends StrExtPartialMap A.toSetIneq B.toSetIneq where
  /-- The domain `dom(𝒇)` is a field of elements in `A`. -/
  dom_isField : IsFieldOfElems A dom
  /-- Preservation of the global unit `1` (`f(1) =_B 1`). -/
  map_one' : ∀ (h1 : A.one ∈ dom), B.eqv (toPartialMap.apply A.one h1) B.one
  /-- Preservation of swap complement (`f(-a) =_B -f(a)`). -/
  map_compl' : ∀ (a : A) (ha : a ∈ dom) (hca : A.compl a ∈ dom),
    B.eqv (toPartialMap.apply (A.compl a) hca) (B.compl (toPartialMap.apply a ha))
  /-- Preservation of binary join (`f(a ∨ b) =_B f(a) ∨ f(b)`). -/
  map_sup' : ∀ (a b : A) (ha : a ∈ dom) (hb : b ∈ dom) (hab : A.sup a b ∈ dom),
    B.eqv (toPartialMap.apply (A.sup a b) hab)
      (B.sup (toPartialMap.apply a ha) (toPartialMap.apply b hb))

/-- Forgetful projection from `PartSwapHom A B` to `WeakPartSwapHom A B`. -/
def PartSwapHom.toWeakPartSwapHom {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    (f : PartSwapHom A B) : WeakPartSwapHom A B :=
  ⟨f.toPartialMap, f.dom_isField, f.map_one', f.map_compl', f.map_sup'⟩

/-- Upgrade a `WeakPartSwapHom` to a `PartSwapHom` given strong extensionality. -/
def WeakPartSwapHom.toPartSwapHom {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    (f : WeakPartSwapHom A B) (hse : PartialMap.IsStrExt f.toPartialMap) : PartSwapHom A B :=
  ⟨⟨f.toPartialMap, hse⟩, f.dom_isField, f.map_one', f.map_compl', f.map_sup'⟩

section PartSwapHomAPI
variable {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
/-- Evaluation of a partial swap homomorphism `𝒇` at `a ∈ dom(𝒇)`. -/
def PartSwapHom.apply (f : PartSwapHom A B) (a : A) (ha : a ∈ f.dom) : B :=
  f.toPartialMap.apply a ha
@[simp] theorem PartSwapHom.dom_toWeakPartSwapHom (f : PartSwapHom A B) :
    f.toWeakPartSwapHom.dom = f.dom := rfl
@[simp] theorem PartSwapHom.toWeakPartSwapHom_apply (f : PartSwapHom A B) (a : A)
    (ha : a ∈ f.dom) : f.toWeakPartSwapHom.apply a ha = f.apply a ha := rfl
@[simp] theorem WeakPartSwapHom.dom_toPartSwapHom (f : WeakPartSwapHom A B)
    (hse : PartialMap.IsStrExt f.toPartialMap) : (f.toPartSwapHom hse).dom = f.dom := rfl
@[simp] theorem WeakPartSwapHom.toPartSwapHom_apply (f : WeakPartSwapHom A B)
    (hse : PartialMap.IsStrExt f.toPartialMap) (a : A) (ha : a ∈ f.dom) :
    (f.toPartSwapHom hse).apply a ha = f.apply a ha := rfl
/-- Congruence of `PartSwapHom.apply` with respect to setoid equality on `A`. -/
theorem PartSwapHom.apply_eqv (f : PartSwapHom A B) {a b : A}
    (ha : a ∈ f.dom) (hb : b ∈ f.dom) (hab : A.eqv a b) : B.eqv (f.apply a ha) (f.apply b hb) :=
  f.toPartialMap.apply_eqv ha hb hab
/-- Strong extensionality of a partial swap homomorphism `𝒇` on its domain. -/
theorem PartSwapHom.str_ext (f : PartSwapHom A B) {a b : A}
    (ha : a ∈ f.dom) (hb : b ∈ f.dom) (h : B.ineq (f.apply a ha) (f.apply b hb)) : A.ineq a b :=
  f.toStrExtPartialMap.str_ext ha hb h
/-- Preservation of `1` by a partial swap homomorphism. -/
theorem PartSwapHom.map_one (f : PartSwapHom A B) (h1 : A.one ∈ f.dom) :
    B.eqv (f.apply A.one h1) B.one := f.map_one' h1
/-- Preservation of `0` by a partial swap homomorphism. -/
theorem PartSwapHom.map_zero (f : PartSwapHom A B) (h0 : A.zero ∈ f.dom) :
    B.eqv (f.apply A.zero h0) B.zero := f.toWeakPartSwapHom.map_zero h0
/-- Preservation of `-` by a partial swap homomorphism. -/
theorem PartSwapHom.map_compl (f : PartSwapHom A B) {a : A}
    (ha : a ∈ f.dom) (hca : A.compl a ∈ f.dom) :
    B.eqv (f.apply (A.compl a) hca) (B.compl (f.apply a ha)) := f.map_compl' a ha hca
/-- Preservation of `∨` by a partial swap homomorphism. -/
theorem PartSwapHom.map_sup (f : PartSwapHom A B) {a b : A}
    (ha : a ∈ f.dom) (hb : b ∈ f.dom) (hab : A.sup a b ∈ f.dom) :
    B.eqv (f.apply (A.sup a b) hab) (B.sup (f.apply a ha) (f.apply b hb)) :=
  f.map_sup' a b ha hb hab
/-- Preservation of `∧` by a partial swap homomorphism. -/
theorem PartSwapHom.map_inf (f : PartSwapHom A B) {a b : A}
    (ha : a ∈ f.dom) (hb : b ∈ f.dom) (hab : A.inf a b ∈ f.dom) :
    B.eqv (f.apply (A.inf a b) hab) (B.inf (f.apply a ha) (f.apply b hb)) :=
  f.toWeakPartSwapHom.map_inf ha hb hab
/-- Preservation of local units `1_a` by a partial swap homomorphism. -/
theorem PartSwapHom.map_oneOf (f : PartSwapHom A B) {a : A}
    (ha : a ∈ f.dom) (h1a : A.oneOf a ∈ f.dom) :
    B.eqv (f.apply (A.oneOf a) h1a) (B.oneOf (f.apply a ha)) :=
  f.toWeakPartSwapHom.map_oneOf ha h1a
/-- Preservation of local zeros `0_a` by a partial swap homomorphism. -/
theorem PartSwapHom.map_zeroOf (f : PartSwapHom A B) {a : A}
    (ha : a ∈ f.dom) (h0a : A.zeroOf a ∈ f.dom) :
    B.eqv (f.apply (A.zeroOf a) h0a) (B.zeroOf (f.apply a ha)) :=
  f.toWeakPartSwapHom.map_zeroOf ha h0a
/-- Equality `𝒇 =_{(𝑨,𝑩)^} 𝒈` of partial swap homomorphisms, inherited from
`StrExtPartialMap.Eqv`. -/
def PartSwapHom.Eqv (f g : PartSwapHom A B) : Prop :=
  StrExtPartialMap.Eqv f.toStrExtPartialMap g.toStrExtPartialMap
theorem PartSwapHom.eqv_def (f g : PartSwapHom A B) :
    PartSwapHom.Eqv f g ↔ PartialMap.Eqv f.toPartialMap g.toPartialMap := Iff.rfl
@[refl] theorem PartSwapHom.eqv_refl (f : PartSwapHom A B) : PartSwapHom.Eqv f f :=
  PartialMap.eqv_refl f.toPartialMap
@[symm] theorem PartSwapHom.eqv_symm {f g : PartSwapHom A B} (h : PartSwapHom.Eqv f g) :
    PartSwapHom.Eqv g f := PartialMap.eqv_symm h
theorem PartSwapHom.eqv_trans {f g h : PartSwapHom A B}
    (h₁ : PartSwapHom.Eqv f g) (h₂ : PartSwapHom.Eqv g h) : PartSwapHom.Eqv f h :=
  PartialMap.eqv_trans h₁ h₂
theorem PartSwapHom.dom_eq_of_eqv {f g : PartSwapHom A B} (h : PartSwapHom.Eqv f g) :
    f.dom = g.dom := PartialMap.dom_eq_of_eqv h
/-- Setoid on `PartSwapHom A B` induced by `PartSwapHom.Eqv`. -/
def PartSwapHom.setoid (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) :
    Setoid (PartSwapHom A B) :=
  ⟨PartSwapHom.Eqv, ⟨PartSwapHom.eqv_refl, PartSwapHom.eqv_symm, PartSwapHom.eqv_trans⟩⟩
/-- Bishop set `(𝑨, 𝑩)^` of partial swap homomorphisms from `A` to `B`. -/
abbrev PartSwapHom.bset (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) : BSet.{max u v} :=
  ⟨PartSwapHom A B, PartSwapHom.setoid A B⟩
end PartSwapHomAPI

/-- No partial swap homomorphism into a setoid Boolean algebra contains a self-complementary
element `-a =_A a` in its domain. -/
theorem PartSwapHom.not_mem_dom_of_eqv_compl_self_boolean {A : SwapAlgebraII.{u}}
    {C : SetoidBooleanAlgebra.{v}} (f : PartSwapHom A C.toSwapAlgebraII) {a : A}
    (ha : A.eqv (A.compl a) a) : a ∉ f.dom := by
  intro hmem
  have hc := f.dom_isField.compl_mem hmem
  have hx : C.eqv (C.compl (f.apply a hmem)) (f.apply a hmem) :=
    C.eqv_trans (C.eqv_symm (f.map_compl hmem hc)) (f.apply_eqv hc hmem ha)
  have h1 : C.eqv C.one (f.apply a hmem) :=
    C.eqv_trans (C.eqv_symm (C.sup_compl_eq_one (f.apply a hmem)))
      (C.eqv_trans (C.sup_congr (C.eqv_refl _) hx) (C.sup_idem _))
  have h0 : C.eqv (f.apply a hmem) C.zero :=
    C.eqv_trans (C.eqv_symm (C.toSwapAlgebra.inf_idem _))
      (C.eqv_trans (C.inf_congr (C.eqv_refl _) (C.eqv_symm hx)) (C.inf_compl_eq_zero _))
  exact C.ineq_irrefl_eqv (C.eqv_symm (C.eqv_trans h1 h0)) C.zero_ineq_one

/-- No `𝔻2`-valued partial swap homomorphism contains an element satisfying `-a =_A a` in its
domain. -/
theorem PartSwapHom.not_mem_dom_of_eqv_compl_self {A : SwapAlgebraII.{u}}
    (f : PartSwapHom A twoSwapAlgebraII) {a : A} (ha : A.eqv (A.compl a) a) : a ∉ f.dom :=
  PartSwapHom.not_mem_dom_of_eqv_compl_self_boolean (C := twoSetoidBooleanAlgebra) f ha

/-- A total swap homomorphism `f : A → B` between swap algebras of type `(II)`. -/
@[ext] structure TotalSwapHom (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) :
    Type (max u v) extends BMap A.toBSet B.toBSet where
  /-- Preservation of the global unit (`f(1) =_B 1`). -/
  map_one' : B.eqv (toBMap A.one) B.one
  /-- Preservation of swap complement (`f(-a) =_B -f(a)`). -/
  map_compl' : ∀ a : A, B.eqv (toBMap (A.compl a)) (B.compl (toBMap a))
  /-- Preservation of binary join (`f(a ∨ b) =_B f(a) ∨ f(b)`). -/
  map_sup' : ∀ a b : A, B.eqv (toBMap (A.sup a b)) (B.sup (toBMap a) (toBMap b))

/-- Coercion of a `TotalSwapHom` to an ordinary function `A → B`. -/
instance instCoeFunTotalSwapHom (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) :
    CoeFun (TotalSwapHom A B) (fun _ ↦ A → B) := ⟨fun f ↦ f.toBMap.toFun⟩

section TotalSwapHomAPI
variable {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}} {C : SwapAlgebraII.{w}}
/-- Setoid-preservation property of a `TotalSwapHom`. -/
theorem TotalSwapHom.map_eqv (f : TotalSwapHom A B) {a a' : A} (h : A.eqv a a') :
    B.eqv (f a) (f a') := f.toBMap.map_eqv h
/-- View a `TotalSwapHom` as a `WeakPartSwapHom` defined on `ExtSet.univ A.toBSet`. -/
def TotalSwapHom.toWeakPartSwapHom (f : TotalSwapHom A B) : WeakPartSwapHom A B :=
  ⟨⟨ExtSet.univ A.toBSet, ⟨fun x ↦ f x.1, fun _ _ h ↦ f.map_eqv h⟩⟩,
   isFieldOfElems_univ A, fun _ ↦ f.map_one', fun a _ _ ↦ f.map_compl' a,
   fun a b _ _ _ ↦ f.map_sup' a b⟩
@[simp] theorem TotalSwapHom.dom_toWeakPartSwapHom (f : TotalSwapHom A B) :
    f.toWeakPartSwapHom.dom = ExtSet.univ A.toBSet := rfl
@[simp] theorem TotalSwapHom.toWeakPartSwapHom_apply (f : TotalSwapHom A B) (a : A)
    (ha : a ∈ f.toWeakPartSwapHom.dom) : f.toWeakPartSwapHom.apply a ha = f a := rfl
/-- Upgrade a strongly extensional `TotalSwapHom` to a `PartSwapHom` defined on `univ`. -/
def TotalSwapHom.toPartSwapHom (f : TotalSwapHom A B)
    (hse : BMap.IsStrExt (X := A.toSetIneq) (Y := B.toSetIneq) f.toBMap) : PartSwapHom A B :=
  f.toWeakPartSwapHom.toPartSwapHom fun _ _ h ↦ hse h
@[simp] theorem TotalSwapHom.dom_toPartSwapHom (f : TotalSwapHom A B)
    (hse : BMap.IsStrExt (X := A.toSetIneq) (Y := B.toSetIneq) f.toBMap) :
    (f.toPartSwapHom hse).dom = ExtSet.univ A.toBSet := rfl
@[simp] theorem TotalSwapHom.toPartSwapHom_apply (f : TotalSwapHom A B)
    (hse : BMap.IsStrExt (X := A.toSetIneq) (Y := B.toSetIneq) f.toBMap) (a : A)
    (ha : a ∈ (f.toPartSwapHom hse).dom) : (f.toPartSwapHom hse).apply a ha = f a := rfl
/-- Preservation of `1` by a `TotalSwapHom`. -/
theorem TotalSwapHom.map_one (f : TotalSwapHom A B) : B.eqv (f A.one) B.one := f.map_one'
/-- Preservation of `0` by a `TotalSwapHom`. -/
theorem TotalSwapHom.map_zero (f : TotalSwapHom A B) : B.eqv (f A.zero) B.zero :=
  f.toWeakPartSwapHom.map_zero (A.eqv_refl A.zero)
/-- Preservation of `-` by a `TotalSwapHom`. -/
theorem TotalSwapHom.map_compl (f : TotalSwapHom A B) (a : A) :
    B.eqv (f (A.compl a)) (B.compl (f a)) := f.map_compl' a
/-- Preservation of `∨` by a `TotalSwapHom`. -/
theorem TotalSwapHom.map_sup (f : TotalSwapHom A B) (a b : A) :
    B.eqv (f (A.sup a b)) (B.sup (f a) (f b)) := f.map_sup' a b
/-- Preservation of `∧` by a `TotalSwapHom`. -/
theorem TotalSwapHom.map_inf (f : TotalSwapHom A B) (a b : A) :
    B.eqv (f (A.inf a b)) (B.inf (f a) (f b)) :=
  f.toWeakPartSwapHom.map_inf (A.eqv_refl a) (A.eqv_refl b) (A.eqv_refl (A.inf a b))
/-- Preservation of local units `1_a` by a `TotalSwapHom`. -/
theorem TotalSwapHom.map_oneOf (f : TotalSwapHom A B) (a : A) :
    B.eqv (f (A.oneOf a)) (B.oneOf (f a)) :=
  f.toWeakPartSwapHom.map_oneOf (A.eqv_refl a) (A.eqv_refl (A.oneOf a))
/-- Preservation of local zeros `0_a` by a `TotalSwapHom`. -/
theorem TotalSwapHom.map_zeroOf (f : TotalSwapHom A B) (a : A) :
    B.eqv (f (A.zeroOf a)) (B.zeroOf (f a)) :=
  f.toWeakPartSwapHom.map_zeroOf (A.eqv_refl a) (A.eqv_refl (A.zeroOf a))
/-- Identity total swap homomorphism on `A`. -/
def TotalSwapHom.id (A : SwapAlgebraII.{u}) : TotalSwapHom A A :=
  ⟨BMap.id A.toBSet, A.eqv_refl A.one, fun a ↦ A.eqv_refl (A.compl a),
   fun a b ↦ A.eqv_refl (A.sup a b)⟩
@[simp] theorem TotalSwapHom.id_apply (A : SwapAlgebraII.{u}) (a : A) :
    TotalSwapHom.id A a = a := rfl
/-- Composition `g ∘ f` of total swap homomorphisms. -/
def TotalSwapHom.comp (g : TotalSwapHom B C) (f : TotalSwapHom A B) : TotalSwapHom A C :=
  ⟨g.toBMap.comp f.toBMap, C.eqv_trans (g.map_eqv f.map_one) g.map_one,
   fun a ↦ C.eqv_trans (g.map_eqv (f.map_compl a)) (g.map_compl (f a)),
   fun a b ↦ C.eqv_trans (g.map_eqv (f.map_sup a b)) (g.map_sup (f a) (f b))⟩
@[simp] theorem TotalSwapHom.comp_apply (g : TotalSwapHom B C) (f : TotalSwapHom A B) (a : A) :
    g.comp f a = g (f a) := rfl
/-- Pointwise equality `f = g` of total swap homomorphisms. -/
def TotalSwapHom.Eqv (f g : TotalSwapHom A B) : Prop := BMap.Eqv f.toBMap g.toBMap
@[refl] theorem TotalSwapHom.eqv_refl (f : TotalSwapHom A B) : TotalSwapHom.Eqv f f :=
  BMap.eqv_refl f.toBMap
@[symm] theorem TotalSwapHom.eqv_symm {f g : TotalSwapHom A B} (h : TotalSwapHom.Eqv f g) :
    TotalSwapHom.Eqv g f := BMap.eqv_symm h
theorem TotalSwapHom.eqv_trans {f g h : TotalSwapHom A B}
    (h₁ : TotalSwapHom.Eqv f g) (h₂ : TotalSwapHom.Eqv g h) : TotalSwapHom.Eqv f h :=
  BMap.eqv_trans h₁ h₂
/-- Setoid on `TotalSwapHom A B` induced by pointwise equality. -/
def TotalSwapHom.setoid (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) :
    Setoid (TotalSwapHom A B) :=
  ⟨TotalSwapHom.Eqv, ⟨TotalSwapHom.eqv_refl, TotalSwapHom.eqv_symm, TotalSwapHom.eqv_trans⟩⟩
/-- Bishop set of total swap homomorphisms from `A` to `B`. -/
abbrev TotalSwapHom.bset (A : SwapAlgebraII.{u}) (B : SwapAlgebraII.{v}) : BSet.{max u v} :=
  ⟨TotalSwapHom A B, TotalSwapHom.setoid A B⟩
/-- A total swap homomorphism `f : A → B` is a swap embedding if `f(a) =_B f(b) → a =_A b`. -/
def TotalSwapHom.IsEmbedding (f : TotalSwapHom A B) : Prop := f.toBMap.IsEmbedding
@[simp] theorem TotalSwapHom.isEmbedding_iff (f : TotalSwapHom A B) :
    f.IsEmbedding ↔ ∀ ⦃a b : A⦄, B.eqv (f a) (f b) → A.eqv a b := Iff.rfl
end TotalSwapHomAPI

/-- A swap character `𝒇 ∈ Â` on a swap algebra `A` of type `(II)` is a strongly extensional
`𝔻2`-valued partial swap homomorphism on `A`. -/
abbrev SwapChar (A : SwapAlgebraII.{u}) : Type u := PartSwapHom A twoSwapAlgebraII

/-- The totality `Â` of swap characters on `A` equipped with the equality and strong inequality
inherited from `𝑨^⊛`. -/
abbrev swapCharSetExtIneq (A : SwapAlgebraII.{u}) : SetExtIneq.{u} where
  toBSet := PartSwapHom.bset A twoSwapAlgebraII
  ineq f g := (strExtBoolDualSetExtIneq A.toSetExtIneq).ineq
    f.toStrExtPartialMap g.toStrExtPartialMap
  ineq_irrefl_eqv := fun _ _ he hi ↦
    (strExtBoolDualSetExtIneq A.toSetExtIneq).ineq_irrefl_eqv he hi
  ineq_symm' := fun _ _ hi ↦ (strExtBoolDualSetExtIneq A.toSetExtIneq).ineq_symm hi
  ineq_ext' := fun _ _ _ _ hf hg hi ↦ (strExtBoolDualSetExtIneq A.toSetExtIneq).ineq_congr hf hg hi

section SwapCharAPI
variable {A : SwapAlgebraII.{u}}
@[simp] theorem SwapChar.apply_one (f : SwapChar A) (h1 : A.one ∈ f.dom) :
    f.apply A.one h1 = twoOne := (twoSet_eqv_eq _ _).mp (f.map_one h1)
@[simp] theorem SwapChar.apply_zero (f : SwapChar A) (h0 : A.zero ∈ f.dom) :
    f.apply A.zero h0 = twoZero := (twoSet_eqv_eq _ _).mp (f.map_zero h0)
@[simp] theorem SwapChar.apply_compl (f : SwapChar A) (a : A) (hca : A.compl a ∈ f.dom) :
    f.apply (A.compl a) hca = twoSwap (f.apply a (f.dom_isField.compl_mem_iff.mp hca)) :=
  (twoSet_eqv_eq _ _).mp (f.map_compl (f.dom_isField.compl_mem_iff.mp hca) hca)
@[simp] theorem SwapChar.apply_sup (f : SwapChar A) (a b : A) (hab : A.sup a b ∈ f.dom) :
    f.apply (A.sup a b) hab =
      twoSup (f.apply a (f.dom_isField.sup_mem_iff.mp hab).1)
        (f.apply b (f.dom_isField.sup_mem_iff.mp hab).2) :=
  (twoSet_eqv_eq _ _).mp
    (f.map_sup (f.dom_isField.sup_mem_iff.mp hab).1 (f.dom_isField.sup_mem_iff.mp hab).2 hab)
@[simp] theorem SwapChar.apply_inf (f : SwapChar A) (a b : A) (hab : A.inf a b ∈ f.dom) :
    f.apply (A.inf a b) hab =
      twoInf (f.apply a (f.dom_isField.inf_mem_iff.mp hab).1)
        (f.apply b (f.dom_isField.inf_mem_iff.mp hab).2) :=
  (twoSet_eqv_eq _ _).mp
    (f.map_inf (f.dom_isField.inf_mem_iff.mp hab).1 (f.dom_isField.inf_mem_iff.mp hab).2 hab)
@[simp] theorem SwapChar.apply_oneOf (f : SwapChar A) (a : A) (h1a : A.oneOf a ∈ f.dom) :
    f.apply (A.oneOf a) h1a = twoOne :=
  (twoSet_eqv_eq _ _).mp (f.map_oneOf (f.dom_isField.oneOf_mem_iff.mp h1a) h1a)
@[simp] theorem SwapChar.apply_zeroOf (f : SwapChar A) (a : A) (h0a : A.zeroOf a ∈ f.dom) :
    f.apply (A.zeroOf a) h0a = twoZero :=
  (twoSet_eqv_eq _ _).mp (f.map_zeroOf (f.dom_isField.zeroOf_mem_iff.mp h0a) h0a)
/-- Three-conjunct characterization of equality on `SwapChar A`. -/
theorem SwapChar.simEqv_iff_eqv (f g : SwapChar A) :
    PartialBoolDual.SimEqv f.toPartialMap g.toPartialMap ↔ PartSwapHom.Eqv f g :=
  PartialBoolDual.simEqv_iff_eqv f.toPartialMap g.toPartialMap
/-- Every swap character on a setoid Boolean algebra is total (`dom(f) =_{ℰ(B)} B`). -/
theorem SetoidBooleanAlgebra.mem_swapChar_dom (B : SetoidBooleanAlgebra.{u})
    (f : SwapChar B.toSwapAlgebraII) (a : B) : a ∈ f.dom :=
  (B.eq_univ_of_isFieldOfElems f.dom_isField).2 (B.eqv_refl a)
end SwapCharAPI

/-- Extensional subset `Â ⊆ 𝑨^⊛` of elements of `𝑨^⊛` satisfying the swap character axioms. -/
def swapCharExtSet (A : SwapAlgebraII.{u}) :
    ExtSet (strExtBoolDualSetExtIneq A.toSetExtIneq).toBSet where
  pred f := IsFieldOfElems A f.dom ∧
    (∀ h1 : A.one ∈ f.dom, twoSet.eqv (f.apply A.one h1) twoOne) ∧
    (∀ (a : A) (ha : a ∈ f.dom) (hca : A.compl a ∈ f.dom),
      twoSet.eqv (f.apply (A.compl a) hca) (twoSwap (f.apply a ha))) ∧
    (∀ (a b : A) (ha : a ∈ f.dom) (hb : b ∈ f.dom) (hab : A.sup a b ∈ f.dom),
      twoSet.eqv (f.apply (A.sup a b) hab) (twoSup (f.apply a ha) (f.apply b hb)))
  ext_prop' f g hfg hf := by
    have hdom : f.dom = g.dom := PartialMap.dom_eq_of_eqv hfg
    refine ⟨hdom ▸ hf.1, fun h1 ↦ ?_, fun a ha hca ↦ ?_, fun a b ha hb hab ↦ ?_⟩
    · exact twoSet.eqv_trans (twoSet.eqv_symm (hfg.1.2 A.one (hfg.2.1 h1) h1))
        (hf.2.1 (hfg.2.1 h1))
    · have ha' := hfg.2.1 ha; have hca' := hfg.2.1 hca
      exact twoSet.eqv_trans (twoSet.eqv_symm (hfg.1.2 _ hca' hca))
        (twoSet.eqv_trans (hf.2.2.1 a ha' hca') (twoSwapAlgebraII.compl_congr (hfg.1.2 a ha' ha)))
    · have ha' := hfg.2.1 ha; have hb' := hfg.2.1 hb; have hab' := hfg.2.1 hab
      exact twoSet.eqv_trans (twoSet.eqv_symm (hfg.1.2 _ hab' hab))
        (twoSet.eqv_trans (hf.2.2.2 a b ha' hb' hab')
          (twoSwapAlgebraII.sup_congr (hfg.1.2 a ha' ha) (hfg.1.2 b hb' hb)))

/-! ### Pointed swap characters on complemented subsets -/

/-- Pointed evaluation subset `ℰ^)( (X, x₀) := {𝑨 ∈ ℰ^)( (X) | x₀ ∈ dom(𝑨)}`. -/
def complSetEvalDom (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X) :
    ExtSet (complSetSwapAlgebraII X).toBSet where
  pred (A : ComplSet X.toSetIneq) := x₀ ∈ A.dom
  ext_prop' _ _ hAB hx := ComplSet.ext_iff_eqv.mpr hAB ▸ hx

@[simp] theorem mem_complSetEvalDom (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X)
    (A : ComplSet X.toSetIneq) : A ∈ complSetEvalDom X x₀ ↔ x₀ ∈ A.dom := Iff.rfl

/-- For every `x₀ ∈ X`, `ℰ^)( (X, x₀)` is a field of elements in `ℰ^)( (X)`. -/
theorem complSetEvalDom_isFieldOfElems (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X) :
    IsFieldOfElems (complSetSwapAlgebraII X) (complSetEvalDom X x₀) :=
  ⟨Or.inl (X.eqv_refl x₀), fun _ hx ↦ hx.symm, fun (A B : ComplSet X.toSetIneq) ↦ by
    change x₀ ∈ (A ⊔ B).dom ↔ x₀ ∈ A.dom ∧ x₀ ∈ B.dom
    rw [← ComplSet.dom_inter_eq_dom_sup A B, ExtSet.mem_inter]⟩

/-- Pointed swap character `x̂₀ = (ℰ^)( (X, x₀), x̂₀)` mapping `𝑨` to `1` if `x₀ ∈ A¹` and to `0`
if `x₀ ∈ A⁰`. -/
noncomputable def pointedSwapChar (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X) :
    SwapChar (complSetSwapAlgebraII X) where
  dom := complSetEvalDom X x₀
  toBMap := ⟨fun A ↦ A.1.charMap ⟨x₀, A.2⟩, fun ⟨A1, _⟩ ⟨B1, _⟩ hAB ↦ by
    have hEq : A1 = B1 := ComplSet.ext_iff_eqv.mpr hAB; subst hEq; exact twoSet.eqv_refl _⟩
  str_ext' A B hne := ⟨x₀, Or.inr (Or.inr ⟨A.2, B.2, hne⟩)⟩
  dom_isField := complSetEvalDom_isFieldOfElems X x₀
  map_one' h1 := (twoSet_eqv_eq _ _).mpr <|
    (ComplSet.oneX X).charMap_eq_one_of_mem_pos ⟨x₀, h1⟩ (X.eqv_refl x₀)
  map_compl' (A : ComplSet X.toSetIneq) ha hca := (twoSet_eqv_eq _ _).mpr <| by
    change (-A).charMap ⟨x₀, hca⟩ = twoSwap (A.charMap ⟨x₀, ha⟩)
    rcases ha with hp | hn
    · rw [(-A).charMap_eq_zero_of_mem_neg ⟨x₀, hca⟩ hp,
        A.charMap_eq_one_of_mem_pos ⟨x₀, Or.inl hp⟩ hp]; rfl
    · rw [(-A).charMap_eq_one_of_mem_pos ⟨x₀, hca⟩ hn,
        A.charMap_eq_zero_of_mem_neg ⟨x₀, Or.inr hn⟩ hn]; rfl
  map_sup' (A B : ComplSet X.toSetIneq) ha hb hab := (twoSet_eqv_eq _ _).mpr <| by
    change (A ⊔ B).charMap ⟨x₀, hab⟩ = twoSup (A.charMap ⟨x₀, ha⟩) (B.charMap ⟨x₀, hb⟩)
    rcases ha with hap | han <;> rcases hb with hbp | hbn
    · rw [(A ⊔ B).charMap_eq_one_of_mem_pos ⟨x₀, hab⟩ (Or.inl (Or.inl ⟨hap, hbp⟩)),
        A.charMap_eq_one_of_mem_pos ⟨x₀, Or.inl hap⟩ hap,
        B.charMap_eq_one_of_mem_pos ⟨x₀, Or.inl hbp⟩ hbp]; rfl
    · rw [(A ⊔ B).charMap_eq_one_of_mem_pos ⟨x₀, hab⟩ (Or.inl (Or.inr ⟨hap, hbn⟩)),
        A.charMap_eq_one_of_mem_pos ⟨x₀, Or.inl hap⟩ hap,
        B.charMap_eq_zero_of_mem_neg ⟨x₀, Or.inr hbn⟩ hbn]; rfl
    · rw [(A ⊔ B).charMap_eq_one_of_mem_pos ⟨x₀, hab⟩ (Or.inr ⟨han, hbp⟩),
        A.charMap_eq_zero_of_mem_neg ⟨x₀, Or.inr han⟩ han,
        B.charMap_eq_one_of_mem_pos ⟨x₀, Or.inl hbp⟩ hbp]; rfl
    · rw [(A ⊔ B).charMap_eq_zero_of_mem_neg ⟨x₀, hab⟩ ⟨han, hbn⟩,
        A.charMap_eq_zero_of_mem_neg ⟨x₀, Or.inr han⟩ han,
        B.charMap_eq_zero_of_mem_neg ⟨x₀, Or.inr hbn⟩ hbn]; rfl

@[simp] theorem dom_pointedSwapChar (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X) :
    (pointedSwapChar X x₀).dom = complSetEvalDom X x₀ := rfl
@[simp] theorem pointedSwapChar_apply_of_mem_pos (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X)
    (A : ComplSet X.toSetIneq) (hA : A ∈ (pointedSwapChar X x₀).dom) (hp : x₀ ∈ A.pos) :
    (pointedSwapChar X x₀).apply A hA = twoOne := A.charMap_eq_one_of_mem_pos ⟨x₀, hA⟩ hp
@[simp] theorem pointedSwapChar_apply_of_mem_neg (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X)
    (A : ComplSet X.toSetIneq) (hA : A ∈ (pointedSwapChar X x₀).dom) (hn : x₀ ∈ A.neg) :
    (pointedSwapChar X x₀).apply A hA = twoZero := A.charMap_eq_zero_of_mem_neg ⟨x₀, hA⟩ hn
theorem pointedSwapChar_apply_eq_one_iff (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X)
    (A : ComplSet X.toSetIneq) (hA : A ∈ (pointedSwapChar X x₀).dom) :
    (pointedSwapChar X x₀).apply A hA = twoOne ↔ x₀ ∈ A.pos := A.charMap_eq_one_iff ⟨x₀, hA⟩
theorem pointedSwapChar_apply_eq_zero_iff (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X)
    (A : ComplSet X.toSetIneq) (hA : A ∈ (pointedSwapChar X x₀).dom) :
    (pointedSwapChar X x₀).apply A hA = twoZero ↔ x₀ ∈ A.neg := A.charMap_eq_zero_iff ⟨x₀, hA⟩

/-! ### Separation of swap algebras by swap characters -/

/-- A swap algebra `A` of type `(II)` is `Φ`-separated for `Φ ⊆ 𝑨^⊛` if simultaneous agreement of
every `𝒇 ∈ Φ` in domain and Boolean values on `a, b ∈ A` implies `a =_A b`. -/
def SwapAlgebraII.IsPhiSeparated (A : SwapAlgebraII.{u})
    (Φ : ExtSet (strExtBoolDualSetExtIneq A.toSetExtIneq).toBSet) : Prop :=
  ∀ ⦃a b : A⦄,
    (∀ f : StrExtBoolDual A.toSetIneq, f ∈ Φ →
      (a ∈ f.dom → b ∈ f.dom) ∧ (b ∈ f.dom → a ∈ f.dom) ∧
      (∀ (ha : a ∈ f.dom) (hb : b ∈ f.dom), twoSet.eqv (f.apply a ha) (f.apply b hb))) →
    A.eqv a b

/-- A swap algebra `A` of type `(II)` is separated if its swap characters `Â` separate the points
of `A`. -/
def SwapAlgebraII.IsSeparated (A : SwapAlgebraII.{u}) : Prop :=
  ∀ ⦃a b : A⦄,
    (∀ f : SwapChar A,
      (a ∈ f.dom → b ∈ f.dom) ∧ (b ∈ f.dom → a ∈ f.dom) ∧
      (∀ (ha : a ∈ f.dom) (hb : b ∈ f.dom), twoSet.eqv (f.apply a ha) (f.apply b hb))) →
    A.eqv a b

/-- Equivalence between `SwapAlgebraII.IsSeparated` and `Φ`-separation for `Φ = Â ⊆ 𝑨^⊛`. -/
theorem SwapAlgebraII.isSeparated_iff_isPhiSeparated (A : SwapAlgebraII.{u}) :
    A.IsSeparated ↔ A.IsPhiSeparated (swapCharExtSet A) :=
  ⟨fun hsep _ _ h ↦ hsep fun f ↦ h f.toStrExtPartialMap
     ⟨f.dom_isField, f.map_one', f.map_compl', f.map_sup'⟩,
   fun hphi _ _ h ↦ hphi fun f hf ↦ h ⟨f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩⟩

/-- Every separated swap algebra `A` of type `(II)` admits at least one swap character. -/
theorem SwapAlgebraII.IsSeparated.nonempty_swapChar {A : SwapAlgebraII.{u}}
    (hsep : A.IsSeparated) : Nonempty (SwapChar A) := by
  by_contra hemp
  exact A.ineq_irrefl_eqv (hsep fun f ↦ False.elim (hemp ⟨f⟩)) A.zero_ineq_one

/-- For any inhabited `X : SetExtIneq`, the swap algebra `ℰ^)( (X)` of type `(II)` is separated. -/
theorem complSetSwapAlgebraII_isSeparated (X : SetExtIneq.{u}) [Nonempty X] :
    (complSetSwapAlgebraII X).IsSeparated := by
  intro A B h
  have hpos : ∀ (C D : ComplSet X.toSetIneq),
      (∀ f : SwapChar (complSetSwapAlgebraII X),
        (C ∈ f.dom → D ∈ f.dom) ∧ (D ∈ f.dom → C ∈ f.dom) ∧
        (∀ (hC : C ∈ f.dom) (hD : D ∈ f.dom), twoSet.eqv (f.apply C hC) (f.apply D hD))) →
      C.pos ⊆ D.pos ∧ C.neg ⊆ D.neg := by
    intro C D hCD
    refine ⟨fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
    · have hC : C ∈ (pointedSwapChar X x₀).dom := Or.inl hx₀
      have hD : D ∈ (pointedSwapChar X x₀).dom := (hCD (pointedSwapChar X x₀)).1 hC
      have hval : (pointedSwapChar X x₀).apply C hC = (pointedSwapChar X x₀).apply D hD :=
        (twoSet_eqv_eq _ _).mp ((hCD (pointedSwapChar X x₀)).2.2 hC hD)
      exact (pointedSwapChar_apply_eq_one_iff X x₀ D hD).mp
        (hval.symm.trans (pointedSwapChar_apply_of_mem_pos X x₀ C hC hx₀))
    · have hC : C ∈ (pointedSwapChar X x₀).dom := Or.inr hx₀
      have hD : D ∈ (pointedSwapChar X x₀).dom := (hCD (pointedSwapChar X x₀)).1 hC
      have hval : (pointedSwapChar X x₀).apply C hC = (pointedSwapChar X x₀).apply D hD :=
        (twoSet_eqv_eq _ _).mp ((hCD (pointedSwapChar X x₀)).2.2 hC hD)
      exact (pointedSwapChar_apply_eq_zero_iff X x₀ D hD).mp
        (hval.symm.trans (pointedSwapChar_apply_of_mem_neg X x₀ C hC hx₀))
  have hAB := hpos A B h
  have hBA := hpos B A fun f ↦ ⟨(h f).2.1, (h f).1, fun hB hA ↦
    twoSet.eqv_symm ((h f).2.2 hA hB)⟩
  exact ⟨⟨hAB.1, hBA.2⟩, ⟨hBA.1, hAB.2⟩⟩

/-- Value-only agreement on shared character domains (`a, b ∈ dom(f) → f(a) = f(b)`) fails to
separate `(⦰_X, ⦰_X)` from `1_𝑿` in `ℰ^)( (X)`, motivating the domain-equivalence conjuncts in
`SwapAlgebraII.IsSeparated`. -/
theorem complSetSwapAlgebraII_not_valueOnly_separated (X : SetExtIneq.{u}) [hX : Nonempty X] :
    ∃ A B : ComplSet X.toSetIneq,
      (∀ f : SwapChar (complSetSwapAlgebraII X),
        ∀ (hA : A ∈ f.dom) (hB : B ∈ f.dom), twoSet.eqv (f.apply A hA) (f.apply B hB)) ∧
      ¬ (complSetSwapAlgebraII X).eqv A B := by
  let E : ComplSet X.toSetIneq :=
    ⟨strongEmpty X, strongEmpty X, fun x hx _ _ ↦ False.elim (X.not_ineq_self x hx)⟩
  refine ⟨E, ComplSet.oneX X, fun f hE _ ↦
    False.elim (f.not_mem_dom_of_eqv_compl_self (ComplSet.ext_iff_eqv.mp rfl) hE), fun hEqv ↦ ?_⟩
  obtain ⟨x₀⟩ := hX; exact X.not_ineq_self x₀ (hEqv.2.1 (X.eqv_refl x₀))

/-! ### Type-`(I)` swap characters and prime separation of squarefree `D_m` -/

/-- A swap character on a swap algebra `A` of type `(I)` is a strongly extensional `𝔻2`-valued
partial function on a type-`(I)` field of elements preserving `1`, `-`, and `∨`. -/
structure SwapCharI (A : SwapAlgebraI.{u}) : Type u
    extends StrExtPartialMap A.toSetIneq twoSet.toSetIneq where
  /-- The domain `dom(f)` is a type-`(I)` field of elements in `A`. -/
  dom_isField : IsFieldOfElemsI A dom
  /-- Preservation of `1`. -/
  map_one' : ∀ (h1 : A.one ∈ dom), twoSet.eqv (toPartialMap.apply A.one h1) twoOne
  /-- Preservation of `-`. -/
  map_compl' : ∀ (a : A) (ha : a ∈ dom) (hca : A.compl a ∈ dom),
    twoSet.eqv (toPartialMap.apply (A.compl a) hca) (twoSwap (toPartialMap.apply a ha))
  /-- Preservation of `∨`. -/
  map_sup' : ∀ (a b : A) (ha : a ∈ dom) (hb : b ∈ dom) (hab : A.sup a b ∈ dom),
    twoSet.eqv (toPartialMap.apply (A.sup a b) hab)
      (twoSup (toPartialMap.apply a ha) (toPartialMap.apply b hb))

/-- No `SwapCharI` contains a self-complementary element `-a =_A a` in its domain. -/
theorem SwapCharI.not_mem_dom_of_eqv_compl_self {A : SwapAlgebraI.{u}}
    (f : SwapCharI A) {a : A} (ha : A.eqv (A.compl a) a) : a ∉ f.dom := by
  intro hmem
  have hca := f.dom_isField.compl_mem hmem
  have hswap : twoSwap (f.toPartialMap.apply a hmem) = f.toPartialMap.apply a hmem :=
    (twoSet_eqv_eq _ _).mp <| twoSet.eqv_trans
      (twoSet.eqv_symm (f.map_compl' a hmem hca)) (f.toPartialMap.apply_eqv hca hmem ha)
  rcases twoElem_dichotomy (f.toPartialMap.apply a hmem) with h0 | h1
  · exact absurd (h0 ▸ hswap) (by decide)
  · exact absurd (h1 ▸ hswap) (by decide)

/-- Separation of a swap algebra `A` of type `(I)` by its swap characters `SwapCharI A`. -/
def SwapAlgebraI.IsSeparated (A : SwapAlgebraI.{u}) : Prop :=
  ∀ ⦃a b : A⦄,
    (∀ f : SwapCharI A,
      (a ∈ f.dom → b ∈ f.dom) ∧ (b ∈ f.dom → a ∈ f.dom) ∧
      (∀ (ha : a ∈ f.dom) (hb : b ∈ f.dom),
        twoSet.eqv (f.toPartialMap.apply a ha) (f.toPartialMap.apply b hb))) →
    A.eqv a b

/-- Total prime swap character `p̂ : D_m → 𝔻2` on `D_m` for squarefree `m > 1` and prime `p ∣ m`,
mapping `n ↦ 1` if `p ∣ n` and `n ↦ 0` otherwise. -/
def divisorPrimeSwapCharI (m : ℕ) (hm : 1 < m) (hsq : Squarefree m)
    (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : SwapCharI (divisorSwapAlgebraI m hm) where
  dom := ExtSet.univ (divisorSwapAlgebraI m hm).toBSet
  toBMap := ⟨fun a ↦ if p ∣ a.1.1 then twoOne else twoZero,
    fun a b (hab : a.1.1 = b.1.1) ↦ by simp only [hab]; exact twoSet.eqv_refl _⟩
  str_ext' a b hne hab := hne ((twoSet_eqv_eq _ _).mpr (by simp only [hab]))
  dom_isField := ⟨rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  map_one' _ := (twoSet_eqv_eq _ _).mpr <| by
    change (if p ∣ m then twoOne else twoZero) = twoOne; simp only [hpm, ↓reduceIte]
  map_compl' (a : DivisorCarrier m) _ _ := (twoSet_eqv_eq _ _).mpr <| by
    change (if p ∣ m / a.1 then twoOne else twoZero) =
      twoSwap (if p ∣ a.1 then twoOne else twoZero)
    have hmul : a.1 * (m / a.1) = m := Nat.mul_div_cancel' a.2
    have hiff : p ∣ m / a.1 ↔ ¬ p ∣ a.1 :=
      ⟨fun hdiv hda ↦ Nat.squarefree_iff_prime_squarefree.mp hsq p hp
        (hmul ▸ mul_dvd_mul hda hdiv),
       fun hnda ↦ (hp.dvd_mul.mp (hmul.symm ▸ hpm)).resolve_left hnda⟩
    by_cases hda : p ∣ a.1
    · have hndiv : ¬ p ∣ m / a.1 := fun hdiv ↦ hiff.mp hdiv hda
      simp only [hda, hndiv, ↓reduceIte, twoSwap_one]
    · have hdiv : p ∣ m / a.1 := hiff.mpr hda
      simp only [hda, hdiv, ↓reduceIte, twoSwap_zero]
  map_sup' (a b : DivisorCarrier m) _ _ _ := (twoSet_eqv_eq _ _).mpr <| by
    change (if p ∣ Nat.lcm a.1 b.1 then twoOne else twoZero) =
      twoSup (if p ∣ a.1 then twoOne else twoZero) (if p ∣ b.1 then twoOne else twoZero)
    have hlcm : p ∣ Nat.lcm a.1 b.1 ↔ p ∣ a.1 ∨ p ∣ b.1 :=
      ⟨fun h ↦ hp.dvd_mul.mp (dvd_trans h (Nat.lcm_dvd_mul a.1 b.1)),
       fun h ↦ h.elim (fun ha ↦ dvd_trans ha (Nat.dvd_lcm_left _ _))
         (fun hb ↦ dvd_trans hb (Nat.dvd_lcm_right _ _))⟩
    by_cases ha : p ∣ a.1 <;> by_cases hb : p ∣ b.1
    · have hl := hlcm.mpr (Or.inl ha); simp only [ha, hb, hl, ↓reduceIte]; rfl
    · have hl := hlcm.mpr (Or.inl ha); simp only [ha, hb, hl, ↓reduceIte]; rfl
    · have hl := hlcm.mpr (Or.inr hb); simp only [ha, hb, hl, ↓reduceIte]; rfl
    · have hnl : ¬ p ∣ Nat.lcm a.1 b.1 := fun hl ↦ (hlcm.mp hl).elim ha hb
      simp only [ha, hb, hnl, ↓reduceIte]; rfl

/-- For every squarefree integer `m > 1`, the divisor swap algebra `D_m` of type `(I)` is
separated by its prime swap characters. -/
theorem divisorSwapAlgebraI_isSeparated_of_squarefree (m : ℕ) (hm : 1 < m) (hsq : Squarefree m) :
    (divisorSwapAlgebraI m hm).IsSeparated := by
  intro a b h
  change a.1 = b.1
  refine (Nat.Squarefree.ext_iff (hsq.squarefree_of_dvd a.2) (hsq.squarefree_of_dvd b.2)).mpr ?_
  intro p hp
  by_cases hpm : p ∣ m
  · let fp := divisorPrimeSwapCharI m hm hsq p hp hpm
    have hval : (if p ∣ a.1 then twoOne else twoZero) = (if p ∣ b.1 then twoOne else twoZero) :=
      (twoSet_eqv_eq _ _).mp ((h fp).2.2 rfl rfl)
    by_cases ha : p ∣ a.1 <;> by_cases hb : p ∣ b.1 <;> simp_all
  · exact ⟨fun ha ↦ False.elim (hpm (dvd_trans ha a.2)),
      fun hb ↦ False.elim (hpm (dvd_trans hb b.2))⟩

/-! ### Composition and the category `(SwapAlg_II, PartSwapHom)` -/

/-- Total identity partial swap homomorphism `𝒊𝒅_A := (A, id_A) ∈ (𝑨, 𝑨)^`. -/
def PartSwapHom.id (A : SwapAlgebraII.{u}) : PartSwapHom A A where
  toStrExtPartialMap := StrExtPartialMap.id A.toSetIneq
  dom_isField := isFieldOfElems_univ A
  map_one' _ := A.eqv_refl A.one
  map_compl' a _ _ := A.eqv_refl (A.compl a)
  map_sup' a b _ _ _ := A.eqv_refl (A.sup a b)

@[simp] theorem PartSwapHom.dom_id (A : SwapAlgebraII.{u}) :
    (PartSwapHom.id A).dom = ExtSet.univ A.toBSet := rfl
@[simp] theorem PartSwapHom.id_apply (A : SwapAlgebraII.{u}) (a : A)
    (ha : a ∈ (PartSwapHom.id A).dom) : (PartSwapHom.id A).apply a ha = a := rfl

/-- The Boolean carrier `𝔻2` as a swap algebra of type `(II)` is separated. -/
theorem twoSwapAlgebraII_isSeparated : twoSwapAlgebraII.IsSeparated :=
  fun a b h ↦ (h (PartSwapHom.id twoSwapAlgebraII)).2.2 (twoSet.eqv_refl a) (twoSet.eqv_refl b)

/-- Composition `𝒈 ∘ 𝒉 ∈ (𝑨, 𝑪)^` of partial swap homomorphisms `𝒉 ∈ (𝑨, 𝑩)^` and `𝒈 ∈ (𝑩, 𝑪)^`. -/
def PartSwapHom.comp {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}} {C : SwapAlgebraII.{w}}
    (g : PartSwapHom B C) (h : PartSwapHom A B) : PartSwapHom A C where
  toStrExtPartialMap := g.toStrExtPartialMap.comp h.toStrExtPartialMap
  dom_isField := by
    refine ⟨?_, fun a ⟨ha, hga⟩ ↦ ?_, fun a b ↦
      ⟨fun ⟨hab, hgab⟩ ↦ ?_, fun ⟨⟨ha, hga⟩, ⟨hb, hgb⟩⟩ ↦ ?_⟩⟩
    · exact ⟨h.dom_isField.one_mem,
        g.dom.mem_of_eqv (B.eqv_symm (h.map_one h.dom_isField.one_mem)) g.dom_isField.one_mem⟩
    · have hca := h.dom_isField.compl_mem ha
      exact ⟨hca,
        g.dom.mem_of_eqv (B.eqv_symm (h.map_compl ha hca)) (g.dom_isField.compl_mem hga)⟩
    · obtain ⟨ha, hb⟩ := h.dom_isField.sup_mem_iff.mp hab
      obtain ⟨hga, hgb⟩ := g.dom_isField.sup_mem_iff.mp
        (g.dom.mem_of_eqv (h.map_sup ha hb hab) hgab)
      exact ⟨⟨ha, hga⟩, ⟨hb, hgb⟩⟩
    · have hab := h.dom_isField.sup_mem ha hb
      exact ⟨hab, g.dom.mem_of_eqv (B.eqv_symm (h.map_sup ha hb hab))
        (g.dom_isField.sup_mem hga hgb)⟩
  map_one' h1 :=
    C.eqv_trans (g.apply_eqv h1.choose_spec g.dom_isField.one_mem (h.map_one h1.choose))
      (g.map_one g.dom_isField.one_mem)
  map_compl' a ha hca := by
    have hcB := g.dom_isField.compl_mem ha.choose_spec
    exact C.eqv_trans (g.apply_eqv hca.choose_spec hcB (h.map_compl ha.choose hca.choose))
      (g.map_compl ha.choose_spec hcB)
  map_sup' a b ha hb hab := by
    have hsupB := g.dom_isField.sup_mem ha.choose_spec hb.choose_spec
    exact C.eqv_trans
      (g.apply_eqv hab.choose_spec hsupB (h.map_sup ha.choose hb.choose hab.choose))
      (g.map_sup ha.choose_spec hb.choose_spec hsupB)

@[simp] theorem PartSwapHom.mem_comp_dom {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    {C : SwapAlgebraII.{w}} (g : PartSwapHom B C) (h : PartSwapHom A B) (a : A) :
    a ∈ (g.comp h).dom ↔ ∃ ha : a ∈ h.dom, h.apply a ha ∈ g.dom := Iff.rfl
@[simp] theorem PartSwapHom.comp_apply {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    {C : SwapAlgebraII.{w}} (g : PartSwapHom B C) (h : PartSwapHom A B) (a : A)
    (ha : a ∈ h.dom) (hga : h.apply a ha ∈ g.dom) :
    (g.comp h).apply a ⟨ha, hga⟩ = g.apply (h.apply a ha) hga := rfl

private theorem partialMap_comp_le_comp {X : BSet.{u}} {Y : BSet.{v}} {Z : BSet.{w}}
    {f f' : PartialMap X Y} {g g' : PartialMap Y Z} (hf : f ≤ f') (hg : g ≤ g') :
    g.comp f ≤ g'.comp f' :=
  ⟨fun x ⟨hxf, hfg⟩ ↦ ⟨hf.1 hxf, hg.1 (g.dom.mem_of_eqv (hf.2 x hxf (hf.1 hxf)) hfg)⟩,
   fun x hx hx' ↦ Z.eqv_trans (hg.2 _ hx.choose_spec (hg.1 hx.choose_spec))
     (g'.apply_eqv _ hx'.choose_spec (hf.2 x hx.choose hx'.choose))⟩

/-- Congruence of `PartSwapHom.comp` under `PartSwapHom.Eqv`. -/
theorem PartSwapHom.comp_congr {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    {C : SwapAlgebraII.{w}} {g g' : PartSwapHom B C} {h h' : PartSwapHom A B}
    (hg : PartSwapHom.Eqv g g') (hh : PartSwapHom.Eqv h h') :
    PartSwapHom.Eqv (g.comp h) (g'.comp h') :=
  ⟨partialMap_comp_le_comp hh.1 hg.1, partialMap_comp_le_comp hh.2 hg.2⟩

/-- Left identity law `𝒊𝒅_B ∘ 𝒇 =_{(𝑨,𝑩)^} 𝒇` for partial swap homomorphisms. -/
theorem PartSwapHom.id_comp {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    (f : PartSwapHom A B) : PartSwapHom.Eqv ((PartSwapHom.id B).comp f) f :=
  ⟨⟨fun _ ⟨ha, _⟩ ↦ ha, fun a ha ha' ↦ f.apply_eqv ha.choose ha' (A.eqv_refl a)⟩,
   ⟨fun _ ha ↦ ⟨ha, B.eqv_refl _⟩, fun a ha ha' ↦ f.apply_eqv ha ha'.choose (A.eqv_refl a)⟩⟩

/-- Right identity law `𝒇 ∘ 𝒊𝒅_A =_{(𝑨,𝑩)^} 𝒇` for partial swap homomorphisms. -/
theorem PartSwapHom.comp_id {A : SwapAlgebraII.{u}} {B : SwapAlgebraII.{v}}
    (f : PartSwapHom A B) : PartSwapHom.Eqv (f.comp (PartSwapHom.id A)) f :=
  ⟨⟨fun _ ⟨_, ha⟩ ↦ ha, fun a ha ha' ↦ f.apply_eqv ha.choose_spec ha' (A.eqv_refl a)⟩,
   ⟨fun a ha ↦ ⟨A.eqv_refl a, ha⟩, fun a ha ha' ↦ f.apply_eqv ha ha'.choose_spec (A.eqv_refl a)⟩⟩

/-- Associativity `(𝒌 ∘ 𝒈) ∘ 𝒇 =_{(𝑨,𝑫)^} 𝒌 ∘ (𝒈 ∘ 𝒇)` of partial swap homomorphisms. -/
theorem PartSwapHom.comp_assoc {A B C D : SwapAlgebraII.{u}}
    (k : PartSwapHom C D) (g : PartSwapHom B C) (f : PartSwapHom A B) :
    PartSwapHom.Eqv ((k.comp g).comp f) (k.comp (g.comp f)) :=
  ⟨⟨fun _ ⟨hf, hg, hk⟩ ↦ ⟨⟨hf, hg⟩, hk⟩, fun _ _ _ ↦ D.eqv_refl _⟩,
   ⟨fun _ ⟨⟨hf, hg⟩, hk⟩ ↦ ⟨hf, hg, hk⟩, fun _ _ _ ↦ D.eqv_refl _⟩⟩

/-- Quotient hom-type `(𝑨, 𝑩)^ / =_{(𝑨,𝑩)^}` of morphisms in `(SwapAlg_II, PartSwapHom)`. -/
abbrev PartSwapHomHom (A B : SwapAlgebraII.{u}) : Type u := Quotient (PartSwapHom.setoid A B)

/-- Category `(SwapAlg_II, PartSwapHom)` of swap algebras of type `(II)` and partial swap
homomorphisms modulo `PartSwapHom.Eqv`. -/
instance instCategorySwapAlgebraII : CategoryTheory.Category SwapAlgebraII.{u} where
  Hom A B := PartSwapHomHom A B
  id A := Quotient.mk _ (PartSwapHom.id A)
  comp {A _ C} f g :=
    Quotient.liftOn₂ f g (fun f₀ g₀ ↦ Quotient.mk (PartSwapHom.setoid A C) (g₀.comp f₀))
      (fun _ _ _ _ hf hg ↦ Quotient.sound (PartSwapHom.comp_congr hg hf))
  id_comp f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound (PartSwapHom.comp_id f₀)
  comp_id f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound (PartSwapHom.id_comp f₀)
  assoc f g h :=
    Quotient.inductionOn₃ f g h fun f₀ g₀ h₀ ↦ Quotient.sound (PartSwapHom.comp_assoc h₀ g₀ f₀).symm

end Papers.arxiv_2606_08176

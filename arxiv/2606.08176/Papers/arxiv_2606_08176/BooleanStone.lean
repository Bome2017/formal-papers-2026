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
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.PrimeIdeal
public import Papers.arxiv_2606_08176.StoneCech
public import Papers.arxiv_2606_08176.StoneRepresentation

/-!
# Constructive Stone and Stone-Čech Theorems for Boolean Algebras

Section 11 of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone representations
for separated swap and Boolean algebras* (`arXiv:2606.08176`), together with canonical bridges to
`BooleanAlgebra`, `BoundedLatticeHom`, and `Order.Ideal.IsPrime`, statement-discrepancy
counterexamples, and intended-domain non-vacuity witnesses, formalized under standard Lean axioms.

## Main declarations

- `SetoidBoolHom`, `SetoidBoolChar`, `setoidBoolCharSetExtIneq`, `setoidBoolHomEquivPartSwapHom`,
  `setoidBoolCharEquivSwapChar`, `SetoidBooleanAlgebra.IsSeparated`, `pointedBoolChar`,
  `totalComplSet_isSeparated`: total Boolean homomorphisms, Boolean characters `Â`, equivalences
  with partial swap homomorphisms and swap characters, separation, and pointed characters.
- `stoneBoolComplSet`, `stoneBoolBMap`, `stoneTotalBoolHom`, `stone_representation_boolean`,
  `stoneQuotBoundedLatticeHom`, `stoneQuotBoundedLatticeHom_injective`: the Boolean Stone map into
  `Tot[ℰ^)( (Â)]`, the constructive Stone representation theorem, and quotient embedding.
- `sigmaBooleanAlgebra`, `sigmaBoolUnit`, `sigmaBoolCharLift`, `sigmaBoolCharDesc`,
  `setoidBoolCharEquivSigma`, `sigmaBooleanAlgebra_isSeparated`, `sigmaBoolHomLift`,
  `setoidBoolHomEquivSigma`, `CharBoolAlg`, `SepBoolAlg`, `embBoolFunctor`, `sigmaBoolFunctor`,
  `sigmaBoolAdjunction`, `instReflectiveEmbBoolFunctor`: the Stone-Čech Boolean algebra `σA`,
  universal properties, and the reflector adjunction `σ ⊣ Emb`.
- `setoidBoolCharEquivBoundedLatticeHom`, `boundedLatticeHomBoolEquivPrimeIdeal`,
  `ofBooleanAlgebra_isSeparated`: canonical bridges to `BoundedLatticeHom α Bool` and prime order
  ideals `{I : Order.Ideal α // I.IsPrime}`, plus separation of `ofBooleanAlgebra α`.
- `erratum_asymmetric_ineq_compl_not_disj`, `erratum_typeII_zeroX_inf_ne_zeroX`,
  `erratum_swap_without_zero_sup_counterexample`, `erratum_footnote15_prime_square_fields`,
  `erratum_empty_swapChar_sigma_degenerate`, `erratum_noncanonical_booleans_sigma_bool1_fails`,
  `erratum_sigmaHomLiftWeak_not_strExt`, `nonvacuity_strictly_partial_separated_swap`,
  `nonvacuity_unseparated_boolean_stone_cech`: statement-discrepancy counterexamples and
  intended-domain non-vacuity witnesses.

## Source correspondence

- Section 11: inline reductions of swap characters, separation, and pointed
  characters on Boolean algebras, and `\label{thm: scba}` `(i)`–`(vi)`.

## Formalization Notes

In `\label{thm: scba}` (`arXiv:2606.08176`), forming the non-degenerate Boolean algebra `σA`
(`0 ≠_{σA} 1`) and preserving `(bool_1)` in part `(iv)` use `[Nonempty (SetoidBoolChar A)]`
together with the canonical Boolean constants `(0_A, 1_A)`
(`erratum_empty_swapChar_sigma_degenerate`, `erratum_noncanonical_booleans_sigma_bool1_fails`).
Parts `(v)` and `(vi)` hold unconditionally for every separated `SetoidBooleanAlgebra` `B` because
every `SetoidBoolHom` is total and every separated `SetoidBooleanAlgebra` is character-strong.
-/

@[expose] public section
namespace Papers.arxiv_2606_08176
universe u v w

/-! ### Total Boolean homomorphisms, Boolean characters, and separation -/

/-- A total strongly extensional Boolean homomorphism `f : A → B` between setoid Boolean algebras,
preserving `1`, `-`, and `∨`. -/
@[ext] structure SetoidBoolHom (A : SetoidBooleanAlgebra.{u}) (B : SetoidBooleanAlgebra.{v}) :
    Type (max u v) extends StrExtMap A.toSetIneq B.toSetIneq where
  /-- Preservation of the top element `1` (`f(1_A) =_B 1_B`). -/
  map_one' : B.eqv (toStrExtMap A.one) B.one
  /-- Preservation of Boolean complement (`f(-a) =_B -f(a)`). -/
  map_compl' : ∀ a : A, B.eqv (toStrExtMap (A.compl a)) (B.compl (toStrExtMap a))
  /-- Preservation of binary join (`f(a ∨ b) =_B f(a) ∨ f(b)`). -/
  map_sup' : ∀ a b : A, B.eqv (toStrExtMap (A.sup a b))
    (B.sup (toStrExtMap a) (toStrExtMap b))

/-- Coercion of a `SetoidBoolHom` to an ordinary function `A → B`. -/
instance instCoeFunSetoidBoolHom (A : SetoidBooleanAlgebra.{u}) (B : SetoidBooleanAlgebra.{v}) :
    CoeFun (SetoidBoolHom A B) (fun _ ↦ A → B) := ⟨fun f ↦ f.toStrExtMap⟩

section SetoidBoolHomAPI
variable {A : SetoidBooleanAlgebra.{u}} {B : SetoidBooleanAlgebra.{v}}
  {C : SetoidBooleanAlgebra.{w}}
/-- Underlying `TotalSwapHom` of a `SetoidBoolHom`. -/
def SetoidBoolHom.toTotalSwapHom (f : SetoidBoolHom A B) :
    TotalSwapHom A.toSwapAlgebraII B.toSwapAlgebraII :=
  ⟨f.toBMap, f.map_one', f.map_compl', f.map_sup'⟩
@[simp] theorem SetoidBoolHom.toTotalSwapHom_apply (f : SetoidBoolHom A B) (a : A) :
    f.toTotalSwapHom a = f a := rfl
/-- Setoid congruence of `f : SetoidBoolHom A B`. -/
theorem SetoidBoolHom.map_eqv (f : SetoidBoolHom A B) {a a' : A} (h : A.eqv a a') :
    B.eqv (f a) (f a') := f.toBMap.map_eqv h
/-- Strong extensionality of `f : SetoidBoolHom A B`. -/
theorem SetoidBoolHom.str_ext (f : SetoidBoolHom A B) {a a' : A} (h : B.ineq (f a) (f a')) :
    A.ineq a a' := f.toStrExtMap.str_ext h
/-- Preservation of `1` by `f : SetoidBoolHom A B`. -/
theorem SetoidBoolHom.map_one (f : SetoidBoolHom A B) : B.eqv (f A.one) B.one := f.map_one'
/-- Preservation of `-` by `f : SetoidBoolHom A B`. -/
theorem SetoidBoolHom.map_compl (f : SetoidBoolHom A B) (a : A) :
    B.eqv (f (A.compl a)) (B.compl (f a)) := f.map_compl' a
/-- Preservation of `∨` by `f : SetoidBoolHom A B`. -/
theorem SetoidBoolHom.map_sup (f : SetoidBoolHom A B) (a b : A) :
    B.eqv (f (A.sup a b)) (B.sup (f a) (f b)) := f.map_sup' a b
/-- Preservation of `0` by `f : SetoidBoolHom A B`. -/
theorem SetoidBoolHom.map_zero (f : SetoidBoolHom A B) : B.eqv (f A.zero) B.zero :=
  f.toTotalSwapHom.map_zero
/-- Preservation of `∧` by `f : SetoidBoolHom A B`. -/
theorem SetoidBoolHom.map_inf (f : SetoidBoolHom A B) (a b : A) :
    B.eqv (f (A.inf a b)) (B.inf (f a) (f b)) := f.toTotalSwapHom.map_inf a b
/-- Identity Boolean homomorphism `id_A : A → A`. -/
def SetoidBoolHom.id (A : SetoidBooleanAlgebra.{u}) : SetoidBoolHom A A :=
  ⟨StrExtMap.id A.toSetIneq, A.eqv_refl A.one, fun a ↦ A.eqv_refl (A.compl a),
   fun a b ↦ A.eqv_refl (A.sup a b)⟩
@[simp] theorem SetoidBoolHom.id_apply (A : SetoidBooleanAlgebra.{u}) (a : A) :
    SetoidBoolHom.id A a = a := rfl
/-- Composition `g ∘ f` of total Boolean homomorphisms. -/
def SetoidBoolHom.comp (g : SetoidBoolHom B C) (f : SetoidBoolHom A B) : SetoidBoolHom A C :=
  ⟨g.toStrExtMap.comp f.toStrExtMap, C.eqv_trans (g.map_eqv f.map_one) g.map_one,
   fun a ↦ C.eqv_trans (g.map_eqv (f.map_compl a)) (g.map_compl (f a)),
   fun a b ↦ C.eqv_trans (g.map_eqv (f.map_sup a b)) (g.map_sup (f a) (f b))⟩
@[simp] theorem SetoidBoolHom.comp_apply (g : SetoidBoolHom B C) (f : SetoidBoolHom A B) (a : A) :
    g.comp f a = g (f a) := rfl
/-- Pointwise equality `f = g` of Boolean homomorphisms. -/
def SetoidBoolHom.Eqv (f g : SetoidBoolHom A B) : Prop := ∀ a : A, B.eqv (f a) (g a)
/-- Reflexivity of `SetoidBoolHom.Eqv`. -/
@[refl] theorem SetoidBoolHom.eqv_refl (f : SetoidBoolHom A B) : SetoidBoolHom.Eqv f f :=
  fun a ↦ B.eqv_refl (f a)
/-- Symmetry of `SetoidBoolHom.Eqv`. -/
@[symm] theorem SetoidBoolHom.eqv_symm {f g : SetoidBoolHom A B} (h : SetoidBoolHom.Eqv f g) :
    SetoidBoolHom.Eqv g f := fun a ↦ B.eqv_symm (h a)
/-- Transitivity of `SetoidBoolHom.Eqv`. -/
theorem SetoidBoolHom.eqv_trans {f g h : SetoidBoolHom A B}
    (h₁ : SetoidBoolHom.Eqv f g) (h₂ : SetoidBoolHom.Eqv g h) : SetoidBoolHom.Eqv f h :=
  fun a ↦ B.eqv_trans (h₁ a) (h₂ a)
/-- Congruence of `SetoidBoolHom.comp` with respect to `SetoidBoolHom.Eqv`. -/
theorem SetoidBoolHom.comp_congr {g g' : SetoidBoolHom B C} {f f' : SetoidBoolHom A B}
    (hg : SetoidBoolHom.Eqv g g') (hf : SetoidBoolHom.Eqv f f') :
    SetoidBoolHom.Eqv (g.comp f) (g'.comp f') := fun a ↦ C.eqv_trans (hg (f a)) (g'.map_eqv (hf a))
/-- Setoid on `SetoidBoolHom A B` induced by pointwise equality. -/
def SetoidBoolHom.setoid (A : SetoidBooleanAlgebra.{u}) (B : SetoidBooleanAlgebra.{v}) :
    Setoid (SetoidBoolHom A B) :=
  ⟨SetoidBoolHom.Eqv, ⟨SetoidBoolHom.eqv_refl, SetoidBoolHom.eqv_symm, SetoidBoolHom.eqv_trans⟩⟩
/-- Bishop set `(A, B)^` of total Boolean homomorphisms from `A` to `B`. -/
abbrev SetoidBoolHom.bset (A : SetoidBooleanAlgebra.{u}) (B : SetoidBooleanAlgebra.{v}) :
    BSet.{max u v} := ⟨SetoidBoolHom A B, SetoidBoolHom.setoid A B⟩
/-- A Boolean homomorphism `f : A → B` is a Boolean embedding if `f(a) =_B f(b) → a =_A b`. -/
def SetoidBoolHom.IsEmbedding (f : SetoidBoolHom A B) : Prop := f.toBMap.IsEmbedding
@[simp] theorem SetoidBoolHom.isEmbedding_iff (f : SetoidBoolHom A B) :
    f.IsEmbedding ↔ ∀ ⦃a b : A⦄, B.eqv (f a) (f b) → A.eqv a b := Iff.rfl
/-- View `f : SetoidBoolHom A B` as a strongly extensional `PartSwapHom` defined on `univ`. -/
def SetoidBoolHom.toPartSwapHom (f : SetoidBoolHom A B) :
    PartSwapHom A.toSwapAlgebraII B.toSwapAlgebraII := f.toTotalSwapHom.toPartSwapHom f.str_ext'
@[simp] theorem SetoidBoolHom.dom_toPartSwapHom (f : SetoidBoolHom A B) :
    f.toPartSwapHom.dom = ExtSet.univ A.toBSet := rfl
@[simp] theorem SetoidBoolHom.toPartSwapHom_apply (f : SetoidBoolHom A B) (a : A)
    (ha : a ∈ f.toPartSwapHom.dom) : f.toPartSwapHom.apply a ha = f a := rfl
/-- Every `PartSwapHom` between setoid Boolean algebras is total and induces a `SetoidBoolHom`. -/
def SetoidBoolHom.ofPartSwapHom (g : PartSwapHom A.toSwapAlgebraII B.toSwapAlgebraII) :
    SetoidBoolHom A B :=
  have hmem : ∀ a : A, a ∈ g.dom := fun a ↦
    (A.eq_univ_of_isFieldOfElems g.dom_isField).2 (A.eqv_refl a)
  { toBMap := ⟨fun a ↦ g.apply a (hmem a), fun a a' ha ↦ g.apply_eqv (hmem a) (hmem a') ha⟩
    str_ext' := fun a a' hi ↦ g.str_ext (hmem a) (hmem a') hi
    map_one' := g.map_one (hmem A.one)
    map_compl' := fun a ↦ g.map_compl (hmem a) (hmem (A.compl a))
    map_sup' := fun a b ↦ g.map_sup (hmem a) (hmem b) (hmem (A.sup a b)) }
@[simp] theorem SetoidBoolHom.ofPartSwapHom_apply
    (g : PartSwapHom A.toSwapAlgebraII B.toSwapAlgebraII) (a : A) (ha : a ∈ g.dom) :
    B.eqv (SetoidBoolHom.ofPartSwapHom g a) (g.apply a ha) := g.apply_eqv _ ha (A.eqv_refl a)
end SetoidBoolHomAPI

/-- Equivalence `SetoidBoolHom(A, B) =_{𝕍_0} PartSwapHom(A, B)` reflecting the collapse of every
field of elements in `A` to `A` itself. -/
def setoidBoolHomEquivPartSwapHom (A : SetoidBooleanAlgebra.{u}) (B : SetoidBooleanAlgebra.{v}) :
    BSetEquiv (SetoidBoolHom.bset A B) (PartSwapHom.bset A.toSwapAlgebraII B.toSwapAlgebraII) where
  toFun := ⟨SetoidBoolHom.toPartSwapHom, fun _ _ hfg ↦
    ⟨⟨fun _ _ ↦ A.eqv_refl _, fun a _ _ ↦ hfg a⟩,
     ⟨fun _ _ ↦ A.eqv_refl _, fun a _ _ ↦ B.eqv_symm (hfg a)⟩⟩⟩
  invFun := ⟨SetoidBoolHom.ofPartSwapHom, fun f _ hfg a ↦
    let hfa := (A.eq_univ_of_isFieldOfElems f.dom_isField).2 (A.eqv_refl a)
    hfg.1.2 a hfa (hfg.1.1 hfa)⟩
  left_inv f a := B.eqv_refl (f a)
  right_inv g :=
    let hmem : ∀ a : A, a ∈ g.dom := fun a ↦
      (A.eq_univ_of_isFieldOfElems g.dom_isField).2 (A.eqv_refl a)
    ⟨⟨fun a _ ↦ hmem a, fun a _ ha ↦ g.apply_eqv (hmem a) ha (A.eqv_refl a)⟩,
      ⟨fun a _ ↦ A.eqv_refl a, fun a ha _ ↦ g.apply_eqv (hmem a) ha (A.eqv_refl a)⟩⟩
@[simp] theorem setoidBoolHomEquivPartSwapHom_toFun_apply {A : SetoidBooleanAlgebra.{u}}
    {B : SetoidBooleanAlgebra.{v}} (f : SetoidBoolHom A B) :
    (setoidBoolHomEquivPartSwapHom A B).toFun f = f.toPartSwapHom := rfl
@[simp] theorem setoidBoolHomEquivPartSwapHom_invFun_apply {A : SetoidBooleanAlgebra.{u}}
    {B : SetoidBooleanAlgebra.{v}} (g : PartSwapHom A.toSwapAlgebraII B.toSwapAlgebraII) :
    (setoidBoolHomEquivPartSwapHom A B).invFun g = SetoidBoolHom.ofPartSwapHom g := rfl

/-- A Boolean character `f ∈ Â` on a setoid Boolean algebra `A` is a total Boolean homomorphism
into `𝔻2`. -/
abbrev SetoidBoolChar (A : SetoidBooleanAlgebra.{u}) : Type u :=
  SetoidBoolHom A twoSetoidBooleanAlgebra

section SetoidBoolCharAPI
variable {A : SetoidBooleanAlgebra.{u}}
@[simp] theorem SetoidBoolChar.apply_one (f : SetoidBoolChar A) : f A.one = twoOne :=
  (twoSet_eqv_eq _ _).mp f.map_one
@[simp] theorem SetoidBoolChar.apply_zero (f : SetoidBoolChar A) : f A.zero = twoZero :=
  (twoSet_eqv_eq _ _).mp f.map_zero
@[simp] theorem SetoidBoolChar.apply_compl (f : SetoidBoolChar A) (a : A) :
    f (A.compl a) = twoSwap (f a) := (twoSet_eqv_eq _ _).mp (f.map_compl a)
@[simp] theorem SetoidBoolChar.apply_sup (f : SetoidBoolChar A) (a b : A) :
    f (A.sup a b) = twoSup (f a) (f b) := (twoSet_eqv_eq _ _).mp (f.map_sup a b)
@[simp] theorem SetoidBoolChar.apply_inf (f : SetoidBoolChar A) (a b : A) :
    f (A.inf a b) = twoInf (f a) (f b) := (twoSet_eqv_eq _ _).mp (f.map_inf a b)
end SetoidBoolCharAPI

/-- Set with extensional inequality `Â` of Boolean characters on `A`, with `f ≠_{Â} g` witnessed by
`∃ a : A, f(a) ≠_{𝔻2} g(a)`. -/
abbrev setoidBoolCharSetExtIneq (A : SetoidBooleanAlgebra.{u}) : SetExtIneq.{u} where
  toBSet := SetoidBoolHom.bset A twoSetoidBooleanAlgebra
  ineq f g := ∃ a : A, twoSet.ineq (f a) (g a)
  ineq_irrefl_eqv := fun _ _ hfg ⟨a, hne⟩ ↦ twoSet.ineq_irrefl_eqv (hfg a) hne
  ineq_symm' := fun _ _ ⟨a, hne⟩ ↦ ⟨a, twoSet.ineq_symm hne⟩
  ineq_ext' := fun _ _ _ _ hf hg ⟨a, hne⟩ ↦ ⟨a, twoSet.ineq_congr (hf a) (hg a) hne⟩
@[simp] theorem setoidBoolCharSetExtIneq_ineq {A : SetoidBooleanAlgebra.{u}}
    (f g : SetoidBoolChar A) :
    (setoidBoolCharSetExtIneq A).ineq f g ↔ ∃ a : A, twoSet.ineq (f a) (g a) := Iff.rfl

/-- Equivalence `SetoidBoolChar A =_{𝕍_0} SwapChar A.toSwapAlgebraII` identifying Boolean
characters with swap characters on `A`. -/
def setoidBoolCharEquivSwapChar (A : SetoidBooleanAlgebra.{u}) :
    BSetEquiv (setoidBoolCharSetExtIneq A).toBSet (swapCharSetExtIneq A.toSwapAlgebraII).toBSet :=
  setoidBoolHomEquivPartSwapHom A twoSetoidBooleanAlgebra
@[simp] theorem setoidBoolCharEquivSwapChar_toFun_apply {A : SetoidBooleanAlgebra.{u}}
    (f : SetoidBoolChar A) : (setoidBoolCharEquivSwapChar A).toFun f = f.toPartSwapHom := rfl
@[simp] theorem setoidBoolCharEquivSwapChar_invFun_apply {A : SetoidBooleanAlgebra.{u}}
    (g : SwapChar A.toSwapAlgebraII) :
    (setoidBoolCharEquivSwapChar A).invFun g = SetoidBoolHom.ofPartSwapHom g := rfl

/-- `setoidBoolCharEquivSwapChar A` preserves and reflects strong inequality `≠_{Â}`. -/
theorem setoidBoolCharEquivSwapChar_ineq_iff (A : SetoidBooleanAlgebra.{u})
    (f g : SetoidBoolChar A) :
    (swapCharSetExtIneq A.toSwapAlgebraII).ineq
        ((setoidBoolCharEquivSwapChar A).toFun f) ((setoidBoolCharEquivSwapChar A).toFun g) ↔
      (setoidBoolCharSetExtIneq A).ineq f g := by
  simp only [setoidBoolCharEquivSwapChar_toFun_apply]
  refine ⟨?_, fun ⟨a, hne⟩ ↦ ⟨a, Or.inr (Or.inr ⟨A.eqv_refl a, A.eqv_refl a, hne⟩)⟩⟩
  rintro ⟨a, ⟨_, hgb⟩ | ⟨_, hfa⟩ | ⟨_, _, hne⟩⟩
  · exact False.elim (A.not_ineq_self a (hgb (A.eqv_refl a)))
  · exact False.elim (A.not_ineq_self a (hfa (A.eqv_refl a)))
  · exact ⟨a, hne⟩

/-- Simplified separation condition on a setoid Boolean algebra `A`:
`∀ a b ∈ A, (∀ f ∈ Â, f(a) =_{𝔻2} f(b)) → a =_A b`. -/
def SetoidBooleanAlgebra.IsSeparated (A : SetoidBooleanAlgebra.{u}) : Prop :=
  ∀ ⦃a b : A⦄, (∀ f : SetoidBoolChar A, twoSet.eqv (f a) (f b)) → A.eqv a b

/-- Equivalence between `SetoidBooleanAlgebra.IsSeparated` and swap-algebra separation of
`A.toSwapAlgebraII`. -/
@[simp] theorem SetoidBooleanAlgebra.isSeparated_iff (A : SetoidBooleanAlgebra.{u}) :
    A.IsSeparated ↔ A.toSwapAlgebraII.IsSeparated := by
  refine ⟨fun hsep a b h ↦ hsep fun f ↦ (h f.toPartSwapHom).2.2 (A.eqv_refl a) (A.eqv_refl b),
    fun hsep a b h ↦ hsep fun g ↦
      ⟨fun _ ↦ A.mem_swapChar_dom g b, fun _ ↦ A.mem_swapChar_dom g a, fun ha hb ↦ ?_⟩⟩
  exact twoSet.eqv_trans
    (twoSet.eqv_symm (SetoidBoolHom.ofPartSwapHom_apply (B := twoSetoidBooleanAlgebra) g a ha))
    (twoSet.eqv_trans (h (SetoidBoolHom.ofPartSwapHom g))
      (SetoidBoolHom.ofPartSwapHom_apply (B := twoSetoidBooleanAlgebra) g b hb))

/-- Every separated setoid Boolean algebra `A` admits at least one Boolean character. -/
theorem SetoidBooleanAlgebra.IsSeparated.nonempty_char {A : SetoidBooleanAlgebra.{u}}
    (hsep : A.IsSeparated) : Nonempty (SetoidBoolChar A) :=
  let ⟨g⟩ := ((A.isSeparated_iff).mp hsep).nonempty_swapChar; ⟨SetoidBoolHom.ofPartSwapHom g⟩

/-- Pointed total Boolean character `x̂₀ : Tot[ℰ^)( (X)] → 𝔻2` mapping a total complemented subset
`𝑨 = (A¹, A⁰)` to `1` if `x₀ ∈ A¹` and to `0` if `x₀ ∈ A⁰`. -/
noncomputable def pointedBoolChar (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X) :
    SetoidBoolChar (complSetSwapAlgebraII X).totalSetoidBooleanAlgebra :=
  have hmem : ∀ A : (complSetSwapAlgebraII X).totalSetoidBooleanAlgebra, x₀ ∈ A.1.dom := fun A ↦
    ((ComplSet.isTotal_iff A.1).mp ((complSetSwapAlgebraII_isTotalElem_iff X A.1).mp A.2)) x₀
  { toBMap := ⟨fun A ↦ (pointedSwapChar X x₀).apply A.1 (hmem A),
      fun A B hAB ↦ (pointedSwapChar X x₀).apply_eqv (hmem A) (hmem B) hAB⟩
    str_ext' := fun A B hne ↦ (pointedSwapChar X x₀).str_ext (hmem A) (hmem B) hne
    map_one' := (pointedSwapChar X x₀).map_one _
    map_compl' := fun A ↦ (pointedSwapChar X x₀).map_compl (hmem A) _
    map_sup' := fun A B ↦ (pointedSwapChar X x₀).map_sup (hmem A) (hmem B) _ }
@[simp] theorem pointedBoolChar_apply_of_mem_pos (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X)
    (A : (complSetSwapAlgebraII X).totalSetoidBooleanAlgebra) (hp : x₀ ∈ A.1.pos) :
    pointedBoolChar X x₀ A = twoOne := pointedSwapChar_apply_of_mem_pos X x₀ A.1 _ hp
@[simp] theorem pointedBoolChar_apply_of_mem_neg (X : SetExtIneq.{u}) [Nonempty X] (x₀ : X)
    (A : (complSetSwapAlgebraII X).totalSetoidBooleanAlgebra) (hn : x₀ ∈ A.1.neg) :
    pointedBoolChar X x₀ A = twoZero := pointedSwapChar_apply_of_mem_neg X x₀ A.1 _ hn

/-- For every inhabited `X : SetExtIneq`, the Boolean algebra `Tot[ℰ^)( (X)]` of total complemented
subsets of `X` is separated, proved directly using `pointedBoolChar`. -/
theorem totalComplSet_isSeparated (X : SetExtIneq.{u}) [Nonempty X] :
    (complSetSwapAlgebraII X).totalSetoidBooleanAlgebra.IsSeparated := by
  intro A B h
  have hsub : ∀ (C D : (complSetSwapAlgebraII X).totalSetoidBooleanAlgebra),
      (∀ f : SetoidBoolChar (complSetSwapAlgebraII X).totalSetoidBooleanAlgebra,
        twoSet.eqv (f C) (f D)) → C.1.pos ⊆ D.1.pos ∧ C.1.neg ⊆ D.1.neg := fun C D hCD ↦ by
    refine ⟨fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
    · have hval := ((twoSet_eqv_eq _ _).mp (hCD (pointedBoolChar X x₀))).symm.trans
        (pointedBoolChar_apply_of_mem_pos X x₀ C hx₀)
      exact (((ComplSet.isTotal_iff D.1).mp
        ((complSetSwapAlgebraII_isTotalElem_iff X D.1).mp D.2)) x₀).elim id fun hn ↦
        False.elim (twoZero_ne_twoOne
          ((pointedBoolChar_apply_of_mem_neg X x₀ D hn).symm.trans hval))
    · have hval := ((twoSet_eqv_eq _ _).mp (hCD (pointedBoolChar X x₀))).symm.trans
        (pointedBoolChar_apply_of_mem_neg X x₀ C hx₀)
      exact (((ComplSet.isTotal_iff D.1).mp
        ((complSetSwapAlgebraII_isTotalElem_iff X D.1).mp D.2)) x₀).elim (fun hp ↦
        False.elim (twoOne_ne_twoZero
          ((pointedBoolChar_apply_of_mem_pos X x₀ D hp).symm.trans hval))) id
  have hAB := hsub A B h; have hBA := hsub B A fun f ↦ twoSet.eqv_symm (h f)
  exact ⟨⟨hAB.1, hBA.2⟩, ⟨hBA.1, hAB.2⟩⟩

/-! ### Constructive Stone representation theorem for separated Boolean algebras -/

/-- Positive Stone subset `Stone¹(a) := {f ∈ Â | f(a) =_{𝔻2} 1}` of Boolean characters on `A`. -/
def stoneBoolPos (A : SetoidBooleanAlgebra.{u}) (a : A) :
    ExtSet (setoidBoolCharSetExtIneq A).toBSet :=
  ⟨fun f ↦ f a = twoOne, fun _ _ hfg hfa ↦ ((twoSet_eqv_eq _ _).mp (hfg a)).symm.trans hfa⟩
@[simp] theorem mem_stoneBoolPos {A : SetoidBooleanAlgebra.{u}} (a : A) (f : SetoidBoolChar A) :
    f ∈ stoneBoolPos A a ↔ f a = twoOne := Iff.rfl
/-- Negative Stone subset `Stone⁰(a) := {g ∈ Â | g(a) =_{𝔻2} 0}` of Boolean characters on `A`. -/
def stoneBoolNeg (A : SetoidBooleanAlgebra.{u}) (a : A) :
    ExtSet (setoidBoolCharSetExtIneq A).toBSet :=
  ⟨fun g ↦ g a = twoZero, fun _ _ hfg hga ↦ ((twoSet_eqv_eq _ _).mp (hfg a)).symm.trans hga⟩
@[simp] theorem mem_stoneBoolNeg {A : SetoidBooleanAlgebra.{u}} (a : A) (g : SetoidBoolChar A) :
    g ∈ stoneBoolNeg A a ↔ g a = twoZero := Iff.rfl
/-- Strong disjointness `Stone¹(a) )( Stone⁰(a)` in `setoidBoolCharSetExtIneq A`. -/
theorem stoneBoolPos_strDisjoint_stoneBoolNeg (A : SetoidBooleanAlgebra.{u}) (a : A) :
    StrDisjoint (setoidBoolCharSetExtIneq A).toSetIneq (stoneBoolPos A a) (stoneBoolNeg A a) :=
  fun _ hf _ hg ↦ ⟨a, by rw [hf, hg]; decide⟩
/-- Boolean Stone complemented subset `𝐒𝐭𝐨𝐧𝐞(a) := (Stone¹(a), Stone⁰(a)) ∈ ℰ^)( (Â)`. -/
def stoneBoolComplSet (A : SetoidBooleanAlgebra.{u}) (a : A) :
    ComplSet (setoidBoolCharSetExtIneq A).toSetIneq :=
  ⟨stoneBoolPos A a, stoneBoolNeg A a, stoneBoolPos_strDisjoint_stoneBoolNeg A a⟩
@[simp] theorem pos_stoneBoolComplSet (A : SetoidBooleanAlgebra.{u}) (a : A) :
    (stoneBoolComplSet A a).pos = stoneBoolPos A a := rfl
@[simp] theorem neg_stoneBoolComplSet (A : SetoidBooleanAlgebra.{u}) (a : A) :
    (stoneBoolComplSet A a).neg = stoneBoolNeg A a := rfl

/-- Compatibility of `stoneBoolComplSet A a` with `stoneComplSet A.toSwapAlgebraII a` along
`setoidBoolCharEquivSwapChar`. -/
theorem mem_stoneBoolComplSet_iff_stoneComplSet (A : SetoidBooleanAlgebra.{u}) (a : A)
    (f : SetoidBoolChar A) :
    (f ∈ (stoneBoolComplSet A a).pos ↔
      (setoidBoolCharEquivSwapChar A).toFun f ∈ (stoneComplSet A.toSwapAlgebraII a).pos) ∧
    (f ∈ (stoneBoolComplSet A a).neg ↔
      (setoidBoolCharEquivSwapChar A).toFun f ∈ (stoneComplSet A.toSwapAlgebraII a).neg) :=
  ⟨⟨fun h ↦ ⟨A.eqv_refl a, h⟩, fun ⟨_, h⟩ ↦ h⟩, ⟨fun h ↦ ⟨A.eqv_refl a, h⟩, fun ⟨_, h⟩ ↦ h⟩⟩
/-- Every `a : A` maps to a total complemented subset `stoneBoolComplSet A a`. -/
theorem stoneBoolComplSet_isTotal (A : SetoidBooleanAlgebra.{u}) (a : A) :
    (stoneBoolComplSet A a).IsTotal :=
  (ComplSet.isTotal_iff _).mpr fun f ↦ (twoElem_dichotomy (f a)).symm
/-- Congruence of `stoneBoolComplSet A` with respect to `=_A`. -/
theorem stoneBoolComplSet_congr {A : SetoidBooleanAlgebra.{u}} {a b : A} (hab : A.eqv a b) :
    stoneBoolComplSet A a = stoneBoolComplSet A b :=
  ComplSet.ext
    (fun f ↦ by change f a = twoOne ↔ f b = twoOne; rw [(twoSet_eqv_eq _ _).mp (f.map_eqv hab)])
    (fun g ↦ by change g a = twoZero ↔ g b = twoZero; rw [(twoSet_eqv_eq _ _).mp (g.map_eqv hab)])
/-- Preservation of `1_A` by `stoneBoolComplSet`. -/
@[simp] theorem stoneBoolComplSet_one (A : SetoidBooleanAlgebra.{u}) :
    stoneBoolComplSet A A.one = ComplSet.oneX (setoidBoolCharSetExtIneq A) :=
  ComplSet.ext (fun f ↦ ⟨fun _ ↦ f.eqv_refl, fun _ ↦ SetoidBoolChar.apply_one f⟩)
    (fun g ↦ ⟨fun hg0 ↦
        False.elim (twoOne_ne_twoZero ((SetoidBoolChar.apply_one g).symm.trans hg0)),
      fun hg ↦ False.elim ((setoidBoolCharSetExtIneq A).not_ineq_self g hg)⟩)
/-- Preservation of `-` by `stoneBoolComplSet`. -/
@[simp] theorem stoneBoolComplSet_compl (A : SetoidBooleanAlgebra.{u}) (a : A) :
    stoneBoolComplSet A (A.compl a) = -(stoneBoolComplSet A a) :=
  have hc := stoneComplSet_compl A.toSwapAlgebraII a
  ComplSet.ext
    (fun f ↦ (mem_stoneBoolComplSet_iff_stoneComplSet A (A.compl a) f).1.trans <|
      (iff_of_eq (congrArg (fun C ↦ (setoidBoolCharEquivSwapChar A).toFun f ∈ C.pos) hc)).trans
        (mem_stoneBoolComplSet_iff_stoneComplSet A a f).2.symm)
    (fun g ↦ (mem_stoneBoolComplSet_iff_stoneComplSet A (A.compl a) g).2.trans <|
      (iff_of_eq (congrArg (fun C ↦ (setoidBoolCharEquivSwapChar A).toFun g ∈ C.neg) hc)).trans
        (mem_stoneBoolComplSet_iff_stoneComplSet A a g).1.symm)
/-- Preservation of `0_A` by `stoneBoolComplSet`. -/
@[simp] theorem stoneBoolComplSet_zero (A : SetoidBooleanAlgebra.{u}) :
    stoneBoolComplSet A A.zero = ComplSet.zeroX (setoidBoolCharSetExtIneq A) := by
  have h0 : A.eqv A.zero (A.compl A.one) := A.eqv_symm A.toSwapAlgebra.compl_one
  rw [stoneBoolComplSet_congr h0, stoneBoolComplSet_compl, stoneBoolComplSet_one]; rfl
/-- Preservation of `∨` by `stoneBoolComplSet`. -/
@[simp] theorem stoneBoolComplSet_sup (A : SetoidBooleanAlgebra.{u}) (a b : A) :
    stoneBoolComplSet A (A.sup a b) = stoneBoolComplSet A a ⊔ stoneBoolComplSet A b := by
  have hs := stoneComplSet_sup A.toSwapAlgebraII a b
  have hm := mem_stoneBoolComplSet_iff_stoneComplSet A
  refine ComplSet.ext (fun f ↦ ?_) (fun g ↦ ?_)
  · refine (hm (A.sup a b) f).1.trans
      ((iff_of_eq (congrArg (fun C ↦ (setoidBoolCharEquivSwapChar A).toFun f ∈ C.pos) hs)).trans ?_)
    exact Iff.symm (by
      change (_ ∧ _ ∨ _ ∧ _) ∨ _ ∧ _ ↔ (_ ∧ _ ∨ _ ∧ _) ∨ _ ∧ _
      rw [(hm a f).1, (hm a f).2, (hm b f).1, (hm b f).2])
  · refine (hm (A.sup a b) g).2.trans
      ((iff_of_eq (congrArg (fun C ↦ (setoidBoolCharEquivSwapChar A).toFun g ∈ C.neg) hs)).trans ?_)
    exact Iff.symm (by change _ ∧ _ ↔ _ ∧ _; rw [(hm a g).2, (hm b g).2])
/-- Preservation of `∧` by `stoneBoolComplSet`. -/
@[simp] theorem stoneBoolComplSet_inf (A : SetoidBooleanAlgebra.{u}) (a b : A) :
    stoneBoolComplSet A (A.inf a b) = stoneBoolComplSet A a ⊓ stoneBoolComplSet A b := by
  have hi := stoneComplSet_inf A.toSwapAlgebraII a b
  have hm := mem_stoneBoolComplSet_iff_stoneComplSet A
  refine ComplSet.ext (fun f ↦ ?_) (fun g ↦ ?_)
  · refine (hm (A.inf a b) f).1.trans
      ((iff_of_eq (congrArg (fun C ↦ (setoidBoolCharEquivSwapChar A).toFun f ∈ C.pos) hi)).trans ?_)
    exact Iff.symm (by change _ ∧ _ ↔ _ ∧ _; rw [(hm a f).1, (hm b f).1])
  · refine (hm (A.inf a b) g).2.trans
      ((iff_of_eq (congrArg (fun C ↦ (setoidBoolCharEquivSwapChar A).toFun g ∈ C.neg) hi)).trans ?_)
    exact Iff.symm (by
      change (_ ∧ _ ∨ _ ∧ _) ∨ _ ∧ _ ↔ (_ ∧ _ ∨ _ ∧ _) ∨ _ ∧ _
      rw [(hm a g).1, (hm a g).2, (hm b g).1, (hm b g).2])
/-- Bundled Bishop map `𝐒𝐭𝐨𝐧𝐞 : A → Tot[ℰ^)( (Â)]` when `Â` is inhabited. -/
def stoneBoolBMap (A : SetoidBooleanAlgebra.{u}) [Nonempty (SetoidBoolChar A)] :
    BMap A.toBSet
      (complSetSwapAlgebraII (setoidBoolCharSetExtIneq A)).totalSetoidBooleanAlgebra.toBSet :=
  ⟨fun a ↦ ⟨stoneBoolComplSet A a,
    (complSetSwapAlgebraII_isTotalElem_iff (setoidBoolCharSetExtIneq A) _).mpr
      (stoneBoolComplSet_isTotal A a)⟩,
   fun _ _ hab ↦ ComplSet.ext_iff_eqv.mp (stoneBoolComplSet_congr hab)⟩
@[simp] theorem stoneBoolBMap_val (A : SetoidBooleanAlgebra.{u}) [Nonempty (SetoidBoolChar A)]
    (a : A) : (stoneBoolBMap A a).1 = stoneBoolComplSet A a := rfl

/-- Total strongly extensional Boolean homomorphism `𝐒𝐭𝐨𝐧𝐞 : A → Tot[ℰ^)( (Â)]` when `Â` is
inhabited. -/
def stoneTotalBoolHom (A : SetoidBooleanAlgebra.{u}) [Nonempty (SetoidBoolChar A)] :
    SetoidBoolHom A
      (complSetSwapAlgebraII (setoidBoolCharSetExtIneq A)).totalSetoidBooleanAlgebra where
  toBMap := stoneBoolBMap A
  str_ext' a b hne := by
    let X := setoidBoolCharSetExtIneq A
    rcases (ComplSet.ineq_iff (stoneBoolComplSet A a) (stoneBoolComplSet A b)).mp hne with
      ⟨f, ⟨_, hfb'⟩ | ⟨_, hfa'⟩ | ⟨hfa, hfb, hval⟩⟩
    · exact False.elim (X.not_ineq_self f
        (hfb' ((ComplSet.isTotal_iff _).mp (stoneBoolComplSet_isTotal A b) f)))
    · exact False.elim (X.not_ineq_self f
        (hfa' ((ComplSet.isTotal_iff _).mp (stoneBoolComplSet_isTotal A a) f)))
    · have eval_eq : ∀ c (hc : f ∈ (stoneBoolComplSet A c).dom),
          (stoneBoolComplSet A c).charMap ⟨f, hc⟩ = f c := fun c hc ↦
        (twoElem_dichotomy (f c)).elim
          (fun h0 ↦ ((stoneBoolComplSet A c).charMap_eq_zero_of_mem_neg ⟨f, hc⟩ h0).trans h0.symm)
          (fun h1 ↦ ((stoneBoolComplSet A c).charMap_eq_one_of_mem_pos ⟨f, hc⟩ h1).trans h1.symm)
      rw [eval_eq a hfa, eval_eq b hfb] at hval; exact f.str_ext hval
  map_one' := ComplSet.ext_iff_eqv.mp (stoneBoolComplSet_one A)
  map_compl' a := ComplSet.ext_iff_eqv.mp (stoneBoolComplSet_compl A a)
  map_sup' a b := ComplSet.ext_iff_eqv.mp (stoneBoolComplSet_sup A a b)
@[simp] theorem stoneTotalBoolHom_val (A : SetoidBooleanAlgebra.{u}) [Nonempty (SetoidBoolChar A)]
    (a : A) : (stoneTotalBoolHom A a).1 = stoneBoolComplSet A a := rfl

/-- When `A` is separated, `stoneTotalBoolHom A` is a total Boolean embedding. -/
theorem stoneTotalBoolHom_isEmbedding {A : SetoidBooleanAlgebra.{u}} [Nonempty (SetoidBoolChar A)]
    (hsep : A.IsSeparated) : (stoneTotalBoolHom A).IsEmbedding := fun a b hab ↦ by
  have hEq : stoneBoolComplSet A a = stoneBoolComplSet A b := ComplSet.ext_iff_eqv.mpr hab
  have hpos := ExtSet.ext_iff_eqv.mp (congrArg ComplSet.pos hEq)
  have hneg := ExtSet.ext_iff_eqv.mp (congrArg ComplSet.neg hEq)
  exact hsep fun f ↦ (twoSet_eqv_eq _ _).mpr <| (twoElem_dichotomy (f a)).elim
    (fun h0 ↦ h0.trans (hneg.1 h0).symm) (fun h1 ↦ h1.trans (hpos.1 h1).symm)

/-- Constructive Stone representation theorem for separated Boolean algebras: for every separated
`SetoidBooleanAlgebra` `A`, `Tot[ℰ^)( (Â)]` is a separated `SetoidBooleanAlgebra` and
`stoneTotalBoolHom A` is a total Boolean embedding mapping `a ↦ 𝐒𝐭𝐨𝐧𝐞(a)`. -/
theorem stone_representation_boolean {A : SetoidBooleanAlgebra.{u}} (hsep : A.IsSeparated) :
    (@complSetSwapAlgebraII (setoidBoolCharSetExtIneq A)
        hsep.nonempty_char).totalSetoidBooleanAlgebra.IsSeparated ∧
      (@stoneTotalBoolHom A hsep.nonempty_char).IsEmbedding ∧
      ∀ a : A, (@stoneTotalBoolHom A hsep.nonempty_char a).1 = stoneBoolComplSet A a := by
  have := hsep.nonempty_char
  exact ⟨totalComplSet_isSeparated (setoidBoolCharSetExtIneq A),
    stoneTotalBoolHom_isEmbedding hsep, fun _ ↦ rfl⟩

/-- Induced `BoundedLatticeHom` on setoid quotients associated to any `SetoidBoolHom`. -/
def SetoidBoolHom.toQuotBoundedLatticeHom {A : SetoidBooleanAlgebra.{u}}
    {B : SetoidBooleanAlgebra.{v}} (f : SetoidBoolHom A B) : BoundedLatticeHom A.Quot B.Quot where
  toFun := Quotient.lift (fun a ↦ Quotient.mk B.setoid (f a))
    (fun _ _ hab ↦ Quotient.sound (f.map_eqv hab))
  map_sup' x y := Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound (f.map_sup a b)
  map_inf' x y := Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound (f.map_inf a b)
  map_top' := Quotient.sound f.map_one
  map_bot' := Quotient.sound f.map_zero
@[simp] theorem SetoidBoolHom.toQuotBoundedLatticeHom_mk {A : SetoidBooleanAlgebra.{u}}
    {B : SetoidBooleanAlgebra.{v}} (f : SetoidBoolHom A B) (a : A) :
    f.toQuotBoundedLatticeHom (Quotient.mk A.setoid a) = Quotient.mk B.setoid (f a) := rfl

/-- Quotient `BoundedLatticeHom` induced by the Boolean Stone map `stoneTotalBoolHom A`. -/
def stoneQuotBoundedLatticeHom (A : SetoidBooleanAlgebra.{u}) [Nonempty (SetoidBoolChar A)] :
    BoundedLatticeHom A.Quot
      (complSetSwapAlgebraII (setoidBoolCharSetExtIneq A)).totalSetoidBooleanAlgebra.Quot :=
  (stoneTotalBoolHom A).toQuotBoundedLatticeHom

/-- Injectivity of `stoneQuotBoundedLatticeHom` for every separated `SetoidBooleanAlgebra`. -/
theorem stoneQuotBoundedLatticeHom_injective {A : SetoidBooleanAlgebra.{u}}
    (hsep : A.IsSeparated) :
    Function.Injective (@stoneQuotBoundedLatticeHom A hsep.nonempty_char) := by
  have := hsep.nonempty_char
  exact fun x y ↦ Quotient.inductionOn₂ x y fun _ _ hxy ↦
    Quotient.sound (stoneTotalBoolHom_isEmbedding hsep (Quotient.exact hxy))

/-! ### Stone-Čech theorem for Boolean algebras and reflective subcategory -/

/-- Character-induced equality `a =_{σA} b` on a `SetoidBooleanAlgebra` `A`. -/
def sigmaBoolEqv (A : SetoidBooleanAlgebra.{u}) (a b : A) : Prop :=
  ∀ f : SetoidBoolChar A, twoSet.eqv (f a) (f b)
/-- Character-induced inequality `a ≠_{σA} b` on a `SetoidBooleanAlgebra` `A`. -/
def sigmaBoolIneq (A : SetoidBooleanAlgebra.{u}) (a b : A) : Prop :=
  ∃ f : SetoidBoolChar A, twoSet.ineq (f a) (f b)

/-- Compatibility of `sigmaBoolEqv` with `sigmaEqv A.toSwapAlgebraII`. -/
theorem sigmaBoolEqv_iff_sigmaEqv (A : SetoidBooleanAlgebra.{u}) (a b : A) :
    sigmaBoolEqv A a b ↔ sigmaEqv A.toSwapAlgebraII a b := by
  refine ⟨fun h g ↦ ⟨⟨fun _ ↦ A.mem_swapChar_dom g b, fun _ ↦ A.mem_swapChar_dom g a⟩,
    fun ha hb ↦ ?_⟩, fun h f ↦ (h f.toPartSwapHom).2 (A.eqv_refl a) (A.eqv_refl b)⟩
  exact twoSet.eqv_trans
    (twoSet.eqv_symm (SetoidBoolHom.ofPartSwapHom_apply (B := twoSetoidBooleanAlgebra) g a ha))
    (twoSet.eqv_trans (h (SetoidBoolHom.ofPartSwapHom g))
      (SetoidBoolHom.ofPartSwapHom_apply (B := twoSetoidBooleanAlgebra) g b hb))

/-- Compatibility of `sigmaBoolIneq` with `sigmaIneq A.toSwapAlgebraII`. -/
theorem sigmaBoolIneq_iff_sigmaIneq (A : SetoidBooleanAlgebra.{u}) (a b : A) :
    sigmaBoolIneq A a b ↔ sigmaIneq A.toSwapAlgebraII a b := by
  rw [A.sigmaIneq_iff]
  refine ⟨fun ⟨f, hne⟩ ↦ ⟨f.toPartSwapHom, A.eqv_refl a, A.eqv_refl b, hne⟩, ?_⟩
  rintro ⟨g, ha, hb, hne⟩
  exact ⟨SetoidBoolHom.ofPartSwapHom g, twoSet.ineq_congr
    (twoSet.eqv_symm (SetoidBoolHom.ofPartSwapHom_apply (B := twoSetoidBooleanAlgebra) g a ha))
    (twoSet.eqv_symm (SetoidBoolHom.ofPartSwapHom_apply (B := twoSetoidBooleanAlgebra) g b hb))
    hne⟩

/-- Unconditional `SetExtIneq` structure `(A, =_{σA}, ≠_{σA})` on a `SetoidBooleanAlgebra` `A`. -/
abbrev sigmaBoolSetExtIneq (A : SetoidBooleanAlgebra.{u}) : SetExtIneq.{u} where
  toBSet := ⟨A, ⟨sigmaBoolEqv A,
    ⟨fun a f ↦ twoSet.eqv_refl (f a), fun h f ↦ twoSet.eqv_symm (h f),
     fun h₁ h₂ f ↦ twoSet.eqv_trans (h₁ f) (h₂ f)⟩⟩⟩
  ineq := sigmaBoolIneq A
  ineq_irrefl_eqv := fun _ _ heq ⟨f, hne⟩ ↦ twoSet.ineq_irrefl_eqv (heq f) hne
  ineq_symm' := fun _ _ ⟨f, hne⟩ ↦ ⟨f, twoSet.ineq_symm hne⟩
  ineq_ext' := fun _ _ _ _ ha hb ⟨f, hne⟩ ↦ ⟨f, twoSet.ineq_congr (ha f) (hb f) hne⟩

/-- Every setoid equality `a =_A b` implies `sigmaBoolEqv A a b`. -/
theorem eqv_imp_sigmaBoolEqv {A : SetoidBooleanAlgebra.{u}} {a b : A} (h : A.eqv a b) :
    sigmaBoolEqv A a b := fun f ↦ f.map_eqv h
/-- Every character inequality `sigmaBoolIneq A a b` implies `A.ineq a b`. -/
theorem sigmaBoolIneq_imp_ineq {A : SetoidBooleanAlgebra.{u}} {a b : A} (h : sigmaBoolIneq A a b) :
    A.ineq a b := let ⟨f, hne⟩ := h; f.str_ext hne

/-- The Stone-Čech Boolean algebra `σA` associated to `A : SetoidBooleanAlgebra` when `Â` is
inhabited. -/
def sigmaBooleanAlgebra (A : SetoidBooleanAlgebra.{u}) [Nonempty (SetoidBoolChar A)] :
    SetoidBooleanAlgebra.{u} where
  toSetExtIneq := sigmaBoolSetExtIneq A
  sup := A.sup; inf := A.inf; compl := A.compl; zero := A.zero; one := A.one
  sup_congr := fun _ _ _ _ ha hb f ↦ by
    rw [SetoidBoolChar.apply_sup, SetoidBoolChar.apply_sup]
    exact twoSetoidBooleanAlgebra.sup_congr (ha f) (hb f)
  inf_congr := fun _ _ _ _ ha hb f ↦ by
    rw [SetoidBoolChar.apply_inf, SetoidBoolChar.apply_inf]
    exact twoSetoidBooleanAlgebra.inf_congr (ha f) (hb f)
  compl_congr := fun _ _ ha f ↦ by
    rw [SetoidBoolChar.apply_compl, SetoidBoolChar.apply_compl]
    exact twoSetoidBooleanAlgebra.compl_congr (ha f)
  sup_idem := fun a ↦ eqv_imp_sigmaBoolEqv (A.sup_idem a)
  sup_comm := fun a b ↦ eqv_imp_sigmaBoolEqv (A.sup_comm a b)
  sup_assoc := fun a b c ↦ eqv_imp_sigmaBoolEqv (A.sup_assoc a b c)
  sup_inf_left := fun a b c ↦ eqv_imp_sigmaBoolEqv (A.sup_inf_left a b c)
  zero_ineq_one := let ⟨f⟩ := ‹Nonempty (SetoidBoolChar A)›; ⟨f, by simp⟩
  compl_compl := fun a ↦ eqv_imp_sigmaBoolEqv (A.compl_compl a)
  compl_sup := fun a b ↦ eqv_imp_sigmaBoolEqv (A.compl_sup a b)
  sup_compl_eq_one := fun a ↦ eqv_imp_sigmaBoolEqv (A.sup_compl_eq_one a)
  inf_compl_eq_zero := fun a ↦ eqv_imp_sigmaBoolEqv (A.inf_compl_eq_zero a)
  zero_sup := fun a ↦ eqv_imp_sigmaBoolEqv (A.zero_sup a)

section SigmaBooleanAlgebraAPI
variable (A : SetoidBooleanAlgebra.{u}) [Nonempty (SetoidBoolChar A)]
@[simp] theorem sigmaBooleanAlgebra_eqv (a b : sigmaBooleanAlgebra A) :
    (sigmaBooleanAlgebra A).eqv a b ↔ sigmaBoolEqv A a b := Iff.rfl
@[simp] theorem sigmaBooleanAlgebra_ineq (a b : sigmaBooleanAlgebra A) :
    (sigmaBooleanAlgebra A).ineq a b ↔ sigmaBoolIneq A a b := Iff.rfl
/-- Canonical total Boolean homomorphism `σ_A : A → σA` given by `a ↦ a`. -/
def sigmaBoolUnit : SetoidBoolHom A (sigmaBooleanAlgebra A) :=
  { toBMap := ⟨fun a ↦ a, fun _ _ h ↦ eqv_imp_sigmaBoolEqv h⟩
    str_ext' := fun _ _ h ↦ sigmaBoolIneq_imp_ineq h
    map_one' := fun _ ↦ twoSet.eqv_refl _, map_compl' := fun _ _ ↦ twoSet.eqv_refl _
    map_sup' := fun _ _ _ ↦ twoSet.eqv_refl _ }
@[simp] theorem sigmaBoolUnit_apply (a : A) : sigmaBoolUnit A a = a := rfl
/-- Lifted Boolean character `σf ∈ (σA)^` associated to `f ∈ Â`. -/
def sigmaBoolCharLift (f : SetoidBoolChar A) : SetoidBoolChar (sigmaBooleanAlgebra A) :=
  { toBMap := ⟨fun a ↦ f a, fun _ _ hab ↦ hab f⟩, str_ext' := fun _ _ hne ↦ ⟨f, hne⟩
    map_one' := f.map_one, map_compl' := f.map_compl, map_sup' := f.map_sup }
@[simp] theorem sigmaBoolCharLift_apply (f : SetoidBoolChar A) (a : sigmaBooleanAlgebra A) :
    sigmaBoolCharLift A f a = f a := rfl
/-- Commutativity `(σf) ∘ σ_A =_{Â} f` for any Boolean character `f ∈ Â`. -/
theorem sigmaBoolCharLift_comp_unit (f : SetoidBoolChar A) :
    SetoidBoolHom.Eqv ((sigmaBoolCharLift A f).comp (sigmaBoolUnit A)) f :=
  fun a ↦ twoSet.eqv_refl (f a)
/-- Uniqueness of `σf ∈ (σA)^` satisfying `k ∘ σ_A =_{Â} f`. -/
theorem sigmaBoolCharLift_unique {f : SetoidBoolChar A} {k : SetoidBoolChar (sigmaBooleanAlgebra A)}
    (hk : SetoidBoolHom.Eqv (k.comp (sigmaBoolUnit A)) f) :
    SetoidBoolHom.Eqv k (sigmaBoolCharLift A f) := hk
/-- Part `(i)` of the Stone-Čech theorem for Boolean algebras: existence and uniqueness of `σf`. -/
theorem existsUnique_sigmaBoolCharLift (f : SetoidBoolChar A) :
    ∃ k : SetoidBoolChar (sigmaBooleanAlgebra A),
      SetoidBoolHom.Eqv (k.comp (sigmaBoolUnit A)) f ∧
      ∀ k' : SetoidBoolChar (sigmaBooleanAlgebra A),
        SetoidBoolHom.Eqv (k'.comp (sigmaBoolUnit A)) f → SetoidBoolHom.Eqv k' k :=
  ⟨sigmaBoolCharLift A f, sigmaBoolCharLift_comp_unit A f,
   fun _ hk' ↦ sigmaBoolCharLift_unique A hk'⟩
/-- Descent map `h ↦ h' := h ∘ σ_A` from `(σA)^` to `Â`. -/
def sigmaBoolCharDesc (h : SetoidBoolChar (sigmaBooleanAlgebra A)) : SetoidBoolChar A :=
  h.comp (sigmaBoolUnit A)
@[simp] theorem sigmaBoolCharDesc_apply (h : SetoidBoolChar (sigmaBooleanAlgebra A)) (a : A) :
    sigmaBoolCharDesc A h a = h a := rfl
/-- Round-trip identity `σ(h ∘ σ_A) =_{(σA)^} h`. -/
theorem sigmaBoolCharLift_sigmaBoolCharDesc (h : SetoidBoolChar (sigmaBooleanAlgebra A)) :
    SetoidBoolHom.Eqv (sigmaBoolCharLift A (sigmaBoolCharDesc A h)) h :=
  fun a ↦ twoSet.eqv_refl (h a)
/-- Part `(ii)` of the Stone-Čech theorem for Boolean algebras: existence and uniqueness of
`h' ∈ Â` with `σh' =_{(σA)^} h`. -/
theorem existsUnique_sigmaBoolCharDesc (h : SetoidBoolChar (sigmaBooleanAlgebra A)) :
    ∃ f : SetoidBoolChar A,
      SetoidBoolHom.Eqv (sigmaBoolCharLift A f) h ∧
      ∀ f' : SetoidBoolChar A,
        SetoidBoolHom.Eqv (sigmaBoolCharLift A f') h → SetoidBoolHom.Eqv f' f :=
  ⟨sigmaBoolCharDesc A h, sigmaBoolCharLift_sigmaBoolCharDesc A h, fun _ hf' a ↦ hf' a⟩
/-- Bishop-set equivalence `Â =_{𝕍_0} (σA)^` between Boolean characters of `A` and of `σA`. -/
def setoidBoolCharEquivSigma :
    BSetEquiv (setoidBoolCharSetExtIneq A).toBSet
      (setoidBoolCharSetExtIneq (sigmaBooleanAlgebra A)).toBSet :=
  ⟨⟨sigmaBoolCharLift A, fun _ _ hfg a ↦ hfg a⟩, ⟨sigmaBoolCharDesc A, fun _ _ hfg a ↦ hfg a⟩,
   fun f a ↦ twoSet.eqv_refl (f a), fun h a ↦ twoSet.eqv_refl (h a)⟩
/-- Part `(iii)` of the Stone-Čech theorem for Boolean algebras: `σA` is separated. -/
theorem sigmaBooleanAlgebra_isSeparated : (sigmaBooleanAlgebra A).IsSeparated :=
  fun _ _ h f ↦ h (sigmaBoolCharLift A f)
/-- Part `(iv)` of the Stone-Čech theorem for Boolean algebras: minimal-logic equivalence
`⊥_{σA} ↔ ⊥_{𝔻2}` of local bottoms without `False.elim`. -/
theorem sigmaBooleanAlgebra_botX_iff_twoBoolIneq_botX :
    (sigmaBooleanAlgebra A).toBoolIneqSet.botX ↔ twoBoolIneq.botX :=
  ⟨fun hbot ↦ let ⟨f⟩ := ‹Nonempty (SetoidBoolChar A)›
    twoSet.eqv_trans (twoSet.eqv_symm f.map_zero) (twoSet.eqv_trans (hbot f) f.map_one),
   fun hbot2 f ↦
    twoSet.eqv_trans f.map_zero (twoSet.eqv_trans hbot2 (twoSet.eqv_symm f.map_one))⟩
/-- Minimal-logic `(bool_2)` on `σA` derived from any `(bool_2)` witness on `𝔻2` without
`False.elim`. -/
theorem sigmaBooleanAlgebra_bool2_min
    (hbool2Two : ∀ ⦃u v : TwoElem⦄, twoSet.eqv u v → twoSet.ineq u v → twoBoolIneq.botX)
    {a b : sigmaBooleanAlgebra A} (heq : (sigmaBooleanAlgebra A).eqv a b)
    (hineq : (sigmaBooleanAlgebra A).ineq a b) :
    (sigmaBooleanAlgebra A).toBoolIneqSet.botX :=
  let ⟨f, hne⟩ := hineq
  (sigmaBooleanAlgebra_botX_iff_twoBoolIneq_botX A).mpr (hbool2Two (heq f) hne)
end SigmaBooleanAlgebraAPI

section SigmaBoolHomLiftAPI
/-- Every separated `SetoidBooleanAlgebra` reflects inequality into character inequality:
`x ≠_B y → ∃ g : SetoidBoolChar B, g(x) ≠_{𝔻2} g(y)`. -/
theorem SetoidBooleanAlgebra.exists_char_ineq_of_ineq {B : SetoidBooleanAlgebra.{v}}
    (hB : B.IsSeparated) {x y : B} (hxy : B.ineq x y) :
    ∃ g : SetoidBoolChar B, twoSet.ineq (g x) (g y) :=
  (sigmaBoolIneq_iff_sigmaIneq B x y).mpr
    (B.isCharStrong_of_isSeparated ((B.isSeparated_iff).mp hB) hxy)
/-- Unconditional total Boolean homomorphism lift `σh : σA → B` into any separated
`B : SetoidBooleanAlgebra`. -/
def sigmaBoolHomLift {A : SetoidBooleanAlgebra.{u}} [Nonempty (SetoidBoolChar A)]
    {B : SetoidBooleanAlgebra.{v}} (hB : B.IsSeparated) (h : SetoidBoolHom A B) :
    SetoidBoolHom (sigmaBooleanAlgebra A) B :=
  { toBMap := ⟨fun a ↦ h a, fun _ _ hab ↦ hB fun g ↦ hab (g.comp h)⟩
    str_ext' := fun _ _ hne ↦ let ⟨g, hg⟩ := B.exists_char_ineq_of_ineq hB hne; ⟨g.comp h, hg⟩
    map_one' := h.map_one, map_compl' := h.map_compl, map_sup' := h.map_sup }
@[simp] theorem sigmaBoolHomLift_apply {A : SetoidBooleanAlgebra.{u}} [Nonempty (SetoidBoolChar A)]
    {B : SetoidBooleanAlgebra.{v}} (hB : B.IsSeparated) (h : SetoidBoolHom A B)
    (a : sigmaBooleanAlgebra A) : sigmaBoolHomLift hB h a = h a := rfl
/-- Commutativity `(σh) ∘ σ_A =_{(A,B)^} h` for `sigmaBoolHomLift`. -/
theorem sigmaBoolHomLift_comp_unit {A : SetoidBooleanAlgebra.{u}} [Nonempty (SetoidBoolChar A)]
    {B : SetoidBooleanAlgebra.{v}} (hB : B.IsSeparated) (h : SetoidBoolHom A B) :
    SetoidBoolHom.Eqv ((sigmaBoolHomLift hB h).comp (sigmaBoolUnit A)) h := fun a ↦ B.eqv_refl (h a)
/-- Uniqueness of `σh : σA → B` satisfying `k ∘ σ_A =_{(A,B)^} h`. -/
theorem sigmaBoolHomLift_unique {A : SetoidBooleanAlgebra.{u}} [Nonempty (SetoidBoolChar A)]
    {B : SetoidBooleanAlgebra.{v}} (hB : B.IsSeparated) {h : SetoidBoolHom A B}
    {k : SetoidBoolHom (sigmaBooleanAlgebra A) B}
    (hk : SetoidBoolHom.Eqv (k.comp (sigmaBoolUnit A)) h) :
    SetoidBoolHom.Eqv k (sigmaBoolHomLift hB h) := hk
/-- Part `(v)` of the Stone-Čech theorem for Boolean algebras: unconditional existence and
uniqueness of `σh : σA → B` for every separated `B : SetoidBooleanAlgebra` and every
`h : SetoidBoolHom A B`. -/
theorem existsUnique_sigmaBoolHomLift {A : SetoidBooleanAlgebra.{u}} [Nonempty (SetoidBoolChar A)]
    {B : SetoidBooleanAlgebra.{v}} (hB : B.IsSeparated) (h : SetoidBoolHom A B) :
    ∃ k : SetoidBoolHom (sigmaBooleanAlgebra A) B,
      SetoidBoolHom.Eqv (k.comp (sigmaBoolUnit A)) h ∧
      ∀ k' : SetoidBoolHom (sigmaBooleanAlgebra A) B,
        SetoidBoolHom.Eqv (k'.comp (sigmaBoolUnit A)) h → SetoidBoolHom.Eqv k' k :=
  ⟨sigmaBoolHomLift hB h, sigmaBoolHomLift_comp_unit hB h,
   fun _ hk' ↦ sigmaBoolHomLift_unique hB hk'⟩
/-- Descent map `k ↦ k ∘ σ_A` from `SetoidBoolHom (σA) B` to `SetoidBoolHom A B`. -/
def sigmaBoolHomDesc (A : SetoidBooleanAlgebra.{u}) [Nonempty (SetoidBoolChar A)]
    {B : SetoidBooleanAlgebra.{v}} (k : SetoidBoolHom (sigmaBooleanAlgebra A) B) :
    SetoidBoolHom A B := k.comp (sigmaBoolUnit A)
/-- Round-trip identity `σ(k ∘ σ_A) =_{(σA,B)^} k`. -/
theorem sigmaBoolHomLift_sigmaBoolHomDesc {A : SetoidBooleanAlgebra.{u}}
    [Nonempty (SetoidBoolChar A)] {B : SetoidBooleanAlgebra.{v}} (hB : B.IsSeparated)
    (k : SetoidBoolHom (sigmaBooleanAlgebra A) B) :
    SetoidBoolHom.Eqv (sigmaBoolHomLift hB (sigmaBoolHomDesc A k)) k := fun a ↦ B.eqv_refl (k a)
/-- Part `(vi)` of the Stone-Čech theorem for Boolean algebras (first clause): existence and
uniqueness of `h' ∈ (A, B)^` with `σh' =_{(σA,B)^} k`. -/
theorem existsUnique_sigmaBoolHomDesc {A : SetoidBooleanAlgebra.{u}} [Nonempty (SetoidBoolChar A)]
    {B : SetoidBooleanAlgebra.{v}} (hB : B.IsSeparated)
    (k : SetoidBoolHom (sigmaBooleanAlgebra A) B) :
    ∃ h' : SetoidBoolHom A B,
      SetoidBoolHom.Eqv (sigmaBoolHomLift hB h') k ∧
      ∀ h'' : SetoidBoolHom A B,
        SetoidBoolHom.Eqv (sigmaBoolHomLift hB h'') k → SetoidBoolHom.Eqv h'' h' :=
  ⟨sigmaBoolHomDesc A k, sigmaBoolHomLift_sigmaBoolHomDesc hB k, fun _ hh'' a ↦ hh'' a⟩
/-- Part `(vi)` of the Stone-Čech theorem for Boolean algebras (second clause): unconditional
Bishop-set equivalence `(A, B)^ =_{𝕍_0} (σA, B)^` for every separated `B : SetoidBooleanAlgebra`. -/
def setoidBoolHomEquivSigma {A : SetoidBooleanAlgebra.{u}} [Nonempty (SetoidBoolChar A)]
    {B : SetoidBooleanAlgebra.{v}} (hB : B.IsSeparated) :
    BSetEquiv (SetoidBoolHom.bset A B) (SetoidBoolHom.bset (sigmaBooleanAlgebra A) B) :=
  ⟨⟨sigmaBoolHomLift hB, fun _ _ hfg a ↦ hfg a⟩, ⟨sigmaBoolHomDesc A, fun _ _ hfg a ↦ hfg a⟩,
   fun h a ↦ B.eqv_refl (h a), fun k a ↦ B.eqv_refl (k a)⟩
end SigmaBoolHomLiftAPI

/-- Quotient hom-type of total Boolean homomorphisms modulo `SetoidBoolHom.Eqv`. -/
abbrev SetoidBoolHomHom (A B : SetoidBooleanAlgebra.{u}) : Type u :=
  Quotient (SetoidBoolHom.setoid A B)

/-- Bundled setoid Boolean algebra admitting at least one Boolean character. -/
structure CharBoolAlg : Type (u + 1) where
  /-- Underlying setoid Boolean algebra. -/
  alg : SetoidBooleanAlgebra.{u}
  /-- Inhabitation of the Boolean character space `Â`. -/
  nonempty_char : Nonempty (SetoidBoolChar alg)
attribute [instance] CharBoolAlg.nonempty_char

/-- Category of setoid Boolean algebras with inhabited character space and total Boolean
homomorphisms modulo `SetoidBoolHom.Eqv`. -/
instance instCategoryCharBoolAlg : CategoryTheory.Category CharBoolAlg.{u} where
  Hom A B := SetoidBoolHomHom A.alg B.alg
  id A := Quotient.mk _ (SetoidBoolHom.id A.alg)
  comp {A _ C} f g := Quotient.liftOn₂ f g
    (fun f₀ g₀ ↦ Quotient.mk (SetoidBoolHom.setoid A.alg C.alg) (g₀.comp f₀))
    (fun _ _ _ _ hf hg ↦ Quotient.sound (SetoidBoolHom.comp_congr hg hf))
  id_comp f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound fun a ↦ BSet.eqv_refl _ (f₀ a)
  comp_id f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound fun a ↦ BSet.eqv_refl _ (f₀ a)
  assoc f g h := Quotient.inductionOn₃ f g h fun f₀ g₀ h₀ ↦
    Quotient.sound fun a ↦ BSet.eqv_refl _ (h₀ (g₀ (f₀ a)))
/-- Bundled separated setoid Boolean algebra. -/
structure SepBoolAlg : Type (u + 1) where
  /-- Underlying setoid Boolean algebra. -/
  alg : SetoidBooleanAlgebra.{u}
  /-- Separation of `alg` by Boolean characters. -/
  isSeparated : alg.IsSeparated
/-- Every `SepBoolAlg` admits at least one Boolean character. -/
instance instNonemptyCharSepBoolAlg (B : SepBoolAlg.{u}) : Nonempty (SetoidBoolChar B.alg) :=
  B.isSeparated.nonempty_char
/-- Category of separated setoid Boolean algebras and total Boolean homomorphisms modulo
`SetoidBoolHom.Eqv`. -/
instance instCategorySepBoolAlg : CategoryTheory.Category SepBoolAlg.{u} where
  Hom A B := SetoidBoolHomHom A.alg B.alg
  id A := Quotient.mk _ (SetoidBoolHom.id A.alg)
  comp {A _ C} f g := Quotient.liftOn₂ f g
    (fun f₀ g₀ ↦ Quotient.mk (SetoidBoolHom.setoid A.alg C.alg) (g₀.comp f₀))
    (fun _ _ _ _ hf hg ↦ Quotient.sound (SetoidBoolHom.comp_congr hg hf))
  id_comp f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound fun a ↦ BSet.eqv_refl _ (f₀ a)
  comp_id f := Quotient.inductionOn f fun f₀ ↦ Quotient.sound fun a ↦ BSet.eqv_refl _ (f₀ a)
  assoc f g h := Quotient.inductionOn₃ f g h fun f₀ g₀ h₀ ↦
    Quotient.sound fun a ↦ BSet.eqv_refl _ (h₀ (g₀ (f₀ a)))
/-- Full and faithful embedding functor `Emb : SepBoolAlg ⥤ CharBoolAlg`. -/
def embBoolFunctor : CategoryTheory.Functor SepBoolAlg.{u} CharBoolAlg.{u} :=
  { obj := fun B ↦ ⟨B.alg, B.isSeparated.nonempty_char⟩, map := id
    map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
/-- Fullness of `embBoolFunctor`. -/
instance instFullEmbBoolFunctor : embBoolFunctor.{u}.Full := ⟨fun f ↦ ⟨f, rfl⟩⟩
/-- Faithfulness of `embBoolFunctor`. -/
instance instFaithfulEmbBoolFunctor : embBoolFunctor.{u}.Faithful := ⟨fun h ↦ h⟩
/-- Stone-Čech reflector functor `σ : CharBoolAlg ⥤ SepBoolAlg` mapping `A ↦ σA` and
`h ↦ σ(σ_B ∘ h)`. -/
def sigmaBoolFunctor : CategoryTheory.Functor CharBoolAlg.{u} SepBoolAlg.{u} where
  obj A := ⟨sigmaBooleanAlgebra A.alg, sigmaBooleanAlgebra_isSeparated A.alg⟩
  map {A B} h := Quotient.liftOn h
    (fun h₀ ↦ Quotient.mk (SetoidBoolHom.setoid (sigmaBooleanAlgebra A.alg)
        (sigmaBooleanAlgebra B.alg))
      (sigmaBoolHomLift (sigmaBooleanAlgebra_isSeparated B.alg) ((sigmaBoolUnit B.alg).comp h₀)))
    (fun _ _ hh ↦ Quotient.sound fun a f ↦ f.map_eqv (hh a))
  map_id _ := Quotient.sound fun a f ↦ twoSet.eqv_refl (f a)
  map_comp f g := Quotient.inductionOn₂ f g fun f₀ g₀ ↦
    Quotient.sound fun a h ↦ twoSet.eqv_refl (h (g₀ (f₀ a)))
/-- Natural hom-set bijection `(σA ⟶ B) ≃ (A ⟶ Emb B)` witnessing `σ ⊣ Emb` on Boolean algebras. -/
def sigmaBoolHomEquiv (A : CharBoolAlg.{u}) (B : SepBoolAlg.{u}) :
    (sigmaBoolFunctor.obj A ⟶ B) ≃ (A ⟶ embBoolFunctor.obj B) where
  toFun k := Quotient.liftOn k
    (fun k₀ ↦ Quotient.mk (SetoidBoolHom.setoid A.alg B.alg) (sigmaBoolHomDesc A.alg k₀))
    (fun _ _ hk ↦ Quotient.sound fun a ↦ hk a)
  invFun h := Quotient.liftOn h
    (fun h₀ ↦ Quotient.mk (SetoidBoolHom.setoid (sigmaBooleanAlgebra A.alg) B.alg)
      (sigmaBoolHomLift B.isSeparated h₀))
    (fun _ _ hh ↦ Quotient.sound fun a ↦ hh a)
  left_inv k := Quotient.inductionOn k fun k₀ ↦
    Quotient.sound (sigmaBoolHomLift_sigmaBoolHomDesc B.isSeparated k₀)
  right_inv h := Quotient.inductionOn h fun h₀ ↦
    Quotient.sound (sigmaBoolHomLift_comp_unit B.isSeparated h₀)
/-- Reflector adjunction `σ ⊣ Emb` between `CharBoolAlg` and `SepBoolAlg`. -/
noncomputable def sigmaBoolAdjunction : sigmaBoolFunctor.{u} ⊣ embBoolFunctor.{u} :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := sigmaBoolHomEquiv
      homEquiv_naturality_left_symm := fun {_ _ B} f g ↦
        Quotient.inductionOn₂ f g fun f₀ g₀ ↦ Quotient.sound fun a ↦ B.alg.eqv_refl (g₀ (f₀ a))
      homEquiv_naturality_right := fun {_ _ B'} f g ↦
        Quotient.inductionOn₂ f g fun f₀ g₀ ↦ Quotient.sound fun a ↦ B'.alg.eqv_refl (g₀ (f₀ a)) }
/-- Separated setoid Boolean algebras form a reflective subcategory of `CharBoolAlg`. -/
noncomputable instance instReflectiveEmbBoolFunctor :
    CategoryTheory.Reflective embBoolFunctor.{u} :=
  { L := sigmaBoolFunctor.{u}, adj := sigmaBoolAdjunction.{u} }

/-! ### Bridges to `BooleanAlgebra`, `BoundedLatticeHom`, and `Order.Ideal.IsPrime` -/

/-- Canonical equivalence between Boolean characters on `SetoidBooleanAlgebra.ofBooleanAlgebra α`
and Mathlib `BoundedLatticeHom α Bool`. -/
def setoidBoolCharEquivBoundedLatticeHom (α : Type u) [BooleanAlgebra α] [Nontrivial α] :
    SetoidBoolChar (SetoidBooleanAlgebra.ofBooleanAlgebra α) ≃ BoundedLatticeHom α Bool where
  toFun f :=
    { toFun := fun a ↦ twoEquivBool (f a)
      map_sup' := fun a b ↦ by
        have hs := SetoidBoolChar.apply_sup f a b
        change twoEquivBool (f ((SetoidBooleanAlgebra.ofBooleanAlgebra α).sup a b)) = _; rw [hs]
        rcases twoElem_dichotomy (f a) with ha | ha <;>
          rcases twoElem_dichotomy (f b) with hb | hb <;> rw [ha, hb] <;> rfl
      map_inf' := fun a b ↦ by
        have hi := SetoidBoolChar.apply_inf f a b
        change twoEquivBool (f ((SetoidBooleanAlgebra.ofBooleanAlgebra α).inf a b)) = _; rw [hi]
        rcases twoElem_dichotomy (f a) with ha | ha <;>
          rcases twoElem_dichotomy (f b) with hb | hb <;> rw [ha, hb] <;> rfl
      map_top' := by
        have h1 := SetoidBoolChar.apply_one f
        change twoEquivBool (f (SetoidBooleanAlgebra.ofBooleanAlgebra α).one) = ⊤; rw [h1]; rfl
      map_bot' := by
        have h0 := SetoidBoolChar.apply_zero f
        change twoEquivBool (f (SetoidBooleanAlgebra.ofBooleanAlgebra α).zero) = ⊥; rw [h0]; rfl }
  invFun g :=
    { toBMap := ⟨fun (a : α) ↦ twoEquivBool.symm (g a),
        fun (_ _ : α) hab ↦ (twoSet_eqv_eq _ _).mpr (by rw [hab])⟩
      str_ext' := fun (_ _ : α) hne hab ↦ hne ((twoSet_eqv_eq _ _).mpr (by rw [hab]))
      map_one' := (twoSet_eqv_eq _ _).mpr <| by
        change twoEquivBool.symm (g (⊤ : α)) = twoOne; rw [map_top]; rfl
      map_compl' := fun (a : α) ↦ (twoSet_eqv_eq _ _).mpr <| by
        change twoEquivBool.symm (g aᶜ) = twoSwap (twoEquivBool.symm (g a))
        rw [map_compl' g a]; cases g a <;> rfl
      map_sup' := fun (a b : α) ↦ (twoSet_eqv_eq _ _).mpr <| by
        change twoEquivBool.symm (g (a ⊔ b)) =
          twoSup (twoEquivBool.symm (g a)) (twoEquivBool.symm (g b))
        rw [map_sup g a b]; cases g a <;> cases g b <;> rfl }
  left_inv f := SetoidBoolHom.ext (funext fun a ↦ twoEquivBool.symm_apply_apply (f a))
  right_inv g := BoundedLatticeHom.ext fun a ↦ twoEquivBool.apply_symm_apply (g a)
@[simp] theorem setoidBoolCharEquivBoundedLatticeHom_symm_apply {α : Type u} [BooleanAlgebra α]
    [Nontrivial α] (g : BoundedLatticeHom α Bool) (a : α) :
    (setoidBoolCharEquivBoundedLatticeHom α).symm g a = twoEquivBool.symm (g a) := rfl

/-- Canonical equivalence between `BoundedLatticeHom α Bool` and prime order ideals
`{I : Order.Ideal α // I.IsPrime}` given by `f ↦ {x | f x = false}`. -/
noncomputable def boundedLatticeHomBoolEquivPrimeIdeal (α : Type u) [BooleanAlgebra α] :
    BoundedLatticeHom α Bool ≃ {I : Order.Ideal α // I.IsPrime} where
  toFun f :=
    let I : Order.Ideal α :=
      { carrier := {x : α | f x = false}
        lower' := fun {_ _} hyx (hx : f _ = false) ↦
          le_bot_iff.mp ((OrderHomClass.mono f hyx).trans hx.le)
        nonempty' := ⟨⊥, map_bot f⟩
        directed' := fun x (hx : f x = false) y (hy : f y = false) ↦
          ⟨x ⊔ y, by change f (x ⊔ y) = false; rw [map_sup, hx, hy]; rfl,
           le_sup_left, le_sup_right⟩ }
    have hprop : I.IsProper :=
      Order.Ideal.isProper_iff_top_notMem.mpr (by change f ⊤ ≠ false; rw [map_top]; decide)
    ⟨I, @Order.Ideal.isPrime_of_mem_or_compl_mem α _ I hprop fun {x} ↦ by
      cases hfx : f x
      · exact Or.inl hfx
      · exact Or.inr (by change f xᶜ = false; rw [map_compl' f x, hfx]; rfl)⟩
  invFun I :=
    { toFun := fun a ↦ @ite Bool (a ∈ I.1) (Classical.propDecidable _) false true
      map_sup' := fun a b ↦ by
        have hI : a ⊔ b ∈ I.1 ↔ a ∈ I.1 ∧ b ∈ I.1 :=
          ⟨fun h ↦ ⟨I.1.lower le_sup_left h, I.1.lower le_sup_right h⟩,
           fun ⟨ha, hb⟩ ↦ I.1.sup_mem ha hb⟩
        by_cases ha : a ∈ I.1 <;> by_cases hb : b ∈ I.1 <;> simp [hI, ha, hb]
      map_inf' := fun a b ↦ by
        have hI : a ⊓ b ∈ I.1 ↔ a ∈ I.1 ∨ b ∈ I.1 :=
          ⟨fun h ↦ I.2.mem_or_mem h,
           fun h ↦ h.elim (I.1.lower inf_le_left) (I.1.lower inf_le_right)⟩
        by_cases ha : a ∈ I.1 <;> by_cases hb : b ∈ I.1 <;> simp [hI, ha, hb]
      map_top' := by have ht : (⊤ : α) ∉ I.1 := I.2.toIsProper.top_notMem; simp [ht]
      map_bot' := by
        have hb : (⊥ : α) ∈ I.1 := I.1.nonempty.elim fun _ hz ↦ I.1.lower bot_le hz
        simp [hb] }
  left_inv f := BoundedLatticeHom.ext fun a ↦ by
    change @ite Bool (f a = false) (Classical.propDecidable _) false true = f a
    cases f a <;> simp
  right_inv I := Subtype.ext <| SetLike.ext fun a ↦ by
    change @ite Bool (a ∈ I.1) (Classical.propDecidable _) false true = false ↔ a ∈ I.1
    by_cases ha : a ∈ I.1 <;> simp [ha]
@[simp] theorem boundedLatticeHomBoolEquivPrimeIdeal_symm_apply {α : Type u} [BooleanAlgebra α]
    (I : {I : Order.Ideal α // I.IsPrime}) (a : α) :
    (boundedLatticeHomBoolEquivPrimeIdeal α).symm I a =
      @ite Bool (a ∈ I.1) (Classical.propDecidable _) false true := rfl

private theorem exists_primeIdeal_of_not_le {α : Type u} [BooleanAlgebra α] {a b : α}
    (h : ¬ a ≤ b) : ∃ I : {I : Order.Ideal α // I.IsPrime}, a ∉ I.1 ∧ b ∈ I.1 := by
  have hc_ne_top : aᶜ ⊔ b ≠ ⊤ := fun htop ↦ h <| by
    calc a = a ⊓ (aᶜ ⊔ b) := by rw [htop, inf_top_eq]
      _ = a ⊓ b := by rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
      _ ≤ b := inf_le_right
  have hprop : (Order.Ideal.principal (aᶜ ⊔ b)).IsProper :=
    Order.Ideal.isProper_iff_top_notMem.mpr fun hmem ↦
      hc_ne_top (top_le_iff.mp (Order.Ideal.mem_principal.mp hmem))
  obtain ⟨J, hle, _⟩ := hprop.exists_le_maximal
  have hprime : J.IsPrime := Order.Ideal.IsMaximal.isPrime
  have hcJ : aᶜ ⊔ b ∈ J := hle Order.Ideal.mem_principal_self
  exact ⟨⟨J, hprime⟩, fun ha ↦ hprime.toIsProper.top_notMem
    (sup_compl_eq_top (x := a) ▸ J.sup_mem ha (J.lower le_sup_left hcJ)), J.lower le_sup_right hcJ⟩
/-- Every nontrivial Mathlib `BooleanAlgebra` `α` gives rise to a separated
`SetoidBooleanAlgebra.ofBooleanAlgebra α`. -/
theorem ofBooleanAlgebra_isSeparated (α : Type u) [BooleanAlgebra α] [Nontrivial α] :
    (SetoidBooleanAlgebra.ofBooleanAlgebra α).IsSeparated := by
  intro (a : α) (b : α) h; change a = b; by_contra hab
  have sep_aux : ∀ {x y : α}, ¬ x ≤ y →
      (∀ f : SetoidBoolChar (SetoidBooleanAlgebra.ofBooleanAlgebra α),
        twoSet.eqv (f x) (f y)) → False := fun {x y} hxy hf ↦ by
    obtain ⟨I, hxI, hyI⟩ := exists_primeIdeal_of_not_le hxy
    let g : BoundedLatticeHom α Bool := (boundedLatticeHomBoolEquivPrimeIdeal α).symm I
    let f : SetoidBoolChar (SetoidBooleanAlgebra.ofBooleanAlgebra α) :=
      (setoidBoolCharEquivBoundedLatticeHom α).symm g
    have hfx : (f x : TwoElem) = twoOne := by
      change (twoEquivBool.symm (g x) : TwoElem) = twoOne; simp [g, hxI]; rfl
    have hfy : (f y : TwoElem) = twoZero := by
      change (twoEquivBool.symm (g y) : TwoElem) = twoZero; simp [g, hyI]; rfl
    exact twoOne_ne_twoZero (hfx.symm.trans (((twoSet_eqv_eq _ _).mp (hf f)).trans hfy))
  by_cases hab' : a ≤ b
  · exact sep_aux (fun hba ↦ hab (le_antisymm hab' hba)) fun f ↦ twoSet.eqv_symm (h f)
  · exact sep_aux hab' h

/-! ### Source statement-discrepancy counterexamples and non-vacuity benchmarks -/

/-- Counterexample on `PreSetExtIneq` (`Bool` with asymmetric `x ≠ y :↔ x = true ∧ y = false`)
showing that without `Ineq4`, strong disjointness `A¹ )( A⁰` does not imply `A⁰ )( A¹` for the
swap complement `-𝑨 = (A⁰, A¹)`. -/
theorem erratum_asymmetric_ineq_compl_not_disj :
    ∃ (X : PreSetExtIneq.{0}) (A1 A0 : ExtSet X.toBSet),
      (∀ x ∈ A1, ∀ y ∈ A0, X.ineq x y) ∧ ¬ (∀ x ∈ A0, ∀ y ∈ A1, X.ineq x y) :=
  let X : PreSetExtIneq.{0} :=
    { toBSet := BSet.ofType Bool, ineq := fun x y ↦ x = true ∧ y = false
      ineq_irrefl_eqv := fun _ _ heq ⟨ht, hf⟩ ↦ Bool.noConfusion (ht.symm.trans (heq.trans hf))
      ineq_ext := fun _ _ _ _ hx hy ⟨ht, hf⟩ ↦ ⟨hx ▸ ht, hy ▸ hf⟩ }
  ⟨X, ⟨fun x ↦ x = true, fun _ _ h hx ↦ h ▸ hx⟩, ⟨fun x ↦ x = false, fun _ _ h hx ↦ h ▸ hx⟩,
    fun _ hx _ hy ↦ ⟨hx, hy⟩, fun h ↦ Bool.noConfusion (h false rfl true rfl).1⟩

/-- On `natSetExtIneq`, the strictly partial complemented subset `𝑨 = (⦰_ℕ, ⦰_ℕ)` satisfies
`0_ℕ ⊓ 𝑨 ≠ 0_ℕ` and `1_ℕ ⊔ 𝑨 ≠ 1_ℕ` under type-`(II)` operations. -/
theorem erratum_typeII_zeroX_inf_ne_zeroX :
    let A : ComplSet natSetExtIneq.toSetIneq :=
      ⟨strongEmpty natSetExtIneq, strongEmpty natSetExtIneq,
       fun x hx _ _ ↦ False.elim (natSetExtIneq.not_ineq_self x hx)⟩
    ComplSet.zeroX natSetExtIneq ⊓ A ≠ ComplSet.zeroX natSetExtIneq ∧
      ComplSet.oneX natSetExtIneq ⊔ A ≠ ComplSet.oneX natSetExtIneq := by
  intro A
  have hnt : ¬ A.IsTotal := fun ht ↦ ((ComplSet.isTotal_iff A).mp ht 0).elim
    (natSetExtIneq.not_ineq_self 0) (natSetExtIneq.not_ineq_self 0)
  exact ⟨mt (ComplSet.zeroX_and_zeroOf_inf A).2.2.1.mp hnt,
    mt (ComplSet.oneX_and_oneOf_sup A).2.2.1.mp hnt⟩

/-- On `D_6` (`DivisorCarrier 6`), reassigning the global constants to `z = 2` and `u = 3` while
keeping standard `lcm, gcd, 6 / ·, zeroOf, oneOf` satisfies `(swapa_1)`–`(swapa_9)`,
`0_a ∨ a = a`, and `(swapa_I)`, while violating `z ∨ 1 = 1` and `0_z = z`. -/
theorem erratum_swap_without_zero_sup_counterexample :
    let D := divisorSwapAlgebraI 6 (by decide)
    let z : DivisorCarrier 6 := ⟨2, ⟨3, rfl⟩⟩; let u : DivisorCarrier 6 := ⟨3, ⟨2, rfl⟩⟩
    let d1 : DivisorCarrier 6 := ⟨1, ⟨6, rfl⟩⟩
    D.ineq z u ∧ D.eqv (D.compl z) u ∧
      (∀ a : D, D.eqv (D.sup a a) a) ∧ (∀ a b : D, D.eqv (D.sup a b) (D.sup b a)) ∧
      (∀ a b c : D, D.eqv (D.sup a (D.sup b c)) (D.sup (D.sup a b) c)) ∧
      (∀ a b c : D, D.eqv (D.sup a (D.inf b c)) (D.inf (D.sup a b) (D.sup a c))) ∧
      (∀ a : D, D.eqv (D.compl (D.compl a)) a) ∧
      (∀ a b : D, D.eqv (D.compl (D.sup a b)) (D.inf (D.compl a) (D.compl b))) ∧
      (∀ a : D, D.eqv (D.sup a (D.compl a)) (D.oneOf a) ∧
        D.eqv (D.inf a (D.compl a)) (D.zeroOf a)) ∧
      (∀ a : D, D.eqv (D.sup (D.zeroOf a) a) a) ∧ (∀ a b : D, D.eqv (D.inf (D.sup a b) a) a) ∧
      ¬ D.eqv (D.sup z d1) d1 ∧ ¬ D.eqv (D.zeroOf z) z := by
  intro D z u d1
  exact ⟨show (2 : ℕ) ≠ 3 by decide, show 6 / 2 = 3 from rfl, D.sup_idem, D.sup_comm, D.sup_assoc,
    D.sup_inf_left, D.compl_compl, D.compl_sup, fun a ↦ ⟨D.sup_compl_self a, D.inf_compl_self a⟩,
    D.zeroOf_sup, D.sup_inf_self, show ¬ Nat.lcm 2 1 = 1 by decide,
    show ¬ Nat.gcd 2 (6 / 2) = 2 by decide⟩

/-- In `D_4 = divisorSwapAlgebraI 4 _ = {1, 2, 4}`, `{1, 2}` is not a type-`(I)` field of elements,
`{1, 4}` is a type-`(I)` field of elements carrying the unique `SwapCharI D_4`, `2` equals its swap
complement `4 / 2 = 2`, and `D_4` admits no total `SwapCharI`. -/
theorem erratum_footnote15_prime_square_fields :
    let D4 := divisorSwapAlgebraI 4 (by decide)
    let F12 : ExtSet D4.toBSet :=
      ⟨fun a ↦ a.1 = 1 ∨ a.1 = 2, fun x y (h : x.1 = y.1) ha ↦ by change y.1 = _ ∨ _; rwa [← h]⟩
    let F14 : ExtSet D4.toBSet :=
      ⟨fun a ↦ a.1 = 1 ∨ a.1 = 4, fun x y (h : x.1 = y.1) ha ↦ by change y.1 = _ ∨ _; rwa [← h]⟩
    let d2 : DivisorCarrier 4 := ⟨2, ⟨2, rfl⟩⟩
    ¬ IsFieldOfElemsI D4 F12 ∧ IsFieldOfElemsI D4 F14 ∧
      (∃ f : SwapCharI D4, f.dom = F14 ∧
        ∀ g : SwapCharI D4, PartialMap.Eqv g.toPartialMap f.toPartialMap) ∧
      D4.eqv (D4.compl d2) d2 ∧ ¬ ∃ g : SwapCharI D4, g.toPartialMap.IsTotal := by
  intro D4 F12 F14 d2
  have hnot12 : ¬ IsFieldOfElemsI D4 F12 := fun hF ↦ by rcases hF.one_mem with h | h <;> cases h
  have hdiv4 : ∀ a : DivisorCarrier 4, a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 4 := fun ⟨n, hn⟩ ↦ by
    have := Nat.le_of_dvd (by decide) hn; have := Nat.pos_of_dvd_of_pos hn (by decide)
    rcases n with _ | _ | _ | _ | _ | n
    · omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; obtain ⟨k, _⟩ := (hn : 3 ∣ 4); omega
    · exact Or.inr (Or.inr rfl)
    · omega
  have h14 : IsFieldOfElemsI D4 F14 := by
    refine ⟨Or.inr rfl, fun a ha ↦ ?_, fun a b ha hb ↦ ?_⟩
    · rcases (ha : a.1 = 1 ∨ a.1 = 4) with h | h
      · exact Or.inr (by change 4 / a.1 = 4; rw [h])
      · exact Or.inl (by change 4 / a.1 = 1; rw [h])
    · rcases (ha : a.1 = 1 ∨ a.1 = 4) with h1 | h1 <;>
        rcases (hb : b.1 = 1 ∨ b.1 = 4) with h2 | h2
      · exact Or.inl (by change Nat.lcm a.1 b.1 = 1; rw [h1, h2]; decide)
      all_goals exact Or.inr (by change Nat.lcm a.1 b.1 = 4; rw [h1, h2]; decide)
  let f : SwapCharI D4 :=
    { dom := F14
      toBMap := ⟨fun x ↦ if x.1.1 = 4 then twoOne else twoZero,
        fun x y (hxy : x.1.1 = y.1.1) ↦ (twoSet_eqv_eq _ _).mpr (by simp only [hxy])⟩
      str_ext' := fun x y hne ↦ by
        rcases (x.2 : x.1.1 = 1 ∨ x.1.1 = 4) with hx | hx <;>
          rcases (y.2 : y.1.1 = 1 ∨ y.1.1 = 4) with hy | hy
        · exact False.elim (hne (by simp [hx, hy]))
        · change x.1.1 ≠ y.1.1; rw [hx, hy]; decide
        · change x.1.1 ≠ y.1.1; rw [hx, hy]; decide
        · exact False.elim (hne (by simp [hx, hy]))
      dom_isField := h14, map_one' := fun _ ↦ (twoSet_eqv_eq _ _).mpr rfl
      map_compl' := fun a ha _ ↦ (twoSet_eqv_eq _ _).mpr <| by
        change (if 4 / a.1 = 4 then twoOne else twoZero) =
          twoSwap (if a.1 = 4 then twoOne else twoZero)
        rcases (ha : a.1 = 1 ∨ a.1 = 4) with ha | ha <;> rw [ha] <;> rfl
      map_sup' := fun a b ha hb _ ↦ (twoSet_eqv_eq _ _).mpr <| by
        change (if Nat.lcm a.1 b.1 = 4 then twoOne else twoZero) =
          twoSup (if a.1 = 4 then twoOne else twoZero) (if b.1 = 4 then twoOne else twoZero)
        rcases (ha : a.1 = 1 ∨ a.1 = 4) with ha | ha <;>
          rcases (hb : b.1 = 1 ∨ b.1 = 4) with hb | hb <;> rw [ha, hb] <;> rfl }
  have h2compl : D4.eqv (D4.compl d2) d2 := show (4 / 2 : ℕ) = 2 from rfl
  have huniq : ∀ g : SwapCharI D4, PartialMap.Eqv g.toPartialMap f.toPartialMap := fun g ↦ by
    have hdom : g.dom = F14 := ExtSet.ext fun a ↦ by
      rcases hdiv4 a with h1 | h2 | h4
      · have ha0 : a = D4.zero := Subtype.ext h1
        exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ ha0 ▸ g.dom_isField.zero_mem⟩
      · have ha2 : a = d2 := Subtype.ext h2
        exact ⟨fun hm ↦ False.elim (g.not_mem_dom_of_eqv_compl_self h2compl (ha2 ▸ hm)),
          fun h ↦ by rcases (h : a.1 = 1 ∨ a.1 = 4) with h | h <;> cases h2.symm.trans h⟩
      · have ha1 : a = D4.one := Subtype.ext h4
        exact ⟨fun _ ↦ Or.inr h4, fun _ ↦ ha1 ▸ g.dom_isField.one_mem⟩
    have hval : ∀ (a : D4) (hg : a ∈ g.dom) (hf : a ∈ f.dom),
        twoSet.eqv (g.toPartialMap.apply a hg) (f.toPartialMap.apply a hf) := fun a hg hf ↦ by
      rcases (hf : a.1 = 1 ∨ a.1 = 4) with h1 | h4
      · have h0g := g.dom_isField.zero_mem; have h1g := g.dom_isField.one_mem
        have hc1 := g.dom_isField.compl_mem h1g
        have h0eq : twoSet.eqv (g.toPartialMap.apply D4.zero h0g) twoZero :=
          twoSet.eqv_trans (g.toPartialMap.apply_eqv h0g hc1 (D4.eqv_symm D4.compl_one))
            (twoSet.eqv_trans (g.map_compl' D4.one h1g hc1) ((twoSet_eqv_eq _ _).mpr
              ((congrArg twoSwap ((twoSet_eqv_eq _ _).mp (g.map_one' h1g))).trans twoSwap_one)))
        exact twoSet.eqv_trans (g.toPartialMap.apply_eqv hg h0g h1)
          (twoSet.eqv_trans h0eq ((twoSet_eqv_eq _ _).mpr (by simp [f, h1])))
      · have h1g := g.dom_isField.one_mem
        exact twoSet.eqv_trans (g.toPartialMap.apply_eqv hg h1g h4)
          (twoSet.eqv_trans (g.map_one' h1g) ((twoSet_eqv_eq _ _).mpr (by simp [f, h4])))
    exact ⟨⟨fun a hg ↦ show a ∈ F14 from hdom ▸ hg, hval⟩,
      ⟨fun a hf ↦ show a ∈ g.dom from hdom.symm ▸ hf,
       fun a hf hg ↦ twoSet.eqv_symm (hval a hg hf)⟩⟩
  exact ⟨hnot12, h14, ⟨f, rfl, huniq⟩, h2compl, fun ⟨g, hgt⟩ ↦
    g.not_mem_dom_of_eqv_compl_self h2compl ((PartialMap.isTotal_iff g.toPartialMap).mp hgt d2)⟩

private def boolProdSetoidBA (ineq : Bool × Bool → Bool × Bool → Prop)
    (hirr : ∀ p, ¬ ineq p p) (hsym : ∀ p q, ineq p q → ineq q p)
    (h01 : ineq (false, false) (true, true)) : SetoidBooleanAlgebra.{0} :=
  { SetoidBooleanAlgebra.ofBooleanAlgebra (Bool × Bool) with
    toSetExtIneq := ⟨⟨BSet.ofType (Bool × Bool), ineq, fun p _ hpq hi ↦ hirr p (hpq ▸ hi), hsym⟩,
      fun _ _ _ _ hp hq hi ↦ hp ▸ hq ▸ hi⟩
    zero_ineq_one := h01 }

private def proj1BoolChar {ineq : Bool × Bool → Bool × Bool → Prop}
    {hirr : ∀ p, ¬ ineq p p} {hsym : ∀ p q, ineq p q → ineq q p}
    {h01 : ineq (false, false) (true, true)}
    (hproj : ∀ p q : Bool × Bool, p.1 ≠ q.1 → ineq p q) :
    SetoidBoolChar (boolProdSetoidBA ineq hirr hsym h01) where
  toBMap := ⟨fun (p : Bool × Bool) ↦ if p.1 then twoOne else twoZero,
    fun (_ _ : Bool × Bool) hpq ↦ (twoSet_eqv_eq _ _).mpr (by rw [hpq])⟩
  str_ext' := fun (p q : Bool × Bool) hne ↦ hproj p q fun hp1 ↦
    hne ((twoSet_eqv_eq _ _).mpr (congrArg (fun b : Bool ↦ if b then twoOne else twoZero) hp1))
  map_one' := (twoSet_eqv_eq _ _).mpr rfl
  map_compl' := fun ⟨p1, p2⟩ ↦ (twoSet_eqv_eq _ _).mpr (by cases p1 <;> cases p2 <;> rfl)
  map_sup' := fun ⟨p1, p2⟩ ⟨q1, q2⟩ ↦
    (twoSet_eqv_eq _ _).mpr (by cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl)

/-- On `Bool × Bool` with `x ≠_A y :↔ {x, y} = {(false, false), (true, true)}`, `A` is a
`SetoidBooleanAlgebra` with `IsEmpty (SetoidBoolChar A)` and `IsEmpty (SwapChar A.toSwapAlgebraII)`,
so `0 =_{σA} 1` and `¬(0 ≠_{σA} 1)`. -/
theorem erratum_empty_swapChar_sigma_degenerate :
    ∃ A : SetoidBooleanAlgebra.{0},
      IsEmpty (SetoidBoolChar A) ∧ IsEmpty (SwapChar A.toSwapAlgebraII) ∧
        sigmaEqv A.toSwapAlgebraII A.zero A.one ∧
        ¬ sigmaIneq A.toSwapAlgebraII A.zero A.one := by
  let ineq (p q : Bool × Bool) : Prop :=
    (p = (false, false) ∧ q = (true, true)) ∨ (p = (true, true) ∧ q = (false, false))
  let A := boolProdSetoidBA ineq
    (fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2)
    (fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))
    (Or.inl ⟨rfl, rfl⟩)
  have hemp : IsEmpty (SetoidBoolChar A) := ⟨fun f ↦ by
    rcases twoElem_dichotomy (f (true, false)) with h0 | h1
    · have hne : twoSet.ineq (f (true, false)) (f A.one) := by
        rw [h0, SetoidBoolChar.apply_one f]; decide
      rcases f.str_ext hne with ⟨h1', _⟩ | ⟨h1', _⟩ <;> cases h1'
    · have hne : twoSet.ineq (f (true, false)) (f A.zero) := by
        rw [h1, SetoidBoolChar.apply_zero f]; decide
      rcases f.str_ext hne with ⟨h1', _⟩ | ⟨h1', _⟩ <;> cases h1'⟩
  have hempSwap : IsEmpty (SwapChar A.toSwapAlgebraII) :=
    ⟨fun g ↦ hemp.false (SetoidBoolHom.ofPartSwapHom g)⟩
  exact ⟨A, hemp, hempSwap, fun g ↦ hempSwap.elim g,
    @not_sigmaIneq_of_isEmpty A.toSwapAlgebraII hempSwap A.zero A.one⟩

/-- On `Bool × Bool` with `x ≠_A y :↔ x.1 ≠ y.1 ∨ {x, y} = {(false, false), (false, true)}`, `A`
admits a Boolean character (`Nonempty (SetoidBoolChar A)`), while the non-canonical Boolean pair
`b₀ = (false, false), b₁ = (false, true)` satisfies `b₀ ≠_A b₁` and `¬(b₀ ≠_{σA} b₁)`. -/
theorem erratum_noncanonical_booleans_sigma_bool1_fails :
    ∃ (A : SetoidBooleanAlgebra.{0}) (b0 b1 : A),
      Nonempty (SetoidBoolChar A) ∧ A.ineq b0 b1 ∧
        ¬ sigmaBoolIneq A b0 b1 ∧ ¬ sigmaIneq A.toSwapAlgebraII b0 b1 := by
  let ineq (p q : Bool × Bool) : Prop :=
    p.1 ≠ q.1 ∨ (p = (false, false) ∧ q = (false, true)) ∨ (p = (false, true) ∧ q = (false, false))
  let A := boolProdSetoidBA ineq
    (fun _ h ↦ by
      rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩; · exact h1 rfl
      all_goals cases h1.symm.trans h2)
    (fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
      (fun h2 ↦ Or.inr (h2.elim (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩))))
    (Or.inl Bool.false_ne_true)
  have hno : ¬ sigmaBoolIneq A (false, false) (false, true) := by
    rintro ⟨f, hne⟩
    have htf : f (true, false) = twoOne := by
      rcases twoElem_dichotomy (f (true, false)) with h0 | h1
      · have hne1 : twoSet.ineq (f (true, false)) (f A.one) := by
          rw [h0, SetoidBoolChar.apply_one f]; decide
        rcases f.str_ext hne1 with h1' | ⟨h1', _⟩ | ⟨h1', _⟩; · exact False.elim (h1' rfl)
        all_goals cases h1'
      · exact h1
    have hft : f (false, true) = twoZero := by
      have hc := SetoidBoolChar.apply_compl f ((true, false) : A)
      change f (false, true) = twoSwap (f (true, false)) at hc; rw [hc, htf]; rfl
    have hff : f (false, false) = twoZero := SetoidBoolChar.apply_zero f
    rw [hff, hft] at hne; exact twoSet.not_ineq_self twoZero hne
  exact ⟨A, (false, false), (false, true), ⟨proj1BoolChar fun _ _ ↦ Or.inl⟩,
    Or.inr (Or.inl ⟨rfl, rfl⟩), hno, mt (sigmaBoolIneq_iff_sigmaIneq A _ _).mpr hno⟩

private noncomputable def sixElemX0 : (complSetEvalDom (SetExtIneq.ofType Bool) true).toBSet :=
  ⟨⟨⟨fun b ↦ b = true, fun _ _ h hb ↦ h ▸ hb⟩, strongEmpty (SetExtIneq.ofType Bool),
    fun _ _ b hb ↦ False.elim ((SetExtIneq.ofType Bool).not_ineq_self b hb)⟩, Or.inl rfl⟩

private noncomputable def sixElemSepSwapAlg : SwapAlgebraII.{0} :=
  let X := SetExtIneq.ofType Bool; let U := complSetSwapAlgebraII X; let F := complSetEvalDom X true
  have hF := complSetEvalDom_isFieldOfElems X true
  let one0 : F.toBSet := ⟨ComplSet.oneX X, hF.one_mem⟩
  let fTrue := pointedSwapChar X true; let fFalse := pointedSwapChar X false
  let ineqB (a c : F.toBSet) : Prop :=
    (twoSet.ineq (fTrue.apply a.1 a.2) (fTrue.apply c.1 c.2) ∨
      (∃ (ha : false ∈ a.1.dom) (hc : false ∈ c.1.dom),
        twoSet.ineq (fFalse.apply a.1 ha) (fFalse.apply c.1 hc))) ∨
      (a = one0 ∧ c = sixElemX0) ∨ (a = sixElemX0 ∧ c = one0)
  have hone_ne_x : one0 ≠ sixElemX0 := fun h ↦
    Bool.noConfusion (Eq.mp (congrArg (fun z : F.toBSet ↦ false ∈ z.1.pos) h) (rfl : false = false))
  have hirr : Ineq1 F.toBSet ineqB := fun a c hac hi ↦ by
    have heq : a = c := Subtype.ext (ComplSet.ext_iff_eqv.mpr hac); subst heq
    rcases hi with (h1 | ⟨_, _, h2⟩) | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact twoSet.not_ineq_self _ h1
    · exact twoSet.not_ineq_self _ h2
    · exact hone_ne_x h2
    · exact hone_ne_x h2.symm
  have hsym : Ineq4 F.toBSet ineqB := fun _ _ hi ↦ by
    rcases hi with (h1 | ⟨ha, hc, h2⟩) | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (twoSet.ineq_symm h1))
    · exact Or.inl (Or.inr ⟨hc, ha, twoSet.ineq_symm h2⟩)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  have hext : Ineq2 F.toBSet ineqB := fun _ _ _ _ ha hc hi ↦
    (Subtype.ext (ComplSet.ext_iff_eqv.mpr ha)) ▸ (Subtype.ext (ComplSet.ext_iff_eqv.mpr hc)) ▸ hi
  have h01B : ineqB ⟨U.zero, hF.zero_mem⟩ one0 := Or.inl (Or.inl <| by
    have h0v := pointedSwapChar_apply_of_mem_neg X true U.zero hF.zero_mem rfl
    have h1v := pointedSwapChar_apply_of_mem_pos X true one0.1 one0.2 rfl
    change twoSet.ineq ((pointedSwapChar X true).apply U.zero hF.zero_mem)
      ((pointedSwapChar X true).apply one0.1 one0.2); rw [h0v, h1v]; decide)
  { toSetExtIneq := ⟨⟨F.toBSet, ineqB, hirr, hsym⟩, hext⟩
    sup := fun a b ↦ ⟨U.sup a.1 b.1, hF.sup_mem a.2 b.2⟩
    inf := fun a b ↦ ⟨U.inf a.1 b.1, hF.inf_mem a.2 b.2⟩
    zero := ⟨U.zero, hF.zero_mem⟩, one := one0, compl := fun a ↦ ⟨U.compl a.1, hF.compl_mem a.2⟩
    zeroOf := fun a ↦ ⟨U.zeroOf a.1, hF.zeroOf_mem a.2⟩
    oneOf := fun a ↦ ⟨U.oneOf a.1, hF.oneOf_mem a.2⟩
    sup_congr := fun _ _ _ _ ha hb ↦ U.sup_congr ha hb
    inf_congr := fun _ _ _ _ ha hb ↦ U.inf_congr ha hb
    compl_congr := fun _ _ ha ↦ U.compl_congr ha, zeroOf_congr := fun _ _ ha ↦ U.zeroOf_congr ha
    oneOf_congr := fun _ _ ha ↦ U.oneOf_congr ha
    sup_idem := fun a ↦ U.sup_idem a.1, sup_comm := fun a b ↦ U.sup_comm a.1 b.1
    sup_assoc := fun a b c ↦ U.sup_assoc a.1 b.1 c.1
    sup_inf_left := fun a b c ↦ U.sup_inf_left a.1 b.1 c.1
    zero_ineq_one := h01B, compl_zero := U.compl_zero
    compl_compl := fun a ↦ U.compl_compl a.1, compl_sup := fun a b ↦ U.compl_sup a.1 b.1
    sup_compl_self := fun a ↦ U.sup_compl_self a.1, inf_compl_self := fun a ↦ U.inf_compl_self a.1
    zero_sup := fun a ↦ U.zero_sup a.1, zeroOf_sup := fun a ↦ U.zeroOf_sup a.1
    zeroOf_sup_eq_oneOf_inf := fun a b ↦ U.zeroOf_sup_eq_oneOf_inf a.1 b.1 }

private theorem sixElemSepSwapAlg_equiv_fin6 : Nonempty (sixElemSepSwapAlg ≃ Fin 6) := by
  classical
  let mkCS (p : Bool × Option Bool) : ComplSet (SetExtIneq.ofType Bool).toSetIneq :=
    { pos := ⟨fun b ↦ if b then p.1 = true else p.2 = some true, fun _ _ h hb ↦ h ▸ hb⟩
      neg := ⟨fun b ↦ if b then p.1 = false else p.2 = some false, fun _ _ h hb ↦ h ▸ hb⟩
      disj' := fun b₁ hp b₂ hn h12 ↦ by
        change (if b₁ then _ else _) at hp; change (if b₂ then _ else _) at hn
        subst h12; cases b₁ <;> simp_all }
  have hmk (p : Bool × Option Bool) : true ∈ (mkCS p).dom := by
    cases hp1 : p.1
    · exact Or.inr (show (if true then p.1 = false else p.2 = some false) by simp [hp1])
    · exact Or.inl (show (if true then p.1 = true else p.2 = some true) by simp [hp1])
  let eBoolOpt : sixElemSepSwapAlg ≃ Bool × Option Bool :=
    { toFun := fun a ↦ (decide (true ∈ a.1.pos),
        if false ∈ a.1.pos then some true else if false ∈ a.1.neg then some false else none)
      invFun := fun p ↦ ⟨mkCS p, hmk p⟩
      left_inv := fun a ↦ Subtype.ext <| ComplSet.ext
        (fun b ↦ by
          have := a.1.not_mem_pos_and_neg (x := b); change (if b then _ else _) ↔ b ∈ a.1.pos
          cases b
          · by_cases hp : false ∈ a.1.pos <;> by_cases hn : false ∈ a.1.neg <;> simp_all
          · rcases a.2 with hp | hn <;> simp_all)
        (fun b ↦ by
          have := a.1.not_mem_pos_and_neg (x := b); change (if b then _ else _) ↔ b ∈ a.1.neg
          cases b
          · by_cases hp : false ∈ a.1.pos <;> by_cases hn : false ∈ a.1.neg <;> simp_all
          · rcases a.2 with hp | hn <;> simp_all)
      right_inv := fun ⟨p1, p2⟩ ↦ by
        have hpT : (true ∈ (mkCS (p1, p2)).pos) ↔ p1 = true := Iff.rfl
        have hpF : (false ∈ (mkCS (p1, p2)).pos) ↔ p2 = some true := Iff.rfl
        have hnF : (false ∈ (mkCS (p1, p2)).neg) ↔ p2 = some false := Iff.rfl
        simp only [hpT, hpF, hnF]; cases p1 <;> rcases p2 with _ | _ | _ <;> simp }
  let eFin6 : Bool × Option Bool ≃ Fin 6 :=
    { toFun := fun | (false, none) => 0 | (false, some false) => 1 | (false, some true) => 2
                   | (true, none) => 3 | (true, some false) => 4 | (true, some true) => 5
      invFun := fun | ⟨0, _⟩ => (false, none) | ⟨1, _⟩ => (false, some false)
                    | ⟨2, _⟩ => (false, some true) | ⟨3, _⟩ => (true, none)
                    | ⟨4, _⟩ => (true, some false) | ⟨5, _⟩ => (true, some true)
      left_inv := fun ⟨b, o⟩ ↦ by cases b <;> rcases o with _ | _ | _ <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by
        rcases i with _ | _ | _ | _ | _ | _ | i <;> [rfl; rfl; rfl; rfl; rfl; rfl; omega] }
  exact ⟨eBoolOpt.trans eFin6⟩

/-- Six-element separated `SwapAlgebraII` `B` (`{𝑨 ∈ ℰ^)( (Bool) | true ∈ dom(𝑨)} ≃ Fin 6` with
`B.ineq` given by pointed-character value inequality or `{1, x}`) satisfying `B.IsSeparated` and
`¬ B.IsCharStrong`, on which `sigmaHomLiftWeak` for `h = PartSwapHom.id B` fails
`PartialMap.IsStrExt`. -/
theorem erratum_sigmaHomLiftWeak_not_strExt :
    ∃ (B : SwapAlgebraII.{0}) (hsep : B.IsSeparated),
      Nonempty (B ≃ Fin 6) ∧ ¬ B.IsCharStrong ∧
        ¬ (let _ := hsep.nonempty_swapChar
           (sigmaHomLiftWeak hsep (PartSwapHom.id B)
             (PartSwapHom.id_isSigmaDomExt B)).toPartialMap).IsStrExt := by
  let X := SetExtIneq.ofType Bool; let U := complSetSwapAlgebraII X
  have hF := complSetEvalDom_isFieldOfElems X true
  let B := sixElemSepSwapAlg
  let fTrue := pointedSwapChar X true; let fFalse := pointedSwapChar X false
  let gT : SwapChar B :=
    { dom := ExtSet.univ B.toBSet
      toBMap := ⟨fun z ↦ fTrue.apply z.1.1 z.1.2, fun z w hzw ↦ fTrue.apply_eqv z.1.2 w.1.2 hzw⟩
      str_ext' := fun _ _ hne ↦ Or.inl (Or.inl hne), dom_isField := isFieldOfElems_univ B
      map_one' := fun _ ↦ fTrue.map_one hF.one_mem
      map_compl' := fun a _ _ ↦ fTrue.map_compl a.2 (hF.compl_mem a.2)
      map_sup' := fun a b _ _ _ ↦ fTrue.map_sup a.2 b.2 (hF.sup_mem a.2 b.2) }
  let gF : SwapChar B :=
    { dom := ⟨fun a ↦ false ∈ a.1.dom, fun _ y hab h ↦ by
        change false ∈ y.1.dom; rwa [← ComplSet.ext_iff_eqv.mpr hab]⟩
      toBMap := ⟨fun z ↦ fFalse.apply z.1.1 z.2, fun z w hzw ↦ fFalse.apply_eqv z.2 w.2 hzw⟩
      str_ext' := fun z w hne ↦ Or.inl (Or.inr ⟨z.2, w.2, hne⟩)
      dom_isField := ⟨Or.inl rfl, fun _ h ↦ h.symm, fun a b ↦
        (complSetEvalDom_isFieldOfElems X false).sup_mem_iff (a := a.1) (b := b.1)⟩
      map_one' := fun h1 ↦ fFalse.map_one h1
      map_compl' := fun _ ha hca ↦ fFalse.map_compl ha hca
      map_sup' := fun _ _ ha hb hab ↦ fFalse.map_sup ha hb hab }
  have hsep : B.IsSeparated := fun a b h ↦ by
    have hsub : ∀ c d : B, (c ∈ gF.dom → d ∈ gF.dom) →
        (∀ (hc : c ∈ gF.dom) (hd : d ∈ gF.dom), twoSet.eqv (gF.apply c hc) (gF.apply d hd)) →
        twoSet.eqv (gT.apply c (B.eqv_refl c)) (gT.apply d (B.eqv_refl d)) →
        c.1.pos ⊆ d.1.pos ∧ c.1.neg ⊆ d.1.neg := fun c d hdom hvalF hvalT ↦
      ⟨fun b₀ hb₀ ↦ by
        cases b₀
        · exact (pointedSwapChar_apply_eq_one_iff X false d.1 (hdom (Or.inl hb₀))).mp
            (((twoSet_eqv_eq _ _).mp (hvalF (Or.inl hb₀) (hdom (Or.inl hb₀)))).symm.trans
              (pointedSwapChar_apply_of_mem_pos X false c.1 (Or.inl hb₀) hb₀))
        · exact (pointedSwapChar_apply_eq_one_iff X true d.1 d.2).mp
            (((twoSet_eqv_eq _ _).mp hvalT).symm.trans
              (pointedSwapChar_apply_of_mem_pos X true c.1 c.2 hb₀)),
       fun b₀ hb₀ ↦ by
        cases b₀
        · exact (pointedSwapChar_apply_eq_zero_iff X false d.1 (hdom (Or.inr hb₀))).mp
            (((twoSet_eqv_eq _ _).mp (hvalF (Or.inr hb₀) (hdom (Or.inr hb₀)))).symm.trans
              (pointedSwapChar_apply_of_mem_neg X false c.1 (Or.inr hb₀) hb₀))
        · exact (pointedSwapChar_apply_eq_zero_iff X true d.1 d.2).mp
            (((twoSet_eqv_eq _ _).mp hvalT).symm.trans
              (pointedSwapChar_apply_of_mem_neg X true c.1 c.2 hb₀))⟩
    have hab := hsub a b (h gF).1 (h gF).2.2 ((h gT).2.2 (B.eqv_refl a) (B.eqv_refl b))
    have hba := hsub b a (h gF).2.1 (fun hb ha ↦ twoSet.eqv_symm ((h gF).2.2 ha hb))
      (twoSet.eqv_symm ((h gT).2.2 (B.eqv_refl a) (B.eqv_refl b)))
    exact ⟨⟨hab.1, hba.2⟩, ⟨hba.1, hab.2⟩⟩
  let nyCS : ComplSet (SetExtIneq.ofType Bool).toSetIneq :=
    ⟨⟨fun b ↦ b = true, fun _ _ h hb ↦ h ▸ hb⟩, ⟨fun b ↦ b = false, fun _ _ h hb ↦ h ▸ hb⟩,
     fun _ hx _ hy ↦ by subst hx hy; decide⟩
  let ny : B := ⟨nyCS, Or.inl rfl⟩
  have htot_ny : U.IsTotalElem nyCS := (complSetSwapAlgebraII_isTotalElem_iff X nyCS).mpr
    ((ComplSet.isTotal_iff nyCS).mpr fun b ↦ Bool.rec (Or.inr rfl) (Or.inl rfl) b)
  have hsup_ny : B.eqv (B.sup (B.compl ny) ny) B.one :=
    U.eqv_trans (U.sup_comm _ _) (U.eqv_trans (U.sup_compl_self nyCS) htot_ny)
  have honeOf_x : B.eqv (B.oneOf sixElemX0) sixElemX0 := ComplSet.ext_iff_eqv.mp <| ComplSet.ext
    (fun b ↦ ⟨fun h ↦ h.elim id fun hx ↦ False.elim (X.not_ineq_self b hx), Or.inl⟩)
    (fun _ ↦ Iff.rfl)
  have hnot_ineq_x_ny : ¬ B.ineq sixElemX0 ny := by
    rintro ((hT | ⟨hxf, _, _⟩) | ⟨hx1, _⟩ | ⟨_, hny1⟩)
    · have h1 := pointedSwapChar_apply_of_mem_pos X true sixElemX0.1 sixElemX0.2 rfl
      have h2 := pointedSwapChar_apply_of_mem_pos X true ny.1 ny.2 rfl
      change twoSet.ineq ((pointedSwapChar X true).apply sixElemX0.1 sixElemX0.2)
        ((pointedSwapChar X true).apply ny.1 ny.2) at hT
      rw [h1, h2] at hT; exact twoSet.not_ineq_self twoOne hT
    · exact hxf.elim Bool.noConfusion (X.not_ineq_self false)
    · exact Bool.noConfusion
        (Eq.mp (congrArg (fun z : B ↦ false ∈ z.1.pos) hx1.symm) (rfl : false = false))
    · exact X.not_ineq_self false
        (Eq.mp (congrArg (fun z : B ↦ false ∈ z.1.neg) hny1) (rfl : false = false))
  have hnot_sig : ¬ sigmaIneq B B.one sixElemX0 := by
    rintro ⟨g, hw⟩
    have hny_mem : ny ∈ g.dom := (g.dom_isField.sup_mem_iff.mp
      (g.dom.mem_of_eqv (B.eqv_symm hsup_ny) g.dom_isField.one_mem)).2
    rcases hw.to_raw with ⟨_, hx_compl⟩ | ⟨_, h1_compl⟩ | ⟨h1, hx, hne⟩
    · exact hnot_ineq_x_ny (hx_compl hny_mem)
    · exact B.not_ineq_self B.one (h1_compl g.dom_isField.one_mem)
    · have h1x := g.dom_isField.oneOf_mem hx
      have hgx : g.apply sixElemX0 hx = twoOne :=
        ((twoSet_eqv_eq _ _).mp (g.apply_eqv hx h1x (B.eqv_symm honeOf_x))).trans
          (SwapChar.apply_oneOf g sixElemX0 h1x)
      rw [SwapChar.apply_one g h1, hgx] at hne; exact twoSet.not_ineq_self twoOne hne
  have h1x : B.ineq B.one sixElemX0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨B, hsep, sixElemSepSwapAlg_equiv_fin6, fun hcs ↦ hnot_sig (hcs h1x), ?_⟩
  let _ := hsep.nonempty_swapChar
  exact fun hstr ↦ hnot_sig
    ((PartialMap.isStrExt_iff _).mp hstr (B.eqv_refl B.one) (B.eqv_refl sixElemX0) h1x)

/-- Non-vacuity benchmark for Section 9: `complSetSwapAlgebraII natSetExtIneq` (`ℰ^)( (ℕ)`) is
separated, character-strong, contains strictly partial complemented subsets outside `totalExtSet`,
and embeds into `ℰ^)( (Â)` via `stone_representation`. -/
theorem nonvacuity_strictly_partial_separated_swap :
    let A := complSetSwapAlgebraII natSetExtIneq
    A.IsSeparated ∧ A.IsCharStrong ∧
      (∃ c : A, c ∉ totalExtSet A.toSwapAlgebra) ∧
      (@stoneHom A (complSetSwapAlgebraII_isSeparated natSetExtIneq).nonempty_swapChar).IsEmbedding
    := by
  let A := complSetSwapAlgebraII natSetExtIneq
  let c : ComplSet natSetExtIneq.toSetIneq :=
    ⟨ExtSet.singleton natSetExtIneq.toBSet 0, strongEmpty natSetExtIneq,
     fun _ _ y hy ↦ False.elim (natSetExtIneq.not_ineq_self y hy)⟩
  have hnc : c ∉ totalExtSet A.toSwapAlgebra := fun htot ↦
    ((ComplSet.isTotal_iff c).mp
      ((complSetSwapAlgebraII_isTotalElem_iff natSetExtIneq c).mp htot) 1).elim
      Nat.one_ne_zero (natSetExtIneq.not_ineq_self 1)
  exact ⟨complSetSwapAlgebraII_isSeparated natSetExtIneq,
    complSetSwapAlgebraII_isCharStrong natSetExtIneq, ⟨c, hnc⟩,
    (stone_representation (complSetSwapAlgebraII_isSeparated natSetExtIneq)).2.1⟩

/-- Non-vacuity benchmark for Section 11: `Bool × Bool` with `x ≠_A y :↔ x.1 ≠ y.1` is an
unseparated `SetoidBooleanAlgebra` with `Nonempty (SetoidBoolChar A)` whose Stone-Čech reflection
`sigmaBooleanAlgebra A` is separated and identifies `(false, false)` with `(false, true)`. -/
theorem nonvacuity_unseparated_boolean_stone_cech :
    ∃ (A : SetoidBooleanAlgebra.{0}) (hchar : Nonempty (SetoidBoolChar A)) (a b : A),
      ¬ A.IsSeparated ∧ ¬ A.eqv a b ∧
        (@sigmaBooleanAlgebra A hchar).IsSeparated ∧
        (@sigmaBooleanAlgebra A hchar).eqv a b := by
  let A := boolProdSetoidBA (fun p q ↦ p.1 ≠ q.1)
    (fun _ h ↦ h rfl) (fun _ _ h ↦ h.symm) Bool.false_ne_true
  have hchar : Nonempty (SetoidBoolChar A) := ⟨proj1BoolChar fun _ _ h ↦ h⟩
  have hsig : (@sigmaBooleanAlgebra A hchar).eqv (false, false) (false, true) := fun f ↦ by
    rcases twoElem_dichotomy (f (false, false)) with h1 | h1 <;>
      rcases twoElem_dichotomy (f (false, true)) with h2 | h2
    · exact (twoSet_eqv_eq _ _).mpr (h1.trans h2.symm)
    · have hi : twoSet.ineq (f (false, false)) (f (false, true)) := by rw [h1, h2]; decide
      exact False.elim (f.str_ext hi rfl)
    · have hi : twoSet.ineq (f (false, false)) (f (false, true)) := by rw [h1, h2]; decide
      exact False.elim (f.str_ext hi rfl)
    · exact (twoSet_eqv_eq _ _).mpr (h1.trans h2.symm)
  have hneAB : ¬ A.eqv (false, false) (false, true) := fun h ↦ by cases h
  exact ⟨A, hchar, (false, false), (false, true), fun hsep ↦ hneAB (hsep hsig), hneAB,
    @sigmaBooleanAlgebra_isSeparated A hchar, hsig⟩

end Papers.arxiv_2606_08176

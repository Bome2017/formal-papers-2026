module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2609_06428.HilbertLattice
public import Papers.arxiv_2609_06428.LatticeFoundations
public import Papers.arxiv_2609_06428.NonSelfDualSnake

/-!
# Complete-Lattice, Modular-Lattice, and Hilbert-Lattice Models of the Snake Lemma

This module formalizes Sections 8.6 (`\label{SS:ModelLattices}`) and 9.7 (`\label{SS:NSDHilbert}`)
of Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma* (`arXiv:2609.06428v1`):

1. **2-z-exact structure and normality in `SupCat.{u}` (`\label{P:SupBizero}`,
   `\label{P:SupKernels}`, `\label{C:SupNormal}`)**: the one-element strong bizero object
   `supCatBizero`, explicit down-segment 2-kernels (`Set.Iic`) and up-segment 2-cokernels
   (`Set.Ici`), characterizations of normal 2-monomorphisms, normal 2-epimorphisms, and normal
   1-cells, and closure of both normal classes under composition.
2. **Antinormal 1-cells, transpositions, and modularity (`\label{P:SupAntinormal}`,
   `\label{P:SupModular}`)**: characterization of antinormal 1-cells up to outer equivalences as
   `sSupHom.antinormalSupMap a b`, equivalence of normality of `antinormalSupMap a b` with
   bijectivity of `sSupHom.transpositionMap a b`, equivalence of pointwise `(DI2)` at `L` with
   `IsModularLattice L`, and refutation of `IsTwoDiExact SupCat.{u}` via `ULift.{u} PentagonN5`.
3. **Closed lattice classes `SupClassCat` and the modular model `SupModCat` (`\label{P:SupClass}`,
   `\label{T:LatticeModel}`, `\label{Rem Lattice Sharp}`)**: `ClosedLatticeClass`, the full
   sub-2-category `SupClassCat P`, characterizations of `IsTwoDiExact` and
   `DinversionPreservesNormality`, 2-di-exactness of `SupModCat.{u}`, `snake_lemma_supModCat`, and
   the `Fin 3` sharpness counterexample showing `IsNormal1Cell g` cannot be dropped.
4. **Homological self-duality of `SupCat` vs. failure of `(DPN)` (`\label{P:SupNotDPN}`)**:
   `SupCat.{u}` is homologically self-dual and 2-Grandis-homological, yet fails
   `DinversionPreservesNormality`.
5. **Hilbert subspace lattices `SupHilCat.{u}` and finite-length collapse (`\label{T:HilbertModel}`,
   `\label{P:FiniteLength}`)**: `IsHilbertSubspaceLattice`, `DinversionPreservesNormality` and
   failure of `IsTwoDiExact` on `SupHilCat.{u}`, `snake_lemma_supHilCat`, and equivalence of
   `DinversionPreservesNormality` with `IsTwoDiExact` under finite-length chain conditions.

## Main declarations

- `supCatBizero`, `isStrongBizero_supCatBizero`, `instHasStrongBizeroSupCat`,
  `instIsTwoZExactSupCat`, `isShortTwoExact_iicIncl_iciProj`,
  `instIsNormalTwoMonoClosedSupCat`, `instIsNormalTwoEpiClosedSupCat`
- `isNormal1Cell_antinormalSupMap_iff`,
  `isModularLattice_iff_forall_isNormal1Cell_antinormalSupMap`,
  `SupCat.isModularLattice_iff_pointwise_di2`, `not_isTwoDiExact_supCat`
- `ClosedLatticeClass`, `SupClassCat`, `isTwoDiExact_supClassCat_iff`,
  `dinversionPreservesNormality_supClassCat_iff`, `SupModCat`, `instIsTwoDiExactSupModCat`,
  `snake_lemma_supModCat`, `sharpCounterexampleLadder`,
  `not_exists_connecting_sharpCounterexampleLadder`
- `instIsHomologicallySelfDualSupCat`, `instIsTwoGrandisHomologicalSupCat`,
  `not_dinversionPreservesNormality_supCat`
- `IsHilbertSubspaceLattice`, `SupHilCat`, `SupHilCat.ofHilbertSpace`,
  `instDinversionPreservesNormalitySupHilCat`, `not_isTwoDiExact_supHilCat`,
  `snake_lemma_supHilCat`, `dinversionPreservesNormality_supClassCat_iff_isTwoDiExact`

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category
open scoped ENNReal Papers.arxiv_2609_06428.Bicategory

universe u

/-! ### 1. Order-Isomorphism Transport and Basic `SupCat` Equivalences -/

section OrderIsoTransport

/-- Turn an order isomorphism between complete lattices into a `sSupHom`. -/
def sSupHom.ofOrderIso {L M : Type*} [CompleteLattice L] [CompleteLattice M] (e : L ≃o M) :
    sSupHom L M :=
  sSupHom.ofGaloisConnection (g := e.symm) fun x y ↦
    ⟨fun h ↦ e.le_iff_le.mp (by simpa [OrderIso.apply_symm_apply] using h),
      fun h ↦ by simpa [OrderIso.apply_symm_apply] using e.monotone h⟩

@[simp]
theorem sSupHom.ofOrderIso_apply {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    (e : L ≃o M) (x : L) : sSupHom.ofOrderIso e x = e x := rfl

private theorem isModularPair_iff_of_orderIso {L M : Type*} [Lattice L] [Lattice M]
    (e : L ≃o M) (a b : L) : IsModularPair a b ↔ IsModularPair (e a) (e b) :=
  ⟨fun h c hc ↦ by
      have hstep := congrArg e (h (e.symm c) (e.le_iff_le.mp (by simpa using hc)))
      simpa [map_sup, map_inf] using hstep,
    fun h c hc ↦ by
      have hstep := congrArg e.symm (h (e c) (e.monotone hc))
      simpa [map_sup, map_inf] using hstep⟩

private theorem isDualModularPair_iff_of_orderIso {L M : Type*} [Lattice L] [Lattice M]
    (e : L ≃o M) (a b : L) : IsDualModularPair a b ↔ IsDualModularPair (e a) (e b) :=
  ⟨fun h c hc ↦ by
      have hstep := congrArg e (h (e.symm c) (e.le_iff_le.mp (by simpa using hc)))
      simpa [map_sup, map_inf] using hstep,
    fun h c hc ↦ by
      have hstep := congrArg e.symm (h (e c) (e.monotone hc))
      simpa [map_sup, map_inf] using hstep⟩

/-- Modularity of lattices is invariant under order isomorphism. -/
theorem isModularLattice_iff_of_orderIso {L M : Type*} [Lattice L] [Lattice M] (e : L ≃o M) :
    IsModularLattice L ↔ IsModularLattice M := by
  rw [isModularLattice_iff_forall_isModularPair, isModularLattice_iff_forall_isModularPair]
  exact ⟨fun h a b ↦ by
      simpa [OrderIso.apply_symm_apply] using
        (isModularPair_iff_of_orderIso e (e.symm a) (e.symm b)).mp (h _ _),
    fun h a b ↦ (isModularPair_iff_of_orderIso e a b).mpr (h (e a) (e b))⟩

/-- Transposition-symmetry of complete lattices is invariant under order isomorphism. -/
theorem isTranspositionSymmetric_iff_of_orderIso {L M : Type*} [CompleteLattice L]
    [CompleteLattice M] (e : L ≃o M) :
    IsTranspositionSymmetric L ↔ IsTranspositionSymmetric M := by
  have hbij : ∀ a b : L, Function.Bijective (sSupHom.transpositionMap a b) ↔
      Function.Bijective (sSupHom.transpositionMap (e a) (e b)) := fun a b ↦ by
    rw [bijective_transpositionMap_iff_isModularPair_and_isDualModularPair,
      bijective_transpositionMap_iff_isModularPair_and_isDualModularPair,
      isModularPair_iff_of_orderIso e b a, isDualModularPair_iff_of_orderIso e a b]
  refine ⟨fun h x y ↦ ?_, fun h a b ↦ (hbij a b).trans ((h (e a) (e b)).trans (hbij b a).symm)⟩
  obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  exact (hbij a b).symm.trans ((h a b).trans (hbij b a))

/-- Lifted `Lattice` structure on `ULift.{u} PentagonN5`. -/
scoped instance instLatticeULiftPentagonN5 : Lattice (ULift.{u} PentagonN5) where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  le_refl a := le_refl a.down
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ULift.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup a b := ULift.up (a.down ⊔ b.down)
  le_sup_left a b := le_sup_left (a := a.down) (b := b.down)
  le_sup_right a b := le_sup_right (a := a.down) (b := b.down)
  sup_le _ _ _ := sup_le
  inf a b := ULift.up (a.down ⊓ b.down)
  inf_le_left a b := inf_le_left (a := a.down) (b := b.down)
  inf_le_right a b := inf_le_right (a := a.down) (b := b.down)
  le_inf _ _ _ := le_inf

/-- Lifted `CompleteLattice` structure on `ULift.{u} PentagonN5` for universe-polymorphic
counterexamples in `SupCat.{u}`. -/
noncomputable scoped instance instCompleteLatticeULiftPentagonN5 :
    CompleteLattice (ULift.{u} PentagonN5) where
  sSup S := ULift.up (sSup (ULift.down '' S))
  isLUB_sSup _S :=
    ⟨fun x hx ↦ le_sSup (α := PentagonN5) ⟨x, hx, rfl⟩,
      fun _ hb ↦ sSup_le (α := PentagonN5) fun _ ⟨_, hx, hxe⟩ ↦ hxe ▸ hb hx⟩
  sInf S := ULift.up (sInf (ULift.down '' S))
  isGLB_sInf _S :=
    ⟨fun x hx ↦ sInf_le (α := PentagonN5) ⟨x, hx, rfl⟩,
      fun _ hb ↦ le_sInf (α := PentagonN5) fun _ ⟨_, hx, hxe⟩ ↦ hxe ▸ hb hx⟩
  top := ULift.up ⊤
  le_top a := le_top (a := a.down)
  bot := ULift.up ⊥
  bot_le a := bot_le (a := a.down)

/-- Canonical order isomorphism `ULift.{u} PentagonN5 ≃o PentagonN5`. -/
def PentagonN5.uliftOrderIso : ULift.{u} PentagonN5 ≃o PentagonN5 where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `ULift.{u} PentagonN5` is not modular. -/
theorem PentagonN5.not_isModularLattice_ulift : ¬ IsModularLattice (ULift.{u} PentagonN5) :=
  fun h ↦ PentagonN5.not_isModularLattice ((isModularLattice_iff_of_orderIso uliftOrderIso).1 h)

/-- `ULift.{u} PentagonN5` is not transposition-symmetric. -/
theorem PentagonN5.not_isTranspositionSymmetric_ulift :
    ¬ IsTranspositionSymmetric (ULift.{u} PentagonN5) := fun h ↦
  PentagonN5.not_isTranspositionSymmetric
    ((isTranspositionSymmetric_iff_of_orderIso uliftOrderIso).1 h)

end OrderIsoTransport

namespace SupCat

/-- Bundle a `sSupHom` between complete lattices as a 1-morphism in `SupCat.{u}`. -/
abbrev ofHom {L M : Type u} [CompleteLattice L] [CompleteLattice M] (f : sSupHom L M) :
    SupCat.of L ⟶ SupCat.of M := f

/-- Down-segment inclusion `Set.Iic a ⟶ L` for `L : SupCat.{u}` and `a : L`. -/
abbrev iicIncl (L : SupCat.{u}) (a : L) : SupCat.of (Set.Iic a) ⟶ L := sSupHom.iicIncl a

/-- Up-segment projection `L ⟶ Set.Ici s` for `L : SupCat.{u}` and `s : L`. -/
abbrev iciProj (L : SupCat.{u}) (s : L) : L ⟶ SupCat.of (Set.Ici s) := sSupHom.iciProj s

/-- Promote an order isomorphism `e : L ≃o M` to an internal equivalence in `SupCat.{u}`. -/
def equivOfOrderIso {L M : Type u} [CompleteLattice L] [CompleteLattice M] (e : L ≃o M) :
    Bicategory.Equivalence (SupCat.of L) (SupCat.of M) where
  hom := ofHom (sSupHom.ofOrderIso e)
  inv := ofHom (sSupHom.ofOrderIso e.symm)
  unit := eqToIso (_root_.sSupHom.ext fun x ↦ (e.symm_apply_apply x).symm)
  counit := eqToIso (_root_.sSupHom.ext fun y ↦ e.apply_symm_apply y)
  left_triangle := Iso.ext (Subsingleton.elim _ _)

/-- Extract an order isomorphism `L ≃o M` from an internal equivalence `f : L ⟶ M` in
`SupCat.{u}`. -/
noncomputable def orderIsoOfIsEquivalence {L M : SupCat.{u}} {f : L ⟶ M}
    (hf : IsEquivalence f) : L ≃o M :=
  let ef := @IsEquivalence.asEquivalence _ _ _ _ f hf
  have hleft : Function.LeftInverse (hom ef.inv) (hom f) :=
    fun x ↦ congrArg (fun h : L ⟶ L ↦ hom h x) (Bicategory.eq_of_iso ef.unit.symm)
  have hright : Function.RightInverse (hom ef.inv) (hom f) :=
    fun y ↦ congrArg (fun h : M ⟶ M ↦ hom h y) (Bicategory.eq_of_iso ef.counit)
  { toFun := hom f, invFun := hom ef.inv, left_inv := hleft, right_inv := hright
    map_rel_iff' := fun {x y} ↦
      ⟨fun h ↦ by simpa [hleft x, hleft y] using OrderHomClass.mono (hom ef.inv) h,
        fun h ↦ OrderHomClass.mono (hom f) h⟩ }

@[simp]
theorem orderIsoOfIsEquivalence_apply {L M : SupCat.{u}} {f : L ⟶ M} (hf : IsEquivalence f)
    (x : L) : orderIsoOfIsEquivalence hf x = hom f x := rfl

/-- In `SupCat.{u}`, a 1-morphism is an internal equivalence iff its underlying map is bijective
(`\label{Rem Locally Ordered}`). -/
theorem isEquivalence_iff_bijective {L M : SupCat.{u}} (f : L ⟶ M) :
    IsEquivalence f ↔ Function.Bijective (hom f) := by
  refine ⟨fun hf ↦ (orderIsoOfIsEquivalence hf).bijective, fun hbij ↦ ?_⟩
  obtain ⟨hl, hr⟩ := bijective_iff_left_right_inv_of_galoisConnection
    (sSupHom.galoisConnection_rightAdjoint (hom f)) |>.mp hbij
  let g : M ⟶ L :=
    { toFun := sSupHom.rightAdjoint (hom f)
      map_sSup' := fun S ↦ hbij.1 <| by
        rw [hr, map_sSup (hom f), ← Set.image_comp, show hom f ∘ _ = id from funext hr,
          Set.image_id] }
  rw [isEquivalence_iff_isBiInvertible, isBiInvertible_iff,
    hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff]
  exact ⟨⟨g, ⟨eqToIso (_root_.sSupHom.ext hr)⟩⟩, ⟨g, ⟨eqToIso (_root_.sSupHom.ext hl)⟩⟩⟩

/-- Any order-reflecting 1-morphism in `SupCat.{u}` is a 2-monomorphism. -/
theorem isTwoMono_of_le_imp_le {K L : SupCat.{u}} {k : K ⟶ L}
    (hk : ∀ x y : K, hom k x ≤ hom k y → x ≤ y) : IsTwoMono k := fun _ u v lam ↦
  ⟨twoHomOfLe fun z ↦ hk (hom u z) (hom v z) (le_of_twoHom lam z),
    Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Any surjective 1-morphism in `SupCat.{u}` is a 2-epimorphism. -/
theorem isTwoEpi_of_surjective {L Q : SupCat.{u}} {q : L ⟶ Q}
    (hq : Function.Surjective (hom q)) : IsTwoEpi q := fun _ u v lam ↦
  ⟨twoHomOfLe fun y ↦ by obtain ⟨x, rfl⟩ := hq y; exact le_of_twoHom lam x,
    Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

end SupCat

/-! ### 2. 2-Z-Exact Structure, Normality, and Composition Closure in `SupCat` (§8.6) -/

section SupCatZExact

/-- The one-element complete lattice `PUnit.{u + 1}` bundled as an object of `SupCat.{u}`
(`\label{P:SupBizero}`). -/
abbrev supCatBizero : SupCat.{u} := SupCat.of PUnit.{u + 1}

private def toSupCatBizeroHom (A : SupCat.{u}) : A ⟶ supCatBizero.{u} where
  toFun _ := PUnit.unit
  map_sSup' _ := Subsingleton.elim _ _

private def fromSupCatBizeroHom (A : SupCat.{u}) : supCatBizero.{u} ⟶ A where
  toFun _ := ⊥
  map_sSup' _ :=
    (le_bot_iff.mp (sSup_le fun _ hb ↦ by rcases hb with ⟨_, _, rfl⟩; exact le_rfl)).symm

/-- **Proposition (`\label{P:SupBizero}`)**: the one-element complete lattice `supCatBizero` is a
strong bizero object of `SupCat.{u}`. -/
theorem isStrongBizero_supCatBizero : IsStrongBizero supCatBizero.{u} := by
  refine ⟨(isBizero_iff_unique supCatBizero.{u}).2 fun A ↦ ⟨⟨⟨toSupCatBizeroHom A⟩, fun f g ↦ ?_⟩,
      ⟨⟨fromSupCatBizeroHom A⟩, fun f g ↦ ?_⟩⟩, fun A C f g hf hg ↦ ?_⟩
  · exact ⟨{ default := eqToHom (sSupHom.ext fun _ ↦ Subsingleton.elim _ _)
             uniq := fun _ ↦ Subsingleton.elim _ _ }⟩
  · have hfg : f = g := sSupHom.ext fun _ ↦ by
      change SupCat.hom f ⊥ = SupCat.hom g ⊥; rw [map_bot, map_bot]
    exact ⟨{ default := eqToHom hfg, uniq := fun _ ↦ Subsingleton.elim _ _ }⟩
  · obtain ⟨t₁, i₁, rfl⟩ := hf; obtain ⟨t₂, i₂, rfl⟩ := hg
    have hfg : t₁ ≫ i₁ = t₂ ≫ i₂ := sSupHom.ext fun _ ↦ by
      change SupCat.hom i₁ ⊥ = SupCat.hom i₂ ⊥; rw [map_bot, map_bot]
    exact ⟨{ default := eqToHom hfg, uniq := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- `SupCat.{u}` has a strong bizero object (`\label{P:SupBizero}`). -/
instance instHasStrongBizeroSupCat : HasStrongBizero SupCat.{u} :=
  ⟨⟨supCatBizero.{u}, isStrongBizero_supCatBizero⟩⟩

/-- In `SupCat.{u}`, a 1-morphism `f : L ⟶ M` is essentially null iff it sends every element to
`⊥`. -/
theorem SupCat.isEssNull_iff {L M : SupCat.{u}} (f : L ⟶ M) :
    IsEssNull f ↔ ∀ x : L, SupCat.hom f x = ⊥ := by
  rw [isEssNull_iff_exists_iso_factorsThrough isStrongBizero_supCatBizero.1]
  refine ⟨fun ⟨n, ⟨t, i, hti⟩, ⟨e⟩⟩ x ↦ ?_, fun h ↦ ?_⟩
  · subst hti; rw [Bicategory.eq_of_iso e]
    change SupCat.hom i ⊥ = ⊥; exact map_bot _
  · exact ⟨toSupCatBizeroHom L ≫ fromSupCatBizeroHom M,
      ⟨toSupCatBizeroHom L, fromSupCatBizeroHom M, rfl⟩,
      ⟨eqToIso (sSupHom.ext fun x ↦ h x)⟩⟩

/-- An object of `SupCat.{u}` is trivial iff its carrier is `Subsingleton`. -/
theorem SupCat.isTrivialObj_iff (L : SupCat.{u}) : IsTrivialObj L ↔ Subsingleton L := by
  rw [_root_.Papers.arxiv_2609_06428.isTrivialObj_iff, SupCat.isEssNull_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ (h x).trans (h y).symm⟩, fun _ x ↦ Subsingleton.elim x ⊥⟩

/-- Largest element `a = sSup {x | f x = ⊥}` annihilated by `f : L ⟶ M` (`\label{P:SupKernels}`). -/
def supCatKerElem {L M : SupCat.{u}} (f : L ⟶ M) : L :=
  sSup {x : L | SupCat.hom f x = ⊥}

@[simp]
theorem map_supCatKerElem {L M : SupCat.{u}} (f : L ⟶ M) :
    SupCat.hom f (supCatKerElem f) = ⊥ :=
  le_bot_iff.mp <| (map_sSup (SupCat.hom f) _).trans_le <|
    sSup_le fun _ ⟨_, hx, hxe⟩ ↦ hxe ▸ le_of_eq hx

/-- Explicit 2-kernel object `Set.Iic (supCatKerElem f)` in `SupCat.{u}`
(`\label{P:SupKernels}`). -/
abbrev supCatKerObj {L M : SupCat.{u}} (f : L ⟶ M) : SupCat.{u} :=
  SupCat.of (Set.Iic (supCatKerElem f))

/-- Explicit 2-kernel inclusion `supCatKerObj f ⟶ L` in `SupCat.{u}` (`\label{P:SupKernels}`). -/
abbrev supCatKer {L M : SupCat.{u}} (f : L ⟶ M) : supCatKerObj f ⟶ L :=
  SupCat.iicIncl L (supCatKerElem f)

/-- `supCatKer f` is a 2-kernel of `f` in `SupCat.{u}` (`\label{P:SupKernels}`). -/
theorem isTwoKernel_supCatKer {L M : SupCat.{u}} (f : L ⟶ M) : IsTwoKernel (supCatKer f) f := by
  refine (isTwoKernel_iff _ _).2 ⟨(SupCat.isEssNull_iff _).2 fun x ↦ le_bot_iff.mp <|
      (OrderHomClass.mono (SupCat.hom f) x.2).trans (le_of_eq (map_supCatKerElem f)),
    fun Z z hz ↦ ?_, SupCat.isTwoMono_of_le_imp_le fun _ _ h ↦ h⟩
  have hz' : ∀ w : Z, SupCat.hom f (SupCat.hom z w) = ⊥ := (SupCat.isEssNull_iff (z ≫ f)).1 hz
  exact ⟨{ toFun := fun w ↦ ⟨SupCat.hom z w, le_sSup (hz' w)⟩
           map_sSup' := fun S ↦ Subtype.ext <| by
             change SupCat.hom z (sSup S) = sSup (Subtype.val '' _)
             rw [map_sSup, ← Set.image_comp]; rfl }, ⟨Iso.refl z⟩⟩

/-- Largest value `s = f ⊤` of `f : L ⟶ M` (`\label{P:SupKernels}`). -/
def supCatCokerElem {L M : SupCat.{u}} (f : L ⟶ M) : M :=
  SupCat.hom f ⊤

/-- Explicit 2-cokernel object `Set.Ici (supCatCokerElem f)` in `SupCat.{u}`
(`\label{P:SupKernels}`). -/
abbrev supCatCokerObj {L M : SupCat.{u}} (f : L ⟶ M) : SupCat.{u} :=
  SupCat.of (Set.Ici (supCatCokerElem f))

/-- Explicit 2-cokernel projection `M ⟶ supCatCokerObj f` sending `y ↦ y ⊔ f ⊤`
(`\label{P:SupKernels}`). -/
abbrev supCatCoker {L M : SupCat.{u}} (f : L ⟶ M) : M ⟶ supCatCokerObj f :=
  SupCat.iciProj M (supCatCokerElem f)

/-- `supCatCoker f` is a 2-cokernel of `f` in `SupCat.{u}` (`\label{P:SupKernels}`). -/
theorem isTwoCokernel_supCatCoker {L M : SupCat.{u}} (f : L ⟶ M) :
    IsTwoCokernel f (supCatCoker f) := by
  refine (isTwoCokernel_iff _ _).2 ⟨(SupCat.isEssNull_iff _).2 fun x ↦ Subtype.ext <|
      sup_eq_right.mpr (OrderHomClass.mono (SupCat.hom f) le_top),
    fun Z z hz ↦ ?_,
    SupCat.isTwoEpi_of_surjective fun y ↦ ⟨y.1, Subtype.ext (sup_eq_left.mpr y.2)⟩⟩
  have hzs : SupCat.hom z (supCatCokerElem f) = ⊥ := (SupCat.isEssNull_iff (f ≫ z)).1 hz ⊤
  refine ⟨{ toFun := fun y ↦ SupCat.hom z y.1
            map_sSup' := fun S ↦ by
              change SupCat.hom z (supCatCokerElem f ⊔ sSup (Subtype.val '' S)) = _
              rw [map_sup, hzs, bot_sup_eq, map_sSup, ← Set.image_comp]; rfl },
    ⟨eqToIso (sSupHom.ext fun y ↦ by
      change SupCat.hom z y = SupCat.hom z (y ⊔ supCatCokerElem f)
      rw [map_sup, hzs, sup_bot_eq])⟩⟩

/-- **Proposition (`\label{P:SupKernels}`)**: `SupCat.{u}` is 2-z-exact. -/
instance instIsTwoZExactSupCat : IsTwoZExact SupCat.{u} where
  exists_twoKernel _ _ f := ⟨supCatKerObj f, supCatKer f, isTwoKernel_supCatKer f⟩
  exists_twoCokernel _ _ f := ⟨supCatCokerObj f, supCatCoker f, isTwoCokernel_supCatCoker f⟩

/-- **Corollary (`\label{C:SupNormal}`)**: for every element `a` of a complete lattice `L`, the
down-segment inclusion `iicIncl a` and up-segment projection `iciProj a` form a short 2-exact
sequence in `SupCat.{u}`. -/
theorem isShortTwoExact_iicIncl_iciProj {L : Type u} [CompleteLattice L] (a : L) :
    IsShortTwoExact (SupCat.ofHom (sSupHom.iicIncl a)) (SupCat.ofHom (sSupHom.iciProj a)) := by
  refine ⟨(isTwoKernel_iff _ _).2 ⟨(SupCat.isEssNull_iff _).2 fun x ↦ Subtype.ext <|
      sup_eq_right.mpr x.2, fun Z z hz ↦ ?_, SupCat.isTwoMono_of_le_imp_le fun _ _ h ↦ h⟩,
    isTwoCokernel_supCatCoker (SupCat.ofHom (sSupHom.iicIncl a))⟩
  have hza : ∀ w : Z, SupCat.hom z w ≤ a := fun w ↦
    le_sup_left.trans (le_of_eq (congrArg Subtype.val ((SupCat.isEssNull_iff _).1 hz w)))
  exact ⟨{ toFun := fun w ↦ ⟨SupCat.hom z w, hza w⟩
           map_sSup' := fun S ↦ Subtype.ext <| by
             change SupCat.hom z (sSup S) = sSup (Subtype.val '' _)
             rw [map_sSup, ← Set.image_comp]; rfl }, ⟨Iso.refl z⟩⟩

/-- Every down-segment inclusion `SupCat.iicIncl L a` is a normal 2-monomorphism in `SupCat.{u}`. -/
theorem isNormalTwoMono_iicIncl {L : SupCat.{u}} (a : L) : IsNormalTwoMono (SupCat.iicIncl L a) :=
  ⟨SupCat.of (Set.Ici a), SupCat.iciProj L a, (isShortTwoExact_iicIncl_iciProj (L := L) a).1⟩

/-- Every up-segment projection `SupCat.iciProj L s` is a normal 2-epimorphism in `SupCat.{u}`. -/
theorem isNormalTwoEpi_iciProj {L : SupCat.{u}} (s : L) : IsNormalTwoEpi (SupCat.iciProj L s) :=
  ⟨SupCat.of (Set.Iic s), SupCat.iicIncl L s, (isShortTwoExact_iicIncl_iciProj (L := L) s).2⟩

/-- **Corollary (`\label{C:SupNormal}`)**: in `SupCat.{u}`, a 1-cell `m : K ⟶ L` is a normal
2-monomorphism iff it is a down-segment inclusion `iicIncl` precomposed with an internal
equivalence. -/
theorem SupCat.isNormalTwoMono_iff {K L : SupCat.{u}} (m : K ⟶ L) :
    IsNormalTwoMono m ↔
      ∃ (a : L) (u : K ⟶ SupCat.of (Set.Iic a)), IsEquivalence u ∧ m = u ≫ SupCat.iicIncl L a := by
  refine ⟨fun ⟨M, f, hf⟩ ↦ ?_, fun ⟨a, u, hu, hm⟩ ↦ ?_⟩
  · obtain ⟨u, hu, ⟨α⟩⟩ := hf.exists_equivalence (isTwoKernel_supCatKer f)
    exact ⟨supCatKerElem f, u, hu, Bicategory.eq_of_iso α⟩
  · have _ : IsEquivalence u := hu
    exact hm ▸ (isNormalTwoMono_iicIncl a).comp_equiv_left u

/-- Order-isomorphism form of `SupCat.isNormalTwoMono_iff` (`\label{C:SupNormal}`). -/
theorem SupCat.isNormalTwoMono_iff_orderIso {K L : SupCat.{u}} (m : K ⟶ L) :
    IsNormalTwoMono m ↔
      ∃ (a : L) (e : K ≃o Set.Iic a), ∀ x : K, SupCat.hom m x = (e x).1 := by
  rw [SupCat.isNormalTwoMono_iff]
  exact ⟨fun ⟨a, u, hu, hm⟩ ↦ ⟨a, SupCat.orderIsoOfIsEquivalence hu, fun x ↦ by rw [hm]; rfl⟩,
    fun ⟨a, e, hm⟩ ↦ ⟨a, (SupCat.equivOfOrderIso e).hom,
      (SupCat.equivOfOrderIso e).isEquivalence_hom, sSupHom.ext hm⟩⟩

/-- **Corollary (`\label{C:SupNormal}`)**: in `SupCat.{u}`, a 1-cell `e : L ⟶ Q` is a normal
2-epimorphism iff it is an up-segment projection `iciProj` postcomposed with an internal
equivalence. -/
theorem SupCat.isNormalTwoEpi_iff {L Q : SupCat.{u}} (e : L ⟶ Q) :
    IsNormalTwoEpi e ↔
      ∃ (s : L) (v : SupCat.of (Set.Ici s) ⟶ Q), IsEquivalence v ∧ e = SupCat.iciProj L s ≫ v := by
  refine ⟨fun ⟨A, f, hf⟩ ↦ ?_, fun ⟨s, v, hv, he⟩ ↦ ?_⟩
  · obtain ⟨v, hv, ⟨α⟩⟩ := (isTwoCokernel_supCatCoker f).exists_equivalence hf
    exact ⟨supCatCokerElem f, v, hv, Bicategory.eq_of_iso α⟩
  · have _ : IsEquivalence v := hv
    exact he ▸ (isNormalTwoEpi_iciProj s).comp_equiv_right v

/-- Order-isomorphism form of `SupCat.isNormalTwoEpi_iff` (`\label{C:SupNormal}`). -/
theorem SupCat.isNormalTwoEpi_iff_orderIso {L Q : SupCat.{u}} (e : L ⟶ Q) :
    IsNormalTwoEpi e ↔
      ∃ (s : L) (φ : Set.Ici s ≃o Q), ∀ x : L, SupCat.hom e x = φ ⟨x ⊔ s, le_sup_right⟩ := by
  rw [SupCat.isNormalTwoEpi_iff]
  exact ⟨fun ⟨s, v, hv, he⟩ ↦ ⟨s, SupCat.orderIsoOfIsEquivalence hv, fun x ↦ by rw [he]; rfl⟩,
    fun ⟨s, φ, he⟩ ↦ ⟨s, (SupCat.equivOfOrderIso φ).hom,
      (SupCat.equivOfOrderIso φ).isEquivalence_hom, sSupHom.ext he⟩⟩

/-- **Corollary (`\label{C:SupNormal}`, `\label{Rem Lattice Grandis}`)**: a 1-cell `f : L ⟶ M` in
`SupCat.{u}` is normal iff it projects `L` onto an up-segment `Set.Ici s` and embeds it
isomorphically onto a down-segment `Set.Iic a` of `M`. -/
theorem SupCat.isNormal1Cell_iff_orderIso {L M : SupCat.{u}} (f : L ⟶ M) :
    IsNormal1Cell f ↔
      ∃ (s : L) (a : M) (φ : Set.Ici s ≃o Set.Iic a),
        ∀ x : L, SupCat.hom f x = (φ ⟨x ⊔ s, le_sup_right⟩).1 := by
  refine ⟨fun ⟨I, e, m, he, hm, ⟨α⟩⟩ ↦ ?_, fun ⟨s, a, φ, hf⟩ ↦ ?_⟩
  · have hfeq : f = e ≫ m := Bicategory.eq_of_iso α
    obtain ⟨s, v, hv, he_eq⟩ := (SupCat.isNormalTwoEpi_iff e).1 he
    obtain ⟨a, u, hu, hm_eq⟩ := (SupCat.isNormalTwoMono_iff m).1 hm
    have hvu : IsEquivalence (v ≫ u) := @isEquivalence_comp SupCat.{u} _ _ _ _ v u hv hu
    exact ⟨s, a, SupCat.orderIsoOfIsEquivalence hvu, fun x ↦ by rw [hfeq, he_eq, hm_eq]; rfl⟩
  · let eφ := SupCat.equivOfOrderIso φ
    have _ : IsEquivalence eφ.hom := eφ.isEquivalence_hom
    exact ⟨SupCat.of (Set.Iic a), SupCat.iciProj L s ≫ eφ.hom, SupCat.iicIncl M a,
      (isNormalTwoEpi_iciProj s).comp_equiv_right eφ.hom, isNormalTwoMono_iicIncl a,
      ⟨eqToIso (sSupHom.ext hf)⟩⟩

/-- **Corollary (`\label{C:SupNormal}`)**: normal 2-monomorphisms in `SupCat.{u}` are closed under
composition. -/
instance instIsNormalTwoMonoClosedSupCat : IsNormalTwoMonoClosed SupCat.{u} where
  comp _ _ _ m₁ m₂ hm₁ hm₂ := by
    obtain ⟨c, u₂, hu₂, rfl⟩ := (SupCat.isNormalTwoMono_iff m₂).1 hm₂
    have _ : IsEquivalence u₂ := hu₂
    obtain ⟨b, e₁, he₁⟩ := (SupCat.isNormalTwoMono_iff_orderIso (m₁ ≫ u₂)).1
      (hm₁.comp_equiv_right u₂)
    let nestedIso : Set.Iic b ≃o Set.Iic b.1 :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.trans b.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact (SupCat.isNormalTwoMono_iff_orderIso _).2
      ⟨b.1, e₁.trans nestedIso, fun x ↦ congrArg Subtype.val (he₁ x)⟩

/-- **Corollary (`\label{C:SupNormal}`)**: normal 2-epimorphisms in `SupCat.{u}` are closed under
composition. -/
instance instIsNormalTwoEpiClosedSupCat : IsNormalTwoEpiClosed SupCat.{u} where
  comp _ _ _ e₁ e₂ he₁ he₂ := by
    obtain ⟨a, v₁, hv₁, rfl⟩ := (SupCat.isNormalTwoEpi_iff e₁).1 he₁
    have _ : IsEquivalence v₁ := hv₁
    obtain ⟨b, φ₂, hφ₂⟩ := (SupCat.isNormalTwoEpi_iff_orderIso (v₁ ≫ e₂)).1
      (he₂.comp_equiv_left v₁)
    let nestedIso : Set.Ici b.1 ≃o Set.Ici b :=
      { toFun := fun x ↦ ⟨⟨x.1, b.2.trans x.2⟩, x.2⟩, invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    refine (SupCat.isNormalTwoEpi_iff_orderIso _).2 ⟨b.1, nestedIso.trans φ₂, fun x ↦ ?_⟩
    have hve := hφ₂ ⟨x ⊔ a, le_sup_right⟩
    have hsup : (⟨⟨x ⊔ a, le_sup_right⟩ ⊔ b, le_sup_right⟩ : Set.Ici b) =
        nestedIso ⟨x ⊔ b.1, le_sup_right⟩ :=
      Subtype.ext <| Subtype.ext <| by
        change (x ⊔ a) ⊔ b.1 = x ⊔ b.1; rw [sup_assoc, sup_eq_right.mpr b.2]
    exact hve.trans (congrArg φ₂ hsup)

end SupCatZExact

/-! ### 3. Antinormal 1-Cells, Transposition Maps, and Modularity (§8.6) -/

section SupCatAntinormalAndModularity

/-- Every segment composite `antinormalSupMap a b : Set.Iic a → Set.Ici b` is an antinormal 1-cell
in `SupCat.{u}`. -/
theorem isAntinormal1Cell_antinormalSupMap {L : Type u} [CompleteLattice L] (a b : L) :
    IsAntinormal1Cell (SupCat.ofHom (sSupHom.antinormalSupMap a b)) :=
  ⟨SupCat.of L, SupCat.ofHom (sSupHom.iicIncl a), SupCat.ofHom (sSupHom.iciProj b),
    isNormalTwoMono_iicIncl (L := SupCat.of L) a,
    isNormalTwoEpi_iciProj (L := SupCat.of L) b, ⟨Iso.refl _⟩⟩

/-- **Proposition (`\label{P:SupAntinormal}`, first part)**: a 1-cell in `SupCat.{u}` is antinormal
iff it is `antinormalSupMap a b` up to internal equivalences on either side. -/
theorem SupCat.isAntinormal1Cell_iff {A C : SupCat.{u}} (f : A ⟶ C) :
    IsAntinormal1Cell f ↔
      ∃ (L : SupCat.{u}) (a b : L) (u : A ⟶ SupCat.of (Set.Iic a))
        (v : SupCat.of (Set.Ici b) ⟶ C),
        IsEquivalence u ∧ IsEquivalence v ∧
          f = u ≫ SupCat.ofHom (sSupHom.antinormalSupMap a b) ≫ v := by
  refine ⟨fun ⟨I, m, e, hm, he, ⟨α⟩⟩ ↦ ?_, fun ⟨L, a, b, u, v, hu, hv, hf⟩ ↦ ?_⟩
  · obtain ⟨a, u, hu, rfl⟩ := (SupCat.isNormalTwoMono_iff m).1 hm
    obtain ⟨b, v, hv, rfl⟩ := (SupCat.isNormalTwoEpi_iff e).1 he
    exact ⟨I, a, b, u, v, hu, hv, Bicategory.eq_of_iso α⟩
  · have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
    exact (isAntinormal1Cell_iff_comp_equiv u v (eqToIso hf)).2
      (isAntinormal1Cell_antinormalSupMap a b)

/-- **Proposition (`\label{P:SupAntinormal}`, second part)**: for elements `a, b` of a complete
lattice `L`, `antinormalSupMap a b` is normal in `SupCat.{u}` if and only if
`transpositionMap a b : [a ⊓ b, a] → [b, a ⊔ b]` is bijective. -/
theorem isNormal1Cell_antinormalSupMap_iff {L : Type u} [CompleteLattice L] (a b : L) :
    IsNormal1Cell (SupCat.ofHom (sSupHom.antinormalSupMap a b)) ↔
      Function.Bijective (sSupHom.transpositionMap a b) := by
  let c := SupCat.ofHom (sSupHom.antinormalSupMap a b)
  let p : Set.Iic a := ⟨a ⊓ b, inf_le_left⟩
  let r : Set.Ici b := ⟨a ⊔ b, le_sup_right⟩
  let eq₁ := SupCat.equivOfOrderIso (L := Set.Ici p) (M := Set.Icc (a ⊓ b) a)
    { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let eq₂ := SupCat.equivOfOrderIso (L := Set.Icc b (a ⊔ b)) (M := Set.Iic r)
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have _ : IsEquivalence eq₁.hom := eq₁.isEquivalence_hom
  have _ : IsEquivalence eq₂.hom := eq₂.isEquivalence_hom
  let q : SupCat.of (Set.Iic a) ⟶ SupCat.of (Set.Icc (a ⊓ b) a) :=
    SupCat.ofHom (sSupHom.iciProj p) ≫ eq₁.hom
  let n : SupCat.of (Set.Icc b (a ⊔ b)) ⟶ SupCat.of (Set.Ici b) :=
    eq₂.hom ≫ SupCat.ofHom (sSupHom.iicIncl r)
  let τ := SupCat.ofHom (sSupHom.transpositionMap a b)
  have hq_epi : IsNormalTwoEpi q :=
    (isNormalTwoEpi_iciProj (L := SupCat.of (Set.Iic a)) p).comp_equiv_right eq₁.hom
  have hn_mono : IsNormalTwoMono n :=
    (isNormalTwoMono_iicIncl (L := SupCat.of (Set.Ici b)) r).comp_equiv_left eq₂.hom
  have hfac : c = q ≫ τ ≫ n := sSupHom.ext fun x ↦ Subtype.ext <| by
    change x.1 ⊔ b = (x.1 ⊔ (a ⊓ b)) ⊔ b
    rw [sup_assoc, sup_eq_right.mpr (inf_le_right : a ⊓ b ≤ b)]
  rw [← SupCat.isEquivalence_iff_bijective τ]
  refine ⟨fun ⟨I, e, m, he, hm, ⟨α⟩⟩ ↦ ?_, fun hτ ↦ ?_⟩
  · have hce : c = e ≫ m := Bicategory.eq_of_iso α
    have hkc : IsTwoKernel (SupCat.ofHom (sSupHom.iicIncl p)) c := by
      refine (isTwoKernel_iff _ _).2 ⟨(SupCat.isEssNull_iff _).2 fun x ↦ Subtype.ext <|
          sup_eq_right.mpr (x.2.trans inf_le_right), fun Z z hz ↦ ?_,
        SupCat.isTwoMono_of_le_imp_le fun _ _ h ↦ h⟩
      have hzp : ∀ w : Z, SupCat.hom z w ≤ p := fun w ↦
        le_inf (SupCat.hom z w).2
          (le_sup_left.trans (le_of_eq (congrArg Subtype.val ((SupCat.isEssNull_iff _).1 hz w))))
      exact ⟨{ toFun := fun w ↦ ⟨SupCat.hom z w, hzp w⟩
               map_sSup' := fun S ↦ Subtype.ext <| by
                 change (SupCat.hom z).toFun (sSup S) = sSup (Subtype.val '' _)
                 rw [← Set.image_comp]; exact (SupCat.hom z).map_sSup' S },
        ⟨Iso.refl z⟩⟩
    have hke : IsTwoKernel (SupCat.ofHom (sSupHom.iicIncl p)) e :=
      (isTwoKernel_iff_of_comp_isTwoMono _ (eqToIso hce) hm.isTwoMono).1 hkc
    have hq_cok : IsTwoCokernel (SupCat.ofHom (sSupHom.iicIncl p)) q :=
      (isShortTwoExact_iicIncl_iciProj p).2.of_equiv_right eq₁.hom (Iso.refl _)
    obtain ⟨u, hu, ⟨αu⟩⟩ := hq_cok.exists_equivalence (he.isTwoCokernel_of_isTwoKernel hke)
    have hmcok : IsTwoCokernel m (SupCat.ofHom (sSupHom.iciProj r)) :=
      (isTwoCokernel_iff_of_comp_isTwoEpi _ (eqToIso hce) he.isTwoEpi).1
        (isTwoCokernel_supCatCoker c)
    have hn_ker : IsTwoKernel n (SupCat.ofHom (sSupHom.iciProj r)) :=
      (isShortTwoExact_iicIncl_iciProj r).1.of_equiv_left eq₂.hom (Iso.refl _)
    obtain ⟨v, hv, ⟨αv⟩⟩ := (hm.isTwoKernel_of_isTwoCokernel hmcok).exists_equivalence hn_ker
    have hqn_eq : q ≫ τ ≫ n = q ≫ (u ≫ v) ≫ n := by
      rw [← hfac, hce, Bicategory.eq_of_iso αu, Bicategory.eq_of_iso αv]; rfl
    rw [Bicategory.eq_of_iso (isoOfEpiMono hq_epi.isTwoEpi hn_mono.isTwoMono (eqToIso hqn_eq))]
    exact @isEquivalence_comp SupCat.{u} _ _ _ _ u v hu hv
  · have _ : IsEquivalence τ := hτ
    exact ⟨SupCat.of (Set.Icc b (a ⊔ b)), q ≫ τ, n, hq_epi.comp_equiv_right τ, hn_mono,
      ⟨eqToIso hfac⟩⟩

/-- **Proposition (`\label{P:SupModular}`, segment form)**: a complete lattice `L` is modular if
and only if every antinormal segment map `antinormalSupMap a b` on `L` is normal in `SupCat.{u}`. -/
theorem isModularLattice_iff_forall_isNormal1Cell_antinormalSupMap {L : Type u}
    [CompleteLattice L] :
    IsModularLattice L ↔
      ∀ a b : L, IsNormal1Cell (SupCat.ofHom (sSupHom.antinormalSupMap a b)) := by
  simp_rw [isNormal1Cell_antinormalSupMap_iff,
    isModularLattice_iff_forall_bijective_transpositionMap]

/-- **Proposition (`\label{P:SupModular}`, pointwise `(DI2)` form)**: at an object `L : SupCat.{u}`,
every antinormal composite `m ≫ e` through `L` is normal if and only if `L` is modular. -/
theorem SupCat.isModularLattice_iff_pointwise_di2 (L : SupCat.{u}) :
    IsModularLattice L ↔
      ∀ ⦃K R : SupCat.{u}⦄ {m : K ⟶ L} {e : L ⟶ R},
        IsNormalTwoMono m → IsNormalTwoEpi e → IsNormal1Cell (m ≫ e) := by
  rw [isModularLattice_iff_forall_isNormal1Cell_antinormalSupMap]
  refine ⟨fun h K R m e hm he ↦ ?_, fun h a b ↦ h (isNormalTwoMono_iicIncl a)
      (isNormalTwoEpi_iciProj b)⟩
  obtain ⟨a, u, hu, rfl⟩ := (SupCat.isNormalTwoMono_iff m).1 hm
  obtain ⟨b, v, hv, rfl⟩ := (SupCat.isNormalTwoEpi_iff e).1 he
  have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
  exact (isNormal1Cell_iff_comp_equiv u v (Iso.refl _)).2 (h a b)

/-- **Proposition (`\label{P:SupModular}`)**: the 2-category `SupCat.{u}` is not 2-di-exact. -/
theorem not_isTwoDiExact_supCat : ¬ IsTwoDiExact SupCat.{u} := fun hdi ↦
  PentagonN5.not_isModularLattice_ulift.{u} <|
    isModularLattice_iff_forall_isNormal1Cell_antinormalSupMap.mpr fun a b ↦
      hdi.isNormal1Cell_of_isAntinormal1Cell (isAntinormal1Cell_antinormalSupMap a b)

end SupCatAntinormalAndModularity

/-! ### 4. Homological Self-Duality of `SupCat` vs. Failure of `(DPN)` (§9.7) -/

section SupCatHSDAndNotDPN

private theorem isNormal1Cell_dinversion_supCat_iff {L K R : SupCat.{u}} {m : K ⟶ L} {e : L ⟶ R}
    (a b : L) {u : K ⟶ SupCat.of (Set.Iic a)} {v : SupCat.of (Set.Ici b) ⟶ R}
    (hu : IsEquivalence u) (hv : IsEquivalence v)
    (hm : m = u ≫ SupCat.iicIncl L a) (he : e = SupCat.iciProj L b ≫ v) :
    IsNormal1Cell (dinversion m e) ↔ Function.Bijective (sSupHom.transpositionMap b a) := by
  have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
  have hker_e : IsTwoKernel (SupCat.iicIncl L b) e :=
    (isTwoKernel_iff_of_comp_isTwoMono _ (eqToIso he) (IsEquivalence.isTwoMono v)).2
      (isShortTwoExact_iicIncl_iciProj (L := L) b).1
  have hcok_m : IsTwoCokernel m (SupCat.iciProj L a) :=
    (isTwoCokernel_iff_of_comp_isTwoEpi _ (eqToIso hm) (IsEquivalence.isTwoEpi u)).2
      (isShortTwoExact_iicIncl_iciProj (L := L) a).2
  obtain ⟨u', hu', ⟨αu'⟩⟩ := (twoKer_isTwoKernel e).exists_equivalence hker_e
  obtain ⟨v', hv', ⟨αv'⟩⟩ := hcok_m.exists_equivalence (twoCoker_isTwoCokernel m)
  have _ : IsEquivalence u' := hu'; have _ : IsEquivalence v' := hv'
  have hdinv : dinversion m e = u' ≫ SupCat.ofHom (sSupHom.antinormalSupMap b a) ≫ v' := by
    change twoKer e ≫ twoCoker m = _
    rw [Bicategory.eq_of_iso αu', Bicategory.eq_of_iso αv']; rfl
  rw [isNormal1Cell_iff_comp_equiv u' v' (eqToIso hdinv), isNormal1Cell_antinormalSupMap_iff]

/-- **Proposition (`\label{P:SupNotDPN}`, first part)**: `SupCat.{u}` is homologically self-dual. -/
instance instIsHomologicallySelfDualSupCat : IsHomologicallySelfDual SupCat.{u} where
  isNormal1Cell_dinversion_of_isEssNull _ _ _ m e hm he hme := by
    obtain ⟨a, u, hu, hm_eq⟩ := (SupCat.isNormalTwoMono_iff m).1 hm
    obtain ⟨b, v, hv, he_eq⟩ := (SupCat.isNormalTwoEpi_iff e).1 he
    have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
    rw [isNormal1Cell_dinversion_supCat_iff a b hu hv hm_eq he_eq,
      bijective_transpositionMap_iff_isModularPair_and_isDualModularPair]
    have hcab_null : IsEssNull (SupCat.ofHom (sSupHom.antinormalSupMap a b)) :=
      (IsEquivalence.isTwoMono v).reflectsNull _ <|
        (IsEquivalence.isTwoEpi u).coreflectsNull _ <|
          hme.of_iso (eqToIso (by rw [hm_eq, he_eq]; rfl))
    have hab : a ≤ b := le_sup_left.trans
      (le_of_eq (congrArg Subtype.val ((SupCat.isEssNull_iff _).1 hcab_null ⟨a, le_rfl⟩)))
    exact ⟨fun c hcb ↦ by rw [inf_eq_left.mpr (sup_le hcb hab), inf_eq_left.mpr hab],
      fun c hac ↦ by rw [sup_eq_left.mpr (le_inf hac hab), sup_eq_left.mpr hab]⟩

/-- **Proposition (`\label{P:SupNotDPN}`)**: `SupCat.{u}` is 2-Grandis-homological. -/
instance instIsTwoGrandisHomologicalSupCat : IsTwoGrandisHomological SupCat.{u} :=
  (isTwoGrandisHomological_iff (B := SupCat.{u})).2
    ⟨instIsHomologicallySelfDualSupCat, instIsNormalTwoMonoClosedSupCat,
      instIsNormalTwoEpiClosedSupCat⟩

/-- **Proposition (`\label{P:SupNotDPN}`, second part)**: `SupCat.{u}` does not satisfy
`DinversionPreservesNormality`. -/
theorem not_dinversionPreservesNormality_supCat : ¬ DinversionPreservesNormality SupCat.{u} :=
  fun hdpn ↦ PentagonN5.not_isTranspositionSymmetric_ulift.{u} fun a b ↦ by
    let X : SupCat.{u} := SupCat.of (ULift.{u} PentagonN5)
    have hiff := hdpn.isNormal1Cell_comp_iff_dinversion
      (isNormalTwoMono_iicIncl (L := X) a) (isNormalTwoEpi_iciProj (L := X) b)
    have hdinv := isNormal1Cell_dinversion_supCat_iff (L := X) a b
      (isEquivalence_id (SupCat.of (Set.Iic a))) (isEquivalence_id (SupCat.of (Set.Ici b)))
      (Strict.id_comp _).symm (Strict.comp_id _).symm
    exact (isNormal1Cell_antinormalSupMap_iff a b).symm.trans (hiff.trans hdinv)

end SupCatHSDAndNotDPN

/-! ### 5. Closed Lattice Classes `SupClassCat` (`\label{P:SupClass}`) -/

/-- A predicate `P` on complete lattices in `Type u` forms a *closed lattice class*
(`\label{P:SupClass}`) when it is invariant under order isomorphism, contains `PUnit.{u + 1}`, and
is closed under closed intervals `Set.Icc a b` (`a ≤ b`). -/
class ClosedLatticeClass (P : ∀ (L : Type u) [CompleteLattice L], Prop) : Prop where
  /-- Closure under order isomorphisms `L ≃o L'`. -/
  of_orderIso : ∀ {L L' : Type u} [CompleteLattice L] [CompleteLattice L'],
    P L → (L ≃o L') → P L'
  /-- Membership of the one-element complete lattice `PUnit.{u + 1}`. -/
  punit : P PUnit.{u + 1}
  /-- Closure under closed intervals `Set.Icc a b` for `a ≤ b`. -/
  icc : ∀ {L : Type u} [CompleteLattice L], P L → ∀ (a b : L) [Fact (a ≤ b)], P (Set.Icc a b)

section ClosedLatticeClassClosure

variable {P : ∀ (L : Type u) [CompleteLattice L], Prop} [ClosedLatticeClass P]

/-- Every closed lattice class is closed under down-segments `Set.Iic a`. -/
theorem ClosedLatticeClass.iic {L : Type u} [CompleteLattice L] (hL : P L) (a : L) :
    P (Set.Iic a) :=
  let _ : Fact ((⊥ : L) ≤ a) := ⟨bot_le⟩
  ClosedLatticeClass.of_orderIso (ClosedLatticeClass.icc hL ⊥ a)
    { toFun := fun x ↦ ⟨x.1, x.2.2⟩, invFun := fun y ↦ ⟨y.1, bot_le, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- Every closed lattice class is closed under up-segments `Set.Ici s`. -/
theorem ClosedLatticeClass.ici {L : Type u} [CompleteLattice L] (hL : P L) (s : L) :
    P (Set.Ici s) :=
  let _ : Fact (s ≤ (⊤ : L)) := ⟨le_top⟩
  ClosedLatticeClass.of_orderIso (ClosedLatticeClass.icc hL s ⊤)
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩, invFun := fun y ↦ ⟨y.1, y.2, le_top⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

end ClosedLatticeClassClosure

/-- Bundled objects of the full sub-2-category `SupClassCat P` of `SupCat.{u}` on complete lattices
satisfying `P` (`\label{P:SupClass}`). -/
structure SupClassCat (P : ∀ (L : Type u) [CompleteLattice L], Prop) where
  /-- Construct an object of `SupClassCat P` from a complete lattice satisfying `P`. -/
  of ::
  /-- The underlying complete lattice carrier. -/
  carrier : Type u
  /-- The complete lattice structure on `carrier`. -/
  [str : CompleteLattice carrier]
  /-- Witness that `carrier` belongs to the lattice class `P`. -/
  prop : P carrier

attribute [scoped instance] SupClassCat.str

namespace SupClassCat

section BasicStructure

variable {P : ∀ (L : Type u) [CompleteLattice L], Prop}

/-- Coercion from `SupClassCat P` to its underlying carrier type. -/
instance instCoeSort : CoeSort (SupClassCat P) (Type u) := ⟨SupClassCat.carrier⟩

/-- Underlying object of `SupCat.{u}` associated to `X : SupClassCat P`. -/
abbrev toSupCat (X : SupClassCat P) : SupCat.{u} := SupCat.of X.carrier

/-- 1-cells in `SupClassCat P` are `sSupHom` maps, inherited full and faithfully from
`SupCat.{u}`. -/
instance instCategoryStruct : CategoryStruct.{u} (SupClassCat P) where
  Hom X Y := X.toSupCat ⟶ Y.toSupCat
  id X := 𝟙 X.toSupCat
  comp f g := @CategoryStruct.comp SupCat.{u} _ _ _ _ f g

/-- Bundle a `sSupHom` between carriers of `X, Y : SupClassCat P` as a 1-morphism `X ⟶ Y`. -/
abbrev ofHom {X Y : SupClassCat P} (f : sSupHom X Y) : X ⟶ Y := f

/-- Underlying `sSupHom` of a 1-cell in `SupClassCat P`. -/
abbrev hom {X Y : SupClassCat P} (f : X ⟶ Y) : sSupHom X Y := f

/-- Hom-poset category on `X ⟶ Y` in `SupClassCat P`, inherited from `SupCat.{u}`. -/
instance instHomCategory (X Y : SupClassCat P) : Category.{0} (X ⟶ Y) :=
  inferInstanceAs (Category.{0} (X.toSupCat ⟶ Y.toSupCat))

/-- Full sub-bicategory structure on `SupClassCat P` inherited from `SupCat.{u}`. -/
instance instBicategory : Bicategory.{0, u} (SupClassCat P) where
  homCategory := instHomCategory
  whiskerLeft f _ _ α := @Bicategory.whiskerLeft SupCat.{u} _ _ _ _ f _ _ α
  whiskerRight α h := @Bicategory.whiskerRight SupCat.{u} _ _ _ _ _ _ α h
  associator f g h := @Bicategory.associator SupCat.{u} _ _ _ _ _ f g h
  leftUnitor f := @Bicategory.leftUnitor SupCat.{u} _ _ _ f
  rightUnitor f := @Bicategory.rightUnitor SupCat.{u} _ _ _ f
  whiskerLeft_id := (by intros; rfl); whiskerLeft_comp := (by intros; rfl)
  id_whiskerLeft := (by intros; rfl); comp_whiskerLeft := (by intros; rfl)
  id_whiskerRight := (by intros; rfl); comp_whiskerRight := (by intros; rfl)
  whiskerRight_id := (by intros; rfl); whiskerRight_comp := (by intros; rfl)
  whisker_assoc := (by intros; rfl); whisker_exchange := (by intros; rfl)
  pentagon := (by intros; rfl); triangle := (by intros; rfl)

/-- `SupClassCat P` is a strict 2-category. -/
instance instStrict : Bicategory.Strict (SupClassCat P) where
  id_comp _ := _root_.sSupHom.ext fun _ ↦ rfl; comp_id _ := _root_.sSupHom.ext fun _ ↦ rfl
  assoc _ _ _ := _root_.sSupHom.ext fun _ ↦ rfl
  leftUnitor_eqToIso _ := (by ext; rfl); rightUnitor_eqToIso _ := (by ext; rfl)
  associator_eqToIso _ _ _ := (by ext; rfl)

/-- `SupClassCat P` is locally ordered. -/
instance instIsLocallyOrdered : Bicategory.IsLocallyOrdered (SupClassCat P) where
  thin X Y := SupCat.instIsLocallyOrdered.thin X.toSupCat Y.toSupCat
  antisymm hfg hgf := SupCat.instIsLocallyOrdered.antisymm hfg hgf

/-- Promote an order isomorphism between objects of `SupClassCat P` to an internal equivalence. -/
def equivOfOrderIso {X Y : SupClassCat P} (e : X ≃o Y) : Bicategory.Equivalence X Y where
  hom := ofHom (sSupHom.ofOrderIso e)
  inv := ofHom (sSupHom.ofOrderIso e.symm)
  unit := eqToIso (_root_.sSupHom.ext fun x ↦ (e.symm_apply_apply x).symm)
  counit := eqToIso (_root_.sSupHom.ext fun y ↦ e.apply_symm_apply y)
  left_triangle := Iso.ext (Subsingleton.elim _ _)

/-- Internal equivalences in `SupClassCat P` coincide with those in `SupCat.{u}`. -/
theorem isEquivalence_iff_toSupCat {X Y : SupClassCat P} (f : X ⟶ Y) :
    IsEquivalence f ↔ @IsEquivalence SupCat.{u} _ X.toSupCat Y.toSupCat f := by
  rw [isEquivalence_iff_isBiInvertible, isEquivalence_iff_isBiInvertible,
    isBiInvertible_iff, isBiInvertible_iff, hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff,
    hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff]
  rfl

/-- Internal equivalences in `SupClassCat P` are precisely the bijective `sSupHom` maps. -/
theorem isEquivalence_iff_bijective {X Y : SupClassCat P} (f : X ⟶ Y) :
    IsEquivalence f ↔ Function.Bijective (hom f) :=
  (isEquivalence_iff_toSupCat f).trans
    (SupCat.isEquivalence_iff_bijective (L := X.toSupCat) (M := Y.toSupCat) f)

private theorem isTwoMono_of_toSupCat {X Y : SupClassCat P} {m : X ⟶ Y}
    (hm : @IsTwoMono SupCat.{u} _ X.toSupCat Y.toSupCat m) : IsTwoMono m :=
  fun Z _ _ lam ↦ hm (Z := Z.toSupCat) lam

private theorem isTwoEpi_of_toSupCat {X Y : SupClassCat P} {e : X ⟶ Y}
    (he : @IsTwoEpi SupCat.{u} _ X.toSupCat Y.toSupCat e) : IsTwoEpi e :=
  fun Z _ _ lam ↦ he (Z := Z.toSupCat) lam

end BasicStructure

section ClosedClassProperties

variable {P : ∀ (L : Type u) [CompleteLattice L], Prop} [ClosedLatticeClass P]

/-- The one-element lattice `PUnit.{u + 1}` as an object of `SupClassCat P`
(`\label{P:SupClass}`). -/
abbrev bizero : SupClassCat P := ⟨PUnit.{u + 1}, ClosedLatticeClass.punit⟩

/-- `SupClassCat.bizero` is a strong bizero object of `SupClassCat P` (`\label{P:SupClass}`). -/
theorem isStrongBizero_bizero : IsStrongBizero (bizero (P := P)) := by
  refine ⟨(isBizero_iff_unique _).2 fun A ↦ ?_, fun A C f g hf hg ↦ ?_⟩
  · exact (isBizero_iff_unique supCatBizero.{u}).1 isStrongBizero_supCatBizero.1 A.toSupCat
  · obtain ⟨t₁, i₁, rfl⟩ := hf; obtain ⟨t₂, i₂, rfl⟩ := hg
    exact isStrongBizero_supCatBizero.2
      (A := A.toSupCat) (C := C.toSupCat) ⟨t₁, i₁, rfl⟩ ⟨t₂, i₂, rfl⟩

/-- `SupClassCat P` has a strong bizero object (`\label{P:SupClass}`). -/
instance instHasStrongBizero : HasStrongBizero (SupClassCat P) :=
  ⟨⟨bizero (P := P), isStrongBizero_bizero⟩⟩

/-- Essential nullity in `SupClassCat P` agrees with essential nullity in `SupCat.{u}`. -/
theorem isEssNull_iff_toSupCat {X Y : SupClassCat P} (f : X ⟶ Y) :
    IsEssNull f ↔ @IsEssNull SupCat.{u} _ _ X.toSupCat Y.toSupCat f := by
  rw [isEssNull_iff_exists_iso_factorsThrough isStrongBizero_bizero.1,
    isEssNull_iff_exists_iso_factorsThrough isStrongBizero_supCatBizero.1]
  rfl

/-- Down-segment object `Set.Iic a` in `SupClassCat P` for `X : SupClassCat P` and `a : X`. -/
abbrev iicObj (X : SupClassCat P) (a : X) : SupClassCat P :=
  ⟨Set.Iic a, ClosedLatticeClass.iic X.prop a⟩

/-- Down-segment inclusion `iicObj X a ⟶ X` in `SupClassCat P`. -/
abbrev iicIncl (X : SupClassCat P) (a : X) : iicObj X a ⟶ X := sSupHom.iicIncl a

/-- Up-segment object `Set.Ici s` in `SupClassCat P` for `X : SupClassCat P` and `s : X`. -/
abbrev iciObj (X : SupClassCat P) (s : X) : SupClassCat P :=
  ⟨Set.Ici s, ClosedLatticeClass.ici X.prop s⟩

/-- Up-segment projection `X ⟶ iciObj X s` in `SupClassCat P`. -/
abbrev iciProj (X : SupClassCat P) (s : X) : X ⟶ iciObj X s := sSupHom.iciProj s

/-- Antinormal segment map `iicObj X a ⟶ iciObj X b` in `SupClassCat P`. -/
abbrev antinormalSupMap (X : SupClassCat P) (a b : X) : iicObj X a ⟶ iciObj X b :=
  sSupHom.antinormalSupMap a b

/-- Explicit 2-kernel `iicIncl X (supCatKerElem f)` of `f : X ⟶ Y` in `SupClassCat P`
(`\label{P:SupClass}`). -/
theorem isTwoKernel_iicIncl_kerElem {X Y : SupClassCat P} (f : X ⟶ Y) :
    IsTwoKernel (iicIncl X (supCatKerElem (L := X.toSupCat) (M := Y.toSupCat) f)) f := by
  have hk := isTwoKernel_supCatKer (L := X.toSupCat) (M := Y.toSupCat) f
  exact (isTwoKernel_iff _ _).2 ⟨(isEssNull_iff_toSupCat _).2 hk.1,
    fun Z z hz ↦ hk.2.1 (Z := Z.toSupCat) z ((isEssNull_iff_toSupCat _).1 hz),
    isTwoMono_of_toSupCat hk.2.2⟩

/-- Explicit 2-cokernel `iciProj Y (supCatCokerElem f)` of `f : X ⟶ Y` in `SupClassCat P`
(`\label{P:SupClass}`). -/
theorem isTwoCokernel_iciProj_cokerElem {X Y : SupClassCat P} (f : X ⟶ Y) :
    IsTwoCokernel f (iciProj Y (supCatCokerElem (L := X.toSupCat) (M := Y.toSupCat) f)) := by
  have hq := isTwoCokernel_supCatCoker (L := X.toSupCat) (M := Y.toSupCat) f
  exact (isTwoCokernel_iff _ _).2 ⟨(isEssNull_iff_toSupCat _).2 hq.1,
    fun Z z hz ↦ hq.2.1 (Z := Z.toSupCat) z ((isEssNull_iff_toSupCat _).1 hz),
    isTwoEpi_of_toSupCat hq.2.2⟩

/-- **Proposition (`\label{P:SupClass}`)**: `SupClassCat P` is 2-z-exact for every
`ClosedLatticeClass P`. -/
instance instIsTwoZExact : IsTwoZExact (SupClassCat P) where
  exists_twoKernel _ _ f := ⟨_, _, isTwoKernel_iicIncl_kerElem f⟩
  exists_twoCokernel _ _ f := ⟨_, _, isTwoCokernel_iciProj_cokerElem f⟩

/-- For every `X : SupClassCat P` and `a : X`, `(iicIncl X a, iciProj X a)` is short 2-exact in
`SupClassCat P`. -/
theorem isShortTwoExact_iicIncl_iciProj (X : SupClassCat P) (a : X) :
    IsShortTwoExact (iicIncl X a) (iciProj X a) := by
  have hse := _root_.Papers.arxiv_2609_06428.isShortTwoExact_iicIncl_iciProj (L := X.carrier) a
  exact ⟨(isTwoKernel_iff _ _).2 ⟨(isEssNull_iff_toSupCat _).2 hse.1.1,
      fun Z z hz ↦ hse.1.2.1 (Z := Z.toSupCat) z ((isEssNull_iff_toSupCat _).1 hz),
      isTwoMono_of_toSupCat hse.1.2.2⟩,
    (isTwoCokernel_iff _ _).2 ⟨(isEssNull_iff_toSupCat _).2 hse.2.1,
      fun Z z hz ↦ hse.2.2.1 (Z := Z.toSupCat) z ((isEssNull_iff_toSupCat _).1 hz),
      isTwoEpi_of_toSupCat hse.2.2.2⟩⟩

/-- Normal 2-monomorphisms in `SupClassCat P` coincide with those in `SupCat.{u}`
(`\label{P:SupClass}`). -/
theorem isNormalTwoMono_iff_toSupCat {K X : SupClassCat P} (m : K ⟶ X) :
    IsNormalTwoMono m ↔ @IsNormalTwoMono SupCat.{u} _ _ K.toSupCat X.toSupCat m := by
  refine ⟨fun ⟨Y, f, hf⟩ ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨u, hu, ⟨α⟩⟩ := hf.exists_equivalence (isTwoKernel_iicIncl_kerElem f)
    exact (SupCat.isNormalTwoMono_iff (K := K.toSupCat) (L := X.toSupCat) m).2
      ⟨supCatKerElem (L := X.toSupCat) (M := Y.toSupCat) f, u,
        (isEquivalence_iff_toSupCat u).1 hu, Bicategory.eq_of_iso α⟩
  · obtain ⟨a, u, hu, hm_eq⟩ := (SupCat.isNormalTwoMono_iff (K := K.toSupCat) (L := X.toSupCat) m).1
      hm
    let u₀ : K ⟶ iicObj X a := u
    have hu' : IsEquivalence u₀ := (isEquivalence_iff_toSupCat u₀).2 hu
    have hm_ni : IsNormalTwoMono (iicIncl X a) :=
      ⟨iciObj X a, iciProj X a, (isShortTwoExact_iicIncl_iciProj X a).1⟩
    exact hm_eq ▸ @IsNormalTwoMono.comp_equiv_left _ _ _ _ _ _ u₀ hu' _ hm_ni

/-- Normal 2-epimorphisms in `SupClassCat P` coincide with those in `SupCat.{u}`
(`\label{P:SupClass}`). -/
theorem isNormalTwoEpi_iff_toSupCat {X Q : SupClassCat P} (e : X ⟶ Q) :
    IsNormalTwoEpi e ↔ @IsNormalTwoEpi SupCat.{u} _ _ X.toSupCat Q.toSupCat e := by
  refine ⟨fun ⟨A, f, hf⟩ ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨v, hv, ⟨α⟩⟩ := (isTwoCokernel_iciProj_cokerElem f).exists_equivalence hf
    exact (SupCat.isNormalTwoEpi_iff (L := X.toSupCat) (Q := Q.toSupCat) e).2
      ⟨supCatCokerElem (L := A.toSupCat) (M := X.toSupCat) f, v,
        (isEquivalence_iff_toSupCat v).1 hv, Bicategory.eq_of_iso α⟩
  · obtain ⟨s, v, hv, he_eq⟩ := (SupCat.isNormalTwoEpi_iff (L := X.toSupCat) (Q := Q.toSupCat) e).1
      he
    let v₀ : iciObj X s ⟶ Q := v
    have hv' : IsEquivalence v₀ := (isEquivalence_iff_toSupCat v₀).2 hv
    have he_ni : IsNormalTwoEpi (iciProj X s) :=
      ⟨iicObj X s, iicIncl X s, (isShortTwoExact_iicIncl_iciProj X s).2⟩
    exact he_eq ▸ @IsNormalTwoEpi.comp_equiv_right _ _ _ _ _ _ _ he_ni v₀ hv'

/-- Normal 1-cells in `SupClassCat P` coincide with those in `SupCat.{u}`
(`\label{P:SupClass}`). -/
theorem isNormal1Cell_iff_toSupCat {X Y : SupClassCat P} (f : X ⟶ Y) :
    IsNormal1Cell f ↔ @IsNormal1Cell SupCat.{u} _ _ X.toSupCat Y.toSupCat f := by
  refine ⟨fun ⟨I, e, m, he, hm, ⟨α⟩⟩ ↦ ⟨I.toSupCat, e, m, (isNormalTwoEpi_iff_toSupCat e).1 he,
      (isNormalTwoMono_iff_toSupCat m).1 hm, ⟨eqToIso (Bicategory.eq_of_iso α)⟩⟩, fun hf ↦ ?_⟩
  obtain ⟨s, a, φ, hφ⟩ :=
    (SupCat.isNormal1Cell_iff_orderIso (L := X.toSupCat) (M := Y.toSupCat) f).1 hf
  let I : SupClassCat P := iicObj Y a
  let eφ := equivOfOrderIso (X := iciObj X s) (Y := I) φ
  have _ : IsEquivalence eφ.hom := eφ.isEquivalence_hom
  have he_proj : IsNormalTwoEpi (iciProj X s) :=
    ⟨iicObj X s, iicIncl X s, (isShortTwoExact_iicIncl_iciProj X s).2⟩
  have he : IsNormalTwoEpi (iciProj X s ≫ eφ.hom) := he_proj.comp_equiv_right eφ.hom
  have hm : IsNormalTwoMono (iicIncl Y a) :=
    ⟨iciObj Y a, iciProj Y a, (isShortTwoExact_iicIncl_iciProj Y a).1⟩
  exact ⟨I, iciProj X s ≫ eφ.hom, iicIncl Y a, he, hm, ⟨eqToIso (sSupHom.ext hφ)⟩⟩

/-- **Proposition (`\label{P:SupClass}`)**: normal 2-monomorphisms in `SupClassCat P` are closed
under composition. -/
instance instIsNormalTwoMonoClosed : IsNormalTwoMonoClosed (SupClassCat P) where
  comp A B C m₁ m₂ hm₁ hm₂ := (isNormalTwoMono_iff_toSupCat (m₁ ≫ m₂)).2 <|
    @IsNormalTwoMonoClosed.comp SupCat.{u} _ _ _ A.toSupCat B.toSupCat C.toSupCat m₁ m₂
      ((isNormalTwoMono_iff_toSupCat m₁).1 hm₁) ((isNormalTwoMono_iff_toSupCat m₂).1 hm₂)

/-- **Proposition (`\label{P:SupClass}`)**: normal 2-epimorphisms in `SupClassCat P` are closed
under composition. -/
instance instIsNormalTwoEpiClosed : IsNormalTwoEpiClosed (SupClassCat P) where
  comp A B C e₁ e₂ he₁ he₂ := (isNormalTwoEpi_iff_toSupCat (e₁ ≫ e₂)).2 <|
    @IsNormalTwoEpiClosed.comp SupCat.{u} _ _ _ A.toSupCat B.toSupCat C.toSupCat e₁ e₂
      ((isNormalTwoEpi_iff_toSupCat e₁).1 he₁) ((isNormalTwoEpi_iff_toSupCat e₂).1 he₂)

end ClosedClassProperties

end SupClassCat

section SupClassCatCharacterizations

variable {P : ∀ (L : Type u) [CompleteLattice L], Prop} [ClosedLatticeClass P]

/-- **Proposition (`\label{P:SupClass}`, `(DI2)` characterization)**: `SupClassCat P` is
2-di-exact if and only if every member of `P` is a modular lattice. -/
theorem isTwoDiExact_supClassCat_iff :
    IsTwoDiExact (SupClassCat P) ↔
      ∀ (L : Type u) [CompleteLattice L], P L → IsModularLattice L := by
  refine ⟨fun hdi L _ hL ↦ ?_, fun hmod ↦ ⟨fun A C f ⟨I, m, e, hm, he, ⟨α⟩⟩ ↦ ?_⟩⟩
  · let X : SupClassCat P := ⟨L, hL⟩
    rw [isModularLattice_iff_forall_isNormal1Cell_antinormalSupMap]
    intro a b
    have hm : IsNormalTwoMono (SupClassCat.iicIncl X a) :=
      ⟨_, _, (SupClassCat.isShortTwoExact_iicIncl_iciProj X a).1⟩
    have he : IsNormalTwoEpi (SupClassCat.iciProj X b) :=
      ⟨_, _, (SupClassCat.isShortTwoExact_iicIncl_iciProj X b).2⟩
    exact (SupClassCat.isNormal1Cell_iff_toSupCat (SupClassCat.antinormalSupMap X a b)).1
      (hdi.isNormal1Cell_of_isAntinormal1Cell ⟨X, _, _, hm, he, ⟨Iso.refl _⟩⟩)
  · rw [Bicategory.eq_of_iso α, SupClassCat.isNormal1Cell_iff_toSupCat (m ≫ e)]
    exact (SupCat.isModularLattice_iff_pointwise_di2 I.toSupCat).1 (hmod I.carrier I.prop)
      ((SupClassCat.isNormalTwoMono_iff_toSupCat m).1 hm)
      ((SupClassCat.isNormalTwoEpi_iff_toSupCat e).1 he)

private theorem isNormal1Cell_dinversion_supClassCat_iff {X K R : SupClassCat P}
    {m : K ⟶ X} {e : X ⟶ R} (a b : X) {u : K ⟶ SupClassCat.iicObj X a}
    {v : SupClassCat.iciObj X b ⟶ R} (hu : IsEquivalence u) (hv : IsEquivalence v)
    (hm : m = u ≫ SupClassCat.iicIncl X a) (he : e = SupClassCat.iciProj X b ≫ v) :
    IsNormal1Cell (dinversion m e) ↔ Function.Bijective (sSupHom.transpositionMap b a) := by
  have _ : IsEquivalence u := hu; have _ : IsEquivalence v := hv
  have hker_e : IsTwoKernel (SupClassCat.iicIncl X b) e :=
    (isTwoKernel_iff_of_comp_isTwoMono _ (eqToIso he) (IsEquivalence.isTwoMono v)).2
      (SupClassCat.isShortTwoExact_iicIncl_iciProj X b).1
  have hcok_m : IsTwoCokernel m (SupClassCat.iciProj X a) :=
    (isTwoCokernel_iff_of_comp_isTwoEpi _ (eqToIso hm) (IsEquivalence.isTwoEpi u)).2
      (SupClassCat.isShortTwoExact_iicIncl_iciProj X a).2
  obtain ⟨u', hu', ⟨αu'⟩⟩ := (twoKer_isTwoKernel e).exists_equivalence hker_e
  obtain ⟨v', hv', ⟨αv'⟩⟩ := hcok_m.exists_equivalence (twoCoker_isTwoCokernel m)
  have _ : IsEquivalence u' := hu'; have _ : IsEquivalence v' := hv'
  have hdinv : dinversion m e = u' ≫ SupClassCat.antinormalSupMap X b a ≫ v' := by
    change twoKer e ≫ twoCoker m = _
    rw [Bicategory.eq_of_iso αu', Bicategory.eq_of_iso αv']; rfl
  rw [isNormal1Cell_iff_comp_equiv u' v' (eqToIso hdinv),
    SupClassCat.isNormal1Cell_iff_toSupCat (SupClassCat.antinormalSupMap X b a)]
  exact isNormal1Cell_antinormalSupMap_iff b a

/-- **Proposition (`\label{P:SupClass}`, `(DPN)` characterization)**: `SupClassCat P` satisfies
`DinversionPreservesNormality` if and only if every member of `P` is transposition-symmetric. -/
theorem dinversionPreservesNormality_supClassCat_iff :
    DinversionPreservesNormality (SupClassCat P) ↔
      ∀ (L : Type u) [CompleteLattice L], P L → IsTranspositionSymmetric L := by
  refine ⟨fun hdpn L _ hL a b ↦ ?_, fun hsymm ↦ ⟨fun K X R m e hm he ↦ ?_⟩⟩
  · let X : SupClassCat P := ⟨L, hL⟩
    have hm : IsNormalTwoMono (SupClassCat.iicIncl X a) :=
      ⟨_, _, (SupClassCat.isShortTwoExact_iicIncl_iciProj X a).1⟩
    have he : IsNormalTwoEpi (SupClassCat.iciProj X b) :=
      ⟨_, _, (SupClassCat.isShortTwoExact_iicIncl_iciProj X b).2⟩
    have hiff := hdpn.isNormal1Cell_comp_iff_dinversion hm he
    have hdinv := isNormal1Cell_dinversion_supClassCat_iff (X := X) a b
      (isEquivalence_id (SupClassCat.iicObj X a)) (isEquivalence_id (SupClassCat.iciObj X b))
      (Strict.id_comp _).symm (Strict.comp_id _).symm
    have hcomp : IsNormal1Cell (SupClassCat.iicIncl X a ≫ SupClassCat.iciProj X b) ↔
        Function.Bijective (sSupHom.transpositionMap a b) :=
      (SupClassCat.isNormal1Cell_iff_toSupCat (SupClassCat.antinormalSupMap X a b)).trans
        (isNormal1Cell_antinormalSupMap_iff a b)
    exact hcomp.symm.trans (hiff.trans hdinv)
  · obtain ⟨a, u, hu, hm_eq⟩ :=
      (SupCat.isNormalTwoMono_iff (K := K.toSupCat) (L := X.toSupCat) m).1
        ((SupClassCat.isNormalTwoMono_iff_toSupCat m).1 hm)
    obtain ⟨b, v, hv, he_eq⟩ :=
      (SupCat.isNormalTwoEpi_iff (L := X.toSupCat) (Q := R.toSupCat) e).1
        ((SupClassCat.isNormalTwoEpi_iff_toSupCat e).1 he)
    let u₀ : K ⟶ SupClassCat.iicObj X a := u
    let v₀ : SupClassCat.iciObj X b ⟶ R := v
    have hu' : IsEquivalence u₀ := (SupClassCat.isEquivalence_iff_toSupCat u₀).2 hu
    have hv' : IsEquivalence v₀ := (SupClassCat.isEquivalence_iff_toSupCat v₀).2 hv
    rw [isNormal1Cell_dinversion_supClassCat_iff a b hu' hv' hm_eq he_eq]
    have _ : IsEquivalence u₀ := hu'; have _ : IsEquivalence v₀ := hv'
    have hme : m ≫ e = u₀ ≫ SupClassCat.antinormalSupMap X a b ≫ v₀ := by
      rw [hm_eq, he_eq]; rfl
    rw [isNormal1Cell_iff_comp_equiv u₀ v₀ (eqToIso hme),
      SupClassCat.isNormal1Cell_iff_toSupCat (SupClassCat.antinormalSupMap X a b),
      isNormal1Cell_antinormalSupMap_iff]
    exact hsymm X.carrier X.prop a b

end SupClassCatCharacterizations

/-! ### 6. The Modular Lattice Model `SupModCat` and the `Fin 3` Sharpness Counterexample (§8.6) -/

section SupModCatModel

/-- Predicate cutting out modular complete lattices in `Type u`. -/
def IsModularCompleteLattice (L : Type u) [CompleteLattice L] : Prop := IsModularLattice L

/-- Modular complete lattices form a `ClosedLatticeClass`. -/
instance instClosedLatticeClassModular : ClosedLatticeClass IsModularCompleteLattice.{u} where
  of_orderIso hL e := (isModularLattice_iff_of_orderIso e).1 hL
  punit := ⟨fun {_} _ {_} _ ↦ le_rfl⟩
  icc {L} [CompleteLattice L] hL _ _ :=
    let _ : IsModularLattice L := hL
    ⟨fun {x} y {_} hxz ↦ sup_inf_le_assoc_of_le (x := x.1) y.1 hxz⟩

/-- The full sub-2-category `SupModCat.{u}` of `SupCat.{u}` on complete modular lattices
(`\label{T:LatticeModel}`). -/
abbrev SupModCat : Type (u + 1) := SupClassCat IsModularCompleteLattice.{u}

/-- **Theorem (`\label{T:LatticeModel}`)**: `SupModCat.{u}` is 2-di-exact. -/
instance instIsTwoDiExactSupModCat : IsTwoDiExact SupModCat.{u} :=
  isTwoDiExact_supClassCat_iff.2 fun _ _ hL ↦ hL

/-- **Theorem (`\label{T:LatticeModel}`, `\label{Rem Lattice Snake}`)**: explicit Two-Categorical
Snake Lemma specialized to `SupModCat.{u}`. -/
theorem snake_lemma_supModCat (L : SnakeLadder SupModCat.{u})
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) :=
  L.snake_lemma_twoDiExact htop hb_epi hc_mono hbot hf hg hh

end SupModCatModel

section SharpnessCounterexample

private theorem isTwoExactPair_of_isShortTwoExact {B : Type*} [Bicategory B] [Bicategory.Strict B]
    [IsTwoZExact B] {K A Q : B} {k : K ⟶ A} {q : A ⟶ Q} (h : IsShortTwoExact k q) :
    IsTwoExactPair k q := by
  have hk_norm : IsNormalTwoMono k := ⟨Q, q, h.1⟩
  have hq_norm : IsNormalTwoEpi q := ⟨K, k, h.2⟩
  obtain ⟨u, hu, ⟨αu⟩⟩ := (twoImg_isTwoKernel k).exists_equivalence
    (hk_norm.isTwoKernel_of_isTwoCokernel (twoCoker_isTwoCokernel k))
  have _ : IsEquivalence u := hu
  exact (isTwoExactPair_iff_isTwoKernel_twoImg hk_norm.isNormal1Cell hq_norm.isNormal1Cell).2
    (h.1.of_equiv_left u αu)

/-- The three-element chain `{0 < 1 < 2}` (`Fin 3`) as an object of `SupModCat.{0}`
(`\label{Rem Lattice Sharp}`). -/
noncomputable abbrev fin3ModObj : SupModCat.{0} :=
  @SupClassCat.of IsModularCompleteLattice.{0} (Fin 3) (Fintype.toCompleteLattice (Fin 3))
    (inferInstance : IsModularLattice (Fin 3))

/-- The two-element chain `{0 < 1}` (`Fin 2`) as an object of `SupModCat.{0}`
(`\label{Rem Lattice Sharp}`). -/
noncomputable abbrev fin2ModObj : SupModCat.{0} :=
  @SupClassCat.of IsModularCompleteLattice.{0} (Fin 2) (Fintype.toCompleteLattice (Fin 2))
    (inferInstance : IsModularLattice (Fin 2))

/-- The up-segment `[1, 1]` in `Fin 2` has at most one element. -/
theorem eq_of_iciObj_fin2ModObj (y₁ y₂ : SupClassCat.iciObj fin2ModObj (1 : Fin 2)) :
    y₁ = y₂ :=
  Subtype.ext (((Fin.le_last y₁.1).antisymm y₁.2).trans ((Fin.le_last y₂.1).antisymm y₂.2).symm)

/-- Order isomorphism `Set.Iic (1 : Fin 3) ≃o Set.Iic (1 : Fin 2)` for the left vertical of
`sharpCounterexampleLadder`. -/
def sharpCounterexampleIsoF :
    SupClassCat.iicObj fin3ModObj (1 : Fin 3) ≃o SupClassCat.iicObj fin2ModObj (1 : Fin 2) where
  toFun x := ⟨⟨x.1.1, by have : x.1.1 ≤ 1 := x.2; omega⟩, x.2⟩
  invFun y := ⟨⟨y.1.1, by omega⟩, y.2⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Subtype.ext (Fin.ext rfl)
  map_rel_iff' := Iff.rfl

/-- The non-normal join-preserving middle vertical `g : Fin 3 → Fin 2` sending `0 ↦ 0` and
`1, 2 ↦ 1` (`\label{Rem Lattice Sharp}`). -/
noncomputable abbrev sharpCounterexampleG : fin3ModObj ⟶ fin2ModObj :=
  sSupHom.ofGaloisConnection
    (f := fun k : fin3ModObj ↦ if k = (0 : Fin 3) then (0 : Fin 2) else (1 : Fin 2))
    (g := fun m : fin2ModObj ↦ if m = (0 : Fin 2) then (0 : Fin 3) else (2 : Fin 3))
    (fun k m ↦ by fin_cases k <;> fin_cases m <;> decide)

/-- The explicit snake ladder in `SupModCat.{0}` from `\label{Rem Lattice Sharp}`: short 2-exact
rows on `Fin 3` (at `1`) and `Fin 2` (at `1`), normal outer verticals `f` and `h`, and non-normal
middle vertical `g`. -/
noncomputable abbrev sharpCounterexampleLadder : SnakeLadder SupModCat.{0} where
  A := SupClassCat.iicObj fin3ModObj (1 : Fin 3)
  B₀ := fin3ModObj
  C := SupClassCat.iciObj fin3ModObj (1 : Fin 3)
  X := SupClassCat.iicObj fin2ModObj (1 : Fin 2)
  Y := fin2ModObj
  Z := SupClassCat.iciObj fin2ModObj (1 : Fin 2)
  a := SupClassCat.iicIncl fin3ModObj (1 : Fin 3)
  b := SupClassCat.iciProj fin3ModObj (1 : Fin 3)
  c := SupClassCat.iicIncl fin2ModObj (1 : Fin 2)
  d := SupClassCat.iciProj fin2ModObj (1 : Fin 2)
  f := (SupClassCat.equivOfOrderIso sharpCounterexampleIsoF).hom
  g := sharpCounterexampleG
  h := { toFun := fun _ ↦ ⟨(1 : Fin 2), Set.mem_Ici.mpr (le_refl (1 : Fin 2))⟩
         map_sSup' := fun _ ↦ eq_of_iciObj_fin2ModObj _ _ }
  φ := eqToIso <| sSupHom.ext fun ⟨⟨v, _⟩, hx⟩ ↦ Fin.ext <| by
    change (if (⟨v, _⟩ : Fin 3) = 0 then (0 : Fin 2) else 1).1 = v
    change v ≤ 1 at hx
    split_ifs with h0
    · exact (congrArg Fin.val h0).symm
    · have : v ≠ 0 := fun hv0 ↦ h0 (Fin.ext hv0)
      omega
  ψ := eqToIso <| sSupHom.ext fun _ ↦ eq_of_iciObj_fin2ModObj _ _

/-- All hypotheses of the Snake Lemma except `IsNormal1Cell g` hold for
`sharpCounterexampleLadder` (`\label{Rem Lattice Sharp}`). -/
theorem sharpCounterexampleLadder_hypotheses :
    IsShortTwoExact sharpCounterexampleLadder.a sharpCounterexampleLadder.b ∧
      IsTwoExactPair sharpCounterexampleLadder.a sharpCounterexampleLadder.b ∧
      IsNormalTwoEpi sharpCounterexampleLadder.b ∧
      IsShortTwoExact sharpCounterexampleLadder.c sharpCounterexampleLadder.d ∧
      IsNormalTwoMono sharpCounterexampleLadder.c ∧
      IsTwoExactPair sharpCounterexampleLadder.c sharpCounterexampleLadder.d ∧
      IsEquivalence sharpCounterexampleLadder.f ∧
      IsNormal1Cell sharpCounterexampleLadder.f ∧
      IsEssNull sharpCounterexampleLadder.h ∧
      IsNormal1Cell sharpCounterexampleLadder.h := by
  have htop := SupClassCat.isShortTwoExact_iicIncl_iciProj fin3ModObj (1 : Fin 3)
  have hbot := SupClassCat.isShortTwoExact_iicIncl_iciProj fin2ModObj (1 : Fin 2)
  have hf_eqv : IsEquivalence sharpCounterexampleLadder.f :=
    (SupClassCat.equivOfOrderIso sharpCounterexampleIsoF).isEquivalence_hom
  have hh_null : IsEssNull sharpCounterexampleLadder.h :=
    (SupClassCat.isEssNull_iff_toSupCat _).2 ((SupCat.isEssNull_iff _).2 fun _ ↦
      eq_of_iciObj_fin2ModObj _ _)
  exact ⟨htop, isTwoExactPair_of_isShortTwoExact htop,
    ⟨sharpCounterexampleLadder.A, sharpCounterexampleLadder.a, htop.2⟩,
    hbot, ⟨sharpCounterexampleLadder.Z, sharpCounterexampleLadder.d, hbot.1⟩,
    isTwoExactPair_of_isShortTwoExact hbot, hf_eqv,
    (@IsEquivalence.isNormalTwoMono _ _ _ _ _ sharpCounterexampleLadder.f hf_eqv).isNormal1Cell,
    hh_null, hh_null.isNormal1Cell⟩

/-- The middle vertical `g` of `sharpCounterexampleLadder` is not normal
(`\label{Rem Lattice Sharp}`). -/
theorem not_isNormal1Cell_sharpCounterexample_g :
    ¬ IsNormal1Cell sharpCounterexampleLadder.g := by
  rw [SupClassCat.isNormal1Cell_iff_toSupCat, SupCat.isNormal1Cell_iff_orderIso]
  rintro ⟨s, _, φ, hφ⟩
  fin_cases s
  · have h1 : (1 : Fin 2) = _ := hφ (1 : Fin 3)
    have h2 : (1 : Fin 2) = _ := hφ (2 : Fin 3)
    exact absurd (congrArg Subtype.val (φ.injective (Subtype.ext (h1.symm.trans h2)))) (by decide)
  · exact absurd ((hφ (0 : Fin 3)).trans (hφ (1 : Fin 3)).symm) (by decide)
  · exact absurd ((hφ (0 : Fin 3)).trans (hφ (2 : Fin 3)).symm) (by decide)

/-- **Sharpness of `IsNormal1Cell g` (`\label{Rem Lattice Sharp}`)**: in `SupModCat.{0}`, there is
no connecting 1-cell `dConn : twoKerObj L.h ⟶ twoCokerObj L.f` for `L = sharpCounterexampleLadder`
making `(L.kerB, dConn)` 2-exact at `twoKerObj L.h`. -/
theorem not_exists_connecting_sharpCounterexampleLadder :
    ¬ ∃ dConn : twoKerObj sharpCounterexampleLadder.h ⟶ twoCokerObj sharpCounterexampleLadder.f,
      IsTwoExactPair sharpCounterexampleLadder.kerB dConn := by
  rintro ⟨dConn, hex⟩
  let L := sharpCounterexampleLadder
  obtain ⟨-, -, -, -, -, -, hf_eqv, -, hh_null, -⟩ := sharpCounterexampleLadder_hypotheses
  have _ : IsEquivalence L.f := hf_eqv
  have hd_null : IsEssNull dConn :=
    ((IsEquivalence.isTwoEpi L.f).isTrivialObj_of_isTwoCokernel
      (twoCoker_isTwoCokernel L.f)).isEssNull_to dConn
  have hKg_triv : IsTrivialObj (twoKerObj L.g) := by
    obtain ⟨u, hu, -⟩ := (twoKer_isTwoKernel L.g).exists_equivalence
      (SupClassCat.isTwoKernel_iicIncl_kerElem L.g)
    have _ : IsEquivalence u := hu
    have htriv0 : IsTrivialObj
        (SupClassCat.iicObj fin3ModObj
          (supCatKerElem (L := fin3ModObj.toSupCat) (M := fin2ModObj.toSupCat) L.g)) := by
      rw [isTrivialObj_iff, SupClassCat.isEssNull_iff_toSupCat, SupCat.isEssNull_iff]
      intro x
      apply Subtype.ext
      have hx0 : x.1 ≤ (0 : fin3ModObj) := x.2.trans <| sSup_le fun z hz ↦ by
        fin_cases z <;> first | exact le_rfl | exact absurd hz (by decide)
      exact le_antisymm hx0 (Fin.zero_le x.1)
    let eu := IsEquivalence.asEquivalence u
    exact ((htriv0.isEssNull_from eu.inv).comp_left u).of_iso eu.unit.symm
  have himg_triv : IsTrivialObj (twoImgObj L.kerB) :=
    (hex.1.isEssNull_iff_isTrivialObj_twoImgObj).1 (hKg_triv.isEssNull_from L.kerB)
  obtain ⟨w, ⟨αw⟩⟩ := hex.isTwoKernel_twoImg.exists_factor (𝟙 (twoKerObj L.h))
    (hd_null.of_iso (λ_ dConn).symm)
  have hKh_triv : IsTrivialObj (twoKerObj L.h) :=
    ((himg_triv.isEssNull_from (twoImg L.kerB)).comp_left w).of_iso αw.symm
  have hker_id : IsTwoKernel (𝟙 L.C) L.h :=
    (isTwoKernel_iff _ _).2 ⟨hh_null.of_iso (λ_ L.h), fun _ z _ ↦ ⟨z, ⟨(ρ_ z).symm⟩⟩,
      isTwoMono_id L.C⟩
  obtain ⟨v, hv, -⟩ := hker_id.exists_equivalence (twoKer_isTwoKernel L.h)
  have _ : IsEquivalence v := hv
  let ev := IsEquivalence.asEquivalence v
  have hC_triv : IsTrivialObj L.C :=
    ((hKh_triv.isEssNull_from ev.inv).comp_left v).of_iso ev.unit.symm
  rw [isTrivialObj_iff, SupClassCat.isEssNull_iff_toSupCat, SupCat.isEssNull_iff] at hC_triv
  exact absurd (congrArg Subtype.val (hC_triv ⟨(2 : Fin 3), by decide⟩)) (by decide)

end SharpnessCounterexample

/-! ### 7. The Hilbert Subspace Lattice Model `SupHilCat` and Finite-Length Collapse (§9.7) -/

section SupHilCatModel

/-- Predicate characterizing complete lattices in `Type u` order-isomorphic to the closed-subspace
lattice `ClosedSubmodule ℂ H` of some complex Hilbert space `H : Type u`
(`\label{SS:NSDHilbert}`). -/
def IsHilbertSubspaceLattice (L : Type u) [CompleteLattice L] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    Nonempty (L ≃o ClosedSubmodule ℂ H)

/-- `IsHilbertSubspaceLattice` forms a `ClosedLatticeClass` (`\label{SS:NSDHilbert}`,
`\label{P:SupClass}`). -/
instance instClosedLatticeClassHilbert : ClosedLatticeClass IsHilbertSubspaceLattice.{u} where
  of_orderIso := fun ⟨H, hN, hI, hC, ⟨eH⟩⟩ e ↦ ⟨H, hN, hI, hC, ⟨e.symm.trans eH⟩⟩
  punit := by
    let H0 : Type u := lp (fun _ : PEmpty.{u + 1} ↦ ℂ) 2
    have hsub : Subsingleton H0 := ⟨fun x y ↦ lp.ext (funext fun i ↦ PEmpty.elim i)⟩
    refine ⟨H0, inferInstance, inferInstance, inferInstance, ⟨{
      toFun := fun _ ↦ ⊥, invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun K ↦ ClosedSubmodule.toSubmodule_injective <| by
        ext x; rw [hsub.elim x 0]
        exact ⟨fun _ ↦ K.zero_mem, fun _ ↦ (⊥ : ClosedSubmodule ℂ H0).zero_mem⟩
      map_rel_iff' := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ }⟩⟩
  icc := fun ⟨H, hN, hI, hC, ⟨eH⟩⟩ a b ↦ by
    let _ : NormedAddCommGroup H := hN; let _ : InnerProductSpace ℂ H := hI
    let _ : CompleteSpace H := hC
    have hab : eH a ≤ eH b := eH.monotone (Fact.out : a ≤ b)
    let _ : Fact (eH a ≤ eH b) := ⟨hab⟩
    let W : Submodule ℂ H := (eH b).toSubmodule ⊓ (eH a).toSubmoduleᗮ
    have hW_complete : CompleteSpace ↥W :=
      ((eH b).isClosed.inter (Submodule.isClosed_orthogonal (eH a).toSubmodule)).completeSpace_coe
    let eIcc : Set.Icc a b ≃o Set.Icc (eH a) (eH b) :=
      { toFun := fun x ↦ ⟨eH x.1, eH.monotone x.2.1, eH.monotone x.2.2⟩
        invFun := fun y ↦ ⟨eH.symm y.1, eH.le_iff_le.mp (by simpa using y.2.1),
          eH.le_iff_le.mp (by simpa using y.2.2)⟩
        left_inv := fun x ↦ Subtype.ext (eH.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eH.apply_symm_apply y.1)
        map_rel_iff' := eH.le_iff_le }
    exact ⟨↥W, inferInstance, inferInstance, hW_complete,
      ⟨eIcc.trans (ClosedSubmodule.iccOrderIso hab)⟩⟩

/-- The 2-category `SupHilCat.{u}` of Hilbert subspace lattices (`\label{SS:NSDHilbert}`,
`\label{T:HilbertModel}`). -/
abbrev SupHilCat : Type (u + 1) := SupClassCat IsHilbertSubspaceLattice.{u}

/-- Bundle the closed-subspace lattice `ClosedSubmodule ℂ H` of a complex Hilbert space `H` as an
object of `SupHilCat.{u}`. -/
def SupHilCat.ofHilbertSpace (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : SupHilCat.{u} :=
  ⟨ClosedSubmodule ℂ H, ⟨H, inferInstance, inferInstance, inferInstance, ⟨OrderIso.refl _⟩⟩⟩

/-- `SupHilCat.{u}` has a strong bizero object (`\label{T:HilbertModel}`). -/
instance instHasStrongBizeroSupHilCat : HasStrongBizero SupHilCat.{u} := inferInstance

/-- `SupHilCat.{u}` is 2-z-exact (`\label{T:HilbertModel}`). -/
instance instIsTwoZExactSupHilCat : IsTwoZExact SupHilCat.{u} := inferInstance

/-- Normal 2-monomorphisms in `SupHilCat.{u}` are closed under composition
(`\label{T:HilbertModel}`). -/
instance instIsNormalTwoMonoClosedSupHilCat : IsNormalTwoMonoClosed SupHilCat.{u} := inferInstance

/-- Normal 2-epimorphisms in `SupHilCat.{u}` are closed under composition
(`\label{T:HilbertModel}`). -/
instance instIsNormalTwoEpiClosedSupHilCat : IsNormalTwoEpiClosed SupHilCat.{u} := inferInstance

/-- **Theorem (`\label{T:HilbertModel}`)**: `SupHilCat.{u}` satisfies
`DinversionPreservesNormality` (via Mackey's theorem `ClosedSubmodule.isTranspositionSymmetric`). -/
instance instDinversionPreservesNormalitySupHilCat :
    DinversionPreservesNormality SupHilCat.{u} :=
  dinversionPreservesNormality_supClassCat_iff.2 fun _ _ ⟨H, hN, hI, hC, ⟨eH⟩⟩ ↦
    let _ : NormedAddCommGroup H := hN; let _ : InnerProductSpace ℂ H := hI
    let _ : CompleteSpace H := hC
    (isTranspositionSymmetric_iff_of_orderIso eH).2 (ClosedSubmodule.isTranspositionSymmetric H)

/-- **Theorem (`\label{T:HilbertModel}`)**: `SupHilCat.{u}` is not 2-di-exact (witnessed by
`ClosedSubmodule ℂ (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2)`). -/
theorem not_isTwoDiExact_supHilCat : ¬ IsTwoDiExact SupHilCat.{u} := fun hdi ↦
  ClosedSubmodule.not_isModularLattice_lp.{u} <|
    isTwoDiExact_supClassCat_iff.1 hdi
      (ClosedSubmodule ℂ ClosedSubmodule.hilbertCounterexampleSpace.{u})
      (SupHilCat.ofHilbertSpace ClosedSubmodule.hilbertCounterexampleSpace.{u}).prop

/-- Non-vacuity witness: `SupHilCat.ofHilbertSpace (lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2)` is a genuine
non-bizero object of `SupHilCat.{u}`. -/
theorem not_isBizero_ofHilbertSpace_counterexample :
    ¬ IsBizero (SupHilCat.ofHilbertSpace ClosedSubmodule.hilbertCounterexampleSpace.{u}) := by
  intro hbiz
  have htriv := hbiz.isTrivialObj
  rw [isTrivialObj_iff, SupClassCat.isEssNull_iff_toSupCat, SupCat.isEssNull_iff] at htriv
  have hv_mem : ClosedSubmodule.stdBasisVec.{u} 0 ∈
      (⊤ : ClosedSubmodule ℂ ClosedSubmodule.hilbertCounterexampleSpace.{u}) := trivial
  have htop : (⊤ : ClosedSubmodule ℂ ClosedSubmodule.hilbertCounterexampleSpace.{u}) = ⊥ :=
    htriv ⊤
  rw [htop] at hv_mem
  have h10 := congrArg (fun f : ClosedSubmodule.hilbertCounterexampleSpace.{u} ↦ f (ULift.up 0))
    (hv_mem : ClosedSubmodule.stdBasisVec.{u} 0 = 0)
  simp at h10

/-- **Theorem (`\label{T:HilbertModel}`, `\label{T:SnakeNonSelfDual}`)**: the Two-Categorical Snake
Lemma holds in `SupHilCat.{u}` (via `DinversionPreservesNormality` and `IsNormalTwoEpiClosed`, even
though `IsTwoDiExact SupHilCat.{u}` fails). -/
theorem snake_lemma_supHilCat (L : SnakeLadder SupHilCat.{u})
    (htop : IsTwoExactPair L.a L.b) (hb_epi : IsNormalTwoEpi L.b)
    (hc_mono : IsNormalTwoMono L.c) (hbot : IsTwoExactPair L.c L.d)
    (hf : IsNormal1Cell L.f) (hg : IsNormal1Cell L.g) (hh : IsNormal1Cell L.h) :
    ∃ dConn : twoKerObj L.h ⟶ twoCokerObj L.f,
      IsNormal1Cell dConn ∧
      IsTwoExactPair L.kerA L.kerB ∧ IsTwoExactPair L.kerB dConn ∧
      IsTwoExactPair dConn L.cokerC ∧ IsTwoExactPair L.cokerC L.cokerD ∧
      (IsTwoKernel L.a L.b → IsTwoKernel L.kerA L.kerB) ∧
      (IsTwoCokernel L.c L.d → IsTwoCokernel L.cokerC L.cokerD) :=
  L.snake_lemma_of_dpn_of_nec htop hb_epi hc_mono hbot hf hg hh

end SupHilCatModel

section FiniteLengthCollapse

/-- **Proposition (`\label{P:FiniteLength}`, 2-categorical half)**: for any closed lattice class
`P` whose members satisfy both chain conditions (`WellFoundedLT` and `WellFoundedGT`),
`SupClassCat P` satisfies `DinversionPreservesNormality` if and only if it is 2-di-exact. -/
theorem dinversionPreservesNormality_supClassCat_iff_isTwoDiExact
    {P : ∀ (L : Type u) [CompleteLattice L], Prop} [ClosedLatticeClass P]
    (hfin : ∀ (L : Type u) [CompleteLattice L], P L → WellFoundedLT L ∧ WellFoundedGT L) :
    DinversionPreservesNormality (SupClassCat P) ↔ IsTwoDiExact (SupClassCat P) := by
  refine ⟨fun hdpn ↦ isTwoDiExact_supClassCat_iff.2 fun L _ hL ↦ ?_,
    fun hdi ↦ @IsTwoDiExact.dinversionPreservesNormality (SupClassCat P) _ _ hdi⟩
  obtain ⟨_, _⟩ := hfin L hL
  exact isModularLattice_of_isTranspositionSymmetric
    (dinversionPreservesNormality_supClassCat_iff.1 hdpn L hL)

/-- Finite-Krull-dimension corollary of `dinversionPreservesNormality_supClassCat_iff_isTwoDiExact`
(`\label{P:FiniteLength}`). -/
theorem dinversionPreservesNormality_supClassCat_iff_isTwoDiExact_of_krullDim_ne_top
    {P : ∀ (L : Type u) [CompleteLattice L], Prop} [ClosedLatticeClass P]
    (hfin : ∀ (L : Type u) [CompleteLattice L], P L → Order.krullDim L ≠ ⊤) :
    DinversionPreservesNormality (SupClassCat P) ↔ IsTwoDiExact (SupClassCat P) :=
  dinversionPreservesNormality_supClassCat_iff_isTwoDiExact fun L _ hL ↦
    Order.wellFoundedLT_and_wellFoundedGT_of_krullDim_ne_top (hfin L hL)

end FiniteLengthCollapse

end Papers.arxiv_2609_06428

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, "Initial algebras from
   constructive ordinals", arXiv:2607.25460, https://arxiv.org/abs/2607.25460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25460.ConstructiveOrdinals

/-!
# Comparison with Algebraic Set Theory (ZF-Algebras)

This module formalizes Appendix A of Benno van den Berg, *Initial algebras from constructive
ordinals* (`arXiv:2607.25460`), establishing the equivalence between constructive ordinals
(`Ord.{u}`) and initial ZF-algebras with a progressive successor in the sense of Joyal and
Moerdijk.

## Main declarations

- `Papers.arxiv_2607_25460.ZFAlgebra`, `Papers.arxiv_2607_25460.ZFAlgebra.IsProgressive`,
  `Papers.arxiv_2607_25460.ZFAlgebraHom`,
  `Papers.arxiv_2607_25460.IsInitialProgressiveZFAlgebra`: partially ordered classes with
  `u`-small suprema and a successor operation (Definition ).
- `Papers.arxiv_2607_25460.ordZFAlgebra`,
  `Papers.arxiv_2607_25460.isInitialProgressiveZFAlgebra_ordZFAlgebra`: `(Ord.{u}, ≼, s)` is
  the initial progressive ZF-algebra (Theorem ).
- `Papers.arxiv_2607_25460.vnLt`, `Papers.arxiv_2607_25460.vnLe`,
  `Papers.arxiv_2607_25460.vnAncestors`, `Papers.arxiv_2607_25460.vnLt_le_of_lt`,
  `Papers.arxiv_2607_25460.vnLe_trans`, `Papers.arxiv_2607_25460.vnLt_trans`,
  `Papers.arxiv_2607_25460.vnLt_of_vnLt_of_le`, `Papers.arxiv_2607_25460.vnLt_succ_self`,
  `Papers.arxiv_2607_25460.succ_le_succ_of_vnLe`: elementary order properties on an initial
  progressive ZF-algebra (Lemma ).
- `Papers.arxiv_2607_25460.vnLt_sSupSmall_iff`, `Papers.arxiv_2607_25460.vnLt_succ_iff`:
  downset characterization via the powerset reflection `VNPowPoset`
  (Proposition ).
- `Papers.arxiv_2607_25460.vn_induction`, `Papers.arxiv_2607_25460.vn_lt_induction`,
  `Papers.arxiv_2607_25460.small_vnAncestors`,
  `Papers.arxiv_2607_25460.eq_sSupSmall_succ_vnAncestors`, `Papers.arxiv_2607_25460.vn_ext`,
  `Papers.arxiv_2607_25460.vnSup`, `Papers.arxiv_2607_25460.vnAncestors_vnSup`,
  `Papers.arxiv_2607_25460.vn_sup_induction`: induction, smallness of downsets, extensionality,
  and verification that any initial progressive ZF-algebra models the constructive ordinal axioms
  (Lemma  and Theorem ).

## Source correspondence

All labels refer to `ordinals.tex` (`arXiv:2607.25460`):
- : `ZFAlgebra`, `ZFAlgebra.IsProgressive`, `ZFAlgebraHom`
- : `ordZFAlgebra`,
  `isInitialProgressiveZFAlgebra_ordZFAlgebra`
- : `vnLt_le_of_lt`, `vnLe_trans`, `vnLt_trans`,
  `vnLt_of_vnLt_of_le`, `vnLt_succ_self`, `succ_le_succ_of_vnLe`
- : `vnLt_sSupSmall_iff`, `vnLt_succ_iff`
- : `vn_induction`
- : `vn_lt_induction`, `small_vnAncestors`,
  `eq_sSupSmall_succ_vnAncestors`, `vn_ext`
- : `vnSup`, `vnAncestors_vnSup`, `vn_sup_induction`

## Formalization notes

None in this module.
-/

public section

universe u

namespace Papers.arxiv_2607_25460

/-! ### ZF-algebras with small suprema and successor (Definition ) -/

/-- Definition : a *ZF-algebra* in universe `u + 1` is a partially ordered
class `(carrier, ≤)` admitting suprema `sSupSmall` for all `u`-small subsets, equipped with a unary
successor operation `succ : carrier → carrier`. -/
structure ZFAlgebra : Type (u + 2) where
  /-- Underlying class carrier. -/
  carrier : Type (u + 1)
  /-- Partial order on the carrier. -/
  partialOrder : PartialOrder carrier
  /-- Supremum operation on `u`-small subsets. -/
  sSupSmall : ∀ (A : Set carrier), Small.{u} A → carrier
  /-- Least-upper-bound specification for `sSupSmall`. -/
  isLUB_sSupSmall : ∀ (A : Set carrier) (hA : Small.{u} A), IsLUB A (sSupSmall A hA)
  /-- Unary successor operation. -/
  succ : carrier → carrier

instance instPartialOrderZFAlgebra (X : ZFAlgebra.{u}) : PartialOrder X.carrier :=
  X.partialOrder

namespace ZFAlgebra

/-- A successor operation on a ZF-algebra is *progressive* (or *inflationary*) if `x ≤ succ x`
for all `x` (Definition ). -/
def IsProgressive (X : ZFAlgebra.{u}) : Prop :=
  ∀ x : X.carrier, x ≤ X.succ x

theorem le_sSupSmall {X : ZFAlgebra.{u}} {A : Set X.carrier} (hA : Small.{u} A)
    {x : X.carrier} (hx : x ∈ A) : x ≤ X.sSupSmall A hA :=
  (X.isLUB_sSupSmall A hA).1 hx

theorem sSupSmall_le {X : ZFAlgebra.{u}} {A : Set X.carrier} (hA : Small.{u} A)
    {y : X.carrier} (hy : ∀ x ∈ A, x ≤ y) : X.sSupSmall A hA ≤ y :=
  (X.isLUB_sSupSmall A hA).2 hy

theorem sSupSmall_le_iff {X : ZFAlgebra.{u}} {A : Set X.carrier} (hA : Small.{u} A)
    {y : X.carrier} : X.sSupSmall A hA ≤ y ↔ ∀ x ∈ A, x ≤ y :=
  ⟨fun h _ hx ↦ le_trans (le_sSupSmall hA hx) h, sSupSmall_le hA⟩

theorem sSupSmall_mono {X : ZFAlgebra.{u}} {A B : Set X.carrier}
    (hA : Small.{u} A) (hB : Small.{u} B) (hAB : A ⊆ B) :
    X.sSupSmall A hA ≤ X.sSupSmall B hB :=
  sSupSmall_le hA fun _ hx ↦ le_sSupSmall hB (hAB hx)

theorem sSupSmall_congr {X : ZFAlgebra.{u}} {A B : Set X.carrier}
    (hA : Small.{u} A) (hB : Small.{u} B) (hAB : A = B) :
    X.sSupSmall A hA = X.sSupSmall B hB :=
  le_antisymm (sSupSmall_mono hA hB hAB.le) (sSupSmall_mono hB hA hAB.ge)

theorem sSupSmall_singleton {X : ZFAlgebra.{u}} (x : X.carrier) :
    X.sSupSmall {x} inferInstance = x :=
  le_antisymm (sSupSmall_le inferInstance (by simp))
    (le_sSupSmall inferInstance (Set.mem_singleton x))

theorem sSupSmall_insert {X : ZFAlgebra.{u}} (x : X.carrier) {A : Set X.carrier}
    (hA : Small.{u} A) :
    X.sSupSmall (insert x A) (small_insert x A) =
      X.sSupSmall {x, X.sSupSmall A hA} inferInstance := by
  apply le_antisymm
  · refine sSupSmall_le (small_insert x A) ?_
    rintro y (rfl | hyA)
    · exact le_sSupSmall _ (by simp)
    · exact le_trans (le_sSupSmall hA hyA) (le_sSupSmall _ (by simp))
  · refine sSupSmall_le inferInstance ?_
    rintro y (rfl | hy)
    · exact le_sSupSmall _ (Set.mem_insert _ A)
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact sSupSmall_le hA fun z hz ↦ le_sSupSmall _ (Set.mem_insert_of_mem x hz)

end ZFAlgebra

/-- Definition : a morphism of ZF-algebras is a monotone map preserving
`u`-small suprema and the successor operation. -/
@[ext]
structure ZFAlgebraHom (X Y : ZFAlgebra.{u}) where
  /-- Underlying function on carriers. -/
  toFun : X.carrier → Y.carrier
  /-- Monotonicity with respect to the ZF-algebra partial orders. -/
  monotone' : Monotone toFun
  /-- Preservation of `u`-small suprema. -/
  map_sSupSmall' : ∀ (A : Set X.carrier) (hA : Small.{u} A),
    toFun (X.sSupSmall A hA) = Y.sSupSmall (toFun '' A) (@small_image.{u} _ _ toFun A hA)
  /-- Preservation of the successor operation. -/
  map_succ' : ∀ x : X.carrier, toFun (X.succ x) = Y.succ (toFun x)

namespace ZFAlgebraHom

instance instFunLike (X Y : ZFAlgebra.{u}) : FunLike (ZFAlgebraHom X Y) X.carrier Y.carrier where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    cases h
    rfl

theorem monotone {X Y : ZFAlgebra.{u}} (f : ZFAlgebraHom X Y) : Monotone f :=
  f.monotone'

@[simp]
theorem map_sSupSmall {X Y : ZFAlgebra.{u}} (f : ZFAlgebraHom X Y)
    (A : Set X.carrier) (hA : Small.{u} A) :
    f (X.sSupSmall A hA) = Y.sSupSmall (f '' A) (@small_image.{u} _ _ f A hA) :=
  f.map_sSupSmall' A hA

@[simp]
theorem map_succ {X Y : ZFAlgebra.{u}} (f : ZFAlgebraHom X Y) (x : X.carrier) :
    f (X.succ x) = Y.succ (f x) :=
  f.map_succ' x

/-- Identity morphism of a ZF-algebra. -/
def id (X : ZFAlgebra.{u}) : ZFAlgebraHom X X where
  toFun x := x
  monotone' _ _ h := h
  map_sSupSmall' A hA := by
    simp only [Set.image_id']
  map_succ' _ := rfl

/-- Composition of ZF-algebra morphisms. -/
def comp {X Y Z : ZFAlgebra.{u}} (g : ZFAlgebraHom Y Z) (f : ZFAlgebraHom X Y) :
    ZFAlgebraHom X Z where
  toFun x := g (f x)
  monotone' := g.monotone.comp f.monotone
  map_sSupSmall' A hA := by
    rw [f.map_sSupSmall, g.map_sSupSmall]
    exact ZFAlgebra.sSupSmall_congr _ _ (Set.image_image g f A)
  map_succ' x := by
    rw [f.map_succ, g.map_succ]

@[simp]
theorem id_apply (X : ZFAlgebra.{u}) (x : X.carrier) : id X x = x := by
  unfold id
  rfl

@[simp]
theorem comp_apply {X Y Z : ZFAlgebra.{u}} (g : ZFAlgebraHom Y Z) (f : ZFAlgebraHom X Y)
    (x : X.carrier) : comp g f x = g (f x) := by
  unfold comp
  rfl

end ZFAlgebraHom

/-- Initiality predicate for progressive ZF-algebras: `O` is progressive and admits a unique
ZF-algebra morphism into every progressive ZF-algebra `X`. -/
def IsInitialProgressiveZFAlgebra (O : ZFAlgebra.{u}) : Prop :=
  O.IsProgressive ∧
    ∀ (X : ZFAlgebra.{u}), X.IsProgressive →
      Nonempty (ZFAlgebraHom O X) ∧ Subsingleton (ZFAlgebraHom O X)

/-!
### `Ord` as the initial progressive ZF-algebra
-/

/-- The constructive ordinals `Ord.{u}` equipped with ancestor-inclusion `α ≼ β ↔ ⇓ α ⊆ ⇓ β`,
joined supremum `⋎`, and successor `s α = sup {α}`. -/
noncomputable def ordZFAlgebra : ZFAlgebra.{u} where
  carrier := Ord.{u}
  partialOrder :=
    { le := fun α β ↦ Ord.ancestors α ⊆ Ord.ancestors β
      lt := fun α β ↦ Ord.ancestors α ⊆ Ord.ancestors β ∧ ¬ Ord.ancestors β ⊆ Ord.ancestors α
      le_refl := fun _ ↦ Set.Subset.refl _
      le_trans := fun _ _ _ h1 h2 ↦ Set.Subset.trans h1 h2
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := fun _ _ h1 h2 ↦ Ord.ext (Set.Subset.antisymm h1 h2) }
  sSupSmall _ hA := Ord.bigCurlyVee hA
  isLUB_sSupSmall A hA := by
    constructor
    · intro (α : Ord.{u}) hαA (β : Ord.{u}) hβα
      change β < Ord.bigCurlyVee hA
      exact (Ord.lt_bigCurlyVee_iff hA).2 ⟨α, hαA, hβα⟩
    · intro (γ : Ord.{u}) hγ (β : Ord.{u}) hβ
      change β < Ord.bigCurlyVee hA at hβ
      obtain ⟨α, hαA, hβα⟩ := (Ord.lt_bigCurlyVee_iff hA).1 hβ
      exact hγ hαA hβα
  succ := Ord.succ

/-- The successor on `ordZFAlgebra` is progressive (`α ≼ s α`). -/
theorem isProgressive_ordZFAlgebra : (ordZFAlgebra.{u}).IsProgressive := by
  intro (α : Ord.{u}) (β : Ord.{u}) hβα
  change β < Ord.succ α
  exact Ord.lt_succ_iff.2 (Or.inl hβα)

private noncomputable def ordFold (X : ZFAlgebra.{u}) : Ord.{u} → X.carrier :=
  WellFounded.fix Ord.wellFounded_lt fun α ih ↦
    X.sSupSmall ((fun β : Ord.Downset α ↦ X.succ (ih β.1 β.2)) '' Set.univ)
      (@small_image.{u} _ _ _ Set.univ (@small_univ.{u} _ (Ord.instSmallDownset α)))

private theorem ordFold_eq (X : ZFAlgebra.{u}) (α : Ord.{u}) :
    ordFold X α =
      X.sSupSmall ((fun β ↦ X.succ (ordFold X β)) '' Ord.ancestors α)
        (@small_image.{u} _ _ _ (Ord.ancestors α) (Ord.small_ancestors α)) := by
  unfold ordFold
  rw [WellFounded.fix_eq]
  refine ZFAlgebra.sSupSmall_congr _ _ ?_
  ext x
  simp

private theorem ordFold_bigCurlyVee (X : ZFAlgebra.{u}) {A : Set Ord.{u}} (hA : Small.{u} A) :
    ordFold X (Ord.bigCurlyVee hA) =
      X.sSupSmall ((fun α : Ord.{u} ↦ ordFold X α) '' A) (@small_image.{u} _ _ _ A hA) := by
  rw [ordFold_eq]
  have hanc : Ord.ancestors (Ord.bigCurlyVee hA) = ⋃ α ∈ A, Ord.ancestors α := by
    ext β
    simp [Ord.lt_bigCurlyVee_iff hA]
  apply le_antisymm
  · refine ZFAlgebra.sSupSmall_le _ ?_
    rintro _ ⟨β, hβ, rfl⟩
    rw [hanc, Set.mem_iUnion] at hβ
    obtain ⟨α, hα⟩ := hβ
    rw [Set.mem_iUnion] at hα
    obtain ⟨hαA, hβα⟩ := hα
    refine le_trans ?_ (ZFAlgebra.le_sSupSmall _ (Set.mem_image_of_mem _ hαA))
    dsimp only
    conv_rhs => rw [ordFold_eq]
    exact ZFAlgebra.le_sSupSmall _ (Set.mem_image_of_mem _ hβα)
  · refine ZFAlgebra.sSupSmall_le _ ?_
    rintro _ ⟨α, hαA, rfl⟩
    dsimp only
    rw [ordFold_eq]
    refine ZFAlgebra.sSupSmall_le _ ?_
    rintro _ ⟨β, hβα, rfl⟩
    refine ZFAlgebra.le_sSupSmall _ (Set.mem_image_of_mem _ ?_)
    rw [hanc]
    exact Set.mem_iUnion.2 ⟨α, Set.mem_iUnion.2 ⟨hαA, hβα⟩⟩

private theorem ordFold_succ (X : ZFAlgebra.{u}) (hX : X.IsProgressive) (α : Ord.{u}) :
    ordFold X (Ord.succ α) = X.succ (ordFold X α) := by
  rw [ordFold_eq]
  have hanc : Ord.ancestors (Ord.succ α) = insert α (Ord.ancestors α) := by
    ext β
    simp [Ord.lt_succ_iff, Ord.le_def, or_comm]
  have himg : (fun β ↦ X.succ (ordFold X β)) '' Ord.ancestors (Ord.succ α) =
      insert (X.succ (ordFold X α))
        ((fun β ↦ X.succ (ordFold X β)) '' Ord.ancestors α) := by
    rw [hanc, Set.image_insert_eq]
  have hsm : Small.{u} ((fun β ↦ X.succ (ordFold X β)) '' Ord.ancestors α) :=
    @small_image.{u} _ _ _ (Ord.ancestors α) (Ord.small_ancestors α)
  rw [ZFAlgebra.sSupSmall_congr _ (small_insert (X.succ (ordFold X α)) _) himg]
  rw [ZFAlgebra.sSupSmall_insert _ hsm, ← ordFold_eq X α]
  apply le_antisymm
  · refine ZFAlgebra.sSupSmall_le _ ?_
    rintro y (rfl | hy)
    · exact le_rfl
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hX (ordFold X α)
  · exact ZFAlgebra.le_sSupSmall _ (by simp)

/-- Theorem : `(Ord.{u}, ≼, s)` is the initial
ZF-algebra with a progressive successor. -/
theorem isInitialProgressiveZFAlgebra_ordZFAlgebra :
    IsInitialProgressiveZFAlgebra (ordZFAlgebra.{u}) := by
  refine ⟨isProgressive_ordZFAlgebra.{u}, fun X hX ↦ ⟨⟨?_⟩, ⟨?_⟩⟩⟩
  · refine
      { toFun := ordFold X
        monotone' := fun (α β : Ord.{u}) (hαβ : Ord.ancestors α ⊆ Ord.ancestors β) ↦ by
          rw [ordFold_eq, ordFold_eq]
          exact ZFAlgebra.sSupSmall_mono _ _ (Set.image_mono hαβ)
        map_sSupSmall' := fun (A : Set Ord.{u}) (hA : Small.{u} A) ↦ ordFold_bigCurlyVee X hA
        map_succ' := fun (α : Ord.{u}) ↦ ordFold_succ X hX α }
  · intro f g
    ext (α : Ord.{u})
    refine Ord.lt_induction (ψ := fun β : Ord.{u} ↦ f β = g β) (fun β ih ↦ ?_) α
    have hβ : (β : ordZFAlgebra.carrier) =
        ordZFAlgebra.sSupSmall ((fun γ : Ord.{u} ↦ ordZFAlgebra.succ γ) '' Ord.ancestors β)
          (@small_image.{u} _ _ _ (Ord.ancestors β) (Ord.small_ancestors β)) :=
      Ord.eq_bigCurlyVee_succ_ancestors β
    conv_lhs => rw [hβ]
    conv_rhs => rw [hβ]
    rw [f.map_sSupSmall, g.map_sSupSmall]
    refine ZFAlgebra.sSupSmall_congr _ _ ?_
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨(γ : ordZFAlgebra.carrier), hγ, rfl⟩, rfl⟩
      have hfg : f (ordZFAlgebra.succ γ) = g (ordZFAlgebra.succ γ) := by
        rw [f.map_succ, g.map_succ, ih γ (Ord.mem_ancestors_iff.1 hγ)]
      exact ⟨ordZFAlgebra.succ γ, ⟨γ, hγ, rfl⟩, hfg.symm⟩
    · rintro ⟨_, ⟨(γ : ordZFAlgebra.carrier), hγ, rfl⟩, rfl⟩
      have hfg : f (ordZFAlgebra.succ γ) = g (ordZFAlgebra.succ γ) := by
        rw [f.map_succ, g.map_succ, ih γ (Ord.mem_ancestors_iff.1 hγ)]
      exact ⟨ordZFAlgebra.succ γ, ⟨γ, hγ, rfl⟩, hfg⟩

/-! ### Converse: initial progressive ZF-algebras model `Ord` -/

/-- Strict relation `α < β :⇔ s α ≤ β` on an initial progressive ZF-algebra. -/
def vnLt (O : ZFAlgebra.{u}) (α β : O.carrier) : Prop :=
  O.succ α ≤ β

/-- Weak relation `α ≤ β :⇔ α < β ∨ α = β` on an initial progressive ZF-algebra. -/
def vnLe (O : ZFAlgebra.{u}) (α β : O.carrier) : Prop :=
  vnLt O α β ∨ α = β

/-- Downset of strict predecessors `⇓ α := { β | β < α }` in an initial progressive ZF-algebra. -/
def vnAncestors (O : ZFAlgebra.{u}) (α : O.carrier) : Set O.carrier :=
  { β | vnLt O β α }

/-- Lemma  (i): `α < β → α ≤ β → α ≼ β`. -/
theorem vnLt_le_of_lt {O : ZFAlgebra.{u}} (hprog : O.IsProgressive) {α β : O.carrier}
    (h : vnLt O α β) : α ≤ β :=
  le_trans (hprog α) h

theorem le_of_vnLe {O : ZFAlgebra.{u}} (hprog : O.IsProgressive) {α β : O.carrier}
    (h : vnLe O α β) : α ≤ β := by
  rcases h with hlt | rfl
  · exact vnLt_le_of_lt hprog hlt
  · exact le_rfl

/-- Lemma  (iii): `α < β` and `β ≼ β'` imply `α < β'`. -/
theorem vnLt_of_vnLt_of_le {O : ZFAlgebra.{u}} {α β β' : O.carrier}
    (h1 : vnLt O α β) (h2 : β ≤ β') : vnLt O α β' :=
  le_trans h1 h2

/-- Lemma  (ii): both `≤` and `<` are transitive. -/
theorem vnLt_trans {O : ZFAlgebra.{u}} (hprog : O.IsProgressive) {α β γ : O.carrier}
    (h1 : vnLt O α β) (h2 : vnLt O β γ) : vnLt O α γ :=
  vnLt_of_vnLt_of_le h1 (vnLt_le_of_lt hprog h2)

theorem vnLe_trans {O : ZFAlgebra.{u}} (hprog : O.IsProgressive) {α β γ : O.carrier}
    (h1 : vnLe O α β) (h2 : vnLe O β γ) : vnLe O α γ := by
  rcases h1 with h1 | rfl
  · exact Or.inl (vnLt_of_vnLt_of_le h1 (le_of_vnLe hprog h2))
  · exact h2

/-- Lemma  (v): `α < s α`. -/
theorem vnLt_succ_self (O : ZFAlgebra.{u}) (α : O.carrier) : vnLt O α (O.succ α) :=
  le_rfl

/-- Lemma  (vi): `α ≤ β → s α ≼ s β`. -/
theorem succ_le_succ_of_vnLe {O : ZFAlgebra.{u}} (hprog : O.IsProgressive)
    {α β : O.carrier} (h : vnLe O α β) :
    O.succ α ≤ O.succ β := by
  rcases h with hlt | rfl
  · exact le_trans hlt (hprog β)
  · exact le_rfl

private abbrev VNSmallSet (O : ZFAlgebra.{u}) : Type (u + 1) :=
  { E : Set O.carrier // Small.{u} E }

private def vnPowLe (O : ZFAlgebra.{u}) (E F : VNSmallSet O) : Prop :=
  ∀ α ∈ E.1, ∃ β ∈ F.1, vnLe O α β

private theorem vnPowLe_refl (O : ZFAlgebra.{u}) (E : VNSmallSet O) : vnPowLe O E E :=
  fun α hα ↦ ⟨α, hα, Or.inr rfl⟩

private theorem vnPowLe_trans {O : ZFAlgebra.{u}} (hprog : O.IsProgressive)
    {E F G : VNSmallSet O} (h1 : vnPowLe O E F) (h2 : vnPowLe O F G) : vnPowLe O E G := by
  intro α hα
  obtain ⟨β, hβ, hαβ⟩ := h1 α hα
  obtain ⟨γ, hγ, hβγ⟩ := h2 β hβ
  exact ⟨γ, hγ, vnLe_trans hprog hαβ hβγ⟩

private def vnPowSetoid (O : ZFAlgebra.{u}) (hprog : O.IsProgressive) :
    Setoid (VNSmallSet O) where
  r E F := vnPowLe O E F ∧ vnPowLe O F E
  iseqv :=
    { refl := fun E ↦ ⟨vnPowLe_refl O E, vnPowLe_refl O E⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h1 h2 ↦
        ⟨vnPowLe_trans hprog h1.1 h2.1, vnPowLe_trans hprog h2.2 h1.2⟩ }

private abbrev VNPowPoset (O : ZFAlgebra.{u}) (hprog : O.IsProgressive) : Type (u + 1) :=
  Quotient (vnPowSetoid O hprog)

private noncomputable def vnPowZFAlgebra (O : ZFAlgebra.{u}) (hprog : O.IsProgressive) :
    ZFAlgebra.{u} where
  carrier := VNPowPoset O hprog
  partialOrder :=
    { le := Quotient.lift₂ (vnPowLe O) fun _ _ _ _ (h1 : vnPowLe O _ _ ∧ vnPowLe O _ _)
          (h2 : vnPowLe O _ _ ∧ vnPowLe O _ _) ↦
        propext ⟨fun h ↦ vnPowLe_trans hprog h1.2 (vnPowLe_trans hprog h h2.1),
          fun h ↦ vnPowLe_trans hprog h1.1 (vnPowLe_trans hprog h h2.2)⟩
      lt := Quotient.lift₂ (fun E F ↦ vnPowLe O E F ∧ ¬ vnPowLe O F E)
        fun _ _ _ _ (h1 : vnPowLe O _ _ ∧ vnPowLe O _ _)
          (h2 : vnPowLe O _ _ ∧ vnPowLe O _ _) ↦
        propext ⟨fun h ↦ ⟨vnPowLe_trans hprog h1.2 (vnPowLe_trans hprog h.1 h2.1),
            fun h' ↦ h.2 (vnPowLe_trans hprog h2.1 (vnPowLe_trans hprog h' h1.2))⟩,
          fun h ↦ ⟨vnPowLe_trans hprog h1.1 (vnPowLe_trans hprog h.1 h2.2),
            fun h' ↦ h.2 (vnPowLe_trans hprog h2.2 (vnPowLe_trans hprog h' h1.1))⟩⟩
      le_refl := Quotient.ind fun E ↦ vnPowLe_refl O E
      le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h1 h2 ↦
        vnPowLe_trans hprog h1 h2
      lt_iff_le_not_ge := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Iff.rfl
      le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h1 h2 ↦
        Quotient.sound ⟨h1, h2⟩ }
  sSupSmall A hA :=
    let U : Set O.carrier := ⋃ i : Shrink.{u} A,
      (Quotient.out ((equivShrink.{u} A).symm i).1).1
    have hU : Small.{u} U := by
      have : ∀ i : Shrink.{u} A, Small.{u} (Quotient.out ((equivShrink.{u} A).symm i).1).1 :=
        fun i ↦ (Quotient.out ((equivShrink.{u} A).symm i).1).2
      exact small_iUnion _
    Quotient.mk (vnPowSetoid O hprog) ⟨U, hU⟩
  isLUB_sSupSmall A hA := by
    constructor
    · intro x hxA
      rw [← Quotient.out_eq x]
      change vnPowLe O (Quotient.out x) _
      intro α hα
      refine ⟨α, ?_, Or.inr rfl⟩
      refine Set.mem_iUnion.2 ⟨equivShrink.{u} A ⟨x, hxA⟩, ?_⟩
      simpa using hα
    · intro y hy
      rw [← Quotient.out_eq y]
      change vnPowLe O _ (Quotient.out y)
      intro α hα
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hα
      have hxy : vnPowLe O (Quotient.out ((equivShrink.{u} A).symm i).1) (Quotient.out y) := by
        have h1 := hy ((equivShrink.{u} A).symm i).2
        rwa [← Quotient.out_eq ((equivShrink.{u} A).symm i).1, ← Quotient.out_eq y] at h1
      exact hxy α hi
  succ x :=
    let E := Quotient.out x
    let sE : O.carrier := O.sSupSmall ((fun α ↦ O.succ α) '' E.1) (@small_image.{u} _ _ _ E.1 E.2)
    Quotient.mk (vnPowSetoid O hprog) ⟨{sE}, inferInstance⟩

private theorem isProgressive_vnPowZFAlgebra (O : ZFAlgebra.{u}) (hprog : O.IsProgressive) :
    (vnPowZFAlgebra O hprog).IsProgressive := by
  intro (x : VNPowPoset O hprog)
  conv_lhs => rw [← Quotient.out_eq x]
  change vnPowLe O (Quotient.out x) _
  intro α hα
  refine ⟨_, Set.mem_singleton _, Or.inl ?_⟩
  exact ZFAlgebra.le_sSupSmall _ ⟨α, hα, rfl⟩

private noncomputable def vnPowProjection (O : ZFAlgebra.{u}) (hprog : O.IsProgressive) :
    ZFAlgebraHom (vnPowZFAlgebra O hprog) O :=
  let rFun : VNSmallSet O → O.carrier := fun E ↦
    O.sSupSmall ((fun α ↦ O.succ α) '' E.1) (@small_image.{u} _ _ _ E.1 E.2)
  have hrMono : ∀ {E F : VNSmallSet O}, vnPowLe O E F → rFun E ≤ rFun F := fun hEF ↦ by
    refine ZFAlgebra.sSupSmall_le _ ?_
    rintro _ ⟨α, hαE, rfl⟩
    obtain ⟨β, hβF, hαβ⟩ := hEF α hαE
    exact le_trans (succ_le_succ_of_vnLe hprog hαβ) (ZFAlgebra.le_sSupSmall _ ⟨β, hβF, rfl⟩)
  { toFun := fun (x : VNPowPoset O hprog) ↦ rFun (Quotient.out x)
    monotone' := fun (x y : (vnPowZFAlgebra O hprog).carrier) hxy ↦ by
      have hxy' : vnPowLe O (Quotient.out x) (Quotient.out y) := by
        have h1 : x ≤ y := hxy
        rwa [← Quotient.out_eq x, ← Quotient.out_eq y] at h1
      exact hrMono hxy'
    map_sSupSmall' := fun A hA ↦ by
      let U : Set O.carrier := ⋃ i : Shrink.{u} A,
        (Quotient.out ((equivShrink.{u} A).symm i).1).1
      have hU : Small.{u} U := by
        have : ∀ i : Shrink.{u} A, Small.{u} (Quotient.out ((equivShrink.{u} A).symm i).1).1 :=
          fun i ↦ (Quotient.out ((equivShrink.{u} A).symm i).1).2
        exact small_iUnion _
      have hout : (vnPowSetoid O hprog).r
          (Quotient.out (Quotient.mk (vnPowSetoid O hprog) ⟨U, hU⟩)) ⟨U, hU⟩ :=
        Quotient.exact (Quotient.out_eq _)
      have heq : rFun (Quotient.out (Quotient.mk (vnPowSetoid O hprog) ⟨U, hU⟩)) =
          rFun ⟨U, hU⟩ :=
        le_antisymm (hrMono hout.1) (hrMono hout.2)
      change rFun (Quotient.out (Quotient.mk (vnPowSetoid O hprog) ⟨U, hU⟩)) = _
      rw [heq]
      apply le_antisymm
      · refine ZFAlgebra.sSupSmall_le _ ?_
        rintro _ ⟨α, hαU, rfl⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hαU
        let x := ((equivShrink.{u} A).symm i).1
        refine le_trans ?_ (ZFAlgebra.le_sSupSmall _ ⟨x, ((equivShrink.{u} A).symm i).2, rfl⟩)
        exact ZFAlgebra.le_sSupSmall _ ⟨α, hi, rfl⟩
      · refine ZFAlgebra.sSupSmall_le _ ?_
        rintro _ ⟨x, hxA, rfl⟩
        refine ZFAlgebra.sSupSmall_le _ ?_
        rintro _ ⟨α, hαx, rfl⟩
        refine ZFAlgebra.le_sSupSmall _ ⟨α, ?_, rfl⟩
        refine Set.mem_iUnion.2 ⟨equivShrink.{u} A ⟨x, hxA⟩, ?_⟩
        simpa using hαx
    map_succ' := fun (x : VNPowPoset O hprog) ↦ by
      let E0 : VNSmallSet O := ⟨{rFun (Quotient.out x)}, inferInstance⟩
      have hout : (vnPowSetoid O hprog).r
          (Quotient.out (Quotient.mk (vnPowSetoid O hprog) E0)) E0 :=
        Quotient.exact (Quotient.out_eq _)
      have heq : rFun (Quotient.out (Quotient.mk (vnPowSetoid O hprog) E0)) = rFun E0 :=
        le_antisymm (hrMono hout.1) (hrMono hout.2)
      change rFun (Quotient.out (Quotient.mk (vnPowSetoid O hprog) E0)) =
        O.succ (rFun (Quotient.out x))
      rw [heq]
      dsimp only [rFun, E0]
      rw [ZFAlgebra.sSupSmall_congr _ inferInstance Set.image_singleton]
      exact ZFAlgebra.sSupSmall_singleton (O.succ (rFun (Quotient.out x))) }

/-- Proposition  (1): in an initial progressive ZF-algebra `O`,
`α < ⨆_{i ∈ I} β_i ↔ ∃ i ∈ I, α < β_i`. -/
theorem vnLt_sSupSmall_iff {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    {A : Set O.carrier} (hA : Small.{u} A) (α : O.carrier) :
    vnLt O α (O.sSupSmall A hA) ↔ ∃ β ∈ A, vnLt O α β := by
  constructor
  · intro hlt
    let P := vnPowZFAlgebra O hO.1
    have hP : P.IsProgressive := isProgressive_vnPowZFAlgebra O hO.1
    let r := vnPowProjection O hO.1
    obtain ⟨⟨i⟩, _⟩ := hO.2 P hP
    have hri : r.comp i = ZFAlgebraHom.id O := (hO.2 O hO.1).2.elim _ _
    have his : ∀ x : O.carrier,
        i (O.succ x) = Quotient.mk (vnPowSetoid O hO.1) ⟨{x}, inferInstance⟩ := by
      intro x
      have h1 : i (O.succ x) = P.succ (i x) := i.map_succ x
      have hrx : r (i x) = x := DFunLike.congr_fun hri x
      rw [h1]
      change Quotient.mk (vnPowSetoid O hO.1) ⟨{r (i x)}, inferInstance⟩ = _
      rw [hrx]
    have hle : i (O.succ α) ≤ i (O.sSupSmall A hA) := i.monotone hlt
    rw [his α, i.map_sSupSmall] at hle
    have hmem : vnPowLe O ⟨{α}, inferInstance⟩
        ⟨⋃ k : Shrink.{u} (i '' A),
          (Quotient.out ((equivShrink.{u} (i '' A)).symm k).1).1, _⟩ := hle
    obtain ⟨γ, hγU, hαγ⟩ := hmem α (Set.mem_singleton α)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hγU
    let y := ((equivShrink.{u} (i '' A)).symm k).1
    obtain ⟨β, hβA, hβy⟩ := ((equivShrink.{u} (i '' A)).symm k).2
    have hyx : y = i β := hβy.symm
    have hγβ : γ ∈ (Quotient.out (i β)).1 := by
      simpa [y, hyx] using hk
    have hβeq : r (i β) = β := DFunLike.congr_fun hri β
    have hγltβ : vnLt O γ β := by
      rw [← hβeq]
      exact ZFAlgebra.le_sSupSmall _ ⟨γ, hγβ, rfl⟩
    exact ⟨β, hβA, vnLt_of_vnLt_of_le (succ_le_succ_of_vnLe hO.1 hαγ) hγltβ⟩
  · rintro ⟨β, hβA, hlt⟩
    exact vnLt_of_vnLt_of_le hlt (ZFAlgebra.le_sSupSmall hA hβA)

/-- Proposition  (2): in an initial progressive ZF-algebra `O`,
`α < s β ↔ α ≤ β`. -/
theorem vnLt_succ_iff {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    (α β : O.carrier) : vnLt O α (O.succ β) ↔ vnLe O α β := by
  constructor
  · intro hlt
    let P := vnPowZFAlgebra O hO.1
    have hP : P.IsProgressive := isProgressive_vnPowZFAlgebra O hO.1
    let r := vnPowProjection O hO.1
    obtain ⟨⟨i⟩, _⟩ := hO.2 P hP
    have hri : r.comp i = ZFAlgebraHom.id O := (hO.2 O hO.1).2.elim _ _
    have his : ∀ x : O.carrier,
        i (O.succ x) = Quotient.mk (vnPowSetoid O hO.1) ⟨{x}, inferInstance⟩ := by
      intro x
      have h1 : i (O.succ x) = P.succ (i x) := i.map_succ x
      have hrx : r (i x) = x := DFunLike.congr_fun hri x
      rw [h1]
      change Quotient.mk (vnPowSetoid O hO.1) ⟨{r (i x)}, inferInstance⟩ = _
      rw [hrx]
    have hle : i (O.succ α) ≤ i (O.succ β) := i.monotone hlt
    rw [his α, his β] at hle
    have hmem : vnPowLe O ⟨{α}, inferInstance⟩ ⟨{β}, inferInstance⟩ := hle
    obtain ⟨γ, hγ, hαγ⟩ := hmem α (Set.mem_singleton α)
    rw [Set.mem_singleton_iff] at hγ
    rwa [← hγ]
  · intro hle
    exact succ_le_succ_of_vnLe hO.1 hle

/-- Induction principle `(\ref{indforO})` on an initial progressive ZF-algebra `O`. -/
theorem vn_induction {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    {φ : O.carrier → Prop}
    (hsucc : ∀ α, φ α → φ (O.succ α))
    (hsup : ∀ (A : Set O.carrier) (hA : Small.{u} A), (∀ α ∈ A, φ α) → φ (O.sSupSmall A hA))
    (α : O.carrier) : φ α := by
  let S : ZFAlgebra.{u} :=
    { carrier := { x : O.carrier // φ x }
      partialOrder := inferInstance
      sSupSmall := fun A hA ↦
        have himg : Small.{u} (Subtype.val '' A) := @small_image.{u} _ _ Subtype.val A hA
        ⟨O.sSupSmall (Subtype.val '' A) himg,
          hsup (Subtype.val '' A) himg (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
      isLUB_sSupSmall := fun A hA ↦ by
        constructor
        · intro x hxA
          exact ZFAlgebra.le_sSupSmall _ ⟨x, hxA, rfl⟩
        · intro y hy
          refine ZFAlgebra.sSupSmall_le _ ?_
          rintro _ ⟨x, hxA, rfl⟩
          exact hy hxA
      succ := fun x ↦ ⟨O.succ x.1, hsucc x.1 x.2⟩ }
  have hS : S.IsProgressive := fun x ↦ hO.1 x.1
  obtain ⟨⟨j⟩, _⟩ := hO.2 S hS
  let inc : ZFAlgebraHom S O :=
    { toFun := Subtype.val
      monotone' := fun _ _ h ↦ h
      map_sSupSmall' := fun _ _ ↦ rfl
      map_succ' := fun _ ↦ rfl }
  have hcomp : inc.comp j = ZFAlgebraHom.id O := (hO.2 O hO.1).2.elim _ _
  have heq : (j α).1 = α := DFunLike.congr_fun hcomp α
  rw [← heq]
  exact (j α).2

/-- Lemma  (i): `<`-induction on an initial progressive
ZF-algebra `O`. -/
theorem vn_lt_induction {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    {ψ : O.carrier → Prop} (h : ∀ α, (∀ β, vnLt O β α → ψ β) → ψ α) (α : O.carrier) :
    ψ α := by
  suffices ∀ β, vnLt O β α → ψ β from h α this
  refine vn_induction hO (φ := fun x ↦ ∀ β, vnLt O β x → ψ β)
    (fun γ ih β hβ ↦ ?_) (fun A hA ih β hβ ↦ ?_) α
  · rcases (vnLt_succ_iff hO β γ).1 hβ with hlt | rfl
    · exact ih β hlt
    · exact h β ih
  · obtain ⟨γ, hγA, hβγ⟩ := (vnLt_sSupSmall_iff hO hA β).1 hβ
    exact ih γ hγA β hβγ

/-- Lemma  (ii): `⇓ α` is `u`-small for every `α` in an initial
progressive ZF-algebra `O`. -/
theorem small_vnAncestors {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    (α : O.carrier) : Small.{u} (vnAncestors O α) := by
  refine vn_induction hO (φ := fun x ↦ Small.{u} (vnAncestors O x))
    (fun β ih ↦ ?_) (fun A hA ih ↦ ?_) α
  · have heq : vnAncestors O (O.succ β) = insert β (vnAncestors O β) := by
      ext γ
      simp [vnAncestors, vnLt_succ_iff hO, vnLe, or_comm]
    rw [heq]
    exact @small_insert.{u} _ β _ ih
  · have heq : vnAncestors O (O.sSupSmall A hA) = ⋃ x : A, vnAncestors O x.1 := by
      ext γ
      simp [vnAncestors, vnLt_sSupSmall_iff hO hA]
    rw [heq]
    have : ∀ x : A, Small.{u} (vnAncestors O x.1) := fun x ↦ ih x.1 x.2
    exact small_iUnion _

/-- Lemma  (iii): `α = ⨆_{β ∈ ⇓ α} s β` in an initial progressive
ZF-algebra `O`. -/
theorem eq_sSupSmall_succ_vnAncestors {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    (α : O.carrier) :
    α = O.sSupSmall ((fun β ↦ O.succ β) '' vnAncestors O α)
      (@small_image.{u} _ _ _ (vnAncestors O α) (small_vnAncestors hO α)) := by
  refine vn_induction hO (φ := fun x ↦
      x = O.sSupSmall ((fun β ↦ O.succ β) '' vnAncestors O x)
        (@small_image.{u} _ _ _ (vnAncestors O x) (small_vnAncestors hO x)))
    (fun β ih ↦ ?_) (fun A hA ih ↦ ?_) α
  · have heq : (fun γ ↦ O.succ γ) '' vnAncestors O (O.succ β) =
        insert (O.succ β) ((fun γ ↦ O.succ γ) '' vnAncestors O β) := by
      have hanc : vnAncestors O (O.succ β) = insert β (vnAncestors O β) := by
        ext γ
        simp [vnAncestors, vnLt_succ_iff hO, vnLe, or_comm]
      rw [hanc, Set.image_insert_eq]
    have hsm : Small.{u} ((fun γ ↦ O.succ γ) '' vnAncestors O β) :=
      @small_image.{u} _ _ _ (vnAncestors O β) (small_vnAncestors hO β)
    rw [ZFAlgebra.sSupSmall_congr _ (small_insert (O.succ β) _) heq]
    rw [ZFAlgebra.sSupSmall_insert _ hsm, ← ih]
    apply le_antisymm
    · exact ZFAlgebra.le_sSupSmall _ (by simp)
    · refine ZFAlgebra.sSupSmall_le _ ?_
      rintro y (rfl | hy)
      · exact le_rfl
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hO.1 _
  · apply le_antisymm
    · refine ZFAlgebra.sSupSmall_le hA fun β hβA ↦ ?_
      conv_lhs => rw [ih β hβA]
      refine ZFAlgebra.sSupSmall_mono _ _ ?_
      rintro _ ⟨γ, hγβ, rfl⟩
      refine ⟨γ, ?_, rfl⟩
      change vnLt O γ (O.sSupSmall A hA)
      exact (vnLt_sSupSmall_iff hO hA γ).2 ⟨β, hβA, hγβ⟩
    · refine ZFAlgebra.sSupSmall_le _ ?_
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨β, hβA, hγβ⟩ := (vnLt_sSupSmall_iff hO hA γ).1 hγ
      exact le_trans hγβ (ZFAlgebra.le_sSupSmall hA hβA)

/-- Lemma  (iv): extensionality `⇓ α = ⇓ β → α = β` in an initial
progressive ZF-algebra `O`. -/
theorem vn_ext {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    {α β : O.carrier} (h : vnAncestors O α = vnAncestors O β) : α = β := by
  rw [eq_sSupSmall_succ_vnAncestors hO α, eq_sSupSmall_succ_vnAncestors hO β]
  exact ZFAlgebra.sSupSmall_congr _ _ (congrArg _ h)

/-- Supremum operation `sup A := ⨆_{α ∈ A} s α` on an initial progressive ZF-algebra `O`
(Theorem ). -/
noncomputable def vnSup {O : ZFAlgebra.{u}} {A : Set O.carrier} (hA : Small.{u} A) : O.carrier :=
  O.sSupSmall ((fun α ↦ O.succ α) '' A) (@small_image.{u} _ _ _ A hA)

/-- Theorem  (Ancestors law):
`⇓ (sup A) = A ∪ ⋃ α ∈ A, ⇓ α` in an initial progressive ZF-algebra `O`. -/
theorem vnAncestors_vnSup {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    {A : Set O.carrier} (hA : Small.{u} A) :
    vnAncestors O (vnSup hA) = A ∪ ⋃ α ∈ A, vnAncestors O α := by
  ext β
  unfold vnSup
  simp only [vnAncestors, Set.mem_ofPred_eq, vnLt_sSupSmall_iff hO (@small_image.{u} _ _ _ A hA),
    Set.mem_image, exists_exists_and_eq_and, vnLt_succ_iff hO, vnLe, Set.mem_union,
    Set.mem_iUnion]
  constructor
  · rintro ⟨α, hαA, hlt | rfl⟩
    · exact Or.inr ⟨α, hαA, hlt⟩
    · exact Or.inl hαA
  · rintro (hβA | ⟨α, hαA, hlt⟩)
    · exact ⟨β, hβA, Or.inr rfl⟩
    · exact ⟨α, hαA, Or.inl hlt⟩

/-- Theorem  (Induction law): an initial progressive ZF-algebra `O`
satisfies the constructive ordinal induction principle for `vnSup`. -/
theorem vn_sup_induction {O : ZFAlgebra.{u}} (hO : IsInitialProgressiveZFAlgebra O)
    {φ : O.carrier → Prop}
    (h : ∀ (A : Set O.carrier) (hA : Small.{u} A), (∀ α ∈ A, φ α) → φ (vnSup hA))
    (α : O.carrier) : φ α := by
  refine vn_lt_induction hO (fun β ih ↦ ?_) α
  have hβ : β = vnSup (small_vnAncestors hO β) := eq_sSupSmall_succ_vnAncestors hO β
  rw [hβ]
  exact h (vnAncestors O β) (small_vnAncestors hO β) ih

end Papers.arxiv_2607_25460

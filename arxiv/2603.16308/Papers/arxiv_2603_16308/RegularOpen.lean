module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Heyting.Regular
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Sets.Opens

import Mathlib.Topology.Basic

/-!
# Regular Open Sets and Their Boolean Algebra

Formalizes the topological foundations of Section 2 (General setup) of Adam Trybus,
*"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`):

* `IsRegularOpen`: Definition at `main.tex:162`, characterizing `S = interior (closure S)`.
* `RegularOpen`: The type `RO(X)` of regular open subsets of a topological space `X`.
* `RegularOpen.instBooleanAlgebra`: Proposition at `main.tex:166`, equipping `RO(X)` with the
  Boolean algebra structure `1 = X`, `0 = ∅`, `a ⊓ b = a ∩ b`,
  `a ⊔ b = interior (closure (a ∪ b))`, and `aᶜ = interior (X \ a)`.
* `RegularOpen.equivHeytingRegular`: Order isomorphism between `RegularOpen X` and Mathlib's
  `Heyting.Regular (TopologicalSpace.Opens X)`.
* `RegularOpen.mapHomeomorph`: Order/Boolean-algebra transport along homeomorphisms.
-/

public section

namespace Papers.arxiv_2603_16308

open TopologicalSpace Set

section IsRegularOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset `S` of a topological space `X` is regular open if `S = interior (closure S)`
(Definition at `main.tex:162`). -/
def IsRegularOpen (S : Set X) : Prop :=
  S = interior (closure S)

/-- Characterization of `IsRegularOpen`. -/
theorem isRegularOpen_iff {S : Set X} : IsRegularOpen S ↔ S = interior (closure S) := by
  rfl

/-- Every regular open set is open. -/
theorem IsRegularOpen.isOpen {S : Set X} (hS : IsRegularOpen S) : IsOpen S := by
  rw [hS]
  exact isOpen_interior

/-- The empty set is regular open. -/
theorem isRegularOpen_empty : IsRegularOpen (∅ : Set X) := by
  simp [IsRegularOpen]

/-- The whole space is regular open. -/
theorem isRegularOpen_univ : IsRegularOpen (Set.univ : Set X) := by
  simp [IsRegularOpen]

/-- The intersection of two regular open sets is regular open. -/
theorem IsRegularOpen.inter {S T : Set X} (hS : IsRegularOpen S) (hT : IsRegularOpen T) :
    IsRegularOpen (S ∩ T) := by
  have hopen : IsOpen (S ∩ T) := hS.isOpen.inter hT.isOpen
  refine le_antisymm (interior_maximal subset_closure hopen) ?_
  intro x hx
  have hx' : x ∈ interior (closure S ∩ closure T) :=
    interior_mono (closure_inter_subset_inter_closure S T) hx
  rw [interior_inter] at hx'
  exact ⟨hS.symm ▸ hx'.1, hT.symm ▸ hx'.2⟩

/-- The interior of the closure of any subset is regular open. -/
theorem isRegularOpen_interior_closure (S : Set X) : IsRegularOpen (interior (closure S)) := by
  refine le_antisymm (interior_maximal subset_closure isOpen_interior) ?_
  exact interior_mono (closure_minimal interior_subset isClosed_closure)

/-- The interior of the complement of an open set is regular open. -/
theorem isRegularOpen_interior_compl {S : Set X} (hS : IsOpen S) :
    IsRegularOpen (interior Sᶜ) := by
  refine le_antisymm (interior_maximal subset_closure isOpen_interior) ?_
  exact interior_mono (closure_minimal interior_subset hS.isClosed_compl)

/-- In `Opens X`, the double Heyting complement `Uᶜᶜ` has carrier `interior (closure U)`. -/
theorem opens_coe_compl_compl (U : Opens X) :
    ((Uᶜᶜ : Opens X) : Set X) = interior (closure (U : Set X)) := by
  rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl,
    ← closure_eq_compl_interior_compl]

end IsRegularOpen

/-- The type `RO(X)` of regular open subsets of a topological space `X`
(Proposition at `main.tex:166`). -/
@[ext]
structure RegularOpen (X : Type*) [TopologicalSpace X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Proof that `carrier` is regular open. -/
  isRegularOpen' : IsRegularOpen carrier

namespace RegularOpen

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

instance instSetLike : SetLike (RegularOpen X) X where
  coe := RegularOpen.carrier
  coe_injective := fun _ _ h => RegularOpen.ext h

/-- The underlying set of a `RegularOpen` is regular open. -/
theorem isRegularOpen (a : RegularOpen X) : IsRegularOpen (a : Set X) :=
  a.isRegularOpen'

/-- The underlying set of a `RegularOpen` is open. -/
theorem isOpen (a : RegularOpen X) : IsOpen (a : Set X) :=
  a.isRegularOpen.isOpen

@[simp]
theorem coe_mk {S : Set X} (hS : IsRegularOpen S) : ((⟨S, hS⟩ : RegularOpen X) : Set X) = S := by
  rfl

/-- View a `RegularOpen` set as an element of `TopologicalSpace.Opens X`. -/
def toOpens (a : RegularOpen X) : Opens X :=
  ⟨a.carrier, a.isOpen⟩

@[simp]
theorem coe_toOpens (a : RegularOpen X) : ((a.toOpens : Opens X) : Set X) = (a : Set X) := by
  rfl

/-- View a `RegularOpen` set as a Heyting-regular open set in `Heyting.Regular (Opens X)`. -/
def toHeytingRegular (a : RegularOpen X) : Heyting.Regular (Opens X) :=
  ⟨a.toOpens, by
    change a.toOpensᶜᶜ = a.toOpens
    apply Opens.ext
    rw [opens_coe_compl_compl]
    exact a.isRegularOpen.symm⟩

/-- View a Heyting-regular open set as a `RegularOpen` set. -/
def ofHeytingRegular (u : Heyting.Regular (Opens X)) : RegularOpen X :=
  ⟨((u : Opens X) : Set X), by
    change ((u : Opens X) : Set X) = interior (closure ((u : Opens X) : Set X))
    rw [← opens_coe_compl_compl]
    exact congrArg SetLike.coe u.prop.eq.symm⟩

theorem toHeytingRegular_injective :
    Function.Injective (toHeytingRegular : RegularOpen X → Heyting.Regular (Opens X)) := by
  intro a b h
  apply SetLike.coe_injective
  have h' : (toHeytingRegular a : Opens X) = (toHeytingRegular b : Opens X) :=
    congrArg Subtype.val h
  exact congrArg (fun u : Opens X => (u : Set X)) h'

/-- Proposition (`main.tex:166`): The regular open subsets of `X` form a Boolean algebra `RO(X)`
with `1 = X`, `0 = ∅`, `a ⊓ b = a ∩ b`, `a ⊔ b = interior (closure (a ∪ b))`, and
`aᶜ = interior (X \ a)`. -/
instance instBooleanAlgebra : BooleanAlgebra (RegularOpen X) where
  le a b := (a : Set X) ⊆ (b : Set X)
  le_refl _ := Subset.rfl
  le_trans _ _ _ h1 h2 := Subset.trans h1 h2
  le_antisymm _ _ h1 h2 := SetLike.coe_injective (Subset.antisymm h1 h2)
  top := ⟨Set.univ, isRegularOpen_univ⟩
  bot := ⟨∅, isRegularOpen_empty⟩
  inf a b := ⟨(a : Set X) ∩ b, a.isRegularOpen.inter b.isRegularOpen⟩
  sup a b := ⟨interior (closure ((a : Set X) ∪ b)), isRegularOpen_interior_closure _⟩
  compl a := ⟨interior (Set.univ \ (a : Set X)), by
    simpa only [← Set.compl_eq_univ_sdiff] using isRegularOpen_interior_compl a.isOpen⟩
  sdiff a b := ⟨(a : Set X) ∩ interior (Set.univ \ (b : Set X)),
    a.isRegularOpen.inter (by
      simpa only [← Set.compl_eq_univ_sdiff] using isRegularOpen_interior_compl b.isOpen)⟩
  himp a b := ⟨interior (closure (interior (Set.univ \ (a : Set X)) ∪ (b : Set X))),
    isRegularOpen_interior_closure _⟩
  le_sup_left a b := by
    change (a : Set X) ⊆ interior (closure ((a : Set X) ∪ b))
    exact interior_maximal (Subset.trans subset_union_left subset_closure) a.isOpen
  le_sup_right a b := by
    change (b : Set X) ⊆ interior (closure ((a : Set X) ∪ b))
    exact interior_maximal (Subset.trans subset_union_right subset_closure) b.isOpen
  sup_le a b c ha hb := by
    change interior (closure ((a : Set X) ∪ b)) ⊆ (c : Set X)
    rw [c.isRegularOpen]
    exact interior_mono (closure_mono (union_subset ha hb))
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ ha hb := subset_inter ha hb
  le_sup_inf a b c := by
    change interior (closure ((a : Set X) ∪ b)) ∩ interior (closure ((a : Set X) ∪ c)) ⊆
      interior (closure ((a : Set X) ∪ ((b : Set X) ∩ c)))
    refine interior_maximal ?_ (isOpen_interior.inter isOpen_interior)
    intro x ⟨hxb, hxc⟩
    rw [mem_closure_iff]
    intro U hU hxU
    let V : Set X := U ∩ interior (closure ((a : Set X) ∪ b)) ∩ interior (closure ((a : Set X) ∪ c))
    have hVopen : IsOpen V := (hU.inter isOpen_interior).inter isOpen_interior
    have hxV : x ∈ V := ⟨⟨hxU, hxb⟩, hxc⟩
    by_cases hVA : (V ∩ (a : Set X)).Nonempty
    · obtain ⟨y, hyV, hyA⟩ := hVA
      exact ⟨y, hyV.1.1, Or.inl hyA⟩
    · have hVdisjA : ∀ y ∈ V, y ∉ (a : Set X) := fun y hyV hyA => hVA ⟨y, hyV, hyA⟩
      obtain ⟨y, hyV, hyAB⟩ := mem_closure_iff.mp (interior_subset hxb) V hVopen hxV
      have hyB : y ∈ (b : Set X) := hyAB.elim (fun hyA => (hVdisjA y hyV hyA).elim) id
      obtain ⟨z, ⟨hzV, hzB⟩, hzAC⟩ :=
        mem_closure_iff.mp (interior_subset hyV.2) (V ∩ b) (hVopen.inter b.isOpen) ⟨hyV, hyB⟩
      have hzC : z ∈ (c : Set X) := hzAC.elim (fun hzA => (hVdisjA z hzV hzA).elim) id
      exact ⟨z, hzV.1.1, Or.inr ⟨hzB, hzC⟩⟩
  le_top _ := subset_univ _
  bot_le _ := empty_subset _
  inf_compl_le_bot a := by
    intro x hx
    exact (interior_subset hx.2).2 hx.1
  top_le_sup_compl a := by
    change Set.univ ⊆ interior (closure ((a : Set X) ∪ interior (Set.univ \ (a : Set X))))
    intro x _
    have hcl : closure ((a : Set X) ∪ interior (Set.univ \ (a : Set X))) = Set.univ := by
      ext y
      simp only [mem_univ, iff_true, closure_union, mem_union]
      by_cases hy : y ∈ closure (a : Set X)
      · exact Or.inl hy
      · right
        apply subset_closure
        rw [← Set.compl_eq_univ_sdiff, interior_compl]
        exact hy
    rw [hcl, interior_univ]
    trivial
  sdiff_eq _ _ := rfl
  himp_eq a b := by
    apply SetLike.coe_injective
    change interior (closure (interior (Set.univ \ (a : Set X)) ∪ (b : Set X))) =
      interior (closure ((b : Set X) ∪ interior (Set.univ \ (a : Set X))))
    rw [union_comm]

instance instInhabited : Inhabited (RegularOpen X) :=
  ⟨⊥⟩

/-- Order isomorphism between `RegularOpen X` and `Heyting.Regular (Opens X)`. -/
def equivHeytingRegular : RegularOpen X ≃o Heyting.Regular (Opens X) where
  toFun := toHeytingRegular
  invFun := ofHeytingRegular
  left_inv a := by ext; rfl
  right_inv u := by apply Heyting.Regular.coe_injective; apply Opens.ext; rfl
  map_rel_iff' := Iff.rfl

@[simp, norm_cast]
theorem coe_top : ((⊤ : RegularOpen X) : Set X) = Set.univ := by
  rfl

@[simp, norm_cast]
theorem coe_bot : ((⊥ : RegularOpen X) : Set X) = ∅ := by
  rfl

@[simp, norm_cast]
theorem coe_inf (a b : RegularOpen X) : ((a ⊓ b : RegularOpen X) : Set X) = (a : Set X) ∩ b := by
  rfl

@[simp, norm_cast]
theorem coe_sup (a b : RegularOpen X) :
    ((a ⊔ b : RegularOpen X) : Set X) = interior (closure ((a : Set X) ∪ b)) := by
  rfl

@[simp, norm_cast]
theorem coe_compl (a : RegularOpen X) :
    ((aᶜ : RegularOpen X) : Set X) = interior (Set.univ \ (a : Set X)) := by
  rfl

theorem coe_compl_eq_interior_compl (a : RegularOpen X) :
    ((aᶜ : RegularOpen X) : Set X) = interior (a : Set X)ᶜ := by
  rw [coe_compl, Set.compl_eq_univ_sdiff]

theorem le_iff_subset (a b : RegularOpen X) :
    a ≤ b ↔ (a : Set X) ⊆ (b : Set X) :=
  Iff.rfl

/-- A regular open set is non-bottom if and only if its carrier is nonempty. -/
theorem ne_bot_iff_nonempty (a : RegularOpen X) : a ≠ ⊥ ↔ (a : Set X).Nonempty := by
  rw [ne_eq, ← SetLike.coe_set_eq, coe_bot, Set.nonempty_iff_ne_empty]

/-- The carrier of a finite infimum of regular open sets is the intersection of their carriers. -/
theorem coe_finset_inf {ι : Type*} (s : Finset ι) (f : ι → RegularOpen X) :
    ((s.inf f : RegularOpen X) : Set X) = ⋂ i ∈ s, (f i : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, coe_top]
    simp
  | insert i s hi ih =>
    rw [Finset.inf_insert, coe_inf, ih]
    simp

/-- Regularization operator mapping any subset to the regular open set `interior (closure S)`. -/
def regularize (S : Set X) : RegularOpen X :=
  ⟨interior (closure S), isRegularOpen_interior_closure S⟩

/-- Transport a regular open set forward along a homeomorphism `e : X ≃ₜ Y`. -/
def mapHomeomorph (e : X ≃ₜ Y) (a : RegularOpen X) : RegularOpen Y :=
  ⟨e '' (a : Set X), by
    change e '' (a : Set X) = interior (closure (e '' (a : Set X)))
    rw [← e.image_closure, ← e.image_interior, ← a.isRegularOpen]⟩

@[simp]
theorem coe_mapHomeomorph (e : X ≃ₜ Y) (a : RegularOpen X) :
    ((mapHomeomorph e a : RegularOpen Y) : Set Y) = e '' (a : Set X) := by
  rfl

/-- Homeomorphisms induce order embeddings on `RegularOpen`. -/
theorem mapHomeomorph_le_iff (e : X ≃ₜ Y) (a b : RegularOpen X) :
    mapHomeomorph e a ≤ mapHomeomorph e b ↔ a ≤ b := by
  rw [le_iff_subset, le_iff_subset, coe_mapHomeomorph, coe_mapHomeomorph]
  exact Set.image_subset_image_iff e.injective

/-- `mapHomeomorph` commutes with Boolean complement. -/
theorem mapHomeomorph_compl (e : X ≃ₜ Y) (a : RegularOpen X) :
    mapHomeomorph e aᶜ = (mapHomeomorph e a)ᶜ := by
  apply SetLike.coe_injective
  rw [coe_mapHomeomorph, coe_compl_eq_interior_compl, coe_compl_eq_interior_compl,
    coe_mapHomeomorph, ← e.image_compl, e.image_interior]

/-- `mapHomeomorph` commutes with Boolean intersection. -/
theorem mapHomeomorph_inf (e : X ≃ₜ Y) (a b : RegularOpen X) :
    mapHomeomorph e (a ⊓ b) = mapHomeomorph e a ⊓ mapHomeomorph e b := by
  apply SetLike.coe_injective
  rw [coe_mapHomeomorph, coe_inf, coe_inf, coe_mapHomeomorph, coe_mapHomeomorph,
    Set.image_inter e.injective]

/-- `mapHomeomorph` commutes with Boolean join. -/
theorem mapHomeomorph_sup (e : X ≃ₜ Y) (a b : RegularOpen X) :
    mapHomeomorph e (a ⊔ b) = mapHomeomorph e a ⊔ mapHomeomorph e b := by
  apply SetLike.coe_injective
  rw [coe_mapHomeomorph, coe_sup, coe_sup, coe_mapHomeomorph, coe_mapHomeomorph,
    ← Set.image_union, e.image_interior, e.image_closure]

/-- `mapHomeomorph` preserves `⊥`. -/
theorem mapHomeomorph_bot (e : X ≃ₜ Y) : mapHomeomorph e ⊥ = ⊥ := by
  apply SetLike.coe_injective
  simp

/-- `mapHomeomorph` preserves `⊤`. -/
theorem mapHomeomorph_top (e : X ≃ₜ Y) : mapHomeomorph e ⊤ = ⊤ := by
  apply SetLike.coe_injective
  rw [coe_mapHomeomorph, coe_top, coe_top, Set.image_univ, e.surjective.range_eq]

/-- `mapHomeomorph` respects composition. -/
theorem mapHomeomorph_comp {Z : Type*} [TopologicalSpace Z]
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) (a : RegularOpen X) :
    mapHomeomorph (e₁.trans e₂) a = mapHomeomorph e₂ (mapHomeomorph e₁ a) := by
  apply SetLike.coe_injective
  rw [coe_mapHomeomorph, coe_mapHomeomorph, coe_mapHomeomorph]
  exact Set.image_comp (⇑e₂) (⇑e₁) (a : Set X)

/-- `mapHomeomorph` along `Homeomorph.refl` is the identity. -/
theorem mapHomeomorph_refl (a : RegularOpen X) :
    mapHomeomorph (Homeomorph.refl X) a = a := by
  apply SetLike.coe_injective
  simp

end RegularOpen

end Papers.arxiv_2603_16308

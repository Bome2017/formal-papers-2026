module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark V. Lawson, "Some étale groupoids as
   groupoids of fractions", arXiv:2609.34813, https://arxiv.org/abs/2609.34813. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.CategoryTheory.Basic

/-!
# Étale Categories, Local Bisections, and Open Multiplication

This module formalizes the foundational Section 3 results on étale topological categories from
Mark V. Lawson's *"Some étale groupoids as groupoids of fractions"* (`arXiv:2609.34813`,
`PMA.tex` lines 400–470) under standard Lean axioms, building directly on the total-arrow
topological and étale category classes `CategoryTheory.IsTopologicalCategory` and
`CategoryTheory.IsEtaleCategory` from `PaperLib.Topology.CategoryTheory.Basic`.

In the total-arrow model `Quiver.Total C`, an arrow `a : Quiver.Total C` has domain `a.left` and
range `a.right`, and composition `a.comp b h` (when `a.right = b.left`) proceeds left to right.
Objects are identified with the set `identitiesSet C` of identity arrows `⟨x, x, 𝟙 x⟩`.

## Main declarations

- `identitiesSet`, `mulTotalSet`, `totalCompMap`: the set of identity arrows, pointwise product
  `AB` of subsets of `Quiver.Total C`, and the composition map on composable pairs.
- `IsDomainInjective`, `IsRangeInjective`, `IsLocalBisection`, `IsOpenLocalBisection`,
  `openLocalBisections`: `d`-injective subsets, `r`-injective subsets, local bisections, and the
  family `\beta` of open local bisections.
- `isTopologicalBasis_open_isDomainInjective`, `isTopologicalBasis_open_isRangeInjective`: open
  `d`-injective (respectively `r`-injective) subsets form a base for the topology when `d`
  (respectively `r`) is a local homeomorphism.
- `IsDomainInjective.mul`, `IsRangeInjective.mul`, `IsLocalBisection.mul`: algebraic closure of
  `d`-injective, `r`-injective, and local bisection subsets under `mulTotalSet`.
- `isOpenMap_totalCompMap_of_isLocalHomeomorph_source`, `isOpenMap_totalCompMap`: openness of the
  partial multiplication map `totalCompMap C`.
- `IsOpenLocalBisection.mul`, `isTopologicalBasis_openLocalBisections`, `isOpen_identitiesSet`:
  in an étale topological category, open local bisections are closed under multiplication and form
  a topological basis, and the set of identities is open.

## Source correspondence

- `PMA.tex` lines 102–109, 412–414: `identitiesSet`, `mulTotalSet`, `IsDomainInjective`,
  `IsRangeInjective`, `IsLocalBisection`, `IsOpenLocalBisection`, `openLocalBisections`.
- `lem:base-base` (`PMA.tex` lines 421–423) and dual (line 431):
  `isTopologicalBasis_open_isDomainInjective`, `isTopologicalBasis_open_isRangeInjective`.
- `lem:local-sections` (`PMA.tex` lines 435–436) and dual:
  `IsDomainInjective.mul`, `IsRangeInjective.mul`, `IsLocalBisection.mul`.
- `prop:open-multiplication` (`PMA.tex` lines 450–452):
  `totalCompMap`, `isOpenMap_totalCompMap`.
- `cor:mary` (`PMA.tex` lines 463–470):
  `IsOpenLocalBisection.mul`, `isTopologicalBasis_openLocalBisections`, `isOpen_identitiesSet`.

## Formalization Notes

None in the theorem statements. In the proof text of `lem:local-sections` (`PMA.tex` lines
440–442), the source momentarily swaps left-to-right and right-to-left domain identities (writing
`\mathbf{d}(ab) = \mathbf{d}(b)` instead of `\mathbf{d}(ab) = \mathbf{d}(a)` and `b = c`
instead of `b = d`); the statement itself is true and proved directly under left-to-right
composition by first deducing `a = c` and then `b = d`.
-/

@[expose] public section

namespace Papers.arxiv_2609_34813

open CategoryTheory Topology

section IdentitiesAndMul

/-- The set of identity arrows inside the total-arrow space `Quiver.Total C`, consisting of all
triples `⟨x, x, 𝟙 x⟩` for objects `x : C`. -/
def identitiesSet (C : Type*) [Category C] : Set (Quiver.Total C) :=
  Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)

/-- Definitional unfolding of `identitiesSet`. -/
theorem identitiesSet_def (C : Type*) [Category C] :
    identitiesSet C = Set.range fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C) :=
  rfl

/-- Membership in `identitiesSet C` holds if and only if an arrow is `⟨x, x, 𝟙 x⟩` for some
object `x`. -/
@[simp, grind =]
theorem mem_identitiesSet {C : Type*} [Category C] (a : Quiver.Total C) :
    a ∈ identitiesSet C ↔ ∃ x : C, a = ⟨x, x, 𝟙 x⟩ :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- Set-comprehension description of `identitiesSet C`. -/
theorem identitiesSet_eq_setOf (C : Type*) [Category C] :
    identitiesSet C = {a : Quiver.Total C | ∃ x : C, a = ⟨x, x, 𝟙 x⟩} := by
  ext a
  exact mem_identitiesSet a

variable {C : Type*} [Category C]

/-- Every identity arrow `⟨x, x, 𝟙 x⟩` belongs to `identitiesSet C`. -/
theorem unit_mem_identitiesSet (x : C) :
    (⟨x, x, 𝟙 x⟩ : Quiver.Total C) ∈ identitiesSet C :=
  ⟨x, rfl⟩

/-- The pointwise product `AB` of two subsets `A, B ⊆ Quiver.Total C`, consisting of all
composites `a.comp b h` with `a ∈ A`, `b ∈ B`, and `a.right = b.left`. -/
def mulTotalSet (A B : Set (Quiver.Total C)) : Set (Quiver.Total C) :=
  {c | ∃ a ∈ A, ∃ b ∈ B, ∃ h : a.right = b.left, a.comp b h = c}

/-- Definitional unfolding of `mulTotalSet`. -/
theorem mulTotalSet_def (A B : Set (Quiver.Total C)) :
    mulTotalSet A B = {c | ∃ a ∈ A, ∃ b ∈ B, ∃ h : a.right = b.left, a.comp b h = c} :=
  rfl

/-- Membership criterion for the subset product `mulTotalSet A B`. -/
@[simp, grind =]
theorem mem_mulTotalSet (A B : Set (Quiver.Total C)) (c : Quiver.Total C) :
    c ∈ mulTotalSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ h : a.right = b.left, a.comp b h = c :=
  Iff.rfl

/-- A composite of arrows in `A` and `B` belongs to `mulTotalSet A B`. -/
theorem comp_mem_mulTotalSet {A B : Set (Quiver.Total C)} {a b : Quiver.Total C}
    (ha : a ∈ A) (hb : b ∈ B) (h : a.right = b.left) :
    a.comp b h ∈ mulTotalSet A B :=
  ⟨a, ha, b, hb, h, rfl⟩

/-- Subset product is monotone in both arguments. -/
theorem mulTotalSet_mono {A A' B B' : Set (Quiver.Total C)} (hA : A ⊆ A') (hB : B ⊆ B') :
    mulTotalSet A B ⊆ mulTotalSet A' B' := by
  rintro c ⟨a, ha, b, hb, h, rfl⟩
  exact ⟨a, hA ha, b, hB hb, h, rfl⟩

/-- Multiplying on the left by `∅` yields `∅`. -/
@[simp]
theorem mulTotalSet_empty_left (B : Set (Quiver.Total C)) :
    mulTotalSet (∅ : Set (Quiver.Total C)) B = ∅ := by
  ext c
  simp

/-- Multiplying on the right by `∅` yields `∅`. -/
@[simp]
theorem mulTotalSet_empty_right (A : Set (Quiver.Total C)) :
    mulTotalSet A (∅ : Set (Quiver.Total C)) = ∅ := by
  ext c
  simp

private theorem total_comp_assoc (a b c : Quiver.Total C)
    (hab : a.right = b.left) (hbc : b.right = c.left) :
    (a.comp b hab).comp c ((Quiver.Total.comp_right a b hab).trans hbc) =
      a.comp (b.comp c hbc) (hab.trans (Quiver.Total.comp_left b c hbc).symm) := by
  rcases a with ⟨x, y, f⟩
  rcases b with ⟨y', z, g⟩
  rcases c with ⟨z', w, k⟩
  dsimp only at hab hbc
  subst hab hbc
  simp [Quiver.Total.comp_def, Category.assoc]

private theorem total_unit_comp {x : C} (b : Quiver.Total C) (h : x = b.left) :
    (⟨x, x, 𝟙 x⟩ : Quiver.Total C).comp b h = b := by
  rcases b with ⟨y, z, g⟩
  dsimp only at h
  subst h
  simp [Quiver.Total.comp_def]

private theorem total_comp_unit (a : Quiver.Total C) {y : C} (h : a.right = y) :
    a.comp ⟨y, y, 𝟙 y⟩ h = a := by
  rcases a with ⟨x, z, f⟩
  dsimp only at h
  subst h
  simp [Quiver.Total.comp_def]

/-- Subset multiplication `mulTotalSet` is associative. -/
theorem mulTotalSet_assoc (A B D : Set (Quiver.Total C)) :
    mulTotalSet (mulTotalSet A B) D = mulTotalSet A (mulTotalSet B D) := by
  ext e
  constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, hab, rfl⟩, d, hd, hbd, rfl⟩
    have hbd' : b.right = d.left := (Quiver.Total.comp_right a b hab).symm.trans hbd
    exact ⟨a, ha, b.comp d hbd', ⟨b, hb, d, hd, hbd', rfl⟩,
      hab.trans (Quiver.Total.comp_left b d hbd').symm,
      (total_comp_assoc a b d hab hbd').symm.trans (Quiver.Total.comp_congr rfl rfl _ hbd)⟩
  · rintro ⟨a, ha, bd, ⟨b, hb, d, hd, hbd, rfl⟩, hab, rfl⟩
    have hab' : a.right = b.left := hab.trans (Quiver.Total.comp_left b d hbd)
    exact ⟨a.comp b hab', ⟨a, ha, b, hb, hab', rfl⟩, d, hd,
      (Quiver.Total.comp_right a b hab').trans hbd,
      (total_comp_assoc a b d hab' hbd).trans (Quiver.Total.comp_congr rfl rfl _ hab)⟩

/-- `identitiesSet C` is a left identity for `mulTotalSet`. -/
@[simp]
theorem mulTotalSet_identitiesSet_left (A : Set (Quiver.Total C)) :
    mulTotalSet (identitiesSet C) A = A := by
  ext c
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_identitiesSet a).mp ha
    rwa [total_unit_comp b hab]
  · intro hc
    refine ⟨⟨c.left, c.left, 𝟙 c.left⟩, unit_mem_identitiesSet c.left, c, hc, rfl, ?_⟩
    exact total_unit_comp c rfl

/-- `identitiesSet C` is a right identity for `mulTotalSet`. -/
@[simp]
theorem mulTotalSet_identitiesSet_right (A : Set (Quiver.Total C)) :
    mulTotalSet A (identitiesSet C) = A := by
  ext c
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    obtain ⟨y, rfl⟩ := (mem_identitiesSet b).mp hb
    rwa [total_comp_unit a hab]
  · intro hc
    refine ⟨c, hc, ⟨c.right, c.right, 𝟙 c.right⟩, unit_mem_identitiesSet c.right, rfl, ?_⟩
    exact total_comp_unit c rfl

end IdentitiesAndMul

section BisectionDefs

section DomainInjective

variable {C : Type*} [Quiver C]

/-- A subset `A` of total arrows is `d`-injective if the source map `Quiver.Total.left` is
injective on `A`: whenever `a, b ∈ A` satisfy `a.left = b.left`, we have `a = b`. -/
def IsDomainInjective (A : Set (Quiver.Total C)) : Prop :=
  A.InjOn Quiver.Total.left

/-- Definitional unfolding of `IsDomainInjective`. -/
theorem isDomainInjective_def (A : Set (Quiver.Total C)) :
    IsDomainInjective A ↔ A.InjOn Quiver.Total.left :=
  Iff.rfl

/-- Elementwise characterization of `IsDomainInjective`. -/
@[simp, grind =]
theorem isDomainInjective_iff (A : Set (Quiver.Total C)) :
    IsDomainInjective A ↔ ∀ a ∈ A, ∀ b ∈ A, a.left = b.left → a = b :=
  Iff.rfl

/-- View `IsDomainInjective A` as `Set.InjOn Quiver.Total.left A`. -/
theorem IsDomainInjective.injOn {A : Set (Quiver.Total C)} (hA : IsDomainInjective A) :
    A.InjOn Quiver.Total.left :=
  hA

/-- Equality of two arrows in a `d`-injective set having the same domain. -/
theorem IsDomainInjective.eq_of_mem {A : Set (Quiver.Total C)} (hA : IsDomainInjective A)
    {a b : Quiver.Total C} (ha : a ∈ A) (hb : b ∈ A) (h : a.left = b.left) : a = b :=
  hA ha hb h

/-- Every subset of a `d`-injective set is `d`-injective. -/
theorem IsDomainInjective.mono {A B : Set (Quiver.Total C)} (hB : IsDomainInjective B)
    (hAB : A ⊆ B) : IsDomainInjective A :=
  hB.injOn.mono hAB

/-- Intersecting a `d`-injective set on the left with any set preserves `d`-injectivity. -/
theorem IsDomainInjective.inter_left {A B : Set (Quiver.Total C)} (hA : IsDomainInjective A) :
    IsDomainInjective (A ∩ B) :=
  hA.mono Set.inter_subset_left

/-- Intersecting any set with a `d`-injective set preserves `d`-injectivity. -/
theorem IsDomainInjective.inter_right {A B : Set (Quiver.Total C)} (hB : IsDomainInjective B) :
    IsDomainInjective (A ∩ B) :=
  hB.mono Set.inter_subset_right

/-- Every singleton set of total arrows is `d`-injective. -/
theorem isDomainInjective_singleton (a : Quiver.Total C) :
    IsDomainInjective ({a} : Set (Quiver.Total C)) :=
  Set.injOn_singleton _ _

end DomainInjective

/-- The empty set is `d`-injective. -/
theorem isDomainInjective_empty (C : Type*) [Quiver C] :
    IsDomainInjective (∅ : Set (Quiver.Total C)) :=
  Set.injOn_empty _

section RangeInjective

variable {C : Type*} [Quiver C]

/-- A subset `A` of total arrows is `r`-injective if the target map `Quiver.Total.right` is
injective on `A`: whenever `a, b ∈ A` satisfy `a.right = b.right`, we have `a = b`. -/
def IsRangeInjective (A : Set (Quiver.Total C)) : Prop :=
  A.InjOn Quiver.Total.right

/-- Definitional unfolding of `IsRangeInjective`. -/
theorem isRangeInjective_def (A : Set (Quiver.Total C)) :
    IsRangeInjective A ↔ A.InjOn Quiver.Total.right :=
  Iff.rfl

/-- Elementwise characterization of `IsRangeInjective`. -/
@[simp, grind =]
theorem isRangeInjective_iff (A : Set (Quiver.Total C)) :
    IsRangeInjective A ↔ ∀ a ∈ A, ∀ b ∈ A, a.right = b.right → a = b :=
  Iff.rfl

/-- View `IsRangeInjective A` as `Set.InjOn Quiver.Total.right A`. -/
theorem IsRangeInjective.injOn {A : Set (Quiver.Total C)} (hA : IsRangeInjective A) :
    A.InjOn Quiver.Total.right :=
  hA

/-- Equality of two arrows in an `r`-injective set having the same range. -/
theorem IsRangeInjective.eq_of_mem {A : Set (Quiver.Total C)} (hA : IsRangeInjective A)
    {a b : Quiver.Total C} (ha : a ∈ A) (hb : b ∈ A) (h : a.right = b.right) : a = b :=
  hA ha hb h

/-- Every subset of an `r`-injective set is `r`-injective. -/
theorem IsRangeInjective.mono {A B : Set (Quiver.Total C)} (hB : IsRangeInjective B)
    (hAB : A ⊆ B) : IsRangeInjective A :=
  hB.injOn.mono hAB

/-- Intersecting an `r`-injective set on the left with any set preserves `r`-injectivity. -/
theorem IsRangeInjective.inter_left {A B : Set (Quiver.Total C)} (hA : IsRangeInjective A) :
    IsRangeInjective (A ∩ B) :=
  hA.mono Set.inter_subset_left

/-- Intersecting any set with an `r`-injective set preserves `r`-injectivity. -/
theorem IsRangeInjective.inter_right {A B : Set (Quiver.Total C)} (hB : IsRangeInjective B) :
    IsRangeInjective (A ∩ B) :=
  hB.mono Set.inter_subset_right

/-- Every singleton set of total arrows is `r`-injective. -/
theorem isRangeInjective_singleton (a : Quiver.Total C) :
    IsRangeInjective ({a} : Set (Quiver.Total C)) :=
  Set.injOn_singleton _ _

end RangeInjective

/-- The empty set is `r`-injective. -/
theorem isRangeInjective_empty (C : Type*) [Quiver C] :
    IsRangeInjective (∅ : Set (Quiver.Total C)) :=
  Set.injOn_empty _

section LocalBisection

variable {C : Type*} [Quiver C]

/-- A subset `A` of total arrows is a local bisection if it is both `d`-injective and
`r`-injective. -/
def IsLocalBisection (A : Set (Quiver.Total C)) : Prop :=
  IsDomainInjective A ∧ IsRangeInjective A

/-- Definitional unfolding of `IsLocalBisection`. -/
theorem isLocalBisection_def (A : Set (Quiver.Total C)) :
    IsLocalBisection A ↔ IsDomainInjective A ∧ IsRangeInjective A :=
  Iff.rfl

/-- Conjunction characterization of `IsLocalBisection`. -/
@[simp, grind =]
theorem isLocalBisection_iff (A : Set (Quiver.Total C)) :
    IsLocalBisection A ↔ IsDomainInjective A ∧ IsRangeInjective A :=
  Iff.rfl

/-- A local bisection is `d`-injective. -/
theorem IsLocalBisection.isDomainInjective {A : Set (Quiver.Total C)}
    (hA : IsLocalBisection A) : IsDomainInjective A :=
  hA.1

/-- A local bisection is `r`-injective. -/
theorem IsLocalBisection.isRangeInjective {A : Set (Quiver.Total C)}
    (hA : IsLocalBisection A) : IsRangeInjective A :=
  hA.2

/-- Every subset of a local bisection is a local bisection. -/
theorem IsLocalBisection.mono {A B : Set (Quiver.Total C)} (hB : IsLocalBisection B)
    (hAB : A ⊆ B) : IsLocalBisection A :=
  ⟨hB.1.mono hAB, hB.2.mono hAB⟩

/-- Intersecting a local bisection on the left with any set yields a local bisection. -/
theorem IsLocalBisection.inter_left {A B : Set (Quiver.Total C)} (hA : IsLocalBisection A) :
    IsLocalBisection (A ∩ B) :=
  hA.mono Set.inter_subset_left

/-- Intersecting any set with a local bisection yields a local bisection. -/
theorem IsLocalBisection.inter_right {A B : Set (Quiver.Total C)} (hB : IsLocalBisection B) :
    IsLocalBisection (A ∩ B) :=
  hB.mono Set.inter_subset_right

/-- Every singleton set of total arrows is a local bisection. -/
theorem isLocalBisection_singleton (a : Quiver.Total C) :
    IsLocalBisection ({a} : Set (Quiver.Total C)) :=
  ⟨isDomainInjective_singleton a, isRangeInjective_singleton a⟩

end LocalBisection

/-- The empty set is a local bisection. -/
theorem isLocalBisection_empty (C : Type*) [Quiver C] :
    IsLocalBisection (∅ : Set (Quiver.Total C)) :=
  ⟨isDomainInjective_empty C, isRangeInjective_empty C⟩

/-- In any category, the set of identity arrows `identitiesSet C` is a local bisection. -/
theorem identitiesSet_isLocalBisection {C : Type*} [Category C] :
    IsLocalBisection (identitiesSet C) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hl
    obtain ⟨x, rfl⟩ := (mem_identitiesSet a).mp ha
    obtain ⟨y, rfl⟩ := (mem_identitiesSet b).mp hb
    obtain rfl : x = y := hl
    rfl
  · intro a ha b hb hr
    obtain ⟨x, rfl⟩ := (mem_identitiesSet a).mp ha
    obtain ⟨y, rfl⟩ := (mem_identitiesSet b).mp hb
    obtain rfl : x = y := hr
    rfl

section OpenBisection

section

variable {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]

/-- A subset `A` of total arrows is an open local bisection if it is open in `Quiver.Total C`
and is a local bisection. -/
def IsOpenLocalBisection (A : Set (Quiver.Total C)) : Prop :=
  IsOpen A ∧ IsLocalBisection A

/-- Definitional unfolding of `IsOpenLocalBisection`. -/
theorem isOpenLocalBisection_def (A : Set (Quiver.Total C)) :
    IsOpenLocalBisection A ↔ IsOpen A ∧ IsLocalBisection A :=
  Iff.rfl

/-- Conjunction characterization of `IsOpenLocalBisection`. -/
@[simp, grind =]
theorem isOpenLocalBisection_iff (A : Set (Quiver.Total C)) :
    IsOpenLocalBisection A ↔ IsOpen A ∧ IsLocalBisection A :=
  Iff.rfl

/-- An open local bisection is open. -/
theorem IsOpenLocalBisection.isOpen {A : Set (Quiver.Total C)} (hA : IsOpenLocalBisection A) :
    IsOpen A :=
  hA.1

/-- An open local bisection is a local bisection. -/
theorem IsOpenLocalBisection.isLocalBisection {A : Set (Quiver.Total C)}
    (hA : IsOpenLocalBisection A) : IsLocalBisection A :=
  hA.2

/-- An open local bisection is `d`-injective. -/
theorem IsOpenLocalBisection.isDomainInjective {A : Set (Quiver.Total C)}
    (hA : IsOpenLocalBisection A) : IsDomainInjective A :=
  hA.2.1

/-- An open local bisection is `r`-injective. -/
theorem IsOpenLocalBisection.isRangeInjective {A : Set (Quiver.Total C)}
    (hA : IsOpenLocalBisection A) : IsRangeInjective A :=
  hA.2.2

/-- The intersection of two open local bisections is an open local bisection. -/
theorem IsOpenLocalBisection.inter {A B : Set (Quiver.Total C)}
    (hA : IsOpenLocalBisection A) (hB : IsOpenLocalBisection B) :
    IsOpenLocalBisection (A ∩ B) :=
  ⟨hA.1.inter hB.1, hA.2.inter_left⟩

/-- An open subset of an open local bisection (or of any local bisection) is an open local
bisection. -/
theorem IsOpenLocalBisection.of_isOpen_of_subset {A B : Set (Quiver.Total C)}
    (hA : IsOpen A) (hB : IsLocalBisection B) (hAB : A ⊆ B) :
    IsOpenLocalBisection A :=
  ⟨hA, hB.mono hAB⟩

end

/-- The empty set is an open local bisection. -/
theorem isOpenLocalBisection_empty (C : Type*) [Quiver C] [TopologicalSpace (Quiver.Total C)] :
    IsOpenLocalBisection (∅ : Set (Quiver.Total C)) :=
  ⟨isOpen_empty, isLocalBisection_empty C⟩

/-- The collection of all open local bisections of `C`. -/
def openLocalBisections (C : Type*) [Quiver C] [TopologicalSpace (Quiver.Total C)] :
    Set (Set (Quiver.Total C)) :=
  {A | IsOpenLocalBisection A}

/-- Definitional unfolding of `openLocalBisections`. -/
theorem openLocalBisections_def (C : Type*) [Quiver C] [TopologicalSpace (Quiver.Total C)] :
    openLocalBisections C = {A : Set (Quiver.Total C) | IsOpenLocalBisection A} :=
  rfl

/-- Membership in `openLocalBisections C` characterizes `IsOpenLocalBisection`. -/
@[simp, grind =]
theorem mem_openLocalBisections {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    (A : Set (Quiver.Total C)) :
    A ∈ openLocalBisections C ↔ IsOpenLocalBisection A :=
  Iff.rfl

end OpenBisection

end BisectionDefs

section BasesAndProducts

/-- In a `d`-étale topological quiver or category (where `Quiver.Total.left` is a local
homeomorphism), the open `d`-injective sets form a base for the topology on `Quiver.Total C`. -/
theorem isTopologicalBasis_open_isDomainInjective {C : Type*} [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)]
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) :
    TopologicalSpace.IsTopologicalBasis
      {A : Set (Quiver.Total C) | IsOpen A ∧ IsDomainInjective A} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hA ↦ hA.1) ?_
  intro a U ha hU
  obtain ⟨e, hae, he⟩ := hs a
  refine ⟨U ∩ e.source, ⟨hU.inter e.open_source, ?_⟩, ⟨ha, hae⟩, Set.inter_subset_left⟩
  rw [isDomainInjective_def, he]
  exact e.injOn.mono Set.inter_subset_right

/-- Dual to the domain-injective basis theorem: in an `r`-étale topological quiver or category
(where `Quiver.Total.right` is a local homeomorphism), the open `r`-injective sets form a base
for the topology on `Quiver.Total C`. -/
theorem isTopologicalBasis_open_isRangeInjective {C : Type*} [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)]
    (ht : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C)) :
    TopologicalSpace.IsTopologicalBasis
      {A : Set (Quiver.Total C) | IsOpen A ∧ IsRangeInjective A} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hA ↦ hA.1) ?_
  intro a U ha hU
  obtain ⟨e, hae, he⟩ := ht a
  refine ⟨U ∩ e.source, ⟨hU.inter e.open_source, ?_⟩, ⟨ha, hae⟩, Set.inter_subset_left⟩
  rw [isRangeInjective_def, he]
  exact e.injOn.mono Set.inter_subset_right

/-- In any category `C`, the product `mulTotalSet A B` of two `d`-injective subsets is
`d`-injective. -/
theorem IsDomainInjective.mul {C : Type*} [Category C] {A B : Set (Quiver.Total C)}
    (hA : IsDomainInjective A) (hB : IsDomainInjective B) :
    IsDomainInjective (mulTotalSet A B) := by
  rintro _ ⟨a, ha, b, hb, hab, rfl⟩ _ ⟨c, hc, d, hd, hcd, rfl⟩ hleft
  simp only [Quiver.Total.comp_left] at hleft
  obtain rfl : a = c := hA ha hc hleft
  obtain rfl : b = d := hB hb hd (hab.symm.trans hcd)
  exact Quiver.Total.comp_congr rfl rfl hab hcd

/-- Dual to `IsDomainInjective.mul`: in any category `C`, the product `mulTotalSet A B` of two
`r`-injective subsets is `r`-injective. -/
theorem IsRangeInjective.mul {C : Type*} [Category C] {A B : Set (Quiver.Total C)}
    (hA : IsRangeInjective A) (hB : IsRangeInjective B) :
    IsRangeInjective (mulTotalSet A B) := by
  rintro _ ⟨a, ha, b, hb, hab, rfl⟩ _ ⟨c, hc, d, hd, hcd, rfl⟩ hright
  simp only [Quiver.Total.comp_right] at hright
  obtain rfl : b = d := hB hb hd hright
  obtain rfl : a = c := hA ha hc (hab.trans hcd.symm)
  exact Quiver.Total.comp_congr rfl rfl hab hcd

/-- In any category `C`, the product `mulTotalSet A B` of two local bisections is a local
bisection. -/
theorem IsLocalBisection.mul {C : Type*} [Category C] {A B : Set (Quiver.Total C)}
    (hA : IsLocalBisection A) (hB : IsLocalBisection B) :
    IsLocalBisection (mulTotalSet A B) :=
  ⟨hA.1.mul hB.1, hA.2.mul hB.2⟩

end BasesAndProducts

section OpenMultiplication

/-- The partial multiplication (composition) map on the subspace of composable pairs of total
arrows of a category `C`. -/
def totalCompMap (C : Type*) [Category C] :
    {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} → Quiver.Total C :=
  fun p ↦ p.1.1.comp p.1.2 p.2

/-- Definitional unfolding of `totalCompMap`. -/
theorem totalCompMap_def (C : Type*) [Category C] :
    totalCompMap C =
      fun p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
        p.1.1.comp p.1.2 p.2 :=
  rfl

/-- Evaluation of `totalCompMap C` on a composable pair. -/
@[simp, grind =]
theorem totalCompMap_apply (C : Type*) [Category C]
    (p : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left}) :
    totalCompMap C p = p.1.1.comp p.1.2 p.2 :=
  rfl

/-- In any topological category, `totalCompMap C` is continuous. -/
@[fun_prop]
theorem continuous_totalCompMap (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] :
    Continuous (totalCompMap C) :=
  IsTopologicalCategory.continuous_comp

/-- The subset product `mulTotalSet A B` is the image under `totalCompMap C` of the composable
pairs whose coordinates lie in `A` and `B`. -/
theorem mulTotalSet_eq_image_totalCompMap {C : Type*} [Category C]
    (A B : Set (Quiver.Total C)) :
    mulTotalSet A B =
      totalCompMap C ''
        {p : {q : Quiver.Total C × Quiver.Total C // q.1.right = q.2.left} |
          p.1.1 ∈ A ∧ p.1.2 ∈ B} := by
  ext c
  constructor
  · rintro ⟨a, ha, b, hb, h, rfl⟩
    exact ⟨⟨(a, b), h⟩, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨⟨⟨a, b⟩, h⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, h, rfl⟩

/-- In a `d`-étale topological category (assuming only `IsTopologicalCategory C` and that
`Quiver.Total.left` is a local homeomorphism), the partial multiplication map `totalCompMap C`
is an open map. -/
theorem isOpenMap_totalCompMap_of_isLocalHomeomorph_source {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C]
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) :
    IsOpenMap (totalCompMap C) := by
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro c ⟨⟨⟨a₀, b₀⟩, hab₀⟩, hp₀W, rfl⟩
  change a₀.right = b₀.left at hab₀
  rw [isOpen_induced_iff] at hW
  obtain ⟨W₀, hW₀open, hW₀eq⟩ := hW
  have hp₀W₀ : (a₀, b₀) ∈ W₀ := by
    rw [← hW₀eq] at hp₀W
    exact hp₀W
  obtain ⟨A₀, B₀, hA₀, ha₀A₀, hB₀, hb₀B₀, hAB₀⟩ :=
    mem_nhds_prod_iff'.mp (hW₀open.mem_nhds hp₀W₀)
  obtain ⟨ea, ha₀ea, hea⟩ := hs a₀
  obtain ⟨eb, hb₀eb, heb⟩ := hs b₀
  let V : Set (Quiver.Total C) := B₀ ∩ eb.source
  have hVopen : IsOpen V := hB₀.inter eb.open_source
  have hb₀V : b₀ ∈ V := ⟨hb₀B₀, hb₀eb⟩
  have hebV_open : IsOpen (eb '' V) :=
    eb.isOpen_image_of_subset_source hVopen Set.inter_subset_right
  let U : Set (Quiver.Total C) :=
    A₀ ∩ ea.source ∩ Quiver.Total.right ⁻¹' (eb '' V)
  have hUopen : IsOpen U :=
    (hA₀.inter ea.open_source).inter (hebV_open.preimage IsTopologicalCategory.continuous_target)
  have ha₀U : a₀ ∈ U := by
    refine ⟨⟨ha₀A₀, ha₀ea⟩, ?_⟩
    exact ⟨b₀, hb₀V, by rw [← congrFun heb b₀, hab₀]⟩
  let S : Set C := ea '' U
  have hSopen : IsOpen S :=
    ea.isOpen_image_of_subset_source hUopen (Set.inter_subset_left.trans Set.inter_subset_right)
  let u : S → Quiver.Total C := fun x ↦ ea.symm x.1
  have huU : ∀ x : S, u x ∈ U := by
    rintro ⟨y, a, haU, rfl⟩
    change ea.symm (ea a) ∈ U
    rwa [ea.left_inv haU.1.2]
  have hu_target : ∀ x : S, x.1 ∈ ea.target := by
    rintro ⟨y, a, haU, rfl⟩
    exact ea.map_source haU.1.2
  have hu_cont : Continuous u :=
    ea.continuousOn_symm.comp_continuous continuous_subtype_val hu_target
  let v : S → Quiver.Total C := fun x ↦ eb.symm (u x).right
  have hvV : ∀ x : S, v x ∈ V := by
    intro x
    obtain ⟨b, hbV, hbx⟩ := (huU x).2
    change eb.symm (u x).right ∈ V
    rw [← hbx, eb.left_inv hbV.2]
    exact hbV
  have hv_target : ∀ x : S, (u x).right ∈ eb.target := by
    intro x
    obtain ⟨b, hbV, hbx⟩ := (huU x).2
    rw [← hbx]
    exact eb.map_source hbV.2
  have hv_cont : Continuous v :=
    eb.continuousOn_symm.comp_continuous
      (IsTopologicalCategory.continuous_target.comp hu_cont) hv_target
  have hcomp : ∀ x : S, (u x).right = (v x).left := by
    intro x
    have hleft : (v x).left = eb (v x) := congrFun heb (v x)
    rw [hleft]
    exact (eb.right_inv (hv_target x)).symm
  let σ : S → Quiver.Total C := fun x ↦ (u x).comp (v x) (hcomp x)
  have hσ_cont : Continuous σ :=
    IsTopologicalCategory.continuous_comp.comp ((hu_cont.prodMk hv_cont).subtype_mk hcomp)
  have hleft_σ : Quiver.Total.left ∘ σ = Subtype.val := by
    funext x
    rw [Function.comp_apply, Quiver.Total.comp_left, congrFun hea (u x)]
    exact ea.right_inv (hu_target x)
  have hσ_emb : Topology.IsOpenEmbedding σ :=
    hs.isOpenEmbedding_of_comp (by rw [hleft_σ]; exact hSopen.isOpenEmbedding_subtypeVal) hσ_cont
  refine ⟨Set.range σ, ?_, hσ_emb.isOpen_range, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hmem : (u x, v x) ∈ W₀ := hAB₀ ⟨(huU x).1.1, (hvV x).1⟩
    have hmemW : ⟨(u x, v x), hcomp x⟩ ∈ W := by
      rw [← hW₀eq]
      exact hmem
    exact ⟨⟨(u x, v x), hcomp x⟩, hmemW, rfl⟩
  · let x₀ : S := ⟨a₀.left, ⟨a₀, ha₀U, (congrFun hea a₀).symm⟩⟩
    refine ⟨x₀, ?_⟩
    have hu₀ : u x₀ = a₀ := by
      change ea.symm a₀.left = a₀
      rw [congrFun hea a₀]
      exact ea.left_inv ha₀ea
    have hv₀ : v x₀ = b₀ := by
      change eb.symm (u x₀).right = b₀
      rw [hu₀, hab₀, congrFun heb b₀]
      exact eb.left_inv hb₀eb
    exact Quiver.Total.comp_congr hu₀ hv₀ (hcomp x₀) hab₀

/-- In an étale topological category, the partial multiplication map `totalCompMap C` is open. -/
theorem isOpenMap_totalCompMap (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C] :
    IsOpenMap (totalCompMap C) :=
  isOpenMap_totalCompMap_of_isLocalHomeomorph_source IsEtaleCategory.isLocalHomeomorph_source

/-- In a `d`-étale topological category, the product `mulTotalSet A B` of two open subsets of
total arrows is open. -/
theorem isOpen_mulTotalSet_of_isLocalHomeomorph_source {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C]
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C))
    {A B : Set (Quiver.Total C)} (hA : IsOpen A) (hB : IsOpen B) :
    IsOpen (mulTotalSet A B) := by
  rw [mulTotalSet_eq_image_totalCompMap]
  refine isOpenMap_totalCompMap_of_isLocalHomeomorph_source hs _ ?_
  exact (hA.prod hB).preimage continuous_subtype_val

/-- In an étale topological category, the product `mulTotalSet A B` of two open subsets of total
arrows is open. -/
theorem isOpen_mulTotalSet {C : Type*} [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {A B : Set (Quiver.Total C)} (hA : IsOpen A) (hB : IsOpen B) :
    IsOpen (mulTotalSet A B) :=
  isOpen_mulTotalSet_of_isLocalHomeomorph_source
    IsEtaleCategory.isLocalHomeomorph_source hA hB

end OpenMultiplication

section EtaleBisectionProperties

/-- In an étale topological category, the product `mulTotalSet A B` of two open local bisections
is an open local bisection. -/
theorem IsOpenLocalBisection.mul {C : Type*} [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {A B : Set (Quiver.Total C)} (hA : IsOpenLocalBisection A) (hB : IsOpenLocalBisection B) :
    IsOpenLocalBisection (mulTotalSet A B) :=
  ⟨isOpen_mulTotalSet hA.isOpen hB.isOpen, hA.isLocalBisection.mul hB.isLocalBisection⟩

/-- In an étale topological category, the product of two elements of `openLocalBisections C`
belongs to `openLocalBisections C`. -/
theorem mulTotalSet_mem_openLocalBisections {C : Type*} [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {A B : Set (Quiver.Total C)} (hA : A ∈ openLocalBisections C)
    (hB : B ∈ openLocalBisections C) :
    mulTotalSet A B ∈ openLocalBisections C :=
  hA.mul hB

/-- In an étale quiver or category, the set `openLocalBisections C` of all open local bisections
forms a base for the topology on `Quiver.Total C`. -/
theorem isTopologicalBasis_openLocalBisections (C : Type*) [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleCategory C] :
    TopologicalSpace.IsTopologicalBasis (openLocalBisections C) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hA ↦ hA.isOpen) ?_
  intro a U ha hU
  have hBd := isTopologicalBasis_open_isDomainInjective
    (IsEtaleCategory.isLocalHomeomorph_source (C := C))
  have hBr := isTopologicalBasis_open_isRangeInjective
    (IsEtaleCategory.isLocalHomeomorph_target (C := C))
  obtain ⟨A₁, ⟨hA₁open, hA₁dom⟩, haA₁, hA₁U⟩ := hBd.exists_subset_of_mem_open ha hU
  obtain ⟨A₂, ⟨hA₂open, hA₂ran⟩, haA₂, _⟩ := hBr.exists_subset_of_mem_open ha hU
  refine ⟨A₁ ∩ A₂, ⟨hA₁open.inter hA₂open, hA₁dom.inter_left, hA₂ran.inter_right⟩,
    ⟨haA₁, haA₂⟩, Set.inter_subset_left.trans hA₁U⟩

/-- In an étale topological category, the set `identitiesSet C` of identity arrows is open in
`Quiver.Total C`. -/
theorem isOpen_identitiesSet (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C] :
    IsOpen (identitiesSet C) :=
  (IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory (C := C)).isOpen_range

/-- In an étale topological category, the set `identitiesSet C` of identity arrows is an open
local bisection. -/
theorem identitiesSet_isOpenLocalBisection (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C] :
    IsOpenLocalBisection (identitiesSet C) :=
  ⟨isOpen_identitiesSet C, identitiesSet_isLocalBisection⟩

/-- In an étale topological category, `identitiesSet C` belongs to `openLocalBisections C`. -/
theorem identitiesSet_mem_openLocalBisections (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C] :
    identitiesSet C ∈ openLocalBisections C :=
  identitiesSet_isOpenLocalBisection C

end EtaleBisectionProperties

section Witnesses

/-- On the discrete preorder category `Fin 2`, `{0 ⟶ 1, 1 ⟶ 1}` is an open `d`-injective set
that fails to be `r`-injective (and hence is not a local bisection). -/
theorem finTwo_isDomainInjective_not_isRangeInjective :
    let a₀₁ : Quiver.Total (Fin 2) := ⟨0, 1, homOfLE (by decide)⟩
    let a₁₁ : Quiver.Total (Fin 2) := ⟨1, 1, 𝟙 1⟩
    let A : Set (Quiver.Total (Fin 2)) := {a₀₁, a₁₁}
    IsOpen A ∧ IsDomainInjective A ∧ ¬ IsRangeInjective A ∧ ¬ IsLocalBisection A := by
  intro a₀₁ a₁₁ A
  refine ⟨isOpen_discrete A, ?_, ?_, ?_⟩
  · intro a ha b hb hleft
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact absurd hleft (by decide)
    · exact absurd hleft (by decide)
    · rfl
  · intro hran
    have h : a₀₁ = a₁₁ := hran (Set.mem_insert a₀₁ {a₁₁})
      (Set.mem_insert_of_mem a₀₁ (Set.mem_singleton a₁₁)) rfl
    have hleft : (0 : Fin 2) = 1 := congrArg Quiver.Total.left h
    exact absurd hleft (by decide)
  · intro hbis
    have h : a₀₁ = a₁₁ := hbis.isRangeInjective (Set.mem_insert a₀₁ {a₁₁})
      (Set.mem_insert_of_mem a₀₁ (Set.mem_singleton a₁₁)) rfl
    have hleft : (0 : Fin 2) = 1 := congrArg Quiver.Total.left h
    exact absurd hleft (by decide)

/-- On the discrete preorder category `Fin 2`, `{0 ⟶ 0, 0 ⟶ 1}` is an open `r`-injective set
that fails to be `d`-injective (and hence is not a local bisection). -/
theorem finTwo_isRangeInjective_not_isDomainInjective :
    let a₀₀ : Quiver.Total (Fin 2) := ⟨0, 0, 𝟙 0⟩
    let a₀₁ : Quiver.Total (Fin 2) := ⟨0, 1, homOfLE (by decide)⟩
    let A : Set (Quiver.Total (Fin 2)) := {a₀₀, a₀₁}
    IsOpen A ∧ IsRangeInjective A ∧ ¬ IsDomainInjective A ∧ ¬ IsLocalBisection A := by
  intro a₀₀ a₀₁ A
  refine ⟨isOpen_discrete A, ?_, ?_, ?_⟩
  · intro a ha b hb hright
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact absurd hright (by decide)
    · exact absurd hright (by decide)
    · rfl
  · intro hdom
    have h : a₀₀ = a₀₁ := hdom (Set.mem_insert a₀₀ {a₀₁})
      (Set.mem_insert_of_mem a₀₀ (Set.mem_singleton a₀₁)) rfl
    have hright : (0 : Fin 2) = 1 := congrArg Quiver.Total.right h
    exact absurd hright (by decide)
  · intro hbis
    have h : a₀₀ = a₀₁ := hbis.isDomainInjective (Set.mem_insert a₀₀ {a₀₁})
      (Set.mem_insert_of_mem a₀₀ (Set.mem_singleton a₀₁)) rfl
    have hright : (0 : Fin 2) = 1 := congrArg Quiver.Total.right h
    exact absurd hright (by decide)

/-- On the discrete preorder category `Fin 2`, the non-identity singleton `{0 ⟶ 1}` is an open
local bisection whose product with `{1 ⟶ 1}` equals `{0 ⟶ 1}`. -/
theorem finTwo_singleton_isOpenLocalBisection :
    let a₀₁ : Quiver.Total (Fin 2) := ⟨0, 1, homOfLE (by decide)⟩
    IsOpenLocalBisection ({a₀₁} : Set (Quiver.Total (Fin 2))) ∧
      mulTotalSet {a₀₁} (identitiesSet (Fin 2)) = {a₀₁} :=
  ⟨⟨isOpen_discrete _, isLocalBisection_singleton _⟩, mulTotalSet_identitiesSet_right _⟩

/-- Joint intended-domain non-vacuity witness on an infinite non-groupoid étale topological
category: `SingleObj ℕ × Fin 2` satisfies openness of composition, the open local bisection basis
theorem, and openness of `identitiesSet`. -/
theorem singleObjNatProdFinTwo_etale_witness :
    IsOpenMap (totalCompMap (SingleObj ℕ × Fin 2)) ∧
      TopologicalSpace.IsTopologicalBasis (openLocalBisections (SingleObj ℕ × Fin 2)) ∧
      IsOpen (identitiesSet (SingleObj ℕ × Fin 2)) :=
  ⟨isOpenMap_totalCompMap _,
    isTopologicalBasis_openLocalBisections _,
    isOpen_identitiesSet _⟩

/-- Non-discrete étale topological groupoid witness: the unit groupoid `Discrete ℝ` over the
Euclidean real line satisfies openness of composition, the open local bisection basis theorem,
and `identitiesSet (Discrete ℝ) = Set.univ`. -/
theorem discreteReal_etale_witness :
    IsEtaleCategory (Discrete ℝ) ∧
      IsOpenMap (totalCompMap (Discrete ℝ)) ∧
      TopologicalSpace.IsTopologicalBasis (openLocalBisections (Discrete ℝ)) ∧
      identitiesSet (Discrete ℝ) = Set.univ := by
  have hleft : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total (Discrete ℝ) → Discrete ℝ) := by
    have heq : (Quiver.Total.left : Quiver.Total (Discrete ℝ) → Discrete ℝ) =
        ⇑((TauCeti.UnitGroupoid.arrowHomeomorph ℝ).trans
          (TauCeti.UnitGroupoid.objectHomeomorph ℝ).symm) := by
      funext ⟨⟨x⟩, ⟨y⟩, f⟩
      simp
    rw [heq]
    exact Homeomorph.isLocalHomeomorph _
  have het : IsEtaleCategory (Discrete ℝ) :=
    (isEtaleCategory_iff_isLocalHomeomorph_source (Discrete ℝ)).mpr hleft
  have hid : identitiesSet (Discrete ℝ) = Set.univ := by
    ext ⟨⟨x⟩, ⟨y⟩, f⟩
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain rfl : x = y := Discrete.eq_of_hom f
    have hf : f = 𝟙 (⟨x⟩ : Discrete ℝ) := Subsingleton.elim _ _
    subst hf
    exact ⟨⟨x⟩, rfl⟩
  exact ⟨het, isOpenMap_totalCompMap _, isTopologicalBasis_openLocalBisections _, hid⟩

end Witnesses

end Papers.arxiv_2609_34813

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihui Chen, "Weighted density bounds for
   covering systems over Dedekind domains", arXiv:2610.35139, https://arxiv.org/abs/2610.35139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Periodic Sets, Periodic Density, and Covering Families over Dedekind Domains

This module develops periodic subsets of a Dedekind domain `D` with finite residue quotients
(`Ring.HasFiniteQuotients D`), their periodic density `Papers.arxiv_2610_35139.periodicDensity`,
and the
basic setup for finite covering families of residue classes (uncovered set, modulus least common
multiple, and multiplicity).

## Main declarations

- **Residue cosets and periodicity**: `Papers.arxiv_2610_35139.coset`,
  `Papers.arxiv_2610_35139.IsPeriodicMod`,
  `Papers.arxiv_2610_35139.IsPeriodic`, along with monotonicity
  (`Papers.arxiv_2610_35139.isPeriodicMod_mono`),
  coset periodicity (`Papers.arxiv_2610_35139.isPeriodicMod_coset`), and Boolean closure lemmas.
- **Periodic density**: `Papers.arxiv_2610_35139.periodicDensityMod`,
  `Papers.arxiv_2610_35139.periodicDensityMod_eq_of_le`,
  `Papers.arxiv_2610_35139.periodicDensityMod_eq_of_isPeriodicMod`,
  `Papers.arxiv_2610_35139.periodicDensity`,
  `Papers.arxiv_2610_35139.periodicDensity_eq_periodicDensityMod`,
  `Papers.arxiv_2610_35139.periodicDensity_nonneg`,
  `Papers.arxiv_2610_35139.periodicDensity_le_one`,
  `Papers.arxiv_2610_35139.periodicDensity_empty`,
  `Papers.arxiv_2610_35139.periodicDensity_univ`,
  `Papers.arxiv_2610_35139.periodicDensity_compl`,
  `Papers.arxiv_2610_35139.periodicDensity_coset`,
  `Papers.arxiv_2610_35139.periodicDensity_mono`,
  `Papers.arxiv_2610_35139.periodicDensity_union_le`, and
  `Papers.arxiv_2610_35139.periodicDensity_iUnion_le`.
- **Covering families, uncovered sets, and multiplicity**: `Papers.arxiv_2610_35139.uncoveredSet`,
  `Papers.arxiv_2610_35139.coveringLcm`, `Papers.arxiv_2610_35139.isPeriodicMod_uncoveredSet`,
  `Papers.arxiv_2610_35139.isPeriodic_uncoveredSet`,
  `Papers.arxiv_2610_35139.periodicDensity_uncoveredSet`,
  `Papers.arxiv_2610_35139.one_sub_periodicDensity_uncoveredSet_le`,
  `Papers.arxiv_2610_35139.coveringMultiplicity`,
  `Papers.arxiv_2610_35139.coveringMultiplicity_le_iff`, and
  `Papers.arxiv_2610_35139.coveringMultiplicity_le_one_iff_injective`.

## Source correspondence

- `arXiv:2610.35139`:
  - Section 1 (multiplicity and uncovered set of a finite covering family):
    `uncoveredSet`, `coveringMultiplicity`, `coveringMultiplicity_le_iff`,
    `coveringMultiplicity_le_one_iff_injective`.
  - Section 2 (`\label{sec:prelim}`, Eq. `\eqref{eq:periodicDensity}`):
    `coset`, `IsPeriodicMod`, `IsPeriodic`, `periodicDensityMod`, `periodicDensityMod_eq_of_le`,
    `periodicDensity`, `periodicDensity_coset`, and Section 3 (`\label{eq:Qfactor}` lcm modulus):
    `coveringLcm`, `isPeriodicMod_uncoveredSet`, `isPeriodic_uncoveredSet`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped nonZeroDivisors

namespace Papers.arxiv_2610_35139

open IsDedekindDomain

section Coset

variable {D : Type*} [CommRing D]

/-- The residue coset `a + I` inside a commutative ring `D`. -/
def coset (a : D) (I : Ideal D) : Set D :=
  {x : D | x - a ∈ I}

/-- Definitional expansion of `Papers.arxiv_2610_35139.coset`. -/
theorem coset_def (a : D) (I : Ideal D) : coset a I = {x : D | x - a ∈ I} :=
  rfl

/-- Membership characterization for a residue coset `coset a I`. -/
@[simp, grind =]
theorem mem_coset (a : D) (I : Ideal D) (x : D) : x ∈ coset a I ↔ x - a ∈ I :=
  Iff.rfl

/-- A residue coset `a + I` is the fiber of `Ideal.Quotient.mk I` over the class of `a`. -/
theorem coset_eq_preimage (a : D) (I : Ideal D) :
    coset a I = Ideal.Quotient.mk I ⁻¹' {Ideal.Quotient.mk I a} := by
  ext x
  simp [Ideal.Quotient.eq]

/-- Every element `a` belongs to its own coset `coset a I`. -/
theorem coset_self (a : D) (I : Ideal D) : a ∈ coset a I := by
  simp

/-- The coset modulo the unit ideal `⊤` is the whole ring. -/
@[simp]
theorem coset_top (a : D) : coset a (⊤ : Ideal D) = Set.univ := by
  ext x
  simp

/-- Inclusion of ideals induces inclusion of the corresponding residue cosets. -/
theorem coset_mono (a : D) {I J : Ideal D} (hIJ : I ≤ J) : coset a I ⊆ coset a J :=
  fun _ hx ↦ hIJ hx

end Coset

section PeriodicMod

variable {D : Type*} [CommRing D]

/-- A subset `S ⊆ D` is periodic modulo `Q : (Ideal D)⁰` if membership in `S` depends only on
the residue class modulo `(Q : Ideal D)`. -/
def IsPeriodicMod (Q : (Ideal D)⁰) (S : Set D) : Prop :=
  ∀ ⦃x y : D⦄, x - y ∈ (Q : Ideal D) → (x ∈ S ↔ y ∈ S)

/-- Definitional expansion of `Papers.arxiv_2610_35139.IsPeriodicMod`. -/
theorem isPeriodicMod_def (Q : (Ideal D)⁰) (S : Set D) :
    IsPeriodicMod Q S ↔ ∀ ⦃x y : D⦄, x - y ∈ (Q : Ideal D) → (x ∈ S ↔ y ∈ S) :=
  Iff.rfl

/-- Elements differing by an element of `Q` share membership in a `Q`-periodic set. -/
theorem IsPeriodicMod.mem_iff_of_sub_mem {Q : (Ideal D)⁰} {S : Set D} (hS : IsPeriodicMod Q S)
    {x y : D} (hxy : x - y ∈ (Q : Ideal D)) : x ∈ S ↔ y ∈ S :=
  hS hxy

/-- Elements with equal quotient class modulo `Q` share membership in a `Q`-periodic set. -/
theorem IsPeriodicMod.mem_iff_of_mk_eq {Q : (Ideal D)⁰} {S : Set D} (hS : IsPeriodicMod Q S)
    {x y : D} (hxy : Ideal.Quotient.mk (Q : Ideal D) x = Ideal.Quotient.mk (Q : Ideal D) y) :
    x ∈ S ↔ y ∈ S :=
  hS (Ideal.Quotient.eq.mp hxy)

/-- Periodicity modulo `Q` passes to any smaller ideal `Q' ≤ Q`. -/
theorem isPeriodicMod_mono {Q' Q : (Ideal D)⁰} (hQ : (Q' : Ideal D) ≤ (Q : Ideal D))
    {S : Set D} (hS : IsPeriodicMod Q S) : IsPeriodicMod Q' S :=
  fun _ _ hxy ↦ hS (hQ hxy)

/-- The empty set is periodic modulo every `Q : (Ideal D)⁰`. -/
@[simp]
theorem isPeriodicMod_empty (Q : (Ideal D)⁰) : IsPeriodicMod Q (∅ : Set D) :=
  fun _ _ _ ↦ Iff.rfl

/-- The whole ring is periodic modulo every `Q : (Ideal D)⁰`. -/
@[simp]
theorem isPeriodicMod_univ (Q : (Ideal D)⁰) : IsPeriodicMod Q (Set.univ : Set D) :=
  fun _ _ _ ↦ Iff.rfl

/-- Every residue coset modulo `I : (Ideal D)⁰` is periodic modulo `I`. -/
theorem isPeriodicMod_coset (a : D) (I : (Ideal D)⁰) :
    IsPeriodicMod I (coset a (I : Ideal D)) := by
  intro x y hxy
  rw [mem_coset, mem_coset]
  constructor
  · intro hx
    have hyx : y - x ∈ (I : Ideal D) := by
      simpa only [neg_sub] using (I : Ideal D).neg_mem hxy
    simpa [sub_add_sub_cancel] using (I : Ideal D).add_mem hyx hx
  · intro hy
    simpa [sub_add_sub_cancel] using (I : Ideal D).add_mem hxy hy

/-- Complements preserve periodicity modulo `Q`. -/
theorem isPeriodicMod_compl {Q : (Ideal D)⁰} {S : Set D} (hS : IsPeriodicMod Q S) :
    IsPeriodicMod Q Sᶜ :=
  fun _ _ hxy ↦ (hS hxy).not

/-- Equivalence between periodicity modulo `Q` of `Sᶜ` and of `S`. -/
@[simp]
theorem isPeriodicMod_compl_iff (Q : (Ideal D)⁰) (S : Set D) :
    IsPeriodicMod Q Sᶜ ↔ IsPeriodicMod Q S :=
  ⟨fun h ↦ by simpa only [compl_compl] using isPeriodicMod_compl h, isPeriodicMod_compl⟩

/-- Intersections preserve periodicity modulo `Q`. -/
theorem isPeriodicMod_inter {Q : (Ideal D)⁰} {S T : Set D}
    (hS : IsPeriodicMod Q S) (hT : IsPeriodicMod Q T) : IsPeriodicMod Q (S ∩ T) :=
  fun _ _ hxy ↦ and_congr (hS hxy) (hT hxy)

/-- Unions preserve periodicity modulo `Q`. -/
theorem isPeriodicMod_union {Q : (Ideal D)⁰} {S T : Set D}
    (hS : IsPeriodicMod Q S) (hT : IsPeriodicMod Q T) : IsPeriodicMod Q (S ∪ T) :=
  fun _ _ hxy ↦ or_congr (hS hxy) (hT hxy)

/-- Set differences preserve periodicity modulo `Q`. -/
theorem isPeriodicMod_sdiff {Q : (Ideal D)⁰} {S T : Set D}
    (hS : IsPeriodicMod Q S) (hT : IsPeriodicMod Q T) : IsPeriodicMod Q (S \ T) :=
  fun _ _ hxy ↦ and_congr (hS hxy) (hT hxy).not

/-- Arbitrary intersections preserve periodicity modulo `Q`. -/
theorem isPeriodicMod_iInter {ι : Type*} {Q : (Ideal D)⁰} {S : ι → Set D}
    (hS : ∀ i, IsPeriodicMod Q (S i)) : IsPeriodicMod Q (⋂ i, S i) :=
  fun _ _ hxy ↦ by simp only [Set.mem_iInter]; exact forall_congr' fun i ↦ hS i hxy

/-- Arbitrary unions preserve periodicity modulo `Q`. -/
theorem isPeriodicMod_iUnion {ι : Type*} {Q : (Ideal D)⁰} {S : ι → Set D}
    (hS : ∀ i, IsPeriodicMod Q (S i)) : IsPeriodicMod Q (⋃ i, S i) :=
  fun _ _ hxy ↦ by simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ hS i hxy

private lemma mk_image_compl_eq_compl {Q : (Ideal D)⁰} {S : Set D}
    (hS : IsPeriodicMod Q S) :
    Ideal.Quotient.mk (Q : Ideal D) '' Sᶜ = (Ideal.Quotient.mk (Q : Ideal D) '' S)ᶜ := by
  ext z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [Set.mem_image, Set.mem_compl_iff]
  constructor
  · rintro ⟨y, hyS, hyx⟩ ⟨w, hwS, hwx⟩
    exact hyS ((hS.mem_iff_of_mk_eq (hyx.trans hwx.symm)).mpr hwS)
  · intro hx
    refine ⟨x, fun hxS ↦ hx ⟨x, hxS, rfl⟩, rfl⟩

end PeriodicMod

section Periodic

/-- A subset `S ⊆ D` is periodic if it is periodic modulo some nonzero-divisor ideal `Q`. -/
def IsPeriodic (D : Type*) [CommRing D] (S : Set D) : Prop :=
  ∃ Q : (Ideal D)⁰, IsPeriodicMod Q S

/-- Definitional expansion of `Papers.arxiv_2610_35139.IsPeriodic`. -/
theorem isPeriodic_def (D : Type*) [CommRing D] (S : Set D) :
    IsPeriodic D S ↔ ∃ Q : (Ideal D)⁰, IsPeriodicMod Q S :=
  Iff.rfl

/-- The empty set is periodic. -/
@[simp]
theorem isPeriodic_empty (D : Type*) [CommRing D] : IsPeriodic D (∅ : Set D) :=
  ⟨1, isPeriodicMod_empty 1⟩

/-- The whole ring is periodic. -/
@[simp]
theorem isPeriodic_univ (D : Type*) [CommRing D] : IsPeriodic D (Set.univ : Set D) :=
  ⟨1, isPeriodicMod_univ 1⟩

section PeriodicOps

variable {D : Type*} [CommRing D]

/-- Periodicity modulo a specific `Q` implies `IsPeriodic`. -/
theorem IsPeriodicMod.isPeriodic {Q : (Ideal D)⁰} {S : Set D} (hS : IsPeriodicMod Q S) :
    IsPeriodic D S :=
  ⟨Q, hS⟩

/-- Every residue coset modulo `I : (Ideal D)⁰` is periodic. -/
theorem isPeriodic_coset (a : D) (I : (Ideal D)⁰) :
    IsPeriodic D (coset a (I : Ideal D)) :=
  ⟨I, isPeriodicMod_coset a I⟩

/-- Complements preserve periodicity. -/
theorem IsPeriodic.compl {S : Set D} (hS : IsPeriodic D S) : IsPeriodic D Sᶜ :=
  let ⟨Q, hQ⟩ := hS
  ⟨Q, isPeriodicMod_compl hQ⟩

/-- Equivalence between periodicity of `Sᶜ` and of `S`. -/
@[simp]
theorem isPeriodic_compl_iff (S : Set D) : IsPeriodic D Sᶜ ↔ IsPeriodic D S :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl, IsPeriodic.compl⟩

/-- Intersections preserve periodicity. -/
theorem IsPeriodic.inter {S T : Set D} (hS : IsPeriodic D S) (hT : IsPeriodic D T) :
    IsPeriodic D (S ∩ T) := by
  obtain ⟨Q₁, hQ₁⟩ := hS
  obtain ⟨Q₂, hQ₂⟩ := hT
  exact ⟨Q₁ * Q₂, isPeriodicMod_inter
    (isPeriodicMod_mono (Ideal.mul_le_left (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₁)
    (isPeriodicMod_mono (Ideal.mul_le_right (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₂)⟩

/-- Unions preserve periodicity. -/
theorem IsPeriodic.union {S T : Set D} (hS : IsPeriodic D S) (hT : IsPeriodic D T) :
    IsPeriodic D (S ∪ T) := by
  obtain ⟨Q₁, hQ₁⟩ := hS
  obtain ⟨Q₂, hQ₂⟩ := hT
  exact ⟨Q₁ * Q₂, isPeriodicMod_union
    (isPeriodicMod_mono (Ideal.mul_le_left (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₁)
    (isPeriodicMod_mono (Ideal.mul_le_right (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₂)⟩

/-- Set differences preserve periodicity. -/
theorem IsPeriodic.sdiff {S T : Set D} (hS : IsPeriodic D S) (hT : IsPeriodic D T) :
    IsPeriodic D (S \ T) := by
  obtain ⟨Q₁, hQ₁⟩ := hS
  obtain ⟨Q₂, hQ₂⟩ := hT
  exact ⟨Q₁ * Q₂, isPeriodicMod_sdiff
    (isPeriodicMod_mono (Ideal.mul_le_left (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₁)
    (isPeriodicMod_mono (Ideal.mul_le_right (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₂)⟩

/-- Finite indexed `Finset` unions preserve periodicity. -/
theorem isPeriodic_biUnion {ι : Type*} (s : Finset ι) {S : ι → Set D}
    (hS : ∀ i ∈ s, IsPeriodic D (S i)) : IsPeriodic D (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert]
    exact (hS a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

/-- Finite indexed unions preserve periodicity. -/
theorem isPeriodic_iUnion {ι : Type*} [Finite ι] {S : ι → Set D}
    (hS : ∀ i, IsPeriodic D (S i)) : IsPeriodic D (⋃ i, S i) := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  choose Q hQ using hS
  refine ⟨∏ i : ι, Q i, isPeriodicMod_iUnion fun i ↦ isPeriodicMod_mono ?_ (hQ i)⟩
  rw [SubmonoidClass.coe_finsetProd]
  exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))

/-- Finite indexed intersections preserve periodicity. -/
theorem isPeriodic_iInter {ι : Type*} [Finite ι] {S : ι → Set D}
    (hS : ∀ i, IsPeriodic D (S i)) : IsPeriodic D (⋂ i, S i) := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  choose Q hQ using hS
  refine ⟨∏ i : ι, Q i, isPeriodicMod_iInter fun i ↦ isPeriodicMod_mono ?_ (hQ i)⟩
  rw [SubmonoidClass.coe_finsetProd]
  exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))

end PeriodicOps

end Periodic

section PeriodicDensityDef

section ExplicitRing

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- The periodic density of `S ⊆ D` computed modulo `Q : (Ideal D)⁰`, defined as
`|S mod Q| / N(Q)`. -/
noncomputable def periodicDensityMod (Q : (Ideal D)⁰) (S : Set D) : ℝ :=
  (Nat.card ((Ideal.Quotient.mk (Q : Ideal D)) '' S) : ℝ) / (Ideal.absNorm (Q : Ideal D) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2610_35139.periodicDensityMod`. -/
theorem periodicDensityMod_def (Q : (Ideal D)⁰) (S : Set D) :
    periodicDensityMod Q S =
      (Nat.card ((Ideal.Quotient.mk (Q : Ideal D)) '' S) : ℝ) /
        (Ideal.absNorm (Q : Ideal D) : ℝ) :=
  rfl

/-- `periodicDensityMod` is always nonnegative. -/
theorem periodicDensityMod_nonneg (Q : (Ideal D)⁰) (S : Set D) :
    0 ≤ periodicDensityMod Q S := by
  rw [periodicDensityMod_def]
  positivity

/-- The periodic density modulo `Q` of the empty set is `0`. -/
@[simp]
theorem periodicDensityMod_empty (Q : (Ideal D)⁰) :
    periodicDensityMod Q (∅ : Set D) = 0 := by
  simp [periodicDensityMod_def]

/-- The periodic density modulo `I` of the coset `a + I` is `N(I)⁻¹`. -/
@[simp]
theorem periodicDensityMod_coset (a : D) (I : (Ideal D)⁰) :
    periodicDensityMod I (coset a (I : Ideal D)) = (Ideal.absNorm (I : Ideal D) : ℝ)⁻¹ := by
  have himg : Ideal.Quotient.mk (I : Ideal D) '' coset a (I : Ideal D) =
      {Ideal.Quotient.mk (I : Ideal D) a} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff, mem_coset, ← Ideal.Quotient.eq]
    constructor
    · rintro ⟨x, hxa, rfl⟩; exact hxa
    · rintro rfl; exact ⟨a, rfl, rfl⟩
  rw [periodicDensityMod_def, himg, Nat.card_coe_set_eq, Set.ncard_singleton, Nat.cast_one,
    one_div]

/-- `periodicDensityMod Q` is subadditive on binary unions. -/
theorem periodicDensityMod_union_le (Q : (Ideal D)⁰) (S T : Set D) :
    periodicDensityMod Q (S ∪ T) ≤ periodicDensityMod Q S + periodicDensityMod Q T := by
  have hpos : (0 : ℝ) ≤ Ideal.absNorm (Q : Ideal D) := Nat.cast_nonneg _
  rw [periodicDensityMod_def, periodicDensityMod_def, periodicDensityMod_def, ← add_div,
    Set.image_union, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  gcongr
  exact_mod_cast Set.ncard_union_le _ _

private lemma absNorm_coe_eq_natCard (Q : (Ideal D)⁰) :
    Ideal.absNorm (Q : Ideal D) = Nat.card (D ⧸ (Q : Ideal D)) := by
  have hne : (Q : Ideal D) ≠ ⊥ := by
    simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero Q.2
  rw [Ideal.absNorm_of_ne_bot hne, Submodule.cardQuot_apply]

end ExplicitRing

/-- The periodic density `d(S)` of a subset `S ⊆ D`, defined as `periodicDensityMod Q S` for any
modulus `Q : (Ideal D)⁰` modulo which `S` is periodic, and `0` if `S` is not periodic. -/
noncomputable def periodicDensity (D : Type*) [CommRing D] [IsDedekindDomain D]
    (S : Set D) : ℝ :=
  @dite ℝ (IsPeriodic D S) (Classical.propDecidable _)
    (fun h ↦ periodicDensityMod h.choose S) (fun _hn ↦ 0)

/-- Definitional expansion of `Papers.arxiv_2610_35139.periodicDensity`. -/
theorem periodicDensity_def (D : Type*) [CommRing D] [IsDedekindDomain D] (S : Set D) :
    periodicDensity D S =
      @dite ℝ (IsPeriodic D S) (Classical.propDecidable _)
        (fun h ↦ periodicDensityMod h.choose S) (fun _hn ↦ 0) :=
  rfl

section DensityBasic

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

/-- Non-periodic sets have periodic density `0` by convention. -/
theorem periodicDensity_eq_zero_of_not_isPeriodic {S : Set D} (hS : ¬ IsPeriodic D S) :
    periodicDensity D S = 0 := by
  rw [periodicDensity_def, dite_eq_right_of_eq_false (eq_false hS)]

/-- `periodicDensity` is always nonnegative. -/
theorem periodicDensity_nonneg (S : Set D) : 0 ≤ periodicDensity D S := by
  rw [periodicDensity_def]
  split_ifs with h
  · exact periodicDensityMod_nonneg h.choose S
  · exact le_rfl

/-- The periodic density of the empty set is `0`. -/
@[simp]
theorem periodicDensity_empty : periodicDensity D (∅ : Set D) = 0 := by
  rw [periodicDensity_def, dite_eq_left_of_eq_true (eq_true (isPeriodic_empty D)),
    periodicDensityMod_empty]

end DensityBasic

end PeriodicDensityDef

section PeriodicDensity

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private lemma natCard_preimage_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (g : A →+ B) (hg : Function.Surjective g) (t : Set B) :
    Nat.card (g ⁻¹' t) = Nat.card g.ker * Nat.card t := by
  let e : A ⧸ g.ker ≃+ B := QuotientAddGroup.quotientKerEquivOfSurjective g hg
  have hpre : g ⁻¹' t = QuotientAddGroup.mk ⁻¹' (e ⁻¹' t) := by
    ext x
    rfl
  rw [hpre, Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet g.ker (e ⁻¹' t)),
    Nat.card_prod, Nat.card_preimage_of_injective e.injective (by simp [e.surjective.range_eq])]

private lemma finite_quotient_of_nonZeroDivisors (Q : (Ideal D)⁰) :
    Finite (D ⧸ (Q : Ideal D)) :=
  Ring.HasFiniteQuotients.finiteQuotient (by
    simpa only [Submodule.zero_eq_bot] using nonZeroDivisors.ne_zero Q.2)

/-- Refining the period from `Q` to a smaller ideal `Q' ≤ Q` leaves `periodicDensityMod`
unchanged. -/
theorem periodicDensityMod_eq_of_le {Q' Q : (Ideal D)⁰} {S : Set D}
    (hQ : (Q' : Ideal D) ≤ (Q : Ideal D)) (hS : IsPeriodicMod Q S) :
    periodicDensityMod Q' S = periodicDensityMod Q S := by
  let f : D ⧸ (Q' : Ideal D) →+* D ⧸ (Q : Ideal D) := Ideal.Quotient.factor hQ
  have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hQ
  have himg : Ideal.Quotient.mk (Q' : Ideal D) '' S =
      f.toAddMonoidHom ⁻¹' (Ideal.Quotient.mk (Q : Ideal D) '' S) := by
    ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [Set.mem_image, Set.mem_preimage, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, f, Ideal.Quotient.factor_mk]
    constructor
    · rintro ⟨y, hyS, hyx⟩
      exact ⟨y, hyS, congrArg (Ideal.Quotient.factor hQ) hyx⟩
    · rintro ⟨y, hyS, hyx⟩
      exact ⟨x, (hS.mem_iff_of_mk_eq hyx).mp hyS, rfl⟩
  have hnum : Nat.card (Ideal.Quotient.mk (Q' : Ideal D) '' S) =
      Nat.card f.toAddMonoidHom.ker * Nat.card (Ideal.Quotient.mk (Q : Ideal D) '' S) := by
    rw [himg]
    exact natCard_preimage_addMonoidHom f.toAddMonoidHom hf_surj _
  have hden : Ideal.absNorm (Q' : Ideal D) =
      Nat.card f.toAddMonoidHom.ker * Ideal.absNorm (Q : Ideal D) := by
    rw [absNorm_coe_eq_natCard Q', absNorm_coe_eq_natCard Q,
      ← Nat.card_congr (Equiv.Set.univ (D ⧸ (Q' : Ideal D))),
      ← Nat.card_congr (Equiv.Set.univ (D ⧸ (Q : Ideal D))),
      ← Set.preimage_univ (f := f.toAddMonoidHom)]
    exact natCard_preimage_addMonoidHom f.toAddMonoidHom hf_surj Set.univ
  have hpos' : 0 < Ideal.absNorm (Q' : Ideal D) := Ideal.absNorm_pos_of_nonZeroDivisors Q'
  have hker_ne : Nat.card f.toAddMonoidHom.ker ≠ 0 := by
    intro h0
    rw [hden, h0, zero_mul] at hpos'
    exact lt_irrefl 0 hpos'
  have hker_real : (Nat.card f.toAddMonoidHom.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hker_ne
  rw [periodicDensityMod_def, periodicDensityMod_def, hnum, hden, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ hker_real]

/-- Any two nonzero-divisor ideals modulo which `S` is periodic yield the same periodic
density. -/
theorem periodicDensityMod_eq_of_isPeriodicMod {Q₁ Q₂ : (Ideal D)⁰} {S : Set D}
    (h₁ : IsPeriodicMod Q₁ S) (h₂ : IsPeriodicMod Q₂ S) :
    periodicDensityMod Q₁ S = periodicDensityMod Q₂ S := by
  have hle₁ : ((Q₁ * Q₂ : (Ideal D)⁰) : Ideal D) ≤ (Q₁ : Ideal D) :=
    Ideal.mul_le_left (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))
  have hle₂ : ((Q₁ * Q₂ : (Ideal D)⁰) : Ideal D) ≤ (Q₂ : Ideal D) :=
    Ideal.mul_le_right (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))
  rw [← periodicDensityMod_eq_of_le hle₁ h₁, ← periodicDensityMod_eq_of_le hle₂ h₂]

/-- If `S` is periodic modulo `Q`, then `periodicDensity D S = periodicDensityMod Q S`. -/
theorem periodicDensity_eq_periodicDensityMod {Q : (Ideal D)⁰} {S : Set D}
    (hS : IsPeriodicMod Q S) : periodicDensity D S = periodicDensityMod Q S := by
  have hper : IsPeriodic D S := ⟨Q, hS⟩
  rw [periodicDensity_def, dite_eq_left_of_eq_true (eq_true hper)]
  exact periodicDensityMod_eq_of_isPeriodicMod hper.choose_spec hS

/-- `periodicDensityMod Q S` is at most `1`. -/
theorem periodicDensityMod_le_one (Q : (Ideal D)⁰) (S : Set D) :
    periodicDensityMod Q S ≤ 1 := by
  have hfin : Finite (D ⧸ (Q : Ideal D)) := finite_quotient_of_nonZeroDivisors Q
  have hpos : (0 : ℝ) < Ideal.absNorm (Q : Ideal D) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors Q)
  rw [periodicDensityMod_def, div_le_one hpos, Nat.cast_le, Nat.card_coe_set_eq,
    absNorm_coe_eq_natCard]
  exact Set.ncard_le_card _

/-- The periodic density of any subset is at most `1`. -/
theorem periodicDensity_le_one (S : Set D) : periodicDensity D S ≤ 1 := by
  rw [periodicDensity_def]
  split_ifs with h
  · exact periodicDensityMod_le_one h.choose S
  · exact zero_le_one

/-- The periodic density modulo `Q` of the whole ring is `1`. -/
@[simp]
theorem periodicDensityMod_univ (Q : (Ideal D)⁰) :
    periodicDensityMod Q (Set.univ : Set D) = 1 := by
  have hpos : (Ideal.absNorm (Q : Ideal D) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors Q)).ne'
  rw [periodicDensityMod_def, Set.image_univ, Ideal.Quotient.mk_surjective.range_eq,
    Nat.card_coe_set_eq, Set.ncard_univ, ← absNorm_coe_eq_natCard, div_self hpos]

/-- The periodic density of the whole ring is `1`. -/
@[simp]
theorem periodicDensity_univ : periodicDensity D (Set.univ : Set D) = 1 := by
  rw [periodicDensity_eq_periodicDensityMod (isPeriodicMod_univ 1), periodicDensityMod_univ]

/-- For a `Q`-periodic subset `S ⊆ D`, `d_Q(Sᶜ) = 1 - d_Q(S)`. -/
theorem periodicDensityMod_compl {Q : (Ideal D)⁰} {S : Set D} (hS : IsPeriodicMod Q S) :
    periodicDensityMod Q Sᶜ = 1 - periodicDensityMod Q S := by
  have hfin : Finite (D ⧸ (Q : Ideal D)) := finite_quotient_of_nonZeroDivisors Q
  have hpos : (Ideal.absNorm (Q : Ideal D) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors Q)).ne'
  have hsum : (Ideal.Quotient.mk (Q : Ideal D) '' S).ncard +
      (Ideal.Quotient.mk (Q : Ideal D) '' Sᶜ).ncard = Ideal.absNorm (Q : Ideal D) := by
    rw [mk_image_compl_eq_compl hS, Set.ncard_add_ncard_compl, absNorm_coe_eq_natCard]
  rw [periodicDensityMod_def, periodicDensityMod_def, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, add_comm ((_ '' Sᶜ).ncard), hsum, div_self hpos]

/-- For a periodic subset `S ⊆ D`, `d(Sᶜ) = 1 - d(S)`. -/
theorem periodicDensity_compl {S : Set D} (hS : IsPeriodic D S) :
    periodicDensity D Sᶜ = 1 - periodicDensity D S := by
  obtain ⟨Q, hQ⟩ := hS
  rw [periodicDensity_eq_periodicDensityMod (isPeriodicMod_compl hQ),
    periodicDensity_eq_periodicDensityMod hQ, periodicDensityMod_compl hQ]

/-- The periodic density of a residue coset `a + I` is `N(I)⁻¹`. -/
@[simp]
theorem periodicDensity_coset (a : D) (I : (Ideal D)⁰) :
    periodicDensity D (coset a (I : Ideal D)) = (Ideal.absNorm (I : Ideal D) : ℝ)⁻¹ := by
  rw [periodicDensity_eq_periodicDensityMod (isPeriodicMod_coset a I), periodicDensityMod_coset]

/-- Monotonicity of `periodicDensityMod Q` with respect to set inclusion. -/
theorem periodicDensityMod_mono (Q : (Ideal D)⁰) {S T : Set D} (hST : S ⊆ T) :
    periodicDensityMod Q S ≤ periodicDensityMod Q T := by
  have hfin : Finite (D ⧸ (Q : Ideal D)) := finite_quotient_of_nonZeroDivisors Q
  have hpos : (0 : ℝ) ≤ Ideal.absNorm (Q : Ideal D) := Nat.cast_nonneg _
  rw [periodicDensityMod_def, periodicDensityMod_def]
  gcongr
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (Set.image_mono hST)

/-- Monotonicity of periodic density for periodic sets. -/
theorem periodicDensity_mono {S T : Set D} (hS : IsPeriodic D S) (hT : IsPeriodic D T)
    (hST : S ⊆ T) : periodicDensity D S ≤ periodicDensity D T := by
  obtain ⟨Q₁, hQ₁⟩ := hS
  obtain ⟨Q₂, hQ₂⟩ := hT
  have hQ₁' : IsPeriodicMod (Q₁ * Q₂) S :=
    isPeriodicMod_mono (Ideal.mul_le_left (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₁
  have hQ₂' : IsPeriodicMod (Q₁ * Q₂) T :=
    isPeriodicMod_mono (Ideal.mul_le_right (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₂
  rw [periodicDensity_eq_periodicDensityMod hQ₁', periodicDensity_eq_periodicDensityMod hQ₂']
  exact periodicDensityMod_mono (Q₁ * Q₂) hST

/-- Finite subadditivity of periodic density for periodic sets. -/
theorem periodicDensity_union_le {S T : Set D} (hS : IsPeriodic D S) (hT : IsPeriodic D T) :
    periodicDensity D (S ∪ T) ≤ periodicDensity D S + periodicDensity D T := by
  obtain ⟨Q₁, hQ₁⟩ := hS
  obtain ⟨Q₂, hQ₂⟩ := hT
  have hQ₁' : IsPeriodicMod (Q₁ * Q₂) S :=
    isPeriodicMod_mono (Ideal.mul_le_left (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₁
  have hQ₂' : IsPeriodicMod (Q₁ * Q₂) T :=
    isPeriodicMod_mono (Ideal.mul_le_right (I := (Q₁ : Ideal D)) (J := (Q₂ : Ideal D))) hQ₂
  rw [periodicDensity_eq_periodicDensityMod (isPeriodicMod_union hQ₁' hQ₂'),
    periodicDensity_eq_periodicDensityMod hQ₁', periodicDensity_eq_periodicDensityMod hQ₂']
  exact periodicDensityMod_union_le (Q₁ * Q₂) S T

/-- Subadditivity of periodic density over finite unions of periodic sets. -/
theorem periodicDensity_iUnion_le {ι : Type*} [Fintype ι] {S : ι → Set D}
    (hS : ∀ i, IsPeriodic D (S i)) :
    periodicDensity D (⋃ i, S i) ≤ ∑ i, periodicDensity D (S i) := by
  classical
  have hbi : ∀ s : Finset ι,
      periodicDensity D (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, periodicDensity D (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      have hUs : IsPeriodic D (⋃ i ∈ s, S i) :=
        isPeriodic_biUnion s fun i _hi ↦ hS i
      refine (periodicDensity_union_le (hS a) hUs).trans ?_
      gcongr
  simpa only [Finset.mem_univ, Set.iUnion_true] using hbi Finset.univ

end PeriodicDensity

section Covering

section Uncovered

variable {D Λ : Type*} [CommRing D]

/-- The uncovered set `D \ ⋃ λ, (a_λ + I_λ)` left by a family of residue cosets. -/
def uncoveredSet (a : Λ → D) (I : Λ → (Ideal D)⁰) : Set D :=
  Set.univ \ ⋃ l : Λ, coset (a l) (I l : Ideal D)

/-- Definitional expansion of `Papers.arxiv_2610_35139.uncoveredSet`. -/
theorem uncoveredSet_def (a : Λ → D) (I : Λ → (Ideal D)⁰) :
    uncoveredSet a I = Set.univ \ ⋃ l : Λ, coset (a l) (I l : Ideal D) :=
  rfl

/-- Membership characterization for the uncovered set `uncoveredSet a I`. -/
@[simp, grind =]
theorem mem_uncoveredSet_iff (a : Λ → D) (I : Λ → (Ideal D)⁰) (x : D) :
    x ∈ uncoveredSet a I ↔ ∀ l : Λ, x - a l ∉ (I l : Ideal D) := by
  simp [uncoveredSet_def]

/-- The uncovered set equals the complement of the union of cosets. -/
theorem uncoveredSet_eq_compl_iUnion (a : Λ → D) (I : Λ → (Ideal D)⁰) :
    uncoveredSet a I = (⋃ l : Λ, coset (a l) (I l : Ideal D))ᶜ := by
  rw [uncoveredSet_def, Set.compl_eq_univ_sdiff]

end Uncovered

section CoveringLcm

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Finite Λ]

/-- The least common multiple `⋂_{λ ∈ Λ} I_λ` of a finite family of nonzero ideals in a
Dedekind domain, packaged in `(Ideal D)⁰`. -/
def coveringLcm (I : Λ → (Ideal D)⁰) : (Ideal D)⁰ :=
  ⟨⨅ l : Λ, (I l : Ideal D), by
    have hfin : Fintype Λ := Fintype.ofFinite Λ
    rw [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot]
    have hprod_ne : (∏ l : Λ, (I l : Ideal D)) ≠ ⊥ := by
      rw [← SubmonoidClass.coe_finsetProd, ← Submodule.zero_eq_bot]
      exact nonZeroDivisors.ne_zero (∏ l : Λ, I l).2
    have hprod_le : (∏ l : Λ, (I l : Ideal D)) ≤ ⨅ l : Λ, (I l : Ideal D) :=
      le_iInf fun l ↦ Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ l))
    exact ne_bot_of_le_ne_bot hprod_ne hprod_le⟩

/-- Coercion of `coveringLcm I` to `Ideal D`. -/
@[simp, grind =]
theorem coe_coveringLcm (I : Λ → (Ideal D)⁰) :
    ((coveringLcm I : (Ideal D)⁰) : Ideal D) = ⨅ l : Λ, (I l : Ideal D) :=
  rfl

/-- `coveringLcm I` is contained in each modulus ideal `I l`. -/
theorem coveringLcm_le (I : Λ → (Ideal D)⁰) (l : Λ) :
    (coveringLcm I : Ideal D) ≤ (I l : Ideal D) :=
  iInf_le (fun j ↦ (I j : Ideal D)) l

/-- Each modulus ideal `I l` divides `coveringLcm I`. -/
theorem coveringLcm_dvd (I : Λ → (Ideal D)⁰) (l : Λ) :
    (I l : Ideal D) ∣ (coveringLcm I : Ideal D) :=
  Ideal.dvd_iff_le.mpr (coveringLcm_le I l)

/-- An ideal is contained in `coveringLcm I` iff it is contained in each `I l`. -/
theorem le_coveringLcm_iff (I : Λ → (Ideal D)⁰) (J : Ideal D) :
    J ≤ (coveringLcm I : Ideal D) ↔ ∀ l : Λ, J ≤ (I l : Ideal D) := by
  rw [coe_coveringLcm, le_iInf_iff]

/-- The uncovered set of a finite covering family is periodic modulo `coveringLcm I`. -/
theorem isPeriodicMod_uncoveredSet (a : Λ → D) (I : Λ → (Ideal D)⁰) :
    IsPeriodicMod (coveringLcm I) (uncoveredSet a I) := by
  rw [uncoveredSet_def]
  refine isPeriodicMod_sdiff (isPeriodicMod_univ _) (isPeriodicMod_iUnion fun l ↦ ?_)
  exact isPeriodicMod_mono (coveringLcm_le I l) (isPeriodicMod_coset (a l) (I l))

/-- The uncovered set of a finite covering family is periodic. -/
theorem isPeriodic_uncoveredSet (a : Λ → D) (I : Λ → (Ideal D)⁰) :
    IsPeriodic D (uncoveredSet a I) :=
  ⟨coveringLcm I, isPeriodicMod_uncoveredSet a I⟩

/-- Relation between the periodic density of the uncovered set and the covered union. -/
theorem periodicDensity_uncoveredSet [Ring.HasFiniteQuotients D]
    (a : Λ → D) (I : Λ → (Ideal D)⁰) :
    periodicDensity D (uncoveredSet a I) =
      1 - periodicDensity D (⋃ l : Λ, coset (a l) (I l : Ideal D)) := by
  rw [uncoveredSet_eq_compl_iUnion]
  exact periodicDensity_compl (isPeriodic_iUnion fun l ↦ isPeriodic_coset (a l) (I l))

end CoveringLcm

section CoveringDensity

variable {D Λ : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D] [Fintype Λ]

/-- Union bound for the covered density `1 - d(R)` of a finite family of residue classes. -/
theorem one_sub_periodicDensity_uncoveredSet_le (a : Λ → D) (I : Λ → (Ideal D)⁰) :
    1 - periodicDensity D (uncoveredSet a I) ≤
      ∑ l : Λ, (Ideal.absNorm (I l : Ideal D) : ℝ)⁻¹ := by
  rw [periodicDensity_uncoveredSet, sub_sub_cancel]
  refine (periodicDensity_iUnion_le fun l ↦ isPeriodic_coset (a l) (I l)).trans_eq ?_
  refine Finset.sum_congr rfl fun l _hl ↦ ?_
  rw [periodicDensity_coset]

end CoveringDensity

section Multiplicity

variable {D Λ : Type*} [CommRing D] [Fintype Λ]

/-- The multiplicity `max_I #{λ : I_λ = I}` of a finite family of ideal moduli. -/
noncomputable def coveringMultiplicity (I : Λ → (Ideal D)⁰) : ℕ :=
  Finset.univ.sup fun l₀ : Λ ↦ Nat.card {l : Λ // I l = I l₀}

/-- Definitional expansion of `Papers.arxiv_2610_35139.coveringMultiplicity`. -/
theorem coveringMultiplicity_def (I : Λ → (Ideal D)⁰) :
    coveringMultiplicity I = Finset.univ.sup fun l₀ : Λ ↦ Nat.card {l : Λ // I l = I l₀} :=
  rfl

/-- Characterization of `coveringMultiplicity I ≤ s` in terms of fiber cardinalities. -/
theorem coveringMultiplicity_le_iff (I : Λ → (Ideal D)⁰) (s : ℕ) :
    coveringMultiplicity I ≤ s ↔ ∀ J : (Ideal D)⁰, Nat.card {l : Λ // I l = J} ≤ s := by
  rw [coveringMultiplicity_def, Finset.sup_le_iff]
  constructor
  · intro h J
    by_cases hJ : ∃ l₀ : Λ, I l₀ = J
    · obtain ⟨l₀, rfl⟩ := hJ
      exact h l₀ (Finset.mem_univ l₀)
    · have hemp : IsEmpty {l : Λ // I l = J} := ⟨fun ⟨l, hl⟩ ↦ hJ ⟨l, hl⟩⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le s
  · intro h l₀ _
    exact h (I l₀)

/-- Expression of `coveringMultiplicity` as a supremum over `Finset.univ.image I`. -/
theorem coveringMultiplicity_eq_sup_card [DecidableEq ((Ideal D)⁰)] (I : Λ → (Ideal D)⁰) :
    coveringMultiplicity I =
      (Finset.univ.image I).sup fun J ↦ (Finset.univ.filter fun l ↦ I l = J).card := by
  rw [coveringMultiplicity_def]
  refine le_antisymm (Finset.sup_le fun l₀ _ ↦ ?_) (Finset.sup_le fun J hJ ↦ ?_)
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.le_sup (f := fun J ↦ (Finset.univ.filter fun l ↦ I l = J).card)
      (Finset.mem_image_of_mem I (Finset.mem_univ l₀))
  · obtain ⟨l₀, _, rfl⟩ := Finset.mem_image.mp hJ
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Finset.le_sup (f := fun l₀ : Λ ↦ Nat.card {l : Λ // I l = I l₀}) (Finset.mem_univ l₀)

/-- Characterization of `coveringMultiplicity I ≤ s` via `Finset.filter` cardinalities. -/
theorem coveringMultiplicity_le_iff_card_filter [DecidableEq ((Ideal D)⁰)]
    (I : Λ → (Ideal D)⁰) (s : ℕ) :
    coveringMultiplicity I ≤ s ↔
      ∀ J : (Ideal D)⁰, (Finset.univ.filter fun l ↦ I l = J).card ≤ s := by
  rw [coveringMultiplicity_le_iff]
  refine forall_congr' fun J ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every fiber `Finset.univ.filter (fun l ↦ I l = J)` has cardinality at most
`coveringMultiplicity I`. -/
theorem card_filter_le_coveringMultiplicity (I : Λ → (Ideal D)⁰) (J : (Ideal D)⁰)
    [DecidablePred fun l ↦ I l = J] :
    (Finset.univ.filter fun l ↦ I l = J).card ≤ coveringMultiplicity I := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (coveringMultiplicity_le_iff I (coveringMultiplicity I)).mp le_rfl J

/-- A family of ideal moduli has multiplicity at most `1` if and only if the moduli are pairwise
distinct. -/
theorem coveringMultiplicity_le_one_iff_injective (I : Λ → (Ideal D)⁰) :
    coveringMultiplicity I ≤ 1 ↔ Function.Injective I := by
  classical
  rw [coveringMultiplicity_le_iff]
  constructor
  · intro h l₁ l₂ hl
    have hcard : Nat.card {l : Λ // I l = I l₁} ≤ 1 := h (I l₁)
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hcard
    exact congrArg Subtype.val (@Subsingleton.elim _ hcard ⟨l₁, rfl⟩ ⟨l₂, hl.symm⟩)
  · intro hinj J
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
    exact ⟨fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ Subtype.ext (hinj (hl₁.trans hl₂.symm))⟩

/-- `coveringMultiplicity I` vanishes if and only if the index type `Λ` is empty. -/
theorem coveringMultiplicity_eq_zero_iff (I : Λ → (Ideal D)⁰) :
    coveringMultiplicity I = 0 ↔ IsEmpty Λ := by
  rw [← Nat.le_zero, coveringMultiplicity_le_iff]
  constructor
  · intro h
    refine ⟨fun l ↦ ?_⟩
    have hpos : 0 < Nat.card {l' : Λ // I l' = I l} :=
      Nat.card_pos_iff.mpr ⟨⟨l, rfl⟩, inferInstance⟩
    exact (Nat.lt_of_lt_of_le hpos (h (I l))).false
  · intro hemp J
    have hempSub : IsEmpty {l : Λ // I l = J} := ⟨fun ⟨l, _⟩ ↦ hemp.false l⟩
    rw [Nat.card_of_isEmpty]

/-- A nonempty family of ideal moduli has positive multiplicity. -/
theorem coveringMultiplicity_pos_of_nonempty [Nonempty Λ] (I : Λ → (Ideal D)⁰) :
    0 < coveringMultiplicity I :=
  Nat.pos_of_ne_zero (mt (coveringMultiplicity_eq_zero_iff I).mp (@not_isEmpty_of_nonempty Λ _))

end Multiplicity

end Covering

end Papers.arxiv_2610_35139

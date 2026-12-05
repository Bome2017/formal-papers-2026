module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Karthik, Peter J. Cameron, Krishnan
   Paramasivam, "On modular balanced partition designs", arXiv:2607.18087,
   https://arxiv.org/abs/2607.18087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.List
public import Papers.arxiv_2607_18087.NecessaryConditions

import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

/-!
# Isomorphisms, Automorphisms, and Cyclic Development of MBPDs

This module formalizes the first part of Section 5 (`main.tex`
lines 1523–1681) of S. Karthik, P. J. Cameron, and K. Paramasivam, *On modular balanced
partition designs* (`arXiv:2607.18087`): isomorphisms and automorphism groups of integer and
modular MBPDs, concrete `(9, 3, 3)` examples, the block-permutation action, and regular cyclic
development.

## Main declarations

- `Papers.arxiv_2607_18087.IsIntMBPDIso`, `Papers.arxiv_2607_18087.IsZModMBPDIso`:
  isomorphism predicates for integer and modular MBPDs (Definition 5.1).
- `Papers.arxiv_2607_18087.IsIntMBPD.of_isomorphism`,
  `Papers.arxiv_2607_18087.IsZModMBPD.of_perm`: transport of the MBPD axioms under
  ground-set bijections preserving modular block-sum invariants.
- `Papers.arxiv_2607_18087.example52`, `Papers.arxiv_2607_18087.example52ShiftOne`,
  `Papers.arxiv_2607_18087.example52_iso_shiftOne`,
  `Papers.arxiv_2607_18087.example52_shiftOne_not_aut`,
  `Papers.arxiv_2607_18087.example52_tau84_mem_aut`,
  `Papers.arxiv_2607_18087.note53_shiftThree_not_iso`: Example 5.2 and Note 5.3 over `ZMod 9`.
- `Papers.arxiv_2607_18087.intMBPDAut`, `Papers.arxiv_2607_18087.zmodMBPDAut`,
  `Papers.arxiv_2607_18087.card_perm_ground`, `Papers.arxiv_2607_18087.card_perm_zmod`,
  `Papers.arxiv_2607_18087.card_intMBPDAut_dvd_factorial`,
  `Papers.arxiv_2607_18087.card_zmodMBPDAut_dvd_factorial`:
  automorphism groups as subgroups of `Equiv.Perm` (Theorem 5.5 and Corollary 5.6).
- `Papers.arxiv_2607_18087.example57`, `Papers.arxiv_2607_18087.example52_iso_example57`,
  `Papers.arxiv_2607_18087.example57_printed_cycle_counterexample`: Example 5.7 over `ZMod 9`,
  including an explicit isomorphism witness and disproof of the misprinted cycle notation.
- `Papers.arxiv_2607_18087.zmodMBPDAut_blockHom`,
  `Papers.arxiv_2607_18087.zmodMBPDAut_blockHom_injective`: Lemma 5.8 embedding of the
  automorphism group into `Equiv.Perm M.rowBlocks × Equiv.Perm M.colBlocks`.
- `Papers.arxiv_2607_18087.zmodMBPD_cyclic_development`: Theorem 5.9 cyclic orbit
  reconstruction under a regular cyclic automorphism subgroup `⟨τ⟩`.

## Source correspondence

- `main.tex` (`arXiv:2607.18087`):
  - Section 5, Definition 5.1 (L1525–1534): `IsIntMBPDIso`, `IsZModMBPDIso`.
  - Section 5, Example 5.2 (L1536–1546): `example52`, `example52ShiftOne`,
    `example52_iso_shiftOne`, `example52_shiftOne_not_aut`, `example52_tau84_mem_aut`.
  - Section 5, Note 5.3 (L1549–1551): `note53_shiftThree_not_iso`.
  - Section 5, Note 5.4 (L1552–1570): `List.formPerm` cycle representation (`zmod_cycle_formPerm`).
  - Section 5, Theorem 5.5 & Corollary 5.6 (`\label{cor3}`, L1573–1604): `intMBPDAut`,
    `zmodMBPDAut`, `card_perm_ground`, `card_perm_zmod`, `card_intMBPDAut_dvd_factorial`,
    `card_zmodMBPDAut_dvd_factorial`.
  - Section 5, Example 5.7 (L1606–1616): `example57`, `example52_iso_example57`,
    `example57_printed_cycle_counterexample`.
  - Section 5, Lemma 5.8 (`\label{lem:aut-action-blocks}`, L1621–1628): `zmodMBPDAut_blockHom`,
    `zmodMBPDAut_blockHom_injective`.
  - Section 5, Theorem 5.9 (`\label{thm:development}`, L1634–1681):
    `IsRegularPermAction`, `zmodMBPD_cyclic_development`.

## Formalization Notes

- Example 5.2 (L1545): `ψ(x) = x + 1 (mod 9)` sends `example52` to `example52ShiftOne`
  (preserving `𝒜` and shifting `ℬ` to `{{1,2,0},{4,5,6},{7,8,3}}`), which is an isomorphism
  between distinct MBPDs, **not** an automorphism of `example52` since `{0, 1, 2} ∉ ℬ`
  (`example52_shiftOne_not_aut`); nontrivial automorphisms exist, e.g. `x ↦ 8x + 4`.
- Example 5.7 (L1608–1609): the printed permutations write one-line value tuples inside
  cycle parentheses and reverse composition order; as cycles (`List.formPerm`), the printed
  strings fail to map `example52` to `example57` (`example57_printed_cycle_counterexample`),
  while the true one-line map `x ↦ [3, 4, 0, 5, 6, 7, 1, 2, 8][x]` (cycle `(0 3 5 7 2)(1 4 6)`)
  is a genuine isomorphism (`example52_iso_example57`).
- Theorem 5.9 proof (L1665): the claim that every block orbit under a regular point-cyclic
  subgroup `⟨τ⟩` has size `ν` holds only when block stabilizers are trivial (for instance,
  when `x ↦ x + 1` stabilizes a design on `ZMod 15` with `κ = 3`, row-block orbits have size
  `3 < 15`), although the set-union orbit reconstruction statement in
  `zmodMBPD_cyclic_development` remains completely valid.
-/

public section

open Finset

namespace Papers.arxiv_2607_18087

/-! ### Definition 5.1: Isomorphisms of Integer and Modular MBPDs -/

private lemma map_subtype_val_image {X Y : Finset ℤ}
    (ψ : {x : ℤ // x ∈ X} ≃ {y : ℤ // y ∈ Y}) {A : Finset ℤ} (hA : A ⊆ X) :
    let im : Finset ℤ := (A.subtype (· ∈ X)).image (fun x ↦ (ψ x : ℤ))
    im ⊆ Y ∧ #im = #A := by
  intro im
  have hsub : im ⊆ Y := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (ψ x).2
  have hinj : Function.Injective (fun x : {x : ℤ // x ∈ X} ↦ (ψ x : ℤ)) :=
    fun x₁ x₂ h ↦ ψ.injective (Subtype.ext h)
  have hcard_sub : #(A.subtype (· ∈ X)) = #A := by
    rw [Finset.card_subtype]
    have hfilt : A.filter (· ∈ X) = A := Finset.filter_true_of_mem (fun x hx ↦ hA hx)
    rw [hfilt]
  refine ⟨hsub, ?_⟩
  rw [Finset.card_image_of_injective _ hinj, hcard_sub]

/-- Transport of a block `A ⊆ X` along a ground-set bijection
`ψ : {x : ℤ // x ∈ X} ≃ {y : ℤ // y ∈ Y}`. -/
def intBlockImage {X Y : Finset ℤ} (ψ : {x : ℤ // x ∈ X} ≃ {y : ℤ // y ∈ Y})
    (A : Finset ℤ) : Finset ℤ :=
  (A.subtype (· ∈ X)).image (fun x ↦ (ψ x : ℤ))

@[simp]
lemma mem_intBlockImage {X Y : Finset ℤ} (ψ : {x : ℤ // x ∈ X} ≃ {y : ℤ // y ∈ Y})
    {A : Finset ℤ} {y : ℤ} :
    y ∈ intBlockImage ψ A ↔ ∃ x ∈ A, ∃ hx : x ∈ X, (ψ ⟨x, hx⟩ : ℤ) = y := by
  simp only [intBlockImage, mem_image, mem_subtype]
  constructor
  · rintro ⟨⟨x, hx⟩, hxA, rfl⟩; exact ⟨x, hxA, hx, rfl⟩
  · rintro ⟨x, hxA, hx, rfl⟩; exact ⟨⟨x, hx⟩, hxA, rfl⟩

lemma intBlockImage_one {X : Finset ℤ} {A : Finset ℤ} (hA : A ⊆ X) :
    intBlockImage (1 : Equiv.Perm {x : ℤ // x ∈ X}) A = A := by
  ext z
  simp only [mem_intBlockImage, Equiv.Perm.one_apply]
  exact ⟨fun ⟨x, hxA, _, hxz⟩ ↦ hxz ▸ hxA, fun hzA ↦ ⟨z, hzA, hA hzA, rfl⟩⟩

lemma intBlockImage_mul {X : Finset ℤ} (ψ₁ ψ₂ : Equiv.Perm {x : ℤ // x ∈ X})
    {A : Finset ℤ} :
    intBlockImage (ψ₁ * ψ₂) A = intBlockImage ψ₁ (intBlockImage ψ₂ A) := by
  ext z
  simp only [mem_intBlockImage, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨x, hxA, hxX, rfl⟩
    exact ⟨(ψ₂ ⟨x, hxX⟩ : ℤ), ⟨x, hxA, hxX, rfl⟩, (ψ₂ ⟨x, hxX⟩).2, rfl⟩
  · rintro ⟨y, ⟨x, hxA, hxX, hy⟩, hyX, rfl⟩
    have hy_eq : (⟨y, hyX⟩ : {z // z ∈ X}) = ψ₂ ⟨x, hxX⟩ := Subtype.ext hy.symm
    exact ⟨x, hxA, hxX, by rw [hy_eq]⟩

/-- Definition 5.1 (integer MBPD isomorphism): given finite sets `X, Y : Finset ℤ` and block
families `𝒜, ℬ` and `𝒞, 𝒟`, a bijection `ψ : {x : ℤ // x ∈ X} ≃ {y : ℤ // y ∈ Y}` is an
isomorphism from `(X, 𝒜, ℬ)` to `(Y, 𝒞, 𝒟)` if every block of `𝒜` and `ℬ` lies in `X` and
transporting `𝒜` (resp. `ℬ`) along `ψ` yields `𝒞` (resp. `𝒟`). -/
def IsIntMBPDIso {X Y : Finset ℤ} (ψ : {x : ℤ // x ∈ X} ≃ {y : ℤ // y ∈ Y})
    (𝒜 ℬ 𝒞 𝒟 : Finset (Finset ℤ)) : Prop :=
  (∀ A ∈ 𝒜, A ⊆ X) ∧ (∀ B ∈ ℬ, B ⊆ X) ∧
  𝒜.image (intBlockImage ψ) = 𝒞 ∧ ℬ.image (intBlockImage ψ) = 𝒟

lemma isIntMBPDIso_def {X Y : Finset ℤ} (ψ : {x : ℤ // x ∈ X} ≃ {y : ℤ // y ∈ Y})
    (𝒜 ℬ 𝒞 𝒟 : Finset (Finset ℤ)) :
    IsIntMBPDIso ψ 𝒜 ℬ 𝒞 𝒟 ↔
      (∀ A ∈ 𝒜, A ⊆ X) ∧ (∀ B ∈ ℬ, B ⊆ X) ∧
      𝒜.image (intBlockImage ψ) = 𝒞 ∧ ℬ.image (intBlockImage ψ) = 𝒟 :=
  Iff.rfl

/-- Every isomorphism `ψ` of `IsIntMBPD ν κ lam X 𝒜 ℬ` onto `(Y, 𝒞, 𝒟)` preserves ground
cardinality, block partitions, block sizes, and unit block intersections; when `ψ` also preserves
the modular block-sum sets, `(Y, 𝒞, 𝒟)` is an `IsIntMBPD ν κ lam`. -/
theorem IsIntMBPD.of_isomorphism {ν κ lam : ℕ} {X Y : Finset ℤ}
    {𝒜 ℬ 𝒞 𝒟 : Finset (Finset ℤ)} (hM : IsIntMBPD ν κ lam X 𝒜 ℬ)
    (ψ : {x : ℤ // x ∈ X} ≃ {y : ℤ // y ∈ Y}) (hiso : IsIntMBPDIso ψ 𝒜 ℬ 𝒞 𝒟)
    (hsumA : 𝒞.image (fun C ↦ (∑ c ∈ C, c) % (ν : ℤ)) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ)))
    (hsumB : 𝒟.image (fun D ↦ (∑ d ∈ D, d) % (ν : ℤ)) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ℤ) % (ν : ℤ))) :
    IsIntMBPD ν κ lam Y 𝒞 𝒟 := by
  classical
  have hinj_pt : Function.Injective (fun x : {x : ℤ // x ∈ X} ↦ (ψ x : ℤ)) :=
    fun x₁ x₂ h ↦ ψ.injective (Subtype.ext h)
  have hmap_injOn : ∀ {ℱ : Finset (Finset ℤ)}, (∀ A ∈ ℱ, A ⊆ X) →
      (ℱ : Set (Finset ℤ)).InjOn (intBlockImage ψ) := by
    intro ℱ hℱ A₁ hA₁ A₂ hA₂ hEq
    ext x
    constructor
    · intro hx₁
      have hxX : x ∈ X := hℱ A₁ hA₁ hx₁
      have hym : (ψ ⟨x, hxX⟩ : ℤ) ∈ intBlockImage ψ A₂ := by
        rw [← hEq]
        exact (mem_intBlockImage ψ).mpr ⟨x, hx₁, hxX, rfl⟩
      obtain ⟨x', hx'₂, hx'X, hxeq⟩ := (mem_intBlockImage ψ).mp hym
      have : (⟨x', hx'X⟩ : {z // z ∈ X}) = ⟨x, hxX⟩ := hinj_pt hxeq
      cases this
      exact hx'₂
    · intro hx₂
      have hxX : x ∈ X := hℱ A₂ hA₂ hx₂
      have hym : (ψ ⟨x, hxX⟩ : ℤ) ∈ intBlockImage ψ A₁ := by
        rw [hEq]
        exact (mem_intBlockImage ψ).mpr ⟨x, hx₂, hxX, rfl⟩
      obtain ⟨x', hx'₁, hx'X, hxeq⟩ := (mem_intBlockImage ψ).mp hym
      have : (⟨x', hx'X⟩ : {z // z ∈ X}) = ⟨x, hxX⟩ := hinj_pt hxeq
      cases this
      exact hx'₁
  rcases hiso with ⟨_, _, rfl, rfl⟩
  have hcardX : #X = #Y := by
    rw [← Fintype.card_coe X, ← Fintype.card_coe Y]
    exact Fintype.card_congr ψ
  rw [isIntMBPD_def]
  refine ⟨hM.pos_kappa, hM.pos_lambda, hM.nu_eq, hcardX.symm.trans hM.card_ground,
    ?_, ?_, ?_, ?_, hsumA, ?_, ?_, ?_, ?_, hsumB, ?_⟩
  · rw [Finset.card_image_of_injOn (hmap_injOn (fun _ hA ↦ hM.subset_ground_of_mem_rowBlocks hA)),
      hM.card_rowBlocks]
  · intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
    have h := map_subtype_val_image ψ (hM.subset_ground_of_mem_rowBlocks hA)
    exact ⟨h.1, h.2.trans (hM.card_block_of_mem_rowBlocks hA)⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hC₁
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hC₂
    have hneA : A₁ ≠ A₂ := fun h ↦ hne (congrArg (intBlockImage ψ) h)
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    obtain ⟨x₁, hx₁, hx₁X, rfl⟩ := (mem_intBlockImage ψ).mp hy₁
    obtain ⟨x₂, hx₂, hx₂X, hxeq⟩ := (mem_intBlockImage ψ).mp hy₂
    have hx : x₁ = x₂ := (congrArg Subtype.val (hinj_pt hxeq)).symm
    subst hx
    exact Finset.disjoint_left.mp (hM.pairwiseDisjoint_rowBlocks hA₁ hA₂ hneA) hx₁ hx₂
  · ext y
    simp only [mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
      exact (map_subtype_val_image ψ (hM.subset_ground_of_mem_rowBlocks hA)).1 hy
    · intro hyY
      let x := ψ.symm ⟨y, hyY⟩
      have hxX : (x : ℤ) ∈ X := x.2
      have hxb : (x : ℤ) ∈ 𝒜.biUnion id := hM.biUnion_rowBlocks ▸ hxX
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hxb
      refine ⟨intBlockImage ψ A, ⟨A, hA, rfl⟩, ?_⟩
      refine (mem_intBlockImage ψ).mpr ⟨x, hxA, hxX, ?_⟩
      simp [x]
  · rw [Finset.card_image_of_injOn (hmap_injOn (fun _ hB ↦ hM.subset_ground_of_mem_colBlocks hB)),
      hM.card_colBlocks]
  · intro D hD
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hD
    have h := map_subtype_val_image ψ (hM.subset_ground_of_mem_colBlocks hB)
    exact ⟨h.1, h.2.trans (hM.card_block_of_mem_colBlocks hB)⟩
  · intro D₁ hD₁ D₂ hD₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hD₁
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hD₂
    have hneB : B₁ ≠ B₂ := fun h ↦ hne (congrArg (intBlockImage ψ) h)
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    obtain ⟨x₁, hx₁, hx₁X, rfl⟩ := (mem_intBlockImage ψ).mp hy₁
    obtain ⟨x₂, hx₂, hx₂X, hxeq⟩ := (mem_intBlockImage ψ).mp hy₂
    have hx : x₁ = x₂ := (congrArg Subtype.val (hinj_pt hxeq)).symm
    subst hx
    exact Finset.disjoint_left.mp (hM.pairwiseDisjoint_colBlocks hB₁ hB₂ hneB) hx₁ hx₂
  · ext y
    simp only [mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hy⟩
      exact (map_subtype_val_image ψ (hM.subset_ground_of_mem_colBlocks hB)).1 hy
    · intro hyY
      let x := ψ.symm ⟨y, hyY⟩
      have hxX : (x : ℤ) ∈ X := x.2
      have hxb : (x : ℤ) ∈ ℬ.biUnion id := hM.biUnion_colBlocks ▸ hxX
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hxb
      refine ⟨intBlockImage ψ B, ⟨B, hB, rfl⟩, ?_⟩
      refine (mem_intBlockImage ψ).mpr ⟨x, hxB, hxX, ?_⟩
      simp [x]
  · intro C hC D hD
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hD
    have hinter : intBlockImage ψ A ∩ intBlockImage ψ B = intBlockImage ψ (A ∩ B) := by
      ext y
      simp only [mem_inter]
      constructor
      · rintro ⟨hyA, hyB⟩
        obtain ⟨x₁, hx₁, hx₁X, rfl⟩ := (mem_intBlockImage ψ).mp hyA
        obtain ⟨x₂, hx₂, hx₂X, hxeq⟩ := (mem_intBlockImage ψ).mp hyB
        have hx : x₁ = x₂ := (congrArg Subtype.val (hinj_pt hxeq)).symm
        subst hx
        exact (mem_intBlockImage ψ).mpr ⟨x₁, mem_inter.mpr ⟨hx₁, hx₂⟩, hx₁X, rfl⟩
      · intro hyAB
        obtain ⟨x, hxAB, hxX, rfl⟩ := (mem_intBlockImage ψ).mp hyAB
        rw [mem_inter] at hxAB
        exact ⟨(mem_intBlockImage ψ).mpr ⟨x, hxAB.1, hxX, rfl⟩,
          (mem_intBlockImage ψ).mpr ⟨x, hxAB.2, hxX, rfl⟩⟩
    rw [hinter]
    have hsubAB : A ∩ B ⊆ X :=
      fun x hx ↦ hM.subset_ground_of_mem_rowBlocks hA (Finset.mem_inter.mp hx).1
    have hcard := (map_subtype_val_image ψ hsubAB).2
    change #(intBlockImage ψ (A ∩ B)) = 1
    exact hcard.trans (hM.card_inter_eq_one hA hB)

/-- Definition 5.1 (modular MBPD isomorphism on `ZMod ν`): a permutation
`ψ : Equiv.Perm (ZMod ν)` is an isomorphism from `M₁` to `M₂` when pushing forward every row
block of `M₁` yields `M₂.rowBlocks` and pushing forward every column block of `M₁` yields
`M₂.colBlocks`. -/
def IsZModMBPDIso {ν κ lam : ℕ} (ψ : Equiv.Perm (ZMod ν))
    (M₁ M₂ : ZModMBPD ν κ lam) : Prop :=
  M₁.rowBlocks.image (·.image ψ) = M₂.rowBlocks ∧
  M₁.colBlocks.image (·.image ψ) = M₂.colBlocks

@[simp]
lemma isZModMBPDIso_iff {ν κ lam : ℕ} (ψ : Equiv.Perm (ZMod ν))
    (M₁ M₂ : ZModMBPD ν κ lam) :
    IsZModMBPDIso ψ M₁ M₂ ↔
      M₁.rowBlocks.image (·.image ψ) = M₂.rowBlocks ∧
      M₁.colBlocks.image (·.image ψ) = M₂.colBlocks :=
  Iff.rfl

/-- An isomorphism of modular MBPDs is reflexive (`1`). -/
lemma isZModMBPDIso_refl {ν κ lam : ℕ} (M : ZModMBPD ν κ lam) :
    IsZModMBPDIso (1 : Equiv.Perm (ZMod ν)) M M := by
  simp [IsZModMBPDIso]

/-- An isomorphism of modular MBPDs is symmetric (`ψ⁻¹`). -/
lemma isZModMBPDIso_symm {ν κ lam : ℕ} {ψ : Equiv.Perm (ZMod ν)} {M₁ M₂ : ZModMBPD ν κ lam}
    (h : IsZModMBPDIso ψ M₁ M₂) : IsZModMBPDIso ψ⁻¹ M₂ M₁ := by
  rcases h with ⟨hA, hB⟩
  constructor
  · rw [← hA, Finset.image_image]
    have him : ∀ A ∈ M₁.rowBlocks, (A.image ψ).image (⇑ψ⁻¹) = A := fun A _ ↦ by
      rw [Finset.image_image]
      simp [Function.comp_def]
    calc M₁.rowBlocks.image ((·.image ⇑ψ⁻¹) ∘ (·.image ψ))
        = M₁.rowBlocks.image id := Finset.image_congr fun A hA' ↦ him A hA'
      _ = M₁.rowBlocks := Finset.image_id
  · rw [← hB, Finset.image_image]
    have him : ∀ B ∈ M₁.colBlocks, (B.image ψ).image (⇑ψ⁻¹) = B := fun B _ ↦ by
      rw [Finset.image_image]
      simp [Function.comp_def]
    calc M₁.colBlocks.image ((·.image ⇑ψ⁻¹) ∘ (·.image ψ))
        = M₁.colBlocks.image id := Finset.image_congr fun B hB' ↦ him B hB'
      _ = M₁.colBlocks := Finset.image_id

/-- An isomorphism of modular MBPDs is transitive (`ψ₂ * ψ₁`). -/
lemma isZModMBPDIso_trans {ν κ lam : ℕ} {ψ₁ ψ₂ : Equiv.Perm (ZMod ν)}
    {M₁ M₂ M₃ : ZModMBPD ν κ lam} (h₁ : IsZModMBPDIso ψ₁ M₁ M₂)
    (h₂ : IsZModMBPDIso ψ₂ M₂ M₃) : IsZModMBPDIso (ψ₂ * ψ₁) M₁ M₃ := by
  rcases h₁ with ⟨hA₁, hB₁⟩
  rcases h₂ with ⟨hA₂, hB₂⟩
  constructor
  · rw [← hA₂, ← hA₁, Finset.image_image]
    refine Finset.image_congr fun A _ ↦ ?_
    simp [Function.comp_def, Finset.image_image]
  · rw [← hB₂, ← hB₁, Finset.image_image]
    refine Finset.image_congr fun B _ ↦ ?_
    simp [Function.comp_def, Finset.image_image]

/-- Transport of `IsZModMBPD` under a permutation `ψ : Equiv.Perm (ZMod ν)` provided the modular
block-sum invariants are preserved. -/
theorem IsZModMBPD.of_perm {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) (ψ : Equiv.Perm (ZMod ν))
    (hsumA : (𝒜.image (·.image ψ)).image (fun A ↦ ∑ a ∈ A, a) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν)))
    (hsumB : (ℬ.image (·.image ψ)).image (fun B ↦ ∑ b ∈ B, b) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ZMod ν))) :
    IsZModMBPD ν κ lam (𝒜.image (·.image ψ)) (ℬ.image (·.image ψ)) := by
  have him_inj : Function.Injective (fun S : Finset (ZMod ν) ↦ S.image ψ) :=
    Finset.image_injective ψ.injective
  rw [isZModMBPD_def]
  refine ⟨h.pos_kappa, h.pos_lambda, h.nu_eq, ?_, ?_, ?_, ?_, hsumA, ?_, ?_, ?_, ?_, hsumB, ?_⟩
  · rw [Finset.card_image_of_injective _ him_inj, h.card_rowBlocks]
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    rw [Finset.card_image_of_injective _ ψ.injective, h.card_block_of_mem_rowBlocks hA]
  · intro A₁' hA₁' A₂' hA₂' hne
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hA₁'
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hA₂'
    have hneA : A₁ ≠ A₂ := fun heq ↦ hne (congrArg (·.image ψ) heq)
    exact (Finset.disjoint_image ψ.injective).mpr (h.pairwiseDisjoint_rowBlocks hA₁ hA₂ hneA)
  · intro x
    obtain ⟨A, hA, hx⟩ := h.exists_mem_rowBlocks (ψ⁻¹ x)
    refine ⟨A.image ψ, mem_image_of_mem _ hA, mem_image.mpr ⟨ψ⁻¹ x, hx, by simp⟩⟩
  · rw [Finset.card_image_of_injective _ him_inj, h.card_colBlocks]
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    rw [Finset.card_image_of_injective _ ψ.injective, h.card_block_of_mem_colBlocks hB]
  · intro B₁' hB₁' B₂' hB₂' hne
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hB₁'
    obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hB₂'
    have hneB : B₁ ≠ B₂ := fun heq ↦ hne (congrArg (·.image ψ) heq)
    exact (Finset.disjoint_image ψ.injective).mpr (h.pairwiseDisjoint_colBlocks hB₁ hB₂ hneB)
  · intro x
    obtain ⟨B, hB, hx⟩ := h.exists_mem_colBlocks (ψ⁻¹ x)
    refine ⟨B.image ψ, mem_image_of_mem _ hB, mem_image.mpr ⟨ψ⁻¹ x, hx, by simp⟩⟩
  · intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    rw [← Finset.image_inter _ _ ψ.injective, Finset.card_image_of_injective _ ψ.injective,
      h.card_inter_eq_one hA hB]

/-! ### Theorem 5.5 & Corollary 5.6: Automorphism Groups -/

/-- Automorphism group of an integer MBPD `(X, 𝒜, ℬ)` as a subgroup of
`Equiv.Perm {x : ℤ // x ∈ X}` (Theorem 5.5 and Corollary 5.6). -/
def intMBPDAut {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}
    (hM : IsIntMBPD ν κ lam X 𝒜 ℬ) : Subgroup (Equiv.Perm {x : ℤ // x ∈ X}) where
  carrier := {ψ | IsIntMBPDIso ψ 𝒜 ℬ 𝒜 ℬ}
  mul_mem' {ψ₁ ψ₂} h₁ h₂ := by
    rcases h₁ with ⟨hAsub, hBsub, hA₁, hB₁⟩
    rcases h₂ with ⟨_, _, hA₂, hB₂⟩
    refine ⟨hAsub, hBsub, ?_, ?_⟩
    · have him : ∀ A ∈ 𝒜, intBlockImage (ψ₁ * ψ₂) A = intBlockImage ψ₁ (intBlockImage ψ₂ A) :=
        fun _ _ ↦ intBlockImage_mul ψ₁ ψ₂
      have him2 : (𝒜.image (intBlockImage ψ₂)).image (intBlockImage ψ₁) =
          𝒜.image (fun A ↦ intBlockImage ψ₁ (intBlockImage ψ₂ A)) := Finset.image_image
      rw [Finset.image_congr him, ← him2, hA₂, hA₁]
    · have him : ∀ B ∈ ℬ, intBlockImage (ψ₁ * ψ₂) B = intBlockImage ψ₁ (intBlockImage ψ₂ B) :=
        fun _ _ ↦ intBlockImage_mul ψ₁ ψ₂
      have him2 : (ℬ.image (intBlockImage ψ₂)).image (intBlockImage ψ₁) =
          ℬ.image (fun B ↦ intBlockImage ψ₁ (intBlockImage ψ₂ B)) := Finset.image_image
      rw [Finset.image_congr him, ← him2, hB₂, hB₁]
  one_mem' := by
    refine ⟨fun _ hA ↦ hM.subset_ground_of_mem_rowBlocks hA,
      fun _ hB ↦ hM.subset_ground_of_mem_colBlocks hB, ?_, ?_⟩
    · calc 𝒜.image (intBlockImage (1 : Equiv.Perm {x : ℤ // x ∈ X}))
          = 𝒜.image id := Finset.image_congr fun _ hA ↦ intBlockImage_one
              (hM.subset_ground_of_mem_rowBlocks hA)
        _ = 𝒜 := Finset.image_id
    · calc ℬ.image (intBlockImage (1 : Equiv.Perm {x : ℤ // x ∈ X}))
          = ℬ.image id := Finset.image_congr fun _ hB ↦ intBlockImage_one
              (hM.subset_ground_of_mem_colBlocks hB)
        _ = ℬ := Finset.image_id
  inv_mem' {ψ} h := by
    rcases h with ⟨hAsub, hBsub, hA, hB⟩
    refine ⟨hAsub, hBsub, ?_, ?_⟩
    · have him : ∀ A ∈ 𝒜, intBlockImage ψ⁻¹ (intBlockImage ψ A) = A := fun A hAm ↦ by
        rw [← intBlockImage_mul, inv_mul_cancel, intBlockImage_one (hAsub A hAm)]
      calc 𝒜.image (intBlockImage ψ⁻¹)
          = (𝒜.image (intBlockImage ψ)).image (intBlockImage ψ⁻¹) := by rw [hA]
        _ = 𝒜.image (fun A ↦ intBlockImage ψ⁻¹ (intBlockImage ψ A)) := Finset.image_image
        _ = 𝒜.image id := Finset.image_congr fun A hAm ↦ him A hAm
        _ = 𝒜 := Finset.image_id
    · have him : ∀ B ∈ ℬ, intBlockImage ψ⁻¹ (intBlockImage ψ B) = B := fun B hBm ↦ by
        rw [← intBlockImage_mul, inv_mul_cancel, intBlockImage_one (hBsub B hBm)]
      calc ℬ.image (intBlockImage ψ⁻¹)
          = (ℬ.image (intBlockImage ψ)).image (intBlockImage ψ⁻¹) := by rw [hB]
        _ = ℬ.image (fun B ↦ intBlockImage ψ⁻¹ (intBlockImage ψ B)) := Finset.image_image
        _ = ℬ.image id := Finset.image_congr fun B hBm ↦ him B hBm
        _ = ℬ := Finset.image_id

@[simp]
lemma mem_intMBPDAut_iff {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}
    (hM : IsIntMBPD ν κ lam X 𝒜 ℬ) (ψ : Equiv.Perm {x : ℤ // x ∈ X}) :
    ψ ∈ intMBPDAut hM ↔ IsIntMBPDIso ψ 𝒜 ℬ 𝒜 ℬ :=
  Iff.rfl

/-- Automorphism group `Aut(M)` of a modular MBPD `M` as a subgroup of `Equiv.Perm (ZMod ν)`
(Theorem 5.5 and Corollary 5.6). -/
def zmodMBPDAut {ν κ lam : ℕ} (M : ZModMBPD ν κ lam) : Subgroup (Equiv.Perm (ZMod ν)) where
  carrier := {ψ | IsZModMBPDIso ψ M M}
  mul_mem' h₁ h₂ := isZModMBPDIso_trans h₂ h₁
  one_mem' := isZModMBPDIso_refl M
  inv_mem' h := isZModMBPDIso_symm h

@[simp]
lemma mem_zmodMBPDAut_iff {ν κ lam : ℕ} (M : ZModMBPD ν κ lam)
    (ψ : Equiv.Perm (ZMod ν)) :
    ψ ∈ zmodMBPDAut M ↔ IsZModMBPDIso ψ M M :=
  Iff.rfl

/-- Corollary 5.6 on integer ground sets: the ambient symmetric group on
`{x : ℤ // x ∈ X}` has cardinality `ν!`. -/
theorem card_perm_ground {ν : ℕ} {X : Finset ℤ} (hX : #X = ν) :
    Fintype.card (Equiv.Perm {x : ℤ // x ∈ X}) = Nat.factorial ν := by
  rw [Fintype.card_perm, Fintype.card_coe, hX]

/-- Corollary 5.6 on `ZMod ν`: the ambient symmetric group on `ZMod ν` has
cardinality `ν!`. -/
theorem card_perm_zmod (ν : ℕ) [NeZero ν] :
    Fintype.card (Equiv.Perm (ZMod ν)) = Nat.factorial ν := by
  rw [Fintype.card_perm, ZMod.card]

/-- Corollary 5.6 on integer ground sets: `intMBPDAut hM` is a subgroup of
`Equiv.Perm {x : ℤ // x ∈ X}`, so its cardinality divides `ν!`. -/
theorem card_intMBPDAut_dvd_factorial {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}
    (hM : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    let _ : Fintype (intMBPDAut hM) := Fintype.ofFinite _
    Fintype.card (intMBPDAut hM) ∣ Nat.factorial ν := by
  classical
  let _ : Fintype (intMBPDAut hM) := Fintype.ofFinite _
  have hdvd := Subgroup.card_subgroup_dvd_card (intMBPDAut hM)
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_perm_ground hM.card_ground] at hdvd

/-- Corollary 5.6 on `ZMod ν`: `zmodMBPDAut M` is a subgroup of
`Equiv.Perm (ZMod ν)`, so its cardinality divides `ν!`. -/
theorem card_zmodMBPDAut_dvd_factorial {ν κ lam : ℕ} (M : ZModMBPD ν κ lam) :
    let _ : NeZero ν := M.isZModMBPD.neZero_nu
    let _ : Fintype (zmodMBPDAut M) := Fintype.ofFinite _
    Fintype.card (zmodMBPDAut M) ∣ Nat.factorial ν := by
  classical
  have : NeZero ν := M.isZModMBPD.neZero_nu
  let _ : Fintype (zmodMBPDAut M) := Fintype.ofFinite _
  have hdvd := Subgroup.card_subgroup_dvd_card (zmodMBPDAut M)
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_perm_zmod ν] at hdvd

/-! ### Note 5.4 (Cycle Notation) & Examples 5.2, 5.7 -/

/-- Note 5.4: a list of distinct elements of `ZMod ν` defines a cycle in `Equiv.Perm (ZMod ν)` via
`List.formPerm`, which is a cycle whenever `2 ≤ l.length`. -/
theorem zmod_cycle_formPerm {ν : ℕ} {l : List (ZMod ν)} (hl : l.Nodup) (hlen : 2 ≤ l.length) :
    (l.formPerm).IsCycle :=
  List.isCycle_formPerm hl hlen

/-- Bundled Example 5.2 `(9, 3, 3)`-MBPD over `ZMod 9`. -/
@[expose] def example52 : ZModMBPD 9 3 3 :=
  ⟨example52RowBlocks, example52ColBlocks, example52_isZModMBPD⟩

/-- Row blocks of the `+1` image of Example 5.2: `{{1,4,7}, {2,5,8}, {3,6,0}}`. -/
@[expose] def example52ShiftOneRowBlocks : Finset (Finset (ZMod 9)) :=
  {{1, 4, 7}, {2, 5, 8}, {3, 6, 0}}

/-- Column blocks of the `+1` image of Example 5.2: `{{1,2,0}, {4,5,6}, {7,8,3}}`. -/
@[expose] def example52ShiftOneColBlocks : Finset (Finset (ZMod 9)) :=
  {{1, 2, 0}, {4, 5, 6}, {7, 8, 3}}

/-- Translation by `+1` on `ZMod 9` (`Equiv.addRight (1 : ZMod 9)`). -/
@[expose] def shiftOnePerm9 : Equiv.Perm (ZMod 9) := Equiv.addRight (1 : ZMod 9)

/-- Verification that `(example52ShiftOneRowBlocks, example52ShiftOneColBlocks)` is a
`(9, 3, 3)`-MBPD over `ZMod 9`. -/
theorem example52ShiftOne_isZModMBPD :
    IsZModMBPD 9 3 3 example52ShiftOneRowBlocks example52ShiftOneColBlocks := by
  have hrow : example52ShiftOneRowBlocks = example52RowBlocks.image (·.image shiftOnePerm9) := by
    decide
  have hcol : example52ShiftOneColBlocks = example52ColBlocks.image (·.image shiftOnePerm9) := by
    decide
  rw [hrow, hcol]
  exact example52_isZModMBPD.of_perm shiftOnePerm9 (by decide) (by decide)

/-- Bundled `(9, 3, 3)`-MBPD obtained from Example 5.2 via `x ↦ x + 1 (mod 9)`. -/
@[expose] def example52ShiftOne : ZModMBPD 9 3 3 :=
  ⟨example52ShiftOneRowBlocks, example52ShiftOneColBlocks, example52ShiftOne_isZModMBPD⟩

/-- Example 5.2: `x ↦ x + 1` is an isomorphism from `example52` to `example52ShiftOne`. -/
theorem example52_iso_shiftOne :
    IsZModMBPDIso shiftOnePerm9 example52 example52ShiftOne := by
  simp only [IsZModMBPDIso, example52, example52ShiftOne]
  decide

/-- Erratum for Example 5.2 (L1545): `example52ShiftOne ≠ example52`, so `x ↦ x + 1` is an
isomorphism between two distinct MBPDs rather than an automorphism of `example52`
(`{0, 1, 2} ∈ example52ShiftOne.colBlocks` while `{0, 1, 2} ∉ example52.colBlocks`). -/
theorem example52_shiftOne_not_aut :
    example52ShiftOne ≠ example52 ∧ shiftOnePerm9 ∉ zmodMBPDAut example52 := by
  constructor
  · intro h
    have hmem : ({0, 1, 2} : Finset (ZMod 9)) ∈ example52ShiftOne.colBlocks := by decide
    rw [h] at hmem
    exact (by decide : ({0, 1, 2} : Finset (ZMod 9)) ∉ example52.colBlocks) hmem
  · simp only [mem_zmodMBPDAut_iff, IsZModMBPDIso, example52]
    decide

/-- Example 5.2 does possess nontrivial automorphisms, for example `τ_{8,4}(x) = 8x + 4`. -/
theorem example52_tau84_mem_aut :
    let u8 : (ZMod 9)ˣ := (by decide : IsUnit (8 : ZMod 9)).unit
    let τ84 : Equiv.Perm (ZMod 9) :=
      (MulAction.toPerm (β := ZMod 9) u8).trans (Equiv.addRight (4 : ZMod 9))
    τ84 ≠ 1 ∧ τ84 ∈ zmodMBPDAut example52 := by
  intro u8 τ84
  constructor
  · intro h
    have h0 : τ84 0 = (1 : Equiv.Perm (ZMod 9)) 0 := congrFun (congrArg DFunLike.coe h) 0
    revert h0; decide
  · simp only [mem_zmodMBPDAut_iff, IsZModMBPDIso, example52]
    decide

/-- Note 5.3: the translation `x ↦ x + 3 (mod 9)` is neither an isomorphism from `example52` to
`example52ShiftOne` nor an automorphism of `example52`. -/
theorem note53_shiftThree_not_iso :
    let ψ : Equiv.Perm (ZMod 9) := Equiv.addRight (3 : ZMod 9)
    ¬ IsZModMBPDIso ψ example52 example52ShiftOne ∧ ψ ∉ zmodMBPDAut example52 := by
  intro ψ
  simp only [IsZModMBPDIso, mem_zmodMBPDAut_iff, example52, example52ShiftOne]
  decide

/-- Row blocks of Example 5.7 over `ZMod 9`: `{{3,5,1}, {4,6,2}, {8,7,0}}`. -/
@[expose] def example57RowBlocks : Finset (Finset (ZMod 9)) :=
  {{3, 5, 1}, {4, 6, 2}, {8, 7, 0}}

/-- Column blocks of Example 5.7 over `ZMod 9`: `{{3,4,8}, {5,6,7}, {1,2,0}}`. -/
@[expose] def example57ColBlocks : Finset (Finset (ZMod 9)) :=
  {{3, 4, 8}, {5, 6, 7}, {1, 2, 0}}

private def example57Grid : Fin 3 → Fin 3 → ZMod 9
  | 0, 0 => 3 | 0, 1 => 5 | 0, 2 => 1
  | 1, 0 => 4 | 1, 1 => 6 | 1, 2 => 2
  | 2, 0 => 8 | 2, 1 => 7 | 2, 2 => 0

/-- Verification of Example 5.7: `(example57RowBlocks, example57ColBlocks)` is a valid
`(9, 3, 3)`-MBPD over `ZMod 9`. -/
theorem example57_isZModMBPD :
    IsZModMBPD 9 3 3 example57RowBlocks example57ColBlocks := by
  have hrow : example57RowBlocks =
      Finset.univ.image fun i : Fin 3 ↦ Finset.univ.image fun j : Fin 3 ↦ example57Grid i j := by
    decide
  have hcol : example57ColBlocks =
      Finset.univ.image fun j : Fin 3 ↦ Finset.univ.image fun i : Fin 3 ↦ example57Grid i j := by
    decide
  rw [hrow, hcol]
  refine IsZModMBPD.of_grid (by omega) (by omega) rfl example57Grid ?_ ?_ ?_
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> revert h <;> decide
  · decide
  · decide

/-- Bundled Example 5.7 `(9, 3, 3)`-MBPD over `ZMod 9`. -/
@[expose] def example57 : ZModMBPD 9 3 3 :=
  ⟨example57RowBlocks, example57ColBlocks, example57_isZModMBPD⟩

/-- The true permutation witness `x ↦ [3, 4, 0, 5, 6, 7, 1, 2, 8][x]` (disjoint cycle form
`(0 3 5 7 2)(1 4 6)`) sending `example52` to `example57`. -/
@[expose] def example57TruePerm : Equiv.Perm (ZMod 9) :=
  ([0, 3, 5, 7, 2] : List (ZMod 9)).formPerm * ([1, 4, 6] : List (ZMod 9)).formPerm

/-- Example 5.7: `example52` and `example57` are genuinely isomorphic via `example57TruePerm`
(which satisfies `x ↦ (x + 1)` composed after the one-line permutation `[2,3,8,4,5,6,0,1,7]`). -/
theorem example52_iso_example57 :
    IsZModMBPDIso example57TruePerm example52 example57 := by
  simp only [IsZModMBPDIso, example52, example57, example57TruePerm]
  decide

/-- Erratum for Example 5.7 (L1608–1609): interpreting the printed parenthesized tuples
`(2 3 8 4 5 6 0 1 7)` and `(3 4 0 5 6 7 1 2 8)` literally as `9`-cycles (`List.formPerm`) fails
to map `example52` to `example57`. -/
theorem example57_printed_cycle_counterexample :
    let printedPhi : Equiv.Perm (ZMod 9) := ([2, 3, 8, 4, 5, 6, 0, 1, 7] : List (ZMod 9)).formPerm
    let printedVarphi : Equiv.Perm (ZMod 9) :=
      ([3, 4, 0, 5, 6, 7, 1, 2, 8] : List (ZMod 9)).formPerm
    ¬ IsZModMBPDIso printedPhi example52 example57 ∧
    ¬ IsZModMBPDIso printedVarphi example52 example57 := by
  intro printedPhi printedVarphi
  simp only [IsZModMBPDIso, example52, example57]
  decide

/-! ### Lemma 5.8: Action of `Aut(M)` on Blocks -/

section BlockAction

variable {ν κ lam : ℕ} (M : ZModMBPD ν κ lam)

/-- An automorphism `ψ ∈ zmodMBPDAut M` induces a permutation of `M.rowBlocks`. -/
def zmodMBPDAutRowPerm (ψ : zmodMBPDAut M) : Equiv.Perm M.rowBlocks where
  toFun A := ⟨A.1.image ψ.1, by
    have hA : A.1.image ψ.1 ∈ M.rowBlocks.image (·.image ψ.1) := mem_image_of_mem _ A.2
    simpa [ψ.2.1] using hA⟩
  invFun A := ⟨A.1.image (⇑ψ.1⁻¹), by
    have hinv : ψ.1⁻¹ ∈ zmodMBPDAut M := (zmodMBPDAut M).inv_mem ψ.2
    have hA : A.1.image (⇑ψ.1⁻¹) ∈ M.rowBlocks.image (·.image (⇑ψ.1⁻¹)) :=
      mem_image_of_mem _ A.2
    rw [mem_zmodMBPDAut_iff, isZModMBPDIso_iff] at hinv
    rwa [hinv.1] at hA⟩
  left_inv A := by
    apply Subtype.ext
    change (A.1.image ψ.1).image (⇑ψ.1⁻¹) = A.1
    rw [Finset.image_image]
    simp [Function.comp_def]
  right_inv A := by
    apply Subtype.ext
    change (A.1.image (⇑ψ.1⁻¹)).image ψ.1 = A.1
    rw [Finset.image_image]
    simp [Function.comp_def]

/-- An automorphism `ψ ∈ zmodMBPDAut M` induces a permutation of `M.colBlocks`. -/
def zmodMBPDAutColPerm (ψ : zmodMBPDAut M) : Equiv.Perm M.colBlocks where
  toFun B := ⟨B.1.image ψ.1, by
    have hB : B.1.image ψ.1 ∈ M.colBlocks.image (·.image ψ.1) := mem_image_of_mem _ B.2
    simpa [ψ.2.2] using hB⟩
  invFun B := ⟨B.1.image (⇑ψ.1⁻¹), by
    have hinv : ψ.1⁻¹ ∈ zmodMBPDAut M := (zmodMBPDAut M).inv_mem ψ.2
    have hB : B.1.image (⇑ψ.1⁻¹) ∈ M.colBlocks.image (·.image (⇑ψ.1⁻¹)) :=
      mem_image_of_mem _ B.2
    rw [mem_zmodMBPDAut_iff, isZModMBPDIso_iff] at hinv
    rwa [hinv.2] at hB⟩
  left_inv B := by
    apply Subtype.ext
    change (B.1.image ψ.1).image (⇑ψ.1⁻¹) = B.1
    rw [Finset.image_image]
    simp [Function.comp_def]
  right_inv B := by
    apply Subtype.ext
    change (B.1.image (⇑ψ.1⁻¹)).image ψ.1 = B.1
    rw [Finset.image_image]
    simp [Function.comp_def]

/-- Lemma 5.8: the natural action of `zmodMBPDAut M` on
row blocks and column blocks yields a group homomorphism
`zmodMBPDAut M →* Equiv.Perm M.rowBlocks × Equiv.Perm M.colBlocks`. -/
def zmodMBPDAut_blockHom :
    zmodMBPDAut M →* Equiv.Perm M.rowBlocks × Equiv.Perm M.colBlocks where
  toFun ψ := (zmodMBPDAutRowPerm M ψ, zmodMBPDAutColPerm M ψ)
  map_one' := by
    ext A <;> simp [zmodMBPDAutRowPerm, zmodMBPDAutColPerm]
  map_mul' ψ₁ ψ₂ := by
    ext A <;> simp [zmodMBPDAutRowPerm, zmodMBPDAutColPerm, Finset.image_image, Function.comp_def]

/-- Lemma 5.8: the block-permutation homomorphism
`zmodMBPDAut_blockHom M` is injective because every element `x ∈ ZMod ν` is uniquely
determined as the intersection of its row block and column block. -/
theorem zmodMBPDAut_blockHom_injective : Function.Injective (zmodMBPDAut_blockHom M) := by
  intro ψ₁ ψ₂ hEq
  apply Subtype.ext
  ext x
  obtain ⟨A, hA, hxA⟩ := M.isZModMBPD.exists_mem_rowBlocks x
  obtain ⟨B, hB, hxB⟩ := M.isZModMBPD.exists_mem_colBlocks x
  have hrow : zmodMBPDAutRowPerm M ψ₁ ⟨A, hA⟩ = zmodMBPDAutRowPerm M ψ₂ ⟨A, hA⟩ :=
    congrFun (congrArg DFunLike.coe (congrArg Prod.fst hEq)) ⟨A, hA⟩
  have hcol : zmodMBPDAutColPerm M ψ₁ ⟨B, hB⟩ = zmodMBPDAutColPerm M ψ₂ ⟨B, hB⟩ :=
    congrFun (congrArg DFunLike.coe (congrArg Prod.snd hEq)) ⟨B, hB⟩
  have hAeq : A.image ψ₁.1 = A.image ψ₂.1 := congrArg Subtype.val hrow
  have hBeq : B.image ψ₁.1 = B.image ψ₂.1 := congrArg Subtype.val hcol
  have hmemA₁ : ψ₁.1 x ∈ A.image ψ₂.1 := hAeq ▸ mem_image_of_mem _ hxA
  have hmemB₁ : ψ₁.1 x ∈ B.image ψ₂.1 := hBeq ▸ mem_image_of_mem _ hxB
  have hA' : A.image ψ₂.1 ∈ M.rowBlocks := (zmodMBPDAutRowPerm M ψ₂ ⟨A, hA⟩).2
  have hB' : B.image ψ₂.1 ∈ M.colBlocks := (zmodMBPDAutColPerm M ψ₂ ⟨B, hB⟩).2
  have h1 : #(A.image ψ₂.1 ∩ B.image ψ₂.1) = 1 := M.isZModMBPD.card_inter_eq_one hA' hB'
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
  have hmem₁ : ψ₁.1 x ∈ A.image ψ₂.1 ∩ B.image ψ₂.1 := mem_inter.mpr ⟨hmemA₁, hmemB₁⟩
  have hmem₂ : ψ₂.1 x ∈ A.image ψ₂.1 ∩ B.image ψ₂.1 :=
    mem_inter.mpr ⟨mem_image_of_mem _ hxA, mem_image_of_mem _ hxB⟩
  rw [hy, mem_singleton] at hmem₁ hmem₂
  exact hmem₁.trans hmem₂.symm

/-- Induced `MulAction` of `zmodMBPDAut M` on `M.rowBlocks`. -/
instance instMulActionZModMBPDAutRowBlocks : MulAction (zmodMBPDAut M) M.rowBlocks :=
  MulAction.compHom M.rowBlocks ((MonoidHom.fst _ _).comp (zmodMBPDAut_blockHom M))

/-- Induced `MulAction` of `zmodMBPDAut M` on `M.colBlocks`. -/
instance instMulActionZModMBPDAutColBlocks : MulAction (zmodMBPDAut M) M.colBlocks :=
  MulAction.compHom M.colBlocks ((MonoidHom.snd _ _).comp (zmodMBPDAut_blockHom M))

@[simp]
lemma zmodMBPDAut_smul_rowBlock_coe (ψ : zmodMBPDAut M) (A : M.rowBlocks) :
    ((ψ • A : M.rowBlocks) : Finset (ZMod ν)) = A.1.image ψ.1 := by
  change (zmodMBPDAutRowPerm M ψ A : Finset (ZMod ν)) = A.1.image ψ.1
  rfl

@[simp]
lemma zmodMBPDAut_smul_colBlock_coe (ψ : zmodMBPDAut M) (B : M.colBlocks) :
    ((ψ • B : M.colBlocks) : Finset (ZMod ν)) = B.1.image ψ.1 := by
  change (zmodMBPDAutColPerm M ψ B : Finset (ZMod ν)) = B.1.image ψ.1
  rfl

end BlockAction

/-! ### Theorem 5.9: Regular Cyclic Development -/

/-- A subgroup `C ≤ Equiv.Perm α` acts *regularly* (sharply transitively) on `α` if the action is
pretransitive and every point stabilizer is trivial (`g • x = x → g = 1`). -/
def IsRegularPermAction {α : Type*} (C : Subgroup (Equiv.Perm α)) : Prop :=
  MulAction.IsPretransitive C α ∧ ∀ g : C, ∀ x : α, g • x = x → g = 1

lemma isRegularPermAction_def {α : Type*} (C : Subgroup (Equiv.Perm α)) :
    IsRegularPermAction C ↔
      MulAction.IsPretransitive C α ∧ ∀ g : C, ∀ x : α, g • x = x → g = 1 :=
  Iff.rfl

/-- Under a regular subgroup `C ≤ Equiv.Perm α` on a nonempty finite type `α`, `C` has
cardinality `#α` and for every `x, y : α` there exists a unique `g : C` with `g • x = y`. -/
theorem IsRegularPermAction.card_and_existsUnique {α : Type*} [Fintype α] [Nonempty α]
    {C : Subgroup (Equiv.Perm α)} [Fintype C] (hreg : IsRegularPermAction C) :
    Fintype.card C = Fintype.card α ∧ ∀ x y : α, ∃! g : C, g • x = y := by
  have : MulAction.IsPretransitive C α := hreg.1
  have huniq : ∀ x y : α, ∃! g : C, g • x = y := by
    intro x y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq C x y
    refine ⟨g, hg, fun g' hg' ↦ ?_⟩
    have hfix : (g'⁻¹ * g) • x = x := by
      rw [mul_smul, hg, ← hg', inv_smul_smul]
    exact eq_of_inv_mul_eq_one (hreg.2 (g'⁻¹ * g) x hfix)
  classical
  let x₀ : α := Classical.arbitrary α
  have hbij : Function.Bijective (fun g : C ↦ g • x₀) :=
    ⟨fun g₁ g₂ hEq ↦ by
      have hfix : (g₁⁻¹ * g₂) • x₀ = x₀ := by
        rw [mul_smul, show g₂ • x₀ = g₁ • x₀ from hEq.symm, inv_smul_smul]
      exact eq_of_inv_mul_eq_one (hreg.2 _ x₀ hfix),
      fun y ↦ MulAction.exists_smul_eq C x₀ y⟩
  exact ⟨Fintype.card_of_bijective hbij, huniq⟩

/-- Helper lemma: if `τ ∈ zmodMBPDAut M`, then `(τ ^ i).1` images of a block of `M.rowBlocks` stay
in `M.rowBlocks` for every `i : ℕ`. -/
lemma zmodMBPDAut_pow_mem_rowBlocks {ν κ lam : ℕ} {M : ZModMBPD ν κ lam}
    {τ : Equiv.Perm (ZMod ν)} (hτ : τ ∈ zmodMBPDAut M) {R : Finset (ZMod ν)}
    (hR : R ∈ M.rowBlocks) : ∀ i : ℕ, R.image (⇑(τ ^ i)) ∈ M.rowBlocks := by
  intro i
  induction i with
  | zero =>
    simpa only [pow_zero, Equiv.Perm.coe_one, Finset.image_id] using hR
  | succ i ih =>
    have hpow : R.image (⇑(τ ^ (i + 1))) = (R.image (⇑(τ ^ i))).image τ := by
      rw [pow_succ', Finset.image_image]
      refine Finset.image_congr fun x _ ↦ ?_
      simp
    rw [hpow]
    have hmem : (R.image (⇑(τ ^ i))).image τ ∈ M.rowBlocks.image (·.image τ) :=
      mem_image_of_mem _ ih
    rwa [hτ.1] at hmem

/-- Helper lemma: if `τ ∈ zmodMBPDAut M`, then `(τ ^ i).1` images of a block of `M.colBlocks` stay
in `M.colBlocks` for every `i : ℕ`. -/
lemma zmodMBPDAut_pow_mem_colBlocks {ν κ lam : ℕ} {M : ZModMBPD ν κ lam}
    {τ : Equiv.Perm (ZMod ν)} (hτ : τ ∈ zmodMBPDAut M) {S : Finset (ZMod ν)}
    (hS : S ∈ M.colBlocks) : ∀ i : ℕ, S.image (⇑(τ ^ i)) ∈ M.colBlocks := by
  intro i
  induction i with
  | zero =>
    simpa only [pow_zero, Equiv.Perm.coe_one, Finset.image_id] using hS
  | succ i ih =>
    have hpow : S.image (⇑(τ ^ (i + 1))) = (S.image (⇑(τ ^ i))).image τ := by
      rw [pow_succ', Finset.image_image]
      refine Finset.image_congr fun x _ ↦ ?_
      simp
    rw [hpow]
    have hmem : (S.image (⇑(τ ^ i))).image τ ∈ M.colBlocks.image (·.image τ) :=
      mem_image_of_mem _ ih
    rwa [hτ.2] at hmem

/-- Theorem 5.9: suppose a cyclic subgroup
`C = Subgroup.zpowers τ ≤ zmodMBPDAut M` acts regularly on `ZMod ν`. Let `ℛ ⊆ M.rowBlocks` and
`𝒮 ⊆ M.colBlocks` be sets of orbit representatives under `C` (every block lies in the `C`-orbit
of some representative in `ℛ`, resp. `𝒮`). Then `M.rowBlocks` and `M.colBlocks` are completely
reconstructed by developing the base blocks `ℛ` and `𝒮` through `{τ ^ i | i < ν}`. -/
theorem zmodMBPD_cyclic_development {ν κ lam : ℕ} (M : ZModMBPD ν κ lam)
    (τ : Equiv.Perm (ZMod ν)) (hτ : τ ∈ zmodMBPDAut M)
    (hreg : IsRegularPermAction (Subgroup.zpowers τ))
    (ℛ 𝒮 : Finset (Finset (ZMod ν)))
    (hℛ_sub : ℛ ⊆ M.rowBlocks) (h𝒮_sub : 𝒮 ⊆ M.colBlocks)
    (hℛ_rep : ∀ A ∈ M.rowBlocks, ∃ R ∈ ℛ, ∃ g ∈ Subgroup.zpowers τ, R.image g = A)
    (h𝒮_rep : ∀ B ∈ M.colBlocks, ∃ S ∈ 𝒮, ∃ g ∈ Subgroup.zpowers τ, S.image g = B) :
    let _ : NeZero ν := M.isZModMBPD.neZero_nu
    Fintype.card (Subgroup.zpowers τ) = ν ∧
    M.rowBlocks = ℛ.biUnion (fun R ↦ (Finset.range ν).image (fun i ↦ R.image (⇑(τ ^ i)))) ∧
    M.colBlocks = 𝒮.biUnion (fun S ↦ (Finset.range ν).image (fun i ↦ S.image (⇑(τ ^ i)))) := by
  classical
  have : NeZero ν := M.isZModMBPD.neZero_nu
  have hcardC : Fintype.card (Subgroup.zpowers τ) = ν := by
    simpa [ZMod.card] using (hreg.card_and_existsUnique).1
  have hpow_nu : τ ^ ν = 1 := by
    have hmem : (⟨τ, Subgroup.mem_zpowers τ⟩ : Subgroup.zpowers τ) ^
        Fintype.card (Subgroup.zpowers τ) = 1 := pow_card_eq_one
    rw [hcardC] at hmem
    simpa using congrArg Subtype.val hmem
  have hmem_zpowers_pow : ∀ g ∈ Subgroup.zpowers τ, ∃ i < ν, g = τ ^ i := by
    intro g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hνpos : 0 < (ν : ℤ) := Int.natCast_pos.mpr M.isZModMBPD.pos_nu
    let i : ℕ := (k % (ν : ℤ)).toNat
    have hi_lt : i < ν := by
      have hlt := Int.emod_lt_of_pos k hνpos
      have hnn := Int.emod_nonneg k hνpos.ne'
      omega
    have hk_eq : (k % (ν : ℤ)) = (i : ℤ) :=
      (Int.toNat_of_nonneg (Int.emod_nonneg k hνpos.ne')).symm
    refine ⟨i, hi_lt, ?_⟩
    have hdiv := (Int.mul_ediv_add_emod k (ν : ℤ)).symm
    have hpow_znu : τ ^ (ν : ℤ) = 1 := by simpa using hpow_nu
    calc τ ^ k
        = τ ^ ((ν : ℤ) * (k / (ν : ℤ)) + k % (ν : ℤ)) := by rw [← hdiv]
      _ = (τ ^ (ν : ℤ)) ^ (k / (ν : ℤ)) * τ ^ (k % (ν : ℤ)) := by
          rw [zpow_add, zpow_mul]
      _ = τ ^ (i : ℤ) := by rw [hpow_znu, one_zpow, one_mul, hk_eq]
      _ = τ ^ i := zpow_natCast τ i
  refine ⟨hcardC, ?_, ?_⟩
  · ext A
    simp only [mem_biUnion, mem_image, mem_range]
    constructor
    · intro hA
      obtain ⟨R, hR, g, hg, rfl⟩ := hℛ_rep A hA
      obtain ⟨i, hi, rfl⟩ := hmem_zpowers_pow g hg
      exact ⟨R, hR, i, hi, rfl⟩
    · rintro ⟨R, hR, i, _, rfl⟩
      exact zmodMBPDAut_pow_mem_rowBlocks hτ (hℛ_sub hR) i
  · ext B
    simp only [mem_biUnion, mem_image, mem_range]
    constructor
    · intro hB
      obtain ⟨S, hS, g, hg, rfl⟩ := h𝒮_rep B hB
      obtain ⟨i, hi, rfl⟩ := hmem_zpowers_pow g hg
      exact ⟨S, hS, i, hi, rfl⟩
    · rintro ⟨S, hS, i, _, rfl⟩
      exact zmodMBPDAut_pow_mem_colBlocks hτ (h𝒮_sub hS) i

end Papers.arxiv_2607_18087

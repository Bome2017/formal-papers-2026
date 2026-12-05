module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Zejun Huang, Qifan Wang,
   Yongjiang Wu, "Improved bound on symmetric differences of intersecting families",
   arXiv:2606.20043, https://arxiv.org/abs/2606.20043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import PaperLib.Combinatorics.SetFamily.KupavskiiZakharov
public import PaperLib.Combinatorics.SetFamily.Shifting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Definitions and Basic Properties for Symmetric Differences of Intersecting Families

Core definitions and elementary structural lemmas from Sections 1, 2, and 3.1 of
L. Feng, Z. Huang, Q. Wang, and Y. Wu, *Improved bound on symmetric differences of intersecting
families* (`arXiv:2606.20043`).

## Main declarations

- `fullStar`, `symmDiffSet`, `levelSlice`, `sectionFamily`, `avoidFamily`, `linkElem`, `avoidElem`,
  `shade`, `shadowLevel`, `fkkConjecture`: canonical paper definitions on finite set families.
- `card_symmDiffSet_fullStar`, `card_symmDiffSet_le_of_isStarFamily`: exact symmetric-difference
  cardinality of full stars and upper bound for arbitrary stars.
- `shade_eq_upShadow_iterate`, `shadowLevel_eq_shadow_iterate`, `diversity_shade_eq_zero_iff`,
  `diversity_shade_ge_of_diversity_pos`: shade/shadow/diversity API.
- `card_symmDiffSet_top_lower`, `card_symmDiffSet_top_le_mul_shade`, `card_shade_lower`,
  `density_symmDiffSet_top_lower`: equations `(3.1)`–`(3.3)` shared by Sections 3 and 4.
-/

namespace Papers.arxiv_2606_20043

open Finset
open scoped FinsetFamily

public section

/-! ### Core Set-Family Operations -/

/-- The full star `𝒮_x = {F ∈ ([n] choose k) : x ∈ F}` centered at `x` on a finite ground type. -/
def fullStar {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (x : α) : Finset (Finset α) :=
  ((Finset.univ : Finset α).powersetCard k).filter (fun F ↦ x ∈ F)

/-- Unfolding identity for `fullStar`. -/
theorem fullStar_def {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (x : α) :
    fullStar k x = ((Finset.univ : Finset α).powersetCard k).filter (fun F ↦ x ∈ F) := by
  rfl

/-- Membership characterization for `fullStar`. -/
@[simp]
theorem mem_fullStar {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {x : α} {F : Finset α} :
    F ∈ fullStar k x ↔ #F = k ∧ x ∈ F := by
  simp [fullStar]

/-- The family of symmetric differences `𝒮𝒟(ℱ) = {F △ G : F, G ∈ ℱ}`. -/
def symmDiffSet {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  (ℱ ×ˢ ℱ).image (fun p ↦ symmDiff p.1 p.2)

/-- Unfolding identity for `symmDiffSet`. -/
theorem symmDiffSet_def {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    symmDiffSet ℱ = (ℱ ×ˢ ℱ).image (fun p ↦ symmDiff p.1 p.2) := by
  rfl

/-- Membership characterization for `symmDiffSet`. -/
@[simp]
theorem mem_symmDiffSet {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {D : Finset α} :
    D ∈ symmDiffSet ℱ ↔ ∃ F ∈ ℱ, ∃ G ∈ ℱ, symmDiff F G = D := by
  simp only [symmDiffSet, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨F, G, ⟨hF, hG⟩, h⟩ ↦ ⟨F, hF, G, hG, h⟩,
    fun ⟨F, hF, G, hG, h⟩ ↦ ⟨F, G, ⟨hF, hG⟩, h⟩⟩

/-- Monotonicity of `symmDiffSet`. -/
theorem symmDiffSet_mono {α : Type*} [DecidableEq α] {ℱ 𝒢 : Finset (Finset α)} (h : ℱ ⊆ 𝒢) :
    symmDiffSet ℱ ⊆ symmDiffSet 𝒢 := by
  intro D hD
  rcases mem_symmDiffSet.mp hD with ⟨F, hF, G, hG, rfl⟩
  exact mem_symmDiffSet.mpr ⟨F, h hF, G, h hG, rfl⟩

/-- The `i`-th level slice `𝒢^(i) = {G ∈ 𝒢 : |G| = i}`. -/
def levelSlice {α : Type*} (𝒢 : Finset (Finset α)) (i : ℕ) : Finset (Finset α) :=
  𝒢.filter (fun G ↦ #G = i)

/-- Unfolding identity for `levelSlice`. -/
theorem levelSlice_def {α : Type*} (𝒢 : Finset (Finset α)) (i : ℕ) :
    levelSlice 𝒢 i = 𝒢.filter (fun G ↦ #G = i) := by
  rfl

/-- Membership characterization for `levelSlice`. -/
@[simp]
theorem mem_levelSlice {α : Type*} {𝒢 : Finset (Finset α)} {i : ℕ} {G : Finset α} :
    G ∈ levelSlice 𝒢 i ↔ G ∈ 𝒢 ∧ #G = i := by
  simp [levelSlice]

/-- Every level slice is `i`-uniform. -/
theorem sized_levelSlice {α : Type*} (𝒢 : Finset (Finset α)) (i : ℕ) :
    (levelSlice 𝒢 i : Set (Finset α)).Sized i := by
  intro G hG
  exact (mem_levelSlice.mp hG).2

/-- The section `𝒢(A, B) = {G \ A : G ∈ 𝒢, G ∩ B = A}`. -/
def sectionFamily {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (A B : Finset α) :
    Finset (Finset α) :=
  (𝒢.filter (fun G ↦ G ∩ B = A)).image (fun G ↦ G \ A)

/-- Unfolding identity for `sectionFamily`. -/
theorem sectionFamily_def {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (A B : Finset α) :
    sectionFamily 𝒢 A B = (𝒢.filter (fun G ↦ G ∩ B = A)).image (fun G ↦ G \ A) := by
  rfl

/-- Membership characterization for `sectionFamily` when `A ⊆ B`. -/
theorem mem_sectionFamily {α : Type*} [DecidableEq α] {𝒢 : Finset (Finset α)} {A B T : Finset α}
    (hAB : A ⊆ B) :
    T ∈ sectionFamily 𝒢 A B ↔ Disjoint T B ∧ T ∪ A ∈ 𝒢 := by
  simp only [sectionFamily, mem_image, mem_filter]
  constructor
  · rintro ⟨G, ⟨hG, hGB⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hxB
      have hxG : x ∈ G := (mem_sdiff.mp hx).1
      have hxA : x ∉ A := (mem_sdiff.mp hx).2
      exact hxA (hGB ▸ mem_inter.mpr ⟨hxG, hxB⟩)
    · have hAG : A ⊆ G := hGB ▸ inter_subset_left
      rwa [sdiff_union_of_subset hAG]
  · rintro ⟨hTB, hTA⟩
    refine ⟨T ∪ A, ⟨hTA, ?_⟩, ?_⟩
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hxT | hxA, hxB⟩
        · exact False.elim (Finset.disjoint_left.mp hTB hxT hxB)
        · exact hxA
      · intro hxA
        exact ⟨Or.inr hxA, hAB hxA⟩
    · have hTA_disj : Disjoint T A := hTB.mono_right hAB
      exact union_sdiff_cancel_right hTA_disj

/-- Cardinality of `sectionFamily 𝒢 A B` equals the count of `G ∈ 𝒢` with `G ∩ B = A`. -/
theorem card_sectionFamily {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (A B : Finset α) :
    #(sectionFamily 𝒢 A B) = #{G ∈ 𝒢 | G ∩ B = A} := by
  rw [sectionFamily, card_image_of_injOn]
  intro G₁ hG₁ G₂ hG₂ hEq
  have h1 : A ⊆ G₁ := (mem_filter.mp hG₁).2 ▸ inter_subset_left
  have h2 : A ⊆ G₂ := (mem_filter.mp hG₂).2 ▸ inter_subset_left
  have := congrArg (· ∪ A) hEq
  simpa [sdiff_union_of_subset h1, sdiff_union_of_subset h2] using this

/-- The avoidance family `𝒢(\overline{B}) = {G ∈ 𝒢 : G ∩ B = ∅}`. -/
def avoidFamily {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (B : Finset α) :
    Finset (Finset α) :=
  𝒢.filter (fun G ↦ Disjoint G B)

/-- Unfolding identity for `avoidFamily`. -/
theorem avoidFamily_def {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (B : Finset α) :
    avoidFamily 𝒢 B = 𝒢.filter (fun G ↦ Disjoint G B) := by
  rfl

/-- Membership characterization for `avoidFamily`. -/
@[simp]
theorem mem_avoidFamily {α : Type*} [DecidableEq α] {𝒢 : Finset (Finset α)} {B G : Finset α} :
    G ∈ avoidFamily 𝒢 B ↔ G ∈ 𝒢 ∧ Disjoint G B := by
  simp [avoidFamily]

/-- `avoidFamily 𝒢 B` coincides with `sectionFamily 𝒢 ∅ B`. -/
theorem avoidFamily_eq_sectionFamily_empty {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α))
    (B : Finset α) : avoidFamily 𝒢 B = sectionFamily 𝒢 ∅ B := by
  ext G
  simp [avoidFamily, sectionFamily, Finset.disjoint_iff_inter_eq_empty]

/-- The link family `𝒢(x) = {G \ {x} : G ∈ 𝒢, x ∈ G}`. -/
def linkElem {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (𝒢.filter (fun G ↦ x ∈ G)).image (fun G ↦ G.erase x)

/-- Unfolding identity for `linkElem`. -/
theorem linkElem_def {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (x : α) :
    linkElem 𝒢 x = (𝒢.filter (fun G ↦ x ∈ G)).image (fun G ↦ G.erase x) := by
  rfl

/-- Membership characterization for `linkElem`. -/
@[simp]
theorem mem_linkElem {α : Type*} [DecidableEq α] {𝒢 : Finset (Finset α)} {x : α} {T : Finset α} :
    T ∈ linkElem 𝒢 x ↔ x ∉ T ∧ insert x T ∈ 𝒢 := by
  simp only [linkElem, mem_image, mem_filter]
  constructor
  · rintro ⟨G, ⟨hG, hxG⟩, rfl⟩
    exact ⟨notMem_erase x G, by rwa [insert_erase hxG]⟩
  · rintro ⟨hxT, hT⟩
    exact ⟨insert x T, ⟨hT, mem_insert_self x T⟩, erase_insert hxT⟩

/-- Cardinality of `linkElem 𝒢 x`. -/
theorem card_linkElem {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (x : α) :
    #(linkElem 𝒢 x) = #{G ∈ 𝒢 | x ∈ G} := by
  rw [linkElem, card_image_of_injOn]
  intro G₁ hG₁ G₂ hG₂ hEq
  have hx1 := (mem_filter.mp hG₁).2
  have hx2 := (mem_filter.mp hG₂).2
  have := congrArg (insert x) hEq
  simpa [insert_erase hx1, insert_erase hx2] using this

/-- The element-avoidance family `𝒢(\overline{x}) = {G ∈ 𝒢 : x ∉ G}`. -/
def avoidElem {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  𝒢.filter (fun G ↦ x ∉ G)

/-- Unfolding identity for `avoidElem`. -/
theorem avoidElem_def {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α)) (x : α) :
    avoidElem 𝒢 x = 𝒢.filter (fun G ↦ x ∉ G) := by
  rfl

/-- Membership characterization for `avoidElem`. -/
@[simp]
theorem mem_avoidElem {α : Type*} [DecidableEq α] {𝒢 : Finset (Finset α)} {x : α} {G : Finset α} :
    G ∈ avoidElem 𝒢 x ↔ G ∈ 𝒢 ∧ x ∉ G := by
  simp [avoidElem]

/-- Partition of `|𝒢|` into `|𝒢(x)| + |𝒢(\overline{x})|`. -/
theorem card_linkElem_add_card_avoidElem {α : Type*} [DecidableEq α] (𝒢 : Finset (Finset α))
    (x : α) : #(linkElem 𝒢 x) + #(avoidElem 𝒢 x) = #𝒢 := by
  rw [card_linkElem, avoidElem_def]
  rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hx ↦ hx h)]
  congr 1
  ext G
  simp only [mem_union, mem_filter]
  tauto

/-- The `q`-th level shade `∇^q ℱ = {Q ∈ ([n] choose q) : ∃ F ∈ ℱ, F ⊆ Q}`. -/
def shade {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (ℱ : Finset (Finset α)) :
    Finset (Finset α) :=
  ((Finset.univ : Finset α).powersetCard q).filter (fun Q ↦ ∃ F ∈ ℱ, F ⊆ Q)

/-- Unfolding identity for `shade`. -/
theorem shade_def {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (ℱ : Finset (Finset α)) :
    shade q ℱ = ((Finset.univ : Finset α).powersetCard q).filter (fun Q ↦ ∃ F ∈ ℱ, F ⊆ Q) := by
  rfl

/-- Membership characterization for `shade`. -/
@[simp]
theorem mem_shade {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ} {ℱ : Finset (Finset α)}
    {Q : Finset α} : Q ∈ shade q ℱ ↔ #Q = q ∧ ∃ F ∈ ℱ, F ⊆ Q := by
  simp [shade]

/-- `shade q ℱ` is `q`-uniform. -/
theorem sized_shade {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (ℱ : Finset (Finset α)) :
    (shade q ℱ : Set (Finset α)).Sized q := by
  intro Q hQ
  exact (mem_shade.mp hQ).1

/-- The shade of an intersecting family is intersecting. -/
theorem intersecting_shade {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Intersecting) :
    (shade q ℱ : Set (Finset α)).Intersecting := by
  intro Q₁ hQ₁ Q₂ hQ₂
  rcases (mem_shade.mp hQ₁).2 with ⟨F₁, hF₁, hF₁Q₁⟩
  rcases (mem_shade.mp hQ₂).2 with ⟨F₂, hF₂, hF₂Q₂⟩
  intro hDisj
  exact hℱ hF₁ hF₂ (hDisj.mono hF₁Q₁ hF₂Q₂)

/-- The `p`-th level shadow `Δ^p ℱ = {P ∈ ([n] choose p) : ∃ F ∈ ℱ, P ⊆ F}`. -/
def shadowLevel {α : Type*} [Fintype α] [DecidableEq α] (p : ℕ) (ℱ : Finset (Finset α)) :
    Finset (Finset α) :=
  ((Finset.univ : Finset α).powersetCard p).filter (fun P ↦ ∃ F ∈ ℱ, P ⊆ F)

/-- Unfolding identity for `shadowLevel`. -/
theorem shadowLevel_def {α : Type*} [Fintype α] [DecidableEq α] (p : ℕ) (ℱ : Finset (Finset α)) :
    shadowLevel p ℱ =
      ((Finset.univ : Finset α).powersetCard p).filter (fun P ↦ ∃ F ∈ ℱ, P ⊆ F) := by
  rfl

/-- Membership characterization for `shadowLevel`. -/
@[simp]
theorem mem_shadowLevel {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ} {ℱ : Finset (Finset α)}
    {P : Finset α} : P ∈ shadowLevel p ℱ ↔ #P = p ∧ ∃ F ∈ ℱ, P ⊆ F := by
  simp [shadowLevel]

/-- `shadowLevel p ℱ` is `p`-uniform. -/
theorem sized_shadowLevel {α : Type*} [Fintype α] [DecidableEq α] (p : ℕ)
    (ℱ : Finset (Finset α)) : (shadowLevel p ℱ : Set (Finset α)).Sized p := by
  intro P hP
  exact (mem_shadowLevel.mp hP).1

/-- The Frankl–Kiselev–Kupavskii symmetric-difference conjecture: for every intersecting
`k`-uniform family `ℱ ⊆ ([n] choose k)` with `10 * k < n`,
`|𝒮𝒟(ℱ)| ≤ ∑_{l=0}^{k-1} (n - 1).choose (2 * l)`. -/
def fkkConjecture : Prop :=
  ∀ (n k : ℕ) (ℱ : Finset (Finset (Fin n))),
    (ℱ : Set (Finset (Fin n))).Sized k →
    (ℱ : Set (Finset (Fin n))).Intersecting →
    10 * k < n →
    #(symmDiffSet ℱ) ≤ ∑ l ∈ range k, (n - 1).choose (2 * l)

/-- Unfolding identity for `fkkConjecture`. -/
theorem fkkConjecture_def :
    fkkConjecture =
      ∀ (n k : ℕ) (ℱ : Finset (Finset (Fin n))),
        (ℱ : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).Intersecting →
        10 * k < n →
        #(symmDiffSet ℱ) ≤ ∑ l ∈ range k, (n - 1).choose (2 * l) := by
  rfl

/-! ### Shadow / Shade Iterates and Diversity -/

/-- For a `k`-uniform family `ℱ` and `p ≤ k`, `shadowLevel p ℱ` equals `∂^[k - p] ℱ`. -/
theorem shadowLevel_eq_shadow_iterate {α : Type*} [Fintype α] [DecidableEq α] {k p : ℕ}
    (hp : p ≤ k) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k) :
    shadowLevel p ℱ = ∂^[k - p] ℱ := by
  have key : ∀ d : ℕ, d ≤ k → shadowLevel (k - d) ℱ = ∂^[d] ℱ := by
    intro d
    induction d with
    | zero =>
      intro _
      ext P
      simp only [Nat.sub_zero, Function.iterate_zero, id_eq, mem_shadowLevel]
      constructor
      · rintro ⟨hP, F, hF, hPF⟩
        have hEq : P = F := eq_of_subset_of_card_le hPF (by rw [hℱ hF, hP])
        rwa [hEq]
      · intro hP
        exact ⟨hℱ hP, P, hP, Subset.rfl⟩
    | succ d ih =>
      intro hd
      rw [Function.iterate_succ_apply', ← ih (Nat.le_of_succ_le hd)]
      ext P
      simp only [mem_shadowLevel, Finset.mem_shadow_iff_insert_mem]
      constructor
      · rintro ⟨hP, F, hF, hPF⟩
        have hcardlt : #P < #F := by rw [hP, hℱ hF]; omega
        obtain ⟨a, haF, haP⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardlt
        refine ⟨a, haP, ?_⟩
        refine ⟨?_, F, hF, insert_subset_iff.mpr ⟨haF, hPF⟩⟩
        rw [card_insert_of_notMem haP, hP]
        omega
      · rintro ⟨a, haP, hcard, F, hF, hSub⟩
        rw [card_insert_of_notMem haP] at hcard
        refine ⟨by omega, F, hF, Subset.trans (subset_insert a P) hSub⟩
  simpa [Nat.sub_sub_self hp] using key (k - p) (Nat.sub_le k p)

/-- For a `k`-uniform family `ℱ` and `k ≤ q`, `shade q ℱ` equals `(∂⁺)^[q - k] ℱ`. -/
theorem shade_eq_upShadow_iterate {α : Type*} [Fintype α] [DecidableEq α] {k q : ℕ}
    (hq : k ≤ q) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k) :
    shade q ℱ = (∂⁺)^[q - k] ℱ := by
  have key : ∀ d : ℕ, shade (k + d) ℱ = (∂⁺)^[d] ℱ := by
    intro d
    induction d with
    | zero =>
      ext Q
      simp only [Nat.add_zero, Function.iterate_zero, id_eq, mem_shade]
      constructor
      · rintro ⟨hQ, F, hF, hFQ⟩
        have hEq : F = Q := eq_of_subset_of_card_le hFQ (by rw [hℱ hF, hQ])
        rwa [← hEq]
      · intro hQ
        exact ⟨hℱ hQ, Q, hQ, Subset.rfl⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply', ← ih]
      ext Q
      simp only [mem_shade, Finset.mem_upShadow_iff_erase_mem]
      constructor
      · rintro ⟨hQ, F, hF, hFQ⟩
        have hcardlt : #F < #Q := by rw [hQ, hℱ hF]; omega
        obtain ⟨a, haQ, haF⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardlt
        refine ⟨a, haQ, ?_⟩
        refine ⟨?_, F, hF, ?_⟩
        · rw [card_erase_of_mem haQ, hQ]; omega
        · exact subset_erase.mpr ⟨hFQ, haF⟩
      · rintro ⟨a, haQ, hcard, F, hF, hSub⟩
        have hQpos : 1 ≤ #Q := card_pos.mpr ⟨a, haQ⟩
        rw [card_erase_of_mem haQ] at hcard
        refine ⟨by omega, F, hF, Subset.trans hSub (erase_subset a Q)⟩
  simpa [Nat.add_sub_cancel' hq] using key (q - k)

/-- For a `k`-uniform family `ℱ` on `α` with `k ≤ q < |α|`, `γ(ℱ) = 0 ↔ γ(∇^q ℱ) = 0`. -/
theorem diversity_shade_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α] {k q : ℕ}
    (hkq : k ≤ q) (hqn : q < Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) :
    (shade q ℱ).diversity = 0 ↔ ℱ.diversity = 0 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [Finset.diversity_eq_zero_iff, Finset.diversity_eq_zero_iff]
  simp only [Set.isStarFamily_iff, mem_coe, mem_shade]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun F hF ↦ ?_⟩
    by_contra hxF
    have hcard : #(Finset.univ.erase x \ F) = Fintype.card α - 1 - k := by
      have hSub : F ⊆ Finset.univ.erase x := subset_erase.mpr ⟨subset_univ F, hxF⟩
      rw [card_sdiff_of_subset hSub, card_erase_of_mem (mem_univ x), card_univ, hℱ hF]
    have hle : q - k ≤ #(Finset.univ.erase x \ F) := by omega
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hle
    have hDisj : Disjoint F T := by
      rw [Finset.disjoint_right]
      intro a haT haF
      exact (mem_sdiff.mp (hTsub haT)).2 haF
    have hQmem : #(F ∪ T) = q ∧ ∃ F' ∈ ℱ, F' ⊆ F ∪ T :=
      ⟨by rw [card_union_of_disjoint hDisj, hℱ hF, hTcard]; omega, F, hF, subset_union_left⟩
    have hxFT : x ∈ F ∪ T := hx hQmem
    rcases mem_union.mp hxFT with hxF' | hxT
    · exact hxF hxF'
    · exact (notMem_erase x Finset.univ) (mem_sdiff.mp (hTsub hxT)).1
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rintro Q ⟨_, F, hF, hFQ⟩
    exact hFQ (hx hF)

/-- If `γ(ℱ) ≥ 1` and `k ≤ q`, then `γ(∇^q ℱ) ≥ (|α| - k - 1).choose (q - k)`. -/
theorem diversity_shade_ge_of_diversity_pos {α : Type*} [Fintype α] [DecidableEq α] {k q : ℕ}
    (hkq : k ≤ q) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hdiv : 1 ≤ ℱ.diversity) :
    (Fintype.card α - k - 1).choose (q - k) ≤ (shade q ℱ).diversity := by
  by_cases hα : Fintype.card α = 0
  · rw [hα]
    by_cases hkq' : q = k
    · have hEq : shade q ℱ = ℱ := by
        rw [hkq']
        simpa [Nat.sub_self] using shade_eq_upShadow_iterate (le_rfl (a := k)) hℱ
      rw [hEq, hkq', Nat.sub_self, Nat.choose_zero_right]
      exact hdiv
    · have hpos : 0 < q - k := by omega
      simp [Nat.choose_eq_zero_of_lt hpos]
  · have : Nonempty α := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hα)
    obtain ⟨x, hx⟩ := Finset.exists_card_filter_notMem_eq_diversity (shade q ℱ)
    rw [← hx]
    have hxpos : 1 ≤ #{F ∈ ℱ | x ∉ F} := hdiv.trans (Finset.diversity_le_card_filter_notMem ℱ x)
    obtain ⟨F, hFmem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hxpos)
    rcases mem_filter.mp hFmem with ⟨hF, hxF⟩
    set R : Finset α := (Finset.univ.erase x) \ F
    have hRcard : #R = Fintype.card α - k - 1 := by
      have hSub : F ⊆ Finset.univ.erase x := subset_erase.mpr ⟨subset_univ F, hxF⟩
      rw [card_sdiff_of_subset hSub, card_erase_of_mem (mem_univ x), card_univ, hℱ hF]
      omega
    have hMap : (R.powersetCard (q - k)).image (fun T ↦ F ∪ T) ⊆
        (shade q ℱ).filter (fun Q ↦ x ∉ Q) := by
      intro Q hQ
      rcases mem_image.mp hQ with ⟨T, hT, rfl⟩
      rcases mem_powersetCard.mp hT with ⟨hTR, hTcard⟩
      have hDisj : Disjoint F T := by
        rw [Finset.disjoint_right]
        intro a haT haF
        exact (mem_sdiff.mp (hTR haT)).2 haF
      rw [mem_filter, mem_shade]
      refine ⟨⟨?_, F, hF, subset_union_left⟩, ?_⟩
      · rw [card_union_of_disjoint hDisj, hℱ hF, hTcard]; omega
      · rw [mem_union, not_or]
        exact ⟨hxF, fun hxT ↦ (notMem_erase x Finset.univ) (mem_sdiff.mp (hTR hxT)).1⟩
    have hInj : Set.InjOn (fun T : Finset α ↦ F ∪ T) (R.powersetCard (q - k) : Set (Finset α)) := by
      intro T₁ hT₁ T₂ hT₂ hEq
      have hD1 : Disjoint F T₁ := by
        rw [Finset.disjoint_right]
        intro a haT haF
        exact (mem_sdiff.mp ((mem_powersetCard.mp hT₁).1 haT)).2 haF
      have hD2 : Disjoint F T₂ := by
        rw [Finset.disjoint_right]
        intro a haT haF
        exact (mem_sdiff.mp ((mem_powersetCard.mp hT₂).1 haT)).2 haF
      have := congrArg (· \ F) hEq
      simpa [union_sdiff_cancel_left hD1, union_sdiff_cancel_left hD2] using this
    calc
      (Fintype.card α - k - 1).choose (q - k)
          = #(R.powersetCard (q - k)) := by rw [card_powersetCard, hRcard]
      _ = #((R.powersetCard (q - k)).image (fun T ↦ F ∪ T)) := (card_image_of_injOn hInj).symm
      _ ≤ #{Q ∈ shade q ℱ | x ∉ Q} := card_le_card hMap

/-! ### Full Star Symmetric-Difference Cardinality -/

/-- Exact symmetric-difference cardinality of a full star: for `1 ≤ k` and `2 * k - 1 ≤ |α|`,
`|𝒮𝒟(𝒮_x)| = ∑_{l=0}^{k-1} (|α| - 1).choose (2 * l)`. -/
theorem card_symmDiffSet_fullStar {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k - 1 ≤ Fintype.card α) (x : α) :
    #(symmDiffSet (fullStar k x)) = ∑ l ∈ range k, (Fintype.card α - 1).choose (2 * l) := by
  set U : Finset α := Finset.univ.erase x
  have hUcard : #U = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ x), card_univ]
  have hEq : symmDiffSet (fullStar k x) =
      (range k).biUnion (fun l ↦ U.powersetCard (2 * l)) := by
    ext D
    simp only [mem_symmDiffSet, mem_fullStar, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨F, ⟨hFc, hxF⟩, G, ⟨hGc, hxG⟩, rfl⟩
      have hSub : symmDiff F G ⊆ U := by
        intro a ha
        refine mem_erase.mpr ⟨?_, mem_univ a⟩
        rintro rfl
        rw [mem_symmDiff] at ha
        exact ha.elim (fun h ↦ h.2 hxG) (fun h ↦ h.2 hxF)
      have hInt : 1 ≤ #(F ∩ G) := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxF, hxG⟩⟩
      have hIntLe : #(F ∩ G) ≤ k := (card_le_card inter_subset_left).trans_eq hFc
      have hSDcard : #(symmDiff F G) = 2 * (k - #(F ∩ G)) := by
        have h1 : #(F \ G) + #(F ∩ G) = #F := card_sdiff_add_card_inter F G
        have h2 : #(G \ F) + #(G ∩ F) = #G := card_sdiff_add_card_inter G F
        rw [inter_comm] at h2
        rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
        omega
      exact ⟨k - #(F ∩ G), by omega, hSub, hSDcard⟩
    · rintro ⟨l, hlk, hDU, hDcard⟩
      obtain ⟨D₁, hD₁D, hD₁card⟩ := exists_subset_card_eq (show l ≤ #D by omega)
      set D₂ : Finset α := D \ D₁
      have hD₂card : #D₂ = l := by
        rw [card_sdiff_of_subset hD₁D, hDcard, hD₁card]; omega
      have hUrem : k - 1 - l ≤ #(U \ D) := by
        rw [card_sdiff_of_subset hDU, hUcard, hDcard]; omega
      obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq hUrem
      have hxC : x ∉ C := fun hx ↦ (notMem_erase x Finset.univ) (mem_sdiff.mp (hCsub hx)).1
      have hxD₁ : x ∉ D₁ := fun hx ↦ (notMem_erase x Finset.univ) (hDU (hD₁D hx))
      have hxD₂ : x ∉ D₂ := fun hx ↦ (notMem_erase x Finset.univ) (hDU (sdiff_subset hx))
      have hD₁C : Disjoint D₁ C := Finset.disjoint_right.mpr fun a haC haD₁ ↦
        (mem_sdiff.mp (hCsub haC)).2 (hD₁D haD₁)
      have hD₂C : Disjoint D₂ C := Finset.disjoint_right.mpr fun a haC haD₂ ↦
        (mem_sdiff.mp (hCsub haC)).2 (sdiff_subset haD₂)
      set F : Finset α := insert x (C ∪ D₁)
      set G : Finset α := insert x (C ∪ D₂)
      refine ⟨F, ⟨?_, mem_insert_self x _⟩, G, ⟨?_, mem_insert_self x _⟩, ?_⟩
      · rw [card_insert_of_notMem (by simp [hxC, hxD₁]), card_union_of_disjoint hD₁C.symm,
          hCcard, hD₁card]
        omega
      · rw [card_insert_of_notMem (by simp [hxC, hxD₂]), card_union_of_disjoint hD₂C.symm,
          hCcard, hD₂card]
        omega
      · ext a
        simp only [F, G, D₂, mem_symmDiff, mem_insert, mem_union, mem_sdiff]
        by_cases haD₁ : a ∈ D₁
        · have haD : a ∈ D := hD₁D haD₁
          have hax : a ≠ x := fun h ↦ hxD₁ (h ▸ haD₁)
          have haC : a ∉ C := Finset.disjoint_left.mp hD₁C haD₁
          simp [haD₁, haD, hax, haC]
        · by_cases haD : a ∈ D
          · have hax : a ≠ x := fun h ↦ (notMem_erase x Finset.univ) (hDU (h ▸ haD))
            have haC : a ∉ C := fun h ↦ (mem_sdiff.mp (hCsub h)).2 haD
            simp [haD₁, haD, hax, haC]
          · simp only [haD₁, haD, false_and, or_false]
            tauto
  rw [hEq, card_biUnion]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [card_powersetCard, hUcard]
  · intro l₁ _ l₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    have h1 := (mem_powersetCard.mp hD₁).2
    have h2 := (mem_powersetCard.mp hD₂).2
    exact hne (by omega)

/-- Any star `ℱ ⊆ ([n] choose k)` satisfies `|𝒮𝒟(ℱ)| ≤ ∑_{l=0}^{k-1} (n-1).choose (2*l)`. -/
theorem card_symmDiffSet_le_of_isStarFamily {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k - 1 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hstar : (ℱ : Set (Finset α)).IsStarFamily) :
    #(symmDiffSet ℱ) ≤ ∑ l ∈ range k, (Fintype.card α - 1).choose (2 * l) := by
  obtain ⟨x, hx⟩ := Set.isStarFamily_iff.mp hstar
  have hsub : ℱ ⊆ fullStar k x := fun F hF ↦ mem_fullStar.mpr ⟨hℱ hF, hx hF⟩
  calc
    #(symmDiffSet ℱ) ≤ #(symmDiffSet (fullStar k x)) := card_le_card (symmDiffSet_mono hsub)
    _ = ∑ l ∈ range k, (Fintype.card α - 1).choose (2 * l) := card_symmDiffSet_fullStar hk hn x

/-! ### Equations `(3.1)`–`(3.3)`: Lower Bound on `|𝒮𝒟(ℱ)^(2k-2)|` and `|ℱ'|` -/

/-- Every symmetric difference of two intersecting `k`-sets has even size `2*i` with `i < k`. -/
theorem card_symmDiff_of_intersecting {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hInt : (ℱ : Set (Finset α)).Intersecting) {D : Finset α} (hD : D ∈ symmDiffSet ℱ) :
    ∃ i < k, #D = 2 * i := by
  rcases mem_symmDiffSet.mp hD with ⟨F, hF, G, hG, rfl⟩
  have hne : (F ∩ G).Nonempty := Finset.not_disjoint_iff.mp (hInt hF hG) |>.elim fun x ⟨hxF, hxG⟩ ↦
    ⟨x, mem_inter.mpr ⟨hxF, hxG⟩⟩
  have hIntPos : 1 ≤ #(F ∩ G) := card_pos.mpr hne
  have hIntLe : #(F ∩ G) ≤ k := (card_le_card inter_subset_left).trans_eq (hℱ hF)
  have h1 : #(F \ G) + #(F ∩ G) = #F := card_sdiff_add_card_inter F G
  have h2 : #(G \ F) + #(G ∩ F) = #G := card_sdiff_add_card_inter G F
  rw [inter_comm] at h2
  have hFc := hℱ hF
  have hGc := hℱ hG
  have hSD : #(symmDiff F G) = 2 * (k - #(F ∩ G)) := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    omega
  exact ⟨k - #(F ∩ G), by omega, hSD⟩

/-- Decomposition of `|𝒮𝒟(ℱ)|` into even level slices `0, 2, …, 2k - 2`. -/
theorem card_symmDiffSet_eq_sum_even_slices {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hInt : (ℱ : Set (Finset α)).Intersecting) :
    #(symmDiffSet ℱ) = ∑ i ∈ range k, #(levelSlice (symmDiffSet ℱ) (2 * i)) := by
  have hEq : symmDiffSet ℱ = (range k).biUnion (fun i ↦ levelSlice (symmDiffSet ℱ) (2 * i)) := by
    ext D
    simp only [mem_biUnion, mem_range, mem_levelSlice]
    constructor
    · intro hD
      obtain ⟨i, hik, hDi⟩ := card_symmDiff_of_intersecting hℱ hInt hD
      exact ⟨i, hik, hD, hDi⟩
    · rintro ⟨_, _, hD, _⟩
      exact hD
  conv_lhs => rw [hEq]
  rw [card_biUnion]
  intro i₁ _ i₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro D hD₁ hD₂
  have h1 := (mem_levelSlice.mp hD₁).2
  have h2 := (mem_levelSlice.mp hD₂).2
  exact hne (by omega)

/-- Trivial upper bound `|𝒢^(i)| ≤ |α|.choose i`. -/
theorem card_levelSlice_le_choose {α : Type*} [Fintype α]
    (𝒢 : Finset (Finset α)) (i : ℕ) :
    #(levelSlice 𝒢 i) ≤ (Fintype.card α).choose i := by
  have hSub : levelSlice 𝒢 i ⊆ (Finset.univ : Finset α).powersetCard i := by
    intro G hG
    exact mem_powersetCard.mpr ⟨subset_univ G, (mem_levelSlice.mp hG).2⟩
  exact (card_le_card hSub).trans_eq (by rw [card_powersetCard, card_univ])

/-- Upper bound relating the top symmetric-difference slice and `(2k - 1)`-shade:
`|𝒮𝒟(ℱ)^(2k-2)| ≤ (2k - 1) * |∇^(2k-1) ℱ|`. -/
theorem card_symmDiffSet_top_le_mul_shade {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k) :
    #(levelSlice (symmDiffSet ℱ) (2 * k - 2)) ≤ (2 * k - 1) * #(shade (2 * k - 1) ℱ) := by
  have hSub : levelSlice (symmDiffSet ℱ) (2 * k - 2) ⊆
      (shade (2 * k - 1) ℱ).biUnion (fun Q ↦ Q.powersetCard (2 * k - 2)) := by
    intro D hD
    rcases mem_levelSlice.mp hD with ⟨hDsd, hDcard⟩
    rcases mem_symmDiffSet.mp hDsd with ⟨F, hF, G, hG, rfl⟩
    have h1 : #(F \ G) + #(F ∩ G) = #F := card_sdiff_add_card_inter F G
    have h2 : #(G \ F) + #(G ∩ F) = #G := card_sdiff_add_card_inter G F
    rw [inter_comm] at h2
    have hSD : #(symmDiff F G) = #(F \ G) + #(G \ F) := by
      rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    have hFc := hℱ hF
    have hGc := hℱ hG
    have hIntCard : #(F ∩ G) = 1 := by omega
    have hUcard : #(F ∪ G) = 2 * k - 1 := by
      have := card_union_add_card_inter F G
      omega
    rw [mem_biUnion]
    refine ⟨F ∪ G, mem_shade.mpr ⟨hUcard, F, hF, subset_union_left⟩, ?_⟩
    rw [mem_powersetCard]
    refine ⟨?_, hDcard⟩
    intro a ha
    rw [Finset.mem_symmDiff] at ha
    exact mem_union.mpr (ha.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  calc
    #(levelSlice (symmDiffSet ℱ) (2 * k - 2))
        ≤ #((shade (2 * k - 1) ℱ).biUnion (fun Q ↦ Q.powersetCard (2 * k - 2))) :=
          card_le_card hSub
    _ ≤ ∑ Q ∈ shade (2 * k - 1) ℱ, #(Q.powersetCard (2 * k - 2)) := card_biUnion_le
    _ = ∑ Q ∈ shade (2 * k - 1) ℱ, (2 * k - 1) := by
        refine sum_congr rfl fun Q hQ ↦ ?_
        have hQcard : #Q = 2 * k - 1 := (mem_shade.mp hQ).1
        rw [card_powersetCard, hQcard]
        have hEq : 2 * k - 1 = (2 * k - 2) + 1 := by omega
        rw [hEq, Nat.choose_succ_self_right]
    _ = (2 * k - 1) * #(shade (2 * k - 1) ℱ) := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Helper binomial step identity: `(n - 1).choose (j - 1) * (n - j) = (n - 1).choose j * j`. -/
private lemma choose_pred_mul_sub {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    (n - 1).choose (j - 1) * (n - j) = (n - 1).choose j * j := by
  have h := Nat.choose_succ_right_eq (n - 1) (j - 1)
  have hj_eq : j - 1 + 1 = j := by omega
  have hsub : n - 1 - (j - 1) = n - j := by omega
  rw [hj_eq, hsub] at h
  exact h.symm

/-- Helper ratio bound: for `1 ≤ i ≤ 2k` and `6 * k ≤ n`,
`((n - 1).choose (i - 1) : ℝ) ≤ (1 / 2) * ((n - 1).choose i : ℝ)`. -/
private lemma choose_pred_le_half_choose {n k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k)
    (hn : 6 * k ≤ n) :
    ((n - 1).choose (i - 1) : ℝ) ≤ (1 / 2 : ℝ) * ((n - 1).choose i : ℝ) := by
  have hAbs := choose_pred_mul_sub hi1 (by omega : i ≤ n)
  have hNat : 2 * (n - 1).choose (i - 1) ≤ (n - 1).choose i := by
    have hle : 2 * i ≤ n - i := by omega
    have hmul : (2 * (n - 1).choose (i - 1)) * i ≤ (n - 1).choose i * i := by
      calc
        (2 * (n - 1).choose (i - 1)) * i = (n - 1).choose (i - 1) * (2 * i) := by ring
        _ ≤ (n - 1).choose (i - 1) * (n - i) := Nat.mul_le_mul_left _ hle
        _ = (n - 1).choose i * i := hAbs
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hR : (2 : ℝ) * ((n - 1).choose (i - 1) : ℝ) ≤ ((n - 1).choose i : ℝ) := by
    exact_mod_cast hNat
  linarith

/-- Geometric sum bound on odd binomial coefficients for `k ≥ 4` and `n ≥ 6k`:
`∑_{i=1}^{k-2} (n - 1).choose (2 * i - 1) < (16 / (C - 2)^3) * (n - 1).choose (2 * k - 2)`. -/
theorem sum_odd_choose_lt {n k : ℕ} (hk : 4 ≤ k) (hn : 6 * k ≤ n) :
    (∑ i ∈ Icc 1 (k - 2), ((n - 1).choose (2 * i - 1) : ℝ)) <
      (16 / (((n : ℝ) / (k : ℝ)) - 2) ^ 3) * ((n - 1).choose (2 * k - 2) : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  set C : ℝ := (n : ℝ) / (k : ℝ)
  have hCge : 6 ≤ C := by
    rw [le_div_iff₀ hkpos]
    exact_mod_cast hn
  -- Step 1: ∑_{i=1}^{k-2} C(n-1, 2i-1) < 2 * C(n-1, 2k-5)
  have hStep1 : ∀ m : ℕ, 1 ≤ m → m ≤ k - 2 →
      (∑ i ∈ Icc 1 m, ((n - 1).choose (2 * i - 1) : ℝ)) <
        2 * ((n - 1).choose (2 * m - 1) : ℝ) := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hmle
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.reduceAdd, Icc_self, sum_singleton, Nat.mul_one]
        have hpos : (0 : ℝ) < ((n - 1).choose 1 : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        linarith
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hSplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hSplit, sum_insert (by simp only [mem_Icc]; omega)]
        have hIH := ih hm1 (by omega)
        have hRatio1 : ((n - 1).choose (2 * m - 1) : ℝ) ≤
            (1 / 2 : ℝ) * ((n - 1).choose (2 * m) : ℝ) :=
          choose_pred_le_half_choose (k := k) (by omega) (by omega) hn
        have hRatio2 : ((n - 1).choose (2 * m) : ℝ) ≤
            (1 / 2 : ℝ) * ((n - 1).choose (2 * m + 1) : ℝ) := by
          simpa using choose_pred_le_half_choose (n := n) (k := k) (i := 2 * m + 1)
            (by omega) (by omega) hn
        have hEqIdx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hEqIdx]
        linarith
  have hSumLt : (∑ i ∈ Icc 1 (k - 2), ((n - 1).choose (2 * i - 1) : ℝ)) <
      2 * ((n - 1).choose (2 * k - 5) : ℝ) := by
    have h := hStep1 (k - 2) (by omega) le_rfl
    have hIdx : 2 * (k - 2) - 1 = 2 * k - 5 := by omega
    rwa [hIdx] at h
  -- Step 2: 3-step exact product identity in ℕ, then cast to ℝ
  have h1Nat : (n - 1).choose (2 * k - 5) * (n - (2 * k - 4)) =
      (n - 1).choose (2 * k - 4) * (2 * k - 4) := by
    simpa [show 2 * k - 4 - 1 = 2 * k - 5 by omega] using
      choose_pred_mul_sub (n := n) (j := 2 * k - 4) (by omega) (by omega)
  have h2Nat : (n - 1).choose (2 * k - 4) * (n - (2 * k - 3)) =
      (n - 1).choose (2 * k - 3) * (2 * k - 3) := by
    simpa [show 2 * k - 3 - 1 = 2 * k - 4 by omega] using
      choose_pred_mul_sub (n := n) (j := 2 * k - 3) (by omega) (by omega)
  have h3Nat : (n - 1).choose (2 * k - 3) * (n - (2 * k - 2)) =
      (n - 1).choose (2 * k - 2) * (2 * k - 2) := by
    simpa [show 2 * k - 2 - 1 = 2 * k - 3 by omega] using
      choose_pred_mul_sub (n := n) (j := 2 * k - 2) (by omega) (by omega)
  have hProdNat : (n - 1).choose (2 * k - 5) *
      ((n - (2 * k - 4)) * (n - (2 * k - 3)) * (n - (2 * k - 2))) =
      (n - 1).choose (2 * k - 2) * ((2 * k - 4) * (2 * k - 3) * (2 * k - 2)) := by
    calc
      (n - 1).choose (2 * k - 5) *
          ((n - (2 * k - 4)) * (n - (2 * k - 3)) * (n - (2 * k - 2)))
          = ((n - 1).choose (2 * k - 5) * (n - (2 * k - 4))) *
              (n - (2 * k - 3)) * (n - (2 * k - 2)) := by ring
      _ = ((n - 1).choose (2 * k - 4) * (n - (2 * k - 3))) *
              (n - (2 * k - 2)) * (2 * k - 4) := by rw [h1Nat]; ring
      _ = ((n - 1).choose (2 * k - 3) * (n - (2 * k - 2))) *
              (2 * k - 3) * (2 * k - 4) := by rw [h2Nat]; ring
      _ = (n - 1).choose (2 * k - 2) * ((2 * k - 4) * (2 * k - 3) * (2 * k - 2)) := by
            rw [h3Nat]; ring
  have hNumNat : (2 * k - 4) * (2 * k - 3) * (2 * k - 2) ≤ (2 * k) ^ 3 := by
    have a1 : 2 * k - 4 ≤ 2 * k := by omega
    have a2 : 2 * k - 3 ≤ 2 * k := by omega
    have a3 : 2 * k - 2 ≤ 2 * k := by omega
    calc
      (2 * k - 4) * (2 * k - 3) * (2 * k - 2)
          ≤ (2 * k) * (2 * k) * (2 * k) :=
            Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (2 * k) ^ 3 := by ring
  have hDenNat : (n - 2 * k) ^ 3 ≤
      (n - (2 * k - 4)) * (n - (2 * k - 3)) * (n - (2 * k - 2)) := by
    have c1 : n - 2 * k ≤ n - (2 * k - 4) := by omega
    have c2 : n - 2 * k ≤ n - (2 * k - 3) := by omega
    have c3 : n - 2 * k ≤ n - (2 * k - 2) := by omega
    calc
      (n - 2 * k) ^ 3 = (n - 2 * k) * (n - 2 * k) * (n - 2 * k) := by ring
      _ ≤ (n - (2 * k - 4)) * (n - (2 * k - 3)) * (n - (2 * k - 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul c1 c2) c3
  have hIneNat : (n - 1).choose (2 * k - 5) * (n - 2 * k) ^ 3 ≤
      (n - 1).choose (2 * k - 2) * (2 * k) ^ 3 := by
    calc
      (n - 1).choose (2 * k - 5) * (n - 2 * k) ^ 3
          ≤ (n - 1).choose (2 * k - 5) *
              ((n - (2 * k - 4)) * (n - (2 * k - 3)) * (n - (2 * k - 2))) :=
            Nat.mul_le_mul_left _ hDenNat
      _ = (n - 1).choose (2 * k - 2) * ((2 * k - 4) * (2 * k - 3) * (2 * k - 2)) := hProdNat
      _ ≤ (n - 1).choose (2 * k - 2) * (2 * k) ^ 3 := Nat.mul_le_mul_left _ hNumNat
  have hIneR : ((n - 1).choose (2 * k - 5) : ℝ) * (((n - 2 * k : ℕ) : ℝ) ^ 3) ≤
      ((n - 1).choose (2 * k - 2) : ℝ) * ((2 * (k : ℝ)) ^ 3) := by
    exact_mod_cast hIneNat
  have hSubR : ((n - 2 * k : ℕ) : ℝ) = (C - 2) * (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    dsimp [C]
    field_simp
  rw [hSubR] at hIneR
  have hC2pos : (0 : ℝ) < C - 2 := by linarith
  have hk3pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  have h2Le : 2 * ((n - 1).choose (2 * k - 5) : ℝ) ≤
      (16 / (C - 2) ^ 3) * ((n - 1).choose (2 * k - 2) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hMulK : (2 * ((n - 1).choose (2 * k - 5) : ℝ) * (C - 2) ^ 3) * (k : ℝ) ^ 3 ≤
        (16 * ((n - 1).choose (2 * k - 2) : ℝ)) * (k : ℝ) ^ 3 := by
      have hL : (2 * ((n - 1).choose (2 * k - 5) : ℝ) * (C - 2) ^ 3) * (k : ℝ) ^ 3 =
          2 * (((n - 1).choose (2 * k - 5) : ℝ) * ((C - 2) * (k : ℝ)) ^ 3) := by ring
      have hR : (16 * ((n - 1).choose (2 * k - 2) : ℝ)) * (k : ℝ) ^ 3 =
          2 * (((n - 1).choose (2 * k - 2) : ℝ) * (2 * (k : ℝ)) ^ 3) := by ring
      rw [hL, hR]
      linarith
    exact le_of_mul_le_mul_right hMulK hk3pos
  exact hSumLt.trans_le h2Le

/-- Lower bound on `|𝒮𝒟(ℱ)^(2k-2)|` when `|𝒮𝒟(ℱ)| ≥ ∑_{l=0}^{k-1} C(n - 1, 2l)`. -/
theorem card_symmDiffSet_top_lower {n k : ℕ} (hk : 4 ≤ k) (hn : 6 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hSD : ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ)) :
    (1 - 16 / (((n : ℝ) / (k : ℝ)) - 2) ^ 3) * ((n - 1).choose (2 * k - 2) : ℝ) ≤
      (#(levelSlice (symmDiffSet ℱ) (2 * k - 2)) : ℝ) := by
  have hDecomp := card_symmDiffSet_eq_sum_even_slices hℱ hInt
  have hSplit : ∑ i ∈ range k, #(levelSlice (symmDiffSet ℱ) (2 * i)) =
      (∑ i ∈ range (k - 1), #(levelSlice (symmDiffSet ℱ) (2 * i))) +
        #(levelSlice (symmDiffSet ℱ) (2 * k - 2)) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, sum_range_succ]
    have h2 : 2 * (k - 1) = 2 * k - 2 := by omega
    rw [h2]
  have hLow : ∑ i ∈ range (k - 1), #(levelSlice (symmDiffSet ℱ) (2 * i)) ≤
      ∑ i ∈ range (k - 1), n.choose (2 * i) := by
    refine sum_le_sum fun i _ ↦ ?_
    simpa [Fintype.card_fin] using card_levelSlice_le_choose (symmDiffSet ℱ) (2 * i)
  have hRHSsplit : ∑ i ∈ range k, (n - 1).choose (2 * i) =
      (∑ i ∈ range (k - 1), (n - 1).choose (2 * i)) + (n - 1).choose (2 * k - 2) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, sum_range_succ]
    have h2 : 2 * (k - 1) = 2 * k - 2 := by omega
    rw [h2]
  have hPascal : ∑ i ∈ range (k - 1), n.choose (2 * i) =
      (∑ i ∈ range (k - 1), (n - 1).choose (2 * i)) +
        ∑ i ∈ Icc 1 (k - 2), (n - 1).choose (2 * i - 1) := by
    have hSet : range (k - 1) = insert 0 (Icc 1 (k - 2)) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hSet, sum_insert (by simp), sum_insert (by simp), Nat.choose_zero_right,
      Nat.choose_zero_right, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hn1 : n = (n - 1) + 1 := by omega
    have h2i : 2 * i = (2 * i - 1) + 1 := by omega
    conv_lhs => rw [hn1, h2i, Nat.choose_succ_succ]
    rw [add_comm]
    congr 1
    exact congrArg ((n - 1).choose) (by omega)
  have hNatIne : (n - 1).choose (2 * k - 2) ≤
      #(levelSlice (symmDiffSet ℱ) (2 * k - 2)) +
        ∑ i ∈ Icc 1 (k - 2), (n - 1).choose (2 * i - 1) := by
    omega
  have hRealIne : ((n - 1).choose (2 * k - 2) : ℝ) ≤
      (#(levelSlice (symmDiffSet ℱ) (2 * k - 2)) : ℝ) +
        ∑ i ∈ Icc 1 (k - 2), ((n - 1).choose (2 * i - 1) : ℝ) := by
    exact_mod_cast hNatIne
  have hOdd := sum_odd_choose_lt hk hn
  linarith

/-- Lower bound on `|∇^(2k-1) ℱ|` when `|𝒮𝒟(ℱ)| ≥ ∑_{l=0}^{k-1} C(n - 1, 2l)`. -/
theorem card_shade_lower {n k : ℕ} (hk : 4 ≤ k) (hn : 6 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hSD : ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ)) :
    (1 / (2 * (n : ℝ))) * (n.choose (2 * k - 1) : ℝ) ≤ (#(shade (2 * k - 1) ℱ) : ℝ) := by
  have hTop := card_symmDiffSet_top_lower hk hn hℱ hInt hSD
  have hMulNat := card_symmDiffSet_top_le_mul_shade (by omega) hℱ
  have hMul : (#(levelSlice (symmDiffSet ℱ) (2 * k - 2)) : ℝ) ≤
      (2 * (k : ℝ)) * (#(shade (2 * k - 1) ℱ) : ℝ) := by
    have h1 : (#(levelSlice (symmDiffSet ℱ) (2 * k - 2)) : ℝ) ≤
        ((2 * k - 1 : ℕ) : ℝ) * (#(shade (2 * k - 1) ℱ) : ℝ) := by exact_mod_cast hMulNat
    have h2 : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (#(shade (2 * k - 1) ℱ))]
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set C : ℝ := (n : ℝ) / (k : ℝ)
  have hCge : 6 ≤ C := by
    rw [le_div_iff₀ hkpos]
    exact_mod_cast hn
  have hC2ge : (4 : ℝ) ≤ C - 2 := by linarith
  have hC3 : (64 : ℝ) ≤ (C - 2) ^ 3 := by
    have : (4 : ℝ) ^ 3 ≤ (C - 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hC2ge 3
    linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
  have hFrac : (3 / 4 : ℝ) ≤ 1 - 16 / (C - 2) ^ 3 := by
    have h16 : 16 / (C - 2) ^ 3 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hChooseRel : ((n - 1).choose (2 * k - 2) : ℝ) * (n : ℝ) =
      (n.choose (2 * k - 1) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) := by
    have hNat : n * (n - 1).choose (2 * k - 2) = n.choose (2 * k - 1) * (2 * k - 1) := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) (2 * k - 2)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1 : 2 * k - 2 + 1 = 2 * k - 1 := by omega
      rw [hn1, hk1] at h1
      exact h1
    have : (n : ℝ) * ((n - 1).choose (2 * k - 2) : ℝ) =
        (n.choose (2 * k - 1) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast hNat
    linarith
  have hChooseNN : (0 : ℝ) ≤ ((n - 1).choose (2 * k - 2) : ℝ) := Nat.cast_nonneg _
  have hShade1 : (3 / 4 : ℝ) * ((n - 1).choose (2 * k - 2) : ℝ) ≤
      (2 * (k : ℝ)) * (#(shade (2 * k - 1) ℱ) : ℝ) := by
    nlinarith
  have h38 : (1 / (2 * (n : ℝ))) * (n.choose (2 * k - 1) : ℝ) * (2 * (k : ℝ)) ≤
      (3 / 4 : ℝ) * ((n - 1).choose (2 * k - 2) : ℝ) := by
    have h4k : (4 * (k : ℝ)) ≤ 3 * ((2 * k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hChPos : (0 : ℝ) ≤ (n.choose (2 * k - 1) : ℝ) := Nat.cast_nonneg _
    have hMulN : (1 / (2 * (n : ℝ))) * (n.choose (2 * k - 1) : ℝ) * (2 * (k : ℝ)) * (n : ℝ) ≤
        (3 / 4 : ℝ) * ((n - 1).choose (2 * k - 2) : ℝ) * (n : ℝ) := by
      have hL : (1 / (2 * (n : ℝ))) * (n.choose (2 * k - 1) : ℝ) * (2 * (k : ℝ)) * (n : ℝ) =
          (k : ℝ) * (n.choose (2 * k - 1) : ℝ) := by field_simp
      have hR : (3 / 4 : ℝ) * ((n - 1).choose (2 * k - 2) : ℝ) * (n : ℝ) =
          (3 / 4 : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * (n.choose (2 * k - 1) : ℝ) := by
        nlinarith [hChooseRel]
      rw [hL, hR]
      nlinarith
    exact le_of_mul_le_mul_right hMulN hnpos
  have h2kpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  nlinarith

/-- Density lower bound on the top symmetric-difference slice:
`|𝒮𝒟(ℱ)^(2k-2)| / C(n, 2k - 2) ≥ 1 - 3 / C` for `C = n / k ≥ 6` and `k ≥ 4`. -/
theorem density_symmDiffSet_top_lower {n k : ℕ} (hk : 4 ≤ k) (hn : 6 * k ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hSD : ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ)) :
    1 - 3 / ((n : ℝ) / (k : ℝ)) ≤
      (#(levelSlice (symmDiffSet ℱ) (2 * k - 2)) : ℝ) / (n.choose (2 * k - 2) : ℝ) := by
  have hTop := card_symmDiffSet_top_lower hk hn hℱ hInt hSD
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set C : ℝ := (n : ℝ) / (k : ℝ)
  have hCge : 6 ≤ C := by
    rw [le_div_iff₀ hkpos]
    exact_mod_cast hn
  have hCpos : (0 : ℝ) < C := by linarith
  have hC2pos : (0 : ℝ) < C - 2 := by linarith
  have hChoosePos : (0 : ℝ) < (n.choose (2 * k - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hRel : ((n - 1).choose (2 * k - 2) : ℝ) * (n : ℝ) =
      (n.choose (2 * k - 2) : ℝ) * ((n - (2 * k - 2) : ℕ) : ℝ) := by
    have hNat : (n - 1).choose (2 * k - 2) * n = n.choose (2 * k - 2) * (n - (2 * k - 2)) := by
      have h2 : n * (n - 1).choose (n - (2 * k - 2) - 1) =
          n.choose (n - (2 * k - 2)) * (n - (2 * k - 2)) := by
        have := Nat.add_one_mul_choose_eq (n - 1) (n - (2 * k - 2) - 1)
        have hn1 : n - 1 + 1 = n := by omega
        have hm1 : n - (2 * k - 2) - 1 + 1 = n - (2 * k - 2) := by omega
        rw [hn1, hm1] at this
        exact this
      have hs1 : (n - 1).choose (n - (2 * k - 2) - 1) = (n - 1).choose (2 * k - 2) := by
        rw [← Nat.choose_symm (show 2 * k - 2 ≤ n - 1 by omega)]
        congr 1; omega
      have hs2 : n.choose (n - (2 * k - 2)) = n.choose (2 * k - 2) := by
        rw [Nat.choose_symm (show 2 * k - 2 ≤ n by omega)]
      rw [hs1, hs2] at h2
      linarith
    exact_mod_cast hNat
  have hRatioGe : 1 - 2 / C ≤ ((n - 1).choose (2 * k - 2) : ℝ) / (n.choose (2 * k - 2) : ℝ) := by
    rw [le_div_iff₀ hChoosePos]
    have hGe : (1 - 2 / C) * (n : ℝ) ≤ ((n - (2 * k - 2) : ℕ) : ℝ) := by
      have hCk : (2 / C) * (n : ℝ) = 2 * (k : ℝ) := by dsimp [C]; field_simp
      rw [sub_mul, one_mul, hCk, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; linarith
    have hMul : (1 - 2 / C) * (n.choose (2 * k - 2) : ℝ) * (n : ℝ) ≤
        ((n - 1).choose (2 * k - 2) : ℝ) * (n : ℝ) := by
      rw [hRel]
      have : (1 - 2 / C) * (n.choose (2 * k - 2) : ℝ) * (n : ℝ) =
          (n.choose (2 * k - 2) : ℝ) * ((1 - 2 / C) * (n : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hGe hChoosePos.le
    exact le_of_mul_le_mul_right hMul hnpos
  have hProd : 1 - 3 / C ≤ (1 - 16 / (C - 2) ^ 3) * (1 - 2 / C) := by
    have hEq : (1 - 16 / (C - 2) ^ 3) * (1 - 2 / C) - (1 - 3 / C) =
        ((C - 2) ^ 2 - 16) / (C * (C - 2) ^ 2) := by
      field_simp
      ring
    have hNum : 0 ≤ (C - 2) ^ 2 - 16 := by nlinarith
    have hDen : 0 < C * (C - 2) ^ 2 := by positivity
    linarith [div_nonneg hNum hDen.le]
  have hNonneg : 0 ≤ 1 - 16 / (C - 2) ^ 3 := by
    have hC3 : (64 : ℝ) ≤ (C - 2) ^ 3 := by
      have : (4 : ℝ) ^ 3 ≤ (C - 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
    have h16 : 16 / (C - 2) ^ 3 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  calc
    1 - 3 / C ≤ (1 - 16 / (C - 2) ^ 3) * (1 - 2 / C) := hProd
    _ ≤ (1 - 16 / (C - 2) ^ 3) *
        (((n - 1).choose (2 * k - 2) : ℝ) / (n.choose (2 * k - 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hRatioGe hNonneg
    _ = ((1 - 16 / (C - 2) ^ 3) * ((n - 1).choose (2 * k - 2) : ℝ)) /
        (n.choose (2 * k - 2) : ℝ) := by ring
    _ ≤ (#(levelSlice (symmDiffSet ℱ) (2 * k - 2)) : ℝ) / (n.choose (2 * k - 2) : ℝ) :=
      div_le_div_of_nonneg_right hTop hChoosePos.le

end

end Papers.arxiv_2606_20043

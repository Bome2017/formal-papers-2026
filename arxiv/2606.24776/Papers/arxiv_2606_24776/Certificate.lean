module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu, "A disproof of the uniform
   witness conjecture", arXiv:2606.24776, https://arxiv.org/abs/2606.24776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24776.Construction

/-!
# Missing-Trace Certificate and Canonical Interval Realization

This module verifies that the counterexample pattern family `disproofPattern` satisfies the
missing-trace extension criterion (`Claim 2.3`), deduces `(d + 1)`-uniformity and the
`s`-witness property for `disproofFamily`, and specializes the construction to the explicit
interval family `finDisproofFamily` on `Fin n`.

## Main declarations

* `Papers.arxiv_2606_24776.disproofPattern_criterion`: verification of all five cases of the
  missing-trace certificate `τ(P)` for `disproofPattern`.
* `Papers.arxiv_2606_24776.sized_and_hasForbiddenSubsetAt_disproofFamily`: `(d + 1)`-uniformity
  and `s`-witness property for `disproofFamily`.
* `Papers.arxiv_2606_24776.finDisproofT`, `Papers.arxiv_2606_24776.finDisproofL`,
  `Papers.arxiv_2606_24776.finDisproofFamily`: explicit `Fin n` realization using `[2, 2 + r)`
  and `[2 + r, 2 + 2 * r)`.
* `Papers.arxiv_2606_24776.finDisproofFamily_props`: exact cardinality, uniformity, and
  `s`-witness properties of `finDisproofFamily d s n`.

## Source correspondence

From `uniform_witness_disproof.tex` (`arXiv:2606.24776`):

* Claim `\label{claim:main-certificate}` (`uniform_witness_disproof.tex:241-261`):
  `disproofPattern_criterion` and `sized_and_hasForbiddenSubsetAt_disproofFamily`.
* Section 2 `Fin n` realization (`uniform_witness_disproof.tex:218-239, 263-267`):
  `finDisproofT`, `finDisproofL`, `finDisproofFamily`, and `finDisproofFamily_props`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24776

open Finset
open scoped Nat

/-! ### Claim 2.3: Verification of the extension criterion -/

section DisproofCertificate

variable {α : Type*} [DecidableEq α]

private lemma mem_added_props {v₂ : α} {T L Q : Finset α}
    (hv₂T : v₂ ∉ T) (hv₂L : v₂ ∉ L) (hTL : Disjoint T L)
    (hQ : Q ∈ disproofAddedPattern v₂ T L) :
    v₂ ∈ Q ∧ T ⊆ Q ∧ #T + 1 ≤ #Q := by
  obtain ⟨Z, hZL, rfl⟩ := mem_disproofAddedPattern.mp hQ
  have hv₂Z : v₂ ∉ Z := fun h ↦ hv₂L (hZL h)
  have hTZ : Disjoint T Z := hTL.mono_right hZL
  refine ⟨Finset.mem_insert_self v₂ _, ?_, ?_⟩
  · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  · rw [card_insert_union_of_disjoint hv₂T hv₂Z hTZ]
    omega

private lemma eq_insert_v₁_of_center {v₁ v₂ : α} {T L Q : Finset α}
    (hQC : Q ⊆ disproofCenter v₁ v₂ T L) (hv₁Q : v₁ ∈ Q) (hv₂Q : v₂ ∉ Q) (hTQ : T ⊆ Q) :
    Q = insert v₁ (T ∪ (Q ∩ L)) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
  refine ⟨fun hxQ ↦ ?_, ?_⟩
  · have hxC := mem_disproofCenter.mp (hQC hxQ)
    rcases hxC with rfl | rfl | hxT | hxL
    · exact Or.inl rfl
    · exact False.elim (hv₂Q hxQ)
    · exact Or.inr (Or.inl hxT)
    · exact Or.inr (Or.inr ⟨hxQ, hxL⟩)
  · rintro (rfl | hxT | ⟨hxQ, _⟩)
    · exact hv₁Q
    · exact hTQ hxT
    · exact hxQ

/-- Every pattern in `disproofPattern` satisfies the missing-trace extension criterion. -/
theorem disproofPattern_criterion {d s : ℕ} {v₁ v₂ : α} {T L : Finset α}
    (hv : v₁ ≠ v₂) (hv₁T : v₁ ∉ T) (hv₂T : v₂ ∉ T) (hv₁L : v₁ ∉ L) (hv₂L : v₂ ∉ L)
    (hTL : Disjoint T L) (hs : s ≤ d) (hT : #T = d + 1 - s) (hL : #L = d + 1 - s)
    (hr_ge : 2 ≤ d + 1 - s) (h2r_le : 2 * (d + 1 - s) ≤ d) :
    ∀ P ∈ disproofPattern d v₁ v₂ T L, ∃ τ ⊂ P, #P - #τ ≤ d + 1 - s ∧ #τ ≤ s ∧
      ¬ ∃ Q ∈ disproofPattern d v₁ v₂ T L, Q ∩ P = τ ∧ #Q ≤ #τ + (d + 1 - s) := by
  let r := d + 1 - s
  have hsr : r + 1 ≤ s := by omega
  intro P hP
  rcases mem_disproofPattern.mp hP with ⟨hPstar, _⟩ | hPadd
  · -- Case 3–5: `1 ∈ P` (i.e. `v₁ ∈ P`)
    obtain ⟨hPC, hv₁P, hPle⟩ := mem_disproofStarPattern.mp hPstar
    by_cases hPr : #P ≤ r
    · -- Case 3: `#P ≤ r`, pick `τ = ∅`
      refine ⟨∅, Finset.empty_ssubset.mpr ⟨v₁, hv₁P⟩, by omega, Nat.zero_le s, ?_⟩
      rintro ⟨Q, hQ, hQP, hQcard⟩
      rcases mem_disproofPattern.mp hQ with ⟨hQstar, _⟩ | hQadd
      · have hv₁Q : v₁ ∈ Q := (mem_disproofStarPattern.mp hQstar).2.1
        have hv₁_inter : v₁ ∈ Q ∩ P := Finset.mem_inter.mpr ⟨hv₁Q, hv₁P⟩
        rw [hQP] at hv₁_inter
        exact Finset.notMem_empty v₁ hv₁_inter
      · have hQge := (mem_added_props hv₂T hv₂L hTL hQadd).2.2
        rw [hT] at hQge
        simp only [Finset.card_empty, zero_add] at hQcard
        omega
    · have hPr_gt : r < #P := Nat.lt_of_not_le hPr
      by_cases hPT : Disjoint P T
      · -- Case 4: `#P > r` and `P ∩ T = ∅`, pick `τ ⊆ P ∩ L` of size `#P - r`
        have hsub_PL : #P - r ≤ #(P ∩ L) := by
          have hPsub : P ⊆ insert v₁ (insert v₂ (P ∩ L)) := by
            intro x hxP
            rcases mem_disproofCenter.mp (hPC hxP) with hx1 | hx2 | hxT | hxL
            · rw [hx1]
              exact Finset.mem_insert_self v₁ _
            · rw [hx2]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self v₂ _)
            · exact False.elim (Finset.disjoint_left.mp hPT hxP hxT)
            · exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxP, hxL⟩))
          have hcard_le := Finset.card_le_card hPsub
          have h1 : #(insert v₁ (insert v₂ (P ∩ L))) ≤ #(P ∩ L) + 2 := by
            have ha := Finset.card_insert_le v₁ (insert v₂ (P ∩ L))
            have hb := Finset.card_insert_le v₂ (P ∩ L)
            omega
          omega
        obtain ⟨τ, hτsub, hτcard⟩ := Finset.exists_subset_card_eq hsub_PL
        have hτP : τ ⊆ P := hτsub.trans Finset.inter_subset_left
        have hτL : τ ⊆ L := hτsub.trans Finset.inter_subset_right
        have hv₁τ : v₁ ∉ τ := fun h ↦ hv₁L (hτL h)
        have hτssub : τ ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hτP, fun hEq ↦ hv₁τ (hEq ▸ hv₁P)⟩
        refine ⟨τ, hτssub, by omega, by omega, ?_⟩
        rintro ⟨Q, hQ, hQP, hQcard⟩
        rcases mem_disproofPattern.mp hQ with ⟨hQstar, _⟩ | hQadd
        · have hv₁Q : v₁ ∈ Q := (mem_disproofStarPattern.mp hQstar).2.1
          have hv₁_inter : v₁ ∈ Q ∩ P := Finset.mem_inter.mpr ⟨hv₁Q, hv₁P⟩
          rw [hQP] at hv₁_inter
          exact hv₁τ hv₁_inter
        · obtain ⟨Z, hZL, rfl⟩ := mem_disproofAddedPattern.mp hQadd
          have hτQ : τ ⊆ insert v₂ (T ∪ Z) := hQP ▸ Finset.inter_subset_left
          have hτZ : τ ⊆ Z := fun x hxτ ↦ by
            have hxQ := hτQ hxτ
            simp only [Finset.mem_insert, Finset.mem_union] at hxQ
            rcases hxQ with rfl | hxT | hxZ
            · exact False.elim (hv₂L (hτL hxτ))
            · exact False.elim (Finset.disjoint_left.mp hTL hxT (hτL hxτ))
            · exact hxZ
          have hv₂Z : v₂ ∉ Z := fun h ↦ hv₂L (hZL h)
          have hTZ : Disjoint T Z := hTL.mono_right hZL
          rw [card_insert_union_of_disjoint hv₂T hv₂Z hTZ, hT] at hQcard
          have hτleZ : #τ ≤ #Z := Finset.card_le_card hτZ
          omega
      · -- Case 5: `#P > r` and `P ∩ T ≠ ∅`, pick `t₀ ∈ P ∩ T` and `τ ⊆ P \ {v₁, t₀}`
        obtain ⟨t₀, ht₀P, ht₀T⟩ := Finset.not_disjoint_iff.mp hPT
        have hvt₀ : v₁ ≠ t₀ := fun h ↦ hv₁T (h ▸ ht₀T)
        let P' := (P.erase v₁).erase t₀
        have hP'card : #P' = #P - 2 := by
          have ht₀_er : t₀ ∈ P.erase v₁ := Finset.mem_erase.mpr ⟨hvt₀.symm, ht₀P⟩
          rw [show P' = (P.erase v₁).erase t₀ from rfl,
            Finset.card_erase_of_mem ht₀_er, Finset.card_erase_of_mem hv₁P]
          omega
        have hsub_P' : #P - r ≤ #P' := by omega
        obtain ⟨τ, hτsub, hτcard⟩ := Finset.exists_subset_card_eq hsub_P'
        have hτP : τ ⊆ P := hτsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hv₁τ : v₁ ∉ τ := fun h ↦
          (Finset.notMem_erase v₁ P) ((Finset.erase_subset t₀ (P.erase v₁)) (hτsub h))
        have ht₀τ : t₀ ∉ τ := fun h ↦ (Finset.notMem_erase t₀ (P.erase v₁)) (hτsub h)
        have hτssub : τ ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hτP, fun hEq ↦ hv₁τ (hEq ▸ hv₁P)⟩
        refine ⟨τ, hτssub, by omega, by omega, ?_⟩
        rintro ⟨Q, hQ, hQP, _⟩
        rcases mem_disproofPattern.mp hQ with ⟨hQstar, _⟩ | hQadd
        · have hv₁Q : v₁ ∈ Q := (mem_disproofStarPattern.mp hQstar).2.1
          have hv₁_inter : v₁ ∈ Q ∩ P := Finset.mem_inter.mpr ⟨hv₁Q, hv₁P⟩
          rw [hQP] at hv₁_inter
          exact hv₁τ hv₁_inter
        · have hTQ : T ⊆ Q := (mem_added_props hv₂T hv₂L hTL hQadd).2.1
          have ht₀_inter : t₀ ∈ Q ∩ P := Finset.mem_inter.mpr ⟨hTQ ht₀T, ht₀P⟩
          rw [hQP] at ht₀_inter
          exact ht₀τ ht₀_inter
  · -- Case 1–2: `P ∈ addPart`, so `P = insert v₂ (T ∪ Y)` with `Y ⊆ L`
    obtain ⟨Y, hYL, rfl⟩ := mem_disproofAddedPattern.mp hPadd
    have hv₂Y : v₂ ∉ Y := fun h ↦ hv₂L (hYL h)
    have hTY : Disjoint T Y := hTL.mono_right hYL
    by_cases hY_eq : Y = L
    · -- Case 2: `P = insert v₂ (T ∪ L)`, pick `ℓ₀ ∈ L` and `τ = insert ℓ₀ T`
      rw [hY_eq]
      have hLpos : 0 < #L := by omega
      obtain ⟨ℓ₀, hℓ₀L⟩ := Finset.card_pos.mp hLpos
      let τ := insert ℓ₀ T
      have hℓ₀T : ℓ₀ ∉ T := fun h ↦ Finset.disjoint_left.mp hTL h hℓ₀L
      have hτcard : #τ = r + 1 := by
        rw [show τ = insert ℓ₀ T from rfl, Finset.card_insert_of_notMem hℓ₀T, hT]
      have hτsub : τ ⊆ insert v₂ (T ∪ L) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right T hℓ₀L)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left L hxT)
      have hv₂τ : v₂ ∉ τ := by
        rw [Finset.mem_insert]
        rintro (rfl | h)
        · exact hv₂L hℓ₀L
        · exact hv₂T h
      have hτssub : τ ⊂ insert v₂ (T ∪ L) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hτsub, fun hEq ↦ hv₂τ (hEq ▸ Finset.mem_insert_self v₂ _)⟩
      have hPcard : #(insert v₂ (T ∪ L)) = 1 + 2 * r := by
        rw [card_insert_union_of_disjoint hv₂T hv₂L hTL, hT, hL]
        omega
      refine ⟨τ, hτssub, by omega, by omega, ?_⟩
      rintro ⟨Q, hQ, hQP, _⟩
      rcases mem_disproofPattern.mp hQ with ⟨hQstar, hQnot⟩ | hQadd
      · obtain ⟨hQC, hv₁Q, _⟩ := mem_disproofStarPattern.mp hQstar
        have hv₂Q : v₂ ∉ Q := fun hv₂Q ↦
          hv₂τ (hQP ▸ Finset.mem_inter.mpr ⟨hv₂Q, Finset.mem_insert_self v₂ _⟩)
        have hTQ : T ⊆ Q := fun x hxT ↦ by
          have hxτ : x ∈ τ := Finset.mem_insert_of_mem hxT
          rw [← hQP, Finset.mem_inter] at hxτ
          exact hxτ.1
        have hQL : Q ∩ L = {ℓ₀} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton]
          refine ⟨fun ⟨hxQ, hxL⟩ ↦ ?_, ?_⟩
          · have hx_inter : x ∈ Q ∩ insert v₂ (T ∪ L) :=
              Finset.mem_inter.mpr ⟨hxQ, Finset.mem_insert_of_mem (Finset.mem_union_right T hxL)⟩
            rw [hQP] at hx_inter
            rcases Finset.mem_insert.mp hx_inter with rfl | hxT
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hTL hxT hxL)
          · intro hx_eq
            have hℓ₀_inter : ℓ₀ ∈ τ := Finset.mem_insert_self ℓ₀ T
            rw [← hQP, Finset.mem_inter] at hℓ₀_inter
            rw [hx_eq]
            exact ⟨hℓ₀_inter.1, hℓ₀L⟩
        have hQeq : Q = insert v₁ (T ∪ {ℓ₀}) := by
          rw [← hQL]
          exact eq_insert_v₁_of_center hQC hv₁Q hv₂Q hTQ
        have hssub_sing : ({ℓ₀} : Finset α) ⊂ L := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.singleton_subset_iff.mpr hℓ₀L, fun hEq ↦ ?_⟩
          have hcard := congrArg Finset.card hEq
          rw [Finset.card_singleton, hL] at hcard
          omega
        exact hQnot (mem_disproofRemovedPattern.mpr ⟨{ℓ₀}, hssub_sing, hQeq⟩)
      · have hv₂Q : v₂ ∈ Q := (mem_added_props hv₂T hv₂L hTL hQadd).1
        exact hv₂τ (hQP ▸ Finset.mem_inter.mpr ⟨hv₂Q, Finset.mem_insert_self v₂ _⟩)
    · -- Case 1: `P = insert v₂ (T ∪ Y)` with `Y ⊂ L`, pick `τ = T`
      have hYssub : Y ⊂ L := Finset.ssubset_iff_subset_ne.mpr ⟨hYL, hY_eq⟩
      have hTsub : T ⊆ insert v₂ (T ∪ Y) :=
        Finset.subset_union_left.trans (Finset.subset_insert _ _)
      have hTssub : T ⊂ insert v₂ (T ∪ Y) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, fun hEq ↦ hv₂T (hEq ▸ Finset.mem_insert_self v₂ _)⟩
      have hPcard : #(insert v₂ (T ∪ Y)) = 1 + r + #Y := by
        rw [card_insert_union_of_disjoint hv₂T hv₂Y hTY, hT]
      have hYlt : #Y < r := by
        rw [show r = #L from hL.symm]
        exact Finset.card_lt_card hYssub
      refine ⟨T, hTssub, by omega, by omega, ?_⟩
      rintro ⟨Q, hQ, hQP, hQcard⟩
      rcases mem_disproofPattern.mp hQ with ⟨hQstar, hQnot⟩ | hQadd
      · obtain ⟨hQC, hv₁Q, _⟩ := mem_disproofStarPattern.mp hQstar
        have hv₂Q : v₂ ∉ Q := fun hv₂Q ↦
          hv₂T (hQP ▸ Finset.mem_inter.mpr ⟨hv₂Q, Finset.mem_insert_self v₂ _⟩)
        have hTQ : T ⊆ Q := fun x hxT ↦
          (Finset.mem_inter.mp (hQP ▸ hxT)).1
        have hQeq : Q = insert v₁ (T ∪ (Q ∩ L)) := eq_insert_v₁_of_center hQC hv₁Q hv₂Q hTQ
        by_cases hQL_eq : Q ∩ L = L
        · have hv₁QL : v₁ ∉ Q ∩ L := fun h ↦ hv₁L (Finset.inter_subset_right h)
          have hTQL : Disjoint T (Q ∩ L) := hTL.mono_right Finset.inter_subset_right
          rw [hQeq, card_insert_union_of_disjoint hv₁T hv₁QL hTQL, hQL_eq, hT, hL] at hQcard
          omega
        · have hQL_ssub : Q ∩ L ⊂ L :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hQL_eq⟩
          exact hQnot (mem_disproofRemovedPattern.mpr ⟨Q ∩ L, hQL_ssub, hQeq⟩)
      · have hv₂Q : v₂ ∈ Q := (mem_added_props hv₂T hv₂L hTL hQadd).1
        exact hv₂T (hQP ▸ Finset.mem_inter.mpr ⟨hv₂Q, Finset.mem_insert_self v₂ _⟩)

end DisproofCertificate

/-- Uniformity and `s`-witness property for `disproofFamily`. -/
theorem sized_and_hasForbiddenSubsetAt_disproofFamily {α : Type*} [Fintype α] [DecidableEq α]
    {d s : ℕ} {v₁ v₂ : α} {T L : Finset α}
    (hv : v₁ ≠ v₂) (hv₁T : v₁ ∉ T) (hv₂T : v₂ ∉ T) (hv₁L : v₁ ∉ L) (hv₂L : v₂ ∉ L)
    (hTL : Disjoint T L) (hs : s ≤ d) (hT : #T = d + 1 - s) (hL : #L = d + 1 - s)
    (hr_ge : 2 ≤ d + 1 - s) (h2r_le : 2 * (d + 1 - s) ≤ d) :
    (disproofFamily d v₁ v₂ T L : Set (Finset α)).Sized (d + 1) ∧
      (disproofFamily d v₁ v₂ T L).HasForbiddenSubsetAt s := by
  rw [disproofFamily_def]
  exact sized_and_hasForbiddenSubsetAt_extensionFamily (disjoint_disproofCenter_tail v₁ v₂ T L)
    (fun P hP ↦ disproofPattern_subset_center hP)
    (disproofPattern_criterion hv hv₁T hv₂T hv₁L hv₂L hTL hs hT hL hr_ge h2r_le)

/-! ### Canonical interval realization on `Fin n` -/

section FinConstruction

/-- The first `r = d + 1 - s` elements after `{0, 1}` in `Fin n`: `[2, 2 + r)`. -/
def finDisproofT (d s n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ 2 ≤ x.val ∧ x.val < 2 + (d + 1 - s)

/-- The next `r = d + 1 - s` elements in `Fin n`: `[2 + r, 2 + 2 * r)`. -/
def finDisproofL (d s n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ 2 + (d + 1 - s) ≤ x.val ∧ x.val < 2 + 2 * (d + 1 - s)

/-- The canonical counterexample family on `Fin n` for parameters `(d, s, n)` (defined as `∅`
when `n < 2`). -/
def finDisproofFamily (d s n : ℕ) : Finset (Finset (Fin n)) :=
  if hn : 2 ≤ n then
    disproofFamily d ⟨0, by omega⟩ ⟨1, hn⟩ (finDisproofT d s n) (finDisproofL d s n)
  else
    ∅

/-- Definitional unfolding of `finDisproofT`. -/
theorem finDisproofT_def (d s n : ℕ) :
    finDisproofT d s n =
      Finset.univ.filter fun x : Fin n ↦ 2 ≤ x.val ∧ x.val < 2 + (d + 1 - s) := by
  unfold finDisproofT
  rfl

/-- Definitional unfolding of `finDisproofL`. -/
theorem finDisproofL_def (d s n : ℕ) :
    finDisproofL d s n =
      Finset.univ.filter fun x : Fin n ↦ 2 + (d + 1 - s) ≤ x.val ∧ x.val < 2 + 2 * (d + 1 - s) := by
  unfold finDisproofL
  rfl

/-- Definitional unfolding of `finDisproofFamily` when `2 ≤ n`. -/
theorem finDisproofFamily_def {d s n : ℕ} (hn : 2 ≤ n) :
    finDisproofFamily d s n =
      disproofFamily d ⟨0, by omega⟩ ⟨1, hn⟩ (finDisproofT d s n) (finDisproofL d s n) := by
  unfold finDisproofFamily
  split_ifs
  rfl

private lemma card_filter_fin_Ico {n a b : ℕ} (hbn : b ≤ n) :
    #(Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b) = b - a := by
  have hbij :
      #(Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b) = #(Finset.Ico a b) := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    · rw [Finset.mem_filter] at hx
      exact Finset.mem_Ico.mpr hx.2
    · rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2.trans_le hbn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- When `2 + 2 * (d + 1 - s) ≤ n`, `finDisproofFamily d s n` has exact cardinality
`(n - 1).choose d + (n - 2 * (d + 1 - s) - 2).choose (d - 2 * (d + 1 - s))`, is
`(d + 1)`-uniform, and satisfies `HasForbiddenSubsetAt s` whenever `s ≤ d`, `2 ≤ d + 1 - s`,
and `2 * (d + 1 - s) ≤ d`. -/
theorem finDisproofFamily_props {d s n : ℕ} (hs : s ≤ d) (hr_ge : 2 ≤ d + 1 - s)
    (h2r_le : 2 * (d + 1 - s) ≤ d) (hn : 2 + 2 * (d + 1 - s) ≤ n) :
    #(finDisproofFamily d s n) =
        (n - 1).choose d + (n - 2 * (d + 1 - s) - 2).choose (d - 2 * (d + 1 - s)) ∧
      (finDisproofFamily d s n : Set (Finset (Fin n))).Sized (d + 1) ∧
      (finDisproofFamily d s n).HasForbiddenSubsetAt s := by
  have hn2 : 2 ≤ n := by omega
  let v₁ : Fin n := ⟨0, by omega⟩
  let v₂ : Fin n := ⟨1, hn2⟩
  let T := finDisproofT d s n
  let L := finDisproofL d s n
  have hv : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
  have hv₁T : v₁ ∉ T := by simp [T, finDisproofT_def, v₁]
  have hv₂T : v₂ ∉ T := by simp [T, finDisproofT_def, v₂]
  have hv₁L : v₁ ∉ L := by simp [L, finDisproofL_def, v₁]
  have hv₂L : v₂ ∉ L := by
    simp [L, finDisproofL_def, v₂]
    omega
  have hTL : Disjoint T L := by
    rw [Finset.disjoint_left]
    intro x hxT hxL
    simp only [T, L, finDisproofT_def, finDisproofL_def, Finset.mem_filter, Finset.mem_univ,
      true_and] at hxT hxL
    omega
  have hTcard : #T = d + 1 - s := by
    dsimp only [T]
    rw [finDisproofT_def, card_filter_fin_Ico (by omega)]
    omega
  have hLcard : #L = d + 1 - s := by
    dsimp only [L]
    rw [finDisproofL_def, card_filter_fin_Ico hn]
    omega
  rw [finDisproofFamily_def hn2]
  obtain ⟨hsz, hforb⟩ := sized_and_hasForbiddenSubsetAt_disproofFamily hv hv₁T hv₂T hv₁L hv₂L hTL
    hs hTcard hLcard hr_ge h2r_le
  have hcard := card_disproofFamily hv hv₁T hv₂T hv₁L hv₂L hTL hTcard hLcard h2r_le
  rw [Fintype.card_fin] at hcard
  exact ⟨hcard, hsz, hforb⟩

end FinConstruction

end Papers.arxiv_2606_24776

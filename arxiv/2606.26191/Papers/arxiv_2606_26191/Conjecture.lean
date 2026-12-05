module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On Boolean polynomials and
   the Union-Closed Conjecture", arXiv:2606.26191, https://arxiv.org/abs/2606.26191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Mathlib.Data.Rat.Floor

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Union-Closed and Intersection-Closed Conjectures (`arXiv:2606.26191`, Section 1)

This module formalizes the combinatorial formulations of Section 1 of Mario DeFranco,
*On Boolean polynomials and the Union-Closed Conjecture* (`arXiv:2606.26191`):

- Distinct indexed families of subsets `A : Fin m → Finset (Fin n)` closed under pairwise unions
  (`IsPairwiseUnionClosed`) or pairwise intersections (`IsPairwiseIntersectionClosed`), with
  exact equivalences to `Finset.IsUnionClosed` and `InfClosed` on the image family.
- The fixed-size Union-Closed Conjecture statement `UCC m n` (existence of `j : Fin n` in at
  least `⌈m / 2⌉` sets) and its dual Intersection-Closed Conjecture statement `ICC m n` (existence
  of `j : Fin n` in at most `⌊m / 2⌋` sets).
- Equivalence `ucc_iff_icc` via elementwise complementation `Finset.compl`, and the global
  equivalence `forall_icc_iff_franklUnionClosedConjecture` linking `ICC m n` (`2 ≤ m`, `2 ≤ n`) to
  the canonical open predicate `Finset.FranklUnionClosedConjecture`.
- Unconditional base cases (`icc_two`, `icc_of_fin_two`) and non-vacuity witnesses showing that
  intersection-closed families of `m ≥ 2` distinct subsets of `Fin n` exist when `m ≤ 2 ^ n`.

## Main declarations

* `Papers.arxiv_2606_26191.IsPairwiseUnionClosed`
* `Papers.arxiv_2606_26191.IsPairwiseIntersectionClosed`
* `Papers.arxiv_2606_26191.UCC`, `Papers.arxiv_2606_26191.ICC`
* `Papers.arxiv_2606_26191.ucc_iff_icc`
* `Papers.arxiv_2606_26191.forall_icc_iff_franklUnionClosedConjecture`
* `Papers.arxiv_2606_26191.icc_two`, `Papers.arxiv_2606_26191.icc_of_fin_two`
* `Papers.arxiv_2606_26191.exists_intersectionClosed_fin_two_two`
* `Papers.arxiv_2606_26191.exists_intersectionClosed_fin_three_two`

## Source correspondence

* `ICC.tex`, Section 1 (Introduction):
  - Union-closed condition and `UCC(m, n)`: `IsPairwiseUnionClosed`, `UCC`.
  - Intersection-closed condition and `ICC(m, n)`: `IsPairwiseIntersectionClosed`, `ICC`.
  - Equivalence between `UCC(m, n)` and `ICC(m, n)`: `ucc_iff_icc`.
  - Bridge to `Finset.FranklUnionClosedConjecture`: `forall_icc_iff_franklUnionClosedConjecture`.

## Formalization Notes

None for Section 1 statements. (Minor typographical notation in `ICC.tex`, line 57 writes
`1 ≤ i ≤ n` inside `{ j : 1 ≤ i ≤ n }` for `1 ≤ j ≤ n`.)
-/

@[expose] public section

namespace Papers.arxiv_2606_26191

section FamilyClosure

variable {m n : ℕ}

/-- An indexed family `A : Fin m → Finset (Fin n)` is closed under pairwise unions (`A i₁ ∪ A i₂`
belongs to the range of `A` for all `i₁ < i₂`). -/
def IsPairwiseUnionClosed (A : Fin m → Finset (Fin n)) : Prop :=
  ∀ ⦃i₁ i₂ : Fin m⦄, i₁ < i₂ → ∃ i : Fin m, A i = A i₁ ∪ A i₂

lemma isPairwiseUnionClosed_def (A : Fin m → Finset (Fin n)) :
    IsPairwiseUnionClosed A =
      (∀ ⦃i₁ i₂ : Fin m⦄, i₁ < i₂ → ∃ i : Fin m, A i = A i₁ ∪ A i₂) := rfl

@[simp, grind =]
lemma isPairwiseUnionClosed_iff (A : Fin m → Finset (Fin n)) :
    IsPairwiseUnionClosed A ↔ ∀ i₁ i₂ : Fin m, i₁ < i₂ → ∃ i : Fin m, A i = A i₁ ∪ A i₂ :=
  Iff.rfl

/-- An indexed family `A : Fin m → Finset (Fin n)` is closed under pairwise intersections
(`A i₁ ∩ A i₂` belongs to the range of `A` for all `i₁ < i₂`). -/
def IsPairwiseIntersectionClosed (A : Fin m → Finset (Fin n)) : Prop :=
  ∀ ⦃i₁ i₂ : Fin m⦄, i₁ < i₂ → ∃ i : Fin m, A i = A i₁ ∩ A i₂

lemma isPairwiseIntersectionClosed_def (A : Fin m → Finset (Fin n)) :
    IsPairwiseIntersectionClosed A =
      (∀ ⦃i₁ i₂ : Fin m⦄, i₁ < i₂ → ∃ i : Fin m, A i = A i₁ ∩ A i₂) := rfl

@[simp, grind =]
lemma isPairwiseIntersectionClosed_iff (A : Fin m → Finset (Fin n)) :
    IsPairwiseIntersectionClosed A ↔
      ∀ i₁ i₂ : Fin m, i₁ < i₂ → ∃ i : Fin m, A i = A i₁ ∩ A i₂ :=
  Iff.rfl

/-- Pairwise union-closure for `i₁ < i₂` is equivalent to `Finset.IsUnionClosed` on the image
family `Finset.univ.image A`. -/
theorem isPairwiseUnionClosed_iff_isUnionClosed (A : Fin m → Finset (Fin n)) :
    IsPairwiseUnionClosed A ↔ PaperLib.Finset.IsUnionClosed (Finset.univ.image A) := by
  rw [PaperLib.Finset.isUnionClosed_iff, isPairwiseUnionClosed_iff]
  constructor
  · intro h X hX Y hY
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hY
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · obtain ⟨i, hi⟩ := h i₁ i₂ hlt
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    · rw [Finset.union_self]
      exact Finset.mem_image_of_mem A (Finset.mem_univ i₁)
    · obtain ⟨i, hi⟩ := h i₂ i₁ hgt
      rw [Finset.union_comm] at hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  · intro h i₁ i₂ _
    have hmem := h (A i₁) (Finset.mem_image_of_mem A (Finset.mem_univ i₁))
      (A i₂) (Finset.mem_image_of_mem A (Finset.mem_univ i₂))
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi⟩

/-- Pairwise intersection-closure for `i₁ < i₂` is equivalent to `InfClosed` on the image
family `Finset.univ.image A`. -/
theorem isPairwiseIntersectionClosed_iff_infClosed (A : Fin m → Finset (Fin n)) :
    IsPairwiseIntersectionClosed A ↔
      InfClosed ((Finset.univ.image A : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  rw [isPairwiseIntersectionClosed_iff]
  constructor
  · intro h X hX Y hY
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hX hY ⊢
    obtain ⟨i₁, rfl⟩ := hX
    obtain ⟨i₂, rfl⟩ := hY
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · obtain ⟨i, hi⟩ := h i₁ i₂ hlt
      exact ⟨i, hi⟩
    · exact ⟨i₁, by simp⟩
    · obtain ⟨i, hi⟩ := h i₂ i₁ hgt
      exact ⟨i, by simpa [Finset.inter_comm] using hi⟩
  · intro h i₁ i₂ _
    have hmem := h (Finset.mem_image_of_mem A (Finset.mem_univ i₁))
      (Finset.mem_image_of_mem A (Finset.mem_univ i₂))
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    exact hmem

/-- Elementwise complementation sends pairwise union-closed families to pairwise
intersection-closed families. -/
theorem isPairwiseIntersectionClosed_compl_iff (A : Fin m → Finset (Fin n)) :
    IsPairwiseIntersectionClosed (fun i ↦ (A i)ᶜ) ↔ IsPairwiseUnionClosed A := by
  simp only [isPairwiseIntersectionClosed_iff, isPairwiseUnionClosed_iff]
  refine forall_congr' fun i₁ ↦ forall_congr' fun i₂ ↦ imp_congr_right fun _ ↦
    exists_congr fun i ↦ ?_
  rw [← Finset.compl_union]
  exact compl_injective.eq_iff

/-- Elementwise complementation sends pairwise intersection-closed families to pairwise
union-closed families. -/
theorem isPairwiseUnionClosed_compl_iff (A : Fin m → Finset (Fin n)) :
    IsPairwiseUnionClosed (fun i ↦ (A i)ᶜ) ↔ IsPairwiseIntersectionClosed A := by
  have h := (isPairwiseIntersectionClosed_compl_iff (fun i ↦ (A i)ᶜ)).symm
  simpa only [compl_compl] using h

end FamilyClosure

section ConjectureStatements

/-- The **Union-Closed Conjecture** `UCC(m, n)` for `m` distinct subsets of `Fin n`: every
pairwise union-closed family of `m` distinct subsets of `Fin n` has some coordinate `j : Fin n`
appearing in at least `⌈m / 2⌉` sets. -/
def UCC (m n : ℕ) : Prop :=
  ∀ (A : Fin m → Finset (Fin n)),
    Function.Injective A → IsPairwiseUnionClosed A →
      ∃ j : Fin n, Nat.ceil ((m : ℚ) / 2) ≤ (Finset.univ.filter (fun i ↦ j ∈ A i)).card

lemma ucc_def (m n : ℕ) :
    UCC m n =
      (∀ (A : Fin m → Finset (Fin n)),
        Function.Injective A → IsPairwiseUnionClosed A →
          ∃ j : Fin n, Nat.ceil ((m : ℚ) / 2) ≤ (Finset.univ.filter (fun i ↦ j ∈ A i)).card) :=
  rfl

/-- The **Intersection-Closed Conjecture** `ICC(m, n)` for `m` distinct subsets of `Fin n`: every
pairwise intersection-closed family of `m` distinct subsets of `Fin n` has some coordinate
`j : Fin n` appearing in at most `⌊m / 2⌋` sets. -/
def ICC (m n : ℕ) : Prop :=
  ∀ (A : Fin m → Finset (Fin n)),
    Function.Injective A → IsPairwiseIntersectionClosed A →
      ∃ j : Fin n, (Finset.univ.filter (fun i ↦ j ∈ A i)).card ≤ Nat.floor ((m : ℚ) / 2)

lemma icc_def (m n : ℕ) :
    ICC m n =
      (∀ (A : Fin m → Finset (Fin n)),
        Function.Injective A → IsPairwiseIntersectionClosed A →
          ∃ j : Fin n, (Finset.univ.filter (fun i ↦ j ∈ A i)).card ≤ Nat.floor ((m : ℚ) / 2)) :=
  rfl

private lemma nat_floor_rat_div_two (m : ℕ) : Nat.floor ((m : ℚ) / 2) = m / 2 := by
  have h2 : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
  rw [h2]
  exact_mod_cast (Rat.floor_natCast_div_natCast m 2)

private lemma nat_ceil_rat_div_two (m : ℕ) : Nat.ceil ((m : ℚ) / 2) = (m + 1) / 2 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hmod : (m : ℚ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℚ) := by
      have hm : m ≤ 2 * ((m + 1) / 2) := by omega
      exact_mod_cast hm
    linarith
  · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hceil : (m : ℚ) / 2 ≤ (Nat.ceil ((m : ℚ) / 2) : ℚ) := Nat.le_ceil _
    have hm : m ≤ 2 * Nat.ceil ((m : ℚ) / 2) := by
      have hq : (m : ℚ) ≤ ((2 * Nat.ceil ((m : ℚ) / 2) : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    omega

/-- Simplified `ℕ`-arithmetic characterization of `UCC m n`. -/
theorem ucc_iff (m n : ℕ) :
    UCC m n ↔
      ∀ (A : Fin m → Finset (Fin n)),
        Function.Injective A → IsPairwiseUnionClosed A →
          ∃ j : Fin n, m ≤ 2 * (Finset.univ.filter (fun i ↦ j ∈ A i)).card := by
  simp only [ucc_def, nat_ceil_rat_div_two]
  refine forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun _ ↦ ?_
  omega

/-- Simplified `ℕ`-arithmetic characterization of `ICC m n`. -/
theorem icc_iff (m n : ℕ) :
    ICC m n ↔
      ∀ (A : Fin m → Finset (Fin n)),
        Function.Injective A → IsPairwiseIntersectionClosed A →
          ∃ j : Fin n, (Finset.univ.filter (fun i ↦ j ∈ A i)).card ≤ m / 2 := by
  simp only [icc_def, nat_floor_rat_div_two]

private lemma card_filter_mem_compl {m n : ℕ} (A : Fin m → Finset (Fin n)) (j : Fin n) :
    (Finset.univ.filter (fun i ↦ j ∈ (A i)ᶜ)).card +
      (Finset.univ.filter (fun i ↦ j ∈ A i)).card = m := by
  have hnot : Finset.univ.filter (fun i ↦ j ∈ (A i)ᶜ) =
      Finset.univ.filter (fun i ↦ ¬ j ∈ A i) := by
    ext i
    simp [Finset.mem_compl]
  rw [hnot, add_comm]
  simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i ↦ j ∈ A i)

/-- **Complementation equivalence (`UCC(m, n) ↔ ICC(m, n)`)**: taking complements in `Fin n`
equates the Union-Closed Conjecture and Intersection-Closed Conjecture at every `(m, n)`. -/
theorem ucc_iff_icc (m n : ℕ) : UCC m n ↔ ICC m n := by
  rw [ucc_iff, icc_iff]
  constructor
  · intro hucc A hAinj hAic
    let B : Fin m → Finset (Fin n) := fun i ↦ (A i)ᶜ
    have hBinj : Function.Injective B := fun i₁ i₂ h ↦ hAinj (compl_injective h)
    have hBuc : IsPairwiseUnionClosed B := (isPairwiseUnionClosed_compl_iff A).mpr hAic
    obtain ⟨j, hj⟩ := hucc B hBinj hBuc
    refine ⟨j, ?_⟩
    have hsum := card_filter_mem_compl A j
    change (Finset.univ.filter (fun i ↦ j ∈ B i)).card +
      (Finset.univ.filter (fun i ↦ j ∈ A i)).card = m at hsum
    omega
  · intro hicc A hAinj hAuc
    let B : Fin m → Finset (Fin n) := fun i ↦ (A i)ᶜ
    have hBinj : Function.Injective B := fun i₁ i₂ h ↦ hAinj (compl_injective h)
    have hBic : IsPairwiseIntersectionClosed B :=
      (isPairwiseIntersectionClosed_compl_iff A).mpr hAuc
    obtain ⟨j, hj⟩ := hicc B hBinj hBic
    refine ⟨j, ?_⟩
    have hsum := card_filter_mem_compl A j
    change (Finset.univ.filter (fun i ↦ j ∈ B i)).card +
      (Finset.univ.filter (fun i ↦ j ∈ A i)).card = m at hsum
    omega

/-- Conditional elimination from `Finset.FranklUnionClosedConjecture` to `ICC m n` for `2 ≤ m`. -/
theorem icc_of_franklUnionClosedConjecture {m n : ℕ} (hm : 2 ≤ m)
    (hconj : PaperLib.Finset.FranklUnionClosedConjecture) : ICC m n := by
  rw [icc_iff]
  intro A hAinj hAic
  let 𝒢 : Finset (Finset (Fin n)) := Finset.univ.image A
  have h𝒢inf : InfClosed (𝒢 : Set (Finset (Fin n))) :=
    (isPairwiseIntersectionClosed_iff_infClosed A).mp hAic
  have hcard : 𝒢.card = m := by
    rw [Finset.card_image_of_injective _ hAinj, Finset.card_univ, Fintype.card_fin]
  have hne_univ : ∃ B ∈ 𝒢, B ≠ Finset.univ := by
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hne : A i0 ≠ A i1 := hAinj.ne (by simp [i0, i1])
    by_cases h0 : A i0 = Finset.univ
    · exact ⟨A i1, Finset.mem_image_of_mem A (Finset.mem_univ i1), fun h1 ↦ hne (h0.trans h1.symm)⟩
    · exact ⟨A i0, Finset.mem_image_of_mem A (Finset.mem_univ i0), h0⟩
  obtain ⟨j, hj⟩ := (PaperLib.Finset.franklUnionClosedConjecture_iff_infClosed.mp hconj) n 𝒢
    h𝒢inf hne_univ
  refine ⟨j, ?_⟩
  have hfreq : PaperLib.Finset.memberFreq 𝒢 j = (Finset.univ.filter (fun i ↦ j ∈ A i)).card := by
    rw [PaperLib.Finset.memberFreq_def]
    symm
    refine Finset.card_bij (fun i _ ↦ A i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ i), hi⟩
    · intro i₁ _ i₂ _ h
      exact hAinj h
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_image] at hS
      obtain ⟨⟨i, _, rfl⟩, hjS⟩ := hS
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjS⟩, rfl⟩
  rw [hcard, hfreq] at hj
  omega

/-- **Global equivalence with Frankl's Union-Closed Sets Conjecture**: `ICC m n` holds for all
`2 ≤ m` and `2 ≤ n` if and only if `Finset.FranklUnionClosedConjecture` holds. -/
theorem forall_icc_iff_franklUnionClosedConjecture :
    (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ICC m n) ↔ PaperLib.Finset.FranklUnionClosedConjecture := by
  constructor
  · intro hicc
    rw [PaperLib.Finset.franklUnionClosedConjecture_iff_infClosed]
    intro n 𝒢 h𝒢inf ⟨B₀, hB₀, hB₀ne⟩
    by_cases hn2 : 2 ≤ n
    · by_cases hm2 : 2 ≤ 𝒢.card
      · let e : Fin 𝒢.card ≃ 𝒢 :=
          (Fin.castOrderIso (Fintype.card_coe 𝒢).symm).toEquiv.trans (Fintype.equivFin 𝒢).symm
        let A : Fin 𝒢.card → Finset (Fin n) := fun i ↦ (e i).1
        have hAinj : Function.Injective A := fun i₁ i₂ h ↦ e.injective (Subtype.ext h)
        have hAic : IsPairwiseIntersectionClosed A := by
          rw [isPairwiseIntersectionClosed_iff]
          intro i₁ i₂ _
          have hmem : A i₁ ∩ A i₂ ∈ 𝒢 := h𝒢inf (e i₁).2 (e i₂).2
          exact ⟨e.symm ⟨A i₁ ∩ A i₂, hmem⟩, by simp [A]⟩
        obtain ⟨j, hj⟩ := (icc_iff 𝒢.card n).mp (hicc 𝒢.card n hm2 hn2) A hAinj hAic
        have hfreq :
            PaperLib.Finset.memberFreq 𝒢 j = (Finset.univ.filter (fun i ↦ j ∈ A i)).card := by
          rw [PaperLib.Finset.memberFreq_def]
          symm
          refine Finset.card_bij (fun i _ ↦ A i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_filter.mpr ⟨(e i).2, hi⟩
          · intro i₁ _ i₂ _ h
            exact hAinj h
          · intro S hS
            rw [Finset.mem_filter] at hS
            refine ⟨e.symm ⟨S, hS.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
              simp [A, hS.2]
        refine ⟨j, ?_⟩
        rw [hfreq]
        omega
      · have hcard_pos : 0 < 𝒢.card := Finset.card_pos.mpr ⟨B₀, hB₀⟩
        have hcard1 : 𝒢.card = 1 := by omega
        obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard1
        have hBeq : B = B₀ := by
          have : B₀ ∈ ({B} : Finset (Finset (Fin n))) := hB ▸ hB₀
          exact (Finset.mem_singleton.mp this).symm
        subst hBeq
        have hex : ∃ j : Fin n, j ∉ B := by
          by_contra h
          push Not at h
          apply hB₀ne
          ext x
          exact ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ h x⟩
        obtain ⟨j, hj⟩ := hex
        refine ⟨j, ?_⟩
        have hfreq0 : PaperLib.Finset.memberFreq 𝒢 j = 0 := by
          rw [PaperLib.Finset.memberFreq_eq_zero_iff, hB]
          simp [hj]
        omega
    · have hn_le : n ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn_le with rfl | rfl
      · exfalso
        apply hB₀ne
        ext x
        exact Fin.elim0 x
      · have hmem0 : (∅ : Finset (Fin 1)) ∈ 𝒢 := by
          have hsub : B₀ = ∅ := by
            ext x
            constructor
            · intro hx
              exfalso
              apply hB₀ne
              ext y
              simp only [Finset.mem_univ, iff_true]
              rwa [Subsingleton.elim y x]
            · intro hx
              exact (Finset.notMem_empty x hx).elim
          rwa [← hsub]
        refine ⟨0, ?_⟩
        rw [PaperLib.Finset.memberFreq_def]
        have hfilt : 𝒢.filter (fun A ↦ (0 : Fin 1) ∈ A) ⊆ {Finset.univ} := by
          intro A hA
          rw [Finset.mem_singleton]
          rw [Finset.mem_filter] at hA
          ext y
          simp only [Finset.mem_univ, iff_true]
          rw [Subsingleton.elim y 0]
          exact hA.2
        have hle1 : (𝒢.filter (fun A ↦ (0 : Fin 1) ∈ A)).card ≤ 1 :=
          (Finset.card_le_card hfilt).trans (by simp)
        have h0not : (∅ : Finset (Fin 1)) ∉ 𝒢.filter (fun A ↦ (0 : Fin 1) ∈ A) := by
          simp [Finset.mem_filter]
        have hss : 𝒢.filter (fun A ↦ (0 : Fin 1) ∈ A) ⊂ 𝒢 :=
          ⟨Finset.filter_subset _ _, Finset.not_subset.mpr ⟨∅, hmem0, h0not⟩⟩
        have hlt : (𝒢.filter (fun A ↦ (0 : Fin 1) ∈ A)).card < 𝒢.card :=
          Finset.card_lt_card hss
        omega
  · intro hconj m n hm _
    exact icc_of_franklUnionClosedConjecture hm hconj

end ConjectureStatements

section BaseCasesAndWitnesses

/-- Unconditional base case: `ICC 2 n` holds for every `n : ℕ` (indeed, two distinct subsets of
`Fin n` cannot both equal `Finset.univ`, so some element misses at least one of them). -/
theorem icc_two (n : ℕ) : ICC 2 n := by
  rw [icc_iff]
  intro A hAinj _
  have hne : A 0 ≠ A 1 := hAinj.ne (by decide)
  have hex : ∃ i : Fin 2, A i ≠ Finset.univ := by
    by_cases h0 : A 0 = Finset.univ
    · exact ⟨1, fun h1 ↦ hne (h0.trans h1.symm)⟩
    · exact ⟨0, h0⟩
  obtain ⟨i, hi⟩ := hex
  have hexj : ∃ j : Fin n, j ∉ A i := by
    by_contra h
    push Not at h
    apply hi
    ext x
    exact ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ h x⟩
  obtain ⟨j, hj⟩ := hexj
  refine ⟨j, ?_⟩
  have hfilt_ne : Finset.univ.filter (fun k : Fin 2 ↦ j ∈ A k) ≠ Finset.univ := by
    intro heq
    have hi_mem : i ∈ Finset.univ.filter (fun k : Fin 2 ↦ j ∈ A k) := heq.symm ▸ Finset.mem_univ i
    exact hj (Finset.mem_filter.mp hi_mem).2
  have hlt : (Finset.univ.filter (fun k : Fin 2 ↦ j ∈ A k)).card < 2 := by
    have hss : Finset.univ.filter (fun k : Fin 2 ↦ j ∈ A k) ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun h ↦ hfilt_ne (Finset.Subset.antisymm (Finset.subset_univ _) h)⟩
    simpa using Finset.card_lt_card hss
  omega

/-- Unconditional base case: `ICC m 2` holds for every `m ≥ 2`. -/
theorem icc_of_fin_two {m : ℕ} (hm : 2 ≤ m) : ICC m 2 := by
  rw [icc_iff]
  intro A hAinj hAic
  have hm4 : m ≤ 4 := by
    have hle := Fintype.card_le_of_injective A hAinj
    rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin] at hle
    exact hle
  let f0 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ (0 : Fin 2) ∈ A i)
  let f1 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ (1 : Fin 2) ∈ A i)
  by_cases h0 : f0.card ≤ m / 2
  · exact ⟨0, h0⟩
  · by_cases h1 : f1.card ≤ m / 2
    · exact ⟨1, h1⟩
    · exfalso
      have hcard_un : (f0 ∪ f1).card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (f0 ∪ f1)
      have hinter : (f0 ∩ f1).card ≤ 1 := by
        have hsub : (f0 ∩ f1).card ≤
            (Finset.univ.filter (fun i : Fin m ↦ A i = Finset.univ)).card := by
          refine Finset.card_le_card fun i hi ↦ ?_
          rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          ext x
          fin_cases x
          · simpa [f0] using hi.1.2
          · simpa [f1] using hi.2.2
        have huniv : (Finset.univ.filter (fun i : Fin m ↦ A i = Finset.univ)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro i₁ hi₁ i₂ hi₂
          rw [Finset.mem_filter] at hi₁ hi₂
          exact hAinj (hi₁.2.trans hi₂.2.symm)
        exact hsub.trans huniv
      have hinc := Finset.card_union_add_card_inter f0 f1
      have hm3 : m = 3 := by omega
      subst hm3
      have hun_eq : (f0 ∪ f1).card = 3 := by omega
      have h_nonempty_diff0 : (f0 \ f1).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter f0 f1
        omega
      have h_nonempty_diff1 : (f1 \ f0).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter f1 f0
        rw [Finset.inter_comm] at this
        omega
      obtain ⟨i₀, hi₀⟩ := h_nonempty_diff0
      obtain ⟨i₁, hi₁⟩ := h_nonempty_diff1
      rw [Finset.mem_sdiff] at hi₀ hi₁
      have hi₀₁ : i₀ ≠ i₁ := fun h ↦ hi₀.2 (h ▸ hi₁.1)
      have hinter_empty : A i₀ ∩ A i₁ = ∅ := by
        ext x
        fin_cases x
        · simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro _ hx
          exact hi₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        · simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hx _
          exact hi₀.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      have hex_empty : ∃ k : Fin 3, A k = ∅ := by
        rcases lt_or_gt_of_ne hi₀₁ with hlt | hgt
        · obtain ⟨k, hk⟩ := hAic hlt
          exact ⟨k, hk.trans hinter_empty⟩
        · obtain ⟨k, hk⟩ := hAic hgt
          rw [Finset.inter_comm, hinter_empty] at hk
          exact ⟨k, hk⟩
      obtain ⟨k, hk⟩ := hex_empty
      have hun_univ : f0 ∪ f1 = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hun_eq)
      have hk_mem : k ∈ f0 ∪ f1 := hun_univ ▸ Finset.mem_univ k
      rcases Finset.mem_union.mp hk_mem with hkf0 | hkf1
      · have h0k : (0 : Fin 2) ∈ A k := (Finset.mem_filter.mp hkf0).2
        rw [hk] at h0k
        exact Finset.notMem_empty _ h0k
      · have h1k : (1 : Fin 2) ∈ A k := (Finset.mem_filter.mp hkf1).2
        rw [hk] at h1k
        exact Finset.notMem_empty _ h1k

/-- Intended-domain witness: for `(m, n) = (2, 2)`, there exists a pairwise intersection-closed
family of `2` distinct subsets of `Fin 2`. -/
theorem exists_intersectionClosed_fin_two_two :
    ∃ A : Fin 2 → Finset (Fin 2), Function.Injective A ∧ IsPairwiseIntersectionClosed A := by
  let A : Fin 2 → Finset (Fin 2) := fun i ↦ if i = 0 then ∅ else {0}
  refine ⟨A, ?_, ?_⟩
  · intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · simp [A] at h
    · simp [A] at h
    · rfl
  · intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd h (lt_irrefl _)
    · exact ⟨0, by simp [A]⟩
    · exact absurd h (by decide)
    · exact absurd h (lt_irrefl _)

/-- Intended-domain witness: for `(m, n) = (3, 2)`, there exists a pairwise intersection-closed
family of `3` distinct subsets of `Fin 2`. -/
theorem exists_intersectionClosed_fin_three_two :
    ∃ A : Fin 3 → Finset (Fin 2), Function.Injective A ∧ IsPairwiseIntersectionClosed A := by
  let A : Fin 3 → Finset (Fin 2) := fun i ↦ if i = 0 then ∅ else if i = 1 then {0} else {1}
  refine ⟨A, ?_, ?_⟩
  · intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · simp [A] at h
    · simp [A] at h
    · simp [A] at h
    · rfl
    · simp [A] at h
    · simp [A] at h
    · simp [A] at h
    · rfl
  · intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd h (lt_irrefl _)
    · exact ⟨0, by simp [A]⟩
    · exact ⟨0, by simp [A]⟩
    · exact absurd h (by decide)
    · exact absurd h (lt_irrefl _)
    · exact ⟨0, by simp [A]⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (lt_irrefl _)

end BaseCasesAndWitnesses

end Papers.arxiv_2606_26191


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marques, Melvyn B. Nathanson,
   "Arithmetical structure of sumset intersections", arXiv:2603.14510,
   https://arxiv.org/abs/2603.14510. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14510.FiniteReps

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetical Structure of Sumset Intersections

Section 2 main theorems and corollaries of Diego Marques and Melvyn B. Nathanson,
*Arithmetical structure of sumset intersections* (`arXiv:2603.14510`):

1. **Theorem 4 (`theorem_1`)**: for every `h₀ ≥ 3`, there exists a strictly decreasing sequence
   `(A_q)` of sets of integers such that `sumsetInterSet A_q = {1} ∪ Set.Ici h₀`.
2. **Theorem 5 (`theorem_2`, `theorem_2_dichotomy`)**: for every integer `d ≥ 2`, there exists a
   strictly decreasing sequence `(A_q)` of sets of integers with `⋂ q, A_q q = ∅` such that
   `⋂ q, Set.iterAdd h (A_q q)` equals `{0}` if `d ∣ (h : ℕ)` and `∅` otherwise (in particular,
   `⋂ q, Set.iterAdd h (A_q q) = ∅ ↔ ¬ d ∣ (h : ℕ)`) for all `h : ℕ+`.
3. **Corollary 1 (`corollary_1`)**: for every integer `d ≥ 2`, there exists a strictly decreasing
   sequence `(A_q)` of sets of integers such that
   `sumsetInterSet A_q = {h : ℕ+ | ¬ d ∣ (h : ℕ)}`.
4. **Corollary 2 (`corollary_2`)**: for every `h₀ ≥ 2`, there exist strictly decreasing sequences
   `(A_q)` with `Set.Ico 1 h₀ ⊆ sumsetInterSet A_q` and `h₀ ∉ sumsetInterSet A_q`, and also
   strictly decreasing sequences `(A_q)` with `{1, h₀} ⊆ sumsetInterSet A_q` and
   `Disjoint (Set.Ico 2 h₀) (sumsetInterSet A_q)`.

## Main declarations

* `Papers.arxiv_2603_14510.theorem_1`
* `Papers.arxiv_2603_14510.theorem_2_dichotomy`
* `Papers.arxiv_2603_14510.theorem_2`
* `Papers.arxiv_2603_14510.corollary_1`
* `Papers.arxiv_2603_14510.corollary_2`

## Source correspondence

* Theorem 4: `theorem_1`
* Theorem 5: `theorem_2_dichotomy`, `theorem_2`
* Corollary 1 (Section 2, lines 505–511): `corollary_1`
* Corollary 2 (Section 2, lines 601–607): `corollary_2`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14510

section Theorem1

private def seqOneLimit (h₀ : ℕ+) : Set ℤ :=
  congInterval 0 1 ((h₀ : ℤ) + 1)

private def seqOneTail (h₀ q : ℕ+) : Set ℤ :=
  {x : ℤ | ∃ r : ℤ, (q : ℤ) ≤ r ∧ x = (h₀ : ℤ) + ((h₀ : ℤ) + 1) * r}

private def seqOne (h₀ q : ℕ+) : Set ℤ :=
  seqOneLimit h₀ ∪ seqOneTail h₀ q

private lemma mem_seqOneLimit_iff {h₀ : ℕ+} (hh₀ : 3 ≤ h₀) {x : ℤ} :
    x ∈ seqOneLimit h₀ ↔ x % ((h₀ : ℤ) + 1) = 0 ∨ x % ((h₀ : ℤ) + 1) = 1 := by
  have hm : (4 : ℤ) ≤ (h₀ : ℤ) + 1 := by
    have h3 : 3 ≤ (h₀ : ℕ) := hh₀
    omega
  rw [seqOneLimit, mem_congInterval_iff]
  constructor
  · rintro ⟨a, ha, hmem⟩
    rw [mem_congClass_iff_emod] at hmem
    have h01 : a = 0 ∨ a = 1 := by
      rcases ha with ⟨ha0, ha1⟩
      omega
    rcases h01 with rfl | rfl
    · left; simpa using hmem
    · right; rw [hmem]; exact Int.emod_eq_of_lt (by omega) (by omega)
  · rintro (h0 | h1)
    · refine ⟨0, ⟨le_rfl, by omega⟩, ?_⟩
      rw [mem_congClass_iff_emod]
      simpa using h0
    · refine ⟨1, ⟨by omega, le_rfl⟩, ?_⟩
      rw [mem_congClass_iff_emod]
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]

private lemma seqOne_strictAnti {h₀ : ℕ+} (hh₀ : 3 ≤ h₀) : StrictAnti (seqOne h₀) := by
  rw [strictAnti_iff_antitone_ne_succ]
  have h3 : 3 ≤ (h₀ : ℕ) := hh₀
  have hm : (0 : ℤ) < (h₀ : ℤ) + 1 := by omega
  refine ⟨fun p q hpq x hx ↦ ?_, fun q hne ↦ ?_⟩
  · rcases hx with hxA | ⟨r, hr, rfl⟩
    · exact Or.inl hxA
    · exact Or.inr ⟨r, le_trans (Int.ofNat_le.mpr hpq) hr, rfl⟩
  · have hmem : (h₀ : ℤ) + ((h₀ : ℤ) + 1) * (q : ℤ) ∈ seqOne h₀ q :=
      Or.inr ⟨q, le_rfl, rfl⟩
    have hmem' : (h₀ : ℤ) + ((h₀ : ℤ) + 1) * (q : ℤ) ∈ seqOne h₀ (q + 1) := hne ▸ hmem
    rcases hmem' with hA | ⟨r, hr, heq⟩
    · rw [mem_seqOneLimit_iff hh₀] at hA
      have hmod : ((h₀ : ℤ) + ((h₀ : ℤ) + 1) * (q : ℤ)) % ((h₀ : ℤ) + 1) = (h₀ : ℤ) := by
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod] at hA
      omega
    · have hr_eq : (q : ℤ) = r := by
        have hmul : ((h₀ : ℤ) + 1) * (q : ℤ) = ((h₀ : ℤ) + 1) * r := by linarith
        exact mul_left_cancel₀ hm.ne' hmul
      have hq1 : ((q + 1 : ℕ+) : ℤ) ≤ (q : ℤ) := hr_eq ▸ hr
      have hqlt : (q : ℕ) + 1 ≤ (q : ℕ) := by
        simpa [PNat.add_coe] using Int.ofNat_le.mp hq1
      omega

private lemma iInter_seqOne {h₀ : ℕ+} (hh₀ : 3 ≤ h₀) :
    (⋂ q : ℕ+, seqOne h₀ q) = seqOneLimit h₀ := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter fun q ↦ Set.subset_union_left)
  by_contra hxA
  have hx1 := Set.mem_iInter.mp hx 1
  rcases hx1 with hlim | ⟨r, _, rfl⟩
  · exact hxA hlim
  · let q : ℕ+ := ⟨r.natAbs + 1, Nat.succ_pos _⟩
    have hxq := Set.mem_iInter.mp hx q
    rcases hxq with hlim | ⟨r', hr', heq⟩
    · exact hxA hlim
    · have hm : (0 : ℤ) < (h₀ : ℤ) + 1 := by
        have h3 : 3 ≤ (h₀ : ℕ) := hh₀
        omega
      have hr_eq : r = r' := by
        have hmul : ((h₀ : ℤ) + 1) * r = ((h₀ : ℤ) + 1) * r' := by linarith
        exact mul_left_cancel₀ hm.ne' hmul
      have hle : (q : ℤ) ≤ r := hr_eq ▸ hr'
      have hqval : (q : ℤ) = (r.natAbs : ℤ) + 1 := by norm_cast
      have hlt : r ≤ (r.natAbs : ℤ) := Int.le_natAbs
      linarith

private lemma mem_seqOneLimit_zero {h₀ : ℕ+} (hh₀ : 3 ≤ h₀) : (0 : ℤ) ∈ seqOneLimit h₀ := by
  rw [mem_seqOneLimit_iff hh₀]
  left
  simp

private lemma mem_seqOneLimit_one {h₀ : ℕ+} (hh₀ : 3 ≤ h₀) : (1 : ℤ) ∈ seqOneLimit h₀ := by
  have h3 : 3 ≤ (h₀ : ℕ) := hh₀
  rw [mem_seqOneLimit_iff hh₀]
  right
  exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma h0_notMem_iterAdd_seqOneLimit {h₀ h : ℕ+} (hh₀ : 3 ≤ h₀) (hh : h < h₀) :
    (h₀ : ℤ) ∉ Set.iterAdd h (seqOneLimit h₀) := by
  rw [Set.mem_iterAdd_iff_exists_fin_sum]
  rintro ⟨f, hfA, hsum⟩
  let m : ℤ := (h₀ : ℤ) + 1
  have hm : 0 < m := by
    have h3 : 3 ≤ (h₀ : ℕ) := hh₀
    omega
  have hdecomp : ∀ i : Fin h, f i = m * (f i / m) + f i % m := fun i ↦
    (Int.mul_ediv_add_emod (f i) m).symm
  have hmod_le : ∀ i : Fin h, 0 ≤ f i % m ∧ f i % m ≤ 1 := by
    intro i
    have hfi := (mem_seqOneLimit_iff hh₀).mp (hfA i)
    rcases hfi with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  let S : ℤ := ∑ i : Fin h, f i % m
  let K : ℤ := ∑ i : Fin h, f i / m
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (hmod_le i).1
  have hS_le : S ≤ (h : ℤ) := by
    calc S ≤ ∑ _i : Fin h, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ (hmod_le i).2
      _ = (h : ℤ) := by simp
  have hhh₀ : (h : ℤ) < (h₀ : ℤ) := Int.ofNat_lt.mpr hh
  have hS_lt : S < m := by omega
  have hsum_eq : (h₀ : ℤ) = m * K + S := by
    rw [← hsum]
    calc ∑ i : Fin h, f i = ∑ i : Fin h, (m * (f i / m) + f i % m) :=
          Finset.sum_congr rfl fun i _ ↦ hdecomp i
      _ = (∑ i : Fin h, m * (f i / m)) + S := Finset.sum_add_distrib
      _ = m * K + S := by rw [← Finset.mul_sum]
  have hmod_eq : (h₀ : ℤ) % m = S % m := by
    rw [hsum_eq, mul_comm m K, Int.mul_add_emod_self_right]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt hS_nonneg hS_lt] at hmod_eq
  omega

private lemma h0_mem_iterAdd_seqOne {h₀ h q : ℕ+} (hh₀ : 3 ≤ h₀) (hh : 2 ≤ h) :
    (h₀ : ℤ) ∈ Set.iterAdd h (seqOne h₀ q) := by
  rw [Set.mem_iterAdd_iff_exists_fin_sum]
  have h2 : 2 ≤ (h : ℕ) := hh
  let m : ℤ := (h₀ : ℤ) + 1
  let f : Fin h → ℤ := fun i ↦
    if i.val = 0 then (h₀ : ℤ) + m * (q : ℤ)
    else if i.val = 1 then -(m * (q : ℤ))
    else 0
  refine ⟨f, fun i ↦ ?_, ?_⟩
  · by_cases hi0 : i.val = 0
    · simp only [f, hi0, ↓reduceIte]
      exact Or.inr ⟨q, le_rfl, rfl⟩
    · by_cases hi1 : i.val = 1
      · simp only [f, hi1, ↓reduceIte]
        apply Or.inl
        rw [mem_seqOneLimit_iff hh₀]
        left
        simp [m]
      · simp only [f, hi0, hi1, ↓reduceIte]
        exact Or.inl (mem_seqOneLimit_zero hh₀)
  · let i0 : Fin h := ⟨0, by omega⟩
    let i1 : Fin h := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsplit : (∑ i : Fin h, f i) =
        f i0 + (f i1 + ∑ i ∈ (Finset.univ.erase i0).erase i1, f i) := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)]
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) f
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, f i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hne0 : i.val ≠ 0 := fun hval ↦ hi0 (Fin.ext hval)
      have hne1 : i.val ≠ 1 := fun hval ↦ hi1 (Fin.ext hval)
      simp only [f, hne0, hne1, ↓reduceIte]
    have hf0 : f i0 = (h₀ : ℤ) + m * (q : ℤ) := by simp [f, i0]
    have hf1 : f i1 = -(m * (q : ℤ)) := by simp [f, i1]
    rw [hsplit, hf0, hf1, hrest]
    ring

private lemma iterAdd_seqOneLimit_eq_univ {h₀ h : ℕ+} (hh₀ : 3 ≤ h₀) (hh : h₀ ≤ h) :
    Set.iterAdd h (seqOneLimit h₀) = Set.univ := by
  ext x
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  rw [Set.mem_iterAdd_iff_exists_fin_sum]
  let m : ℤ := (h₀ : ℤ) + 1
  have h3 : 3 ≤ (h₀ : ℕ) := hh₀
  have hm : 0 < m := by omega
  let r : ℤ := x % m
  have hr0 : 0 ≤ r := Int.emod_nonneg x hm.ne'
  have hrm : r < m := Int.emod_lt_of_pos x hm
  have hr_le_h : r ≤ (h : ℤ) := by
    have hh' : (h₀ : ℤ) ≤ (h : ℤ) := Int.ofNat_le.mpr hh
    omega
  by_cases hr_zero : r = 0
  · let i0 : Fin h := ⟨0, h.pos⟩
    let f : Fin h → ℤ := fun i ↦ if i.val = 0 then x else 0
    refine ⟨f, fun i ↦ ?_, ?_⟩
    · by_cases hi0 : i.val = 0
      · simp only [f, hi0, ↓reduceIte]
        rw [mem_seqOneLimit_iff hh₀]
        exact Or.inl hr_zero
      · simp only [f, hi0, ↓reduceIte]
        exact mem_seqOneLimit_zero hh₀
    · rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, f i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne0 : i.val ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hval)
        simp only [f, hne0, ↓reduceIte]
      have hf0 : f i0 = x := by simp [f, i0]
      rw [hf0, hrest, add_zero]
  · have hr_pos : 1 ≤ r := by omega
    have hr_nat : 1 ≤ r.toNat ∧ r.toNat ≤ (h : ℕ) := by
      have : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      omega
    let f : Fin h → ℤ := fun i ↦
      if i.val = 0 then (x - r) + 1
      else if i.val < r.toNat then 1
      else 0
    refine ⟨f, fun i ↦ ?_, ?_⟩
    · by_cases hi0 : i.val = 0
      · simp only [f, hi0, ↓reduceIte]
        rw [mem_seqOneLimit_iff hh₀]
        right
        have hxr : x - r = m * (x / m) := by
          have := Int.mul_ediv_add_emod x m
          dsimp [r]
          linarith
        rw [hxr, Int.mul_add_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      · by_cases hir : i.val < r.toNat
        · simp only [f, hi0, hir, ↓reduceIte]
          exact mem_seqOneLimit_one hh₀
        · simp only [f, hi0, hir, ↓reduceIte]
          exact mem_seqOneLimit_zero hh₀
    · let S1 : Finset (Fin h) := Finset.univ.filter (fun i : Fin h ↦ 1 ≤ i.val ∧ i.val < r.toNat)
      have hS1_card : S1.card = r.toNat - 1 := by
        have hbij : S1 = (Finset.Ico 1 r.toNat).attach.image
            (fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hr_nat.2⟩) := by
          ext i
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Fin.ext_iff]
          constructor
          · rintro ⟨hi1, hir⟩
            exact ⟨⟨i.val, Finset.mem_Ico.mpr ⟨hi1, hir⟩⟩, rfl⟩
          · rintro ⟨⟨k, hk⟩, hki⟩
            rw [← hki]
            exact Finset.mem_Ico.mp hk
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
          exact Subtype.ext (Fin.ext_iff.mp h)), Finset.card_attach, Nat.card_Ico]
      let i0 : Fin h := ⟨0, h.pos⟩
      have hsplit : (∑ i : Fin h, f i) =
          f i0 + ∑ i ∈ Finset.univ.erase i0, f i :=
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)).symm
      have hrest : ∑ i ∈ Finset.univ.erase i0, f i = ∑ _i ∈ S1, (1 : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i0)
          (fun i : Fin h ↦ 1 ≤ i.val ∧ i.val < r.toNat)]
        have hzero : ∑ i ∈ (Finset.univ.erase i0).filter
            (fun i : Fin h ↦ ¬(1 ≤ i.val ∧ i.val < r.toNat)), f i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          have hne0 : i.val ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hi.1).1 (Fin.ext hval)
          have hnot : ¬ i.val < r.toNat := fun hlt ↦ hi.2 ⟨Nat.pos_of_ne_zero hne0, hlt⟩
          simp only [f, hne0, hnot, ↓reduceIte]
        have hfilter_eq : (Finset.univ.erase i0).filter
            (fun i : Fin h ↦ 1 ≤ i.val ∧ i.val < r.toNat) = S1 := by
          ext i
          simp only [S1, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff]
          constructor
          · exact fun h ↦ h.2
          · exact fun ⟨hi1, hir⟩ ↦ ⟨⟨Nat.ne_of_gt hi1, trivial⟩, hi1, hir⟩
        rw [hzero, add_zero, hfilter_eq]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        have hne0 : i.val ≠ 0 := Nat.ne_of_gt hi.2.1
        simp only [f, hne0, hi.2.2, ↓reduceIte]
      have hf0 : f i0 = (x - r) + 1 := by simp [f, i0]
      have hS1_sum : ∑ _i ∈ S1, (1 : ℤ) = (r.toNat : ℤ) - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS1_card]
        have : 1 ≤ r.toNat := hr_nat.1
        omega
      rw [hsplit, hf0, hrest, hS1_sum]
      have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      linarith

/-- **Theorem 4**: For every integer `h₀ ≥ 3`, there exists a strictly decreasing sequence
`A_q : ℕ+ → Set ℤ` such that `sumsetInterSet A_q = {1} ∪ Set.Ici h₀`. -/
theorem theorem_1 (h₀ : ℕ+) (hh₀ : 3 ≤ h₀) :
    ∃ A_q : ℕ+ → Set ℤ, StrictAnti A_q ∧ sumsetInterSet A_q = {1} ∪ Set.Ici h₀ := by
  refine ⟨seqOne h₀, seqOne_strictAnti hh₀, ?_⟩
  ext h
  simp only [mem_sumsetInterSet_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici]
  constructor
  · intro hh
    by_contra hno
    push Not at hno
    have hh2 : 2 ≤ h := by
      change (2 : ℕ) ≤ (h : ℕ)
      have h1 : (h : ℕ) ≠ 1 := fun heq ↦ hno.1 (PNat.eq heq)
      have hpos : 1 ≤ (h : ℕ) := h.pos
      omega
    have hnot : (h₀ : ℤ) ∉ Set.iterAdd h (⋂ q, seqOne h₀ q) := by
      rw [iInter_seqOne hh₀]
      exact h0_notMem_iterAdd_seqOneLimit hh₀ hno.2
    have hmem : (h₀ : ℤ) ∈ ⋂ q, Set.iterAdd h (seqOne h₀ q) :=
      Set.mem_iInter.mpr fun q ↦ h0_mem_iterAdd_seqOne hh₀ hh2
    exact hnot (hh ▸ hmem)
  · rintro (rfl | hh_ge)
    · exact mem_sumsetInterSet_iff.mp (one_mem_sumsetInterSet (seqOne h₀))
    · have huniv : Set.iterAdd h (⋂ q, seqOne h₀ q) = Set.univ := by
        rw [iInter_seqOne hh₀]
        exact iterAdd_seqOneLimit_eq_univ hh₀ hh_ge
      refine Set.Subset.antisymm (Set.iterAdd_iInter_subset _ h) ?_
      rw [huniv]
      exact Set.subset_univ _

end Theorem1

section Theorem2

private def facSeq (q : ℕ+) : ℤ :=
  ((Nat.factorial ((q : ℕ) + 1) : ℕ) : ℤ)

private lemma facSeq_pos (q : ℕ+) : (0 : ℤ) < facSeq q :=
  Int.natCast_pos.mpr (Nat.factorial_pos ((q : ℕ) + 1))

private lemma facSeq_strictMono : StrictMono facSeq := by
  intro p q hpq
  dsimp [facSeq]
  have hp1 : 0 < (p : ℕ) + 1 := Nat.succ_pos (p : ℕ)
  have hpq' : (p : ℕ) + 1 < (q : ℕ) + 1 := Nat.succ_lt_succ hpq
  exact Int.ofNat_lt.mpr ((Nat.factorial_lt hp1).mpr hpq')

private lemma facSeq_ge_add_one (q : ℕ+) : (q : ℤ) + 1 ≤ facSeq q := by
  dsimp [facSeq]
  exact_mod_cast Nat.self_le_factorial ((q : ℕ) + 1)

private lemma facSeq_dvd_of_le {p q : ℕ+} (hpq : p ≤ q) : facSeq p ∣ facSeq q := by
  dsimp [facSeq]
  exact Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (Nat.succ_le_succ hpq))

private lemma mul_facSeq_dvd_of_lt {p q : ℕ+} (hpq : p < q) :
    ((p : ℤ) + 2) * facSeq p ∣ facSeq q := by
  have h1 : ((p : ℕ) + 2) * Nat.factorial ((p : ℕ) + 1) = Nat.factorial ((p : ℕ) + 2) :=
    (Nat.factorial_succ ((p : ℕ) + 1)).symm
  have h2 : Nat.factorial ((p : ℕ) + 2) ∣ Nat.factorial ((q : ℕ) + 1) :=
    Nat.factorial_dvd_factorial (Nat.succ_le_succ (Nat.succ_le_of_lt hpq))
  rw [← h1] at h2
  have h2z : (((((p : ℕ) + 2) * Nat.factorial ((p : ℕ) + 1) : ℕ) : ℤ) ∣
      ((Nat.factorial ((q : ℕ) + 1) : ℕ) : ℤ)) := Int.ofNat_dvd.mpr h2
  simpa [facSeq] using h2z

private def seqTwo (d : ℕ) (q : ℕ+) : Set ℤ :=
  {x : ℤ | ∃ r ≥ q, x = facSeq r ∨ x = -((d : ℤ) - 1) * facSeq r}

private lemma seqTwo_strictAnti {d : ℕ} (hd : 2 ≤ d) : StrictAnti (seqTwo d) := by
  rw [strictAnti_iff_antitone_ne_succ]
  refine ⟨fun p q hpq x ⟨r, hr, hrx⟩ ↦ ⟨r, le_trans hpq hr, hrx⟩, fun q hne ↦ ?_⟩
  have hmem : facSeq q ∈ seqTwo d q := ⟨q, le_rfl, Or.inl rfl⟩
  have hmem' : facSeq q ∈ seqTwo d (q + 1) := hne ▸ hmem
  rcases hmem' with ⟨r, hr, heq | heq⟩
  · have hlt : facSeq q < facSeq r := facSeq_strictMono (lt_of_lt_of_le (PNat.lt_add_right q 1) hr)
    omega
  · have hneg : -((d : ℤ) - 1) * facSeq r < 0 := by
      have hd1 : (0 : ℤ) < (d : ℤ) - 1 := by omega
      nlinarith [facSeq_pos r]
    linarith [facSeq_pos q]

private lemma iInter_seqTwo {d : ℕ} (hd : 2 ≤ d) : (⋂ q : ℕ+, seqTwo d q) = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hx
  let q : ℕ+ := ⟨x.natAbs + 1, Nat.succ_pos _⟩
  obtain ⟨r, hr, heq | heq⟩ := hx q
  · have hge : (q : ℤ) + 1 ≤ facSeq r := by
      calc (q : ℤ) + 1 ≤ (r : ℤ) + 1 := by exact_mod_cast Nat.succ_le_succ hr
        _ ≤ facSeq r := facSeq_ge_add_one r
    have hqval : (q : ℤ) = (x.natAbs : ℤ) + 1 := by norm_cast
    have hxle : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
    linarith
  · have hd1 : (1 : ℤ) ≤ (d : ℤ) - 1 := by omega
    have hge : (q : ℤ) + 1 ≤ facSeq r := by
      calc (q : ℤ) + 1 ≤ (r : ℤ) + 1 := by exact_mod_cast Nat.succ_le_succ hr
        _ ≤ facSeq r := facSeq_ge_add_one r
    have hmul : facSeq r ≤ ((d : ℤ) - 1) * facSeq r := by
      nlinarith [facSeq_pos r]
    have hqval : (q : ℤ) = (x.natAbs : ℤ) + 1 := by norm_cast
    have hxge : -(x.natAbs : ℤ) ≤ x := by
      have h1 : -x ≤ |x| := neg_le_abs x
      rw [Int.abs_eq_natAbs] at h1
      linarith
    linarith

private lemma zero_mem_iterAdd_seqTwo_of_dvd {d : ℕ} (hd : 2 ≤ d) {h : ℕ+}
    (hdvd : d ∣ (h : ℕ)) (q : ℕ+) : (0 : ℤ) ∈ Set.iterAdd h (seqTwo d q) := by
  obtain ⟨d', hd'⟩ := hdvd
  rw [Set.mem_iterAdd_iff_exists_fin_sum]
  let m : ℕ := d' * (d - 1)
  have hm_le : m ≤ (h : ℕ) := by
    have : d' * (d - 1) + d' = d * d' := by
      calc d' * (d - 1) + d' = d' * ((d - 1) + 1) := by ring
        _ = d' * d := by rw [Nat.sub_add_cancel (by omega)]
        _ = d * d' := mul_comm d' d
    omega
  let f : Fin h → ℤ := fun i ↦ if i.val < m then facSeq q else -((d : ℤ) - 1) * facSeq q
  refine ⟨f, fun i ↦ ?_, ?_⟩
  · by_cases hi : i.val < m
    · simp only [f, hi, ↓reduceIte]
      exact ⟨q, le_rfl, Or.inl rfl⟩
    · simp only [f, hi, ↓reduceIte]
      exact ⟨q, le_rfl, Or.inr rfl⟩
  · let S1 : Finset (Fin h) := Finset.univ.filter (fun i : Fin h ↦ i.val < m)
    let S2 : Finset (Fin h) := Finset.univ.filter (fun i : Fin h ↦ ¬ i.val < m)
    have hS1_card : S1.card = m := by
      have hbij : S1 = (Finset.range m).attach.image
          (fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) hm_le⟩) := by
        ext i
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff]
        constructor
        · intro hi
          exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
        · rintro ⟨⟨k, hk⟩, hki⟩
          rw [← hki]
          exact Finset.mem_range.mp hk
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ Subtype.ext (Fin.ext_iff.mp hab)),
        Finset.card_attach, Finset.card_range]
    have hS2_card : S2.card = d' := by
      have htot : S1.card + S2.card = (h : ℕ) := by
        dsimp [S1, S2]
        rw [Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin h)))
          (p := fun i : Fin h ↦ i.val < m), Finset.card_univ, Fintype.card_fin]
      have h_eq : m + d' = (h : ℕ) := by
        calc m + d' = d' * (d - 1) + d' := rfl
          _ = d' * ((d - 1) + 1) := by ring
          _ = d' * d := by rw [Nat.sub_add_cancel (by omega)]
          _ = (h : ℕ) := by rw [mul_comm, hd']
      omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin h ↦ i.val < m)]
    have h1 : ∑ i ∈ S1, f i = (m : ℤ) * facSeq q := by
      have hcon : ∑ i ∈ S1, f i = ∑ _i ∈ S1, facSeq q := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [f, (Finset.mem_filter.mp hi).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hS1_card]
    have h2 : ∑ i ∈ S2, f i = (d' : ℤ) * (-((d : ℤ) - 1) * facSeq q) := by
      have hcon : ∑ i ∈ S2, f i = ∑ _i ∈ S2, (-((d : ℤ) - 1) * facSeq q) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [f, (Finset.mem_filter.mp hi).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, hS2_card]
    change (∑ i ∈ S1, f i) + ∑ i ∈ S2, f i = 0
    rw [h1, h2]
    have hm_cast : (m : ℤ) = (d' : ℤ) * ((d : ℤ) - 1) := by
      dsimp [m]
      push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
      ring
    rw [hm_cast]
    ring

private lemma eq_zero_of_mem_iInter_iterAdd_seqTwo {d : ℕ} {h : ℕ+} {n : ℤ}
    (hn : n ∈ ⋂ q : ℕ+, Set.iterAdd h (seqTwo d q)) : n = 0 := by
  by_contra hne
  let q : ℕ+ := ⟨n.natAbs + 1, Nat.succ_pos _⟩
  have hnq := Set.mem_iInter.mp hn q
  rw [Set.mem_iterAdd_iff_exists_fin_sum] at hnq
  obtain ⟨f, hf, hsum⟩ := hnq
  have hdvd : ∀ i : Fin h, facSeq q ∣ f i := by
    intro i
    obtain ⟨r, hr, hrx | hrx⟩ := hf i
    · rw [hrx]; exact facSeq_dvd_of_le hr
    · rw [hrx]; exact dvd_mul_of_dvd_right (facSeq_dvd_of_le hr) _
  have hdvd_sum : facSeq q ∣ n := hsum ▸ Finset.dvd_sum fun i _ ↦ hdvd i
  have hle : facSeq q ≤ (n.natAbs : ℤ) := by
    have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
    have hdvd_nat : (facSeq q).natAbs ∣ n.natAbs := Int.natCast_dvd.mp hdvd_sum
    have hle_nat : (facSeq q).natAbs ≤ n.natAbs := Nat.le_of_dvd hpos hdvd_nat
    have hq_nonneg : 0 ≤ facSeq q := (facSeq_pos q).le
    calc facSeq q = ((facSeq q).natAbs : ℤ) := (Int.natAbs_of_nonneg hq_nonneg).symm
      _ ≤ (n.natAbs : ℤ) := Int.ofNat_le.mpr hle_nat
  have hge : (q : ℤ) + 1 ≤ facSeq q := facSeq_ge_add_one q
  have hqval : (q : ℤ) = (n.natAbs : ℤ) + 1 := by norm_cast
  linarith

private lemma facSeq_linear_zero_of_bound {S : Finset ℕ+} {q : ℕ+} {z : ℕ+ → ℤ}
    (hqS : ∀ k ∈ S, q ≤ k) (hsum_z : ∑ k ∈ S, z k * facSeq k = 0)
    (hz_bound : ∀ k ∈ S, |z k| < (q : ℤ) + 2) :
    ∀ k ∈ S, z k = 0 := by
  by_contra hne
  push Not at hne
  let B := S.filter (fun k ↦ z k ≠ 0)
  have hB_ne : B.Nonempty := by
    obtain ⟨k, hk, hzk⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hzk⟩⟩
  let k₀ := B.min' hB_ne
  have hk₀_mem : k₀ ∈ B := Finset.min'_mem B hB_ne
  have hk₀_S : k₀ ∈ S := (Finset.mem_filter.mp hk₀_mem).1
  have hzk₀_ne : z k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hzk₀_eq : z k₀ * facSeq k₀ = - ∑ k ∈ S.filter (fun k ↦ k₀ < k), z k * facSeq k := by
    have hlt_zero : ∀ k ∈ S.filter (fun k ↦ k < k₀), z k * facSeq k = 0 := fun k hk ↦ by
      have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
      have hk_lt : k < k₀ := (Finset.mem_filter.mp hk).2
      have hzk : z k = 0 := by
        by_contra hnz
        have hkB : k ∈ B := Finset.mem_filter.mpr ⟨hkS, hnz⟩
        exact absurd (Finset.min'_le B k hkB) (not_le_of_gt hk_lt)
      simp [hzk]
    have hsum_le : ∑ k ∈ S, z k * facSeq k =
        z k₀ * facSeq k₀ + ∑ k ∈ S.erase k₀, z k * facSeq k :=
      (Finset.add_sum_erase S (fun k ↦ z k * facSeq k) hk₀_S).symm
    have hpart : S.erase k₀ = S.filter (fun k ↦ k < k₀) ∪ S.filter (fun k ↦ k₀ < k) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hne', hkS⟩
        rcases lt_trichotomy k k₀ with h1 | rfl | h2
        · exact Or.inl ⟨hkS, h1⟩
        · exact absurd rfl hne'
        · exact Or.inr ⟨hkS, h2⟩
      · rintro (⟨hkS, h1⟩ | ⟨hkS, h2⟩)
        · exact ⟨ne_of_lt h1, hkS⟩
        · exact ⟨ne_of_gt h2, hkS⟩
    have hdisj : Disjoint (S.filter (fun k ↦ k < k₀)) (S.filter (fun k ↦ k₀ < k)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact absurd ((Finset.mem_filter.mp hk1).2.trans (Finset.mem_filter.mp hk2).2)
        (lt_irrefl k)
    have hsplit : ∑ k ∈ S, z k * facSeq k =
        z k₀ * facSeq k₀ + ∑ k ∈ S.filter (fun k ↦ k₀ < k), z k * facSeq k := by
      rw [hsum_le, hpart, Finset.sum_union hdisj, Finset.sum_eq_zero hlt_zero, zero_add]
    linarith [hsum_z, hsplit]
  have hdvd_rhs : ((k₀ : ℤ) + 2) * facSeq k₀ ∣ z k₀ * facSeq k₀ := by
    rw [hzk₀_eq]
    refine dvd_neg.mpr (Finset.dvd_sum fun k hk ↦ ?_)
    have hk_gt : k₀ < k := (Finset.mem_filter.mp hk).2
    exact dvd_mul_of_dvd_right (mul_facSeq_dvd_of_lt hk_gt) (z k)
  have hdvd_zk₀ : (k₀ : ℤ) + 2 ∣ z k₀ := by
    rw [mul_comm ((k₀ : ℤ) + 2) (facSeq k₀), mul_comm (z k₀) (facSeq k₀)] at hdvd_rhs
    exact (mul_dvd_mul_iff_left (facSeq_pos k₀).ne').mp hdvd_rhs
  have hle_abs : (k₀ : ℤ) + 2 ≤ |z k₀| := by
    have hk₀_pos : 0 < (k₀ : ℤ) + 2 := by positivity
    have hdvd_nat : ((k₀ : ℤ) + 2).natAbs ∣ (z k₀).natAbs := Int.natCast_dvd.mp hdvd_zk₀
    have hle_nat : ((k₀ : ℤ) + 2).natAbs ≤ (z k₀).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hzk₀_ne) hdvd_nat
    calc (k₀ : ℤ) + 2 = (((k₀ : ℤ) + 2).natAbs : ℤ) :=
          (Int.natAbs_of_nonneg hk₀_pos.le).symm
      _ ≤ ((z k₀).natAbs : ℤ) := Int.ofNat_le.mpr hle_nat
      _ = |z k₀| := (Int.abs_eq_natAbs (z k₀)).symm
  have hqi : (q : ℤ) ≤ (k₀ : ℤ) := Int.ofNat_le.mpr (hqS k₀ hk₀_S)
  have hz_b := hz_bound k₀ hk₀_S
  linarith

private lemma dvd_of_zero_mem_iInter_iterAdd_seqTwo {d : ℕ} (hd : 2 ≤ d) {h : ℕ+}
    (h0 : (0 : ℤ) ∈ ⋂ q : ℕ+, Set.iterAdd h (seqTwo d q)) : d ∣ (h : ℕ) := by
  let q : ℕ+ := ⟨(d - 1) * (h : ℕ) + 1, Nat.succ_pos _⟩
  have h0q := Set.mem_iInter.mp h0 q
  rw [Set.mem_iterAdd_iff_exists_fin_sum] at h0q
  obtain ⟨f, hf, hsum⟩ := h0q
  have hchoice : ∀ i : Fin h, ∃ r : ℕ+, q ≤ r ∧
      (f i = facSeq r ∨ f i = -((d : ℤ) - 1) * facSeq r) := fun i ↦ hf i
  choose r hr_ge hr_eq using hchoice
  let sign : Fin h → Bool := fun i ↦ decide (f i = facSeq (r i))
  have hf_form : ∀ i : Fin h,
      f i = if sign i then facSeq (r i) else -((d : ℤ) - 1) * facSeq (r i) := fun i ↦ by
    by_cases hpos : f i = facSeq (r i)
    · simp [sign, hpos]
    · simp only [sign, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
      exact (hr_eq i).resolve_left hpos
  let S : Finset ℕ+ := Finset.univ.image r
  let x : ℕ+ → ℕ := fun k ↦ (Finset.univ.filter fun i : Fin h ↦ r i = k ∧ sign i = true).card
  let y : ℕ+ → ℕ := fun k ↦ (Finset.univ.filter fun i : Fin h ↦ r i = k ∧ sign i = false).card
  let z : ℕ+ → ℤ := fun k ↦ (x k : ℤ) - ((d : ℤ) - 1) * (y k : ℤ)
  have hcard_sum : ∑ k ∈ S, (x k + y k) = (h : ℕ) := by
    have hsplit : ∀ k : ℕ+, x k + y k = (Finset.univ.filter fun i : Fin h ↦ r i = k).card := by
      intro k
      dsimp [x, y]
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        by_cases hsi : sign i <;> simp [hsi]
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        exact Bool.noConfusion (hi1.2.2.symm.trans hi2.2.2)
    calc ∑ k ∈ S, (x k + y k)
        = ∑ k ∈ S, (Finset.univ.filter fun i : Fin h ↦ r i = k).card :=
          Finset.sum_congr rfl fun k _ ↦ hsplit k
      _ = (Finset.univ : Finset (Fin h)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S,
              Finset.mem_image]
            exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨r i, ⟨i, rfl⟩, rfl⟩⟩
          · intro k₁ _ k₂ _ hk12
            rw [Function.onFun, Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter] at hi1 hi2
            exact hk12 (hi1.2.symm.trans hi2.2)
      _ = (h : ℕ) := Fintype.card_fin h
  have hsum_z : ∑ k ∈ S, z k * facSeq k = 0 := by
    have hfiber : ∀ k : ℕ+, ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ r i = k), f i =
        z k * facSeq k := by
      intro k
      let Fk := Finset.univ.filter (fun i : Fin h ↦ r i = k)
      have hpart : Fk = (Finset.univ.filter fun i : Fin h ↦ r i = k ∧ sign i = true) ∪
          (Finset.univ.filter fun i : Fin h ↦ r i = k ∧ sign i = false) := by
        ext i
        by_cases hsi : sign i <;> simp [Fk, hsi]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin h ↦ r i = k ∧ sign i = true)
          (Finset.univ.filter fun i : Fin h ↦ r i = k ∧ sign i = false) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        exact Bool.noConfusion (hi1.2.2.symm.trans hi2.2.2)
      change ∑ i ∈ Fk, f i = z k * facSeq k
      rw [hpart, Finset.sum_union hdisj]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ r i = k ∧ sign i = true), f i =
          (x k : ℤ) * facSeq k := by
        have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ r i = k ∧ sign i = true), f i =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin h ↦ r i = k ∧ sign i = true), facSeq k := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_filter] at hi
          rw [hf_form i, hi.2.2, hi.2.1]
          simp
        rw [hcon, Finset.sum_const, nsmul_eq_mul]
      have hf' : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ r i = k ∧ sign i = false), f i =
          (y k : ℤ) * (-((d : ℤ) - 1) * facSeq k) := by
        have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ r i = k ∧ sign i = false), f i =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin h ↦ r i = k ∧ sign i = false),
              (-((d : ℤ) - 1) * facSeq k) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_filter] at hi
          rw [hf_form i, hi.2.2, hi.2.1]
          simp
        rw [hcon, Finset.sum_const, nsmul_eq_mul]
      rw [ht, hf']
      dsimp [z]
      ring
    calc ∑ k ∈ S, z k * facSeq k
        = ∑ k ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ r i = k), f i :=
          Finset.sum_congr rfl fun k _ ↦ (hfiber k).symm
      _ = ∑ i : Fin h, f i := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S,
              Finset.mem_image]
            exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨r i, ⟨i, rfl⟩, rfl⟩⟩
          · intro k₁ _ k₂ _ hk12
            rw [Function.onFun, Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter] at hi1 hi2
            exact hk12 (hi1.2.symm.trans hi2.2)
      _ = 0 := hsum
  have hqS : ∀ k ∈ S, q ≤ k := fun k hk ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact hr_ge i
  have hz_bound : ∀ k ∈ S, |z k| < (q : ℤ) + 2 := fun k hk ↦ by
    have hle_sum : x k + y k ≤ (h : ℕ) := by
      calc x k + y k ≤ ∑ k' ∈ S, (x k' + y k') :=
            Finset.single_le_sum (f := fun k' ↦ x k' + y k') (fun _ _ ↦ Nat.zero_le _) hk
        _ = (h : ℕ) := hcard_sum
    have hd1 : (1 : ℤ) ≤ (d : ℤ) - 1 := by omega
    have hxy_bound : |z k| ≤ ((d : ℤ) - 1) * ((x k : ℤ) + (y k : ℤ)) := by
      dsimp [z]
      rw [abs_le]
      constructor <;> nlinarith
    have hle_z : ((x k : ℤ) + (y k : ℤ)) ≤ (h : ℤ) := by exact_mod_cast hle_sum
    have hq_cast : (q : ℤ) = ((d : ℤ) - 1) * (h : ℤ) + 1 := by
      dsimp [q]
      push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
      ring
    nlinarith
  have hz_zero : ∀ k ∈ S, z k = 0 := facSeq_linear_zero_of_bound hqS hsum_z hz_bound
  have hdvd_each : ∀ k ∈ S, d ∣ (x k + y k) := fun k hk ↦ by
    have hzk := hz_zero k hk
    have hxy_int : (x k : ℤ) = ((d : ℤ) - 1) * (y k : ℤ) := by
      dsimp [z] at hzk
      linarith
    have hxy_sum : ((x k + y k : ℕ) : ℤ) = (d : ℤ) * (y k : ℤ) := by
      push_cast
      linarith
    have hxy_nat : x k + y k = d * y k := by exact_mod_cast hxy_sum
    exact ⟨y k, hxy_nat⟩
  rw [← hcard_sum]
  exact Finset.dvd_sum hdvd_each

/-- **Theorem 5** (explicit dichotomy): for every integer `d ≥ 2`, there exists a strictly
decreasing sequence `A_q : ℕ+ → Set ℤ` with `⋂ q, A_q q = ∅` such that for all `h : ℕ+`,
`⋂ q, Set.iterAdd h (A_q q)` equals `{0}` when `d ∣ (h : ℕ)` and `∅` when `¬ d ∣ (h : ℕ)`. -/
theorem theorem_2_dichotomy {d : ℕ} (hd : 2 ≤ d) :
    ∃ A_q : ℕ+ → Set ℤ, StrictAnti A_q ∧ (⋂ q, A_q q) = ∅ ∧
      ∀ h : ℕ+,
        (d ∣ (h : ℕ) → (⋂ q, Set.iterAdd h (A_q q)) = {0}) ∧
        (¬ d ∣ (h : ℕ) → (⋂ q, Set.iterAdd h (A_q q)) = ∅) := by
  refine ⟨seqTwo d, seqTwo_strictAnti hd, iInter_seqTwo hd,
    fun h ↦ ⟨fun hdvd ↦ ?_, fun hndvd ↦ ?_⟩⟩
  · ext n
    simp only [Set.mem_singleton_iff]
    exact ⟨eq_zero_of_mem_iInter_iterAdd_seqTwo, fun hn ↦
      hn ▸ Set.mem_iInter.mpr (zero_mem_iterAdd_seqTwo_of_dvd hd hdvd)⟩
  · ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hn
    have hn0 : n = 0 := eq_zero_of_mem_iInter_iterAdd_seqTwo hn
    subst hn0
    exact hndvd (dvd_of_zero_mem_iInter_iterAdd_seqTwo hd hn)

/-- **Theorem 5**: Empty-intersection divisibility dichotomy: for every integer `d ≥ 2`, there
exists a strictly decreasing sequence `A_q : ℕ+ → Set ℤ` with `⋂ q, A_q q = ∅` such that
`(⋂ q, Set.iterAdd h (A_q q)) = ∅ ↔ ¬ d ∣ (h : ℕ)` for all `h : ℕ+`. -/
theorem theorem_2 {d : ℕ} (hd : 2 ≤ d) :
    ∃ A_q : ℕ+ → Set ℤ, StrictAnti A_q ∧ (⋂ q, A_q q) = ∅ ∧
      ∀ h : ℕ+, (⋂ q, Set.iterAdd h (A_q q)) = ∅ ↔ ¬ d ∣ (h : ℕ) := by
  obtain ⟨A_q, hstrict, hinter, hdich⟩ := theorem_2_dichotomy hd
  refine ⟨A_q, hstrict, hinter, fun h ↦ ⟨fun hemp hdvd ↦ ?_, (hdich h).2⟩⟩
  have h0 : ({0} : Set ℤ) = ∅ := ((hdich h).1 hdvd).symm.trans hemp
  exact Set.singleton_ne_empty (0 : ℤ) h0

/-- **Corollary 1**: Realization of non-multiples `{h : ℕ+ | ¬ d ∣ (h : ℕ)}`: for every integer
`d ≥ 2`, there exists a strictly decreasing sequence `A_q : ℕ+ → Set ℤ` such that
`sumsetInterSet A_q = {h : ℕ+ | ¬ d ∣ (h : ℕ)}`. -/
theorem corollary_1 {d : ℕ} (hd : 2 ≤ d) :
    ∃ A_q : ℕ+ → Set ℤ, StrictAnti A_q ∧
      sumsetInterSet A_q = {h : ℕ+ | ¬ d ∣ (h : ℕ)} := by
  obtain ⟨A_q, hstrict, hinter, hchar⟩ := theorem_2 hd
  refine ⟨A_q, hstrict, ?_⟩
  ext h
  rw [mem_sumsetInterSet_iff, hinter, Set.iterAdd_empty, Set.mem_ofPred_eq, eq_comm, hchar h]

/-- **Corollary 2**: Initial-segment exclusion and isolated-element realization for every `h₀ ≥ 2`:
1. There exists a strictly decreasing sequence `A_q : ℕ+ → Set ℤ` such that
   `Set.Ico 1 h₀ ⊆ sumsetInterSet A_q` and `h₀ ∉ sumsetInterSet A_q`.
2. There exists a strictly decreasing sequence `A_q : ℕ+ → Set ℤ` such that
   `{1, h₀} ⊆ sumsetInterSet A_q` and `Disjoint (Set.Ico 2 h₀) (sumsetInterSet A_q)`. -/
theorem corollary_2 (h₀ : ℕ+) (hh₀ : 2 ≤ h₀) :
    (∃ A_q : ℕ+ → Set ℤ, StrictAnti A_q ∧
      Set.Ico 1 h₀ ⊆ sumsetInterSet A_q ∧ h₀ ∉ sumsetInterSet A_q) ∧
    (∃ A_q : ℕ+ → Set ℤ, StrictAnti A_q ∧
      ({1, h₀} : Set ℕ+) ⊆ sumsetInterSet A_q ∧
        Disjoint (Set.Ico 2 h₀) (sumsetInterSet A_q)) := by
  constructor
  · obtain ⟨A_q, hstrict, hset⟩ := corollary_1 (d := (h₀ : ℕ)) hh₀
    refine ⟨A_q, hstrict, ?_, ?_⟩
    · intro h hh
      rw [Set.mem_Ico] at hh
      rw [hset, Set.mem_ofPred_eq]
      intro hdvd
      have hle : (h₀ : ℕ) ≤ (h : ℕ) := Nat.le_of_dvd h.pos hdvd
      have hlt : (h : ℕ) < (h₀ : ℕ) := hh.2
      omega
    · simp [hset]
  · by_cases h2 : h₀ = 2
    · subst h2
      let A_q : ℕ+ → Set ℤ := fun q ↦ {n : ℤ | (q : ℤ) ≤ n}
      have hstrict : StrictAnti A_q := by
        rw [strictAnti_iff_antitone_ne_succ]
        refine ⟨fun p q hpq n hn ↦ le_trans (Int.ofNat_le.mpr hpq) hn, fun q hne ↦ ?_⟩
        have hq : (q : ℤ) ∈ A_q q := Set.mem_ofPred_eq.mpr le_rfl
        have hq' : (q : ℤ) ∈ A_q (q + 1) := hne ▸ hq
        change ((q + 1 : ℕ+) : ℤ) ≤ (q : ℤ) at hq'
        have : (q : ℕ) + 1 ≤ (q : ℕ) := by simpa [PNat.add_coe] using Int.ofNat_le.mp hq'
        omega
      have hbdd : IsUniformlyBoundedBelow A_q := ⟨1, fun q n hn ↦ by
        change (q : ℤ) ≤ n at hn
        have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast q.pos
        linarith⟩
      have huniv : sumsetInterSet A_q = Set.univ := theorem_boundedBelow hstrict hbdd
      refine ⟨A_q, hstrict, ?_, ?_⟩
      · rw [huniv]
        exact Set.subset_univ _
      · have hemp : Set.Ico (2 : ℕ+) 2 = ∅ := Set.Ico_self 2
        rw [hemp]
        exact Set.empty_disjoint _
    · have hh₀3 : 3 ≤ h₀ := by
        change (3 : ℕ) ≤ (h₀ : ℕ)
        have hle2 : 2 ≤ (h₀ : ℕ) := hh₀
        have hne2 : (h₀ : ℕ) ≠ 2 := fun heq ↦ h2 (PNat.eq heq)
        omega
      obtain ⟨A_q, hstrict, hset⟩ := theorem_1 h₀ hh₀3
      refine ⟨A_q, hstrict, ?_, ?_⟩
      · intro h hh
        rw [hset]
        rcases hh with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Set.mem_Ici.mpr le_rfl)
      · rw [hset, Set.disjoint_left]
        intro h hh1 hh2
        rw [Set.mem_Ico] at hh1
        rcases hh2 with rfl | hle
        · exact absurd hh1.1 (by decide)
        · exact absurd hh1.2 (not_lt_of_ge hle)

end Theorem2

end Papers.arxiv_2603_14510

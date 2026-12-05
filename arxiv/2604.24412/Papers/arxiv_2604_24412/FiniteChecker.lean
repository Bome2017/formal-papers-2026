module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.Complement

/-!
# Bitmask Decision Procedures and Soundness for Finite Witnesses (`4 ≤ h ≤ 8`)

This module provides kernel-friendly bitmask enumeration and union-pruned star-pool verification
routines together with complete soundness proofs connecting their `Bool` and `ℕ` outputs to
`PropertyK1`, `PropertyK2`, `PropertyK3`, and `(appendixFamily h s t).card` for Appendix A
(`\label{app:finite}`, Lemma `\ref{lem:small}`) of
*"Note on polychromatic coloring of hereditary hypergraph families II"* (`arXiv:2604.24412v1`).

## Main declarations

- `Papers.arxiv_2604_24412.allMasksAll`, `Papers.arxiv_2604_24412.allMasksAll_succ`,
  `Papers.arxiv_2604_24412.allMasksCount`, `Papers.arxiv_2604_24412.allMasksCount_succ`.
- `Papers.arxiv_2604_24412.checkK1Bits`, `Papers.arxiv_2604_24412.checkK2Bits`,
  `Papers.arxiv_2604_24412.StarPool`.
- `Papers.arxiv_2604_24412.propertyK1_of_allMasksAll`,
  `Papers.arxiv_2604_24412.propertyK2_of_allMasksAll`,
  `Papers.arxiv_2604_24412.propertyK3_of_starPool`,
  `Papers.arxiv_2604_24412.card_appendixFamily_of_allMasksCount`.

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): bitmask enumeration and soundness criteria.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24412

open Finset

section TreeMaskTraversal

/-- Universally checks a predicate `p` over all bitmasks formed by choosing `rem` bits from the
lowest `k` bit positions (`0 ≤ v < k`) and adding the fixed upper-bit prefix `acc`. -/
def allMasksAll (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, 0, acc => p acc
  | 0, _ + 1, _ => true
  | _ + 1, 0, acc => p acc
  | k + 1, rem + 1, acc =>
    bif Nat.ble (k + 2) (rem + 1) then true
    else bif allMasksAll p k (rem + 1) acc then
      allMasksAll p k rem (acc + (1 <<< k))
    else false

/-- Counts bitmasks formed by choosing `rem` bits from the lowest `k` bit positions (`0 ≤ v < k`)
and adding the fixed upper-bit prefix `acc` that satisfy `p`. -/
def allMasksCount (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, 0, acc => bif p acc then 1 else 0
  | 0, _ + 1, _ => 0
  | _ + 1, 0, acc => bif p acc then 1 else 0
  | k + 1, rem + 1, acc =>
    bif Nat.ble (k + 2) (rem + 1) then 0
    else allMasksCount p k (rem + 1) acc + allMasksCount p k rem (acc + (1 <<< k))

private lemma allMasksAll_zero_rem (p : ℕ → Bool) (k acc : ℕ) :
    allMasksAll p k 0 acc = p acc := by
  cases k <;> rfl

private lemma allMasksAll_of_gt (p : ℕ → Bool) {k rem : ℕ} (hgt : k < rem) (acc : ℕ) :
    allMasksAll p k rem acc = true := by
  cases k with
  | zero =>
    cases rem with
    | zero => omega
    | succ _ => rfl
  | succ k' =>
    cases rem with
    | zero => omega
    | succ r' =>
      have hble : Nat.ble (k' + 2) (r' + 1) = true := Nat.ble_eq.mpr (by omega)
      simp [allMasksAll, hble]

/-- Single-bit step combinator lifting `allMasksAll` from `k` to `k + 1` without re-evaluating
the `k`-bit subtrees. -/
theorem allMasksAll_succ {p : ℕ → Bool} {k rem acc : ℕ}
    (h0 : rem ≤ k → allMasksAll p k rem acc = true)
    (h1 : 1 ≤ rem → rem ≤ k + 1 → allMasksAll p k (rem - 1) (acc + (1 <<< k)) = true) :
    allMasksAll p (k + 1) rem acc = true := by
  cases rem with
  | zero =>
    rw [allMasksAll_zero_rem]
    exact (allMasksAll_zero_rem p k acc).symm.trans (h0 (Nat.zero_le k))
  | succ r' =>
    by_cases hgt : k + 2 ≤ r' + 1
    · have hble : Nat.ble (k + 2) (r' + 1) = true := Nat.ble_eq.mpr hgt
      simp [allMasksAll, hble]
    · have hble : Nat.ble (k + 2) (r' + 1) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hgt (Nat.ble_eq.mp h)
      have hlo : allMasksAll p k (r' + 1) acc = true := by
        by_cases hle : r' + 1 ≤ k
        · exact h0 hle
        · exact allMasksAll_of_gt p (by omega) acc
      have hhi : allMasksAll p k r' (acc + (1 <<< k)) = true :=
        h1 (by omega) (by omega)
      simp [allMasksAll, hble, hlo, hhi]

private lemma allMasksCount_zero_rem (p : ℕ → Bool) (k acc : ℕ) :
    allMasksCount p k 0 acc = (bif p acc then 1 else 0) := by
  cases k <;> rfl

private lemma allMasksCount_of_gt (p : ℕ → Bool) {k rem : ℕ} (hgt : k < rem) (acc : ℕ) :
    allMasksCount p k rem acc = 0 := by
  cases k with
  | zero =>
    cases rem with
    | zero => omega
    | succ _ => rfl
  | succ k' =>
    cases rem with
    | zero => omega
    | succ r' =>
      have hble : Nat.ble (k' + 2) (r' + 1) = true := Nat.ble_eq.mpr (by omega)
      simp [allMasksCount, hble]

/-- Single-bit step combinator lifting `allMasksCount` from `k` to `k + 1` without re-evaluating
the `k`-bit subtrees. -/
theorem allMasksCount_succ {p : ℕ → Bool} {k rem acc c0 c1 : ℕ}
    (h0 : (if rem ≤ k then allMasksCount p k rem acc else 0) = c0)
    (h1 : (if 1 ≤ rem ∧ rem ≤ k + 1 then
        allMasksCount p k (rem - 1) (acc + (1 <<< k)) else 0) = c1) :
    allMasksCount p (k + 1) rem acc = c0 + c1 := by
  cases rem with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte] at h0
    simp only [Nat.not_le.mpr Nat.zero_lt_one, false_and, ↓reduceIte] at h1
    rw [allMasksCount_zero_rem, ← allMasksCount_zero_rem p k acc, h0, ← h1, add_zero]
  | succ r' =>
    by_cases hgt : k + 2 ≤ r' + 1
    · have hble : Nat.ble (k + 2) (r' + 1) = true := Nat.ble_eq.mpr hgt
      have hn0 : ¬ r' + 1 ≤ k := by omega
      have hn1 : ¬ (1 ≤ r' + 1 ∧ r' + 1 ≤ k + 1) := by omega
      simp only [hn0, ↓reduceIte] at h0
      simp only [hn1, ↓reduceIte] at h1
      simp [allMasksCount, hble, ← h0, ← h1]
    · have hble : Nat.ble (k + 2) (r' + 1) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hgt (Nat.ble_eq.mp h)
      have hc0 : allMasksCount p k (r' + 1) acc = c0 := by
        by_cases hle : r' + 1 ≤ k
        · simpa [hle] using h0
        · simp only [hle, ↓reduceIte] at h0
          rw [allMasksCount_of_gt p (by omega), h0]
      have hc1 : allMasksCount p k r' (acc + (1 <<< k)) = c1 := by
        have hcond : 1 ≤ r' + 1 ∧ r' + 1 ≤ k + 1 := ⟨by omega, by omega⟩
        simpa [hcond] using h1
      simp [allMasksCount, hble, hc0, hc1]

/-- Unconditional single-bit combinator lifting `allMasksAll` on `r + 1` remaining elements from
`k` bits to `k + 1` bits. -/
theorem allMasksAll_step {p : ℕ → Bool} {k r acc : ℕ}
    (h0 : allMasksAll p k (r + 1) acc = true)
    (h1 : allMasksAll p k r (acc + (1 <<< k)) = true) :
    allMasksAll p (k + 1) (r + 1) acc = true :=
  allMasksAll_succ (fun _ ↦ h0) (fun _ _ ↦ h1)

/-- Unconditional single-bit combinator lifting `allMasksCount` on `r + 1` remaining elements from
`k` bits to `k + 1` bits. -/
theorem allMasksCount_step {p : ℕ → Bool} {k r acc c0 c1 c : ℕ}
    (h0 : allMasksCount p k (r + 1) acc = c0)
    (h1 : allMasksCount p k r (acc + (1 <<< k)) = c1)
    (hc : c0 + c1 = c) :
    allMasksCount p (k + 1) (r + 1) acc = c := by
  by_cases hgt : k + 2 ≤ r + 1
  · have hble : Nat.ble (k + 2) (r + 1) = true := Nat.ble_eq.mpr hgt
    have hz0 : c0 = 0 := (allMasksCount_of_gt p (by omega) acc).symm.trans h0 |>.symm
    have hz1 : c1 = 0 :=
      (allMasksCount_of_gt p (by omega) (acc + (1 <<< k))).symm.trans h1 |>.symm
    subst hz0 hz1 hc
    simp [allMasksCount, hble]
  · have hble : Nat.ble (k + 2) (r + 1) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hgt (Nat.ble_eq.mp h)
    simp [allMasksCount, hble, h0, h1, hc]

/-- Number of elements of `S : Finset (Fin n)` strictly below `k`. -/
def lowCard {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : ℕ :=
  #(S.filter fun i : Fin n ↦ (i : ℕ) < k)

/-- Bitmask contribution of elements of `S : Finset (Fin n)` at or above `k`. -/
def highMask {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S.filter (fun i : Fin n ↦ k ≤ (i : ℕ)), 2 ^ (i : ℕ)

private lemma lowCard_zero {n : ℕ} (S : Finset (Fin n)) : lowCard 0 S = 0 := by
  simp [lowCard]

private lemma lowCard_eq_card {n : ℕ} (S : Finset (Fin n)) : lowCard n S = S.card := by
  simp [lowCard]

private lemma lowCard_le {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : lowCard k S ≤ k := by
  classical
  have hsub : (S.filter fun i : Fin n ↦ (i : ℕ) < k).image (Fin.val : Fin n → ℕ) ⊆
      Finset.range k := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hinj : Set.InjOn (Fin.val : Fin n → ℕ) (S.filter fun i : Fin n ↦ (i : ℕ) < k) :=
    fun _ _ _ _ h ↦ Fin.ext h
  calc
    lowCard k S = #((S.filter fun i : Fin n ↦ (i : ℕ) < k).image (Fin.val : Fin n → ℕ)) :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.range k) := Finset.card_le_card hsub
    _ = k := Finset.card_range k

private lemma highMask_zero {n : ℕ} (S : Finset (Fin n)) : highMask 0 S = finsetBitmask S := by
  simp [highMask, finsetBitmask_def]

private lemma highMask_eq_zero {n : ℕ} (S : Finset (Fin n)) : highMask n S = 0 := by
  have hemp : S.filter (fun i : Fin n ↦ n ≤ (i : ℕ)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun (i : Fin n) _ ↦ Nat.not_le.mpr i.2
  simp [highMask, hemp]

private lemma lowCard_succ_of_notMem {n k : ℕ} (hk : k < n) {S : Finset (Fin n)}
    (hmem : (⟨k, hk⟩ : Fin n) ∉ S) :
    lowCard (k + 1) S = lowCard k S := by
  dsimp only [lowCard]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  refine and_congr_right fun hiS ↦ ?_
  have hne : (i : ℕ) ≠ k := fun h ↦ hmem ((Fin.ext h : i = ⟨k, hk⟩) ▸ hiS)
  omega

private lemma highMask_succ_of_notMem {n k : ℕ} (hk : k < n) {S : Finset (Fin n)}
    (hmem : (⟨k, hk⟩ : Fin n) ∉ S) :
    highMask (k + 1) S = highMask k S := by
  dsimp only [highMask]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  refine and_congr_right fun hiS ↦ ?_
  have hne : (i : ℕ) ≠ k := fun h ↦ hmem ((Fin.ext h : i = ⟨k, hk⟩) ▸ hiS)
  omega

private lemma lowCard_succ_of_mem {n k : ℕ} (hk : k < n) {S : Finset (Fin n)}
    (hmem : (⟨k, hk⟩ : Fin n) ∈ S) :
    lowCard (k + 1) S = lowCard k S + 1 := by
  dsimp only [lowCard]
  have hpart : (S.filter fun i : Fin n ↦ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (S.filter fun i : Fin n ↦ (i : ℕ) < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hiS, hilt⟩
      by_cases heq : (i : ℕ) = k
      · exact Or.inl heq
      · exact Or.inr ⟨hiS, by omega⟩
    · rintro (heq | ⟨hiS, hilt⟩)
      · exact ⟨(Fin.ext heq : i = ⟨k, hk⟩) ▸ hmem, by omega⟩
      · exact ⟨hiS, by omega⟩
  have hnot : (⟨k, hk⟩ : Fin n) ∉ S.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
    simp
  rw [hpart, Finset.card_insert_of_notMem hnot]

private lemma highMask_succ_of_mem {n k : ℕ} (hk : k < n) {S : Finset (Fin n)}
    (hmem : (⟨k, hk⟩ : Fin n) ∈ S) :
    highMask k S = highMask (k + 1) S + 2 ^ k := by
  dsimp only [highMask]
  have hpart : (S.filter fun i : Fin n ↦ k ≤ (i : ℕ)) =
      insert ⟨k, hk⟩ (S.filter fun i : Fin n ↦ k + 1 ≤ (i : ℕ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hiS, hile⟩
      by_cases heq : (i : ℕ) = k
      · exact Or.inl heq
      · exact Or.inr ⟨hiS, by omega⟩
    · rintro (heq | ⟨hiS, hile⟩)
      · exact ⟨(Fin.ext heq : i = ⟨k, hk⟩) ▸ hmem, by omega⟩
      · exact ⟨hiS, by omega⟩
  have hnot : (⟨k, hk⟩ : Fin n) ∉ S.filter (fun i : Fin n ↦ k + 1 ≤ (i : ℕ)) := by
    simp
  rw [hpart, Finset.sum_insert hnot, add_comm]

private lemma lowMask_lt_two_pow {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    ∑ i ∈ S.filter (fun i : Fin n ↦ (i : ℕ) < k), 2 ^ (i : ℕ) < 2 ^ k := by
  classical
  have hsub : (S.filter fun i : Fin n ↦ (i : ℕ) < k).image (Fin.val : Fin n → ℕ) ⊆
      Finset.range k := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  calc
    ∑ i ∈ S.filter (fun i : Fin n ↦ (i : ℕ) < k), 2 ^ (i : ℕ)
        = ∑ x ∈ (S.filter fun i : Fin n ↦ (i : ℕ) < k).image (Fin.val : Fin n → ℕ), 2 ^ x := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
    _ ≤ ∑ x ∈ Finset.range k, 2 ^ x := Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ k - 1 := by
          clear hsub
          induction k with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]
            have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
    _ < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos

private lemma finsetBitmask_eq_low_add_high {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    finsetBitmask S =
      ∑ i ∈ S.filter (fun i : Fin n ↦ (i : ℕ) < k), 2 ^ (i : ℕ) + highMask k S := by
  rw [finsetBitmask_def, highMask,
    ← Finset.sum_filter_add_sum_filter_not S (fun i : Fin n ↦ (i : ℕ) < k)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, not_lt]

private lemma highMask_eq_finsetBitmask_of_lowCard_zero {n k : ℕ} {S : Finset (Fin n)}
    (h0 : lowCard k S = 0) : highMask k S = finsetBitmask S := by
  have hemp : S.filter (fun i : Fin n ↦ (i : ℕ) < k) = ∅ :=
    Finset.card_eq_zero.mp h0
  rw [finsetBitmask_eq_low_add_high k S, hemp, Finset.sum_empty, zero_add]

/-- Soundness of `allMasksAll` for any prefix `(k, rem, acc)` and subset `S : Finset (Fin n)`. -/
theorem allMasksAll_sound {n : ℕ} {p : ℕ → Bool} {k : ℕ} (hk : k ≤ n) {rem acc : ℕ}
    (hall : allMasksAll p k rem acc = true) {S : Finset (Fin n)}
    (hrem : lowCard k S = rem) (hacc : highMask k S = acc) :
    p (finsetBitmask S) = true := by
  induction k generalizing rem acc with
  | zero =>
    cases rem with
    | zero =>
      rw [highMask_zero] at hacc
      exact hacc ▸ hall
    | succ _ =>
      rw [lowCard_zero] at hrem
      omega
  | succ k ih =>
    cases rem with
    | zero =>
      have heq := highMask_eq_finsetBitmask_of_lowCard_zero hrem
      rw [← heq, hacc]
      exact hall
    | succ rem =>
      have hk' : k < n := hk
      have hle : rem + 1 ≤ k + 1 := hrem ▸ lowCard_le (k + 1) S
      have hble : Nat.ble (k + 2) (rem + 1) = false :=
        Bool.eq_false_iff.mpr fun h ↦ by have := Nat.ble_eq.mp h; omega
      simp only [allMasksAll, hble, Bool.cond_false] at hall
      have hpair : allMasksAll p k (rem + 1) acc = true ∧
          allMasksAll p k rem (acc + (1 <<< k)) = true := by
        cases h1 : allMasksAll p k (rem + 1) acc
        · simp only [h1, Bool.cond_false] at hall; exact Bool.noConfusion hall
        · simp only [h1, Bool.cond_true] at hall; exact ⟨rfl, hall⟩
      by_cases hmem : (⟨k, hk'⟩ : Fin n) ∈ S
      · have hrem' : lowCard k S = rem := by
          have := lowCard_succ_of_mem hk' hmem
          omega
        have hacc' : highMask k S = acc + (1 <<< k) := by
          rw [highMask_succ_of_mem hk' hmem, hacc, Nat.one_shiftLeft]
        exact ih (Nat.le_of_lt hk') hpair.2 hrem' hacc'
      · have hrem' : lowCard k S = rem + 1 := by
          rw [← lowCard_succ_of_notMem hk' hmem, hrem]
        have hacc' : highMask k S = acc := by
          rw [← highMask_succ_of_notMem hk' hmem, hacc]
        exact ih (Nat.le_of_lt hk') hpair.1 hrem' hacc'

/-- Full-range specialization of `allMasksAll_sound` for all `r`-subsets of `Fin n`. -/
theorem allMasksAll_full_sound {n r : ℕ} {p : ℕ → Bool}
    (hall : allMasksAll p n r 0 = true)
    {S : Finset (Fin n)} (hS : S.card = r) : p (finsetBitmask S) = true :=
  allMasksAll_sound le_rfl hall ((lowCard_eq_card S).trans hS) (highMask_eq_zero S)

private lemma allMasksCount_zero_rem_eq {n k acc : ℕ} {p : ℕ → Bool}
    (hex : ∃ S₀ : Finset (Fin n), (∀ i ∈ S₀, k ≤ (i : ℕ)) ∧ finsetBitmask S₀ = acc) :
    allMasksCount p k 0 acc =
      #((Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
        lowCard k S = 0 ∧ highMask k S = acc ∧ p (finsetBitmask S) = true) := by
  rcases hex with ⟨S₀, hS₀supp, hS₀mask⟩
  rw [allMasksCount_zero_rem]
  have hS₀_lc : lowCard k S₀ = 0 := by
    dsimp only [lowCard]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hiS₀
    exact Nat.not_lt.mpr (hS₀supp i hiS₀)
  have hS₀_hm : highMask k S₀ = acc :=
    (highMask_eq_finsetBitmask_of_lowCard_zero hS₀_lc).trans hS₀mask
  cases hp : p acc
  · simp only [Bool.cond_false]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hlc, hhm, hpS⟩
    rw [← highMask_eq_finsetBitmask_of_lowCard_zero hlc, hhm, hp] at hpS
    exact Bool.noConfusion hpS
  · simp only [Bool.cond_true]
    have hsingle :
        ((Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
          lowCard k S = 0 ∧ highMask k S = acc ∧ p (finsetBitmask S) = true) = {S₀} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hlc, hhm, _⟩
        have hbm : finsetBitmask S = acc :=
          (highMask_eq_finsetBitmask_of_lowCard_zero hlc).symm.trans hhm
        exact finsetBitmask_eq_finsetBitmask_iff.mp (hbm.trans hS₀mask.symm)
      · rintro rfl
        exact ⟨hS₀_lc, hS₀_hm, hS₀mask ▸ hp⟩
    rw [hsingle, Finset.card_singleton]

/-- Counting correspondence for `allMasksCount` on any prefix `(k, rem, acc)` realized by an
upper-bit subset `S₀`. -/
theorem allMasksCount_eq {n : ℕ} {p : ℕ → Bool} {k : ℕ} (hk : k ≤ n) (rem acc : ℕ)
    (hex : ∃ S₀ : Finset (Fin n), (∀ i ∈ S₀, k ≤ (i : ℕ)) ∧ finsetBitmask S₀ = acc) :
    allMasksCount p k rem acc =
      #((Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
        lowCard k S = rem ∧ highMask k S = acc ∧ p (finsetBitmask S) = true) := by
  induction k generalizing rem acc with
  | zero =>
    cases rem with
    | zero => exact allMasksCount_zero_rem_eq hex
    | succ _ =>
      simp only [allMasksCount]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ ⟨hlc, _⟩
      rw [lowCard_zero] at hlc
      omega
  | succ k ih =>
    cases rem with
    | zero => exact allMasksCount_zero_rem_eq hex
    | succ rem =>
      rcases hex with ⟨S₀, hS₀supp, hS₀mask⟩
      have hk' : k < n := hk
      by_cases hgt : k + 2 ≤ rem + 1
      · have hble : Nat.ble (k + 2) (rem + 1) = true := Nat.ble_eq.mpr hgt
        simp only [allMasksCount, hble, Bool.cond_true]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S _ ⟨hlc, _⟩
        have := lowCard_le (k + 1) S
        omega
      · have hble : Nat.ble (k + 2) (rem + 1) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hgt (Nat.ble_eq.mp h)
        simp only [allMasksCount, hble, Bool.cond_false]
        let bitK : Fin n := ⟨k, hk'⟩
        have hbitK_not : bitK ∉ S₀ := fun hmem ↦ by
          have := hS₀supp bitK hmem
          simp [bitK] at this
        have hexLo : ∃ S₁ : Finset (Fin n), (∀ i ∈ S₁, k ≤ (i : ℕ)) ∧ finsetBitmask S₁ = acc :=
          ⟨S₀, fun i hi ↦ Nat.le_of_succ_le (hS₀supp i hi), hS₀mask⟩
        have hexHi : ∃ S₂ : Finset (Fin n),
            (∀ i ∈ S₂, k ≤ (i : ℕ)) ∧ finsetBitmask S₂ = acc + (1 <<< k) := by
          refine ⟨insert bitK S₀, fun i hi ↦ ?_, ?_⟩
          · rcases Finset.mem_insert.mp hi with rfl | hiS₀
            · exact le_rfl
            · exact Nat.le_of_succ_le (hS₀supp i hiS₀)
          · rw [finsetBitmask_insert_of_notMem hbitK_not, hS₀mask, Nat.one_shiftLeft]
        have hdvd : 2 ^ k ∣ finsetBitmask S₀ := by
          rw [finsetBitmask_def]
          exact Finset.dvd_sum fun i hi ↦ Nat.pow_dvd_pow 2 (Nat.le_of_succ_le (hS₀supp i hi))
        have hS₀_bit : (finsetBitmask S₀ / 2 ^ k) % 2 = 0 := by
          have hnot1 := (mem_iff_finsetBitmask_bit S₀ ⟨k, hk'⟩).not.mp hbitK_not
          dsimp only at hnot1
          omega
        let F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
          lowCard (k + 1) S = rem + 1 ∧ highMask (k + 1) S = acc ∧ p (finsetBitmask S) = true
        have hsplit : F.card = #(F.filter (fun S ↦ bitK ∉ S)) + #(F.filter (fun S ↦ bitK ∈ S)) := by
          rw [add_comm]
          exact (Finset.card_filter_add_card_filter_not (s := F) (p := fun S ↦ bitK ∈ S)).symm
        have hF_lo : F.filter (fun S ↦ bitK ∉ S) =
            (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
              lowCard k S = rem + 1 ∧ highMask k S = acc ∧ p (finsetBitmask S) = true := by
          ext S
          simp only [F, bitK, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hrem', hacc', hp⟩, hnot⟩
            exact ⟨(lowCard_succ_of_notMem hk' hnot).symm.trans hrem',
              (highMask_succ_of_notMem hk' hnot).symm.trans hacc', hp⟩
          · rintro ⟨hrem', hacc', hp⟩
            have hnot : (⟨k, hk'⟩ : Fin n) ∉ S := fun hmem ↦ by
              have hbit_eq : (finsetBitmask S / 2 ^ k) % 2 = 1 :=
                (mem_iff_finsetBitmask_bit S ⟨k, hk'⟩).mp hmem
              obtain ⟨q, hq⟩ := hdvd
              rw [finsetBitmask_eq_low_add_high k S, hacc', ← hS₀mask, hq,
                Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
                Nat.div_eq_of_lt (lowMask_lt_two_pow k S), zero_add] at hbit_eq
              rw [hq, Nat.mul_div_right _ (Nat.two_pow_pos k)] at hS₀_bit
              omega
            exact ⟨⟨(lowCard_succ_of_notMem hk' hnot).trans hrem',
              (highMask_succ_of_notMem hk' hnot).trans hacc', hp⟩, hnot⟩
        have hF_hi : #(F.filter (fun S ↦ bitK ∈ S)) =
            allMasksCount p k rem (acc + (1 <<< k)) := by
          rw [ih (Nat.le_of_lt hk') rem (acc + (1 <<< k)) hexHi]
          congr 1
          ext S
          simp only [F, bitK, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hrem', hacc', hp⟩, hmem⟩
            have h1 := lowCard_succ_of_mem hk' hmem
            have h2 := highMask_succ_of_mem hk' hmem
            exact ⟨by omega, by rw [h2, hacc', Nat.one_shiftLeft], hp⟩
          · rintro ⟨hrem', hacc', hp⟩
            have hmem : (⟨k, hk'⟩ : Fin n) ∈ S := by
              by_contra hnot
              have hbit_eq : (finsetBitmask S / 2 ^ k) % 2 = 0 := by
                have hnot1 := (mem_iff_finsetBitmask_bit S ⟨k, hk'⟩).not.mp hnot
                dsimp only at hnot1
                omega
              obtain ⟨q, hq⟩ := hdvd
              rw [Nat.one_shiftLeft] at hacc'
              rw [finsetBitmask_eq_low_add_high k S, hacc', ← hS₀mask, hq] at hbit_eq
              have hrew :
                  ∑ i ∈ S.filter (fun i : Fin n ↦ (i : ℕ) < k),
                      2 ^ (i : ℕ) + (2 ^ k * q + 2 ^ k) =
                    ∑ i ∈ S.filter (fun i : Fin n ↦ (i : ℕ) < k),
                      2 ^ (i : ℕ) + 2 ^ k * (q + 1) := by
                ring
              rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
                Nat.div_eq_of_lt (lowMask_lt_two_pow k S), zero_add] at hbit_eq
              rw [hq, Nat.mul_div_right _ (Nat.two_pow_pos k)] at hS₀_bit
              omega
            have h1 := lowCard_succ_of_mem hk' hmem
            have h2 := highMask_succ_of_mem hk' hmem
            rw [Nat.one_shiftLeft] at hacc'
            exact ⟨⟨by omega, by omega, hp⟩, hmem⟩
        rw [hsplit, hF_lo, ← ih (Nat.le_of_lt hk') (rem + 1) acc hexLo, hF_hi]

/-- Full-range cardinality formula for `appendixFamily h s t` via `appendixMaskMem`. -/
theorem card_appendixFamily_of_allMasksCount {h s t c : ℕ}
    (hcnt : allMasksCount (appendixMaskMem s t) (3 * h - 1) h 0 = c) :
    (appendixFamily h s t).card = c := by
  let f : ℕ → Bool := appendixMaskMem s t
  have hex0 : ∃ S₀ : Finset (Fin (3 * h - 1)),
      (∀ i ∈ S₀, 3 * h - 1 ≤ (i : ℕ)) ∧ finsetBitmask S₀ = 0 :=
    ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [finsetBitmask_def]⟩
  have heq := allMasksCount_eq (p := f) le_rfl h 0 hex0
  rw [show allMasksCount f (3 * h - 1) h 0 = c from hcnt] at heq
  rw [heq]
  congr 1
  ext S
  rw [Finset.mem_filter]
  exact ⟨fun hS ↦ ⟨Finset.mem_univ S, (lowCard_eq_card S).trans (mem_appendixFamily_iff.mp hS).1,
      highMask_eq_zero S, (mem_appendixFamily_iff.mp hS).2⟩,
    fun ⟨_, hlc, _, hf⟩ ↦ mem_appendixFamily_iff.mpr ⟨(lowCard_eq_card S).symm.trans hlc, hf⟩⟩

end TreeMaskTraversal

section PropertyCheckers

/-- Fast recursive `PropertyK1` check scanning `k` consecutive bit positions starting at
`bit = 2 ^ j` with shifted mask `remA = a / 2 ^ j`. -/
def checkK1Bits (f : ℕ → Bool) (a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, remA, bit =>
    bif Nat.beq (remA % 2) 0 then
      bif f (a + bit) then
        checkK1Bits f a k (remA / 2) (bit * 2)
      else true
    else checkK1Bits f a k (remA / 2) (bit * 2)

private lemma checkK1Bits_sound {n : ℕ} {f : ℕ → Bool} {A : Finset (Fin n)} :
    ∀ (k j : ℕ), j + k ≤ n →
      checkK1Bits f (finsetBitmask A) k (finsetBitmask A / 2 ^ j) (2 ^ j) = true →
      ∃ v ∈ Finset.univ \ A, f (finsetBitmask (insert v A)) = false
  | 0, _, _, hchk => Bool.noConfusion hchk
  | k + 1, j, hjk, hchk => by
    have hj : j < n := by omega
    have hdiv : (finsetBitmask A / 2 ^ j) / 2 = finsetBitmask A / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hmul : 2 ^ j * 2 = 2 ^ (j + 1) := (pow_succ 2 j).symm
    simp only [checkK1Bits] at hchk
    cases hbit : Nat.beq (finsetBitmask A / 2 ^ j % 2) 0
    · simp only [hbit, Bool.cond_false, hdiv, hmul] at hchk
      exact checkK1Bits_sound k (j + 1) (by omega) hchk
    · simp only [hbit, Bool.cond_true] at hchk
      cases hmem : f (finsetBitmask A + 2 ^ j)
      · let vf : Fin n := ⟨j, hj⟩
        have hmod0 : (finsetBitmask A / 2 ^ j) % 2 = 0 := Nat.beq_eq.mp hbit
        have hvfnotA : vf ∉ A := by
          rw [mem_iff_finsetBitmask_bit]
          simp [vf, hmod0]
        refine ⟨vf, Finset.mem_sdiff.mpr ⟨Finset.mem_univ vf, hvfnotA⟩, ?_⟩
        rw [finsetBitmask_insert_of_notMem hvfnotA]
        exact hmem
      · simp only [hmem, Bool.cond_true, hdiv, hmul] at hchk
        exact checkK1Bits_sound k (j + 1) (by omega) hchk

/-- Soundness of `allMasksAll` with `checkK1Bits` for `PropertyK1` on `appendixFamily h s t`. -/
theorem propertyK1_of_allMasksAll {h s t : ℕ}
    (hall : allMasksAll (fun a ↦ checkK1Bits (appendixMaskMem s t) a (3 * h - 1) a 1)
      (3 * h - 1) (h - 1) 0 = true) :
    PropertyK1 h (appendixFamily h s t) := by
  let f : ℕ → Bool := appendixMaskMem s t
  have hall' : allMasksAll (fun a ↦ checkK1Bits f a (3 * h - 1) a 1)
      (3 * h - 1) (h - 1) 0 = true := hall
  intro A hA
  have hchk := allMasksAll_full_sound hall' (Finset.mem_powersetCard.mp hA).2
  have hchk0 : checkK1Bits f (finsetBitmask A) (3 * h - 1)
      (finsetBitmask A / 2 ^ 0) (2 ^ 0) = true := by
    simpa only [pow_zero, Nat.div_one] using hchk
  obtain ⟨v, hv, hfv⟩ := checkK1Bits_sound (3 * h - 1) 0 (by omega) hchk0
  refine ⟨v, hv, fun hmem ↦ ?_⟩
  have ht : f (finsetBitmask (insert v A)) = true := (mem_appendixFamily_iff.mp hmem).2
  exact Bool.false_ne_true (hfv.symm.trans ht)

/-- Fast recursive `PropertyK2` subset search scanning `k` consecutive bit positions of `x`
starting at `bit = 2 ^ j` (`remX = x / 2 ^ j`) for `rem` remaining elements to form `r`. -/
def checkK2Bits (f : ℕ → Bool) (x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, 0, _, _, r => bif f r then f (Nat.xor x r) else false
  | 0, _ + 1, _, _, _ => false
  | _ + 1, 0, _, _, r => bif f r then f (Nat.xor x r) else false
  | k + 1, rem + 1, remX, bit, r =>
    bif Nat.ble (k + 2) (rem + 1) then false
    else bif Nat.beq (remX % 2) 1 then
      bif checkK2Bits f x k rem (remX / 2) (bit * 2) (r + bit) then true
      else checkK2Bits f x k (rem + 1) (remX / 2) (bit * 2) r
    else checkK2Bits f x k (rem + 1) (remX / 2) (bit * 2) r

private lemma testBit_eq_false_of_lt' {x k : ℕ} (hx : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hx]
  decide

private lemma finsetBitmask_sdiff_eq_xor {n : ℕ} {X R : Finset (Fin n)} (hRX : R ⊆ X) :
    finsetBitmask (X \ R) = Nat.xor (finsetBitmask X) (finsetBitmask R) := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (finsetBitmask (X \ R)).testBit k = (finsetBitmask X ^^^ finsetBitmask R).testBit k
  rw [Nat.testBit_xor]
  by_cases hkn : k < n
  · let i : Fin n := ⟨k, hkn⟩
    have hbit : ∀ S : Finset (Fin n), (finsetBitmask S).testBit k = decide (i ∈ S) := by
      intro S
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
      exact (mem_iff_finsetBitmask_bit S i).symm
    rw [hbit (X \ R), hbit X, hbit R]
    by_cases hiX : i ∈ X <;> by_cases hiR : i ∈ R
    · simp [hiX, hiR, Finset.mem_sdiff]
    · simp [hiX, hiR, Finset.mem_sdiff]
    · exact False.elim (hiX (hRX hiR))
    · simp [hiX, hiR, Finset.mem_sdiff]
  · have hlt_iff : ∀ S : Finset (Fin n), finsetBitmask S < 2 ^ k := fun S ↦
      lt_of_lt_of_le (finsetBitmask_lt S) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [testBit_eq_false_of_lt' (hlt_iff _), testBit_eq_false_of_lt' (hlt_iff _),
      testBit_eq_false_of_lt' (hlt_iff _), Bool.xor_false]

private lemma checkK2Bits_sound {n h : ℕ} {f : ℕ → Bool} {X : Finset (Fin n)} :
    ∀ (k j : ℕ), j + k ≤ n →
      ∀ (rem : ℕ) (R₀ : Finset (Fin n)),
        R₀ ⊆ X →
        (∀ i ∈ R₀, (i : ℕ) < j) →
        R₀.card + rem = h →
        checkK2Bits f (finsetBitmask X) k rem
          (finsetBitmask X / 2 ^ j) (2 ^ j) (finsetBitmask R₀) = true →
        ∃ R ∈ X.powersetCard h,
          f (finsetBitmask R) = true ∧ f (finsetBitmask (X \ R)) = true := by
  intro k
  induction k with
  | zero =>
    intro j _ rem R₀ hR₀X _ hcard hgo
    cases rem with
    | zero =>
      simp only [checkK2Bits] at hgo
      cases h1 : f (finsetBitmask R₀)
      · simp only [h1, Bool.cond_false] at hgo; exact Bool.noConfusion hgo
      · simp only [h1, Bool.cond_true] at hgo
        refine ⟨R₀, Finset.mem_powersetCard.mpr ⟨hR₀X, by omega⟩, h1, ?_⟩
        rwa [finsetBitmask_sdiff_eq_xor hR₀X]
    | succ _ => exact Bool.noConfusion hgo
  | succ k ih =>
    intro j hjk rem R₀ hR₀X hR₀lt hcard hgo
    cases rem with
    | zero =>
      simp only [checkK2Bits] at hgo
      cases h1 : f (finsetBitmask R₀)
      · simp only [h1, Bool.cond_false] at hgo; exact Bool.noConfusion hgo
      · simp only [h1, Bool.cond_true] at hgo
        refine ⟨R₀, Finset.mem_powersetCard.mpr ⟨hR₀X, by omega⟩, h1, ?_⟩
        rwa [finsetBitmask_sdiff_eq_xor hR₀X]
    | succ rem =>
      have hj : j < n := by omega
      have hjR₀ : (⟨j, hj⟩ : Fin n) ∉ R₀ := fun hm ↦ Nat.lt_irrefl j (hR₀lt ⟨j, hj⟩ hm)
      have hR₀lt' : ∀ i ∈ R₀, (i : ℕ) < j + 1 := fun i hi ↦ Nat.lt_succ_of_lt (hR₀lt i hi)
      have hdiv : (finsetBitmask X / 2 ^ j) / 2 = finsetBitmask X / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hmul : 2 ^ j * 2 = 2 ^ (j + 1) := (pow_succ 2 j).symm
      simp only [checkK2Bits] at hgo
      cases hble : Nat.ble (k + 2) (rem + 1)
      · simp only [hble, Bool.cond_false] at hgo
        cases hbit : Nat.beq (finsetBitmask X / 2 ^ j % 2) 1
        · simp only [hbit, Bool.cond_false, hdiv, hmul] at hgo
          exact ih (j + 1) (by omega) (rem + 1) R₀ hR₀X hR₀lt' hcard hgo
        · simp only [hbit, Bool.cond_true, hdiv, hmul] at hgo
          have hjX : (⟨j, hj⟩ : Fin n) ∈ X :=
            (mem_iff_finsetBitmask_bit X ⟨j, hj⟩).mpr (Nat.beq_eq.mp hbit)
          cases htake : checkK2Bits f (finsetBitmask X) k rem
              (finsetBitmask X / 2 ^ (j + 1)) (2 ^ (j + 1)) (finsetBitmask R₀ + 2 ^ j)
          · simp only [htake, Bool.cond_false] at hgo
            exact ih (j + 1) (by omega) (rem + 1) R₀ hR₀X hR₀lt' hcard hgo
          · rw [← finsetBitmask_insert_of_notMem hjR₀] at htake
            refine ih (j + 1) (by omega) rem (insert ⟨j, hj⟩ R₀)
              (Finset.insert_subset_iff.mpr ⟨hjX, hR₀X⟩) ?_
              (by rw [Finset.card_insert_of_notMem hjR₀]; omega) htake
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact Nat.lt_succ_self j
            · exact hR₀lt' i hi'
      · simp [hble] at hgo

/-- Soundness of `allMasksAll` with `checkK2Bits` for `PropertyK2` on `appendixFamily h s t`. -/
theorem propertyK2_of_allMasksAll {h s t : ℕ}
    (hall : allMasksAll (fun x ↦ checkK2Bits (appendixMaskMem s t) x (3 * h - 1) h x 1 0)
      (3 * h - 1) (2 * h) 0 = true) :
    PropertyK2 h (appendixFamily h s t) := by
  let f : ℕ → Bool := appendixMaskMem s t
  have hall' : allMasksAll (fun x ↦ checkK2Bits f x (3 * h - 1) h x 1 0)
      (3 * h - 1) (2 * h) 0 = true := hall
  intro X hX
  have hXcard : X.card = 2 * h := (Finset.mem_powersetCard.mp hX).2
  have hchk := allMasksAll_full_sound hall' hXcard
  have h0 : finsetBitmask (∅ : Finset (Fin (3 * h - 1))) = 0 := by simp [finsetBitmask_def]
  have hchk0 : checkK2Bits f (finsetBitmask X) (3 * h - 1) h
      (finsetBitmask X / 2 ^ 0) (2 ^ 0) (finsetBitmask (∅ : Finset (Fin (3 * h - 1)))) = true := by
    simpa only [pow_zero, Nat.div_one, h0] using hchk
  obtain ⟨R, hRmem, hRK, hSK⟩ := checkK2Bits_sound (n := 3 * h - 1) (h := h) (f := f)
    (3 * h - 1) 0 (by omega) h ∅ (Finset.empty_subset X)
    (fun _ hm ↦ (Finset.notMem_empty _ hm).elim) (by simp) hchk0
  obtain ⟨hRX, hRcard⟩ := Finset.mem_powersetCard.mp hRmem
  refine ⟨R, hRmem, mem_appendixFamily_iff.mpr ⟨hRcard, hRK⟩, mem_appendixFamily_iff.mpr ⟨?_, hSK⟩⟩
  rw [Finset.card_sdiff_of_subset hRX, hXcard, hRcard]
  omega

/-- Popcount of the lowest `k` bits of `x`. -/
def popcountGo : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (x % 2) + popcountGo k (x / 2)

/-- Binary tree of star centers `u` with extension masks `e` and subtree union mask `orE` for
fast union-pruned `PropertyK3` coverage queries. -/
inductive StarPool where
  /-- Empty star pool. -/
  | lf
  /-- Internal node storing center `u`, extension mask `e`, union mask `orE`, and subtrees. -/
  | nd (u e orE : ℕ) (l r : StarPool)

/-- Queries whether any `(u, e)` in the pool is disjoint from `y` and covers `y`, pruning
subtrees whose union mask `orE` fails `(orE &&& y) == y`. -/
def StarPool.any (y : ℕ) : StarPool → Bool
  | .lf => false
  | .nd u e orE l r =>
    bif Nat.beq (Nat.land orE y) y then
      bif (bif Nat.beq (Nat.land u y) 0 then Nat.beq (Nat.land e y) y else false) then true
      else bif l.any y then true
      else r.any y
    else false

/-- Checks that `remE` uses at most `k` bits and every set bit (`bit = 2 ^ j`) satisfies
`f (u + bit) = true`. -/
def checkExtBits (f : ℕ → Bool) (u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, remE, _ => Nat.beq remE 0
  | k + 1, remE, bit =>
    bif Nat.beq (remE % 2) 1 then
      bif f (u + bit) then
        checkExtBits f u k (remE / 2) (bit * 2)
      else false
    else checkExtBits f u k (remE / 2) (bit * 2)

/-- Checks that `(u, e)` is an `(h - 1)`-subset of `Fin n` disjoint from `e` whose set bits in `e`
all satisfy `f (u + bit) = true`. -/
def checkPairValid (f : ℕ → Bool) (n h u e : ℕ) : Bool :=
  bif Nat.ble (u + 1) (1 <<< n) then
    bif Nat.beq (popcountGo n u) (h - 1) then
      bif Nat.beq (Nat.land u e) 0 then
        checkExtBits f u n e 1
      else false
    else false
  else false

/-- Validates every `(u, e)` pair stored in a `StarPool` with respect to `f`. -/
def StarPool.allValid (f : ℕ → Bool) (n h : ℕ) : StarPool → Bool
  | .lf => true
  | .nd u e _ l r =>
    bif checkPairValid f n h u e then
      bif l.allValid f n h then r.allValid f n h else false
    else false

private lemma starPool_any_sound {f : ℕ → Bool} {n h y : ℕ} :
    ∀ {pool : StarPool}, pool.allValid f n h = true → pool.any y = true →
      ∃ u e, checkPairValid f n h u e = true ∧ Nat.land u y = 0 ∧ Nat.land e y = y
  | .lf, _, hany => Bool.noConfusion hany
  | .nd u e orE l r, hval, hany => by
    simp only [StarPool.allValid] at hval
    cases hpv : checkPairValid f n h u e
    · simp only [hpv, Bool.cond_false] at hval; exact Bool.noConfusion hval
    · simp only [hpv, Bool.cond_true] at hval
      cases hlv : l.allValid f n h
      · simp only [hlv, Bool.cond_false] at hval; exact Bool.noConfusion hval
      · simp only [hlv, Bool.cond_true] at hval
        simp only [StarPool.any] at hany
        cases hor : Nat.beq (Nat.land orE y) y
        · simp only [hor, Bool.cond_false] at hany; exact Bool.noConfusion hany
        · simp only [hor, Bool.cond_true] at hany
          cases hu0 : Nat.beq (Nat.land u y) 0
          · simp only [hu0, Bool.cond_false] at hany
            cases hl : l.any y
            · simp only [hl, Bool.cond_false] at hany
              exact starPool_any_sound hval hany
            · exact starPool_any_sound hlv hl
          · simp only [hu0, Bool.cond_true] at hany
            cases hey : Nat.beq (Nat.land e y) y
            · simp only [hey, Bool.cond_false] at hany
              cases hl : l.any y
              · simp only [hl, Bool.cond_false] at hany
                exact starPool_any_sound hval hany
              · exact starPool_any_sound hlv hl
            · exact ⟨u, e, hpv, Nat.beq_eq.mp hu0, Nat.beq_eq.mp hey⟩

private lemma popcountGo_eq_card {n : ℕ} :
    ∀ {k : ℕ} (_ : k ≤ n) (u : ℕ),
      popcountGo k u = #((Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦
        (i : ℕ) < k ∧ (u / 2 ^ (i : ℕ)) % 2 = 1)
  | 0, _, _ => by simp [popcountGo]
  | k + 1, hk, u => by
    have hk' : k < n := hk
    have hdiv : ∀ m : ℕ, (u / 2) / 2 ^ m = u / 2 ^ (m + 1) := fun m ↦ by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    simp only [popcountGo, popcountGo_eq_card (Nat.le_of_lt hk') (u / 2)]
    let F : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun i : Fin n ↦
      (i : ℕ) < k + 1 ∧ (u / 2 ^ (i : ℕ)) % 2 = 1
    let z0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hk⟩
    have hz0_val : (z0 : ℕ) = 0 := rfl
    have hsplit : F.card = #(F.filter (fun i ↦ i = z0)) + #(F.filter (fun i ↦ i ≠ z0)) := by
      simp only [ne_eq]
      exact (Finset.card_filter_add_card_filter_not (s := F) (p := fun i ↦ i = z0)).symm
    have h0 : #(F.filter (fun i ↦ i = z0)) = u % 2 := by
      by_cases hmod : u % 2 = 1
      · have heq : F.filter (fun i ↦ i = z0) = {z0} := by
          ext i
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨⟨by omega, by simp [hz0_val, hmod]⟩, rfl⟩
        rw [heq, Finset.card_singleton, hmod]
      · have heq : F.filter (fun i ↦ i = z0) = ∅ := by
          ext i
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          rintro ⟨_, h1⟩ rfl
          simp only [hz0_val, pow_zero, Nat.div_one] at h1
          exact hmod h1
        rw [heq, Finset.card_empty]
        omega
    have hpos : #(F.filter (fun i ↦ i ≠ z0)) =
        #((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦
          (j : ℕ) < k ∧ ((u / 2) / 2 ^ (j : ℕ)) % 2 = 1) := by
      refine Finset.card_bij (fun i hi ↦ (⟨(i : ℕ) - 1, by omega⟩ : Fin n)) ?_ ?_ ?_
      · intro i hi
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        obtain ⟨⟨hilt, hbit⟩, hne⟩ := hi
        have hne0 : (i : ℕ) ≠ 0 := fun h0' ↦ hne (Fin.ext (h0'.trans hz0_val.symm))
        refine ⟨by omega, ?_⟩
        rw [hdiv, show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
        exact hbit
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hne1 : (i₁ : ℕ) ≠ 0 := fun h0' ↦ hi₁.2 (Fin.ext (h0'.trans hz0_val.symm))
        have hne2 : (i₂ : ℕ) ≠ 0 := fun h0' ↦ hi₂.2 (Fin.ext (h0'.trans hz0_val.symm))
        have hval : (i₁ : ℕ) - 1 = (i₂ : ℕ) - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        let i : Fin n := ⟨(j : ℕ) + 1, by omega⟩
        have hi_ne : i ≠ z0 := fun h ↦ by
          have := congrArg Fin.val h
          simp [i, hz0_val] at this
        refine ⟨i, ?_, Fin.ext (by simp [i])⟩
        simp only [F, i, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨by omega, ?_⟩, hi_ne⟩
        rw [← hdiv]
        exact hj.2
    rw [hsplit, h0, hpos]

private lemma checkExtBits_sound {f : ℕ → Bool} {u e : ℕ} :
    ∀ (k j m : ℕ), m < k →
      checkExtBits f u k (e / 2 ^ j) (2 ^ j) = true →
      (e / 2 ^ (j + m)) % 2 = 1 →
      f (u + 2 ^ (j + m)) = true := by
  intro k
  induction k with
  | zero =>
    intro _ _ hm _ _
    exact absurd hm (Nat.not_lt_zero _)
  | succ k ih =>
    intro j m hm hchk hbit
    cases m with
    | zero =>
      simp only [add_zero] at hbit ⊢
      simp only [checkExtBits, hbit] at hchk
      have hbeq : Nat.beq 1 1 = true := rfl
      simp only [hbeq, Bool.cond_true] at hchk
      cases hmem : f (u + 2 ^ j)
      · simp only [hmem, Bool.cond_false] at hchk; exact Bool.noConfusion hchk
      · rfl
    | succ m =>
      have hdiv : (e / 2 ^ j) / 2 = e / 2 ^ (j + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hmul : 2 ^ j * 2 = 2 ^ (j + 1) := (pow_succ 2 j).symm
      simp only [checkExtBits] at hchk
      have hnext : checkExtBits f u k (e / 2 ^ (j + 1)) (2 ^ (j + 1)) = true := by
        cases hb : Nat.beq (e / 2 ^ j % 2) 1
        · simpa only [hb, Bool.cond_false, hdiv, hmul] using hchk
        · simp only [hb, Bool.cond_true, hdiv, hmul] at hchk
          cases hm' : f (u + 2 ^ j)
          · simp only [hm', Bool.cond_false] at hchk; exact Bool.noConfusion hchk
          · simp only [hm', Bool.cond_true] at hchk; exact hchk
      have hadd : j + (m + 1) = (j + 1) + m := by omega
      rw [hadd] at hbit ⊢
      exact ih (j + 1) m (by omega) hnext hbit

private lemma propertyK3_of_starPool_aux {h : ℕ} (hh : 1 ≤ h) {f : ℕ → Bool} {pool : StarPool}
    (hval : pool.allValid f (3 * h - 1) h = true)
    (hall : allMasksAll (fun y ↦ pool.any y) (3 * h - 1) h 0 = true)
    {Y : Finset (Fin (3 * h - 1))}
    (hY : Y ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h) :
    ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1),
      ∀ y ∈ Y, (insert y U).card = h ∧ f (finsetBitmask (insert y U)) = true := by
  have hYcard : Y.card = h := (Finset.mem_powersetCard.mp hY).2
  have hany := allMasksAll_full_sound hall hYcard
  obtain ⟨u, e, hpv, hland_u, hland_e⟩ := starPool_any_sound hval hany
  simp only [checkPairValid] at hpv
  cases hble : Nat.ble (u + 1) (1 <<< (3 * h - 1))
  · simp only [hble, Bool.cond_false] at hpv; exact Bool.noConfusion hpv
  · simp only [hble, Bool.cond_true] at hpv
    cases hpc : Nat.beq (popcountGo (3 * h - 1) u) (h - 1)
    · simp only [hpc, Bool.cond_false] at hpv; exact Bool.noConfusion hpv
    · simp only [hpc, Bool.cond_true] at hpv
      cases hue : Nat.beq (Nat.land u e) 0
      · simp only [hue, Bool.cond_false] at hpv; exact Bool.noConfusion hpv
      · simp only [hue, Bool.cond_true] at hpv
        have hu_lt : u < 2 ^ (3 * h - 1) := by
          have h1 := Nat.ble_eq.mp hble
          rw [Nat.one_shiftLeft] at h1
          omega
        have hu_pc : popcountGo (3 * h - 1) u = h - 1 := Nat.beq_eq.mp hpc
        let U : Finset (Fin (3 * h - 1)) :=
          Finset.univ.filter fun i : Fin (3 * h - 1) ↦ (u / 2 ^ (i : ℕ)) % 2 = 1
        have hUcard : U.card = h - 1 := by
          rw [← hu_pc, popcountGo_eq_card le_rfl u]
          congr 1
          ext i
          simp [U]
        have hUmask : finsetBitmask U = u := by
          apply Nat.eq_of_testBit_eq
          intro k
          by_cases hkn : k < 3 * h - 1
          · let i : Fin (3 * h - 1) := ⟨k, hkn⟩
            have hi_iff : (finsetBitmask U / 2 ^ k) % 2 = 1 ↔ (u / 2 ^ k) % 2 = 1 := by
              rw [← mem_iff_finsetBitmask_bit U i]
              simp [U, i]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              decide_eq_decide]
            exact hi_iff
          · have hU_lt : finsetBitmask U < 2 ^ k :=
              lt_of_lt_of_le (finsetBitmask_lt U) (Nat.pow_le_pow_right (by decide) (by omega))
            have hu_lt' : u < 2 ^ k :=
              lt_of_lt_of_le hu_lt (Nat.pow_le_pow_right (by decide) (by omega))
            rw [testBit_eq_false_of_lt' hU_lt, testBit_eq_false_of_lt' hu_lt']
        have hUY : U ⊆ Finset.univ \ Y := by
          intro i hiU
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiY ↦ ?_⟩
          have hbu : u.testBit (i : ℕ) = true := by
            rw [← hUmask, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
            exact (mem_iff_finsetBitmask_bit U i).mp hiU
          have hby : (finsetBitmask Y).testBit (i : ℕ) = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
            exact (mem_iff_finsetBitmask_bit Y i).mp hiY
          have h0 := congrArg (fun m : ℕ ↦ m.testBit (i : ℕ)) hland_u
          change (u &&& finsetBitmask Y).testBit (i : ℕ) = (0 : ℕ).testBit (i : ℕ) at h0
          rw [Nat.testBit_and, hbu, hby] at h0
          simp at h0
        refine ⟨U, Finset.mem_powersetCard.mpr ⟨hUY, hUcard⟩, fun y hyY ↦ ?_⟩
        have hby : (finsetBitmask Y).testBit (y : ℕ) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          exact (mem_iff_finsetBitmask_bit Y y).mp hyY
        have hbe : e.testBit (y : ℕ) = true := by
          have heq := congrArg (fun m : ℕ ↦ m.testBit (y : ℕ)) hland_e
          change (e &&& finsetBitmask Y).testBit (y : ℕ) = (finsetBitmask Y).testBit (y : ℕ) at heq
          rw [Nat.testBit_and, hby, Bool.and_true] at heq
          exact heq
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbe
        have hmemK : f (u + 2 ^ (y : ℕ)) = true := by
          simpa using checkExtBits_sound (3 * h - 1) 0 (y : ℕ) y.2
            (by simpa using hpv) (by simpa using hbe)
        have hynotU : y ∉ U := fun hyU ↦ (Finset.mem_sdiff.mp (hUY hyU)).2 hyY
        refine ⟨by rw [Finset.card_insert_of_notMem hynotU, hUcard]; omega, ?_⟩
        rwa [finsetBitmask_insert_of_notMem hynotU, hUmask]

/-- Soundness of `StarPool` coverage for `PropertyK3` on `appendixFamily h s t`. -/
theorem propertyK3_of_starPool {h s t : ℕ} (hh : 1 ≤ h) {pool : StarPool}
    (hval : pool.allValid (appendixMaskMem s t) (3 * h - 1) h = true)
    (hall : allMasksAll (fun y ↦ pool.any y) (3 * h - 1) h 0 = true) :
    PropertyK3 h (appendixFamily h s t) := by
  intro Y hY
  obtain ⟨U, hU, hcov⟩ := propertyK3_of_starPool_aux hh hval hall hY
  exact ⟨U, hU, fun y hy ↦ mem_appendixFamily_iff.mpr (hcov y hy)⟩

end PropertyCheckers

section FastRecEvaluators

/-- Direct `Nat.rec` formulation of `allMasksAll` avoiding `brecOn` tuple allocation during
kernel reduction. -/
noncomputable def recAll (p : ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
    (fun rem acc ↦ Nat.rec (motive := fun _ ↦ Bool) (p acc) (fun _ _ ↦ true) rem)
    (fun k ih rem acc ↦
      Nat.rec (motive := fun _ ↦ Bool) (p acc)
        (fun r _ ↦
          bif Nat.ble (k + 2) (r + 1) then true
          else bif ih (r + 1) acc then ih r (acc + (1 <<< k))
          else false)
        rem)
    k

private lemma recAll_eq (p : ℕ → Bool) :
    ∀ (k rem acc : ℕ), recAll p k rem acc = allMasksAll p k rem acc
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | k + 1, r + 1, acc => by
    change (bif Nat.ble (k + 2) (r + 1) then true
        else bif recAll p k (r + 1) acc then recAll p k r (acc + (1 <<< k)) else false) =
      (bif Nat.ble (k + 2) (r + 1) then true
        else bif allMasksAll p k (r + 1) acc then
          allMasksAll p k r (acc + (1 <<< k)) else false)
    rw [recAll_eq p k (r + 1) acc, recAll_eq p k r (acc + (1 <<< k))]

/-- Unconditional single-bit combinator lifting `recAll` from `k` bits to `k + 1` bits. -/
theorem recAll_step {p : ℕ → Bool} {k r acc : ℕ}
    (h0 : recAll p k (r + 1) acc = true)
    (h1 : recAll p k r (acc + (1 <<< k)) = true) :
    recAll p (k + 1) (r + 1) acc = true := by
  rw [recAll_eq] at h0 h1 ⊢
  exact allMasksAll_step h0 h1

/-- Direct `Nat.rec` formulation of `allMasksCount` avoiding `brecOn` tuple allocation during
kernel reduction. -/
noncomputable def recCount (p : ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
    (fun rem acc ↦ Nat.rec (motive := fun _ ↦ ℕ) (bif p acc then 1 else 0) (fun _ _ ↦ 0) rem)
    (fun k ih rem acc ↦
      Nat.rec (motive := fun _ ↦ ℕ) (bif p acc then 1 else 0)
        (fun r _ ↦
          bif Nat.ble (k + 2) (r + 1) then 0
          else ih (r + 1) acc + ih r (acc + (1 <<< k)))
        rem)
    k

private lemma recCount_eq (p : ℕ → Bool) :
    ∀ (k rem acc : ℕ), recCount p k rem acc = allMasksCount p k rem acc
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | k + 1, r + 1, acc => by
    change (bif Nat.ble (k + 2) (r + 1) then 0
        else recCount p k (r + 1) acc + recCount p k r (acc + (1 <<< k))) =
      (bif Nat.ble (k + 2) (r + 1) then 0
        else allMasksCount p k (r + 1) acc + allMasksCount p k r (acc + (1 <<< k)))
    rw [recCount_eq p k (r + 1) acc, recCount_eq p k r (acc + (1 <<< k))]

/-- Unconditional single-bit combinator lifting `recCount` from `k` bits to `k + 1` bits. -/
theorem recCount_step {p : ℕ → Bool} {k r acc c0 c1 c : ℕ}
    (h0 : recCount p k (r + 1) acc = c0)
    (h1 : recCount p k r (acc + (1 <<< k)) = c1)
    (hc : c0 + c1 = c) :
    recCount p (k + 1) (r + 1) acc = c := by
  rw [recCount_eq] at h0 h1 ⊢
  exact allMasksCount_step h0 h1 hc

/-- Full-range cardinality formula for `appendixFamily h s t` via `recCount`. -/
theorem card_appendixFamily_of_recCount {h s t c : ℕ}
    (hcnt : recCount (appendixMaskMem s t) (3 * h - 1) h 0 = c) :
    (appendixFamily h s t).card = c := by
  let f : ℕ → Bool := appendixMaskMem s t
  have hcnt' : recCount f (3 * h - 1) h 0 = c := hcnt
  rw [recCount_eq] at hcnt'
  exact card_appendixFamily_of_allMasksCount hcnt'

/-- Direct `Nat.rec` formulation of `checkK1Bits`. -/
noncomputable def recK1 (f : ℕ → Bool) (a k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
    (fun _ _ ↦ false)
    (fun _ ih remA bit ↦
      bif Nat.beq (remA % 2) 0 then
        bif f (a + bit) then ih (remA / 2) (bit * 2)
        else true
      else ih (remA / 2) (bit * 2))
    k

private lemma recK1_eq (f : ℕ → Bool) (a : ℕ) :
    ∀ (k remA bit : ℕ), recK1 f a k remA bit = checkK1Bits f a k remA bit
  | 0, _, _ => rfl
  | k + 1, remA, bit => by
    change (bif Nat.beq (remA % 2) 0 then
        bif f (a + bit) then recK1 f a k (remA / 2) (bit * 2) else true
      else recK1 f a k (remA / 2) (bit * 2)) =
      (bif Nat.beq (remA % 2) 0 then
        bif f (a + bit) then checkK1Bits f a k (remA / 2) (bit * 2) else true
      else checkK1Bits f a k (remA / 2) (bit * 2))
    rw [recK1_eq f a k (remA / 2) (bit * 2)]

/-- Soundness of `recAll` with `recK1` for `PropertyK1` on `appendixFamily h s t`. -/
theorem propertyK1_of_recAll {h s t : ℕ}
    (hall : recAll (fun a ↦ recK1 (appendixMaskMem s t) a (3 * h - 1) a 1)
      (3 * h - 1) (h - 1) 0 = true) :
    PropertyK1 h (appendixFamily h s t) := by
  let f : ℕ → Bool := appendixMaskMem s t
  have hall' : recAll (fun a ↦ recK1 f a (3 * h - 1) a 1) (3 * h - 1) (h - 1) 0 = true := hall
  have hfun : (fun a ↦ recK1 f a (3 * h - 1) a 1) =
      (fun a ↦ checkK1Bits f a (3 * h - 1) a 1) :=
    funext fun a ↦ recK1_eq f a (3 * h - 1) a 1
  rw [hfun, recAll_eq] at hall'
  exact propertyK1_of_allMasksAll hall'

/-- Direct `Nat.rec` formulation of `checkK2Bits`. -/
noncomputable def recK2 (f : ℕ → Bool) (x k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ → Bool)
    (fun rem _ _ r ↦ Nat.rec (motive := fun _ ↦ Bool)
      (bif f r then f (Nat.xor x r) else false) (fun _ _ ↦ false) rem)
    (fun k ih rem remX bit r ↦
      Nat.rec (motive := fun _ ↦ Bool) (bif f r then f (Nat.xor x r) else false)
        (fun rem _ ↦
          bif Nat.ble (k + 2) (rem + 1) then false
          else bif Nat.beq (remX % 2) 1 then
            bif ih rem (remX / 2) (bit * 2) (r + bit) then true
            else ih (rem + 1) (remX / 2) (bit * 2) r
          else ih (rem + 1) (remX / 2) (bit * 2) r)
        rem)
    k

private lemma recK2_eq (f : ℕ → Bool) (x : ℕ) :
    ∀ (k rem remX bit r : ℕ), recK2 f x k rem remX bit r = checkK2Bits f x k rem remX bit r
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, _, _ => rfl
  | _ + 1, 0, _, _, _ => rfl
  | k + 1, rem + 1, remX, bit, r => by
    change (bif Nat.ble (k + 2) (rem + 1) then false
        else bif Nat.beq (remX % 2) 1 then
          bif recK2 f x k rem (remX / 2) (bit * 2) (r + bit) then true
          else recK2 f x k (rem + 1) (remX / 2) (bit * 2) r
        else recK2 f x k (rem + 1) (remX / 2) (bit * 2) r) =
      (bif Nat.ble (k + 2) (rem + 1) then false
        else bif Nat.beq (remX % 2) 1 then
          bif checkK2Bits f x k rem (remX / 2) (bit * 2) (r + bit) then true
          else checkK2Bits f x k (rem + 1) (remX / 2) (bit * 2) r
        else checkK2Bits f x k (rem + 1) (remX / 2) (bit * 2) r)
    rw [recK2_eq f x k rem (remX / 2) (bit * 2) (r + bit),
      recK2_eq f x k (rem + 1) (remX / 2) (bit * 2) r]

/-- Soundness of `recAll` with `recK2` for `PropertyK2` on `appendixFamily h s t`. -/
theorem propertyK2_of_recAll {h s t : ℕ}
    (hall : recAll (fun x ↦ recK2 (appendixMaskMem s t) x (3 * h - 1) h x 1 0)
      (3 * h - 1) (2 * h) 0 = true) :
    PropertyK2 h (appendixFamily h s t) := by
  let f : ℕ → Bool := appendixMaskMem s t
  have hall' : recAll (fun x ↦ recK2 f x (3 * h - 1) h x 1 0) (3 * h - 1) (2 * h) 0 = true := hall
  have hfun : (fun x ↦ recK2 f x (3 * h - 1) h x 1 0) =
      (fun x ↦ checkK2Bits f x (3 * h - 1) h x 1 0) :=
    funext fun x ↦ recK2_eq f x (3 * h - 1) h x 1 0
  rw [hfun, recAll_eq] at hall'
  exact propertyK2_of_allMasksAll hall'

/-- Direct `StarPool.rec` formulation of `StarPool.any` avoiding `StarPool.brecOn` tuple
allocation during kernel reduction. -/
noncomputable def recAny (pool : StarPool) : ℕ → Bool :=
  StarPool.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ false)
    (fun u e orE _ _ ihl ihr y ↦
      bif Nat.beq (Nat.land orE y) y then
        bif (bif Nat.beq (Nat.land u y) 0 then Nat.beq (Nat.land e y) y else false) then true
        else bif ihl y then true
        else ihr y
      else false)
    pool

private lemma recAny_eq : ∀ (pool : StarPool) (y : ℕ), recAny pool y = pool.any y
  | .lf, _ => rfl
  | .nd u e orE l r, y => by
    change (bif Nat.beq (Nat.land orE y) y then
        bif (bif Nat.beq (Nat.land u y) 0 then Nat.beq (Nat.land e y) y else false) then true
        else bif recAny l y then true else recAny r y
      else false) =
      (bif Nat.beq (Nat.land orE y) y then
        bif (bif Nat.beq (Nat.land u y) 0 then Nat.beq (Nat.land e y) y else false) then true
        else bif l.any y then true else r.any y
      else false)
    rw [recAny_eq l y, recAny_eq r y]

/-- Soundness of `recAll` and `recAny` for `PropertyK3` on `appendixFamily h s t`. -/
theorem propertyK3_of_recAll {h s t : ℕ} (hh : 1 ≤ h) {pool : StarPool}
    (hval : pool.allValid (appendixMaskMem s t) (3 * h - 1) h = true)
    (hall : recAll (recAny pool) (3 * h - 1) h 0 = true) :
    PropertyK3 h (appendixFamily h s t) := by
  have hfun : recAny pool = fun y ↦ pool.any y := funext (recAny_eq pool)
  rw [hfun, recAll_eq] at hall
  exact propertyK3_of_starPool hh hval hall

end FastRecEvaluators

end Papers.arxiv_2604_24412

end

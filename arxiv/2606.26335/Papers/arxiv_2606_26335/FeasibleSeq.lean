module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Anna Johnsen-Yu, "Embedding
   Equitable Rectangles", arXiv:2606.26335, https://arxiv.org/abs/2606.26335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26335.Defs

import Mathlib.Tactic.Linarith

/-!
# Saturation Counters, Feasible Sequences, and Degree Targets

Formalizes free/forced symbols, unsaturated-row/column counters (`etaRow`, `etaCol`,
`etaSymRow`, `etaSymCol`), feasible sequences (`IsFeasibleSeq`), and degree targets (`fSeq`) for
Bahmanian and Johnsen-Yu, *Embedding Equitable Rectangles* (`arXiv:2606.26335`).

## Source correspondence

Corresponds to Section 1 (`arXiv_Embedding_Equitable_Rectangles.tex:176-205`) of
`arXiv:2606.26335`.
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

section Saturation

/-- Number of free (`¬ n ∣ ρ ℓ`), `ℓ`-unsaturated rows `i ∈ I` of `M`
(`arXiv_Embedding_Equitable_Rectangles.tex:177-178`). Returns `0` for forced symbols `n ∣ ρ ℓ`. -/
def etaRow {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (ℓ : Fin k) : ℕ :=
  if n ∣ ρ ℓ then 0 else (I.filter fun i ↦ (rowCount M i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card

lemma etaRow_def {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (ℓ : Fin k) :
    etaRow n ρ M I ℓ =
      if n ∣ ρ ℓ then 0
      else (I.filter fun i ↦ (rowCount M i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card := (rfl)

/-- Number of free (`¬ n ∣ ρ ℓ`), `ℓ`-unsaturated columns `j ∈ J` of `M`. Returns `0` for forced
symbols `n ∣ ρ ℓ`. -/
def etaCol {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (J : Finset (Fin s)) (ℓ : Fin k) : ℕ :=
  if n ∣ ρ ℓ then 0 else (J.filter fun j ↦ (colCount M j ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card

lemma etaCol_def {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (J : Finset (Fin s)) (ℓ : Fin k) :
    etaCol n ρ M J ℓ =
      if n ∣ ρ ℓ then 0
      else (J.filter fun j ↦ (colCount M j ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card := (rfl)

/-- Number of free symbols `ℓ ∈ K` that are unsaturated in row `i` (`η_K(i)`,
`arXiv_Embedding_Equitable_Rectangles.tex:179`). -/
def etaSymRow {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (i : Fin r) : ℕ :=
  (K.filter fun ℓ ↦ ¬ n ∣ ρ ℓ ∧ (rowCount M i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card

lemma etaSymRow_def {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (i : Fin r) :
    etaSymRow n ρ M K i =
      (K.filter fun ℓ ↦ ¬ n ∣ ρ ℓ ∧ (rowCount M i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card := (rfl)

/-- Number of free symbols `ℓ ∈ K` that are unsaturated in column `j` (`η_K(j)`,
`arXiv_Embedding_Equitable_Rectangles.tex:179`). -/
def etaSymCol {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (j : Fin s) : ℕ :=
  (K.filter fun ℓ ↦ ¬ n ∣ ρ ℓ ∧ (colCount M j ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card

lemma etaSymCol_def {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (j : Fin s) :
    etaSymCol n ρ M K j =
      (K.filter fun ℓ ↦ ¬ n ∣ ρ ℓ ∧ (colCount M j ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉).card := (rfl)

@[simp]
theorem etaRow_of_dvd {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) {ℓ : Fin k} (hd : n ∣ ρ ℓ) : etaRow n ρ M I ℓ = 0 := by
  simp [etaRow_def, hd]

@[simp]
theorem etaCol_of_dvd {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (J : Finset (Fin s)) {ℓ : Fin k} (hd : n ∣ ρ ℓ) : etaCol n ρ M J ℓ = 0 := by
  simp [etaCol_def, hd]

@[simp]
theorem etaRow_empty {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (ℓ : Fin k) : etaRow n ρ M ∅ ℓ = 0 := by
  simp [etaRow_def]

@[simp]
theorem etaCol_empty {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (ℓ : Fin k) : etaCol n ρ M ∅ ℓ = 0 := by
  simp [etaCol_def]

theorem etaRow_eq_sum {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (ℓ : Fin k) :
    etaRow n ρ M I ℓ = ∑ i ∈ I, etaRow n ρ M {i} ℓ := by
  by_cases hd : n ∣ ρ ℓ
  · simp [hd]
  · simp only [etaRow_def, hd, ↓reduceIte, Finset.card_filter, Finset.sum_singleton]

theorem etaCol_eq_sum {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (J : Finset (Fin s)) (ℓ : Fin k) :
    etaCol n ρ M J ℓ = ∑ j ∈ J, etaCol n ρ M {j} ℓ := by
  by_cases hd : n ∣ ρ ℓ
  · simp [hd]
  · simp only [etaCol_def, hd, ↓reduceIte, Finset.card_filter, Finset.sum_singleton]

theorem etaSymRow_eq_sum {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (i : Fin r) :
    etaSymRow n ρ M K i = ∑ ℓ ∈ K, etaRow n ρ M {i} ℓ := by
  rw [etaSymRow_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [etaRow_def]
  by_cases hd : n ∣ ρ ℓ
  · simp [hd]
  · simp only [hd, not_false_eq_true, true_and, ↓reduceIte, Finset.card_filter,
      Finset.sum_singleton]

theorem etaSymCol_eq_sum {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (K : Finset (Fin k)) (j : Fin s) :
    etaSymCol n ρ M K j = ∑ ℓ ∈ K, etaCol n ρ M {j} ℓ := by
  rw [etaSymCol_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [etaCol_def]
  by_cases hd : n ∣ ρ ℓ
  · simp [hd]
  · simp only [hd, not_false_eq_true, true_and, ↓reduceIte, Finset.card_filter,
      Finset.sum_singleton]

theorem etaRow_singleton_le_one {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (i : Fin r) (ℓ : Fin k) : etaRow n ρ M {i} ℓ ≤ 1 := by
  rw [etaRow_def]
  split_ifs
  · exact Nat.zero_le 1
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton i)

theorem etaCol_singleton_le_one {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (j : Fin s) (ℓ : Fin k) : etaCol n ρ M {j} ℓ ≤ 1 := by
  rw [etaCol_def]
  split_ifs
  · exact Nat.zero_le 1
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton j)

theorem etaRow_le_card {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (I : Finset (Fin r)) (ℓ : Fin k) : etaRow n ρ M I ℓ ≤ I.card := by
  rw [etaRow_def]
  split_ifs
  · exact Nat.zero_le _
  · exact Finset.card_filter_le _ _

theorem etaCol_le_card {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (J : Finset (Fin s)) (ℓ : Fin k) : etaCol n ρ M J ℓ ≤ J.card := by
  rw [etaCol_def]
  split_ifs
  · exact Nat.zero_le _
  · exact Finset.card_filter_le _ _

theorem etaRow_mono {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    {I₁ I₂ : Finset (Fin r)} (hI : I₁ ⊆ I₂) (ℓ : Fin k) :
    etaRow n ρ M I₁ ℓ ≤ etaRow n ρ M I₂ ℓ := by
  rw [etaRow_def, etaRow_def]
  split_ifs
  · exact le_rfl
  · exact Finset.card_le_card (Finset.filter_subset_filter _ hI)

theorem etaCol_mono {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    {J₁ J₂ : Finset (Fin s)} (hJ : J₁ ⊆ J₂) (ℓ : Fin k) :
    etaCol n ρ M J₁ ℓ ≤ etaCol n ρ M J₂ ℓ := by
  rw [etaCol_def, etaCol_def]
  split_ifs
  · exact le_rfl
  · exact Finset.card_le_card (Finset.filter_subset_filter _ hJ)

/-- When a row `i` satisfies `⌊ρ ℓ / n⌋ ≤ rowCount M i ℓ ≤ ⌈ρ ℓ / n⌉` (`n > 0`),
`(rowCount M i ℓ : ℤ) = ⌈ρ ℓ / n⌉ - etaRow n ρ M {i} ℓ`. -/
theorem rowCount_eq_ceil_sub_etaRow_singleton {r s k : ℕ} {n : ℕ} (hn : 0 < n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k} {i : Fin r} {ℓ : Fin k}
    (hlo : ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ))
    (hhi : (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) :
    (rowCount M i ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉ - etaRow n ρ M {i} ℓ := by
  by_cases hd : n ∣ ρ ℓ
  · have hce := ceil_rat_div_eq_floor_of_dvd hn hd
    simp only [etaRow_of_dvd _ _ _ _ hd, Nat.cast_zero, sub_zero]
    omega
  · have hce := ceil_rat_div_eq_floor_add_one_of_not_dvd hn hd
    rw [etaRow_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    by_cases hlt : (rowCount M i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉
    · have hf : ({i} : Finset (Fin r)).filter
          (fun i' ↦ (rowCount M i' ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉) = {i} :=
        Finset.filter_true_of_mem fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hlt
      rw [hf, Finset.card_singleton]
      omega
    · have hf : ({i} : Finset (Fin r)).filter
          (fun i' ↦ (rowCount M i' ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉) = ∅ :=
        Finset.filter_false_of_mem fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hlt
      rw [hf, Finset.card_empty]
      omega

/-- Column analogue of `rowCount_eq_ceil_sub_etaRow_singleton`. -/
theorem colCount_eq_ceil_sub_etaCol_singleton {r s k : ℕ} {n : ℕ} (hn : 0 < n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k} {j : Fin s} {ℓ : Fin k}
    (hlo : ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ))
    (hhi : (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) :
    (colCount M j ℓ : ℤ) = ⌈(ρ ℓ : ℚ) / n⌉ - etaCol n ρ M {j} ℓ := by
  by_cases hd : n ∣ ρ ℓ
  · have hce := ceil_rat_div_eq_floor_of_dvd hn hd
    simp only [etaCol_of_dvd _ _ _ _ hd, Nat.cast_zero, sub_zero]
    omega
  · have hce := ceil_rat_div_eq_floor_add_one_of_not_dvd hn hd
    rw [etaCol_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    by_cases hlt : (colCount M j ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉
    · have hf : ({j} : Finset (Fin s)).filter
          (fun j' ↦ (colCount M j' ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉) = {j} :=
        Finset.filter_true_of_mem fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hlt
      rw [hf, Finset.card_singleton]
      omega
    · have hf : ({j} : Finset (Fin s)).filter
          (fun j' ↦ (colCount M j' ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / n⌉) = ∅ :=
        Finset.filter_false_of_mem fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hlt
      rw [hf, Finset.card_empty]
      omega

end Saturation

section FeasibleSequences

/-- A pair `(a, b) : (Fin k → ℕ) × (Fin k → ℕ)` is a **feasible sequence** with respect to
`(n, ρ, M)` (`arXiv_Embedding_Equitable_Rectangles.tex:180-197`). -/
def IsFeasibleSeq {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (a b : Fin k → ℕ) : Prop :=
  (∀ ℓ : Fin k,
    (ρ ℓ : ℤ) - (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (a ℓ : ℤ)) ∧
  (∀ ℓ : Fin k,
    (ρ ℓ : ℤ) - (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (b ℓ : ℤ)) ∧
  (∀ ℓ : Fin k,
    (a ℓ : ℤ) ≤ min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ) -
      (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋) ∧
  (∀ ℓ : Fin k,
    (b ℓ : ℤ) ≤ min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ) -
      (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋) ∧
  (∀ ℓ : Fin k,
    (ρ ℓ : ℤ) - totalCount M ℓ - (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤
      (a ℓ : ℤ) + b ℓ) ∧
  (∑ ℓ : Fin k, (a ℓ : ℤ) =
    ((n : ℤ) - r) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋)) ∧
  (∑ ℓ : Fin k, (b ℓ : ℤ) =
    ((n : ℤ) - s) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋))

lemma isFeasibleSeq_def {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ) (M : Fin r → Fin s → Fin k)
    (a b : Fin k → ℕ) :
    IsFeasibleSeq n ρ M a b =
      ((∀ ℓ : Fin k,
        (ρ ℓ : ℤ) - (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (a ℓ : ℤ)) ∧
      (∀ ℓ : Fin k,
        (ρ ℓ : ℤ) - (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (b ℓ : ℤ)) ∧
      (∀ ℓ : Fin k,
        (a ℓ : ℤ) ≤ min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ) -
          (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋) ∧
      (∀ ℓ : Fin k,
        (b ℓ : ℤ) ≤ min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ) -
          (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋) ∧
      (∀ ℓ : Fin k,
        (ρ ℓ : ℤ) - totalCount M ℓ - (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤
          (a ℓ : ℤ) + b ℓ) ∧
      (∑ ℓ : Fin k, (a ℓ : ℤ) =
        ((n : ℤ) - r) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋)) ∧
      (∑ ℓ : Fin k, (b ℓ : ℤ) =
        ((n : ℤ) - s) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋))) := (rfl)

@[simp, grind =]
lemma isFeasibleSeq_iff {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {a b : Fin k → ℕ} :
    IsFeasibleSeq n ρ M a b ↔
      (∀ ℓ : Fin k,
        (ρ ℓ : ℤ) - (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (a ℓ : ℤ)) ∧
      (∀ ℓ : Fin k,
        (ρ ℓ : ℤ) - (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ (b ℓ : ℤ)) ∧
      (∀ ℓ : Fin k,
        (a ℓ : ℤ) ≤ min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ) -
          (r : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / n⌋) ∧
      (∀ ℓ : Fin k,
        (b ℓ : ℤ) ≤ min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉) ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ) -
          (s : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ - ((n : ℤ) - s) * ⌊(ρ ℓ : ℚ) / n⌋) ∧
      (∀ ℓ : Fin k,
        (ρ ℓ : ℤ) - totalCount M ℓ - (2 * (n : ℤ) - r - s) * ⌊(ρ ℓ : ℚ) / n⌋ ≤
          (a ℓ : ℤ) + b ℓ) ∧
      (∑ ℓ : Fin k, (a ℓ : ℤ) =
        ((n : ℤ) - r) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋)) ∧
      (∑ ℓ : Fin k, (b ℓ : ℤ) =
        ((n : ℤ) - s) * ((n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋)) := Iff.rfl

/-- Degree target `f_t(ℓ) = r_t ⌈ρ_ℓ/n⌉ + (n - r_t) ⌊ρ_ℓ/n⌋ - ρ_ℓ + a_{ℓ t}`
(`arXiv_Embedding_Equitable_Rectangles.tex:200-205`). -/
def fSeq {k : ℕ} (r_t n : ℕ) (ρ : Fin k → ℕ) (a_t : Fin k → ℕ) (ℓ : Fin k) : ℤ :=
  (r_t : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ + ((n : ℤ) - r_t) * ⌊(ρ ℓ : ℚ) / n⌋ - (ρ ℓ : ℤ) + a_t ℓ

lemma fSeq_def {k : ℕ} (r_t n : ℕ) (ρ : Fin k → ℕ) (a_t : Fin k → ℕ) (ℓ : Fin k) :
    fSeq r_t n ρ a_t ℓ =
      (r_t : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ + ((n : ℤ) - r_t) * ⌊(ρ ℓ : ℚ) / n⌋ - (ρ ℓ : ℤ) + a_t ℓ := (rfl)

theorem fSeq_one_nonneg {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {a b : Fin k → ℕ} (h : IsFeasibleSeq n ρ M a b) (ℓ : Fin k) :
    0 ≤ fSeq r n ρ a ℓ := by
  have h1 := (isFeasibleSeq_iff.mp h).1 ℓ
  rw [fSeq_def]
  linarith

theorem fSeq_two_nonneg {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {a b : Fin k → ℕ} (h : IsFeasibleSeq n ρ M a b) (ℓ : Fin k) :
    0 ≤ fSeq s n ρ b ℓ := by
  have h2 := (isFeasibleSeq_iff.mp h).2.1 ℓ
  rw [fSeq_def]
  linarith

theorem fSeq_one_le_etaRow {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {a b : Fin k → ℕ} (h : IsFeasibleSeq n ρ M a b) (ℓ : Fin k) :
    fSeq r n ρ a ℓ ≤ etaRow n ρ M Finset.univ ℓ := by
  have h3 := (isFeasibleSeq_iff.mp h).2.2.1 ℓ
  rw [fSeq_def]
  have hm := min_le_right ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉)
    ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ)
  linarith

theorem fSeq_two_le_etaCol {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {a b : Fin k → ℕ} (h : IsFeasibleSeq n ρ M a b) (ℓ : Fin k) :
    fSeq s n ρ b ℓ ≤ etaCol n ρ M Finset.univ ℓ := by
  have h4 := (isFeasibleSeq_iff.mp h).2.2.2.1 ℓ
  rw [fSeq_def]
  have hm := min_le_right ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉)
    ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ)
  linarith

theorem IsFeasibleSeq.a_le_sub {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {a b : Fin k → ℕ} (h : IsFeasibleSeq n ρ M a b) (ℓ : Fin k) :
    (a ℓ : ℤ) ≤ ((n : ℤ) - r) * (⌈(ρ ℓ : ℚ) / n⌉ - ⌊(ρ ℓ : ℚ) / n⌋) := by
  have h3 := (isFeasibleSeq_iff.mp h).2.2.1 ℓ
  have hm := min_le_left ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉)
    ((ρ ℓ : ℤ) + etaRow n ρ M Finset.univ ℓ)
  linarith

theorem IsFeasibleSeq.b_le_sub {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k}
    {a b : Fin k → ℕ} (h : IsFeasibleSeq n ρ M a b) (ℓ : Fin k) :
    (b ℓ : ℤ) ≤ ((n : ℤ) - s) * (⌈(ρ ℓ : ℚ) / n⌉ - ⌊(ρ ℓ : ℚ) / n⌋) := by
  have h4 := (isFeasibleSeq_iff.mp h).2.2.2.1 ℓ
  have hm := min_le_left ((n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉)
    ((ρ ℓ : ℤ) + etaCol n ρ M Finset.univ ℓ)
  linarith

theorem IsFeasibleSeq.a_forced_eq_zero {r s k : ℕ} {n : ℕ} (hn : 0 < n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k} {a b : Fin k → ℕ}
    (h : IsFeasibleSeq n ρ M a b) {ℓ : Fin k} (hd : n ∣ ρ ℓ) : a ℓ = 0 := by
  have hle := h.a_le_sub ℓ
  rw [ceil_rat_div_eq_floor_of_dvd hn hd, sub_self, mul_zero] at hle
  omega

theorem IsFeasibleSeq.b_forced_eq_zero {r s k : ℕ} {n : ℕ} (hn : 0 < n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k} {a b : Fin k → ℕ}
    (h : IsFeasibleSeq n ρ M a b) {ℓ : Fin k} (hd : n ∣ ρ ℓ) : b ℓ = 0 := by
  have hle := h.b_le_sub ℓ
  rw [ceil_rat_div_eq_floor_of_dvd hn hd, sub_self, mul_zero] at hle
  omega

theorem IsFeasibleSeq.a_eq_zero_of_r_eq {s k n : ℕ}
    {ρ : Fin k → ℕ} {M : Fin n → Fin s → Fin k} {a b : Fin k → ℕ}
    (h : IsFeasibleSeq n ρ M a b) (ℓ : Fin k) : a ℓ = 0 := by
  have hle := h.a_le_sub ℓ
  rw [sub_self, zero_mul] at hle
  omega

theorem IsFeasibleSeq.b_eq_zero_of_s_eq {r k n : ℕ}
    {ρ : Fin k → ℕ} {M : Fin r → Fin n → Fin k} {a b : Fin k → ℕ}
    (h : IsFeasibleSeq n ρ M a b) (ℓ : Fin k) : b ℓ = 0 := by
  have hle := h.b_le_sub ℓ
  rw [sub_self, zero_mul] at hle
  omega

end FeasibleSequences

end Papers.arxiv_2606_26335

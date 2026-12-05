module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24693.BalanceConstruction

/-!
# Active Edge-Color Cardinality Bounds for Balanced Wang Tile Sets

This module establishes the zero-offset (`y₀ = z₀ = 0`) finite edge-color enclosures
`balZeroHZeros`, `balZeroHOnes`, `balZeroVZeros`, `balZeroVOnes` and sharp active edge-color
cardinality upper bounds (`#I₀, #I₁, #J₀, #J₁`) for the balanced Wang tile construction in terms of
the side-interpolation points $P, Q, R, S$ of the quadrilateral $ABDC$.

## Main declarations

* `balZeroHZeros`, `balZeroHOnes`, `balZeroVZeros`, `balZeroVOnes`:
  sharp finite `Finset` enclosures for horizontal and vertical unstriped and striped edge colors at
  zero initial offsets `y₀ = z₀ = 0`.
* `balActiveHZeros`, `balActiveHOnes`, `balActiveVZeros`, `balActiveVOnes`,
  `natCard_balActiveHZeros_le`, `natCard_balActiveHOnes_le`, `natCard_balActiveVZeros_le`,
  `natCard_balActiveVOnes_le`, `natCard_activeColors_balStripedSet_zero_le`,
  `balDefaultTiling_zero_west_mem`, `balDefaultTiling_zero_south_mem`:
  active horizontal and vertical edge-color sets of `balStripedSet A B C D α β 0 0` and their
  sharp cardinality upper bounds.

## Source correspondence

* `main.tex`:
  - :
    `balZeroHZeros`, `balZeroHOnes`, `balZeroVZeros`, `balZeroVOnes`, `balActiveHZeros`,
    `balActiveHOnes`, `balActiveVZeros`, `balActiveVOnes`, `finite_balActiveHZeros`,
    `finite_balActiveHOnes`, `finite_balActiveVZeros`, `finite_balActiveVOnes`,
    `natCard_balActiveHZeros_le`, `natCard_balActiveHOnes_le`, `natCard_balActiveVZeros_le`,
    `natCard_balActiveVOnes_le`, `natCard_activeColors_balStripedSet_zero_le`,
    `balDefaultTiling_zero_west_mem`, `balDefaultTiling_zero_south_mem`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Active color sets for `y₀ = z₀ = 0` and sharp cardinality upper bounds -/

/-- Sharp finite `Finset` enclosure for horizontal unstriped edge colors at `z₀ = 0`. -/
noncomputable def balZeroHZeros (A B C D : ℤ × ℤ) (β : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  ({0} : Finset ℤ) ×ˢ carryFinset (A.1 - C.1) ×ˢ
    balDigitZeroFinset (balTau2 A B β - balSigma2 C D β)

theorem balZeroHZeros_def (A B C D : ℤ × ℤ) (β : ℝ) :
    balZeroHZeros A B C D β =
      ({0} : Finset ℤ) ×ˢ carryFinset (A.1 - C.1) ×ˢ
        balDigitZeroFinset (balTau2 A B β - balSigma2 C D β) := rfl

/-- Sharp finite `Finset` enclosure for horizontal striped edge colors at `z₀ = 0`. -/
noncomputable def balZeroHOnes (A B C D : ℤ × ℤ) (β : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  ({1} : Finset ℤ) ×ˢ carryFinset (B.1 - D.1) ×ˢ
    balDigitZeroFinset (balTau2 A B β - balSigma2 C D β)

theorem balZeroHOnes_def (A B C D : ℤ × ℤ) (β : ℝ) :
    balZeroHOnes A B C D β =
      ({1} : Finset ℤ) ×ˢ carryFinset (B.1 - D.1) ×ˢ
        balDigitZeroFinset (balTau2 A B β - balSigma2 C D β) := rfl

/-- Sharp finite `Finset` enclosure for vertical unstriped edge colors at `y₀ = 0`. -/
noncomputable def balZeroVZeros (A B C D : ℤ × ℤ) (α : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  ({0} : Finset ℤ) ×ˢ balDigitZeroFinset (balTau1 A C α - balSigma1 B D α) ×ˢ
    carryFinset (A.2 - B.2)

theorem balZeroVZeros_def (A B C D : ℤ × ℤ) (α : ℝ) :
    balZeroVZeros A B C D α =
      ({0} : Finset ℤ) ×ˢ balDigitZeroFinset (balTau1 A C α - balSigma1 B D α) ×ˢ
        carryFinset (A.2 - B.2) := rfl

/-- Sharp finite `Finset` enclosure for vertical striped edge colors at `y₀ = 0`. -/
noncomputable def balZeroVOnes (A B C D : ℤ × ℤ) (α : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  ({1} : Finset ℤ) ×ˢ balDigitZeroFinset (balTau1 A C α - balSigma1 B D α) ×ˢ
    carryFinset (C.2 - D.2)

theorem balZeroVOnes_def (A B C D : ℤ × ℤ) (α : ℝ) :
    balZeroVOnes A B C D α =
      ({1} : Finset ℤ) ×ˢ balDigitZeroFinset (balTau1 A C α - balSigma1 B D α) ×ˢ
        carryFinset (C.2 - D.2) := rfl

/-- Active horizontal unstriped edge colors occurring in `(balStripedSet A B C D α β 0 0).tiles`. -/
def balActiveHZeros (A B C D : ℤ × ℤ) (α β : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {c : ℤ × ℤ × ℤ |
    (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.east ∨ c = t.west) ∧ c.1 = 0}

theorem balActiveHZeros_def (A B C D : ℤ × ℤ) (α β : ℝ) :
    balActiveHZeros A B C D α β =
      {c : ℤ × ℤ × ℤ |
        (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.east ∨ c = t.west) ∧ c.1 = 0} := rfl

@[simp, grind =] theorem mem_balActiveHZeros {A B C D : ℤ × ℤ} {α β : ℝ} {c : ℤ × ℤ × ℤ} :
    c ∈ balActiveHZeros A B C D α β ↔
      (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.east ∨ c = t.west) ∧ c.1 = 0 := Iff.rfl

/-- Active horizontal striped edge colors occurring in `(balStripedSet A B C D α β 0 0).tiles`. -/
def balActiveHOnes (A B C D : ℤ × ℤ) (α β : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {c : ℤ × ℤ × ℤ |
    (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.east ∨ c = t.west) ∧ c.1 = 1}

theorem balActiveHOnes_def (A B C D : ℤ × ℤ) (α β : ℝ) :
    balActiveHOnes A B C D α β =
      {c : ℤ × ℤ × ℤ |
        (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.east ∨ c = t.west) ∧ c.1 = 1} := rfl

@[simp, grind =] theorem mem_balActiveHOnes {A B C D : ℤ × ℤ} {α β : ℝ} {c : ℤ × ℤ × ℤ} :
    c ∈ balActiveHOnes A B C D α β ↔
      (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.east ∨ c = t.west) ∧ c.1 = 1 := Iff.rfl

/-- Active vertical unstriped edge colors occurring in `(balStripedSet A B C D α β 0 0).tiles`. -/
def balActiveVZeros (A B C D : ℤ × ℤ) (α β : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {c : ℤ × ℤ × ℤ |
    (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.north ∨ c = t.south) ∧ c.1 = 0}

theorem balActiveVZeros_def (A B C D : ℤ × ℤ) (α β : ℝ) :
    balActiveVZeros A B C D α β =
      {c : ℤ × ℤ × ℤ |
        (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.north ∨ c = t.south) ∧ c.1 = 0} := rfl

@[simp, grind =] theorem mem_balActiveVZeros {A B C D : ℤ × ℤ} {α β : ℝ} {c : ℤ × ℤ × ℤ} :
    c ∈ balActiveVZeros A B C D α β ↔
      (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.north ∨ c = t.south) ∧ c.1 = 0 := Iff.rfl

/-- Active vertical striped edge colors occurring in `(balStripedSet A B C D α β 0 0).tiles`. -/
def balActiveVOnes (A B C D : ℤ × ℤ) (α β : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {c : ℤ × ℤ × ℤ |
    (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.north ∨ c = t.south) ∧ c.1 = 1}

theorem balActiveVOnes_def (A B C D : ℤ × ℤ) (α β : ℝ) :
    balActiveVOnes A B C D α β =
      {c : ℤ × ℤ × ℤ |
        (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.north ∨ c = t.south) ∧ c.1 = 1} := rfl

@[simp, grind =] theorem mem_balActiveVOnes {A B C D : ℤ × ℤ} {α β : ℝ} {c : ℤ × ℤ × ℤ} :
    c ∈ balActiveVOnes A B C D α β ↔
      (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.north ∨ c = t.south) ∧ c.1 = 1 := Iff.rfl

/-- For `β ∈ [0, 1]`, `balActiveHZeros A B C D α β` coincides with the active East/West edge colors
of `balStripedSet A B C D α β 0 0` belonging to `hZeros`. -/
theorem balActiveHZeros_eq_hZeros (A B C D : ℤ × ℤ) (α : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    balActiveHZeros A B C D α β =
      {c : ℤ × ℤ × ℤ |
        (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.east ∨ c = t.west) ∧
          c ∈ (balStripedSet A B C D α β 0 0).hZeros} := by
  ext c
  rw [mem_balActiveHZeros, Set.mem_ofPred_eq, hZeros_balStripedSet, Set.mem_compl_iff,
    Set.mem_ofPred_eq]
  refine and_congr_right fun ⟨t, ht, hct⟩ ↦ ?_
  rw [tiles_balStripedSet] at ht
  rcases ht with ⟨n, rfl⟩
  have hc1 : c.1 = balDigit β n.2 := by rcases hct with rfl | rfl <;> rfl
  rw [hc1, (balDigit_ne_one_iff_eq_zero hβ n.2).symm]

/-- For `α ∈ [0, 1]`, `balActiveVZeros A B C D α β` coincides with the active North/South edge
colors of `balStripedSet A B C D α β 0 0` belonging to `vZeros`. -/
theorem balActiveVZeros_eq_vZeros (A B C D : ℤ × ℤ) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) :
    balActiveVZeros A B C D α β =
      {c : ℤ × ℤ × ℤ |
        (∃ t ∈ (balStripedSet A B C D α β 0 0).tiles, c = t.north ∨ c = t.south) ∧
          c ∈ (balStripedSet A B C D α β 0 0).vZeros} := by
  ext c
  rw [mem_balActiveVZeros, Set.mem_ofPred_eq, vZeros_balStripedSet, Set.mem_compl_iff,
    Set.mem_ofPred_eq]
  refine and_congr_right fun ⟨t, ht, hct⟩ ↦ ?_
  rw [tiles_balStripedSet] at ht
  rcases ht with ⟨n, rfl⟩
  have hc1 : c.1 = balDigit α n.1 := by rcases hct with rfl | rfl <;> rfl
  rw [hc1, (balDigit_ne_one_iff_eq_zero hα n.1).symm]

private lemma exists_west_of_mem_tiles_east_or_west {A B C D : ℤ × ℤ} {α β y₀ z₀ : ℝ}
    {c : ℤ × ℤ × ℤ} {t : WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)}
    (ht : t ∈ (balStripedSet A B C D α β y₀ z₀).tiles) (hc : c = t.east ∨ c = t.west) :
    ∃ i j : ℤ, c = (balDefaultTiling A B C D α β y₀ z₀ (i, j)).west := by
  rw [tiles_balStripedSet] at ht
  rcases ht with ⟨⟨i, j⟩, rfl⟩
  rcases hc with rfl | rfl
  · exact ⟨i + 1, j, rfl⟩
  · exact ⟨i, j, rfl⟩

private lemma exists_south_of_mem_tiles_north_or_south {A B C D : ℤ × ℤ} {α β y₀ z₀ : ℝ}
    {c : ℤ × ℤ × ℤ} {t : WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)}
    (ht : t ∈ (balStripedSet A B C D α β y₀ z₀).tiles) (hc : c = t.north ∨ c = t.south) :
    ∃ i j : ℤ, c = (balDefaultTiling A B C D α β y₀ z₀ (i, j)).south := by
  rw [tiles_balStripedSet] at ht
  rcases ht with ⟨⟨i, j⟩, rfl⟩
  rcases hc with rfl | rfl
  · exact ⟨i, j + 1, rfl⟩
  · exact ⟨i, j, rfl⟩

/-- Inclusion of `balActiveHZeros A B C D α β` in `balZeroHZeros A B C D β` when `(α, β)` solves
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`. -/
theorem balActiveHZeros_subset_balZeroHZeros {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    balActiveHZeros A B C D α β ⊆ (balZeroHZeros A B C D β : Set (ℤ × ℤ × ℤ)) := by
  rintro c ⟨⟨t, ht, hct⟩, hc0⟩
  obtain ⟨i, j, rfl⟩ := exists_west_of_mem_tiles_east_or_west ht hct
  have hj : balDigit β j = 0 := hc0
  rw [Finset.mem_coe, balZeroHZeros_def, balDefaultTiling_west]
  exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hj, Finset.mem_product.mpr
    ⟨balCarry_mem_carryFinset_of_balDigit_eq_zero 0 α A.1 B.1 C.1 D.1 i hj,
      balDigit_balSeq_zero_mem_balDigitZeroFinset (balSigma2_mul_add_balTau2_mul hsol) j i⟩⟩

/-- Inclusion of `balActiveHOnes A B C D α β` in `balZeroHOnes A B C D β` when `(α, β)` solves
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`. -/
theorem balActiveHOnes_subset_balZeroHOnes {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    balActiveHOnes A B C D α β ⊆ (balZeroHOnes A B C D β : Set (ℤ × ℤ × ℤ)) := by
  rintro c ⟨⟨t, ht, hct⟩, hc1⟩
  obtain ⟨i, j, rfl⟩ := exists_west_of_mem_tiles_east_or_west ht hct
  have hj : balDigit β j = 1 := hc1
  rw [Finset.mem_coe, balZeroHOnes_def, balDefaultTiling_west]
  exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hj, Finset.mem_product.mpr
    ⟨balCarry_mem_carryFinset_of_balDigit_eq_one 0 α A.1 B.1 C.1 D.1 i hj,
      balDigit_balSeq_zero_mem_balDigitZeroFinset (balSigma2_mul_add_balTau2_mul hsol) j i⟩⟩

/-- Inclusion of `balActiveVZeros A B C D α β` in `balZeroVZeros A B C D α` when `(α, β)` solves
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`. -/
theorem balActiveVZeros_subset_balZeroVZeros {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    balActiveVZeros A B C D α β ⊆ (balZeroVZeros A B C D α : Set (ℤ × ℤ × ℤ)) := by
  rintro c ⟨⟨t, ht, hct⟩, hc0⟩
  obtain ⟨i, j, rfl⟩ := exists_south_of_mem_tiles_north_or_south ht hct
  have hi : balDigit α i = 0 := hc0
  rw [Finset.mem_coe, balZeroVZeros_def, balDefaultTiling_south]
  exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi, Finset.mem_product.mpr
    ⟨balDigit_balSeq_zero_mem_balDigitZeroFinset (balSigma1_mul_add_balTau1_mul hsol) i j,
      balCarry_mem_carryFinset_of_balDigit_eq_zero 0 β A.2 C.2 B.2 D.2 j hi⟩⟩

/-- Inclusion of `balActiveVOnes A B C D α β` in `balZeroVOnes A B C D α` when `(α, β)` solves
`quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`. -/
theorem balActiveVOnes_subset_balZeroVOnes {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    balActiveVOnes A B C D α β ⊆ (balZeroVOnes A B C D α : Set (ℤ × ℤ × ℤ)) := by
  rintro c ⟨⟨t, ht, hct⟩, hc1⟩
  obtain ⟨i, j, rfl⟩ := exists_south_of_mem_tiles_north_or_south ht hct
  have hi : balDigit α i = 1 := hc1
  rw [Finset.mem_coe, balZeroVOnes_def, balDefaultTiling_south]
  exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi, Finset.mem_product.mpr
    ⟨balDigit_balSeq_zero_mem_balDigitZeroFinset (balSigma1_mul_add_balTau1_mul hsol) i j,
      balCarry_mem_carryFinset_of_balDigit_eq_one 0 β A.2 C.2 B.2 D.2 j hi⟩⟩

/-- Finiteness of `balActiveHZeros A B C D α β` under a quadrilateral solution. -/
theorem finite_balActiveHZeros {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    (balActiveHZeros A B C D α β).Finite :=
  (balZeroHZeros A B C D β).finite_toSet.subset (balActiveHZeros_subset_balZeroHZeros hsol)

/-- Finiteness of `balActiveHOnes A B C D α β` under a quadrilateral solution. -/
theorem finite_balActiveHOnes {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    (balActiveHOnes A B C D α β).Finite :=
  (balZeroHOnes A B C D β).finite_toSet.subset (balActiveHOnes_subset_balZeroHOnes hsol)

/-- Finiteness of `balActiveVZeros A B C D α β` under a quadrilateral solution. -/
theorem finite_balActiveVZeros {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    (balActiveVZeros A B C D α β).Finite :=
  (balZeroVZeros A B C D α).finite_toSet.subset (balActiveVZeros_subset_balZeroVZeros hsol)

/-- Finiteness of `balActiveVOnes A B C D α β` under a quadrilateral solution. -/
theorem finite_balActiveVOnes {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    (balActiveVOnes A B C D α β).Finite :=
  (balZeroVOnes A B C D α).finite_toSet.subset (balActiveVOnes_subset_balZeroVOnes hsol)

private lemma natCard_le_finset_card_int {α : Type*} {S : Set α} {F : Finset α}
    (hsub : S ⊆ (F : Set α)) :
    (Nat.card ↥S : ℤ) ≤ (F.card : ℤ) := by
  have hle : Nat.card ↥S ≤ Nat.card ↥(F : Set α) :=
    Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hcard : Nat.card ↥(F : Set α) = F.card :=
    Nat.card_eq_fintype_card.trans (Fintype.card_coe F)
  exact Nat.cast_le.mpr (hle.trans_eq hcard)

private lemma card_singleton_prod_carry_prod_balDigitZero_int (b m : ℤ) (δ : ℝ) :
    ((({b} : Finset ℤ) ×ˢ carryFinset m ×ˢ balDigitZeroFinset δ).card : ℤ) =
      (|m| + 1) * ⌈|δ| + 1⌉ := by
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul, Nat.cast_mul,
    natCast_card_carryFinset_int, natCast_card_balDigitZeroFinset_int]

private lemma card_singleton_prod_balDigitZero_prod_carry_int (b : ℤ) (δ : ℝ) (m : ℤ) :
    ((({b} : Finset ℤ) ×ˢ balDigitZeroFinset δ ×ˢ carryFinset m).card : ℤ) =
      (|m| + 1) * ⌈|δ| + 1⌉ := by
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul, Nat.cast_mul,
    natCast_card_balDigitZeroFinset_int, natCast_card_carryFinset_int, mul_comm]

/-- Upper bound `(|A.1 - C.1| + 1) * ⌈|R.2 - Spt.2| + 1⌉` on the cardinality of horizontal
unstriped colors in `(balStripedSet A B C D α β 0 0).tiles`. -/
theorem natCard_balActiveHZeros_le {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    let R := (1 - β) • intPoint A + β • intPoint B
    let Spt := (1 - β) • intPoint C + β • intPoint D
    (Nat.card ↥(balActiveHZeros A B C D α β) : ℤ) ≤
      (|A.1 - C.1| + 1) * ⌈|R.2 - Spt.2| + 1⌉ := by
  dsimp only
  refine (natCard_le_finset_card_int (balActiveHZeros_subset_balZeroHZeros hsol)).trans_eq ?_
  rw [balZeroHZeros_def, card_singleton_prod_carry_prod_balDigitZero_int, balTau2_sub_balSigma2_eq]

/-- Upper bound `(|B.1 - D.1| + 1) * ⌈|R.2 - Spt.2| + 1⌉` on the cardinality of horizontal striped
colors in `(balStripedSet A B C D α β 0 0).tiles`. -/
theorem natCard_balActiveHOnes_le {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    let R := (1 - β) • intPoint A + β • intPoint B
    let Spt := (1 - β) • intPoint C + β • intPoint D
    (Nat.card ↥(balActiveHOnes A B C D α β) : ℤ) ≤
      (|B.1 - D.1| + 1) * ⌈|R.2 - Spt.2| + 1⌉ := by
  dsimp only
  refine (natCard_le_finset_card_int (balActiveHOnes_subset_balZeroHOnes hsol)).trans_eq ?_
  rw [balZeroHOnes_def, card_singleton_prod_carry_prod_balDigitZero_int, balTau2_sub_balSigma2_eq]

/-- Upper bound `(|A.2 - B.2| + 1) * ⌈|P.1 - Q.1| + 1⌉` on the cardinality of vertical unstriped
colors in `(balStripedSet A B C D α β 0 0).tiles`. -/
theorem natCard_balActiveVZeros_le {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    let P := (1 - α) • intPoint A + α • intPoint C
    let Q := (1 - α) • intPoint B + α • intPoint D
    (Nat.card ↥(balActiveVZeros A B C D α β) : ℤ) ≤
      (|A.2 - B.2| + 1) * ⌈|P.1 - Q.1| + 1⌉ := by
  dsimp only
  refine (natCard_le_finset_card_int (balActiveVZeros_subset_balZeroVZeros hsol)).trans_eq ?_
  rw [balZeroVZeros_def, card_singleton_prod_balDigitZero_prod_carry_int, balTau1_sub_balSigma1_eq]

/-- Upper bound `(|C.2 - D.2| + 1) * ⌈|P.1 - Q.1| + 1⌉` on the cardinality of vertical striped
colors in `(balStripedSet A B C D α β 0 0).tiles`. -/
theorem natCard_balActiveVOnes_le {A B C D : ℤ × ℤ} {α β : ℝ}
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    let P := (1 - α) • intPoint A + α • intPoint C
    let Q := (1 - α) • intPoint B + α • intPoint D
    (Nat.card ↥(balActiveVOnes A B C D α β) : ℤ) ≤
      (|C.2 - D.2| + 1) * ⌈|P.1 - Q.1| + 1⌉ := by
  dsimp only
  refine (natCard_le_finset_card_int (balActiveVOnes_subset_balZeroVOnes hsol)).trans_eq ?_
  rw [balZeroVOnes_def, card_singleton_prod_balDigitZero_prod_carry_int, balTau1_sub_balSigma1_eq]

/-- Simultaneous upper bounds on the four stripe-partitioned active edge-color sets
`hZeros`, `hOnes`, `vZeros`, and `vOnes` of `balStripedSet A B C D α β 0 0` for `α, β ∈ [0, 1]`
solving `quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`. -/
theorem natCard_activeColors_balStripedSet_zero_le {A B C D : ℤ × ℤ} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)) :
    let S₀ := balStripedSet A B C D α β 0 0
    let P := (1 - α) • intPoint A + α • intPoint C
    let Q := (1 - α) • intPoint B + α • intPoint D
    let R := (1 - β) • intPoint A + β • intPoint B
    let Spt := (1 - β) • intPoint C + β • intPoint D
    let I₀ := {c | (∃ t ∈ S₀.tiles, c = t.east ∨ c = t.west) ∧ c ∈ S₀.hZeros}
    let I₁ := {c | (∃ t ∈ S₀.tiles, c = t.east ∨ c = t.west) ∧ c ∈ S₀.hOnes}
    let J₀ := {c | (∃ t ∈ S₀.tiles, c = t.north ∨ c = t.south) ∧ c ∈ S₀.vZeros}
    let J₁ := {c | (∃ t ∈ S₀.tiles, c = t.north ∨ c = t.south) ∧ c ∈ S₀.vOnes}
    (Nat.card ↥I₀ : ℤ) ≤ (|A.1 - C.1| + 1) * ⌈|R.2 - Spt.2| + 1⌉ ∧
      (Nat.card ↥I₁ : ℤ) ≤ (|B.1 - D.1| + 1) * ⌈|R.2 - Spt.2| + 1⌉ ∧
      (Nat.card ↥J₀ : ℤ) ≤ (|A.2 - B.2| + 1) * ⌈|P.1 - Q.1| + 1⌉ ∧
      (Nat.card ↥J₁ : ℤ) ≤ (|C.2 - D.2| + 1) * ⌈|P.1 - Q.1| + 1⌉ := by
  dsimp only
  rw [← balActiveHZeros_eq_hZeros A B C D α hβ, ← balActiveVZeros_eq_vZeros A B C D hα β]
  exact ⟨natCard_balActiveHZeros_le hsol,
    natCard_balActiveHOnes_le hsol,
    natCard_balActiveVZeros_le hsol,
    natCard_balActiveVOnes_le hsol⟩

/-- For `β ∈ [0, 1]` and a quadrilateral solution `(α, β)`, every West edge color of
`balDefaultTiling A B C D α β 0 0` belongs to `balZeroHZeros A B C D β ∪ balZeroHOnes A B C D β`. -/
theorem balDefaultTiling_zero_west_mem {A B C D : ℤ × ℤ} {α β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0))
    (n : ℤ × ℤ) :
    (balDefaultTiling A B C D α β 0 0 n).west ∈
      balZeroHZeros A B C D β ∪ balZeroHOnes A B C D β := by
  rw [Finset.mem_union]
  have hmem : ∃ t ∈ (balStripedSet A B C D α β 0 0).tiles,
      (balDefaultTiling A B C D α β 0 0 n).west = t.east ∨
        (balDefaultTiling A B C D α β 0 0 n).west = t.west :=
    ⟨balDefaultTiling A B C D α β 0 0 n, by rw [tiles_balStripedSet]; exact ⟨n, rfl⟩, Or.inr rfl⟩
  rcases balDigit_eq_zero_or_one hβ n.2 with hj | hj
  · exact Or.inl (balActiveHZeros_subset_balZeroHZeros hsol ⟨hmem, hj⟩)
  · exact Or.inr (balActiveHOnes_subset_balZeroHOnes hsol ⟨hmem, hj⟩)

/-- For `α ∈ [0, 1]` and a quadrilateral solution `(α, β)`, every South edge color of
`balDefaultTiling A B C D α β 0 0` belongs to `balZeroVZeros A B C D α ∪ balZeroVOnes A B C D α`. -/
theorem balDefaultTiling_zero_south_mem {A B C D : ℤ × ℤ} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hsol : quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0))
    (n : ℤ × ℤ) :
    (balDefaultTiling A B C D α β 0 0 n).south ∈
      balZeroVZeros A B C D α ∪ balZeroVOnes A B C D α := by
  rw [Finset.mem_union]
  have hmem : ∃ t ∈ (balStripedSet A B C D α β 0 0).tiles,
      (balDefaultTiling A B C D α β 0 0 n).south = t.north ∨
        (balDefaultTiling A B C D α β 0 0 n).south = t.south :=
    ⟨balDefaultTiling A B C D α β 0 0 n, by rw [tiles_balStripedSet]; exact ⟨n, rfl⟩, Or.inr rfl⟩
  rcases balDigit_eq_zero_or_one hα n.1 with hi | hi
  · exact Or.inl (balActiveVZeros_subset_balZeroVZeros hsol ⟨hmem, hi⟩)
  · exact Or.inr (balActiveVOnes_subset_balZeroVOnes hsol ⟨hmem, hi⟩)


end Papers.arxiv_2606_24693

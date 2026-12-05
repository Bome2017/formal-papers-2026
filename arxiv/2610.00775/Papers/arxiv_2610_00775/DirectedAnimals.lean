module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00775.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Relation

/-!
# Directed Animals in Standard Position and Enumeration by OEIS A005773

This module formalizes directed animals of size $n$ in standard position on $\mathbb{N} \times
\mathbb{N}$ and proves Proposition 3.12 of Yaqubi and
Mirzavaziri (`arXiv:2610.00775v1`): the perfect lattice sequence $(a_n)_{n \ge 0}$ (OEIS A005773)
enumerates directed animals of size $n$ in standard position for all $n \in \mathbb{N}$.

## Main declarations

- **Directed animals and geometric reachability**: `IsNorthEastStep`, `IsDirectedAnimal`,
  `isDirectedAnimal_iff`, `instDecidablePredIsDirectedAnimal`, `isDirectedAnimal_empty`,
  `isDirectedAnimal_singleton_zero`, `isDirectedAnimal_iff_exists_chain`,
  `zero_mem_of_isDirectedAnimal`, `coord_add_lt_card_of_isDirectedAnimal`.
- **Finite carriers and octant animals**: `DirectedAnimal`, `instFintypeDirectedAnimal`,
  `IsOctantDirectedAnimal`, `OctantDirectedAnimal`, `instFintypeOctantDirectedAnimal`.
- **Enumeration theorems**: `card_octantDirectedAnimal_succ`, `card_directedAnimal`,
  `card_directedAnimal_succ`, `card_directedAnimal_zero`..`card_directedAnimal_three`.

## Source correspondence

Source:
`Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
(`arXiv:2610.00775v1`, Section 1, line 101, and Section 3, Proposition 3.12
`\label{prop:directed-animals}`, lines 947–949):
- Directed animals of size $n$ in standard position: `IsDirectedAnimal`, `DirectedAnimal`.
- Enumeration by $(a_n)_{n \ge 0}$: `card_directedAnimal`, `card_directedAnimal_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_00775

/-! ### 1. Directed animals, North-East reachability, and finite carriers -/

/-- A single North `(0, 1)` or East `(1, 0)` step on `ℕ × ℕ`. -/
def IsNorthEastStep (p q : ℕ × ℕ) : Prop :=
  q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)

/-- Unfolding characterization of `IsNorthEastStep`. -/
@[simp] theorem isNorthEastStep_iff (p q : ℕ × ℕ) :
    IsNorthEastStep p q ↔ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1) := Iff.rfl

/-- A finite subset `A ⊆ ℕ × ℕ` is a **directed animal in standard position** if every cell
`p ∈ A` is either the origin `(0, 0)` or has a West `(p.1 - 1, p.2)` or South `(p.1, p.2 - 1)`
predecessor in `A`. -/
def IsDirectedAnimal (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ A, p = (0, 0) ∨ (1 ≤ p.1 ∧ (p.1 - 1, p.2) ∈ A) ∨ (1 ≤ p.2 ∧ (p.1, p.2 - 1) ∈ A)

/-- Simp characterization of `IsDirectedAnimal`. -/
@[simp] theorem isDirectedAnimal_iff (A : Finset (ℕ × ℕ)) :
    IsDirectedAnimal A ↔
      ∀ p ∈ A, p = (0, 0) ∨ (1 ≤ p.1 ∧ (p.1 - 1, p.2) ∈ A) ∨ (1 ≤ p.2 ∧ (p.1, p.2 - 1) ∈ A) :=
  Iff.rfl

/-- Decidability of `IsDirectedAnimal`. -/
instance instDecidablePredIsDirectedAnimal : DecidablePred IsDirectedAnimal := fun A ↦
  decidable_of_iff _ (isDirectedAnimal_iff A).symm

/-- The empty set is a directed animal (the unique directed animal of size `0`). -/
theorem isDirectedAnimal_empty : IsDirectedAnimal ∅ := by simp

/-- The singleton `{(0, 0)}` is a directed animal of size `1`. -/
theorem isDirectedAnimal_singleton_zero : IsDirectedAnimal {(0, 0)} := by simp

private lemma exists_chain_of_level {A : Finset (ℕ × ℕ)} (hA : IsDirectedAnimal A) :
    ∀ (k : ℕ) {p : ℕ × ℕ}, p ∈ A → p.1 + p.2 = k →
      ∃ γ : Fin (k + 1) → ℕ × ℕ,
        γ 0 = (0, 0) ∧ γ (Fin.last k) = p ∧ (∀ i, γ i ∈ A) ∧
          ∀ i : Fin k, IsNorthEastStep (γ i.castSucc) (γ i.succ)
  | 0, p, hp, hk => by
    have hp0 : p = (0, 0) := by ext <;> omega
    exact ⟨fun _ ↦ (0, 0), rfl, hp0.symm, fun _ ↦ hp0 ▸ hp, fun i ↦ i.elim0⟩
  | k + 1, p, hp, hk => by
    have hp_ne : p ≠ (0, 0) := fun h ↦ by rw [h] at hk; simp at hk
    rcases hA p hp with rfl | ⟨hx, hmem⟩ | ⟨hy, hmem⟩
    · exact absurd rfl hp_ne
    · obtain ⟨γ₀, h0, hlast, hA₀, hstep₀⟩ := exists_chain_of_level hA k hmem (by dsimp; omega)
      refine ⟨Fin.snoc γ₀ p, by simpa using h0, Fin.snoc_last _ _,
        Fin.lastCases (by simpa using hp) (fun j ↦ by simpa using hA₀ j),
        Fin.lastCases ?_ fun j ↦ ?_⟩
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast]
        exact Or.inl (Prod.ext (by dsimp; omega) rfl)
      · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hstep₀ j
    · obtain ⟨γ₀, h0, hlast, hA₀, hstep₀⟩ := exists_chain_of_level hA k hmem (by dsimp; omega)
      refine ⟨Fin.snoc γ₀ p, by simpa using h0, Fin.snoc_last _ _,
        Fin.lastCases (by simpa using hp) (fun j ↦ by simpa using hA₀ j),
        Fin.lastCases ?_ fun j ↦ ?_⟩
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast]
        exact Or.inr (Prod.ext rfl (by dsimp; omega))
      · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hstep₀ j

/-- Geometric characterization: `A` is a directed animal iff every `p ∈ A` is reachable from
`(0, 0)` by a North-East lattice path staying entirely inside `A`. -/
theorem isDirectedAnimal_iff_exists_chain (A : Finset (ℕ × ℕ)) :
    IsDirectedAnimal A ↔
      ∀ p ∈ A, ∃ (k : ℕ) (γ : Fin (k + 1) → ℕ × ℕ),
        γ 0 = (0, 0) ∧ γ (Fin.last k) = p ∧ (∀ i, γ i ∈ A) ∧
          ∀ i : Fin k, IsNorthEastStep (γ i.castSucc) (γ i.succ) := by
  refine ⟨fun hA p hp ↦ ⟨p.1 + p.2, exists_chain_of_level hA (p.1 + p.2) hp rfl⟩, fun h p hp ↦ ?_⟩
  obtain ⟨k, γ, h0, hlast, hmem, hstep⟩ := h p hp
  cases k with
  | zero => exact Or.inl (hlast.symm.trans ((congrArg γ (rfl : Fin.last 0 = 0)).trans h0))
  | succ m =>
    have hpen := hstep (Fin.last m); rw [Fin.succ_last, hlast] at hpen
    have hq_mem : γ (Fin.last m).castSucc ∈ A := hmem _
    rcases hpen with hE | hN
    · refine Or.inr (Or.inl ⟨by rw [hE]; omega, ?_⟩)
      convert hq_mem using 1; rw [hE]; ext <;> simp
    · refine Or.inr (Or.inr ⟨by rw [hN]; omega, ?_⟩)
      convert hq_mem using 1; rw [hN]; ext <;> simp

/-- Every nonempty directed animal contains the source `(0, 0)`. -/
theorem zero_mem_of_isDirectedAnimal {A : Finset (ℕ × ℕ)} (hA : IsDirectedAnimal A)
    (hne : A.Nonempty) : (0, 0) ∈ A :=
  let ⟨p, hp⟩ := hne; let ⟨_, h0, _, hmem, _⟩ := exists_chain_of_level hA (p.1 + p.2) hp rfl
  h0 ▸ hmem 0

/-- Coordinate sum bound: every cell `p` in a directed animal `A` has `p.1 + p.2 < A.card`. -/
theorem coord_add_lt_card_of_isDirectedAnimal {A : Finset (ℕ × ℕ)} (hA : IsDirectedAnimal A)
    {p : ℕ × ℕ} (hp : p ∈ A) : p.1 + p.2 < A.card := by
  set k := p.1 + p.2
  obtain ⟨γ, h0, _, hmem, hstep⟩ := exists_chain_of_level hA k hp rfl
  have hsum : ∀ i : Fin (k + 1), (γ i).1 + (γ i).2 = i.val := fun i ↦ by
    induction i using Fin.induction with
    | zero => simp [h0]
    | succ j ih =>
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      rcases hstep j with hE | hN <;> [rw [hE]; rw [hN]] <;> (dsimp; omega)
  have hinj : Function.Injective γ := fun i j hij ↦ Fin.ext (by rw [← hsum i, ← hsum j, hij])
  have hsub : Finset.univ.image γ ⊆ A := fun q hq ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hmem i
  have hcard : k + 1 ≤ A.card := by
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
  omega

/-- The finite set of all directed animals of size `n` in standard position on `ℕ × ℕ`. -/
def directedAnimalFinset (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((Finset.range n ×ˢ Finset.range n).powerset).filter fun A ↦ IsDirectedAnimal A ∧ A.card = n

/-- Membership characterization for `directedAnimalFinset n`. -/
@[simp] theorem mem_directedAnimalFinset {n : ℕ} {A : Finset (ℕ × ℕ)} :
    A ∈ directedAnimalFinset n ↔ IsDirectedAnimal A ∧ A.card = n := by
  simp only [directedAnimalFinset, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨hA, rfl⟩ p hp
  have hlt := coord_add_lt_card_of_isDirectedAnimal hA hp
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

/-- The type of directed animals of size `n` in standard position on `ℕ × ℕ`. -/
@[expose] def DirectedAnimal (n : ℕ) : Type :=
  {A : Finset (ℕ × ℕ) // IsDirectedAnimal A ∧ A.card = n}

/-- Finite enumeration instance on `DirectedAnimal n`. -/
instance instFintypeDirectedAnimal (n : ℕ) : Fintype (DirectedAnimal n) :=
  Fintype.subtype (directedAnimalFinset n) fun _ ↦ mem_directedAnimalFinset

/-- A finite subset `A ⊆ ℕ × ℕ` is an **octant directed animal** (half-pyramid in `{x ≥ y}`) if
it is a directed animal and every cell `(x, y) ∈ A` satisfies `y ≤ x`. -/
def IsOctantDirectedAnimal (A : Finset (ℕ × ℕ)) : Prop :=
  IsDirectedAnimal A ∧ ∀ p ∈ A, p.2 ≤ p.1

/-- Simp characterization of `IsOctantDirectedAnimal`. -/
@[simp] theorem isOctantDirectedAnimal_iff (A : Finset (ℕ × ℕ)) :
    IsOctantDirectedAnimal A ↔ IsDirectedAnimal A ∧ ∀ p ∈ A, p.2 ≤ p.1 := Iff.rfl

/-- Decidability of `IsOctantDirectedAnimal`. -/
instance instDecidablePredIsOctantDirectedAnimal : DecidablePred IsOctantDirectedAnimal := fun A ↦
  decidable_of_iff _ (isOctantDirectedAnimal_iff A).symm

/-- The finite set of all octant directed animals of size `n`. -/
def octantAnimalFinset (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (directedAnimalFinset n).filter fun A ↦ ∀ p ∈ A, p.2 ≤ p.1

/-- Membership characterization for `octantAnimalFinset n`. -/
@[simp] theorem mem_octantAnimalFinset {n : ℕ} {A : Finset (ℕ × ℕ)} :
    A ∈ octantAnimalFinset n ↔ IsOctantDirectedAnimal A ∧ A.card = n := by
  simp only [octantAnimalFinset, Finset.mem_filter, mem_directedAnimalFinset,
    isOctantDirectedAnimal_iff]
  tauto

/-- The type of octant directed animals of size `n` (`y ≤ x` throughout). -/
@[expose] def OctantDirectedAnimal (n : ℕ) : Type :=
  {A : Finset (ℕ × ℕ) // IsOctantDirectedAnimal A ∧ A.card = n}

/-- Finite enumeration instance on `OctantDirectedAnimal n`. -/
instance instFintypeOctantDirectedAnimal (n : ℕ) : Fintype (OctantDirectedAnimal n) :=
  Fintype.subtype (octantAnimalFinset n) fun _ ↦ mem_octantAnimalFinset

/-! ### 2. Viennot rotated coordinates and heap drop operator -/

private def level (p : ℕ × ℕ) : ℕ := p.1 + p.2
private def abscissa (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

private lemma eq_of_level_abscissa {p q : ℕ × ℕ} (hl : level p = level q)
    (ha : abscissa p = abscissa q) : p = q := by ext <;> dsimp [level, abscissa] at * <;> omega

private lemma level_add_two_le_of_abscissa_eq {p q : ℕ × ℕ} (hl : level p < level q)
    (ha : abscissa p = abscissa q) : level p + 2 ≤ level q := by
  dsimp [level, abscissa] at *; omega

private lemma abs_sub_eq_one_of_le_one {a b : ℤ} (h : |a - b| ≤ 1) (hne : a ≠ b) :
    |a - b| = 1 := by
  rw [abs_le] at h; rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hn | hp
  · rw [abs_of_neg hn]; omega
  · rw [abs_of_pos hp]; omega

private lemma level_ne_of_abs_abscissa_sub_eq_one {p q : ℕ × ℕ}
    (ha : |abscissa p - abscissa q| = 1) : level p ≠ level q := by
  have h1 : abscissa p - abscissa q = 1 ∨ abscissa p - abscissa q = -1 := by
    rcases le_or_gt (abscissa p - abscissa q) 0 with hle | hgt
    · right; rw [abs_of_nonpos hle] at ha; omega
    · left; rwa [abs_of_pos hgt] at ha
  dsimp [level, abscissa] at *; omega

private lemma level_ne_of_ne_of_abs_abscissa_le_one {p q : ℕ × ℕ} (hne : p ≠ q)
    (ha : |abscissa p - abscissa q| ≤ 1) : level p ≠ level q := fun hl ↦ by
  by_cases ha0 : abscissa p = abscissa q
  · exact hne (eq_of_level_abscissa hl ha0)
  · exact level_ne_of_abs_abscissa_sub_eq_one (abs_sub_eq_one_of_le_one ha ha0) hl

private lemma abscissa_nonneg_iff {p : ℕ × ℕ} : 0 ≤ abscissa p ↔ p.2 ≤ p.1 := by
  dsimp [abscissa]; omega

private def ValidLH (l : ℕ) (h : ℤ) : Prop := |h| ≤ (l : ℤ) ∧ ((l : ℤ) + h) % 2 = 0
private def pointOfLH (l : ℕ) (h : ℤ) : ℕ × ℕ :=
  (((l : ℤ) + h).toNat / 2, ((l : ℤ) - h).toNat / 2)

private lemma pointOfLH_level_abscissa (p : ℕ × ℕ) : pointOfLH (level p) (abscissa p) = p := by
  ext <;> dsimp [pointOfLH, level, abscissa] <;> omega

private lemma level_pointOfLH {l : ℕ} {h : ℤ} (hv : ValidLH l h) : level (pointOfLH l h) = l := by
  rcases hv with ⟨hb, hp⟩; rw [abs_le] at hb; dsimp [level, pointOfLH]; omega

private lemma abscissa_pointOfLH {l : ℕ} {h : ℤ} (hv : ValidLH l h) :
    abscissa (pointOfLH l h) = h := by
  rcases hv with ⟨hb, hp⟩; rw [abs_le] at hb; dsimp [abscissa, pointOfLH]; omega

private lemma validLH_of_adj {q : ℕ × ℕ} {h : ℤ} (hh : |abscissa q - h| = 1) :
    ValidLH (level q + 1) h := by
  have h1 : abscissa q - h = 1 ∨ abscissa q - h = -1 := by
    rcases le_or_gt (abscissa q - h) 0 with hle | hgt
    · right; rw [abs_of_nonpos hle] at hh; omega
    · left; rwa [abs_of_pos hgt] at hh
  exact ⟨by rw [abs_le]; dsimp [level, abscissa] at *; omega,
    by dsimp [level, abscissa] at *; omega⟩

private lemma isDirectedAnimal_iff_exists_parent (A : Finset (ℕ × ℕ)) :
    IsDirectedAnimal A ↔
      ∀ p ∈ A, p = (0, 0) ∨ ∃ q ∈ A, level q + 1 = level p ∧ |abscissa p - abscissa q| = 1 := by
  refine ⟨fun hA p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · rcases hA p hp with rfl | ⟨hx, hmem⟩ | ⟨hy, hmem⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨(p.1 - 1, p.2), hmem, by dsimp [level]; omega, ?_⟩
      rw [show abscissa p - abscissa (p.1 - 1, p.2) = 1 by dsimp [abscissa]; omega]; norm_num
    · refine Or.inr ⟨(p.1, p.2 - 1), hmem, by dsimp [level]; omega, ?_⟩
      rw [show abscissa p - abscissa (p.1, p.2 - 1) = -1 by dsimp [abscissa]; omega]; norm_num
  · rcases h p hp with rfl | ⟨q, hq, hl, ha⟩
    · exact Or.inl rfl
    · have h1 : abscissa p - abscissa q = 1 ∨ abscissa p - abscissa q = -1 := by
        rcases le_or_gt (abscissa p - abscissa q) 0 with hle | hgt
        · right; rw [abs_of_nonpos hle] at ha; omega
        · left; rwa [abs_of_pos hgt] at ha
      rcases h1 with hpos | hneg
      · refine Or.inr (Or.inl ⟨by dsimp [level, abscissa] at *; omega, ?_⟩)
        convert hq using 1; ext <;> dsimp [level, abscissa] at * <;> omega
      · refine Or.inr (Or.inr ⟨by dsimp [level, abscissa] at *; omega, ?_⟩)
        convert hq using 1; ext <;> dsimp [level, abscissa] at * <;> omega

private def lexOrder (p q : ℕ × ℕ) : Prop := level p < level q ∨ (level p = level q ∧ p.1 ≤ q.1)
private instance instDecidableRelLexOrder : DecidableRel lexOrder := fun _ _ ↦ by
  unfold lexOrder; infer_instance
private instance instIsTransLexOrder : IsTrans (ℕ × ℕ) lexOrder :=
  ⟨fun _ _ _ h1 h2 ↦ by dsimp [lexOrder, level] at *; omega⟩
private instance instAntisymmLexOrder : Std.Antisymm lexOrder :=
  ⟨fun _ _ h1 h2 ↦ by ext <;> dsimp [lexOrder, level] at * <;> omega⟩
private instance instTotalLexOrder : Std.Total lexOrder :=
  ⟨fun _ _ ↦ by dsimp [lexOrder, level]; omega⟩

private def sortedList (S : Finset (ℕ × ℕ)) : List (ℕ × ℕ) := S.sort lexOrder
private lemma mem_sortedList {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} : p ∈ sortedList S ↔ p ∈ S :=
  Finset.mem_sort lexOrder
private lemma nodup_sortedList (S : Finset (ℕ × ℕ)) : (sortedList S).Nodup :=
  S.sort_nodup lexOrder
private lemma length_sortedList (S : Finset (ℕ × ℕ)) : (sortedList S).length = S.card :=
  S.length_sort lexOrder
private lemma pairwise_sortedList (S : Finset (ℕ × ℕ)) : (sortedList S).Pairwise lexOrder :=
  S.pairwise_sort lexOrder

private lemma idx_lt_of_level_lt {S : Finset (ℕ × ℕ)} {i j : ℕ}
    (hi : i < (sortedList S).length) (hj : j < (sortedList S).length)
    (hl : level (sortedList S)[i] < level (sortedList S)[j]) : i < j := by
  by_contra h; rcases eq_or_lt_of_le (Nat.not_lt.mp h) with rfl | hji
  · exact Nat.lt_irrefl _ hl
  · have hp := List.pairwise_iff_getElem.mp (pairwise_sortedList S) j i hj hi hji
    dsimp [lexOrder] at hp; omega

private lemma level_lt_of_idx_lt_of_adj {S : Finset (ℕ × ℕ)} {i j : ℕ}
    (hij : i < j) (hj : j < (sortedList S).length)
    (ha : |abscissa (sortedList S)[i] - abscissa (sortedList S)[j]| ≤ 1) :
    level (sortedList S)[i] < level (sortedList S)[j] := by
  have hi : i < (sortedList S).length := lt_trans hij hj
  have hp := List.pairwise_iff_getElem.mp (pairwise_sortedList S) i j hi hj hij
  have hne : (sortedList S)[i] ≠ (sortedList S)[j] := fun heq ↦
    Nat.ne_of_lt hij (((nodup_sortedList S).getElem_inj_iff (hi := hi) (hj := hj)).mp heq)
  have hle : level (sortedList S)[i] ≤ level (sortedList S)[j] := by dsimp [lexOrder] at hp; omega
  exact lt_of_le_of_ne hle (level_ne_of_ne_of_abs_abscissa_le_one hne ha)

private lemma getElem_zero_sortedList_of_min {S : Finset (ℕ × ℕ)} {p₀ : ℕ × ℕ} (hp₀ : p₀ ∈ S)
    (hmin : ∀ q ∈ S, q ≠ p₀ → level p₀ < level q) :
    ∃ h0 : 0 < (sortedList S).length, (sortedList S)[0] = p₀ := by
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (mem_sortedList.mpr hp₀)
  have h0 : 0 < (sortedList S).length := Nat.zero_lt_of_lt hidx
  refine ⟨h0, ?_⟩
  by_cases hz : idx = 0
  · subst idx; exact heq
  · have hne : (sortedList S)[0] ≠ p₀ := fun hsame ↦ hz (((nodup_sortedList S).getElem_inj_iff
      (hi := h0) (hj := hidx)).mp (hsame.trans heq.symm)).symm
    have hlt : level (sortedList S)[idx] < level (sortedList S)[0] :=
      heq ▸ hmin _ (mem_sortedList.mp (List.getElem_mem h0)) hne
    exact absurd (idx_lt_of_level_lt hidx h0 hlt) (by omega)

private def dropContrib (h : ℤ) (q : ℕ × ℕ) : ℕ :=
  if abscissa q = h then level q + 2 else if |abscissa q - h| = 1 then level q + 1 else 0
private def dropLevel (S : Finset (ℕ × ℕ)) (h : ℤ) : ℕ := S.sup (dropContrib h)
private def dropPoint (S : Finset (ℕ × ℕ)) (h : ℤ) : ℕ × ℕ := pointOfLH (dropLevel S h) h
private def dropOne (S : Finset (ℕ × ℕ)) (h : ℤ) : Finset (ℕ × ℕ) := insert (dropPoint S h) S

private lemma le_dropLevel_of_abscissa_eq {S : Finset (ℕ × ℕ)} {q : ℕ × ℕ} {h : ℤ}
    (hq : q ∈ S) (hh : abscissa q = h) : level q + 2 ≤ dropLevel S h := by
  have hle : dropContrib h q ≤ dropLevel S h := Finset.le_sup hq
  simpa [dropContrib, hh] using hle

private lemma le_dropLevel_of_abs_sub_eq_one {S : Finset (ℕ × ℕ)} {q : ℕ × ℕ} {h : ℤ}
    (hq : q ∈ S) (hh : |abscissa q - h| = 1) : level q + 1 ≤ dropLevel S h := by
  have hne : abscissa q ≠ h := fun heq ↦ by rw [heq, sub_self, abs_zero] at hh; omega
  have hle : dropContrib h q ≤ dropLevel S h := Finset.le_sup hq
  simpa [dropContrib, hne, hh] using hle

private lemma dropStep_of_adj_dom {T : Finset (ℕ × ℕ)} {h : ℤ} (hT : IsDirectedAnimal T)
    (hw : ∃ w ∈ T, |abscissa w - h| = 1)
    (hdom : ∀ r ∈ T, abscissa r = h → ∃ u ∈ T, |abscissa u - h| = 1 ∧ level r < level u) :
    let p := dropPoint T h
    level p = dropLevel T h ∧ abscissa p = h ∧
      (∃ u ∈ T, |abscissa u - h| = 1 ∧ level u + 1 = level p) ∧
      p ∉ T ∧ IsDirectedAnimal (insert p T) ∧
      (∀ r ∈ T, |abscissa r - h| ≤ 1 → level r < level p) := by
  obtain ⟨w, hwT, hwh⟩ := hw
  have hpos : 1 ≤ dropLevel T h := le_trans (by omega) (le_dropLevel_of_abs_sub_eq_one hwT hwh)
  obtain ⟨q, hqT, hsup⟩ := Finset.exists_mem_eq_sup T ⟨w, hwT⟩ (dropContrib h)
  have hq_pos : 1 ≤ dropContrib h q := by dsimp [dropLevel] at hpos; omega
  obtain ⟨u, huT, huh, hlu⟩ : ∃ u ∈ T, |abscissa u - h| = 1 ∧ level u + 1 = dropLevel T h := by
    dsimp [dropContrib] at hsup hq_pos
    split_ifs at hsup hq_pos with hqh hq1
    · obtain ⟨u, huT, huh, _⟩ := hdom q hqT hqh
      have hle1 := le_dropLevel_of_abs_sub_eq_one huT huh
      exact ⟨u, huT, huh, by dsimp [dropLevel] at hle1 ⊢; omega⟩
    · exact ⟨q, hqT, hq1, hsup.symm⟩
    · omega
  have hv : ValidLH (dropLevel T h) h := hlu ▸ validLH_of_adj huh
  have hlp : level (dropPoint T h) = dropLevel T h := level_pointOfLH hv
  have hap : abscissa (dropPoint T h) = h := abscissa_pointOfLH hv
  have hlt_all : ∀ r ∈ T, |abscissa r - h| ≤ 1 → level r < level (dropPoint T h) :=
    fun r hrT hr_le ↦ by
      rw [hlp]; by_cases hrh : abscissa r = h
      · have := le_dropLevel_of_abscissa_eq hrT hrh; omega
      · have := le_dropLevel_of_abs_sub_eq_one hrT (abs_sub_eq_one_of_le_one hr_le hrh); omega
  have hp_not_mem : dropPoint T h ∉ T := fun hpT ↦
    Nat.lt_irrefl _ (hlt_all _ hpT (by rw [hap, sub_self, abs_zero]; norm_num))
  have hins : IsDirectedAnimal (insert (dropPoint T h) T) := by
    rw [isDirectedAnimal_iff_exists_parent] at hT ⊢; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact Or.inr ⟨u, Finset.mem_insert_of_mem huT, hlp.symm ▸ hlu, by rwa [hap, abs_sub_comm]⟩
    · exact (hT x hxT).imp id fun ⟨v, hvT, hlv, hav⟩ ↦ ⟨v, Finset.mem_insert_of_mem hvT, hlv, hav⟩
  exact ⟨hlp, hap, ⟨u, huT, huh, hlp.symm ▸ hlu⟩, hp_not_mem, hins, hlt_all⟩

private lemma dropOne_eq_insert_of_cut {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ}
    (hcut : ∀ q ∈ S, |abscissa q - abscissa p| ≤ 1 → level q < level p)
    (hpar : ∃ u ∈ S, level u + 1 = level p ∧ |abscissa p - abscissa u| = 1) :
    dropOne S (abscissa p) = insert p S := by
  obtain ⟨u, huS, hlu, hau⟩ := hpar
  have hle1 : dropLevel S (abscissa p) ≤ level p := Finset.sup_le fun q hqS ↦ by
    dsimp [dropContrib]; split_ifs with hqh hq1
    · exact level_add_two_le_of_abscissa_eq
        (hcut q hqS (by rw [hqh, sub_self, abs_zero]; norm_num)) hqh
    · have := hcut q hqS (by rw [hq1]); omega
    · exact Nat.zero_le _
  rw [abs_sub_comm] at hau
  have hd : dropLevel S (abscissa p) = level p :=
    le_antisymm hle1 (hlu ▸ le_dropLevel_of_abs_sub_eq_one huS hau)
  dsimp [dropOne, dropPoint]; rw [hd, pointOfLH_level_abscissa]

private def dropPrefix (H₀ : Finset (ℕ × ℕ)) (δ : ℤ) (L : List (ℕ × ℕ)) : ℕ → Finset (ℕ × ℕ)
  | 0 => H₀
  | k + 1 => if hk : k < L.length then dropOne (dropPrefix H₀ δ L k) (abscissa L[k] + δ)
             else dropPrefix H₀ δ L k

private def dropImg (H₀ : Finset (ℕ × ℕ)) (δ : ℤ) (L : List (ℕ × ℕ)) (k : ℕ)
    (_ : k < L.length) : ℕ × ℕ := dropPoint (dropPrefix H₀ δ L k) (abscissa L[k] + δ)

private lemma dropPrefix_succ_of_lt (H₀ : Finset (ℕ × ℕ)) (δ : ℤ) (L : List (ℕ × ℕ))
    {k : ℕ} (hk : k < L.length) :
    dropPrefix H₀ δ L (k + 1) = insert (dropImg H₀ δ L k hk) (dropPrefix H₀ δ L k) := by
  simp [dropPrefix, hk, dropOne, dropImg]

private lemma subset_dropPrefix {H₀ : Finset (ℕ × ℕ)} {δ : ℤ} {L : List (ℕ × ℕ)} {i k : ℕ}
    (hik : i ≤ k) : dropPrefix H₀ δ L i ⊆ dropPrefix H₀ δ L k := by
  induction k with
  | zero => obtain rfl : i = 0 := by omega
            exact Finset.Subset.rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact Finset.Subset.rfl
    · refine Finset.Subset.trans (ih (Nat.lt_succ_iff.mp hlt)) ?_
      dsimp [dropPrefix]; split_ifs <;> [exact Finset.subset_insert _ _; exact Finset.Subset.rfl]

private lemma mem_dropPrefix_iff {H₀ : Finset (ℕ × ℕ)} {δ : ℤ} {L : List (ℕ × ℕ)} {k : ℕ}
    (hk : k ≤ L.length) {q : ℕ × ℕ} :
    q ∈ dropPrefix H₀ δ L k ↔
      q ∈ H₀ ∨ ∃ (i : ℕ) (hi : i < k), q = dropImg H₀ δ L i (lt_of_lt_of_le hi hk) := by
  induction k with
  | zero => simp [dropPrefix]
  | succ m ih =>
    have hm : m < L.length := Nat.lt_of_succ_le hk
    rw [dropPrefix_succ_of_lt H₀ δ L hm, Finset.mem_insert, ih hm.le]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hH | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact Or.inl hH
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro (hH | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hH)
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)

private lemma dropPrefix_eq_of_bij {A H₀ : Finset (ℕ × ℕ)} {δ : ℤ} {L : List (ℕ × ℕ)}
    (hA : IsDirectedAnimal A) (hH₀ : H₀ ⊆ A)
    (hne0 : ∀ p ∈ A \ H₀, p ≠ (0, 0))
    (hcut : ∀ p ∈ A \ H₀, ∀ q ∈ H₀, |abscissa q - abscissa p| ≤ 1 → level q < level p)
    (f : Fin L.length → ℕ × ℕ)
    (hsurj : ∀ x, (∃ i : Fin L.length, f i = x) ↔ x ∈ A \ H₀)
    (habsc : ∀ i : Fin L.length, abscissa L[i.val] + δ = abscissa (f i))
    (htop : ∀ i j : Fin L.length,
      i.val < j.val → |abscissa (f i) - abscissa (f j)| ≤ 1 → level (f i) < level (f j)) :
    dropPrefix H₀ δ L L.length = A := by
  suffices hstep : ∀ k ≤ L.length, dropPrefix H₀ δ L k =
      H₀ ∪ (Finset.univ.filter (fun i : Fin L.length ↦ i.val < k)).image f by
    rw [hstep L.length le_rfl]; ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hxA ↦ ?_⟩
    · rintro (hxH | ⟨i, _, rfl⟩); · exact hH₀ hxH
      exact (Finset.mem_sdiff.mp ((hsurj (f i)).mp ⟨i, rfl⟩)).1
    · by_cases hxH : x ∈ H₀; · exact Or.inl hxH
      obtain ⟨i, rfl⟩ := (hsurj x).mpr (Finset.mem_sdiff.mpr ⟨hxA, hxH⟩)
      exact Or.inr ⟨i, i.isLt, rfl⟩
  intro k hk; induction k with
  | zero => simp [dropPrefix]
  | succ m ih =>
    have hm : m < L.length := Nat.lt_of_succ_le hk
    let idx : Fin L.length := ⟨m, hm⟩
    have hf_mem : f idx ∈ A \ H₀ := (hsurj (f idx)).mp ⟨idx, rfl⟩
    obtain ⟨u, huA, hlu, hau⟩ := ((isDirectedAnimal_iff_exists_parent A).mp hA (f idx)
      (Finset.mem_sdiff.mp hf_mem).1).resolve_left (hne0 _ hf_mem)
    have hu_in : u ∈ dropPrefix H₀ δ L m := by
      rw [ih hm.le, Finset.mem_union]
      by_cases huH : u ∈ H₀; · exact Or.inl huH
      obtain ⟨j, rfl⟩ := (hsurj u).mpr (Finset.mem_sdiff.mpr ⟨huA, huH⟩)
      refine Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      by_contra hjm; rcases eq_or_lt_of_le (Nat.not_lt.mp hjm) with heq | hlt
      · subst idx; have : j = ⟨m, hm⟩ := Fin.ext heq.symm; subst this; omega
      · have := htop idx j hlt (by rw [hau]); omega
    have hcut_m : ∀ q ∈ dropPrefix H₀ δ L m,
        |abscissa q - abscissa (f idx)| ≤ 1 → level q < level (f idx) := fun q hq haq ↦ by
      rcases Finset.mem_union.mp (ih hm.le ▸ hq) with hqH | hqImg
      · exact hcut (f idx) hf_mem q hqH haq
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hqImg
        exact htop j idx (Finset.mem_filter.mp hj).2 haq
    have hdrop : dropOne (dropPrefix H₀ δ L m) (abscissa L[m] + δ) =
        insert (f idx) (dropPrefix H₀ δ L m) :=
      habsc idx ▸ dropOne_eq_insert_of_cut hcut_m ⟨u, hu_in, hlu, hau⟩
    simp only [dropPrefix, hm, ↓reduceDIte]; rw [hdrop, ih hm.le]
    have hfilt : Finset.univ.filter (fun i : Fin L.length ↦ i.val < m + 1) =
        insert idx (Finset.univ.filter (fun i : Fin L.length ↦ i.val < m)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; dsimp [idx]; omega
    rw [hfilt, Finset.image_insert]; ext x; simp

/-! ### 3. Heap dependency cones and the pyramid decomposition bijection -/

private def HeapStep (A : Finset (ℕ × ℕ)) (p q : ℕ × ℕ) : Prop :=
  p ∈ A ∧ q ∈ A ∧ |abscissa q - abscissa p| ≤ 1 ∧ level p < level q

private noncomputable def cone (A : Finset (ℕ × ℕ)) (p₀ : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  by classical exact A.filter fun q ↦ Relation.ReflTransGen (HeapStep A) p₀ q

private lemma mem_cone_iff {A : Finset (ℕ × ℕ)} {p₀ q : ℕ × ℕ} :
    q ∈ cone A p₀ ↔ q ∈ A ∧ Relation.ReflTransGen (HeapStep A) p₀ q := by
  unfold cone; classical exact Finset.mem_filter

private lemma self_mem_cone {A : Finset (ℕ × ℕ)} {p₀ : ℕ × ℕ} (hp₀ : p₀ ∈ A) : p₀ ∈ cone A p₀ :=
  mem_cone_iff.mpr ⟨hp₀, .refl⟩

private lemma cone_subset {A : Finset (ℕ × ℕ)} {p₀ : ℕ × ℕ} : cone A p₀ ⊆ A :=
  fun _ hq ↦ (mem_cone_iff.mp hq).1

private lemma mem_cone_of_step {A : Finset (ℕ × ℕ)} {p₀ p q : ℕ × ℕ}
    (hp : p ∈ cone A p₀) (hq : q ∈ A) (ha : |abscissa q - abscissa p| ≤ 1)
    (hl : level p < level q) : q ∈ cone A p₀ :=
  let ⟨hpA, hreach⟩ := mem_cone_iff.mp hp; mem_cone_iff.mpr ⟨hq, hreach.tail ⟨hpA, hq, ha, hl⟩⟩

private lemma level_lt_of_mem_cone_ne {A : Finset (ℕ × ℕ)} {p₀ q : ℕ × ℕ}
    (hq : q ∈ cone A p₀) (hne : q ≠ p₀) : level p₀ < level q := by
  have hreach := (mem_cone_iff.mp hq).2; clear hq
  induction hreach with
  | refl => exact absurd rfl hne
  | @tail b c _ hbc ih =>
    rcases eq_or_ne b p₀ with rfl | hbne
    · exact hbc.2.2.2
    · exact lt_trans (ih hbne) hbc.2.2.2

private lemma exists_pred_of_mem_cone_ne {A : Finset (ℕ × ℕ)} {p₀ q : ℕ × ℕ}
    (hq : q ∈ cone A p₀) (hne : q ≠ p₀) :
    ∃ u ∈ cone A p₀, |abscissa q - abscissa u| ≤ 1 ∧ level u < level q := by
  rcases (mem_cone_iff.mp hq).2.cases_tail with rfl | ⟨u, hpu, huq⟩
  · exact absurd rfl hne
  · exact ⟨u, mem_cone_iff.mpr ⟨huq.1, hpu⟩, huq.2.2.1, huq.2.2.2⟩

private lemma isDirectedAnimal_sdiff_cone {A : Finset (ℕ × ℕ)} {p₀ : ℕ × ℕ}
    (hA : IsDirectedAnimal A) : IsDirectedAnimal (A \ cone A p₀) := by
  rw [isDirectedAnimal_iff_exists_parent] at hA ⊢; intro r hr
  obtain ⟨hrA, hr_not⟩ := Finset.mem_sdiff.mp hr
  exact (hA r hrA).imp id fun ⟨u, huA, hlu, hau⟩ ↦
    ⟨u, Finset.mem_sdiff.mpr ⟨huA, fun huC ↦ hr_not (mem_cone_of_step huC hrA (by rw [hau])
      (by omega))⟩, hlu, hau⟩

private lemma cone_cut {A : Finset (ℕ × ℕ)} {p₀ : ℕ × ℕ} :
    ∀ p ∈ cone A p₀, ∀ q ∈ A \ cone A p₀, |abscissa q - abscissa p| ≤ 1 → level q < level p := by
  intro p hp q hq ha; obtain ⟨hqA, hq_not⟩ := Finset.mem_sdiff.mp hq
  have hne : q ≠ p := fun heq ↦ hq_not (heq ▸ hp)
  rcases lt_or_gt_of_ne (level_ne_of_ne_of_abs_abscissa_le_one hne ha) with hlt | hgt
  · exact hlt
  · exact absurd (mem_cone_of_step hp hqA ha hgt) hq_not

private lemma level_pos_of_ne_zero {p : ℕ × ℕ} (hp : p ≠ (0, 0)) : 0 < level p := by
  by_contra h0; apply hp; ext <;> dsimp [level] at h0 <;> omega

private lemma exists_mem_abscissa_neg_one {A : Finset (ℕ × ℕ)} (hA : IsDirectedAnimal A) :
    ∀ {p : ℕ × ℕ}, p ∈ A → abscissa p < 0 → ∃ q ∈ A, abscissa q = -1 := by
  suffices ∀ l : ℕ, ∀ p : ℕ × ℕ, p ∈ A → level p = l → abscissa p < 0 →
      ∃ q ∈ A, abscissa q = -1 from fun {p} hp ha ↦ this (level p) p hp rfl ha
  intro l; refine Nat.strong_induction_on l fun l ih p hp hl ha ↦ ?_
  by_cases h1 : abscissa p = -1
  · exact ⟨p, hp, h1⟩
  · have hp0 : p ≠ (0, 0) := fun heq ↦ by rw [heq] at ha; simp [abscissa] at ha
    obtain ⟨u, huA, hlu, hau⟩ :=
      ((isDirectedAnimal_iff_exists_parent A).mp hA p hp).resolve_left hp0
    have hau' : abscissa u < 0 := by
      rcases le_or_gt (abscissa p - abscissa u) 0 with hle | hgt
      · rw [abs_of_nonpos hle] at hau; omega
      · rw [abs_of_pos hgt] at hau; omega
    exact ih (level u) (by omega) u huA rfl hau'

private lemma exists_lt_level_abscissa_eq_of_gt {D : Finset (ℕ × ℕ)} (hD : IsDirectedAnimal D)
    {h : ℤ} (hh : 0 ≤ h) :
    ∀ {p : ℕ × ℕ}, p ∈ D → h < abscissa p → ∃ v ∈ D, level v < level p ∧ abscissa v = h := by
  suffices ∀ l : ℕ, ∀ p : ℕ × ℕ, p ∈ D → level p = l → h < abscissa p →
      ∃ v ∈ D, level v < level p ∧ abscissa v = h from fun {p} hp ha ↦ this (level p) p hp rfl ha
  intro l; refine Nat.strong_induction_on l fun l ih p hp hl ha ↦ ?_
  have hp0 : p ≠ (0, 0) := fun heq ↦ by rw [heq] at ha; dsimp [abscissa] at ha; omega
  obtain ⟨u, huD, hlu, hau⟩ :=
    ((isDirectedAnimal_iff_exists_parent D).mp hD p hp).resolve_left hp0
  have hle_u : h ≤ abscissa u := by
    rcases le_or_gt (abscissa p - abscissa u) 0 with hle | hgt
    · rw [abs_of_nonpos hle] at hau; omega
    · rw [abs_of_pos hgt] at hau; omega
  rcases eq_or_lt_of_le hle_u with rfl | hlt_u
  · exact ⟨u, huD, by omega, rfl⟩
  · obtain ⟨v, hvD, hlv, hav⟩ := ih (level u) (by omega) u huD rfl hlt_u
    exact ⟨v, hvD, by omega, hav⟩

private def negOneCells (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := A.filter fun p ↦ abscissa p = -1

private lemma isOctantDirectedAnimal_iff_negOneCells_empty {A : Finset (ℕ × ℕ)}
    (hA : IsDirectedAnimal A) : IsOctantDirectedAnimal A ↔ negOneCells A = ∅ := by
  rw [isOctantDirectedAnimal_iff, negOneCells, Finset.filter_eq_empty_iff]
  refine ⟨fun ⟨_, hoct⟩ p hp ↦ by have := abscissa_nonneg_iff.mpr (hoct p hp); omega,
    fun hemp ↦ ⟨hA, fun p hp ↦ ?_⟩⟩
  rw [← abscissa_nonneg_iff]; by_contra hlt
  obtain ⟨q, hqA, haq⟩ := exists_mem_abscissa_neg_one hA hp (lt_of_not_ge hlt)
  exact hemp hqA haq

private def minNegOne (A : Finset (ℕ × ℕ)) : ℕ × ℕ := (sortedList (negOneCells A)).headD (0, 0)

private lemma minNegOne_eq_getElem_zero {A : Finset (ℕ × ℕ)} (hne : (negOneCells A).Nonempty) :
    ∃ h0 : 0 < (sortedList (negOneCells A)).length,
      minNegOne A = (sortedList (negOneCells A))[0] := by
  have h0 : 0 < (sortedList (negOneCells A)).length :=
    (length_sortedList _).symm ▸ Finset.card_pos.mpr hne
  refine ⟨h0, ?_⟩; unfold minNegOne
  generalize sortedList (negOneCells A) = L at h0 ⊢
  cases L <;> [simp at h0; rfl]

private lemma minNegOne_mem {A : Finset (ℕ × ℕ)} (hne : (negOneCells A).Nonempty) :
    minNegOne A ∈ A ∧ abscissa (minNegOne A) = -1 :=
  let ⟨h0, heq⟩ := minNegOne_eq_getElem_zero hne
  Finset.mem_filter.mp (heq ▸ mem_sortedList.mp (List.getElem_mem h0))

private lemma level_minNegOne_lt {A : Finset (ℕ × ℕ)} (hne : (negOneCells A).Nonempty)
    {q : ℕ × ℕ} (hqA : q ∈ A) (haq : abscissa q = -1) (hqne : q ≠ minNegOne A) :
    level (minNegOne A) < level q := by
  obtain ⟨h0, heq⟩ := minNegOne_eq_getElem_zero hne
  have hqN : q ∈ negOneCells A := Finset.mem_filter.mpr ⟨hqA, haq⟩
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (mem_sortedList.mpr hqN)
  have hj_pos : 0 < j := by
    by_contra hj0; obtain rfl : j = 0 := by omega
    exact hqne (hj_eq.symm.trans heq.symm)
  have hlt := level_lt_of_idx_lt_of_adj hj_pos hj
    (by rw [← heq, hj_eq, (minNegOne_mem hne).2, haq]; norm_num)
  rwa [← heq, hj_eq] at hlt

private lemma minNegOne_eq_of_min {A : Finset (ℕ × ℕ)} {p₀ : ℕ × ℕ} (hp₀ : p₀ ∈ A)
    (ha₀ : abscissa p₀ = -1) (hmin : ∀ q ∈ A, abscissa q = -1 → q ≠ p₀ → level p₀ < level q) :
    minNegOne A = p₀ := by
  have hp₀N : p₀ ∈ negOneCells A := Finset.mem_filter.mpr ⟨hp₀, ha₀⟩
  obtain ⟨_, heq⟩ := getElem_zero_sortedList_of_min hp₀N fun q hq hne ↦
    hmin q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 hne
  exact (minNegOne_eq_getElem_zero ⟨p₀, hp₀N⟩).2.trans heq

private lemma sdiff_cone_minNegOne_props {A : Finset (ℕ × ℕ)} (hA : IsDirectedAnimal A)
    (hne : (negOneCells A).Nonempty) :
    IsOctantDirectedAnimal (A \ cone A (minNegOne A)) ∧ (0, 0) ∈ A \ cone A (minNegOne A) := by
  obtain ⟨hp₀A, ha₀⟩ := minNegOne_mem hne
  have hl₀ : 1 ≤ level (minNegOne A) := by dsimp [level, abscissa] at ha₀ ⊢; omega
  have h0B : (0, 0) ∈ A \ cone A (minNegOne A) := by
    refine Finset.mem_sdiff.mpr ⟨zero_mem_of_isDirectedAnimal hA ⟨_, hp₀A⟩, fun h0C ↦ ?_⟩
    rcases eq_or_ne (0, 0) (minNegOne A) with heq | hne0
    · rw [← heq] at hl₀; simp [level] at hl₀
    · have := level_lt_of_mem_cone_ne h0C hne0; simp [level] at this
  refine ⟨(isOctantDirectedAnimal_iff_negOneCells_empty (isDirectedAnimal_sdiff_cone hA)).mpr ?_,
    h0B⟩
  rw [negOneCells, Finset.filter_eq_empty_iff]; intro q hqB haq
  obtain ⟨hqA, hq_not⟩ := Finset.mem_sdiff.mp hqB
  have hq_ne : q ≠ minNegOne A := fun heq ↦ hq_not (heq.symm ▸ self_mem_cone hp₀A)
  exact hq_not (mem_cone_of_step (self_mem_cone hp₀A) hqA (by rw [haq, ha₀]; norm_num)
    (level_minNegOne_lt hne hqA haq hq_ne))

private lemma exists_adj_between_in_cone {A : Finset (ℕ × ℕ)} (hA : IsDirectedAnimal A)
    {p₀ r q : ℕ × ℕ} (hr : r ∈ cone A p₀) (hq : q ∈ cone A p₀)
    (ha : abscissa r = abscissa q) (hl : level r < level q) :
    ∃ v ∈ cone A p₀, |abscissa q - abscissa v| = 1 ∧ level r < level v ∧ level v < level q := by
  have hle2 := level_add_two_le_of_abscissa_eq hl ha
  have hq0 : q ≠ (0, 0) := fun heq ↦ by rw [heq] at hle2; simp [level] at hle2
  obtain ⟨v, hvA, hlv, hav⟩ :=
    ((isDirectedAnimal_iff_exists_parent A).mp hA q (cone_subset hq)).resolve_left hq0
  exact ⟨v, mem_cone_of_step hr hvA (by rw [ha, abs_sub_comm]; exact le_of_eq hav) (by omega),
    hav, by omega, by omega⟩

private lemma exists_adj_pred_in_cone {A : Finset (ℕ × ℕ)} (hA : IsDirectedAnimal A)
    {p₀ q : ℕ × ℕ} (hq : q ∈ cone A p₀) (hne : q ≠ p₀) :
    ∃ v ∈ cone A p₀, |abscissa q - abscissa v| = 1 ∧ level v < level q := by
  obtain ⟨u, huC, hau, hlu⟩ := exists_pred_of_mem_cone_ne hq hne
  by_cases heq : abscissa u = abscissa q
  · obtain ⟨v, hvC, hav, _, hlv⟩ := exists_adj_between_in_cone hA huC hq heq hlu
    exact ⟨v, hvC, hav, hlv⟩
  · exact ⟨u, huC, abs_sub_eq_one_of_le_one hau (Ne.symm heq), hlu⟩

private noncomputable abbrev coneList (A : Finset (ℕ × ℕ)) (p₀ : ℕ × ℕ) : List (ℕ × ℕ) :=
  sortedList ((cone A p₀).erase p₀)
private abbrev dropImgVec (H₀ : Finset (ℕ × ℕ)) (δ : ℤ) (L : List (ℕ × ℕ))
    (i : Fin L.length) : ℕ × ℕ := dropImg H₀ δ L i.val i.isLt
private noncomputable def dropCone (A : Finset (ℕ × ℕ)) (p₀ : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  dropPrefix {(0, 0)} 1 (coneList A p₀) (coneList A p₀).length
private noncomputable def liftCone (B D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  dropPrefix B (-1) (sortedList D) (sortedList D).length

private lemma dropImg_inj_of_notMem {H₀ : Finset (ℕ × ℕ)} {δ : ℤ} {L : List (ℕ × ℕ)}
    (hnot : ∀ i : Fin L.length, dropImgVec H₀ δ L i ∉ dropPrefix H₀ δ L i.val) :
    Function.Injective (dropImgVec H₀ δ L) ∧ ∀ i : Fin L.length, dropImgVec H₀ δ L i ∉ H₀ := by
  refine ⟨fun i j heq ↦ ?_, fun i hH ↦ hnot i (subset_dropPrefix (Nat.zero_le i.val) hH)⟩
  by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hnot j (heq ▸ (mem_dropPrefix_iff j.isLt.le).mpr (Or.inr ⟨i.val, hlt, rfl⟩))
  · exact hnot i (heq.symm ▸ (mem_dropPrefix_iff i.isLt.le).mpr (Or.inr ⟨j.val, hgt, rfl⟩))

private lemma dropPrefix_inv_of_step {H₀ : Finset (ℕ × ℕ)} {δ : ℤ} {L : List (ℕ × ℕ)}
    (hH₀ : IsDirectedAnimal H₀)
    (hstep : ∀ (m : ℕ) (hm : m < L.length),
      (∀ i : Fin L.length, i.val < m →
        dropImgVec H₀ δ L i ∉ dropPrefix H₀ δ L i.val ∧
          abscissa (dropImgVec H₀ δ L i) = abscissa L[i.val] + δ) →
      (∀ q ∈ H₀, ∀ i : Fin L.length, i.val < m →
        |abscissa q - abscissa (dropImgVec H₀ δ L i)| ≤ 1 →
        level q < level (dropImgVec H₀ δ L i)) →
      (∀ i j : Fin L.length, i.val < j.val → j.val < m →
        |abscissa (dropImgVec H₀ δ L i) - abscissa (dropImgVec H₀ δ L j)| ≤ 1 →
        level (dropImgVec H₀ δ L i) < level (dropImgVec H₀ δ L j)) →
      (∃ w ∈ dropPrefix H₀ δ L m, |abscissa w - (abscissa L[m] + δ)| = 1) ∧
        (∀ r ∈ dropPrefix H₀ δ L m, abscissa r = abscissa L[m] + δ →
          ∃ u ∈ dropPrefix H₀ δ L m,
            |abscissa u - (abscissa L[m] + δ)| = 1 ∧ level r < level u)) :
    ∀ t ≤ L.length,
      IsDirectedAnimal (dropPrefix H₀ δ L t) ∧ (dropPrefix H₀ δ L t).card = H₀.card + t ∧
      (∀ i : Fin L.length, i.val < t → dropImgVec H₀ δ L i ∉ dropPrefix H₀ δ L i.val ∧
        abscissa (dropImgVec H₀ δ L i) = abscissa L[i.val] + δ) ∧
      (∀ q ∈ H₀, ∀ i : Fin L.length, i.val < t →
        |abscissa q - abscissa (dropImgVec H₀ δ L i)| ≤ 1 →
        level q < level (dropImgVec H₀ δ L i)) ∧
      (∀ i j : Fin L.length, i.val < j.val → j.val < t →
        |abscissa (dropImgVec H₀ δ L i) - abscissa (dropImgVec H₀ δ L j)| ≤ 1 →
        level (dropImgVec H₀ δ L i) < level (dropImgVec H₀ δ L j)) := by
  intro t ht; induction t with
  | zero => exact ⟨hH₀, by simp [dropPrefix], fun _ hi ↦ by omega, fun _ _ _ hi ↦ by omega,
      fun _ _ _ hj ↦ by omega⟩
  | succ m ih =>
    have hm : m < L.length := Nat.lt_of_succ_le ht
    obtain ⟨hTm, hcard_m, hg_m, hcut_m, htop_m⟩ := ih hm.le
    obtain ⟨hw, hdom⟩ := hstep m hm hg_m hcut_m htop_m
    obtain ⟨_, hap, _, hp_not, hins, hlt_all⟩ := dropStep_of_adj_dom hTm hw hdom
    have hT_succ : dropPrefix H₀ δ L (m + 1) =
        insert (dropImgVec H₀ δ L ⟨m, hm⟩) (dropPrefix H₀ δ L m) :=
      dropPrefix_succ_of_lt H₀ δ L hm
    have hg_eq : dropImgVec H₀ δ L ⟨m, hm⟩ =
        dropPoint (dropPrefix H₀ δ L m) (abscissa L[m] + δ) := rfl
    rw [← hg_eq] at hap hp_not hins hlt_all
    have hH_sub : H₀ ⊆ dropPrefix H₀ δ L m := subset_dropPrefix (Nat.zero_le m)
    refine ⟨hT_succ ▸ hins, ?_, fun i hi ↦ ?_, fun q hqH i hi hadj ↦ ?_,
      fun i j hij hj hadj ↦ ?_⟩
    · rw [hT_succ, Finset.card_insert_of_notMem hp_not, hcard_m]; omega
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
      · obtain rfl : i = ⟨m, hm⟩ := Fin.ext heq; exact ⟨hp_not, hap⟩
      · exact hg_m i hlt
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
      · obtain rfl : i = ⟨m, hm⟩ := Fin.ext heq; exact hlt_all q (hH_sub hqH) (hap ▸ hadj)
      · exact hcut_m q hqH i hlt hadj
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hlt
      · obtain rfl : j = ⟨m, hm⟩ := Fin.ext heq
        exact hlt_all _ ((mem_dropPrefix_iff hm.le).mpr (Or.inr ⟨i.val, hij, rfl⟩)) (hap ▸ hadj)
      · exact htop_m i j hij hlt hadj

private lemma dropPrefix_eq_of_equiv {ι : Type*} {A₁ H₂ A₂ : Finset (ℕ × ℕ)} {δ : ℤ}
    (hA₁ : IsDirectedAnimal A₁) (hH₂ : H₂ ⊆ A₁) (hne0 : ∀ p ∈ A₁ \ H₂, p ≠ (0, 0))
    (hcut : ∀ p ∈ A₁ \ H₂, ∀ q ∈ H₂, |abscissa q - abscissa p| ≤ 1 → level q < level p)
    (cVal dVal : ι → ℕ × ℕ) (hc_inj : Function.Injective cVal) (hd_inj : Function.Injective dVal)
    (hc_surj : ∀ x, (∃ o, cVal o = x) ↔ x ∈ A₁ \ H₂)
    (hd_surj : ∀ x, (∃ o, dVal o = x) ↔ x ∈ A₂)
    (habsc : ∀ o, abscissa (dVal o) + δ = abscissa (cVal o))
    (hord : ∀ o₁ o₂, |abscissa (cVal o₁) - abscissa (cVal o₂)| ≤ 1 →
      level (cVal o₁) < level (cVal o₂) → level (dVal o₁) < level (dVal o₂)) :
    dropPrefix H₂ δ (sortedList A₂) (sortedList A₂).length = A₁ := by
  have hex : ∀ i : Fin (sortedList A₂).length, ∃ o, dVal o = (sortedList A₂)[i.val] := fun i ↦
    (hd_surj _).mpr (mem_sortedList.mp (List.getElem_mem i.isLt))
  let oOf : Fin (sortedList A₂).length → ι := fun i ↦ Classical.choose (hex i)
  have hoOf : ∀ i, dVal (oOf i) = (sortedList A₂)[i.val] := fun i ↦ Classical.choose_spec (hex i)
  let f : Fin (sortedList A₂).length → ℕ × ℕ := fun i ↦ cVal (oOf i)
  refine dropPrefix_eq_of_bij hA₁ hH₂ hne0 hcut f (fun x ↦ ?_) (fun i ↦ ?_)
    (fun i j hij hadj ↦ ?_)
  · refine ⟨fun ⟨i, hfi⟩ ↦ (hc_surj x).mp ⟨oOf i, hfi⟩, fun hx ↦ ?_⟩
    obtain ⟨o, rfl⟩ := (hc_surj x).mpr hx
    obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem (mem_sortedList.mpr ((hd_surj _).mp ⟨o, rfl⟩))
    exact ⟨⟨k, hk⟩, congrArg cVal (hd_inj ((hoOf ⟨k, hk⟩).trans hk_eq))⟩
  · rw [← hoOf i, habsc (oOf i)]
  · have h1 := habsc (oOf i); rw [hoOf i] at h1; have h2 := habsc (oOf j); rw [hoOf j] at h2
    have hadj_L : |abscissa (sortedList A₂)[i.val] - abscissa (sortedList A₂)[j.val]| ≤ 1 := by
      rwa [show abscissa (sortedList A₂)[i.val] - abscissa (sortedList A₂)[j.val] =
        abscissa (f i) - abscissa (f j) by dsimp [f]; omega]
    have hd_lt : level (dVal (oOf i)) < level (dVal (oOf j)) := by
      rw [hoOf i, hoOf j]; exact level_lt_of_idx_lt_of_adj hij j.isLt hadj_L
    have ho_ne : oOf i ≠ oOf j := fun heq ↦ Nat.lt_irrefl _ (heq ▸ hd_lt)
    rcases lt_or_gt_of_ne (level_ne_of_ne_of_abs_abscissa_le_one
      (fun heq ↦ ho_ne (hc_inj heq)) hadj) with hlt | hgt
    · exact hlt
    · exact absurd (hord (oOf j) (oOf i) (by rwa [abs_sub_comm]) hgt) (Nat.not_lt.mpr hd_lt.le)

private lemma dropCone_props {A : Finset (ℕ × ℕ)} {p₀ : ℕ × ℕ} (hA : IsDirectedAnimal A)
    (hp₀ : p₀ ∈ A) (ha₀ : abscissa p₀ = -1) :
    IsDirectedAnimal (dropCone A p₀) ∧ (dropCone A p₀).card = (cone A p₀).card ∧
      ((∀ p ∈ A, -1 ≤ abscissa p) → IsOctantDirectedAnimal (dropCone A p₀)) ∧
      liftCone (A \ cone A p₀) (dropCone A p₀) = A := by
  have hinv := dropPrefix_inv_of_step (H₀ := {(0, 0)}) (δ := 1) (L := coneList A p₀)
    isDirectedAnimal_singleton_zero fun m hm hg_m _ htop_m ↦ by
      obtain ⟨hq_ne, hqC⟩ := Finset.mem_erase.mp (mem_sortedList.mp (List.getElem_mem hm))
      set h : ℤ := abscissa (coneList A p₀)[m] + 1
      have h0_mem : (0, 0) ∈ dropPrefix {(0, 0)} 1 (coneList A p₀) m :=
        subset_dropPrefix (Nat.zero_le m) (Finset.mem_singleton_self _)
      refine ⟨?_, fun r hrTm hrh ↦ ?_⟩
      · obtain ⟨v, hvC, hav, hlv⟩ := exists_adj_pred_in_cone hA hqC hq_ne
        by_cases hvp : v = p₀
        · subst v; refine ⟨(0, 0), h0_mem, ?_⟩
          rw [show abscissa (0, 0) - h = -(abscissa (coneList A p₀)[m] - abscissa p₀) by
            rw [ha₀]; dsimp [h, abscissa]; omega, abs_neg]; exact hav
        · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem
            (mem_sortedList.mpr (Finset.mem_erase.mpr ⟨hvp, hvC⟩) : v ∈ coneList A p₀)
          have hjm : j < m := idx_lt_of_level_lt hj hm (hj_eq ▸ hlv)
          refine ⟨dropImgVec {(0, 0)} 1 (coneList A p₀) ⟨j, hj⟩,
            (mem_dropPrefix_iff hm.le).mpr (Or.inr ⟨j, hjm, rfl⟩), ?_⟩
          have ha_j := (hg_m ⟨j, hj⟩ hjm).2; dsimp at ha_j; rw [ha_j, hj_eq]
          rw [show abscissa v + 1 - h = -(abscissa (coneList A p₀)[m] - abscissa v) by
            dsimp [h]; omega, abs_neg]; exact hav
      · rcases (mem_dropPrefix_iff hm.le).mp hrTm with hr0 | ⟨i, him, rfl⟩
        · rw [Finset.mem_singleton.mp hr0] at hrh ⊢
          have hrh0 : (0 : ℤ) = abscissa (coneList A p₀)[m] + 1 := hrh
          have ha_eq : abscissa p₀ = abscissa (coneList A p₀)[m] := by rw [ha₀]; omega
          obtain ⟨v, hvC, hav, hlpv, hlvq⟩ := exists_adj_between_in_cone hA (self_mem_cone hp₀)
            hqC ha_eq (level_lt_of_mem_cone_ne hqC hq_ne)
          have hvp : v ≠ p₀ := fun heq ↦ Nat.lt_irrefl _ (heq ▸ hlpv)
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem
            (mem_sortedList.mpr (Finset.mem_erase.mpr ⟨hvp, hvC⟩) : v ∈ coneList A p₀)
          have hjm : j < m := idx_lt_of_level_lt hj hm (hj_eq ▸ hlvq)
          have hg_ne0 : dropImgVec {(0, 0)} 1 (coneList A p₀) ⟨j, hj⟩ ≠ (0, 0) := fun heq ↦
            (hg_m ⟨j, hj⟩ hjm).1
              (subset_dropPrefix (Nat.zero_le j) (Finset.mem_singleton.mpr heq))
          refine ⟨dropImgVec {(0, 0)} 1 (coneList A p₀) ⟨j, hj⟩,
            (mem_dropPrefix_iff hm.le).mpr (Or.inr ⟨j, hjm, rfl⟩), ?_,
            level_pos_of_ne_zero hg_ne0⟩
          have ha_j := (hg_m ⟨j, hj⟩ hjm).2; dsimp [dropImgVec] at ha_j; rw [ha_j, hj_eq]
          rw [show abscissa v + 1 - h = -(abscissa (coneList A p₀)[m] - abscissa v) by
            dsimp [h]; omega, abs_neg]; exact hav
        · have hiL : i < (coneList A p₀).length := lt_trans him hm
          have ha_i := (hg_m ⟨i, hiL⟩ him).2; dsimp [dropImgVec] at ha_i
          have ha_eq : abscissa (coneList A p₀)[i] = abscissa (coneList A p₀)[m] := by
            dsimp [h] at hrh; omega
          have hl_lt := level_lt_of_idx_lt_of_adj him hm (by rw [ha_eq]; norm_num)
          obtain ⟨hi_ne, hiC⟩ := Finset.mem_erase.mp (mem_sortedList.mp (List.getElem_mem hiL))
          obtain ⟨v, hvC, hav, hliv, hlvq⟩ := exists_adj_between_in_cone hA hiC hqC ha_eq hl_lt
          have hvp : v ≠ p₀ := fun heq ↦ by
            have := level_lt_of_mem_cone_ne hiC hi_ne; subst heq; omega
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem
            (mem_sortedList.mpr (Finset.mem_erase.mpr ⟨hvp, hvC⟩) : v ∈ coneList A p₀)
          have hij : i < j := idx_lt_of_level_lt hiL hj (hj_eq ▸ hliv)
          have hjm : j < m := idx_lt_of_level_lt hj hm (hj_eq ▸ hlvq)
          have ha_j := (hg_m ⟨j, hj⟩ hjm).2; dsimp [dropImgVec] at ha_j
          refine ⟨dropImgVec {(0, 0)} 1 (coneList A p₀) ⟨j, hj⟩,
            (mem_dropPrefix_iff hm.le).mpr (Or.inr ⟨j, hjm, rfl⟩), ?_, ?_⟩
          · rw [ha_j, hj_eq, show abscissa v + 1 - h =
              -(abscissa (coneList A p₀)[m] - abscissa v) by dsimp [h]; omega, abs_neg]
            exact hav
          · refine htop_m ⟨i, hiL⟩ ⟨j, hj⟩ hij hjm ?_
            change |abscissa (dropImg {(0, 0)} 1 (coneList A p₀) i hiL) -
              abscissa (dropImg {(0, 0)} 1 (coneList A p₀) j hj)| ≤ 1
            rw [ha_i, ha_j, hj_eq, ha_eq, show abscissa (coneList A p₀)[m] + 1 -
              (abscissa v + 1) = abscissa (coneList A p₀)[m] - abscissa v by omega]
            exact le_of_eq hav
  obtain ⟨hD, hD_card, hg_prop, _, hg_top⟩ := hinv (coneList A p₀).length le_rfl
  obtain ⟨hg_inj, hg_not0⟩ := dropImg_inj_of_notMem fun i ↦ (hg_prop i i.isLt).1
  have hp₀C : p₀ ∈ cone A p₀ := self_mem_cone hp₀
  have hcard_eq : (dropCone A p₀).card = (cone A p₀).card := by
    rw [dropCone, hD_card, Finset.card_singleton, coneList, length_sortedList,
      Finset.card_erase_of_mem hp₀C]
    have : 1 ≤ (cone A p₀).card := Finset.card_pos.mpr ⟨p₀, hp₀C⟩; omega
  refine ⟨hD, hcard_eq, fun hge ↦ ⟨hD, fun d hd ↦ ?_⟩, ?_⟩
  · rw [← abscissa_nonneg_iff]
    rcases (mem_dropPrefix_iff le_rfl).mp hd with hd0 | ⟨i, hi, rfl⟩
    · rw [Finset.mem_singleton.mp hd0]; simp [abscissa]
    · have ha_i := (hg_prop ⟨i, hi⟩ hi).2; dsimp [dropImgVec] at ha_i
      have := hge (coneList A p₀)[i]
        (cone_subset (Finset.mem_erase.mp (mem_sortedList.mp (List.getElem_mem hi))).2); omega
  · let cVal : Option (Fin (coneList A p₀).length) → ℕ × ℕ
      | none => p₀ | some idx => (coneList A p₀)[idx.val]
    let dVal : Option (Fin (coneList A p₀).length) → ℕ × ℕ
      | none => (0, 0) | some idx => dropImgVec {(0, 0)} 1 (coneList A p₀) idx
    have hsdiff : A \ (A \ cone A p₀) = cone A p₀ := by
      ext x; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨hxA, hnot⟩ ↦ by by_contra hxC; exact hnot ⟨hxA, hxC⟩,
        fun hxC ↦ ⟨cone_subset hxC, fun ⟨_, hnot⟩ ↦ hnot hxC⟩⟩
    refine dropPrefix_eq_of_equiv hA Finset.sdiff_subset ?_ ?_ cVal dVal ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp heq; rw [hsdiff, heq] at hp
      rcases eq_or_ne (0, 0) p₀ with h0p | hne0
      · rw [← h0p] at ha₀; simp [abscissa] at ha₀
      · have := level_lt_of_mem_cone_ne hp hne0; simp [level] at this
    · intro p hp q hq ha; rw [hsdiff] at hp; exact cone_cut p hp q hq ha
    · rintro (_ | i) (_ | j) heq
      · rfl
      · exact absurd heq.symm
          (Finset.mem_erase.mp (mem_sortedList.mp (List.getElem_mem j.isLt))).1
      · exact absurd heq (Finset.mem_erase.mp (mem_sortedList.mp (List.getElem_mem i.isLt))).1
      · exact congrArg some (Fin.ext (((nodup_sortedList _).getElem_inj_iff
          (hi := i.isLt) (hj := j.isLt)).mp heq))
    · rintro (_ | i) (_ | j) heq
      · rfl
      · exact absurd (Finset.mem_singleton.mpr (heq.symm : dropImgVec _ _ _ j = (0, 0)))
          (hg_not0 j)
      · exact absurd (Finset.mem_singleton.mpr (heq : dropImgVec _ _ _ i = (0, 0))) (hg_not0 i)
      · exact congrArg some (hg_inj heq)
    · intro x; rw [hsdiff]; refine ⟨?_, fun hxC ↦ ?_⟩
      · rintro ⟨_ | idx, rfl⟩
        · exact hp₀C
        · exact (Finset.mem_erase.mp (mem_sortedList.mp (List.getElem_mem idx.isLt))).2
      · by_cases hxp : x = p₀; · exact ⟨none, hxp.symm⟩
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem
          (mem_sortedList.mpr (Finset.mem_erase.mpr ⟨hxp, hxC⟩) : x ∈ coneList A p₀)
        exact ⟨some ⟨i, hi⟩, hi_eq⟩
    · intro x; rw [dropCone, mem_dropPrefix_iff le_rfl]
      exact ⟨fun ⟨o, ho⟩ ↦ by cases o with
        | none => exact Or.inl (Finset.mem_singleton.mpr ho.symm)
        | some idx => exact Or.inr ⟨idx.val, idx.isLt, ho.symm⟩,
        fun hx ↦ hx.elim (fun hx0 ↦ ⟨none, (Finset.mem_singleton.mp hx0).symm⟩)
          fun ⟨i, hi, hix⟩ ↦ ⟨some ⟨i, hi⟩, hix.symm⟩⟩
    · rintro (_ | idx)
      · dsimp [dVal, cVal]; rw [ha₀]; simp [abscissa]
      · have := (hg_prop idx idx.isLt).2; dsimp [dVal, cVal]; omega
    · rintro (_ | i) (_ | j) hadj hl
      · exact absurd hl (Nat.lt_irrefl _)
      · exact level_pos_of_ne_zero fun heq ↦ hg_not0 j (Finset.mem_singleton.mpr heq)
      · obtain ⟨hi_ne, hiC⟩ := Finset.mem_erase.mp (mem_sortedList.mp (List.getElem_mem i.isLt))
        exact absurd hl (Nat.not_lt.mpr (level_lt_of_mem_cone_ne hiC hi_ne).le)
      · refine hg_top i j (idx_lt_of_level_lt i.isLt j.isLt hl) j.isLt ?_
        have h1 := (hg_prop i i.isLt).2; have h2 := (hg_prop j j.isLt).2; dsimp [cVal] at hadj
        rwa [show abscissa (dropImgVec {(0, 0)} 1 (coneList A p₀) i) -
          abscissa (dropImgVec {(0, 0)} 1 (coneList A p₀) j) =
          abscissa (coneList A p₀)[i.val] - abscissa (coneList A p₀)[j.val] by omega]

private lemma liftCone_props {B D : Finset (ℕ × ℕ)} (hB : IsOctantDirectedAnimal B)
    (hBne : B.Nonempty) (hD : IsDirectedAnimal D) (hDne : D.Nonempty) :
    IsDirectedAnimal (liftCone B D) ∧ (liftCone B D).card = B.card + D.card ∧
      (negOneCells (liftCone B D)).Nonempty ∧
      liftCone B D \ cone (liftCone B D) (minNegOne (liftCone B D)) = B ∧
      dropCone (liftCone B D) (minNegOne (liftCone B D)) = D ∧
      (IsOctantDirectedAnimal D → ∀ p ∈ liftCone B D, -1 ≤ abscissa p) := by
  have h0D : (0, 0) ∈ D := zero_mem_of_isDirectedAnimal hD hDne
  obtain ⟨h0M, hM0_eq⟩ :=
    getElem_zero_sortedList_of_min h0D fun _ _ hne ↦ level_pos_of_ne_zero hne
  have hinv := dropPrefix_inv_of_step (H₀ := B) (δ := -1) (L := sortedList D) hB.1
    fun m hm hg_m hcut_m htop_m ↦ by
      set h : ℤ := abscissa (sortedList D)[m] + -1
      have hB_sub : B ⊆ dropPrefix B (-1) (sortedList D) m := subset_dropPrefix (Nat.zero_le m)
      by_cases hm0 : m = 0
      · subst m; have hh_eq : h = -1 := by dsimp [h]; rw [hM0_eq]; simp [abscissa]
        refine ⟨⟨(0, 0), hB_sub (zero_mem_of_isDirectedAnimal hB.1 hBne),
          by rw [hh_eq]; simp [abscissa]⟩, fun r hr hrh ↦ ?_⟩
        have := abscissa_nonneg_iff.mpr (hB.2 r hr); omega
      · have hMm_D : (sortedList D)[m] ∈ D := mem_sortedList.mp (List.getElem_mem hm)
        have hMm_ne0 : (sortedList D)[m] ≠ (0, 0) := fun heq ↦
          hm0 (((nodup_sortedList D).getElem_inj_iff (hi := hm) (hj := h0M)).mp
            (heq.trans hM0_eq.symm))
        obtain ⟨v₀, hv₀D, hlv₀, hav₀⟩ := ((isDirectedAnimal_iff_exists_parent D).mp hD
          (sortedList D)[m] hMm_D).resolve_left hMm_ne0
        obtain ⟨j₀, hj₀, hj₀_eq⟩ := List.getElem_of_mem (mem_sortedList.mpr hv₀D)
        have hj₀m : j₀ < m := idx_lt_of_level_lt hj₀ hm (by rw [hj₀_eq]; omega)
        have ha_j₀ := (hg_m ⟨j₀, hj₀⟩ hj₀m).2; dsimp [dropImgVec] at ha_j₀
        have hw_step : |abscissa (dropImgVec B (-1) (sortedList D) ⟨j₀, hj₀⟩) - h| = 1 := by
          change |abscissa (dropImg B (-1) (sortedList D) j₀ hj₀) - h| = 1
          rw [ha_j₀, hj₀_eq, show abscissa v₀ + -1 - h =
            -(abscissa (sortedList D)[m] - abscissa v₀) by dsimp [h]; omega, abs_neg]
          exact hav₀
        refine ⟨⟨dropImgVec B (-1) (sortedList D) ⟨j₀, hj₀⟩,
          (mem_dropPrefix_iff hm.le).mpr (Or.inr ⟨j₀, hj₀m, rfl⟩), hw_step⟩, fun r hrTm hrh ↦ ?_⟩
        rcases (mem_dropPrefix_iff hm.le).mp hrTm with hrB | ⟨i, him, rfl⟩
        · have hh_nn : 0 ≤ h := hrh ▸ abscissa_nonneg_iff.mpr (hB.2 r hrB)
          obtain ⟨v, hvD, hlv, hav⟩ :=
            exists_lt_level_abscissa_eq_of_gt hD hh_nn hMm_D (by dsimp [h]; omega)
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (mem_sortedList.mpr hvD)
          have hjm : j < m := idx_lt_of_level_lt hj hm (hj_eq ▸ hlv)
          have ha_gj : abscissa (dropImg B (-1) (sortedList D) j hj) = h - 1 := by
            have := (hg_m ⟨j, hj⟩ hjm).2; dsimp [dropImgVec] at this; rw [this, hj_eq, hav]; omega
          refine ⟨dropImgVec B (-1) (sortedList D) ⟨j, hj⟩,
            (mem_dropPrefix_iff hm.le).mpr (Or.inr ⟨j, hjm, rfl⟩), ?_, ?_⟩
          · change |abscissa (dropImg B (-1) (sortedList D) j hj) - h| = 1
            rw [ha_gj, show h - 1 - h = -1 by omega]; norm_num
          · refine hcut_m r hrB ⟨j, hj⟩ hjm ?_
            change |abscissa r - abscissa (dropImg B (-1) (sortedList D) j hj)| ≤ 1
            rw [hrh, ha_gj, show h - (h - 1) = 1 by omega]; norm_num
        · have hiM : i < (sortedList D).length := lt_trans him hm
          have ha_i := (hg_m ⟨i, hiM⟩ him).2; dsimp [dropImgVec] at ha_i
          have ha_eq : abscissa (sortedList D)[i] = abscissa (sortedList D)[m] := by
            dsimp [h] at hrh; omega
          have hle2 := level_add_two_le_of_abscissa_eq
            (level_lt_of_idx_lt_of_adj him hm (by rw [ha_eq]; norm_num)) ha_eq
          have hij₀ : i < j₀ := idx_lt_of_level_lt hiM hj₀ (by rw [hj₀_eq]; omega)
          refine ⟨dropImgVec B (-1) (sortedList D) ⟨j₀, hj₀⟩,
            (mem_dropPrefix_iff hm.le).mpr (Or.inr ⟨j₀, hj₀m, rfl⟩),
            hw_step, htop_m ⟨i, hiM⟩ ⟨j₀, hj₀⟩ hij₀ hj₀m ?_⟩
          change |abscissa (dropImg B (-1) (sortedList D) i hiM) -
            abscissa (dropImg B (-1) (sortedList D) j₀ hj₀)| ≤ 1
          rw [ha_i, ha_j₀, hj₀_eq, show abscissa (sortedList D)[i] + -1 - (abscissa v₀ + -1) =
            abscissa (sortedList D)[m] - abscissa v₀ by omega]
          exact le_of_eq hav₀
  obtain ⟨hA', hcard, hg', hcut, htop⟩ := hinv (sortedList D).length le_rfl
  obtain ⟨hg'_inj, hg'_notB⟩ := dropImg_inj_of_notMem fun i ↦ (hg' i i.isLt).1
  let idx0 : Fin (sortedList D).length := ⟨0, h0M⟩
  let p₀' := dropImgVec B (-1) (sortedList D) idx0
  have hp₀'_A' : p₀' ∈ liftCone B D := (mem_dropPrefix_iff le_rfl).mpr (Or.inr ⟨0, h0M, rfl⟩)
  have hap₀' : abscissa p₀' = -1 := by
    have := (hg' idx0 h0M).2; dsimp [p₀', idx0] at this ⊢; rw [this, hM0_eq]; simp [abscissa]
  have hg'_cone : ∀ (m : ℕ) (hm : m < (sortedList D).length),
      dropImgVec B (-1) (sortedList D) ⟨m, hm⟩ ∈ cone (liftCone B D) p₀' := by
    intro m; refine Nat.strong_induction_on m fun m ih hm ↦ ?_
    by_cases hm0 : m = 0; · subst m; exact self_mem_cone hp₀'_A'
    have hMm_D : (sortedList D)[m] ∈ D := mem_sortedList.mp (List.getElem_mem hm)
    have hMm_ne0 : (sortedList D)[m] ≠ (0, 0) := fun heq ↦
      hm0 (((nodup_sortedList D).getElem_inj_iff (hi := hm) (hj := h0M)).mp
        (heq.trans hM0_eq.symm))
    obtain ⟨v, hvD, hlv, hav⟩ :=
      ((isDirectedAnimal_iff_exists_parent D).mp hD (sortedList D)[m] hMm_D).resolve_left hMm_ne0
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (mem_sortedList.mpr hvD)
    have hjm : j < m := idx_lt_of_level_lt hj hm (by rw [hj_eq]; omega)
    have hmA' : dropImgVec B (-1) (sortedList D) ⟨m, hm⟩ ∈ liftCone B D :=
      (mem_dropPrefix_iff le_rfl).mpr (Or.inr ⟨m, hm, rfl⟩)
    have ha_m := (hg' ⟨m, hm⟩ hm).2; have ha_j := (hg' ⟨j, hj⟩ hj).2
    dsimp [dropImgVec] at ha_m ha_j
    have hadj : |abscissa (dropImgVec B (-1) (sortedList D) ⟨m, hm⟩) -
        abscissa (dropImgVec B (-1) (sortedList D) ⟨j, hj⟩)| ≤ 1 := by
      change |abscissa (dropImg B (-1) (sortedList D) m hm) -
        abscissa (dropImg B (-1) (sortedList D) j hj)| ≤ 1
      rw [ha_m, ha_j, hj_eq, show abscissa (sortedList D)[m] + -1 - (abscissa v + -1) =
        abscissa (sortedList D)[m] - abscissa v by omega]
      exact le_of_eq hav
    exact mem_cone_of_step (ih j hjm hj) hmA' hadj
      (htop ⟨j, hj⟩ ⟨m, hm⟩ hjm hm (by rwa [abs_sub_comm]))
  have hcone_iff : ∀ x, x ∈ cone (liftCone B D) p₀' ↔
      ∃ i : Fin (sortedList D).length, dropImgVec B (-1) (sortedList D) i = x := fun x ↦ by
    refine ⟨fun hxC ↦ ?_, fun ⟨i, hix⟩ ↦ hix ▸ hg'_cone i.val i.isLt⟩
    have hreach := (mem_cone_iff.mp hxC).2; clear hxC
    induction hreach with
    | refl => exact ⟨idx0, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨i, rfl⟩ := ih
      rcases (mem_dropPrefix_iff le_rfl).mp hbc.2.1 with hcB | ⟨j, hj, rfl⟩
      · exact absurd (hcut c hcB i i.isLt hbc.2.2.1) (Nat.not_lt.mpr hbc.2.2.2.le)
      · exact ⟨⟨j, hj⟩, rfl⟩
  have hsdiff_eq : liftCone B D \ cone (liftCone B D) p₀' = B := by
    ext x
    rw [Finset.mem_sdiff, hcone_iff, show x ∈ liftCone B D ↔ _ from mem_dropPrefix_iff le_rfl]
    refine ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right fun ⟨i, hi, hix⟩ ↦ hnot ⟨⟨i, hi⟩, hix.symm⟩,
      fun hxB ↦ ⟨Or.inl hxB, fun ⟨i, hix⟩ ↦ hg'_notB i (hix ▸ hxB)⟩⟩
  have hmin_eq : minNegOne (liftCone B D) = p₀' :=
    minNegOne_eq_of_min hp₀'_A' hap₀' fun q hqA' _ hq_ne ↦ by
      have hq_notB : q ∉ B := fun hqB ↦ by have := abscissa_nonneg_iff.mpr (hB.2 q hqB); omega
      exact level_lt_of_mem_cone_ne
        (by by_contra hnot; exact hq_notB (hsdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hqA', hnot⟩)) hq_ne
  refine ⟨hA', length_sortedList D ▸ hcard, ⟨p₀', Finset.mem_filter.mpr ⟨hp₀'_A', hap₀'⟩⟩,
    hmin_eq ▸ hsdiff_eq, ?_, fun hDoct p hp ↦ ?_⟩
  · rw [hmin_eq]
    let PosIdx := {j : Fin (sortedList D).length // 0 < j.val}
    let cVal : PosIdx → ℕ × ℕ := fun j ↦ (sortedList D)[j.1.val]
    let dVal : PosIdx → ℕ × ℕ := fun j ↦ dropImgVec B (-1) (sortedList D) j.1
    refine dropPrefix_eq_of_equiv hD (Finset.singleton_subset_iff.mpr h0D) ?_ ?_
      cVal dVal ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_sdiff.mp hp).2 ∘ Finset.mem_singleton.mpr
    · intro p hp q hq _; rw [Finset.mem_singleton.mp hq]
      exact level_pos_of_ne_zero fun heq ↦
        (Finset.mem_sdiff.mp hp).2 (Finset.mem_singleton.mpr heq)
    · intro j₁ j₂ heq
      exact Subtype.ext (Fin.ext (((nodup_sortedList D).getElem_inj_iff
        (hi := j₁.1.isLt) (hj := j₂.1.isLt)).mp heq))
    · intro j₁ j₂ heq; exact Subtype.ext (hg'_inj heq)
    · intro x; rw [Finset.mem_sdiff, Finset.mem_singleton]; refine ⟨?_, fun ⟨hxD, hx_ne0⟩ ↦ ?_⟩
      · rintro ⟨j, rfl⟩; refine ⟨mem_sortedList.mp (List.getElem_mem j.1.isLt), fun heq ↦ ?_⟩
        dsimp [cVal] at heq; rw [← hM0_eq] at heq
        have := ((nodup_sortedList D).getElem_inj_iff (hi := j.1.isLt) (hj := h0M)).mp heq
        have := j.2; omega
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_sortedList.mpr hxD)
        refine ⟨⟨⟨j, hj⟩, show 0 < j from ?_⟩, rfl⟩
        by_contra hj0; obtain rfl : j = 0 := by omega
        exact hx_ne0 hM0_eq
    · intro x; rw [Finset.mem_erase, hcone_iff]
      refine ⟨fun ⟨j, hjx⟩ ↦ ⟨fun heq ↦ Nat.ne_of_gt j.2
        (congrArg Fin.val (hg'_inj (hjx.trans heq))), ⟨j.1, hjx⟩⟩, fun ⟨hne, ⟨j, hjx⟩⟩ ↦ ?_⟩
      refine ⟨⟨j, show 0 < j.val from ?_⟩, hjx⟩
      by_contra hj0
      exact hne (hjx.symm.trans (congrArg (dropImgVec B (-1) (sortedList D))
        (Fin.ext (by dsimp [idx0]; omega))))
    · intro j; have := (hg' j.1 j.1.isLt).2; dsimp [dVal, cVal]; omega
    · intro j₁ j₂ hadj hl
      refine htop j₁.1 j₂.1 (idx_lt_of_level_lt j₁.1.isLt j₂.1.isLt hl) j₂.1.isLt ?_
      have h1 := (hg' j₁.1 j₁.1.isLt).2; have h2 := (hg' j₂.1 j₂.1.isLt).2; dsimp [cVal] at hadj
      rwa [show abscissa (dropImgVec B (-1) (sortedList D) j₁.1) -
        abscissa (dropImgVec B (-1) (sortedList D) j₂.1) =
        abscissa (sortedList D)[j₁.1.val] - abscissa (sortedList D)[j₂.1.val] by omega]
  · rcases (mem_dropPrefix_iff le_rfl).mp hp with hpB | ⟨i, hi, rfl⟩
    · have := abscissa_nonneg_iff.mpr (hB.2 p hpB); omega
    · have ha_i := (hg' ⟨i, hi⟩ hi).2; dsimp [dropImgVec] at ha_i
      have := abscissa_nonneg_iff.mpr (hDoct.2 (sortedList D)[i]
        (mem_sortedList.mp (List.getElem_mem hi))); omega

/-! ### 4. Enumeration of octant and general directed animals -/

private lemma card_directedAnimalFinset_zero : (directedAnimalFinset 0).card = 1 := by
  have heq : directedAnimalFinset 0 = {∅} := by
    ext A; simp only [mem_directedAnimalFinset, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isDirectedAnimal_empty, h⟩⟩
  simp [heq]

private lemma card_octantAnimalFinset_one : (octantAnimalFinset 1).card = 1 := by
  have heq : octantAnimalFinset 1 = {{(0, 0)}} := by
    ext A; simp only [mem_octantAnimalFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hA, hc⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
    rw [Finset.mem_singleton.mp (zero_mem_of_isDirectedAnimal hA.1 ⟨x,
      Finset.mem_singleton_self x⟩)]
  simp [heq]

private def halfPlaneAnimalFinset (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (directedAnimalFinset n).filter fun A ↦ ∀ p ∈ A, -1 ≤ abscissa p

private lemma card_octantAnimalFinset_succ_succ (n : ℕ) :
    (octantAnimalFinset (n + 2)).card = (halfPlaneAnimalFinset (n + 1)).card := by
  let f (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := (A.erase (0, 0)).image fun p ↦ (p.1 - 1, p.2)
  let g (B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := insert (0, 0) (B.image fun q ↦ (q.1 + 1, q.2))
  have hx1_of : ∀ {A : Finset (ℕ × ℕ)}, IsOctantDirectedAnimal A →
      ∀ p ∈ A.erase (0, 0), 1 ≤ p.1 := fun hA p hp ↦ by
    obtain ⟨hne, hpA⟩ := Finset.mem_erase.mp hp; have := hA.2 p hpA
    by_contra h0; exact hne (by ext <;> dsimp at * <;> omega)
  refine Finset.card_bij' (fun A _ ↦ f A) (fun B _ ↦ g B) ?_ ?_ ?_ ?_
  · intro A hA_mem; obtain ⟨hA, hcard⟩ := mem_octantAnimalFinset.mp hA_mem
    have h0A : (0, 0) ∈ A := zero_mem_of_isDirectedAnimal hA.1 (Finset.card_pos.mp (by omega))
    refine Finset.mem_filter.mpr ⟨mem_directedAnimalFinset.mpr ⟨?_, ?_⟩, ?_⟩
    · intro q hq; obtain ⟨p, hpE, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp_ne0, hpA⟩ := Finset.mem_erase.mp hpE
      by_cases hq0 : (p.1 - 1, p.2) = (0, 0); · exact Or.inl hq0
      rcases hA.1 p hpA with rfl | ⟨_, hwA⟩ | ⟨hy, hsA⟩
      · exact absurd rfl hp_ne0
      · have hwE : (p.1 - 1, p.2) ∈ A.erase (0, 0) := Finset.mem_erase.mpr ⟨hq0, hwA⟩
        exact Or.inr (Or.inl ⟨hx1_of hA _ hwE, Finset.mem_image.mpr ⟨_, hwE, rfl⟩⟩)
      · have hp1 := hx1_of hA p hpE
        have hsE : (p.1, p.2 - 1) ∈ A.erase (0, 0) :=
          Finset.mem_erase.mpr ⟨fun h ↦ by injection h; omega, hsA⟩
        exact Or.inr (Or.inr ⟨hy, Finset.mem_image.mpr ⟨_, hsE, rfl⟩⟩)
    · rw [Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have := hx1_of hA p₁ hp₁; have := hx1_of hA p₂ hp₂; injection h; ext <;> omega),
        Finset.card_erase_of_mem h0A, hcard]; omega
    · intro q hq; obtain ⟨p, hpE, rfl⟩ := Finset.mem_image.mp hq
      have := hx1_of hA p hpE; have := hA.2 p (Finset.mem_erase.mp hpE).2; dsimp [abscissa]; omega
  · intro B hB_mem; obtain ⟨hB_dir, hge⟩ := Finset.mem_filter.mp hB_mem
    obtain ⟨hB, hcard⟩ := mem_directedAnimalFinset.mp hB_dir
    refine mem_octantAnimalFinset.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpI; · exact Or.inl rfl
      obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hpI
      rcases hB q hqB with rfl | ⟨hx, hwB⟩ | ⟨hy, hsB⟩
      · exact Or.inr (Or.inl ⟨by omega, Finset.mem_insert_self _ _⟩)
      · exact Or.inr (Or.inl ⟨by omega, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨_, hwB, Prod.ext (by dsimp; omega) rfl⟩)⟩)
      · exact Or.inr (Or.inr ⟨hy, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hsB, rfl⟩)⟩)
    · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpI; · omega
      obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hpI
      have := hge q hqB; dsimp [abscissa] at this ⊢; omega
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective B
        (fun q₁ q₂ h ↦ by injection h; ext <;> omega), hcard]
  · intro A hA_mem; obtain ⟨hA, hcard⟩ := mem_octantAnimalFinset.mp hA_mem
    have h0A : (0, 0) ∈ A := zero_mem_of_isDirectedAnimal hA.1 (Finset.card_pos.mp (by omega))
    ext x; simp only [f, g, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    refine ⟨?_, fun hxA ↦ ?_⟩
    · rintro (rfl | ⟨_, ⟨p, ⟨hp0, hpA⟩, rfl⟩, rfl⟩); · exact h0A
      have hp1 := hx1_of hA p (Finset.mem_erase.mpr ⟨hp0, hpA⟩)
      have heq : (p.1 - 1 + 1, p.2) = p := Prod.ext (by omega) rfl
      exact heq.symm ▸ hpA
    · by_cases hx0 : x = (0, 0); · exact Or.inl hx0
      have hx1 := hx1_of hA x (Finset.mem_erase.mpr ⟨hx0, hxA⟩)
      exact Or.inr ⟨(x.1 - 1, x.2), ⟨x, ⟨hx0, hxA⟩, rfl⟩, Prod.ext (by dsimp; omega) rfl⟩
  · intro B _; ext x; simp only [f, g, Finset.mem_image, Finset.mem_erase, Finset.mem_insert]
    refine ⟨?_, fun hxB ↦ ⟨(x.1 + 1, x.2), ⟨by simp, Or.inr ⟨x, hxB, rfl⟩⟩, by simp⟩⟩
    rintro ⟨p, ⟨hp0, rfl | ⟨q, hqB, rfl⟩⟩, rfl⟩ <;> [exact absurd rfl hp0; simpa using hqB]

private lemma card_animal_decomp (oct : Bool) (n : ℕ) :
    (if oct then halfPlaneAnimalFinset (n + 1) else directedAnimalFinset (n + 1)).card =
      (octantAnimalFinset (n + 1)).card +
        ∑ k ∈ Finset.range n, (octantAnimalFinset (k + 1)).card *
          (if oct then octantAnimalFinset (n - k) else directedAnimalFinset (n - k)).card := by
  let S := if oct then halfPlaneAnimalFinset (n + 1) else directedAnimalFinset (n + 1)
  let R (m : ℕ) := if oct then octantAnimalFinset m else directedAnimalFinset m
  have hmemS : ∀ {A}, A ∈ S ↔
      IsDirectedAnimal A ∧ A.card = n + 1 ∧ (oct = true → ∀ p ∈ A, -1 ≤ abscissa p) := by
    intro A; cases oct <;> simp [S, halfPlaneAnimalFinset]; tauto
  have hmemR : ∀ {m D}, D ∈ R m ↔
      IsDirectedAnimal D ∧ D.card = m ∧ (oct = true → IsOctantDirectedAnimal D) := by
    intro m D; cases oct <;> simp [R]; tauto
  have hpart := (Finset.card_filter_add_card_filter_not (s := S) (fun A ↦ negOneCells A = ∅)).symm
  have hoct_eq : S.filter (fun A ↦ negOneCells A = ∅) = octantAnimalFinset (n + 1) := by
    ext A; rw [Finset.mem_filter, hmemS, mem_octantAnimalFinset]
    refine ⟨fun ⟨⟨hA, hc, _⟩, hemp⟩ ↦ ⟨(isOctantDirectedAnimal_iff_negOneCells_empty hA).mpr hemp,
      hc⟩, fun ⟨hoct, hc⟩ ↦ ⟨⟨hoct.1, hc, fun _ p hp ↦ ?_⟩,
      (isOctantDirectedAnimal_iff_negOneCells_empty hoct.1).mp hoct⟩⟩
    have := abscissa_nonneg_iff.mpr (hoct.2 p hp); omega
  let slice (k : ℕ) := (S.filter fun A ↦ ¬ negOneCells A = ∅).filter
    fun A ↦ (A \ cone A (minNegOne A)).card = k + 1
  have hbiU : S.filter (fun A ↦ ¬ negOneCells A = ∅) = (Finset.range n).biUnion slice := by
    ext A; simp only [Finset.mem_biUnion, Finset.mem_range, slice, Finset.mem_filter]
    refine ⟨fun ⟨hAS, hne0⟩ ↦ ?_, fun ⟨_, _, hAS', _⟩ ↦ hAS'⟩
    obtain ⟨hA, hc, _⟩ := hmemS.mp hAS; have hne := Finset.nonempty_iff_ne_empty.mpr hne0
    have hB_pos : 1 ≤ (A \ cone A (minNegOne A)).card :=
      Finset.card_pos.mpr ⟨(0, 0), (sdiff_cone_minNegOne_props hA hne).2⟩
    have hC_pos : 1 ≤ (cone A (minNegOne A)).card :=
      Finset.card_pos.mpr ⟨_, self_mem_cone (minNegOne_mem hne).1⟩
    have hsum := Finset.card_sdiff_add_card_eq_card (cone_subset (A := A) (p₀ := minNegOne A))
    exact ⟨(A \ cone A (minNegOne A)).card - 1, by omega, ⟨hAS, hne0⟩, by omega⟩
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint slice := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun A h1 h2 ↦ by
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
  have hslice : ∀ k ∈ Finset.range n,
      (slice k).card = (octantAnimalFinset (k + 1)).card * (R (n - k)).card := by
    intro k hk; rw [Finset.mem_range] at hk; rw [← Finset.card_product]
    refine Finset.card_bij' (fun A _ ↦ (A \ cone A (minNegOne A), dropCone A (minNegOne A)))
      (fun bd _ ↦ liftCone bd.1 bd.2) ?_ ?_ ?_ ?_
    · intro A hAs; obtain ⟨hAS', hBc⟩ := Finset.mem_filter.mp hAs
      obtain ⟨hAS, hne0⟩ := Finset.mem_filter.mp hAS'; obtain ⟨hA, hAc, hAoct⟩ := hmemS.mp hAS
      have hne := Finset.nonempty_iff_ne_empty.mpr hne0; obtain ⟨hp₀, ha₀⟩ := minNegOne_mem hne
      obtain ⟨hD, hDc, hDoct, _⟩ := dropCone_props hA hp₀ ha₀
      have hsum := Finset.card_sdiff_add_card_eq_card (cone_subset (A := A) (p₀ := minNegOne A))
      exact Finset.mk_mem_product
        (mem_octantAnimalFinset.mpr ⟨(sdiff_cone_minNegOne_props hA hne).1, hBc⟩)
        (hmemR.mpr ⟨hD, by omega, fun ho ↦ hDoct (hAoct ho)⟩)
    · rintro ⟨B, D⟩ hbd; obtain ⟨hBm, hDm⟩ := Finset.mem_product.mp hbd; dsimp at hBm hDm ⊢
      obtain ⟨hB, hBc⟩ := mem_octantAnimalFinset.mp hBm; obtain ⟨hD, hDc, hDoct⟩ := hmemR.mp hDm
      obtain ⟨hL, hLc, hLne, hLsdiff, _, hLoct⟩ := liftCone_props hB
        (Finset.card_pos.mp (by omega)) hD (Finset.card_pos.mp (by omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmemS.mpr ⟨hL, by omega,
        fun ho ↦ hLoct (hDoct ho)⟩, Finset.nonempty_iff_ne_empty.mp hLne⟩, by rw [hLsdiff, hBc]⟩
    · intro A hAs; obtain ⟨hAS, hne0⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hAs).1
      obtain ⟨hp₀, ha₀⟩ := minNegOne_mem (Finset.nonempty_iff_ne_empty.mpr hne0)
      exact (dropCone_props (hmemS.mp hAS).1 hp₀ ha₀).2.2.2
    · rintro ⟨B, D⟩ hbd; obtain ⟨hBm, hDm⟩ := Finset.mem_product.mp hbd; dsimp at hBm hDm ⊢
      obtain ⟨hB, hBc⟩ := mem_octantAnimalFinset.mp hBm; obtain ⟨hD, hDc, _⟩ := hmemR.mp hDm
      obtain ⟨_, _, _, hs, hd, _⟩ := liftCone_props hB (Finset.card_pos.mp (by omega)) hD
        (Finset.card_pos.mp (by omega))
      exact Prod.ext hs hd
  change S.card = (octantAnimalFinset (n + 1)).card +
    ∑ k ∈ Finset.range n, (octantAnimalFinset (k + 1)).card * (R (n - k)).card
  rw [hpart, hoct_eq, hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl hslice]

private lemma card_octantAnimalFinset_succ :
    ∀ n : ℕ, (octantAnimalFinset (n + 1)).card = Nat.motzkin n := by
  refine Nat.eq_motzkin_of_rec card_octantAnimalFinset_one ?_ fun m ↦ ?_
  · rw [card_octantAnimalFinset_succ_succ 0,
      show (halfPlaneAnimalFinset 1).card = _ from card_animal_decomp true 0]
    simp [card_octantAnimalFinset_one]
  · rw [card_octantAnimalFinset_succ_succ (m + 1),
      show (halfPlaneAnimalFinset (m + 2)).card = _ from card_animal_decomp true (m + 1)]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; simp [show m + 1 - k = m - k + 1 by omega]

/-- Octant directed animals of size `n + 1` are enumerated by the `n`-th Motzkin number $M_n$. -/
@[simp] theorem card_octantDirectedAnimal_succ (n : ℕ) :
    Fintype.card (OctantDirectedAnimal (n + 1)) = Nat.motzkin n :=
  (@Fintype.card_of_subtype _ _ (octantAnimalFinset (n + 1)) (fun _ ↦ mem_octantAnimalFinset)
    (instFintypeOctantDirectedAnimal (n + 1))).trans (card_octantAnimalFinset_succ n)

private lemma card_directedAnimalFinset (n : ℕ) :
    (directedAnimalFinset n).card = perfectLatticeCount n := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => exact card_directedAnimalFinset_zero
  | succ m =>
    rw [show (directedAnimalFinset (m + 1)).card = _ from card_animal_decomp false m,
      perfectLatticeCount_succ_eq_sum_motzkin_mul, Finset.sum_range_succ, Nat.sub_self,
      perfectLatticeCount_zero, mul_one, card_octantAnimalFinset_succ, add_comm]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; simp [card_octantAnimalFinset_succ, ih (m - k) (by omega)]

/-- Directed animals of size `n` in standard position on `ℕ × ℕ` are enumerated by the perfect
lattice sequence $a_n$ (OEIS A005773). -/
@[simp] theorem card_directedAnimal (n : ℕ) :
    Fintype.card (DirectedAnimal n) = perfectLatticeCount n :=
  (@Fintype.card_of_subtype _ _ (directedAnimalFinset n) (fun _ ↦ mem_directedAnimalFinset)
    (instFintypeDirectedAnimal n)).trans (card_directedAnimalFinset n)

/-- Directed animals of size `n + 1` in standard position are enumerated by the Motzkin-prefix
count $\mathcal{MP}_n$. -/
theorem card_directedAnimal_succ (n : ℕ) :
    Fintype.card (DirectedAnimal (n + 1)) = motzkinPrefixCount n := by
  rw [card_directedAnimal, perfectLatticeCount_succ]

/-- Evaluation: there is $a_0 = 1$ directed animal of size `0` (the empty animal). -/
theorem card_directedAnimal_zero : Fintype.card (DirectedAnimal 0) = 1 := by
  rw [card_directedAnimal, perfectLatticeCount_zero]

/-- Evaluation: there is $a_1 = 1$ directed animal of size `1`. -/
theorem card_directedAnimal_one : Fintype.card (DirectedAnimal 1) = 1 := by
  rw [card_directedAnimal, perfectLatticeCount_one]

/-- Evaluation: there are $a_2 = 2$ directed animals of size `2`. -/
theorem card_directedAnimal_two : Fintype.card (DirectedAnimal 2) = 2 := by
  rw [card_directedAnimal, perfectLatticeCount_two]

/-- Evaluation: there are $a_3 = 5$ directed animals of size `3`. -/
theorem card_directedAnimal_three : Fintype.card (DirectedAnimal 3) = 5 := by
  rw [card_directedAnimal, perfectLatticeCount_three]

end Papers.arxiv_2610_00775

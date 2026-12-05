module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Ken Ono, Richard E. Schwartz,
   Dinesh S. Thakur, "Four-digit Kaprekar dynamics in odd bases", arXiv:2606.20439,
   https://arxiv.org/abs/2606.20439. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_20439/README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2606_20439.DifferenceCoords

/-!
# Transient Pre-Period into the Stable Odd Region

This module defines the stable odd region `StablePair B` (`\mathcal{T}_B`) inside the
difference-coordinate space `DiffPair B` (`X_B`), establishes the five-row sorting case split
for `kaprekarMap B` when `0 < p.d₂ < p.d₁`, proves forward invariance of `IsStablePair`,
and proves that every orbit of `kaprekarMap B` in an odd base `B > 3` enters `IsStablePair`
within at most three iterations (and hence every periodic point lies in `IsStablePair`).

## Main declarations

- `IsStablePair`, `StablePair`, `kaprekarMapStable`: the stable odd region `\mathcal{T}_B`
  and the induced self-map `K_B : \mathcal{T}_B → \mathcal{T}_B`.
- `kaprekarMap_acde_row1`–`kaprekarMap_acde_row5`, `acde_cases_exhaustive`,
  `kaprekarMap_acde_rows_2_to_5_stable`: the five-row ordering analysis for `0 < d₂ < d₁`.
- `case_d1_gt_d2_gt_0_same_parity`, `eq_h_pm_1`, `case_d1_gt_d2_gt_0_diff_parity`,
  `case_d_d`, `case_d1_0`: the pre-period case bounds.
- `kaprekarMap_stable_invariant`, `kaprekarMap_iterate_mem_stable_of_le`,
  `kaprekarMap_iterate_three_mem_stable`, `periodicPt_mem_stable`: invariance, three-step entry
  into `\mathcal{T}_B`, and membership of all periodic points in `\mathcal{T}_B`.

## Source correspondence

- `arXiv:2606.20439`, Section 1.2 (`eq:stable-chamber`) and Section 2.2 (`lem:transient`,
  `case:d1_gt_d2_gt_0`, `tab:ACDE`, `eq:h_pm_1`, `case:d_d`, `case:d1_0`, `ex:transient`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_20439

public section

/-- Predicate defining the stable odd region: `0 < d₂ < d₁` with both `d₁` and `d₂` odd. -/
def IsStablePair {B : ℕ} (p : DiffPair B) : Prop :=
  p.d₂ < p.d₁ ∧ 0 < p.d₂ ∧ Odd p.d₁ ∧ Odd p.d₂

/-- Unfolding characterization of `IsStablePair`. -/
@[simp]
lemma isStablePair_iff {B : ℕ} (p : DiffPair B) :
    IsStablePair p ↔ p.d₂ < p.d₁ ∧ 0 < p.d₂ ∧ Odd p.d₁ ∧ Odd p.d₂ := by
  unfold IsStablePair
  rfl

/-- Modular parity characterization of `IsStablePair`. -/
lemma isStablePair_mod_two_iff {B : ℕ} (p : DiffPair B) :
    IsStablePair p ↔ p.d₂ < p.d₁ ∧ 0 < p.d₂ ∧ p.d₁ % 2 = 1 ∧ p.d₂ % 2 = 1 := by
  rw [isStablePair_iff, Nat.odd_iff, Nat.odd_iff]

/-- Decidability of `IsStablePair`. -/
instance instDecidablePredIsStablePair (B : ℕ) :
    DecidablePred (IsStablePair (B := B)) :=
  fun p ↦ decidable_of_iff (p.d₂ < p.d₁ ∧ 0 < p.d₂ ∧ p.d₁ % 2 = 1 ∧ p.d₂ % 2 = 1)
    (isStablePair_mod_two_iff p).symm

/-- Subtype of difference pairs belonging to the stable odd region. -/
abbrev StablePair (B : ℕ) : Type :=
  { p : DiffPair B // IsStablePair p }

/-- Extensionality for `StablePair B` via difference coordinates `d₁` and `d₂`. -/
@[ext]
lemma StablePair.ext {B : ℕ} {p q : StablePair B}
    (h₁ : p.1.d₁ = q.1.d₁) (h₂ : p.1.d₂ = q.1.d₂) : p = q :=
  Subtype.ext (DiffPair.ext h₁ h₂)

/-- Every stable pair witnesses `3 < B`. -/
lemma StablePair.base_gt_three {B : ℕ} (p : StablePair B) : 3 < B := by
  have hp := (isStablePair_mod_two_iff p.1).1 p.2
  have hlt := p.1.d₁_lt
  omega

/-- The stable odd region is empty when `B = 3`. -/
lemma stablePair_base_three_isEmpty : IsEmpty (StablePair 3) :=
  ⟨fun p ↦ by have := p.base_gt_three; omega⟩

private lemma kaprekarMap_of_perm_chain {B : ℕ} (p : DiffPair B) (σ : Equiv.Perm (Fin 4))
    (h01 : ((kaprekarLift B p).1 (σ 1)).1 ≤ ((kaprekarLift B p).1 (σ 0)).1)
    (h12 : ((kaprekarLift B p).1 (σ 2)).1 ≤ ((kaprekarLift B p).1 (σ 1)).1)
    (h23 : ((kaprekarLift B p).1 (σ 3)).1 ≤ ((kaprekarLift B p).1 (σ 2)).1) :
    (kaprekarMap B p).d₁ = ((kaprekarLift B p).1 (σ 0)).1 - ((kaprekarLift B p).1 (σ 3)).1 ∧
      (kaprekarMap B p).d₂ = ((kaprekarLift B p).1 (σ 1)).1 - ((kaprekarLift B p).1 (σ 2)).1 := by
  refine kaprekarMap_of_perm σ ?_
  intro i j hij
  change ((kaprekarLift B p).1 (σ j)).1 ≤ ((kaprekarLift B p).1 (σ i)).1
  match i, j with
  | 0, 0 => exact le_rfl
  | 0, 1 => exact h01
  | 0, 2 => exact h12.trans h01
  | 0, 3 => exact h23.trans (h12.trans h01)
  | 1, 1 => exact le_rfl
  | 1, 2 => exact h12
  | 1, 3 => exact h23.trans h12
  | 2, 2 => exact le_rfl
  | 2, 3 => exact h23
  | 3, 3 => exact le_rfl
  | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => exact absurd hij (by decide)

/-- First ordering case for positive unequal differences (`A ≥ D ≥ E ≥ C`):
`K_B(d₁, d₂) = (d₁ - d₂ + 1, d₁ - d₂ - 1)`. -/
lemma kaprekarMap_acde_row1 {B : ℕ} {p : DiffPair B} (hp0 : 0 < p.d₂) (hp12 : p.d₂ < p.d₁)
    (hAD : B ≤ p.d₁ + p.d₂ + 1) (hCE : p.d₂ - 1 ≤ B - p.d₁) :
    (kaprekarMap B p).d₁ = p.d₁ - p.d₂ + 1 ∧
      (kaprekarMap B p).d₂ = p.d₁ - p.d₂ - 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_pos_digits hp0
  have hd1 := p.d₁_lt
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
      invFun := fun i ↦ match i with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
      left_inv := by decide
      right_inv := by decide }
  have hres := kaprekarMap_of_perm_chain p σ
    (by dsimp [σ]; rw [h0, h2]; omega)
    (by dsimp [σ]; rw [h2, h3]; omega)
    (by dsimp [σ]; rw [h3, h1]; exact hCE)
  dsimp [σ] at hres
  rw [h0, h1, h2, h3] at hres
  omega

/-- Second ordering case for positive unequal differences (`D ≥ E > A > C`):
`K_B(d₁, d₂) = (B - 2d₂, B - 2d₁)`. -/
lemma kaprekarMap_acde_row2 {B : ℕ} {p : DiffPair B} (hp0 : 0 < p.d₂) (hp12 : p.d₂ < p.d₁)
    (hAE : p.d₁ < B - p.d₁) :
    (kaprekarMap B p).d₁ = B - 2 * p.d₂ ∧
      (kaprekarMap B p).d₂ = B - 2 * p.d₁ := by
  obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_pos_digits hp0
  have hd1 := p.d₁_lt
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
      invFun := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
      left_inv := by decide
      right_inv := by decide }
  have hres := kaprekarMap_of_perm_chain p σ
    (by dsimp [σ]; rw [h2, h3]; omega)
    (by dsimp [σ]; rw [h3, h0]; omega)
    (by dsimp [σ]; rw [h0, h1]; omega)
  dsimp [σ] at hres
  rw [h0, h1, h2, h3] at hres
  omega

/-- Third ordering case for positive unequal differences (`A ≥ D > C > E`):
`K_B(d₁, d₂) = (2d₁ - B, B - 2d₂)`. -/
lemma kaprekarMap_acde_row3 {B : ℕ} {p : DiffPair B} (hp0 : 0 < p.d₂) (hp12 : p.d₂ < p.d₁)
    (hAD : B ≤ p.d₁ + p.d₂ + 1) (hEC : B - p.d₁ < p.d₂ - 1) (hCD : p.d₂ - 1 < B - p.d₂ - 1) :
    (kaprekarMap B p).d₁ = 2 * p.d₁ - B ∧
      (kaprekarMap B p).d₂ = B - 2 * p.d₂ := by
  obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_pos_digits hp0
  have hd1 := p.d₁_lt
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
      invFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
      left_inv := by decide
      right_inv := by decide }
  have hres := kaprekarMap_of_perm_chain p σ
    (by dsimp [σ]; rw [h0, h2]; omega)
    (by dsimp [σ]; rw [h2, h1]; omega)
    (by dsimp [σ]; rw [h1, h3]; omega)
  dsimp [σ] at hres
  rw [h0, h1, h2, h3] at hres
  omega

/-- Fourth ordering case for positive unequal differences (`D > A > E ≥ C`):
`K_B(d₁, d₂) = (B - 2d₂, 2d₁ - B)`. -/
lemma kaprekarMap_acde_row4 {B : ℕ} {p : DiffPair B} (hp0 : 0 < p.d₂) (hp12 : p.d₂ < p.d₁)
    (hDA : p.d₁ + p.d₂ + 1 < B) (hEA : B - p.d₁ < p.d₁) :
    (kaprekarMap B p).d₁ = B - 2 * p.d₂ ∧
      (kaprekarMap B p).d₂ = 2 * p.d₁ - B := by
  obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_pos_digits hp0
  have hd1 := p.d₁_lt
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
      invFun := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
      left_inv := by decide
      right_inv := by decide }
  have hres := kaprekarMap_of_perm_chain p σ
    (by dsimp [σ]; rw [h2, h0]; omega)
    (by dsimp [σ]; rw [h0, h3]; omega)
    (by dsimp [σ]; rw [h3, h1]; omega)
  dsimp [σ] at hres
  rw [h0, h1, h2, h3] at hres
  omega

/-- Fifth ordering case for positive unequal differences (`A > C > D ≥ E`):
`K_B(d₁, d₂) = (2d₁ - B, 2d₂ - B)`. -/
lemma kaprekarMap_acde_row5 {B : ℕ} {p : DiffPair B} (hp0 : 0 < p.d₂) (hp12 : p.d₂ < p.d₁)
    (hDC : B - p.d₂ - 1 < p.d₂ - 1) :
    (kaprekarMap B p).d₁ = 2 * p.d₁ - B ∧
      (kaprekarMap B p).d₂ = 2 * p.d₂ - B := by
  obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_pos_digits hp0
  have hd1 := p.d₁_lt
  have hres := kaprekarMap_of_perm_chain p (Equiv.refl (Fin 4))
    (by dsimp; rw [h0, h1]; omega)
    (by dsimp; rw [h1, h2]; omega)
    (by dsimp; rw [h2, h3]; omega)
  dsimp at hres
  rw [h0, h1, h2, h3] at hres
  omega

/-- Exhaustiveness of the five ordering regimes when `B` is odd and `0 < p.d₂ < p.d₁`. -/
lemma acde_cases_exhaustive {B : ℕ} (hB_odd : Odd B) {p : DiffPair B}
    (hp0 : 0 < p.d₂) (hp12 : p.d₂ < p.d₁) :
    (B ≤ p.d₁ + p.d₂ + 1 ∧ p.d₂ - 1 ≤ B - p.d₁) ∨
      p.d₁ < B - p.d₁ ∨
      (B ≤ p.d₁ + p.d₂ + 1 ∧ B - p.d₁ < p.d₂ - 1 ∧ p.d₂ - 1 < B - p.d₂ - 1) ∨
      (p.d₁ + p.d₂ + 1 < B ∧ B - p.d₁ < p.d₁) ∨
      (B - p.d₂ - 1 < p.d₂ - 1) := by
  rw [Nat.odd_iff] at hB_odd
  have hd1 := p.d₁_lt
  omega

/-- Every ordering regime in rows 2 through 5 maps into `IsStablePair` unconditionally. -/
lemma kaprekarMap_acde_rows_2_to_5_stable {B : ℕ} (hB_odd : Odd B) {p : DiffPair B}
    (hp0 : 0 < p.d₂) (hp12 : p.d₂ < p.d₁)
    (hrow : p.d₁ < B - p.d₁ ∨
      (B ≤ p.d₁ + p.d₂ + 1 ∧ B - p.d₁ < p.d₂ - 1 ∧ p.d₂ - 1 < B - p.d₂ - 1) ∨
      (p.d₁ + p.d₂ + 1 < B ∧ B - p.d₁ < p.d₁) ∨
      (B - p.d₂ - 1 < p.d₂ - 1)) :
    IsStablePair (kaprekarMap B p) := by
  rw [isStablePair_mod_two_iff]
  have hBmod : B % 2 = 1 := Nat.odd_iff.1 hB_odd
  have hd1 := p.d₁_lt
  rcases hrow with h2 | ⟨h3a, h3b, h3c⟩ | ⟨h4a, h4b⟩ | h5
  · obtain ⟨hd₁', hd₂'⟩ := kaprekarMap_acde_row2 hp0 hp12 h2
    omega
  · obtain ⟨hd₁', hd₂'⟩ := kaprekarMap_acde_row3 hp0 hp12 h3a h3b h3c
    omega
  · obtain ⟨hd₁', hd₂'⟩ := kaprekarMap_acde_row4 hp0 hp12 h4a h4b
    omega
  · obtain ⟨hd₁', hd₂'⟩ := kaprekarMap_acde_row5 hp0 hp12 h5
    omega

/-- When `B` is odd, `0 < p.d₂ < p.d₁`, and `p.d₁, p.d₂` have the same parity,
one step of `kaprekarMap B` lands in `IsStablePair`. -/
lemma case_d1_gt_d2_gt_0_same_parity {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    {p : DiffPair B} (hp12 : p.d₂ < p.d₁) (hp0 : 0 < p.d₂)
    (hpar : Odd p.d₁ ↔ Odd p.d₂) :
    IsStablePair (kaprekarMap B p) := by
  rcases acde_cases_exhaustive hB_odd hp0 hp12 with ⟨h1a, h1b⟩ | h25
  · obtain ⟨hd₁', hd₂'⟩ := kaprekarMap_acde_row1 hp0 hp12 h1a h1b
    rw [isStablePair_mod_two_iff]
    rw [Nat.odd_iff, Nat.odd_iff] at hpar
    omega
  · exact kaprekarMap_acde_rows_2_to_5_stable hB_odd hp0 hp12 h25

/-- Forward invariance of the stable odd region under `kaprekarMap B` for odd `B > 3`. -/
lemma kaprekarMap_stable_invariant {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    {p : DiffPair B} (hp : IsStablePair p) :
    IsStablePair (kaprekarMap B p) := by
  rw [isStablePair_iff] at hp
  exact case_d1_gt_d2_gt_0_same_parity hB_odd hB3 hp.1 hp.2.1 (iff_of_true hp.2.2.1 hp.2.2.2)

/-- For odd `B > 3` and odd `h ≥ 1` with `h + 1 < B`, `K_B(h + 1, h - 1)` lies in
`IsStablePair`. -/
lemma eq_h_pm_1 {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) {h : ℕ}
    (hh_odd : Odd h) (hh1 : 1 ≤ h) (hhB : h + 1 < B) :
    IsStablePair (kaprekarMap B
      ⟨h + 1, h - 1, Nat.le_add_left 1 h, hhB, (Nat.sub_le h 1).trans (Nat.le_succ h)⟩) := by
  by_cases hh : h = 1
  · subst hh
    have hres := kaprekarMap_d2_zero
      (⟨1 + 1, 1 - 1, Nat.le_add_left 1 1, hhB, (Nat.sub_le 1 1).trans (Nat.le_succ 1)⟩ :
        DiffPair B) rfl
    dsimp only at hres
    rw [isStablePair_mod_two_iff]
    have hBmod : B % 2 = 1 := Nat.odd_iff.1 hB_odd
    omega
  · have hh3 : 3 ≤ h := by
      rw [Nat.odd_iff] at hh_odd
      omega
    refine case_d1_gt_d2_gt_0_same_parity hB_odd hB3 ?_ ?_ ?_
    · change h - 1 < h + 1; omega
    · change 0 < h - 1; omega
    · change Odd (h + 1) ↔ Odd (h - 1)
      rw [Nat.odd_iff, Nat.odd_iff]
      omega

/-- When `B` is odd, `3 < B`, `0 < p.d₂ < p.d₁`, and `p.d₁, p.d₂` have opposite parity,
two steps of `kaprekarMap B` land in `IsStablePair`. -/
lemma case_d1_gt_d2_gt_0_diff_parity {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    {p : DiffPair B} (hp12 : p.d₂ < p.d₁) (hp0 : 0 < p.d₂)
    (hpar : ¬ (Odd p.d₁ ↔ Odd p.d₂)) :
    IsStablePair ((kaprekarMap B)^[2] p) := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  rcases acde_cases_exhaustive hB_odd hp0 hp12 with ⟨h1a, h1b⟩ | h25
  · obtain ⟨hd₁', hd₂'⟩ := kaprekarMap_acde_row1 hp0 hp12 h1a h1b
    set h := p.d₁ - p.d₂
    have hh_odd : Odd h := by
      rw [Nat.odd_iff]
      rw [Nat.odd_iff, Nat.odd_iff] at hpar
      omega
    have hh1 : 1 ≤ h := by omega
    have hhB : h + 1 < B := by have := p.d₁_lt; dsimp only [h]; omega
    have hqp : kaprekarMap B p =
        ⟨h + 1, h - 1, Nat.le_add_left 1 h, hhB, (Nat.sub_le h 1).trans (Nat.le_succ h)⟩ := by
      ext <;> simp [hd₁', hd₂', h]
    rw [hqp]
    exact eq_h_pm_1 hB_odd hB3 hh_odd hh1 hhB
  · exact kaprekarMap_stable_invariant hB_odd hB3
      (kaprekarMap_acde_rows_2_to_5_stable hB_odd hp0 hp12 h25)

private lemma kaprekarMap_d_d_lt {B : ℕ} (hB_odd : Odd B) {p : DiffPair B}
    (hpeq : p.d₁ = p.d₂) (hlt : 2 * p.d₁ < B) :
    (kaprekarMap B p).d₁ = B - 2 * p.d₁ + 1 ∧
      (kaprekarMap B p).d₂ = B - 2 * p.d₁ - 1 := by
  have hd1_1 := p.one_le_d₁
  have hd1_lt := p.d₁_lt
  have hp0 : 0 < p.d₂ := by omega
  obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_pos_digits hp0
  have hBmod : B % 2 = 1 := Nat.odd_iff.1 hB_odd
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦ match i with | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1
      invFun := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0
      left_inv := by decide
      right_inv := by decide }
  have hres := kaprekarMap_of_perm_chain p σ
    (by dsimp [σ]; rw [h3, h2]; omega)
    (by dsimp [σ]; rw [h2, h0]; omega)
    (by dsimp [σ]; rw [h0, h1]; omega)
  dsimp [σ] at hres
  rw [h0, h1, h2, h3] at hres
  omega

private lemma kaprekarMap_d_d_eq_h_pm_1 {B : ℕ} (hB_odd : Odd B) {p : DiffPair B}
    (hpeq : p.d₁ = p.d₂) :
    ∃ h : ℕ, Odd h ∧ 1 ≤ h ∧ h + 1 < B ∧
      (kaprekarMap B p).d₁ = h + 1 ∧ (kaprekarMap B p).d₂ = h - 1 := by
  have hd1_1 := p.one_le_d₁
  have hd1_lt := p.d₁_lt
  have hp0 : 0 < p.d₂ := by omega
  obtain ⟨h0, h1, h2, h3⟩ := kaprekarLift_pos_digits hp0
  have hBmod : B % 2 = 1 := Nat.odd_iff.1 hB_odd
  rcases lt_trichotomy (2 * p.d₁) B with hlt | heq | hgt
  · exact ⟨B - 2 * p.d₁, Nat.odd_iff.2 (by omega), by omega, by omega,
      kaprekarMap_d_d_lt hB_odd hpeq hlt⟩
  · exfalso; omega
  · refine ⟨2 * p.d₁ - B, Nat.odd_iff.2 (by omega), by omega, by omega, ?_⟩
    let σ : Equiv.Perm (Fin 4) :=
      { toFun := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
        invFun := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
        left_inv := by decide
        right_inv := by decide }
    have hres := kaprekarMap_of_perm_chain p σ
      (by dsimp [σ]; rw [h0, h1]; omega)
      (by dsimp [σ]; rw [h1, h3]; omega)
      (by dsimp [σ]; rw [h3, h2]; omega)
    dsimp [σ] at hres
    rw [h0, h1, h2, h3] at hres
    omega

/-- When `B` is odd, `3 < B`, and `p.d₁ = p.d₂`, two steps of `kaprekarMap B` land in
`IsStablePair`. -/
lemma case_d_d {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) {p : DiffPair B}
    (hpeq : p.d₁ = p.d₂) :
    IsStablePair ((kaprekarMap B)^[2] p) := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  obtain ⟨h, hh_odd, hh1, hhB, hd1', hd2'⟩ := kaprekarMap_d_d_eq_h_pm_1 hB_odd hpeq
  have hqp : kaprekarMap B p =
      ⟨h + 1, h - 1, Nat.le_add_left 1 h, hhB, (Nat.sub_le h 1).trans (Nat.le_succ h)⟩ := by
    ext <;> simp [hd1', hd2']
  rw [hqp]
  exact eq_h_pm_1 hB_odd hB3 hh_odd hh1 hhB

/-- When `B` is odd, `3 < B`, and `p.d₂ = 0`, three steps of `kaprekarMap B` land in
`IsStablePair`. -/
lemma case_d1_0 {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) {p : DiffPair B}
    (hp0 : p.d₂ = 0) :
    IsStablePair ((kaprekarMap B)^[3] p) := by
  change IsStablePair (kaprekarMap B (kaprekarMap B (kaprekarMap B p)))
  set q := kaprekarMap B p
  by_cases hq0 : q.d₂ = 0
  · have hq_form := kaprekarMap_d2_zero p hp0
    dsimp only at hq_form
    change q.d₁ = _ ∧ q.d₂ = _ at hq_form
    have hd1_1 := p.one_le_d₁
    have hd1_lt := p.d₁_lt
    have hq1 : q.d₁ = B - 1 := by omega
    have hr_form := kaprekarMap_d2_zero q hq0
    dsimp only at hr_form
    rw [hq1] at hr_form
    have hst : IsStablePair (kaprekarMap B q) := by
      rw [isStablePair_mod_two_iff]
      have hBmod : B % 2 = 1 := Nat.odd_iff.1 hB_odd
      omega
    exact kaprekarMap_stable_invariant hB_odd hB3 hst
  · have hqpos : 0 < q.d₂ := Nat.pos_of_ne_zero hq0
    rcases lt_or_eq_of_le q.d₂_le_d₁ with hq12 | hqeq
    · by_cases hpar : Odd q.d₁ ↔ Odd q.d₂
      · exact kaprekarMap_stable_invariant hB_odd hB3
          (case_d1_gt_d2_gt_0_same_parity hB_odd hB3 hq12 hqpos hpar)
      · exact case_d1_gt_d2_gt_0_diff_parity hB_odd hB3 hq12 hqpos hpar
    · exact case_d_d hB_odd hB3 hqeq.symm

/-- Every iterate of a pair in `IsStablePair` stays in `IsStablePair` for odd `B > 3`. -/
lemma kaprekarMap_iterate_mem_stable_of_le {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    {p : DiffPair B} (hp : IsStablePair p) (k : ℕ) :
    IsStablePair ((kaprekarMap B)^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact kaprekarMap_stable_invariant hB_odd hB3 ih

/-- Every difference pair reaches `IsStablePair` after three iterations of `kaprekarMap B`
for odd `B > 3`. -/
theorem kaprekarMap_iterate_three_mem_stable {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    (p : DiffPair B) :
    IsStablePair ((kaprekarMap B)^[3] p) := by
  by_cases hp0 : p.d₂ = 0
  · exact case_d1_0 hB_odd hB3 hp0
  · have hppos : 0 < p.d₂ := Nat.pos_of_ne_zero hp0
    rcases lt_or_eq_of_le p.d₂_le_d₁ with hp12 | hpeq
    · by_cases hpar : Odd p.d₁ ↔ Odd p.d₂
      · have h1 : IsStablePair (kaprekarMap B p) :=
          case_d1_gt_d2_gt_0_same_parity hB_odd hB3 hp12 hppos hpar
        simpa [Function.iterate_succ_apply] using
          kaprekarMap_iterate_mem_stable_of_le hB_odd hB3 h1 2
      · have h2 : IsStablePair ((kaprekarMap B)^[2] p) :=
          case_d1_gt_d2_gt_0_diff_parity hB_odd hB3 hp12 hppos hpar
        rw [Function.iterate_succ_apply']
        exact kaprekarMap_stable_invariant hB_odd hB3 h2
    · have h2 : IsStablePair ((kaprekarMap B)^[2] p) := case_d_d hB_odd hB3 hpeq.symm
      rw [Function.iterate_succ_apply']
      exact kaprekarMap_stable_invariant hB_odd hB3 h2

/-- Every periodic point of `kaprekarMap B` for odd `B > 3` lies in `IsStablePair`. -/
theorem periodicPt_mem_stable {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    {p : DiffPair B} (hp : p ∈ Function.periodicPts (kaprekarMap B)) :
    IsStablePair p := by
  rcases hp with ⟨n, hn, hper⟩
  have hmul : ∀ m : ℕ, (kaprekarMap B)^[m * n] p = p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  have h3n : (kaprekarMap B)^[3 * n] p = p := hmul 3
  have hle : 3 ≤ 3 * n := by omega
  have hsplit : 3 * n = (3 * n - 3) + 3 := (Nat.sub_add_cancel hle).symm
  rw [hsplit, Function.iterate_add_apply] at h3n
  rw [← h3n]
  exact kaprekarMap_iterate_mem_stable_of_le hB_odd hB3
    (kaprekarMap_iterate_three_mem_stable hB_odd hB3 p) (3 * n - 3)

/-- Restriction of `kaprekarMap B` to the stable odd region `StablePair B` for odd `B > 3`. -/
def kaprekarMapStable (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B)
    (p : StablePair B) : StablePair B :=
  ⟨kaprekarMap B p.1, kaprekarMap_stable_invariant hB_odd hB3 p.2⟩

/-- Coercion of `kaprekarMapStable` back to `DiffPair B` equals `kaprekarMap`. -/
@[simp]
lemma kaprekarMapStable_coe (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B)
    (p : StablePair B) :
    (kaprekarMapStable B hB_odd hB3 p).1 = kaprekarMap B p.1 := by
  unfold kaprekarMapStable
  rfl

/-- Iterates of `kaprekarMapStable` commute with coercion to `DiffPair B`. -/
@[simp]
lemma kaprekarMapStable_iterate_coe (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B)
    (k : ℕ) (p : StablePair B) :
    ((kaprekarMapStable B hB_odd hB3)^[k] p).1 = (kaprekarMap B)^[k] p.1 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, kaprekarMapStable_coe,
      ← Function.iterate_succ_apply]

/-- Transient orbit example in base `11` starting from `(3, 3)`:
`(3, 3) ↦ (6, 4) ↦ (3, 1) ∈ StablePair 11`. -/
lemma ex_transient_base11_three_three :
    let p : DiffPair 11 := ⟨3, 3, by decide, by decide, by decide⟩
    let q : DiffPair 11 := ⟨6, 4, by decide, by decide, by decide⟩
    let r : DiffPair 11 := ⟨3, 1, by decide, by decide, by decide⟩
    kaprekarMap 11 p = q ∧ kaprekarMap 11 q = r ∧ IsStablePair r := by
  intro p q r
  have h1st := kaprekarMap_d_d_lt (by decide : Odd 11) (rfl : p.d₁ = p.d₂) (by decide)
  have h2nd : (kaprekarMap 11 q).d₁ = 6 - 4 + 1 ∧ (kaprekarMap 11 q).d₂ = 6 - 4 - 1 :=
    kaprekarMap_acde_row1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have hp1 : p.d₁ = 3 := rfl
    have hq1 : q.d₁ = 6 := rfl
    have hq2 : q.d₂ = 4 := rfl
    rw [hp1] at h1st
    ext <;> omega
  · have hr1 : r.d₁ = 3 := rfl
    have hr2 : r.d₂ = 1 := rfl
    ext <;> omega
  · rw [isStablePair_iff]
    decide

/-- Transient orbit example in base `11` starting from `(6, 0)`:
`(6, 0) ↦ (5, 5) ↦ (2, 0) ↦ (9, 1) ∈ StablePair 11`. -/
lemma ex_transient_base11_six_zero :
    let p0 : DiffPair 11 := ⟨6, 0, by decide, by decide, by decide⟩
    let p1 : DiffPair 11 := ⟨5, 5, by decide, by decide, by decide⟩
    let p2 : DiffPair 11 := ⟨2, 0, by decide, by decide, by decide⟩
    let p3 : DiffPair 11 := ⟨9, 1, by decide, by decide, by decide⟩
    kaprekarMap 11 p0 = p1 ∧ kaprekarMap 11 p1 = p2 ∧ kaprekarMap 11 p2 = p3 ∧
      IsStablePair p3 := by
  intro p0 p1 p2 p3
  have hs1 : kaprekarMap 11 p0 = p1 := by
    have h := kaprekarMap_d2_zero p0 rfl
    have hp01 : p0.d₁ = 6 := rfl
    have hp11 : p1.d₁ = 5 := rfl
    have hp12 : p1.d₂ = 5 := rfl
    dsimp only at h
    rw [hp01] at h
    ext <;> omega
  have hs2 : kaprekarMap 11 p1 = p2 := by
    have hres := kaprekarMap_d_d_lt (by decide : Odd 11) (rfl : p1.d₁ = p1.d₂) (by decide)
    have hp11 : p1.d₁ = 5 := rfl
    have hp21 : p2.d₁ = 2 := rfl
    have hp22 : p2.d₂ = 0 := rfl
    rw [hp11] at hres
    ext <;> omega
  have hs3 : kaprekarMap 11 p2 = p3 := by
    have h := kaprekarMap_d2_zero p2 rfl
    have hp21 : p2.d₁ = 2 := rfl
    have hp31 : p3.d₁ = 9 := rfl
    have hp32 : p3.d₂ = 1 := rfl
    dsimp only at h
    rw [hp21] at h
    ext <;> omega
  refine ⟨hs1, hs2, hs3, ?_⟩
  rw [isStablePair_iff]
  decide

end

end Papers.arxiv_2606_20439

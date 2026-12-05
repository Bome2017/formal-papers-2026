module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collier Gaiser, Mojtaba Ramezanpour, "A
   sharp lower bound for some reciprocal Rado numbers", arXiv:2607.04373 (v1),
   https://arxiv.org/abs/2607.04373v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.ReciprocalRado
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Coefficient 2-Color Reciprocal Rado Lower Bounds

This module formalizes the general-coefficient 2-color lower bounds for the weighted unit-fraction
equation $\sum_{i=1}^k a_i / x_i = 1 / x_{k+1}$ from Collier Gaiser and Mojtaba Ramezanpour,
*A sharp lower bound for some reciprocal Rado numbers* (`arXiv:2607.04373v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04373.minFin`: minimum positive weight $\min_{1 \le i \le k} a_i$ for a
  tuple `a : Fin k → ℕ` with `0 < k`.
- `Papers.arxiv_2607_04373.weightedTwoColor₂` and
  `Papers.arxiv_2607_04373.not_hasMonoWeightedRecipSol_weightedTwoColor₂`: explicit 2-coloring
  of $\{1, \dots, 2 \alpha \beta^2 - 1\}$ ($\alpha = \min(a_1, a_2)$, $\beta = a_1 + a_2$) avoiding
  monochromatic solutions to $a_1 / x_1 + a_2 / x_2 = 1 / y$.
- `Papers.arxiv_2607_04373.weightedRecipRado₂_two_ge` and
  `Papers.arxiv_2607_04373.weightedRecipRado₂_fin_two_ge`:
  $2 \min(a_1, a_2) (a_1 + a_2)^2 \le f(a_1, a_2)$ for all positive integers $a_1, a_2 \ge 1$.
- `Papers.arxiv_2607_04373.weightedTwoColor` and
  `Papers.arxiv_2607_04373.not_hasMonoWeightedRecipSol_weightedTwoColor`: explicit 2-coloring of
  $\{1, \dots, (2 \alpha + 1) \beta^2 - 1\}$ ($\alpha = \min_i a_i$, $\beta = \sum_i a_i$) avoiding
  monochromatic solutions to $\sum_{i=1}^k a_i / x_i = 1 / y$ for $k \ge 3$.
- `Papers.arxiv_2607_04373.weightedRecipRado₂_ge` and
  `Papers.arxiv_2607_04373.weightedRecipRado₂_lower_bounds`:
  $(2 \min_i a_i + 1) (\sum_i a_i)^2 \le f(a_1, \dots, a_k)$ for all $k \ge 3$ and positive
  weights $a_i \ge 1$, together with the combined two-part theorem.

## Source correspondence

Corresponds to `Lower_Bound_Unit_Fractions.tex`
(`arXiv:2607.04373v1`):
- `\label{Theorem:General2-Coloring_k=2}` (lines 503–554): `weightedTwoColor₂`,
  `not_hasMonoWeightedRecipSol_weightedTwoColor₂`, `weightedRecipRado₂_two_ge`,
  `weightedRecipRado₂_fin_two_ge`.
- `\label{Theorem:General2-Coloring_k=3}` (lines 556–611): `minFin`, `weightedTwoColor`,
  `not_hasMonoWeightedRecipSol_weightedTwoColor`, `weightedRecipRado₂_ge`.
- `\label{Theorem:General2-Coloring}` (lines 119–124): `weightedRecipRado₂_lower_bounds`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2607_04373

/-! ### 1. Minimum Weight on Nonempty Finite Tuples -/

section MinWeight

/-- Minimum of a family `a : Fin k → ℕ` when `0 < k`. -/
def minFin {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a

theorem minFin_def {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    minFin hk a = Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a := by rfl

/-- Every entry `a i` bounds `minFin hk a` from above. -/
theorem minFin_le {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (i : Fin k) : minFin hk a ≤ a i := by
  exact Finset.inf'_le a (Finset.mem_univ i)

/-- Universal lower-bound characterization of `minFin hk a`. -/
@[simp, grind =] theorem le_minFin_iff {k : ℕ} (hk : 0 < k) {a : Fin k → ℕ} {m : ℕ} :
    m ≤ minFin hk a ↔ ∀ i : Fin k, m ≤ a i := by
  rw [minFin_def]
  exact (Finset.le_inf'_iff (⟨⟨0, hk⟩, Finset.mem_univ _⟩ :
    (Finset.univ : Finset (Fin k)).Nonempty) (f := a) (a := m)).trans
    ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Positivity of `minFin hk a` when every weight `a i` is positive. -/
theorem pos_minFin {k : ℕ} (hk : 0 < k) {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) :
    1 ≤ minFin hk a := by
  exact (le_minFin_iff hk).mpr ha

end MinWeight

/-! ### 2. General 2-Color Lower Bound for Two Left-Hand Terms (`k = 2`) -/

section WeightedK2

/-- Explicit 2-coloring of `{1, ..., 2 * min a₁ a₂ * (a₁ + a₂)² - 1}` into
`A = {1, ..., 2α - 1} ∪ {2αβ, ..., 2αβ² - 1}` (color `0`) and `B = {2α, ..., 2αβ - 1}` (color `1`),
where `α = min a₁ a₂` and `β = a₁ + a₂`. -/
def weightedTwoColor₂ (a₁ a₂ : ℕ) :
    Finset.Icc 1 (2 * min a₁ a₂ * (a₁ + a₂) ^ 2 - 1) → Fin 2 :=
  let α := min a₁ a₂
  let β := a₁ + a₂
  fun z ↦ if 2 * α ≤ z.1 ∧ z.1 < 2 * α * β then 1 else 0

theorem weightedTwoColor₂_def (a₁ a₂ : ℕ) :
    weightedTwoColor₂ a₁ a₂ =
      fun z ↦
        if 2 * min a₁ a₂ ≤ z.1 ∧ z.1 < 2 * min a₁ a₂ * (a₁ + a₂) then 1 else 0 := by
  rfl

/-- The 2-coloring `weightedTwoColor₂ a₁ a₂` admits no monochromatic solution to
`a₁ / x₁ + a₂ / x₂ = 1 / y` whenever `1 ≤ a₁` and `1 ≤ a₂`. -/
theorem not_hasMonoWeightedRecipSol_weightedTwoColor₂ {a₁ a₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    ¬ Nat.HasMonoWeightedRecipSol 2 ![a₁, a₂]
      (2 * min a₁ a₂ * (a₁ + a₂) ^ 2 - 1) (weightedTwoColor₂ a₁ a₂) := by
  let α : ℕ := min a₁ a₂
  let β : ℕ := a₁ + a₂
  have hα1 : 1 ≤ α := le_min ha₁ ha₂
  have hβ2 : 2 ≤ β := by omega
  have hα_le_a₁ : α ≤ a₁ := min_le_left _ _
  have hα_le_a₂ : α ≤ a₂ := min_le_right _ _
  let A : Set ℕ := {z | z < 2 * α ∨ (2 * α * β ≤ z ∧ z < 2 * α * β ^ 2)}
  let B : Set ℕ := {z | 2 * α ≤ z ∧ z < 2 * α * β}
  rw [Nat.hasMonoWeightedRecipSol_iff_exists_nat]
  rintro ⟨x, y, col, hx_mem, hy_mem, hcx, hcy, hsol⟩
  have hmem_cls : ∀ z (hz : z ∈ Finset.Icc 1 (2 * α * β ^ 2 - 1)),
      (weightedTwoColor₂ a₁ a₂ ⟨z, hz⟩ = 0 → z ∈ A) ∧
      (weightedTwoColor₂ a₁ a₂ ⟨z, hz⟩ = 1 → z ∈ B) := fun z hz ↦ by
    have hz_lt : z < 2 * α * β ^ 2 := by
      have := (Finset.mem_Icc.mp hz).2
      have hpos : 1 ≤ 2 * α * β ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (by omega) hα1) (pow_pos (by omega) 2)
      omega
    dsimp [weightedTwoColor₂, A, B, α, β] at hz_lt ⊢
    split_ifs with hB
    · exact ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ hB⟩
    · exact ⟨fun _ ↦ by omega, fun h1 ↦ absurd h1 (by decide)⟩
  have hx0 := hsol.pos_left 0
  have hx1 := hsol.pos_left 1
  have hy_pos := hsol.pos_right
  have heq := hsol.sum_eq
  rw [Fin.sum_univ_two] at heq
  change (a₁ : ℚ) / (x 0 : ℚ) + (a₂ : ℚ) / (x 1 : ℚ) = 1 / (y : ℚ) at heq
  fin_cases col
  · have hxA : ∀ i : Fin 2, x i ∈ A := fun i ↦ (hmem_cls (x i) (hx_mem i)).1 (hcx i)
    have hyA : y ∈ A := (hmem_cls y hy_mem).1 hcy
    dsimp [A] at hxA hyA
    have hx_small_lt : ∀ i : Fin 2, x i < 2 * α →
        (1 : ℚ) / 2 < ((![a₁, a₂] i : ℕ) : ℚ) / (x i : ℚ) := by
      intro i hi
      have hai : α ≤ ![a₁, a₂] i := by fin_cases i <;> assumption
      have h2a_pos : (0 : ℚ) < ((2 * α - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hstep1 : ((α : ℕ) : ℚ) / ((2 * α - 1 : ℕ) : ℚ) ≤
          ((![a₁, a₂] i : ℕ) : ℚ) / (x i : ℚ) :=
        div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hai)
          (Nat.cast_pos.mpr (hsol.pos_left i)) (Nat.cast_le.mpr (by omega))
      have hstep2 : (1 : ℚ) / 2 < ((α : ℕ) : ℚ) / ((2 * α - 1 : ℕ) : ℚ) := by
        rw [div_lt_div_iff₀ (by norm_num) h2a_pos]
        have hlt : ((2 * α - 1 : ℕ) : ℚ) < ((2 * α : ℕ) : ℚ) :=
          Nat.cast_lt.mpr (by omega : 2 * α - 1 < 2 * α)
        push_cast at hlt
        linarith
      linarith
    have not_small_large : ∀ (i₀ i₁ : Fin 2), i₀ ≠ i₁ →
        (x i₀ < 2 * α) → (2 * α * β ≤ x i₁) → False := by
      intro i₀ i₁ hne hS hL
      have hhalf : (1 : ℚ) / 2 < ((![a₁, a₂] i₀ : ℕ) : ℚ) / (x i₀ : ℚ) := hx_small_lt i₀ hS
      have hpos1 : (0 : ℚ) < ((![a₁, a₂] i₁ : ℕ) : ℚ) / (x i₁ : ℚ) := by
        have hai₁ : 0 < ![a₁, a₂] i₁ := by fin_cases i₁ <;> simp <;> omega
        exact div_pos (Nat.cast_pos.mpr hai₁) (Nat.cast_pos.mpr (hsol.pos_left i₁))
      have heq_sub : 1 / (y : ℚ) - ((![a₁, a₂] i₀ : ℕ) : ℚ) / (x i₀ : ℚ) =
          ((![a₁, a₂] i₁ : ℕ) : ℚ) / (x i₁ : ℚ) := by
        rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨i₁, rfl⟩ with rfl | rfl
        · exact absurd rfl hne
        · change 1 / (y : ℚ) - (a₁ : ℚ) / (x 0 : ℚ) = (a₂ : ℚ) / (x 1 : ℚ); linarith
        · change 1 / (y : ℚ) - (a₂ : ℚ) / (x 1 : ℚ) = (a₁ : ℚ) / (x 0 : ℚ); linarith
        · exact absurd rfl hne
      have hle_y : ((![a₁, a₂] i₀ : ℕ) : ℚ) / (x i₀ : ℚ) < 1 / (y : ℚ) := by linarith
      have hy_eq1 : y = 1 := by
        have hy_lt2 : (y : ℚ) < 2 :=
          (one_div_lt_one_div (by norm_num : (0 : ℚ) < 2)
            (Nat.cast_pos.mpr hy_pos)).mp (lt_trans hhalf hle_y)
        have : y < 2 := by exact_mod_cast hy_lt2
        omega
      have hnum_le : ![a₁, a₂] i₀ ≤ x i₀ - 1 := by
        have : ((![a₁, a₂] i₀ : ℕ) : ℚ) / (x i₀ : ℚ) < 1 := by
          rw [hy_eq1] at hle_y; simpa using hle_y
        have hlt_q : ((![a₁, a₂] i₀ : ℕ) : ℚ) < (x i₀ : ℚ) :=
          (div_lt_one (Nat.cast_pos.mpr (hsol.pos_left i₀))).mp this
        have hlt_n : ![a₁, a₂] i₀ < x i₀ := by exact_mod_cast hlt_q
        omega
      have h1_sub_ge : (1 : ℚ) / ((2 * α - 1 : ℕ) : ℚ) ≤
          1 / (y : ℚ) - ((![a₁, a₂] i₀ : ℕ) : ℚ) / (x i₀ : ℚ) := by
        rw [hy_eq1]; simp only [Nat.cast_one, div_one]
        have hx_pos_q : (0 : ℚ) < (x i₀ : ℚ) := Nat.cast_pos.mpr (hsol.pos_left i₀)
        have hdiv_le : ((![a₁, a₂] i₀ : ℕ) : ℚ) / (x i₀ : ℚ) ≤
            ((x i₀ - 1 : ℕ) : ℚ) / (x i₀ : ℚ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hnum_le) hx_pos_q.le
        have hsub_eq : 1 - ((x i₀ - 1 : ℕ) : ℚ) / (x i₀ : ℚ) = 1 / (x i₀ : ℚ) := by
          have h1 : ((x i₀ - 1 : ℕ) : ℚ) + 1 = (x i₀ : ℚ) := by
            exact_mod_cast Nat.sub_add_cancel (hsol.pos_left i₀)
          field_simp; linarith
        have h1x_ge : (1 : ℚ) / ((2 * α - 1 : ℕ) : ℚ) ≤ 1 / (x i₀ : ℚ) :=
          one_div_le_one_div_of_le hx_pos_q (Nat.cast_le.mpr (by omega))
        linarith
      have hother_lt : ((![a₁, a₂] i₁ : ℕ) : ℚ) / (x i₁ : ℚ) < 1 / ((2 * α : ℕ) : ℚ) := by
        have ha_lt_β : ![a₁, a₂] i₁ < β := by
          fin_cases i₁ <;> simp [β] <;> omega
        have h2α_pos : (0 : ℚ) < ((2 * α : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hβ_pos : (0 : ℚ) < (β : ℚ) := Nat.cast_pos.mpr (by omega)
        have hle1 : ((![a₁, a₂] i₁ : ℕ) : ℚ) / (x i₁ : ℚ) ≤
            ((![a₁, a₂] i₁ : ℕ) : ℚ) / (((2 * α : ℕ) : ℚ) * (β : ℚ)) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos h2α_pos hβ_pos)
          exact_mod_cast hL
        have hlt2 : ((![a₁, a₂] i₁ : ℕ) : ℚ) / (((2 * α : ℕ) : ℚ) * (β : ℚ)) <
            (β : ℚ) / (((2 * α : ℕ) : ℚ) * (β : ℚ)) :=
          div_lt_div_of_pos_right (Nat.cast_lt.mpr ha_lt_β) (mul_pos h2α_pos hβ_pos)
        have heq3 : (β : ℚ) / (((2 * α : ℕ) : ℚ) * (β : ℚ)) = 1 / ((2 * α : ℕ) : ℚ) := by
          field_simp
        linarith
      have hcmp : (1 : ℚ) / ((2 * α - 1 : ℕ) : ℚ) < 1 / ((2 * α : ℕ) : ℚ) := by linarith
      have hnat_lt : 2 * α < 2 * α - 1 := by
        have hq := (one_div_lt_one_div (Nat.cast_pos.mpr (by omega : 0 < 2 * α - 1))
          (Nat.cast_pos.mpr (by omega : 0 < 2 * α))).mp hcmp
        exact_mod_cast hq
      omega
    rcases hxA 0 with h0S | ⟨h0L, h0U⟩ <;> rcases hxA 1 with h1S | ⟨h1L, h1U⟩
    · have hgt0 := hx_small_lt 0 h0S
      have hgt1 := hx_small_lt 1 h1S
      change (1 : ℚ) / 2 < (a₁ : ℚ) / (x 0 : ℚ) at hgt0
      change (1 : ℚ) / 2 < (a₂ : ℚ) / (x 1 : ℚ) at hgt1
      have hy_gt1 : (1 : ℚ) < 1 / (y : ℚ) := by linarith
      have hy_lt1 : (y : ℚ) < 1 := by
        have hq := (one_div_lt_one_div (by norm_num : (0 : ℚ) < 1) (Nat.cast_pos.mpr hy_pos)).mp
          (by simpa using hy_gt1)
        exact hq
      have : y < 1 := by exact_mod_cast hy_lt1
      omega
    · exact not_small_large 0 1 (by decide) h0S h1L
    · exact not_small_large 1 0 (by decide) h1S h0L
    · have ha_pos1 : (0 : ℚ) < (a₁ : ℚ) := Nat.cast_pos.mpr ha₁
      have ha_pos2 : (0 : ℚ) < (a₂ : ℚ) := Nat.cast_pos.mpr ha₂
      have h2α_pos : (0 : ℚ) < ((2 * α : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hβ_pos : (0 : ℚ) < (β : ℚ) := Nat.cast_pos.mpr (by omega)
      have h2αβ_pos : (0 : ℚ) < ((2 * α * β : ℕ) : ℚ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have hlt0 : (a₁ : ℚ) / ((2 * α * β ^ 2 : ℕ) : ℚ) < (a₁ : ℚ) / (x 0 : ℚ) :=
        div_lt_div_of_pos_left ha_pos1 (Nat.cast_pos.mpr hx0) (Nat.cast_lt.mpr h0U)
      have hlt1 : (a₂ : ℚ) / ((2 * α * β ^ 2 : ℕ) : ℚ) < (a₂ : ℚ) / (x 1 : ℚ) :=
        div_lt_div_of_pos_left ha_pos2 (Nat.cast_pos.mpr hx1) (Nat.cast_lt.mpr h1U)
      have hlow_y : (1 : ℚ) / ((2 * α * β : ℕ) : ℚ) < 1 / (y : ℚ) := by
        have hsum_eq : (a₁ : ℚ) / ((2 * α * β ^ 2 : ℕ) : ℚ) +
            (a₂ : ℚ) / ((2 * α * β ^ 2 : ℕ) : ℚ) = 1 / ((2 * α * β : ℕ) : ℚ) := by
          have hβq : (a₁ : ℚ) + (a₂ : ℚ) = (β : ℚ) := by exact_mod_cast rfl
          have hcast : ((2 * α * β ^ 2 : ℕ) : ℚ) = ((2 * α * β : ℕ) : ℚ) * (β : ℚ) := by
            push_cast; ring
          rw [hcast, ← add_div, hβq]
          field_simp
        linarith
      have hle0 : (a₁ : ℚ) / (x 0 : ℚ) ≤ (a₁ : ℚ) / ((2 * α * β : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left ha_pos1.le h2αβ_pos (Nat.cast_le.mpr h0L)
      have hle1 : (a₂ : ℚ) / (x 1 : ℚ) ≤ (a₂ : ℚ) / ((2 * α * β : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left ha_pos2.le h2αβ_pos (Nat.cast_le.mpr h1L)
      have hhi_y : (1 : ℚ) / (y : ℚ) ≤ 1 / ((2 * α : ℕ) : ℚ) := by
        have hsum_eq : (a₁ : ℚ) / ((2 * α * β : ℕ) : ℚ) +
            (a₂ : ℚ) / ((2 * α * β : ℕ) : ℚ) = 1 / ((2 * α : ℕ) : ℚ) := by
          have hβq : (a₁ : ℚ) + (a₂ : ℚ) = (β : ℚ) := by exact_mod_cast rfl
          have hcast : ((2 * α * β : ℕ) : ℚ) = ((2 * α : ℕ) : ℚ) * (β : ℚ) := by
            push_cast; ring
          rw [hcast, ← add_div, hβq]
          field_simp
        linarith
      have hy_ge : 2 * α ≤ y := by
        have hq := (one_div_le_one_div (Nat.cast_pos.mpr hy_pos) h2α_pos).mp hhi_y
        exact_mod_cast hq
      have hy_lt : y < 2 * α * β := by
        have hq := (one_div_lt_one_div h2αβ_pos (Nat.cast_pos.mpr hy_pos)).mp hlow_y
        exact_mod_cast hq
      rcases hyA with hyS | ⟨hyL, _⟩ <;> omega
  · have hxB : ∀ i : Fin 2, x i ∈ B := fun i ↦ (hmem_cls (x i) (hx_mem i)).2 (hcx i)
    have hyB : y ∈ B := (hmem_cls y hy_mem).2 hcy
    dsimp [B] at hxB hyB
    have ha_pos1 : (0 : ℚ) < (a₁ : ℚ) := Nat.cast_pos.mpr ha₁
    have ha_pos2 : (0 : ℚ) < (a₂ : ℚ) := Nat.cast_pos.mpr ha₂
    have hlt0 : (a₁ : ℚ) / ((2 * α * β : ℕ) : ℚ) < (a₁ : ℚ) / (x 0 : ℚ) :=
      div_lt_div_of_pos_left ha_pos1 (Nat.cast_pos.mpr hx0) (Nat.cast_lt.mpr (hxB 0).2)
    have hlt1 : (a₂ : ℚ) / ((2 * α * β : ℕ) : ℚ) < (a₂ : ℚ) / (x 1 : ℚ) :=
      div_lt_div_of_pos_left ha_pos2 (Nat.cast_pos.mpr hx1) (Nat.cast_lt.mpr (hxB 1).2)
    have hgt_y : (1 : ℚ) / ((2 * α : ℕ) : ℚ) < 1 / (y : ℚ) := by
      have hsum_eq : (a₁ : ℚ) / ((2 * α * β : ℕ) : ℚ) +
          (a₂ : ℚ) / ((2 * α * β : ℕ) : ℚ) = 1 / ((2 * α : ℕ) : ℚ) := by
        have hβq : (a₁ : ℚ) + (a₂ : ℚ) = (β : ℚ) := by exact_mod_cast rfl
        have hcast : ((2 * α * β : ℕ) : ℚ) = ((2 * α : ℕ) : ℚ) * (β : ℚ) := by
          push_cast; ring
        rw [hcast, ← add_div, hβq]
        have h2α_pos : (0 : ℚ) < ((2 * α : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hβ_pos : (0 : ℚ) < (β : ℚ) := Nat.cast_pos.mpr (by omega)
        field_simp
      linarith
    have hy_lt : y < 2 * α := by
      have hq := (one_div_lt_one_div (Nat.cast_pos.mpr (by omega : 0 < 2 * α))
        (Nat.cast_pos.mpr hy_pos)).mp hgt_y
      exact_mod_cast hq
    omega

/-- Two-term general-coefficient 2-color lower bound:
`2 * min a₁ a₂ * (a₁ + a₂)² ≤ Nat.weightedRecipRado₂ ![a₁, a₂]` for all positive integers
`a₁, a₂`. -/
theorem weightedRecipRado₂_two_ge {a₁ a₂ : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    2 * min a₁ a₂ * (a₁ + a₂) ^ 2 ≤ Nat.weightedRecipRado₂ ![a₁, a₂] := by
  have hα1 : 1 ≤ min a₁ a₂ := le_min ha₁ ha₂
  have hβ2 : 2 ≤ a₁ + a₂ := by omega
  have hpos : 1 ≤ 2 * min a₁ a₂ * (a₁ + a₂) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by omega) hα1) (pow_pos (by omega) 2)
  suffices hlt : 2 * min a₁ a₂ * (a₁ + a₂) ^ 2 - 1 < Nat.weightedRecipRado₂ ![a₁, a₂] by omega
  have ha : ∀ i : Fin 2, 1 ≤ ![a₁, a₂] i := fun i ↦ by fin_cases i <;> assumption
  rw [Nat.lt_weightedRecipRado₂_iff le_rfl ha, Nat.isWeightedRecipRadoRamsey_iff]
  push Not
  intro _
  exact ⟨weightedTwoColor₂ a₁ a₂, not_hasMonoWeightedRecipSol_weightedTwoColor₂ ha₁ ha₂⟩

/-- Tuple formulation of the two-term general-coefficient 2-color lower bound for arbitrary
`a : Fin 2 → ℕ` with positive entries. -/
theorem weightedRecipRado₂_fin_two_ge {a : Fin 2 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    2 * min (a 0) (a 1) * (a 0 + a 1) ^ 2 ≤ Nat.weightedRecipRado₂ a := by
  have heq : a = ![a 0, a 1] := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact weightedRecipRado₂_two_ge (ha 0) (ha 1)

end WeightedK2

/-! ### 3. General 2-Color Lower Bound for `k ≥ 3` and Combined Statement -/

section WeightedKGeThree

/-- Explicit 2-coloring of `{1, ..., (2 * α + 1) * β² - 1}` into
`A = {1, ..., 2α} ∪ {(2α + 1)β, ..., (2α + 1)β² - 1}` (color `0`) and
`B = {2α + 1, ..., (2α + 1)β - 1}` (color `1`), where `α = minFin hk a` and `β = ∑ i, a i`. -/
def weightedTwoColor {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    Finset.Icc 1 ((2 * minFin hk a + 1) * (∑ i : Fin k, a i) ^ 2 - 1) → Fin 2 :=
  let α := minFin hk a
  let β := ∑ i : Fin k, a i
  fun z ↦ if 2 * α + 1 ≤ z.1 ∧ z.1 < (2 * α + 1) * β then 1 else 0

theorem weightedTwoColor_def {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    weightedTwoColor hk a =
      fun z ↦
        if 2 * minFin hk a + 1 ≤ z.1 ∧ z.1 < (2 * minFin hk a + 1) * (∑ i : Fin k, a i) then 1
        else 0 := by
  rfl

/-- The 2-coloring `weightedTwoColor hk a` admits no monochromatic solution to
`∑ i : Fin k, a i / x i = 1 / y` when `3 ≤ k` and `∀ i, 1 ≤ a i`. -/
theorem not_hasMonoWeightedRecipSol_weightedTwoColor {k : ℕ} (hk : 3 ≤ k)
    {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) :
    ¬ Nat.HasMonoWeightedRecipSol 2 a
      ((2 * minFin (by omega) a + 1) * (∑ i : Fin k, a i) ^ 2 - 1)
      (weightedTwoColor (by omega) a) := by
  have hk_pos : 0 < k := by omega
  let α : ℕ := minFin hk_pos a
  let β : ℕ := ∑ i : Fin k, a i
  have hα1 : 1 ≤ α := pos_minFin hk_pos ha
  have hβ3 : 3 ≤ β := by
    have hsum : ∑ _ : Fin k, (1 : ℕ) ≤ ∑ i : Fin k, a i :=
      Finset.sum_le_sum fun i _ ↦ ha i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega
  have h2α1_pos : (0 : ℚ) < ((2 * α + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : (0 : ℚ) < (β : ℚ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℚ) < (((2 * α + 1) * β : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  let A : Set ℕ := {z | z ≤ 2 * α ∨ ((2 * α + 1) * β ≤ z ∧ z < (2 * α + 1) * β ^ 2)}
  let B : Set ℕ := {z | 2 * α + 1 ≤ z ∧ z < (2 * α + 1) * β}
  rw [Nat.hasMonoWeightedRecipSol_iff_exists_nat]
  rintro ⟨x, y, col, hx_mem, hy_mem, hcx, hcy, hsol⟩
  have hmem_cls : ∀ z (hz : z ∈ Finset.Icc 1 ((2 * α + 1) * β ^ 2 - 1)),
      (weightedTwoColor hk_pos a ⟨z, hz⟩ = 0 → z ∈ A) ∧
      (weightedTwoColor hk_pos a ⟨z, hz⟩ = 1 → z ∈ B) := fun z hz ↦ by
    have hz_lt : z < (2 * α + 1) * β ^ 2 := by
      have := (Finset.mem_Icc.mp hz).2
      have hpos : 1 ≤ (2 * α + 1) * β ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
      omega
    dsimp [weightedTwoColor, A, B, α, β] at hz_lt ⊢
    split_ifs with hB
    · exact ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ hB⟩
    · exact ⟨fun _ ↦ by omega, fun h1 ↦ absurd h1 (by decide)⟩
  have hy_pos := hsol.pos_right
  have heq := hsol.sum_eq
  have hβ_rat : (∑ i : Fin k, (a i : ℚ)) = (β : ℚ) := by
    dsimp [β]; push_cast; rfl
  fin_cases col
  · have hxA : ∀ i : Fin k, x i ∈ A := fun i ↦ (hmem_cls (x i) (hx_mem i)).1 (hcx i)
    have hyA : y ∈ A := (hmem_cls y hy_mem).1 hcy
    dsimp [A] at hxA hyA
    by_cases hex : ∃ i₀ : Fin k, x i₀ ≤ 2 * α
    · obtain ⟨i₀, hi₀_le⟩ := hex
      have hge_half : ∀ j : Fin k, x j ≤ 2 * α →
          (1 : ℚ) / 2 ≤ ((a j : ℕ) : ℚ) / (x j : ℚ) := fun j hj ↦ by
        have haj : α ≤ a j := minFin_le hk_pos a j
        have hstep1 : (α : ℚ) / ((2 * α : ℕ) : ℚ) ≤ (a j : ℚ) / (x j : ℚ) :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr haj)
            (Nat.cast_pos.mpr (hsol.pos_left j)) (Nat.cast_le.mpr hj)
        have hhalf : (1 : ℚ) / 2 = (α : ℚ) / ((2 * α : ℕ) : ℚ) := by
          have hαq : (α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp
        linarith
      have hotherL : ∀ j : Fin k, j ≠ i₀ →
          (2 * α + 1) * β ≤ x j ∧ x j < (2 * α + 1) * β ^ 2 := fun j hjne ↦ by
        rcases hxA j with hS | hL
        · exfalso
          have hex_third : ∃ m : Fin k, m ≠ i₀ ∧ m ≠ j := by
            by_cases h0 : i₀.1 ≠ 0 ∧ j.1 ≠ 0
            · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h.symm),
                fun h ↦ h0.2 (congrArg Fin.val h.symm)⟩
            · by_cases h1 : i₀.1 ≠ 1 ∧ j.1 ≠ 1
              · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h.symm),
                  fun h ↦ h1.2 (congrArg Fin.val h.symm)⟩
              · have hij_val : i₀.1 ≠ j.1 := fun hv ↦ hjne (Fin.ext hv.symm)
                refine ⟨⟨2, by omega⟩, fun h ↦ ?_, fun h ↦ ?_⟩
                · have hv : 2 = i₀.1 := congrArg Fin.val h
                  omega
                · have hv : 2 = j.1 := congrArg Fin.val h
                  omega
          obtain ⟨m, hm1, hm2⟩ := hex_third
          have hpos_m : (0 : ℚ) < (a m : ℚ) / (x m : ℚ) :=
            div_pos (Nat.cast_pos.mpr (ha m)) (Nat.cast_pos.mpr (hsol.pos_left m))
          have hi₀_mem : i₀ ∈ Finset.univ := Finset.mem_univ _
          have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩
          have hm_mem : m ∈ (Finset.univ.erase i₀).erase j :=
            Finset.mem_erase.mpr ⟨hm2, Finset.mem_erase.mpr ⟨hm1, Finset.mem_univ _⟩⟩
          have hsplit : ∑ s : Fin k, (a s : ℚ) / (x s : ℚ) =
              (a i₀ : ℚ) / (x i₀ : ℚ) + (a j : ℚ) / (x j : ℚ) +
              ∑ s ∈ (Finset.univ.erase i₀).erase j, (a s : ℚ) / (x s : ℚ) := by
            rw [← Finset.add_sum_erase Finset.univ (fun s : Fin k ↦ (a s : ℚ) / (x s : ℚ)) hi₀_mem,
              ← Finset.add_sum_erase (Finset.univ.erase i₀)
                (fun s : Fin k ↦ (a s : ℚ) / (x s : ℚ)) hj_mem]
            ring
          have hsum_rest_pos : (0 : ℚ) <
              ∑ s ∈ (Finset.univ.erase i₀).erase j, (a s : ℚ) / (x s : ℚ) :=
            lt_of_lt_of_le hpos_m
              (Finset.single_le_sum (f := fun s : Fin k ↦ (a s : ℚ) / (x s : ℚ))
                (fun s _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hm_mem)
          have hhalf_i0 := hge_half i₀ hi₀_le
          have hhalf_j := hge_half j hS
          have hy_le1 : (1 : ℚ) / (y : ℚ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hy_pos)]
            exact Nat.one_le_cast.mpr hy_pos
          linarith
        · exact hL
      have hrem_pos : (0 : ℚ) < ∑ j ∈ Finset.univ.erase i₀, (a j : ℚ) / (x j : ℚ) := by
        obtain ⟨j, hjne⟩ : ∃ j : Fin k, j ≠ i₀ := by
          by_cases h0 : i₀.1 = 0
          · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
            have hv : 1 = i₀.1 := congrArg Fin.val h
            omega
          · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h.symm)⟩
        have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩
        have hpos_j : (0 : ℚ) < (a j : ℚ) / (x j : ℚ) :=
          div_pos (Nat.cast_pos.mpr (ha j)) (Nat.cast_pos.mpr (hsol.pos_left j))
        exact lt_of_lt_of_le hpos_j
          (Finset.single_le_sum (f := fun j : Fin k ↦ (a j : ℚ) / (x j : ℚ))
            (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hj_mem)
      have hi0_lt_y : (a i₀ : ℚ) / (x i₀ : ℚ) < 1 / (y : ℚ) := by
        rw [← heq, ← Finset.add_sum_erase Finset.univ
          (fun j : Fin k ↦ (a j : ℚ) / (x j : ℚ)) (Finset.mem_univ i₀)]
        linarith
      have hy_eq1 : y = 1 := by
        have hhalf0 := hge_half i₀ hi₀_le
        have hlt1 : (1 : ℚ) / 2 < 1 / (y : ℚ) := by linarith
        have hy_lt2 : (y : ℚ) < 2 :=
          (one_div_lt_one_div (by norm_num : (0 : ℚ) < 2) (Nat.cast_pos.mpr hy_pos)).mp hlt1
        have : y < 2 := by exact_mod_cast hy_lt2
        omega
      have hai0_lt_xi0 : a i₀ < x i₀ := by
        have hlt1 : (a i₀ : ℚ) / (x i₀ : ℚ) < 1 := by
          rw [hy_eq1] at hi0_lt_y; simpa using hi0_lt_y
        have hq : (a i₀ : ℚ) < (x i₀ : ℚ) :=
          (div_lt_one (Nat.cast_pos.mpr (hsol.pos_left i₀))).mp hlt1
        exact_mod_cast hq
      have h1_sub_ge : (1 : ℚ) / ((2 * α : ℕ) : ℚ) ≤
          1 / (y : ℚ) - (a i₀ : ℚ) / (x i₀ : ℚ) := by
        rw [hy_eq1]; simp only [Nat.cast_one, div_one]
        have hx_pos_q : (0 : ℚ) < (x i₀ : ℚ) := Nat.cast_pos.mpr (hsol.pos_left i₀)
        have ha_le : (a i₀ : ℚ) ≤ ((x i₀ - 1 : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
        have hdiv_le : (a i₀ : ℚ) / (x i₀ : ℚ) ≤ ((x i₀ - 1 : ℕ) : ℚ) / (x i₀ : ℚ) :=
          div_le_div_of_nonneg_right ha_le hx_pos_q.le
        have hsub_eq : 1 - ((x i₀ - 1 : ℕ) : ℚ) / (x i₀ : ℚ) = 1 / (x i₀ : ℚ) := by
          have h1 : ((x i₀ - 1 : ℕ) : ℚ) + 1 = (x i₀ : ℚ) := by
            exact_mod_cast Nat.sub_add_cancel (hsol.pos_left i₀)
          field_simp; linarith
        have h1x_ge : (1 : ℚ) / ((2 * α : ℕ) : ℚ) ≤ 1 / (x i₀ : ℚ) :=
          one_div_le_one_div_of_le hx_pos_q (Nat.cast_le.mpr hi₀_le)
        linarith
      have hhi_sum : ∑ j ∈ Finset.univ.erase i₀, (a j : ℚ) / (x j : ℚ) <
          1 / ((2 * α + 1 : ℕ) : ℚ) := by
        have hterm_le : ∀ j ∈ Finset.univ.erase i₀,
            (a j : ℚ) / (x j : ℚ) ≤ (a j : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) := fun j hj ↦ by
          have hL := hotherL j (Finset.mem_erase.mp hj).1
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos (Nat.cast_le.mpr hL.1)
        have hsum1 : ∑ j ∈ Finset.univ.erase i₀, (a j : ℚ) / (x j : ℚ) ≤
            (∑ j ∈ Finset.univ.erase i₀, (a j : ℚ)) / (((2 * α + 1) * β : ℕ) : ℚ) := by
          calc ∑ j ∈ Finset.univ.erase i₀, (a j : ℚ) / (x j : ℚ)
              ≤ ∑ j ∈ Finset.univ.erase i₀, (a j : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) :=
                Finset.sum_le_sum hterm_le
            _ = (∑ j ∈ Finset.univ.erase i₀, (a j : ℚ)) / (((2 * α + 1) * β : ℕ) : ℚ) := by
                rw [← Finset.sum_div]
        have hnum_lt : ∑ j ∈ Finset.univ.erase i₀, (a j : ℚ) < (β : ℚ) := by
          have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ (a j : ℚ))
            (Finset.mem_univ i₀)
          have ha0 : (0 : ℚ) < (a i₀ : ℚ) := Nat.cast_pos.mpr (ha i₀)
          linarith
        have hdiv_lt :
            (∑ j ∈ Finset.univ.erase i₀, (a j : ℚ)) / (((2 * α + 1) * β : ℕ) : ℚ) <
              (β : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) :=
          div_lt_div_of_pos_right hnum_lt hden_pos
        have heq_right :
            (β : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) = 1 / ((2 * α + 1 : ℕ) : ℚ) := by
          have h2α1 : ((2 * α + 1 : ℕ) : ℚ) ≠ 0 := h2α1_pos.ne'
          have hβne : (β : ℚ) ≠ 0 := hβ_pos.ne'
          push_cast; field_simp
        linarith
      have hsplit_eq : 1 / (y : ℚ) - (a i₀ : ℚ) / (x i₀ : ℚ) =
          ∑ j ∈ Finset.univ.erase i₀, (a j : ℚ) / (x j : ℚ) := by
        rw [← heq, ← Finset.add_sum_erase Finset.univ
          (fun j : Fin k ↦ (a j : ℚ) / (x j : ℚ)) (Finset.mem_univ i₀)]
        linarith
      have hcmp : (1 : ℚ) / ((2 * α : ℕ) : ℚ) < 1 / ((2 * α + 1 : ℕ) : ℚ) := by linarith
      have hnat_lt : 2 * α + 1 < 2 * α := by
        have hq := (one_div_lt_one_div (Nat.cast_pos.mpr (by omega : 0 < 2 * α))
          h2α1_pos).mp hcmp
        exact_mod_cast hq
      omega
    · push Not at hex
      have hxL : ∀ i : Fin k, (2 * α + 1) * β ≤ x i ∧ x i < (2 * α + 1) * β ^ 2 := fun i ↦ by
        rcases hxA i with hS | hL
        · exact absurd hS (not_le.mpr (hex i))
        · exact hL
      have hterm_lt : ∀ i : Fin k, (a i : ℚ) / (((2 * α + 1) * β ^ 2 : ℕ) : ℚ) <
          (a i : ℚ) / (x i : ℚ) := fun i ↦
        div_lt_div_of_pos_left (Nat.cast_pos.mpr (ha i)) (Nat.cast_pos.mpr (hsol.pos_left i))
          (Nat.cast_lt.mpr (hxL i).2)
      have hsum_gt : ∑ i : Fin k, (a i : ℚ) / (((2 * α + 1) * β ^ 2 : ℕ) : ℚ) <
          ∑ i : Fin k, (a i : ℚ) / (x i : ℚ) :=
        Finset.sum_lt_sum (fun i _ ↦ (hterm_lt i).le)
          ⟨⟨0, hk_pos⟩, Finset.mem_univ _, hterm_lt _⟩
      have hlow_y : (1 : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) < 1 / (y : ℚ) := by
        have hsum_eq : ∑ i : Fin k, (a i : ℚ) / (((2 * α + 1) * β ^ 2 : ℕ) : ℚ) =
            1 / (((2 * α + 1) * β : ℕ) : ℚ) := by
          rw [← Finset.sum_div, hβ_rat]
          have h2α1 : ((2 * α + 1 : ℕ) : ℚ) ≠ 0 := h2α1_pos.ne'
          have hβne : (β : ℚ) ≠ 0 := hβ_pos.ne'
          push_cast; field_simp
        linarith
      have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin k)), (a i : ℚ) / (x i : ℚ) ≤
          (a i : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) := fun i _ ↦
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos (Nat.cast_le.mpr (hxL i).1)
      have hsum_le : ∑ i : Fin k, (a i : ℚ) / (x i : ℚ) ≤
          ∑ i : Fin k, (a i : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) :=
        Finset.sum_le_sum hterm_le
      have hhi_y : (1 : ℚ) / (y : ℚ) ≤ 1 / ((2 * α + 1 : ℕ) : ℚ) := by
        have hsum_eq : ∑ i : Fin k, (a i : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) =
            1 / ((2 * α + 1 : ℕ) : ℚ) := by
          rw [← Finset.sum_div, hβ_rat]
          have h2α1 : ((2 * α + 1 : ℕ) : ℚ) ≠ 0 := h2α1_pos.ne'
          have hβne : (β : ℚ) ≠ 0 := hβ_pos.ne'
          push_cast; field_simp
        linarith
      have hy_ge : 2 * α + 1 ≤ y := by
        have hq := (one_div_le_one_div (Nat.cast_pos.mpr hy_pos) h2α1_pos).mp hhi_y
        exact_mod_cast hq
      have hy_lt : y < (2 * α + 1) * β := by
        have hq := (one_div_lt_one_div hden_pos (Nat.cast_pos.mpr hy_pos)).mp hlow_y
        exact_mod_cast hq
      rcases hyA with hyS | ⟨hyL, _⟩ <;> omega
  · have hxB : ∀ i : Fin k, x i ∈ B := fun i ↦ (hmem_cls (x i) (hx_mem i)).2 (hcx i)
    have hyB : y ∈ B := (hmem_cls y hy_mem).2 hcy
    dsimp [B] at hxB hyB
    have hterm_lt : ∀ i : Fin k, (a i : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) <
        (a i : ℚ) / (x i : ℚ) := fun i ↦
      div_lt_div_of_pos_left (Nat.cast_pos.mpr (ha i)) (Nat.cast_pos.mpr (hsol.pos_left i))
        (Nat.cast_lt.mpr (hxB i).2)
    have hsum_gt : ∑ i : Fin k, (a i : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) <
        ∑ i : Fin k, (a i : ℚ) / (x i : ℚ) :=
      Finset.sum_lt_sum (fun i _ ↦ (hterm_lt i).le) ⟨⟨0, hk_pos⟩, Finset.mem_univ _, hterm_lt _⟩
    have hgt_y : (1 : ℚ) / ((2 * α + 1 : ℕ) : ℚ) < 1 / (y : ℚ) := by
      have hsum_eq : ∑ i : Fin k, (a i : ℚ) / (((2 * α + 1) * β : ℕ) : ℚ) =
          1 / ((2 * α + 1 : ℕ) : ℚ) := by
        rw [← Finset.sum_div, hβ_rat]
        have h2α1 : ((2 * α + 1 : ℕ) : ℚ) ≠ 0 := h2α1_pos.ne'
        have hβne : (β : ℚ) ≠ 0 := hβ_pos.ne'
        push_cast; field_simp
      linarith
    have hy_lt : y < 2 * α + 1 := by
      have hq := (one_div_lt_one_div h2α1_pos (Nat.cast_pos.mpr hy_pos)).mp hgt_y
      exact_mod_cast hq
    omega

/-- Multi-term general-coefficient 2-color lower bound:
`(2 * minFin _ a + 1) * (∑ i, a i)² ≤ Nat.weightedRecipRado₂ a` for all `k ≥ 3` and positive
weights `a : Fin k → ℕ`. -/
theorem weightedRecipRado₂_ge {k : ℕ} (hk : 3 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) :
    (2 * minFin (by omega) a + 1) * (∑ i : Fin k, a i) ^ 2 ≤ Nat.weightedRecipRado₂ a := by
  have hk_pos : 0 < k := by omega
  have hα1 : 1 ≤ minFin hk_pos a := pos_minFin hk_pos ha
  have hβ_pos : 1 ≤ ∑ i : Fin k, a i := by
    have h1 := ha ⟨0, hk_pos⟩
    exact le_trans h1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hpos : 1 ≤ (2 * minFin hk_pos a + 1) * (∑ i : Fin k, a i) ^ 2 :=
    Nat.mul_pos (by omega) (pow_pos hβ_pos 2)
  suffices hlt :
      (2 * minFin hk_pos a + 1) * (∑ i : Fin k, a i) ^ 2 - 1 < Nat.weightedRecipRado₂ a by
    omega
  rw [Nat.lt_weightedRecipRado₂_iff (by omega) ha, Nat.isWeightedRecipRadoRamsey_iff]
  push Not
  intro _
  exact ⟨weightedTwoColor hk_pos a, not_hasMonoWeightedRecipSol_weightedTwoColor hk ha⟩

/-- Combined general-coefficient 2-color lower bounds:
`2 * min a₁ a₂ * (a₁ + a₂)² ≤ f(a₁, a₂)` for all positive integers `a₁, a₂`, and
`(2 * min_i a_i + 1) * (∑ i, a_i)² ≤ f(a₁, ..., a_k)` for all `k ≥ 3` and positive weights
`a₁, ..., a_k`. -/
theorem weightedRecipRado₂_lower_bounds :
    (∀ a₁ a₂ : ℕ, 1 ≤ a₁ → 1 ≤ a₂ →
      2 * min a₁ a₂ * (a₁ + a₂) ^ 2 ≤ Nat.weightedRecipRado₂ ![a₁, a₂]) ∧
    (∀ (k : ℕ) (hk : 3 ≤ k) (a : Fin k → ℕ), (∀ i, 1 ≤ a i) →
      (2 * minFin (by omega) a + 1) * (∑ i : Fin k, a i) ^ 2 ≤ Nat.weightedRecipRado₂ a) :=
  ⟨fun _ _ ha₁ ha₂ ↦ weightedRecipRado₂_two_ge ha₁ ha₂,
   fun _ hk _ ha ↦ weightedRecipRado₂_ge hk ha⟩

end WeightedKGeThree

end Papers.arxiv_2607_04373

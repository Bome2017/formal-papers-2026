module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collier Gaiser, Mojtaba Ramezanpour, "A
   sharp lower bound for some reciprocal Rado numbers", arXiv:2607.04373 (v1),
   https://arxiv.org/abs/2607.04373v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2607_04373.TwoColorPrimePowers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 2-Color Reciprocal Rado Numbers for $k = 3 \cdot 2^m$

This module formalizes the exact evaluation $f_2(k) = 3k^2$ for the infinite family
$k = 3 \cdot 2^m$ ($m \ge 1$), including an unconditional analytic proof of the base case
$k = 6$ ($f_2(6) = 108$) and the four-case dyadic induction for $m \ge 2$, together with the
combined 2-color dichotomy theorem from Collier Gaiser and Mojtaba Ramezanpour, *A sharp lower
bound for some reciprocal Rado numbers* (`arXiv:2607.04373v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04373.exists_isUnitFractionSol_two` and
  `Papers.arxiv_2607_04373.exists_isUnitFractionSol_three`: two-block and three-block tuple
  constructors for `Nat.IsUnitFractionSol`.
- `Papers.arxiv_2607_04373.isRecipRadoRamsey_two_six` and
  `Papers.arxiv_2607_04373.recipRado_two_six`: unconditional proof that $f_2(6) = 108$.
- `Papers.arxiv_2607_04373.isRecipRadoRamsey_two_three_mul_two_pow`,
  `Papers.arxiv_2607_04373.recipRado_two_three_mul_two_pow`, and
  `Papers.arxiv_2607_04373.recipRado_two_eq_three_mul_sq_of_three_mul_two_pow`: exact evaluation
  $f_2(3 \cdot 2^m) = 3 (3 \cdot 2^m)^2$ for all $m \ge 1$.
- `Papers.arxiv_2607_04373.recipRado_two_combined`,
  `Papers.arxiv_2607_04373.not_isOddPrimePower_three_mul_two_pow`, and
  `Papers.arxiv_2607_04373.recipRado_two_ne_three_mul_sq_of_isOddPrimePower`: combined 2-color
  theorem and disjointness of $k = 3 \cdot 2^m$ ($m \ge 1$) from odd prime powers.

## Source correspondence

Corresponds to `Lower_Bound_Unit_Fractions.tex`
(`arXiv:2607.04373v1`):
- Exact family proof and `\label{Identity:1}`–`\label{Identity:6}` (lines 360–484):
  `isRecipRadoRamsey_two_six`, `recipRado_two_six`,
  `isRecipRadoRamsey_two_three_mul_two_pow`, `recipRado_two_three_mul_two_pow`,
  `recipRado_two_eq_three_mul_sq_of_three_mul_two_pow`.
- `\label{Theorem:2-ColoringsCombined}` and odd-prime-power discussion (lines 98–106):
  `recipRado_two_combined`, `not_isOddPrimePower_three_mul_two_pow`,
  `recipRado_two_ne_three_mul_sq_of_isOddPrimePower`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2607_04373

/-! ### 1. Multi-Block Unit-Fraction Constructors and Ambient Color-Forcing Lemmas -/

section ForcingHelpers

private lemma exists_isUnitFractionSol_two_strict {k m₁ m₂ b₁ b₂ y : ℕ}
    (hm : m₁ + m₂ = k) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hy : 0 < y)
    (heq : (m₁ : ℚ) / b₁ + (m₂ : ℚ) / b₂ = 1 / y) :
    ∃ x : Fin k → ℕ, (∀ i, (0 < m₁ ∧ x i = b₁) ∨ (0 < m₂ ∧ x i = b₂)) ∧
      Nat.IsUnitFractionSol k x y := by
  let e : Fin (m₁ + m₂) ≃ Fin k := finCongr hm
  let x₀ : Fin (m₁ + m₂) → ℕ := fun i ↦ if i.1 < m₁ then b₁ else b₂
  refine ⟨x₀ ∘ e.symm, fun i ↦ ?_, Nat.isUnitFractionSol_iff.mpr ⟨fun i ↦ ?_, hy, ?_⟩⟩
  · dsimp [x₀]; split_ifs
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr ⟨by have := (e.symm i).2; omega, rfl⟩
  · dsimp [x₀]; split_ifs <;> assumption
  · dsimp only [Function.comp_apply]
    rw [Fintype.sum_equiv e.symm (fun i ↦ (1 : ℚ) / (x₀ (e.symm i) : ℚ))
      (fun j ↦ (1 : ℚ) / (x₀ j : ℚ)) (fun _ ↦ rfl), Fin.sum_univ_add]
    have hL : ∀ j : Fin m₁, x₀ (Fin.castAdd m₂ j) = b₁ := fun j ↦ by simp [x₀, j.2]
    have hR : ∀ j : Fin m₂, x₀ (Fin.natAdd m₁ j) = b₂ := fun j ↦ by simp [x₀]
    simp only [hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simpa [div_eq_mul_inv] using heq

/-- Two-block tuple constructor for `Nat.IsUnitFractionSol`: if `m₁ + m₂ = k` and
`m₁ / b₁ + m₂ / b₂ = 1 / y` for positive integers `b₁, b₂, y`, there exists a solution tuple whose
entries all lie in `{b₁, b₂}`. -/
theorem exists_isUnitFractionSol_two {k m₁ m₂ b₁ b₂ y : ℕ} (hm : m₁ + m₂ = k)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hy : 0 < y)
    (heq : (m₁ : ℚ) / b₁ + (m₂ : ℚ) / b₂ = 1 / y) :
    ∃ x : Fin k → ℕ, (∀ i, x i = b₁ ∨ x i = b₂) ∧ Nat.IsUnitFractionSol k x y := by
  obtain ⟨x, hmem, hsol⟩ := exists_isUnitFractionSol_two_strict hm hb₁ hb₂ hy heq
  exact ⟨x, fun i ↦ (hmem i).elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2), hsol⟩

private lemma exists_isUnitFractionSol_three_strict {k m₁ m₂ m₃ b₁ b₂ b₃ y : ℕ}
    (hm : m₁ + m₂ + m₃ = k) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hy : 0 < y)
    (heq : (m₁ : ℚ) / b₁ + (m₂ : ℚ) / b₂ + (m₃ : ℚ) / b₃ = 1 / y) :
    ∃ x : Fin k → ℕ,
      (∀ i, (0 < m₁ ∧ x i = b₁) ∨ (0 < m₂ ∧ x i = b₂) ∨ (0 < m₃ ∧ x i = b₃)) ∧
        Nat.IsUnitFractionSol k x y := by
  let e : Fin (m₁ + m₂ + m₃) ≃ Fin k := finCongr hm
  let x₀ : Fin (m₁ + m₂ + m₃) → ℕ :=
    fun i ↦ if i.1 < m₁ then b₁ else if i.1 < m₁ + m₂ then b₂ else b₃
  refine ⟨x₀ ∘ e.symm, fun i ↦ ?_, Nat.isUnitFractionSol_iff.mpr ⟨fun i ↦ ?_, hy, ?_⟩⟩
  · dsimp [x₀]; split_ifs
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨by have := (e.symm i).2; omega, rfl⟩)
  · dsimp [x₀]; split_ifs <;> assumption
  · dsimp only [Function.comp_apply]
    rw [Fintype.sum_equiv e.symm (fun i ↦ (1 : ℚ) / (x₀ (e.symm i) : ℚ))
      (fun j ↦ (1 : ℚ) / (x₀ j : ℚ)) (fun _ ↦ rfl), Fin.sum_univ_add, Fin.sum_univ_add]
    have h1 : ∀ j : Fin m₁, x₀ (Fin.castAdd m₃ (Fin.castAdd m₂ j)) = b₁ := fun j ↦ by
      simp [x₀, j.2]
    have h2 : ∀ j : Fin m₂, x₀ (Fin.castAdd m₃ (Fin.natAdd m₁ j)) = b₂ := fun j ↦ by
      dsimp [x₀]; split_ifs <;> omega
    have h3 : ∀ j : Fin m₃, x₀ (Fin.natAdd (m₁ + m₂) j) = b₃ := fun j ↦ by
      dsimp [x₀]; split_ifs with hlt1 hlt2
      · omega
      · omega
      · rfl
    simp only [h1, h2, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simpa [div_eq_mul_inv] using heq

/-- Three-block tuple constructor for `Nat.IsUnitFractionSol`: if `m₁ + m₂ + m₃ = k` and
`m₁ / b₁ + m₂ / b₂ + m₃ / b₃ = 1 / y` for positive integers `b₁, b₂, b₃, y`, there exists a
solution tuple whose entries all lie in `{b₁, b₂, b₃}`. -/
theorem exists_isUnitFractionSol_three {k m₁ m₂ m₃ b₁ b₂ b₃ y : ℕ}
    (hm : m₁ + m₂ + m₃ = k) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hy : 0 < y)
    (heq : (m₁ : ℚ) / b₁ + (m₂ : ℚ) / b₂ + (m₃ : ℚ) / b₃ = 1 / y) :
    ∃ x : Fin k → ℕ, (∀ i, x i = b₁ ∨ x i = b₂ ∨ x i = b₃) ∧ Nat.IsUnitFractionSol k x y := by
  obtain ⟨x, hmem, hsol⟩ := exists_isUnitFractionSol_three_strict hm hb₁ hb₂ hb₃ hy heq
  refine ⟨x, fun i ↦ ?_, hsol⟩
  rcases hmem i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

private def NoMonoAmbient (k N : ℕ) (c : ℕ → Fin 2) : Prop :=
  ¬ ∃ (x : Fin k → ℕ) (y : ℕ) (col : Fin 2),
      (∀ i, x i ∈ Finset.Icc 1 N) ∧ y ∈ Finset.Icc 1 N ∧
        (∀ i, c (x i) = col) ∧ c y = col ∧ Nat.IsUnitFractionSol k x y

private lemma noMonoAmbient_swap {k N : ℕ} {c : ℕ → Fin 2} (hno : NoMonoAmbient k N c) :
    NoMonoAmbient k N (Equiv.swap (0 : Fin 2) 1 ∘ c) := by
  rintro ⟨x, y, col, hx, hy, hcx, hcy, hsol⟩
  exact hno ⟨x, y, Equiv.swap (0 : Fin 2) 1 col, hx, hy,
    fun i ↦ (Equiv.swap_apply_self (0 : Fin 2) 1 (c (x i))).symm.trans (congrArg _ (hcx i)),
    (Equiv.swap_apply_self (0 : Fin 2) 1 (c y)).symm.trans (congrArg _ hcy), hsol⟩

private lemma fin2_cases (u : Fin 2) : u = 0 ∨ u = 1 := by
  fin_cases u <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma fin2_ne_zero {u : Fin 2} (h : u ≠ 0) : u = 1 := by
  fin_cases u <;> simp_all

private lemma fin2_ne_one {u : Fin 2} (h : u ≠ 1) : u = 0 := by
  fin_cases u <;> simp_all

private lemma fin2_other {u col : Fin 2} (h : u ≠ col) : u = 1 - col := by
  fin_cases u <;> fin_cases col <;> simp_all

private lemma fin2_one_sub_one_sub (col : Fin 2) : 1 - (1 - col) = col := by
  fin_cases col <;> decide

private lemma color_mul_eq_sub {k N a : ℕ} {c : ℕ → Fin 2} {col : Fin 2}
    (hno : NoMonoAmbient k N c) (hk : 1 ≤ k) (ha1 : 1 ≤ a) (hakN : a * k ≤ N)
    (hca : c a = col) : c (a * k) = 1 - col := by
  apply fin2_other
  intro heq
  exact hno ⟨fun _ ↦ a * k, a, col,
    fun _ ↦ Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hk, hakN⟩,
    Finset.mem_Icc.mpr ⟨ha1, le_trans (Nat.le_mul_of_pos_right a hk) hakN⟩,
    fun _ ↦ heq, hca, Nat.isUnitFractionSol_const ha1 hk⟩

private lemma color_of_mul_eq_sub {k N a : ℕ} {c : ℕ → Fin 2} {col : Fin 2}
    (hno : NoMonoAmbient k N c) (hk : 1 ≤ k) (ha1 : 1 ≤ a) (hakN : a * k ≤ N)
    (hcak : c (a * k) = col) : c a = 1 - col := by
  apply fin2_other
  intro heq
  have h1 := color_mul_eq_sub hno hk ha1 hakN heq
  rw [hcak] at h1
  fin_cases col <;> simp at h1

private lemma rat_eq_two_block {m₁ m₂ b₁ b₂ a : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (ha : 0 < a)
    (hnat : a * (m₁ * b₂ + m₂ * b₁) = b₁ * b₂) :
    (m₁ : ℚ) / b₁ + (m₂ : ℚ) / b₂ = 1 / a := by
  have hb₁q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
  have hb₂q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hq : (a : ℚ) * ((m₁ : ℚ) * b₂ + (m₂ : ℚ) * b₁) = (b₁ : ℚ) * b₂ := by
    exact_mod_cast hnat
  field_simp
  linarith

private lemma rat_eq_three_block {m₁ m₂ m₃ b₁ b₂ b₃ a : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (ha : 0 < a)
    (hnat : a * (m₁ * b₂ * b₃ + m₂ * b₁ * b₃ + m₃ * b₁ * b₂) = b₁ * b₂ * b₃) :
    (m₁ : ℚ) / b₁ + (m₂ : ℚ) / b₂ + (m₃ : ℚ) / b₃ = 1 / a := by
  have hb₁q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
  have hb₂q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
  have hb₃q : (b₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₃.ne'
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hq : (a : ℚ) * ((m₁ : ℚ) * b₂ * b₃ + (m₂ : ℚ) * b₁ * b₃ + (m₃ : ℚ) * b₁ * b₂) =
      (b₁ : ℚ) * b₂ * b₃ := by
    exact_mod_cast hnat
  field_simp
  linarith

private lemma false_two_block {k N m₁ m₂ b₁ b₂ a : ℕ} {c : ℕ → Fin 2} {col : Fin 2}
    (hno : NoMonoAmbient k N c) (hm : m₁ + m₂ = k)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (ha1 : 1 ≤ a) (haN : a ≤ N)
    (hnat : a * (m₁ * b₂ + m₂ * b₁) = b₁ * b₂)
    (hc₁ : 0 < m₁ → b₁ ≤ N ∧ c b₁ = col) (hc₂ : 0 < m₂ → b₂ ≤ N ∧ c b₂ = col)
    (hca : c a = col) : False := by
  obtain ⟨x, hmem, hsol⟩ := exists_isUnitFractionSol_two_strict hm hb₁ hb₂ ha1
    (rat_eq_two_block hb₁ hb₂ ha1 hnat)
  refine hno ⟨x, a, col, fun i ↦ ?_, Finset.mem_Icc.mpr ⟨ha1, haN⟩, fun i ↦ ?_, hca, hsol⟩
  · rcases hmem i with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨hb₁, (hc₁ h).1⟩
    · exact Finset.mem_Icc.mpr ⟨hb₂, (hc₂ h).1⟩
  · rcases hmem i with ⟨h, hxi⟩ | ⟨h, hxi⟩
    · rw [hxi]; exact (hc₁ h).2
    · rw [hxi]; exact (hc₂ h).2

private lemma force_two_block_right {k N m₁ m₂ b₁ b₂ a : ℕ} {c : ℕ → Fin 2} {col : Fin 2}
    (hno : NoMonoAmbient k N c) (hm : m₁ + m₂ = k)
    (hb₁ : 0 < b₁) (hb₂1 : 1 ≤ b₂) (hb₂N : b₂ ≤ N) (ha1 : 1 ≤ a) (haN : a ≤ N)
    (hnat : a * (m₁ * b₂ + m₂ * b₁) = b₁ * b₂)
    (hc₁ : 0 < m₁ → b₁ ≤ N ∧ c b₁ = col) (hca : c a = col) :
    c b₂ = 1 - col := by
  apply fin2_other
  intro hcb₂
  exact false_two_block hno hm hb₁ hb₂1 ha1 haN hnat hc₁ (fun _ ↦ ⟨hb₂N, hcb₂⟩) hca

private lemma force_two_block_left {k N m₁ m₂ b₁ b₂ a : ℕ} {c : ℕ → Fin 2} {col : Fin 2}
    (hno : NoMonoAmbient k N c) (hm : m₁ + m₂ = k)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (ha1 : 1 ≤ a) (haN : a ≤ N)
    (hnat : a * (m₁ * b₂ + m₂ * b₁) = b₁ * b₂)
    (hc₁ : 0 < m₁ → b₁ ≤ N ∧ c b₁ = col) (hc₂ : 0 < m₂ → b₂ ≤ N ∧ c b₂ = col) :
    c a = 1 - col := by
  apply fin2_other
  intro hca
  exact false_two_block hno hm hb₁ hb₂ ha1 haN hnat hc₁ hc₂ hca

private lemma false_three_block {k N m₁ m₂ m₃ b₁ b₂ b₃ a : ℕ} {c : ℕ → Fin 2} {col : Fin 2}
    (hno : NoMonoAmbient k N c) (hm : m₁ + m₂ + m₃ = k)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (ha1 : 1 ≤ a) (haN : a ≤ N)
    (hnat : a * (m₁ * b₂ * b₃ + m₂ * b₁ * b₃ + m₃ * b₁ * b₂) = b₁ * b₂ * b₃)
    (hc₁ : 0 < m₁ → b₁ ≤ N ∧ c b₁ = col) (hc₂ : 0 < m₂ → b₂ ≤ N ∧ c b₂ = col)
    (hc₃ : 0 < m₃ → b₃ ≤ N ∧ c b₃ = col) (hca : c a = col) : False := by
  obtain ⟨x, hmem, hsol⟩ := exists_isUnitFractionSol_three_strict hm hb₁ hb₂ hb₃ ha1
    (rat_eq_three_block hb₁ hb₂ hb₃ ha1 hnat)
  refine hno ⟨x, a, col, fun i ↦ ?_, Finset.mem_Icc.mpr ⟨ha1, haN⟩, fun i ↦ ?_, hca, hsol⟩
  · rcases hmem i with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨hb₁, (hc₁ h).1⟩
    · exact Finset.mem_Icc.mpr ⟨hb₂, (hc₂ h).1⟩
    · exact Finset.mem_Icc.mpr ⟨hb₃, (hc₃ h).1⟩
  · rcases hmem i with ⟨h, hxi⟩ | ⟨h, hxi⟩ | ⟨h, hxi⟩
    · rw [hxi]; exact (hc₁ h).2
    · rw [hxi]; exact (hc₂ h).2
    · rw [hxi]; exact (hc₃ h).2

private lemma force_three_block_right {k N m₁ m₂ m₃ b₁ b₂ b₃ a : ℕ} {c : ℕ → Fin 2}
    {col : Fin 2} (hno : NoMonoAmbient k N c) (hm : m₁ + m₂ + m₃ = k)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃1 : 1 ≤ b₃) (hb₃N : b₃ ≤ N)
    (ha1 : 1 ≤ a) (haN : a ≤ N)
    (hnat : a * (m₁ * b₂ * b₃ + m₂ * b₁ * b₃ + m₃ * b₁ * b₂) = b₁ * b₂ * b₃)
    (hc₁ : 0 < m₁ → b₁ ≤ N ∧ c b₁ = col) (hc₂ : 0 < m₂ → b₂ ≤ N ∧ c b₂ = col)
    (hca : c a = col) : c b₃ = 1 - col := by
  apply fin2_other
  intro hcb₃
  exact false_three_block hno hm hb₁ hb₂ hb₃1 ha1 haN hnat hc₁ hc₂ (fun _ ↦ ⟨hb₃N, hcb₃⟩) hca

end ForcingHelpers

/-! ### 2. Unconditional Base Case `k = 6`: `f₂(6) = 108` -/

section BaseCaseSix

private lemma case1_six {c : ℕ → Fin 2} (hno : NoMonoAmbient 6 108 c)
    (hc2 : c 2 = 0) (hc3 : c 3 = 1) : False := by
  have hc18 : c 18 = 0 := color_mul_eq_sub hno (a := 3) (by decide) (by decide) (by decide) hc3
  have hc12 : c 12 = 1 := color_mul_eq_sub hno (a := 2) (by decide) (by decide) (by decide) hc2
  have hc108 : c 108 = 1 :=
    color_mul_eq_sub hno (a := 18) (by decide) (by decide) (by decide) hc18
  have hc9 : c 9 = 1 :=
    force_two_block_right hno (m₁ := 3) (m₂ := 3) (b₁ := 18) (b₂ := 9) (a := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ ↦ ⟨by decide, hc18⟩) hc2
  exact false_three_block hno (m₁ := 2) (m₂ := 1) (m₃ := 3)
    (b₁ := 9) (b₂ := 12) (b₃ := 108) (a := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ ↦ ⟨by decide, hc9⟩) (fun _ ↦ ⟨by decide, hc12⟩) (fun _ ↦ ⟨by decide, hc108⟩) hc3

private lemma case2_six {c : ℕ → Fin 2} (hno : NoMonoAmbient 6 108 c)
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc3 : c 3 = 0) (hc4 : c 4 = 1) : False := by
  have hc24 : c 24 = 1 :=
    force_three_block_right hno (m₁ := 1) (m₂ := 1) (m₃ := 4)
      (b₁ := 2) (b₂ := 3) (b₃ := 24) (a := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun _ ↦ ⟨by decide, hc2⟩) (fun _ ↦ ⟨by decide, hc3⟩) hc1
  have hc24_zero : c 24 = 0 :=
    color_mul_eq_sub hno (a := 4) (by decide) (by decide) (by decide) hc4
  exact absurd (hc24.symm.trans hc24_zero) (by decide)

private lemma case3_six {c : ℕ → Fin 2} (hno : NoMonoAmbient 6 108 c)
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc3 : c 3 = 0) (hc4 : c 4 = 0) : False := by
  have hc30 : c 30 = 1 :=
    force_two_block_right hno (m₁ := 1) (m₂ := 5) (b₁ := 3) (b₂ := 30) (a := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ ↦ ⟨by decide, hc3⟩) hc2
  have hc60 : c 60 = 1 :=
    force_two_block_right hno (m₁ := 1) (m₂ := 5) (b₁ := 4) (b₂ := 60) (a := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ ↦ ⟨by decide, hc4⟩) hc3
  have hc6 : c 6 = 0 :=
    force_two_block_left hno (m₁ := 4) (m₂ := 2) (b₁ := 30) (b₂ := 60) (a := 6) (col := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ ↦ ⟨by decide, hc30⟩) (fun _ ↦ ⟨by decide, hc60⟩)
  have hc6_one : c 6 = 1 :=
    color_mul_eq_sub hno (a := 1) (by decide) (by decide) (by decide) hc1
  exact absurd (hc6.symm.trans hc6_one) (by decide)

private lemma case4_six {c : ℕ → Fin 2} (hno : NoMonoAmbient 6 108 c)
    (hc1 : c 1 = 0) (hc2 : c 2 = 1) (hc3 : c 3 = 1) : False := by
  have hc12 : c 12 = 0 := color_mul_eq_sub hno (a := 2) (by decide) (by decide) (by decide) hc2
  have hc4 : c 4 = 1 :=
    force_two_block_right hno (m₁ := 3) (m₂ := 3) (b₁ := 12) (b₂ := 4) (a := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ ↦ ⟨by decide, hc12⟩) hc1
  have hc30 : c 30 = 0 :=
    force_two_block_right hno (m₁ := 1) (m₂ := 5) (b₁ := 3) (b₂ := 30) (a := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ ↦ ⟨by decide, hc3⟩) hc2
  have hc5 : c 5 = 1 := color_of_mul_eq_sub hno (a := 5) (by decide) (by decide) (by decide) hc30
  have hc100 : c 100 = 1 :=
    force_two_block_right hno (m₁ := 1) (m₂ := 5) (b₁ := 30) (b₂ := 100) (a := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ ↦ ⟨by decide, hc30⟩) hc12
  exact false_two_block hno (m₁ := 1) (m₂ := 5) (b₁ := 5) (b₂ := 100) (a := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ ↦ ⟨by decide, hc5⟩) (fun _ ↦ ⟨by decide, hc100⟩) hc4

/-- Every 2-coloring of `{1, ..., 108}` admits a monochromatic 6-term unit-fraction solution. -/
theorem isRecipRadoRamsey_two_six : Nat.IsRecipRadoRamsey 2 6 108 := by
  rw [Nat.isRecipRadoRamsey_iff_ambient (by decide)]
  refine ⟨by decide, fun c ↦ ?_⟩
  by_contra hno
  change NoMonoAmbient 6 108 c at hno
  by_cases h23 : c 2 ≠ c 3
  · rcases fin2_cases (c 2) with hc2 | hc2
    · exact case1_six hno hc2 (fin2_ne_zero (by rw [← hc2]; exact h23.symm))
    · have hc3 : c 3 = 0 := fin2_ne_one (by rw [← hc2]; exact h23.symm)
      exact case1_six (noMonoAmbient_swap hno) (by simp [hc2]) (by simp [hc3])
  · rw [not_ne_iff] at h23
    by_cases h12 : c 1 ≠ c 2
    · rcases fin2_cases (c 1) with hc1 | hc1
      · exact case4_six hno hc1 (fin2_ne_zero (by rw [← hc1]; exact h12.symm))
          (h23.symm.trans (fin2_ne_zero (by rw [← hc1]; exact h12.symm)))
      · have hc2 : c 2 = 0 := fin2_ne_one (by rw [← hc1]; exact h12.symm)
        exact case4_six (noMonoAmbient_swap hno) (by simp [hc1]) (by simp [hc2])
          (by simp [← h23, hc2])
    · rw [not_ne_iff] at h12
      have hwlog : ∀ c' : ℕ → Fin 2, NoMonoAmbient 6 108 c' →
          c' 1 = 0 → c' 2 = 0 → c' 3 = 0 → False := fun c' hno' h1 h2 h3 ↦ by
        rcases fin2_cases (c' 4) with h4 | h4
        · exact case3_six hno' h1 h2 h3 h4
        · exact case2_six hno' h1 h2 h3 h4
      rcases fin2_cases (c 1) with hc1 | hc1
      · exact hwlog c hno hc1 (h12.symm.trans hc1) (h23.symm.trans (h12.symm.trans hc1))
      · exact hwlog (Equiv.swap (0 : Fin 2) 1 ∘ c) (noMonoAmbient_swap hno)
          (by simp [hc1]) (by simp [← h12, hc1]) (by simp [← h23, ← h12, hc1])

/-- Exact 2-color reciprocal Rado number for `k = 6`: `f₂(6) = 108`. -/
theorem recipRado_two_six : Nat.recipRado 2 6 = 108 := by
  apply le_antisymm
  · exact (Nat.recipRado_le_iff (by decide)).mpr isRecipRadoRamsey_two_six
  · simpa using two_pow_sub_one_mul_pow_le_recipRado (r := 2) (k := 6) (by decide) (by decide)

end BaseCaseSix

/-! ### 3. General Exact Evaluation for `k = 3 * 2^m` (`m ≥ 2`) and Combined Theorems -/

section GeneralExactFamily

private lemma dyadic_step {t u : ℕ} {c : ℕ → Fin 2} {col : Fin 2}
    (hno : NoMonoAmbient (6 * t + 12) (3 * (6 * t + 12) ^ 2) c)
    (hu1 : 1 ≤ u) (hu_le : u ≤ t + 2)
    (hc2u : c (2 * u) = col) (hc3u : c (3 * u) = col) (hc4u : c (4 * u) = col) :
    c (6 * u) = col ∧ c (8 * u) = col := by
  let N : ℕ := 3 * (6 * t + 12) ^ 2
  have hk_pos : 1 ≤ 6 * t + 12 := by omega
  have h2u_le : 2 * u ≤ N := by dsimp [N]; nlinarith
  have h3u_le : 3 * u ≤ N := by dsimp [N]; nlinarith
  have h4u_le : 4 * u ≤ N := by dsimp [N]; nlinarith
  have h6u_le : 6 * u ≤ N := by dsimp [N]; nlinarith
  have h8u_le : 8 * u ≤ N := by dsimp [N]; nlinarith
  have hb1_le : 6 * u * (6 * t + 11) ≤ N := by dsimp [N]; nlinarith
  have hbound : 12 * u * (6 * t + 11) ≤ N := by dsimp [N]; nlinarith
  have hd1_le : 6 * u * (6 * t + 10) ≤ N := by dsimp [N]; nlinarith
  have hd2_le : 12 * u * (6 * t + 10) ≤ N := by dsimp [N]; nlinarith
  have hc_b1 : c (6 * u * (6 * t + 11)) = 1 - col :=
    force_two_block_right hno (m₁ := 1) (m₂ := 6 * t + 11)
      (b₁ := 3 * u) (b₂ := 6 * u * (6 * t + 11)) (a := 2 * u)
      (by omega) (by omega) (by nlinarith) hb1_le (by omega) h2u_le
      (by ring) (fun _ ↦ ⟨h3u_le, hc3u⟩) hc2u
  have hc_b2 : c (12 * u * (6 * t + 11)) = 1 - col :=
    force_two_block_right hno (m₁ := 1) (m₂ := 6 * t + 11)
      (b₁ := 4 * u) (b₂ := 12 * u * (6 * t + 11)) (a := 3 * u)
      (by omega) (by omega) (by nlinarith) hbound (by omega) h3u_le
      (by ring) (fun _ ↦ ⟨h4u_le, hc4u⟩) hc3u
  have hc6u : c (6 * u) = col := by
    have h := force_two_block_left hno (m₁ := 6 * t + 10) (m₂ := 2)
      (b₁ := 6 * u * (6 * t + 11)) (b₂ := 12 * u * (6 * t + 11)) (a := 6 * u) (col := 1 - col)
      (by omega) (by nlinarith) (by nlinarith) (by omega) h6u_le (by ring)
      (fun _ ↦ ⟨hb1_le, hc_b1⟩) (fun _ ↦ ⟨hbound, hc_b2⟩)
    exact h.trans (fin2_one_sub_one_sub col)
  have hc_d1 : c (6 * u * (6 * t + 10)) = 1 - col :=
    force_two_block_right hno (m₁ := 2) (m₂ := 6 * t + 10)
      (b₁ := 6 * u) (b₂ := 6 * u * (6 * t + 10)) (a := 2 * u)
      (by omega) (by omega) (by nlinarith) hd1_le (by omega) h2u_le
      (by ring) (fun _ ↦ ⟨h6u_le, hc6u⟩) hc2u
  have hc_d2 : c (12 * u * (6 * t + 10)) = 1 - col :=
    force_three_block_right hno (m₁ := 1) (m₂ := 1) (m₃ := 6 * t + 10)
      (b₁ := 4 * u) (b₂ := 6 * u) (b₃ := 12 * u * (6 * t + 10)) (a := 2 * u)
      (by omega) (by omega) (by omega) (by nlinarith) hd2_le (by omega) h2u_le (by ring)
      (fun _ ↦ ⟨h4u_le, hc4u⟩) (fun _ ↦ ⟨h6u_le, hc6u⟩) hc2u
  have hc8u : c (8 * u) = col := by
    have h := force_two_block_left hno (m₁ := 3 * t + 3) (m₂ := 3 * t + 9)
      (b₁ := 6 * u * (6 * t + 10)) (b₂ := 12 * u * (6 * t + 10)) (a := 8 * u) (col := 1 - col)
      (by omega) (by nlinarith) (by nlinarith) (by omega) h8u_le (by ring)
      (fun _ ↦ ⟨hd1_le, hc_d1⟩) (fun _ ↦ ⟨hd2_le, hc_d2⟩)
    exact h.trans (fin2_one_sub_one_sub col)
  exact ⟨hc6u, hc8u⟩

private lemma dyadic_ladder {m t : ℕ} {c : ℕ → Fin 2} {col : Fin 2}
    (hpow : 2 ^ (m - 1) = t + 2)
    (hno : NoMonoAmbient (6 * t + 12) (3 * (6 * t + 12) ^ 2) c)
    (hc2 : c 2 = col) (hc3 : c 3 = col) (hc4 : c 4 = col) :
    ∀ n : ℕ, n ≤ m →
      c (2 ^ (n + 1)) = col ∧ c (3 * 2 ^ n) = col ∧ c (2 ^ (n + 2)) = col := by
  intro n hn
  induction n with
  | zero =>
    simpa using ⟨hc2, hc3, hc4⟩
  | succ n ih =>
    have hn_le : n ≤ m := by omega
    obtain ⟨h_pow1, h_three, h_pow2⟩ := ih hn_le
    have hu_le : 2 ^ n ≤ t + 2 := by
      rw [← hpow]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hstep := dyadic_step hno (Nat.one_le_pow n 2 (by omega)) hu_le
      (by simpa [pow_succ'] using h_pow1) h_three
      (by simpa [show 4 * 2 ^ n = 2 ^ (n + 2) by ring] using h_pow2)
    refine ⟨h_pow2, ?_, ?_⟩
    · simpa [show 6 * 2 ^ n = 3 * 2 ^ (n + 1) by ring] using hstep.1
    · simpa [show 8 * 2 ^ n = 2 ^ (n + 3) by ring] using hstep.2

private lemma case1_general {t : ℕ} {c : ℕ → Fin 2}
    (hno : NoMonoAmbient (6 * t + 12) (3 * (6 * t + 12) ^ 2) c)
    (hc2 : c 2 = 0) (hc3 : c 3 = 1) : False := by
  have hk_pos : 1 ≤ 6 * t + 12 := by omega
  have h3k_le : 3 * (6 * t + 12) ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h2k_le : 2 * (6 * t + 12) ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h3k2_le : 3 * (6 * t + 12) * (6 * t + 12) ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have hc3k : c (3 * (6 * t + 12)) = 0 :=
    color_mul_eq_sub hno (a := 3) hk_pos (by omega) h3k_le hc3
  have hc2k : c (2 * (6 * t + 12)) = 1 :=
    color_mul_eq_sub hno (a := 2) hk_pos (by omega) h2k_le hc2
  have hc3k2 : c (3 * (6 * t + 12) ^ 2) = 1 := by
    have h := color_mul_eq_sub hno (a := 3 * (6 * t + 12)) hk_pos (by omega) h3k2_le hc3k
    rwa [show 3 * (6 * t + 12) * (6 * t + 12) = 3 * (6 * t + 12) ^ 2 by ring] at h
  have hc_mid : c (9 * t + 18) = 1 :=
    force_two_block_right hno (m₁ := 3 * t + 6) (m₂ := 3 * t + 6)
      (b₁ := 3 * (6 * t + 12)) (b₂ := 9 * t + 18) (a := 2)
      (by omega) (by omega) (by omega) (by nlinarith) (by omega) (by nlinarith) (by ring)
      (fun _ ↦ ⟨h3k_le, hc3k⟩) hc2
  exact false_three_block hno (m₁ := 3 * t + 5) (m₂ := 1) (m₃ := 3 * t + 6)
    (b₁ := 9 * t + 18) (b₂ := 2 * (6 * t + 12)) (b₃ := 3 * (6 * t + 12) ^ 2) (a := 3)
    (by omega) (by omega) (by omega) (by positivity) (by omega) (by nlinarith) (by ring)
    (fun _ ↦ ⟨by nlinarith, hc_mid⟩)
    (fun _ ↦ ⟨h2k_le, hc2k⟩)
    (fun _ ↦ ⟨le_rfl, hc3k2⟩) hc3

private lemma case2_general {t : ℕ} {c : ℕ → Fin 2}
    (hno : NoMonoAmbient (6 * t + 12) (3 * (6 * t + 12) ^ 2) c)
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc3 : c 3 = 0) (hc4 : c 4 = 1) : False := by
  have hk_pos : 12 ≤ 6 * t + 12 := by omega
  have h1_le : 1 ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h2_le : 2 ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h3_le : 3 ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h4_le : 4 ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have hc_a : c (3 * (6 * t + 10)) = 1 :=
    force_two_block_right hno (m₁ := 2) (m₂ := 6 * t + 10)
      (b₁ := 3) (b₂ := 3 * (6 * t + 10)) (a := 1)
      (by omega) (by omega) (by omega) (by nlinarith)
      (by omega) h1_le (by ring)
      (fun _ ↦ ⟨h3_le, hc3⟩) hc1
  have hc_b : c (6 * (6 * t + 10)) = 1 :=
    force_three_block_right hno (m₁ := 1) (m₂ := 1) (m₃ := 6 * t + 10)
      (b₁ := 2) (b₂ := 3) (b₃ := 6 * (6 * t + 10)) (a := 1)
      (by omega) (by omega) (by omega) (by omega)
      (by nlinarith) (by omega) h1_le (by ring)
      (fun _ ↦ ⟨h2_le, hc2⟩)
      (fun _ ↦ ⟨h3_le, hc3⟩) hc1
  exact false_two_block hno (m₁ := 3 * t + 3) (m₂ := 3 * t + 9)
    (b₁ := 3 * (6 * t + 10)) (b₂ := 6 * (6 * t + 10)) (a := 4)
    (by omega) (by omega) (by omega) (by omega) h4_le (by ring)
    (fun _ ↦ ⟨by nlinarith, hc_a⟩)
    (fun _ ↦ ⟨by nlinarith, hc_b⟩) hc4

private lemma case3_general {m t : ℕ} {c : ℕ → Fin 2}
    (hpow : 2 ^ (m - 1) = t + 2)
    (hno : NoMonoAmbient (6 * t + 12) (3 * (6 * t + 12) ^ 2) c)
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc3 : c 3 = 0) (hc4 : c 4 = 0) : False := by
  have hk_eq : 3 * 2 ^ m = 6 * t + 12 := by
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; simp at hpow
    have hm_succ : m = (m - 1) + 1 := by omega
    rw [hm_succ, pow_succ', hpow]; ring
  have hck_zero : c (6 * t + 12) = 0 := by
    rw [← hk_eq]
    exact (dyadic_ladder hpow hno hc2 hc3 hc4 m le_rfl).2.1
  have hck_one : c (6 * t + 12) = 1 := by
    have h := color_mul_eq_sub hno (a := 1) (by omega) (by omega) (by nlinarith) hc1
    simpa using h
  exact absurd (hck_zero.symm.trans hck_one) (by decide)

private lemma case4_general {m t : ℕ} {c : ℕ → Fin 2}
    (hm2 : 2 ≤ m) (hpow : 2 ^ (m - 1) = t + 2)
    (hno : NoMonoAmbient (6 * t + 12) (3 * (6 * t + 12) ^ 2) c)
    (hc1 : c 1 = 0) (hc2 : c 2 = 1) (hc3 : c 3 = 1) : False := by
  have hk_pos : 1 ≤ 6 * t + 12 := by omega
  have hk_le : 6 * t + 12 ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h1k_le : 1 * (6 * t + 12) ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h2k_le : 2 * (6 * t + 12) ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h3k_le : 3 * (6 * t + 12) ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h2k2_le : 2 * (6 * t + 12) * (6 * t + 12) ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have h3k2_le : 3 * (6 * t + 12) * (6 * t + 12) ≤ 3 * (6 * t + 12) ^ 2 := by nlinarith
  have hck : c (6 * t + 12) = 1 := by
    have h := color_mul_eq_sub hno (a := 1) hk_pos (by omega) h1k_le hc1
    rwa [one_mul] at h
  have hc2k : c (2 * (6 * t + 12)) = 0 :=
    color_mul_eq_sub hno (a := 2) hk_pos (by omega) h2k_le hc2
  have hc3k : c (3 * (6 * t + 12)) = 0 :=
    color_mul_eq_sub hno (a := 3) hk_pos (by omega) h3k_le hc3
  have hc2k2 : c (2 * (6 * t + 12) ^ 2) = 1 := by
    have h := color_mul_eq_sub hno (a := 2 * (6 * t + 12)) hk_pos (by omega) h2k2_le hc2k
    rwa [show 2 * (6 * t + 12) * (6 * t + 12) = 2 * (6 * t + 12) ^ 2 by ring] at h
  have hc3k2 : c (3 * (6 * t + 12) ^ 2) = 1 := by
    have h := color_mul_eq_sub hno (a := 3 * (6 * t + 12)) hk_pos (by omega) h3k2_le hc3k
    rwa [show 3 * (6 * t + 12) * (6 * t + 12) = 3 * (6 * t + 12) ^ 2 by ring] at h
  have hc4k : c (4 * (6 * t + 12)) = 0 :=
    force_two_block_right hno (m₁ := 2 * t + 4) (m₂ := 4 * t + 8)
      (b₁ := 6 * t + 12) (b₂ := 4 * (6 * t + 12)) (a := 2)
      (by omega) (by omega) (by omega) (by nlinarith)
      (by omega) (by nlinarith) (by ring)
      (fun _ ↦ ⟨hk_le, hck⟩) hc2
  have hc4 : c 4 = 1 :=
    color_of_mul_eq_sub hno (a := 4) hk_pos (by omega) (by nlinarith) hc4k
  have hlad := dyadic_ladder hpow hno hc2 hc3 hc4
  have hc_k6 : c (t + 2) = 1 := by
    rw [← hpow]
    have h := (hlad (m - 2) (by omega)).1
    simpa [show (m - 2) + 1 = m - 1 by omega] using h
  have hc_k3 : c (2 * t + 4) = 1 := by
    have heq : 2 ^ m = 2 * t + 4 := by
      have hm_s : m = (m - 1) + 1 := by omega
      rw [hm_s, pow_succ', hpow]; ring
    rw [← heq]
    have h := (hlad (m - 1) (by omega)).1
    simpa [show (m - 1) + 1 = m by omega] using h
  have hc_k2 : c (3 * t + 6) = 1 := by
    have heq : 3 * 2 ^ (m - 1) = 3 * t + 6 := by rw [hpow]; ring
    rw [← heq]
    exact (hlad (m - 1) (by omega)).2.1
  have hc_2k3 : c (4 * t + 8) = 1 := by
    have heq : 2 ^ (m + 1) = 4 * t + 8 := by
      have hm_s : m + 1 = (m - 1) + 2 := by omega
      rw [hm_s, pow_add, hpow]; ring
    rw [← heq]
    exact (hlad m le_rfl).1
  have hc_4k3 : c (8 * t + 16) = 1 := by
    have heq : 2 ^ (m + 2) = 8 * t + 16 := by
      have hm_s : m + 2 = (m - 1) + 3 := by omega
      rw [hm_s, pow_add, hpow]; ring
    rw [← heq]
    exact (hlad m le_rfl).2.2
  have hc_kk3 : c ((6 * t + 12) * (6 * t + 9)) = 0 :=
    force_three_block_right hno (m₁ := 1) (m₂ := 2) (m₃ := 6 * t + 9)
      (b₁ := 3 * t + 6) (b₂ := 4 * t + 8) (b₃ := (6 * t + 12) * (6 * t + 9)) (a := t + 2)
      (by omega) (by omega) (by omega) (by nlinarith)
      (by nlinarith) (by omega) (by nlinarith) (by ring)
      (fun _ ↦ ⟨by nlinarith, hc_k2⟩)
      (fun _ ↦ ⟨by nlinarith, hc_2k3⟩) hc_k6
  have hc_2kk3 : c (2 * (6 * t + 12) * (6 * t + 9)) = 0 :=
    force_three_block_right hno (m₁ := 1) (m₂ := 2) (m₃ := 6 * t + 9)
      (b₁ := 6 * t + 12) (b₂ := 8 * t + 16) (b₃ := 2 * (6 * t + 12) * (6 * t + 9))
      (a := 2 * t + 4)
      (by omega) (by omega) (by omega) (by nlinarith)
      (by nlinarith) (by omega) (by nlinarith) (by ring)
      (fun _ ↦ ⟨hk_le, hck⟩)
      (fun _ ↦ ⟨by nlinarith, hc_4k3⟩) hc_k3
  have hc_3k2 : c (9 * t + 18) = 1 :=
    force_two_block_left hno (m₁ := 2 * t) (m₂ := 4 * t + 12)
      (b₁ := (6 * t + 12) * (6 * t + 9)) (b₂ := 2 * (6 * t + 12) * (6 * t + 9))
      (a := 9 * t + 18) (col := 0)
      (by omega) (by nlinarith) (by nlinarith)
      (by omega) (by nlinarith) (by ring)
      (fun _ ↦ ⟨by nlinarith, hc_kk3⟩)
      (fun _ ↦ ⟨by nlinarith, hc_2kk3⟩)
  exact false_three_block hno (m₁ := 1) (m₂ := 2) (m₃ := 6 * t + 9)
    (b₁ := 9 * t + 18) (b₂ := 2 * (6 * t + 12) ^ 2) (b₃ := 3 * (6 * t + 12) ^ 2) (a := 6 * t + 12)
    (by omega) (by omega) (by positivity) (by positivity)
    (by omega) (by nlinarith) (by ring)
    (fun _ ↦ ⟨by nlinarith, hc_3k2⟩)
    (fun _ ↦ ⟨by nlinarith, hc2k2⟩)
    (fun _ ↦ ⟨le_rfl, hc3k2⟩) hck

/-- Every 2-coloring of `{1, ..., 3 * (3 * 2^m)²}` admits a monochromatic `(3 * 2^m)`-term
unit-fraction solution for all `1 ≤ m`. -/
theorem isRecipRadoRamsey_two_three_mul_two_pow {m : ℕ} (hm : 1 ≤ m) :
    Nat.IsRecipRadoRamsey 2 (3 * 2 ^ m) (3 * (3 * 2 ^ m) ^ 2) := by
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · simpa using isRecipRadoRamsey_two_six
  · have hm2 : 2 ≤ m := hm_gt
    have hq_ge2 : 2 ≤ 2 ^ (m - 1) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ m - 1)
      simpa using this
    let t : ℕ := 2 ^ (m - 1) - 2
    have hpow : 2 ^ (m - 1) = t + 2 := by omega
    have hk_eq : 3 * 2 ^ m = 6 * t + 12 := by
      have hm_s : m = (m - 1) + 1 := by omega
      rw [hm_s, pow_succ', hpow]; ring
    rw [hk_eq, Nat.isRecipRadoRamsey_iff_ambient (by decide)]
    refine ⟨by nlinarith, fun c ↦ ?_⟩
    by_contra hno
    change NoMonoAmbient (6 * t + 12) (3 * (6 * t + 12) ^ 2) c at hno
    by_cases h23 : c 2 ≠ c 3
    · rcases fin2_cases (c 2) with hc2 | hc2
      · exact case1_general hno hc2 (fin2_ne_zero (by rw [← hc2]; exact h23.symm))
      · have hc3 : c 3 = 0 := fin2_ne_one (by rw [← hc2]; exact h23.symm)
        exact case1_general (noMonoAmbient_swap hno) (by simp [hc2]) (by simp [hc3])
    · rw [not_ne_iff] at h23
      by_cases h12 : c 1 ≠ c 2
      · rcases fin2_cases (c 1) with hc1 | hc1
        · exact case4_general hm2 hpow hno hc1 (fin2_ne_zero (by rw [← hc1]; exact h12.symm))
            (h23.symm.trans (fin2_ne_zero (by rw [← hc1]; exact h12.symm)))
        · have hc2 : c 2 = 0 := fin2_ne_one (by rw [← hc1]; exact h12.symm)
          exact case4_general hm2 hpow (noMonoAmbient_swap hno) (by simp [hc1]) (by simp [hc2])
            (by simp [← h23, hc2])
      · rw [not_ne_iff] at h12
        have hwlog : ∀ c' : ℕ → Fin 2,
            NoMonoAmbient (6 * t + 12) (3 * (6 * t + 12) ^ 2) c' →
              c' 1 = 0 → c' 2 = 0 → c' 3 = 0 → False := fun c' hno' h1 h2 h3 ↦ by
          rcases fin2_cases (c' 4) with h4 | h4
          · exact case3_general hpow hno' h1 h2 h3 h4
          · exact case2_general hno' h1 h2 h3 h4
        rcases fin2_cases (c 1) with hc1 | hc1
        · exact hwlog c hno hc1 (h12.symm.trans hc1) (h23.symm.trans (h12.symm.trans hc1))
        · exact hwlog (Equiv.swap (0 : Fin 2) 1 ∘ c) (noMonoAmbient_swap hno)
            (by simp [hc1]) (by simp [← h12, hc1]) (by simp [← h23, ← h12, hc1])

/-- Exact 2-color reciprocal Rado number for the family `3 * 2^m`:
`f₂(3 * 2^m) = 3 * (3 * 2^m)²` for all `1 ≤ m`. -/
theorem recipRado_two_three_mul_two_pow {m : ℕ} (hm : 1 ≤ m) :
    Nat.recipRado 2 (3 * 2 ^ m) = 3 * (3 * 2 ^ m) ^ 2 := by
  have hk3 : 3 ≤ 3 * 2 ^ m := by
    have := Nat.one_le_pow m 2 (by omega); omega
  apply le_antisymm
  · exact (Nat.recipRado_le_iff (by omega)).mpr (isRecipRadoRamsey_two_three_mul_two_pow hm)
  · simpa using two_pow_sub_one_mul_pow_le_recipRado (r := 2) (k := 3 * 2 ^ m) (by decide) hk3

/-- Parameterized formulation of the exact evaluation: if `k = 3 * 2^m` for `1 ≤ m`, then
`f₂(k) = 3 * k²`. -/
theorem recipRado_two_eq_three_mul_sq_of_three_mul_two_pow {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = 3 * 2 ^ m) : Nat.recipRado 2 k = 3 * k ^ 2 := by
  subst hk
  exact recipRado_two_three_mul_two_pow hm

/-- Combined 2-color reciprocal Rado theorem: `f₂(k) = 3k²` when `k = 3 * 2^m` (`1 ≤ m`), and
`3k² + 1 ≤ f₂(k)` when `k` is an odd prime power. -/
theorem recipRado_two_combined :
    (∀ k m : ℕ, 1 ≤ m → k = 3 * 2 ^ m → Nat.recipRado 2 k = 3 * k ^ 2) ∧
      (∀ k : ℕ, IsOddPrimePower k → 3 * k ^ 2 + 1 ≤ Nat.recipRado 2 k) :=
  ⟨fun _ _ hm hk ↦ recipRado_two_eq_three_mul_sq_of_three_mul_two_pow hm hk,
   fun _ hk ↦ three_mul_sq_add_one_le_recipRado_two_of_isOddPrimePower hk⟩

/-- Every integer of the form `3 * 2^m` (`1 ≤ m`) is composite with distinct prime factors `2` and
`3`, and therefore is not an odd prime power. -/
theorem not_isOddPrimePower_three_mul_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsOddPrimePower (3 * 2 ^ m) := by
  rw [isOddPrimePower_iff]
  rintro ⟨p, n, hp, hodd, _, heq⟩
  have h2_dvd_lhs : 2 ∣ 3 * 2 ^ m :=
    dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 3
  have h2_dvd_p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (heq ▸ h2_dvd_lhs)
  rcases (Nat.dvd_prime hp).mp h2_dvd_p with h1 | h2
  · omega
  · subst h2
    exact absurd hodd (by decide)

/-- Odd prime powers never attain the `3k²` lower bound: if `IsOddPrimePower k`, then
`f₂(k) ≠ 3 * k²`. -/
theorem recipRado_two_ne_three_mul_sq_of_isOddPrimePower {k : ℕ} (hk : IsOddPrimePower k) :
    Nat.recipRado 2 k ≠ 3 * k ^ 2 := by
  have h := three_mul_sq_add_one_le_recipRado_two_of_isOddPrimePower hk
  omega

end GeneralExactFamily

end Papers.arxiv_2607_04373

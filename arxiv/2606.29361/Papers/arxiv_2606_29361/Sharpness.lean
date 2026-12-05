module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "A sharp 5/8 bound for an
   Erdős–Sós pairwise-sums problem", arXiv:2606.29361, https://arxiv.org/abs/2606.29361.
   Original paper copyright (c) 2026 Ricky Cipollini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2606_29361.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sharpness of the 5/8 Bound

This module formalizes the lower-bound construction `A = [M, 2M] ∪ [4M, 8M]` on `[1, 8M]` from
Ricky Cipollini's proof of the `5/8` bound for Erdős Problem 865 (`arXiv:2606.29361`), together
with the resulting general `N` lower bound `f₃(N) ≥ (5 / 8) N - 4` and the optimality of the
constant `5 / 8`, formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29361.sharpnessExample`: the finite set `[M, 2M] ∪ [4M, 8M]`.
* `Papers.arxiv_2606_29361.sharpnessExample_subset_Icc`: containment in `[1, 8M]` for `1 ≤ M`.
* `Papers.arxiv_2606_29361.card_sharpnessExample` and
  `Papers.arxiv_2606_29361.card_sharpnessExample_real`: exact size `5M + 2 = (5 / 8)(8M) + 2`.
* `Papers.arxiv_2606_29361.isTripleFree_sharpnessExample`: triple-freeness via the pigeonhole
  argument on lower and upper intervals.
* `Papers.arxiv_2606_29361.pairwiseSumThreshold_eight_mul_ge` and
  `Papers.arxiv_2606_29361.pairwiseSumThreshold_ge_five_eighths_sub`: lower bounds on `f₃(8M)`
  and general `f₃(N)`.
* `Papers.arxiv_2606_29361.not_exists_lt_five_eighths_bound`: optimality of the leading constant
  `5 / 8`.
* `Papers.arxiv_2606_29361.sharpnessExample_one`: agreement at `M = 1` with the `7`-element
  benchmark set `{1, 2, 4, 5, 6, 7, 8}` from `Defs.lean`.

## Source correspondence

* Abstract and Section 1 (`Erdos865.tex`, lines 34–76): the `f₃(N) ≥ (5 / 8) N - O(1)` lower bound
  and optimality of `5 / 8` via `[N / 8, N / 4] ∪ [N / 2, N]` are captured by
  `pairwiseSumThreshold_ge_five_eighths_sub` and `not_exists_lt_five_eighths_bound`.
* Section 5 (`Erdos865.tex`, lines 418–430): `sharpnessExample`, `card_sharpnessExample`,
  `card_sharpnessExample_real`, `isTripleFree_sharpnessExample`, and
  `pairwiseSumThreshold_eight_mul_ge`.
* Section 5 (`Erdos865.tex`, lines 431–435): Stijn Cambie's conjectural exact formula for
  `f₃(N) - 1` outside `{1, 2, 13, 14, 21}` is an unproved open remark and is not formalized.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29361

/-! ### Section 5: The sharpness construction `[M, 2M] ∪ [4M, 8M]` -/

/-- The sharpness construction `[M, 2M] ∪ [4M, 8M]` on `[1, 8M]`. -/
def sharpnessExample (M : ℕ) : Finset ℕ :=
  Finset.Icc M (2 * M) ∪ Finset.Icc (4 * M) (8 * M)

theorem sharpnessExample_def (M : ℕ) :
    sharpnessExample M = Finset.Icc M (2 * M) ∪ Finset.Icc (4 * M) (8 * M) := by
  rfl

@[simp, grind =]
theorem mem_sharpnessExample {M x : ℕ} :
    x ∈ sharpnessExample M ↔ (M ≤ x ∧ x ≤ 2 * M) ∨ (4 * M ≤ x ∧ x ≤ 8 * M) := by
  simp only [sharpnessExample_def, Finset.mem_union, Finset.mem_Icc]

/-- At `M = 0`, the sharpness construction degenerates to `{0}`. -/
@[simp]
theorem sharpnessExample_zero : sharpnessExample 0 = {0} := by
  ext x
  simp only [mem_sharpnessExample, Finset.mem_singleton]
  omega

/-- The sharpness construction is nonempty for every `M : ℕ`. -/
theorem sharpnessExample_nonempty (M : ℕ) : (sharpnessExample M).Nonempty := by
  refine ⟨M, ?_⟩
  rw [mem_sharpnessExample]
  left
  omega

/-- For `1 ≤ M`, the lower block `[M, 2M]` and the upper block `[4M, 8M]` are disjoint. -/
theorem disjoint_sharpnessExample_blocks {M : ℕ} (hM : 1 ≤ M) :
    Disjoint (Finset.Icc M (2 * M)) (Finset.Icc (4 * M) (8 * M)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_Icc] at hx₁ hx₂
  omega

/-- For `1 ≤ M`, the sharpness construction lies inside `[1, 8M]`. -/
theorem sharpnessExample_subset_Icc {M : ℕ} (hM : 1 ≤ M) :
    sharpnessExample M ⊆ Finset.Icc 1 (8 * M) := by
  intro x hx
  rw [mem_sharpnessExample] at hx
  rw [Finset.mem_Icc]
  omega

/-- For `1 ≤ M`, the sharpness construction has cardinality `5 * M + 2`. -/
theorem card_sharpnessExample {M : ℕ} (hM : 1 ≤ M) :
    (sharpnessExample M).card = 5 * M + 2 := by
  rw [sharpnessExample_def, Finset.card_union_of_disjoint (disjoint_sharpnessExample_blocks hM)]
  rw [Nat.card_Icc, Nat.card_Icc]
  omega

/-- Real-valued form of the cardinality identity `|[M, 2M] ∪ [4M, 8M]| = (5 / 8) * (8M) + 2`. -/
theorem card_sharpnessExample_real {M : ℕ} (hM : 1 ≤ M) :
    ((sharpnessExample M).card : ℝ) = (5 / 8 : ℝ) * ((8 * M : ℕ) : ℝ) + 2 := by
  rw [card_sharpnessExample hM]
  push_cast
  ring

/-! ### Triple-freeness of `[M, 2M] ∪ [4M, 8M]` -/

/-- The sum of two distinct elements from `[M, 2M]` lies strictly between `2M` and `4M`, hence
outside `[M, 2M] ∪ [4M, 8M]`. -/
theorem add_notMem_sharpnessExample_of_lower {M x y : ℕ}
    (hx : M ≤ x ∧ x ≤ 2 * M) (hy : M ≤ y ∧ y ≤ 2 * M) (hxy : x ≠ y) :
    x + y ∉ sharpnessExample M := by
  have hbetween : 2 * M < x + y ∧ x + y < 4 * M := by omega
  rw [mem_sharpnessExample]
  omega

/-- The sum of two distinct elements from `[4M, 8M]` exceeds `8M`, hence lies outside
`[M, 2M] ∪ [4M, 8M]`. -/
theorem add_notMem_sharpnessExample_of_upper {M x y : ℕ}
    (hx : 4 * M ≤ x) (hy : 4 * M ≤ y) (hxy : x ≠ y) :
    x + y ∉ sharpnessExample M := by
  have hgt : 8 * M < x + y := by omega
  rw [mem_sharpnessExample]
  omega

/-- For every `M : ℕ`, the set `[M, 2M] ∪ [4M, 8M]` contains no pairwise-sum triple. -/
theorem isTripleFree_sharpnessExample (M : ℕ) : IsTripleFree (sharpnessExample M) := by
  rw [isTripleFree_iff]
  intro a ha b hb c hc hab hac hbc habA hacA hbcA
  rw [mem_sharpnessExample] at ha hb hc
  rcases ha with haL | haU <;> rcases hb with hbL | hbU <;> rcases hc with hcL | hcU
  · exact add_notMem_sharpnessExample_of_lower haL hbL hab habA
  · exact add_notMem_sharpnessExample_of_lower haL hbL hab habA
  · exact add_notMem_sharpnessExample_of_lower haL hcL hac hacA
  · exact add_notMem_sharpnessExample_of_upper hbU.1 hcU.1 hbc hbcA
  · exact add_notMem_sharpnessExample_of_lower hbL hcL hbc hbcA
  · exact add_notMem_sharpnessExample_of_upper haU.1 hcU.1 hac hacA
  · exact add_notMem_sharpnessExample_of_upper haU.1 hbU.1 hab habA
  · exact add_notMem_sharpnessExample_of_upper haU.1 hbU.1 hab habA

/-! ### Extremal threshold lower bounds and optimality of `5 / 8` -/

/-- The extremal threshold `f₃(N)` is monotone nondecreasing in `N`. -/
theorem pairwiseSumThreshold_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    pairwiseSumThreshold N₁ ≤ pairwiseSumThreshold N₂ := by
  rw [pairwiseSumThreshold_le_iff]
  intro A hA hk
  exact hasPairwiseSumTriple_of_pairwiseSumThreshold_le
    (hA.trans (Finset.Icc_subset_Icc_right h)) hk

/-- For `1 ≤ M`, the extremal threshold at `8M` satisfies `f₃(8M) ≥ 5M + 3`. -/
theorem pairwiseSumThreshold_eight_mul_ge {M : ℕ} (hM : 1 ≤ M) :
    5 * M + 3 ≤ pairwiseSumThreshold (8 * M) := by
  have hle := card_add_one_le_pairwiseSumThreshold_of_isTripleFree
    (sharpnessExample_subset_Icc hM) (isTripleFree_sharpnessExample M)
  rw [card_sharpnessExample hM] at hle
  omega

/-- Real-valued form of the threshold lower bound `f₃(8M) ≥ (5 / 8) * (8M) + 3`. -/
theorem pairwiseSumThreshold_eight_mul_ge_real {M : ℕ} (hM : 1 ≤ M) :
    (5 / 8 : ℝ) * ((8 * M : ℕ) : ℝ) + 3 ≤ (pairwiseSumThreshold (8 * M) : ℝ) := by
  have hle : ((5 * M + 3 : ℕ) : ℝ) ≤ (pairwiseSumThreshold (8 * M) : ℝ) :=
    Nat.cast_le.mpr (pairwiseSumThreshold_eight_mul_ge hM)
  push_cast at hle
  push_cast
  linarith

/-- General `N` lower bound: for every `N : ℕ`, `f₃(N) ≥ (5 / 8) * N - 4`. -/
theorem pairwiseSumThreshold_ge_five_eighths_sub (N : ℕ) :
    (5 / 8 : ℝ) * (N : ℝ) - 4 ≤ (pairwiseSumThreshold N : ℝ) := by
  by_cases hN : N < 8
  · have hN_real : (N : ℝ) < 8 := by exact_mod_cast hN
    have h1 : (1 : ℝ) ≤ (pairwiseSumThreshold N : ℝ) := by
      exact_mod_cast one_le_pairwiseSumThreshold N
    linarith
  · have hge8 : 8 ≤ N := Nat.le_of_not_lt hN
    let M : ℕ := N / 8
    have hM : 1 ≤ M := by
      dsimp [M]
      omega
    have h8M_le : 8 * M ≤ N := by
      dsimp [M]
      omega
    have hN_le : N ≤ 8 * M + 7 := by
      dsimp [M]
      omega
    have hthresh : 5 * M + 3 ≤ pairwiseSumThreshold N :=
      (pairwiseSumThreshold_eight_mul_ge hM).trans (pairwiseSumThreshold_mono h8M_le)
    have hthresh_real : ((5 * M + 3 : ℕ) : ℝ) ≤ (pairwiseSumThreshold N : ℝ) :=
      Nat.cast_le.mpr hthresh
    have hN_real : (N : ℝ) ≤ ((8 * M + 7 : ℕ) : ℝ) := Nat.cast_le.mpr hN_le
    push_cast at hthresh_real hN_real
    linarith

/-- Explicit `O(1)` existential lower bound `(5 / 8) * N - C ≤ f₃(N)` for all `N : ℕ`. -/
theorem exists_const_pairwiseSumThreshold_ge_five_eighths :
    ∃ C : ℝ, ∀ N : ℕ, (5 / 8 : ℝ) * (N : ℝ) - C ≤ (pairwiseSumThreshold N : ℝ) :=
  ⟨4, pairwiseSumThreshold_ge_five_eighths_sub⟩

/-- Optimality of `5 / 8`: for every `c < 5 / 8` and every `C : ℝ`, there exist `N : ℕ` and a
triple-free subset `A ⊆ [1, N]` with `c * N + C < |A|`. -/
theorem not_exists_lt_five_eighths_bound :
    ∀ c : ℝ, c < 5 / 8 → ∀ C : ℝ, ∃ N : ℕ, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsTripleFree A ∧ c * (N : ℝ) + C < (A.card : ℝ) := by
  intro c hc C
  have hpos : 0 < 5 - 8 * c := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((C - 2) / (5 - 8 * c))
  let M : ℕ := k + 1
  have hM : 1 ≤ M := Nat.succ_pos k
  have hkM : (C - 2) / (5 - 8 * c) < (M : ℝ) := by
    have hk_lt : (k : ℝ) < (M : ℝ) := by
      exact_mod_cast Nat.lt_succ_self k
    exact hk.trans hk_lt
  have hmul : C - 2 < (M : ℝ) * (5 - 8 * c) := (div_lt_iff₀ hpos).mp hkM
  refine ⟨8 * M, sharpnessExample M, sharpnessExample_subset_Icc hM,
    isTripleFree_sharpnessExample M, ?_⟩
  rw [card_sharpnessExample_real hM]
  push_cast
  linarith

/-- Threshold form of optimality of `5 / 8`: for every `c < 5 / 8` and every `C : ℝ`, there exists
`N : ℕ` with `c * N + C < f₃(N)`. -/
theorem not_exists_lt_five_eighths_threshold_bound :
    ∀ c : ℝ, c < 5 / 8 → ∀ C : ℝ, ∃ N : ℕ,
      c * (N : ℝ) + C < (pairwiseSumThreshold N : ℝ) := by
  intro c hc C
  obtain ⟨N, A, hA, hTF, hcard⟩ := not_exists_lt_five_eighths_bound c hc C
  have hlt : (A.card : ℝ) < (pairwiseSumThreshold N : ℝ) := by
    exact_mod_cast card_lt_pairwiseSumThreshold_of_isTripleFree hA hTF
  exact ⟨N, hcard.trans hlt⟩

/-! ### Sanity check at `M = 1` (`N = 8`) -/

/-- At `M = 1`, the sharpness example equals the `7`-element benchmark set `{1, 2, 4, 5, 6, 7, 8}`
from `Defs.lean`. -/
theorem sharpnessExample_one :
    sharpnessExample 1 = ({1, 2, 4, 5, 6, 7, 8} : Finset ℕ) := by
  ext x
  simp only [mem_sharpnessExample, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The `M = 1` sharpness example has cardinality `7`. -/
theorem card_sharpnessExample_one : (sharpnessExample 1).card = 7 := by
  simpa using card_sharpnessExample (M := 1) le_rfl

/-- `f₃(8) ≥ 8`, matching the `7`-element triple-free witness in `[1, 8]`. -/
theorem eight_le_pairwiseSumThreshold_eight : 8 ≤ pairwiseSumThreshold 8 := by
  simpa using pairwiseSumThreshold_eight_mul_ge (M := 1) le_rfl

/-- Triple-freeness of `{1, 2, 4, 5, 6, 7, 8}` deduced from `isTripleFree_sharpnessExample 1`. -/
theorem isTripleFree_benchmark_eight_of_sharpness :
    IsTripleFree ({1, 2, 4, 5, 6, 7, 8} : Finset ℕ) := by
  rw [← sharpnessExample_one]
  exact isTripleFree_sharpnessExample 1

end Papers.arxiv_2606_29361

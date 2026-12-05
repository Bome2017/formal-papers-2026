module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import Papers.arxiv_2604_10771.RegularSymmetricTwoDim

public import Mathlib.Basic.Real.Sign
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Identities and Index Equivalences for Even-Dimensional Regular Symmetric Spaces

This module provides the combinatorial constants `evenCombConst` (`C_n`) and `rhoN` (`ρ_n(a)`),
exact signed-sum identities over `Fin n → ℤˣ` and `Equiv.Perm (Fin n)` for even `n ≥ 4`, the
balanced-sign rigidity lemma forcing constant coefficients under orthogonal sign vanishing, and
the isometric coordinate-permutation transport `piLpOneEquivOfEquiv` between finite `ℓ_1` spaces.

## Main declarations

- `Papers.arxiv_2604_10771.evenCombConst`: combinatorial constant
  `C_n = ∑ l ∈ Finset.range (n / 2), n.choose l * (n - 2 * l)`.
- `Papers.arxiv_2604_10771.rhoN`: projection-constant formula
  `ρ_n(a) = (2 ^ (n - 1) / (C_n + n * a) + a / (2 ^ (n - 1) + a))⁻¹`.
- `Papers.arxiv_2604_10771.piLpOneEquivOfEquiv`: linear isometric equivalence between finite
  `ℓ_1` spaces induced by a bijection of index sets.
- `Papers.arxiv_2604_10771.EvenDimIdx`, `Papers.arxiv_2604_10771.card_evenDimIdx`,
  `Papers.arxiv_2604_10771.evenDimEquiv`: raw index type
  `Bool × (Equiv.Perm (Fin n) × (Fin n → ℤˣ))` of cardinality `2 * n.factorial * 2 ^ n`.

## Source correspondence

Corresponds to `main.tex`:
- Combinatorial parameters `C_n` and `ρ_n(a)` (`\label{eq:rho-na}`, `lines 758–772`):
  `evenCombConst`, `rhoN`, `evenCombConst_pos`, `rhoN_pos`, `rhoN_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Function Module
open scoped BigOperators ENNReal NNReal

/-! ### Combinatorial constants and signed-sum identities -/

section Combinatorics

/-- Combinatorial constant `C_n = ∑_{l=0}^{n/2 - 1} \binom{n}{l} (n - 2l)`. -/
def evenCombConst (n : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (n / 2), n.choose l * (n - 2 * l)

/-- Definitional unfolding of `evenCombConst`. -/
theorem evenCombConst_def (n : ℕ) :
    evenCombConst n = ∑ l ∈ Finset.range (n / 2), n.choose l * (n - 2 * l) :=
  (rfl)

/-- Relative projection constant function `ρ_n(a)`. -/
noncomputable def rhoN (n : ℕ) (a : ℝ) : ℝ :=
  ((2 : ℝ) ^ (n - 1) / ((evenCombConst n : ℝ) + (n : ℝ) * a) +
    a / ((2 : ℝ) ^ (n - 1) + a))⁻¹

/-- Definitional unfolding of `rhoN`. -/
theorem rhoN_def (n : ℕ) (a : ℝ) :
    rhoN n a =
      ((2 : ℝ) ^ (n - 1) / ((evenCombConst n : ℝ) + (n : ℝ) * a) +
        a / ((2 : ℝ) ^ (n - 1) + a))⁻¹ :=
  (rfl)

/-- For every `n ≥ 4`, `evenCombConst n` is strictly positive. -/
theorem evenCombConst_pos {n : ℕ} (hn4 : 4 ≤ n) : 0 < evenCombConst n := by
  have hmem : 0 ∈ Finset.range (n / 2) := Finset.mem_range.mpr (by omega)
  have hle : n.choose 0 * (n - 2 * 0) ≤ evenCombConst n :=
    Finset.single_le_sum (f := fun l ↦ n.choose l * (n - 2 * l)) (fun l _ ↦ Nat.zero_le _) hmem
  simp only [Nat.choose_zero_right, mul_zero, Nat.sub_zero, one_mul] at hle
  omega

/-- For every `n ≥ 4` and `a ≥ 0`, `rhoN n a > 0`. -/
theorem rhoN_pos {n : ℕ} (hn4 : 4 ≤ n) {a : ℝ} (ha : 0 ≤ a) : 0 < rhoN n a := by
  have hC : (0 : ℝ) < (evenCombConst n : ℝ) := Nat.cast_pos.mpr (evenCombConst_pos hn4)
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hterm1 : 0 < (2 : ℝ) ^ (n - 1) / ((evenCombConst n : ℝ) + (n : ℝ) * a) := by positivity
  have hterm2 : 0 ≤ a / ((2 : ℝ) ^ (n - 1) + a) := by positivity
  dsimp only [rhoN]
  exact inv_pos.mpr (by linarith)

/-- At `a = 0`, `rhoN n 0 = evenCombConst n / 2 ^ (n - 1)`. -/
theorem rhoN_zero (n : ℕ) :
    rhoN n 0 = (evenCombConst n : ℝ) / (2 : ℝ) ^ (n - 1) := by
  simp [rhoN, inv_div]

private def unitsIntEquivBool : ℤˣ ≃ Bool where
  toFun u := decide (u = 1)
  invFun b := if b then 1 else -1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  right_inv b := by
    cases b <;> rfl

/-- Cardinality of the two-element sign unit group `ℤˣ`. -/
theorem card_units_int : Fintype.card ℤˣ = 2 := by
  rw [Fintype.card_congr unitsIntEquivBool, Fintype.card_bool]

/-- Number of permutations `π : Equiv.Perm (Fin n)` sending `0` to `k`. -/
theorem card_perm_apply_zero {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π ⟨0, hn⟩ = k).card = (n - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  let S0 : Finset (Equiv.Perm (Fin (m + 1))) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦ π 0 = 0
  let Sk : Finset (Equiv.Perm (Fin (m + 1))) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦ π 0 = k
  have hcard_eq : Sk.card = S0.card := by
    refine Finset.card_bij (fun π _ ↦ Equiv.swap 0 k * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      simp [S0, Equiv.Perm.mul_apply, hπ]
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro σ hσ
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨Equiv.swap 0 k * σ, ?_, ?_⟩
      · simp [Sk, Equiv.Perm.mul_apply, hσ]
      · simp [← mul_assoc]
  change Sk.card = m.factorial
  rw [hcard_eq]
  have hcard_S0 : S0.card = Fintype.card (Equiv.Perm (Fin m)) := by
    refine Finset.card_bij (fun π hπ ↦
        (Equiv.Perm.decomposeFin π).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro π₁ hπ₁ π₂ hπ₂ heq
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
      have hf1 : (Equiv.Perm.decomposeFin π₁).1 = π₁ 0 := by simp [Equiv.Perm.decomposeFin]
      have hf2 : (Equiv.Perm.decomposeFin π₂).1 = π₂ 0 := by simp [Equiv.Perm.decomposeFin]
      have hp : Equiv.Perm.decomposeFin π₁ = Equiv.Perm.decomposeFin π₂ :=
        Prod.ext (hf1.trans (hπ₁.trans (hπ₂.symm.trans hf2.symm))) heq
      exact Equiv.Perm.decomposeFin.injective hp
    · intro e _
      refine ⟨Equiv.Perm.decomposeFin.symm (0, e), ?_, ?_⟩
      · simp [S0, Equiv.Perm.decomposeFin_symm_apply_zero]
      · simp
  rw [hcard_S0, Fintype.card_perm, Fintype.card_fin]

/-- Orthogonality of Rademacher coordinates over `Fin n → ℤˣ`. -/
theorem sum_units_int_mul {n : ℕ} (k m : Fin n) :
    ∑ ε : Fin n → ℤˣ, (ε k : ℝ) * (ε m : ℝ) = if k = m then (2 : ℝ) ^ n else 0 := by
  by_cases hkm : k = m
  · subst hkm
    have h1 : ∀ ε : Fin n → ℤˣ, (ε k : ℝ) * (ε k : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
    simp [h1]
  · simp only [hkm, ↓reduceIte]
    let flip : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε k (-ε k)
        invFun := fun ε ↦ Function.update ε k (-ε k)
        left_inv := fun ε ↦ by
          ext j
          by_cases hj : j = k
          · subst hj; simp
          · simp [hj]
        right_inv := fun ε ↦ by
          ext j
          by_cases hj : j = k
          · subst hj; simp
          · simp [hj] }
    have hinv : ∑ ε : Fin n → ℤˣ, (flip ε k : ℝ) * (flip ε m : ℝ) =
        ∑ ε : Fin n → ℤˣ, (ε k : ℝ) * (ε m : ℝ) :=
      flip.sum_comp (fun ε : Fin n → ℤˣ ↦ (ε k : ℝ) * (ε m : ℝ))
    have hneg : ∑ ε : Fin n → ℤˣ, (flip ε k : ℝ) * (flip ε m : ℝ) =
        -(∑ ε : Fin n → ℤˣ, (ε k : ℝ) * (ε m : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      simp [flip, Ne.symm hkm]
    linarith

/-- Total Rademacher `ℓ_1` sum `∑_ε |∑_k ε_k| = 2 * evenCombConst n` for even `n`. -/
theorem sum_abs_units_int_sum {n : ℕ} (hn : Even n) :
    ∑ ε : Fin n → ℤˣ, |∑ k : Fin n, (ε k : ℝ)| = 2 * (evenCombConst n : ℝ) := by
  let negSet : (Fin n → ℤˣ) ≃ Finset (Fin n) :=
    { toFun := fun ε ↦ Finset.univ.filter fun k : Fin n ↦ ε k = -1
      invFun := fun s k ↦ if k ∈ s then -1 else 1
      left_inv := fun ε ↦ by
        ext k
        rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
      right_inv := fun s ↦ by
        ext k
        by_cases hk : k ∈ s <;> simp [hk] }
  have hval : ∀ s : Finset (Fin n),
      ∑ k : Fin n, ((negSet.symm s k : ℤˣ) : ℝ) = (n : ℝ) - 2 * (s.card : ℝ) := by
    intro s
    have hsplit : ∑ k : Fin n, ((negSet.symm s k : ℤˣ) : ℝ) =
        (∑ k ∈ s, (-1 : ℝ)) + ∑ k ∈ Finset.univ \ s, (1 : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ s), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [negSet, hk]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hnot : k ∉ s := (Finset.mem_sdiff.mp hk).2
        simp [negSet, hnot]
    rw [hsplit]
    have hcard_diff : (Finset.univ \ s).card = n - s.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ s),
        Finset.card_univ, Fintype.card_fin]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, hcard_diff]
    have hle : s.card ≤ n := by
      simpa using Finset.card_le_univ s
    rw [Nat.cast_sub hle]
    ring
  rw [← negSet.symm.sum_comp]
  have hpow : ∑ s : Finset (Fin n), |∑ k : Fin n, ((negSet.symm s k : ℤˣ) : ℝ)| =
      ∑ l ∈ Finset.range (n + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard l, |(n : ℝ) - 2 * (l : ℝ)| := by
    have huniv : (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.range (n + 1)).biUnion (fun l ↦ Finset.univ.powersetCard l) := by
      ext s
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
    have hdisj_pow : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint
        (fun l ↦ (Finset.univ : Finset (Fin n)).powersetCard l) := by
      intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s hs1 hs2
      exact hne ((Finset.mem_powersetCard.mp hs1).2.symm.trans (Finset.mem_powersetCard.mp hs2).2)
    rw [huniv, Finset.sum_biUnion hdisj_pow]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hval s, (Finset.mem_powersetCard.mp hs).2]
  rw [hpow]
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  obtain ⟨m, rfl⟩ := hn
  have hhalf : (m + m) / 2 = m := by omega
  have hsplit_range : ∑ l ∈ Finset.range (m + m + 1),
      ((m + m).choose l : ℝ) * |((m + m : ℕ) : ℝ) - 2 * (l : ℝ)| =
      (∑ l ∈ Finset.range m, ((m + m).choose l : ℝ) * (((m + m : ℕ) : ℝ) - 2 * (l : ℝ))) +
      (((m + m).choose m : ℝ) * |((m + m : ℕ) : ℝ) - 2 * (m : ℝ)| +
        ∑ l ∈ Finset.Ico (m + 1) (m + m + 1),
          ((m + m).choose l : ℝ) * (2 * (l : ℝ) - ((m + m : ℕ) : ℝ))) := by
    have hr1 : Finset.range (m + m + 1) =
        Finset.range m ∪ Finset.Ico m (m + m + 1) := by
      ext l
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj1 : Disjoint (Finset.range m) (Finset.Ico m (m + m + 1)) := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      simp only [Finset.mem_range, Finset.mem_Ico] at hl1 hl2
      omega
    rw [hr1, Finset.sum_union hdisj1]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l < m := Finset.mem_range.mp hl
      have hpos : (0 : ℝ) ≤ ((m + m : ℕ) : ℝ) - 2 * (l : ℝ) := by
        push_cast
        have : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm.le
        linarith
      rw [abs_of_nonneg hpos]
    · have hm_mem : m ∈ Finset.Ico m (m + m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ hm_mem]
      congr 1
      have herase : (Finset.Ico m (m + m + 1)).erase m = Finset.Ico (m + 1) (m + m + 1) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_Ico]
        omega
      rw [herase]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : m + 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hneg : ((m + m : ℕ) : ℝ) - 2 * (l : ℝ) ≤ 0 := by
        push_cast
        have : (m : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hlm
        linarith
      rw [abs_of_nonpos hneg, neg_sub]
  have hmid : |((m + m : ℕ) : ℝ) - 2 * (m : ℝ)| = 0 := by
    push_cast
    ring_nf
    simp
  have hsymm : ∑ l ∈ Finset.Ico (m + 1) (m + m + 1),
      ((m + m).choose l : ℝ) * (2 * (l : ℝ) - ((m + m : ℕ) : ℝ)) =
      ∑ l ∈ Finset.range m, ((m + m).choose l : ℝ) * (((m + m : ℕ) : ℝ) - 2 * (l : ℝ)) := by
    refine Finset.sum_bij (fun l _ ↦ m + m - l) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_Ico] at hl
      exact Finset.mem_range.mpr (by omega)
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [Finset.mem_Ico] at hl₁ hl₂
      omega
    · intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      refine ⟨m + m - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      simp only [Finset.mem_Ico] at hl
      have hle : l ≤ m + m := by omega
      rw [Nat.choose_symm hle, Nat.cast_sub hle]
      push_cast
      ring
  rw [hsplit_range, hmid, mul_zero, zero_add, hsymm]
  dsimp only [evenCombConst]
  rw [hhalf, Nat.cast_sum]
  push_cast
  rw [← two_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l < m := Finset.mem_range.mp hl
  have hle : 2 * l ≤ m + m := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Coordinate-wise signed-sum identity over `Fin n → ℤˣ` for even `n ≥ 4`. -/
theorem sum_units_int_mul_sign_sum {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    (ε₀ : Fin n → ℤˣ) (k : Fin n) :
    ∑ ε : Fin n → ℤˣ,
      Real.sign (∑ m : Fin n, (ε₀ m : ℝ) * (ε m : ℝ)) * (ε k : ℝ) =
      (2 * (evenCombConst n : ℝ) / (n : ℝ)) * (ε₀ k : ℝ) := by
  let shift : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
    { toFun := fun ε m ↦ ε₀ m * ε m
      invFun := fun ε m ↦ ε₀ m * ε m
      left_inv := fun ε ↦ by
        ext m
        rcases Int.units_eq_one_or (ε₀ m) with h | h <;> simp [h]
      right_inv := fun ε ↦ by
        ext m
        rcases Int.units_eq_one_or (ε₀ m) with h | h <;> simp [h] }
  have hshift :
      ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε₀ m : ℝ) * (ε m : ℝ)) * (ε k : ℝ) =
        (ε₀ k : ℝ) * ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε m : ℝ)) * (ε k : ℝ) := by
    rw [Finset.mul_sum, ← shift.sum_comp]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    have hinner : ∑ m : Fin n, (ε₀ m : ℝ) * ((shift ε m : ℤˣ) : ℝ) =
        ∑ m : Fin n, (ε m : ℝ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [shift]
      rcases Int.units_eq_one_or (ε₀ m) with h | h <;> simp [h]
    rw [hinner]
    simp only [shift, Equiv.coe_fn_mk, Units.val_mul, Int.cast_mul]
    exact mul_left_comm (Real.sign (∑ m : Fin n, (ε m : ℝ))) (ε₀ k : ℝ) (ε k : ℝ)
  rw [hshift]
  have hsymm : ∀ k₁ k₂ : Fin n,
      ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε m : ℝ)) * (ε k₁ : ℝ) =
        ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε m : ℝ)) * (ε k₂ : ℝ) := by
    intro k₁ k₂
    let sw : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
      Equiv.piCongrLeft' (fun _ ↦ ℤˣ) (Equiv.swap k₁ k₂)
    rw [← sw.sum_comp]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    have hsum_eq : ∑ m : Fin n, (sw ε m : ℝ) = ∑ m : Fin n, (ε m : ℝ) :=
      (Equiv.swap k₁ k₂).symm.sum_comp (fun m : Fin n ↦ (ε m : ℝ))
    have hval_eq : sw ε k₁ = ε k₂ := by
      simp [sw, Equiv.piCongrLeft']
    rw [hsum_eq, hval_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htotal : (n : ℝ) * ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε m : ℝ)) * (ε k : ℝ) =
      2 * (evenCombConst n : ℝ) := by
    calc (n : ℝ) * ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε m : ℝ)) * (ε k : ℝ)
        = ∑ j : Fin n, ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε m : ℝ)) * (ε j : ℝ) := by
          rw [Finset.sum_congr rfl fun j _ ↦ hsymm j k, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε m : ℝ)) * ∑ j : Fin n, (ε j : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ε _ ↦ by rw [Finset.mul_sum]
      _ = ∑ ε : Fin n → ℤˣ, |∑ m : Fin n, (ε m : ℝ)| := by
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          set s := ∑ m : Fin n, (ε m : ℝ)
          rcases lt_trichotomy s 0 with hlt | heq | hgt
          · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
          · rw [heq, Real.sign_zero, abs_zero, zero_mul]
          · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
      _ = 2 * (evenCombConst n : ℝ) := sum_abs_units_int_sum hn_even
  have heval : ∑ ε : Fin n → ℤˣ, Real.sign (∑ m : Fin n, (ε m : ℝ)) * (ε k : ℝ) =
      2 * (evenCombConst n : ℝ) / (n : ℝ) := by
    rw [eq_div_iff hn_ne, mul_comm]
    exact htotal
  rw [heval]
  ring

/-- Balanced-sign rigidity for even `n ≥ 4`: if
`Real.sign (∑ k, ε_k) * (∑ k, c_k ε_k) = |∑ k, c_k ε_k|`
for all `ε : Fin n → ℤˣ`, then all entries of `c` are equal. -/
theorem balanced_sign_vanishing_imp_const {n : ℕ} (hn_even : Even n) (hn4 : 4 ≤ n)
    (c : Fin n → ℝ)
    (hc : ∀ ε : Fin n → ℤˣ,
      Real.sign (∑ k : Fin n, (ε k : ℝ)) * (∑ k : Fin n, c k * (ε k : ℝ)) =
        |∑ k : Fin n, c k * (ε k : ℝ)|)
    (r₁ r₂ : Fin n) : c r₁ = c r₂ := by
  by_cases hr : r₁ = r₂
  · exact congrArg c hr
  · let U : Finset (Fin n) := (Finset.univ.erase r₁).erase r₂
    have hr₂U : r₂ ∈ Finset.univ.erase r₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hr, Finset.mem_univ r₂⟩
    have hcardU : U.card = n - 2 := by
      dsimp only [U]
      rw [Finset.card_erase_of_mem hr₂U, Finset.card_erase_of_mem (Finset.mem_univ r₁),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hleU : n / 2 - 1 ≤ U.card := by omega
    obtain ⟨T, hTU, hcardT⟩ := Finset.exists_subset_card_eq hleU
    have hr₁T : r₁ ∉ T := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hTU h)).2).1 rfl
    have hr₂T : r₂ ∉ T := fun h ↦
      (Finset.mem_erase.mp (hTU h)).1 rfl
    let S₁ : Finset (Fin n) := insert r₁ T
    let S₂ : Finset (Fin n) := insert r₂ T
    have hcardS₁ : S₁.card = n / 2 := by
      dsimp only [S₁]
      rw [Finset.card_insert_of_notMem hr₁T, hcardT]
      omega
    have hcardS₂ : S₂.card = n / 2 := by
      dsimp only [S₂]
      rw [Finset.card_insert_of_notMem hr₂T, hcardT]
      omega
    let ε₁ : Fin n → ℤˣ := fun k ↦ if k ∈ S₁ then -1 else 1
    let ε₂ : Fin n → ℤˣ := fun k ↦ if k ∈ S₂ then -1 else 1
    have hsum_unit : ∀ S : Finset (Fin n), S.card = n / 2 →
        ∑ k : Fin n, ((if k ∈ S then (-1 : ℤˣ) else 1 : ℤˣ) : ℝ) = 0 := by
      intro S hS
      have hsplit : ∑ k : Fin n, ((if k ∈ S then (-1 : ℤˣ) else 1 : ℤˣ) : ℝ) =
          (∑ k ∈ S, (-1 : ℝ)) + ∑ k ∈ Finset.univ \ S, (1 : ℝ) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hnot : k ∉ S := (Finset.mem_sdiff.mp hk).2
          simp [hnot]
      have hdiff : (Finset.univ \ S).card = n - S.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin]
      rw [hsplit]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, hdiff, hS]
      have hle : n / 2 ≤ n := Nat.div_le_self n 2
      rw [Nat.cast_sub hle]
      obtain ⟨m, rfl⟩ := hn_even
      have hm : (m + m) / 2 = m := by omega
      rw [hm]
      push_cast
      ring
    have hz₁ : ∑ k : Fin n, c k * (ε₁ k : ℝ) = 0 := by
      have h := hc ε₁
      rw [hsum_unit S₁ hcardS₁, Real.sign_zero, zero_mul] at h
      exact abs_eq_zero.mp h.symm
    have hz₂ : ∑ k : Fin n, c k * (ε₂ k : ℝ) = 0 := by
      have h := hc ε₂
      rw [hsum_unit S₂ hcardS₂, Real.sign_zero, zero_mul] at h
      exact abs_eq_zero.mp h.symm
    have hdiff_sum : ∑ k : Fin n, (c k * (ε₁ k : ℝ) - c k * (ε₂ k : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hz₁, hz₂, sub_zero]
    have hsingle : ∀ k : Fin n, k ≠ r₁ → k ≠ r₂ →
        c k * (ε₁ k : ℝ) - c k * (ε₂ k : ℝ) = 0 := by
      intro k hk1 hk2
      by_cases hkT : k ∈ T
      · have h1 : k ∈ S₁ := Finset.mem_insert_of_mem hkT
        have h2 : k ∈ S₂ := Finset.mem_insert_of_mem hkT
        simp [ε₁, ε₂, h1, h2]
      · have h1 : k ∉ S₁ := by simp [S₁, hk1, hkT]
        have h2 : k ∉ S₂ := by simp [S₂, hk2, hkT]
        simp [ε₁, ε₂, h1, h2]
    have hpair : (c r₁ * (ε₁ r₁ : ℝ) - c r₁ * (ε₂ r₁ : ℝ)) +
        (c r₂ * (ε₁ r₂ : ℝ) - c r₂ * (ε₂ r₂ : ℝ)) = 0 := by
      rw [← hdiff_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hr, Finset.mem_univ r₂⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase r₁).erase r₂,
          (c x * (ε₁ x : ℝ) - c x * (ε₂ x : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨hx2, hx1⟩ := Finset.mem_erase.mp hx
        exact hsingle x (Finset.mem_erase.mp hx1).1 hx2
      rw [hrest, add_zero]
    have hr₁_S₁ : r₁ ∈ S₁ := Finset.mem_insert_self r₁ T
    have hr₁_S₂ : r₁ ∉ S₂ := by simp [S₂, hr, hr₁T]
    have hr₂_S₁ : r₂ ∉ S₁ := by simp [S₁, Ne.symm hr, hr₂T]
    have hr₂_S₂ : r₂ ∈ S₂ := Finset.mem_insert_self r₂ T
    simp only [ε₁, ε₂, hr₁_S₁, hr₁_S₂, hr₂_S₁, hr₂_S₂, ↓reduceIte, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hpair
    linarith

end Combinatorics

/-! ### Coordinate-permutation transport and raw index equivalence -/

section EquivTransport

/-- Linear isometric equivalence `PiLp 1 (fun _ : α ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : β ↦ ℝ)` induced
by a bijection `e : α ≃ β`. -/
@[expose] noncomputable def piLpOneEquivOfEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    PiLp 1 (fun _ : α ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : β ↦ ℝ) where
  toFun x := WithLp.toLp 1 fun b ↦ x.ofLp (e.symm b)
  invFun y := WithLp.toLp 1 fun a ↦ y.ofLp (e a)
  left_inv x := by
    ext a
    simp
  right_inv y := by
    ext b
    simp
  map_add' x y := by
    ext b
    rfl
  map_smul' c x := by
    ext b
    rfl
  norm_map' x := by
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    exact e.symm.sum_comp (fun a ↦ ‖x.ofLp a‖)

/-- Coordinate evaluation of `piLpOneEquivOfEquiv`. -/
@[simp]
theorem piLpOneEquivOfEquiv_apply_ofLp {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (x : PiLp 1 (fun _ : α ↦ ℝ)) (b : β) :
    (piLpOneEquivOfEquiv e x).ofLp b = x.ofLp (e.symm b) :=
  rfl

/-- Inverse coordinate evaluation of `piLpOneEquivOfEquiv`. -/
@[simp]
theorem piLpOneEquivOfEquiv_symm_apply_ofLp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (y : PiLp 1 (fun _ : β ↦ ℝ)) (a : α) :
    ((piLpOneEquivOfEquiv e).symm y).ofLp a = y.ofLp (e a) :=
  rfl

/-- Image of a basis vector `PiLp.single 1 a 1` under `piLpOneEquivOfEquiv`. -/
theorem piLpOneEquivOfEquiv_single {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (a : α) :
    piLpOneEquivOfEquiv e (PiLp.single 1 a (1 : ℝ)) = PiLp.single 1 (e a) (1 : ℝ) := by
  ext b
  simp only [piLpOneEquivOfEquiv_apply_ofLp, PiLp.single_apply]
  by_cases h : b = e a
  · subst h; simp
  · have h' : e.symm b ≠ a := fun h0 ↦ h (e.symm_apply_eq.mp h0)
    simp [h, h']

/-- Preimage of a basis vector `PiLp.single 1 b 1` under `piLpOneEquivOfEquiv`. -/
theorem piLpOneEquivOfEquiv_symm_single {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (b : β) :
    (piLpOneEquivOfEquiv e).symm (PiLp.single 1 b (1 : ℝ)) =
      PiLp.single 1 (e.symm b) (1 : ℝ) := by
  apply (piLpOneEquivOfEquiv e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, piLpOneEquivOfEquiv_single, Equiv.apply_symm_apply]

/-- Raw index type `Bool × (Equiv.Perm (Fin n) × (Fin n → ℤˣ))` of cardinality `2 * n! * 2^n`. -/
abbrev EvenDimIdx (n : ℕ) :=
  Bool × (Equiv.Perm (Fin n) × (Fin n → ℤˣ))

/-- Exact cardinality `Fintype.card (EvenDimIdx n) = 2 * n.factorial * 2 ^ n`. -/
theorem card_evenDimIdx (n : ℕ) :
    Fintype.card (EvenDimIdx n) = 2 * n.factorial * 2 ^ n := by
  simp [EvenDimIdx, Fintype.card_prod, Fintype.card_perm, mul_assoc]

/-- Canonical equivalence `EvenDimIdx n ≃ Fin (2 * n.factorial * 2 ^ n)`. -/
noncomputable def evenDimEquiv (n : ℕ) :
    EvenDimIdx n ≃ Fin (2 * n.factorial * 2 ^ n) :=
  Fintype.equivFinOfCardEq (card_evenDimIdx n)

end EquivTransport

end Papers.arxiv_2604_10771

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Lobatskii, Yakov Shubin, "On the
   maximum number of vectors in $\{0,\pm1\}^n$ with forbidden inner products", arXiv:2606.12178,
   https://arxiv.org/abs/2606.12178. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2606_12178.TernaryVectors

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Section 1 `theoremCKR` Statement Discrepancy and Counterexamples

Formalizes explicit counterexamples showing that the printed `(v₁, v₂) ≠ 0` formulation in
Section 1 of Lobatskii and Shubin (`arXiv:2606.12178`) fails at `n = 3` and for all `n ≥ 10`
under standard Lean axioms, stated directly on canonical `Combinatorics.IsTernaryForbiddenDot`
and `Combinatorics.ckrBound` (`PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii`).
The intended `(v₁, v₂) ≠ 1` Cherkashin–Kulikov–Raigorodskii (2018) theorem is provided directly
by `Combinatorics.card_le_ckrBound_fin` (and unconditionally for `1 ≤ n ≤ 4` by
`Combinatorics.card_le_ckrBound_of_le_four` with `n = 4` tightness
`Combinatorics.exists_ternaryForbiddenDot_three_one_four_card_eq_sixteen`).

## Source correspondence

`eng_main.tex`, Section 1.
See `README.md#formalization-notes` for details of the printed discrepancy.
-/

public section

namespace Papers.arxiv_2606_12178

/-! ### Counterexamples to the printed `(v₁, v₂) ≠ 0` statement -/

/-- All `8` vectors in `{-1, 1}^3`, forming a `0`-forbidden family exceeding
`Combinatorics.ckrBound 3 = 4`. -/
def ckrZeroCounterexampleThree : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ ({-1, 1} : Finset ℤ)

theorem ckrZeroCounterexampleThree_def :
    ckrZeroCounterexampleThree = Fintype.piFinset fun _ : Fin 3 ↦ ({-1, 1} : Finset ℤ) := by
  rfl

/-- All `8` vectors in `{-1, 1}^3` satisfy `Combinatorics.IsTernaryForbiddenDot 3 {0}`. -/
theorem isTernaryForbiddenDot_ckrZeroCounterexampleThree :
    Combinatorics.IsTernaryForbiddenDot 3 ({0} : Set ℤ) ckrZeroCounterexampleThree := by
  have hmem {v : Fin 3 → ℤ} :
      v ∈ ckrZeroCounterexampleThree ↔ ∀ i : Fin 3, v i = -1 ∨ v i = 1 := by
    simp [ckrZeroCounterexampleThree_def]
  rw [Combinatorics.isTernaryForbiddenDot_iff]
  refine ⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ _ ↦ ?_⟩
  · have hv' := hmem.mp hv
    have hsq (i : Fin 3) : v i * v i = 1 := by rcases hv' i with h | h <;> simp [h]
    refine ⟨Combinatorics.isTernarySeq_iff.mpr fun i ↦ by
      rcases hv' i with h | h <;> [exact Or.inr (Or.inr h); exact Or.inl h], ?_⟩
    simp [dotProduct, Fin.sum_univ_three, hsq 0, hsq 1, hsq 2]
  · have hodd (i : Fin 3) : (v₁ i * v₂ i) % 2 = 1 := by
      rcases hmem.mp hv₁ i with h1 | h1 <;> rcases hmem.mp hv₂ i with h2 | h2 <;> simp [h1, h2]
    have := hodd 0; have := hodd 1; have := hodd 2
    rw [Set.mem_singleton_iff]
    simp only [dotProduct, Fin.sum_univ_three]; omega

/-- The `3`-dimensional counterexample family `{-1, 1}^3` has cardinality `8`. -/
theorem card_ckrZeroCounterexampleThree : ckrZeroCounterexampleThree.card = 8 := by
  rw [ckrZeroCounterexampleThree_def, Fintype.card_piFinset]; norm_num

/-- At `n = 3`, `ckrZeroCounterexampleThree` violates the printed `(v₁, v₂) ≠ 0` bound
(`8 > 4`). -/
theorem not_ckrZeroBound_three :
    ¬ ((ckrZeroCounterexampleThree.card : ℤ) ≤ Combinatorics.ckrBound 3) := by
  rw [card_ckrZeroCounterexampleThree, Combinatorics.ckrBound_three]; omega

/-- Family `{e₀ + eᵢ + eⱼ : 0 < i < j < n}` of size `(n - 1).choose 2` with positive pairwise
inner products. -/
def ckrZeroCounterexampleFamily (n : ℕ) : Finset (Fin n → ℤ) :=
  if hn : 1 ≤ n then
    (Finset.univ.filter fun p : Fin n × Fin n ↦ 0 < p.1.val ∧ p.1 < p.2).image
      fun p ↦ unitPos ⟨0, hn⟩ + unitPos p.1 + unitPos p.2
  else ∅

theorem ckrZeroCounterexampleFamily_def (n : ℕ) :
    ckrZeroCounterexampleFamily n =
      if hn : 1 ≤ n then
        (Finset.univ.filter fun p : Fin n × Fin n ↦ 0 < p.1.val ∧ p.1 < p.2).image
          fun p ↦ unitPos ⟨0, hn⟩ + unitPos p.1 + unitPos p.2
      else ∅ := by rfl

/-- Every family `ckrZeroCounterexampleFamily n` (`1 ≤ n`) satisfies
`Combinatorics.IsTernaryForbiddenDot 3 {0}`. -/
theorem isTernaryForbiddenDot_ckrZeroCounterexampleFamily {n : ℕ} (hn : 1 ≤ n) :
    Combinatorics.IsTernaryForbiddenDot 3 ({0} : Set ℤ) (ckrZeroCounterexampleFamily n) := by
  have hcoord : ∀ {v : Fin n → ℤ}, v ∈ ckrZeroCounterexampleFamily n →
      (∀ k : Fin n, 0 ≤ v k) ∧ v ⟨0, hn⟩ = 1 ∧ Combinatorics.IsTernarySeq v ∧ v ⬝ᵥ v = 3 := by
    intro v hv; rw [ckrZeroCounterexampleFamily_def] at hv; split_ifs at hv
    rcases Finset.mem_image.mp hv with ⟨⟨i, j⟩, hp, rfl⟩
    dsimp only at *; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h0i : (⟨0, hn⟩ : Fin n) ≠ i := Fin.ne_of_lt hp.1
    have h0j : (⟨0, hn⟩ : Fin n) ≠ j := Fin.ne_of_lt (lt_trans hp.1 hp.2)
    have hij : i ≠ j := ne_of_lt hp.2
    have h01 (k : Fin n) : (unitPos ⟨0, hn⟩ + unitPos i + unitPos j) k = 0 ∨
        (unitPos ⟨0, hn⟩ + unitPos i + unitPos j) k = 1 := by
      simp only [Pi.add_apply, unitPos_apply]
      by_cases hk0 : k = ⟨0, hn⟩; · simp [hk0, h0i, h0j]
      · by_cases hki : k = i; · simp [hki, h0i.symm, hij]
        · by_cases hkj : k = j <;> simp [hk0, hki, hkj, h0j.symm, hij.symm]
    refine ⟨fun k ↦ by rcases h01 k with h | h <;> omega, by simp [unitPos_apply, h0i, h0j],
      Combinatorics.isTernarySeq_iff.mpr fun k ↦ by
        rcases h01 k with h | h <;> [exact Or.inr (Or.inl h); exact Or.inl h], ?_⟩
    simp only [add_dotProduct, dotProduct_add, dotProduct_unitPos_right, unitPos_apply,
      h0i, h0j, hij, h0i.symm, h0j.symm, hij.symm, ↓reduceIte]; norm_num
  rw [Combinatorics.isTernaryForbiddenDot_iff]
  refine ⟨fun v hv ↦ ⟨(hcoord hv).2.2.1, (hcoord hv).2.2.2⟩, fun v₁ hv₁ v₂ hv₂ _ ↦ ?_⟩
  rcases hcoord hv₁ with ⟨h1nn, h1z, _, _⟩; rcases hcoord hv₂ with ⟨h2nn, h2z, _, _⟩
  have hsingle : v₁ ⟨0, hn⟩ * v₂ ⟨0, hn⟩ ≤ ∑ k : Fin n, v₁ k * v₂ k :=
    Finset.single_le_sum (fun k _ ↦ mul_nonneg (h1nn k) (h2nn k)) (Finset.mem_univ _)
  rw [h1z, h2z, mul_one] at hsingle; change (1 : ℤ) ≤ v₁ ⬝ᵥ v₂ at hsingle
  rw [Set.mem_singleton_iff]; omega

/-- For `1 ≤ n`, `ckrZeroCounterexampleFamily n` has cardinality `(n - 1).choose 2`. -/
theorem card_ckrZeroCounterexampleFamily {n : ℕ} (hn : 1 ≤ n) :
    (ckrZeroCounterexampleFamily n).card = (n - 1).choose 2 := by
  have hbij : ((Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard 2).card =
      (ckrZeroCounterexampleFamily n).card := by
    refine Finset.card_bij (fun s _ ↦ unitPos ⟨0, hn⟩ + ∑ i ∈ s, unitPos i) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      have ha0 := (Finset.mem_erase.mp (hs.1 (Finset.mem_insert_self a {b}))).1
      have hb0 := (Finset.mem_erase.mp (hs.1 (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self b)))).1
      rw [ckrZeroCounterexampleFamily_def]; split_ifs
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact Finset.mem_image.mpr ⟨(a, b), by simp [Nat.pos_of_ne_zero fun h ↦
          ha0 (Fin.ext h), hlt], by simp [Finset.sum_pair hab, add_assoc]⟩
      · exact Finset.mem_image.mpr ⟨(b, a), by simp [Nat.pos_of_ne_zero fun h ↦
          hb0 (Fin.ext h), hlt], by rw [Finset.sum_pair hab, add_comm (unitPos a), ← add_assoc]⟩
    · intro s₁ _ s₂ _ heq; ext x; have hx := congrFun (add_left_cancel heq) x
      simp only [Finset.sum_apply, unitPos_apply, Finset.sum_ite_eq] at hx
      split_ifs at hx <;> simp_all
    · intro v hv; rw [ckrZeroCounterexampleFamily_def] at hv; split_ifs at hv
      rcases Finset.mem_image.mp hv with ⟨⟨i, j⟩, hp, rfl⟩
      dsimp only at *; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
        Finset.card_pair (ne_of_lt hp.2)⟩, by simp [Finset.sum_pair (ne_of_lt hp.2), add_assoc]⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_erase.mpr
        ⟨by first | exact Fin.ne_of_gt hp.1 | exact Fin.ne_of_gt (lt_trans hp.1 hp.2),
          Finset.mem_univ _⟩
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin]

/-- For every `n ≥ 10`, there exists a `0`-forbidden ternary norm-`3` family exceeding
`Combinatorics.ckrBound n`. -/
theorem not_ckrZeroBound_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    ∃ V : Finset (Fin n → ℤ),
      Combinatorics.IsTernaryForbiddenDot 3 ({0} : Set ℤ) V ∧
        Combinatorics.ckrBound n < (V.card : ℤ) := by
  refine ⟨ckrZeroCounterexampleFamily n,
    isTernaryForbiddenDot_ckrZeroCounterexampleFamily (by omega), ?_⟩
  rw [card_ckrZeroCounterexampleFamily (by omega)]
  have hchoose_int : 2 * (((n - 1).choose 2 : ℕ) : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have h2 : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
      rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self (n - 1) with ⟨k, hk⟩
      rw [hk, show k + k = 2 * k by omega, Nat.mul_div_right _ (by omega),
        show 2 * k = k + k by omega, ← hk, Nat.sub_sub]
    have hcast := congrArg (Nat.cast (R := ℤ)) h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    exact hcast
  by_cases hn10 : n = 10
  · subst hn10; rw [Combinatorics.ckrBound_def, Combinatorics.ckrOffset_def]; decide
  · have hn11 : (11 : ℤ) ≤ n := by omega
    have h1 : 6 * (n : ℤ) - 28 < (((n - 1).choose 2 : ℕ) : ℤ) := by nlinarith
    have h2 : 4 * (n : ℤ) < (((n - 1).choose 2 : ℕ) : ℤ) := by nlinarith
    have hbound := Combinatorics.ckrBound_le_max_four_mul n; omega

end Papers.arxiv_2606_12178

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexa Gopaulsingh, "When are Two Subgroups
   Independent?", arXiv:2603.11309 (v2), https://arxiv.org/abs/2603.11309v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11309.QuotientFactoring
public import Papers.arxiv_2603_11309.SectionTwoExamples

import Mathlib.GroupTheory.Perm.Sign

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2603.11309v2`

Provides machine-checked counterexamples on genuine group-theoretic carriers for the two
statement discrepancies recorded in `Papers/arxiv_2603_11309/README.md` (`## Formalization Notes`)
for `arXiv:2603.11309v2`
(`When_are_Two_Subgroups_Independent.tex`):

1. **Setwise-permutability claim (Section 2.2, lines 521–523)**:
   The paper defines `(A, B)` to commute when `A * B = B * A` and states that `A ∩ B = {e}` and
   `A * B = B * A` imply `A ⟂ B`. We prove that in `Equiv.Perm (Fin 3)` (`S_3`), `exE2A = {1, (12)}`
   and `exE2B = A_3` satisfy `exE2A ⊓ exE2B = ⊥` and `(exE2A : Set _) * exE2B = exE2B * exE2A`,
   yet `¬ IsIndependent exE2A exE2B`.
2. **Remark 1 order-divisibility claim (Section 2.2, line 517)**:
   Remark 1 states that for commuting finite-order elements `a ∈ A` and `b ∈ B`, it is always the
   case that `|a| ∣ |ab|` and `|b| ∣ |ab|`, without assuming `A ∩ B = {e}` or `⟨a⟩ ∩ ⟨b⟩ = {e}`.
   We prove that in `Multiplicative (ZMod 2)` with `A = B = ⊤` and `a = b = Multiplicative.ofAdd 1`,
   `a` and `b` commute and have finite order `2`, while `orderOf (a * b) = 1`, so
   `¬ orderOf a ∣ orderOf (a * b)` and `¬ orderOf b ∣ orderOf (a * b)`.

## Main declarations

- `Papers.arxiv_2603_11309.counterexample_setwise_commuting_claim`: counterexample in `S_3` to the
  setwise-permutability claim `A ∩ B = {e} ∧ AB = BA → A ⟂ B` (lines 521–523).
- `Papers.arxiv_2603_11309.counterexample_remark1_order_divisibility`: counterexample in
  `Multiplicative (ZMod 2)` to Remark 1 without `A ⊓ B = ⊥` (line 517).

## Source correspondence

- `When_are_Two_Subgroups_Independent.tex` (`arXiv:2603.11309v2`),
  Section 2.2, lines 521–523 and line 517; see `Papers/arxiv_2603_11309/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_11309

open Subgroup
open scoped Pointwise

private theorem mem_zpowers_order_three_iff {G : Type*} [Group G] {g x : G} (hg3 : g ^ 3 = 1) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g ∨ x = g ^ 2 := by
  have hpow : ∀ n : ℕ, g ^ n = 1 ∨ g ^ n = g ∨ g ^ n = g ^ 2 := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      rcases ih with ih | ih | ih
      · right; left; rw [pow_succ, ih, one_mul]
      · right; right; rw [pow_succ, ih, sq]
      · left; rw [pow_succ, ih, ← pow_succ, hg3]
  have hginv : g⁻¹ = g ^ 2 := by
    symm; rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact hg3
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      change g ^ Int.negSucc n = 1 ∨ g ^ Int.negSucc n = g ∨ g ^ Int.negSucc n = g ^ 2
      rw [zpow_negSucc, ← inv_pow, hginv, ← pow_mul]
      exact hpow (2 * (n + 1))
  · rintro (rfl | rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers x
    · exact pow_mem (mem_zpowers g) 2

/-! ### Counterexample to the Setwise-Permutability Claim (lines 521–523) -/

section SetwiseCommutingCounterexample

/-- In `Equiv.Perm (Fin 3)`, the subgroups `exE2A = zpowers (swap 0 1)` and `exE2B` (the
alternating subgroup of order `3`) satisfy `exE2A ⊓ exE2B = ⊥` and setwise permutability
`(exE2A : Set _) * exE2B = exE2B * exE2A`, yet `¬ IsIndependent exE2A exE2B`. -/
theorem counterexample_setwise_commuting_claim :
    exE2A ⊓ exE2B = ⊥ ∧
      (exE2A : Set (Equiv.Perm (Fin 3))) * (exE2B : Set (Equiv.Perm (Fin 3))) =
        (exE2B : Set (Equiv.Perm (Fin 3))) * (exE2A : Set (Equiv.Perm (Fin 3))) ∧
      ¬ IsIndependent exE2A exE2B := by
  have hB_norm : exE2B.Normal := by
    have hker : exE2B = Equiv.Perm.sign.ker := by
      ext y
      have hmem : y ∈ exE2B ↔ y = 1 ∨ y = exE2GenB ∨ y = exE2GenB ^ 2 := by
        rw [exE2B_def]
        exact mem_zpowers_order_three_iff (by rw [exE2GenB_def]; decide)
      rw [hmem, MonoidHom.mem_ker, exE2GenB_def]
      constructor
      · rintro (rfl | rfl | rfl) <;> decide
      · intro hsign
        have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
          intro i
          rcases i with ⟨_ | _ | _ | _, hi⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · omega
        have hy : y = 1 ∨ y = Equiv.swap 0 1 ∨ y = Equiv.swap 0 2 ∨ y = Equiv.swap 1 2 ∨
            y = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
            y = (Equiv.swap 0 2 * Equiv.swap 0 1) ^ 2 := by
          have h01 : y 0 ≠ y 1 := fun h ↦ absurd (y.injective h) (by decide)
          have h02 : y 0 ≠ y 2 := fun h ↦ absurd (y.injective h) (by decide)
          have h12 : y 1 ≠ y 2 := fun h ↦ absurd (y.injective h) (by decide)
          have hcase (p : Equiv.Perm (Fin 3)) (h0 : y 0 = p 0) (h1 : y 1 = p 1) (h2 : y 2 = p 2) :
              y = p := by
            ext i
            rcases hfin3 i with rfl | rfl | rfl
            · exact congrArg Fin.val h0
            · exact congrArg Fin.val h1
            · exact congrArg Fin.val h2
          obtain ⟨a, ha⟩ : ∃ a : Fin 3, y 0 = a := ⟨y 0, rfl⟩
          obtain ⟨b, hb⟩ : ∃ b : Fin 3, y 1 = b := ⟨y 1, rfl⟩
          obtain ⟨c, hc⟩ : ∃ c : Fin 3, y 2 = c := ⟨y 2, rfl⟩
          rw [ha, hb] at h01
          rw [ha, hc] at h02
          rw [hb, hc] at h12
          rcases hfin3 a with rfl | rfl | rfl <;>
          rcases hfin3 b with rfl | rfl | rfl <;>
          rcases hfin3 c with rfl | rfl | rfl <;>
            first
            | exact absurd rfl h01
            | exact absurd rfl h02
            | exact absurd rfl h12
            | exact Or.inl (hcase _ ha hb hc)
            | exact Or.inr (Or.inl (hcase _ ha hb hc))
            | exact Or.inr (Or.inr (Or.inl (hcase _ ha hb hc)))
            | exact Or.inr (Or.inr (Or.inr (Or.inl (hcase _ ha hb hc))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hcase _ ha hb hc)))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hcase _ ha hb hc)))))
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hsign (by decide)
        · exact absurd hsign (by decide)
        · exact absurd hsign (by decide)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rw [hker]
    infer_instance
  refine ⟨?_, (sup_normal_eq_mul_and_comm exE2A exE2B).2.symm, exE2_not_isIndependent⟩
  rw [eq_bot_iff]
  rintro x ⟨hxA, hxB⟩
  have hA : x = 1 ∨ x = Equiv.swap 0 1 := by
    have hxA' : x ∈ exE2A := hxA
    rw [exE2A_def] at hxA'
    have h2 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = 1 := by decide
    rcases hxA' with ⟨k, rfl⟩
    have hpow : ∀ n : ℕ, (Equiv.swap (0 : Fin 3) 1) ^ n = 1 ∨
        (Equiv.swap (0 : Fin 3) 1) ^ n = Equiv.swap 0 1 := by
      intro n
      induction n with
      | zero => left; simp
      | succ n ih =>
        rcases ih with ih | ih
        · right; rw [pow_succ, ih, one_mul]
        · left; rw [pow_succ, ih, h2]
    have hinv : (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap 0 1 := inv_eq_of_mul_eq_one_right h2
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      change (Equiv.swap (0 : Fin 3) 1) ^ Int.negSucc n = 1 ∨
        (Equiv.swap (0 : Fin 3) 1) ^ Int.negSucc n = Equiv.swap 0 1
      rw [zpow_negSucc, ← inv_pow, hinv]
      exact hpow (n + 1)
  have hB : x = 1 ∨ x = exE2GenB ∨ x = exE2GenB ^ 2 := by
    rw [exE2B_def] at hxB
    exact (mem_zpowers_order_three_iff (by rw [exE2GenB_def]; decide)).mp hxB
  rcases hA with rfl | rfl
  · rfl
  · rw [exE2GenB_def] at hB
    rcases hB with h | h | h <;> exact absurd h (by decide)

end SetwiseCommutingCounterexample

/-! ### Counterexample to Remark 1 without `A ∩ B = {e}` (line 517) -/

section Remark1Counterexample

/-- In `Multiplicative (ZMod 2)` with `A = B = ⊤` and `a = b = Multiplicative.ofAdd 1`, the
elements `a ∈ A` and `b ∈ B` commute and have finite order `2`, yet `orderOf (a * b) = 1`, so
`¬ orderOf a ∣ orderOf (a * b)` and `¬ orderOf b ∣ orderOf (a * b)`. -/
theorem counterexample_remark1_order_divisibility :
    let A : Subgroup (Multiplicative (ZMod 2)) := ⊤
    let B : Subgroup (Multiplicative (ZMod 2)) := ⊤
    let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let b : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    a ∈ A ∧ b ∈ B ∧ a * b = b * a ∧ IsOfFinOrder a ∧ IsOfFinOrder b ∧
      ¬ orderOf a ∣ orderOf (a * b) ∧ ¬ orderOf b ∣ orderOf (a * b) := by
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have ha2 : a ^ 2 = 1 := by decide
  have ha1 : a ≠ 1 := by decide
  have hordA : orderOf a = 2 := orderOf_eq_prime ha2 ha1
  have hab : a * a = 1 := by decide
  have hordAB : orderOf (a * a) = 1 := by rw [hab, orderOf_one]
  have hfin : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ha2⟩
  refine ⟨trivial, trivial, rfl, hfin, hfin, ?_, ?_⟩
  · rw [hordA, hordAB]; decide
  · rw [hordA, hordAB]; decide

end Remark1Counterexample

end Papers.arxiv_2603_11309

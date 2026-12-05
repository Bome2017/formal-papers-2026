module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2608_10376.Defs
public import Papers.arxiv_2608_10376.RevToLLastCount
public import Papers.arxiv_2608_10376.RevToLReduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Analysis of Revoke-to-the-Left (`arXiv:2608.10376`)

Main exact combinatorial recurrences, Table 1 values (`1 ≤ n ≤ 6`), involution-sequence
identities (`cor:dn_an`, `cor:Dn_recursion`), and normalized partial sum formula
(`cor:Dn_ratio`) for `RevtoL` on a simple chain of `n` intervals, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `formula_dn`: exact recurrence `d_n = (n - 1) * (D_{n - 2} + d_{n - 2})` for `n ≥ 3`
  (`thm:formula_dn`).
- `dLastCount_four`, `DTotal_four`, `dLastCount_five`, `DTotal_five`, `dLastCount_six`,
  `DTotal_six`, `table1_data`: exact Table 1 values for `1 ≤ n ≤ 6` (`tab:data`).
- `dn_sub_prev_eq_involutionSeq`, `DTotal_recursion`, `DTotal_ratio_eq_partialSum`: exact
  connections to `involutionSeq` and the normalized partial sum `D_n / (n + 1)!`.

## Source correspondence

- `arxivmain.tex:171-185` (`tab:data`): `table1_data`.
- `arxivmain.tex:271-288` (`thm:formula_dn`): `formula_dn`.
- `arxivmain.tex:299-315` (`cor:dn_an`): `dn_sub_prev_eq_involutionSeq`.
- `arxivmain.tex:322-335` (`cor:Dn_recursion`): `DTotal_recursion`.
- `arxivmain.tex:337-350` (`cor:Dn_ratio`): `DTotal_ratio_eq_partialSum`.
-/

public section

namespace Papers.arxiv_2608_10376

/-! ### Recursive Formula for `d_n` and Table 1 (`thm:formula_dn`, `tab:data`) -/

/-- Exact recursion for `dLastCount` (`thm:formula_dn`): for `n ≥ 3`,
`dLastCount n = (n - 1) * (DTotal (n - 2) + dLastCount (n - 2))`. -/
theorem formula_dn :
    ∀ n ≥ 3, dLastCount n = (n - 1) * (DTotal (n - 2) + dLastCount (n - 2)) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 3 = m + 4 by omega]
    have ih' := ih (by omega)
    have hdiff := formula_dn_difference (m + 4) (by omega)
    have hred_n : dEntry (m + 4) (m + 3) = (m + 4) * dEntry (m + 3) (m + 3) :=
      one_step_reduction (by omega) (by omega)
    have hred_1 : dEntry (m + 3) (m + 2) = (m + 3) * dEntry (m + 2) (m + 2) :=
      one_step_reduction (by omega) (by omega)
    have hred_2 : dEntry (m + 3) (m + 1) = (m + 3) * dEntry (m + 2) (m + 1) :=
      one_step_reduction (by omega) (by omega)
    have hred_3 : dEntry (m + 2) (m + 1) = (m + 2) * dEntry (m + 1) (m + 1) :=
      one_step_reduction (by omega) (by omega)
    have hs := DTotal_succ (m + 1)
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega] at hdiff ⊢
    rw [show m + 4 - 3 = m + 1 by omega] at hdiff
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at ih'
    have hdiffZ : (dLastCount (m + 4) : ℤ) - dEntry (m + 4) (m + 3) =
        2 * (dEntry (m + 3) (m + 2) : ℤ) - dLastCount (m + 3) - dEntry (m + 3) (m + 1) := by
      simpa [dLastCount_apply] using hdiff
    have hrednZ : (dEntry (m + 4) (m + 3) : ℤ) = (m + 4 : ℤ) * dLastCount (m + 3) := by
      rw [← dLastCount_apply] at hred_n; exact_mod_cast hred_n
    have hred1Z : (dEntry (m + 3) (m + 2) : ℤ) = (m + 3 : ℤ) * dLastCount (m + 2) := by
      rw [← dLastCount_apply] at hred_1; exact_mod_cast hred_1
    have hred2Z : (dEntry (m + 3) (m + 1) : ℤ) =
        (m + 3 : ℤ) * ((m + 2 : ℤ) * dLastCount (m + 1)) := by
      rw [hred_3, ← dLastCount_apply] at hred_2; exact_mod_cast hred_2
    have hsZ : (DTotal (m + 2) : ℤ) = (m + 2 : ℤ) * DTotal (m + 1) + dLastCount (m + 2) := by
      exact_mod_cast hs
    have ihZ : (dLastCount (m + 3) : ℤ) =
        (m + 2 : ℤ) * (DTotal (m + 1) + dLastCount (m + 1)) := by exact_mod_cast ih'
    have hZ : (dLastCount (m + 4) : ℤ) =
        (m + 3 : ℤ) * (DTotal (m + 2) + dLastCount (m + 2)) := by
      have h1 : (dLastCount (m + 4) : ℤ) = (dEntry (m + 4) (m + 3) : ℤ) +
          2 * (dEntry (m + 3) (m + 2) : ℤ) - dLastCount (m + 3) - dEntry (m + 3) (m + 1) := by
        linarith
      rw [h1, hrednZ, hred1Z, hred2Z, ihZ, hsZ]
      ring
    exact_mod_cast hZ

/-- Exact value `dLastCount 4 = 6`. -/
@[simp]
theorem dLastCount_four : dLastCount 4 = 6 := by rw [formula_dn 4 (by omega)]; norm_num

/-- Exact value `DTotal 4 = 46`. -/
@[simp]
theorem DTotal_four : DTotal 4 = 46 := by simp [DTotal_succ]

/-- Exact value `dLastCount 5 = 56`. -/
@[simp]
theorem dLastCount_five : dLastCount 5 = 56 := by rw [formula_dn 5 (by omega)]; norm_num

/-- Exact value `DTotal 5 = 286`. -/
@[simp]
theorem DTotal_five : DTotal 5 = 286 := by simp [DTotal_succ]

/-- Exact value `dLastCount 6 = 260`. -/
@[simp]
theorem dLastCount_six : dLastCount 6 = 260 := by rw [formula_dn 6 (by omega)]; norm_num

/-- Exact value `DTotal 6 = 1976`. -/
@[simp]
theorem DTotal_six : DTotal 6 = 1976 := by simp [DTotal_succ]

/-- Exact values from Table 1 (`tab:data`) for `n = 1, 2, 3, 4, 5, 6`. -/
theorem table1_data :
    (dLastCount 1 = 1 ∧ DTotal 1 = 1 ∧ (dEntry 1 1 : ℤ) - dEntry 1 0 = 1) ∧
    (dLastCount 2 = 0 ∧ DTotal 2 = 2 ∧ (dEntry 2 2 : ℤ) - dEntry 2 1 = -2) ∧
    (dLastCount 3 = 4 ∧ DTotal 3 = 10 ∧ (dEntry 3 3 : ℤ) - dEntry 3 2 = 4) ∧
    (dLastCount 4 = 6 ∧ DTotal 4 = 46 ∧ (dEntry 4 4 : ℤ) - dEntry 4 3 = -10) ∧
    (dLastCount 5 = 56 ∧ DTotal 5 = 286 ∧ (dEntry 5 5 : ℤ) - dEntry 5 4 = 26) ∧
    (dLastCount 6 = 260 ∧ DTotal 6 = 1976 ∧ (dEntry 6 6 : ℤ) - dEntry 6 5 = -76) := by
  have hred (n : ℕ) (hn : 2 ≤ n) : dEntry n (n - 1) = n * dLastCount (n - 1) := by
    rw [one_step_reduction (by omega) le_rfl, dLastCount_apply]
  have h21 : dEntry 2 1 = 2 := by simpa using hred 2 (by omega)
  have h32 : dEntry 3 2 = 0 := by simpa using hred 3 (by omega)
  have h43 : dEntry 4 3 = 16 := by simpa using hred 4 (by omega)
  have h54 : dEntry 5 4 = 30 := by simpa using hred 5 (by omega)
  have h65 : dEntry 6 5 = 336 := by simpa using hred 6 (by omega)
  refine ⟨⟨by simp, by simp, by simp [← dLastCount_apply]⟩,
    ⟨by simp, by simp, by simp [← dLastCount_apply, h21]⟩,
    ⟨by simp, by simp, by simp [← dLastCount_apply, h32]⟩,
    ⟨by simp, by simp, by simp [← dLastCount_apply, h43]⟩,
    ⟨by simp, by simp, by simp [← dLastCount_apply, h54]⟩,
    ⟨by simp, by simp, by simp [← dLastCount_apply, h65]⟩⟩

/-! ### Involution Sequence Corollaries (`cor:dn_an`, `cor:Dn_recursion`, `cor:Dn_ratio`) -/

/-- Exact relation to the involution sequence (`cor:dn_an`): for `n ≥ 1`,
`(dEntry n n : ℤ) - dEntry n (n - 1) = (-1 : ℤ) ^ (n - 1) * involutionSeq n`. -/
theorem dn_sub_prev_eq_involutionSeq :
    ∀ n ≥ 1, (dEntry n n : ℤ) - dEntry n (n - 1) = (-1 : ℤ) ^ (n - 1) * involutionSeq n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
    · simpa using table1_data.1.2.2
    · have hinv2 : involutionSeq 2 = 2 := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, involutionSeq_add_two]; simp
      simpa [hinv2] using table1_data.2.1.2.2
    · have hinv2 : involutionSeq 2 = 2 := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, involutionSeq_add_two]; simp
      have hinv3 : involutionSeq 3 = 4 := by
        rw [show (3 : ℕ) = 1 + 2 from rfl, involutionSeq_add_two, hinv2]; simp
      simpa [hinv3] using table1_data.2.2.1.2.2
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hdiff := formula_dn_difference (m + 4) (by omega)
      have hred1 : dEntry (m + 3) (m + 2) = (m + 3) * dEntry (m + 2) (m + 2) :=
        one_step_reduction (by omega) (by omega)
      have hred2 : dEntry (m + 3) (m + 1) = (m + 3) * dEntry (m + 2) (m + 1) :=
        one_step_reduction (by omega) (by omega)
      have ih1 := ih (m + 3) (by omega) (by omega)
      have ih2 := ih (m + 2) (by omega) (by omega)
      rw [show m + 4 - 1 = m + 3 by omega] at ⊢
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega] at hdiff
      rw [show m + 3 - 1 = m + 2 by omega] at ih1
      rw [show m + 2 - 1 = m + 1 by omega] at ih2
      have hrec : involutionSeq (m + 4) =
          involutionSeq (m + 3) + (m + 3) * involutionSeq (m + 2) := by
        rw [show m + 4 = (m + 2) + 2 by omega, involutionSeq_add_two]
      rw [hdiff, hred1, hred2]
      push_cast
      have hred1Z : (dEntry (m + 3) (m + 2) : ℤ) = ((m : ℤ) + 3) * dEntry (m + 2) (m + 2) := by
        exact_mod_cast hred1
      have hcalc : 2 * (((m : ℤ) + 3) * ↑(dEntry (m + 2) (m + 2))) -
          ↑(dEntry (m + 3) (m + 3)) - ((m : ℤ) + 3) * ↑(dEntry (m + 2) (m + 1)) =
          -((dEntry (m + 3) (m + 3) : ℤ) - dEntry (m + 3) (m + 2)) +
            ((m : ℤ) + 3) * ((dEntry (m + 2) (m + 2) : ℤ) - dEntry (m + 2) (m + 1)) := by
        rw [hred1Z]; ring
      rw [hcalc, ih1, ih2, hrec]
      push_cast
      rw [show (-1 : ℤ) ^ (m + 3) = -((-1 : ℤ) ^ (m + 2)) by ring,
        show (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) by ring]
      ring

/-- Exact recurrence for `DTotal` (`cor:Dn_recursion`): for `n ≥ 1`,
`(DTotal n : ℤ) = (n + 1 : ℤ) * DTotal (n - 1) + (-1 : ℤ) ^ (n - 1) * involutionSeq (n - 1)`. -/
theorem DTotal_recursion :
    ∀ n ≥ 1, (DTotal n : ℤ) =
      (n + 1 : ℤ) * DTotal (n - 1) + (-1 : ℤ) ^ (n - 1) * involutionSeq (n - 1) := by
  intro n hn
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · simp
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hs := DTotal_succ (m + 2)
    have hfd := formula_dn (m + 3) (by omega)
    have hs2 := DTotal_succ (m + 1)
    have hred : dEntry (m + 2) (m + 1) = (m + 2) * dLastCount (m + 1) := by
      rw [dLastCount_apply]; exact one_step_reduction (by omega) (by omega)
    have hdn := dn_sub_prev_eq_involutionSeq (m + 2) (by omega)
    rw [show m + 3 - 2 = m + 1 by omega] at hfd
    rw [show m + 3 - 1 = m + 2 by omega]
    rw [show m + 2 - 1 = m + 1 by omega] at hdn
    have hD : (DTotal (m + 3) : ℤ) = ((m : ℤ) + 3) * DTotal (m + 2) + dLastCount (m + 3) := by
      exact_mod_cast hs
    have hd : (dLastCount (m + 3) : ℤ) =
        ((m : ℤ) + 2) * (DTotal (m + 1) + dLastCount (m + 1)) := by
      exact_mod_cast hfd
    have hD2 : (DTotal (m + 2) : ℤ) = ((m : ℤ) + 2) * DTotal (m + 1) + dLastCount (m + 2) := by
      exact_mod_cast hs2
    have hr : (dEntry (m + 2) (m + 1) : ℤ) = ((m : ℤ) + 2) * dLastCount (m + 1) := by
      exact_mod_cast hred
    have hd2 : (dLastCount (m + 2) : ℤ) = dEntry (m + 2) (m + 2) := by rw [dLastCount_apply]
    have hD2' : ((m : ℤ) + 2) * DTotal (m + 1) = DTotal (m + 2) - dLastCount (m + 2) := by
      linarith
    have he2 : (dEntry (m + 2) (m + 2) : ℤ) =
        dEntry (m + 2) (m + 1) + (-1 : ℤ) ^ (m + 1) * involutionSeq (m + 2) := by linarith
    rw [hD, hd, mul_add, hD2', ← hr, hd2, he2]
    push_cast
    rw [show (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) by ring]
    ring

/-- Normalized partial sum identity (`cor:Dn_ratio`): for all `n : ℕ`,
`(DTotal n : ℝ) / (Nat.factorial (n + 1) : ℝ)` equals
`∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (involutionSeq i : ℝ) / (Nat.factorial (i + 2) : ℝ)`. -/
theorem DTotal_ratio_eq_partialSum (n : ℕ) :
    (DTotal n : ℝ) / (Nat.factorial (n + 1) : ℝ) =
      ∑ i ∈ Finset.range n,
        (-1 : ℝ) ^ i * (involutionSeq i : ℝ) / (Nat.factorial (i + 2) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hrec : (DTotal (k + 1) : ℝ) =
        (k + 2 : ℝ) * (DTotal k : ℝ) + (-1 : ℝ) ^ k * (involutionSeq k : ℝ) := by
      have hz := DTotal_recursion (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hz
      have hr : (DTotal (k + 1) : ℝ) =
          (((k + 1 : ℕ) + 1 : ℤ) : ℝ) * (DTotal k : ℝ) +
            ((-1 : ℤ) ^ k : ℝ) * (involutionSeq k : ℝ) := by exact_mod_cast hz
      simpa [add_assoc] using hr
    have hfac : (Nat.factorial (k + 2) : ℝ) = (k + 2 : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    rw [show k + 1 + 1 = k + 2 by omega, hrec, hfac]
    field_simp

end Papers.arxiv_2608_10376

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_20152.QuasiArc
public import Papers.arxiv_2608_20152.SimplexEncoder
public import Papers.arxiv_2608_20152.SystematicMDS

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Generalized Random Access Problem: Dimension-Three Regime Comparisons

Formalizes under standard Lean axioms the dimension-three regime comparisons and all nine
numerical rows of Table 1 from Section 8 of Gruica, Petrillo, and Zullo,
"The Generalized Random Access Problem for Linear Codes" (`arXiv:2608.20152v1`).

## Main declarations

- **Dimension-three systematic MDS expectations**:
  `mdsExpectedValue3`, `mdsExpectedValue3_one`, `mdsExpectedValue3_two`,
  `mdsExpectedValue3_three`.
- **Uniform dimension-three regime comparisons**:
  `quasiArcExpectedValue_one_lt_three` (`E_1^{QA}(x) < 3` for all `x ≥ 1`) and
  `mdsExpectedValue3_lt_quasiArcExpectedValue_three` (`M_{3x+3, 3}(3) < E_3^{QA}(x)` for `x ≥ 1`).
- **Computable rational evaluation and numerical comparisons**:
  `quasiArcExpectedValueQ`, `quasiArcExpectedValue_eq_rat`, `table1_q4_n21_comparisons`,
  `table1_q7_n57_comparisons`, and `table1_q13_n183_comparisons`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 8:
    - Dimension-3 systematic MDS values (`\eqref{eq:mds-k3-m2}`, `\eqref{eq:mds-k3-m3}`):
      `mdsExpectedValue3_one`, `mdsExpectedValue3_two`, `mdsExpectedValue3_three`.
    - Uniform single-symbol advantage (`|I| = 1`): `quasiArcExpectedValue_one_lt_three`.
    - Uniform full-recovery MDS optimality (`|I| = 3`):
      `mdsExpectedValue3_lt_quasiArcExpectedValue_three`.
    - Table 1 (`\label{tab:numerics}`, `q ∈ {4, 7, 13}`, `|I| ∈ {1, 2, 3}`):
      `table1_q4_n21_comparisons`, `table1_q7_n57_comparisons`, `table1_q13_n183_comparisons`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20152

open Finset

section RegimeComparison

/-- Dimension-3 systematic MDS benchmark expectation `M_{n, 3}(m)` for `m ∈ {1, 2, 3}`. -/
noncomputable def mdsExpectedValue3 (n m : ℕ) : ℝ := mdsExpectedValue n 3 m

/-- Definitional unfolding of `mdsExpectedValue3`. -/
theorem mdsExpectedValue3_def (n m : ℕ) :
    mdsExpectedValue3 n m = mdsExpectedValue n 3 m := by rfl

/-- Closed formula `M_{n, 3}(1) = 3`. -/
theorem mdsExpectedValue3_one (n : ℕ) : mdsExpectedValue3 n 1 = 3 := by
  rw [mdsExpectedValue3_def]
  exact mdsExpectedValue_one n 3

/-- Closed formula `M_{n, 3}(2) = 3 + 3 / (n - 1)` for `3 ≤ n`. -/
theorem mdsExpectedValue3_two {n : ℕ} (hn : 3 ≤ n) :
    mdsExpectedValue3 n 2 = 3 + 3 / ((n : ℝ) - 1) := by
  rw [mdsExpectedValue3_def]
  exact mdsExpectedValue_three_two hn

/-- Closed formula `M_{n, 3}(3) = 3 + 1 / (n - 1) + 2 / (n - 2)` for `3 ≤ n`. -/
theorem mdsExpectedValue3_three {n : ℕ} (hn : 3 ≤ n) :
    mdsExpectedValue3 n 3 = 3 + 1 / ((n : ℝ) - 1) + 2 / ((n : ℝ) - 2) := by
  rw [mdsExpectedValue3_def]
  exact mdsExpectedValue_three_three hn

private lemma quasiArcTail_term_le_third_pow {x s : ℕ} (hx : 1 ≤ x) (hs : 3 ≤ s)
    (hsx : s < x + 3) :
    (∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) ≤
      (∏ j ∈ Finset.range 3, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) *
        (1 / 3 : ℝ) ^ (s - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : k + 3 < x + 3 := by omega
    rw [Finset.prod_range_succ]
    calc
      (∏ j ∈ Finset.range (k + 3), ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) *
          (((x + 2 - (k + 3) : ℕ) : ℝ) / ((3 * x + 2 - (k + 3) : ℕ) : ℝ))
        ≤ ((∏ j ∈ Finset.range 3, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) *
            (1 / 3 : ℝ) ^ k) * (1 / 3 : ℝ) := by
          refine mul_le_mul (ih (by omega) hle) ?_ (by positivity) (by positivity)
          have hden : (0 : ℝ) < ((3 * x + 2 - (k + 3) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hden (by norm_num)]
          have hnat : (x + 2 - (k + 3)) * 3 ≤ 1 * (3 * x + 2 - (k + 3)) := by omega
          exact_mod_cast hnat
      _ = (∏ j ∈ Finset.range 3, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) *
            (1 / 3 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Uniform single-symbol advantage (`|I| = 1`): for every balanced quasi-arc of positive weight
`x ≥ 1`, `E_1^{QA}(x) < 3`, strictly beating the simplex and systematic MDS benchmark `3`. -/
theorem quasiArcExpectedValue_one_lt_three {x : ℕ} (hx : 1 ≤ x) :
    quasiArcExpectedValue 1 x < 3 := by
  rw [quasiArcExpectedValue_def, ite_eq_left (by decide)]
  set p3 : ℝ := ∏ j ∈ Finset.range 3, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)
  have htail_le : (∑ s ∈ Finset.Ico 3 (x + 3),
      ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) <
      p3 * (3 / 2 : ℝ) := by
    have hsum1 : (∑ s ∈ Finset.Ico 3 (x + 3),
        ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) ≤
        ∑ s ∈ Finset.Ico 3 (x + 3), p3 * (1 / 3 : ℝ) ^ (s - 3) :=
      Finset.sum_le_sum fun s hs ↦ by
        rw [Finset.mem_Ico] at hs
        exact quasiArcTail_term_le_third_pow hx hs.1 hs.2
    have hbij : ∑ s ∈ Finset.Ico 3 (x + 3), p3 * (1 / 3 : ℝ) ^ (s - 3) =
        p3 * ∑ k ∈ Finset.range x, (1 / 3 : ℝ) ^ k := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun s _ ↦ s - 3) (fun s hs ↦ by
        rw [Finset.mem_Ico] at hs; exact Finset.mem_range.mpr (by omega))
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          rw [Finset.mem_Ico] at hs₁ hs₂; omega)
        (fun k hk ↦ ⟨k + 3, Finset.mem_Ico.mpr ⟨by omega, by
          rw [Finset.mem_range] at hk; omega⟩, Nat.add_sub_cancel k 3⟩)
        (fun _ _ ↦ rfl)
    have hgeom : ∑ k ∈ Finset.range x, (1 / 3 : ℝ) ^ k < 3 / 2 := by
      have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ x := by positivity
      have hsum_eq : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 3 : ℝ) ^ k) * (2 / 3 : ℝ) =
          1 - (1 / 3 : ℝ) ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, add_mul, ihm, pow_succ]
          ring
      linarith [hsum_eq x]
    have hp3_pos : 0 < p3 := Finset.prod_pos fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    exact hsum1.trans_lt (hbij ▸ mul_lt_mul_of_pos_left hgeom hp3_pos)
  have hp3_val : p3 * (3 / 2 : ℝ) =
      (((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ)) /
        (2 * ((3 * x + 2 : ℕ) : ℝ) * ((3 * x + 1 : ℕ) : ℝ)) := by
    simp only [p3, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
    have hxR : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  rw [hp3_val] at htail_le
  have hpos1 : (0 : ℝ) < ((3 * x + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos2 : (0 : ℝ) < ((3 * x + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_neg : (2 : ℝ) / ((3 * x + 1 : ℕ) : ℝ) -
      ((2 * (x + 2) * (x + 1) + 2 * x : ℕ) : ℝ) /
        (((3 * x + 2 : ℕ) : ℝ) * ((3 * x + 1 : ℕ) : ℝ)) +
      (((x + 2 : ℕ) : ℝ) * ((x + 1 : ℕ) : ℝ)) /
        (2 * ((3 * x + 2 : ℕ) : ℝ) * ((3 * x + 1 : ℕ) : ℝ)) < 0 := by
    push_cast
    have hnum_eq : (2 : ℝ) / (3 * (x : ℝ) + 1) -
        (2 * ((x : ℝ) + 2) * ((x : ℝ) + 1) + 2 * (x : ℝ)) /
          ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) +
        (((x : ℝ) + 2) * ((x : ℝ) + 1)) /
          (2 * (3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) =
        -(3 * (x : ℝ) ^ 2 + (x : ℝ) - 2) /
          (2 * (3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) := by
      field_simp
      ring
    rw [hnum_eq]
    have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  linarith

/-- Uniform full-recovery MDS advantage (`|I| = 3`): for every balanced quasi-arc of positive
weight `x ≥ 1`, systematic MDS strictly outperforms the balanced quasi-arc:
`M_{3x+3, 3}(3) < E_3^{QA}(x)`. -/
theorem mdsExpectedValue3_lt_quasiArcExpectedValue_three {x : ℕ} (hx : 1 ≤ x) :
    mdsExpectedValue3 (3 * x + 3) 3 < quasiArcExpectedValue 3 x := by
  rw [mdsExpectedValue3_three (by omega), quasiArcExpectedValue_def]
  split_ifs with h1 h2
  · omega
  · omega
  · push_cast
    rw [show (3 * (x : ℝ) + 3) - 1 = 3 * (x : ℝ) + 2 by ring,
      show (3 * (x : ℝ) + 3) - 2 = 3 * (x : ℝ) + 1 by ring]
    have hmem3 : (3 : ℕ) ∈ Finset.Ico 3 (x + 3) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hterm3_pos : (0 : ℝ) <
        ∏ j ∈ Finset.range 3, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) :=
      Finset.prod_pos fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have htail_pos : (0 : ℝ) < ∑ s ∈ Finset.Ico 3 (x + 3),
        ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) :=
      lt_of_lt_of_le hterm3_pos (Finset.single_le_sum
        (f := fun s ↦ ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ))
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) hmem3)
    linarith

/-- Linear-time tail-sum accumulator for rational evaluation of `quasiArcExpectedValue`. -/
def quasiArcTailUpQ (x s rem : ℕ) (term acc : ℚ) : ℚ :=
  match rem with
  | 0 => acc
  | rem + 1 =>
    let term' := term * (((x + 2 - s : ℕ) : ℚ) / ((3 * x + 2 - s : ℕ) : ℚ))
    quasiArcTailUpQ x (s + 1) rem term' (if 2 ≤ s then acc + term' else acc)

private lemma quasiArcTailUpQ_inv (x s rem : ℕ) (term acc : ℚ)
    (hterm : (term : ℝ) =
      ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) :
    (quasiArcTailUpQ x s rem term acc : ℝ) = (acc : ℝ) +
      ∑ k ∈ Finset.Ico s (s + rem),
        if 2 ≤ k then
          ∏ j ∈ Finset.range (k + 1), ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)
        else 0 := by
  induction rem generalizing s term acc with
  | zero => simp [quasiArcTailUpQ]
  | succ rem ih =>
    rw [quasiArcTailUpQ]
    set term' : ℚ := term * (((x + 2 - s : ℕ) : ℚ) / ((3 * x + 2 - s : ℕ) : ℚ))
    have hterm' : (term' : ℝ) =
        ∏ j ∈ Finset.range (s + 1), ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ, ← hterm]
      push_cast [term']
      rfl
    have hstep := ih (s + 1) term' (if 2 ≤ s then acc + term' else acc) hterm'
    rw [hstep, Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (rem + 1))]
    rw [show s + 1 + rem = s + (rem + 1) from by omega]
    split_ifs
    · rw [Rat.cast_add, hterm']
      ring
    · rw [zero_add]

private lemma quasiArcTailUpQ_eq (x : ℕ) :
    (quasiArcTailUpQ x 0 (x + 2) 1 0 : ℝ) = ∑ s ∈ Finset.Ico 3 (x + 3),
      ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) := by
  have h := quasiArcTailUpQ_inv x 0 (x + 2) 1 0 (by simp)
  rw [Rat.cast_zero, zero_add, zero_add, ← Finset.sum_filter] at h
  have hfilt : (Finset.Ico 0 (x + 2)).filter (fun k ↦ 2 ≤ k) = Finset.Ico 2 (x + 2) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [h, hfilt]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
    (fun k₁ _ k₂ _ h12 ↦ by omega)
    (fun s hs ↦ ⟨s - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega),
      Nat.sub_add_cancel (by rw [Finset.mem_Ico] at hs; omega)⟩)
    (fun _ _ ↦ rfl)

/-- Computable rational counterpart of `quasiArcExpectedValue`. -/
def quasiArcExpectedValueQ (m x : ℕ) : ℚ :=
  let tail : ℚ := quasiArcTailUpQ x 0 (x + 2) 1 0
  if m = 1 then
    3 + 2 / ((3 * x + 1 : ℕ) : ℚ) -
      ((2 * (x + 2) * (x + 1) + 2 * x : ℕ) : ℚ) /
        (((3 * x + 2 : ℕ) : ℚ) * ((3 * x + 1 : ℕ) : ℚ)) + tail
  else if m = 2 then
    3 + 2 / ((3 * x + 1 : ℕ) : ℚ) + 1 / ((3 * x + 2 : ℕ) : ℚ) -
      (((x + 2) * (x + 1) : ℕ) : ℚ) /
        (((3 * x + 2 : ℕ) : ℚ) * ((3 * x + 1 : ℕ) : ℚ)) + 2 * tail
  else
    3 + 2 / ((3 * x + 1 : ℕ) : ℚ) + 1 / ((3 * x + 2 : ℕ) : ℚ) + 3 * tail

/-- `quasiArcExpectedValue m x` equals the rational cast `(quasiArcExpectedValueQ m x : ℝ)`. -/
theorem quasiArcExpectedValue_eq_rat (m x : ℕ) :
    quasiArcExpectedValue m x = (quasiArcExpectedValueQ m x : ℝ) := by
  rw [quasiArcExpectedValue_def, quasiArcExpectedValueQ]
  dsimp only
  rw [← quasiArcTailUpQ_eq x]
  split_ifs <;> · push_cast; rfl

private lemma qBinom_one_one (q : ℕ) : qBinom q 1 1 = 1 := by
  rw [qBinom_one_right]
  simp

private lemma qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma qBinom_three_one (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma table1_simplex_q4 :
    simplexExpectedValue 4 3 1 = 3 ∧
    simplexExpectedValue 4 3 2 = 33 / 10 ∧
    simplexExpectedValue 4 3 3 = 269 / 80 := by
  let instFin : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : @Fintype.card (GaloisField 2 2) instFin = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hs1 : simplexExpectedValue 4 3 1 = 3 := by
    have h := @simplexExpectedValue_one (GaloisField 2 2) _ instFin 3 (by decide)
    simpa [hcard] using h
  have hs2 : simplexExpectedValue 4 3 2 = 33 / 10 := by
    have h := @simplexExpectedValue_three_two_eq (GaloisField 2 2) _ instFin
    rw [hcard] at h
    dsimp only at h
    rw [qBinom_one_one, qBinom_two_one, qBinom_three_one] at h
    norm_num at h
    exact h
  have hs3 : simplexExpectedValue 4 3 3 = 269 / 80 := by
    have h := @simplexExpectedValue_three_three_eq (GaloisField 2 2) _ instFin
    rw [hcard, qBinom_one_one, qBinom_two_one, qBinom_three_one] at h
    norm_num at h
    exact h
  exact ⟨hs1, hs2, hs3⟩

private lemma table1_simplex_q7 :
    simplexExpectedValue 7 3 1 = 3 ∧
    simplexExpectedValue 7 3 2 = 177 / 56 ∧
    simplexExpectedValue 7 3 3 = 1247 / 392 := by
  have hp : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs1 : simplexExpectedValue 7 3 1 = 3 := by
    have h := simplexExpectedValue_one (ZMod 7) (by decide : 1 ≤ 3)
    simpa using h
  have hs2 : simplexExpectedValue 7 3 2 = 177 / 56 := by
    have h := simplexExpectedValue_three_two_eq (ZMod 7)
    rw [ZMod.card] at h
    dsimp only at h
    rw [qBinom_one_one, qBinom_two_one, qBinom_three_one] at h
    norm_num at h
    exact h
  have hs3 : simplexExpectedValue 7 3 3 = 1247 / 392 := by
    have h := simplexExpectedValue_three_three_eq (ZMod 7)
    rw [ZMod.card, qBinom_one_one, qBinom_two_one, qBinom_three_one] at h
    norm_num at h
    exact h
  exact ⟨hs1, hs2, hs3⟩

private lemma table1_simplex_q13 :
    simplexExpectedValue 13 3 1 = 3 ∧
    simplexExpectedValue 13 3 2 = 561 / 182 ∧
    simplexExpectedValue 13 3 3 = 7307 / 2366 := by
  have hp : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hs1 : simplexExpectedValue 13 3 1 = 3 := by
    have h := simplexExpectedValue_one (ZMod 13) (by decide : 1 ≤ 3)
    simpa using h
  have hs2 : simplexExpectedValue 13 3 2 = 561 / 182 := by
    have h := simplexExpectedValue_three_two_eq (ZMod 13)
    rw [ZMod.card] at h
    dsimp only at h
    rw [qBinom_one_one, qBinom_two_one, qBinom_three_one] at h
    norm_num at h
    exact h
  have hs3 : simplexExpectedValue 13 3 3 = 7307 / 2366 := by
    have h := simplexExpectedValue_three_three_eq (ZMod 13)
    rw [ZMod.card, qBinom_one_one, qBinom_two_one, qBinom_three_one] at h
    norm_num at h
    exact h
  exact ⟨hs1, hs2, hs3⟩

/-- Numerical comparisons, exact rational entries, and 4-decimal rounding accuracy bounds at
`q = 4, n = 21, x = 6` across `|I| ∈ {1, 2, 3}`. -/
theorem table1_q4_n21_comparisons :
    simplexExpectedValue 4 3 1 = 3 ∧
    simplexExpectedValue 4 3 2 = 33 / 10 ∧
    simplexExpectedValue 4 3 3 = 269 / 80 ∧
    mdsExpectedValue3 21 1 = 3 ∧
    mdsExpectedValue3 21 2 = 63 / 20 ∧
    |quasiArcExpectedValue 1 6 - 28470 / 10000| < 1 / 20000 ∧
    |quasiArcExpectedValue 2 6 - 31439 / 10000| < 1 / 20000 ∧
    |quasiArcExpectedValue 3 6 - 33593 / 10000| < 1 / 20000 ∧
    |mdsExpectedValue3 21 3 - 31553 / 10000| < 1 / 20000 ∧
    quasiArcExpectedValue 1 6 < simplexExpectedValue 4 3 1 ∧
    simplexExpectedValue 4 3 1 = mdsExpectedValue3 21 1 ∧
    quasiArcExpectedValue 2 6 < mdsExpectedValue3 21 2 ∧
    mdsExpectedValue3 21 2 < simplexExpectedValue 4 3 2 ∧
    mdsExpectedValue3 21 3 < quasiArcExpectedValue 3 6 ∧
    quasiArcExpectedValue 3 6 < simplexExpectedValue 4 3 3 := by
  obtain ⟨hs1, hs2, hs3⟩ := table1_simplex_q4
  have hm1 : mdsExpectedValue3 21 1 = 3 := mdsExpectedValue3_one 21
  have hm2 : mdsExpectedValue3 21 2 = 63 / 20 := by
    rw [mdsExpectedValue3_two (by decide)]
    norm_num
  have hm3 : mdsExpectedValue3 21 3 = 1199 / 380 := by
    rw [mdsExpectedValue3_three (by decide)]
    norm_num
  rw [hs1, hs2, hs3, hm1, hm2, hm3,
    quasiArcExpectedValue_eq_rat 1 6, quasiArcExpectedValue_eq_rat 2 6,
    quasiArcExpectedValue_eq_rat 3 6]
  simp only [quasiArcExpectedValueQ, quasiArcTailUpQ]
  norm_num

/-- Numerical comparisons, exact rational entries, and 4-decimal rounding accuracy bounds at
`q = 7, n = 57, x = 18` across `|I| ∈ {1, 2, 3}`. -/
theorem table1_q7_n57_comparisons :
    simplexExpectedValue 7 3 1 = 3 ∧
    mdsExpectedValue3 57 1 = 3 ∧
    |simplexExpectedValue 7 3 2 - 31607 / 10000| < 1 / 20000 ∧
    |simplexExpectedValue 7 3 3 - 31811 / 10000| < 1 / 20000 ∧
    |quasiArcExpectedValue 1 18 - 28379 / 10000| < 1 / 20000 ∧
    |quasiArcExpectedValue 2 18 - 30509 / 10000| < 1 / 20000 ∧
    |quasiArcExpectedValue 3 18 - 32343 / 10000| < 1 / 20000 ∧
    |mdsExpectedValue3 57 2 - 30536 / 10000| < 1 / 20000 ∧
    |mdsExpectedValue3 57 3 - 30542 / 10000| < 1 / 20000 ∧
    quasiArcExpectedValue 1 18 < simplexExpectedValue 7 3 1 ∧
    simplexExpectedValue 7 3 1 = mdsExpectedValue3 57 1 ∧
    quasiArcExpectedValue 2 18 < mdsExpectedValue3 57 2 ∧
    mdsExpectedValue3 57 2 < simplexExpectedValue 7 3 2 ∧
    mdsExpectedValue3 57 3 < simplexExpectedValue 7 3 3 ∧
    simplexExpectedValue 7 3 3 < quasiArcExpectedValue 3 18 := by
  obtain ⟨hs1, hs2, hs3⟩ := table1_simplex_q7
  have hm1 : mdsExpectedValue3 57 1 = 3 := mdsExpectedValue3_one 57
  have hm2 : mdsExpectedValue3 57 2 = 171 / 56 := by
    rw [mdsExpectedValue3_two (by decide)]
    norm_num
  have hm3 : mdsExpectedValue3 57 3 = 9407 / 3080 := by
    rw [mdsExpectedValue3_three (by decide)]
    norm_num
  rw [hs1, hs2, hs3, hm1, hm2, hm3,
    quasiArcExpectedValue_eq_rat 1 18, quasiArcExpectedValue_eq_rat 2 18,
    quasiArcExpectedValue_eq_rat 3 18]
  simp only [quasiArcExpectedValueQ, quasiArcTailUpQ]
  norm_num

/-- Numerical comparisons, exact rational entries, and 4-decimal rounding accuracy bounds at
`q = 13, n = 183, x = 60` across `|I| ∈ {1, 2, 3}`. -/
theorem table1_q13_n183_comparisons :
    simplexExpectedValue 13 3 1 = 3 ∧
    mdsExpectedValue3 183 1 = 3 ∧
    |simplexExpectedValue 13 3 2 - 30824 / 10000| < 1 / 20000 ∧
    |simplexExpectedValue 13 3 3 - 30883 / 10000| < 1 / 20000 ∧
    |quasiArcExpectedValue 1 60 - 28347 / 10000| < 1 / 20000 ∧
    |quasiArcExpectedValue 2 60 - 30156 / 10000| < 1 / 20000 ∧
    |quasiArcExpectedValue 3 60 - 31873 / 10000| < 1 / 20000 ∧
    |mdsExpectedValue3 183 2 - 30165 / 10000| < 1 / 20000 ∧
    |mdsExpectedValue3 183 3 - 30165 / 10000| < 1 / 20000 ∧
    quasiArcExpectedValue 1 60 < simplexExpectedValue 13 3 1 ∧
    simplexExpectedValue 13 3 1 = mdsExpectedValue3 183 1 ∧
    quasiArcExpectedValue 2 60 < mdsExpectedValue3 183 2 ∧
    mdsExpectedValue3 183 2 < simplexExpectedValue 13 3 2 ∧
    mdsExpectedValue3 183 3 < simplexExpectedValue 13 3 3 ∧
    simplexExpectedValue 13 3 3 < quasiArcExpectedValue 3 60 := by
  obtain ⟨hs1, hs2, hs3⟩ := table1_simplex_q13
  have hm1 : mdsExpectedValue3 183 1 = 3 := mdsExpectedValue3_one 183
  have hm2 : mdsExpectedValue3 183 2 = 549 / 182 := by
    rw [mdsExpectedValue3_two (by decide)]
    norm_num
  have hm3 : mdsExpectedValue3 183 3 = 99371 / 32942 := by
    rw [mdsExpectedValue3_three (by decide)]
    norm_num
  rw [hs1, hs2, hs3, hm1, hm2, hm3,
    quasiArcExpectedValue_eq_rat 1 60, quasiArcExpectedValue_eq_rat 2 60,
    quasiArcExpectedValue_eq_rat 3 60]
  simp only [quasiArcExpectedValueQ, quasiArcTailUpQ]
  norm_num

end RegimeComparison

end Papers.arxiv_2608_20152

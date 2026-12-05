module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.ElementaryBound
public import Papers.arxiv_2609_28649.GeneralSolution
public import Papers.arxiv_2609_28649.PackedIntegers
public import Papers.arxiv_2609_28649.ParameterPrograms
public import Papers.arxiv_2609_28649.Reconstruction
public import Papers.arxiv_2609_28649.SmallEParameterPrograms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_28649.PostPrograms

/-!
# Complete `2`-Input Pell Programs (`(d, n) ↦ (X_n, Y_n)`)

This module constructs and verifies the four complete `2`-input straight-line programs from
Section 9.2 of the paper, composing `generalSolProg` (`21` operations) with
the elementary and Hua variants of Program SC under both default HW and smaller-`e` (`HW-C`):

- `elemSCFullProg` (`ArithSLP 2 115` = `94 + 21`), outputs in `(113, 116)`.
- `elemSCSmallEFullProg` (`ArithSLP 2 119` = `98 + 21`), outputs in `(117, 120)`.
- `huaSCFullProg` (`ArithSLP 2 124` = `103 + 21`), outputs in `(122, 125)`.
- `huaSCSmallEFullProg` (`ArithSLP 2 128` = `107 + 21`), outputs in `(126, 129)`.

For every program and all nonsquare `d ≥ 2`, `n ≥ 1`, we prove exact `(pellX d n, pellY d n)`
evaluation, `SafeDiv`, `ExactSub`, exact `maxStepVal` splitting between the fundamental-solution
phase and `generalSolProg`, the `O(n ^ 2 * log X_1)` and Hua `O(n ^ 2 * √d * log d)` tail
bit-length bounds, and unified `bitLen (maxStepVal ![d, n])` upper bounds.

## Main declarations

- `elemSCFullProg`, `elemSCFullProg_thm`, `elemSCFullProg_evalPair`.
- `elemSCSmallEFullProg`, `elemSCSmallEFullProg_thm`, `elemSCSmallEFullProg_evalPair`.
- `huaSCFullProg`, `huaSCFullProg_thm`, `huaSCFullProg_evalPair`.
- `huaSCSmallEFullProg`, `huaSCSmallEFullProg_thm`, `huaSCSmallEFullProg_evalPair`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:general}`, `\label{sec:general-slp}` (lines 1764–1815): operation counts
  `115`, `119`, `124`, `128`, exact correctness for `(pellX d n, pellY d n)`, `SafeDiv` and
  `ExactSub`, `O(n ^ 2 * log X_1)` and `O(n ^ 2 * √d * log d)` tail intermediate sizes, and full
  program intermediate bit-length bounds.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Shared composition helper for `(1 + m₀)` fundamental-solution + `generalSolProg` -/

private lemma compose_generalSolProg {m₀ : ℕ} (sub : ArithSLP 1 m₀) {jX jY : ℕ}
    (hjX : jX < m₀) (hjY : jY < m₀) {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n)
    (hx1 : sub.run ![d] ⟨1 + jX, by omega⟩ = pellX d 1)
    (hy1 : sub.run ![d] ⟨1 + jY, by omega⟩ = pellY d 1)
    (hsd0 : sub.SafeDiv ![d]) (hex0 : sub.ExactSub ![d]) :
    let p0 : ArithSLP 2 (0 + m₀) := (ArithSLP.nil : ArithSLP 2 0).call sub ![.reg 0]
    let prog : ArithSLP 2 (0 + m₀ + 21) :=
      p0.call generalSolProg
        ![.reg ⟨2 + jX, by omega⟩, .reg ⟨2 + jY, by omega⟩, .reg ⟨1, by omega⟩]
    prog.run ![d, n] ⟨2 + m₀ + 17, by omega⟩ = pellX d n ∧
      prog.run ![d, n] ⟨2 + m₀ + 20, by omega⟩ = pellY d n ∧
      prog.SafeDiv ![d, n] ∧ prog.ExactSub ![d, n] ∧
      bitLen (prog.maxStepVal ![d, n]) =
        max (bitLen (sub.maxStepVal ![d]))
          (bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n])) ∧
      bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) ≤
        (n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2) ∧
      (bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) : ℝ) <
        65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by
  intro p0 prog
  have hw0 := wire1_eq (regs := (ArithSLP.nil : ArithSLP 2 0).run ![d, n])
    (a := 0) (va := d) rfl
  have hX0 : p0.run ![d, n] ⟨2 + jX, by omega⟩ = pellX d 1 :=
    run_call_new_val hw0 hjX (by omega) hx1
  have hY0 : p0.run ![d, n] ⟨2 + jY, by omega⟩ = pellY d 1 :=
    run_call_new_val hw0 hjY (by omega) hy1
  have hsd_p0 : p0.SafeDiv ![d, n] := by
    rw [ArithSLP.safeDiv_call_iff, hw0]; exact ⟨ArithSLP.safeDiv_nil _, hsd0⟩
  have hex_p0 : p0.ExactSub ![d, n] := by
    rw [ArithSLP.exactSub_call_iff, hw0]; exact ⟨ArithSLP.exactSub_nil _, hex0⟩
  have hmax_p0 : p0.maxStepVal ![d, n] = sub.maxStepVal ![d] := by
    rw [ArithSLP.maxStepVal_call, hw0, ArithSLP.maxStepVal_nil, Nat.zero_max]
  have hn0 : (![d, n] : Fin 2 → ℕ) ⟨1, by decide⟩ = n := rfl
  have hw1 := wire3_eq hX0 hY0 (run_input_val p0 ![d, n] (i := 1) (by decide) hn0)
  have hev := generalSolProg_evalPair hd hns hn
  rw [ArithSLP.evalPair_def] at hev
  have hXn_sub : generalSolProg.run ![pellX d 1, pellY d 1, n] ⟨20, by decide⟩ = pellX d n :=
    congrArg Prod.fst hev
  have hYn_sub : generalSolProg.run ![pellX d 1, pellY d 1, n] ⟨23, by decide⟩ = pellY d n :=
    congrArg Prod.snd hev
  have hXn : prog.run ![d, n] ⟨2 + m₀ + 17, by omega⟩ = pellX d n :=
    run_call_new_val hw1 (j := 17) (by decide) (by omega) hXn_sub
  have hYn : prog.run ![d, n] ⟨2 + m₀ + 20, by omega⟩ = pellY d n :=
    run_call_new_val hw1 (j := 20) (by decide) (by omega) hYn_sub
  have hsd : prog.SafeDiv ![d, n] := by
    rw [ArithSLP.safeDiv_call_iff, hw1]
    exact ⟨hsd_p0, generalSolProg_safeDiv hd hns n⟩
  have hex : prog.ExactSub ![d, n] := by
    rw [ArithSLP.exactSub_call_iff, hw1]
    exact ⟨hex_p0, generalSolProg_exactSub hd hns hn⟩
  have hbit_eq : bitLen (prog.maxStepVal ![d, n]) =
      max (bitLen (sub.maxStepVal ![d]))
        (bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n])) := by
    rw [ArithSLP.maxStepVal_call, hw1, hmax_p0, bitLen_max]
  have hstep_le_val : generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n] ≤
      generalSolProg.maxVal ![pellX d 1, pellY d 1, n] := by
    rw [ArithSLP.maxVal_def]; exact le_max_right _ _
  have hbit_gen : bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) ≤
      (n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2) :=
    (bitLen_le_bitLen hstep_le_val).trans (bitLen_generalSolProg_maxVal_le hd hns hn)
  have hbit_hua : (bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) : ℝ) <
      65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) :=
    lt_of_le_of_lt (by exact_mod_cast bitLen_le_bitLen hstep_le_val)
      (bitLen_generalSolProg_maxVal_lt_hua hd hns hn)
  exact ⟨hXn, hYn, hsd, hex, hbit_eq, hbit_gen, hbit_hua⟩

private lemma bitLen_full_le_of_split {V_prog V_sub V_gen B_sub B_gen : ℕ}
    (hmax : V_prog = max V_sub V_gen) (hsub : V_sub ≤ B_sub) (hgen : V_gen ≤ B_gen) :
    V_prog ≤ max B_sub B_gen := by
  rw [hmax, max_le_iff]
  exact ⟨hsub.trans (le_max_left _ _), hgen.trans (le_max_right _ _)⟩

private lemma bitLen_full_real_le_of_split {V_prog V_sub V_gen : ℕ} {B_sub B_gen : ℝ}
    (hmax : V_prog = max V_sub V_gen) (hsub : (V_sub : ℝ) ≤ B_sub) (hgen : (V_gen : ℝ) ≤ B_gen) :
    (V_prog : ℝ) ≤ max B_sub B_gen := by
  rw [hmax, Nat.cast_max, max_le_iff]
  exact ⟨hsub.trans (le_max_left _ _), hgen.trans (le_max_right _ _)⟩

/-! ### Four complete `2`-input Pell programs (`115`, `119`, `124`, `128` operations) -/

/-- Complete `2`-input Pell program with elementary parameters and default HW (`115` operations =
`elemSCProg` `94` + `generalSolProg` `21`), returning `(X_n, Y_n)` in registers `(113, 116)`. -/
def elemSCFullProg : ArithSLP 2 115 :=
  ((ArithSLP.nil : ArithSLP 2 0).call elemSCProg ![.reg 0])
    |>.call generalSolProg ![.reg 92, .reg 95, .reg 1]

/-- Complete `2`-input theorem for `elemSCFullProg` (`115` ops): computes `(pellX d n, pellY d n)`
for every nonsquare `d ≥ 2` and `n ≥ 1`, satisfies `SafeDiv` and `ExactSub`, bounds the `G1–G5`
tail by `(n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2)` and `65 * n ^ 2 * √d * log d`, and
bounds the full program intermediate bit length by the triply-exponential elementary tower
combined with the `O(n ^ 2 * log X_1)` / `O(n ^ 2 * √d * log d)` tail. -/
theorem elemSCFullProg_thm {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n) :
    elemSCFullProg.run ![d, n] ⟨113, by decide⟩ = pellX d n ∧
      elemSCFullProg.run ![d, n] ⟨116, by decide⟩ = pellY d n ∧
      elemSCFullProg.SafeDiv ![d, n] ∧ elemSCFullProg.ExactSub ![d, n] ∧
      bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) ≤
        (n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2) ∧
      (bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) : ℝ) <
        65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ∧
      bitLen (elemSCFullProg.maxStepVal ![d, n]) ≤
        max (2 ^ (2 ^ (2 ^ (48 * d + 8) + 3)))
          ((n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2)) ∧
      (bitLen (elemSCFullProg.maxStepVal ![d, n]) : ℝ) ≤
        max ((2 ^ (2 ^ (2 ^ (48 * d + 8) + 3)) : ℕ) : ℝ)
          (65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ)) := by
  have he := elemSCProg_thm hd hns
  obtain ⟨hX, hY, hsd, hex, hsplit, hgen, hhua⟩ := compose_generalSolProg elemSCProg (jX := 90)
    (jY := 93) (by decide) (by decide) hd hns hn he.1 he.2.1 he.2.2.1 he.2.2.2.1
  have hsub := he.2.2.2.2.2.2.2
  have hsubR : (bitLen (elemSCProg.maxStepVal ![d]) : ℝ) ≤
      ((2 ^ (2 ^ (2 ^ (48 * d + 8) + 3)) : ℕ) : ℝ) := by exact_mod_cast hsub
  exact ⟨hX, hY, hsd, hex, hgen, hhua,
    bitLen_full_le_of_split hsplit hsub hgen,
    bitLen_full_real_le_of_split hsplit hsubR hhua.le⟩

/-- Bundled `evalPair` form of `elemSCFullProg_thm` at output registers `(113, 116)`. -/
theorem elemSCFullProg_evalPair {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n) :
    elemSCFullProg.evalPair ⟨113, by decide⟩ ⟨116, by decide⟩ ![d, n] =
      (pellX d n, pellY d n) := by
  obtain ⟨hX, hY, -⟩ := elemSCFullProg_thm hd hns hn
  rw [ArithSLP.evalPair_def, hX, hY]

/-- Complete `2`-input Pell program with elementary parameters and smaller `e` (`119` operations =
`elemSCSmallEProg` `98` + `generalSolProg` `21`), returning `(X_n, Y_n)` in registers `(117, 120)`.
-/
def elemSCSmallEFullProg : ArithSLP 2 119 :=
  ((ArithSLP.nil : ArithSLP 2 0).call elemSCSmallEProg ![.reg 0])
    |>.call generalSolProg ![.reg 96, .reg 99, .reg 1]

/-- Complete `2`-input theorem for `elemSCSmallEFullProg` (`119` ops): computes
`(pellX d n, pellY d n)` for every nonsquare `d ≥ 2` and `n ≥ 1`, satisfies `SafeDiv` and
`ExactSub`, bounds the `G1–G5` tail by `O(n ^ 2 * log X_1)` and `O(n ^ 2 * √d * log d)`, and
bounds the full program intermediate bit length by the doubly-exponential elementary bound combined
with the polynomial tail. -/
theorem elemSCSmallEFullProg_thm {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n) :
    elemSCSmallEFullProg.run ![d, n] ⟨117, by decide⟩ = pellX d n ∧
      elemSCSmallEFullProg.run ![d, n] ⟨120, by decide⟩ = pellY d n ∧
      elemSCSmallEFullProg.SafeDiv ![d, n] ∧ elemSCSmallEFullProg.ExactSub ![d, n] ∧
      bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) ≤
        (n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2) ∧
      (bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) : ℝ) <
        65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ∧
      bitLen (elemSCSmallEFullProg.maxStepVal ![d, n]) ≤
        max (2 ^ (2 ^ (48 * d + 9) + 2))
          ((n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2)) ∧
      (bitLen (elemSCSmallEFullProg.maxStepVal ![d, n]) : ℝ) ≤
        max ((2 ^ (2 ^ (48 * d + 9) + 2) : ℕ) : ℝ)
          (65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ)) := by
  have he := elemSCSmallEProg_thm hd hns
  obtain ⟨hX, hY, hsd, hex, hsplit, hgen, hhua⟩ := compose_generalSolProg elemSCSmallEProg
    (jX := 94) (jY := 97) (by decide) (by decide) hd hns hn he.1 he.2.1 he.2.2.1 he.2.2.2.1
  have hsub := he.2.2.2.2.2
  have hsubR : (bitLen (elemSCSmallEProg.maxStepVal ![d]) : ℝ) ≤
      ((2 ^ (2 ^ (48 * d + 9) + 2) : ℕ) : ℝ) := by exact_mod_cast hsub
  exact ⟨hX, hY, hsd, hex, hgen, hhua,
    bitLen_full_le_of_split hsplit hsub hgen,
    bitLen_full_real_le_of_split hsplit hsubR hhua.le⟩

/-- Bundled `evalPair` form of `elemSCSmallEFullProg_thm` at output registers `(117, 120)`. -/
theorem elemSCSmallEFullProg_evalPair {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n) :
    elemSCSmallEFullProg.evalPair ⟨117, by decide⟩ ⟨120, by decide⟩ ![d, n] =
      (pellX d n, pellY d n) := by
  obtain ⟨hX, hY, -⟩ := elemSCSmallEFullProg_thm hd hns hn
  rw [ArithSLP.evalPair_def, hX, hY]

/-- Complete `2`-input Pell program with Hua parameters and default HW (`124` operations =
`huaSCProg` `103` + `generalSolProg` `21`), returning `(X_n, Y_n)` in registers `(122, 125)`. -/
def huaSCFullProg : ArithSLP 2 124 :=
  ((ArithSLP.nil : ArithSLP 2 0).call huaSCProg ![.reg 0])
    |>.call generalSolProg ![.reg 101, .reg 104, .reg 1]

/-- Complete `2`-input theorem for `huaSCFullProg` (`124` ops): computes `(pellX d n, pellY d n)`
for every nonsquare `d ≥ 2` and `n ≥ 1`, satisfies `SafeDiv` and `ExactSub`, bounds the `G1–G5`
tail by `O(n ^ 2 * log X_1)` and `O(n ^ 2 * √d * log d)`, and bounds the full program intermediate
bit length by the triply-exponential Hua bound combined with the `O(n ^ 2 * √d * log d)` tail. -/
theorem huaSCFullProg_thm {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n) :
    let K := huaBoxParam d
    let E : ℝ := 16 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 8
    huaSCFullProg.run ![d, n] ⟨122, by decide⟩ = pellX d n ∧
      huaSCFullProg.run ![d, n] ⟨125, by decide⟩ = pellY d n ∧
      huaSCFullProg.SafeDiv ![d, n] ∧ huaSCFullProg.ExactSub ![d, n] ∧
      bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) ≤
        (n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2) ∧
      (bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) : ℝ) <
        65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ∧
      bitLen (huaSCFullProg.maxStepVal ![d, n]) ≤
        max (2 ^ (2 ^ (2 ^ (8 * bitLen K + 8) + 3)))
          ((n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2)) ∧
      (bitLen (huaSCFullProg.maxStepVal ![d, n]) : ℝ) ≤
        max ((2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ E + 3)))
          (65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ)) := by
  have hh := huaSCProg_thm hd hns
  obtain ⟨hX, hY, hsd, hex, hsplit, hgen, hhua⟩ := compose_generalSolProg huaSCProg (jX := 99)
    (jY := 102) (by decide) (by decide) hd hns hn hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
  exact ⟨hX, hY, hsd, hex, hgen, hhua,
    bitLen_full_le_of_split hsplit hh.2.2.2.2.2.2.2.2.1 hgen,
    bitLen_full_real_le_of_split hsplit hh.2.2.2.2.2.2.2.2.2 hhua.le⟩

/-- Bundled `evalPair` form of `huaSCFullProg_thm` at output registers `(122, 125)`. -/
theorem huaSCFullProg_evalPair {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n) :
    huaSCFullProg.evalPair ⟨122, by decide⟩ ⟨125, by decide⟩ ![d, n] =
      (pellX d n, pellY d n) := by
  obtain ⟨hX, hY, -⟩ := huaSCFullProg_thm hd hns hn
  rw [ArithSLP.evalPair_def, hX, hY]

/-- Complete `2`-input Pell program with Hua parameters and smaller `e` (`128` operations =
`huaSCSmallEProg` `107` + `generalSolProg` `21`), returning `(X_n, Y_n)` in registers `(126, 129)`.
-/
def huaSCSmallEFullProg : ArithSLP 2 128 :=
  ((ArithSLP.nil : ArithSLP 2 0).call huaSCSmallEProg ![.reg 0])
    |>.call generalSolProg ![.reg 105, .reg 108, .reg 1]

/-- Complete `2`-input theorem for `huaSCSmallEFullProg` (`128` ops): computes
`(pellX d n, pellY d n)` for every nonsquare `d ≥ 2` and `n ≥ 1`, satisfies `SafeDiv` and
`ExactSub`, bounds the `G1–G5` tail by `O(n ^ 2 * log X_1)` and `O(n ^ 2 * √d * log d)`, and
bounds the full program intermediate bit length by the doubly-exponential Hua bound combined with
the `O(n ^ 2 * √d * log d)` tail. -/
theorem huaSCSmallEFullProg_thm {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n) :
    let K := huaBoxParam d
    let E : ℝ := 16 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 8
    huaSCSmallEFullProg.run ![d, n] ⟨126, by decide⟩ = pellX d n ∧
      huaSCSmallEFullProg.run ![d, n] ⟨129, by decide⟩ = pellY d n ∧
      huaSCSmallEFullProg.SafeDiv ![d, n] ∧ huaSCSmallEFullProg.ExactSub ![d, n] ∧
      bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) ≤
        (n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2) ∧
      (bitLen (generalSolProg.maxStepVal ![pellX d 1, pellY d 1, n]) : ℝ) <
        65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ) ∧
      bitLen (huaSCSmallEFullProg.maxStepVal ![d, n]) ≤
        max (2 ^ (2 ^ (8 * bitLen K + 9) + 2))
          ((n ^ 2 + 2 * n) * (2 * bitLen (pellX d 1) + 2)) ∧
      (bitLen (huaSCSmallEFullProg.maxStepVal ![d, n]) : ℝ) ≤
        max ((2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2))
          (65 * (n : ℝ) ^ 2 * Real.sqrt (d : ℝ) * Real.log (d : ℝ)) := by
  have hh := huaSCSmallEProg_thm hd hns
  obtain ⟨hX, hY, hsd, hex, hsplit, hgen, hhua⟩ := compose_generalSolProg huaSCSmallEProg
    (jX := 103) (jY := 106) (by decide) (by decide) hd hns hn hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
  exact ⟨hX, hY, hsd, hex, hgen, hhua,
    bitLen_full_le_of_split hsplit hh.2.2.2.2.2.1 hgen,
    bitLen_full_real_le_of_split hsplit hh.2.2.2.2.2.2 hhua.le⟩

/-- Bundled `evalPair` form of `huaSCSmallEFullProg_thm` at output registers `(126, 129)`. -/
theorem huaSCSmallEFullProg_evalPair {d n : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hn : 1 ≤ n) :
    huaSCSmallEFullProg.evalPair ⟨126, by decide⟩ ⟨129, by decide⟩ ![d, n] =
      (pellX d n, pellY d n) := by
  obtain ⟨hX, hY, -⟩ := huaSCSmallEFullProg_thm hd hns hn
  rw [ArithSLP.evalPair_def, hX, hY]

end Papers.arxiv_2609_28649.SLP

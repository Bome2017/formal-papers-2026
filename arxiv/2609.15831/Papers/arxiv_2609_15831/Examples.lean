module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario J. Bencomo, Joseph Igot, Emma
   Maltes, "Superconvergence of Centered Finite Difference Approximations", arXiv:2609.15831
   (staged source dated 2026-02-07; published 2026-09-14), https://arxiv.org/abs/2609.15831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_15831.Superconvergence

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Schemes, Section 3 Benchmark, and Errata Counterexamples

This module formalizes the concrete finite difference examples from Section 2.1, the forward and
centered uniform stencils `F2`–`F5` and `C2`–`C9` from Section 3.1 (Table 1), the forward
first-order convergence proof noted in Section 3.1, the Section 3 benchmark `f(x) = cos(π x)` at
`x₀ = 3/10`, the odd-derivative equivalence between `(2 * M + 1)`-point and `(2 * M)`-point
centered schemes (`C2`/`C3`, `C4`/`C5`), and formal counterexamples documenting the two proof-step
discrepancies in `main.tex`.

## Main declarations

* **Table 1 uniform stencils**: `Papers.arxiv_2609_15831.forwardUniformStencil`,
  `Papers.arxiv_2609_15831.forwardUniformStencil_def` ,
  `Papers.arxiv_2609_15831.forwardUniformStencil_apply` ,
  `Papers.arxiv_2609_15831.strictMono_forwardUniformStencil` ,
  `Papers.arxiv_2609_15831.forwardUniformStencil_zero` ,
  `Papers.arxiv_2609_15831.centeredEvenUniformStencil` ,
  `Papers.arxiv_2609_15831.centeredEvenUniformStencil_def` ,
  `Papers.arxiv_2609_15831.centeredEvenUniformStencil_apply`,
  `Papers.arxiv_2609_15831.strictMono_centeredEvenUniformStencil`,
  `Papers.arxiv_2609_15831.isCenteredStencil_centeredEvenUniformStencil`,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil` ,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil_def` ,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil_apply`,
  `Papers.arxiv_2609_15831.strictMono_centeredOddUniformStencil`,
  `Papers.arxiv_2609_15831.isCenteredStencil_centeredOddUniformStencil`,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil_comp_removeMidIdx`,
  `Papers.arxiv_2609_15831.insertMidZero_centeredEvenUniformStencil`,
  `Papers.arxiv_2609_15831.forwardUniformStencil_two` ,
  `Papers.arxiv_2609_15831.forwardUniformStencil_three` ,
  `Papers.arxiv_2609_15831.forwardUniformStencil_four` ,
  `Papers.arxiv_2609_15831.forwardUniformStencil_five` ,
  `Papers.arxiv_2609_15831.centeredEvenUniformStencil_one` ,
  `Papers.arxiv_2609_15831.centeredEvenUniformStencil_two` ,
  `Papers.arxiv_2609_15831.centeredEvenUniformStencil_three` ,
  `Papers.arxiv_2609_15831.centeredEvenUniformStencil_four` ,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil_one` ,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil_two` ,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil_three` ,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil_four` .
* **Section 2.1 formulas and Section 3.2 odd-derivative overlap**:
  `Papers.arxiv_2609_15831.fdWeights_forwardTwo_one` ,
  `Papers.arxiv_2609_15831.fdApprox_forwardTwo_one` ,
  `Papers.arxiv_2609_15831.fdWeights_centeredTwo_one` ,
  `Papers.arxiv_2609_15831.fdApprox_centeredTwo_one` ,
  `Papers.arxiv_2609_15831.fdWeights_centeredThree_two` ,
  `Papers.arxiv_2609_15831.fdApprox_centeredThree_two` ,
  `Papers.arxiv_2609_15831.fdWeights_centeredThree_one` ,
  `Papers.arxiv_2609_15831.fdWeights_centeredFour_one` ,
  `Papers.arxiv_2609_15831.fdWeights_centeredFive_one`,
  `Papers.arxiv_2609_15831.fdApprox_centeredOddUniform_eq_evenUniform_of_odd`,
  `Papers.arxiv_2609_15831.fdApprox_centeredThree_one_eq_centeredTwo`,
  `Papers.arxiv_2609_15831.fdApprox_centeredFive_one_eq_centeredFour`.
* **Forward first-order convergence and Section 3 `cos(π x)` benchmark**:
  `Papers.arxiv_2609_15831.forward_fd_first_order_convergence`,
  `Papers.arxiv_2609_15831.forwardUniformStencil_first_order_convergence`,
  `Papers.arxiv_2609_15831.cosPi_contDiff` ,
  `Papers.arxiv_2609_15831.iteratedDeriv_cosPi_threeTenths_ne_zero` ,
  `Papers.arxiv_2609_15831.cosPi_centered_fd_classification`,
  `Papers.arxiv_2609_15831.cosPi_centeredEvenUniform_oddDeriv_exact`,
  `Papers.arxiv_2609_15831.cosPi_centeredOddUniform_evenDeriv_exact`,
  `Papers.arxiv_2609_15831.cosPi_centeredEvenUniform_evenDeriv_exact`,
  `Papers.arxiv_2609_15831.cosPi_centeredOddUniform_oddDeriv_exact`,
  `Papers.arxiv_2609_15831.cosPi_forwardUniform_exact`.
* **Source discrepancy counterexamples**:
  `Papers.arxiv_2609_15831.erratum_evenDeriv_oddStencil_eq_Ac2_counterexample`,
  `Papers.arxiv_2609_15831.erratum_evenDeriv_oddStencil_hatA_counterexample`,
  `Papers.arxiv_2609_15831.erratum_open_interval_max_counterexample`.

## Source correspondence

Anchored to `main.tex`:

* Section 1 and Section 2.1 bullet examples (lines 250–271):
  `Papers.arxiv_2609_15831.fdWeights_forwardTwo_one` ,
  `Papers.arxiv_2609_15831.fdApprox_forwardTwo_one` ,
  `Papers.arxiv_2609_15831.fdWeights_centeredTwo_one` ,
  `Papers.arxiv_2609_15831.fdApprox_centeredTwo_one` ,
  `Papers.arxiv_2609_15831.fdWeights_centeredThree_two` ,
  `Papers.arxiv_2609_15831.fdApprox_centeredThree_two` .
* Section 3.1 forward FD scheme family (lines 815–825):
  `Papers.arxiv_2609_15831.forward_fd_first_order_convergence`,
  `Papers.arxiv_2609_15831.forwardUniformStencil_first_order_convergence`.
* Table 1 (, lines 847–867):
  `Papers.arxiv_2609_15831.forwardUniformStencil` ,
  `Papers.arxiv_2609_15831.centeredEvenUniformStencil` ,
  `Papers.arxiv_2609_15831.centeredOddUniformStencil` , and the explicit `F2` –`F5`, `C2` –`C9`
  evaluations.
* Section 3.1–3.2 test function `cos(π x)` at `x₀ = 0.3` (,
  lines 805, 873–885): `Papers.arxiv_2609_15831.cosPi_contDiff`,
  `Papers.arxiv_2609_15831.iteratedDeriv_cosPi_threeTenths_ne_zero`,
  `Papers.arxiv_2609_15831.cosPi_centered_fd_classification` ,
  `Papers.arxiv_2609_15831.cosPi_forwardUniform_exact` ,
  `Papers.arxiv_2609_15831.fdApprox_centeredOddUniform_eq_evenUniform_of_odd`,
  `Papers.arxiv_2609_15831.fdApprox_centeredThree_one_eq_centeredTwo`,
  `Papers.arxiv_2609_15831.fdApprox_centeredFive_one_eq_centeredFour`.

## Formalization Notes

* `Papers.arxiv_2609_15831.erratum_evenDeriv_oddStencil_eq_Ac2_counterexample` and
  `Papers.arxiv_2609_15831.erratum_evenDeriv_oddStencil_hatA_counterexample` witness the two
  proof-step
  discrepancies in , , and  of
   (`main.tex`, lines 650–673) on the
  3-point stencil `C3` for `k = 2`.
* `Papers.arxiv_2609_15831.erratum_open_interval_max_counterexample` witnesses that `|f^(m)|` need
  not be
  bounded or attain a maximum over an open interval `(a, b)` for `f(x) = x⁻¹` on `(0, 1)`
  (concerning lines 371, 551, and 768; repaired via compact subintervals in
  `Papers.arxiv_2609_15831.standard_convergence_lagrange_bound`).
-/

@[expose] public section

open Asymptotics Filter
open scoped Matrix Topology

namespace Papers.arxiv_2609_15831

section UniformStencils

/-- Uniform `N`-point forward fundamental stencil `![0, 1, ..., N - 1]`. -/
def forwardUniformStencil (N : ℕ) : Fin N → ℝ :=
  fun n ↦ (n : ℝ)

/-- Definitional equality for `Papers.arxiv_2609_15831.forwardUniformStencil`. -/
theorem forwardUniformStencil_def (N : ℕ) :
    forwardUniformStencil N = fun n : Fin N ↦ (n : ℝ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2609_15831.forwardUniformStencil`. -/
@[simp, grind =]
theorem forwardUniformStencil_apply (N : ℕ) (n : Fin N) :
    forwardUniformStencil N n = (n : ℝ) := rfl

/-- `forwardUniformStencil N` is strictly increasing. -/
theorem strictMono_forwardUniformStencil (N : ℕ) :
    StrictMono (forwardUniformStencil N) := by
  intro i j hij
  dsimp only [forwardUniformStencil_apply]
  exact_mod_cast hij

/-- The initial node of `forwardUniformStencil (k + 1)` is `0`. -/
theorem forwardUniformStencil_zero (k : ℕ) :
    forwardUniformStencil (k + 1) 0 = 0 := by
  simp

/-- Uniform `(2 * M)`-point even-centered fundamental stencil `[-M, ..., -1, 1, ..., M]`. -/
def centeredEvenUniformStencil (M : ℕ) : Fin (2 * M) → ℝ :=
  fun i ↦ if i.1 < M then (i.1 : ℝ) - M else (i.1 : ℝ) - M + 1

/-- Definitional equality for `Papers.arxiv_2609_15831.centeredEvenUniformStencil`. -/
theorem centeredEvenUniformStencil_def (M : ℕ) :
    centeredEvenUniformStencil M =
      fun i : Fin (2 * M) ↦ if i.1 < M then (i.1 : ℝ) - M else (i.1 : ℝ) - M + 1 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2609_15831.centeredEvenUniformStencil`. -/
@[simp, grind =]
theorem centeredEvenUniformStencil_apply (M : ℕ) (i : Fin (2 * M)) :
    centeredEvenUniformStencil M i = if i.1 < M then (i.1 : ℝ) - M else (i.1 : ℝ) - M + 1 := rfl

/-- `centeredEvenUniformStencil M` is strictly increasing. -/
theorem strictMono_centeredEvenUniformStencil (M : ℕ) :
    StrictMono (centeredEvenUniformStencil M) := by
  intro i j hij
  have hij_val : i.1 < j.1 := hij
  simp only [centeredEvenUniformStencil_apply]
  split_ifs with hi hj hj
  · have hcast : (i.1 : ℝ) < j.1 := by exact_mod_cast hij_val
    linarith
  · have hcast : (i.1 : ℝ) < j.1 := by exact_mod_cast hij_val
    linarith
  · omega
  · have hcast : (i.1 : ℝ) < j.1 := by exact_mod_cast hij_val
    linarith

/-- `centeredEvenUniformStencil M` is centered. -/
theorem isCenteredStencil_centeredEvenUniformStencil (M : ℕ) :
    IsCenteredStencil (centeredEvenUniformStencil M) := by
  rw [isCenteredStencil_iff]
  intro i
  simp only [centeredEvenUniformStencil_apply, Fin.val_rev]
  have hle : i.1 + 1 ≤ 2 * M := i.2
  rw [Nat.cast_sub hle]
  push_cast
  split_ifs with hrev hi
  · omega
  · ring
  · ring
  · omega

/-- Uniform `(2 * M + 1)`-point odd-centered fundamental stencil `[-M, ..., -1, 0, 1, ..., M]`. -/
def centeredOddUniformStencil (M : ℕ) : Fin (2 * M + 1) → ℝ :=
  fun i ↦ (i.1 : ℝ) - M

/-- Definitional equality for `Papers.arxiv_2609_15831.centeredOddUniformStencil`. -/
theorem centeredOddUniformStencil_def (M : ℕ) :
    centeredOddUniformStencil M = fun i : Fin (2 * M + 1) ↦ (i.1 : ℝ) - M := rfl

/-- Entrywise evaluation of `Papers.arxiv_2609_15831.centeredOddUniformStencil`. -/
@[simp, grind =]
theorem centeredOddUniformStencil_apply (M : ℕ) (i : Fin (2 * M + 1)) :
    centeredOddUniformStencil M i = (i.1 : ℝ) - M := rfl

/-- `centeredOddUniformStencil M` is strictly increasing. -/
theorem strictMono_centeredOddUniformStencil (M : ℕ) :
    StrictMono (centeredOddUniformStencil M) := by
  intro i j hij
  have hcast : (i.1 : ℝ) < j.1 := by exact_mod_cast hij
  simp only [centeredOddUniformStencil_apply]
  linarith

/-- `centeredOddUniformStencil M` is centered. -/
theorem isCenteredStencil_centeredOddUniformStencil (M : ℕ) :
    IsCenteredStencil (centeredOddUniformStencil M) := by
  rw [isCenteredStencil_iff]
  intro i
  simp only [centeredOddUniformStencil_apply, Fin.val_rev]
  have hle : i.1 + 1 ≤ 2 * M + 1 := i.2
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Deleting the midpoint index from `centeredOddUniformStencil M` yields
`centeredEvenUniformStencil M`. -/
theorem centeredOddUniformStencil_comp_removeMidIdx (M : ℕ) :
    centeredOddUniformStencil M ∘ removeMidIdx = centeredEvenUniformStencil M := by
  funext i
  rw [Function.comp_apply, centeredOddUniformStencil_apply, removeMidIdx_apply,
    centeredEvenUniformStencil_apply]
  by_cases hi : i.1 < M
  · have hlt : i.castSucc < ⟨M, by omega⟩ := by
      simp [Fin.lt_def, hi]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
    simp [hi]
  · have hle : ⟨M, by omega⟩ ≤ i.castSucc := by
      simp [Fin.le_def]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
    simp only [hi, ↓reduceIte]
    push_cast
    ring

/-- Inserting `0` at the midpoint of `centeredEvenUniformStencil M` yields
`centeredOddUniformStencil M`. -/
theorem insertMidZero_centeredEvenUniformStencil (M : ℕ) :
    insertMidZero (centeredEvenUniformStencil M) = centeredOddUniformStencil M := by
  funext i
  by_cases hi : i = ⟨M, by omega⟩
  · subst hi
    rw [insertMidZero_mid, centeredOddUniformStencil_apply]
    ring
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
    rw [← hj, ← removeMidIdx_apply,
      ← Function.comp_apply (f := insertMidZero _) (g := removeMidIdx),
      insertMidZero_comp_removeMidIdx, ← centeredOddUniformStencil_comp_removeMidIdx,
      Function.comp_apply, removeMidIdx_apply]

/-- The 2-point uniform forward stencil equals `![0, 1]`. -/
theorem forwardUniformStencil_two :
    forwardUniformStencil 2 = ![(0 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp

/-- The 3-point uniform forward stencil equals `![0, 1, 2]`. -/
theorem forwardUniformStencil_three :
    forwardUniformStencil 3 = ![(0 : ℝ), 1, 2] := by
  ext i
  fin_cases i <;> simp

/-- The 4-point uniform forward stencil equals `![0, 1, 2, 3]`. -/
theorem forwardUniformStencil_four :
    forwardUniformStencil 4 = ![(0 : ℝ), 1, 2, 3] := by
  ext i
  fin_cases i <;> simp

/-- The 5-point uniform forward stencil equals `![0, 1, 2, 3, 4]`. -/
theorem forwardUniformStencil_five :
    forwardUniformStencil 5 = ![(0 : ℝ), 1, 2, 3, 4] := by
  ext i
  fin_cases i <;> simp

/-- The 2-point uniform centered stencil equals `![-1, 1]`. -/
theorem centeredEvenUniformStencil_one :
    centeredEvenUniformStencil 1 = ![(-1 : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [centeredEvenUniformStencil_apply]

/-- The 4-point uniform centered stencil equals `![-2, -1, 1, 2]`. -/
theorem centeredEvenUniformStencil_two :
    centeredEvenUniformStencil 2 = ![(-2 : ℝ), -1, 1, 2] := by
  ext i
  fin_cases i <;> simp [centeredEvenUniformStencil_apply] <;> norm_num

/-- The 6-point uniform centered stencil equals `![-3, -2, -1, 1, 2, 3]`. -/
theorem centeredEvenUniformStencil_three :
    centeredEvenUniformStencil 3 = ![(-3 : ℝ), -2, -1, 1, 2, 3] := by
  ext i
  fin_cases i <;> simp [centeredEvenUniformStencil_apply] <;> norm_num

/-- The 8-point uniform centered stencil equals `![-4, -3, -2, -1, 1, 2, 3, 4]`. -/
theorem centeredEvenUniformStencil_four :
    centeredEvenUniformStencil 4 = ![(-4 : ℝ), -3, -2, -1, 1, 2, 3, 4] := by
  ext i
  fin_cases i <;> simp [centeredEvenUniformStencil_apply] <;> norm_num

/-- The 3-point uniform centered stencil equals `![-1, 0, 1]`. -/
theorem centeredOddUniformStencil_one :
    centeredOddUniformStencil 1 = ![(-1 : ℝ), 0, 1] := by
  ext i
  fin_cases i <;> simp; norm_num

/-- The 5-point uniform centered stencil equals `![-2, -1, 0, 1, 2]`. -/
theorem centeredOddUniformStencil_two :
    centeredOddUniformStencil 2 = ![(-2 : ℝ), -1, 0, 1, 2] := by
  ext i
  fin_cases i <;> simp <;> norm_num

/-- The 7-point uniform centered stencil equals `![-3, -2, -1, 0, 1, 2, 3]`. -/
theorem centeredOddUniformStencil_three :
    centeredOddUniformStencil 3 = ![(-3 : ℝ), -2, -1, 0, 1, 2, 3] := by
  ext i
  fin_cases i <;> simp <;> norm_num

/-- The 9-point uniform centered stencil equals `![-4, -3, -2, -1, 0, 1, 2, 3, 4]`. -/
theorem centeredOddUniformStencil_four :
    centeredOddUniformStencil 4 = ![(-4 : ℝ), -3, -2, -1, 0, 1, 2, 3, 4] := by
  ext i
  fin_cases i <;> simp <;> norm_num

end UniformStencils

section ConcreteExamples

/-- Canonical first-derivative weights for the 2-point forward stencil `![0, 1]`:
`![-1, 1]`. -/
theorem fdWeights_forwardTwo_one :
    fdWeights (by omega : 1 < 2) (forwardUniformStencil 2) = ![(-1 : ℝ), 1] := by
  refine (fdWeights_unique (strictMono_forwardUniformStencil 2).injective ?_).symm
  ext m
  fin_cases m <;> simp [Matrix.mulVec, dotProduct, forwardUniformStencil_two]

/-- Forward finite difference formula for the first derivative on `![0, 1]`:
`D¹ f x₀ = (f (x₀ + h) - f x₀) / h` (`h ≠ 0`). -/
theorem fdApprox_forwardTwo_one (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fdApprox (scaledWeights 1 (fdWeights (by omega : 1 < 2) (forwardUniformStencil 2)) h)
        (forwardUniformStencil 2) f x₀ h =
      (f (x₀ + h) - f x₀) / h := by
  rw [fdWeights_forwardTwo_one, forwardUniformStencil_two, fdApprox_apply, Fin.sum_univ_two]
  simp only [scaledWeights_apply, Nat.factorial_one, Nat.cast_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, one_mul]
  field_simp
  ring

/-- Canonical first-derivative weights for the 2-point centered stencil `![-1, 1]`:
`![-1/2, 1/2]`. -/
theorem fdWeights_centeredTwo_one :
    fdWeights (by omega : 1 < 2) (centeredEvenUniformStencil 1) = ![(-1 / 2 : ℝ), 1 / 2] := by
  refine (fdWeights_unique (strictMono_centeredEvenUniformStencil 1).injective ?_).symm
  ext m
  fin_cases m <;>
    simp [Matrix.mulVec, dotProduct, centeredEvenUniformStencil_one] <;>
    norm_num

/-- Centered finite difference formula for the first derivative on `![-1, 1]`:
`D¹ f x₀ = (f (x₀ + h) - f (x₀ - h)) / (2 * h)` (`h ≠ 0`). -/
theorem fdApprox_centeredTwo_one (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fdApprox (scaledWeights 1 (fdWeights (by omega : 1 < 2) (centeredEvenUniformStencil 1)) h)
        (centeredEvenUniformStencil 1) f x₀ h =
      (f (x₀ + h) - f (x₀ - h)) / (2 * h) := by
  rw [fdWeights_centeredTwo_one, centeredEvenUniformStencil_one, fdApprox_apply, Fin.sum_univ_two]
  simp only [scaledWeights_apply, Nat.factorial_one, Nat.cast_one, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul]
  rw [← sub_eq_add_neg]
  field_simp
  ring

/-- Canonical second-derivative weights for the 3-point centered stencil `![-1, 0, 1]`:
`![1/2, -1, 1/2]` (rescaled by `2! / h^2` to `![1 / h^2, -2 / h^2, 1 / h^2]`). -/
theorem fdWeights_centeredThree_two :
    fdWeights (by omega : 2 < 3) (centeredOddUniformStencil 1) = ![(1 / 2 : ℝ), -1, 1 / 2] := by
  refine (fdWeights_unique (strictMono_centeredOddUniformStencil 1).injective ?_).symm
  ext m
  fin_cases m <;>
    simp [Matrix.mulVec, dotProduct, centeredOddUniformStencil_one, Fin.sum_univ_three] <;>
    norm_num

/-- Centered finite difference formula for the second derivative on `![-1, 0, 1]`:
`D² f x₀ = (f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2` (`h ≠ 0`). -/
theorem fdApprox_centeredThree_two (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fdApprox (scaledWeights 2 (fdWeights (by omega : 2 < 3) (centeredOddUniformStencil 1)) h)
        (centeredOddUniformStencil 1) f x₀ h =
      (f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 := by
  rw [fdWeights_centeredThree_two, centeredOddUniformStencil_one, fdApprox_apply,
    Fin.sum_univ_three]
  simp only [scaledWeights_apply, Nat.factorial_two, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, neg_mul, one_mul, zero_mul, add_zero]
  rw [sub_eq_add_neg x₀ h]
  field_simp
  ring

/-- Canonical first-derivative weights for `![-1, 0, 1]`: `![-1/2, 0, 1/2]` (with zero midpoint
weight). -/
theorem fdWeights_centeredThree_one :
    fdWeights (by omega : 1 < 3) (centeredOddUniformStencil 1) = ![(-1 / 2 : ℝ), 0, 1 / 2] := by
  refine (fdWeights_unique (strictMono_centeredOddUniformStencil 1).injective ?_).symm
  ext m
  fin_cases m <;>
    simp [Matrix.mulVec, dotProduct, centeredOddUniformStencil_one, Fin.sum_univ_three] <;>
    norm_num

/-- Canonical first-derivative weights for `![-2, -1, 1, 2]`:
`![1/12, -2/3, 2/3, -1/12]`. -/
theorem fdWeights_centeredFour_one :
    fdWeights (by omega : 1 < 4) (centeredEvenUniformStencil 2) =
      ![(1 / 12 : ℝ), -2 / 3, 2 / 3, -1 / 12] := by
  refine (fdWeights_unique (strictMono_centeredEvenUniformStencil 2).injective ?_).symm
  ext m
  fin_cases m <;>
    simp [Matrix.mulVec, dotProduct, centeredEvenUniformStencil_two, Fin.sum_univ_four] <;>
    norm_num

/-- Canonical first-derivative weights for `![-2, -1, 0, 1, 2]`:
`![1/12, -2/3, 0, 2/3, -1/12]`. -/
theorem fdWeights_centeredFive_one :
    fdWeights (by omega : 1 < 5) (centeredOddUniformStencil 2) =
      ![(1 / 12 : ℝ), -2 / 3, 0, 2 / 3, -1 / 12] := by
  refine (fdWeights_unique (strictMono_centeredOddUniformStencil 2).injective ?_).symm
  ext m
  fin_cases m <;>
    simp [Matrix.mulVec, dotProduct, centeredOddUniformStencil_two, Fin.sum_univ_succ] <;>
    norm_num

/-- For any odd derivative `2 * ℓ + 1 < 2 * M`, the `(2 * M + 1)`-point odd-centered scheme on
`centeredOddUniformStencil M` agrees identically with the `(2 * M)`-point even-centered scheme on
`centeredEvenUniformStencil M`. -/
theorem fdApprox_centeredOddUniform_eq_evenUniform_of_odd {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M)
    (hk' : 2 * ℓ + 1 < 2 * M + 1) (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk' (centeredOddUniformStencil M)) h)
        (centeredOddUniformStencil M) f x₀ h =
      fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk (centeredEvenUniformStencil M)) h)
        (centeredEvenUniformStencil M) f x₀ h :=
  fdApprox_oddStencil_eq_removeMidIdx hk hk'
    (strictMono_centeredOddUniformStencil M).injective
    (isCenteredStencil_centeredOddUniformStencil M)
    (centeredOddUniformStencil_comp_removeMidIdx M) f x₀ h

/-- First-derivative operator identity between the 3-point stencil `![-1, 0, 1]` and the 2-point
stencil `![-1, 1]`. -/
theorem fdApprox_centeredThree_one_eq_centeredTwo (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox (scaledWeights 1 (fdWeights (by omega : 1 < 3) (centeredOddUniformStencil 1)) h)
        (centeredOddUniformStencil 1) f x₀ h =
      fdApprox (scaledWeights 1 (fdWeights (by omega : 1 < 2) (centeredEvenUniformStencil 1)) h)
        (centeredEvenUniformStencil 1) f x₀ h :=
  fdApprox_centeredOddUniform_eq_evenUniform_of_odd (M := 1) (ℓ := 0) (by omega) (by omega) f x₀ h

/-- First-derivative operator identity between the 5-point stencil `![-2, -1, 0, 1, 2]` and the
4-point stencil `![-2, -1, 1, 2]`. -/
theorem fdApprox_centeredFive_one_eq_centeredFour (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox (scaledWeights 1 (fdWeights (by omega : 1 < 5) (centeredOddUniformStencil 2)) h)
        (centeredOddUniformStencil 2) f x₀ h =
      fdApprox (scaledWeights 1 (fdWeights (by omega : 1 < 4) (centeredEvenUniformStencil 2)) h)
        (centeredEvenUniformStencil 2) f x₀ h :=
  fdApprox_centeredOddUniform_eq_evenUniform_of_odd (M := 2) (ℓ := 0) (by omega) (by omega) f x₀ h

end ConcreteExamples

section ForwardConvergenceAndCosPi

/-- **First-order convergence of forward FD approximations**: for `1 ≤ k` and any strictly
increasing `(k + 1)`-point stencil `a` with `a 0 = 0`, `fdWeights (Nat.lt_succ_self k) a` achieves
`O(h¹)` on `C^(k + 1)` functions and sharp `Θ(h¹)` whenever `iteratedDeriv (k + 1) f x₀ ≠ 0`. -/
theorem forward_fd_first_order_convergence {k : ℕ} (hk : 1 ≤ k) {a : Fin (k + 1) → ℝ}
    (ha_mono : StrictMono a) (ha_zero : a 0 = 0) :
    ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
      x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (k + 1 : ℕ) f (Set.Ioo a₀ b₀) →
      (fun h : ℝ ↦
        fdApprox (scaledWeights k (fdWeights (Nat.lt_succ_self k) a) h) a f x₀ h -
          iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ 1) ∧
      (iteratedDeriv (k + 1) f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox (scaledWeights k (fdWeights (Nat.lt_succ_self k) a) h) a f x₀ h -
            iteratedDeriv k f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ 1)) := by
  have hk_lt : k < k + 1 := Nat.lt_succ_self k
  have hpos : ∀ i : Fin k, 0 < a i.succ := fun i ↦ ha_zero ▸ ha_mono (Fin.succ_pos i)
  have hx_mono : StrictMono (fun i : Fin k ↦ a i.succ) :=
    ha_mono.comp (Fin.strictMono_succ)
  have hz_mono : StrictMono (fun i : Fin k ↦ i.1 + 1) := by
    intro i j hij
    exact Nat.succ_lt_succ hij
  have hsys :
      genVanderMatrix (fun i : Fin k ↦ a i.succ) (fun i : Fin k ↦ i.1 + 1) *ᵥ
          (fun i : Fin k ↦ fdWeights hk_lt a i.succ) =
        (1 : ℝ) • Pi.single ⟨k - 1, by omega⟩ 1 := by
    ext i
    have hmom := sum_fdWeights_mul_pow (hk := hk_lt) ha_mono.injective ⟨i.1 + 1, by omega⟩
    rw [Fin.sum_univ_succ, ha_zero, zero_pow (Nat.succ_ne_zero i.1), mul_zero, zero_add] at hmom
    have hleft :
        (genVanderMatrix (fun i : Fin k ↦ a i.succ) (fun i : Fin k ↦ i.1 + 1) *ᵥ
            (fun i : Fin k ↦ fdWeights hk_lt a i.succ)) i =
          ∑ n : Fin k, fdWeights hk_lt a n.succ * a n.succ ^ (i.1 + 1) := by
      simp only [Matrix.mulVec, dotProduct, genVanderMatrix_apply, mul_comm]
    rw [hleft, hmom, one_smul]
    by_cases hi : i.1 + 1 = k
    · have hieq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ite_eq_left hi, hieq, Pi.single_eq_same]
    · have hine : i ≠ ⟨k - 1, by omega⟩ := fun h ↦
        hi (by have := congrArg Fin.val h; dsimp at this; omega)
      rw [ite_eq_right hi, Pi.single_eq_of_ne hine]
  have hsucc_ne :
      (∑ i : Fin k, fdWeights hk_lt a i.succ * a i.succ ^ (k + 1)) ≠ 0 :=
    dotProduct_pow_ne_zero_of_genVanderMatrix hx_mono hpos hz_mono (fun i ↦ by omega)
      one_ne_zero hsys
  have hmom_ne : (∑ n : Fin (k + 1), fdWeights hk_lt a n * a n ^ (k + 1)) ≠ 0 := by
    rw [Fin.sum_univ_succ, ha_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_add]
    exact hsucc_ne
  intro a₀ b₀ x₀ f hx₀ hf
  have hexp : k + 1 - k = 1 := by omega
  refine ⟨?_, ?_⟩
  · simpa only [hexp] using fdApprox_scaledWeights_error_isBigO hk_lt hx₀ hf ha_mono.injective
  · intro hderiv
    simpa only [hexp] using
      fdApprox_fdWeights_error_isTheta_of_moment_ne_zero hk_lt hx₀ hf ha_mono.injective
        hmom_ne hderiv

/-- First-order convergence (`O(h¹)` and sharp `Θ(h¹)` when `iteratedDeriv (k + 1) f x₀ ≠ 0`) for
the uniform `(k + 1)`-point forward stencil `forwardUniformStencil (k + 1)` (`1 ≤ k`). -/
theorem forwardUniformStencil_first_order_convergence {k : ℕ} (hk : 1 ≤ k) :
    ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
      x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ (k + 1 : ℕ) f (Set.Ioo a₀ b₀) →
      (fun h : ℝ ↦
        fdApprox (scaledWeights k
            (fdWeights (Nat.lt_succ_self k) (forwardUniformStencil (k + 1))) h)
          (forwardUniformStencil (k + 1)) f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ 1) ∧
      (iteratedDeriv (k + 1) f x₀ ≠ 0 →
        (fun h : ℝ ↦
          fdApprox
            (scaledWeights k (fdWeights (Nat.lt_succ_self k) (forwardUniformStencil (k + 1))) h)
            (forwardUniformStencil (k + 1)) f x₀ h - iteratedDeriv k f x₀)
          =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ 1)) :=
  forward_fd_first_order_convergence hk (strictMono_forwardUniformStencil (k + 1))
    (forwardUniformStencil_zero k)

/-- Smoothness of `x ↦ Real.cos (Real.pi * x)` on `ℝ`. -/
theorem cosPi_contDiff :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.cos (Real.pi * x)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- Nonvanishing of every `k`-th derivative of `x ↦ Real.cos (Real.pi * x)` at `x₀ = 3 / 10`. -/
theorem iteratedDeriv_cosPi_threeTenths_ne_zero (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ) ≠ 0 := by
  have hcomp :
      iteratedDeriv k (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ) =
        Real.pi ^ k * iteratedDeriv k Real.cos (Real.pi * (3 / 10 : ℝ)) := by
    have hfun := iteratedDeriv_comp_const_mul (n := k) (Real.contDiff_cos.of_le le_top) Real.pi
    exact congrFun hfun (3 / 10 : ℝ)
  rw [hcomp]
  refine mul_ne_zero (pow_ne_zero k Real.pi_ne_zero) ?_
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    refine mul_ne_zero (pow_ne_zero m (by norm_num)) ?_
    have hmem : Real.pi * (3 / 10 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    exact (Real.cos_pos_of_mem_Ioo hmem).ne'
  · rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    refine mul_ne_zero (pow_ne_zero (m + 1) (by norm_num)) ?_
    have hmem : Real.pi * (3 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith⟩
    exact (Real.sin_pos_of_mem_Ioo hmem).ne'

/-- Exact convergence order `Θ(h^r)` for `f(x) = Real.cos (Real.pi * x)` at `x₀ = 3 / 10` on any
strictly increasing centered stencil (`1 ≤ k < N`), where `r = N - k` for matching parity and
`r = N - k + 1` for opposite parity. -/
theorem cosPi_centered_fd_classification {N k : ℕ} (hk_pos : 1 ≤ k) (hk : k < N)
    {a : Fin N → ℝ} (ha_mono : StrictMono a) (ha_cent : IsCenteredStencil a) :
    let r : ℕ := if k % 2 = N % 2 then N - k else N - k + 1
    (fun h : ℝ ↦
      fdApprox (scaledWeights k (fdWeights hk a) h) a (fun x : ℝ ↦ Real.cos (Real.pi * x))
          (3 / 10 : ℝ) h -
        iteratedDeriv k (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ))
      =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ r) := by
  intro r
  have hclass := centered_fd_accuracy_classification hk_pos hk ha_mono ha_cent
  have hx₀ : (3 / 10 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf :
      ContDiffOn ℝ (k + r : ℕ) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (Set.Ioo (-1 : ℝ) 1) :=
    (cosPi_contDiff.of_le le_top).contDiffOn
  exact (hclass.2.2.2 (-1) 1 (3 / 10) (fun x : ℝ ↦ Real.cos (Real.pi * x)) hx₀ hf).2
    (iteratedDeriv_cosPi_threeTenths_ne_zero (k + r))

/-- Exact superconvergence rate `Θ(h^(2 * M - (2 * ℓ + 1) + 1))` for odd derivatives on
`centeredEvenUniformStencil M` evaluated on `x ↦ Real.cos (Real.pi * x)` at `x₀ = 3 / 10`. -/
theorem cosPi_centeredEvenUniform_oddDeriv_exact {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk (centeredEvenUniformStencil M)) h)
          (centeredEvenUniformStencil M) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ) h -
        iteratedDeriv (2 * ℓ + 1) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ))
      =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - (2 * ℓ + 1) + 1)) := by
  have hpar : (2 * ℓ + 1) % 2 ≠ (2 * M) % 2 := by omega
  simpa [hpar] using
    cosPi_centered_fd_classification (by omega : 1 ≤ 2 * ℓ + 1) hk
      (strictMono_centeredEvenUniformStencil M) (isCenteredStencil_centeredEvenUniformStencil M)

/-- Exact superconvergence rate `Θ(h^((2 * M + 1) - 2 * ℓ + 1))` for positive even derivatives on
`centeredOddUniformStencil M` evaluated on `x ↦ Real.cos (Real.pi * x)` at `x₀ = 3 / 10`. -/
theorem cosPi_centeredOddUniform_evenDeriv_exact {M ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hk : 2 * ℓ < 2 * M + 1) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights (2 * ℓ) (fdWeights hk (centeredOddUniformStencil M)) h)
          (centeredOddUniformStencil M) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ) h -
        iteratedDeriv (2 * ℓ) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ))
      =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - 2 * ℓ + 1)) := by
  have hpar : (2 * ℓ) % 2 ≠ (2 * M + 1) % 2 := by omega
  simpa [hpar] using
    cosPi_centered_fd_classification (by omega : 1 ≤ 2 * ℓ) hk
      (strictMono_centeredOddUniformStencil M) (isCenteredStencil_centeredOddUniformStencil M)

/-- Exact non-superconvergent rate `Θ(h^(2 * M - 2 * ℓ))` for positive even derivatives on
`centeredEvenUniformStencil M` evaluated on `x ↦ Real.cos (Real.pi * x)` at `x₀ = 3 / 10`. -/
theorem cosPi_centeredEvenUniform_evenDeriv_exact {M ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hk : 2 * ℓ < 2 * M) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights (2 * ℓ) (fdWeights hk (centeredEvenUniformStencil M)) h)
          (centeredEvenUniformStencil M) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ) h -
        iteratedDeriv (2 * ℓ) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ))
      =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (2 * M - 2 * ℓ)) := by
  have hpar : (2 * ℓ) % 2 = (2 * M) % 2 := by omega
  simpa [hpar] using
    cosPi_centered_fd_classification (by omega : 1 ≤ 2 * ℓ) hk
      (strictMono_centeredEvenUniformStencil M) (isCenteredStencil_centeredEvenUniformStencil M)

/-- Exact non-superconvergent rate `Θ(h^((2 * M + 1) - (2 * ℓ + 1)))` for odd derivatives on
`centeredOddUniformStencil M` evaluated on `x ↦ Real.cos (Real.pi * x)` at `x₀ = 3 / 10`. -/
theorem cosPi_centeredOddUniform_oddDeriv_exact {M ℓ : ℕ} (hk : 2 * ℓ + 1 < 2 * M + 1) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights (2 * ℓ + 1) (fdWeights hk (centeredOddUniformStencil M)) h)
          (centeredOddUniformStencil M) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ) h -
        iteratedDeriv (2 * ℓ + 1) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ))
      =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ ((2 * M + 1) - (2 * ℓ + 1))) := by
  have hpar : (2 * ℓ + 1) % 2 = (2 * M + 1) % 2 := by omega
  simpa [hpar] using
    cosPi_centered_fd_classification (by omega : 1 ≤ 2 * ℓ + 1) hk
      (strictMono_centeredOddUniformStencil M) (isCenteredStencil_centeredOddUniformStencil M)

/-- Exact first-order rate `Θ(h¹)` for `forwardUniformStencil (k + 1)` (`1 ≤ k`) evaluated on
`x ↦ Real.cos (Real.pi * x)` at `x₀ = 3 / 10`. -/
theorem cosPi_forwardUniform_exact {k : ℕ} (hk : 1 ≤ k) :
    (fun h : ℝ ↦
      fdApprox
          (scaledWeights k (fdWeights (Nat.lt_succ_self k) (forwardUniformStencil (k + 1))) h)
          (forwardUniformStencil (k + 1)) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ) h -
        iteratedDeriv k (fun x : ℝ ↦ Real.cos (Real.pi * x)) (3 / 10 : ℝ))
      =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ 1) := by
  have hx₀ : (3 / 10 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf : ContDiffOn ℝ (k + 1 : ℕ) (fun x : ℝ ↦ Real.cos (Real.pi * x)) (Set.Ioo (-1 : ℝ) 1) :=
    (cosPi_contDiff.of_le le_top).contDiffOn
  exact (forwardUniformStencil_first_order_convergence hk (-1) 1 (3 / 10)
    (fun x : ℝ ↦ Real.cos (Real.pi * x)) hx₀ hf).2
    (iteratedDeriv_cosPi_threeTenths_ne_zero (k + 1))

end ForwardConvergenceAndCosPi

section ErrataCounterexamples

/-- Counterexample on `a = ![-1, 0, 1]` (`M = 1`, `ℓ = 1`, `k = 2`) showing that doubling the
`n = 0` term in `2 * ∑ n = 0^M cTilde_n a_n^(i - 1)` fails at `i = 1` (`m = 0`): all assumptions
hold (`1 ≤ 1`, `2 < 3`, `StrictMono`, `IsCenteredStencil`), yet `cTilde 1 = -1 ≠ 0`, yielding
`2 * (cTilde 1 * a 1 ^ 0 + cTilde 2 * a 2 ^ 0) = -1 ≠ 0 = (vanderMatrix a *ᵥ cTilde) 0`. -/
theorem erratum_evenDeriv_oddStencil_eq_Ac2_counterexample :
    let a : Fin 3 → ℝ := centeredOddUniformStencil 1
    let hk : 2 < 3 := by omega
    let cTilde : Fin 3 → ℝ := fdWeights hk a
    StrictMono a ∧
      IsCenteredStencil a ∧
      (vanderMatrix a *ᵥ cTilde) 0 = 0 ∧
      2 * (cTilde 1 * a 1 ^ 0 + cTilde 2 * a 2 ^ 0) = -1 ∧
      2 * (cTilde 1 * a 1 ^ 0 + cTilde 2 * a 2 ^ 0) ≠ (vanderMatrix a *ᵥ cTilde) 0 := by
  dsimp only
  refine ⟨strictMono_centeredOddUniformStencil 1, isCenteredStencil_centeredOddUniformStencil 1,
    ?_, ?_, ?_⟩
  · rw [vanderMatrix_mulVec_fdWeights (strictMono_centeredOddUniformStencil 1).injective]
    simp
  · rw [fdWeights_centeredThree_two, centeredOddUniformStencil_one]
    norm_num
  · rw [vanderMatrix_mulVec_fdWeights (strictMono_centeredOddUniformStencil 1).injective,
      fdWeights_centeredThree_two, centeredOddUniformStencil_one]
    norm_num

/-- Counterexample on `a = ![-1, 0, 1]` (`M = 1`, `ℓ = 1`, `k = 2`) showing that with `a₀ = 0`
included in the `2 × 2` matrix `hatA := genVanderMatrix ![0, 1] (fun i ↦ 2 * i.1)`, (1) the true
weights `![-1, 1/2]` do not satisfy `hatA *ᵥ w = (1/2) • Pi.single 1 1`, (2) the solution
`w = ![-1/2, 1/2]` to that system fails row `0` of `vanderMatrix a`, and (3) `a₀ = 0` violates the
strict positivity hypothesis `∀ n, 0 < hatPos n` of `det_genVandermonde_ne_zero`. -/
theorem erratum_evenDeriv_oddStencil_hatA_counterexample :
    let a : Fin 3 → ℝ := centeredOddUniformStencil 1
    let cTilde : Fin 3 → ℝ := fdWeights (by omega : 2 < 3) a
    let hatPos : Fin 2 → ℝ := fun n ↦ if n.1 = 0 then a 1 else a 2
    let hatA : Matrix (Fin 2) (Fin 2) ℝ := genVanderMatrix hatPos (fun i : Fin 2 ↦ 2 * i.1)
    hatA *ᵥ ![cTilde 1, cTilde 2] ≠ (1 / 2 : ℝ) • Pi.single 1 1 ∧
      hatA *ᵥ ![(-1 / 2 : ℝ), 1 / 2] = (1 / 2 : ℝ) • Pi.single 1 1 ∧
      vanderMatrix a *ᵥ ![(1 / 2 : ℝ), -1 / 2, 1 / 2] ≠ Pi.single 2 1 ∧
      ¬ (∀ n : Fin 2, 0 < hatPos n) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    rw [fdWeights_centeredThree_two, centeredOddUniformStencil_one] at h0
    simp [Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct] <;>
      norm_num
  · intro heq
    have h0 := congrFun heq 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    norm_num at h0
  · intro hpos
    have h0 := hpos 0
    rw [centeredOddUniformStencil_one] at h0
    norm_num at h0

/-- Formal counterexample showing that a `C^∞` function on an open interval `(0, 1)` need not have
bounded derivatives (nor attain `\max_{x ∈ (0, 1)} |f^{(m)}(x)|`): `f(x) = x⁻¹` satisfies
`ContDiffOn ℝ ⊤ f (Set.Ioo 0 1)` and `iteratedDeriv m f (1 / 2) ≠ 0` for every `m : ℕ`, yet
`¬ BddAbove ((fun x ↦ |iteratedDeriv m f x|) '' Set.Ioo (0 : ℝ) 1)` for every `m : ℕ`. -/
theorem erratum_open_interval_max_counterexample :
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    ContDiffOn ℝ ⊤ f (Set.Ioo (0 : ℝ) 1) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ m : ℕ, iteratedDeriv m f (1 / 2 : ℝ) ≠ 0) ∧
      ∀ m : ℕ, ¬ BddAbove ((fun x : ℝ ↦ |iteratedDeriv m f x|) '' Set.Ioo (0 : ℝ) 1) := by
  dsimp only
  have hf : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ x⁻¹) (Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_id.inv fun _ hx ↦ hx.1.ne'
  have hformula : ∀ (m : ℕ) (x : ℝ),
      iteratedDeriv m (fun t : ℝ ↦ t⁻¹) x =
        (-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ (-1 - (m : ℤ)) := fun m x ↦ by
    rw [iteratedDeriv_eq_iterate, iter_deriv_inv]
  refine ⟨hf, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro m
    rw [hformula]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) ?_
    exact zpow_ne_zero _ (by norm_num)
  · intro m hbdd
    obtain ⟨B, hB⟩ := hbdd
    let B' : ℝ := max B 1
    let x : ℝ := (2 * B')⁻¹
    have hB'_pos : 1 ≤ B' := le_max_right B 1
    have hx_pos : 0 < x := by positivity
    have hx_lt : x < 1 := by
      dsimp only [x]
      have hgt1 : 1 < 2 * B' := by linarith
      exact inv_lt_one_of_one_lt₀ hgt1
    have hmem : |iteratedDeriv m (fun t : ℝ ↦ t⁻¹) x| ∈
        (fun y : ℝ ↦ |iteratedDeriv m (fun t : ℝ ↦ t⁻¹) y|) '' Set.Ioo (0 : ℝ) 1 :=
      ⟨x, ⟨hx_pos, hx_lt⟩, rfl⟩
    have hle : |iteratedDeriv m (fun t : ℝ ↦ t⁻¹) x| ≤ B := hB hmem
    have hfact : (1 : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
    have hpow_ge : 2 * B' ≤ x ^ (-1 - (m : ℤ)) := by
      have hx_inv : x⁻¹ = 2 * B' := by
        dsimp only [x]
        rw [inv_inv]
      have hexp : (-1 - (m : ℤ)) = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, hx_inv]
      have hge1 : 1 ≤ 2 * B' := by linarith
      exact le_self_pow₀ hge1 (Nat.succ_ne_zero m)
    have hval_ge : 2 * B' ≤ |iteratedDeriv m (fun t : ℝ ↦ t⁻¹) x| := by
      rw [hformula, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (zpow_nonneg hx_pos.le _)]
      calc
        2 * B' = 1 * (2 * B') := by ring
        _ ≤ (m.factorial : ℝ) * x ^ (-1 - (m : ℤ)) :=
          mul_le_mul hfact hpow_ge (by positivity) (Nat.cast_nonneg _)
    linarith [le_max_left B 1]

end ErrataCounterexamples

end Papers.arxiv_2609_15831

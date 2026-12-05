module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mujahid Abbas, Alemayehu G. Negash, Meaza
   F. Bogale, "Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces",
   arXiv:2606.30954, https://arxiv.org/abs/2606.30954. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2606_30954.Definitions
public import Papers.arxiv_2606_30954.ShiftExample

import PaperLib.Topology.FixedPoint.Edelstein
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-!
# Source Discrepancy Counterexamples for `arXiv:2606.30954`

Compiling Lean 4 counterexamples on genuine carriers satisfying all standing and local hypotheses
of Abbas–Negash–Bogale (`arXiv:2606.30954`) for the two source discrepancies documented in
`README.md#formalization-notes`:

1. **Non-periodic iterate theorem**:
   - **Failure of the exact formula $\lambda_n = \frac{s q^n}{1 - s q^n}$**: on the $4$-point
     complete metric space `(Fin 4, fourPtSharpDist)` ($s = 1$, $|X| = 4 \ge 3$), the map
     `fourPtShiftMap` ($0 \mapsto 1 \mapsto 2 \mapsto 3 \mapsto 3$) has no periodic points of
     prime period $2$ and is an MCPT with $q = 1 / 3$ (`isMCPTWith_fourPtSharpDist`), so
     $s q^2 = 1 / 9 < 1 / 2 < 1$, yet at $n = 2$ and $x = 0$,
     $d(f^2(0), f^4(0)) = 1 > \frac{31}{32} = \frac{s q^2}{1 - s q^2} d(0, f^2(0))$
     (`not_isGraphicContractionWith_lambda_fourPtShiftMap_sq`).
   - **Failure of the threshold $s q^n < 1$ alone**: on `(Fin 4, fourPtThresholdDist)` ($s = 1$,
     $|X| = 4 \ge 3$), `fourPtShiftMap` is an MCPT with $q = 10 / 11$
     (`isMCPTWith_fourPtThresholdDist`), so $s q^2 = 100 / 121 < 1$, yet
     $d(f^2(0), f^4(0)) = 1 = d(0, f^2(0))$, so `fourPtShiftMap^[2]` is not a graphic
     contraction for any constant $\lambda \in [0, 1)$
     (`not_isGraphicContraction_fourPtShiftMap_sq`).
  2. **Shift-map Claim 3**:
   - At $p = 3$, `shiftMap` fails to be an MCPT on `(ℕ, shiftBMetric 3)` because on the pairwise
     distinct triple $(0, 1, 3)$,
     $P(f(0), f(1), f(3)) = P(0, 0, 2) = 2 \cdot 14^3 = 5488 > 5375 = 2 \cdot 10^3 + 15^3$
     (`not_isMCPT_shiftBMetric_three`).

## Main declarations

- `Papers.arxiv_2606_30954.fourPtSharpDist`,
  `Papers.arxiv_2606_30954.isBMetric_one_fourPtSharpDist`,
  `Papers.arxiv_2606_30954.isComplete_fourPtSharpDist`,
  `Papers.arxiv_2606_30954.fourPtShiftMap`,
  `Papers.arxiv_2606_30954.minimalPeriod_ne_two_fourPtShiftMap`,
  `Papers.arxiv_2606_30954.isMCPTWith_fourPtSharpDist`,
  `Papers.arxiv_2606_30954.not_isGraphicContractionWith_lambda_fourPtShiftMap_sq`.
- `Papers.arxiv_2606_30954.fourPtThresholdDist`,
  `Papers.arxiv_2606_30954.isBMetric_one_fourPtThresholdDist`,
  `Papers.arxiv_2606_30954.isComplete_fourPtThresholdDist`,
  `Papers.arxiv_2606_30954.isMCPTWith_fourPtThresholdDist`,
  `Papers.arxiv_2606_30954.not_isGraphicContraction_fourPtShiftMap_sq`.
- `Papers.arxiv_2606_30954.not_isMCPT_shiftBMetric_three`.

## Source correspondence

- `\label{thm:main_nonperiodic}` counterexamples:
  `not_isGraphicContractionWith_lambda_fourPtShiftMap_sq`,
  `not_isGraphicContraction_fourPtShiftMap_sq`.
- `\label{ex:shift_map}` Claim 3 counterexample at $p = 3$: `not_isMCPT_shiftBMetric_three`.

## Formalization Notes

Documents and refutes the exact formula $\lambda_n = \frac{s q^n}{1 - s q^n}$ and threshold
$s q^n < 1$ in `\label{thm:main_nonperiodic}` and the unguarded $p \ge 1$ Claim 3 in
`\label{ex:shift_map}`.
-/

@[expose] public section

namespace Papers.arxiv_2606_30954

open BMetric Function Set

/-! ### Counterexamples to `\label{thm:main_nonperiodic}` on Complete 4-Point Metric Spaces -/

section MainNonperiodicCounterexamples

/-- The $4$-point finite-orbit map $f : \mathrm{Fin}\ 4 \to \mathrm{Fin}\ 4$ sending
$0 \mapsto 1 \mapsto 2 \mapsto 3 \mapsto 3$. -/
def fourPtShiftMap : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 3

/-- Definitional unfolding of `fourPtShiftMap`. -/
lemma fourPtShiftMap_def (x : Fin 4) :
    fourPtShiftMap x = match x with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 := by
  fin_cases x <;> rfl

/-- `fourPtShiftMap` has no periodic points of prime period $2$. -/
theorem minimalPeriod_ne_two_fourPtShiftMap (x : Fin 4) :
    minimalPeriod fourPtShiftMap x ≠ 2 := by
  intro h2
  have hper := (Function.minimalPeriod_eq_two_iff.mp h2).1
  have hne := (Function.minimalPeriod_eq_two_iff.mp h2).2
  fin_cases x <;> simp_all [fourPtShiftMap_def]

/-- Metric on `Fin 4` with $d(2, 3) = 1$, $d(1, 2) = d(1, 3) = 5 / 2$, and
$d(0, 1) = d(0, 2) = d(0, 3) = 31 / 4$. -/
noncomputable def fourPtSharpDist (x y : Fin 4) : ℝ :=
  if x = y then 0
  else if x = 0 ∨ y = 0 then 31 / 4
  else if x = 1 ∨ y = 1 then 5 / 2
  else 1

/-- Definitional unfolding of `fourPtSharpDist`. -/
lemma fourPtSharpDist_def (x y : Fin 4) :
    fourPtSharpDist x y =
      if x = y then 0
      else if x = 0 ∨ y = 0 then 31 / 4
      else if x = 1 ∨ y = 1 then 5 / 2
      else 1 := rfl

/-- `fourPtSharpDist` is a metric (`IsBMetric 1`) on `Fin 4`. -/
theorem isBMetric_one_fourPtSharpDist : IsBMetric 1 fourPtSharpDist := by
  refine isBMetric_one_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [fourPtSharpDist_def] <;> norm_num
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [fourPtSharpDist_def]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [fourPtSharpDist_def]
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [fourPtSharpDist_def] <;> norm_num

/-- `(Fin 4, fourPtSharpDist)` is a complete $b$-metric space. -/
theorem isComplete_fourPtSharpDist : IsComplete fourPtSharpDist := by
  intro u hu
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  have hev : ∀ n ≥ N, u n = u N := by
    intro n hn
    have hlt := hN n hn N le_rfl
    generalize u n = a, u N = b at hlt ⊢
    fin_cases a <;> fin_cases b <;> simp_all [fourPtSharpDist_def] <;> norm_num at hlt
  refine ⟨u N, ?_⟩
  rw [convergesTo_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  simp [hev n hn, fourPtSharpDist_def]

/-- `fourPtShiftMap` is an MCPT on `(Fin 4, fourPtSharpDist)` with contraction constant
$q = 1 / 3$. -/
theorem isMCPTWith_fourPtSharpDist : IsMCPTWith fourPtSharpDist (1 / 3) fourPtShiftMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [bTrianglePerimeter_apply, fourPtSharpDist_def, fourPtShiftMap_def] <;>
    norm_num

/-- Counterexample refuting the exact coefficient $\lambda_n = \frac{s q^n}{1 - s q^n}$ in
`\label{thm:main_nonperiodic}`: on the complete $4$-point metric space `(Fin 4, fourPtSharpDist)`
($s = 1$, $|\mathrm{Fin}\ 4| = 4 \ge 3$), `fourPtShiftMap` is an MCPT with $q = 1 / 3$ and no
2-cycle, so $s q^2 = 1 / 9 < 1 / 2 < 1$, yet `fourPtShiftMap^[2]` fails to be a graphic
contraction with coefficient $\lambda_2 = \frac{s q^2}{1 - s q^2} = \frac{1}{8}$. -/
theorem not_isGraphicContractionWith_lambda_fourPtShiftMap_sq :
    1 * ((1 / 3 : ℝ) ^ 2) < 1 ∧
      ¬ IsGraphicContractionWith fourPtSharpDist
          (1 * ((1 / 3 : ℝ) ^ 2) / (1 - 1 * ((1 / 3 : ℝ) ^ 2))) (fourPtShiftMap^[2]) := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have h0 := h.bound 0
  simp [fourPtSharpDist_def, fourPtShiftMap_def] at h0
  norm_num at h0

/-- Metric on `Fin 4` with $d(2, 3) = 1$, $d(1, 2) = d(1, 3) = 3 / 4$, and
$d(0, 1) = d(0, 2) = d(0, 3) = 1$. -/
noncomputable def fourPtThresholdDist (x y : Fin 4) : ℝ :=
  if x = y then 0
  else if x = 0 ∨ y = 0 then 1
  else if x = 1 ∨ y = 1 then 3 / 4
  else 1

/-- Definitional unfolding of `fourPtThresholdDist`. -/
lemma fourPtThresholdDist_def (x y : Fin 4) :
    fourPtThresholdDist x y =
      if x = y then 0
      else if x = 0 ∨ y = 0 then 1
      else if x = 1 ∨ y = 1 then 3 / 4
      else 1 := rfl

/-- `fourPtThresholdDist` is a metric (`IsBMetric 1`) on `Fin 4`. -/
theorem isBMetric_one_fourPtThresholdDist : IsBMetric 1 fourPtThresholdDist := by
  refine isBMetric_one_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [fourPtThresholdDist_def] <;> norm_num
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [fourPtThresholdDist_def]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [fourPtThresholdDist_def]
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [fourPtThresholdDist_def] <;> norm_num

/-- `(Fin 4, fourPtThresholdDist)` is a complete $b$-metric space. -/
theorem isComplete_fourPtThresholdDist : IsComplete fourPtThresholdDist := by
  intro u hu
  obtain ⟨N, hN⟩ := hu (1 / 2) (by norm_num)
  have hev : ∀ n ≥ N, u n = u N := by
    intro n hn
    have hlt := hN n hn N le_rfl
    generalize u n = a, u N = b at hlt ⊢
    fin_cases a <;> fin_cases b <;> simp_all [fourPtThresholdDist_def] <;> norm_num at hlt
  refine ⟨u N, ?_⟩
  rw [convergesTo_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  simp [hev n hn, fourPtThresholdDist_def]

/-- `fourPtShiftMap` is an MCPT on `(Fin 4, fourPtThresholdDist)` with contraction constant
$q = 10 / 11$. -/
theorem isMCPTWith_fourPtThresholdDist :
    IsMCPTWith fourPtThresholdDist (10 / 11) fourPtShiftMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [bTrianglePerimeter_apply, fourPtThresholdDist_def, fourPtShiftMap_def] <;>
    norm_num

/-- Counterexample refuting the threshold $s q^n < 1$ in `\label{thm:main_nonperiodic}`: on the
complete $4$-point metric space `(Fin 4, fourPtThresholdDist)` ($s = 1$,
$|\mathrm{Fin}\ 4| = 4 \ge 3$), `fourPtShiftMap` is an MCPT with $q = 10 / 11$ and no 2-cycle,
so $s q^2 = 100 / 121 < 1$, yet `fourPtShiftMap^[2]` is not a graphic contraction for any
$\lambda \in [0, 1)$. -/
theorem not_isGraphicContraction_fourPtShiftMap_sq :
    1 * ((10 / 11 : ℝ) ^ 2) < 1 ∧
      ¬ IsGraphicContraction fourPtThresholdDist (fourPtShiftMap^[2]) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨lam, _, hlam1, hbound⟩
  have h0 := hbound 0
  simp [fourPtThresholdDist_def, fourPtShiftMap_def] at h0
  linarith

end MainNonperiodicCounterexamples

/-! ### Counterexample to `\label{ex:shift_map}` Claim 3 at $p = 3$ -/

section ShiftExampleCounterexample

/-- At $p = 3$, `shiftMap` is not an MCPT on `(ℕ, shiftBMetric 3)`: on the distinct triple
$(0, 1, 3)$, $P(f(0), f(1), f(3)) = P(0, 0, 2) = 5488 > 5375 = P(0, 1, 3)$. -/
theorem not_isMCPT_shiftBMetric_three : ¬ IsMCPT (shiftBMetric 3) shiftMap := by
  rintro ⟨q, _, hq1, hbound⟩
  have h013 := hbound (by decide : (0 : ℕ) ≠ 1) (by decide : (1 : ℕ) ≠ 3) (by decide : (0 : ℕ) ≠ 3)
  simp only [bTrianglePerimeter_apply, shiftBMetric_apply, shiftMap_apply, shiftDist_def] at h013
  norm_num at h013
  linarith

end ShiftExampleCounterexample

end Papers.arxiv_2606_30954

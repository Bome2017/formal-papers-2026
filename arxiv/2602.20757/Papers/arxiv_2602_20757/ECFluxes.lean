module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.EntropyAndSymmetrization
public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencilOrder

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Entropy Conservative Numerical Fluxes and Central Difference Operators

Formalization of Section 4.1 (second-order and `2p`-th order LeFloch--Mercier--Rohde entropy
conservative fluxes and semi-discrete entropy conservation) and Appendix D (second- and
fourth-order central difference formulas) of `cas-sc-main.tex`
(`arXiv:2602.20757v2`) under standard Lean axioms.

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 4 (`\label{sec:semi_discrete}`, `\eqref{eq:semi-discrete_fd}`), Section 4.1
  (`\eqref{eq:consrvative_flux_x}`--`\eqref{eq:4thorder_numflux_x}`), and Appendix D
  (`\label{appendix:central}`).
-/

public section

namespace Papers.arxiv_2602_20757

open NumericalAnalysis NumericalAnalysis.SummationByParts
open scoped Matrix Topology

section SwapSymmetry

/-- Index involution on `Fin 10` exchanging `x`- and `y`-components (`1 ↔ 2` and `6 ↔ 7`). -/
def swapIdx (i : Fin 10) : Fin 10 :=
  match i.1 with | 1 => 2 | 2 => 1 | 6 => 7 | 7 => 6 | _ => i

theorem swapIdx_apply (i : Fin 10) :
    swapIdx i = match i.1 with | 1 => 2 | 2 => 1 | 6 => 7 | 7 => 6 | _ => i := by rfl

@[simp] theorem swapIdx_zero : swapIdx 0 = 0 := by rfl
@[simp] theorem swapIdx_one : swapIdx 1 = 2 := by rfl
@[simp] theorem swapIdx_two : swapIdx 2 = 1 := by rfl
@[simp] theorem swapIdx_three : swapIdx 3 = 3 := by rfl
@[simp] theorem swapIdx_four : swapIdx 4 = 4 := by rfl
@[simp] theorem swapIdx_five : swapIdx 5 = 5 := by rfl
@[simp] theorem swapIdx_six : swapIdx 6 = 7 := by rfl
@[simp] theorem swapIdx_seven : swapIdx 7 = 6 := by rfl
@[simp] theorem swapIdx_eight : swapIdx 8 = 8 := by rfl
@[simp] theorem swapIdx_nine : swapIdx 9 = 9 := by rfl

@[simp] theorem swapIdx_swapIdx (i : Fin 10) : swapIdx (swapIdx i) = i := by
  fin_cases i <;> simp

/-- Coordinate swap operator on state vectors exchanging `(ρ v_x, B_x)` with `(ρ v_y, B_y)`. -/
def swapXY (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦ U (swapIdx i)

@[simp] theorem swapXY_apply (U : Fin 10 → ℝ) (i : Fin 10) : swapXY U i = U (swapIdx i) := by rfl

@[simp] theorem swapXY_swapXY (U : Fin 10 → ℝ) : swapXY (swapXY U) = U := by ext i; simp

private lemma pPerp_swapXY (U : Fin 10 → ℝ) : pPerp (swapXY U) = pPerp U := by simp; ring
private lemma betaPerp_swapXY (U : Fin 10 → ℝ) : betaPerp (swapXY U) = betaPerp U := by
  simp only [betaPerp_apply, swapXY_apply, swapIdx_zero, pPerp_swapXY]
private lemma betaPar_swapXY (U : Fin 10 → ℝ) : betaPar (swapXY U) = betaPar U := by
  simp only [betaPar_apply, swapXY_apply, swapIdx_zero, swapIdx_four]
private lemma velSq_swapXY (U : Fin 10 → ℝ) : velSq (swapXY U) = velSq U := by simp; ring
private lemma magSq_swapXY (U : Fin 10 → ℝ) : magSq (swapXY U) = magSq U := by simp; ring
private lemma specificEntropy_swapXY (U : Fin 10 → ℝ) :
    specificEntropy (swapXY U) = specificEntropy U := by
  simp only [specificEntropy_apply, swapXY_apply, swapIdx_zero, swapIdx_four, pPerp_swapXY]
private lemma entropyFun_swapXY (U : Fin 10 → ℝ) : entropyFun (swapXY U) = entropyFun U := by
  simp only [entropyFun_apply, swapXY_apply, swapIdx_zero, specificEntropy_swapXY]

theorem isPositiveState_swapXY {U : Fin 10 → ℝ} :
    IsPositiveState (swapXY U) ↔ IsPositiveState U := by
  simp only [isPositiveState_iff, swapXY_apply, swapIdx_zero, swapIdx_four, pPerp_swapXY]

theorem swapXY_dotProduct (u v : Fin 10 → ℝ) : swapXY u ⬝ᵥ swapXY v = u ⬝ᵥ v := by
  simp only [dotProduct, sum_fin10, swapXY_apply, swapIdx_zero, swapIdx_one, swapIdx_two,
    swapIdx_three, swapIdx_four, swapIdx_five, swapIdx_six, swapIdx_seven, swapIdx_eight,
    swapIdx_nine]; ring

theorem swapXY_entropyVar (U : Fin 10 → ℝ) : swapXY (entropyVar U) = entropyVar (swapXY U) := by
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, swapXY_apply, swapIdx_zero, swapIdx_one, swapIdx_two,
      swapIdx_three, swapIdx_four, swapIdx_five, swapIdx_six, swapIdx_seven, swapIdx_eight,
      swapIdx_nine, entropyVar_zero, entropyVar_one, entropyVar_two, entropyVar_three,
      entropyVar_four, entropyVar_five, entropyVar_six, entropyVar_seven, entropyVar_eight,
      entropyVar_nine, vx_apply, vy_apply, vz_apply, specificEntropy_swapXY, betaPerp_swapXY,
      betaPar_swapXY, velSq_swapXY]

theorem swapXY_phiGodunov (U : Fin 10 → ℝ) : phiGodunov (swapXY U) = phiGodunov U := by
  simp only [phiGodunov_apply, vDotB_apply, swapXY_apply, swapIdx_zero, swapIdx_one, swapIdx_two,
    swapIdx_three, swapIdx_six, swapIdx_seven, swapIdx_eight, pPerp_swapXY]; ring

theorem swapXY_fluxX_eq_fluxY (ch : ℝ) (U : Fin 10 → ℝ) :
    swapXY (fluxX ch (swapXY U)) = fluxY ch U := by ext i; fin_cases i <;> simp <;> ring

theorem swapXY_potentialX_eq_potentialY (ch : ℝ) (U : Fin 10 → ℝ) :
    potentialX ch (swapXY U) = potentialY ch U := by
  simp only [potentialX_apply, potentialY_apply, vx_apply, vy_apply, swapXY_apply, swapIdx_zero,
    swapIdx_one, swapIdx_six, swapIdx_nine, betaPerp_swapXY, magSq_swapXY]

theorem swapXY_entropyFluxX_eq_entropyFluxY (U : Fin 10 → ℝ) :
    entropyFluxX (swapXY U) = entropyFluxY U := by
  simp only [entropyFluxX_apply, entropyFluxY_apply, vx_apply, vy_apply, swapXY_apply,
    swapIdx_zero, swapIdx_one, entropyFun_swapXY]

end SwapSymmetry

section SecondOrderECFluxes

/-- Second-order entropy conservative `x`-flux `\tilde{f}_x` (`cas-sc-main.tex:633-639`);
components `0..9` match `(1)..(10)`. -/
noncomputable def ecFluxX (ch : ℝ) (UL UR : Fin 10 → ℝ) : Fin 10 → ℝ :=
  let bpBar := (betaPerp UL + betaPerp UR) / 2
  let vxBar := (vx UL + vx UR) / 2; let vyBar := (vy UL + vy UR) / 2
  let vzBar := (vz UL + vz UR) / 2; let magSqBar := (magSq UL + magSq UR) / 2
  let bxBar := (UL 6 + UR 6) / 2; let byBar := (UL 7 + UR 7) / 2; let bzBar := (UL 8 + UR 8) / 2
  let bpVxBar := (betaPerp UL * vx UL + betaPerp UR * vx UR) / 2
  let f0 := Real.logarithmicMean (UL 0) (UR 0) * vxBar
  let f1 := ((UL 0 + UR 0) / 2) / bpBar + vxBar * f0 + (1 / 2 : ℝ) * magSqBar - bxBar * bxBar
  let f2 := vyBar * f0 - bxBar * byBar; let f3 := vzBar * f0 - bxBar * bzBar
  let f4 := f0 / Real.logarithmicMean (betaPar UL) (betaPar UR)
  let f6 := ch * ((UL 9 * betaPerp UL + UR 9 * betaPerp UR) / 2) / bpBar
  let f7 := (1 / bpBar) * (bpVxBar * byBar -
    ((betaPerp UL * vy UL + betaPerp UR * vy UR) / 2) * bxBar)
  let f8 := (1 / bpBar) * (bpVxBar * bzBar -
    ((betaPerp UL * vz UL + betaPerp UR * vz UR) / 2) * bxBar)
  let f9 := ch * bxBar
  let f5 := (1 / 2 : ℝ) * (2 / Real.logarithmicMean (betaPerp UL) (betaPerp UR) -
    (velSq UL + velSq UR) / 2) * f0 + vxBar * f1 + vyBar * f2 + vzBar * f3 + f4 / 2 +
    bxBar * f6 + byBar * f7 + bzBar * f8 - (1 / 2 : ℝ) * vxBar * magSqBar +
    (vxBar * bxBar + vyBar * byBar + vzBar * bzBar) * bxBar
  fun i ↦ match i.1 with
    | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4
    | 5 => f5 | 6 => f6 | 7 => f7 | 8 => f8 | _ => f9

/-- Second-order entropy conservative `y`-flux `\tilde{f}_y` (`cas-sc-main.tex:641`). -/
noncomputable def ecFluxY (ch : ℝ) (UL UR : Fin 10 → ℝ) : Fin 10 → ℝ :=
  swapXY (ecFluxX ch (swapXY UL) (swapXY UR))

theorem ecFluxY_def (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxY ch UL UR = swapXY (ecFluxX ch (swapXY UL) (swapXY UR)) := by rfl

@[simp] theorem ecFluxX_zero (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxX ch UL UR 0 = Real.logarithmicMean (UL 0) (UR 0) * ((vx UL + vx UR) / 2) := by rfl

@[simp] theorem ecFluxX_one (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxX ch UL UR 1 = ((UL 0 + UR 0) / 2) / ((betaPerp UL + betaPerp UR) / 2) +
      ((vx UL + vx UR) / 2) * ecFluxX ch UL UR 0 +
      (1 / 2 : ℝ) * ((magSq UL + magSq UR) / 2) - ((UL 6 + UR 6) / 2) * ((UL 6 + UR 6) / 2) :=
  by rfl

@[simp] theorem ecFluxX_two (ch : ℝ) (UL UR : Fin 10 → ℝ) : ecFluxX ch UL UR 2 =
    ((vy UL + vy UR) / 2) * ecFluxX ch UL UR 0 - ((UL 6 + UR 6) / 2) * ((UL 7 + UR 7) / 2) :=
  by rfl

@[simp] theorem ecFluxX_three (ch : ℝ) (UL UR : Fin 10 → ℝ) : ecFluxX ch UL UR 3 =
    ((vz UL + vz UR) / 2) * ecFluxX ch UL UR 0 - ((UL 6 + UR 6) / 2) * ((UL 8 + UR 8) / 2) :=
  by rfl

@[simp] theorem ecFluxX_four (ch : ℝ) (UL UR : Fin 10 → ℝ) : ecFluxX ch UL UR 4 =
    ecFluxX ch UL UR 0 / Real.logarithmicMean (betaPar UL) (betaPar UR) := by rfl

@[simp] theorem ecFluxX_six (ch : ℝ) (UL UR : Fin 10 → ℝ) : ecFluxX ch UL UR 6 =
    ch * ((UL 9 * betaPerp UL + UR 9 * betaPerp UR) / 2) / ((betaPerp UL + betaPerp UR) / 2) :=
  by rfl

@[simp] theorem ecFluxX_seven (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxX ch UL UR 7 = (1 / ((betaPerp UL + betaPerp UR) / 2)) *
      (((betaPerp UL * vx UL + betaPerp UR * vx UR) / 2) * ((UL 7 + UR 7) / 2) -
        ((betaPerp UL * vy UL + betaPerp UR * vy UR) / 2) * ((UL 6 + UR 6) / 2)) := by rfl

@[simp] theorem ecFluxX_eight (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxX ch UL UR 8 = (1 / ((betaPerp UL + betaPerp UR) / 2)) *
      (((betaPerp UL * vx UL + betaPerp UR * vx UR) / 2) * ((UL 8 + UR 8) / 2) -
        ((betaPerp UL * vz UL + betaPerp UR * vz UR) / 2) * ((UL 6 + UR 6) / 2)) := by rfl

@[simp] theorem ecFluxX_nine (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxX ch UL UR 9 = ch * ((UL 6 + UR 6) / 2) := by rfl

@[simp] theorem ecFluxX_five (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxX ch UL UR 5 = (1 / 2 : ℝ) *
      (2 / Real.logarithmicMean (betaPerp UL) (betaPerp UR) - (velSq UL + velSq UR) / 2) *
        ecFluxX ch UL UR 0 +
      ((vx UL + vx UR) / 2) * ecFluxX ch UL UR 1 + ((vy UL + vy UR) / 2) * ecFluxX ch UL UR 2 +
      ((vz UL + vz UR) / 2) * ecFluxX ch UL UR 3 + ecFluxX ch UL UR 4 / 2 +
      ((UL 6 + UR 6) / 2) * ecFluxX ch UL UR 6 + ((UL 7 + UR 7) / 2) * ecFluxX ch UL UR 7 +
      ((UL 8 + UR 8) / 2) * ecFluxX ch UL UR 8 -
      (1 / 2 : ℝ) * ((vx UL + vx UR) / 2) * ((magSq UL + magSq UR) / 2) +
      (((vx UL + vx UR) / 2) * ((UL 6 + UR 6) / 2) + ((vy UL + vy UR) / 2) * ((UL 7 + UR 7) / 2) +
        ((vz UL + vz UR) / 2) * ((UL 8 + UR 8) / 2)) * ((UL 6 + UR 6) / 2) := by rfl

@[simp] theorem ecFluxY_zero (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxY ch UL UR 0 = Real.logarithmicMean (UL 0) (UR 0) * ((vy UL + vy UR) / 2) := by
  simp only [ecFluxY_def, swapXY_apply, swapIdx_zero, ecFluxX_zero, vx_apply, vy_apply, swapIdx_one]

@[simp] theorem ecFluxY_one (ch : ℝ) (UL UR : Fin 10 → ℝ) : ecFluxY ch UL UR 1 =
    ((vx UL + vx UR) / 2) * ecFluxY ch UL UR 0 - ((UL 6 + UR 6) / 2) * ((UL 7 + UR 7) / 2) := by
  simp [ecFluxY_def]; ring

@[simp] theorem ecFluxY_two (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxY ch UL UR 2 = ((UL 0 + UR 0) / 2) / ((betaPerp UL + betaPerp UR) / 2) +
      ((vy UL + vy UR) / 2) * ecFluxY ch UL UR 0 +
      (1 / 2 : ℝ) * ((magSq UL + magSq UR) / 2) - ((UL 7 + UR 7) / 2) * ((UL 7 + UR 7) / 2) := by
  conv_lhs => rw [ecFluxY_def, swapXY_apply, swapIdx_two, ecFluxX_one]
  simp only [ecFluxY_zero, ecFluxX_zero, swapXY_apply, swapIdx_zero, swapIdx_one, swapIdx_six,
    betaPerp_swapXY, magSq_swapXY, vx_apply, vy_apply]

@[simp] theorem ecFluxY_three (ch : ℝ) (UL UR : Fin 10 → ℝ) : ecFluxY ch UL UR 3 =
    ((vz UL + vz UR) / 2) * ecFluxY ch UL UR 0 - ((UL 7 + UR 7) / 2) * ((UL 8 + UR 8) / 2) := by
  conv_lhs => rw [ecFluxY_def, swapXY_apply, swapIdx_three, ecFluxX_three]
  simp only [ecFluxY_zero, ecFluxX_zero, swapXY_apply, swapIdx_zero, swapIdx_one, swapIdx_three,
    swapIdx_six, swapIdx_eight, vx_apply, vy_apply, vz_apply]

@[simp] theorem ecFluxY_four (ch : ℝ) (UL UR : Fin 10 → ℝ) : ecFluxY ch UL UR 4 =
    ecFluxY ch UL UR 0 / Real.logarithmicMean (betaPar UL) (betaPar UR) := by
  conv_lhs => rw [ecFluxY_def, swapXY_apply, swapIdx_four, ecFluxX_four]
  simp only [ecFluxY_zero, ecFluxX_zero, swapXY_apply, swapIdx_zero, swapIdx_one, betaPar_swapXY,
    vx_apply, vy_apply]

@[simp] theorem ecFluxY_six (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxY ch UL UR 6 = (1 / ((betaPerp UL + betaPerp UR) / 2)) *
      (((betaPerp UL * vy UL + betaPerp UR * vy UR) / 2) * ((UL 6 + UR 6) / 2) -
        ((betaPerp UL * vx UL + betaPerp UR * vx UR) / 2) * ((UL 7 + UR 7) / 2)) := by
  simp only [ecFluxY_def, swapXY_apply, swapIdx_six, ecFluxX_seven, swapIdx_zero, swapIdx_one,
    swapIdx_two, swapIdx_seven, betaPerp_swapXY, vx_apply, vy_apply]

@[simp] theorem ecFluxY_seven (ch : ℝ) (UL UR : Fin 10 → ℝ) : ecFluxY ch UL UR 7 =
    ch * ((UL 9 * betaPerp UL + UR 9 * betaPerp UR) / 2) / ((betaPerp UL + betaPerp UR) / 2) := by
  simp only [ecFluxY_def, swapXY_apply, swapIdx_seven, ecFluxX_six, swapIdx_nine, betaPerp_swapXY]

@[simp] theorem ecFluxY_eight (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxY ch UL UR 8 = (1 / ((betaPerp UL + betaPerp UR) / 2)) *
      (((betaPerp UL * vy UL + betaPerp UR * vy UR) / 2) * ((UL 8 + UR 8) / 2) -
        ((betaPerp UL * vz UL + betaPerp UR * vz UR) / 2) * ((UL 7 + UR 7) / 2)) := by
  simp only [ecFluxY_def, swapXY_apply, swapIdx_eight, ecFluxX_eight, swapIdx_zero, swapIdx_one,
    swapIdx_three, swapIdx_six, betaPerp_swapXY, vx_apply, vy_apply, vz_apply]

@[simp] theorem ecFluxY_nine (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxY ch UL UR 9 = ch * ((UL 7 + UR 7) / 2) := by
  simp only [ecFluxY_def, swapXY_apply, swapIdx_nine, ecFluxX_nine, swapIdx_six]

@[simp] theorem ecFluxY_five (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecFluxY ch UL UR 5 = (1 / 2 : ℝ) *
      (2 / Real.logarithmicMean (betaPerp UL) (betaPerp UR) - (velSq UL + velSq UR) / 2) *
        ecFluxY ch UL UR 0 +
      ((vx UL + vx UR) / 2) * ecFluxY ch UL UR 1 + ((vy UL + vy UR) / 2) * ecFluxY ch UL UR 2 +
      ((vz UL + vz UR) / 2) * ecFluxY ch UL UR 3 + ecFluxY ch UL UR 4 / 2 +
      ((UL 6 + UR 6) / 2) * ecFluxY ch UL UR 6 + ((UL 7 + UR 7) / 2) * ecFluxY ch UL UR 7 +
      ((UL 8 + UR 8) / 2) * ecFluxY ch UL UR 8 -
      (1 / 2 : ℝ) * ((vy UL + vy UR) / 2) * ((magSq UL + magSq UR) / 2) +
      (((vx UL + vx UR) / 2) * ((UL 6 + UR 6) / 2) + ((vy UL + vy UR) / 2) * ((UL 7 + UR 7) / 2) +
        ((vz UL + vz UR) / 2) * ((UL 8 + UR 8) / 2)) * ((UL 7 + UR 7) / 2) := by
  have hY (k : Fin 10) : ecFluxX ch (swapXY UL) (swapXY UR) k =
      ecFluxY ch UL UR (swapIdx k) := by rw [ecFluxY_def, swapXY_apply, swapIdx_swapIdx]
  conv_lhs => rw [ecFluxY_def, swapXY_apply, swapIdx_five, ecFluxX_five]
  simp only [hY, swapIdx_zero, swapIdx_one, swapIdx_two, swapIdx_three, swapIdx_four, swapIdx_six,
    swapIdx_seven, swapIdx_eight, swapXY_apply, betaPerp_swapXY, velSq_swapXY, magSq_swapXY,
    vx_apply, vy_apply, vz_apply]; ring

theorem ecFluxX_consistent (ch : ℝ) :
    IsConsistentFlux {U | IsPositiveState U} (fluxX ch) (ecFluxX ch) := by
  intro U hU
  obtain ⟨hρ, h4, hp⟩ := isPositiveState_iff.mp hU
  have hlρ := Real.logarithmicMean_self hρ.le
  have hbp0 : 0 ≤ betaPerp U := by rw [betaPerp_apply]; exact div_nonneg hρ.le hp.le
  have hba0 : 0 ≤ betaPar U := by rw [betaPar_apply]; exact div_nonneg hρ.le h4.le
  have hlbp := Real.logarithmicMean_self hbp0
  have hlba := Real.logarithmicMean_self hba0
  have hce : cglEnergy U = pPerp U + (1 / 2 : ℝ) * (U 0 * velSq U) + (1 / 2 : ℝ) * magSq U +
      (1 / 2 : ℝ) * U 4 := by rw [cglEnergy_eq, pPerp_def]; ring
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, ecFluxX_zero, ecFluxX_one, ecFluxX_two, ecFluxX_three,
      ecFluxX_four, ecFluxX_five, ecFluxX_six, ecFluxX_seven, ecFluxX_eight, ecFluxX_nine,
      fluxX_zero, fluxX_one, fluxX_two, fluxX_three, fluxX_four, fluxX_five, fluxX_six,
      fluxX_seven, fluxX_eight, fluxX_nine] <;>
    (try rw [hlρ]) <;> (try rw [hlbp]) <;> (try rw [hlba]) <;>
    simp only [hce, betaPerp_apply, betaPar_apply, add_self_div_two, vDotB_apply, velSq_apply,
      magSq_apply, vx_apply, vy_apply, vz_apply] <;> field_simp [hρ.ne', h4.ne', hp.ne'] <;> ring

theorem ecFluxY_consistent (ch : ℝ) :
    IsConsistentFlux {U | IsPositiveState U} (fluxY ch) (ecFluxY ch) := by
  intro U hU
  rw [ecFluxY_def, ecFluxX_consistent ch _ (isPositiveState_swapXY.mpr hU), swapXY_fluxX_eq_fluxY]

theorem ecFluxX_symm (ch : ℝ) : IsSymmetricFlux Set.univ (ecFluxX ch) := by
  intro UL _ UR _
  have hr := Real.logarithmicMean_comm (UL 0) (UR 0)
  have hbp := Real.logarithmicMean_comm (betaPerp UL) (betaPerp UR)
  have hba := Real.logarithmicMean_comm (betaPar UL) (betaPar UR)
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, ecFluxX_zero, ecFluxX_one, ecFluxX_two, ecFluxX_three,
      ecFluxX_four, ecFluxX_five, ecFluxX_six, ecFluxX_seven, ecFluxX_eight, ecFluxX_nine] <;>
    (try rw [hr]) <;> (try rw [hbp]) <;> (try rw [hba]) <;> ring

theorem ecFluxY_symm (ch : ℝ) : IsSymmetricFlux Set.univ (ecFluxY ch) := by
  intro UL _ UR _; rw [ecFluxY_def, ecFluxY_def, ecFluxX_symm ch _ trivial _ trivial]

end SecondOrderECFluxes

section JumpAndEntropyConservation

private lemma specificEntropy_eq_neg_logs {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    specificEntropy U = -Real.log (betaPar U) - 2 * Real.log (betaPerp U) - 2 * Real.log (U 0) := by
  obtain ⟨hρ, h4, hp⟩ := isPositiveState_iff.mp hU
  rw [specificEntropy_apply, betaPar_apply, betaPerp_apply,
    Real.log_div (mul_pos h4 (pow_pos hp 2)).ne' (pow_pos hρ 5).ne',
    Real.log_mul h4.ne' (pow_pos hp 2).ne', Real.log_pow, Real.log_pow,
    Real.log_div hρ.ne' h4.ne', Real.log_div hρ.ne' hp.ne']; push_cast; ring

/-- Godunov-modified Tadmor jump identity `\eqref{eq:consrvative_flux_x}` (`L625`). -/
theorem ecFluxX_jump (ch : ℝ) {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR) :
    (entropyVar UR - entropyVar UL) ⬝ᵥ ecFluxX ch UL UR =
      (potentialX ch UR - potentialX ch UL) -
        (phiGodunov UR - phiGodunov UL) * ((UL 6 + UR 6) / 2) := by
  obtain ⟨hρL, h4L, hpL⟩ := isPositiveState_iff.mp hL
  obtain ⟨hρR, h4R, hpR⟩ := isPositiveState_iff.mp hR
  have hbpL : 0 < betaPerp UL := by rw [betaPerp_apply]; exact div_pos hρL hpL
  have hbpR : 0 < betaPerp UR := by rw [betaPerp_apply]; exact div_pos hρR hpR
  have hbaL : 0 < betaPar UL := by rw [betaPar_apply]; exact div_pos hρL h4L
  have hbaR : 0 < betaPar UR := by rw [betaPar_apply]; exact div_pos hρR h4R
  have hdiv : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Real.log b - Real.log a = (b - a) / Real.logarithmicMean a b := fun {a b} ha hb ↦
    eq_div_of_mul_eq (Real.logarithmicMean_pos ha hb).ne'
      (by linarith [Real.logarithmicMean_mul_sub_log ha hb])
  have hphiL : phiGodunov UL = 2 * betaPerp UL * vDotB UL := by
    rw [phiGodunov_apply, betaPerp_apply]; ring
  have hphiR : phiGodunov UR = 2 * betaPerp UR * vDotB UR := by
    rw [phiGodunov_apply, betaPerp_apply]; ring
  simp only [dotProduct, Pi.sub_apply, sum_fin10, entropyVar_zero, entropyVar_one, entropyVar_two,
    entropyVar_three, entropyVar_four, entropyVar_five, entropyVar_six, entropyVar_seven,
    entropyVar_eight, entropyVar_nine, ecFluxX_zero, ecFluxX_one, ecFluxX_two, ecFluxX_three,
    ecFluxX_four, ecFluxX_five, ecFluxX_six, ecFluxX_seven, ecFluxX_eight, ecFluxX_nine,
    potentialX_apply, hphiL, hphiR, vDotB_apply, magSq_apply,
    specificEntropy_eq_neg_logs hL, specificEntropy_eq_neg_logs hR]
  rw [show (5 - (-Real.log (betaPar UR) - 2 * Real.log (betaPerp UR) - 2 * Real.log (UR 0)) -
      betaPerp UR * velSq UR) -
      (5 - (-Real.log (betaPar UL) - 2 * Real.log (betaPerp UL) - 2 * Real.log (UL 0)) -
      betaPerp UL * velSq UL) =
      (Real.log (betaPar UR) - Real.log (betaPar UL)) +
        2 * (Real.log (betaPerp UR) - Real.log (betaPerp UL)) +
        2 * (Real.log (UR 0) - Real.log (UL 0)) -
        betaPerp UR * velSq UR + betaPerp UL * velSq UL by ring,
    hdiv hbaL hbaR, hdiv hbpL hbpR, hdiv hρL hρR]
  simp only [velSq_apply, vx_apply, vy_apply, vz_apply]
  field_simp [(Real.logarithmicMean_pos hρL hρR).ne',
    (Real.logarithmicMean_pos hbpL hbpR).ne', (Real.logarithmicMean_pos hbaL hbaR).ne',
    (add_pos hbpL hbpR).ne']; ring

/-- Godunov-modified Tadmor jump identity `\eqref{eq:consrvative_flux_y}` (`L626`). -/
theorem ecFluxY_jump (ch : ℝ) {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR) :
    (entropyVar UR - entropyVar UL) ⬝ᵥ ecFluxY ch UL UR =
      (potentialY ch UR - potentialY ch UL) -
        (phiGodunov UR - phiGodunov UL) * ((UL 7 + UR 7) / 2) := by
  have hx := ecFluxX_jump ch (isPositiveState_swapXY.mpr hL) (isPositiveState_swapXY.mpr hR)
  have hdot : swapXY (entropyVar UR - entropyVar UL) ⬝ᵥ ecFluxX ch (swapXY UL) (swapXY UR) =
      (entropyVar UR - entropyVar UL) ⬝ᵥ ecFluxY ch UL UR := by
    rw [ecFluxY_def, ← swapXY_dotProduct (entropyVar UR - entropyVar UL) _, swapXY_swapXY]
  rw [← swapXY_entropyVar, ← swapXY_entropyVar,
    show swapXY (entropyVar UR) - swapXY (entropyVar UL) =
      swapXY (entropyVar UR - entropyVar UL) from rfl, hdot,
    swapXY_potentialX_eq_potentialY, swapXY_potentialX_eq_potentialY,
    swapXY_phiGodunov, swapXY_phiGodunov] at hx
  simpa only [swapXY_apply, swapIdx_six] using hx

/-- On any slice where `B_x = b0` is constant, `ecFluxX ch` is Tadmor entropy-conservative. -/
theorem ecFluxX_isEntropyConservative_on_const_magX (ch b0 : ℝ) :
    IsEntropyConservativeFlux {U : Fin 10 → ℝ | IsPositiveState U ∧ U 6 = b0}
      (fluxX ch) entropyFluxX entropyVar (ecFluxX ch) := by
  refine ⟨(ecFluxX_consistent ch).mono (fun _ h ↦ h.1),
    (ecFluxX_symm ch).mono (fun _ _ ↦ trivial), fun UL hL UR hR ↦ ?_⟩
  obtain ⟨hρL, h4L, hpL⟩ := isPositiveState_iff.mp hL.1
  obtain ⟨hρR, h4R, hpR⟩ := isPositiveState_iff.mp hR.1
  rw [ecFluxX_symm ch _ trivial _ trivial, ecFluxX_jump ch hR.1 hL.1, fluxPotential_apply,
    fluxPotential_apply, potentialX_eq hρL.ne' h4L.ne' hpL.ne' ch,
    potentialX_eq hρR.ne' h4R.ne' hpR.ne' ch, hL.2, hR.2]; ring

/-- On any slice where `B_y = b0` is constant, `ecFluxY ch` is Tadmor entropy-conservative. -/
theorem ecFluxY_isEntropyConservative_on_const_magY (ch b0 : ℝ) :
    IsEntropyConservativeFlux {U : Fin 10 → ℝ | IsPositiveState U ∧ U 7 = b0}
      (fluxY ch) entropyFluxY entropyVar (ecFluxY ch) := by
  refine ⟨(ecFluxY_consistent ch).mono (fun _ h ↦ h.1),
    (ecFluxY_symm ch).mono (fun _ _ ↦ trivial), fun UL hL UR hR ↦ ?_⟩
  obtain ⟨hρL, h4L, hpL⟩ := isPositiveState_iff.mp hL.1
  obtain ⟨hρR, h4R, hpR⟩ := isPositiveState_iff.mp hR.1
  rw [ecFluxY_symm ch _ trivial _ trivial, ecFluxY_jump ch hR.1 hL.1, fluxPotential_apply,
    fluxPotential_apply, potentialY_eq hρL.ne' h4L.ne' hpL.ne' ch,
    potentialY_eq hρR.ne' h4R.ne' hpR.ne' ch, hL.2, hR.2]; ring

end JumpAndEntropyConservation

section NumericalEntropyFluxes

/-- Numerical entropy flux `\tilde{q}_x(U_L, U_R)` associated with `ecFluxX`. -/
noncomputable def ecEntropyFluxX (ch : ℝ) (UL UR : Fin 10 → ℝ) : ℝ :=
  ((1 / 2 : ℝ) • (entropyVar UL + entropyVar UR)) ⬝ᵥ ecFluxX ch UL UR -
    (potentialX ch UL + potentialX ch UR) / 2 +
    ((phiGodunov UL + phiGodunov UR) / 2) * ((UL 6 + UR 6) / 2)

@[simp] theorem ecEntropyFluxX_apply (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecEntropyFluxX ch UL UR = ((1 / 2 : ℝ) • (entropyVar UL + entropyVar UR)) ⬝ᵥ
      ecFluxX ch UL UR - (potentialX ch UL + potentialX ch UR) / 2 +
      ((phiGodunov UL + phiGodunov UR) / 2) * ((UL 6 + UR 6) / 2) := by rfl

/-- Numerical entropy flux `\tilde{q}_y(U_L, U_R)` associated with `ecFluxY`. -/
noncomputable def ecEntropyFluxY (ch : ℝ) (UL UR : Fin 10 → ℝ) : ℝ :=
  ((1 / 2 : ℝ) • (entropyVar UL + entropyVar UR)) ⬝ᵥ ecFluxY ch UL UR -
    (potentialY ch UL + potentialY ch UR) / 2 +
    ((phiGodunov UL + phiGodunov UR) / 2) * ((UL 7 + UR 7) / 2)

@[simp] theorem ecEntropyFluxY_apply (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecEntropyFluxY ch UL UR = ((1 / 2 : ℝ) • (entropyVar UL + entropyVar UR)) ⬝ᵥ
      ecFluxY ch UL UR - (potentialY ch UL + potentialY ch UR) / 2 +
      ((phiGodunov UL + phiGodunov UR) / 2) * ((UL 7 + UR 7) / 2) := by rfl

theorem ecEntropyFluxY_eq_swapXY (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecEntropyFluxY ch UL UR = ecEntropyFluxX ch (swapXY UL) (swapXY UR) := by
  simp only [ecEntropyFluxY_apply, ecEntropyFluxX_apply, ecFluxY_def,
    swapXY_potentialX_eq_potentialY, swapXY_phiGodunov, swapXY_apply, swapIdx_six]
  rw [← swapXY_entropyVar, ← swapXY_entropyVar,
    show ((1 / 2 : ℝ) • (entropyVar UL + entropyVar UR)) ⬝ᵥ
      swapXY (ecFluxX ch (swapXY UL) (swapXY UR)) =
      ((1 / 2 : ℝ) • (swapXY (entropyVar UL) + swapXY (entropyVar UR))) ⬝ᵥ
        ecFluxX ch (swapXY UL) (swapXY UR) from by
      rw [← swapXY_dotProduct _ (swapXY _), swapXY_swapXY]; rfl]

theorem ecEntropyFluxX_self (ch : ℝ) {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    ecEntropyFluxX ch U U = entropyFluxX U := by
  obtain ⟨hρ, h4, hp⟩ := isPositiveState_iff.mp hU
  rw [ecEntropyFluxX_apply, ← two_smul ℝ (entropyVar U), smul_smul, ecFluxX_consistent ch U hU,
    potentialX_eq hρ.ne' h4.ne' hp.ne' ch]; norm_num; ring

theorem ecEntropyFluxY_self (ch : ℝ) {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    ecEntropyFluxY ch U U = entropyFluxY U := by
  rw [ecEntropyFluxY_eq_swapXY, ecEntropyFluxX_self ch (isPositiveState_swapXY.mpr hU),
    swapXY_entropyFluxX_eq_entropyFluxY]

theorem ecEntropyFluxX_symm (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecEntropyFluxX ch UL UR = ecEntropyFluxX ch UR UL := by
  simp only [ecEntropyFluxX_apply, add_comm (entropyVar UL), add_comm (potentialX ch UL),
    add_comm (phiGodunov UL), add_comm (UL 6)]
  rw [ecFluxX_symm ch UL trivial UR trivial]

theorem ecEntropyFluxY_symm (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    ecEntropyFluxY ch UL UR = ecEntropyFluxY ch UR UL := by
  rw [ecEntropyFluxY_eq_swapXY, ecEntropyFluxX_symm, ← ecEntropyFluxY_eq_swapXY]

theorem ecFluxX_left_pairing (ch : ℝ) {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR) :
    ecEntropyFluxX ch UL UR - entropyVar UL ⬝ᵥ ecFluxX ch UL UR =
      -potentialX ch UL + phiGodunov UL * ((UL 6 + UR 6) / 2) := by
  have hj := ecFluxX_jump ch hL hR
  rw [ecEntropyFluxX_apply, smul_dotProduct, add_dotProduct, smul_eq_mul]
  rw [sub_dotProduct] at hj; linarith

theorem ecFluxX_right_pairing (ch : ℝ) {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR) :
    ecEntropyFluxX ch UL UR - entropyVar UR ⬝ᵥ ecFluxX ch UL UR =
      -potentialX ch UR + phiGodunov UR * ((UL 6 + UR 6) / 2) := by
  rw [ecEntropyFluxX_symm, ecFluxX_symm ch UL trivial UR trivial, ecFluxX_left_pairing ch hR hL,
    add_comm (UR 6)]

theorem ecFluxY_left_pairing (ch : ℝ) {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR) :
    ecEntropyFluxY ch UL UR - entropyVar UL ⬝ᵥ ecFluxY ch UL UR =
      -potentialY ch UL + phiGodunov UL * ((UL 7 + UR 7) / 2) := by
  have hj := ecFluxY_jump ch hL hR
  rw [ecEntropyFluxY_apply, smul_dotProduct, add_dotProduct, smul_eq_mul]
  rw [sub_dotProduct] at hj; linarith

theorem ecFluxY_right_pairing (ch : ℝ) {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR) :
    ecEntropyFluxY ch UL UR - entropyVar UR ⬝ᵥ ecFluxY ch UL UR =
      -potentialY ch UR + phiGodunov UR * ((UL 7 + UR 7) / 2) := by
  rw [ecEntropyFluxY_symm, ecFluxY_symm ch UL trivial UR trivial, ecFluxY_left_pairing ch hR hL,
    add_comm (UR 7)]

end NumericalEntropyFluxes

section HigherOrderLMRFluxes

/-- LeFloch--Mercier--Rohde `(2p)`-th order weights `α_{p, r} = 2 w_{p, 1, p + r}` (`1 ≤ r ≤ p`). -/
noncomputable def lmrWeight (p r : ℕ) : ℝ :=
  if _ : 1 ≤ r ∧ r ≤ p then 2 * centeredDiffWeight p 1 ⟨p + r, by omega⟩ else 0

theorem lmrWeight_apply (p r : ℕ) : lmrWeight p r =
    if _ : 1 ≤ r ∧ r ≤ p then 2 * centeredDiffWeight p 1 ⟨p + r, by omega⟩ else 0 := by rfl

/-- Explicit fourth-order LMR weights (`4/3` at `1`, `-1/6` at `2`, `0` otherwise). -/
noncomputable def lmrWeight4 (r : ℕ) : ℝ := match r with | 1 => 4 / 3 | 2 => -1 / 6 | _ => 0

@[simp] theorem lmrWeight4_one : lmrWeight4 1 = 4 / 3 := by rfl
@[simp] theorem lmrWeight4_two : lmrWeight4 2 = -1 / 6 := by rfl

/-- Arbitrary `(2p)`-th order LMR entropy conservative `x`-flux (`cas-sc-main.tex:645`). -/
noncomputable def ecFlux2pX (ch : ℝ) (p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  ∑ r ∈ Finset.Icc 1 p, lmrWeight p r •
    ∑ s ∈ Finset.range r, ecFluxX ch (U (i - (s : ℤ)) j) (U (i - (s : ℤ) + (r : ℤ)) j)

theorem ecFlux2pX_apply (ch : ℝ) (p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    ecFlux2pX ch p U i j = ∑ r ∈ Finset.Icc 1 p, lmrWeight p r • ∑ s ∈ Finset.range r,
      ecFluxX ch (U (i - (s : ℤ)) j) (U (i - (s : ℤ) + (r : ℤ)) j) := by rfl

/-- Arbitrary `(2p)`-th order LMR entropy conservative `y`-flux (`cas-sc-main.tex:652`). -/
noncomputable def ecFlux2pY (ch : ℝ) (p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  ∑ r ∈ Finset.Icc 1 p, lmrWeight p r •
    ∑ s ∈ Finset.range r, ecFluxY ch (U i (j - (s : ℤ))) (U i (j - (s : ℤ) + (r : ℤ)))

theorem ecFlux2pY_apply (ch : ℝ) (p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    ecFlux2pY ch p U i j = ∑ r ∈ Finset.Icc 1 p, lmrWeight p r • ∑ s ∈ Finset.range r,
      ecFluxY ch (U i (j - (s : ℤ))) (U i (j - (s : ℤ) + (r : ℤ))) := by rfl

/-- Arbitrary `(2p)`-th order LMR numerical entropy flux in `x`. -/
noncomputable def ecEntropyFlux2pX (ch : ℝ) (p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 p, lmrWeight p r *
    ∑ s ∈ Finset.range r, ecEntropyFluxX ch (U (i - (s : ℤ)) j) (U (i - (s : ℤ) + (r : ℤ)) j)

theorem ecEntropyFlux2pX_apply (ch : ℝ) (p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    ecEntropyFlux2pX ch p U i j = ∑ r ∈ Finset.Icc 1 p, lmrWeight p r * ∑ s ∈ Finset.range r,
      ecEntropyFluxX ch (U (i - (s : ℤ)) j) (U (i - (s : ℤ) + (r : ℤ)) j) := by rfl

/-- Arbitrary `(2p)`-th order LMR numerical entropy flux in `y`. -/
noncomputable def ecEntropyFlux2pY (ch : ℝ) (p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 p, lmrWeight p r *
    ∑ s ∈ Finset.range r, ecEntropyFluxY ch (U i (j - (s : ℤ))) (U i (j - (s : ℤ) + (r : ℤ)))

theorem ecEntropyFlux2pY_apply (ch : ℝ) (p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    ecEntropyFlux2pY ch p U i j = ∑ r ∈ Finset.Icc 1 p, lmrWeight p r * ∑ s ∈ Finset.range r,
      ecEntropyFluxY ch (U i (j - (s : ℤ))) (U i (j - (s : ℤ) + (r : ℤ))) := by rfl

/-- Fourth-order LMR entropy conservative `x`-flux `\tilde{f}^4_x`
(`\eqref{eq:4thorder_numflux_x}`). -/
noncomputable def ecFlux4X (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  ecFlux2pX ch 2 U i j

theorem ecFlux4X_apply (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    ecFlux4X ch U i j = ecFlux2pX ch 2 U i j := by rfl

/-- Fourth-order LMR entropy conservative `y`-flux `\tilde{f}^4_y` (`cas-sc-main.tex:652`). -/
noncomputable def ecFlux4Y (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  ecFlux2pY ch 2 U i j

theorem ecFlux4Y_apply (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    ecFlux4Y ch U i j = ecFlux2pY ch 2 U i j := by rfl

end HigherOrderLMRFluxes

section AppendixDCentralDifferences

/-- Explicit five-point first-derivative centered stencil weights `[1/12, -2/3, 0, 2/3, -1/12]`
proved from `sum_centeredDiffWeight_mul_pow` (`p = 2, k = 1`). -/
theorem centeredDiffWeight_two_one :
    centeredDiffWeight 2 1 0 = 1 / 12 ∧ centeredDiffWeight 2 1 1 = -2 / 3 ∧
      centeredDiffWeight 2 1 2 = 0 ∧ centeredDiffWeight 2 1 3 = 2 / 3 ∧
      centeredDiffWeight 2 1 4 = -1 / 12 := by
  have hm := fun m (hm : m ≤ 4) ↦ sum_centeredDiffWeight_mul_pow (p := 2) (k := 1) (m := m) hm
  have hsum : ∀ f : Fin 5 → ℝ, (∑ j : Fin 5, f j) = f 0 + f 1 + f 2 + f 3 + f 4 := fun f ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl
  have hm0 := hm 0 (by omega); have hm1 := hm 1 (by omega); have hm2 := hm 2 (by omega)
  have hm3 := hm 3 (by omega); have hm4 := hm 4 (by omega)
  rw [hsum] at hm0 hm1 hm2 hm3 hm4
  simp only [centeredNodes_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_ofNat,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
    at hm0 hm1 hm2 hm3 hm4
  norm_num at hm0 hm1 hm2 hm3 hm4
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem lmrWeight_two_eq_lmrWeight4 (r : ℕ) : lmrWeight 2 r = lmrWeight4 r := by
  obtain ⟨_, _, _, h3, h4⟩ := centeredDiffWeight_two_one
  rw [lmrWeight_apply]; rcases r with _ | _ | _ | r' <;> simp [lmrWeight4, h3, h4]
  all_goals norm_num

theorem ecFlux4X_eq_explicit (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    ecFlux4X ch U i j = (4 / 3 : ℝ) • ecFluxX ch (U i j) (U (i + 1) j) -
      (1 / 6 : ℝ) • (ecFluxX ch (U (i - 1) j) (U (i + 1) j) +
        ecFluxX ch (U i j) (U (i + 2) j)) := by
  rw [ecFlux4X_apply, ecFlux2pX_apply, show Finset.Icc 1 2 = {1, 2} from rfl,
    Finset.sum_pair (by decide), lmrWeight_two_eq_lmrWeight4, lmrWeight_two_eq_lmrWeight4,
    lmrWeight4_one, lmrWeight4_two, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  rw [show i - 1 + 2 = i + 1 by ring]; module

theorem ecFlux4Y_eq_explicit (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    ecFlux4Y ch U i j = (4 / 3 : ℝ) • ecFluxY ch (U i j) (U i (j + 1)) -
      (1 / 6 : ℝ) • (ecFluxY ch (U i (j - 1)) (U i (j + 1)) +
        ecFluxY ch (U i j) (U i (j + 2))) := by
  rw [ecFlux4Y_apply, ecFlux2pY_apply, show Finset.Icc 1 2 = {1, 2} from rfl,
    Finset.sum_pair (by decide), lmrWeight_two_eq_lmrWeight4, lmrWeight_two_eq_lmrWeight4,
    lmrWeight4_one, lmrWeight4_two, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
  rw [show j - 1 + 2 = j + 1 by ring]; module

private lemma sum_centeredDiffWeight_one_eq_lmr {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (a : ℤ → E) :
    (∑ j : Fin (2 * p + 1), centeredDiffWeight p 1 j • a ((j : ℤ) - (p : ℤ))) =
      ∑ r ∈ Finset.Icc 1 p, (lmrWeight p r / 2) • (a (r : ℤ) - a (-(r : ℤ))) := by
  let g : ℕ → E := fun k ↦
    if hk : k < 2 * p + 1 then centeredDiffWeight p 1 ⟨k, hk⟩ • a ((k : ℤ) - (p : ℤ)) else 0
  have hzero : centeredDiffWeight p 1 ⟨p, by omega⟩ = 0 := by
    have hrev := centeredDiffWeight_rev p 1 ⟨p, by omega⟩
    rw [show (⟨p, by omega⟩ : Fin (2 * p + 1)).rev = ⟨p, by omega⟩ from by
      ext; simp [Fin.val_rev]; omega, pow_one] at hrev; linarith
  have hcast : (∑ j : Fin (2 * p + 1), centeredDiffWeight p 1 j • a ((j : ℤ) - (p : ℤ))) =
      ∑ k ∈ Finset.range (2 * p + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; simp [j.isLt]
  rw [hcast, show 2 * p + 1 = p + (p + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ',
    show g (p + 0) = 0 from by dsimp [g]; simp [hzero], add_zero]
  have hleft : (∑ k ∈ Finset.range p, g k) =
      ∑ r ∈ Finset.Icc 1 p, (-(lmrWeight p r / 2)) • a (-(r : ℤ)) := by
    refine Finset.sum_bij' (fun k _ ↦ p - k) (fun r _ ↦ p - r)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun _ hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun _ hk ↦ by rw [Finset.mem_range] at hk; omega)
      (fun _ hr ↦ by rw [Finset.mem_Icc] at hr; omega) (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    have hrev := centeredDiffWeight_rev p 1 ⟨p + (p - k), by omega⟩
    rw [show (⟨p + (p - k), by omega⟩ : Fin (2 * p + 1)).rev = ⟨k, by omega⟩ from by
      ext; simp [Fin.val_rev]; omega, pow_one] at hrev
    have hw : centeredDiffWeight p 1 ⟨k, by omega⟩ = -(lmrWeight p (p - k) / 2) := by
      rw [lmrWeight_apply]; split_ifs with h <;> [linarith; omega]
    dsimp [g]
    simp only [show k < 2 * p + 1 by omega, ↓reduceDIte, hw,
      show (k : ℤ) - (p : ℤ) = -((p - k : ℕ) : ℤ) by omega]
  have hright : (∑ k ∈ Finset.range p, g (p + (k + 1))) =
      ∑ r ∈ Finset.Icc 1 p, (lmrWeight p r / 2) • a (r : ℤ) := by
    refine Finset.sum_bij' (fun k _ ↦ k + 1) (fun r _ ↦ r - 1)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun _ hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun _ _ ↦ by omega) (fun _ hr ↦ by rw [Finset.mem_Icc] at hr; omega) (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    have hw : centeredDiffWeight p 1 ⟨p + (k + 1), by omega⟩ = lmrWeight p (k + 1) / 2 := by
      rw [lmrWeight_apply]; split_ifs with h <;> [ring; omega]
    dsimp [g]
    simp only [show p + (k + 1) < 2 * p + 1 by omega, ↓reduceDIte, hw]
    congr 2; ring
  rw [hleft, hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [neg_smul, smul_sub]; abel

private lemma lmr_sum_range_const {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : ℕ} (hp : 1 ≤ p) (v : G) :
    (∑ r ∈ Finset.Icc 1 p, lmrWeight p r • ∑ _ ∈ Finset.range r, v) = v := by
  have hm1 := sum_centeredDiffWeight_mul_pow (p := p) (k := 1) (m := 1) (by omega)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, ↓reduceIte] at hm1
  have hbridge := sum_centeredDiffWeight_one_eq_lmr (E := ℝ) p (fun z : ℤ ↦ (z : ℝ))
  have hlhs : (∑ j : Fin (2 * p + 1),
      centeredDiffWeight p 1 j • (((j : ℤ) - (p : ℤ) : ℤ) : ℝ)) = 1 := by
    simpa [smul_eq_mul, centeredNodes_apply] using hm1
  rw [hlhs] at hbridge
  have hsum : (∑ r ∈ Finset.Icc 1 p, lmrWeight p r * (r : ℝ)) = 1 := by
    rw [hbridge]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [smul_eq_mul, Int.cast_neg, Int.cast_natCast]; ring
  simp_rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    ← Finset.sum_smul, hsum, one_smul]

theorem ecFlux2pX_const (ch : ℝ) {p : ℕ} (hp : 1 ≤ p) {u : Fin 10 → ℝ} (hu : IsPositiveState u)
    (i j : ℤ) : ecFlux2pX ch p (fun _ _ ↦ u) i j = fluxX ch u := by
  rw [ecFlux2pX_apply]; simp_rw [ecFluxX_consistent ch u hu]; exact lmr_sum_range_const hp _

theorem ecFlux2pY_const (ch : ℝ) {p : ℕ} (hp : 1 ≤ p) {u : Fin 10 → ℝ} (hu : IsPositiveState u)
    (i j : ℤ) : ecFlux2pY ch p (fun _ _ ↦ u) i j = fluxY ch u := by
  rw [ecFlux2pY_apply]; simp_rw [ecFluxY_consistent ch u hu]; exact lmr_sum_range_const hp _

/-- `(2p)`-th order centered finite-difference `x`-derivative on a 2D uniform grid. -/
noncomputable def cdiff2pX {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (dx : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : E :=
  centeredStencilDeriv p 1 dx fun k ↦ a (i + (k : ℤ) - (p : ℤ)) j

theorem cdiff2pX_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (dx : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : cdiff2pX p dx a i j =
    centeredStencilDeriv p 1 dx fun k ↦ a (i + (k : ℤ) - (p : ℤ)) j := by rfl

/-- `(2p)`-th order centered finite-difference `y`-derivative on a 2D uniform grid. -/
noncomputable def cdiff2pY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (dy : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : E :=
  centeredStencilDeriv p 1 dy fun k ↦ a i (j + (k : ℤ) - (p : ℤ))

theorem cdiff2pY_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (dy : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : cdiff2pY p dy a i j =
    centeredStencilDeriv p 1 dy fun k ↦ a i (j + (k : ℤ) - (p : ℤ)) := by rfl

/-- Appendix D second-order central difference in `x` (`cas-sc-main.tex:1857`). -/
noncomputable def cdiff2X {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : E := (2 * dx)⁻¹ • (a (i + 1) j - a (i - 1) j)

theorem cdiff2X_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (dx : ℝ) (a : ℤ → ℤ → E)
    (i j : ℤ) : cdiff2X dx a i j = (2 * dx)⁻¹ • (a (i + 1) j - a (i - 1) j) := by rfl

/-- Appendix D second-order central difference in `y` (`cas-sc-main.tex:1857`). -/
noncomputable def cdiff2Y {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dy : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : E := (2 * dy)⁻¹ • (a i (j + 1) - a i (j - 1))

theorem cdiff2Y_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (dy : ℝ) (a : ℤ → ℤ → E)
    (i j : ℤ) : cdiff2Y dy a i j = (2 * dy)⁻¹ • (a i (j + 1) - a i (j - 1)) := by rfl

/-- Appendix D fourth-order central difference in `x` (`cas-sc-main.tex:1861`). -/
noncomputable def cdiff4X {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : E :=
  (12 * dx)⁻¹ • (-a (i + 2) j + (8 : ℝ) • a (i + 1) j - (8 : ℝ) • a (i - 1) j + a (i - 2) j)

theorem cdiff4X_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : cdiff4X dx a i j =
    (12 * dx)⁻¹ • (-a (i + 2) j + (8 : ℝ) • a (i + 1) j - (8 : ℝ) • a (i - 1) j + a (i - 2) j) :=
  by rfl

/-- Appendix D fourth-order central difference in `y` (`cas-sc-main.tex:1863`). -/
noncomputable def cdiff4Y {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dy : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : E :=
  (12 * dy)⁻¹ • (-a i (j + 2) + (8 : ℝ) • a i (j + 1) - (8 : ℝ) • a i (j - 1) + a i (j - 2))

theorem cdiff4Y_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dy : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : cdiff4Y dy a i j =
    (12 * dy)⁻¹ • (-a i (j + 2) + (8 : ℝ) • a i (j + 1) - (8 : ℝ) • a i (j - 1) + a i (j - 2)) :=
  by rfl

theorem cdiff2X_eq_centeredStencilDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : cdiff2X dx a i j = cdiff2pX 1 dx a i j := by
  rw [cdiff2X_apply, cdiff2pX_apply, centeredStencilDeriv_one_one]; congr 1; simp; ring_nf

theorem cdiff2Y_eq_centeredStencilDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dy : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : cdiff2Y dy a i j = cdiff2pY 1 dy a i j := by
  rw [cdiff2Y_apply, cdiff2pY_apply, centeredStencilDeriv_one_one]; congr 1; simp; ring_nf

private lemma centeredStencilDeriv_two_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (v : Fin 5 → E) : centeredStencilDeriv 2 1 h v =
    (12 * h)⁻¹ • (-v 4 + (8 : ℝ) • v 3 - (8 : ℝ) • v 1 + v 0) := by
  obtain ⟨w0, w1, w2, w3, w4⟩ := centeredDiffWeight_two_one
  have hsum : ∀ f : Fin 5 → E, (∑ k : Fin 5, f k) = f 0 + f 1 + f 2 + f 3 + f 4 := fun f ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl
  rw [centeredStencilDeriv_apply, hsum, w0, w1, w2, w3, w4, pow_one, zero_smul, add_zero,
    mul_inv, mul_comm (12 : ℝ)⁻¹, mul_smul]
  congr 1; simp only [smul_add, smul_sub, smul_neg, smul_smul]; norm_num; module

theorem cdiff4X_eq_centeredStencilDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : cdiff4X dx a i j = cdiff2pX 2 dx a i j := by
  rw [cdiff4X_apply, cdiff2pX_apply, centeredStencilDeriv_two_one]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
  rw [show i + 0 - 2 = i - 2 by ring, show i + 1 - 2 = i - 1 by ring,
    show i + 3 - 2 = i + 1 by ring, show i + 4 - 2 = i + 2 by ring]

theorem cdiff4Y_eq_centeredStencilDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dy : ℝ) (a : ℤ → ℤ → E) (i j : ℤ) : cdiff4Y dy a i j = cdiff2pY 2 dy a i j := by
  rw [cdiff4Y_apply, cdiff2pY_apply, centeredStencilDeriv_two_one]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
  rw [show j + 0 - 2 = j - 2 by ring, show j + 1 - 2 = j - 1 by ring,
    show j + 3 - 2 = j + 1 by ring, show j + 4 - 2 = j + 2 by ring]

theorem cdiff2pX_sub_deriv_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℝ → E} {x y : ℝ}
    (hu : ContDiffAt ℝ (1 + 2 * p : ℕ) (fun ξ ↦ u ξ y) x) (i j : ℤ) :
    (fun h : ℝ ↦ cdiff2pX p h (fun m _ ↦ u (x + ((m - i : ℤ) : ℝ) * h) y) i j -
      deriv (fun ξ ↦ u ξ y) x) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ (2 * p) := by
  have hord : centeredAccuracyOrder p 1 = 2 * p := by simp [centeredAccuracyOrder_apply]
  have hbig := centeredStencilDeriv_sub_iteratedDeriv_isBigO (p := p) (k := 1) le_rfl
    (by omega) (by simpa [hord] using hu)
  have hfn : ∀ h : ℝ, (fun k : Fin (2 * p + 1) ↦
      u (x + ((i + (k : ℤ) - (p : ℤ) - i : ℤ) : ℝ) * h) y) =
      fun k ↦ u (x + centeredNodes p k * h) y := fun h ↦ by
    ext k; rw [centeredNodes_apply]; congr 3; push_cast; ring
  simpa only [cdiff2pX_apply, hfn, hord, iteratedDeriv_one] using hbig

theorem cdiff2X_sub_deriv_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {x y : ℝ} (hu : ContDiffAt ℝ 3 (fun ξ ↦ u ξ y) x) (i j : ℤ) :
    (fun h : ℝ ↦ cdiff2X h (fun m _ ↦ u (x + ((m - i : ℤ) : ℝ) * h) y) i j -
      deriv (fun ξ ↦ u ξ y) x) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2 := by
  simp_rw [cdiff2X_eq_centeredStencilDeriv]; exact cdiff2pX_sub_deriv_isBigO le_rfl hu i j

theorem cdiff4X_sub_deriv_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {x y : ℝ} (hu : ContDiffAt ℝ 5 (fun ξ ↦ u ξ y) x) (i j : ℤ) :
    (fun h : ℝ ↦ cdiff4X h (fun m _ ↦ u (x + ((m - i : ℤ) : ℝ) * h) y) i j -
      deriv (fun ξ ↦ u ξ y) x) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 4 := by
  simp_rw [cdiff4X_eq_centeredStencilDeriv]; exact cdiff2pX_sub_deriv_isBigO (by omega) hu i j

end AppendixDCentralDifferences

section SemiDiscreteEntropyConservation

private lemma lmr_range_telescope {G : Type*} [AddCommGroup G] (g : ℤ → ℤ → G) (i : ℤ)
    {r : ℕ} (hr : 1 ≤ r) :
    (∑ s ∈ Finset.range r, g (i - (s : ℤ)) (i - (s : ℤ) + (r : ℤ))) -
      (∑ s ∈ Finset.range r, g (i - 1 - (s : ℤ)) (i - 1 - (s : ℤ) + (r : ℤ))) =
      g i (i + (r : ℤ)) - g (i - (r : ℤ)) i := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.cast_zero, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, sub_zero]
  have heq : (∑ x ∈ Finset.range r',
      g (i - ((x : ℤ) + 1)) (i - ((x : ℤ) + 1) + ((r' : ℤ) + 1))) =
      ∑ x ∈ Finset.range r', g (i - 1 - (x : ℤ)) (i - 1 - (x : ℤ) + ((r' : ℤ) + 1)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [show i - ((x : ℤ) + 1) = i - 1 - (x : ℤ) by ring]
  rw [heq, show i - 1 - (r' : ℤ) = i - ((r' : ℤ) + 1) by ring,
    show i - ((r' : ℤ) + 1) + ((r' : ℤ) + 1) = i by ring]; abel

private lemma lmr_sum_diff {G : Type*} [AddCommGroup G] [Module ℝ G] (p : ℕ) (w : ℕ → ℝ)
    (F : ℤ → ℤ → G) (hSym : ∀ a b, F a b = F b a) (i : ℤ) :
    (∑ r ∈ Finset.Icc 1 p, w r • ∑ s ∈ Finset.range r, F (i - s) (i - s + r)) -
      (∑ r ∈ Finset.Icc 1 p, w r • ∑ s ∈ Finset.range r, F (i - 1 - s) (i - 1 - s + r)) =
      ∑ r ∈ Finset.Icc 1 p, w r • (F i (i + r) - F i (i - r)) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [← smul_sub, lmr_range_telescope F i (Finset.mem_Icc.mp hr).1, hSym (i - r) i]

private lemma semiDiscreteEC_telescoping_1d (p : ℕ) (h : ℝ)
    (f : (Fin 10 → ℝ) → (Fin 10 → ℝ) → Fin 10 → ℝ) (hfSym : ∀ a b, f a b = f b a)
    (q : (Fin 10 → ℝ) → (Fin 10 → ℝ) → ℝ) (hqSym : ∀ a b, q a b = q b a)
    (F B : (Fin 10 → ℝ) → ℝ)
    (hPair : ∀ {L R}, IsPositiveState L → IsPositiveState R →
      q L R - entropyVar L ⬝ᵥ f L R = -F L + phiGodunov L * ((B L + B R) / 2))
    (u : ℤ → Fin 10 → ℝ) (i : ℤ)
    (hPos : ∀ k ∈ Finset.Icc (i - (p : ℤ)) (i + (p : ℤ)), IsPositiveState (u k)) :
    entropyVar (u i) ⬝ᵥ (h⁻¹ •
        ((∑ r ∈ Finset.Icc 1 p, lmrWeight p r • ∑ s ∈ Finset.range r,
          f (u (i - s)) (u (i - s + r))) -
        (∑ r ∈ Finset.Icc 1 p, lmrWeight p r • ∑ s ∈ Finset.range r,
          f (u (i - 1 - s)) (u (i - 1 - s + r))))) +
      phiGodunov (u i) * centeredStencilDeriv p 1 h (fun k ↦ B (u (i + (k : ℤ) - (p : ℤ)))) =
      h⁻¹ *
        ((∑ r ∈ Finset.Icc 1 p, lmrWeight p r * ∑ s ∈ Finset.range r,
          q (u (i - s)) (u (i - s + r))) -
        (∑ r ∈ Finset.Icc 1 p, lmrWeight p r * ∑ s ∈ Finset.range r,
          q (u (i - 1 - s)) (u (i - 1 - s + r)))) := by
  have hiPos := hPos i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hflux := lmr_sum_diff p (lmrWeight p) (fun a b ↦ f (u a) (u b)) (fun a b ↦ hfSym _ _) i
  have hent := lmr_sum_diff p (lmrWeight p) (fun a b ↦ q (u a) (u b)) (fun a b ↦ hqSym _ _) i
  simp only [smul_eq_mul] at hent
  have hsm := sum_centeredDiffWeight_one_eq_lmr (E := ℝ) p (fun z : ℤ ↦ B (u (i + z)))
  simp only [smul_eq_mul, ← add_sub_assoc, ← sub_eq_add_neg] at hsm
  have hcd : centeredStencilDeriv p 1 h (fun k ↦ B (u (i + (k : ℤ) - (p : ℤ)))) =
      h⁻¹ * ∑ r ∈ Finset.Icc 1 p, (lmrWeight p r / 2) * (B (u (i + r)) - B (u (i - r))) := by
    rw [centeredStencilDeriv_apply, pow_one, smul_eq_mul]; simp only [smul_eq_mul, hsm]
  rw [hflux, hent, hcd, dotProduct_smul, smul_eq_mul, dotProduct_sum, mul_left_comm (phiGodunov _),
    ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have h1 := hPair hiPos (hPos (i + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have h2 := hPair hiPos (hPos (i - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sub]
  have hdiff : entropyVar (u i) ⬝ᵥ f (u i) (u (i + ↑r)) -
      entropyVar (u i) ⬝ᵥ f (u i) (u (i - ↑r)) +
      phiGodunov (u i) * ((B (u (i + ↑r)) - B (u (i - ↑r))) / 2) =
      q (u i) (u (i + ↑r)) - q (u i) (u (i - ↑r)) := by linarith
  calc
    lmrWeight p r * (entropyVar (u i) ⬝ᵥ f (u i) (u (i + ↑r)) -
        entropyVar (u i) ⬝ᵥ f (u i) (u (i - ↑r))) +
        phiGodunov (u i) * (lmrWeight p r / 2 * (B (u (i + ↑r)) - B (u (i - ↑r))))
      = lmrWeight p r * (entropyVar (u i) ⬝ᵥ f (u i) (u (i + ↑r)) -
          entropyVar (u i) ⬝ᵥ f (u i) (u (i - ↑r)) +
          phiGodunov (u i) * ((B (u (i + ↑r)) - B (u (i - ↑r))) / 2)) := by ring
    _ = lmrWeight p r * (q (u i) (u (i + ↑r)) - q (u i) (u (i - ↑r))) := by rw [hdiff]

/-- Arbitrary `2p`-th order semi-discrete `x`-telescoping identity. -/
theorem semiDiscreteEC_telescopingX (ch : ℝ) (p : ℕ) (dx : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ)
    (hPos : ∀ k ∈ Finset.Icc (i - (p : ℤ)) (i + (p : ℤ)), IsPositiveState (U k j)) :
    entropyVar (U i j) ⬝ᵥ (dx⁻¹ • (ecFlux2pX ch p U i j - ecFlux2pX ch p U (i - 1) j)) +
        phiGodunov (U i j) * cdiff2pX p dx (fun k l ↦ U k l 6) i j =
      dx⁻¹ * (ecEntropyFlux2pX ch p U i j - ecEntropyFlux2pX ch p U (i - 1) j) :=
  semiDiscreteEC_telescoping_1d p dx (ecFluxX ch) (fun _ _ ↦ ecFluxX_symm ch _ trivial _ trivial)
    (ecEntropyFluxX ch) (ecEntropyFluxX_symm ch) (potentialX ch) (fun V ↦ V 6)
    (ecFluxX_left_pairing ch) (fun k ↦ U k j) i hPos

/-- Arbitrary `2p`-th order semi-discrete `y`-telescoping identity. -/
theorem semiDiscreteEC_telescopingY (ch : ℝ) (p : ℕ) (dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ)
    (hPos : ∀ k ∈ Finset.Icc (j - (p : ℤ)) (j + (p : ℤ)), IsPositiveState (U i k)) :
    entropyVar (U i j) ⬝ᵥ (dy⁻¹ • (ecFlux2pY ch p U i j - ecFlux2pY ch p U i (j - 1))) +
        phiGodunov (U i j) * cdiff2pY p dy (fun k l ↦ U k l 7) i j =
      dy⁻¹ * (ecEntropyFlux2pY ch p U i j - ecEntropyFlux2pY ch p U i (j - 1)) :=
  semiDiscreteEC_telescoping_1d p dy (ecFluxY ch) (fun _ _ ↦ ecFluxY_symm ch _ trivial _ trivial)
    (ecEntropyFluxY ch) (ecEntropyFluxY_symm ch) (potentialY ch) (fun V ↦ V 7)
    (ecFluxY_left_pairing ch) (fun l ↦ U i l) j hPos

/-- Arbitrary `(2p)`-th order semi-discrete entropy conservation for `\eqref{eq:semi-discrete_fd}`
(`cas-sc-main.tex:596-597, 643, 645-652`). -/
theorem semiDiscreteEC_entropy_eq {ch : ℝ} {p : ℕ} {dx dy : ℝ}
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ ↦ U τ i j) U' t)
    (hPosX : ∀ k ∈ Finset.Icc (i - (p : ℤ)) (i + (p : ℤ)), IsPositiveState (U t k j))
    (hPosY : ∀ l ∈ Finset.Icc (j - (p : ℤ)) (j + (p : ℤ)), IsPositiveState (U t i l))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' + dx⁻¹ • (ecFlux2pX ch p (U t) i j - ecFlux2pX ch p (U t) (i - 1) j) +
        dy⁻¹ • (ecFlux2pY ch p (U t) i j - ecFlux2pY ch p (U t) i (j - 1)) +
        (cdiff2pX p dx (fun k l ↦ U t k l 6) i j +
          cdiff2pY p dy (fun k l ↦ U t k l 7) i j) • phiDerivAt (U t i j) +
        (cdiff2pX p dx (fun k l ↦ U t k l 9) i j • upsilonX (U t i j) +
          cdiff2pY p dy (fun k l ↦ U t k l 9) i j • upsilonY (U t i j)) +
        (ncMatX (U t i j) *ᵥ cdiff2pX p dx (U t) i j +
          ncMatY (U t i j) *ᵥ cdiff2pY p dy (U t) i j) = 0) :
    HasDerivAt (fun τ ↦ entropyFun (U τ i j))
      (-(dx⁻¹ * (ecEntropyFlux2pX ch p (U t) i j - ecEntropyFlux2pX ch p (U t) (i - 1) j) +
        dy⁻¹ * (ecEntropyFlux2pY ch p (U t) i j - ecEntropyFlux2pY ch p (U t) i (j - 1)))) t := by
  have hijPos := hPosX i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨hρ, _, hp⟩ := isPositiveState_iff.mp hijPos
  have hdot := congrArg (entropyVar (U t i j) ⬝ᵥ ·) hscheme
  rw [dotProduct_zero] at hdot; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  rw [entropyVar_dot_upsilonX, entropyVar_dot_upsilonY, mul_zero, mul_zero, add_zero,
    Matrix.dotProduct_mulVec, entropyVar_vecMul_ncMatX hijPos hB, zero_dotProduct,
    Matrix.dotProduct_mulVec, entropyVar_vecMul_ncMatY hijPos hB, zero_dotProduct, add_zero,
    add_zero, add_zero, ← phiGodunov_eq_dot_phiDerivAt (U t i j) hρ.ne' hp.ne'] at hdot
  have htx := semiDiscreteEC_telescopingX ch p dx (U t) i j hPosX
  have hty := semiDiscreteEC_telescopingY ch p dy (U t) i j hPosY
  simp only [dotProduct_smul, smul_eq_mul] at htx hty
  rw [← show entropyVar (U t i j) ⬝ᵥ U' =
    -(dx⁻¹ * (ecEntropyFlux2pX ch p (U t) i j - ecEntropyFlux2pX ch p (U t) (i - 1) j) +
      dy⁻¹ * (ecEntropyFlux2pY ch p (U t) i j - ecEntropyFlux2pY ch p (U t) i (j - 1))) by linarith]
  exact hasDerivAt_entropyFun_comp hU' hijPos

/-- Second-order (`p = 1`) semi-discrete entropy conservation (`cas-sc-main.tex:643`). -/
theorem semiDiscreteEC2_entropy_eq {ch : ℝ} {dx dy : ℝ}
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ ↦ U τ i j) U' t)
    (hPosX : ∀ k ∈ Finset.Icc (i - 1) (i + 1), IsPositiveState (U t k j))
    (hPosY : ∀ l ∈ Finset.Icc (j - 1) (j + 1), IsPositiveState (U t i l))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' +
        dx⁻¹ • (ecFluxX ch (U t i j) (U t (i + 1) j) - ecFluxX ch (U t (i - 1) j) (U t i j)) +
        dy⁻¹ • (ecFluxY ch (U t i j) (U t i (j + 1)) - ecFluxY ch (U t i (j - 1)) (U t i j)) +
        (cdiff2X dx (fun k l ↦ U t k l 6) i j +
          cdiff2Y dy (fun k l ↦ U t k l 7) i j) • phiDerivAt (U t i j) +
        (cdiff2X dx (fun k l ↦ U t k l 9) i j • upsilonX (U t i j) +
          cdiff2Y dy (fun k l ↦ U t k l 9) i j • upsilonY (U t i j)) +
        (ncMatX (U t i j) *ᵥ cdiff2X dx (U t) i j +
          ncMatY (U t i j) *ᵥ cdiff2Y dy (U t) i j) = 0) :
    HasDerivAt (fun τ ↦ entropyFun (U τ i j))
      (-(dx⁻¹ * (ecEntropyFluxX ch (U t i j) (U t (i + 1) j) -
          ecEntropyFluxX ch (U t (i - 1) j) (U t i j)) +
        dy⁻¹ * (ecEntropyFluxY ch (U t i j) (U t i (j + 1)) -
          ecEntropyFluxY ch (U t i (j - 1)) (U t i j)))) t := by
  have hw : lmrWeight 1 1 = 1 := by
    rw [lmrWeight_apply]; split_ifs with h
    · rw [show (⟨1 + 1, by omega⟩ : Fin 3) = 2 from rfl, centeredDiffWeight_one_one_two]; norm_num
    · omega
  have hfx (k) : ecFlux2pX ch 1 (U t) k j = ecFluxX ch (U t k j) (U t (k + 1) j) := by
    simp [ecFlux2pX_apply, hw]
  have hfy (l) : ecFlux2pY ch 1 (U t) i l = ecFluxY ch (U t i l) (U t i (l + 1)) := by
    simp [ecFlux2pY_apply, hw]
  have hqx (k) : ecEntropyFlux2pX ch 1 (U t) k j =
      ecEntropyFluxX ch (U t k j) (U t (k + 1) j) := by simp [ecEntropyFlux2pX_apply, hw]
  have hqy (l) : ecEntropyFlux2pY ch 1 (U t) i l =
      ecEntropyFluxY ch (U t i l) (U t i (l + 1)) := by simp [ecEntropyFlux2pY_apply, hw]
  rw [← hqx i, ← show ecEntropyFlux2pX ch 1 (U t) (i - 1) j =
      ecEntropyFluxX ch (U t (i - 1) j) (U t i j) by simpa [sub_add_cancel] using hqx (i - 1),
    ← hqy j, ← show ecEntropyFlux2pY ch 1 (U t) i (j - 1) =
      ecEntropyFluxY ch (U t i (j - 1)) (U t i j) by simpa [sub_add_cancel] using hqy (j - 1)]
  rw [← hfx i, ← show ecFlux2pX ch 1 (U t) (i - 1) j = ecFluxX ch (U t (i - 1) j) (U t i j) by
      simpa [sub_add_cancel] using hfx (i - 1),
    ← hfy j, ← show ecFlux2pY ch 1 (U t) i (j - 1) = ecFluxY ch (U t i (j - 1)) (U t i j) by
      simpa [sub_add_cancel] using hfy (j - 1)] at hscheme
  simp_rw [cdiff2X_eq_centeredStencilDeriv, cdiff2Y_eq_centeredStencilDeriv] at hscheme
  exact semiDiscreteEC_entropy_eq (p := 1) hU' (by simpa using hPosX) (by simpa using hPosY)
    hB hscheme

/-- Fourth-order (`p = 2`) semi-discrete entropy conservation (`cas-sc-main.tex:652`). -/
theorem semiDiscreteEC4_entropy_eq {ch : ℝ} {dx dy : ℝ}
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ ↦ U τ i j) U' t)
    (hPosX : ∀ k ∈ Finset.Icc (i - 2) (i + 2), IsPositiveState (U t k j))
    (hPosY : ∀ l ∈ Finset.Icc (j - 2) (j + 2), IsPositiveState (U t i l))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' +
        dx⁻¹ • (ecFlux4X ch (U t) i j - ecFlux4X ch (U t) (i - 1) j) +
        dy⁻¹ • (ecFlux4Y ch (U t) i j - ecFlux4Y ch (U t) i (j - 1)) +
        (cdiff4X dx (fun k l ↦ U t k l 6) i j +
          cdiff4Y dy (fun k l ↦ U t k l 7) i j) • phiDerivAt (U t i j) +
        (cdiff4X dx (fun k l ↦ U t k l 9) i j • upsilonX (U t i j) +
          cdiff4Y dy (fun k l ↦ U t k l 9) i j • upsilonY (U t i j)) +
        (ncMatX (U t i j) *ᵥ cdiff4X dx (U t) i j +
          ncMatY (U t i j) *ᵥ cdiff4Y dy (U t) i j) = 0) :
    HasDerivAt (fun τ ↦ entropyFun (U τ i j))
      (-(dx⁻¹ * (ecEntropyFlux2pX ch 2 (U t) i j - ecEntropyFlux2pX ch 2 (U t) (i - 1) j) +
        dy⁻¹ * (ecEntropyFlux2pY ch 2 (U t) i j - ecEntropyFlux2pY ch 2 (U t) i (j - 1)))) t := by
  refine semiDiscreteEC_entropy_eq (p := 2) hU' (by simpa using hPosX) (by simpa using hPosY) hB ?_
  simpa only [← ecFlux4X_apply, ← ecFlux4Y_apply, ← cdiff4X_eq_centeredStencilDeriv,
    ← cdiff4Y_eq_centeredStencilDeriv] using hscheme

end SemiDiscreteEntropyConservation

end Papers.arxiv_2602_20757

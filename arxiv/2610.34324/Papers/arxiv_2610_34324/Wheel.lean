module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Papers.arxiv_2610_34324.OptimalFace

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Rank-Three Max-Cut SDP Optimum of the Six-Vertex Wheel

Formalization of Section 4 (`\label{sec:rank3}`, "Rank three", lines 287–346) of Bhardwaj and
Narayanan (`arXiv:2610.34324`):

1. **Six-vertex wheel on `Fin 6`**: `SimpleGraph.wheelFinEquiv`, `SimpleGraph.wheelGraph6`,
   `SimpleGraph.wheelGraph6Iso`, connectedness, and `SimpleGraph.IsWheel` membership.
2. **Wheel parameters and `Fin 5` discrete Fourier basis**: `MaxCut.goldenRatio`,
   `MaxCut.wheelB`, `MaxCut.wheelA`, `MaxCut.wheelS`, exact algebraic identities, trigonometric
   evaluations at `2πj/5` and `4πj/5`, pairwise orthogonality, and linear independence on `Fin 5`.
3. **Optimal Gram factor and dual slack**: `MaxCut.wheelU`, `MaxCut.wheelOpt`,
   `MaxCut.wheelSlack`, positive semidefiniteness and kernel characterization of `wheelSlack` via
   six pairwise orthogonal eigenvectors, SDP objective bound `(23 + 4 * goldenRatio) / 4`, and
   parametrization of `optFace` through `MaxCut.bijOn_paramOptSet`.
4. **Main rank-three uniqueness theorem and remarks**: uniqueness of
   `wheelOpt`, `optRank = 3`, `sdpVal = (23 + 4 * goldenRatio) / 4` (for `wheelGraph6` and any
   simple graph on `Fin n` isomorphic to `SimpleGraph.wheelGraph 5`), combinatorial maximum cut
   `maxCut = 7 < sdpVal`, and Remark `\label{rem:wheel-slack}` showing that `6` is the simple
   top Laplacian eigenvalue spanned by `(-5, 1, 1, 1, 1, 1)` and no correlation matrix has range
   inside that eigenspace.

## Main declarations

* `SimpleGraph.wheelFinEquiv`, `SimpleGraph.wheelGraph6`, `SimpleGraph.wheelGraph6Iso`,
  `SimpleGraph.connected_wheelGraph6`.
* `MaxCut.goldenRatio`, `MaxCut.wheelB`, `MaxCut.wheelA`, `MaxCut.wheelS`,
  `MaxCut.fin5_fourier_linearIndependent`.
* `MaxCut.wheelU`, `MaxCut.wheelOpt`, `MaxCut.wheelSlack`, `MaxCut.wheelOpt_mem_elliptope`,
  `MaxCut.wheelOpt_rank`, `MaxCut.wheelSlack_posSemidef`, `MaxCut.sdpVal_wheelGraph6`.
* `MaxCut.isUniqueOpt_wheelGraph6`, `MaxCut.optRank_wheelGraph6`, `MaxCut.wheelGraph6_spec`,
  `MaxCut.wheelGraph_iso_spec`: Theorem `\label{thm:rank3}`.
* `MaxCut.maxCut_wheelGraph6`, `MaxCut.wheelTopEigVec`, `MaxCut.topEig_laplacian_wheelGraph6`,
  `MaxCut.eigenspace_six_laplacian_wheelGraph6`,
  `MaxCut.no_elliptope_range_le_topEigenspace_wheelGraph6`: combinatorial cut remark and Remark
  `\label{rem:wheel-slack}`.

## Source correspondence

Corresponds to `kneser.tex`, Section 4 (`\label{sec:rank3}`,
lines 287–346): `\label{thm:rank3}` and `\label{rem:wheel-slack}`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### 1. Six-vertex wheel on `Fin 6` -/

namespace SimpleGraph

/-- Equivalence identifying `Option (Fin 5)` with `Fin 6` via `none ↦ 0` and `some j ↦ j.succ`. -/
def wheelFinEquiv : Option (Fin 5) ≃ Fin 6 where
  toFun
    | none => 0
    | some j => j.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x using Fin.cases <;> rfl

/-- Definitional equation for `SimpleGraph.wheelFinEquiv`. -/
theorem wheelFinEquiv_def :
    wheelFinEquiv =
      { toFun := fun | none => (0 : Fin 6) | some j => j.succ
        invFun := Fin.cases none some
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun x ↦ by cases x using Fin.cases <;> rfl } := rfl

@[simp, grind =] theorem wheelFinEquiv_none : wheelFinEquiv none = 0 := rfl
@[simp, grind =] theorem wheelFinEquiv_some (j : Fin 5) : wheelFinEquiv (some j) = j.succ := rfl
@[simp, grind =] theorem wheelFinEquiv_symm_zero : wheelFinEquiv.symm 0 = none := rfl
@[simp, grind =] theorem wheelFinEquiv_symm_succ (j : Fin 5) :
    wheelFinEquiv.symm j.succ = some j := rfl

/-- The six-vertex wheel graph on `Fin 6`, induced from `SimpleGraph.wheelGraph 5` along
`SimpleGraph.wheelFinEquiv` (with hub `0` and `5`-cycle `1, 2, 3, 4, 5`). -/
def wheelGraph6 : SimpleGraph (Fin 6) := (wheelGraph 5).comap wheelFinEquiv.symm

/-- Definitional equation for `SimpleGraph.wheelGraph6`. -/
theorem wheelGraph6_def : wheelGraph6 = (wheelGraph 5).comap wheelFinEquiv.symm := rfl

/-- Adjacency characterization for `SimpleGraph.wheelGraph6`. -/
theorem wheelGraph6_adj (u v : Fin 6) :
    wheelGraph6.Adj u v ↔ (wheelGraph 5).Adj (wheelFinEquiv.symm u) (wheelFinEquiv.symm v) :=
  Iff.rfl

/-- Decidable adjacency for `SimpleGraph.wheelGraph6`. -/
instance instDecidableRelWheelGraph6Adj : DecidableRel wheelGraph6.Adj := fun u v ↦
  inferInstanceAs (Decidable ((wheelGraph 5).Adj (wheelFinEquiv.symm u) (wheelFinEquiv.symm v)))

@[simp] theorem wheelGraph6_adj_zero_succ (j : Fin 5) : wheelGraph6.Adj 0 j.succ := by
  simp [wheelGraph6_adj]
@[simp] theorem wheelGraph6_adj_succ_zero (j : Fin 5) : wheelGraph6.Adj j.succ 0 := by
  simp [wheelGraph6_adj]
@[simp, grind =] theorem wheelGraph6_adj_succ_succ (i j : Fin 5) :
    wheelGraph6.Adj i.succ j.succ ↔ (cycleGraph 5).Adj i j := by simp [wheelGraph6_adj]

/-- Graph isomorphism `SimpleGraph.wheelGraph 5 ≃g SimpleGraph.wheelGraph6`. -/
def wheelGraph6Iso : wheelGraph 5 ≃g wheelGraph6 :=
  (Iso.comap wheelFinEquiv.symm (wheelGraph 5)).symm

/-- Definitional equation for `SimpleGraph.wheelGraph6Iso`. -/
theorem wheelGraph6Iso_def : wheelGraph6Iso = (Iso.comap wheelFinEquiv.symm (wheelGraph 5)).symm :=
  rfl

@[simp, grind =] theorem wheelGraph6Iso_apply (x : Option (Fin 5)) :
    wheelGraph6Iso x = wheelFinEquiv x := rfl
@[simp, grind =] theorem wheelGraph6Iso_symm_apply (x : Fin 6) :
    wheelGraph6Iso.symm x = wheelFinEquiv.symm x := rfl

/-- The six-vertex wheel graph `SimpleGraph.wheelGraph6` is connected. -/
theorem connected_wheelGraph6 : wheelGraph6.Connected :=
  wheelGraph6Iso.connected_iff.mp (connected_wheelGraph 5)

/-- `SimpleGraph.wheelGraph6` satisfies `SimpleGraph.IsWheel`. -/
theorem isWheel_wheelGraph6 : wheelGraph6.IsWheel := ⟨5, by omega, ⟨wheelGraph6Iso.symm⟩⟩

end SimpleGraph

namespace MaxCut

open Matrix

noncomputable section

/-! ### 2. Golden ratio and wheel constants -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Definitional equation for `MaxCut.goldenRatio`. -/
theorem goldenRatio_def : goldenRatio = (1 + Real.sqrt 5) / 2 := rfl

/-- The quadratic identity `goldenRatio ^ 2 = goldenRatio + 1`. -/
theorem goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  rw [goldenRatio_def]; have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination hsq / 4

/-- `0 < goldenRatio`. -/
theorem goldenRatio_pos : 0 < goldenRatio := by rw [goldenRatio_def]; positivity

/-- `1 < goldenRatio`. -/
theorem one_lt_goldenRatio : 1 < goldenRatio := by
  rw [goldenRatio_def]
  have h : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- `goldenRatio < 2`. -/
theorem goldenRatio_lt_two : goldenRatio < 2 := by
  rw [goldenRatio_def]
  have h : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- The dual-slack parameter `b = goldenRatio + 2`. -/
def wheelB : ℝ := goldenRatio + 2

/-- Definitional equation for `MaxCut.wheelB`. -/
theorem wheelB_def : wheelB = goldenRatio + 2 := rfl

/-- `0 < wheelB`. -/
theorem wheelB_pos : 0 < wheelB := by rw [wheelB_def]; linarith [goldenRatio_pos]

/-- `5 / wheelB = 3 - goldenRatio`. -/
theorem five_div_wheelB : 5 / wheelB = 3 - goldenRatio := by
  rw [div_eq_iff (ne_of_gt wheelB_pos), wheelB_def]; linear_combination goldenRatio_sq

/-- `5 / wheelB + wheelB = 5`. -/
theorem five_div_wheelB_add_wheelB : 5 / wheelB + wheelB = 5 := by
  rw [five_div_wheelB, wheelB_def]; ring

/-- The cycle-vector vertical coordinate magnitude `a = wheelB⁻¹`. -/
def wheelA : ℝ := wheelB⁻¹

/-- Definitional equation for `MaxCut.wheelA`. -/
theorem wheelA_def : wheelA = wheelB⁻¹ := rfl

/-- `0 < wheelA`. -/
theorem wheelA_pos : 0 < wheelA := inv_pos.mpr wheelB_pos

/-- `wheelA < 1`. -/
theorem wheelA_lt_one : wheelA < 1 :=
  inv_lt_one_of_one_lt₀ (by rw [wheelB_def]; linarith [one_lt_goldenRatio])

private theorem wheelB_mul_wheelA : wheelB * wheelA = 1 :=
  mul_inv_cancel₀ (ne_of_gt wheelB_pos)

/-- The cycle-vector horizontal radius `s = √(1 - wheelA ^ 2)`. -/
def wheelS : ℝ := Real.sqrt (1 - wheelA ^ 2)

/-- Definitional equation for `MaxCut.wheelS`. -/
theorem wheelS_def : wheelS = Real.sqrt (1 - wheelA ^ 2) := rfl

private theorem one_sub_wheelA_sq_pos : 0 < 1 - wheelA ^ 2 := by
  nlinarith [wheelA_pos, wheelA_lt_one]

/-- `0 < wheelS`. -/
theorem wheelS_pos : 0 < wheelS := Real.sqrt_pos.mpr one_sub_wheelA_sq_pos

/-- `wheelS ^ 2 + wheelA ^ 2 = 1`. -/
theorem wheelS_sq_add_wheelA_sq : wheelS ^ 2 + wheelA ^ 2 = 1 := by
  rw [wheelS_def, Real.sq_sqrt one_sub_wheelA_sq_pos.le]; ring

/-! ### 3. `Fin 5` trigonometric evaluations and discrete orthogonality -/

private theorem fin3_forall {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (j : Fin 3) : P j := by
  fin_cases j <;> first | exact h0 | exact h1 | exact h2

private theorem fin5_forall {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (j : Fin 5) : P j := by
  fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4

private theorem fin5_lt_forall {P : Fin 5 → Fin 5 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4)
    (h23 : P 2 3) (h24 : P 2 4) (h34 : P 3 4)
    {x y : Fin 5} (hxy : x < y) : P x y := by
  fin_cases x <;> fin_cases y <;>
    first | exact absurd hxy (by decide) | exact h01 | exact h02 | exact h03 | exact h04 |
      exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34

private theorem fin6_forall {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (a : Fin 6) : P a := by
  fin_cases a <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

private theorem fin6_lt_forall {P : Fin 6 → Fin 6 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5)
    (h34 : P 3 4) (h35 : P 3 5) (h45 : P 4 5)
    {x y : Fin 6} (hxy : x < y) : P x y := by
  fin_cases x <;> fin_cases y <;>
    first | exact absurd hxy (by decide) | exact h01 | exact h02 | exact h03 | exact h04 |
      exact h05 | exact h12 | exact h13 | exact h14 | exact h15 | exact h23 | exact h24 |
      exact h25 | exact h34 | exact h35 | exact h45

private theorem cos_pi_div_five_eq : Real.cos (Real.pi / 5) = goldenRatio / 2 := by
  rw [Real.cos_pi_div_five, goldenRatio_def]; ring

private theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (goldenRatio - 1) / 2 := by
  rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
    cos_pi_div_five_eq]
  linear_combination goldenRatio_sq / 2

private theorem cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -goldenRatio / 2 := by
  rw [show (4 * Real.pi / 5 : ℝ) = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
    cos_pi_div_five_eq]
  ring

private theorem sin_four_pi_div_five_eq :
    Real.sin (4 * Real.pi / 5) = (goldenRatio - 1) * Real.sin (2 * Real.pi / 5) := by
  rw [show (4 * Real.pi / 5 : ℝ) = 2 * (2 * Real.pi / 5) by ring, Real.sin_two_mul,
    cos_two_pi_div_five]
  ring

private theorem sin_two_pi_div_five_sq :
    Real.sin (2 * Real.pi / 5) ^ 2 = (2 + goldenRatio) / 4 := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [cos_two_pi_div_five] at h; linear_combination h - goldenRatio_sq / 4

private def fin5Cos2 : Fin 5 → ℝ :=
  ![1, (goldenRatio - 1) / 2, -goldenRatio / 2, -goldenRatio / 2, (goldenRatio - 1) / 2]

private def fin5Sin2 : Fin 5 → ℝ :=
  let s := Real.sin (2 * Real.pi / 5)
  ![0, s, (goldenRatio - 1) * s, -(goldenRatio - 1) * s, -s]

private def fin5Cos4 : Fin 5 → ℝ :=
  ![1, -goldenRatio / 2, (goldenRatio - 1) / 2, (goldenRatio - 1) / 2, -goldenRatio / 2]

private def fin5Sin4 : Fin 5 → ℝ :=
  let s := Real.sin (2 * Real.pi / 5)
  ![0, (goldenRatio - 1) * s, -s, s, -(goldenRatio - 1) * s]

private theorem cos_two_pi_mul_div_five :
    ∀ j : Fin 5, Real.cos (2 * Real.pi * (j : ℝ) / 5) = fin5Cos2 j :=
  fin5_forall (by simp [fin5Cos2]) (by simpa [fin5Cos2] using cos_two_pi_div_five)
    (by rw [show (2 * Real.pi * ((2 : Fin 5) : ℝ) / 5 : ℝ) = 4 * Real.pi / 5 by norm_num; ring,
      cos_four_pi_div_five]; rfl)
    (by rw [show (2 * Real.pi * ((3 : Fin 5) : ℝ) / 5 : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 by
      norm_num; ring, Real.cos_two_pi_sub, cos_four_pi_div_five]; rfl)
    (by rw [show (2 * Real.pi * ((4 : Fin 5) : ℝ) / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by
      norm_num; ring, Real.cos_two_pi_sub, cos_two_pi_div_five]; rfl)

private theorem sin_two_pi_mul_div_five :
    ∀ j : Fin 5, Real.sin (2 * Real.pi * (j : ℝ) / 5) = fin5Sin2 j :=
  fin5_forall (by simp [fin5Sin2]) (by simp [fin5Sin2])
    (by rw [show (2 * Real.pi * ((2 : Fin 5) : ℝ) / 5 : ℝ) = 4 * Real.pi / 5 by norm_num; ring,
      sin_four_pi_div_five_eq]; rfl)
    (by rw [show (2 * Real.pi * ((3 : Fin 5) : ℝ) / 5 : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 by
      norm_num; ring, Real.sin_two_pi_sub, sin_four_pi_div_five_eq]; dsimp [fin5Sin2]; ring)
    (by rw [show (2 * Real.pi * ((4 : Fin 5) : ℝ) / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by
      norm_num; ring, Real.sin_two_pi_sub]; rfl)

private theorem cos_four_pi_mul_div_five :
    ∀ j : Fin 5, Real.cos (4 * Real.pi * (j : ℝ) / 5) = fin5Cos4 j :=
  fin5_forall (by simp [fin5Cos4]) (by simpa [fin5Cos4] using cos_four_pi_div_five)
    (by rw [show (4 * Real.pi * ((2 : Fin 5) : ℝ) / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by
      norm_num; ring, Real.cos_two_pi_sub, cos_two_pi_div_five]; rfl)
    (by rw [show (4 * Real.pi * ((3 : Fin 5) : ℝ) / 5 : ℝ) = 2 * Real.pi / 5 + 2 * Real.pi by
      norm_num; ring, Real.cos_add_two_pi, cos_two_pi_div_five]; rfl)
    (by rw [show (4 * Real.pi * ((4 : Fin 5) : ℝ) / 5 : ℝ) = (2 : ℕ) * (2 * Real.pi) -
      4 * Real.pi / 5 by norm_num; ring, Real.cos_nat_mul_two_pi_sub, cos_four_pi_div_five]; rfl)

private theorem sin_four_pi_mul_div_five :
    ∀ j : Fin 5, Real.sin (4 * Real.pi * (j : ℝ) / 5) = fin5Sin4 j :=
  fin5_forall (by simp [fin5Sin4]) (by simpa [fin5Sin4] using sin_four_pi_div_five_eq)
    (by rw [show (4 * Real.pi * ((2 : Fin 5) : ℝ) / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by
      norm_num; ring, Real.sin_two_pi_sub]; rfl)
    (by rw [show (4 * Real.pi * ((3 : Fin 5) : ℝ) / 5 : ℝ) = 2 * Real.pi / 5 + 2 * Real.pi by
      norm_num; ring, Real.sin_add_two_pi]; rfl)
    (by rw [show (4 * Real.pi * ((4 : Fin 5) : ℝ) / 5 : ℝ) = (2 : ℕ) * (2 * Real.pi) -
      4 * Real.pi / 5 by norm_num; ring, Real.sin_nat_mul_two_pi_sub,
      sin_four_pi_div_five_eq]; dsimp [fin5Sin4]; ring)

private def fourierVec5 : Fin 5 → Fin 5 → ℝ :=
  ![fun _ ↦ 1,
    fun j ↦ Real.cos (2 * Real.pi * (j : ℝ) / 5),
    fun j ↦ Real.sin (2 * Real.pi * (j : ℝ) / 5),
    fun j ↦ Real.cos (4 * Real.pi * (j : ℝ) / 5),
    fun j ↦ Real.sin (4 * Real.pi * (j : ℝ) / 5)]

private theorem fin5_sin_norm_sq :
    (2 * goldenRatio ^ 2 - 4 * goldenRatio + 4) * Real.sin (2 * Real.pi / 5) ^ 2 = 5 / 2 := by
  have hpoly : 2 * goldenRatio ^ 2 - 4 * goldenRatio + 4 = 2 * (3 - goldenRatio) := by
    rw [goldenRatio_sq]; ring
  rw [hpoly, sin_two_pi_div_five_sq, show 2 * (3 - goldenRatio) * ((2 + goldenRatio) / 4) =
    (6 + goldenRatio - goldenRatio ^ 2) / 2 by ring, goldenRatio_sq]; ring

private theorem fourierVec5_dot_self :
    ∀ a : Fin 5, fourierVec5 a ⬝ᵥ fourierVec5 a = if a = 0 then 5 else 5 / 2 :=
  fin5_forall (by simp [dotProduct, fourierVec5])
    (by simp only [dotProduct, fourierVec5, Fin.sum_univ_five, cos_two_pi_mul_div_five, fin5Cos2,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_ne_zero,
      ↓reduceIte]; linear_combination goldenRatio_sq)
    (by simp only [dotProduct, fourierVec5, Fin.sum_univ_five, sin_two_pi_mul_div_five, fin5Sin2,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        convert fin5_sin_norm_sq using 1; ring)
    (by simp only [dotProduct, fourierVec5, Fin.sum_univ_five, cos_four_pi_mul_div_five, fin5Cos4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte]; linear_combination goldenRatio_sq)
    (by simp only [dotProduct, fourierVec5, Fin.sum_univ_five, sin_four_pi_mul_div_five, fin5Sin4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte]
        convert fin5_sin_norm_sq using 1; ring)

private theorem fourierVec5_dot_ne {a b : Fin 5} (hab : a ≠ b) :
    fourierVec5 a ⬝ᵥ fourierVec5 b = 0 := by
  have hlt : ∀ {x y : Fin 5}, x < y → fourierVec5 x ⬝ᵥ fourierVec5 y = 0 := by
    refine @fin5_lt_forall (fun x y ↦ fourierVec5 x ⬝ᵥ fourierVec5 y = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [dotProduct, fourierVec5, Fin.sum_univ_five, cos_two_pi_mul_div_five,
        sin_two_pi_mul_div_five, cos_four_pi_mul_div_five, sin_four_pi_mul_div_five,
        fin5Cos2, fin5Sin2, fin5Cos4, fin5Sin4, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · ring
    · ring
    · ring
    · ring
    · ring
    · linear_combination -goldenRatio_sq
    · ring
    · ring
    · ring
    · ring
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt h
  · exact absurd rfl hab
  · rw [dotProduct_comm]; exact hlt h

private theorem fourierVec5_sum_eq_zero {k : Fin 5} (hk : k ≠ 0) :
    ∑ j : Fin 5, fourierVec5 k j = 0 := by
  simpa [dotProduct, fourierVec5] using fourierVec5_dot_ne hk.symm

private theorem fourierVec5_dot_const {k : Fin 5} (hk : k ≠ 0) (c : ℝ) :
    fourierVec5 k ⬝ᵥ (fun _ ↦ c) = 0 := by
  simp [dotProduct, ← Finset.sum_mul, fourierVec5_sum_eq_zero hk]

private theorem eq_zero_of_sum_smul_eq_zero_of_orthogonal {n : ℕ} {v : Fin n → (Fin n → ℝ)}
    (horth : ∀ a b, a ≠ b → v a ⬝ᵥ v b = 0) (hne : ∀ a, 0 < v a ⬝ᵥ v a)
    {c : Fin n → ℝ} (hc : ∑ a : Fin n, c a • v a = 0) :
    ∀ a : Fin n, c a = 0 := by
  intro a
  have hdot : (v a) ⬝ᵥ (∑ b : Fin n, c b • v b) = 0 := by rw [hc, dotProduct_zero]
  rw [dotProduct_sum] at hdot; simp_rw [dotProduct_smul, smul_eq_mul] at hdot
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by rw [horth a b hba.symm, mul_zero])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (ne_of_gt (hne a))

/-- Discrete orthogonality and linear independence of the five `Fin 5` Fourier modes
`{1, cos(2πj/5), sin(2πj/5), cos(4πj/5), sin(4πj/5)}`: any vanishing linear combination over
all `j : Fin 5` has all five coefficients equal to `0`. -/
theorem fin5_fourier_linearIndependent {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (h : ∀ j : Fin 5,
      c₀ + c₁ * Real.cos (2 * Real.pi * (j : ℝ) / 5) +
        c₂ * Real.sin (2 * Real.pi * (j : ℝ) / 5) +
        c₃ * Real.cos (4 * Real.pi * (j : ℝ) / 5) +
        c₄ * Real.sin (4 * Real.pi * (j : ℝ) / 5) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  let c : Fin 5 → ℝ := ![c₀, c₁, c₂, c₃, c₄]
  have hsum : ∑ a : Fin 5, c a • fourierVec5 a = 0 := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five,
      Pi.zero_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fourierVec5]
    simpa [mul_one, add_assoc] using h j
  have hpos : ∀ a : Fin 5, 0 < fourierVec5 a ⬝ᵥ fourierVec5 a := fun a ↦ by
    rw [fourierVec5_dot_self]; split_ifs <;> norm_num
  have h0 := eq_zero_of_sum_smul_eq_zero_of_orthogonal (fun a b hab ↦ fourierVec5_dot_ne hab) hpos
    hsum
  exact ⟨h0 0, h0 1, h0 2, h0 3, h0 4⟩

/-! ### 4. Optimal Gram factor `wheelU`, correlation matrix `wheelOpt`, and rank `3` -/

/-- The `6 × 3` unit-row Gram factor of the unique rank-`3` optimum of `wheelGraph6`:
row `0` is `(0, 0, 1)` and row `j.succ` is `(s cos(4πj/5), s sin(4πj/5), -a)`. -/
def wheelU : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of <| Fin.cases (fun k ↦ match k with | 0 => 0 | 1 => 0 | 2 => 1)
    fun j k ↦ match k with
      | 0 => wheelS * Real.cos (4 * Real.pi * (j : ℝ) / 5)
      | 1 => wheelS * Real.sin (4 * Real.pi * (j : ℝ) / 5)
      | 2 => -wheelA

/-- Definitional equation for `MaxCut.wheelU`. -/
theorem wheelU_def :
    wheelU = Matrix.of (Fin.cases (fun k ↦ match k with | 0 => (0 : ℝ) | 1 => 0 | 2 => 1)
      fun j k ↦ match k with
        | 0 => wheelS * Real.cos (4 * Real.pi * (j : ℝ) / 5)
        | 1 => wheelS * Real.sin (4 * Real.pi * (j : ℝ) / 5)
        | 2 => -wheelA) := rfl

@[simp, grind =] theorem wheelU_zero_zero : wheelU 0 0 = 0 := rfl
@[simp, grind =] theorem wheelU_zero_one : wheelU 0 1 = 0 := rfl
@[simp, grind =] theorem wheelU_zero_two : wheelU 0 2 = 1 := rfl
@[simp, grind =] theorem wheelU_succ_zero (j : Fin 5) :
    wheelU j.succ 0 = wheelS * Real.cos (4 * Real.pi * (j : ℝ) / 5) := rfl
@[simp, grind =] theorem wheelU_succ_one (j : Fin 5) :
    wheelU j.succ 1 = wheelS * Real.sin (4 * Real.pi * (j : ℝ) / 5) := rfl
@[simp, grind =] theorem wheelU_succ_two (j : Fin 5) : wheelU j.succ 2 = -wheelA := rfl

private theorem dotProduct_finCases (a b : ℝ) (f g : Fin 5 → ℝ) :
    Fin.cases a f ⬝ᵥ Fin.cases b g = a * b + f ⬝ᵥ g := by
  simp [dotProduct, Fin.sum_univ_succ]

private theorem dot_fc_const (c y₀ d : ℝ) {k : Fin 5} (hk : k ≠ 0) :
    Fin.cases 0 (c • fourierVec5 k) ⬝ᵥ Fin.cases y₀ (fun _ ↦ d) = 0 := by
  rw [dotProduct_finCases, zero_mul, zero_add, smul_dotProduct, smul_eq_mul,
    fourierVec5_dot_const hk, mul_zero]

private theorem dot_fc_fourier (c₁ c₂ : ℝ) {k₁ k₂ : Fin 5} (h : k₁ ≠ k₂) :
    Fin.cases 0 (c₁ • fourierVec5 k₁) ⬝ᵥ Fin.cases 0 (c₂ • fourierVec5 k₂) = 0 := by
  rw [dotProduct_finCases, zero_mul, zero_add, dotProduct_smul, smul_dotProduct,
    fourierVec5_dot_ne h, smul_zero, smul_zero]

private theorem dot_fc_fourier1 (c : ℝ) {k₁ k₂ : Fin 5} (h : k₁ ≠ k₂) :
    Fin.cases 0 (c • fourierVec5 k₁) ⬝ᵥ Fin.cases 0 (fourierVec5 k₂) = 0 := by
  simpa using dot_fc_fourier c 1 h

private theorem dot_fc_const1 (y₀ d : ℝ) {k : Fin 5} (hk : k ≠ 0) :
    Fin.cases 0 (fourierVec5 k) ⬝ᵥ Fin.cases y₀ (fun _ ↦ d) = 0 := by
  simpa using dot_fc_const 1 y₀ d hk

private theorem wheelU_col_zero : wheelU.col 0 = Fin.cases 0 (wheelS • fourierVec5 3) := by
  ext i; cases i using Fin.cases <;> rfl
private theorem wheelU_col_one : wheelU.col 1 = Fin.cases 0 (wheelS • fourierVec5 4) := by
  ext i; cases i using Fin.cases <;> rfl
private theorem wheelU_col_two : wheelU.col 2 = Fin.cases 1 (fun _ ↦ -wheelA) := by
  ext i; cases i using Fin.cases <;> rfl

/-- Every row of `MaxCut.wheelU` is a unit vector in `ℝ³`. -/
theorem wheelU_mem_unitRowMatrices : wheelU ∈ Matrix.unitRowMatrices 6 3 := by
  rw [Matrix.mem_unitRowMatrices_iff]; intro i; cases i using Fin.cases with
  | zero => simp [Fin.sum_univ_three]
  | succ j =>
    rw [Fin.sum_univ_three]; simp only [wheelU_succ_zero, wheelU_succ_one, wheelU_succ_two,
      mul_pow, neg_sq]
    linear_combination wheelS_sq_add_wheelA_sq +
      wheelS ^ 2 * Real.cos_sq_add_sin_sq (4 * Real.pi * (j : ℝ) / 5)

/-- `wheelUᵀ * wheelU` is a strictly positive `3 × 3` diagonal matrix. -/
theorem wheelU_transpose_mul_wheelU :
    wheelUᵀ * wheelU =
      Matrix.diagonal ![5 / 2 * wheelS ^ 2, 5 / 2 * wheelS ^ 2, 1 + 5 * wheelA ^ 2] := by
  have h00 : wheelU.col 0 ⬝ᵥ wheelU.col 0 = 5 / 2 * wheelS ^ 2 := by
    rw [wheelU_col_zero, dotProduct_finCases, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      fourierVec5_dot_self 3]; norm_num; ring
  have h01 : wheelU.col 0 ⬝ᵥ wheelU.col 1 = 0 := by
    rw [wheelU_col_zero, wheelU_col_one]; exact dot_fc_fourier _ _ (by decide)
  have h02 : wheelU.col 0 ⬝ᵥ wheelU.col 2 = 0 := by
    rw [wheelU_col_zero, wheelU_col_two]; exact dot_fc_const _ _ _ (by decide)
  have h11 : wheelU.col 1 ⬝ᵥ wheelU.col 1 = 5 / 2 * wheelS ^ 2 := by
    rw [wheelU_col_one, dotProduct_finCases, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      fourierVec5_dot_self 4]; norm_num; ring
  have h12 : wheelU.col 1 ⬝ᵥ wheelU.col 2 = 0 := by
    rw [wheelU_col_one, wheelU_col_two]; exact dot_fc_const _ _ _ (by decide)
  have h22 : wheelU.col 2 ⬝ᵥ wheelU.col 2 = 1 + 5 * wheelA ^ 2 := by
    rw [wheelU_col_two, dotProduct_finCases]; simp [dotProduct]; ring
  ext a b; rw [show (wheelUᵀ * wheelU) a b = wheelU.col a ⬝ᵥ wheelU.col b by
    simp [Matrix.mul_apply, dotProduct], Matrix.diagonal_apply]
  revert a b
  refine fin3_forall
    (fin3_forall (by simpa using h00) (by simpa using h01) (by simpa using h02))
    (fin3_forall (by rw [dotProduct_comm]; simpa using h01) (by simpa using h11)
      (by simpa using h12))
    (fin3_forall (by rw [dotProduct_comm]; simpa using h02)
      (by rw [dotProduct_comm]; simpa using h12) (by simpa using h22))

/-- The three columns of `MaxCut.wheelU` are linearly independent over `ℝ`. -/
theorem linearIndependent_wheelU_col : LinearIndependent ℝ (fun j ↦ wheelU.col j) := by
  refine Matrix.mulVec_injective_iff.mp fun c₁ c₂ h ↦ ?_
  have hmul : (wheelUᵀ * wheelU) *ᵥ (c₁ - c₂) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero.mpr h, Matrix.mulVec_zero]
  rw [wheelU_transpose_mul_wheelU] at hmul
  have hpos : ∀ j : Fin 3,
      0 < ![5 / 2 * wheelS ^ 2, 5 / 2 * wheelS ^ 2, 1 + 5 * wheelA ^ 2] j :=
    fin3_forall (by dsimp; positivity [wheelS_pos]) (by dsimp; positivity [wheelS_pos])
      (by dsimp; positivity)
  ext j; have hj := congrFun hmul j; rw [Matrix.mulVec_diagonal] at hj; rw [← sub_eq_zero]
  exact (mul_eq_zero.mp hj).resolve_left (ne_of_gt (hpos j))

/-- The `3 × 3` identity matrix lies in `MaxCut.paramOptSet wheelU`. -/
theorem one_mem_paramOptSet_wheelU : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ paramOptSet wheelU := by
  rw [mem_paramOptSet_iff_mul_transpose_diag]
  refine ⟨Matrix.isSymm_one, Matrix.PosSemidef.one, fun i ↦ ?_⟩
  rw [Matrix.mul_one]
  exact (Matrix.mem_unitRowMatrices_iff_isStandardized_mul_transpose_self.mp
    wheelU_mem_unitRowMatrices) i

/-- The rank-`3` optimal correlation matrix `wheelOpt = wheelU * wheelUᵀ` for the six-vertex
wheel. -/
def wheelOpt : Matrix (Fin 6) (Fin 6) ℝ := wheelU * wheelUᵀ

/-- Definitional equation for `MaxCut.wheelOpt`. -/
theorem wheelOpt_def : wheelOpt = wheelU * wheelUᵀ := rfl

/-- `MaxCut.wheelOpt` belongs to `Matrix.elliptope 6`. -/
theorem wheelOpt_mem_elliptope : wheelOpt ∈ Matrix.elliptope 6 :=
  Matrix.mul_transpose_self_mem_elliptope wheelU_mem_unitRowMatrices

/-- `MaxCut.wheelOpt` has rank `3`. -/
theorem wheelOpt_rank : wheelOpt.rank = 3 := by
  rw [wheelOpt_def, show wheelU * wheelUᵀ = wheelU * (1 : Matrix (Fin 3) (Fin 3) ℝ) * wheelUᵀ
      by rw [Matrix.mul_one],
    rank_mul_mul_transpose_of_linearIndependent linearIndependent_wheelU_col,
    Matrix.rank_one, Fintype.card_fin]

/-! ### 5. Orthogonal eigenspace helper and dual slack `wheelSlack` -/

private lemma posSemidef_and_ker_of_orthogonal_eigenvectors {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (v : Fin n → (Fin n → ℝ)) (μ : Fin n → ℝ)
    (horth : ∀ a b, a ≠ b → v a ⬝ᵥ v b = 0) (hne : ∀ a, 0 < v a ⬝ᵥ v a)
    (heig : ∀ a, S *ᵥ v a = μ a • v a) (hμ : ∀ a, 0 ≤ μ a) :
    S.PosSemidef ∧
      ∀ {P : Fin n → Prop}, (∀ a, P a → μ a = 0) → (∀ a, ¬ P a → 0 < μ a) →
        ∀ x : Fin n → ℝ, S *ᵥ x = 0 ↔ x ∈ Submodule.span ℝ (v '' {a | P a}) := by
  have hli : LinearIndependent ℝ v :=
    Fintype.linearIndependent_iff.mpr fun _ ↦ eq_zero_of_sum_smul_eq_zero_of_orthogonal horth hne
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin])
  have hexp : ∀ x : Fin n → ℝ, ∃ c : Fin n → ℝ, x = ∑ a : Fin n, c a • v a := fun x ↦ by
    have hx : x ∈ Submodule.span ℝ (Set.range v) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, hc⟩ := hx; exact ⟨c, hc.symm⟩
  have hpsd : S.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr hS, fun x ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hexp x
    rw [star_trivial, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, heig, smul_smul, dotProduct_sum, sum_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by rw [horth b a hba, mul_zero, mul_zero])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    rw [show c a * (c a * μ a * (v a ⬝ᵥ v a)) = (c a ^ 2) * μ a * (v a ⬝ᵥ v a) by ring]
    exact mul_nonneg (mul_nonneg (sq_nonneg (c a)) (hμ a)) (hne a).le
  refine ⟨hpsd, fun {P} hP0 hPpos x ↦ ⟨fun hx0 ↦ ?_, fun hxmem ↦ ?_⟩⟩
  · obtain ⟨c, rfl⟩ := hexp x
    have hc_eig : ∑ a : Fin n, (c a * μ a) • v a = 0 := by
      simpa [Matrix.mulVec_sum, Matrix.mulVec_smul, heig, smul_smul] using hx0
    have hcμ := eq_zero_of_sum_smul_eq_zero_of_orthogonal horth hne hc_eig
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    by_cases ha : P a
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    · rw [(mul_eq_zero.mp (hcμ a)).resolve_right (ne_of_gt (hPpos a ha)), zero_smul]
      exact Submodule.zero_mem _
  · refine Submodule.span_induction ?_ (by rw [Matrix.mulVec_zero])
      (fun _ _ _ _ hu hv ↦ by rw [Matrix.mulVec_add, hu, hv, add_zero])
      (fun r _ _ hu ↦ by rw [Matrix.mulVec_smul, hu, smul_zero]) hxmem
    rintro _ ⟨a, ha, rfl⟩; rw [heig a, hP0 a ha, zero_smul]

/-- The optimal dual slack matrix `S` for `SimpleGraph.wheelGraph6`: `5 / wheelB` at `(0, 0)`,
`1` on hub-cycle edges, and `A_C + goldenRatio • 1` on the `5`-cycle. -/
def wheelSlack : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).adj +
    Matrix.diagonal (Fin.cases (5 / wheelB) fun _ ↦ goldenRatio)

/-- Definitional equation for `MaxCut.wheelSlack`. -/
theorem wheelSlack_def :
    wheelSlack = Matrix.of (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).adj +
      Matrix.diagonal (Fin.cases (5 / wheelB) fun _ ↦ goldenRatio) := rfl

@[simp, grind =] theorem wheelSlack_zero_zero : wheelSlack 0 0 = 5 / wheelB := by
  simp [wheelSlack_def]

@[simp, grind =] theorem wheelSlack_zero_succ (j : Fin 5) : wheelSlack 0 j.succ = 1 := by
  simp [wheelSlack_def, (Fin.succ_ne_zero j).symm]

@[simp, grind =] theorem wheelSlack_succ_zero (i : Fin 5) : wheelSlack i.succ 0 = 1 := by
  simp [wheelSlack_def, Fin.succ_ne_zero i]

@[simp, grind =] theorem wheelSlack_succ_succ (i j : Fin 5) :
    wheelSlack i.succ j.succ =
      (if (SimpleGraph.cycleGraph 5).Adj i j then (1 : ℝ) else 0) +
        if i = j then goldenRatio else 0 := by simp [wheelSlack_def, Matrix.diagonal_apply]

/-- `MaxCut.wheelSlack` is symmetric. -/
theorem wheelSlack_isSymm : wheelSlack.IsSymm := by
  ext i j; rw [Matrix.transpose_apply, wheelSlack_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [WeightedGraph.adj_comm, hij, Ne.symm hij]

private theorem cycleGraph5_adj_sum (f : Fin 5 → ℝ) (i : Fin 5) :
    (∑ j : Fin 5, if (SimpleGraph.cycleGraph 5).Adj i j then f j else 0) =
      f (i + 1) + f (i - 1) := by
  have h1 := TauCeti.cycleGraph_adj_add_one (by norm_num : 3 ≤ 5) i
  have h2 : (SimpleGraph.cycleGraph 5).Adj i (i - 1) := by
    rw [SimpleGraph.adj_comm]
    simpa [sub_add_cancel] using TauCeti.cycleGraph_adj_add_one (by norm_num : 3 ≤ 5) (i - 1)
  have hne12 : i + 1 ≠ i - 1 := by fin_cases i <;> decide
  have hmem : ∀ j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔ j = i + 1 ∨ j = i - 1 := fun j ↦
    ⟨fun hij ↦ (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij).elim
      (fun h ↦ Or.inl h) (fun h ↦ Or.inr (eq_sub_of_add_eq h.symm)),
    fun h ↦ h.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)⟩
  simp_rw [hmem]
  have hsplit : ∀ j : Fin 5, (if j = i + 1 ∨ j = i - 1 then f j else 0) =
      (if j = i + 1 then f j else 0) + (if j = i - 1 then f j else 0) := fun j ↦ by
    by_cases hj1 : j = i + 1 <;> by_cases hj2 : j = i - 1
    · exact absurd (hj1.symm.trans hj2) hne12
    · subst hj1; simp [hne12]
    · subst hj2; simp [hne12.symm]
    · simp [hj1, hj2]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private def cycle5EigVal : Fin 5 → ℝ :=
  ![2, goldenRatio - 1, goldenRatio - 1, -goldenRatio, -goldenRatio]

private theorem cycleGraph5_fourier_eig :
    ∀ a i : Fin 5, fourierVec5 a (i + 1) + fourierVec5 a (i - 1) =
      cycle5EigVal a * fourierVec5 a i := by
  have hrow0 : ∀ i : Fin 5,
      fourierVec5 0 (i + 1) + fourierVec5 0 (i - 1) = cycle5EigVal 0 * fourierVec5 0 i := fun i ↦ by
    simp only [fourierVec5, cycle5EigVal, Matrix.cons_val_zero]; norm_num
  have hrow1 : ∀ i : Fin 5,
      fourierVec5 1 (i + 1) + fourierVec5 1 (i - 1) = cycle5EigVal 1 * fourierVec5 1 i := by
    refine fin5_forall ?_ ?_ ?_ ?_ ?_
    all_goals simp only [fourierVec5, cycle5EigVal, cos_two_pi_mul_div_five, fin5Cos2, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, Fin.reduceSub]
    · ring
    · linear_combination -goldenRatio_sq / 2
    · linear_combination goldenRatio_sq / 2
    · linear_combination goldenRatio_sq / 2
    · linear_combination -goldenRatio_sq / 2
  have hrow2 : ∀ i : Fin 5,
      fourierVec5 2 (i + 1) + fourierVec5 2 (i - 1) = cycle5EigVal 2 * fourierVec5 2 i := by
    refine fin5_forall ?_ ?_ ?_ ?_ ?_
    all_goals simp only [fourierVec5, cycle5EigVal, sin_two_pi_mul_div_five, fin5Sin2, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, Fin.reduceSub]
    · ring
    · ring
    · linear_combination -Real.sin (2 * Real.pi / 5) * goldenRatio_sq
    · linear_combination Real.sin (2 * Real.pi / 5) * goldenRatio_sq
    · ring
  have hrow3 : ∀ i : Fin 5,
      fourierVec5 3 (i + 1) + fourierVec5 3 (i - 1) = cycle5EigVal 3 * fourierVec5 3 i := by
    refine fin5_forall ?_ ?_ ?_ ?_ ?_
    all_goals simp only [fourierVec5, cycle5EigVal, cos_four_pi_mul_div_five, fin5Cos4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd,
      Fin.reduceSub]
    · ring
    · linear_combination -goldenRatio_sq / 2
    · linear_combination goldenRatio_sq / 2
    · linear_combination goldenRatio_sq / 2
    · linear_combination -goldenRatio_sq / 2
  have hrow4 : ∀ i : Fin 5,
      fourierVec5 4 (i + 1) + fourierVec5 4 (i - 1) = cycle5EigVal 4 * fourierVec5 4 i := by
    refine fin5_forall ?_ ?_ ?_ ?_ ?_
    all_goals simp only [fourierVec5, cycle5EigVal, sin_four_pi_mul_div_five, fin5Sin4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd,
      Fin.reduceSub]
    · ring
    · linear_combination Real.sin (2 * Real.pi / 5) * goldenRatio_sq
    · ring
    · ring
    · linear_combination -Real.sin (2 * Real.pi / 5) * goldenRatio_sq
  exact fin5_forall hrow0 hrow1 hrow2 hrow3 hrow4

private theorem wheelSlack_mulVec_finCases (x₀ : ℝ) (y : Fin 5 → ℝ) :
    (wheelSlack *ᵥ Fin.cases x₀ y) 0 = 5 / wheelB * x₀ + ∑ j : Fin 5, y j ∧
      ∀ i : Fin 5, (wheelSlack *ᵥ Fin.cases x₀ y) i.succ =
        x₀ + (y (i + 1) + y (i - 1)) + goldenRatio * y i := by
  refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ], fun i ↦ ?_⟩
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [wheelSlack_succ_zero, wheelSlack_succ_succ, Fin.cases_zero, Fin.cases_succ,
    one_mul, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  linarith [cycleGraph5_adj_sum y i]

private theorem wheelSlack_mulVec_fourier (k : Fin 5) (hk : k ≠ 0) (c μ : ℝ)
    (heig : ∀ i : Fin 5,
      fourierVec5 k (i + 1) + fourierVec5 k (i - 1) = (μ - goldenRatio) * fourierVec5 k i) :
    wheelSlack *ᵥ Fin.cases 0 (c • fourierVec5 k) = μ • Fin.cases 0 (c • fourierVec5 k) := by
  ext i; cases i using Fin.cases with
  | zero =>
    rw [(wheelSlack_mulVec_finCases 0 (c • fourierVec5 k)).1]
    simp [← Finset.mul_sum, fourierVec5_sum_eq_zero hk]
  | succ i =>
    rw [(wheelSlack_mulVec_finCases 0 (c • fourierVec5 k)).2 i]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cases_succ, zero_add]
    linear_combination c * heig i

private def wheelEigVec : Fin 6 → Fin 6 → ℝ :=
  ![wheelU.col 0, wheelU.col 1, wheelU.col 2,
    Fin.cases 0 (fourierVec5 1), Fin.cases 0 (fourierVec5 2), Fin.cases 5 fun _ ↦ wheelB]

private def wheelEigVal : Fin 6 → ℝ := ![0, 0, 0, Real.sqrt 5, Real.sqrt 5, 5]

private theorem wheelEigVec_dot_self : ∀ a : Fin 6, 0 < wheelEigVec a ⬝ᵥ wheelEigVec a :=
  fin6_forall
    (by dsimp [wheelEigVec]; rw [wheelU_col_zero, dotProduct_finCases, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, fourierVec5_dot_self 3]
        simp only [mul_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, zero_add]
        positivity [wheelS_pos])
    (by dsimp [wheelEigVec]; rw [wheelU_col_one, dotProduct_finCases, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, fourierVec5_dot_self 4]
        simp only [mul_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, zero_add]
        positivity [wheelS_pos])
    (by dsimp [wheelEigVec]; rw [wheelU_col_two, dotProduct_finCases]
        simp only [dotProduct, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        nlinarith [wheelA_pos])
    (by dsimp [wheelEigVec]; rw [dotProduct_finCases, fourierVec5_dot_self 1]; norm_num)
    (by dsimp [wheelEigVec]; rw [dotProduct_finCases, fourierVec5_dot_self 2]; norm_num)
    (by dsimp [wheelEigVec]; rw [dotProduct_finCases]
        simp only [dotProduct, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        nlinarith [wheelB_pos])

private theorem wheelEigVec_dot_ne {a b : Fin 6} (hab : a ≠ b) :
    wheelEigVec a ⬝ᵥ wheelEigVec b = 0 := by
  have hlt : ∀ {x y : Fin 6}, x < y → wheelEigVec x ⬝ᵥ wheelEigVec y = 0 :=
    @fin6_lt_forall (fun x y ↦ wheelEigVec x ⬝ᵥ wheelEigVec y = 0)
      (by dsimp [wheelEigVec]; rw [wheelU_col_zero, wheelU_col_one]
          exact dot_fc_fourier _ _ (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_zero, wheelU_col_two]
          exact dot_fc_const _ _ _ (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_zero]; exact dot_fc_fourier1 wheelS (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_zero]; exact dot_fc_fourier1 wheelS (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_zero]; exact dot_fc_const _ _ _ (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_one, wheelU_col_two]
          exact dot_fc_const _ _ _ (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_one]; exact dot_fc_fourier1 wheelS (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_one]; exact dot_fc_fourier1 wheelS (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_one]; exact dot_fc_const _ _ _ (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_two, dotProduct_comm]
          exact dot_fc_const1 1 (-wheelA) (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_two, dotProduct_comm]
          exact dot_fc_const1 1 (-wheelA) (by decide))
      (by dsimp [wheelEigVec]; rw [wheelU_col_two, dotProduct_finCases]
          simp only [dotProduct, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          linear_combination (-5 : ℝ) * wheelB_mul_wheelA)
      (by dsimp [wheelEigVec]; simpa using dot_fc_fourier1 1 (k₁ := 1) (k₂ := 2) (by decide))
      (by dsimp [wheelEigVec]; exact dot_fc_const1 5 wheelB (by decide))
      (by dsimp [wheelEigVec]; exact dot_fc_const1 5 wheelB (by decide))
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt h
  · exact absurd rfl hab
  · rw [dotProduct_comm]; exact hlt h

private theorem wheelSlack_mulVec_eig :
    ∀ a : Fin 6, wheelSlack *ᵥ wheelEigVec a = wheelEigVal a • wheelEigVec a := by
  have h5 : 2 * goldenRatio - 1 = Real.sqrt 5 := by rw [goldenRatio_def]; ring
  exact fin6_forall
    (by dsimp [wheelEigVec, wheelEigVal]; rw [wheelU_col_zero]
        exact wheelSlack_mulVec_fourier 3 (by decide) wheelS 0 fun i ↦ by
          rw [cycleGraph5_fourier_eig 3 i]; simp [cycle5EigVal])
    (by dsimp [wheelEigVec, wheelEigVal]; rw [wheelU_col_one]
        exact wheelSlack_mulVec_fourier 4 (by decide) wheelS 0 fun i ↦ by
          rw [cycleGraph5_fourier_eig 4 i]; simp [cycle5EigVal])
    (by dsimp [wheelEigVec, wheelEigVal]; rw [wheelU_col_two]; ext i; cases i using Fin.cases with
      | zero => rw [(wheelSlack_mulVec_finCases 1 (fun _ ↦ -wheelA)).1, zero_smul]
                rw [show 5 / wheelB = 5 * wheelA by rw [wheelA_def, div_eq_mul_inv]]; simp
      | succ i => rw [(wheelSlack_mulVec_finCases 1 (fun _ ↦ -wheelA)).2 i]
                  simp only [Pi.smul_apply, smul_eq_mul, Fin.cases_succ, zero_mul]
                  have hba : 1 + (-wheelA + -wheelA) + goldenRatio * -wheelA =
                      1 - wheelB * wheelA := by rw [wheelB_def]; ring
                  linarith [wheelB_mul_wheelA])
    (by dsimp [wheelEigVec, wheelEigVal]
        simpa using wheelSlack_mulVec_fourier 1 (by decide) 1 (Real.sqrt 5) fun i ↦ by
          rw [cycleGraph5_fourier_eig 1 i]; dsimp [cycle5EigVal]; rw [← h5]; ring)
    (by dsimp [wheelEigVec, wheelEigVal]
        simpa using wheelSlack_mulVec_fourier 2 (by decide) 1 (Real.sqrt 5) fun i ↦ by
          rw [cycleGraph5_fourier_eig 2 i]; dsimp [cycle5EigVal]; rw [← h5]; ring)
    (by dsimp [wheelEigVec, wheelEigVal]; ext i; cases i using Fin.cases with
      | zero => rw [(wheelSlack_mulVec_finCases 5 (fun _ ↦ wheelB)).1]
                simp only [Pi.smul_apply, smul_eq_mul, Fin.cases_zero, Finset.sum_const,
                  Finset.card_fin, nsmul_eq_mul]
                linear_combination 5 * five_div_wheelB_add_wheelB
      | succ i => rw [(wheelSlack_mulVec_finCases 5 (fun _ ↦ wheelB)).2 i]
                  simp only [Pi.smul_apply, smul_eq_mul, Fin.cases_succ]
                  have hsq : 5 + wheelB ^ 2 = 5 * wheelB := by
                    rw [wheelB_def]; linear_combination goldenRatio_sq
                  have hrew : 5 + (wheelB + wheelB) + goldenRatio * wheelB = 5 + wheelB ^ 2 := by
                    rw [wheelB_def]; ring
                  linarith)

private theorem wheelSlack_posSemidef_and_ker :
    wheelSlack.PosSemidef ∧
      ∀ x : Fin 6 → ℝ, wheelSlack *ᵥ x = 0 ↔
        x ∈ Submodule.span ℝ (Set.range fun j : Fin 3 ↦ wheelU.col j) := by
  have hμ : ∀ a : Fin 6, 0 ≤ wheelEigVal a :=
    fin6_forall le_rfl le_rfl le_rfl (Real.sqrt_nonneg 5) (Real.sqrt_nonneg 5)
      (by dsimp [wheelEigVal]; norm_num)
  obtain ⟨hpsd, hker⟩ := posSemidef_and_ker_of_orthogonal_eigenvectors wheelSlack_isSymm wheelEigVec
    wheelEigVal (fun a b hab ↦ wheelEigVec_dot_ne hab) wheelEigVec_dot_self wheelSlack_mulVec_eig
    hμ
  refine ⟨hpsd, fun x ↦ ?_⟩
  have hP0 : ∀ a : Fin 6, a.val < 3 → wheelEigVal a = 0 :=
    fin6_forall (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ by omega)
      (fun h ↦ by omega) (fun h ↦ by omega)
  have hPpos : ∀ a : Fin 6, ¬ a.val < 3 → 0 < wheelEigVal a :=
    fin6_forall (fun h ↦ absurd (by decide) h) (fun h ↦ absurd (by decide) h)
      (fun h ↦ absurd (by decide) h) (fun _ ↦ Real.sqrt_pos.mpr (by norm_num))
      (fun _ ↦ Real.sqrt_pos.mpr (by norm_num)) (fun _ ↦ by dsimp [wheelEigVal]; norm_num)
  have hP := hker hP0 hPpos x
  have him : wheelEigVec '' {a : Fin 6 | a.val < 3} =
      Set.range (fun j : Fin 3 ↦ wheelU.col j) := by
    ext y; constructor
    · rintro ⟨a, ha, rfl⟩
      revert a; refine fin6_forall (fun _ ↦ ⟨0, rfl⟩) (fun _ ↦ ⟨1, rfl⟩) (fun _ ↦ ⟨2, rfl⟩)
        (fun h ↦ by simp at h) (fun h ↦ by simp at h) (fun h ↦ by simp at h)
    · rintro ⟨j, rfl⟩; exact ⟨j.castLE (by omega), by simp, by fin_cases j <;> rfl⟩
  rwa [him] at hP

/-- `MaxCut.wheelSlack` is positive semidefinite. -/
theorem wheelSlack_posSemidef : wheelSlack.PosSemidef := wheelSlack_posSemidef_and_ker.1

/-- `wheelSlack * X = 0` holds if and only if the column space of `X` lies in the column space
of `MaxCut.wheelU`. -/
theorem wheelSlack_mul_eq_zero_iff_range_le {m : ℕ} (X : Matrix (Fin 6) (Fin m) ℝ) :
    wheelSlack * X = 0 ↔
      LinearMap.range (Matrix.toLin' X) ≤
        Submodule.span ℝ (Set.range fun j : Fin 3 ↦ wheelU.col j) := by
  rw [range_toLin'_le_iff_col_mem]; constructor
  · intro h j; rw [← wheelSlack_posSemidef_and_ker.2]; ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun₂ h i j
  · intro h; ext i j; have hj := (wheelSlack_posSemidef_and_ker.2 (X.col j)).mpr (h j)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hj i

/-- `wheelSlack * wheelU = 0`. -/
theorem wheelSlack_mul_wheelU : wheelSlack * wheelU = 0 :=
  (wheelSlack_mul_eq_zero_iff_range_le wheelU).mpr
    ((range_toLin'_le_iff_col_mem wheelU _).mpr fun j ↦ Submodule.subset_span ⟨j, rfl⟩)

/-- `wheelSlack * wheelOpt = 0`. -/
theorem wheelSlack_mul_wheelOpt : wheelSlack * wheelOpt = 0 := by
  rw [wheelOpt_def, ← Matrix.mul_assoc, wheelSlack_mul_wheelU, Matrix.zero_mul]

/-- Exact dual-slack identity for `WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6`:
`sdpObj X = (23 + 4 * goldenRatio) / 4 - (1 / 4) * ⟨wheelSlack, X⟩` for standardized `X`. -/
theorem sdpObj_wheelGraph6_eq {X : Matrix (Fin 6) (Fin 6) ℝ} (hX : X.IsStandardized) :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).sdpObj X =
      (23 + 4 * goldenRatio) / 4 -
        (1 / 4 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, wheelSlack i j * X i j := by
  let G := WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6
  change G.sdpObj X = _; rw [G.sdpObj_eq_totalWeight_sub hX]
  have hsum_adj : ∑ i : Fin 6, ∑ j : Fin 6, G.adj i j = 20 := by
    have hcyc : ∀ a : Fin 5,
        ∑ b : Fin 5, (if (SimpleGraph.cycleGraph 5).Adj a b then (1 : ℝ) else 0) = 2 := fun a ↦
      (cycleGraph5_adj_sum (fun _ ↦ (1 : ℝ)) a).trans (by norm_num)
    rw [Fin.sum_univ_succ]
    simp only [G, WeightedGraph.ofSimpleGraph_adj, SimpleGraph.wheelGraph6_adj_zero_succ,
      SimpleGraph.wheelGraph6_adj_succ_zero, SimpleGraph.wheelGraph6_adj_succ_succ,
      Fin.sum_univ_succ, SimpleGraph.irrefl, ↓reduceIte, zero_add, hcyc]; norm_num
  have hsum_slack : ∑ i : Fin 6, ∑ j : Fin 6, wheelSlack i j * X i j =
      (∑ i : Fin 6, ∑ j : Fin 6, G.adj i j * X i j) + (3 + 4 * goldenRatio) := by
    have hdiag_sum :
        ∑ i : Fin 6, (Fin.cases (5 / wheelB) (fun _ ↦ goldenRatio) i) * X i i =
          3 + 4 * goldenRatio := by
      rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, hX.diag_apply, mul_one,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linear_combination five_div_wheelB
    simp_rw [wheelSlack_def, Matrix.add_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    congr 1; simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; exact hdiag_sum
  rw [hsum_adj, hsum_slack]; ring

/-- Upper bound `G.sdpObj X ≤ (23 + 4 * goldenRatio) / 4` on `Matrix.elliptope 6`. -/
theorem sdpObj_wheelGraph6_le {X : Matrix (Fin 6) (Fin 6) ℝ} (hX : X ∈ Matrix.elliptope 6) :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).sdpObj X ≤
      (23 + 4 * goldenRatio) / 4 := by
  rw [sdpObj_wheelGraph6_eq (Matrix.isStandardized_of_mem_elliptope hX)]
  have hnn :=
    posSemidef_sum_mul_nonneg wheelSlack_posSemidef (Matrix.posSemidef_of_mem_elliptope hX)
  linarith

/-- For `X ∈ Matrix.elliptope 6`, `G.sdpObj X = (23 + 4 * goldenRatio) / 4` holds if and only
if the column space of `X` lies in the column space of `MaxCut.wheelU`. -/
theorem sdpObj_wheelGraph6_eq_iff_range_le {X : Matrix (Fin 6) (Fin 6) ℝ}
    (hX : X ∈ Matrix.elliptope 6) :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).sdpObj X =
        (23 + 4 * goldenRatio) / 4 ↔
      LinearMap.range (Matrix.toLin' X) ≤
        Submodule.span ℝ (Set.range fun j : Fin 3 ↦ wheelU.col j) := by
  rw [sdpObj_wheelGraph6_eq (Matrix.isStandardized_of_mem_elliptope hX)]
  have heq : (23 + 4 * goldenRatio) / 4 -
        (1 / 4 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, wheelSlack i j * X i j =
      (23 + 4 * goldenRatio) / 4 ↔
      ∑ i : Fin 6, ∑ j : Fin 6, wheelSlack i j * X i j = 0 := ⟨fun h ↦ by linarith, fun h ↦ by
        linarith⟩
  rw [heq, posSemidef_sum_mul_eq_zero_iff wheelSlack_posSemidef
    (Matrix.posSemidef_of_mem_elliptope hX), wheelSlack_mul_eq_zero_iff_range_le]

/-- `MaxCut.wheelOpt` attains `(23 + 4 * goldenRatio) / 4`. -/
theorem sdpObj_wheelGraph6_wheelOpt :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).sdpObj wheelOpt =
      (23 + 4 * goldenRatio) / 4 :=
  (sdpObj_wheelGraph6_eq_iff_range_le wheelOpt_mem_elliptope).mpr
    ((wheelSlack_mul_eq_zero_iff_range_le wheelOpt).mp wheelSlack_mul_wheelOpt)

/-- The Max-Cut SDP optimal value of `SimpleGraph.wheelGraph6` is `(23 + 4 * goldenRatio) / 4`. -/
theorem sdpVal_wheelGraph6 :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).sdpVal = (23 + 4 * goldenRatio) / 4 :=
  WeightedGraph.sdpVal_eq_of_forall_le _ (fun _ hX ↦ sdpObj_wheelGraph6_le hX)
    wheelOpt_mem_elliptope sdpObj_wheelGraph6_wheelOpt

/-! ### 6. Uniqueness and Theorem `\label{thm:rank3}` -/

/-- The parameter set `MaxCut.paramOptSet wheelU` consists solely of the `3 × 3` identity
matrix. -/
theorem paramOptSet_wheelU_eq_singleton :
    paramOptSet wheelU = {(1 : Matrix (Fin 3) (Fin 3) ℝ)} := by
  ext M; refine ⟨fun hM ↦ ?_, fun hM ↦ hM ▸ one_mem_paramOptSet_wheelU⟩
  rw [Set.mem_singleton_iff]; rw [mem_paramOptSet_iff] at hM
  rcases hM with ⟨hMsymm, _, hquad⟩
  have h22 : M 2 2 = 1 := by simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hquad 0
  have h10 : M 1 0 = M 0 1 := hMsymm.apply 0 1
  have h20 : M 2 0 = M 0 2 := hMsymm.apply 0 2
  have h21 : M 2 1 = M 1 2 := hMsymm.apply 1 2
  have hcyc : ∀ j : Fin 5, (wheelS ^ 2 / 2) * (M 0 0 + M 1 1 - 2) +
      (wheelS ^ 2 / 2) * (M 0 0 - M 1 1) * Real.cos (2 * Real.pi * (j : ℝ) / 5) +
      (-(wheelS ^ 2 * M 0 1)) * Real.sin (2 * Real.pi * (j : ℝ) / 5) +
      (-(2 * wheelA * wheelS * M 0 2)) * Real.cos (4 * Real.pi * (j : ℝ) / 5) +
      (-(2 * wheelA * wheelS * M 1 2)) * Real.sin (4 * Real.pi * (j : ℝ) / 5) = 0 := by
    intro j; let θ : ℝ := 4 * Real.pi * (j : ℝ) / 5
    have hj := hquad j.succ
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, wheelU_succ_zero, wheelU_succ_one,
      wheelU_succ_two] at hj
    have h2θ : 2 * θ = ((j : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * (j : ℝ) / 5 := by
      dsimp [θ]; ring
    have h2θ_cos : Real.cos (2 * θ) = Real.cos (2 * Real.pi * (j : ℝ) / 5) := by
      rw [h2θ, Real.cos_nat_mul_two_pi_sub]
    have h2θ_sin : Real.sin (2 * θ) = -Real.sin (2 * Real.pi * (j : ℝ) / 5) := by
      rw [h2θ, Real.sin_nat_mul_two_pi_sub]
    have hcos_sq : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by rw [Real.cos_two_mul]; ring
    have hsin_sq : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
      rw [Real.cos_two_mul]; linear_combination Real.sin_sq_add_cos_sq θ
    have hsin_two : 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ) := by rw [Real.sin_two_mul]; ring
    have hj' : wheelS * Real.cos θ * (M 0 0 * (wheelS * Real.cos θ) +
          M 0 1 * (wheelS * Real.sin θ) + M 0 2 * -wheelA) +
        wheelS * Real.sin θ * (M 1 0 * (wheelS * Real.cos θ) +
          M 1 1 * (wheelS * Real.sin θ) + M 1 2 * -wheelA) +
        -wheelA * (M 2 0 * (wheelS * Real.cos θ) + M 2 1 * (wheelS * Real.sin θ) +
          M 2 2 * -wheelA) = 1 := hj
    change (wheelS ^ 2 / 2) * (M 0 0 + M 1 1 - 2) +
        (wheelS ^ 2 / 2) * (M 0 0 - M 1 1) * Real.cos (2 * Real.pi * (j : ℝ) / 5) +
        (-(wheelS ^ 2 * M 0 1)) * Real.sin (2 * Real.pi * (j : ℝ) / 5) +
        (-(2 * wheelA * wheelS * M 0 2)) * Real.cos θ +
        (-(2 * wheelA * wheelS * M 1 2)) * Real.sin θ = 0
    rw [← h2θ_cos, show Real.sin (2 * Real.pi * (j : ℝ) / 5) = -Real.sin (2 * θ) by linarith]
    linear_combination hj' - wheelS_sq_add_wheelA_sq - wheelA ^ 2 * h22 -
      (wheelS ^ 2 * M 0 0) * hcos_sq - (wheelS ^ 2 * M 1 1) * hsin_sq -
      (wheelS ^ 2 * M 0 1) * hsin_two - (wheelS ^ 2 * Real.cos θ * Real.sin θ) * h10 +
      (wheelA * wheelS * Real.cos θ) * h20 + (wheelA * wheelS * Real.sin θ) * h21
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := fin5_fourier_linearIndependent hcyc
  have hs_ne : wheelS ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt wheelS_pos)
  have has_ne : 2 * wheelA * wheelS ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt wheelA_pos)) (ne_of_gt wheelS_pos)
  have hsum01 : M 0 0 + M 1 1 - 2 = 0 :=
    (mul_eq_zero.mp hc0).resolve_left (div_ne_zero hs_ne two_ne_zero)
  have hdiff01 : M 0 0 - M 1 1 = 0 :=
    (mul_eq_zero.mp hc1).resolve_left (div_ne_zero hs_ne two_ne_zero)
  have h00 : M 0 0 = 1 := by linarith
  have h11 : M 1 1 = 1 := by linarith
  have h01 : M 0 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc2)).resolve_left hs_ne
  have h02 : M 0 2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc3)).resolve_left has_ne
  have h12 : M 1 2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc4)).resolve_left has_ne
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [h00, h11, h22, h01, h01 ▸ h10, h02, h02 ▸ h20, h12, h12 ▸ h21]

/-- The optimal face of `SimpleGraph.wheelGraph6` is `{wheelOpt}`. -/
theorem optFace_wheelGraph6_eq_singleton :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).optFace = {wheelOpt} := by
  have hbij := bijOn_paramOptSet (Submodule.span ℝ (Set.range fun j : Fin 3 ↦ wheelU.col j))
    wheelU linearIndependent_wheelU_col rfl
  have hface : (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).optFace =
      {X ∈ Matrix.elliptope 6 |
        LinearMap.range (Matrix.toLin' X) ≤
          Submodule.span ℝ (Set.range fun j : Fin 3 ↦ wheelU.col j)} := by
    rw [WeightedGraph.optFace_eq_of_sdpVal_eq _ sdpVal_wheelGraph6]
    ext X; exact and_congr_right fun hX ↦ sdpObj_wheelGraph6_eq_iff_range_le hX
  rw [hface, ← hbij.image_eq, paramOptSet_wheelU_eq_singleton, Set.image_singleton,
    Matrix.mul_one, ← wheelOpt_def]

/-- `MaxCut.wheelOpt` is the unique optimal solution of the Max-Cut SDP for
`SimpleGraph.wheelGraph6`. -/
theorem isUniqueOpt_wheelGraph6 :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).IsUniqueOpt wheelOpt :=
  (WeightedGraph.isUniqueOpt_iff _).mpr optFace_wheelGraph6_eq_singleton

/-- The Max-Cut SDP optimal rank of `SimpleGraph.wheelGraph6` is `3`. -/
theorem optRank_wheelGraph6 :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).optRank = 3 := by
  rw [WeightedGraph.optRank_eq_of_isUniqueOpt _ isUniqueOpt_wheelGraph6, wheelOpt_rank]

/-- **Theorem (`\label{thm:rank3}`, canonical `wheelGraph6`)**: `SimpleGraph.wheelGraph6` is
connected, has unique optimal Max-Cut SDP solution `MaxCut.wheelOpt` of rank `3`, optimal rank
`3`, and SDP optimal value `(23 + 4 * goldenRatio) / 4`. -/
theorem wheelGraph6_spec :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).IsUniqueOpt wheelOpt ∧
      wheelOpt.rank = 3 ∧
      (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).optRank = 3 ∧
      (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).sdpVal = (23 + 4 * goldenRatio) / 4 ∧
      SimpleGraph.wheelGraph6.Connected :=
  ⟨isUniqueOpt_wheelGraph6, wheelOpt_rank, optRank_wheelGraph6, sdpVal_wheelGraph6,
    SimpleGraph.connected_wheelGraph6⟩

/-- **Theorem (`\label{thm:rank3}`, isomorphism-transferred)**: any simple graph `H` on `Fin n`
isomorphic to `SimpleGraph.wheelGraph 5` is connected and has a unique optimal Max-Cut SDP
solution of rank `3` and optimal value `(23 + 4 * goldenRatio) / 4`. -/
theorem wheelGraph_iso_spec {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (φ : H ≃g SimpleGraph.wheelGraph 5) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ,
      (WeightedGraph.ofSimpleGraph H).IsUniqueOpt X ∧
      X.rank = 3 ∧
      (WeightedGraph.ofSimpleGraph H).optRank = 3 ∧
      (WeightedGraph.ofSimpleGraph H).sdpVal = (23 + 4 * goldenRatio) / 4 ∧
      H.Connected := by
  let ψ : H ≃g SimpleGraph.wheelGraph6 := φ.trans SimpleGraph.wheelGraph6Iso
  let X : Matrix (Fin n) (Fin n) ℝ := wheelOpt.reindex ψ.symm.toEquiv ψ.symm.toEquiv
  have hre : (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).reindex ψ.symm.toEquiv =
      WeightedGraph.ofSimpleGraph H :=
    WeightedGraph.reindex_ofSimpleGraph_iso ψ.symm
  have huniq : (WeightedGraph.ofSimpleGraph H).IsUniqueOpt X := by
    rw [← hre]; exact (WeightedGraph.isUniqueOpt_reindex ψ.symm.toEquiv _ wheelOpt).mpr
      isUniqueOpt_wheelGraph6
  have hrkX : X.rank = 3 := by simpa [X] using wheelOpt_rank
  have hrk : (WeightedGraph.ofSimpleGraph H).optRank = 3 := by
    rw [← hre, WeightedGraph.optRank_reindex, optRank_wheelGraph6]
  have hsdp : (WeightedGraph.ofSimpleGraph H).sdpVal = (23 + 4 * goldenRatio) / 4 := by
    rw [← hre, WeightedGraph.sdpVal_reindex, sdpVal_wheelGraph6]
  exact ⟨X, huniq, hrkX, hrk, hsdp, ψ.connected_iff.mpr SimpleGraph.connected_wheelGraph6⟩

/-! ### 7. Combinatorial Max-Cut and Remark `\label{rem:wheel-slack}` -/

private theorem cutValue_compl {n : ℕ} (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) :
    G.cutValue (Finset.univ \ S) = G.cutValue S := by
  rw [WeightedGraph.cutValue_def, WeightedGraph.cutValue_def]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : (i ∈ Finset.univ \ S ↔ j ∉ Finset.univ \ S) ↔ (j ∈ S ↔ i ∉ S) := by
    simp [Finset.mem_sdiff, Finset.mem_univ]; tauto
  rw [if_congr hiff (G.adj_comm i j) rfl]

/-- The alternating cut `{1, 3, 5}` (cycle vertices `0, 2, 4` opposite hub `0`) achieves cut value
`7` in `SimpleGraph.wheelGraph6`. -/
theorem cutValue_wheelGraph6_alternating :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).cutValue {1, 3, 5} = 7 := by
  rw [WeightedGraph.cutValue_eq_sum_mem_notMem]
  have hnat : (∑ i ∈ ({1, 3, 5} : Finset (Fin 6)), ∑ j ∈ Finset.univ \ {1, 3, 5},
      if SimpleGraph.wheelGraph6.Adj i j then (1 : ℕ) else 0) = 7 := by decide
  have hcast : (∑ i ∈ ({1, 3, 5} : Finset (Fin 6)), ∑ j ∈ Finset.univ \ {1, 3, 5},
      (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).adj i j) =
      ((∑ i ∈ ({1, 3, 5} : Finset (Fin 6)), ∑ j ∈ Finset.univ \ {1, 3, 5},
        if SimpleGraph.wheelGraph6.Adj i j then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [WeightedGraph.ofSimpleGraph_adj]
  rw [hcast, hnat]; norm_num

private theorem cutValue_wheelGraph6_le_of_zero_notMem {S : Finset (Fin 6)} (h0 : (0 : Fin 6) ∉ S) :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).cutValue S ≤ 7 := by
  let G := WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6
  rw [G.cutValue_eq_sum_mem_notMem]
  have hsum_ite : ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, G.adj i j =
      ∑ i : Fin 6, ∑ j : Fin 6, if i ∈ S ∧ j ∉ S then G.adj i j else 0 := by
    have hrow_ite : ∀ i : Fin 6, (∑ j : Fin 6, if i ∈ S ∧ j ∉ S then G.adj i j else 0) =
        if i ∈ S then ∑ j ∈ Finset.univ \ S, G.adj i j else 0 := fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter]; congr 1; ext j; simp
      · simp [hi]
    simp_rw [hrow_ite, ← Finset.sum_filter]
    rw [show Finset.univ.filter (· ∈ S) = S by ext x; simp]
  rw [hsum_ite, Fin.sum_univ_succ,
    show ∑ j : Fin 6, (if (0 : Fin 6) ∈ S ∧ j ∉ S then G.adj 0 j else 0) = 0 by simp [h0],
    zero_add]
  have hrow : ∀ a : Fin 5, ∑ j : Fin 6, (if a.succ ∈ S ∧ j ∉ S then G.adj a.succ j else 0) =
      (if a.succ ∈ S then (1 : ℝ) else 0) +
        ∑ b : Fin 5, if a.succ ∈ S ∧ b.succ ∉ S then
          (if (SimpleGraph.cycleGraph 5).Adj a b then (1 : ℝ) else 0) else 0 := fun a ↦ by
    rw [Fin.sum_univ_succ]
    simp only [h0, not_false_eq_true, and_true, G, WeightedGraph.ofSimpleGraph_adj,
      SimpleGraph.wheelGraph6_adj_succ_zero, SimpleGraph.wheelGraph6_adj_succ_succ, ↓reduceIte]
  simp_rw [hrow, Finset.sum_add_distrib]
  let k : ℕ := (Finset.univ.filter fun a : Fin 5 ↦ a.succ ∈ S).card
  have hk_le : k ≤ 5 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  have hk_sum : ∑ a : Fin 5, (if a.succ ∈ S then (1 : ℝ) else 0) = k := by
    simp [Finset.sum_boole, k]
  have hk_compl : ∑ b : Fin 5, (if b.succ ∉ S then (1 : ℝ) else 0) = ((5 - k : ℕ) : ℝ) := by
    have hcard : (Finset.univ.filter fun b : Fin 5 ↦ b.succ ∉ S).card = 5 - k := by
      rw [show Finset.univ.filter (fun b : Fin 5 ↦ b.succ ∉ S) =
          Finset.univ \ Finset.univ.filter (fun b : Fin 5 ↦ b.succ ∈ S) by ext b; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_boole, hcard]
  have hcyc_deg : ∀ a : Fin 5,
      ∑ b : Fin 5, (if (SimpleGraph.cycleGraph 5).Adj a b then (1 : ℝ) else 0) = 2 := fun a ↦
    (cycleGraph5_adj_sum (fun _ ↦ (1 : ℝ)) a).trans (by norm_num)
  have hub1 : (∑ a : Fin 5, ∑ b : Fin 5, if a.succ ∈ S ∧ b.succ ∉ S then
      (if (SimpleGraph.cycleGraph 5).Adj a b then (1 : ℝ) else 0) else 0) ≤ 2 * (k : ℝ) := by
    calc _ ≤ ∑ a : Fin 5, (if a.succ ∈ S then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun a _ ↦ by
            by_cases ha : a.succ ∈ S
            · simp only [ha, true_and, ↓reduceIte, ← hcyc_deg a]
              exact Finset.sum_le_sum fun b _ ↦ by split_ifs <;> norm_num
            · simp [ha]
      _ = 2 * (k : ℝ) := by
          rw [← hk_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> norm_num
  have hub2 : (∑ a : Fin 5, ∑ b : Fin 5, if a.succ ∈ S ∧ b.succ ∉ S then
      (if (SimpleGraph.cycleGraph 5).Adj a b then (1 : ℝ) else 0) else 0) ≤
        2 * ((5 - k : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ b : Fin 5, (if b.succ ∉ S then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun b _ ↦ by
            split_ifs with hb
            · simp [hb]
            · rw [← hcyc_deg b]; refine Finset.sum_le_sum fun a _ ↦ ?_
              simp_rw [(SimpleGraph.cycleGraph 5).adj_comm a b]; split_ifs <;> norm_num
      _ = 2 * ((5 - k : ℕ) : ℝ) := by
          rw [← hk_compl, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> norm_num
  have hk_sum' : (∑ x : Fin 5, if x.succ ∈ S then (1 : ℝ) else 0) = k := hk_sum
  rw [hk_sum']
  rcases le_or_gt k 2 with hk | hk
  · have hk_r : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  · have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsub : ((5 - k : ℕ) : ℝ) = 5 - (k : ℝ) := by rw [Nat.cast_sub hk_le]; norm_num
    rw [hsub] at hub2; linarith

/-- Every combinatorial cut of `SimpleGraph.wheelGraph6` has value at most `7`. -/
theorem cutValue_wheelGraph6_le (S : Finset (Fin 6)) :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).cutValue S ≤ 7 := by
  by_cases h0 : (0 : Fin 6) ∈ S
  · rw [← cutValue_compl]; exact cutValue_wheelGraph6_le_of_zero_notMem (by simp [h0])
  · exact cutValue_wheelGraph6_le_of_zero_notMem h0

/-- The maximum combinatorial cut value of `SimpleGraph.wheelGraph6` is `7`. -/
theorem maxCut_wheelGraph6 :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).maxCut = 7 := by
  refine le_antisymm ?_ (cutValue_wheelGraph6_alternating ▸
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).cutValue_le_maxCut {1, 3, 5})
  rw [WeightedGraph.maxCut_def]
  refine csSup_le ⟨_, ∅, rfl⟩ ?_
  rintro _ ⟨S, rfl⟩; exact cutValue_wheelGraph6_le S

/-- For `SimpleGraph.wheelGraph6`, the Max-Cut SDP strictly exceeds the combinatorial Max-Cut:
`maxCut = 7 < sdpVal`. -/
theorem maxCut_lt_sdpVal_wheelGraph6 :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).maxCut <
      (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).sdpVal := by
  rw [maxCut_wheelGraph6, sdpVal_wheelGraph6]
  have hgt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hphi : (3 / 2 : ℝ) < goldenRatio := by rw [goldenRatio_def]; linarith
  linarith

/-- The top Laplacian eigenvector `v_top = (-5, 1, 1, 1, 1, 1)` of `SimpleGraph.wheelGraph6`
for eigenvalue `6`. -/
def wheelTopEigVec : Fin 6 → ℝ := Fin.cases (-5) fun _ ↦ 1

/-- Definitional equation for `MaxCut.wheelTopEigVec`. -/
theorem wheelTopEigVec_def : wheelTopEigVec = Fin.cases (-5 : ℝ) fun _ ↦ 1 := rfl

@[simp, grind =] theorem wheelTopEigVec_zero : wheelTopEigVec 0 = -5 := rfl
@[simp, grind =] theorem wheelTopEigVec_succ (j : Fin 5) : wheelTopEigVec j.succ = 1 := rfl

private theorem laplacian_wheelGraph6_mulVec (w : Fin 6 → ℝ) :
    ((WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian *ᵥ w) 0 =
        5 * w 0 - ∑ j : Fin 5, w j.succ ∧
      ∀ i : Fin 5,
        ((WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian *ᵥ w) i.succ =
          3 * w i.succ - w 0 - (w (i + 1).succ + w (i - 1).succ) := by
  let G := WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6
  have hdeg0 : ∑ k : Fin 6, G.adj 0 k = 5 := by rw [Fin.sum_univ_succ]; simp [G]
  have hdegi : ∀ i : Fin 5, ∑ k : Fin 6, G.adj i.succ k = 3 := fun i ↦ by
    rw [Fin.sum_univ_succ]
    simp only [G, WeightedGraph.ofSimpleGraph_adj, SimpleGraph.wheelGraph6_adj_succ_zero,
      ↓reduceIte, SimpleGraph.wheelGraph6_adj_succ_succ]
    have hc : (∑ x : Fin 5, if (SimpleGraph.cycleGraph 5).Adj i x then (1 : ℝ) else 0) = 2 :=
      (cycleGraph5_adj_sum (fun _ ↦ (1 : ℝ)) i).trans (by norm_num)
    rw [hc]; norm_num
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [WeightedGraph.laplacian_apply, ↓reduceIte, WeightedGraph.adj_self, sub_zero,
      WeightedGraph.ofSimpleGraph_adj, SimpleGraph.wheelGraph6_adj_zero_succ]
    have hneq : ∀ x : Fin 5, (0 : Fin 6) ≠ x.succ := fun x ↦ (Fin.succ_ne_zero x).symm
    simp_rw [hneq]; simp only [ite_false]
    have h0' : (∑ k : Fin 6, G.adj 0 k) = 5 := hdeg0
    simp only [G, WeightedGraph.ofSimpleGraph_adj] at h0'
    rw [h0', show ∑ x : Fin 5, ((0 : ℝ) - 1) * w x.succ = -∑ j : Fin 5, w j.succ by simp]; ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [WeightedGraph.laplacian_apply, Fin.succ_ne_zero, ↓reduceIte, zero_sub,
      WeightedGraph.ofSimpleGraph_adj, SimpleGraph.wheelGraph6_adj_succ_zero,
      SimpleGraph.wheelGraph6_adj_succ_succ, Fin.succ_inj, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    have hi' : (∑ k : Fin 6, G.adj i.succ k) = 3 := hdegi i
    simp only [G, WeightedGraph.ofSimpleGraph_adj] at hi'
    rw [hi', cycleGraph5_adj_sum (fun j ↦ w j.succ) i]; ring

/-- `wheelTopEigVec` is an eigenvector of `(WeightedGraph.ofSimpleGraph wheelGraph6).laplacian`
with eigenvalue `6`. -/
theorem wheelGraph6_laplacian_mulVec_top :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian *ᵥ wheelTopEigVec =
      (6 : ℝ) • wheelTopEigVec := by
  ext i; cases i using Fin.cases with
  | zero => rw [(laplacian_wheelGraph6_mulVec wheelTopEigVec).1]; simp; norm_num
  | succ i => rw [(laplacian_wheelGraph6_mulVec wheelTopEigVec).2 i]; simp; norm_num

private def wheelLapEigVec : Fin 6 → Fin 6 → ℝ :=
  ![wheelTopEigVec, fun _ ↦ 1, Fin.cases 0 (fourierVec5 1),
    Fin.cases 0 (fourierVec5 2), Fin.cases 0 (fourierVec5 3), Fin.cases 0 (fourierVec5 4)]

private def wheelSixSubLapEigVal : Fin 6 → ℝ :=
  ![0, 6, wheelB, wheelB, 3 - goldenRatio, 3 - goldenRatio]

private theorem wheelLapEigVec_dot_self : ∀ a : Fin 6, 0 < wheelLapEigVec a ⬝ᵥ wheelLapEigVec a :=
  fin6_forall
    (by dsimp [wheelLapEigVec]; simp [dotProduct, Fin.sum_univ_succ]; norm_num)
    (by dsimp [wheelLapEigVec]; simp only [dotProduct, mul_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; norm_num)
    (by dsimp [wheelLapEigVec]; rw [dotProduct_finCases, zero_mul, zero_add,
      fourierVec5_dot_self]; norm_num)
    (by dsimp [wheelLapEigVec]; rw [dotProduct_finCases, zero_mul, zero_add,
      fourierVec5_dot_self]; norm_num)
    (by dsimp [wheelLapEigVec]; rw [dotProduct_finCases, zero_mul, zero_add,
      fourierVec5_dot_self]; norm_num)
    (by dsimp [wheelLapEigVec]; rw [dotProduct_finCases, zero_mul, zero_add,
      fourierVec5_dot_self]; norm_num)

private theorem wheelLapEigVec_dot_ne {a b : Fin 6} (hab : a ≠ b) :
    wheelLapEigVec a ⬝ᵥ wheelLapEigVec b = 0 := by
  have h0k : ∀ k : Fin 5, k ≠ 0 →
      wheelTopEigVec ⬝ᵥ Fin.cases 0 (fourierVec5 k) = 0 := fun k hk ↦ by
    rw [wheelTopEigVec_def, dotProduct_comm]; exact dot_fc_const1 (-5) 1 hk
  have h1k : ∀ k : Fin 5, k ≠ 0 →
      (fun _ : Fin 6 ↦ (1 : ℝ)) ⬝ᵥ Fin.cases 0 (fourierVec5 k) = 0 := fun k hk ↦ by
    simp [dotProduct, Fin.sum_univ_succ, fourierVec5_sum_eq_zero hk]
  have hlt : ∀ {x y : Fin 6}, x < y → wheelLapEigVec x ⬝ᵥ wheelLapEigVec y = 0 :=
    @fin6_lt_forall (fun x y ↦ wheelLapEigVec x ⬝ᵥ wheelLapEigVec y = 0)
      (by dsimp [wheelLapEigVec]; simp [dotProduct, Fin.sum_univ_succ])
      (h0k 1 (by decide)) (h0k 2 (by decide)) (h0k 3 (by decide)) (h0k 4 (by decide))
      (h1k 1 (by decide)) (h1k 2 (by decide)) (h1k 3 (by decide)) (h1k 4 (by decide))
      (by dsimp [wheelLapEigVec]; simpa using dot_fc_fourier1 1 (k₁ := 1) (k₂ := 2) (by decide))
      (by dsimp [wheelLapEigVec]; simpa using dot_fc_fourier1 1 (k₁ := 1) (k₂ := 3) (by decide))
      (by dsimp [wheelLapEigVec]; simpa using dot_fc_fourier1 1 (k₁ := 1) (k₂ := 4) (by decide))
      (by dsimp [wheelLapEigVec]; simpa using dot_fc_fourier1 1 (k₁ := 2) (k₂ := 3) (by decide))
      (by dsimp [wheelLapEigVec]; simpa using dot_fc_fourier1 1 (k₁ := 2) (k₂ := 4) (by decide))
      (by dsimp [wheelLapEigVec]; simpa using dot_fc_fourier1 1 (k₁ := 3) (k₂ := 4) (by decide))
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt h
  · exact absurd rfl hab
  · rw [dotProduct_comm]; exact hlt h

private theorem six_sub_laplacian_mulVec_fourier (k : Fin 5) (hk : k ≠ 0) (c : ℝ)
    (heig : ∀ i : Fin 5,
      fourierVec5 k (i + 1) + fourierVec5 k (i - 1) = (c - 3) * fourierVec5 k i) :
    ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
        (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian) *ᵥ
      Fin.cases 0 (fourierVec5 k) = c • Fin.cases 0 (fourierVec5 k) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i; cases i using Fin.cases with
  | zero => rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (laplacian_wheelGraph6_mulVec
      (Fin.cases 0 (fourierVec5 k))).1]; simp [fourierVec5_sum_eq_zero hk]
  | succ i => rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (laplacian_wheelGraph6_mulVec
      (Fin.cases 0 (fourierVec5 k))).2 i]
              simp only [Fin.cases_zero, Fin.cases_succ, Pi.smul_apply, smul_eq_mul, sub_zero]
              rw [heig i]; ring

private theorem six_sub_laplacian_mulVec_eig :
    ∀ a : Fin 6, ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
        (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian) *ᵥ wheelLapEigVec a =
      wheelSixSubLapEigVal a • wheelLapEigVec a :=
  fin6_forall
    (by dsimp [wheelLapEigVec, wheelSixSubLapEigVal]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, wheelGraph6_laplacian_mulVec_top, sub_self, zero_smul])
    (by dsimp [wheelLapEigVec, wheelSixSubLapEigVal]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, show (fun _ : Fin 6 ↦ (1 : ℝ)) = (1 : Fin 6 → ℝ) from rfl,
      (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian_mulVec_one, sub_zero])
    (by
      dsimp [wheelLapEigVec, wheelSixSubLapEigVal]
      exact six_sub_laplacian_mulVec_fourier 1 (by decide) wheelB fun i ↦ by
        rw [cycleGraph5_fourier_eig 1 i]; dsimp [cycle5EigVal]; rw [wheelB_def]; ring)
    (by
      dsimp [wheelLapEigVec, wheelSixSubLapEigVal]
      exact six_sub_laplacian_mulVec_fourier 2 (by decide) wheelB fun i ↦ by
        rw [cycleGraph5_fourier_eig 2 i]; dsimp [cycle5EigVal]; rw [wheelB_def]; ring)
    (by
      dsimp [wheelLapEigVec, wheelSixSubLapEigVal]
      exact six_sub_laplacian_mulVec_fourier 3 (by decide) (3 - goldenRatio) fun i ↦ by
        rw [cycleGraph5_fourier_eig 3 i]; dsimp [cycle5EigVal]; ring)
    (by
      dsimp [wheelLapEigVec, wheelSixSubLapEigVal]
      exact six_sub_laplacian_mulVec_fourier 4 (by decide) (3 - goldenRatio) fun i ↦ by
        rw [cycleGraph5_fourier_eig 4 i]; dsimp [cycle5EigVal]; ring)

private theorem six_sub_laplacian_posSemidef_and_ker :
    ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
        (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian).PosSemidef ∧
      ∀ x : Fin 6 → ℝ,
        ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
            (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian) *ᵥ x = 0 ↔
          x ∈ Submodule.span ℝ ({wheelTopEigVec} : Set (Fin 6 → ℝ)) := by
  let G := WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6
  have hMsymm : ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - G.laplacian).IsSymm :=
    (Matrix.isSymm_one.smul (6 : ℝ)).sub G.laplacian_isSymm
  have hμ : ∀ a : Fin 6, 0 ≤ wheelSixSubLapEigVal a :=
    fin6_forall le_rfl (by dsimp [wheelSixSubLapEigVal]; norm_num) wheelB_pos.le wheelB_pos.le
      (by dsimp [wheelSixSubLapEigVal]; linarith [goldenRatio_lt_two])
      (by dsimp [wheelSixSubLapEigVal]; linarith [goldenRatio_lt_two])
  obtain ⟨hpsd, hker⟩ := posSemidef_and_ker_of_orthogonal_eigenvectors hMsymm wheelLapEigVec
    wheelSixSubLapEigVal (fun a b hab ↦ wheelLapEigVec_dot_ne hab) wheelLapEigVec_dot_self
    six_sub_laplacian_mulVec_eig hμ
  refine ⟨hpsd, fun x ↦ ?_⟩
  have hP0 : ∀ a : Fin 6, a = 0 → wheelSixSubLapEigVal a = 0 := fun a ha ↦ by subst ha; rfl
  have hPpos : ∀ a : Fin 6, a ≠ 0 → 0 < wheelSixSubLapEigVal a :=
    fin6_forall (fun h ↦ absurd rfl h) (fun _ ↦ by dsimp [wheelSixSubLapEigVal]; norm_num)
      (fun _ ↦ wheelB_pos) (fun _ ↦ wheelB_pos)
      (fun _ ↦ by dsimp [wheelSixSubLapEigVal]; linarith [goldenRatio_lt_two])
      (fun _ ↦ by dsimp [wheelSixSubLapEigVal]; linarith [goldenRatio_lt_two])
  have hP := hker hP0 hPpos x
  have him : wheelLapEigVec '' {a : Fin 6 | a = 0} = ({wheelTopEigVec} : Set (Fin 6 → ℝ)) := by
    ext y; simp [wheelLapEigVec]
  rwa [him] at hP

/-- **Remark (`\label{rem:wheel-slack}`, upper Laplacian spectral bound)**:
`(6 : ℝ) • 1 - L` is positive semidefinite for the Laplacian `L` of
`SimpleGraph.wheelGraph6`. -/
theorem posSemidef_six_sub_laplacian_wheelGraph6 :
    ((6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) -
      (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian).PosSemidef :=
  six_sub_laplacian_posSemidef_and_ker.1

/-- **Remark (`\label{rem:wheel-slack}`, top Laplacian eigenvalue)**: the largest eigenvalue of the
Laplacian of `SimpleGraph.wheelGraph6` is `6`. -/
theorem topEig_laplacian_wheelGraph6 :
    (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian_isHermitian.eigenvalues₀
        ⟨0, by norm_num⟩ = 6 := by
  let G := WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6
  let lam := G.laplacian_isHermitian.eigenvalues₀ ⟨0, by norm_num⟩
  let i₀ : Fin 6 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6)))
    ⟨0, by norm_num⟩
  let v₀ : Fin 6 → ℝ := ⇑(G.laplacian_isHermitian.eigenvectorBasis i₀)
  have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := by
    have hn := G.laplacian_isHermitian.eigenvectorBasis.orthonormal.1 i₀
    have heq : ‖G.laplacian_isHermitian.eigenvectorBasis i₀‖ ^ 2 = v₀ ⬝ᵥ v₀ := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v₀, dotProduct, Real.norm_eq_abs, sq]
    rw [hn, one_pow] at heq; exact heq.symm
  have hv₀_eig : G.laplacian *ᵥ v₀ = lam • v₀ := by
    have hev : G.laplacian_isHermitian.eigenvalues i₀ = lam := by
      simp [Matrix.IsHermitian.eigenvalues, lam, i₀]
    simpa [v₀, hev] using G.laplacian_isHermitian.mulVec_eigenvectorBasis i₀
  have hle : lam ≤ 6 := by
    have hnn := posSemidef_six_sub_laplacian_wheelGraph6.dotProduct_mulVec_nonneg v₀
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv₀_eig,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv₀_norm] at hnn
    linarith
  have hge : 6 ≤ lam := by
    have hnn := (G.posSemidef_topEig_smul_one_sub_laplacian (by norm_num)).dotProduct_mulVec_nonneg
      wheelTopEigVec
    have htop_norm : 0 < wheelTopEigVec ⬝ᵥ wheelTopEigVec := by
      simpa [wheelLapEigVec] using wheelLapEigVec_dot_self 0
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      wheelGraph6_laplacian_mulVec_top, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hnn
    nlinarith
  exact le_antisymm hle hge

/-- **Remark (`\label{rem:wheel-slack}`, simple `6`-eigenspace)**: the `6`-eigenspace of the
Laplacian of `SimpleGraph.wheelGraph6` is the `1`-dimensional line spanned by
`(-5, 1, 1, 1, 1, 1)`. -/
theorem eigenspace_six_laplacian_wheelGraph6 :
    Module.End.eigenspace
        (Matrix.toLin' (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian) 6 =
      Submodule.span ℝ ({wheelTopEigVec} : Set (Fin 6 → ℝ)) := by
  ext x
  rw [mem_eigenspace_toLin'_iff, ← six_sub_laplacian_posSemidef_and_ker.2, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- **Remark (`\label{rem:wheel-slack}`, non-attainability of the spectral bound)**: no correlation
matrix `X ∈ Matrix.elliptope 6` has its column space contained in the top Laplacian eigenspace
(for eigenvalue `6`) of `SimpleGraph.wheelGraph6`. -/
theorem no_elliptope_range_le_topEigenspace_wheelGraph6 :
    ∀ X ∈ Matrix.elliptope 6,
      ¬ LinearMap.range (Matrix.toLin' X) ≤
          Module.End.eigenspace
            (Matrix.toLin' (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).laplacian) 6 := by
  intro X hX hrange
  rw [eigenspace_six_laplacian_wheelGraph6, range_toLin'_le_iff_col_mem] at hrange
  obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.mp (hrange 0)
  obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp (hrange 1)
  have h00 : X 0 0 = 1 := Matrix.diag_eq_one_of_mem_elliptope hX 0
  have h11 : X 1 1 = 1 := Matrix.diag_eq_one_of_mem_elliptope hX 1
  have h01 : X 0 1 = X 1 0 := (Matrix.isSymm_of_mem_elliptope hX).apply 1 0
  have e00 : c0 * (-5 : ℝ) = X 0 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul, wheelTopEigVec_zero, Matrix.col_apply] using
      congrFun hc0 0
  have e10 : c0 * (1 : ℝ) = X 1 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      show wheelTopEigVec 1 = 1 from rfl] using congrFun hc0 1
  have e01 : c1 * (-5 : ℝ) = X 0 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, wheelTopEigVec_zero, Matrix.col_apply] using
      congrFun hc1 0
  have e11 : c1 * (1 : ℝ) = X 1 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      show wheelTopEigVec 1 = 1 from rfl] using congrFun hc1 1
  linarith

end

end MaxCut

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03604.Mode23Trajectory
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Mode 2:3 Return Maps, Jacobians, and Fréchet Derivatives

This module formalizes the Poincaré return maps and Jacobian linearizations in Section 4.2 of
*Population Structures with Positive Feedback and Asymmetric Division* by Gabriel Dooley, Camden
Kilton, Brynley Needham, Graham Walther, and Todd R. Young (`arXiv:2608.03604v1`) under standard
Lean axioms:

1. **Partial return maps and Poincaré maps**: `partialReturnMap23Fixed` ($F_{\mathbf{f}}$),
   `partialReturnMap23Switching` ($F_{\mathbf{s}}$), `poincareMap23Fixed` ($F_{\mathbf{f}}^6$),
   `poincareMap23Switching` ($F_{\mathbf{s}}^5$), `mode23_iterate_periods`
   ($\mathrm{lcm}(2, 3) = 6$, $2 + 3 = 5$), and coordinate evaluation lemmas.
2. **`AddCircle 1` return matching and sign regimes**: `partialReturnMap23Fixed_return_eq` and
   `partialReturnMap23Switching_return_eq` matching `fixedReturnCoords` / `fixedClusterShift` and
   `switchingReturnCoords` / `switchingClusterShift` in $\mathbb{R}/\mathbb{Z}$ across
   `IsPerturbed23Domain`, plus `exists_perturbed23Domain_all_sign_regimes`.
3. **Jacobian matrices, affine formulas, fixed points, and Fréchet derivatives**:
   `jacobian23Fixed`, `jacobian23Switching`, `returnOffset23`,
   `partialReturnMap23Fixed_eq_affine`, `partialReturnMap23Switching_eq_affine`,
   `mode23FixedPoint_is_fixed`, `hasFDerivAt_partialReturnMap23Fixed`,
   `hasFDerivAt_partialReturnMap23Switching`, `fderiv_partialReturnMap23Fixed`,
   `fderiv_partialReturnMap23Switching`, `hasFDerivAt_poincareMap23Fixed`,
   `hasFDerivAt_poincareMap23Switching`, `fderiv_poincareMap23Fixed`, and
   `fderiv_poincareMap23Switching`.

## Source correspondence

- `Asymmetric_Positive_Feedback.tex` (Section 4.2, Equation (9), lines 1830–1878).
-/

public section

namespace Papers.arxiv_2608_03604

open Filter Matrix Topology

private lemma fin4_eq_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma coe_toIcoMod_addCircle (a x : ℝ) :
    ((toIcoMod zero_lt_one a x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  have h : toIcoMod zero_lt_one a x + toIcoDiv zero_lt_one a x • (1 : ℝ) = x :=
    toIcoMod_add_toIcoDiv_zsmul zero_lt_one a x
  conv_rhs => rw [← h]
  rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

private lemma toIcoMod_half_wrap_diff {a b : ℝ} (hab : |a - b| < 1 / 2) :
    toIcoMod zero_lt_one (-(1 / 2))
        (if 1 - b ≤ 1 - a then a + (1 - b) else a + (1 - b) - 1) =
      a - b := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hab
  split_ifs
  · rw [show a + (1 - b) = (a - b) + 1 by ring, toIcoMod_add_right zero_lt_one (-(1 / 2)) (a - b)]
    exact (toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨by linarith, by linarith⟩
  · rw [show a + (1 - b) - 1 = a - b by ring]
    exact (toIcoMod_eq_self (hp := zero_lt_one)).mpr ⟨by linarith, by linarith⟩

/-! ### Partial Return Maps, Poincaré Maps, and `AddCircle 1` Agreement -/

/-- Partial return map $F_{\mathbf{f}}$ for the fixed clustered model $\mathbf{C_f}$ on
reduced coordinates `(d₀, d₁, d₂, m₂)` of $\Sigma = \{M_1 = g\}$, evaluated via
`fixedReturnCoords` on `pertFixedTraj23` at $t^*_{\mathbf{f}} = 1 - m_2$ with coordinate `0`
lifted to $[-1/2, 1/2)$. -/
noncomputable def partialReturnMap23Fixed (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  let Xret := fixedReturnCoords (gFormula23 P α) (pertFixedTraj23 P α u (1 - u 3))
  fun k ↦ match k with
    | 0 => toIcoMod zero_lt_one (-(1 / 2)) (Xret.daughter 0)
    | 1 => Xret.daughter 1
    | 2 => Xret.daughter 2
    | 3 => Xret.mother 1

/-- Definitional unfolding of `partialReturnMap23Fixed`. -/
theorem partialReturnMap23Fixed_def (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Fixed P α u =
      let Xret := fixedReturnCoords (gFormula23 P α) (pertFixedTraj23 P α u (1 - u 3))
      fun k ↦ match k with
        | 0 => toIcoMod zero_lt_one (-(1 / 2)) (Xret.daughter 0)
        | 1 => Xret.daughter 1 | 2 => Xret.daughter 2 | 3 => Xret.mother 1 := by
  unfold partialReturnMap23Fixed; rfl

/-- Coordinate `0` of `partialReturnMap23Fixed`. -/
theorem partialReturnMap23Fixed_zero (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Fixed P α u 0 =
      toIcoMod zero_lt_one (-(1 / 2)) ((pertFixedTraj23 P α u (1 - u 3)).daughter 2) := by
  unfold partialReturnMap23Fixed; rfl

/-- Coordinate `1` of `partialReturnMap23Fixed`. -/
theorem partialReturnMap23Fixed_one (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Fixed P α u 1 = (pertFixedTraj23 P α u (1 - u 3)).daughter 0 := by
  unfold partialReturnMap23Fixed; rfl

/-- Coordinate `2` of `partialReturnMap23Fixed`. -/
theorem partialReturnMap23Fixed_two (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Fixed P α u 2 = (pertFixedTraj23 P α u (1 - u 3)).daughter 1 := by
  unfold partialReturnMap23Fixed; rfl

/-- Coordinate `3` of `partialReturnMap23Fixed`. -/
theorem partialReturnMap23Fixed_three (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Fixed P α u 3 = (pertFixedTraj23 P α u (1 - u 3)).mother 0 := by
  unfold partialReturnMap23Fixed; rfl

/-- Partial return map $F_{\mathbf{s}}$ for the switching clustered model $\mathbf{C_s}$ on
reduced coordinates `(d₀, d₁, d₂, m₂)` of $\Sigma = \{M_1 = g\}$, evaluated via
`switchingReturnCoords` on `pertSwitchingTraj23` at $t^*_{\mathbf{s}} = 1 - d_2$ with coordinate
`0` lifted to $[-1/2, 1/2)$. -/
noncomputable def partialReturnMap23Switching (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  let Xret := switchingReturnCoords (gFormula23 P α) (pertSwitchingTraj23 P α u (1 - u 2))
  fun k ↦ match k with
    | 0 => toIcoMod zero_lt_one (-(1 / 2)) (Xret.daughter 0)
    | 1 => Xret.daughter 1
    | 2 => Xret.daughter 2
    | 3 => Xret.mother 1

/-- Definitional unfolding of `partialReturnMap23Switching`. -/
theorem partialReturnMap23Switching_def (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Switching P α u =
      let Xret := switchingReturnCoords (gFormula23 P α) (pertSwitchingTraj23 P α u (1 - u 2))
      fun k ↦ match k with
        | 0 => toIcoMod zero_lt_one (-(1 / 2)) (Xret.daughter 0)
        | 1 => Xret.daughter 1 | 2 => Xret.daughter 2 | 3 => Xret.mother 1 := by
  unfold partialReturnMap23Switching; rfl

/-- Coordinate `0` of `partialReturnMap23Switching`. -/
theorem partialReturnMap23Switching_zero (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Switching P α u 0 =
      toIcoMod zero_lt_one (-(1 / 2)) ((pertSwitchingTraj23 P α u (1 - u 2)).mother 1) := by
  unfold partialReturnMap23Switching; rfl

/-- Coordinate `1` of `partialReturnMap23Switching`. -/
theorem partialReturnMap23Switching_one (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Switching P α u 1 = (pertSwitchingTraj23 P α u (1 - u 2)).daughter 0 := by
  unfold partialReturnMap23Switching; rfl

/-- Coordinate `2` of `partialReturnMap23Switching`. -/
theorem partialReturnMap23Switching_two (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Switching P α u 2 = (pertSwitchingTraj23 P α u (1 - u 2)).daughter 1 := by
  unfold partialReturnMap23Switching; rfl

/-- Coordinate `3` of `partialReturnMap23Switching`. -/
theorem partialReturnMap23Switching_three (P : RegionParams) (α : ℝ) (u : Fin 4 → ℝ) :
    partialReturnMap23Switching P α u 3 = (pertSwitchingTraj23 P α u (1 - u 2)).mother 0 := by
  unfold partialReturnMap23Switching; rfl

/-- Full Poincaré first-return map $P_{\mathbf{f}} = F_{\mathbf{f}}^{\mathrm{lcm}(2, 3)} =
F_{\mathbf{f}}^6$ for the fixed clustered model $\mathbf{C_f}$ in mode $2:3$. -/
noncomputable def poincareMap23Fixed (P : RegionParams) (α : ℝ) : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  (partialReturnMap23Fixed P α)^[6]

/-- Definitional unfolding of `poincareMap23Fixed`. -/
theorem poincareMap23Fixed_def (P : RegionParams) (α : ℝ) :
    poincareMap23Fixed P α = (partialReturnMap23Fixed P α)^[6] := by
  unfold poincareMap23Fixed; rfl

/-- Full Poincaré first-return map $P_{\mathbf{s}} = F_{\mathbf{s}}^{2 + 3} =
F_{\mathbf{s}}^5$ for the switching clustered model $\mathbf{C_s}$ in mode $2:3$. -/
noncomputable def poincareMap23Switching (P : RegionParams) (α : ℝ) :
    (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  (partialReturnMap23Switching P α)^[5]

/-- Definitional unfolding of `poincareMap23Switching`. -/
theorem poincareMap23Switching_def (P : RegionParams) (α : ℝ) :
    poincareMap23Switching P α = (partialReturnMap23Switching P α)^[5] := by
  unfold poincareMap23Switching; rfl

/-- Consistency of the mode $2:3$ Poincaré iteration exponents $\mathrm{lcm}(2, 3) = 6$ and
$2 + 3 = 5$ with the general index-shift periods on `ClusterState 2 3`. -/
theorem mode23_iterate_periods :
    Nat.lcm 2 3 = 6 ∧ 2 + 3 = 5 ∧
    ((fixedIndexShift 2 3 : Fin 3 × Fin 2 → Fin 3 × Fin 2)^[6]) = id ∧
    ((switchingIndexShift 2 3 : Fin 5 → Fin 5)^[5]) = id :=
  ⟨by decide, by decide, fixedIndexShift_iterate_lcm 2 3, switchingIndexShift_iterate_add 2 3⟩

/-- At the fixed-model return time $t_{\mathbf{f}}^* = 1 - m_2$, for every `u` in the open
domain `IsPerturbed23Domain P α`, the leading mother cluster $M_2$ reaches $1$, the shifted state
under `fixedReturnCoords` returns to the Poincaré section $\Sigma = \{M_1 = g\}$, and every
daughter and `mother 1` coordinate of both `fixedReturnCoords` and `fixedClusterShift` matches
`partialReturnMap23Fixed` identically in $\mathbb{R}/\mathbb{Z}$ (`AddCircle 1`). -/
theorem partialReturnMap23Fixed_return_eq {P : RegionParams} {α : ℝ} {u : Fin 4 → ℝ}
    (_hu : IsPerturbed23Domain P α u) :
    let g := gFormula23 P α
    let Xf := pertFixedTraj23 P α u (1 - u 3)
    Xf.mother 1 = 1 ∧
    fixedReturnCoords g Xf ∈ poincareSection (by decide) g ∧
    (∀ i : Fin 3,
      (((fixedReturnCoords g Xf).daughter i : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Fixed P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ))) ∧
    (((fixedReturnCoords g Xf).mother 1 : ℝ) : AddCircle (1 : ℝ)) =
      ((partialReturnMap23Fixed P α u 3 : ℝ) : AddCircle (1 : ℝ)) ∧
    (∀ i : Fin 3,
      (((fixedClusterShift g Xf).daughter i : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Fixed P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ))) ∧
    (((fixedClusterShift g Xf).mother 1 : ℝ) : AddCircle (1 : ℝ)) =
      ((partialReturnMap23Fixed P α u 3 : ℝ) : AddCircle (1 : ℝ)) := by
  intro g Xf
  have hM1 : Xf.mother 1 = 1 := by dsimp [Xf]; rw [pertFixedTraj23_mother_one]; ring
  have hSec : fixedReturnCoords g Xf ∈ poincareSection (by decide) g := by
    rw [mem_poincareSection_iff, fixedReturnCoords_mother_apply]; rfl
  have hD0_ret :
      (((fixedReturnCoords g Xf).daughter 0 : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Fixed P α u 0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [partialReturnMap23Fixed_def]
    exact (coe_toIcoMod_addCircle (-(1 / 2)) ((fixedReturnCoords g Xf).daughter 0)).symm
  have hD : ∀ i : Fin 3,
      (((fixedReturnCoords g Xf).daughter i : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Fixed P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ)) := by
    intro i; rcases fin3_eq_cases i with rfl | rfl | rfl
    · exact hD0_ret
    · rfl
    · rfl
  have hD_shift : ∀ i : Fin 3,
      (((fixedClusterShift g Xf).daughter i : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Fixed P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ)) := by
    intro i; rcases fin3_eq_cases i with rfl | rfl | rfl
    · change ((if 1 ≤ Xf.daughter 2 then Xf.daughter 2 - 1 else Xf.daughter 2 : ℝ) :
          AddCircle (1 : ℝ)) = ((partialReturnMap23Fixed P α u 0 : ℝ) : AddCircle (1 : ℝ))
      rw [← hD0_ret, show (fixedReturnCoords g Xf).daughter 0 = Xf.daughter 2 from rfl]
      split_ifs
      · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      · rfl
    · rfl
    · rfl
  exact ⟨hM1, hSec, hD, rfl, hD_shift, rfl⟩

/-- At the switching-model return time $t_{\mathbf{s}}^* = 1 - d_2$, for every `u` in the open
domain `IsPerturbed23Domain P α`, the leading daughter cluster $D_3$ reaches $1$, the shifted
state under `switchingReturnCoords` returns to the Poincaré section $\Sigma = \{M_1 = g\}$, and
every daughter and `mother 1` coordinate of both `switchingReturnCoords` and `switchingClusterShift`
matches `partialReturnMap23Switching` identically in $\mathbb{R}/\mathbb{Z}$ (`AddCircle 1`). -/
theorem partialReturnMap23Switching_return_eq {P : RegionParams} {α : ℝ} {u : Fin 4 → ℝ}
    (_hu : IsPerturbed23Domain P α u) :
    let g := gFormula23 P α
    let Xs := pertSwitchingTraj23 P α u (1 - u 2)
    Xs.daughter 2 = 1 ∧
    switchingReturnCoords g Xs ∈ poincareSection (by decide) g ∧
    (∀ i : Fin 3,
      (((switchingReturnCoords g Xs).daughter i : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Switching P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ))) ∧
    (((switchingReturnCoords g Xs).mother 1 : ℝ) : AddCircle (1 : ℝ)) =
      ((partialReturnMap23Switching P α u 3 : ℝ) : AddCircle (1 : ℝ)) ∧
    (∀ i : Fin 3,
      (((switchingClusterShift g Xs).daughter i : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Switching P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ))) ∧
    (((switchingClusterShift g Xs).mother 1 : ℝ) : AddCircle (1 : ℝ)) =
      ((partialReturnMap23Switching P α u 3 : ℝ) : AddCircle (1 : ℝ)) := by
  intro g Xs
  have hD2 : Xs.daughter 2 = 1 := by dsimp [Xs]; rw [pertSwitchingTraj23_daughter_two]; ring
  have hSec : switchingReturnCoords g Xs ∈ poincareSection (by decide) g := by
    rw [mem_poincareSection_iff, switchingReturnCoords_mother_apply]; rfl
  have hD0_ret :
      (((switchingReturnCoords g Xs).daughter 0 : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Switching P α u 0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [partialReturnMap23Switching_def]
    exact (coe_toIcoMod_addCircle (-(1 / 2)) ((switchingReturnCoords g Xs).daughter 0)).symm
  have hD : ∀ i : Fin 3,
      (((switchingReturnCoords g Xs).daughter i : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Switching P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ)) := by
    intro i; rcases fin3_eq_cases i with rfl | rfl | rfl
    · exact hD0_ret
    · rfl
    · rfl
  have hD_shift : ∀ i : Fin 3,
      (((switchingClusterShift g Xs).daughter i : ℝ) : AddCircle (1 : ℝ)) =
        ((partialReturnMap23Switching P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ)) := by
    intro i; rcases fin3_eq_cases i with rfl | rfl | rfl
    · change ((if 1 ≤ Xs.mother 1 then Xs.mother 1 - 1 else Xs.mother 1 : ℝ) :
          AddCircle (1 : ℝ)) = ((partialReturnMap23Switching P α u 0 : ℝ) : AddCircle (1 : ℝ))
      rw [← hD0_ret, show (switchingReturnCoords g Xs).daughter 0 = Xs.mother 1 from rfl]
      split_ifs
      · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      · rfl
    · rfl
    · rfl
  exact ⟨hD2, hSec, hD, rfl, hD_shift, rfl⟩

/-! ### Jacobian Matrices, Affine Representations, and Sign Regimes -/

/-- Jacobian matrix $DF_{\mathbf{f}}$ of the partial return map $F_{\mathbf{f}}$. -/
noncomputable def jacobian23Fixed (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => 1 | 0, 3 => -1 | 1, 0 => 1 | 1, 3 => -1
    | 2, 0 => (α - 1) / α | 2, 1 => 1 / α | 2, 3 => -1
    | 3, 0 => (α - 1) / α | 3, 3 => -1 | _, _ => 0

/-- Definitional unfolding of `jacobian23Fixed`. -/
theorem jacobian23Fixed_def (α : ℝ) :
    jacobian23Fixed α = Matrix.of fun i j ↦ match i, j with
      | 0, 2 => 1 | 0, 3 => -1 | 1, 0 => 1 | 1, 3 => -1
      | 2, 0 => (α - 1) / α | 2, 1 => 1 / α | 2, 3 => -1
      | 3, 0 => (α - 1) / α | 3, 3 => -1 | _, _ => 0 := by
  unfold jacobian23Fixed; rfl

/-- Jacobian matrix $DF_{\mathbf{s}}$ of the partial return map $F_{\mathbf{s}}$. -/
noncomputable def jacobian23Switching (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => -1 | 0, 3 => 1 | 1, 0 => 1 | 1, 2 => -1
    | 2, 0 => (α - 1) / α | 2, 1 => 1 / α | 2, 2 => -1
    | 3, 0 => (α - 1) / α | 3, 2 => -1 | _, _ => 0

/-- Definitional unfolding of `jacobian23Switching`. -/
theorem jacobian23Switching_def (α : ℝ) :
    jacobian23Switching α = Matrix.of fun i j ↦ match i, j with
      | 0, 2 => -1 | 0, 3 => 1 | 1, 0 => 1 | 1, 2 => -1
      | 2, 0 => (α - 1) / α | 2, 1 => 1 / α | 2, 2 => -1
      | 3, 0 => (α - 1) / α | 3, 2 => -1 | _, _ => 0 := by
  unfold jacobian23Switching; rfl

/-- Constant affine offset shared by `partialReturnMap23Fixed` and `partialReturnMap23Switching`
on the event-close domain `IsPerturbed23Domain P α`. -/
noncomputable def returnOffset23 (P : RegionParams) (α : ℝ) : Fin 4 → ℝ :=
  fun k ↦ match k with
    | 0 => 0
    | 1 => 1
    | 2 => 1 + P.r₂ - P.s₁ - (P.r₂ - P.s₁) / α
    | 3 => 1 + P.r₂ - P.s₁ - (P.r₂ - P.s₁ - gFormula23 P α) / α

/-- Definitional unfolding of `returnOffset23`. -/
theorem returnOffset23_def (P : RegionParams) (α : ℝ) :
    returnOffset23 P α = fun k ↦ match k with
      | 0 => 0 | 1 => 1
      | 2 => 1 + P.r₂ - P.s₁ - (P.r₂ - P.s₁) / α
      | 3 => 1 + P.r₂ - P.s₁ - (P.r₂ - P.s₁ - gFormula23 P α) / α := by
  unfold returnOffset23; rfl

/-- Exact affine representation of `partialReturnMap23Fixed P α` on `IsPerturbed23Domain P α`
for any $\alpha \neq 0$: $F_{\mathbf{f}}(u) = DF_{\mathbf{f}} \cdot u +
\mathrm{returnOffset23}\; P\; \alpha$. -/
theorem partialReturnMap23Fixed_eq_affine {P : RegionParams} {α : ℝ} (hα : α ≠ 0) {u : Fin 4 → ℝ}
    (hu : IsPerturbed23Domain P α u) :
    partialReturnMap23Fixed P α u =
      Matrix.mulVec (jacobian23Fixed α) u + returnOffset23 P α := by
  rw [isPerturbed23Domain_def] at hu
  rcases hu with ⟨_, _, _, _, _, _, _, _, ht₁₂, ht₁₃, ht₂₄, ht₃₄, _, _, _, _, ht₄F, _, hd₀_end,
    h23⟩
  have h23_half : |u 2 - u 3| < 1 / 2 := h23.trans_le (min_le_right _ _)
  have h0_mem : 0 ≤ u 0 + (1 - u 3) ∧ u 0 + (1 - u 3) < 0 + 1 := by
    refine ⟨by linarith [P.s₂_pos], ?_⟩
    have hle : 1 - u 3 ≤ max (1 - u 3) (1 - u 2) := le_max_left _ _
    linarith [P.r₁_lt_one]
  ext k; rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [partialReturnMap23Fixed_zero, pertFixedTraj23_daughter_two, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Fixed_def, returnOffset23_def,
      Matrix.of_apply]
    rw [toIcoMod_half_wrap_diff h23_half]; ring
  · simp only [partialReturnMap23Fixed_one, pertFixedTraj23_daughter_zero, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Fixed_def, returnOffset23_def,
      Matrix.of_apply]
    rw [(toIcoMod_eq_self (hp := zero_lt_one)).mpr h0_mem]; ring
  · simp only [partialReturnMap23Fixed_two, pertFixedTraj23_daughter_one, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Fixed_def, returnOffset23_def,
      Matrix.of_apply]
    rw [piecewiseBoosted23_of_gt _ _ _ _ _ _ ht₁₃.le (ht₃₄.trans ht₄F)]; field_simp; ring
  · simp only [partialReturnMap23Fixed_three, pertFixedTraj23_mother_zero, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Fixed_def, returnOffset23_def,
      Matrix.of_apply]
    rw [piecewiseBoosted23_of_gt _ _ _ _ _ _ ht₁₂.le (ht₂₄.trans ht₄F)]; field_simp; ring

/-- Exact affine representation of `partialReturnMap23Switching P α` on `IsPerturbed23Domain P α`
for any $\alpha \neq 0$: $F_{\mathbf{s}}(u) = DF_{\mathbf{s}} \cdot u +
\mathrm{returnOffset23}\; P\; \alpha$. -/
theorem partialReturnMap23Switching_eq_affine {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P α u) :
    partialReturnMap23Switching P α u =
      Matrix.mulVec (jacobian23Switching α) u + returnOffset23 P α := by
  rw [isPerturbed23Domain_def] at hu
  rcases hu with ⟨_, _, _, _, _, _, _, _, ht₁₂, ht₁₃, ht₂₄, ht₃₄, _, _, _, _, _, ht₄S, hd₀_end,
    h23⟩
  have h32_half : |u 3 - u 2| < 1 / 2 := by
    rw [abs_sub_comm]; exact h23.trans_le (min_le_right _ _)
  have h0_mem : 0 ≤ u 0 + (1 - u 2) ∧ u 0 + (1 - u 2) < 0 + 1 := by
    refine ⟨by linarith [P.s₂_pos], ?_⟩
    have hle : 1 - u 2 ≤ max (1 - u 3) (1 - u 2) := le_max_right _ _
    linarith [P.r₁_lt_one]
  ext k; rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · simp only [partialReturnMap23Switching_zero, pertSwitchingTraj23_mother_one, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Switching_def, returnOffset23_def,
      Matrix.of_apply]
    rw [toIcoMod_half_wrap_diff h32_half]; ring
  · simp only [partialReturnMap23Switching_one, pertSwitchingTraj23_daughter_zero, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Switching_def, returnOffset23_def,
      Matrix.of_apply]
    rw [(toIcoMod_eq_self (hp := zero_lt_one)).mpr h0_mem]; ring
  · simp only [partialReturnMap23Switching_two, pertSwitchingTraj23_daughter_one, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Switching_def, returnOffset23_def,
      Matrix.of_apply]
    rw [piecewiseBoosted23_of_gt _ _ _ _ _ _ ht₁₃.le (ht₃₄.trans ht₄S)]; field_simp; ring
  · simp only [partialReturnMap23Switching_three, pertSwitchingTraj23_mother_zero, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Switching_def, returnOffset23_def,
      Matrix.of_apply]
    rw [piecewiseBoosted23_of_gt _ _ _ _ _ _ ht₁₂.le (ht₂₄.trans ht₄S)]; field_simp; ring

/-- Explicit realization of all nine sign combinations of $(d_1 - g, d_2 - m_2)$ inside
`IsPerturbed23Domain P α`, where both partial return maps simultaneously satisfy their exact
`AddCircle 1` coordinate agreements and affine formulas. -/
theorem exists_perturbed23Domain_all_sign_regimes {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    (hOrd : IsMode23OrderParams P α) :
    ∃ r : ℝ, 0 < r ∧
      ∀ σ₁ σ₂ : ℝ, |σ₁| ≤ 1 → |σ₂| ≤ 1 →
        let u : Fin 4 → ℝ := fun k ↦ match k with
          | 0 => 0
          | 1 => gFormula23 P α + σ₁ * r
          | 2 => wFormula23 P α + σ₂ * r
          | 3 => wFormula23 P α
        IsPerturbed23Domain P α u ∧
        u 1 - gFormula23 P α = σ₁ * r ∧
        u 2 - u 3 = σ₂ * r ∧
        partialReturnMap23Fixed P α u =
          Matrix.mulVec (jacobian23Fixed α) u + returnOffset23 P α ∧
        partialReturnMap23Switching P α u =
          Matrix.mulVec (jacobian23Switching α) u + returnOffset23 P α ∧
        (∀ i : Fin 3,
          (((fixedReturnCoords (gFormula23 P α)
              (pertFixedTraj23 P α u (1 - u 3))).daughter i : ℝ) : AddCircle (1 : ℝ)) =
            ((partialReturnMap23Fixed P α u ⟨i.val, by omega⟩ : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ i : Fin 3,
          (((switchingReturnCoords (gFormula23 P α)
              (pertSwitchingTraj23 P α u (1 - u 2))).daughter i : ℝ) : AddCircle (1 : ℝ)) =
            ((partialReturnMap23Switching P α u ⟨i.val, by omega⟩ : ℝ) :
              AddCircle (1 : ℝ))) := by
  obtain ⟨δ, hδ_pos, hball⟩ := exists_pos_ball_subset_isPerturbed23Domain hOrd
  refine ⟨δ / 2, half_pos hδ_pos, fun σ₁ σ₂ hσ₁ hσ₂ ↦ ?_⟩
  intro u
  have hu : IsPerturbed23Domain P α u := by
    apply hball
    intro k
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · simp only [u, mode23FixedPoint_zero, sub_self, abs_zero]
      exact hδ_pos
    · simp only [u, mode23FixedPoint_one, add_sub_cancel_left, abs_mul,
        abs_of_pos (half_pos hδ_pos)]
      nlinarith
    · simp only [u, mode23FixedPoint_two, add_sub_cancel_left, abs_mul,
        abs_of_pos (half_pos hδ_pos)]
      nlinarith
    · simp only [u, mode23FixedPoint_three, sub_self, abs_zero]
      exact hδ_pos
  have hF_ret := (partialReturnMap23Fixed_return_eq hu).2.2.1
  have hS_ret := (partialReturnMap23Switching_return_eq hu).2.2.1
  refine ⟨hu, by dsimp [u]; ring, by dsimp [u]; ring,
    partialReturnMap23Fixed_eq_affine hα hu,
    partialReturnMap23Switching_eq_affine hα hu,
    hF_ret, hS_ret⟩

/-! ### Fixed Points and Fréchet Derivatives -/

/-- Fixed-point property: `mode23FixedPoint P α` is a fixed point of `partialReturnMap23Fixed`,
`partialReturnMap23Switching`, `poincareMap23Fixed`, and `poincareMap23Switching`. -/
theorem mode23FixedPoint_is_fixed {P : RegionParams} {α : ℝ} (hα : α ≠ 0) (h2α : 1 + 2 * α ≠ 0)
    (hOrd : IsMode23OrderParams P α) :
    partialReturnMap23Fixed P α (mode23FixedPoint P α) = mode23FixedPoint P α ∧
    partialReturnMap23Switching P α (mode23FixedPoint P α) = mode23FixedPoint P α ∧
    poincareMap23Fixed P α (mode23FixedPoint P α) = mode23FixedPoint P α ∧
    poincareMap23Switching P α (mode23FixedPoint P α) = mode23FixedPoint P α := by
  have hu := mode23FixedPoint_mem_isPerturbed23Domain hOrd
  have hid := (gFormula23_return_identity P hα h2α (gFormula23 P α)).mp rfl
  have hid_mul :
      (1 - gFormula23 P α) * α =
        (gFormula23 P α + P.r₂ - P.s₁) * α - (P.r₂ - P.s₁ - gFormula23 P α) := by
    have := congrArg (· * α) hid
    field_simp at this
    linarith
  have hFf : partialReturnMap23Fixed P α (mode23FixedPoint P α) = mode23FixedPoint P α := by
    rw [partialReturnMap23Fixed_eq_affine hα hu]
    ext k
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, jacobian23Fixed_def,
        returnOffset23_def, Matrix.of_apply, mode23FixedPoint_zero, mode23FixedPoint_one,
        mode23FixedPoint_two, mode23FixedPoint_three]
    · ring
    · rw [wFormula23_def]; ring
    · rw [wFormula23_def]; field_simp; linarith [hid_mul]
    · rw [wFormula23_def]; field_simp; linarith [hid_mul]
  have hFs : partialReturnMap23Switching P α (mode23FixedPoint P α) = mode23FixedPoint P α := by
    rw [partialReturnMap23Switching_eq_affine hα hu]
    ext k
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        jacobian23Switching_def, returnOffset23_def, Matrix.of_apply, mode23FixedPoint_zero,
        mode23FixedPoint_one, mode23FixedPoint_two, mode23FixedPoint_three]
    · ring
    · rw [wFormula23_def]; ring
    · rw [wFormula23_def]; field_simp; linarith [hid_mul]
    · rw [wFormula23_def]; field_simp; linarith [hid_mul]
  have hPf : poincareMap23Fixed P α (mode23FixedPoint P α) = mode23FixedPoint P α := by
    rw [poincareMap23Fixed_def]
    exact Function.iterate_fixed hFf 6
  have hPs : poincareMap23Switching P α (mode23FixedPoint P α) = mode23FixedPoint P α := by
    rw [poincareMap23Switching_def]
    exact Function.iterate_fixed hFs 5
  exact ⟨hFf, hFs, hPf, hPs⟩

/-- Fréchet derivative of `partialReturnMap23Fixed P α` at any point $u$ in the open event-close
domain `IsPerturbed23Domain P α`: its derivative is the continuous linear operator induced by
`jacobian23Fixed α`. -/
theorem hasFDerivAt_partialReturnMap23Fixed {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P α u) :
    HasFDerivAt (partialReturnMap23Fixed P α)
      (Matrix.toLin' (jacobian23Fixed α)).toContinuousLinearMap u := by
  let L := (Matrix.toLin' (jacobian23Fixed α)).toContinuousLinearMap
  have hL :
      HasFDerivAt (fun x ↦ Matrix.mulVec (jacobian23Fixed α) x + returnOffset23 P α) L u := by
    simpa [L] using L.hasFDerivAt.add_const (returnOffset23 P α)
  have hev : (fun x ↦ Matrix.mulVec (jacobian23Fixed α) x + returnOffset23 P α) =ᶠ[𝓝 u]
      partialReturnMap23Fixed P α := by
    filter_upwards [(isOpen_isPerturbed23Domain P α).mem_nhds hu] with x hx
    exact (partialReturnMap23Fixed_eq_affine hα hx).symm
  exact hL.congr_of_eventuallyEq hev.symm

/-- Fréchet derivative of `partialReturnMap23Switching P α` at any point $u$ in the open
event-close domain `IsPerturbed23Domain P α`: its derivative is the continuous linear operator
induced by `jacobian23Switching α`. -/
theorem hasFDerivAt_partialReturnMap23Switching {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    {u : Fin 4 → ℝ} (hu : IsPerturbed23Domain P α u) :
    HasFDerivAt (partialReturnMap23Switching P α)
      (Matrix.toLin' (jacobian23Switching α)).toContinuousLinearMap u := by
  let L := (Matrix.toLin' (jacobian23Switching α)).toContinuousLinearMap
  have hL :
      HasFDerivAt (fun x ↦ Matrix.mulVec (jacobian23Switching α) x + returnOffset23 P α) L u := by
    simpa [L] using L.hasFDerivAt.add_const (returnOffset23 P α)
  have hev : (fun x ↦ Matrix.mulVec (jacobian23Switching α) x + returnOffset23 P α) =ᶠ[𝓝 u]
      partialReturnMap23Switching P α := by
    filter_upwards [(isOpen_isPerturbed23Domain P α).mem_nhds hu] with x hx
    exact (partialReturnMap23Switching_eq_affine hα hx).symm
  exact hL.congr_of_eventuallyEq hev.symm

/-- Matrix representation of `fderiv ℝ (partialReturnMap23Fixed P α) u` equals
`jacobian23Fixed α`. -/
theorem fderiv_partialReturnMap23Fixed {P : RegionParams} {α : ℝ} (hα : α ≠ 0) {u : Fin 4 → ℝ}
    (hu : IsPerturbed23Domain P α u) :
    LinearMap.toMatrix' ((fderiv ℝ (partialReturnMap23Fixed P α) u :
      (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      jacobian23Fixed α := by
  rw [(hasFDerivAt_partialReturnMap23Fixed hα hu).fderiv]
  exact LinearMap.toMatrix'_toLin' (jacobian23Fixed α)

/-- Matrix representation of `fderiv ℝ (partialReturnMap23Switching P α) u` equals
`jacobian23Switching α`. -/
theorem fderiv_partialReturnMap23Switching {P : RegionParams} {α : ℝ} (hα : α ≠ 0) {u : Fin 4 → ℝ}
    (hu : IsPerturbed23Domain P α u) :
    LinearMap.toMatrix' ((fderiv ℝ (partialReturnMap23Switching P α) u :
      (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      jacobian23Switching α := by
  rw [(hasFDerivAt_partialReturnMap23Switching hα hu).fderiv]
  exact LinearMap.toMatrix'_toLin' (jacobian23Switching α)

private lemma hasFDerivAt_iterate_fixed {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : Fin d → ℝ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hfix : F x = x)
    (hF : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap x) :
    ∀ k : ℕ, HasFDerivAt (F^[k]) (Matrix.toLin' (J ^ k)).toContinuousLinearMap x := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, Matrix.toLin'_one]
    exact hasFDerivAt_id (𝕜 := ℝ) x
  | succ k ih =>
    have hcomp : HasFDerivAt (F ∘ F^[k])
        (((Matrix.toLin' J).toContinuousLinearMap).comp
          (Matrix.toLin' (J ^ k)).toContinuousLinearMap) x := by
      refine HasFDerivAt.comp x ?_ ih
      rw [Function.iterate_fixed hfix]
      exact hF
    have hlin : (((Matrix.toLin' J).toContinuousLinearMap).comp
        (Matrix.toLin' (J ^ k)).toContinuousLinearMap) =
        (Matrix.toLin' (J ^ (k + 1))).toContinuousLinearMap := by
      ext v i
      simp [pow_succ', Matrix.toLin'_mul]
    rw [Function.iterate_succ']
    rwa [hlin] at hcomp

/-- By the chain rule, the full Poincaré map $P_{\mathbf{f}} = F_{\mathbf{f}}^6$ has Fréchet
derivative at `mode23FixedPoint P α` given by `(jacobian23Fixed α) ^ 6`. -/
theorem hasFDerivAt_poincareMap23Fixed {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    (h2α : 1 + 2 * α ≠ 0) (hOrd : IsMode23OrderParams P α) :
    HasFDerivAt (poincareMap23Fixed P α)
      (Matrix.toLin' ((jacobian23Fixed α) ^ 6)).toContinuousLinearMap
      (mode23FixedPoint P α) := by
  have hu := mode23FixedPoint_mem_isPerturbed23Domain hOrd
  have hfix := (mode23FixedPoint_is_fixed hα h2α hOrd).1
  rw [poincareMap23Fixed_def]
  exact hasFDerivAt_iterate_fixed hfix (hasFDerivAt_partialReturnMap23Fixed hα hu) 6

/-- By the chain rule, the full Poincaré map $P_{\mathbf{s}} = F_{\mathbf{s}}^5$ has Fréchet
derivative at `mode23FixedPoint P α` given by `(jacobian23Switching α) ^ 5`. -/
theorem hasFDerivAt_poincareMap23Switching {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    (h2α : 1 + 2 * α ≠ 0) (hOrd : IsMode23OrderParams P α) :
    HasFDerivAt (poincareMap23Switching P α)
      (Matrix.toLin' ((jacobian23Switching α) ^ 5)).toContinuousLinearMap
      (mode23FixedPoint P α) := by
  have hu := mode23FixedPoint_mem_isPerturbed23Domain hOrd
  have hfix := (mode23FixedPoint_is_fixed hα h2α hOrd).2.1
  rw [poincareMap23Switching_def]
  exact hasFDerivAt_iterate_fixed hfix (hasFDerivAt_partialReturnMap23Switching hα hu) 5

/-- Matrix representation of `fderiv ℝ (poincareMap23Fixed P α) (mode23FixedPoint P α)` equals
`(jacobian23Fixed α) ^ 6`. -/
theorem fderiv_poincareMap23Fixed {P : RegionParams} {α : ℝ} (hα : α ≠ 0) (h2α : 1 + 2 * α ≠ 0)
    (hOrd : IsMode23OrderParams P α) :
    LinearMap.toMatrix' ((fderiv ℝ (poincareMap23Fixed P α) (mode23FixedPoint P α) :
      (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (jacobian23Fixed α) ^ 6 := by
  rw [(hasFDerivAt_poincareMap23Fixed hα h2α hOrd).fderiv]
  exact LinearMap.toMatrix'_toLin' ((jacobian23Fixed α) ^ 6)

/-- Matrix representation of `fderiv ℝ (poincareMap23Switching P α) (mode23FixedPoint P α)` equals
`(jacobian23Switching α) ^ 5`. -/
theorem fderiv_poincareMap23Switching {P : RegionParams} {α : ℝ} (hα : α ≠ 0)
    (h2α : 1 + 2 * α ≠ 0) (hOrd : IsMode23OrderParams P α) :
    LinearMap.toMatrix' ((fderiv ℝ (poincareMap23Switching P α) (mode23FixedPoint P α) :
      (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (jacobian23Switching α) ^ 5 := by
  rw [(hasFDerivAt_poincareMap23Switching hα h2α hOrd).fderiv]
  exact LinearMap.toMatrix'_toLin' ((jacobian23Switching α) ^ 5)

end Papers.arxiv_2608_03604

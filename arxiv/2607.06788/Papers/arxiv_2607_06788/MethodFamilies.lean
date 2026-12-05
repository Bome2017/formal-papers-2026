module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Calvo, Juan I. Montijano, Luis Rández, "On the order of Runge Kutta methods reusing last
stage", arXiv:2607.06788, https://arxiv.org/abs/2607.06788. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_06788.OrderConditions

/-!
# RKRLS Method Families and Classical Instances (Orders 2 to 4)

Explicit Runge–Kutta families of stages `s = 2, 3, 4` and orders `p = 2, 3, 4` with last node
`c_s = 1`, characterization of their RKRLS order preservation (`New2`, `New3`, `New4`, classical
`RK4`, and `RK-3/8`), uniqueness classifications in orders `2` and `3`, and counterexamples for
source formula discrepancies.

## Main declarations

- `ButcherTableau.HasAdjointOrderOne.vecMul_zero_of_nodes_zero`: under `D(1)` and `c_0 = 0`,
  `(b^T A)_0 = b_0`.
- `rk2FamilyTableau`, `rk2FamilyTableau_isExplicit`, `rk2FamilyTableau_isNodeConsistent`,
  `rk2FamilyTableau_isOrder_two`, `eq_rk2FamilyTableau_of_isOrder_two`, `new2Tableau`,
  `new2Tableau_eq_heunTableau`, `new2Tableau_isRKRLSOrder_two`, `new2Tableau_unique`,
  `not_rk2Family_printed_isOrder_two`.
- `rk3FamilyTableau`, `rk3FamilyTableau_isExplicit`, `rk3FamilyTableau_isNodeConsistent`,
  `rk3FamilyTableau_isOrder_three`, `rk3FamilyTableau_vecMul_zero`,
  `rk3FamilyTableau_lastRowVec_dot_nodes`, `rk3FamilyTableau_lastRowVec_dot_nodes_ne_half`,
  `rk3FamilyTableau_weights_zero_eq_zero_iff`, `rk3FamilyTableau_vecMul_zero_eq_zero_iff`,
  `rk3FamilyTableau_isRKRLSOrder_three_iff`, `eq_rk3FamilyTableau_of_isOrder_three`, `new3Tableau`,
  `new3Tableau_eq_rk3Family`, `new3Tableau_isExplicit`, `new3Tableau_isNodeConsistent`,
  `new3Tableau_isOrder_three`, `new3Tableau_isRKRLSOrder_three`, `new3Tableau_vecMul_zero`,
  `new3Tableau_unique`.
- `classicRK4Tableau_vecMul_zero`, `classicRK4Tableau_vecMul_zero_ne_zero`, `rk4Family1Tableau`,
  `rk4Family1Tableau_isExplicit`, `rk4Family1Tableau_isNodeConsistent`,
  `rk4Family1Tableau_hasAdjointOrderOne`, `rk4Family1Tableau_isOrder_four`,
  `rk4Family1Tableau_lastRowVec_dot_nodes`, `rk4Family1Tableau_weights_zero`,
  `rk4Family1Tableau_isRKRLSOrder_three`, `not_rk4Family1Tableau_isRKRLSOrder_four`,
  `rk4Family1Tableau_one_eq_classicRK4Tableau`.
- `rk4Family2Tableau`, `rk4Family2Tableau_isExplicit`, `rk4Family2Tableau_isNodeConsistent`,
  `rk4Family2Tableau_hasAdjointOrderOne`, `rk4Family2Tableau_isOrder_four`, `rk38Tableau`,
  `rk38Tableau_eq_rk4Family2`, `rk38Tableau_isExplicit`, `rk38Tableau_isNodeConsistent`,
  `rk38Tableau_isOrder_four`, `rk38Tableau_isRKRLSOrder_two`, `not_rk38Tableau_isRKRLSOrder_three`,
  `not_rk4Family2_printed_isOrder_two`.
- `rk4RKRLSSubfamilyTableau`, `rk4RKRLSSubfamilyTableau_eq_rk4Family2`,
  `rk4RKRLSSubfamilyTableau_isExplicit`, `rk4RKRLSSubfamilyTableau_isNodeConsistent`,
  `rk4RKRLSSubfamilyTableau_isOrder_four`, `rk4RKRLSSubfamilyTableau_weights_zero`,
  `rk4RKRLSSubfamilyTableau_vecMul_zero`, `rk4RKRLSSubfamilyTableau_isRKRLSOrder_four`,
  `new4Tableau`, `new4Tableau_eq_rk4RKRLSSubfamily`, `new4Tableau_isExplicit`,
  `new4Tableau_isNodeConsistent`, `new4Tableau_isOrder_four`, `new4Tableau_isRKRLSOrder_four`.

## Source correspondence

- `RK_ReusedStageV4.tex`:
  - §3.1 (lines 853–866): `rk2FamilyTableau`, `new2Tableau`, `new2Tableau_eq_heunTableau`,
    `new2Tableau_isRKRLSOrder_two`, `new2Tableau_unique`, `not_rk2Family_printed_isOrder_two`.
  - §3.2 (lines 868–884): `rk3FamilyTableau`, `new3Tableau`, `new3Tableau_isRKRLSOrder_three`,
    `new3Tableau_vecMul_zero`, `new3Tableau_unique`.
  - §3.3 (lines 885–930): `HasAdjointOrderOne.vecMul_zero_of_nodes_zero`,
    `classicRK4Tableau_vecMul_zero_ne_zero`, `rk4Family1Tableau`, `rk4Family2Tableau`,
    `rk38Tableau`, `not_rk4Family2_printed_isOrder_two`, `rk4RKRLSSubfamilyTableau`,
    `new4Tableau`.

## Formalization Notes

- §3.1 (line 863): prints `b_2 = 1 / c_2` instead of `b_2 = 1 / (2 c_2)`; at `c_2 = 1` the
  printed formula gives `b_2 = 1`, `b_1 = 0`, violating order `2`
  (`not_rk2Family_printed_isOrder_two`).
- §3.2 (line 884): states that none of the `s = 3, p = 3, c_3 = 1` methods satisfies
  `(b^T A)_1 = 0`, whereas `(b^T A)_1 = 1 / 2 - 1 / (6 c_2)` vanishes iff `c_2 = 1 / 3`
  (`new3Tableau_vecMul_zero`).
- §3.3 (line 886): states that `D(1)` and `c_4 = 1` imply `(b^T A)_1 = 0` for all 4-stage
  order-`4` methods, whereas `D(1)` at stage `0` gives `(b^T A)_1 = b_1 (1 - c_1) = b_1`, refuted
  by `classicRK4Tableau` (`classicRK4Tableau_vecMul_zero_ne_zero`).
- §3.3 (lines 907, 910): prints `(1 - c_2)` in the denominator of `b_3` instead of `(1 - c_3)`
  (failing order `2` at `(c_2, c_3) = (1/3, 2/3)`, `not_rk4Family2_printed_isOrder_two`), and
  contains a stray `)` in the numerator of `b_4`.
-/

@[expose] public section

namespace Papers.arxiv_2607_06788

open _root_.ButcherTree _root_.ButcherTableau
open scoped Matrix

namespace ButcherTableau

section Helpers

/-- Under `HasAdjointOrderOne` and `T.nodes 0 = 0`, the first entry of `T.weights ᵥ* T.matrix`
equals `T.weights 0` (so `(b^T A)_0 = 0` iff `b_0 = 0`). -/
theorem HasAdjointOrderOne.vecMul_zero_of_nodes_zero {s : ℕ} [NeZero s]
    {T : ButcherTableau s} (hD : T.HasAdjointOrderOne) (hc0 : T.nodes 0 = 0) :
    (T.weights ᵥ* T.matrix) 0 = T.weights 0 := by
  simpa [Matrix.vecMul, dotProduct, hc0] using hD 0

end Helpers

end ButcherTableau

open ButcherTableau

section TwoStageFamily

/-- Repaired one-parameter family of explicit 2-stage, order-2 Runge–Kutta tableaus parameterized
by `c₂` (`b₂ = 1 / (2 * c₂)`, `b₁ = 1 - b₂`, `a₂₁ = c₂`, `c = (0, c₂)`). -/
noncomputable def rk2FamilyTableau (c₂ : ℝ) : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => c₂ | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 - 1 / (2 * c₂) | _ => 1 / (2 * c₂)
  nodes := fun i ↦ match i.1 with | 0 => 0 | _ => c₂

lemma rk2FamilyTableau_def (c₂ : ℝ) : rk2FamilyTableau c₂ =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => c₂ | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 - 1 / (2 * c₂) | _ => 1 / (2 * c₂),
      fun i ↦ match i.1 with | 0 => 0 | _ => c₂⟩ := rfl

@[simp, grind =] lemma rk2FamilyTableau_matrix_apply (c₂ : ℝ) (i j : Fin 2) :
    (rk2FamilyTableau c₂).matrix i j = match i.1, j.1 with | 1, 0 => c₂ | _, _ => 0 := rfl

@[simp, grind =] lemma rk2FamilyTableau_weights_apply (c₂ : ℝ) (i : Fin 2) :
    (rk2FamilyTableau c₂).weights i =
      match i.1 with | 0 => 1 - 1 / (2 * c₂) | _ => 1 / (2 * c₂) := rfl

@[simp, grind =] lemma rk2FamilyTableau_nodes_apply (c₂ : ℝ) (i : Fin 2) :
    (rk2FamilyTableau c₂).nodes i = match i.1 with | 0 => 0 | _ => c₂ := rfl

/-- Every member of `rk2FamilyTableau` is explicit. -/
theorem rk2FamilyTableau_isExplicit (c₂ : ℝ) : (rk2FamilyTableau c₂).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

/-- Every member of `rk2FamilyTableau` is node-consistent. -/
theorem rk2FamilyTableau_isNodeConsistent (c₂ : ℝ) : (rk2FamilyTableau c₂).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_two]
  fin_cases i <;> simp

/-- For `c₂ ≠ 0`, `rk2FamilyTableau c₂` has Butcher-tree order `2`. -/
theorem rk2FamilyTableau_isOrder_two {c₂ : ℝ} (hc2 : c₂ ≠ 0) :
    (rk2FamilyTableau c₂).IsOrder 2 := by
  rw [ButcherTableau.isOrder_two_iff_isOrderTwo (rk2FamilyTableau_isNodeConsistent c₂),
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_two,
    Fin.sum_univ_two]
  refine ⟨by norm_num, ?_⟩
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, rk2FamilyTableau_weights_apply,
    rk2FamilyTableau_nodes_apply]
  field_simp; ring

/-- Complete classification of explicit, node-consistent 2-stage order-2 tableaus: every such
tableau satisfies `T.nodes 1 ≠ 0` and equals `rk2FamilyTableau (T.nodes 1)`. -/
theorem eq_rk2FamilyTableau_of_isOrder_two {T : ButcherTableau 2} (hE : T.IsExplicit)
    (hnc : T.IsNodeConsistent) (ho2 : T.IsOrder 2) :
    T.nodes 1 ≠ 0 ∧ T = rk2FamilyTableau (T.nodes 1) := by
  have hE' := ButcherTableau.isExplicit_iff.mp hE
  have hnc' := ButcherTableau.isNodeConsistent_iff.mp hnc
  have ho2' := ButcherTableau.isOrderTwo_iff.mp
    ((ButcherTableau.isOrder_two_iff_isOrderTwo hnc).mp ho2)
  have h1 := ButcherTableau.isOrderOne_iff.mp ho2'.1
  have h2 := ho2'.2
  rw [Fin.sum_univ_two] at h1 h2
  have ha00 : T.matrix 0 0 = 0 := hE' 0 0 (le_refl 0)
  have ha01 : T.matrix 0 1 = 0 := hE' 0 1 (by decide)
  have ha11 : T.matrix 1 1 = 0 := hE' 1 1 (le_refl 1)
  have hc0 : T.nodes 0 = 0 := by
    have := hnc' 0; rw [Fin.sum_univ_two, ha00, ha01] at this; linarith
  have ha10 : T.matrix 1 0 = T.nodes 1 := by
    have := hnc' 1; rw [Fin.sum_univ_two, ha11] at this; linarith
  rw [hc0, mul_zero, zero_add] at h2
  have hc1_ne : T.nodes 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h2; norm_num at h2
  have hw1 : T.weights 1 = 1 / (2 * T.nodes 1) := by field_simp [hc1_ne]; linarith
  have hw0 : T.weights 0 = 1 - 1 / (2 * T.nodes 1) := by linarith
  refine ⟨hc1_ne, ?_⟩
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha10, ha11]
  · fin_cases i <;> simp [hw0, hw1]
  · fin_cases i <;> simp [hc0]

/-- The unique explicit 2-stage, order-2 RKRLS tableau `New2` (`rk2FamilyTableau 1`). -/
noncomputable def new2Tableau : ButcherTableau 2 := rk2FamilyTableau 1

lemma new2Tableau_def : new2Tableau = rk2FamilyTableau 1 := rfl

/-- `new2Tableau` coincides with the classical 2-stage explicit Heun tableau `heunTableau`. -/
theorem new2Tableau_eq_heunTableau : new2Tableau = heunTableau := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [new2Tableau_def]
  · fin_cases i <;> norm_num [new2Tableau_def]
  · fin_cases i <;> simp [new2Tableau_def]

/-- `new2Tableau` has algebraic RKRLS order `2`. -/
theorem new2Tableau_isRKRLSOrder_two : IsRKRLSOrder new2Tableau 2 := by
  rw [new2Tableau_eq_heunTableau]; exact heunTableau_isRKRLSOrder_two

/-- Uniqueness of `new2Tableau`: every explicit, node-consistent 2-stage order-2 tableau with
`T.nodes 1 = 1` equals `new2Tableau` (and hence `heunTableau`). -/
theorem new2Tableau_unique {T : ButcherTableau 2} (hE : T.IsExplicit)
    (hnc : T.IsNodeConsistent) (ho2 : T.IsOrder 2) (hc2 : T.nodes 1 = 1) :
    T = new2Tableau := by
  have h := (eq_rk2FamilyTableau_of_isOrder_two hE hnc ho2).2
  rwa [hc2] at h

/-- Counterexample for the §3.1 source erratum: the literal printed formula `b₂ = 1 / c₂` with
`b₁ = 1 - b₂` fails order `2` at `c₂ = 1`. -/
theorem not_rk2Family_printed_isOrder_two :
    ∃ T : ButcherTableau 2, T.IsExplicit ∧ T.IsNodeConsistent ∧ T.nodes 1 = 1 ∧
      T.weights 1 = 1 / T.nodes 1 ∧ T.weights 0 = 1 - T.weights 1 ∧ ¬ T.IsOrder 2 := by
  let T : ButcherTableau 2 :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 }
  have hE : T.IsExplicit := by
    rw [ButcherTableau.isExplicit_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [T]
  have hnc : T.IsNodeConsistent := by
    rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_two]
    fin_cases i <;> simp [T]
  refine ⟨T, hE, hnc, by simp [T], by simp [T], by simp [T], fun ho2 ↦ ?_⟩
  rw [ButcherTableau.isOrder_two_iff_isOrderTwo hnc, ButcherTableau.isOrderTwo_iff] at ho2
  have hbc := ho2.2
  rw [Fin.sum_univ_two] at hbc
  norm_num [T] at hbc

end TwoStageFamily

section ThreeStageFamily

/-- One-parameter family of explicit 3-stage, order-3 Runge–Kutta tableaus with `c₃ = 1`. -/
noncomputable def rk3FamilyTableau (c₂ : ℝ) : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => c₂
    | 2, 0 => 1 - (1 - c₂) / (c₂ * (2 - 3 * c₂))
    | 2, 1 => (1 - c₂) / (c₂ * (2 - 3 * c₂))
    | _, _ => 0
  weights := fun i ↦ match i.1 with
    | 0 => (3 * c₂ - 1) / (6 * c₂)
    | 1 => 1 / (6 * c₂ * (1 - c₂))
    | _ => (2 - 3 * c₂) / (6 * (1 - c₂))
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => c₂ | _ => 1

lemma rk3FamilyTableau_def (c₂ : ℝ) : rk3FamilyTableau c₂ =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => c₂
        | 2, 0 => 1 - (1 - c₂) / (c₂ * (2 - 3 * c₂))
        | 2, 1 => (1 - c₂) / (c₂ * (2 - 3 * c₂))
        | _, _ => 0,
      fun i ↦ match i.1 with
        | 0 => (3 * c₂ - 1) / (6 * c₂)
        | 1 => 1 / (6 * c₂ * (1 - c₂))
        | _ => (2 - 3 * c₂) / (6 * (1 - c₂)),
      fun i ↦ match i.1 with | 0 => 0 | 1 => c₂ | _ => 1⟩ := rfl

@[simp, grind =] lemma rk3FamilyTableau_matrix_apply (c₂ : ℝ) (i j : Fin 3) :
    (rk3FamilyTableau c₂).matrix i j = match i.1, j.1 with
      | 1, 0 => c₂
      | 2, 0 => 1 - (1 - c₂) / (c₂ * (2 - 3 * c₂))
      | 2, 1 => (1 - c₂) / (c₂ * (2 - 3 * c₂))
      | _, _ => 0 := rfl

@[simp, grind =] lemma rk3FamilyTableau_weights_apply (c₂ : ℝ) (i : Fin 3) :
    (rk3FamilyTableau c₂).weights i = match i.1 with
      | 0 => (3 * c₂ - 1) / (6 * c₂)
      | 1 => 1 / (6 * c₂ * (1 - c₂))
      | _ => (2 - 3 * c₂) / (6 * (1 - c₂)) := rfl

@[simp, grind =] lemma rk3FamilyTableau_nodes_apply (c₂ : ℝ) (i : Fin 3) :
    (rk3FamilyTableau c₂).nodes i = match i.1 with | 0 => 0 | 1 => c₂ | _ => 1 := rfl

/-- Every member of `rk3FamilyTableau` is explicit. -/
theorem rk3FamilyTableau_isExplicit (c₂ : ℝ) : (rk3FamilyTableau c₂).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

/-- Every member of `rk3FamilyTableau` is node-consistent. -/
theorem rk3FamilyTableau_isNodeConsistent (c₂ : ℝ) :
    (rk3FamilyTableau c₂).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_three]
  fin_cases i <;> simp

/-- Under `c₂ ≠ 0`, `c₂ ≠ 1`, and `2 - 3 * c₂ ≠ 0`, `rk3FamilyTableau c₂` has order `3`. -/
theorem rk3FamilyTableau_isOrder_three {c₂ : ℝ} (hc20 : c₂ ≠ 0) (hc21 : c₂ ≠ 1)
    (hc23 : 2 - 3 * c₂ ≠ 0) : (rk3FamilyTableau c₂).IsOrder 3 := by
  have hc12 : 1 - c₂ ≠ 0 := sub_ne_zero.mpr hc21.symm
  rw [ButcherTableau.isOrder_three_iff_isOrderThree (rk3FamilyTableau_isNodeConsistent c₂),
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    rk3FamilyTableau_weights_apply, rk3FamilyTableau_nodes_apply, rk3FamilyTableau_matrix_apply]
  refine ⟨⟨by field_simp; ring, by field_simp; ring⟩, by field_simp; ring, by field_simp; ring⟩

/-- Exact formula `(b^T A)_0 = 1 / 2 - 1 / (6 * c₂)` for `rk3FamilyTableau c₂`. -/
theorem rk3FamilyTableau_vecMul_zero {c₂ : ℝ} (hc20 : c₂ ≠ 0) (hc21 : c₂ ≠ 1)
    (hc23 : 2 - 3 * c₂ ≠ 0) :
    ((rk3FamilyTableau c₂).weights ᵥ* (rk3FamilyTableau c₂).matrix) 0 = 1 / 2 - 1 / (6 * c₂) := by
  have hc12 : 1 - c₂ ≠ 0 := sub_ne_zero.mpr hc21.symm
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, rk3FamilyTableau_weights_apply, rk3FamilyTableau_matrix_apply]
  field_simp; ring

/-- Exact formula `a^T c = (1 - c₂) / (2 - 3 * c₂)` for `rk3FamilyTableau c₂`. -/
theorem rk3FamilyTableau_lastRowVec_dot_nodes {c₂ : ℝ} (hc20 : c₂ ≠ 0) :
    dotProduct (lastRowVec (rk3FamilyTableau c₂)) (rk3FamilyTableau c₂).nodes =
      (1 - c₂) / (2 - 3 * c₂) := by
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue,
    ButcherTableau.lastRowVec_apply (rk3FamilyTableau c₂) (by decide : 0 < 3),
    Fin.val_zero, Fin.val_one, Fin.val_two,
    rk3FamilyTableau_matrix_apply, rk3FamilyTableau_nodes_apply]
  norm_num; field_simp

/-- No valid `rk3FamilyTableau c₂` satisfies `a^T c = 1 / 2`. -/
theorem rk3FamilyTableau_lastRowVec_dot_nodes_ne_half {c₂ : ℝ} (hc20 : c₂ ≠ 0)
    (hc23 : 2 - 3 * c₂ ≠ 0) :
    dotProduct (lastRowVec (rk3FamilyTableau c₂)) (rk3FamilyTableau c₂).nodes ≠ 1 / 2 := by
  rw [rk3FamilyTableau_lastRowVec_dot_nodes hc20]
  intro h; rw [div_eq_div_iff hc23 two_ne_zero] at h; apply hc20; linarith

/-- `(rk3FamilyTableau c₂).weights 0 = 0` holds iff `c₂ = 1 / 3` (for `c₂ ≠ 0`). -/
theorem rk3FamilyTableau_weights_zero_eq_zero_iff {c₂ : ℝ} (hc20 : c₂ ≠ 0) :
    (rk3FamilyTableau c₂).weights 0 = 0 ↔ c₂ = 1 / 3 := by
  simp only [rk3FamilyTableau_weights_apply, Fin.val_zero]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; norm_num

/-- `((rk3FamilyTableau c₂).weights ᵥ* (rk3FamilyTableau c₂).matrix) 0 = 0` holds iff
`c₂ = 1 / 3`. -/
theorem rk3FamilyTableau_vecMul_zero_eq_zero_iff {c₂ : ℝ} (hc20 : c₂ ≠ 0) (hc21 : c₂ ≠ 1)
    (hc23 : 2 - 3 * c₂ ≠ 0) :
    ((rk3FamilyTableau c₂).weights ᵥ* (rk3FamilyTableau c₂).matrix) 0 = 0 ↔ c₂ = 1 / 3 := by
  rw [rk3FamilyTableau_vecMul_zero hc20 hc21 hc23]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; norm_num

/-- Within `rk3FamilyTableau`, algebraic RKRLS order `3` holds iff `c₂ = 1 / 3`. -/
theorem rk3FamilyTableau_isRKRLSOrder_three_iff {c₂ : ℝ} (hc20 : c₂ ≠ 0) (hc21 : c₂ ≠ 1)
    (hc23 : 2 - 3 * c₂ ≠ 0) :
    IsRKRLSOrder (rk3FamilyTableau c₂) 3 ↔ c₂ = 1 / 3 := by
  have hcs : (rk3FamilyTableau c₂).nodes ⟨3 - 1, by decide⟩ = 1 := rfl
  rw [ButcherTableau.isRKRLSOrder_three_iff (rk3FamilyTableau_isNodeConsistent c₂) hcs]
  constructor
  · rintro ⟨_, hw0 | hac⟩
    · exact (rk3FamilyTableau_weights_zero_eq_zero_iff hc20).mp hw0
    · exact False.elim (rk3FamilyTableau_lastRowVec_dot_nodes_ne_half hc20 hc23 hac)
  · intro h
    refine ⟨rk3FamilyTableau_isOrder_three hc20 hc21 hc23, Or.inl ?_⟩
    exact (rk3FamilyTableau_weights_zero_eq_zero_iff hc20).mpr h

/-- Complete classification of explicit, node-consistent 3-stage order-3 tableaus with `c₃ = 1`. -/
theorem eq_rk3FamilyTableau_of_isOrder_three {T : ButcherTableau 3} (hE : T.IsExplicit)
    (hnc : T.IsNodeConsistent) (ho3 : T.IsOrder 3) (hc3 : T.nodes 2 = 1) :
    T.nodes 1 ≠ 0 ∧ T.nodes 1 ≠ 1 ∧ 2 - 3 * T.nodes 1 ≠ 0 ∧
      T = rk3FamilyTableau (T.nodes 1) := by
  have hE' := ButcherTableau.isExplicit_iff.mp hE
  have hnc' := ButcherTableau.isNodeConsistent_iff.mp hnc
  have ho3' := ButcherTableau.isOrderThree_iff.mp
    ((ButcherTableau.isOrder_three_iff_isOrderThree hnc).mp ho3)
  have h1 := ButcherTableau.isOrderOne_iff.mp ho3'.1.1
  have h2 := ho3'.1.2
  have h2sq := ho3'.2.1
  have hAc := ho3'.2.2
  have ha00 : T.matrix 0 0 = 0 := hE' 0 0 (le_refl 0)
  have ha01 : T.matrix 0 1 = 0 := hE' 0 1 (by decide)
  have ha02 : T.matrix 0 2 = 0 := hE' 0 2 (by decide)
  have ha11 : T.matrix 1 1 = 0 := hE' 1 1 (le_refl 1)
  have ha12 : T.matrix 1 2 = 0 := hE' 1 2 (by decide)
  have ha22 : T.matrix 2 2 = 0 := hE' 2 2 (le_refl 2)
  have hc0 : T.nodes 0 = 0 := by
    have := hnc' 0; rw [Fin.sum_univ_three, ha00, ha01, ha02] at this; linarith
  have ha10 : T.matrix 1 0 = T.nodes 1 := by
    have := hnc' 1; rw [Fin.sum_univ_three, ha11, ha12] at this; linarith
  have ha20 : T.matrix 2 0 = 1 - T.matrix 2 1 := by
    have := hnc' 2; rw [Fin.sum_univ_three, hc3, ha22] at this; linarith
  rw [Fin.sum_univ_three] at h1 h2 h2sq
  rw [hc0, hc3] at h2 h2sq
  have h1c : T.weights 1 * T.nodes 1 * (1 - T.nodes 1) = 1 / 6 := by linarith
  have hc20 : T.nodes 1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_mul] at h1c; norm_num at h1c
  have hc21 : T.nodes 1 ≠ 1 := fun h1' ↦ by
    rw [h1', sub_self, mul_zero] at h1c; norm_num at h1c
  have hc12 : 1 - T.nodes 1 ≠ 0 := sub_ne_zero.mpr hc21.symm
  have hw1 : T.weights 1 = 1 / (6 * T.nodes 1 * (1 - T.nodes 1)) := by
    field_simp [hc20, hc12]; linarith
  have hw2 : T.weights 2 = (2 - 3 * T.nodes 1) / (6 * (1 - T.nodes 1)) := by
    have hb2 : T.weights 2 = 1 / 2 - T.weights 1 * T.nodes 1 := by linarith
    rw [hb2, hw1]; field_simp [hc20, hc12]; ring
  have hw0 : T.weights 0 = (3 * T.nodes 1 - 1) / (6 * T.nodes 1) := by
    have hb0 : T.weights 0 = 1 - T.weights 1 - T.weights 2 := by linarith
    rw [hb0, hw1, hw2]; field_simp [hc20, hc12]; ring
  simp only [Fin.sum_univ_three, hc0, hc3, ha00, ha01, ha02, ha10, ha11, ha12, ha22] at hAc
  have hAc' : T.weights 2 * T.matrix 2 1 * T.nodes 1 = 1 / 6 := by linarith
  have hc23 : 2 - 3 * T.nodes 1 ≠ 0 := fun h0 ↦ by
    rw [hw2, h0, zero_div, zero_mul, zero_mul] at hAc'; norm_num at hAc'
  have ha21 : T.matrix 2 1 = (1 - T.nodes 1) / (T.nodes 1 * (2 - 3 * T.nodes 1)) := by
    rw [hw2] at hAc'
    field_simp [hc20, hc12, hc23] at hAc' ⊢
    linarith
  refine ⟨hc20, hc21, hc23, ?_⟩
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22]
  · fin_cases i <;> simp [hw0, hw1, hw2]
  · fin_cases i <;> simp [hc0, hc3]

/-- The unique explicit 3-stage, order-3 RKRLS tableau `New3` (`c₂ = 1 / 3`, `b₁ = 0`). -/
noncomputable def new3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 3 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 3 / 4 | _ => 1 / 4
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 3 | _ => 1

lemma new3Tableau_def : new3Tableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 3 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 3 / 4 | _ => 1 / 4,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 3 | _ => 1⟩ := rfl

@[simp, grind =] lemma new3Tableau_matrix_apply (i j : Fin 3) :
    new3Tableau.matrix i j = match i.1, j.1 with
      | 1, 0 => 1 / 3 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0 := rfl

@[simp, grind =] lemma new3Tableau_weights_apply (i : Fin 3) :
    new3Tableau.weights i = match i.1 with | 0 => 0 | 1 => 3 / 4 | _ => 1 / 4 := rfl

@[simp, grind =] lemma new3Tableau_nodes_apply (i : Fin 3) :
    new3Tableau.nodes i = match i.1 with | 0 => 0 | 1 => 1 / 3 | _ => 1 := rfl

/-- `new3Tableau` is the `c₂ = 1 / 3` instance of `rk3FamilyTableau`. -/
theorem new3Tableau_eq_rk3Family : new3Tableau = rk3FamilyTableau (1 / 3) := by
  ext i j
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

/-- `new3Tableau` is explicit. -/
theorem new3Tableau_isExplicit : new3Tableau.IsExplicit := by
  rw [new3Tableau_eq_rk3Family]; exact rk3FamilyTableau_isExplicit (1 / 3)

/-- `new3Tableau` is node-consistent. -/
theorem new3Tableau_isNodeConsistent : new3Tableau.IsNodeConsistent := by
  rw [new3Tableau_eq_rk3Family]; exact rk3FamilyTableau_isNodeConsistent (1 / 3)

/-- `new3Tableau` has Butcher-tree order `3`. -/
theorem new3Tableau_isOrder_three : new3Tableau.IsOrder 3 := by
  rw [new3Tableau_eq_rk3Family]
  exact rk3FamilyTableau_isOrder_three (by norm_num) (by norm_num) (by norm_num)

/-- `new3Tableau` has algebraic RKRLS order `3`. -/
theorem new3Tableau_isRKRLSOrder_three : IsRKRLSOrder new3Tableau 3 := by
  rw [new3Tableau_eq_rk3Family]
  exact (rk3FamilyTableau_isRKRLSOrder_three_iff (by norm_num) (by norm_num) (by norm_num)).mpr rfl

/-- Refutation of the §3.2 source claim (`(b^T A)_1 ≠ 0` for all members of `rk3FamilyTableau`):
`(new3Tableau.weights ᵥ* new3Tableau.matrix) 0 = 0`. -/
theorem new3Tableau_vecMul_zero : (new3Tableau.weights ᵥ* new3Tableau.matrix) 0 = 0 := by
  rw [new3Tableau_eq_rk3Family]
  exact (rk3FamilyTableau_vecMul_zero_eq_zero_iff
    (by norm_num) (by norm_num) (by norm_num)).mpr rfl

/-- Uniqueness of `new3Tableau`: every explicit, node-consistent 3-stage order-3 tableau with
`T.nodes 2 = 1` and `T.weights 0 = 0` equals `new3Tableau`. -/
theorem new3Tableau_unique {T : ButcherTableau 3} (hE : T.IsExplicit)
    (hnc : T.IsNodeConsistent) (ho3 : T.IsOrder 3) (hc3 : T.nodes 2 = 1)
    (hw0 : T.weights 0 = 0) : T = new3Tableau := by
  obtain ⟨hc20, _, _, hEq⟩ := eq_rk3FamilyTableau_of_isOrder_three hE hnc ho3 hc3
  have hw0' : (rk3FamilyTableau (T.nodes 1)).weights 0 = 0 := hEq ▸ hw0
  have hc2_eq := (rk3FamilyTableau_weights_zero_eq_zero_iff hc20).mp hw0'
  rw [hEq, hc2_eq, ← new3Tableau_eq_rk3Family]

end ThreeStageFamily

section FourStageFamilies

/-- Explicit evaluation `(b^T A)_0 = 1 / 6` for `classicRK4Tableau`, witnessing that `D(1)` and
`c_3 = 1` imply `(b^T A)_0 = b_0` rather than `0` (refuting §3.3 line 886). -/
theorem classicRK4Tableau_vecMul_zero :
    (classicRK4Tableau.weights ᵥ* classicRK4Tableau.matrix) 0 = 1 / 6 := by
  rw [HasAdjointOrderOne.vecMul_zero_of_nodes_zero classicRK4Tableau_hasAdjointOrderOne
    (classicRK4Tableau_nodes_apply 0)]
  exact classicRK4Tableau_weights_apply 0

/-- Counterexample for §3.3 line 886: `classicRK4Tableau` has order `4`, satisfies `D(1)`, and has
`c_3 = 1`, yet `(classicRK4Tableau.weights ᵥ* classicRK4Tableau.matrix) 0 ≠ 0`. -/
theorem classicRK4Tableau_vecMul_zero_ne_zero :
    (classicRK4Tableau.weights ᵥ* classicRK4Tableau.matrix) 0 ≠ 0 := by
  rw [classicRK4Tableau_vecMul_zero]; norm_num

/-- First 4-stage, order-4 Runge–Kutta family (`c₂ = c₃ = 1 / 2`), parameterized by `a₄₃`. -/
noncomputable def rk4Family1Tableau (a₄₃ : ℝ) : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 0 => (a₄₃ - 1) / (2 * a₄₃)
    | 2, 1 => 1 / (2 * a₄₃)
    | 3, 1 => 1 - a₄₃
    | 3, 2 => a₄₃
    | _, _ => 0
  weights := fun i ↦ match i.1 with
    | 0 => 1 / 6 | 1 => (2 - a₄₃) / 3 | 2 => a₄₃ / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

lemma rk4Family1Tableau_def (a₄₃ : ℝ) : rk4Family1Tableau a₄₃ =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 2
        | 2, 0 => (a₄₃ - 1) / (2 * a₄₃)
        | 2, 1 => 1 / (2 * a₄₃)
        | 3, 1 => 1 - a₄₃
        | 3, 2 => a₄₃
        | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => (2 - a₄₃) / 3 | 2 => a₄₃ / 3 | _ => 1 / 6,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

@[simp, grind =] lemma rk4Family1Tableau_matrix_apply (a₄₃ : ℝ) (i j : Fin 4) :
    (rk4Family1Tableau a₄₃).matrix i j = match i.1, j.1 with
      | 1, 0 => 1 / 2
      | 2, 0 => (a₄₃ - 1) / (2 * a₄₃)
      | 2, 1 => 1 / (2 * a₄₃)
      | 3, 1 => 1 - a₄₃
      | 3, 2 => a₄₃
      | _, _ => 0 := rfl

@[simp, grind =] lemma rk4Family1Tableau_weights_apply (a₄₃ : ℝ) (i : Fin 4) :
    (rk4Family1Tableau a₄₃).weights i = match i.1 with
      | 0 => 1 / 6 | 1 => (2 - a₄₃) / 3 | 2 => a₄₃ / 3 | _ => 1 / 6 := rfl

@[simp, grind =] lemma rk4Family1Tableau_nodes_apply (a₄₃ : ℝ) (i : Fin 4) :
    (rk4Family1Tableau a₄₃).nodes i = match i.1 with
      | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1 := rfl

/-- Every member of `rk4Family1Tableau` is explicit. -/
theorem rk4Family1Tableau_isExplicit (a₄₃ : ℝ) : (rk4Family1Tableau a₄₃).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

/-- For `a₄₃ ≠ 0`, `rk4Family1Tableau a₄₃` is node-consistent. -/
theorem rk4Family1Tableau_isNodeConsistent {a₄₃ : ℝ} (ha : a₄₃ ≠ 0) :
    (rk4Family1Tableau a₄₃).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rk4Family1Tableau_nodes_apply, rk4Family1Tableau_matrix_apply] <;>
    norm_num
  field_simp; ring

/-- For `a₄₃ ≠ 0`, `rk4Family1Tableau a₄₃` satisfies `D(1)`. -/
theorem rk4Family1Tableau_hasAdjointOrderOne {a₄₃ : ℝ} (ha : a₄₃ ≠ 0) :
    (rk4Family1Tableau a₄₃).HasAdjointOrderOne := by
  intro j; rw [Fin.sum_univ_four]
  fin_cases j <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rk4Family1Tableau_weights_apply, rk4Family1Tableau_matrix_apply,
      rk4Family1Tableau_nodes_apply] <;>
    norm_num
  all_goals (field_simp; ring)

/-- For `a₄₃ ≠ 0`, `rk4Family1Tableau a₄₃` has Butcher-tree order `4`. -/
theorem rk4Family1Tableau_isOrder_four {a₄₃ : ℝ} (ha : a₄₃ ≠ 0) :
    (rk4Family1Tableau a₄₃).IsOrder 4 := by
  have hnc := rk4Family1Tableau_isNodeConsistent ha
  have hD := rk4Family1Tableau_hasAdjointOrderOne ha
  have h1 : (rk4Family1Tableau a₄₃).IsOrderOne := by
    rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; simp; ring
  have h2 := hD.isOrderTwo_of_isOrderOne hnc h1
  have h3 := hD.isOrderThree_of_isOrderTwo h2 (by rw [Fin.sum_univ_four]; simp; ring)
  refine hD.isOrder_four_of_isOrderThree hnc h3 (by rw [Fin.sum_univ_four]; simp; ring) ?_
  simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, rk4Family1Tableau_weights_apply, rk4Family1Tableau_nodes_apply,
    rk4Family1Tableau_matrix_apply]
  norm_num; field_simp; ring

/-- Every member of `rk4Family1Tableau` satisfies `a^T c = 1 / 2`. -/
theorem rk4Family1Tableau_lastRowVec_dot_nodes (a₄₃ : ℝ) :
    dotProduct (lastRowVec (rk4Family1Tableau a₄₃)) (rk4Family1Tableau a₄₃).nodes = 1 / 2 := by
  simp only [dotProduct, Fin.sum_univ_four, Fin.isValue,
    ButcherTableau.lastRowVec_apply (rk4Family1Tableau a₄₃) (by decide : 0 < 4),
    rk4Family1Tableau_matrix_apply, rk4Family1Tableau_nodes_apply]
  norm_num; ring

/-- First quadrature weight `b₀ = 1 / 6` of `rk4Family1Tableau a₄₃`. -/
theorem rk4Family1Tableau_weights_zero (a₄₃ : ℝ) :
    (rk4Family1Tableau a₄₃).weights 0 = 1 / 6 := rfl

/-- Every valid `rk4Family1Tableau a₄₃` (`a₄₃ ≠ 0`) has algebraic RKRLS order `3`. -/
theorem rk4Family1Tableau_isRKRLSOrder_three {a₄₃ : ℝ} (ha : a₄₃ ≠ 0) :
    IsRKRLSOrder (rk4Family1Tableau a₄₃) 3 := by
  have hcs : (rk4Family1Tableau a₄₃).nodes ⟨4 - 1, by decide⟩ = 1 := rfl
  rw [ButcherTableau.isRKRLSOrder_three_iff (rk4Family1Tableau_isNodeConsistent ha) hcs]
  exact ⟨(rk4Family1Tableau_isOrder_four ha).mono (by omega),
    Or.inr (rk4Family1Tableau_lastRowVec_dot_nodes a₄₃)⟩

/-- No valid `rk4Family1Tableau a₄₃` (`a₄₃ ≠ 0`) has algebraic RKRLS order `4`. -/
theorem not_rk4Family1Tableau_isRKRLSOrder_four {a₄₃ : ℝ} (ha : a₄₃ ≠ 0) :
    ¬ IsRKRLSOrder (rk4Family1Tableau a₄₃) 4 := by
  have hcs : (rk4Family1Tableau a₄₃).nodes ⟨4 - 1, by decide⟩ = 1 := rfl
  rw [ButcherTableau.isRKRLSOrder_four_iff (rk4Family1Tableau_isNodeConsistent ha) hcs]
  rintro ⟨_, ⟨_, hw0⟩ | ⟨_, hw0⟩ | ⟨_, _, hac2⟩⟩
  · rw [rk4Family1Tableau_weights_zero] at hw0; norm_num at hw0
  · rw [rk4Family1Tableau_weights_zero] at hw0; norm_num at hw0
  · simp only [dotProduct, Fin.sum_univ_four, Fin.isValue,
      ButcherTableau.lastRowVec_apply (rk4Family1Tableau a₄₃) (by decide : 0 < 4),
      rk4Family1Tableau_matrix_apply, rk4Family1Tableau_nodes_apply] at hac2
    norm_num at hac2; linarith

/-- Setting `a₄₃ = 1` in `rk4Family1Tableau` recovers `classicRK4Tableau`. -/
theorem rk4Family1Tableau_one_eq_classicRK4Tableau : rk4Family1Tableau 1 = classicRK4Tableau := by
  ext i j
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

/-- Repaired second 4-stage, order-4 Runge–Kutta family (`c₃ (1 - c₂)(c₂ - c₃) ≠ 0`), using the
repaired factor `(1 - c₃)` in the denominator of `b₃`. -/
noncomputable def rk4Family2Tableau (c₂ c₃ : ℝ) : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    let a32 := c₃ * (c₃ - c₂) / (2 * c₂ * (1 - 2 * c₂))
    let den := 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃
    let a42 := (1 - c₂) * (c₂ + 5 * c₃ - 4 * c₃ ^ 2 - 2) / (2 * c₂ * (c₃ - c₂) * den)
    let a43 := (1 - c₂) * (1 - c₃) * (1 - 2 * c₂) / (c₃ * (c₃ - c₂) * den)
    match i.1, j.1 with
    | 1, 0 => c₂
    | 2, 0 => c₃ - a32 | 2, 1 => a32
    | 3, 0 => 1 - a42 - a43 | 3, 1 => a42 | 3, 2 => a43
    | _, _ => 0
  weights := fun i ↦
    let b2 := (2 * c₃ - 1) / (12 * c₂ * (1 - c₂) * (c₃ - c₂))
    let b3 := (1 - 2 * c₂) / (12 * c₃ * (1 - c₃) * (c₃ - c₂))
    let b4 := (3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃) / (12 * (1 - c₂) * (1 - c₃))
    match i.1 with | 0 => 1 - b2 - b3 - b4 | 1 => b2 | 2 => b3 | _ => b4
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => c₂ | 2 => c₃ | _ => 1

lemma rk4Family2Tableau_def (c₂ c₃ : ℝ) : rk4Family2Tableau c₂ c₃ =
    ⟨Matrix.of fun i j ↦
        let a32 := c₃ * (c₃ - c₂) / (2 * c₂ * (1 - 2 * c₂))
        let den := 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃
        let a42 := (1 - c₂) * (c₂ + 5 * c₃ - 4 * c₃ ^ 2 - 2) / (2 * c₂ * (c₃ - c₂) * den)
        let a43 := (1 - c₂) * (1 - c₃) * (1 - 2 * c₂) / (c₃ * (c₃ - c₂) * den)
        match i.1, j.1 with
        | 1, 0 => c₂
        | 2, 0 => c₃ - a32 | 2, 1 => a32
        | 3, 0 => 1 - a42 - a43 | 3, 1 => a42 | 3, 2 => a43
        | _, _ => 0,
      fun i ↦
        let b2 := (2 * c₃ - 1) / (12 * c₂ * (1 - c₂) * (c₃ - c₂))
        let b3 := (1 - 2 * c₂) / (12 * c₃ * (1 - c₃) * (c₃ - c₂))
        let b4 := (3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃) / (12 * (1 - c₂) * (1 - c₃))
        match i.1 with | 0 => 1 - b2 - b3 - b4 | 1 => b2 | 2 => b3 | _ => b4,
      fun i ↦ match i.1 with | 0 => 0 | 1 => c₂ | 2 => c₃ | _ => 1⟩ := rfl

@[simp, grind =] lemma rk4Family2Tableau_matrix_apply (c₂ c₃ : ℝ) (i j : Fin 4) :
    (rk4Family2Tableau c₂ c₃).matrix i j =
      let a32 := c₃ * (c₃ - c₂) / (2 * c₂ * (1 - 2 * c₂))
      let den := 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃
      let a42 := (1 - c₂) * (c₂ + 5 * c₃ - 4 * c₃ ^ 2 - 2) / (2 * c₂ * (c₃ - c₂) * den)
      let a43 := (1 - c₂) * (1 - c₃) * (1 - 2 * c₂) / (c₃ * (c₃ - c₂) * den)
      match i.1, j.1 with
      | 1, 0 => c₂
      | 2, 0 => c₃ - a32 | 2, 1 => a32
      | 3, 0 => 1 - a42 - a43 | 3, 1 => a42 | 3, 2 => a43
      | _, _ => 0 := rfl

@[simp, grind =] lemma rk4Family2Tableau_weights_apply (c₂ c₃ : ℝ) (i : Fin 4) :
    (rk4Family2Tableau c₂ c₃).weights i =
      let b2 := (2 * c₃ - 1) / (12 * c₂ * (1 - c₂) * (c₃ - c₂))
      let b3 := (1 - 2 * c₂) / (12 * c₃ * (1 - c₃) * (c₃ - c₂))
      let b4 := (3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃) / (12 * (1 - c₂) * (1 - c₃))
      match i.1 with | 0 => 1 - b2 - b3 - b4 | 1 => b2 | 2 => b3 | _ => b4 := rfl

@[simp, grind =] lemma rk4Family2Tableau_nodes_apply (c₂ c₃ : ℝ) (i : Fin 4) :
    (rk4Family2Tableau c₂ c₃).nodes i = match i.1 with
      | 0 => 0 | 1 => c₂ | 2 => c₃ | _ => 1 := rfl

/-- Every member of `rk4Family2Tableau` is explicit. -/
theorem rk4Family2Tableau_isExplicit (c₂ c₃ : ℝ) : (rk4Family2Tableau c₂ c₃).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

/-- Every member of `rk4Family2Tableau` is node-consistent. -/
theorem rk4Family2Tableau_isNodeConsistent (c₂ c₃ : ℝ) :
    (rk4Family2Tableau c₂ c₃).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rk4Family2Tableau_nodes_apply, rk4Family2Tableau_matrix_apply] <;>
    norm_num
  ring

/-- Under the nondegeneracy hypotheses on `(c₂, c₃)`, `rk4Family2Tableau c₂ c₃` satisfies
`D(1)`. -/
theorem rk4Family2Tableau_hasAdjointOrderOne {c₂ c₃ : ℝ} (hc2 : c₂ ≠ 0) (hc2_1 : 1 - c₂ ≠ 0)
    (hc2h : 1 - 2 * c₂ ≠ 0) (hc3 : c₃ ≠ 0) (hc3_1 : 1 - c₃ ≠ 0) (hdiff : c₃ - c₂ ≠ 0)
    (hden : 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃ ≠ 0) :
    (rk4Family2Tableau c₂ c₃).HasAdjointOrderOne := by
  set d₁ := 1 - c₂; set d₂ := 1 - 2 * c₂; set d₃ := 1 - c₃
  set d₄ := c₃ - c₂; set d₅ := 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃
  intro j; rw [Fin.sum_univ_four]
  fin_cases j <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rk4Family2Tableau_weights_apply, rk4Family2Tableau_matrix_apply,
      rk4Family2Tableau_nodes_apply] <;>
    norm_num
  all_goals
    rw [show 1 - c₂ = d₁ from rfl, show 1 - 2 * c₂ = d₂ from rfl,
      show 1 - c₃ = d₃ from rfl, show c₃ - c₂ = d₄ from rfl,
      show 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃ = d₅ from rfl]
    field_simp
  all_goals
    dsimp only [d₁, d₂, d₃, d₄, d₅]; ring

/-- Under the nondegeneracy hypotheses on `(c₂, c₃)`, `rk4Family2Tableau c₂ c₃` has order `4`. -/
theorem rk4Family2Tableau_isOrder_four {c₂ c₃ : ℝ} (hc2 : c₂ ≠ 0) (hc2_1 : 1 - c₂ ≠ 0)
    (hc2h : 1 - 2 * c₂ ≠ 0) (hc3 : c₃ ≠ 0) (hc3_1 : 1 - c₃ ≠ 0) (hdiff : c₃ - c₂ ≠ 0)
    (hden : 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃ ≠ 0) :
    (rk4Family2Tableau c₂ c₃).IsOrder 4 := by
  set d₁ := 1 - c₂; set d₂ := 1 - 2 * c₂; set d₃ := 1 - c₃
  set d₄ := c₃ - c₂; set d₅ := 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃
  have hnc := rk4Family2Tableau_isNodeConsistent c₂ c₃
  have hD := rk4Family2Tableau_hasAdjointOrderOne hc2 hc2_1 hc2h hc3 hc3_1 hdiff hden
  have h1 : (rk4Family2Tableau c₂ c₃).IsOrderOne := by
    rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; simp; ring
  have h2 := hD.isOrderTwo_of_isOrderOne hnc h1
  have h3 := hD.isOrderThree_of_isOrderTwo h2 (by
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rk4Family2Tableau_weights_apply, rk4Family2Tableau_nodes_apply]
    norm_num
    rw [show 1 - c₂ = d₁ from rfl, show 1 - c₃ = d₃ from rfl,
      show c₃ - c₂ = d₄ from rfl, show 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃ = d₅ from rfl]
    field_simp; dsimp only [d₁, d₃, d₄, d₅]; ring)
  refine hD.isOrder_four_of_isOrderThree hnc h3 (by
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rk4Family2Tableau_weights_apply, rk4Family2Tableau_nodes_apply]
    norm_num
    rw [show 1 - c₂ = d₁ from rfl, show 1 - c₃ = d₃ from rfl,
      show c₃ - c₂ = d₄ from rfl, show 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃ = d₅ from rfl]
    field_simp; dsimp only [d₁, d₃, d₄, d₅]; ring) ?_
  simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, rk4Family2Tableau_weights_apply, rk4Family2Tableau_nodes_apply,
    rk4Family2Tableau_matrix_apply]
  norm_num
  rw [show 1 - c₂ = d₁ from rfl, show 1 - 2 * c₂ = d₂ from rfl,
    show 1 - c₃ = d₃ from rfl, show c₃ - c₂ = d₄ from rfl,
    show 3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃ = d₅ from rfl]
  field_simp; dsimp only [d₁, d₂, d₃, d₄, d₅]; ring

/-- The classical 4-stage `3 / 8`-rule Runge–Kutta tableau (`c = (0, 1 / 3, 2 / 3, 1)`). -/
noncomputable def rk38Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 3
    | 2, 0 => -1 / 3 | 2, 1 => 1
    | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1
    | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 8 | 1 => 3 / 8 | 2 => 3 / 8 | _ => 1 / 8
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 3 | 2 => 2 / 3 | _ => 1

lemma rk38Tableau_def : rk38Tableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 3 | 2, 0 => -1 / 3 | 2, 1 => 1
        | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 / 8 | 1 => 3 / 8 | 2 => 3 / 8 | _ => 1 / 8,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 3 | 2 => 2 / 3 | _ => 1⟩ := rfl

@[simp, grind =] lemma rk38Tableau_matrix_apply (i j : Fin 4) :
    rk38Tableau.matrix i j = match i.1, j.1 with
      | 1, 0 => 1 / 3 | 2, 0 => -1 / 3 | 2, 1 => 1
      | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | _, _ => 0 := rfl

@[simp, grind =] lemma rk38Tableau_weights_apply (i : Fin 4) :
    rk38Tableau.weights i = match i.1 with
      | 0 => 1 / 8 | 1 => 3 / 8 | 2 => 3 / 8 | _ => 1 / 8 := rfl

@[simp, grind =] lemma rk38Tableau_nodes_apply (i : Fin 4) :
    rk38Tableau.nodes i = match i.1 with | 0 => 0 | 1 => 1 / 3 | 2 => 2 / 3 | _ => 1 := rfl

/-- `rk38Tableau` is the `(c₂, c₃) = (1 / 3, 2 / 3)` instance of `rk4Family2Tableau`. -/
theorem rk38Tableau_eq_rk4Family2 : rk38Tableau = rk4Family2Tableau (1 / 3) (2 / 3) := by
  ext i j
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

/-- `rk38Tableau` is explicit. -/
theorem rk38Tableau_isExplicit : rk38Tableau.IsExplicit := by
  rw [rk38Tableau_eq_rk4Family2]; exact rk4Family2Tableau_isExplicit (1 / 3) (2 / 3)

/-- `rk38Tableau` is node-consistent. -/
theorem rk38Tableau_isNodeConsistent : rk38Tableau.IsNodeConsistent := by
  rw [rk38Tableau_eq_rk4Family2]; exact rk4Family2Tableau_isNodeConsistent (1 / 3) (2 / 3)

/-- `rk38Tableau` has Butcher-tree order `4`. -/
theorem rk38Tableau_isOrder_four : rk38Tableau.IsOrder 4 := by
  rw [rk38Tableau_eq_rk4Family2]
  exact rk4Family2Tableau_isOrder_four (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `rk38Tableau` has algebraic RKRLS order `2`. -/
theorem rk38Tableau_isRKRLSOrder_two : IsRKRLSOrder rk38Tableau 2 := by
  have hcs : rk38Tableau.nodes ⟨4 - 1, by decide⟩ = 1 := rfl
  rw [ButcherTableau.isRKRLSOrder_two_iff rk38Tableau_isNodeConsistent hcs]
  exact rk38Tableau_isOrder_four.mono (by omega)

/-- `rk38Tableau` does not have algebraic RKRLS order `3` (`b₀ = 1 / 8 ≠ 0`, `a^T c = 1 / 3`). -/
theorem not_rk38Tableau_isRKRLSOrder_three : ¬ IsRKRLSOrder rk38Tableau 3 := by
  have hcs : rk38Tableau.nodes ⟨4 - 1, by decide⟩ = 1 := rfl
  rw [ButcherTableau.isRKRLSOrder_three_iff rk38Tableau_isNodeConsistent hcs]
  rintro ⟨_, hw0 | hac⟩
  · norm_num at hw0
  · simp only [dotProduct, Fin.sum_univ_four, Fin.isValue,
      ButcherTableau.lastRowVec_apply rk38Tableau (by decide : 0 < 4),
      rk38Tableau_matrix_apply, rk38Tableau_nodes_apply] at hac
    norm_num at hac

/-- Counterexample for the §3.3 line 907 source erratum: substituting the literal printed
denominator `12 c₃ (1 - c₂) (c₃ - c₂)` for `b₃` (with `b₁ = 1 - b₂ - b₃ - b₄`) at
`(c₂, c₃) = (1 / 3, 2 / 3)` yields an explicit, node-consistent order-1 tableau failing
order `2`. -/
theorem not_rk4Family2_printed_isOrder_two :
    ∃ T : ButcherTableau 4, T.IsExplicit ∧ T.IsNodeConsistent ∧ T.IsOrder 1 ∧
      T.nodes 1 = 1 / 3 ∧ T.nodes 2 = 2 / 3 ∧
      T.weights 2 = (1 - 2 * T.nodes 1) / (12 * T.nodes 2 * (1 - T.nodes 1) *
        (T.nodes 2 - T.nodes 1)) ∧
      T.weights 0 = 1 - T.weights 1 - T.weights 2 - T.weights 3 ∧ ¬ T.IsOrder 2 := by
  let c₂ : ℝ := 1 / 3
  let c₃ : ℝ := 2 / 3
  let b₂ : ℝ := (2 * c₃ - 1) / (12 * c₂ * (1 - c₂) * (c₃ - c₂))
  let b₃ : ℝ := (1 - 2 * c₂) / (12 * c₃ * (1 - c₂) * (c₃ - c₂))
  let b₄ : ℝ := (3 + 6 * c₂ * c₃ - 4 * c₂ - 4 * c₃) / (12 * (1 - c₂) * (1 - c₃))
  let T : ButcherTableau 4 :=
    { matrix := rk38Tableau.matrix
      weights := fun i ↦ match i.1 with | 0 => 1 - b₂ - b₃ - b₄ | 1 => b₂ | 2 => b₃ | _ => b₄
      nodes := rk38Tableau.nodes }
  have hE : T.IsExplicit := rk38Tableau_isExplicit
  have hnc : T.IsNodeConsistent := rk38Tableau_isNodeConsistent
  have ho1 : T.IsOrder 1 := by
    rw [ButcherTableau.isOrder_one_iff_isOrderOne, ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]
    simp [T]; ring
  refine ⟨T, hE, hnc, ho1, rfl, rfl, by norm_num [T, b₃, c₂, c₃], rfl, fun ho2 ↦ ?_⟩
  rw [ButcherTableau.isOrder_two_iff_isOrderTwo hnc, ButcherTableau.isOrderTwo_iff] at ho2
  have hbc := ho2.2
  rw [Fin.sum_univ_four] at hbc
  norm_num [T, b₂, b₃, b₄, c₂, c₃] at hbc

private lemma rk4_subfamily_quad_ne_zero (c₂ : ℝ) : 1 - 4 * c₂ + 6 * c₂ ^ 2 ≠ 0 := by
  intro h; nlinarith [sq_nonneg (6 * c₂ - 2)]

/-- One-parameter `b₁ = 0` subfamily of 4-stage, order-4 RKRLS tableaus (§3.3 lines 917–928). -/
noncomputable def rk4RKRLSSubfamilyTableau (c₂ : ℝ) : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    let c3 := (2 * c₂ - 1) / (6 * c₂ - 2)
    let a32 := (1 - 4 * c₂ + 6 * c₂ ^ 2) / (8 * c₂ * (1 - 3 * c₂) ^ 2)
    let den4 := 1 - 10 * c₂ + 36 * c₂ ^ 2 - 60 * c₂ ^ 3 + 36 * c₂ ^ 4
    let a42 := -(-1 + c₂) ^ 2 * (1 - 8 * c₂ + 18 * c₂ ^ 2) / (2 * c₂ * den4)
    let a43 := 2 * (1 - 3 * c₂) ^ 2 * (-1 + c₂) * (-1 + 4 * c₂) / den4
    match i.1, j.1 with
    | 1, 0 => c₂
    | 2, 0 => c3 - a32 | 2, 1 => a32
    | 3, 0 => 1 - a42 - a43 | 3, 1 => a42 | 3, 2 => a43
    | _, _ => 0
  weights := fun i ↦ match i.1 with
    | 0 => 0
    | 1 => 1 / (6 - 30 * c₂ + 60 * c₂ ^ 2 - 36 * c₂ ^ 3)
    | 2 => 2 * (-1 + 3 * c₂) ^ 3 / (3 * (-1 + 4 * c₂) * (1 - 4 * c₂ + 6 * c₂ ^ 2))
    | _ => (1 - 6 * c₂ + 6 * c₂ ^ 2) / (6 - 30 * c₂ + 24 * c₂ ^ 2)
  nodes := fun i ↦ match i.1 with
    | 0 => 0 | 1 => c₂ | 2 => (2 * c₂ - 1) / (6 * c₂ - 2) | _ => 1

lemma rk4RKRLSSubfamilyTableau_def (c₂ : ℝ) : rk4RKRLSSubfamilyTableau c₂ =
    ⟨Matrix.of fun i j ↦
        let c3 := (2 * c₂ - 1) / (6 * c₂ - 2)
        let a32 := (1 - 4 * c₂ + 6 * c₂ ^ 2) / (8 * c₂ * (1 - 3 * c₂) ^ 2)
        let den4 := 1 - 10 * c₂ + 36 * c₂ ^ 2 - 60 * c₂ ^ 3 + 36 * c₂ ^ 4
        let a42 := -(-1 + c₂) ^ 2 * (1 - 8 * c₂ + 18 * c₂ ^ 2) / (2 * c₂ * den4)
        let a43 := 2 * (1 - 3 * c₂) ^ 2 * (-1 + c₂) * (-1 + 4 * c₂) / den4
        match i.1, j.1 with
        | 1, 0 => c₂
        | 2, 0 => c3 - a32 | 2, 1 => a32
        | 3, 0 => 1 - a42 - a43 | 3, 1 => a42 | 3, 2 => a43
        | _, _ => 0,
      fun i ↦ match i.1 with
        | 0 => 0
        | 1 => 1 / (6 - 30 * c₂ + 60 * c₂ ^ 2 - 36 * c₂ ^ 3)
        | 2 => 2 * (-1 + 3 * c₂) ^ 3 / (3 * (-1 + 4 * c₂) * (1 - 4 * c₂ + 6 * c₂ ^ 2))
        | _ => (1 - 6 * c₂ + 6 * c₂ ^ 2) / (6 - 30 * c₂ + 24 * c₂ ^ 2),
      fun i ↦ match i.1 with
        | 0 => 0 | 1 => c₂ | 2 => (2 * c₂ - 1) / (6 * c₂ - 2) | _ => 1⟩ := rfl

@[simp, grind =] lemma rk4RKRLSSubfamilyTableau_matrix_apply (c₂ : ℝ) (i j : Fin 4) :
    (rk4RKRLSSubfamilyTableau c₂).matrix i j =
      let c3 := (2 * c₂ - 1) / (6 * c₂ - 2)
      let a32 := (1 - 4 * c₂ + 6 * c₂ ^ 2) / (8 * c₂ * (1 - 3 * c₂) ^ 2)
      let den4 := 1 - 10 * c₂ + 36 * c₂ ^ 2 - 60 * c₂ ^ 3 + 36 * c₂ ^ 4
      let a42 := -(-1 + c₂) ^ 2 * (1 - 8 * c₂ + 18 * c₂ ^ 2) / (2 * c₂ * den4)
      let a43 := 2 * (1 - 3 * c₂) ^ 2 * (-1 + c₂) * (-1 + 4 * c₂) / den4
      match i.1, j.1 with
      | 1, 0 => c₂
      | 2, 0 => c3 - a32 | 2, 1 => a32
      | 3, 0 => 1 - a42 - a43 | 3, 1 => a42 | 3, 2 => a43
      | _, _ => 0 := rfl

@[simp, grind =] lemma rk4RKRLSSubfamilyTableau_weights_apply (c₂ : ℝ) (i : Fin 4) :
    (rk4RKRLSSubfamilyTableau c₂).weights i = match i.1 with
      | 0 => 0
      | 1 => 1 / (6 - 30 * c₂ + 60 * c₂ ^ 2 - 36 * c₂ ^ 3)
      | 2 => 2 * (-1 + 3 * c₂) ^ 3 / (3 * (-1 + 4 * c₂) * (1 - 4 * c₂ + 6 * c₂ ^ 2))
      | _ => (1 - 6 * c₂ + 6 * c₂ ^ 2) / (6 - 30 * c₂ + 24 * c₂ ^ 2) := rfl

@[simp, grind =] lemma rk4RKRLSSubfamilyTableau_nodes_apply (c₂ : ℝ) (i : Fin 4) :
    (rk4RKRLSSubfamilyTableau c₂).nodes i = match i.1 with
      | 0 => 0 | 1 => c₂ | 2 => (2 * c₂ - 1) / (6 * c₂ - 2) | _ => 1 := rfl

/-- Identification of `rk4RKRLSSubfamilyTableau c₂` with `rk4Family2Tableau c₂ c₃` at
`c₃ = (2 * c₂ - 1) / (6 * c₂ - 2)`. -/
theorem rk4RKRLSSubfamilyTableau_eq_rk4Family2 {c₂ : ℝ} (hc2 : c₂ ≠ 0) (hc2_1 : 1 - c₂ ≠ 0)
    (hc2h : 1 - 2 * c₂ ≠ 0) (hc2_3 : 1 - 3 * c₂ ≠ 0) (hc2_4 : 1 - 4 * c₂ ≠ 0)
    (hpoly : 1 - 6 * c₂ + 6 * c₂ ^ 2 ≠ 0) :
    rk4RKRLSSubfamilyTableau c₂ = rk4Family2Tableau c₂ ((2 * c₂ - 1) / (6 * c₂ - 2)) := by
  have hq := rk4_subfamily_quad_ne_zero c₂
  let d : ℝ := 6 * c₂ - 2
  have hd_ne : d ≠ 0 := fun h ↦ hc2_3 (by dsimp only [d] at h; linarith)
  have h4c : 4 * c₂ - 1 ≠ 0 := fun h ↦ hc2_4 (by linarith)
  have hc3_def : (2 * c₂ - 1) / (6 * c₂ - 2) = (2 * c₂ - 1) / d := rfl
  have hc3_1_eq : 1 - (2 * c₂ - 1) / d = (4 * c₂ - 1) / d := by
    field_simp; dsimp only [d]; ring
  have hdiff_eq : (2 * c₂ - 1) / d - c₂ = -(1 - 4 * c₂ + 6 * c₂ ^ 2) / d := by
    field_simp; dsimp only [d]; ring
  have hden_eq : 3 + 6 * c₂ * ((2 * c₂ - 1) / d) - 4 * c₂ - 4 * ((2 * c₂ - 1) / d) =
      -2 * (1 - 6 * c₂ + 6 * c₂ ^ 2) / d := by
    field_simp; dsimp only [d]; ring
  have hden4 : 1 - 10 * c₂ + 36 * c₂ ^ 2 - 60 * c₂ ^ 3 + 36 * c₂ ^ 4 ≠ 0 := by
    rw [show 1 - 10 * c₂ + 36 * c₂ ^ 2 - 60 * c₂ ^ 3 + 36 * c₂ ^ 4 =
      (1 - 4 * c₂ + 6 * c₂ ^ 2) * (1 - 6 * c₂ + 6 * c₂ ^ 2) by ring]
    exact mul_ne_zero hq hpoly
  have hc3_ne : (2 * c₂ - 1) / d ≠ 0 := div_ne_zero (fun h ↦ hc2h (by linarith)) hd_ne
  have hc3_1_ne : 1 - (2 * c₂ - 1) / d ≠ 0 := by rw [hc3_1_eq]; exact div_ne_zero h4c hd_ne
  have hdiff_ne : (2 * c₂ - 1) / d - c₂ ≠ 0 := by
    rw [hdiff_eq]; exact div_ne_zero (neg_ne_zero.mpr hq) hd_ne
  have hden_ne : 3 + 6 * c₂ * ((2 * c₂ - 1) / d) - 4 * c₂ - 4 * ((2 * c₂ - 1) / d) ≠ 0 := by
    rw [hden_eq]; exact div_ne_zero (mul_ne_zero (by norm_num) hpoly) hd_ne
  have hb2 : 1 / (6 - 30 * c₂ + 60 * c₂ ^ 2 - 36 * c₂ ^ 3) =
      (2 * ((2 * c₂ - 1) / (6 * c₂ - 2)) - 1) /
        (12 * c₂ * (1 - c₂) * ((2 * c₂ - 1) / (6 * c₂ - 2) - c₂)) := by
    have hd1 : 6 - 30 * c₂ + 60 * c₂ ^ 2 - 36 * c₂ ^ 3 ≠ 0 := by
      rw [show 6 - 30 * c₂ + 60 * c₂ ^ 2 - 36 * c₂ ^ 3 =
        6 * (1 - c₂) * (1 - 4 * c₂ + 6 * c₂ ^ 2) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hc2_1) hq
    rw [hc3_def, div_eq_div_iff hd1 (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) hc2) hc2_1) hdiff_ne)]
    field_simp; dsimp only [d]; ring
  have hb3 : 2 * (-1 + 3 * c₂) ^ 3 / (3 * (-1 + 4 * c₂) * (1 - 4 * c₂ + 6 * c₂ ^ 2)) =
      (1 - 2 * c₂) / (12 * ((2 * c₂ - 1) / (6 * c₂ - 2)) *
        (1 - (2 * c₂ - 1) / (6 * c₂ - 2)) * ((2 * c₂ - 1) / (6 * c₂ - 2) - c₂)) := by
    have hden3 : 3 * (-1 + 4 * c₂) * (1 - 4 * c₂ + 6 * c₂ ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (fun h ↦ hc2_4 (by linarith))) hq
    rw [hc3_def, div_eq_div_iff hden3 (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) hc3_ne) hc3_1_ne) hdiff_ne)]
    field_simp; dsimp only [d]; ring
  have hb4 : (1 - 6 * c₂ + 6 * c₂ ^ 2) / (6 - 30 * c₂ + 24 * c₂ ^ 2) =
      (3 + 6 * c₂ * ((2 * c₂ - 1) / (6 * c₂ - 2)) - 4 * c₂ -
        4 * ((2 * c₂ - 1) / (6 * c₂ - 2))) /
        (12 * (1 - c₂) * (1 - (2 * c₂ - 1) / (6 * c₂ - 2))) := by
    have hd2 : 6 - 30 * c₂ + 24 * c₂ ^ 2 ≠ 0 := by
      rw [show 6 - 30 * c₂ + 24 * c₂ ^ 2 = 6 * (1 - c₂) * (1 - 4 * c₂) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hc2_1) hc2_4
    rw [hc3_def, div_eq_div_iff hd2 (mul_ne_zero (mul_ne_zero (by norm_num) hc2_1) hc3_1_ne)]
    field_simp; dsimp only [d]; ring
  have ha32 : (1 - 4 * c₂ + 6 * c₂ ^ 2) / (8 * c₂ * (1 - 3 * c₂) ^ 2) =
      ((2 * c₂ - 1) / (6 * c₂ - 2)) * ((2 * c₂ - 1) / (6 * c₂ - 2) - c₂) /
        (2 * c₂ * (1 - 2 * c₂)) := by
    have hd3 : 8 * c₂ * (1 - 3 * c₂) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc2) (pow_ne_zero 2 hc2_3)
    rw [hc3_def, div_eq_div_iff hd3 (mul_ne_zero (mul_ne_zero (by norm_num) hc2) hc2h)]
    field_simp; dsimp only [d]; ring
  have ha42 : -(-1 + c₂) ^ 2 * (1 - 8 * c₂ + 18 * c₂ ^ 2) /
      (2 * c₂ * (1 - 10 * c₂ + 36 * c₂ ^ 2 - 60 * c₂ ^ 3 + 36 * c₂ ^ 4)) =
      (1 - c₂) * (c₂ + 5 * ((2 * c₂ - 1) / (6 * c₂ - 2)) -
        4 * ((2 * c₂ - 1) / (6 * c₂ - 2)) ^ 2 - 2) /
        (2 * c₂ * ((2 * c₂ - 1) / (6 * c₂ - 2) - c₂) *
          (3 + 6 * c₂ * ((2 * c₂ - 1) / (6 * c₂ - 2)) - 4 * c₂ -
            4 * ((2 * c₂ - 1) / (6 * c₂ - 2)))) := by
    have hd4 : 2 * c₂ * (1 - 10 * c₂ + 36 * c₂ ^ 2 - 60 * c₂ ^ 3 + 36 * c₂ ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc2) hden4
    rw [hc3_def, div_eq_div_iff hd4 (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) hc2) hdiff_ne) hden_ne)]
    field_simp; dsimp only [d]; ring
  have ha43 : 2 * (1 - 3 * c₂) ^ 2 * (-1 + c₂) * (-1 + 4 * c₂) /
      (1 - 10 * c₂ + 36 * c₂ ^ 2 - 60 * c₂ ^ 3 + 36 * c₂ ^ 4) =
      (1 - c₂) * (1 - (2 * c₂ - 1) / (6 * c₂ - 2)) * (1 - 2 * c₂) /
        (((2 * c₂ - 1) / (6 * c₂ - 2)) * ((2 * c₂ - 1) / (6 * c₂ - 2) - c₂) *
          (3 + 6 * c₂ * ((2 * c₂ - 1) / (6 * c₂ - 2)) - 4 * c₂ -
            4 * ((2 * c₂ - 1) / (6 * c₂ - 2)))) := by
    rw [hc3_def, div_eq_div_iff hden4 (mul_ne_zero (mul_ne_zero hc3_ne hdiff_ne) hden_ne)]
    field_simp; dsimp only [d]; ring
  have hb0 : (0 : ℝ) =
      1 - 1 / (6 - 30 * c₂ + 60 * c₂ ^ 2 - 36 * c₂ ^ 3) -
        2 * (-1 + 3 * c₂) ^ 3 / (3 * (-1 + 4 * c₂) * (1 - 4 * c₂ + 6 * c₂ ^ 2)) -
        (1 - 6 * c₂ + 6 * c₂ ^ 2) / (6 - 30 * c₂ + 24 * c₂ ^ 2) := by
    set s₁ := 1 - c₂; set s₂ := 1 - 4 * c₂; set s₃ := 1 - 4 * c₂ + 6 * c₂ ^ 2
    have hs1 : s₁ ≠ 0 := hc2_1
    have hs2 : s₂ ≠ 0 := hc2_4
    have hs3 : s₃ ≠ 0 := hq
    rw [show 6 - 30 * c₂ + 60 * c₂ ^ 2 - 36 * c₂ ^ 3 = 6 * s₁ * s₃ by dsimp only [s₁, s₃]; ring,
      show 6 - 30 * c₂ + 24 * c₂ ^ 2 = 6 * s₁ * s₂ by dsimp only [s₁, s₂]; ring,
      show -1 + 4 * c₂ = -s₂ by dsimp only [s₂]; ring]
    field_simp; dsimp only [s₁, s₂, s₃]; ring
  ext i j
  · fin_cases i <;> fin_cases j <;>
      dsimp only [rk4RKRLSSubfamilyTableau_matrix_apply, rk4Family2Tableau_matrix_apply]
    all_goals first | rfl | exact ha32 | exact ha42 | exact ha43 |
      (change _ - _ = _ - _; rw [ha32]) | (change 1 - _ - _ = 1 - _ - _; rw [ha42, ha43])
  · fin_cases i <;>
      dsimp only [rk4RKRLSSubfamilyTableau_weights_apply, rk4Family2Tableau_weights_apply]
    · change 0 = 1 - _ - _ - _; rw [← hb2, ← hb3, ← hb4]; exact hb0
    · exact hb2
    · exact hb3
    · exact hb4
  · fin_cases i <;> simp

/-- Every member of `rk4RKRLSSubfamilyTableau` is explicit. -/
theorem rk4RKRLSSubfamilyTableau_isExplicit (c₂ : ℝ) :
    (rk4RKRLSSubfamilyTableau c₂).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

/-- Every member of `rk4RKRLSSubfamilyTableau` is node-consistent. -/
theorem rk4RKRLSSubfamilyTableau_isNodeConsistent (c₂ : ℝ) :
    (rk4RKRLSSubfamilyTableau c₂).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      rk4RKRLSSubfamilyTableau_nodes_apply, rk4RKRLSSubfamilyTableau_matrix_apply] <;>
    norm_num
  ring

/-- Under the subfamily nondegeneracy hypotheses, `rk4RKRLSSubfamilyTableau c₂` has order `4`. -/
theorem rk4RKRLSSubfamilyTableau_isOrder_four {c₂ : ℝ} (hc2 : c₂ ≠ 0) (hc2_1 : 1 - c₂ ≠ 0)
    (hc2h : 1 - 2 * c₂ ≠ 0) (hc2_3 : 1 - 3 * c₂ ≠ 0) (hc2_4 : 1 - 4 * c₂ ≠ 0)
    (hpoly : 1 - 6 * c₂ + 6 * c₂ ^ 2 ≠ 0) :
    (rk4RKRLSSubfamilyTableau c₂).IsOrder 4 := by
  rw [rk4RKRLSSubfamilyTableau_eq_rk4Family2 hc2 hc2_1 hc2h hc2_3 hc2_4 hpoly]
  have hq := rk4_subfamily_quad_ne_zero c₂
  let d : ℝ := 6 * c₂ - 2
  have hd_ne : d ≠ 0 := fun h ↦ hc2_3 (by dsimp only [d] at h; linarith)
  refine rk4Family2Tableau_isOrder_four hc2 hc2_1 hc2h
    (div_ne_zero (fun h ↦ hc2h (by linarith)) hd_ne) ?_ ?_ ?_
  · rw [show 1 - (2 * c₂ - 1) / d = (4 * c₂ - 1) / d by field_simp; dsimp only [d]; ring]
    exact div_ne_zero (fun h ↦ hc2_4 (by linarith)) hd_ne
  · rw [show (2 * c₂ - 1) / d - c₂ = -(1 - 4 * c₂ + 6 * c₂ ^ 2) / d by
      field_simp; dsimp only [d]; ring]
    exact div_ne_zero (neg_ne_zero.mpr hq) hd_ne
  · rw [show 3 + 6 * c₂ * ((2 * c₂ - 1) / d) - 4 * c₂ - 4 * ((2 * c₂ - 1) / d) =
        -2 * (1 - 6 * c₂ + 6 * c₂ ^ 2) / d by field_simp; dsimp only [d]; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hpoly) hd_ne

/-- First quadrature weight `b₀ = 0` of `rk4RKRLSSubfamilyTableau c₂`. -/
theorem rk4RKRLSSubfamilyTableau_weights_zero (c₂ : ℝ) :
    (rk4RKRLSSubfamilyTableau c₂).weights 0 = 0 := rfl

/-- Under the subfamily nondegeneracy hypotheses,
`((rk4RKRLSSubfamilyTableau c₂).weights ᵥ* (rk4RKRLSSubfamilyTableau c₂).matrix) 0 = 0`. -/
theorem rk4RKRLSSubfamilyTableau_vecMul_zero {c₂ : ℝ} (hc2 : c₂ ≠ 0) (hc2_1 : 1 - c₂ ≠ 0)
    (hc2h : 1 - 2 * c₂ ≠ 0) (hc2_3 : 1 - 3 * c₂ ≠ 0) (hc2_4 : 1 - 4 * c₂ ≠ 0)
    (hpoly : 1 - 6 * c₂ + 6 * c₂ ^ 2 ≠ 0) :
    ((rk4RKRLSSubfamilyTableau c₂).weights ᵥ* (rk4RKRLSSubfamilyTableau c₂).matrix) 0 = 0 := by
  have hD : (rk4RKRLSSubfamilyTableau c₂).HasAdjointOrderOne := by
    rw [rk4RKRLSSubfamilyTableau_eq_rk4Family2 hc2 hc2_1 hc2h hc2_3 hc2_4 hpoly]
    have hq := rk4_subfamily_quad_ne_zero c₂
    let d : ℝ := 6 * c₂ - 2
    have hd_ne : d ≠ 0 := fun h ↦ hc2_3 (by dsimp only [d] at h; linarith)
    refine rk4Family2Tableau_hasAdjointOrderOne hc2 hc2_1 hc2h
      (div_ne_zero (fun h ↦ hc2h (by linarith)) hd_ne) ?_ ?_ ?_
    · rw [show 1 - (2 * c₂ - 1) / d = (4 * c₂ - 1) / d by field_simp; dsimp only [d]; ring]
      exact div_ne_zero (fun h ↦ hc2_4 (by linarith)) hd_ne
    · rw [show (2 * c₂ - 1) / d - c₂ = -(1 - 4 * c₂ + 6 * c₂ ^ 2) / d by
        field_simp; dsimp only [d]; ring]
      exact div_ne_zero (neg_ne_zero.mpr hq) hd_ne
    · rw [show 3 + 6 * c₂ * ((2 * c₂ - 1) / d) - 4 * c₂ - 4 * ((2 * c₂ - 1) / d) =
          -2 * (1 - 6 * c₂ + 6 * c₂ ^ 2) / d by field_simp; dsimp only [d]; ring]
      exact div_ne_zero (mul_ne_zero (by norm_num) hpoly) hd_ne
  rw [HasAdjointOrderOne.vecMul_zero_of_nodes_zero hD rfl, rk4RKRLSSubfamilyTableau_weights_zero]

/-- Under the subfamily nondegeneracy hypotheses, `rk4RKRLSSubfamilyTableau c₂` has algebraic
RKRLS order `4`. -/
theorem rk4RKRLSSubfamilyTableau_isRKRLSOrder_four {c₂ : ℝ} (hc2 : c₂ ≠ 0) (hc2_1 : 1 - c₂ ≠ 0)
    (hc2h : 1 - 2 * c₂ ≠ 0) (hc2_3 : 1 - 3 * c₂ ≠ 0) (hc2_4 : 1 - 4 * c₂ ≠ 0)
    (hpoly : 1 - 6 * c₂ + 6 * c₂ ^ 2 ≠ 0) :
    IsRKRLSOrder (rk4RKRLSSubfamilyTableau c₂) 4 := by
  have hcs : (rk4RKRLSSubfamilyTableau c₂).nodes ⟨4 - 1, by decide⟩ = 1 := rfl
  rw [ButcherTableau.isRKRLSOrder_four_iff (rk4RKRLSSubfamilyTableau_isNodeConsistent c₂) hcs]
  exact ⟨rk4RKRLSSubfamilyTableau_isOrder_four hc2 hc2_1 hc2h hc2_3 hc2_4 hpoly,
    Or.inl ⟨rk4RKRLSSubfamilyTableau_vecMul_zero hc2 hc2_1 hc2h hc2_3 hc2_4 hpoly, rfl⟩⟩

/-- The explicit 4-stage, order-4 RKRLS tableau `New4` (`c₂ = 1 / 6`, `c₃ = 2 / 3`, `b₁ = 0`). -/
noncomputable def new4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 6
    | 2, 0 => -5 / 6 | 2, 1 => 3 / 2
    | 3, 0 => 7 / 2 | 3, 1 => -25 / 6 | 3, 2 => 5 / 3
    | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 2 / 5 | 2 => 1 / 2 | _ => 1 / 10
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 6 | 2 => 2 / 3 | _ => 1

lemma new4Tableau_def : new4Tableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 6 | 2, 0 => -5 / 6 | 2, 1 => 3 / 2
        | 3, 0 => 7 / 2 | 3, 1 => -25 / 6 | 3, 2 => 5 / 3 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 2 / 5 | 2 => 1 / 2 | _ => 1 / 10,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 6 | 2 => 2 / 3 | _ => 1⟩ := rfl

@[simp, grind =] lemma new4Tableau_matrix_apply (i j : Fin 4) :
    new4Tableau.matrix i j = match i.1, j.1 with
      | 1, 0 => 1 / 6 | 2, 0 => -5 / 6 | 2, 1 => 3 / 2
      | 3, 0 => 7 / 2 | 3, 1 => -25 / 6 | 3, 2 => 5 / 3 | _, _ => 0 := rfl

@[simp, grind =] lemma new4Tableau_weights_apply (i : Fin 4) :
    new4Tableau.weights i = match i.1 with
      | 0 => 0 | 1 => 2 / 5 | 2 => 1 / 2 | _ => 1 / 10 := rfl

@[simp, grind =] lemma new4Tableau_nodes_apply (i : Fin 4) :
    new4Tableau.nodes i = match i.1 with | 0 => 0 | 1 => 1 / 6 | 2 => 2 / 3 | _ => 1 := rfl

/-- `new4Tableau` is the `c₂ = 1 / 6` instance of `rk4RKRLSSubfamilyTableau`. -/
theorem new4Tableau_eq_rk4RKRLSSubfamily : new4Tableau = rk4RKRLSSubfamilyTableau (1 / 6) := by
  ext i j
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

/-- `new4Tableau` is explicit. -/
theorem new4Tableau_isExplicit : new4Tableau.IsExplicit := by
  rw [new4Tableau_eq_rk4RKRLSSubfamily]; exact rk4RKRLSSubfamilyTableau_isExplicit (1 / 6)

/-- `new4Tableau` is node-consistent. -/
theorem new4Tableau_isNodeConsistent : new4Tableau.IsNodeConsistent := by
  rw [new4Tableau_eq_rk4RKRLSSubfamily]; exact rk4RKRLSSubfamilyTableau_isNodeConsistent (1 / 6)

/-- `new4Tableau` has Butcher-tree order `4`. -/
theorem new4Tableau_isOrder_four : new4Tableau.IsOrder 4 := by
  rw [new4Tableau_eq_rk4RKRLSSubfamily]
  exact rk4RKRLSSubfamilyTableau_isOrder_four (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `new4Tableau` has algebraic RKRLS order `4`. -/
theorem new4Tableau_isRKRLSOrder_four : IsRKRLSOrder new4Tableau 4 := by
  rw [new4Tableau_eq_rk4RKRLSSubfamily]
  exact rk4RKRLSSubfamilyTableau_isRKRLSOrder_four (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end FourStageFamilies

end Papers.arxiv_2607_06788


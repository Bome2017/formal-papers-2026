module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bianchi Type IX Vacuum Models in Hořava Gravity: Hierarchy and Special Invariant Sets

Table 1 Bianchi type stratification (`I`, `II`, `VI₀`, `VII₀`, `VIII`, `IX`) in 5D Misner and
6D variables, flow-invariance theorems on convex intervals, discrete symmetry invariance, the
Kasner circle `K^○`, Taub points, unstable Kasner arcs, stable Kasner sets, `p_{VI₀}`,
period-2 cycles, and locally rotationally symmetric (`LRS`) invariant sets
(`main.tex`).

## Main declarations

* **Bianchi hierarchy (5D & 6D)**: `BianchiI5`, `BianchiIIPos5`,
  `BianchiII5`, `BianchiVI0Slot1Five`, `BianchiVI0PosNeg1Five`,
  `BianchiVI0Five`, `BianchiVII0Slot1Five`,
  `BianchiVII0Pos1Five`, `BianchiVII0Five`,
  `BianchiVIIISlot1Five`, `BianchiVIII5`, `BianchiIXPos5`,
  `BianchiIX5`, `BianchiI6`, `BianchiIIPos6`,
  `BianchiII6`, `BianchiVI0Six`, `BianchiVII0Six`,
  `BianchiVIII6`, `BianchiIXPos6`, `BianchiIX6`.
* **Kasner & LRS sets**: `kasnerCircle5`, `taubPoint1`, `taubPoint2`,
  `taubPoint3`, `kasnerQ1`, `kasnerQ2`, `kasnerQ3`,
  `kasnerArc1`, `kasnerArc2`, `kasnerArc3`,
  `kasnerArcInt1`, `kasnerArcInt2`, `kasnerArcInt3`,
  `kasnerStableSet5`, `kasnerStableSetVIVII5`, `pVI05`,
  `period2Cycle5`, `period2CycleVI05`, `LRSPlus5`,
  `LRSMinus5`, `LRS1Set5`, `IsLRS5`, `IsLRS6`.

## Source correspondence

* `main.tex`: `\label{intro:classAmodels}`, `\label{LRSIXeq}`.

## Formalization Notes
None.
-/
@[expose] public section
open Filter Set
namespace Papers.arxiv_2603_13104
/-! ### 1. Table 1 Bianchi Hierarchy (`5D` and `6D`) -/
section BianchiHierarchy
/-- 5D Bianchi type I set (`K^○`). -/
def BianchiI5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0}
/-- 5D Bianchi type II positive union. -/
def BianchiIIPos5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ ((0 < y 2 ∧ y 3 = 0 ∧ y 4 = 0) ∨
    (y 2 = 0 ∧ 0 < y 3 ∧ y 4 = 0) ∨ (y 2 = 0 ∧ y 3 = 0 ∧ 0 < y 4))}
/-- 5D Bianchi type II union. -/
def BianchiII5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ ((y 2 ≠ 0 ∧ y 3 = 0 ∧ y 4 = 0) ∨
    (y 2 = 0 ∧ y 3 ≠ 0 ∧ y 4 = 0) ∨ (y 2 = 0 ∧ y 3 = 0 ∧ y 4 ≠ 0))}
/-- 5D Bianchi type `VI₀` slot 1 (`N₁ = 0, N₂ N₃ < 0`). -/
def BianchiVI0Slot1Five : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 = 0 ∧ y 3 * y 4 < 0}
/-- 5D Bianchi type `VI₀` positive-negative slot 1 (`N₁ = 0, N₂ > 0, N₃ < 0`). -/
def BianchiVI0PosNeg1Five : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 = 0 ∧ 0 < y 3 ∧ y 4 < 0}
/-- 5D Bianchi type `VI₀` union. -/
def BianchiVI0Five : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ ((y 2 = 0 ∧ y 3 * y 4 < 0) ∨
    (y 3 = 0 ∧ y 4 * y 2 < 0) ∨ (y 4 = 0 ∧ y 2 * y 3 < 0))}
/-- 5D Bianchi type `VII₀` slot 1 (`N₁ = 0, N₂ N₃ > 0`). -/
def BianchiVII0Slot1Five : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 = 0 ∧ 0 < y 3 * y 4}
/-- 5D Bianchi type `VII₀` positive slot 1 (`N₁ = 0, N₂ > 0, N₃ > 0`). -/
def BianchiVII0Pos1Five : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 = 0 ∧ 0 < y 3 ∧ 0 < y 4}
/-- 5D Bianchi type `VII₀` union. -/
def BianchiVII0Five : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ ((y 2 = 0 ∧ 0 < y 3 * y 4) ∨
    (y 3 = 0 ∧ 0 < y 4 * y 2) ∨ (y 4 = 0 ∧ 0 < y 2 * y 3))}
/-- 5D Bianchi type `VIII` slot 1 (`N₁ N₂ < 0, N₂ N₃ > 0`). -/
def BianchiVIIISlot1Five : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 * y 3 < 0 ∧ 0 < y 3 * y 4}
/-- 5D Bianchi type `VIII` union. -/
def BianchiVIII5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 ≠ 0 ∧ y 3 ≠ 0 ∧ y 4 ≠ 0 ∧
    ¬((0 < y 2 ∧ 0 < y 3 ∧ 0 < y 4) ∨ (y 2 < 0 ∧ y 3 < 0 ∧ y 4 < 0))}
/-- 5D Bianchi type `IX` positive component (`N₁, N₂, N₃ > 0`). -/
def BianchiIXPos5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ 0 < y 2 ∧ 0 < y 3 ∧ 0 < y 4}
/-- 5D Bianchi type `IX` union. -/
def BianchiIX5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ ((0 < y 2 ∧ 0 < y 3 ∧ 0 < y 4) ∨ (y 2 < 0 ∧ y 3 < 0 ∧ y 4 < 0))}
/-- 6D Bianchi type I set. -/
def BianchiI6 : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0}
/-- 6D Bianchi type II positive union. -/
def BianchiIIPos6 : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
    ((0 < x 3 ∧ x 4 = 0 ∧ x 5 = 0) ∨ (x 3 = 0 ∧ 0 < x 4 ∧ x 5 = 0) ∨
      (x 3 = 0 ∧ x 4 = 0 ∧ 0 < x 5))}
/-- 6D Bianchi type II union. -/
def BianchiII6 : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
    ((x 3 ≠ 0 ∧ x 4 = 0 ∧ x 5 = 0) ∨ (x 3 = 0 ∧ x 4 ≠ 0 ∧ x 5 = 0) ∨
      (x 3 = 0 ∧ x 4 = 0 ∧ x 5 ≠ 0))}
/-- 6D Bianchi type `VI₀` union. -/
def BianchiVI0Six : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
    ((x 3 = 0 ∧ x 4 * x 5 < 0) ∨ (x 4 = 0 ∧ x 5 * x 3 < 0) ∨ (x 5 = 0 ∧ x 3 * x 4 < 0))}
/-- 6D Bianchi type `VII₀` union. -/
def BianchiVII0Six : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
    ((x 3 = 0 ∧ 0 < x 4 * x 5) ∨ (x 4 = 0 ∧ 0 < x 5 * x 3) ∨ (x 5 = 0 ∧ 0 < x 3 * x 4))}
/-- 6D Bianchi type `VIII` union. -/
def BianchiVIII6 : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
    x 3 ≠ 0 ∧ x 4 ≠ 0 ∧ x 5 ≠ 0 ∧
    ¬((0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5) ∨ (x 3 < 0 ∧ x 4 < 0 ∧ x 5 < 0))}
/-- 6D Bianchi type `IX` positive component. -/
def BianchiIXPos6 : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5}
/-- 6D Bianchi type `IX` union. -/
def BianchiIX6 : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
    ((0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5) ∨ (x 3 < 0 ∧ x 4 < 0 ∧ x 5 < 0))}
theorem mem_bianchiI5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiI5 ↔ constraint5 y = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 := Iff.rfl
theorem mem_bianchiIIPos5_iff {y : EuclideanSpace ℝ (Fin 5)} : y ∈ BianchiIIPos5 ↔
    constraint5 y = 0 ∧ ((0 < y 2 ∧ y 3 = 0 ∧ y 4 = 0) ∨
      (y 2 = 0 ∧ 0 < y 3 ∧ y 4 = 0) ∨ (y 2 = 0 ∧ y 3 = 0 ∧ 0 < y 4)) := Iff.rfl
theorem mem_bianchiII5_iff {y : EuclideanSpace ℝ (Fin 5)} : y ∈ BianchiII5 ↔
    constraint5 y = 0 ∧ ((y 2 ≠ 0 ∧ y 3 = 0 ∧ y 4 = 0) ∨
      (y 2 = 0 ∧ y 3 ≠ 0 ∧ y 4 = 0) ∨ (y 2 = 0 ∧ y 3 = 0 ∧ y 4 ≠ 0)) := Iff.rfl
theorem mem_bianchiVI0Slot1Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVI0Slot1Five ↔ constraint5 y = 0 ∧ y 2 = 0 ∧ y 3 * y 4 < 0 := Iff.rfl
theorem mem_bianchiVI0PosNeg1Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVI0PosNeg1Five ↔ constraint5 y = 0 ∧ y 2 = 0 ∧ 0 < y 3 ∧ y 4 < 0 := Iff.rfl
theorem mem_bianchiVI0Five_iff {y : EuclideanSpace ℝ (Fin 5)} : y ∈ BianchiVI0Five ↔
    constraint5 y = 0 ∧ ((y 2 = 0 ∧ y 3 * y 4 < 0) ∨
      (y 3 = 0 ∧ y 4 * y 2 < 0) ∨ (y 4 = 0 ∧ y 2 * y 3 < 0)) := Iff.rfl
theorem mem_bianchiVII0Slot1Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVII0Slot1Five ↔ constraint5 y = 0 ∧ y 2 = 0 ∧ 0 < y 3 * y 4 := Iff.rfl
theorem mem_bianchiVII0Pos1Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVII0Pos1Five ↔ constraint5 y = 0 ∧ y 2 = 0 ∧ 0 < y 3 ∧ 0 < y 4 := Iff.rfl
theorem mem_bianchiVII0Five_iff {y : EuclideanSpace ℝ (Fin 5)} : y ∈ BianchiVII0Five ↔
    constraint5 y = 0 ∧ ((y 2 = 0 ∧ 0 < y 3 * y 4) ∨
      (y 3 = 0 ∧ 0 < y 4 * y 2) ∨ (y 4 = 0 ∧ 0 < y 2 * y 3)) := Iff.rfl
theorem mem_bianchiVIIISlot1Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVIIISlot1Five ↔ constraint5 y = 0 ∧ y 2 * y 3 < 0 ∧ 0 < y 3 * y 4 := Iff.rfl
theorem mem_bianchiVIII5_iff {y : EuclideanSpace ℝ (Fin 5)} : y ∈ BianchiVIII5 ↔
    constraint5 y = 0 ∧ y 2 ≠ 0 ∧ y 3 ≠ 0 ∧ y 4 ≠ 0 ∧
      ¬((0 < y 2 ∧ 0 < y 3 ∧ 0 < y 4) ∨ (y 2 < 0 ∧ y 3 < 0 ∧ y 4 < 0)) := Iff.rfl
theorem mem_bianchiIXPos5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiIXPos5 ↔ constraint5 y = 0 ∧ 0 < y 2 ∧ 0 < y 3 ∧ 0 < y 4 := Iff.rfl
theorem mem_bianchiIX5_iff {y : EuclideanSpace ℝ (Fin 5)} : y ∈ BianchiIX5 ↔ constraint5 y = 0 ∧
    ((0 < y 2 ∧ 0 < y 3 ∧ 0 < y 4) ∨ (y 2 < 0 ∧ y 3 < 0 ∧ y 4 < 0)) := Iff.rfl

theorem mem_bianchiI6_iff {x : EuclideanSpace ℝ (Fin 6)} : x ∈ BianchiI6 ↔
    hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 := Iff.rfl
theorem mem_bianchiIIPos6_iff {x : EuclideanSpace ℝ (Fin 6)} : x ∈ BianchiIIPos6 ↔
    hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ ((0 < x 3 ∧ x 4 = 0 ∧ x 5 = 0) ∨
      (x 3 = 0 ∧ 0 < x 4 ∧ x 5 = 0) ∨ (x 3 = 0 ∧ x 4 = 0 ∧ 0 < x 5)) := Iff.rfl
theorem mem_bianchiII6_iff {x : EuclideanSpace ℝ (Fin 6)} : x ∈ BianchiII6 ↔
    hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ ((x 3 ≠ 0 ∧ x 4 = 0 ∧ x 5 = 0) ∨
      (x 3 = 0 ∧ x 4 ≠ 0 ∧ x 5 = 0) ∨ (x 3 = 0 ∧ x 4 = 0 ∧ x 5 ≠ 0)) := Iff.rfl
theorem mem_bianchiVI0Six_iff {x : EuclideanSpace ℝ (Fin 6)} : x ∈ BianchiVI0Six ↔
    hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ ((x 3 = 0 ∧ x 4 * x 5 < 0) ∨
      (x 4 = 0 ∧ x 5 * x 3 < 0) ∨ (x 5 = 0 ∧ x 3 * x 4 < 0)) := Iff.rfl
theorem mem_bianchiVII0Six_iff {x : EuclideanSpace ℝ (Fin 6)} : x ∈ BianchiVII0Six ↔
    hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ ((x 3 = 0 ∧ 0 < x 4 * x 5) ∨
      (x 4 = 0 ∧ 0 < x 5 * x 3) ∨ (x 5 = 0 ∧ 0 < x 3 * x 4)) := Iff.rfl
theorem mem_bianchiVIII6_iff {x : EuclideanSpace ℝ (Fin 6)} : x ∈ BianchiVIII6 ↔
    hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ x 3 ≠ 0 ∧ x 4 ≠ 0 ∧ x 5 ≠ 0 ∧
      ¬((0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5) ∨ (x 3 < 0 ∧ x 4 < 0 ∧ x 5 < 0)) := Iff.rfl
theorem mem_bianchiIXPos6_iff {x : EuclideanSpace ℝ (Fin 6)} : x ∈ BianchiIXPos6 ↔
    hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 := Iff.rfl
theorem mem_bianchiIX6_iff {x : EuclideanSpace ℝ (Fin 6)} : x ∈ BianchiIX6 ↔
    hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
      ((0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5) ∨ (x 3 < 0 ∧ x 4 < 0 ∧ x 5 < 0)) := Iff.rfl
theorem mem_bianchiI6_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} : misnerToSix y ∈ BianchiI6 ↔
    y ∈ BianchiI5 := by simp [mem_bianchiI6_iff, mem_bianchiI5_iff, Matrix.cons_val]
theorem mem_bianchiIIPos6_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} :
    misnerToSix y ∈ BianchiIIPos6 ↔ y ∈ BianchiIIPos5 := by
  simp [mem_bianchiIIPos6_iff, mem_bianchiIIPos5_iff, Matrix.cons_val]
theorem mem_bianchiII6_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} : misnerToSix y ∈ BianchiII6 ↔
    y ∈ BianchiII5 := by simp [mem_bianchiII6_iff, mem_bianchiII5_iff, Matrix.cons_val]
theorem mem_bianchiVI0Six_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} :
    misnerToSix y ∈ BianchiVI0Six ↔ y ∈ BianchiVI0Five := by
  simp [mem_bianchiVI0Six_iff, mem_bianchiVI0Five_iff, Matrix.cons_val]
theorem mem_bianchiVII0Six_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} :
    misnerToSix y ∈ BianchiVII0Six ↔ y ∈ BianchiVII0Five := by
  simp [mem_bianchiVII0Six_iff, mem_bianchiVII0Five_iff, Matrix.cons_val]
theorem mem_bianchiVIII6_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} :
    misnerToSix y ∈ BianchiVIII6 ↔ y ∈ BianchiVIII5 := by
  simp [mem_bianchiVIII6_iff, mem_bianchiVIII5_iff, Matrix.cons_val]
theorem mem_bianchiIXPos6_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} :
    misnerToSix y ∈ BianchiIXPos6 ↔ y ∈ BianchiIXPos5 := by
  simp [mem_bianchiIXPos6_iff, mem_bianchiIXPos5_iff, Matrix.cons_val]
theorem mem_bianchiIX6_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} : misnerToSix y ∈ BianchiIX6 ↔
    y ∈ BianchiIX5 := by simp [mem_bianchiIX6_iff, mem_bianchiIX5_iff, Matrix.cons_val]
theorem bianchiIIPos5_subset_bianchiII5 : BianchiIIPos5 ⊆ BianchiII5 := fun _ hy ↦
  ⟨hy.1, by rcases hy.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp [h1, h2, h3, ne_of_gt]⟩
theorem bianchiVI0PosNeg1Five_subset_bianchiVI0Slot1Five :
    BianchiVI0PosNeg1Five ⊆ BianchiVI0Slot1Five :=
  fun _ hy ↦ ⟨hy.1, hy.2.1, mul_neg_of_pos_of_neg hy.2.2.1 hy.2.2.2⟩
theorem bianchiVI0Slot1Five_subset_bianchiVI0Five : BianchiVI0Slot1Five ⊆ BianchiVI0Five :=
  fun _ hy ↦ ⟨hy.1, Or.inl hy.2⟩
theorem bianchiVII0Pos1Five_subset_bianchiVII0Slot1Five :
    BianchiVII0Pos1Five ⊆ BianchiVII0Slot1Five :=
  fun _ hy ↦ ⟨hy.1, hy.2.1, mul_pos hy.2.2.1 hy.2.2.2⟩
theorem bianchiVII0Slot1Five_subset_bianchiVII0Five : BianchiVII0Slot1Five ⊆ BianchiVII0Five :=
  fun _ hy ↦ ⟨hy.1, Or.inl hy.2⟩
theorem bianchiVIIISlot1Five_subset_bianchiVIII5 : BianchiVIIISlot1Five ⊆ BianchiVIII5 := by
  intro y hy
  have hn12 : y 2 ≠ 0 ∧ y 3 ≠ 0 := mul_ne_zero_iff.mp hy.2.1.ne
  have hn23 : y 3 ≠ 0 ∧ y 4 ≠ 0 := mul_ne_zero_iff.mp hy.2.2.ne'
  refine ⟨hy.1, hn12.1, hn12.2, hn23.2, ?_⟩
  rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
  · linarith [mul_pos h1 h2, hy.2.1]
  · linarith [mul_pos_of_neg_of_neg h1 h2, hy.2.1]
theorem bianchiIXPos5_subset_bianchiIX5 : BianchiIXPos5 ⊆ BianchiIX5 :=
  fun _ hy ↦ ⟨hy.1, Or.inl hy.2⟩
theorem bianchiIIPos6_subset_bianchiII6 : BianchiIIPos6 ⊆ BianchiII6 := fun _ hx ↦
  ⟨hx.1, hx.2.1, by rcases hx.2.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp [h1, h2, h3, ne_of_gt]⟩
theorem bianchiIXPos6_subset_bianchiIX6 : BianchiIXPos6 ⊆ BianchiIX6 :=
  fun _ hx ↦ ⟨hx.1, hx.2.1, Or.inl hx.2.2⟩
end BianchiHierarchy
section SymmetryInvariance
theorem mem_bianchiI5_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ BianchiI5 ↔ y ∈ BianchiI5 := by simp [mem_bianchiI5_iff, Matrix.cons_val]
theorem mem_bianchiI5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ BianchiI5 ↔ y ∈ BianchiI5 := by
  simp [mem_bianchiI5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiI5_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ BianchiI5 ↔ y ∈ BianchiI5 := by simp [mem_bianchiI5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiI5_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ BianchiI5 ↔ y ∈ BianchiI5 := by
  simp [mem_bianchiI5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIIPos5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ BianchiIIPos5 ↔ y ∈ BianchiIIPos5 := by
  simp [mem_bianchiIIPos5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIIPos5_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ BianchiIIPos5 ↔ y ∈ BianchiIIPos5 := by
  simp [mem_bianchiIIPos5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIIPos5_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ BianchiIIPos5 ↔ y ∈ BianchiIIPos5 := by
  simp [mem_bianchiIIPos5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiII5_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ BianchiII5 ↔ y ∈ BianchiII5 := by simp [mem_bianchiII5_iff, Matrix.cons_val]
theorem mem_bianchiII5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ BianchiII5 ↔ y ∈ BianchiII5 := by
  simp [mem_bianchiII5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiII5_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ BianchiII5 ↔ y ∈ BianchiII5 := by simp [mem_bianchiII5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiII5_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ BianchiII5 ↔ y ∈ BianchiII5 := by
  simp [mem_bianchiII5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiVI0Five_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ BianchiVI0Five ↔ y ∈ BianchiVI0Five := by
  simp [mem_bianchiVI0Five_iff, Matrix.cons_val]
theorem mem_bianchiVI0Five_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ BianchiVI0Five ↔ y ∈ BianchiVI0Five := by
  simp [mem_bianchiVI0Five_iff, Matrix.cons_val, mul_comm]; tauto
theorem mem_bianchiVI0Five_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ BianchiVI0Five ↔ y ∈ BianchiVI0Five := by
  simp [mem_bianchiVI0Five_iff, Matrix.cons_val]; tauto
theorem mem_bianchiVI0Five_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ BianchiVI0Five ↔ y ∈ BianchiVI0Five := by
  simp [mem_bianchiVI0Five_iff, Matrix.cons_val]; tauto
theorem mem_bianchiVII0Five_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ BianchiVII0Five ↔ y ∈ BianchiVII0Five := by
  simp [mem_bianchiVII0Five_iff, Matrix.cons_val]
theorem mem_bianchiVII0Five_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ BianchiVII0Five ↔ y ∈ BianchiVII0Five := by
  simp [mem_bianchiVII0Five_iff, Matrix.cons_val, mul_comm]; tauto
theorem mem_bianchiVII0Five_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ BianchiVII0Five ↔ y ∈ BianchiVII0Five := by
  simp [mem_bianchiVII0Five_iff, Matrix.cons_val]; tauto
theorem mem_bianchiVII0Five_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ BianchiVII0Five ↔ y ∈ BianchiVII0Five := by
  simp [mem_bianchiVII0Five_iff, Matrix.cons_val]; tauto
theorem mem_bianchiVIII5_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ BianchiVIII5 ↔ y ∈ BianchiVIII5 := by
  simp only [mem_bianchiVIII5_iff, constraint5_negN5, negN5_apply, Matrix.cons_val,
    neg_ne_zero, neg_pos, neg_lt_zero]; tauto
theorem mem_bianchiVIII5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ BianchiVIII5 ↔ y ∈ BianchiVIII5 := by
  simp only [mem_bianchiVIII5_iff, constraint5_swap23Five, swap23Five_apply, Matrix.cons_val]
  tauto
theorem mem_bianchiVIII5_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ BianchiVIII5 ↔ y ∈ BianchiVIII5 := by
  simp only [mem_bianchiVIII5_iff, constraint5_cycle5, cycle5_apply, Matrix.cons_val]; tauto
theorem mem_bianchiVIII5_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ BianchiVIII5 ↔ y ∈ BianchiVIII5 := by
  simp only [mem_bianchiVIII5_iff, constraint5_cycle5_symm, cycle5_symm_apply, Matrix.cons_val]
  tauto
theorem mem_bianchiIXPos5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ BianchiIXPos5 ↔ y ∈ BianchiIXPos5 := by
  simp [mem_bianchiIXPos5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIXPos5_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ BianchiIXPos5 ↔ y ∈ BianchiIXPos5 := by
  simp [mem_bianchiIXPos5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIXPos5_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ BianchiIXPos5 ↔ y ∈ BianchiIXPos5 := by
  simp [mem_bianchiIXPos5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIX5_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ BianchiIX5 ↔ y ∈ BianchiIX5 := by simp [mem_bianchiIX5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIX5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ BianchiIX5 ↔ y ∈ BianchiIX5 := by
  simp [mem_bianchiIX5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIX5_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ BianchiIX5 ↔ y ∈ BianchiIX5 := by simp [mem_bianchiIX5_iff, Matrix.cons_val]; tauto
theorem mem_bianchiIX5_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ BianchiIX5 ↔ y ∈ BianchiIX5 := by
  simp [mem_bianchiIX5_iff, Matrix.cons_val]; tauto
end SymmetryInvariance
/-! ### 2. Flow Invariance of the Bianchi Hierarchy -/
section FlowInvariance
private theorem n_coords_pos_scale_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) :
    ∀ t ∈ I, (∃ r₁ > 0, γ t 2 = γ t₀ 2 * r₁) ∧
      (∃ r₂ > 0, γ t 3 = γ t₀ 3 * r₂) ∧ (∃ r₃ > 0, γ t 4 = γ t₀ 4 * r₃) := by
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).continuousWithinAt
  have hs := continuousOn_sigmaSq5_of_isODE5On hγ
  have hd1 := eq_mul_exp_of_hasDerivWithinAt (a := fun t ↦ -2 * (2 * v * sigmaSq5 (γ t) -
      2 * γ t 0)) hI ht₀
    (continuousOn_const.mul ((continuousOn_const.mul hs).sub (continuousOn_const.mul (hc 0))))
    fun t ht ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ t ht)) 2).congr_deriv (by
      simp [bianchi5VF_apply, Matrix.cons_val])
  have hd2 := eq_mul_exp_of_hasDerivWithinAt (a := fun t ↦ -2 * (2 * v * sigmaSq5 (γ t) +
      γ t 0 + Real.sqrt 3 * γ t 1)) hI ht₀
    (continuousOn_const.mul (((continuousOn_const.mul hs).add (hc 0)).add
      (continuousOn_const.mul (hc 1))))
    fun t ht ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ t ht)) 3).congr_deriv (by
      simp [bianchi5VF_apply, Matrix.cons_val])
  have hd3 := eq_mul_exp_of_hasDerivWithinAt (a := fun t ↦ -2 * (2 * v * sigmaSq5 (γ t) +
      γ t 0 - Real.sqrt 3 * γ t 1)) hI ht₀
    (continuousOn_const.mul (((continuousOn_const.mul hs).add (hc 0)).sub
      (continuousOn_const.mul (hc 1))))
    fun t ht ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ t ht)) 4).congr_deriv (by
      simp [bianchi5VF_apply, Matrix.cons_val])
  exact fun t ht ↦ ⟨⟨_, Real.exp_pos _, hd1 t ht⟩, ⟨_, Real.exp_pos _, hd2 t ht⟩,
    ⟨_, Real.exp_pos _, hd3 t ht⟩⟩
/-- Sign and zero equivalence of `N₁, N₂, N₃` along any 5D ODE solution on a convex interval. -/
theorem n_signs_iff_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) {t : ℝ} (ht : t ∈ I) :
    (γ t 2 = 0 ↔ γ t₀ 2 = 0) ∧ (0 < γ t 2 ↔ 0 < γ t₀ 2) ∧ (γ t 2 < 0 ↔ γ t₀ 2 < 0) ∧
    (γ t 3 = 0 ↔ γ t₀ 3 = 0) ∧ (0 < γ t 3 ↔ 0 < γ t₀ 3) ∧ (γ t 3 < 0 ↔ γ t₀ 3 < 0) ∧
    (γ t 4 = 0 ↔ γ t₀ 4 = 0) ∧ (0 < γ t 4 ↔ 0 < γ t₀ 4) ∧ (γ t 4 < 0 ↔ γ t₀ 4 < 0) := by
  obtain ⟨⟨r₁, hr₁, h1⟩, ⟨r₂, hr₂, h2⟩, ⟨r₃, hr₃, h3⟩⟩ :=
    n_coords_pos_scale_of_isODE5On hI ht₀ hγ t ht
  rw [h1, h2, h3]
  exact ⟨by simp [hr₁.ne'], mul_pos_iff_of_pos_right hr₁,
    by simp [mul_neg_iff, hr₁, not_lt.mpr hr₁.le],
    by simp [hr₂.ne'], mul_pos_iff_of_pos_right hr₂,
    by simp [mul_neg_iff, hr₂, not_lt.mpr hr₂.le],
    by simp [hr₃.ne'], mul_pos_iff_of_pos_right hr₃,
    by simp [mul_neg_iff, hr₃, not_lt.mpr hr₃.le]⟩
private theorem mul_pos_of_pos_scales {a b a₀ b₀ r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : a = a₀ * r) (hb : b = b₀ * s) (h : 0 < a₀ * b₀) : 0 < a * b := by
  rw [ha, hb, show a₀ * r * (b₀ * s) = a₀ * b₀ * (r * s) by ring]; exact mul_pos h (mul_pos hr hs)
private theorem mul_neg_of_pos_scales {a b a₀ b₀ r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : a = a₀ * r) (hb : b = b₀ * s) (h : a₀ * b₀ < 0) : a * b < 0 := by
  rw [ha, hb, show a₀ * r * (b₀ * s) = a₀ * b₀ * (r * s) by ring]
  exact mul_neg_of_neg_of_pos h (mul_pos hr hs)
/-- Flow invariance of individual `N_α` zeros and signs along 5D ODE solutions. -/
theorem n1_eq_zero_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 2 = 0) :
    ∀ t ∈ I, γ t 2 = 0 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).1.mpr h0
theorem n2_eq_zero_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 3 = 0) :
    ∀ t ∈ I, γ t 3 = 0 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.2.1.mpr h0
theorem n3_eq_zero_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 4 = 0) :
    ∀ t ∈ I, γ t 4 = 0 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.2.2.2.2.1.mpr h0
theorem n1_pos_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : 0 < γ t₀ 2) :
    ∀ t ∈ I, 0 < γ t 2 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.1.mpr h0
theorem n2_pos_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : 0 < γ t₀ 3) :
    ∀ t ∈ I, 0 < γ t 3 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.2.2.1.mpr h0
theorem n3_pos_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : 0 < γ t₀ 4) :
    ∀ t ∈ I, 0 < γ t 4 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.2.2.2.2.2.1.mpr h0
theorem n1_neg_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 2 < 0) :
    ∀ t ∈ I, γ t 2 < 0 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.1.mpr h0
theorem n2_neg_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 3 < 0) :
    ∀ t ∈ I, γ t 3 < 0 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.2.2.2.1.mpr h0
theorem n3_neg_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 4 < 0) :
    ∀ t ∈ I, γ t 4 < 0 := fun _ ht ↦ (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.2.2.2.2.2.2.mpr h0
theorem n1_ne_zero_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 2 ≠ 0) :
    ∀ t ∈ I, γ t 2 ≠ 0 := fun _ ht ↦ mt (n_signs_iff_of_isODE5On hI ht₀ hγ ht).1.mp h0
theorem n2_ne_zero_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 3 ≠ 0) :
    ∀ t ∈ I, γ t 3 ≠ 0 := fun _ ht ↦ mt (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.2.1.mp h0
theorem n3_ne_zero_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I) (h0 : γ t₀ 4 ≠ 0) :
    ∀ t ∈ I, γ t 4 ≠ 0 := fun _ ht ↦ mt (n_signs_iff_of_isODE5On hI ht₀ hγ ht).2.2.2.2.2.2.1.mp h0

/-- Flow invariance of `BianchiI5` along 5D solutions on a convex interval. -/
theorem mem_bianchiI5_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiI5) : ∀ t ∈ I, γ t ∈ BianchiI5 := fun t ht ↦
  let hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  ⟨(hγ t ht).2, hs.1.mpr hm.2.1, hs.2.2.2.1.mpr hm.2.2.1, hs.2.2.2.2.2.2.1.mpr hm.2.2.2⟩
/-- Flow invariance of `BianchiIIPos5` along 5D solutions on a convex interval. -/
theorem mem_bianchiIIPos5_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiIIPos5) : ∀ t ∈ I, γ t ∈ BianchiIIPos5 := fun t ht ↦ by
  have hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  refine ⟨(hγ t ht).2, ?_⟩
  rcases hm.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hs.2.1.mpr h1, hs.2.2.2.1.mpr h2, hs.2.2.2.2.2.2.1.mpr h3⟩
  · exact Or.inr (Or.inl ⟨hs.1.mpr h1, hs.2.2.2.2.1.mpr h2, hs.2.2.2.2.2.2.1.mpr h3⟩)
  · exact Or.inr (Or.inr ⟨hs.1.mpr h1, hs.2.2.2.1.mpr h2, hs.2.2.2.2.2.2.2.1.mpr h3⟩)
/-- Flow invariance of `BianchiII5` along 5D solutions on a convex interval. -/
theorem mem_bianchiII5_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiII5) : ∀ t ∈ I, γ t ∈ BianchiII5 := fun t ht ↦ by
  have hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  refine ⟨(hγ t ht).2, ?_⟩
  rcases hm.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨mt hs.1.mp h1, hs.2.2.2.1.mpr h2, hs.2.2.2.2.2.2.1.mpr h3⟩
  · exact Or.inr (Or.inl ⟨hs.1.mpr h1, mt hs.2.2.2.1.mp h2, hs.2.2.2.2.2.2.1.mpr h3⟩)
  · exact Or.inr (Or.inr ⟨hs.1.mpr h1, hs.2.2.2.1.mpr h2, mt hs.2.2.2.2.2.2.1.mp h3⟩)
/-- Flow invariance of `BianchiVI0PosNeg1Five` along 5D solutions on a convex interval. -/
theorem mem_bianchiVI0PosNeg1Five_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiVI0PosNeg1Five) : ∀ t ∈ I, γ t ∈ BianchiVI0PosNeg1Five := fun t ht ↦
  let hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  ⟨(hγ t ht).2, hs.1.mpr hm.2.1, hs.2.2.2.2.1.mpr hm.2.2.1, hs.2.2.2.2.2.2.2.2.mpr hm.2.2.2⟩
/-- Flow invariance of `BianchiVI0Slot1Five` along 5D solutions on a convex interval. -/
theorem mem_bianchiVI0Slot1Five_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiVI0Slot1Five) : ∀ t ∈ I, γ t ∈ BianchiVI0Slot1Five := fun t ht ↦ by
  obtain ⟨_, ⟨r₂, hr₂, h2⟩, ⟨r₃, hr₃, h3⟩⟩ :=
    n_coords_pos_scale_of_isODE5On hI ht₀ hγ.isODE5On t ht
  exact ⟨(hγ t ht).2, (n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht).1.mpr hm.2.1,
    mul_neg_of_pos_scales hr₂ hr₃ h2 h3 hm.2.2⟩
/-- Flow invariance of `BianchiVI0Five` along 5D solutions on a convex interval. -/
theorem mem_bianchiVI0Five_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiVI0Five) : ∀ t ∈ I, γ t ∈ BianchiVI0Five := fun t ht ↦ by
  obtain ⟨⟨r₁, hr₁, h1⟩, ⟨r₂, hr₂, h2⟩, ⟨r₃, hr₃, h3⟩⟩ :=
    n_coords_pos_scale_of_isODE5On hI ht₀ hγ.isODE5On t ht
  have hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  refine ⟨(hγ t ht).2, ?_⟩
  rcases hm.2 with ⟨hz, hp⟩ | ⟨hz, hp⟩ | ⟨hz, hp⟩
  · exact Or.inl ⟨hs.1.mpr hz, mul_neg_of_pos_scales hr₂ hr₃ h2 h3 hp⟩
  · exact Or.inr (Or.inl ⟨hs.2.2.2.1.mpr hz, mul_neg_of_pos_scales hr₃ hr₁ h3 h1 hp⟩)
  · exact Or.inr (Or.inr ⟨hs.2.2.2.2.2.2.1.mpr hz, mul_neg_of_pos_scales hr₁ hr₂ h1 h2 hp⟩)
/-- Flow invariance of `BianchiVII0Pos1Five` along 5D solutions on a convex interval. -/
theorem mem_bianchiVII0Pos1Five_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiVII0Pos1Five) : ∀ t ∈ I, γ t ∈ BianchiVII0Pos1Five := fun t ht ↦
  let hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  ⟨(hγ t ht).2, hs.1.mpr hm.2.1, hs.2.2.2.2.1.mpr hm.2.2.1, hs.2.2.2.2.2.2.2.1.mpr hm.2.2.2⟩
/-- Flow invariance of `BianchiVII0Slot1Five` along 5D solutions on a convex interval. -/
theorem mem_bianchiVII0Slot1Five_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiVII0Slot1Five) : ∀ t ∈ I, γ t ∈ BianchiVII0Slot1Five := fun t ht ↦ by
  obtain ⟨_, ⟨r₂, hr₂, h2⟩, ⟨r₃, hr₃, h3⟩⟩ :=
    n_coords_pos_scale_of_isODE5On hI ht₀ hγ.isODE5On t ht
  exact ⟨(hγ t ht).2, (n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht).1.mpr hm.2.1,
    mul_pos_of_pos_scales hr₂ hr₃ h2 h3 hm.2.2⟩
/-- Flow invariance of `BianchiVII0Five` along 5D solutions on a convex interval. -/
theorem mem_bianchiVII0Five_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiVII0Five) : ∀ t ∈ I, γ t ∈ BianchiVII0Five := fun t ht ↦ by
  obtain ⟨⟨r₁, hr₁, h1⟩, ⟨r₂, hr₂, h2⟩, ⟨r₃, hr₃, h3⟩⟩ :=
    n_coords_pos_scale_of_isODE5On hI ht₀ hγ.isODE5On t ht
  have hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  refine ⟨(hγ t ht).2, ?_⟩
  rcases hm.2 with ⟨hz, hp⟩ | ⟨hz, hp⟩ | ⟨hz, hp⟩
  · exact Or.inl ⟨hs.1.mpr hz, mul_pos_of_pos_scales hr₂ hr₃ h2 h3 hp⟩
  · exact Or.inr (Or.inl ⟨hs.2.2.2.1.mpr hz, mul_pos_of_pos_scales hr₃ hr₁ h3 h1 hp⟩)
  · exact Or.inr (Or.inr ⟨hs.2.2.2.2.2.2.1.mpr hz, mul_pos_of_pos_scales hr₁ hr₂ h1 h2 hp⟩)
/-- Flow invariance of `BianchiVIIISlot1Five` along 5D solutions on a convex interval. -/
theorem mem_bianchiVIIISlot1Five_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiVIIISlot1Five) : ∀ t ∈ I, γ t ∈ BianchiVIIISlot1Five := fun t ht ↦ by
  obtain ⟨⟨r₁, hr₁, h1⟩, ⟨r₂, hr₂, h2⟩, ⟨r₃, hr₃, h3⟩⟩ :=
    n_coords_pos_scale_of_isODE5On hI ht₀ hγ.isODE5On t ht
  exact ⟨(hγ t ht).2, mul_neg_of_pos_scales hr₁ hr₂ h1 h2 hm.2.1,
    mul_pos_of_pos_scales hr₂ hr₃ h2 h3 hm.2.2⟩
/-- Flow invariance of `BianchiVIII5` along 5D solutions on a convex interval. -/
theorem mem_bianchiVIII5_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiVIII5) : ∀ t ∈ I, γ t ∈ BianchiVIII5 := fun t ht ↦ by
  have hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  refine ⟨(hγ t ht).2, mt hs.1.mp hm.2.1, mt hs.2.2.2.1.mp hm.2.2.1,
    mt hs.2.2.2.2.2.2.1.mp hm.2.2.2.1, fun hsame ↦ hm.2.2.2.2 ?_⟩
  rcases hsame with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hs.2.1.mp h1, hs.2.2.2.2.1.mp h2, hs.2.2.2.2.2.2.2.1.mp h3⟩
  · exact Or.inr ⟨hs.2.2.1.mp h1, hs.2.2.2.2.2.1.mp h2, hs.2.2.2.2.2.2.2.2.mp h3⟩
/-- Flow invariance of `BianchiIXPos5` along 5D solutions on a convex interval. -/
theorem mem_bianchiIXPos5_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiIXPos5) : ∀ t ∈ I, γ t ∈ BianchiIXPos5 := fun t ht ↦
  let hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  ⟨(hγ t ht).2, hs.2.1.mpr hm.2.1, hs.2.2.2.2.1.mpr hm.2.2.1,
    hs.2.2.2.2.2.2.2.1.mpr hm.2.2.2⟩
/-- Flow invariance of `BianchiIX5` along 5D solutions on a convex interval. -/
theorem mem_bianchiIX5_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ BianchiIX5) : ∀ t ∈ I, γ t ∈ BianchiIX5 := fun t ht ↦ by
  have hs := n_signs_iff_of_isODE5On hI ht₀ hγ.isODE5On ht
  refine ⟨(hγ t ht).2, ?_⟩
  rcases hm.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hs.2.1.mpr h1, hs.2.2.2.2.1.mpr h2, hs.2.2.2.2.2.2.2.1.mpr h3⟩
  · exact Or.inr ⟨hs.2.2.1.mpr h1, hs.2.2.2.2.2.1.mpr h2, hs.2.2.2.2.2.2.2.2.mpr h3⟩

private theorem mem_six_of_isSolution6On
    {S5 : Set (EuclideanSpace ℝ (Fin 5))} {S6 : Set (EuclideanSpace ℝ (Fin 6))}
    (hbij : ∀ y, misnerToSix y ∈ S6 ↔ y ∈ S5)
    (hinv5 : ∀ {v : ℝ} {γ5 : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}, Convex ℝ I →
      ∀ {t₀ : ℝ}, t₀ ∈ I → IsSolution5On v γ5 I → γ5 t₀ ∈ S5 → ∀ t ∈ I, γ5 t ∈ S5)
    {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I) (hm : γ t₀ ∈ S6) : ∀ t ∈ I, γ t ∈ S6 := by
  have h5 := isSolution5On_comp_sixToMisner_of_isSolution6On hγ
  have hm5 : (sixToMisner ∘ γ) t₀ ∈ S5 := by
    rwa [← hbij, Function.comp_apply, misnerToSix_sixToMisner (hγ t₀ ht₀).2.2]
  intro t ht
  have hmem := hinv5 hI ht₀ h5 hm5 t ht
  rwa [← hbij, Function.comp_apply, misnerToSix_sixToMisner (hγ t ht).2.2] at hmem
theorem mem_bianchiI6_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I) (hm : γ t₀ ∈ BianchiI6) :
    ∀ t ∈ I, γ t ∈ BianchiI6 := mem_six_of_isSolution6On (fun _ ↦ mem_bianchiI6_misnerToSix_iff)
  mem_bianchiI5_of_isSolution5On hI ht₀ hγ hm
theorem mem_bianchiIIPos6_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I)
    (hm : γ t₀ ∈ BianchiIIPos6) : ∀ t ∈ I, γ t ∈ BianchiIIPos6 :=
  mem_six_of_isSolution6On (fun _ ↦ mem_bianchiIIPos6_misnerToSix_iff)
    mem_bianchiIIPos5_of_isSolution5On hI ht₀ hγ hm
theorem mem_bianchiII6_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I)
    (hm : γ t₀ ∈ BianchiII6) : ∀ t ∈ I, γ t ∈ BianchiII6 :=
  mem_six_of_isSolution6On (fun _ ↦ mem_bianchiII6_misnerToSix_iff)
    mem_bianchiII5_of_isSolution5On hI ht₀ hγ hm
theorem mem_bianchiVI0Six_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I)
    (hm : γ t₀ ∈ BianchiVI0Six) : ∀ t ∈ I, γ t ∈ BianchiVI0Six :=
  mem_six_of_isSolution6On (fun _ ↦ mem_bianchiVI0Six_misnerToSix_iff)
    mem_bianchiVI0Five_of_isSolution5On hI ht₀ hγ hm
theorem mem_bianchiVII0Six_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I)
    (hm : γ t₀ ∈ BianchiVII0Six) : ∀ t ∈ I, γ t ∈ BianchiVII0Six :=
  mem_six_of_isSolution6On (fun _ ↦ mem_bianchiVII0Six_misnerToSix_iff)
    mem_bianchiVII0Five_of_isSolution5On hI ht₀ hγ hm
theorem mem_bianchiVIII6_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I)
    (hm : γ t₀ ∈ BianchiVIII6) : ∀ t ∈ I, γ t ∈ BianchiVIII6 :=
  mem_six_of_isSolution6On (fun _ ↦ mem_bianchiVIII6_misnerToSix_iff)
    mem_bianchiVIII5_of_isSolution5On hI ht₀ hγ hm
theorem mem_bianchiIXPos6_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I)
    (hm : γ t₀ ∈ BianchiIXPos6) : ∀ t ∈ I, γ t ∈ BianchiIXPos6 :=
  mem_six_of_isSolution6On (fun _ ↦ mem_bianchiIXPos6_misnerToSix_iff)
    mem_bianchiIXPos5_of_isSolution5On hI ht₀ hγ hm
theorem mem_bianchiIX6_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I)
    (hm : γ t₀ ∈ BianchiIX6) : ∀ t ∈ I, γ t ∈ BianchiIX6 :=
  mem_six_of_isSolution6On (fun _ ↦ mem_bianchiIX6_misnerToSix_iff)
    mem_bianchiIX5_of_isSolution5On hI ht₀ hγ hm
end FlowInvariance
/-! ### 3. Special Equilibria, Kasner Arcs, and LRS Sets -/
section SpecialSets
/-- Kasner circle `K^○ := {(Σ₊, Σ₋, 0, 0, 0) | Σ₊² + Σ₋² = 1}`. -/
def kasnerCircle5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 0 ^ 2 + y 1 ^ 2 = 1}
theorem mem_kasnerCircle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerCircle5 ↔ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 0 ^ 2 + y 1 ^ 2 = 1 := Iff.rfl
/-- The Kasner circle `K^○` coincides with `BianchiI5`. -/
theorem kasnerCircle5_eq_bianchiI5 : kasnerCircle5 = BianchiI5 := by
  ext y
  simp only [mem_kasnerCircle5_iff, mem_bianchiI5_iff, constraint5_def, sigmaSq5_def, omegaK5_def]
  constructor
  · rintro ⟨h2, h3, h4, hsig⟩; exact ⟨by rw [h2, h3, h4, hsig]; ring, h2, h3, h4⟩
  · rintro ⟨hcon, h2, h3, h4⟩; rw [h2, h3, h4] at hcon; exact ⟨h2, h3, h4, by linarith⟩
/-- Every point on the Kasner circle `K^○` is an equilibrium of `bianchi5VF v`. -/
theorem bianchi5VF_eq_zero_of_mem_kasnerCircle5 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ kasnerCircle5) : bianchi5VF v y = 0 := by
  rcases (mem_kasnerCircle5_iff.mp hy) with ⟨h2, h3, h4, hsig⟩
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, shearForcePlus5_def,
      shearForceMinus5_def, h2, h3, h4, hsig]

theorem mem_kasnerCircle5_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ kasnerCircle5 ↔ y ∈ kasnerCircle5 := by simp [mem_kasnerCircle5_iff, Matrix.cons_val]
theorem mem_kasnerCircle5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ kasnerCircle5 ↔ y ∈ kasnerCircle5 := by
  simp [mem_kasnerCircle5_iff, Matrix.cons_val]; tauto
theorem mem_kasnerCircle5_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ kasnerCircle5 ↔ y ∈ kasnerCircle5 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [mem_kasnerCircle5_iff, cycle5_apply, Matrix.cons_val]
  have hid : (-y 0 / 2 - Real.sqrt 3 * y 1 / 2) ^ 2 +
      (Real.sqrt 3 * y 0 / 2 - y 1 / 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    ring_nf; rw [hsq3]; ring
  rw [hid]; tauto
theorem mem_kasnerCircle5_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ kasnerCircle5 ↔ y ∈ kasnerCircle5 := by
  conv_rhs => rw [← cycle5.apply_symm_apply y, mem_kasnerCircle5_cycle5_iff]
/-- Taub point `T₁ = (-1, 0, 0, 0, 0)`. -/
noncomputable def taubPoint1 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1, 0, 0, 0, 0]
/-- Taub point `T₂ = (1 / 2, √3 / 2, 0, 0, 0)`. -/
noncomputable def taubPoint2 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2, 0, 0, 0]
/-- Taub point `T₃ = (1 / 2, -√3 / 2, 0, 0, 0)`. -/
noncomputable def taubPoint3 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2, 0, 0, 0]
/-- Midpoint `Q₁ = -T₁ = (1, 0, 0, 0, 0)` of `A₁`. -/
noncomputable def kasnerQ1 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 0, 0, 0, 0]
/-- Midpoint `Q₂ = -T₂ = (-1 / 2, -√3 / 2, 0, 0, 0)` of `A₂`. -/
noncomputable def kasnerQ2 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2, 0, 0, 0]
/-- Midpoint `Q₃ = -T₃ = (-1 / 2, √3 / 2, 0, 0, 0)` of `A₃`. -/
noncomputable def kasnerQ3 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2, 0, 0, 0]
@[simp, grind =] theorem taubPoint1_apply (i : Fin 5) : taubPoint1 i = ![-1, 0, 0, 0, 0] i := rfl
@[simp, grind =] theorem taubPoint2_apply (i : Fin 5) :
    taubPoint2 i = ![1 / 2, Real.sqrt 3 / 2, 0, 0, 0] i := rfl
@[simp, grind =] theorem taubPoint3_apply (i : Fin 5) :
    taubPoint3 i = ![1 / 2, -Real.sqrt 3 / 2, 0, 0, 0] i := rfl
@[simp, grind =] theorem kasnerQ1_apply (i : Fin 5) : kasnerQ1 i = ![1, 0, 0, 0, 0] i := rfl
@[simp, grind =] theorem kasnerQ2_apply (i : Fin 5) :
    kasnerQ2 i = ![-1 / 2, -Real.sqrt 3 / 2, 0, 0, 0] i := rfl
@[simp, grind =] theorem kasnerQ3_apply (i : Fin 5) :
    kasnerQ3 i = ![-1 / 2, Real.sqrt 3 / 2, 0, 0, 0] i := rfl
theorem taubPoint1_mem_kasnerCircle5 : taubPoint1 ∈ kasnerCircle5 := ⟨rfl, rfl, rfl, by norm_num⟩
theorem taubPoint2_mem_kasnerCircle5 : taubPoint2 ∈ kasnerCircle5 :=
  ⟨rfl, rfl, rfl, by simp [div_pow, Real.sq_sqrt]; norm_num⟩
theorem taubPoint3_mem_kasnerCircle5 : taubPoint3 ∈ kasnerCircle5 :=
  ⟨rfl, rfl, rfl, by simp [div_pow, Real.sq_sqrt]; norm_num⟩
theorem kasnerQ1_eq_neg_taubPoint1 : kasnerQ1 = -taubPoint1 :=
  euclidean_fin5_ext (by simp) (by simp) (by simp) (by simp) (by simp)
theorem kasnerQ2_eq_neg_taubPoint2 : kasnerQ2 = -taubPoint2 :=
  euclidean_fin5_ext (by simp; ring) (by simp; ring) (by simp) (by simp) (by simp)
theorem kasnerQ3_eq_neg_taubPoint3 : kasnerQ3 = -taubPoint3 :=
  euclidean_fin5_ext (by simp; ring) (by simp; ring) (by simp) (by simp) (by simp)
theorem kasnerQ1_mem_kasnerCircle5 : kasnerQ1 ∈ kasnerCircle5 := ⟨rfl, rfl, rfl, by norm_num⟩
theorem kasnerQ2_mem_kasnerCircle5 : kasnerQ2 ∈ kasnerCircle5 :=
  ⟨rfl, rfl, rfl, by simp [div_pow, Real.sq_sqrt]; norm_num⟩
theorem kasnerQ3_mem_kasnerCircle5 : kasnerQ3 ∈ kasnerCircle5 :=
  ⟨rfl, rfl, rfl, by simp [div_pow, Real.sq_sqrt]; norm_num⟩
/-- Closed unstable Kasner arc `A₁` for `N₁`. -/
def kasnerArc1 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) := {y ∈ kasnerCircle5 | v ≤ y 0}
/-- Closed unstable Kasner arc `A₂` for `N₂`. -/
def kasnerArc2 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y ∈ kasnerCircle5 | v ≤ -(y 0 + Real.sqrt 3 * y 1) / 2}
/-- Closed unstable Kasner arc `A₃` for `N₃`. -/
def kasnerArc3 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y ∈ kasnerCircle5 | v ≤ (-y 0 + Real.sqrt 3 * y 1) / 2}
/-- Open unstable Kasner arc `int(A₁)` for `N₁`. -/
def kasnerArcInt1 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) := {y ∈ kasnerCircle5 | v < y 0}
/-- Open unstable Kasner arc `int(A₂)` for `N₂`. -/
def kasnerArcInt2 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y ∈ kasnerCircle5 | v < -(y 0 + Real.sqrt 3 * y 1) / 2}
/-- Open unstable Kasner arc `int(A₃)` for `N₃`. -/
def kasnerArcInt3 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y ∈ kasnerCircle5 | v < (-y 0 + Real.sqrt 3 * y 1) / 2}
/-- Stable Kasner subset `S := K^○ \ (int(A₁) ∪ int(A₂) ∪ int(A₃))`. -/
def kasnerStableSet5 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  kasnerCircle5 \ (kasnerArcInt1 v ∪ kasnerArcInt2 v ∪ kasnerArcInt3 v)
/-- Stable Kasner subset `S_{VI₀, VII₀} := K^○ \ (int(A₂) ∪ int(A₃))`. -/
def kasnerStableSetVIVII5 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  kasnerCircle5 \ (kasnerArcInt2 v ∪ kasnerArcInt3 v)
theorem mem_kasnerArc1_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerArc1 v ↔ y ∈ kasnerCircle5 ∧ v ≤ y 0 := Iff.rfl
theorem mem_kasnerArc2_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerArc2 v ↔ y ∈ kasnerCircle5 ∧ v ≤ -(y 0 + Real.sqrt 3 * y 1) / 2 := Iff.rfl
theorem mem_kasnerArc3_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerArc3 v ↔ y ∈ kasnerCircle5 ∧ v ≤ (-y 0 + Real.sqrt 3 * y 1) / 2 := Iff.rfl
theorem mem_kasnerArcInt1_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerArcInt1 v ↔ y ∈ kasnerCircle5 ∧ v < y 0 := Iff.rfl
theorem mem_kasnerArcInt2_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerArcInt2 v ↔ y ∈ kasnerCircle5 ∧ v < -(y 0 + Real.sqrt 3 * y 1) / 2 := Iff.rfl
theorem mem_kasnerArcInt3_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerArcInt3 v ↔ y ∈ kasnerCircle5 ∧ v < (-y 0 + Real.sqrt 3 * y 1) / 2 := Iff.rfl
theorem mem_kasnerStableSet5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerStableSet5 v ↔ y ∈ kasnerCircle5 ∧
      y 0 ≤ v ∧ -(y 0 + Real.sqrt 3 * y 1) / 2 ≤ v ∧ (-y 0 + Real.sqrt 3 * y 1) / 2 ≤ v := by
  simp only [kasnerStableSet5, Set.mem_sdiff, mem_union, mem_kasnerArcInt1_iff,
    mem_kasnerArcInt2_iff, mem_kasnerArcInt3_iff]
  constructor
  · rintro ⟨hy, hnot⟩
    refine ⟨hy, le_of_not_gt fun h ↦ hnot (Or.inl (Or.inl ⟨hy, h⟩)),
      le_of_not_gt fun h ↦ hnot (Or.inl (Or.inr ⟨hy, h⟩)),
      le_of_not_gt fun h ↦ hnot (Or.inr ⟨hy, h⟩)⟩
  · rintro ⟨hy, h1, h2, h3⟩
    exact ⟨hy, by rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> linarith⟩
theorem mem_kasnerStableSetVIVII5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ kasnerStableSetVIVII5 v ↔ y ∈ kasnerCircle5 ∧
      -(y 0 + Real.sqrt 3 * y 1) / 2 ≤ v ∧ (-y 0 + Real.sqrt 3 * y 1) / 2 ≤ v := by
  simp only [kasnerStableSetVIVII5, Set.mem_sdiff, mem_union, mem_kasnerArcInt2_iff,
    mem_kasnerArcInt3_iff]
  constructor
  · rintro ⟨hy, hnot⟩
    exact ⟨hy, le_of_not_gt fun h ↦ hnot (Or.inl ⟨hy, h⟩),
      le_of_not_gt fun h ↦ hnot (Or.inr ⟨hy, h⟩)⟩
  · rintro ⟨hy, h2, h3⟩; exact ⟨hy, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith⟩
theorem kasnerArcInt1_subset_kasnerArc1 (v : ℝ) : kasnerArcInt1 v ⊆ kasnerArc1 v :=
  fun _ hy ↦ ⟨hy.1, hy.2.le⟩
theorem kasnerArcInt2_subset_kasnerArc2 (v : ℝ) : kasnerArcInt2 v ⊆ kasnerArc2 v :=
  fun _ hy ↦ ⟨hy.1, hy.2.le⟩
theorem kasnerArcInt3_subset_kasnerArc3 (v : ℝ) : kasnerArcInt3 v ⊆ kasnerArc3 v :=
  fun _ hy ↦ ⟨hy.1, hy.2.le⟩
theorem kasnerArc1_subset_kasnerCircle5 (v : ℝ) : kasnerArc1 v ⊆ kasnerCircle5 := fun _ hy ↦ hy.1
theorem kasnerArc2_subset_kasnerCircle5 (v : ℝ) : kasnerArc2 v ⊆ kasnerCircle5 := fun _ hy ↦ hy.1
theorem kasnerArc3_subset_kasnerCircle5 (v : ℝ) : kasnerArc3 v ⊆ kasnerCircle5 := fun _ hy ↦ hy.1
theorem kasnerStableSet5_subset_kasnerCircle5 (v : ℝ) :
    kasnerStableSet5 v ⊆ kasnerCircle5 := fun _ hy ↦ hy.1
theorem kasnerStableSetVIVII5_subset_kasnerCircle5 (v : ℝ) :
    kasnerStableSetVIVII5 v ⊆ kasnerCircle5 := fun _ hy ↦ hy.1
theorem kasnerStableSet5_subset_kasnerStableSetVIVII5 (v : ℝ) :
    kasnerStableSet5 v ⊆ kasnerStableSetVIVII5 v := fun _ hy ↦
  let h := mem_kasnerStableSet5_iff.mp hy
  mem_kasnerStableSetVIVII5_iff.mpr ⟨h.1, h.2.2.1, h.2.2.2⟩
theorem mem_kasnerStableSet5_negN5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ kasnerStableSet5 v ↔ y ∈ kasnerStableSet5 v := by
  simp [mem_kasnerStableSet5_iff, mem_kasnerCircle5_negN5_iff]
theorem mem_kasnerStableSet5_swap23Five_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ kasnerStableSet5 v ↔ y ∈ kasnerStableSet5 v := by
  simp only [mem_kasnerStableSet5_iff, mem_kasnerCircle5_swap23Five_iff, swap23Five_apply,
    Matrix.cons_val]
  constructor <;> rintro ⟨hc, h1, h2, h3⟩ <;> exact ⟨hc, h1, by linarith, by linarith⟩
theorem mem_kasnerStableSet5_cycle5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5 y ∈ kasnerStableSet5 v ↔ y ∈ kasnerStableSet5 v := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [mem_kasnerStableSet5_iff, mem_kasnerCircle5_cycle5_iff, cycle5_apply,
    Matrix.cons_val]
  have h1 : (-y 0 / 2 - Real.sqrt 3 * y 1 / 2) = -(y 0 + Real.sqrt 3 * y 1) / 2 := by ring
  have h2 : -((-y 0 / 2 - Real.sqrt 3 * y 1 / 2) +
      Real.sqrt 3 * (Real.sqrt 3 * y 0 / 2 - y 1 / 2)) / 2 =
      (-y 0 + Real.sqrt 3 * y 1) / 2 := by ring_nf; rw [hsq3]; ring
  have h3 : (-(-y 0 / 2 - Real.sqrt 3 * y 1 / 2) +
      Real.sqrt 3 * (Real.sqrt 3 * y 0 / 2 - y 1 / 2)) / 2 = y 0 := by
    ring_nf; rw [hsq3]; ring
  constructor <;> rintro ⟨hc, a, b, c⟩ <;> exact ⟨hc, by linarith, by linarith, by linarith⟩
theorem mem_kasnerStableSet5_cycle5_symm_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    cycle5.symm y ∈ kasnerStableSet5 v ↔ y ∈ kasnerStableSet5 v := by
  conv_rhs => rw [← cycle5.apply_symm_apply y, mem_kasnerStableSet5_cycle5_iff]
/-- Fixed point `p_{VI₀}` in Bianchi type `VI₀` for `v > 1 / 2`. -/
noncomputable def pVI05 (v : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    -1 / (2 * v), 0, 0, Real.sqrt (4 * v ^ 2 - 1) / (4 * v), -Real.sqrt (4 * v ^ 2 - 1) / (4 * v)
  ]
@[simp, grind =] theorem pVI05_apply (v : ℝ) (i : Fin 5) :
    pVI05 v i = ![-1 / (2 * v), 0, 0, Real.sqrt (4 * v ^ 2 - 1) / (4 * v),
      -Real.sqrt (4 * v ^ 2 - 1) / (4 * v)] i := rfl
/-- For `v > 1 / 2`, `p_{VI₀}` lies in `BianchiVI0PosNeg1Five`. -/
theorem pVI05_mem_bianchiVI0PosNeg1Five {v : ℝ} (hv : 1 / 2 < v) :
    pVI05 v ∈ BianchiVI0PosNeg1Five := by
  have hvpos : 0 < v := by linarith
  have hdisc : 0 < 4 * v ^ 2 - 1 := by nlinarith
  refine mem_bianchiVI0PosNeg1Five_iff.mpr ⟨?_, rfl,
    div_pos (Real.sqrt_pos.mpr hdisc) (by linarith),
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr hdisc)) (by linarith)⟩
  simp only [constraint5_def, sigmaSq5_def, omegaK5_def, pVI05_apply, Matrix.cons_val,
    div_pow, mul_pow, neg_pow_two]
  field_simp [hvpos.ne']; rw [Real.sq_sqrt (by nlinarith)]; ring
/-- For `v > 1 / 2`, `p_{VI₀}` is an equilibrium of `bianchi5VF v`. -/
theorem bianchi5VF_pVI05 {v : ℝ} (hv : 1 / 2 < v) : bianchi5VF v (pVI05 v) = 0 := by
  have hvpos : 0 < v := by linarith
  have hzero : 2 * v * sigmaSq5 (pVI05 v) + pVI05 v 0 = 0 := by
    simp [sigmaSq5_def, pVI05_apply]; field_simp [hvpos.ne']; ring
  refine euclidean_fin5_ext ?_ ?_ ?_ ?_ ?_
  · simp only [bianchi5VF_apply, pVI05_apply, Matrix.cons_val, PiLp.zero_apply, sigmaSq5_def,
      shearForcePlus5_def, div_pow, mul_pow, neg_pow_two, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    field_simp [hvpos.ne']; rw [Real.sq_sqrt (by nlinarith)]; ring
  · simp only [bianchi5VF_apply, pVI05_apply, Matrix.cons_val, PiLp.zero_apply,
      shearForceMinus5_def]; ring
  · simp [bianchi5VF_apply, Matrix.cons_val]
  · simp only [bianchi5VF_apply, PiLp.zero_apply, Matrix.cons_val,
      show pVI05 v 1 = 0 from rfl, mul_zero, add_zero, hzero]; ring
  · simp only [bianchi5VF_apply, PiLp.zero_apply, Matrix.cons_val,
      show pVI05 v 1 = 0 from rfl, mul_zero, sub_zero, hzero]; ring
/-- Boundary period-2 heteroclinic cycle on `Σ₊ = -1 / (2v)` with `N₁ = 0` and `N₂ N₃ = 0`. -/
def period2Cycle5 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 0 = -1 / (2 * v) ∧ y 2 = 0 ∧ y 3 * y 4 = 0}
/-- `VI₀`-closure period-2 heteroclinic cycle with `N₂ ≥ 0` and `N₃ ≤ 0`. -/
def period2CycleVI05 (v : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 0 = -1 / (2 * v) ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ y 4 ≤ 0 ∧ y 3 * y 4 = 0}
theorem mem_period2Cycle5_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ period2Cycle5 v ↔ constraint5 y = 0 ∧ y 0 = -1 / (2 * v) ∧ y 2 = 0 ∧ y 3 * y 4 = 0 :=
  Iff.rfl
theorem mem_period2CycleVI05_iff {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ period2CycleVI05 v ↔
      constraint5 y = 0 ∧ y 0 = -1 / (2 * v) ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ y 4 ≤ 0 ∧ y 3 * y 4 = 0 :=
  Iff.rfl
theorem period2CycleVI05_subset_period2Cycle5 (v : ℝ) :
    period2CycleVI05 v ⊆ period2Cycle5 v := fun _ hy ↦ ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.2.2⟩
/-- Type `VII₀` locally rotationally symmetric boundary set `LRS⁺`. -/
def LRSPlus5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = y 4 ∧ y 3 ≠ 0}
/-- Type `VII₀` locally rotationally symmetric boundary set `LRS⁻`. -/
def LRSMinus5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | y 0 = -1 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = y 4 ∧ y 3 ≠ 0}
/-- Locally rotationally symmetric set `LRS₁`. -/
def LRS1Set5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 1 = 0 ∧ 0 < y 2 ∧ y 3 = y 4 ∧ 0 < y 3}
/-- 5D LRS predicate: `y ∈ LRS_α` for some `α ∈ {1, 2, 3}`. -/
def IsLRS5 (y : EuclideanSpace ℝ (Fin 5)) : Prop :=
  y ∈ LRS1Set5 ∨ cycle5 y ∈ LRS1Set5 ∨ cycle5.symm y ∈ LRS1Set5
/-- 6D LRS predicate: `x ∈ LRS_α` for some `α ∈ {1, 2, 3}`. -/
def IsLRS6 (x : EuclideanSpace ℝ (Fin 6)) : Prop :=
  hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
    ((x 1 = x 2 ∧ 0 < x 3 ∧ x 4 = x 5 ∧ 0 < x 4) ∨
     (x 2 = x 0 ∧ 0 < x 4 ∧ x 5 = x 3 ∧ 0 < x 5) ∨
     (x 0 = x 1 ∧ 0 < x 5 ∧ x 3 = x 4 ∧ 0 < x 3))
theorem mem_lrsPlus5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ LRSPlus5 ↔ y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = y 4 ∧ y 3 ≠ 0 := Iff.rfl
theorem mem_lrsMinus5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ LRSMinus5 ↔ y 0 = -1 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = y 4 ∧ y 3 ≠ 0 := Iff.rfl
theorem mem_lrs1Set5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ LRS1Set5 ↔ constraint5 y = 0 ∧ y 1 = 0 ∧ 0 < y 2 ∧ y 3 = y 4 ∧ 0 < y 3 := Iff.rfl
theorem isLRS5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    IsLRS5 y ↔ y ∈ LRS1Set5 ∨ cycle5 y ∈ LRS1Set5 ∨ cycle5.symm y ∈ LRS1Set5 := Iff.rfl
theorem isLRS6_iff {x : EuclideanSpace ℝ (Fin 6)} :
    IsLRS6 x ↔ hamiltonianConstraint6 x = 0 ∧ traceConstraint6 x = 0 ∧
      ((x 1 = x 2 ∧ 0 < x 3 ∧ x 4 = x 5 ∧ 0 < x 4) ∨
       (x 2 = x 0 ∧ 0 < x 4 ∧ x 5 = x 3 ∧ 0 < x 5) ∨
       (x 0 = x 1 ∧ 0 < x 5 ∧ x 3 = x 4 ∧ 0 < x 3)) := Iff.rfl
theorem constraint5_eq_zero_of_mem_lrsPlus5 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRSPlus5) : constraint5 y = 0 := by
  rcases mem_lrsPlus5_iff.mp hy with ⟨h0, h1, h2, h34, _⟩
  simp [constraint5_def, sigmaSq5_def, omegaK5_def, h0, h1, h2, h34]; ring
theorem constraint5_eq_zero_of_mem_lrsMinus5 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRSMinus5) : constraint5 y = 0 := by
  rcases mem_lrsMinus5_iff.mp hy with ⟨h0, h1, h2, h34, _⟩
  simp [constraint5_def, sigmaSq5_def, omegaK5_def, h0, h1, h2, h34]; ring
theorem lrsPlus5_subset_bianchiVII0Slot1Five : LRSPlus5 ⊆ BianchiVII0Slot1Five := fun _ hy ↦
  ⟨constraint5_eq_zero_of_mem_lrsPlus5 hy, hy.2.2.1,
    by rw [← hy.2.2.2.1]; exact mul_self_pos.mpr hy.2.2.2.2⟩
theorem lrsMinus5_subset_bianchiVII0Slot1Five : LRSMinus5 ⊆ BianchiVII0Slot1Five := fun _ hy ↦
  ⟨constraint5_eq_zero_of_mem_lrsMinus5 hy, hy.2.2.1,
    by rw [← hy.2.2.2.1]; exact mul_self_pos.mpr hy.2.2.2.2⟩
theorem lrs1Set5_subset_bianchiIXPos5 : LRS1Set5 ⊆ BianchiIXPos5 :=
  fun _ hy ↦ ⟨hy.1, hy.2.2.1, hy.2.2.2.2, by rw [← hy.2.2.2.1]; exact hy.2.2.2.2⟩
theorem isLRS5_cycle5_iff {y : EuclideanSpace ℝ (Fin 5)} : IsLRS5 (cycle5 y) ↔ IsLRS5 y := by
  simp only [isLRS5_iff, cycle5.symm_apply_apply]
  have hc3 : cycle5 (cycle5 y) = cycle5.symm y := by
    apply cycle5.injective; rw [cycle5.apply_symm_apply, cycle5_cycle5_cycle5]
  rw [hc3]; tauto
theorem isLRS5_cycle5_symm_iff {y : EuclideanSpace ℝ (Fin 5)} :
    IsLRS5 (cycle5.symm y) ↔ IsLRS5 y := by
  conv_rhs => rw [← cycle5.apply_symm_apply y, isLRS5_cycle5_iff]
private theorem mem_lrs1Set5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    swap23Five y ∈ LRS1Set5 ↔ y ∈ LRS1Set5 := by
  simp only [mem_lrs1Set5_iff, constraint5_swap23Five, swap23Five_apply, Matrix.cons_val,
    neg_eq_zero]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨he, hp⟩ ↦ ⟨he.symm, he ▸ hp⟩, fun ⟨he, hp⟩ ↦ ⟨he.symm, he ▸ hp⟩⟩
theorem isLRS5_swap23Five_iff {y : EuclideanSpace ℝ (Fin 5)} :
    IsLRS5 (swap23Five y) ↔ IsLRS5 y := by
  have hcswap1 : cycle5 (swap23Five y) = swap23Five (cycle5.symm y) := by
    refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;>
      (simp [cycle5_apply, cycle5_symm_apply, swap23Five_apply, Matrix.cons_val]; ring)
  have hcswap2 : cycle5.symm (swap23Five y) = swap23Five (cycle5 y) := by
    refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl <;>
      (simp [cycle5_apply, cycle5_symm_apply, swap23Five_apply, Matrix.cons_val]; ring)
  simp only [isLRS5_iff, hcswap1, hcswap2, mem_lrs1Set5_swap23Five_iff]; tauto
theorem isLRS6_misnerToSix_iff {y : EuclideanSpace ℝ (Fin 5)} :
    IsLRS6 (misnerToSix y) ↔ IsLRS5 y := by
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [isLRS6_iff, isLRS5_iff, mem_lrs1Set5_iff, hamiltonianConstraint6_misnerToSix,
    traceConstraint6_misnerToSix, misnerToSix_apply, Matrix.cons_val,
    constraint5_cycle5, constraint5_cycle5_symm, cycle5_apply, cycle5_symm_apply, true_and]
  have hid1 : Real.sqrt 3 * (Real.sqrt 3 * y 0 / 2 - y 1 / 2) =
      (3 * y 0 - Real.sqrt 3 * y 1) / 2 := by ring_nf; rw [hsq3]; ring
  have hid2 : Real.sqrt 3 * (-Real.sqrt 3 * y 0 / 2 - y 1 / 2) =
      -(3 * y 0 + Real.sqrt 3 * y 1) / 2 := by ring_nf; rw [hsq3]; ring
  constructor
  · rintro ⟨hcon, h | h | h⟩
    · exact Or.inl ⟨hcon, (mul_eq_zero.mp (by linarith [h.1])).resolve_left hrt3, h.2⟩
    · exact Or.inr (Or.inl ⟨hcon,
        (mul_eq_zero.mp (by linarith [h.1, hid1])).resolve_left hrt3, h.2⟩)
    · exact Or.inr (Or.inr ⟨hcon,
        (mul_eq_zero.mp (by linarith [h.1, hid2])).resolve_left hrt3, h.2⟩)
  · rintro (⟨hcon, hsm, h2⟩ | ⟨hcon, hsm, h2⟩ | ⟨hcon, hsm, h2⟩)
    · exact ⟨hcon, Or.inl ⟨by rw [hsm]; ring, h2⟩⟩
    · exact ⟨hcon, Or.inr (Or.inl ⟨by linarith [hid1, show Real.sqrt 3 *
        (Real.sqrt 3 * y 0 / 2 - y 1 / 2) = 0 by rw [hsm, mul_zero]], h2⟩)⟩
    · exact ⟨hcon, Or.inr (Or.inr ⟨by linarith [hid2, show Real.sqrt 3 *
        (-Real.sqrt 3 * y 0 / 2 - y 1 / 2) = 0 by rw [hsm, mul_zero]], h2⟩)⟩
private theorem lrs_symm_eq_zero_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (hsm : γ t₀ 1 = 0) (hn23 : γ t₀ 3 = γ t₀ 4) :
    ∀ t ∈ I, γ t 1 = 0 ∧ γ t 3 = γ t 4 := by
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).continuousWithinAt
  have hs := continuousOn_sigmaSq5_of_isODE5On hγ
  have hres := eq_zero_of_pair_linear_hasDerivWithinAt hI ht₀
    (a₁₁ := fun t ↦ 4 * v * (1 - sigmaSq5 (γ t)))
    (a₁₂ := fun t ↦ -2 * Real.sqrt 3 * (γ t 2 - γ t 3 - γ t 4))
    (a₂₁ := fun t ↦ -2 * Real.sqrt 3 * (γ t 3 + γ t 4))
    (a₂₂ := fun t ↦ -2 * (2 * v * sigmaSq5 (γ t) + γ t 0))
    (u₁ := fun t ↦ γ t 1) (u₂ := fun t ↦ γ t 3 - γ t 4)
    (continuousOn_const.mul (continuousOn_const.sub hs))
    (continuousOn_const.mul (((hc 2).sub (hc 3)).sub (hc 4)))
    (continuousOn_const.mul ((hc 3).add (hc 4)))
    (continuousOn_const.mul ((continuousOn_const.mul hs).add (hc 0)))
    (fun t ht ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ t ht)) 1).congr_deriv
      (by simp [bianchi5VF_apply, shearForceMinus5_def]; ring))
    (fun t ht ↦ let hd := hasDerivWithinAt_euclidean_iff.mp (hγ t ht)
      ((hd 3).sub (hd 4)).congr_deriv (by simp [bianchi5VF_apply, Matrix.cons_val]; ring))
    hsm (sub_eq_zero.mpr hn23)
  exact fun t ht ↦ ⟨(hres t ht).1, sub_eq_zero.mp (hres t ht).2⟩
private theorem lrs_boundary_of_isODE5On {v s : ℝ} (hs2 : s ^ 2 = 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hγ : IsODE5On v γ I) (h0 : γ t₀ 0 = s) (h1 : γ t₀ 1 = 0) (h2 : γ t₀ 2 = 0)
    (h34 : γ t₀ 3 = γ t₀ 4) (h3ne : γ t₀ 3 ≠ 0) :
    ∀ t ∈ I, γ t 0 = s ∧ γ t 1 = 0 ∧ γ t 2 = 0 ∧ γ t 3 = γ t 4 ∧ γ t 3 ≠ 0 := by
  have hsym := lrs_symm_eq_zero_of_isODE5On hI ht₀ hγ h1 h34
  have hn1 := n1_eq_zero_of_isODE5On hI ht₀ hγ h2
  have hn2ne := n2_ne_zero_of_isODE5On hI ht₀ hγ h3ne
  have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).continuousWithinAt
  have hsp := eq_zero_of_hasDerivWithinAt_mul hI ht₀
    (a := fun t ↦ -4 * v * γ t 0 * (γ t 0 + s)) (u := fun t ↦ γ t 0 - s)
    ((continuousOn_const.mul (hc 0)).mul ((hc 0).add continuousOn_const))
    (fun t ht ↦ ((hasDerivWithinAt_sub_const_iff s).mpr
        ((hasDerivWithinAt_euclidean_iff.mp (hγ t ht)) 0)).congr_deriv (by
      simp [bianchi5VF_apply, sigmaSq5_def, shearForcePlus5_def,
        (hsym t ht).1, (hsym t ht).2, hn1 t ht]
      linear_combination -4 * v * γ t 0 * hs2))
    (sub_eq_zero.mpr h0)
  exact fun t ht ↦ ⟨sub_eq_zero.mp (hsp t ht), (hsym t ht).1, hn1 t ht,
    (hsym t ht).2, hn2ne t ht⟩
/-- Flow invariance of `LRSPlus5` along 5D ODE solutions on a convex interval. -/
theorem mem_lrsPlus5_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (hm : γ t₀ ∈ LRSPlus5) : ∀ t ∈ I, γ t ∈ LRSPlus5 :=
  lrs_boundary_of_isODE5On (by norm_num) hI ht₀ hγ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
/-- Flow invariance of `LRSMinus5` along 5D ODE solutions on a convex interval. -/
theorem mem_lrsMinus5_of_isODE5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsODE5On v γ I)
    (hm : γ t₀ ∈ LRSMinus5) : ∀ t ∈ I, γ t ∈ LRSMinus5 :=
  lrs_boundary_of_isODE5On (by norm_num) hI ht₀ hγ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
/-- Flow invariance of `LRS1Set5` along 5D solutions on a convex interval. -/
theorem mem_lrs1Set5_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : γ t₀ ∈ LRS1Set5) : ∀ t ∈ I, γ t ∈ LRS1Set5 := by
  have hsym := lrs_symm_eq_zero_of_isODE5On hI ht₀ hγ.isODE5On hm.2.1 hm.2.2.2.1
  have hn1 := n1_pos_of_isODE5On hI ht₀ hγ.isODE5On hm.2.2.1
  have hn2 := n2_pos_of_isODE5On hI ht₀ hγ.isODE5On hm.2.2.2.2
  exact fun t ht ↦ ⟨(hγ t ht).2, (hsym t ht).1, hn1 t ht, (hsym t ht).2, hn2 t ht⟩
/-- Flow invariance of `IsLRS5` along 5D solutions on a convex interval. -/
theorem isLRS5_of_isSolution5On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution5On v γ I)
    (hm : IsLRS5 (γ t₀)) : ∀ t ∈ I, IsLRS5 (γ t) := fun t ht ↦ by
  rcases hm with hm1 | hm2 | hm3
  · exact Or.inl (mem_lrs1Set5_of_isSolution5On hI ht₀ hγ hm1 t ht)
  · exact Or.inr (Or.inl (mem_lrs1Set5_of_isSolution5On hI ht₀
      (isSolution5On_comp_cycle5_iff.mpr hγ) hm2 t ht))
  · exact Or.inr (Or.inr (mem_lrs1Set5_of_isSolution5On hI ht₀
      (isSolution5On_comp_cycle5_symm_iff.mpr hγ) hm3 t ht))
/-- Flow invariance of `IsLRS6` along 6D solutions on a convex interval. -/
theorem isLRS6_of_isSolution6On {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hγ : IsSolution6On v γ I)
    (hm : IsLRS6 (γ t₀)) : ∀ t ∈ I, IsLRS6 (γ t) := by
  have h5 := isSolution5On_comp_sixToMisner_of_isSolution6On hγ
  have hm5 : IsLRS5 ((sixToMisner ∘ γ) t₀) := by
    rwa [← isLRS6_misnerToSix_iff, Function.comp_apply, misnerToSix_sixToMisner hm.2.1]
  intro t ht
  have hmem := isLRS5_of_isSolution5On hI ht₀ h5 hm5 t ht
  rwa [← isLRS6_misnerToSix_iff, Function.comp_apply,
    misnerToSix_sixToMisner (hγ t ht).2.2] at hmem
/-- Skew-product ODE formulas on `LRS₁` (`Σ₋ = 0, N₂ = N₃`). -/
theorem bianchi5VF_apply_zero_of_mem_lrs1Set5 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRS1Set5) :
    bianchi5VF v y 0 = 4 * v * (1 - y 0 ^ 2) * y 0 - 4 * y 2 * (y 2 - y 3) := by
  rcases mem_lrs1Set5_iff.mp hy with ⟨_, h1, _, h34, _⟩
  simp [bianchi5VF_apply, sigmaSq5_def, shearForcePlus5_def, h1, h34]; ring
theorem bianchi5VF_apply_one_of_mem_lrs1Set5 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRS1Set5) : bianchi5VF v y 1 = 0 := by
  simp [bianchi5VF_apply, shearForceMinus5_def, hy.2.1, hy.2.2.2.1]
theorem bianchi5VF_apply_two_of_mem_lrs1Set5 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRS1Set5) : bianchi5VF v y 2 = -2 * (2 * v * y 0 ^ 2 - 2 * y 0) * y 2 := by
  simp [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, hy.2.1]
theorem bianchi5VF_apply_three_of_mem_lrs1Set5 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRS1Set5) : bianchi5VF v y 3 = -2 * (2 * v * y 0 ^ 2 + y 0) * y 3 := by
  simp [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, hy.2.1]
theorem bianchi5VF_apply_four_of_mem_lrs1Set5 {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ LRS1Set5) : bianchi5VF v y 4 = -2 * (2 * v * y 0 ^ 2 + y 0) * y 4 := by
  simp [bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, hy.2.1]
end SpecialSets
end Papers.arxiv_2603_13104

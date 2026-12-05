/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PiecewiseMelnikov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Reductions for Piecewise Smooth Generalized Abel Equations

Foundational definitions, canonical domains, coordinate reduction `(equa2)` to `(equa3)`,
piecewise trigonometric polynomials `(equa1-1)`–`(equa1-2)`, Melnikov functions `(equa1-5)`,
and basis integrals `(equa2-1)` for arXiv:2603.25149 inside `namespace Papers.arxiv_2603_25149`.

Every definition lives in a plain `public section` accompanied by explicit `_def` and `@[simp]`
`_apply`/`_iff` rewrite lemmas.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2603_25149

/-! ### 1. Exponents, Thresholds, and Period Annuli -/

section ExponentsAndAnnuli

/-- Valid exponent condition for `(equa1)`: `p, q ∈ ℤ \ {0, 1}` and
`(q - 1) / (p - 1) ∉ ℤ_{≤ 1}`. -/
def ValidExponents (p q : ℤ) : Prop :=
  p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ ∀ k : ℤ, k ≤ 1 → ((q : ℝ) - 1) / ((p : ℝ) - 1) ≠ k

theorem validExponents_def (p q : ℤ) :
    ValidExponents p q =
      (p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ ∀ k : ℤ, k ≤ 1 → ((q : ℝ) - 1) / ((p : ℝ) - 1) ≠ k) :=
  by rfl

@[simp, grind =]
theorem validExponents_iff {p q : ℤ} :
    ValidExponents p q ↔
      p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ ∀ k : ℤ, k ≤ 1 → ((q : ℝ) - 1) / ((p : ℝ) - 1) ≠ k :=
  by exact Iff.rfl

/-- Reduced power exponent `α = (q - p) / (1 - p)` in `(equa3)`. -/
def alpha (p q : ℤ) : ℝ := ((q - p : ℤ) : ℝ) / ((1 - p : ℤ) : ℝ)

theorem alpha_def (p q : ℤ) : alpha p q = ((q - p : ℤ) : ℝ) / ((1 - p : ℤ) : ℝ) := by rfl

@[simp, grind =]
theorem alpha_apply (p q : ℤ) : alpha p q = ((q - p : ℤ) : ℝ) / ((1 - p : ℤ) : ℝ) := by rfl

theorem alpha_eq_one_sub {p q : ℤ} (hp1 : p ≠ 1) :
    alpha p q = 1 - ((q : ℝ) - 1) / ((p : ℝ) - 1) := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  have hp1r : ((p : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1)
  rw [alpha_apply]; push_cast; field_simp [h1p, hp1r]; ring

/-- Under `ValidExponents p q`, `α = (q - p) / (1 - p)` is never a nonnegative integer. -/
theorem ValidExponents.alpha_ne_nat {p q : ℤ} (h : ValidExponents p q) (n : ℕ) :
    alpha p q ≠ (n : ℝ) := by
  intro heq
  rw [validExponents_iff] at h
  rw [alpha_eq_one_sub h.2.1] at heq
  apply h.2.2.2.2 (1 - (n : ℤ)) (by omega)
  push_cast; linarith

theorem ValidExponents.alpha_ne_zero {p q : ℤ} (h : ValidExponents p q) : alpha p q ≠ 0 := by
  simpa using h.alpha_ne_nat 0

/-- For any `p ∈ ℤ \ {0, 1}`, setting `q = 2 * p - 1` yields valid exponents with `α = -1`. -/
theorem validExponents_two_mul_sub_one {p : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ValidExponents p (2 * p - 1) := by
  rw [validExponents_iff]
  refine ⟨hp0, hp1, by omega, by omega, fun k hk heq ↦ ?_⟩
  have hp1r : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1)
  have h2 : (((2 * p - 1 : ℤ) : ℝ) - 1) / ((p : ℝ) - 1) = 2 := by
    push_cast; field_simp [hp1r]; ring
  rw [h2] at heq
  have hk2 : (k : ℤ) = 2 := by exact_mod_cast heq.symm
  omega

theorem alpha_two_mul_sub_one {p : ℤ} (hp1 : p ≠ 1) : alpha p (2 * p - 1) = -1 := by
  have hp1r : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  rw [alpha_apply]; push_cast; field_simp [hp1r]; ring

/-- Exact period-annulus threshold `h(p)` from `(equa1I)`: positive `(1 - p)`-th root of
`2p - 2` for `p > 1`, and real negative odd root `-((2 - 2p)^{1/(1-p)})` for `p < 1` even. -/
def abelThreshold (p : ℤ) : ℝ :=
  if 1 < p then (2 * (p : ℝ) - 2) ^ (1 / (1 - (p : ℝ)))
  else -((2 - 2 * (p : ℝ)) ^ (1 / (1 - (p : ℝ))))

theorem abelThreshold_def (p : ℤ) :
    abelThreshold p =
      if 1 < p then (2 * (p : ℝ) - 2) ^ (1 / (1 - (p : ℝ)))
      else -((2 - 2 * (p : ℝ)) ^ (1 / (1 - (p : ℝ)))) := by rfl

theorem abelThreshold_pos_of_one_lt {p : ℤ} (hp : 1 < p) : 0 < abelThreshold p := by
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp
  rw [abelThreshold_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
  exact Real.rpow_pos_of_pos (by linarith) _

theorem abelThreshold_neg_of_lt_one {p : ℤ} (hp : p < 1) : abelThreshold p < 0 := by
  have hpr : (p : ℝ) < 1 := by exact_mod_cast hp
  rw [abelThreshold_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hp.le))]
  exact neg_neg_of_pos (Real.rpow_pos_of_pos (by linarith) _)

theorem abelThreshold_zpow_eq_neg_two {p : ℤ} (hp : 1 < p ∨ (p < 1 ∧ Even p)) :
    (abelThreshold p) ^ (1 - p) / (1 - (p : ℝ)) = -2 := by
  rcases hp with hgt | ⟨hlt, hev⟩
  · have hpr : (1 : ℝ) < p := by exact_mod_cast hgt
    have h2p : 0 < 2 * (p : ℝ) - 2 := by linarith
    have h1p : (1 - (p : ℝ)) ≠ 0 := by linarith
    rw [abelThreshold_def, ite_eq_left_iff.mpr (fun h ↦ absurd hgt h), ← Real.rpow_intCast,
      ← Real.rpow_mul h2p.le, Int.cast_sub, Int.cast_one, one_div_mul_cancel h1p, Real.rpow_one]
    field_simp [h1p]; ring
  · have hpr : (p : ℝ) < 1 := by exact_mod_cast hlt
    have h2p : 0 < 2 - 2 * (p : ℝ) := by linarith
    have h1p : (1 - (p : ℝ)) ≠ 0 := by linarith
    have hodd : Odd (1 - p) := by obtain ⟨k, rfl⟩ := hev; exact ⟨-k, by omega⟩
    rw [abelThreshold_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le)),
      hodd.neg_zpow, ← Real.rpow_intCast, ← Real.rpow_mul h2p.le, Int.cast_sub, Int.cast_one,
      one_div_mul_cancel h1p, Real.rpow_one]
    field_simp [h1p]

/-- Unperturbed period annulus `I` of `(equa1)` from `(equa1I)`. -/
def abelAnnulus (p : ℤ) : Set ℝ :=
  if 1 < p then
    if Odd p then Ioo (-abelThreshold p) 0 ∪ Ioo 0 (abelThreshold p)
    else Iio 0 ∪ Ioo 0 (abelThreshold p)
  else if p < 1 then
    if Odd p then Iio 0 ∪ Ioi 0
    else Iio (abelThreshold p) ∪ Ioi 0
  else ∅

theorem abelAnnulus_def (p : ℤ) :
    abelAnnulus p =
      if 1 < p then
        if Odd p then Ioo (-abelThreshold p) 0 ∪ Ioo 0 (abelThreshold p)
        else Iio 0 ∪ Ioo 0 (abelThreshold p)
      else if p < 1 then
        if Odd p then Iio 0 ∪ Ioi 0
        else Iio (abelThreshold p) ∪ Ioi 0
      else ∅ := by rfl

theorem mem_abelAnnulus_ne_zero {p : ℤ} {x : ℝ} (hx : x ∈ abelAnnulus p) : x ≠ 0 := by
  rw [abelAnnulus_def] at hx
  split_ifs at hx with hgt _ hlt _
  · rcases hx with h | h <;> [exact h.2.ne; exact h.1.ne']
  · rcases hx with h | h <;> [exact h.ne; exact h.1.ne']
  · rcases hx with h | h <;> [exact h.ne; exact h.ne']
  · rcases hx with h | h
    · exact (lt_trans h (abelThreshold_neg_of_lt_one hlt)).ne
    · exact h.ne'
  · simp at hx

/-- Left connected component `(-∞, -2)` of the reduced annulus `Ihat`. -/
def reducedNegComponent : Set ℝ := Iio (-2)

/-- Right connected component `(0, +∞)` of the reduced annulus `Ihat`. -/
def reducedPosComponent : Set ℝ := Ioi 0

@[simp, grind =]
theorem reducedNegComponent_def : reducedNegComponent = Iio (-2) := by rfl

@[simp, grind =]
theorem reducedPosComponent_def : reducedPosComponent = Ioi 0 := by rfl

/-- Reduced period annulus `Ihat` of `(equa3)` from `(equa1-4)`. -/
def reducedAnnulus (p : ℤ) : Set ℝ :=
  if 1 < p then
    if Odd p then reducedNegComponent else reducedNegComponent ∪ reducedPosComponent
  else if p < 1 then
    if Odd p then reducedPosComponent else reducedNegComponent ∪ reducedPosComponent
  else ∅

theorem reducedAnnulus_def (p : ℤ) :
    reducedAnnulus p =
      if 1 < p then
        if Odd p then reducedNegComponent else reducedNegComponent ∪ reducedPosComponent
      else if p < 1 then
        if Odd p then reducedPosComponent else reducedNegComponent ∪ reducedPosComponent
      else ∅ := by rfl

/-- Connected component `C` of `reducedAnnulus p`: `(-∞, -2)` and/or `(0, +∞)`. -/
def IsReducedComponent (p : ℤ) (C : Set ℝ) : Prop :=
  C ⊆ reducedAnnulus p ∧ (C = reducedNegComponent ∨ C = reducedPosComponent)

theorem isReducedComponent_def (p : ℤ) (C : Set ℝ) :
    IsReducedComponent p C =
      (C ⊆ reducedAnnulus p ∧ (C = reducedNegComponent ∨ C = reducedPosComponent)) := by rfl

@[simp, grind =]
theorem isReducedComponent_iff {p : ℤ} {C : Set ℝ} :
    IsReducedComponent p C ↔
      C ⊆ reducedAnnulus p ∧ (C = reducedNegComponent ∨ C = reducedPosComponent) := by exact Iff.rfl

theorem isReducedComponent_neg_of_one_lt {p : ℤ} (hp : 1 < p) :
    IsReducedComponent p reducedNegComponent := by
  refine ⟨fun y hy ↦ ?_, Or.inl rfl⟩
  rw [reducedAnnulus_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
  split_ifs; exacts [hy, Or.inl hy]

theorem isReducedComponent_pos_of_lt_one {p : ℤ} (hp : p < 1) :
    IsReducedComponent p reducedPosComponent := by
  refine ⟨fun y hy ↦ ?_, Or.inr rfl⟩
  rw [reducedAnnulus_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hp.le)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
  split_ifs; exacts [hy, Or.inr hy]

theorem isReducedComponent_of_even {p : ℤ} (hp1 : p ≠ 1) (hp_even : Even p) {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    IsReducedComponent p C := by
  have hnodd : ¬Odd p := Int.not_odd_iff_even.mpr hp_even
  refine ⟨fun y hy ↦ ?_, hC⟩
  rw [reducedAnnulus_def]
  rcases lt_trichotomy p 1 with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnodd)]
    rcases hC with rfl | rfl <;> [exact Or.inl hy; exact Or.inr hy]
  · exact absurd rfl hp1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnodd)]
    rcases hC with rfl | rfl <;> [exact Or.inl hy; exact Or.inr hy]

theorem exists_isReducedComponent {p : ℤ} (hp1 : p ≠ 1) : ∃ C, IsReducedComponent p C := by
  rcases lt_or_gt_of_ne hp1 with hlt | hgt
  · exact ⟨reducedPosComponent, isReducedComponent_pos_of_lt_one hlt⟩
  · exact ⟨reducedNegComponent, isReducedComponent_neg_of_one_lt hgt⟩

theorem reducedAnnulus_subset_union (p : ℤ) :
    reducedAnnulus p ⊆ reducedNegComponent ∪ reducedPosComponent := by
  rw [reducedAnnulus_def]
  split_ifs
  exacts [subset_union_left, Subset.rfl, subset_union_right, Subset.rfl, empty_subset _]

theorem IsReducedComponent.isOpen {p : ℤ} {C : Set ℝ} (hC : IsReducedComponent p C) :
    IsOpen C := by
  rw [isReducedComponent_iff] at hC
  rcases hC.2 with rfl | rfl <;> [exact isOpen_Iio; exact isOpen_Ioi]

theorem IsReducedComponent.isPreconnected {p : ℤ} {C : Set ℝ} (hC : IsReducedComponent p C) :
    IsPreconnected C := by
  rw [isReducedComponent_iff] at hC
  rcases hC.2 with rfl | rfl <;> [exact isPreconnected_Iio; exact isPreconnected_Ioi]

theorem IsReducedComponent.nonempty {p : ℤ} {C : Set ℝ} (hC : IsReducedComponent p C) :
    C.Nonempty := by
  rw [isReducedComponent_iff] at hC
  rcases hC.2 with rfl | rfl
  · exact ⟨-3, by rw [reducedNegComponent_def, mem_Iio]; norm_num⟩
  · exact ⟨1, by rw [reducedPosComponent_def, mem_Ioi]; norm_num⟩

theorem one_add_sub_cos_pos {ρ θ : ℝ} (hρ : ρ ∈ reducedPosComponent) : 0 < 1 + ρ - cos θ := by
  rw [reducedPosComponent_def, mem_Ioi] at hρ
  linarith [cos_le_one θ]

theorem one_add_sub_cos_neg {ρ θ : ℝ} (hρ : ρ ∈ reducedNegComponent) : 1 + ρ - cos θ < 0 := by
  rw [reducedNegComponent_def, mem_Iio] at hρ
  linarith [neg_one_le_cos θ]

theorem one_add_sub_cos_ne_zero {ρ θ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) : 1 + ρ - cos θ ≠ 0 := by
  rcases hρ with h | h
  · exact (one_add_sub_cos_neg h).ne
  · exact (one_add_sub_cos_pos h).ne'

theorem one_add_sub_cos_ne_zero_of_mem {p : ℤ} {ρ θ : ℝ} (hρ : ρ ∈ reducedAnnulus p) :
    1 + ρ - cos θ ≠ 0 :=
  one_add_sub_cos_ne_zero (reducedAnnulus_subset_union p hρ)

end ExponentsAndAnnuli

/-! ### 2. Transformation `(equa2)` Between `(equa1)` and `(equa3)` -/

section Transformation

/-- Coordinate transformation `y = x^{1 - p} / (1 - p)` from `(equa2)`. -/
def abelToReduced (p : ℤ) (x : ℝ) : ℝ := (1 / (1 - (p : ℝ))) * x ^ (1 - p)

theorem abelToReduced_def (p : ℤ) (x : ℝ) :
    abelToReduced p x = (1 / (1 - (p : ℝ))) * x ^ (1 - p) := by rfl

@[simp, grind =]
theorem abelToReduced_apply (p : ℤ) (x : ℝ) :
    abelToReduced p x = (1 / (1 - (p : ℝ))) * x ^ (1 - p) := by rfl

/-- Branchwise inverse transformation from `(equa3)` to `(equa1)` on the `σ`-sign branch
(`σ = 1` for `x > 0`, `σ = -1` for `x < 0`). -/
def reducedToAbel (p : ℤ) (σ y : ℝ) : ℝ :=
  σ * |(1 - (p : ℝ)) * y| ^ (1 / (1 - (p : ℝ)))

theorem reducedToAbel_def (p : ℤ) (σ y : ℝ) :
    reducedToAbel p σ y = σ * |(1 - (p : ℝ)) * y| ^ (1 / (1 - (p : ℝ))) := by rfl

@[simp, grind =]
theorem reducedToAbel_apply (p : ℤ) (σ y : ℝ) :
    reducedToAbel p σ y = σ * |(1 - (p : ℝ)) * y| ^ (1 / (1 - (p : ℝ))) := by rfl

/-- Unperturbed trajectory `y₀(θ, ρ) = ρ + 1 - cos θ` of `(equa3)`. -/
def unperturbedOrbit (ρ θ : ℝ) : ℝ := ρ + 1 - cos θ

theorem unperturbedOrbit_def (ρ θ : ℝ) : unperturbedOrbit ρ θ = ρ + 1 - cos θ := by rfl

@[simp, grind =]
theorem unperturbedOrbit_apply (ρ θ : ℝ) : unperturbedOrbit ρ θ = ρ + 1 - cos θ := by rfl

theorem unperturbedOrbit_zero (ρ : ℝ) : unperturbedOrbit ρ 0 = ρ := by simp

theorem unperturbedOrbit_two_pi (ρ : ℝ) : unperturbedOrbit ρ (2 * π) = ρ := by simp

theorem unperturbedOrbit_eq_one_add (ρ θ : ℝ) : unperturbedOrbit ρ θ = 1 + ρ - cos θ := by
  rw [unperturbedOrbit_def]; ring

theorem unperturbedOrbit_ne_zero {ρ θ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) : unperturbedOrbit ρ θ ≠ 0 := by
  rw [unperturbedOrbit_eq_one_add]; exact one_add_sub_cos_ne_zero hρ

theorem unperturbedOrbit_pos {ρ θ : ℝ} (hρ : ρ ∈ reducedPosComponent) :
    0 < unperturbedOrbit ρ θ := by
  rw [unperturbedOrbit_eq_one_add]; exact one_add_sub_cos_pos hρ

theorem unperturbedOrbit_neg {ρ θ : ℝ} (hρ : ρ ∈ reducedNegComponent) :
    unperturbedOrbit ρ θ < 0 := by
  rw [unperturbedOrbit_eq_one_add]; exact one_add_sub_cos_neg hρ

theorem hasDerivAt_unperturbedOrbit (ρ θ : ℝ) :
    HasDerivAt (unperturbedOrbit ρ) (sin θ) θ := by
  have heq : unperturbedOrbit ρ = fun t ↦ ρ + 1 - cos t := funext (unperturbedOrbit_def ρ)
  rw [heq]
  exact ((hasDerivAt_const θ (ρ + 1)).sub (hasDerivAt_cos θ)).congr_deriv
    (by simp : (0 : ℝ) - (-sin θ) = sin θ)

theorem isNonautODESolOn_unperturbedOrbit (ρ a b : ℝ) :
    ODE.IsNonautODESolOn (fun t _ ↦ sin t) (unperturbedOrbit ρ) (Icc a b) := fun t _ ↦
  (hasDerivAt_unperturbedOrbit ρ t).hasDerivWithinAt

/-- Target sign-definite `y`-ray `{y | y < 0}` or `{y | 0 < y}` corresponding to `(p, σ)`. -/
def reducedSignOfBranch (p : ℤ) (σ : ℝ) : Set ℝ :=
  if 0 < (1 - (p : ℝ)) * σ ^ (1 - p) then Ioi 0 else Iio 0

theorem reducedSignOfBranch_def (p : ℤ) (σ : ℝ) :
    reducedSignOfBranch p σ = if 0 < (1 - (p : ℝ)) * σ ^ (1 - p) then Ioi 0 else Iio 0 := by rfl

theorem isOpen_reducedSignOfBranch (p : ℤ) (σ : ℝ) : IsOpen (reducedSignOfBranch p σ) := by
  rw [reducedSignOfBranch_def]; split_ifs <;> [exact isOpen_Ioi; exact isOpen_Iio]

/-- Connected component of `reducedAnnulus p` corresponding to `(p, σ)`. -/
def reducedComponentOfBranch (p : ℤ) (σ : ℝ) : Set ℝ :=
  if 0 < (1 - (p : ℝ)) * σ ^ (1 - p) then reducedPosComponent else reducedNegComponent

theorem reducedComponentOfBranch_def (p : ℤ) (σ : ℝ) :
    reducedComponentOfBranch p σ =
      if 0 < (1 - (p : ℝ)) * σ ^ (1 - p) then reducedPosComponent else reducedNegComponent := by
  rfl

theorem reducedComponentOfBranch_subset_sign (p : ℤ) (σ : ℝ) :
    reducedComponentOfBranch p σ ⊆ reducedSignOfBranch p σ := by
  rw [reducedComponentOfBranch_def, reducedSignOfBranch_def]
  split_ifs
  · exact Subset.rfl
  · exact fun y (hy : y < -2) ↦ by rw [mem_Iio]; linarith

private lemma branch_σ_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℤ) :
    σ ^ k * σ ^ k = 1 := by
  rcases hσ with rfl | rfl
  · simp
  · rw [← zpow_add₀ (by norm_num)]
    exact Even.neg_one_zpow ⟨k, by omega⟩

private lemma branch_abs_mul_eq {p : ℤ} (hp1 : p ≠ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {y : ℝ}
    (hy : y ∈ reducedSignOfBranch p σ) :
    |(1 - (p : ℝ)) * y| = σ ^ (1 - p) * ((1 - (p : ℝ)) * y) ∧ y ≠ 0 := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  have hσne : σ ^ (1 - p) ≠ 0 := zpow_ne_zero _ (by rcases hσ with rfl | rfl <;> norm_num)
  have hσ2 : σ ^ (1 - p) = 1 ∨ σ ^ (1 - p) = -1 := by
    rcases hσ with rfl | rfl
    · exact Or.inl (one_zpow _)
    · rcases Int.even_or_odd (1 - p) with he | ho
      · exact Or.inl he.neg_one_zpow
      · exact Or.inr ho.neg_one_zpow
  rw [reducedSignOfBranch_def] at hy
  split_ifs at hy with hpos
  · have hy0 : (0 : ℝ) < y := hy
    have hmul : 0 < σ ^ (1 - p) * ((1 - (p : ℝ)) * y) := by
      rw [show σ ^ (1 - p) * ((1 - (p : ℝ)) * y) = ((1 - (p : ℝ)) * σ ^ (1 - p)) * y by ring]
      exact mul_pos hpos hy0
    refine ⟨?_, hy0.ne'⟩
    rcases hσ2 with hs | hs
    · rw [hs, one_mul] at hmul ⊢; exact abs_of_pos hmul
    · rw [hs, neg_one_mul] at hmul ⊢; exact abs_of_neg (by linarith)
  · have hy0 : y < 0 := hy
    have hneg : (1 - (p : ℝ)) * σ ^ (1 - p) < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero h1p hσne)
    have hmul : 0 < σ ^ (1 - p) * ((1 - (p : ℝ)) * y) := by
      rw [show σ ^ (1 - p) * ((1 - (p : ℝ)) * y) = ((1 - (p : ℝ)) * σ ^ (1 - p)) * y by ring]
      exact mul_pos_of_neg_of_neg hneg hy0
    refine ⟨?_, hy0.ne⟩
    rcases hσ2 with hs | hs
    · rw [hs, one_mul] at hmul ⊢; exact abs_of_pos hmul
    · rw [hs, neg_one_mul] at hmul ⊢; exact abs_of_neg (by linarith)

private lemma x_eq_σ_mul_abs {σ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : 0 < σ * x) :
    x = σ * |x| := by
  rcases hσ with rfl | rfl
  · rw [one_mul, abs_of_pos (by linarith)]
  · rw [neg_one_mul, abs_of_neg (by linarith), neg_neg]

theorem isReducedComponent_branch {p : ℤ} (hp1 : p ≠ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsReducedComponent p (reducedComponentOfBranch p σ) := by
  rw [reducedComponentOfBranch_def]
  rcases Int.even_or_odd p with he | ho
  · apply isReducedComponent_of_even hp1 he
    split_ifs <;> simp
  · have hev : Even (1 - p) := by obtain ⟨k, rfl⟩ := ho; exact ⟨-k, by omega⟩
    have hsq : σ ^ (1 - p) = 1 := by
      rcases hσ with rfl | rfl <;> [exact one_zpow _; exact hev.neg_one_zpow]
    rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · have hpr : (p : ℝ) < 1 := by exact_mod_cast hlt
      have h1p : (0 : ℝ) < 1 - p := by linarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hsq, mul_one]; exact h1p) h)]
      exact isReducedComponent_pos_of_lt_one hlt
    · have hpr : (1 : ℝ) < p := by exact_mod_cast hgt
      have h1p : (1 - (p : ℝ)) < 0 := by linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hsq, mul_one] at h; linarith)]
      exact isReducedComponent_neg_of_one_lt hgt

theorem reducedToAbel_leftInverse {p : ℤ} (hp1 : p ≠ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {x : ℝ} (hx : 0 < σ * x) :
    reducedToAbel p σ (abelToReduced p x) = x := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  have hx_pos : 0 < |x| := abs_pos.mpr fun hx0 ↦ by simp [hx0] at hx
  have hpow : |(1 - (p : ℝ)) * abelToReduced p x| = |x| ^ (1 - p) := by
    rw [abelToReduced_apply, ← mul_assoc, mul_one_div_cancel h1p, one_mul, abs_zpow]
  rw [reducedToAbel_apply, hpow, ← Real.rpow_intCast, ← Real.rpow_mul hx_pos.le,
    Int.cast_sub, Int.cast_one, mul_one_div_cancel h1p, Real.rpow_one,
    ← x_eq_σ_mul_abs hσ hx]

theorem abelToReduced_rightInverse {p : ℤ} (hp1 : p ≠ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {y : ℝ} (hy : y ∈ reducedSignOfBranch p σ) :
    abelToReduced p (reducedToAbel p σ y) = y := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  obtain ⟨hsign, hy_ne⟩ := branch_abs_mul_eq hp1 hσ hy
  have hny_pos : 0 < |(1 - (p : ℝ)) * y| := abs_pos.mpr (mul_ne_zero h1p hy_ne)
  have hrp : (|(1 - (p : ℝ)) * y| ^ (1 / (1 - (p : ℝ)))) ^ (1 - p) = |(1 - (p : ℝ)) * y| := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hny_pos.le, Int.cast_sub, Int.cast_one,
      one_div_mul_cancel h1p, Real.rpow_one]
  rw [abelToReduced_apply, reducedToAbel_apply, mul_zpow, hrp, hsign]
  calc (1 / (1 - (p : ℝ))) * (σ ^ (1 - p) * (σ ^ (1 - p) * ((1 - (p : ℝ)) * y)))
      = (1 / (1 - (p : ℝ))) * ((σ ^ (1 - p) * σ ^ (1 - p)) * ((1 - (p : ℝ)) * y)) := by ring
    _ = y := by rw [branch_σ_sq hσ, one_mul]; field_simp [h1p]

theorem reducedToAbel_sign {p : ℤ} {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hy : y ∈ reducedSignOfBranch p σ) (hp1 : p ≠ 1) :
    0 < σ * reducedToAbel p σ y := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  obtain ⟨_, hy_ne⟩ := branch_abs_mul_eq hp1 hσ hy
  have hpos : 0 < |(1 - (p : ℝ)) * y| ^ (1 / (1 - (p : ℝ))) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero h1p hy_ne)) _
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [reducedToAbel_apply, ← mul_assoc, hσ2, one_mul]
  exact hpos

private lemma zpow_strictMono_abs {k : ℤ} (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ k < b ^ k ↔ a < b := by
  have hkr : (0 : ℝ) < (k : ℤ) := by exact_mod_cast hk
  rw [← Real.rpow_intCast a k, ← Real.rpow_intCast b k]
  exact Real.rpow_lt_rpow_iff ha.le hb.le hkr

theorem abelToReduced_mem_branch_iff {p : ℤ} (hp1 : p ≠ 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : 0 < σ * x) :
    x ∈ abelAnnulus p ↔ abelToReduced p x ∈ reducedComponentOfBranch p σ := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  have hx_ne : x ≠ 0 := fun hx0 ↦ by simp [hx0] at hx
  have hx_abs_pos : 0 < |x| := abs_pos.mpr hx_ne
  have hy_eq : abelToReduced p x = (σ ^ (1 - p) / (1 - (p : ℝ))) * |x| ^ (1 - p) := by
    rw [abelToReduced_apply]; conv_lhs => rw [x_eq_σ_mul_abs hσ hx, mul_zpow]
    ring
  rw [abelAnnulus_def, reducedComponentOfBranch_def]
  rcases lt_or_gt_of_ne hp1 with hlt | hgt
  · have hpr : (p : ℝ) < 1 := by exact_mod_cast hlt
    have h1p_pos : (0 : ℝ) < 1 - p := by linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    rcases Int.even_or_odd p with he | ho
    · have hnodd : ¬Odd p := Int.not_odd_iff_even.mpr he
      have hodd1p : Odd (1 - p) := by obtain ⟨k, rfl⟩ := he; exact ⟨-k, by omega⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnodd)]
      rcases hσ with rfl | rfl
      · have hx_pos : 0 < x := by linarith
        rw [one_zpow, mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd h1p_pos h),
          reducedPosComponent_def, mem_Ioi, mem_union, mem_Iio, mem_Ioi, abelToReduced_apply]
        constructor
        · intro _; rw [one_div_mul_eq_div]; exact div_pos (zpow_pos hx_pos _) h1p_pos
        · intro _; exact Or.inr hx_pos
      · have hx_neg : x < 0 := by linarith
        have hth : abelThreshold p < 0 := abelThreshold_neg_of_lt_one hlt
        have heq_th : (abelThreshold p) ^ (1 - p) / (1 - (p : ℝ)) = -2 :=
          abelThreshold_zpow_eq_neg_two (Or.inr ⟨hlt, he⟩)
        rw [hodd1p.neg_one_zpow, mul_neg_one, ite_eq_right_iff.mpr (fun h ↦ by linarith),
          reducedNegComponent_def, mem_Iio, mem_union, mem_Iio, mem_Ioi, abelToReduced_apply,
          one_div_mul_eq_div]
        have hiff :=
          zpow_strictMono_abs (Int.sub_pos.mpr hlt) (neg_pos.mpr hth) (neg_pos.mpr hx_neg)
        rw [hodd1p.neg_zpow, hodd1p.neg_zpow] at hiff
        constructor
        · intro hmem
          rcases hmem with hxlt | hxgt
          · have hlt2 := hiff.mpr (neg_lt_neg hxlt)
            have hdiv := div_lt_div_of_pos_right (neg_lt_neg hlt2) h1p_pos
            simp only [neg_neg] at hdiv; linarith
          · exfalso; linarith
        · intro hlt2
          left
          have hpow : x ^ (1 - p) < (abelThreshold p) ^ (1 - p) := by
            have := mul_lt_mul_of_pos_right (by linarith [heq_th] :
              x ^ (1 - p) / (1 - (p : ℝ)) < (abelThreshold p) ^ (1 - p) / (1 - (p : ℝ))) h1p_pos
            rwa [div_mul_cancel₀ _ h1p, div_mul_cancel₀ _ h1p] at this
          linarith [hiff.mp (neg_lt_neg hpow)]
    · have hev1p : Even (1 - p) := by obtain ⟨k, rfl⟩ := ho; exact ⟨-k, by omega⟩
      have hsq : σ ^ (1 - p) = 1 := by
        rcases hσ with rfl | rfl <;> [exact one_zpow _; exact hev1p.neg_one_zpow]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ho h), hsq, mul_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd h1p_pos h), reducedPosComponent_def, mem_Ioi, mem_union,
        mem_Iio, mem_Ioi, hy_eq, hsq]
      constructor
      · intro _; exact mul_pos (one_div_pos.mpr h1p_pos) (zpow_pos hx_abs_pos _)
      · intro _
        rcases hσ with rfl | rfl <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
  · have hpr : (1 : ℝ) < p := by exact_mod_cast hgt
    have h1p_neg : (1 - (p : ℝ)) < 0 := by linarith
    have hth : 0 < abelThreshold p := abelThreshold_pos_of_one_lt hgt
    have heq_th : (abelThreshold p) ^ (1 - p) / (1 - (p : ℝ)) = -2 :=
      abelThreshold_zpow_eq_neg_two (Or.inl hgt)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]
    rcases Int.even_or_odd p with he | ho
    · have hnodd : ¬Odd p := Int.not_odd_iff_even.mpr he
      have hodd1p : Odd (1 - p) := by obtain ⟨k, rfl⟩ := he; exact ⟨-k, by omega⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnodd)]
      rcases hσ with rfl | rfl
      · have hx_pos : 0 < x := by linarith
        have hiff := zpow_strictMono_abs (Int.sub_pos.mpr hgt) hx_pos hth
        rw [one_zpow, mul_one, ite_eq_right_iff.mpr (fun h ↦ by linarith),
          reducedNegComponent_def, mem_Iio, mem_union, mem_Iio, mem_Ioo, abelToReduced_apply,
          one_div_mul_eq_div]
        constructor
        · intro hmem
          rcases hmem with hx0 | ⟨_, hxt⟩
          · exfalso; linarith
          · have hinv := one_div_lt_one_div_of_lt (zpow_pos hx_pos (p - 1)) (hiff.mpr hxt)
            simp only [one_div, ← zpow_neg, neg_sub] at hinv
            have hmul := mul_lt_mul_of_neg_right hinv (inv_neg''.mpr h1p_neg)
            rw [← div_eq_mul_inv, ← div_eq_mul_inv, heq_th] at hmul; exact hmul
        · intro hlt2
          refine Or.inr ⟨hx_pos, ?_⟩
          rw [← heq_th] at hlt2
          have hpow : (abelThreshold p) ^ (1 - p) < x ^ (1 - p) := by
            have := mul_lt_mul_of_neg_right hlt2 h1p_neg
            rwa [div_mul_cancel₀ _ h1p, div_mul_cancel₀ _ h1p] at this
          have hinv := one_div_lt_one_div_of_lt (zpow_pos hth (1 - p)) hpow
          simp only [one_div, ← zpow_neg, neg_sub] at hinv
          exact hiff.mp hinv
      · have hx_neg : x < 0 := by linarith
        rw [hodd1p.neg_one_zpow, mul_neg_one, ite_eq_left_iff.mpr (fun h ↦ by linarith),
          reducedPosComponent_def, mem_Ioi, mem_union, mem_Iio, mem_Ioo, hy_eq, hodd1p.neg_one_zpow]
        constructor
        · intro _
          exact mul_pos (div_pos_of_neg_of_neg (by norm_num) h1p_neg) (zpow_pos hx_abs_pos _)
        · intro _; exact Or.inl hx_neg
    · have hev1p : Even (1 - p) := by obtain ⟨k, rfl⟩ := ho; exact ⟨-k, by omega⟩
      have hsq : σ ^ (1 - p) = 1 := by
        rcases hσ with rfl | rfl <;> [exact one_zpow _; exact hev1p.neg_one_zpow]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ho h), hsq, mul_one,
        ite_eq_right_iff.mpr (fun h ↦ by linarith), reducedNegComponent_def, mem_Iio,
        mem_union, mem_Ioo, mem_Ioo, hy_eq, hsq, one_div_mul_eq_div]
      have hiff := zpow_strictMono_abs (Int.sub_pos.mpr hgt) hx_abs_pos hth
      constructor
      · intro hmem
        have habs_lt : |x| < abelThreshold p := by
          rcases hmem with hxn | hxp
          · rw [abs_of_neg hxn.2]; linarith [hxn.1]
          · rw [abs_of_pos hxp.1]; exact hxp.2
        have hinv := one_div_lt_one_div_of_lt (zpow_pos hx_abs_pos (p - 1)) (hiff.mpr habs_lt)
        simp only [one_div, ← zpow_neg, neg_sub] at hinv
        have hmul := mul_lt_mul_of_neg_right hinv (inv_neg''.mpr h1p_neg)
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, heq_th] at hmul; exact hmul
      · intro hlt2
        rw [← heq_th] at hlt2
        have hpow : (abelThreshold p) ^ (1 - p) < |x| ^ (1 - p) := by
          have := mul_lt_mul_of_neg_right hlt2 h1p_neg
          rwa [div_mul_cancel₀ _ h1p, div_mul_cancel₀ _ h1p] at this
        have hinv := one_div_lt_one_div_of_lt (zpow_pos hth (1 - p)) hpow
        simp only [one_div, ← zpow_neg, neg_sub] at hinv
        have habs_lt := hiff.mp hinv
        rcases hσ with rfl | rfl
        · rw [abs_of_pos (by linarith)] at habs_lt; exact Or.inr ⟨by linarith, habs_lt⟩
        · rw [abs_of_neg (by linarith)] at habs_lt; exact Or.inl ⟨by linarith, by linarith⟩

end Transformation

/-! ### 3. Piecewise Trigonometric Polynomials, Vector Fields, and Melnikov Functions -/

section TrigAndFields

/-- Trigonometric polynomial `∑ k ∈ range (m + 1), (a k * sin (k θ) + b k * cos (k θ))`. -/
def trigPoly (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (a k * sin ((k : ℝ) * θ) + b k * cos ((k : ℝ) * θ))

theorem trigPoly_def (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly m a b θ =
      ∑ k ∈ Finset.range (m + 1), (a k * sin ((k : ℝ) * θ) + b k * cos ((k : ℝ) * θ)) := by rfl

@[simp, grind =]
theorem trigPoly_apply (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly m a b θ =
      ∑ k ∈ Finset.range (m + 1), (a k * sin ((k : ℝ) * θ) + b k * cos ((k : ℝ) * θ)) := by rfl

theorem trigPoly_eq_const_add_Icc (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly m a b θ =
      b 0 + ∑ k ∈ Finset.Icc 1 m, (a k * sin ((k : ℝ) * θ) + b k * cos ((k : ℝ) * θ)) := by
  rw [trigPoly_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
    show Finset.Ico 1 m.succ = Finset.Icc 1 m from Finset.Ico_succ_right_eq_Icc 1 m]
  simp only [Nat.cast_zero, zero_mul, sin_zero, mul_zero, cos_zero, mul_one, zero_add]

theorem trigPoly_add_two_pi (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly m a b (θ + 2 * π) = trigPoly m a b θ := by
  simp only [trigPoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, show (k : ℝ) * (2 * π) = (k : ℕ) * (2 * π) from rfl,
    sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]

theorem contDiff_trigPoly (m : ℕ) (a b : ℕ → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (trigPoly m a b) := by
  have heq : trigPoly m a b = fun θ ↦ ∑ k ∈ Finset.range (m + 1),
      (a k * sin ((k : ℝ) * θ) + b k * cos ((k : ℝ) * θ)) := funext (trigPoly_apply m a b)
  rw [heq]
  refine ContDiff.sum fun k _ ↦ ?_
  exact (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- Zone-wise trigonometric polynomial coefficient data `(a^+, a^-, b^+, b^-)` as in
`(equa1-1)`–`(equa1-2)`. -/
structure TwoZoneTrigCoeffs where
  /-- Sine coefficients on the first zone `[0, θ₁)`. -/
  aP : ℕ → ℝ
  /-- Sine coefficients on the second zone `[θ₁, 2π]`. -/
  aM : ℕ → ℝ
  /-- Cosine coefficients on the first zone `[0, θ₁)`. -/
  bP : ℕ → ℝ
  /-- Cosine coefficients on the second zone `[θ₁, 2π]`. -/
  bM : ℕ → ℝ

namespace TwoZoneTrigCoeffs

/-- Evaluate the first-zone trigonometric polynomial `∑_{k=0}^m (a_k^+ sin kθ + b_k^+ cos kθ)`. -/
def evalPlus (m : ℕ) (c : TwoZoneTrigCoeffs) (θ : ℝ) : ℝ := trigPoly m c.aP c.bP θ

/-- Evaluate the second-zone trigonometric polynomial `∑_{k=0}^m (a_k^- sin kθ + b_k^- cos kθ)`. -/
def evalMinus (m : ℕ) (c : TwoZoneTrigCoeffs) (θ : ℝ) : ℝ := trigPoly m c.aM c.bM θ

/-- Piecewise trigonometric polynomial evaluating `evalPlus` for `θ < θ₁` and `evalMinus`
otherwise. -/
def eval (m : ℕ) (θ₁ : ℝ) (c : TwoZoneTrigCoeffs) (θ : ℝ) : ℝ :=
  if θ < θ₁ then c.evalPlus m θ else c.evalMinus m θ

@[simp, grind =]
theorem evalPlus_apply (m : ℕ) (c : TwoZoneTrigCoeffs) (θ : ℝ) :
    c.evalPlus m θ = trigPoly m c.aP c.bP θ := by rfl

@[simp, grind =]
theorem evalMinus_apply (m : ℕ) (c : TwoZoneTrigCoeffs) (θ : ℝ) :
    c.evalMinus m θ = trigPoly m c.aM c.bM θ := by rfl

@[simp, grind =]
theorem eval_apply (m : ℕ) (θ₁ : ℝ) (c : TwoZoneTrigCoeffs) (θ : ℝ) :
    c.eval m θ₁ θ = if θ < θ₁ then c.evalPlus m θ else c.evalMinus m θ := by rfl

/-- Smooth matching condition `a^+_k = a^-_k` and `b^+_k = b^-_k` for all `0 ≤ k ≤ m`
(required when `θ₁ = 2π`). -/
def ZonesAgree (m : ℕ) (c : TwoZoneTrigCoeffs) : Prop :=
  ∀ k ≤ m, c.aP k = c.aM k ∧ c.bP k = c.bM k

@[simp, grind =]
theorem zonesAgree_iff (m : ℕ) (c : TwoZoneTrigCoeffs) :
    c.ZonesAgree m ↔ ∀ k ≤ m, c.aP k = c.aM k ∧ c.bP k = c.bM k := by exact Iff.rfl

theorem ZonesAgree.evalMinus_eq_evalPlus {m : ℕ} {c : TwoZoneTrigCoeffs}
    (h : c.ZonesAgree m) (θ : ℝ) : c.evalMinus m θ = c.evalPlus m θ := by
  rw [zonesAgree_iff] at h
  simp only [evalMinus_apply, evalPlus_apply, trigPoly_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [(h k hkm).1, (h k hkm).2]

/-- Scale trigonometric coefficients by `r : ℝ`. -/
def scale (r : ℝ) (c : TwoZoneTrigCoeffs) : TwoZoneTrigCoeffs where
  aP k := r * c.aP k
  aM k := r * c.aM k
  bP k := r * c.bP k
  bM k := r * c.bM k

@[simp, grind =]
theorem scale_aP (r : ℝ) (c : TwoZoneTrigCoeffs) (k : ℕ) : (c.scale r).aP k = r * c.aP k := by
  rfl

@[simp, grind =]
theorem scale_aM (r : ℝ) (c : TwoZoneTrigCoeffs) (k : ℕ) : (c.scale r).aM k = r * c.aM k := by
  rfl

@[simp, grind =]
theorem scale_bP (r : ℝ) (c : TwoZoneTrigCoeffs) (k : ℕ) : (c.scale r).bP k = r * c.bP k := by
  rfl

@[simp, grind =]
theorem scale_bM (r : ℝ) (c : TwoZoneTrigCoeffs) (k : ℕ) : (c.scale r).bM k = r * c.bM k := by
  rfl

@[grind =]
theorem scale_evalPlus (r : ℝ) (m : ℕ) (c : TwoZoneTrigCoeffs) (θ : ℝ) :
    (c.scale r).evalPlus m θ = r * c.evalPlus m θ := by
  simp only [evalPlus_apply, trigPoly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change r * c.aP k * sin ((k : ℝ) * θ) + r * c.bP k * cos ((k : ℝ) * θ) = _
  ring

@[grind =]
theorem scale_evalMinus (r : ℝ) (m : ℕ) (c : TwoZoneTrigCoeffs) (θ : ℝ) :
    (c.scale r).evalMinus m θ = r * c.evalMinus m θ := by
  simp only [evalMinus_apply, trigPoly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change r * c.aM k * sin ((k : ℝ) * θ) + r * c.bM k * cos ((k : ℝ) * θ) = _
  ring

end TwoZoneTrigCoeffs

/-- Branch rescaling `σ ^ (q - p) * |1 - p| ^ α(p, q)` matching `x^{q-p} = ... * |y|^α` on the
`σ`-branch of `(equa1)`. -/
def branchScale (p q : ℤ) (σ : ℝ) : ℝ :=
  σ ^ (q - p) * |1 - (p : ℝ)| ^ alpha p q

theorem branchScale_def (p q : ℤ) (σ : ℝ) :
    branchScale p q σ = σ ^ (q - p) * |1 - (p : ℝ)| ^ alpha p q := by rfl

@[simp, grind =]
theorem branchScale_apply (p q : ℤ) (σ : ℝ) :
    branchScale p q σ = σ ^ (q - p) * |1 - (p : ℝ)| ^ alpha p q := by rfl

theorem branchScale_ne_zero {p q : ℤ} (hp1 : p ≠ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    branchScale p q σ ≠ 0 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h1p : 0 < |1 - (p : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hp1.symm))
  rw [branchScale_apply]
  exact mul_ne_zero (zpow_ne_zero _ hσ0) (Real.rpow_pos_of_pos h1p _).ne'

theorem branchScale_neg_of_even_sub {p q : ℤ} (he : Even (q - p)) :
    branchScale p q (-1) = branchScale p q 1 := by
  rw [branchScale_apply, branchScale_apply, he.neg_one_zpow, one_zpow]

/-- First-zone vector field `(equa1)` for fixed `ε : ℝ`. -/
def abelZonePlus (m : ℕ) (p q : ℤ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (ε θ x : ℝ) : ℝ :=
  (sin θ + ε * P₁.evalPlus m θ + ε ^ 2 * P₂.evalPlus m θ) * x ^ p +
    (ε * Q₁.evalPlus m θ + ε ^ 2 * Q₂.evalPlus m θ) * x ^ q

/-- Second-zone vector field `(equa1)` for fixed `ε : ℝ`. -/
def abelZoneMinus (m : ℕ) (p q : ℤ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (ε θ x : ℝ) : ℝ :=
  (sin θ + ε * P₁.evalMinus m θ + ε ^ 2 * P₂.evalMinus m θ) * x ^ p +
    (ε * Q₁.evalMinus m θ + ε ^ 2 * Q₂.evalMinus m θ) * x ^ q

@[simp, grind =]
theorem abelZonePlus_apply (m : ℕ) (p q : ℤ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (ε θ x : ℝ) :
    abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε θ x =
      (sin θ + ε * P₁.evalPlus m θ + ε ^ 2 * P₂.evalPlus m θ) * x ^ p +
        (ε * Q₁.evalPlus m θ + ε ^ 2 * Q₂.evalPlus m θ) * x ^ q := by rfl

@[simp, grind =]
theorem abelZoneMinus_apply (m : ℕ) (p q : ℤ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (ε θ x : ℝ) :
    abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε θ x =
      (sin θ + ε * P₁.evalMinus m θ + ε ^ 2 * P₂.evalMinus m θ) * x ^ p +
        (ε * Q₁.evalMinus m θ + ε ^ 2 * Q₂.evalMinus m θ) * x ^ q := by rfl

/-- First-zone first-order reduced perturbation field `F₁^+` in `(equa3)`. -/
def reducedPert1Plus (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α θ y : ℝ) : ℝ :=
  P₁.evalPlus m θ + Qtilde₁.evalPlus m θ * |y| ^ α

/-- Second-zone first-order reduced perturbation field `F₁^-` in `(equa3)`. -/
def reducedPert1Minus (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α θ y : ℝ) : ℝ :=
  P₁.evalMinus m θ + Qtilde₁.evalMinus m θ * |y| ^ α

/-- First-zone second-order reduced perturbation field `F₂^+` in `(equa3)`. -/
def reducedPert2Plus (m : ℕ) (P₂ Qtilde₂ : TwoZoneTrigCoeffs) (α θ y : ℝ) : ℝ :=
  P₂.evalPlus m θ + Qtilde₂.evalPlus m θ * |y| ^ α

/-- Second-zone second-order reduced perturbation field `F₂^-` in `(equa3)`. -/
def reducedPert2Minus (m : ℕ) (P₂ Qtilde₂ : TwoZoneTrigCoeffs) (α θ y : ℝ) : ℝ :=
  P₂.evalMinus m θ + Qtilde₂.evalMinus m θ * |y| ^ α

@[simp, grind =]
theorem reducedPert1Plus_apply (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α θ y : ℝ) :
    reducedPert1Plus m P₁ Qtilde₁ α θ y = P₁.evalPlus m θ + Qtilde₁.evalPlus m θ * |y| ^ α := by rfl

@[simp, grind =]
theorem reducedPert1Minus_apply (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α θ y : ℝ) :
    reducedPert1Minus m P₁ Qtilde₁ α θ y = P₁.evalMinus m θ + Qtilde₁.evalMinus m θ * |y| ^ α := by
  rfl

@[simp, grind =]
theorem reducedPert2Plus_apply (m : ℕ) (P₂ Qtilde₂ : TwoZoneTrigCoeffs) (α θ y : ℝ) :
    reducedPert2Plus m P₂ Qtilde₂ α θ y = P₂.evalPlus m θ + Qtilde₂.evalPlus m θ * |y| ^ α := by rfl

@[simp, grind =]
theorem reducedPert2Minus_apply (m : ℕ) (P₂ Qtilde₂ : TwoZoneTrigCoeffs) (α θ y : ℝ) :
    reducedPert2Minus m P₂ Qtilde₂ α θ y = P₂.evalMinus m θ + Qtilde₂.evalMinus m θ * |y| ^ α := by
  rfl

/-- First-zone reduced vector field `(equa3)` for fixed `ε : ℝ`. -/
def reducedZonePlus (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (α ε θ y : ℝ) : ℝ :=
  sin θ + ε * reducedPert1Plus m P₁ Qtilde₁ α θ y + ε ^ 2 * reducedPert2Plus m P₂ Qtilde₂ α θ y

/-- Second-zone reduced vector field `(equa3)` for fixed `ε : ℝ`. -/
def reducedZoneMinus (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (α ε θ y : ℝ) : ℝ :=
  sin θ + ε * reducedPert1Minus m P₁ Qtilde₁ α θ y + ε ^ 2 * reducedPert2Minus m P₂ Qtilde₂ α θ y

@[simp, grind =]
theorem reducedZonePlus_apply (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs)
    (α ε θ y : ℝ) :
    reducedZonePlus m P₁ P₂ Qtilde₁ Qtilde₂ α ε θ y =
      sin θ + ε * reducedPert1Plus m P₁ Qtilde₁ α θ y +
        ε ^ 2 * reducedPert2Plus m P₂ Qtilde₂ α θ y := by rfl

@[simp, grind =]
theorem reducedZoneMinus_apply (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs)
    (α ε θ y : ℝ) :
    reducedZoneMinus m P₁ P₂ Qtilde₁ Qtilde₂ α ε θ y =
      sin θ + ε * reducedPert1Minus m P₁ Qtilde₁ α θ y +
        ε ^ 2 * reducedPert2Minus m P₂ Qtilde₂ α θ y := by rfl

/-- Mean drift constants `p₁₀, p₂₀` from `(equa7-01)`. -/
def zoneMeanDrift (θ₁ : ℝ) (m : ℕ) (P : TwoZoneTrigCoeffs) : ℝ :=
  (∫ θ in (0 : ℝ)..θ₁, P.evalPlus m θ) + ∫ θ in θ₁..(2 * π), P.evalMinus m θ

theorem zoneMeanDrift_def (θ₁ : ℝ) (m : ℕ) (P : TwoZoneTrigCoeffs) :
    zoneMeanDrift θ₁ m P =
      (∫ θ in (0 : ℝ)..θ₁, P.evalPlus m θ) + ∫ θ in θ₁..(2 * π), P.evalMinus m θ := by rfl

@[simp, grind =]
theorem zoneMeanDrift_apply (θ₁ : ℝ) (m : ℕ) (P : TwoZoneTrigCoeffs) :
    zoneMeanDrift θ₁ m P =
      (∫ θ in (0 : ℝ)..θ₁, P.evalPlus m θ) + ∫ θ in θ₁..(2 * π), P.evalMinus m θ := by rfl

theorem zoneMeanDrift_eq_two_pi_b0_of_zonesAgree {θ₁ : ℝ} {m : ℕ} {P : TwoZoneTrigCoeffs}
    (hag : P.ZonesAgree m) :
    zoneMeanDrift θ₁ m P = 2 * π * P.bP 0 := by
  have hint (a b : ℝ) : (∫ θ in a..b, P.evalPlus m θ) =
      (b - a) * P.bP 0 + ∑ k ∈ Finset.Icc 1 m,
        (∫ θ in a..b, P.aP k * sin ((k : ℝ) * θ) + P.bP k * cos ((k : ℝ) * θ)) := by
    have heq : (fun θ ↦ P.evalPlus m θ) = fun θ ↦ P.bP 0 +
        ∑ k ∈ Finset.Icc 1 m, (P.aP k * sin ((k : ℝ) * θ) + P.bP k * cos ((k : ℝ) * θ)) :=
      funext fun θ ↦ by
        simp only [TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_eq_const_add_Icc]
    have hci : ∀ k ∈ Finset.Icc 1 m, IntervalIntegrable
        (fun θ ↦ P.aP k * sin ((k : ℝ) * θ) + P.bP k * cos ((k : ℝ) * θ)) volume a b :=
      fun k _ ↦ ((continuous_const.mul (continuous_sin.comp
        (continuous_const.mul continuous_id))).add (continuous_const.mul (continuous_cos.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable a b
    have hsumi : IntervalIntegrable
        (fun θ ↦ ∑ k ∈ Finset.Icc 1 m, (P.aP k * sin ((k : ℝ) * θ) + P.bP k * cos ((k : ℝ) * θ)))
        volume a b := by
      have heq_sum : (fun θ ↦ ∑ k ∈ Finset.Icc 1 m,
          (P.aP k * sin ((k : ℝ) * θ) + P.bP k * cos ((k : ℝ) * θ))) =
          ∑ k ∈ Finset.Icc 1 m, fun θ ↦ P.aP k * sin ((k : ℝ) * θ) + P.bP k * cos ((k : ℝ) * θ) :=
        funext fun θ ↦ by simp only [Finset.sum_apply]
      rw [heq_sum]
      exact IntervalIntegrable.sum (Finset.Icc 1 m) hci
    rw [heq, intervalIntegral.integral_add intervalIntegrable_const hsumi,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum hci]
  have hevm : (∫ θ in θ₁..(2 * π), P.evalMinus m θ) = ∫ θ in θ₁..(2 * π), P.evalPlus m θ :=
    intervalIntegral.integral_congr fun θ _ ↦ hag.evalMinus_eq_evalPlus θ
  have hpeq : P.evalPlus m = trigPoly m P.aP P.bP := funext (TwoZoneTrigCoeffs.evalPlus_apply m P)
  rw [zoneMeanDrift_apply, hevm, intervalIntegral.integral_add_adjacent_intervals
      (hpeq ▸ (contDiff_trigPoly m P.aP P.bP (n := 0)).continuous.intervalIntegrable 0 θ₁)
      (hpeq ▸ (contDiff_trigPoly m P.aP P.bP (n := 0)).continuous.intervalIntegrable θ₁ (2 * π)),
    hint 0 (2 * π), sub_zero]
  suffices hsum : ∑ k ∈ Finset.Icc 1 m,
      (∫ θ in (0 : ℝ)..(2 * π), P.aP k * sin ((k : ℝ) * θ) + P.bP k * cos ((k : ℝ) * θ)) = 0 by
    rw [hsum, add_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hk).1])
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t ↦ -(P.aP k / k) * cos ((k : ℝ) * t) +
      (P.bP k / k) * sin ((k : ℝ) * t))
      (P.aP k * sin ((k : ℝ) * θ) + P.bP k * cos ((k : ℝ) * θ)) θ := fun θ _ ↦ by
    have h1 := ((hasDerivAt_cos ((k : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (k : ℝ))).const_mul (-(P.aP k / k))
    have h2 := ((hasDerivAt_sin ((k : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (k : ℝ))).const_mul (P.bP k / k)
    refine (h1.add h2).congr_deriv ?_
    simp only [mul_one]; field_simp [hk0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 (2 * π))]
  have hsin : sin ((k : ℝ) * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 k
  have hcos : cos ((k : ℝ) * (2 * π)) = 1 := cos_nat_mul_two_pi k
  simp [hsin, hcos]

/-- First-order Abel Melnikov function `M₁(ρ)` on `reducedAnnulus p` via
`ODE.piecewiseMelnikovM1`. -/
def abelM1 (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ : ℝ) : ℝ :=
  ODE.piecewiseMelnikovM1 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ α)
    (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ

theorem abelM1_def (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ : ℝ) :
    abelM1 θ₁ m P₁ Qtilde₁ α ρ =
      ODE.piecewiseMelnikovM1 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ α)
        (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ := by rfl

@[simp, grind =]
theorem abelM1_apply (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ : ℝ) :
    abelM1 θ₁ m P₁ Qtilde₁ α ρ =
      ODE.piecewiseMelnikovM1 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ α)
        (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ := by rfl

/-- First-order variational shift `Ŝ₁(θ, ρ)` via `ODE.piecewiseVariationalShift`. -/
def abelS1 (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ θ : ℝ) : ℝ :=
  ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
    (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ

theorem abelS1_def (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ θ : ℝ) :
    abelS1 θ₁ m P₁ Qtilde₁ α ρ θ =
      ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
        (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ := by rfl

@[simp, grind =]
theorem abelS1_apply (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ θ : ℝ) :
    abelS1 θ₁ m P₁ Qtilde₁ α ρ θ =
      ODE.piecewiseVariationalShift θ₁ (reducedPert1Plus m P₁ Qtilde₁ α)
        (reducedPert1Minus m P₁ Qtilde₁ α) unperturbedOrbit ρ θ := by rfl

/-- Second-order Abel Melnikov function `M₂(ρ)` via `ODE.piecewiseMelnikovM2`. -/
def abelM2 (θ₁ : ℝ) (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (α ρ : ℝ) : ℝ :=
  ODE.piecewiseMelnikovM2 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ α)
    (reducedPert1Minus m P₁ Qtilde₁ α) (reducedPert2Plus m P₂ Qtilde₂ α)
    (reducedPert2Minus m P₂ Qtilde₂ α) unperturbedOrbit ρ

theorem abelM2_def (θ₁ : ℝ) (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (α ρ : ℝ) :
    abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
      ODE.piecewiseMelnikovM2 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ α)
        (reducedPert1Minus m P₁ Qtilde₁ α) (reducedPert2Plus m P₂ Qtilde₂ α)
        (reducedPert2Minus m P₂ Qtilde₂ α) unperturbedOrbit ρ := by rfl

@[simp, grind =]
theorem abelM2_apply (θ₁ : ℝ) (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (α ρ : ℝ) :
    abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
      ODE.piecewiseMelnikovM2 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ α)
        (reducedPert1Minus m P₁ Qtilde₁ α) (reducedPert2Plus m P₂ Qtilde₂ α)
        (reducedPert2Minus m P₂ Qtilde₂ α) unperturbedOrbit ρ := by rfl

end TrigAndFields

/-! ### 4. Basis Integrals `(equa2-1)` and Differential Equivalence -/

section BasisIntegralsAndEquiv

/-- Basis cosine integral `C_k^{[a, b]}(ρ, β) = ∫_a^b cos(k θ) |1 + ρ - cos θ|^β dθ` from
`(equa2-1)`. -/
def integCos (k : ℕ) (a b ρ β : ℝ) : ℝ :=
  ∫ θ in a..b, cos ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β

theorem integCos_def (k : ℕ) (a b ρ β : ℝ) :
    integCos k a b ρ β = ∫ θ in a..b, cos ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β := by rfl

@[simp, grind =]
theorem integCos_apply (k : ℕ) (a b ρ β : ℝ) :
    integCos k a b ρ β = ∫ θ in a..b, cos ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β := by rfl

/-- Basis sine integral `S_k^{[a, b]}(ρ, β) = ∫_a^b sin(k θ) |1 + ρ - cos θ|^β dθ` from
`(equa2-1)`. -/
def integSin (k : ℕ) (a b ρ β : ℝ) : ℝ :=
  ∫ θ in a..b, sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β

theorem integSin_def (k : ℕ) (a b ρ β : ℝ) :
    integSin k a b ρ β = ∫ θ in a..b, sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β := by rfl

@[simp, grind =]
theorem integSin_apply (k : ℕ) (a b ρ β : ℝ) :
    integSin k a b ρ β = ∫ θ in a..b, sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β := by rfl

/-- Basis secular sine integral `D_k^{[a, b]}(ρ, β) = ∫_a^b θ sin(k θ) |1 + ρ - cos θ|^β dθ`
from `(equa2-1)`. -/
def integThetaSin (k : ℕ) (a b ρ β : ℝ) : ℝ :=
  ∫ θ in a..b, θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β

theorem integThetaSin_def (k : ℕ) (a b ρ β : ℝ) :
    integThetaSin k a b ρ β = ∫ θ in a..b, θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β := by rfl

@[simp, grind =]
theorem integThetaSin_apply (k : ℕ) (a b ρ β : ℝ) :
    integThetaSin k a b ρ β = ∫ θ in a..b, θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ β := by rfl

theorem hasDerivAt_abs_rpow {y α : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ α) (α * |y| ^ α / y) y := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : (fun z : ℝ ↦ |z| ^ α) =ᶠ[𝓝 y] fun z : ℝ ↦ (-z) ^ α :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun z hz ↦ by
        dsimp only; rw [abs_of_neg hz]
    have hcomp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl (neg_pos.mpr hlt).ne')).comp y
      (hasDerivAt_id y).neg
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hlt, Real.rpow_sub (neg_pos.mpr hlt), Real.rpow_one]
    field_simp [hlt.ne]
  · have hev : (fun z : ℝ ↦ |z| ^ α) =ᶠ[𝓝 y] fun z : ℝ ↦ z ^ α :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun z hz ↦ by
        dsimp only; rw [abs_of_pos hz]
    have hd := Real.hasDerivAt_rpow_const (p := α) (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hgt, Real.rpow_sub hgt, Real.rpow_one]
    field_simp [hgt.ne]

theorem hasDerivAt_abs_unperturbedOrbit_rpow {ρ α θ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    HasDerivAt (fun t ↦ |unperturbedOrbit ρ t| ^ α)
      ((α * |unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) * sin θ) θ :=
  (hasDerivAt_abs_rpow (unperturbedOrbit_ne_zero hρ)).comp θ (hasDerivAt_unperturbedOrbit ρ θ)

theorem deriv_reducedPert1_eq {m : ℕ} {P₁ Qtilde₁ : TwoZoneTrigCoeffs} {α θ y : ℝ}
    (hy : y ≠ 0) :
    deriv (reducedPert1Plus m P₁ Qtilde₁ α θ) y =
      Qtilde₁.evalPlus m θ * (α * |y| ^ α / y) ∧
    deriv (reducedPert1Minus m P₁ Qtilde₁ α θ) y =
      Qtilde₁.evalMinus m θ * (α * |y| ^ α / y) := by
  have hd : HasDerivAt (fun z : ℝ ↦ |z| ^ α) (α * |y| ^ α / y) y := hasDerivAt_abs_rpow hy
  constructor
  · exact ((hasDerivAt_const y (P₁.evalPlus m θ)).add
      (hd.const_mul (Qtilde₁.evalPlus m θ))).congr_deriv (by simp) |>.deriv
  · exact ((hasDerivAt_const y (P₁.evalMinus m θ)).add
      (hd.const_mul (Qtilde₁.evalMinus m θ))).congr_deriv (by simp) |>.deriv

private lemma branch_y_mem {p : ℤ} (hp1 : p ≠ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x₀ : ℝ}
    (hx₀ : 0 < σ * x₀) : abelToReduced p x₀ ∈ reducedSignOfBranch p σ := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  have hx_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀
  have hy_eq : abelToReduced p x₀ = (σ ^ (1 - p) / (1 - (p : ℝ))) * |x₀| ^ (1 - p) := by
    rw [abelToReduced_apply]; conv_lhs => rw [x_eq_σ_mul_abs hσ hx₀, mul_zpow]
    ring
  have hpow : 0 < |x₀| ^ (1 - p) := zpow_pos (abs_pos.mpr hx_ne) _
  have hfac : σ ^ (1 - p) / (1 - (p : ℝ)) =
      ((1 - (p : ℝ)) * σ ^ (1 - p)) / (1 - (p : ℝ)) ^ 2 := by field_simp [h1p]
  rw [reducedSignOfBranch_def]; split_ifs with hpos
  · rw [mem_Ioi, hy_eq, hfac]; exact mul_pos (div_pos hpos (sq_pos_of_ne_zero h1p)) hpow
  · have hle : (1 - (p : ℝ)) * σ ^ (1 - p) < 0 := lt_of_le_of_ne (not_lt.mp hpos)
      (mul_ne_zero h1p (zpow_ne_zero _ (by rcases hσ with rfl | rfl <;> norm_num)))
    rw [mem_Iio, hy_eq, hfac]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hle (sq_pos_of_ne_zero h1p)) hpow

private lemma branch_xq_sub_p {p q : ℤ} (hp1 : p ≠ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x₀ : ℝ}
    (hx₀ : 0 < σ * x₀) :
    x₀ ^ (q - p) = branchScale p q σ * |abelToReduced p x₀| ^ alpha p q := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  have h1p_pos : 0 < |1 - (p : ℝ)| := abs_pos.mpr h1p
  have hx_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀
  have habs_pos : 0 < |x₀| := abs_pos.mpr hx_ne
  have hpow : |abelToReduced p x₀| = |1 - (p : ℝ)|⁻¹ * |x₀| ^ (1 - p) := by
    rw [abelToReduced_apply, abs_mul, abs_div, abs_one, one_div, abs_zpow]
  have hy_rpow : |abelToReduced p x₀| ^ alpha p q =
      |1 - (p : ℝ)| ^ (-alpha p q) * |x₀| ^ (q - p) := by
    rw [hpow, Real.mul_rpow (inv_nonneg.mpr h1p_pos.le) (zpow_nonneg habs_pos.le _),
      Real.inv_rpow h1p_pos.le, ← Real.rpow_neg h1p_pos.le, ← Real.rpow_intCast,
      ← Real.rpow_mul habs_pos.le, alpha_apply]
    rw [← Real.rpow_intCast |x₀| (q - p), Int.cast_sub]; congr 1
    push_cast; rw [mul_div_cancel₀ _ h1p]
  rw [branchScale_apply]; conv_lhs => rw [x_eq_σ_mul_abs hσ hx₀, mul_zpow]
  rw [hy_rpow]
  calc σ ^ (q - p) * |x₀| ^ (q - p)
      = σ ^ (q - p) * ((|1 - (p : ℝ)| ^ alpha p q * |1 - (p : ℝ)| ^ (-alpha p q)) *
          |x₀| ^ (q - p)) := by
          rw [← Real.rpow_add h1p_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ = σ ^ (q - p) * |1 - (p : ℝ)| ^ alpha p q *
          (|1 - (p : ℝ)| ^ (-alpha p q) * |x₀| ^ (q - p)) := by ring

private lemma hasDerivAt_reducedToAbel {p : ℤ} (hp1 : p ≠ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {y₀ : ℝ} (hy₀ : y₀ ∈ reducedSignOfBranch p σ) :
    HasDerivAt (reducedToAbel p σ) ((reducedToAbel p σ y₀) ^ p) y₀ := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  obtain ⟨hsgn, hy_ne⟩ := branch_abs_mul_eq hp1 hσ hy₀
  have hny_pos : 0 < |(1 - (p : ℝ)) * y₀| := abs_pos.mpr (mul_ne_zero h1p hy_ne)
  have hev : (fun z ↦ reducedToAbel p σ z) =ᶠ[𝓝 y₀]
      fun z ↦ σ * (σ ^ (1 - p) * ((1 - (p : ℝ)) * z)) ^ (1 / (1 - (p : ℝ))) := by
    filter_upwards [(isOpen_reducedSignOfBranch p σ).mem_nhds hy₀] with z hz
    rw [reducedToAbel_apply, (branch_abs_mul_eq hp1 hσ hz).1]
  have hlin : HasDerivAt (fun z ↦ σ ^ (1 - p) * ((1 - (p : ℝ)) * z))
      (σ ^ (1 - p) * (1 - (p : ℝ))) y₀ := by
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id y₀).const_mul (1 - (p : ℝ))).const_mul (σ ^ (1 - p))
  have hr := (Real.hasDerivAt_rpow_const (p := 1 / (1 - (p : ℝ)))
    (Or.inl (hsgn ▸ hny_pos).ne')).comp y₀ hlin
  refine ((hr.const_mul σ).congr_of_eventuallyEq hev).congr_deriv ?_
  have hσp : σ * σ ^ (1 - p) = σ ^ (2 - p) := by
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    rw [← zpow_one_add₀ hσ0]; congr 1; omega
  have hσ_p : σ ^ p * σ ^ (2 - p) = 1 := by
    rcases hσ with rfl | rfl
    · simp
    · rw [← zpow_add₀ (by norm_num)]; exact Even.neg_one_zpow ⟨1, by omega⟩
  have h1 : 1 / (1 - (p : ℝ)) - 1 = (p : ℝ) / (1 - (p : ℝ)) := by field_simp [h1p]; ring
  have hp_eq : (|(1 - (p : ℝ)) * y₀| ^ (1 / (1 - (p : ℝ)))) ^ p =
      |(1 - (p : ℝ)) * y₀| ^ ((p : ℝ) / (1 - (p : ℝ))) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hny_pos.le]
    congr 1; ring
  have hσ_eq : σ * σ ^ (1 - p) = σ ^ p := by
    calc σ * σ ^ (1 - p) = (σ ^ p * σ ^ (2 - p)) * (σ * σ ^ (1 - p)) := by rw [hσ_p, one_mul]
      _ = σ ^ p * (σ ^ (2 - p) * σ ^ (2 - p)) := by rw [hσp]; ring
      _ = σ ^ p := by rw [branch_σ_sq hσ, mul_one]
  rw [← hsgn, h1, reducedToAbel_apply, mul_zpow, hp_eq]
  calc σ * (1 / (1 - (p : ℝ)) * |(1 - (p : ℝ)) * y₀| ^ ((p : ℝ) / (1 - (p : ℝ))) *
        (σ ^ (1 - p) * (1 - (p : ℝ))))
      = (σ * σ ^ (1 - p)) * |(1 - (p : ℝ)) * y₀| ^ ((p : ℝ) / (1 - (p : ℝ))) := by
          field_simp [h1p]
    _ = σ ^ p * |(1 - (p : ℝ)) * y₀| ^ ((p : ℝ) / (1 - (p : ℝ))) := by rw [hσ_eq]

/-- ODE solution equivalence between `(equa1)` and `(equa3)` on any sign-definite branch
`(p, σ)`. -/
theorem isNonautODESolOn_abel_iff_reduced {p q : ℤ} (hp1 : p ≠ 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {m : ℕ} {P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs} {ε a b : ℝ} {x : ℝ → ℝ}
    (hx_sign : ∀ θ ∈ Icc a b, 0 < σ * x θ) :
    let Qtilde₁ := Q₁.scale (branchScale p q σ)
    let Qtilde₂ := Q₂.scale (branchScale p q σ)
    ODE.IsNonautODESolOn (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε) x (Icc a b) ↔
      ODE.IsNonautODESolOn (reducedZonePlus m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ε)
        (fun θ ↦ abelToReduced p (x θ)) (Icc a b) := by
  intro Qtilde₁ Qtilde₂
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  have hderiv_fwd : ∀ x₀ : ℝ, x₀ ≠ 0 → HasDerivAt (abelToReduced p) (x₀ ^ (-p)) x₀ :=
    fun x₀ hx₀ ↦ by
      have hd := (hasDerivAt_zpow (1 - p) x₀ (Or.inl hx₀)).const_mul (1 / (1 - (p : ℝ)))
      refine hd.congr_deriv ?_
      push_cast; rw [sub_sub_cancel_left]; field_simp [h1p]
  constructor
  · intro hsol θ hθ
    have hx_ne : x θ ≠ 0 := fun hx0 ↦ by have := hx_sign θ hθ; simp [hx0] at this
    have hc := (hderiv_fwd (x θ) hx_ne).comp_hasDerivWithinAt θ (hsol θ hθ)
    refine hc.congr_deriv ?_
    rw [abelZonePlus_apply, reducedZonePlus_apply, reducedPert1Plus_apply, reducedPert2Plus_apply,
      TwoZoneTrigCoeffs.scale_evalPlus, TwoZoneTrigCoeffs.scale_evalPlus]
    have hxp : x θ ^ (-p) * x θ ^ p = 1 := by rw [← zpow_add₀ hx_ne, neg_add_cancel, zpow_zero]
    have hxq : x θ ^ (-p) * x θ ^ q = x θ ^ (q - p) := by
      rw [← zpow_add₀ hx_ne]; congr 1; omega
    calc x θ ^ (-p) * ((sin θ + ε * P₁.evalPlus m θ + ε ^ 2 * P₂.evalPlus m θ) * x θ ^ p +
          (ε * Q₁.evalPlus m θ + ε ^ 2 * Q₂.evalPlus m θ) * x θ ^ q)
        = (sin θ + ε * P₁.evalPlus m θ + ε ^ 2 * P₂.evalPlus m θ) * (x θ ^ (-p) * x θ ^ p) +
          (ε * Q₁.evalPlus m θ + ε ^ 2 * Q₂.evalPlus m θ) * (x θ ^ (-p) * x θ ^ q) := by ring
      _ = sin θ + ε * (P₁.evalPlus m θ + branchScale p q σ * Q₁.evalPlus m θ *
            |abelToReduced p (x θ)| ^ alpha p q) +
          ε ^ 2 * (P₂.evalPlus m θ + branchScale p q σ * Q₂.evalPlus m θ *
            |abelToReduced p (x θ)| ^ alpha p q) := by
          rw [hxp, mul_one, hxq, branch_xq_sub_p hp1 hσ (hx_sign θ hθ)]; ring
  · intro hsol θ hθ
    have hc := (hasDerivAt_reducedToAbel hp1 hσ (branch_y_mem hp1 hσ (hx_sign θ hθ)))
      |>.comp_hasDerivWithinAt θ (hsol θ hθ)
    have heq : x =ᶠ[𝓝[Icc a b] θ] fun t ↦ reducedToAbel p σ (abelToReduced p (x t)) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (reducedToAbel_leftInverse hp1 hσ (hx_sign t ht)).symm
    refine (hc.congr_of_eventuallyEq heq
      (reducedToAbel_leftInverse hp1 hσ (hx_sign θ hθ)).symm).congr_deriv ?_
    have hx_ne : x θ ≠ 0 := fun hx0 ↦ by have := hx_sign θ hθ; simp [hx0] at this
    have hxq : x θ ^ p * x θ ^ (q - p) = x θ ^ q := by
      rw [← zpow_add₀ hx_ne]; congr 1; omega
    rw [reducedToAbel_leftInverse hp1 hσ (hx_sign θ hθ), abelZonePlus_apply,
      reducedZonePlus_apply, reducedPert1Plus_apply, reducedPert2Plus_apply,
      TwoZoneTrigCoeffs.scale_evalPlus, TwoZoneTrigCoeffs.scale_evalPlus]
    calc x θ ^ p * (sin θ + ε * (P₁.evalPlus m θ + branchScale p q σ * Q₁.evalPlus m θ *
            |abelToReduced p (x θ)| ^ alpha p q) +
          ε ^ 2 * (P₂.evalPlus m θ + branchScale p q σ * Q₂.evalPlus m θ *
            |abelToReduced p (x θ)| ^ alpha p q))
        = (sin θ + ε * P₁.evalPlus m θ + ε ^ 2 * P₂.evalPlus m θ) * x θ ^ p +
          (ε * Q₁.evalPlus m θ + ε ^ 2 * Q₂.evalPlus m θ) *
            (x θ ^ p * (branchScale p q σ * |abelToReduced p (x θ)| ^ alpha p q)) := by ring
      _ = _ := by rw [← branch_xq_sub_p hp1 hσ (hx_sign θ hθ), hxq]

/-- Minus-zone version of `isNonautODESolOn_abel_iff_reduced`. -/
theorem isNonautODESolOn_abel_minus_iff_reduced {p q : ℤ} (hp1 : p ≠ 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {m : ℕ} {P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs} {ε a b : ℝ} {x : ℝ → ℝ}
    (hx_sign : ∀ θ ∈ Icc a b, 0 < σ * x θ) :
    let Qtilde₁ := Q₁.scale (branchScale p q σ)
    let Qtilde₂ := Q₂.scale (branchScale p q σ)
    ODE.IsNonautODESolOn (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x (Icc a b) ↔
      ODE.IsNonautODESolOn (reducedZoneMinus m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ε)
        (fun θ ↦ abelToReduced p (x θ)) (Icc a b) := by
  intro Qtilde₁ Qtilde₂
  let P₁' : TwoZoneTrigCoeffs := ⟨P₁.aM, P₁.aP, P₁.bM, P₁.bP⟩
  let P₂' : TwoZoneTrigCoeffs := ⟨P₂.aM, P₂.aP, P₂.bM, P₂.bP⟩
  let Q₁' : TwoZoneTrigCoeffs := ⟨Q₁.aM, Q₁.aP, Q₁.bM, Q₁.bP⟩
  let Q₂' : TwoZoneTrigCoeffs := ⟨Q₂.aM, Q₂.aP, Q₂.bM, Q₂.bP⟩
  have hA : abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε = abelZonePlus m p q P₁' P₂' Q₁' Q₂' ε := by
    ext θ z
    simp only [abelZoneMinus_apply, abelZonePlus_apply, TwoZoneTrigCoeffs.evalMinus_apply,
      TwoZoneTrigCoeffs.evalPlus_apply, P₁', P₂', Q₁', Q₂']
  have hR : reducedZoneMinus m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ε =
      reducedZonePlus m P₁' P₂' (Q₁'.scale (branchScale p q σ))
        (Q₂'.scale (branchScale p q σ)) (alpha p q) ε := by
    ext θ z
    dsimp only [Qtilde₁, Qtilde₂, P₁', P₂', Q₁', Q₂']
    simp only [reducedZoneMinus_apply, reducedZonePlus_apply, reducedPert1Minus_apply,
      reducedPert1Plus_apply, reducedPert2Minus_apply, reducedPert2Plus_apply,
      TwoZoneTrigCoeffs.evalMinus_apply, TwoZoneTrigCoeffs.evalPlus_apply, TwoZoneTrigCoeffs.scale]
  rw [hA, hR]
  exact isNonautODESolOn_abel_iff_reduced hp1 hσ hx_sign

end BasisIntegralsAndEquiv

end Papers.arxiv_2603_25149

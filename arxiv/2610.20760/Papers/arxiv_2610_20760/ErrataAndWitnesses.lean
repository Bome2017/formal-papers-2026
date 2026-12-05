module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Feroz Siddique, "Characterizations in terms of Generalized Inverses", arXiv:2610.20760,
https://arxiv.org/abs/2610.20760. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.RingTheory.UnimodularRow.SemisimpleStableRange
public import Papers.arxiv_2610_20760.AnnihilatorStability
public import Papers.arxiv_2610_20760.UnitExchangeAndUnitClean
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

This module provides:

1. **Counterexample 1 — Corollary 13 (`Outer_Inverses.tex`, line 489)**: in `R := ℤ`, taking
   `a = 2`, the outer-inverse set `outerInverses (2 : ℤ)` is `{0}`, so every outer inverse of `2`
   is unit-regular, yet `2` is neither von Neumann regular nor unit-regular.
2. **Counterexample 2 — Lemma 28 (`Outer_Inverses.tex`, line 812)**: in
   `R := Matrix (Fin 3) (Fin 3) ℚ`, taking `a = E_{0, 0} + E_{1, 2}` and
   `x = z = E_{0, 0} + E_{2, 1}`, we have `IsVonNeumannRegularElem a`, `z ∈ innerInverses a`,
   `x ∈ outerInverses a`, and `1 - a * x ∈ (1 - a) R` with nonempty complementary outer-inverse
   fiber, yet for every `r ∈ ann_r(1 - a) ∩ R (1 - a * x)`, the element
   `(1 - a * z) + r * (1 - a * x)` fails `a * x + (1 - a) * y = 1` (at entry `(1, 2)`).
3. **Counterexample 3 — Proposition 34(iv) (`Outer_Inverses.tex`, line 990)**: in `R := ℤ`, taking
   `a = 3`, `1 - a = -2` is unit-exchange (`IsLeftUnitExchangeElem (1 - (3 : ℤ))`), whereas
   `a = 3` is not unit-exchange (`¬ IsLeftUnitExchangeElem (3 : ℤ)`).
4. **Joint non-vacuity witnesses**:
   - On `ℚ`: instances of `IsAntiRegularRing ℚ`, `IsLeftASRing ℚ`, `IsRightASRing ℚ`,
     `IsLeftUGRing ℚ`, `IsRightUGRing ℚ`, and `IsPartiallyUnitRegularRing ℚ`.
   - On the noncommutative ring `Matrix (Fin 2) (Fin 2) ℚ`: instances of
     `IsAntiRegularRing (Matrix (Fin 2) (Fin 2) ℚ)` and
     `IsPartiallyUnitRegularRing (Matrix (Fin 2) (Fin 2) ℚ)`, together with a concrete
     non-idempotent non-unit witness `diag(2, 0)` that is left/right unit-exchange and unit-clean.
-/

public section

namespace Papers.arxiv_2610_20760

/-! ### 1. Counterexample to Corollary 13 (`Outer_Inverses.tex`, line 489) -/

section ErratumCorollaryOuter

/-- Every outer inverse of `2` in `ℤ` is `0`. -/
theorem outerInverses_two_int_subset_singleton :
    outerInverses (2 : ℤ) ⊆ {(0 : ℤ)} := by
  intro x hx
  rw [mem_outerInverses_iff, isOuterInverse_iff] at hx
  have hmul : x * (2 * x - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with rfl | h2
  · rfl
  · omega

/-- Every outer inverse of `2` in `ℤ` is unit-regular, even though `2` is not unit-regular. -/
theorem forall_mem_outerInverses_two_int_isUnitRegularElem :
    ∀ x ∈ outerInverses (2 : ℤ), Monoid.IsUnitRegularElem x := by
  intro x hx
  rcases outerInverses_two_int_subset_singleton hx with rfl
  exact IsIdempotentElem.zero.isUnitRegularElem

/-- `2` is not unit-regular in `ℤ`. -/
theorem not_isUnitRegularElem_two_int : ¬ Monoid.IsUnitRegularElem (2 : ℤ) := by
  rintro ⟨u, hu⟩
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp at hu

end ErratumCorollaryOuter

/-! ### 2. Counterexample to Lemma 28 (`Outer_Inverses.tex`, line 812) -/

section ErratumOuterInverse

/-- Counterexample matrix `a = E_{0, 0} + E_{1, 2}` in `Matrix (Fin 3) (Fin 3) ℚ`. -/
def errataOuterInverseA : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.single 0 0 1 + Matrix.single 1 2 1

/-- Definitional equality for `errataOuterInverseA`. -/
theorem errataOuterInverseA_def :
    errataOuterInverseA = Matrix.single 0 0 1 + Matrix.single 1 2 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entry evaluation for `errataOuterInverseA`. -/
@[simp, grind =]
theorem errataOuterInverseA_apply (i j : Fin 3) :
    errataOuterInverseA i j =
      (if i = 0 ∧ j = 0 then 1 else 0) + (if i = 1 ∧ j = 2 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Inner and outer inverse `z = E_{0, 0} + E_{2, 1}` of `errataOuterInverseA`. -/
def errataOuterInverseZ : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.single 0 0 1 + Matrix.single 2 1 1

/-- Definitional equality for `errataOuterInverseZ`. -/
theorem errataOuterInverseZ_def :
    errataOuterInverseZ = Matrix.single 0 0 1 + Matrix.single 2 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entry evaluation for `errataOuterInverseZ`. -/
@[simp, grind =]
theorem errataOuterInverseZ_apply (i j : Fin 3) :
    errataOuterInverseZ i j =
      (if i = 0 ∧ j = 0 then 1 else 0) + (if i = 2 ∧ j = 1 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `errataOuterInverseZ` is an inner inverse of `errataOuterInverseA`. -/
theorem errataOuterInverseZ_mem_innerInverses :
    errataOuterInverseZ ∈ innerInverses errataOuterInverseA := by
  rw [mem_innerInverses_iff, isInnerInverse_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `errataOuterInverseA` is von Neumann regular. -/
theorem isVonNeumannRegularElem_errataOuterInverseA :
    IsVonNeumannRegularElem errataOuterInverseA :=
  ⟨errataOuterInverseZ, errataOuterInverseZ_mem_innerInverses⟩

/-- `errataOuterInverseZ` is also an outer inverse of `errataOuterInverseA`. -/
theorem errataOuterInverseZ_mem_outerInverses :
    errataOuterInverseZ ∈ outerInverses errataOuterInverseA := by
  rw [mem_outerInverses_iff, isOuterInverse_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `1 - a * x` belongs to the right ideal `(1 - a) R` for `a = errataOuterInverseA` and
`x = errataOuterInverseZ`. -/
theorem one_sub_errataOuterInverse_mul_mem_span_right :
    1 - errataOuterInverseA * errataOuterInverseZ ∈
      Submodule.span (Matrix (Fin 3) (Fin 3) ℚ)ᵐᵒᵖ ({1 - errataOuterInverseA} :
        Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  rw [mem_span_singleton_right_iff]
  refine ⟨Matrix.single 1 2 1 + Matrix.single 2 2 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]

/-- There exists `y ∈ outerInverses (1 - a)` such that `a * x + (1 - a) * y = 1`. -/
theorem exists_mem_outerInverses_one_sub_errataOuterInverse :
    ∃ y ∈ outerInverses (1 - errataOuterInverseA),
      errataOuterInverseA * errataOuterInverseZ + (1 - errataOuterInverseA) * y = 1 := by
  refine ⟨Matrix.single 1 2 1 + Matrix.single 2 2 1, ?_, ?_⟩
  · rw [mem_outerInverses_iff, isOuterInverse_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]

/-- Counterexample to Lemma 28 (`Outer_Inverses.tex`, line 812): for every
`r ∈ ann_r(1 - a) ∩ R (1 - a * x)`, the element `y_r = (1 - a * z) + r * (1 - a * x)` does not
satisfy `a * x + (1 - a) * y_r = 1`. -/
theorem errataOuterInverse_formula_not_mem
    {r : Matrix (Fin 3) (Fin 3) ℚ}
    (hr : r ∈ (Ring.elemRightAnnihilator (1 - errataOuterInverseA) :
        Set (Matrix (Fin 3) (Fin 3) ℚ)) ∩
      (Ideal.span ({1 - errataOuterInverseA * errataOuterInverseZ} :
        Set (Matrix (Fin 3) (Fin 3) ℚ)) : Set (Matrix (Fin 3) (Fin 3) ℚ))) :
    ¬ (errataOuterInverseA * errataOuterInverseZ +
        (1 - errataOuterInverseA) *
          ((1 - errataOuterInverseA * errataOuterInverseZ) +
            r * (1 - errataOuterInverseA * errataOuterInverseZ)) = 1) := by
  have hr_ann : (1 - errataOuterInverseA) * r = 0 :=
    Ring.mem_rightAnnihilator_iff.mp hr.1
  have hr22 : r 2 2 = 0 := by
    have h := congrFun (congrFun hr_ann 2) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hr12 : r 1 2 = 0 := by
    have h := congrFun (congrFun hr_ann 1) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, hr22] using h
  intro hsum
  have h12 := congrFun (congrFun hsum 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, hr12, hr22] at h12

end ErratumOuterInverse

/-! ### 3. Counterexample to Proposition 34(iv) (`Outer_Inverses.tex`, line 990) -/

section ErratumUnitExchangeOneSub

/-- In `ℤ`, `1 - 3 = -2` is left unit-exchange (with `e = 0` and `u = -1`). -/
theorem isLeftUnitExchangeElem_one_sub_three_int :
    IsLeftUnitExchangeElem (1 - (3 : ℤ)) := by
  rw [isLeftUnitExchangeElem_iff]
  refine ⟨0, -1, IsIdempotentElem.zero, isUnit_one.neg, ?_, ?_⟩
  · simp
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨-1, by norm_num⟩

/-- In `ℤ`, `3` is not left unit-exchange. -/
theorem not_isLeftUnitExchangeElem_three_int :
    ¬ IsLeftUnitExchangeElem (3 : ℤ) := by
  rw [isLeftUnitExchangeElem_iff]
  rintro ⟨e, u, he, hu, he1, he2⟩
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton'] at he1 he2
  rcases he1 with ⟨r, hr⟩
  rcases he2 with ⟨s, hs⟩
  have he_cases : e = 0 ∨ e = 1 := by
    have hmul : e * (e - 1) = 0 := by
      have heq : e * e = e := he.eq
      linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hu with ⟨uUnit, rfl⟩
  rcases he_cases with rfl | rfl
  · rcases Int.units_eq_one_or uUnit with rfl | rfl <;> simp at hs <;> omega
  · omega

end ErratumUnitExchangeOneSub

/-! ### 4. Joint Non-Vacuity Witnesses on `ℚ` and `Matrix (Fin 2) (Fin 2) ℚ` -/

section NonVacuityWitnesses

/-- `ℚ` is an anti-regular ring. -/
theorem isAntiRegularRing_rat : IsAntiRegularRing ℚ := inferInstance

/-- `ℚ` is a left annihilator-stable ring. -/
theorem isLeftASRing_rat : IsLeftASRing ℚ where
  isLeftASElem a := by
    rw [isLeftASElem_iff]
    intro b htop
    by_cases ha : a = 0
    · subst ha
      have hbot : Ideal.span ({(0 : ℚ)} : Set ℚ) = ⊥ := Ideal.span_singleton_eq_bot.mpr rfl
      rw [hbot, bot_sup_eq, Submodule.eq_top_iff'] at htop
      have hb0 : b = 0 := by
        have h1 := htop 1
        rw [Ring.mem_leftAnnihilator_iff, one_mul] at h1
        exact h1
      refine ⟨1, isUnit_one, ?_⟩
      rw [Ring.mem_leftAnnihilator_iff, hb0, mul_zero]
    · refine ⟨a, Ne.isUnit ha, ?_⟩
      rw [Ring.mem_leftAnnihilator_iff, sub_self, zero_mul]

/-- `ℚ` is a right annihilator-stable ring. -/
theorem isRightASRing_rat : IsRightASRing ℚ where
  isRightASElem a := by
    rw [isRightASElem_iff]
    intro b htop
    by_cases ha : a = 0
    · subst ha
      have hbot : Submodule.span ℚᵐᵒᵖ ({(0 : ℚ)} : Set ℚ) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        rcases mem_span_singleton_right_iff.mp hx with ⟨r, rfl⟩
        exact zero_mul r
      rw [hbot, bot_sup_eq, Submodule.eq_top_iff'] at htop
      have hb0 : b = 0 := by
        have h1 := htop 1
        rw [Ring.mem_rightAnnihilator_iff, mul_one] at h1
        exact h1
      refine ⟨1, isUnit_one, ?_⟩
      rw [Ring.mem_rightAnnihilator_iff, hb0, zero_mul]
    · refine ⟨a, Ne.isUnit ha, ?_⟩
      rw [Ring.mem_rightAnnihilator_iff, sub_self, mul_zero]

/-- `ℚ` is a left uniquely generated ring. -/
theorem isLeftUGRing_rat : IsLeftUGRing ℚ :=
  (isLeftASRing_iff_isLeftUGRing (R := ℚ)).mp isLeftASRing_rat

/-- `ℚ` is a right uniquely generated ring. -/
theorem isRightUGRing_rat : IsRightUGRing ℚ :=
  (isRightASRing_iff_isRightUGRing (R := ℚ)).mp isRightASRing_rat

/-- `ℚ` is a partially unit-regular ring. -/
theorem isPartiallyUnitRegularRing_rat : IsPartiallyUnitRegularRing ℚ where
  isUnitRegularElem_of_isVonNeumannRegularElem a _ := by
    by_cases ha : a = 0
    · subst ha
      exact IsIdempotentElem.zero.isUnitRegularElem
    · exact (Ne.isUnit ha).isUnitRegularElem

/-- Every ring with Bass stable range one is partially unit-regular. -/
private lemma isPartiallyUnitRegularRing_of_hasStableRangeOne {R : Type*} [Ring R]
    [Ring.HasStableRangeOne R] : IsPartiallyUnitRegularRing R where
  isUnitRegularElem_of_isVonNeumannRegularElem a ha := by
    rcases ha with ⟨z, hz⟩
    have haza : a * z * a = a := isInnerInverse_iff.mp hz
    have h1 : z * a + (1 - z * a) = 1 := add_sub_cancel (z * a) 1
    obtain ⟨y, u, hu⟩ := Ring.HasStableRangeOne.exists_isUnit_add_mul h1
    have huza : (u : R) * (z * a) = a := by
      rw [hu]
      calc
        (a + y * (1 - z * a)) * (z * a)
          = a * z * a + y * (z * a - z * (a * z * a)) := by noncomm_ring
        _ = a := by rw [haza, sub_self, mul_zero, add_zero]
    refine ⟨u⁻¹, ?_⟩
    calc
      a * (↑u⁻¹ : R) * a = a * ((↑u⁻¹ : R) * a) := mul_assoc a (↑u⁻¹ : R) a
      _ = a * ((↑u⁻¹ : R) * ((u : R) * (z * a))) := by rw [huza]
      _ = a * (((↑u⁻¹ : R) * (u : R)) * (z * a)) := by simp only [mul_assoc]
      _ = a * z * a := by rw [u.inv_mul, one_mul, mul_assoc]
      _ = a := haza

/-- The noncommutative matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is anti-regular. -/
theorem isAntiRegularRing_matrix_fin_two_rat :
    IsAntiRegularRing (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance

/-- The noncommutative matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is partially unit-regular. -/
theorem isPartiallyUnitRegularRing_matrix_fin_two_rat :
    IsPartiallyUnitRegularRing (Matrix (Fin 2) (Fin 2) ℚ) := by
  let _ : Ring.HasStableRangeOne (Matrix (Fin 2) (Fin 2) ℚ) :=
    Ring.hasStableRangeOne_matrix_fin_two_rat
  exact isPartiallyUnitRegularRing_of_hasStableRangeOne

/-- Non-idempotent, non-unit witness matrix `diag(2, 0)` in `Matrix (Fin 2) (Fin 2) ℚ`. -/
def nonIdemNonUnitWitness : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 0

/-- Definitional equality for `nonIdemNonUnitWitness`. -/
theorem nonIdemNonUnitWitness_def :
    nonIdemNonUnitWitness =
      Matrix.of (fun | (0 : Fin 2), (0 : Fin 2) => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entry evaluation for `nonIdemNonUnitWitness`. -/
@[simp, grind =]
theorem nonIdemNonUnitWitness_apply (i j : Fin 2) :
    nonIdemNonUnitWitness i j = if i = 0 ∧ j = 0 then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `nonIdemNonUnitWitness` is not idempotent. -/
theorem not_isIdempotentElem_nonIdemNonUnitWitness :
    ¬ IsIdempotentElem nonIdemNonUnitWitness := by
  intro h
  have h00 := congrFun (congrFun h.eq 0) 0
  simp [Matrix.mul_apply] at h00

/-- `nonIdemNonUnitWitness` is not a unit. -/
theorem not_isUnit_nonIdemNonUnitWitness :
    ¬ IsUnit nonIdemNonUnitWitness := by
  intro hu
  have hdet : IsUnit nonIdemNonUnitWitness.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hdet0 : nonIdemNonUnitWitness.det = 0 := by
    rw [Matrix.det_fin_two]
    simp
  rw [hdet0] at hdet
  exact not_isUnit_zero hdet

/-- `nonIdemNonUnitWitness` is unit-clean (hence also left and right unit-exchange). -/
theorem isUnitCleanElem_nonIdemNonUnitWitness :
    IsUnitCleanElem nonIdemNonUnitWitness := by
  rw [isUnitCleanElem_iff]
  let u : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun | 0, 0 => 3 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  let uInv : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun | 0, 0 => 1 / 3 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  have hu : IsUnit u := by
    refine ⟨⟨u, uInv, ?_, ?_⟩, rfl⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [u, uInv, Matrix.mul_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [u, uInv, Matrix.mul_apply]
  refine ⟨1, u, -1, IsIdempotentElem.one, hu, isUnit_one.neg, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u]; norm_num

/-- `nonIdemNonUnitWitness` is left and right unit-exchange. -/
theorem isLeftUnitExchangeElem_nonIdemNonUnitWitness :
    IsLeftUnitExchangeElem nonIdemNonUnitWitness ∧
      IsRightUnitExchangeElem nonIdemNonUnitWitness := by
  have hlu : IsLeftUnitExchangeElem nonIdemNonUnitWitness := by
    rw [isLeftUnitExchangeElem_iff]
    let u : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1
    have hu : IsUnit u := by
      refine ⟨⟨u, u, ?_, ?_⟩, rfl⟩ <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_apply])
    refine ⟨0, u, IsIdempotentElem.zero, hu, ?_, ?_⟩
    · simp
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
      refine ⟨1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u]; norm_num
  exact ⟨hlu, (isLeftUnitExchangeElem_iff_isRightUnitExchangeElem _).mp hlu⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_20760

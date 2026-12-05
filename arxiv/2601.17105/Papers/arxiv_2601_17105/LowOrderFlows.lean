module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "A Lorentzian
   SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields", arXiv:2601.17105
   (v1), https://arxiv.org/abs/2601.17105. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17105.KPHierarchy

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Low-Order Flows: Noncommutative KdV, KP-II, and Boussinesq Equations

This module formalizes Section 3.4 of Jean-Pierre Magnot, *"A Lorentzian
SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields"* (`arXiv:2601.17105v1`),
under standard Lean axioms:

1. **Low-order Lax expansions and noncommutative KdV (`Section 3.4.1`, `\eqref{eq:nc-KdV}`)**:
   - Two-term KP Lax ansatz `twoTermLax U = D + U D⁻¹`, exact second and third Zakharov--Shabat
     generators `B₂ = D² + 2 U` and `B₃ = D³ + 3 D U = D³ + 3 U D + 3 D(U)`, and the exact
     commutator identity
     `[B₃, L] = (D³(U) + 3 (U D(U) + D(U) U)) D⁻¹`.
   - Equivalence of the third KP Lax flow `∂_{t_3} L = [B₃, L]` with the noncommutative KdV
     equation `ncKdVFlow d U`, and its specialization to classical scalar/commutative KdV
     `d U = D³(U) + 6 U D(U)`.
2. **Noncommutative KP-II and Boussinesq compatibility systems
   (`Sections 3.4.2–3.4.3`, `\eqref{eq:nc-KP2}`, `\eqref{eq:nc-Boussinesq}`)**:
   - Exact Zakharov--Shabat zero-curvature compatibility `[∂_{t_2} - B₂, ∂_{t_3} - B₃] = 0` for
     `B₂ = D² + 2 U` and `B₃ = D³ + 3 U D + 3 W`, deriving the noncommutative KP-II elimination
     equation `ncKP2_elim_eq`, its commutative reduction `ncKP2_elim_eq_of_commute`, the
     3-reduction identity `kpGenerator_two_comm_self_of_negPart_cube_eq_zero`, and the stationary
     Boussinesq reduction `ncBoussinesq_of_stationary`.

## Main declarations

* `twoTermLax`, `isKPLaxOperator_twoTermLax`, `kpGenerator_twoTermLax_one`,
  `kpGenerator_twoTermLax_two`, `kpGenerator_two_comm_twoTermLax`, `ncKdVFlow`,
  `laxFlow_twoTermLax_iff_ncKdVFlow`, `ncKdVFlow_iff_of_commute`
* `zsGeneratorTwo`, `zsGeneratorThree`, `zsGeneratorTwo_comm_zsGeneratorThree`,
  `SatisfiesNCKP2`, `ncKP2_elim_eq`, `ncKP2_elim_eq_of_commute`,
  `kpGenerator_two_comm_self_of_negPart_cube_eq_zero`, `ncBoussinesq_of_stationary`

## Source correspondence

* `main_1_.tex`:
  - Section 3.4.1 (lines 491–518, `\eqref{eq:nc-KdV}`): `twoTermLax`, `kpGenerator_twoTermLax_two`,
    `kpGenerator_two_comm_twoTermLax`, `ncKdVFlow`, `laxFlow_twoTermLax_iff_ncKdVFlow`,
    `ncKdVFlow_iff_of_commute`.
  - Section 3.4.2 (lines 519–536, `\eqref{eq:nc-KP2}`): `zsGeneratorTwo`, `zsGeneratorThree`,
    `zsGeneratorTwo_comm_zsGeneratorThree`, `SatisfiesNCKP2`, `ncKP2_elim_eq`,
    `ncKP2_elim_eq_of_commute`.
  - Section 3.4.3 (lines 537–549, `\eqref{eq:nc-Boussinesq}`):
    `kpGenerator_two_comm_self_of_negPart_cube_eq_zero`, `ncBoussinesq_of_stationary`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2601_17105

open PseudoDiffOp

/-! ### 1. Low-Order Lax Expansions and Noncommutative KdV (`Section 3.4.1`) -/

section LowOrderKdV

variable {A : Type*} [Ring A] {D : RingDerivation A}

/-- Two-term KP Lax operator `L = D + U D⁻¹` (`Section 3.4.1`, `Section 7.1`). -/
noncomputable def twoTermLax (U : A) : PseudoDiffOp D :=
  dPow 1 + ofCoeff U * dPow (-1)

theorem twoTermLax_def (U : A) :
    twoTermLax (D := D) U = dPow 1 + ofCoeff U * dPow (-1) :=
  rfl

@[simp]
theorem coeff_twoTermLax (U : A) (k : ℤ) :
    (twoTermLax (D := D) U).coeff k = if k = 1 then 1 else if k = -1 then U else 0 := by
  simp only [twoTermLax, coeff_add, coeff_dPow, coeff_mul_dPow, coeff_ofCoeff]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · by_cases hkm1 : k = -1
    · subst hkm1; simp
    · simp [hk1, hkm1, show k + 1 ≠ 0 by omega]

/-- `twoTermLax U` is a KP-type Lax operator (`IsKPLaxOperator`). -/
theorem isKPLaxOperator_twoTermLax (U : A) : IsKPLaxOperator (twoTermLax (D := D) U) := by
  refine ⟨by simp, fun k hk ↦ ?_⟩
  simp [ne_of_gt hk, show k ≠ -1 by omega]

theorem ofCoeff_nsmul (n : ℕ) (a : A) :
    ofCoeff (D := D) (n • a) = n • ofCoeff a := by
  ext k
  simp only [coeff_ofCoeff, coeff_nsmul]
  split_ifs <;> simp

/-- Left multiplication of `ofCoeff U * dPow (-1)` by `D = dPow 1`:
`D * (U D⁻¹) = U + D(U) D⁻¹`. -/
theorem dPow_one_mul_ofCoeff_mul_dPow_neg_one (U : A) :
    dPow (D := D) 1 * (ofCoeff U * dPow (-1)) = ofCoeff U + ofCoeff (D U) * dPow (-1) := by
  calc
    dPow (D := D) 1 * (ofCoeff U * dPow (-1))
        = (dPow 1 * ofCoeff U) * dPow (-1) := (_root_.mul_assoc _ _ _).symm
    _ = (ofCoeff U * dPow 1 + ofCoeff (D U)) * dPow (-1) := by rw [dPow_one_mul_ofCoeff]
    _ = ofCoeff U * (dPow 1 * dPow (-1)) + ofCoeff (D U) * dPow (-1) := by
        rw [_root_.add_mul, _root_.mul_assoc]
    _ = ofCoeff U + ofCoeff (D U) * dPow (-1) := by rw [dPow_mul_dPow_neg, _root_.mul_one]

/-- Left multiplication of `ofCoeff U * dPow (-1)` by `D² = dPow 2`:
`D² * (U D⁻¹) = U D + 2 D(U) + D²(U) D⁻¹`. -/
theorem dPow_two_mul_ofCoeff_mul_dPow_neg_one (U : A) :
    dPow (D := D) 2 * (ofCoeff U * dPow (-1)) =
      ofCoeff U * dPow 1 + ofCoeff (2 • D U) + ofCoeff ((D^[2]) U) * dPow (-1) := by
  have hd2 : dPow (D := D) 2 = dPow 1 * dPow 1 := dPow_add 1 1
  calc
    dPow (D := D) 2 * (ofCoeff U * dPow (-1))
        = dPow 1 * (dPow 1 * (ofCoeff U * dPow (-1))) := by rw [hd2, _root_.mul_assoc]
    _ = dPow 1 * (ofCoeff U + ofCoeff (D U) * dPow (-1)) := by
        rw [dPow_one_mul_ofCoeff_mul_dPow_neg_one]
    _ = dPow 1 * ofCoeff U + dPow 1 * (ofCoeff (D U) * dPow (-1)) := _root_.mul_add _ _ _
    _ = (ofCoeff U * dPow 1 + ofCoeff (D U)) +
          (ofCoeff (D U) + ofCoeff (D (D U)) * dPow (-1)) := by
        rw [dPow_one_mul_ofCoeff, dPow_one_mul_ofCoeff_mul_dPow_neg_one]
    _ = ofCoeff U * dPow 1 + ofCoeff (2 • D U) + ofCoeff ((D^[2]) U) * dPow (-1) := by
        rw [two_nsmul, ofCoeff_add]
        change ofCoeff U * dPow 1 + ofCoeff (D U) +
          (ofCoeff (D U) + ofCoeff ((D^[2]) U) * dPow (-1)) =
          ofCoeff U * dPow 1 + (ofCoeff (D U) + ofCoeff (D U)) +
            ofCoeff ((D^[2]) U) * dPow (-1)
        abel

/-- Left multiplication of `ofCoeff U * dPow (-1)` by `D³ = dPow 3`:
`D³ * (U D⁻¹) = U D² + 3 D(U) D + 3 D²(U) + D³(U) D⁻¹`. -/
theorem dPow_three_mul_ofCoeff_mul_dPow_neg_one (U : A) :
    dPow (D := D) 3 * (ofCoeff U * dPow (-1)) =
      ofCoeff U * dPow 2 + ofCoeff (3 • D U) * dPow 1 + ofCoeff (3 • (D^[2]) U) +
        ofCoeff ((D^[3]) U) * dPow (-1) := by
  have hd3 : dPow (D := D) 3 = dPow 1 * dPow 2 := dPow_add 1 2
  calc
    dPow (D := D) 3 * (ofCoeff U * dPow (-1))
        = dPow 1 * (dPow 2 * (ofCoeff U * dPow (-1))) := by rw [hd3, _root_.mul_assoc]
    _ = dPow 1 * (ofCoeff U * dPow 1 + ofCoeff (2 • D U) + ofCoeff ((D^[2]) U) * dPow (-1)) := by
        rw [dPow_two_mul_ofCoeff_mul_dPow_neg_one]
    _ = (dPow 1 * ofCoeff U) * dPow 1 + dPow 1 * ofCoeff (2 • D U) +
          dPow 1 * (ofCoeff ((D^[2]) U) * dPow (-1)) := by
        rw [_root_.mul_add, _root_.mul_add, _root_.mul_assoc]
    _ = (ofCoeff U * dPow 1 + ofCoeff (D U)) * dPow 1 +
          (ofCoeff (2 • D U) * dPow 1 + ofCoeff (D (2 • D U))) +
          (ofCoeff ((D^[2]) U) + ofCoeff (D ((D^[2]) U)) * dPow (-1)) := by
        rw [dPow_one_mul_ofCoeff, dPow_one_mul_ofCoeff, dPow_one_mul_ofCoeff_mul_dPow_neg_one]
    _ = ofCoeff U * (dPow 1 * dPow 1) +
          (ofCoeff (D U) + ofCoeff (2 • D U)) * dPow 1 +
          (ofCoeff (2 • (D^[2]) U) + ofCoeff ((D^[2]) U)) +
          ofCoeff ((D^[3]) U) * dPow (-1) := by
        rw [_root_.add_mul, _root_.add_mul, _root_.mul_assoc, map_nsmul D 2 (D U),
          ← Function.iterate_succ_apply' D 2 U]
        change ofCoeff U * (dPow 1 * dPow 1) + ofCoeff (D U) * dPow 1 +
          (ofCoeff (2 • D U) * dPow 1 + ofCoeff (2 • (D^[2]) U)) +
          (ofCoeff ((D^[2]) U) + ofCoeff ((D^[3]) U) * dPow (-1)) = _
        abel
    _ = ofCoeff U * dPow 2 + ofCoeff (3 • D U) * dPow 1 + ofCoeff (3 • (D^[2]) U) +
          ofCoeff ((D^[3]) U) * dPow (-1) := by
        rw [← dPow_add 1 1, ← ofCoeff_add, ← ofCoeff_add, ← succ_nsmul', ← succ_nsmul]
        rfl

private theorem posPart_ofCoeff_mul_dPow_neg_one_mul_ofCoeff_mul_dPow_one (U V : A) :
    PseudoDiffOp.posPart ((ofCoeff (D := D) U * dPow (-1)) * (ofCoeff V * dPow 1)) =
      ofCoeff (U * V) := by
  ext k
  rw [coeff_posPart]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [le_refl, ↓reduceIte, coeff_ofCoeff]
    have hP : ∀ r : ℤ, (-1 : ℤ) < r → (ofCoeff (D := D) U * dPow (-1)).coeff r = 0 := by
      intro r hr
      simp [coeff_mul_dPow, coeff_ofCoeff, show r + 1 ≠ 0 by omega]
    have hQ : ∀ s : ℤ, (1 : ℤ) < s → (ofCoeff (D := D) V * dPow 1).coeff s = 0 := by
      intro s hs
      simp [coeff_mul_dPow, coeff_ofCoeff, show s - 1 ≠ 0 by omega]
    rw [coeff_mul_eq _ _ hP hQ 0]
    simp [Finset.Icc_self, coeff_mul_dPow]
  · by_cases hk_pos : 0 < k
    · simp only [le_of_lt hk_pos, ↓reduceIte, coeff_ofCoeff, hk0]
      have hP : ∀ r : ℤ, (-1 : ℤ) < r → (ofCoeff (D := D) U * dPow (-1)).coeff r = 0 := by
        intro r hr
        simp [coeff_mul_dPow, coeff_ofCoeff, show r + 1 ≠ 0 by omega]
      have hQ : ∀ s : ℤ, (1 : ℤ) < s → (ofCoeff (D := D) V * dPow 1).coeff s = 0 := by
        intro s hs
        simp [coeff_mul_dPow, coeff_ofCoeff, show s - 1 ≠ 0 by omega]
      exact coeff_mul_bddAbove _ _ hP hQ (by omega)
    · simp [show ¬ (0 ≤ k) by omega, hk0]

private theorem posPart_ofCoeff_mul_dPow_neg_one_mul_ofCoeff (U V : A) :
    PseudoDiffOp.posPart ((ofCoeff (D := D) U * dPow (-1)) * ofCoeff V) = 0 := by
  ext k
  rw [coeff_posPart, coeff_zero]
  by_cases hk0 : 0 ≤ k
  · simp only [hk0, ↓reduceIte]
    have hP : ∀ r : ℤ, (-1 : ℤ) < r → (ofCoeff (D := D) U * dPow (-1)).coeff r = 0 := by
      intro r hr
      simp [coeff_mul_dPow, coeff_ofCoeff, show r + 1 ≠ 0 by omega]
    have hQ : ∀ s : ℤ, (0 : ℤ) < s → (ofCoeff (D := D) V).coeff s = 0 := by
      intro s hs
      simp [coeff_ofCoeff, show s ≠ 0 by omega]
    exact coeff_mul_bddAbove _ _ hP hQ (by omega)
  · simp [hk0]

/-- Expansion of `L ^ 2` for `L = D + U D⁻¹`:
`L ^ 2 = D ^ 2 + 2 • U + D(U) D⁻¹ + (U D⁻¹) ^ 2`. -/
theorem twoTermLax_sq (U : A) :
    twoTermLax (D := D) U ^ 2 =
      dPow 2 + ofCoeff (2 • U) + ofCoeff (D U) * dPow (-1) +
        (ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1)) := by
  have hd2 : dPow (D := D) 1 * dPow 1 = dPow 2 := (dPow_add 1 1).symm
  calc
    twoTermLax (D := D) U ^ 2
        = dPow 1 * dPow 1 + dPow 1 * (ofCoeff U * dPow (-1)) +
            ofCoeff U * (dPow (-1) * dPow 1) +
            (ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1)) := by
          rw [sq, twoTermLax_def]
          noncomm_ring
    _ = dPow 2 + (ofCoeff U + ofCoeff (D U) * dPow (-1)) + ofCoeff U +
          (ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1)) := by
          rw [hd2, dPow_one_mul_ofCoeff_mul_dPow_neg_one, dPow_neg_mul_dPow, _root_.mul_one]
    _ = dPow 2 + ofCoeff (2 • U) + ofCoeff (D U) * dPow (-1) +
          (ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1)) := by
          rw [two_nsmul, ofCoeff_add]
          abel

/-- The second Zakharov--Shabat generator `B₂ = (L^2)_+` for `L = D + U D⁻¹` is `D² + 2 U`
(`Section 3.4`). -/
theorem kpGenerator_twoTermLax_one (U : A) :
    kpGenerator (twoTermLax (D := D) U) 1 = dPow 2 + ofCoeff (2 • U) := by
  have hneg :
      PseudoDiffOp.negPart (ofCoeff (D := D) U * dPow (-1)) = ofCoeff U * dPow (-1) := by
    ext k
    rw [coeff_negPart, coeff_mul_dPow, coeff_ofCoeff]
    by_cases hkm1 : k = -1
    · subst hkm1; simp
    · simp [show k + 1 ≠ 0 by omega]
  have hp_neg2 :
      PseudoDiffOp.posPart ((ofCoeff (D := D) U * dPow (-1)) * (ofCoeff U * dPow (-1))) = 0 := by
    rw [← hneg, negPart_mul_negPart]
  have hp_neg1 : PseudoDiffOp.posPart (ofCoeff (D := D) (D U) * dPow (-1)) = 0 := by
    ext k
    simp only [Int.reduceNeg, coeff_posPart, coeff_mul_dPow, sub_neg_eq_add, coeff_ofCoeff,
      coeff_zero, ite_eq_right_iff]
    intro _ hk1
    omega
  rw [kpGenerator_def, show (1 + 1 : ℕ) = 2 by rfl, twoTermLax_sq,
    PseudoDiffOp.posPart_add, PseudoDiffOp.posPart_add, PseudoDiffOp.posPart_add,
    posPart_dPow_of_nonneg (by omega), posPart_ofCoeff, hp_neg1, hp_neg2, add_zero, add_zero]

/-- The third Zakharov--Shabat generator `B₃ = (L^3)_+` for `L = D + U D⁻¹` equals
`D³ + 3 • (D * U) = D³ + 3 U D + 3 D(U)` (`Section 3.4.1`). -/
theorem kpGenerator_twoTermLax_two (U : A) :
    kpGenerator (twoTermLax (D := D) U) 2 = dPow 3 + 3 • (dPow 1 * ofCoeff U) := by
  have hcube : twoTermLax (D := D) U ^ 3 =
      (dPow (D := D) 2 + ofCoeff (2 • U) + ofCoeff (D U) * dPow (-1) +
        (ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1))) * (dPow 1 + ofCoeff U * dPow (-1)) := by
    rw [pow_succ, twoTermLax_sq, twoTermLax_def]
  rw [kpGenerator_def, hcube]
  have hexp :
      (dPow (D := D) 2 + ofCoeff (2 • U) + ofCoeff (D U) * dPow (-1) +
          (ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1))) *
        (dPow 1 + ofCoeff U * dPow (-1)) =
      (dPow 2 * dPow 1 + dPow 2 * (ofCoeff U * dPow (-1)) + ofCoeff (2 • U) * dPow 1 +
        (ofCoeff (D U) * dPow (-1)) * dPow 1 +
        ((ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1))) * dPow 1) +
      (ofCoeff (2 • U) * (ofCoeff U * dPow (-1)) +
        (ofCoeff (D U) * dPow (-1)) * (ofCoeff U * dPow (-1)) +
        ((ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1))) * (ofCoeff U * dPow (-1))) := by
    noncomm_ring
  rw [hexp, PseudoDiffOp.posPart_add]
  have htail :
      PseudoDiffOp.posPart (ofCoeff (D := D) (2 • U) * (ofCoeff U * dPow (-1)) +
        (ofCoeff (D U) * dPow (-1)) * (ofCoeff U * dPow (-1)) +
        ((ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1))) * (ofCoeff U * dPow (-1))) = 0 := by
    rw [PseudoDiffOp.posPart_add, PseudoDiffOp.posPart_add]
    have h1 : PseudoDiffOp.posPart (ofCoeff (D := D) (2 • U) * (ofCoeff U * dPow (-1))) = 0 := by
      rw [← _root_.mul_assoc, ofCoeff_mul_ofCoeff]
      ext k; simp [coeff_posPart, coeff_mul_dPow, coeff_ofCoeff]; omega
    have h2 :
        PseudoDiffOp.posPart ((ofCoeff (D := D) (D U) * dPow (-1)) * (ofCoeff U * dPow (-1))) =
          0 := by
      have hneg1 :
          PseudoDiffOp.negPart (ofCoeff (D := D) (D U) * dPow (-1)) =
            ofCoeff (D U) * dPow (-1) := by
        ext k; simp [coeff_negPart, coeff_mul_dPow, coeff_ofCoeff]; omega
      have hneg2' :
          PseudoDiffOp.negPart (ofCoeff (D := D) U * dPow (-1)) = ofCoeff U * dPow (-1) := by
        ext k; simp [coeff_negPart, coeff_mul_dPow, coeff_ofCoeff]; omega
      rw [← hneg1, ← hneg2', negPart_mul_negPart]
    have h3 : PseudoDiffOp.posPart (((ofCoeff (D := D) U * dPow (-1)) * (ofCoeff U * dPow (-1))) *
        (ofCoeff U * dPow (-1))) = 0 := by
      have hnegU :
          PseudoDiffOp.negPart (ofCoeff (D := D) U * dPow (-1)) = ofCoeff U * dPow (-1) := by
        ext k; simp [coeff_negPart, coeff_mul_dPow, coeff_ofCoeff]; omega
      have hnegUU :
          PseudoDiffOp.negPart ((ofCoeff (D := D) U * dPow (-1)) * (ofCoeff U * dPow (-1))) =
            (ofCoeff U * dPow (-1)) * (ofCoeff U * dPow (-1)) := by
        have hp :
            PseudoDiffOp.posPart ((ofCoeff (D := D) U * dPow (-1)) * (ofCoeff U * dPow (-1))) =
              0 := by
          rw [← hnegU, negPart_mul_negPart]
        have heq := eq_posPart_add_negPart
          ((ofCoeff (D := D) U * dPow (-1)) * (ofCoeff U * dPow (-1)))
        rw [hp, zero_add] at heq
        exact heq.symm
      rw [← hnegUU, ← hnegU, negPart_mul_negPart]
    rw [h1, h2, h3, add_zero, add_zero]
  rw [htail, add_zero, PseudoDiffOp.posPart_add, PseudoDiffOp.posPart_add,
    PseudoDiffOp.posPart_add, PseudoDiffOp.posPart_add,
    ← dPow_add 2 1, posPart_dPow_of_nonneg (by omega),
    dPow_two_mul_ofCoeff_mul_dPow_neg_one, PseudoDiffOp.posPart_add, PseudoDiffOp.posPart_add,
    posPart_ofCoeff,
    _root_.mul_assoc (ofCoeff (D U)) (dPow (-1)) (dPow 1), dPow_neg_mul_dPow, _root_.mul_one,
    posPart_ofCoeff,
    _root_.mul_assoc ((ofCoeff U * dPow (-1))) (ofCoeff U * dPow (-1)) (dPow 1),
    _root_.mul_assoc (ofCoeff U) (dPow (-1)) (dPow 1), dPow_neg_mul_dPow, _root_.mul_one,
    posPart_ofCoeff_mul_dPow_neg_one_mul_ofCoeff]
  have hp1 : PseudoDiffOp.posPart (ofCoeff (D := D) U * dPow 1) = ofCoeff U * dPow 1 := by
    ext k; simp [coeff_posPart, coeff_mul_dPow, coeff_ofCoeff]; omega
  have hp2 :
      PseudoDiffOp.posPart (ofCoeff (D := D) (2 • U) * dPow 1) = ofCoeff (2 • U) * dPow 1 := by
    ext k; simp [coeff_posPart, coeff_mul_dPow, coeff_ofCoeff]; omega
  have hp3 : PseudoDiffOp.posPart (ofCoeff (D := D) ((D^[2]) U) * dPow (-1)) = 0 := by
    ext k; simp [coeff_posPart, coeff_mul_dPow, coeff_ofCoeff]; omega
  rw [hp1, hp2, hp3, add_zero, add_zero]
  rw [show (2 + 1 : ℤ) = 3 by norm_num, dPow_one_mul_ofCoeff, nsmul_add,
    three_nsmul (ofCoeff U * dPow 1),
    two_nsmul U, two_nsmul (D U), ofCoeff_add, ofCoeff_add, _root_.add_mul,
    three_nsmul (ofCoeff (D U))]
  abel

/-- **Exact third-flow Lax commutator identity** (`Section 3.4.1`, `\eqref{eq:nc-KdV}`):
for `L = D + U D⁻¹` and `B₃ = (L³)_+`,
`[B₃, L] = (D³(U) + 3 (U D(U) + D(U) U)) D⁻¹`. -/
theorem kpGenerator_two_comm_twoTermLax (U : A) :
    kpGenerator (twoTermLax (D := D) U) 2 * twoTermLax (D := D) U -
      twoTermLax (D := D) U * kpGenerator (twoTermLax (D := D) U) 2 =
      ofCoeff ((D^[3]) U + 3 • (U * D U + D U * U)) * dPow (-1) := by
  rw [kpGenerator_twoTermLax_two, twoTermLax_def]
  have hB3L :
      (dPow (D := D) 3 + 3 • (dPow 1 * ofCoeff U)) * (dPow 1 + ofCoeff U * dPow (-1)) =
        dPow 4 +
          (ofCoeff U * dPow 2 + ofCoeff (3 • D U) * dPow 1 + ofCoeff (3 • (D^[2]) U) +
            ofCoeff ((D^[3]) U) * dPow (-1)) +
          3 • (dPow 1 * (ofCoeff U * dPow 1)) +
          3 • (dPow 1 * (ofCoeff U * (ofCoeff U * dPow (-1)))) := by
    rw [_root_.add_mul, _root_.mul_add, _root_.mul_add, ← dPow_add 3 1,
      show (3 + 1 : ℤ) = 4 by norm_num,
      dPow_three_mul_ofCoeff_mul_dPow_neg_one,
      smul_mul_assoc, smul_mul_assoc, _root_.mul_assoc (dPow 1) (ofCoeff U) (dPow 1),
      _root_.mul_assoc (dPow 1) (ofCoeff U) (ofCoeff U * dPow (-1)), ← _root_.add_assoc]
  have hLB3 :
      (dPow (D := D) 1 + ofCoeff U * dPow (-1)) * (dPow 3 + 3 • (dPow 1 * ofCoeff U)) =
        dPow 4 + 3 • (dPow 2 * ofCoeff U) + ofCoeff U * dPow 2 +
          3 • (ofCoeff U * ofCoeff U) := by
    have hd2 : dPow (D := D) 1 * dPow 1 = dPow 2 := (dPow_add 1 1).symm
    have hd13 : dPow (D := D) (-1) * dPow 3 = dPow 2 := by
      rw [← dPow_add (-1) 3]; norm_num
    rw [_root_.add_mul, _root_.mul_add, _root_.mul_add, ← dPow_add 1 3,
      show (1 + 3 : ℤ) = 4 by norm_num,
      mul_smul_comm, ← _root_.mul_assoc (dPow 1) (dPow 1) (ofCoeff U), hd2,
      _root_.mul_assoc (ofCoeff U) (dPow (-1)) (dPow 3), hd13,
      mul_smul_comm, _root_.mul_assoc (ofCoeff U) (dPow (-1)) (dPow 1 * ofCoeff U),
      ← _root_.mul_assoc (dPow (-1)) (dPow 1) (ofCoeff U), dPow_neg_mul_dPow, _root_.one_mul,
      ← _root_.add_assoc]
  have hterm1 :
      dPow (D := D) 2 * ofCoeff U =
        ofCoeff U * dPow 2 + ofCoeff (2 • D U) * dPow 1 + ofCoeff ((D^[2]) U) := by
    have h := congrArg (· * dPow (D := D) 1) (dPow_two_mul_ofCoeff_mul_dPow_neg_one U)
    simp only [_root_.mul_assoc, dPow_neg_mul_dPow, _root_.mul_one, _root_.add_mul,
      ← dPow_add 1 1] at h
    exact h
  have hterm2 :
      dPow (D := D) 1 * (ofCoeff U * dPow 1) =
        ofCoeff U * dPow 2 + ofCoeff (D U) * dPow 1 := by
    have hd2 : dPow (D := D) 1 * dPow 1 = dPow 2 := (dPow_add 1 1).symm
    rw [← _root_.mul_assoc, dPow_one_mul_ofCoeff, _root_.add_mul, _root_.mul_assoc, hd2]
  have hterm3 :
      dPow (D := D) 1 * (ofCoeff U * (ofCoeff U * dPow (-1))) =
        ofCoeff (U * U) + ofCoeff (U * D U + D U * U) * dPow (-1) := by
    rw [← _root_.mul_assoc (ofCoeff U) (ofCoeff U) (dPow (-1)), ofCoeff_mul_ofCoeff,
      dPow_one_mul_ofCoeff_mul_dPow_neg_one, D.leibniz, add_comm (D U * U), ofCoeff_add,
      _root_.add_mul]
  rw [hB3L, hLB3, hterm1, hterm2, hterm3, ofCoeff_mul_ofCoeff]
  simp only [ofCoeff_nsmul, ofCoeff_add, _root_.add_mul, nsmul_add, smul_mul_assoc, smul_smul]
  have hc1 : (3 * 2 : ℕ) • (ofCoeff (D := D) (D U) * dPow 1) =
      3 • (ofCoeff (D U) * dPow 1) + 3 • (ofCoeff (D U) * dPow 1) := by
    rw [← add_nsmul]
  rw [hc1]
  abel

/-- Noncommutative KdV equation `d U = D³(U) + 3 (U D(U) + D(U) U)` (`\eqref{eq:nc-KdV}`,
`\eqref{eq:SU3-KdV}`, `\eqref{eq:su3-kdv}`). -/
def ncKdVFlow (d : RingDerivation A) (U : A) : Prop :=
  d U = (D^[3]) U + 3 • (U * D U + D U * U)

theorem ncKdVFlow_def (d : RingDerivation A) (U : A) :
    ncKdVFlow (D := D) d U ↔ d U = (D^[3]) U + 3 • (U * D U + D U * U) :=
  Iff.rfl

/-- **Lax equivalence for noncommutative KdV** (`Section 3.4.1`, `Section 7.1`): for
`L = D + U D⁻¹`, the third KP Lax equation `∂_{t_3} L = [B₃, L]` holds if and only if `U`
solves `ncKdVFlow d U`. -/
theorem laxFlow_twoTermLax_iff_ncKdVFlow (d : RingDerivation A)
    (hcomm : ∀ a : A, d (D a) = D (d a)) (U : A) :
    liftDeriv d hcomm (twoTermLax (D := D) U) =
        kpGenerator (twoTermLax (D := D) U) 2 * twoTermLax (D := D) U -
          twoTermLax (D := D) U * kpGenerator (twoTermLax (D := D) U) 2 ↔
      ncKdVFlow (D := D) d U := by
  rw [kpGenerator_two_comm_twoTermLax, ncKdVFlow_def]
  constructor
  · intro h
    have hcoeff := congrArg (fun P : PseudoDiffOp D ↦ P.coeff (-1)) h
    simpa [coeff_liftDeriv, coeff_twoTermLax, coeff_mul_dPow, coeff_ofCoeff] using hcoeff
  · intro hU
    ext k
    simp only [coeff_liftDeriv, coeff_twoTermLax, coeff_mul_dPow, coeff_ofCoeff, sub_neg_eq_add]
    by_cases hk1 : k = 1
    · subst hk1; simp [d.map_one]
    · by_cases hkm1 : k = -1
      · subst hkm1; simp [hU]
      · simp [hk1, hkm1, show k + 1 ≠ 0 by omega]

/-- In the commutative case (`Commute U (D U)`), `ncKdVFlow d U` reduces to the classical KdV
equation `d U = D³(U) + 6 U D(U)` (`Section 3.4.1`). -/
theorem ncKdVFlow_iff_of_commute (d : RingDerivation A) {U : A}
    (hcommU : Commute U (D U)) :
    ncKdVFlow (D := D) d U ↔ d U = (D^[3]) U + 6 • (U * D U) := by
  rw [ncKdVFlow_def, ← hcommU.eq, ← two_nsmul, smul_smul]
  rfl

end LowOrderKdV

/-! ### 2. Noncommutative KP-II and Boussinesq Systems (`Sections 3.4.2–3.4.3`) -/

section KP2AndBoussinesq

variable {A : Type*} [Ring A] {D : RingDerivation A}

/-- Second-order Zakharov--Shabat generator `B₂ = D² + 2 U`. -/
noncomputable def zsGeneratorTwo (U : A) : PseudoDiffOp D :=
  dPow 2 + ofCoeff (2 • U)

/-- Third-order Zakharov--Shabat generator `B₃ = D³ + 3 U D + 3 W` (where `W = D(U) + U₂`). -/
noncomputable def zsGeneratorThree (U W : A) : PseudoDiffOp D :=
  dPow 3 + ofCoeff (3 • U) * dPow 1 + ofCoeff (3 • W)

/-- Exact commutator `[B₂, B₃]` for `B₂ = D² + 2 U` and `B₃ = D³ + 3 U D + 3 W`
(`Section 3.4.2`). -/
theorem zsGeneratorTwo_comm_zsGeneratorThree (U W : A) :
    zsGeneratorTwo (D := D) U * zsGeneratorThree (D := D) U W -
      zsGeneratorThree (D := D) U W * zsGeneratorTwo (D := D) U =
      ofCoeff (6 • D W - 3 • (D^[2]) U) * dPow 1 +
        ofCoeff (3 • (D^[2]) W - 2 • (D^[3]) U - 6 • (U * D U) + 6 • (U * W - W * U)) := by
  rw [zsGeneratorTwo, zsGeneratorThree]
  have hd2U :
      dPow (D := D) 2 * ofCoeff U =
        ofCoeff U * dPow 2 + ofCoeff (2 • D U) * dPow 1 + ofCoeff ((D^[2]) U) := by
    have h := congrArg (· * dPow (D := D) 1) (dPow_two_mul_ofCoeff_mul_dPow_neg_one U)
    simp only [_root_.mul_assoc, dPow_neg_mul_dPow, _root_.mul_one, _root_.add_mul,
      ← dPow_add 1 1] at h
    exact h
  have hd2W :
      dPow (D := D) 2 * ofCoeff W =
        ofCoeff W * dPow 2 + ofCoeff (2 • D W) * dPow 1 + ofCoeff ((D^[2]) W) := by
    have h := congrArg (· * dPow (D := D) 1) (dPow_two_mul_ofCoeff_mul_dPow_neg_one W)
    simp only [_root_.mul_assoc, dPow_neg_mul_dPow, _root_.mul_one, _root_.add_mul,
      ← dPow_add 1 1] at h
    exact h
  have hd3U :
      dPow (D := D) 3 * ofCoeff U =
        ofCoeff U * dPow 3 + ofCoeff (3 • D U) * dPow 2 + ofCoeff (3 • (D^[2]) U) * dPow 1 +
          ofCoeff ((D^[3]) U) := by
    have h := congrArg (· * dPow (D := D) 1) (dPow_three_mul_ofCoeff_mul_dPow_neg_one U)
    simp only [_root_.mul_assoc, dPow_neg_mul_dPow, _root_.mul_one, _root_.add_mul,
      ← dPow_add 2 1, ← dPow_add 1 1] at h
    exact h
  have h1 :
      (dPow (D := D) 2 + ofCoeff (2 • U)) *
          (dPow 3 + ofCoeff (3 • U) * dPow 1 + ofCoeff (3 • W)) =
        dPow 5 +
          (ofCoeff (3 • U) * dPow 3 + ofCoeff (6 • D U) * dPow 2 +
            ofCoeff (3 • (D^[2]) U) * dPow 1) +
          (ofCoeff (3 • W) * dPow 2 + ofCoeff (6 • D W) * dPow 1 + ofCoeff (3 • (D^[2]) W)) +
          ofCoeff (2 • U) * dPow 3 +
          ofCoeff (6 • (U * U)) * dPow 1 +
          ofCoeff (6 • (U * W)) := by
    rw [_root_.add_mul, _root_.mul_add, _root_.mul_add, _root_.mul_add, _root_.mul_add,
      ← dPow_add 2 3, show (2 + 3 : ℤ) = 5 by norm_num,
      ← _root_.mul_assoc (dPow 2) (ofCoeff (3 • U)) (dPow 1),
      ofCoeff_nsmul, mul_smul_comm, hd2U, nsmul_add, nsmul_add, _root_.add_mul, _root_.add_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      _root_.mul_assoc (ofCoeff U) (dPow 2) (dPow 1), ← dPow_add 2 1,
      show (2 + 1 : ℤ) = 3 by norm_num,
      _root_.mul_assoc (ofCoeff (2 • D U)) (dPow 1) (dPow 1), ← dPow_add 1 1,
      show (1 + 1 : ℤ) = 2 by norm_num,
      ofCoeff_nsmul 3 W, mul_smul_comm, hd2W, nsmul_add, nsmul_add,
      smul_mul_assoc, mul_smul_comm, ← _root_.mul_assoc (ofCoeff (2 • U)) (ofCoeff U) (dPow 1),
      ofCoeff_mul_ofCoeff, mul_smul_comm, ofCoeff_mul_ofCoeff]
    simp only [ofCoeff_nsmul, smul_mul_assoc, smul_smul]
    abel
  have h2 :
      (dPow (D := D) 3 + ofCoeff (3 • U) * dPow 1 + ofCoeff (3 • W)) *
          (dPow 2 + ofCoeff (2 • U)) =
        dPow 5 +
          (ofCoeff (2 • U) * dPow 3 + ofCoeff (6 • D U) * dPow 2 +
            ofCoeff (6 • (D^[2]) U) * dPow 1 + ofCoeff (2 • (D^[3]) U)) +
          ofCoeff (3 • U) * dPow 3 +
          (ofCoeff (6 • (U * U)) * dPow 1 + ofCoeff (6 • (U * D U))) +
          ofCoeff (3 • W) * dPow 2 +
          ofCoeff (6 • (W * U)) := by
    rw [_root_.add_mul, _root_.add_mul, _root_.mul_add, _root_.mul_add, _root_.mul_add,
      ← dPow_add 3 2, show (3 + 2 : ℤ) = 5 by norm_num,
      ofCoeff_nsmul 2 U, mul_smul_comm, hd3U, nsmul_add, nsmul_add, nsmul_add,
      _root_.mul_assoc (ofCoeff (3 • U)) (dPow 1) (dPow 2), ← dPow_add 1 2,
      show (1 + 2 : ℤ) = 3 by norm_num,
      _root_.mul_assoc (ofCoeff (3 • U)) (dPow 1) (2 • ofCoeff U), mul_smul_comm,
      dPow_one_mul_ofCoeff, mul_smul_comm (2 : ℕ) (ofCoeff (3 • U)), _root_.mul_add,
      ← _root_.mul_assoc (ofCoeff (3 • U)) (ofCoeff U) (dPow 1),
      mul_smul_comm (2 : ℕ) (ofCoeff (3 • W)) (ofCoeff U),
      ofCoeff_mul_ofCoeff, ofCoeff_mul_ofCoeff, ofCoeff_mul_ofCoeff]
    simp only [ofCoeff_nsmul, nsmul_add, smul_mul_assoc, smul_smul]
    abel
  rw [h1, h2]
  have hc1 : ofCoeff (D := D) (3 • (D^[2]) U) - ofCoeff (6 • (D^[2]) U) =
      -ofCoeff (3 • (D^[2]) U) := by
    have h6 : (6 : ℕ) • (D^[2]) U = 3 • (D^[2]) U + 3 • (D^[2]) U := by rw [← add_nsmul]
    rw [h6, ofCoeff_add]; abel
  have hc0 :
      ofCoeff (D := D) (3 • (D^[2]) W) + ofCoeff (6 • (U * W)) -
        (ofCoeff (2 • (D^[3]) U) + ofCoeff (6 • (U * D U)) + ofCoeff (6 • (W * U))) =
      ofCoeff (3 • (D^[2]) W - 2 • (D^[3]) U - 6 • (U * D U) + 6 • (U * W - W * U)) := by
    simp only [ofCoeff_sub, ofCoeff_add, smul_sub]
    abel
  calc
    dPow 5 + (ofCoeff (3 • U) * dPow 3 + ofCoeff (6 • D U) * dPow 2 +
          ofCoeff (3 • (D^[2]) U) * dPow 1) +
        (ofCoeff (3 • W) * dPow 2 + ofCoeff (6 • D W) * dPow 1 + ofCoeff (3 • (D^[2]) W)) +
        ofCoeff (2 • U) * dPow 3 + ofCoeff (6 • (U * U)) * dPow 1 + ofCoeff (6 • (U * W)) -
      (dPow 5 + (ofCoeff (2 • U) * dPow 3 + ofCoeff (6 • D U) * dPow 2 +
          ofCoeff (6 • (D^[2]) U) * dPow 1 + ofCoeff (2 • (D^[3]) U)) +
        ofCoeff (3 • U) * dPow 3 + (ofCoeff (6 • (U * U)) * dPow 1 + ofCoeff (6 • (U * D U))) +
        ofCoeff (3 • W) * dPow 2 + ofCoeff (6 • (W * U)))
      = (ofCoeff (6 • D W) * dPow 1 +
          (ofCoeff (3 • (D^[2]) U) - ofCoeff (6 • (D^[2]) U)) * dPow 1) +
          (ofCoeff (3 • (D^[2]) W) + ofCoeff (6 • (U * W)) -
            (ofCoeff (2 • (D^[3]) U) + ofCoeff (6 • (U * D U)) + ofCoeff (6 • (W * U)))) := by
        rw [_root_.sub_mul]; abel
    _ = ofCoeff (6 • D W - 3 • (D^[2]) U) * dPow 1 +
          ofCoeff (3 • (D^[2]) W - 2 • (D^[3]) U - 6 • (U * D U) + 6 • (U * W - W * U)) := by
        rw [hc1, hc0, ofCoeff_sub, _root_.sub_mul, neg_mul]
        abel

/-- Noncommutative KP-II compatibility system (`Section 3.4.2`, `\eqref{eq:nc-KP2}`,
`\eqref{eq:SU3-KP2}`) expressing the Zakharov--Shabat zero-curvature condition
`∂_{t_2} B₃ - ∂_{t_3} B₂ - [B₂, B₃] = 0` for `B₂ = D² + 2 U` and `B₃ = D³ + 3 U D + 3 W`. -/
def SatisfiesNCKP2 (d₂ d₃ : RingDerivation A) (U W : A) : Prop :=
  3 • d₂ U = 6 • D W - 3 • (D^[2]) U ∧
    3 • d₂ W - 2 • d₃ U =
      3 • (D^[2]) W - 2 • (D^[3]) U - 6 • (U * D U) + 6 • (U * W - W * U)

theorem satisfiesNCKP2_def (d₂ d₃ : RingDerivation A) (U W : A) :
    SatisfiesNCKP2 (D := D) d₂ d₃ U W ↔
      3 • d₂ U = 6 • D W - 3 • (D^[2]) U ∧
        3 • d₂ W - 2 • d₃ U =
          3 • (D^[2]) W - 2 • (D^[3]) U - 6 • (U * D U) + 6 • (U * W - W * U) :=
  Iff.rfl

/-- **Elimination form of the noncommutative KP-II equation** (`Section 3.4.2`,
`\eqref{eq:nc-KP2}`): eliminating the auxiliary field `W` from `SatisfiesNCKP2 d₂ d₃ U W` yields
`D (4 • d₃ U - D³(U) - 12 • (U * D U)) + 12 • D (U * W - W * U) = 3 • d₂ (d₂ U)`. -/
theorem ncKP2_elim_eq {d₂ d₃ : RingDerivation A}
    (hD2 : ∀ a : A, d₂ (D a) = D (d₂ a))
    {U W : A} (hKP2 : SatisfiesNCKP2 (D := D) d₂ d₃ U W) :
    D (4 • d₃ U - (D^[3]) U - 12 • (U * D U)) +
      12 • D (U * W - W * U) = 3 • d₂ (d₂ U) := by
  rcases hKP2 with ⟨h1, h0⟩
  have hd0 := congrArg D h0
  rw [map_sub, map_nsmul, map_nsmul, map_add, map_sub, map_sub, map_nsmul, map_nsmul, map_nsmul,
    map_nsmul, ← Function.iterate_succ_apply' D 2 W, ← Function.iterate_succ_apply' D 3 U] at hd0
  have hd2_h1 := congrArg d₂ h1
  rw [map_nsmul, map_sub, map_nsmul, map_nsmul, hD2 W,
    Function.Commute.iterate_right hD2 2 U] at hd2_h1
  have hD2_h1 := congrArg (D^[2]) h1
  rw [D.iterate_map_nsmul, D.iterate_map_sub, D.iterate_map_nsmul, D.iterate_map_nsmul,
    ← Function.iterate_succ_apply D 2 W, ← Function.iterate_add_apply D 2 2 U] at hD2_h1
  have h_eq1 : 6 • D (d₂ W) = 3 • d₂ (d₂ U) + 3 • (D^[2]) (d₂ U) := by
    have h := congrArg (· + 3 • (D^[2]) (d₂ U)) hd2_h1
    simpa [sub_add_cancel] using h.symm
  have h_eq2 : 6 • (D^[3]) W = 3 • (D^[2]) (d₂ U) + 3 • (D^[4]) U := by
    have h := congrArg (· + 3 • (D^[4]) U) hD2_h1
    simpa [sub_add_cancel] using h.symm
  have hd0_2 := congrArg (2 • ·) hd0
  rw [smul_sub, smul_smul, smul_smul, smul_add, smul_sub, smul_sub,
    smul_smul, smul_smul, smul_smul, smul_smul] at hd0_2
  norm_num only at hd0_2
  rw [h_eq1, h_eq2] at hd0_2
  rw [map_sub, map_sub, map_nsmul, map_nsmul]
  have h4 : (4 : ℕ) • (D^[4]) U = (D^[4]) U + 3 • (D^[4]) U := by
    rw [← succ_nsmul']
  have hd0_zero :
      (3 • d₂ (d₂ U) + 3 • (D^[2]) (d₂ U) - 4 • D (d₃ U)) -
        (3 • (D^[2]) (d₂ U) + 3 • (D^[4]) U - 4 • (D^[4]) U -
          12 • D (U * D U) + 12 • D (U * W - W * U)) = 0 :=
    sub_eq_zero.mpr hd0_2
  calc
    (4 • D (d₃ U) - D ((D^[3]) U) - 12 • D (U * D U)) + 12 • D (U * W - W * U)
      = 3 • d₂ (d₂ U) -
          ((3 • d₂ (d₂ U) + 3 • (D^[2]) (d₂ U) - 4 • D (d₃ U)) -
            (3 • (D^[2]) (d₂ U) + 3 • (D^[4]) U - 4 • (D^[4]) U -
              12 • D (U * D U) + 12 • D (U * W - W * U))) := by
        rw [← Function.iterate_succ_apply' D 3 U, h4]
        abel
    _ = 3 • d₂ (d₂ U) := by rw [hd0_zero, sub_zero]

/-- In the commutative case (`Commute U W`), `ncKP2_elim_eq` reduces to the classical KP-II
compatibility equation `D (4 • d₃ U - D³(U) - 12 • (U * D U)) = 3 • d₂ (d₂ U)`
(`Section 3.4.2`). -/
theorem ncKP2_elim_eq_of_commute {d₂ d₃ : RingDerivation A}
    (hD2 : ∀ a : A, d₂ (D a) = D (d₂ a))
    {U W : A} (hcommUW : Commute U W) (hKP2 : SatisfiesNCKP2 (D := D) d₂ d₃ U W) :
    D (4 • d₃ U - (D^[3]) U - 12 • (U * D U)) = 3 • d₂ (d₂ U) := by
  have h := ncKP2_elim_eq (D := D) hD2 hKP2
  rw [hcommUW.eq, sub_self, map_zero, smul_zero, add_zero] at h
  exact h

/-- **3-reduction and noncommutative Boussinesq equation** (`Section 3.4.3`,
`\eqref{eq:nc-Boussinesq}`): when `(L^3)_- = 0`, the third Zakharov--Shabat generator equals `L^3`
and commutes with `L`; when `d₃ U = 0` in `SatisfiesNCKP2 d₂ d₃ U W`, `U` solves the
noncommutative Boussinesq equation
`3 • d₂ (d₂ U) + D (D³(U) + 12 • (U * D U)) = 12 • D (U * W - W * U)`. -/
theorem kpGenerator_two_comm_self_of_negPart_cube_eq_zero {L : PseudoDiffOp D}
    (h3 : PseudoDiffOp.negPart (L ^ 3) = 0) :
    kpGenerator L 2 = L ^ 3 ∧ kpGenerator L 2 * L - L * kpGenerator L 2 = 0 := by
  have hB3 : kpGenerator L 2 = L ^ 3 := by
    have heq := pow_succ_eq_kpGenerator_add_kpNegRemainder L 2
    rw [kpNegRemainder_def, show 2 + 1 = 3 by rfl, h3, add_zero] at heq
    exact heq.symm
  refine ⟨hB3, ?_⟩
  rw [hB3, (Commute.pow_self L 3).eq, sub_self]

/-- **Boussinesq reduction of `SatisfiesNCKP2`** (`Section 3.4.3`, `\eqref{eq:nc-Boussinesq}`):
imposing stationarity along `d₃` (`d₃ U = 0`) yields the fourth-order noncommutative Boussinesq
equation `3 • d₂ (d₂ U) + D ((D^[3]) U + 12 • (U * D U)) = 12 • D (U * W - W * U)`. -/
theorem ncBoussinesq_of_stationary {d₂ d₃ : RingDerivation A}
    (hD2 : ∀ a : A, d₂ (D a) = D (d₂ a))
    {U W : A} (hKP2 : SatisfiesNCKP2 (D := D) d₂ d₃ U W) (hstat : d₃ U = 0) :
    3 • d₂ (d₂ U) + D ((D^[3]) U + 12 • (U * D U)) = 12 • D (U * W - W * U) := by
  have h := ncKP2_elim_eq (D := D) hD2 hKP2
  rw [hstat, smul_zero, zero_sub, map_sub, map_neg, map_nsmul] at h
  have hsum :
      3 • d₂ (d₂ U) + D ((D^[3]) U + 12 • (U * D U)) =
        (3 • d₂ (d₂ U) - (-D ((D^[3]) U) - 12 • D (U * D U) + 12 • D (U * W - W * U))) +
          12 • D (U * W - W * U) := by
    rw [map_add, map_nsmul]
    abel
  rw [hsum, h, sub_self, zero_add]

end KP2AndBoussinesq

end Papers.arxiv_2601_17105

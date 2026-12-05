/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2608_21102.MayerVietoris

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Comaximal Polynomial Examples for Regular Denominators

This module formalizes the comaximal polynomial examples from Section 5 of Elena Caviglia and
Amartya Goswami, *A Mayer-Vietoris calculus for regular denominators* (`arXiv:2608.21102`,
`paper.tex`, lines 627–654), under standard Lean axioms.

## Main declarations

* Parallel lines comaximal example over `ℝ`:
  `parallelLines_isCoprime`, `parallelLines_inf_eq_mul`, `parallelLines_inf_eq_span`,
  `parallelLinesCRTEquiv`, `parallelLinesSpanCRTEquiv`, `parallelLinesCRTEquiv_mk_testPoly`,
  `parallelLines_testPoly_mem_regDenomSet_inf`, and
  `parallelLines_testPoly_mem_regDenomSet_inter`.
* High-degree comaximal example over `ℚ`:
  `highDegComax_isCoprime`, `highDegComax_inf_eq_mul`, `highDegComax_inf_eq_span`,
  `highDegComax_testPoly_quot_left`, `highDegComax_testPoly_mem_regDenomSet_left`,
  `highDegComaxRightQuotEquiv`, `highDegComax_testPoly_mem_regDenomSet_right`,
  `highDegComax_testPoly_mem_regDenomSet_inter`, and
  `highDegComax_testPoly_mem_regDenomSet_inf`.

## Source correspondence

* Section 5, Example 5.1 (lines 627–639): `parallelLines_isCoprime`, `parallelLines_inf_eq_mul`,
  `parallelLines_inf_eq_span`, `parallelLinesCRTEquiv`, `parallelLinesSpanCRTEquiv`,
  `parallelLinesCRTEquiv_mk_testPoly`, `parallelLines_testPoly_mem_regDenomSet_inf`,
  `parallelLines_testPoly_mem_regDenomSet_inter`.
* Section 5, Example 5.2 (lines 643–654): `highDegComax_isCoprime`, `highDegComax_inf_eq_mul`,
  `highDegComax_inf_eq_span`, `highDegComax_testPoly_quot_left`,
  `highDegComax_testPoly_mem_regDenomSet_left`, `highDegComaxRightQuotEquiv`,
  `highDegComax_testPoly_mem_regDenomSet_right`, `highDegComax_testPoly_mem_regDenomSet_inter`,
  `highDegComax_testPoly_mem_regDenomSet_inf`.
-/

namespace Papers.arxiv_2608_21102

open MvPolynomial

private lemma mem_regDenomSet_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {a : A} (e : A ⧸ I ≃+* B)
    (hreg : Function.Injective (fun y : B ↦ e (Ideal.Quotient.mk I a) * y)) :
    a ∈ regDenomSet I := by
  rw [mem_regDenomSet_iff]
  intro u v huv
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    induction v using Submodule.Quotient.induction_on with
    | H y =>
      simp only [mulModMap_mk] at huv
      have hxy : e (Ideal.Quotient.mk I a * Ideal.Quotient.mk I x) =
          e (Ideal.Quotient.mk I a * Ideal.Quotient.mk I y) := by
        change e (Ideal.Quotient.mk I (a * x)) = e (Ideal.Quotient.mk I (a * y))
        exact congrArg e huv
      rw [map_mul, map_mul] at hxy
      exact e.injective (hreg hxy)

section ParallelLinesExample

private noncomputable def evalAtZeroPoly : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial ℝ), Polynomial.X]

private noncomputable def evalAtOnePoly : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C ![(1 : Polynomial ℝ), Polynomial.X]

private noncomputable def liftPolyY : Polynomial ℝ →+* MvPolynomial (Fin 2) ℝ :=
  (Polynomial.toMvPolynomial (R := ℝ) 1).toRingHom

private lemma evalAtZeroPoly_comp_liftPolyY (q : Polynomial ℝ) :
    evalAtZeroPoly (liftPolyY q) = q := by
  have heq : evalAtZeroPoly.comp liftPolyY = RingHom.id (Polynomial ℝ) :=
    Polynomial.ringHom_ext (fun r ↦ by simp [evalAtZeroPoly, liftPolyY])
      (by simp [evalAtZeroPoly, liftPolyY])
  exact RingHom.congr_fun heq q

private lemma evalAtOnePoly_comp_liftPolyY (q : Polynomial ℝ) :
    evalAtOnePoly (liftPolyY q) = q := by
  have heq : evalAtOnePoly.comp liftPolyY = RingHom.id (Polynomial ℝ) :=
    Polynomial.ringHom_ext (fun r ↦ by simp [evalAtOnePoly, liftPolyY])
      (by simp [evalAtOnePoly, liftPolyY])
  exact RingHom.congr_fun heq q

private lemma sub_lift_evalAtZeroPoly_mem (f : MvPolynomial (Fin 2) ℝ) :
    f - liftPolyY (evalAtZeroPoly f) ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)} := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [evalAtZeroPoly, liftPolyY]
  | add p q hp hq =>
    have heq : p + q - liftPolyY (evalAtZeroPoly (p + q)) =
        (p - liftPolyY (evalAtZeroPoly p)) + (q - liftPolyY (evalAtZeroPoly q)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    fin_cases i
    · change p * X 0 - liftPolyY (evalAtZeroPoly (p * X 0)) ∈ _
      have hz : evalAtZeroPoly (p * X 0) = 0 := by
        simp [evalAtZeroPoly]
      rw [hz, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
    · change p * X 1 - liftPolyY (evalAtZeroPoly (p * X 1)) ∈ _
      have h1 : liftPolyY (evalAtZeroPoly (p * X 1)) = liftPolyY (evalAtZeroPoly p) * X 1 := by
        simp [evalAtZeroPoly, liftPolyY]
      rw [h1, ← sub_mul]
      exact Ideal.mul_mem_right (X 1) _ hp

private lemma sub_lift_evalAtOnePoly_mem (f : MvPolynomial (Fin 2) ℝ) :
    f - liftPolyY (evalAtOnePoly f) ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1} := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [evalAtOnePoly, liftPolyY]
  | add p q hp hq =>
    have heq : p + q - liftPolyY (evalAtOnePoly (p + q)) =
        (p - liftPolyY (evalAtOnePoly p)) + (q - liftPolyY (evalAtOnePoly q)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    fin_cases i
    · change p * X 0 - liftPolyY (evalAtOnePoly (p * X 0)) ∈ _
      have h0 : liftPolyY (evalAtOnePoly (p * X 0)) = liftPolyY (evalAtOnePoly p) := by
        simp [evalAtOnePoly, liftPolyY]
      have heq : p * X 0 - liftPolyY (evalAtOnePoly (p * X 0)) =
          p * (X 0 - 1) + (p - liftPolyY (evalAtOnePoly p)) := by
        rw [h0]
        ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ p (Ideal.subset_span rfl)) hp
    · change p * X 1 - liftPolyY (evalAtOnePoly (p * X 1)) ∈ _
      have h1 : liftPolyY (evalAtOnePoly (p * X 1)) = liftPolyY (evalAtOnePoly p) * X 1 := by
        simp [evalAtOnePoly, liftPolyY]
      rw [h1, ← sub_mul]
      exact Ideal.mul_mem_right (X 1) _ hp

private lemma ker_evalAtZeroPoly :
    RingHom.ker evalAtZeroPoly = Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hf
    have hsub := sub_lift_evalAtZeroPoly_mem f
    rw [hf, map_zero, sub_zero] at hsub
    exact hsub
  · intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    simp [RingHom.mem_ker, evalAtZeroPoly]

private lemma ker_evalAtOnePoly :
    RingHom.ker evalAtOnePoly = Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hf
    have hsub := sub_lift_evalAtOnePoly_mem f
    rw [hf, map_zero, sub_zero] at hsub
    exact hsub
  · intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    simp [RingHom.mem_ker, evalAtOnePoly]

private noncomputable def quotZeroEquivPoly :
    (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)}) ≃+* Polynomial ℝ :=
  (Ideal.quotEquivOfEq ker_evalAtZeroPoly.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := evalAtZeroPoly)
      (fun q ↦ ⟨liftPolyY q, evalAtZeroPoly_comp_liftPolyY q⟩))

private noncomputable def quotOneEquivPoly :
    (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1}) ≃+*
      Polynomial ℝ :=
  (Ideal.quotEquivOfEq ker_evalAtOnePoly.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := evalAtOnePoly)
      (fun q ↦ ⟨liftPolyY q, evalAtOnePoly_comp_liftPolyY q⟩))

public section

/-- In `ℝ[x, y]`, `(x)` and `(x - 1)` are comaximal. -/
theorem parallelLines_isCoprime :
    IsCoprime (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)})
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1}) := by
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨X 0, Ideal.subset_span rfl, -(X 0 - 1),
      (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1}).neg_mem (Ideal.subset_span rfl), ?_⟩
  ring

/-- In `ℝ[x, y]`, `(x) ⊓ (x - 1) = (x) * (x - 1)`. -/
theorem parallelLines_inf_eq_mul :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)} ⊓
      Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1} =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)} *
        Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1} :=
  (Ideal.mul_eq_inf_of_isCoprime parallelLines_isCoprime).symm

/-- In `ℝ[x, y]`, `(x) ⊓ (x - 1) = (x^2 - x)`. -/
theorem parallelLines_inf_eq_span :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)} ⊓
      Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1} =
      Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 - X 0} := by
  rw [parallelLines_inf_eq_mul, Ideal.span_singleton_mul_span_singleton]
  congr 1
  ext p
  simp only [Set.mem_singleton_iff]
  constructor <;> rintro rfl <;> ring

/-- The Chinese Remainder Theorem ring isomorphism
`ℝ[x, y] ⧸ ((x) ⊓ (x - 1)) ≃+* ℝ[y] × ℝ[y]`. -/
noncomputable def parallelLinesCRTEquiv :
    (MvPolynomial (Fin 2) ℝ ⧸
        (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)} ⊓
          Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1})) ≃+*
      Polynomial ℝ × Polynomial ℝ :=
  (Ideal.quotientInfEquivQuotientProd _ _ parallelLines_isCoprime).trans
    (quotZeroEquivPoly.prodCongr quotOneEquivPoly)

/-- Explicit formula for `parallelLinesCRTEquiv` on quotient classes. -/
theorem parallelLinesCRTEquiv_mk (f : MvPolynomial (Fin 2) ℝ) :
    parallelLinesCRTEquiv (Ideal.Quotient.mk _ f) =
      (MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial ℝ), Polynomial.X] f,
       MvPolynomial.eval₂Hom Polynomial.C ![(1 : Polynomial ℝ), Polynomial.X] f) :=
  (rfl)

/-- The Chinese Remainder Theorem ring isomorphism on the principal quotient
`ℝ[x, y] ⧸ (x^2 - x) ≃+* ℝ[y] × ℝ[y]`. -/
noncomputable def parallelLinesSpanCRTEquiv :
    (MvPolynomial (Fin 2) ℝ ⧸
        Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 - X 0}) ≃+*
      Polynomial ℝ × Polynomial ℝ :=
  (Ideal.quotEquivOfEq parallelLines_inf_eq_span.symm).trans parallelLinesCRTEquiv

/-- Explicit formula for `parallelLinesSpanCRTEquiv` on quotient classes. -/
theorem parallelLinesSpanCRTEquiv_mk (f : MvPolynomial (Fin 2) ℝ) :
    parallelLinesSpanCRTEquiv (Ideal.Quotient.mk _ f) =
      (MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial ℝ), Polynomial.X] f,
       MvPolynomial.eval₂Hom Polynomial.C ![(1 : Polynomial ℝ), Polynomial.X] f) :=
  (rfl)

/-- `parallelLinesSpanCRTEquiv` maps the class of `x` to `(0, 1)`. -/
theorem parallelLinesSpanCRTEquiv_mk_X :
    parallelLinesSpanCRTEquiv (Ideal.Quotient.mk _ (X 0 : MvPolynomial (Fin 2) ℝ)) = (0, 1) := by
  rw [parallelLinesSpanCRTEquiv_mk]
  simp

/-- `parallelLinesCRTEquiv` maps the class of `p = x^5 y^7 - x^4 y^7 + y` to `(y, y)`. -/
theorem parallelLinesCRTEquiv_mk_testPoly :
    parallelLinesCRTEquiv (Ideal.Quotient.mk _
      ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 5 * X 1 ^ 7 - X 0 ^ 4 * X 1 ^ 7 + X 1)) =
      (Polynomial.X, Polynomial.X) := by
  rw [parallelLinesCRTEquiv_mk]
  ext <;> simp

/-- In `ℝ[x, y]`, `p = x^5 y^7 - x^4 y^7 + y` lies in `S_{(x) ⊓ (x - 1)}`. -/
theorem parallelLines_testPoly_mem_regDenomSet_inf :
    ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 5 * X 1 ^ 7 - X 0 ^ 4 * X 1 ^ 7 + X 1) ∈
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)} ⊓
        Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1}) := by
  refine mem_regDenomSet_of_ringEquiv parallelLinesCRTEquiv ?_
  rw [parallelLinesCRTEquiv_mk_testPoly]
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ huv
  simp only [Prod.mk_mul_mk, Prod.mk.injEq] at huv
  exact Prod.ext (mul_right_injective₀ Polynomial.X_ne_zero huv.1)
    (mul_right_injective₀ Polynomial.X_ne_zero huv.2)

/-- By comaximality (`regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime`),
`p = x^5 y^7 - x^4 y^7 + y` lies in `S_{(x)} ∩ S_{(x - 1)}`. -/
theorem parallelLines_testPoly_mem_regDenomSet_inter :
    ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 5 * X 1 ^ 7 - X 0 ^ 4 * X 1 ^ 7 + X 1) ∈
      (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ)}) :
          Set (MvPolynomial (Fin 2) ℝ)) ∩
        regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) - 1}) := by
  rw [regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime parallelLines_isCoprime]
  exact parallelLines_testPoly_mem_regDenomSet_inf

end

end ParallelLinesExample

section HighDegreeComaximalExample

private noncomputable def evalZNegThree :
    MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1, -3]

private noncomputable def liftFin2ToFin3 :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 3) ℚ :=
  (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3)).toRingHom

private lemma evalZNegThree_comp_liftFin2ToFin3 (q : MvPolynomial (Fin 2) ℚ) :
    evalZNegThree (liftFin2ToFin3 q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [evalZNegThree, liftFin2ToFin3]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · dsimp only at hp ⊢
      rw [map_mul, map_mul, hp]
      simp [evalZNegThree, liftFin2ToFin3]
    · dsimp only at hp ⊢
      rw [map_mul, map_mul, hp]
      simp [evalZNegThree, liftFin2ToFin3]

private lemma sub_lift_evalZNegThree_mem (f : MvPolynomial (Fin 3) ℚ) :
    f - liftFin2ToFin3 (evalZNegThree f) ∈ Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3} := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [evalZNegThree, liftFin2ToFin3]
  | add p q hp hq =>
    have heq : p + q - liftFin2ToFin3 (evalZNegThree (p + q)) =
        (p - liftFin2ToFin3 (evalZNegThree p)) + (q - liftFin2ToFin3 (evalZNegThree q)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    fin_cases i
    · change p * X 0 - liftFin2ToFin3 (evalZNegThree (p * X 0)) ∈ _
      have h0 : liftFin2ToFin3 (evalZNegThree (p * X 0)) =
          liftFin2ToFin3 (evalZNegThree p) * X 0 := by
        simp [evalZNegThree, liftFin2ToFin3]
      rw [h0, ← sub_mul]
      exact Ideal.mul_mem_right (X 0) _ hp
    · change p * X 1 - liftFin2ToFin3 (evalZNegThree (p * X 1)) ∈ _
      have h1 : liftFin2ToFin3 (evalZNegThree (p * X 1)) =
          liftFin2ToFin3 (evalZNegThree p) * X 1 := by
        simp [evalZNegThree, liftFin2ToFin3]
      rw [h1, ← sub_mul]
      exact Ideal.mul_mem_right (X 1) _ hp
    · change p * X 2 - liftFin2ToFin3 (evalZNegThree (p * X 2)) ∈ _
      have h2 : liftFin2ToFin3 (evalZNegThree (p * X 2)) =
          liftFin2ToFin3 (evalZNegThree p) * (-3) := by
        rw [map_mul, map_mul]
        congr 1
        simp [evalZNegThree, liftFin2ToFin3, map_neg, map_ofNat]
      have heq : p * X 2 - liftFin2ToFin3 (evalZNegThree (p * X 2)) =
          p * (X 2 + 3) + (p - liftFin2ToFin3 (evalZNegThree p)) * (-3) := by
        rw [h2]
        ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ p (Ideal.subset_span rfl))
        (Ideal.mul_mem_right (-3) _ hp)

private lemma ker_evalZNegThree :
    RingHom.ker evalZNegThree = Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hf
    have hsub := sub_lift_evalZNegThree_mem f
    rw [hf, map_zero, sub_zero] at hsub
    exact hsub
  · intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    simp [RingHom.mem_ker, evalZNegThree]

public section

/-- In `ℚ[x, y, z]`, `I = (x^10 + y^10 - 1, z - 3)` and `J = (z + 3)` are comaximal since
`(z - 3) - (z + 3) = -6` is a unit in `ℚ`. -/
theorem highDegComax_isCoprime :
    IsCoprime (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3})
      (Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3}) := by
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨-(C (1 / 6 : ℚ)) * (X 2 - 3),
      Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)),
      C (1 / 6 : ℚ) * (X 2 + 3),
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
  have hcalc : -(C (1 / 6 : ℚ)) * ((X 2 : MvPolynomial (Fin 3) ℚ) - 3) +
      C (1 / 6 : ℚ) * (X 2 + 3) = C (1 / 6 : ℚ) * (3 + 3) := by
    ring
  rw [hcalc]
  have h6 : (3 + 3 : MvPolynomial (Fin 3) ℚ) = C 6 := by
    rw [← map_ofNat C 3, ← map_add]
    norm_num
  rw [h6, ← map_mul]
  norm_num

/-- In `ℚ[x, y, z]`, `I ⊓ J = I * J` for `I = (x^10 + y^10 - 1, z - 3)` and `J = (z + 3)`. -/
theorem highDegComax_inf_eq_mul :
    Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3} ⊓
      Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3} =
      Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3} *
        Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3} :=
  (Ideal.mul_eq_inf_of_isCoprime highDegComax_isCoprime).symm

/-- Explicit two-generator presentation
`I ⊓ J = ((x^10 + y^10 - 1)(z + 3), (z - 3)(z + 3))` in `ℚ[x, y, z]`. -/
theorem highDegComax_inf_eq_span :
    Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3} ⊓
      Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3} =
      Ideal.span
        {((X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1) * (X 2 + 3),
          (X 2 - 3) * (X 2 + 3)} := by
  rw [highDegComax_inf_eq_mul,
    ← Set.pair_eq_singleton ((X 2 : MvPolynomial (Fin 3) ℚ) + 3),
    Ideal.span_pair_mul_span_pair]
  congr 1
  ext p
  simp [or_comm]

/-- Modulo `I = (x^10 + y^10 - 1, z - 3)`, the class of `s = x^10 + y^10` is `1`. -/
theorem highDegComax_testPoly_quot_left :
    Ideal.Quotient.mk
        (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3})
        ((X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10) = 1 := by
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ 1
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (by simp)

/-- In `ℚ[x, y, z]`, `s = x^10 + y^10` lies in `S_{(x^10 + y^10 - 1, z - 3)}`. -/
theorem highDegComax_testPoly_mem_regDenomSet_left :
    ((X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10) ∈
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3}) := by
  refine mem_regDenomSet_of_ringEquiv (RingEquiv.refl _) ?_
  change Function.Injective (fun y ↦
    Ideal.Quotient.mk
        (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3})
        ((X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10) * y)
  rw [highDegComax_testPoly_quot_left]
  intro u v huv
  simpa using huv

/-- Ring isomorphism `ℚ[x, y, z] ⧸ (z + 3) ≃+* ℚ[x, y]` induced by `z ↦ -3`. -/
noncomputable def highDegComaxRightQuotEquiv :
    (MvPolynomial (Fin 3) ℚ ⧸ Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3}) ≃+*
      MvPolynomial (Fin 2) ℚ :=
  (Ideal.quotEquivOfEq ker_evalZNegThree.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := evalZNegThree)
      (fun q ↦ ⟨liftFin2ToFin3 q, evalZNegThree_comp_liftFin2ToFin3 q⟩))

/-- Explicit formula for `highDegComaxRightQuotEquiv` on quotient classes. -/
theorem highDegComaxRightQuotEquiv_mk (f : MvPolynomial (Fin 3) ℚ) :
    highDegComaxRightQuotEquiv (Ideal.Quotient.mk _ f) =
      MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1, -3] f :=
  (rfl)

/-- In `ℚ[x, y, z]`, `s = x^10 + y^10` lies in `S_{(z + 3)}`. -/
theorem highDegComax_testPoly_mem_regDenomSet_right :
    ((X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10) ∈
      regDenomSet (Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3}) := by
  refine mem_regDenomSet_of_ringEquiv highDegComaxRightQuotEquiv ?_
  rw [highDegComaxRightQuotEquiv_mk]
  have himg : MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1, -3]
      ((X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10) =
      (X 0 : MvPolynomial (Fin 2) ℚ) ^ 10 + X 1 ^ 10 := by
    simp
  rw [himg]
  have hne : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 10 + X 1 ^ 10 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (1 : ℚ)) h0
    simp only [map_add, map_pow, eval_X, map_zero] at hev
    norm_num at hev
  exact mul_right_injective₀ hne

/-- In `ℚ[x, y, z]`, `s = x^10 + y^10` lies in `S_I ∩ S_J` for
`I = (x^10 + y^10 - 1, z - 3)` and `J = (z + 3)`. -/
theorem highDegComax_testPoly_mem_regDenomSet_inter :
    ((X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10) ∈
      (regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3}) :
          Set (MvPolynomial (Fin 3) ℚ)) ∩
        regDenomSet (Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3}) :=
  ⟨highDegComax_testPoly_mem_regDenomSet_left, highDegComax_testPoly_mem_regDenomSet_right⟩

/-- By comaximality (`regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime`),
`s = x^10 + y^10` lies in `S_{I ⊓ J}`. -/
theorem highDegComax_testPoly_mem_regDenomSet_inf :
    ((X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10) ∈
      regDenomSet (Ideal.span {(X 0 : MvPolynomial (Fin 3) ℚ) ^ 10 + X 1 ^ 10 - 1, X 2 - 3} ⊓
        Ideal.span {(X 2 : MvPolynomial (Fin 3) ℚ) + 3}) := by
  rw [← SetLike.mem_coe, ← regDenomSet_inter_eq_regDenomSet_inf_of_isCoprime highDegComax_isCoprime]
  exact highDegComax_testPoly_mem_regDenomSet_inter

end

end HighDegreeComaximalExample

end Papers.arxiv_2608_21102

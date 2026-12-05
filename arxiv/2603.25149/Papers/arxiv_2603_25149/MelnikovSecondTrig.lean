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

public import Papers.arxiv_2603_25149.MelnikovFirst
public import Papers.arxiv_2603_25149.ChebyshevFamilies
public import PaperLib.Analysis.Approximation.KernelAndreiefECT

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Melnikov `prop1+1`, Chebyshev Expansion, and Integration by Parts

Formalization of `prop1+1`, Chebyshev cosine expansion `(secondcheply)`/`(equaUk)`, and
integration by parts `(equa9)`–`(equa10-1)` for `arXiv:2603.25149` inside
`namespace Papers.arxiv_2603_25149`.

## Main declarations

* `TwoZoneTrigCoeffs.withZeroA0`, `prop1_add_one`, `isQtildeOddShift_withZeroA0_of_M1_zero`,
  `abelM2_eq_drift_add_signedI_of_M1_zero`: consequences of `M₁ ≡ 0` (`prop1+1`) with `a₀`
  neutrality.
* `chebUTrig`, `chebUTrig_mul_sin`, `hasDerivAt_chebUTrig`, `rQuot`, `rQuotDerivPlus`,
  `rQuotDerivMinus`, `m2Plus`, `m2Minus`, `signedSecondOrderI_mul_alpha_eq`,
  `abelM2_eq_drift_add_m2`: integration by parts `(equa9)` and `(equa10-1)`.

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`), and
  `\label{equa10-1}`.

## Formalization Notes

None for the declarations in this module (the `(equa18)`/`lem5`/`lem6` extraneous `i` factor is
handled in `ErrataWitnesses.lean` and `MelnikovSecondDecomp.lean`).
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set Topology

namespace Papers.arxiv_2603_25149

/-! ### 1. Proposition `prop1+1` and `a₀` Neutrality -/

section Prop1AddOne

/-- Zero out the unused `k = 0` sine coefficients `aP 0` and `aM 0` (since `sin 0 = 0`). -/
def TwoZoneTrigCoeffs.withZeroA0 (c : TwoZoneTrigCoeffs) : TwoZoneTrigCoeffs where
  aP k := if k = 0 then 0 else c.aP k
  aM k := if k = 0 then 0 else c.aM k
  bP := c.bP
  bM := c.bM

@[simp, grind =]
theorem TwoZoneTrigCoeffs.withZeroA0_aP (c : TwoZoneTrigCoeffs) (k : ℕ) :
    c.withZeroA0.aP k = if k = 0 then 0 else c.aP k := by rfl

@[simp, grind =]
theorem TwoZoneTrigCoeffs.withZeroA0_aM (c : TwoZoneTrigCoeffs) (k : ℕ) :
    c.withZeroA0.aM k = if k = 0 then 0 else c.aM k := by rfl

@[simp, grind =]
theorem TwoZoneTrigCoeffs.withZeroA0_bP (c : TwoZoneTrigCoeffs) (k : ℕ) :
    c.withZeroA0.bP k = c.bP k := by rfl

@[simp, grind =]
theorem TwoZoneTrigCoeffs.withZeroA0_bM (c : TwoZoneTrigCoeffs) (k : ℕ) :
    c.withZeroA0.bM k = c.bM k := by rfl

private lemma trigPoly_withZeroA0_aux (m : ℕ) (a a' b : ℕ → ℝ)
    (ha : ∀ k, a' k = if k = 0 then 0 else a k) (θ : ℝ) :
    trigPoly m a' b θ = trigPoly m a b θ := by
  simp only [trigPoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ha k]; split_ifs with hk0 <;> simp [hk0]

/-- `TwoZoneTrigCoeffs.withZeroA0` preserves `evalPlus`. -/
@[grind =]
theorem TwoZoneTrigCoeffs.withZeroA0_evalPlus (c : TwoZoneTrigCoeffs) (m : ℕ) (θ : ℝ) :
    c.withZeroA0.evalPlus m θ = c.evalPlus m θ := by
  rw [evalPlus_apply, evalPlus_apply]
  exact trigPoly_withZeroA0_aux m c.aP c.withZeroA0.aP c.bP c.withZeroA0_aP θ

/-- `TwoZoneTrigCoeffs.withZeroA0` preserves `evalMinus`. -/
@[grind =]
theorem TwoZoneTrigCoeffs.withZeroA0_evalMinus (c : TwoZoneTrigCoeffs) (m : ℕ) (θ : ℝ) :
    c.withZeroA0.evalMinus m θ = c.evalMinus m θ := by
  rw [evalMinus_apply, evalMinus_apply]
  exact trigPoly_withZeroA0_aux m c.aM c.withZeroA0.aM c.bM c.withZeroA0_aM θ

/-- `TwoZoneTrigCoeffs.withZeroA0` preserves `eval`. -/
@[grind =]
theorem TwoZoneTrigCoeffs.withZeroA0_eval (c : TwoZoneTrigCoeffs) (m : ℕ) (θ₁ θ : ℝ) :
    c.withZeroA0.eval m θ₁ θ = c.eval m θ₁ θ := by
  simp only [TwoZoneTrigCoeffs.eval_apply, withZeroA0_evalPlus, withZeroA0_evalMinus]

private lemma withZeroA0_reducedPert1 (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α : ℝ) :
    reducedPert1Plus m P₁ Qtilde₁.withZeroA0 α = reducedPert1Plus m P₁ Qtilde₁ α ∧
      reducedPert1Minus m P₁ Qtilde₁.withZeroA0 α = reducedPert1Minus m P₁ Qtilde₁ α := by
  refine ⟨?_, ?_⟩ <;> ext θ y
  · rw [reducedPert1Plus_apply, reducedPert1Plus_apply, TwoZoneTrigCoeffs.withZeroA0_evalPlus]
  · rw [reducedPert1Minus_apply, reducedPert1Minus_apply, TwoZoneTrigCoeffs.withZeroA0_evalMinus]

/-- `TwoZoneTrigCoeffs.withZeroA0` preserves `abelM1`. -/
theorem abelM1_withZeroA0 (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ : ℝ) :
    abelM1 θ₁ m P₁ Qtilde₁.withZeroA0 α ρ = abelM1 θ₁ m P₁ Qtilde₁ α ρ := by
  obtain ⟨hp, hm⟩ := withZeroA0_reducedPert1 m P₁ Qtilde₁ α
  rw [abelM1_apply, abelM1_apply, hp, hm]

/-- `TwoZoneTrigCoeffs.withZeroA0` preserves `abelS1`. -/
theorem abelS1_withZeroA0 (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (α ρ θ : ℝ) :
    abelS1 θ₁ m P₁ Qtilde₁.withZeroA0 α ρ θ = abelS1 θ₁ m P₁ Qtilde₁ α ρ θ := by
  obtain ⟨hp, hm⟩ := withZeroA0_reducedPert1 m P₁ Qtilde₁ α
  rw [abelS1_apply, abelS1_apply, hp, hm]

/-- `TwoZoneTrigCoeffs.withZeroA0` preserves `abelM2`. -/
theorem abelM2_withZeroA0 (θ₁ : ℝ) (m : ℕ) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs)
    (α ρ : ℝ) :
    abelM2 θ₁ m P₁ P₂ Qtilde₁.withZeroA0 Qtilde₂ α ρ =
      abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ α ρ := by
  obtain ⟨hp, hm⟩ := withZeroA0_reducedPert1 m P₁ Qtilde₁ α
  rw [abelM2_apply, abelM2_apply, hp, hm]

/-- `TwoZoneTrigCoeffs.withZeroA0` preserves `signedSecondOrderI`. -/
theorem signedSecondOrderI_withZeroA0 (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs)
    (α ρ : ℝ) :
    signedSecondOrderI θ₁ m P₁ Qtilde₁.withZeroA0 α ρ =
      signedSecondOrderI θ₁ m P₁ Qtilde₁ α ρ := by
  simp only [signedSecondOrderI_apply, TwoZoneTrigCoeffs.withZeroA0_eval]

private lemma linearIndependent_on_component {N : ℕ} {u : Fin N → ℝ → ℝ} {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent)
    (hu : Real.HasNonvanishingWronskiansOn u C) {c : Fin N → ℝ}
    (hsum : ∀ ρ ∈ C, ∑ i, c i * u i ρ = 0) : ∀ i, c i = 0 := by
  have ⟨a, b, hab, hsub⟩ : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ C := by
    rcases hC with rfl | rfl
    · exact ⟨-4, -3, by norm_num, fun x hx ↦ by
        rw [reducedNegComponent_def, mem_Iio]; linarith [hx.2]⟩
    · exact ⟨1, 2, by norm_num, fun x hx ↦ by
        rw [reducedPosComponent_def, mem_Ioi]; linarith [hx.1]⟩
  have hli := (hu.mono hsub).linearIndependent_on_Ioo hab
  rw [Fintype.linearIndependent_iff] at hli
  exact hli c (funext fun x ↦ by simpa [smul_eq_mul] using hsum x.1 (hsub x.2))

private lemma prop35TupleI_eval (ϑ : ℝ) (m : ℕ) (α ρ : ℝ) (i : Fin (3 * m + 2)) :
    prop35TupleI ϑ m α i ρ =
      if i.1 ≤ m then integCos i.1 0 ϑ ρ α
      else if i.1 ≤ 2 * m then integSin (2 * m + 1 - i.1) 0 ϑ ρ α
      else integCos (i.1 - (2 * m + 1)) ϑ π ρ α := by
  rw [prop35TupleI_apply]
  split_ifs with h1 h2
  · have hca : Fin.cast (by omega : 3 * m + 2 = (2 * 0 + m + (m - 0) + 1) +
        (2 * 0 + m + (m - m) + 1)) i = Fin.castAdd _ ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [hca, prop35TupleSplit_apply_left, trigThetaSinIntegralTuple_apply, integCos_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.trigThetaSinTuple_apply]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte, Nat.mul_zero, show ¬ i.1 - 1 < 0 by omega,
        show i.1 - 1 < m by omega, Nat.sub_zero, Nat.zero_add, Real.trigCos_apply]
      rw [show i.1 - 1 + 1 = i.1 by omega]
  · have hca : Fin.cast (by omega : 3 * m + 2 = (2 * 0 + m + (m - 0) + 1) +
        (2 * 0 + m + (m - m) + 1)) i = Fin.castAdd _ ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [hca, prop35TupleSplit_apply_left, trigThetaSinIntegralTuple_apply, integSin_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.trigThetaSinTuple_apply]
    have hne0 : i.1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, Nat.mul_zero, show ¬ i.1 - 1 < 0 by omega,
      show ¬ i.1 - 1 < m by omega, Nat.zero_add,
      show m - (i.1 - 1 - m) = 2 * m + 1 - i.1 by omega, Real.trigSin_apply]
  · have hna : Fin.cast (by omega : 3 * m + 2 = (2 * 0 + m + (m - 0) + 1) +
        (2 * 0 + m + (m - m) + 1)) i =
        Fin.natAdd (2 * 0 + m + (m - 0) + 1) ⟨i.1 - (2 * m + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hna, prop35TupleSplit_apply_right, trigThetaSinIntegralTuple_apply, integCos_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.trigThetaSinTuple_apply]
    by_cases hk0 : i.1 - (2 * m + 1) = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, Nat.mul_zero,
        show ¬ i.1 - (2 * m + 1) - 1 < 0 by omega,
        show i.1 - (2 * m + 1) - 1 < m by omega, Nat.sub_zero, Nat.zero_add, Real.trigCos_apply]
      rw [show i.1 - (2 * m + 1) - 1 + 1 = i.1 - (2 * m + 1) by omega]

private lemma prop35TuplePi_eval (m : ℕ) (α ρ : ℝ) (i : Fin (2 * m + 1)) :
    prop35TuplePi m α i ρ =
      if i.1 ≤ m then integCos i.1 0 π ρ α else integSin (2 * m + 1 - i.1) 0 π ρ α := by
  rw [prop35TuplePi_apply, trigThetaSinIntegralTuple_apply]
  split_ifs with h1
  · rw [integCos_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.trigThetaSinTuple_apply]
    simp only [Fin.val_cast, Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega), show i.1 - 1 + 1 = i.1 by omega, Real.trigCos_apply]
  · rw [integSin_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.trigThetaSinTuple_apply]
    simp only [Fin.val_cast, Nat.mul_zero, Nat.zero_add, Nat.sub_zero]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), show m - (i.1 - 1 - m) = 2 * m + 1 - i.1 by omega,
      Real.trigSin_apply]

private lemma sum_prop35TupleI_split (ϑ : ℝ) (m : ℕ) (α ρ c0 : ℝ) (cb cs cb2 : ℕ → ℝ) :
    let coeff : Fin (3 * m + 3) → ℝ := fun i ↦
      if i.1 = 0 then c0
      else if i.1 ≤ m + 1 then cb (i.1 - 1)
      else if i.1 ≤ 2 * m + 1 then cs (2 * m + 2 - i.1)
      else cb2 (i.1 - (2 * m + 2))
    let F : Fin (3 * m + 3) → ℝ → ℝ := Fin.cons (fun _ : ℝ ↦ (1 : ℝ)) (prop35TupleI ϑ m α)
    (∑ i : Fin (3 * m + 3), coeff i * F i ρ) =
      c0 + ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 ϑ ρ α +
        ∑ k ∈ Finset.Icc 1 m, cs k * integSin k 0 ϑ ρ α +
        ∑ k ∈ Finset.range (m + 1), cb2 k * integCos k ϑ π ρ α := by
  intro coeff F
  rw [Fin.sum_univ_succ]
  have hF0 : F 0 ρ = 1 := by simp [F]
  rw [hF0, show coeff 0 = c0 from rfl, mul_one]
  let term : ℕ → ℝ := fun x ↦
    if x ≤ m then cb x * integCos x 0 ϑ ρ α
    else if x ≤ 2 * m then cs (2 * m + 1 - x) * integSin (2 * m + 1 - x) 0 ϑ ρ α
    else cb2 (x - (2 * m + 1)) * integCos (x - (2 * m + 1)) ϑ π ρ α
  have heq : (∑ i : Fin (3 * m + 2), coeff i.succ * F i.succ ρ) =
      ∑ x ∈ Finset.range (3 * m + 2), term x := by
    trans ∑ i : Fin (3 * m + 2), term i.1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hFs : F i.succ ρ = prop35TupleI ϑ m α i ρ := by simp [F]
      rw [hFs, prop35TupleI_eval]
      dsimp only [coeff, term]
      split_ifs <;> simp_all
    · exact Fin.sum_univ_eq_sum_range term (3 * m + 2)
  rw [heq, show 3 * m + 2 = (m + 1) + m + (m + 1) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hs1 : (∑ x ∈ Finset.range (m + 1), term x) =
      ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 ϑ ρ α :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      dsimp only [term]; rw [ite_eq_left_iff.mpr (by omega)]
  have hs2 : (∑ x ∈ Finset.range m, term (m + 1 + x)) =
      ∑ k ∈ Finset.Icc 1 m, cs k * integSin k 0 ϑ ρ α := by
    refine Finset.sum_bij (fun x _ ↦ m - x)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hx; omega,
        by have := Finset.mem_range.mp hx; omega⟩)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have := Finset.mem_range.mp hx₁; have := Finset.mem_range.mp hx₂; omega)
      (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun x hx ↦ by
        have hx' := Finset.mem_range.mp hx
        dsimp only [term]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          show 2 * m + 1 - (m + 1 + x) = m - x by omega]
  have hs3 : (∑ x ∈ Finset.range (m + 1), term (m + 1 + m + x)) =
      ∑ k ∈ Finset.range (m + 1), cb2 k * integCos k ϑ π ρ α :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      dsimp only [term]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        show m + 1 + m + k - (2 * m + 1) = k by omega]
  rw [hs1, hs2, hs3]; ring

private lemma sum_prop35TuplePi_split (m : ℕ) (α ρ c0 : ℝ) (cb cs : ℕ → ℝ) :
    let coeff : Fin (2 * m + 2) → ℝ := fun i ↦
      if i.1 = 0 then c0
      else if i.1 ≤ m + 1 then cb (i.1 - 1)
      else cs (2 * m + 2 - i.1)
    let F : Fin (2 * m + 2) → ℝ → ℝ := Fin.cons (fun _ : ℝ ↦ (1 : ℝ)) (prop35TuplePi m α)
    (∑ i : Fin (2 * m + 2), coeff i * F i ρ) =
      c0 + ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 π ρ α +
        ∑ k ∈ Finset.Icc 1 m, cs k * integSin k 0 π ρ α := by
  intro coeff F
  rw [Fin.sum_univ_succ]
  have hF0 : F 0 ρ = 1 := by simp [F]
  rw [hF0, show coeff 0 = c0 from rfl, mul_one]
  let term : ℕ → ℝ := fun x ↦
    if x ≤ m then cb x * integCos x 0 π ρ α
    else cs (2 * m + 1 - x) * integSin (2 * m + 1 - x) 0 π ρ α
  have heq : (∑ i : Fin (2 * m + 1), coeff i.succ * F i.succ ρ) =
      ∑ x ∈ Finset.range (2 * m + 1), term x := by
    trans ∑ i : Fin (2 * m + 1), term i.1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hFs : F i.succ ρ = prop35TuplePi m α i ρ := by simp [F]
      rw [hFs, prop35TuplePi_eval]
      dsimp only [coeff, term]
      split_ifs <;> simp_all
    · exact Fin.sum_univ_eq_sum_range term (2 * m + 1)
  rw [heq, show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
  have hs1 : (∑ x ∈ Finset.range (m + 1), term x) =
      ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 π ρ α :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      dsimp only [term]; rw [ite_eq_left_iff.mpr (by omega)]
  have hs2 : (∑ x ∈ Finset.range m, term (m + 1 + x)) =
      ∑ k ∈ Finset.Icc 1 m, cs k * integSin k 0 π ρ α := by
    refine Finset.sum_bij (fun x _ ↦ m - x)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hx; omega,
        by have := Finset.mem_range.mp hx; omega⟩)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have := Finset.mem_range.mp hx₁; have := Finset.mem_range.mp hx₂; omega)
      (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun x hx ↦ by
        have hx' := Finset.mem_range.mp hx
        dsimp only [term]
        rw [ite_eq_right_iff.mpr (by omega), show 2 * m + 1 - (m + 1 + x) = m - x by omega]
  rw [hs1, hs2]; ring

private lemma component_subset_union {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) :
    C ⊆ reducedNegComponent ∪ reducedPosComponent := by
  rcases hC with rfl | rfl <;> [exact subset_union_left; exact subset_union_right]

private lemma prop1_add_one_coeffs {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) {m : ℕ} {P₁ Qtilde₁ : TwoZoneTrigCoeffs} {α : ℝ}
    (hα : ∀ j : ℕ, α ≠ j) (hM1 : ∀ ρ ∈ C, abelM1 θ₁ m P₁ Qtilde₁ α ρ = 0)
    (hag : θ₁ = 2 * π → Qtilde₁.ZonesAgree m) :
    zoneMeanDrift θ₁ m P₁ = 0 ∧
      (θ₁ ≠ π → ∀ k ≤ m, Qtilde₁.bP k = 0 ∧ Qtilde₁.bM k = 0) ∧
      (θ₁ ≠ π → ∀ k ∈ Finset.Icc 1 m, Qtilde₁.aP k = Qtilde₁.aM k) ∧
      (θ₁ = π → ∀ k ≤ m, Qtilde₁.bP k = -Qtilde₁.bM k) ∧
      (θ₁ = π → ∀ k ∈ Finset.Icc 1 m, Qtilde₁.aP k = Qtilde₁.aM k) := by
  have hCsub := component_subset_union hC
  rcases lt_trichotomy θ₁ π with hltπ | rfl | hgtπ
  · let coeff : Fin (3 * m + 3) → ℝ := fun i ↦
      if i.1 = 0 then zoneMeanDrift θ₁ m P₁
      else if i.1 ≤ m + 1 then Qtilde₁.bP (i.1 - 1) + Qtilde₁.bM (i.1 - 1)
      else if i.1 ≤ 2 * m + 1 then
        Qtilde₁.aP (2 * m + 2 - i.1) - Qtilde₁.aM (2 * m + 2 - i.1)
      else 2 * Qtilde₁.bM (i.1 - (2 * m + 2))
    let F : Fin (3 * m + 3) → ℝ → ℝ := Fin.cons (fun _ : ℝ ↦ (1 : ℝ)) (prop35TupleI θ₁ m α)
    have hc0 : ∀ i, coeff i = 0 := linearIndependent_on_component hC
        (prop3_5_i_cons_one hθ₁.1 hltπ m hα hC) fun ρ hρ ↦ by
      have hsp := sum_prop35TupleI_split θ₁ m α ρ (zoneMeanDrift θ₁ m P₁)
        (fun k ↦ Qtilde₁.bP k + Qtilde₁.bM k) (fun k ↦ Qtilde₁.aP k - Qtilde₁.aM k)
        (fun k ↦ 2 * Qtilde₁.bM k)
      change ∑ i : Fin (3 * m + 3), coeff i * F i ρ = 0
      have h2m : (∑ k ∈ Finset.range (m + 1), (2 * Qtilde₁.bM k) * integCos k θ₁ π ρ α) =
          2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bM k * integCos k θ₁ π ρ α := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hsp, h2m, ← prop1_case1 θ₁ m P₁ Qtilde₁ α (hCsub hρ), hM1 ρ hρ]
    refine ⟨hc0 0, fun _ k hk ↦ ?_, fun _ k hk ↦ ?_, fun h ↦ absurd h hltπ.ne,
      fun h ↦ absurd h hltπ.ne⟩
    · have hbm : Qtilde₁.bM k = 0 := by
        have h := hc0 ⟨2 * m + 2 + k, by omega⟩
        dsimp only [coeff] at h
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), show 2 * m + 2 + k - (2 * m + 2) = k by omega] at h
        linarith
      have hbp : Qtilde₁.bP k + Qtilde₁.bM k = 0 := by
        have h := hc0 ⟨k + 1, by omega⟩
        dsimp only [coeff] at h
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          show k + 1 - 1 = k by omega] at h
        exact h
      exact ⟨by linarith, hbm⟩
    · rw [Finset.mem_Icc] at hk
      have h := hc0 ⟨2 * m + 2 - k, by omega⟩
      dsimp only [coeff] at h
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega), show 2 * m + 2 - (2 * m + 2 - k) = k by omega] at h
      linarith
  · let coeff : Fin (2 * m + 2) → ℝ := fun i ↦
      if i.1 = 0 then zoneMeanDrift π m P₁
      else if i.1 ≤ m + 1 then Qtilde₁.bP (i.1 - 1) + Qtilde₁.bM (i.1 - 1)
      else Qtilde₁.aP (2 * m + 2 - i.1) - Qtilde₁.aM (2 * m + 2 - i.1)
    let F : Fin (2 * m + 2) → ℝ → ℝ := Fin.cons (fun _ : ℝ ↦ (1 : ℝ)) (prop35TuplePi m α)
    have hc0 : ∀ i, coeff i = 0 := linearIndependent_on_component hC
        (prop3_5_i_pi_cons_one m hα hC) fun ρ hρ ↦ by
      have hsp := sum_prop35TuplePi_split m α ρ (zoneMeanDrift π m P₁)
        (fun k ↦ Qtilde₁.bP k + Qtilde₁.bM k) (fun k ↦ Qtilde₁.aP k - Qtilde₁.aM k)
      change ∑ i : Fin (2 * m + 2), coeff i * F i ρ = 0
      rw [hsp, ← prop1_case3_pi m P₁ Qtilde₁ α (hCsub hρ), hM1 ρ hρ]
    refine ⟨hc0 0, fun h ↦ absurd rfl h, fun h ↦ absurd rfl h, fun _ k hk ↦ ?_, fun _ k hk ↦ ?_⟩
    · have h := hc0 ⟨k + 1, by omega⟩
      dsimp only [coeff] at h
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        show k + 1 - 1 = k by omega] at h
      linarith
    · rw [Finset.mem_Icc] at hk
      have h := hc0 ⟨2 * m + 2 - k, by omega⟩
      dsimp only [coeff] at h
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        show 2 * m + 2 - (2 * m + 2 - k) = k by omega] at h
      linarith
  · rcases eq_or_lt_of_le hθ₁.2 with rfl | hlt2π
    · let coeff : Fin (m + 2) → ℝ := fun i ↦
        if i.1 = 0 then zoneMeanDrift (2 * π) m P₁ else 2 * Qtilde₁.bP (i.1 - 1)
      let F : Fin (m + 2) → ℝ → ℝ := Fin.cons (fun _ : ℝ ↦ (1 : ℝ)) (prop35TupleCos m α)
      have hc0 : ∀ i, coeff i = 0 := linearIndependent_on_component hC
          (prop3_5_i_cos_cons_one m hα hC) fun ρ hρ ↦ by
        change ∑ i : Fin (m + 2), coeff i * F i ρ = 0
        rw [Fin.sum_univ_succ]
        have hF0 : F 0 ρ = 1 := by simp [F]
        rw [hF0, show coeff 0 = zoneMeanDrift (2 * π) m P₁ from rfl, mul_one]
        have hsum : (∑ i : Fin (m + 1), coeff i.succ * F i.succ ρ) =
            2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bP k * integCos k 0 π ρ α := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ (m + 1)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hFs : F k.succ ρ = prop35TupleCos m α k ρ := by simp [F]
          rw [hFs, prop35TupleCos_apply]
          dsimp only [coeff]
          rw [ite_eq_right_iff.mpr (by simp), Fin.val_succ, Nat.add_sub_cancel]
          ring
        rw [hsum, ← prop1_case3_two_pi m P₁ Qtilde₁ α (hCsub hρ), hM1 ρ hρ]
      have hag' := (TwoZoneTrigCoeffs.zonesAgree_iff m Qtilde₁).mp (hag rfl)
      refine ⟨hc0 0, fun _ k hk ↦ ?_, fun _ k hk ↦ ?_, fun h ↦ absurd h (by linarith [pi_pos]),
        fun h ↦ absurd h (by linarith [pi_pos])⟩
      · have hbp : Qtilde₁.bP k = 0 := by
          have h := hc0 ⟨k + 1, by omega⟩
          dsimp only [coeff] at h
          rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel] at h
          linarith
        exact ⟨hbp, (hag' k hk).2 ▸ hbp⟩
      · exact (hag' k (Finset.mem_Icc.mp hk).2).1
    · let ϑ := 2 * π - θ₁
      have hϑ0 : 0 < ϑ := by dsimp [ϑ]; linarith
      have hϑπ : ϑ < π := by dsimp [ϑ]; linarith
      let coeff : Fin (3 * m + 3) → ℝ := fun i ↦
        if i.1 = 0 then zoneMeanDrift θ₁ m P₁
        else if i.1 ≤ m + 1 then Qtilde₁.bP (i.1 - 1) + Qtilde₁.bM (i.1 - 1)
        else if i.1 ≤ 2 * m + 1 then
          Qtilde₁.aP (2 * m + 2 - i.1) - Qtilde₁.aM (2 * m + 2 - i.1)
        else 2 * Qtilde₁.bP (i.1 - (2 * m + 2))
      let F : Fin (3 * m + 3) → ℝ → ℝ := Fin.cons (fun _ : ℝ ↦ (1 : ℝ)) (prop35TupleI ϑ m α)
      have hc0 : ∀ i, coeff i = 0 := linearIndependent_on_component hC
          (prop3_5_i_cons_one hϑ0 hϑπ m hα hC) fun ρ hρ ↦ by
        have hsp := sum_prop35TupleI_split ϑ m α ρ (zoneMeanDrift θ₁ m P₁)
          (fun k ↦ Qtilde₁.bP k + Qtilde₁.bM k) (fun k ↦ Qtilde₁.aP k - Qtilde₁.aM k)
          (fun k ↦ 2 * Qtilde₁.bP k)
        change ∑ i : Fin (3 * m + 3), coeff i * F i ρ = 0
        have h2m : (∑ k ∈ Finset.range (m + 1), (2 * Qtilde₁.bP k) * integCos k ϑ π ρ α) =
            2 * ∑ k ∈ Finset.range (m + 1), Qtilde₁.bP k * integCos k ϑ π ρ α := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hsp, h2m, ← prop1_case2 θ₁ m P₁ Qtilde₁ α (hCsub hρ), hM1 ρ hρ]
      refine ⟨hc0 0, fun _ k hk ↦ ?_, fun _ k hk ↦ ?_, fun h ↦ absurd h hgtπ.ne',
        fun h ↦ absurd h hgtπ.ne'⟩
      · have hbp : Qtilde₁.bP k = 0 := by
          have h := hc0 ⟨2 * m + 2 + k, by omega⟩
          dsimp only [coeff] at h
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), show 2 * m + 2 + k - (2 * m + 2) = k by omega] at h
          linarith
        have hbm : Qtilde₁.bP k + Qtilde₁.bM k = 0 := by
          have h := hc0 ⟨k + 1, by omega⟩
          dsimp only [coeff] at h
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
            show k + 1 - 1 = k by omega] at h
          exact h
        exact ⟨hbp, by linarith⟩
      · rw [Finset.mem_Icc] at hk
        have h := hc0 ⟨2 * m + 2 - k, by omega⟩
        dsimp only [coeff] at h
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega), show 2 * m + 2 - (2 * m + 2 - k) = k by omega] at h
        linarith

/-- Coefficient symmetry `IsQtildeOddShift m θ₁ Qtilde₁.withZeroA0` deduced from `M₁ ≡ 0` on a
connected component `C` (`prop1+1`). -/
theorem isQtildeOddShift_withZeroA0_of_M1_zero {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) {m : ℕ} {P₁ Qtilde₁ : TwoZoneTrigCoeffs} {α : ℝ}
    (hα : ∀ j : ℕ, α ≠ j) (hM1 : ∀ ρ ∈ C, abelM1 θ₁ m P₁ Qtilde₁ α ρ = 0)
    (hag : θ₁ = 2 * π → Qtilde₁.ZonesAgree m) :
    IsQtildeOddShift m θ₁ Qtilde₁.withZeroA0 := by
  obtain ⟨-, hbp, hap, hbp_pi, hap_pi⟩ := prop1_add_one_coeffs hC hθ₁ hα hM1 hag
  rw [isQtildeOddShift_iff]
  by_cases hpi : θ₁ = π
  · right
    refine ⟨hpi, fun k hk ↦ ⟨?_, ?_⟩⟩
    · simp only [TwoZoneTrigCoeffs.withZeroA0_bP, TwoZoneTrigCoeffs.withZeroA0_bM]
      exact hbp_pi hpi k hk
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [TwoZoneTrigCoeffs.withZeroA0_aP, TwoZoneTrigCoeffs.withZeroA0_aM, hk0,
          ↓reduceIte]
        exact hap_pi hpi k (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩)
  · left
    refine ⟨hpi, fun k hk ↦ ⟨?_, ?_, ?_⟩⟩
    · simpa using (hbp hpi k hk).1
    · simpa using (hbp hpi k hk).2
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [TwoZoneTrigCoeffs.withZeroA0_aP, TwoZoneTrigCoeffs.withZeroA0_aM, hk0,
          ↓reduceIte]
        exact hap hpi k (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩)

/-- Proposition `prop1+1` (`L540-556`): vanishing of `abelM1` on a connected component `C` forces
`zoneMeanDrift θ₁ m P₁ = 0`, oddness of `θ ↦ Qtilde₁.eval m θ₁ (θ + π)` away from `0`, and the
exact coefficient identities (`k ∈ Finset.Icc 1 m` for `aP, aM`, all `k ≤ m` for `bP, bM`). -/
theorem prop1_add_one {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) {m : ℕ} {P₁ Qtilde₁ : TwoZoneTrigCoeffs} {α : ℝ}
    (hα : ∀ j : ℕ, α ≠ j) (hM1 : ∀ ρ ∈ C, abelM1 θ₁ m P₁ Qtilde₁ α ρ = 0)
    (hag : θ₁ = 2 * π → Qtilde₁.ZonesAgree m) :
    zoneMeanDrift θ₁ m P₁ = 0 ∧
      (∀ θ : ℝ, θ ≠ 0 → Qtilde₁.eval m θ₁ (-θ + π) = -Qtilde₁.eval m θ₁ (θ + π)) ∧
      (θ₁ ≠ π → ∀ k ≤ m, Qtilde₁.bP k = 0 ∧ Qtilde₁.bM k = 0) ∧
      (θ₁ ≠ π → ∀ k ∈ Finset.Icc 1 m, Qtilde₁.aP k = Qtilde₁.aM k) ∧
      (θ₁ = π → ∀ k ≤ m, Qtilde₁.bP k = -Qtilde₁.bM k) ∧
      (θ₁ = π → ∀ k ∈ Finset.Icc 1 m, Qtilde₁.aP k = Qtilde₁.aM k) := by
  obtain ⟨hd, h1, h2, h3, h4⟩ := prop1_add_one_coeffs hC hθ₁ hα hM1 hag
  have hodd := isQtildeOddShift_withZeroA0_of_M1_zero hC hθ₁ hα hM1 hag
  refine ⟨hd, fun θ hθ ↦ ?_, h1, h2, h3, h4⟩
  rw [← TwoZoneTrigCoeffs.withZeroA0_eval Qtilde₁ m θ₁ (-θ + π),
    ← TwoZoneTrigCoeffs.withZeroA0_eval Qtilde₁ m θ₁ (θ + π)]
  exact isQtildeOddShift_eval_neg_add_pi hodd hθ

/-- Reduction `(equa7-2)` deduced directly from `M₁ ≡ 0` on `C`, without requiring `aP 0 = aM 0`. -/
theorem abelM2_eq_drift_add_signedI_of_M1_zero {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) {m : ℕ} (P₁ P₂ : TwoZoneTrigCoeffs)
    {Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs} {α : ℝ} (hα : ∀ j : ℕ, α ≠ j)
    (hM1 : ∀ ρ' ∈ C, abelM1 θ₁ m P₁ Qtilde₁ α ρ' = 0)
    (hag : θ₁ = 2 * π → Qtilde₁.ZonesAgree m) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
      zoneMeanDrift θ₁ m P₂ +
        (∫ θ in (0 : ℝ)..θ₁, Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α) +
        (∫ θ in θ₁..(2 * π), Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α) +
        α * signedSecondOrderI θ₁ m P₁ Qtilde₁ α ρ := by
  have hodd := isQtildeOddShift_withZeroA0_of_M1_zero hC hθ₁ hα hM1 hag
  rw [← abelM2_withZeroA0, abelM2_eq_drift_add_signedI hθ₁ m P₁ P₂ hodd α hρ,
    signedSecondOrderI_withZeroA0]

end Prop1AddOne

/-! ### 2. Chebyshev Cosine Expansion `chebUTrig` and Integration by Parts -/

section ChebUAndIBP

/-- Trigonometric representation of the Chebyshev polynomial of the second kind
`U_j(cos θ) = (1 + (-1)^j)/2 + 2 ∑_{j ≥ i ≥ 1, step=-2} cos(iθ)` (`equaUk`). -/
def chebUTrig (j : ℕ) (θ : ℝ) : ℝ :=
  (if Even j then 1 else 0) +
    2 * ∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ Even (j - i)), cos ((i : ℝ) * θ)

theorem chebUTrig_def (j : ℕ) (θ : ℝ) :
    chebUTrig j θ = (if Even j then 1 else 0) +
      2 * ∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ Even (j - i)), cos ((i : ℝ) * θ) := by rfl

@[simp, grind =]
theorem chebUTrig_apply (j : ℕ) (θ : ℝ) :
    chebUTrig j θ = (if Even j then 1 else 0) +
      2 * ∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ Even (j - i)), cos ((i : ℝ) * θ) := by rfl

private lemma even_add_two_iff (k : ℕ) : Even (k + 2) ↔ Even k := by
  simp [Nat.even_iff]

private lemma filter_even_sub_add_two (j : ℕ) :
    (Finset.Icc 1 (j + 2)).filter (fun i ↦ Even (j + 2 - i)) =
      insert (j + 2) ((Finset.Icc 1 j).filter (fun i ↦ Even (j - i))) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hi1, hij2⟩, hev⟩
    rcases Nat.lt_or_eq_of_le hij2 with hlt | rfl
    · have hij : i ≤ j := by
        by_contra h
        have hieq : i = j + 1 := by omega
        subst hieq
        simp [show j + 2 - (j + 1) = 1 by omega] at hev
      right; refine ⟨⟨hi1, hij⟩, ?_⟩
      rwa [show j + 2 - i = (j - i) + 2 by omega, even_add_two_iff] at hev
    · left; rfl
  · rintro (rfl | ⟨⟨hi1, hij⟩, hev⟩)
    · exact ⟨⟨by omega, le_rfl⟩, by simp⟩
    · refine ⟨⟨hi1, by omega⟩, ?_⟩
      rwa [show j + 2 - i = (j - i) + 2 by omega, even_add_two_iff]

/-- Two-step recurrence `chebUTrig (j + 2) θ = chebUTrig j θ + 2 * cos ((j + 2) * θ)`. -/
theorem chebUTrig_add_two (j : ℕ) (θ : ℝ) :
    chebUTrig (j + 2) θ = chebUTrig j θ + 2 * cos ((j + 2 : ℝ) * θ) := by
  have hnot : j + 2 ∉ (Finset.Icc 1 j).filter (fun i ↦ Even (j - i)) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hev : Even (j + 2) ↔ Even j := even_add_two_iff j
  simp only [chebUTrig_apply, filter_even_sub_add_two, Finset.sum_insert hnot, hev]
  push_cast; ring

/-- Exact identity `(secondcheply)`: `chebUTrig j θ * sin θ = sin ((j + 1) * θ)` for all `θ`. -/
theorem chebUTrig_mul_sin (j : ℕ) (θ : ℝ) :
    chebUTrig j θ * sin θ = sin (((j + 1 : ℕ) : ℝ) * θ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [chebUTrig_apply]
  | one =>
    have h1 : (Finset.Icc 1 1).filter (fun i ↦ Even (1 - i)) = {1} := by decide
    rw [chebUTrig_apply, h1, ite_eq_right_iff.mpr (by decide), Finset.sum_singleton, zero_add]
    simp [Real.sin_two_mul]; ring
  | more j ih0 _ =>
    rw [chebUTrig_add_two, add_mul, ih0]
    have hdiff : sin (((j + 3 : ℕ) : ℝ) * θ) - sin (((j + 1 : ℕ) : ℝ) * θ) =
        2 * cos ((j + 2 : ℝ) * θ) * sin θ := by
      have h1 : (((j + 3 : ℕ) : ℝ) * θ) = (j + 2 : ℝ) * θ + θ := by push_cast; ring
      have h2 : (((j + 1 : ℕ) : ℝ) * θ) = (j + 2 : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, sin_add, sin_sub]; ring
    linarith

/-- Derivative of `chebUTrig j` (`equa15`). -/
theorem hasDerivAt_chebUTrig (j : ℕ) (θ : ℝ) :
    HasDerivAt (chebUTrig j)
      (-2 * ∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ Even (j - i)), (i : ℝ) * sin ((i : ℝ) * θ))
      θ := by
  have heq : chebUTrig j = fun t ↦ (if Even j then 1 else 0) +
      2 * ∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ Even (j - i)), cos ((i : ℝ) * t) :=
    funext (chebUTrig_apply j)
  rw [heq]
  have hsum : HasDerivAt
      (fun t ↦ ∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ Even (j - i)), cos ((i : ℝ) * t))
      (∑ i ∈ (Finset.Icc 1 j).filter (fun i ↦ Even (j - i)), -((i : ℝ) * sin ((i : ℝ) * θ))) θ :=
    HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_cos ((i : ℝ) * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (i : ℝ))).congr_deriv (by simp; ring)
  refine ((hasDerivAt_const θ _).add (hsum.const_mul 2)).congr_deriv ?_
  rw [Finset.sum_neg_distrib]; ring

/-- Value `chebUTrig j 0 = j + 1`. -/
theorem chebUTrig_zero_eval (j : ℕ) : chebUTrig j 0 = (j + 1 : ℝ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [chebUTrig_apply]
  | one =>
    have h1 : (Finset.Icc 1 1).filter (fun i ↦ Even (1 - i)) = {1} := by decide
    rw [chebUTrig_apply, h1, ite_eq_right_iff.mpr (by decide), Finset.sum_singleton]; norm_num
  | more j ih0 _ =>
    rw [chebUTrig_add_two, ih0, mul_zero, cos_zero]; push_cast; ring

/-- Value `chebUTrig j π = (-1) ^ j * (j + 1)`. -/
theorem chebUTrig_pi_eval (j : ℕ) : chebUTrig j π = (-1 : ℝ) ^ j * (j + 1 : ℝ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [chebUTrig_apply]
  | one =>
    have h1 : (Finset.Icc 1 1).filter (fun i ↦ Even (1 - i)) = {1} := by decide
    rw [chebUTrig_apply, h1, ite_eq_right_iff.mpr (by decide), Finset.sum_singleton]; norm_num
  | more j ih0 _ =>
    rw [chebUTrig_add_two, ih0, show (j + 2 : ℝ) * π = ((j + 2 : ℕ) : ℝ) * π by push_cast; ring,
      cos_nat_mul_pi, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
    push_cast; ring

/-- Smooth quotient `R(θ) / sin θ = (∑_{k=1}^m c̃_{1k}^+ U_{k-1}(cos θ)) ∫₀^θ P₁(s) ds`
extended analytically across `θ = 0, π, 2π` without division by zero. -/
def rQuot (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s

theorem rQuot_def (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) :
    rQuot θ₁ m P₁ Qtilde₁ θ =
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) *
        ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s := by rfl

@[simp, grind =]
theorem rQuot_apply (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) :
    rQuot θ₁ m P₁ Qtilde₁ θ =
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) *
        ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s := by rfl

/-- Smooth derivative `(R(θ) / sin θ)'` on the first zone `[0, θ₁]`. -/
def rQuotDerivPlus (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) : ℝ :=
  (-2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
      ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), (i : ℝ) * sin ((i : ℝ) * θ)) *
    (∫ s in (0 : ℝ)..θ, P₁.evalPlus m s) +
  (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * P₁.evalPlus m θ

theorem rQuotDerivPlus_def (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) :
    rQuotDerivPlus m P₁ Qtilde₁ θ =
      (-2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
            (i : ℝ) * sin ((i : ℝ) * θ)) *
        (∫ s in (0 : ℝ)..θ, P₁.evalPlus m s) +
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * P₁.evalPlus m θ := by rfl

@[simp, grind =]
theorem rQuotDerivPlus_apply (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) :
    rQuotDerivPlus m P₁ Qtilde₁ θ =
      (-2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
            (i : ℝ) * sin ((i : ℝ) * θ)) *
        (∫ s in (0 : ℝ)..θ, P₁.evalPlus m s) +
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * P₁.evalPlus m θ := by rfl

/-- Smooth derivative `(R(θ) / sin θ)'` on the second zone `[θ₁, 2π]`. -/
def rQuotDerivMinus (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) : ℝ :=
  (-2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
      ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), (i : ℝ) * sin ((i : ℝ) * θ)) *
    ((∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) + ∫ s in θ₁..θ, P₁.evalMinus m s) +
  (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * P₁.evalMinus m θ

theorem rQuotDerivMinus_def (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) :
    rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ =
      (-2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
            (i : ℝ) * sin ((i : ℝ) * θ)) *
        ((∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) + ∫ s in θ₁..θ, P₁.evalMinus m s) +
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * P₁.evalMinus m θ := by rfl

@[simp, grind =]
theorem rQuotDerivMinus_apply (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) :
    rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ =
      (-2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
            (i : ℝ) * sin ((i : ℝ) * θ)) *
        ((∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) + ∫ s in θ₁..θ, P₁.evalMinus m s) +
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * P₁.evalMinus m θ := by rfl

/-- First-zone integrand `m₂^+(θ) = Qtilde₂^+(θ) - (R(θ)/sin θ)'` from `(m2)`. -/
def m2Plus (m : ℕ) (P₁ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (θ : ℝ) : ℝ :=
  Qtilde₂.evalPlus m θ - rQuotDerivPlus m P₁ Qtilde₁ θ

theorem m2Plus_def (m : ℕ) (P₁ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (θ : ℝ) :
    m2Plus m P₁ Qtilde₁ Qtilde₂ θ =
      Qtilde₂.evalPlus m θ - rQuotDerivPlus m P₁ Qtilde₁ θ := by rfl

@[simp, grind =]
theorem m2Plus_apply (m : ℕ) (P₁ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (θ : ℝ) :
    m2Plus m P₁ Qtilde₁ Qtilde₂ θ =
      Qtilde₂.evalPlus m θ - rQuotDerivPlus m P₁ Qtilde₁ θ := by rfl

/-- Second-zone integrand `m₂^-(θ) = Qtilde₂^-(θ) - (R(θ)/sin θ)'` from `(m2)`. -/
def m2Minus (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (θ : ℝ) : ℝ :=
  Qtilde₂.evalMinus m θ - rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ

theorem m2Minus_def (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (θ : ℝ) :
    m2Minus θ₁ m P₁ Qtilde₁ Qtilde₂ θ =
      Qtilde₂.evalMinus m θ - rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ := by rfl

@[simp, grind =]
theorem m2Minus_apply (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (θ : ℝ) :
    m2Minus θ₁ m P₁ Qtilde₁ Qtilde₂ θ =
      Qtilde₂.evalMinus m θ - rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ := by rfl

private def trigAntideriv (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  b 0 * θ + ∑ k ∈ Finset.Icc 1 m,
    ((b k / (k : ℝ)) * sin ((k : ℝ) * θ) - (a k / (k : ℝ)) * cos ((k : ℝ) * θ))

private lemma hasDerivAt_trigAntideriv (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (trigAntideriv m a b) (trigPoly m a b θ) θ := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ k ∈ Finset.Icc 1 m,
        ((b k / (k : ℝ)) * sin ((k : ℝ) * t) - (a k / (k : ℝ)) * cos ((k : ℝ) * t)))
      (∑ k ∈ Finset.Icc 1 m, (a k * sin ((k : ℝ) * θ) + b k * cos ((k : ℝ) * θ))) θ :=
    HasDerivAt.fun_sum fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 := ((hasDerivAt_sin ((k : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (k : ℝ))).const_mul (b k / (k : ℝ))
      have h2 := ((hasDerivAt_cos ((k : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (k : ℝ))).const_mul (a k / (k : ℝ))
      refine (h1.sub h2).congr_deriv ?_
      simp only [mul_one]; field_simp [hk0]; ring
  refine ((by simpa using (hasDerivAt_id θ).const_mul (b 0) :
    HasDerivAt (fun t ↦ b 0 * t) (b 0) θ).add hsum).congr_deriv ?_
  rw [trigPoly_eq_const_add_Icc]

private lemma continuous_trigAntideriv (m : ℕ) (a b : ℕ → ℝ) :
    Continuous (trigAntideriv m a b) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_trigAntideriv m a b θ).continuousAt

private lemma integral_trigPoly_eq_sub (m : ℕ) (a b : ℕ → ℝ) (θ₀ θ : ℝ) :
    (∫ s in θ₀..θ, trigPoly m a b s) = trigAntideriv m a b θ - trigAntideriv m a b θ₀ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_trigAntideriv m a b t)
    ((contDiff_trigPoly m a b (n := 0)).continuous.intervalIntegrable θ₀ θ)

private lemma hasDerivAt_chebU_sum (m : ℕ) (ctilde : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∑ k ∈ Finset.Icc 1 m, ctilde k * chebUTrig (k - 1) t)
      (-2 * ∑ k ∈ Finset.Icc 2 m, ctilde k *
        ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
          (i : ℝ) * sin ((i : ℝ) * θ)) θ := by
  have hsum : HasDerivAt (fun t ↦ ∑ k ∈ Finset.Icc 1 m, ctilde k * chebUTrig (k - 1) t)
      (∑ k ∈ Finset.Icc 1 m, ctilde k * (-2 * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter
        (fun i ↦ Even (k - 1 - i)), (i : ℝ) * sin ((i : ℝ) * θ))) θ :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_chebUTrig (k - 1) θ).const_mul (ctilde k)
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.filter_empty,
      Finset.sum_empty, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma continuous_chebU_sum (m : ℕ) (ctilde : ℕ → ℝ) :
    Continuous (fun t ↦ ∑ k ∈ Finset.Icc 1 m, ctilde k * chebUTrig (k - 1) t) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_chebU_sum m ctilde θ).continuousAt

private lemma integral_eval_eq_plus_of_le {m : ℕ} (P₁ : TwoZoneTrigCoeffs) {θ₁ θ : ℝ}
    (h0 : 0 ≤ θ) (hθ : θ ≤ θ₁) :
    (∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s) = ∫ s in (0 : ℝ)..θ, P₁.evalPlus m s := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s ∂volume, s ≠ θ₁ := MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hne] with s hs hmem
  rw [uIoc_of_le h0] at hmem
  have hlt : s < θ₁ := lt_of_le_of_ne (hmem.2.trans hθ) hs
  rw [TwoZoneTrigCoeffs.eval_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]

private lemma integral_eval_eq_minus_of_le {m : ℕ} (P₁ : TwoZoneTrigCoeffs) {θ₁ θ : ℝ}
    (h0 : 0 ≤ θ₁) (hθ : θ₁ ≤ θ) :
    (∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s) =
      (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) + ∫ s in θ₁..θ, P₁.evalMinus m s := by
  have hint_P : ∀ a b, IntervalIntegrable (fun s ↦ P₁.eval m θ₁ s) volume a b := fun a b ↦ by
    have heq : (fun s ↦ P₁.eval m θ₁ s) =
        fun s ↦ if s < θ₁ then P₁.evalPlus m s else P₁.evalMinus m s :=
      funext (TwoZoneTrigCoeffs.eval_apply m θ₁ P₁)
    rw [heq]
    have hp : Continuous (P₁.evalPlus m) :=
      (contDiff_trigPoly m P₁.aP P₁.bP (n := 0)).continuous.congr
        fun s ↦ (TwoZoneTrigCoeffs.evalPlus_apply m P₁ s).symm
    have hm : Continuous (P₁.evalMinus m) :=
      (contDiff_trigPoly m P₁.aM P₁.bM (n := 0)).continuous.congr
        fun s ↦ (TwoZoneTrigCoeffs.evalMinus_apply m P₁ s).symm
    refine ((hp.norm.add hm.norm).intervalIntegrable a b).mono_fun'
      ((hp.measurable.ite measurableSet_Iio hm.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_P 0 θ₁) (hint_P θ₁ θ),
    integral_eval_eq_plus_of_le P₁ h0 le_rfl]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hmem ↦ ?_)
  rw [uIoc_of_le hθ] at hmem
  rw [TwoZoneTrigCoeffs.eval_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hmem.1.le))]

private lemma continuous_evalPlus' (m : ℕ) (c : TwoZoneTrigCoeffs) :
    Continuous (c.evalPlus m) :=
  (contDiff_trigPoly m c.aP c.bP (n := 0)).continuous.congr
    fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m c θ).symm

private lemma continuous_evalMinus' (m : ℕ) (c : TwoZoneTrigCoeffs) :
    Continuous (c.evalMinus m) :=
  (contDiff_trigPoly m c.aM c.bM (n := 0)).continuous.congr
    fun θ ↦ (TwoZoneTrigCoeffs.evalMinus_apply m c θ).symm

private lemma continuous_rQuotDerivPlus (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) :
    Continuous (rQuotDerivPlus m P₁ Qtilde₁) := by
  have heq : rQuotDerivPlus m P₁ Qtilde₁ = fun θ ↦
      (-2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
            (i : ℝ) * sin ((i : ℝ) * θ)) *
        (trigAntideriv m P₁.aP P₁.bP θ - trigAntideriv m P₁.aP P₁.bP 0) +
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * P₁.evalPlus m θ := by
    ext θ; simp only [rQuotDerivPlus_apply, TwoZoneTrigCoeffs.evalPlus_apply,
      integral_trigPoly_eq_sub]
  rw [heq]
  have h1 : Continuous (fun θ ↦ -2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
      ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
        (i : ℝ) * sin ((i : ℝ) * θ)) := by fun_prop
  exact (h1.mul ((continuous_trigAntideriv m P₁.aP P₁.bP).sub continuous_const)).add
    ((continuous_chebU_sum m Qtilde₁.aP).mul (continuous_evalPlus' m P₁))

private lemma continuous_rQuotDerivMinus (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) :
    Continuous (rQuotDerivMinus θ₁ m P₁ Qtilde₁) := by
  have heq : rQuotDerivMinus θ₁ m P₁ Qtilde₁ = fun θ ↦
      (-2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
            (i : ℝ) * sin ((i : ℝ) * θ)) *
        ((∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) +
          (trigAntideriv m P₁.aM P₁.bM θ - trigAntideriv m P₁.aM P₁.bM θ₁)) +
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * P₁.evalMinus m θ := by
    ext θ; simp only [rQuotDerivMinus_apply, TwoZoneTrigCoeffs.evalMinus_apply,
      integral_trigPoly_eq_sub]
  rw [heq]
  have h1 : Continuous (fun θ ↦ -2 * ∑ k ∈ Finset.Icc 2 m, Qtilde₁.aP k *
      ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
        (i : ℝ) * sin ((i : ℝ) * θ)) := by fun_prop
  exact (h1.mul (continuous_const.add
    ((continuous_trigAntideriv m P₁.aM P₁.bM).sub continuous_const))).add
    ((continuous_chebU_sum m Qtilde₁.aP).mul (continuous_evalMinus' m P₁))

/-- Integration-by-parts formula `(equa9)` for `α * I(ρ)` whenever `zoneMeanDrift θ₁ m P₁ = 0` and
`Qtilde₁` has zero cosine parts and matching zone sine parts (`1 ≤ k ≤ m`). -/
theorem signedSecondOrderI_mul_alpha_eq {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) (m : ℕ)
    {P₁ Qtilde₁ : TwoZoneTrigCoeffs} (hdrift : zoneMeanDrift θ₁ m P₁ = 0)
    (hb : ∀ k ≤ m, Qtilde₁.bP k = 0 ∧ Qtilde₁.bM k = 0)
    (ha : ∀ k ∈ Finset.Icc 1 m, Qtilde₁.aP k = Qtilde₁.aM k) (α : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    α * signedSecondOrderI θ₁ m P₁ Qtilde₁ α ρ =
      -(∫ θ in (0 : ℝ)..θ₁, rQuotDerivPlus m P₁ Qtilde₁ θ * |1 + ρ - cos θ| ^ α) -
        ∫ θ in θ₁..(2 * π), rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ * |1 + ρ - cos θ| ^ α := by
  let w : ℝ → ℝ := fun θ ↦ |1 + ρ - cos θ| ^ α
  let w' : ℝ → ℝ := fun θ ↦ (α * |1 + ρ - cos θ| ^ α / (1 + ρ - cos θ)) * sin θ
  have hw_deriv : ∀ θ : ℝ, HasDerivAt w (w' θ) θ := fun θ ↦ by
    simpa only [w, w', unperturbedOrbit_eq_one_add] using hasDerivAt_abs_unperturbedOrbit_rpow hρ
  have hw_cont : Continuous w := continuous_abs_one_add_sub_cos_rpow hρ α
  have hw'_cont : Continuous w' :=
    ((continuous_const.mul hw_cont).div (continuous_const.sub continuous_cos)
      fun θ ↦ one_add_sub_cos_ne_zero hρ).mul continuous_sin
  have hQ_eq : ∀ θ : ℝ, Qtilde₁.eval m θ₁ θ =
      (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * sin θ := fun θ ↦ by
    have hev : Qtilde₁.eval m θ₁ θ = ∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * sin ((k : ℝ) * θ) := by
      rw [TwoZoneTrigCoeffs.eval_apply]
      split_ifs
      · rw [TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_eq_const_add_Icc, (hb 0 (Nat.zero_le m)).1,
          zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [(hb k (Finset.mem_Icc.mp hk).2).1, zero_mul, add_zero]
      · rw [TwoZoneTrigCoeffs.evalMinus_apply, trigPoly_eq_const_add_Icc, (hb 0 (Nat.zero_le m)).2,
          zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [(hb k (Finset.mem_Icc.mp hk).2).2, ha k hk, zero_mul, add_zero]
    rw [hev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [mul_assoc, chebUTrig_mul_sin (k - 1) θ, show (k - 1 + 1 : ℕ) = k by omega]
  let uPlus : ℝ → ℝ := fun θ ↦
    (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) * ∫ s in (0 : ℝ)..θ, P₁.evalPlus m s
  let uMinus : ℝ → ℝ := fun θ ↦
    (∑ k ∈ Finset.Icc 1 m, Qtilde₁.aP k * chebUTrig (k - 1) θ) *
      ((∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) + ∫ s in θ₁..θ, P₁.evalMinus m s)
  have huPlus_deriv : ∀ θ : ℝ, HasDerivAt uPlus (rQuotDerivPlus m P₁ Qtilde₁ θ) θ := fun θ ↦ by
    have hP_d : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, P₁.evalPlus m s) (P₁.evalPlus m θ) θ := by
      have heq : (fun t ↦ ∫ s in (0 : ℝ)..t, P₁.evalPlus m s) =
          fun t ↦ trigAntideriv m P₁.aP P₁.bP t - trigAntideriv m P₁.aP P₁.bP 0 :=
        funext fun t ↦ by simp_rw [TwoZoneTrigCoeffs.evalPlus_apply, integral_trigPoly_eq_sub]
      rw [heq, TwoZoneTrigCoeffs.evalPlus_apply]
      exact (hasDerivAt_trigAntideriv m P₁.aP P₁.bP θ).sub_const _
    refine ((hasDerivAt_chebU_sum m Qtilde₁.aP θ).mul hP_d).congr_deriv ?_
    rw [rQuotDerivPlus_apply]
  have huMinus_deriv : ∀ θ : ℝ, HasDerivAt uMinus (rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ) θ :=
    fun θ ↦ by
    have hP_d : HasDerivAt (fun t ↦ (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) +
        ∫ s in θ₁..t, P₁.evalMinus m s) (P₁.evalMinus m θ) θ := by
      have heq : (fun t ↦ (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) +
            ∫ s in θ₁..t, P₁.evalMinus m s) =
          fun t ↦ (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) +
            (trigAntideriv m P₁.aM P₁.bM t - trigAntideriv m P₁.aM P₁.bM θ₁) :=
        funext fun t ↦ by simp_rw [TwoZoneTrigCoeffs.evalMinus_apply, integral_trigPoly_eq_sub]
      rw [heq, TwoZoneTrigCoeffs.evalMinus_apply]
      exact ((hasDerivAt_trigAntideriv m P₁.aM P₁.bM θ).sub_const _).const_add _
    refine ((hasDerivAt_chebU_sum m Qtilde₁.aP θ).mul hP_d).congr_deriv ?_
    rw [rQuotDerivMinus_apply]
  have hup_c : Continuous uPlus :=
    continuous_iff_continuousAt.mpr fun θ ↦ (huPlus_deriv θ).continuousAt
  have hum_c : Continuous uMinus :=
    continuous_iff_continuousAt.mpr fun θ ↦ (huMinus_deriv θ).continuousAt
  have hI_split : α * signedSecondOrderI θ₁ m P₁ Qtilde₁ α ρ =
      (∫ θ in (0 : ℝ)..θ₁, uPlus θ * w' θ) + ∫ θ in θ₁..(2 * π), uMinus θ * w' θ := by
    have heq_int : (fun θ ↦ α * (Qtilde₁.eval m θ₁ θ *
        (|unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) * ∫ s in (0 : ℝ)..θ, P₁.eval m θ₁ s)) =
        fun θ ↦ rQuot θ₁ m P₁ Qtilde₁ θ * w' θ := by
      ext θ; rw [rQuot_apply, hQ_eq θ, unperturbedOrbit_eq_one_add]; dsimp only [w']; ring
    rw [signedSecondOrderI_apply, ← intervalIntegral.integral_const_mul, heq_int]
    have hint1 : IntervalIntegrable (fun θ ↦ rQuot θ₁ m P₁ Qtilde₁ θ * w' θ) volume 0 θ₁ :=
      ((hup_c.continuousOn.mul hw'_cont.continuousOn).congr fun θ hθ ↦ by
        dsimp only [uPlus]; rw [rQuot_apply, integral_eval_eq_plus_of_le P₁ hθ.1 hθ.2]; rfl
        ).intervalIntegrable_of_Icc hθ₁.1.le
    have hint2 : IntervalIntegrable (fun θ ↦ rQuot θ₁ m P₁ Qtilde₁ θ * w' θ) volume θ₁ (2 * π) :=
      ((hum_c.continuousOn.mul hw'_cont.continuousOn).congr fun θ hθ ↦ by
        dsimp only [uMinus]; rw [rQuot_apply, integral_eval_eq_minus_of_le P₁ hθ₁.1.le hθ.1]; rfl
        ).intervalIntegrable_of_Icc hθ₁.2
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    congr 1
    · refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hθ₁.1.le] at hθ
      rw [rQuot_apply, integral_eval_eq_plus_of_le P₁ hθ.1 hθ.2]
    · refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hθ₁.2] at hθ
      rw [rQuot_apply, integral_eval_eq_minus_of_le P₁ hθ₁.1.le hθ.1]
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := θ₁)
    (fun θ _ ↦ huPlus_deriv θ) (fun θ _ ↦ hw_deriv θ)
    ((continuous_rQuotDerivPlus m P₁ Qtilde₁).intervalIntegrable 0 θ₁)
    (hw'_cont.intervalIntegrable 0 θ₁)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := θ₁) (b := 2 * π)
    (fun θ _ ↦ huMinus_deriv θ) (fun θ _ ↦ hw_deriv θ)
    ((continuous_rQuotDerivMinus θ₁ m P₁ Qtilde₁).intervalIntegrable θ₁ (2 * π))
    (hw'_cont.intervalIntegrable θ₁ (2 * π))
  have hu0 : uPlus 0 = 0 := by simp [uPlus]
  have hu_match : uMinus θ₁ = uPlus θ₁ := by simp [uMinus, uPlus]
  have hu2pi : uMinus (2 * π) = 0 := by
    have hz : (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) + ∫ s in θ₁..(2 * π), P₁.evalMinus m s = 0 :=
      (zoneMeanDrift_apply θ₁ m P₁).symm.trans hdrift
    dsimp only [uMinus]
    rw [hz, mul_zero]
  rw [hI_split, hibp1, hibp2, hu0, hu_match, hu2pi]; ring

/-- Second-order Melnikov expansion `(equa10-1)` via `m2Plus` and `m2Minus` whenever `M₁ ≡ 0` on
a connected component `C` (`θ₁ ≠ π`). -/
theorem abelM2_eq_drift_add_m2 {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) (hneπ : θ₁ ≠ π) {m : ℕ} (P₁ P₂ : TwoZoneTrigCoeffs)
    {Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs} {α : ℝ} (hα : ∀ j : ℕ, α ≠ j)
    (hM1 : ∀ ρ' ∈ C, abelM1 θ₁ m P₁ Qtilde₁ α ρ' = 0)
    (hag : θ₁ = 2 * π → Qtilde₁.ZonesAgree m) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
      zoneMeanDrift θ₁ m P₂ +
        (∫ θ in (0 : ℝ)..θ₁, m2Plus m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) +
        (∫ θ in θ₁..(2 * π), m2Minus θ₁ m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) := by
  obtain ⟨hdrift, -, hb, ha, -, -⟩ := prop1_add_one hC hθ₁ hα hM1 hag
  have hred := abelM2_eq_drift_add_signedI_of_M1_zero hC hθ₁ P₁ P₂ (Qtilde₂ := Qtilde₂)
    hα hM1 hag hρ
  have hibp := signedSecondOrderI_mul_alpha_eq hθ₁ m hdrift (hb hneπ) (ha hneπ) α hρ
  have hw := continuous_abs_one_add_sub_cos_rpow hρ α
  have hpQ : IntervalIntegrable (fun θ ↦ Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α)
      volume 0 θ₁ := ((continuous_evalPlus' m Qtilde₂).mul hw).intervalIntegrable 0 θ₁
  have hmQ : IntervalIntegrable (fun θ ↦ Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α)
      volume θ₁ (2 * π) := ((continuous_evalMinus' m Qtilde₂).mul hw).intervalIntegrable θ₁ (2 * π)
  have hpR : IntervalIntegrable (fun θ ↦ rQuotDerivPlus m P₁ Qtilde₁ θ * |1 + ρ - cos θ| ^ α)
      volume 0 θ₁ := ((continuous_rQuotDerivPlus m P₁ Qtilde₁).mul hw).intervalIntegrable 0 θ₁
  have hmR : IntervalIntegrable
      (fun θ ↦ rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ * |1 + ρ - cos θ| ^ α) volume θ₁ (2 * π) :=
    ((continuous_rQuotDerivMinus θ₁ m P₁ Qtilde₁).mul hw).intervalIntegrable θ₁ (2 * π)
  have hm2p : (∫ θ in (0 : ℝ)..θ₁, m2Plus m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) =
      (∫ θ in (0 : ℝ)..θ₁, Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α) -
        ∫ θ in (0 : ℝ)..θ₁, rQuotDerivPlus m P₁ Qtilde₁ θ * |1 + ρ - cos θ| ^ α := by
    simp_rw [m2Plus_apply, sub_mul]; exact intervalIntegral.integral_sub hpQ hpR
  have hm2m : (∫ θ in θ₁..(2 * π), m2Minus θ₁ m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) =
      (∫ θ in θ₁..(2 * π), Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α) -
        ∫ θ in θ₁..(2 * π), rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ * |1 + ρ - cos θ| ^ α := by
    simp_rw [m2Minus_apply, sub_mul]; exact intervalIntegral.integral_sub hmQ hmR
  rw [hred, hibp, hm2p, hm2m]; ring

end ChebUAndIBP

end Papers.arxiv_2603_25149

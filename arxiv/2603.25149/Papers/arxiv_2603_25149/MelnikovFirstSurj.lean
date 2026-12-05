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

public import Papers.arxiv_2603_25149.MelnikovSecondDecomp
public import Papers.arxiv_2603_25149.ChebyshevFamilies

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Melnikov Surjectivity and Smooth `θ₁ = 2π` Second-Order Realization

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

1. Coefficient scaling identities (`ZonesAgree.scale`, `scale_scale_inv`) and `θ₁ = 2π` drift.
2. Exact linear dictionaries and full-dimensional surjectivity of `abelM1` onto the Chebyshev
   basis families in all three `θ₁` regimes (`prop1`).
3. Second-order Melnikov expansion and full `(2m + 1)`-parameter surjectivity at `θ₁ = 2π`
   (`pro5cor`).

## Main declarations

* `TwoZoneTrigCoeffs.ZonesAgree.scale`, `TwoZoneTrigCoeffs.scale_scale_inv`,
  `zoneMeanDrift_two_pi_eq`: scaling and `θ₁ = 2π` drift helpers.
* `sum_cons_prop35TupleI`, `sum_cons_prop35TuplePi`, `sum_cons_prop35TupleCos`,
  `prop1_surjective_split`, `prop1_surjective_pi`, `prop1_surjective_two_pi`: exact basis
  identities and first-order Melnikov surjectivity (`prop1`).
* `pro5cor_formula`, `pro5cor_surjective`: smooth `θ₁ = 2π` second-order formula and realization
  (`pro5cor`).

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  `\label{prop1}` and `\label{pro5cor}`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set

namespace Papers.arxiv_2603_25149

/-! ### 1. Coefficient Scaling, Drift Helpers, and First-Order Basis Tuple Dictionaries -/

section HelpersAndDictionaries

private lemma twoZoneTrigCoeffs_ext {x y : TwoZoneTrigCoeffs}
    (haP : x.aP = y.aP) (haM : x.aM = y.aM) (hbP : x.bP = y.bP) (hbM : x.bM = y.bM) :
    x = y := by
  cases x; cases y; congr

/-- Scaling preserves `TwoZoneTrigCoeffs.ZonesAgree m`. -/
theorem TwoZoneTrigCoeffs.ZonesAgree.scale {m : ℕ} {c : TwoZoneTrigCoeffs}
    (h : c.ZonesAgree m) (r : ℝ) : (c.scale r).ZonesAgree m := by
  rw [zonesAgree_iff] at h ⊢
  intro k hk
  simp only [scale_aP, scale_aM, scale_bP, scale_bM, (h k hk).1, (h k hk).2, and_self]

/-- Unscaling after scaling cancels whenever `r ≠ 0`. -/
theorem TwoZoneTrigCoeffs.scale_scale_inv {r : ℝ} (hr : r ≠ 0) (c : TwoZoneTrigCoeffs) :
    (c.scale r⁻¹).scale r = c := by
  apply twoZoneTrigCoeffs_ext <;> funext k <;> simp [mul_inv_cancel_left₀ hr]

/-- Mean drift on `θ₁ = 2π` reduces to `2 * π * P.bP 0` independently of `P` minus-zone coeffs. -/
theorem zoneMeanDrift_two_pi_eq (m : ℕ) (P : TwoZoneTrigCoeffs) :
    zoneMeanDrift (2 * π) m P = 2 * π * P.bP 0 := by
  let P' : TwoZoneTrigCoeffs := ⟨P.aP, P.aP, P.bP, P.bP⟩
  have hag : P'.ZonesAgree m := (TwoZoneTrigCoeffs.zonesAgree_iff m P').mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have h1 := zoneMeanDrift_eq_two_pi_b0_of_zonesAgree (θ₁ := 2 * π) hag
  rw [zoneMeanDrift_apply, intervalIntegral.integral_same, add_zero] at h1
  rw [zoneMeanDrift_apply, intervalIntegral.integral_same, add_zero]
  have heq : (∫ θ in (0 : ℝ)..(2 * π), P.evalPlus m θ) =
      ∫ θ in (0 : ℝ)..(2 * π), P'.evalPlus m θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp only [TwoZoneTrigCoeffs.evalPlus_apply, P']
  rw [heq, h1]

/-- Exact `Fin (3 * m + 3)` expansion of `Fin.cons 1 (prop35TupleI ϑ m α)` into basis
integrals on `[0, ϑ]` and `[ϑ, π]`. -/
theorem sum_cons_prop35TupleI (ϑ : ℝ) (m : ℕ) (α ρ c0 : ℝ) (cb cs cb2 : ℕ → ℝ) :
    let coeff : Fin (3 * m + 3) → ℝ := fun i ↦
      if i.1 = 0 then c0
      else if i.1 ≤ m + 1 then cb (i.1 - 1)
      else if i.1 ≤ 2 * m + 1 then cs (2 * m + 2 - i.1)
      else cb2 (i.1 - (2 * m + 2))
    (∑ i : Fin (3 * m + 3), coeff i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
      (prop35TupleI ϑ m α) i ρ) =
      c0 + ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 ϑ ρ α +
        ∑ k ∈ Finset.Icc 1 m, cs k * integSin k 0 ϑ ρ α +
        ∑ k ∈ Finset.range (m + 1), cb2 k * integCos k ϑ π ρ α := by
  intro coeff
  let F : Fin (3 * m + 3) → ℝ → ℝ :=
    Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (prop35TupleI ϑ m α)
  have heval : ∀ i : Fin (3 * m + 2), prop35TupleI ϑ m α i ρ =
      if i.1 ≤ m then integCos i.1 0 ϑ ρ α
      else if i.1 ≤ 2 * m then integSin (2 * m + 1 - i.1) 0 ϑ ρ α
      else integCos (i.1 - (2 * m + 1)) ϑ π ρ α := by
    intro i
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
  change (∑ i : Fin (3 * m + 3), coeff i * F i ρ) = _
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
      rw [hFs, heval]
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
      (fun x₁ hx₁ x₂ hx₂ _ ↦ by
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

/-- Exact `Fin (2 * m + 2)` expansion of `Fin.cons 1 (prop35TuplePi m α)` into basis
integrals on `[0, π]`. -/
theorem sum_cons_prop35TuplePi (m : ℕ) (α ρ c0 : ℝ) (cb cs : ℕ → ℝ) :
    let coeff : Fin (2 * m + 2) → ℝ := fun i ↦
      if i.1 = 0 then c0
      else if i.1 ≤ m + 1 then cb (i.1 - 1)
      else cs (2 * m + 2 - i.1)
    (∑ i : Fin (2 * m + 2), coeff i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
      (prop35TuplePi m α) i ρ) =
      c0 + ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 π ρ α +
        ∑ k ∈ Finset.Icc 1 m, cs k * integSin k 0 π ρ α := by
  intro coeff
  let F : Fin (2 * m + 2) → ℝ → ℝ :=
    Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (prop35TuplePi m α)
  have heval : ∀ i : Fin (2 * m + 1), prop35TuplePi m α i ρ =
      if i.1 ≤ m then integCos i.1 0 π ρ α else integSin (2 * m + 1 - i.1) 0 π ρ α := by
    intro i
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
  change (∑ i : Fin (2 * m + 2), coeff i * F i ρ) = _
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
      rw [hFs, heval]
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
      (fun x₁ hx₁ x₂ hx₂ _ ↦ by
        have := Finset.mem_range.mp hx₁; have := Finset.mem_range.mp hx₂; omega)
      (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun x hx ↦ by
        have hx' := Finset.mem_range.mp hx
        dsimp only [term]
        rw [ite_eq_right_iff.mpr (by omega), show 2 * m + 1 - (m + 1 + x) = m - x by omega]
  rw [hs1, hs2]; ring

/-- Exact `Fin (n + 2)` expansion of `Fin.cons 1 (prop35TupleCos n α)` into `1` plus cosine
integrals `C₀^{[0,π]}, ..., Cₙ^{[0,π]}`. -/
theorem sum_cons_prop35TupleCos (n : ℕ) (α ρ c0 : ℝ) (cb : ℕ → ℝ) :
    let coeff : Fin (n + 2) → ℝ := fun i ↦ if i.1 = 0 then c0 else cb (i.1 - 1)
    (∑ i : Fin (n + 2), coeff i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
      (prop35TupleCos n α) i ρ) =
      c0 + ∑ k ∈ Finset.range (n + 1), cb k * integCos k 0 π ρ α := by
  intro coeff
  rw [Fin.sum_univ_succ]
  have hF0 : Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
      (prop35TupleCos n α) 0 ρ = 1 := rfl
  rw [hF0, show coeff 0 = c0 from rfl, mul_one]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range _ (n + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hFs : Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
      (prop35TupleCos n α) k.succ ρ = prop35TupleCos n α k ρ := rfl
  rw [hFs, prop35TupleCos_apply]
  dsimp only [coeff]
  rw [ite_eq_right_iff.mpr (by simp), Fin.val_succ, Nat.add_sub_cancel]

end HelpersAndDictionaries

/-! ### 2. First-Order Melnikov Surjectivity (`prop1`) -/

section Prop1Surjectivity

/-- Surjectivity of `abelM1` onto the `(3 * m + 3)`-dimensional basis family for
`θ₁ ∈ (0, π) ∪ (π, 2π)`. -/
theorem prop1_surjective_split {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) (m : ℕ)
    (c : Fin (3 * m + 3) → ℝ) :
    let ϑ := if θ₁ < π then θ₁ else 2 * π - θ₁
    ∃ P₁ Qtilde₁ : TwoZoneTrigCoeffs, ∀ α : ℝ,
      ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
        abelM1 θ₁ m P₁ Qtilde₁ α ρ =
          ∑ i : Fin (3 * m + 3), c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
            (prop35TupleI ϑ m α) i ρ := by
  intro ϑ
  let cb : ℕ → ℝ := fun k ↦ if h : k + 1 < 3 * m + 3 then c ⟨k + 1, h⟩ else 0
  let cs : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ m then c ⟨2 * m + 2 - k, by omega⟩ else 0
  let cb2 : ℕ → ℝ := fun k ↦ if h : 2 * m + 2 + k < 3 * m + 3 then c ⟨2 * m + 2 + k, h⟩ else 0
  let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then c 0 / (2 * π) else 0, fun k ↦ if k = 0 then c 0 / (2 * π) else 0⟩
  let Qtilde₁ : TwoZoneTrigCoeffs :=
    if θ₁ < π then ⟨cs, fun _ ↦ 0, fun k ↦ cb k - cb2 k / 2, fun k ↦ cb2 k / 2⟩
    else ⟨cs, fun _ ↦ 0, fun k ↦ cb2 k / 2, fun k ↦ cb k - cb2 k / 2⟩
  have hP1_ag : P₁.ZonesAgree m := (TwoZoneTrigCoeffs.zonesAgree_iff m P₁).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hdrift : zoneMeanDrift θ₁ m P₁ = c 0 := by
    rw [zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hP1_ag]
    dsimp only [P₁]
    rw [ite_eq_left rfl]
    exact mul_div_cancel₀ (c 0) hpi
  refine ⟨P₁, Qtilde₁, fun α ρ hρ ↦ ?_⟩
  have hsp : (∑ i : Fin (3 * m + 3),
      c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
        (prop35TupleI ϑ m α) i ρ) =
      c 0 + ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 ϑ ρ α +
        ∑ k ∈ Finset.Icc 1 m, cs k * integSin k 0 ϑ ρ α +
        ∑ k ∈ Finset.range (m + 1), cb2 k * integCos k ϑ π ρ α := by
    have h := sum_cons_prop35TupleI ϑ m α ρ (c 0) cb cs cb2
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    dsimp only
    split_ifs with hi0 h1 h2
    · exact congrArg c (Fin.ext hi0)
    · dsimp only [cb]
      rw [dite_eq_left (by omega : i.1 - 1 + 1 < 3 * m + 3)]
      exact congrArg c (Fin.ext (by dsimp; omega))
    · dsimp only [cs]
      rw [dite_eq_left (by omega : 1 ≤ 2 * m + 2 - i.1 ∧ 2 * m + 2 - i.1 ≤ m)]
      exact congrArg c (Fin.ext (by dsimp; omega))
    · dsimp only [cb2]
      rw [dite_eq_left (by omega : 2 * m + 2 + (i.1 - (2 * m + 2)) < 3 * m + 3)]
      exact congrArg c (Fin.ext (by dsimp; omega))
  rw [hsp]
  rcases hθ₁ with hlt | hgt
  · have hϑ : ϑ = θ₁ := ite_eq_left_iff.mpr fun h ↦ absurd hlt.2 h
    rw [hϑ, prop1_case1 θ₁ m P₁ Qtilde₁ α hρ, hdrift]
    have hQ : Qtilde₁ = ⟨cs, fun _ ↦ 0, fun k ↦ cb k - cb2 k / 2, fun k ↦ cb2 k / 2⟩ :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt.2 h
    rw [hQ]
    simp only [sub_zero, sub_add_cancel]
    rw [Finset.mul_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ ↦ by ring)
  · have hnlt : ¬ θ₁ < π := not_lt.mpr hgt.1.le
    have hϑ : ϑ = 2 * π - θ₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hnlt
    rw [hϑ, prop1_case2 θ₁ m P₁ Qtilde₁ α hρ, hdrift]
    have hQ : Qtilde₁ = ⟨cs, fun _ ↦ 0, fun k ↦ cb2 k / 2, fun k ↦ cb k - cb2 k / 2⟩ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnlt
    rw [hQ]
    have hadd : ∀ k : ℕ, cb2 k / 2 + (cb k - cb2 k / 2) = cb k := fun k ↦ by ring
    simp only [sub_zero, hadd]
    rw [Finset.mul_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Surjectivity of `abelM1` onto the `(2 * m + 2)`-dimensional basis family for `θ₁ = π`. -/
theorem prop1_surjective_pi (m : ℕ) (c : Fin (2 * m + 2) → ℝ) :
    ∃ P₁ Qtilde₁ : TwoZoneTrigCoeffs, ∀ α : ℝ,
      ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
        abelM1 π m P₁ Qtilde₁ α ρ =
          ∑ i : Fin (2 * m + 2), c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
            (prop35TuplePi m α) i ρ := by
  let cb : ℕ → ℝ := fun k ↦ if h : k + 1 < 2 * m + 2 then c ⟨k + 1, h⟩ else 0
  let cs : ℕ → ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ m then c ⟨2 * m + 2 - k, by omega⟩ else 0
  let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then c 0 / (2 * π) else 0, fun k ↦ if k = 0 then c 0 / (2 * π) else 0⟩
  let Qtilde₁ : TwoZoneTrigCoeffs := ⟨cs, fun _ ↦ 0, cb, fun _ ↦ 0⟩
  have hP1_ag : P₁.ZonesAgree m := (TwoZoneTrigCoeffs.zonesAgree_iff m P₁).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hdrift : zoneMeanDrift π m P₁ = c 0 := by
    rw [zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hP1_ag]
    dsimp only [P₁]
    rw [ite_eq_left rfl]
    exact mul_div_cancel₀ (c 0) hpi
  refine ⟨P₁, Qtilde₁, fun α ρ hρ ↦ ?_⟩
  have hsp : (∑ i : Fin (2 * m + 2),
      c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
        (prop35TuplePi m α) i ρ) =
      c 0 + ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 π ρ α +
        ∑ k ∈ Finset.Icc 1 m, cs k * integSin k 0 π ρ α := by
    have h := sum_cons_prop35TuplePi m α ρ (c 0) cb cs
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    dsimp only
    split_ifs with hi0 h1
    · exact congrArg c (Fin.ext hi0)
    · dsimp only [cb]
      rw [dite_eq_left (by omega : i.1 - 1 + 1 < 2 * m + 2)]
      exact congrArg c (Fin.ext (by dsimp; omega))
    · dsimp only [cs]
      rw [dite_eq_left (by omega : 1 ≤ 2 * m + 2 - i.1 ∧ 2 * m + 2 - i.1 ≤ m)]
      exact congrArg c (Fin.ext (by dsimp; omega))
  rw [hsp, prop1_case3_pi m P₁ Qtilde₁ α hρ, hdrift]
  simp [Qtilde₁]

/-- Surjectivity of `abelM1` onto the `(m + 2)`-dimensional pure cosine basis family for
`θ₁ = 2π` with smooth matching (`ZonesAgree m`) on both `P₁` and `Qtilde₁`. -/
theorem prop1_surjective_two_pi (m : ℕ) (c : Fin (m + 2) → ℝ) :
    ∃ P₁ Qtilde₁ : TwoZoneTrigCoeffs,
      P₁.ZonesAgree m ∧ Qtilde₁.ZonesAgree m ∧
        ∀ α : ℝ, ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
          abelM1 (2 * π) m P₁ Qtilde₁ α ρ =
            ∑ i : Fin (m + 2), c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
              (prop35TupleCos m α) i ρ := by
  let cb : ℕ → ℝ := fun k ↦ if h : k + 1 < m + 2 then c ⟨k + 1, h⟩ else 0
  let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then c 0 / (2 * π) else 0, fun k ↦ if k = 0 then c 0 / (2 * π) else 0⟩
  let Qtilde₁ : TwoZoneTrigCoeffs :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun k ↦ cb k / 2, fun k ↦ cb k / 2⟩
  have hP1_ag : P₁.ZonesAgree m := (TwoZoneTrigCoeffs.zonesAgree_iff m P₁).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hQ1_ag : Qtilde₁.ZonesAgree m :=
    (TwoZoneTrigCoeffs.zonesAgree_iff m Qtilde₁).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  refine ⟨P₁, Qtilde₁, hP1_ag, hQ1_ag, fun α ρ hρ ↦ ?_⟩
  have hsp : (∑ i : Fin (m + 2),
      c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
        (prop35TupleCos m α) i ρ) =
      c 0 + ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 π ρ α := by
    have h := sum_cons_prop35TupleCos m α ρ (c 0) cb
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    dsimp only
    split_ifs with hi0
    · exact congrArg c (Fin.ext hi0)
    · dsimp only [cb]
      rw [dite_eq_left (by omega : i.1 - 1 + 1 < m + 2)]
      exact congrArg c (Fin.ext (by dsimp; omega))
  rw [hsp, prop1_case3_two_pi_of_zonesAgree m hP1_ag Qtilde₁ α hρ, Finset.mul_sum]
  have h0 : 2 * π * P₁.bP 0 = c 0 := by
    dsimp only [P₁]
    rw [ite_eq_left rfl]
    exact mul_div_cancel₀ (c 0) hpi
  have hsum : (∑ k ∈ Finset.range (m + 1), 2 * (Qtilde₁.bP k * integCos k 0 π ρ α)) =
      ∑ k ∈ Finset.range (m + 1), cb k * integCos k 0 π ρ α :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [Qtilde₁]; ring
  rw [h0, hsum]

end Prop1Surjectivity

/-! ### 3. Case `θ₁ = 2π` Second-Order Expansion and Surjectivity (`pro5cor`) -/

section Pro5Cor

/-- Second-order Melnikov expansion (`pro5cor`) at `θ₁ = 2π` when `1 ≤ m`, `Qtilde₁.ZonesAgree m`,
and `M₁ ≡ 0` on a connected component `C`:
`abelM2 (2π) m P₁ P₂ Qtilde₁ Qtilde₂ α ρ = 2π P₂.bP 0 + ∑ k ∈ range (2m), μ k * C_k^{[0,π]}(ρ, α)`.
-/
theorem pro5cor_formula {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent)
    {m : ℕ} (hm : 1 ≤ m) (P₁ P₂ : TwoZoneTrigCoeffs) {Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs}
    (hagQ : Qtilde₁.ZonesAgree m) {α : ℝ} (hα : ∀ j : ℕ, α ≠ j)
    (hM1 : ∀ ρ' ∈ C, abelM1 (2 * π) m P₁ Qtilde₁ α ρ' = 0) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    let μ : ℕ → ℝ := fun k ↦
      if k ≤ m then 2 * (Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k)
      else 2 * (-highCrossCoeff m Qtilde₁.aP P₁.bP k)
    abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
      2 * π * P₂.bP 0 + ∑ k ∈ Finset.range (2 * m), μ k * integCos k 0 π ρ α := by
  intro μ
  obtain ⟨hdrift1, -, -, -, -, -⟩ :=
    prop1_add_one hC ⟨by positivity, le_rfl⟩ hα hM1 (fun _ ↦ hagQ)
  have hb0 : P₁.bP 0 = 0 := by
    rw [zoneMeanDrift_two_pi_eq] at hdrift1
    exact (mul_eq_zero.mp hdrift1).resolve_left (by positivity)
  have hpi : (2 * π : ℝ) ≠ π := by linarith [Real.pi_pos]
  rw [abelM2_eq_drift_add_m2 hC ⟨by positivity, le_rfl⟩ hpi P₁ P₂ hα hM1 (fun _ ↦ hagQ) hρ,
    zoneMeanDrift_two_pi_eq, intervalIntegral.integral_same, add_zero]
  have hm2 : (fun θ ↦ m2Plus m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) =
      fun θ ↦ trigPoly m
          (fun k ↦ Qtilde₂.aP k - rQuotLowA m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP k)
          (fun k ↦ Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k) θ *
          |1 + ρ - cos θ| ^ α +
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          ((-highCrossCoeff m Qtilde₁.aP P₁.aP r) * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
           (-highCrossCoeff m Qtilde₁.aP P₁.bP r) *
             (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α)) := by
    ext θ
    rw [(prop3_decomp (2 * π) m P₁ Qtilde₁ Qtilde₂ θ).1, hb0, mul_zero, zero_mul, zero_add,
      add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hint_tp : IntervalIntegrable
      (fun θ ↦ trigPoly m
        (fun k ↦ Qtilde₂.aP k - rQuotLowA m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP k)
        (fun k ↦ Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k) θ *
        |1 + ρ - cos θ| ^ α) volume 0 (2 * π) :=
    ((contDiff_trigPoly m _ _ (n := 0)).continuous.mul
      (continuous_abs_one_add_sub_cos_rpow hρ α)).intervalIntegrable 0 (2 * π)
  have hint_hi : ∀ r ∈ Finset.Icc (m + 1) (2 * m - 1), IntervalIntegrable
      (fun θ ↦ (-highCrossCoeff m Qtilde₁.aP P₁.aP r) *
          (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
        (-highCrossCoeff m Qtilde₁.aP P₁.bP r) *
          (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α)) volume 0 (2 * π) := fun r _ ↦
    ((intervalIntegrable_integSin r 0 (2 * π) hρ α).const_mul _).add
      ((intervalIntegrable_integCos r 0 (2 * π) hρ α).const_mul _)
  have hint_hisum : IntervalIntegrable (fun θ ↦ ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
      ((-highCrossCoeff m Qtilde₁.aP P₁.aP r) * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
       (-highCrossCoeff m Qtilde₁.aP P₁.bP r) * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α)))
      volume 0 (2 * π) := by
    have heq : (fun θ ↦ ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          ((-highCrossCoeff m Qtilde₁.aP P₁.aP r) * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
           (-highCrossCoeff m Qtilde₁.aP P₁.bP r) * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α))) =
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1), fun θ ↦
          (-highCrossCoeff m Qtilde₁.aP P₁.aP r) * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
          (-highCrossCoeff m Qtilde₁.aP P₁.bP r) * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) :=
      funext fun θ ↦ by simp only [Finset.sum_apply]
    rw [heq]; exact IntervalIntegrable.sum _ hint_hi
  rw [hm2, intervalIntegral.integral_add hint_tp hint_hisum,
    integral_trigPoly_mul_abs_rpow m _ _ 0 (2 * π) hρ α,
    intervalIntegral.integral_finsetSum hint_hi]
  have hs1 : (∑ k ∈ Finset.range (m + 1),
      ((Qtilde₂.aP k - rQuotLowA m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP k) *
          integSin k 0 (2 * π) ρ α +
        (Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k) * integCos k 0 (2 * π) ρ α)) =
      ∑ k ∈ Finset.range (m + 1), μ k * integCos k 0 π ρ α :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [integSin_zero_two_pi, mul_zero, zero_add, integCos_zero_two_pi]
      dsimp only [μ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk' h)]; ring
  have hs2 : (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
      ∫ θ in (0 : ℝ)..(2 * π),
        ((-highCrossCoeff m Qtilde₁.aP P₁.aP r) * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
         (-highCrossCoeff m Qtilde₁.aP P₁.bP r) * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α))) =
      ∑ k ∈ Finset.Icc (m + 1) (2 * m - 1), μ k * integCos k 0 π ρ α :=
    Finset.sum_congr rfl fun r hr ↦ by
      have hr' := (Finset.mem_Icc.mp hr).1
      rw [intervalIntegral.integral_add
          ((intervalIntegrable_integSin r 0 (2 * π) hρ α).const_mul _)
          ((intervalIntegrable_integCos r 0 (2 * π) hρ α).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← integSin_apply, ← integCos_apply, integSin_zero_two_pi, mul_zero, zero_add,
        integCos_zero_two_pi]
      dsimp only [μ]; rw [ite_eq_right_iff.mpr (by omega)]; ring
  have hsplit : Finset.range (2 * m) = Finset.range (m + 1) ∪ Finset.Icc (m + 1) (2 * m - 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) (2 * m - 1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
  rw [hs1, hs2, ← Finset.sum_union hdisj, ← hsplit]

/-- Full `(2m + 1)`-parameter surjectivity of `abelM2` at `θ₁ = 2π` (`pro5cor`): for `1 ≤ m` and
any target `c : Fin ((2 * m - 1) + 2) → ℝ`, there exist smooth matching trigonometric polynomials
`P₁, P₂, Qtilde₁, Qtilde₂` with `M₁ ≡ 0` whose `abelM2` realizes
`∑ i, c i * Fin.cons 1 (prop35TupleCos (2 * m - 1) α) i ρ`. -/
theorem pro5cor_surjective {m : ℕ} (hm : 1 ≤ m) (c : Fin ((2 * m - 1) + 2) → ℝ) :
    ∃ P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs,
      P₁.ZonesAgree m ∧ P₂.ZonesAgree m ∧ Qtilde₁.ZonesAgree m ∧ Qtilde₂.ZonesAgree m ∧
      (∀ α : ℝ, ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
        abelM1 (2 * π) m P₁ Qtilde₁ α ρ = 0) ∧
      (∀ {α : ℝ}, (∀ j : ℕ, α ≠ j) → ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
        abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
          ∑ i : Fin ((2 * m - 1) + 2), c i * Fin.cons (α := fun _ ↦ ℝ → ℝ)
            (fun _ : ℝ ↦ (1 : ℝ)) (prop35TupleCos (2 * m - 1) α) i ρ) := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  let cb : ℕ → ℝ := fun k ↦ if h : k + 1 < (2 * m - 1) + 2 then c ⟨k + 1, h⟩ else 0
  let q : ℕ → ℝ := fun k ↦ if k = m then 1 else 0
  let b1 : ℕ → ℝ :=
    if 2 ≤ m then highCrossRealize m q (fun r ↦ cb r / 2) else fun _ ↦ 0
  let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0, b1, b1⟩
  let P₂ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then c 0 / (2 * π) else 0, fun k ↦ if k = 0 then c 0 / (2 * π) else 0⟩
  let Qtilde₁ : TwoZoneTrigCoeffs := ⟨q, q, fun _ ↦ 0, fun _ ↦ 0⟩
  let Qtilde₂ : TwoZoneTrigCoeffs :=
    ⟨fun _ ↦ 0, fun _ ↦ 0,
     fun k ↦ cb k / 2 + rQuotLowB m q P₁.aP P₁.bP k,
     fun k ↦ cb k / 2 + rQuotLowB m q P₁.aP P₁.bP k⟩
  have hP1_ag : P₁.ZonesAgree m := (TwoZoneTrigCoeffs.zonesAgree_iff m P₁).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hP2_ag : P₂.ZonesAgree m := (TwoZoneTrigCoeffs.zonesAgree_iff m P₂).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hQ1_ag : Qtilde₁.ZonesAgree m :=
    (TwoZoneTrigCoeffs.zonesAgree_iff m Qtilde₁).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hQ2_ag : Qtilde₂.ZonesAgree m :=
    (TwoZoneTrigCoeffs.zonesAgree_iff m Qtilde₂).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hP1_b0 : P₁.bP 0 = 0 := by
    dsimp only [P₁, b1]
    split_ifs with hm2
    · exact (highCrossRealize_eq hm2 (by simp [q]) (fun r ↦ cb r / 2)).1 0 (Or.inl (by omega))
    · rfl
  have hM1 : ∀ α : ℝ, ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
      abelM1 (2 * π) m P₁ Qtilde₁ α ρ = 0 := fun α ρ hρ ↦ by
    rw [prop1_case3_two_pi_of_zonesAgree m hP1_ag Qtilde₁ α hρ, hP1_b0]
    simp [Qtilde₁]
  refine ⟨P₁, P₂, Qtilde₁, Qtilde₂, hP1_ag, hP2_ag, hQ1_ag, hQ2_ag, hM1, fun {α} hα ρ hρ ↦ ?_⟩
  have hform := pro5cor_formula (Or.inl rfl) hm P₁ P₂ (Qtilde₁ := Qtilde₁) (Qtilde₂ := Qtilde₂)
    hQ1_ag hα (fun ρ' hρ' ↦ hM1 α ρ' (Or.inl hρ')) hρ
  have htuple : (∑ i : Fin ((2 * m - 1) + 2),
      c i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ))
        (prop35TupleCos (2 * m - 1) α) i ρ) =
      c 0 + ∑ k ∈ Finset.range (2 * m), cb k * integCos k 0 π ρ α := by
    have hcos := sum_cons_prop35TupleCos (2 * m - 1) α ρ (c 0) cb
    have hrng : Finset.range (2 * m) = Finset.range ((2 * m - 1) + 1) :=
      congrArg Finset.range (by omega)
    rw [hrng]
    refine Eq.trans ?_ hcos
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    dsimp only
    split_ifs with hi0
    · exact congrArg c (Fin.ext hi0)
    · dsimp only [cb]
      rw [dite_eq_left (by omega : i.1 - 1 + 1 < (2 * m - 1) + 2)]
      exact congrArg c (Fin.ext (by dsimp; omega))
  rw [hform, htuple]
  have hp20 : 2 * π * P₂.bP 0 = c 0 := by
    dsimp only [P₂]
    rw [ite_eq_left rfl]
    exact mul_div_cancel₀ (c 0) hpi
  rw [hp20]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < 2 * m := Finset.mem_range.mp hk
  dsimp only
  split_ifs with hkm
  · dsimp only [Qtilde₂, Qtilde₁]
    ring
  · have hm2 : 2 ≤ m := by omega
    have hqm : q m ≠ 0 := by simp [q]
    have hr_mem : k ∈ Finset.Icc (m + 1) (2 * m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hhc := (highCrossRealize_eq hm2 hqm (fun r ↦ cb r / 2)).2 k hr_mem
    have hPb : P₁.bP = highCrossRealize m q (fun r ↦ cb r / 2) := by
      dsimp only [P₁, b1]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm2 h)]
    change 2 * (-highCrossCoeff m q P₁.bP k) * _ = _
    rw [hPb, hhc]
    ring

end Pro5Cor

end Papers.arxiv_2603_25149

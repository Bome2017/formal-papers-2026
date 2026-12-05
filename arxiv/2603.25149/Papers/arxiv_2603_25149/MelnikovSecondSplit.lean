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

public import Papers.arxiv_2603_25149.MelnikovFirstSurj

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split-Zone Second-Order Melnikov Formula and Surjectivity (`prop5`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
second-order Melnikov representation and independent-parameter realization (`prop5` /
`\label{equam2pro-3}`) for `θ₁ ∈ (0, π) ∪ (π, 2π)` inside `namespace Papers.arxiv_2603_25149`.

## Main declarations

* `prop5TupleEval`: canonical `(equam2pro-3)` evaluation expression with `ϑ = min(θ₁, 2π - θ₁)`.
* `prop5_formula`: explicit `abelM2` representation for `θ₁ ∈ (0, π) ∪ (π, 2π)` whenever
  `M₁ ≡ 0` on a connected component `C`.
* `prop5_surjective`: full independent-parameter realization with `2 ≤ m → η (m - 1) ≠ 0`.

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  `\label{prop5}`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set

namespace Papers.arxiv_2603_25149

/-! ### Case `θ₁ ∈ (0, π) ∪ (π, 2π)` Second-Order Expansion and Surjectivity (`prop5`) -/

section Prop5

/-- Canonical `(equam2pro-3)` evaluation expression for `abelM2` at `θ₁ ∈ (0, π) ∪ (π, 2π)`
with `ϑ = min(θ₁, 2π - θ₁)`. -/
def prop5TupleEval (ϑ : ℝ) (m : ℕ) (α p₂₀ β₁ β₂ : ℝ) (η lam μ₁ μ₂ : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  p₂₀ +
    ∑ k ∈ Finset.Icc 1 (m - 1),
      η k * (β₁ * integThetaSin k 0 ϑ ρ α + β₂ * integThetaSin k ϑ π ρ α) +
    ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 ϑ ρ α -
    π * β₂ * ∑ k ∈ Finset.Icc 1 (m - 1), η k * integSin k ϑ π ρ α +
    ∑ k ∈ Finset.range (2 * m), (μ₁ k * integCos k 0 ϑ ρ α + μ₂ k * integCos k ϑ π ρ α)

theorem prop5TupleEval_def (ϑ : ℝ) (m : ℕ) (α p₂₀ β₁ β₂ : ℝ)
    (η lam μ₁ μ₂ : ℕ → ℝ) (ρ : ℝ) :
    prop5TupleEval ϑ m α p₂₀ β₁ β₂ η lam μ₁ μ₂ ρ =
      p₂₀ +
        ∑ k ∈ Finset.Icc 1 (m - 1),
          η k * (β₁ * integThetaSin k 0 ϑ ρ α + β₂ * integThetaSin k ϑ π ρ α) +
        ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 ϑ ρ α -
        π * β₂ * ∑ k ∈ Finset.Icc 1 (m - 1), η k * integSin k ϑ π ρ α +
        ∑ k ∈ Finset.range (2 * m), (μ₁ k * integCos k 0 ϑ ρ α + μ₂ k * integCos k ϑ π ρ α) :=
  by rfl

@[simp, grind =]
theorem prop5TupleEval_apply (ϑ : ℝ) (m : ℕ) (α p₂₀ β₁ β₂ : ℝ)
    (η lam μ₁ μ₂ : ℕ → ℝ) (ρ : ℝ) :
    prop5TupleEval ϑ m α p₂₀ β₁ β₂ η lam μ₁ μ₂ ρ =
      p₂₀ +
        ∑ k ∈ Finset.Icc 1 (m - 1),
          η k * (β₁ * integThetaSin k 0 ϑ ρ α + β₂ * integThetaSin k ϑ π ρ α) +
        ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 ϑ ρ α -
        π * β₂ * ∑ k ∈ Finset.Icc 1 (m - 1), η k * integSin k ϑ π ρ α +
        ∑ k ∈ Finset.range (2 * m), (μ₁ k * integCos k 0 ϑ ρ α + μ₂ k * integCos k ϑ π ρ α) :=
  by rfl

private lemma prop5_m2_integral_eq (x₀ x₁ : ℝ) {m : ℕ} (hm : 1 ≤ m) (α β₀ : ℝ)
    (csec a b : ℕ → ℝ) {ρ : ℝ} (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    (∫ θ in x₀..x₁,
      (β₀ * ∑ k ∈ Finset.Icc 1 (m - 1), csec k * (θ * sin ((k : ℝ) * θ)) +
        trigPoly m a b θ +
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (a r * sin ((r : ℝ) * θ) + b r * cos ((r : ℝ) * θ))) *
        |1 + ρ - cos θ| ^ α) =
      (∑ k ∈ Finset.Icc 1 (m - 1), (β₀ * csec k) * integThetaSin k x₀ x₁ ρ α) +
        (∑ k ∈ Finset.Icc 1 (2 * m - 1), a k * integSin k x₀ x₁ ρ α) +
        (∑ k ∈ Finset.range (2 * m), b k * integCos k x₀ x₁ ρ α) := by
  have hint_sec : ∀ k ∈ Finset.Icc 1 (m - 1), IntervalIntegrable
      (fun θ ↦ (β₀ * csec k) * (θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ α))
      volume x₀ x₁ := fun k _ ↦
    (intervalIntegrable_integThetaSin k x₀ x₁ hρ α).const_mul _
  have hint_tp : IntervalIntegrable
      (fun θ ↦ trigPoly m a b θ * |1 + ρ - cos θ| ^ α) volume x₀ x₁ :=
    ((contDiff_trigPoly m a b (n := 0)).continuous.mul
      (continuous_abs_one_add_sub_cos_rpow hρ α)).intervalIntegrable x₀ x₁
  have hint_hi : ∀ r ∈ Finset.Icc (m + 1) (2 * m - 1), IntervalIntegrable
      (fun θ ↦ a r * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
        b r * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α)) volume x₀ x₁ := fun r _ ↦
    ((intervalIntegrable_integSin r x₀ x₁ hρ α).const_mul _).add
      ((intervalIntegrable_integCos r x₀ x₁ hρ α).const_mul _)
  have hint_secsum : IntervalIntegrable (fun θ ↦ ∑ k ∈ Finset.Icc 1 (m - 1),
      (β₀ * csec k) * (θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ α)) volume x₀ x₁ := by
    have heq : (fun θ ↦ ∑ k ∈ Finset.Icc 1 (m - 1),
          (β₀ * csec k) * (θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ α)) =
        ∑ k ∈ Finset.Icc 1 (m - 1), fun θ ↦
          (β₀ * csec k) * (θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ α) :=
      funext fun θ ↦ by simp only [Finset.sum_apply]
    rw [heq]; exact IntervalIntegrable.sum _ hint_sec
  have hint_hisum : IntervalIntegrable (fun θ ↦ ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
      (a r * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
       b r * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α))) volume x₀ x₁ := by
    have heq : (fun θ ↦ ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (a r * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
           b r * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α))) =
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1), fun θ ↦
          a r * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
          b r * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) :=
      funext fun θ ↦ by simp only [Finset.sum_apply]
    rw [heq]; exact IntervalIntegrable.sum _ hint_hi
  have heq : (fun θ ↦ (β₀ * ∑ k ∈ Finset.Icc 1 (m - 1), csec k * (θ * sin ((k : ℝ) * θ)) +
        trigPoly m a b θ +
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (a r * sin ((r : ℝ) * θ) + b r * cos ((r : ℝ) * θ))) *
        |1 + ρ - cos θ| ^ α) =
      fun θ ↦
        (∑ k ∈ Finset.Icc 1 (m - 1),
          (β₀ * csec k) * (θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ α)) +
        (trigPoly m a b θ * |1 + ρ - cos θ| ^ α) +
        (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (a r * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
           b r * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α))) := by
    ext θ
    simp only [add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [heq, intervalIntegral.integral_add (hint_secsum.add hint_tp) hint_hisum,
    intervalIntegral.integral_add hint_secsum hint_tp,
    intervalIntegral.integral_finsetSum hint_sec, integral_trigPoly_mul_abs_rpow m a b x₀ x₁ hρ α,
    intervalIntegral.integral_finsetSum hint_hi]
  have h1 : (∑ k ∈ Finset.Icc 1 (m - 1),
      ∫ θ in x₀..x₁, (β₀ * csec k) * (θ * sin ((k : ℝ) * θ) * |1 + ρ - cos θ| ^ α)) =
      ∑ k ∈ Finset.Icc 1 (m - 1), (β₀ * csec k) * integThetaSin k x₀ x₁ ρ α :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, integThetaSin_apply]
  have h2 : (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
      ∫ θ in x₀..x₁, a r * (sin ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α) +
        b r * (cos ((r : ℝ) * θ) * |1 + ρ - cos θ| ^ α)) =
      ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
        (a r * integSin r x₀ x₁ ρ α + b r * integCos r x₀ x₁ ρ α) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [intervalIntegral.integral_add
          ((intervalIntegrable_integSin r x₀ x₁ hρ α).const_mul _)
          ((intervalIntegrable_integCos r x₀ x₁ hρ α).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integSin_apply, integCos_apply]
  rw [h1, h2]
  have hs_split : (∑ k ∈ Finset.range (m + 1), a k * integSin k x₀ x₁ ρ α) =
      ∑ k ∈ Finset.Icc 1 m, a k * integSin k x₀ x₁ ρ α := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
      show Finset.Ico 1 m.succ = Finset.Icc 1 m from Finset.Ico_succ_right_eq_Icc 1 m,
      integSin_zero, mul_zero, zero_add]
  have hsp1 : (∑ k ∈ Finset.range (m + 1),
        (a k * integSin k x₀ x₁ ρ α + b k * integCos k x₀ x₁ ρ α)) +
      (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
        (a r * integSin r x₀ x₁ ρ α + b r * integCos r x₀ x₁ ρ α)) =
      (∑ k ∈ Finset.Icc 1 m, a k * integSin k x₀ x₁ ρ α) +
      (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1), a r * integSin r x₀ x₁ ρ α) +
      ((∑ k ∈ Finset.range (m + 1), b k * integCos k x₀ x₁ ρ α) +
       (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1), b r * integCos r x₀ x₁ ρ α)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs_split]; ring
  have hu_sin : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m - 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd_sin : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m - 1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega
  have hu_cos : Finset.range (2 * m) = Finset.range (m + 1) ∪ Finset.Icc (m + 1) (2 * m - 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hd_cos : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) (2 * m - 1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
  rw [add_assoc (∑ k ∈ Finset.Icc 1 (m - 1), (β₀ * csec k) * integThetaSin k x₀ x₁ ρ α),
    hsp1, ← Finset.sum_union hd_sin, ← hu_sin, ← Finset.sum_union hd_cos, ← hu_cos]
  ring

/-- Proposition `prop5` (`equam2pro-3`): explicit second-order Melnikov representation for
`θ₁ ∈ (0, π) ∪ (π, 2π)` and `1 ≤ m` whenever `M₁ ≡ 0` on a connected component `C`. -/
theorem prop5_formula {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) {m : ℕ} (hm : 1 ≤ m)
    (P₁ P₂ : TwoZoneTrigCoeffs) {Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs} {α : ℝ}
    (hα : ∀ j : ℕ, α ≠ j) (hM1 : ∀ ρ' ∈ C, abelM1 θ₁ m P₁ Qtilde₁ α ρ' = 0) {ρ : ℝ}
    (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    let ϑ := if θ₁ < π then θ₁ else 2 * π - θ₁
    let csec : ℕ → ℝ := fun k ↦ prop3C m Qtilde₁.aP (k + 1)
    let aP' : ℕ → ℝ := fun k ↦
      if k ≤ m then Qtilde₂.aP k - rQuotLowA m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP k
      else -highCrossCoeff m Qtilde₁.aP P₁.aP k
    let bP' : ℕ → ℝ := fun k ↦
      if k ≤ m then Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k
      else -highCrossCoeff m Qtilde₁.aP P₁.bP k
    let aM' : ℕ → ℝ := fun k ↦
      if k ≤ m then Qtilde₂.aM k - rQuotLowA m Qtilde₁.aP (f1MinusConst θ₁ m P₁) P₁.aM P₁.bM k
      else -highCrossCoeff m Qtilde₁.aP P₁.aM k
    let bM' : ℕ → ℝ := fun k ↦
      if k ≤ m then Qtilde₂.bM k - rQuotLowB m Qtilde₁.aP P₁.aM P₁.bM k
      else -highCrossCoeff m Qtilde₁.aP P₁.bM k
    let β₁ := 2 * P₁.bP 0 + 2 * P₁.bM 0
    let β₂ := if θ₁ < π then 4 * P₁.bM 0 else 4 * P₁.bP 0
    let lam : ℕ → ℝ := fun k ↦
      if k ≤ m - 1 then aP' k - aM' k - 2 * π * (2 * P₁.bM 0) * csec k
      else aP' k - aM' k
    let μ₁ : ℕ → ℝ := fun k ↦ bP' k + bM' k
    let μ₂ : ℕ → ℝ := fun k ↦ if θ₁ < π then 2 * bM' k else 2 * bP' k
    abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
      prop5TupleEval ϑ m α (zoneMeanDrift θ₁ m P₂) β₁ β₂ csec lam μ₁ μ₂ ρ := by
  intro ϑ csec aP' bP' aM' bM' β₁ β₂ lam μ₁ μ₂
  have hθ₁_ioc : θ₁ ∈ Ioc 0 (2 * π) := by
    rcases hθ₁ with h | h <;> exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  have hneπ : θ₁ ≠ π := by
    rcases hθ₁ with h | h <;> [exact h.2.ne; exact h.1.ne']
  have hag : θ₁ = 2 * π → Qtilde₁.ZonesAgree m := fun h ↦ by
    exfalso; rcases hθ₁ with h' | h' <;> linarith [h'.2, Real.pi_pos]
  rw [abelM2_eq_drift_add_m2 hC hθ₁_ioc hneπ P₁ P₂ hα hM1 hag hρ]
  have hm2p : (∫ θ in (0 : ℝ)..θ₁, m2Plus m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) =
      (∑ k ∈ Finset.Icc 1 (m - 1), (2 * P₁.bP 0 * csec k) * integThetaSin k 0 θ₁ ρ α) +
        (∑ k ∈ Finset.Icc 1 (2 * m - 1), aP' k * integSin k 0 θ₁ ρ α) +
        (∑ k ∈ Finset.range (2 * m), bP' k * integCos k 0 θ₁ ρ α) := by
    have heq : (fun θ ↦ m2Plus m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) =
        fun θ ↦ ((2 * P₁.bP 0) * ∑ k ∈ Finset.Icc 1 (m - 1),
            csec k * (θ * sin ((k : ℝ) * θ)) +
          trigPoly m aP' bP' θ +
          ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
            (aP' r * sin ((r : ℝ) * θ) + bP' r * cos ((r : ℝ) * θ))) *
          |1 + ρ - cos θ| ^ α := by
      ext θ
      rw [(prop3_decomp θ₁ m P₁ Qtilde₁ Qtilde₂ θ).1]
      congr 1; congr 1
      · congr 1
        refine trigPoly_congr_eq_coeffs (fun k hk ↦ ?_) (fun k hk ↦ ?_)
        · dsimp only [aP']; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        · dsimp only [bP']; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' := (Finset.mem_Icc.mp hr).1
        have hrm : ¬ r ≤ m := by omega
        simp only [aP', bP', hrm, ↓reduceIte]
    rw [heq]
    exact prop5_m2_integral_eq 0 θ₁ hm α (2 * P₁.bP 0) csec aP' bP' hρ
  have hm2m : (∫ θ in θ₁..(2 * π), m2Minus θ₁ m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) =
      (∑ k ∈ Finset.Icc 1 (m - 1), (2 * P₁.bM 0 * csec k) * integThetaSin k θ₁ (2 * π) ρ α) +
        (∑ k ∈ Finset.Icc 1 (2 * m - 1), aM' k * integSin k θ₁ (2 * π) ρ α) +
        (∑ k ∈ Finset.range (2 * m), bM' k * integCos k θ₁ (2 * π) ρ α) := by
    have heq : (fun θ ↦ m2Minus θ₁ m P₁ Qtilde₁ Qtilde₂ θ * |1 + ρ - cos θ| ^ α) =
        fun θ ↦ ((2 * P₁.bM 0) * ∑ k ∈ Finset.Icc 1 (m - 1),
            csec k * (θ * sin ((k : ℝ) * θ)) +
          trigPoly m aM' bM' θ +
          ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
            (aM' r * sin ((r : ℝ) * θ) + bM' r * cos ((r : ℝ) * θ))) *
          |1 + ρ - cos θ| ^ α := by
      ext θ
      rw [(prop3_decomp θ₁ m P₁ Qtilde₁ Qtilde₂ θ).2]
      congr 1; congr 1
      · congr 1
        refine trigPoly_congr_eq_coeffs (fun k hk ↦ ?_) (fun k hk ↦ ?_)
        · dsimp only [aM']; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        · dsimp only [bM']; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' := (Finset.mem_Icc.mp hr).1
        have hrm : ¬ r ≤ m := by omega
        simp only [aM', bM', hrm, ↓reduceIte]
    rw [heq]
    exact prop5_m2_integral_eq θ₁ (2 * π) hm α (2 * P₁.bM 0) csec aM' bM' hρ
  rw [hm2p, hm2m, prop5TupleEval_apply]
  have hIcc_sub : Finset.Icc 1 (m - 1) ⊆ Finset.Icc 1 (2 * m - 1) := fun k hk ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩
  rcases hθ₁ with hlt | hgt
  · have hϑ : ϑ = θ₁ := ite_eq_left_iff.mpr fun h ↦ absurd hlt.2 h
    have hβ₂ : β₂ = 4 * P₁.bM 0 := ite_eq_left_iff.mpr fun h ↦ absurd hlt.2 h
    rw [hϑ]
    have hsec :
        (∑ k ∈ Finset.Icc 1 (m - 1), (2 * P₁.bP 0 * csec k) * integThetaSin k 0 θ₁ ρ α) +
        (∑ k ∈ Finset.Icc 1 (m - 1), (2 * P₁.bM 0 * csec k) * integThetaSin k θ₁ (2 * π) ρ α) =
        (∑ k ∈ Finset.Icc 1 (m - 1),
          csec k * (β₁ * integThetaSin k 0 θ₁ ρ α + β₂ * integThetaSin k θ₁ π ρ α)) -
        (∑ k ∈ Finset.Icc 1 (m - 1), (2 * π * (2 * P₁.bM 0) * csec k) * integSin k 0 θ₁ ρ α) -
        π * β₂ * ∑ k ∈ Finset.Icc 1 (m - 1), csec k * integSin k θ₁ π ρ α := by
      rw [hβ₂, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hD := (lemforSCD_part1 k θ₁ hρ α).2.2
      rw [hD]; dsimp only [β₁]; ring
    have hsin :
        ((∑ k ∈ Finset.Icc 1 (2 * m - 1), aP' k * integSin k 0 θ₁ ρ α) +
         (∑ k ∈ Finset.Icc 1 (2 * m - 1), aM' k * integSin k θ₁ (2 * π) ρ α)) -
        (∑ k ∈ Finset.Icc 1 (m - 1), (2 * π * (2 * P₁.bM 0) * csec k) * integSin k 0 θ₁ ρ α) =
        ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 θ₁ ρ α := by
      have hpad :
          (∑ k ∈ Finset.Icc 1 (m - 1), (2 * π * (2 * P₁.bM 0) * csec k) * integSin k 0 θ₁ ρ α) =
          ∑ k ∈ Finset.Icc 1 (2 * m - 1),
            (if k ≤ m - 1 then 2 * π * (2 * P₁.bM 0) * csec k else 0) * integSin k 0 θ₁ ρ α := by
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hpad, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(lemforSCD_part1 k θ₁ hρ α).1]
      dsimp only [lam]
      split_ifs <;> ring
    have hcos :
        (∑ k ∈ Finset.range (2 * m), bP' k * integCos k 0 θ₁ ρ α) +
        (∑ k ∈ Finset.range (2 * m), bM' k * integCos k θ₁ (2 * π) ρ α) =
        ∑ k ∈ Finset.range (2 * m), (μ₁ k * integCos k 0 θ₁ ρ α + μ₂ k * integCos k θ₁ π ρ α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(lemforSCD_part1 k θ₁ hρ α).2.1]
      dsimp only [μ₁, μ₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.2 h]
      ring
    linarith
  · have hnlt : ¬ θ₁ < π := not_lt.mpr hgt.1.le
    have hϑ : ϑ = 2 * π - θ₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hnlt
    have hβ₂ : β₂ = 4 * P₁.bP 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnlt
    rw [hϑ]
    have hsec :
        (∑ k ∈ Finset.Icc 1 (m - 1), (2 * P₁.bP 0 * csec k) * integThetaSin k 0 θ₁ ρ α) +
        (∑ k ∈ Finset.Icc 1 (m - 1), (2 * P₁.bM 0 * csec k) * integThetaSin k θ₁ (2 * π) ρ α) =
        (∑ k ∈ Finset.Icc 1 (m - 1),
          csec k * (β₁ * integThetaSin k 0 (2 * π - θ₁) ρ α +
            β₂ * integThetaSin k (2 * π - θ₁) π ρ α)) -
        (∑ k ∈ Finset.Icc 1 (m - 1),
          (2 * π * (2 * P₁.bM 0) * csec k) * integSin k 0 (2 * π - θ₁) ρ α) -
        π * β₂ * ∑ k ∈ Finset.Icc 1 (m - 1), csec k * integSin k (2 * π - θ₁) π ρ α := by
      rw [hβ₂, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨_, _, _, _, hDm, hDp⟩ := lemforSCD_part2 k θ₁ hρ α
      rw [hDm, hDp]; dsimp only [β₁]; ring
    have hsin :
        ((∑ k ∈ Finset.Icc 1 (2 * m - 1), aP' k * integSin k 0 θ₁ ρ α) +
         (∑ k ∈ Finset.Icc 1 (2 * m - 1), aM' k * integSin k θ₁ (2 * π) ρ α)) -
        (∑ k ∈ Finset.Icc 1 (m - 1),
          (2 * π * (2 * P₁.bM 0) * csec k) * integSin k 0 (2 * π - θ₁) ρ α) =
        ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 (2 * π - θ₁) ρ α := by
      have hpad :
          (∑ k ∈ Finset.Icc 1 (m - 1),
            (2 * π * (2 * P₁.bM 0) * csec k) * integSin k 0 (2 * π - θ₁) ρ α) =
          ∑ k ∈ Finset.Icc 1 (2 * m - 1),
            (if k ≤ m - 1 then 2 * π * (2 * P₁.bM 0) * csec k else 0) *
              integSin k 0 (2 * π - θ₁) ρ α := by
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hpad, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨hS0, hSm, _, _, _, _⟩ := lemforSCD_part2 k θ₁ hρ α
      have hSm' : integSin k θ₁ (2 * π) ρ α = -integSin k 0 (2 * π - θ₁) ρ α := by linarith
      rw [hS0, hSm']
      dsimp only [lam]
      split_ifs <;> ring
    have hcos :
        (∑ k ∈ Finset.range (2 * m), bP' k * integCos k 0 θ₁ ρ α) +
        (∑ k ∈ Finset.range (2 * m), bM' k * integCos k θ₁ (2 * π) ρ α) =
        ∑ k ∈ Finset.range (2 * m),
          (μ₁ k * integCos k 0 (2 * π - θ₁) ρ α + μ₂ k * integCos k (2 * π - θ₁) π ρ α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨_, _, hC0, hCm, _, _⟩ := lemforSCD_part2 k θ₁ hρ α
      rw [hC0, hCm]
      dsimp only [μ₁, μ₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]
      ring
    linarith
where
  trigPoly_congr_eq_coeffs {m : ℕ} {a₁ a₂ b₁ b₂ : ℕ → ℝ} {θ : ℝ}
      (ha : ∀ k ≤ m, a₁ k = a₂ k) (hb : ∀ k ≤ m, b₁ k = b₂ k) :
      trigPoly m a₁ b₁ θ = trigPoly m a₂ b₂ θ := by
    simp only [trigPoly_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ha k hk', hb k hk']

private lemma zoneMeanDrift_adjust_a1 {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 (2 * π)) (m : ℕ) (hm : 1 ≤ m)
    (aP0 aM0 bP0 bM0 : ℕ → ℝ) (haP1 : aP0 1 = 0) :
    ∃ a1 : ℝ,
      let P₁ : TwoZoneTrigCoeffs :=
        ⟨fun k ↦ if k = 1 then a1 else aP0 k, aM0, bP0, bM0⟩
      zoneMeanDrift θ₁ m P₁ = 0 := by
  have hcos_lt : cos θ₁ < 1 := by
    by_cases hpi : θ₁ ≤ π
    · simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ₁.1.le, hpi⟩ hθ₁.1
    · have hlt : 0 < 2 * π - θ₁ := by linarith [hθ₁.2]
      have hle : 2 * π - θ₁ ≤ π := by linarith
      simpa [Real.cos_two_pi_sub] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hlt.le, hle⟩ hlt
  have hdenom : 1 - cos θ₁ ≠ 0 := by linarith
  let P0 : TwoZoneTrigCoeffs := ⟨aP0, aM0, bP0, bM0⟩
  let a1 : ℝ := -zoneMeanDrift θ₁ m P0 / (1 - cos θ₁)
  refine ⟨a1, ?_⟩
  intro P₁
  have hev : ∀ s : ℝ, P₁.evalPlus m s = P0.evalPlus m s + a1 * sin s := fun s ↦ by
    simp only [P₁, P0, TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply]
    have hmem1 : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem1]
    have hrem : (∑ k ∈ (Finset.range (m + 1)).erase 1,
          ((if k = 1 then a1 else aP0 k) * sin ((k : ℝ) * s) + bP0 k * cos ((k : ℝ) * s))) =
        ∑ k ∈ (Finset.range (m + 1)).erase 1,
          (aP0 k * sin ((k : ℝ) * s) + bP0 k * cos ((k : ℝ) * s)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
    rw [hrem]; simp [haP1]; ring
  have hint_sin : (∫ s in (0 : ℝ)..θ₁, a1 * sin s) = a1 * (1 - cos θ₁) := by
    rw [intervalIntegral.integral_const_mul, integral_sin]; simp
  have hP0_fn : P0.evalPlus m = trigPoly m P0.aP P0.bP :=
    funext (TwoZoneTrigCoeffs.evalPlus_apply m P0)
  have hint_P0 : IntervalIntegrable (P0.evalPlus m) volume 0 θ₁ :=
    hP0_fn ▸ (contDiff_trigPoly m _ _ (n := 0)).continuous.intervalIntegrable 0 θ₁
  have hint_s : IntervalIntegrable (fun s ↦ a1 * sin s) volume 0 θ₁ :=
    (continuous_const.mul continuous_sin).intervalIntegrable 0 θ₁
  have hev_fn : P₁.evalPlus m = fun s ↦ P0.evalPlus m s + a1 * sin s := funext hev
  rw [zoneMeanDrift_apply, hev_fn, intervalIntegral.integral_add hint_P0 hint_s, hint_sin]
  have hev_m : P₁.evalMinus m = P0.evalMinus m :=
    funext fun s ↦ by simp only [TwoZoneTrigCoeffs.evalMinus_apply, P₁, P0]
  rw [hev_m]
  have hz : (∫ θ in (0 : ℝ)..θ₁, P0.evalPlus m θ) + ∫ θ in θ₁..(2 * π), P0.evalMinus m θ =
      zoneMeanDrift θ₁ m P0 := (zoneMeanDrift_apply θ₁ m P0).symm
  dsimp only [a1]
  have h1 : (-zoneMeanDrift θ₁ m P0 / (1 - cos θ₁)) * (1 - cos θ₁) = -zoneMeanDrift θ₁ m P0 :=
    div_mul_cancel₀ _ hdenom
  linarith

/-- Full parameter surjectivity (`prop5`) for `θ₁ ∈ (0, π) ∪ (π, 2π)` and `1 ≤ m`:
every target `(p₂₀, β₁, β₂, η, lam, μ₁, μ₂)` satisfying Convention `2 ≤ m → η (m - 1) ≠ 0`
is realized by `abelM2` with `M₁ ≡ 0`. -/
theorem prop5_surjective {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) {m : ℕ} (hm : 1 ≤ m)
    (p₂₀ β₁ β₂ : ℝ) (η lam μ₁ μ₂ : ℕ → ℝ) (hη_top : 2 ≤ m → η (m - 1) ≠ 0) :
    let ϑ := if θ₁ < π then θ₁ else 2 * π - θ₁
    ∃ P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs,
      (∀ α : ℝ, ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
        abelM1 θ₁ m P₁ Qtilde₁ α ρ = 0) ∧
      (∀ {α : ℝ}, (∀ j : ℕ, α ≠ j) → ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
        abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
          prop5TupleEval ϑ m α p₂₀ β₁ β₂ η lam μ₁ μ₂ ρ) := by
  intro ϑ
  have hθ₁_2pi : θ₁ ∈ Ioo 0 (2 * π) := by
    rcases hθ₁ with h | h <;> exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  let q : ℕ → ℝ :=
    if m = 1 then (fun k ↦ if k = 1 then 1 else 0)
    else prop3CRealize m (fun j ↦ η (j - 1))
  let Qtilde₁ : TwoZoneTrigCoeffs := ⟨q, q, fun _ ↦ 0, fun _ ↦ 0⟩
  let b10P : ℝ := if θ₁ < π then (β₁ - β₂ / 2) / 2 else β₂ / 4
  let b10M : ℝ := if θ₁ < π then β₂ / 4 else (β₁ - β₂ / 2) / 2
  let aP_hi : ℕ → ℝ :=
    if hm2 : 2 ≤ m then highCrossRealize m q (fun r ↦ lam r) else fun _ ↦ 0
  let bP_hi : ℕ → ℝ :=
    if hm2 : 2 ≤ m then
      highCrossRealize m q (fun r ↦ if θ₁ < π then μ₁ r - μ₂ r / 2 else μ₂ r / 2)
    else fun _ ↦ 0
  let bM_hi : ℕ → ℝ :=
    if hm2 : 2 ≤ m then
      highCrossRealize m q (fun r ↦ if θ₁ < π then μ₂ r / 2 else μ₁ r - μ₂ r / 2)
    else fun _ ↦ 0
  let bP_seq : ℕ → ℝ := fun k ↦ if k = 0 then b10P else bP_hi k
  let bM_seq : ℕ → ℝ := fun k ↦ if k = 0 then b10M else bM_hi k
  have haP_1 : (fun k ↦ if k = 0 then 0 else aP_hi k) 1 = 0 := by
    dsimp only
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    dsimp only [aP_hi]; split_ifs with hm2
    · have hm_ne1 : m ≠ 1 := by omega
      have hq_eq : q = prop3CRealize m (fun j ↦ η (j - 1)) := by
        dsimp only [q]; rw [ite_eq_right hm_ne1]
      have htop := (prop3CRealize_eq m (fun j ↦ η (j - 1))).2 m
        (Finset.mem_Icc.mpr ⟨hm2, le_rfl⟩)
      rw [prop3C_top hm] at htop
      refine (highCrossRealize_eq hm2 (fun hq0 ↦ hη_top hm2 ?_) _).1 1 (Or.inl (by omega))
      rw [← htop, ← hq_eq, hq0, mul_zero]
    · rfl
  obtain ⟨a1, hdrift1⟩ := zoneMeanDrift_adjust_a1 hθ₁_2pi m hm
    (fun k ↦ if k = 0 then 0 else aP_hi k) (fun _ ↦ 0) bP_seq bM_seq haP_1
  let P₁ : TwoZoneTrigCoeffs :=
    ⟨fun k ↦ if k = 1 then a1 else (if k = 0 then 0 else aP_hi k), fun _ ↦ 0, bP_seq, bM_seq⟩
  have hP1_aP : ∀ k, 2 ≤ k → P₁.aP k = aP_hi k := fun k hk ↦ by
    dsimp only [P₁]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hP1_bP : ∀ k, 2 ≤ k → P₁.bP k = bP_hi k := fun k hk ↦ by
    dsimp only [P₁, bP_seq]; rw [ite_eq_right_iff.mpr (by omega)]
  have hP1_bM : ∀ k, 2 ≤ k → P₁.bM k = bM_hi k := fun k hk ↦ by
    dsimp only [P₁, bM_seq]; rw [ite_eq_right_iff.mpr (by omega)]
  have hP1_bP0 : P₁.bP 0 = b10P := rfl
  have hP1_bM0 : P₁.bM 0 = b10M := rfl
  let low_aP : ℕ → ℝ := fun k ↦ rQuotLowA m q (f1PlusConst m P₁) P₁.aP P₁.bP k
  let low_bP : ℕ → ℝ := fun k ↦ rQuotLowB m q P₁.aP P₁.bP k
  let low_aM : ℕ → ℝ := fun k ↦ rQuotLowA m q (f1MinusConst θ₁ m P₁) P₁.aM P₁.bM k
  let low_bM : ℕ → ℝ := fun k ↦ rQuotLowB m q P₁.aM P₁.bM k
  let Qtilde₂ : TwoZoneTrigCoeffs :=
    if θ₁ < π then
      ⟨fun k ↦
          lam k + (if k ≤ m - 1 then 2 * π * (2 * b10M) * η k else 0) + low_aP k - low_aM k,
       fun _ ↦ 0,
       fun k ↦ (μ₁ k - μ₂ k / 2) + low_bP k,
       fun k ↦ μ₂ k / 2 + low_bM k⟩
    else
      ⟨fun k ↦
          lam k + (if k ≤ m - 1 then 2 * π * (2 * b10M) * η k else 0) + low_aP k - low_aM k,
       fun _ ↦ 0,
       fun k ↦ μ₂ k / 2 + low_bP k,
       fun k ↦ (μ₁ k - μ₂ k / 2) + low_bM k⟩
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  let P₂ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then p₂₀ / (2 * π) else 0, fun k ↦ if k = 0 then p₂₀ / (2 * π) else 0⟩
  have hP2_ag : P₂.ZonesAgree m := (TwoZoneTrigCoeffs.zonesAgree_iff m P₂).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hdrift2 : zoneMeanDrift θ₁ m P₂ = p₂₀ := by
    rw [zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hP2_ag]
    dsimp only [P₂]
    rw [ite_eq_left rfl]
    exact mul_div_cancel₀ p₂₀ hpi
  have hM1 : ∀ α : ℝ, ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
      abelM1 θ₁ m P₁ Qtilde₁ α ρ = 0 := fun α ρ hρ ↦ by
    rcases hθ₁ with hlt | hgt
    · rw [prop1_case1 θ₁ m P₁ Qtilde₁ α hρ, hdrift1]
      simp [Qtilde₁]
    · rw [prop1_case2 θ₁ m P₁ Qtilde₁ α hρ, hdrift1]
      simp [Qtilde₁]
  refine ⟨P₁, P₂, Qtilde₁, Qtilde₂, hM1, fun {α} hα ρ hρ ↦ ?_⟩
  have hform := prop5_formula (Or.inl rfl) hθ₁ hm P₁ P₂ (Qtilde₁ := Qtilde₁) (Qtilde₂ := Qtilde₂)
    hα (fun ρ' hρ' ↦ hM1 α ρ' (Or.inl hρ')) hρ
  rw [hform, hdrift2, prop5TupleEval_apply, prop5TupleEval_apply]
  have hβ₁ : 2 * P₁.bP 0 + 2 * P₁.bM 0 = β₁ := by
    rw [hP1_bP0, hP1_bM0]; dsimp only [b10P, b10M]; split_ifs <;> ring
  have hβ₂ : (if θ₁ < π then 4 * P₁.bM 0 else 4 * P₁.bP 0) = β₂ := by
    rw [hP1_bP0, hP1_bM0]; dsimp only [b10P, b10M]; split_ifs <;> ring
  have hcsec : ∀ k ∈ Finset.Icc 1 (m - 1), prop3C m Qtilde₁.aP (k + 1) = η k := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hm2 : 2 ≤ m := by omega
    have hq : Qtilde₁.aP = prop3CRealize m (fun j ↦ η (j - 1)) := by
      dsimp only [Qtilde₁, q]; rw [ite_eq_right_iff.mpr (by omega)]
    rw [hq, (prop3CRealize_eq m (fun j ↦ η (j - 1))).2 (k + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.add_sub_cancel]
  have hqm : 2 ≤ m → Qtilde₁.aP m ≠ 0 := fun hm2 ↦ by
    have hq : Qtilde₁.aP = prop3CRealize m (fun j ↦ η (j - 1)) := by
      dsimp only [Qtilde₁, q]; rw [ite_eq_right (by omega : m ≠ 1)]
    have htop := (prop3CRealize_eq m (fun j ↦ η (j - 1))).2 m
      (Finset.mem_Icc.mpr ⟨hm2, le_rfl⟩)
    rw [prop3C_top hm] at htop
    intro h0; apply hη_top hm2
    rw [← htop, ← hq, h0, mul_zero]
  have hhc_eq : ∀ {w w' : ℕ → ℝ} {r : ℕ}, m + 1 ≤ r →
      (∀ k, 2 ≤ k → w k = w' k) →
      highCrossCoeff m Qtilde₁.aP w r = highCrossCoeff m Qtilde₁.aP w' r := by
    intro w w' r hr hww'
    rw [highCrossCoeff_apply, highCrossCoeff_apply]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_Icc.mp hl
    split_ifs with hcond
    · have hl2 : 2 ≤ l := by omega
      rw [hww' l hl2]
    · rfl
  have hlam : ∀ k ∈ Finset.Icc 1 (2 * m - 1),
      (if k ≤ m - 1 then
          (if k ≤ m then Qtilde₂.aP k - low_aP k else -highCrossCoeff m Qtilde₁.aP P₁.aP k) -
          (if k ≤ m then Qtilde₂.aM k - low_aM k else -highCrossCoeff m Qtilde₁.aP P₁.aM k) -
          2 * π * (2 * P₁.bM 0) * prop3C m Qtilde₁.aP (k + 1)
        else
          (if k ≤ m then Qtilde₂.aP k - low_aP k else -highCrossCoeff m Qtilde₁.aP P₁.aP k) -
          (if k ≤ m then Qtilde₂.aM k - low_aM k else -highCrossCoeff m Qtilde₁.aP P₁.aM k)) =
      lam k := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    by_cases hkm : k ≤ m
    · have hQ2P : Qtilde₂.aP k =
          lam k + (if k ≤ m - 1 then 2 * π * (2 * b10M) * η k else 0) + low_aP k - low_aM k := by
        dsimp only [Qtilde₂]; by_cases hlt : θ₁ < π <;> simp only [hlt, ↓reduceIte]
      have hQ2M : Qtilde₂.aM k = 0 := by
        dsimp only [Qtilde₂]; by_cases hlt : θ₁ < π <;> simp only [hlt, ↓reduceIte]
      simp only [hkm, ↓reduceIte, hQ2P, hQ2M, hP1_bM0]
      by_cases hkm1 : k ≤ m - 1
      · have hcs := hcsec k (Finset.mem_Icc.mpr ⟨hk'.1, hkm1⟩)
        simp only [hkm1, ↓reduceIte, hcs]; ring
      · simp only [hkm1, ↓reduceIte]; ring
    · have hm2 : 2 ≤ m := by omega
      have hkm1 : ¬ k ≤ m - 1 := by omega
      have hPa : highCrossCoeff m Qtilde₁.aP P₁.aP k = highCrossCoeff m Qtilde₁.aP aP_hi k :=
        hhc_eq (by omega) hP1_aP
      have hMa : highCrossCoeff m Qtilde₁.aP P₁.aM k = 0 := by
        rw [highCrossCoeff_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by
          split_ifs <;> simp [P₁]
      have haP_real : -highCrossCoeff m Qtilde₁.aP aP_hi k = lam k := by
        have hhr := (highCrossRealize_eq hm2 (hqm hm2) (fun r ↦ lam r)).2 k
          (Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩)
        have hhi : aP_hi = highCrossRealize m q (fun r ↦ lam r) := by
          dsimp only [aP_hi]; exact dite_eq_left hm2
        rwa [← hhi] at hhr
      simp only [hkm1, hkm, ↓reduceIte, hPa, hMa, neg_zero, sub_zero, haP_real]
  have hmu : ∀ k ∈ Finset.range (2 * m),
      ((if k ≤ m then Qtilde₂.bP k - low_bP k else -highCrossCoeff m Qtilde₁.aP P₁.bP k) +
       (if k ≤ m then Qtilde₂.bM k - low_bM k else -highCrossCoeff m Qtilde₁.aP P₁.bM k)) *
        integCos k 0 ϑ ρ α +
      (if θ₁ < π then
          2 * (if k ≤ m then Qtilde₂.bM k - low_bM k else -highCrossCoeff m Qtilde₁.aP P₁.bM k)
        else
          2 * (if k ≤ m then Qtilde₂.bP k - low_bP k else -highCrossCoeff m Qtilde₁.aP P₁.bP k)) *
        integCos k ϑ π ρ α =
      μ₁ k * integCos k 0 ϑ ρ α + μ₂ k * integCos k ϑ π ρ α := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte]
      dsimp only [Qtilde₂]; by_cases hlt : θ₁ < π <;> simp only [hlt, ↓reduceIte] <;> ring_nf
    · have hm2 : 2 ≤ m := by omega
      have hPb : highCrossCoeff m Qtilde₁.aP P₁.bP k = highCrossCoeff m Qtilde₁.aP bP_hi k :=
        hhc_eq (by omega) hP1_bP
      have hMb : highCrossCoeff m Qtilde₁.aP P₁.bM k = highCrossCoeff m Qtilde₁.aP bM_hi k :=
        hhc_eq (by omega) hP1_bM
      have hbP_real : -highCrossCoeff m Qtilde₁.aP bP_hi k =
          if θ₁ < π then μ₁ k - μ₂ k / 2 else μ₂ k / 2 := by
        have hhr := (highCrossRealize_eq hm2 (hqm hm2)
          (fun r ↦ if θ₁ < π then μ₁ r - μ₂ r / 2 else μ₂ r / 2)).2 k
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hhi : bP_hi = highCrossRealize m q
            (fun r ↦ if θ₁ < π then μ₁ r - μ₂ r / 2 else μ₂ r / 2) := by
          dsimp only [bP_hi]; exact dite_eq_left hm2
        rwa [← hhi] at hhr
      have hbM_real : -highCrossCoeff m Qtilde₁.aP bM_hi k =
          if θ₁ < π then μ₂ k / 2 else μ₁ k - μ₂ k / 2 := by
        have hhr := (highCrossRealize_eq hm2 (hqm hm2)
          (fun r ↦ if θ₁ < π then μ₂ r / 2 else μ₁ r - μ₂ r / 2)).2 k
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hhi : bM_hi = highCrossRealize m q
            (fun r ↦ if θ₁ < π then μ₂ r / 2 else μ₁ r - μ₂ r / 2) := by
          dsimp only [bM_hi]; exact dite_eq_left hm2
        rwa [← hhi] at hhr
      simp only [hkm, ↓reduceIte, hPb, hMb, hbP_real, hbM_real]
      by_cases hlt : θ₁ < π <;> simp only [hlt, ↓reduceIte] <;> ring_nf
  have hsec_sum : (∑ k ∈ Finset.Icc 1 (m - 1), (fun k ↦ prop3C m Qtilde₁.aP (k + 1)) k *
        ((2 * P₁.bP 0 + 2 * P₁.bM 0) * integThetaSin k 0 ϑ ρ α +
         (if θ₁ < π then 4 * P₁.bM 0 else 4 * P₁.bP 0) * integThetaSin k ϑ π ρ α)) =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        η k * (β₁ * integThetaSin k 0 ϑ ρ α + β₂ * integThetaSin k ϑ π ρ α) :=
    Finset.sum_congr rfl fun k hk ↦ by dsimp only; rw [hcsec k hk, hβ₁, hβ₂]
  have hsec_sin : (∑ k ∈ Finset.Icc 1 (m - 1), (fun k ↦ prop3C m Qtilde₁.aP (k + 1)) k *
        integSin k ϑ π ρ α) =
      ∑ k ∈ Finset.Icc 1 (m - 1), η k * integSin k ϑ π ρ α :=
    Finset.sum_congr rfl fun k hk ↦ by dsimp only; rw [hcsec k hk]
  have hsin_sum : (∑ k ∈ Finset.Icc 1 (2 * m - 1),
        (fun k ↦ if k ≤ m - 1 then
            (if k ≤ m then Qtilde₂.aP k - low_aP k else -highCrossCoeff m Qtilde₁.aP P₁.aP k) -
            (if k ≤ m then Qtilde₂.aM k - low_aM k else -highCrossCoeff m Qtilde₁.aP P₁.aM k) -
            2 * π * (2 * P₁.bM 0) * prop3C m Qtilde₁.aP (k + 1)
          else
            (if k ≤ m then Qtilde₂.aP k - low_aP k else -highCrossCoeff m Qtilde₁.aP P₁.aP k) -
            (if k ≤ m then Qtilde₂.aM k - low_aM k else -highCrossCoeff m Qtilde₁.aP P₁.aM k)) k *
          integSin k 0 ϑ ρ α) =
      ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 ϑ ρ α :=
    Finset.sum_congr rfl fun k hk ↦ by dsimp only; rw [hlam k hk]
  have hcos_sum : (∑ k ∈ Finset.range (2 * m),
        (((if k ≤ m then Qtilde₂.bP k - low_bP k else -highCrossCoeff m Qtilde₁.aP P₁.bP k) +
          (if k ≤ m then Qtilde₂.bM k - low_bM k else -highCrossCoeff m Qtilde₁.aP P₁.bM k)) *
           integCos k 0 ϑ ρ α +
         (if θ₁ < π then
             2 * (if k ≤ m then Qtilde₂.bM k - low_bM k else -highCrossCoeff m Qtilde₁.aP P₁.bM k)
           else
             2 * (if k ≤ m then Qtilde₂.bP k - low_bP k
                  else -highCrossCoeff m Qtilde₁.aP P₁.bP k)) *
           integCos k ϑ π ρ α)) =
      ∑ k ∈ Finset.range (2 * m),
        (μ₁ k * integCos k 0 ϑ ρ α + μ₂ k * integCos k ϑ π ρ α) :=
    Finset.sum_congr rfl fun k hk ↦ hmu k hk
  change p₂₀ + _ + _ - π * (if θ₁ < π then 4 * P₁.bM 0 else 4 * P₁.bP 0) * _ + _ = _
  rw [hsec_sum, hβ₂, hsec_sin]
  refine congrArg₂ (· + ·) ?_ hcos_sum
  refine congrArg₂ (· - ·) ?_ rfl
  refine congrArg₂ (· + ·) rfl hsin_sum

end Prop5

end Papers.arxiv_2603_25149

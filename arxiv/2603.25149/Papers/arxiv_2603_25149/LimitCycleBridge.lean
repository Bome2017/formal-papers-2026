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

public import Papers.arxiv_2603_25149.Defs
public import PaperLib.Analysis.ODE.PiecewiseBifurcation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Limit-Cycle Lifting Bridge from Reduced Equation `(equa3)` to Abel Equation `(equa1)`

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
branch-lifting, strip-Grönwall isolation, and first- and second-order Melnikov bifurcation theorems
lifting simple zeros of `abelM1` / `abelM2` on any connected component of `reducedAnnulus p`
to isolated periodic limit cycles of `(equa1)` in `namespace Papers.arxiv_2603_25149`.

## Main declarations

* `exists_sigma_of_isReducedComponent`: selects a branch sign `σ ∈ {1, -1}` whose image
  `reducedComponentOfBranch p σ` equals a given connected component `C` of `reducedAnnulus p`.
* `abel_limit_cycles_of_simple_M1_zeros`: lifts `k` distinct simple zeros of `abelM1` on
  `reducedComponentOfBranch p σ` to `k` pairwise distinct continuous branches of isolated
  two-zone periodic limit cycles of `(equa1)` for small `ε ≠ 0`.
* `abel_limit_cycles_of_simple_M2_zeros`: lifts `k` distinct simple zeros of `abelM2` on
  `reducedComponentOfBranch p σ` (when `abelM1 ≡ 0` on that component) to `k` pairwise distinct
  continuous branches of isolated two-zone periodic limit cycles of `(equa1)` for small `ε ≠ 0`.

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  lines 246–321.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2603_25149

section LimitCycleBridge

/-- Every connected component `C` of `reducedAnnulus p` (`p ≠ 1`) is realized as
`reducedComponentOfBranch p σ` for some branch sign `σ ∈ {1, -1}`. -/
theorem exists_sigma_of_isReducedComponent {p : ℤ} (hp1 : p ≠ 1) {C : Set ℝ}
    (hC : IsReducedComponent p C) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  rw [isReducedComponent_iff] at hC
  rcases hC with ⟨hCsub, rfl | rfl⟩
  · by_cases hlt : 1 - (p : ℝ) < 0
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [reducedComponentOfBranch_def, one_zpow, mul_one,
        ite_eq_right (not_lt.mpr hlt.le)]
    · have h1p_pos : 0 < 1 - (p : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) h1p.symm
      have hp_lt : p < 1 := by exact_mod_cast (sub_pos.mp h1p_pos)
      have hev_p : Even p := by
        by_contra hn
        have ho : Odd p := Int.not_even_iff_odd.mp hn
        have hm3 : (-3 : ℝ) ∈ reducedPosComponent := by
          have ha : reducedAnnulus p = reducedPosComponent := by
            rw [reducedAnnulus_def, ite_eq_right (not_lt.mpr hp_lt.le), ite_eq_left hp_lt,
              ite_eq_left ho]
          exact ha ▸ hCsub (by rw [reducedNegComponent_def, mem_Iio]; norm_num)
        rw [reducedPosComponent_def, mem_Ioi] at hm3
        norm_num at hm3
      have hodd : Odd (1 - p) := by obtain ⟨k, rfl⟩ := hev_p; exact ⟨-k, by omega⟩
      refine ⟨-1, Or.inr rfl, ?_⟩
      rw [reducedComponentOfBranch_def, hodd.neg_one_zpow, mul_neg_one,
        ite_eq_right (not_lt.mpr (neg_neg_of_pos h1p_pos).le)]
  · by_cases hpos : 0 < 1 - (p : ℝ)
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [reducedComponentOfBranch_def, one_zpow, mul_one, ite_eq_left hpos]
    · have h1p_neg : 1 - (p : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hpos) h1p
      have hp_gt : 1 < p := by exact_mod_cast (sub_neg.mp h1p_neg)
      have hev_p : Even p := by
        by_contra hn
        have ho : Odd p := Int.not_even_iff_odd.mp hn
        have h1 : (1 : ℝ) ∈ reducedNegComponent := by
          have ha : reducedAnnulus p = reducedNegComponent := by
            rw [reducedAnnulus_def, ite_eq_left hp_gt, ite_eq_left ho]
          exact ha ▸ hCsub (by rw [reducedPosComponent_def, mem_Ioi]; norm_num)
        rw [reducedNegComponent_def, mem_Iio] at h1
        norm_num at h1
      have hodd : Odd (1 - p) := by obtain ⟨k, rfl⟩ := hev_p; exact ⟨-k, by omega⟩
      refine ⟨-1, Or.inr rfl, ?_⟩
      rw [reducedComponentOfBranch_def, hodd.neg_one_zpow, mul_neg_one,
        ite_eq_left (neg_pos.mpr h1p_neg)]

private lemma sign_ne_zero_of_mem_signOfBranch {p : ℤ} {σ y : ℝ}
    (hy : y ∈ reducedSignOfBranch p σ) : y ≠ 0 := by
  rw [reducedSignOfBranch_def] at hy
  split_ifs at hy
  · exact hy.ne'
  · exact hy.ne

private lemma unperturbedOrbit_mem_signOfBranch {p : ℤ} {σ ρ : ℝ}
    (hρ : ρ ∈ reducedComponentOfBranch p σ) (θ : ℝ) :
    unperturbedOrbit ρ θ ∈ reducedSignOfBranch p σ := by
  rw [reducedComponentOfBranch_def] at hρ
  rw [reducedSignOfBranch_def]
  split_ifs at hρ ⊢
  · rw [reducedPosComponent_def, mem_Ioi] at hρ
    rw [mem_Ioi, unperturbedOrbit_eq_one_add]
    linarith [Real.cos_le_one θ]
  · rw [reducedNegComponent_def, mem_Iio] at hρ
    rw [mem_Iio, unperturbedOrbit_eq_one_add]
    linarith [Real.neg_one_le_cos θ]

private lemma contDiffOn_abs_rpow_of_ne_zero {α : ℝ} {Ω : Set ℝ}
    (hΩ : ∀ y ∈ Ω, y ≠ 0) : ContDiffOn ℝ (3 : ℕ) (fun y : ℝ ↦ |y| ^ α) Ω := by
  intro y hy
  rcases lt_or_gt_of_ne (hΩ y hy) with hlt | hgt
  · have hev : (fun z : ℝ ↦ |z| ^ α) =ᶠ[𝓝 y] fun z : ℝ ↦ (-z) ^ α :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun z hz ↦ by
        dsimp only; rw [abs_of_neg hz]
    have hneg : ContDiffAt ℝ (3 : ℕ) (fun z : ℝ ↦ (-z) ^ α) y :=
      (Real.contDiffAt_rpow_const_of_ne (p := α) (neg_pos.mpr hlt).ne').comp y
        contDiff_neg.contDiffAt
    exact (hneg.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun z : ℝ ↦ |z| ^ α) =ᶠ[𝓝 y] fun z : ℝ ↦ z ^ α :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun z hz ↦ by
        dsimp only; rw [abs_of_pos hz]
    have hpos : ContDiffAt ℝ (3 : ℕ) (fun z : ℝ ↦ z ^ α) y :=
      Real.contDiffAt_rpow_const_of_ne (p := α) hgt.ne'
    exact (hpos.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma iteratedDeriv_abs_rpow_of_ne_zero {α : ℝ} (j : ℕ) :
    ∀ {y : ℝ}, y ≠ 0 →
      iteratedDeriv j (fun z : ℝ ↦ |z| ^ α) y =
        (∏ r ∈ Finset.range j, (α - (r : ℝ))) * |y| ^ α * y⁻¹ ^ j := by
  induction j with
  | zero => intro y _; simp
  | succ j ih =>
    intro y hy
    have hev : iteratedDeriv j (fun z : ℝ ↦ |z| ^ α) =ᶠ[𝓝 y]
        fun z : ℝ ↦ (∏ r ∈ Finset.range j, (α - (r : ℝ))) * |z| ^ α * z⁻¹ ^ j :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) fun z hz ↦ ih hz
    have hd1 : HasDerivAt (fun z : ℝ ↦ |z| ^ α) (α * |y| ^ α / y) y := hasDerivAt_abs_rpow hy
    have hd2 : HasDerivAt (fun z : ℝ ↦ z⁻¹ ^ j)
        ((j : ℝ) * y⁻¹ ^ (j - 1) * (- (y ^ 2)⁻¹)) y :=
      (hasDerivAt_inv hy).pow j
    have hprod := (hd1.const_mul (∏ r ∈ Finset.range j, (α - (r : ℝ)))).mul hd2
    have hpd : deriv (fun z ↦ (∏ r ∈ Finset.range j, (α - (r : ℝ))) * |z| ^ α * z⁻¹ ^ j) y =
        (∏ r ∈ Finset.range j, (α - (r : ℝ))) * (α * |y| ^ α / y) * y⁻¹ ^ j +
          (∏ r ∈ Finset.range j, (α - (r : ℝ))) * |y| ^ α *
            ((j : ℝ) * y⁻¹ ^ (j - 1) * -(y ^ 2)⁻¹) := hprod.deriv
    rw [iteratedDeriv_succ, hev.deriv_eq, hpd, Finset.prod_range_succ]
    rcases j with _ | k
    · simp; ring
    · have he : k + 1 - 1 = k := Nat.succ_sub_one k
      rw [he]
      push_cast
      calc ((∏ r ∈ Finset.range (k + 1), (α - (r : ℝ))) * (α * |y| ^ α / y)) * y⁻¹ ^ (k + 1) +
              ((∏ r ∈ Finset.range (k + 1), (α - (r : ℝ))) * |y| ^ α) *
                (((k : ℝ) + 1) * y⁻¹ ^ k * -(y ^ 2)⁻¹)
          = (∏ r ∈ Finset.range (k + 1), (α - (r : ℝ))) *
              (α * |y| ^ α * (y⁻¹ ^ (k + 1) / y) -
                ((k : ℝ) + 1) * |y| ^ α * (y⁻¹ ^ k * (y ^ 2)⁻¹)) := by ring
        _ = (∏ r ∈ Finset.range (k + 1), (α - (r : ℝ))) * (α - ((k : ℝ) + 1)) *
              |y| ^ α * y⁻¹ ^ (k + 2) := by
            rw [show y⁻¹ ^ (k + 1) / y = y⁻¹ ^ (k + 2) by
                rw [div_eq_mul_inv, ← pow_succ],
              show y⁻¹ ^ k * (y ^ 2)⁻¹ = y⁻¹ ^ (k + 2) by
                rw [← inv_pow, ← pow_add]]
            ring

private lemma trigPert_regularity (pFn qFn : ℝ → ℝ) (hp : Continuous pFn) (hq : Continuous qFn)
    (α : ℝ) {Ω : Set ℝ} (hΩ : ∀ y ∈ Ω, y ≠ 0) (a b : ℝ) {F : ℝ → ℝ → ℝ}
    (hF : ∀ t y, F t y = pFn t + qFn t * |y| ^ α) :
    (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (F t) Ω) ∧
    (∀ j ≤ 3, ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F q.1) q.2) (Icc a b ×ˢ Ω)) := by
  have hF_eq : ∀ t, F t = fun y ↦ pFn t + qFn t * |y| ^ α := fun t ↦ funext (hF t)
  have hcd_rpow : ContDiffOn ℝ (3 : ℕ) (fun y : ℝ ↦ |y| ^ α) Ω :=
    contDiffOn_abs_rpow_of_ne_zero hΩ
  constructor
  · intro t _
    rw [hF_eq t]
    exact (contDiffOn_const (c := pFn t)).add ((contDiffOn_const (c := qFn t)).mul hcd_rpow)
  · intro j _
    have hq0 : ∀ q ∈ Icc a b ×ˢ Ω, q.2 ≠ 0 := fun _ hq ↦ hΩ _ hq.2
    have habs : ContinuousOn (fun q : ℝ × ℝ ↦ |q.2| ^ α) (Icc a b ×ˢ Ω) :=
      (continuousOn_snd.abs).rpow_const fun _ hq ↦ Or.inl (abs_pos.mpr (hq0 _ hq)).ne'
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have heq : ∀ q ∈ Icc a b ×ˢ Ω,
          iteratedDeriv 0 (F q.1) q.2 = pFn q.1 + qFn q.1 * |q.2| ^ α := fun q _ ↦ by
        rw [iteratedDeriv_zero, hF q.1 q.2]
      refine ContinuousOn.congr ?_ heq
      have hp1 : ContinuousOn (fun q : ℝ × ℝ ↦ pFn q.1) (Icc a b ×ˢ Ω) :=
        (hp.comp continuous_fst).continuousOn
      have hq1 : ContinuousOn (fun q : ℝ × ℝ ↦ qFn q.1) (Icc a b ×ˢ Ω) :=
        (hq.comp continuous_fst).continuousOn
      exact hp1.add (hq1.mul habs)
    · have heq : ∀ q ∈ Icc a b ×ˢ Ω,
          iteratedDeriv j (F q.1) q.2 =
            qFn q.1 * ((∏ r ∈ Finset.range j, (α - (r : ℝ))) * |q.2| ^ α * q.2⁻¹ ^ j) := by
        intro q hq
        rw [hF_eq q.1, iteratedDeriv_const_add hj, iteratedDeriv_const_mul_field,
          iteratedDeriv_abs_rpow_of_ne_zero j (hq0 q hq)]
      refine ContinuousOn.congr ?_ heq
      have hinv : ContinuousOn (fun q : ℝ × ℝ ↦ q.2⁻¹ ^ j) (Icc a b ×ˢ Ω) :=
        (continuousOn_snd.inv₀ hq0).pow j
      exact (hq.comp continuous_fst).continuousOn.mul
        ((continuousOn_const.mul habs).mul hinv)

private lemma reducedPert1_regularity (m : ℕ) (P Q : TwoZoneTrigCoeffs) (α : ℝ)
    {Ω : Set ℝ} (hΩ : ∀ y ∈ Ω, y ≠ 0) (a b : ℝ) :
    (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert1Plus m P Q α t) Ω) ∧
    (∀ j ≤ 3, ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert1Plus m P Q α q.1) q.2) (Icc a b ×ˢ Ω)) ∧
    (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert1Minus m P Q α t) Ω) ∧
    (∀ j ≤ 3, ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert1Minus m P Q α q.1) q.2)
      (Icc a b ×ˢ Ω)) := by
  have hpP : Continuous (P.evalPlus m) :=
    (contDiff_trigPoly m P.aP P.bP (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m P θ).symm
  have hpM : Continuous (P.evalMinus m) :=
    (contDiff_trigPoly m P.aM P.bM (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalMinus_apply m P θ).symm
  have hqP : Continuous (Q.evalPlus m) :=
    (contDiff_trigPoly m Q.aP Q.bP (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m Q θ).symm
  have hqM : Continuous (Q.evalMinus m) :=
    (contDiff_trigPoly m Q.aM Q.bM (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalMinus_apply m Q θ).symm
  obtain ⟨h1, h2⟩ := trigPert_regularity (P.evalPlus m) (Q.evalPlus m) hpP hqP α hΩ a b
    (reducedPert1Plus_apply m P Q α)
  obtain ⟨h3, h4⟩ := trigPert_regularity (P.evalMinus m) (Q.evalMinus m) hpM hqM α hΩ a b
    (reducedPert1Minus_apply m P Q α)
  exact ⟨h1, h2, h3, h4⟩

private lemma reducedPert2_regularity (m : ℕ) (P Q : TwoZoneTrigCoeffs) (α : ℝ)
    {Ω : Set ℝ} (hΩ : ∀ y ∈ Ω, y ≠ 0) (a b : ℝ) :
    (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert2Plus m P Q α t) Ω) ∧
    (∀ j ≤ 3, ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert2Plus m P Q α q.1) q.2) (Icc a b ×ˢ Ω)) ∧
    (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert2Minus m P Q α t) Ω) ∧
    (∀ j ≤ 3, ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert2Minus m P Q α q.1) q.2)
      (Icc a b ×ˢ Ω)) := by
  have hpP : Continuous (P.evalPlus m) :=
    (contDiff_trigPoly m P.aP P.bP (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m P θ).symm
  have hpM : Continuous (P.evalMinus m) :=
    (contDiff_trigPoly m P.aM P.bM (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalMinus_apply m P θ).symm
  have hqP : Continuous (Q.evalPlus m) :=
    (contDiff_trigPoly m Q.aP Q.bP (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m Q θ).symm
  have hqM : Continuous (Q.evalMinus m) :=
    (contDiff_trigPoly m Q.aM Q.bM (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalMinus_apply m Q θ).symm
  obtain ⟨h1, h2⟩ := trigPert_regularity (P.evalPlus m) (Q.evalPlus m) hpP hqP α hΩ a b
    (reducedPert2Plus_apply m P Q α)
  obtain ⟨h3, h4⟩ := trigPert_regularity (P.evalMinus m) (Q.evalMinus m) hpM hqM α hΩ a b
    (reducedPert2Minus_apply m P Q α)
  exact ⟨h1, h2, h3, h4⟩

private lemma continuousOn_reducedToAbel_branch {p : ℤ} (hp1 : p ≠ 1) {σ : ℝ}
    (_hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (reducedToAbel p σ) (reducedSignOfBranch p σ) := by
  have h1p : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.symm)
  have heq : reducedToAbel p σ = fun y ↦ σ * |(1 - (p : ℝ)) * y| ^ (1 / (1 - (p : ℝ))) :=
    funext (reducedToAbel_apply p σ)
  rw [heq]
  refine continuousOn_const.mul ?_
  refine ((continuousOn_const.mul continuousOn_id).abs).rpow_const fun y hy ↦ Or.inl ?_
  exact abs_ne_zero.mpr (mul_ne_zero h1p (sign_ne_zero_of_mem_signOfBranch hy))

private lemma continuousAt_abelToReduced_of_ne_zero {p : ℤ} {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (abelToReduced p) x₀ := by
  have heq : abelToReduced p = fun x ↦ (1 / (1 - (p : ℝ))) * x ^ (1 - p) :=
    funext (abelToReduced_apply p)
  rw [heq]
  exact continuousAt_const.mul (continuousAt_zpow₀ x₀ (1 - p) (Or.inl hx₀))

private lemma continuousOn_abelToReduced_of_ne_zero {p : ℤ} {S : Set ℝ}
    (hS : ∀ x ∈ S, x ≠ 0) : ContinuousOn (abelToReduced p) S :=
  fun x hx ↦ (continuousAt_abelToReduced_of_ne_zero (hS x hx)).continuousWithinAt

private lemma zpow_lip_on_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℤ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u ^ k - v ^ k| ≤ L * |u - v| := by
  let M : ℝ := max (a ^ (k - 1)) (b ^ (k - 1))
  have hM : ∀ t ∈ Icc a b, |t ^ (k - 1)| ≤ M := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [abs_of_pos (zpow_pos ht_pos _)]
    rcases hk1 : k - 1 with n | n
    · simp only [Int.ofNat_eq_natCast, zpow_natCast]
      dsimp only [M]; rw [hk1, Int.ofNat_eq_natCast, zpow_natCast]
      exact le_trans (pow_le_pow_left₀ ht_pos.le ht.2 n) (le_max_right _ _)
    · dsimp only [M]; rw [hk1]
      have hpow : t ^ Int.negSucc n ≤ a ^ Int.negSucc n := by
        simp only [zpow_negSucc]
        exact inv_anti₀ (pow_pos ha (n + 1)) (pow_le_pow_left₀ ha.le ht.1 (n + 1))
      exact le_trans hpow (le_max_left _ _)
  let L : ℝ := |(k : ℝ)| * M
  have hL : 0 ≤ L := mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) (hM a ⟨le_rfl, hab⟩))
  refine ⟨L, hL, fun u hu v hv ↦ ?_⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ k)
        ((k : ℝ) * · ^ (k - 1)) huv
        (fun t ht ↦ (continuousAt_zpow₀ t k (Or.inl (lt_of_lt_of_le ha
          ((Icc_subset_Icc hu.1 hv.2) ht).1).ne')).continuousWithinAt)
        (fun t ht ↦ hasDerivAt_zpow k t
          (Or.inl (lt_of_lt_of_le ha ((Ioo_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2))
            ht).1).ne'))
    have hξ_mem : ξ ∈ Icc a b :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2) hξ
    have heq : v ^ k - u ^ k = ((k : ℝ) * ξ ^ (k - 1)) * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
    rw [abs_sub_comm (u ^ k) (v ^ k), abs_sub_comm u v, heq, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM ξ hξ_mem) (abs_nonneg _)) (abs_nonneg _)
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ k)
        ((k : ℝ) * · ^ (k - 1)) hvu
        (fun t ht ↦ (continuousAt_zpow₀ t k (Or.inl (lt_of_lt_of_le ha
          ((Icc_subset_Icc hv.1 hu.2) ht).1).ne')).continuousWithinAt)
        (fun t ht ↦ hasDerivAt_zpow k t
          (Or.inl (lt_of_lt_of_le ha ((Ioo_subset_Icc_self.trans (Icc_subset_Icc hv.1 hu.2))
            ht).1).ne'))
    have hξ_mem : ξ ∈ Icc a b :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc hv.1 hu.2) hξ
    have heq : u ^ k - v ^ k = ((k : ℝ) * ξ ^ (k - 1)) * (u - v) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hvu).ne']
    rw [heq, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM ξ hξ_mem) (abs_nonneg _)) (abs_nonneg _)

private lemma abel_sign_preserved_near_orbit {p q : ℤ} {θ₁ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₁_le : θ₁ ≤ 2 * π) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (m : ℕ)
    (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) (ε : ℝ) {x : ℝ → ℝ}
    (hx_sol : ODE.IsPiecewiseScalarODESolOn θ₁ (2 * π)
      (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε) (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x)
    (hx_pos : ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ) :
    ∃ η > 0, ∀ {z : ℝ → ℝ},
      ODE.IsPiecewiseScalarODESolOn θ₁ (2 * π)
        (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε) (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) z →
      |z 0 - x 0| < η → ∀ θ ∈ Icc 0 (2 * π), 0 < σ * z θ := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have h0_mem : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, h2pi⟩
  have hcont_sx : ContinuousOn (fun θ ↦ σ * x θ) (Icc 0 (2 * π)) :=
    continuousOn_const.mul hx_sol.continuousOn
  obtain ⟨θ_min, hθmin_mem, hθmin_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hcont_sx
  obtain ⟨θ_max, hθmax_mem, hθmax_ge⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ hcont_sx
  let u_lo : ℝ := σ * x θ_min
  let u_hi : ℝ := σ * x θ_max
  have hu_lo : 0 < u_lo := hx_pos θ_min hθmin_mem
  have hu_le : u_lo ≤ u_hi := hθmin_le hθmax_mem
  let r_strip : ℝ := u_lo / 2
  have hr_strip : 0 < r_strip := half_pos hu_lo
  let I_pos : Set ℝ := Icc (u_lo / 2) (u_hi + u_lo / 2)
  have hI_pos_le : u_lo / 2 ≤ u_hi + u_lo / 2 := by linarith
  obtain ⟨Lp, hLp, hzpow_p⟩ := zpow_lip_on_Icc hr_strip hI_pos_le p
  obtain ⟨Lq, hLq, hzpow_q⟩ := zpow_lip_on_Icc hr_strip hI_pos_le q
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlip_zpow : ∀ (k : ℤ) (L : ℝ),
      (∀ u ∈ I_pos, ∀ v ∈ I_pos, |u ^ k - v ^ k| ≤ L * |u - v|) →
      ∀ z₁ z₂ : ℝ, σ * z₁ ∈ I_pos → σ * z₂ ∈ I_pos → |z₁ ^ k - z₂ ^ k| ≤ L * |z₁ - z₂| := by
    intro k L hzpow z₁ z₂ hz₁ hz₂
    have hsp : ∀ z : ℝ, z ^ k = σ ^ k * (σ * z) ^ k := fun z ↦ by
      rw [mul_zpow, ← mul_assoc, ← zpow_add₀ (by rcases hσ with rfl | rfl <;> norm_num),
        ← two_mul, show (2 : ℤ) * k = k + k by ring]
      have hsq : σ ^ (k + k) = 1 := by
        rw [show k + k = 2 * k by ring, zpow_mul,
          show σ ^ (2 : ℤ) = σ ^ (2 : ℕ) from zpow_ofNat σ 2, hσ2, one_zpow]
      rw [hsq, one_mul]
    rw [hsp z₁, hsp z₂, ← mul_sub, abs_mul, abs_zpow, hσ_abs, one_zpow, one_mul]
    calc |(σ * z₁) ^ k - (σ * z₂) ^ k|
        ≤ L * |σ * z₁ - σ * z₂| := hzpow (σ * z₁) hz₁ (σ * z₂) hz₂
      _ = L * |σ * (z₁ - z₂)| := by ring_nf
      _ = L * |z₁ - z₂| := by rw [abs_mul, hσ_abs, one_mul]
  let boundCoeff : TwoZoneTrigCoeffs → ℝ := fun c ↦
    ∑ k ∈ Finset.range (m + 1), (|c.aP k| + |c.bP k| + |c.aM k| + |c.bM k|)
  have htp_bd : ∀ c : TwoZoneTrigCoeffs, ∀ t : ℝ,
      |c.evalPlus m t| ≤ boundCoeff c ∧ |c.evalMinus m t| ≤ boundCoeff c := fun c t ↦ by
    have hP : |c.evalPlus m t| ≤ boundCoeff c := by
      rw [TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have h1 : |c.aP k * sin ((k : ℝ) * t) + c.bP k * cos ((k : ℝ) * t)| ≤
          |c.aP k| + |c.bP k| :=
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
      linarith [abs_nonneg (c.aM k), abs_nonneg (c.bM k)]
    have hM : |c.evalMinus m t| ≤ boundCoeff c := by
      rw [TwoZoneTrigCoeffs.evalMinus_apply, trigPoly_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have h1 : |c.aM k * sin ((k : ℝ) * t) + c.bM k * cos ((k : ℝ) * t)| ≤
          |c.aM k| + |c.bM k| :=
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
      linarith [abs_nonneg (c.aP k), abs_nonneg (c.bP k)]
    exact ⟨hP, hM⟩
  let M_A : ℝ := 1 + |ε| * boundCoeff P₁ + ε ^ 2 * boundCoeff P₂
  let M_B : ℝ := |ε| * boundCoeff Q₁ + ε ^ 2 * boundCoeff Q₂
  have hM_A : 0 ≤ M_A := by
    have : 0 ≤ boundCoeff P₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have : 0 ≤ boundCoeff P₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have hM_B : 0 ≤ M_B := by
    have : 0 ≤ boundCoeff Q₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have : 0 ≤ boundCoeff Q₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  let K : ℝ := max (M_A * Lp + M_B * Lq) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := by linarith
  have hK_ne : K ≠ 0 := by linarith
  have hlip_field : ∀ (t z₁ z₂ : ℝ), σ * z₁ ∈ I_pos → σ * z₂ ∈ I_pos →
      |abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε t z₁ - abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε t z₂| ≤
        K * |z₁ - z₂| ∧
      |abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε t z₁ - abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε t z₂| ≤
        K * |z₁ - z₂| := by
    intro t z₁ z₂ hz₁ hz₂
    have hpz := hlip_zpow p Lp hzpow_p z₁ z₂ hz₁ hz₂
    have hqz := hlip_zpow q Lq hzpow_q z₁ z₂ hz₁ hz₂
    have hA_p : |sin t + ε * P₁.evalPlus m t + ε ^ 2 * P₂.evalPlus m t| ≤ M_A := by
      have h1 := (htp_bd P₁ t).1
      have h2 := (htp_bd P₂ t).1
      calc |sin t + ε * P₁.evalPlus m t + ε ^ 2 * P₂.evalPlus m t|
          ≤ |sin t + ε * P₁.evalPlus m t| + |ε ^ 2 * P₂.evalPlus m t| := abs_add_le _ _
        _ ≤ (|sin t| + |ε * P₁.evalPlus m t|) + |ε ^ 2 * P₂.evalPlus m t| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |sin t| + |ε| * |P₁.evalPlus m t| + ε ^ 2 * |P₂.evalPlus m t| := by
            rw [abs_mul, abs_mul, abs_sq]
        _ ≤ 1 + |ε| * boundCoeff P₁ + ε ^ 2 * boundCoeff P₂ :=
            add_le_add (add_le_add (abs_sin_le_one t)
              (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have hB_p : |ε * Q₁.evalPlus m t + ε ^ 2 * Q₂.evalPlus m t| ≤ M_B := by
      have h1 := (htp_bd Q₁ t).1
      have h2 := (htp_bd Q₂ t).1
      calc |ε * Q₁.evalPlus m t + ε ^ 2 * Q₂.evalPlus m t|
          ≤ |ε * Q₁.evalPlus m t| + |ε ^ 2 * Q₂.evalPlus m t| := abs_add_le _ _
        _ = |ε| * |Q₁.evalPlus m t| + ε ^ 2 * |Q₂.evalPlus m t| := by
            rw [abs_mul, abs_mul, abs_sq]
        _ ≤ |ε| * boundCoeff Q₁ + ε ^ 2 * boundCoeff Q₂ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have hA_m : |sin t + ε * P₁.evalMinus m t + ε ^ 2 * P₂.evalMinus m t| ≤ M_A := by
      have h1 := (htp_bd P₁ t).2
      have h2 := (htp_bd P₂ t).2
      calc |sin t + ε * P₁.evalMinus m t + ε ^ 2 * P₂.evalMinus m t|
          ≤ |sin t + ε * P₁.evalMinus m t| + |ε ^ 2 * P₂.evalMinus m t| := abs_add_le _ _
        _ ≤ (|sin t| + |ε * P₁.evalMinus m t|) + |ε ^ 2 * P₂.evalMinus m t| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |sin t| + |ε| * |P₁.evalMinus m t| + ε ^ 2 * |P₂.evalMinus m t| := by
            rw [abs_mul, abs_mul, abs_sq]
        _ ≤ 1 + |ε| * boundCoeff P₁ + ε ^ 2 * boundCoeff P₂ :=
            add_le_add (add_le_add (abs_sin_le_one t)
              (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have hB_m : |ε * Q₁.evalMinus m t + ε ^ 2 * Q₂.evalMinus m t| ≤ M_B := by
      have h1 := (htp_bd Q₁ t).2
      have h2 := (htp_bd Q₂ t).2
      calc |ε * Q₁.evalMinus m t + ε ^ 2 * Q₂.evalMinus m t|
          ≤ |ε * Q₁.evalMinus m t| + |ε ^ 2 * Q₂.evalMinus m t| := abs_add_le _ _
        _ = |ε| * |Q₁.evalMinus m t| + ε ^ 2 * |Q₂.evalMinus m t| := by
            rw [abs_mul, abs_mul, abs_sq]
        _ ≤ |ε| * boundCoeff Q₁ + ε ^ 2 * boundCoeff Q₂ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    constructor
    · rw [abelZonePlus_apply, abelZonePlus_apply,
        show ((sin t + ε * P₁.evalPlus m t + ε ^ 2 * P₂.evalPlus m t) * z₁ ^ p +
            (ε * Q₁.evalPlus m t + ε ^ 2 * Q₂.evalPlus m t) * z₁ ^ q) -
          ((sin t + ε * P₁.evalPlus m t + ε ^ 2 * P₂.evalPlus m t) * z₂ ^ p +
            (ε * Q₁.evalPlus m t + ε ^ 2 * Q₂.evalPlus m t) * z₂ ^ q) =
          (sin t + ε * P₁.evalPlus m t + ε ^ 2 * P₂.evalPlus m t) * (z₁ ^ p - z₂ ^ p) +
            (ε * Q₁.evalPlus m t + ε ^ 2 * Q₂.evalPlus m t) * (z₁ ^ q - z₂ ^ q) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc |sin t + ε * P₁.evalPlus m t + ε ^ 2 * P₂.evalPlus m t| * |z₁ ^ p - z₂ ^ p| +
            |ε * Q₁.evalPlus m t + ε ^ 2 * Q₂.evalPlus m t| * |z₁ ^ q - z₂ ^ q|
          ≤ M_A * (Lp * |z₁ - z₂|) + M_B * (Lq * |z₁ - z₂|) :=
            add_le_add (mul_le_mul hA_p hpz (abs_nonneg _) hM_A)
              (mul_le_mul hB_p hqz (abs_nonneg _) hM_B)
        _ = (M_A * Lp + M_B * Lq) * |z₁ - z₂| := by ring
        _ ≤ K * |z₁ - z₂| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    · rw [abelZoneMinus_apply, abelZoneMinus_apply,
        show ((sin t + ε * P₁.evalMinus m t + ε ^ 2 * P₂.evalMinus m t) * z₁ ^ p +
            (ε * Q₁.evalMinus m t + ε ^ 2 * Q₂.evalMinus m t) * z₁ ^ q) -
          ((sin t + ε * P₁.evalMinus m t + ε ^ 2 * P₂.evalMinus m t) * z₂ ^ p +
            (ε * Q₁.evalMinus m t + ε ^ 2 * Q₂.evalMinus m t) * z₂ ^ q) =
          (sin t + ε * P₁.evalMinus m t + ε ^ 2 * P₂.evalMinus m t) * (z₁ ^ p - z₂ ^ p) +
            (ε * Q₁.evalMinus m t + ε ^ 2 * Q₂.evalMinus m t) * (z₁ ^ q - z₂ ^ q) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc |sin t + ε * P₁.evalMinus m t + ε ^ 2 * P₂.evalMinus m t| * |z₁ ^ p - z₂ ^ p| +
            |ε * Q₁.evalMinus m t + ε ^ 2 * Q₂.evalMinus m t| * |z₁ ^ q - z₂ ^ q|
          ≤ M_A * (Lp * |z₁ - z₂|) + M_B * (Lq * |z₁ - z₂|) :=
            add_le_add (mul_le_mul hA_m hpz (abs_nonneg _) hM_A)
              (mul_le_mul hB_m hqz (abs_nonneg _) hM_B)
        _ = (M_A * Lp + M_B * Lq) * |z₁ - z₂| := by ring
        _ ≤ K * |z₁ - z₂| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  let η : ℝ := (r_strip / 2) * Real.exp (-K * (2 * π))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ r_strip / 2 := by
    have hre : Real.exp (-K * (2 * π)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    exact mul_le_of_le_one_right (by positivity) hre
  refine ⟨η, hη_pos, fun {z} hz_sol hz0 ↦ ?_⟩
  have hx_iff := ODE.isPiecewiseScalarODESolOn_iff.mp hx_sol
  have hz_iff := ODE.isPiecewiseScalarODESolOn_iff.mp hz_sol
  have hz_mem_I_pos : ∀ {t : ℝ}, t ∈ Icc 0 (2 * π) → |z t - x t| ≤ r_strip →
      σ * z t ∈ I_pos ∧ σ * x t ∈ I_pos := fun {t} ht hsub ↦ by
    have hx_mem : σ * x t ∈ Icc u_lo u_hi := ⟨hθmin_le ht, hθmax_ge ht⟩
    have hsdiff : |σ * z t - σ * x t| ≤ r_strip := by
      rw [← mul_sub, abs_mul, hσ_abs, one_mul]; exact hsub
    have hzx := abs_le.mp hsdiff
    dsimp only [r_strip] at hzx
    exact ⟨⟨by linarith [hx_mem.1, hzx.1], by linarith [hx_mem.2, hzx.2]⟩,
      ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩⟩
  have hS_empty : ∀ θ ∈ Icc 0 (2 * π), |z θ - x θ| < r_strip := by
    let S : Set ℝ := {θ ∈ Icc 0 (2 * π) | r_strip ≤ |z θ - x θ|}
    by_contra hnot
    push Not at hnot
    obtain ⟨θ_bad, hθbad_mem, hθbad_ge⟩ := hnot
    have hdiff_cont : ContinuousOn (fun θ ↦ |z θ - x θ|) (Icc 0 (2 * π)) :=
      (hz_iff.1.sub hx_iff.1).abs
    have hS_cl : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]
      intro u t hu ht
      have htI : t ∈ Icc 0 (2 * π) := isClosed_Icc.isSeqClosed (fun n ↦ (hu n).1) ht
      exact ⟨htI, ge_of_tendsto ((hdiff_cont.continuousWithinAt htI).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ht
          (Eventually.of_forall fun n ↦ (hu n).1)))
        (Eventually.of_forall fun n ↦ (hu n).2)⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    have hS_inf : sInf S ∈ S := hS_cl.csInf_mem ⟨θ_bad, hθbad_mem, hθbad_ge⟩ hS_bdd
    let θs : ℝ := sInf S
    have hθs_0 : 0 < θs := lt_of_le_of_ne hS_inf.1.1 fun h0 ↦ by
      have h0' := hS_inf.2
      change r_strip ≤ |z θs - x θs| at h0'
      rw [← h0] at h0'
      linarith [hz0, hη_le]
    have hbd_on : ∀ t ∈ Icc 0 θs, |z t - x t| ≤ r_strip := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · let u : ℕ → ℝ := fun n ↦ θs - θs / ((n : ℝ) + 2)
        have hu_mem : ∀ n : ℕ, u n ∈ Ioo 0 θs := fun n ↦ by
          have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
          have hd1 : θs / ((n : ℝ) + 2) ≤ θs / 2 :=
            div_le_div_of_nonneg_left hθs_0.le (by positivity) hn
          have hd0 : 0 < θs / ((n : ℝ) + 2) := by positivity
          exact ⟨by dsimp only [u]; linarith only [hθs_0, hd1],
            by dsimp only [u]; linarith only [hd0]⟩
        have hu_tend : Tendsto u atTop (𝓝[Icc 0 (2 * π)] θs) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n ↦
            ⟨(hu_mem n).1.le, (hu_mem n).2.le.trans hS_inf.1.2⟩⟩
          have hdiv : Tendsto (fun n : ℕ ↦ θs / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [u, sub_zero] using tendsto_const_nhds.sub hdiv
        have hfu : Tendsto (fun n : ℕ ↦ |z (u n) - x (u n)|) atTop (𝓝 |z θs - x θs|) :=
          (hdiff_cont.continuousWithinAt hS_inf.1).tendsto.comp hu_tend
        refine le_of_tendsto hfu (Eventually.of_forall fun n ↦ ?_)
        have hnotS : u n ∉ S := fun h ↦ absurd (csInf_le hS_bdd h) (not_le.mpr (hu_mem n).2)
        exact (not_le.mp fun h ↦ hnotS ⟨⟨(hu_mem n).1.le,
          (hu_mem n).2.le.trans hS_inf.1.2⟩, h⟩).le
      · have hnotS : t ∉ S := fun h ↦ absurd (csInf_le hS_bdd h) (not_le.mpr hlt)
        have ht_icc : t ∈ Icc 0 (2 * π) := ⟨ht.1, hlt.le.trans hS_inf.1.2⟩
        exact (not_le.mp fun h ↦ hnotS ⟨ht_icc, h⟩).le
    have hgron : |z θs - x θs| ≤ |z 0 - x 0| * Real.exp (K * θs) := by
      have hleft_le : ∀ {b : ℝ}, 0 ≤ b → b ≤ θ₁ → b ≤ θs →
          |z b - x b| ≤ |z 0 - x 0| * Real.exp (K * b) := fun {b} hb0 hb1 hbs ↦ by
        have hsub1 : Icc 0 b ⊆ Icc 0 θ₁ := Icc_subset_Icc_right hb1
        have hsub2 : Icc 0 b ⊆ Icc 0 (2 * π) := Icc_subset_Icc_right (hb1.trans hθ₁_le)
        have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
          (f := fun t ↦ z t - x t)
          (f' := fun t ↦ abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε t (z t) -
            abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε t (x t))
          (a := 0) (b := b) (t₀ := 0) (δ := |z 0 - x 0|) (K := K) (ε := 0)
          ⟨le_rfl, hb0⟩
          (fun t ht ↦ ((hz_iff.2.1 t (hsub1 ht)).sub (hx_iff.2.1 t (hsub1 ht))).mono hsub1)
          (by rw [Real.norm_eq_abs])
          (fun t ht ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
            have hm := hz_mem_I_pos (hsub2 ht) (hbd_on t ⟨ht.1, ht.2.trans hbs⟩)
            exact (hlip_field t (z t) (x t) hm.1 hm.2).1)
          b ⟨hb0, le_rfl⟩
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hb0, gronwallBound_ε0] at hgr
        exact hgr
      rcases le_or_gt θs θ₁ with hle | hgt
      · exact hleft_le hθs_0.le hle le_rfl
      · have h1 := hleft_le hθ₁.le le_rfl hgt.le
        have hsub1 : Icc θ₁ θs ⊆ Icc θ₁ (2 * π) := Icc_subset_Icc_right hS_inf.1.2
        have hsub2 : Icc θ₁ θs ⊆ Icc 0 (2 * π) := Icc_subset_Icc hθ₁.le hS_inf.1.2
        have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
          (f := fun t ↦ z t - x t)
          (f' := fun t ↦ abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε t (z t) -
            abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε t (x t))
          (a := θ₁) (b := θs) (t₀ := θ₁) (δ := |z θ₁ - x θ₁|) (K := K) (ε := 0)
          ⟨le_rfl, hgt.le⟩
          (fun t ht ↦ ((hz_iff.2.2 t (hsub1 ht)).sub (hx_iff.2.2 t (hsub1 ht))).mono hsub1)
          (by rw [Real.norm_eq_abs])
          (fun t ht ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
            have hm := hz_mem_I_pos (hsub2 ht) (hbd_on t ⟨hθ₁.le.trans ht.1, ht.2⟩)
            exact (hlip_field t (z t) (x t) hm.1 hm.2).2)
          θs ⟨hgt.le, le_rfl⟩
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hgt), gronwallBound_ε0] at hgr
        calc |z θs - x θs|
            ≤ |z θ₁ - x θ₁| * Real.exp (K * (θs - θ₁)) := hgr
          _ ≤ (|z 0 - x 0| * Real.exp (K * θ₁)) * Real.exp (K * (θs - θ₁)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = |z 0 - x 0| * (Real.exp (K * θ₁) * Real.exp (K * (θs - θ₁))) := by ring
          _ = |z 0 - x 0| * Real.exp (K * θs) := by
              rw [← Real.exp_add, show K * θ₁ + K * (θs - θ₁) = K * θs by ring]
    have hlt_exp : Real.exp (K * θs) ≤ Real.exp (K * (2 * π)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS_inf.1.2 hK0)
    have hprod : |z 0 - x 0| * Real.exp (K * θs) ≤ η * Real.exp (K * (2 * π)) :=
      mul_le_mul hz0.le hlt_exp (Real.exp_pos _).le hη_pos.le
    have heq_r : η * Real.exp (K * (2 * π)) = r_strip / 2 := by
      dsimp only [η]
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hbad := hS_inf.2
    change r_strip ≤ |z θs - x θs| at hbad
    linarith [hgron.trans (hprod.trans_eq heq_r)]
  intro θ hθ
  have hm := hz_mem_I_pos hθ (hS_empty θ hθ).le
  have h1 := hm.1.1
  linarith

private lemma lift_reduced_cycles_to_abel {p q : ℤ} (hp1 : p ≠ 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) (m : ℕ)
    (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) {k : ℕ} {ρ₀ : Fin k → ℝ}
    (hρ₀_mem : ∀ i, ρ₀ i ∈ reducedComponentOfBranch p σ)
    {δ₀ r : ℝ} (hδ₀ : 0 < δ₀) (_hr : 0 < r) {g : Fin k → ℝ → ℝ}
    (hdisj : Pairwise (fun i j ↦ Disjoint (ball (ρ₀ i) r) (ball (ρ₀ j) r)))
    (hg0c : ∀ i, g i 0 = ρ₀ i ∧ ContinuousAt (g i) 0)
    (hres : ∀ ε ∈ Ioo (-δ₀) δ₀, ε ≠ 0 → ∀ i, g i ε ∈ ball (ρ₀ i) r ∧
      ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
        (fun t z ↦ sin t +
          ε * reducedPert1Plus m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) t z +
          ε ^ 2 * reducedPert2Plus m P₂ (Q₂.scale (branchScale p q σ)) (alpha p q) t z)
        (fun t z ↦ sin t +
          ε * reducedPert1Minus m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) t z +
          ε ^ 2 * reducedPert2Minus m P₂ (Q₂.scale (branchScale p q σ)) (alpha p q) t z)
        (g i ε) ∧
      ∃ y : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
        (fun t z ↦ sin t +
          ε * reducedPert1Plus m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) t z +
          ε ^ 2 * reducedPert2Plus m P₂ (Q₂.scale (branchScale p q σ)) (alpha p q) t z)
        (fun t z ↦ sin t +
          ε * reducedPert1Minus m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) t z +
          ε ^ 2 * reducedPert2Minus m P₂ (Q₂.scale (branchScale p q σ)) (alpha p q) t z)
        y ∧ y 0 = g i ε ∧ ∀ t ∈ Icc 0 (2 * π), y t ∈ reducedSignOfBranch p σ) :
    ∃ (δ : ℝ) (x₀ : Fin k → ℝ → ℝ), 0 < δ ∧
      (∀ i, x₀ i 0 = reducedToAbel p σ (ρ₀ i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
        0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
          ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
            x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  classical
  let Qtilde₁ := Q₁.scale (branchScale p q σ)
  let Qtilde₂ := Q₂.scale (branchScale p q σ)
  have hC_open : IsOpen (reducedComponentOfBranch p σ) := by
    rw [reducedComponentOfBranch_def]
    split_ifs
    · rw [reducedPosComponent_def]; exact isOpen_Ioi
    · rw [reducedNegComponent_def]; exact isOpen_Iio
  have hS_open : IsOpen (reducedSignOfBranch p σ) := isOpen_reducedSignOfBranch p σ
  have hδ_shrink : ∀ i : Fin k, ∃ δ₁ > 0,
      ∀ ε ∈ Ioo (-δ₁) δ₁, g i ε ∈ reducedComponentOfBranch p σ := fun i ↦ by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), g i ε ∈ reducedComponentOfBranch p σ :=
      (hg0c i).2.preimage_mem_nhds (by rw [(hg0c i).1]; exact hC_open.mem_nhds (hρ₀_mem i))
    obtain ⟨δ₁, hδ₁, hmem⟩ := Metric.mem_nhds_iff.mp hev
    exact ⟨δ₁, hδ₁, fun ε hε ↦ hmem (by simpa [Real.dist_eq, abs_lt] using hε)⟩
  let δ : ℝ := match k with
    | 0 => δ₀
    | _ + 1 => min δ₀ (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (hδ_shrink i).choose)
  have hδ : 0 < δ := by
    cases k with
    | zero => exact hδ₀
    | succ k' =>
      refine lt_min hδ₀ ((Finset.lt_inf'_iff _).mpr fun i _ ↦ (hδ_shrink i).choose_spec.1)
  have hδ_le : δ ≤ δ₀ := by
    cases k with
    | zero => exact le_rfl
    | succ k' => exact min_le_left _ _
  have hg_mem_C : ∀ i, ∀ ε ∈ Ioo (-δ) δ, g i ε ∈ reducedComponentOfBranch p σ := fun i ε hε ↦ by
    cases k with
    | zero => exact i.elim0
    | succ k' =>
      have hle : δ ≤ (hδ_shrink i).choose :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      exact (hδ_shrink i).choose_spec.2 ε ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hε_sub : Ioo (-δ) δ ⊆ Ioo (-δ₀) δ₀ := fun ε hε ↦
    ⟨by linarith [hε.1, hδ_le], by linarith [hε.2, hδ_le]⟩
  let x₀ : Fin k → ℝ → ℝ := fun i ε ↦ reducedToAbel p σ (g i ε)
  refine ⟨δ, x₀, hδ, fun i ↦ ?_, fun ε hε hε0 ↦ ?_⟩
  · have hρ_br : ρ₀ i ∈ reducedSignOfBranch p σ :=
      reducedComponentOfBranch_subset_sign p σ (hρ₀_mem i)
    have hx_s : 0 < σ * reducedToAbel p σ (ρ₀ i) := reducedToAbel_sign hσ hρ_br hp1
    have hx_ann : reducedToAbel p σ (ρ₀ i) ∈ abelAnnulus p :=
      (abelToReduced_mem_branch_iff hp1 hσ hx_s).mpr (by
        rw [abelToReduced_rightInverse hp1 hσ hρ_br]; exact hρ₀_mem i)
    have hcont : ContinuousAt (reducedToAbel p σ) (ρ₀ i) :=
      (continuousOn_reducedToAbel_branch hp1 hσ).continuousAt (hS_open.mem_nhds hρ_br)
    exact ⟨by simp [x₀, (hg0c i).1], by simpa [x₀, (hg0c i).1] using hx_ann,
      by simpa [x₀, (hg0c i).1] using hx_s, hcont.comp_of_eq (hg0c i).2 (hg0c i).1⟩
  · have hx_orb : ∀ {w : ℝ → ℝ},
        ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
          (fun t z ↦ sin t + ε * reducedPert1Plus m P₁ Qtilde₁ (alpha p q) t z +
            ε ^ 2 * reducedPert2Plus m P₂ Qtilde₂ (alpha p q) t z)
          (fun t z ↦ sin t + ε * reducedPert1Minus m P₁ Qtilde₁ (alpha p q) t z +
            ε ^ 2 * reducedPert2Minus m P₂ Qtilde₂ (alpha p q) t z) w →
        (∀ θ ∈ Icc 0 (2 * π), w θ ∈ reducedSignOfBranch p σ) →
        ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
          (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε) (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε)
          (fun θ ↦ reducedToAbel p σ (w θ)) := by
      intro w hw_orb hw_mem
      rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff] at hw_orb
      have hws : ∀ θ ∈ Icc 0 (2 * π), 0 < σ * reducedToAbel p σ (w θ) :=
        fun θ hθ ↦ reducedToAbel_sign hσ (hw_mem θ hθ) hp1
      have hcont_x : ContinuousOn (fun θ ↦ reducedToAbel p σ (w θ)) (Icc 0 (2 * π)) :=
        (continuousOn_reducedToAbel_branch hp1 hσ).comp hw_orb.1.1 (fun θ hθ ↦ hw_mem θ hθ)
      have hred_p : ODE.IsNonautODESolOn (reducedZonePlus m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ε)
          (fun θ ↦ abelToReduced p (reducedToAbel p σ (w θ))) (Icc 0 θ₁) := fun θ hθ ↦ by
        have hθ' : θ ∈ Icc 0 (2 * π) := ⟨hθ.1, hθ.2.trans hθ₁.2⟩
        have hsub : Icc 0 θ₁ ⊆ Icc 0 (2 * π) := Icc_subset_Icc_right hθ₁.2
        have hd := (hw_orb.1.2.1 θ hθ).congr
          (fun t ht ↦ abelToReduced_rightInverse hp1 hσ (hw_mem t (hsub ht)))
          (abelToReduced_rightInverse hp1 hσ (hw_mem θ hθ'))
        refine hd.congr_deriv ?_
        dsimp only
        rw [reducedZonePlus_apply, abelToReduced_rightInverse hp1 hσ (hw_mem θ hθ')]
      have hred_m : ODE.IsNonautODESolOn (reducedZoneMinus m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ε)
          (fun θ ↦ abelToReduced p (reducedToAbel p σ (w θ))) (Icc θ₁ (2 * π)) := fun θ hθ ↦ by
        have hθ' : θ ∈ Icc 0 (2 * π) := ⟨hθ₁.1.le.trans hθ.1, hθ.2⟩
        have hsub : Icc θ₁ (2 * π) ⊆ Icc 0 (2 * π) := Icc_subset_Icc_left hθ₁.1.le
        have hd := (hw_orb.1.2.2 θ hθ).congr
          (fun t ht ↦ abelToReduced_rightInverse hp1 hσ (hw_mem t (hsub ht)))
          (abelToReduced_rightInverse hp1 hσ (hw_mem θ hθ'))
        refine hd.congr_deriv ?_
        dsimp only
        rw [reducedZoneMinus_apply, abelToReduced_rightInverse hp1 hσ (hw_mem θ hθ')]
      have hxp := (isNonautODESolOn_abel_iff_reduced (p := p) (q := q) hp1 hσ
        (fun θ hθ ↦ hws θ ⟨hθ.1, hθ.2.trans hθ₁.2⟩)).mpr hred_p
      have hxm := (isNonautODESolOn_abel_minus_iff_reduced (p := p) (q := q) hp1 hσ
        (fun θ hθ ↦ hws θ ⟨hθ₁.1.le.trans hθ.1, hθ.2⟩)).mpr hred_m
      rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff]
      exact ⟨⟨hcont_x, hxp, hxm⟩, by rw [hw_orb.2]⟩
    have hpair : Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) := fun i j hij heq ↦ by
      have gi_br := reducedComponentOfBranch_subset_sign p σ (hg_mem_C i ε hε)
      have gj_br := reducedComponentOfBranch_subset_sign p σ (hg_mem_C j ε hε)
      have hgeq : g i ε = g j ε := by
        have ha := congrArg (abelToReduced p) heq
        dsimp only [x₀] at ha
        rwa [abelToReduced_rightInverse hp1 hσ gi_br, abelToReduced_rightInverse hp1 hσ gj_br] at ha
      have h1 := (hres ε (hε_sub hε) hε0 i).1
      have h2 := (hres ε (hε_sub hε) hε0 j).1
      exact Set.disjoint_left.mp (hdisj hij) h1 (hgeq ▸ h2)
    refine ⟨hpair, fun i ↦ ?_⟩
    obtain ⟨_, hiso_y, y, hy_orb, hy0, hy_mem⟩ := hres ε (hε_sub hε) hε0 i
    have gi_br : g i ε ∈ reducedSignOfBranch p σ :=
      reducedComponentOfBranch_subset_sign p σ (hg_mem_C i ε hε)
    have hxi_s : 0 < σ * x₀ i ε := reducedToAbel_sign hσ gi_br hp1
    have hxi_ann : x₀ i ε ∈ abelAnnulus p :=
      (abelToReduced_mem_branch_iff hp1 hσ hxi_s).mpr (by
        dsimp only [x₀]; rw [abelToReduced_rightInverse hp1 hσ gi_br]; exact hg_mem_C i ε hε)
    have hx_orb' := hx_orb hy_orb hy_mem
    have hx_pos' : ∀ θ ∈ Icc 0 (2 * π), 0 < σ * reducedToAbel p σ (y θ) :=
      fun θ hθ ↦ reducedToAbel_sign hσ (hy_mem θ hθ) hp1
    refine ⟨hxi_ann, hxi_s, ?_, fun θ ↦ reducedToAbel p σ (y θ), hx_orb',
      congrArg (reducedToAbel p σ) hy0, hx_pos'⟩
    rw [ODE.isPiecewiseIsolatedLimitCycle_iff]
    refine ⟨⟨_, hx_orb', congrArg (reducedToAbel p σ) hy0⟩, ?_⟩
    rw [ODE.isPiecewiseIsolatedLimitCycle_iff] at hiso_y
    obtain ⟨r_y, hr_y, hiso_uniq⟩ := hiso_y.2
    obtain ⟨δ_x, hδ_x, hball_y⟩ := Metric.continuousAt_iff.mp
      (continuousAt_abelToReduced_of_ne_zero (p := p) (x₀ := x₀ i ε)
        (fun hx0 ↦ by simp [hx0] at hxi_s)) r_y hr_y
    obtain ⟨η_strip, hη_strip, hstrip⟩ := abel_sign_preserved_near_orbit hθ₁.1 hθ₁.2 hσ m
      P₁ P₂ Q₁ Q₂ ε (ODE.isPiecewisePeriodicClosedOrbit_iff.mp hx_orb').1 hx_pos'
    let η : ℝ := min δ_x η_strip
    refine ⟨η, lt_min hδ_x hη_strip, fun x_init hx_init ⟨z, hz_orb, hz0⟩ ↦ ?_⟩
    rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff] at hz_orb
    have hz_abs0 : |z 0 - reducedToAbel p σ (y 0)| < η_strip := by
      rw [hz0, hy0]
      have h1 : |x_init - x₀ i ε| < η :=
        abs_lt.mpr ⟨by linarith [hx_init.1], by linarith [hx_init.2]⟩
      exact lt_of_lt_of_le h1 (min_le_right _ _)
    have hz_pos : ∀ θ ∈ Icc 0 (2 * π), 0 < σ * z θ :=
      hstrip (ODE.isPiecewiseScalarODESolOn_iff.mpr hz_orb.1) hz_abs0
    let w : ℝ → ℝ := fun θ ↦ abelToReduced p (z θ)
    have hw_cont : ContinuousOn w (Icc 0 (2 * π)) :=
      (continuousOn_abelToReduced_of_ne_zero (S := {u : ℝ | 0 < σ * u}) fun u hu h0 ↦ by
        simp [h0] at hu).comp hz_orb.1.1 fun θ hθ ↦ hz_pos θ hθ
    have hw_p : ODE.IsNonautODESolOn
        (fun t z ↦ sin t + ε * reducedPert1Plus m P₁ Qtilde₁ (alpha p q) t z +
          ε ^ 2 * reducedPert2Plus m P₂ Qtilde₂ (alpha p q) t z) w (Icc 0 θ₁) := by
      have hp := (isNonautODESolOn_abel_iff_reduced (p := p) (q := q) hp1 hσ
        (fun θ hθ ↦ hz_pos θ ⟨hθ.1, hθ.2.trans hθ₁.2⟩)).mp hz_orb.1.2.1
      exact fun t ht ↦ (hp t ht).congr_deriv (by rw [reducedZonePlus_apply])
    have hw_m : ODE.IsNonautODESolOn
        (fun t z ↦ sin t + ε * reducedPert1Minus m P₁ Qtilde₁ (alpha p q) t z +
          ε ^ 2 * reducedPert2Minus m P₂ Qtilde₂ (alpha p q) t z) w (Icc θ₁ (2 * π)) := by
      have hm := (isNonautODESolOn_abel_minus_iff_reduced (p := p) (q := q) hp1 hσ
        (fun θ hθ ↦ hz_pos θ ⟨hθ₁.1.le.trans hθ.1, hθ.2⟩)).mp hz_orb.1.2.2
      exact fun t ht ↦ (hm t ht).congr_deriv (by rw [reducedZoneMinus_apply])
    have hw_orb : ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
        (fun t z ↦ sin t + ε * reducedPert1Plus m P₁ Qtilde₁ (alpha p q) t z +
          ε ^ 2 * reducedPert2Plus m P₂ Qtilde₂ (alpha p q) t z)
        (fun t z ↦ sin t + ε * reducedPert1Minus m P₁ Qtilde₁ (alpha p q) t z +
          ε ^ 2 * reducedPert2Minus m P₂ Qtilde₂ (alpha p q) t z) w := by
      rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff]
      exact ⟨⟨hw_cont, hw_p, hw_m⟩, by dsimp only [w]; rw [hz_orb.2]⟩
    have hw0_oo : w 0 ∈ Ioo (g i ε - r_y) (g i ε + r_y) := by
      have hdist : dist x_init (x₀ i ε) < δ_x := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx_init.1, min_le_left δ_x η_strip],
          by linarith [hx_init.2, min_le_left δ_x η_strip]⟩
      have hdy := hball_y hdist
      rw [abelToReduced_rightInverse hp1 hσ gi_br, Real.dist_eq, abs_lt, ← hz0] at hdy
      exact ⟨by linarith [hdy.1], by linarith [hdy.2]⟩
    have hw0_eq : w 0 = g i ε := hiso_uniq (w 0) hw0_oo ⟨w, hw_orb, rfl⟩
    calc x_init = z 0 := hz0.symm
      _ = reducedToAbel p σ (w 0) :=
          (reducedToAbel_leftInverse hp1 hσ (hz0 ▸ hz_pos 0 ⟨le_rfl, hθ₁.1.le.trans hθ₁.2⟩)).symm
      _ = x₀ i ε := by rw [hw0_eq]

/-- **First-order limit-cycle lifting theorem**: `k` distinct simple zeros `ρ₀ : Fin k → ℝ` of
`abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q)` inside `reducedComponentOfBranch p σ`
bifurcate into `k` pairwise distinct continuous branches of isolated two-zone periodic limit
cycles of `(equa1)` for all sufficiently small `ε ≠ 0`. -/
theorem abel_limit_cycles_of_simple_M1_zeros {p q : ℤ} (hp1 : p ≠ 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) (m : ℕ)
    (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) {k : ℕ} {ρ₀ : Fin k → ℝ}
    (hρ₀_inj : Function.Injective ρ₀) (hρ₀_mem : ∀ i, ρ₀ i ∈ reducedComponentOfBranch p σ)
    (hM1_zero : ∀ i,
      abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) (ρ₀ i) = 0)
    (hM1_deriv : ∀ i,
      deriv (abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q)) (ρ₀ i) ≠ 0) :
    ∃ (δ : ℝ) (x₀ : Fin k → ℝ → ℝ), 0 < δ ∧
      (∀ i, x₀ i 0 = reducedToAbel p σ (ρ₀ i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
        0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
          ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
            x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  let Ω := reducedSignOfBranch p σ
  have hΩ_open : IsOpen Ω := isOpen_reducedSignOfBranch p σ
  have hΩ_ne : ∀ y ∈ Ω, y ≠ 0 := fun y hy ↦ sign_ne_zero_of_mem_signOfBranch hy
  let Qtilde₁ := Q₁.scale (branchScale p q σ)
  let Qtilde₂ := Q₂.scale (branchScale p q σ)
  obtain ⟨hF1P_sm, hF1P_cont, _, _⟩ :=
    reducedPert1_regularity m P₁ Qtilde₁ (alpha p q) hΩ_ne 0 θ₁
  obtain ⟨_, _, hF1M_sm, hF1M_cont⟩ :=
    reducedPert1_regularity m P₁ Qtilde₁ (alpha p q) hΩ_ne θ₁ (2 * π)
  obtain ⟨hF2P_sm, hF2P_cont, _, _⟩ :=
    reducedPert2_regularity m P₂ Qtilde₂ (alpha p q) hΩ_ne 0 θ₁
  obtain ⟨_, _, hF2M_sm, hF2M_cont⟩ :=
    reducedPert2_regularity m P₂ Qtilde₂ (alpha p q) hΩ_ne θ₁ (2 * π)
  have hM1_eq : ODE.piecewiseMelnikovM1 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ (alpha p q))
      (reducedPert1Minus m P₁ Qtilde₁ (alpha p q)) unperturbedOrbit =
      abelM1 θ₁ m P₁ Qtilde₁ (alpha p q) :=
    funext fun ρ ↦ (abelM1_apply θ₁ m P₁ Qtilde₁ (alpha p q) ρ).symm
  obtain ⟨δ₀, r, g, hδ₀, -, hr, hdisj, hg0c, hres⟩ :=
    ODE.exists_piecewise_limit_cycles_of_simple_melnikov_zeros
      hθ₁.1 hθ₁.2 one_pos hΩ_open continuous_sin.continuousOn
      hF1P_sm hF1P_cont hF1M_sm hF1M_cont hF2P_sm hF2P_cont hF2M_sm hF2M_cont
      unperturbedOrbit_zero
      (fun ρ t _ ↦ (hasDerivAt_unperturbedOrbit ρ t).hasDerivWithinAt)
      hρ₀_inj
      (fun i θ _ ↦ unperturbedOrbit_mem_signOfBranch (hρ₀_mem i) θ)
      (fun i ↦ unperturbedOrbit_two_pi (ρ₀ i))
      (fun i ↦ by rw [hM1_eq]; exact hM1_zero i)
      (fun i ↦ by rw [hM1_eq]; exact hM1_deriv i)
  exact lift_reduced_cycles_to_abel hp1 hσ hθ₁ m P₁ P₂ Q₁ Q₂ hρ₀_mem hδ₀ hr hdisj hg0c hres

/-- **Second-order limit-cycle lifting theorem**: when `abelM1` vanishes identically on
`reducedComponentOfBranch p σ`, `k` distinct simple zeros `ρ₀ : Fin k → ℝ` of `abelM2` inside
that component bifurcate into `k` pairwise distinct continuous branches of isolated two-zone
periodic limit cycles of `(equa1)` for all sufficiently small `ε ≠ 0`. -/
theorem abel_limit_cycles_of_simple_M2_zeros {p q : ℤ} (hp1 : p ≠ 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) (m : ℕ)
    (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) {k : ℕ} {ρ₀ : Fin k → ℝ}
    (hρ₀_inj : Function.Injective ρ₀) (hρ₀_mem : ∀ i, ρ₀ i ∈ reducedComponentOfBranch p σ)
    (hM1_van : ∀ ρ ∈ reducedComponentOfBranch p σ,
      abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ = 0)
    (hM2_zero : ∀ i,
      abelM2 θ₁ m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
        (alpha p q) (ρ₀ i) = 0)
    (hM2_deriv : ∀ i,
      deriv (abelM2 θ₁ m P₁ P₂ (Q₁.scale (branchScale p q σ)) (Q₂.scale (branchScale p q σ))
        (alpha p q)) (ρ₀ i) ≠ 0) :
    ∃ (δ : ℝ) (x₀ : Fin k → ℝ → ℝ), 0 < δ ∧
      (∀ i, x₀ i 0 = reducedToAbel p σ (ρ₀ i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
        0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
        Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
        ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
          ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
            (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
            (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
            x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  classical
  let Ω := reducedSignOfBranch p σ
  have hΩ_open : IsOpen Ω := isOpen_reducedSignOfBranch p σ
  have hΩ_ne : ∀ y ∈ Ω, y ≠ 0 := fun y hy ↦ sign_ne_zero_of_mem_signOfBranch hy
  let Qtilde₁ := Q₁.scale (branchScale p q σ)
  let Qtilde₂ := Q₂.scale (branchScale p q σ)
  obtain ⟨hF1P_sm, hF1P_cont, _, _⟩ :=
    reducedPert1_regularity m P₁ Qtilde₁ (alpha p q) hΩ_ne 0 θ₁
  obtain ⟨_, _, hF1M_sm, hF1M_cont⟩ :=
    reducedPert1_regularity m P₁ Qtilde₁ (alpha p q) hΩ_ne θ₁ (2 * π)
  obtain ⟨hF2P_sm, hF2P_cont, _, _⟩ :=
    reducedPert2_regularity m P₂ Qtilde₂ (alpha p q) hΩ_ne 0 θ₁
  obtain ⟨_, _, hF2M_sm, hF2M_cont⟩ :=
    reducedPert2_regularity m P₂ Qtilde₂ (alpha p q) hΩ_ne θ₁ (2 * π)
  have hC_open : IsOpen (reducedComponentOfBranch p σ) := by
    rw [reducedComponentOfBranch_def]
    split_ifs
    · rw [reducedPosComponent_def]; exact isOpen_Ioi
    · rw [reducedNegComponent_def]; exact isOpen_Iio
  have hM1_eq : ODE.piecewiseMelnikovM1 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ (alpha p q))
      (reducedPert1Minus m P₁ Qtilde₁ (alpha p q)) unperturbedOrbit =
      abelM1 θ₁ m P₁ Qtilde₁ (alpha p q) :=
    funext fun ρ ↦ (abelM1_apply θ₁ m P₁ Qtilde₁ (alpha p q) ρ).symm
  have hM2_eq : ODE.piecewiseMelnikovM2 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ (alpha p q))
      (reducedPert1Minus m P₁ Qtilde₁ (alpha p q)) (reducedPert2Plus m P₂ Qtilde₂ (alpha p q))
      (reducedPert2Minus m P₂ Qtilde₂ (alpha p q)) unperturbedOrbit =
      abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) :=
    funext fun ρ ↦ (abelM2_apply θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ).symm
  have hM1_nbhd : ∃ r₀ > 0, ∀ i : Fin k, ∀ ρ ∈ ball (ρ₀ i) r₀,
      ODE.piecewiseMelnikovM1 θ₁ (2 * π) (reducedPert1Plus m P₁ Qtilde₁ (alpha p q))
        (reducedPert1Minus m P₁ Qtilde₁ (alpha p q)) unperturbedOrbit ρ = 0 := by
    cases k with
    | zero => exact ⟨1, one_pos, fun i ↦ i.elim0⟩
    | succ k' =>
      have hr_i : ∀ i : Fin (k' + 1), ∃ r₁ > 0, ball (ρ₀ i) r₁ ⊆ reducedComponentOfBranch p σ :=
        fun i ↦ Metric.isOpen_iff.mp hC_open (ρ₀ i) (hρ₀_mem i)
      let r₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (hr_i i).choose
      have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ (hr_i i).choose_spec.1
      refine ⟨r₀, hr₀, fun i ρ hρ ↦ ?_⟩
      have hle : r₀ ≤ (hr_i i).choose := Finset.inf'_le _ (Finset.mem_univ i)
      rw [hM1_eq]
      exact hM1_van ρ ((hr_i i).choose_spec.2 (ball_subset_ball hle hρ))
  obtain ⟨δ₀, r, g, hδ₀, -, hr, hdisj, hg0c, hres⟩ :=
    ODE.exists_piecewise_limit_cycles_of_simple_M2_zeros
      hθ₁.1 hθ₁.2 one_pos hΩ_open continuous_sin.continuousOn
      hF1P_sm hF1P_cont hF1M_sm hF1M_cont hF2P_sm hF2P_cont hF2M_sm hF2M_cont
      unperturbedOrbit_zero
      (fun ρ t _ ↦ (hasDerivAt_unperturbedOrbit ρ t).hasDerivWithinAt)
      hρ₀_inj
      (fun i θ _ ↦ unperturbedOrbit_mem_signOfBranch (hρ₀_mem i) θ)
      (fun i ↦ unperturbedOrbit_two_pi (ρ₀ i))
      hM1_nbhd
      (fun i ↦ by rw [hM2_eq]; exact hM2_zero i)
      (fun i ↦ by rw [hM2_eq]; exact hM2_deriv i)
  exact lift_reduced_cycles_to_abel hp1 hσ hθ₁ m P₁ P₂ Q₁ Q₂ hρ₀_mem hδ₀ hr hdisj hg0c hres

end LimitCycleBridge

end Papers.arxiv_2603_25149

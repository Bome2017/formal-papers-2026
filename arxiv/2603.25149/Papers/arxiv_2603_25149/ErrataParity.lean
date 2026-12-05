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

public import Papers.arxiv_2603_25149.ChebyshevFamilies
public import Papers.arxiv_2603_25149.MelnikovFirst
public import PaperLib.Analysis.ODE.PiecewiseBifurcation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Doubling Erratum Counterexample and Sharp Repair (`arXiv:2603.25149`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
parity-doubling counterexample for odd `p` and even `q` (`(p, q) = (3, 2)`) and the sharp
parity-doubling repair theorem for all odd `p ≠ 1` inside `namespace Papers.arxiv_2603_25149`.

## Main declarations

* `errata_parity_doubling_counterexample`: for `(p, q) = (3, 2)` with `m = 1`, `θ₁ = 2π`, `Q₁ = 1`,
  and `P₁ = √2 · C₀^{[0,π]}(-3, 1/2) / π`, the negative branch (`σ = -1`) has a unique simple
  zero `ρ = -3 ∈ Iio (-2)` bifurcating to an isolated negative periodic limit cycle of `(equa1)`,
  whereas on the positive branch (`σ = 1`), `π < M₁⁺(ρ)` on all of `Iio (-2)` and no periodic
  orbit exists on any compact `[a, b] ⊆ (0, abelThreshold 3)` for small `ε ≠ 0`.
* `errata_parity_doubling_repair`: sharp conditions under which parity doubling holds for odd
  `p ≠ 1`: either `Even (q - p)` (in particular `Odd q`), or `Odd (q - p)` with vanishing mean
  drift (`zoneMeanDrift θ₁ m P₁ = 0` at order 1, and additionally `IsQtildeOddShift m θ₁ Qtilde₁⁺`
  with `zoneMeanDrift θ₁ m P₂ = 0` at order 2).

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  lines 319–321 (`Theorem \ref{Theorem1-3}`) and `\label{equa2}`.

## Formalization Notes

When `p` is odd and `q` is even (`Odd (q - p)`), `branchScale p q (-1) = -branchScale p q 1`
negates `Qtilde₁, Qtilde₂` without negating the `Pᵢ` mean-drift terms `pᵢ₀`, so non-zero limit
cycles need not double across the two branches `x > 0` and `x < 0` unless `pᵢ₀ = 0`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2603_25149

section ParityDoublingErratum

private lemma abs_clamp_sub_clamp (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hx | hx <;> rcases le_total b y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · simp [min_eq_right hx, min_eq_right hy]
  rcases le_total a (min b x) with hx | hx <;> rcases le_total a (min b y) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]; exact hmin
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hx)]
    exact le_trans (by linarith [(abs_le.mp hmin).2, le_abs_self (min b x - min b y)]) hmin
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith)]
    have := (le_abs_self (min b y - min b x)).trans (abs_sub_comm (min b x) (min b y) ▸ hmin)
    linarith
  · rw [max_eq_left hx, max_eq_left hy]; simp

private lemma sign_preserved_of_abel32 {c₁ c₂ : ℝ} {x : ℝ → ℝ}
    (hcont : ContinuousOn x (Icc 0 (2 * π)))
    (hsol : ODE.IsNonautODESolOn (fun θ z ↦ (sin θ + c₁) * z ^ 3 + c₂ * z ^ 2) x
      (Icc 0 (2 * π))) (hx0 : x 0 ≠ 0) :
    (0 < x 0 → ∀ θ ∈ Icc 0 (2 * π), 0 < x θ) ∧
      (x 0 < 0 → ∀ θ ∈ Icc 0 (2 * π), x θ < 0) := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let R : ℝ := max 1 R₀
  have hR1 : 1 ≤ R := le_max_left 1 R₀
  have hR_le : -R ≤ R := by linarith
  have hx_mem : ∀ θ ∈ Icc 0 (2 * π), x θ ∈ Icc (-R) R := fun θ hθ ↦
    abs_le.mp ((hR₀ θ hθ).trans (le_max_right 1 R₀))
  let clamp : ℝ → ℝ := fun z ↦ max (-R) (min R z)
  have hclamp_mem : ∀ z : ℝ, clamp z ∈ Icc (-R) R := fun z ↦
    ⟨le_max_left _ _, max_le hR_le (min_le_left _ _)⟩
  have hclamp_eq : ∀ z ∈ Icc (-R) R, clamp z = z := fun z hz ↦ by
    dsimp only [clamp]
    rw [min_eq_right hz.2, max_eq_right hz.1]
  let F : ℝ → ℝ → ℝ := fun θ z ↦ (sin θ + c₁) * (clamp z) ^ 3 + c₂ * (clamp z) ^ 2
  let K : ℝ := (1 + |c₁|) * (3 * R ^ 2) + |c₂| * (2 * R)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 (2 * π) ×ˢ univ) := by
    have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    exact ((continuous_sin.comp continuous_fst).add continuous_const |>.mul
      ((hc.comp continuous_snd).pow 3) |>.add
      (continuous_const.mul ((hc.comp continuous_snd).pow 2))).continuousOn
  have hF_lip : ∀ θ ∈ Icc 0 (2 * π), ∀ z₁ z₂ : ℝ, ‖F θ z₁ - F θ z₂‖ ≤ K * ‖z₁ - z₂‖ := by
    intro θ _ z₁ z₂
    let u₁ : ℝ := clamp z₁
    let u₂ : ℝ := clamp z₂
    have hu₁_abs : |u₁| ≤ R := abs_le.mpr (hclamp_mem z₁)
    have hu₂_abs : |u₂| ≤ R := abs_le.mpr (hclamp_mem z₂)
    have hud : |u₁ - u₂| ≤ |z₁ - z₂| := abs_clamp_sub_clamp (-R) R z₁ z₂
    have hcube : |u₁ ^ 3 - u₂ ^ 3| ≤ 3 * R ^ 2 * |z₁ - z₂| := by
      rw [show u₁ ^ 3 - u₂ ^ 3 = (u₁ - u₂) * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) by ring, abs_mul]
      have hbd : |u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2| ≤ 3 * R ^ 2 := by
        have h1 : |u₁ ^ 2| ≤ R ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg u₁]
        have h2 : |u₁ * u₂| ≤ R ^ 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg u₁, abs_nonneg u₂]
        have h3 : |u₂ ^ 2| ≤ R ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg u₂]
        have htri := (abs_add_le (u₁ ^ 2 + u₁ * u₂) (u₂ ^ 2)).trans
          (add_le_add (abs_add_le (u₁ ^ 2) (u₁ * u₂)) le_rfl)
        linarith
      calc |u₁ - u₂| * |u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2|
          ≤ |z₁ - z₂| * (3 * R ^ 2) := mul_le_mul hud hbd (abs_nonneg _) (abs_nonneg _)
        _ = 3 * R ^ 2 * |z₁ - z₂| := by ring
    have hsq : |u₁ ^ 2 - u₂ ^ 2| ≤ 2 * R * |z₁ - z₂| := by
      rw [show u₁ ^ 2 - u₂ ^ 2 = (u₁ - u₂) * (u₁ + u₂) by ring, abs_mul]
      have hbd : |u₁ + u₂| ≤ 2 * R := (abs_add_le u₁ u₂).trans (by linarith)
      calc |u₁ - u₂| * |u₁ + u₂|
          ≤ |z₁ - z₂| * (2 * R) := mul_le_mul hud hbd (abs_nonneg _) (abs_nonneg _)
        _ = 2 * R * |z₁ - z₂| := by ring
    have hsin : |sin θ + c₁| ≤ 1 + |c₁| :=
      (abs_add_le (sin θ) c₁).trans (add_le_add (abs_sin_le_one θ) le_rfl)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |F θ z₁ - F θ z₂|
        = |(sin θ + c₁) * (u₁ ^ 3 - u₂ ^ 3) + c₂ * (u₁ ^ 2 - u₂ ^ 2)| := by
            dsimp only [F, u₁, u₂]; ring_nf
      _ ≤ |(sin θ + c₁) * (u₁ ^ 3 - u₂ ^ 3)| + |c₂ * (u₁ ^ 2 - u₂ ^ 2)| := abs_add_le _ _
      _ = |sin θ + c₁| * |u₁ ^ 3 - u₂ ^ 3| + |c₂| * |u₁ ^ 2 - u₂ ^ 2| := by
            rw [abs_mul, abs_mul]
      _ ≤ (1 + |c₁|) * (3 * R ^ 2 * |z₁ - z₂|) + |c₂| * (2 * R * |z₁ - z₂|) :=
            add_le_add (mul_le_mul hsin hcube (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
      _ = K * |z₁ - z₂| := by dsimp only [K]; ring
  have hne : ∀ θ ∈ Icc 0 (2 * π), x θ ≠ 0 := by
    intro θ hθ hzero
    have hsol_F : ODE.IsNonautODESolOn F x (Icc 0 (2 * π)) := fun t ht ↦ by
      have hc_eq : clamp (x t) = x t := hclamp_eq (x t) (hx_mem t ht)
      have hF_eq : F t (x t) = (sin t + c₁) * (x t) ^ 3 + c₂ * (x t) ^ 2 := by
        dsimp only [F]; rw [hc_eq]
      rw [hF_eq]
      exact hsol t ht
    have h0_F : ODE.IsNonautODESolOn F (fun _ ↦ (0 : ℝ)) (Icc 0 (2 * π)) := fun t _ ↦ by
      have h0mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
      have hc_eq : clamp 0 = 0 := hclamp_eq 0 h0mem
      have hF0 : F t 0 = 0 := by dsimp only [F]; rw [hc_eq]; ring
      rw [hF0]
      exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    have hflow_x := ODE.eq_nonautFlow_of_hasDerivWithinAt hθ hF_cont hF_lip hcont hzero hsol_F
    have hflow_0 := ODE.eq_nonautFlow_of_hasDerivWithinAt hθ hF_cont hF_lip continuousOn_const rfl
      h0_F
    have h0mem : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, h2pi⟩
    exact hx0 ((hflow_x h0mem).trans (hflow_0 h0mem).symm)
  refine ⟨fun hpos θ hθ ↦ ?_, fun hneg θ hθ ↦ ?_⟩
  · by_contra hle
    have hlt : x θ < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne θ hθ)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hθ.1
      (hcont.mono (Icc_subset_Icc_right hθ.2)) ⟨hlt.le, hpos.le⟩
    exact hne t ⟨ht.1, ht.2.trans hθ.2⟩ ht0
  · by_contra hge
    have hgt : 0 < x θ := lt_of_le_of_ne (not_lt.mp hge) (hne θ hθ).symm
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hθ.1
      (hcont.mono (Icc_subset_Icc_right hθ.2)) ⟨hneg.le, hgt.le⟩
    exact hne t ⟨ht.1, ht.2.trans hθ.2⟩ ht0

private lemma contDiffOn_neg_rpow_const {α : ℝ} :
    ContDiffOn ℝ (3 : ℕ) (fun y : ℝ ↦ |y| ^ α) (Iio 0) := by
  intro y hy
  have hev : (fun z : ℝ ↦ |z| ^ α) =ᶠ[𝓝 y] fun z : ℝ ↦ (-z) ^ α :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds hy) fun z hz ↦ by
      dsimp only; rw [abs_of_neg hz]
  have hneg : ContDiffAt ℝ (3 : ℕ) (fun z : ℝ ↦ (-z) ^ α) y :=
    (Real.contDiffAt_rpow_const_of_ne (p := α) (neg_pos.mpr hy).ne').comp y
      contDiff_neg.contDiffAt
  exact (hneg.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma continuousOn_iteratedDeriv_const_add_mul (c d α : ℝ) (j : ℕ) (S Ω : Set ℝ)
    (hΩ : ∀ y ∈ Ω, y ≠ 0) :
    ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun z ↦ c + d * |z| ^ α) q.2) (S ×ˢ Ω) := by
  have heq : ∀ y ∈ Ω, iteratedDeriv j (fun z ↦ c + d * |z| ^ α) y =
      if j = 0 then c + d * |y| ^ α else
        d * ((∏ m ∈ Finset.range j, (α - m)) * |y| ^ α * (1 / y) ^ j) := by
    intro y hy
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hne : (0 : ℝ) + y * 1 ≠ 0 := by simp [hΩ y hy]
      have hr := Real.iteratedDeriv_rpow_affine (A := fun _ : ℝ ↦ 0) (B := fun _ : ℝ ↦ 1)
        (t := 0) (β := α) j hne
      have hfn : (fun y' : ℝ ↦ |(0 : ℝ) + y' * 1| ^ α) = fun y' : ℝ ↦ |y'| ^ α := by
        ext y'; simp
      rw [hfn, zero_add, mul_one] at hr
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj.ne'), iteratedDeriv_const_add hj,
        iteratedDeriv_const_mul_field, hr]
  refine ContinuousOn.congr ?_ fun q hq ↦ heq q.2 hq.2
  split_ifs
  · exact continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_snd.abs).rpow_const fun _ hq ↦ Or.inl (abs_pos.mpr (hΩ _ hq.2)).ne'))
  · have hq0 : ∀ q ∈ S ×ˢ Ω, q.2 ≠ 0 := fun _ hq ↦ hΩ _ hq.2
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ |q.2| ^ α) (S ×ˢ Ω) :=
      (continuousOn_snd.abs).rpow_const fun _ hq ↦ Or.inl (abs_pos.mpr (hΩ _ hq.2)).ne'
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ (1 / q.2) ^ j) (S ×ˢ Ω) :=
      (continuousOn_const.div continuousOn_snd hq0).pow j
    exact continuousOn_const.mul ((continuousOn_const.mul h1).mul h2)

private lemma errata32_neg_branch_cycle (b₁₀ : ℝ)
    (hm_M_zero : abelM1 (2 * π) 1
      ⟨fun _ ↦ 0, fun _ ↦ 0, fun k ↦ if k = 0 then b₁₀ else 0,
        fun k ↦ if k = 0 then b₁₀ else 0⟩
      (TwoZoneTrigCoeffs.scale (branchScale 3 2 (-1))
        ⟨fun _ ↦ 0, fun _ ↦ 0, fun k ↦ if k = 0 then 1 else 0,
          fun k ↦ if k = 0 then 1 else 0⟩) (1 / 2) (-3) = 0)
    (hm_M_deriv_pos : 0 < deriv (abelM1 (2 * π) 1
      ⟨fun _ ↦ 0, fun _ ↦ 0, fun k ↦ if k = 0 then b₁₀ else 0,
        fun k ↦ if k = 0 then b₁₀ else 0⟩
      (TwoZoneTrigCoeffs.scale (branchScale 3 2 (-1))
        ⟨fun _ ↦ 0, fun _ ↦ 0, fun k ↦ if k = 0 then 1 else 0,
          fun k ↦ if k = 0 then 1 else 0⟩) (1 / 2)) (-3))
    (hscM : branchScale 3 2 (-1) = -√2) (hal : alpha 3 2 = 1 / 2) :
    let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 0 then b₁₀ else 0, fun k ↦ if k = 0 then b₁₀ else 0⟩
    let Q₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 0 then 1 else 0, fun k ↦ if k = 0 then 1 else 0⟩
    let zeroC : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
    ∃ (δ : ℝ) (x₀ : ℝ → ℝ), 0 < δ ∧ x₀ 0 = reducedToAbel 3 (-1) (-3) ∧ ContinuousAt x₀ 0 ∧
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 → x₀ ε < 0 ∧
        ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
          (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
          (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) (x₀ ε) ∧
        ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
          (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
          (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) x ∧
          x 0 = x₀ ε ∧ ∀ θ ∈ Icc 0 (2 * π), x θ ∈ Iio 0 := by
  intro P₁ Q₁ zeroC
  let Qtilde₁M := Q₁.scale (branchScale 3 2 (-1))
  let F₁ : ℝ → ℝ → ℝ := fun _ y ↦ b₁₀ + (-√2) * |y| ^ (1 / 2 : ℝ)
  have hevP1 : ∀ t : ℝ, P₁.evalPlus 1 t = b₁₀ := fun t ↦ by
    simp only [P₁, TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, zero_mul, cos_zero, mul_one, zero_add, ↓reduceIte,
      Nat.one_ne_zero, add_zero]
  have hevP1M : ∀ t : ℝ, P₁.evalMinus 1 t = b₁₀ := fun t ↦ by
    simp only [P₁, TwoZoneTrigCoeffs.evalMinus_apply, trigPoly_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, zero_mul, cos_zero, mul_one, zero_add, ↓reduceIte,
      Nat.one_ne_zero, add_zero]
  have hevQ1 : ∀ t : ℝ, Q₁.evalPlus 1 t = 1 := fun t ↦ by
    simp only [Q₁, TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, zero_mul, cos_zero, mul_one, zero_add, ↓reduceIte,
      Nat.one_ne_zero, add_zero]
  have hevQ1M : ∀ t : ℝ, Q₁.evalMinus 1 t = 1 := fun t ↦ by
    simp only [Q₁, TwoZoneTrigCoeffs.evalMinus_apply, trigPoly_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, zero_mul, cos_zero, mul_one, zero_add, ↓reduceIte,
      Nat.one_ne_zero, add_zero]
  have hev0 : ∀ t : ℝ, zeroC.evalPlus 1 t = 0 := fun t ↦ by
    simp [zeroC]
  have hF₁_eq : ∀ t y : ℝ, reducedPert1Plus 1 P₁ Qtilde₁M (1 / 2) t y = F₁ t y := fun t y ↦ by
    rw [reducedPert1Plus_apply, TwoZoneTrigCoeffs.scale_evalPlus, hscM, hevP1 t, hevQ1 t]
    dsimp only [F₁]; ring
  have hF₁_eqM : ∀ t y : ℝ, reducedPert1Minus 1 P₁ Qtilde₁M (1 / 2) t y = F₁ t y := fun t y ↦ by
    rw [reducedPert1Minus_apply, TwoZoneTrigCoeffs.scale_evalMinus, hscM, hevP1M t, hevQ1M t]
    dsimp only [F₁]; ring
  have hF₁_sm : ∀ t ∈ Icc 0 (2 * π), ContDiffOn ℝ (3 : ℕ) (F₁ t) (Iio 0) := fun _ _ ↦
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_neg_rpow_const)
  have hF₁_cont : ∀ j ≤ 3,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (F₁ q.1) q.2) (Icc 0 (2 * π) ×ˢ Iio 0) :=
    fun j _ ↦ continuousOn_iteratedDeriv_const_add_mul b₁₀ (-√2) (1 / 2) j
      (Icc 0 (2 * π)) (Iio 0) (fun _ h ↦ h.ne)
  have h0_it : ∀ (a b : ℝ) j, j ≤ 3 → ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) q.2) (Icc a b ×ˢ Iio 0) := by
    have hz : ∀ n : ℕ, iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => ext z; rw [iteratedDeriv_succ, ih]; simp
    intro a b j _; rw [hz j]; exact continuousOn_const
  have hM1_eq : ∀ ρ : ℝ,
      ODE.piecewiseMelnikovM1 (2 * π) (2 * π) F₁ F₁ unperturbedOrbit ρ =
        abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2) ρ := fun ρ ↦ by
    rw [abelM1_apply, ODE.piecewiseMelnikovM1_apply, ODE.piecewiseMelnikovM1_apply]
    congr 1
    · exact intervalIntegral.integral_congr fun θ _ ↦ (hF₁_eq θ _).symm
    · exact intervalIntegral.integral_congr fun θ _ ↦ (hF₁_eqM θ _).symm
  obtain ⟨δ₀, _, g, hδ₀, -, -, -, hg0c, hres⟩ :=
    ODE.exists_piecewise_limit_cycles_of_simple_melnikov_zeros (by positivity) le_rfl one_pos
      isOpen_Iio (continuous_sin.continuousOn) hF₁_sm hF₁_cont
      (fun t ht ↦ hF₁_sm t ⟨by linarith only [Real.pi_pos, ht.1], ht.2⟩)
      (fun j hj ↦ (hF₁_cont j hj).mono (prod_mono (Icc_subset_Icc_left (by positivity))
        Subset.rfl))
      (fun _ _ ↦ contDiffOn_const) (fun j hj ↦ h0_it 0 (2 * π) j hj)
      (fun _ _ ↦ contDiffOn_const) (fun j hj ↦ h0_it (2 * π) (2 * π) j hj)
      unperturbedOrbit_zero
      (fun ρ t _ ↦ (hasDerivAt_unperturbedOrbit ρ t).hasDerivWithinAt)
      (ρ₀ := ![(-3 : ℝ)]) (fun i j _ ↦ Fin.ext (by omega))
      (fun i θ _ ↦ by
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst hi
        rw [unperturbedOrbit_eq_one_add, mem_Iio]
        simp only [Matrix.cons_val_zero]
        linarith only [Real.neg_one_le_cos θ])
      (fun _ ↦ by rw [unperturbedOrbit_eq_one_add, Real.cos_two_pi]; ring)
      (fun i ↦ by rw [Fin.fin_one_eq_zero i, hM1_eq]; exact hm_M_zero)
      (fun i ↦ by
        rw [Fin.fin_one_eq_zero i, show ODE.piecewiseMelnikovM1 (2 * π) (2 * π) F₁ F₁
          unperturbedOrbit = abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2) from funext hM1_eq]
        exact hm_M_deriv_pos.ne')
  have hg0_eq : g 0 0 = -3 := (hg0c 0).1
  have hg0_cont : ContinuousAt (g 0) 0 := (hg0c 0).2
  have hlt_neg2 : ∀ᶠ ε in 𝓝 (0 : ℝ), g 0 ε ∈ Iio (-2 : ℝ) :=
    hg0_cont.preimage_mem_nhds (by rw [hg0_eq]; exact isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨δ₁, hδ₁, hδ₁_mem⟩ := Metric.mem_nhds_iff.mp hlt_neg2
  let δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  let x₀ : ℝ → ℝ := fun ε ↦ reducedToAbel 3 (-1) (g 0 ε)
  have hred_sign : reducedSignOfBranch 3 (-1) = Iio 0 := by
    rw [reducedSignOfBranch_def, ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]
  have hx0_cont : ContinuousAt (reducedToAbel 3 (-1)) (-3) := by
    have hev : reducedToAbel 3 (-1) =ᶠ[𝓝 (-3)]
        fun y ↦ -((-1 : ℝ) ^ (1 - (3 : ℤ)) * ((1 - ((3 : ℤ) : ℝ)) * y)) ^
          (1 / (1 - ((3 : ℤ) : ℝ))) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by norm_num : (-3 : ℝ) < 0)) fun y hy ↦ by
        rw [reducedToAbel_apply]
        have hy_neg : y < 0 := hy
        have hpos : 0 < (1 - ((3 : ℤ) : ℝ)) * y := by norm_num; linarith only [hy_neg]
        rw [abs_of_pos hpos]
        norm_num
    refine ContinuousAt.congr_of_eventuallyEq ?_ hev
    have hc : ContinuousAt (fun y : ℝ ↦ (-1 : ℝ) ^ (1 - (3 : ℤ)) * ((1 - ((3 : ℤ) : ℝ)) * y))
        (-3) := by fun_prop
    exact (hc.rpow continuousAt_const (Or.inl (by norm_num))).neg
  refine ⟨δ, x₀, hδ, by simp [x₀, hg0_eq], hx0_cont.comp_of_eq hg0_cont hg0_eq,
    fun ε hε hε0 ↦ ?_⟩
  have hε₀ : ε ∈ Ioo (-δ₀) δ₀ :=
    ⟨by linarith only [hε.1, min_le_left δ₀ δ₁], by linarith only [hε.2, min_le_left δ₀ δ₁]⟩
  have hε₁ : ε ∈ ball (0 : ℝ) δ₁ := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [hε.1, min_le_right δ₀ δ₁],
      by linarith only [hε.2, min_le_right δ₀ δ₁]⟩
  have hg_lt : g 0 ε < -2 := hδ₁_mem hε₁
  have hg_neg : g 0 ε < 0 := by linarith only [hg_lt]
  have hg_mem_br : g 0 ε ∈ reducedSignOfBranch 3 (-1) := by rw [hred_sign]; exact hg_neg
  have hx0_neg : x₀ ε < 0 := by
    have hs := reducedToAbel_sign (Or.inr rfl) hg_mem_br (by norm_num : (3 : ℤ) ≠ 1)
    linarith only [hs]
  obtain ⟨-, hiso_y, y, hy_orb, hy0, hy_mem⟩ := hres ε hε₀ hε0 0
  have hx_orbit : ∀ {w : ℝ → ℝ},
      ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
        (fun t z ↦ sin t + ε * F₁ t z + ε ^ 2 * 0)
        (fun t z ↦ sin t + ε * F₁ t z + ε ^ 2 * 0) w →
      (∀ θ ∈ Icc 0 (2 * π), w θ ∈ Iio 0) →
      ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
        (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
        (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) (fun θ ↦ reducedToAbel 3 (-1) (w θ)) := by
    intro w hw_orb hw_mem
    rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff] at hw_orb
    have hw_br : ∀ θ ∈ Icc 0 (2 * π), w θ ∈ reducedSignOfBranch 3 (-1) := fun θ hθ ↦ by
      rw [hred_sign]; exact hw_mem θ hθ
    have hws : ∀ θ ∈ Icc 0 (2 * π), 0 < (-1 : ℝ) * reducedToAbel 3 (-1) (w θ) :=
      fun θ hθ ↦ reducedToAbel_sign (Or.inr rfl) (hw_br θ hθ) (by norm_num)
    have hcont_x : ContinuousOn (fun θ ↦ reducedToAbel 3 (-1) (w θ)) (Icc 0 (2 * π)) := by
      refine ContinuousOn.comp (f := w) (g := reducedToAbel 3 (-1)) ?_ hw_orb.1.1
        (fun θ hθ ↦ hw_mem θ hθ)
      intro u hu
      have hev : reducedToAbel 3 (-1) =ᶠ[𝓝 u]
          fun z ↦ -√(1 / (2 * (-z))) := Filter.eventually_of_mem (isOpen_Iio.mem_nhds hu)
        fun z hz ↦ by
          have hz_neg : z < 0 := hz
          have hpos : 0 < (1 - ((3 : ℤ) : ℝ)) * z := by norm_num; linarith only [hz_neg]
          rw [reducedToAbel_apply, abs_of_pos hpos,
            show (1 - ((3 : ℤ) : ℝ)) * z = 2 * (-z) by norm_num,
            show (1 : ℝ) / (1 - ((3 : ℤ) : ℝ)) = -(1 / 2) by norm_num,
            Real.rpow_neg (by linarith only [hz_neg]), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
            ← one_div, neg_one_mul]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr_of_eventuallyEq ?_ hev)
      have h2u : 2 * (-u) ≠ 0 := by linarith only [mem_Iio.mp hu]
      fun_prop (disch := positivity)
    have hred_eq : ODE.IsNonautODESolOn
        (reducedZonePlus 1 P₁ zeroC Qtilde₁M zeroC (alpha 3 2) ε) w (Icc 0 (2 * π)) := by
      refine fun θ hθ ↦ (hw_orb.1.2.1 θ hθ).congr_deriv ?_
      rw [reducedZonePlus_apply, hal, reducedPert2Plus_apply, hF₁_eq, hev0 θ]
      ring
    have hred_abel : ODE.IsNonautODESolOn
        (reducedZonePlus 1 P₁ zeroC Qtilde₁M zeroC (alpha 3 2) ε)
        (fun θ ↦ abelToReduced 3 (reducedToAbel 3 (-1) (w θ))) (Icc 0 (2 * π)) :=
      fun θ hθ ↦ ((hred_eq θ hθ).congr (fun t ht ↦
        abelToReduced_rightInverse (by norm_num) (Or.inr rfl) (hw_br t ht))
        (abelToReduced_rightInverse (by norm_num) (Or.inr rfl) (hw_br θ hθ))).congr_deriv
        (by dsimp only; rw [abelToReduced_rightInverse (by norm_num) (Or.inr rfl) (hw_br θ hθ)])
    have hab_sol := (isNonautODESolOn_abel_iff_reduced (p := 3) (q := 2) (by norm_num)
      (Or.inr rfl) (m := 1) (P₁ := P₁) (P₂ := zeroC) (Q₁ := Q₁) (Q₂ := zeroC)
      (ε := ε) hws).mpr (fun θ hθ ↦ (hred_abel θ hθ).congr_deriv (by
        rw [reducedZonePlus_apply, reducedZonePlus_apply, reducedPert2Plus_apply,
          reducedPert2Plus_apply, TwoZoneTrigCoeffs.scale_evalPlus, hev0 θ]
        ring))
    rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff]
    exact ⟨⟨hcont_x, hab_sol, ODE.isNonautODESolOn_Icc_self _ _ _⟩, by rw [hw_orb.2]⟩
  have hx_exists := hx_orbit hy_orb hy_mem
  refine ⟨hx0_neg, ?_, fun θ ↦ reducedToAbel 3 (-1) (y θ), hx_exists,
    congrArg (reducedToAbel 3 (-1)) hy0, fun θ hθ ↦ by
      have hbr : y θ ∈ reducedSignOfBranch 3 (-1) := by rw [hred_sign]; exact hy_mem θ hθ
      have hs := reducedToAbel_sign (Or.inr rfl) hbr (by norm_num : (3 : ℤ) ≠ 1)
      rw [mem_Iio]; linarith only [hs]⟩
  rw [ODE.isPiecewiseIsolatedLimitCycle_iff]
  refine ⟨⟨_, hx_exists, congrArg (reducedToAbel 3 (-1)) hy0⟩, ?_⟩
  rw [ODE.isPiecewiseIsolatedLimitCycle_iff] at hiso_y
  obtain ⟨r_y, hr_y, hiso_uniq⟩ := hiso_y.2
  have habel_cont : ContinuousAt (abelToReduced 3) (x₀ ε) := by
    have hev : abelToReduced 3 =ᶠ[𝓝 (x₀ ε)] fun u ↦ -1 / (2 * u ^ 2) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx0_neg) fun u _ ↦ by
        rw [abelToReduced_apply]; norm_num; ring
    have hc : ContinuousAt (fun u : ℝ ↦ -1 / (2 * u ^ 2)) (x₀ ε) := by
      fun_prop (disch := positivity [sq_pos_of_ne_zero hx0_neg.ne])
    exact ContinuousAt.congr_of_eventuallyEq hc hev
  obtain ⟨δ_x, hδ_x, hball_y⟩ := Metric.continuousAt_iff.mp habel_cont r_y hr_y
  let η : ℝ := min δ_x ((-x₀ ε) / 2)
  refine ⟨η, lt_min hδ_x (by linarith only [hx0_neg]), fun x_init hx_init ⟨z, hz_orb, hz0⟩ ↦ ?_⟩
  rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff] at hz_orb
  have hx_neg : x_init < 0 := by linarith only [hx_init.2, hx0_neg, min_le_right δ_x ((-x₀ ε) / 2)]
  have hz_abel_sol : ODE.IsNonautODESolOn
      (fun θ u ↦ (sin θ + ε * b₁₀) * u ^ 3 + ε * u ^ 2) z (Icc 0 (2 * π)) := fun θ hθ ↦ by
    have hd := hz_orb.1.2.1 θ hθ
    refine hd.congr_deriv ?_
    rw [abelZonePlus_apply, hevP1 θ, hevQ1 θ, hev0 θ]
    norm_cast; ring
  have hz_neg : ∀ θ ∈ Icc 0 (2 * π), z θ < 0 :=
    (sign_preserved_of_abel32 (c₁ := ε * b₁₀) (c₂ := ε) hz_orb.1.1 hz_abel_sol
      (hz0 ▸ hx_neg.ne)).2 (hz0 ▸ hx_neg)
  have hz_sgn : ∀ θ ∈ Icc 0 (2 * π), 0 < (-1 : ℝ) * z θ := fun θ hθ ↦ by
    linarith only [hz_neg θ hθ]
  let w : ℝ → ℝ := fun θ ↦ abelToReduced 3 (z θ)
  have hw_sol : ODE.IsNonautODESolOn (fun t u ↦ sin t + ε * F₁ t u + ε ^ 2 * 0) w
      (Icc 0 (2 * π)) := by
    have hr := (isNonautODESolOn_abel_iff_reduced (p := 3) (q := 2) (by norm_num) (Or.inr rfl)
      (m := 1) (P₁ := P₁) (P₂ := zeroC) (Q₁ := Q₁) (Q₂ := zeroC) (ε := ε) hz_sgn).mp
      hz_orb.1.2.1
    refine fun θ hθ ↦ (hr θ hθ).congr_deriv ?_
    change reducedZonePlus 1 P₁ zeroC Qtilde₁M (zeroC.scale (branchScale 3 2 (-1)))
      (alpha 3 2) ε θ (w θ) = sin θ + ε * F₁ θ (w θ) + ε ^ 2 * 0
    rw [reducedZonePlus_apply, hal, hF₁_eq, reducedPert2Plus_apply,
      TwoZoneTrigCoeffs.scale_evalPlus, hev0 θ]
    ring
  have hw_cont : ContinuousOn w (Icc 0 (2 * π)) := fun θ hθ ↦ by
    have hev : w =ᶠ[𝓝[Icc 0 (2 * π)] θ] (fun t ↦ -1 / (2 * z t ^ 2)) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ by
        dsimp only [w]; rw [abelToReduced_apply]; norm_num; ring
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev ?_
    · exact (continuousOn_const.div (continuousOn_const.mul (hz_orb.1.1.pow 2))
        fun t ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hz_neg t ht).ne)).continuousWithinAt hθ
    · dsimp only [w]; rw [abelToReduced_apply]; norm_num; ring
  have hw_orb : ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
      (fun t u ↦ sin t + ε * F₁ t u + ε ^ 2 * 0)
      (fun t u ↦ sin t + ε * F₁ t u + ε ^ 2 * 0) w := by
    rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff]
    exact ⟨⟨hw_cont, hw_sol, ODE.isNonautODESolOn_Icc_self _ _ _⟩,
      by dsimp only [w]; rw [hz_orb.2]⟩
  have hw0_oo : w 0 ∈ Ioo (g 0 ε - r_y) (g 0 ε + r_y) := by
    have hdist : dist x_init (x₀ ε) < δ_x := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hx_init.1, min_le_left δ_x ((-x₀ ε) / 2)],
        by linarith only [hx_init.2, min_le_left δ_x ((-x₀ ε) / 2)]⟩
    have hdy := hball_y hdist
    rw [abelToReduced_rightInverse (by norm_num) (Or.inr rfl) hg_mem_br, Real.dist_eq, abs_lt,
      ← hz0] at hdy
    exact ⟨by linarith only [hdy.1], by linarith only [hdy.2]⟩
  have hw0_eq : w 0 = g 0 ε := hiso_uniq (w 0) hw0_oo ⟨w, hw_orb, rfl⟩
  calc x_init = z 0 := hz0.symm
    _ = reducedToAbel 3 (-1) (w 0) :=
        (reducedToAbel_leftInverse (by norm_num) (Or.inr rfl) (by linarith only [hx_neg, hz0])).symm
    _ = x₀ ε := by rw [hw0_eq]

private lemma errata32_pos_branch_no_orbit (b₁₀ : ℝ)
    (hm_P_gt : ∀ ρ ∈ Iio (-2 : ℝ), π < abelM1 (2 * π) 1
      ⟨fun _ ↦ 0, fun _ ↦ 0, fun k ↦ if k = 0 then b₁₀ else 0,
        fun k ↦ if k = 0 then b₁₀ else 0⟩
      (TwoZoneTrigCoeffs.scale (branchScale 3 2 1)
        ⟨fun _ ↦ 0, fun _ ↦ 0, fun k ↦ if k = 0 then 1 else 0,
          fun k ↦ if k = 0 then 1 else 0⟩) (1 / 2) ρ)
    (hscP : branchScale 3 2 1 = √2) (hal : alpha 3 2 = 1 / 2)
    (hth : abelThreshold 3 = 1 / 2) :
    let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 0 then b₁₀ else 0, fun k ↦ if k = 0 then b₁₀ else 0⟩
    let Q₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 0 then 1 else 0, fun k ↦ if k = 0 then 1 else 0⟩
    let zeroC : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
    ∀ a b : ℝ, 0 < a → a ≤ b → b < abelThreshold 3 → ∃ δ > 0,
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 → ¬ ∃ x : ℝ → ℝ,
        ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
          (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
          (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) x ∧
          x 0 ∈ Icc a b := by
  intro P₁ Q₁ zeroC a b ha hab hbt
  let Qtilde₁P := Q₁.scale (branchScale 3 2 1)
  have hevP1 : ∀ t : ℝ, P₁.evalPlus 1 t = b₁₀ := fun t ↦ by
    simp only [P₁, TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, zero_mul, cos_zero, mul_one, zero_add, ↓reduceIte,
      Nat.one_ne_zero, add_zero]
  have hevQ1 : ∀ t : ℝ, Q₁.evalPlus 1 t = 1 := fun t ↦ by
    simp only [Q₁, TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.cast_zero, zero_mul, cos_zero, mul_one, zero_add, ↓reduceIte,
      Nat.one_ne_zero, add_zero]
  have hev0 : ∀ t : ℝ, zeroC.evalPlus 1 t = 0 := fun t ↦ by
    simp [zeroC]
  have hb_lt : b < 1 / 2 := hth ▸ hbt
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  let ρa : ℝ := abelToReduced 3 a
  let ρb : ℝ := abelToReduced 3 b
  have hρa_eq : ρa = -1 / (2 * a ^ 2) := by
    dsimp only [ρa]; rw [abelToReduced_apply]; norm_num; ring
  have hρb_eq : ρb = -1 / (2 * b ^ 2) := by
    dsimp only [ρb]; rw [abelToReduced_apply]; norm_num; ring
  have hρb_lt : ρb < -2 := by
    have h1 : b ^ 2 < 1 / 4 := by nlinarith only [hb0, hb_lt]
    rw [hρb_eq, div_lt_iff₀ (by positivity)]
    linarith only [h1]
  have hρab : ρa ≤ ρb := by
    rw [hρa_eq, hρb_eq, neg_div, neg_div, neg_le_neg_iff,
      div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    nlinarith only [ha, hab]
  let r₀ : ℝ := min (1 / 2) (-(ρb + 2) / 4)
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by linarith only [hρb_lt])
  let M_bd : ℝ := |b₁₀| + √2 * √(|ρa - r₀|)
  have hM_bd : 0 ≤ M_bd := by positivity
  let L₁ : ℝ := 1 / (2 * √r₀)
  have hL₁ : 0 < L₁ := by positivity
  let δ : ℝ := min (r₀ / (2 * (2 * π * M_bd + 1)))
    (1 / (4 * (2 * π * √2 * L₁ * (2 * π * M_bd + 1) + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun ε hε hε0 ⟨x, hx_orb, hx0⟩ ↦ ?_⟩
  rw [ODE.isPiecewisePeriodicClosedOrbit_iff, ODE.isPiecewiseScalarODESolOn_iff] at hx_orb
  have hx0_pos : 0 < x 0 := lt_of_lt_of_le ha hx0.1
  have hx_abel_sol : ODE.IsNonautODESolOn
      (fun θ u ↦ (sin θ + ε * b₁₀) * u ^ 3 + ε * u ^ 2) x (Icc 0 (2 * π)) := fun θ hθ ↦ by
    have hd := hx_orb.1.2.1 θ hθ
    refine hd.congr_deriv ?_
    rw [abelZonePlus_apply, hevP1 θ, hevQ1 θ, hev0 θ]
    norm_cast; ring
  have hx_pos : ∀ θ ∈ Icc 0 (2 * π), 0 < x θ :=
    (sign_preserved_of_abel32 (c₁ := ε * b₁₀) (c₂ := ε) hx_orb.1.1 hx_abel_sol
      hx0_pos.ne').1 hx0_pos
  let y : ℝ → ℝ := fun θ ↦ abelToReduced 3 (x θ)
  have hy0_mem : y 0 ∈ Icc ρa ρb := by
    change abelToReduced 3 (x 0) ∈ Icc ρa ρb
    rw [abelToReduced_apply, mem_Icc, hρa_eq, hρb_eq]
    rw [show (1 : ℝ) / (1 - ((3 : ℤ) : ℝ)) * (x 0) ^ (1 - (3 : ℤ)) = -1 / (2 * (x 0) ^ 2) by
      rw [show (1 - ((3 : ℤ) : ℝ)) = -2 by norm_num, show (1 - (3 : ℤ) : ℤ) = -2 by norm_num,
        zpow_neg, zpow_two]
      ring]
    refine ⟨?_, ?_⟩
    · rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_left one_pos (by positivity)
        (by positivity)]
      nlinarith only [hx0.1, ha]
    · rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_left one_pos (by positivity)
        (by positivity)]
      nlinarith only [hx0.2, hx0_pos]
  have hy_cont : ContinuousOn y (Icc 0 (2 * π)) := by
    have hev : EqOn y (fun θ ↦ -1 / (2 * (x θ) ^ 2)) (Icc 0 (2 * π)) := fun θ _ ↦ by
      dsimp only [y]; rw [abelToReduced_apply]; norm_num; ring
    exact (continuousOn_const.div (continuousOn_const.mul (hx_orb.1.1.pow 2))
      fun θ hθ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hx_pos θ hθ).ne')).congr hev
  have hy_sol : ∀ θ ∈ Icc 0 (2 * π),
      HasDerivWithinAt y (sin θ + ε * (b₁₀ + √2 * |y θ| ^ (1 / 2 : ℝ))) (Icc 0 (2 * π)) θ := by
    have hsol_red := (isNonautODESolOn_abel_iff_reduced (p := 3) (q := 2) (by norm_num)
      (Or.inl rfl) (m := 1) (P₁ := P₁) (P₂ := zeroC) (Q₁ := Q₁) (Q₂ := zeroC) (ε := ε)
      (fun θ hθ ↦ by simpa only [one_mul] using hx_pos θ hθ)).mp hx_orb.1.2.1
    intro θ hθ
    refine (hsol_red θ hθ).congr_deriv ?_
    rw [reducedZonePlus_apply, reducedPert1Plus_apply, reducedPert2Plus_apply, hal,
      TwoZoneTrigCoeffs.scale_evalPlus, TwoZoneTrigCoeffs.scale_evalPlus, hscP,
      hevP1 θ, hevQ1 θ, hev0 θ]
    ring
  let y₀ : ℝ → ℝ := fun θ ↦ 1 + y 0 - cos θ
  have hy₀_cont : ContinuousOn y₀ (Icc 0 (2 * π)) :=
    (continuous_const.sub continuous_cos).continuousOn
  have hy₀_deriv : ∀ θ : ℝ, HasDerivAt y₀ (sin θ) θ := fun θ ↦
    ((hasDerivAt_const θ (1 + y 0)).sub (hasDerivAt_cos θ)).congr_deriv (by simp)
  have hy_sub_deriv : ∀ θ ∈ Icc 0 (2 * π),
      HasDerivWithinAt (fun t ↦ y t - y₀ t) (ε * (b₁₀ + √2 * |y θ| ^ (1 / 2 : ℝ)))
        (Icc 0 (2 * π)) θ := fun θ hθ ↦
    ((hy_sol θ hθ).sub (hy₀_deriv θ).hasDerivWithinAt).congr_deriv (by ring)
  have hdiff_cont : ContinuousOn (fun θ ↦ |y θ - y₀ θ|) (Icc 0 (2 * π)) :=
    (hy_cont.sub hy₀_cont).abs
  have hy_val_bd_of : ∀ t, |y t - y₀ t| ≤ r₀ →
      |ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ))| ≤ |ε| * M_bd := fun t hsub ↦ by
    have hy0_lo : ρa ≤ y₀ t := by
      dsimp only [y₀]; linarith only [hy0_mem.1, Real.cos_le_one t]
    have hy0_hi : y₀ t ≤ ρb + 2 := by
      dsimp only [y₀]; linarith only [hy0_mem.2, Real.neg_one_le_cos t]
    have hy_lo : ρa - r₀ ≤ y t := by linarith only [hy0_lo, (abs_le.mp hsub).1]
    have hy_hi : y t ≤ ρb + 2 + r₀ := by linarith only [hy0_hi, (abs_le.mp hsub).2]
    have hr₀_le : r₀ ≤ -(ρb + 2) / 4 := min_le_right (1 / 2 : ℝ) (-(ρb + 2) / 4)
    have hy_neg : y t < 0 := by linarith only [hy_hi, hr₀_le, hρb_lt]
    have habs_y : |y t| ≤ |ρa - r₀| := by
      rw [abs_of_neg hy_neg]
      have hneg : -(ρa - r₀) ≤ |ρa - r₀| := neg_le_abs _
      linarith only [hy_lo, hneg]
    have hrpow_le : |y t| ^ (1 / 2 : ℝ) ≤ √(|ρa - r₀|) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt habs_y
    have htri : |b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ)| ≤ M_bd :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left htri (abs_nonneg ε)
  have hS_bd : ∀ θ ∈ Icc 0 (2 * π), |y θ - y₀ θ| < r₀ := by
    let S : Set ℝ := {θ ∈ Icc 0 (2 * π) | r₀ ≤ |y θ - y₀ θ|}
    by_contra hnot
    push Not at hnot
    obtain ⟨θ₁, hθ1_mem, hθ1_ge⟩ := hnot
    have hS_ne : S.Nonempty := ⟨θ₁, hθ1_mem, hθ1_ge⟩
    have hS_cl : IsClosed S := by
      rw [← isSeqClosed_iff_isClosed]
      intro u t hu ht
      have htI : t ∈ Icc 0 (2 * π) := isClosed_Icc.isSeqClosed (fun n ↦ (hu n).1) ht
      refine ⟨htI, ge_of_tendsto ((hdiff_cont.continuousWithinAt htI).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ht
          (Eventually.of_forall fun n ↦ (hu n).1)))
        (Eventually.of_forall fun n ↦ (hu n).2)⟩
    have hS_bdd : BddBelow S := ⟨0, fun θ hθ ↦ hθ.1.1⟩
    have hS_inf_mem : sInf S ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    let θs : ℝ := sInf S
    have hθs_0 : 0 < θs := by
      refine lt_of_le_of_ne hS_inf_mem.1.1 ?_
      intro h0
      dsimp only [θs] at h0
      have hy00 : y₀ 0 = y 0 := by simp [y₀]
      have hle_s := hS_inf_mem.2
      rw [← h0, hy00, sub_self, abs_zero] at hle_s
      linarith only [hle_s, hr₀]
    have hbd_on : ∀ t ∈ Icc 0 θs, |y t - y₀ t| ≤ r₀ := by
      intro t ht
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
            ⟨(hu_mem n).1.le, (hu_mem n).2.le.trans hS_inf_mem.1.2⟩⟩
          have hdiv : Tendsto (fun n : ℕ ↦ θs / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [u, sub_zero] using tendsto_const_nhds.sub hdiv
        have hfu : Tendsto (fun n : ℕ ↦ |y (u n) - y₀ (u n)|) atTop (𝓝 |y θs - y₀ θs|) :=
          (hdiff_cont.continuousWithinAt hS_inf_mem.1).tendsto.comp hu_tend
        refine le_of_tendsto hfu (Eventually.of_forall fun n ↦ ?_)
        have hnotS : u n ∉ S := fun h ↦
          absurd (csInf_le hS_bdd h) (not_le.mpr (hu_mem n).2)
        exact (not_le.mp fun h ↦ hnotS ⟨⟨(hu_mem n).1.le,
          (hu_mem n).2.le.trans hS_inf_mem.1.2⟩, h⟩).le
      · have hnotS : t ∉ S := fun h ↦ absurd (csInf_le hS_bdd h) (not_le.mpr hlt)
        have ht_icc : t ∈ Icc 0 (2 * π) := ⟨ht.1, hlt.le.trans hS_inf_mem.1.2⟩
        exact (not_le.mp fun h ↦ hnotS ⟨ht_icc, h⟩).le
    have hint_sub : IntervalIntegrable (fun t ↦ ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ)))
        volume 0 θs := by
      have hc : ContinuousOn (fun t ↦ ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ))) (Icc 0 θs) := by
        have hyc := hy_cont.mono (Icc_subset_Icc_right hS_inf_mem.1.2)
        exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
          ((hyc.abs).rpow_const fun _ _ ↦ Or.inr (by norm_num))))
      exact hc.intervalIntegrable_of_Icc hθs_0.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθs_0.le
      ((hy_cont.sub hy₀_cont).mono (Icc_subset_Icc_right hS_inf_mem.1.2))
      (fun t ht ↦ (hy_sub_deriv t ⟨ht.1.le, ht.2.le.trans hS_inf_mem.1.2⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hS_inf_mem.1.2)))
      hint_sub
    have hy0_eq : (y - y₀) 0 = 0 := by simp [y₀]
    rw [hy0_eq, sub_zero] at hftc
    change (∫ t in (0 : ℝ)..θs, ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ))) = y θs - y₀ θs at hftc
    have hnorm : |y θs - y₀ θs| ≤ (θs - 0) * (|ε| * M_bd) := by
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θs)
        (C := |ε| * M_bd) fun t ht ↦ by
          rw [uIoc_of_le hθs_0.le] at ht
          rw [Real.norm_eq_abs]
          exact hy_val_bd_of t (hbd_on t ⟨ht.1.le, ht.2⟩)
      rw [hftc, Real.norm_eq_abs, sub_zero, abs_of_pos hθs_0] at hni
      calc |y θs - y₀ θs| ≤ |ε| * M_bd * θs := hni
        _ = (θs - 0) * (|ε| * M_bd) := by ring
    have hε_abs : |ε| < δ := by
      rw [abs_lt]; exact ⟨by linarith only [hε.1], by linarith only [hε.2]⟩
    have hε_le : |ε| ≤ r₀ / (2 * (2 * π * M_bd + 1)) :=
      hε_abs.le.trans (min_le_left _ _)
    have hbd1 : (θs - 0) * (|ε| * M_bd) ≤ 2 * π * M_bd * |ε| := by
      have h1 : θs - 0 ≤ 2 * π := by linarith only [hS_inf_mem.1.2]
      calc (θs - 0) * (|ε| * M_bd) ≤ (2 * π) * (|ε| * M_bd) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg ε) hM_bd)
        _ = 2 * π * M_bd * |ε| := by ring
    have hbd2 : 2 * π * M_bd * |ε| ≤ r₀ / 2 := by
      have hpos_d : 0 < 2 * (2 * π * M_bd + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hε_le (by positivity : 0 ≤ 2 * π * M_bd)
      have hlt1 : 2 * π * M_bd * (r₀ / (2 * (2 * π * M_bd + 1))) ≤ r₀ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hpos_d (by norm_num)]
        have h4 : 4 * π * M_bd ≤ 2 * (2 * π * M_bd + 1) := by linarith only
        calc 2 * π * M_bd * r₀ * 2 = r₀ * (4 * π * M_bd) := by ring
          _ ≤ r₀ * (2 * (2 * π * M_bd + 1)) := mul_le_mul_of_nonneg_left h4 hr₀.le
      exact hmul.trans hlt1
    have hhalf : |y θs - y₀ θs| ≤ r₀ / 2 := hnorm.trans (hbd1.trans hbd2)
    linarith only [hS_inf_mem.2, hhalf, hr₀]
  have hy_diff_bd : ∀ θ ∈ Icc 0 (2 * π), |y θ - y₀ θ| ≤ 2 * π * (|ε| * M_bd) := by
    intro θ hθ
    have hint_sub : IntervalIntegrable (fun t ↦ ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ)))
        volume 0 θ := by
      have hc : ContinuousOn (fun t ↦ ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ))) (Icc 0 θ) := by
        have hyc := hy_cont.mono (Icc_subset_Icc_right hθ.2)
        exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
          ((hyc.abs).rpow_const fun _ _ ↦ Or.inr (by norm_num))))
      exact hc.intervalIntegrable_of_Icc hθ.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
      ((hy_cont.sub hy₀_cont).mono (Icc_subset_Icc_right hθ.2))
      (fun t ht ↦ (hy_sub_deriv t ⟨ht.1.le, ht.2.le.trans hθ.2⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hθ.2)))
      hint_sub
    have hy0_eq : (y - y₀) 0 = 0 := by simp [y₀]
    rw [hy0_eq, sub_zero] at hftc
    change (∫ t in (0 : ℝ)..θ, ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ))) = y θ - y₀ θ at hftc
    have hnorm : |y θ - y₀ θ| ≤ (θ - 0) * (|ε| * M_bd) := by
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
        (C := |ε| * M_bd) fun t ht ↦ by
          rw [uIoc_of_le hθ.1] at ht
          rw [Real.norm_eq_abs]
          exact hy_val_bd_of t (hS_bd t ⟨ht.1.le, ht.2.trans hθ.2⟩).le
      rw [hftc, Real.norm_eq_abs, sub_zero, abs_of_nonneg hθ.1] at hni
      calc |y θ - y₀ θ| ≤ |ε| * M_bd * θ := hni
        _ = (θ - 0) * (|ε| * M_bd) := by ring
    exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith only [hθ.2]) (by positivity))
  have hfull_int : (∫ θ in (0 : ℝ)..(2 * π), (b₁₀ + √2 * |y θ| ^ (1 / 2 : ℝ))) = 0 := by
    have hint_2pi : IntervalIntegrable (fun t ↦ ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ)))
        volume 0 (2 * π) := by
      have hc : ContinuousOn (fun t ↦ ε * (b₁₀ + √2 * |y t| ^ (1 / 2 : ℝ))) (Icc 0 (2 * π)) :=
        continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
          ((hy_cont.abs).rpow_const fun _ _ ↦ Or.inr (by norm_num))))
      exact hc.intervalIntegrable_of_Icc (by positivity)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity)
      (hy_cont.sub hy₀_cont)
      (fun t ht ↦ (hy_sub_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      hint_2pi
    have h2pi_eq : (y - y₀) (2 * π) - (y - y₀) 0 = 0 := by
      have hy_per : y (2 * π) = y 0 := by dsimp only [y]; rw [hx_orb.2]
      have hy0_per : y₀ (2 * π) = y₀ 0 := by simp [y₀]
      change (y (2 * π) - y₀ (2 * π)) - (y 0 - y₀ 0) = 0
      rw [hy_per, hy0_per, sub_self]
    rw [h2pi_eq, intervalIntegral.integral_const_mul] at hftc
    exact (mul_eq_zero.mp hftc).resolve_left hε0
  have hm_y0 : π < ∫ θ in (0 : ℝ)..(2 * π), (b₁₀ + √2 * |y₀ θ| ^ (1 / 2 : ℝ)) := by
    have hy0_lt2 : y 0 ∈ Iio (-2 : ℝ) := lt_of_le_of_lt hy0_mem.2 hρb_lt
    have hgt := hm_P_gt (y 0) hy0_lt2
    rw [abelM1_eq_zoneMeanDrift_add (2 * π) 1 P₁ Qtilde₁P (1 / 2)
      (Or.inl (by rwa [reducedNegComponent_def]))] at hgt
    have hP_d : zoneMeanDrift (2 * π) 1 P₁ = ∫ θ in (0 : ℝ)..(2 * π), b₁₀ := by
      rw [zoneMeanDrift_apply, intervalIntegral.integral_same, add_zero]
      exact intervalIntegral.integral_congr fun θ _ ↦ hevP1 θ
    have hQ_i : (∫ θ in (0 : ℝ)..(2 * π),
          Qtilde₁P.evalPlus 1 θ * |1 + y 0 - cos θ| ^ (1 / 2 : ℝ)) =
        ∫ θ in (0 : ℝ)..(2 * π), √2 * |y₀ θ| ^ (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        rw [TwoZoneTrigCoeffs.scale_evalPlus, hscP, hevQ1 θ]; dsimp only [y₀]; ring
    rw [hP_d, intervalIntegral.integral_same, add_zero, hQ_i] at hgt
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ b₁₀) volume 0 (2 * π) := intervalIntegrable_const
    have hc2 : IntervalIntegrable (fun θ ↦ √2 * |y₀ θ| ^ (1 / 2 : ℝ)) volume 0 (2 * π) :=
      ((continuous_const.mul ((continuous_abs_one_add_sub_cos_rpow
        (Or.inl (by rwa [reducedNegComponent_def])) (1 / 2)))).congr fun θ ↦ by
          dsimp only [y₀]; rfl).intervalIntegrable 0 (2 * π)
    rw [← intervalIntegral.integral_add hc1 hc2] at hgt
    exact hgt
  have hi1 : IntervalIntegrable (fun θ ↦ b₁₀ + √2 * |y₀ θ| ^ (1 / 2 : ℝ)) volume 0 (2 * π) := by
    have hy0_lt2 : y 0 ∈ reducedNegComponent := by
      rw [reducedNegComponent_def]; exact lt_of_le_of_lt hy0_mem.2 hρb_lt
    exact (continuous_const.add (continuous_const.mul
      ((continuous_abs_one_add_sub_cos_rpow (Or.inl hy0_lt2) (1 / 2)).congr
        fun _ ↦ rfl))).intervalIntegrable 0 (2 * π)
  have hi2 : IntervalIntegrable (fun θ ↦ b₁₀ + √2 * |y θ| ^ (1 / 2 : ℝ)) volume 0 (2 * π) := by
    have hc : ContinuousOn (fun θ ↦ b₁₀ + √2 * |y θ| ^ (1 / 2 : ℝ)) (Icc 0 (2 * π)) :=
      continuousOn_const.add (continuousOn_const.mul ((hy_cont.abs).rpow_const fun _ _ ↦
        Or.inr (by norm_num)))
    exact hc.intervalIntegrable_of_Icc (by positivity)
  have hdiff_int : π < ∫ θ in (0 : ℝ)..(2 * π),
      √2 * (|y₀ θ| ^ (1 / 2 : ℝ) - |y θ| ^ (1 / 2 : ℝ)) := by
    have heq : (fun θ ↦ √2 * (|y₀ θ| ^ (1 / 2 : ℝ) - |y θ| ^ (1 / 2 : ℝ))) =
        fun θ ↦ (b₁₀ + √2 * |y₀ θ| ^ (1 / 2 : ℝ)) - (b₁₀ + √2 * |y θ| ^ (1 / 2 : ℝ)) := by
      ext θ; ring
    rw [heq, intervalIntegral.integral_sub hi1 hi2, hfull_int, sub_zero]
    exact hm_y0
  have hpt_bd : ∀ θ ∈ Icc 0 (2 * π),
      ‖√2 * (|y₀ θ| ^ (1 / 2 : ℝ) - |y θ| ^ (1 / 2 : ℝ))‖ ≤
        √2 * (L₁ * (2 * π * (|ε| * M_bd))) := by
    intro θ hθ
    have hy0_hi : y₀ θ ≤ ρb + 2 := by
      dsimp only [y₀]; linarith only [hy0_mem.2, Real.neg_one_le_cos θ]
    have hr₀_le : r₀ ≤ -(ρb + 2) / 4 := min_le_right (1 / 2 : ℝ) (-(ρb + 2) / 4)
    have hy0_neg : 4 * r₀ ≤ -y₀ θ := by linarith only [hy0_hi, hr₀_le]
    have hy_neg : r₀ ≤ -y θ := by
      have hlt := (abs_lt.mp (hS_bd θ hθ)).2
      linarith only [hy0_neg, hlt, hr₀]
    have hu_ge : r₀ ≤ -y₀ θ := by linarith only [hy0_neg, hr₀]
    have hy0_lt0 : y₀ θ < 0 := by linarith only [hu_ge, hr₀]
    have hy_lt0 : y θ < 0 := by linarith only [hy_neg, hr₀]
    have hr1 : |y₀ θ| ^ (1 / 2 : ℝ) = √(-y₀ θ) := by
      rw [abs_of_neg hy0_lt0, Real.sqrt_eq_rpow]
    have hr2 : |y θ| ^ (1 / 2 : ℝ) = √(-y θ) := by
      rw [abs_of_neg hy_lt0, Real.sqrt_eq_rpow]
    have hden : 2 * √r₀ ≤ √(-y₀ θ) + √(-y θ) := by
      have hsq1 := Real.sqrt_le_sqrt hu_ge
      have hsq2 := Real.sqrt_le_sqrt hy_neg
      linarith only [hsq1, hsq2]
    have hsq_id : (√(-y₀ θ) - √(-y θ)) * (√(-y₀ θ) + √(-y θ)) = -(y₀ θ - y θ) := by
      have h1 : √(-y₀ θ) ^ 2 = -y₀ θ := Real.sq_sqrt (by linarith only [hu_ge, hr₀])
      have h2 : √(-y θ) ^ 2 = -y θ := Real.sq_sqrt (by linarith only [hy_neg, hr₀])
      calc (√(-y₀ θ) - √(-y θ)) * (√(-y₀ θ) + √(-y θ))
          = √(-y₀ θ) ^ 2 - √(-y θ) ^ 2 := by ring
        _ = -y₀ θ - -y θ := by rw [h1, h2]
        _ = -(y₀ θ - y θ) := by ring
    have hdiv : |√(-y₀ θ) - √(-y θ)| ≤ L₁ * |y θ - y₀ θ| := by
      have hpos_1 : 0 < √(-y₀ θ) := Real.sqrt_pos.mpr (by linarith only [hu_ge, hr₀])
      have hpos_2 : 0 ≤ √(-y θ) := Real.sqrt_nonneg _
      have hpos_s : 0 < √(-y₀ θ) + √(-y θ) := by linarith only [hpos_1, hpos_2]
      have hnum : |√(-y₀ θ) - √(-y θ)| * (√(-y₀ θ) + √(-y θ)) = |y θ - y₀ θ| := by
        rw [← abs_of_pos hpos_s, ← abs_mul, hsq_id, show -(y₀ θ - y θ) = y θ - y₀ θ by ring]
      calc |√(-y₀ θ) - √(-y θ)|
          = |y θ - y₀ θ| / (√(-y₀ θ) + √(-y θ)) := by
              rw [eq_div_iff hpos_s.ne']; exact hnum
        _ ≤ |y θ - y₀ θ| / (2 * √r₀) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
        _ = L₁ * |y θ - y₀ θ| := by dsimp only [L₁]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
      hr1, hr2]
    exact mul_le_mul_of_nonneg_left
      (hdiv.trans (mul_le_mul_of_nonneg_left (hy_diff_bd θ hθ) hL₁.le)) (by positivity)
  have hint_bd : ‖∫ θ in (0 : ℝ)..(2 * π),
        √2 * (|y₀ θ| ^ (1 / 2 : ℝ) - |y θ| ^ (1 / 2 : ℝ))‖ ≤
      (2 * π - 0) * (√2 * (L₁ * (2 * π * (|ε| * M_bd)))) := by
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (C := √2 * (L₁ * (2 * π * (|ε| * M_bd)))) fun θ hθ ↦ by
        rw [uIoc_of_le (show (0 : ℝ) ≤ 2 * π by linarith only [Real.pi_pos])] at hθ
        exact hpt_bd θ ⟨hθ.1.le, hθ.2⟩
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hni
    linarith only [hni]
  have hε_abs : |ε| < δ := by
    rw [abs_lt]; exact ⟨by linarith only [hε.1], by linarith only [hε.2]⟩
  have hε_le : |ε| ≤ 1 / (4 * (2 * π * √2 * L₁ * (2 * π * M_bd + 1) + 1)) :=
    hε_abs.le.trans (min_le_right _ _)
  have hnum_le : ‖∫ θ in (0 : ℝ)..(2 * π),
      √2 * (|y₀ θ| ^ (1 / 2 : ℝ) - |y θ| ^ (1 / 2 : ℝ))‖ ≤ 1 / 4 := by
    have h1 : (2 * π - 0) * (√2 * (L₁ * (2 * π * (|ε| * M_bd)))) ≤
        (2 * π * √2 * L₁ * (2 * π * M_bd + 1)) * |ε| := by
      have hfac : (2 * π - 0) * (√2 * (L₁ * (2 * π * (|ε| * M_bd)))) =
          (2 * π * √2 * L₁ * |ε|) * (2 * π * M_bd) := by ring
      have hfac' : (2 * π * √2 * L₁ * (2 * π * M_bd + 1)) * |ε| =
          (2 * π * √2 * L₁ * |ε|) * (2 * π * M_bd + 1) := by ring
      rw [hfac, hfac']
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 * π * √2 * L₁ * (2 * π * M_bd + 1)) * |ε| ≤ 1 / 4 := by
      have hpos_d : 0 < 4 * (2 * π * √2 * L₁ * (2 * π * M_bd + 1) + 1) := by positivity
      have hm := mul_le_mul_of_nonneg_left hε_le
        (by positivity : 0 ≤ 2 * π * √2 * L₁ * (2 * π * M_bd + 1))
      refine hm.trans ?_
      rw [mul_one_div, div_le_div_iff₀ hpos_d (by norm_num)]
      linarith only [Real.pi_pos, hL₁, hM_bd, Real.sqrt_nonneg (2 : ℝ)]
    exact hint_bd.trans (h1.trans h2)
  have hval_lt : ∫ θ in (0 : ℝ)..(2 * π),
      √2 * (|y₀ θ| ^ (1 / 2 : ℝ) - |y θ| ^ (1 / 2 : ℝ)) ≤ 1 / 4 :=
    (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
  linarith only [hdiff_int, hval_lt, Real.two_le_pi]

/-- On `(p, q) = (3, 2)` (`Odd p`, `Even q`, `ValidExponents 3 2`, `alpha 3 2 = 1/2`) with `m = 1`
and `θ₁ = 2π`, choosing `Q₁ = 1` and `P₁ = √2 · C₀^{[0,π]}(-3, 1/2) / π` yields a single simple
zero `ρ = -3 ∈ Iio (-2)` on the negative branch (`σ = -1`) which bifurcates to an isolated
negative periodic limit cycle of `(equa1)`, while on the positive branch (`σ = 1`) the Melnikov
function satisfies `π < M₁⁺(ρ)` on all of `Iio (-2)` and no periodic orbit exists on any compact
subinterval `[a, b] ⊆ (0, abelThreshold 3)` for sufficiently small `ε ≠ 0`. -/
theorem errata_parity_doubling_counterexample :
    let b₁₀ : ℝ := √2 * integCos 0 0 π (-3) (1 / 2) / π
    let P₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 0 then b₁₀ else 0, fun k ↦ if k = 0 then b₁₀ else 0⟩
    let Q₁ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
      fun k ↦ if k = 0 then 1 else 0, fun k ↦ if k = 0 then 1 else 0⟩
    let Qtilde₁M := Q₁.scale (branchScale 3 2 (-1))
    let Qtilde₁P := Q₁.scale (branchScale 3 2 1)
    let zeroC : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
    ValidExponents 3 2 ∧ Odd (3 : ℤ) ∧ Even (2 : ℤ) ∧ alpha 3 2 = 1 / 2 ∧
      abelThreshold 3 = 1 / 2 ∧ reducedAnnulus 3 = Iio (-2) ∧
      P₁.ZonesAgree 1 ∧ Q₁.ZonesAgree 1 ∧
      branchScale 3 2 (-1) = -√2 ∧ branchScale 3 2 1 = √2 ∧
      abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2) (-3) = 0 ∧
      0 < deriv (abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2)) (-3) ∧
      (∀ ρ ∈ Iio (-2 : ℝ), abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2) ρ = 0 ↔ ρ = -3) ∧
      (∃ (δ : ℝ) (x₀ : ℝ → ℝ), 0 < δ ∧ x₀ 0 = reducedToAbel 3 (-1) (-3) ∧ ContinuousAt x₀ 0 ∧
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 → x₀ ε < 0 ∧
          ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
            (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
            (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) (x₀ ε) ∧
          ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
            (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
            (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) x ∧
            x 0 = x₀ ε ∧ ∀ θ ∈ Icc 0 (2 * π), x θ ∈ Iio 0) ∧
      (∀ ρ ∈ Iio (-2 : ℝ), π < abelM1 (2 * π) 1 P₁ Qtilde₁P (1 / 2) ρ) ∧
      (∀ ρ ∈ Iio (-2 : ℝ), abelM1 (2 * π) 1 P₁ Qtilde₁P (1 / 2) ρ ≠ 0) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < abelThreshold 3 → ∃ δ > 0,
        ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 → ¬ ∃ x : ℝ → ℝ,
          ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
            (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
            (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) x ∧
            x 0 ∈ Icc a b) := by
  intro b₁₀ P₁ Q₁ Qtilde₁M Qtilde₁P zeroC
  have hval : ValidExponents 3 2 := by
    rw [validExponents_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun n _ h ↦ ?_⟩
    have h1 : ((2 : ℤ) - 1 : ℝ) / ((3 : ℤ) - 1 : ℝ) = 1 / 2 := by norm_num
    rw [h1] at h
    have h2 : (1 : ℝ) = 2 * (n : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  have hodd3 : Odd (3 : ℤ) := ⟨1, by norm_num⟩
  have heven2 : Even (2 : ℤ) := ⟨1, by norm_num⟩
  have hal : alpha 3 2 = 1 / 2 := by rw [alpha_apply]; norm_num
  have hth : abelThreshold 3 = 1 / 2 := by
    rw [abelThreshold_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (1 : ℤ) < 3) h)]
    have h4 : (2 * ((3 : ℤ) : ℝ) - 2) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, show (1 : ℝ) / (1 - ((3 : ℤ) : ℝ)) = (-1 / 2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hann : reducedAnnulus 3 = Iio (-2) := by
    rw [reducedAnnulus_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (1 : ℤ) < 3) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hodd3 h), reducedNegComponent_def]
  have hP1_ag : P₁.ZonesAgree 1 := (TwoZoneTrigCoeffs.zonesAgree_iff 1 P₁).mpr fun k _ ↦ by
    simp [P₁]
  have hQ1_ag : Q₁.ZonesAgree 1 := (TwoZoneTrigCoeffs.zonesAgree_iff 1 Q₁).mpr fun k _ ↦ by
    simp [Q₁]
  have hQ1_ag' := (TwoZoneTrigCoeffs.zonesAgree_iff 1 Q₁).mp hQ1_ag
  have hQM_ag : Qtilde₁M.ZonesAgree 1 := (TwoZoneTrigCoeffs.zonesAgree_iff 1 Qtilde₁M).mpr
    fun k hk ↦ ⟨by simp [Qtilde₁M, (hQ1_ag' k hk).1], by simp [Qtilde₁M, (hQ1_ag' k hk).2]⟩
  have hQP_ag : Qtilde₁P.ZonesAgree 1 := (TwoZoneTrigCoeffs.zonesAgree_iff 1 Qtilde₁P).mpr
    fun k hk ↦ ⟨by simp [Qtilde₁P, (hQ1_ag' k hk).1], by simp [Qtilde₁P, (hQ1_ag' k hk).2]⟩
  have hscM : branchScale 3 2 (-1) = -√2 := by
    rw [branchScale_apply, hal, show (2 : ℤ) - 3 = -1 by norm_num,
      show |1 - ((3 : ℤ) : ℝ)| = 2 by norm_num, Real.sqrt_eq_rpow]
    norm_num
  have hscP : branchScale 3 2 1 = √2 := by
    rw [branchScale_apply, hal, show (2 : ℤ) - 3 = -1 by norm_num,
      show |1 - ((3 : ℤ) : ℝ)| = 2 by norm_num, Real.sqrt_eq_rpow]
    norm_num
  have hm_M_eq : ∀ {ρ : ℝ}, ρ ∈ Iio (-2 : ℝ) →
      abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2) ρ =
        2 * √2 * (integCos 0 0 π (-3) (1 / 2) - integCos 0 0 π ρ (1 / 2)) := by
    intro ρ hρ
    have hρu : ρ ∈ reducedNegComponent ∪ reducedPosComponent :=
      Or.inl (by rwa [reducedNegComponent_def])
    rw [prop1_case3_two_pi_of_zonesAgree 1 hP1_ag Qtilde₁M (1 / 2) hρu,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hpi0 : π ≠ 0 := Real.pi_pos.ne'
    have hQb0 : Qtilde₁M.bP 0 = -√2 := by
      simp only [Qtilde₁M, TwoZoneTrigCoeffs.scale_bP, hscM, Q₁]
      norm_num
    have hQb1 : Qtilde₁M.bP 1 = 0 := by
      simp only [Qtilde₁M, TwoZoneTrigCoeffs.scale_bP, Q₁]
      norm_num
    have hPb0 : P₁.bP 0 = b₁₀ := by simp [P₁]
    rw [hQb0, hQb1, hPb0]
    dsimp only [b₁₀]
    field_simp [hpi0]
    ring
  have hm_P_eq : ∀ {ρ : ℝ}, ρ ∈ Iio (-2 : ℝ) →
      abelM1 (2 * π) 1 P₁ Qtilde₁P (1 / 2) ρ =
        2 * √2 * (integCos 0 0 π (-3) (1 / 2) + integCos 0 0 π ρ (1 / 2)) := by
    intro ρ hρ
    have hρu : ρ ∈ reducedNegComponent ∪ reducedPosComponent :=
      Or.inl (by rwa [reducedNegComponent_def])
    rw [prop1_case3_two_pi_of_zonesAgree 1 hP1_ag Qtilde₁P (1 / 2) hρu,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hpi0 : π ≠ 0 := Real.pi_pos.ne'
    have hQb0 : Qtilde₁P.bP 0 = √2 := by
      simp only [Qtilde₁P, TwoZoneTrigCoeffs.scale_bP, hscP, Q₁]
      norm_num
    have hQb1 : Qtilde₁P.bP 1 = 0 := by
      simp only [Qtilde₁P, TwoZoneTrigCoeffs.scale_bP, Q₁]
      norm_num
    have hPb0 : P₁.bP 0 = b₁₀ := by simp [P₁]
    rw [hQb0, hQb1, hPb0]
    dsimp only [b₁₀]
    field_simp [hpi0]
    ring
  have hC_anti : StrictAntiOn (fun ρ : ℝ ↦ integCos 0 0 π ρ (1 / 2)) (Iio (-2 : ℝ)) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ h12
    have hρ1m : ρ₁ ∈ reducedNegComponent ∪ reducedPosComponent :=
      Or.inl (by rwa [reducedNegComponent_def])
    have hρ2m : ρ₂ ∈ reducedNegComponent ∪ reducedPosComponent :=
      Or.inl (by rwa [reducedNegComponent_def])
    have hpos : 0 < ∫ θ in (0 : ℝ)..π,
        cos ((0 : ℕ) * θ) * |1 + ρ₁ - cos θ| ^ (1 / 2 : ℝ) -
          cos ((0 : ℕ) * θ) * |1 + ρ₂ - cos θ| ^ (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_pos Real.pi_pos ?_ (fun θ _ ↦ ?_) ⟨0, ⟨le_rfl,
        Real.pi_pos.le⟩, ?_⟩
      · exact ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (continuous_abs_one_add_sub_cos_rpow hρ1m (1 / 2))).sub
          ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (continuous_abs_one_add_sub_cos_rpow hρ2m (1 / 2))) |>.continuousOn
      · have h1 : 1 + ρ₂ - cos θ < 0 := by linarith [Real.neg_one_le_cos θ, mem_Iio.mp hρ₂]
        have hlt : |1 + ρ₂ - cos θ| < |1 + ρ₁ - cos θ| := by
          have h1' : 1 + ρ₁ - cos θ < 0 := by linarith
          rw [abs_of_neg h1, abs_of_neg h1']; linarith
        have hr : |1 + ρ₂ - cos θ| ^ (1 / 2 : ℝ) ≤ |1 + ρ₁ - cos θ| ^ (1 / 2 : ℝ) :=
          (Real.rpow_lt_rpow (abs_nonneg _) hlt (by norm_num)).le
        simp only [Nat.cast_zero, zero_mul, cos_zero, one_mul, sub_nonneg]; exact hr
      · have h1 : 1 + ρ₂ - cos 0 < 0 := by linarith [Real.cos_zero, mem_Iio.mp hρ₂]
        have hlt : |1 + ρ₂ - cos 0| < |1 + ρ₁ - cos 0| := by
          have h1' : 1 + ρ₁ - cos 0 < 0 := by linarith
          rw [abs_of_neg h1, abs_of_neg h1']; linarith
        rw [Real.cos_zero] at hlt
        simp only [Nat.cast_zero, zero_mul, cos_zero, one_mul, sub_pos]
        exact Real.rpow_lt_rpow (abs_nonneg _) hlt (by norm_num)
    rw [intervalIntegral.integral_sub (intervalIntegrable_integCos 0 0 π hρ1m (1 / 2))
      (intervalIntegrable_integCos 0 0 π hρ2m (1 / 2))] at hpos
    simp only [integCos_apply]; linarith
  have hm_M_zero : abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2) (-3) = 0 := by
    rw [hm_M_eq (by norm_num), sub_self, mul_zero]
  have hm_M_iff : ∀ ρ ∈ Iio (-2 : ℝ),
      abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2) ρ = 0 ↔ ρ = -3 := fun ρ hρ ↦ by
    rw [hm_M_eq hρ]
    constructor
    · intro h0
      have hsub : integCos 0 0 π (-3) (1 / 2) - integCos 0 0 π ρ (1 / 2) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (by positivity)
      exact (hC_anti.injOn hρ (by norm_num : (-3 : ℝ) ∈ Iio (-2)) (sub_eq_zero.mp hsub).symm)
    · rintro rfl; ring
  have hbeta : ∀ j : ℕ, (1 / 2 : ℝ) ≠ j := fun j h ↦ by
    have h2 : (1 : ℝ) = 2 * (j : ℝ) := by linarith
    have h2n : (1 : ℕ) = 2 * j := by exact_mod_cast h2
    omega
  have hW_cos : Real.HasNonvanishingWronskiansOn
      (Fin.cons (fun _ ↦ 1) (prop35TupleCos 0 (1 / 2))) reducedNegComponent :=
    prop3_5_i_cos_cons_one 0 hbeta (Or.inl rfl)
  have hC_deriv_lt : deriv (fun ρ : ℝ ↦ integCos 0 0 π ρ (1 / 2)) (-3) < 0 := by
    have hC_cd : ContDiffAt ℝ 1 (fun ρ : ℝ ↦ integCos 0 0 π ρ (1 / 2)) (-3) := by
      have hcd := hW_cos.1 1 (-3) (by rw [reducedNegComponent_def]; norm_num)
      refine (hcd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (2 - 1 : ℕ))).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun ρ ↦ by
        change integCos 0 0 π ρ (1 / 2) = prop35TupleCos 0 (1 / 2) 0 ρ
        rw [prop35TupleCos_apply]; rfl
    have hC_diff : DifferentiableAt ℝ (fun ρ : ℝ ↦ integCos 0 0 π ρ (1 / 2)) (-3) :=
      hC_cd.differentiableAt one_ne_zero
    have hle : deriv (fun ρ : ℝ ↦ integCos 0 0 π ρ (1 / 2)) (-3) ≤ 0 := by
      have hnebot : (𝓝[Ioi (-3 : ℝ) \ {-3}] (-3)).NeBot := by
        rw [show (Ioi (-3 : ℝ) \ {-3}) = Ioi (-3 : ℝ) by
          ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne'⟩⟩]
        infer_instance
      have ht := hasDerivWithinAt_iff_tendsto_slope.mp
        (hC_diff.hasDerivAt.hasDerivWithinAt (s := Ioi (-3)))
      refine le_of_tendsto ht ?_
      have hmem : Ioi (-3 : ℝ) ∩ Iio (-2) ∈ 𝓝[Ioi (-3) \ {-3}] (-3) := by
        rw [show (Ioi (-3 : ℝ) \ {-3}) = Ioi (-3 : ℝ) by
          ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne'⟩⟩]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num : (-3 : ℝ) < -2))
      filter_upwards [hmem] with y hy
      have hy_gt : -3 < y := hy.1
      have hy_lt : y < -2 := hy.2
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hC_anti (by norm_num) hy_lt hy_gt).le) (sub_nonneg.mpr hy_gt.le)
    have hne : deriv (fun ρ : ℝ ↦ integCos 0 0 π ρ (1 / 2)) (-3) ≠ 0 := by
      have hw := hW_cos.2 2 (by norm_num) (-3) (by rw [reducedNegComponent_def]; norm_num)
      let fcos : Fin 2 → ℝ → ℝ := Fin.cons (fun _ ↦ 1) (prop35TupleCos 0 (1 / 2))
      have htake : (fun i : Fin 2 ↦ fcos ⟨i.1, lt_of_lt_of_le i.2 (by norm_num)⟩) =
          ![fun _ ↦ 1, fun ρ : ℝ ↦ integCos 0 0 π ρ (1 / 2)] := by
        funext i ρ
        fin_cases i
        · rfl
        · have h1 : fcos 1 ρ = integCos 0 0 π ρ (1 / 2) := by
            simp only [fcos, Fin.cons_one, prop35TupleCos_apply, Fin.val_zero]
          exact h1
      change Real.smoothWronskian (fun i : Fin 2 ↦ fcos ⟨i.1, lt_of_lt_of_le i.2 (by norm_num)⟩)
        (-3) ≠ 0 at hw
      rw [htake, Real.smoothWronskian_two] at hw
      simpa using hw
    exact lt_of_le_of_ne hle hne
  have hm_M_deriv_pos : 0 < deriv (abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2)) (-3) := by
    have hC_cd : ContDiffAt ℝ 1 (fun ρ : ℝ ↦ integCos 0 0 π ρ (1 / 2)) (-3) := by
      have hcd := hW_cos.1 1 (-3) (by rw [reducedNegComponent_def]; norm_num)
      refine (hcd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (2 - 1 : ℕ))).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun ρ ↦ by
        change integCos 0 0 π ρ (1 / 2) = prop35TupleCos 0 (1 / 2) 0 ρ
        rw [prop35TupleCos_apply]; rfl
    have hev : abelM1 (2 * π) 1 P₁ Qtilde₁M (1 / 2) =ᶠ[𝓝 (-3)]
        fun ρ ↦ 2 * √2 * (integCos 0 0 π (-3) (1 / 2) - integCos 0 0 π ρ (1 / 2)) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds (by norm_num : (-3 : ℝ) ∈ Iio (-2)))
        fun ρ hρ ↦ hm_M_eq hρ
    have hd := ((hC_cd.differentiableAt one_ne_zero).hasDerivAt.const_sub
      (integCos 0 0 π (-3) (1 / 2))).const_mul (2 * √2)
    rw [hev.deriv_eq, hd.deriv]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hcyc : ∃ (δ : ℝ) (x₀ : ℝ → ℝ), 0 < δ ∧ x₀ 0 = reducedToAbel 3 (-1) (-3) ∧
      ContinuousAt x₀ 0 ∧ ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 → x₀ ε < 0 ∧
        ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
          (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
          (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) (x₀ ε) ∧
        ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
          (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
          (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) x ∧
          x 0 = x₀ ε ∧ ∀ θ ∈ Icc 0 (2 * π), x θ ∈ Iio 0 :=
    errata32_neg_branch_cycle b₁₀ hm_M_zero hm_M_deriv_pos hscM hal
  have hC3_ge : π ≤ integCos 0 0 π (-3) (1 / 2) := by
    rw [integCos_apply]
    have hi1 : (∫ _ in (0 : ℝ)..π, (1 : ℝ)) = π := by simp
    have hint_c : IntervalIntegrable
        (fun θ ↦ cos ((0 : ℕ) * θ) * |1 + (-3 : ℝ) - cos θ| ^ (1 / 2 : ℝ)) volume 0 π :=
      intervalIntegrable_integCos 0 0 π (Or.inl (by rw [reducedNegComponent_def]; norm_num)) (1 / 2)
    have hle := intervalIntegral.integral_mono_on Real.pi_pos.le
      (intervalIntegrable_const (c := (1 : ℝ))) hint_c fun θ _ ↦ ?_
    · rw [hi1] at hle; exact hle
    · have hcos1 : 1 ≤ 2 + cos θ := by linarith [Real.neg_one_le_cos θ]
      have habs : |1 + (-3 : ℝ) - cos θ| = 2 + cos θ := by
        rw [show 1 + (-3 : ℝ) - cos θ = -(2 + cos θ) by ring, abs_neg, abs_of_pos (by linarith)]
      simp only [Nat.cast_zero, zero_mul, cos_zero, one_mul, habs]
      exact Real.one_le_rpow hcos1 (by norm_num)
  have hm_P_gt : ∀ ρ ∈ Iio (-2 : ℝ), π < abelM1 (2 * π) 1 P₁ Qtilde₁P (1 / 2) ρ := by
    intro ρ hρ
    rw [hm_P_eq hρ]
    have hC_pos : 0 < integCos 0 0 π ρ (1 / 2) := by
      rw [integCos_apply]
      refine intervalIntegral.integral_pos Real.pi_pos ?_ (fun θ _ ↦ ?_) ⟨0, ⟨le_rfl,
        Real.pi_pos.le⟩, ?_⟩
      · simpa only [Nat.cast_zero, zero_mul, cos_zero, one_mul] using
          (continuous_abs_one_add_sub_cos_rpow (Or.inl (by rwa [reducedNegComponent_def]))
            (1 / 2)).continuousOn
      · simp only [Nat.cast_zero, zero_mul, cos_zero, one_mul]
        exact Real.rpow_nonneg (abs_nonneg _) _
      · have hne : 1 + ρ - cos 0 ≠ 0 := by linarith [Real.cos_zero, mem_Iio.mp hρ]
        have hr := Real.rpow_pos_of_pos (abs_pos.mpr hne) (1 / 2 : ℝ)
        simpa using hr
    have hsq2 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [Real.pi_pos]
  have hm_P_ne : ∀ ρ ∈ Iio (-2 : ℝ), abelM1 (2 * π) 1 P₁ Qtilde₁P (1 / 2) ρ ≠ 0 :=
    fun ρ hρ h0 ↦ by linarith [Real.pi_pos, hm_P_gt ρ hρ]
  have hno_pos : ∀ a b : ℝ, 0 < a → a ≤ b → b < abelThreshold 3 → ∃ δ > 0,
      ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 → ¬ ∃ x : ℝ → ℝ,
        ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
          (abelZonePlus 1 3 2 P₁ zeroC Q₁ zeroC ε)
          (abelZoneMinus 1 3 2 P₁ zeroC Q₁ zeroC ε) x ∧
          x 0 ∈ Icc a b :=
    errata32_pos_branch_no_orbit b₁₀ hm_P_gt hscP hal hth
  refine ⟨hval, hodd3, heven2, hal, hth, hann, hP1_ag, hQ1_ag, hscM, hscP, hm_M_zero,
    hm_M_deriv_pos, hm_M_iff, hcyc, hm_P_gt, hm_P_ne, hno_pos⟩

theorem errata_parity_doubling_repair {p q : ℤ} (hp1 : p ≠ 1) (hp_odd : Odd p)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioc 0 (2 * π)) (m : ℕ) (P₁ P₂ Q₁ Q₂ : TwoZoneTrigCoeffs) :
    let Qtilde₁P := Q₁.scale (branchScale p q 1)
    let Qtilde₁M := Q₁.scale (branchScale p q (-1))
    let Qtilde₂P := Q₂.scale (branchScale p q 1)
    let Qtilde₂M := Q₂.scale (branchScale p q (-1))
    reducedComponentOfBranch p (-1) = reducedComponentOfBranch p 1 ∧
      ((Even (q - p) ∨ (Odd (q - p) ∧ zoneMeanDrift θ₁ m P₁ = 0)) →
        ∃ s ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ ρ ∈ reducedComponentOfBranch p 1,
          abelM1 θ₁ m P₁ Qtilde₁M (alpha p q) ρ =
            s * abelM1 θ₁ m P₁ Qtilde₁P (alpha p q) ρ ∧
          (abelM1 θ₁ m P₁ Qtilde₁M (alpha p q) ρ = 0 ↔
            abelM1 θ₁ m P₁ Qtilde₁P (alpha p q) ρ = 0) ∧
          (deriv (abelM1 θ₁ m P₁ Qtilde₁M (alpha p q)) ρ = 0 ↔
            deriv (abelM1 θ₁ m P₁ Qtilde₁P (alpha p q)) ρ = 0)) ∧
      ((Even (q - p) ∨ (Odd (q - p) ∧ IsQtildeOddShift m θ₁ Qtilde₁P ∧
          zoneMeanDrift θ₁ m P₂ = 0)) →
        ∃ s ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ ρ ∈ reducedComponentOfBranch p 1,
          abelM2 θ₁ m P₁ P₂ Qtilde₁M Qtilde₂M (alpha p q) ρ =
            s * abelM2 θ₁ m P₁ P₂ Qtilde₁P Qtilde₂P (alpha p q) ρ ∧
          (abelM2 θ₁ m P₁ P₂ Qtilde₁M Qtilde₂M (alpha p q) ρ = 0 ↔
            abelM2 θ₁ m P₁ P₂ Qtilde₁P Qtilde₂P (alpha p q) ρ = 0) ∧
          (deriv (abelM2 θ₁ m P₁ P₂ Qtilde₁M Qtilde₂M (alpha p q)) ρ = 0 ↔
            deriv (abelM2 θ₁ m P₁ P₂ Qtilde₁P Qtilde₂P (alpha p q)) ρ = 0)) := by
  intro Qtilde₁P Qtilde₁M Qtilde₂P Qtilde₂M
  have hev1p : Even (1 - p) := by obtain ⟨k, rfl⟩ := hp_odd; exact ⟨-k, by omega⟩
  have hcomp : reducedComponentOfBranch p (-1) = reducedComponentOfBranch p 1 := by
    rw [reducedComponentOfBranch_def, reducedComponentOfBranch_def,
      hev1p.neg_one_zpow, one_zpow]
  have hC_sub : reducedComponentOfBranch p 1 ⊆ reducedNegComponent ∪ reducedPosComponent := by
    rw [reducedComponentOfBranch_def]
    split_ifs
    · exact subset_union_right
    · exact subset_union_left
  have hC_open : IsOpen (reducedComponentOfBranch p 1) := by
    rw [reducedComponentOfBranch_def]
    split_ifs
    · rw [reducedPosComponent_def]; exact isOpen_Ioi
    · rw [reducedNegComponent_def]; exact isOpen_Iio
  have hderiv_iff : ∀ {f g : ℝ → ℝ} {s : ℝ}, s ∈ ({(1 : ℝ), -1} : Set ℝ) →
      (∀ ρ ∈ reducedComponentOfBranch p 1, f ρ = s * g ρ) →
      ∀ ρ ∈ reducedComponentOfBranch p 1, deriv f ρ = 0 ↔ deriv g ρ = 0 := by
    intro f g s hs heq ρ hρ
    rcases hs with rfl | rfl
    · have hev : f =ᶠ[𝓝 ρ] g :=
        Filter.eventually_of_mem (hC_open.mem_nhds hρ) fun t ht ↦ by rw [heq t ht, one_mul]
      rw [hev.deriv_eq]
    · have hev : f =ᶠ[𝓝 ρ] fun t ↦ -g t :=
        Filter.eventually_of_mem (hC_open.mem_nhds hρ) fun t ht ↦ by rw [heq t ht, neg_one_mul]
      rw [hev.deriv_eq, deriv.fun_neg, neg_eq_zero]
  have hscale_odd : ∀ (ho : Odd (q - p)) (Q : TwoZoneTrigCoeffs),
      Q.scale (branchScale p q (-1)) = Q.scale (-branchScale p q 1) := fun ho Q ↦ by
    congr 1
    rw [branchScale_apply, branchScale_apply, ho.neg_one_zpow, one_zpow]
    ring
  refine ⟨hcomp, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rcases h1 with he | ⟨ho, hdrift⟩
    · have hQ : Qtilde₁M = Qtilde₁P := by
        dsimp only [Qtilde₁M, Qtilde₁P]; rw [branchScale_neg_of_even_sub he]
      refine ⟨1, Or.inl rfl, fun ρ _ ↦ ?_⟩
      rw [hQ, one_mul]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
    · have hQ : Qtilde₁M = Q₁.scale (-branchScale p q 1) := hscale_odd ho Q₁
      have heq : ∀ ρ ∈ reducedComponentOfBranch p 1,
          abelM1 θ₁ m P₁ Qtilde₁M (alpha p q) ρ =
            -1 * abelM1 θ₁ m P₁ Qtilde₁P (alpha p q) ρ := fun ρ hρ ↦ by
        have hρu := hC_sub hρ
        rw [abelM1_eq_zoneMeanDrift_add θ₁ m P₁ Qtilde₁M (alpha p q) hρu,
          abelM1_eq_zoneMeanDrift_add θ₁ m P₁ Qtilde₁P (alpha p q) hρu, hdrift, zero_add,
          zero_add, hQ]
        dsimp only [Qtilde₁P]
        simp only [TwoZoneTrigCoeffs.scale_evalPlus, TwoZoneTrigCoeffs.scale_evalMinus]
        have he1 : (∫ θ in (0 : ℝ)..θ₁, (-branchScale p q 1 * Q₁.evalPlus m θ) *
              |1 + ρ - cos θ| ^ alpha p q) =
            -(∫ θ in (0 : ℝ)..θ₁, (branchScale p q 1 * Q₁.evalPlus m θ) *
              |1 + ρ - cos θ| ^ alpha p q) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun θ _ ↦ by ring
        have he2 : (∫ θ in θ₁..(2 * π), (-branchScale p q 1 * Q₁.evalMinus m θ) *
              |1 + ρ - cos θ| ^ alpha p q) =
            -(∫ θ in θ₁..(2 * π), (branchScale p q 1 * Q₁.evalMinus m θ) *
              |1 + ρ - cos θ| ^ alpha p q) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun θ _ ↦ by ring
        rw [he1, he2]; ring
      refine ⟨-1, Or.inr rfl, fun ρ hρ ↦ ⟨heq ρ hρ, ?_, hderiv_iff (Or.inr rfl) heq ρ hρ⟩⟩
      rw [heq ρ hρ]
      simp only [neg_one_mul, neg_eq_zero]
  · rcases h2 with he | ⟨ho, hoddP, hdrift2⟩
    · have hQ1 : Qtilde₁M = Qtilde₁P := by
        dsimp only [Qtilde₁M, Qtilde₁P]; rw [branchScale_neg_of_even_sub he]
      have hQ2 : Qtilde₂M = Qtilde₂P := by
        dsimp only [Qtilde₂M, Qtilde₂P]; rw [branchScale_neg_of_even_sub he]
      refine ⟨1, Or.inl rfl, fun ρ _ ↦ ?_⟩
      rw [hQ1, hQ2, one_mul]; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
    · have hQ1 : Qtilde₁M = Q₁.scale (-branchScale p q 1) := hscale_odd ho Q₁
      have hQ2 : Qtilde₂M = Q₂.scale (-branchScale p q 1) := hscale_odd ho Q₂
      have hoddM : IsQtildeOddShift m θ₁ Qtilde₁M := by
        rw [isQtildeOddShift_iff] at hoddP ⊢
        rcases hoddP with ⟨h2pi, ha⟩ | ⟨hpi, h⟩
        · left; refine ⟨h2pi, fun k hk ↦ ?_⟩
          have hk0 : Q₁.bP k = 0 ∧ Q₁.bM k = 0 := by
            have := ha k hk
            dsimp only [Qtilde₁P] at this
            simp only [TwoZoneTrigCoeffs.scale_bP, TwoZoneTrigCoeffs.scale_bM, mul_eq_zero] at this
            exact ⟨this.1.resolve_left (branchScale_ne_zero hp1 (Or.inl rfl)),
              this.2.1.resolve_left (branchScale_ne_zero hp1 (Or.inl rfl))⟩
          have ha_eq : Q₁.aP k = Q₁.aM k := by
            have := (ha k hk).2.2
            dsimp only [Qtilde₁P] at this
            simp only [TwoZoneTrigCoeffs.scale_aP, TwoZoneTrigCoeffs.scale_aM] at this
            exact mul_left_cancel₀ (branchScale_ne_zero hp1 (Or.inl rfl)) this
          dsimp only [Qtilde₁M]
          simp [hk0.1, hk0.2, ha_eq]
        · right; refine ⟨hpi, fun k hk ↦ ⟨?_, ?_⟩⟩
          · have h1 := (h k hk).1
            dsimp only [Qtilde₁P] at h1
            simp only [TwoZoneTrigCoeffs.scale_bP, TwoZoneTrigCoeffs.scale_bM] at h1
            have hb_eq : Q₁.bP k = -Q₁.bM k := by
              have hne := @branchScale_ne_zero p q hp1 1 (Or.inl rfl)
              rw [← mul_neg] at h1
              exact mul_left_cancel₀ hne h1
            dsimp only [Qtilde₁M]
            simp [hb_eq]
          · have h1 := (h k hk).2
            dsimp only [Qtilde₁P] at h1
            simp only [TwoZoneTrigCoeffs.scale_aP, TwoZoneTrigCoeffs.scale_aM] at h1
            have ha_eq : Q₁.aP k = Q₁.aM k :=
              mul_left_cancel₀ (branchScale_ne_zero hp1 (Or.inl rfl)) h1
            dsimp only [Qtilde₁M]
            simp [ha_eq]
      have heq : ∀ ρ ∈ reducedComponentOfBranch p 1,
          abelM2 θ₁ m P₁ P₂ Qtilde₁M Qtilde₂M (alpha p q) ρ =
            -1 * abelM2 θ₁ m P₁ P₂ Qtilde₁P Qtilde₂P (alpha p q) ρ := fun ρ hρ ↦ by
        have hρu := hC_sub hρ
        rw [abelM2_eq_drift_add_signedI hθ₁ m P₁ P₂ hoddM (alpha p q) hρu,
          abelM2_eq_drift_add_signedI hθ₁ m P₁ P₂ hoddP (alpha p q) hρu,
          hdrift2, zero_add, zero_add]
        have hQ2_evalP : ∀ θ : ℝ, Qtilde₂M.evalPlus m θ = -Qtilde₂P.evalPlus m θ := fun θ ↦ by
          rw [hQ2, TwoZoneTrigCoeffs.scale_evalPlus, TwoZoneTrigCoeffs.scale_evalPlus]; ring
        have hQ2_evalM : ∀ θ : ℝ, Qtilde₂M.evalMinus m θ = -Qtilde₂P.evalMinus m θ := fun θ ↦ by
          rw [hQ2, TwoZoneTrigCoeffs.scale_evalMinus, TwoZoneTrigCoeffs.scale_evalMinus]; ring
        have hQ1_eval : ∀ θ : ℝ, Qtilde₁M.eval m θ₁ θ = -Qtilde₁P.eval m θ₁ θ := fun θ ↦ by
          rw [TwoZoneTrigCoeffs.eval_apply, TwoZoneTrigCoeffs.eval_apply, hQ1]
          dsimp only [Qtilde₁P]
          simp only [TwoZoneTrigCoeffs.scale_evalPlus, TwoZoneTrigCoeffs.scale_evalMinus]
          split_ifs <;> ring
        have hI : signedSecondOrderI θ₁ m P₁ Qtilde₁M (alpha p q) ρ =
            -signedSecondOrderI θ₁ m P₁ Qtilde₁P (alpha p q) ρ := by
          simp only [signedSecondOrderI_apply, hQ1_eval, neg_mul]
          exact intervalIntegral.integral_neg
        have hP1 : (∫ θ in (0 : ℝ)..θ₁, Qtilde₂M.evalPlus m θ * |1 + ρ - cos θ| ^ alpha p q) =
            -(∫ θ in (0 : ℝ)..θ₁, Qtilde₂P.evalPlus m θ * |1 + ρ - cos θ| ^ alpha p q) := by
          simp_rw [hQ2_evalP, neg_mul]; exact intervalIntegral.integral_neg
        have hP2 : (∫ θ in θ₁..(2 * π), Qtilde₂M.evalMinus m θ * |1 + ρ - cos θ| ^ alpha p q) =
            -(∫ θ in θ₁..(2 * π), Qtilde₂P.evalMinus m θ * |1 + ρ - cos θ| ^ alpha p q) := by
          simp_rw [hQ2_evalM, neg_mul]; exact intervalIntegral.integral_neg
        rw [hI, hP1, hP2]; ring
      refine ⟨-1, Or.inr rfl, fun ρ hρ ↦ ⟨heq ρ hρ, ?_, hderiv_iff (Or.inr rfl) heq ρ hρ⟩⟩
      rw [heq ρ hρ]
      simp only [neg_one_mul, neg_eq_zero]

end ParityDoublingErratum

end Papers.arxiv_2603_25149

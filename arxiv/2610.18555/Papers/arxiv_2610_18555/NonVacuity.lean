module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Haomin Bai, Zechao Li,
   "Last-Iterate Convergence of Clipped SGD with Linear Decay", arXiv:2610.18555 (v1),
   https://arxiv.org/abs/2610.18555v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2610_18555.Defs
public import Papers.arxiv_2610_18555.LowerBounds
public import TauCeti.Analysis.Convex.EffectiveDomain

import PaperLib.Statistics.Estimation.FrechetMean.GeometricMedian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2610_18555.CompositeConvergence
import Papers.arxiv_2610_18555.ProximalConvergence
import Papers.arxiv_2610_18555.SmoothConvergence

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2610.18555v1`)

Concrete non-degenerate joint satisfiability witnesses verifying that the standing and local
hypotheses of every stochastic convergence theorem and minimax lower bound in `arXiv:2610.18555v1`
are jointly inhabited on genuine objects (2-dimensional Hilbert space `EuclideanSpace ℝ (Fin 2)`,
nontrivial indicator regularizer on `closedBall 0 2`, nonsmooth norm objective `‖x‖`, symmetric
Bernoulli filtrations of finite horizon, active causal corruption `q = 1`, and a `Bernoulli(1/2)`
randomized query algorithm):

* `Papers.arxiv_2610_18555.smooth_convergence_nonvacuous`:
  Theorem 1 (`clipped_sgd_convergence`).
* `Papers.arxiv_2610_18555.corrupted_convergence_nonvacuous`:
  Theorem 4 (`corrupted_clipped_sgd_convergence`) and Corollary 1
  (`corrupted_clipped_sgd_budget_convergence`).
* `Papers.arxiv_2610_18555.nonsmooth_convergence_nonvacuous`:
  Theorem 2 (`prox_clipped_sgd_nonsmooth_convergence`).
* `Papers.arxiv_2610_18555.composite_convergence_nonvacuous`:
  Lemma 9 (`geometric_median_anchor_concentration`) and Theorem 3
  (`shifted_prox_clipped_sgd_composite_convergence`).
* `Papers.arxiv_2610_18555.lower_bounds_nonvacuous`:
  Propositions 1–3 (`smooth_oracle_lower_bound`, `nonsmooth_composite_oracle_lower_bound`,
  `corrupted_smooth_oracle_lower_bound`).

## Main declarations

* `Papers.arxiv_2610_18555.smooth_convergence_nonvacuous`
* `Papers.arxiv_2610_18555.corrupted_convergence_nonvacuous`
* `Papers.arxiv_2610_18555.nonsmooth_convergence_nonvacuous`
* `Papers.arxiv_2610_18555.composite_convergence_nonvacuous`
* `Papers.arxiv_2610_18555.lower_bounds_nonvacuous`

## Source correspondence

* Non-vacuity verification for `thm:main`, `thm:nonsmooth`, `lem:composite-anchor`,
  `thm:composite`, `thm:corrupt`, `cor:budget`, `prop:lower`, `prop:nonsmoothlower`, and
  `prop:corruptlower`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Metric PaperLib ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_18555

section Helpers

private abbrev Hilb2 : Type := EuclideanSpace ℝ (Fin 2)

private def e0 : Hilb2 := EuclideanSpace.single 0 (1 : ℝ)
private def e1 : Hilb2 := EuclideanSpace.single 1 (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0, PiLp.norm_single]

private lemma norm_e1 : ‖e1‖ = 1 := by
  simp [e1, PiLp.norm_single]

private lemma convexOn_half_norm_sq :
    ConvexOn ℝ Set.univ (fun x : Hilb2 ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpol : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    have ha1 : a = 1 - b := by linarith
    rw [ha1]
    simp only [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y]
    ring
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma convexOn_norm_univ :
    ConvexOn ℝ Set.univ (fun x : Hilb2 ↦ ‖x‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma lipschitzWith_norm_one :
    LipschitzWith (Real.toNNReal 1) (fun x : Hilb2 ↦ ‖x‖) := by
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal 1 zero_le_one]
  intro x y
  simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, one_mul] using
    abs_norm_sub_norm_le x y

private def subgradNorm (x : Hilb2) : Hilb2 :=
  if x = 0 then 0 else (‖x‖⁻¹ : ℝ) • x

private lemma subgradNorm_mem_subdiff (x : Hilb2) :
    subgradNorm x ∈ TauCeti.subdifferential (innerₗ Hilb2) (fun z ↦ (‖z‖ : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro x'
  dsimp only [subgradNorm]
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, innerₗ_apply_apply, real_inner_smul_right, inner_sub_left,
      real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hinner : ⟪x', x⟫_ℝ ≤ ‖x'‖ * ‖x‖ := real_inner_le_norm x' x
    have hmul : ‖x‖⁻¹ * (⟪x', x⟫_ℝ - ‖x‖ ^ 2) = ‖x‖⁻¹ * ⟪x', x⟫_ℝ - ‖x‖ := by
      field_simp [hpos.ne']
    have hle : ‖x‖⁻¹ * ⟪x', x⟫_ℝ ≤ ‖x'‖ := by
      calc ‖x‖⁻¹ * ⟪x', x⟫_ℝ ≤ ‖x‖⁻¹ * (‖x'‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.2 hpos.le)
        _ = ‖x'‖ := by field_simp [hpos.ne']
    linarith

private noncomputable def ballInd (x : Hilb2) : EReal :=
  ⨅ (_ : x ∈ Metric.closedBall (0 : Hilb2) 2), (0 : EReal)

private lemma ballInd_of_mem {x : Hilb2} (hx : x ∈ Metric.closedBall (0 : Hilb2) 2) :
    ballInd x = 0 := by
  dsimp only [ballInd]; exact iInf_pos hx

private lemma ballInd_of_notMem {x : Hilb2} (hx : x ∉ Metric.closedBall (0 : Hilb2) 2) :
    ballInd x = ⊤ := by
  dsimp only [ballInd]; exact iInf_neg hx

private lemma ballInd_proper : VariationalAnalysis.IsProperPotential ballInd := by
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · by_cases hx : x ∈ Metric.closedBall (0 : Hilb2) 2
    · rw [ballInd_of_mem hx]; exact EReal.coe_ne_bot 0
    · rw [ballInd_of_notMem hx]; exact top_ne_bot
  · have h0 : (0 : Hilb2) ∈ Metric.closedBall (0 : Hilb2) 2 :=
      Metric.mem_closedBall_self (by norm_num)
    rw [ballInd_of_mem h0]; exact EReal.coe_ne_top 0

private lemma ballInd_convex : Convex ℝ {q : Hilb2 × ℝ | ballInd q.1 ≤ q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
  by_cases h1 : q₁.1 ∈ Metric.closedBall (0 : Hilb2) 2
  · by_cases h2 : q₂.1 ∈ Metric.closedBall (0 : Hilb2) 2
    · have hc : (a • q₁ + b • q₂).1 ∈ Metric.closedBall (0 : Hilb2) 2 :=
        (convex_closedBall (0 : Hilb2) 2) h1 h2 ha hb hab
      rw [ballInd_of_mem h1, EReal.coe_nonneg] at hq₁
      rw [ballInd_of_mem h2, EReal.coe_nonneg] at hq₂
      rw [ballInd_of_mem hc, EReal.coe_nonneg]
      exact add_nonneg (mul_nonneg ha hq₁) (mul_nonneg hb hq₂)
    · rw [ballInd_of_notMem h2] at hq₂
      exact absurd (top_le_iff.1 hq₂) (EReal.coe_ne_top _)
  · rw [ballInd_of_notMem h1] at hq₁
    exact absurd (top_le_iff.1 hq₁) (EReal.coe_ne_top _)

private lemma ballInd_lsc : LowerSemicontinuous ballInd :=
  lowerSemicontinuous_iff_isClosed_preimage.2 fun y ↦ by
    by_cases hyT : y = ⊤
    · subst hyT; simp
    · by_cases hy0 : (0 : EReal) ≤ y
      · have hpre : ballInd ⁻¹' Set.Iic y = Metric.closedBall (0 : Hilb2) 2 := by
          ext x; simp only [Set.mem_preimage, Set.mem_Iic]
          by_cases hx : x ∈ Metric.closedBall (0 : Hilb2) 2
          · rw [ballInd_of_mem hx]; exact iff_of_true hy0 hx
          · rw [ballInd_of_notMem hx]
            exact iff_of_false (fun htop ↦ hyT (top_le_iff.1 htop)) hx
        rw [hpre]; exact Metric.isClosed_closedBall
      · have hpre : ballInd ⁻¹' Set.Iic y = ∅ := by
          ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
          by_cases hx : x ∈ Metric.closedBall (0 : Hilb2) 2
          · rw [ballInd_of_mem hx]; exact hy0
          · rw [ballInd_of_notMem hx]; exact fun htop ↦ hyT (top_le_iff.1 htop)
        rw [hpre]; exact isClosed_empty

private lemma ballInd_e0_ne_top : ballInd e0 ≠ ⊤ := by
  have hmem : e0 ∈ Metric.closedBall (0 : Hilb2) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_e0]; norm_num
  rw [ballInd_of_mem hmem]; exact EReal.coe_ne_top 0

private lemma isMinOn_half_norm_sq_ballInd :
    IsMinOn (TauCeti.erealCompositeObj (fun x : Hilb2 ↦ ‖x‖ ^ 2 / 2) ballInd) Set.univ 0 := by
  intro y _
  change TauCeti.erealCompositeObj (fun x : Hilb2 ↦ ‖x‖ ^ 2 / 2) ballInd 0 ≤
    TauCeti.erealCompositeObj (fun x : Hilb2 ↦ ‖x‖ ^ 2 / 2) ballInd y
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
  have h0 : (0 : Hilb2) ∈ Metric.closedBall (0 : Hilb2) 2 :=
    Metric.mem_closedBall_self (by norm_num)
  rw [ballInd_of_mem h0]
  by_cases hy : y ∈ Metric.closedBall (0 : Hilb2) 2
  · rw [ballInd_of_mem hy]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, EReal.coe_le_coe_iff]
    positivity
  · rw [ballInd_of_notMem hy, EReal.coe_add_top]; exact le_top

private lemma isMinOn_norm_ballInd :
    IsMinOn (TauCeti.erealCompositeObj (fun x : Hilb2 ↦ ‖x‖) ballInd) Set.univ 0 := by
  intro y _
  change TauCeti.erealCompositeObj (fun x : Hilb2 ↦ ‖x‖) ballInd 0 ≤
    TauCeti.erealCompositeObj (fun x : Hilb2 ↦ ‖x‖) ballInd y
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
  have h0 : (0 : Hilb2) ∈ Metric.closedBall (0 : Hilb2) 2 :=
    Metric.mem_closedBall_self (by norm_num)
  rw [ballInd_of_mem h0]
  by_cases hy : y ∈ Metric.closedBall (0 : Hilb2) 2
  · rw [ballInd_of_mem hy]
    simp only [norm_zero, add_zero, EReal.coe_le_coe_iff]
    exact norm_nonneg y
  · rw [ballInd_of_notMem hy, EReal.coe_add_top]; exact le_top

private def halfI : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

private def prefixProj (N m : ℕ) (B : Fin N → Bool) : Fin m → Bool :=
  fun j ↦ if hj : j.1 < N then B ⟨j.1, hj⟩ else false

private lemma prefixProj_castSucc {N m : ℕ} (hm : m < N) (B : Fin N → Bool) :
    (fun j : Fin m ↦ prefixProj N (m + 1) B j.castSucc) = prefixProj N m B := by
  ext j; simp [prefixProj, Fin.val_castSucc, j.2.trans hm]

private lemma prefixProj_last {N m : ℕ} (hm : m < N) (B : Fin N → Bool) :
    prefixProj N (m + 1) B (Fin.last m) = B ⟨m, hm⟩ := by
  simp [prefixProj, Fin.last, hm]

private lemma prefixRec_factor (T : ℕ) (x : (Fin T → Bool) → ℕ → Hilb2) (x0 : Hilb2)
    (step : ℕ → Hilb2 → Bool → Hilb2)
    (hx0 : ∀ B, x B 0 = x0)
    (hxstep : ∀ m (hm : m < T) B, x B (m + 1) = step m (x B m) (B ⟨m, hm⟩)) :
    ∀ k ≤ T, ∃ φ : (Fin k → Bool) → Hilb2, ∀ B, x B k = φ (prefixProj T k B) := by
  intro k hk
  induction k with
  | zero => exact ⟨fun _ ↦ x0, hx0⟩
  | succ m ih =>
    obtain ⟨φ, hφ⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨fun v ↦ step m (φ (fun j : Fin m ↦ v j.castSucc)) (v (Fin.last m)), fun B ↦ ?_⟩
    have hmT : m < T := Nat.lt_of_succ_le hk
    dsimp only
    rw [hxstep m hmT B, hφ B, prefixProj_castSucc hmT B, prefixProj_last hmT B]

private def prefixFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → Bool)) where
  seq m := MeasurableSpace.comap (prefixProj N m) inferInstance
  mono' m₁ m₂ hm := by
    let proj : (Fin m₂ → Bool) → (Fin m₁ → Bool) :=
      fun v j ↦ v ⟨j.1, lt_of_lt_of_le j.2 hm⟩
    have hcomp : prefixProj N m₁ = proj ∘ prefixProj N m₂ :=
      funext fun B ↦ funext fun j ↦ by
        simp [Function.comp_apply, prefixProj, proj]
    dsimp only; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
  le' m := (measurable_of_finite _).comap_le

private lemma prefixFiltration_apply (N m : ℕ) :
    prefixFiltration N m = MeasurableSpace.comap (prefixProj N m) inferInstance := rfl

private lemma stronglyMeasurable_of_factor_prefix {N m : ℕ} {α : Type*}
    [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    (f : (Fin N → Bool) → α) (g : (Fin m → Bool) → α)
    (hfg : ∀ B, f B = g (prefixProj N m B)) :
    StronglyMeasurable[prefixFiltration N m] f := by
  have hg : StronglyMeasurable g := by
    have hsum : (∑ u : Fin m → Bool, ({u} : Set (Fin m → Bool)).indicator (fun _ ↦ g u)) =
        g := by
      ext v
      rw [Finset.sum_apply, Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [Ne.symm huv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [← hsum]
    exact Finset.stronglyMeasurable_sum Finset.univ fun u _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton u)
  have hfeq : f = g ∘ prefixProj N m := funext hfg
  rw [hfeq, prefixFiltration_apply]
  exact hg.comp_measurable (comap_measurable _)

private def flipCoord {N : ℕ} (k : Fin N) (B : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ if i = k then !B i else B i

private lemma flipCoord_involutive {N : ℕ} (k : Fin N) (B : Fin N → Bool) :
    flipCoord k (flipCoord k B) = B := by
  ext i; dsimp only [flipCoord]; split_ifs <;> simp

private def flipCoordEquiv {N : ℕ} (k : Fin N) : (Fin N → Bool) ≃ᵐ (Fin N → Bool) where
  toFun := flipCoord k
  invFun := flipCoord k
  left_inv := flipCoord_involutive k
  right_inv := flipCoord_involutive k
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private lemma bool_not_measurePreserving :
    MeasurePreserving (fun b : Bool ↦ !b)
      (bernoulliMeasure true false halfI) (bernoulliMeasure true false halfI) := by
  refine ⟨measurable_of_finite _, ?_⟩
  let ν := bernoulliMeasure true false halfI
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have htrue : ν {true} = (2⁻¹ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {true}), ← measureReal_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem halfI (measurableSet_singleton true)
        (Set.mem_singleton true) (by simp)]
    simp [halfI]
  have hfalse : ν {false} = (2⁻¹ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {false}), ← measureReal_def,
      bernoulliMeasure_real_apply_of_notMem_of_mem halfI (measurableSet_singleton false)
        (by simp) (Set.mem_singleton false)]
    rw [show (1 - (halfI : ℝ)) = 1 / 2 by norm_num [halfI]]
    exact hhalf
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs]
  by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s
  · have hs1 : s = Set.univ := by ext b; cases b <;> simp [h1, h2]
    have hs2 : (fun b : Bool ↦ !b) ⁻¹' s = Set.univ := by ext b; cases b <;> simp [h1, h2]
    rw [hs2, hs1]
  · have hs1 : s = {true} := by ext b; cases b <;> simp [h1, h2]
    have hs2 : (fun b : Bool ↦ !b) ⁻¹' s = {false} := by ext b; cases b <;> simp [h1, h2]
    rw [hs2, hs1, hfalse, htrue]
  · have hs1 : s = {false} := by ext b; cases b <;> simp [h1, h2]
    have hs2 : (fun b : Bool ↦ !b) ⁻¹' s = {true} := by ext b; cases b <;> simp [h1, h2]
    rw [hs2, hs1, htrue, hfalse]
  · have hs1 : s = ∅ := by ext b; cases b <;> simp [h1, h2]
    have hs2 : (fun b : Bool ↦ !b) ⁻¹' s = ∅ := by ext b; cases b <;> simp [h1, h2]
    rw [hs2, hs1]

private lemma flipCoord_measurePreserving {N : ℕ} (k : Fin N) :
    MeasurePreserving (flipCoord k) (bernoulliPiMeasure N halfI) (bernoulliPiMeasure N halfI) := by
  refine ⟨measurable_of_finite _, ?_⟩
  rw [bernoulliPiMeasure_def]
  symm
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _)
    (MeasurableSet.univ_pi fun i ↦ (Set.toFinite _).measurableSet)]
  have hpre : flipCoord k ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin N ↦ (if i = k then (fun b : Bool ↦ !b) else id) ⁻¹' s i) := by
    ext B; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, flipCoord]
    refine forall_congr' fun i ↦ ?_
    split_ifs with hik <;> simp [hik]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with hik
  · exact bool_not_measurePreserving.measure_preimage
      (Set.toFinite (s i)).measurableSet.nullMeasurableSet
  · simp

private lemma prefixProj_flipCoord_eq {N m : ℕ} (k : Fin N) (hm : m ≤ k.1) (B : Fin N → Bool) :
    prefixProj N m (flipCoord k B) = prefixProj N m B := by
  ext j
  dsimp only [prefixProj, flipCoord]
  have hjm : j.1 < m := j.2
  split_ifs with hj hik
  · have hval : j.1 = k.1 := congrArg Fin.val hik
    omega
  · rfl
  · rfl

private lemma condExp_sign_smul_zero {N m : ℕ} (k : Fin N) (hm : m ≤ k.1) (v : Hilb2) :
    (bernoulliPiMeasure N halfI)[
      (fun B : Fin N → Bool ↦ (if B k then (1 : ℝ) else -1) • v) | prefixFiltration N m]
      =ᵐ[bernoulliPiMeasure N halfI] 0 := by
  let μ := bernoulliPiMeasure N halfI
  let f : (Fin N → Bool) → Hilb2 := fun B ↦ (if B k then (1 : ℝ) else -1) • v
  have hf_int : Integrable f μ := Integrable.of_finite
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration N).le m) hf_int
    (fun s _ _ ↦ (integrable_const (0 : Hilb2)).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [integral_zero]
  have hinv_s : flipCoordEquiv k ⁻¹' s = s := by
    rcases hs with ⟨t, _, rfl⟩
    ext B; simp [flipCoordEquiv, prefixProj_flipCoord_eq k hm B]
  have hflip : ∀ B, f (flipCoordEquiv k B) = - f B := fun B ↦ by
    have hfl : flipCoordEquiv k B k = !B k := by simp [flipCoordEquiv, flipCoord]
    simp only [f]
    rw [hfl]
    cases B k <;> simp [neg_smul]
  have hmp := (flipCoord_measurePreserving k).setIntegral_preimage_emb
    (flipCoordEquiv k).measurableEmbedding f s
  have hset : ∫ B in s, f B ∂μ = - ∫ B in s, f B ∂μ := by
    calc ∫ B in s, f B ∂μ = ∫ B in flipCoordEquiv k ⁻¹' s, f (flipCoordEquiv k B) ∂μ := hmp.symm
      _ = ∫ B in s, - f B ∂μ := by
          rw [hinv_s]
          exact setIntegral_congr_fun ((prefixFiltration N).le m s hs) fun B _ ↦ hflip B
      _ = - ∫ B in s, f B ∂μ := integral_neg _
  have h2 : (2 : ℝ) • ∫ B in s, f B ∂μ = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 hset
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num) |>.symm

private lemma sign_smul_norm {b : Bool} (v : Hilb2) (hv : ‖v‖ = 1) :
    ‖(if b then (1 : ℝ) else -1) • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs]
  cases b <;> simp [hv]

private def smoothNoise (T k : ℕ) (B : Fin T → Bool) : Hilb2 :=
  if hk : k < T then (if B ⟨k, hk⟩ then (1 : ℝ) else -1) • e1 else 0

private lemma condExp_add_smoothNoise {N m k : ℕ} (hk : k < N) (hm : m ≤ k)
    {h : (Fin N → Bool) → Hilb2} (hh_meas : StronglyMeasurable[prefixFiltration N m] h) :
    StronglyMeasurable[prefixFiltration N (k + 1)] (fun B ↦ h B + smoothNoise N k B) ∧
    Integrable (fun B ↦ ‖(h B + smoothNoise N k B) - h B‖ ^ (3 / 2 : ℝ))
      (bernoulliPiMeasure N halfI) ∧
    (bernoulliPiMeasure N halfI)[fun B ↦ h B + smoothNoise N k B | prefixFiltration N m]
      =ᵐ[bernoulliPiMeasure N halfI] h ∧
    (bernoulliPiMeasure N halfI)[
      fun B ↦ ‖(h B + smoothNoise N k B) - h B‖ ^ (3 / 2 : ℝ) | prefixFiltration N m]
      ≤ᵐ[bernoulliPiMeasure N halfI] fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ) := by
  let μ := bernoulliPiMeasure N halfI
  let g : (Fin N → Bool) → Hilb2 := fun B ↦ h B + smoothNoise N k B
  have hg_meas : StronglyMeasurable[prefixFiltration N (k + 1)] g := by
    have hh_k1 : StronglyMeasurable[prefixFiltration N (k + 1)] h :=
      hh_meas.mono ((prefixFiltration N).mono (by omega))
    have hn_k1 : StronglyMeasurable[prefixFiltration N (k + 1)] (smoothNoise N k) :=
      stronglyMeasurable_of_factor_prefix _
        (fun v : Fin (k + 1) → Bool ↦ (if v (Fin.last k) then (1 : ℝ) else -1) • e1)
        (fun B ↦ by simp [smoothNoise, prefixProj, Fin.last, hk])
    exact hh_k1.add hn_k1
  have hnorm1 : ∀ B, ‖(h B + smoothNoise N k B) - h B‖ ^ (3 / 2 : ℝ) = 1 := fun B ↦ by
    rw [add_sub_cancel_left]
    simp only [smoothNoise, hk, ↓reduceDIte, sign_smul_norm e1 norm_e1, Real.one_rpow]
  have hmean : μ[g | prefixFiltration N m] =ᵐ[μ] h := by
    have hh_int : Integrable h μ := Integrable.of_finite
    have hn_int : Integrable (smoothNoise N k) μ := Integrable.of_finite
    have hce_h := condExp_of_stronglyMeasurable ((prefixFiltration N).le m) hh_meas hh_int
    have hce_n := condExp_sign_smul_zero (⟨k, hk⟩ : Fin N) hm e1
    have hns_eq : smoothNoise N k = fun B ↦ (if B ⟨k, hk⟩ then (1 : ℝ) else -1) • e1 := by
      ext B; simp [smoothNoise, hk]
    filter_upwards [condExp_add hh_int hn_int (prefixFiltration N m), hce_n] with B ha hn
    change μ[h + smoothNoise N k | prefixFiltration N m] B = h B
    rw [ha, Pi.add_apply, hce_h, hns_eq, hn, Pi.zero_apply, add_zero]
  have hmom :
      μ[fun B ↦ ‖(h B + smoothNoise N k B) - h B‖ ^ (3 / 2 : ℝ) | prefixFiltration N m] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ) := by
    simp_rw [hnorm1, condExp_const ((prefixFiltration N).le m) (1 : ℝ), Real.one_rpow]
    exact ae_of_all _ fun _ ↦ le_rfl
  exact ⟨hg_meas, by simp_rw [hnorm1]; exact integrable_const 1, hmean, hmom⟩

end Helpers

/-! ### 1. Smooth Uncorrupted Convergence Non-Vacuity (Theorem 1) -/

section SmoothNonVacuous

private def smoothCleanState (T : ℕ) (η lam : ℝ) (B : Fin T → Bool) : ℕ → Hilb2
  | 0 => e0
  | k + 1 =>
    let xk := smoothCleanState T η lam B k
    xk - linearDecayStepSize η T k • clip (xk + smoothNoise T k B) lam

private lemma smoothCleanState_factor (T : ℕ) (η lam : ℝ) :
    ∀ k ≤ T, ∃ φ : (Fin k → Bool) → Hilb2,
      ∀ B, smoothCleanState T η lam B k = φ (prefixProj T k B) :=
  prefixRec_factor T (smoothCleanState T η lam) e0
    (fun m xm b ↦
      xm - linearDecayStepSize η T m • clip (xm + (if b then (1 : ℝ) else -1) • e1) lam)
    (fun _ ↦ rfl) fun m hm B ↦ by
      dsimp only [smoothCleanState, smoothNoise]
      rw [dite_eq_left_of_eq_true (eq_true hm)]

private lemma smoothCleanState_eq_clippedSgdIter (T : ℕ) (η lam : ℝ) (B : Fin T → Bool) :
    ∀ k, smoothCleanState T η lam B k =
      clippedSgdIter e0 (fun j ↦ smoothCleanState T η lam B j + smoothNoise T j B) η lam T k
  | 0 => rfl
  | k + 1 => by
    simp only [smoothCleanState, clippedSgdIter_succ,
      smoothCleanState_eq_clippedSgdIter T η lam B k]

/-- Joint non-vacuity of Theorem 1 (`clipped_sgd_convergence`) on the 2-dimensional Hilbert space
`EuclideanSpace ℝ (Fin 2)` with `f x = ‖x‖^2 / 2`, `x₁ = single 0 1`, `R = 1`, `L = 1`,
`p = 3 / 2`, `σ = 1`, `δ = 1 / 2`, `T = 2`, and `Ber(1/2)` gradient perturbations along
`single 1 1`. -/
theorem smooth_convergence_nonvacuous :
    let T : ℕ := 2
    let μ := bernoulliPiMeasure T ⟨1 / 2, by norm_num, by norm_num⟩
    let ℓ : ℝ := Real.log (8 / (1 / 2 : ℝ))
    let lam : ℝ := max (4 * 1 * 1) (1 * ((T : ℝ) / ℓ) ^ (1 / (3 / 2 : ℝ)))
    let η : ℝ := 1 / (128 * lam * ℓ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ConvexOn ℝ Set.univ f ∧
    TauCeti.HasLipschitzGrad 1 f gradF ∧
    IsMinOn f Set.univ xStar ∧
    ‖x₁ - xStar‖ ≤ 1 ∧
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Bool)))
      (x g : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 2)),
      (∀ k B, x k B = clippedSgdIter x₁ (fun j ↦ g j B) η lam T k) ∧
      (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k < T, Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ)) μ) ∧
      (∀ k < T, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω)) ∧
      (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        f (x T ω) - f xStar ≤ 256 * 1 * lam * ℓ / (T : ℝ) ∧
        256 * 1 * lam * ℓ / (T : ℝ) ≤
          1024 * 1 * 1 ^ 2 * ℓ / (T : ℝ) +
            256 * 1 * 1 * (ℓ / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))} := by
  intro T μ ℓ lam η f gradF xStar x₁
  let x : ℕ → (Fin T → Bool) → Hilb2 := fun k B ↦ smoothCleanState T η lam B k
  let g : ℕ → (Fin T → Bool) → Hilb2 := fun k B ↦ x k B + smoothNoise T k B
  have hx_meas : ∀ k ≤ T, StronglyMeasurable[prefixFiltration T k] (x k) := fun k hk ↦ by
    obtain ⟨φ, hφ⟩ := smoothCleanState_factor T η lam k hk
    exact stronglyMeasurable_of_factor_prefix (x k) φ hφ
  have hcond : ∀ k < T,
      StronglyMeasurable[prefixFiltration T (k + 1)] (g k) ∧
      Integrable (fun B ↦ ‖g k B - id (x k B)‖ ^ (3 / 2 : ℝ)) μ ∧
      μ[g k | prefixFiltration T k] =ᵐ[μ] (fun B ↦ id (x k B)) ∧
      μ[fun B ↦ ‖g k B - id (x k B)‖ ^ (3 / 2 : ℝ) | prefixFiltration T k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ) := fun k hk ↦
    condExp_add_smoothNoise hk (le_rfl : k ≤ k) (hx_meas k hk.le)
  have hmin : IsMinOn f Set.univ xStar := fun y _ ↦ by
    dsimp only [f, xStar]
    rw [norm_zero, zero_pow (by norm_num), zero_div]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have hx₁_le : ‖x₁ - xStar‖ ≤ 1 := by simp [x₁, xStar, show x₁ = e0 from rfl, norm_e0]
  have hx_eq : ∀ k B, x k B = clippedSgdIter x₁ (fun j ↦ g j B) η lam T k :=
    fun k B ↦ smoothCleanState_eq_clippedSgdIter T η lam B k
  have hx_fn : (fun k B ↦ clippedSgdIter x₁ (fun j ↦ g j B) η lam T k) = x :=
    funext fun k ↦ funext fun B ↦ (hx_eq k B).symm
  have hconv := clipped_sgd_convergence (μ := μ) (ℱ := prefixFiltration T) (L := 1) (R := 1)
    (p := 3 / 2) (σ := 1) (δ := 1 / 2) (T := T) (f := f) (gradF := gradF) (xStar := xStar)
    (x₁ := x₁) convexOn_half_norm_sq TauCeti.hasLipschitzGrad_half_norm_sq zero_lt_one hmin
    zero_lt_one hx₁_le (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num)
    (by norm_num) (g := g) (fun k hk ↦ (hcond k hk).1)
  have hconv' :
      (∀ k < T, Integrable (fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ)) μ) →
      (∀ k < T, μ[g k | prefixFiltration T k] =ᵐ[μ] fun B ↦ gradF (x k B)) →
      (∀ k < T, μ[fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ) | prefixFiltration T k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) →
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        f (x T ω) - f xStar ≤ 256 * 1 * lam * ℓ / (T : ℝ) ∧
        256 * 1 * lam * ℓ / (T : ℝ) ≤
          1024 * 1 * 1 ^ 2 * ℓ / (T : ℝ) +
            256 * 1 * 1 * (ℓ / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))} := by
    rw [← hx_fn]
    exact hconv
  exact ⟨convexOn_half_norm_sq, TauCeti.hasLipschitzGrad_half_norm_sq, hmin, hx₁_le,
    prefixFiltration T, x, g, hx_eq, fun k hk ↦ (hcond k hk).1, fun k hk ↦ (hcond k hk).2.1,
    fun k hk ↦ (hcond k hk).2.2.1, fun k hk ↦ (hcond k hk).2.2.2,
    hconv' (fun k hk ↦ (hcond k hk).2.1) (fun k hk ↦ (hcond k hk).2.2.1)
      (fun k hk ↦ (hcond k hk).2.2.2)⟩

end SmoothNonVacuous

/-! ### 2. Corrupted Convergence Non-Vacuity (Theorem 4 & Corollary 1) -/

section CorruptedNonVacuous

private def smoothCorruptedState (T : ℕ) (η lam : ℝ) (B : Fin T → Bool) : ℕ → Hilb2
  | 0 => e0
  | k + 1 =>
    let xk := smoothCorruptedState T η lam B k
    let gTk := if k = 0 then (0 : Hilb2) else xk + smoothNoise T k B
    xk - linearDecayStepSize η T k • clip gTk lam

private lemma smoothCorruptedState_factor (T : ℕ) (η lam : ℝ) :
    ∀ k ≤ T, ∃ φ : (Fin k → Bool) → Hilb2,
      ∀ B, smoothCorruptedState T η lam B k = φ (prefixProj T k B) :=
  prefixRec_factor T (smoothCorruptedState T η lam) e0
    (fun m xm b ↦
      let gT := if m = 0 then (0 : Hilb2) else xm + (if b then (1 : ℝ) else -1) • e1
      xm - linearDecayStepSize η T m • clip gT lam)
    (fun _ ↦ rfl) fun m hm B ↦ by
      dsimp only [smoothCorruptedState, smoothNoise]
      rw [dite_eq_left_of_eq_true (eq_true hm)]

private lemma smoothCorruptedState_eq_iter (T : ℕ) (η lam : ℝ) (B : Fin T → Bool) :
    ∀ k, smoothCorruptedState T η lam B k =
      corruptedClippedSgdIter e0
        (fun j ↦ if j = 0 then (0 : Hilb2) else
          smoothCorruptedState T η lam B j + smoothNoise T j B)
        η lam T k
  | 0 => rfl
  | k + 1 => by
    dsimp only [smoothCorruptedState]
    rw [corruptedClippedSgdIter_succ, ← smoothCorruptedState_eq_iter T η lam B k]

/-- Joint non-vacuity of Theorem 4 (`corrupted_clipped_sgd_convergence`) and Corollary 1
(`corrupted_clipped_sgd_budget_convergence`) on `EuclideanSpace ℝ (Fin 2)` with `q = 1`, `T = 2`,
and active step-0 corruption `gTilde 0 ω = 0 ≠ g 0 ω`. -/
theorem corrupted_convergence_nonvacuous :
    let T : ℕ := 2
    let q : ℕ := 1
    let μ := bernoulliPiMeasure T ⟨1 / 2, by norm_num, by norm_num⟩
    let ℓ : ℝ := Real.log (8 / (1 / 2 : ℝ))
    let Γ : ℝ := ℓ + (q : ℝ)
    let lam : ℝ := max (4 * 1 * 1) (1 * ((T : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ)))
    let η : ℝ := 1 / (128 * lam * Γ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ConvexOn ℝ Set.univ f ∧
    TauCeti.HasLipschitzGrad 1 f gradF ∧
    IsMinOn f Set.univ xStar ∧
    ‖x₁ - xStar‖ ≤ 1 ∧
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Bool)))
      (x g gTilde : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 2))
      (ν : ℕ → (Fin T → Bool) → ℝ),
      (∀ k B, x k B = corruptedClippedSgdIter x₁ (fun j ↦ gTilde j B) η lam T k) ∧
      (∀ B, gTilde 0 B ≠ g 0 B) ∧
      (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (gTilde k)) ∧
      (∀ k < T, StronglyMeasurable[ℱ k] (ν k)) ∧
      (∀ k < T, ∀ᵐ ω ∂μ, 0 ≤ ν k ω) ∧
      (∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, ν k ω ≤ (2 : ℝ)) ∧
      (∀ᵐ ω ∂μ, {k : ℕ | k < T ∧ gTilde k ω ≠ g k ω}.ncard ≤ q) ∧
      (∀ k < T, Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ)) μ) ∧
      (∀ k < T, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω)) ∧
      (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
      (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ] ν k) ∧
      (1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        f (x T ω) - f xStar ≤ 256 * 1 * lam * Γ / (T : ℝ) ∧
        256 * 1 * lam * Γ / (T : ℝ) ≤
          1024 * 1 * 1 ^ 2 * ((ℓ + (q : ℝ)) / (T : ℝ)) +
            256 * 1 * 1 * ((ℓ + (q : ℝ)) / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) ∧
        ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * 1}) ∧
      (1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        f (x T ω) - f xStar ≤
          256 * 1 * (max (4 * 1 * 1) (((2 : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ)))) * Γ / (T : ℝ) ∧
        256 * 1 * (max (4 * 1 * 1) (((2 : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ)))) * Γ / (T : ℝ) ≤
          1024 * 1 * 1 ^ 2 * (Γ / (T : ℝ)) +
            256 * 1 * (2 : ℝ) ^ (1 / (3 / 2 : ℝ)) *
              Γ ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) / (T : ℝ) ∧
        ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * 1}) := by
  intro T q μ ℓ Γ lam η f gradF xStar x₁
  let x : ℕ → (Fin T → Bool) → Hilb2 := fun k B ↦ smoothCorruptedState T η lam B k
  let g : ℕ → (Fin T → Bool) → Hilb2 := fun k B ↦ x k B + smoothNoise T k B
  let gTilde : ℕ → (Fin T → Bool) → Hilb2 := fun k B ↦ if k = 0 then 0 else g k B
  let ν : ℕ → (Fin T → Bool) → ℝ := fun _ _ ↦ (1 : ℝ)
  have hg0_ne : ∀ B, gTilde 0 B ≠ g 0 B := by
    intro B heq
    have hcoord := congrArg (fun z : Hilb2 ↦ z 0) heq
    dsimp only [gTilde, g, x, smoothCorruptedState, smoothNoise] at hcoord
    cases hB0 : B 0 <;> simp [e0, e1, T, hB0] at hcoord
  have hx_meas : ∀ k ≤ T, StronglyMeasurable[prefixFiltration T k] (x k) := fun k hk ↦ by
    obtain ⟨φ, hφ⟩ := smoothCorruptedState_factor T η lam k hk
    exact stronglyMeasurable_of_factor_prefix (x k) φ hφ
  have hcond : ∀ k < T,
      StronglyMeasurable[prefixFiltration T (k + 1)] (g k) ∧
      Integrable (fun B ↦ ‖g k B - id (x k B)‖ ^ (3 / 2 : ℝ)) μ ∧
      μ[g k | prefixFiltration T k] =ᵐ[μ] (fun B ↦ id (x k B)) ∧
      μ[fun B ↦ ‖g k B - id (x k B)‖ ^ (3 / 2 : ℝ) | prefixFiltration T k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ) := fun k hk ↦
    condExp_add_smoothNoise hk (le_rfl : k ≤ k) (hx_meas k hk.le)
  have hgTilde_meas : ∀ k < T, StronglyMeasurable[prefixFiltration T (k + 1)] (gTilde k) := by
    intro k hk
    by_cases hk0 : k = 0
    · simp only [gTilde, hk0, ↓reduceIte]; exact stronglyMeasurable_const
    · simp only [gTilde, hk0, ↓reduceIte]; exact (hcond k hk).1
  have hν_meas : ∀ k < T, StronglyMeasurable[prefixFiltration T k] (ν k) := fun _ _ ↦
    stronglyMeasurable_const
  have hν_nonneg : ∀ k < T, ∀ᵐ ω ∂μ, 0 ≤ ν k ω := fun _ _ ↦ ae_of_all _ fun _ ↦ zero_le_one
  have hν_sum : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, ν k ω ≤ (2 : ℝ) :=
    ae_of_all _ fun _ ↦ by norm_num [T, ν]
  have hq_sum : ∀ᵐ B ∂μ, {k : ℕ | k < T ∧ gTilde k B ≠ g k B}.ncard ≤ q :=
    ae_of_all _ fun B ↦ by
      have hsub : {k : ℕ | k < T ∧ gTilde k B ≠ g k B} ⊆ {0} := by
        intro k hk
        by_contra hne
        have hk0 : k ≠ 0 := by simpa using hne
        exact hk.2 (by simp [gTilde, hk0])
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (by simp [q])
  have hmin : IsMinOn f Set.univ xStar := fun y _ ↦ by
    dsimp only [f, xStar]
    rw [norm_zero, zero_pow (by norm_num), zero_div]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have hx₁_le : ‖x₁ - xStar‖ ≤ 1 := by simp [x₁, xStar, show x₁ = e0 from rfl, norm_e0]
  have hx_eq : ∀ k B, x k B = corruptedClippedSgdIter x₁ (fun j ↦ gTilde j B) η lam T k :=
    fun k B ↦ smoothCorruptedState_eq_iter T η lam B k
  have hx_fn : (fun k B ↦ corruptedClippedSgdIter x₁ (fun j ↦ gTilde j B) η lam T k) = x :=
    funext fun k ↦ funext fun B ↦ (hx_eq k B).symm
  have hcor := corrupted_clipped_sgd_convergence (μ := μ) (ℱ := prefixFiltration T) (L := 1)
    (R := 1) (p := 3 / 2) (σ := 1) (δ := 1 / 2) (T := T) (q := q) (f := f) (gradF := gradF)
    (xStar := xStar) (x₁ := x₁) convexOn_half_norm_sq TauCeti.hasLipschitzGrad_half_norm_sq
    zero_lt_one hmin zero_lt_one hx₁_le (by norm_num) (by norm_num) (by norm_num) zero_le_one
    (by norm_num) (by norm_num) (g := g) (gTilde := gTilde) (fun k hk ↦ (hcond k hk).1)
    hgTilde_meas hq_sum
  have hcor_fn :
      (∀ k < T, Integrable (fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ)) μ) →
      (∀ k < T, μ[g k | prefixFiltration T k] =ᵐ[μ] fun B ↦ gradF (x k B)) →
      (∀ k < T, μ[fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ) | prefixFiltration T k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) →
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        f (x T ω) - f xStar ≤ 256 * 1 * lam * Γ / (T : ℝ) ∧
        256 * 1 * lam * Γ / (T : ℝ) ≤
          1024 * 1 * 1 ^ 2 * ((ℓ + (q : ℝ)) / (T : ℝ)) +
            256 * 1 * 1 * ((ℓ + (q : ℝ)) / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) ∧
        ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * 1} := by
    rw [← hx_fn]
    exact hcor
  have hcor' := hcor_fn (fun k hk ↦ (hcond k hk).2.1) (fun k hk ↦ (hcond k hk).2.2.1)
    (fun k hk ↦ (hcond k hk).2.2.2)
  have hbud := corrupted_clipped_sgd_budget_convergence (μ := μ) (ℱ := prefixFiltration T)
    (L := 1) (R := 1) (p := 3 / 2) (δ := 1 / 2) (S := (2 : ℝ)) (T := T) (q := q) (f := f)
    (gradF := gradF) (xStar := xStar) (x₁ := x₁) convexOn_half_norm_sq
    TauCeti.hasLipschitzGrad_half_norm_sq zero_lt_one hmin zero_lt_one hx₁_le (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (g := g)
    (gTilde := gTilde) (ν := ν) (fun k hk ↦ (hcond k hk).1) hgTilde_meas hν_meas hν_nonneg
    hν_sum hq_sum
  have hlam_eq : max (4 * 1 * 1) (((2 : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ))) = lam := by
    dsimp only [lam, T]
    rw [one_mul]
    norm_cast
  have hη_eq : (1 : ℝ) / (128 * max (4 * 1 * 1) (((2 : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ))) * Γ) = η := by
    dsimp only [η]
    rw [hlam_eq]
  have hbud_fn :
      (fun k B ↦ corruptedClippedSgdIter x₁ (fun j ↦ gTilde j B)
        (1 / (128 * max (4 * 1 * 1) (((2 : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ))) * Γ))
        (max (4 * 1 * 1) (((2 : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ)))) T k) = x := by
    rw [hη_eq, hlam_eq]
    exact hx_fn
  have hbud_sub :
      (∀ k < T, Integrable (fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ)) μ) →
      (∀ k < T, μ[g k | prefixFiltration T k] =ᵐ[μ] fun B ↦ gradF (x k B)) →
      (∀ k < T, μ[fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ) | prefixFiltration T k] ≤ᵐ[μ]
        ν k) →
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        f (x T ω) - f xStar ≤
          256 * 1 * (max (4 * 1 * 1) (((2 : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ)))) * Γ / (T : ℝ) ∧
        256 * 1 * (max (4 * 1 * 1) (((2 : ℝ) / Γ) ^ (1 / (3 / 2 : ℝ)))) * Γ / (T : ℝ) ≤
          1024 * 1 * 1 ^ 2 * (Γ / (T : ℝ)) +
            256 * 1 * (2 : ℝ) ^ (1 / (3 / 2 : ℝ)) *
              Γ ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) / (T : ℝ) ∧
        ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * 1} := by
    rw [← hbud_fn]
    exact hbud
  have hcond_ν : ∀ k < T,
      μ[fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ) | prefixFiltration T k] ≤ᵐ[μ] ν k :=
    fun k hk ↦ by simpa [gradF, ν, Real.one_rpow] using (hcond k hk).2.2.2
  have hbud' := hbud_sub (fun k hk ↦ (hcond k hk).2.1) (fun k hk ↦ (hcond k hk).2.2.1) hcond_ν
  exact ⟨convexOn_half_norm_sq, TauCeti.hasLipschitzGrad_half_norm_sq, hmin, hx₁_le,
    prefixFiltration T, x, g, gTilde, ν, hx_eq, hg0_ne, fun k hk ↦ (hcond k hk).1, hgTilde_meas,
    hν_meas, hν_nonneg, hν_sum, hq_sum, fun k hk ↦ (hcond k hk).2.1,
    fun k hk ↦ (hcond k hk).2.2.1, fun k hk ↦ (hcond k hk).2.2.2, hcond_ν, hcor', hbud'⟩

end CorruptedNonVacuous

/-! ### 3. Nonsmooth Composite Non-Vacuity (Theorem 2) -/

section NonsmoothNonVacuous

private def nsState (T : ℕ) (η lam : ℝ) (B : Fin T → Bool) : ℕ → Hilb2
  | 0 => e0
  | k + 1 =>
    let xk := nsState T η lam B k
    let gk := subgradNorm xk + smoothNoise T k B
    prox ballInd (linearDecayStepSize η T k) (xk - linearDecayStepSize η T k • clip gk lam)

private lemma nsState_factor (T : ℕ) (η lam : ℝ) :
    ∀ k ≤ T, ∃ φ : (Fin k → Bool) → Hilb2,
      ∀ B, nsState T η lam B k = φ (prefixProj T k B) :=
  prefixRec_factor T (nsState T η lam) e0
    (fun m xm b ↦
      let g := subgradNorm xm + (if b then (1 : ℝ) else -1) • e1
      prox ballInd (linearDecayStepSize η T m) (xm - linearDecayStepSize η T m • clip g lam))
    (fun _ ↦ rfl) fun m hm B ↦ by
      dsimp only [nsState, smoothNoise]
      rw [dite_eq_left_of_eq_true (eq_true hm)]

private lemma nsState_eq_iter (T : ℕ) (η lam : ℝ) (B : Fin T → Bool) :
    ∀ k, nsState T η lam B k =
      proxClippedSgdIter ballInd e0 (fun j ↦ subgradNorm (nsState T η lam B j) + smoothNoise T j B)
        η lam T k
  | 0 => rfl
  | k + 1 => by
    simp only [nsState, proxClippedSgdIter_succ, nsState_eq_iter T η lam B k]

/-- Joint non-vacuity of Theorem 2 (`prox_clipped_sgd_nonsmooth_convergence`) on
`EuclideanSpace ℝ (Fin 2)` with nonsmooth `1`-Lipschitz `f x = ‖x‖`, nontrivial indicator
regularizer on `closedBall 0 2`, `T = 9` (triggering `ℓ^2 ≤ T`), `p = 3 / 2`, `σ = 1`,
`δ = 1 / 2`. -/
theorem nonsmooth_convergence_nonvacuous :
    let T : ℕ := 9
    let μ := bernoulliPiMeasure T ⟨1 / 2, by norm_num, by norm_num⟩
    let ℓ : ℝ := Real.log (4 / (1 / 2 : ℝ))
    let lam : ℝ := max (2 * 1) (1 * ((T : ℝ) / ℓ) ^ (1 / (3 / 2 : ℝ)))
    let H : ℝ := 1 * Real.sqrt (T : ℝ) + lam * ℓ
    let η : ℝ := 1 / (128 * H)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖
    let r : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ ⨅ (_ : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2), (0 : EReal)
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ConvexOn ℝ Set.univ f ∧
    VariationalAnalysis.IsProperPotential r ∧
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | r q.1 ≤ q.2} ∧
    LowerSemicontinuous r ∧
    IsMinOn (TauCeti.erealCompositeObj f r) Set.univ xStar ∧
    r x₁ ≠ ⊤ ∧
    ‖x₁ - xStar‖ ≤ 1 ∧
    LipschitzWith (Real.toNNReal 1) f ∧
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Bool)))
      (x g h : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 2)),
      (∀ k B, x k B = proxClippedSgdIter r x₁ (fun j ↦ g j B) η lam T k) ∧
      (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k < T, StronglyMeasurable[ℱ k] (h k)) ∧
      (∀ k < T, Integrable (fun ω ↦ ‖g k ω - h k ω‖ ^ (3 / 2 : ℝ)) μ) ∧
      (∀ k < T, μ[g k | ℱ k] =ᵐ[μ] h k) ∧
      (∀ k < T, ∀ᵐ ω ∂μ,
        h k ω ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (f z : EReal)) (x k ω)) ∧
      (∀ k < T, μ[fun ω ↦ ‖g k ω - h k ω‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
      (∀ ω, r (x T ω) ≠ ⊤) ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        (f (x T ω) + (r (x T ω)).toReal) - (f xStar + (r xStar).toReal) ≤
          256 * 1 * H / (T : ℝ)} ∧
      256 * 1 * H / (T : ℝ) ≤
        768 * 1 * 1 / Real.sqrt (T : ℝ) +
          256 * 1 * 1 * (ℓ / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) := by
  intro T μ ℓ lam H η f r xStar x₁
  let x : ℕ → (Fin T → Bool) → Hilb2 := fun k B ↦ nsState T η lam B k
  let h : ℕ → (Fin T → Bool) → Hilb2 := fun k B ↦ subgradNorm (x k B)
  let g : ℕ → (Fin T → Bool) → Hilb2 := fun k B ↦ h k B + smoothNoise T k B
  have hh_meas : ∀ k < T, StronglyMeasurable[prefixFiltration T k] (h k) := fun k hk ↦ by
    obtain ⟨φ, hφ⟩ := nsState_factor T η lam k hk.le
    exact stronglyMeasurable_of_factor_prefix (h k) (subgradNorm ∘ φ) fun B ↦ by
      dsimp only [h, x, Function.comp_apply]
      rw [hφ B]
  have hcond : ∀ k < T,
      StronglyMeasurable[prefixFiltration T (k + 1)] (g k) ∧
      Integrable (fun B ↦ ‖g k B - h k B‖ ^ (3 / 2 : ℝ)) μ ∧
      μ[g k | prefixFiltration T k] =ᵐ[μ] h k ∧
      μ[fun B ↦ ‖g k B - h k B‖ ^ (3 / 2 : ℝ) | prefixFiltration T k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ) := fun k hk ↦
    condExp_add_smoothNoise hk (le_rfl : k ≤ k) (hh_meas k hk)
  have hx₁_le : ‖x₁ - xStar‖ ≤ 1 := by simp [x₁, xStar, show x₁ = e0 from rfl, norm_e0]
  have hx_eq : ∀ k B, x k B = proxClippedSgdIter ballInd e0 (fun j ↦ g j B) η lam T k :=
    fun k B ↦ nsState_eq_iter T η lam B k
  have hx_fn : (fun k B ↦ proxClippedSgdIter ballInd e0 (fun j ↦ g j B) η lam T k) = x :=
    funext fun k ↦ funext fun B ↦ (hx_eq k B).symm
  have hsub_ae : ∀ k < T, ∀ᵐ B ∂μ,
      h k B ∈ TauCeti.subdifferential (innerₗ Hilb2) (fun z ↦ (f z : EReal)) (x k B) :=
    fun k _ ↦ ae_of_all _ fun B ↦ subgradNorm_mem_subdiff (x k B)
  have hthm := prox_clipped_sgd_nonsmooth_convergence (μ := μ) (ℱ := prefixFiltration T) (f := f)
    (r := ballInd) (xStar := xStar) (x₁ := e0) (R := 1) (G := 1) (p := 3 / 2) (σ := 1)
    (δ := 1 / 2) (T := T) (ℓ := ℓ) (lam := lam) (H := H) (η := η) convexOn_norm_univ
    ballInd_proper ballInd_convex ballInd_lsc isMinOn_norm_ballInd ballInd_e0_ne_top
    (by simp [xStar, norm_e0]) zero_lt_one lipschitzWith_norm_one zero_le_one (by norm_num)
    (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl rfl rfl (g := g) (h := h) (fun k hk ↦ (hcond k hk).1) hh_meas
    (fun k hk ↦ (hcond k hk).2.1) (fun k hk ↦ (hcond k hk).2.2.1)
    (fun k hk ↦ by
      filter_upwards [hsub_ae k hk] with B hB
      simpa only [← hx_eq k B] using hB)
    (fun k hk ↦ (hcond k hk).2.2.2)
  have hthm' :
      (∀ ω, ballInd (x T ω) ≠ ⊤) ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        (f (x T ω) + (ballInd (x T ω)).toReal) - (f xStar + (ballInd xStar).toReal) ≤
          256 * 1 * H / (T : ℝ)} ∧
      256 * 1 * H / (T : ℝ) ≤
        256 * 1 * 1 / Real.sqrt (T : ℝ) + 512 * 1 * 1 * ℓ / (T : ℝ) +
          256 * 1 * 1 * (ℓ / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) ∧
      (ℓ ^ 2 ≤ (T : ℝ) →
        256 * 1 * 1 / Real.sqrt (T : ℝ) + 512 * 1 * 1 * ℓ / (T : ℝ) +
          256 * 1 * 1 * (ℓ / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) ≤
        768 * 1 * 1 / Real.sqrt (T : ℝ) +
          256 * 1 * 1 * (ℓ / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) := by
    rw [← hx_fn]
    exact hthm
  have hℓ_le : ℓ ^ 2 ≤ (T : ℝ) := by
    have h8 : ℓ ≤ 3 := by
      have hlog8 : ℓ = 3 * Real.log 2 := by
        dsimp only [ℓ]
        rw [show (4 / (1 / 2 : ℝ)) = 2 ^ 3 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_lt_d9]
    have h0 : 0 ≤ ℓ := Real.log_nonneg (by norm_num)
    nlinarith [show (T : ℝ) = 9 by norm_num [T]]
  have hr_eq : ballInd = r := rfl
  rw [hr_eq] at hx_eq hthm'
  exact ⟨convexOn_norm_univ, ballInd_proper, ballInd_convex, ballInd_lsc, isMinOn_norm_ballInd,
    ballInd_e0_ne_top, hx₁_le, lipschitzWith_norm_one, prefixFiltration T, x, g, h, hx_eq,
    fun k hk ↦ (hcond k hk).1, hh_meas, fun k hk ↦ (hcond k hk).2.1,
    fun k hk ↦ (hcond k hk).2.2.1, hsub_ae, fun k hk ↦ (hcond k hk).2.2.2, hthm'.1, hthm'.2.1,
    hthm'.2.2.1.trans (hthm'.2.2.2 hℓ_le)⟩

end NonsmoothNonVacuous

/-! ### 4. Geometric Median & Smooth Composite Non-Vacuity (Lemma 9 & Theorem 3) -/

section CompositeNonVacuous

private def pilotAnchor (m : ℕ) (hm : 0 < m) (v : Fin m → Bool) : Hilb2 :=
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  ProbabilityTheory.empiricalGeometricMedian
    (fun j : Fin m ↦ e0 + (if v j then (1 : ℝ) else -1) • e1)

private def shiftedState (m T : ℕ) (hm : 0 < m) (η lam : ℝ) (B : Fin (m + T) → Bool) :
    ℕ → Hilb2
  | 0 => e0
  | k + 1 =>
    let c := pilotAnchor m hm (prefixProj (m + T) m B)
    let xk := shiftedState m T hm η lam B k
    let gk := xk + smoothNoise (m + T) (m + k) B
    prox ballInd (linearDecayStepSize η T k)
      (xk - linearDecayStepSize η T k • (c + clip (gk - c) lam))

private lemma shiftedState_factor (m T : ℕ) (hm : 0 < m) (η lam : ℝ) :
    ∀ k ≤ T, ∃ φ : (Fin (m + k) → Bool) → Hilb2,
      ∀ B, shiftedState m T hm η lam B k = φ (prefixProj (m + T) (m + k) B) := by
  intro k hk
  induction k with
  | zero => exact ⟨fun _ ↦ e0, fun _ ↦ rfl⟩
  | succ s ih =>
    obtain ⟨φ, hφ⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨fun v ↦
      let vm : Fin m → Bool := fun j ↦ v ⟨j.1, by omega⟩
      let vs : Fin (m + s) → Bool := fun j ↦ v ⟨j.1, by omega⟩
      let c := pilotAnchor m hm vm
      let xs := φ vs
      let gs := xs + (if v (Fin.last (m + s)) then (1 : ℝ) else -1) • e1
      prox ballInd (linearDecayStepSize η T s)
        (xs - linearDecayStepSize η T s • (c + clip (gs - c) lam)), fun B ↦ ?_⟩
    have hsT : m + s < m + T := Nat.add_lt_add_left (Nat.lt_of_succ_le hk) m
    have hvm : (fun j : Fin m ↦ prefixProj (m + T) (m + (s + 1)) B ⟨j.1, by omega⟩) =
        prefixProj (m + T) m B := by
      ext j; simp [prefixProj, show j.1 < m + T by omega]
    have hvs : (fun j : Fin (m + s) ↦ prefixProj (m + T) (m + (s + 1)) B ⟨j.1, by omega⟩) =
        prefixProj (m + T) (m + s) B := by
      ext j; simp [prefixProj, show j.1 < m + T by omega]
    have hlast : prefixProj (m + T) (m + (s + 1)) B (Fin.last (m + s)) = B ⟨m + s, hsT⟩ := by
      simp [prefixProj, Fin.last, hsT]
    dsimp only [shiftedState, smoothNoise]
    rw [hφ B, hvm, hvs, hlast, dite_eq_left_of_eq_true (eq_true hsT)]

private lemma shiftedState_eq_iter (m T : ℕ) (hm : 0 < m) (η lam : ℝ) (B : Fin (m + T) → Bool) :
    ∀ k, shiftedState m T hm η lam B k =
      shiftedProxClippedSgdIter ballInd e0 (pilotAnchor m hm (prefixProj (m + T) m B))
        (fun j ↦ shiftedState m T hm η lam B j + smoothNoise (m + T) (m + j) B) η lam T k
  | 0 => rfl
  | k + 1 => by
    simp only [shiftedState, shiftedProxClippedSgdIter_succ,
      shiftedState_eq_iter m T hm η lam B k]

/-- Joint non-vacuity of Lemma 9 (`geometric_median_anchor_concentration`) and Theorem 3
(`shifted_prox_clipped_sgd_composite_convergence`) on `EuclideanSpace ℝ (Fin 2)` with
`m = ⌈32 log 4⌉`, `T = m`, nontrivial indicator regularizer on `closedBall 0 2`, `p = 3 / 2`,
`σ = 1`, and `δ = 1 / 2`, firing `2 * m ≤ T + m` and `ℓ ≤ T`. -/
theorem composite_convergence_nonvacuous :
    let δ : ℝ := 1 / 2
    let m : ℕ := Nat.ceil (32 * Real.log (2 / δ))
    let T : ℕ := m
    let μ := bernoulliPiMeasure (m + T) ⟨1 / 2, by norm_num, by norm_num⟩
    let ℓ : ℝ := Real.log (16 / δ)
    let lam : ℝ := max (6 * 1 * 1 + 48 * 1) (1 * ((T : ℝ) / ℓ) ^ (1 / (3 / 2 : ℝ)))
    let η : ℝ := 1 / (128 * lam * ℓ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let r : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ ⨅ (_ : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2), (0 : EReal)
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ConvexOn ℝ Set.univ f ∧
    TauCeti.HasLipschitzGrad 1 f gradF ∧
    VariationalAnalysis.IsProperPotential r ∧
    Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | r q.1 ≤ q.2} ∧
    LowerSemicontinuous r ∧
    IsMinOn (TauCeti.erealCompositeObj f r) Set.univ xStar ∧
    r x₁ ≠ ⊤ ∧
    ‖x₁ - xStar‖ ≤ 1 ∧
    ∃ (ℋ ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin (m + T) → Bool)))
      (c : (Fin (m + T) → Bool) → EuclideanSpace ℝ (Fin 2))
      (g0 x g : ℕ → (Fin (m + T) → Bool) → EuclideanSpace ℝ (Fin 2)),
      ℋ m ≤ ℱ 0 ∧
      (∀ j < m, StronglyMeasurable[ℋ (j + 1)] (g0 j)) ∧
      (∀ j < m, Integrable (fun ω ↦ ‖g0 j ω - gradF x₁‖ ^ (3 / 2 : ℝ)) μ) ∧
      (∀ j < m, μ[g0 j | ℋ j] =ᵐ[μ] fun _ ↦ gradF x₁) ∧
      (∀ j < m, μ[fun ω ↦ ‖g0 j ω - gradF x₁‖ ^ (3 / 2 : ℝ) | ℋ j] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
      StronglyMeasurable[ℋ m] c ∧
      (∀ B, c B ∈ ProbabilityTheory.empiricalFrechetMedianSet (fun j : Fin m ↦ g0 j.1 B)) ∧
      (∀ k B, x k B = shiftedProxClippedSgdIter r x₁ (c B) (fun j ↦ g j B) η lam T k) ∧
      (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
      (∀ k < T, Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ)) μ) ∧
      (∀ k < T, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω)) ∧
      (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
      (1 - δ / 2 ≤ μ.real {ω | ‖c ω - gradF x₁‖ ≤ 24 * 1} ∧
        μ.real {ω | 24 * 1 < ‖c ω - gradF x₁‖} ≤ δ / 2) ∧
      (∀ ω, r (x T ω) ≠ ⊤) ∧
      1 - δ ≤ μ.real {ω |
        (f (x T ω) + (r (x T ω)).toReal) - (f xStar + (r xStar).toReal) ≤
          256 * 1 * lam * ℓ / (T : ℝ) ∧
        ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * 1} ∧
      256 * 1 * lam * ℓ / (T : ℝ) ≤
        3072 * 1 * 1 ^ 2 * ℓ / ((T + m : ℕ) : ℝ) +
          12544 * (2 : ℝ) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) * 1 * 1 *
            (ℓ / ((T + m : ℕ) : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) := by
  intro δ m T μ ℓ lam η f gradF r xStar x₁
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm_ge32 : 32 ≤ m := by
    have h1 : (32 : ℝ) ≤ 32 * Real.log (2 / δ) := by
      have h4 : Real.log (2 / δ) = 2 * Real.log 2 := by
        rw [show (2 / δ : ℝ) = 2 ^ 2 by norm_num [δ], Real.log_pow]; norm_num
      linarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hm : 0 < m := by omega
  let c : (Fin (m + T) → Bool) → Hilb2 := fun B ↦ pilotAnchor m hm (prefixProj (m + T) m B)
  let x : ℕ → (Fin (m + T) → Bool) → Hilb2 := fun k B ↦ shiftedState m T hm η lam B k
  let ℋ : Filtration ℕ (inferInstance : MeasurableSpace (Fin (m + T) → Bool)) :=
    { seq := fun j ↦ prefixFiltration (m + T) (min j m)
      mono' := fun j₁ j₂ hj ↦ (prefixFiltration (m + T)).mono (by omega)
      le' := fun j ↦ (prefixFiltration (m + T)).le (min j m) }
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin (m + T) → Bool)) :=
    { seq := fun k ↦ prefixFiltration (m + T) (m + k)
      mono' := fun k₁ k₂ hk ↦ (prefixFiltration (m + T)).mono (Nat.add_le_add_left hk m)
      le' := fun k ↦ (prefixFiltration (m + T)).le (m + k) }
  let g0 : ℕ → (Fin (m + T) → Bool) → Hilb2 := fun j B ↦ e0 + smoothNoise (m + T) j B
  let g : ℕ → (Fin (m + T) → Bool) → Hilb2 := fun k B ↦ x k B + smoothNoise (m + T) (m + k) B
  have hpilot : ℋ m ≤ ℱ 0 := by
    change prefixFiltration (m + T) (min m m) ≤ prefixFiltration (m + T) (m + 0)
    simp
  have hg0_cond : ∀ j < m,
      StronglyMeasurable[ℋ (j + 1)] (g0 j) ∧
      Integrable (fun B ↦ ‖g0 j B - gradF x₁‖ ^ (3 / 2 : ℝ)) μ ∧
      μ[g0 j | ℋ j] =ᵐ[μ] (fun _ ↦ gradF x₁) ∧
      μ[fun B ↦ ‖g0 j B - gradF x₁‖ ^ (3 / 2 : ℝ) | ℋ j] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ) := by
    intro j hj
    have hjN : j < m + T := hj.trans_le (Nat.le_add_right m T)
    have hmin_j : min j m = j := Nat.min_eq_left hj.le
    have hmin_j1 : min (j + 1) m = j + 1 := Nat.min_eq_left hj
    have hadd := condExp_add_smoothNoise hjN (le_rfl : j ≤ j)
      (stronglyMeasurable_const : StronglyMeasurable[prefixFiltration (m + T) j] (fun _ ↦ e0))
    refine ⟨?_, hadd.2.1, ?_, ?_⟩
    · change StronglyMeasurable[prefixFiltration (m + T) (min (j + 1) m)] (g0 j)
      rw [hmin_j1]; exact hadd.1
    · change μ[g0 j | prefixFiltration (m + T) (min j m)] =ᵐ[μ] _
      rw [hmin_j]; exact hadd.2.2.1
    · change μ[fun B ↦ ‖g0 j B - e0‖ ^ (3 / 2 : ℝ) | prefixFiltration (m + T) (min j m)] ≤ᵐ[μ] _
      rw [hmin_j]; exact hadd.2.2.2
  have hc_meas : StronglyMeasurable[ℋ m] c := by
    change StronglyMeasurable[prefixFiltration (m + T) (min m m)] c
    rw [min_self]
    exact stronglyMeasurable_of_factor_prefix c (pilotAnchor m hm) fun _ ↦ rfl
  have hc_med :
      ∀ B, c B ∈ ProbabilityTheory.empiricalFrechetMedianSet (fun j : Fin m ↦ g0 j.1 B) :=
    fun B ↦ by
      have hsam : (fun j : Fin m ↦ g0 j.1 B) =
          fun j : Fin m ↦ e0 + (if prefixProj (m + T) m B j then (1 : ℝ) else -1) • e1 := by
        ext j; simp [g0, smoothNoise, prefixProj, show j.1 < m + T by omega]
      rw [hsam]
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
      exact ProbabilityTheory.empiricalGeometricMedian_mem_empiricalFrechetMedianSet _
  have hlem9 := geometric_median_anchor_concentration (E := Hilb2) (μ := μ) (ℋ := ℋ)
    (p := 3 / 2) (σ := 1) (δ := δ) (m := m) (by norm_num) zero_le_one (by norm_num [δ])
    (by norm_num [δ]) rfl (fun j hj ↦ (hg0_cond j hj).1) (fun j hj ↦ (hg0_cond j hj).2.1)
    (fun j hj ↦ (hg0_cond j hj).2.2.2) hc_meas hc_med
  have hx_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (x k) := fun k hk ↦ by
    obtain ⟨φ, hφ⟩ := shiftedState_factor m T hm η lam k hk
    exact stronglyMeasurable_of_factor_prefix (x k) φ hφ
  have hg_cond : ∀ k < T,
      StronglyMeasurable[ℱ (k + 1)] (g k) ∧
      Integrable (fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ)) μ ∧
      μ[g k | ℱ k] =ᵐ[μ] (fun B ↦ gradF (x k B)) ∧
      μ[fun B ↦ ‖g k B - gradF (x k B)‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ]
        fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ) := fun k hk ↦ by
    have hmk : m + k < m + T := Nat.add_lt_add_left hk m
    have hadd := condExp_add_smoothNoise hmk (le_rfl : m + k ≤ m + k) (hx_meas k hk.le)
    refine ⟨?_, hadd.2.1, ?_, ?_⟩
    · change StronglyMeasurable[prefixFiltration (m + T) (m + (k + 1))] (g k)
      rw [← add_assoc]; exact hadd.1
    · exact hadd.2.2.1
    · exact hadd.2.2.2
  have hx₁_le : ‖x₁ - xStar‖ ≤ 1 := by simp [x₁, xStar, show x₁ = e0 from rfl, norm_e0]
  have hx_eq : ∀ k B,
      x k B = shiftedProxClippedSgdIter ballInd e0 (c B) (fun j ↦ g j B) η lam T k :=
    fun k B ↦ shiftedState_eq_iter m T hm η lam B k
  have hx_fn :
      (fun k B ↦ shiftedProxClippedSgdIter ballInd e0 (c B) (fun j ↦ g j B) η lam T k) = x :=
    funext fun k ↦ funext fun B ↦ (hx_eq k B).symm
  have hthm := shifted_prox_clipped_sgd_composite_convergence (E := Hilb2) (μ := μ)
    (ℋ := ℋ) (ℱ := ℱ) (f := f) (gradF := gradF) (r := ballInd) (xStar := xStar) (x₁ := e0)
    (R := 1) (L := 1) (p := 3 / 2) (σ := 1) (δ := δ) (T := T) (m := m) (ℓ := ℓ) (lam := lam)
    (η := η) convexOn_half_norm_sq TauCeti.hasLipschitzGrad_half_norm_sq zero_lt_one ballInd_proper
    ballInd_convex ballInd_lsc isMinOn_half_norm_sq_ballInd ballInd_e0_ne_top
    (by simp [xStar, norm_e0]) zero_lt_one (by norm_num) (by norm_num) zero_le_one (by omega)
    (by norm_num [δ]) (by norm_num [δ]) rfl hpilot (fun j hj ↦ (hg0_cond j hj).1)
    (fun j hj ↦ (hg0_cond j hj).2.1) (fun j hj ↦ (hg0_cond j hj).2.2.2) hc_meas hc_med rfl rfl
    rfl (g := g) (fun k hk ↦ (hg_cond k hk).1)
    (fun k hk ↦ by
      have heq : (fun ω ↦ ‖g k ω - gradF (shiftedProxClippedSgdIter ballInd e0 (c ω)
          (fun j ↦ g j ω) η lam T k)‖ ^ (3 / 2 : ℝ)) =
          (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ)) :=
        funext fun ω ↦ by rw [← hx_eq k ω]
      exact heq ▸ (hg_cond k hk).2.1)
    (fun k hk ↦ by
      have heq : (fun ω ↦ gradF (shiftedProxClippedSgdIter ballInd e0 (c ω)
          (fun j ↦ g j ω) η lam T k)) = (fun ω ↦ gradF (x k ω)) :=
        funext fun ω ↦ by rw [← hx_eq k ω]
      exact heq ▸ (hg_cond k hk).2.2.1)
    (fun k hk ↦ by
      have heq : (fun ω ↦ ‖g k ω - gradF (shiftedProxClippedSgdIter ballInd e0 (c ω)
          (fun j ↦ g j ω) η lam T k)‖ ^ (3 / 2 : ℝ)) =
          (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ)) :=
        funext fun ω ↦ by rw [← hx_eq k ω]
      exact heq ▸ (hg_cond k hk).2.2.2)
  have hthm' :
      (∀ ω, ballInd (x T ω) ≠ ⊤) ∧
      1 - δ ≤ μ.real {ω |
        (f (x T ω) + (ballInd (x T ω)).toReal) - (f xStar + (ballInd xStar).toReal) ≤
          256 * 1 * lam * ℓ / (T : ℝ) ∧
        ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * 1} ∧
      (ℓ ≤ (T : ℝ) →
        256 * 1 * lam * ℓ / (T : ℝ) ≤
          1536 * 1 * 1 ^ 2 * ℓ / (T : ℝ) +
            12544 * 1 * 1 * (ℓ / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) ∧
      (2 * m ≤ T + m →
        ℓ ≤ (T : ℝ) ∧
        1536 * 1 * 1 ^ 2 * ℓ / (T : ℝ) +
          12544 * 1 * 1 * (ℓ / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) ≤
          3072 * 1 * 1 ^ 2 * ℓ / ((T + m : ℕ) : ℝ) +
            12544 * (2 : ℝ) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ)) * 1 * 1 *
              (ℓ / ((T + m : ℕ) : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) := by
    rw [← hx_fn]
    exact hthm
  obtain ⟨hℓT, hrate_comp⟩ := hthm'.2.2.2 (by omega)
  have hr_eq : ballInd = r := rfl
  rw [hr_eq] at hx_eq hthm'
  exact ⟨convexOn_half_norm_sq, TauCeti.hasLipschitzGrad_half_norm_sq, ballInd_proper,
    ballInd_convex, ballInd_lsc, isMinOn_half_norm_sq_ballInd, ballInd_e0_ne_top, hx₁_le,
    ℋ, ℱ, c, g0, x, g, hpilot, fun j hj ↦ (hg0_cond j hj).1, fun j hj ↦ (hg0_cond j hj).2.1,
    fun j hj ↦ (hg0_cond j hj).2.2.1, fun j hj ↦ (hg0_cond j hj).2.2.2, hc_meas, hc_med, hx_eq,
    fun k hk ↦ (hg_cond k hk).1, fun k hk ↦ (hg_cond k hk).2.1, fun k hk ↦ (hg_cond k hk).2.2.1,
    fun k hk ↦ (hg_cond k hk).2.2.2, hlem9, hthm'.1, hthm'.2.1, (hthm'.2.2.1 hℓT).trans hrate_comp⟩

end CompositeNonVacuous

/-! ### 5. Minimax Oracle Lower Bounds Non-Vacuity (Propositions 1–3) -/

section LowerBoundsNonVacuous

/-- Joint non-vacuity of Propositions 1–3 (`smooth_oracle_lower_bound`,
`nonsmooth_composite_oracle_lower_bound`, `corrupted_smooth_oracle_lower_bound`) on a
non-degenerate `Bernoulli(1/2)` randomized adaptive algorithm (`Xi = Bool`) with horizon `T = 2`,
corruption budget `q = 1`, `p = 3 / 2`, and `δ = 1 / 8`. -/
theorem lower_bounds_nonvacuous :
    let T : ℕ := 2
    let b : ℝ := Real.log (1 / (4 * (1 / 8 : ℝ)))
    let μXi : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let query : (k : ℕ) → Bool → (Fin k → ℝ) → ℝ := fun k ξ hist ↦
      if hk : 0 < k then (if ξ then (1 / 8 : ℝ) else -1 / 8) + hist ⟨0, hk⟩ / 2 else 0
    let out : Bool → (Fin T → ℝ) → ℝ := fun ξ _ ↦ if ξ then 1 / 4 else -1 / 4
    IsProbabilityMeasure μXi ∧
    (∀ k < T, Measurable (fun p : Bool × (Fin k → ℝ) ↦ query k p.1 p.2)) ∧
    Measurable (fun p : Bool × (Fin T → ℝ) ↦ out p.1 p.2) ∧
    (∃ (s : ℝ) (f gradF : ℝ → ℝ) (xStar : ℝ)
        (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
        (ℱ : Filtration ℕ mΩ) (seed : Ω → Bool) (x g : ℕ → Ω → ℝ) (xHat : Ω → ℝ),
        IsProbabilityMeasure μ ∧
        (s = 1 ∨ s = -1) ∧ ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f gradF ∧
        IsMinOn f Set.univ xStar ∧ ‖(0 : ℝ) - xStar‖ ≤ 1 ∧
        Measurable[ℱ 0] seed ∧ Measure.map seed μ = μXi ∧ Measurable xHat ∧
        (∀ k < T, StronglyMeasurable[ℱ k] (x k)) ∧
        (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
        (∀ k < T, ∀ ω, x k ω = query k (seed ω) (fun j : Fin k ↦ g j.1 ω)) ∧
        (∀ ω, xHat ω = out (seed ω) (fun k : Fin T ↦ g k.1 ω)) ∧
        (∀ k < T, Integrable (fun ω ↦ g k ω - gradF (x k ω)) μ) ∧
        (∀ k < T, μ[fun ω ↦ g k ω - gradF (x k ω) | ℱ k] =ᵐ[μ] 0) ∧
        (∀ k < T, Integrable (x k) μ → μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω)) ∧
        (∀ k < T, Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ)) μ) ∧
        (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ]
          fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
        2 * (1 / 8 : ℝ) ≤ μ.real {ω |
          min (1 * 1 ^ 2 / 2) ((1 * 1 / 4) * (b / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) ≤
            f (xHat ω) - f xStar}) ∧
    (∃ (s : ℝ) (f : ℝ → ℝ) (hSub xStar : ℝ)
        (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
        (ℱ : Filtration ℕ mΩ) (seed : Ω → Bool) (x g : ℕ → Ω → ℝ) (xHat : Ω → ℝ),
        let r : ℝ → EReal := fun x ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then (0 : EReal) else ⊤
        IsProbabilityMeasure μ ∧
        (s = 1 ∨ s = -1) ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith (Real.toNNReal 1) f ∧
        VariationalAnalysis.IsProperPotential r ∧ Convex ℝ {q : ℝ × ℝ | r q.1 ≤ q.2} ∧
        LowerSemicontinuous r ∧
        (∀ z, hSub ∈ TauCeti.subdifferential (innerₗ ℝ) (fun y ↦ (f y : EReal)) z) ∧
        IsMinOn (TauCeti.erealCompositeObj f r) Set.univ xStar ∧
        r 0 ≠ ⊤ ∧ ‖(0 : ℝ) - xStar‖ ≤ 1 ∧
        Measurable[ℱ 0] seed ∧ Measure.map seed μ = μXi ∧ Measurable xHat ∧
        (∀ k < T, StronglyMeasurable[ℱ k] (x k)) ∧
        (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
        (∀ k < T, ∀ ω, x k ω = query k (seed ω) (fun j : Fin k ↦ g j.1 ω)) ∧
        (∀ ω, xHat ω = out (seed ω) (fun k : Fin T ↦ g k.1 ω)) ∧
        (∀ k < T, Integrable (g k) μ) ∧
        (∀ k < T, μ[g k | ℱ k] =ᵐ[μ] fun _ ↦ hSub) ∧
        (∀ k < T, Integrable (fun ω ↦ ‖g k ω - hSub‖ ^ (3 / 2 : ℝ)) μ) ∧
        (∀ k < T, μ[fun ω ↦ ‖g k ω - hSub‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ]
          fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
        2 * (1 / 8 : ℝ) ≤ μ.real {ω |
          ((f xStar + (r xStar).toReal +
            min (1 * 1) ((1 * 1 / 2) * (b / (T : ℝ)) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) : ℝ) :
              EReal) ≤
            TauCeti.erealCompositeObj f r (xHat ω)}) ∧
    (∃ (s : ℝ) (f gradF : ℝ → ℝ) (xStar : ℝ)
        (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
        (ℱ : Filtration ℕ mΩ) (seed : Ω → Bool) (x g gTilde : ℕ → Ω → ℝ)
        (xHat : Ω → ℝ),
        IsProbabilityMeasure μ ∧
        (s = 1 ∨ s = -1) ∧ ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f gradF ∧
        IsMinOn f Set.univ xStar ∧ ‖(0 : ℝ) - xStar‖ ≤ 1 ∧
        Measurable[ℱ 0] seed ∧ Measure.map seed μ = μXi ∧ Measurable xHat ∧
        (∀ k < T, StronglyMeasurable[ℱ k] (x k)) ∧
        (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k)) ∧
        (∀ k < T, StronglyMeasurable[ℱ (k + 1)] (gTilde k)) ∧
        (∀ k < T, ∀ ω, x k ω = query k (seed ω) (fun j : Fin k ↦ gTilde j.1 ω)) ∧
        (∀ ω, xHat ω = out (seed ω) (fun k : Fin T ↦ gTilde k.1 ω)) ∧
        (∀ k < T, Integrable (fun ω ↦ g k ω - gradF (x k ω)) μ) ∧
        (∀ k < T, μ[fun ω ↦ g k ω - gradF (x k ω) | ℱ k] =ᵐ[μ] 0) ∧
        (∀ k < T, Integrable (x k) μ → μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω)) ∧
        (∀ k < T, Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ)) μ) ∧
        (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ (3 / 2 : ℝ) | ℱ k] ≤ᵐ[μ]
          fun _ ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) ∧
        (∀ ω, ∑ k ∈ Finset.range T, (if gTilde k ω ≠ g k ω then (1 : ℝ) else 0) ≤ (1 : ℝ)) ∧
        1 / 4 ≤ μ.real {ω |
          (1 / 2 : ℝ) * min (1 * 1)
              ((1 / 2 : ℝ) * ((1 : ℝ) / (2 * (T : ℝ))) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) ≤
            f (xHat ω) - f xStar}) := by
  intro T b μXi query out
  have hT : b ≤ (T : ℝ) := by
    have hb : b = Real.log 2 := by dsimp only [b]; norm_num
    rw [hb]; linarith [Real.log_two_lt_d9, show (T : ℝ) = 2 by norm_num [T]]
  have hq : ∀ k < T, Measurable (fun p : Bool × (Fin k → ℝ) ↦ query k p.1 p.2) := by
    intro k _
    dsimp only [query]
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceDIte]
      have hfst : Measurable (fun p : Bool × (Fin k → ℝ) ↦
          if p.1 then (1 / 8 : ℝ) else -1 / 8) :=
        (measurable_of_finite (fun b : Bool ↦ if b then (1 / 8 : ℝ) else -1 / 8)).comp
          measurable_fst
      have hsnd : Measurable (fun p : Bool × (Fin k → ℝ) ↦ p.2 ⟨0, hk⟩ / 2) :=
        ((measurable_pi_apply (⟨0, hk⟩ : Fin k)).comp measurable_snd).div_const 2
      exact hfst.add hsnd
    · simp only [hk, ↓reduceDIte]
      exact measurable_const
  have ho : Measurable (fun p : Bool × (Fin T → ℝ) ↦ out p.1 p.2) :=
    (measurable_of_finite (fun ξ : Bool ↦ if ξ then (1 / 4 : ℝ) else -1 / 4)).comp measurable_fst
  obtain ⟨s₁, f₁, grad₁, xs₁, Ω₁, m₁, μ₁, ip₁, ℱ₁, seed₁, x₁, g₁, xHat₁,
      hs₁, hc₁, hsm₁, hm₁, hd₁, hseedm₁, hmap₁, hxhatm₁, hxm₁, hgm₁, hqx₁, ho₁, hdi₁, hdm₁,
      hce₁, hpi₁, hcm₁, hp₁⟩ :=
    smooth_oracle_lower_bound (μXi := μXi) (L := 1) (R := 1) (σ := 1) (p := 3 / 2) (δ := 1 / 8)
      (T := T) zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      hT query out hq ho
  obtain ⟨s₂, f₂, hSub₂, xs₂, Ω₂, m₂, μ₂, ip₂, ℱ₂, seed₂, x₂, g₂, xHat₂,
      hs₂, hc₂, hl₂, hrp₂, hrc₂, hrl₂, hsub₂, hm₂, hr0₂, hd₂, hseedm₂, hmap₂, hxhatm₂, hxm₂,
      hgm₂, hqx₂, ho₂, hgi₂, hge₂, hpi₂, hcm₂, hp₂⟩ :=
    nonsmooth_composite_oracle_lower_bound (μXi := μXi) (G := 1) (R := 1) (σ := 1) (p := 3 / 2)
      (δ := 1 / 8) (T := T) zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hT query out hq ho
  obtain ⟨s₃, f₃, grad₃, xs₃, Ω₃, m₃, μ₃, ip₃, ℱ₃, seed₃, x₃, g₃, gT₃, xHat₃,
      hs₃, hc₃, hsm₃, hm₃, hd₃, hseedm₃, hmap₃, hxhatm₃, hxm₃, hgm₃, hgTm₃, hqx₃, ho₃, hdi₃,
      hdm₃, hce₃, hpi₃, hcm₃, hbud₃, hp₃⟩ :=
    corrupted_smooth_oracle_lower_bound (μXi := μXi) (L := 1) (R := 1) (σ := 1) (p := 3 / 2)
      (T := T) (q := 1) zero_lt_one zero_lt_one zero_lt_one (by norm_num) le_rfl
      (by norm_num [T]) query out hq ho
  refine ⟨inferInstance, hq, ho,
    ⟨s₁, f₁, grad₁, xs₁, Ω₁, m₁, μ₁, ℱ₁, seed₁, x₁, g₁, xHat₁,
      ip₁, hs₁, hc₁, hsm₁, hm₁, hd₁, hseedm₁, hmap₁, hxhatm₁, hxm₁, hgm₁, hqx₁, ho₁, hdi₁,
      hdm₁, hce₁, hpi₁, hcm₁, hp₁⟩,
    ⟨s₂, f₂, hSub₂, xs₂, Ω₂, m₂, μ₂, ℱ₂, seed₂, x₂, g₂, xHat₂,
      ip₂, hs₂, hc₂, hl₂, hrp₂, hrc₂, hrl₂, hsub₂, hm₂, hr0₂, hd₂, hseedm₂, hmap₂, hxhatm₂,
      hxm₂, hgm₂, hqx₂, ho₂, hgi₂, hge₂, hpi₂, hcm₂, hp₂⟩,
    ⟨s₃, f₃, grad₃, xs₃, Ω₃, m₃, μ₃, ℱ₃, seed₃, x₃, g₃, gT₃, xHat₃,
      ip₃, hs₃, hc₃, hsm₃, hm₃, hd₃, hseedm₃, hmap₃, hxhatm₃, hxm₃, hgm₃, hgTm₃, hqx₃, ho₃,
      hdi₃, hdm₃, hce₃, hpi₃, hcm₃, by simpa using hbud₃, by simpa only [Nat.cast_one] using hp₃⟩⟩

end LowerBoundsNonVacuous

end Papers.arxiv_2610_18555

end

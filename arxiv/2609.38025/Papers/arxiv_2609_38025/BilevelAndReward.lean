/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Tianze Wang, Linjun Zhang,
   Yifan Hu, "Dr. OPD: Learning What to Follow for Optimal On-Policy Distillation of Large
   Language Models", arXiv:2609.38025 (v1), https://arxiv.org/abs/2609.38025. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Mathlib.MeasureTheory.Measure.Sum
public import Papers.arxiv_2609_38025.WeightedOPD
public import TauCeti.MeasureTheory.MeasurableSpace.List

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Bilevel Formulation, Token Credit Sensitivity, and Reward Improvement for Dr. OPD

Formalizes Section 3 and Appendix C (`app:local_analysis`, `app:inner_step`, `app:bilevel`,
`app:credit`, `app:lower_bound_proof`, `app:reward_improvement`) of
`main.tex` (`arXiv:2609.38025v1`).

## Main declarations

* `Papers.arxiv_2609_38025.IsFeasibleWeight`, `Papers.arxiv_2609_38025.innerMinimizers`,
  `Papers.arxiv_2609_38025.optimisticBilevelValue`,
  `Papers.arxiv_2609_38025.innerMinimizers_eq_of_exact_matching`: feasible weight box,
  optimistic bilevel formulation, and exact-matching weight invariance (`eq:bilevel`,
  `eq:optimistic_bilevel`, `app:bilevel`).
* `Papers.arxiv_2609_38025.tokenOccupancyMeasure`,
  `Papers.arxiv_2609_38025.integral_tokenOccupancyMeasure`,
  `Papers.arxiv_2609_38025.tokenOccupancyMeasure_real_univ`,
  `Papers.arxiv_2609_38025.occupancyInner`, `Papers.arxiv_2609_38025.occupancyNormSq`:
  unnormalized token-occupancy reference measure `μ` and scalar `L^2(μ)` pairing
  (`app:local_analysis`).
* `Papers.arxiv_2609_38025.oneStepUpdate`, `Papers.arxiv_2609_38025.vanillaOneStepUpdate`,
  `Papers.arxiv_2609_38025.LocalRegularity`,
  `Papers.arxiv_2609_38025.integral_norm_le_sqrt_mass_mul_secondMoment`,
  `Papers.arxiv_2609_38025.norm_oneStepUpdate_sub_le`: one-step student update, local regularity
  bundle, and Cauchy--Schwarz bounds (`eq:one_step_update`, `ass:local_regularity`).
* `Papers.arxiv_2609_38025.lowerLevel_oneStepUpdate_le`,
  `Papers.arxiv_2609_38025.lowerLevel_oneStepUpdate_le_half`: lower-level objective descent
  (`app:inner_step`).
* `Papers.arxiv_2609_38025.tokenCredit`,
  `Papers.arxiv_2609_38025.hasDerivAt_reward_oneStepUpdate`,
  `Papers.arxiv_2609_38025.occupancyNormSq_tokenCredit_le`,
  `Papers.arxiv_2609_38025.hasDerivAt_reward_oneStepUpdate_atom`: token credit, Gâteaux
  derivative, `L^2(μ)` bound, and singleton atom sensitivity (`eq:reward_credit`,
  `eq:functional_credit`, `app:credit`).
* `Papers.arxiv_2609_38025.norm_oneStepUpdate_sub_vanilla_sq_le`,
  `Papers.arxiv_2609_38025.reward_oneStepUpdate_ge_surrogate`: quadratic reward lower bound
  (`prop:reward_lower_bound`, `eq:reward_lower_bound`, `app:lower_bound_proof`).
* `Papers.arxiv_2609_38025.clipWeight`, `Papers.arxiv_2609_38025.optimalWeight`,
  `Papers.arxiv_2609_38025.surrogate_complete_square`,
  `Papers.arxiv_2609_38025.surrogate_le_at_optimalWeight`,
  `Papers.arxiv_2609_38025.optimalWeight_eq_of_surrogate_ge`,
  `Papers.arxiv_2609_38025.first_order_optimality_optimalWeight`,
  `Papers.arxiv_2609_38025.sub_one_mul_credit_ge_sq_div`,
  `Papers.arxiv_2609_38025.reward_improvement_over_vanilla`,
  `Papers.arxiv_2609_38025.reward_improvement_bound_pos_iff`,
  `Papers.arxiv_2609_38025.oneStepUpdate_optimalWeight_eq_vanilla_of_ae_zero`,
  `Papers.arxiv_2609_38025.nonvacuity_reward_improvement_witness`: closed-form clipped update,
  reward improvement over vanilla OPD, positivity characterization, vanilla recovery, and joint
  two-token non-vacuity witness (`eq:weight_update`, `thm:reward_improvement`,
  `eq:reward_improvement`, `app:reward_improvement`).

## Source correspondence

From `main.tex`:

* `\label{eq:bilevel}`, `\label{app:bilevel}`:
  `IsFeasibleWeight`, `innerMinimizers`, `optimisticBilevelValue`,
  `optimisticBilevelValue_eq_of_attained`, `innerMinimizers_eq_zero_loss_of_exact_matching`,
  `innerMinimizers_eq_of_exact_matching`, `optimisticBilevelValue_eq_vanilla_of_exact_matching`.
* `\label{app:local_analysis}`,
  `\label{eq:one_step_update}`:
  `tokenOccupancyMeasure`, `tokenOccupancyMeasure_eq_sum_map_restrict`,
  `lintegral_tokenOccupancyMeasure`, `integral_tokenOccupancyMeasure`,
  `tokenOccupancyMeasure_univ`, `tokenOccupancyMeasure_real_univ`, `occupancyInner`,
  `occupancyNormSq`, `oneStepUpdate`, `vanillaOneStepUpdate`, `teacherSecondMoment`,
  `LocalRegularity`, `integral_norm_le_sqrt_mass_mul_secondMoment`, `norm_oneStepUpdate_sub_le`.
* `\label{app:inner_step}`: `lowerLevel_oneStepUpdate_le`, `lowerLevel_oneStepUpdate_le_half`.
* `\label{eq:reward_credit}`, `\label{app:credit}`:
  `tokenCredit`, `oneStepUpdate_one_add_smul`, `hasDerivAt_reward_oneStepUpdate`,
  `occupancyNormSq_tokenCredit_le`, `hasDerivAt_reward_oneStepUpdate_atom`,
  `oneStepUpdate_congr_ae`.
* `\label{prop:reward_lower_bound}`,
  `\label{app:lower_bound_proof}`:
  `norm_oneStepUpdate_sub_vanilla_sq_le`, `reward_oneStepUpdate_ge_surrogate`.
* `\label{eq:weight_update}`,
  `\label{app:reward_improvement}`:
  `clipWeight`, `optimalWeight`, `surrogate_complete_square`, `surrogate_le_at_optimalWeight`,
  `optimalWeight_eq_of_surrogate_ge`, `first_order_optimality_optimalWeight`,
  `sub_one_mul_credit_ge_sq_div`, `reward_improvement_over_vanilla`,
  `reward_improvement_bound_pos_iff`, `oneStepUpdate_optimalWeight_eq_vanilla_of_ae_zero`,
  `nonvacuity_reward_improvement_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

namespace TauCeti
export PaperLib.Optimization (IsLipschitzGradOn)
end TauCeti

namespace Papers.arxiv_2609_38025

/-! ### Feasible weight box and optimistic bilevel formulation -/

section Bilevel

variable {Ω S V E : Type*}

/-- Pointwise feasible weight-box condition `0 < w_min < 1 < w_max` and
`w s v ∈ [w_min, w_max]` for all `(s, v)`. -/
def IsFeasibleWeight (w_min w_max : ℝ) (w : S → V → ℝ) : Prop :=
  0 < w_min ∧ w_min < 1 ∧ 1 < w_max ∧ ∀ s v, w_min ≤ w s v ∧ w s v ≤ w_max

/-- Unfolding lemma for `IsFeasibleWeight`. -/
theorem isFeasibleWeight_def (w_min w_max : ℝ) (w : S → V → ℝ) :
    IsFeasibleWeight w_min w_max w =
      (0 < w_min ∧ w_min < 1 ∧ 1 < w_max ∧ ∀ s v, w_min ≤ w s v ∧ w s v ≤ w_max) := by rfl

@[simp, grind =]
theorem isFeasibleWeight_iff {w_min w_max : ℝ} {w : S → V → ℝ} :
    IsFeasibleWeight w_min w_max w ↔
      0 < w_min ∧ w_min < 1 ∧ 1 < w_max ∧ ∀ s v, w_min ≤ w s v ∧ w s v ≤ w_max := by rfl

theorem isFeasibleWeight_curry_iff {w_min w_max : ℝ} {w : S × V → ℝ} :
    IsFeasibleWeight w_min w_max (Function.curry w) ↔
      0 < w_min ∧ w_min < 1 ∧ 1 < w_max ∧ ∀ p : S × V, w_min ≤ w p ∧ w p ≤ w_max := by
  simp [isFeasibleWeight_iff, Prod.forall]

/-- Every feasible weight function is strictly positive everywhere. -/
theorem IsFeasibleWeight.pos {w_min w_max : ℝ} {w : S → V → ℝ}
    (hw : IsFeasibleWeight w_min w_max w) (s : S) (v : V) : 0 < w s v :=
  hw.1.trans_le (hw.2.2.2 s v).1

/-- Unit weight `w ≡ 1` lies in the feasible box whenever `0 < w_min < 1 < w_max`. -/
theorem isFeasibleWeight_one {w_min w_max : ℝ}
    (hmin_pos : 0 < w_min) (hmin_lt : w_min < 1) (hmax_gt : 1 < w_max) :
    IsFeasibleWeight w_min w_max (fun (_ : S) (_ : V) ↦ (1 : ℝ)) :=
  ⟨hmin_pos, hmin_lt, hmax_gt, fun _ _ ↦ ⟨hmin_lt.le, hmax_gt.le⟩⟩

variable [MeasurableSpace Ω] [Fintype V]

/-- Inner lower-level minimizer set `Θ(w) = argmin_{θ ∈ P} D_w(θ)`. -/
def innerMinimizers (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (P : Set E) (w : S → V → ℝ) : Set E :=
  {θ ∈ P | ∀ θ' ∈ P,
    weightedOPDObjective ℙ steps pStudent pTeacher w θ ≤
      weightedOPDObjective ℙ steps pStudent pTeacher w θ'}

/-- Unfolding lemma for `innerMinimizers`. -/
theorem innerMinimizers_def (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (P : Set E) (w : S → V → ℝ) :
    innerMinimizers ℙ steps pStudent pTeacher P w =
      {θ ∈ P | ∀ θ' ∈ P,
        weightedOPDObjective ℙ steps pStudent pTeacher w θ ≤
          weightedOPDObjective ℙ steps pStudent pTeacher w θ'} := by rfl

@[simp, grind =]
theorem mem_innerMinimizers_iff {ℙ : Measure Ω} {steps : Ω → List (S × V)}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {P : Set E} {w : S → V → ℝ} {θ : E} :
    θ ∈ innerMinimizers ℙ steps pStudent pTeacher P w ↔
      θ ∈ P ∧ ∀ θ' ∈ P,
        weightedOPDObjective ℙ steps pStudent pTeacher w θ ≤
          weightedOPDObjective ℙ steps pStudent pTeacher w θ' := by rfl

/-- Optimistic bilevel optimal value `sup_{w ∈ W} sup_{θ ∈ Θ(w)} R(θ)`. -/
def optimisticBilevelValue (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (P : Set E) (R : E → ℝ)
    (w_min w_max : ℝ) : ℝ :=
  sSup ((fun w ↦ sSup (R '' innerMinimizers ℙ steps pStudent pTeacher P w)) ''
    {w | IsFeasibleWeight w_min w_max w})

/-- Unfolding lemma for `optimisticBilevelValue`. -/
theorem optimisticBilevelValue_def (ℙ : Measure Ω) (steps : Ω → List (S × V))
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (P : Set E) (R : E → ℝ)
    (w_min w_max : ℝ) :
    optimisticBilevelValue ℙ steps pStudent pTeacher P R w_min w_max =
      sSup ((fun w ↦ sSup (R '' innerMinimizers ℙ steps pStudent pTeacher P w)) ''
        {w | IsFeasibleWeight w_min w_max w}) := by rfl

/-- When `w* ∈ W` and `θ* ∈ Θ(w*)` attain the optimistic bilevel maximum and every feasible `w`
admits at least one inner minimizer, `optimisticBilevelValue` equals `R θ*`. -/
theorem optimisticBilevelValue_eq_of_attained {ℙ : Measure Ω} {steps : Ω → List (S × V)}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {P : Set E} {R : E → ℝ}
    {w_min w_max : ℝ} {wStar : S → V → ℝ} {θStar : E}
    (hwStar : IsFeasibleWeight w_min w_max wStar)
    (hθStar : θStar ∈ innerMinimizers ℙ steps pStudent pTeacher P wStar)
    (hne : ∀ w, IsFeasibleWeight w_min w_max w →
      (innerMinimizers ℙ steps pStudent pTeacher P w).Nonempty)
    (hmax : ∀ w, IsFeasibleWeight w_min w_max w →
      ∀ θ ∈ innerMinimizers ℙ steps pStudent pTeacher P w, R θ ≤ R θStar) :
    optimisticBilevelValue ℙ steps pStudent pTeacher P R w_min w_max = R θStar := by
  rw [optimisticBilevelValue_def]
  have hinner_le : ∀ w, IsFeasibleWeight w_min w_max w →
      sSup (R '' innerMinimizers ℙ steps pStudent pTeacher P w) ≤ R θStar := fun w hw ↦ by
    refine csSup_le ((hne w hw).image R) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmax w hw θ hθ
  have hinner_star : sSup (R '' innerMinimizers ℙ steps pStudent pTeacher P wStar) = R θStar := by
    refine le_antisymm (hinner_le wStar hwStar) (le_csSup ⟨R θStar, ?_⟩ ⟨θStar, hθStar, rfl⟩)
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmax wStar hwStar θ hθ
  refine le_antisymm (csSup_le ⟨_, ⟨wStar, hwStar, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩; exact hinner_le w hw
  · rw [← hinner_star]
    refine le_csSup ⟨R θStar, ?_⟩ ⟨wStar, hwStar, rfl⟩
    rintro _ ⟨w, hw, rfl⟩; exact hinner_le w hw

/-- When an exact teacher-matching student `θ₀ ∈ P` exists at `ℙ`-almost every visited context,
`innerMinimizers` for any positive weight function `w` coincides with the exact-matching set. -/
theorem innerMinimizers_eq_zero_loss_of_exact_matching {ℙ : Measure Ω} {steps : Ω → List (S × V)}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {P : Set E} {w : S → V → ℝ} {θ₀ : E}
    (hθ₀_mem : θ₀ ∈ P)
    (hθ₀_match : ∀ᵐ ω ∂ℙ, ∀ sv ∈ steps ω, ∀ v : V, pStudent θ₀ sv.1 v = pTeacher sv.1 v)
    (hw : ∀ s v, 0 < w s v) (hp : ∀ θ ∈ P, ∀ s v, 0 ≤ pStudent θ s v)
    (hq : ∀ s v, 0 < pTeacher s v)
    (hint : ∀ θ ∈ P, Integrable (fun ω ↦ ((steps ω).map fun sv ↦
      weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum) ℙ) :
    innerMinimizers ℙ steps pStudent pTeacher P w =
      {θ ∈ P | ∀ᵐ ω ∂ℙ, ∀ sv ∈ steps ω, ∀ v : V, pStudent θ sv.1 v = pTeacher sv.1 v} := by
  have hD₀ : weightedOPDObjective ℙ steps pStudent pTeacher w θ₀ = 0 :=
    (weightedOPDObjective_eq_zero_iff hw (hp θ₀ hθ₀_mem) hq (hint θ₀ hθ₀_mem)).mpr hθ₀_match
  ext θ
  simp only [mem_innerMinimizers_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hθ ↦ ?_
  rw [← weightedOPDObjective_eq_zero_iff hw (hp θ hθ) hq (hint θ hθ)]
  exact ⟨fun hmin ↦ le_antisymm (hD₀ ▸ hmin θ₀ hθ₀_mem)
      (weightedOPDObjective_nonneg ℙ steps pStudent pTeacher w θ hw (hp θ hθ) hq),
    fun hzero θ' hθ' ↦ hzero ▸
      weightedOPDObjective_nonneg ℙ steps pStudent pTeacher w θ' hw (hp θ' hθ') hq⟩

/-- Exact-matching invariance: if exact teacher matching is attainable in
`P` at `ℙ`-almost every visited context, any two positive weight functions `w₁, w₂` share the
exact same inner minimizer set `Θ(w₁) = Θ(w₂)`. -/
theorem innerMinimizers_eq_of_exact_matching {ℙ : Measure Ω} {steps : Ω → List (S × V)}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {P : Set E} {w₁ w₂ : S → V → ℝ} {θ₀ : E}
    (hθ₀_mem : θ₀ ∈ P)
    (hθ₀_match : ∀ᵐ ω ∂ℙ, ∀ sv ∈ steps ω, ∀ v : V, pStudent θ₀ sv.1 v = pTeacher sv.1 v)
    (hw₁ : ∀ s v, 0 < w₁ s v) (hw₂ : ∀ s v, 0 < w₂ s v)
    (hp : ∀ θ ∈ P, ∀ s v, 0 ≤ pStudent θ s v) (hq : ∀ s v, 0 < pTeacher s v)
    (hint₁ : ∀ θ ∈ P, Integrable (fun ω ↦ ((steps ω).map fun sv ↦
      weightedKLDiv w₁ sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum) ℙ)
    (hint₂ : ∀ θ ∈ P, Integrable (fun ω ↦ ((steps ω).map fun sv ↦
      weightedKLDiv w₂ sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum) ℙ) :
    innerMinimizers ℙ steps pStudent pTeacher P w₁ =
      innerMinimizers ℙ steps pStudent pTeacher P w₂ :=
  (innerMinimizers_eq_zero_loss_of_exact_matching hθ₀_mem hθ₀_match hw₁ hp hq hint₁).trans
    (innerMinimizers_eq_zero_loss_of_exact_matching hθ₀_mem hθ₀_match hw₂ hp hq hint₂).symm

/-- When exact teacher matching is attainable in `P` and `0 < w_min < 1 < w_max`, the optimistic
bilevel value collapses to the vanilla `w ≡ 1` inner-minimizer reward supremum. -/
theorem optimisticBilevelValue_eq_vanilla_of_exact_matching {ℙ : Measure Ω}
    {steps : Ω → List (S × V)} {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ}
    {P : Set E} {R : E → ℝ} {w_min w_max : ℝ} {θ₀ : E}
    (hmin_pos : 0 < w_min) (hmin_lt : w_min < 1) (hmax_gt : 1 < w_max)
    (hθ₀_mem : θ₀ ∈ P)
    (hθ₀_match : ∀ᵐ ω ∂ℙ, ∀ sv ∈ steps ω, ∀ v : V, pStudent θ₀ sv.1 v = pTeacher sv.1 v)
    (hp : ∀ θ ∈ P, ∀ s v, 0 ≤ pStudent θ s v) (hq : ∀ s v, 0 < pTeacher s v)
    (hint : ∀ w, IsFeasibleWeight w_min w_max w → ∀ θ ∈ P,
      Integrable (fun ω ↦ ((steps ω).map fun sv ↦
        weightedKLDiv w sv.1 (pStudent θ sv.1) (pTeacher sv.1)).sum) ℙ) :
    optimisticBilevelValue ℙ steps pStudent pTeacher P R w_min w_max =
      sSup (R '' innerMinimizers ℙ steps pStudent pTeacher P (fun _ _ ↦ 1)) := by
  have hw1 : IsFeasibleWeight w_min w_max (fun (_ : S) (_ : V) ↦ (1 : ℝ)) :=
    isFeasibleWeight_one hmin_pos hmin_lt hmax_gt
  have himg : ((fun w ↦ sSup (R '' innerMinimizers ℙ steps pStudent pTeacher P w)) ''
      {w | IsFeasibleWeight w_min w_max w}) =
      {sSup (R '' innerMinimizers ℙ steps pStudent pTeacher P (fun _ _ ↦ 1))} := by
    ext y
    simp only [mem_image, Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨fun _ _ ↦ 1, hw1, rfl⟩⟩
    rintro ⟨w, hw, rfl⟩
    rw [innerMinimizers_eq_of_exact_matching hθ₀_mem hθ₀_match hw.pos hw1.pos hp hq
      (hint w hw) (hint _ hw1)]
  rw [optimisticBilevelValue_def, himg, csSup_singleton]

end Bilevel

/-! ### Reference token-occupancy measure and scalar `L^2(μ)` pairing -/

section OccupancyMeasure

variable {Ω S V : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace V]

/-- Unnormalized token-occupancy reference measure `μ` on `S × V`,
defined as the countable sum over step indices `k : ℕ` of pushforwards of `ℙ` restricted to
`{ω | k < (steps ω).length}` under `ω ↦ (steps ω)[k]`. -/
def tokenOccupancyMeasure (ℙ : Measure Ω) (steps : Ω → List (S × V)) : Measure (S × V) :=
  Measure.sum fun k : ℕ ↦
    Measure.map (fun ω : {ω : Ω | k < (steps ω).length} ↦ (steps ω.1)[k]'ω.2)
      (Measure.comap Subtype.val (ℙ.restrict {ω : Ω | k < (steps ω).length}))

/-- Unfolding lemma for `tokenOccupancyMeasure`. -/
theorem tokenOccupancyMeasure_def (ℙ : Measure Ω) (steps : Ω → List (S × V)) :
    tokenOccupancyMeasure ℙ steps =
      Measure.sum fun k : ℕ ↦
        Measure.map (fun ω : {ω : Ω | k < (steps ω).length} ↦ (steps ω.1)[k]'ω.2)
          (Measure.comap Subtype.val (ℙ.restrict {ω : Ω | k < (steps ω).length})) := by rfl

private lemma measurableSet_length_gt {α : Type*} [MeasurableSpace α]
    {steps : Ω → List α} (hsteps : Measurable steps) (k : ℕ) :
    MeasurableSet {ω : Ω | k < (steps ω).length} := by
  change MeasurableSet ((fun ω ↦ (steps ω).length) ⁻¹' {n : ℕ | k < n})
  exact (TauCeti.measurable_list_length.comp hsteps) trivial

private lemma measurable_step_subtype {α : Type*} [MeasurableSpace α]
    {steps : Ω → List α} (hsteps : Measurable steps) (k : ℕ) :
    Measurable (fun ω : {ω : Ω | k < (steps ω).length} ↦ (steps ω.1)[k]'ω.2) := by
  by_cases hne : Nonempty {ω : Ω | k < (steps ω).length}
  · obtain ⟨ω₀⟩ := hne
    let a₀ : α := (steps ω₀.1)[k]'ω₀.2
    have hEq : (fun ω : {ω : Ω | k < (steps ω).length} ↦ (steps ω.1)[k]'ω.2) =
        fun ω ↦ (steps ω.1).getD k a₀ :=
      funext fun ω ↦ (List.getD_eq_getElem (steps ω.1) a₀ ω.2).symm
    rw [hEq]
    exact (TauCeti.measurable_list_getD k a₀).comp (hsteps.comp measurable_subtype_coe)
  · have hemp : IsEmpty {ω : Ω | k < (steps ω).length} := not_nonempty_iff.mp hne
    intro t _
    convert MeasurableSet.empty
    ext ω; exact (hemp.false ω).elim

private lemma comap_subtype_restrict_self (ℙ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    Measure.comap (Subtype.val : s → Ω) (ℙ.restrict s) = Measure.comap Subtype.val ℙ := by
  ext t ht
  rw [Measure.comap_apply _ Subtype.coe_injective
      (fun u hu ↦ (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr hu) _ ht,
    Measure.comap_apply _ Subtype.coe_injective
      (fun u hu ↦ (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr hu) _ ht,
    Measure.restrict_apply ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr ht)]
  have hsub : (Subtype.val '' t : Set Ω) ⊆ s := by rintro _ ⟨x, _, rfl⟩; exact x.2
  rw [inter_eq_left.mpr hsub]

private lemma sum_fin_getElem_eq_map_sum {α M : Type*} [AddCommMonoid M] (f : α → M) :
    ∀ l : List α, (∑ i : Fin l.length, f (l[i.1]'i.2)) = (l.map f).sum
  | [] => by simp
  | a :: tl => by
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.map_cons, List.sum_cons,
      sum_fin_getElem_eq_map_sum f tl]

private lemma tsum_dite_lt_length_eq_map_sum {α M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] (f : α → M) (l : List α) :
    (∑' k : ℕ, if hk : k < l.length then f (l[k]'hk) else 0) = (l.map f).sum := by
  rw [tsum_eq_sum (s := Finset.range l.length)]
  · rw [← Fin.sum_univ_eq_sum_range]
    have hEq : (fun i : Fin l.length ↦
        if hk : (i : ℕ) < l.length then f (l[(i : ℕ)]'hk) else 0) =
        fun i : Fin l.length ↦ f (l[i.1]'i.2) := funext fun i ↦ by simp [i.isLt]
    rw [hEq, sum_fin_getElem_eq_map_sum]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp [not_lt_of_ge hk]

/-- Ambient pushforward representation of `tokenOccupancyMeasure`: given any default pair
`p₀ : S × V`, `tokenOccupancyMeasure ℙ steps` equals the sum over `k : ℕ` of pushforwards of
`ℙ.restrict {ω | k < (steps ω).length}` under `ω ↦ (steps ω).getD k p₀`. -/
theorem tokenOccupancyMeasure_eq_sum_map_restrict (ℙ : Measure Ω) {steps : Ω → List (S × V)}
    (hsteps : Measurable steps) (p₀ : S × V) :
    tokenOccupancyMeasure ℙ steps =
      Measure.sum fun k : ℕ ↦
        (ℙ.restrict {ω : Ω | k < (steps ω).length}).map (fun ω ↦ (steps ω).getD k p₀) := by
  rw [tokenOccupancyMeasure_def]
  congr 1
  ext k B hB
  let s : Set Ω := {ω : Ω | k < (steps ω).length}
  have hs : MeasurableSet s := measurableSet_length_gt hsteps k
  have hget : Measurable fun ω : Ω ↦ (steps ω).getD k p₀ :=
    (TauCeti.measurable_list_getD k p₀).comp hsteps
  rw [comap_subtype_restrict_self ℙ hs,
    Measure.map_apply (measurable_step_subtype hsteps k) hB, Measure.map_apply hget hB,
    Measure.comap_apply _ Subtype.coe_injective
      (fun u hu ↦ (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr hu) _
      (measurable_step_subtype hsteps k hB),
    Measure.restrict_apply (hget hB)]
  congr 1
  ext ω
  simp only [mem_image, mem_preimage, Subtype.exists, mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hk, hmem, ⟨hBmem, rfl⟩⟩
    exact ⟨by rwa [List.getD_eq_getElem (steps hk) p₀ hmem], hmem⟩
  · rintro ⟨hmem, hk⟩
    exact ⟨ω, hk, ⟨by rwa [List.getD_eq_getElem (steps ω) p₀ hk] at hmem, rfl⟩⟩

/-- Tonelli identity for the Lebesgue integral against `tokenOccupancyMeasure`: for every
measurable `f : S × V → ℝ≥0∞`,
`∫⁻ p, f p ∂μ = ∫⁻ ω, ((steps ω).map f).sum ∂ℙ`. -/
theorem lintegral_tokenOccupancyMeasure (ℙ : Measure Ω) {steps : Ω → List (S × V)}
    (hsteps : Measurable steps) {f : S × V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂tokenOccupancyMeasure ℙ steps = ∫⁻ ω, ((steps ω).map f).sum ∂ℙ := by
  let F : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    if hk : k < (steps ω).length then f ((steps ω)[k]'hk) else 0
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k ↦ by
    let s : Set Ω := {ω : Ω | k < (steps ω).length}
    have hs : MeasurableSet s := measurableSet_length_gt hsteps k
    by_cases hne : Nonempty s
    · obtain ⟨ω₀⟩ := hne
      let p₀ := (steps ω₀.1)[k]'ω₀.2
      have hEq : F k = s.indicator (fun ω ↦ f ((steps ω).getD k p₀)) := funext fun ω ↦ by
        by_cases hk : k < (steps ω).length <;> simp [F, s, hk]
      rw [hEq]
      exact (hf.comp ((TauCeti.measurable_list_getD k p₀).comp hsteps)).indicator hs
    · have hEq : F k = 0 := funext fun ω ↦ by
        have hk : ¬ k < (steps ω).length := fun hk ↦ hne ⟨⟨ω, hk⟩⟩
        simp [F, hk]
      rw [hEq]; exact measurable_const
  rw [tokenOccupancyMeasure_def, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      (∫⁻ p, f p ∂Measure.map (fun ω : {ω : Ω | k < (steps ω).length} ↦ (steps ω.1)[k]'ω.2)
        (Measure.comap Subtype.val (ℙ.restrict {ω : Ω | k < (steps ω).length}))) =
      ∫⁻ ω, F k ω ∂ℙ := fun k ↦ by
    let s : Set Ω := {ω : Ω | k < (steps ω).length}
    have hs : MeasurableSet s := measurableSet_length_gt hsteps k
    rw [comap_subtype_restrict_self ℙ hs, lintegral_map hf (measurable_step_subtype hsteps k)]
    have hsub_eq : (fun ω : s ↦ f ((steps ω.1)[k]'ω.2)) = fun ω : s ↦ F k ω.1 :=
      funext fun ω ↦ by have hk : k < (steps ω.1).length := ω.2; simp [F, hk]
    have hind : s.indicator (F k) = F k := funext fun ω ↦ by
      by_cases hk : k < (steps ω).length <;> simp [F, s, hk]
    rw [hsub_eq, lintegral_subtype_comap hs (F k), ← lintegral_indicator hs (F k), hind]
  simp_rw [hterm, ← lintegral_tsum fun k ↦ (hF_meas k).aemeasurable]
  congr 1 with ω
  exact tsum_dite_lt_length_eq_map_sum f (steps ω)

/-- Bochner integral identity for `tokenOccupancyMeasure`: for any
strongly measurable and `μ`-integrable `f : S × V → G`,
`∫ p, f p ∂μ = ∫ ω, ((steps ω).map f).sum ∂ℙ`. -/
theorem integral_tokenOccupancyMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ℙ : Measure Ω) {steps : Ω → List (S × V)} (hsteps : Measurable steps)
    {f : S × V → G} (hf_meas : StronglyMeasurable f)
    (hf_int : Integrable f (tokenOccupancyMeasure ℙ steps)) :
    ∫ p, f p ∂tokenOccupancyMeasure ℙ steps = ∫ ω, ((steps ω).map f).sum ∂ℙ := by
  let F : ℕ → Ω → G := fun k ω ↦
    if hk : k < (steps ω).length then f ((steps ω)[k]'hk) else 0
  have hF_meas : ∀ k : ℕ, StronglyMeasurable (F k) := fun k ↦ by
    let s : Set Ω := {ω : Ω | k < (steps ω).length}
    have hs : MeasurableSet s := measurableSet_length_gt hsteps k
    by_cases hne : Nonempty s
    · obtain ⟨ω₀⟩ := hne
      let p₀ := (steps ω₀.1)[k]'ω₀.2
      have hEq : F k = s.indicator (fun ω ↦ f ((steps ω).getD k p₀)) := funext fun ω ↦ by
        by_cases hk : k < (steps ω).length <;> simp [F, s, hk]
      rw [hEq]
      exact (hf_meas.comp_measurable
        ((TauCeti.measurable_list_getD k p₀).comp hsteps)).indicator hs
    · have hEq : F k = 0 := funext fun ω ↦ by
        have hk : ¬ k < (steps ω).length := fun hk ↦ hne ⟨⟨ω, hk⟩⟩
        simp [F, hk]
      rw [hEq]; exact stronglyMeasurable_const
  have hterm_enorm : ∀ k : ℕ,
      (∫⁻ ω, ‖F k ω‖ₑ ∂ℙ) =
      ∫⁻ p, ‖f p‖ₑ ∂Measure.map (fun ω : {ω : Ω | k < (steps ω).length} ↦ (steps ω.1)[k]'ω.2)
        (Measure.comap Subtype.val (ℙ.restrict {ω : Ω | k < (steps ω).length})) := fun k ↦ by
    let s : Set Ω := {ω : Ω | k < (steps ω).length}
    have hs : MeasurableSet s := measurableSet_length_gt hsteps k
    rw [comap_subtype_restrict_self ℙ hs,
      lintegral_map hf_meas.eNorm (measurable_step_subtype hsteps k)]
    have hsub_eq : (fun ω : s ↦ ‖f ((steps ω.1)[k]'ω.2)‖ₑ) = fun ω : s ↦ ‖F k ω.1‖ₑ :=
      funext fun ω ↦ by have hk : k < (steps ω.1).length := ω.2; simp [F, hk]
    have hind : s.indicator (fun ω ↦ ‖F k ω‖ₑ) = fun ω ↦ ‖F k ω‖ₑ := funext fun ω ↦ by
      by_cases hk : k < (steps ω).length <;> simp [F, s, hk]
    rw [hsub_eq, lintegral_subtype_comap hs (fun ω ↦ ‖F k ω‖ₑ),
      ← lintegral_indicator hs (fun ω ↦ ‖F k ω‖ₑ), hind]
  have hsum_ne_top : (∑' k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂ℙ) ≠ ∞ := by
    simp_rw [hterm_enorm]
    rw [← lintegral_sum_measure, ← tokenOccupancyMeasure_def]
    exact hf_int.2.ne
  have hterm_int : ∀ k : ℕ,
      (∫ p, f p ∂Measure.map (fun ω : {ω : Ω | k < (steps ω).length} ↦ (steps ω.1)[k]'ω.2)
        (Measure.comap Subtype.val (ℙ.restrict {ω : Ω | k < (steps ω).length}))) =
      ∫ ω, F k ω ∂ℙ := fun k ↦ by
    let s : Set Ω := {ω : Ω | k < (steps ω).length}
    have hs : MeasurableSet s := measurableSet_length_gt hsteps k
    rw [comap_subtype_restrict_self ℙ hs,
      integral_map_of_stronglyMeasurable (measurable_step_subtype hsteps k) hf_meas]
    have hsub_eq : (fun ω : s ↦ f ((steps ω.1)[k]'ω.2)) = fun ω : s ↦ F k ω.1 :=
      funext fun ω ↦ by have hk : k < (steps ω.1).length := ω.2; simp [F, hk]
    have hind : s.indicator (F k) = F k := funext fun ω ↦ by
      by_cases hk : k < (steps ω).length <;> simp [F, s, hk]
    rw [hsub_eq, integral_subtype_comap hs (F k), ← integral_indicator hs, hind]
  rw [tokenOccupancyMeasure_def, integral_sum_measure hf_int]
  simp_rw [hterm_int]
  rw [← integral_tsum (fun k ↦ (hF_meas k).aestronglyMeasurable) hsum_ne_top]
  congr 1 with ω
  exact tsum_dite_lt_length_eq_map_sum f (steps ω)

/-- Extended-nonnegative total mass of `tokenOccupancyMeasure`:
`μ univ = ∫⁻ ω, ((steps ω).length : ℝ≥0∞) ∂ℙ`. -/
theorem tokenOccupancyMeasure_univ (ℙ : Measure Ω) {steps : Ω → List (S × V)}
    (hsteps : Measurable steps) :
    tokenOccupancyMeasure ℙ steps univ = ∫⁻ ω, ((steps ω).length : ℝ≥0∞) ∂ℙ := by
  rw [← lintegral_one, lintegral_tokenOccupancyMeasure ℙ hsteps measurable_const]
  congr 1 with ω; simp

/-- Real-valued total mass of `tokenOccupancyMeasure`: when expected trajectory length is
`ℙ`-integrable, `μ.real univ = ∫ ω, ((steps ω).length : ℝ) ∂ℙ`. -/
theorem tokenOccupancyMeasure_real_univ (ℙ : Measure Ω) {steps : Ω → List (S × V)}
    (hsteps : Measurable steps) (hlen : Integrable (fun ω ↦ ((steps ω).length : ℝ)) ℙ) :
    (tokenOccupancyMeasure ℙ steps).real univ = ∫ ω, ((steps ω).length : ℝ) ∂ℙ := by
  have h1_int : Integrable (fun _ : S × V ↦ (1 : ℝ)) (tokenOccupancyMeasure ℙ steps) := by
    refine ⟨stronglyMeasurable_const.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp only [eNorm_one, lintegral_const, one_mul, tokenOccupancyMeasure_univ ℙ hsteps]
    have hEq : (fun ω ↦ ((steps ω).length : ℝ≥0∞)) = fun ω ↦ ‖((steps ω).length : ℝ)‖ₑ :=
      funext fun ω ↦ by simp
    rw [hEq]; exact hlen.2
  simpa [Measure.real] using integral_tokenOccupancyMeasure ℙ hsteps stronglyMeasurable_const h1_int

end OccupancyMeasure

/-- Scalar `L^2(μ)` inner product `⟨f, h⟩_μ = ∫ p, f p * h p ∂μ`. -/
def occupancyInner {α : Type*} [MeasurableSpace α] (μ : Measure α) (f h : α → ℝ) : ℝ :=
  ∫ p, f p * h p ∂μ

/-- Unfolding lemma for `occupancyInner`. -/
theorem occupancyInner_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f h : α → ℝ) :
    occupancyInner μ f h = ∫ p, f p * h p ∂μ := by rfl

/-- Scalar `L^2(μ)` squared norm `‖f‖_μ^2 = ∫ p, f p ^ 2 ∂μ`. -/
def occupancyNormSq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ p, f p ^ 2 ∂μ

/-- Unfolding lemma for `occupancyNormSq`. -/
theorem occupancyNormSq_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    occupancyNormSq μ f = ∫ p, f p ^ 2 ∂μ := by rfl

/-- Nonnegativity of `occupancyNormSq`. -/
theorem occupancyNormSq_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    0 ≤ occupancyNormSq μ f := integral_nonneg fun _ ↦ sq_nonneg _

/-- Symmetry of `occupancyInner`. -/
theorem occupancyInner_comm {α : Type*} [MeasurableSpace α] (μ : Measure α) (f h : α → ℝ) :
    occupancyInner μ f h = occupancyInner μ h f := by simp only [occupancyInner_def, mul_comm]

/-! ### One-step student update, `LocalRegularity`, and Cauchy--Schwarz bounds -/

private lemma integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_sq : Integrable (fun p ↦ u p ^ 2) μ) (hv_sq : Integrable (fun p ↦ v p ^ 2) μ) :
    Integrable (fun p ↦ u p * v p) μ := by
  refine ((hu_sq.add hv_sq).div_const 2).mono' (hu_meas.mul hv_meas)
    (Eventually.of_forall fun p ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total 0 (u p * v p) with hpos | hneg
  · rw [abs_of_nonneg hpos]; nlinarith [sq_nonneg (u p - v p)]
  · rw [abs_of_nonpos hneg]; nlinarith [sq_nonneg (u p + v p)]

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_sq : Integrable (fun p ↦ u p ^ 2) μ) (hv_sq : Integrable (fun p ↦ v p ^ 2) μ) :
    (∫ p, u p * v p ∂μ) ^ 2 ≤ (∫ p, u p ^ 2 ∂μ) * (∫ p, v p ^ 2 ∂μ) := by
  have huv : Integrable (fun p ↦ u p * v p) μ :=
    integrable_mul_of_integrable_sq hu_meas hv_meas hu_sq hv_sq
  set A : ℝ := ∫ p, u p ^ 2 ∂μ
  set B : ℝ := ∫ p, u p * v p ∂μ
  set C : ℝ := ∫ p, v p ^ 2 ∂μ
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hnonneg : 0 ≤ ∫ p, (u p - t * v p) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun p ↦ (u p - t * v p) ^ 2) =
        fun p ↦ (u p ^ 2 - 2 * t * (u p * v p)) + t ^ 2 * v p ^ 2 := funext fun _ ↦ by ring
    have hsub_int : Integrable (fun p ↦ u p ^ 2 - 2 * t * (u p * v p)) μ :=
      hu_sq.sub (huv.const_mul (2 * t))
    rw [hexpand, integral_add hsub_int (hv_sq.const_mul (t ^ 2)),
      integral_sub hu_sq (huv.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
  · rw [← hC0, mul_zero]
    by_contra hBne
    have hBne0 : B ≠ 0 := fun h ↦ hBne (by rw [h]; norm_num)
    have hspec := hquad ((A + 1) / (2 * B))
    rw [← hC0, mul_zero, add_zero] at hspec
    have hcancel : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hBne0]
    linarith
  · have hspec := hquad (B / C)
    have hmul : 0 ≤ (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C := mul_nonneg hspec hCpos.le
    have hident : (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hCpos.ne']; ring
    linarith

private lemma integrable_of_norm_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → E}
    (hg_meas : AEStronglyMeasurable g μ) (hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ) :
    Integrable g μ :=
  ((memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq).integrable one_le_two

private lemma integrable_smul_of_bdd {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {g : α → E} {w : α → ℝ} (B : ℝ)
    (hg_int : Integrable g μ) (hw_meas : AEStronglyMeasurable w μ)
    (hw_bdd : ∀ p, |w p| ≤ B) :
    Integrable (fun p ↦ w p • g p) μ := by
  refine (hg_int.norm.const_mul (max B 0)).mono' (hw_meas.smul hg_int.1)
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hw_bdd p).trans (le_max_left B 0)) (norm_nonneg _)

private lemma integrable_bdd_of_finite {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (B : ℝ) (hf_bdd : ∀ p, |f p| ≤ B) :
    Integrable f μ := by
  refine (integrable_const (max B 0)).mono' hf_meas (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hf_bdd p).trans (le_max_left B 0)

private lemma integrable_sq_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (B : ℝ) (hf_bdd : ∀ p, |f p| ≤ B) :
    Integrable (fun p ↦ f p ^ 2) μ := by
  refine integrable_bdd_of_finite (hf_meas.pow 2) ((max B 0) ^ 2) fun p ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hf_bdd p).trans (le_max_left B 0)) 2

section OneStep

variable {S V E : Type*} [MeasurableSpace S] [MeasurableSpace V] [NormedAddCommGroup E]

/-- Second moment `M := ∫ p, ‖g p‖ ^ 2 ∂μ` of the token-level teacher correction under `μ`. -/
def teacherSecondMoment (μ : Measure (S × V)) (g : S × V → E) : ℝ :=
  ∫ p, ‖g p‖ ^ 2 ∂μ

/-- Unfolding lemma for `teacherSecondMoment`. -/
theorem teacherSecondMoment_def (μ : Measure (S × V)) (g : S × V → E) :
    teacherSecondMoment μ g = ∫ p, ‖g p‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `teacherSecondMoment`. -/
theorem teacherSecondMoment_nonneg (μ : Measure (S × V)) (g : S × V → E) :
    0 ≤ teacherSecondMoment μ g := integral_nonneg fun _ ↦ sq_nonneg _

/-- Cauchy--Schwarz first-moment bound:
`∫ p, ‖g p‖ ∂μ ≤ √(μ.real univ * M)` for `M = teacherSecondMoment μ g`. -/
theorem integral_norm_le_sqrt_mass_mul_secondMoment (μ : Measure (S × V)) [IsFiniteMeasure μ]
    {g : S × V → E} (hg_meas : AEStronglyMeasurable g μ)
    (hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ) :
    (∫ p, ‖g p‖ ∂μ) ≤ √(μ.real univ * teacherSecondMoment μ g) := by
  have hcs := sq_integral_mul_le (u := fun _ ↦ (1 : ℝ)) (v := fun p ↦ ‖g p‖)
    aestronglyMeasurable_const hg_meas.norm (integrable_const (1 ^ 2)) hg_sq
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
  exact Real.le_sqrt_of_sq_le (by simpa [teacherSecondMoment_def] using hcs)

variable [NormedSpace ℝ E]

/-- One-step weighted OPD student update `θ^+(w) = θbar + η • ∫ p, w p • g p ∂μ`. -/
def oneStepUpdate (μ : Measure (S × V)) (g : S × V → E) (θbar : E) (η : ℝ)
    (w : S × V → ℝ) : E :=
  θbar + η • ∫ p, w p • g p ∂μ

/-- Unfolding lemma for `oneStepUpdate`. -/
theorem oneStepUpdate_def (μ : Measure (S × V)) (g : S × V → E) (θbar : E) (η : ℝ)
    (w : S × V → ℝ) :
    oneStepUpdate μ g θbar η w = θbar + η • ∫ p, w p • g p ∂μ := by rfl

/-- One-step vanilla OPD student update `θ_vani^+ := θ^+(1)`. -/
def vanillaOneStepUpdate (μ : Measure (S × V)) (g : S × V → E) (θbar : E) (η : ℝ) : E :=
  oneStepUpdate μ g θbar η (fun _ ↦ 1)

/-- Unfolding lemma for `vanillaOneStepUpdate`. -/
theorem vanillaOneStepUpdate_def (μ : Measure (S × V)) (g : S × V → E) (θbar : E) (η : ℝ) :
    vanillaOneStepUpdate μ g θbar η = oneStepUpdate μ g θbar η (fun _ ↦ 1) := by rfl

/-- Simplified integral formula for `vanillaOneStepUpdate`. -/
theorem vanillaOneStepUpdate_eq (μ : Measure (S × V)) (g : S × V → E) (θbar : E) (η : ℝ) :
    vanillaOneStepUpdate μ g θbar η = θbar + η • ∫ p, g p ∂μ := by
  simp [vanillaOneStepUpdate_def, oneStepUpdate_def]

/-- Changing a weight function only on a `μ`-null set leaves `oneStepUpdate` unchanged. -/
theorem oneStepUpdate_congr_ae {μ : Measure (S × V)} {g : S × V → E} {θbar : E} {η : ℝ}
    {w₁ w₂ : S × V → ℝ} (hw : w₁ =ᵐ[μ] w₂) :
    oneStepUpdate μ g θbar η w₁ = oneStepUpdate μ g θbar η w₂ := by
  rw [oneStepUpdate_def, oneStepUpdate_def]
  congr 2
  exact integral_congr_ae (hw.mono fun p hp ↦ by dsimp only; rw [hp])

/-- Affine decomposition of `oneStepUpdate` along a perturbation `1 + ε * h`: `θ^+(1 + ε h) =
θ_vani^+ + ε • (η • ∫ p, h p • g p ∂μ)`. -/
theorem oneStepUpdate_one_add_smul {μ : Measure (S × V)} {g : S × V → E} (hg_int : Integrable g μ)
    {h : S × V → ℝ} (hhg_int : Integrable (fun p ↦ h p • g p) μ) (θbar : E) (η ε : ℝ) :
    oneStepUpdate μ g θbar η (fun p ↦ 1 + ε * h p) =
      vanillaOneStepUpdate μ g θbar η + ε • (η • ∫ p, h p • g p ∂μ) := by
  rw [oneStepUpdate_def, vanillaOneStepUpdate_eq]
  have hfun : (fun p ↦ (1 + ε * h p) • g p) = fun p ↦ g p + ε • (h p • g p) :=
    funext fun _ ↦ by rw [add_smul, one_smul, mul_smul]
  have heps_int : Integrable (fun p ↦ ε • (h p • g p)) μ := hhg_int.smul ε
  rw [hfun, integral_add hg_int heps_int, integral_smul, smul_add, smul_comm η ε, add_assoc]

/-- Cauchy--Schwarz step-displacement bound: for `0 ≤ η`,
`0 ≤ w_max`, and any weight function bounded in magnitude by `w_max`,
`‖θ^+(w) - θbar‖ ≤ η * w_max * √(μ.real univ * M)`. -/
theorem norm_oneStepUpdate_sub_le (μ : Measure (S × V)) [IsFiniteMeasure μ] {g : S × V → E}
    (hg_meas : AEStronglyMeasurable g μ) (hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ)
    (θbar : E) {η w_max : ℝ} (hη : 0 ≤ η) (hw_max : 0 ≤ w_max)
    {w : S × V → ℝ} (hw_bdd : ∀ p, |w p| ≤ w_max) :
    ‖oneStepUpdate μ g θbar η w - θbar‖ ≤
      η * w_max * √(μ.real univ * teacherSecondMoment μ g) := by
  have hg_int : Integrable g μ := integrable_of_norm_sq hg_meas hg_sq
  rw [oneStepUpdate_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη]
  have hdom : ‖∫ p, w p • g p ∂μ‖ ≤ ∫ p, w_max * ‖g p‖ ∂μ := by
    refine norm_integral_le_of_norm_le (hg_int.norm.const_mul w_max)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw_bdd p) (norm_nonneg _)
  rw [integral_const_mul] at hdom
  have hcs := integral_norm_le_sqrt_mass_mul_secondMoment μ hg_meas hg_sq
  calc η * ‖∫ p, w p • g p ∂μ‖
      ≤ η * (w_max * ∫ p, ‖g p‖ ∂μ) := mul_le_mul_of_nonneg_left hdom hη
    _ ≤ η * (w_max * √(μ.real univ * teacherSecondMoment μ g)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hw_max) hη
    _ = η * w_max * √(μ.real univ * teacherSecondMoment μ g) := (mul_assoc _ _ _).symm

/-- Step 1 of the reward lower bound:
`‖θ^+(w) - θ_vani^+‖ ^ 2 ≤ η ^ 2 * M * ‖w - 1‖_μ ^ 2`. -/
theorem norm_oneStepUpdate_sub_vanilla_sq_le {μ : Measure (S × V)} [IsFiniteMeasure μ]
    {g : S × V → E} (hg_meas : AEStronglyMeasurable g μ)
    (hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ) (θbar : E) (η : ℝ)
    {w : S × V → ℝ} (hw_meas : AEStronglyMeasurable w μ) {B : ℝ} (hw_bdd : ∀ p, |w p| ≤ B) :
    ‖oneStepUpdate μ g θbar η w - vanillaOneStepUpdate μ g θbar η‖ ^ 2 ≤
      η ^ 2 * teacherSecondMoment μ g * occupancyNormSq μ (fun p ↦ w p - 1) := by
  have hg_int : Integrable g μ := integrable_of_norm_sq hg_meas hg_sq
  have hwg_int : Integrable (fun p ↦ w p • g p) μ :=
    integrable_smul_of_bdd B hg_int hw_meas hw_bdd
  have hdiff : oneStepUpdate μ g θbar η w - vanillaOneStepUpdate μ g θbar η =
      η • ∫ p, (w p - 1) • g p ∂μ := by
    rw [oneStepUpdate_def, vanillaOneStepUpdate_eq, add_sub_add_left_eq_sub,
      ← smul_sub, ← integral_sub hwg_int hg_int]
    congr 2 with p; rw [sub_smul, one_smul]
  let h : S × V → ℝ := fun p ↦ w p - 1
  have hh_meas : AEStronglyMeasurable h μ := hw_meas.sub aestronglyMeasurable_const
  have hh_bdd : ∀ p, |h p| ≤ max B 0 + 1 := fun p ↦ by
    have htri : |w p - 1| ≤ |w p| + |1| := abs_sub _ _
    have hwp : |w p| ≤ max B 0 := (hw_bdd p).trans (le_max_left B 0)
    norm_num at htri; linarith
  have hh_sq : Integrable (fun p ↦ h p ^ 2) μ :=
    integrable_sq_of_bdd hh_meas (max B 0 + 1) hh_bdd
  have habs_sq : Integrable (fun p ↦ |h p| ^ 2) μ := by simpa [sq_abs] using hh_sq
  have hhg_norm_int : Integrable (fun p ↦ |h p| * ‖g p‖) μ :=
    integrable_mul_of_integrable_sq hh_meas.norm hg_meas.norm habs_sq hg_sq
  have hnorm_int : ‖∫ p, h p • g p ∂μ‖ ≤ ∫ p, |h p| * ‖g p‖ ∂μ := by
    refine norm_integral_le_of_norm_le hhg_norm_int (Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have hsq_int : ‖∫ p, h p • g p ∂μ‖ ^ 2 ≤ (∫ p, |h p| * ‖g p‖ ∂μ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2
  have hcs := sq_integral_mul_le hh_meas.norm hg_meas.norm habs_sq hg_sq
  have hcs' : (∫ p, |h p| * ‖g p‖ ∂μ) ^ 2 ≤
      occupancyNormSq μ h * teacherSecondMoment μ g := by
    rw [occupancyNormSq_def, teacherSecondMoment_def]
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hmul := mul_le_mul_of_nonneg_left (hsq_int.trans hcs') (sq_nonneg η)
  linarith

end OneStep

/-! ### Smoothness, lower-level descent, token credit, and quadratic reward lower bound -/

section Hilbert

variable {E S V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace S] [MeasurableSpace V]

/-- Local regularity and integrability bundle:
feasible bounds `0 < w_min < 1 < w_max` and step size `0 < η`, finite occupancy measure `μ`,
square-integrable teacher correction `g` on `μ`, and an open convex neighborhood `U` containing
`θbar` and every feasible one-step update `θ^+(w)` on which `R` has `L_R`-Lipschitz gradient. -/
structure LocalRegularity (μ : Measure (S × V)) (g : S × V → E) (R : E → ℝ) (U : Set E)
    (θbar : E) (L_R w_min w_max η : ℝ) : Prop where
  /-- Strictly positive lower weight bound `0 < w_min`. -/
  w_min_pos : 0 < w_min
  /-- Unit weight lies strictly above `w_min`. -/
  w_min_lt_one : w_min < 1
  /-- Unit weight lies strictly below `w_max`. -/
  one_lt_w_max : 1 < w_max
  /-- Strictly positive student step size `0 < η`. -/
  η_pos : 0 < η
  /-- Finite total reference token-occupancy mass (`𝔼[T] < ∞`). -/
  finiteMeasure : IsFiniteMeasure μ
  /-- Strong `μ`-measurability of the token-level teacher correction `g`. -/
  g_measurable : AEStronglyMeasurable g μ
  /-- Finite second moment `M = ∫ p, ‖g p‖ ^ 2 ∂μ < ∞`. -/
  integrable_norm_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ
  /-- Openness of the local smoothness neighborhood `U`. -/
  isOpen_U : IsOpen U
  /-- Convexity of the local smoothness neighborhood `U`. -/
  convex_U : Convex ℝ U
  /-- Domain-restricted `L_R`-Lipschitz gradient of `R` on `U`. -/
  lipschitzGrad_R : TauCeti.IsLipschitzGradOn L_R R (gradient R) U
  /-- Containment `{θbar} ∪ {θ^+(w) : w ∈ W} ⊆ U`. -/
  subset_U :
    {θbar} ∪ (oneStepUpdate μ g θbar η ''
      {w : S × V → ℝ | IsFeasibleWeight w_min w_max (Function.curry w)}) ⊆ U

/-- `LocalRegularity` guarantees `θbar ∈ U`. -/
theorem LocalRegularity.θbar_mem {μ : Measure (S × V)} {g : S × V → E} {R : E → ℝ} {U : Set E}
    {θbar : E} {L_R w_min w_max η : ℝ}
    (hReg : LocalRegularity μ g R U θbar L_R w_min w_max η) : θbar ∈ U :=
  hReg.subset_U (Or.inl rfl)

/-- `LocalRegularity` guarantees `θ^+(w) ∈ U` for every feasible weight `w`. -/
theorem LocalRegularity.oneStepUpdate_mem {μ : Measure (S × V)} {g : S × V → E} {R : E → ℝ}
    {U : Set E} {θbar : E} {L_R w_min w_max η : ℝ}
    (hReg : LocalRegularity μ g R U θbar L_R w_min w_max η)
    {w : S × V → ℝ} (hw : IsFeasibleWeight w_min w_max (Function.curry w)) :
    oneStepUpdate μ g θbar η w ∈ U :=
  hReg.subset_U (Or.inr ⟨w, hw, rfl⟩)

/-- `LocalRegularity` guarantees `θ_vani^+ ∈ U`. -/
theorem LocalRegularity.vanillaOneStepUpdate_mem {μ : Measure (S × V)} {g : S × V → E} {R : E → ℝ}
    {U : Set E} {θbar : E} {L_R w_min w_max η : ℝ}
    (hReg : LocalRegularity μ g R U θbar L_R w_min w_max η) :
    vanillaOneStepUpdate μ g θbar η ∈ U :=
  hReg.oneStepUpdate_mem (isFeasibleWeight_one hReg.w_min_pos hReg.w_min_lt_one hReg.one_lt_w_max)

/-- Exact quadratic descent bound for one weighted OPD step on convex `U`: if `D_w` has
`L_D`-Lipschitz gradient on `U` and
`-∇ D_w(θbar) = ∫ p, w p • g p ∂μ`, then
`D_w(θ^+(w)) ≤ D_w(θbar) - η * (1 - η * L_D / 2) * ‖∇ D_w(θbar)‖ ^ 2`. -/
theorem lowerLevel_oneStepUpdate_le {μ : Measure (S × V)} {g : S × V → E} {D_w : E → ℝ}
    {U : Set E} {θbar : E} {L_D η : ℝ} {w : S × V → ℝ}
    (hU : Convex ℝ U) (hLip : TauCeti.IsLipschitzGradOn L_D D_w (gradient D_w) U)
    (hθbar : θbar ∈ U) (hθplus : oneStepUpdate μ g θbar η w ∈ U)
    (hgrad : -gradient D_w θbar = ∫ p, w p • g p ∂μ) :
    D_w (oneStepUpdate μ g θbar η w) ≤
      D_w θbar - η * (1 - η * L_D / 2) * ‖gradient D_w θbar‖ ^ 2 := by
  have hquad := hLip.apply_le_add_inner_add_div_norm_sq hU hθbar hθplus
  have hdiff : oneStepUpdate μ g θbar η w - θbar = -(η • gradient D_w θbar) := by
    rw [oneStepUpdate_def, add_sub_cancel_left, ← hgrad, smul_neg]
  rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hquad
  linarith

/-- Half-step descent guarantee for the lower-level objective: when
`0 ≤ η` and `η * L_D ≤ 1`, `D_w(θ^+(w)) ≤ D_w(θbar) - (η / 2) * ‖∇ D_w(θbar)‖ ^ 2`. -/
theorem lowerLevel_oneStepUpdate_le_half {μ : Measure (S × V)} {g : S × V → E} {D_w : E → ℝ}
    {U : Set E} {θbar : E} {L_D η : ℝ} {w : S × V → ℝ}
    (hU : Convex ℝ U) (hLip : TauCeti.IsLipschitzGradOn L_D D_w (gradient D_w) U)
    (hθbar : θbar ∈ U) (hθplus : oneStepUpdate μ g θbar η w ∈ U)
    (hgrad : -gradient D_w θbar = ∫ p, w p • g p ∂μ)
    (hη : 0 ≤ η) (hstep : η * L_D ≤ 1) :
    D_w (oneStepUpdate μ g θbar η w) ≤
      D_w θbar - (η / 2) * ‖gradient D_w θbar‖ ^ 2 := by
  have h1 := lowerLevel_oneStepUpdate_le hU hLip hθbar hθplus hgrad
  have hcoef : η / 2 ≤ η * (1 - η * L_D / 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖gradient D_w θbar‖)]

/-- Token-level reward credit `c(s, v) = ⟪g(s, v), ∇ R(θ_vani^+)⟫`. -/
def tokenCredit (μ : Measure (S × V)) (g : S × V → E) (R : E → ℝ) (θbar : E) (η : ℝ)
    (p : S × V) : ℝ :=
  ⟪g p, gradient R (vanillaOneStepUpdate μ g θbar η)⟫

/-- Unfolding lemma for `tokenCredit`. -/
theorem tokenCredit_def (μ : Measure (S × V)) (g : S × V → E) (R : E → ℝ) (θbar : E) (η : ℝ)
    (p : S × V) :
    tokenCredit μ g R θbar η p =
      ⟪g p, gradient R (vanillaOneStepUpdate μ g θbar η)⟫ := by rfl

/-- Strong `μ`-measurability of `tokenCredit` whenever `g` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_tokenCredit {μ : Measure (S × V)} {g : S × V → E}
    (hg : AEStronglyMeasurable g μ) (R : E → ℝ) (θbar : E) (η : ℝ) :
    AEStronglyMeasurable (tokenCredit μ g R θbar η) μ := by
  let L := innerSL ℝ (gradient R (vanillaOneStepUpdate μ g θbar η))
  have hEq : tokenCredit μ g R θbar η = fun p ↦ L (g p) :=
    funext fun p ↦ by rw [tokenCredit_def, innerSL_apply_apply, real_inner_comm]
  rw [hEq]
  exact L.continuous.comp_aestronglyMeasurable hg

private lemma integrable_tokenCredit_sq {μ : Measure (S × V)} {g : S × V → E}
    (hg_meas : AEStronglyMeasurable g μ) (hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ)
    (R : E → ℝ) (θbar : E) (η : ℝ) :
    Integrable (fun p ↦ (tokenCredit μ g R θbar η p) ^ 2) μ := by
  let gradR := gradient R (vanillaOneStepUpdate μ g θbar η)
  have hc_meas := aestronglyMeasurable_tokenCredit hg_meas R θbar η
  refine (hg_sq.mul_const (‖gradR‖ ^ 2)).mono' (hc_meas.pow 2) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g p) gradR) 2
  simpa [sq_abs, mul_pow, tokenCredit_def, gradR] using hsq

/-- Functional Gâteaux sensitivity of `w ↦ R(θ^+(w))` at `w ≡ 1`: for any `μ`-integrable
perturbation `h • g`,
`(d/dε)|_{ε=0} R(θ^+(1 + ε h)) = η * ⟨h, c⟩_μ`. -/
theorem hasDerivAt_reward_oneStepUpdate {μ : Measure (S × V)} {g : S × V → E} {R : E → ℝ}
    {θbar : E} {η : ℝ} (hg_int : Integrable g μ)
    {h : S × V → ℝ} (hhg_int : Integrable (fun p ↦ h p • g p) μ)
    (hR : HasFDerivAt R (innerSL ℝ (gradient R (vanillaOneStepUpdate μ g θbar η)))
      (vanillaOneStepUpdate μ g θbar η)) :
    HasDerivAt (fun ε : ℝ ↦ R (oneStepUpdate μ g θbar η (fun p ↦ 1 + ε * h p)))
      (η * occupancyInner μ h (tokenCredit μ g R θbar η)) 0 := by
  let θ_vani := vanillaOneStepUpdate μ g θbar η
  let dir : E := η • ∫ p, h p • g p ∂μ
  have hline_eq : (fun ε : ℝ ↦ R (oneStepUpdate μ g θbar η (fun p ↦ 1 + ε * h p))) =
      fun ε : ℝ ↦ R (θ_vani + ε • dir) :=
    funext fun ε ↦ congrArg R (oneStepUpdate_one_add_smul hg_int hhg_int θbar η ε)
  rw [hline_eq]
  have hline : HasDerivAt (fun ε : ℝ ↦ θ_vani + ε • dir) dir 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const dir).const_add θ_vani
  have hR0 : HasFDerivAt R (innerSL ℝ (gradient R θ_vani)) (θ_vani + (0 : ℝ) • dir) := by
    simpa using hR
  have hcomp : HasDerivAt (fun ε : ℝ ↦ R (θ_vani + ε • dir)) ⟪gradient R θ_vani, dir⟫ 0 := by
    simpa [Function.comp_def] using (hR0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  refine hcomp.congr_deriv ?_
  have hclm := (innerSL ℝ (gradient R θ_vani)).integral_comp_comm hhg_int
  simp only [dir, inner_smul_right]
  rw [show ⟪gradient R θ_vani, ∫ p, h p • g p ∂μ⟫ =
      (innerSL ℝ (gradient R θ_vani)) (∫ p, h p • g p ∂μ) from rfl, ← hclm]
  congr 1
  rw [occupancyInner_def]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [innerSL_apply_apply, inner_smul_right, tokenCredit_def, real_inner_comm]

/-- `L^2(μ)` bound on token credit:
`‖c‖_μ^2 ≤ M * ‖∇ R(θ_vani^+)‖^2`. -/
theorem occupancyNormSq_tokenCredit_le {μ : Measure (S × V)} {g : S × V → E}
    (hg_meas : AEStronglyMeasurable g μ) (hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ)
    (R : E → ℝ) (θbar : E) (η : ℝ) :
    occupancyNormSq μ (tokenCredit μ g R θbar η) ≤
      teacherSecondMoment μ g * ‖gradient R (vanillaOneStepUpdate μ g θbar η)‖ ^ 2 := by
  let gradR := gradient R (vanillaOneStepUpdate μ g θbar η)
  have hc_int := integrable_tokenCredit_sq hg_meas hg_sq R θbar η
  rw [occupancyNormSq_def, teacherSecondMoment_def, ← integral_mul_const]
  refine integral_mono hc_int (hg_sq.mul_const (‖gradR‖ ^ 2)) fun p ↦ ?_
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g p) gradR) 2
  simpa [sq_abs, mul_pow, tokenCredit_def, gradR] using hsq

/-- Coordinate sensitivity at a measurable singleton atom `{p₀}`:
`(d/dε)|_{ε=0} R(θ^+(1 + ε 1_{p₀})) = η * μ.real {p₀} * c(p₀)`. -/
theorem hasDerivAt_reward_oneStepUpdate_atom {μ : Measure (S × V)} [IsFiniteMeasure μ]
    {g : S × V → E} {R : E → ℝ} {θbar : E} {η : ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ)
    (hR : HasFDerivAt R (innerSL ℝ (gradient R (vanillaOneStepUpdate μ g θbar η)))
      (vanillaOneStepUpdate μ g θbar η))
    {p₀ : S × V} (hp₀ : MeasurableSet ({p₀} : Set (S × V))) :
    HasDerivAt
      (fun ε : ℝ ↦ R (oneStepUpdate μ g θbar η
        (fun p ↦ 1 + ε * ({p₀} : Set (S × V)).indicator (fun _ ↦ (1 : ℝ)) p)))
      (η * μ.real {p₀} * tokenCredit μ g R θbar η p₀) 0 := by
  have hg_int : Integrable g μ := integrable_of_norm_sq hg_meas hg_sq
  let ind : S × V → ℝ := ({p₀} : Set (S × V)).indicator (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable (fun p ↦ ind p • g p) μ := by
    have hEq : (fun p ↦ ind p • g p) = ({p₀} : Set (S × V)).indicator g := funext fun p ↦ by
      by_cases hp : p ∈ ({p₀} : Set (S × V)) <;> simp [ind, hp]
    rw [hEq]; exact hg_int.indicator hp₀
  refine (hasDerivAt_reward_oneStepUpdate hg_int hind_int hR).congr_deriv ?_
  have hEq : (fun p ↦ ind p * tokenCredit μ g R θbar η p) =
      ({p₀} : Set (S × V)).indicator (fun _ ↦ tokenCredit μ g R θbar η p₀) := funext fun p ↦ by
    by_cases hp : p = p₀
    · subst hp; simp [ind]
    · simp [ind, hp]
  rw [occupancyInner_def, hEq, integral_indicator hp₀, setIntegral_const, smul_eq_mul, mul_assoc]

/-- Step 2 of the reward lower bound: under `LocalRegularity`,
for any measurable feasible `w` and `lam > 0` satisfying `lam * η * L_R * M ≤ 1`,
`R(θ^+(w)) ≥ R(θ_vani^+) + η * ∫ p, ((w p - 1) * c p - (w p - 1) ^ 2 / (2 * lam)) ∂μ`. -/
theorem reward_oneStepUpdate_ge_surrogate {μ : Measure (S × V)} {g : S × V → E} {R : E → ℝ}
    {U : Set E} {θbar : E} {L_R w_min w_max η lam : ℝ}
    (hReg : LocalRegularity μ g R U θbar L_R w_min w_max η)
    {w : S × V → ℝ} (hw_meas : AEStronglyMeasurable w μ)
    (hw : IsFeasibleWeight w_min w_max (Function.curry w))
    (hlam_pos : 0 < lam)
    (hlam_step : lam * η * L_R * teacherSecondMoment μ g ≤ 1) :
    R (vanillaOneStepUpdate μ g θbar η) +
      η * (∫ p, ((w p - 1) * tokenCredit μ g R θbar η p - (w p - 1) ^ 2 / (2 * lam)) ∂μ) ≤
    R (oneStepUpdate μ g θbar η w) := by
  have hfin : IsFiniteMeasure μ := hReg.finiteMeasure
  let θ_vani := vanillaOneStepUpdate μ g θbar η
  let θ_w := oneStepUpdate μ g θbar η w
  let c := tokenCredit μ g R θbar η
  let h : S × V → ℝ := fun p ↦ w p - 1
  have hlow := hReg.lipschitzGrad_R.neg.apply_le_add_inner_add_div_norm_sq
    hReg.convex_U hReg.vanillaOneStepUpdate_mem (hReg.oneStepUpdate_mem hw)
  simp only [Pi.neg_apply, inner_neg_left] at hlow
  have hw_bdd : ∀ p, |w p| ≤ w_max := fun p ↦ by
    have hp := (isFeasibleWeight_curry_iff.mp hw).2.2.2 p
    rw [abs_of_pos (hReg.w_min_pos.trans_le hp.1)]; exact hp.2
  have hg_int : Integrable g μ := integrable_of_norm_sq hReg.g_measurable hReg.integrable_norm_sq
  have hwg_int : Integrable (fun p ↦ w p • g p) μ :=
    integrable_smul_of_bdd w_max hg_int hw_meas hw_bdd
  have hh_meas : AEStronglyMeasurable h μ := hw_meas.sub aestronglyMeasurable_const
  have hh_bdd : ∀ p, |h p| ≤ w_max + 1 := fun p ↦ by
    have htri : |w p - 1| ≤ |w p| + |1| := abs_sub _ _
    have hwp := hw_bdd p
    norm_num at htri; linarith
  have hhg_int : Integrable (fun p ↦ h p • g p) μ :=
    integrable_smul_of_bdd (w_max + 1) hg_int hh_meas hh_bdd
  have hdiff : θ_w - θ_vani = η • ∫ p, h p • g p ∂μ := by
    dsimp only [θ_w, θ_vani, h]
    rw [oneStepUpdate_def, vanillaOneStepUpdate_eq, add_sub_add_left_eq_sub,
      ← smul_sub, ← integral_sub hwg_int hg_int]
    congr 2 with p; rw [sub_smul, one_smul]
  have hinner : ⟪gradient R θ_vani, θ_w - θ_vani⟫ = η * occupancyInner μ h c := by
    rw [hdiff, inner_smul_right]
    have hclm := (innerSL ℝ (gradient R θ_vani)).integral_comp_comm hhg_int
    rw [show ⟪gradient R θ_vani, ∫ p, h p • g p ∂μ⟫ =
        (innerSL ℝ (gradient R θ_vani)) (∫ p, h p • g p ∂μ) from rfl, ← hclm]
    congr 1; rw [occupancyInner_def]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [c]; rw [innerSL_apply_apply, inner_smul_right, tokenCredit_def, real_inner_comm]
  have hstep1 := norm_oneStepUpdate_sub_vanilla_sq_le hReg.g_measurable hReg.integrable_norm_sq
    θbar η hw_meas hw_bdd
  have hquad_pen : L_R / 2 * ‖θ_w - θ_vani‖ ^ 2 ≤ η * (occupancyNormSq μ h / (2 * lam)) := by
    have h1 := mul_le_mul_of_nonneg_left hstep1
      (div_nonneg hReg.lipschitzGrad_R.nonneg zero_le_two)
    have hpos2 : 0 < 2 * lam := by linarith
    have h2 : L_R / 2 * (η ^ 2 * teacherSecondMoment μ g * occupancyNormSq μ h) ≤
        η * (occupancyNormSq μ h / (2 * lam)) := by
      rw [mul_div_assoc', le_div_iff₀ hpos2]
      have hprod := mul_le_mul_of_nonneg_right hlam_step
        (mul_nonneg hReg.η_pos.le (occupancyNormSq_nonneg μ h))
      linarith
    exact h1.trans h2
  have hh_sq : Integrable (fun p ↦ h p ^ 2) μ := integrable_sq_of_bdd hh_meas (w_max + 1) hh_bdd
  have hhc_int : Integrable (fun p ↦ h p * c p) μ :=
    integrable_mul_of_integrable_sq hh_meas
      (aestronglyMeasurable_tokenCredit hReg.g_measurable R θbar η)
      hh_sq (integrable_tokenCredit_sq hReg.g_measurable hReg.integrable_norm_sq R θbar η)
  have hint_eq : (∫ p, (h p * c p - h p ^ 2 / (2 * lam)) ∂μ) =
      occupancyInner μ h c - occupancyNormSq μ h / (2 * lam) := by
    rw [integral_sub hhc_int (hh_sq.div_const (2 * lam)), occupancyInner_def,
      occupancyNormSq_def, integral_div]
  dsimp only [c, h, θ_vani, θ_w] at hint_eq hinner hquad_pen hlow ⊢
  rw [hint_eq]; linarith

end Hilbert

/-! ### Clipped closed-form weight update and reward improvement (`thm:reward_improvement`) -/

/-- Scalar interval clipping `clipWeight w_min w_max x = max w_min (min w_max x)`. -/
def clipWeight (w_min w_max x : ℝ) : ℝ := max w_min (min w_max x)

/-- Unfolding lemma for `clipWeight`. -/
theorem clipWeight_def (w_min w_max x : ℝ) :
    clipWeight w_min w_max x = max w_min (min w_max x) := by rfl

/-- Closed-form token weight update `w^+(p) = clipWeight w_min w_max (1 + lam * c p)`. -/
def optimalWeight {α : Type*} (w_min w_max lam : ℝ) (c : α → ℝ) (p : α) : ℝ :=
  clipWeight w_min w_max (1 + lam * c p)

/-- Unfolding lemma for `optimalWeight`. -/
theorem optimalWeight_def {α : Type*} (w_min w_max lam : ℝ) (c : α → ℝ) (p : α) :
    optimalWeight w_min w_max lam c p = clipWeight w_min w_max (1 + lam * c p) := by rfl

/-- `clipWeight w_min w_max x` lies in `[w_min, w_max]` whenever `w_min ≤ w_max`. -/
theorem clipWeight_mem_Icc {w_min w_max : ℝ} (hle : w_min ≤ w_max) (x : ℝ) :
    clipWeight w_min w_max x ∈ Icc w_min w_max :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

/-- Continuity of `x ↦ clipWeight w_min w_max x`. -/
theorem continuous_clipWeight (w_min w_max : ℝ) : Continuous (clipWeight w_min w_max) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Feasibility of `optimalWeight` whenever `0 < w_min < 1 < w_max`. -/
theorem isFeasibleWeight_optimalWeight {S V : Type*} {w_min w_max : ℝ}
    (hmin_pos : 0 < w_min) (hmin_lt : w_min < 1) (hmax_gt : 1 < w_max)
    (lam : ℝ) (c : S × V → ℝ) :
    IsFeasibleWeight w_min w_max (Function.curry (optimalWeight w_min w_max lam c)) :=
  isFeasibleWeight_curry_iff.mpr ⟨hmin_pos, hmin_lt, hmax_gt,
    fun p ↦ clipWeight_mem_Icc (hmin_lt.trans hmax_gt).le (1 + lam * c p)⟩

/-- Strong `μ`-measurability of `optimalWeight` whenever `c` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_optimalWeight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w_min w_max lam : ℝ) {c : α → ℝ} (hc : AEStronglyMeasurable c μ) :
    AEStronglyMeasurable (optimalWeight w_min w_max lam c) μ :=
  (continuous_clipWeight w_min w_max).comp_aestronglyMeasurable
    (aestronglyMeasurable_const.add (hc.const_mul lam))

/-- Projection variational inequality for `clipWeight`: for any `w ∈ [w_min, w_max]`,
`(x - clipWeight w_min w_max x) * (w - clipWeight w_min w_max x) ≤ 0`. -/
theorem clipWeight_variational_ineq {w_min w_max x w : ℝ} (hw : w ∈ Icc w_min w_max) :
    (x - clipWeight w_min w_max x) * (w - clipWeight w_min w_max x) ≤ 0 := by
  have hle : w_min ≤ w_max := hw.1.trans hw.2
  rw [clipWeight_def]
  rcases lt_trichotomy x w_min with hlt | rfl | hgt
  · rw [min_eq_right (hlt.le.trans hle), max_eq_left hlt.le]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hw.1])
  · rw [min_eq_right hle, max_self, sub_self, zero_mul]
  · rcases le_or_gt x w_max with hx_le | hx_gt
    · rw [min_eq_right hx_le, max_eq_right hgt.le, sub_self, zero_mul]
    · rw [min_eq_left hx_gt.le, max_eq_right hle]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hw.2])

/-- Completing the square in the pointwise reward surrogate:
`(w - 1) * c - (w - 1) ^ 2 / (2 * lam) = lam * c ^ 2 / 2 - (w - 1 - lam * c) ^ 2 / (2 * lam)`. -/
theorem surrogate_complete_square {w c lam : ℝ} (hlam : lam ≠ 0) :
    (w - 1) * c - (w - 1) ^ 2 / (2 * lam) =
      lam * c ^ 2 / 2 - (w - 1 - lam * c) ^ 2 / (2 * lam) := by
  field_simp [hlam]; ring

/-- Strong quadratic optimality of `clipWeight w_min w_max (1 + lam * c)` for the pointwise reward
surrogate on `[w_min, w_max]`. -/
theorem surrogate_sub_ge_sq_div {w_min w_max lam c w : ℝ}
    (hw : w ∈ Icc w_min w_max) (hlam : 0 < lam) :
    let wPlus := clipWeight w_min w_max (1 + lam * c)
    (w - wPlus) ^ 2 / (2 * lam) ≤
      ((wPlus - 1) * c - (wPlus - 1) ^ 2 / (2 * lam)) -
        ((w - 1) * c - (w - 1) ^ 2 / (2 * lam)) := by
  intro wPlus
  have hvi : (1 + lam * c - wPlus) * (w - wPlus) ≤ 0 := clipWeight_variational_ineq hw
  rw [surrogate_complete_square hlam.ne', surrogate_complete_square hlam.ne']
  have hnum : (w - wPlus) ^ 2 ≤ (w - 1 - lam * c) ^ 2 - (wPlus - 1 - lam * c) ^ 2 := by
    have hid : (w - 1 - lam * c) ^ 2 - (wPlus - 1 - lam * c) ^ 2 =
        (w - wPlus) ^ 2 - 2 * ((1 + lam * c - wPlus) * (w - wPlus)) := by ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 2 * lam)
  rw [sub_div] at hdiv
  linarith

/-- Pointwise surrogate maximization on `[w_min, w_max]`. -/
theorem surrogate_le_at_optimalWeight {w_min w_max lam c w : ℝ}
    (hw : w ∈ Icc w_min w_max) (hlam : 0 < lam) :
    (w - 1) * c - (w - 1) ^ 2 / (2 * lam) ≤
      (clipWeight w_min w_max (1 + lam * c) - 1) * c -
        (clipWeight w_min w_max (1 + lam * c) - 1) ^ 2 / (2 * lam) := by
  have h := surrogate_sub_ge_sq_div (c := c) hw hlam
  have hnn : 0 ≤ (w - clipWeight w_min w_max (1 + lam * c)) ^ 2 / (2 * lam) :=
    div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Pointwise uniqueness of the clipped surrogate maximizer on `[w_min, w_max]`. -/
theorem optimalWeight_eq_of_surrogate_ge {w_min w_max lam c w : ℝ}
    (hw : w ∈ Icc w_min w_max) (hlam : 0 < lam)
    (hge : (clipWeight w_min w_max (1 + lam * c) - 1) * c -
        (clipWeight w_min w_max (1 + lam * c) - 1) ^ 2 / (2 * lam) ≤
      (w - 1) * c - (w - 1) ^ 2 / (2 * lam)) :
    w = clipWeight w_min w_max (1 + lam * c) := by
  have h := surrogate_sub_ge_sq_div (c := c) hw hlam
  have hpos2 : 0 < 2 * lam := by linarith
  have hdiv_le : (w - clipWeight w_min w_max (1 + lam * c)) ^ 2 / (2 * lam) ≤ 0 := by linarith
  have hsq_le : (w - clipWeight w_min w_max (1 + lam * c)) ^ 2 ≤ 0 :=
    ((div_nonpos_iff.mp hdiv_le).resolve_left fun ⟨_, h2⟩ ↦ absurd h2 (not_le_of_gt hpos2)).1
  have hzero : w - clipWeight w_min w_max (1 + lam * c) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  linarith

/-- First-order optimality inequality against `w = 1`:
`(c - (w^+ - 1) / lam) * (1 - w^+) ≤ 0` when `w_min ≤ 1 ≤ w_max` and `0 < lam`. -/
theorem first_order_optimality_optimalWeight {w_min w_max lam c : ℝ}
    (hmin : w_min ≤ 1) (hmax : 1 ≤ w_max) (hlam : 0 < lam) :
    let wPlus := clipWeight w_min w_max (1 + lam * c)
    (c - (wPlus - 1) / lam) * (1 - wPlus) ≤ 0 := by
  intro wPlus
  have hvi : (1 + lam * c - wPlus) * (1 - wPlus) ≤ 0 :=
    clipWeight_variational_ineq ⟨hmin, hmax⟩
  have hident : 1 + lam * c - wPlus = lam * (c - (wPlus - 1) / lam) := by
    field_simp [hlam.ne']; ring
  rw [hident, mul_assoc] at hvi
  exact nonpos_of_mul_nonpos_right hvi hlam

/-- Pointwise credit alignment inequality:
`(w^+ - 1) ^ 2 / lam ≤ (w^+ - 1) * c` when `w_min ≤ 1 ≤ w_max` and `0 < lam`. -/
theorem sub_one_mul_credit_ge_sq_div {w_min w_max lam c : ℝ}
    (hmin : w_min ≤ 1) (hmax : 1 ≤ w_max) (hlam : 0 < lam) :
    let wPlus := clipWeight w_min w_max (1 + lam * c)
    (wPlus - 1) ^ 2 / lam ≤ (wPlus - 1) * c := by
  intro wPlus
  have hfo := first_order_optimality_optimalWeight (c := c) hmin hmax hlam
  have hexp : (c - (wPlus - 1) / lam) * (1 - wPlus) =
      (wPlus - 1) ^ 2 / lam - (wPlus - 1) * c := by field_simp [hlam.ne']; ring
  linarith

/-- Pointwise characterization of unit clipped weight: when `w_min < 1 < w_max` and `0 < lam`,
`optimalWeight w_min w_max lam c p = 1` if and only if `c p = 0`. -/
theorem optimalWeight_eq_one_iff {α : Type*} {w_min w_max lam : ℝ}
    (hmin_lt : w_min < 1) (hmax_gt : 1 < w_max) (hlam : 0 < lam) (c : α → ℝ) (p : α) :
    optimalWeight w_min w_max lam c p = 1 ↔ c p = 0 := by
  rw [optimalWeight_def, clipWeight_def]
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · rcases lt_trichotomy (c p) 0 with hneg | hzero | hpos
    · have hlt1 : 1 + lam * c p < 1 := by nlinarith
      rw [min_eq_right (hlt1.trans hmax_gt).le] at h
      linarith [max_lt hmin_lt hlt1]
    · exact hzero
    · have hgt_min : 1 < min w_max (1 + lam * c p) := lt_min hmax_gt (by nlinarith)
      linarith [hgt_min.trans_le (le_max_right w_min _)]
  · rw [hc, mul_zero, add_zero, min_eq_right hmax_gt.le, max_eq_right hmin_lt.le]

/-- Reward improvement over vanilla OPD: under `LocalRegularity` and
`lam * η * L_R * M ≤ 1` (`0 < lam`), the closed-form weight update `w^+` satisfies
`R(θ^+(w^+)) - R(θ_vani^+) ≥ (η / (2 * lam)) * ‖w^+ - 1‖_μ ^ 2 ≥ 0`. -/
theorem reward_improvement_over_vanilla {S V E : Type*}
    [MeasurableSpace S] [MeasurableSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure (S × V)} {g : S × V → E} {R : E → ℝ} {U : Set E} {θbar : E}
    {L_R w_min w_max η lam : ℝ}
    (hReg : LocalRegularity μ g R U θbar L_R w_min w_max η)
    (hlam_pos : 0 < lam)
    (hlam_step : lam * η * L_R * teacherSecondMoment μ g ≤ 1) :
    let c := tokenCredit μ g R θbar η
    let wPlus := optimalWeight w_min w_max lam c
    (η / (2 * lam)) * occupancyNormSq μ (fun p ↦ wPlus p - 1) ≤
      R (oneStepUpdate μ g θbar η wPlus) - R (vanillaOneStepUpdate μ g θbar η) ∧
    0 ≤ (η / (2 * lam)) * occupancyNormSq μ (fun p ↦ wPlus p - 1) := by
  intro c wPlus
  have hfin : IsFiniteMeasure μ := hReg.finiteMeasure
  have hc_meas := aestronglyMeasurable_tokenCredit hReg.g_measurable R θbar η
  have hwPlus_meas : AEStronglyMeasurable wPlus μ :=
    aestronglyMeasurable_optimalWeight w_min w_max lam hc_meas
  have hwPlus_feas : IsFeasibleWeight w_min w_max (Function.curry wPlus) :=
    isFeasibleWeight_optimalWeight hReg.w_min_pos hReg.w_min_lt_one hReg.one_lt_w_max lam c
  have hsurr := reward_oneStepUpdate_ge_surrogate hReg hwPlus_meas hwPlus_feas hlam_pos hlam_step
  have hh_meas : AEStronglyMeasurable (fun p ↦ wPlus p - 1) μ :=
    hwPlus_meas.sub aestronglyMeasurable_const
  have hh_bdd : ∀ p, |wPlus p - 1| ≤ w_max + 1 := fun p ↦ by
    have hp := (isFeasibleWeight_curry_iff.mp hwPlus_feas).2.2.2 p
    have htri : |wPlus p - 1| ≤ |wPlus p| + |1| := abs_sub _ _
    rw [abs_of_pos (hReg.w_min_pos.trans_le hp.1)] at htri
    norm_num at htri; linarith [hp.2]
  have hh_sq : Integrable (fun p ↦ (wPlus p - 1) ^ 2) μ :=
    integrable_sq_of_bdd hh_meas (w_max + 1) hh_bdd
  have hhc_int : Integrable (fun p ↦ (wPlus p - 1) * c p) μ :=
    integrable_mul_of_integrable_sq hh_meas hc_meas hh_sq
      (integrable_tokenCredit_sq hReg.g_measurable hReg.integrable_norm_sq R θbar η)
  have hpt : ∀ p, (wPlus p - 1) ^ 2 / (2 * lam) ≤
      (wPlus p - 1) * c p - (wPlus p - 1) ^ 2 / (2 * lam) := fun p ↦ by
    have halign := sub_one_mul_credit_ge_sq_div (c := c p)
      hReg.w_min_lt_one.le hReg.one_lt_w_max.le hlam_pos
    dsimp only at halign
    rw [← optimalWeight_def w_min w_max lam c p] at halign
    have hhalf : (wPlus p - 1) ^ 2 / lam - (wPlus p - 1) ^ 2 / (2 * lam) =
        (wPlus p - 1) ^ 2 / (2 * lam) := by field_simp [hlam_pos.ne']; ring
    linarith
  have hint_le := integral_mono (hh_sq.div_const (2 * lam))
    (hhc_int.sub (hh_sq.div_const (2 * lam))) hpt
  rw [integral_div, ← occupancyNormSq_def] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le hReg.η_pos.le
  have hrew : η * (occupancyNormSq μ (fun p ↦ wPlus p - 1) / (2 * lam)) =
      (η / (2 * lam)) * occupancyNormSq μ (fun p ↦ wPlus p - 1) := by ring
  have hmul' : (η / (2 * lam)) * occupancyNormSq μ (fun p ↦ wPlus p - 1) ≤
      η * ∫ p, ((wPlus p - 1) * tokenCredit μ g R θbar η p -
        (wPlus p - 1) ^ 2 / (2 * lam)) ∂μ := by
    simpa only [hrew, Pi.sub_apply, c] using hmul
  exact ⟨by linarith,
    mul_nonneg (div_nonneg hReg.η_pos.le (by linarith)) (occupancyNormSq_nonneg _ _)⟩

/-- Strict positivity characterization of the reward-improvement lower bound: when `w_min < 1 <
w_max`, `0 < lam`, `0 < η`, `μ` is finite,
and `c` is `μ`-measurable, `(η / (2 * lam)) * ‖w^+ - 1‖_μ ^ 2 > 0` iff `μ {p | c p ≠ 0} ≠ 0`. -/
theorem reward_improvement_bound_pos_iff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {w_min w_max lam η : ℝ}
    (hmin_lt : w_min < 1) (hmax_gt : 1 < w_max) (hlam : 0 < lam) (hη : 0 < η)
    {c : α → ℝ} (hc : AEStronglyMeasurable c μ) :
    0 < (η / (2 * lam)) * occupancyNormSq μ (fun p ↦ optimalWeight w_min w_max lam c p - 1) ↔
      μ {p | c p ≠ 0} ≠ 0 := by
  let f : α → ℝ := fun p ↦ (optimalWeight w_min w_max lam c p - 1) ^ 2
  have hcoef_pos : 0 < η / (2 * lam) := div_pos hη (by linarith)
  have hf_meas : AEStronglyMeasurable (fun p ↦ optimalWeight w_min w_max lam c p - 1) μ :=
    (aestronglyMeasurable_optimalWeight w_min w_max lam hc).sub aestronglyMeasurable_const
  have hf_int : Integrable f μ := by
    refine integrable_sq_of_bdd hf_meas (max (1 - w_min) (w_max - 1)) fun p ↦ ?_
    have hmem := clipWeight_mem_Icc (hmin_lt.trans hmax_gt).le (1 + lam * c p)
    rw [← optimalWeight_def w_min w_max lam c p] at hmem
    have h1 : 1 - w_min ≤ max (1 - w_min) (w_max - 1) := le_max_left _ _
    have h2 : w_max - 1 ≤ max (1 - w_min) (w_max - 1) := le_max_right _ _
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hf_nonneg : 0 ≤ᶠ[ae μ] f := Eventually.of_forall fun _ ↦ sq_nonneg _
  rw [mul_pos_iff_of_pos_left hcoef_pos, occupancyNormSq_def]
  have hint_nn : 0 ≤ ∫ p, f p ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [lt_iff_le_and_ne, and_iff_right hint_nn, ne_comm, ne_eq,
    integral_eq_zero_iff_of_nonneg_ae hf_nonneg hf_int]
  have hae_iff : (f =ᵐ[μ] 0) ↔ μ {p | c p ≠ 0} = 0 := by
    change (∀ᵐ p ∂μ, f p = 0) ↔ μ {p | c p ≠ 0} = 0
    rw [ae_iff]
    refine iff_of_eq (congrArg (fun s : Set α ↦ μ s = 0) (Set.ext fun p ↦ ?_))
    simp only [Set.mem_ofPred_eq, f, sq_eq_zero_iff, sub_eq_zero,
      optimalWeight_eq_one_iff hmin_lt hmax_gt hlam c p]
  rw [hae_iff]

/-- Zero-credit recovery of vanilla OPD: if `c = 0`
`μ`-almost everywhere and `w_min ≤ 1 ≤ w_max`, then `θ^+(w^+) = θ_vani^+`. -/
theorem oneStepUpdate_optimalWeight_eq_vanilla_of_ae_zero {S V E : Type*}
    [MeasurableSpace S] [MeasurableSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (S × V)} {g : S × V → E} {θbar : E} {η w_min w_max lam : ℝ}
    (hmin : w_min ≤ 1) (hmax : 1 ≤ w_max) {c : S × V → ℝ} (hc : ∀ᵐ p ∂μ, c p = 0) :
    oneStepUpdate μ g θbar η (optimalWeight w_min w_max lam c) =
      vanillaOneStepUpdate μ g θbar η := by
  rw [vanillaOneStepUpdate_def]
  refine oneStepUpdate_congr_ae (hc.mono fun p hp ↦ ?_)
  rw [optimalWeight_def, clipWeight_def, hp, mul_zero, add_zero, min_eq_right hmax,
    max_eq_right hmin]

/-! ### Joint non-vacuity witness on a two-token policy model -/

/-- Concrete intended-domain non-vacuity witness instantiating `tokenOccupancyMeasure`,
`teacherCorrection`, `LocalRegularity`, and `optimalWeight` on `E = ℝ`, `S = Unit`, `V = Fin 2`
with strictly positive reward improvement `R(θ^+(w^+)) > R(θ_vani^+)`. -/
theorem nonvacuity_reward_improvement_witness :
    let ℙ : Measure Unit := Measure.dirac ()
    let steps : Unit → List (Unit × Fin 2) := fun _ ↦ [((), 0), ((), 1)]
    let μ : Measure (Unit × Fin 2) := tokenOccupancyMeasure ℙ steps
    let pStudent : ℝ → Unit → Fin 2 → ℝ := fun θ _ ↦ ![(1 + θ) / 2, (1 - θ) / 2]
    let pTeacher : Unit → Fin 2 → ℝ := fun _ ↦ ![3 / 4, 1 / 4]
    let g : Unit × Fin 2 → ℝ := fun p ↦ teacherCorrection pStudent pTeacher 0 p.1 p.2
    let R : ℝ → ℝ := fun θ ↦ (1 + θ) / 2 - θ ^ 2 / 8
    let U : Set ℝ := Ioo (-1) 1
    let w_min : ℝ := 1 / 2
    let w_max : ℝ := 2
    let η : ℝ := 1 / 8
    let lam : ℝ := 1
    let c := tokenCredit μ g R 0 η
    let wPlus := optimalWeight w_min w_max lam c
    (∀ θ ∈ U, (∀ v : Fin 2, 0 < pStudent θ () v) ∧ ∑ v : Fin 2, pStudent θ () v = 1) ∧
    ((∀ v : Fin 2, 0 < pTeacher () v) ∧ ∑ v : Fin 2, pTeacher () v = 1) ∧
    teacherSecondMoment μ g ≠ 0 ∧
    gradient R (vanillaOneStepUpdate μ g 0 η) ≠ 0 ∧
    LocalRegularity μ g R U 0 (1 / 4) w_min w_max η ∧
    lam * η * (1 / 4) * teacherSecondMoment μ g ≤ 1 ∧
    R (vanillaOneStepUpdate μ g 0 η) < R (oneStepUpdate μ g 0 η wPlus) := by
  intro ℙ steps μ pStudent pTeacher g R U w_min w_max η lam c wPlus
  have hsteps : Measurable steps := measurable_const
  have hμ_univ : μ univ = 2 := by
    rw [tokenOccupancyMeasure_univ ℙ hsteps, lintegral_dirac]; norm_num [steps]
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofNat_lt_top⟩
  have hμ_real_univ : μ.real univ = 2 := by simp [Measure.real, hμ_univ]
  have hμ_int : ∀ f : Unit × Fin 2 → ℝ, ∫ p, f p ∂μ = f ((), 0) + f ((), 1) := fun f ↦ by
    have hf_meas : StronglyMeasurable f := StronglyMeasurable.of_discrete
    have hf_bdd : ∀ p : Unit × Fin 2, |f p| ≤ |f ((), 0)| + |f ((), 1)| := by
      rintro ⟨⟨⟩, v⟩
      fin_cases v
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    have hf_int : Integrable f μ :=
      integrable_bdd_of_finite hf_meas.aestronglyMeasurable _ hf_bdd
    dsimp only [μ, ℙ]
    rw [integral_tokenOccupancyMeasure (Measure.dirac ()) hsteps hf_meas hf_int,
      integral_dirac (a := ()) (f := fun ω ↦ ((steps ω).map f).sum)]
    simp [steps]
  have hg0 : g ((), 0) = Real.log (3 / 2) := by
    dsimp only [g]; rw [teacherCorrection_def]
    have hEq : (fun θ : ℝ ↦ Real.log (pStudent θ () 0)) = fun θ ↦ Real.log ((1 + θ) / 2) := rfl
    have hp : HasDerivAt (fun θ : ℝ ↦ (1 + θ) / 2) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).div_const 2
    have hd : HasDerivAt (fun θ : ℝ ↦ Real.log (pStudent θ () 0)) 1 0 := by
      rw [hEq]; exact (hp.log (by norm_num)).congr_deriv (by norm_num)
    rw [hd.hasGradientAt'.gradient]
    simp [pStudent, pTeacher]; norm_num
  have hg1 : g ((), 1) = Real.log 2 := by
    dsimp only [g]; rw [teacherCorrection_def]
    have hEq : (fun θ : ℝ ↦ Real.log (pStudent θ () 1)) = fun θ ↦ Real.log ((1 - θ) / 2) := rfl
    have hp : HasDerivAt (fun θ : ℝ ↦ (1 - θ) / 2) (-1 / 2) 0 := by
      have hsub : HasDerivAt (fun θ : ℝ ↦ 1 - θ) (-1) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 1
      simpa [neg_div] using hsub.div_const 2
    have hd : HasDerivAt (fun θ : ℝ ↦ Real.log (pStudent θ () 1)) (-1) 0 := by
      rw [hEq]; exact (hp.log (by norm_num)).congr_deriv (by norm_num)
    rw [hd.hasGradientAt'.gradient]
    simp only [pStudent, pTeacher, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    have hdiv : (1 / 4 : ℝ) / ((1 - 0) / 2) = 2⁻¹ := by norm_num
    rw [hdiv, Real.log_inv]; ring
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog32_le : Real.log (3 / 2) ≤ 1 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hM_eq : teacherSecondMoment μ g = (Real.log (3 / 2)) ^ 2 + (Real.log 2) ^ 2 := by
    rw [teacherSecondMoment_def, hμ_int]; simp [Real.norm_eq_abs, sq_abs, hg0, hg1]
  have hM_pos : 0 < teacherSecondMoment μ g := by rw [hM_eq]; positivity
  have hM_le : teacherSecondMoment μ g ≤ 5 / 4 := by rw [hM_eq]; nlinarith
  have hR_deriv : ∀ θ : ℝ, HasDerivAt R (1 / 2 - θ / 4) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) θ := by
      simpa using ((hasDerivAt_id' θ).const_add 1).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 8) (θ / 4) θ :=
      ((hasDerivAt_pow 2 θ).div_const 8).congr_deriv (by ring)
    exact h1.sub h2
  have hR_grad : ∀ θ : ℝ, gradient R θ = 1 / 2 - θ / 4 :=
    fun θ ↦ (hR_deriv θ).hasGradientAt'.gradient
  have hLipR : TauCeti.IsLipschitzGradOn (1 / 4) R (gradient R) U := by
    rw [PaperLib.Optimization.isLipschitzGradOn_def]
    refine ⟨by norm_num, fun θ _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · rw [hR_grad θ]; exact (hR_deriv θ).hasGradientAt'.hasFDerivAt
    · rw [hR_grad x, hR_grad y, Real.norm_eq_abs, Real.norm_eq_abs]
      have hid : (1 / 2 - x / 4) - (1 / 2 - y / 4) = -(1 / 4) * (x - y) := by ring
      rw [hid, abs_mul]; norm_num
  have hg_meas : AEStronglyMeasurable g μ := StronglyMeasurable.of_discrete.aestronglyMeasurable
  have hg_sq : Integrable (fun p ↦ ‖g p‖ ^ 2) μ := by
    refine integrable_sq_of_bdd hg_meas.norm (|g ((), 0)| + |g ((), 1)|) ?_
    rintro ⟨⟨⟩, v⟩
    fin_cases v
    · simp only [Real.norm_eq_abs, abs_abs]; exact le_add_of_nonneg_right (abs_nonneg _)
    · simp only [Real.norm_eq_abs, abs_abs]; exact le_add_of_nonneg_left (abs_nonneg _)
  have hReg : LocalRegularity μ g R U 0 (1 / 4) w_min w_max η := by
    refine ⟨by norm_num [w_min], by norm_num [w_min], by norm_num [w_max], by norm_num [η],
      hfin, hg_meas, hg_sq, isOpen_Ioo, convex_Ioo (-1) 1, hLipR, ?_⟩
    rintro θ (rfl | ⟨w, hw, rfl⟩)
    · norm_num [U]
    · have hw_bdd : ∀ p, |w p| ≤ w_max := fun p ↦ by
        have hp := (isFeasibleWeight_curry_iff.mp hw).2.2.2 p
        rw [abs_of_pos ((by norm_num [w_min] : 0 < w_min).trans_le hp.1)]; exact hp.2
      have hη_nn : 0 ≤ η := by norm_num [η]
      have hw_nn : 0 ≤ w_max := by norm_num [w_max]
      have hnorm := norm_oneStepUpdate_sub_le μ hg_meas hg_sq 0 hη_nn hw_nn hw_bdd
      rw [sub_zero, Real.norm_eq_abs, hμ_real_univ] at hnorm
      have hsqrt : √(2 * teacherSecondMoment μ g) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      have habs : |oneStepUpdate μ g 0 η w| ≤ 1 / 2 :=
        hnorm.trans (by dsimp only [η, w_max]; linarith)
      rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
  have hgrad_pos : 0 < gradient R (vanillaOneStepUpdate μ g 0 η) := by
    rw [hR_grad]; linarith [hReg.vanillaOneStepUpdate_mem.2]
  have hstep_cond : lam * η * (1 / 4) * teacherSecondMoment μ g ≤ 1 := by
    dsimp only [lam, η]; linarith
  refine ⟨?_, ?_, hM_pos.ne', hgrad_pos.ne', hReg, hstep_cond, ?_⟩
  · intro θ hθ
    refine ⟨fun v ↦ ?_, by simp [Fin.sum_univ_two, pStudent]; ring⟩
    fin_cases v <;> simp [pStudent] <;> linarith [hθ.1, hθ.2]
  · refine ⟨fun v ↦ ?_, by simp [Fin.sum_univ_two, pTeacher]; norm_num⟩
    fin_cases v <;> norm_num [pTeacher]
  · have hc0_ne : c ((), 0) ≠ 0 := by
      simp only [c, tokenCredit_def, RCLike.inner_apply, conj_trivial, hg0]
      exact mul_ne_zero hgrad_pos.ne' hlog32_pos.ne'
    have hmeas_nz : μ {p | c p ≠ 0} ≠ 0 := by
      intro hzero
      have hle : μ {((), 0)} ≤ μ {p | c p ≠ 0} :=
        measure_mono (singleton_subset_iff.mpr hc0_ne)
      have hs0_zero : μ {((), 0)} = 0 := nonpos_iff_eq_zero.mp (hle.trans hzero.le)
      let ind0 : Unit × Fin 2 → ℝ := ({((), (0 : Fin 2))} : Set (Unit × Fin 2)).indicator 1
      have hind_int := hμ_int ind0
      dsimp only [ind0] at hind_int
      rw [integral_indicator (MeasurableSet.singleton _)] at hind_int
      simp only [Pi.one_apply, setIntegral_const, Measure.real, hs0_zero, ENNReal.toReal_zero,
        zero_smul] at hind_int
      simp at hind_int
    have hpos_bound : 0 < (η / (2 * lam)) * occupancyNormSq μ (fun p ↦ wPlus p - 1) :=
      (reward_improvement_bound_pos_iff μ (by norm_num [w_min]) (by norm_num [w_max])
        (by norm_num [lam]) (by norm_num [η])
        (aestronglyMeasurable_tokenCredit hg_meas R 0 η)).mpr hmeas_nz
    have himp := (reward_improvement_over_vanilla hReg (by norm_num [lam]) hstep_cond).1
    linarith

end Papers.arxiv_2609_38025

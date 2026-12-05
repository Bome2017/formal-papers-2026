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

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2609_38025.WeightedOPD

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Practical Dr. OPD Algorithm, JVP Token Credits, and Optimizer-Scaled Implementation

Formalizes the practical Dr. OPD solver from Section 4 (`\label{sec:methodology}`, Algorithm 1
`\label{alg:dr_opd}`) and its implementation details in Appendix B of `main.tex`
(`arXiv:2609.38025v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_38025.tokenDiscrepancy`, `Papers.arxiv_2609_38025.practicalCredit`,
  `Papers.arxiv_2609_38025.hasDerivAt_jvp_credit`, `Papers.arxiv_2609_38025.deriv_jvp_credit`:
  token log-ratio discrepancy `d_t`, practical gradient-inner-product credit `ĉ_t`, and the
  Jacobian--vector product (JVP) directional derivative identity.
* `Papers.arxiv_2609_38025.groupMeanReward`, `Papers.arxiv_2609_38025.groupStdReward`,
  `Papers.arxiv_2609_38025.groupRelativeAdvantage`,
  `Papers.arxiv_2609_38025.groupRelativeAdvantage_eq_zero_of_const`,
  `Papers.arxiv_2609_38025.sum_groupRelativeAdvantage_eq_zero`,
  `Papers.arxiv_2609_38025.lengthNormalizedRewardDirection`:
  GRPO group-relative advantages and length-normalized reward direction `G_k`.
* `Papers.arxiv_2609_38025.rewardMomentumUpdate`,
  `Papers.arxiv_2609_38025.adamwCreditDirection`,
  `Papers.arxiv_2609_38025.adamwCreditDirection_denom_pos`:
  separate reward first-moment EMA and coordinate-wise AdamW-scaled credit direction `u_k`
  reusing `Optimization.AdamParams`, `Optimization.AdamState`,
  `Optimization.adamFirstMomentHat`, and `Optimization.adamSecondMomentHat`.
* `Papers.arxiv_2609_38025.rmsCreditScale`, `Papers.arxiv_2609_38025.practicalClippedWeight`,
  `Papers.arxiv_2609_38025.rmsCreditScale_nonneg`,
  `Papers.arxiv_2609_38025.practicalClippedWeight_mem_Icc`,
  `Papers.arxiv_2609_38025.practicalClippedWeight_pos`,
  `Papers.arxiv_2609_38025.practicalClippedWeight_eq_one_of_zero_credits`:
  per-prompt root-mean-squared (RMS) credit normalization and clipped token weight update.
* `Papers.arxiv_2609_38025.empiricalWeightedGradient`, `Papers.arxiv_2609_38025.drOpdRound`,
  `Papers.arxiv_2609_38025.drOpdSolve`,
  `Papers.arxiv_2609_38025.drOpdRound_eq_vanilla_of_zero_advantage`:
  single training round and `n`-round iteration of Algorithm 1, together
  with exact reduction to vanilla OPD when group rewards agree.
* `Papers.arxiv_2609_38025.softmax2_jvp_credit_pos`,
  `Papers.arxiv_2609_38025.practicalAlgorithm_nontrivial_witness`:
  concrete intended-domain non-vacuity and nontriviality witnesses on `EuclideanSpace ℝ (Fin 2)`
  and `Fin 2`.

## Source correspondence

From `main.tex`:

* `\label{sec:methodology}`,
  `\label{eq:practical_jvp_credit}`: `tokenDiscrepancy`, `grpoRewardDirection`,
  `practicalCredit`, `teacherCorrection_eq_tokenDiscrepancy_smul`,
  `practicalCredit_eq_tokenDiscrepancy_mul_inner`, `hasDerivAt_log_prob_along`,
  `hasDerivAt_jvp_credit`, `deriv_jvp_credit`, `practicalCredit_eq_tokenDiscrepancy_mul_deriv`.
* `\label{eq:practical_weight_update}`, `\label{alg:dr_opd}`: `practicalClippedWeight`,
  `empiricalWeightedGradient`, `vanillaOpdRound`, `drOpdRound`, `drOpdSolve`,
  `drOpdRound_eq_vanilla_of_zero_advantage`.
* `\label{app:method_implementation}`: `groupMeanReward`, `groupStdReward`,
  `groupRelativeAdvantage`, `groupRelativeAdvantage_eq_zero_of_const`,
  `sum_groupRelativeAdvantage_eq_zero`, `responseRewardDirection`,
  `lengthNormalizedRewardDirection`, `tokenMeanActorGradient`.
* `\label{app:reward_direction}`: `rewardMomentumUpdate`, `rewardMomentumSeq`,
  `rewardMomentumState`, `adamwCreditDirection`, `adamwCreditDirection_denom_pos`,
  `practicalCredit_adamwCreditDirection_eq_zero_of_unavailable`,
  `practicalClippedWeight_eq_one_of_zero_direction`.
* `\label{app:practical_details}`: `PromptTokenIndex`, `rmsCreditScale`,
  `rmsCreditScale_nonneg`, `rmsCreditScale_sigma`, `practicalClippedWeight_eq_projIcc`,
  `practicalClippedWeight_mem_Icc`, `practicalClippedWeight_pos`,
  `practicalClippedWeight_eq_one_of_zero_credits`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Optimization Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2609_38025

/-! ### Token discrepancy, practical credit, and JVP directional derivative -/

/-- Token-level teacher-to-student log-probability discrepancy
`d_t = log(p^*(v | s) / p_{\bar\theta}(v | s))`. -/
def tokenDiscrepancy {E S V : Type*} (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (θbar : E) (s : S) (v : V) : ℝ :=
  Real.log (pTeacher s v / pStudent θbar s v)

/-- Unfolding lemma for `tokenDiscrepancy`. -/
theorem tokenDiscrepancy_def {E S V : Type*} (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (θbar : E) (s : S) (v : V) :
    tokenDiscrepancy pStudent pTeacher θbar s v =
      Real.log (pTeacher s v / pStudent θbar s v) := by rfl

/-- Matching positive teacher and student probabilities yield zero token discrepancy. -/
theorem tokenDiscrepancy_eq_zero_of_eq {E S V : Type*} {pStudent : E → S → V → ℝ}
    {pTeacher : S → V → ℝ} {θbar : E} {s : S} {v : V}
    (hp : 0 < pStudent θbar s v) (heq : pTeacher s v = pStudent θbar s v) :
    tokenDiscrepancy pStudent pTeacher θbar s v = 0 := by
  rw [tokenDiscrepancy_def, heq, div_self hp.ne', Real.log_one]

section JVP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Practical token credit `ĉ_t = ⟪g_t, r̂⟫` formed by the inner product of the teacher
correction `g_t` with a reward gradient estimate or credit direction `rHat`. -/
def practicalCredit {S V : Type*} (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (θbar rHat : E) (s : S) (v : V) : ℝ :=
  ⟪teacherCorrection pStudent pTeacher θbar s v, rHat⟫

/-- Unfolding lemma for `practicalCredit`. -/
theorem practicalCredit_def {S V : Type*} (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (θbar rHat : E) (s : S) (v : V) :
    practicalCredit pStudent pTeacher θbar rHat s v =
      ⟪teacherCorrection pStudent pTeacher θbar s v, rHat⟫ := by rfl

@[simp, grind =]
theorem practicalCredit_zero_right {S V : Type*} (pStudent : E → S → V → ℝ)
    (pTeacher : S → V → ℝ) (θbar : E) (s : S) (v : V) :
    practicalCredit pStudent pTeacher θbar 0 s v = 0 := by
  rw [practicalCredit_def, inner_zero_right]

/-- Factorization of the teacher correction as `g_t = d_t • ∇_θ log p_θ(v | s)|_{θ = θbar}`. -/
theorem teacherCorrection_eq_tokenDiscrepancy_smul {S V : Type*}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (θbar : E) (s : S) (v : V) :
    teacherCorrection pStudent pTeacher θbar s v =
      tokenDiscrepancy pStudent pTeacher θbar s v •
        gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar := by
  rw [teacherCorrection_def, tokenDiscrepancy_def]

/-- Inner-product factorization `ĉ_t = d_t * ⟪∇_θ log p_θ(v | s)|_{θ = θbar}, r̂⟫`. -/
theorem practicalCredit_eq_tokenDiscrepancy_mul_inner {S V : Type*}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (θbar rHat : E) (s : S) (v : V) :
    practicalCredit pStudent pTeacher θbar rHat s v =
      tokenDiscrepancy pStudent pTeacher θbar s v *
        ⟪gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar, rHat⟫ := by
  rw [practicalCredit_def, teacherCorrection_eq_tokenDiscrepancy_smul, real_inner_smul_left]

/-- Directional derivative of `ε ↦ log p_{θbar + ε • rHat}(v | s)` at `ε = 0` along `rHat`. -/
theorem hasDerivAt_log_prob_along {S V : Type*}
    {pStudent : E → S → V → ℝ} {θbar rHat : E} {s : S} {v : V}
    (hgrad : HasGradientAt (fun θ ↦ Real.log (pStudent θ s v))
      (gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar) θbar) :
    HasDerivAt (fun ε : ℝ ↦ Real.log (pStudent (θbar + ε • rHat) s v))
      ⟪gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar, rHat⟫ 0 := by
  let z := gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar
  have hline : HasDerivAt (fun ε : ℝ ↦ θbar + ε • rHat) rHat 0 := by
    have hsmul : HasDerivAt (fun ε : ℝ ↦ ε • rHat) rHat 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const rHat
    simpa using hsmul.const_add θbar
  have hgrad0 : HasFDerivAt (fun θ ↦ Real.log (pStudent θ s v)) (innerSL ℝ z)
      (θbar + (0 : ℝ) • rHat) := by
    rw [zero_smul, add_zero]
    exact hgrad.hasFDerivAt
  have hcomp := (hgrad0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  rw [Function.comp_def] at hcomp
  exact hcomp.congr_deriv (by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, innerSL_apply_apply, z])

/-- Jacobian--vector product (JVP) directional derivative identity: differentiating
`ε ↦ d_t * log p_{θbar + ε • rHat}(v | s)` at `ε = 0` yields `practicalCredit` without
materializing per-token parameter gradients. -/
theorem hasDerivAt_jvp_credit {S V : Type*}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {θbar rHat : E} {s : S} {v : V}
    (hgrad : HasGradientAt (fun θ ↦ Real.log (pStudent θ s v))
      (gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar) θbar) :
    HasDerivAt
      (fun ε : ℝ ↦
        tokenDiscrepancy pStudent pTeacher θbar s v * Real.log (pStudent (θbar + ε • rHat) s v))
      (practicalCredit pStudent pTeacher θbar rHat s v) 0 := by
  rw [practicalCredit_eq_tokenDiscrepancy_mul_inner]
  exact (hasDerivAt_log_prob_along hgrad).const_mul (tokenDiscrepancy pStudent pTeacher θbar s v)

/-- `deriv` form of the JVP credit identity at `ε = 0`. -/
theorem deriv_jvp_credit {S V : Type*}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {θbar rHat : E} {s : S} {v : V}
    (hgrad : HasGradientAt (fun θ ↦ Real.log (pStudent θ s v))
      (gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar) θbar) :
    deriv
      (fun ε : ℝ ↦
        tokenDiscrepancy pStudent pTeacher θbar s v * Real.log (pStudent (θbar + ε • rHat) s v))
      0 = practicalCredit pStudent pTeacher θbar rHat s v :=
  (hasDerivAt_jvp_credit hgrad).deriv

/-- Scalar-factored `deriv` form `ĉ_t = d_t * (d/dε)|_{ε=0} log p_{θbar + ε • rHat}(v | s)`. -/
theorem practicalCredit_eq_tokenDiscrepancy_mul_deriv {S V : Type*}
    {pStudent : E → S → V → ℝ} {pTeacher : S → V → ℝ} {θbar rHat : E} {s : S} {v : V}
    (hgrad : HasGradientAt (fun θ ↦ Real.log (pStudent θ s v))
      (gradient (fun θ ↦ Real.log (pStudent θ s v)) θbar) θbar) :
    practicalCredit pStudent pTeacher θbar rHat s v =
      tokenDiscrepancy pStudent pTeacher θbar s v *
        deriv (fun ε : ℝ ↦ Real.log (pStudent (θbar + ε • rHat) s v)) 0 := by
  rw [practicalCredit_eq_tokenDiscrepancy_mul_inner, (hasDerivAt_log_prob_along hgrad).deriv]

end JVP

/-! ### Group-relative reward signal and length-normalized reward direction -/

/-- Sample mean reward `(1 / K) * ∑ i, r i` across `K` responses. -/
def groupMeanReward {K : ℕ} (r : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ i : Fin K, r i

/-- Unfolding lemma for `groupMeanReward`. -/
theorem groupMeanReward_def {K : ℕ} (r : Fin K → ℝ) :
    groupMeanReward r = (1 / (K : ℝ)) * ∑ i : Fin K, r i := by rfl

/-- Sample standard deviation `√((1 / (K - 1)) * ∑ i, (r i - r̄) ^ 2)` across `K` responses.
Meaningful for `2 ≤ K`, where `(K : ℝ) - 1 > 0`. -/
def groupStdReward {K : ℕ} (r : Fin K → ℝ) : ℝ :=
  Real.sqrt ((1 / ((K : ℝ) - 1)) * ∑ i : Fin K, (r i - groupMeanReward r) ^ 2)

/-- Unfolding lemma for `groupStdReward`. -/
theorem groupStdReward_def {K : ℕ} (r : Fin K → ℝ) :
    groupStdReward r =
      Real.sqrt ((1 / ((K : ℝ) - 1)) * ∑ i : Fin K, (r i - groupMeanReward r) ^ 2) := by rfl

/-- Group-relative advantage `A_i = (r_i - r̄) / (s + ε_A)` with stabilization `epsA > 0`. -/
def groupRelativeAdvantage {K : ℕ} (epsA : ℝ) (r : Fin K → ℝ) (i : Fin K) : ℝ :=
  (r i - groupMeanReward r) / (groupStdReward r + epsA)

/-- Unfolding lemma for `groupRelativeAdvantage`. -/
theorem groupRelativeAdvantage_def {K : ℕ} (epsA : ℝ) (r : Fin K → ℝ) (i : Fin K) :
    groupRelativeAdvantage epsA r i =
      (r i - groupMeanReward r) / (groupStdReward r + epsA) := by rfl

/-- Nonnegativity of the sample-variance radicand in `groupStdReward` whenever `2 ≤ K`. -/
theorem sampleVarianceReward_nonneg {K : ℕ} (hK : 2 ≤ K) (r : Fin K → ℝ) :
    0 ≤ (1 / ((K : ℝ) - 1)) * ∑ i : Fin K, (r i - groupMeanReward r) ^ 2 := by
  have hK1 : 0 < (K : ℝ) - 1 := by
    have hK_cast : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
    linarith
  exact mul_nonneg (one_div_nonneg.mpr hK1.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `groupStdReward`. -/
theorem groupStdReward_nonneg {K : ℕ} (r : Fin K → ℝ) : 0 ≤ groupStdReward r := by
  rw [groupStdReward_def]; exact Real.sqrt_nonneg _

/-- Strict positivity of `groupStdReward r + epsA` whenever `0 < epsA`. -/
theorem groupStdReward_add_eps_pos {K : ℕ} {epsA : ℝ} (heps : 0 < epsA) (r : Fin K → ℝ) :
    0 < groupStdReward r + epsA :=
  add_pos_of_nonneg_of_pos (groupStdReward_nonneg r) heps

/-- If all rewards in a group agree, `groupMeanReward r` equals the common reward `r i`. -/
theorem groupMeanReward_eq_of_const {K : ℕ} {r : Fin K → ℝ}
    (hconst : ∀ i j : Fin K, r i = r j) (i : Fin K) :
    groupMeanReward r = r i := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hsum : ∑ j : Fin K, r j = (K : ℝ) * r i := by
    calc ∑ j : Fin K, r j = ∑ _j : Fin K, r i := Finset.sum_congr rfl fun j _ ↦ hconst j i
      _ = (K : ℝ) * r i := by simp
  rw [groupMeanReward_def, hsum]; field_simp [hKne]

/-- If all rewards in a group agree, `groupStdReward r = 0`. -/
theorem groupStdReward_eq_zero_of_const {K : ℕ} {r : Fin K → ℝ}
    (hconst : ∀ i j : Fin K, r i = r j) :
    groupStdReward r = 0 := by
  rw [groupStdReward_def]
  have hsum : ∑ i : Fin K, (r i - groupMeanReward r) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [groupMeanReward_eq_of_const hconst i, sub_self, sq, mul_zero]
  rw [hsum, mul_zero, Real.sqrt_zero]

/-- If all rewards in a group agree, every group-relative advantage vanishes. -/
theorem groupRelativeAdvantage_eq_zero_of_const {K : ℕ} (epsA : ℝ) {r : Fin K → ℝ}
    (hconst : ∀ i j : Fin K, r i = r j) (i : Fin K) :
    groupRelativeAdvantage epsA r i = 0 := by
  rw [groupRelativeAdvantage_def, groupMeanReward_eq_of_const hconst i, sub_self, zero_div]

@[simp]
theorem groupRelativeAdvantage_const {K : ℕ} (epsA c : ℝ) (i : Fin K) :
    groupRelativeAdvantage epsA (fun _ ↦ c) i = 0 :=
  groupRelativeAdvantage_eq_zero_of_const epsA (fun _ _ ↦ rfl) i

/-- For any group of size `2 ≤ K`, the group-relative advantages sum to zero across the group. -/
theorem sum_groupRelativeAdvantage_eq_zero {K : ℕ} (hK : 2 ≤ K) (epsA : ℝ) (r : Fin K → ℝ) :
    ∑ i : Fin K, groupRelativeAdvantage epsA r i = 0 := by
  have hKne : (K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hK))
  have hnum : ∑ i : Fin K, (r i - groupMeanReward r) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      groupMeanReward_def]
    field_simp [hKne]; ring
  simp_rw [groupRelativeAdvantage_def]
  rw [← Finset.sum_div, hnum, zero_div]

section RewardDirection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unnormalized GRPO batch reward gradient estimator:
`(1 / (|B| * K)) • ∑_{b, i} A_{bi} • ∑_t ∇_θ log p_θ(y_{bi,t} | s_{bi,t})|_{θ = θbar}`. -/
def grpoRewardDirection {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (θbar : E) (epsA : ℝ)
    (rewards : B → Fin K → ℝ) (rollouts : B → Fin K → List (S × V)) : E :=
  if Fintype.card B * K = 0 then 0
  else (1 / ((Fintype.card B * K : ℕ) : ℝ)) • ∑ b : B, ∑ i : Fin K,
    groupRelativeAdvantage epsA (rewards b) i •
      ((rollouts b i).map fun sv ↦
        gradient (fun θ ↦ Real.log (pStudent θ sv.1 sv.2)) θbar).sum

/-- Unfolding lemma for `grpoRewardDirection`. -/
theorem grpoRewardDirection_def {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (θbar : E) (epsA : ℝ)
    (rewards : B → Fin K → ℝ) (rollouts : B → Fin K → List (S × V)) :
    grpoRewardDirection pStudent θbar epsA rewards rollouts =
      if Fintype.card B * K = 0 then 0
      else (1 / ((Fintype.card B * K : ℕ) : ℝ)) • ∑ b : B, ∑ i : Fin K,
        groupRelativeAdvantage epsA (rewards b) i •
          ((rollouts b i).map fun sv ↦
            gradient (fun θ ↦ Real.log (pStudent θ sv.1 sv.2)) θbar).sum := by rfl

/-- If rewards agree within every prompt group, `grpoRewardDirection` vanishes. -/
theorem grpoRewardDirection_eq_zero_of_const {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (θbar : E) (epsA : ℝ)
    {rewards : B → Fin K → ℝ} (rollouts : B → Fin K → List (S × V))
    (hconst : ∀ b i j, rewards b i = rewards b j) :
    grpoRewardDirection pStudent θbar epsA rewards rollouts = 0 := by
  rw [grpoRewardDirection_def]
  split_ifs
  · rfl
  · have hsum : (∑ b : B, ∑ i : Fin K,
        groupRelativeAdvantage epsA (rewards b) i •
          ((rollouts b i).map fun sv ↦
            gradient (fun θ ↦ Real.log (pStudent θ sv.1 sv.2)) θbar).sum) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [groupRelativeAdvantage_eq_zero_of_const epsA (hconst b) i, zero_smul]
    rw [hsum, smul_zero]

/-- Single-response length-normalized log-probability gradient contribution
`(A / T) • ∑_{t=1}^T ∇_θ log p_θ(y_t | s_t)|_{θ = θbar}`, returning `0` when `T = 0`. -/
def responseRewardDirection {S V : Type*} (pStudent : E → S → V → ℝ) (θbar : E)
    (adv : ℝ) (traj : List (S × V)) : E :=
  if traj.isEmpty then 0
  else (adv / (traj.length : ℝ)) •
    (traj.map fun sv ↦ gradient (fun θ ↦ Real.log (pStudent θ sv.1 sv.2)) θbar).sum

/-- Unfolding lemma for `responseRewardDirection`. -/
theorem responseRewardDirection_def {S V : Type*} (pStudent : E → S → V → ℝ) (θbar : E)
    (adv : ℝ) (traj : List (S × V)) :
    responseRewardDirection pStudent θbar adv traj =
      if traj.isEmpty then 0
      else (adv / (traj.length : ℝ)) •
        (traj.map fun sv ↦ gradient (fun θ ↦ Real.log (pStudent θ sv.1 sv.2)) θbar).sum := by rfl

/-- A response with `0` valid tokens (`traj = []`) contributes `0`. -/
@[simp, grind =]
theorem responseRewardDirection_nil {S V : Type*} (pStudent : E → S → V → ℝ) (θbar : E)
    (adv : ℝ) :
    responseRewardDirection pStudent θbar adv ([] : List (S × V)) = 0 := by rfl

/-- A response with zero group-relative advantage (`adv = 0`) contributes `0`. -/
@[simp, grind =]
theorem responseRewardDirection_zero_adv {S V : Type*} (pStudent : E → S → V → ℝ) (θbar : E)
    (traj : List (S × V)) :
    responseRewardDirection pStudent θbar 0 traj = 0 := by
  rw [responseRewardDirection_def]; split_ifs
  · rfl
  · rw [zero_div, zero_smul]

/-- For a response with at least one valid token (`traj ≠ []`), `responseRewardDirection` unfolds
with strictly positive denominator `(traj.length : ℝ) > 0`. -/
theorem responseRewardDirection_of_ne_nil {S V : Type*} (pStudent : E → S → V → ℝ) (θbar : E)
    (adv : ℝ) {traj : List (S × V)} (htraj : traj ≠ []) :
    responseRewardDirection pStudent θbar adv traj =
      (adv / (traj.length : ℝ)) •
        (traj.map fun sv ↦ gradient (fun θ ↦ Real.log (pStudent θ sv.1 sv.2)) θbar).sum := by
  rw [responseRewardDirection_def]
  split_ifs with h
  · exact absurd (List.isEmpty_iff.mp h) htraj
  · rfl

/-- Length-normalized reward direction `G_k` across prompt groups:
`∑_b (1 / K) • ∑_{i=1}^K (A_{bi} / T_{bi}) • ∑_{t=1}^{T_{bi}} ∇_θ log p_θ(y_{bi,t} | s_{bi,t})`. -/
def lengthNormalizedRewardDirection {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (θbar : E) (epsA : ℝ)
    (rewards : B → Fin K → ℝ) (rollouts : B → Fin K → List (S × V)) : E :=
  if K = 0 then 0
  else ∑ b : B, (1 / (K : ℝ)) • ∑ i : Fin K,
    responseRewardDirection pStudent θbar
      (groupRelativeAdvantage epsA (rewards b) i) (rollouts b i)

/-- Unfolding lemma for `lengthNormalizedRewardDirection`. -/
theorem lengthNormalizedRewardDirection_def {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (θbar : E) (epsA : ℝ)
    (rewards : B → Fin K → ℝ) (rollouts : B → Fin K → List (S × V)) :
    lengthNormalizedRewardDirection pStudent θbar epsA rewards rollouts =
      if K = 0 then 0
      else ∑ b : B, (1 / (K : ℝ)) • ∑ i : Fin K,
        responseRewardDirection pStudent θbar
          (groupRelativeAdvantage epsA (rewards b) i) (rollouts b i) := by rfl

/-- Responses with `0` valid tokens contribute `0` to `lengthNormalizedRewardDirection`:
restricting the inner sum to nonempty responses leaves `G_k` unchanged. -/
theorem lengthNormalizedRewardDirection_eq_sum_filter_nonempty {B S V : Type*} [Fintype B]
    {K : ℕ} (hK : 0 < K) (pStudent : E → S → V → ℝ) (θbar : E) (epsA : ℝ)
    (rewards : B → Fin K → ℝ) (rollouts : B → Fin K → List (S × V)) :
    lengthNormalizedRewardDirection pStudent θbar epsA rewards rollouts =
      ∑ b : B, (1 / (K : ℝ)) •
        ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ rollouts b i ≠ []),
          responseRewardDirection pStudent θbar
            (groupRelativeAdvantage epsA (rewards b) i) (rollouts b i) := by
  rw [lengthNormalizedRewardDirection_def]
  split_ifs with hK0
  · exact absurd hK0 hK.ne'
  · refine Finset.sum_congr rfl fun b _ ↦ congrArg ((1 / (K : ℝ)) • ·) ?_
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hnil : rollouts b i = [] := by simpa [Finset.mem_filter] using hi
    rw [hnil, responseRewardDirection_nil]

/-- If all responses in every prompt group have `0` valid tokens, then `G_k = 0`. -/
theorem lengthNormalizedRewardDirection_eq_zero_of_all_empty {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (θbar : E) (epsA : ℝ)
    (rewards : B → Fin K → ℝ) {rollouts : B → Fin K → List (S × V)}
    (hempty : ∀ b i, rollouts b i = []) :
    lengthNormalizedRewardDirection pStudent θbar epsA rewards rollouts = 0 := by
  rw [lengthNormalizedRewardDirection_def]
  split_ifs
  · rfl
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hinner : (∑ i : Fin K, responseRewardDirection pStudent θbar
        (groupRelativeAdvantage epsA (rewards b) i) (rollouts b i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hempty b i, responseRewardDirection_nil]
    rw [hinner, smul_zero]

/-- If rewards agree within every prompt group, `lengthNormalizedRewardDirection` is `0`. -/
theorem lengthNormalizedRewardDirection_eq_zero_of_const {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (θbar : E) (epsA : ℝ)
    {rewards : B → Fin K → ℝ} (rollouts : B → Fin K → List (S × V))
    (hconst : ∀ b i j, rewards b i = rewards b j) :
    lengthNormalizedRewardDirection pStudent θbar epsA rewards rollouts = 0 := by
  rw [lengthNormalizedRewardDirection_def]
  split_ifs
  · rfl
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hinner : (∑ i : Fin K, responseRewardDirection pStudent θbar
        (groupRelativeAdvantage epsA (rewards b) i) (rollouts b i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [groupRelativeAdvantage_eq_zero_of_const epsA (hconst b) i,
          responseRewardDirection_zero_adv]
    rw [hinner, smul_zero]

end RewardDirection

/-! ### Optimizer-scaled credit direction -/

/-- Separate exponential moving average update for the reward first moment
`m_k^R = β₁ m_{k-1}^R + (1 - β₁) G_k`. -/
def rewardMomentumUpdate {ι : Type*} (cfg : AdamParams) (mPrev gReward : ι → ℝ) : ι → ℝ :=
  fun i ↦ cfg.beta1 * mPrev i + (1 - cfg.beta1) * gReward i

/-- Unfolding lemma for `rewardMomentumUpdate`. -/
theorem rewardMomentumUpdate_def {ι : Type*} (cfg : AdamParams) (mPrev gReward : ι → ℝ) :
    rewardMomentumUpdate cfg mPrev gReward =
      fun i ↦ cfg.beta1 * mPrev i + (1 - cfg.beta1) * gReward i := by rfl

@[simp, grind =]
theorem rewardMomentumUpdate_apply {ι : Type*} (cfg : AdamParams) (mPrev gReward : ι → ℝ)
    (i : ι) :
    rewardMomentumUpdate cfg mPrev gReward i =
      cfg.beta1 * mPrev i + (1 - cfg.beta1) * gReward i := by rfl

@[simp, grind =]
theorem rewardMomentumUpdate_zero {ι : Type*} (cfg : AdamParams) :
    rewardMomentumUpdate cfg (0 : ι → ℝ) 0 = 0 := by
  ext i; simp [rewardMomentumUpdate_apply]

/-- Iterated reward first-moment sequence `m_k^R` starting from `m_0^R = 0`. -/
def rewardMomentumSeq {ι : Type*} (cfg : AdamParams) (gSeq : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | k + 1 => rewardMomentumUpdate cfg (rewardMomentumSeq cfg gSeq k) (gSeq (k + 1))

@[simp, grind =]
theorem rewardMomentumSeq_zero {ι : Type*} (cfg : AdamParams) (gSeq : ℕ → ι → ℝ) :
    rewardMomentumSeq cfg gSeq 0 = 0 := by rfl

@[simp, grind =]
theorem rewardMomentumSeq_succ {ι : Type*} (cfg : AdamParams) (gSeq : ℕ → ι → ℝ) (k : ℕ) :
    rewardMomentumSeq cfg gSeq (k + 1) =
      rewardMomentumUpdate cfg (rewardMomentumSeq cfg gSeq k) (gSeq (k + 1)) := by rfl

/-- Canonical `Optimization.AdamState` packaging the pre-round-`k` reward first moment `m_{k-1}^R`
at step count `k - 1` so bias correction reuses `Optimization.adamFirstMomentHat`. -/
def rewardMomentumState {ι : Type*} (k : ℕ) (mPrev : ι → ℝ) : AdamState ι where
  step := k - 1
  params := 0
  firstMoment := mPrev
  secondMoment := 0

/-- Unfolding lemma for `rewardMomentumState`. -/
theorem rewardMomentumState_def {ι : Type*} (k : ℕ) (mPrev : ι → ℝ) :
    rewardMomentumState k mPrev =
      { step := k - 1, params := 0, firstMoment := mPrev, secondMoment := 0 } := by rfl

@[simp, grind =]
theorem rewardMomentumState_step {ι : Type*} (k : ℕ) (mPrev : ι → ℝ) :
    (rewardMomentumState k mPrev).step = k - 1 := by rfl

@[simp, grind =]
theorem rewardMomentumState_firstMoment {ι : Type*} (k : ℕ) (mPrev : ι → ℝ) :
    (rewardMomentumState k mPrev).firstMoment = mPrev := by rfl

/-- Optimizer-scaled credit direction `u_k`: for training round
`2 ≤ k` and actor step count `1 ≤ stActor.step`, divides the bias-corrected reward first moment
`Optimization.adamFirstMomentHat` by `√(Optimization.adamSecondMomentHat cfg stActor i) + cfg.eps`
(excluding decoupled weight decay), and falls back to `0` when unavailable. -/
def adamwCreditDirection {ι : Type*} (cfg : AdamParams) (k : ℕ) (mPrev : ι → ℝ)
    (stActor : AdamState ι) : ι → ℝ :=
  if 2 ≤ k ∧ 1 ≤ stActor.step then
    fun i ↦
      adamFirstMomentHat cfg (rewardMomentumState k mPrev) i /
        (Real.sqrt (adamSecondMomentHat cfg stActor i) + cfg.eps)
  else 0

/-- Unfolding lemma for `adamwCreditDirection`. -/
theorem adamwCreditDirection_def {ι : Type*} (cfg : AdamParams) (k : ℕ) (mPrev : ι → ℝ)
    (stActor : AdamState ι) :
    adamwCreditDirection cfg k mPrev stActor =
      if 2 ≤ k ∧ 1 ≤ stActor.step then
        fun i ↦
          adamFirstMomentHat cfg (rewardMomentumState k mPrev) i /
            (Real.sqrt (adamSecondMomentHat cfg stActor i) + cfg.eps)
      else 0 := by rfl

/-- Explicit coordinate formula for `adamwCreditDirection` when `2 ≤ k` and `1 ≤ stActor.step`. -/
theorem adamwCreditDirection_of_available {ι : Type*} (cfg : AdamParams) {k : ℕ}
    (hk : 2 ≤ k) (mPrev : ι → ℝ) {stActor : AdamState ι} (hj : 1 ≤ stActor.step) (i : ι) :
    adamwCreditDirection cfg k mPrev stActor i =
      adamFirstMomentHat cfg (rewardMomentumState k mPrev) i /
        (Real.sqrt (adamSecondMomentHat cfg stActor i) + cfg.eps) := by
  rw [adamwCreditDirection_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hk, hj⟩ h

/-- Fallback when momentum or actor optimizer state is unavailable: `u_k = 0`. -/
theorem adamwCreditDirection_of_unavailable {ι : Type*} (cfg : AdamParams) {k : ℕ}
    (mPrev : ι → ℝ) {stActor : AdamState ι} (hunavail : ¬ (2 ≤ k ∧ 1 ≤ stActor.step)) :
    adamwCreditDirection cfg k mPrev stActor = 0 := by
  rw [adamwCreditDirection_def]
  split_ifs
  rfl

@[simp, grind =]
theorem adamwCreditDirection_round_one {ι : Type*} (cfg : AdamParams) (mPrev : ι → ℝ)
    (stActor : AdamState ι) :
    adamwCreditDirection cfg 1 mPrev stActor = 0 :=
  adamwCreditDirection_of_unavailable cfg mPrev (by omega)

@[simp, grind =]
theorem adamwCreditDirection_zero_momentum {ι : Type*} (cfg : AdamParams) (k : ℕ)
    (stActor : AdamState ι) :
    adamwCreditDirection cfg k 0 stActor = 0 := by
  rw [adamwCreditDirection_def]; split_ifs
  · ext i; simp [adamFirstMomentHat_def]
  · rfl

/-- Exclusion of decoupled weight decay: `adamwCreditDirection` depends on `stActor` only through
`stActor.step` and `stActor.secondMoment`, and is invariant under changing `stActor.params`. -/
theorem adamwCreditDirection_indep_params {ι : Type*} (cfg : AdamParams) (k : ℕ) (mPrev : ι → ℝ)
    (stActor : AdamState ι) (θ' : ι → ℝ) :
    adamwCreditDirection cfg k mPrev { stActor with params := θ' } =
      adamwCreditDirection cfg k mPrev stActor := by
  simp [adamwCreditDirection_def, adamSecondMomentHat_def]

/-- Strict positivity of `√(Optimization.adamSecondMomentHat cfg stActor i) + cfg.eps` whenever
`0 < cfg.eps`. -/
theorem adamwCreditDirection_denom_pos {ι : Type*} (cfg : AdamParams) (stActor : AdamState ι)
    (i : ι) (heps : 0 < cfg.eps) :
    0 < Real.sqrt (adamSecondMomentHat cfg stActor i) + cfg.eps :=
  sqrt_adamSecondMomentHat_add_eps_pos cfg stActor i heps

/-- Under admissible Adam hyperparameters, `2 ≤ k`, `1 ≤ stActor.step`, and nonnegative actor
second moments, both bias-correction denominators are strictly positive and the bias-corrected
second moment under the square root is nonnegative. -/
theorem adamwCreditDirection_wellDefined {ι : Type*} {cfg : AdamParams} (hcfg : cfg.IsAdmissible)
    {k : ℕ} (hk : 2 ≤ k) {stActor : AdamState ι} (hj : 1 ≤ stActor.step) (i : ι)
    (hv : 0 ≤ stActor.secondMoment i) :
    0 < 1 - cfg.beta1 ^ (k - 1) ∧
      0 ≤ adamSecondMomentHat cfg stActor i ∧
      0 < Real.sqrt (adamSecondMomentHat cfg stActor i) + cfg.eps :=
  ⟨one_sub_beta1_pow_pos hcfg (by omega),
   adamSecondMomentHat_nonneg cfg stActor i hcfg.beta2_nonneg hcfg.beta2_lt_one (by omega) hv,
   adamwCreditDirection_denom_pos cfg stActor i hcfg.eps_pos⟩

/-! ### RMS credit scale and clipped weight update -/

/-- Valid response-token index set `I_{kb} = {(i, t) : 1 ≤ i ≤ K, 1 ≤ t ≤ T_{bi}}` across `K`
rollouts for a single prompt. -/
abbrev PromptTokenIndex {K : ℕ} {α : Type*} (rollouts : Fin K → List α) : Type :=
  Σ i : Fin K, Fin (rollouts i).length

/-- Total valid response-token count `N_{kb} = |I_{kb}| = ∑_{i=1}^K T_{bi}`. -/
theorem card_promptTokenIndex {K : ℕ} {α : Type*} (rollouts : Fin K → List α) :
    Fintype.card (PromptTokenIndex rollouts) = ∑ i : Fin K, (rollouts i).length := by
  simp [PromptTokenIndex]

/-- Root-mean-squared (RMS) credit scale `σ = √((1 / N) * ∑ idx, (c idx) ^ 2)` for `N > 0`, and
`0` when `N = 0`. -/
def rmsCreditScale {ι : Type*} [Fintype ι] (c : ι → ℝ) : ℝ :=
  if Fintype.card ι = 0 then 0
  else Real.sqrt ((1 / (Fintype.card ι : ℝ)) * ∑ idx : ι, (c idx) ^ 2)

/-- Unfolding lemma for `rmsCreditScale`. -/
theorem rmsCreditScale_def {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    rmsCreditScale c =
      if Fintype.card ι = 0 then 0
      else Real.sqrt ((1 / (Fintype.card ι : ℝ)) * ∑ idx : ι, (c idx) ^ 2) := by rfl

/-- Nonnegativity of `rmsCreditScale`. -/
theorem rmsCreditScale_nonneg {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    0 ≤ rmsCreditScale c := by
  rw [rmsCreditScale_def]; split_ifs
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- If all credits vanish, then `rmsCreditScale c = 0`. -/
theorem rmsCreditScale_eq_zero_of_zero {ι : Type*} [Fintype ι] {c : ι → ℝ}
    (hc : ∀ idx, c idx = 0) :
    rmsCreditScale c = 0 := by
  rw [rmsCreditScale_def]; split_ifs
  · rfl
  · have hsum : ∑ idx : ι, (c idx) ^ 2 = 0 :=
      Finset.sum_eq_zero fun idx _ ↦ by rw [hc idx, sq, mul_zero]
    rw [hsum, mul_zero, Real.sqrt_zero]

@[simp, grind =]
theorem rmsCreditScale_zero {ι : Type*} [Fintype ι] :
    rmsCreditScale (0 : ι → ℝ) = 0 :=
  rmsCreditScale_eq_zero_of_zero fun _ ↦ rfl

/-- Explicit double-sum formula for `σ_{kb}` over `PromptTokenIndex rollouts` when
`0 < ∑ i, T_{bi}`. -/
theorem rmsCreditScale_sigma {K : ℕ} {α : Type*} (rollouts : Fin K → List α)
    (c : PromptTokenIndex rollouts → ℝ) (hN : 0 < ∑ i : Fin K, (rollouts i).length) :
    rmsCreditScale c =
      Real.sqrt ((1 / ((∑ i : Fin K, (rollouts i).length : ℕ) : ℝ)) *
        ∑ i : Fin K, ∑ t : Fin (rollouts i).length, (c ⟨i, t⟩) ^ 2) := by
  rw [rmsCreditScale_def, card_promptTokenIndex]
  split_ifs with h0
  · exact absurd h0 hN.ne'
  · rw [Fintype.sum_sigma]

/-- Strict positivity of the stabilized RMS denominator `max σ epsSigma` when `0 < epsSigma`. -/
theorem max_rms_eps_pos (sigma : ℝ) {epsSigma : ℝ} (heps : 0 < epsSigma) :
    0 < max sigma epsSigma :=
  lt_max_of_lt_right heps

/-- Practical RMS-normalized clipped token weight
`ŵ = max wMin (min wMax (1 + λ * (c / max σ epsSigma)))`. -/
def practicalClippedWeight (wMin wMax lam sigma epsSigma c : ℝ) : ℝ :=
  max wMin (min wMax (1 + lam * (c / max sigma epsSigma)))

/-- Unfolding lemma for `practicalClippedWeight`. -/
theorem practicalClippedWeight_def (wMin wMax lam sigma epsSigma c : ℝ) :
    practicalClippedWeight wMin wMax lam sigma epsSigma c =
      max wMin (min wMax (1 + lam * (c / max sigma epsSigma))) := by rfl

/-- Equivalence of `practicalClippedWeight` with `Set.projIcc` when `wMin ≤ wMax`. -/
theorem practicalClippedWeight_eq_projIcc {wMin wMax : ℝ} (hw : wMin ≤ wMax)
    (lam sigma epsSigma c : ℝ) :
    practicalClippedWeight wMin wMax lam sigma epsSigma c =
      (Set.projIcc wMin wMax hw (1 + lam * (c / max sigma epsSigma)) : ℝ) := by
  rw [practicalClippedWeight_def, Set.coe_projIcc]

/-- Clipped token weights lie in `[wMin, wMax]` whenever `wMin ≤ wMax`. -/
theorem practicalClippedWeight_mem_Icc {wMin wMax : ℝ} (hw : wMin ≤ wMax)
    (lam sigma epsSigma c : ℝ) :
    practicalClippedWeight wMin wMax lam sigma epsSigma c ∈ Set.Icc wMin wMax := by
  rw [practicalClippedWeight_def]
  exact ⟨le_max_left _ _, max_le hw (min_le_left _ _)⟩

/-- Strict positivity of practical clipped token weights whenever `0 < wMin ≤ wMax`, preserving
the positive-weight requirement of weighted OPD. -/
theorem practicalClippedWeight_pos {wMin wMax : ℝ} (hwMin : 0 < wMin) (hw : wMin ≤ wMax)
    (lam sigma epsSigma c : ℝ) :
    0 < practicalClippedWeight wMin wMax lam sigma epsSigma c :=
  lt_of_lt_of_le hwMin (practicalClippedWeight_mem_Icc hw lam sigma epsSigma c).1

/-- Zero single-token credit maps to unit weight `1` whenever `wMin ≤ 1 ≤ wMax`. -/
@[simp, grind =]
theorem practicalClippedWeight_zero_credit {wMin wMax : ℝ} (hwMin : wMin ≤ 1) (hwMax : 1 ≤ wMax)
    (lam sigma epsSigma : ℝ) :
    practicalClippedWeight wMin wMax lam sigma epsSigma 0 = 1 := by
  rw [practicalClippedWeight_def, zero_div, mul_zero, add_zero, min_eq_right hwMax,
    max_eq_right hwMin]

/-- If all credits for a prompt vanish and `wMin ≤ 1 ≤ wMax`, then `σ = 0` and every valid token
receives weight `1`. -/
theorem practicalClippedWeight_eq_one_of_zero_credits {ι : Type*} [Fintype ι]
    {wMin wMax : ℝ} (hwMin : wMin ≤ 1) (hwMax : 1 ≤ wMax) (lam epsSigma : ℝ) {c : ι → ℝ}
    (hc : ∀ idx, c idx = 0) :
    rmsCreditScale c = 0 ∧
      ∀ idx : ι, practicalClippedWeight wMin wMax lam (rmsCreditScale c) epsSigma (c idx) = 1 := by
  refine ⟨rmsCreditScale_eq_zero_of_zero hc, fun idx ↦ ?_⟩
  rw [hc idx, practicalClippedWeight_zero_credit hwMin hwMax]

/-- When the credit direction `u` is `0`, all JVP token credits vanish, `σ = 0`, and all
practical clipped token weights equal `1`. -/
theorem practicalClippedWeight_eq_one_of_zero_direction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S V ι : Type*} [Fintype ι]
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (θbar : E)
    (tokens : ι → S × V) {wMin wMax : ℝ} (hwMin : wMin ≤ 1) (hwMax : 1 ≤ wMax)
    (lam epsSigma : ℝ) :
    let c : ι → ℝ := fun idx ↦
      practicalCredit pStudent pTeacher θbar 0 (tokens idx).1 (tokens idx).2
    (∀ idx, c idx = 0) ∧ rmsCreditScale c = 0 ∧
      ∀ idx : ι, practicalClippedWeight wMin wMax lam (rmsCreditScale c) epsSigma (c idx) = 1 := by
  intro c
  have hc : ∀ idx, c idx = 0 := fun idx ↦ practicalCredit_zero_right _ _ _ _ _
  exact ⟨hc, practicalClippedWeight_eq_one_of_zero_credits hwMin hwMax lam epsSigma hc⟩

/-- Coordinate-space (`EuclideanSpace ℝ ι`) bridge for `\label{app:reward_direction}`: whenever
`adamwCreditDirection cfg k mPrev stActor = 0` (in particular when `k < 2` or `stActor.step = 0`),
all JVP credits vanish and all practical clipped token weights equal `1`. -/
theorem practicalCredit_adamwCreditDirection_eq_zero_of_unavailable
    {ι S V κ : Type*} [Fintype ι] [Fintype κ]
    (cfg : AdamParams) {k : ℕ} (mPrev : ι → ℝ) {stActor : AdamState ι}
    (hu : adamwCreditDirection cfg k mPrev stActor = 0)
    (pStudent : EuclideanSpace ℝ ι → S → V → ℝ) (pTeacher : S → V → ℝ)
    (θbar : EuclideanSpace ℝ ι) (tokens : κ → S × V)
    {wMin wMax : ℝ} (hwMin : wMin ≤ 1) (hwMax : 1 ≤ wMax) (lam epsSigma : ℝ) :
    let uLp : EuclideanSpace ℝ ι := WithLp.toLp 2 (adamwCreditDirection cfg k mPrev stActor)
    let c : κ → ℝ := fun idx ↦
      practicalCredit pStudent pTeacher θbar uLp (tokens idx).1 (tokens idx).2
    (∀ idx, c idx = 0) ∧ rmsCreditScale c = 0 ∧
      ∀ idx : κ, practicalClippedWeight wMin wMax lam (rmsCreditScale c) epsSigma (c idx) = 1 := by
  have huLp : (WithLp.toLp 2 (adamwCreditDirection cfg k mPrev stActor) :
      EuclideanSpace ℝ ι) = 0 := by rw [hu, WithLp.toLp_zero]
  simpa [huLp] using
    practicalClippedWeight_eq_one_of_zero_direction pStudent pTeacher θbar tokens hwMin hwMax
      lam epsSigma

/-! ### Practical Dr. OPD solver step and iteration -/

section Algorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Per-prompt JVP token credit vector `ĉ_{bi,t}` across valid tokens `PromptTokenIndex group`. -/
def promptBatchCredits {K : ℕ} {S V : Type*}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (θbar rHat : E)
    (group : Fin K → List (S × V)) : PromptTokenIndex group → ℝ :=
  fun idx ↦ practicalCredit pStudent pTeacher θbar rHat
    ((group idx.1).get idx.2).1 ((group idx.1).get idx.2).2

/-- Unfolding lemma for `promptBatchCredits`. -/
theorem promptBatchCredits_def {K : ℕ} {S V : Type*}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ) (θbar rHat : E)
    (group : Fin K → List (S × V)) (idx : PromptTokenIndex group) :
    promptBatchCredits pStudent pTeacher θbar rHat group idx =
      practicalCredit pStudent pTeacher θbar rHat
        ((group idx.1).get idx.2).1 ((group idx.1).get idx.2).2 := by rfl

/-- Per-prompt RMS-normalized clipped token weights `ŵ_{bi,t}` across `PromptTokenIndex group`. -/
def promptBatchWeights {K : ℕ} {S V : Type*}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (wMin wMax lam epsSigma : ℝ) (θbar rHat : E)
    (group : Fin K → List (S × V)) : PromptTokenIndex group → ℝ :=
  let c := promptBatchCredits pStudent pTeacher θbar rHat group
  fun idx ↦ practicalClippedWeight wMin wMax lam (rmsCreditScale c) epsSigma (c idx)

/-- Unfolding lemma for `promptBatchWeights`. -/
theorem promptBatchWeights_def {K : ℕ} {S V : Type*}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (wMin wMax lam epsSigma : ℝ) (θbar rHat : E)
    (group : Fin K → List (S × V)) (idx : PromptTokenIndex group) :
    promptBatchWeights pStudent pTeacher wMin wMax lam epsSigma θbar rHat group idx =
      practicalClippedWeight wMin wMax lam
        (rmsCreditScale (promptBatchCredits pStudent pTeacher θbar rHat group)) epsSigma
        (promptBatchCredits pStudent pTeacher θbar rHat group idx) := by rfl

/-- When `rHat = 0` and `wMin ≤ 1 ≤ wMax`, every token in `group` receives unit weight `1`. -/
theorem promptBatchWeights_zero_direction {K : ℕ} {S V : Type*}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    {wMin wMax : ℝ} (hwMin : wMin ≤ 1) (hwMax : 1 ≤ wMax)
    (lam epsSigma : ℝ) (θbar : E) (group : Fin K → List (S × V)) :
    promptBatchWeights pStudent pTeacher wMin wMax lam epsSigma θbar 0 group = fun _ ↦ 1 := by
  ext idx
  rw [promptBatchWeights_def, promptBatchCredits_def, practicalCredit_zero_right,
    practicalClippedWeight_zero_credit hwMin hwMax]

/-- Empirical trajectory-averaged weighted OPD ascent direction
`(1 / (|B| * K)) • ∑_{b, i, t} ŵ_{bi,t} • g_{bi,t}`. -/
def empiricalWeightedGradient {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (rollouts : B → Fin K → List (S × V))
    (w : ∀ b : B, PromptTokenIndex (rollouts b) → ℝ) (θbar : E) : E :=
  if Fintype.card B * K = 0 then 0
  else (1 / ((Fintype.card B * K : ℕ) : ℝ)) •
    ∑ b : B, ∑ idx : PromptTokenIndex (rollouts b),
      let sv := (rollouts b idx.1).get idx.2
      w b idx • teacherCorrection pStudent pTeacher θbar sv.1 sv.2

/-- Unfolding lemma for `empiricalWeightedGradient`. -/
theorem empiricalWeightedGradient_def {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (rollouts : B → Fin K → List (S × V))
    (w : ∀ b : B, PromptTokenIndex (rollouts b) → ℝ) (θbar : E) :
    empiricalWeightedGradient pStudent pTeacher rollouts w θbar =
      if Fintype.card B * K = 0 then 0
      else (1 / ((Fintype.card B * K : ℕ) : ℝ)) •
        ∑ b : B, ∑ idx : PromptTokenIndex (rollouts b),
          w b idx • teacherCorrection pStudent pTeacher θbar
            ((rollouts b idx.1).get idx.2).1 ((rollouts b idx.1).get idx.2).2 := by rfl

/-- Token-mean actor ascent gradient at the reference policy where the PPO probability ratio
equals `1`: averages `ŵ_{bi,t} • g_{bi,t}` over the total
valid token count `∑_{b, i} T_{bi}`, returning `0` if no valid tokens exist. -/
def tokenMeanActorGradient {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (rollouts : B → Fin K → List (S × V))
    (w : ∀ b : B, PromptTokenIndex (rollouts b) → ℝ) (θbar : E) : E :=
  let nTot : ℕ := ∑ b : B, Fintype.card (PromptTokenIndex (rollouts b))
  if nTot = 0 then 0
  else (1 / (nTot : ℝ)) •
    ∑ b : B, ∑ idx : PromptTokenIndex (rollouts b),
      let sv := (rollouts b idx.1).get idx.2
      w b idx • teacherCorrection pStudent pTeacher θbar sv.1 sv.2

/-- Unfolding lemma for `tokenMeanActorGradient`. -/
theorem tokenMeanActorGradient_def {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (rollouts : B → Fin K → List (S × V))
    (w : ∀ b : B, PromptTokenIndex (rollouts b) → ℝ) (θbar : E) :
    tokenMeanActorGradient pStudent pTeacher rollouts w θbar =
      let nTot : ℕ := ∑ b : B, Fintype.card (PromptTokenIndex (rollouts b))
      if nTot = 0 then 0
      else (1 / (nTot : ℝ)) •
        ∑ b : B, ∑ idx : PromptTokenIndex (rollouts b),
          w b idx • teacherCorrection pStudent pTeacher θbar
            ((rollouts b idx.1).get idx.2).1 ((rollouts b idx.1).get idx.2).2 := by rfl

/-- Single empirical vanilla OPD update step (`w ≡ 1`) at step size `eta`. -/
def vanillaOpdRound {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (eta : ℝ) (θbar : E) : E :=
  θbar + eta • empiricalWeightedGradient pStudent pTeacher (sampler θbar) (fun _ _ ↦ 1) θbar

/-- Unfolding lemma for `vanillaOpdRound`. -/
theorem vanillaOpdRound_def {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (eta : ℝ) (θbar : E) :
    vanillaOpdRound pStudent pTeacher sampler eta θbar =
      θbar + eta •
        empiricalWeightedGradient pStudent pTeacher (sampler θbar) (fun _ _ ↦ 1) θbar := by rfl

/-- One training round of Dr. OPD: samples `K` responses per prompt at
`θbar`, evaluates outcome rewards and the length-normalized reward direction `r̂`, computes token
discrepancies `d_t` and JVP credits `ĉ_t`, forms per-prompt RMS-normalized clipped weights
`ŵ_t`, and updates `θbar + η • empiricalWeightedGradient`. -/
def drOpdRound {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (outcomeReward : B → List (S × V) → ℝ)
    (wMin wMax lam epsA epsSigma eta : ℝ) (θbar : E) : E :=
  let rollouts := sampler θbar
  let rewards : B → Fin K → ℝ := fun b i ↦ outcomeReward b (rollouts b i)
  let rHat := lengthNormalizedRewardDirection pStudent θbar epsA rewards rollouts
  let wHat : ∀ b : B, PromptTokenIndex (rollouts b) → ℝ :=
    fun b ↦ promptBatchWeights pStudent pTeacher wMin wMax lam epsSigma θbar rHat (rollouts b)
  θbar + eta • empiricalWeightedGradient pStudent pTeacher rollouts wHat θbar

/-- Unfolding lemma for `drOpdRound`. -/
theorem drOpdRound_def {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (outcomeReward : B → List (S × V) → ℝ)
    (wMin wMax lam epsA epsSigma eta : ℝ) (θbar : E) :
    drOpdRound pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta θbar =
      let rollouts := sampler θbar
      let rewards : B → Fin K → ℝ := fun b i ↦ outcomeReward b (rollouts b i)
      let rHat := lengthNormalizedRewardDirection pStudent θbar epsA rewards rollouts
      let wHat : ∀ b : B, PromptTokenIndex (rollouts b) → ℝ :=
        fun b ↦ promptBatchWeights pStudent pTeacher wMin wMax lam epsSigma θbar rHat (rollouts b)
      θbar + eta • empiricalWeightedGradient pStudent pTeacher rollouts wHat θbar := by rfl

/-- `n`-round iteration of the Dr. OPD solver via `Nat.iterate`. -/
def drOpdSolve {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (outcomeReward : B → List (S × V) → ℝ)
    (wMin wMax lam epsA epsSigma eta : ℝ) (n : ℕ) (θ₀ : E) : E :=
  Nat.iterate
    (drOpdRound pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta)
    n θ₀

/-- Unfolding lemma for `drOpdSolve`. -/
theorem drOpdSolve_def {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (outcomeReward : B → List (S × V) → ℝ)
    (wMin wMax lam epsA epsSigma eta : ℝ) (n : ℕ) (θ₀ : E) :
    drOpdSolve pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta n θ₀ =
      (drOpdRound pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta)^[n]
        θ₀ := by rfl

@[simp, grind =]
theorem drOpdSolve_zero {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (outcomeReward : B → List (S × V) → ℝ)
    (wMin wMax lam epsA epsSigma eta : ℝ) (θ₀ : E) :
    drOpdSolve pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta 0 θ₀ =
      θ₀ := by rfl

theorem drOpdSolve_succ {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (outcomeReward : B → List (S × V) → ℝ)
    (wMin wMax lam epsA epsSigma eta : ℝ) (n : ℕ) (θ₀ : E) :
    drOpdSolve pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta (n + 1)
        θ₀ =
      drOpdRound pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta
        (drOpdSolve pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta n
          θ₀) :=
  Function.iterate_succ_apply' _ n θ₀

/-- When all group outcome rewards agree at `θbar` (`A_{bi} = 0`) and `wMin ≤ 1 ≤ wMax`, every
token weight `ŵ_{bi,t}` equals `1` and one round of Dr. OPD coincides with vanilla OPD. -/
theorem drOpdRound_eq_vanilla_of_zero_advantage {B S V : Type*} [Fintype B] {K : ℕ}
    (pStudent : E → S → V → ℝ) (pTeacher : S → V → ℝ)
    (sampler : E → B → Fin K → List (S × V)) (outcomeReward : B → List (S × V) → ℝ)
    {wMin wMax : ℝ} (hwMin : wMin ≤ 1) (hwMax : 1 ≤ wMax)
    (lam epsA epsSigma eta : ℝ) (θbar : E)
    (hconst : ∀ b i j, outcomeReward b (sampler θbar b i) = outcomeReward b (sampler θbar b j)) :
    let rollouts := sampler θbar
    let rewards : B → Fin K → ℝ := fun b i ↦ outcomeReward b (rollouts b i)
    let rHat := lengthNormalizedRewardDirection pStudent θbar epsA rewards rollouts
    (∀ b i, groupRelativeAdvantage epsA (rewards b) i = 0) ∧
      (∀ b idx, promptBatchWeights pStudent pTeacher wMin wMax lam epsSigma θbar rHat
        (rollouts b) idx = 1) ∧
      drOpdRound pStudent pTeacher sampler outcomeReward wMin wMax lam epsA epsSigma eta θbar =
        vanillaOpdRound pStudent pTeacher sampler eta θbar := by
  intro rollouts rewards rHat
  have hadv : ∀ b i, groupRelativeAdvantage epsA (rewards b) i = 0 :=
    fun b i ↦ groupRelativeAdvantage_eq_zero_of_const epsA (hconst b) i
  have hrHat : rHat = 0 :=
    lengthNormalizedRewardDirection_eq_zero_of_const pStudent θbar epsA rollouts hconst
  have hwHat : (fun b ↦ promptBatchWeights pStudent pTeacher wMin wMax lam epsSigma θbar rHat
      (rollouts b)) = fun _ _ ↦ 1 := by
    ext b idx
    rw [hrHat, promptBatchWeights_zero_direction pStudent pTeacher hwMin hwMax]
  refine ⟨hadv, fun b idx ↦ congrFun (congrFun hwHat b) idx, ?_⟩
  rw [drOpdRound_def, vanillaOpdRound_def]
  dsimp only
  change θbar + eta • empiricalWeightedGradient pStudent pTeacher rollouts
      (fun b ↦ promptBatchWeights pStudent pTeacher wMin wMax lam epsSigma θbar rHat (rollouts b))
      θbar =
    θbar + eta • empiricalWeightedGradient pStudent pTeacher rollouts (fun _ _ ↦ 1) θbar
  rw [hwHat]

end Algorithm

/-! ### Intended-domain non-vacuity and nontriviality witnesses -/

/-- Two-dimensional normalized softmax policy witness on `EuclideanSpace ℝ (Fin 2)` over a
two-token vocabulary `Fin 2`: verifies joint satisfiability of positive normalized student and
teacher distributions, `HasGradientAt` of the log-probability at `0`, and strictly positive JVP
token credit along `e₀ - e₁`. -/
theorem softmax2_jvp_credit_pos :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let pStudent : EuclideanSpace ℝ (Fin 2) → Unit → Fin 2 → ℝ := fun θ _ v ↦
      Real.exp ⟪EuclideanSpace.single v 1, θ⟫ /
        (Real.exp ⟪e0, θ⟫ + Real.exp ⟪e1, θ⟫)
    let pTeacher : Unit → Fin 2 → ℝ := fun _ ↦ ![3 / 4, 1 / 4]
    (∀ θ s v, 0 < pStudent θ s v) ∧
      (∀ θ s, ∑ v : Fin 2, pStudent θ s v = 1) ∧
      (∀ s, ∑ v : Fin 2, pTeacher s v = 1) ∧
      HasGradientAt (fun θ ↦ Real.log (pStudent θ () 0))
        (gradient (fun θ ↦ Real.log (pStudent θ () 0)) 0) 0 ∧
      0 < practicalCredit pStudent pTeacher 0 (e0 - e1) () 0 := by
  intro e0 e1 pStudent pTeacher
  have hden_pos : ∀ θ : EuclideanSpace ℝ (Fin 2),
      0 < Real.exp ⟪e0, θ⟫ + Real.exp ⟪e1, θ⟫ :=
    fun θ ↦ add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hp_pos : ∀ θ s v, 0 < pStudent θ s v :=
    fun θ _ _ ↦ div_pos (Real.exp_pos _) (hden_pos θ)
  have hp_sum : ∀ θ s, ∑ v : Fin 2, pStudent θ s v = 1 := fun θ _ ↦ by
    simp only [pStudent, Fin.sum_univ_two, e0, e1]
    rw [← add_div, div_self (hden_pos θ).ne']
  have hq_sum : ∀ s, ∑ v : Fin 2, pTeacher s v = 1 := fun _ ↦ by
    simp [pTeacher, Fin.sum_univ_two]; norm_num
  let u : EuclideanSpace ℝ (Fin 2) := e0 - e1
  let g0 : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • u
  have hlog_p : HasGradientAt (fun θ ↦ Real.log (pStudent θ () 0)) g0 0 := by
    have hfun : (fun θ ↦ Real.log (pStudent θ () 0)) =
        (fun x : ℝ ↦ x - Real.log (Real.exp x + 1)) ∘ (fun θ ↦ ⟪u, θ⟫) := by
      ext θ
      simp only [Function.comp_apply, pStudent, e0, u, inner_sub_left]
      have hratio : Real.exp ⟪e0, θ⟫ / (Real.exp ⟪e0, θ⟫ + Real.exp ⟪e1, θ⟫) =
          Real.exp (⟪e0, θ⟫ - ⟪e1, θ⟫) / (Real.exp (⟪e0, θ⟫ - ⟪e1, θ⟫) + 1) := by
        have he1 : Real.exp ⟪e1, θ⟫ ≠ 0 := (Real.exp_pos _).ne'
        calc Real.exp ⟪e0, θ⟫ / (Real.exp ⟪e0, θ⟫ + Real.exp ⟪e1, θ⟫)
            = (Real.exp (⟪e0, θ⟫ - ⟪e1, θ⟫) * Real.exp ⟪e1, θ⟫) /
                ((Real.exp (⟪e0, θ⟫ - ⟪e1, θ⟫) + 1) * Real.exp ⟪e1, θ⟫) := by
              rw [add_mul, one_mul, ← Real.exp_add, sub_add_cancel]
          _ = Real.exp (⟪e0, θ⟫ - ⟪e1, θ⟫) / (Real.exp (⟪e0, θ⟫ - ⟪e1, θ⟫) + 1) :=
              mul_div_mul_right _ _ he1
      rw [hratio, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have hφ0 : HasDerivAt (fun x : ℝ ↦ x - Real.log (Real.exp x + 1)) (1 / 2) 0 := by
      have hexp1 : HasDerivAt (fun x : ℝ ↦ Real.exp x + 1) (Real.exp 0) 0 :=
        (Real.hasDerivAt_exp 0).add_const 1
      have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.exp x + 1))
          (Real.exp 0 / (Real.exp 0 + 1)) 0 :=
        hexp1.log (by positivity)
      convert (hasDerivAt_id' (0 : ℝ)).sub hlog1 using 1
      rw [Real.exp_zero]; norm_num
    have hφ : HasDerivAt (fun x : ℝ ↦ x - Real.log (Real.exp x + 1)) (1 / 2)
        ⟪u, (0 : EuclideanSpace ℝ (Fin 2))⟫ := by
      rwa [inner_zero_right]
    have hlin : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, θ⟫) (innerSL ℝ u) 0 :=
      (innerSL ℝ u).hasFDerivAt
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    refine (hφ.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) hlin).congr_fderiv ?_
    rw [← map_smul]; rfl
  have hgrad_eq : gradient (fun θ ↦ Real.log (pStudent θ () 0)) 0 = g0 := hlog_p.gradient
  have hgrad : HasGradientAt (fun θ ↦ Real.log (pStudent θ () 0))
      (gradient (fun θ ↦ Real.log (pStudent θ () 0)) 0) 0 := by
    rwa [hgrad_eq]
  have hcred : 0 < practicalCredit pStudent pTeacher 0 (e0 - e1) () 0 := by
    rw [practicalCredit_eq_tokenDiscrepancy_mul_inner, hgrad_eq, tokenDiscrepancy_def]
    have hp0 : pStudent 0 () 0 = 1 / 2 := by
      simp [pStudent, inner_zero_right]; norm_num
    have hq0 : pTeacher () 0 = 3 / 4 := rfl
    rw [hp0, hq0, show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num]
    have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hinner : ⟪g0, e0 - e1⟫ = 1 := by
      simp [g0, u, e0, e1, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      norm_num
    rw [hinner, mul_one]
    exact hlog_pos
  exact ⟨hp_pos, hp_sum, hq_sum, hgrad, hcred⟩

/-- Concrete nontriviality check for GRPO advantages, AdamW-scaled credit direction, RMS scale,
and `[0.001, 3]`-clipped weights (`λ = 0.4`) on `Fin 2`. -/
theorem practicalAlgorithm_nontrivial_witness :
    let stActor := adamStep adamDefaultParams (AdamState.init (0 : Fin 2 → ℝ)) ![1, -2]
    groupRelativeAdvantage (1 / 10) ![0, 1] 0 < 0 ∧
      0 < groupRelativeAdvantage (1 / 10) ![0, 1] 1 ∧
      0 < adamwCreditDirection adamDefaultParams 2 ![1, -2] stActor 0 ∧
      adamwCreditDirection adamDefaultParams 2 ![1, -2] stActor 1 < 0 ∧
      rmsCreditScale (![1, -1] : Fin 2 → ℝ) = 1 ∧
      practicalClippedWeight (1 / 1000) 3 (2 / 5) 1 (1 / 100) 1 = 7 / 5 ∧
      practicalClippedWeight (1 / 1000) 3 (2 / 5) 1 (1 / 100) (-1) = 3 / 5 := by
  intro stActor
  have hmean : groupMeanReward (![0, 1] : Fin 2 → ℝ) = 1 / 2 := by
    rw [groupMeanReward_def]; simp [Fin.sum_univ_two]
  have hdenA : 0 < groupStdReward (![0, 1] : Fin 2 → ℝ) + 1 / 10 :=
    groupStdReward_add_eps_pos (by norm_num) _
  have hadv0 : groupRelativeAdvantage (1 / 10) ![0, 1] 0 < 0 := by
    rw [groupRelativeAdvantage_def, hmean]
    exact div_neg_of_neg_of_pos (by norm_num) hdenA
  have hadv1 : 0 < groupRelativeAdvantage (1 / 10) ![0, 1] 1 := by
    rw [groupRelativeAdvantage_def, hmean]
    exact div_pos (by norm_num) hdenA
  have hdenAdam0 : 0 < Real.sqrt (adamSecondMomentHat adamDefaultParams stActor 0) +
      adamDefaultParams.eps :=
    adamwCreditDirection_denom_pos adamDefaultParams stActor 0 (by simp)
  have hdenAdam1 : 0 < Real.sqrt (adamSecondMomentHat adamDefaultParams stActor 1) +
      adamDefaultParams.eps :=
    adamwCreditDirection_denom_pos adamDefaultParams stActor 1 (by simp)
  have hu0 : 0 < adamwCreditDirection adamDefaultParams 2 ![1, -2] stActor 0 := by
    rw [adamwCreditDirection_of_available adamDefaultParams (by omega) ![1, -2]
      (by simp [stActor]) 0]
    refine div_pos ?_ hdenAdam0
    rw [adamFirstMomentHat_def]; simp; norm_num
  have hu1 : adamwCreditDirection adamDefaultParams 2 ![1, -2] stActor 1 < 0 := by
    rw [adamwCreditDirection_of_available adamDefaultParams (by omega) ![1, -2]
      (by simp [stActor]) 1]
    refine div_neg_of_neg_of_pos ?_ hdenAdam1
    rw [adamFirstMomentHat_def]; simp; norm_num
  have hrms : rmsCreditScale (![1, -1] : Fin 2 → ℝ) = 1 := by
    rw [rmsCreditScale_def]; simp [Fin.sum_univ_two]; norm_num
  have hw0 : practicalClippedWeight (1 / 1000) 3 (2 / 5) 1 (1 / 100) 1 = 7 / 5 := by
    rw [practicalClippedWeight_def]; norm_num
  have hw1 : practicalClippedWeight (1 / 1000) 3 (2 / 5) 1 (1 / 100) (-1) = 3 / 5 := by
    rw [practicalClippedWeight_def]; norm_num
  exact ⟨hadv0, hadv1, hu0, hu1, hrms, hw0, hw1⟩

end Papers.arxiv_2609_38025

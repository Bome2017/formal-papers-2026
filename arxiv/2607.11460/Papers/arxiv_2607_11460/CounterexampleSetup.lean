module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2607_11460.Defs
public import Papers.arxiv_2607_11460.ObjectiveProperties
public import Papers.arxiv_2607_11460.MomentumSFW

import all Papers.arxiv_2607_11460.Defs
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexample Problem Instance and Non-Vacuity of SFW Hypotheses

Concrete non-degenerate `1`-dimensional problem instance (`X = [-1, 1]`, `Xi = closedBall 0 1`,
`N = 2`, `b = 2`, `S = 1`, `f(x, ζ) = x² / 2 - 40 exp(-‖ζ‖²)`, `c(ξ, ζ) = ‖ξ - ζ‖²`,
`ε = σ = 1`, `ϱ = 3/2`) and proof of `momentum_sfw_hypotheses_nonvacuous`, showing all standing
and local hypotheses of `thm: convergence of SFW` (`wdro.tex:697-730`) from Villuendas,
Besançon, and Malick (`arXiv:2607.11460v2`) are jointly satisfied under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.ceX`, `ceXi`, `ceXiHat`, `ceCost`, `ceLoss`, `ceProb`: non-degenerate
  problem parameters and process probability space (`N = 2`, `b = 2`, `S = 1`).
* `Papers.arxiv_2607_11460.ceXSeq`, `ceLamSeq`, `ceMXSeq`, `ceMLamSeq`, `ceVSeq`: explicit
  Algorithm 2 trajectory.
* `Papers.arxiv_2607_11460.momentum_sfw_hypotheses_nonvacuous`: joint non-vacuity of all
  hypotheses of `thm: convergence of SFW`.

## Source correspondence

* `wdro.tex:603-619` (`alg: Momentum stochastic FW`) and `wdro.tex:697-730`
  (`thm: convergence of SFW`): `ceTraj_valid`, `momentum_sfw_hypotheses_nonvacuous`.

## Formalization notes

* Counterexample setup: establishes joint non-vacuity on an instance with `N = 2 ≥ 2` and
  non-singleton `X = [-1, 1]`, whose convergence claim is disproved in
  `ConvergenceCounterexample.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_11460

/-! ### 1. Non-degenerate instance, Algorithm 2 trajectory, and standing-hypothesis verification -/

section Setup

/-- Sample space element for the `d = 1`, `N = 2`, `S = 1` counterexample. -/
abbrev CeSample : Type := Finset (Fin 2) × (Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))

/-- Process sample path space for the counterexample. -/
abbrev CeOmega : Type := ℕ → CeSample

/-- Counterexample compact convex decision set `X = [-1, 1] ⊂ ℝ`. -/
def ceX : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `ceX`. -/
theorem ceX_def : ceX = Set.Icc (-1 : ℝ) 1 := by rfl

/-- Counterexample compact scenario set `Xi = closedBall 0 1 ⊂ ℝ^1`. -/
def ceXi : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1

/-- Definitional unfolding of `ceXi`. -/
theorem ceXi_def : ceXi = Metric.closedBall 0 1 := by rfl

/-- Counterexample empirical centers `ξHat_0 = ξHat_1 = 0`. -/
def ceXiHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0

/-- Definitional unfolding of `ceXiHat`. -/
@[simp]
theorem ceXiHat_apply (k : Fin 2) : ceXiHat k = 0 := by rfl

/-- Counterexample squared Euclidean ground cost `c(ξ, ζ) = ‖ξ - ζ‖²`. -/
def ceCost (ξ ζ : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖ξ - ζ‖ ^ 2

/-- Definitional unfolding of `ceCost`. -/
@[simp]
theorem ceCost_apply (ξ ζ : EuclideanSpace ℝ (Fin 1)) : ceCost ξ ζ = ‖ξ - ζ‖ ^ 2 := by rfl

/-- Counterexample smooth convex loss `f(x, ζ) = (1/2) x² - 40 * exp(-‖ζ‖²)`. -/
def ceLoss (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2 - 40 * Real.exp (-‖ζ‖ ^ 2)

/-- Definitional unfolding of `ceLoss`. -/
@[simp]
theorem ceLoss_apply (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)) :
    ceLoss x ζ = (1 / 2 : ℝ) * x ^ 2 - 40 * Real.exp (-‖ζ‖ ^ 2) := by rfl

/-- Process probability measure on `CeOmega` with `N = 2`, `b = 2`, `S = 1`. -/
def ceProb : Measure CeOmega := sfwProcessMeasure (d := 1) (N := 2) 2 1 ceXiHat 1

/-- Definitional unfolding of `ceProb`. -/
theorem ceProb_def : ceProb = sfwProcessMeasure (d := 1) (N := 2) 2 1 ceXiHat 1 := by rfl

/-- `ceProb` is a probability measure. -/
theorem isProbabilityMeasure_ceProb : IsProbabilityMeasure ceProb :=
  isProbabilityMeasure_sfwProcessMeasure (d := 1) (N := 2) (b := 2) (S := 1) le_rfl ceXiHat 1

/-- Convex hull of `ceX` equals `[-1, 1]`. -/
theorem convexHull_ceX : convexHull ℝ ceX = Set.Icc (-1 : ℝ) 1 := by
  rw [ceX_def]
  exact (convex_Icc (-1 : ℝ) 1).convexHull_eq

/-- Primal derivative of `ceLoss · ζ` equals `x` everywhere. -/
private lemma ceLoss_hasDerivAt (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun y : ℝ ↦ ceLoss y ζ) x x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
    convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1
    ring
  simpa only [ceLoss_apply] using h1.sub_const (40 * Real.exp (-‖ζ‖ ^ 2))

/-- Primal `fderiv` of `ceLoss · ζ` equals `x • id`. -/
private lemma ceLoss_fderiv (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : ℝ ↦ ceLoss y ζ) x = x • ContinuousLinearMap.id ℝ ℝ := by
  have hfd : HasFDerivAt (fun y : ℝ ↦ ceLoss y ζ) (x • ContinuousLinearMap.id ℝ ℝ) x := by
    refine (ceLoss_hasDerivAt x ζ).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  exact hfd.fderiv

/-- Primal gradient of `ceLoss · ζ` equals `x`. -/
theorem ceLoss_gradient (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : ℝ ↦ ceLoss y ζ) x = x := by
  have hg : HasGradientAt (fun y : ℝ ↦ ceLoss y ζ) x x := by
    refine (ceLoss_hasDerivAt x ζ).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  exact hg.gradient

/-- At `x = 0`, the mini-batch `x`-gradient estimator vanishes identically. -/
theorem ceMcGradX_zero (lam : ℝ) (J : Finset (Fin 2))
    (ζ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    mcMiniBatchGradX ceLoss ceCost ceXiHat 1 0 lam J ζ = 0 := by
  rw [mcMiniBatchGradX_def]
  have hloc : ∀ k, mcLocalGradX ceLoss ceCost 1 0 lam (ceXiHat k) (ζ k) = 0 :=
    fun k ↦ by
      rw [mcLocalGradX_def]
      simp only [ceLoss_gradient, smul_zero, Finset.sum_const_zero]
  simp only [ceXiHat_apply] at hloc
  simp [hloc]

/-- Closed form for `mcMiniBatchGradLam` on the counterexample instance (`S = 1`). -/
theorem ceMcGradLam_eq (x lam : ℝ) (J : Finset (Fin 2))
    (ζ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    mcMiniBatchGradLam ceLoss ceCost ceXiHat 1 (3 / 2) x lam J ζ =
      (3 / 2 : ℝ) - (J.card : ℝ)⁻¹ * ∑ k ∈ J, ‖ζ k 0‖ ^ 2 := by
  rw [mcMiniBatchGradLam_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mcLocalCostAvg_def]
  simp only [Fin.sum_univ_one]
  rw [inv_mul_cancel_left₀ (mcWeight_pos ceLoss ceCost 1 x lam (ceXiHat k) (ζ k 0)).ne']
  simp

/-- Simplified full-batch (`J = Finset.univ`) formula for `mcMiniBatchGradLam`. -/
theorem ceMcGradLam_univ (x lam : ℝ)
    (ζ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    mcMiniBatchGradLam ceLoss ceCost ceXiHat 1 (3 / 2) x lam Finset.univ ζ =
      (3 / 2 : ℝ) - (1 / 2 : ℝ) * (‖ζ 0 0‖ ^ 2 + ‖ζ 1 0‖ ^ 2) := by
  rw [ceMcGradLam_eq]
  simp [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, one_div]

/-- Counterexample primal iterate sequence (`x_t ≡ 0`). -/
def ceXSeq (_t : ℕ) (_ω : CeOmega) : ℝ := 0

/-- Counterexample primal momentum gradient sequence (`m_{x,t} ≡ 0`). -/
def ceMXSeq (_t : ℕ) (_ω : CeOmega) : ℝ := 0

/-- Counterexample dual momentum gradient sequence `m_{λ,t}` at `x = 0, λ = 0`. -/
def ceMLamSeq : ℕ → CeOmega → ℝ
  | 0, ω => mcMiniBatchGradLam ceLoss ceCost ceXiHat 1 (3 / 2) 0 0 (ω 0).1 (ω 0).2
  | t + 1, ω =>
    sfwBeta (t + 1) *
        mcMiniBatchGradLam ceLoss ceCost ceXiHat 1 (3 / 2) 0 0 (ω (t + 1)).1 (ω (t + 1)).2 +
      (1 - sfwBeta (t + 1)) * ceMLamSeq t ω

/-- Counterexample Frank-Wolfe LMO selection `v_t(ω)`. -/
def ceVSeq (t : ℕ) (ω : CeOmega) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (0, if 0 < ceMLamSeq t ω then (0 : ℝ) else 160)

/-- Counterexample dual iterate sequence `λ_t(ω)`. -/
def ceLamSeq : ℕ → CeOmega → ℝ
  | 0, _ => 0
  | t + 1, ω => (1 - sfwAlpha t) * ceLamSeq t ω + sfwAlpha t * (WithLp.ofLp (ceVSeq t ω)).2

/-- Definitional unfolding of `ceXSeq`. -/
@[simp]
theorem ceXSeq_apply (t : ℕ) (ω : CeOmega) : ceXSeq t ω = 0 := by rfl

/-- Definitional unfolding of `ceMXSeq`. -/
@[simp]
theorem ceMXSeq_apply (t : ℕ) (ω : CeOmega) : ceMXSeq t ω = 0 := by rfl

/-- Definitional unfolding of `ceMLamSeq` at `0`. -/
@[simp]
theorem ceMLamSeq_zero (ω : CeOmega) :
    ceMLamSeq 0 ω = mcMiniBatchGradLam ceLoss ceCost ceXiHat 1 (3 / 2) 0 0 (ω 0).1 (ω 0).2 := by
  rfl

/-- Definitional unfolding of `ceMLamSeq` at `t + 1`. -/
@[simp]
theorem ceMLamSeq_succ (t : ℕ) (ω : CeOmega) :
    ceMLamSeq (t + 1) ω =
      sfwBeta (t + 1) *
          mcMiniBatchGradLam ceLoss ceCost ceXiHat 1 (3 / 2) 0 0 (ω (t + 1)).1 (ω (t + 1)).2 +
        (1 - sfwBeta (t + 1)) * ceMLamSeq t ω := by
  rfl

/-- Definitional unfolding of `ceVSeq`. -/
@[simp]
theorem ceVSeq_apply (t : ℕ) (ω : CeOmega) :
    ceVSeq t ω = WithLp.toLp 2 (0, if 0 < ceMLamSeq t ω then (0 : ℝ) else 160) := by
  rfl

/-- Definitional unfolding of `ceLamSeq` at `0`. -/
@[simp]
theorem ceLamSeq_zero (ω : CeOmega) : ceLamSeq 0 ω = 0 := by rfl

/-- Definitional unfolding of `ceLamSeq` at `t + 1`. -/
@[simp]
theorem ceLamSeq_succ (t : ℕ) (ω : CeOmega) :
    ceLamSeq (t + 1) ω =
      (1 - sfwAlpha t) * ceLamSeq t ω + sfwAlpha t * (WithLp.ofLp (ceVSeq t ω)).2 := by
  rfl

/-- Measurability of one-step `mcMiniBatchGradLam` at `(0, 0)`. -/
private lemma measurable_ceMcGradLam :
    Measurable (fun p : CeSample ↦
      mcMiniBatchGradLam ceLoss ceCost ceXiHat 1 (3 / 2) 0 0 p.1 p.2) := by
  have heq : (fun p : CeSample ↦
      mcMiniBatchGradLam ceLoss ceCost ceXiHat 1 (3 / 2) 0 0 p.1 p.2) =
      fun p ↦ (3 / 2 : ℝ) - (p.1.card : ℝ)⁻¹ *
        ∑ k : Fin 2, if k ∈ p.1 then ‖p.2 k 0‖ ^ 2 else 0 := by
    ext p
    rw [ceMcGradLam_eq]
    congr 2
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [heq]
  have h1 : Measurable (fun p : CeSample ↦ (p.1.card : ℝ)⁻¹) :=
    (measurable_of_countable (fun J : Finset (Fin 2) ↦ (J.card : ℝ)⁻¹)).comp measurable_fst
  have h2 : Measurable (fun p : CeSample ↦
      ∑ k : Fin 2, if k ∈ p.1 then ‖p.2 k 0‖ ^ 2 else 0) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hpred : MeasurableSet {p : CeSample | k ∈ p.1} :=
      (MeasurableSet.of_discrete (s := {J : Finset (Fin 2) | k ∈ J})).preimage measurable_fst
    refine Measurable.ite hpred ?_ measurable_const
    have hev : Measurable (fun p : CeSample ↦ p.2 k 0) :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply k).comp measurable_snd)
    exact (continuous_norm.pow 2).measurable.comp hev
  exact measurable_const.sub (h1.mul h2)

/-- Measurability of `ceMLamSeq t` for every `t : ℕ`. -/
theorem measurable_ceMLamSeq (t : ℕ) : Measurable (ceMLamSeq t) := by
  induction t with
  | zero => exact measurable_ceMcGradLam.comp (measurable_pi_apply 0)
  | succ t ih =>
    exact ((measurable_const.mul (measurable_ceMcGradLam.comp (measurable_pi_apply (t + 1)))).add
      (measurable_const.mul ih))

private lemma measurable_ceVSeq (t : ℕ) : Measurable (fun ω ↦ WithLp.ofLp (ceVSeq t ω)) := by
  refine measurable_const.prodMk ?_
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_ceMLamSeq t))
    measurable_const measurable_const

private lemma measurable_ceLamSeq (t : ℕ) : Measurable (ceLamSeq t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    exact (measurable_const.mul ih).add (measurable_const.mul
      (measurable_snd.comp (measurable_ceVSeq t)))

private lemma ceVSeq_lmo (t : ℕ) (ω : CeOmega) :
    Optimization.IsLinearMinOracle (sfwFeasibleSet ceX 160)
      (WithLp.toLp 2 (ceMXSeq t ω, ceMLamSeq t ω)) (ceVSeq t ω) := by
  rw [Optimization.isLinearMinOracle_iff]
  refine ⟨mem_sfwFeasibleSet_iff.mpr ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
  · rw [convexHull_ceX]
    exact ⟨by norm_num, by norm_num⟩
  · dsimp [ceVSeq]
    split_ifs <;> simp
  · obtain ⟨_, hzl⟩ := mem_sfwFeasibleSet_iff.mp hz
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, ceVSeq_apply, ceMXSeq_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    simp only [RCLike.inner_apply, conj_trivial, mul_zero, zero_add]
    split_ifs with hm
    · rw [zero_mul]
      exact mul_nonneg hzl.1 hm.le
    · have hm' : ceMLamSeq t ω ≤ 0 := le_of_not_gt hm
      exact mul_le_mul_of_nonpos_right hzl.2 hm'

/-- Verification that `(ceXSeq, ceLamSeq, ceMXSeq, ceMLamSeq, ceVSeq)` is a valid
`alg: Momentum stochastic FW` trajectory. -/
theorem ceTraj_valid :
    IsMomentumSFWTrajectory ceX ceLoss ceCost ceXiHat 1 (3 / 2) 160 0 0 sfwAlpha sfwBeta
      ceXSeq ceLamSeq ceMXSeq ceMLamSeq ceVSeq where
  init_x _ := rfl
  init_lam _ := rfl
  init_mX ω := (ceMcGradX_zero 0 (ω 0).1 (ω 0).2).symm
  init_mLam _ := rfl
  lmo := ceVSeq_lmo
  step_x _ _ := by simp [ceXSeq, ceVSeq]
  step_lam _ _ := rfl
  step_mX t ω := by
    simp only [ceMXSeq_apply, ceXSeq_apply, ceLamSeq_succ]
    rw [ceMcGradX_zero]
    simp
  step_mLam t ω := by
    simp only [ceMLamSeq_succ, ceXSeq_apply, ceLamSeq_succ]
    congr 1
    congr 1
    rw [ceMcGradLam_eq, ceMcGradLam_eq]
  measurable_x _ := measurable_const
  measurable_lam := measurable_ceLamSeq
  measurable_v := measurable_ceVSeq

private lemma ce_assump1 : IsSmoothConvexObjective ceX ceXi ceLoss := by
  refine ⟨Set.univ, isOpen_univ, convex_univ, Set.subset_univ _, fun ζ _ ↦ ?_, fun ζ _ ↦ ?_,
    fun x _ ↦ ?_⟩
  · exact (((contDiff_id.pow 2).const_smul (1 / 2 : ℝ)).sub contDiff_const).contDiffOn
  · exact (((Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (convexOn_const _ convex_univ))
  · have hg : (fun ξ ↦ gradient (fun y ↦ ceLoss y ξ) x) = fun _ ↦ x :=
      funext fun ξ ↦ ceLoss_gradient x ξ
    rw [hg]
    exact continuousOn_const

private lemma ce_assump2 : IsCompactScenarioDecision ceX ceXi :=
  ⟨isCompact_closedBall 0 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩

private lemma ce_assump3 : HasQuadraticCostBounds ceXi ceCost 1 1 :=
  ⟨one_pos, one_pos, fun _ _ _ _ ↦ sq_nonneg _, fun _ _ _ _ ↦ by dsimp [ceCost]; rw [one_mul],
    fun _ _ _ _ ↦ by dsimp [ceCost]; rw [one_mul], fun _ _ ↦ by dsimp [ceCost]; simp⟩

/-- Verification of ambient Gaussian regularity and boundedness on `U = (-2, 2)`. -/
theorem ce_ambient : HasAmbientGaussianBounds ceX ceLoss ceCost 40 2 1 1 := by
  have hg0 : ∀ x ζ, gradient (fun y ↦ ceLoss y ζ) x = x := ceLoss_gradient
  have hh0 : ∀ x ζ,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ceLoss z ζ) y) x =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ) := fun x ζ ↦ by
    have heq : (fun y : ℝ ↦ fderiv ℝ (fun z ↦ ceLoss z ζ) y) =
        fun y ↦ y • ContinuousLinearMap.id ℝ ℝ := funext fun y ↦ ceLoss_fderiv y ζ
    rw [heq]
    exact ((hasFDerivAt_id x).smul_const (ContinuousLinearMap.id ℝ ℝ)).fderiv
  have hU_sub : convexHull ℝ ceX ⊆ Set.Ioo (-2 : ℝ) 2 := by
    rw [convexHull_ceX]
    exact Set.Icc_subset_Ioo (by norm_num) (by norm_num)
  refine ⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo, convex_Ioo (-2) 2, hU_sub, fun ζ ↦ ?_, fun ζ ↦ ?_,
    fun _ ↦ by dsimp [ceLoss]; fun_prop, fun x ↦ by simp_rw [hg0 x]; exact continuous_const,
    fun x ↦ by simp_rw [hh0 x]; exact continuous_const, by norm_num, by norm_num, fun x hx ζ ↦ ?_,
    fun x hx ζ ↦ ?_, fun _ _ _ ↦ ⟨1, zero_le_one, fun x _ ζ ↦ ?_⟩,
    fun _ ↦ by dsimp [ceCost]; fun_prop, one_pos, one_pos,
    fun _ _ ↦ by dsimp [ceCost]; rw [one_mul], fun _ _ ↦ by dsimp [ceCost]; rw [one_mul]⟩
  · exact (((contDiff_id.pow 2).const_smul (1 / 2 : ℝ)).sub contDiff_const).contDiffOn
  · exact (((Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (convexOn_const _ convex_univ)).subset
      (Set.subset_univ _) (convex_Ioo (-2) 2)
  · dsimp [ceLoss]
    have hx4 : x ^ 2 < 4 := by
      have hpos : 0 < (2 - x) * (2 + x) := mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1])
      linarith
    have hx2 : (1 / 2 : ℝ) * x ^ 2 < 2 := by linarith
    have hexp_pos : 0 < 40 * Real.exp (-‖ζ‖ ^ 2) := by positivity
    have hexp_le : 40 * Real.exp (-‖ζ‖ ^ 2) ≤ 40 := by
      have : Real.exp (-‖ζ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      linarith
    rw [abs_le]
    constructor <;> linarith [sq_nonneg x]
  · rw [hg0 x ζ, Real.norm_eq_abs, abs_le]
    exact ⟨hx.1.le, hx.2.le⟩
  · rw [hh0 x ζ]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa [ContinuousLinearMap.smulRight_apply] using
      (norm_smul v (ContinuousLinearMap.id ℝ ℝ)).trans_le
        (mul_le_of_le_one_right (norm_nonneg v) ContinuousLinearMap.norm_id_le)

private lemma ce_unifLossNorm : unifLossNorm ceX ceXi ceLoss = 40 := by
  rw [unifLossNorm_def]
  have hle : ∀ x ∈ convexHull ℝ ceX, ∀ ξ ∈ ceXi, |ceLoss x ξ| ≤ 40 := by
    intro x hx ξ _
    rw [convexHull_ceX] at hx
    have hx2 : (1 / 2 : ℝ) * x ^ 2 ≤ 1 / 2 := by nlinarith [hx.1, hx.2]
    have hexp_pos : 0 < 40 * Real.exp (-‖ξ‖ ^ 2) := by positivity
    have hexp_le : 40 * Real.exp (-‖ξ‖ ^ 2) ≤ 40 := by
      have : Real.exp (-‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      linarith
    dsimp [ceLoss]
    rw [abs_le]
    constructor <;> linarith [sq_nonneg x]
  have hbdd : BddAbove {r : ℝ | ∃ x ∈ convexHull ℝ ceX, ∃ ξ ∈ ceXi, r = |ceLoss x ξ|} :=
    ⟨40, by rintro r ⟨x, hx, ξ, hξ, rfl⟩; exact hle x hx ξ hξ⟩
  have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
  have h0ξ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ceXi := Metric.mem_closedBall_self zero_le_one
  refine le_antisymm (csSup_le ⟨40, 0, h0x, 0, h0ξ, by simp [ceLoss]⟩ ?_)
    (le_csSup hbdd ⟨0, h0x, 0, h0ξ, by simp [ceLoss]⟩)
  rintro r ⟨x, hx, ξ, hξ, rfl⟩
  exact hle x hx ξ hξ

private lemma ce_maxCostOnXi : maxCostOnXi ceXi ceCost = 4 := by
  rw [maxCostOnXi_def]
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_eq_of_L2]
  have hmem1 : e1 ∈ ceXi := by
    dsimp [ceXi]; rw [Metric.mem_closedBall, dist_zero_right, he1]
  have hmem2 : -e1 ∈ ceXi := by
    dsimp [ceXi]; rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he1]
  have hc4 : ceCost e1 (-e1) = 4 := by
    dsimp [ceCost]
    rw [sub_neg_eq_add, ← two_smul ℝ e1, norm_smul, Real.norm_of_nonneg (by norm_num), he1]
    norm_num
  have hle_all : ∀ r ∈ {r : ℝ | ∃ ξ ∈ ceXi, ∃ ζ ∈ ceXi, r = ceCost ξ ζ}, r ≤ 4 := by
    rintro r ⟨ξ, hξ, ζ, hζ, rfl⟩
    dsimp [ceCost]
    have hξ1 : ‖ξ‖ ≤ 1 := by simpa [ceXi, dist_zero_right] using hξ
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [ceXi, dist_zero_right] using hζ
    have hle : ‖ξ - ζ‖ ≤ 2 := (norm_sub_le ξ ζ).trans (by linarith)
    nlinarith [norm_nonneg (ξ - ζ)]
  exact le_antisymm (csSup_le ⟨4, e1, hmem1, -e1, hmem2, hc4.symm⟩ hle_all)
    (le_csSup ⟨4, hle_all⟩ ⟨e1, hmem1, -e1, hmem2, hc4.symm⟩)

private lemma ce_lamMax_eq : lambdaMaxExplicit 40 (3 / 2) 1 1 1 = 160 := by
  rw [lambdaMaxExplicit_def]
  norm_num

/-- **Non-vacuity of standing and local hypotheses**: all hypotheses `MomentumSFWHypotheses` of
`thm: convergence of SFW` hold jointly on a non-degenerate `1`-dimensional problem instance
(`X = [-1, 1]`, `Xi = closedBall 0 1`, `N = 2`, `b = 2`, `S = 1`) with canonical
`alg: Momentum stochastic FW` trajectory. -/
theorem momentum_sfw_hypotheses_nonvacuous :
    ∃ (LF xStar lamStar : ℝ)
      (x : ℕ → CeOmega → ℝ) (lam : ℕ → CeOmega → ℝ)
      (mX : ℕ → CeOmega → ℝ) (mLam : ℕ → CeOmega → ℝ)
      (v : ℕ → CeOmega → WithLp 2 (ℝ × ℝ)),
      MomentumSFWHypotheses (d := 1) (N := 2) (b := 2) (S := 1)
        ceX ceXi ceXiHat ceLoss ceCost 1 1 (3 / 2) 40 2 1 1 4 160 0 0 LF xStar lamStar
        x lam mX mLam v := by
  obtain ⟨LF, hLF_pos, _, hLip⟩ := exists_lipschitzGrad_smoothedWDROObj (d := 1) (N := 2)
    ce_assump2 ce_ambient ceXiHat (ε := 1) (σ := 1) (ϱ := 3 / 2) (lamMax := 160)
    one_pos (by norm_num)
  obtain ⟨xStar, hxStar, lamStar, hlamStar, hmin⟩ :=
    exists_minimizer_smoothedWDROObj ce_assump2 ce_ambient ceXiHat (ε := 1) (σ := 1) (ϱ := 3 / 2)
      (lamMax := 160) one_pos (by norm_num)
  have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
  have hgb : ∀ x ∈ convexHull ℝ ceX, ∀ ζ ∈ ceXi, ‖gradient (fun y ↦ ceLoss y ζ) x‖ ≤ 2 := by
    intro x hx _ _
    rw [convexHull_ceX] at hx
    rw [ceLoss_gradient, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hLip' : LipschitzOnWith LF.toNNReal
      (gradient fun p : WithLp 2 (ℝ × ℝ) ↦
        smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2)
          (WithLp.ofLp p).1 (WithLp.ofLp p).2)
      (sfwFeasibleSet ceX 160) := by
    rw [sfwFeasibleSet_def]
    exact hLip
  refine ⟨LF, xStar, lamStar, ceXSeq, ceLamSeq, ceMXSeq, ceMLamSeq, ceVSeq,
    ⟨ce_assump1, ce_assump2, convex_Icc (-1 : ℝ) 1, ce_assump3, ce_ambient,
      fun _ ↦ Metric.mem_closedBall_self zero_le_one, le_rfl, by norm_num, le_rfl, le_rfl, one_pos,
      one_pos, by norm_num, by norm_num, ce_unifLossNorm.symm, by norm_num, hgb,
      ce_maxCostOnXi.symm, by norm_num, ce_lamMax_eq.symm, h0x, by norm_num, hLF_pos, hLip',
      ⟨hxStar, hlamStar⟩, hmin, ceTraj_valid⟩⟩

end Setup

end Papers.arxiv_2607_11460

end

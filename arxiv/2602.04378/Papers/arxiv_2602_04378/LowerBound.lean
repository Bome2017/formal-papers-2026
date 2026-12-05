module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v3), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2602_04378/README.md.
-/

public import PaperLib.Optimization.FrankWolfe.LineSearch
public import PaperLib.Optimization.FrankWolfe.StronglyConvexSet
public import Papers.arxiv_2602_04378.BackwardTrajectory
public import Papers.arxiv_2602_04378.ExactLineSearch
public import Papers.arxiv_2602_04378.ModelSetup
public import Papers.arxiv_2602_04378.TrajectoryBridge

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Tight `Ω(μ D² / t²)` Frank-Wolfe Lower Bounds on Smooth Strongly Convex Sets

We assemble the backward-forward trajectory construction
(`Papers.arxiv_2602_04378.BackwardTrajectory`), the Euclidean-ball projection dynamics
(`Papers.arxiv_2602_04378.ModelSetup`, `Papers.arxiv_2602_04378.ExactLineSearch`), the
phase-space trajectory bridge (`Papers.arxiv_2602_04378.TrajectoryBridge`), and the
supporting-ball curvature and homothety invariance theory
(`PaperLib.Optimization.FrankWolfe.StronglyConvexSet`,
`PaperLib.Optimization.FrankWolfe.LineSearch`) to prove the main lower-bound results for
Frank-Wolfe with short steps and exact line search:

- **Default Euclidean unit-ball lower bound and monotone contraction rates
  (`exists_start_unitBall_lower_bound`)**: for every `2 ≤ d`, unit boundary point `‖p‖ = 1` in
  `EuclideanSpace ℝ (Fin d)`, and horizon `T : ℕ`, there exists `x₀ ∈ Metric.closedBall 0 1` with
  `1 / 18 ≤ ‖x₀ - p‖ ≤ 1 / 10` such that along every exact line-search or `2`-short-step
  Frank-Wolfe trajectory starting at `x₀`, `r₀ / (1 + 8 / 3 r₀ t) ≤ r_t` for `t ≤ T`,
  `9 / 3844 / t² ≤ f(x_t) - f(p)` for `1 ≤ t ≤ T`, and `s_t < s_{t + 1}` for `t < T`.
- **Main lower bound on smooth and strongly convex sets (`frankWolfeLowerBoundConst`,
  `lower_bound_frankWolfe_stronglyConvexSet_explicit`,
  `exists_lower_bound_frankWolfe_stronglyConvexSet`,
  `exists_iter_lower_bound_frankWolfe_stronglyConvexSet`)**: for every `2 ≤ d`, `0 < μ`, and
  `0 < D`, scaling `Metric.closedBall 0 (D / 2)` and `x ↦ μ / 2 * ‖x - xStar‖²` yields a compact,
  `(D / 2)`-smooth, `(D / 2)`-strongly convex, and `(D / 2)`-ball-intersection set `X` (with
  supporting-ball center family `C_set ⊆ X`) of diameter `D` and a `μ`-strongly convex, `μ`-smooth
  objective on which short-step and exact line-search Frank-Wolfe satisfy
  `(9 / 30752) * (μ D² / t²) ≤ f(x_t) - f(x*)` for `1 ≤ t ≤ T` (equivalently
  `T ≥ √(9 / 30752) * √(μ D² / ε)` whenever `f(x_T) - f(x*) ≤ ε`).
- **Concrete two-dimensional and boundary witnesses (`witness_unitBall_fin2_horizon10`,
  `exists_mem_closedBall_forwardDomain_and_forwardMap_notMem`)**: explicit `d = 2`, `T = 10`
  realization on the unit disk certifying `x 0 ≠ x*` and strict primal gap at `t = 10`, together
  with the Euclidean-ball realization of the `(1, 0) ∈ forwardDomain` one-step termination boundary
  point.

## Main declarations

- **Unit-ball lower bound**: `Papers.arxiv_2602_04378.exists_start_unitBall_lower_bound`.
- **Main theorem on strongly convex sets**:
  `Papers.arxiv_2602_04378.frankWolfeLowerBoundConst`,
  `Papers.arxiv_2602_04378.frankWolfeLowerBoundConst_def`,
  `Papers.arxiv_2602_04378.frankWolfeLowerBoundConst_pos`,
  `Papers.arxiv_2602_04378.lower_bound_frankWolfe_stronglyConvexSet_explicit`,
  `Papers.arxiv_2602_04378.exists_lower_bound_frankWolfe_stronglyConvexSet`,
  `Papers.arxiv_2602_04378.exists_iter_lower_bound_frankWolfe_stronglyConvexSet`.
- **Two-dimensional and boundary witnesses**:
  `Papers.arxiv_2602_04378.witness_unitBall_fin2_horizon10`,
  `Papers.arxiv_2602_04378.exists_mem_closedBall_forwardDomain_and_forwardMap_notMem`.

## Source correspondence

Anchored to `main.tex` (Section 4) and
`appendix.tex` (Appendices B--C):
- `\label{thm:lower_bound_shortstepFW}` (default `B₁(0)` stage) and
  `\label{cor: monotone contraction rates}`:
  `Papers.arxiv_2602_04378.exists_start_unitBall_lower_bound`.
- `\label{thm:lower_bound_shortstepFW}`:
  `Papers.arxiv_2602_04378.frankWolfeLowerBoundConst`,
  `Papers.arxiv_2602_04378.lower_bound_frankWolfe_stronglyConvexSet_explicit`,
  `Papers.arxiv_2602_04378.exists_lower_bound_frankWolfe_stronglyConvexSet`,
  `Papers.arxiv_2602_04378.exists_iter_lower_bound_frankWolfe_stronglyConvexSet`,
  `Papers.arxiv_2602_04378.witness_unitBall_fin2_horizon10`.
- `\label{lem:F well defined}` (Euclidean-ball realization of the `s = 0` boundary):
  `Papers.arxiv_2602_04378.exists_mem_closedBall_forwardDomain_and_forwardMap_notMem`.

## Formalization notes

- Complements `Papers.arxiv_2602_04378.PhaseSpace` on `\label{lem:F well defined}`
  (`appendix.tex`, lines 164--204 of `arXiv:2602.04378v3`):
  `Papers.arxiv_2602_04378.exists_mem_closedBall_forwardDomain_and_forwardMap_notMem` realizes
  `(1, 0) ∈ forwardDomain` on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1`
  (`2 ≤ d`, `‖p‖ = 1`), witnessing on genuine Euclidean-ball carriers that `forwardMap` maps the
  one-step termination locus `s = 0` outside `forwardDomain`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04378

open Optimization
open Metric Set
open scoped InnerProductSpace

/-! ### Default Euclidean unit-ball lower bound and monotone contraction rates -/

section UnitBallLowerBound

/-- **Default Euclidean unit-ball lower bound and monotone contraction rates.**
For every dimension `2 ≤ d`, boundary point `p : EuclideanSpace ℝ (Fin d)` with `‖p‖ = 1`, and
horizon `T : ℕ`, there exists an initial point `x₀ ∈ Metric.closedBall 0 1` with
`1 / 18 ≤ ballResidual p x₀ ≤ 1 / 10` from which an exact line-search and `2`-short-step
Frank-Wolfe trajectory exists, and every exact line-search or `2`-short-step trajectory starting at
`x₀` satisfies:
- `ballResidual p x₀ / (1 + 8 / 3 * ballResidual p x₀ * t) ≤ ballResidual p (x t)` for `t ≤ T`;
- `(9 / 3844) / t² ≤ ballTargetObj p (x t) - ballTargetObj p p` for `1 ≤ t ≤ T`;
- `ballContraction p x t < ballContraction p x (t + 1)` for `t < T`. -/
theorem exists_start_unitBall_lower_bound {d : ℕ} (hd : 2 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ = 1) (T : ℕ) :
    let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
    ∃ x₀ ∈ B₁,
      (1 : ℝ) / 18 ≤ ballResidual p x₀ ∧
      ballResidual p x₀ ≤ 1 / 10 ∧
      (∃ x : ℕ → EuclideanSpace ℝ (Fin d),
        x 0 = x₀ ∧
        IsExactLineSearchFW B₁ (ballTargetObj p) (ballTargetGrad p) x ∧
        IsShortStepFW B₁ 2 (ballTargetGrad p) x) ∧
      ∀ x : ℕ → EuclideanSpace ℝ (Fin d),
        x 0 = x₀ →
        (IsExactLineSearchFW B₁ (ballTargetObj p) (ballTargetGrad p) x ∨
          IsShortStepFW B₁ 2 (ballTargetGrad p) x) →
        (∀ t ≤ T,
          ballResidual p x₀ / (1 + 8 / 3 * ballResidual p x₀ * (t : ℝ)) ≤
            ballResidual p (x t)) ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ T →
          (9 : ℝ) / 3844 / (t : ℝ) ^ 2 ≤ ballTargetObj p (x t) - ballTargetObj p p) ∧
        (∀ t < T, ballContraction p x t < ballContraction p x (t + 1)) := by
  intro B₁
  let p₀ := constructedStartState T
  have hp₀_mem : p₀ ∈ forwardDomain := constructedStartState_mem_forwardDomain T
  obtain ⟨x₀, hx₀_mem, hx₀_ne, hr₀_eq, hs₀_eq⟩ :=
    exists_mem_closedBall_reconstruct_of_mem_forwardDomain hd hp hp₀_mem
  have hr₀_lo : (1 : ℝ) / 18 ≤ ballResidual p x₀ := by
    rw [hr₀_eq]
    exact one_eighteenth_le_constructedStartState_fst T
  have hr₀_hi : ballResidual p x₀ ≤ 1 / 10 := by
    rw [hr₀_eq]
    exact constructedStartState_fst_le_tenth T
  refine ⟨x₀, hx₀_mem, hr₀_lo, hr₀_hi, ?_, ?_⟩
  · let xTraj : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (ballExactFWStep p)^[t] x₀
    have hx0 : xTraj 0 = x₀ := rfl
    have hstep : ∀ t : ℕ, xTraj (t + 1) = ballExactFWStep p (xTraj t) := fun t ↦
      Function.iterate_succ_apply' (ballExactFWStep p) t x₀
    have hexact : IsExactLineSearchFW B₁ (ballTargetObj p) (ballTargetGrad p) xTraj :=
      (isExactLineSearchFW_ball_iff hp (x := xTraj) hx₀_mem).2 hstep
    have hshort : IsShortStepFW B₁ 2 (ballTargetGrad p) xTraj :=
      (isShortStepFW_ball_iff hp (x := xTraj) hx₀_mem).2 hstep
    exact ⟨xTraj, hx0, hexact, hshort⟩
  · intro x hx0 hfw_or
    have hx_init_mem : x 0 ∈ B₁ := hx0 ▸ hx₀_mem
    have hexact : IsExactLineSearchFW B₁ (ballTargetObj p) (ballTargetGrad p) x := by
      rcases hfw_or with hex | hsh
      · exact hex
      · exact (isExactLineSearchFW_ball_iff hp hx_init_mem).2
          ((isShortStepFW_ball_iff hp hx_init_mem).1 hsh)
    have hstep0 : x 1 = ballExactFWStep p x₀ := by
      have hs := (isExactLineSearchFW_ball_iff hp (x := x) hx_init_mem).1 hexact 0
      simpa [hx0] using hs
    have hpair0 : (ballResidual p (x 0), ballContraction p x 0) = p₀ := by
      ext
      · rw [hx0, hr₀_eq]
      · rw [ballContraction_def, hx0, hstep0, ← ballOneStepContraction_def, hs₀_eq]
    have hs_pos : ∀ k < backwardStopHorizon T, 0 < (forwardMap^[k] p₀).2 := fun k hk ↦ by
      have h512 := five_twelfths_le_forwardMap_iterate_constructedStartState_snd T hk.le
      linarith
    have htrack : ∀ k ≤ backwardStopHorizon T,
        (ballResidual p (x k), ballContraction p x k) = forwardMap^[k] p₀ := fun k hk ↦
      ballResidual_ballContraction_eq_forwardMap_iterate hp hexact (hx0 ▸ hx₀_ne) hpair0 hs_pos hk
    refine ⟨?_, ?_, ?_⟩
    · intro t htT
      have ht_hat : t ≤ backwardStopHorizon T := htT.trans (le_backwardStopHorizon T)
      have hfst : ballResidual p (x t) = (forwardMap^[t] p₀).1 :=
        congrArg Prod.fst (htrack t ht_hat)
      rw [hfst, hr₀_eq]
      exact residual_lower_bound_constructedStartState T ht_hat
    · intro t ht1 htT
      have ht_hat : t ≤ backwardStopHorizon T := htT.trans (le_backwardStopHorizon T)
      have hfst : ballResidual p (x t) = (forwardMap^[t] p₀).1 :=
        congrArg Prod.fst (htrack t ht_hat)
      rw [ballTargetObj_self, sub_zero, ← ballResidual_sq, hfst]
      exact sq_residual_lower_bound_constructedStartState T ht1 htT
    · intro t htT
      have ht_lt_hat : t < backwardStopHorizon T := htT.trans_le (le_backwardStopHorizon T)
      have hsnd_t : ballContraction p x t = (forwardMap^[t] p₀).2 :=
        congrArg Prod.snd (htrack t ht_lt_hat.le)
      have hsnd_t1 : ballContraction p x (t + 1) = (forwardMap^[t + 1] p₀).2 :=
        congrArg Prod.snd (htrack (t + 1) ht_lt_hat)
      rw [hsnd_t, hsnd_t1]
      exact strict_mono_contraction_constructedStartState T ht_lt_hat

end UnitBallLowerBound

/-! ### Tight `Ω(μ D² / t²)` lower bound on smooth and strongly convex sets -/

section ScaledBallLowerBound

/-- Explicit universal lower-bound constant `C = 9 / 30752` (`= (1 / 8) * (9 / 3844)`) in the
generalized `μ`-strongly convex, diameter-`D` Frank-Wolfe lower bound. -/
def frankWolfeLowerBoundConst : ℝ := 9 / 30752

/-- Definitional unfolding of `frankWolfeLowerBoundConst`. -/
theorem frankWolfeLowerBoundConst_def : frankWolfeLowerBoundConst = 9 / 30752 := by
  unfold frankWolfeLowerBoundConst
  rfl

/-- Strict positivity of `frankWolfeLowerBoundConst`. -/
theorem frankWolfeLowerBoundConst_pos : 0 < frankWolfeLowerBoundConst := by
  rw [frankWolfeLowerBoundConst_def]
  norm_num

private lemma strongConvexOn_half_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) (q : E) :
    StrongConvexOn Set.univ μ (fun x : E ↦ μ / 2 * ‖x - q‖ ^ 2) := by
  have hbase := strongConvexOn_ballTargetObj q
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := hbase.2 hx hy ha hb hab
  simp only [ballTargetObj_def, smul_eq_mul] at hle ⊢
  have hmul := mul_le_mul_of_nonneg_left hle (half_pos hμ).le
  linarith

private lemma hasLipschitzGrad_half_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) (q : E) :
    TauCeti.HasLipschitzGrad μ (fun x : E ↦ μ / 2 * ‖x - q‖ ^ 2) (fun x : E ↦ μ • (x - q)) := by
  have hbase := hasLipschitzGrad_ballTargetObj q
  rw [TauCeti.hasLipschitzGrad_iff] at hbase ⊢
  refine ⟨hμ.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := (hbase.2.1 x).const_mul (μ / 2)
    have hfun : (fun y : E ↦ μ / 2 * ballTargetObj q y) = fun y : E ↦ μ / 2 * ‖y - q‖ ^ 2 := by
      simp only [ballTargetObj_def]
    rw [hfun] at hfd
    refine hfd.congr_fderiv ?_
    ext z
    simp only [smul_apply, innerSL_apply_apply, ballTargetGrad_def,
      real_inner_smul_left, smul_eq_mul]
    ring
  · have hdiff : μ • (x - q) - μ • (y - q) = μ • (x - y) := by module
    rw [hdiff, norm_smul, Real.norm_of_nonneg hμ.le]

/-- **Explicit-constant lower bound for Frank-Wolfe on smooth and strongly convex sets.**
For every dimension `2 ≤ d`, strong convexity parameter `0 < μ`, and diameter `0 < D`, there exist
a compact, smooth, strongly convex, and ball-intersection set `X ⊆ EuclideanSpace ℝ (Fin d)`
(with supporting-ball center family `C_set ⊆ X`) of diameter `D`, a `μ`-strongly convex and
`L`-smooth objective `(f, g)` (`0 < L`), and a minimizer `xStar ∈ X` such that for every horizon
`T : ℕ`, some `x₀ ∈ X` admits coincident short-step and exact line-search Frank-Wolfe
trajectories, and every short-step or exact line-search trajectory from `x₀` satisfies
`frankWolfeLowerBoundConst * (μ * D ^ 2 / t ^ 2) ≤ f (x t) - f xStar` for all `1 ≤ t ≤ T`. -/
theorem lower_bound_frankWolfe_stronglyConvexSet_explicit {d : ℕ} (hd : 2 ≤ d) {μ D : ℝ}
    (hμ : 0 < μ) (hD : 0 < D) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin d))) (α β L : ℝ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (xStar : EuclideanSpace ℝ (Fin d)),
      IsCompact X ∧
      IsSmoothConvexSet β X ∧
      IsStronglyConvexSet α X ∧
      IsBallIntersectionSet α X ∧
      (∃ C_set ⊆ X, C_set.Nonempty ∧ X = ⋂ c ∈ C_set, Metric.closedBall c α) ∧
      Metric.diam X = D ∧
      0 < L ∧
      StrongConvexOn Set.univ μ f ∧
      TauCeti.HasLipschitzGrad L f g ∧
      xStar ∈ X ∧
      IsMinOn f X xStar ∧
      ∀ T : ℕ, ∃ x₀ ∈ X,
        (∃ x : ℕ → EuclideanSpace ℝ (Fin d),
          x 0 = x₀ ∧ IsShortStepFW X L g x ∧ IsExactLineSearchFW X f g x) ∧
        ∀ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ →
          (IsShortStepFW X L g x ∨ IsExactLineSearchFW X f g x) →
          ∀ t : ℕ, 1 ≤ t → t ≤ T →
            frankWolfeLowerBoundConst * (μ * D ^ 2 / (t : ℝ) ^ 2) ≤ f (x t) - f xStar := by
  let R : ℝ := D / 2
  have hR : 0 < R := half_pos hD
  let i₀ : Fin d := ⟨0, by omega⟩
  let pUnit : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hpUnit : ‖pUnit‖ = 1 := by simp [pUnit]
  let xStar : EuclideanSpace ℝ (Fin d) := R • pUnit
  let X : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ μ / 2 * ‖z - xStar‖ ^ 2
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ μ • (z - xStar)
  have hnon : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, pUnit, fun h0 ↦ ?_⟩
    have hn : ‖(0 : EuclideanSpace ℝ (Fin d))‖ = ‖pUnit‖ := congrArg norm h0
    rw [norm_zero, hpUnit] at hn
    norm_num at hn
  have hdiam : Metric.diam X = D := by
    have hd_eq := diam_closedBall_of_nontrivial (c := (0 : EuclideanSpace ℝ (Fin d))) hR.le
    dsimp only [X, R] at hd_eq ⊢
    linarith
  have hxStar_mem : xStar ∈ X := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR.le, hpUnit, mul_one]
  have hxStar_min : IsMinOn f X xStar := by
    refine isMinOn_iff.2 fun z _ ↦ ?_
    dsimp only [f]
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  have hf_scale : ∀ z : EuclideanSpace ℝ (Fin d),
      f z = (μ * R ^ 2 / 2) * ballTargetObj pUnit (R⁻¹ • z) := fun z ↦ by
    have hsub : z - xStar = R • (R⁻¹ • z - pUnit) := by
      dsimp only [xStar]
      rw [smul_sub, smul_inv_smul₀ hR.ne']
    dsimp only [f]
    rw [ballTargetObj_def, hsub, norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
    ring
  have hg_scale : ∀ z : EuclideanSpace ℝ (Fin d),
      g z = (μ * R ^ 2 / 2) • (R⁻¹ • ballTargetGrad pUnit (R⁻¹ • z)) := fun z ↦ by
    dsimp only [g, xStar]
    rw [ballTargetGrad_def, smul_smul, smul_smul]
    have h1 : μ * R ^ 2 / 2 * R⁻¹ * 2 = μ * R := by
      field_simp [hR.ne']
    rw [h1, mul_smul, smul_sub R, smul_inv_smul₀ hR.ne']
  have hκ_pos : 0 < μ * R ^ 2 / 2 := by positivity
  have hexact_equiv : ∀ x : ℕ → EuclideanSpace ℝ (Fin d),
      IsExactLineSearchFW X f g x ↔
        IsExactLineSearchFW (Metric.closedBall 0 1) (ballTargetObj pUnit) (ballTargetGrad pUnit)
          (fun t ↦ R⁻¹ • x t) := fun x ↦ by
    have hf_eq : f = fun z ↦ (μ * R ^ 2 / 2) * ballTargetObj pUnit (R⁻¹ • z) := funext hf_scale
    have hg_eq : g = fun z ↦ (μ * R ^ 2 / 2) • (R⁻¹ • ballTargetGrad pUnit (R⁻¹ • z)) :=
      funext hg_scale
    rw [hf_eq, hg_eq, isExactLineSearchFW_const_mul_iff hκ_pos]
    exact isExactLineSearchFW_closedBall_homothety_iff hR
  refine ⟨X, R, R, μ, f, g, xStar,
    isCompact_closedBall 0 R,
    isSmoothConvexSet_closedBall hR,
    isStronglyConvexSet_closedBall hR,
    isBallIntersectionSet_closedBall hR,
    exists_centers_subset_closedBall 0 hR.le,
    hdiam, hμ,
    strongConvexOn_half_mul_norm_sub_sq hμ xStar,
    hasLipschitzGrad_half_mul_norm_sub_sq hμ xStar,
    hxStar_mem, hxStar_min, ?_⟩
  intro T
  obtain ⟨u₀, hu₀_mem, _, _, ⟨uTraj, hu0, hu_exact, _⟩, hu_lb⟩ :=
    exists_start_unitBall_lower_bound hd hpUnit T
  let x₀ : EuclideanSpace ℝ (Fin d) := R • u₀
  have hx₀_mem : x₀ ∈ X := by
    rw [mem_closedBall_zero_iff] at hu₀_mem ⊢
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith
  refine ⟨x₀, hx₀_mem, ?_, ?_⟩
  · let xTraj : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ R • uTraj t
    have hx0 : xTraj 0 = x₀ := by simp [xTraj, x₀, hu0]
    have hinv_traj : (fun t ↦ R⁻¹ • xTraj t) = uTraj :=
      funext fun t ↦ inv_smul_smul₀ hR.ne' (uTraj t)
    have hexact_x : IsExactLineSearchFW X f g xTraj := by
      rw [hexact_equiv, hinv_traj]
      exact hu_exact
    have hshort_x : IsShortStepFW X μ g xTraj := by
      have hf0 : f = fun z ↦ μ / 2 * ‖z - xStar‖ ^ 2 + 0 := funext fun z ↦ (add_zero _).symm
      rw [hf0] at hexact_x
      exact (isExactLineSearchFW_iff_isShortStepFW_isotropicQuad
        (convex_closedBall 0 R) hμ xStar 0 xTraj).1 hexact_x
    exact ⟨xTraj, hx0, hshort_x, hexact_x⟩
  · intro x hx0 hfw_or t ht1 htT
    have hexact_x : IsExactLineSearchFW X f g x := by
      rcases hfw_or with hsh | hex
      · have hf0 : f = fun z ↦ μ / 2 * ‖z - xStar‖ ^ 2 + 0 := funext fun z ↦ (add_zero _).symm
        rw [hf0]
        exact (isExactLineSearchFW_iff_isShortStepFW_isotropicQuad
          (convex_closedBall 0 R) hμ xStar 0 x).2 hsh
      · exact hex
    have hu_init : R⁻¹ • x 0 = u₀ := by
      rw [hx0]
      exact inv_smul_smul₀ hR.ne' u₀
    have hu_ex : IsExactLineSearchFW (Metric.closedBall 0 1) (ballTargetObj pUnit)
        (ballTargetGrad pUnit) (fun k ↦ R⁻¹ • x k) :=
      (hexact_equiv x).1 hexact_x
    have hgap_u := (hu_lb (fun k ↦ R⁻¹ • x k) hu_init (Or.inl hu_ex)).2.1 t ht1 htT
    have hfxStar : f xStar = 0 := by
      dsimp only [f]
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [ballTargetObj_self, sub_zero] at hgap_u
    rw [hfxStar, sub_zero, hf_scale (x t)]
    have hmul := mul_le_mul_of_nonneg_left hgap_u hκ_pos.le
    have hconst_eq :
        (μ * R ^ 2 / 2) * ((9 : ℝ) / 3844 / (t : ℝ) ^ 2) =
          frankWolfeLowerBoundConst * (μ * D ^ 2 / (t : ℝ) ^ 2) := by
      rw [frankWolfeLowerBoundConst_def]
      dsimp only [R]
      ring
    linarith

/-- **Tight `Ω(μ D² / t²)` lower bound for Frank-Wolfe with short steps or exact line search on
smooth and strongly convex sets.** -/
theorem exists_lower_bound_frankWolfe_stronglyConvexSet :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (μ D : ℝ), 0 < μ → 0 < D →
        ∃ (X : Set (EuclideanSpace ℝ (Fin d))) (α β L : ℝ)
          (f : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (xStar : EuclideanSpace ℝ (Fin d)),
          IsCompact X ∧
          IsSmoothConvexSet β X ∧
          IsStronglyConvexSet α X ∧
          IsBallIntersectionSet α X ∧
          (∃ C_set ⊆ X, C_set.Nonempty ∧ X = ⋂ c ∈ C_set, Metric.closedBall c α) ∧
          Metric.diam X = D ∧
          0 < L ∧
          StrongConvexOn Set.univ μ f ∧
          TauCeti.HasLipschitzGrad L f g ∧
          xStar ∈ X ∧
          IsMinOn f X xStar ∧
          ∀ T : ℕ, ∃ x₀ ∈ X,
            (∃ x : ℕ → EuclideanSpace ℝ (Fin d),
              x 0 = x₀ ∧ IsShortStepFW X L g x ∧ IsExactLineSearchFW X f g x) ∧
            ∀ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ →
              (IsShortStepFW X L g x ∨ IsExactLineSearchFW X f g x) →
              ∀ t : ℕ, 1 ≤ t → t ≤ T →
                C * (μ * D ^ 2 / (t : ℝ) ^ 2) ≤ f (x t) - f xStar :=
  ⟨frankWolfeLowerBoundConst, frankWolfeLowerBoundConst_pos,
    fun _ hd _ _ hμ hD ↦ lower_bound_frankWolfe_stronglyConvexSet_explicit hd hμ hD⟩

/-- **Equivalent `T = Ω(√(μ D² / ε))` iteration-complexity lower bound on smooth and strongly convex
sets.** -/
theorem exists_iter_lower_bound_frankWolfe_stronglyConvexSet :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (μ D : ℝ), 0 < μ → 0 < D →
        ∃ (X : Set (EuclideanSpace ℝ (Fin d))) (α β L : ℝ)
          (f : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (xStar : EuclideanSpace ℝ (Fin d)),
          IsCompact X ∧
          IsSmoothConvexSet β X ∧
          IsStronglyConvexSet α X ∧
          IsBallIntersectionSet α X ∧
          (∃ C_set ⊆ X, C_set.Nonempty ∧ X = ⋂ c ∈ C_set, Metric.closedBall c α) ∧
          Metric.diam X = D ∧
          0 < L ∧
          StrongConvexOn Set.univ μ f ∧
          TauCeti.HasLipschitzGrad L f g ∧
          xStar ∈ X ∧
          IsMinOn f X xStar ∧
          ∀ (T : ℕ), 1 ≤ T → ∃ x₀ ∈ X,
            (∃ x : ℕ → EuclideanSpace ℝ (Fin d),
              x 0 = x₀ ∧ IsShortStepFW X L g x ∧ IsExactLineSearchFW X f g x) ∧
            ∀ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ →
              (IsShortStepFW X L g x ∨ IsExactLineSearchFW X f g x) →
              ∀ (ε : ℝ), 0 < ε → f (x T) - f xStar ≤ ε →
                c * Real.sqrt (μ * D ^ 2 / ε) ≤ (T : ℝ) := by
  refine ⟨Real.sqrt frankWolfeLowerBoundConst, Real.sqrt_pos.2 frankWolfeLowerBoundConst_pos,
    fun d hd μ D hμ hD ↦ ?_⟩
  obtain ⟨X, α, β, L, f, g, xStar, hcomp, hsm, hsc, hbi, hCsub, hdiam, hL, hf_sc, hf_sm, hxStar,
    hmin, hT_all⟩ := lower_bound_frankWolfe_stronglyConvexSet_explicit hd hμ hD
  refine ⟨X, α, β, L, f, g, xStar, hcomp, hsm, hsc, hbi, hCsub, hdiam, hL, hf_sc, hf_sm, hxStar,
    hmin, fun T hT1 ↦ ?_⟩
  obtain ⟨x₀, hx₀, hex_traj, hlb⟩ := hT_all T
  refine ⟨x₀, hx₀, hex_traj, fun x hx0 hfw ε hε hgap_le ↦ ?_⟩
  have hgap_ge := hlb x hx0 hfw T hT1 le_rfl
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hineq : frankWolfeLowerBoundConst * (μ * D ^ 2 / (T : ℝ) ^ 2) ≤ ε := hgap_ge.trans hgap_le
  have hmul : frankWolfeLowerBoundConst * (μ * D ^ 2) ≤ ε * (T : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hineq (sq_pos_of_pos hT_pos).le
    have hcancel :
        frankWolfeLowerBoundConst * (μ * D ^ 2 / (T : ℝ) ^ 2) * (T : ℝ) ^ 2 =
          frankWolfeLowerBoundConst * (μ * D ^ 2) := by
      field_simp [(sq_pos_of_pos hT_pos).ne']
    linarith
  have hdiv : frankWolfeLowerBoundConst * (μ * D ^ 2 / ε) ≤ (T : ℝ) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hε]
    linarith
  have hsq :
      (Real.sqrt frankWolfeLowerBoundConst * Real.sqrt (μ * D ^ 2 / ε)) ^ 2 ≤ (T : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt frankWolfeLowerBoundConst_pos.le,
      Real.sq_sqrt (by positivity)]
    exact hdiv
  exact le_of_pow_le_pow_left₀ (by norm_num) hT_pos.le hsq

/-- **Existential-horizon `T = Ω(√(μ D² / ε))` lower bound on smooth and strongly convex sets.**
For every `ε ∈ (0, frankWolfeLowerBoundConst * (μ * D²)]`, there exist a horizon `T ≥ 1` with
`T ≥ (√frankWolfeLowerBoundConst / 2) * √(μ * D² / ε)` and an initial point `x₀ ∈ X` such that
every short-step or exact line-search Frank-Wolfe trajectory starting at `x₀` satisfies
`ε ≤ f (x t) - f xStar` for all `1 ≤ t ≤ T`. -/
theorem exists_horizon_lower_bound_frankWolfe_stronglyConvexSet :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (μ D : ℝ), 0 < μ → 0 < D →
        ∃ (X : Set (EuclideanSpace ℝ (Fin d))) (α β L : ℝ)
          (f : EuclideanSpace ℝ (Fin d) → ℝ)
          (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (xStar : EuclideanSpace ℝ (Fin d)),
          IsCompact X ∧
          IsSmoothConvexSet β X ∧
          IsStronglyConvexSet α X ∧
          IsBallIntersectionSet α X ∧
          (∃ C_set ⊆ X, C_set.Nonempty ∧ X = ⋂ c ∈ C_set, Metric.closedBall c α) ∧
          Metric.diam X = D ∧
          0 < L ∧
          StrongConvexOn Set.univ μ f ∧
          TauCeti.HasLipschitzGrad L f g ∧
          xStar ∈ X ∧
          IsMinOn f X xStar ∧
          ∀ (ε : ℝ), 0 < ε → ε ≤ frankWolfeLowerBoundConst * (μ * D ^ 2) →
            ∃ (T : ℕ), 1 ≤ T ∧ c * Real.sqrt (μ * D ^ 2 / ε) ≤ (T : ℝ) ∧
              ∃ x₀ ∈ X,
                (∃ x : ℕ → EuclideanSpace ℝ (Fin d),
                  x 0 = x₀ ∧ IsShortStepFW X L g x ∧ IsExactLineSearchFW X f g x) ∧
                ∀ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ →
                  (IsShortStepFW X L g x ∨ IsExactLineSearchFW X f g x) →
                  ∀ t : ℕ, 1 ≤ t → t ≤ T →
                    ε ≤ f (x t) - f xStar := by
  refine ⟨Real.sqrt frankWolfeLowerBoundConst / 2,
    half_pos (Real.sqrt_pos.2 frankWolfeLowerBoundConst_pos), fun d hd μ D hμ hD ↦ ?_⟩
  obtain ⟨X, α, β, L, f, g, xStar, hcomp, hsm, hsc, hbi, hCsub, hdiam, hL, hf_sc, hf_sm, hxStar,
    hmin, hT_all⟩ := lower_bound_frankWolfe_stronglyConvexSet_explicit hd hμ hD
  refine ⟨X, α, β, L, f, g, xStar, hcomp, hsm, hsc, hbi, hCsub, hdiam, hL, hf_sc, hf_sm, hxStar,
    hmin, fun ε hε hε_le ↦ ?_⟩
  set M : ℝ := Real.sqrt (frankWolfeLowerBoundConst * (μ * D ^ 2 / ε))
  have hM_ge_one : 1 ≤ M := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc, one_le_div hε]
    exact hε_le
  set T : ℕ := Nat.floor M
  have hT_ge_one : 1 ≤ T := (Nat.one_le_floor_iff M).2 hM_ge_one
  have hT_le_M : (T : ℝ) ≤ M := Nat.floor_le (zero_le_one.trans hM_ge_one)
  have hM_lt_T1 : M < (T : ℝ) + 1 := Nat.lt_floor_add_one M
  have hT_real_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge_one
  have hM_le_2T : M ≤ 2 * (T : ℝ) := by linarith
  have hc_bound : Real.sqrt frankWolfeLowerBoundConst / 2 * Real.sqrt (μ * D ^ 2 / ε) ≤
      (T : ℝ) := by
    have hM_eq : M = Real.sqrt frankWolfeLowerBoundConst * Real.sqrt (μ * D ^ 2 / ε) :=
      Real.sqrt_mul frankWolfeLowerBoundConst_pos.le _
    linarith
  obtain ⟨x₀, hx₀, hex_traj, hlb⟩ := hT_all T
  refine ⟨T, hT_ge_one, hc_bound, x₀, hx₀, hex_traj, fun x hx0 hfw t ht1 htT ↦ ?_⟩
  have hgap := hlb x hx0 hfw t ht1 htT
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have ht_le_M : (t : ℝ) ≤ M := (by exact_mod_cast htT : (t : ℝ) ≤ (T : ℝ)).trans hT_le_M
  have ht_sq_le : (t : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_M 2
  have hM_sq : M ^ 2 = frankWolfeLowerBoundConst * (μ * D ^ 2 / ε) :=
    Real.sq_sqrt (mul_nonneg frankWolfeLowerBoundConst_pos.le
      (div_nonneg (mul_nonneg hμ.le (sq_nonneg D)) hε.le))
  have hε_le_gap : ε ≤ frankWolfeLowerBoundConst * (μ * D ^ 2 / (t : ℝ) ^ 2) := by
    have hmul1 : ε * (t : ℝ) ^ 2 ≤ frankWolfeLowerBoundConst * (μ * D ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (ht_sq_le.trans_eq hM_sq) hε.le
      have hcancel : ε * (frankWolfeLowerBoundConst * (μ * D ^ 2 / ε)) =
          frankWolfeLowerBoundConst * (μ * D ^ 2) := by
        field_simp [hε.ne']
      linarith
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos ht_pos)]
    linarith
  exact hε_le_gap.trans hgap

end ScaledBallLowerBound

/-! ### Concrete two-dimensional and phase-space boundary witnesses -/

section WitnessesFin2

/-- Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)` at `d = 2, μ = 2, D = 2, T = 10`
demonstrating joint satisfiability of all hypotheses of the strongly convex set lower bound with
`x 0 ≠ xStar` and strictly positive primal suboptimality at `t = 10`. -/
theorem witness_unitBall_fin2_horizon10 :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (α β L : ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsCompact X ∧
      IsSmoothConvexSet β X ∧
      IsStronglyConvexSet α X ∧
      IsBallIntersectionSet α X ∧
      Metric.diam X = 2 ∧
      0 < L ∧
      StrongConvexOn Set.univ 2 f ∧
      TauCeti.HasLipschitzGrad L f g ∧
      xStar ∈ X ∧
      IsMinOn f X xStar ∧
      x 0 ∈ X ∧
      x 0 ≠ xStar ∧
      IsShortStepFW X L g x ∧
      IsExactLineSearchFW X f g x ∧
      0 < f (x 10) - f xStar := by
  obtain ⟨X, α, β, L, f, g, xStar, hcomp, hsm, hsc, hbi, _, hdiam, hL, hf_sc, hf_sm, hxStar, hmin,
    hT_all⟩ := lower_bound_frankWolfe_stronglyConvexSet_explicit (le_rfl : 2 ≤ 2) two_pos two_pos
  obtain ⟨x₀, hx₀, ⟨x, hx0, hshort, hexact⟩, hlb⟩ := hT_all 10
  have h10 := hlb x hx0 (Or.inl hshort) 10 (by decide) le_rfl
  have hpos10 : 0 < f (x 10) - f xStar := by
    have hc := frankWolfeLowerBoundConst_pos
    have hpos_lhs : 0 < frankWolfeLowerBoundConst * (2 * (2 : ℝ) ^ 2 / (10 : ℝ) ^ 2) := by
      positivity
    exact hpos_lhs.trans_le h10
  have hx0_ne : x 0 ≠ xStar := by
    intro h_eq
    have hmon := hexact.antitone (Nat.zero_le 10)
    dsimp only [Function.comp_def] at hmon
    rw [h_eq] at hmon
    linarith
  exact ⟨X, α, β, L, f, g, xStar, x, hcomp, hsm, hsc, hbi, hdiam, hL, hf_sc, hf_sm, hxStar, hmin,
    hx0 ▸ hx₀, hx0_ne, hshort, hexact, hpos10⟩

/-- Concrete Euclidean-ball realization of the `s = 0` boundary of `forwardDomain`: for every
dimension `2 ≤ d` and unit boundary target `‖p‖ = 1` in `EuclideanSpace ℝ (Fin d)`, there exists a
feasible non-optimal starting point `x₀ ∈ Metric.closedBall 0 1` (`x₀ ≠ p`) whose
residual-contraction pair `(ballResidual p x₀, ballOneStepContraction p x₀)` equals `(1, 0) ∈
forwardDomain`, while `forwardMap (ballResidual p x₀, ballOneStepContraction p x₀) ∉
forwardDomain`. -/
theorem exists_mem_closedBall_forwardDomain_and_forwardMap_notMem {d : ℕ} (hd : 2 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ = 1) :
    ∃ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      x₀ ≠ p ∧
      (ballResidual p x₀, ballOneStepContraction p x₀) ∈ forwardDomain ∧
      forwardMap (ballResidual p x₀, ballOneStepContraction p x₀) ∉ forwardDomain := by
  obtain ⟨hmem, hnotMem⟩ := one_zero_mem_forwardDomain_and_forwardMap_notMem
  obtain ⟨x₀, hx₀_mem, hx₀_ne, hr, hs⟩ :=
    exists_mem_closedBall_reconstruct_of_mem_forwardDomain hd hp hmem
  have hpair : (ballResidual p x₀, ballOneStepContraction p x₀) = ((1 : ℝ), (0 : ℝ)) :=
    Prod.ext hr hs
  exact ⟨x₀, hx₀_mem, hx₀_ne, hpair ▸ hmem, hpair ▸ hnotMem⟩

end WitnessesFin2

end Papers.arxiv_2602_04378

end

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30670.MultiUserGradient
public import Papers.arxiv_2610_30670.MultiUserPGA
public import Papers.arxiv_2610_30670.MultiUserUpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# End-to-End Algorithm 2 and Line-17 Stopping Loop Termination

Formalizes the small-timescale Algorithm 2 iteration and stopping loop (Algorithm 2 lines 6--20),
proves finite termination under `Robj` monotonicity and `rateUpperBound`, and links the full
two-timescale `alg2` pipeline under standard Lean axioms (see `MultiUserAlg2Counterexample` for
the Eq. (54) boundary counterexample on `Robj` and `MultiUserAlg2Witness` for the joint
intended-domain witness):

- `zfGram_posDef_of_zfRate_pos`, `zfRate_pos_of_posDef`.
- `alg2SmallIterate` (unbounded sequence) and `alg2SmallStep` / `alg2SmallState` / `alg2SmallLoop`
  implementing Algorithm 2 lines 8--17 (`repeat ... until R(x^(t)) - R(x^(t-1)) < ε`, `t ≥ 1`),
  with `alg2SmallLoop_terminates` via `minAchievableRate_le_rateUpperBound`.
- `alg2`, `alg2_feasible`, `alg2_rate_and_upperBound`, `alg2_end_to_end`, and `alg2_terminates`.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section IV-B-2, Eq. (54) (`\label{condition}`), and Algorithm 2 (`\label{alg2}`), lines 6--20.

## Formalization notes

In Section IV-B-2, Eq. (54) checks `R(x^(t)) ≥ R(x^(t-1)) + ξ ϖ^(t) ‖∇_x R(x^(t-1))‖₂²` using
the unconstrained gradient norm squared, which fails at non-stationary boundary points of
`smallFeasibleBox g x₀` (see `MultiUserAlg2Counterexample`). The repaired condition
`repairedArmijoAscentCond` satisfies global finite backtracking termination and powers
`alg2SmallLoop`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Algorithm 2 Small-Timescale Iteration, Line-17 Stopping Loop, and End-to-End Linkage -/

/-- A positive ZF rate implies positive definiteness of the channel Gram matrix `H^H H`. -/
theorem zfGram_posDef_of_zfRate_pos {N K : ℕ} {P σsq : ℝ} {H : Matrix (Fin N) (Fin K) ℂ}
    (hrate : 0 < zfRate P σsq H) : (zfGram H).PosDef := by
  by_contra hnot
  have hnotDet : ¬ IsUnit (zfGram H).det := fun hdet ↦ hnot
    ((zfGram_posSemidef H).posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet))
  rw [zfRate_def, Matrix.nonsing_inv_apply_not_isUnit _ hnotDet, Matrix.trace_zero,
    Complex.zero_re, zero_mul, div_zero, add_zero, Real.logb_one] at hrate
  exact lt_irrefl 0 hrate

/-- Positive definiteness of `H^H H` with `P > 0`, `σ² > 0`, and `K ≥ 1` ensures `0 < zfRate`. -/
theorem zfRate_pos_of_posDef {N K : ℕ} [NeZero K] {P σsq : ℝ} (hP : 0 < P) (hσ : 0 < σsq)
    {H : Matrix (Fin N) (Fin K) ℂ} (hH : (zfGram H).PosDef) : 0 < zfRate P σsq H := by
  have htr : 0 < ((zfGram H)⁻¹).trace.re := zfGram_inv_trace_re_pos hH
  rw [zfRate_def]
  exact Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (div_pos hP (mul_pos htr hσ)))

/-- Small-timescale projected gradient ascent sequence `x^(t)` of Algorithm 2 on
`R(x) = zfRate P σsq (channelMatrix p r x₀ x)` using the repaired Armijo backtracking rule. -/
def alg2SmallIterate {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (P σsq ϖ₀ δ ξ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin N) :=
  repairedAlg2Iterate g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp) (zfRateGrad p P σsq r x₀) ϖ₀ δ ξ

/-- Definitional unfolding of `alg2SmallIterate`. -/
theorem alg2SmallIterate_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (P σsq ϖ₀ δ ξ : ℝ) :
    alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ =
      repairedAlg2Iterate g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp) (zfRateGrad p P σsq r x₀)
        ϖ₀ δ ξ := by rw [alg2SmallIterate]

/-- Initial iterate `alg2SmallIterate ... 0 = WithLp.toLp 2 x₀`. -/
theorem alg2SmallIterate_zero {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (P σsq ϖ₀ δ ξ : ℝ) :
    alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ 0 = WithLp.toLp 2 x₀ := by
  rw [alg2SmallIterate_def, repairedAlg2Iterate_zero]

/-- Feasibility preservation along `alg2SmallIterate` inside `smallFeasibleBox g x₀`. -/
theorem alg2SmallIterate_mem_smallFeasibleBox {N K : ℕ} {g : PassGeometry N K}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (P σsq ϖ₀ δ ξ : ℝ) (t : ℕ) :
    alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t ∈ smallFeasibleBox g x₀ := by
  rw [alg2SmallIterate_def]; exact repairedAlg2Iterate_mem_smallFeasibleBox x₀ hD _ _ ϖ₀ δ ξ t

/-- Coordinatewise feasibility preservation inside `smallRegion g x₀ n`. -/
theorem alg2SmallIterate_mem_smallRegion {N K : ℕ} {g : PassGeometry N K}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (P σsq ϖ₀ δ ξ : ℝ) (t : ℕ) (n : Fin N) :
    alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t n ∈ smallRegion g x₀ n :=
  (mem_smallFeasibleBox_iff g x₀ _).mp
    (alg2SmallIterate_mem_smallFeasibleBox p r x₀ hD P σsq ϖ₀ δ ξ t) n

/-- Monotonicity of `Robj` along `alg2SmallIterate`. -/
theorem alg2SmallIterate_monotone {N K : ℕ} {g : PassGeometry N K} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) {P σsq ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ)
    (hξ : 0 ≤ ξ) :
    Monotone (fun t ↦ Robj p r x₀ P σsq (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t).ofLp) := by
  rw [alg2SmallIterate_def]
  exact repairedAlg2Iterate_monotone x₀ hD (fun y ↦ Robj p r x₀ P σsq y.ofLp)
    (zfRateGrad p P σsq r x₀) hϖ₀ hδ hξ

/-- Monotonicity of `alg2SmallIterate` preserves `PosDef` of `Z(x^(t))` for every `t : ℕ`. -/
theorem alg2SmallIterate_posDef {N K : ℕ} [NeZero K] {g : PassGeometry N K}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) {P σsq ϖ₀ δ ξ : ℝ} (hP : 0 < P) (hσ : 0 < σsq)
    (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ)
    (hPos₀ : (zfGram (channelMatrix p r x₀ x₀)).PosDef) (t : ℕ) :
    (zfGram (channelMatrix p r x₀
      (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t).ofLp)).PosDef := by
  have hr₀ : 0 < Robj p r x₀ P σsq (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ 0).ofLp := by
    rw [alg2SmallIterate_zero, Robj_def]; exact zfRate_pos_of_posDef hP hσ hPos₀
  have hrt := lt_of_lt_of_le hr₀ (alg2SmallIterate_monotone p r x₀ hD hϖ₀ hδ hξ (Nat.zero_le t))
  dsimp only at hrt; rw [Robj_def] at hrt; exact zfGram_posDef_of_zfRate_pos hrt

/-- Strict ascent along `alg2SmallIterate` at any non-stationary feasible iterate `x^(t)` with
positive-definite Gram matrix `Z(x^(t))`. -/
theorem alg2SmallIterate_strict_asc {N K : ℕ} [NeZero K] {g : PassGeometry N K}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) {P σsq ϖ₀ δ ξ : ℝ} (hP : 0 < P) (hσ : 0 < σsq)
    (hϖ₀ : 0 < ϖ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) {t : ℕ}
    (hPos : (zfGram (channelMatrix p r x₀
      (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t).ofLp)).PosDef)
    (hstat : Optimization.projectedGradient (smallFeasibleBox g x₀)
      (-(zfRateGrad p P σsq r x₀ (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t)))
      (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t) ≠ 0) :
    Robj p r x₀ P σsq (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t).ofLp <
      Robj p r x₀ P σsq (alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ (t + 1)).ofLp := by
  rw [alg2SmallIterate_def] at hPos hstat ⊢
  exact repairedAlg2Iterate_strict_asc x₀ hD _ _ hϖ₀ hδ₀ hδ₁ hξ₀ hξ₁
    (hasFDerivAt_zfRate_euclidean p r x₀ hP hσ hPos) hstat

/-- One iteration of Algorithm 2's small-timescale loop (lines 8--17): performs a repaired
projected gradient step and halts once `R(x^(t)) - R(x^(t-1)) < ε`. -/
def alg2SmallStep {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (P σsq ϖ₀ δ ξ ε : ℝ)
    (s : EuclideanSpace ℝ (Fin N) × Bool) : EuclideanSpace ℝ (Fin N) × Bool :=
  if s.2 then s
  else
    let xNext := pgAscentStep g x₀ s.1 (zfRateGrad p P σsq r x₀ s.1)
      (repairedArmijoBacktrackStep g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp) s.1
        (zfRateGrad p P σsq r x₀ s.1) ϖ₀ δ ξ)
    if Robj p r x₀ P σsq xNext.ofLp - Robj p r x₀ P σsq s.1.ofLp < ε then (xNext, true)
    else (xNext, false)

/-- State trace `(x^(t), stopped)` of Algorithm 2's small-timescale loop starting at
`(WithLp.toLp 2 x₀, false)`. -/
def alg2SmallState {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (P σsq ϖ₀ δ ξ ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin N) × Bool
  | 0 => (WithLp.toLp 2 x₀, false)
  | t + 1 => alg2SmallStep g p r x₀ P σsq ϖ₀ δ ξ ε (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t)

/-- Small-timescale PA positions after at most `maxIter` iterations of Algorithm 2's `repeat ...
until` loop (halting early when `R(x^(t)) - R(x^(t-1)) < ε`). -/
def alg2SmallLoop {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (P σsq ϖ₀ δ ξ ε : ℝ)
    (maxIter : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε maxIter).1

theorem alg2SmallLoop_zero {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (P σsq ϖ₀ δ ξ ε : ℝ) :
    alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε 0 = WithLp.toLp 2 x₀ := by
  rw [alg2SmallLoop, alg2SmallState.eq_1]

private theorem alg2SmallStep_fst {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ) (P σsq ϖ₀ δ ξ ε : ℝ)
    (s : EuclideanSpace ℝ (Fin N) × Bool) :
    (alg2SmallStep g p r x₀ P σsq ϖ₀ δ ξ ε s).1 =
      if s.2 then s.1
      else pgAscentStep g x₀ s.1 (zfRateGrad p P σsq r x₀ s.1)
        (repairedArmijoBacktrackStep g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp) s.1
          (zfRateGrad p P σsq r x₀ s.1) ϖ₀ δ ξ) := by
  rw [alg2SmallStep]; by_cases hs : s.2 = true
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl

/-- Feasibility preservation along `alg2SmallLoop` inside `smallFeasibleBox g x₀`. -/
theorem alg2SmallLoop_mem_smallFeasibleBox {N K : ℕ} {g : PassGeometry N K}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (P σsq ϖ₀ δ ξ ε : ℝ) :
    ∀ t : ℕ, alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t ∈ smallFeasibleBox g x₀
  | 0 => by
    rw [alg2SmallLoop_zero, mem_smallFeasibleBox_iff]
    exact fun n ↦ (mem_smallRegion_iff _ _ _ _).mpr ⟨by linarith [hD n], by linarith [hD n]⟩
  | t + 1 => by
    rw [alg2SmallLoop, alg2SmallState.eq_2, alg2SmallStep_fst]; split_ifs
    · exact alg2SmallLoop_mem_smallFeasibleBox p r x₀ hD P σsq ϖ₀ δ ξ ε t
    · exact pgAscentStep_mem_smallFeasibleBox x₀ hD _ _ _

/-- Coordinatewise feasibility preservation along `alg2SmallLoop` inside `smallRegion g x₀ n`. -/
theorem alg2SmallLoop_mem_smallRegion {N K : ℕ} {g : PassGeometry N K}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) (P σsq ϖ₀ δ ξ ε : ℝ) (t : ℕ) (n : Fin N) :
    alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t n ∈ smallRegion g x₀ n :=
  (mem_smallFeasibleBox_iff g x₀ _).mp
    (alg2SmallLoop_mem_smallFeasibleBox p r x₀ hD P σsq ϖ₀ δ ξ ε t) n

/-- Monotonicity of `Robj` along `alg2SmallLoop`. -/
theorem alg2SmallLoop_monotone {N K : ℕ} {g : PassGeometry N K} (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) {P σsq ϖ₀ δ ξ : ℝ} (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ)
    (hξ : 0 ≤ ξ) (ε : ℝ) :
    Monotone (fun t ↦ Robj p r x₀ P σsq (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t).ofLp) := by
  classical
  refine monotone_nat_of_le_succ fun t ↦ ?_
  simp only [alg2SmallLoop, alg2SmallState.eq_2, alg2SmallStep_fst]
  split_ifs with hst
  · exact le_rfl
  · set x := (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1
    have hx_mem : x ∈ smallFeasibleBox g x₀ :=
      alg2SmallLoop_mem_smallFeasibleBox p r x₀ hD P σsq ϖ₀ δ ξ ε t
    rw [repairedArmijoBacktrackStep_def]; split_ifs with h
    · have hcond := (repairedArmijoAscentCond_iff _ _ _ _ _ _ _).mp
        (@Nat.find_spec _ (Classical.decPred _) h)
      linarith [mul_nonneg hξ (inner_grad_pgAscentStep_sub_nonneg hx_mem
        (zfRateGrad p P σsq r x₀ x)
        (by positivity : 0 ≤ ϖ₀ * δ ^ @Nat.find _ (Classical.decPred _) h))]
    · rw [pgAscentStep_zero hx_mem]

/-- Positivity preservation of `zfGram` along `alg2SmallLoop` from initial `PosDef` at `x₀`. -/
theorem alg2SmallLoop_posDef {N K : ℕ} [NeZero K] {g : PassGeometry N K}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) {P σsq ϖ₀ δ ξ : ℝ} (hP : 0 < P) (hσ : 0 < σsq)
    (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) (ε : ℝ)
    (hPos₀ : (zfGram (channelMatrix p r x₀ x₀)).PosDef) (t : ℕ) :
    (zfGram (channelMatrix p r x₀
      (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t).ofLp)).PosDef := by
  have hr₀ : 0 < Robj p r x₀ P σsq (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε 0).ofLp := by
    rw [alg2SmallLoop_zero, Robj_def]; exact zfRate_pos_of_posDef hP hσ hPos₀
  have hrt := lt_of_lt_of_le hr₀ (alg2SmallLoop_monotone p r x₀ hD hϖ₀ hδ hξ ε (Nat.zero_le t))
  dsimp only at hrt; rw [Robj_def] at hrt; exact zfGram_posDef_of_zfRate_pos hrt

/-- While `alg2SmallState` has not halted, `alg2SmallLoop` agrees with `alg2SmallIterate`. -/
theorem alg2SmallLoop_eq_alg2SmallIterate_of_not_stopped {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (P σsq ϖ₀ δ ξ ε : ℝ) :
    ∀ t : ℕ, (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).2 = false →
      alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t = alg2SmallIterate g p r x₀ P σsq ϖ₀ δ ξ t
  | 0, _ => by rw [alg2SmallLoop_zero, alg2SmallIterate_zero]
  | t + 1, hf => by
    have hprev : (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).2 = false := by
      cases hs : (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).2
      · rfl
      · rw [alg2SmallState.eq_2, alg2SmallStep] at hf; simp [hs] at hf
    have ih := alg2SmallLoop_eq_alg2SmallIterate_of_not_stopped g p r x₀ P σsq ϖ₀ δ ξ ε t hprev
    rw [alg2SmallLoop, alg2SmallState.eq_2, alg2SmallStep_fst, hprev]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← alg2SmallLoop, ih, alg2SmallIterate_def, repairedAlg2Iterate_succ,
      ← alg2SmallIterate_def]

/-- **Finite termination of Algorithm 2's small-timescale loop (line 17)**: for any `0 < ε`,
because `Robj` is upper-bounded by `rateUpperBound P σsq (l1PathBound p r)` via
`minAchievableRate_le_rateUpperBound`, the `repeat ... until R(x^(t)) - R(x^(t-1)) < ε` loop
halts at a finite step `T ≥ 1`. -/
theorem alg2SmallLoop_terminates {N K : ℕ} [NeZero K] {g : PassGeometry N K}
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (x₀ : Fin N → ℝ)
    (hD : ∀ n : Fin N, 0 ≤ g.smallLength n) {P σsq ϖ₀ δ ξ ε : ℝ} (hP : 0 < P) (hσ : 0 < σsq)
    (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (hPos₀ : (zfGram (channelMatrix p r x₀ x₀)).PosDef)
    (hB : ∀ k : Fin K, 0 < l1PathBound p r k) :
    ∃ T : ℕ, 1 ≤ T ∧ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε T).2 = true ∧
      Robj p r x₀ P σsq (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε T).ofLp -
        Robj p r x₀ P σsq (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε (T - 1)).ofLp < ε ∧
      ∀ t ≥ T, alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t =
        alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε T := by
  classical
  let R : ℕ → ℝ := fun t ↦ Robj p r x₀ P σsq (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t).ofLp
  have hinc : ∀ t : ℕ, (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).2 = false →
      (t : ℝ) * ε ≤ R t := fun t ↦ by
    induction t with
    | zero =>
      intro _; simp only [Nat.cast_zero, zero_mul, R, alg2SmallLoop_zero, WithLp.ofLp_toLp,
        Robj_def]
      exact (zfRate_pos_of_posDef hP hσ hPos₀).le
    | succ t ih =>
      intro hf; cases hst : (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).2
      · have hstep := hf; rw [alg2SmallState.eq_2, alg2SmallStep] at hstep
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hstep; split_ifs at hstep with hlt
        have hfst : alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε (t + 1) =
            pgAscentStep g x₀ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1
              (zfRateGrad p P σsq r x₀ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1)
              (repairedArmijoBacktrackStep g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp)
                (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1
                (zfRateGrad p P σsq r x₀ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1)
                ϖ₀ δ ξ) := by
          simp [alg2SmallLoop, alg2SmallState.eq_2, alg2SmallStep_fst, hst]
        have iht := ih hst
        have hlt' : ε ≤ Robj p r x₀ P σsq (pgAscentStep g x₀
            (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1
            (zfRateGrad p P σsq r x₀ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1)
            (repairedArmijoBacktrackStep g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp)
              (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1
              (zfRateGrad p P σsq r x₀ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).1)
              ϖ₀ δ ξ)).ofLp -
            Robj p r x₀ P σsq (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t).ofLp := not_lt.mp hlt
        dsimp only [R] at iht ⊢; rw [hfst]; push_cast
        linarith
      · rw [alg2SmallState.eq_2, alg2SmallStep] at hf; simp [hst] at hf
  have hbdd : ∀ t : ℕ, R t ≤ rateUpperBound P σsq (l1PathBound p r) := fun t ↦ by
    have hPos_t := alg2SmallLoop_posDef p r x₀ hD hP hσ hϖ₀ hδ hξ ε hPos₀ t
    let H_t := channelMatrix p r x₀ (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t).ofLp
    let W_t := zfBeamformer P H_t
    have hmin := minAchievableRate_zfBeamformer (H := H_t) hP.le hσ hPos_t
    have hub := minAchievableRate_le_rateUpperBound p r x₀
      (alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε t).ofLp W_t hσ
      (frobeniusNormSq_zfBeamformer_le hP.le hPos_t) hB
    dsimp only [R]; rw [Robj_def]; exact hmin.symm.trans_le hub
  obtain ⟨M, hM⟩ := exists_nat_gt (rateUpperBound P σsq (l1PathBound p r) / ε)
  have hM_true : (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε M).2 = true := by_contra fun hf ↦ by
    have h1 := hinc M (Bool.eq_false_iff.mpr hf)
    have h2 := hbdd M
    have h3 := (div_lt_iff₀ hε).mp hM
    linarith
  have hex : ∃ t : ℕ, (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t).2 = true := ⟨M, hM_true⟩
  let T : ℕ := @Nat.find _ (Classical.decPred _) hex
  have hT_true : (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε T).2 = true :=
    @Nat.find_spec _ (Classical.decPred _) hex
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have h0' := hT_true; rw [h0, alg2SmallState.eq_1] at h0'; exact Bool.false_ne_true h0'
  have hT_pos : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT_ne
  let t₀ : ℕ := T - 1
  have hTt₀ : T = t₀ + 1 := (Nat.sub_add_cancel hT_pos).symm
  have ht₀_false : (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t₀).2 = false :=
    Bool.eq_false_iff.mpr (@Nat.find_min _ (Classical.decPred _) hex t₀
      (Nat.sub_lt hT_pos Nat.one_pos))
  have hlt_eps : R T - R (T - 1) < ε := by
    have hstep := hT_true; rw [hTt₀, alg2SmallState.eq_2, alg2SmallStep] at hstep
    simp only [ht₀_false, Bool.false_eq_true, ↓reduceIte] at hstep
    split_ifs at hstep with hlt
    have hfst : alg2SmallLoop g p r x₀ P σsq ϖ₀ δ ξ ε T =
        pgAscentStep g x₀ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t₀).1
          (zfRateGrad p P σsq r x₀ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t₀).1)
          (repairedArmijoBacktrackStep g x₀ (fun y ↦ Robj p r x₀ P σsq y.ofLp)
            (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t₀).1
            (zfRateGrad p P σsq r x₀ (alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε t₀).1)
            ϖ₀ δ ξ) := by
      rw [alg2SmallLoop, hTt₀, alg2SmallState.eq_2, alg2SmallStep_fst, ht₀_false]; rfl
    dsimp only [R]; rw [show T - 1 = t₀ from rfl, hfst]; exact hlt
  have hconst : ∀ k : ℕ, alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε (T + k) =
      alg2SmallState g p r x₀ P σsq ϖ₀ δ ξ ε T := Nat.rec rfl fun k ih ↦ by
    rw [Nat.add_succ, alg2SmallState.eq_2, ih, alg2SmallStep]; simp [hT_true]
  refine ⟨T, hT_pos, hT_true, hlt_eps, fun t ht ↦ ?_⟩
  rw [← Nat.add_sub_of_le ht, alg2SmallLoop, hconst, alg2SmallLoop]

/-- End-to-end Algorithm 2 returning `(x, W)`: large-timescale element-wise search
`alg2LargeLoop` (lines 1--5, max `T₁` sweeps), small-timescale projected gradient ascent
`alg2SmallLoop` (lines 8--17, max `T₃` steps with `< ε` halt), and normalized ZF beamforming
`zfBeamformer` (line 19, Eq. 42). -/
def alg2 {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀Init : Fin N → ℝ)
    (P σsq ϖ₀ δ ξ : ℝ) (T₁ T₃ : ℕ) : (Fin N → ℝ) × Matrix (Fin N) (Fin K) ℂ :=
  let x₀' := alg2LargeLoop g p Qtilde ε x₀Init T₁
  let x' := (alg2SmallLoop g p r x₀' P σsq ϖ₀ δ ξ ε T₃).ofLp
  (x', zfBeamformer P (channelMatrix p r x₀' x'))

/-- Definitional unfolding of `alg2`. -/
theorem alg2_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (r : PathRealization N K p.numPaths) (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀Init : Fin N → ℝ)
    (P σsq ϖ₀ δ ξ : ℝ) (T₁ T₃ : ℕ) :
    alg2 g p r Qtilde ε x₀Init P σsq ϖ₀ δ ξ T₁ T₃ =
      let x₀' := alg2LargeLoop g p Qtilde ε x₀Init T₁
      let x' := (alg2SmallLoop g p r x₀' P σsq ϖ₀ δ ξ ε T₃).ofLp
      (x', zfBeamformer P (channelMatrix p r x₀' x')) := by rw [alg2]

/-- Feasibility of the large-timescale positions, small-timescale positions, waveguide bounds, and
ZF transmit power returned by `alg2`. -/
theorem alg2_feasible {N K : ℕ} [NeZero K] {g : PassGeometry N K} (hg : g.IsValid)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (Qtilde : Fin N → ℕ) (ε : ℝ)
    (x₀Init : Fin N → ℝ) {P : ℝ} (hP : 0 ≤ P) (σsq ϖ₀ δ ξ : ℝ) (T₁ T₃ : ℕ)
    (hQ : ∀ n, 2 ≤ Qtilde n) (hx₀ : ∀ n, x₀Init n ∈ largeGrid g Qtilde n)
    (hPos : (zfGram (channelMatrix p r (alg2LargeLoop g p Qtilde ε x₀Init T₁)
      (alg2 g p r Qtilde ε x₀Init P σsq ϖ₀ δ ξ T₁ T₃).1)).PosDef) :
    let x₀' := alg2LargeLoop g p Qtilde ε x₀Init T₁
    let res := alg2 g p r Qtilde ε x₀Init P σsq ϖ₀ δ ξ T₁ T₃
    (∀ n, x₀' n ∈ largeRegion g n) ∧ (∀ n, res.1 n ∈ smallRegion g x₀' n) ∧
      (∀ n, res.1 n ∈ Set.Icc 0 g.sx) ∧ frobeniusNormSq res.2 ≤ P := by
  have hg' := hg; rw [PassGeometry.isValid_def] at hg'; intro x₀' res
  have hx₀' := alg2LargeLoop_mem_largeRegion hg p Qtilde ε x₀Init hQ hx₀ T₁
  have hx' : ∀ n, res.1 n ∈ smallRegion g x₀' n := fun n ↦
    alg2SmallLoop_mem_smallRegion p r x₀' (fun m ↦ (hg'.2.2.2.1 m).1) P σsq ϖ₀ δ ξ ε T₃ n
  refine ⟨hx₀', hx', fun n ↦ smallRegion_subset_waveguide g (hx₀' n) (hx' n), ?_⟩
  dsimp only [res, x₀'] at hPos ⊢; rw [alg2_def] at hPos ⊢
  exact frobeniusNormSq_zfBeamformer_le hP hPos

/-- Equal-rate collapse, monotonic improvement over `x₀'`, and max-min rate upper bound
(`minAchievableRate ≤ rateUpperBound`) for `alg2`. -/
theorem alg2_rate_and_upperBound {N K : ℕ} [NeZero K] {g : PassGeometry N K} (hg : g.IsValid)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (Qtilde : Fin N → ℕ) (ε : ℝ)
    (x₀Init : Fin N → ℝ) {P σsq ϖ₀ δ ξ : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (hϖ₀ : 0 ≤ ϖ₀)
    (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) (T₁ T₃ : ℕ)
    (hPos : (zfGram (channelMatrix p r (alg2LargeLoop g p Qtilde ε x₀Init T₁)
      (alg2 g p r Qtilde ε x₀Init P σsq ϖ₀ δ ξ T₁ T₃).1)).PosDef)
    (hB : ∀ k : Fin K, 0 < l1PathBound p r k) :
    let x₀' := alg2LargeLoop g p Qtilde ε x₀Init T₁
    let res := alg2 g p r Qtilde ε x₀Init P σsq ϖ₀ δ ξ T₁ T₃
    (∀ k : Fin K, achievableRate (channelMatrix p r x₀' res.1) res.2 σsq k =
        zfRate P σsq (channelMatrix p r x₀' res.1)) ∧
      minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq =
        zfRate P σsq (channelMatrix p r x₀' res.1) ∧
      Robj p r x₀' P σsq x₀' ≤ minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq ∧
      minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq ≤
        rateUpperBound P σsq (l1PathBound p r) := by
  have hg' := hg; rw [PassGeometry.isValid_def] at hg'; intro x₀' res
  dsimp only [res, x₀'] at hPos ⊢; rw [alg2_def] at hPos ⊢
  have hmin := minAchievableRate_zfBeamformer hP hσ hPos
  have h0 := alg2SmallLoop_monotone p r x₀' (fun m ↦ (hg'.2.2.2.1 m).1) (P := P)
    (σsq := σsq) hϖ₀ hδ hξ ε (Nat.zero_le T₃)
  dsimp only at h0; rw [alg2SmallLoop_zero] at h0
  exact ⟨fun k ↦ achievableRate_zfBeamformer hP hσ hPos k, hmin,
    hmin ▸ (by simpa [Robj_def] using h0),
    minAchievableRate_le_rateUpperBound p r x₀' _ _ hσ
      (frobeniusNormSq_zfBeamformer_le hP hPos) hB⟩

/-- End-to-end Algorithm 2 guarantee from initial large-timescale grid feasibility and initial
instantaneous Gram positive definiteness: preserves large- and small-timescale feasibility,
improves statistical and instantaneous ZF rates, enforces exact transmit power `‖W‖_F² = P`,
collapses all user rates to `zfRate`, and respects `rateUpperBound`. -/
theorem alg2_end_to_end {N K : ℕ} [NeZero K] {g : PassGeometry N K} (hg : g.IsValid)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (Qtilde : Fin N → ℕ) (ε : ℝ)
    (x₀Init : Fin N → ℝ) {P σsq ϖ₀ δ ξ : ℝ} (hP : 0 < P) (hσ : 0 < σsq) (hϖ₀ : 0 ≤ ϖ₀)
    (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) (T₁ T₃ : ℕ) (hQ : ∀ n, 2 ≤ Qtilde n)
    (hx₀ : ∀ n, x₀Init n ∈ largeGrid g Qtilde n)
    (hPosStat : ∀ x : Fin N → ℝ, (∀ m, x m ∈ largeGrid g Qtilde m) →
      ∀ n, (statGramExcept g p x n).PosDef)
    (hPos₀ : (zfGram (channelMatrix p r (alg2LargeLoop g p Qtilde ε x₀Init T₁)
      (alg2LargeLoop g p Qtilde ε x₀Init T₁))).PosDef)
    (hB : ∀ k : Fin K, 0 < l1PathBound p r k) :
    let x₀' := alg2LargeLoop g p Qtilde ε x₀Init T₁
    let res := alg2 g p r Qtilde ε x₀Init P σsq ϖ₀ δ ξ T₁ T₃
    (∀ n, x₀' n ∈ largeRegion g n) ∧ statRate g p P σsq x₀Init ≤ statRate g p P σsq x₀' ∧
      (∀ n, res.1 n ∈ smallRegion g x₀' n ∧ res.1 n ∈ Set.Icc 0 g.sx) ∧
      (zfGram (channelMatrix p r x₀' res.1)).PosDef ∧ frobeniusNormSq res.2 = P ∧
      minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq =
        zfRate P σsq (channelMatrix p r x₀' res.1) ∧
      Robj p r x₀' P σsq x₀' ≤ minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq ∧
      minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq ≤
        rateUpperBound P σsq (l1PathBound p r) := by
  have hg' := hg; rw [PassGeometry.isValid_def] at hg'; intro x₀' res
  have hPos : (zfGram (channelMatrix p r x₀' res.1)).PosDef :=
    alg2SmallLoop_posDef p r x₀' (fun m ↦ (hg'.2.2.2.1 m).1) hP hσ hϖ₀ hδ hξ ε hPos₀ T₃
  obtain ⟨hx₀', hx', hwx, _⟩ :=
    alg2_feasible hg p r Qtilde ε x₀Init hP.le σsq ϖ₀ δ ξ T₁ T₃ hQ hx₀ hPos
  obtain ⟨_, hmin, hmono, hub⟩ :=
    alg2_rate_and_upperBound hg p r Qtilde ε x₀Init hP.le hσ hϖ₀ hδ hξ T₁ T₃ hPos hB
  refine ⟨hx₀', ?_, fun n ↦ ⟨hx' n, hwx n⟩, hPos, ?_, hmin, hmono, hub⟩
  · have hsr := statRate_alg2LargeLoop_monotone g p hP.le hσ Qtilde ε x₀Init
      (fun n ↦ by have := hQ n; omega) hx₀ hPosStat (Nat.zero_le T₁)
    dsimp only at hsr; rwa [alg2LargeLoop_zero] at hsr
  · dsimp only [res, x₀'] at hPos ⊢; rw [alg2_def] at hPos ⊢
    exact frobeniusNormSq_zfBeamformer hP.le hPos

/-- Combined two-timescale finite termination of Algorithm 2 (lines 5 and 17): for every `0 < ε`,
both `alg2LargeLoop` and `alg2SmallLoop` terminate at finite iterations `(T₁, T₃)` with `1 ≤ T₃`,
satisfying all feasibility, equal-rate, and upper-bound guarantees. -/
theorem alg2_terminates {N K : ℕ} [NeZero K] {g : PassGeometry N K} (hg : g.IsValid)
    (p : ChannelParams N K) (r : PathRealization N K p.numPaths) (Qtilde : Fin N → ℕ)
    {ε : ℝ} (hε : 0 < ε) (x₀Init : Fin N → ℝ) {P σsq ϖ₀ δ ξ : ℝ} (hP : 0 < P) (hσ : 0 < σsq)
    (hϖ₀ : 0 ≤ ϖ₀) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) (hQ : ∀ n, 2 ≤ Qtilde n)
    (hx₀ : ∀ n, x₀Init n ∈ largeGrid g Qtilde n)
    (hPosStat : ∀ x : Fin N → ℝ, (∀ m, x m ∈ largeGrid g Qtilde m) →
      ∀ n, (statGramExcept g p x n).PosDef)
    (hPosAll : ∀ x₀ : Fin N → ℝ, (∀ n, x₀ n ∈ largeGrid g Qtilde n) →
      (zfGram (channelMatrix p r x₀ x₀)).PosDef)
    (hB : ∀ k : Fin K, 0 < l1PathBound p r k) :
    ∃ T₁ T₃ : ℕ, 1 ≤ T₃ ∧
      (alg2LargeState g p Qtilde ε x₀Init T₁).2 = true ∧
      (let x₀' := alg2LargeLoop g p Qtilde ε x₀Init T₁
      let res := alg2 g p r Qtilde ε x₀Init P σsq ϖ₀ δ ξ T₁ T₃
      (alg2SmallState g p r x₀' P σsq ϖ₀ δ ξ ε T₃).2 = true ∧
      Robj p r x₀' P σsq res.1 -
        Robj p r x₀' P σsq (alg2SmallLoop g p r x₀' P σsq ϖ₀ δ ξ ε (T₃ - 1)).ofLp < ε ∧
      (∀ n, x₀' n ∈ largeRegion g n) ∧ statRate g p P σsq x₀Init ≤ statRate g p P σsq x₀' ∧
      (∀ n, res.1 n ∈ smallRegion g x₀' n ∧ res.1 n ∈ Set.Icc 0 g.sx) ∧
      (zfGram (channelMatrix p r x₀' res.1)).PosDef ∧ frobeniusNormSq res.2 = P ∧
      minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq =
        zfRate P σsq (channelMatrix p r x₀' res.1) ∧
      Robj p r x₀' P σsq x₀' ≤ minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq ∧
      minAchievableRate (channelMatrix p r x₀' res.1) res.2 σsq ≤
        rateUpperBound P σsq (l1PathBound p r)) := by
  have hg' := hg; rw [PassGeometry.isValid_def] at hg'
  have hQ1 : ∀ n, 1 ≤ Qtilde n := fun n ↦ by have := hQ n; omega
  obtain ⟨T₁, hT₁_stop, _⟩ := alg2LargeLoop_terminates g p Qtilde hε x₀Init hQ1 hx₀ hPosStat
  let x₀' := alg2LargeLoop g p Qtilde ε x₀Init T₁
  have hPos₀ : (zfGram (channelMatrix p r x₀' x₀')).PosDef :=
    hPosAll x₀' (alg2LargeLoop_mem_largeGrid g p Qtilde ε x₀Init hQ1 hx₀ T₁)
  obtain ⟨T₃, hT₃_ge, hT₃_stop, hT₃_lt, _⟩ := alg2SmallLoop_terminates p r x₀'
    (fun m ↦ (hg'.2.2.2.1 m).1) hP hσ hϖ₀ hδ hξ hε hPos₀ hB
  obtain ⟨hx₀', hsr, hx', hPos, hfn, hmin, hmono, hub⟩ :=
    alg2_end_to_end hg p r Qtilde ε x₀Init hP hσ hϖ₀ hδ hξ T₁ T₃ hQ hx₀ hPosStat hPos₀ hB
  exact ⟨T₁, T₃, hT₃_ge, hT₁_stop, hT₃_stop, by simpa [alg2_def] using hT₃_lt,
    hx₀', hsr, hx', hPos, hfn, hmin, hmono, hub⟩

end Papers.arxiv_2610_30670

end

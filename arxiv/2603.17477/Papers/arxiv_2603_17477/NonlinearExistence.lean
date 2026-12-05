module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17477.ConsistencyAndError
public import Papers.arxiv_2603_17477.CrankNicolsonConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Implicit Step Solvability and Multi-Step Spin-Wave Convergence Witnesses

This module establishes Banach fixed-point unique solvability for the three nonlinear implicit
comparison time-stepping schemes studied in `arXiv:2603.17477v1` — the implicit-`g`
Helmholtz-stabilized Crank–Nicolson scheme, the midpoint Crank–Nicolson scheme, and the
trapezoidal Crank–Nicolson scheme — under parabolic CFL conditions, and instantiates both multi-step
convergence theorems (`implicitGStabilized_fixedMesh_spinWave_convergence` and
`trapezoidalCN_convergence_h1_l2_of_cfl`) as well as the second-order midpoint local truncation
error bound on genuine non-constant unsteady `spinWaveMag1D` trajectories, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17477.existsUnique_isImplicitGStabilizedStep_periodic1D`,
  `Papers.arxiv_2603_17477.exists_implicitGStabilized_spinWave_convergence`:
  unique CFL solvability of `IsImplicitGStabilizedStep` on `ZMod N` and unconditional multi-step
  `O(dt + h^2)` discrete-`L^2_h` convergence of an explicit unit-sphere trajectory starting from
  `samplePeriodicMag1D N spinWaveMag1D 0`.
* `Papers.arxiv_2603_17477.existsUnique_isMidpointCNStep1D_of_cfl`,
  `Papers.arxiv_2603_17477.exists_midpointCN_spinWave_trajectory`,
  `Papers.arxiv_2603_17477.midpointCNLocalTruncation1D_spinWave_witness`:
  unique CFL solvability of `IsMidpointCNStep1D`, existence of an infinite unit-sphere
  Dirichlet-energy-conserving trajectory from `samplePeriodicMag1D N spinWaveMag1D 0`, and
  intended-domain `O(dt^2 + h^2)` local truncation error witness on `spinWaveMag1D`.
* `Papers.arxiv_2603_17477.existsUnique_isTrapezoidalCNStep1D_of_bound`,
  `Papers.arxiv_2603_17477.trapezoidalCN_spinWave_convergence_witness`:
  unique CFL solvability of `IsTrapezoidalCNStep1D` and simultaneous satisfaction of all
  hypotheses and `O(dt^2 + h^2)` `H^1_h`/`L^2_h` conclusions of
  `trapezoidalCN_convergence_h1_l2_of_cfl` on `spinWaveMag1D` with `2 ≤ n` non-trivial steps.

## Source correspondence

* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`):
  Section 3, Remark 2 (`\label{eq-6}`, lines 599–808) and Section 3.1/3.3
  (`\label{eq-im}`, lines 861–865, 1052–1060).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17477

open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### Part 1: Pointwise Cayley & Cramer Lipschitz Estimates -/

private lemma norm_sub_of_isCNPrecessionStep {a₁ a₂ mCurr w₁ w₂ : MagVec} {dt B : ℝ}
    (hdt : 0 ≤ dt) (hB : ‖mCurr‖ ≤ B)
    (hw₁ : IsCNPrecessionStep a₁ dt mCurr w₁) (hw₂ : IsCNPrecessionStep a₂ dt mCurr w₂) :
    ‖w₁ - w₂‖ ≤ dt * B * ‖a₁ - a₂‖ := by
  have hB_nn : 0 ≤ B := (norm_nonneg mCurr).trans hB
  have hw₂_norm : ‖w₂‖ ≤ B := (norm_eq_of_isCNPrecessionStep hw₂).trans_le hB
  have hdiff : w₁ - w₂ = -(dt / 2) • (magCross (w₁ - w₂) a₁ + magCross (w₂ + mCurr) (a₁ - a₂)) := by
    have h₁ := hw₁; rw [isCNPrecessionStep_def] at h₁
    have h₂ := hw₂; rw [isCNPrecessionStep_def] at h₂
    calc w₁ - w₂
        = (w₁ - mCurr) - (w₂ - mCurr) := (sub_sub_sub_cancel_right w₁ w₂ mCurr).symm
      _ = -dt • magCross ((1 / 2 : ℝ) • (w₁ + mCurr)) a₁ -
            (-dt • magCross ((1 / 2 : ℝ) • (w₂ + mCurr)) a₂) := by rw [h₁, h₂]
      _ = -(dt / 2) • (magCross (w₁ + mCurr) a₁ - magCross (w₂ + mCurr) a₂) := by
          ext c
          simp only [PiLp.sub_apply, PiLp.smul_apply, magCross_smul_left, smul_eq_mul]
          ring
      _ = -(dt / 2) • (magCross (w₁ - w₂) a₁ + magCross (w₂ + mCurr) (a₁ - a₂)) := by
          rw [show w₁ + mCurr = (w₁ - w₂) + (w₂ + mCurr) by abel, magCross_add_left,
            magCross_sub_right]
          congr 1; abel
  have hin : ‖w₁ - w₂‖ ^ 2 ≤ ‖w₁ - w₂‖ * (dt * B * ‖a₁ - a₂‖) := by
    have h1 : ⟪w₁ - w₂, w₁ - w₂⟫_ℝ =
        -(dt / 2) * ⟪w₁ - w₂, magCross (w₂ + mCurr) (a₁ - a₂)⟫_ℝ := by
      nth_rw 2 [hdiff]
      rw [neg_smul, inner_neg_right, real_inner_smul_right, inner_add_right,
        inner_self_magCross_left, zero_add, neg_mul]
    rw [real_inner_self_eq_norm_sq] at h1
    have hsum_le : ‖w₂ + mCurr‖ ≤ 2 * B := (norm_add_le w₂ mCurr).trans (by linarith)
    have hcr : ‖magCross (w₂ + mCurr) (a₁ - a₂)‖ ≤ 2 * B * ‖a₁ - a₂‖ :=
      (norm_magCross_le _ _).trans (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))
    have hcs : |⟪w₁ - w₂, magCross (w₂ + mCurr) (a₁ - a₂)⟫_ℝ| ≤
        ‖w₁ - w₂‖ * (2 * B * ‖a₁ - a₂‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hcr (norm_nonneg _))
    have hneg := (neg_le_abs _).trans hcs
    have hm := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ dt / 2)
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (w₁ - w₂)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hin) hpos

private lemma toLp_cramerSolve_eq {v b x : MagVec}
    (hx : WithLp.ofLp x = cramerSolve (v 0) (v 1) (v 2) (WithLp.ofLp b)) :
    x + magCross x v = b := by
  have hv : magVecOf (v 0) (v 1) (v 2) = v := by ext c; fin_cases c <;> simp [magVecOf_def]
  have hmul : step3CoeffMatrix (v 0) (v 1) (v 2) *ᵥ WithLp.ofLp x = WithLp.ofLp b :=
    (step3CoeffMatrix_mulVec_eq_iff (v 0) (v 1) (v 2) (WithLp.ofLp x) (WithLp.ofLp b)).mpr hx
  have h2 := congrArg (WithLp.toLp 2) hmul
  rwa [step3CoeffMatrix_eq_one_add_crossSkewMatrix, hv, Matrix.add_mulVec, Matrix.one_mulVec,
    WithLp.toLp_add, WithLp.toLp_ofLp, WithLp.toLp_ofLp, toLp_crossSkewMatrix_mulVec] at h2

private lemma norm_toLp_cramerSolve_sub_le (v₁ v₂ b : MagVec) :
    ‖(WithLp.toLp 2 (cramerSolve (v₁ 0) (v₁ 1) (v₁ 2) (WithLp.ofLp b)) : MagVec) -
        WithLp.toLp 2 (cramerSolve (v₂ 0) (v₂ 1) (v₂ 2) (WithLp.ofLp b))‖ ≤
      ‖b‖ * ‖v₁ - v₂‖ := by
  let x₁ : MagVec := WithLp.toLp 2 (cramerSolve (v₁ 0) (v₁ 1) (v₁ 2) (WithLp.ofLp b))
  let x₂ : MagVec := WithLp.toLp 2 (cramerSolve (v₂ 0) (v₂ 1) (v₂ 2) (WithLp.ofLp b))
  have hx₁ : x₁ + magCross x₁ v₁ = b := toLp_cramerSolve_eq rfl
  have hx₂ : x₂ + magCross x₂ v₂ = b := toLp_cramerSolve_eq rfl
  have hx₂_le : ‖x₂‖ ≤ ‖b‖ := by
    simpa only [WithLp.toLp_ofLp] using
      norm_toLp_cramerSolve_le (v₂ 0) (v₂ 1) (v₂ 2) (WithLp.ofLp b)
  have hdiff : (x₁ - x₂) + magCross (x₁ - x₂) v₁ = -magCross x₂ (v₁ - v₂) := by
    have hsub : (x₁ + magCross x₁ v₁) - (x₂ + magCross x₂ v₂) = 0 := by rw [hx₁, hx₂, sub_self]
    have hlin : magCross x₁ v₁ - magCross x₂ v₂ =
        magCross (x₁ - x₂) v₁ + magCross x₂ (v₁ - v₂) := by
      rw [magCross_sub_left, magCross_sub_right]; abel
    ext c; have hc := congrArg (fun u : MagVec ↦ u c) hsub
    have hl := congrArg (fun u : MagVec ↦ u c) hlin
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hc hl ⊢
    linarith
  have hin : ‖x₁ - x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * (‖b‖ * ‖v₁ - v₂‖) := by
    have h1 : ⟪x₁ - x₂, (x₁ - x₂) + magCross (x₁ - x₂) v₁⟫_ℝ =
        ⟪x₁ - x₂, -magCross x₂ (v₁ - v₂)⟫_ℝ := congrArg (⟪x₁ - x₂, ·⟫_ℝ) hdiff
    rw [inner_add_right, inner_self_magCross_left, add_zero, real_inner_self_eq_norm_sq,
      inner_neg_right] at h1
    have hcr : ‖magCross x₂ (v₁ - v₂)‖ ≤ ‖b‖ * ‖v₁ - v₂‖ :=
      (norm_magCross_le _ _).trans (mul_le_mul_of_nonneg_right hx₂_le (norm_nonneg _))
    have hcs1 : |⟪x₁ - x₂, magCross x₂ (v₁ - v₂)⟫_ℝ| ≤ ‖x₁ - x₂‖ * (‖b‖ * ‖v₁ - v₂‖) :=
      (abs_real_inner_le_norm (x₁ - x₂) _).trans
        (mul_le_mul_of_nonneg_left hcr (norm_nonneg (x₁ - x₂)))
    have hcs : -⟪x₁ - x₂, magCross x₂ (v₁ - v₂)⟫_ℝ ≤ ‖x₁ - x₂‖ * (‖b‖ * ‖v₁ - v₂‖) :=
      (neg_le_abs _).trans hcs1
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hin) hpos

/-! ### Part 2: Implicit-`g` Stabilized Crank–Nicolson Solvability & Spin-Wave Trajectory -/

/-- Unique solvability of the nonlinear implicit-`g` Helmholtz-stabilized Crank–Nicolson step on
`ZMod N` (`h = 1 / N`) when `‖mCurr i‖ ≤ B_m` and `dt * B_m * (4 / h^2) < 1`. -/
theorem existsUnique_isImplicitGStabilizedStep_periodic1D (N : ℕ) [NeZero N]
    {dt B_m : ℝ} (hdt : 0 ≤ dt) (hBm : 0 ≤ B_m) {mCurr : GridMagField (ZMod N)}
    (hm : ∀ i, ‖mCurr i‖ ≤ B_m)
    (hcfl : dt * B_m * (4 / (1 / (N : ℝ)) ^ 2) < 1) :
    ∃! mNext : GridMagField (ZMod N),
      IsImplicitGStabilizedStep (periodicFDLaplacian1D N (1 / (N : ℝ))) dt mCurr mNext := by
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let Δh := periodicFDLaplacian1D N h
  let X := WithLp 2 (GridMagField (ZMod N))
  let Φ : X → X := fun u ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2
    (cayleyPrecessionMatrix (dt / 2)
      (gridLaplacianMag Δh (gridHelmholtzMag Δh dt u.ofLp) i) *ᵥ WithLp.ofLp (mCurr i))
  have hΦ_step : ∀ u : X, ∀ i : ZMod N,
      IsCNPrecessionStep (gridLaplacianMag Δh (gridHelmholtzMag Δh dt u.ofLp) i) dt
        (mCurr i) ((Φ u).ofLp i) := fun u i ↦ by
    rw [isCNPrecessionStep_iff_cayley]
  have hfix_iff : ∀ mNext : GridMagField (ZMod N),
      IsImplicitGStabilizedStep Δh dt mCurr mNext ↔ Φ (WithLp.toLp 2 mNext) = WithLp.toLp 2 mNext :=
    fun mNext ↦ by
      rw [isImplicitGStabilizedStep_def, isUndampedStabilizedCNStep_def]
      refine ⟨fun hs ↦ ?_, fun hf i ↦ ?_⟩
      · apply WithLp.ofLp_injective 2; ext i c
        have hc := (isCNPrecessionStep_iff_cayley _ dt (mCurr i) (mNext i)).mp (hs i)
        have h2 := congrArg (WithLp.toLp 2) hc
        rw [WithLp.toLp_ofLp] at h2
        exact (congrArg (fun v : MagVec ↦ v c) h2).symm
      · have hcn := hΦ_step (WithLp.toLp 2 mNext) i
        rw [WithLp.ofLp_toLp] at hcn
        have heq : (Φ (WithLp.toLp 2 mNext)).ofLp = mNext := by
          simpa only [WithLp.ofLp_toLp] using congrArg WithLp.ofLp hf
        rwa [heq] at hcn
  let K_real : ℝ := dt * B_m * (4 / h ^ 2)
  have hK_nn : 0 ≤ K_real := by positivity
  let K : ℝ≥0 := ⟨K_real, hK_nn⟩
  have hK_lt : K < 1 := by exact_mod_cast hcfl
  have hnorm_rel : ∀ v : GridMagField (ZMod N),
      discreteMagL2Norm h v = Real.sqrt h * ‖(WithLp.toLp 2 v : X)‖ := fun v ↦ by
    rw [discreteMagL2Norm_def, discreteMagL2Sq_def, Real.sqrt_mul hh_pos.le]
    congr 1
    rw [PiLp.norm_eq_of_L2]
  have hcontr : ContractingWith K Φ := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    let a₁ := gridLaplacianMag Δh (gridHelmholtzMag Δh dt u₁.ofLp)
    let a₂ := gridLaplacianMag Δh (gridHelmholtzMag Δh dt u₂.ofLp)
    have hpt : ∀ i : ZMod N, ‖(Φ u₁).ofLp i - (Φ u₂).ofLp i‖ ≤ dt * B_m * ‖a₁ i - a₂ i‖ :=
      fun i ↦ norm_sub_of_isCNPrecessionStep hdt (hm i) (hΦ_step u₁ i) (hΦ_step u₂ i)
    have hl2_w : discreteMagL2Norm h ((Φ u₁).ofLp - (Φ u₂).ofLp) ≤
        dt * B_m * discreteMagL2Norm h (a₁ - a₂) := by
      have hsq : discreteMagL2Sq h ((Φ u₁).ofLp - (Φ u₂).ofLp) ≤
          (dt * B_m) ^ 2 * discreteMagL2Sq h (a₁ - a₂) := by
        rw [discreteMagL2Sq_def, discreteMagL2Sq_def, mul_left_comm ((dt * B_m) ^ 2) h _]
        refine mul_le_mul_of_nonneg_left ?_ hh_pos.le
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2
        simpa only [Pi.sub_apply, mul_pow] using h1
      rw [discreteMagL2Norm_def, discreteMagL2Norm_def]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have ha_diff : a₁ - a₂ =
        gridLaplacianMag Δh (gridHelmholtzMag Δh dt (u₁.ofLp - u₂.ofLp)) := by
      rw [← gridLaplacianMag_sub, ← gridHelmholtzMag_sub Δh dt]
    have hlap := discreteMagL2Norm_gridLaplacianMag_gridHelmholtzMag_periodic1D_le
      hh_pos hh_pos hdt (u₁.ofLp - u₂.ofLp)
    have hcomb : discreteMagL2Norm h ((Φ u₁).ofLp - (Φ u₂).ofLp) ≤
        K_real * discreteMagL2Norm h (u₁.ofLp - u₂.ofLp) := by
      rw [ha_diff] at hl2_w
      exact hl2_w.trans ((mul_le_mul_of_nonneg_left hlap (by positivity)).trans_eq (by
        dsimp [K_real]; ring))
    have hsub_toLp : ∀ p q : X, WithLp.toLp 2 (p.ofLp - q.ofLp) = p - q := fun _ _ ↦ rfl
    rw [hnorm_rel, hnorm_rel, hsub_toLp, hsub_toLp] at hcomb
    have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
    have hK_eq : (K : ℝ) = K_real := rfl
    have hdiv : Real.sqrt h * ‖Φ u₁ - Φ u₂‖ ≤ Real.sqrt h * ((K : ℝ) * ‖u₁ - u₂‖) := by
      rw [hK_eq]; simpa only [mul_left_comm K_real (Real.sqrt h)] using hcomb
    exact le_of_mul_le_mul_left hdiv hsh
  let uFix : X := ContractingWith.fixedPoint Φ hcontr
  refine ⟨uFix.ofLp, (hfix_iff uFix.ofLp).mpr ?_, fun m' hm' ↦ ?_⟩
  · simpa only [WithLp.toLp_ofLp] using hcontr.fixedPoint_isFixedPt.eq
  · have hfp := hcontr.fixedPoint_unique ((hfix_iff m').mp hm')
    exact congrArg WithLp.ofLp hfp

/-- **Unconditional multi-step `O(dt + h^2)` convergence witness for `IsImplicitGStabilizedStep`
on `spinWaveMag1D`**: under `dt * (8 / (1 / N)^2 + 1) ≤ 1 / 2`, there exists an explicit
unit-sphere trajectory `m : ℕ → GridMagField (ZMod N)` starting from
`samplePeriodicMag1D N spinWaveMag1D 0` that satisfies `IsImplicitGStabilizedStep` at every step
and obeys the quantitative `O(dt + h^2)` discrete-`L^2_h` error bound. -/
theorem exists_implicitGStabilized_spinWave_convergence :
    ∃ C_time ≥ 0, ∃ C_space ≥ 0,
      ∀ (N : ℕ) [NeZero N] (dt T : ℝ) (n : ℕ),
        0 < dt → (n : ℝ) * dt ≤ T →
        dt * (8 / (1 / (N : ℝ)) ^ 2 + 1) ≤ 1 / 2 →
        ∃ m : ℕ → GridMagField (ZMod N),
          m 0 = samplePeriodicMag1D N spinWaveMag1D 0 ∧
          (∀ k, IsImplicitGStabilizedStep
            (periodicFDLaplacian1D N (1 / (N : ℝ))) dt (m k) (m (k + 1))) ∧
          (∀ k i, ‖m k i‖ = 1) ∧
          discreteMagL2Norm (1 / (N : ℝ))
              (m n - samplePeriodicMag1D N spinWaveMag1D ((n : ℝ) * dt)) ≤
            (2 * T * Real.exp ((8 / (1 / (N : ℝ)) ^ 2) * T)) *
              (C_time * dt + C_space * (1 / (N : ℝ)) ^ 2) := by
  classical
  obtain ⟨C_time, hCt, C_space, hCs, hconv⟩ := implicitGStabilized_fixedMesh_spinWave_convergence
  refine ⟨C_time, hCt, C_space, hCs, fun N _ dt T n hdt hT hcfl ↦ ?_⟩
  have hcfl1 : dt * 1 * (4 / (1 / (N : ℝ)) ^ 2) < 1 := by
    have hh2_nn : 0 ≤ dt * (4 / (1 / (N : ℝ)) ^ 2) := by positivity
    have hexp : dt * (8 / (1 / (N : ℝ)) ^ 2 + 1) =
        2 * (dt * (4 / (1 / (N : ℝ)) ^ 2)) + dt := by ring
    linarith
  let stepFn : { u : GridMagField (ZMod N) // ∀ i, ‖u i‖ = 1 } →
      { u : GridMagField (ZMod N) // ∀ i, ‖u i‖ = 1 } := fun u ↦
    let hex := existsUnique_isImplicitGStabilizedStep_periodic1D N hdt.le zero_le_one
      (fun i ↦ (u.2 i).le) hcfl1
    ⟨Classical.choose hex.exists, fun i ↦
      (norm_eq_of_isImplicitGStabilizedStep (Classical.choose_spec hex.exists) i).trans (u.2 i)⟩
  let u0 : { u : GridMagField (ZMod N) // ∀ i, ‖u i‖ = 1 } :=
    ⟨samplePeriodicMag1D N spinWaveMag1D 0, fun i ↦ norm_spinWaveMag1D _ 0⟩
  let m : ℕ → GridMagField (ZMod N) := fun k ↦ (stepFn^[k] u0).1
  have hm0 : m 0 = samplePeriodicMag1D N spinWaveMag1D 0 := rfl
  have hstep : ∀ k, IsImplicitGStabilizedStep
      (periodicFDLaplacian1D N (1 / (N : ℝ))) dt (m k) (m (k + 1)) := fun k ↦ by
    change IsImplicitGStabilizedStep _ dt (stepFn^[k] u0).1 (stepFn^[k + 1] u0).1
    rw [Function.iterate_succ_apply']
    exact Classical.choose_spec (existsUnique_isImplicitGStabilizedStep_periodic1D N hdt.le
      zero_le_one (fun i ↦ ((stepFn^[k] u0).2 i).le) hcfl1).exists
  have hnorm : ∀ k i, ‖m k i‖ = 1 := fun k i ↦ (stepFn^[k] u0).2 i
  exact ⟨m, hm0, hstep, hnorm, hconv N dt T n m hdt hT hcfl hm0 fun k _ ↦ hstep k⟩

/-! ### Part 3: Midpoint Crank–Nicolson Solvability & Energy-Conserving Spin-Wave Trajectory -/

/-- Unique solvability of the nonlinear 1D periodic midpoint Crank–Nicolson step when
`‖mCurr i‖ ≤ B_m` and `dt * B_m * (2 / h^2) < 1`. -/
theorem existsUnique_isMidpointCNStep1D_of_cfl (N : ℕ) [NeZero N] {h dt B_m : ℝ}
    (hh : 0 < h) (hdt : 0 ≤ dt) (hBm : 0 ≤ B_m) {mCurr : ZMod N → MagVec}
    (hm : ∀ i, ‖mCurr i‖ ≤ B_m) (hcfl : dt * B_m * (2 / h ^ 2) < 1) :
    ∃! mNext : ZMod N → MagVec, IsMidpointCNStep1D N h dt mCurr mNext := by
  let Φ : (ZMod N → MagVec) → (ZMod N → MagVec) := fun u i ↦
    WithLp.toLp 2 (cayleyPrecessionMatrix (dt / 2)
      (periodicMagLap1D N h ((1 / 2 : ℝ) • (u + mCurr)) i) *ᵥ WithLp.ofLp (mCurr i))
  have hΦ_step : ∀ u i,
      IsCNPrecessionStep (periodicMagLap1D N h ((1 / 2 : ℝ) • (u + mCurr)) i) dt
        (mCurr i) (Φ u i) := fun u i ↦ by rw [isCNPrecessionStep_iff_cayley]
  have hfix_iff : ∀ mNext, IsMidpointCNStep1D N h dt mCurr mNext ↔ Φ mNext = mNext :=
    fun mNext ↦ by
      refine ⟨fun hs ↦ funext fun i ↦ ?_, fun hf i ↦ ?_⟩
      · have hcn : IsCNPrecessionStep (periodicMagLap1D N h ((1 / 2 : ℝ) • (mNext + mCurr)) i)
            dt (mCurr i) (mNext i) := by
          rw [isCNPrecessionStep_def]
          exact hs i
        have hc := (isCNPrecessionStep_iff_cayley _ dt (mCurr i) (mNext i)).mp hcn
        exact ((WithLp.toLp_ofLp 2 (mNext i)).symm.trans (congrArg (WithLp.toLp 2) hc)).symm
      · have hcn := hΦ_step mNext i
        rw [hf] at hcn
        exact hcn
  let K_real : ℝ := dt * B_m * (2 / h ^ 2)
  let K : ℝ≥0 := ⟨K_real, by positivity⟩
  have hK_lt : K < 1 := by exact_mod_cast hcfl
  have hlap_sup : ∀ v : ZMod N → MagVec, ∀ i : ZMod N,
      ‖periodicMagLap1D N h v i‖ ≤ (4 / h ^ 2) * ‖v‖ := fun v i ↦ by
    rw [periodicMagLap1D_eq_stencil, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have htri : ‖v (i + 1) - (2 : ℝ) • v i + v (i - 1)‖ ≤ 4 * ‖v‖ := by
      have h1 := norm_add_le (v (i + 1) - (2 : ℝ) • v i) (v (i - 1))
      have h2 := norm_sub_le (v (i + 1)) ((2 : ℝ) • v i)
      have h3 : ‖(2 : ℝ) • v i‖ = 2 * ‖v i‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
      linarith [norm_le_pi_norm v (i + 1), norm_le_pi_norm v i, norm_le_pi_norm v (i - 1)]
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
  have hcontr : ContractingWith K Φ := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hpt := norm_sub_of_isCNPrecessionStep hdt (hm i) (hΦ_step u₁ i) (hΦ_step u₂ i)
    have hlin : periodicMagLap1D N h ((1 / 2 : ℝ) • (u₁ + mCurr)) i -
        periodicMagLap1D N h ((1 / 2 : ℝ) • (u₂ + mCurr)) i =
        (1 / 2 : ℝ) • periodicMagLap1D N h (u₁ - u₂) i := by
      have heq : (1 / 2 : ℝ) • (u₁ + mCurr) =
          (1 / 2 : ℝ) • (u₁ - u₂) + (1 / 2 : ℝ) • (u₂ + mCurr) := by
        ext j c; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq, periodicMagLap1D_add, add_sub_cancel_right, periodicMagLap1D_smul]
    rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hpt
    have hl := hlap_sup (u₁ - u₂) i
    calc ‖(Φ u₁ - Φ u₂) i‖
        ≤ dt * B_m * ((1 / 2 : ℝ) * ((4 / h ^ 2) * ‖u₁ - u₂‖)) :=
          hpt.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity))
      _ = (K : ℝ) * ‖u₁ - u₂‖ := by
          have hK_eq : (K : ℝ) = K_real := rfl
          rw [hK_eq]; dsimp [K_real]; ring
  refine ⟨ContractingWith.fixedPoint Φ hcontr,
    (hfix_iff _).mpr hcontr.fixedPoint_isFixedPt.eq,
    fun m' hm' ↦ hcontr.fixedPoint_unique ((hfix_iff m').mp hm')⟩

/-- Existence of an infinite unit-sphere trajectory of the nonlinear midpoint Crank–Nicolson scheme
starting from the non-constant wave `samplePeriodicMag1D N spinWaveMag1D 0` and conserving
`discreteDirichletEnergy1D` at every time step under `dt * (2 / h^2) < 1`. -/
theorem exists_midpointCN_spinWave_trajectory (N : ℕ) [NeZero N] {dt : ℝ}
    (hdt : 0 < dt) (hcfl : dt * (2 / (1 / (N : ℝ)) ^ 2) < 1) :
    let h : ℝ := 1 / (N : ℝ)
    ∃ m : ℕ → ZMod N → MagVec,
      m 0 = samplePeriodicMag1D N spinWaveMag1D 0 ∧
      (∀ k, IsMidpointCNStep1D N h dt (m k) (m (k + 1))) ∧
      (∀ k i, ‖m k i‖ = 1) ∧
      (∀ k, discreteDirichletEnergy1D N h (m k) = discreteDirichletEnergy1D N h (m 0)) := by
  classical
  intro h
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hcfl1 : dt * 1 * (2 / h ^ 2) < 1 := by simpa only [mul_one] using hcfl
  let stepFn : { u : ZMod N → MagVec // ∀ i, ‖u i‖ = 1 } →
      { u : ZMod N → MagVec // ∀ i, ‖u i‖ = 1 } := fun u ↦
    let hex := existsUnique_isMidpointCNStep1D_of_cfl N hh_pos hdt.le zero_le_one
      (fun i ↦ (u.2 i).le) hcfl1
    ⟨Classical.choose hex.exists, fun i ↦
      (norm_eq_of_isMidpointCNStep1D (Classical.choose_spec hex.exists) i).trans (u.2 i)⟩
  let u0 : { u : ZMod N → MagVec // ∀ i, ‖u i‖ = 1 } :=
    ⟨samplePeriodicMag1D N spinWaveMag1D 0, fun i ↦ norm_spinWaveMag1D _ 0⟩
  let m : ℕ → ZMod N → MagVec := fun k ↦ (stepFn^[k] u0).1
  have hstep : ∀ k, IsMidpointCNStep1D N h dt (m k) (m (k + 1)) := fun k ↦ by
    change IsMidpointCNStep1D N h dt (stepFn^[k] u0).1 (stepFn^[k + 1] u0).1
    rw [Function.iterate_succ_apply']
    exact Classical.choose_spec (existsUnique_isMidpointCNStep1D_of_cfl N hh_pos hdt.le
      zero_le_one (fun i ↦ ((stepFn^[k] u0).2 i).le) hcfl1).exists
  refine ⟨m, rfl, hstep, fun k i ↦ (stepFn^[k] u0).2 i, fun k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (discreteDirichletEnergy1D_conserved_of_isMidpointCNStep1D hh_pos.ne' hdt.ne'
      (hstep k)).trans ih

/-! ### Part 4: Trapezoidal Crank–Nicolson Solvability & Multi-Step Spin-Wave Witness -/

/-- Unique solvability of the nonlinear 1D periodic trapezoidal Crank–Nicolson step when the
explicit right-hand side `b_i = mCurr_i - (dt / 2) • (mCurr_i × Δ_h mCurr_i)` satisfies
`‖b_i‖ ≤ B_b` and `B_b * (dt / h^2) < 1`. -/
theorem existsUnique_isTrapezoidalCNStep1D_of_bound (N : ℕ) [NeZero N] {h dt B_b : ℝ}
    (hh : 0 < h) (hdt : 0 ≤ dt) (hBb : 0 ≤ B_b) {mCurr : ZMod N → MagVec}
    (hb : ∀ i : ZMod N,
      ‖mCurr i - (dt / 2) • magCross (mCurr i) (periodicMagLap1D N h mCurr i)‖ ≤ B_b)
    (hcfl : B_b * (dt / h ^ 2) < 1) :
    ∃! mNext : ZMod N → MagVec, IsTrapezoidalCNStep1D N h dt mCurr mNext := by
  let b : ZMod N → MagVec := fun i ↦
    mCurr i - (dt / 2) • magCross (mCurr i) (periodicMagLap1D N h mCurr i)
  let vOf : (ZMod N → MagVec) → ZMod N → MagVec := fun u i ↦
    (dt / 2) • tildeMagLap1D N h u i
  let Φ : (ZMod N → MagVec) → (ZMod N → MagVec) := fun u i ↦
    WithLp.toLp 2 (cramerSolve (vOf u i 0) (vOf u i 1) (vOf u i 2) (WithLp.ofLp (b i)))
  have hv_comp : ∀ u i c, vOf u i c = (dt / 2) * tildeScalarLap1D N h (fun j ↦ u j c) i :=
    fun u i c ↦ by simp only [vOf, PiLp.smul_apply, smul_eq_mul, tildeMagLap1D_apply]
  have hfix_iff : ∀ mNext, IsTrapezoidalCNStep1D N h dt mCurr mNext ↔ Φ mNext = mNext :=
    fun mNext ↦ by
      rw [isTrapezoidalCNStep1D_iff_cramerSolve]
      refine ⟨fun hs ↦ funext fun i ↦ ?_, fun hf i ↦ ?_⟩
      · dsimp [Φ]
        rw [hv_comp, hv_comp, hv_comp, ← hs i, WithLp.toLp_ofLp]
      · have h1 := congrArg (fun f : ZMod N → MagVec ↦ WithLp.ofLp (f i)) hf
        dsimp [Φ] at h1
        rw [WithLp.ofLp_toLp, hv_comp, hv_comp, hv_comp] at h1
        exact h1.symm
  let K_real : ℝ := B_b * (dt / h ^ 2)
  let K : ℝ≥0 := ⟨K_real, by positivity⟩
  have hK_lt : K < 1 := by exact_mod_cast hcfl
  have hcontr : ContractingWith K Φ := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hpt := (norm_toLp_cramerSolve_sub_le (vOf u₁ i) (vOf u₂ i) (b i)).trans
      (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))
    have hv_diff : ‖vOf u₁ i - vOf u₂ i‖ ≤ (dt / h ^ 2) * ‖u₁ - u₂‖ := by
      have hlin : vOf u₁ i - vOf u₂ i =
          (dt / (2 * h ^ 2)) • ((u₁ (i - 1) - u₂ (i - 1)) + (u₁ (i + 1) - u₂ (i + 1))) := by
        ext c
        simp only [vOf, tildeMagLap1D_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
          smul_eq_mul]
        ring
      rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hm1 : ‖u₁ (i - 1) - u₂ (i - 1)‖ ≤ ‖u₁ - u₂‖ := by
        simpa only [Pi.sub_apply] using norm_le_pi_norm (u₁ - u₂) (i - 1)
      have hp1 : ‖u₁ (i + 1) - u₂ (i + 1)‖ ≤ ‖u₁ - u₂‖ := by
        simpa only [Pi.sub_apply] using norm_le_pi_norm (u₁ - u₂) (i + 1)
      have htri : ‖(u₁ (i - 1) - u₂ (i - 1)) + (u₁ (i + 1) - u₂ (i + 1))‖ ≤ 2 * ‖u₁ - u₂‖ :=
        (norm_add_le _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
    calc ‖(Φ u₁ - Φ u₂) i‖
        ≤ B_b * ((dt / h ^ 2) * ‖u₁ - u₂‖) :=
          hpt.trans (mul_le_mul_of_nonneg_left hv_diff hBb)
      _ = (K : ℝ) * ‖u₁ - u₂‖ := by
          have hK_eq : (K : ℝ) = K_real := rfl
          rw [hK_eq]; dsimp [K_real]; ring
  refine ⟨ContractingWith.fixedPoint Φ hcontr,
    (hfix_iff _).mpr hcontr.fixedPoint_isFixedPt.eq,
    fun m' hm' ↦ hcontr.fixedPoint_unique ((hfix_iff m').mp hm')⟩

/-! #### Exact Planar Fourier-Mode Calculus on `ZMod N` for `spinWaveMag1D` -/

private noncomputable def planarWave (N : ℕ) (φ A B : ℝ) (i : ZMod N) : MagVec :=
  let θ := 2 * Real.pi * ((i.val : ℝ) / (N : ℝ)) + φ
  magVecOf (A * Real.cos θ - B * Real.sin θ) (A * Real.sin θ + B * Real.cos θ) 0

private lemma norm_sq_planarWave (N : ℕ) (φ A B : ℝ) (i : ZMod N) :
    ‖planarWave N φ A B i‖ ^ 2 = A ^ 2 + B ^ 2 := by
  dsimp [planarWave]; rw [norm_sq_magVecOf]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * ((i.val : ℝ) / (N : ℝ)) + φ)
  nlinarith

private lemma planarWave_add_phase (N : ℕ) (φ δ A B : ℝ) (i : ZMod N) :
    planarWave N (φ + δ) A B i =
      planarWave N φ (A * Real.cos δ - B * Real.sin δ) (A * Real.sin δ + B * Real.cos δ) i := by
  dsimp [planarWave]
  rw [show 2 * Real.pi * ((i.val : ℝ) / (N : ℝ)) + (φ + δ) =
      (2 * Real.pi * ((i.val : ℝ) / (N : ℝ)) + φ) + δ by ring]
  simp only [Real.cos_add, Real.sin_add]
  ext c; fin_cases c <;> simp <;> ring

private lemma planarWave_shift_succ (N : ℕ) [NeZero N] (φ A B : ℝ) (i : ZMod N) :
    planarWave N φ A B (i + 1) =
      let α := 2 * Real.pi * (1 / (N : ℝ))
      planarWave N φ (A * Real.cos α - B * Real.sin α) (A * Real.sin α + B * Real.cos α) i := by
  let u₀ : ℝ → ℝ := fun x ↦ A * Real.cos (2 * Real.pi * x + φ) - B * Real.sin (2 * Real.pi * x + φ)
  let u₁ : ℝ → ℝ := fun x ↦ A * Real.sin (2 * Real.pi * x + φ) + B * Real.cos (2 * Real.pi * x + φ)
  have hp₀ : ∀ x, u₀ (x + 1) = u₀ x := fun x ↦ by
    dsimp [u₀]; rw [show 2 * Real.pi * (x + 1) + φ = (2 * Real.pi * x + φ) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hp₁ : ∀ x, u₁ (x + 1) = u₁ x := fun x ↦ by
    dsimp [u₁]; rw [show 2 * Real.pi * (x + 1) + φ = (2 * Real.pi * x + φ) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift_fn : ∀ (u : ℝ → ℝ), (∀ x, u (x + 1) = u x) →
      u (((i + 1).val : ℝ) / (N : ℝ)) = u ((i.val : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := fun u hpu ↦ by
    have hi_lt : i.val < N := ZMod.val_lt i
    have hi_cast : ((i.val : ℕ) : ZMod N) = i := ZMod.natCast_zmod_val i
    by_cases hlt : i.val + 1 < N
    · have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod N) := by
        nth_rw 1 [← hi_cast]; rw [Nat.cast_add, Nat.cast_one]
      rw [h1, ZMod.val_natCast_of_lt hlt, Nat.cast_add, Nat.cast_one, add_div]
    · have heqN : i.val + 1 = N := by omega
      have h1 : i + 1 = 0 := by
        calc i + 1 = ((i.val + 1 : ℕ) : ZMod N) := by
                nth_rw 1 [← hi_cast]; rw [Nat.cast_add, Nat.cast_one]
          _ = (N : ZMod N) := by rw [heqN]
          _ = 0 := ZMod.natCast_self N
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have harg : (i.val : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 0 + 1 := by
        have hcast : (i.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heqN
        field_simp; linarith
      rw [h1, ZMod.val_zero, Nat.cast_zero, zero_div, harg, hpu 0]
  change magVecOf (u₀ (((i + 1).val : ℝ) / (N : ℝ))) (u₁ (((i + 1).val : ℝ) / (N : ℝ))) 0 = _
  rw [hshift_fn u₀ hp₀, hshift_fn u₁ hp₁]
  dsimp [u₀, u₁, planarWave]
  have hadd : 2 * Real.pi * ((i.val : ℝ) / (N : ℝ) + 1 / (N : ℝ)) + φ =
      (2 * Real.pi * ((i.val : ℝ) / (N : ℝ)) + φ) + 2 * Real.pi * (1 / (N : ℝ)) := by ring
  rw [hadd]; simp only [Real.cos_add, Real.sin_add]
  ext c; fin_cases c <;> simp <;> ring

private lemma planarWave_sub (N : ℕ) (φ A₁ B₁ A₂ B₂ : ℝ) (i : ZMod N) :
    planarWave N φ A₁ B₁ i - planarWave N φ A₂ B₂ i =
      planarWave N φ (A₁ - A₂) (B₁ - B₂) i := by
  dsimp [planarWave]
  ext c; fin_cases c <;> simp <;> ring

private lemma planarWave_add (N : ℕ) (φ A₁ B₁ A₂ B₂ : ℝ) (i : ZMod N) :
    planarWave N φ A₁ B₁ i + planarWave N φ A₂ B₂ i =
      planarWave N φ (A₁ + A₂) (B₁ + B₂) i := by
  dsimp [planarWave]
  ext c; fin_cases c <;> simp <;> ring

private lemma planarWave_smul (N : ℕ) (φ c A B : ℝ) (i : ZMod N) :
    c • planarWave N φ A B i = planarWave N φ (c * A) (c * B) i := by
  dsimp [planarWave]
  ext k; fin_cases k <;> simp <;> ring

private lemma norm_sq_planarWave_diff_le (N : ℕ) [NeZero N] (φ A B : ℝ) (i : ZMod N) :
    ‖planarWave N φ A B (i + 1) - planarWave N φ A B i‖ ^ 2 ≤
      (2 * Real.pi * (1 / (N : ℝ))) ^ 2 * (A ^ 2 + B ^ 2) := by
  let α := 2 * Real.pi * (1 / (N : ℝ))
  rw [planarWave_shift_succ, planarWave_sub, norm_sq_planarWave]
  have hexp : (A * Real.cos α - B * Real.sin α - A) ^ 2 +
      (A * Real.sin α + B * Real.cos α - B) ^ 2 =
      (A ^ 2 + B ^ 2) * ((Real.cos α - 1) ^ 2 + Real.sin α ^ 2) := by ring
  have htrig : (Real.cos α - 1) ^ 2 + Real.sin α ^ 2 = 2 * (1 - Real.cos α) := by
    have hcs := Real.cos_sq_add_sin_sq α; nlinarith
  have hcos : 2 * (1 - Real.cos α) ≤ α ^ 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
  rw [hexp, htrig, mul_comm]
  exact mul_le_mul_of_nonneg_right hcos (by positivity)

private lemma periodicMagH1Sq_planarWave_le (N : ℕ) [NeZero N] (φ A B : ℝ) :
    periodicMagH1Sq N (1 / (N : ℝ)) (planarWave N φ A B) ≤
      (1 + 4 * Real.pi ^ 2) * (A ^ 2 + B ^ 2) := by
  let h : ℝ := 1 / (N : ℝ)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hl2 : periodicMagL2Sq N h (planarWave N φ A B) = A ^ 2 + B ^ 2 := by
    rw [periodicMagL2Sq_def]
    simp_rw [norm_sq_planarWave]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, h]
    field_simp
  have hdir : discreteDirichletEnergy1D N h (planarWave N φ A B) ≤
      4 * Real.pi ^ 2 * (A ^ 2 + B ^ 2) := by
    rw [discreteDirichletEnergy1D_def]
    have hsum : ∑ i : ZMod N, ‖planarWave N φ A B (i + 1) - planarWave N φ A B i‖ ^ 2 ≤
        (N : ℝ) * ((2 * Real.pi * h) ^ 2 * (A ^ 2 + B ^ 2)) := by
      calc ∑ i : ZMod N, ‖planarWave N φ A B (i + 1) - planarWave N φ A B i‖ ^ 2
          ≤ ∑ _ : ZMod N, (2 * Real.pi * h) ^ 2 * (A ^ 2 + B ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ norm_sq_planarWave_diff_le N φ A B i
        _ = (N : ℝ) * ((2 * Real.pi * h) ^ 2 * (A ^ 2 + B ^ 2)) := by
            simp [ZMod.card]
    have hpos : 0 ≤ 1 / h := by dsimp [h]; positivity
    calc (1 / h) * ∑ i : ZMod N, ‖planarWave N φ A B (i + 1) - planarWave N φ A B i‖ ^ 2
        ≤ (1 / h) * ((N : ℝ) * ((2 * Real.pi * h) ^ 2 * (A ^ 2 + B ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum hpos
      _ = 4 * Real.pi ^ 2 * (A ^ 2 + B ^ 2) := by dsimp [h]; field_simp; ring
  rw [periodicMagH1Sq_def, hl2]; linarith

private lemma periodicMagLap1D_planarWave (N : ℕ) [NeZero N] (φ A B : ℝ) (i : ZMod N) :
    let h : ℝ := 1 / (N : ℝ)
    let μ := 2 * (1 - Real.cos (2 * Real.pi * h)) / h ^ 2
    periodicMagLap1D N h (planarWave N φ A B) i = (-μ) • planarWave N φ A B i := by
  intro h μ
  have hh_ne : h ≠ 0 := (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hpred : planarWave N φ A B (i - 1) =
      let α := 2 * Real.pi * h
      planarWave N φ (A * Real.cos α + B * Real.sin α) (-A * Real.sin α + B * Real.cos α) i := by
    let α := 2 * Real.pi * h
    have hs := planarWave_shift_succ N φ (A * Real.cos α + B * Real.sin α)
      (-A * Real.sin α + B * Real.cos α) (i - 1)
    rw [sub_add_cancel] at hs
    have hcs := Real.cos_sq_add_sin_sq α
    have hα_eq : 2 * Real.pi * (1 / (N : ℝ)) = α := rfl
    have hA : (A * Real.cos α + B * Real.sin α) * Real.cos α -
        (-A * Real.sin α + B * Real.cos α) * Real.sin α = A := by
      calc (A * Real.cos α + B * Real.sin α) * Real.cos α -
            (-A * Real.sin α + B * Real.cos α) * Real.sin α
          = A * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = A := by rw [hcs, mul_one]
    have hB : (A * Real.cos α + B * Real.sin α) * Real.sin α +
        (-A * Real.sin α + B * Real.cos α) * Real.cos α = B := by
      calc (A * Real.cos α + B * Real.sin α) * Real.sin α +
            (-A * Real.sin α + B * Real.cos α) * Real.cos α
          = B * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = B := by rw [hcs, mul_one]
    dsimp only at hs
    rw [hα_eq, hA, hB] at hs
    exact hs.symm
  rw [periodicMagLap1D_eq_stencil, planarWave_shift_succ, hpred]
  dsimp only
  rw [planarWave_smul (c := (2 : ℝ)), planarWave_sub, planarWave_add, planarWave_smul,
    planarWave_smul]
  congr 1 <;> (dsimp [μ, h]; field_simp; ring)

private lemma abs_cos_sub_quad_le {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  have hlow : 0 ≤ Real.cos x - (1 - x ^ 2 / 2) :=
    sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
  have hcos_half : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have hs := Real.sin_sq_eq_half_sub (x / 2)
    have h2x : 2 * (x / 2) = x := by ring
    rw [h2x] at hs; linarith
  have hsin_lb : x / 2 - (x / 2) ^ 3 / 6 ≤ Real.sin (x / 2) := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · exact (Real.sin_gt_sub_cube (half_pos hpos)).le
  have hlb_nn : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by nlinarith
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ hlb_nn hsin_lb 2
  have hupp : Real.cos x - (1 - x ^ 2 / 2) ≤ x ^ 4 / 24 := by
    rw [hcos_half]; nlinarith [pow_nonneg hx 6]
  rw [abs_of_nonneg hlow]; exact hupp

private lemma abs_sin_sub_id_le_cube {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin x - x| ≤ x ^ 3 / 6 := by
  have hle : Real.sin x ≤ x := Real.sin_le hx
  have hge : x - x ^ 3 / 6 ≤ Real.sin x := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · exact (Real.sin_gt_sub_cube hpos).le
  rw [abs_le]; constructor <;> linarith

private lemma residual_h1_algebra {dt h A B : ℝ}
    (hA : |A| ≤ (3 / 40 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2) +
      (8 / 25 : ℝ) * (Real.pi ^ 4 * h ^ 2))
    (hB : |B| ≤ (1 / 4 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2) +
      (16 / 25 : ℝ) * (Real.pi ^ 4 * h ^ 2)) :
    (1 + 4 * Real.pi ^ 2) * (A ^ 2 + B ^ 2) ≤
      ((64 * Real.pi ^ 6 + 1) * (dt ^ 2 + h ^ 2)) ^ 2 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1pi : 1 + 4 * Real.pi ^ 2 ≤ (32 / 5 : ℝ) ^ 2 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hA2 : A ^ 2 ≤ ((3 / 40 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2) +
      (8 / 25 : ℝ) * (Real.pi ^ 4 * h ^ 2)) ^ 2 := by
    rw [← sq_abs A]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hB2 : B ^ 2 ≤ ((1 / 4 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2) +
      (16 / 25 : ℝ) * (Real.pi ^ 4 * h ^ 2)) ^ 2 := by
    rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have hu : 0 ≤ (16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2 := by positivity
  have hv : 0 ≤ Real.pi ^ 4 * h ^ 2 := by positivity
  have hsq_sum : A ^ 2 + B ^ 2 ≤
      ((11 / 40 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2) +
        (3 / 4 : ℝ) * (Real.pi ^ 4 * h ^ 2)) ^ 2 := by
    nlinarith [mul_nonneg hu hv, sq_nonneg ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2),
      sq_nonneg (Real.pi ^ 4 * h ^ 2)]
  have hdt_c : (32 / 5 : ℝ) * ((11 / 40 : ℝ) * (16 / 5 : ℝ) ^ 3) ≤ 64 := by norm_num
  have hh_c : (32 / 5 : ℝ) * (3 / 4 : ℝ) ≤ 64 * Real.pi ^ 2 := by nlinarith [hpi]
  have h1 : (32 / 5 : ℝ) * ((11 / 40 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2)) ≤
      64 * Real.pi ^ 6 * dt ^ 2 :=
    calc (32 / 5 : ℝ) * ((11 / 40 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2))
        = ((32 / 5 : ℝ) * ((11 / 40 : ℝ) * (16 / 5 : ℝ) ^ 3)) * (Real.pi ^ 6 * dt ^ 2) := by ring
      _ ≤ 64 * (Real.pi ^ 6 * dt ^ 2) := mul_le_mul_of_nonneg_right hdt_c (by positivity)
      _ = 64 * Real.pi ^ 6 * dt ^ 2 := by ring
  have h2 : (32 / 5 : ℝ) * ((3 / 4 : ℝ) * (Real.pi ^ 4 * h ^ 2)) ≤ 64 * Real.pi ^ 6 * h ^ 2 :=
    calc (32 / 5 : ℝ) * ((3 / 4 : ℝ) * (Real.pi ^ 4 * h ^ 2))
        = ((32 / 5 : ℝ) * (3 / 4 : ℝ)) * (Real.pi ^ 4 * h ^ 2) := by ring
      _ ≤ (64 * Real.pi ^ 2) * (Real.pi ^ 4 * h ^ 2) :=
          mul_le_mul_of_nonneg_right hh_c (by positivity)
      _ = 64 * Real.pi ^ 6 * h ^ 2 := by ring
  have hlin_comb : (32 / 5 : ℝ) * ((11 / 40 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2) +
      (3 / 4 : ℝ) * (Real.pi ^ 4 * h ^ 2)) ≤ (64 * Real.pi ^ 6 + 1) * (dt ^ 2 + h ^ 2) := by
    linarith [sq_nonneg dt, sq_nonneg h]
  calc (1 + 4 * Real.pi ^ 2) * (A ^ 2 + B ^ 2)
      ≤ (32 / 5 : ℝ) ^ 2 * ((11 / 40 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2) +
          (3 / 4 : ℝ) * (Real.pi ^ 4 * h ^ 2)) ^ 2 :=
        mul_le_mul h1pi hsq_sum (by positivity) (by positivity)
    _ = ((32 / 5 : ℝ) * ((11 / 40 : ℝ) * ((16 * Real.pi ^ 2 / 5) ^ 3 * dt ^ 2) +
          (3 / 4 : ℝ) * (Real.pi ^ 4 * h ^ 2))) ^ 2 := by ring
    _ ≤ ((64 * Real.pi ^ 6 + 1) * (dt ^ 2 + h ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin_comb 2

private lemma spinWaveMag1D_trapezoidalCNResidual_h1Sq_le (N : ℕ) [NeZero N] {dt : ℝ}
    (hdt : 0 < dt) (hh_pi : 2 * Real.pi * (1 / (N : ℝ)) ≤ 1 / 2)
    (hωdt_le1 : (16 * Real.pi ^ 2 / 5) * dt ≤ 1) (t : ℝ) :
    let h : ℝ := 1 / (N : ℝ)
    let M_tau : ℝ := 64 * Real.pi ^ 6 + 1
    periodicMagH1Sq N h (fun i ↦
      (1 / dt) • trapezoidalCNResidual1D N h dt
        (samplePeriodicMag1D N spinWaveMag1D t)
        (samplePeriodicMag1D N spinWaveMag1D (t + dt)) i) ≤
      (M_tau * (dt ^ 2 + h ^ 2)) ^ 2 := by
  intro h M_tau
  have hh_pos : 0 < h := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let ω : ℝ := 16 * Real.pi ^ 2 / 5
  let μ : ℝ := 2 * (1 - Real.cos (2 * Real.pi * h)) / h ^ 2
  let ωh : ℝ := (4 / 5 : ℝ) * μ
  let Ar : ℝ := (3 / 5 : ℝ) * ((Real.cos (ω * dt) - 1) / dt + (ωh / 2) * Real.sin (ω * dt))
  let Br : ℝ := (3 / 5 : ℝ) * (Real.sin (ω * dt) / dt - (ωh / 2) * (Real.cos (ω * dt) + 1))
  have hmEx_eq : ∀ s : ℝ, ∀ i : ZMod N,
      samplePeriodicMag1D N spinWaveMag1D s i =
        planarWave N (ω * s) (3 / 5) 0 i + magVecOf 0 0 (4 / 5) := fun s i ↦ by
    rw [samplePeriodicMag1D_apply, spinWaveMag1D_def]
    dsimp [planarWave, ω]; ext c; fin_cases c <;> simp
  have hplanar_lap : ∀ s : ℝ, ∀ i : ZMod N,
      periodicMagLap1D N h (samplePeriodicMag1D N spinWaveMag1D s) i =
        periodicMagLap1D N h (planarWave N (ω * s) (3 / 5) 0) i := fun s i ↦ by
    have hfun : samplePeriodicMag1D N spinWaveMag1D s =
        planarWave N (ω * s) (3 / 5) 0 + fun _ ↦ magVecOf 0 0 (4 / 5) := funext (hmEx_eq s)
    rw [hfun, periodicMagLap1D_add, periodicMagLap1D_const, add_zero]
  have hcr : ∀ s : ℝ, ∀ i : ZMod N,
      magCross (samplePeriodicMag1D N spinWaveMag1D s i)
        (periodicMagLap1D N h (samplePeriodicMag1D N spinWaveMag1D s) i) =
        planarWave N (ω * s) 0 (-((3 / 5 : ℝ) * ωh)) i := fun s i ↦ by
    rw [hplanar_lap, periodicMagLap1D_planarWave, hmEx_eq, planarWave_smul]
    dsimp [planarWave, ωh, μ, h]
    ext c; fin_cases c <;> simp <;> ring
  have hres_eq : (fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt
        (samplePeriodicMag1D N spinWaveMag1D t)
        (samplePeriodicMag1D N spinWaveMag1D (t + dt)) i) =
      planarWave N (ω * t) Ar Br := by
    funext i
    rw [trapezoidalCNResidual1D_def, hcr, hcr, hmEx_eq, hmEx_eq]
    have ht : ω * (t + dt) = ω * t + ω * dt := by ring
    rw [ht, planarWave_add_phase N (ω * t) (ω * dt), planarWave_add_phase N (ω * t) (ω * dt)]
    have hcancel : ∀ u₁ u₂ v₁ v₂ z : MagVec,
        (u₁ + z) + v₁ - ((u₂ + z) - v₂) = (u₁ - u₂) + (v₁ + v₂) := fun _ _ _ _ _ ↦ by abel
    rw [hcancel, planarWave_sub, planarWave_smul, planarWave_smul, planarWave_add,
      planarWave_add, planarWave_smul]
    congr 1 <;> (dsimp [Ar, Br]; field_simp [hdt.ne']; ring)
  rw [hres_eq]
  have hμ_nn : 0 ≤ μ := by
    dsimp [μ]; exact div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * h)]) (sq_nonneg h)
  have hμ_le : μ ≤ 4 * Real.pi ^ 2 := by
    dsimp [μ]; rw [div_le_iff₀ (pow_pos hh_pos 2)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * h),
      show (2 * Real.pi * h) ^ 2 = 4 * Real.pi ^ 2 * h ^ 2 by ring]
  have hμ_err : |μ - 4 * Real.pi ^ 2| ≤ (4 * Real.pi ^ 4 / 3) * h ^ 2 := by
    have hq := abs_cos_sub_quad_le (by positivity : 0 ≤ 2 * Real.pi * h) (by linarith)
    have hid : μ - 4 * Real.pi ^ 2 =
        -2 * (Real.cos (2 * Real.pi * h) - (1 - (2 * Real.pi * h) ^ 2 / 2)) / h ^ 2 := by
      dsimp [μ]; field_simp [hh_pos.ne']; ring
    rw [hid, abs_div, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos (pow_pos hh_pos 2), div_le_iff₀ (pow_pos hh_pos 2)]
    linarith [show (2 * Real.pi * h) ^ 4 / 24 = (2 * Real.pi ^ 4 / 3) * h ^ 4 by ring]
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  have hωdt_nn : 0 ≤ ω * dt := by positivity
  have hωdt_le : ω * dt ≤ 1 := by dsimp [ω]; exact hωdt_le1
  have hωh_err : |ωh - ω| ≤ (16 * Real.pi ^ 4 / 15) * h ^ 2 := by
    have h1 : ωh - ω = (4 / 5 : ℝ) * (μ - 4 * Real.pi ^ 2) := by dsimp [ωh, ω]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num)]
    linarith [hμ_err]
  have hu_nn : 0 ≤ ω ^ 3 * dt ^ 2 := by positivity
  have hv_nn : 0 ≤ Real.pi ^ 4 * h ^ 2 := by positivity
  have hAr_le : |Ar| ≤ (3 / 40 : ℝ) * (ω ^ 3 * dt ^ 2) + (8 / 25 : ℝ) * (Real.pi ^ 4 * h ^ 2) := by
    have h1 : Ar = (3 / 5 : ℝ) * (((Real.cos (ω * dt) - (1 - (ω * dt) ^ 2 / 2)) / dt) +
        (ω / 2) * (Real.sin (ω * dt) - ω * dt) + ((ωh - ω) / 2) * Real.sin (ω * dt)) := by
      dsimp [Ar]; field_simp [hdt.ne']; ring
    have hc_div : |(Real.cos (ω * dt) - (1 - (ω * dt) ^ 2 / 2)) / dt| ≤ ω ^ 4 * dt ^ 3 / 24 := by
      rw [abs_div, abs_of_pos hdt, div_le_iff₀ hdt]
      exact (abs_cos_sub_quad_le hωdt_nn (by linarith)).trans_eq (by ring)
    have hs_mul : |(ω / 2) * (Real.sin (ω * dt) - ω * dt)| ≤ ω ^ 4 * dt ^ 3 / 12 := by
      rw [abs_mul, abs_of_pos (half_pos hω_pos)]
      exact (mul_le_mul_of_nonneg_left (abs_sin_sub_id_le_cube hωdt_nn)
        (half_pos hω_pos).le).trans_eq (by ring)
    have hsin1 : |((ωh - ω) / 2) * Real.sin (ω * dt)| ≤ |ωh - ω| / 2 := by
      have h2 : |((ωh - ω) / 2)| = |ωh - ω| / 2 := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      rw [abs_mul, h2]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have htri : |((Real.cos (ω * dt) - (1 - (ω * dt) ^ 2 / 2)) / dt) +
        (ω / 2) * (Real.sin (ω * dt) - ω * dt) + ((ωh - ω) / 2) * Real.sin (ω * dt)| ≤
        |(Real.cos (ω * dt) - (1 - (ω * dt) ^ 2 / 2)) / dt| +
          |(ω / 2) * (Real.sin (ω * dt) - ω * dt)| +
          |((ωh - ω) / 2) * Real.sin (ω * dt)| := by
      linarith [abs_add_le (((Real.cos (ω * dt) - (1 - (ω * dt) ^ 2 / 2)) / dt) +
          (ω / 2) * (Real.sin (ω * dt) - ω * dt)) (((ωh - ω) / 2) * Real.sin (ω * dt)),
        abs_add_le ((Real.cos (ω * dt) - (1 - (ω * dt) ^ 2 / 2)) / dt)
          ((ω / 2) * (Real.sin (ω * dt) - ω * dt))]
    have hω4 : ω ^ 4 * dt ^ 3 ≤ ω ^ 3 * dt ^ 2 := by
      rw [show ω ^ 4 * dt ^ 3 = (ω ^ 3 * dt ^ 2) * (ω * dt) by ring]
      exact mul_le_of_le_one_right hu_nn hωdt_le
    rw [h1, abs_mul, abs_of_pos (by norm_num)]
    linarith [hωh_err, hu_nn, hv_nn]
  have hBr_le : |Br| ≤ (1 / 4 : ℝ) * (ω ^ 3 * dt ^ 2) + (16 / 25 : ℝ) * (Real.pi ^ 4 * h ^ 2) := by
    have h1 : Br = (3 / 5 : ℝ) * ((Real.sin (ω * dt) - ω * dt) / dt -
        (ωh / 2) * (Real.cos (ω * dt) - 1) - (ωh - ω)) := by
      dsimp [Br]; field_simp [hdt.ne']; ring
    have hs_div : |(Real.sin (ω * dt) - ω * dt) / dt| ≤ ω ^ 3 * dt ^ 2 / 6 := by
      rw [abs_div, abs_of_pos hdt, div_le_iff₀ hdt]
      exact (abs_sin_sub_id_le_cube hωdt_nn).trans_eq (by ring)
    have hcos_1 : |Real.cos (ω * dt) - 1| ≤ (ω * dt) ^ 2 / 2 := by
      rw [abs_le]
      exact ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := ω * dt)],
        by linarith [Real.cos_le_one (ω * dt), sq_nonneg (ω * dt)]⟩
    have hωh_le : ωh ≤ ω := by dsimp [ωh, ω]; linarith [hμ_le]
    have hωh_nn : 0 ≤ ωh := by dsimp [ωh]; positivity
    have hcmul : |(ωh / 2) * (Real.cos (ω * dt) - 1)| ≤ ω ^ 3 * dt ^ 2 / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (ωh / 2) * |Real.cos (ω * dt) - 1|
          ≤ (ω / 2) * ((ω * dt) ^ 2 / 2) :=
            mul_le_mul (by linarith) hcos_1 (abs_nonneg _) (by positivity)
        _ = ω ^ 3 * dt ^ 2 / 4 := by ring
    have htri : |(Real.sin (ω * dt) - ω * dt) / dt -
        (ωh / 2) * (Real.cos (ω * dt) - 1) - (ωh - ω)| ≤
        |(Real.sin (ω * dt) - ω * dt) / dt| + |(ωh / 2) * (Real.cos (ω * dt) - 1)| +
          |ωh - ω| := by
      linarith [abs_sub ((Real.sin (ω * dt) - ω * dt) / dt -
          (ωh / 2) * (Real.cos (ω * dt) - 1)) (ωh - ω),
        abs_sub ((Real.sin (ω * dt) - ω * dt) / dt) ((ωh / 2) * (Real.cos (ω * dt) - 1))]
    rw [h1, abs_mul, abs_of_pos (by norm_num)]
    linarith [hωh_err, hu_nn, hv_nn]
  have hH1 : periodicMagH1Sq N h (planarWave N (ω * t) Ar Br) ≤
      (1 + 4 * Real.pi ^ 2) * (Ar ^ 2 + Br ^ 2) :=
    periodicMagH1Sq_planarWave_le N (ω * t) Ar Br
  exact hH1.trans (residual_h1_algebra hAr_le hBr_le)

/-- **Genuine non-constant multi-step (`2 ≤ n`) intended-domain witness for
`trapezoidalCN_convergence_h1_l2_of_cfl` on `spinWaveMag1D`**: for any final time `0 < T`, on
sufficiently refined 1D periodic grids (`h = 1 / N ≤ h_0`) under the parabolic step ratio
`dt = (1 / 16) * h^2` with `2 ≤ n` non-trivial time steps, there exists a unique trapezoidal
Crank–Nicolson trajectory `m` starting from `samplePeriodicMag1D N spinWaveMag1D 0` that
simultaneously satisfies every hypothesis and the `O(dt^2 + h^2)` `H^1_h` and `L^2_h` error
bounds of `trapezoidalCN_convergence_h1_l2_of_cfl` against the non-constant spinning wave
`spinWaveMag1D`. -/
theorem trapezoidalCN_spinWave_convergence_witness (T : ℝ) (hT : 0 < T) :
    let L_dom : ℝ := 1
    let c_cfl : ℝ := 1 / 16
    let B_m : ℝ := 1
    let B_grad : ℝ := 2 * Real.pi
    let B_lap : ℝ := 4 * Real.pi ^ 2
    let B_glap : ℝ := 8 * Real.pi ^ 3
    let B_mt : ℝ := 16 * Real.pi ^ 2 / 5
    let M_tau : ℝ := 64 * Real.pi ^ 6 + 1
    ∃ h_0 > 0, ∃ C_conv ≥ 0, ∃ (N : ℕ) (_ : NeZero N) (h dt : ℝ) (n : ℕ)
      (m mEx : ℕ → ZMod N → MagVec),
      2 ≤ n ∧ 0 < h ∧ h ≤ h_0 ∧ 0 < dt ∧ dt = c_cfl * h ^ 2 ∧
      L_dom = (N : ℝ) * h ∧ (n : ℝ) * dt ≤ T ∧
      m 0 = samplePeriodicMag1D N spinWaveMag1D 0 ∧
      (∀ k, mEx k = samplePeriodicMag1D N spinWaveMag1D ((k : ℝ) * dt)) ∧
      (∃ i j : ZMod N, m 0 i ≠ m 0 j) ∧
      (∀ k < n, IsTrapezoidalCNStep1D N h dt (m k) (m (k + 1))) ∧
      (∀ k ≤ n, ∀ i : ZMod N, ‖mEx k i‖ ≤ B_m) ∧
      (∀ k ≤ n, ∀ i : ZMod N, ‖(1 / h) • (mEx k (i + 1) - mEx k i)‖ ≤ B_grad) ∧
      (∀ k ≤ n, ∀ i : ZMod N, ‖periodicMagLap1D N h (mEx k) i‖ ≤ B_lap) ∧
      (∀ k ≤ n, ∀ i : ZMod N, ‖(1 / h) • (periodicMagLap1D N h (mEx k) (i + 1) -
        periodicMagLap1D N h (mEx k) i)‖ ≤ B_glap) ∧
      (∀ k < n, ∀ i : ZMod N, ‖mEx (k + 1) i - mEx k i‖ ≤ B_mt * dt) ∧
      periodicMagH1Sq N h (m 0 - mEx 0) ≤ (0 * (dt ^ 2 + h ^ 2)) ^ 2 ∧
      (∀ k < n, periodicMagH1Sq N h (fun i ↦
        (1 / dt) • trapezoidalCNResidual1D N h dt (mEx k) (mEx (k + 1)) i) ≤
          (M_tau * (dt ^ 2 + h ^ 2)) ^ 2) ∧
      Real.sqrt (periodicMagH1Sq N h (m n - mEx n)) ≤ C_conv * (dt ^ 2 + h ^ 2) ∧
      periodicMagL2Norm N h (m n - mEx n) ≤ C_conv * (dt ^ 2 + h ^ 2) := by
  classical
  intro L_dom c_cfl B_m B_grad B_lap B_glap B_mt M_tau
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  obtain ⟨h_0, hh0, C_conv, hC, hconv⟩ := trapezoidalCN_convergence_h1_l2_of_cfl
    (L_dom := L_dom) (T := T) (c_cfl := c_cfl) (B_m := B_m) (B_grad := B_grad)
    (B_lap := B_lap) (B_glap := B_glap) (B_mt := B_mt) (M_0 := 0) (M_tau := M_tau)
    one_pos hT.le (by norm_num) zero_le_one (by positivity) (by positivity)
    (by positivity) le_rfl (by positivity)
  let h_cap : ℝ := min (min h_0 (1 / (4 * Real.pi))) (min (1 / 4) (Real.sqrt (8 * T)))
  have hh_cap : 0 < h_cap := lt_min (lt_min hh0 (by positivity))
    (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
  obtain ⟨K, hK⟩ := exists_nat_gt (max 4 (1 / h_cap))
  let N : ℕ := K + 1
  have hN4 : 4 ≤ N := by
    have hk4 : 4 < (K : ℝ) := (le_max_left 4 (1 / h_cap)).trans_lt hK
    have hk4n : 4 < K := by exact_mod_cast hk4
    omega
  have hN_inst : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hN_pos
  have hh_cap_le : h ≤ h_cap := by
    have h1 : 1 / h_cap < (N : ℝ) :=
      (le_max_right 4 (1 / h_cap)).trans_lt (hK.trans_le (by dsimp [N]; push_cast; linarith))
    exact (one_div_le hN_pos hh_cap).mpr h1.le
  have hh_le : h ≤ h_0 := hh_cap_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh_pi : 2 * Real.pi * h ≤ 1 / 2 := by
    have h1 : h ≤ 1 / (4 * Real.pi) :=
      hh_cap_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)).trans_eq
      (by field_simp [Real.pi_pos.ne']; norm_num)
  have hh_qtr : h ≤ 1 / 4 := hh_cap_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_T : h ^ 2 ≤ 8 * T := by
    have h1 : h ≤ Real.sqrt (8 * T) :=
      hh_cap_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (pow_le_pow_left₀ hh_pos.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
  let dt : ℝ := c_cfl * h ^ 2
  have hdt_pos : 0 < dt := by dsimp [dt, c_cfl]; positivity
  have h2dt_T : ((2 : ℕ) : ℝ) * dt ≤ T := by dsimp [dt, c_cfl]; norm_num; linarith
  have hNh : L_dom = (N : ℝ) * h := by dsimp [L_dom, h]; field_simp [hN_pos.ne']
  let ω : ℝ := 16 * Real.pi ^ 2 / 5
  let mEx : ℕ → ZMod N → MagVec := fun k ↦ samplePeriodicMag1D N spinWaveMag1D ((k : ℝ) * dt)
  have hmEx_eq : ∀ s : ℝ, ∀ i : ZMod N,
      samplePeriodicMag1D N spinWaveMag1D s i =
        planarWave N (ω * s) (3 / 5) 0 i + magVecOf 0 0 (4 / 5) := fun s i ↦ by
    rw [samplePeriodicMag1D_apply, spinWaveMag1D_def]
    dsimp [planarWave, ω]; ext c; fin_cases c <;> simp
  have hplanar_diff : ∀ s : ℝ, ∀ i : ZMod N,
      samplePeriodicMag1D N spinWaveMag1D s (i + 1) - samplePeriodicMag1D N spinWaveMag1D s i =
        planarWave N (ω * s) (3 / 5) 0 (i + 1) - planarWave N (ω * s) (3 / 5) 0 i :=
    fun s i ↦ by rw [hmEx_eq s (i + 1), hmEx_eq s i]; abel
  have hplanar_lap : ∀ s : ℝ, ∀ i : ZMod N,
      periodicMagLap1D N h (samplePeriodicMag1D N spinWaveMag1D s) i =
        periodicMagLap1D N h (planarWave N (ω * s) (3 / 5) 0) i := fun s i ↦ by
    have hfun : samplePeriodicMag1D N spinWaveMag1D s =
        planarWave N (ω * s) (3 / 5) 0 + fun _ ↦ magVecOf 0 0 (4 / 5) := funext (hmEx_eq s)
    rw [hfun, periodicMagLap1D_add, periodicMagLap1D_const, add_zero]
  let μ : ℝ := 2 * (1 - Real.cos (2 * Real.pi * h)) / h ^ 2
  have hμ_nn : 0 ≤ μ := by
    dsimp [μ]; exact div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * h)]) (sq_nonneg h)
  have hμ_le : μ ≤ 4 * Real.pi ^ 2 := by
    dsimp [μ]; rw [div_le_iff₀ (pow_pos hh_pos 2)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * h),
      show (2 * Real.pi * h) ^ 2 = 4 * Real.pi ^ 2 * h ^ 2 by ring]
  have hmEx_b : ∀ k ≤ 2, ∀ i : ZMod N, ‖mEx k i‖ ≤ B_m := fun k _ _ ↦ (norm_spinWaveMag1D _ _).le
  have hgEx_b : ∀ k ≤ 2, ∀ i : ZMod N, ‖(1 / h) • (mEx k (i + 1) - mEx k i)‖ ≤ B_grad :=
    fun k _ i ↦ by
      have hdiff : mEx k (i + 1) - mEx k i =
          planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 (i + 1) -
            planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 i :=
        hplanar_diff ((k : ℝ) * dt) i
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hh_pos)]
      have h1 := norm_sq_planarWave_diff_le N (ω * ((k : ℝ) * dt)) (3 / 5) 0 i
      have h2 : ‖planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 (i + 1) -
          planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 i‖ ≤ 2 * Real.pi * h :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
          (h1.trans (mul_le_of_le_one_right (sq_nonneg _) (by norm_num)))
      exact (mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hh_pos).le).trans_eq
        (by dsimp [B_grad]; field_simp [hh_pos.ne'])
  have hlEx_b : ∀ k ≤ 2, ∀ i : ZMod N, ‖periodicMagLap1D N h (mEx k) i‖ ≤ B_lap := fun k _ i ↦ by
    have hlap : periodicMagLap1D N h (mEx k) i =
        periodicMagLap1D N h (planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0) i :=
      hplanar_lap ((k : ℝ) * dt) i
    rw [hlap, periodicMagLap1D_planarWave, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hμ_nn]
    have hn : ‖planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 i‖ ≤ 1 := by
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_sq_planarWave]; norm_num
    calc μ * ‖planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 i‖
        ≤ (4 * Real.pi ^ 2) * 1 := mul_le_mul hμ_le hn (norm_nonneg _) (by positivity)
      _ = B_lap := by dsimp [B_lap]; ring
  have hglEx_b : ∀ k ≤ 2, ∀ i : ZMod N,
      ‖(1 / h) • (periodicMagLap1D N h (mEx k) (i + 1) -
        periodicMagLap1D N h (mEx k) i)‖ ≤ B_glap := fun k _ i ↦ by
    have hlap1 : periodicMagLap1D N h (mEx k) (i + 1) =
        periodicMagLap1D N h (planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0) (i + 1) :=
      hplanar_lap ((k : ℝ) * dt) (i + 1)
    have hlap0 : periodicMagLap1D N h (mEx k) i =
        periodicMagLap1D N h (planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0) i :=
      hplanar_lap ((k : ℝ) * dt) i
    rw [hlap1, hlap0, periodicMagLap1D_planarWave, periodicMagLap1D_planarWave, ← smul_sub,
      smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hh_pos),
      abs_neg, abs_of_nonneg hμ_nn]
    have h1 := norm_sq_planarWave_diff_le N (ω * ((k : ℝ) * dt)) (3 / 5) 0 i
    have h2 : ‖planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 (i + 1) -
        planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 i‖ ≤ 2 * Real.pi * h :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        (h1.trans (mul_le_of_le_one_right (sq_nonneg _) (by norm_num)))
    calc (1 / h * μ) * ‖planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 (i + 1) -
          planarWave N (ω * ((k : ℝ) * dt)) (3 / 5) 0 i‖
        ≤ (1 / h * (4 * Real.pi ^ 2)) * (2 * Real.pi * h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hμ_le (by positivity)) h2
            (norm_nonneg _) (by positivity)
      _ = B_glap := by dsimp [B_glap]; field_simp [hh_pos.ne']; ring
  have hωdt_le1 : ω * dt ≤ 1 := by
    have h1 : h ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ hh_pos.le hh_qtr 2).trans_eq (by norm_num)
    have hpi2 : Real.pi ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ Real.pi_pos.le hpi4.le 2).trans_eq (by norm_num)
    dsimp [ω, dt, c_cfl]
    calc (16 * Real.pi ^ 2 / 5) * (1 / 16 * h ^ 2)
        ≤ (16 * 16 / 5) * (1 / 16 * (1 / 16)) := by gcongr
      _ ≤ 1 := by norm_num
  have hmt_b : ∀ k < 2, ∀ i : ZMod N, ‖mEx (k + 1) i - mEx k i‖ ≤ B_mt * dt := fun k _ i ↦ by
    have ht : ω * (((k + 1 : ℕ) : ℝ) * dt) = ω * ((k : ℝ) * dt) + ω * dt := by push_cast; ring
    have hsub : mEx (k + 1) i - mEx k i =
        planarWave N (ω * ((k : ℝ) * dt)) ((3 / 5) * (Real.cos (ω * dt) - 1))
          ((3 / 5) * Real.sin (ω * dt)) i := by
      change samplePeriodicMag1D N spinWaveMag1D (((k + 1 : ℕ) : ℝ) * dt) i -
          samplePeriodicMag1D N spinWaveMag1D ((k : ℝ) * dt) i = _
      rw [hmEx_eq, hmEx_eq, add_sub_add_right_eq_sub, ht,
        planarWave_add_phase N (ω * ((k : ℝ) * dt)) (ω * dt), planarWave_sub]
      congr 1 <;> ring
    rw [hsub]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_planarWave]
    have hexp : ((3 / 5) * (Real.cos (ω * dt) - 1)) ^ 2 + ((3 / 5) * Real.sin (ω * dt)) ^ 2 =
        (9 / 25) * (2 * (1 - Real.cos (ω * dt))) := by
      have hcs := Real.cos_sq_add_sin_sq (ω * dt)
      linarith [show ((3 / 5) * (Real.cos (ω * dt) - 1)) ^ 2 +
          ((3 / 5) * Real.sin (ω * dt)) ^ 2 =
          (9 / 25) * (2 * (1 - Real.cos (ω * dt)) +
            (Real.cos (ω * dt) ^ 2 + Real.sin (ω * dt) ^ 2 - 1)) by ring]
    have hcos : 2 * (1 - Real.cos (ω * dt)) ≤ (ω * dt) ^ 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := ω * dt)]
    have hω_eq : (9 / 25 : ℝ) * (ω * dt) ^ 2 ≤ (B_mt * dt) ^ 2 :=
      calc (9 / 25 : ℝ) * (ω * dt) ^ 2
          ≤ 1 * (ω * dt) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = (B_mt * dt) ^ 2 := by dsimp [B_mt, ω]; ring
    rw [hexp]
    exact (mul_le_mul_of_nonneg_left hcos (by norm_num)).trans hω_eq
  have htau_b : ∀ k < 2, periodicMagH1Sq N h (fun i ↦
      (1 / dt) • trapezoidalCNResidual1D N h dt (mEx k) (mEx (k + 1)) i) ≤
        (M_tau * (dt ^ 2 + h ^ 2)) ^ 2 := fun k _ ↦ by
    have htime : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by push_cast; ring
    change periodicMagH1Sq N h (fun i ↦
      (1 / dt) • trapezoidalCNResidual1D N h dt
        (samplePeriodicMag1D N spinWaveMag1D ((k : ℝ) * dt))
        (samplePeriodicMag1D N spinWaveMag1D (((k + 1 : ℕ) : ℝ) * dt)) i) ≤ _
    rw [htime]
    exact spinWaveMag1D_trapezoidalCNResidual_h1Sq_le N hdt_pos hh_pi hωdt_le1 ((k : ℝ) * dt)
  have hstep_ex : ∀ u : ZMod N → MagVec, (∀ i, ‖u i‖ ≤ 2) →
      ∃ mNext : ZMod N → MagVec, IsTrapezoidalCNStep1D N h dt u mNext := fun u hu ↦ by
    have hb : ∀ i, ‖u i - (dt / 2) • magCross (u i) (periodicMagLap1D N h u i)‖ ≤ 5 / 2 :=
      fun i ↦ by
        have hlap : ‖periodicMagLap1D N h u i‖ ≤ 8 / h ^ 2 := by
          rw [periodicMagLap1D_eq_stencil, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have htri : ‖u (i + 1) - (2 : ℝ) • u i + u (i - 1)‖ ≤ 8 := by
            have h1 := norm_add_le (u (i + 1) - (2 : ℝ) • u i) (u (i - 1))
            have h2 := norm_sub_le (u (i + 1)) ((2 : ℝ) • u i)
            have h3 : ‖(2 : ℝ) • u i‖ = 2 * ‖u i‖ := by
              rw [norm_smul, Real.norm_eq_abs]; norm_num
            linarith [hu (i + 1), hu i, hu (i - 1)]
          exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
        have hcr : ‖(dt / 2) • magCross (u i) (periodicMagLap1D N h u i)‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hdt_pos)]
          have hm := (norm_magCross_le _ _).trans
            (mul_le_mul (hu i) hlap (norm_nonneg _) (by norm_num))
          calc (dt / 2) * ‖magCross (u i) (periodicMagLap1D N h u i)‖
              ≤ (dt / 2) * (2 * (8 / h ^ 2)) :=
                mul_le_mul_of_nonneg_left hm (half_pos hdt_pos).le
            _ = 1 / 2 := by dsimp [dt, c_cfl]; field_simp [hh_pos.ne']; norm_num
        exact (norm_sub_le _ _).trans (by linarith [hu i])
    have hcfl_b : (5 / 2 : ℝ) * (dt / h ^ 2) < 1 := by
      dsimp [dt, c_cfl]; field_simp [hh_pos.ne']; norm_num
    exact (existsUnique_isTrapezoidalCNStep1D_of_bound N hh_pos hdt_pos.le (by norm_num) hb
      hcfl_b).exists
  let m0 : ZMod N → MagVec := mEx 0
  obtain ⟨m1, hs0⟩ := hstep_ex m0 fun i ↦ (hmEx_b 0 (by omega) i).trans (by norm_num)
  have hm1_bound : ∀ i : ZMod N, ‖m1 i‖ ≤ 2 := fun i ↦ by
    have hb0 : ‖m0 i - (dt / 2) • magCross (m0 i) (periodicMagLap1D N h m0 i)‖ ≤ 2 := by
      have hcr : ‖(dt / 2) • magCross (m0 i) (periodicMagLap1D N h m0 i)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hdt_pos)]
        have hm := (norm_magCross_le _ _).trans
          (mul_le_mul (hmEx_b 0 (by omega) i) (hlEx_b 0 (by omega) i) (norm_nonneg _) zero_le_one)
        have h1 : h ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ hh_pos.le hh_qtr 2).trans_eq (by norm_num)
        have hpi2 : Real.pi ^ 2 ≤ 16 :=
          (pow_le_pow_left₀ Real.pi_pos.le hpi4.le 2).trans_eq (by norm_num)
        have hdt_blap : (dt / 2) * (1 * B_lap) ≤ 1 := by
          calc (dt / 2) * (1 * B_lap)
              = ((1 / 16 * h ^ 2) / 2) * (4 * Real.pi ^ 2) := by
                dsimp [dt, c_cfl, B_lap]; ring
            _ ≤ ((1 / 16 * (1 / 16)) / 2) * (4 * 16) := by gcongr
            _ ≤ 1 := by norm_num
        exact (mul_le_mul_of_nonneg_left hm (half_pos hdt_pos).le).trans hdt_blap
      exact (norm_sub_le _ _).trans (by linarith [hmEx_b 0 (by omega) i])
    have hcram := (isTrapezoidalCNStep1D_iff_cramerSolve N h dt m0 m1).mp hs0 i
    have hm1_eq : m1 i = WithLp.toLp 2 (cramerSolve
        ((dt / 2) * tildeScalarLap1D N h (fun j ↦ m1 j 0) i)
        ((dt / 2) * tildeScalarLap1D N h (fun j ↦ m1 j 1) i)
        ((dt / 2) * tildeScalarLap1D N h (fun j ↦ m1 j 2) i)
        (WithLp.ofLp (m0 i - (dt / 2) • magCross (m0 i) (periodicMagLap1D N h m0 i)))) :=
      (WithLp.toLp_ofLp 2 (m1 i)).symm.trans (congrArg (WithLp.toLp 2) hcram)
    rw [hm1_eq]
    exact (norm_toLp_cramerSolve_le _ _ _ _).trans (by rwa [WithLp.toLp_ofLp])
  obtain ⟨m2, hs1⟩ := hstep_ex m1 hm1_bound
  let m : ℕ → ZMod N → MagVec := fun k ↦ if k = 0 then m0 else if k = 1 then m1 else m2
  have hm_step : ∀ k < 2, IsTrapezoidalCNStep1D N h dt (m k) (m (k + 1)) := fun k hk ↦ by
    interval_cases k
    · simpa [m] using hs0
    · simpa [m] using hs1
  have h0_zero : periodicMagH1Sq N h (m 0 - mEx 0) ≤ (0 * (dt ^ 2 + h ^ 2)) ^ 2 := by
    dsimp [m, m0]; rw [sub_self, periodicMagH1Sq_def, periodicMagL2Sq_def,
      discreteDirichletEnergy1D_def]; simp
  have hnonconst : ∃ i j : ZMod N, m 0 i ≠ m 0 j := by
    let _ : Fact (1 < N) := ⟨by omega⟩
    refine ⟨0, 1, fun heq ↦ ?_⟩
    have hc := congrArg (fun v : MagVec ↦ v 0) heq
    have hm0_eval : ∀ j : ZMod N,
        m 0 j = spinWaveMag1D ((j.val : ℝ) / (N : ℝ)) ((0 : ℕ) * dt) := fun _ ↦ rfl
    rw [hm0_eval, hm0_eval, spinWaveMag1D_def, spinWaveMag1D_def,
      ZMod.val_zero, ZMod.val_one N] at hc
    simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero, Real.cos_zero, mul_one,
      Nat.cast_one, magVecOf_apply_zero] at hc
    have hcos1 : Real.cos (2 * Real.pi * (1 / (N : ℝ))) = 1 := by linarith
    have hlt : Real.cos (2 * Real.pi * (1 / (N : ℝ))) < 1 := by
      have hsin_nz : Real.sin (Real.pi * h) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by dsimp [h]; linarith [hh_pi, hpi])).ne'
      have hs := Real.sin_sq_eq_half_sub (Real.pi * h)
      have hsq_pos : 0 < Real.sin (Real.pi * h) ^ 2 := sq_pos_of_ne_zero hsin_nz
      have h2ang : 2 * (Real.pi * h) = 2 * Real.pi * (1 / (N : ℝ)) := by dsimp [h]; ring
      rw [h2ang] at hs; linarith
    linarith
  have hm_init : m 0 = samplePeriodicMag1D N spinWaveMag1D 0 := by
    dsimp [m, m0, mEx]; rw [Nat.cast_zero, zero_mul]
  have hres := hconv N h dt 2 m mEx hh_pos hh_le hdt_pos le_rfl hNh.le h2dt_T
    hm_step hmEx_b hgEx_b hlEx_b hglEx_b hmt_b h0_zero htau_b
  exact ⟨h_0, hh0, C_conv, hC, N, hN_inst, h, dt, 2, m, mEx,
    le_rfl, hh_pos, hh_le, hdt_pos, rfl, hNh, h2dt_T, hm_init, fun _ ↦ rfl, hnonconst,
    hm_step, hmEx_b, hgEx_b, hlEx_b, hglEx_b, hmt_b, h0_zero, htau_b, hres.1, hres.2⟩

private lemma contDiff_cos_linear (k : WithTop ℕ∞) (a α β : ℝ) :
    ContDiff ℝ k (fun y : ℝ ↦ a * Real.cos (α * y + β)) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const).cos

private lemma contDiff_sin_linear (k : WithTop ℕ∞) (a α β : ℝ) :
    ContDiff ℝ k (fun y : ℝ ↦ a * Real.sin (α * y + β)) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const).sin

private lemma deriv_cos_linear (a α β : ℝ) :
    deriv (fun y : ℝ ↦ a * Real.cos (α * y + β)) =
      fun y : ℝ ↦ (-a * α) * Real.sin (α * y + β) := by
  ext y
  have hθ : HasDerivAt (fun z : ℝ ↦ α * z + β) α y := by
    simpa using ((hasDerivAt_id y).const_mul α).add_const β
  exact ((hθ.cos.const_mul a).congr_deriv (by ring)).deriv

private lemma deriv_sin_linear (a α β : ℝ) :
    deriv (fun y : ℝ ↦ a * Real.sin (α * y + β)) =
      fun y : ℝ ↦ (a * α) * Real.cos (α * y + β) := by
  ext y
  have hθ : HasDerivAt (fun z : ℝ ↦ α * z + β) α y := by
    simpa using ((hasDerivAt_id y).const_mul α).add_const β
  exact ((hθ.sin.const_mul a).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_two_cos_linear (a α β y : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ a * Real.cos (α * z + β)) y =
      (-a * α ^ 2) * Real.cos (α * y + β) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one, deriv_cos_linear, deriv_sin_linear]
  ring

private lemma iteratedDeriv_two_sin_linear (a α β y : ℝ) :
    iteratedDeriv 2 (fun z : ℝ ↦ a * Real.sin (α * z + β)) y =
      (-a * α ^ 2) * Real.sin (α * y + β) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one, deriv_sin_linear, deriv_cos_linear]
  ring

private lemma abs_iteratedDeriv_trig_linear_le (k : ℕ) :
    ∀ (a α β y : ℝ),
      |iteratedDeriv k (fun z ↦ a * Real.cos (α * z + β)) y| ≤ |a| * |α| ^ k ∧
      |iteratedDeriv k (fun z ↦ a * Real.sin (α * z + β)) y| ≤ |a| * |α| ^ k := by
  induction k with
  | zero =>
    intro a α β y
    simp only [iteratedDeriv_zero, pow_zero, mul_one, abs_mul]
    exact ⟨mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one _),
      mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one _)⟩
  | succ k ih =>
    intro a α β y
    rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_cos_linear, deriv_sin_linear]
    refine ⟨?_, ?_⟩
    · exact (ih (-a * α) α β y).2.trans_eq (by rw [abs_mul, abs_neg]; ring)
    · exact (ih (a * α) α β y).1.trans_eq (by rw [abs_mul]; ring)

private lemma iteratedDeriv_two_magVec_apply_local {f : ℝ → MagVec} {x : ℝ}
    (hf : ∀ c : Fin 3, ContDiffAt ℝ 2 (fun y ↦ f y c) x) (c : Fin 3) :
    iteratedDeriv 2 f x c = iteratedDeriv 2 (fun y ↦ f y c) x := by
  let P : MagVec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) c
  have heval := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ ↦
    M (fun _ ↦ (1 : ℝ)))
    (P.iteratedFDeriv_comp_left (contDiffAt_piLp' (p := 2) hf) (i := 2) le_rfl)
  dsimp only [P] at heval
  simpa only [iteratedDeriv_eq_iteratedFDeriv, Function.comp_def,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, PiLp.proj_apply] using heval.symm

/-- **Intended-domain second-order consistency witness
(`midpointCNLocalTruncation1D_spinWave_witness`)**:
instantiates both `norm_midpointCNLocalTruncation1D_le` and
`abs_midpointCNLocalTruncation1D_apply_le` on the exact non-constant `1`-periodic spinning wave
`spinWaveMag1D`, yielding uniform constants `C_time ≥ 0` and `C_space ≥ 0` such that
`‖midpointCNLocalTruncation1D spinWaveMag1D dt h x t‖ ≤ C_time * dt ^ 2 + C_space * h ^ 2`
and componentwise
`|midpointCNLocalTruncation1D spinWaveMag1D dt h x t c| ≤ C_time * dt ^ 2 + C_space * h ^ 2`
for all `0 < dt ≤ 1`, `0 < h`, `x`, and `t`. -/
theorem midpointCNLocalTruncation1D_spinWave_witness :
    ∃ C_time ≥ 0, ∃ C_space ≥ 0,
      ∀ (dt h x t : ℝ), 0 < dt → dt ≤ 1 → 0 < h →
        ‖midpointCNLocalTruncation1D spinWaveMag1D dt h x t‖ ≤
          C_time * dt ^ 2 + C_space * h ^ 2 ∧
        ∀ c : Fin 3, |midpointCNLocalTruncation1D spinWaveMag1D dt h x t c| ≤
          C_time * dt ^ 2 + C_space * h ^ 2 := by
  let κ : ℝ := 2 * Real.pi
  let ω : ℝ := 16 * Real.pi ^ 2 / 5
  let B_m : ℝ := 1
  let B_xx : ℝ := (3 / 5) * κ ^ 2
  let M_tt : ℝ := (3 / 5) * ω ^ 2
  let M_ttt : ℝ := (3 / 5) * ω ^ 3
  let M_xxxx : ℝ := (3 / 5) * κ ^ 4
  let M_xxtt : ℝ := (3 / 5) * κ ^ 2 * ω ^ 2
  let C_time : ℝ :=
    Real.sqrt 3 * (M_ttt / 24 + M_tt * B_xx / 8 + B_m * M_xxtt / 8) + 3 * M_tt * M_xxtt / 64
  let C_space : ℝ := (Real.sqrt 3 * B_m + 3 * M_tt / 8) * (M_xxxx / 12)
  have hκ_nn : 0 ≤ κ := by positivity
  have hω_nn : 0 ≤ ω := by positivity
  refine ⟨C_time, by positivity, C_space, by positivity, fun dt h x t hdt hdt_le hh ↦ ?_⟩
  have hpde : deriv (fun s ↦ spinWaveMag1D x s) (t + dt / 2) +
      magCross (spinWaveMag1D x (t + dt / 2))
        (iteratedDeriv 2 (fun y ↦ spinWaveMag1D y (t + dt / 2)) x) = 0 := by
    rw [(hasDerivAt_spinWaveMag1D x (t + dt / 2)).deriv, neg_add_cancel]
  have hm_x_cd : ∀ s (k : WithTop ℕ∞) (c : Fin 3),
      ContDiff ℝ k (fun y ↦ spinWaveMag1D y s c) := fun s k c ↦ by
    fin_cases c
    · simpa [spinWaveMag1D_def, κ, ω] using contDiff_cos_linear k (3 / 5) κ (ω * s)
    · simpa [spinWaveMag1D_def, κ, ω] using contDiff_sin_linear k (3 / 5) κ (ω * s)
    · simpa [spinWaveMag1D_def] using (contDiff_const : ContDiff ℝ k (fun _ : ℝ ↦ (4 / 5 : ℝ)))
  have hm_t_cd : ∀ (k : WithTop ℕ∞) (c : Fin 3),
      ContDiff ℝ k (fun s ↦ spinWaveMag1D x s c) := fun k c ↦ by
    fin_cases c
    · simpa [spinWaveMag1D_def, κ, ω, add_comm] using contDiff_cos_linear k (3 / 5) ω (κ * x)
    · simpa [spinWaveMag1D_def, κ, ω, add_comm] using contDiff_sin_linear k (3 / 5) ω (κ * x)
    · simpa [spinWaveMag1D_def] using (contDiff_const : ContDiff ℝ k (fun _ : ℝ ↦ (4 / 5 : ℝ)))
  have hm_t : ∀ c : Fin 3, ContDiffOn ℝ 3 (fun s ↦ spinWaveMag1D x s c) (Set.Icc t (t + dt)) :=
    fun c ↦ (hm_t_cd 3 c).contDiffOn
  have hM_tt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 2 (fun u ↦ spinWaveMag1D x u c) s| ≤ M_tt := fun c s _ ↦ by
    have h0 : (fun u ↦ spinWaveMag1D x u 0) =
        fun u ↦ (3 / 5 : ℝ) * Real.cos (ω * u + κ * x) :=
      funext fun u ↦ by simp [spinWaveMag1D_def, κ, ω, add_comm]
    have h1 : (fun u ↦ spinWaveMag1D x u 1) =
        fun u ↦ (3 / 5 : ℝ) * Real.sin (ω * u + κ * x) :=
      funext fun u ↦ by simp [spinWaveMag1D_def, κ, ω, add_comm]
    have h2 : (fun u ↦ spinWaveMag1D x u 2) = fun _ : ℝ ↦ (4 / 5 : ℝ) :=
      funext fun u ↦ by simp [spinWaveMag1D_def]
    fin_cases c
    · change |iteratedDeriv 2 (fun u ↦ spinWaveMag1D x u 0) s| ≤ M_tt
      have hb := (abs_iteratedDeriv_trig_linear_le 2 (3 / 5) ω (κ * x) s).1
      rw [h0]
      refine hb.trans_eq ?_
      rw [abs_of_nonneg (by norm_num), abs_of_nonneg hω_nn]
    · change |iteratedDeriv 2 (fun u ↦ spinWaveMag1D x u 1) s| ≤ M_tt
      have hb := (abs_iteratedDeriv_trig_linear_le 2 (3 / 5) ω (κ * x) s).2
      rw [h1]
      refine hb.trans_eq ?_
      rw [abs_of_nonneg (by norm_num), abs_of_nonneg hω_nn]
    · change |iteratedDeriv 2 (fun u ↦ spinWaveMag1D x u 2) s| ≤ M_tt
      rw [h2, iteratedDeriv_const]
      dsimp only [M_tt]; norm_num; positivity
  have hM_ttt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 3 (fun u ↦ spinWaveMag1D x u c) s| ≤ M_ttt := fun c s _ ↦ by
    have h0 : (fun u ↦ spinWaveMag1D x u 0) =
        fun u ↦ (3 / 5 : ℝ) * Real.cos (ω * u + κ * x) :=
      funext fun u ↦ by simp [spinWaveMag1D_def, κ, ω, add_comm]
    have h1 : (fun u ↦ spinWaveMag1D x u 1) =
        fun u ↦ (3 / 5 : ℝ) * Real.sin (ω * u + κ * x) :=
      funext fun u ↦ by simp [spinWaveMag1D_def, κ, ω, add_comm]
    have h2 : (fun u ↦ spinWaveMag1D x u 2) = fun _ : ℝ ↦ (4 / 5 : ℝ) :=
      funext fun u ↦ by simp [spinWaveMag1D_def]
    fin_cases c
    · change |iteratedDeriv 3 (fun u ↦ spinWaveMag1D x u 0) s| ≤ M_ttt
      have hb := (abs_iteratedDeriv_trig_linear_le 3 (3 / 5) ω (κ * x) s).1
      rw [h0]
      refine hb.trans_eq ?_
      rw [abs_of_nonneg (by norm_num), abs_of_nonneg hω_nn]
    · change |iteratedDeriv 3 (fun u ↦ spinWaveMag1D x u 1) s| ≤ M_ttt
      have hb := (abs_iteratedDeriv_trig_linear_le 3 (3 / 5) ω (κ * x) s).2
      rw [h1]
      refine hb.trans_eq ?_
      rw [abs_of_nonneg (by norm_num), abs_of_nonneg hω_nn]
    · change |iteratedDeriv 3 (fun u ↦ spinWaveMag1D x u 2) s| ≤ M_ttt
      rw [h2, iteratedDeriv_const]
      dsimp only [M_ttt]; norm_num; positivity
  have hm_x0 : ∀ c : Fin 3,
      ContDiffOn ℝ 4 (fun y ↦ spinWaveMag1D y t c) (Set.Icc (x - h) (x + h)) :=
    fun c ↦ (hm_x_cd t 4 c).contDiffOn
  have hm_x1 : ∀ c : Fin 3,
      ContDiffOn ℝ 4 (fun y ↦ spinWaveMag1D y (t + dt) c) (Set.Icc (x - h) (x + h)) :=
    fun c ↦ (hm_x_cd (t + dt) 4 c).contDiffOn
  have hM_xxxx : ∀ s, ∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun z ↦ spinWaveMag1D z s c) y| ≤ M_xxxx := fun s c y _ ↦ by
    have h0 : (fun z ↦ spinWaveMag1D z s 0) =
        fun z ↦ (3 / 5 : ℝ) * Real.cos (κ * z + ω * s) :=
      funext fun z ↦ by simp [spinWaveMag1D_def, κ, ω]
    have h1 : (fun z ↦ spinWaveMag1D z s 1) =
        fun z ↦ (3 / 5 : ℝ) * Real.sin (κ * z + ω * s) :=
      funext fun z ↦ by simp [spinWaveMag1D_def, κ, ω]
    have h2 : (fun z ↦ spinWaveMag1D z s 2) = fun _ : ℝ ↦ (4 / 5 : ℝ) :=
      funext fun z ↦ by simp [spinWaveMag1D_def]
    fin_cases c
    · change |iteratedDeriv 4 (fun z ↦ spinWaveMag1D z s 0) y| ≤ M_xxxx
      have hb := (abs_iteratedDeriv_trig_linear_le 4 (3 / 5) κ (ω * s) y).1
      rw [h0]
      refine hb.trans_eq ?_
      rw [abs_of_nonneg (by norm_num), abs_of_nonneg hκ_nn]
    · change |iteratedDeriv 4 (fun z ↦ spinWaveMag1D z s 1) y| ≤ M_xxxx
      have hb := (abs_iteratedDeriv_trig_linear_le 4 (3 / 5) κ (ω * s) y).2
      rw [h1]
      refine hb.trans_eq ?_
      rw [abs_of_nonneg (by norm_num), abs_of_nonneg hκ_nn]
    · change |iteratedDeriv 4 (fun z ↦ spinWaveMag1D z s 2) y| ≤ M_xxxx
      rw [h2, iteratedDeriv_const]
      dsimp only [M_xxxx]; norm_num; positivity
  have hm_mid_x : ∀ c : Fin 3, ContDiffAt ℝ 2 (fun y ↦ spinWaveMag1D y (t + dt / 2) c) x :=
    fun c ↦ (hm_x_cd (t + dt / 2) 2 c).contDiffAt
  have hd2_0 : ∀ s : ℝ, iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s 0) x =
      (-B_xx) * Real.cos (ω * s + κ * x) := fun s ↦ by
    have heq : (fun y ↦ spinWaveMag1D y s 0) =
        fun y ↦ (3 / 5 : ℝ) * Real.cos (κ * y + ω * s) :=
      funext fun y ↦ by simp [spinWaveMag1D_def, κ, ω]
    rw [heq, iteratedDeriv_two_cos_linear]; dsimp [B_xx]; ring_nf
  have hd2_1 : ∀ s : ℝ, iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s 1) x =
      (-B_xx) * Real.sin (ω * s + κ * x) := fun s ↦ by
    have heq : (fun y ↦ spinWaveMag1D y s 1) =
        fun y ↦ (3 / 5 : ℝ) * Real.sin (κ * y + ω * s) :=
      funext fun y ↦ by simp [spinWaveMag1D_def, κ, ω]
    rw [heq, iteratedDeriv_two_sin_linear]; dsimp [B_xx]; ring_nf
  have hd2_2 : ∀ s : ℝ, iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s 2) x = 0 := fun s ↦ by
    have heq : (fun y ↦ spinWaveMag1D y s 2) = fun _ : ℝ ↦ (4 / 5 : ℝ) :=
      funext fun y ↦ by simp [spinWaveMag1D_def]
    rw [heq, iteratedDeriv_const]; simp
  have hm_xxt : ∀ c : Fin 3,
      ContDiffOn ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s c) x)
        (Set.Icc t (t + dt)) := fun c ↦ by
    fin_cases c
    · change ContDiffOn ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s 0) x)
        (Set.Icc t (t + dt))
      simp_rw [hd2_0]
      exact (contDiff_cos_linear 2 (-B_xx) ω (κ * x)).contDiffOn
    · change ContDiffOn ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s 1) x)
        (Set.Icc t (t + dt))
      simp_rw [hd2_1]
      exact (contDiff_sin_linear 2 (-B_xx) ω (κ * x)).contDiffOn
    · change ContDiffOn ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y s 2) x)
        (Set.Icc t (t + dt))
      simp_rw [hd2_2]
      exact (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ))).contDiffOn
  have hM_xxtt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y u c) x) s| ≤ M_xxtt :=
    fun c s _ ↦ by
      fin_cases c
      · change |iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y u 0) x) s| ≤
          M_xxtt
        simp_rw [hd2_0]
        refine (abs_iteratedDeriv_trig_linear_le 2 (-B_xx) ω (κ * x) s).1.trans_eq ?_
        rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hω_nn]
      · change |iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y u 1) x) s| ≤
          M_xxtt
        simp_rw [hd2_1]
        refine (abs_iteratedDeriv_trig_linear_le 2 (-B_xx) ω (κ * x) s).2.trans_eq ?_
        rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hω_nn]
      · change |iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun y ↦ spinWaveMag1D y u 2) x) s| ≤
          M_xxtt
        simp_rw [hd2_2]
        rw [iteratedDeriv_const]
        dsimp only [M_xxtt]; norm_num; positivity
  have hB_m : ‖spinWaveMag1D x (t + dt / 2)‖ ≤ B_m :=
    (norm_spinWaveMag1D x (t + dt / 2)).le
  have hB_xx : ‖iteratedDeriv 2 (fun y ↦ spinWaveMag1D y (t + dt / 2)) x‖ ≤ B_xx := by
    let v := iteratedDeriv 2 (fun y ↦ spinWaveMag1D y (t + dt / 2)) x
    have hv0 : v 0 = (-B_xx) * Real.cos (ω * (t + dt / 2) + κ * x) :=
      (iteratedDeriv_two_magVec_apply_local hm_mid_x 0).trans (hd2_0 (t + dt / 2))
    have hv1 : v 1 = (-B_xx) * Real.sin (ω * (t + dt / 2) + κ * x) :=
      (iteratedDeriv_two_magVec_apply_local hm_mid_x 1).trans (hd2_1 (t + dt / 2))
    have hv2 : v 2 = 0 :=
      (iteratedDeriv_two_magVec_apply_local hm_mid_x 2).trans (hd2_2 (t + dt / 2))
    have hcs := Real.cos_sq_add_sin_sq (ω * (t + dt / 2) + κ * x)
    have hsq : ‖v‖ ^ 2 ≤ B_xx ^ 2 := by
      rw [norm_sq_magVec, hv0, hv1, hv2]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hsq
  exact ⟨norm_midpointCNLocalTruncation1D_le hdt hdt_le hh hpde hm_t hM_tt hM_ttt
      hm_x0 hm_x1 (hM_xxxx t) (hM_xxxx (t + dt)) hm_mid_x hm_xxt hM_xxtt hB_m hB_xx,
    fun c ↦ abs_midpointCNLocalTruncation1D_apply_le hdt hdt_le hh hpde hm_t hM_tt hM_ttt
      hm_x0 hm_x1 (hM_xxxx t) (hM_xxxx (t + dt)) hm_mid_x hm_xxt hM_xxtt hB_m hB_xx c⟩

end Papers.arxiv_2603_17477

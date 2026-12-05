module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxiao Chen, Mark Cannon, "Successive
   convex optimization for transformer encoder model predictive control", arXiv:2605.14846,
   https://arxiv.org/abs/2605.14846v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14846.TightMinimizer

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Convergence Analysis of the TFE-MPC Convex-Concave Procedure (Section 6)

Formalizes Section 6 (`\label{sec:converge}`, `root.tex` lines 765–817) of Chen and Cannon:

1. **Trajectory construction**: existence of an infinite Algorithm 1 CCP iterate sequence
   `(uSeq, dSeq)` from any initial guess `u₀` whenever `0 < lam`.
2. **Two-step cost sandwich & monotone decrease**: `J^{k+1} ≤ F(U^{k+1}) ≤ J^k`, monotone
   non-increasing subproblem and true tracking costs, convergence of both cost sequences to a
   common finite limit `J* ≥ 0`, and `J^{k+1} - J^k → 0`.
3. **Vanishing iterate increments**: `‖U^{k+1} - U^k‖ → 0`, `U^{k+1} - U^k → 0`, and
   `Z₁^{k+1} - Z₁^k → 0` (together with `P^{k+1} - P^k → 0`, `R^{k+1} - R^k → 0`, and
   `S^{k+1} - S^k → 0`).
4. **Simplex collapse to singletons**: the diameters of the optimal tight simplices
   `C(αᵢ*, βᵢ*)` (`i = 1, 2, 3`) converge to `0` as `k → ∞`, and at any fixed point `U`
   collapse to the singletons `{P(Z₁)}`, `{R((√d_k)⁻¹ • P)}`, `{S(R, Z₁)}`.
5. **Boundedness, cluster points & fixed-point optimality**: `(U^k)` is bounded and admits
   convergent subsequences; every cluster point `U*` is a fixed point where `singletonIterate`
   minimizes the linearized subproblem.

## Main declarations

- `Papers.arxiv_2605_14846.CcpTrajectory`, `Papers.arxiv_2605_14846.exists_ccpTrajectory`:
  infinite Algorithm 1 CCP trajectories.
- `Papers.arxiv_2605_14846.CcpTrajectory.subCost_le_mpcCost`,
  `Papers.arxiv_2605_14846.CcpTrajectory.mpcCost_succ_le_subCost`,
  `Papers.arxiv_2605_14846.CcpTrajectory.antitone_subCost`,
  `Papers.arxiv_2605_14846.CcpTrajectory.tendsto_subCost`,
  `Papers.arxiv_2605_14846.CcpTrajectory.tendsto_subCost_succ_sub`: monotone descent and cost
  convergence.
- `Papers.arxiv_2605_14846.CcpTrajectory.tendsto_uSeq_succ_sub`,
  `Papers.arxiv_2605_14846.CcpTrajectory.tendsto_embedZ1_succ_sub`: vanishing control and
  embedding increments.
- `Papers.arxiv_2605_14846.tightSimplex1_self`,
  `Papers.arxiv_2605_14846.tightSimplex2_self`,
  `Papers.arxiv_2605_14846.tightSimplex3_self`,
  `Papers.arxiv_2605_14846.CcpTrajectory.tendsto_diam_tightSimplices`: simplex collapse to
  singletons.
- `Papers.arxiv_2605_14846.CcpTrajectory.exists_subseq_tendsto`,
  `Papers.arxiv_2605_14846.CcpTrajectory.isMinOn_singletonIterate_at_cluster`: existence of
  cluster points and fixed-point subproblem optimality.

## Source correspondence

- Section 6 (`\label{sec:converge}`, `root.tex` lines 765–817): `CcpTrajectory`,
  `antitone_subCost` (line 806), `tendsto_uSeq_succ_sub` / `tendsto_embedZ1_succ_sub` (line 810),
  `tendsto_subCost` / `tendsto_mpcCost` / `tendsto_subCost_succ_sub` (line 812),
  `tendsto_diam_tightSimplices` (line 814), `isMinOn_singletonIterate_at_cluster` (line 816).

## Formalization Notes

Line 816 claims convergence to a locally optimal solution; `Stationarity.lean` proves
first-order stationarity `fderiv ℝ (mpcCost ...) U* = 0` at every cluster point (see
`ErrataCounterexamples.errata_stationary_not_localMin` for a stationary point that is not a local
minimizer).
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Filter Matrix Topology
open scoped InnerProductSpace

section ConvergenceAnalysis

variable {w p d_k : ℕ}

/-- An infinite execution trajectory `(uSeq, dSeq)` of Algorithm 1, where at
each step `k` the tuple `dSeq k` globally minimizes the convex subproblem linearized at `uSeq k`
and `uSeq (k + 1) = ccpU (dSeq k)`. -/
structure CcpTrajectory (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev lam : ℝ) where
  /-- Sequence of control input iterates `Uᵏ`. -/
  uSeq : ℕ → Vec p
  /-- Sequence of optimal subproblem decision tuples `dᵏ`. -/
  dSeq : ℕ → CcpVars w p d_k
  /-- Subproblem feasibility at every iteration `k`. -/
  feasible : ∀ k : ℕ, IsCcpFeasible θ Xp (uSeq k) (dSeq k)
  /-- Global subproblem optimality at every iteration `k`. -/
  isMin : ∀ k : ℕ, IsMinOn (ccpSubCost θ Xp yRef uPrev lam)
    {d | IsCcpFeasible θ Xp (uSeq k) d} (dSeq k)
  /-- Control update law `U^{k+1} = ccpU (dSeq k)`. -/
  u_succ : ∀ k : ℕ, uSeq (k + 1) = ccpU (dSeq k)

/-- Unconditional existence of an Algorithm 1 `CcpTrajectory` starting from any initial control
sequence `u₀ : Vec p` when `0 < lam`. -/
theorem exists_ccpTrajectory (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev : ℝ) {lam : ℝ} (hlam : 0 < lam) (u₀ : Vec p) :
    ∃ traj : CcpTrajectory θ Xp yRef uPrev lam, traj.uSeq 0 = u₀ := by
  let step : Vec p → CcpVars w p d_k := fun u ↦
    Classical.choose (exists_isMinOn_ccpSubproblem θ Xp u yRef uPrev hlam)
  have hstep_feas : ∀ u : Vec p, IsCcpFeasible θ Xp u (step u) := fun u ↦
    (Classical.choose_spec (exists_isMinOn_ccpSubproblem θ Xp u yRef uPrev hlam)).1
  have hstep_min : ∀ u : Vec p, IsMinOn (ccpSubCost θ Xp yRef uPrev lam)
      {d | IsCcpFeasible θ Xp u d} (step u) := fun u ↦
    (Classical.choose_spec (exists_isMinOn_ccpSubproblem θ Xp u yRef uPrev hlam)).2
  let uSeq : ℕ → Vec p := Nat.rec u₀ (fun _ u ↦ ccpU (step u))
  let dSeq : ℕ → CcpVars w p d_k := fun k ↦ step (uSeq k)
  refine ⟨{
    uSeq := uSeq
    dSeq := dSeq
    feasible := fun k ↦ hstep_feas (uSeq k)
    isMin := fun k ↦ hstep_min (uSeq k)
    u_succ := fun _ ↦ rfl
  }, rfl⟩

/-- Optimal subproblem objective value `Jᵏ` at iteration `k`. -/
noncomputable def CcpTrajectory.subCost {θ : TfeWeights w p d_k} {Xp : Matrix (Fin w) (Fin 2) ℝ}
    {yRef : Vec p} {uPrev lam : ℝ} (traj : CcpTrajectory θ Xp yRef uPrev lam) (k : ℕ) : ℝ :=
  ccpSubCost θ Xp yRef uPrev lam (traj.dSeq k)

/-- Upper bound `Jᵏ ≤ F(Uᵏ)` by feasibility of `singletonIterate` at `Uᵏ`. -/
theorem CcpTrajectory.subCost_le_mpcCost {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (k : ℕ) :
    traj.subCost k ≤ mpcCost θ Xp yRef uPrev lam (traj.uSeq k) := by
  have h1 : traj.subCost k ≤
      ccpSubCost θ Xp yRef uPrev lam (singletonIterate θ Xp (traj.uSeq k)) :=
    traj.isMin k (singletonIterate_feasible θ Xp (traj.uSeq k))
  rwa [ccpSubCost_singletonIterate] at h1

/-- Lower bound `F(U^{k+1}) ≤ Jᵏ` by global majorization of the convex subproblem. -/
theorem CcpTrajectory.mpcCost_succ_le_subCost {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (k : ℕ) :
    mpcCost θ Xp yRef uPrev lam (traj.uSeq (k + 1)) ≤ traj.subCost k := by
  rw [traj.u_succ k]
  exact (traj.feasible k).mpcCost_le_ccpSubCost

/-- Two-step sandwich inequality `J^{k+1} ≤ F(U^{k+1}) ≤ Jᵏ`. -/
theorem CcpTrajectory.subCost_succ_le_mpcCost_succ_le_subCost {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (k : ℕ) :
    traj.subCost (k + 1) ≤ mpcCost θ Xp yRef uPrev lam (traj.uSeq (k + 1)) ∧
      mpcCost θ Xp yRef uPrev lam (traj.uSeq (k + 1)) ≤ traj.subCost k :=
  ⟨traj.subCost_le_mpcCost (k + 1), traj.mpcCost_succ_le_subCost k⟩

/-- Monotone non-increasing property `J^{k+1} ≤ Jᵏ` (`root.tex` line 806). -/
theorem CcpTrajectory.antitone_subCost {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) :
    Antitone traj.subCost :=
  antitone_nat_of_succ_le fun k ↦
    (traj.subCost_le_mpcCost (k + 1)).trans (traj.mpcCost_succ_le_subCost k)

/-- Monotone non-increasing property `F(U^{k+1}) ≤ F(Uᵏ)` of the true tracking cost. -/
theorem CcpTrajectory.antitone_mpcCost {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) :
    Antitone (fun k ↦ mpcCost θ Xp yRef uPrev lam (traj.uSeq k)) :=
  antitone_nat_of_succ_le fun k ↦
    (traj.mpcCost_succ_le_subCost k).trans (traj.subCost_le_mpcCost k)

/-- Nonnegativity of `traj.subCost k` when `0 ≤ lam`. -/
theorem CcpTrajectory.subCost_nonneg {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ traj.subCost k :=
  (mpcCost_nonneg θ Xp yRef uPrev hlam (traj.uSeq (k + 1))).trans (traj.mpcCost_succ_le_subCost k)

/-- Convergence of the subproblem objective sequence `Jᵏ` to its infimum (`root.tex` line 812). -/
theorem CcpTrajectory.tendsto_subCost {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 ≤ lam) :
    Tendsto traj.subCost atTop (nhds (⨅ k, traj.subCost k)) :=
  tendsto_atTop_ciInf traj.antitone_subCost ⟨0, Set.forall_mem_range.mpr (traj.subCost_nonneg hlam)⟩

/-- Vanishing consecutive subproblem cost differences `J^{k+1} - Jᵏ → 0` (`root.tex` line 812). -/
theorem CcpTrajectory.tendsto_subCost_succ_sub {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 ≤ lam) :
    Tendsto (fun k ↦ traj.subCost (k + 1) - traj.subCost k) atTop (nhds 0) := by
  have ht := traj.tendsto_subCost hlam
  have hshift : Tendsto (fun k ↦ traj.subCost (k + 1)) atTop (nhds (⨅ k, traj.subCost k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr ht
  simpa only [sub_self] using hshift.sub ht

/-- Strong-convexity step bound `lam * ‖ΔU(U^{k+1}) - ΔU(Uᵏ)‖² ≤ F(Uᵏ) - Jᵏ`. -/
theorem CcpTrajectory.lam_norm_deltaU_succ_sub_sq_le {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (k : ℕ) :
    lam * ‖deltaU uPrev (traj.uSeq (k + 1)) - deltaU uPrev (traj.uSeq k)‖ ^ 2 ≤
      mpcCost θ Xp yRef uPrev lam (traj.uSeq k) - traj.subCost k := by
  have hsc := lam_norm_deltaU_sub_sq_le_of_isMinOn (traj.isMin k) (traj.feasible k)
    (singletonIterate_feasible θ Xp (traj.uSeq k))
  rw [ccpSubCost_singletonIterate, ccpU_singletonIterate, ← traj.u_succ k, norm_sub_rev] at hsc
  exact hsc

private lemma tendsto_squeeze_zero {f g : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0))
    (h0 : ∀ k, 0 ≤ g k) (hfg : ∀ k, g k ≤ f k) : Tendsto g atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf h0 hfg

/-- Vanishing control increments `‖U^{k+1} - Uᵏ‖ → 0` and `U^{k+1} - Uᵏ → 0` (`root.tex`
line 810). -/
theorem CcpTrajectory.tendsto_uSeq_succ_sub {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam) :
    Tendsto (fun k ↦ traj.uSeq (k + 1) - traj.uSeq k) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hgap_succ : Tendsto (fun k ↦ mpcCost θ Xp yRef uPrev lam (traj.uSeq (k + 1)) -
      traj.subCost (k + 1)) atTop (nhds 0) := by
    refine tendsto_squeeze_zero (f := fun k ↦ -(traj.subCost (k + 1) - traj.subCost k)) ?_
      (fun k ↦ sub_nonneg.mpr (traj.subCost_le_mpcCost (k + 1)))
      (fun k ↦ ?_)
    · simpa only [neg_zero] using (traj.tendsto_subCost_succ_sub hlam.le).neg
    · have hle : mpcCost θ Xp yRef uPrev lam (traj.uSeq (k + 1)) ≤ traj.subCost k :=
        traj.mpcCost_succ_le_subCost k
      linarith
  have hgap : Tendsto (fun k ↦ mpcCost θ Xp yRef uPrev lam (traj.uSeq k) - traj.subCost k)
      atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hgap_succ
  have hsq_tendsto :
      Tendsto (fun k ↦ ‖traj.uSeq (k + 1) - traj.uSeq k‖ ^ 2) atTop (nhds 0) := by
    refine tendsto_squeeze_zero
      (by simpa only [mul_zero] using hgap.const_mul ((p : ℝ) ^ 2 / lam))
      (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    have hcoer := deltaU_coercive_sq uPrev (traj.uSeq (k + 1)) (traj.uSeq k)
    have hlam_bound := traj.lam_norm_deltaU_succ_sub_sq_le k
    have hdiv : ‖deltaU uPrev (traj.uSeq (k + 1)) - deltaU uPrev (traj.uSeq k)‖ ^ 2 ≤
        (mpcCost θ Xp yRef uPrev lam (traj.uSeq k) - traj.subCost k) / lam :=
      (le_div_iff₀' hlam).mpr hlam_bound
    calc
      ‖traj.uSeq (k + 1) - traj.uSeq k‖ ^ 2
        ≤ (p : ℝ) ^ 2 * ‖deltaU uPrev (traj.uSeq (k + 1)) - deltaU uPrev (traj.uSeq k)‖ ^ 2 :=
          hcoer
      _ ≤ (p : ℝ) ^ 2 * ((mpcCost θ Xp yRef uPrev lam (traj.uSeq k) - traj.subCost k) / lam) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      _ = ((p : ℝ) ^ 2 / lam) * (mpcCost θ Xp yRef uPrev lam (traj.uSeq k) - traj.subCost k) := by
          ring
  have hsqrt := hsq_tendsto.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Vanishing embedding differences `Z₁^{k+1} - Z₁ᵏ → 0` (`root.tex` line 810). -/
theorem CcpTrajectory.tendsto_embedZ1_succ_sub {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam) :
    Tendsto (fun k ↦ matToVec (embedZ1 θ Xp (traj.uSeq (k + 1)) - embedZ1 θ Xp (traj.uSeq k)))
      atTop (nhds 0) := by
  have heq :
      (fun k ↦ matToVec (embedZ1 θ Xp (traj.uSeq (k + 1)) - embedZ1 θ Xp (traj.uSeq k))) =
      fun k ↦ embedZ1Linear θ (traj.uSeq (k + 1) - traj.uSeq k) := by
    funext k
    rw [matToVec_sub, ← embedZ1Affine_apply, ← embedZ1Affine_apply, ← vsub_eq_sub,
      ← AffineMap.linear_apply_vsub]
    rfl
  rw [heq]
  have hcont : Continuous (embedZ1Linear θ) :=
    LinearMap.continuous_of_finiteDimensional (embedZ1Linear θ)
  have hcomp := hcont.continuousAt.tendsto.comp (traj.tendsto_uSeq_succ_sub hlam)
  simpa only [Function.comp_def, map_zero] using hcomp

/-- The canonical tight-simplex iterate `tightIterate θ Xp (uSeq k) (uSeq (k + 1))` attains the
exact subproblem optimal cost `traj.subCost k`. -/
theorem CcpTrajectory.ccpSubCost_tightIterate_eq {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (k : ℕ) :
    ccpSubCost θ Xp yRef uPrev lam
      (tightIterate θ Xp (traj.uSeq k) (traj.uSeq (k + 1))) = traj.subCost k := by
  have hle1 : ccpSubCost θ Xp yRef uPrev lam
      (tightIterate θ Xp (traj.uSeq k) (traj.uSeq (k + 1))) ≤ traj.subCost k := by
    rw [traj.u_succ k]
    exact ccpSubCost_tightIterate_le (traj.feasible k)
  have hle2 : traj.subCost k ≤ ccpSubCost θ Xp yRef uPrev lam
      (tightIterate θ Xp (traj.uSeq k) (traj.uSeq (k + 1))) :=
    traj.isMin k (tightIterate_feasible θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
  exact le_antisymm hle1 hle2

/-- Boundedness of the control sequence `traj.uSeq` in `Vec p` when `0 < lam`. -/
theorem CcpTrajectory.bounded_uSeq {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam) :
    ∃ R : ℝ, 0 < R ∧
      ∀ k : ℕ, traj.uSeq k ∈ Metric.closedBall (WithLp.toLp 2 (fun _ ↦ uPrev)) R := by
  let u0Vec : Vec p := WithLp.toLp 2 (fun _ ↦ uPrev)
  have hdu0 : deltaU uPrev u0Vec = 0 := by
    ext j
    rw [deltaU_def]
    simp only [u0Vec, PiLp.zero_apply]
    split_ifs <;> ring
  let C₀ : ℝ := mpcCost θ Xp yRef uPrev lam (traj.uSeq 0)
  let R : ℝ := ((p : ℝ) ^ 2 * (C₀ / lam)).sqrt + 1
  refine ⟨R, by positivity, fun k ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hcost_le : mpcCost θ Xp yRef uPrev lam (traj.uSeq k) ≤ C₀ :=
    traj.antitone_mpcCost (Nat.zero_le k)
  have hdu_le : lam * ‖deltaU uPrev (traj.uSeq k)‖ ^ 2 ≤ C₀ := by
    have h1 : lam * ‖deltaU uPrev (traj.uSeq k)‖ ^ 2 ≤
        mpcCost θ Xp yRef uPrev lam (traj.uSeq k) := by
      rw [mpcCost_def]
      linarith [sq_nonneg ‖tfePredict θ Xp (traj.uSeq k) - yRef‖]
    exact h1.trans hcost_le
  have hcoer := deltaU_coercive_sq uPrev (traj.uSeq k) u0Vec
  rw [hdu0, sub_zero] at hcoer
  have hsq : ‖traj.uSeq k - u0Vec‖ ^ 2 ≤ R ^ 2 := by
    have h0 : 0 ≤ (p : ℝ) ^ 2 * (C₀ / lam) :=
      mul_nonneg (sq_nonneg _) (div_nonneg (mpcCost_nonneg θ Xp yRef uPrev hlam.le _) hlam.le)
    have hdiv : ‖deltaU uPrev (traj.uSeq k)‖ ^ 2 ≤ C₀ / lam := (le_div_iff₀' hlam).mpr hdu_le
    have h1 : ‖traj.uSeq k - u0Vec‖ ^ 2 ≤ (p : ℝ) ^ 2 * (C₀ / lam) :=
      hcoer.trans (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _))
    have h2 : (p : ℝ) ^ 2 * (C₀ / lam) ≤ R ^ 2 := by
      have hs : ((p : ℝ) ^ 2 * (C₀ / lam)).sqrt ≤ R := by simp [R]
      calc
        (p : ℝ) ^ 2 * (C₀ / lam)
          = ((p : ℝ) ^ 2 * (C₀ / lam)).sqrt ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg ((p : ℝ) ^ 2 * (C₀ / lam))]) hs
    exact h1.trans h2
  nlinarith [norm_nonneg (traj.uSeq k - u0Vec), show 0 < R by positivity]

/-- Existence of a convergent subsequence `traj.uSeq (φ k) → uStar` (cluster point) for every
Algorithm 1 trajectory when `0 < lam`. -/
theorem CcpTrajectory.exists_subseq_tendsto {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam) :
    ∃ (uStar : Vec p) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (traj.uSeq ∘ φ) atTop (nhds uStar) := by
  obtain ⟨R, _, hbound⟩ := traj.bounded_uSeq hlam
  let u0Vec : Vec p := WithLp.toLp 2 (fun _ ↦ uPrev)
  obtain ⟨uStar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall u0Vec R).tendsto_subseq hbound
  exact ⟨uStar, φ, hφ_mono, hφ_lim⟩

/-- Along any convergent subsequence `traj.uSeq (φ k) → uStar`, the shifted subsequence
`traj.uSeq (φ k + 1)` also converges to `uStar` (when `0 < lam`). -/
theorem CcpTrajectory.tendsto_subseq_succ {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam)
    {uStar : Vec p} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (traj.uSeq ∘ φ) atTop (nhds uStar)) :
    Tendsto (fun k ↦ traj.uSeq (φ k + 1)) atTop (nhds uStar) := by
  have hdiff : Tendsto (fun k ↦ traj.uSeq (φ k + 1) - traj.uSeq (φ k)) atTop (nhds 0) :=
    (traj.tendsto_uSeq_succ_sub hlam).comp hφ_mono.tendsto_atTop
  have hsum := hdiff.add hφ_lim
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hsum

private lemma continuous_finset_sum_any {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a t ha ih =>
    have ha_c : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have ht_c : Continuous (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact ha_c.add ht_c

private lemma continuous_attnLogits_u (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Continuous (fun u : Vec p ↦ matToVec (attnLogits θ (embedZ1 θ Xp u))) := by
  have hz : Continuous (fun u : Vec p ↦ (matToVec (embedZ1 θ Xp u)).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_embedZ1 θ Xp)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij ↦ ?_)
  have hqr : Continuous (fun u : Vec p ↦ queryRow θ (embedZ1 θ Xp u) ij.1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ by
      have heq : (fun a : Vec p ↦ queryMat θ (embedZ1 θ Xp a) ij.1 c) =
          fun a ↦ (∑ l : Fin d_k, embedZ1 θ Xp a ij.1 l * θ.wQ c l) + θ.bQ c := by
        ext a; simp [queryMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [heq]
      exact (continuous_finset_sum_any Finset.univ _ fun l _ ↦
        ((continuous_apply (ij.1, l)).comp hz).mul continuous_const).add continuous_const)
  have hkr : Continuous (fun u : Vec p ↦ keyRow θ (embedZ1 θ Xp u) ij.2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ by
      have heq : (fun a : Vec p ↦ keyMat θ (embedZ1 θ Xp a) ij.2 c) =
          fun a ↦ (∑ l : Fin d_k, embedZ1 θ Xp a ij.2 l * θ.wK c l) + θ.bK c := by
        ext a; simp [keyMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [heq]
      exact (continuous_finset_sum_any Finset.univ _ fun l _ ↦
        ((continuous_apply (ij.2, l)).comp hz).mul continuous_const).add continuous_const)
  have heq : (fun u : Vec p ↦ attnLogits θ (embedZ1 θ Xp u) ij.1 ij.2) =
      fun u ↦ ⟪queryRow θ (embedZ1 θ Xp u) ij.1, keyRow θ (embedZ1 θ Xp u) ij.2⟫_ℝ := by
    ext u; exact attnLogits_apply θ _ ij.1 ij.2
  rw [heq]
  exact hqr.inner hkr

private lemma continuous_rowSoftmax_u (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Continuous (fun u : Vec p ↦
      matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)))) := by
  have hp : Continuous (fun u : Vec p ↦
      (matToVec (attnLogits θ (embedZ1 θ Xp u))).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_attnLogits_u θ Xp)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij ↦ ?_)
  have hne : (Finset.univ : Finset (Fin (w + p))).Nonempty := Finset.univ_nonempty_iff.mpr ⟨ij.1⟩
  have hpe : ∀ l : Fin (w + p),
      Continuous (fun u : Vec p ↦ ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) ij.1 l) :=
    fun l ↦ continuous_const.mul ((continuous_apply (ij.1, l)).comp hp)
  have hsum_exp : Continuous (fun u : Vec p ↦
      ∑ l : Fin (w + p),
        Real.exp (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) ij.1 l)) :=
    continuous_finset_sum_any Finset.univ _ fun l _ ↦ Real.continuous_exp.comp (hpe l)
  have hsum_ne : ∀ u : Vec p,
      ∑ l : Fin (w + p),
        Real.exp (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) ij.1 l) ≠ 0 := fun u ↦
    (Finset.sum_pos (fun l _ ↦ Real.exp_pos _) hne).ne'
  change Continuous fun u : Vec p ↦
    (Finset.univ : Finset (Fin (w + p))).softmax
      (((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)) ij.1) ij.2
  simp_rw [Finset.softmax_apply]
  exact (Real.continuous_exp.comp (hpe ij.2)).div hsum_exp hsum_ne

private lemma continuous_scaledAttnScore_u (θ : TfeWeights w p d_k)
    (Xp : Matrix (Fin w) (Fin 2) ℝ) :
    Continuous (fun u : Vec p ↦ matToVec (scaledAttnScore θ (embedZ1 θ Xp u))) := by
  have hz : Continuous (fun u : Vec p ↦ (matToVec (embedZ1 θ Xp u)).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_embedZ1 θ Xp)
  have hr : Continuous (fun u : Vec p ↦
      (matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)))).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_rowSoftmax_u θ Xp)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij ↦ ?_)
  have hrr : Continuous (fun u : Vec p ↦
      matRow (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) ij.1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ (continuous_apply (ij.1, l)).comp hr)
  have hvc : Continuous (fun u : Vec p ↦ valueCol θ (embedZ1 θ Xp u) ij.2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ by
      have heq : (fun a : Vec p ↦ valueMat θ (embedZ1 θ Xp a) l ij.2) =
          fun a ↦ (∑ c : Fin d_k, embedZ1 θ Xp a l c * θ.wV ij.2 c) + θ.bV ij.2 := by
        ext a; simp [valueMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [heq]
      exact (continuous_finset_sum_any Finset.univ _ fun c _ ↦
        ((continuous_apply (l, c)).comp hz).mul continuous_const).add continuous_const)
  have heq : (fun u : Vec p ↦ scaledAttnScore θ (embedZ1 θ Xp u) ij.1 ij.2) =
      fun u ↦ ⟪matRow (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) ij.1,
        valueCol θ (embedZ1 θ Xp u) ij.2⟫_ℝ := by
    ext u; rw [scaledAttnScore_def, attnOutput_apply]
  rw [heq]
  exact hrr.inner hvc

/-- Continuity of the true TFE-MPC tracking objective `mpcCost θ Xp yRef uPrev lam`. -/
theorem continuous_mpcCost (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev lam : ℝ) :
    Continuous (mpcCost θ Xp yRef uPrev lam) := by
  have hread : Continuous (fun r : MatVec (w + p) d_k × MatVec (w + p) d_k ↦
      readoutY θ (vecToMat r.1) (vecToMat r.2)) :=
    AffineMap.continuous_of_finiteDimensional (readoutYAffine θ)
  have hpred : Continuous (tfePredict θ Xp) := by
    have heq : tfePredict θ Xp =
        (fun r : MatVec (w + p) d_k × MatVec (w + p) d_k ↦
          readoutY θ (vecToMat r.1) (vecToMat r.2)) ∘
        (fun u : Vec p ↦ (matToVec (embedZ1 θ Xp u),
          matToVec (scaledAttnScore θ (embedZ1 θ Xp u)))) := by
      ext u j
      simp [tfePredict_def]
    rw [heq]
    exact hread.comp ((continuous_embedZ1 θ Xp).prodMk (continuous_scaledAttnScore_u θ Xp))
  have heq : mpcCost θ Xp yRef uPrev lam = fun u ↦
      ‖tfePredict θ Xp u - yRef‖ ^ 2 + lam * ‖deltaU uPrev u‖ ^ 2 := by
    ext u; exact mpcCost_def θ Xp yRef uPrev lam u
  rw [heq]
  exact ((hpred.sub continuous_const).norm.pow 2).add
    (continuous_const.mul ((continuous_deltaU uPrev).norm.pow 2))

/-- Convergence of the true TFE-MPC tracking cost `F(Uᵏ)` to the common finite limit
`⨅ k, traj.subCost k` (`root.tex` line 812). -/
theorem CcpTrajectory.tendsto_mpcCost {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 ≤ lam) :
    Tendsto (fun k ↦ mpcCost θ Xp yRef uPrev lam (traj.uSeq k)) atTop
      (nhds (⨅ k, traj.subCost k)) := by
  have ht := traj.tendsto_subCost hlam
  have hshift : Tendsto (fun k ↦ traj.subCost (k + 1)) atTop (nhds (⨅ k, traj.subCost k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr ht
  have hgap : Tendsto (fun k ↦ mpcCost θ Xp yRef uPrev lam (traj.uSeq (k + 1)) -
      traj.subCost (k + 1)) atTop (nhds 0) := by
    refine tendsto_squeeze_zero (f := fun k ↦ -(traj.subCost (k + 1) - traj.subCost k)) ?_
      (fun k ↦ sub_nonneg.mpr (traj.subCost_le_mpcCost (k + 1)))
      (fun k ↦ ?_)
    · simpa only [neg_zero] using (traj.tendsto_subCost_succ_sub hlam).neg
    · have hle : mpcCost θ Xp yRef uPrev lam (traj.uSeq (k + 1)) ≤ traj.subCost k :=
        traj.mpcCost_succ_le_subCost k
      linarith
  have hsucc : Tendsto (fun k ↦ mpcCost θ Xp yRef uPrev lam (traj.uSeq (k + 1))) atTop
      (nhds (⨅ k, traj.subCost k)) := by
    simpa only [sub_add_cancel, zero_add] using hgap.add hshift
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

private lemma CcpTrajectory.tendsto_comp_succ_sub {E : Type*} [NormedAddCommGroup E]
    {θ : TfeWeights w p d_k} {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam)
    {g : Vec p → E} (hg : Continuous g) :
    Tendsto (fun k ↦ g (traj.uSeq (k + 1)) - g (traj.uSeq k)) atTop (nhds 0) := by
  obtain ⟨R, _, hbound⟩ := traj.bounded_uSeq hlam
  let u0Vec : Vec p := WithLp.toLp 2 (fun _ ↦ uPrev)
  have huc : UniformContinuousOn g (Metric.closedBall u0Vec R) :=
    (isCompact_closedBall u0Vec R).uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (traj.tendsto_uSeq_succ_sub hlam) δ hδ_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_zero_right, ← dist_eq_norm]
  refine hδ (traj.uSeq (k + 1)) (hbound (k + 1)) (traj.uSeq k) (hbound k) ?_
  have hk' := hN k hk
  rwa [dist_zero_right, ← dist_eq_norm] at hk'

/-- Vanishing Stage-1 attention-logit differences `P^{k+1} - Pᵏ → 0` (`root.tex` line 810). -/
theorem CcpTrajectory.tendsto_attnLogits_succ_sub {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam) :
    Tendsto (fun k ↦ matToVec (attnLogits θ (embedZ1 θ Xp (traj.uSeq (k + 1))) -
      attnLogits θ (embedZ1 θ Xp (traj.uSeq k)))) atTop (nhds 0) := by
  simpa only [matToVec_sub] using traj.tendsto_comp_succ_sub hlam (continuous_attnLogits_u θ Xp)

/-- Vanishing Stage-2 attention-weight differences `R^{k+1} - Rᵏ → 0` (`root.tex` line 810). -/
theorem CcpTrajectory.tendsto_rowSoftmax_succ_sub {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam) :
    Tendsto (fun k ↦
      matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp (traj.uSeq (k + 1)))) -
        rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp (traj.uSeq k)))))
      atTop (nhds 0) := by
  simpa only [matToVec_sub] using traj.tendsto_comp_succ_sub hlam (continuous_rowSoftmax_u θ Xp)

/-- Vanishing Stage-3 attention-output differences `S^{k+1} - Sᵏ → 0` (`root.tex` line 810). -/
theorem CcpTrajectory.tendsto_attnOutput_succ_sub {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam) :
    Tendsto (fun k ↦ matToVec (scaledAttnScore θ (embedZ1 θ Xp (traj.uSeq (k + 1))) -
      scaledAttnScore θ (embedZ1 θ Xp (traj.uSeq k)))) atTop (nhds 0) := by
  simpa only [matToVec_sub] using
    traj.tendsto_comp_succ_sub hlam (continuous_scaledAttnScore_u θ Xp)

/-- At `uLin = u`, the tight Stage-1 simplex collapses to the singleton `{P(Z₁(u))}`. -/
theorem tightSimplex1_self (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p) :
    shiftedSimplex (tightAlpha1 θ Xp u u) (tightBeta1 θ Xp u u) =
      {matToVec (attnLogits θ (embedZ1 θ Xp u))} := by
  have ha : tightAlpha1 θ Xp u u = -matToVec (attnLogits θ (embedZ1 θ Xp u)) := by
    ext ⟨i, j⟩
    simp only [tightAlpha1_apply, PiLp.neg_apply, matToVec_apply, stage1PLower_self]
  have hb : tightBeta1 θ Xp u u = ∑ ij, matToVec (attnLogits θ (embedZ1 θ Xp u)) ij := by
    simp only [tightBeta1_def, stage1PUpper_self, matToVec_apply, Fintype.sum_prod_type]
  rw [ha, hb]
  exact shiftedSimplex_singleton _

/-- At `uLin = u`, the tight Stage-2 simplex collapses to the singleton
`{R((√d_k)⁻¹ • P(Z₁(u)))}`. -/
theorem tightSimplex2_self (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p) :
    shiftedSimplex (tightAlpha2 θ Xp u u) (tightBeta2 θ Xp u u) =
      {matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u)))} := by
  have hv_eq : ∀ v : Option (Fin (w + p) × Fin (w + p)),
      simplexVertex (tightAlpha1 θ Xp u u) (tightBeta1 θ Xp u u) v =
        matToVec (attnLogits θ (embedZ1 θ Xp u)) := by
    intro v
    have hmem : simplexVertex (tightAlpha1 θ Xp u u) (tightBeta1 θ Xp u u) v ∈
        shiftedSimplex (tightAlpha1 θ Xp u u) (tightBeta1 θ Xp u u) := by
      rw [shiftedSimplex_eq_convexHull_vertices (tightScale1_nonneg θ Xp u u)]
      exact subset_convexHull ℝ _ ⟨v, rfl⟩
    rw [tightSimplex1_self, Set.mem_singleton_iff] at hmem
    exact hmem
  have ha : tightAlpha2 θ Xp u u =
      -matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) := by
    ext ⟨i, j⟩
    simp only [tightAlpha2_apply, hv_eq, vecToMat_matToVec, stage2MatRLower_self,
      Finset.sup'_const, PiLp.neg_apply, matToVec_apply]
  have hb : tightBeta2 θ Xp u u =
      ∑ ij, matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) ij := by
    simp only [tightBeta2_def, hv_eq, vecToMat_matToVec, stage2MatRUpper_self,
      Finset.sup'_const, matToVec_apply, Fintype.sum_prod_type]
  rw [ha, hb]
  exact shiftedSimplex_singleton _

/-- At `uLin = u`, the tight Stage-3 simplex collapses to the singleton `{S(R(u), Z₁(u))}`. -/
theorem tightSimplex3_self (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (u : Vec p) :
    shiftedSimplex (tightAlpha3 θ Xp u u) (tightBeta3 θ Xp u u) =
      {matToVec (scaledAttnScore θ (embedZ1 θ Xp u))} := by
  have hv_eq : ∀ v : Option (Fin (w + p) × Fin (w + p)),
      simplexVertex (tightAlpha2 θ Xp u u) (tightBeta2 θ Xp u u) v =
        matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) := by
    intro v
    have hmem : simplexVertex (tightAlpha2 θ Xp u u) (tightBeta2 θ Xp u u) v ∈
        shiftedSimplex (tightAlpha2 θ Xp u u) (tightBeta2 θ Xp u u) := by
      rw [shiftedSimplex_eq_convexHull_vertices (tightScale2_nonneg θ Xp u u)]
      exact subset_convexHull ℝ _ ⟨v, rfl⟩
    rw [tightSimplex2_self, Set.mem_singleton_iff] at hmem
    exact hmem
  have ha : tightAlpha3 θ Xp u u = -matToVec (scaledAttnScore θ (embedZ1 θ Xp u)) := by
    ext ⟨i, j⟩
    simp only [tightAlpha3_apply, hv_eq, vecToMat_matToVec, stage3SLower_self,
      Finset.sup'_const, scaledAttnScore_def, PiLp.neg_apply, matToVec_apply]
  have hb : tightBeta3 θ Xp u u =
      ∑ ij, matToVec (scaledAttnScore θ (embedZ1 θ Xp u)) ij := by
    simp only [tightBeta3_def, hv_eq, vecToMat_matToVec, stage3SUpper_self,
      Finset.sup'_const, scaledAttnScore_def, matToVec_apply, Fintype.sum_prod_type]
  rw [ha, hb]
  exact shiftedSimplex_singleton _

private lemma CcpTrajectory.tendsto_diag_zero {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam)
    {s : Vec p × Vec p → ℝ} (hs_cont : Continuous s) (hs_diag : ∀ u : Vec p, s (u, u) = 0) :
    Tendsto (fun k ↦ s (traj.uSeq k, traj.uSeq (k + 1))) atTop (nhds 0) := by
  obtain ⟨R, _, hbound⟩ := traj.bounded_uSeq hlam
  let u0Vec : Vec p := WithLp.toLp 2 (fun _ ↦ uPrev)
  let K : Set (Vec p) := Metric.closedBall u0Vec R
  have hK : IsCompact K := isCompact_closedBall u0Vec R
  have huc : UniformContinuousOn s (K ×ˢ K) :=
    (hK.prod hK).uniformContinuousOn_of_continuous hs_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (traj.tendsto_uSeq_succ_sub hlam) δ hδ_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 : (traj.uSeq k, traj.uSeq (k + 1)) ∈ K ×ˢ K := ⟨hbound k, hbound (k + 1)⟩
  have h2 : (traj.uSeq k, traj.uSeq k) ∈ K ×ˢ K := ⟨hbound k, hbound k⟩
  have hdist : dist (traj.uSeq k, traj.uSeq (k + 1)) (traj.uSeq k, traj.uSeq k) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    have hk' := hN k hk
    rwa [dist_zero_right] at hk'
  have hres := hδ _ h1 _ h2 hdist
  rwa [hs_diag (traj.uSeq k), Real.dist_eq, sub_zero] at hres

/-- **Simplex collapse (`root.tex` line 814)**: along any Algorithm 1 trajectory (`0 < lam`), the
diameters of all three tight simplices `C(αᵢ*, βᵢ*)` (`i = 1, 2, 3`) converge to `0` as `k → ∞`. -/
theorem CcpTrajectory.tendsto_diam_tightSimplices {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam) :
    Tendsto (fun k ↦ Metric.diam (shiftedSimplex
        (tightAlpha1 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
        (tightBeta1 θ Xp (traj.uSeq k) (traj.uSeq (k + 1))))) atTop (nhds 0) ∧
      Tendsto (fun k ↦ Metric.diam (shiftedSimplex
        (tightAlpha2 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
        (tightBeta2 θ Xp (traj.uSeq k) (traj.uSeq (k + 1))))) atTop (nhds 0) ∧
      Tendsto (fun k ↦ Metric.diam (shiftedSimplex
        (tightAlpha3 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
        (tightBeta3 θ Xp (traj.uSeq k) (traj.uSeq (k + 1))))) atTop (nhds 0) := by
  have htight := continuous_tightIterate_prod θ Xp
  have ha1 : Continuous (fun q : Vec p × Vec p ↦ tightAlpha1 θ Xp q.1 q.2) :=
    continuous_fst.comp (continuous_snd.comp htight)
  have hb1 : Continuous (fun q : Vec p × Vec p ↦ tightBeta1 θ Xp q.1 q.2) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp htight))
  have ha2 : Continuous (fun q : Vec p × Vec p ↦ tightAlpha2 θ Xp q.1 q.2) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp htight)))
  have hb2 : Continuous (fun q : Vec p × Vec p ↦ tightBeta2 θ Xp q.1 q.2) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp htight))))
  have ha3 : Continuous (fun q : Vec p × Vec p ↦ tightAlpha3 θ Xp q.1 q.2) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp htight)))))
  have hb3 : Continuous (fun q : Vec p × Vec p ↦ tightBeta3 θ Xp q.1 q.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp htight)))))
  have hs1_cont : Continuous (fun q : Vec p × Vec p ↦
      simplexScale (tightAlpha1 θ Xp q.1 q.2) (tightBeta1 θ Xp q.1 q.2)) :=
    hb1.add (continuous_finset_sum_any Finset.univ _ fun ij _ ↦
      (continuous_apply ij).comp ((PiLp.continuous_ofLp 2 _).comp ha1))
  have hs2_cont : Continuous (fun q : Vec p × Vec p ↦
      simplexScale (tightAlpha2 θ Xp q.1 q.2) (tightBeta2 θ Xp q.1 q.2)) :=
    hb2.add (continuous_finset_sum_any Finset.univ _ fun ij _ ↦
      (continuous_apply ij).comp ((PiLp.continuous_ofLp 2 _).comp ha2))
  have hs3_cont : Continuous (fun q : Vec p × Vec p ↦
      simplexScale (tightAlpha3 θ Xp q.1 q.2) (tightBeta3 θ Xp q.1 q.2)) :=
    hb3.add (continuous_finset_sum_any Finset.univ _ fun ij _ ↦
      (continuous_apply ij).comp ((PiLp.continuous_ofLp 2 _).comp ha3))
  have hs1_diag : ∀ u : Vec p,
      simplexScale (tightAlpha1 θ Xp u u) (tightBeta1 θ Xp u u) = 0 := fun u ↦ by
    have ha : tightAlpha1 θ Xp u u = -matToVec (attnLogits θ (embedZ1 θ Xp u)) := by
      ext ⟨i, j⟩
      simp only [tightAlpha1_apply, PiLp.neg_apply, matToVec_apply, stage1PLower_self]
    have hb : tightBeta1 θ Xp u u = ∑ ij, matToVec (attnLogits θ (embedZ1 θ Xp u)) ij := by
      simp only [tightBeta1_def, stage1PUpper_self, matToVec_apply, Fintype.sum_prod_type]
    rw [ha, hb]
    exact simplexScale_neg_sum _
  have hs2_diag : ∀ u : Vec p,
      simplexScale (tightAlpha2 θ Xp u u) (tightBeta2 θ Xp u u) = 0 := fun u ↦ by
    have h1 : ∀ v : Option (Fin (w + p) × Fin (w + p)),
        simplexVertex (tightAlpha1 θ Xp u u) (tightBeta1 θ Xp u u) v =
          matToVec (attnLogits θ (embedZ1 θ Xp u)) := fun v ↦ by
      have hm : simplexVertex (tightAlpha1 θ Xp u u) (tightBeta1 θ Xp u u) v ∈
          shiftedSimplex (tightAlpha1 θ Xp u u) (tightBeta1 θ Xp u u) := by
        rw [shiftedSimplex_eq_convexHull_vertices (tightScale1_nonneg θ Xp u u)]
        exact subset_convexHull ℝ _ ⟨v, rfl⟩
      rw [tightSimplex1_self, Set.mem_singleton_iff] at hm
      exact hm
    have ha : tightAlpha2 θ Xp u u =
        -matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) := by
      ext ⟨i, j⟩
      simp only [tightAlpha2_apply, h1, vecToMat_matToVec, stage2MatRLower_self,
        Finset.sup'_const, PiLp.neg_apply, matToVec_apply]
    have hb : tightBeta2 θ Xp u u =
        ∑ ij, matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) ij := by
      simp only [tightBeta2_def, h1, vecToMat_matToVec, stage2MatRUpper_self,
        Finset.sup'_const, matToVec_apply, Fintype.sum_prod_type]
    rw [ha, hb]
    exact simplexScale_neg_sum _
  have hs3_diag : ∀ u : Vec p,
      simplexScale (tightAlpha3 θ Xp u u) (tightBeta3 θ Xp u u) = 0 := fun u ↦ by
    have h1 : ∀ v : Option (Fin (w + p) × Fin (w + p)),
        simplexVertex (tightAlpha2 θ Xp u u) (tightBeta2 θ Xp u u) v =
          matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ • attnLogits θ (embedZ1 θ Xp u))) := fun v ↦ by
      have hm : simplexVertex (tightAlpha2 θ Xp u u) (tightBeta2 θ Xp u u) v ∈
          shiftedSimplex (tightAlpha2 θ Xp u u) (tightBeta2 θ Xp u u) := by
        rw [shiftedSimplex_eq_convexHull_vertices (tightScale2_nonneg θ Xp u u)]
        exact subset_convexHull ℝ _ ⟨v, rfl⟩
      rw [tightSimplex2_self, Set.mem_singleton_iff] at hm
      exact hm
    have ha : tightAlpha3 θ Xp u u = -matToVec (scaledAttnScore θ (embedZ1 θ Xp u)) := by
      ext ⟨i, j⟩
      simp only [tightAlpha3_apply, h1, vecToMat_matToVec, stage3SLower_self,
        Finset.sup'_const, scaledAttnScore_def, PiLp.neg_apply, matToVec_apply]
    have hb : tightBeta3 θ Xp u u =
        ∑ ij, matToVec (scaledAttnScore θ (embedZ1 θ Xp u)) ij := by
      simp only [tightBeta3_def, h1, vecToMat_matToVec, stage3SUpper_self,
        Finset.sup'_const, scaledAttnScore_def, matToVec_apply, Fintype.sum_prod_type]
    rw [ha, hb]
    exact simplexScale_neg_sum _
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_squeeze_zero
      (by simpa only [mul_zero] using (traj.tendsto_diag_zero hlam hs1_cont hs1_diag).const_mul 2)
      (fun _ ↦ Metric.diam_nonneg) (fun k ↦ ?_)
    have hle := diam_shiftedSimplex_le
      (tightAlpha1 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
      (tightBeta1 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
    rwa [max_eq_right (tightScale1_nonneg _ _ _ _)] at hle
  · refine tendsto_squeeze_zero
      (by simpa only [mul_zero] using (traj.tendsto_diag_zero hlam hs2_cont hs2_diag).const_mul 2)
      (fun _ ↦ Metric.diam_nonneg) (fun k ↦ ?_)
    have hle := diam_shiftedSimplex_le
      (tightAlpha2 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
      (tightBeta2 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
    rwa [max_eq_right (tightScale2_nonneg _ _ _ _)] at hle
  · refine tendsto_squeeze_zero
      (by simpa only [mul_zero] using (traj.tendsto_diag_zero hlam hs3_cont hs3_diag).const_mul 2)
      (fun _ ↦ Metric.diam_nonneg) (fun k ↦ ?_)
    have hle := diam_shiftedSimplex_le
      (tightAlpha3 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
      (tightBeta3 θ Xp (traj.uSeq k) (traj.uSeq (k + 1)))
    rwa [max_eq_right (tightScale3_nonneg _ _ _ _)] at hle

/-- **Fixed-point optimality at cluster points**: if `uStar` is a cluster point of `traj.uSeq`
(`0 < lam`), then `singletonIterate θ Xp uStar` is a global minimizer of the Algorithm 1
subproblem linearized at `uStar` (`root.tex` line 816). -/
theorem CcpTrajectory.isMinOn_singletonIterate_at_cluster {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {yRef : Vec p} {uPrev lam : ℝ}
    (traj : CcpTrajectory θ Xp yRef uPrev lam) (hlam : 0 < lam)
    {uStar : Vec p} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (traj.uSeq ∘ φ) atTop (nhds uStar)) :
    IsMinOn (ccpSubCost θ Xp yRef uPrev lam)
      {d | IsCcpFeasible θ Xp uStar d} (singletonIterate θ Xp uStar) := by
  intro d hd
  rw [ccpSubCost_singletonIterate]
  have htight_star : ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uStar (ccpU d)) ≤
      ccpSubCost θ Xp yRef uPrev lam d :=
    ccpSubCost_tightIterate_le (yRef := yRef) (uPrev := uPrev) (lam := lam) hd
  have hle_seq : ∀ k : ℕ, traj.subCost (φ k) ≤
      ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp (traj.uSeq (φ k)) (ccpU d)) :=
    fun k ↦ traj.isMin (φ k) (tightIterate_feasible θ Xp (traj.uSeq (φ k)) (ccpU d))
  have hlim_lhs : Tendsto (fun k ↦ traj.subCost (φ k)) atTop
      (nhds (mpcCost θ Xp yRef uPrev lam uStar)) := by
    have hlim_mpc : Tendsto (fun k ↦ mpcCost θ Xp yRef uPrev lam (traj.uSeq (φ k))) atTop
        (nhds (mpcCost θ Xp yRef uPrev lam uStar)) :=
      (continuous_mpcCost θ Xp yRef uPrev lam).continuousAt.tendsto.comp hφ_lim
    have hlim_mpc_all : Tendsto (fun k ↦ mpcCost θ Xp yRef uPrev lam (traj.uSeq (φ k))) atTop
        (nhds (⨅ k, traj.subCost k)) :=
      (traj.tendsto_mpcCost hlam.le).comp hφ_mono.tendsto_atTop
    have heq_lim : mpcCost θ Xp yRef uPrev lam uStar = ⨅ k, traj.subCost k :=
      tendsto_nhds_unique hlim_mpc hlim_mpc_all
    rw [heq_lim]
    exact (traj.tendsto_subCost hlam.le).comp hφ_mono.tendsto_atTop
  have hcont_uLin : Continuous ((fun q : Vec p × Vec p ↦
      ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp q.1 q.2)) ∘
      (fun uLin : Vec p ↦ (uLin, ccpU d))) :=
    (continuous_ccpSubCost_tightIterate_prod θ Xp yRef uPrev lam).comp
      (continuous_id.prodMk continuous_const)
  have hlim_rhs : Tendsto (fun k ↦
      ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp (traj.uSeq (φ k)) (ccpU d))) atTop
      (nhds (ccpSubCost θ Xp yRef uPrev lam (tightIterate θ Xp uStar (ccpU d)))) :=
    hcont_uLin.continuousAt.tendsto.comp hφ_lim
  exact (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_seq)).trans
    htight_star

end ConvergenceAnalysis

end Papers.arxiv_2605_14846

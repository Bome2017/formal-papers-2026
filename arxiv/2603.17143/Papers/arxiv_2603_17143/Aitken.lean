module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Irina Tezaur, "On the
   role of relaxation and acceleration in the non-overlapping Schwarz alternating method for
   coupling", arXiv:2603.17143 (v1), https://arxiv.org/abs/2603.17143. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Defs
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2603_17143.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aitken Acceleration, Quasi-Newton Secant Least Squares, and Nonlinear Counterexample

This module formalizes vector Aitken acceleration, its Appendix A least-squares secant derivation,
the Remark 4 augmented state-space operator, the Algorithm 3 warmup/safeguard schedule, the scalar
Q-order definition, and the coupled 1D nonlinear elliptic BVP counterexample to Q-order $p = 2$ for
Algorithm 3 in Giulia Sambataro and Irina Tezaur, *On the role of relaxation and acceleration in
the non-overlapping Schwarz alternating method for coupling* (`arXiv:2603.17143v1`), proved under
standard Lean axioms.

## Main declarations

- **Section 2.4.1 & Appendix A (`\label{sec:aitken}`, `\label{app:aitken}`)**:
  `Papers.«arxiv-2603.17143».interfaceJump`,
  `Papers.«arxiv-2603.17143».andersonResidual_eq_zero_iff_isFixedPt`,
  `Papers.«arxiv-2603.17143».aitkenSecantObj`,
  `Papers.«arxiv-2603.17143».aitkenVecParam`, `Papers.«arxiv-2603.17143».aitkenParam`,
  `Papers.«arxiv-2603.17143».isLeast_aitkenSecantObj`, `Papers.«arxiv-2603.17143».aitkenStep`,
  `Papers.«arxiv-2603.17143».aitkenAugOp`, `Papers.«arxiv-2603.17143».aitkenClampedRho`,
  `Papers.«arxiv-2603.17143».exists_aitkenParam_outside_Icc`,
  `Papers.«arxiv-2603.17143».IsAitkenScheduleSeq`, `Papers.«arxiv-2603.17143».aitkenScheduleSeq`,
  `Papers.«arxiv-2603.17143».alg3PrintedLine8NotFixedPt`.
- **Section 2.4.2 scalar secant formulas, $p$-order definition, and nonlinear BVP counterexample**:
  `Papers.«arxiv-2603.17143».aitkenParam_real_eq_neg_div`,
  `Papers.«arxiv-2603.17143».aitkenStep_real_eq_secant`,
  `Papers.«arxiv-2603.17143».HasConvOrder`, `Papers.«arxiv-2603.17143».nonlinearCompliance`,
  `Papers.«arxiv-2603.17143».nonlinearSchwarzOp`,
  `Papers.«arxiv-2603.17143».nonlinearCounterexampleSeq`,
  `Papers.«arxiv-2603.17143».nonlinearCounterexample_fails_order_two`,
  `Papers.«arxiv-2603.17143».not_hasConvOrder_two_nonlinearCounterexampleSeq`.

## Source correspondence

- Section 2.4.1 & Appendix A (`\label{sec:aitken}`, `\eqref{eq:int_jump}`, `\eqref{eq:aitken}`,
  `\eqref{eq:aitken_of}`, `Remark 4` `\eqref{eq:fake_fixed_point_aitken}`, `Algorithm 3`
  `\label{alg:aitken}`, `Remark 5` `\label{remark:aitken_bounds}`, `\label{app:aitken}`,
  `\eqref{eq:quasi_newton_aitken}`): `interfaceJump`, `interfaceJump_nonconfTrace`,
  `interfaceJump_conforming`, `aitkenQuasiNewton_diff_eq`, `aitkenSecantObj`, `aitkenVecParam`,
  `aitkenParam`, `inner_aitkenVecParam_orthog`, `aitkenSecantObj_eq_min_add_sq`,
  `isLeast_aitkenSecantObj`, `aitkenSecantObj_le_min_iff`, `aitkenStep`, `aitkenAugOp`,
  `two_step_aitken_iff_aitkenAugOp`, `aitkenClampedRho`, `exists_aitkenParam_outside_Icc`,
  `IsAitkenScheduleSeq`, `aitkenScheduleSeq`, `alg3PrintedLine8NotFixedPt`.
- Section 2.4.2 (`\label{sec:aitken_conv_rate}`, Theorem 1 `\label{thm:aitken_conv}`):
  `aitkenParam_real_eq_neg_div`, `aitkenStep_real_eq_secant`, `HasConvOrder`,
  `hasConvOrder_iff_div_le_of_eventually_ne`, `nonlinearCompliance`, `nonlinearSchwarzOp`,
  `nonlinearCounterexampleSeq`, `not_hasConvOrder_two_nonlinearCounterexampleSeq` (with repaired
  positive theorems proved in `Papers.«arxiv-2603.17143».AitkenConvergence`).
-/

public section

namespace Papers.arxiv_2603_17143

section VectorAitken

variable {E : Type*} [AddCommGroup E]

/-- Interface trace jump $\mathcal{E}(y_1, y_2) = y_2 - y_1$ across a coupled interface. -/
def interfaceJump (y₁ y₂ : E) : E := y₂ - y₁
theorem interfaceJump_def : interfaceJump (E := E) = fun y₁ y₂ ↦ y₂ - y₁ := by rfl
@[simp, grind =] theorem interfaceJump_apply (y₁ y₂ : E) : interfaceJump y₁ y₂ = y₂ - y₁ := by rfl

/-- Non-conforming interface jump identity $\mathcal{E}(\gamma_1^2(u_1), \gamma_2(u_2)) =
\gamma_2(u_2) - \Pi_{21}(\gamma_1(u_1))$. -/
theorem interfaceJump_nonconfTrace {V₁ V₂ U₁ : Type*} (P₂₁ : U₁ → E) (γ₁ : V₁ → U₁)
    (γ₂ : V₂ → E) (u₁ : V₁) (u₂ : V₂) :
    interfaceJump (nonconfTrace P₂₁ γ₁ u₁) (γ₂ u₂) = γ₂ u₂ - P₂₁ (γ₁ u₁) := by
  simp only [interfaceJump_apply, nonconfTrace_apply]

/-- Conforming interface jump identity $\mathcal{E}(g, T(g)) = T(g) - g$. -/
theorem interfaceJump_conforming (T : E → E) (g : E) :
    interfaceJump g (T g) = andersonResidual T g := by rfl

/-- Fixed-point characterization via vanishing interface residual. -/
theorem andersonResidual_eq_zero_iff_isFixedPt {T : E → E} {g : E} :
    andersonResidual T g = 0 ↔ Function.IsFixedPt T g := by
  rw [andersonResidual_apply, sub_eq_zero, Function.IsFixedPt]

end VectorAitken

section QuasiNewtonSecant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Difference of consecutive scalar-identity quasi-Newton predictors $g + \rho r$. -/
theorem aitkenQuasiNewton_diff_eq (ρ : ℝ) (gPrev gCurr rPrev rCurr : H) :
    (gCurr + ρ • rCurr) - (gPrev + ρ • rPrev) = (gCurr - gPrev) + ρ • (rCurr - rPrev) := by
  rw [smul_sub]; abel

/-- Squared-norm secant least-squares objective $\mathcal{J}(\rho) = \|d + \rho \delta\|^2$. -/
def aitkenSecantObj (d δ : H) (ρ : ℝ) : ℝ := ‖d + ρ • δ‖ ^ 2
theorem aitkenSecantObj_def (d δ : H) : aitkenSecantObj d δ = fun ρ ↦ ‖d + ρ • δ‖ ^ 2 := by rfl
@[simp, grind =]
theorem aitkenSecantObj_apply (d δ : H) (ρ : ℝ) : aitkenSecantObj d δ ρ = ‖d + ρ • δ‖ ^ 2 := by rfl

/-- Vector Aitken scalar parameter $\rho = -\langle \delta, d \rangle / \|\delta\|^2$. -/
noncomputable def aitkenVecParam (d δ : H) : ℝ := -inner ℝ δ d / ‖δ‖ ^ 2
theorem aitkenVecParam_def : aitkenVecParam (H := H) = fun d δ ↦ -inner ℝ δ d / ‖δ‖ ^ 2 := by rfl
@[simp, grind =]
theorem aitkenVecParam_apply (d δ : H) : aitkenVecParam d δ = -inner ℝ δ d / ‖δ‖ ^ 2 := by rfl

/-- Dynamic Aitken relaxation parameter for $T : H \to H$ on consecutive iterates. -/
noncomputable def aitkenParam (T : H → H) (gPrev gCurr : H) : ℝ :=
  aitkenVecParam (gCurr - gPrev) (andersonResidual T gCurr - andersonResidual T gPrev)
theorem aitkenParam_def (T : H → H) : aitkenParam T = fun gPrev gCurr ↦
    aitkenVecParam (gCurr - gPrev) (andersonResidual T gCurr - andersonResidual T gPrev) := by rfl
@[simp, grind =] theorem aitkenParam_apply (T : H → H) (gPrev gCurr : H) :
    aitkenParam T gPrev gCurr =
      aitkenVecParam (gCurr - gPrev) (andersonResidual T gCurr - andersonResidual T gPrev) := by rfl

/-- Single-secant quasi-Newton orthogonality: $d + \rho^\star \delta \perp \delta$ for
$\delta \ne 0$. -/
theorem inner_aitkenVecParam_orthog (d : H) {δ : H} (hδ : δ ≠ 0) :
    inner ℝ (d + aitkenVecParam d δ • δ) δ = 0 := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm,
    aitkenVecParam_apply, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hδ)),
    add_neg_cancel]

/-- Completion of the square for `aitkenSecantObj` whenever $\delta \ne 0$. -/
theorem aitkenSecantObj_eq_min_add_sq (d : H) {δ : H} (hδ : δ ≠ 0) (ρ : ℝ) :
    aitkenSecantObj d δ ρ =
      aitkenSecantObj d δ (aitkenVecParam d δ) + ‖δ‖ ^ 2 * (ρ - aitkenVecParam d δ) ^ 2 := by
  set ρ₀ := aitkenVecParam d δ
  have hsplit : d + ρ • δ = (d + ρ₀ • δ) + (ρ - ρ₀) • δ := by rw [sub_smul]; abel
  simp only [aitkenSecantObj_apply]
  rw [hsplit, norm_add_sq_real, real_inner_smul_right, inner_aitkenVecParam_orthog d hδ,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Global minimization of `aitkenSecantObj d δ` at `aitkenVecParam d δ` when $\delta \ne 0$. -/
theorem isLeast_aitkenSecantObj (d : H) {δ : H} (hδ : δ ≠ 0) :
    IsLeast (Set.range (aitkenSecantObj d δ)) (aitkenSecantObj d δ (aitkenVecParam d δ)) := by
  refine ⟨⟨aitkenVecParam d δ, rfl⟩, fun _ ⟨ρ, hρ⟩ ↦ ?_⟩
  rw [← hρ, aitkenSecantObj_eq_min_add_sq d hδ ρ]
  linarith [show 0 ≤ ‖δ‖ ^ 2 * (ρ - aitkenVecParam d δ) ^ 2 by positivity]

/-- Uniqueness of the global minimizer `aitkenVecParam d δ` when $\delta \ne 0$. -/
theorem aitkenSecantObj_le_min_iff (d : H) {δ : H} (hδ : δ ≠ 0) (ρ : ℝ) :
    aitkenSecantObj d δ ρ ≤ aitkenSecantObj d δ (aitkenVecParam d δ) ↔
      ρ = aitkenVecParam d δ := by
  rw [aitkenSecantObj_eq_min_add_sq d hδ ρ]
  have hpos : 0 < ‖δ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hδ)
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  have hsq : (ρ - aitkenVecParam d δ) ^ 2 ≤ 0 := by nlinarith
  have h0 : ρ - aitkenVecParam d δ = 0 := by nlinarith [sq_nonneg (ρ - aitkenVecParam d δ)]
  linarith

/-- Dynamic Aitken fixed-point update $g_{\mathrm{curr}} + \rho (T(g_{\mathrm{curr}}) -
g_{\mathrm{curr}})$. -/
noncomputable def aitkenStep (T : H → H) (gPrev gCurr : H) : H :=
  gCurr + aitkenParam T gPrev gCurr • andersonResidual T gCurr
theorem aitkenStep_def (T : H → H) : aitkenStep T = fun gPrev gCurr ↦
    gCurr + aitkenParam T gPrev gCurr • andersonResidual T gCurr := by rfl
@[simp, grind =] theorem aitkenStep_apply (T : H → H) (gPrev gCurr : H) :
    aitkenStep T gPrev gCurr = gCurr + aitkenParam T gPrev gCurr • andersonResidual T gCurr :=
  by rfl

/-- Equivalence between `aitkenStep` and `krasnoselskiiAvg` with dynamic weight `aitkenParam`. -/
theorem aitkenStep_eq_krasnoselskiiAvg (T : H → H) (gPrev gCurr : H) :
    aitkenStep T gPrev gCurr = krasnoselskiiAvg (aitkenParam T gPrev gCurr) T gCurr := by
  simp only [aitkenStep_apply, krasnoselskiiAvg_apply, andersonResidual_apply, sub_smul,
    smul_sub, one_smul]; abel

/-- Fixed-point preservation of `aitkenStep` in its current-iterate slot. -/
theorem aitkenStep_of_isFixedPt_right {T : H → H} (gPrev : H) {gStar : H}
    (hFix : Function.IsFixedPt T gStar) : aitkenStep T gPrev gStar = gStar := by
  rw [aitkenStep_apply, andersonResidual_eq_zero_iff_isFixedPt.mpr hFix, smul_zero, add_zero]

/-- Augmented state-space operator $\bar{T}_{\mathrm{Ait}}(v_1, v_2) =
(\mathrm{aitkenStep}(T, v_2, v_1), v_1)$ on $H \times H$ recasting the two-step dynamic Aitken
recurrence as a one-step iteration. -/
noncomputable def aitkenAugOp (T : H → H) (v : H × H) : H × H :=
  (aitkenStep T v.2 v.1, v.1)
theorem aitkenAugOp_def (T : H → H) :
    aitkenAugOp T = fun v ↦ (aitkenStep T v.2 v.1, v.1) := by rfl
@[simp, grind =] theorem aitkenAugOp_apply (T : H → H) (v : H × H) :
    aitkenAugOp T v = (aitkenStep T v.2 v.1, v.1) := by rfl

/-- Equivalence between the two-step dynamic Aitken recurrence and the one-step iteration of
`aitkenAugOp T` on `(g k, g (k - 1))`. -/
theorem two_step_aitken_iff_aitkenAugOp (T : H → H) (g : ℕ → H) (k₀ : ℕ) :
    (∀ k ≥ k₀, g (k + 1) = aitkenStep T (g (k - 1)) (g k)) ↔
      (∀ k ≥ k₀, (g (k + 1), g k) = aitkenAugOp T (g k, g (k - 1))) := by
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [aitkenAugOp_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

/-- Every diagonal pair `(gStar, gStar)` at a fixed point of `T` is fixed by `aitkenAugOp T`. -/
theorem isFixedPt_aitkenAugOp_of_isFixedPt {T : H → H} {gStar : H}
    (hFix : Function.IsFixedPt T gStar) : Function.IsFixedPt (aitkenAugOp T) (gStar, gStar) := by
  change aitkenAugOp T (gStar, gStar) = (gStar, gStar)
  rw [aitkenAugOp_apply, aitkenStep_of_isFixedPt_right gStar hFix]

/-- Safeguard clamping rule mapping $\rho > 1$ to $1$ and $\rho < 0$ back to $\rho_1$. -/
noncomputable def aitkenClampedRho (ρ₁ ρ : ℝ) : ℝ :=
  if 1 < ρ then 1 else if ρ < 0 then ρ₁ else ρ
theorem aitkenClampedRho_def :
    aitkenClampedRho = fun ρ₁ ρ ↦ if 1 < ρ then 1 else if ρ < 0 then ρ₁ else ρ := by rfl
@[simp, grind =] theorem aitkenClampedRho_apply (ρ₁ ρ : ℝ) :
    aitkenClampedRho ρ₁ ρ = if 1 < ρ then 1 else if ρ < 0 then ρ₁ else ρ := by rfl

/-- Whenever $\rho_1 \in [0, 1]$, `aitkenClampedRho ρ₁ ρ` lies in $[0, 1]$. -/
theorem aitkenClampedRho_mem_Icc {ρ₁ : ℝ} (hρ₁ : ρ₁ ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) :
    aitkenClampedRho ρ₁ ρ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [aitkenClampedRho_apply]; split_ifs with h₁ h₂
  · exact ⟨by norm_num, by norm_num⟩
  · exact hρ₁
  · exact ⟨not_lt.mp h₂, not_lt.mp h₁⟩

/-- Whenever $\rho \in [0, 1]$, `aitkenClampedRho` leaves $\rho$ unchanged. -/
theorem aitkenClampedRho_eq_self {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (ρ₁ : ℝ) :
    aitkenClampedRho ρ₁ ρ = ρ := by
  rcases hρ with ⟨h₀, h₁⟩
  rw [aitkenClampedRho_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h₁)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h₀))]

/-- The raw Aitken parameter `aitkenParam` is neither bounded above by $1$ nor bounded below by
$0$, taking value $2 > 1$ on $T(x) = x / 2$ and $-1 < 0$ on $T(x) = 2 x$. -/
theorem exists_aitkenParam_outside_Icc :
    aitkenParam (fun x : ℝ ↦ x / 2) 0 1 = 2 ∧ 1 < aitkenParam (fun x : ℝ ↦ x / 2) 0 1 ∧
      aitkenParam (fun x : ℝ ↦ 2 * x) 0 1 = -1 ∧ aitkenParam (fun x : ℝ ↦ 2 * x) 0 1 < 0 := by
  have hinner : ∀ a b : ℝ, inner ℝ a b = a * b := fun a b ↦ by
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
  simp only [aitkenParam_apply, aitkenVecParam_apply, andersonResidual_apply, hinner,
    Real.norm_eq_abs, sq_abs]
  norm_num

/-- One-based Aitken-accelerated Schwarz iteration schedule with warmup threshold $N_0$. -/
def IsAitkenScheduleSeq (T : H → H) (ρ₁ : ℝ) (N₀ : ℕ) (g : ℕ → H) : Prop :=
  (∀ k : ℕ, 1 ≤ k → (k = 1 ∨ k < N₀) → g (k + 1) = krasnoselskiiAvg ρ₁ T (g k)) ∧
    (∀ k : ℕ, 2 ≤ k → N₀ ≤ k → g (k + 1) = aitkenStep T (g (k - 1)) (g k))

@[simp, grind =] theorem isAitkenScheduleSeq_iff {T : H → H} {ρ₁ : ℝ} {N₀ : ℕ} {g : ℕ → H} :
    IsAitkenScheduleSeq T ρ₁ N₀ g ↔
      (∀ k : ℕ, 1 ≤ k → (k = 1 ∨ k < N₀) → g (k + 1) = krasnoselskiiAvg ρ₁ T (g k)) ∧
        (∀ k : ℕ, 2 ≤ k → N₀ ≤ k → g (k + 1) = aitkenStep T (g (k - 1)) (g k)) := Iff.rfl

/-- Auxiliary two-term state generator for `aitkenScheduleSeq`. -/
private noncomputable def aitkenSchedulePair (T : H → H) (ρ₁ : ℝ) (N₀ : ℕ) (g₁ : H) : ℕ → H × H
  | 0 | 1 => (g₁, g₁)
  | 2 => (g₁, krasnoselskiiAvg ρ₁ T g₁)
  | k + 3 => let p := aitkenSchedulePair T ρ₁ N₀ g₁ (k + 2)
      (p.2, if k + 2 < N₀ then krasnoselskiiAvg ρ₁ T p.2 else aitkenStep T p.1 p.2)

/-- Canonical sequence generated from $g_1$ by the Aitken-accelerated Schwarz warmup schedule. -/
noncomputable def aitkenScheduleSeq (T : H → H) (ρ₁ : ℝ) (N₀ : ℕ) (g₁ : H) (k : ℕ) : H :=
  (aitkenSchedulePair T ρ₁ N₀ g₁ k).2

@[simp, grind =] theorem aitkenScheduleSeq_zero (T : H → H) (ρ₁ : ℝ) (N₀ : ℕ) (g₁ : H) :
    aitkenScheduleSeq T ρ₁ N₀ g₁ 0 = g₁ := by rfl

@[simp, grind =] theorem aitkenScheduleSeq_one (T : H → H) (ρ₁ : ℝ) (N₀ : ℕ) (g₁ : H) :
    aitkenScheduleSeq T ρ₁ N₀ g₁ 1 = g₁ := by rfl

@[simp, grind =] theorem aitkenScheduleSeq_two (T : H → H) (ρ₁ : ℝ) (N₀ : ℕ) (g₁ : H) :
    aitkenScheduleSeq T ρ₁ N₀ g₁ 2 = krasnoselskiiAvg ρ₁ T g₁ := by rfl

private theorem aitkenSchedulePair_fst (T : H → H) (ρ₁ : ℝ) (N₀ : ℕ) (g₁ : H) :
    ∀ m : ℕ, (aitkenSchedulePair T ρ₁ N₀ g₁ (m + 2)).1 = aitkenScheduleSeq T ρ₁ N₀ g₁ (m + 1)
  | 0 | _ + 1 => rfl

/-- The canonical sequence `aitkenScheduleSeq T ρ₁ N₀ g₁` satisfies `IsAitkenScheduleSeq`. -/
theorem isAitkenScheduleSeq_aitkenScheduleSeq (T : H → H) (ρ₁ : ℝ) (N₀ : ℕ) (g₁ : H) :
    IsAitkenScheduleSeq T ρ₁ N₀ (aitkenScheduleSeq T ρ₁ N₀ g₁) := by
  refine ⟨fun k hk hcond ↦ ?_, fun k hk2 hN ↦ ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | _
    · rfl
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      exact ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.resolve_left (by omega)) h)
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    change (if m + 2 < N₀ then _ else aitkenStep T
      (aitkenSchedulePair T ρ₁ N₀ g₁ (m + 2)).1 (aitkenScheduleSeq T ρ₁ N₀ g₁ (m + 2))) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hN)), aitkenSchedulePair_fst]; rfl

/-- Scalar witness showing that $(1 - \rho) g^\star + \rho (T(g^\star) - g^\star)$ fails to fix
$g^\star = 1/2$ for $T(g) = 1 - g$ and $\rho = 1/2$, unlike `krasnoselskiiAvg` and `aitkenStep`. -/
theorem alg3PrintedLine8NotFixedPt :
    let T : ℝ → ℝ := fun g ↦ 1 - g
    Function.IsFixedPt T (1 / 2) ∧ (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      (1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (T (1 / 2) - 1 / 2) ≠ 1 / 2 ∧
      krasnoselskiiAvg (1 / 2) T (1 / 2) = 1 / 2 ∧ aitkenStep T (1 / 2) (1 / 2) = 1 / 2 :=
  ⟨by norm_num [Function.IsFixedPt], ⟨by norm_num, by norm_num⟩, by norm_num,
    isFixedPt_krasnoselskiiAvg_of_isFixedPt (by norm_num [Function.IsFixedPt]) (1 / 2),
    aitkenStep_of_isFixedPt_right (1 / 2) (by norm_num [Function.IsFixedPt])⟩

end QuasiNewtonSecant

section ScalarSecantAndOrder

/-- On $\mathbb{R}$, `aitkenVecParam d δ` simplifies to $-d / \delta$ whenever $\delta \ne 0$. -/
theorem aitkenVecParam_real_eq_neg_div (d : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    aitkenVecParam d δ = -d / δ := by
  rw [aitkenVecParam_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real, Real.norm_eq_abs, sq_abs]; field_simp [hδ]

/-- Scalar secant slope formula for `aitkenParam` when consecutive residuals differ. -/
theorem aitkenParam_real_eq_neg_div (T : ℝ → ℝ) {gPrev gCurr : ℝ}
    (hδ : andersonResidual T gCurr ≠ andersonResidual T gPrev) :
    aitkenParam T gPrev gCurr =
      -(gCurr - gPrev) / (andersonResidual T gCurr - andersonResidual T gPrev) :=
  aitkenVecParam_real_eq_neg_div (gCurr - gPrev) (sub_ne_zero.mpr hδ)

/-- Scalar secant update formula for `aitkenStep` when consecutive residuals differ. -/
theorem aitkenStep_real_eq_secant (T : ℝ → ℝ) {gPrev gCurr : ℝ}
    (hδ : andersonResidual T gCurr ≠ andersonResidual T gPrev) :
    aitkenStep T gPrev gCurr = gCurr - (gCurr - gPrev) * andersonResidual T gCurr /
        (andersonResidual T gCurr - andersonResidual T gPrev) := by
  rw [aitkenStep_apply, aitkenParam_real_eq_neg_div T hδ, smul_eq_mul]; ring

/-- Exact cross-error representation of `aitkenStep T gPrev gCurr - gStar` on $\mathbb{R}$. -/
theorem aitkenStep_real_sub_fixedPt (T : ℝ → ℝ) (gStar : ℝ) {gPrev gCurr : ℝ}
    (hδ : andersonResidual T gCurr ≠ andersonResidual T gPrev) :
    aitkenStep T gPrev gCurr - gStar =
      ((gPrev - gStar) * (T gCurr - gStar) - (gCurr - gStar) * (T gPrev - gStar)) /
        (andersonResidual T gCurr - andersonResidual T gPrev) := by
  have hne : andersonResidual T gCurr - andersonResidual T gPrev ≠ 0 := sub_ne_zero.mpr hδ
  rw [aitkenStep_real_eq_secant T hδ]; simp only [andersonResidual_apply] at hne ⊢
  field_simp [hne]; ring

/-- Convergence of a scalar sequence $g_k \to g^\star$ with Q-order $p$. -/
def HasConvOrder (g : ℕ → ℝ) (gStar : ℝ) (p : ℝ) : Prop :=
  Filter.Tendsto g Filter.atTop (nhds gStar) ∧
    ∃ c > 0, (p = 1 → c < 1) ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, |g (k + 1) - gStar| ≤ c * |g k - gStar| ^ p

@[simp, grind =] theorem hasConvOrder_iff {g : ℕ → ℝ} {gStar p : ℝ} :
    HasConvOrder g gStar p ↔ Filter.Tendsto g Filter.atTop (nhds gStar) ∧
      ∃ c > 0, (p = 1 → c < 1) ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
        |g (k + 1) - gStar| ≤ c * |g k - gStar| ^ p := Iff.rfl

/-- Equivalence between the ratio bound and the division-free $p$-order inequality for
$x \ne g^\star$. -/
theorem abs_sub_div_rpow_le_iff {x y gStar c p : ℝ} (hx : x ≠ gStar) :
    |y - gStar| / |x - gStar| ^ p ≤ c ↔ |y - gStar| ≤ c * |x - gStar| ^ p :=
  div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) p)

/-- Equivalence of `HasConvOrder` with the ratio definition when $g_k \ne g^\star$ eventually. -/
theorem hasConvOrder_iff_div_le_of_eventually_ne {g : ℕ → ℝ} {gStar p : ℝ}
    (hne : ∀ᶠ k in Filter.atTop, g k ≠ gStar) :
    HasConvOrder g gStar p ↔ Filter.Tendsto g Filter.atTop (nhds gStar) ∧
      ∃ c > 0, (p = 1 → c < 1) ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
        |g (k + 1) - gStar| / |g k - gStar| ^ p ≤ c := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hne
  exact ⟨fun ⟨ht, c, hc, hc1, k₀, hk⟩ ↦ ⟨ht, c, hc, hc1, max k₀ N, fun k hkm ↦
      (abs_sub_div_rpow_le_iff (hN k (le_of_max_le_right hkm))).mpr
        (hk k (le_of_max_le_left hkm))⟩,
    fun ⟨ht, c, hc, hc1, k₀, hk⟩ ↦ ⟨ht, c, hc, hc1, max k₀ N, fun k hkm ↦
      (abs_sub_div_rpow_le_iff (hN k (le_of_max_le_right hkm))).mp
        (hk k (le_of_max_le_left hkm))⟩⟩

/-- Characterization of linear convergence ($p = 1$). -/
theorem hasConvOrder_one_iff {g : ℕ → ℝ} {gStar : ℝ} :
    HasConvOrder g gStar 1 ↔ Filter.Tendsto g Filter.atTop (nhds gStar) ∧
      ∃ c, 0 < c ∧ c < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, |g (k + 1) - gStar| ≤ c * |g k - gStar| := by
  simp only [hasConvOrder_iff, forall_const, Real.rpow_one]

/-- Characterization of quadratic convergence ($p = 2$) with natural-number squaring. -/
theorem hasConvOrder_two_iff {g : ℕ → ℝ} {gStar : ℝ} :
    HasConvOrder g gStar 2 ↔ Filter.Tendsto g Filter.atTop (nhds gStar) ∧
      ∃ c > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, |g (k + 1) - gStar| ≤ c * |g k - gStar| ^ (2 : ℕ) := by
  simp only [hasConvOrder_iff, (by norm_num : (2 : ℝ) ≠ 1), IsEmpty.forall_iff, true_and,
    Real.rpow_two]

end ScalarSecantAndOrder

section NonlinearEllipticCounterexample

/-- Linear harmonic solution $u_1(x) = \frac{3}{2} g x$ on $[0, 2/3]$. -/
noncomputable def nonlinearBvpU1 (g x : ℝ) : ℝ := (3 / 2) * g * x
theorem nonlinearBvpU1_def (g : ℝ) : nonlinearBvpU1 g = fun x ↦ (3 / 2) * g * x := by rfl
@[simp, grind =] theorem nonlinearBvpU1_apply (g x : ℝ) : nonlinearBvpU1 g x = (3 / 2) * g * x :=
  by rfl

/-- Smooth strictly monotone constitutive compliance law on $[2/3, 1]$. -/
noncomputable def nonlinearCompliance (τ : ℝ) : ℝ :=
  τ - (3 / 10) * (((2 / 3) * τ) ^ 2 / (1 + ((2 / 3) * τ) ^ 2))
theorem nonlinearCompliance_def :
    nonlinearCompliance = fun τ ↦ τ - (3 / 10) * (((2 / 3) * τ) ^ 2 / (1 + ((2 / 3) * τ) ^ 2)) :=
  by rfl
@[simp, grind =] theorem nonlinearCompliance_apply (τ : ℝ) :
    nonlinearCompliance τ = τ - (3 / 10) * (((2 / 3) * τ) ^ 2 / (1 + ((2 / 3) * τ) ^ 2)) := by rfl

/-- Constant-strain Neumann solution $u_2(x) = \chi_2(\tau)(x - 1)$ on $[2/3, 1]$. -/
noncomputable def nonlinearBvpU2 (τ x : ℝ) : ℝ := nonlinearCompliance τ * (x - 1)
theorem nonlinearBvpU2_def (τ : ℝ) :
    nonlinearBvpU2 τ = fun x ↦ nonlinearCompliance τ * (x - 1) := by rfl
@[simp, grind =] theorem nonlinearBvpU2_apply (τ x : ℝ) :
    nonlinearBvpU2 τ x = nonlinearCompliance τ * (x - 1) := by rfl

/-- Coupled 1D Dirichlet–Neumann Schwarz interface operator at $\bar{x} = 2/3$. -/
noncomputable def nonlinearSchwarzOp (g : ℝ) : ℝ :=
  -(1 / 2) * g + (1 / 10) * (g ^ 2 / (1 + g ^ 2))
theorem nonlinearSchwarzOp_def :
    nonlinearSchwarzOp = fun g ↦ -(1 / 2) * g + (1 / 10) * (g ^ 2 / (1 + g ^ 2)) := by rfl
@[simp, grind =] theorem nonlinearSchwarzOp_apply (g : ℝ) :
    nonlinearSchwarzOp g = -(1 / 2) * g + (1 / 10) * (g ^ 2 / (1 + g ^ 2)) := by rfl

/-- Boundary values and interface flux of `nonlinearBvpU1`. -/
theorem nonlinearBvpU1_boundary_and_flux (g : ℝ) :
    nonlinearBvpU1 g 0 = 0 ∧ nonlinearBvpU1 g (2 / 3) = g ∧
      ∀ x : ℝ, HasDerivAt (nonlinearBvpU1 g) ((3 / 2) * g) x :=
  ⟨by norm_num, by simp only [nonlinearBvpU1_apply]; ring, fun x ↦ by
    rw [nonlinearBvpU1_def]
    exact ((hasDerivAt_id x).const_mul ((3 / 2) * g)).congr_deriv (by ring)⟩

private theorem abs_two_mul_le_two_thirds_one_add_sq_sq (s : ℝ) :
    -(2 / 3) * (1 + s ^ 2) ^ 2 ≤ 2 * s ∧ 2 * s ≤ (2 / 3) * (1 + s ^ 2) ^ 2 :=
  ⟨by nlinarith [sq_nonneg (s ^ 2 - 1 / 2), sq_nonneg (s + 1 / 2)],
   by nlinarith [sq_nonneg (s ^ 2 - 1 / 2), sq_nonneg (s - 1 / 2)]⟩

private theorem hasDerivAt_sq_div_one_add_sq (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / (1 + x ^ 2)) (2 * s / (1 + s ^ 2) ^ 2) s := by
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s :=
    (hasDerivAt_pow 2 s).congr_deriv (by ring)
  exact (hd1.div (hd1.const_add 1) hden).congr_deriv (by field_simp [hden]; ring)

/-- Explicit derivative of `nonlinearCompliance`. -/
theorem hasDerivAt_nonlinearCompliance (τ : ℝ) :
    HasDerivAt nonlinearCompliance
      (1 - (1 / 5) * (2 * ((2 / 3) * τ) / (1 + ((2 / 3) * τ) ^ 2) ^ 2)) τ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * x) (2 / 3) τ :=
    ((hasDerivAt_id τ).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
  have hcomp := (hasDerivAt_sq_div_one_add_sq ((2 / 3) * τ)).comp τ hlin
  rw [nonlinearCompliance_def]
  exact ((hasDerivAt_id τ).sub (hcomp.const_mul (3 / 10 : ℝ))).congr_deriv (by ring)

/-- Uniform positive ellipticity bounds $\frac{13}{15} \le \chi_2'(\tau) \le \frac{17}{15}$. -/
theorem deriv_nonlinearCompliance_bounds (τ : ℝ) :
    13 / 15 ≤ deriv nonlinearCompliance τ ∧ deriv nonlinearCompliance τ ≤ 17 / 15 := by
  rw [(hasDerivAt_nonlinearCompliance τ).deriv]; set s := (2 / 3) * τ
  have hden : 0 < (1 + s ^ 2) ^ 2 := by positivity
  obtain ⟨hlo, hhi⟩ := abs_two_mul_le_two_thirds_one_add_sq_sq s
  have hq1 := (le_div_iff₀ hden).mpr hlo; have hq2 := (div_le_iff₀ hden).mpr hhi
  constructor <;> linarith

/-- Strict monotonicity of `nonlinearCompliance`. -/
theorem strictMono_nonlinearCompliance : StrictMono nonlinearCompliance :=
  strictMono_of_deriv_pos (fun τ ↦ by linarith [(deriv_nonlinearCompliance_bounds τ).1])

/-- Coupled 1D BVP trace realization of `nonlinearSchwarzOp` at $\bar{x} = 2/3$. -/
theorem nonlinearSchwarzOp_eq_bvp_trace (g : ℝ) :
    nonlinearBvpU2 ((3 / 2) * g) 1 = 0 ∧
      (∀ x : ℝ, HasDerivAt (nonlinearBvpU2 ((3 / 2) * g))
        (nonlinearCompliance ((3 / 2) * g)) x) ∧
      nonlinearSchwarzOp g = nonlinearBvpU2 (deriv (nonlinearBvpU1 g) (2 / 3)) (2 / 3) := by
  refine ⟨by simp, fun x ↦ ?_, ?_⟩
  · rw [nonlinearBvpU2_def]
    exact (((hasDerivAt_id x).sub_const 1).const_mul _).congr_deriv (by ring)
  · rw [((nonlinearBvpU1_boundary_and_flux g).2.2 (2 / 3)).deriv]
    simp only [nonlinearSchwarzOp_apply, nonlinearBvpU2_apply, nonlinearCompliance_apply]
    rw [show (2 / 3 : ℝ) * ((3 / 2) * g) = g by ring]; ring

/-- Smoothness ($C^\infty$) of `nonlinearSchwarzOp` on $\mathbb{R}$. -/
theorem contDiff_nonlinearSchwarzOp : ContDiff ℝ (⊤ : ℕ∞) nonlinearSchwarzOp := by
  rw [nonlinearSchwarzOp_def]
  exact ContDiff.add (ContDiff.mul contDiff_const contDiff_id) (ContDiff.mul contDiff_const
    (ContDiff.div (contDiff_id.pow 2) (ContDiff.add contDiff_const (contDiff_id.pow 2))
      (fun _ ↦ by positivity)))

theorem nonlinearSchwarzOp_zero : nonlinearSchwarzOp 0 = 0 := by simp

/-- Exact derivative formula for `nonlinearSchwarzOp`. -/
theorem hasDerivAt_nonlinearSchwarzOp (g : ℝ) :
    HasDerivAt nonlinearSchwarzOp (-(1 / 2) + (1 / 5) * g / (1 + g ^ 2) ^ 2) g := by
  rw [nonlinearSchwarzOp_def]
  have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x) (-(1 / 2)) g :=
    ((hasDerivAt_id g).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  exact (hd1.add ((hasDerivAt_sq_div_one_add_sq g).const_mul (1 / 10 : ℝ))).congr_deriv (by ring)

@[simp] theorem deriv_nonlinearSchwarzOp_zero : deriv nonlinearSchwarzOp 0 = -1 / 2 := by
  rw [(hasDerivAt_nonlinearSchwarzOp 0).deriv]; norm_num

/-- Global contractivity of `nonlinearSchwarzOp` on $\mathbb{R}$ with factor $3/5$. -/
theorem contractingWith_nonlinearSchwarzOp : ContractingWith (3 / 5) nonlinearSchwarzOp := by
  refine ⟨by norm_num, lipschitzWith_iff_norm_sub_le.mpr (fun x y ↦ ?_)⟩
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hasDerivAt_nonlinearSchwarzOp z).differentiableAt) (fun z _ ↦ ?_)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [(hasDerivAt_nonlinearSchwarzOp z).deriv, Real.norm_eq_abs]
  have hden : 0 < (1 + z ^ 2) ^ 2 := by positivity
  obtain ⟨hlo, hhi⟩ := abs_two_mul_le_two_thirds_one_add_sq_sq z
  have hq1 : -(1 / 3) ≤ z / (1 + z ^ 2) ^ 2 := (le_div_iff₀ hden).mpr (by linarith)
  have hq2 : z / (1 + z ^ 2) ^ 2 ≤ 1 / 3 := (div_le_iff₀ hden).mpr (by linarith)
  change |-(1 / 2) + (1 / 5) * z / (1 + z ^ 2) ^ 2| ≤ (3 / 5 : ℝ)
  rw [show (1 / 5) * z / (1 + z ^ 2) ^ 2 = (1 / 5) * (z / (1 + z ^ 2) ^ 2) by ring, abs_le]
  constructor <;> linarith

/-- Unrelaxed Schwarz sequence ($g_{k+1} = T(g_k)$) for `nonlinearSchwarzOp` from $g_1 = 1/10$. -/
noncomputable def nonlinearUnrelaxedSeq (k : ℕ) : ℝ := nonlinearSchwarzOp^[k - 1] (1 / 10)
theorem nonlinearUnrelaxedSeq_def :
    nonlinearUnrelaxedSeq = fun k ↦ nonlinearSchwarzOp^[k - 1] (1 / 10) := by rfl
@[simp, grind =] theorem nonlinearUnrelaxedSeq_apply (k : ℕ) :
    nonlinearUnrelaxedSeq k = nonlinearSchwarzOp^[k - 1] (1 / 10) := by rfl

/-- Linear convergence ($p = 1$) and asymptotic error ratio $1/2$ of `nonlinearUnrelaxedSeq`. -/
theorem hasConvOrder_one_and_ratio_nonlinearUnrelaxedSeq :
    HasConvOrder nonlinearUnrelaxedSeq 0 1 ∧
      Filter.Tendsto (fun k ↦ |nonlinearUnrelaxedSeq (k + 1) - 0| / |nonlinearUnrelaxedSeq k - 0|)
        Filter.atTop (nhds (1 / 2)) := by
  have hfp := contractingWith_nonlinearSchwarzOp.fixedPoint_unique nonlinearSchwarzOp_zero
  have htend_it := contractingWith_nonlinearSchwarzOp.tendsto_iterate_fixedPoint (1 / 10)
  rw [← hfp] at htend_it
  have htend : Filter.Tendsto nonlinearUnrelaxedSeq Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp (by simpa [nonlinearUnrelaxedSeq] using htend_it)
  have hsucc : ∀ k ≥ 1, nonlinearUnrelaxedSeq (k + 1) =
      nonlinearSchwarzOp (nonlinearUnrelaxedSeq k) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp [nonlinearUnrelaxedSeq, Function.iterate_succ_apply']
  have hstep : ∀ k ≥ 1, |nonlinearUnrelaxedSeq (k + 1) - 0| ≤
      (3 / 5) * |nonlinearUnrelaxedSeq k - 0| := fun k hk ↦ by
    rw [hsucc k hk]
    have hlip := contractingWith_nonlinearSchwarzOp.2.norm_sub_le (nonlinearUnrelaxedSeq k) 0
    simpa [Real.norm_eq_abs, nonlinearSchwarzOp_zero] using hlip
  have hne : ∀ k ≥ 1, nonlinearUnrelaxedSeq k ≠ 0 := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp [nonlinearUnrelaxedSeq]
    | succ k hk ih =>
      rw [hsucc k hk]; intro h0
      have hden : 0 < 1 + nonlinearUnrelaxedSeq k ^ 2 := by positivity
      have hfac : nonlinearSchwarzOp (nonlinearUnrelaxedSeq k) = nonlinearUnrelaxedSeq k *
          (-(1 / 2) + (1 / 10) * (nonlinearUnrelaxedSeq k /
            (1 + nonlinearUnrelaxedSeq k ^ 2))) := by
        rw [nonlinearSchwarzOp_apply]; field_simp [ne_of_gt hden]
      rcases mul_eq_zero.mp (hfac ▸ h0) with h1 | h2
      · exact ih h1
      · have hbd : nonlinearUnrelaxedSeq k ≤ 1 * (1 + nonlinearUnrelaxedSeq k ^ 2) := by
          nlinarith [sq_nonneg (nonlinearUnrelaxedSeq k - 1)]
        linarith [(div_le_iff₀ hden).mpr hbd]
  refine ⟨hasConvOrder_one_iff.mpr ⟨htend, 3 / 5, by norm_num, by norm_num, 1, hstep⟩, ?_⟩
  have hrat : (fun k ↦ |-(1 / 2) + (1 / 10) *
      (nonlinearUnrelaxedSeq k / (1 + nonlinearUnrelaxedSeq k ^ 2))|) =ᶠ[Filter.atTop]
      (fun k ↦ |nonlinearUnrelaxedSeq (k + 1) - 0| / |nonlinearUnrelaxedSeq k - 0|) :=
    Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by
      dsimp only
      have hfac : nonlinearSchwarzOp (nonlinearUnrelaxedSeq k) = nonlinearUnrelaxedSeq k *
          (-(1 / 2) + (1 / 10) * (nonlinearUnrelaxedSeq k /
            (1 + nonlinearUnrelaxedSeq k ^ 2))) := by
        rw [nonlinearSchwarzOp_apply]
        field_simp [show 1 + nonlinearUnrelaxedSeq k ^ 2 ≠ 0 by positivity]
      rw [hsucc k hk, sub_zero, sub_zero, hfac, abs_mul,
        mul_div_cancel_left₀ _ (abs_ne_zero.mpr (hne k hk))]⟩
  refine Filter.Tendsto.congr' hrat ?_
  have hcont : Continuous (fun x : ℝ ↦ |-(1 / 2) + (1 / 10) * (x / (1 + x ^ 2))|) :=
    continuous_abs.comp (continuous_const.add (continuous_const.mul
      (continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun _ ↦ by positivity))))
  have hlim : Filter.Tendsto (fun k ↦ |-(1 / 2) + (1 / 10) *
      (nonlinearUnrelaxedSeq k / (1 + nonlinearUnrelaxedSeq k ^ 2))|)
      Filter.atTop (nhds |-(1 / 2) + (1 / 10) * ((0 : ℝ) / (1 + 0 ^ 2))|) :=
    (hcont.tendsto 0).comp htend
  norm_num at hlim; exact hlim

/-- Parameter bounds in $(0, 1)$ and exact rational secant identity for `nonlinearSchwarzOp`. -/
theorem aitkenStep_nonlinearSchwarzOp_eq {g₀ g₁ : ℝ} (hne : g₁ ≠ g₀) :
    aitkenParam nonlinearSchwarzOp g₀ g₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      aitkenStep nonlinearSchwarzOp g₀ g₁ =
        g₁ * g₀ * (1 - g₁ * g₀) / (-15 * (1 + g₁ ^ 2) * (1 + g₀ ^ 2) + (g₁ + g₀)) := by
  have hd0 : 0 < 1 + g₀ ^ 2 := by positivity
  have hd1 : 0 < 1 + g₁ ^ 2 := by positivity
  have hsum_le : |g₁ + g₀| ≤ (1 + g₁ ^ 2) * (1 + g₀ ^ 2) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (g₁ + 1 / 2), sq_nonneg (g₀ + 1 / 2), sq_nonneg (g₁ * g₀)],
      by nlinarith [sq_nonneg (g₁ - 1 / 2), sq_nonneg (g₀ - 1 / 2), sq_nonneg (g₁ * g₀)]⟩
  set D := -15 * (1 + g₁ ^ 2) * (1 + g₀ ^ 2) + (g₁ + g₀)
  have hD_lt : D ≤ -14 * (1 + g₁ ^ 2) * (1 + g₀ ^ 2) := by linarith [(abs_le.mp hsum_le).2]
  have hD_neg : D < 0 := by nlinarith [mul_pos hd1 hd0]
  have hres_diff : andersonResidual nonlinearSchwarzOp g₁ -
      andersonResidual nonlinearSchwarzOp g₀ =
      (g₁ - g₀) * D / (10 * (1 + g₁ ^ 2) * (1 + g₀ ^ 2)) := by
    simp only [andersonResidual_apply, nonlinearSchwarzOp_apply, D]
    field_simp [ne_of_gt hd0, ne_of_gt hd1]; ring
  have hδ_ne : andersonResidual nonlinearSchwarzOp g₁ ≠
      andersonResidual nonlinearSchwarzOp g₀ := fun heq ↦ by
    have h0 := sub_eq_zero.mpr heq; rw [hres_diff, div_eq_zero_iff, mul_eq_zero] at h0
    rcases h0 with (hsub | hD0) | _
    · exact hne (sub_eq_zero.mp hsub)
    · exact (ne_of_lt hD_neg) hD0
    · nlinarith [mul_pos hd1 hd0]
  have hρ_eq : aitkenParam nonlinearSchwarzOp g₀ g₁ =
      10 * (1 + g₁ ^ 2) * (1 + g₀ ^ 2) / (-D) := by
    rw [aitkenParam_real_eq_neg_div nonlinearSchwarzOp hδ_ne, hres_diff]
    field_simp [sub_ne_zero.mpr hne, ne_of_lt hD_neg, ne_of_gt hd0, ne_of_gt hd1]
  refine ⟨?_, ?_⟩
  · rw [hρ_eq]; have hposD : 0 < -D := neg_pos.mpr hD_neg
    exact ⟨div_pos (by positivity) hposD, (div_lt_one hposD).mpr (by nlinarith [mul_pos hd1 hd0])⟩
  · rw [aitkenStep_apply, hρ_eq, andersonResidual_apply, nonlinearSchwarzOp_apply, smul_eq_mul]
    field_simp [ne_of_lt hD_neg, ne_of_gt hd0, ne_of_gt hd1]; ring

/-- Dynamic Aitken-accelerated Schwarz sequence for `nonlinearSchwarzOp` ($g_1 = 1/10$,
$\rho_1 = 1$, $N_0 = 2$). -/
noncomputable def nonlinearCounterexampleSeq : ℕ → ℝ :=
  aitkenScheduleSeq nonlinearSchwarzOp 1 2 (1 / 10)

theorem nonlinearCounterexampleSeq_def :
    nonlinearCounterexampleSeq = aitkenScheduleSeq nonlinearSchwarzOp 1 2 (1 / 10) := by rfl

private theorem nonlinearCounterexampleSeq_step_bounds :
    ∀ k ≥ 1, 0 < |nonlinearCounterexampleSeq k| ∧
      |nonlinearCounterexampleSeq (k + 1)| ≤ (1 / 2) * |nonlinearCounterexampleSeq k| ∧
      (2 ≤ k → (99 / 1700) * |nonlinearCounterexampleSeq k| *
          |nonlinearCounterexampleSeq (k - 1)| ≤ |nonlinearCounterexampleSeq (k + 1)| ∧
        |nonlinearCounterexampleSeq (k + 1)| ≤ (101 / 1400) *
          |nonlinearCounterexampleSeq k| * |nonlinearCounterexampleSeq (k - 1)|) := by
  have hg1 : nonlinearCounterexampleSeq 1 = 1 / 10 := rfl
  have hg2 : nonlinearCounterexampleSeq 2 = -99 / 2020 := by
    change krasnoselskiiAvg 1 nonlinearSchwarzOp (1 / 10) = -99 / 2020
    simp only [krasnoselskiiAvg_apply, nonlinearSchwarzOp_apply, smul_eq_mul]; norm_num
  have haux : ∀ k ≥ 1, 0 < |nonlinearCounterexampleSeq (k + 1)| ∧
      |nonlinearCounterexampleSeq (k + 1)| ≤ (1 / 2) * |nonlinearCounterexampleSeq k| ∧
      |nonlinearCounterexampleSeq k| ≤ 1 / 10 ∧
      (2 ≤ k → (99 / 1700) * |nonlinearCounterexampleSeq k| *
          |nonlinearCounterexampleSeq (k - 1)| ≤ |nonlinearCounterexampleSeq (k + 1)| ∧
        |nonlinearCounterexampleSeq (k + 1)| ≤ (101 / 1400) *
          |nonlinearCounterexampleSeq k| * |nonlinearCounterexampleSeq (k - 1)|) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      exact ⟨by rw [hg2]; norm_num, by rw [hg1, hg2]; norm_num, by rw [hg1]; norm_num,
        fun h ↦ by omega⟩
    | succ k _ ih =>
      rcases ih with ⟨hpos1, hhalf1, hle0, _⟩
      set g₀ := nonlinearCounterexampleSeq k; set g₁ := nonlinearCounterexampleSeq (k + 1)
      have hstep : nonlinearCounterexampleSeq (k + 2) =
          aitkenStep nonlinearSchwarzOp g₀ g₁ :=
        (isAitkenScheduleSeq_aitkenScheduleSeq nonlinearSchwarzOp 1 2 (1 / 10)).2
          (k + 1) (by omega) (by omega)
      have hg₁_le : |g₁| ≤ 1 / 10 := by linarith
      have hg₀_pos : 0 < |g₀| := by linarith
      have hne : g₁ ≠ g₀ := fun heq ↦ by have := congrArg abs heq; linarith
      change 0 < |nonlinearCounterexampleSeq (k + 2)| ∧
        |nonlinearCounterexampleSeq (k + 2)| ≤ (1 / 2) * |g₁| ∧ |g₁| ≤ 1 / 10 ∧
        (2 ≤ k + 1 → (99 / 1700) * |g₁| * |g₀| ≤ |nonlinearCounterexampleSeq (k + 2)| ∧
          |nonlinearCounterexampleSeq (k + 2)| ≤ (101 / 1400) * |g₁| * |g₀|)
      rw [hstep, (aitkenStep_nonlinearSchwarzOp_eq hne).2, abs_div, abs_mul, abs_mul]
      set D := -15 * (1 + g₁ ^ 2) * (1 + g₀ ^ 2) + (g₁ + g₀)
      have hg₀_sq : g₀ ^ 2 ≤ 1 / 100 := by nlinarith [abs_le.mp hle0]
      have hg₁_sq : g₁ ^ 2 ≤ 1 / 100 := by nlinarith [abs_le.mp hg₁_le]
      have habsD : 14 ≤ |D| ∧ |D| ≤ 17 := by
        have hsum := abs_le.mp ((abs_add_le g₁ g₀).trans (by linarith : |g₁| + |g₀| ≤ 1 / 5))
        rw [abs_of_neg (by nlinarith [sq_nonneg g₀, sq_nonneg g₁, hsum.2])]
        exact ⟨by nlinarith [sq_nonneg g₀, sq_nonneg g₁, hsum.2],
          by nlinarith [hg₀_sq, hg₁_sq, hsum.1]⟩
      have hprod : |g₁ * g₀| ≤ 1 / 100 := by
        rw [abs_mul]; nlinarith [abs_nonneg g₁, abs_nonneg g₀]
      have hnum : 99 / 100 ≤ |1 - g₁ * g₀| ∧ |1 - g₁ * g₀| ≤ 101 / 100 := by
        rw [abs_of_pos (by linarith [(abs_le.mp hprod).2])]
        exact ⟨by linarith [(abs_le.mp hprod).2], by linarith [(abs_le.mp hprod).1]⟩
      have hlo_b : (99 / 1700) * |g₁| * |g₀| ≤ |g₁| * |g₀| * |1 - g₁ * g₀| / |D| :=
        (le_div_iff₀ (by linarith)).mpr (by nlinarith [mul_pos hpos1 hg₀_pos, habsD.2, hnum.1])
      have hhi_b : |g₁| * |g₀| * |1 - g₁ * g₀| / |D| ≤ (101 / 1400) * |g₁| * |g₀| :=
        (div_le_iff₀ (by linarith)).mpr
          (by nlinarith [mul_nonneg (abs_nonneg g₁) (abs_nonneg g₀), habsD.1, hnum.2])
      exact ⟨by nlinarith [mul_pos hpos1 hg₀_pos], by nlinarith [hpos1, hle0], hg₁_le,
        fun _ ↦ ⟨hlo_b, hhi_b⟩⟩
  intro k hk; refine ⟨?_, (haux k hk).2.1, (haux k hk).2.2.2⟩
  rcases eq_or_lt_of_le hk with rfl | _
  · rw [hg1]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact (haux m (by omega)).1

/-- Bilateral secant error sandwich for `nonlinearCounterexampleSeq` for all $k \ge 2$. -/
theorem nonlinearCounterexampleSeq_bilateral_bounds (k : ℕ) (hk : 2 ≤ k) :
    (99 / 1700) * |nonlinearCounterexampleSeq k| * |nonlinearCounterexampleSeq (k - 1)| ≤
        |nonlinearCounterexampleSeq (k + 1)| ∧
      |nonlinearCounterexampleSeq (k + 1)| ≤
        (101 / 1400) * |nonlinearCounterexampleSeq k| * |nonlinearCounterexampleSeq (k - 1)| :=
  (nonlinearCounterexampleSeq_step_bounds k (by omega)).2.2 hk

/-- Full counterexample theorem on `nonlinearSchwarzOp`: dynamic Aitken acceleration keeps raw
parameters inside $(0, 1)$, converges to $0$ with nonzero iterates, has unbounded quadratic ratio
$|g_{k+1}| / |g_k|^2 \to +\infty$, and does not achieve Q-order $p = 2$. -/
theorem nonlinearCounterexample_fails_order_two :
    IsAitkenScheduleSeq nonlinearSchwarzOp 1 2 nonlinearCounterexampleSeq ∧
      (∀ k ≥ 2, aitkenParam nonlinearSchwarzOp (nonlinearCounterexampleSeq (k - 1))
        (nonlinearCounterexampleSeq k) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ k ≥ 1, nonlinearCounterexampleSeq k ≠ 0) ∧
      Filter.Tendsto nonlinearCounterexampleSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ |nonlinearCounterexampleSeq (k + 1) - 0| /
        |nonlinearCounterexampleSeq k - 0| ^ (2 : ℕ)) Filter.atTop Filter.atTop ∧
      ¬ HasConvOrder nonlinearCounterexampleSeq 0 2 := by
  have hpos : ∀ k ≥ 1, 0 < |nonlinearCounterexampleSeq k| :=
    fun k hk ↦ (nonlinearCounterexampleSeq_step_bounds k hk).1
  have hparam : ∀ k ≥ 2, aitkenParam nonlinearSchwarzOp (nonlinearCounterexampleSeq (k - 1))
      (nonlinearCounterexampleSeq k) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro k hk; obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega]
    have hp := hpos (m + 1) (by omega)
    have hh := (nonlinearCounterexampleSeq_step_bounds (m + 1) (by omega)).2.1
    exact (aitkenStep_nonlinearSchwarzOp_eq (fun heq ↦ by have := congrArg abs heq; linarith)).1
  have hpow : ∀ n : ℕ, |nonlinearCounterexampleSeq (n + 1)| ≤ (1 / 2 : ℝ) ^ n * (1 / 10) :=
    fun n ↦ by
      induction n with
      | zero => change |(1 / 10 : ℝ)| ≤ _; norm_num
      | succ n ih =>
        calc |nonlinearCounterexampleSeq (n + 2)| ≤ (1 / 2) * ((1 / 2) ^ n * (1 / 10)) :=
              ((nonlinearCounterexampleSeq_step_bounds (n + 1) (by omega)).2.1).trans (by gcongr)
          _ = (1 / 2) ^ (n + 1) * (1 / 10) := by ring
  have htend : Filter.Tendsto nonlinearCounterexampleSeq Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp <|
      squeeze_zero_norm' (a := fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 10))
        (Filter.Eventually.of_forall fun n ↦ by simpa [Real.norm_eq_abs] using hpow n)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 10 : ℝ))
  have hblowup : Filter.Tendsto (fun k ↦ |nonlinearCounterexampleSeq (k + 1) - 0| /
      |nonlinearCounterexampleSeq k - 0| ^ (2 : ℕ)) Filter.atTop Filter.atTop := by
    have hlow : ∀ k ≥ 3, (1 / 2) * |nonlinearCounterexampleSeq (k - 2)|⁻¹ ≤
        |nonlinearCounterexampleSeq (k + 1) - 0| /
          |nonlinearCounterexampleSeq k - 0| ^ (2 : ℕ) := by
      intro k hk
      have hb_k := nonlinearCounterexampleSeq_bilateral_bounds k (by omega)
      have hb_km1 := nonlinearCounterexampleSeq_bilateral_bounds (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega] at hb_km1
      set ek := |nonlinearCounterexampleSeq k|; set ekm1 := |nonlinearCounterexampleSeq (k - 1)|
      set ekm2 := |nonlinearCounterexampleSeq (k - 2)|
      have hek := hpos k (by omega); have hekm1 := hpos (k - 1) (by omega)
      have hekm2 := hpos (k - 2) (by omega)
      simp only [sub_zero]; rw [le_div_iff₀ (sq_pos_of_pos hek)]
      have h2 : ek ≤ (1 / 10) * ekm1 * ekm2 := by nlinarith [hb_km1.2, mul_pos hekm1 hekm2]
      have h3 : (1 / 2) * ekm2⁻¹ * ek ^ 2 ≤ (1 / 20) * ek * ekm1 := by
        calc (1 / 2) * ekm2⁻¹ * ek ^ 2 = ((1 / 2) * ek * ek) / ekm2 := by ring
          _ ≤ ((1 / 2) * ek * ((1 / 10) * ekm1 * ekm2)) / ekm2 := by gcongr
          _ = ((1 / 20) * ek * ekm1 * ekm2) / ekm2 := by ring
          _ = (1 / 20) * ek * ekm1 := mul_div_cancel_right₀ _ (ne_of_gt hekm2)
      nlinarith [hb_k.1, mul_pos hek hekm1]
    have hshift2 : Filter.Tendsto (fun k ↦ |nonlinearCounterexampleSeq (k - 2)|)
        Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 2).mp (by simpa using htend.abs)
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨hshift2, Filter.eventually_atTop.mpr ⟨3, fun k hk ↦ hpos (k - 2) (by omega)⟩⟩)
    exact Filter.tendsto_atTop_mono' Filter.atTop (Filter.eventually_atTop.mpr ⟨3, hlow⟩)
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hinv)
  refine ⟨isAitkenScheduleSeq_aitkenScheduleSeq _ _ _ _, hparam,
    fun k hk ↦ abs_pos.mp (hpos k hk), htend, hblowup, fun hconv ↦ ?_⟩
  rcases hasConvOrder_two_iff.mp hconv with ⟨_, c, _, k₀, hk₀⟩
  have hev : ∀ᶠ k in Filter.atTop, |nonlinearCounterexampleSeq (k + 1) - 0| /
      |nonlinearCounterexampleSeq k - 0| ^ (2 : ℕ) ≤ c :=
    Filter.eventually_atTop.mpr ⟨max k₀ 1, fun k hk ↦
      (div_le_iff₀ (sq_pos_of_pos (by simpa using hpos k (le_of_max_le_right hk)))).mpr
        (hk₀ k (le_of_max_le_left hk))⟩
  obtain ⟨k, hk1, hk2⟩ := ((Filter.tendsto_atTop.mp hblowup (c + 1)).and hev).exists; linarith

/-- Standalone non-quadratic-convergence theorem for `nonlinearCounterexampleSeq`. -/
theorem not_hasConvOrder_two_nonlinearCounterexampleSeq :
    ¬ HasConvOrder nonlinearCounterexampleSeq 0 2 :=
  nonlinearCounterexample_fails_order_two.2.2.2.2.2

end NonlinearEllipticCounterexample

end Papers.arxiv_2603_17143

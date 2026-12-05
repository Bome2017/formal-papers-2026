/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Deterministic Warm-up Model and Low-$\lambda$ Limit

Complete Lean 4 formalization of the deterministic warm-up problem and its low-regularization limit
from Section 1 of Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat,
*Optimal drift optimizer for non-convex optimization* (`arXiv:2605.24485`,
`LLTT_optimal_optimizer.tex`), built over `Mathlib`.

For fixed $x_0 \in \mathbb{R}^d$, $T > 0$, $\lambda > 0$, and $L^2((0, T); \mathbb{R}^d)$
controls $u$, the deterministic trajectory $x(t) = x_0 + \int_0^t u(s)\,ds$ satisfies the exact
$L^2$ Cauchy–Schwarz lower bound $\|x(T) - x_0\|^2 \le T \int_0^T \|u(t)\|^2\,dt$ with equality
if and only if $u$ is almost everywhere equal to the constant velocity $\frac{1}{T}(x(T) - x_0)$.
This reduces the infinite-dimensional control problem to the finite-dimensional Moreau-penalized
problem over $y \in \mathbb{R}^d$ and establishes convergence of Moreau minimizers $y_\lambda(x_0)$
and constant optimal controls $u_\lambda(t)$ to the unique global minimizer $x^*$ and
$\frac{1}{T}(x^* - x_0)$ as $\lambda \downarrow 0$.

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

- **Deterministic warm-up functionals and constant controls**:
  - `warmupState`, `warmupState_def`, `warmupState_zero`.
  - `warmupCost`, `warmupCost_def`.
  - `moreauCost`, `moreauCost_def`, `moreauCost_bddBelow_of_bddBelow`.
  - `warmupConstControl`, `warmupConstControl_def`, `warmupConstState`, `warmupConstState_def`,
    `warmupConstState_zero`, `warmupConstState_apply_self`, `warmupConstControl_memLp`,
    `warmupState_constControl`, `warmupState_constControl_end`, `hasDerivAt_warmupConstState`,
    `warmupCost_constControl_eq_moreauCost`.
- **$L^2$ Cauchy–Schwarz and Moreau reduction (`Prop \ref{warmup}`, `\eqref{optim_warmup}`)**:
  - `norm_integral_sq_le_mul_integral_norm_sq`, `norm_integral_sq_eq_mul_integral_norm_sq_iff`.
  - `moreauCost_le_warmupCost`, `warmupCost_eq_moreauCost_iff`.
  - `warmup_inf_eq_moreau_ereal`, `warmup_inf_eq_moreau`,
    `warmup_inf_eq_moreau_of_bddBelow`, `warmup_optimal_const_control`.
- **Existence of Moreau minimizers and low-$\lambda$ limit (`Cor \ref{warmup_small_lambda}`)**:
  - `exists_minimizer_moreauCost`.
  - `tendsto_warmup_minimizer_nhdsGT_zero`.

## Source correspondence

- `LLTT_optimal_optimizer.tex`:
  - Section 1, Proposition `\ref{warmup}` and Equation `\eqref{optim_warmup}` (`lines 161–189`):
    `norm_integral_sq_le_mul_integral_norm_sq`, `norm_integral_sq_eq_mul_integral_norm_sq_iff`,
    `moreauCost_le_warmupCost`, `warmupCost_eq_moreauCost_iff`, `warmup_inf_eq_moreau_ereal`,
    `warmup_inf_eq_moreau`, `warmup_inf_eq_moreau_of_bddBelow`, `warmup_optimal_const_control`.
  - Section 1, Corollary `\ref{warmup_small_lambda}` (`lines 191–205`):
    `exists_minimizer_moreauCost`, `tendsto_warmup_minimizer_nhdsGT_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_24485

/-! ### Deterministic warm-up definitions and constant controls -/

section Definitions

variable {d : ℕ}

/-- Controlled state trajectory `x(t) = x₀ + ∫₀ᵗ u(s) ds` in the deterministic warm-up problem. -/
def warmupState (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  x₀ + ∫ s in (0 : ℝ)..t, u s

/-- Definitional formula for `warmupState`. -/
theorem warmupState_def (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    warmupState x₀ u t = x₀ + ∫ s in (0 : ℝ)..t, u s :=
  rfl

/-- At `t = 0`, the deterministic warm-up state equals the initial point `x₀`. -/
@[simp]
theorem warmupState_zero (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    warmupState x₀ u 0 = x₀ := by
  simp [warmupState_def]

/-- Deterministic warm-up control cost
`f(x(T)) + (λ / (2T)) ∫₀ᵀ ‖u(t)‖² dt`. -/
def warmupCost (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (T lam : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (warmupState x₀ u T) + (lam / (2 * T)) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2

/-- Definitional formula for `warmupCost`. -/
theorem warmupCost_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (T lam : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    warmupCost f x₀ T lam u =
      f (warmupState x₀ u T) + (lam / (2 * T)) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 :=
  rfl

/-- Reduced Moreau-penalized objective `f(y) + (λ / (2T²)) ‖y - x₀‖²`. -/
def moreauCost (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (T lam : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f y + (lam / (2 * T ^ 2)) * ‖y - x₀‖ ^ 2

/-- Definitional formula for `moreauCost`. -/
theorem moreauCost_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (T lam : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    moreauCost f x₀ T lam y = f y + (lam / (2 * T ^ 2)) * ‖y - x₀‖ ^ 2 :=
  rfl

/-- If `f` is bounded below and `0 ≤ lam`, then `moreauCost f x₀ T lam` is bounded below. -/
theorem moreauCost_bddBelow_of_bddBelow {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T lam : ℝ} (hf : BddBelow (Set.range f))
    (hlam : 0 ≤ lam) :
    BddBelow (Set.range (moreauCost f x₀ T lam)) := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hfy : m ≤ f y := hm (Set.mem_range_self y)
  have hpen : 0 ≤ (lam / (2 * T ^ 2)) * ‖y - x₀‖ ^ 2 :=
    mul_nonneg (div_nonneg hlam (by positivity)) (sq_nonneg _)
  rw [moreauCost_def]
  linarith

/-- Constant-velocity warm-up control `u(t) = (1 / T) • (y - x₀)` steering `x₀` to `y` over
`[0, T]`. -/
def warmupConstControl (x₀ y : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  fun _ ↦ (1 / T) • (y - x₀)

/-- Definitional formula for `warmupConstControl`. -/
theorem warmupConstControl_def (x₀ y : EuclideanSpace ℝ (Fin d)) (T t : ℝ) :
    warmupConstControl x₀ y T t = (1 / T) • (y - x₀) :=
  rfl

/-- Straight-line trajectory `x(t) = x₀ + (t / T) • (y - x₀)` generated by
`warmupConstControl`. -/
def warmupConstState (x₀ y : EuclideanSpace ℝ (Fin d)) (T t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x₀ + (t / T) • (y - x₀)

/-- Definitional formula for `warmupConstState`. -/
theorem warmupConstState_def (x₀ y : EuclideanSpace ℝ (Fin d)) (T t : ℝ) :
    warmupConstState x₀ y T t = x₀ + (t / T) • (y - x₀) :=
  rfl

/-- At `t = 0`, `warmupConstState` equals `x₀`. -/
@[simp]
theorem warmupConstState_zero (x₀ y : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    warmupConstState x₀ y T 0 = x₀ := by
  simp [warmupConstState_def]

/-- At `t = T` (with `T ≠ 0`), `warmupConstState` reaches `y`. -/
theorem warmupConstState_apply_self (x₀ y : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : T ≠ 0) :
    warmupConstState x₀ y T T = y := by
  rw [warmupConstState_def, div_self hT, one_smul, add_sub_cancel]

/-- The constant control `warmupConstControl x₀ y T` belongs to `L²((0, T); ℝᵈ)`. -/
theorem warmupConstControl_memLp (x₀ y : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    MemLp (warmupConstControl x₀ y T) 2 (volume.restrict (Ioc 0 T)) :=
  memLp_const ((1 / T) • (y - x₀))

/-- Integrating `warmupConstControl x₀ y T` from `0` to `t` produces `warmupConstState x₀ y T t`. -/
theorem warmupState_constControl (x₀ y : EuclideanSpace ℝ (Fin d)) (T t : ℝ) :
    warmupState x₀ (warmupConstControl x₀ y T) t = warmupConstState x₀ y T t := by
  rw [warmupState_def, warmupConstState_def]
  simp only [warmupConstControl_def, intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [show t * (1 / T) = t / T by ring]

/-- At `t = T` (with `T ≠ 0`), `warmupState` under `warmupConstControl x₀ y T` reaches `y`. -/
theorem warmupState_constControl_end (x₀ y : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : T ≠ 0) :
    warmupState x₀ (warmupConstControl x₀ y T) T = y := by
  rw [warmupState_constControl, warmupConstState_apply_self x₀ y hT]

/-- `warmupConstState x₀ y T` solves the ODE `x'(t) = warmupConstControl x₀ y T t` everywhere. -/
theorem hasDerivAt_warmupConstState (x₀ y : EuclideanSpace ℝ (Fin d)) (T t : ℝ) :
    HasDerivAt (warmupConstState x₀ y T) (warmupConstControl x₀ y T t) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t :=
    (hasDerivAt_id t).div_const T
  have hfun : warmupConstState x₀ y T = fun s ↦ x₀ + (s / T) • (y - x₀) :=
    funext (warmupConstState_def x₀ y T)
  rw [hfun, warmupConstControl_def]
  exact (hdiv.smul_const (y - x₀)).const_add x₀

/-- For `T ≠ 0`, the warm-up cost of `warmupConstControl x₀ y T` equals `moreauCost f x₀ T lam y`.
-/
theorem warmupCost_constControl_eq_moreauCost (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin d)) {T lam : ℝ} (hT : T ≠ 0) :
    warmupCost f x₀ T lam (warmupConstControl x₀ y T) = moreauCost f x₀ T lam y := by
  rw [warmupCost_def, moreauCost_def, warmupState_constControl_end x₀ y hT]
  simp only [warmupConstControl_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hT]

end Definitions

/-! ### L² Cauchy–Schwarz and Moreau reduction (`Prop \ref{warmup}`) -/

section CauchySchwarzAndMoreau

/-- Exact `L²` variance identity on `(0, T]`: for `0 < T` and `u ∈ L²((0, T); E)`, letting
`c = (1 / T) • ∫₀ᵀ u(s) ds`,
`T * ∫₀ᵀ ‖u(t) - c‖² dt = T * ∫₀ᵀ ‖u(t)‖² dt - ‖∫₀ᵀ u(t) dt‖²`. -/
private lemma mul_integral_norm_sub_mean_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    T * ∫ t in (0 : ℝ)..T, ‖u t - (1 / T) • ∫ s in (0 : ℝ)..T, u s‖ ^ 2 =
      T * (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) - ‖∫ t in (0 : ℝ)..T, u t‖ ^ 2 := by
  set I : E := ∫ s in (0 : ℝ)..T, u s
  set c : E := (1 / T) • I
  have hu_int : IntervalIntegrable u volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hu.integrable one_le_two)
  have hu_sq : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hu.integrable_norm_pow two_ne_zero)
  have hu_inner : IntervalIntegrable (fun t ↦ 2 * ⟪u t, c⟫_ℝ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      (((hu.integrable one_le_two).inner_const c).const_mul 2)
  have hexpand (t : ℝ) : ‖u t - c‖ ^ 2 = ‖u t‖ ^ 2 - 2 * ⟪u t, c⟫_ℝ + ‖c‖ ^ 2 :=
    norm_sub_sq_real (u t) c
  have hinner_int : ∫ t in (0 : ℝ)..T, 2 * ⟪u t, c⟫_ℝ = 2 * ⟪I, c⟫_ℝ := by
    rw [intervalIntegral.integral_const_mul, real_inner_comm c I]
    congr 1
    calc ∫ t in (0 : ℝ)..T, ⟪u t, c⟫_ℝ
        = ∫ t in (0 : ℝ)..T, ⟪c, u t⟫_ℝ :=
          intervalIntegral.integral_congr fun t _ ↦ real_inner_comm c (u t)
      _ = ⟪c, I⟫_ℝ := (innerSL ℝ c).intervalIntegral_comp_comm hu_int
  have hI_c : 2 * ⟪I, c⟫_ℝ = (2 / T) * ‖I‖ ^ 2 := by
    simp only [c, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hc_int : ∫ _ in (0 : ℝ)..T, ‖c‖ ^ 2 = (1 / T) * ‖I‖ ^ 2 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    simp only [c, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hT.ne']
  have hval : ∫ t in (0 : ℝ)..T, ‖u t - c‖ ^ 2 =
      (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) - (1 / T) * ‖I‖ ^ 2 := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (hu_sq.sub hu_inner) intervalIntegrable_const,
      intervalIntegral.integral_sub hu_sq hu_inner, hinner_int, hI_c, hc_int]
    ring
  rw [hval, mul_sub]
  field_simp [hT.ne']

/-- **Cauchy–Schwarz inequality for vector-valued `L²((0, T); E)` controls.** For `0 ≤ T` and
`u ∈ L²((0, T); E)`, `‖∫₀ᵀ u(t) dt‖² ≤ T ∫₀ᵀ ‖u(t)‖² dt`. -/
theorem norm_integral_sq_le_mul_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {u : ℝ → E}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    ‖∫ t in (0 : ℝ)..T, u t‖ ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
  rcases hT.eq_or_lt with rfl | hTpos
  · simp
  have hdiff : 0 ≤ T * (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) - ‖∫ t in (0 : ℝ)..T, u t‖ ^ 2 := by
    rw [← mul_integral_norm_sub_mean_sq hTpos hu]
    exact mul_nonneg hTpos.le (intervalIntegral.integral_nonneg hTpos.le fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Equality case in vector-valued `L²((0, T); E)` Cauchy–Schwarz.** For `0 < T` and
`u ∈ L²((0, T); E)`, `‖∫₀ᵀ u(t) dt‖² = T ∫₀ᵀ ‖u(t)‖² dt` if and only if `u` agrees almost
everywhere on `(0, T]` with the constant function `(1 / T) • ∫₀ᵀ u(t) dt`. -/
theorem norm_integral_sq_eq_mul_integral_norm_sq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 < T) {u : ℝ → E}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    ‖∫ t in (0 : ℝ)..T, u t‖ ^ 2 = T * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 ↔
      u =ᵐ[volume.restrict (Ioc 0 T)] fun _ ↦ (1 / T) • ∫ t in (0 : ℝ)..T, u t := by
  set c : E := (1 / T) • ∫ t in (0 : ℝ)..T, u t
  have hsub_mem : MemLp (fun t ↦ u t - c) 2 (volume.restrict (Ioc 0 T)) :=
    hu.sub (memLp_const c)
  have hsq_int : Integrable (fun t ↦ ‖u t - c‖ ^ 2) (volume.restrict (Ioc 0 T)) :=
    hsub_mem.integrable_norm_pow two_ne_zero
  constructor
  · intro heq
    have hzero : T * ∫ t in (0 : ℝ)..T, ‖u t - c‖ ^ 2 = 0 := by
      rw [mul_integral_norm_sub_mean_sq hT hu, heq, sub_self]
    have hint0 : ∫ t in Ioc 0 T, ‖u t - c‖ ^ 2 = 0 := by
      rw [← intervalIntegral.integral_of_le hT.le]
      exact (mul_eq_zero.mp hzero).resolve_left hT.ne'
    have hae := (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg ‖u t - c‖) hsq_int).mp hint0
    filter_upwards [hae] with t ht
    rw [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at ht
    exact ht
  · intro hae
    have hae_sq : (fun t ↦ ‖u t - c‖ ^ 2) =ᵐ[volume.restrict (Ioc 0 T)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with t ht
      simp [ht]
    have hint0 : ∫ t in (0 : ℝ)..T, ‖u t - c‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le hT.le, integral_congr_ae hae_sq, integral_zero]
    have hdiff := mul_integral_norm_sub_mean_sq hT hu
    rw [hint0, mul_zero] at hdiff
    linarith

/-- For `0 < T`, `0 < lam`, and any `u ∈ L²((0, T); ℝᵈ)`, the Moreau cost at `warmupState x₀ u T`
is at most `warmupCost f x₀ T lam u`. -/
theorem moreauCost_le_warmupCost {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    moreauCost f x₀ T lam (warmupState x₀ u T) ≤ warmupCost f x₀ T lam u := by
  rw [moreauCost_def, warmupCost_def, warmupState_def, add_sub_cancel_left]
  have hCS := norm_integral_sq_le_mul_integral_norm_sq hT.le hu
  have hcoef : 0 ≤ lam / (2 * T ^ 2) := div_nonneg hlam.le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hCS hcoef
  have hrewrite : (lam / (2 * T ^ 2)) * (T * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) =
      (lam / (2 * T)) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
    field_simp [hT.ne']
  linarith

/-- Characterization of equality between `warmupCost` and `moreauCost`: for `0 < T`, `0 < lam`,
and `u ∈ L²((0, T); ℝᵈ)`, equality holds iff `u` agrees a.e. on `(0, T]` with the constant
control steering `x₀` to `warmupState x₀ u T`. -/
theorem warmupCost_eq_moreauCost_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    warmupCost f x₀ T lam u = moreauCost f x₀ T lam (warmupState x₀ u T) ↔
      u =ᵐ[volume.restrict (Ioc 0 T)] warmupConstControl x₀ (warmupState x₀ u T) T := by
  rw [warmupCost_def, moreauCost_def, warmupState_def, add_sub_cancel_left]
  have hiff : f (x₀ + ∫ s in (0 : ℝ)..T, u s) +
        (lam / (2 * T)) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 =
      f (x₀ + ∫ s in (0 : ℝ)..T, u s) +
        (lam / (2 * T ^ 2)) * ‖∫ t in (0 : ℝ)..T, u t‖ ^ 2 ↔
      ‖∫ t in (0 : ℝ)..T, u t‖ ^ 2 = T * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
    constructor <;> intro h
    · have h1 : (lam / (2 * T ^ 2)) * (T * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) =
          (lam / (2 * T ^ 2)) * ‖∫ t in (0 : ℝ)..T, u t‖ ^ 2 := by
        calc (lam / (2 * T ^ 2)) * (T * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2)
            = (lam / (2 * T)) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by field_simp [hT.ne']
          _ = (lam / (2 * T ^ 2)) * ‖∫ t in (0 : ℝ)..T, u t‖ ^ 2 := by linarith
      have hpos : lam / (2 * T ^ 2) ≠ 0 := (div_pos hlam (by positivity)).ne'
      exact (mul_left_cancel₀ hpos h1).symm
    · rw [h]
      field_simp [hT.ne']
  rw [hiff, norm_integral_sq_eq_mul_integral_norm_sq_iff hT hu]
  have hconst : warmupConstControl x₀ (x₀ + ∫ s in (0 : ℝ)..T, u s) T =
      fun _ ↦ (1 / T) • ∫ t in (0 : ℝ)..T, u t := by
    ext t
    rw [warmupConstControl_def, add_sub_cancel_left]
  rw [hconst]

/-- **Deterministic warm-up infimum reduction (`EReal`, unconditional).**
For any `f : ℝᵈ → ℝ`, `x₀ : ℝᵈ`, `0 < T`, and `0 < lam`, the infimum of `warmupCost` over
`L²((0, T); ℝᵈ)` controls equals the infimum of `moreauCost` over `ℝᵈ` in `EReal`. -/
theorem warmup_inf_eq_moreau_ereal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) :
    (⨅ u : {u : ℝ → EuclideanSpace ℝ (Fin d) // MemLp u 2 (volume.restrict (Ioc 0 T))},
      (warmupCost f x₀ T lam u.1 : EReal)) =
      ⨅ y : EuclideanSpace ℝ (Fin d), (moreauCost f x₀ T lam y : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ ?_
    refine (iInf_le _ ⟨warmupConstControl x₀ y T, warmupConstControl_memLp x₀ y T⟩).trans_eq ?_
    rw [warmupCost_constControl_eq_moreauCost f x₀ y hT.ne']
  · refine le_iInf fun u ↦ ?_
    exact (iInf_le _ (warmupState x₀ u.1 T)).trans
      (EReal.coe_le_coe_iff.2 (moreauCost_le_warmupCost f x₀ hT hlam u.2))

/-- **Deterministic warm-up infimum reduction.** When `moreauCost f x₀ T lam` is bounded below,
the `ℝ`-valued infimum of `warmupCost` over `L²((0, T); ℝᵈ)` controls equals the `ℝ`-valued
infimum of `moreauCost` over `ℝᵈ`. -/
theorem warmup_inf_eq_moreau {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hbdd : BddBelow (Set.range (moreauCost f x₀ T lam))) :
    (⨅ u : {u : ℝ → EuclideanSpace ℝ (Fin d) // MemLp u 2 (volume.restrict (Ioc 0 T))},
      warmupCost f x₀ T lam u.1) =
      ⨅ y : EuclideanSpace ℝ (Fin d), moreauCost f x₀ T lam y := by
  have hbdd_u : BddBelow (Set.range fun
      u : {u : ℝ → EuclideanSpace ℝ (Fin d) // MemLp u 2 (volume.restrict (Ioc 0 T))} ↦
        warmupCost f x₀ T lam u.1) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (hm (Set.mem_range_self (warmupState x₀ u.1 T))).trans
      (moreauCost_le_warmupCost f x₀ hT hlam u.2)
  have : Nonempty {u : ℝ → EuclideanSpace ℝ (Fin d) //
      MemLp u 2 (volume.restrict (Ioc 0 T))} :=
    ⟨⟨warmupConstControl x₀ 0 T, warmupConstControl_memLp x₀ 0 T⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun y ↦ ?_
    exact (ciInf_le hbdd_u ⟨warmupConstControl x₀ y T,
      warmupConstControl_memLp x₀ y T⟩).trans_eq
      (warmupCost_constControl_eq_moreauCost f x₀ y hT.ne')
  · refine le_ciInf fun u ↦ ?_
    exact (ciInf_le hbdd (warmupState x₀ u.1 T)).trans
      (moreauCost_le_warmupCost f x₀ hT hlam u.2)

/-- Corollary of `warmup_inf_eq_moreau` assuming `BddBelow (Set.range f)`. -/
theorem warmup_inf_eq_moreau_of_bddBelow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hf : BddBelow (Set.range f)) :
    (⨅ u : {u : ℝ → EuclideanSpace ℝ (Fin d) // MemLp u 2 (volume.restrict (Ioc 0 T))},
      warmupCost f x₀ T lam u.1) =
      ⨅ y : EuclideanSpace ℝ (Fin d), moreauCost f x₀ T lam y :=
  warmup_inf_eq_moreau f x₀ hT hlam (moreauCost_bddBelow_of_bddBelow hf hlam.le)

/-- **Optimality of the constant control.** If `y₀` minimizes `moreauCost f x₀ T lam`, then
`warmupConstControl x₀ y₀ T` is `L²` on `(0, T]`, drives `warmupConstState x₀ y₀ T` from `x₀` to
`y₀` with derivative `warmupConstControl x₀ y₀ T` everywhere, and minimizes `warmupCost f x₀ T lam`
among all `L²((0, T); ℝᵈ)` controls. -/
theorem warmup_optimal_const_control {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ y₀ : EuclideanSpace ℝ (Fin d)} {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hy₀ : ∀ y, moreauCost f x₀ T lam y₀ ≤ moreauCost f x₀ T lam y) :
    MemLp (warmupConstControl x₀ y₀ T) 2 (volume.restrict (Ioc 0 T)) ∧
      warmupConstState x₀ y₀ T 0 = x₀ ∧
      warmupConstState x₀ y₀ T T = y₀ ∧
      (∀ t : ℝ, HasDerivAt (warmupConstState x₀ y₀ T) (warmupConstControl x₀ y₀ T t) t) ∧
      (∀ t : ℝ, warmupState x₀ (warmupConstControl x₀ y₀ T) t = warmupConstState x₀ y₀ T t) ∧
      (∀ u : ℝ → EuclideanSpace ℝ (Fin d),
        MemLp u 2 (volume.restrict (Ioc 0 T)) →
        warmupCost f x₀ T lam (warmupConstControl x₀ y₀ T) ≤ warmupCost f x₀ T lam u) := by
  refine ⟨warmupConstControl_memLp x₀ y₀ T, warmupConstState_zero x₀ y₀ T,
    warmupConstState_apply_self x₀ y₀ hT.ne', hasDerivAt_warmupConstState x₀ y₀ T,
    warmupState_constControl x₀ y₀ T, fun u hu ↦ ?_⟩
  rw [warmupCost_constControl_eq_moreauCost f x₀ y₀ hT.ne']
  exact (hy₀ (warmupState x₀ u T)).trans (moreauCost_le_warmupCost f x₀ hT hlam hu)

end CauchySchwarzAndMoreau

/-! ### Existence of Moreau minimizers and low-$\lambda$ limit (`Cor \ref{warmup_small_lambda}`) -/

section LowLambdaLimit

private lemma coercive_sublevel_subset_closedBall {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_coer : Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop) (C : ℝ) :
    ∃ R : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      f y ≤ C → y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
  rcases (Metric.hasBasis_cobounded_compl_closedBall
    (0 : EuclideanSpace ℝ (Fin d))).eventually_iff.1
    (hf_coer.eventually (eventually_gt_atTop C)) with ⟨R, -, hR⟩
  refine ⟨R, fun y hy ↦ ?_⟩
  by_contra hy_not
  exact (hR hy_not).not_ge hy

/-- **Existence of a Moreau minimizer.** If `f : ℝᵈ → ℝ` is continuous, bounded below, and
coercive, then for any `x₀ : ℝᵈ`, `T > 0`, and `lam > 0`, `moreauCost f x₀ T lam` attains a
global minimum. -/
theorem exists_minimizer_moreauCost {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {T lam : ℝ} (hf_cont : Continuous f)
    (hf_bdd : BddBelow (Set.range f))
    (hf_coer : Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    (hT : 0 < T) (hlam : 0 < lam) :
    ∃ y₀ : EuclideanSpace ℝ (Fin d),
      ∀ y : EuclideanSpace ℝ (Fin d), moreauCost f x₀ T lam y₀ ≤ moreauCost f x₀ T lam y := by
  have hcoef_pos : 0 < lam / (2 * T ^ 2) := div_pos hlam (mul_pos two_pos (sq_pos_of_pos hT))
  have hS_bdd : BddBelow (Set.range (moreauCost f x₀ T lam)) :=
    moreauCost_bddBelow_of_bddBelow hf_bdd hlam.le
  obtain ⟨u, -, hu_tend, hu_mem⟩ :=
    exists_seq_tendsto_sInf (Set.range_nonempty (moreauCost f x₀ T lam)) hS_bdd
  choose y hy_eq using hu_mem
  set S_inf : ℝ := sInf (Set.range (moreauCost f x₀ T lam))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_tend.eventually (eventually_le_nhds (lt_add_one S_inf)))
  let y' : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ y (n + N)
  obtain ⟨R, hR⟩ := coercive_sublevel_subset_closedBall hf_coer (S_inf + 1)
  have hy'_mem : ∀ n, y' n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro n
    refine hR (y' n) ?_
    have hpen : 0 ≤ (lam / (2 * T ^ 2)) * ‖y' n - x₀‖ ^ 2 :=
      mul_nonneg hcoef_pos.le (sq_nonneg _)
    have hcost : moreauCost f x₀ T lam (y' n) ≤ S_inf + 1 := by
      rw [hy_eq (n + N)]
      exact hN (n + N) (Nat.le_add_left N n)
    rw [moreauCost_def] at hcost
    linarith
  obtain ⟨y₀, -, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall _ R).tendsto_subseq hy'_mem
  have hcont_cost : Continuous (moreauCost f x₀ T lam) := by
    have hfun : moreauCost f x₀ T lam =
        fun y ↦ f y + (lam / (2 * T ^ 2)) * ‖y - x₀‖ ^ 2 := by
      ext z
      exact moreauCost_def f x₀ T lam z
    rw [hfun]
    exact hf_cont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have htend_val : Tendsto (fun k ↦ moreauCost f x₀ T lam (y' (φ k))) atTop
      (𝓝 (moreauCost f x₀ T lam y₀)) :=
    (hcont_cost.tendsto y₀).comp hφ_tend
  have htend_inf : Tendsto (fun k ↦ moreauCost f x₀ T lam (y' (φ k))) atTop (𝓝 S_inf) := by
    have hshift : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 S_inf) :=
      hu_tend.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    simpa [y', hy_eq] using hshift
  have hy₀_eq : moreauCost f x₀ T lam y₀ = S_inf := tendsto_nhds_unique htend_val htend_inf
  refine ⟨y₀, fun z ↦ ?_⟩
  rw [hy₀_eq]
  exact csInf_le hS_bdd (Set.mem_range_self z)

/-- **Low-$\lambda$ limit in the warm-up.** Assume `f : ℝᵈ → ℝ` is continuous, bounded below,
coercive, and has a unique global minimizer `xStar`. If `y lam` minimizes `moreauCost f x₀ T lam`
for every `lam > 0`, then `y lam → xStar` as `lam → 0⁺`, and for every `t ∈ [0, T]` the constant
optimal control `warmupConstControl x₀ (y lam) T t` converges to `(1 / T) • (xStar - x₀)` as
`lam → 0⁺`. -/
theorem tendsto_warmup_minimizer_nhdsGT_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hf_cont : Continuous f)
    (hf_bdd : BddBelow (Set.range f))
    (hf_coer : Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    (hxMin : ∀ y, f xStar ≤ f y) (hxUniq : ∀ y, f y ≤ f xStar → y = xStar)
    (hT : 0 < T) {y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : ∀ lam > 0, ∀ z, moreauCost f x₀ T lam (y lam) ≤ moreauCost f x₀ T lam z) :
    Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 xStar) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun lam ↦ warmupConstControl x₀ (y lam) T t) (𝓝[>] (0 : ℝ))
          (𝓝 ((1 / T) • (xStar - x₀))) := by
  set f_inf : ℝ := sInf (Set.range f)
  have hf_inf_le : f_inf ≤ f xStar := csInf_le hf_bdd (Set.mem_range_self xStar)
  have hf_le_inf : f xStar ≤ f_inf :=
    le_csInf (Set.range_nonempty f) (Set.forall_mem_range.2 hxMin)
  have hf_y_le : ∀ lam > 0, f (y lam) ≤ f_inf + (lam / (2 * T ^ 2)) * ‖xStar - x₀‖ ^ 2 := by
    intro lam hlam
    have hopt := hy lam hlam xStar
    rw [moreauCost_def, moreauCost_def] at hopt
    have hpen : 0 ≤ (lam / (2 * T ^ 2)) * ‖y lam - x₀‖ ^ 2 :=
      mul_nonneg (div_nonneg hlam.le (by positivity)) (sq_nonneg _)
    calc f (y lam) ≤ f (y lam) + (lam / (2 * T ^ 2)) * ‖y lam - x₀‖ ^ 2 :=
          le_add_of_nonneg_right hpen
      _ ≤ f xStar + (lam / (2 * T ^ 2)) * ‖xStar - x₀‖ ^ 2 := hopt
      _ ≤ f_inf + (lam / (2 * T ^ 2)) * ‖xStar - x₀‖ ^ 2 := add_le_add_left hf_le_inf _
  set C : ℝ := f_inf + ‖xStar - x₀‖ ^ 2
  obtain ⟨R, hR⟩ := coercive_sublevel_subset_closedBall hf_coer C
  have h2T2 : 0 < 2 * T ^ 2 := mul_pos two_pos (sq_pos_of_pos hT)
  have hmem :
      ∀ᶠ lam in 𝓝[>] (0 : ℝ), y lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    filter_upwards [Ioc_mem_nhdsGT h2T2] with lam hlam
    refine hR (y lam) ?_
    have hratio : lam / (2 * T ^ 2) ≤ 1 := div_le_one_of_le₀ hlam.2 h2T2.le
    calc f (y lam) ≤ f_inf + (lam / (2 * T ^ 2)) * ‖xStar - x₀‖ ^ 2 := hf_y_le lam hlam.1
      _ ≤ f_inf + 1 * ‖xStar - x₀‖ ^ 2 := by gcongr
      _ = C := by ring
  have hy_tend : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 xStar) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      R).tendsto_nhds_of_unique_mapClusterPt hmem fun ybar _ hybar ↦ ?_
    refine hxUniq ybar (le_trans ?_ hf_inf_le)
    by_contra! hlt
    set m : ℝ := (f_inf + f ybar) / 2
    have hinf_lt_m : f_inf < m := by dsimp [m]; linarith
    have hm_lt_ybar : m < f ybar := by dsimp [m]; linarith
    have hfreq : ∃ᶠ lam in 𝓝[>] (0 : ℝ), m < f (y lam) :=
      hybar.frequently
        ((hf_cont.continuousAt (x := ybar)).eventually (eventually_gt_nhds hm_lt_ybar))
    have htend_rhs : Tendsto (fun lam : ℝ ↦ f_inf + (lam / (2 * T ^ 2)) * ‖xStar - x₀‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 f_inf) := by
      have hcont : Continuous (fun lam : ℝ ↦ f_inf + (lam / (2 * T ^ 2)) * ‖xStar - x₀‖ ^ 2) :=
        continuous_const.add ((continuous_id.div_const _).mul continuous_const)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), f (y lam) < m := by
      filter_upwards
        [eventually_mem_nhdsWithin, htend_rhs.eventually (eventually_lt_nhds hinf_lt_m)]
        with lam hlam hlt_m
      exact (hf_y_le lam hlam).trans_lt hlt_m
    obtain ⟨lam, h1, h2⟩ := (hfreq.and_eventually hev).exists
    linarith
  refine ⟨hy_tend, fun t _ ↦ ?_⟩
  simp_rw [warmupConstControl_def]
  exact (hy_tend.sub tendsto_const_nhds).const_smul (1 / T)

end LowLambdaLimit

end Papers.arxiv_2605_24485

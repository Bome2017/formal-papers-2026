module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianing He, Qiao-Li Dong, "Convergence rate
   of the Halpern iterations with possibly distinct anchor and initial guess", arXiv:2606.05630,
   https://arxiv.org/abs/2606.05630. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_05630/README.md.
-/

public import Papers.arxiv_2606_05630.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# General Halpern Iterations with Adaptive Anchoring Parameters

This module formalizes under standard Lean axioms Section 3.2 ("Convergence rate of general
Halpern iterations with adaptive anchoring parameters") together with the equal-anchor
specialization of Section 1 (Equations `(3)`–`(5)`) from Jianing He and Qiao-Li Dong, *"Convergence
rate of the Halpern iterations with possibly distinct anchor and initial guess"*
(`arXiv:2606.05630`).

Given a nonexpansive mapping $T : H \to H$ on a real inner product space $H$, an anchor $u \in H$,
and an initial guess $x_0 \in H$ satisfying
$$\varphi_0 := \frac{2 \langle x_0 - T x_0, u - x_0 \rangle}{\|x_0 - T x_0\|^2} > -1,$$
the adaptive Halpern algorithm updates $\varphi_k$ and $x_k$ simultaneously for $k \ge 1$ by
$$\varphi_k := \frac{2 \langle x_{k-1} - T x_{k-1}, u - x_{k-1} \rangle}
    {\|x_{k-1} - T x_{k-1}\|^2} + 1, \qquad
  x_k := \frac{1}{\varphi_k + 1} u + \frac{\varphi_k}{\varphi_k + 1} T x_{k-1}.$$

## Main declarations

- **Adaptive Halpern recursion and agreement with `generalHalpernIter`**:
  `adaptiveState`, `adaptiveHalpernIter`, `adaptivePhi`, `adaptivePhi_def`, `adaptivePhi_zero`,
  `adaptivePhi_succ`, `adaptivePhi_one`, `adaptiveHalpernIter_def`, `adaptiveHalpernIter_zero`,
  `adaptiveHalpernIter_succ`, `adaptiveHalpernIter_apply_of_pos`,
  `adaptiveHalpernIter_eq_generalHalpernIter`.
- **Fundamental adaptive parameter growth and inner-product bounds**:
  `adaptivePhi_ge_add`, `adaptivePhi_pos`, `adaptivePhi_succ_ge`,
  `norm_sub_adaptiveHalpernIter_sq_le`, `adaptivePhi_ge_add_of_forall_ne`,
  `norm_sub_adaptiveHalpernIter_sq_le_of_forall_ne`.
- **Tight adaptive convergence rate bounds and sharpness constructions**:
  `norm_sub_adaptiveHalpernIter_le`, `norm_sub_adaptiveHalpernIter_le_of_forall_ne`,
  `norm_sub_adaptiveHalpernIter_le_infDist`, `exists_adaptiveHalpernIter_rate_tight_of_gt_neg_one`,
  `exists_adaptiveHalpernIter_lieder_rate_tight`,
  `exists_adaptiveHalpernIter_distinct_anchor_rate_tight`.
- **Coinciding anchor and initial guess ($u = x_0$)**:
  `adaptivePhi_same_anchor_zero`, `adaptivePhi_same_anchor_ge_nat`,
  `norm_sub_adaptiveHalpernIter_same_anchor_le`.
- **Asymptotic regularity, strong convergence in Hilbert spaces, and distinct-anchor witness**:
  `tendsto_norm_sub_adaptiveHalpernIter_zero`,
  `tendsto_adaptiveHalpernIter_convexProjection_of_not_summable`,
  `exists_fixedPoint_tendsto_adaptiveHalpernIter`,
  `exists_infinite_adaptiveHalpernIter_distinct_anchor_witness`.

## Source correspondence

Anchored to `Halpern.tex` (`arXiv:2606.05630`):
- Section 3.2, Equations –: `adaptiveState`, `adaptiveHalpernIter`,
  `adaptivePhi`, `adaptivePhi_def`, `adaptivePhi_zero`, `adaptivePhi_succ`, `adaptivePhi_one`,
  `adaptiveHalpernIter_def`, `adaptiveHalpernIter_zero`, `adaptiveHalpernIter_succ`,
  `adaptiveHalpernIter_apply_of_pos`, `adaptiveHalpernIter_eq_generalHalpernIter`.
- Section 3.2, Lemma 3.1 and Remark 3.3: `adaptivePhi_ge_add`,
  `adaptivePhi_pos`, `adaptivePhi_succ_ge`, `norm_sub_adaptiveHalpernIter_sq_le`,
  `adaptivePhi_ge_add_of_forall_ne`, `norm_sub_adaptiveHalpernIter_sq_le_of_forall_ne`.
- Section 3.2, Theorem 3.3 (, Equation ):
  `norm_sub_adaptiveHalpernIter_le`, `norm_sub_adaptiveHalpernIter_le_of_forall_ne`,
  `norm_sub_adaptiveHalpernIter_le_infDist`, `exists_adaptiveHalpernIter_rate_tight_of_gt_neg_one`,
  `exists_adaptiveHalpernIter_lieder_rate_tight`,
  `exists_adaptiveHalpernIter_distinct_anchor_rate_tight`.
- Section 1, Equations – and Section 3.2, Remark 3.4(i):
  `adaptivePhi_same_anchor_zero`, `adaptivePhi_same_anchor_ge_nat`,
  `norm_sub_adaptiveHalpernIter_same_anchor_le`.
- Section 3.2, Remark 3.4(ii): `tendsto_norm_sub_adaptiveHalpernIter_zero`,
  `tendsto_adaptiveHalpernIter_convexProjection_of_not_summable`,
  `exists_fixedPoint_tendsto_adaptiveHalpernIter`,
  `exists_infinite_adaptiveHalpernIter_distinct_anchor_witness`.

## Formalization Notes

None. For finite-horizon bounds at step $k \ge 1$, the global non-stationarity convention
$x^j \neq T x^j$ ($\forall j \ge 0$) of Remark 3.3 is localized to the prefix $j < k$ (so that both
infinite trajectories and finite-horizon tightness examples terminating at a fixed point after step
$k$ are covered directly), and the omitted proof of strong convergence in Remark 3.4(ii) is
established in full on complete real Hilbert spaces by analyzing both the non-summable and summable
step-size regimes.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_05630

/-! ### Adaptive Halpern Algorithm (Section 3.2, Equations (23)–(24)) -/

section AdaptiveAlgorithmAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bundled state `(x_k, φ_k)` for the adaptive Halpern iteration on a real inner product space,
tracking the iterate $x_k \in H$ and adaptive parameter $\varphi_k \in \mathbb{R}$ simultaneously by
structural recursion on $k \in \mathbb{N}$. -/
noncomputable def adaptiveState (T : H → H) (u x₀ : H) : ℕ → H × ℝ
  | 0 => (x₀, 2 * ⟪x₀ - T x₀, u - x₀⟫_ℝ / ‖x₀ - T x₀‖ ^ 2)
  | k + 1 =>
    let xk := (adaptiveState T u x₀ k).1
    let φ := 2 * ⟪xk - T xk, u - xk⟫_ℝ / ‖xk - T xk‖ ^ 2 + 1
    ((1 / (φ + 1)) • u + (φ / (φ + 1)) • T xk, φ)

/-- The general Halpern iterate sequence $x_k$ with adaptive anchoring parameters, starting from
$x_0$ with anchor $u \in H$ and update
$x_{k+1} = \frac{1}{\varphi_{k+1} + 1} u + \frac{\varphi_{k+1}}{\varphi_{k+1} + 1} T(x_k)$. -/
noncomputable def adaptiveHalpernIter (T : H → H) (u x₀ : H) (k : ℕ) : H :=
  (adaptiveState T u x₀ k).1

/-- The adaptive parameter sequence $\varphi_k$ associated with `adaptiveHalpernIter`, defined by
$\varphi_0 = \frac{2 \langle x_0 - T x_0, u - x_0 \rangle}{\|x_0 - T x_0\|^2}$ and
$\varphi_{k+1} = \frac{2 \langle x_k - T x_k, u - x_k \rangle}{\|x_k - T x_k\|^2} + 1$. -/
noncomputable def adaptivePhi (T : H → H) (u x₀ : H) (k : ℕ) : ℝ :=
  (adaptiveState T u x₀ k).2

/-- Definitional characterization of `adaptivePhi` by cases on $k \in \mathbb{N}$. -/
theorem adaptivePhi_def (T : H → H) (u x₀ : H) :
    ∀ k : ℕ, adaptivePhi T u x₀ k =
      match k with
      | 0 => 2 * ⟪x₀ - T x₀, u - x₀⟫_ℝ / ‖x₀ - T x₀‖ ^ 2
      | m + 1 =>
        2 * ⟪adaptiveHalpernIter T u x₀ m - T (adaptiveHalpernIter T u x₀ m),
          u - adaptiveHalpernIter T u x₀ m⟫_ℝ /
          ‖adaptiveHalpernIter T u x₀ m - T (adaptiveHalpernIter T u x₀ m)‖ ^ 2 + 1
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial adaptive parameter value $\varphi_0$. -/
@[simp, grind =]
theorem adaptivePhi_zero (T : H → H) (u x₀ : H) :
    adaptivePhi T u x₀ 0 = 2 * ⟪x₀ - T x₀, u - x₀⟫_ℝ / ‖x₀ - T x₀‖ ^ 2 :=
  rfl

/-- Successor recursion formula for the adaptive parameter $\varphi_{k+1}$. -/
@[simp, grind =]
theorem adaptivePhi_succ (T : H → H) (u x₀ : H) (k : ℕ) :
    adaptivePhi T u x₀ (k + 1) =
      2 * ⟪adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k),
        u - adaptiveHalpernIter T u x₀ k⟫_ℝ /
        ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ^ 2 + 1 :=
  rfl

/-- First adaptive parameter identity $\varphi_1 = \varphi_0 + 1$. -/
theorem adaptivePhi_one (T : H → H) (u x₀ : H) :
    adaptivePhi T u x₀ 1 = adaptivePhi T u x₀ 0 + 1 :=
  rfl

/-- Definitional characterization of `adaptiveHalpernIter` by cases on $k \in \mathbb{N}$. -/
theorem adaptiveHalpernIter_def (T : H → H) (u x₀ : H) :
    ∀ k : ℕ, adaptiveHalpernIter T u x₀ k =
      match k with
      | 0 => x₀
      | m + 1 =>
        (1 / (adaptivePhi T u x₀ (m + 1) + 1)) • u +
          (adaptivePhi T u x₀ (m + 1) / (adaptivePhi T u x₀ (m + 1) + 1)) •
            T (adaptiveHalpernIter T u x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `adaptiveHalpernIter` at $k = 0$. -/
@[simp, grind =]
theorem adaptiveHalpernIter_zero (T : H → H) (u x₀ : H) :
    adaptiveHalpernIter T u x₀ 0 = x₀ :=
  rfl

/-- One-step recursion formula for `adaptiveHalpernIter` at $k + 1$. -/
@[simp, grind =]
theorem adaptiveHalpernIter_succ (T : H → H) (u x₀ : H) (k : ℕ) :
    adaptiveHalpernIter T u x₀ (k + 1) =
      (1 / (adaptivePhi T u x₀ (k + 1) + 1)) • u +
        (adaptivePhi T u x₀ (k + 1) / (adaptivePhi T u x₀ (k + 1) + 1)) •
          T (adaptiveHalpernIter T u x₀ k) :=
  rfl

/-- Positive-index recursion formula
$x_k = \frac{1}{\varphi_k + 1} u + \frac{\varphi_k}{\varphi_k + 1} T(x_{k-1})$ for $k \ge 1$. -/
theorem adaptiveHalpernIter_apply_of_pos (T : H → H) (u x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    adaptiveHalpernIter T u x₀ k =
      (1 / (adaptivePhi T u x₀ k + 1)) • u +
        (adaptivePhi T u x₀ k / (adaptivePhi T u x₀ k + 1)) •
          T (adaptiveHalpernIter T u x₀ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Whenever $\varphi_{j+1} + 1 \neq 0$ for all $j < k$, `adaptiveHalpernIter` agrees at step $k$
with `generalHalpernIter` driven by the anchoring sequence
$\lambda_m = \frac{1}{\varphi_m + 1}$. -/
theorem adaptiveHalpernIter_eq_generalHalpernIter (T : H → H) (u x₀ : H) {k : ℕ}
    (hden : ∀ j < k, adaptivePhi T u x₀ (j + 1) + 1 ≠ 0) :
    adaptiveHalpernIter T u x₀ k =
      generalHalpernIter T (fun m ↦ 1 / (adaptivePhi T u x₀ m + 1)) u x₀ k := by
  induction k with
  | zero =>
    rw [adaptiveHalpernIter_zero, generalHalpernIter_zero]
  | succ m ih =>
    have ih' := ih (fun j hj ↦ hden j (Nat.lt_succ_of_lt hj))
    have hne : adaptivePhi T u x₀ (m + 1) + 1 ≠ 0 := hden m (Nat.lt_succ_self m)
    rw [adaptiveHalpernIter_succ, generalHalpernIter_succ, ih']
    have hcoef : 1 - 1 / (adaptivePhi T u x₀ (m + 1) + 1) =
        adaptivePhi T u x₀ (m + 1) / (adaptivePhi T u x₀ (m + 1) + 1) := by
      field_simp [hne]
      ring
    rw [hcoef]

/-! ### Fundamental Adaptive Parameter Bounds (Section 3.2, Lemma 3.1 and Remark 3.3) -/

/-- Single-step displacement-inner-product inequality: if $T$ is nonexpansive,
$x_m \neq T(x_m)$, and $\varphi_{m+1} > 0$, then
$\|x_{m+1} - T(x_{m+1})\|^2 \le \frac{2}{\varphi_{m+1}}
  \langle x_{m+1} - T(x_{m+1}), u - x_{m+1} \rangle$. -/
private lemma norm_sub_adaptiveHalpernIter_succ_sq_le {T : H → H} (hT : LipschitzWith 1 T)
    {u x₀ : H} {m : ℕ}
    (hxm : adaptiveHalpernIter T u x₀ m ≠ T (adaptiveHalpernIter T u x₀ m))
    (hφ : 0 < adaptivePhi T u x₀ (m + 1)) :
    ‖adaptiveHalpernIter T u x₀ (m + 1) - T (adaptiveHalpernIter T u x₀ (m + 1))‖ ^ 2 ≤
      (2 / adaptivePhi T u x₀ (m + 1)) *
        ⟪adaptiveHalpernIter T u x₀ (m + 1) - T (adaptiveHalpernIter T u x₀ (m + 1)),
          u - adaptiveHalpernIter T u x₀ (m + 1)⟫_ℝ := by
  set xm : H := adaptiveHalpernIter T u x₀ m
  set xnext : H := adaptiveHalpernIter T u x₀ (m + 1)
  set φ : ℝ := adaptivePhi T u x₀ (m + 1)
  have hφ_ne : φ ≠ 0 := hφ.ne'
  have hφ1_pos : 0 < φ + 1 := by linarith
  have hφ1_ne : φ + 1 ≠ 0 := hφ1_pos.ne'
  have hxm_norm_ne : ‖xm - T xm‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxm))
  have hxnext_eq : xnext = (1 / (φ + 1)) • u + (φ / (φ + 1)) • T xm :=
    adaptiveHalpernIter_succ T u x₀ m
  have hinv_diff : (1 / φ) • (xnext - u) = -(1 / (φ + 1)) • (u - T xm) := by
    rw [hxnext_eq]
    have h1 : 1 / φ * (1 / (φ + 1) - 1) = -(1 / (φ + 1)) := by field_simp [hφ_ne, hφ1_ne]; ring
    have h2 : 1 / φ * (φ / (φ + 1)) = 1 / (φ + 1) := by field_simp [hφ_ne, hφ1_ne]
    calc (1 / φ) • ((1 / (φ + 1)) • u + (φ / (φ + 1)) • T xm - u)
        = (1 / φ) • ((1 / (φ + 1) - 1) • u + (φ / (φ + 1)) • T xm) := by
          congr 1; module
      _ = (1 / φ * (1 / (φ + 1) - 1)) • u + (1 / φ * (φ / (φ + 1))) • T xm := by
          rw [smul_add, smul_smul, smul_smul]
      _ = (-(1 / (φ + 1))) • u + (1 / (φ + 1)) • T xm := by rw [h1, h2]
      _ = -(1 / (φ + 1)) • (u - T xm) := by module
  have hTxm_eq : T xm - T xnext = (xnext - T xnext) + (1 / φ) • (xnext - u) := by
    have hTxm : xnext + (1 / φ) • (xnext - u) = T xm := by
      rw [hinv_diff, hxnext_eq, neg_smul, smul_sub]
      have hsum : φ / (φ + 1) + 1 / (φ + 1) = 1 := by field_simp [hφ1_ne]
      calc (1 / (φ + 1)) • u + (φ / (φ + 1)) • T xm + -((1 / (φ + 1)) • u - (1 / (φ + 1)) • T xm)
          = (φ / (φ + 1) + 1 / (φ + 1)) • T xm := by rw [add_smul]; abel
        _ = T xm := by rw [hsum, one_smul]
    calc T xm - T xnext = (xnext + (1 / φ) • (xnext - u)) - T xnext := by rw [hTxm]
      _ = (xnext - T xnext) + (1 / φ) • (xnext - u) := by abel
  have hxm_xnext : xm - xnext = (xm - T xm) - (1 / (φ + 1)) • (u - T xm) := by
    rw [hxnext_eq]
    have hcoef : 1 - φ / (φ + 1) = 1 / (φ + 1) := by field_simp [hφ1_ne]; ring
    calc xm - ((1 / (φ + 1)) • u + (φ / (φ + 1)) • T xm)
        = (xm - T xm) - ((1 / (φ + 1)) • u - (1 - φ / (φ + 1)) • T xm) := by
          rw [sub_smul, one_smul]; abel
      _ = (xm - T xm) - (1 / (φ + 1)) • (u - T xm) := by rw [hcoef, smul_sub]
  have hnorm_cancel : ‖(1 / φ) • (xnext - u)‖ ^ 2 = ‖(1 / (φ + 1)) • (u - T xm)‖ ^ 2 := by
    rw [hinv_diff, neg_smul, norm_neg]
  have hT_sq : ‖T xm - T xnext‖ ^ 2 ≤ ‖xm - xnext‖ ^ 2 := by
    have hlip : ‖T xm - T xnext‖ ≤ ‖xm - xnext‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hT.dist_le_mul xm xnext
    exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hlhs_exp : ‖T xm - T xnext‖ ^ 2 =
      ‖xnext - T xnext‖ ^ 2 + (2 / φ) * ⟪xnext - T xnext, xnext - u⟫_ℝ +
        ‖(1 / φ) • (xnext - u)‖ ^ 2 := by
    rw [hTxm_eq, norm_add_sq_real, real_inner_smul_right]
    ring
  have hrhs_exp : ‖xm - xnext‖ ^ 2 =
      ‖xm - T xm‖ ^ 2 - (2 / (φ + 1)) * ⟪xm - T xm, u - T xm⟫_ℝ +
        ‖(1 / (φ + 1)) • (u - T xm)‖ ^ 2 := by
    rw [hxm_xnext, norm_sub_sq_real, real_inner_smul_right]
    ring
  have hφ_def : (φ - 1) * ‖xm - T xm‖ ^ 2 = 2 * ⟪xm - T xm, u - xm⟫_ℝ := by
    have hsucc : φ - 1 = 2 * ⟪xm - T xm, u - xm⟫_ℝ / ‖xm - T xm‖ ^ 2 := by
      dsimp only [φ, xm]
      rw [adaptivePhi_succ]
      ring
    rw [hsucc, div_mul_cancel₀ _ hxm_norm_ne]
  have hrhs_zero : ‖xm - T xm‖ ^ 2 - (2 / (φ + 1)) * ⟪xm - T xm, u - T xm⟫_ℝ = 0 := by
    have hsplit : u - T xm = (u - xm) + (xm - T xm) := by abel
    rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
    calc ‖xm - T xm‖ ^ 2 - (2 / (φ + 1)) * (⟪xm - T xm, u - xm⟫_ℝ + ‖xm - T xm‖ ^ 2)
        = ((φ - 1) * ‖xm - T xm‖ ^ 2 - 2 * ⟪xm - T xm, u - xm⟫_ℝ) / (φ + 1) := by
          field_simp [hφ1_ne]; ring
      _ = 0 := by rw [hφ_def, sub_self, zero_div]
  have hineq : ‖xnext - T xnext‖ ^ 2 + (2 / φ) * ⟪xnext - T xnext, xnext - u⟫_ℝ ≤ 0 := by
    linarith [hT_sq, hlhs_exp, hrhs_exp, hnorm_cancel, hrhs_zero]
  have hinner_neg : ⟪xnext - T xnext, xnext - u⟫_ℝ = -⟪xnext - T xnext, u - xnext⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  rw [hinner_neg, mul_neg] at hineq
  linarith

/-- Step-growth helper: if $\varphi_k > 0$,
$\|x_k - T x_k\|^2 \le \frac{2}{\varphi_k} \langle x_k - T x_k, u - x_k \rangle$, and
$x_k \neq T x_k$, then $\varphi_k + 1 \le \varphi_{k+1}$. -/
private lemma adaptivePhi_succ_ge_of_sq_le {T : H → H} {u x₀ : H} {k : ℕ}
    (hφk : 0 < adaptivePhi T u x₀ k)
    (hsq : ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ^ 2 ≤
      (2 / adaptivePhi T u x₀ k) *
        ⟪adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k),
          u - adaptiveHalpernIter T u x₀ k⟫_ℝ)
    (hxk : adaptiveHalpernIter T u x₀ k ≠ T (adaptiveHalpernIter T u x₀ k)) :
    adaptivePhi T u x₀ k + 1 ≤ adaptivePhi T u x₀ (k + 1) := by
  set xk : H := adaptiveHalpernIter T u x₀ k
  set φk : ℝ := adaptivePhi T u x₀ k
  have hnorm_pos : 0 < ‖xk - T xk‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxk))
  have hmul : φk * ‖xk - T xk‖ ^ 2 ≤ 2 * ⟪xk - T xk, u - xk⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hsq hφk.le
    have h2 : φk * (2 / φk * ⟪xk - T xk, u - xk⟫_ℝ) = 2 * ⟪xk - T xk, u - xk⟫_ℝ := by
      field_simp [hφk.ne']
    linarith
  have hdiv : φk ≤ 2 * ⟪xk - T xk, u - xk⟫_ℝ / ‖xk - T xk‖ ^ 2 :=
    (le_div_iff₀ hnorm_pos).mpr hmul
  rw [adaptivePhi_succ]
  linarith

/-- Simultaneous induction establishing both adaptive parameter growth and the step-$k$
displacement-inner-product inequality for all $k \ge 1$. -/
private lemma adaptivePhi_ge_add_and_norm_sub_sq_le {T : H → H} (hT : LipschitzWith 1 T)
    {u x₀ : H} (hφ₀ : -1 < adaptivePhi T u x₀ 0) {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j)) :
    adaptivePhi T u x₀ 0 + (k : ℝ) ≤ adaptivePhi T u x₀ k ∧
      ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ^ 2 ≤
        (2 / adaptivePhi T u x₀ k) *
          ⟪adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k),
            u - adaptiveHalpernIter T u x₀ k⟫_ℝ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have hx₀ : adaptiveHalpernIter T u x₀ 0 ≠ T (adaptiveHalpernIter T u x₀ 0) :=
      hne 0 Nat.zero_lt_one
    have hφ₁_eq : adaptivePhi T u x₀ 1 = adaptivePhi T u x₀ 0 + 1 := adaptivePhi_one T u x₀
    have hφ₁_pos : 0 < adaptivePhi T u x₀ 1 := by linarith
    refine ⟨by rw [hφ₁_eq]; push_cast; linarith, ?_⟩
    exact norm_sub_adaptiveHalpernIter_succ_sq_le hT hx₀ hφ₁_pos
  | succ n ih =>
    have hne_prev : ∀ j < n + 1, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j) :=
      fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
    obtain ⟨hge, hsq⟩ := ih (Nat.le_add_left 1 n) hne_prev
    have hxn : adaptiveHalpernIter T u x₀ (n + 1) ≠ T (adaptiveHalpernIter T u x₀ (n + 1)) :=
      hne (n + 1) (Nat.lt_succ_self (n + 1))
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    have hφ_pos : 0 < adaptivePhi T u x₀ (n + 1) := by linarith
    have hstep := adaptivePhi_succ_ge_of_sq_le hφ_pos hsq hxn
    have hge_next : adaptivePhi T u x₀ 0 + ((n + 1 + 1 : ℕ) : ℝ) ≤
        adaptivePhi T u x₀ (n + 1 + 1) := by
      push_cast at hge ⊢
      linarith
    have hφ_next_pos : 0 < adaptivePhi T u x₀ (n + 1 + 1) := by
      push_cast at hge_next
      linarith
    exact ⟨hge_next, norm_sub_adaptiveHalpernIter_succ_sq_le hT hxn hφ_next_pos⟩

/-- Linear lower bound $\varphi_k \ge \varphi_0 + k$ on the adaptive parameter at step $k \ge 1$
when $T$ is nonexpansive, $\varphi_0 > -1$, and $x_j \neq T(x_j)$ for all $j < k$. -/
theorem adaptivePhi_ge_add {T : H → H} (hT : LipschitzWith 1 T) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0) {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j)) :
    adaptivePhi T u x₀ 0 + (k : ℝ) ≤ adaptivePhi T u x₀ k :=
  (adaptivePhi_ge_add_and_norm_sub_sq_le hT hφ₀ hk hne).1

/-- Strict positivity $\varphi_k > 0$ of the adaptive parameter at step $k \ge 1$ when $T$ is
nonexpansive, $\varphi_0 > -1$, and $x_j \neq T(x_j)$ for all $j < k$. -/
theorem adaptivePhi_pos {T : H → H} (hT : LipschitzWith 1 T) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0) {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j)) :
    0 < adaptivePhi T u x₀ k := by
  have hge := adaptivePhi_ge_add hT hφ₀ hk hne
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  linarith

/-- One-step growth $\varphi_k + 1 \le \varphi_{k+1}$ at step $k \ge 1$ when $T$ is nonexpansive,
$\varphi_0 > -1$, $x_j \neq T(x_j)$ for all $j < k$, and $x_k \neq T(x_k)$. -/
theorem adaptivePhi_succ_ge {T : H → H} (hT : LipschitzWith 1 T) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0) {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j))
    (hxk : adaptiveHalpernIter T u x₀ k ≠ T (adaptiveHalpernIter T u x₀ k)) :
    adaptivePhi T u x₀ k + 1 ≤ adaptivePhi T u x₀ (k + 1) :=
  adaptivePhi_succ_ge_of_sq_le (adaptivePhi_pos hT hφ₀ hk hne)
    (adaptivePhi_ge_add_and_norm_sub_sq_le hT hφ₀ hk hne).2 hxk

/-- Squared displacement inner-product inequality
$\|x_k - T(x_k)\|^2 \le \frac{2}{\varphi_k} \langle x_k - T(x_k), u - x_k \rangle$ at step $k \ge 1$
when $T$ is nonexpansive, $\varphi_0 > -1$, and $x_j \neq T(x_j)$ for all $j < k$. -/
theorem norm_sub_adaptiveHalpernIter_sq_le {T : H → H} (hT : LipschitzWith 1 T) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0) {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j)) :
    ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ^ 2 ≤
      (2 / adaptivePhi T u x₀ k) *
        ⟪adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k),
          u - adaptiveHalpernIter T u x₀ k⟫_ℝ :=
  (adaptivePhi_ge_add_and_norm_sub_sq_le hT hφ₀ hk hne).2

/-- Global non-stationarity specialization of `adaptivePhi_ge_add`: if $x_j \neq T(x_j)$ for all
$j \in \mathbb{N}$, then $\varphi_k \ge \varphi_0 + k$ for every $k \ge 1$. -/
theorem adaptivePhi_ge_add_of_forall_ne {T : H → H} (hT : LipschitzWith 1 T) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0)
    (hne : ∀ j, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j))
    {k : ℕ} (hk : 1 ≤ k) :
    adaptivePhi T u x₀ 0 + (k : ℝ) ≤ adaptivePhi T u x₀ k :=
  adaptivePhi_ge_add hT hφ₀ hk (fun j _ ↦ hne j)

/-- Global non-stationarity specialization of `norm_sub_adaptiveHalpernIter_sq_le`: if
$x_j \neq T(x_j)$ for all $j \in \mathbb{N}$, then
$\|x_k - T(x_k)\|^2 \le \frac{2}{\varphi_k} \langle x_k - T(x_k), u - x_k \rangle$ for all
$k \ge 1$. -/
theorem norm_sub_adaptiveHalpernIter_sq_le_of_forall_ne {T : H → H} (hT : LipschitzWith 1 T)
    {u x₀ : H} (hφ₀ : -1 < adaptivePhi T u x₀ 0)
    (hne : ∀ j, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ^ 2 ≤
      (2 / adaptivePhi T u x₀ k) *
        ⟪adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k),
          u - adaptiveHalpernIter T u x₀ k⟫_ℝ :=
  norm_sub_adaptiveHalpernIter_sq_le hT hφ₀ hk (fun j _ ↦ hne j)

/-! ### Convergence Rate Estimate and Tightness (Section 3.2, Theorem 3.3) -/

/-- Convergence rate estimate for the general adaptive Halpern iteration with possibly distinct
anchor $u$ and initial guess $x_0$: if $T : H \to H$ is nonexpansive, $x^* \in \mathrm{Fix}(T)$,
$\varphi_0 > -1$, $k \ge 1$, and $x_j \neq T(x_j)$ for all $j < k$, then
$$\|x_k - T(x_k)\| \le \frac{2}{\varphi_k + 1} \|u - x^*\|.$$ -/
theorem norm_sub_adaptiveHalpernIter_le {T : H → H} (hT : LipschitzWith 1 T)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0) {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j)) :
    ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ≤
      (2 / (adaptivePhi T u x₀ k + 1)) * ‖u - xStar‖ := by
  set xk : H := adaptiveHalpernIter T u x₀ k
  set φk : ℝ := adaptivePhi T u x₀ k
  have hφk_pos : 0 < φk := adaptivePhi_pos hT hφ₀ hk hne
  have hφk_gt : -1 < φk := by linarith
  have hφk1_pos : 0 < φk + 1 := by linarith
  have hid := quad_inner_completion_identity (xk - T xk) (xk - u) (T xk - xStar) hφk_gt
  have hac : (xk - T xk) + (T xk - xStar) = xk - xStar := by abel
  have hacb : xk - xStar - (xk - u) = u - xStar := by abel
  rw [hac, hacb] at hid
  have hsq_in := norm_sub_adaptiveHalpernIter_sq_le hT hφ₀ hk hne
  have hφ_in : φk * ‖xk - T xk‖ ^ 2 + 2 * ⟪xk - T xk, xk - u⟫_ℝ ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hsq_in hφk_pos.le
    have h2 : φk * (2 / φk * ⟪xk - T xk, u - xk⟫_ℝ) = 2 * ⟪xk - T xk, u - xk⟫_ℝ := by
      field_simp [hφk_pos.ne']
    have hneg : ⟪xk - T xk, xk - u⟫_ℝ = -⟪xk - T xk, u - xk⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hT_sq : ‖T xk - xStar‖ ^ 2 - ‖xk - xStar‖ ^ 2 ≤ 0 := by
    have hlip : ‖T xk - xStar‖ ≤ ‖xk - xStar‖ := by
      have h := hT.dist_le_mul xk xStar
      simpa only [hxStar.eq, dist_eq_norm, NNReal.coe_one, one_mul] using h
    linarith [pow_le_pow_left₀ (norm_nonneg _) hlip 2]
  have hrem_nn : 0 ≤ (2 / (φk + 1)) * ‖u - xStar - ((φk + 1) / 2) • (xk - T xk)‖ ^ 2 :=
    mul_nonneg (div_nonneg zero_le_two hφk1_pos.le) (sq_nonneg _)
  have hdiff_le : ((φk + 1) / 2) * ‖xk - T xk‖ ^ 2 ≤ (2 / (φk + 1)) * ‖u - xStar‖ ^ 2 := by
    linarith [hid, hφ_in, hT_sq, hrem_nn]
  have hsq_bound : ‖xk - T xk‖ ^ 2 ≤ ((2 / (φk + 1)) * ‖u - xStar‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (div_nonneg zero_le_two hφk1_pos.le)
    have hl : 2 / (φk + 1) * ((φk + 1) / 2 * ‖xk - T xk‖ ^ 2) = ‖xk - T xk‖ ^ 2 := by
      field_simp [hφk1_pos.ne']
    have hr : 2 / (φk + 1) * (2 / (φk + 1) * ‖u - xStar‖ ^ 2) =
        ((2 / (φk + 1)) * ‖u - xStar‖) ^ 2 := by ring
    linarith
  have hrhs_nn : 0 ≤ (2 / (φk + 1)) * ‖u - xStar‖ :=
    mul_nonneg (div_nonneg zero_le_two hφk1_pos.le) (norm_nonneg _)
  nlinarith [norm_nonneg (xk - T xk)]

/-- Global non-stationarity form of `norm_sub_adaptiveHalpernIter_le`: if $x_j \neq T(x_j)$ for all
$j \in \mathbb{N}$, then $\|x_k - T(x_k)\| \le \frac{2}{\varphi_k + 1} \|u - x^*\|$ for all
$k \ge 1$ and $x^* \in \mathrm{Fix}(T)$. -/
theorem norm_sub_adaptiveHalpernIter_le_of_forall_ne {T : H → H} (hT : LipschitzWith 1 T)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0)
    (hne : ∀ j, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ≤
      (2 / (adaptivePhi T u x₀ k + 1)) * ‖u - xStar‖ :=
  norm_sub_adaptiveHalpernIter_le hT hxStar hφ₀ hk (fun j _ ↦ hne j)

/-- Infimal-distance form of the adaptive Halpern convergence rate bound: when
$\mathrm{Fix}(T) \neq \varnothing$, taking the infimum over $x^* \in \mathrm{Fix}(T)$ yields
$\|x_k - T(x_k)\| \le \frac{2}{\varphi_k + 1} \mathrm{dist}(u, \mathrm{Fix}(T))$. -/
theorem norm_sub_adaptiveHalpernIter_le_infDist {T : H → H} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0) {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T u x₀ j ≠ T (adaptiveHalpernIter T u x₀ j)) :
    ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ≤
      (2 / (adaptivePhi T u x₀ k + 1)) * Metric.infDist u (Function.fixedPoints T) := by
  set C : ℝ := 2 / (adaptivePhi T u x₀ k + 1)
  have hφk_pos : 0 < adaptivePhi T u x₀ k := adaptivePhi_pos hT hφ₀ hk hne
  have hC_pos : 0 < C := div_pos two_pos (by linarith)
  have hle_dist : ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ / C ≤
      Metric.infDist u (Function.fixedPoints T) := by
    refine (Metric.le_infDist hFix).mpr fun xStar hxStar ↦ ?_
    rw [dist_eq_norm, div_le_iff₀ hC_pos, mul_comm]
    exact norm_sub_adaptiveHalpernIter_le hT hxStar hφ₀ hk hne
  have hmul := (div_le_iff₀ hC_pos).mp hle_dist
  linarith

/-- Parametrized tightness of the adaptive parameter lower bound and convergence rate estimate on
any nontrivial real inner product space: for every horizon $k \ge 1$ and every prescribed initial
parameter $\psi_0 > -1$, there exist a nonexpansive mapping $T : H \to H$, anchor $u$, initial guess
$x_0$, and fixed point $x^* \in \mathrm{Fix}(T)$ with $u \neq x^*$, $\psi_0 = 0 \iff u = x_0$,
$\varphi_m = \psi_0 + m$ and $x_m \neq T(x_m)$ for all $m \le k$, and exact equality
$\|x_k - T(x_k)\| = \frac{2}{\varphi_k + 1} \|u - x^*\|$. -/
theorem exists_adaptiveHalpernIter_rate_tight_of_gt_neg_one [Nontrivial H] {k : ℕ} (hk : 1 ≤ k)
    {ψ₀ : ℝ} (hψ₀ : -1 < ψ₀) :
    ∃ (T : H → H) (u x₀ xStar : H),
      LipschitzWith 1 T ∧
      xStar ∈ Function.fixedPoints T ∧
      u ≠ xStar ∧
      (ψ₀ = 0 ↔ u = x₀) ∧
      (∀ m ≤ k, adaptivePhi T u x₀ m = ψ₀ + (m : ℝ)) ∧
      (∀ m ≤ k, adaptiveHalpernIter T u x₀ m ≠ T (adaptiveHalpernIter T u x₀ m)) ∧
      ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ =
        (2 / (adaptivePhi T u x₀ k + 1)) * ‖u - xStar‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set e : H := (‖v‖⁻¹ : ℝ) • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hden_pos : 0 < ψ₀ + (k : ℝ) + 1 := by linarith
  let c : ℝ := 1 / (ψ₀ + (k : ℝ) + 1)
  have hc_pos : 0 < c := div_pos one_pos hden_pos
  have hc_mul : (ψ₀ + (k : ℝ) + 1) * c = 1 := by
    dsimp [c]; field_simp [hden_pos.ne']
  let T : H → H := fun x ↦ (|⟪x, e⟫_ℝ - c| - c) • e
  have hT_lip : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [T, dist_eq_norm, NNReal.coe_one, one_mul]
    rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
      show (|⟪x, e⟫_ℝ - c| - c) - (|⟪y, e⟫_ℝ - c| - c) = |⟪x, e⟫_ℝ - c| - |⟪y, e⟫_ℝ - c| by ring]
    calc |(|⟪x, e⟫_ℝ - c| - |⟪y, e⟫_ℝ - c|)|
        ≤ |(⟪x, e⟫_ℝ - c) - (⟪y, e⟫_ℝ - c)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |⟪x - y, e⟫_ℝ| := by rw [inner_sub_left]; ring_nf
      _ ≤ ‖x - y‖ * ‖e‖ := abs_real_inner_le_norm (x - y) e
      _ = ‖x - y‖ := by rw [he_norm, mul_one]
  have h0_fix : (0 : H) ∈ Function.fixedPoints T := by
    change T 0 = 0
    simp only [T, inner_zero_left, zero_sub, abs_neg, abs_of_pos hc_pos, sub_self, zero_smul]
  let u : H := e
  let x₀ : H := (1 - ψ₀ * c) • e
  let α : ℕ → ℝ := fun m ↦ 1 - (ψ₀ + (m : ℝ)) * c
  have hα_ge_c : ∀ {m : ℕ}, m ≤ k → c ≤ α m := fun {m} hm ↦ by
    have hm_le : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm
    have hdiff : α m - c = ((k : ℝ) - (m : ℝ)) * c := by
      dsimp [α]
      calc 1 - (ψ₀ + (m : ℝ)) * c - c
          = (ψ₀ + (k : ℝ) + 1) * c - (ψ₀ + (m : ℝ)) * c - c := by rw [hc_mul]
        _ = ((k : ℝ) - (m : ℝ)) * c := by ring
    have hnn : 0 ≤ ((k : ℝ) - (m : ℝ)) * c := mul_nonneg (sub_nonneg.mpr hm_le) hc_pos.le
    linarith
  have hT_α : ∀ {m : ℕ}, m ≤ k → T (α m • e) = (α m - 2 * c) • e := fun {m} hm ↦ by
    have hge := sub_nonneg.mpr (hα_ge_c hm)
    dsimp [T]
    rw [inner_smul_left, RCLike.conj_to_real, he_inner, mul_one, abs_of_nonneg hge]
    congr 1; ring
  have hdisp_α : ∀ {m : ℕ}, m ≤ k → α m • e - T (α m • e) = (2 * c) • e := fun {m} hm ↦ by
    rw [hT_α hm, ← sub_smul]
    congr 1; ring
  have htraj : ∀ m ≤ k,
      adaptiveHalpernIter T u x₀ m = α m • e ∧ adaptivePhi T u x₀ m = ψ₀ + (m : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp [α, x₀], ?_⟩
      rw [adaptivePhi_zero]
      have hx0 : x₀ = α 0 • e := by simp [α, x₀]
      have hd0 : x₀ - T x₀ = (2 * c) • e := by rw [hx0]; exact hdisp_α (Nat.zero_le k)
      have hu0 : u - x₀ = (ψ₀ * c) • e := by
        dsimp only [u, x₀]
        module
      rw [hd0, hu0, inner_smul_left, inner_smul_right, RCLike.conj_to_real, he_inner, mul_one,
        norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c)]
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp [hc_ne]
      ring
    | succ n ih =>
      have hn_le : n ≤ k := Nat.le_of_succ_le hm
      obtain ⟨hx_n, -⟩ := ih hn_le
      have hdn : adaptiveHalpernIter T u x₀ n - T (adaptiveHalpernIter T u x₀ n) = (2 * c) • e := by
        rw [hx_n]; exact hdisp_α hn_le
      have hun : u - adaptiveHalpernIter T u x₀ n = ((ψ₀ + (n : ℝ)) * c) • e := by
        rw [hx_n]
        dsimp only [u, α]
        module
      have hφ_succ : adaptivePhi T u x₀ (n + 1) = ψ₀ + ((n + 1 : ℕ) : ℝ) := by
        rw [adaptivePhi_succ, hdn, hun, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          he_inner, mul_one, norm_smul, he_norm, mul_one,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c)]
        have hc_ne : c ≠ 0 := hc_pos.ne'
        push_cast
        field_simp [hc_ne]
        ring
      refine ⟨?_, hφ_succ⟩
      rw [adaptiveHalpernIter_succ, hφ_succ, hx_n, hT_α hn_le]
      have hcoef : 1 / (ψ₀ + ((n + 1 : ℕ) : ℝ) + 1) +
          ((ψ₀ + ((n + 1 : ℕ) : ℝ)) / (ψ₀ + ((n + 1 : ℕ) : ℝ) + 1)) *
            (1 - (ψ₀ + (n : ℝ)) * c - 2 * c) =
          1 - (ψ₀ + ((n + 1 : ℕ) : ℝ)) * c := by
        have hden_n : ψ₀ + ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          push_cast; linarith
        push_cast at hden_n ⊢
        dsimp only [c]
        field_simp [hden_n, hden_pos.ne']
        ring
      change (1 / (ψ₀ + ((n + 1 : ℕ) : ℝ) + 1)) • e +
          ((ψ₀ + ((n + 1 : ℕ) : ℝ)) / (ψ₀ + ((n + 1 : ℕ) : ℝ) + 1)) •
            ((1 - (ψ₀ + (n : ℝ)) * c - 2 * c) • e) =
        (1 - (ψ₀ + ((n + 1 : ℕ) : ℝ)) * c) • e
      rw [← hcoef, add_smul, mul_smul]
  refine ⟨T, u, x₀, 0, hT_lip, h0_fix, by simpa [u] using he_ne, ?_,
    fun m hm ↦ (htraj m hm).2, fun m hm ↦ ?_, ?_⟩
  · constructor
    · intro h0
      simp [u, x₀, h0]
    · intro heq
      have hsub : (ψ₀ * c) • e = 0 := by
        calc (ψ₀ * c) • e = u - x₀ := by dsimp only [u, x₀]; module
          _ = 0 := sub_eq_zero.mpr heq
      rcases smul_eq_zero.mp hsub with hmul | he0
      · exact (mul_eq_zero.mp hmul).resolve_right hc_pos.ne'
      · exact absurd he0 he_ne
  · intro h_eq
    have hd : adaptiveHalpernIter T u x₀ m - T (adaptiveHalpernIter T u x₀ m) = (2 * c) • e := by
      rw [(htraj m hm).1]; exact hdisp_α hm
    rw [sub_eq_zero.mpr h_eq] at hd
    have hnorm := congrArg norm hd.symm
    rw [norm_smul, he_norm, mul_one, norm_zero,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c)] at hnorm
    linarith
  · rw [(htraj k le_rfl).1, (htraj k le_rfl).2, hdisp_α le_rfl, sub_zero, norm_smul, he_norm,
      mul_one, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c)]
    dsimp [c]
    ring

/-- Tightness of the adaptive Halpern convergence rate in Lieder's equal-anchor setting ($u = x_0$,
$\varphi_0 = 0$): for any nontrivial real inner product space $H$ and any $k \ge 1$, there exist a
nonexpansive mapping $T : H \to H$, $u = x_0 \in H$, and $x^* \in \mathrm{Fix}(T)$ with
$u \neq x^*$, $\varphi_m = m$ and $x_m \neq T(x_m)$ for all $m \le k$, and
$\|x_k - T(x_k)\| = \frac{2}{\varphi_k + 1} \|u - x^*\|$. -/
theorem exists_adaptiveHalpernIter_lieder_rate_tight [Nontrivial H] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (T : H → H) (u x₀ xStar : H),
      LipschitzWith 1 T ∧
      xStar ∈ Function.fixedPoints T ∧
      u ≠ xStar ∧
      u = x₀ ∧
      (∀ m ≤ k, adaptivePhi T u x₀ m = (m : ℝ)) ∧
      (∀ m ≤ k, adaptiveHalpernIter T u x₀ m ≠ T (adaptiveHalpernIter T u x₀ m)) ∧
      ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ =
        (2 / (adaptivePhi T u x₀ k + 1)) * ‖u - xStar‖ := by
  obtain ⟨T, u, x₀, xStar, hT, hxStar, hu_ne, hiff, hφ, hne, hrate⟩ :=
    exists_adaptiveHalpernIter_rate_tight_of_gt_neg_one (H := H) hk (ψ₀ := 0) (by norm_num)
  refine ⟨T, u, x₀, xStar, hT, hxStar, hu_ne, hiff.mp rfl, fun m hm ↦ ?_, hne, hrate⟩
  simpa only [zero_add] using hφ m hm

/-- Tightness of the adaptive Halpern convergence rate with strictly distinct anchor and initial
guess ($u \neq x_0$): for any nontrivial real inner product space $H$, $k \ge 1$, and $\psi_0 > -1$
with $\psi_0 \neq 0$, there exist a nonexpansive mapping $T : H \to H$, $u \neq x_0$, and
$x^* \in \mathrm{Fix}(T)$ with $u \neq x^*$, $\varphi_m = \psi_0 + m$ and $x_m \neq T(x_m)$ for all
$m \le k$, and $\|x_k - T(x_k)\| = \frac{2}{\varphi_k + 1} \|u - x^*\|$. -/
theorem exists_adaptiveHalpernIter_distinct_anchor_rate_tight [Nontrivial H] {k : ℕ} (hk : 1 ≤ k)
    {ψ₀ : ℝ} (hψ₀ : -1 < ψ₀) (hψ₀_ne : ψ₀ ≠ 0) :
    ∃ (T : H → H) (u x₀ xStar : H),
      LipschitzWith 1 T ∧
      xStar ∈ Function.fixedPoints T ∧
      u ≠ xStar ∧
      u ≠ x₀ ∧
      (∀ m ≤ k, adaptivePhi T u x₀ m = ψ₀ + (m : ℝ)) ∧
      (∀ m ≤ k, adaptiveHalpernIter T u x₀ m ≠ T (adaptiveHalpernIter T u x₀ m)) ∧
      ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ =
        (2 / (adaptivePhi T u x₀ k + 1)) * ‖u - xStar‖ := by
  obtain ⟨T, u, x₀, xStar, hT, hxStar, hu_ne, hiff, hφ, hne, hrate⟩ :=
    exists_adaptiveHalpernIter_rate_tight_of_gt_neg_one (H := H) hk hψ₀
  exact ⟨T, u, x₀, xStar, hT, hxStar, hu_ne, fun heq ↦ hψ₀_ne (hiff.mpr heq), hφ, hne, hrate⟩

/-! ### Equal-Anchor Specialization (Section 1, Eqs. (3)–(5) and Remark 3.4(i)) -/

/-- When the anchor coincides with the initial guess ($u = x_0$), the initial adaptive parameter
vanishes: $\varphi_0 = 0$. -/
theorem adaptivePhi_same_anchor_zero (T : H → H) (x₀ : H) :
    adaptivePhi T x₀ x₀ 0 = 0 := by
  rw [adaptivePhi_zero, sub_self, inner_zero_right, mul_zero, zero_div]

/-- When $u = x_0$, $T$ is nonexpansive, and $x_j \neq T(x_j)$ for all $j < k$, the adaptive
parameter satisfies $\varphi_k \ge k$ for every $k \ge 1$. -/
theorem adaptivePhi_same_anchor_ge_nat {T : H → H} (hT : LipschitzWith 1 T) (x₀ : H)
    {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T x₀ x₀ j ≠ T (adaptiveHalpernIter T x₀ x₀ j)) :
    (k : ℝ) ≤ adaptivePhi T x₀ x₀ k := by
  have hφ₀ : -1 < adaptivePhi T x₀ x₀ 0 := by
    rw [adaptivePhi_same_anchor_zero]
    norm_num
  have hge := adaptivePhi_ge_add hT hφ₀ hk hne
  rw [adaptivePhi_same_anchor_zero, zero_add] at hge
  exact hge

/-- Equal-anchor specialization ($u = x_0$) of the adaptive Halpern convergence rate bound,
recovering the He–Xu–Dong rate and dominating Lieder's $\frac{2}{k + 1} \|x_0 - x^*\|$ bound:
$$\|x_k - T(x_k)\| \le \frac{2}{\varphi_k + 1} \|x_0 - x^*\|
  \le \frac{2}{k + 1} \|x_0 - x^*\|.$$ -/
theorem norm_sub_adaptiveHalpernIter_same_anchor_le {T : H → H} (hT : LipschitzWith 1 T)
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) (x₀ : H) {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ j < k, adaptiveHalpernIter T x₀ x₀ j ≠ T (adaptiveHalpernIter T x₀ x₀ j)) :
    ‖adaptiveHalpernIter T x₀ x₀ k - T (adaptiveHalpernIter T x₀ x₀ k)‖ ≤
        (2 / (adaptivePhi T x₀ x₀ k + 1)) * ‖x₀ - xStar‖ ∧
      (2 / (adaptivePhi T x₀ x₀ k + 1)) * ‖x₀ - xStar‖ ≤
        (2 / ((k : ℝ) + 1)) * ‖x₀ - xStar‖ := by
  have hφ₀ : -1 < adaptivePhi T x₀ x₀ 0 := by
    rw [adaptivePhi_same_anchor_zero]
    norm_num
  refine ⟨norm_sub_adaptiveHalpernIter_le hT hxStar hφ₀ hk hne, ?_⟩
  have hge := adaptivePhi_same_anchor_ge_nat hT x₀ hk hne
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left zero_le_two hk_pos (by linarith)) (norm_nonneg _)

/-- Asymptotic regularity of the general adaptive Halpern iteration on any real inner product space:
if $T : H \to H$ is nonexpansive with $\mathrm{Fix}(T) \neq \varnothing$, $\varphi_0 > -1$, and
$x_k \neq T(x_k)$ for all $k \in \mathbb{N}$, then $\lim_{k \to \infty} \|x_k - T(x_k)\| = 0$. -/
theorem tendsto_norm_sub_adaptiveHalpernIter_zero {T : H → H} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0)
    (hne : ∀ k, adaptiveHalpernIter T u x₀ k ≠ T (adaptiveHalpernIter T u x₀ k)) :
    Tendsto (fun k ↦ ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖)
      atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := hFix
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k)‖ ≤
        (2 * ((k : ℝ) + (adaptivePhi T u x₀ 0 + 1))⁻¹) * ‖u - p‖ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hrate := norm_sub_adaptiveHalpernIter_le_of_forall_ne hT hp hφ₀ hne hk
    have hge := adaptivePhi_ge_add_of_forall_ne hT hφ₀ hne hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hpos : 0 < (k : ℝ) + (adaptivePhi T u x₀ 0 + 1) := by linarith
    have hdiv : 2 / (adaptivePhi T u x₀ k + 1) ≤
        2 * ((k : ℝ) + (adaptivePhi T u x₀ 0 + 1))⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left zero_le_two hpos (by linarith)
    exact hrate.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))
  have hlim_rhs : Tendsto (fun k : ℕ ↦
      (2 * ((k : ℝ) + (adaptivePhi T u x₀ 0 + 1))⁻¹) * ‖u - p‖) atTop (𝓝 0) := by
    have hat : Tendsto (fun k : ℕ ↦ (k : ℝ) + (adaptivePhi T u x₀ 0 + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (adaptivePhi T u x₀ 0 + 1) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + (adaptivePhi T u x₀ 0 + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hat
    simpa only [mul_zero, zero_mul] using (hinv.const_mul 2).mul_const ‖u - p‖
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_rhs

/-! ### Non-Vacuity Witness for Infinite Distinct-Anchor Trajectory -/

/-- Closed-form infinite-trajectory witness on any nontrivial real inner product space with strictly
distinct anchor and initial guess ($u \neq x_0$): for $T(x) = \frac{1}{2} x$, $x_0 = v \neq 0$, and
$u = \frac{3}{2} v$, the adaptive Halpern iteration satisfies $\varphi_0 = 2 > -1$,
$x_k = \left(\frac{3}{4}\right)^k v$, $x_k \neq T(x_k)$ for all $k \in \mathbb{N}$, and
$x_k \to 0 \in \mathrm{Fix}(T)$. -/
theorem exists_infinite_adaptiveHalpernIter_distinct_anchor_witness [Nontrivial H] :
    ∃ (T : H → H) (u x₀ : H),
      LipschitzWith 1 T ∧
      (0 : H) ∈ Function.fixedPoints T ∧
      u ≠ x₀ ∧
      adaptivePhi T u x₀ 0 = 2 ∧
      (∀ k : ℕ, adaptiveHalpernIter T u x₀ k ≠ T (adaptiveHalpernIter T u x₀ k)) ∧
      Tendsto (adaptiveHalpernIter T u x₀) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_norm_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
  let x₀ : H := v
  let u : H := (3 / 2 : ℝ) • v
  have hT : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [T, dist_eq_norm, NNReal.coe_one, one_mul, ← smul_sub, norm_smul]
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_nonneg (x - y)]
  have h0_fix : (0 : H) ∈ Function.fixedPoints T := by
    change (1 / 2 : ℝ) • (0 : H) = 0
    exact smul_zero _
  have hu_ne : u ≠ x₀ := fun h ↦ by
    have hsub : ((1 / 2 : ℝ)) • v = 0 := by
      calc (1 / 2 : ℝ) • v = (3 / 2 - 1 : ℝ) • v := by norm_num
        _ = u - x₀ := by dsimp [u, x₀]; rw [sub_smul, one_smul]
        _ = 0 := sub_eq_zero.mpr h
    exact hv ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hφ₀ : adaptivePhi T u x₀ 0 = 2 := by
    rw [adaptivePhi_zero]
    have hd : x₀ - T x₀ = (1 / 2 : ℝ) • v := by
      dsimp [x₀, T]
      calc v - (1 / 2 : ℝ) • v = (1 - 1 / 2 : ℝ) • v := by rw [sub_smul, one_smul]
        _ = (1 / 2 : ℝ) • v := by norm_num
    have hu : u - x₀ = (1 / 2 : ℝ) • v := by
      dsimp [u, x₀]
      calc (3 / 2 : ℝ) • v - v = (3 / 2 - 1 : ℝ) • v := by rw [sub_smul, one_smul]
        _ = (1 / 2 : ℝ) • v := by norm_num
    rw [hd, hu, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    field_simp [hv_norm_ne]
  have hclosed : ∀ k : ℕ, adaptiveHalpernIter T u x₀ k = ((3 / 4 : ℝ) ^ k) • v := by
    intro k
    induction k with
    | zero => simp [x₀]
    | succ m ih =>
      set r : ℝ := (3 / 4 : ℝ) ^ m
      have hr_pos : 0 < r := pow_pos (by norm_num) m
      have hr_le : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hhd : adaptiveHalpernIter T u x₀ m - T (adaptiveHalpernIter T u x₀ m) =
          (r / 2) • v := by
        rw [ih]; dsimp [T]
        rw [smul_smul, ← sub_smul]
        congr 1; ring
      have hhu : u - adaptiveHalpernIter T u x₀ m = (3 / 2 - r) • v := by
        rw [ih]; dsimp [u]
        rw [← sub_smul]
      have hφ_next : adaptivePhi T u x₀ (m + 1) = 6 / r - 3 := by
        rw [adaptivePhi_succ, hhd, hhu, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, norm_smul, mul_pow,
          Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
        field_simp [hr_pos.ne', hv_norm_ne]
        ring
      rw [adaptiveHalpernIter_succ, hφ_next, ih, pow_succ]
      dsimp only [u, T]
      rw [smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      change 1 / (6 / r - 3 + 1) * (3 / 2) + (6 / r - 3) / (6 / r - 3 + 1) * (1 / 2) * r =
        r * (3 / 4)
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have h6_ne : 6 - 2 * r ≠ 0 := by linarith
      have hd1 : 6 / r - 3 + 1 = (6 - 2 * r) / r := by field_simp [hr_ne]; ring
      have hd2 : 6 / r - 3 = (6 - 3 * r) / r := by field_simp [hr_ne]
      rw [hd1, hd2]
      field_simp [hr_ne, h6_ne]
      ring
  refine ⟨T, u, x₀, hT, h0_fix, hu_ne, hφ₀, fun k ↦ ?_, ?_⟩
  · intro heq
    have hr_pos : 0 < (3 / 4 : ℝ) ^ k := pow_pos (by norm_num) k
    have hd : adaptiveHalpernIter T u x₀ k - T (adaptiveHalpernIter T u x₀ k) =
        (((3 / 4 : ℝ) ^ k) / 2) • v := by
      rw [hclosed k]; dsimp [T]
      rw [smul_smul, ← sub_smul]
      congr 1; ring
    rw [sub_eq_zero.mpr heq] at hd
    exact hv ((smul_eq_zero.mp hd.symm).resolve_left (by positivity))
  · have hpow : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsmul : Tendsto (fun k : ℕ ↦ ((3 / 4 : ℝ) ^ k) • v) atTop (𝓝 0) := by
      simpa only [zero_smul] using hpow.smul_const v
    exact hsmul.congr fun k ↦ (hclosed k).symm

/-- Boundedness helper for the adaptive Halpern trajectory relative to any fixed point
$p \in \mathrm{Fix}(T)$: $\|x_k - p\| \le M$ and $\|u - T(x_k)\| \le 2 M$ for
$M = \max(\|x_0 - p\|, \|u - p\|)$. -/
private lemma adaptiveHalpernIter_bounded {T : H → H} (hT : LipschitzWith 1 T)
    {p : H} (hp : p ∈ Function.fixedPoints T) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0)
    (hne : ∀ k, adaptiveHalpernIter T u x₀ k ≠ T (adaptiveHalpernIter T u x₀ k)) :
    (∀ k, 1 ≤ k → 1 / (adaptivePhi T u x₀ k + 1) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ k, ‖adaptiveHalpernIter T u x₀ k - p‖ ≤ max ‖x₀ - p‖ ‖u - p‖) ∧
      (∀ k, ‖u - T (adaptiveHalpernIter T u x₀ k)‖ ≤ 2 * max ‖x₀ - p‖ ‖u - p‖) := by
  have hlam_ioo : ∀ k, 1 ≤ k → 1 / (adaptivePhi T u x₀ k + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro k hk
    have hpos : 0 < adaptivePhi T u x₀ k := adaptivePhi_pos hT hφ₀ hk (fun j _ ↦ hne j)
    refine ⟨div_pos one_pos (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  have hden : ∀ k, ∀ j < k, adaptivePhi T u x₀ (j + 1) + 1 ≠ 0 := fun k j _ ↦ by
    have hpos : 0 < adaptivePhi T u x₀ (j + 1) :=
      adaptivePhi_pos hT hφ₀ (Nat.le_add_left 1 j) (fun i _ ↦ hne i)
    linarith
  have hx_bd : ∀ k, ‖adaptiveHalpernIter T u x₀ k - p‖ ≤ max ‖x₀ - p‖ ‖u - p‖ := fun k ↦ by
    rw [adaptiveHalpernIter_eq_generalHalpernIter T u x₀ (hden k)]
    exact norm_generalHalpernIter_sub_fixedPoint_le hT
      (fun m hm ↦ ⟨(hlam_ioo m hm).1.le, (hlam_ioo m hm).2.le⟩) u x₀ hp k
  refine ⟨hlam_ioo, hx_bd, fun k ↦ ?_⟩
  have hTp : ‖T (adaptiveHalpernIter T u x₀ k) - p‖ ≤ max ‖x₀ - p‖ ‖u - p‖ := by
    have hlip : ‖T (adaptiveHalpernIter T u x₀ k) - p‖ ≤
        ‖adaptiveHalpernIter T u x₀ k - p‖ := by
      have h := hT.dist_le_mul (adaptiveHalpernIter T u x₀ k) p
      simpa only [hp.eq, dist_eq_norm, NNReal.coe_one, one_mul] using h
    exact hlip.trans (hx_bd k)
  calc ‖u - T (adaptiveHalpernIter T u x₀ k)‖
      = ‖(u - p) - (T (adaptiveHalpernIter T u x₀ k) - p)‖ := by congr 1; abel
    _ ≤ ‖u - p‖ + ‖T (adaptiveHalpernIter T u x₀ k) - p‖ := norm_sub_le _ _
    _ ≤ max ‖x₀ - p‖ ‖u - p‖ + max ‖x₀ - p‖ ‖u - p‖ :=
        add_le_add (le_max_right _ _) hTp
    _ = 2 * max ‖x₀ - p‖ ‖u - p‖ := by ring

end AdaptiveAlgorithmAPI

/-! ### Strong Convergence in Real Hilbert Spaces (Section 3.2, Remark 3.4(ii)) -/

section StrongConvergence

private lemma convex_fixedPoints_of_nonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} (hT : LipschitzWith 1 T) :
    Convex ℝ (Function.fixedPoints T) := by
  intro x hx y hy a b ha hb hab
  set z : H := a • x + b • y
  have hlin : a • (z - x) + b • (z - y) = 0 := by
    dsimp only [z]
    rw [smul_sub, smul_sub]
    calc a • (a • x + b • y) - a • x + (b • (a • x + b • y) - b • y)
        = (a + b) • (a • x + b • y) - (a • x + b • y) := by
          rw [add_smul]; abel
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hid : a * ‖T z - x‖ ^ 2 + b * ‖T z - y‖ ^ 2 =
      ‖T z - z‖ ^ 2 + a * ‖z - x‖ ^ 2 + b * ‖z - y‖ ^ 2 := by
    have hx_sq : ‖T z - x‖ ^ 2 =
        ‖T z - z‖ ^ 2 + 2 * ⟪T z - z, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
      have h : T z - x = (T z - z) + (z - x) := by abel
      rw [h, norm_add_sq_real]
    have hy_sq : ‖T z - y‖ ^ 2 =
        ‖T z - z‖ ^ 2 + 2 * ⟪T z - z, z - y⟫_ℝ + ‖z - y‖ ^ 2 := by
      have h : T z - y = (T z - z) + (z - y) := by abel
      rw [h, norm_add_sq_real]
    have hinner0 : a * ⟪T z - z, z - x⟫_ℝ + b * ⟪T z - z, z - y⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
        inner_zero_right]
    rw [hx_sq, hy_sq]
    calc a * (‖T z - z‖ ^ 2 + 2 * ⟪T z - z, z - x⟫_ℝ + ‖z - x‖ ^ 2) +
          b * (‖T z - z‖ ^ 2 + 2 * ⟪T z - z, z - y⟫_ℝ + ‖z - y‖ ^ 2)
        = (a + b) * ‖T z - z‖ ^ 2 +
            2 * (a * ⟪T z - z, z - x⟫_ℝ + b * ⟪T z - z, z - y⟫_ℝ) +
            a * ‖z - x‖ ^ 2 + b * ‖z - y‖ ^ 2 := by ring
      _ = ‖T z - z‖ ^ 2 + a * ‖z - x‖ ^ 2 + b * ‖z - y‖ ^ 2 := by
          rw [hab, hinner0]; ring
  have hle_x : ‖T z - x‖ ≤ ‖z - x‖ := by
    have h := hT.dist_le_mul z x
    simpa only [hx.eq, dist_eq_norm, NNReal.coe_one, one_mul] using h
  have hle_y : ‖T z - y‖ ≤ ‖z - y‖ := by
    have h := hT.dist_le_mul z y
    simpa only [hy.eq, dist_eq_norm, NNReal.coe_one, one_mul] using h
  have hle : a * ‖T z - x‖ ^ 2 + b * ‖T z - y‖ ^ 2 ≤
      a * ‖z - x‖ ^ 2 + b * ‖z - y‖ ^ 2 :=
    add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle_x 2) ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle_y 2) hb)
  have hsq0 : ‖T z - z‖ ^ 2 ≤ 0 := by linarith
  have hnorm0 : ‖T z - z‖ = 0 := by nlinarith [norm_nonneg (T z - z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma isClosed_fixedPoints {X : Type*} [TopologicalSpace X] [T2Space X]
    {T : X → X} (hT : Continuous T) : IsClosed (Function.fixedPoints T) := by
  change IsClosed {x : X | T x = id x}
  exact isClosed_eq hT continuous_id

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- When the adaptive anchoring parameters satisfy
$\sum_{k=0}^\infty \frac{1}{\varphi_{k+1} + 1} = \infty$, the general adaptive Halpern iteration on
a real Hilbert space converges strongly to the metric projection $P_{\mathrm{Fix}(T)}(u)$ of the
anchor $u$ onto $\mathrm{Fix}(T)$. -/
theorem tendsto_adaptiveHalpernIter_convexProjection_of_not_summable {T : H → H}
    (hT : LipschitzWith 1 T) (hFix : (Function.fixedPoints T).Nonempty) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0)
    (hne : ∀ k, adaptiveHalpernIter T u x₀ k ≠ T (adaptiveHalpernIter T u x₀ k))
    (hnsum : ¬ Summable (fun k ↦ 1 / (adaptivePhi T u x₀ (k + 1) + 1))) :
    Tendsto (adaptiveHalpernIter T u x₀) atTop
      (𝓝 (convexProjection (Function.fixedPoints T) u)) := by
  let C : Set H := Function.fixedPoints T
  have hC_closed : IsClosed C := isClosed_fixedPoints hT.continuous
  have hC_conv : Convex ℝ C := convex_fixedPoints_of_nonexpansive hT
  set p : H := convexProjection C u
  have hp_mem : p ∈ C := convexProjection_mem hFix hC_closed hC_conv u
  have hp_vi : ∀ y ∈ C, ⟪u - p, y - p⟫_ℝ ≤ 0 :=
    (eq_convexProjection_iff_inner_le_zero hC_closed hC_conv u hp_mem).mp rfl
  set x : ℕ → H := adaptiveHalpernIter T u x₀
  set γ : ℕ → ℝ := fun k ↦ 1 / (adaptivePhi T u x₀ (k + 1) + 1)
  obtain ⟨hlam_ioo, hx_bd, -⟩ := adaptiveHalpernIter_bounded hT hp_mem hφ₀ hne
  set M : ℝ := max ‖x₀ - p‖ ‖u - p‖
  have hγ_ioo : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ hlam_ioo (k + 1) (Nat.le_add_left 1 k)
  have hdisp := tendsto_norm_sub_adaptiveHalpernIter_zero hT hFix hφ₀ hne
  let δ : ℕ → ℝ := fun k ↦ 2 * ⟪u - p, x (k + 1) - p⟫_ℝ
  have hδ_abs : ∀ k, |δ k| ≤ 2 * (‖u - p‖ * M) := fun k ↦ by
    dsimp [δ]
    rw [abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm (u - p) (x (k + 1) - p)).trans
        (mul_le_mul_of_nonneg_left (hx_bd (k + 1)) (norm_nonneg _))) zero_le_two
  have hδ_bdd : IsBoundedUnder (· ≤ ·) atTop δ :=
    isBoundedUnder_of ⟨2 * (‖u - p‖ * M), fun k ↦ (le_abs_self _).trans (hδ_abs k)⟩
  have hδ_cobdd : IsCoboundedUnder (· ≤ ·) atTop δ :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun k ↦ neg_le_of_abs_le (hδ_abs k))
  have hrange_bd : Bornology.IsBounded (Set.range x) := isBounded_iff_forall_norm_le.mpr
    ⟨M + ‖p‖, by rintro _ ⟨k, rfl⟩; linarith [norm_le_norm_sub_add (x k) p, hx_bd k]⟩
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hrange_bd
  have hδ_limsup : Filter.limsup δ atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq : ∃ᶠ k in atTop, Filter.limsup δ atTop - ε < δ k :=
      frequently_lt_of_lt_limsup hδ_cobdd (by linarith)
    obtain ⟨σ, hσ_mono, hσ_lt⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨z, τ, hτ_mono, hz_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      hcomp (u := fun n ↦ x (σ n + 1)) fun n ↦ mem_range_self _
    have hz_fix : z ∈ C := demiclosedness_nonexpansive hT hz_weak
      (hdisp.comp ((hσ_mono.comp hτ_mono).add_const 1).tendsto_atTop)
    have hδ_sub : Tendsto (fun n ↦ δ (σ (τ n))) atTop (𝓝 (2 * ⟪u - p, z - p⟫_ℝ)) := by
      have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_weak)
        (innerSL ℝ (u - p))
      have hsub : Tendsto (fun n ↦ ⟪u - p, x (σ (τ n) + 1) - p⟫_ℝ) atTop
          (𝓝 ⟪u - p, z - p⟫_ℝ) := by
        simpa only [innerSL_apply_apply, inner_sub_right] using heval.sub_const ⟪u - p, p⟫_ℝ
      exact hsub.const_mul 2
    have hge := ge_of_tendsto hδ_sub (Eventually.of_forall fun n ↦ (hσ_lt (τ n)).le)
    linarith [hp_vi z hz_fix]
  have hrec : ∀ k, ‖x (k + 1) - p‖ ^ 2 ≤ (1 - γ k) * ‖x k - p‖ ^ 2 + γ k * δ k := fun k ↦ by
    have hk0 : 0 < γ k := (hγ_ioo k).1
    have hk1 : γ k < 1 := (hγ_ioo k).2
    have hden_ne : adaptivePhi T u x₀ (k + 1) + 1 ≠ 0 := by
      have hpos := adaptivePhi_pos hT hφ₀ (Nat.le_add_left 1 k) (fun j _ ↦ hne j)
      linarith
    have hstep : x (k + 1) = γ k • u + (1 - γ k) • T (x k) := by
      dsimp only [x, γ]
      rw [adaptiveHalpernIter_succ]
      have hc : 1 - 1 / (adaptivePhi T u x₀ (k + 1) + 1) =
          adaptivePhi T u x₀ (k + 1) / (adaptivePhi T u x₀ (k + 1) + 1) := by
        field_simp [hden_ne]; ring
      rw [hc]
    have hsplit : (1 - γ k) • (T (x k) - p) = (x (k + 1) - p) - γ k • (u - p) := by
      rw [hstep]
      module
    have hexp : ‖(1 - γ k) • (T (x k) - p)‖ ^ 2 =
        ‖x (k + 1) - p‖ ^ 2 - γ k * δ k + (γ k) ^ 2 * ‖u - p‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm (u - p) (x (k + 1) - p), norm_smul, Real.norm_of_nonneg hk0.le, mul_pow]
      dsimp only [δ]; ring
    have hTp : ‖T (x k) - p‖ ≤ ‖x k - p‖ := by
      have h := hT.dist_le_mul (x k) p
      simpa only [hp_mem.eq, dist_eq_norm, NNReal.coe_one, one_mul] using h
    have hT_sq : ‖(1 - γ k) • (T (x k) - p)‖ ^ 2 ≤ (1 - γ k) * ‖x k - p‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hk1.le), mul_pow]
      exact (mul_le_mul_of_nonneg_right (by nlinarith : (1 - γ k) ^ 2 ≤ 1 - γ k)
        (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hTp 2) (sub_nonneg.mpr hk1.le))
    have hnn : 0 ≤ (γ k) ^ 2 * ‖u - p‖ ^ 2 := by positivity
    linarith
  have hsq_zero := tendsto_zero_of_xu_not_summable (a := fun k ↦ ‖x k - p‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hγ_ioo hrec hnsum
    (Or.inl (limsup_ereal_le_zero_iff.mpr ⟨hδ_bdd, hδ_limsup⟩))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_zero

/-- **Strong convergence of the general adaptive Halpern iteration** on a real Hilbert space: if
$T : H \to H$ is nonexpansive with $\mathrm{Fix}(T) \neq \varnothing$, $\varphi_0 > -1$, and
$x_k \neq T(x_k)$ for all $k \in \mathbb{N}$, then `adaptiveHalpernIter T u x₀` converges strongly
to a fixed point of $T$. -/
theorem exists_fixedPoint_tendsto_adaptiveHalpernIter {T : H → H} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) {u x₀ : H}
    (hφ₀ : -1 < adaptivePhi T u x₀ 0)
    (hne : ∀ k, adaptiveHalpernIter T u x₀ k ≠ T (adaptiveHalpernIter T u x₀ k)) :
    ∃ z ∈ Function.fixedPoints T, Tendsto (adaptiveHalpernIter T u x₀) atTop (𝓝 z) := by
  set x : ℕ → H := adaptiveHalpernIter T u x₀
  set γ : ℕ → ℝ := fun k ↦ 1 / (adaptivePhi T u x₀ (k + 1) + 1)
  by_cases hsum : Summable γ
  · obtain ⟨p, hp⟩ := id hFix
    obtain ⟨hlam_ioo, -, huTx_bd⟩ := adaptiveHalpernIter_bounded hT hp hφ₀ hne
    set M : ℝ := max ‖x₀ - p‖ ‖u - p‖
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
    have hdisp_le : ∀ k, ‖x k - T (x k)‖ ≤ 4 * M * γ k := fun k ↦ by
      have hφ_pos : 0 < adaptivePhi T u x₀ (k + 1) :=
        adaptivePhi_pos hT hφ₀ (Nat.le_add_left 1 k) (fun j _ ↦ hne j)
      have hden_pos : 0 < adaptivePhi T u x₀ (k + 1) + 1 := by linarith
      have hxk_pos : 0 < ‖x k - T (x k)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))
      have hxk_sq_ne : ‖x k - T (x k)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hxk_pos.ne'
      have hid : (adaptivePhi T u x₀ (k + 1) + 1) * ‖x k - T (x k)‖ ^ 2 =
          2 * ⟪x k - T (x k), u - T (x k)⟫_ℝ := by
        have hsplit : u - T (x k) = (u - x k) + (x k - T (x k)) := by abel
        rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq, adaptivePhi_succ]
        change (2 * ⟪x k - T (x k), u - x k⟫_ℝ / ‖x k - T (x k)‖ ^ 2 + 1 + 1) *
            ‖x k - T (x k)‖ ^ 2 =
          2 * (⟪x k - T (x k), u - x k⟫_ℝ + ‖x k - T (x k)‖ ^ 2)
        field_simp [hxk_sq_ne]
        ring
      have hcs : 2 * ⟪x k - T (x k), u - T (x k)⟫_ℝ ≤ 4 * M * ‖x k - T (x k)‖ := by
        have h1 := real_inner_le_norm (x k - T (x k)) (u - T (x k))
        have h2 := mul_le_mul_of_nonneg_left (huTx_bd k) hxk_pos.le
        linarith
      have hprod_le : (adaptivePhi T u x₀ (k + 1) + 1) * ‖x k - T (x k)‖ ^ 2 ≤
          4 * M * ‖x k - T (x k)‖ := by linarith
      have hcancel : (adaptivePhi T u x₀ (k + 1) + 1) * ‖x k - T (x k)‖ ≤ 4 * M := by
        nlinarith
      dsimp only [γ]
      rw [mul_one_div, le_div_iff₀ hden_pos, mul_comm]
      exact hcancel
    have hstep_dist : ∀ k, dist (x k) (x (k + 1)) ≤ 6 * M * γ k := fun k ↦ by
      have hk0 : 0 < γ k := (hlam_ioo (k + 1) (Nat.le_add_left 1 k)).1
      have hden_ne : adaptivePhi T u x₀ (k + 1) + 1 ≠ 0 := by
        have hpos := adaptivePhi_pos hT hφ₀ (Nat.le_add_left 1 k) (fun j _ ↦ hne j)
        linarith
      have hdiff : x (k + 1) - x k = γ k • (u - T (x k)) - (x k - T (x k)) := by
        dsimp only [x, γ]
        rw [adaptiveHalpernIter_succ]
        have hc : adaptivePhi T u x₀ (k + 1) / (adaptivePhi T u x₀ (k + 1) + 1) =
            1 - 1 / (adaptivePhi T u x₀ (k + 1) + 1) := by
          field_simp [hden_ne]; ring
        rw [hc]
        module
      rw [dist_comm, dist_eq_norm, hdiff]
      calc ‖γ k • (u - T (x k)) - (x k - T (x k))‖
          ≤ ‖γ k • (u - T (x k))‖ + ‖x k - T (x k)‖ := norm_sub_le _ _
        _ = γ k * ‖u - T (x k)‖ + ‖x k - T (x k)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hk0.le]
        _ ≤ γ k * (2 * M) + 4 * M * γ k :=
            add_le_add (mul_le_mul_of_nonneg_left (huTx_bd k) hk0.le) (hdisp_le k)
        _ = 6 * M * γ k := by ring
    have hsum_dist : Summable (fun k ↦ dist (x k) (x (k + 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hstep_dist (hsum.mul_left (6 * M))
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
    refine ⟨z, ?_, hz⟩
    have hTx : Tendsto (fun k ↦ T (x k)) atTop (𝓝 (T z)) :=
      (hT.continuous.tendsto z).comp hz
    have hsub1 : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 (z - T z)) := hz.sub hTx
    have hsub2 : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_norm_sub_adaptiveHalpernIter_zero hT hFix hφ₀ hne)
    exact (sub_eq_zero.mp (tendsto_nhds_unique hsub1 hsub2)).symm
  · refine ⟨convexProjection (Function.fixedPoints T) u, ?_,
      tendsto_adaptiveHalpernIter_convexProjection_of_not_summable hT hFix hφ₀ hne hsum⟩
    exact convexProjection_mem hFix (isClosed_fixedPoints hT.continuous)
      (convex_fixedPoints_of_nonexpansive hT) u

end StrongConvergence

end Papers.arxiv_2606_05630

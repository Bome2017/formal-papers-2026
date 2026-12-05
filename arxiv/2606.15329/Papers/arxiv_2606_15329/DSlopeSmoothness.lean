module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, "The Lagrange Inversion
   Theorem with Limited Smoothness", arXiv:2606.15329, https://arxiv.org/abs/2606.15329.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.DSlope.Integral
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Smoothness of Divided Differences and Vanishing Taylor Jets

This module provides the one-dimensional smooth calculus building blocks needed for Lagrange
inversion of finitely differentiable real functions:

1. **Divided-difference regularity (`Papers.arxiv_2606_15329.ContDiffOn.dslope_of_convex`,
   `Papers.arxiv_2606_15329.ContDiffAt.dslope`)**: when $f \colon \mathbb{R} \to E$ is $C^{N+1}$
   on a convex open set $U \subseteq \mathbb{R}$ containing $a$, the integral identity
   $\mathrm{dslope}\, f\, a\, x = \int_0^1 f'(a + t(x - a))\, dt$ expresses
   $\mathrm{dslope}\, f\, a$ as a compact-parameter integral of a $C^N$ integrand, yielding $C^N$
   regularity of $\mathrm{dslope}\, f\, a$ on $U$ and hence at $a$.
2. **Taylor jet vanishing (`Papers.arxiv_2606_15329.Real.iteratedDeriv_eq_zero_of_isLittleO_pow`)**:
   any $C^m$ real function at $0$ satisfying $h(x) = o(x^m)$ as $x \to 0$ has $h^{(k)}(0) = 0$
   for all $0 \le k \le m$.
3. **Divided-difference reciprocal identity (`Papers.arxiv_2606_15329.Real.dslope_inv_eq_ite`)**:
   unconditional algebraic identification of $(\mathrm{dslope}\, f\, a\, x)^{-1}$ with the
   Lagrange integrand quotient.

## Main declarations

- `Papers.arxiv_2606_15329.Real.dslope_inv_eq_ite`
- `Papers.arxiv_2606_15329.ContDiffOn.dslope_of_convex`
- `Papers.arxiv_2606_15329.ContDiffAt.dslope`
- `Papers.arxiv_2606_15329.Real.iteratedDeriv_eq_zero_of_isLittleO_pow`

## Source correspondence

Supports the proof of limited-smoothness real Lagrange inversion in
`laginv2.tex` (`arXiv:2606.15329`), lines 75–78 (`C^N` regularity
of divided differences `x ↦ f x / x` and `φ`) and lines 100–102 (vanishing of derivatives up to
order `N - 1` from an `O(|x|^N)` remainder).
-/

public section

open Filter MeasureTheory Set
open scoped Asymptotics ContDiff Nat Topology unitInterval

namespace Papers.arxiv_2606_15329

section DSlopeRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `f : ℝ → E` is `C^(N + 1)` on an open convex set `U` containing `a`, then `dslope f a` is
`C^N` on `U`. -/
theorem ContDiffOn.dslope_of_convex {f : ℝ → E} {N : ℕ} {U : Set ℝ} {a : ℝ}
    (hU : IsOpen U) (hc : Convex ℝ U) (ha : a ∈ U) (hf : ContDiffOn ℝ (N + 1) f U) :
    ContDiffOn ℝ N (_root_.dslope f a) U := by
  have hN : (N : WithTop ℕ∞) + 1 ≤ ((N + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
  have hderiv : ContDiffOn ℝ (N : ℕ∞) (deriv f) U := by
    simpa using hf.deriv_of_isOpen hU hN
  let S : ℝ × ℝ → ℝ := fun p ↦ a + p.2 * (p.1 - a)
  let W : Set (ℝ × ℝ) := S ⁻¹' U
  have hS_cont : ContDiff ℝ ∞ S := by fun_prop
  have hS_cd : ContDiffOn ℝ (N : ℕ∞) S W :=
    hS_cont.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hW : IsOpen W := hU.preimage hS_cont.continuous
  have hF : ContDiffOn ℝ (N : ℕ∞) (fun p : ℝ × ℝ ↦ deriv f (S p)) W :=
    hderiv.comp hS_cd fun _ hp ↦ hp
  have hint :
      ContDiffOn ℝ (N : ℕ∞)
        (fun x : ℝ ↦ ∫ t : I, (1 : ℝ) • deriv f (S (x, (t : ℝ))) ∂volume) U := by
    refine TauCeti.contDiffOn_integral_smul_of_contDiffOn
      (integrable_const (1 : ℝ)) continuous_subtype_val hW hF fun x hx t ↦ ?_
    have hseg : S (x, (t : ℝ)) ∈ segment ℝ a x := by
      rw [segment_eq_image' ℝ a x]
      exact ⟨t.1, t.2, rfl⟩
    exact hc.segment_subset ha hx hseg
  refine (hint.congr fun x hx ↦ ?_).of_le le_rfl
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_cast; omega)
  rw [TauCeti.dslope_eq_integral_deriv hU hf1 (hc.segment_subset ha hx),
    TauCeti.intervalIntegral_eq_integral_unitInterval]
  simp [S]

/-- If `f : ℝ → E` is `C^(N + 1)` at `a`, then `dslope f a` is `C^N` at `a`. -/
theorem ContDiffAt.dslope {f : ℝ → E} {N : ℕ} {a : ℝ} (hf : ContDiffAt ℝ (N + 1) f a) :
    ContDiffAt ℝ N (_root_.dslope f a) a := by
  have hev : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ (N + 1) f x := hf.eventually (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hf_ball : ContDiffOn ℝ (N + 1) f (Metric.ball a r) :=
    Metric.isOpen_ball.contDiffOn_iff.mpr fun x hx ↦ hball hx
  have hd : ContDiffOn ℝ N (_root_.dslope f a) (Metric.ball a r) :=
    ContDiffOn.dslope_of_convex Metric.isOpen_ball (convex_ball a r)
      (Metric.mem_ball_self hr) hf_ball
  exact hd.contDiffAt (Metric.ball_mem_nhds a hr)

end DSlopeRegularity

namespace Real

/-- Rewrites the real Lagrange inversion quotient
`if x = a then (deriv f a)⁻¹ else (x - a) / (f x - b)` as the reciprocal of `dslope f a x` when
`f a = b`. -/
theorem dslope_inv_eq_ite {f : ℝ → ℝ} {a b : ℝ} (hfab : f a = b) (x : ℝ) :
    (dslope f a x)⁻¹ = if x = a then (deriv f a)⁻¹ else (x - a) / (f x - b) := by
  rcases eq_or_ne x a with rfl | hx
  · simp [dslope_same]
  · simp [hx, dslope_of_ne f hx, slope_def_field, hfab, div_eq_mul_inv]

/-- If `h : ℝ → ℝ` is `C^m` at `0` and satisfies `h x = o(x ^ m)` as `x → 0`, then
`iteratedDeriv k h 0 = 0` for every `k ≤ m`. -/
theorem iteratedDeriv_eq_zero_of_isLittleO_pow {h : ℝ → ℝ} {m : ℕ}
    (hm : ContDiffAt ℝ m h 0) (ho : h =o[𝓝 (0 : ℝ)] fun x : ℝ ↦ x ^ m) :
    ∀ k ≤ m, iteratedDeriv k h 0 = 0 := by
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ m h x := hm.eventually (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hball_cd : ContDiffOn ℝ m h (Metric.ball 0 r) :=
    Metric.isOpen_ball.contDiffOn_iff.mpr fun x hx ↦ hball hx
  have hk_step : ∀ k : ℕ, k ≤ m → (∀ j < k, iteratedDeriv j h 0 = 0) →
      iteratedDeriv k h 0 = 0 := by
    intro k hk hlt
    have hk_cd : ContDiffOn ℝ k h (Metric.ball 0 r) :=
      hball_cd.of_le (by exact_mod_cast hk)
    have hrem : (fun x ↦ h x - taylorWithinEval h k (Metric.ball 0 r) 0 x) =o[𝓝 (0 : ℝ)]
        fun x ↦ x ^ k := by
      have htay := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr) hk_cd
      rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds (0 : ℝ) hr)] at htay
      simpa only [sub_zero] using htay
    have hm_big : (fun x : ℝ ↦ x ^ m) =O[𝓝 (0 : ℝ)] fun x : ℝ ↦ x ^ k := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
      calc |x| ^ m = |x| ^ (k + (m - k)) := by rw [Nat.add_sub_of_le hk]
        _ = |x| ^ k * |x| ^ (m - k) := pow_add _ _ _
        _ ≤ |x| ^ k * 1 := by
          gcongr
          exact pow_le_one₀ (abs_nonneg x) hx
        _ = |x| ^ k := mul_one _
    have h_tay_o : (fun x ↦ taylorWithinEval h k (Metric.ball 0 r) 0 x) =o[𝓝 (0 : ℝ)]
        fun x ↦ x ^ k := by
      simpa using (ho.trans_isBigO hm_big).sub hrem
    have h_tay_eq : ∀ x : ℝ, taylorWithinEval h k (Metric.ball 0 r) 0 x =
        ((k ! : ℝ)⁻¹ * iteratedDeriv k h 0) * x ^ k := by
      intro x
      rw [taylor_within_apply, Finset.sum_range_succ]
      have hzero : ∑ j ∈ Finset.range k, ((j ! : ℝ)⁻¹ * (x - 0) ^ j) •
          iteratedDerivWithin j h (Metric.ball 0 r) 0 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < k := Finset.mem_range.mp hj
        rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr),
          hlt j hj_lt, smul_zero]
      rw [hzero, zero_add, sub_zero,
        iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr), smul_eq_mul]
      ring
    set c : ℝ := (k ! : ℝ)⁻¹ * iteratedDeriv k h 0
    have h_c_o : (fun x : ℝ ↦ c * x ^ k) =o[𝓝 (0 : ℝ)] fun x ↦ x ^ k :=
      h_tay_o.congr' (Eventually.of_forall fun x ↦ h_tay_eq x) EventuallyEq.rfl
    have hc0 : c = 0 := by
      by_contra hne
      have hpos : 0 < |c| / 2 := half_pos (abs_pos.mpr hne)
      obtain ⟨δ, hδ, hδ_le⟩ := Metric.mem_nhds_iff.mp (h_c_o.def hpos)
      have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have hineq := hδ_le hmem
      simp only [Real.norm_eq_abs, abs_mul, abs_pow] at hineq
      have hpow : 0 < |δ / 2| ^ k := pow_pos (abs_pos.mpr (half_pos hδ).ne') k
      have hle : |c| ≤ |c| / 2 := le_of_mul_le_mul_right hineq hpow
      linarith [abs_pos.mpr hne]
    exact (mul_eq_zero.mp hc0).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    exact hk_step k hk fun j hj ↦ ih j hj (hj.le.trans hk)

end Real

end Papers.arxiv_2606_15329

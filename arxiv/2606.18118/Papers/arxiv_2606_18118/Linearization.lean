module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolae Suciu, "Programming with Chebfun.
   Case study: Richards equation", arXiv:2606.18118, https://arxiv.org/abs/2606.18118. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scalar and Function-Space Linearization Schemes

This module formalizes the scalar and Banach-space linearization schemes studied in Section 2 of
Nicolae Suciu, *"Programming with Chebfun. Case study: Richards equation"* (`arXiv:2606.18118`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_18118.scalarNewtonMap`, `Papers.arxiv_2606_18118.scalarNewtonIter`:
  scalar Newton map $F(x) = x - f(x) / f'(x)$, first-order linearization characterization, and
  root-to-fixed-point equivalence.
* `Papers.arxiv_2606_18118.tendsto_sub_fixedPoint_div_pow`,
  `Papers.arxiv_2606_18118.local_linear_convergence_of_abs_deriv_lt_one`,
  `Papers.arxiv_2606_18118.local_high_order_convergence_of_iteratedDeriv_eq_zero`,
  `Papers.arxiv_2606_18118.tendsto_cOrder_ratio_of_iteratedDeriv_eq_zero`:
  local linear ($p = 1$) and higher-order ($p \ge 2$) fixed-point convergence and exact asymptotic
  $C$-order constant $|F^{(p)}(x^*)| / p!$.
* `Papers.arxiv_2606_18118.scalarExplicitLMap`, `Papers.arxiv_2606_18118.scalarExplicitLIter`,
  `Papers.arxiv_2606_18118.scalarExplicitLIter_global_convergence`,
  `Papers.arxiv_2606_18118.scalarExplicitLIter_converges_on_closedBall`:
  scalar explicit $L$-scheme $F_L(x) = x - \mathrm{sign}(f'(x)) f(x) / L$ and its global and
  compact-ball linear convergence under two-sided non-vanishing derivative bounds.
* `Papers.arxiv_2606_18118.cubicPoly`, `Papers.arxiv_2606_18118.cubicBenchmark`:
  cubic benchmark $f(x) = x + x^2 + 10 x^3$, global and quadratic $C$-order convergence
  ($F'(0) = 0$, $F''(0) = 2$, $Q_2 = 1$) of Newton's method, and linear convergence of the
  explicit $L$-scheme with $L = 5$ on $[-1/2, 1/2]$ (including $x_0 = 0.5$).
* `Papers.arxiv_2606_18118.chebCubicOp`, `Papers.arxiv_2606_18118.chebExplicitLStep`,
  `Papers.arxiv_2606_18118.chebImplicitLStep`, `Papers.arxiv_2606_18118.chebNewtonStep`,
  `Papers.arxiv_2606_18118.chebInitialSin`:
  supremum-norm Banach-algebra operators on $C([a, b], \mathbb{R})$ for
  $\Phi(u) = u + u^2 + 10 u^3$, exact Fréchet derivative, global linear convergence of the
  implicit $L$-scheme for every $L > 0$, contraction of the explicit $L$-scheme for $L = 200$ on
  $\|u_0\| \le 5$ (and divergence for $L = 5$ on $u_0(x) = 5 \sin(\pi x / 2)$), global quadratic
  convergence of Newton–Fréchet, and exact reduction on constant functions to the scalar schemes.

## Source correspondence

* Section 2 (`sec:lin`, lines 166–171, `eq:Nscheme`): `scalarNewtonMap`, `scalarNewtonIter`,
  `scalarNewtonMap_linearized_eq_zero`, `scalarNewtonMap_fixedPoint_iff_root`,
  `scalarNewtonMap_shiftedCubic_fixedPoint_ne_eval`, `scalarNewtonMap_sub_one_fixedPoint_ne_eval`.
* Section 2 (`sec:lin`, lines 171–182, `eq:p1`, `eq:pgt1`):
  `local_linear_convergence_of_abs_deriv_lt_one`,
  `local_high_order_convergence_of_iteratedDeriv_eq_zero`,
  `tendsto_cOrder_ratio_of_iteratedDeriv_eq_zero`.
* Section 2 (`sec:lin`, lines 184–189, `eq:Lscheme`): `scalarExplicitLMap`, `scalarExplicitLIter`,
  `negLinearCounterexample_diverges`, `criticalPointCounterexample_spurious_fixedPoint`,
  `scalarExplicitLIter_global_convergence`, `scalarExplicitLIter_converges_on_closedBall`.
* Section 2 (`sec:lin`, lines 194–200, `eq:fx`): `cubicPoly`, `cubicBenchmark`,
  `deriv_scalarNewtonMap_cubicBenchmark_zero`,
  `iteratedDeriv_two_scalarNewtonMap_cubicBenchmark_zero`,
  `scalarNewtonIter_cubicBenchmark_cOrder_two`,
  `scalarExplicitLIter_cubicBenchmark_five_converges`.
* Section 2 (`sec:lin`, lines 213–267, `eq:fx_cheb`, `code:iter`): `chebCubicOp`,
  `hasFDerivAt_chebCubicOp`, `chebExplicitLIter_converges_of_norm_le_five`,
  `chebExplicitLIter_five_initialSin_diverges`, `chebImplicitLIter_global_convergence`,
  `chebNewtonIter_global_quadratic_convergence`, `chebExplicitLIter_const`,
  `chebImplicitLIter_const`, `chebNewtonIter_const`.

## Formalization Notes

* In `arXiv:2606.18118`, Section 2, lines 184–189 (`eq:Lscheme`), for $f \in C^1(\mathbb{R})$
  with a unique root $x^*$, choosing $L > \sup_{x \in \mathbb{R}} f'(x)$ alone does not ensure
  $|1 - \mathrm{sign}(f'(x)) f'(x) / L| < 1$ or global convergence of $F_L$:
  (1) for $f(x) = -3x$ and $L = 1 > -3 = \sup f'$, $|F_1'(0)| = 2 > 1$ and $x_k = (-2)^k$ diverges
  (`negLinearCounterexample_diverges`); and
  (2) for $f(x) = \arctan((x - 1)^3) + \arctan(1) \in C^\infty(\mathbb{R})$ with unique root
  $x^* = 0$ and $0 \le f'(x) \le 3 < 4 = L$, both $L > \sup f'$ and $L > \sup |f'|$ hold, yet
  $f'(1) = 0$ creates a spurious fixed point $F_4(1) = 1$
  (`criticalPointCounterexample_spurious_fixedPoint`). Global contraction and linear convergence
  hold under $0 < m \le |f'(x)| \le M < 2L$ (`scalarExplicitLIter_global_convergence`).
  (Additionally, line 171 prints the typographical slip $x^* = f(x^*)$ for $x^* = F(x^*)$; see
  `scalarNewtonMap_fixedPoint_iff_root` and `scalarNewtonMap_shiftedCubic_fixedPoint_ne_eval`.)
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_18118

/-! ### Scalar Newton Scheme and Fixed-Point Characterization -/

/-- The scalar Newton fixed-point map $F(x) = x - f(x) / f'(x)$. -/
noncomputable def scalarNewtonMap (f : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / deriv f x

theorem scalarNewtonMap_def (f : ℝ → ℝ) : scalarNewtonMap f = fun x ↦ x - f x / deriv f x := by rfl

@[simp, grind =]
theorem scalarNewtonMap_apply (f : ℝ → ℝ) (x : ℝ) :
    scalarNewtonMap f x = x - f x / deriv f x := by rfl

/-- The $k$-th scalar Newton iterate starting from initial guess $x_0$. -/
noncomputable def scalarNewtonIter (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) : ℝ := (scalarNewtonMap f)^[k] x₀

theorem scalarNewtonIter_def (f : ℝ → ℝ) (x₀ : ℝ) :
    scalarNewtonIter f x₀ = fun k ↦ (scalarNewtonMap f)^[k] x₀ := by rfl

@[simp, grind =]
theorem scalarNewtonIter_zero (f : ℝ → ℝ) (x₀ : ℝ) : scalarNewtonIter f x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem scalarNewtonIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    scalarNewtonIter f x₀ (k + 1) = scalarNewtonMap f (scalarNewtonIter f x₀ k) := by
  rw [scalarNewtonIter, Function.iterate_succ_apply', scalarNewtonIter]

/-- When $f'(x) \neq 0$, $y = F(x)$ is the unique root of $f(x) + f'(x)(y - x) = 0$. -/
theorem scalarNewtonMap_linearized_eq_zero {f : ℝ → ℝ} {x y : ℝ} (hdf : deriv f x ≠ 0) :
    y = scalarNewtonMap f x ↔ f x + deriv f x * (y - x) = 0 := by
  rw [scalarNewtonMap_apply]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    have hmul : deriv f x * (x - f x / deriv f x - x) = -f x := by field_simp [hdf]; ring
    linarith
  · have hdiv : y - x = -f x / deriv f x := (eq_div_iff hdf).mpr (by linarith)
    linarith [neg_div (deriv f x) (f x)]

/-- When $f'(x^*) \neq 0$, $x^*$ is a fixed point of `scalarNewtonMap f` iff $f(x^*) = 0$. -/
theorem scalarNewtonMap_fixedPoint_iff_root {f : ℝ → ℝ} {xStar : ℝ} (hdf : deriv f xStar ≠ 0) :
    scalarNewtonMap f xStar = xStar ↔ f xStar = 0 := by
  simp [scalarNewtonMap_apply, sub_eq_self, div_eq_zero_iff, hdf]

/-- Shifted cubic $g(x) = (x - 1) + (x - 1)^2 + 10(x - 1)^3$ with nonzero root $x^* = 1$. -/
def shiftedCubicCounterexample (x : ℝ) : ℝ := (x - 1) + (x - 1) ^ 2 + 10 * (x - 1) ^ 3

theorem shiftedCubicCounterexample_def :
    shiftedCubicCounterexample = fun x ↦ (x - 1) + (x - 1) ^ 2 + 10 * (x - 1) ^ 3 := by rfl

@[simp, grind =]
theorem shiftedCubicCounterexample_apply (x : ℝ) :
    shiftedCubicCounterexample x = (x - 1) + (x - 1) ^ 2 + 10 * (x - 1) ^ 3 := by rfl

/-- Nonlinear counterexample to $x^* = f(x^*)$: $x^* = 1$ is the unique root of
`shiftedCubicCounterexample` with $g'(1) = 1 \neq 0$ and $F(1) = 1$, yet $1 \neq g(1)$. -/
theorem scalarNewtonMap_shiftedCubic_fixedPoint_ne_eval :
    ContDiff ℝ ⊤ shiftedCubicCounterexample ∧
      (∃! x : ℝ, shiftedCubicCounterexample x = 0) ∧
      deriv shiftedCubicCounterexample 1 = 1 ∧
      shiftedCubicCounterexample 1 = 0 ∧
      scalarNewtonMap shiftedCubicCounterexample 1 = 1 ∧
      (1 : ℝ) ≠ shiftedCubicCounterexample 1 := by
  have hcd : ContDiff ℝ ⊤ shiftedCubicCounterexample := by
    unfold shiftedCubicCounterexample; fun_prop
  have hd : HasDerivAt shiftedCubicCounterexample 1 1 := by
    unfold shiftedCubicCounterexample
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 1 := (hasDerivAt_id' 1).sub_const 1
    exact (((h1.fun_add (HasDerivAt.fun_pow h1 2)).fun_add
      ((HasDerivAt.fun_pow h1 3).const_mul 10))).congr_deriv (by norm_num)
  refine ⟨hcd, ⟨1, by simp, fun x hx ↦ ?_⟩, hd.deriv, by simp, ?_, by simp⟩
  · simp only [shiftedCubicCounterexample_apply] at hx
    rcases mul_eq_zero.mp (by linarith : (x - 1) * (1 + (x - 1) + 10 * (x - 1) ^ 2) = 0) with h | h
    · linarith
    · exfalso; nlinarith [sq_nonneg (x - 1 + 1 / 20)]
  · simp [scalarNewtonMap_apply, hd.deriv]

/-- Affine counterexample $f(x) = x - 1$ at $x^* = 1$ for $F(x^*) = x^*$ with $x^* \neq f(x^*)$. -/
theorem scalarNewtonMap_sub_one_fixedPoint_ne_eval :
    deriv (fun x : ℝ ↦ x - 1) 1 ≠ 0 ∧
      (fun x : ℝ ↦ x - 1) 1 = 0 ∧
      scalarNewtonMap (fun x : ℝ ↦ x - 1) 1 = 1 ∧
      (1 : ℝ) ≠ (fun x : ℝ ↦ x - 1) 1 := by
  have hd : deriv (fun x : ℝ ↦ x - 1) 1 = 1 := ((hasDerivAt_id' (1 : ℝ)).sub_const 1).deriv
  exact ⟨by simp [hd], by ring, by simp [scalarNewtonMap_apply, hd], by norm_num⟩

/-! ### Local Fixed-Point Convergence of Order $p = 1$ and $p > 1$ -/

private theorem tendsto_of_dist_step_bound {X : Type*} [PseudoMetricSpace X] {u : ℕ → X}
    {xStar : X} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k : ℕ, dist (u (k + 1)) xStar ≤ q * dist (u k) xStar) :
    Tendsto u atTop (𝓝 xStar) := by
  have hpow : ∀ k : ℕ, dist (u k) xStar ≤ q ^ k * dist (u 0) xStar := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]; exact (hstep k).trans (mul_le_mul_of_nonneg_left ih hq0)
  have htend0 : Tendsto (fun k : ℕ ↦ q ^ k * dist (u 0) xStar) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (dist (u 0) xStar)
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun k ↦ dist_nonneg) hpow htend0)

/-- Peano–Taylor asymptotic limit at a fixed point $F(x^*) = x^*$ with vanishing derivatives of
orders $1, \ldots, p - 1$: $(F(x) - x^*) / (x - x^*)^p \to F^{(p)}(x^*) / p!$ as $x \to x^*$. -/
theorem tendsto_sub_fixedPoint_div_pow {F : ℝ → ℝ} {xStar : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hF : ContDiffAt ℝ p F xStar) (hFix : F xStar = xStar)
    (hZero : ∀ j ∈ Finset.Icc 1 (p - 1), iteratedDeriv j F xStar = 0) :
    Tendsto (fun x ↦ (F x - xStar) / (x - xStar) ^ p) (𝓝[≠] xStar)
      (𝓝 (iteratedDeriv p F xStar / (p.factorial : ℝ))) := by
  obtain ⟨u, hu_nhds, hFu⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr_pos
  have hr₀_lt : r₀ < r := half_lt_self hr_pos
  let s : Set ℝ := Icc (xStar - r₀) (xStar + r₀)
  have hs_sub : s ⊆ u := fun y hy ↦ hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hs_nhds : s ∈ 𝓝 xStar := Icc_mem_nhds (by linarith) (by linarith)
  have hx_mem : xStar ∈ s := ⟨by linarith, by linarith⟩
  have hu_diff : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hderiv_eq : ∀ k ≤ p, iteratedDerivWithin k F s xStar = iteratedDeriv k F xStar := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu_diff (hF.of_le (by exact_mod_cast hk)) hx_mem]
  have htaylor_eval : ∀ x : ℝ, taylorWithinEval F p s xStar x =
      xStar + iteratedDeriv p F xStar / (p.factorial : ℝ) * (x - xStar) ^ p := by
    intro x
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hsum_low : ∑ k ∈ Finset.range p,
        ((k.factorial : ℝ)⁻¹ * (x - xStar) ^ k) • iteratedDerivWithin k F s xStar = xStar := by
      rw [← Nat.sub_add_cancel hp, Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range (p - 1),
          (((k + 1).factorial : ℝ)⁻¹ * (x - xStar) ^ (k + 1)) •
            iteratedDerivWithin (k + 1) F s xStar = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_range] at hk
          rw [hderiv_eq (k + 1) (by omega), hZero (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            smul_zero]
      rw [hrest, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul,
        iteratedDerivWithin_zero, hFix]
    rw [hsum_low, hderiv_eq p le_rfl, smul_eq_mul]; ring
  have htend : Tendsto (fun x ↦ (F x - taylorWithinEval F p s xStar x) / (x - xStar) ^ p)
      (𝓝 xStar) (𝓝 0) := by
    have h1 := Real.taylor_tendsto (s := s) (convex_Icc (xStar - r₀) (xStar + r₀))
      hx_mem (hFu.mono hs_sub)
    rwa [nhdsWithin_eq_nhds.mpr hs_nhds] at h1
  have htend_ne : Tendsto
      (fun x ↦ (F x - taylorWithinEval F p s xStar x) / (x - xStar) ^ p +
        iteratedDeriv p F xStar / (p.factorial : ℝ))
      (𝓝[≠] xStar) (𝓝 (0 + iteratedDeriv p F xStar / (p.factorial : ℝ))) :=
    (htend.mono_left nhdsWithin_le_nhds).add_const _
  rw [zero_add] at htend_ne
  refine htend_ne.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : (x - xStar) ^ p ≠ 0 := pow_ne_zero p (sub_ne_zero.mpr hx)
  rw [htaylor_eval x]; field_simp [hne]; ring

/-- Local linear ($p = 1$) fixed-point convergence when $F(x^*) = x^*$ and $|F'(x^*)| < C < 1$. -/
theorem local_linear_convergence_of_abs_deriv_lt_one {F : ℝ → ℝ} {xStar C : ℝ}
    (hF : ContDiffAt ℝ 1 F xStar) (hFix : F xStar = xStar)
    (hC_gt : |deriv F xStar| < C) (hC_lt : C < 1) :
    ∃ δ > 0, MapsTo F (Metric.closedBall xStar δ) (Metric.closedBall xStar δ) ∧
      (∀ x ∈ Metric.closedBall xStar δ, |F x - xStar| ≤ C * |x - xStar|) ∧
      ∀ x₀ ∈ Metric.closedBall xStar δ,
        (∀ k : ℕ, |(F^[k + 1] x₀) - xStar| ≤ C * |(F^[k] x₀) - xStar|) ∧
        Tendsto (fun k ↦ F^[k] x₀) atTop (𝓝 xStar) := by
  have hC_pos : 0 < C := lt_of_le_of_lt (abs_nonneg _) hC_gt
  have hlim : Tendsto (fun x ↦ |F x - xStar| / |x - xStar|) (𝓝[≠] xStar) (𝓝 |deriv F xStar|) := by
    have h1 := (tendsto_sub_fixedPoint_div_pow le_rfl (by exact_mod_cast hF) hFix (by simp)).abs
    simpa [pow_one, iteratedDeriv_one, Nat.factorial_one, abs_div] using h1
  have hev_ne := hlim.eventually (gt_mem_nhds hC_gt)
  rw [eventually_nhdsWithin_iff] at hev_ne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_ne
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  have hδ_lt : δ < r := half_lt_self hr_pos
  have hstep : ∀ x ∈ Metric.closedBall xStar δ, |F x - xStar| ≤ C * |x - xStar| := by
    intro x hx
    rcases eq_or_ne x xStar with rfl | hne
    · simp [hFix]
    · have hx_ball : x ∈ Metric.ball xStar r := by
        rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith
      exact le_of_lt ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp (hr_ball x hx_ball hne))
  have hmaps : MapsTo F (Metric.closedBall xStar δ) (Metric.closedBall xStar δ) := by
    intro x hx
    have h1 := hstep x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
    nlinarith [abs_nonneg (x - xStar)]
  have horb : ∀ x₀ ∈ Metric.closedBall xStar δ, ∀ k : ℕ,
      |(F^[k + 1] x₀) - xStar| ≤ C * |(F^[k] x₀) - xStar| := fun x₀ hx₀ k ↦ by
    rw [Function.iterate_succ_apply']; exact hstep (F^[k] x₀) (hmaps.iterate k hx₀)
  refine ⟨δ, hδ, hmaps, hstep, fun x₀ hx₀ ↦ ⟨horb x₀ hx₀,
    tendsto_of_dist_step_bound hC_pos.le hC_lt fun k ↦ by simpa [Real.dist_eq] using horb x₀ hx₀ k⟩⟩

/-- Existential local linear convergence form when $|F'(x^*)| < 1$. -/
theorem exists_contraction_of_abs_deriv_lt_one {F : ℝ → ℝ} {xStar : ℝ}
    (hF : ContDiffAt ℝ 1 F xStar) (hFix : F xStar = xStar) (hlt_one : |deriv F xStar| < 1) :
    ∃ C < 1, 0 < C ∧ ∃ δ > 0,
      MapsTo F (Metric.closedBall xStar δ) (Metric.closedBall xStar δ) ∧
      ∀ x₀ ∈ Metric.closedBall xStar δ,
        (∀ k : ℕ, |(F^[k + 1] x₀) - xStar| ≤ C * |(F^[k] x₀) - xStar|) ∧
        Tendsto (fun k ↦ F^[k] x₀) atTop (𝓝 xStar) := by
  let C : ℝ := (|deriv F xStar| + 1) / 2
  have hC_gt : |deriv F xStar| < C := by dsimp [C]; linarith
  have hC_lt : C < 1 := by dsimp [C]; linarith
  obtain ⟨δ, hδ, hmaps, _, horb⟩ := local_linear_convergence_of_abs_deriv_lt_one hF hFix hC_gt hC_lt
  exact ⟨C, hC_lt, lt_of_le_of_lt (abs_nonneg _) hC_gt, δ, hδ, hmaps, horb⟩

/-- Local higher-order ($p \ge 2$) fixed-point convergence when $F(x^*) = x^*$ and
$F^{(j)}(x^*) = 0$ for $1 \le j \le p - 1$. -/
theorem local_high_order_convergence_of_iteratedDeriv_eq_zero {F : ℝ → ℝ} {xStar : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (hF : ContDiffAt ℝ p F xStar) (hFix : F xStar = xStar)
    (hZero : ∀ j ∈ Finset.Icc 1 (p - 1), iteratedDeriv j F xStar = 0) :
    ∃ δ > 0, ∃ C > 0,
      MapsTo F (Metric.closedBall xStar δ) (Metric.closedBall xStar δ) ∧
      (∀ x ∈ Metric.closedBall xStar δ, |F x - xStar| ≤ C * |x - xStar| ^ p) ∧
      ∀ x₀ ∈ Metric.closedBall xStar δ,
        (∀ k : ℕ, |(F^[k + 1] x₀) - xStar| ≤ C * |(F^[k] x₀) - xStar| ^ p) ∧
        Tendsto (fun k ↦ F^[k] x₀) atTop (𝓝 xStar) := by
  let C : ℝ := |iteratedDeriv p F xStar| / (p.factorial : ℝ) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ |iteratedDeriv p F xStar| / (p.factorial : ℝ) := by positivity
    linarith
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hlim : Tendsto (fun x ↦ |F x - xStar| / |x - xStar| ^ p) (𝓝[≠] xStar)
      (𝓝 (|iteratedDeriv p F xStar| / (p.factorial : ℝ))) := by
    have h1 := (tendsto_sub_fixedPoint_div_pow (by omega) hF hFix hZero).abs
    simpa [abs_div, abs_pow, abs_of_pos hfac_pos] using h1
  have hev_ne := hlim.eventually (gt_mem_nhds (by dsimp [C]; linarith :
    |iteratedDeriv p F xStar| / (p.factorial : ℝ) < C))
  rw [eventually_nhdsWithin_iff] at hev_ne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_ne
  let δ : ℝ := min (r / 2) (min 1 (1 / (2 * C)))
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (lt_min zero_lt_one (by positivity))
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_inv : δ ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hstep : ∀ x ∈ Metric.closedBall xStar δ, |F x - xStar| ≤ C * |x - xStar| ^ p := by
    intro x hx
    rcases eq_or_ne x xStar with rfl | hne
    · simp [hFix, zero_pow (by omega : p ≠ 0)]
    · have hx_ball : x ∈ Metric.ball xStar r := by
        rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith
      have habs_pos : 0 < |x - xStar| ^ p := pow_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) p
      exact le_of_lt ((div_lt_iff₀ habs_pos).mp (hr_ball x hx_ball hne))
  have hhalf : ∀ x ∈ Metric.closedBall xStar δ, |F x - xStar| ≤ (1 / 2) * |x - xStar| := by
    intro x hx
    have hx_le : |x - xStar| ≤ δ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hpow_le : |x - xStar| ^ (p - 1) ≤ δ :=
      (pow_le_pow_left₀ (abs_nonneg _) hx_le (p - 1)).trans
        ((pow_le_pow_of_le_one hδ_pos.le hδ_le_one (by omega)).trans_eq (pow_one δ))
    have hCδ : C * δ ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hδ_le_inv; linarith
    have hp_pow : |x - xStar| ^ p = |x - xStar| ^ (p - 1) * |x - xStar| := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ]
    calc |F x - xStar| ≤ C * |x - xStar| ^ p := hstep x hx
      _ = (C * |x - xStar| ^ (p - 1)) * |x - xStar| := by rw [hp_pow, mul_assoc]
      _ ≤ (C * δ) * |x - xStar| := by gcongr
      _ ≤ (1 / 2) * |x - xStar| := by gcongr
  have hmaps : MapsTo F (Metric.closedBall xStar δ) (Metric.closedBall xStar δ) := by
    intro x hx
    have h1 := hhalf x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
    linarith [abs_nonneg (x - xStar)]
  refine ⟨δ, hδ_pos, C, hC_pos, hmaps, hstep, fun x₀ hx₀ ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · rw [Function.iterate_succ_apply']; exact hstep (F^[k] x₀) (hmaps.iterate k hx₀)
  · refine tendsto_of_dist_step_bound (q := 1 / 2) (by norm_num) (by norm_num) fun k ↦ ?_
    simpa [Real.dist_eq, Function.iterate_succ_apply'] using hhalf (F^[k] x₀) (hmaps.iterate k hx₀)

/-- Exact classical $C$-order $p$ asymptotic constant $|F^{(p)}(x^*)| / p! > 0$ for non-terminating
orbits converging to $x^*$ when $F^{(p)}(x^*) \neq 0$. -/
theorem tendsto_cOrder_ratio_of_iteratedDeriv_eq_zero {F : ℝ → ℝ} {xStar x₀ : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hF : ContDiffAt ℝ p F xStar) (hFix : F xStar = xStar)
    (hZero : ∀ j ∈ Finset.Icc 1 (p - 1), iteratedDeriv j F xStar = 0)
    (hNonzero : iteratedDeriv p F xStar ≠ 0)
    (hTendsto : Tendsto (fun k ↦ F^[k] x₀) atTop (𝓝 xStar))
    (hNe : ∀ᶠ k in atTop, F^[k] x₀ ≠ xStar) :
    0 < |iteratedDeriv p F xStar| / (p.factorial : ℝ) ∧
      Tendsto (fun k ↦ |(F^[k + 1] x₀) - xStar| / |(F^[k] x₀) - xStar| ^ p) atTop
        (𝓝 (|iteratedDeriv p F xStar| / (p.factorial : ℝ))) := by
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hpos : 0 < |iteratedDeriv p F xStar| / (p.factorial : ℝ) :=
    div_pos (abs_pos.mpr hNonzero) hfac_pos
  have hlim : Tendsto (fun x ↦ |F x - xStar| / |x - xStar| ^ p) (𝓝[≠] xStar)
      (𝓝 (|iteratedDeriv p F xStar| / (p.factorial : ℝ))) := by
    have h1 := (tendsto_sub_fixedPoint_div_pow hp hF hFix hZero).abs
    simpa [abs_div, abs_pow, abs_of_pos hfac_pos] using h1
  refine ⟨hpos, ?_⟩
  simpa only [Function.comp_def, Function.iterate_succ_apply'] using
    hlim.comp (tendsto_nhdsWithin_iff.mpr ⟨hTendsto, hNe⟩)

/-! ### Explicit Scalar $L$-Scheme: Counterexamples and Repaired Global Convergence -/

/-- The explicit scalar $L$-scheme map $F_L(x) = x - \mathrm{sign}(f'(x)) f(x) / L$. -/
noncomputable def scalarExplicitLMap (f : ℝ → ℝ) (L : ℝ) (x : ℝ) : ℝ :=
  x - Real.sign (deriv f x) * (f x / L)

theorem scalarExplicitLMap_def (f : ℝ → ℝ) (L : ℝ) :
    scalarExplicitLMap f L = fun x ↦ x - Real.sign (deriv f x) * (f x / L) := by rfl

@[simp, grind =]
theorem scalarExplicitLMap_apply (f : ℝ → ℝ) (L : ℝ) (x : ℝ) :
    scalarExplicitLMap f L x = x - Real.sign (deriv f x) * (f x / L) := by rfl

/-- The $k$-th iterate of the explicit scalar $L$-scheme starting from $x_0$. -/
noncomputable def scalarExplicitLIter (f : ℝ → ℝ) (L x₀ : ℝ) (k : ℕ) : ℝ :=
  (scalarExplicitLMap f L)^[k] x₀

theorem scalarExplicitLIter_def (f : ℝ → ℝ) (L x₀ : ℝ) :
    scalarExplicitLIter f L x₀ = fun k ↦ (scalarExplicitLMap f L)^[k] x₀ := by rfl

@[simp, grind =]
theorem scalarExplicitLIter_zero (f : ℝ → ℝ) (L x₀ : ℝ) :
    scalarExplicitLIter f L x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem scalarExplicitLIter_succ (f : ℝ → ℝ) (L x₀ : ℝ) (k : ℕ) :
    scalarExplicitLIter f L x₀ (k + 1) = scalarExplicitLMap f L (scalarExplicitLIter f L x₀ k) := by
  rw [scalarExplicitLIter, Function.iterate_succ_apply', scalarExplicitLIter]

/-- When $f'(x^*) \neq 0$ and $L \neq 0$, $F_L(x^*) = x^*$ iff $f(x^*) = 0$. -/
theorem scalarExplicitLMap_fixedPoint_iff_root {f : ℝ → ℝ} {L xStar : ℝ}
    (hdf : deriv f xStar ≠ 0) (hL : L ≠ 0) :
    scalarExplicitLMap f L xStar = xStar ↔ f xStar = 0 := by
  have hs : Real.sign (deriv f xStar) ≠ 0 := mt Real.sign_eq_zero_iff.mp hdf
  simp [scalarExplicitLMap_apply, sub_eq_self, mul_eq_zero, div_eq_zero_iff, hs, hL]

/-- Negative-slope smooth function $f(x) = -3x$. -/
def negLinearCounterexample (x : ℝ) : ℝ := -3 * x

theorem negLinearCounterexample_def : negLinearCounterexample = fun x ↦ -3 * x := by rfl

@[simp, grind =]
theorem negLinearCounterexample_apply (x : ℝ) : negLinearCounterexample x = -3 * x := by rfl

/-- Discrepancy witness (negative slope): $f(x) = -3x$ has unique root $x^* = 0$ and
$\sup f' = -3 < 1 = L$, yet $|F_1'(0)| = 2 > 1$ and $x_k = (-2)^k$ from $x_0 = 1$ diverges. -/
theorem negLinearCounterexample_diverges :
    ContDiff ℝ ⊤ negLinearCounterexample ∧
      (∃! x : ℝ, negLinearCounterexample x = 0) ∧
      BddAbove (Set.range (deriv negLinearCounterexample)) ∧
      sSup (Set.range (deriv negLinearCounterexample)) = -3 ∧
      (0 : ℝ) < 1 ∧
      sSup (Set.range (deriv negLinearCounterexample)) < 1 ∧
      |deriv (scalarExplicitLMap negLinearCounterexample 1) 0| = 2 ∧
      (∀ k : ℕ, scalarExplicitLIter negLinearCounterexample 1 1 k = (-2 : ℝ) ^ k) ∧
      ¬ Tendsto (scalarExplicitLIter negLinearCounterexample 1 1) atTop (𝓝 0) := by
  have hcd : ContDiff ℝ ⊤ negLinearCounterexample := by unfold negLinearCounterexample; fun_prop
  have hderiv : deriv negLinearCounterexample = fun _ : ℝ ↦ (-3 : ℝ) := funext fun x ↦
    (((hasDerivAt_id' x).const_mul (-3 : ℝ)).congr_deriv (by ring)).deriv
  have hrange : Set.range (deriv negLinearCounterexample) = {-3} := by rw [hderiv]; ext y; simp
  have hmap : scalarExplicitLMap negLinearCounterexample 1 = fun x : ℝ ↦ -2 * x := by
    ext x
    simp [scalarExplicitLMap_apply, hderiv, Real.sign_of_neg (by norm_num : (-3 : ℝ) < 0)]
    ring
  have hmap_deriv : deriv (scalarExplicitLMap negLinearCounterexample 1) 0 = -2 := by
    rw [hmap]; exact (((hasDerivAt_id' (0 : ℝ)).const_mul (-2 : ℝ)).congr_deriv (by ring)).deriv
  have hiter : ∀ k : ℕ, scalarExplicitLIter negLinearCounterexample 1 1 k = (-2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [scalarExplicitLIter_succ, ih, hmap, pow_succ']
  refine ⟨hcd, ⟨0, by simp, fun x hx ↦ by simpa using hx⟩, hrange ▸ bddAbove_singleton,
    by rw [hrange, csSup_singleton], zero_lt_one, by rw [hrange, csSup_singleton]; norm_num,
    by rw [hmap_deriv]; norm_num, hiter, fun htend ↦ ?_⟩
  have habs := htend.abs
  simp only [hiter, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_zero] at habs
  have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k ↦ one_le_pow₀ (by norm_num)
  linarith [ge_of_tendsto' habs hge1]

/-- Smooth bounded-slope function $f(x) = \arctan((x - 1)^3) + \arctan(1)$ with unique root
$x^* = 0$, $0 \le f'(x) \le 3$ everywhere, and stationary point $f'(1) = 0$. -/
noncomputable def criticalPointCounterexample (x : ℝ) : ℝ :=
  Real.arctan ((x - 1) ^ 3) + Real.arctan 1

theorem criticalPointCounterexample_def :
    criticalPointCounterexample = fun x ↦ Real.arctan ((x - 1) ^ 3) + Real.arctan 1 := by rfl

@[simp, grind =]
theorem criticalPointCounterexample_apply (x : ℝ) :
    criticalPointCounterexample x = Real.arctan ((x - 1) ^ 3) + Real.arctan 1 := by rfl

private theorem hasDerivAt_criticalPointCounterexample (x : ℝ) :
    HasDerivAt criticalPointCounterexample (3 * (x - 1) ^ 2 / (1 + (x - 1) ^ 6)) x := by
  unfold criticalPointCounterexample
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 3) (3 * (x - 1) ^ 2) x :=
    (HasDerivAt.fun_pow ((hasDerivAt_id' x).sub_const 1) 3).congr_deriv (by ring)
  exact (h1.arctan.add_const (Real.arctan 1)).congr_deriv (by ring)

/-- Discrepancy witness (spurious fixed point): $f(x) = \arctan((x - 1)^3) + \arctan(1)$ is smooth
with unique root $x^* = 0$ and $0 \le f'(x) \le 3 < 4 = L$, yet $F_4(1) = 1$, so the orbit from
$x_0 = 1$ stays at $1$ and fails to converge to $0$. -/
theorem criticalPointCounterexample_spurious_fixedPoint :
    ContDiff ℝ ⊤ criticalPointCounterexample ∧
      (∃! x : ℝ, criticalPointCounterexample x = 0) ∧
      (∀ x : ℝ, 0 ≤ deriv criticalPointCounterexample x ∧
        deriv criticalPointCounterexample x ≤ 3) ∧
      BddAbove (Set.range (fun x : ℝ ↦ |deriv criticalPointCounterexample x|)) ∧
      sSup (Set.range (fun x : ℝ ↦ |deriv criticalPointCounterexample x|)) < 4 ∧
      sSup (Set.range (deriv criticalPointCounterexample)) < 4 ∧
      (∀ k : ℕ, scalarExplicitLIter criticalPointCounterexample 4 1 k = 1) ∧
      ¬ Tendsto (scalarExplicitLIter criticalPointCounterexample 4 1) atTop (𝓝 0) := by
  have hcd : ContDiff ℝ ⊤ criticalPointCounterexample := by
    unfold criticalPointCounterexample
    exact (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).pow 3)).add contDiff_const
  have hbounds : ∀ x : ℝ, 0 ≤ deriv criticalPointCounterexample x ∧
      deriv criticalPointCounterexample x ≤ 3 := by
    intro x
    rw [(hasDerivAt_criticalPointCounterexample x).deriv]
    refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 1 + (x - 1) ^ 6)).mpr ?_⟩
    let t : ℝ := (x - 1) ^ 2
    rw [show (x - 1) ^ 6 = t ^ 3 by dsimp [t]; ring]
    rcases le_or_gt t 1 with ht1 | ht1
    · linarith [pow_nonneg (sq_nonneg (x - 1)) 3]
    · have ht2 : 1 ≤ t ^ 2 := by nlinarith
      nlinarith
  have habs_le3 : ∀ y ∈ Set.range (fun x : ℝ ↦ |deriv criticalPointCounterexample x|), y ≤ 3 := by
    rintro _ ⟨x, rfl⟩; dsimp only; rw [abs_of_nonneg (hbounds x).1]; exact (hbounds x).2
  have hbdd_abs : BddAbove (Set.range (fun x : ℝ ↦ |deriv criticalPointCounterexample x|)) :=
    ⟨3, habs_le3⟩
  have hsup_abs : sSup (Set.range (fun x : ℝ ↦ |deriv criticalPointCounterexample x|)) ≤ 3 :=
    csSup_le (Set.range_nonempty _) habs_le3
  have hsup : sSup (Set.range (deriv criticalPointCounterexample)) ≤ 3 :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (hbounds x).2)
  have hd1 : deriv criticalPointCounterexample 1 = 0 := by
    rw [(hasDerivAt_criticalPointCounterexample 1).deriv]; norm_num
  have hiter : ∀ k : ℕ, scalarExplicitLIter criticalPointCounterexample 4 1 k = 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [scalarExplicitLIter_succ, ih, scalarExplicitLMap_apply, hd1, Real.sign_zero,
        zero_mul, sub_zero]
  refine ⟨hcd, ⟨0, ?_, ?_⟩, hbounds, hbdd_abs, by linarith, by linarith, hiter, ?_⟩
  · dsimp only
    rw [criticalPointCounterexample_apply, zero_sub, show (-1 : ℝ) ^ 3 = -1 by norm_num,
      Real.arctan_neg, neg_add_cancel]
  · intro x hx
    rw [criticalPointCounterexample_apply] at hx
    have harc : Real.arctan ((x - 1) ^ 3) = Real.arctan (-1) := by rw [Real.arctan_neg]; linarith
    have hpow3 : (x - 1) ^ 3 = (-1 : ℝ) ^ 3 := by
      linarith [Real.arctan_strictMono.injective harc]
    linarith [(by decide : Odd 3).strictMono_pow.injective hpow3]
  · intro htend
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := htend.congr hiter
    linarith [tendsto_nhds_unique tendsto_const_nhds h1]

private theorem abs_one_sub_div_le_max {m M L y : ℝ} (hL : 0 < L) (hym : m ≤ y) (hyM : y ≤ M) :
    |1 - y / L| ≤ max |1 - m / L| |1 - M / L| := by
  have hlow : 1 - M / L ≤ 1 - y / L := by linarith [div_le_div_of_nonneg_right hyM hL.le]
  have hhigh : 1 - y / L ≤ 1 - m / L := by linarith [div_le_div_of_nonneg_right hym hL.le]
  rw [abs_le]
  exact ⟨by linarith [neg_le_neg (le_max_right |1 - m / L| |1 - M / L|), neg_abs_le (1 - M / L)],
    hhigh.trans ((le_abs_self _).trans (le_max_left _ _))⟩

private theorem max_abs_one_sub_div_lt_one {m M L : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hL : 0 < L) (hML : M < 2 * L) :
    max |1 - m / L| |1 - M / L| < 1 := by
  have hmL_pos : 0 < m / L := div_pos hm hL
  have hmL_lt2 : m / L < 2 := (div_lt_iff₀ hL).mpr (by linarith)
  have hML_pos : 0 < M / L := div_pos (lt_of_lt_of_le hm hmM) hL
  have hML_lt2 : M / L < 2 := (div_lt_iff₀ hL).mpr hML
  refine max_lt ?_ ?_ <;> rw [abs_lt] <;> constructor <;> linarith

private theorem scalarExplicitLMap_contraction_on_convex {f : ℝ → ℝ} {s : Set ℝ} {m M L : ℝ}
    (hs : Convex ℝ s) (hf : Differentiable ℝ f) (hL : 0 < L)
    (hSlope : ∀ x ∈ s, m ≤ |deriv f x| ∧ |deriv f x| ≤ M) (hm : 0 < m) :
    let q : ℝ := max |1 - m / L| |1 - M / L|
    (∀ x ∈ s, |1 - Real.sign (deriv f x) * (deriv f x / L)| ≤ q) ∧
      (∀ x ∈ s, ∀ y ∈ s,
        |scalarExplicitLMap f L x - scalarExplicitLMap f L y| ≤ q * |x - y|) := by
  intro q
  have hne : ∀ x ∈ s, deriv f x ≠ 0 := by
    intro x hx h0; have := (hSlope x hx).1; rw [h0, abs_zero] at this; linarith
  have hdarboux : (∀ x ∈ s, deriv f x < 0) ∨ (∀ x ∈ s, 0 < deriv f x) :=
    hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs
      (fun x _ ↦ (hf x).hasDerivAt.hasDerivWithinAt) hne
  rcases hdarboux with hneg | hpos
  · let G : ℝ → ℝ := fun x ↦ x + f x / L
    have hG_eq : ∀ x ∈ s, scalarExplicitLMap f L x = G x := fun x hx ↦ by
      rw [scalarExplicitLMap_apply, Real.sign_of_neg (hneg x hx)]; dsimp [G]; ring
    have hG_diff : ∀ x ∈ s, DifferentiableAt ℝ G x :=
      fun x _ ↦ differentiableAt_id.add ((hf x).div_const L)
    have hpt : ∀ x ∈ s, |1 - Real.sign (deriv f x) * (deriv f x / L)| ≤ q := by
      intro x hx
      have hlt := hneg x hx
      have habs : |deriv f x| = -deriv f x := abs_of_neg hlt
      rw [Real.sign_of_neg hlt, show 1 - (-1 : ℝ) * (deriv f x / L) = 1 - (-deriv f x) / L by ring]
      exact abs_one_sub_div_le_max hL (habs ▸ (hSlope x hx).1) (habs ▸ (hSlope x hx).2)
    have hG_deriv : ∀ x ∈ s, ‖deriv G x‖ ≤ q := by
      intro x hx
      have hd : HasDerivAt G (1 + deriv f x / L) x :=
        (hasDerivAt_id x).add ((hf x).hasDerivAt.div_const L)
      rw [hd.deriv, Real.norm_eq_abs]
      have hptx := hpt x hx
      rwa [Real.sign_of_neg (hneg x hx),
        show 1 - (-1 : ℝ) * (deriv f x / L) = 1 + deriv f x / L by ring] at hptx
    refine ⟨hpt, fun x hx y hy ↦ ?_⟩
    rw [hG_eq x hx, hG_eq y hy]
    simpa [Real.norm_eq_abs] using hs.norm_image_sub_le_of_norm_deriv_le hG_diff hG_deriv hy hx
  · let G : ℝ → ℝ := fun x ↦ x - f x / L
    have hG_eq : ∀ x ∈ s, scalarExplicitLMap f L x = G x := fun x hx ↦ by
      rw [scalarExplicitLMap_apply, Real.sign_of_pos (hpos x hx), one_mul]
    have hG_diff : ∀ x ∈ s, DifferentiableAt ℝ G x :=
      fun x _ ↦ differentiableAt_id.sub ((hf x).div_const L)
    have hpt : ∀ x ∈ s, |1 - Real.sign (deriv f x) * (deriv f x / L)| ≤ q := by
      intro x hx
      have hlt := hpos x hx
      have habs : |deriv f x| = deriv f x := abs_of_pos hlt
      rw [Real.sign_of_pos hlt, one_mul]
      exact abs_one_sub_div_le_max hL (habs ▸ (hSlope x hx).1) (habs ▸ (hSlope x hx).2)
    have hG_deriv : ∀ x ∈ s, ‖deriv G x‖ ≤ q := by
      intro x hx
      have hd : HasDerivAt G (1 - deriv f x / L) x :=
        (hasDerivAt_id x).sub ((hf x).hasDerivAt.div_const L)
      rw [hd.deriv, Real.norm_eq_abs]
      have hptx := hpt x hx
      rwa [Real.sign_of_pos (hpos x hx), one_mul] at hptx
    refine ⟨hpt, fun x hx y hy ↦ ?_⟩
    rw [hG_eq x hx, hG_eq y hy]
    simpa [Real.norm_eq_abs] using hs.norm_image_sub_le_of_norm_deriv_le hG_diff hG_deriv hy hx

/-- Compact-ball invariance and Q-linear convergence of the scalar explicit $L$-scheme when
$0 < m \le |f'(x)| \le M < 2L$ on $\overline{B}(x^*, R)$. -/
theorem scalarExplicitLIter_converges_on_closedBall {f : ℝ → ℝ} {xStar R m M L : ℝ}
    (hf : Differentiable ℝ f) (hRoot : f xStar = 0) (hR : 0 ≤ R)
    (hm : 0 < m) (hL : 0 < L) (hML : M < 2 * L)
    (hSlope : ∀ x ∈ Metric.closedBall xStar R, m ≤ |deriv f x| ∧ |deriv f x| ≤ M) :
    let q : ℝ := max |1 - m / L| |1 - M / L|
    0 ≤ q ∧ q < 1 ∧
      MapsTo (scalarExplicitLMap f L) (Metric.closedBall xStar R) (Metric.closedBall xStar R) ∧
      ∀ x₀ ∈ Metric.closedBall xStar R,
        (∀ k : ℕ, |scalarExplicitLIter f L x₀ (k + 1) - xStar| ≤
          q * |scalarExplicitLIter f L x₀ k - xStar|) ∧
        Tendsto (scalarExplicitLIter f L x₀) atTop (𝓝 xStar) := by
  intro q
  let s : Set ℝ := Metric.closedBall xStar R
  have hxStar_mem : xStar ∈ s := Metric.mem_closedBall_self hR
  have hmM : m ≤ M := (hSlope xStar hxStar_mem).1.trans (hSlope xStar hxStar_mem).2
  have hq_nonneg : 0 ≤ q := le_trans (abs_nonneg _) (le_max_left _ _)
  have hq_lt : q < 1 := max_abs_one_sub_div_lt_one hm hmM hL hML
  have hne : deriv f xStar ≠ 0 := by
    intro h0; have := (hSlope xStar hxStar_mem).1; rw [h0, abs_zero] at this; linarith
  have hfix : scalarExplicitLMap f L xStar = xStar :=
    (scalarExplicitLMap_fixedPoint_iff_root hne hL.ne').mpr hRoot
  obtain ⟨_, hcontr⟩ :=
    scalarExplicitLMap_contraction_on_convex (convex_closedBall xStar R) hf hL hSlope hm
  have hmaps : MapsTo (scalarExplicitLMap f L) s s := by
    intro x hx
    have hstep := hcontr x hx xStar hxStar_mem
    rw [hfix] at hstep
    have hxR : |x - xStar| ≤ R := by simpa [s, Metric.mem_closedBall, Real.dist_eq] using hx
    rw [Metric.mem_closedBall, Real.dist_eq]
    nlinarith [abs_nonneg (x - xStar)]
  have hstep_iter : ∀ x₀ ∈ s, ∀ k : ℕ,
      |scalarExplicitLIter f L x₀ (k + 1) - xStar| ≤
        q * |scalarExplicitLIter f L x₀ k - xStar| := by
    intro x₀ hx₀ k
    have hc := hcontr (scalarExplicitLIter f L x₀ k) (hmaps.iterate k hx₀) xStar hxStar_mem
    rwa [← scalarExplicitLIter_succ, hfix] at hc
  refine ⟨hq_nonneg, hq_lt, hmaps, fun x₀ hx₀ ↦ ⟨hstep_iter x₀ hx₀,
    tendsto_of_dist_step_bound hq_nonneg hq_lt fun k ↦ by
      simpa only [Real.dist_eq] using hstep_iter x₀ hx₀ k⟩⟩

/-- Repaired global convergence of the scalar explicit $L$-scheme on $\mathbb{R}$ under two-sided
non-vanishing slope bounds $0 < m \le |f'(x)| \le M < 2L$. -/
theorem scalarExplicitLIter_global_convergence {f : ℝ → ℝ} {xStar m M L : ℝ}
    (hf : Differentiable ℝ f) (hRoot : f xStar = 0)
    (hm : 0 < m) (hL : 0 < L) (hML : M < 2 * L)
    (hSlope : ∀ x : ℝ, m ≤ |deriv f x| ∧ |deriv f x| ≤ M) :
    let q : ℝ := max |1 - m / L| |1 - M / L|
    0 ≤ q ∧ q < 1 ∧
      (∀ x : ℝ, f x = 0 ↔ x = xStar) ∧
      (∀ x : ℝ, |1 - Real.sign (deriv f x) * (deriv f x / L)| ≤ q) ∧
      (∀ x y : ℝ, |scalarExplicitLMap f L x - scalarExplicitLMap f L y| ≤ q * |x - y|) ∧
      ∀ x₀ : ℝ,
        (∀ k : ℕ, |scalarExplicitLIter f L x₀ (k + 1) - xStar| ≤
          q * |scalarExplicitLIter f L x₀ k - xStar|) ∧
        Tendsto (scalarExplicitLIter f L x₀) atTop (𝓝 xStar) := by
  intro q
  have hmM : m ≤ M := (hSlope 0).1.trans (hSlope 0).2
  have hq_nonneg : 0 ≤ q := le_trans (abs_nonneg _) (le_max_left _ _)
  have hq_lt : q < 1 := max_abs_one_sub_div_lt_one hm hmM hL hML
  obtain ⟨hpt, hcontr⟩ := scalarExplicitLMap_contraction_on_convex convex_univ hf hL
    (fun x _ ↦ hSlope x) hm
  have hne : ∀ x : ℝ, deriv f x ≠ 0 := by
    intro x h0; have := (hSlope x).1; rw [h0, abs_zero] at this; linarith
  have hfix : scalarExplicitLMap f L xStar = xStar :=
    (scalarExplicitLMap_fixedPoint_iff_root (hne xStar) hL.ne').mpr hRoot
  have hunique : ∀ x : ℝ, f x = 0 ↔ x = xStar := by
    refine fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hRoot⟩
    have hfx := (scalarExplicitLMap_fixedPoint_iff_root (hne x) hL.ne').mpr hx
    have hle := hcontr x (mem_univ x) xStar (mem_univ xStar)
    rw [hfx, hfix] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (by nlinarith [abs_nonneg (x - xStar)]))
  refine ⟨hq_nonneg, hq_lt, hunique, fun x ↦ hpt x (mem_univ x),
    fun x y ↦ hcontr x (mem_univ x) y (mem_univ y), fun x₀ ↦ ?_⟩
  have hball := scalarExplicitLIter_converges_on_closedBall hf hRoot (abs_nonneg (x₀ - xStar))
    hm hL hML (fun x _ ↦ hSlope x)
  exact hball.2.2.2 x₀ (by simp [Metric.mem_closedBall, Real.dist_eq])

/-! ### Cubic Scalar Benchmark $f(x) = x + x^2 + 10 x^3$ -/

/-- Parameterized cubic polynomial $f_a(x) = x + x^2 + a x^3$. -/
def cubicPoly (a x : ℝ) : ℝ := x + x ^ 2 + a * x ^ 3

theorem cubicPoly_def (a : ℝ) : cubicPoly a = fun x ↦ x + x ^ 2 + a * x ^ 3 := by rfl

@[simp, grind =]
theorem cubicPoly_apply (a x : ℝ) : cubicPoly a x = x + x ^ 2 + a * x ^ 3 := by rfl

/-- The scalar cubic benchmark $f(x) = x + x^2 + 10 x^3$. -/
def cubicBenchmark (x : ℝ) : ℝ := cubicPoly 10 x

theorem cubicBenchmark_def : cubicBenchmark = cubicPoly 10 := by rfl

@[simp, grind =]
theorem cubicBenchmark_apply (x : ℝ) : cubicBenchmark x = x + x ^ 2 + 10 * x ^ 3 := by rfl

private theorem cubicBenchmark_secant_ge (x : ℝ) : 39 / 40 ≤ 1 + x + 10 * x ^ 2 := by
  nlinarith [sq_nonneg (x + 1 / 20)]

/-- $x^* = 0$ is the unique real root of `cubicBenchmark`. -/
@[grind =]
theorem cubicBenchmark_eq_zero_iff (x : ℝ) : cubicBenchmark x = 0 ↔ x = 0 := by
  rw [cubicBenchmark_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx]; norm_num⟩
  rcases mul_eq_zero.mp (by linarith : x * (1 + x + 10 * x ^ 2) = 0) with rfl | hsec
  · rfl
  · linarith [cubicBenchmark_secant_ge x]

/-- Exact derivative of `cubicPoly`. -/
theorem hasDerivAt_cubicPoly (a x : ℝ) :
    HasDerivAt (cubicPoly a) (1 + 2 * x + 3 * a * x ^ 2) x := by
  unfold cubicPoly
  exact (((hasDerivAt_id' x).fun_add (hasDerivAt_pow 2 x)).fun_add
    ((hasDerivAt_pow 3 x).const_mul a)).congr_deriv (by push_cast; ring)

@[simp, grind =]
theorem deriv_cubicBenchmark (x : ℝ) : deriv cubicBenchmark x = 1 + 2 * x + 30 * x ^ 2 := by
  unfold cubicBenchmark; rw [(hasDerivAt_cubicPoly 10 x).deriv]; ring

/-- Global positive lower bound $f'(x) \ge 29 / 30 > 0$ for `cubicBenchmark`. -/
theorem deriv_cubicBenchmark_ge (x : ℝ) : 29 / 30 ≤ deriv cubicBenchmark x := by
  rw [deriv_cubicBenchmark]; nlinarith [sq_nonneg (x + 1 / 30)]

/-- Strict positivity $f'(x) > 0$ of the derivative of `cubicBenchmark` on $\mathbb{R}$. -/
theorem deriv_cubicBenchmark_pos (x : ℝ) : 0 < deriv cubicBenchmark x :=
  lt_of_lt_of_le (by norm_num) (deriv_cubicBenchmark_ge x)

/-- Rational closed form $F(x) = (x^2 + 20 x^3) / (1 + 2x + 30 x^2)$ for `cubicBenchmark`. -/
theorem scalarNewtonMap_cubicBenchmark_eq (x : ℝ) :
    scalarNewtonMap cubicBenchmark x = (x ^ 2 + 20 * x ^ 3) / (1 + 2 * x + 30 * x ^ 2) := by
  have hd : 1 + 2 * x + 30 * x ^ 2 ≠ 0 := by
    have := deriv_cubicBenchmark_pos x; rw [deriv_cubicBenchmark] at this; exact this.ne'
  rw [scalarNewtonMap_apply, cubicBenchmark_apply, deriv_cubicBenchmark]
  apply (eq_div_iff hd).mpr
  rw [sub_mul, div_mul_cancel₀ _ hd]; ring

/-- Global smoothness of the Newton map associated to `cubicBenchmark`. -/
theorem contDiff_scalarNewtonMap_cubicBenchmark :
    ContDiff ℝ ⊤ (scalarNewtonMap cubicBenchmark) := by
  rw [funext scalarNewtonMap_cubicBenchmark_eq]
  refine ContDiff.div (by fun_prop) (by fun_prop) fun x ↦ ?_
  have := deriv_cubicBenchmark_pos x; rw [deriv_cubicBenchmark] at this; exact this.ne'

private theorem hasDerivAt_scalarNewtonMap_cubicBenchmark (x : ℝ) :
    HasDerivAt (scalarNewtonMap cubicBenchmark)
      ((2 * x + 62 * x ^ 2 + 80 * x ^ 3 + 600 * x ^ 4) / (1 + 2 * x + 30 * x ^ 2) ^ 2) x := by
  rw [funext scalarNewtonMap_cubicBenchmark_eq]
  have hnum : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 20 * y ^ 3) (2 * x + 60 * x ^ 2) x :=
    ((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_pow 3 x).const_mul 20)).congr_deriv
      (by push_cast; ring)
  have hden : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y + 30 * y ^ 2) (2 + 60 * x) x :=
    ((((hasDerivAt_id' x).const_mul 2).const_add 1).fun_add
      ((hasDerivAt_pow 2 x).const_mul 30)).congr_deriv (by push_cast; ring)
  have hne : 1 + 2 * x + 30 * x ^ 2 ≠ 0 := by
    have := deriv_cubicBenchmark_pos x; rw [deriv_cubicBenchmark] at this; exact this.ne'
  exact (hnum.div hden hne).congr_deriv (by ring)

/-- At the root $x^* = 0$, the Newton map for `cubicBenchmark` evaluates to $0$. -/
@[grind =]
theorem scalarNewtonMap_cubicBenchmark_zero : scalarNewtonMap cubicBenchmark 0 = 0 := by
  rw [scalarNewtonMap_cubicBenchmark_eq]; norm_num

/-- For `cubicBenchmark`, the Newton map satisfies $F'(0) = 0$. -/
@[simp, grind =]
theorem deriv_scalarNewtonMap_cubicBenchmark_zero :
    deriv (scalarNewtonMap cubicBenchmark) 0 = 0 := by
  rw [(hasDerivAt_scalarNewtonMap_cubicBenchmark 0).deriv]; norm_num

/-- For `cubicBenchmark`, the Newton map satisfies $F''(0) = 2$. -/
theorem iteratedDeriv_two_scalarNewtonMap_cubicBenchmark_zero :
    iteratedDeriv 2 (scalarNewtonMap cubicBenchmark) 0 = 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext fun x ↦ (hasDerivAt_scalarNewtonMap_cubicBenchmark x).deriv]
  have hN : HasDerivAt (fun x : ℝ ↦ 2 * x + 62 * x ^ 2 + 80 * x ^ 3 + 600 * x ^ 4) 2 0 :=
    (((((hasDerivAt_id' 0).const_mul 2).fun_add ((hasDerivAt_pow 2 0).const_mul 62)).fun_add
      ((hasDerivAt_pow 3 0).const_mul 80)).fun_add
      ((hasDerivAt_pow 4 0).const_mul 600)).congr_deriv (by norm_num)
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x + 30 * x ^ 2) 2 0 :=
    ((((hasDerivAt_id' 0).const_mul 2).const_add 1).fun_add
      ((hasDerivAt_pow 2 0).const_mul 30)).congr_deriv (by norm_num)
  have hD : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x + 30 * x ^ 2) ^ 2) 4 0 :=
    (HasDerivAt.fun_pow hinner 2).congr_deriv (by norm_num)
  exact ((hN.div hD (by norm_num)).congr_deriv (by norm_num)).deriv

/-- Global linear bound $|F(x)| \le \frac{4}{5}|x|$ and quadratic bound
$|F(x)| \le \frac{30}{29}(1 + 20|x|) x^2$ for the Newton map on `cubicBenchmark`. -/
theorem abs_scalarNewtonMap_cubicBenchmark_bounds (x : ℝ) :
    |scalarNewtonMap cubicBenchmark x| ≤ (4 / 5) * |x| ∧
      |scalarNewtonMap cubicBenchmark x| ≤ (30 / 29) * (1 + 20 * |x|) * |x| ^ 2 := by
  have hden_ge : 29 / 30 ≤ 1 + 2 * x + 30 * x ^ 2 := by
    simpa [deriv_cubicBenchmark] using deriv_cubicBenchmark_ge x
  have hden_pos : 0 < 1 + 2 * x + 30 * x ^ 2 := lt_of_lt_of_le (by norm_num) hden_ge
  constructor
  · rw [show scalarNewtonMap cubicBenchmark x =
      x * ((x + 20 * x ^ 2) / (1 + 2 * x + 30 * x ^ 2)) by
        rw [scalarNewtonMap_cubicBenchmark_eq]; ring,
      abs_mul, abs_div, abs_of_pos hden_pos, mul_comm]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hden_pos).mpr ?_) (abs_nonneg x)
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (x + 13 / 440)], by nlinarith [sq_nonneg (x + 3 / 40)]⟩
  · rw [show scalarNewtonMap cubicBenchmark x =
      x ^ 2 * (1 + 20 * x) / (1 + 2 * x + 30 * x ^ 2) by
        rw [scalarNewtonMap_cubicBenchmark_eq]; ring,
      abs_div, abs_mul, abs_pow, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have h1 : |1 + 20 * x| ≤ 1 + 20 * |x| := by
      simpa [abs_mul] using abs_add_le (1 : ℝ) (20 * x)
    have h2 : |x| ^ 2 * |1 + 20 * x| ≤ |x| ^ 2 * (1 + 20 * |x|) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg |x|)
    have hnonneg : 0 ≤ (30 / 29 : ℝ) * (1 + 20 * |x|) * |x| ^ 2 := by positivity
    nlinarith

/-- Global convergence, quadratic error bound, and exact classical $C$-order $p = 2$ with
$Q_2 = |F''(0)| / 2! = 1$ for Newton's method on `cubicBenchmark` from any $x_0 > 0$. -/
theorem scalarNewtonIter_cubicBenchmark_cOrder_two {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (∀ k : ℕ, 0 < scalarNewtonIter cubicBenchmark x₀ k) ∧
      (∀ k : ℕ, |scalarNewtonIter cubicBenchmark x₀ (k + 1)| ≤
        ((30 / 29) * (1 + 20 * |x₀|)) * |scalarNewtonIter cubicBenchmark x₀ k| ^ 2) ∧
      Tendsto (scalarNewtonIter cubicBenchmark x₀) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ |scalarNewtonIter cubicBenchmark x₀ (k + 1)| /
        |scalarNewtonIter cubicBenchmark x₀ k| ^ 2) atTop (𝓝 1) := by
  have hpos : ∀ k : ℕ, 0 < scalarNewtonIter cubicBenchmark x₀ k := by
    intro k; induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [scalarNewtonIter_succ, scalarNewtonMap_cubicBenchmark_eq]; positivity
  have hstep_lin : ∀ k : ℕ, |scalarNewtonIter cubicBenchmark x₀ (k + 1)| ≤
      (4 / 5) * |scalarNewtonIter cubicBenchmark x₀ k| := fun k ↦ by
    rw [scalarNewtonIter_succ]; exact (abs_scalarNewtonMap_cubicBenchmark_bounds _).1
  have hle_x0 : ∀ k : ℕ, |scalarNewtonIter cubicBenchmark x₀ k| ≤ |x₀| := by
    intro k; induction k with
    | zero => simp
    | succ k ih => exact (hstep_lin k).trans (by linarith [abs_nonneg x₀])
  have hquad : ∀ k : ℕ, |scalarNewtonIter cubicBenchmark x₀ (k + 1)| ≤
      ((30 / 29) * (1 + 20 * |x₀|)) * |scalarNewtonIter cubicBenchmark x₀ k| ^ 2 := by
    intro k; rw [scalarNewtonIter_succ]
    have hxk := hle_x0 k
    exact (abs_scalarNewtonMap_cubicBenchmark_bounds _).2.trans (by gcongr)
  have htend : Tendsto (scalarNewtonIter cubicBenchmark x₀) atTop (𝓝 0) :=
    tendsto_of_dist_step_bound (q := 4 / 5) (by norm_num) (by norm_num)
      fun k ↦ by simpa [Real.dist_eq] using hstep_lin k
  have hcorder := tendsto_cOrder_ratio_of_iteratedDeriv_eq_zero
    (F := scalarNewtonMap cubicBenchmark) (xStar := 0) (x₀ := x₀) (p := 2) (by omega)
    (contDiff_scalarNewtonMap_cubicBenchmark.contDiffAt.of_le (by simp))
    scalarNewtonMap_cubicBenchmark_zero
    (fun j hj ↦ by
      have hj1 : j = 1 := by rw [Finset.mem_Icc] at hj; omega
      subst hj1; simp [iteratedDeriv_one])
    (by rw [iteratedDeriv_two_scalarNewtonMap_cubicBenchmark_zero]; norm_num)
    htend (Eventually.of_forall fun k ↦ (hpos k).ne')
  have hval :
      |iteratedDeriv 2 (scalarNewtonMap cubicBenchmark) 0| / ((2 : ℕ).factorial : ℝ) = 1 := by
    rw [iteratedDeriv_two_scalarNewtonMap_cubicBenchmark_zero]; norm_num
  have hlim := hcorder.2
  rw [hval] at hlim
  refine ⟨hpos, hquad, htend, hlim.congr fun k ↦ ?_⟩
  simp only [sub_zero]
  rfl

/-- Linear convergence of the scalar explicit $L$-scheme on `cubicBenchmark` with $L = 5$ on
$[-1/2, 1/2]$ (including $x_0 = 0.5$), with contraction factor $9 / 10 < 1$. -/
theorem scalarExplicitLIter_cubicBenchmark_five_converges {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (∀ k : ℕ, |scalarExplicitLIter cubicBenchmark 5 x₀ (k + 1)| ≤
      (9 / 10) * |scalarExplicitLIter cubicBenchmark 5 x₀ k|) ∧
      Tendsto (scalarExplicitLIter cubicBenchmark 5 x₀) atTop (𝓝 0) := by
  have hdiff : Differentiable ℝ cubicBenchmark :=
    fun x ↦ (hasDerivAt_cubicPoly 10 x).differentiableAt
  have hball_eq : Metric.closedBall (0 : ℝ) (1 / 2) = Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext y; simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hslope : ∀ x ∈ Metric.closedBall (0 : ℝ) (1 / 2),
      29 / 30 ≤ |deriv cubicBenchmark x| ∧ |deriv cubicBenchmark x| ≤ 19 / 2 := by
    intro x hx
    rw [hball_eq, mem_Icc] at hx
    rw [abs_of_pos (deriv_cubicBenchmark_pos x)]
    refine ⟨deriv_cubicBenchmark_ge x, ?_⟩
    rw [deriv_cubicBenchmark]; nlinarith [hx.1, hx.2]
  have hconv := scalarExplicitLIter_converges_on_closedBall hdiff (by simp)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 29 / 30)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (19 / 2 : ℝ) < 2 * 5) hslope
  have hq : max |1 - (29 / 30 : ℝ) / 5| |1 - (19 / 2 : ℝ) / 5| = 9 / 10 := by norm_num
  obtain ⟨hstep, htend⟩ := hconv.2.2.2 x₀ (hball_eq.symm ▸ hx₀)
  exact ⟨fun k ↦ by simpa [hq, sub_zero] using hstep k, htend⟩

/-! ### Function-Space Linearization Methods on $C([a, b], \mathbb{R})$ -/

/-- The Nemytskii cubic operator $\Phi_a(u) = u + u^2 + a u^3$ on $C([a, b], \mathbb{R})$. -/
def chebCubicOp {a b : ℝ} (a_param : ℝ) (u : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  u + u ^ 2 + a_param • u ^ 3

theorem chebCubicOp_def {a b : ℝ} (a_param : ℝ) :
    chebCubicOp (a := a) (b := b) a_param = fun u ↦ u + u ^ 2 + a_param • u ^ 3 := by rfl

@[simp, grind =]
theorem chebCubicOp_apply {a b : ℝ} (a_param : ℝ) (u : C(Icc a b, ℝ)) (x : Icc a b) :
    chebCubicOp a_param u x = cubicPoly a_param (u x) := by simp [chebCubicOp, cubicPoly]

/-- Pointwise derivative multiplier $3 a u^2 + 2 u + 1$ of `chebCubicOp` in
$C([a, b], \mathbb{R})$. -/
def chebCubicSlope {a b : ℝ} (a_param : ℝ) (u : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  (3 * a_param) • u ^ 2 + (2 : ℝ) • u + 1

theorem chebCubicSlope_def {a b : ℝ} (a_param : ℝ) :
    chebCubicSlope (a := a) (b := b) a_param =
      fun u ↦ (3 * a_param) • u ^ 2 + (2 : ℝ) • u + 1 := by rfl

@[simp, grind =]
theorem chebCubicSlope_apply {a b : ℝ} (a_param : ℝ) (u : C(Icc a b, ℝ)) (x : Icc a b) :
    chebCubicSlope a_param u x = 3 * a_param * (u x) ^ 2 + 2 * u x + 1 := by simp [chebCubicSlope]

/-- $u^* \equiv 0$ is the unique root of $\Phi(u) = u + u^2 + 10 u^3$ in $C([a, b], \mathbb{R})$. -/
@[simp, grind =]
theorem chebCubicOp_ten_eq_zero_iff {a b : ℝ} (u : C(Icc a b, ℝ)) :
    chebCubicOp 10 u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext x; simp⟩
  ext x
  exact (cubicBenchmark_eq_zero_iff (u x)).mp (by simpa [cubicBenchmark_def] using congr($h x))

/-- Continuous linear multiplication operator $v \mapsto (3 a u^2 + 2 u + 1) v$ representing the
Fréchet derivative of `chebCubicOp` at $u \in C([a, b], \mathbb{R})$. -/
noncomputable def chebCubicFDeriv {a b : ℝ} (a_param : ℝ) (u : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  ContinuousLinearMap.mul ℝ C(Icc a b, ℝ) (chebCubicSlope a_param u)

theorem chebCubicFDeriv_def {a b : ℝ} (a_param : ℝ) (u : C(Icc a b, ℝ)) :
    chebCubicFDeriv a_param u =
      ContinuousLinearMap.mul ℝ C(Icc a b, ℝ) (chebCubicSlope a_param u) := by rfl

@[simp, grind =]
theorem chebCubicFDeriv_apply {a b : ℝ} (a_param : ℝ) (u v : C(Icc a b, ℝ)) :
    chebCubicFDeriv a_param u v = chebCubicSlope a_param u * v := by rfl

/-- Exact Fréchet differentiability of `chebCubicOp` on $C([a, b], \mathbb{R})$. -/
theorem hasFDerivAt_chebCubicOp {a b : ℝ} (a_param : ℝ) (u : C(Icc a b, ℝ)) :
    HasFDerivAt (chebCubicOp (a := a) (b := b) a_param) (chebCubicFDeriv a_param u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let g : C(Icc a b, ℝ) → C(Icc a b, ℝ) := fun v ↦ (1 + (3 * a_param) • u + a_param • v) * v
  have hrem : ∀ v : C(Icc a b, ℝ),
      chebCubicOp a_param (u + v) - chebCubicOp a_param u - chebCubicFDeriv a_param u v =
        g v * v := by
    intro v; ext x; simp [chebCubicOp, chebCubicFDeriv, chebCubicSlope, g]; ring
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hg_tend : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg0] using hg_cont.tendsto 0
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hg_tend.eventually (Metric.ball_mem_nhds 0 hc)] with v hv
  have hv_norm : ‖g v‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hv
  rw [hrem v]
  exact (norm_mul_le (g v) v).trans (mul_le_mul_of_nonneg_right hv_norm.le (norm_nonneg v))

private theorem continuousAt_sign_of_ne_zero {r : ℝ} (hr : r ≠ 0) : ContinuousAt Real.sign r := by
  rcases hr.lt_or_gt with hneg | hpos
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (-1 : ℝ)) r).congr ?_
    filter_upwards [Iio_mem_nhds hneg] with y hy using (Real.sign_of_neg hy).symm
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) r).congr ?_
    filter_upwards [Ioi_mem_nhds hpos] with y hy using (Real.sign_of_pos hy).symm

/-- Pointwise non-vanishing of `chebCubicSlope 10 u₀` on $[a, b]$. -/
theorem chebCubicSlope_ten_ne_zero {a b : ℝ} (u₀ : C(Icc a b, ℝ)) (x : Icc a b) :
    chebCubicSlope 10 u₀ x ≠ 0 := by
  have hge := deriv_cubicBenchmark_ge (u₀ x)
  rw [deriv_cubicBenchmark] at hge; rw [chebCubicSlope_apply]; linarith

/-- Continuous sign multiplier $\mathrm{sign}(\Phi'(u_0)) \in C([a, b], \mathbb{R})$ for
$\Phi(u) = u + u^2 + 10 u^3$. -/
noncomputable def chebSignSlopeTen {a b : ℝ} (u₀ : C(Icc a b, ℝ)) : C(Icc a b, ℝ) where
  toFun x := Real.sign (chebCubicSlope 10 u₀ x)
  continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_sign_of_ne_zero (chebCubicSlope_ten_ne_zero u₀ x)).comp
      ((chebCubicSlope 10 u₀).continuousAt x)

@[simp, grind =]
theorem chebSignSlopeTen_apply {a b : ℝ} (u₀ : C(Icc a b, ℝ)) (x : Icc a b) :
    chebSignSlopeTen u₀ x = Real.sign (chebCubicSlope 10 u₀ x) := by rfl

/-- One step of the function-space explicit $L$-scheme
$u_1 = u_0 - \mathrm{sign}(\Phi'(u_0)) \Phi(u_0) / L$ on $C([a, b], \mathbb{R})$. -/
noncomputable def chebExplicitLStep {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  u₀ - (L⁻¹ : ℝ) • (chebSignSlopeTen u₀ * chebCubicOp 10 u₀)

theorem chebExplicitLStep_def {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) :
    chebExplicitLStep L u₀ = u₀ - (L⁻¹ : ℝ) • (chebSignSlopeTen u₀ * chebCubicOp 10 u₀) := by rfl

@[simp, grind =]
theorem chebExplicitLStep_apply {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) (x : Icc a b) :
    chebExplicitLStep L u₀ x =
      u₀ x - Real.sign (chebCubicSlope 10 u₀ x) * (chebCubicOp 10 u₀ x) / L := by
  simp [chebExplicitLStep, div_eq_inv_mul, mul_assoc]

/-- Pointwise agreement between `chebExplicitLStep` and `scalarExplicitLMap cubicBenchmark`. -/
theorem chebExplicitLStep_apply_eq_scalar {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) (x : Icc a b) :
    chebExplicitLStep L u₀ x = scalarExplicitLMap cubicBenchmark L (u₀ x) := by
  rw [chebExplicitLStep_apply, scalarExplicitLMap_apply, chebCubicOp_apply, ← cubicBenchmark_def,
    deriv_cubicBenchmark, chebCubicSlope_apply,
    show 3 * 10 * (u₀ x) ^ 2 + 2 * u₀ x + 1 = 1 + 2 * u₀ x + 30 * (u₀ x) ^ 2 by ring]
  ring

/-- Iterates of the function-space explicit $L$-scheme on $C([a, b], \mathbb{R})$. -/
noncomputable def chebExplicitLIter {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) (k : ℕ) :
    C(Icc a b, ℝ) := (chebExplicitLStep L)^[k] u₀

theorem chebExplicitLIter_def {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) :
    chebExplicitLIter L u₀ = fun k ↦ (chebExplicitLStep L)^[k] u₀ := by rfl

@[simp, grind =]
theorem chebExplicitLIter_zero {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) :
    chebExplicitLIter L u₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem chebExplicitLIter_succ {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) (k : ℕ) :
    chebExplicitLIter L u₀ (k + 1) = chebExplicitLStep L (chebExplicitLIter L u₀ k) := by
  rw [chebExplicitLIter, Function.iterate_succ_apply', chebExplicitLIter]

/-- Supremum-norm Q-linear convergence to $0$ of the function-space explicit $L$-scheme with
$L = 200$ for every $u_0 \in C([a, b], \mathbb{R})$ with $\|u_0\| \le 5$. -/
theorem chebExplicitLIter_converges_of_norm_le_five {a b : ℝ} {u₀ : C(Icc a b, ℝ)}
    (hu₀ : ‖u₀‖ ≤ 5) :
    (∀ k : ℕ, ‖chebExplicitLIter 200 u₀ (k + 1)‖ ≤
      (7961 / 8000) * ‖chebExplicitLIter 200 u₀ k‖) ∧
      Tendsto (chebExplicitLIter 200 u₀) atTop (𝓝 0) := by
  have hstep_bound : ∀ u : C(Icc a b, ℝ), ‖u‖ ≤ 5 →
      ‖chebExplicitLStep 200 u‖ ≤ (7961 / 8000) * ‖u‖ := by
    intro u hu
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have hux : |u x| ≤ 5 := (u.norm_coe_le_norm x).trans hu
    have hpos : 0 < chebCubicSlope 10 u x := by
      have hge := deriv_cubicBenchmark_ge (u x)
      rw [deriv_cubicBenchmark] at hge; rw [chebCubicSlope_apply]; linarith
    have hval : chebExplicitLStep 200 u x = u x * (1 - (1 + u x + 10 * (u x) ^ 2) / 200) := by
      rw [chebExplicitLStep_apply, Real.sign_of_pos hpos, chebCubicOp_apply, cubicPoly_apply]; ring
    rw [Real.norm_eq_abs, hval, abs_mul, mul_comm]
    have hsec_low : 39 / 40 ≤ 1 + u x + 10 * (u x) ^ 2 := cubicBenchmark_secant_ge (u x)
    have hsec_high : 1 + u x + 10 * (u x) ^ 2 ≤ 256 := by
      rw [abs_le] at hux; nlinarith [hux.1, hux.2]
    have habs_fac : |1 - (1 + u x + 10 * (u x) ^ 2) / 200| ≤ 7961 / 8000 := by
      rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul_of_nonneg_right habs_fac (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) (by norm_num))
  have hiter_le5 : ∀ k : ℕ, ‖chebExplicitLIter 200 u₀ k‖ ≤ 5 := by
    intro k; induction k with
    | zero => simpa using hu₀
    | succ k ih =>
      rw [chebExplicitLIter_succ]
      exact (hstep_bound _ ih).trans (by linarith [norm_nonneg (chebExplicitLIter 200 u₀ k)])
  have hstep : ∀ k : ℕ, ‖chebExplicitLIter 200 u₀ (k + 1)‖ ≤
      (7961 / 8000) * ‖chebExplicitLIter 200 u₀ k‖ := by
    intro k; rw [chebExplicitLIter_succ]
    exact hstep_bound (chebExplicitLIter 200 u₀ k) (hiter_le5 k)
  exact ⟨hstep, tendsto_of_dist_step_bound (q := 7961 / 8000) (by norm_num) (by norm_num)
    fun k ↦ by simpa only [dist_zero_right] using hstep k⟩

/-- The non-constant benchmark initial iterate $u_0(x) = 5 \sin(\pi x / 2)$ on $[-1, 1]$. -/
noncomputable def chebInitialSin : C(Icc (-1 : ℝ) 1, ℝ) where
  toFun x := 5 * Real.sin (Real.pi * (x : ℝ) / 2)
  continuous_toFun := by fun_prop

theorem chebInitialSin_def :
    (chebInitialSin : Icc (-1 : ℝ) 1 → ℝ) =
      fun x : Icc (-1 : ℝ) 1 ↦ 5 * Real.sin (Real.pi * (x : ℝ) / 2) := by rfl

@[simp, grind =]
theorem chebInitialSin_apply (x : Icc (-1 : ℝ) 1) :
    chebInitialSin x = 5 * Real.sin (Real.pi * (x : ℝ) / 2) := by rfl

/-- Exact supremum norm $\|u_0\| = 5$ of `chebInitialSin` on $[-1, 1]$. -/
@[simp]
theorem norm_chebInitialSin : ‖chebInitialSin‖ = 5 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (by norm_num)]
    intro x
    rw [Real.norm_eq_abs, chebInitialSin_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith [Real.abs_sin_le_one (Real.pi * (x : ℝ) / 2)]
  · let x₁ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    simpa [Real.norm_eq_abs, chebInitialSin_apply, x₁] using chebInitialSin.norm_coe_le_norm x₁

/-- Convergence of the explicit $L$-scheme with $L = 200$ from `chebInitialSin` on $[-1, 1]$. -/
theorem chebExplicitLIter_twoHundred_initialSin_converges :
    (∀ k : ℕ, ‖chebExplicitLIter 200 chebInitialSin (k + 1)‖ ≤
      (7961 / 8000) * ‖chebExplicitLIter 200 chebInitialSin k‖) ∧
      Tendsto (chebExplicitLIter 200 chebInitialSin) atTop (𝓝 0) :=
  chebExplicitLIter_converges_of_norm_le_five norm_chebInitialSin.le

/-- Divergence of the explicit $L$-scheme on `chebInitialSin` when $L = 5$:
$\|u_k\| \ge 5 \cdot 6^k$. -/
theorem chebExplicitLIter_five_initialSin_diverges :
    (∀ k : ℕ, 5 * (6 : ℝ) ^ k ≤ ‖chebExplicitLIter 5 chebInitialSin k‖) ∧
      ¬ Tendsto (chebExplicitLIter 5 chebInitialSin) atTop (𝓝 0) := by
  let x₁ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have hend : ∀ k : ℕ, 5 * (6 : ℝ) ^ k ≤ |chebExplicitLIter 5 chebInitialSin k x₁| := by
    intro k; induction k with
    | zero => simp [x₁, chebInitialSin_apply]
    | succ k ih =>
      let y : ℝ := chebExplicitLIter 5 chebInitialSin k x₁
      have hy_ge2 : 2 ≤ |y| := by
        have h1 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num); dsimp [y]; linarith
      have hpos : 0 < chebCubicSlope 10 (chebExplicitLIter 5 chebInitialSin k) x₁ := by
        have hge := deriv_cubicBenchmark_ge y
        rw [deriv_cubicBenchmark] at hge; rw [chebCubicSlope_apply]; dsimp [y] at hge; linarith
      have hval : chebExplicitLIter 5 chebInitialSin (k + 1) x₁ =
          y * (1 - (1 + y + 10 * y ^ 2) / 5) := by
        rw [chebExplicitLIter_succ, chebExplicitLStep_apply, Real.sign_of_pos hpos,
          chebCubicOp_apply, cubicPoly_apply]; dsimp [y]; ring
      have hsec_ge : 35 ≤ 1 + y + 10 * y ^ 2 := by
        rcases le_abs.mp hy_ge2 with hy2 | hy2 <;> nlinarith
      have hfac_ge : 6 ≤ |1 - (1 + y + 10 * y ^ 2) / 5| := le_abs.mpr (Or.inr (by linarith))
      rw [hval, abs_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hfac_ge (by norm_num) (abs_nonneg y)
  have hnorm_ge : ∀ k : ℕ, 5 * (6 : ℝ) ^ k ≤ ‖chebExplicitLIter 5 chebInitialSin k‖ :=
    fun k ↦ (hend k).trans ((chebExplicitLIter 5 chebInitialSin k).norm_coe_le_norm x₁)
  refine ⟨hnorm_ge, fun htend ↦ ?_⟩
  have hnorm0 := tendsto_zero_iff_norm_tendsto_zero.mp htend
  have hge5 : ∀ k : ℕ, (5 : ℝ) ≤ ‖chebExplicitLIter 5 chebInitialSin k‖ := fun k ↦ by
    linarith [hnorm_ge k, (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 6) : 1 ≤ (6 : ℝ) ^ k)]
  linarith [ge_of_tendsto' hnorm0 hge5]

/-- Linearized residual operator
$A_{L, u_0}(u) = L(u - u_0) + \mathrm{sign}(\Phi'(u_0))(u + u_0 u + 10 u_0^2 u)$ of the implicit
$L$-scheme on $C([a, b], \mathbb{R})$. -/
noncomputable def chebImplicitLResidual {a b : ℝ} (L : ℝ) (u₀ u : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) :=
  L • (u - u₀) + chebSignSlopeTen u₀ * (u + u₀ * u + (10 : ℝ) • (u₀ ^ 2 * u))

@[simp, grind =]
theorem chebImplicitLResidual_apply {a b : ℝ} (L : ℝ) (u₀ u : C(Icc a b, ℝ)) (x : Icc a b) :
    chebImplicitLResidual L u₀ u x =
      L * (u x - u₀ x) +
        Real.sign (chebCubicSlope 10 u₀ x) * (u x + u₀ x * u x + 10 * (u₀ x) ^ 2 * u x) := by
  simp [chebImplicitLResidual, mul_assoc]

/-- Scalar implicit $L$-scheme update for `cubicBenchmark`. -/
noncomputable def scalarImplicitLBenchmarkMap (L y : ℝ) : ℝ :=
  L * y / (L + Real.sign (deriv cubicBenchmark y) * (1 + y + 10 * y ^ 2))

theorem scalarImplicitLBenchmarkMap_def (L : ℝ) :
    scalarImplicitLBenchmarkMap L =
      fun y ↦ L * y / (L + Real.sign (deriv cubicBenchmark y) * (1 + y + 10 * y ^ 2)) := by rfl

@[simp, grind =]
theorem scalarImplicitLBenchmarkMap_apply (L y : ℝ) :
    scalarImplicitLBenchmarkMap L y =
      L * y / (L + Real.sign (deriv cubicBenchmark y) * (1 + y + 10 * y ^ 2)) := by rfl

/-- Iterates of `scalarImplicitLBenchmarkMap`. -/
noncomputable def scalarImplicitLBenchmarkIter (L y₀ : ℝ) (k : ℕ) : ℝ :=
  (scalarImplicitLBenchmarkMap L)^[k] y₀

@[simp, grind =]
theorem scalarImplicitLBenchmarkIter_zero (L y₀ : ℝ) :
    scalarImplicitLBenchmarkIter L y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem scalarImplicitLBenchmarkIter_succ (L y₀ : ℝ) (k : ℕ) :
    scalarImplicitLBenchmarkIter L y₀ (k + 1) =
      scalarImplicitLBenchmarkMap L (scalarImplicitLBenchmarkIter L y₀ k) := by
  rw [scalarImplicitLBenchmarkIter, Function.iterate_succ_apply', scalarImplicitLBenchmarkIter]

private noncomputable def chebImplicitLDenom {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) :=
  ContinuousMap.const (Icc a b) L + chebSignSlopeTen u₀ * (1 + u₀ + (10 : ℝ) • u₀ ^ 2)

private theorem chebImplicitLDenom_ge {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) (x : Icc a b) :
    L + 39 / 40 ≤ chebImplicitLDenom L u₀ x := by
  have hpos : 0 < chebCubicSlope 10 u₀ x := by
    have hge := deriv_cubicBenchmark_ge (u₀ x)
    rw [deriv_cubicBenchmark] at hge; rw [chebCubicSlope_apply]; linarith
  simp only [chebImplicitLDenom, ContinuousMap.add_apply, ContinuousMap.const_apply,
    ContinuousMap.mul_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
    ContinuousMap.pow_apply, smul_eq_mul, chebSignSlopeTen_apply, Real.sign_of_pos hpos, one_mul]
  linarith [cubicBenchmark_secant_ge (u₀ x)]

/-- One step of the function-space implicit $L$-scheme on $C([a, b], \mathbb{R})$. -/
noncomputable def chebImplicitLStep {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  (L • u₀) * Ring.inverse (chebImplicitLDenom L u₀)

theorem chebImplicitLStep_def {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) :
    chebImplicitLStep L u₀ =
      (L • u₀) * Ring.inverse (ContinuousMap.const (Icc a b) L +
        chebSignSlopeTen u₀ * (1 + u₀ + (10 : ℝ) • u₀ ^ 2)) := by rfl

private theorem ringInverse_apply_of_forall_ne_zero {a b : ℝ} {f : C(Icc a b, ℝ)}
    (hf : ∀ x : Icc a b, f x ≠ 0) (x : Icc a b) : Ring.inverse f x = (f x)⁻¹ := by
  have hmul := Ring.mul_inverse_cancel f ((ContinuousMap.isUnit_iff_forall_ne_zero f).mpr hf)
  exact eq_inv_of_mul_eq_one_right congr($hmul x)

/-- Pointwise formula for `chebImplicitLStep` when $L > -39/40$ (in particular all $L \ge 0$). -/
theorem chebImplicitLStep_apply_of_gt {a b : ℝ} {L : ℝ} (hL : -39 / 40 < L)
    (u₀ : C(Icc a b, ℝ)) (x : Icc a b) :
    chebImplicitLStep L u₀ x = scalarImplicitLBenchmarkMap L (u₀ x) := by
  have hne : ∀ y : Icc a b, chebImplicitLDenom L u₀ y ≠ 0 :=
    fun y ↦ by linarith [chebImplicitLDenom_ge L u₀ y]
  rw [chebImplicitLStep, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ringInverse_apply_of_forall_ne_zero hne x, ← div_eq_mul_inv, scalarImplicitLBenchmarkMap_apply]
  simp only [chebImplicitLDenom, ContinuousMap.add_apply, ContinuousMap.const_apply,
    ContinuousMap.mul_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
    ContinuousMap.pow_apply, smul_eq_mul, chebSignSlopeTen_apply, deriv_cubicBenchmark,
    chebCubicSlope_apply]
  rw [show 3 * 10 * (u₀ x) ^ 2 + 2 * u₀ x + 1 = 1 + 2 * u₀ x + 30 * (u₀ x) ^ 2 by ring]

/-- For every $L > 0$, `chebImplicitLStep L u₀` is the unique solution $u \in C([a, b], \mathbb{R})$
of `chebImplicitLResidual L u₀ u = 0`. -/
theorem chebImplicitLResidual_eq_zero_iff {a b : ℝ} {L : ℝ} (hL : 0 < L)
    (u₀ u : C(Icc a b, ℝ)) :
    chebImplicitLResidual L u₀ u = 0 ↔ u = chebImplicitLStep L u₀ := by
  have hunit : IsUnit (chebImplicitLDenom L u₀) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun x ↦ by
      linarith [chebImplicitLDenom_ge L u₀ x]
  have hres_eq : chebImplicitLResidual L u₀ u = chebImplicitLDenom L u₀ * u - L • u₀ := by
    ext x
    simp [chebImplicitLResidual_apply, chebImplicitLDenom]
    ring
  rw [hres_eq, sub_eq_zero, chebImplicitLStep]
  refine ⟨fun h ↦ ?_, ?_⟩
  · calc u = (Ring.inverse (chebImplicitLDenom L u₀) * chebImplicitLDenom L u₀) * u := by
          rw [Ring.inverse_mul_cancel _ hunit, one_mul]
      _ = Ring.inverse (chebImplicitLDenom L u₀) * (chebImplicitLDenom L u₀ * u) := mul_assoc _ _ _
      _ = (L • u₀) * Ring.inverse (chebImplicitLDenom L u₀) := by rw [h, mul_comm]
  · rintro rfl
    calc chebImplicitLDenom L u₀ * ((L • u₀) * Ring.inverse (chebImplicitLDenom L u₀))
        = (chebImplicitLDenom L u₀ * Ring.inverse (chebImplicitLDenom L u₀)) * (L • u₀) := by ring
      _ = L • u₀ := by rw [Ring.mul_inverse_cancel _ hunit, one_mul]

/-- Iterates of the function-space implicit $L$-scheme on $C([a, b], \mathbb{R})$. -/
noncomputable def chebImplicitLIter {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) (k : ℕ) :
    C(Icc a b, ℝ) := (chebImplicitLStep L)^[k] u₀

theorem chebImplicitLIter_def {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) :
    chebImplicitLIter L u₀ = fun k ↦ (chebImplicitLStep L)^[k] u₀ := by rfl

@[simp, grind =]
theorem chebImplicitLIter_zero {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) :
    chebImplicitLIter L u₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem chebImplicitLIter_succ {a b : ℝ} (L : ℝ) (u₀ : C(Icc a b, ℝ)) (k : ℕ) :
    chebImplicitLIter L u₀ (k + 1) = chebImplicitLStep L (chebImplicitLIter L u₀ k) := by
  rw [chebImplicitLIter, Function.iterate_succ_apply', chebImplicitLIter]

/-- Unconditional global Q-linear convergence on $C([a, b], \mathbb{R})$ of the implicit $L$-scheme
for every $L > 0$ and every $u_0 \in C([a, b], \mathbb{R})$, with rate $L / (L + 39 / 40) < 1$. -/
theorem chebImplicitLIter_global_convergence {a b : ℝ} {L : ℝ} (hL : 0 < L)
    (u₀ : C(Icc a b, ℝ)) :
    0 < L / (L + 39 / 40) ∧
      L / (L + 39 / 40) < 1 ∧
      (∀ k : ℕ, ‖chebImplicitLIter L u₀ (k + 1)‖ ≤
        (L / (L + 39 / 40)) * ‖chebImplicitLIter L u₀ k‖) ∧
      Tendsto (chebImplicitLIter L u₀) atTop (𝓝 0) := by
  let q : ℝ := L / (L + 39 / 40)
  have hden_pos : 0 < L + 39 / 40 := by linarith
  have hq_pos : 0 < q := div_pos hL hden_pos
  have hq_lt1 : q < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hL_gt : -39 / 40 < L := by linarith
  have hstep_bound : ∀ u : C(Icc a b, ℝ), ‖chebImplicitLStep L u‖ ≤ q * ‖u‖ := by
    intro u
    rw [ContinuousMap.norm_le _ (mul_nonneg hq_pos.le (norm_nonneg u))]
    intro x
    rw [chebImplicitLStep_apply_of_gt hL_gt u x, scalarImplicitLBenchmarkMap_apply,
      Real.sign_of_pos (deriv_cubicBenchmark_pos (u x)), one_mul, Real.norm_eq_abs, abs_div,
      abs_mul, abs_of_pos hL]
    have hsec : L + 39 / 40 ≤ L + (1 + u x + 10 * (u x) ^ 2) := by
      linarith [cubicBenchmark_secant_ge (u x)]
    have hden_x_pos : 0 < L + (1 + u x + 10 * (u x) ^ 2) := lt_of_lt_of_le hden_pos hsec
    rw [abs_of_pos hden_x_pos, div_le_iff₀ hden_x_pos]
    have h1 : L * |u x| ≤ L * ‖u‖ := mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) hL.le
    have h2 : q * ‖u‖ * (L + 39 / 40) = L * ‖u‖ := by dsimp [q]; field_simp [hden_pos.ne']
    have h3 : q * ‖u‖ * (L + 39 / 40) ≤ q * ‖u‖ * (L + (1 + u x + 10 * (u x) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsec (mul_nonneg hq_pos.le (norm_nonneg u))
    linarith
  have hstep : ∀ k : ℕ, ‖chebImplicitLIter L u₀ (k + 1)‖ ≤ q * ‖chebImplicitLIter L u₀ k‖ := by
    intro k; rw [chebImplicitLIter_succ]; exact hstep_bound (chebImplicitLIter L u₀ k)
  exact ⟨hq_pos, hq_lt1, hstep, tendsto_of_dist_step_bound hq_pos.le hq_lt1
    fun k ↦ by simpa only [dist_zero_right] using hstep k⟩

/-- Convergence of the implicit $L$-scheme for $L = 5$ and `chebInitialSin` (rate $200 / 239$). -/
theorem chebImplicitLIter_five_initialSin_converges :
    (∀ k : ℕ, ‖chebImplicitLIter 5 chebInitialSin (k + 1)‖ ≤
      (200 / 239) * ‖chebImplicitLIter 5 chebInitialSin k‖) ∧
      Tendsto (chebImplicitLIter 5 chebInitialSin) atTop (𝓝 0) := by
  have h := chebImplicitLIter_global_convergence (by norm_num : (0 : ℝ) < 5) chebInitialSin
  have hq : (5 : ℝ) / (5 + 39 / 40) = 200 / 239 := by norm_num
  exact ⟨fun k ↦ hq ▸ h.2.2.1 k, h.2.2.2⟩

/-! ### Newton–Fréchet Iteration in $C([a, b], \mathbb{R})$ -/

private noncomputable def chebCubicSlopeTenInv {a b : ℝ} (u : C(Icc a b, ℝ)) : C(Icc a b, ℝ) where
  toFun x := (chebCubicSlope 10 u x)⁻¹
  continuous_toFun := (chebCubicSlope 10 u).continuous.inv₀ (chebCubicSlope_ten_ne_zero u)

/-- Invertibility of $\Phi'(u)$ as a continuous linear equivalence on $C([a, b], \mathbb{R})$. -/
noncomputable def chebCubicFDerivEquiv {a b : ℝ} (u : C(Icc a b, ℝ)) :
    C(Icc a b, ℝ) ≃L[ℝ] C(Icc a b, ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (chebCubicFDeriv 10 u)
    (ContinuousLinearMap.mul ℝ C(Icc a b, ℝ) (chebCubicSlopeTenInv u))
    (fun v ↦ by
      ext x
      change (chebCubicSlope 10 u x)⁻¹ * (chebCubicSlope 10 u x * v x) = v x
      exact inv_mul_cancel_left₀ (chebCubicSlope_ten_ne_zero u x) (v x))
    (fun v ↦ by
      ext x
      change chebCubicSlope 10 u x * ((chebCubicSlope 10 u x)⁻¹ * v x) = v x
      exact mul_inv_cancel_left₀ (chebCubicSlope_ten_ne_zero u x) (v x))

@[simp, grind =]
theorem chebCubicFDerivEquiv_apply {a b : ℝ} (u v : C(Icc a b, ℝ)) :
    chebCubicFDerivEquiv u v = chebCubicFDeriv 10 u v := by rfl

@[simp, grind =]
theorem chebCubicFDerivEquiv_symm_apply_apply {a b : ℝ} (u w : C(Icc a b, ℝ)) (x : Icc a b) :
    (chebCubicFDerivEquiv u).symm w x = (chebCubicSlope 10 u x)⁻¹ * w x := by rfl

/-- One Banach-space Newton–Fréchet step $u_{k+1} = u_k - \Phi'(u_k)^{-1} \Phi(u_k)$ on
$C([a, b], \mathbb{R})$ for $\Phi(u) = u + u^2 + 10 u^3$. -/
noncomputable def chebNewtonStep {a b : ℝ} (u : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  u - (chebCubicFDerivEquiv u).symm (chebCubicOp 10 u)

theorem chebNewtonStep_def {a b : ℝ} (u : C(Icc a b, ℝ)) :
    chebNewtonStep u = u - (chebCubicFDerivEquiv u).symm (chebCubicOp 10 u) := by rfl

/-- Characterization of the Newton–Fréchet update via $\Phi'(u) v + \Phi(u) = 0$. -/
theorem chebCubicFDeriv_add_eq_zero_iff {a b : ℝ} (u v : C(Icc a b, ℝ)) :
    chebCubicFDeriv 10 u v + chebCubicOp 10 u = 0 ↔ u + v = chebNewtonStep u := by
  rw [add_eq_zero_iff_eq_neg, ← chebCubicFDerivEquiv_apply]
  refine ⟨fun hv ↦ ?_, fun huv ↦ ?_⟩
  · have hv' : v = -(chebCubicFDerivEquiv u).symm (chebCubicOp 10 u) := by
      have h1 := congr_arg (chebCubicFDerivEquiv u).symm hv
      rwa [ContinuousLinearEquiv.symm_apply_apply, map_neg] at h1
    rw [hv', chebNewtonStep_def, sub_eq_add_neg]
  · rw [chebNewtonStep_def, sub_eq_add_neg] at huv
    rw [add_left_cancel huv, map_neg, ContinuousLinearEquiv.apply_symm_apply]

/-- Pointwise agreement between `chebNewtonStep` and `scalarNewtonMap cubicBenchmark`. -/
@[simp, grind =]
theorem chebNewtonStep_apply {a b : ℝ} (u : C(Icc a b, ℝ)) (x : Icc a b) :
    chebNewtonStep u x = scalarNewtonMap cubicBenchmark (u x) := by
  rw [chebNewtonStep_def, ContinuousMap.sub_apply, chebCubicFDerivEquiv_symm_apply_apply,
    chebCubicOp_apply, ← cubicBenchmark_def, scalarNewtonMap_apply, deriv_cubicBenchmark,
    chebCubicSlope_apply]; ring

/-- Iterates of the Banach-space Newton–Fréchet method on $C([a, b], \mathbb{R})$. -/
noncomputable def chebNewtonIter {a b : ℝ} (u₀ : C(Icc a b, ℝ)) (k : ℕ) : C(Icc a b, ℝ) :=
  chebNewtonStep^[k] u₀

theorem chebNewtonIter_def {a b : ℝ} (u₀ : C(Icc a b, ℝ)) :
    chebNewtonIter u₀ = fun k ↦ chebNewtonStep^[k] u₀ := by rfl

@[simp, grind =]
theorem chebNewtonIter_zero {a b : ℝ} (u₀ : C(Icc a b, ℝ)) : chebNewtonIter u₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem chebNewtonIter_succ {a b : ℝ} (u₀ : C(Icc a b, ℝ)) (k : ℕ) :
    chebNewtonIter u₀ (k + 1) = chebNewtonStep (chebNewtonIter u₀ k) := by
  rw [chebNewtonIter, Function.iterate_succ_apply', chebNewtonIter]

/-- Unconditional global and Q-quadratic supremum-norm convergence of the Banach-space
Newton–Fréchet iteration on $C([a, b], \mathbb{R})$ from every $u_0 \in C([a, b], \mathbb{R})$. -/
theorem chebNewtonIter_global_quadratic_convergence {a b : ℝ} (u₀ : C(Icc a b, ℝ)) :
    (∀ k : ℕ, ‖chebNewtonIter u₀ (k + 1)‖ ≤ (4 / 5) * ‖chebNewtonIter u₀ k‖) ∧
      (∀ k : ℕ, ‖chebNewtonIter u₀ (k + 1)‖ ≤
        ((30 / 29) * (1 + 20 * ‖u₀‖)) * ‖chebNewtonIter u₀ k‖ ^ 2) ∧
      Tendsto (chebNewtonIter u₀) atTop (𝓝 0) := by
  have hstep_lin : ∀ u : C(Icc a b, ℝ), ‖chebNewtonStep u‖ ≤ (4 / 5) * ‖u‖ := by
    intro u; rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    rw [Real.norm_eq_abs, chebNewtonStep_apply]
    exact (abs_scalarNewtonMap_cubicBenchmark_bounds (u x)).1.trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) (by norm_num))
  have hstep_quad : ∀ u : C(Icc a b, ℝ),
      ‖chebNewtonStep u‖ ≤ ((30 / 29) * (1 + 20 * ‖u‖)) * ‖u‖ ^ 2 := by
    intro u; rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    rw [Real.norm_eq_abs, chebNewtonStep_apply]
    have hux : |u x| ≤ ‖u‖ := u.norm_coe_le_norm x
    exact (abs_scalarNewtonMap_cubicBenchmark_bounds (u x)).2.trans (by gcongr)
  have hstep : ∀ k : ℕ, ‖chebNewtonIter u₀ (k + 1)‖ ≤ (4 / 5) * ‖chebNewtonIter u₀ k‖ := by
    intro k; rw [chebNewtonIter_succ]; exact hstep_lin (chebNewtonIter u₀ k)
  have hle_u0 : ∀ k : ℕ, ‖chebNewtonIter u₀ k‖ ≤ ‖u₀‖ := by
    intro k; induction k with
    | zero => simp
    | succ k ih => exact (hstep k).trans (by linarith [norm_nonneg u₀])
  refine ⟨hstep, fun k ↦ ?_, tendsto_of_dist_step_bound (q := 4 / 5) (by norm_num) (by norm_num)
    fun k ↦ by simpa only [dist_zero_right] using hstep k⟩
  rw [chebNewtonIter_succ]
  have hk := hle_u0 k
  exact (hstep_quad (chebNewtonIter u₀ k)).trans (by gcongr)

/-- Quadratic supremum-norm convergence of Newton–Fréchet from `chebInitialSin` ($\|u_0\| = 5$). -/
theorem chebNewtonIter_initialSin_converges :
    (∀ k : ℕ, ‖chebNewtonIter chebInitialSin (k + 1)‖ ≤
      (3030 / 29) * ‖chebNewtonIter chebInitialSin k‖ ^ 2) ∧
      Tendsto (chebNewtonIter chebInitialSin) atTop (𝓝 0) := by
  have h := chebNewtonIter_global_quadratic_convergence chebInitialSin
  have hc : (30 / 29 : ℝ) * (1 + 20 * ‖chebInitialSin‖) = 3030 / 29 := by
    rw [norm_chebInitialSin]; norm_num
  exact ⟨fun k ↦ hc ▸ h.2.1 k, h.2.2⟩

/-! ### Exact Reduction on Constant Initial Functions -/

/-- On constant functions $u_0 \equiv c$, `chebExplicitLStep` reduces to `scalarExplicitLMap`. -/
@[simp, grind =]
theorem chebExplicitLStep_const {a b : ℝ} (L c : ℝ) :
    chebExplicitLStep L (ContinuousMap.const (Icc a b) c) =
      ContinuousMap.const (Icc a b) (scalarExplicitLMap cubicBenchmark L c) := by
  ext x; rw [chebExplicitLStep_apply_eq_scalar]; rfl

@[simp, grind =]
theorem chebExplicitLIter_const {a b : ℝ} (L c : ℝ) (k : ℕ) :
    chebExplicitLIter L (ContinuousMap.const (Icc a b) c) k =
      ContinuousMap.const (Icc a b) (scalarExplicitLIter cubicBenchmark L c k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [chebExplicitLIter_succ, ih, chebExplicitLStep_const, scalarExplicitLIter_succ]

/-- On constant functions $u_0 \equiv c$ ($L > -39/40$), `chebImplicitLStep` reduces to the scalar
implicit $L$-scheme. -/
theorem chebImplicitLStep_const {a b : ℝ} {L : ℝ} (hL : -39 / 40 < L) (c : ℝ) :
    chebImplicitLStep L (ContinuousMap.const (Icc a b) c) =
      ContinuousMap.const (Icc a b) (scalarImplicitLBenchmarkMap L c) := by
  ext x; rw [chebImplicitLStep_apply_of_gt hL]; rfl

/-- On constant initial profiles $u_0 \equiv c$ ($L > -39/40$), `chebImplicitLIter` reduces at
every iterate $k$ to the scalar implicit $L$-scheme `scalarImplicitLBenchmarkIter`. -/
theorem chebImplicitLIter_const {a b : ℝ} {L : ℝ} (hL : -39 / 40 < L) (c : ℝ) (k : ℕ) :
    chebImplicitLIter L (ContinuousMap.const (Icc a b) c) k =
      ContinuousMap.const (Icc a b) (scalarImplicitLBenchmarkIter L c k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [chebImplicitLIter_succ, ih, chebImplicitLStep_const hL, scalarImplicitLBenchmarkIter_succ]

/-- On constant functions $u_0 \equiv c$, `chebNewtonStep` reduces to `scalarNewtonMap`. -/
@[simp, grind =]
theorem chebNewtonStep_const {a b : ℝ} (c : ℝ) :
    chebNewtonStep (ContinuousMap.const (Icc a b) c) =
      ContinuousMap.const (Icc a b) (scalarNewtonMap cubicBenchmark c) := by
  ext x; simp

@[simp, grind =]
theorem chebNewtonIter_const {a b : ℝ} (c : ℝ) (k : ℕ) :
    chebNewtonIter (ContinuousMap.const (Icc a b) c) k =
      ContinuousMap.const (Icc a b) (scalarNewtonIter cubicBenchmark c k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [chebNewtonIter_succ, ih, chebNewtonStep_const, scalarNewtonIter_succ]

end Papers.arxiv_2606_18118

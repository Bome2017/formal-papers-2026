module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A fixed-point iteration
   method for the number Pi with arbitrary odd order of convergence based on the sine function",
   arXiv:2603.15680 (v1), https://arxiv.org/abs/2603.15680. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15680.Derivatives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Convergence and Exact Odd Order of Convergence for the Sine Fixed-Point Method

Formalizes the local Banach contraction argument, Taylor–Lagrange remainder expansion around $\pi$,
and exact $(2P + 1)$-st order of convergence for the sine-based fixed-point iteration
$x_{n+1} = S_P(x_n)$ ($P \ge 1$).

## Main declarations

- `Papers.arxiv_2603_15680.banach_fixedPoint_Icc`: one-dimensional $C^1$ Banach fixed-point
  theorem on a nonempty closed interval $[a, b] \subseteq \mathbb{R}$.
- `Papers.arxiv_2603_15680.fixedPointFun_sub_pi_eq_lagrange`: Taylor–Lagrange remainder identity
  $S_P(x) - \pi = \frac{S_P^{(2P+1)}(\xi)}{(2P+1)!}(x - \pi)^{2P+1}$ for $\xi$ strictly between
  $\pi$ and $x$.
- `Papers.arxiv_2603_15680.iterate_fixedPointFun_tendsto_pi`: local convergence
  $S_P^{[n]}(x_0) \to \pi$ for $|x_0 - \pi| \le \delta$.
- `Papers.arxiv_2603_15680.iterate_fixedPointFun_order_of_convergence`: exact order of
  convergence $2P + 1$ with positive asymptotic error constant
  $\frac{1}{(2P+1)!}\left(\prod_{\ell=1}^{P}(2\ell - 1)\right)^2$ for $x_0 \ne \pi$.
- `Papers.arxiv_2603_15680.mainTheorem`: complete statement combining parts (a), (b), and (c)
  of the main theorem.

## Source correspondence

Formalizes Section 1 (part (c) and the complete Main Theorem), Section 2.3 (1D $C^1$ Banach
fixed-point theorem on a closed interval and local contraction around $\pi$), and Section 2.4
(Taylor–Lagrange expansion and asymptotic order of convergence $2P + 1$) of Alois Schiessl,
*A fixed-point iteration method for the number Pi with arbitrary odd order of convergence based
on the sine function* (`arXiv:2603.15680v1`).
-/

public section

namespace Papers.arxiv_2603_15680

open Filter Set Topology

/-- One-dimensional $C^1$ Banach fixed-point theorem on a nonempty closed interval
$U = [a, b] \subseteq \mathbb{R}$: if $F(U) \subseteq U$ and $|F'(x)| \le L < 1$ on $U$,
then $F$ has a unique fixed point $x^* \in U$ and $F^{[n]}(x_0) \to x^*$ for every $x_0 \in U$. -/
theorem banach_fixedPoint_Icc {a b L : ℝ} (hab : a ≤ b) (hL0 : 0 < L) (hL1 : L < 1)
    {F : ℝ → ℝ} (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x)
    (hmaps : Set.MapsTo F (Set.Icc a b) (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b, |deriv F x| ≤ L) :
    (∃! xStar ∈ Set.Icc a b, Function.IsFixedPt F xStar) ∧
      ∀ x₀ ∈ Set.Icc a b, ∃ xStar ∈ Set.Icc a b,
        Function.IsFixedPt F xStar ∧
          Filter.Tendsto (fun n : ℕ => F^[n] x₀) Filter.atTop (nhds xStar) ∧
          ∀ n : ℕ, |F^[n] x₀ - xStar| ≤ L ^ n * |x₀ - xStar| := by
  let K : NNReal := ⟨L, le_of_lt hL0⟩
  have hK1 : K < 1 := by exact_mod_cast hL1
  have hlipOn : LipschitzOnWith K F (Set.Icc a b) := by
    refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le hdiff (fun x hx => ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact hderiv x hx
  have hcontr : ContractingWith K (hmaps.restrict F (Set.Icc a b) (Set.Icc a b)) := by
    refine ⟨hK1, fun x y => ?_⟩
    exact hlipOn x.2 y.2
  have hcomp : IsComplete (Set.Icc a b) := isClosed_Icc.isComplete
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  obtain ⟨x₀Star, hx₀Star_mem, hx₀Star_fix, _, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps ha_mem (edist_ne_top a (F a))
  have huniq : ∀ xStar ∈ Set.Icc a b, Function.IsFixedPt F xStar → xStar = x₀Star := by
    intro xStar hxStar_mem hxStar_fix
    have h1 : Function.IsFixedPt (hmaps.restrict F (Set.Icc a b) (Set.Icc a b))
        ⟨xStar, hxStar_mem⟩ := Subtype.ext hxStar_fix
    have h2 : Function.IsFixedPt (hmaps.restrict F (Set.Icc a b) (Set.Icc a b))
        ⟨x₀Star, hx₀Star_mem⟩ := Subtype.ext hx₀Star_fix
    exact congrArg Subtype.val (hcontr.fixedPoint_unique' h1 h2)
  refine ⟨⟨x₀Star, ⟨hx₀Star_mem, hx₀Star_fix⟩, fun y hy => huniq y hy.1 hy.2⟩, ?_⟩
  intro x₀ hx₀
  obtain ⟨xStar, hxStar_mem, hxStar_fix, htend, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps hx₀ (edist_ne_top x₀ (F x₀))
  refine ⟨xStar, hxStar_mem, hxStar_fix, htend, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem_n : F^[n] x₀ ∈ Set.Icc a b := hmaps.iterate n hx₀
    have hstep : |F (F^[n] x₀) - F xStar| ≤ L * |F^[n] x₀ - xStar| := by
      rw [← Real.dist_eq, ← Real.dist_eq]
      exact hlipOn.dist_le_mul (F^[n] x₀) hmem_n xStar hxStar_mem
    calc
      |F^[n + 1] x₀ - xStar| = |F (F^[n] x₀) - F xStar| := by
        rw [Function.iterate_succ_apply', hxStar_fix.eq]
      _ ≤ L * |F^[n] x₀ - xStar| := hstep
      _ ≤ L * (L ^ n * |x₀ - xStar|) :=
        mul_le_mul_of_nonneg_left ih (le_of_lt hL0)
      _ = L ^ (n + 1) * |x₀ - xStar| := by ring

/-- Counterexample showing that convexity (being an interval) cannot be dropped from
`banach_fixedPoint_Icc` (see `README.md#formalization-notes` §1): on the closed non-convex set
$U = \{0, 1\}$,
$F(x) = x^2(3 - 2x)$ maps $U$ into $U$ and satisfies $|F'(x)| = 0 \le 1/2$ for all $x \in U$,
yet $F$ has two distinct fixed points $0, 1 \in U$ and $F^{[n]}(1) = 1 \not\to 0$. -/
theorem banach_fixedPoint_nonconvex_counterexample :
    let U : Set ℝ := {0, 1}
    let F : ℝ → ℝ := fun x => x ^ 2 * (3 - 2 * x)
    IsClosed U ∧
      Set.MapsTo F U U ∧
      (∀ x ∈ U, |deriv F x| ≤ 1 / 2) ∧
      (0 ∈ U ∧ Function.IsFixedPt F 0) ∧
      (1 ∈ U ∧ Function.IsFixedPt F 1) ∧
      (∀ n : ℕ, F^[n] 1 = 1) := by
  dsimp only
  have hderiv : ∀ x : ℝ, deriv (fun y : ℝ => y ^ 2 * (3 - 2 * y)) x = 6 * x * (1 - x) := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
      · ext y; simp [sq]
      · simp; ring
    have h2 : HasDerivAt (fun y : ℝ => 3 - 2 * y) (-2) x := by
      simpa using ((hasDerivAt_const x (3 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2))
    convert (h1.mul h2).deriv using 1
    ring
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> norm_num
  · intro x hx
    rw [hderiv]
    rcases hx with rfl | rfl <;> norm_num
  · exact ⟨by simp, by unfold Function.IsFixedPt; norm_num⟩
  · exact ⟨by simp, by unfold Function.IsFixedPt; norm_num⟩
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      norm_num

/-- Taylor–Lagrange remainder identity around $\pi$ for $S_P$ ($P \ge 1$):
for every $x \ne \pi$, there exists $\xi$ strictly between $\pi$ and $x$ such that
$$S_P(x) - \pi = \frac{S_P^{(2P+1)}(\xi)}{(2P+1)!}(x - \pi)^{2P+1}.$$ -/
theorem fixedPointFun_sub_pi_eq_lagrange {P : ℕ} (hP : 1 ≤ P) {x : ℝ} (hx : x ≠ Real.pi) :
    ∃ ξ ∈ Set.uIoo Real.pi x,
      fixedPointFun P x - Real.pi =
        iteratedDeriv (2 * P + 1) (fixedPointFun P) ξ * (x - Real.pi) ^ (2 * P + 1) /
          (((2 * P + 1).factorial : ℝ)) := by
  have hne : Real.pi ≠ x := hx.symm
  have hcd : ContDiffOn ℝ ((2 * P + 1 : ℕ) : ℕ∞) (fixedPointFun P) (Set.uIcc Real.pi x) :=
    ((contDiff_fixedPointFun P).of_le le_top).contDiffOn
  obtain ⟨ξ, hξ_mem, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2 * P) hne hcd
  have htaylor : taylorWithinEval (fixedPointFun P) (2 * P) (Set.uIcc Real.pi x) Real.pi x =
      Real.pi := by
    rw [taylor_within_apply, Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range (2 * P),
        (((k + 1).factorial : ℝ)⁻¹ * (x - Real.pi) ^ (k + 1)) •
          iteratedDerivWithin (k + 1) (fixedPointFun P) (Set.uIcc Real.pi x) Real.pi = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hwithin :
          iteratedDerivWithin (k + 1) (fixedPointFun P) (Set.uIcc Real.pi x) Real.pi =
            iteratedDeriv (k + 1) (fixedPointFun P) Real.pi := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne)
            (((contDiff_fixedPointFun P).of_le le_top).contDiffAt) Set.left_mem_uIcc]
      rw [hwithin, iteratedDeriv_fixedPointFun_pi_of_le hP (by omega) (by omega), smul_zero]
    rw [htail, zero_add]
    simp [fixedPointFun_pi]
  rw [htaylor] at hrem
  exact ⟨ξ, hξ_mem, hrem⟩

/-- Existence of a symmetric closed neighborhood $U_\delta = [\pi - \delta, \pi + \delta]$
($\delta > 0$) on which $S_P$ is a $(1/2)$-contraction mapping $U_\delta$ into itself and
$S_P^{(2P+1)}$ remains strictly positive. -/
theorem exists_delta_contraction_and_pos_deriv {P : ℕ} (hP : 1 ≤ P) :
    ∃ δ > 0,
      (∀ y ∈ Set.Icc (Real.pi - δ) (Real.pi + δ), |deriv (fixedPointFun P) y| ≤ 1 / 2) ∧
      Set.MapsTo (fixedPointFun P)
        (Set.Icc (Real.pi - δ) (Real.pi + δ)) (Set.Icc (Real.pi - δ) (Real.pi + δ)) ∧
      (∀ y ∈ Set.Icc (Real.pi - δ) (Real.pi + δ),
        0 < iteratedDeriv (2 * P + 1) (fixedPointFun P) y) := by
  have hcont1 : Continuous (deriv (fixedPointFun P)) :=
    (contDiff_fixedPointFun P).continuous_deriv le_top
  have hcont2 : Continuous (iteratedDeriv (2 * P + 1) (fixedPointFun P)) :=
    (contDiff_fixedPointFun P).continuous_iteratedDeriv (2 * P + 1) le_top
  have htop_pos : 0 < iteratedDeriv (2 * P + 1) (fixedPointFun P) Real.pi := by
    rw [iteratedDeriv_fixedPointFun_pi_top hP]
    exact sq_pos_of_pos (oddProd_pos P)
  have hev1 : ∀ᶠ y in nhds Real.pi, |deriv (fixedPointFun P) y| < 1 / 2 := by
    have h0 : |deriv (fixedPointFun P) Real.pi| < 1 / 2 := by
      rw [deriv_fixedPointFun_pi hP, abs_zero]
      norm_num
    exact (continuous_abs.comp hcont1).continuousAt.eventually_lt continuousAt_const h0
  have hev2 : ∀ᶠ y in nhds Real.pi, 0 < iteratedDeriv (2 * P + 1) (fixedPointFun P) y :=
    continuousAt_const.eventually_lt hcont2.continuousAt htop_pos
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
  refine ⟨δ / 2, half_pos hδ_pos, ?_, ?_, ?_⟩
  · intro y hy
    have hy_ball : y ∈ Metric.ball Real.pi δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [Set.mem_Icc] at hy
      constructor <;> linarith
    exact le_of_lt (hδ_ball y hy_ball).1
  · intro y hy
    have hdiff : ∀ z ∈ Set.Icc (Real.pi - δ / 2) (Real.pi + δ / 2),
        DifferentiableAt ℝ (fixedPointFun P) z :=
      fun z _ => ((contDiff_fixedPointFun P).differentiable (by simp)) z
    have hbound : ∀ z ∈ Set.Icc (Real.pi - δ / 2) (Real.pi + δ / 2),
        ‖deriv (fixedPointFun P) z‖ ≤ 1 / 2 := by
      intro z hz
      rw [Real.norm_eq_abs]
      have hz_ball : z ∈ Metric.ball Real.pi δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        rw [Set.mem_Icc] at hz
        constructor <;> linarith
      exact le_of_lt (hδ_ball z hz_ball).1
    have hpi_mem : Real.pi ∈ Set.Icc (Real.pi - δ / 2) (Real.pi + δ / 2) := by
      rw [Set.mem_Icc]
      constructor <;> linarith
    have hmv := (convex_Icc (Real.pi - δ / 2) (Real.pi + δ / 2)).norm_image_sub_le_of_norm_deriv_le
      hdiff hbound hpi_mem hy
    rw [fixedPointFun_pi, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    rw [Set.mem_Icc] at hy ⊢
    have hy_abs : |y - Real.pi| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hfy_abs : |fixedPointFun P y - Real.pi| ≤ δ / 2 := by
      calc
        |fixedPointFun P y - Real.pi| ≤ (1 / 2 : ℝ) * |y - Real.pi| := hmv
        _ ≤ 1 * (δ / 2) := by nlinarith
        _ = δ / 2 := one_mul _
    rw [abs_le] at hfy_abs
    constructor <;> linarith
  · intro y hy
    have hy_ball : y ∈ Metric.ball Real.pi δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [Set.mem_Icc] at hy
      constructor <;> linarith
    exact (hδ_ball y hy_ball).2

private lemma mem_Icc_pi_iff_abs_le {δ x : ℝ} :
    x ∈ Set.Icc (Real.pi - δ) (Real.pi + δ) ↔ |x - Real.pi| ≤ δ := by
  rw [Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Local convergence (part (c), first claim): for every $P \ge 1$, there exists $\delta > 0$
such that for every initial value $x_0$ with $|x_0 - \pi| \le \delta$, the fixed-point iteration
$x_{n+1} = S_P(x_n)$ converges to $\pi$ with $|x_n - \pi| \le 2^{-n}|x_0 - \pi|$. -/
theorem iterate_fixedPointFun_tendsto_pi {P : ℕ} (hP : 1 ≤ P) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - Real.pi| ≤ δ →
      Filter.Tendsto (fun n : ℕ => (fixedPointFun P)^[n] x₀) Filter.atTop (nhds Real.pi) ∧
        ∀ n : ℕ, |(fixedPointFun P)^[n] x₀ - Real.pi| ≤ (1 / 2 : ℝ) ^ n * |x₀ - Real.pi| := by
  obtain ⟨δ, hδ_pos, hderiv, hmaps, _⟩ := exists_delta_contraction_and_pos_deriv hP
  have hab : Real.pi - δ ≤ Real.pi + δ := by linarith
  have hdiff : ∀ x ∈ Set.Icc (Real.pi - δ) (Real.pi + δ),
      DifferentiableAt ℝ (fixedPointFun P) x :=
    fun x _ => ((contDiff_fixedPointFun P).differentiable (by simp)) x
  obtain ⟨⟨x₀Star, ⟨hx₀Star_mem, hx₀Star_fix⟩, huniq⟩, hconv⟩ :=
    banach_fixedPoint_Icc hab (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hdiff hmaps hderiv
  have hpi_mem : Real.pi ∈ Set.Icc (Real.pi - δ) (Real.pi + δ) := by
    rw [Set.mem_Icc]; constructor <;> linarith
  have hpi_eq : Real.pi = x₀Star := huniq Real.pi ⟨hpi_mem, fixedPointFun_pi P⟩
  refine ⟨δ, hδ_pos, fun x₀ hx₀ => ?_⟩
  obtain ⟨xStar, hxStar_mem, hxStar_fix, htend, hrate⟩ :=
    hconv x₀ (mem_Icc_pi_iff_abs_le.mpr hx₀)
  have hxStar_pi : xStar = Real.pi := by
    rw [hpi_eq]
    exact huniq xStar ⟨hxStar_mem, hxStar_fix⟩
  subst hxStar_pi
  exact ⟨htend, hrate⟩

/-- Non-degeneracy of iterates near $\pi$: if $0 < |x_0 - \pi| \le \delta$ (with $\delta > 0$
from `exists_delta_contraction_and_pos_deriv`), then $S_P^{[n]}(x_0) \ne \pi$ for every
$n \in \mathbb{N}$. -/
theorem iterate_fixedPointFun_ne_pi_of_delta {P : ℕ} (hP : 1 ≤ P) {δ : ℝ}
    (hmaps : Set.MapsTo (fixedPointFun P)
      (Set.Icc (Real.pi - δ) (Real.pi + δ)) (Set.Icc (Real.pi - δ) (Real.pi + δ)))
    (hpos_deriv : ∀ y ∈ Set.Icc (Real.pi - δ) (Real.pi + δ),
      0 < iteratedDeriv (2 * P + 1) (fixedPointFun P) y)
    {x₀ : ℝ} (hx₀_mem : x₀ ∈ Set.Icc (Real.pi - δ) (Real.pi + δ)) (hx₀_ne : x₀ ≠ Real.pi)
    (n : ℕ) :
    (fixedPointFun P)^[n] x₀ ≠ Real.pi := by
  induction n with
  | zero => simpa using hx₀_ne
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hn_mem : (fixedPointFun P)^[n] x₀ ∈ Set.Icc (Real.pi - δ) (Real.pi + δ) :=
      hmaps.iterate n hx₀_mem
    obtain ⟨ξ, hξ_mem, hrem⟩ := fixedPointFun_sub_pi_eq_lagrange hP ih
    have hξ_Icc : ξ ∈ Set.Icc (Real.pi - δ) (Real.pi + δ) := by
      have hpi_mem : Real.pi ∈ Set.Icc (Real.pi - δ) (Real.pi + δ) := by
        rw [Set.mem_Icc] at hn_mem ⊢
        constructor <;> linarith
      exact Set.uIcc_subset_Icc hpi_mem hn_mem (Set.Ioo_subset_Icc_self hξ_mem)
    have hderiv_pos : 0 < iteratedDeriv (2 * P + 1) (fixedPointFun P) ξ := hpos_deriv ξ hξ_Icc
    have hpow_ne : ((fixedPointFun P)^[n] x₀ - Real.pi) ^ (2 * P + 1) ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr ih)
    have hfac_ne : (((2 * P + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub_ne : fixedPointFun P ((fixedPointFun P)^[n] x₀) - Real.pi ≠ 0 := by
      rw [hrem]
      exact div_ne_zero (mul_ne_zero (ne_of_gt hderiv_pos) hpow_ne) hfac_ne
    exact sub_ne_zero.mp hsub_ne

/-- Exact order of convergence $2P + 1$ (part (c), second claim): for every $P \ge 1$, there exists
$\delta > 0$ such that for every $x_0$ with $0 < |x_0 - \pi| \le \delta$, $x_n \ne \pi$ for all $n$
and
$$\lim_{n \to \infty} \frac{x_{n+1} - \pi}{(x_n - \pi)^{2P+1}} =
  \frac{1}{(2P+1)!}\left(\prod_{\ell=1}^{P}(2\ell - 1)\right)^2 > 0.$$ -/
theorem iterate_fixedPointFun_order_of_convergence {P : ℕ} (hP : 1 ≤ P) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - Real.pi| ≤ δ → x₀ ≠ Real.pi →
      (∀ n : ℕ, (fixedPointFun P)^[n] x₀ ≠ Real.pi) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ((fixedPointFun P)^[n + 1] x₀ - Real.pi) /
            ((fixedPointFun P)^[n] x₀ - Real.pi) ^ (2 * P + 1))
        Filter.atTop (nhds (asymptoticErrorConst P)) := by
  obtain ⟨δ, hδ_pos, hderiv, hmaps, hpos_deriv⟩ := exists_delta_contraction_and_pos_deriv hP
  have hab : Real.pi - δ ≤ Real.pi + δ := by linarith
  have hdiff : ∀ x ∈ Set.Icc (Real.pi - δ) (Real.pi + δ),
      DifferentiableAt ℝ (fixedPointFun P) x :=
    fun x _ => ((contDiff_fixedPointFun P).differentiable (by simp)) x
  obtain ⟨⟨x₀Star, ⟨hx₀Star_mem, hx₀Star_fix⟩, huniq⟩, hconv⟩ :=
    banach_fixedPoint_Icc hab (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hdiff hmaps hderiv
  have hpi_mem : Real.pi ∈ Set.Icc (Real.pi - δ) (Real.pi + δ) := by
    rw [Set.mem_Icc]; constructor <;> linarith
  have hpi_eq : Real.pi = x₀Star := huniq Real.pi ⟨hpi_mem, fixedPointFun_pi P⟩
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hx₀_ne => ?_⟩
  have hx₀_Icc : x₀ ∈ Set.Icc (Real.pi - δ) (Real.pi + δ) := mem_Icc_pi_iff_abs_le.mpr hx₀
  have hne_all : ∀ n : ℕ, (fixedPointFun P)^[n] x₀ ≠ Real.pi :=
    iterate_fixedPointFun_ne_pi_of_delta hP hmaps hpos_deriv hx₀_Icc hx₀_ne
  obtain ⟨xStar, hxStar_mem, hxStar_fix, htend_x, _⟩ := hconv x₀ hx₀_Icc
  have hxStar_pi : xStar = Real.pi := by
    rw [hpi_eq]
    exact huniq xStar ⟨hxStar_mem, hxStar_fix⟩
  subst hxStar_pi
  refine ⟨hne_all, ?_⟩
  have hex_ξ : ∀ n : ℕ, ∃ ξ ∈ Set.uIoo Real.pi ((fixedPointFun P)^[n] x₀),
      fixedPointFun P ((fixedPointFun P)^[n] x₀) - Real.pi =
        iteratedDeriv (2 * P + 1) (fixedPointFun P) ξ *
          ((fixedPointFun P)^[n] x₀ - Real.pi) ^ (2 * P + 1) /
          (((2 * P + 1).factorial : ℝ)) :=
    fun n => fixedPointFun_sub_pi_eq_lagrange hP (hne_all n)
  choose ξ hξ_mem hξ_rem using hex_ξ
  have hξ_tendsto : Filter.Tendsto ξ Filter.atTop (nhds Real.pi) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_iff_dist_tendsto_zero.mp htend_x)
    have hmem_n : min Real.pi ((fixedPointFun P)^[n] x₀) < ξ n ∧
        ξ n < max Real.pi ((fixedPointFun P)^[n] x₀) := hξ_mem n
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    rcases le_total Real.pi ((fixedPointFun P)^[n] x₀) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hmem_n
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      constructor <;> linarith
    · rw [min_eq_right hle, max_eq_left hle] at hmem_n
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      constructor <;> linarith
  have hcont_top : Continuous (iteratedDeriv (2 * P + 1) (fixedPointFun P)) :=
    (contDiff_fixedPointFun P).continuous_iteratedDeriv (2 * P + 1) le_top
  have hratio_eq :
      (fun n : ℕ =>
        ((fixedPointFun P)^[n + 1] x₀ - Real.pi) /
          ((fixedPointFun P)^[n] x₀ - Real.pi) ^ (2 * P + 1)) =
        fun n : ℕ =>
          iteratedDeriv (2 * P + 1) (fixedPointFun P) (ξ n) /
            (((2 * P + 1).factorial : ℝ)) := by
    ext n
    have hpow_ne : ((fixedPointFun P)^[n] x₀ - Real.pi) ^ (2 * P + 1) ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr (hne_all n))
    rw [Function.iterate_succ_apply', hξ_rem n, div_div, mul_div_mul_right _ _ hpow_ne]
  rw [hratio_eq, ← iteratedDeriv_fixedPointFun_pi_top_div_factorial hP]
  exact (hcont_top.continuousAt.tendsto.comp hξ_tendsto).div_const _

/-- Main Theorem of Schiessl (2026) (`arXiv:2603.15680v1`, Section 1):
for every $P \ge 1$, the fixed-point map
$S_P(x) = x + \sum_{k=1}^{P} \left(\prod_{\ell=1}^{k-1} \frac{2\ell - 1}{2\ell}\right)
  \frac{\sin(x)^{2k-1}}{2k-1}$
satisfies:
- (a) $S_P(\pi) = \pi$;
- (b) $S_P^{(k)}(\pi) = 0$ for $1 \le k \le 2P$, and
  $S_P^{(2P+1)}(\pi) = \left(\prod_{\ell=1}^{P} (2\ell - 1)\right)^2$;
- (c) there exists $\delta > 0$ such that for every initial value $x_0$ with
  $|x_0 - \pi| \le \delta$, the sequence $x_{n+1} = S_P(x_n)$ converges to $\pi$, and for
  $x_0 \ne \pi$ it never hits $\pi$ and has exact order of convergence $2P + 1$ with positive
  asymptotic error constant
  $\frac{1}{(2P+1)!}\left(\prod_{\ell=1}^{P} (2\ell - 1)\right)^2$. -/
theorem mainTheorem {P : ℕ} (hP : 1 ≤ P) :
    fixedPointFun P Real.pi = Real.pi ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 * P → iteratedDeriv k (fixedPointFun P) Real.pi = 0) ∧
    iteratedDeriv (2 * P + 1) (fixedPointFun P) Real.pi = (oddProd P) ^ 2 ∧
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - Real.pi| ≤ δ →
      Filter.Tendsto (fun n : ℕ => (fixedPointFun P)^[n] x₀) Filter.atTop (nhds Real.pi) ∧
      (x₀ ≠ Real.pi →
        (∀ n : ℕ, (fixedPointFun P)^[n] x₀ ≠ Real.pi) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            ((fixedPointFun P)^[n + 1] x₀ - Real.pi) /
              ((fixedPointFun P)^[n] x₀ - Real.pi) ^ (2 * P + 1))
          Filter.atTop (nhds (asymptoticErrorConst P))) := by
  refine ⟨fixedPointFun_pi P, fun k hk1 hk2 => iteratedDeriv_fixedPointFun_pi_of_le hP hk1 hk2,
    iteratedDeriv_fixedPointFun_pi_top hP, ?_⟩
  obtain ⟨δ₁, hδ₁_pos, hconv⟩ := iterate_fixedPointFun_tendsto_pi hP
  obtain ⟨δ₂, hδ₂_pos, hord⟩ := iterate_fixedPointFun_order_of_convergence hP
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x₀ hx₀ => ?_⟩
  have hx₀₁ : |x₀ - Real.pi| ≤ δ₁ := le_trans hx₀ (min_le_left δ₁ δ₂)
  have hx₀₂ : |x₀ - Real.pi| ≤ δ₂ := le_trans hx₀ (min_le_right δ₁ δ₂)
  exact ⟨(hconv x₀ hx₀₁).1, fun hx₀_ne => hord x₀ hx₀₂ hx₀_ne⟩

end Papers.arxiv_2603_15680

end

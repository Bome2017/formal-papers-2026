module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_09872.GeometricTransition
public import Papers.arxiv_2604_09872.JetDiagonalVanishing

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Local Parabolic Normal Form of Geometric Transition Maps

This module formalizes Section 3 of
`cubic_Dynamics_v3.tex` (`arXiv:2604.09872v2`):
1. Curvature $\kappa_k = -f_k''(0)$, nonnegativity, bound $\kappa_k \le M_2$, and monotonicity
   $\kappa_k \le \kappa_{k+1}$.
2. Cubic tangency law `cubic_tangency_law` with
   $\beta_k = (\kappa_{k+1}-\kappa_k)(\kappa_{k+1}-2\kappa_k)/6$, offset independence, and sign
   trichotomy.
3. Quartic normal form `quartic_coefficient` in terms of $a_k = f_k'''(0)$.
4. Local even symmetry, symmetric normal
   form `symmetric_normal_form`, uniform $O(|s|^7)$
   remainder `symmetric_normal_form_uniform_remainder`,
   jet-variation bounds (`abs_cubicCoeff_le`, `abs_quarticCoeff_le`, `abs_quinticCoeff_le`), and
   cubic summability `cubic_summability`.
5. Parabolic model quintic coefficient `parabolic_quintic`, `quadraticPairGraphs`, and secondary
zero near $1.542$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_09872

open Filter Topology

/-! ### Private Taylor remainder and asymptotic composition helpers -/

private lemma isBigO_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun x : ℝ ↦ x ^ n) =O[𝓝 0] (fun x : ℝ ↦ x ^ m) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg x) hx.le hmn

private lemma isLittleO_pow_of_lt {m n : ℕ} (hmn : m < n) :
    (fun x : ℝ ↦ x ^ n) =o[𝓝 0] (fun x : ℝ ↦ x ^ m) := by
  have hpow : (fun x : ℝ ↦ x ^ (n - m)) =o[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    have ht : Tendsto (fun x : ℝ ↦ x ^ (n - m)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (n - m))) :=
      (continuous_pow (n - m)).continuousAt.tendsto
    rwa [zero_pow (by omega)] at ht
  refine (hpow.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ m) (𝓝 0))).congr'
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by ring)
  dsimp only; rw [← pow_add, show (n - m) + m = n by omega]

private lemma eq_zero_of_const_mul_pow_isLittleO {c : ℝ} {n : ℕ}
    (h : (fun x : ℝ ↦ c * x ^ n) =o[𝓝 0] (fun x : ℝ ↦ x ^ n)) : c = 0 := by
  by_contra hc
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h.bound (half_pos (abs_pos.mpr hc)))
  have h1 := hb (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (half_pos hδ)] at h1
  linarith [le_of_mul_le_mul_right h1 (pow_pos (half_pos hδ) n), abs_pos.mpr hc]

private lemma taylor_isLittleO_at_zero {N : ℕ} {h : ℝ → ℝ} (hf : ContDiffAt ℝ N h 0) :
    (fun x ↦ h x - ∑ i ∈ Finset.range (N + 1),
        (iteratedDeriv i h 0 / (i.factorial : ℝ)) * x ^ i) =o[𝓝 0] (fun x ↦ x ^ N) := by
  obtain ⟨u, hu, hcd⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hu
  have htay := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hcd.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at htay
  refine htay.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ by simp)
  dsimp only; rw [taylor_within_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hδ), sub_zero,
    smul_eq_mul, div_eq_inv_mul]; ring

private lemma taylor_coeff_unique_of_isLittleO {N : ℕ} {h : ℝ → ℝ} {a b : ℕ → ℝ}
    (ha : (fun x ↦ h x - ∑ i ∈ Finset.range (N + 1), a i * x ^ i) =o[𝓝 0] (fun x ↦ x ^ N))
    (hb : (fun x ↦ h x - ∑ i ∈ Finset.range (N + 1), b i * x ^ i) =o[𝓝 0] (fun x ↦ x ^ N)) :
    ∀ k ≤ N, a k = b k := by
  have hmono : ∀ (c : ℕ → ℝ),
      ((fun x ↦ h x - ∑ i ∈ Finset.range (N + 1), c i * x ^ i) =o[𝓝 0] (fun x ↦ x ^ N)) →
      ∀ m ≤ N, (fun x ↦ h x - ∑ i ∈ Finset.range (m + 1), c i * x ^ i) =o[𝓝 0] (fun x ↦ x ^ m) :=
    fun c hc m hm ↦ by
      have htail : (fun x ↦ ∑ i ∈ Finset.Ico (m + 1) (N + 1), c i * x ^ i)
          =o[𝓝 0] (fun x ↦ x ^ m) := (Asymptotics.IsLittleO.sum fun i hi ↦
        (isLittleO_pow_of_lt (by have := (Finset.mem_Ico.mp hi).1; omega)).const_mul_left (c i)
        ).congr' (Eventually.of_forall fun x ↦ Finset.sum_apply x _ _) EventuallyEq.rfl
      refine ((hc.trans_isBigO (isBigO_pow_of_le hm)).add htail).congr'
        (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      have hsplit : ∑ i ∈ Finset.range (N + 1), c i * x ^ i =
          (∑ i ∈ Finset.range (m + 1), c i * x ^ i) +
            ∑ i ∈ Finset.Ico (m + 1) (N + 1), c i * x ^ i := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega)]
        congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      dsimp only; rw [hsplit]; ring
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hterm : (fun x ↦ (b k - a k) * x ^ k) =o[𝓝 0] (fun x ↦ x ^ k) := by
      refine ((hmono a ha k hk).sub (hmono b hb k hk)).congr'
        (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      have hsub : (h x - ∑ i ∈ Finset.range (k + 1), a i * x ^ i) -
          (h x - ∑ i ∈ Finset.range (k + 1), b i * x ^ i) =
          ∑ i ∈ Finset.range (k + 1), (b i - a i) * x ^ i := by
        rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro i hi; have hik := Finset.mem_range.mp hi
      rw [ih i hik (hik.le.trans hk), sub_self, zero_mul]
    linarith [eq_zero_of_const_mul_pow_isLittleO hterm]

private lemma taylor_lagrange_bound_Ioo {n : ℕ} {r M : ℝ} {f : ℝ → ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Ioo (-r) r))
    (hbd : ∀ y ∈ Set.Ioo (-r) r, |iteratedDeriv (n + 1) f y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Ioo (-r) r) :
    |f x - ∑ i ∈ Finset.range (n + 1), (iteratedDeriv i f 0 / (i.factorial : ℝ)) * x ^ i| ≤
      (M / ((n + 1).factorial : ℝ)) * |x| ^ (n + 1) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i f 0 / (i.factorial : ℝ)) * (0 : ℝ) ^ i = f 0 := by
      rw [Finset.sum_eq_single 0] <;> simp_all [zero_pow]
    rw [hsum, sub_self, abs_zero]; positivity
  · have hne : (0 : ℝ) ≠ x := Ne.symm hx0
    have hsub : Set.uIcc 0 x ⊆ Set.Ioo (-r) r :=
      (convex_Ioo (-r) r).ordConnected.uIcc_subset h0_mem hx
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne (hf.mono hsub)
    have htay_eq : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
        ∑ i ∈ Finset.range (n + 1), (iteratedDeriv i f 0 / (i.factorial : ℝ)) * x ^ i := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcd0 : ContDiffAt ℝ (i : ℕ) f 0 :=
        (hf.of_le (by norm_cast; omega)).contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hne) hcd0 Set.left_mem_uIcc,
        sub_zero, smul_eq_mul]; ring
    have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [← htay_eq, hrem, sub_zero, abs_div, abs_mul, abs_pow, abs_of_pos hfac]
    calc |iteratedDeriv (n + 1) f x'| * |x| ^ (n + 1) / ((n + 1).factorial : ℝ)
        ≤ M * |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          gcongr; exact hbd x' (hsub (Set.Ioo_subset_Icc_self hx'))
      _ = (M / ((n + 1).factorial : ℝ)) * |x| ^ (n + 1) := by ring

private lemma contDiffAt_taylor_isBigO {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f 0) :
    (fun x ↦ f x - ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i f 0 / (i.factorial : ℝ)) * x ^ i) =O[𝓝 0] (fun x ↦ x ^ (n + 1)) := by
  obtain ⟨u, hu, hcd⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hu
  set r := δ / 2; have hr : 0 < r := half_pos hδ
  have hIcc : Set.Icc (-r) r ⊆ Metric.ball (0 : ℝ) δ := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.mpr hy) (half_lt_self hδ)
  have hcd_b : ContDiffOn ℝ (n + 1 : ℕ) f (Metric.ball 0 δ) := hcd.mono hsub
  have hcont : ContinuousOn (iteratedDeriv (n + 1) f) (Metric.ball 0 δ) :=
    (hcd_b.continuousOn_iteratedDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn).congr
      fun y hy ↦ (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hy).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hIcc)
  rw [Asymptotics.isBigO_iff]; refine ⟨max M 0 / ((n + 1).factorial : ℝ), ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact taylor_lagrange_bound_Ioo hr (le_max_right M 0)
    (hcd_b.mono (Set.Ioo_subset_Icc_self.trans hIcc))
    (fun y hy ↦ (Real.norm_eq_abs _ ▸ hM y (Set.Ioo_subset_Icc_self hy)).trans (le_max_left M 0)) hx

private lemma tendsto_zero_of_isBigO_id {g : ℝ → ℝ}
    (hg : g =O[𝓝 0] (fun x : ℝ ↦ x)) : Tendsto g (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hg
  refine squeeze_zero_norm' hC ?_
  have ht : Tendsto (fun x : ℝ ↦ C * ‖x‖) (𝓝 0) (𝓝 (C * ‖(0 : ℝ)‖)) :=
    (continuous_const.mul continuous_norm).continuousAt.tendsto
  simpa using ht

private lemma isBigO_comp_of_linear {F g : ℝ → ℝ} {n : ℕ}
    (hF : F =O[𝓝 0] (fun y ↦ y ^ n)) (hg : g =O[𝓝 0] (fun x : ℝ ↦ x)) :
    (fun x ↦ F (g x)) =O[𝓝 0] (fun x ↦ x ^ n) :=
  (hF.comp_tendsto (tendsto_zero_of_isBigO_id hg)).trans (hg.pow n)

private lemma isBigO_pow_sub {f g : ℝ → ℝ} {k m : ℕ} (hm : 1 ≤ m)
    (hdiff : (fun x ↦ f x - g x) =O[𝓝 0] (fun x ↦ x ^ k))
    (hf : f =O[𝓝 0] (fun x : ℝ ↦ x)) (hg : g =O[𝓝 0] (fun x : ℝ ↦ x)) :
    (fun x ↦ f x ^ m - g x ^ m) =O[𝓝 0] (fun x ↦ x ^ (k + (m - 1))) := by
  have hsum : (fun x ↦ ∑ i ∈ Finset.range m, f x ^ i * g x ^ (m - 1 - i))
      =O[𝓝 0] (fun x ↦ x ^ (m - 1)) := by
    refine (Asymptotics.IsBigO.sum fun i hi ↦ ?_).congr'
      (Eventually.of_forall fun x ↦ Finset.sum_apply x _ _) EventuallyEq.rfl
    have hi_lt := Finset.mem_range.mp hi
    exact ((hf.pow i).mul (hg.pow (m - 1 - i))).congr' EventuallyEq.rfl
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← pow_add, show i + (m - 1 - i) = m - 1 by omega])
  refine (hdiff.mul hsum).congr' (Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ by dsimp only; rw [pow_add])
  dsimp only; rw [mul_comm, ← geom_sum₂_mul (f x) (g x) m]

private lemma integral_isBigO_pow {d : ℝ → ℝ} {n : ℕ} (hd : d =O[𝓝 0] (fun u ↦ u ^ n)) :
    (fun x ↦ ∫ u in (0 : ℝ)..x, d u) =O[𝓝 0] (fun x ↦ x ^ (n + 1)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  rw [Asymptotics.isBigO_iff]; refine ⟨max C 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hpt : ∀ u ∈ Set.uIoc 0 x, ‖d u‖ ≤ max C 0 * |x| ^ n := fun u hu ↦ by
    have hu_abs : |u| ≤ |x| := by
      have hu' := Set.uIoc_subset_uIcc hu
      rcases le_total 0 x with h0 | h0
      · rw [Set.uIcc_of_le h0] at hu'; rw [abs_of_nonneg hu'.1, abs_of_nonneg h0]; exact hu'.2
      · rw [Set.uIcc_of_ge h0] at hu'; rw [abs_of_nonpos hu'.2, abs_of_nonpos h0]; linarith [hu'.1]
    have hb := hball (show dist u 0 < δ by
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hu_abs hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hb; rw [Real.norm_eq_abs]
    exact hb.trans (mul_le_mul (le_max_left C 0)
      (pow_le_pow_left₀ (abs_nonneg u) hu_abs n) (pow_nonneg (abs_nonneg u) n) (le_max_right C 0))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, Real.norm_eq_abs] at hint
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]; exact hint.trans_eq (by ring)

private lemma abs_sqrt_one_add_sub_linear {t : ℝ} (ht : 0 ≤ t) :
    |Real.sqrt (1 + t) - (1 + t / 2)| ≤ t ^ 2 / 8 := by
  have hS : 1 ≤ Real.sqrt (1 + t) := Real.one_le_sqrt.mpr (by linarith)
  have hden : (2 : ℝ) ≤ Real.sqrt (1 + t) + (1 + t / 2) := by linarith
  have hid : Real.sqrt (1 + t) - (1 + t / 2) =
      -(t ^ 2 / 4) / (Real.sqrt (1 + t) + (1 + t / 2)) := by
    rw [eq_div_iff (by linarith)]; linear_combination Real.sq_sqrt (by linarith : 0 ≤ 1 + t)
  rw [hid, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 4),
    abs_of_pos (by linarith : 0 < Real.sqrt (1 + t) + (1 + t / 2)), div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg t]

private lemma abs_sqrt_one_add_sub_quad {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.sqrt (1 + t) - (1 + t / 2 - t ^ 2 / 8)| ≤ t ^ 3 / 16 := by
  have hS : 1 ≤ Real.sqrt (1 + t) := Real.one_le_sqrt.mpr (by linarith)
  have hpoly : 1 ≤ 1 + t / 2 - t ^ 2 / 8 := by nlinarith
  have hden : (2 : ℝ) ≤ Real.sqrt (1 + t) + (1 + t / 2 - t ^ 2 / 8) := by linarith
  have hid : Real.sqrt (1 + t) - (1 + t / 2 - t ^ 2 / 8) =
      (t ^ 3 / 8 - t ^ 4 / 64) / (Real.sqrt (1 + t) + (1 + t / 2 - t ^ 2 / 8)) := by
    rw [eq_div_iff (by linarith)]; linear_combination Real.sq_sqrt (by linarith : 0 ≤ 1 + t)
  have hnum0 : 0 ≤ t ^ 3 / 8 - t ^ 4 / 64 := by
    have h4 : t ^ 4 ≤ t ^ 3 := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht 3)
    linarith [pow_nonneg ht 3]
  rw [hid, abs_div, abs_of_nonneg hnum0,
    abs_of_pos (by linarith : 0 < Real.sqrt (1 + t) + (1 + t / 2 - t ^ 2 / 8)),
    div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg ht 3, pow_nonneg ht 4]

/-! ### Curvature at the common tangency point and nesting monotonicity -/

/-- Curvature `κ_k = -f_k''(0)` of the `k`-th local boundary graph at `0`. -/
noncomputable def NestedConvexGraphs.curvature (G : NestedConvexGraphs) (k : ℕ) : ℝ :=
  -deriv (deriv (G.f k)) 0

theorem curvature_def (G : NestedConvexGraphs) (k : ℕ) :
    G.curvature k = -deriv (deriv (G.f k)) 0 := by rw [NestedConvexGraphs.curvature]

theorem curvature_eq_neg_iteratedDeriv_two (G : NestedConvexGraphs) (k : ℕ) :
    G.curvature k = -iteratedDeriv 2 (G.f k) 0 := by
  rw [curvature_def, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_deriv_nonneg_of_nonneg {r : ℝ} {g : ℝ → ℝ} (hr : 0 < r)
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-r) r)) (hg0 : g 0 = 0) (hg'0 : deriv g 0 = 0)
    (hnonneg : ∀ x ∈ Set.Ioo (-r) r, 0 ≤ g x) : 0 ≤ deriv (deriv g) 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have htay := Real.taylor_tendsto (convex_Ioo (-r) r) h0_mem hg
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h0_mem)] at htay
  have heval : ∀ x : ℝ, taylorWithinEval g 2 (Set.Ioo (-r) r) 0 x =
      (deriv (deriv g) 0 / 2) * x ^ 2 := fun x ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedDerivWithin_of_isOpen isOpen_Ioo h0_mem, iteratedDeriv_zero,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hg0, hg'0,
      sub_zero, smul_eq_mul, Nat.factorial]; ring
  have hlim : Tendsto (fun x : ℝ ↦ g x / x ^ 2) (𝓝[≠] 0) (𝓝 (deriv (deriv g) 0 / 2)) := by
    have heq : (fun x : ℝ ↦ g x / x ^ 2) =ᶠ[𝓝[≠] 0]
        fun x ↦ (g x - taylorWithinEval g 2 (Set.Ioo (-r) r) 0 x) / (x - 0) ^ 2 +
          deriv (deriv g) 0 / 2 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      rw [heval x, sub_zero]; field_simp [hx]; ring
    simpa using ((htay.mono_left nhdsWithin_le_nhds).add_const (deriv (deriv g) 0 / 2)).congr'
      heq.symm
  have hge : 0 ≤ deriv (deriv g) 0 / 2 := ge_of_tendsto hlim <| by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem)] with x hx
    exact div_nonneg (hnonneg x hx) (sq_nonneg x)
  linarith

/-- Nonnegativity `0 ≤ G.curvature k` induced by local concavity and horizontal tangency at `0`. -/
theorem curvature_nonneg (G : NestedConvexGraphs) (k : ℕ) : 0 ≤ G.curvature k := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have hconv : ConvexOn ℝ (Set.Ioo (-G.ρ₀) G.ρ₀) (fun x ↦ -G.f k x) := (G.concave k).neg
  have hdiff0 : DifferentiableAt ℝ (fun x ↦ -G.f k x) 0 :=
    (((G.smooth k).differentiableOn (by norm_num) 0 h0_mem).differentiableAt
      (isOpen_Ioo.mem_nhds h0_mem)).neg
  have hnonneg : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, 0 ≤ -G.f k x := fun x hx ↦ by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hsl := hconv.slope_le_deriv hx h0_mem hlt hdiff0
      simp only [slope_def_field, deriv.fun_neg', G.deriv_zero k, G.value_zero k,
        neg_zero, zero_sub] at hsl
      have hmul := mul_le_mul_of_nonneg_right hsl (neg_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (neg_pos.mpr hlt).ne', zero_mul] at hmul; linarith
    · simp [G.value_zero k]
    · have hsl := hconv.deriv_le_slope h0_mem hx hgt hdiff0
      simp only [slope_def_field, deriv.fun_neg', G.deriv_zero k, G.value_zero k,
        neg_zero, sub_zero] at hsl
      have hmul := mul_le_mul_of_nonneg_right hsl hgt.le
      rw [div_mul_cancel₀ _ hgt.ne', zero_mul] at hmul; linarith
  have hd2 := deriv_deriv_nonneg_of_nonneg G.hρ₀ (G.smooth k).neg
    (by simp [G.value_zero k]) (by simp [deriv.fun_neg', G.deriv_zero k]) hnonneg
  simp only [deriv.fun_neg'] at hd2; rwa [curvature_def]

/-- Uniform upper bound `G.curvature k ≤ G.M₂` induced by the uniform $C^2$ bound. -/
theorem curvature_le_M2 (G : NestedConvexGraphs) (k : ℕ) : G.curvature k ≤ G.M₂ :=
  curvature_def G k ▸ (neg_le_abs _).trans
    ((abs_deriv_deriv_le_c2Norm (G.bounded k) ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩).trans (G.c2_le k))

/-- Nesting monotonicity `G.curvature k ≤ G.curvature (k + 1)` at the common tangency point. -/
theorem curvature_le_succ (G : NestedConvexGraphs) (k : ℕ) :
    G.curvature k ≤ G.curvature (k + 1) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  let g : ℝ → ℝ := fun x ↦ G.f k x - G.f (k + 1) x
  have hdiff_k : ∀ j, ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, DifferentiableAt ℝ (G.f j) x := fun j x hx ↦
    ((G.smooth j).differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hdiff_k' : ∀ j, DifferentiableAt ℝ (deriv (G.f j)) 0 := fun j ↦
    (((G.smooth j).deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn
      (by norm_num) 0 h0_mem).differentiableAt (isOpen_Ioo.mem_nhds h0_mem)
  have hg'0 : deriv g 0 = 0 := by
    rw [deriv_fun_sub (hdiff_k k 0 h0_mem) (hdiff_k (k + 1) 0 h0_mem),
      G.deriv_zero, G.deriv_zero, sub_self]
  have hd2 := deriv_deriv_nonneg_of_nonneg G.hρ₀ ((G.smooth k).sub (G.smooth (k + 1)))
    (by simp [G.value_zero]) hg'0 (fun x hx ↦ sub_nonneg.mpr (G.nested k x hx))
  have hev : deriv g =ᶠ[𝓝 0] fun x ↦ deriv (G.f k) x - deriv (G.f (k + 1)) x :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun x hx ↦
      deriv_fun_sub (hdiff_k k x hx) (hdiff_k (k + 1) x hx)
  rw [hev.deriv_eq, deriv_fun_sub (hdiff_k' k) (hdiff_k' (k + 1))] at hd2
  rw [curvature_def, curvature_def]; linarith

/-- Monotonicity of the curvature sequence `k ↦ G.curvature k`. -/
theorem curvature_mono (G : NestedConvexGraphs) : Monotone G.curvature :=
  monotone_nat_of_le_succ (curvature_le_succ G)

/-! ### Cubic and quartic normal-form coefficients and asymptotic expansions -/

/-- The cubic normal-form coefficient `β_k = (κ_{k+1} - κ_k)(κ_{k+1} - 2κ_k) / 6`. -/
noncomputable def NestedConvexGraphs.cubicCoeff (G : NestedConvexGraphs) (k : ℕ) : ℝ :=
  (G.curvature (k + 1) - G.curvature k) * (G.curvature (k + 1) - 2 * G.curvature k) / 6

theorem cubicCoeff_def (G : NestedConvexGraphs) (k : ℕ) :
    G.cubicCoeff k =
      (G.curvature (k + 1) - G.curvature k) * (G.curvature (k + 1) - 2 * G.curvature k) / 6 := by
  rw [NestedConvexGraphs.cubicCoeff]

/-- The third boundary derivative `a_k = f_k'''(0)` at the common tangency point. -/
noncomputable def NestedConvexGraphs.cubicBoundaryJet (G : NestedConvexGraphs) (k : ℕ) : ℝ :=
  iteratedDeriv 3 (G.f k) 0

theorem cubicBoundaryJet_def (G : NestedConvexGraphs) (k : ℕ) :
    G.cubicBoundaryJet k = iteratedDeriv 3 (G.f k) 0 := by rw [NestedConvexGraphs.cubicBoundaryJet]

/-- The quartic normal-form coefficient
`δ_k = (3 a_k (κ_{k+1} - κ_k) + (a_{k+1} - a_k)(4 κ_k - 3 κ_{k+1})) / 24`. -/
noncomputable def NestedConvexGraphs.quarticCoeff (G : NestedConvexGraphs) (k : ℕ) : ℝ :=
  (3 * G.cubicBoundaryJet k * (G.curvature (k + 1) - G.curvature k) +
    (G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) *
      (4 * G.curvature k - 3 * G.curvature (k + 1))) / 24

theorem quarticCoeff_def (G : NestedConvexGraphs) (k : ℕ) :
    G.quarticCoeff k =
      (3 * G.cubicBoundaryJet k * (G.curvature (k + 1) - G.curvature k) +
        (G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) *
          (4 * G.curvature k - 3 * G.curvature (k + 1))) / 24 := by
  rw [NestedConvexGraphs.quarticCoeff]

/-- Equivalent formula `δ_k = (a_k (6 κ_{k+1} - 7 κ_k) + a_{k+1} (4 κ_k - 3 κ_{k+1})) / 24`. -/
theorem quarticCoeff_eq_alt (G : NestedConvexGraphs) (k : ℕ) :
    G.quarticCoeff k =
      (G.cubicBoundaryJet k * (6 * G.curvature (k + 1) - 7 * G.curvature k) +
        G.cubicBoundaryJet (k + 1) * (4 * G.curvature k - 3 * G.curvature (k + 1))) / 24 := by
  rw [quarticCoeff_def]; ring

/-- Vanishing of `quarticCoeff` when both consecutive cubic boundary jets vanish. -/
theorem quarticCoeff_eq_zero_of_cubicBoundaryJet_zero (G : NestedConvexGraphs) (k : ℕ)
    (ha₀ : G.cubicBoundaryJet k = 0) (ha₁ : G.cubicBoundaryJet (k + 1) = 0) :
    G.quarticCoeff k = 0 := by rw [quarticCoeff_def, ha₀, ha₁]; ring

/-- Cubic Taylor expansion `f_k(x) = -(κ_k / 2) x^2 + (a_k / 6) x^3 + O(x^4)` for `C^4` `G.f k`. -/
theorem f_cubic_isBigO (G : NestedConvexGraphs) (k : ℕ) (hf : ContDiffAt ℝ 4 (G.f k) 0) :
    (fun x ↦ G.f k x - (-(G.curvature k / 2) * x ^ 2 + (G.cubicBoundaryJet k / 6) * x ^ 3))
      =O[𝓝 0] (fun x ↦ x ^ 4) := by
  refine (contDiffAt_taylor_isBigO (n := 3) (by simpa using hf)).congr'
    (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, G.value_zero k, G.deriv_zero k, Nat.factorial]
  rw [← neg_neg (iteratedDeriv 2 (G.f k) 0), ← curvature_eq_neg_iteratedDeriv_two,
    ← cubicBoundaryJet_def]; push_cast; ring

private lemma deriv_f_quad_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf : ContDiffAt ℝ 4 (G.f k) 0) :
    (fun x ↦ deriv (G.f k) x - (-G.curvature k * x + (G.cubicBoundaryJet k / 2) * x ^ 2))
      =O[𝓝 0] (fun x ↦ x ^ 3) := by
  refine (contDiffAt_taylor_isBigO (n := 2) (hf.derivWithin (by norm_cast))).congr'
    (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iteratedDeriv_zero, iteratedDeriv_one, G.deriv_zero k, Nat.factorial]
  rw [← iteratedDeriv_succ', curvature_def, cubicBoundaryJet_def]; push_cast; ring

private lemma f_shift_normalTargetX_isBigO (G : NestedConvexGraphs) (k : ℕ) :
    (fun x ↦ G.f (k + 1) x - G.f (k + 1) (G.normalTargetX k x)) =O[𝓝 0] (fun x ↦ x ^ 4) := by
  set K₁ : ℝ := (2 / 3) * G.M₂ * G.geomVariation k; set K₂ : ℝ := 1 + K₁ * G.r₀ ^ 2
  have hK₁ : 0 ≤ K₁ := by have := geomVariation_nonneg G k; have := G.hM₂; positivity
  rw [Asymptotics.isBigO_iff]; refine ⟨G.M₂ * K₂ * K₁, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hx_mem : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := abs_lt.1 (lt_of_lt_of_le hx G.r₀_lt.le)
  have hy_mem : G.normalTargetX k x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := normalTargetX_mem_Ioo G k hx.le
  set R : ℝ := max |x| |G.normalTargetX k x|
  have hyx : |G.normalTargetX k x - x| ≤ K₁ * |x| ^ 3 := abs_normalTargetX_sub_le G k hx.le
  have hR_le : R ≤ K₂ * |x| := by
    refine max_le (by dsimp only [K₂]; nlinarith [abs_nonneg x, mul_nonneg hK₁ (sq_nonneg G.r₀)]) ?_
    have htri := abs_add_le x (G.normalTargetX k x - x); rw [add_sub_cancel] at htri
    have hsq := pow_le_pow_left₀ (abs_nonneg x) hx.le 2
    dsimp only [K₂]; nlinarith [mul_le_mul_of_nonneg_left hsq hK₁, abs_nonneg x]
  have hsub_R : Set.uIcc x (G.normalTargetX k x) ⊆ Set.Ioo (-G.ρ₀) G.ρ₀ :=
    (convex_Ioo (-G.ρ₀) G.ρ₀).ordConnected.uIcc_subset hx_mem hy_mem
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ ((G.smooth (k + 1)).differentiableOn (by norm_num) t (hsub_R ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub_R ht)))
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have ht_abs : |t| ≤ R := by
        have h1 : |x| ≤ R := le_max_left _ _
        have h2 : |G.normalTargetX k x| ≤ R := le_max_right _ _
        rcases le_total x (G.normalTargetX k x) with hxy | hxy
        · rw [Set.uIcc_of_le hxy] at ht; rw [abs_le]
          exact ⟨by linarith [ht.1, neg_abs_le x],
            by linarith [ht.2, le_abs_self (G.normalTargetX k x)]⟩
        · rw [Set.uIcc_of_ge hxy] at ht; rw [abs_le]
          exact ⟨by linarith [ht.1, neg_abs_le (G.normalTargetX k x)],
            by linarith [ht.2, le_abs_self x]⟩
      exact ((abs_deriv_le_c2Norm_mul_abs G.hρ₀ (G.smooth (k + 1)) (G.bounded (k + 1))
        (G.deriv_zero (k + 1)) (hsub_R ht)).trans
        (mul_le_mul_of_nonneg_right (G.c2_le (k + 1)) (abs_nonneg t))).trans
        (mul_le_mul_of_nonneg_left ht_abs G.hM₂))
    (convex_uIcc x (G.normalTargetX k x)) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (G.f (k + 1) _)] at hmvt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc |G.f (k + 1) x - G.f (k + 1) (G.normalTargetX k x)|
      ≤ (G.M₂ * R) * |G.normalTargetX k x - x| := hmvt
    _ ≤ (G.M₂ * (K₂ * |x|)) * (K₁ * |x| ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR_le G.hM₂) hyx (abs_nonneg _)
          (mul_nonneg G.hM₂ (mul_nonneg (by positivity) (abs_nonneg x)))
    _ = G.M₂ * K₂ * K₁ * |x| ^ 4 := by ring

/-- Quartic-order expansion
`λ_k(x) = ((κ_{k+1} - κ_k)/2) x^2 - ((a_{k+1} - a_k)/6) x^3 + O(x^4)` of `normalParam`. -/
theorem normalParam_quartic_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0) :
    (fun x ↦ G.normalParam k x -
        (((G.curvature (k + 1) - G.curvature k) / 2) * x ^ 2 -
          ((G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) / 6) * x ^ 3))
      =O[𝓝 0] (fun x ↦ x ^ 4) := by
  refine (((f_cubic_isBigO G k hf₀).sub (f_cubic_isBigO G (k + 1) hf₁)).add
    (f_shift_normalTargetX_isBigO G k)).congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have heq := normalParam_eq_graph G k hx.le; rw [← normalTargetX_def] at heq; linarith

/-- Cubic-order expansion `λ_k(x) = ((κ_{k+1} - κ_k)/2) x^2 + O(x^3)` of `normalParam`. -/
theorem normalParam_cubic_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0) :
    (fun x ↦ G.normalParam k x - ((G.curvature (k + 1) - G.curvature k) / 2) * x ^ 2)
      =O[𝓝 0] (fun x ↦ x ^ 3) :=
  (((normalParam_quartic_isBigO G k hf₀ hf₁).trans (isBigO_pow_of_le (m := 3) (n := 4) (by omega))
    ).add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (-((G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) / 6)))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma deriv_f_isBigO_linear (G : NestedConvexGraphs) (k : ℕ) :
    deriv (G.f k) =O[𝓝 0] (fun x : ℝ ↦ x) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨G.M₂, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_deriv_le_c2Norm_mul_abs G.hρ₀ (G.smooth k) (G.bounded k) (G.deriv_zero k) hx).trans
    (mul_le_mul_of_nonneg_right (G.c2_le k) (abs_nonneg x))

/-- Quartic-order expansion of the horizontal normal transition coordinate `X_k(x)`. -/
theorem normalTargetX_quartic_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0) :
    (fun x ↦ G.normalTargetX k x -
        (x - (G.curvature k * (G.curvature (k + 1) - G.curvature k) / 2) * x ^ 3 +
          (G.curvature k * (G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) / 6 +
            G.cubicBoundaryJet k * (G.curvature (k + 1) - G.curvature k) / 4) * x ^ 4))
      =O[𝓝 0] (fun x ↦ x ^ 5) := by
  set c₂ := (G.curvature (k + 1) - G.curvature k) / 2
  set c₃ := -((G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) / 6)
  let Plam : ℝ → ℝ := fun x ↦ c₂ * x ^ 2 + c₃ * x ^ 3
  let Pd : ℝ → ℝ := fun x ↦ -G.curvature k * x + (G.cubicBoundaryJet k / 2) * x ^ 2
  have hlam : (fun x ↦ G.normalParam k x - Plam x) =O[𝓝 0] (fun x ↦ x ^ 4) :=
    (normalParam_quartic_isBigO G k hf₀ hf₁).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [Plam, c₂, c₃]; ring) EventuallyEq.rfl
  have h1 : (fun x ↦ (G.normalParam k x - Plam x) * deriv (G.f k) x) =O[𝓝 0] (fun x ↦ x ^ 5) :=
    (hlam.mul (deriv_f_isBigO_linear G k)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hPlam_sq : Plam =O[𝓝 0] (fun x ↦ x ^ 2) :=
    ((Asymptotics.isBigO_refl _ _).const_mul_left c₂).add
      ((isBigO_pow_of_le (m := 2) (n := 3) (by omega)).const_mul_left c₃)
  have h2 : (fun x ↦ Plam x * (deriv (G.f k) x - Pd x)) =O[𝓝 0] (fun x ↦ x ^ 5) :=
    (hPlam_sq.mul (deriv_f_quad_isBigO G k hf₀)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  refine ((h1.add h2).add ((Asymptotics.isBigO_refl _ _).const_mul_left
    (c₃ * (G.cubicBoundaryJet k / 2)))).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only [Plam, Pd, c₂, c₃]; rw [normalTargetX_def]; ring

/-- Cubic-order expansion `X_k(x) = x - (κ_k (κ_{k+1} - κ_k) / 2) x^3 + O(x^4)` of
`normalTargetX`. -/
theorem normalTargetX_cubic_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0) :
    (fun x ↦ G.normalTargetX k x -
        (x - (G.curvature k * (G.curvature (k + 1) - G.curvature k) / 2) * x ^ 3))
      =O[𝓝 0] (fun x ↦ x ^ 4) :=
  (((normalTargetX_quartic_isBigO G k hf₀ hf₁).trans (isBigO_pow_of_le (m := 4) (n := 5) (by omega))
    ).add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (G.curvature k * (G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) / 6 +
        G.cubicBoundaryJet k * (G.curvature (k + 1) - G.curvature k) / 4))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma sqrt_deriv_sq_sub_linear_isBigO (G : NestedConvexGraphs) (k : ℕ) :
    (fun u ↦ Real.sqrt (1 + deriv (G.f k) u ^ 2) - (1 + deriv (G.f k) u ^ 2 / 2))
      =O[𝓝 0] (fun u ↦ u ^ 4) := by
  have h4 : (fun u ↦ (deriv (G.f k) u ^ 2) ^ 2) =O[𝓝 0] (fun u ↦ u ^ 4) :=
    ((deriv_f_isBigO_linear G k).pow 4).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  refine Asymptotics.IsBigO.trans ?_ (h4.const_mul_left (1 / 8))
  rw [Asymptotics.isBigO_iff]; refine ⟨1, Eventually.of_forall fun u ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1 / 8 : ℝ) * (deriv (G.f k) u ^ 2) ^ 2)]
  linarith [abs_sqrt_one_add_sub_linear (sq_nonneg (deriv (G.f k) u))]

/-- Quartic-order expansion `s_k(x) = x + (κ_k^2 / 6) x^3 - (κ_k a_k / 8) x^4 + O(x^5)` of
`signedArclength`. -/
theorem signedArclength_quartic_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf : ContDiffAt ℝ 4 (G.f k) 0) :
    (fun x ↦ signedArclength (G.f k) x -
        (x + (G.curvature k ^ 2 / 6) * x ^ 3 -
          (G.curvature k * G.cubicBoundaryJet k / 8) * x ^ 4))
      =O[𝓝 0] (fun x ↦ x ^ 5) := by
  set κ := G.curvature k; set a := G.cubicBoundaryJet k
  let Pd : ℝ → ℝ := fun u ↦ -κ * u + (a / 2) * u ^ 2
  have hPd_lin : Pd =O[𝓝 0] (fun u : ℝ ↦ u) :=
    ((Asymptotics.isBigO_refl _ _).const_mul_left (-κ)).add (by
      simpa [pow_one] using (isBigO_pow_of_le (m := 1) (n := 2) (by omega)).const_mul_left (a / 2))
  have hsq_diff : (fun u ↦ deriv (G.f k) u ^ 2 - (κ ^ 2 * u ^ 2 - κ * a * u ^ 3))
      =O[𝓝 0] (fun u ↦ u ^ 4) := by
    have h1 : (fun u ↦ (deriv (G.f k) u - Pd u) * (deriv (G.f k) u + Pd u))
        =O[𝓝 0] (fun u ↦ u ^ 4) :=
      ((deriv_f_quad_isBigO G k hf).mul ((deriv_f_isBigO_linear G k).add hPd_lin)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    exact (h1.add ((Asymptotics.isBigO_refl _ _).const_mul_left (a ^ 2 / 4))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [Pd]; ring) EventuallyEq.rfl
  let poly : ℝ → ℝ := fun u ↦ 1 + (κ ^ 2 / 2) * u ^ 2 - (κ * a / 2) * u ^ 3
  have hintegrand : (fun u ↦ Real.sqrt (1 + deriv (G.f k) u ^ 2) - poly u)
      =O[𝓝 0] (fun u ↦ u ^ 4) :=
    ((sqrt_deriv_sq_sub_linear_isBigO G k).add (hsq_diff.const_mul_left (1 / 2))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [poly]; ring) EventuallyEq.rfl
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have hcont_f' : ContinuousOn (deriv (G.f k)) (Set.Ioo (-G.ρ₀) G.ρ₀) :=
    ((G.smooth k).deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn
  refine (integral_isBigO_pow hintegrand).congr' ?_ EventuallyEq.rfl
  filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with x hx
  have hP_d : ∀ u : ℝ, HasDerivAt
      (fun t ↦ t + (κ ^ 2 / 6) * t ^ 3 - (κ * a / 8) * t ^ 4) (poly u) u := fun u ↦ by
    have h1 := ((hasDerivAt_id' u).fun_add ((hasDerivAt_pow 3 u).const_mul (κ ^ 2 / 6))).fun_sub
      ((hasDerivAt_pow 4 u).const_mul (κ * a / 8))
    convert h1 using 1; dsimp only [poly]; ring
  have hint_poly : IntervalIntegrable poly MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous poly).intervalIntegrable 0 x
  have hint_P : ∫ u in (0 : ℝ)..x, poly u = x + (κ ^ 2 / 6) * x ^ 3 - (κ * a / 8) * x ^ 4 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_d u) hint_poly
  have hint1 : IntervalIntegrable (fun u ↦ Real.sqrt (1 + deriv (G.f k) u ^ 2))
      MeasureTheory.volume 0 x :=
    (((continuousOn_const.add (hcont_f'.pow 2)).sqrt).mono
      ((convex_Ioo (-G.ρ₀) G.ρ₀).ordConnected.uIcc_subset h0_mem hx)).intervalIntegrable
  rw [intervalIntegral.integral_sub hint1 hint_poly, ← signedArclength_def, hint_P]

/-- Cubic-order expansion `s_k(x) = x + (κ_k^2 / 6) x^3 + O(x^4)` of `signedArclength`. -/
theorem signedArclength_cubic_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf : ContDiffAt ℝ 4 (G.f k) 0) :
    (fun x ↦ signedArclength (G.f k) x - (x + (G.curvature k ^ 2 / 6) * x ^ 3))
      =O[𝓝 0] (fun x ↦ x ^ 4) :=
  (((signedArclength_quartic_isBigO G k hf).trans (isBigO_pow_of_le (m := 4) (n := 5) (by omega))
    ).add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (-(G.curvature k * G.cubicBoundaryJet k / 8)))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma arclengthInv_isBigO_linear (G : NestedConvexGraphs) (k : ℕ) :
    G.arclengthInv k =O[𝓝 0] (fun s : ℝ ↦ s) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  exact abs_arclengthInv_le G k (mem_arclength_image_of_abs_le_r₀ G k hs.le)

private lemma arclengthInv_quartic_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf : ContDiffAt ℝ 4 (G.f k) 0) :
    (fun s ↦ G.arclengthInv k s -
        (s - (G.curvature k ^ 2 / 6) * s ^ 3 +
          (G.curvature k * G.cubicBoundaryJet k / 8) * s ^ 4)) =O[𝓝 0] (fun s ↦ s ^ 5) := by
  set κ := G.curvature k; set a := G.cubicBoundaryJet k
  have hinv := arclengthInv_isBigO_linear G k
  have hid : (fun s ↦ s - (G.arclengthInv k s + (κ ^ 2 / 6) * G.arclengthInv k s ^ 3 -
      (κ * a / 8) * G.arclengthInv k s ^ 4)) =O[𝓝 0] (fun s ↦ s ^ 5) := by
    refine (isBigO_comp_of_linear (signedArclength_quartic_isBigO G k hf) hinv).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [signedArclength_arclengthInv G k (mem_arclength_image_of_abs_le_r₀ G k hs.le)]
  have hsub3 : (fun s ↦ G.arclengthInv k s - s) =O[𝓝 0] (fun s ↦ s ^ 3) :=
    (((hid.neg_left.trans (isBigO_pow_of_le (m := 3) (n := 5) (by omega))).add
      ((hinv.pow 3).const_mul_left (-(κ ^ 2 / 6)))).add
      (((hinv.pow 4).trans (isBigO_pow_of_le (m := 3) (n := 4) (by omega))).const_mul_left
        (κ * a / 8))).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  exact ((hid.neg_left.sub ((isBigO_pow_sub (m := 3) (by omega) hsub3 hinv
    (Asymptotics.isBigO_refl _ _)).const_mul_left (κ ^ 2 / 6))).add
    (((isBigO_pow_sub (m := 4) (by omega) hsub3 hinv (Asymptotics.isBigO_refl _ _)).trans
      (isBigO_pow_of_le (m := 5) (n := 6) (by omega))).const_mul_left (κ * a / 8))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma comp_quartic_isBigO5 {u v : ℝ → ℝ} {c₃ c₄ d₃ d₄ : ℝ}
    (hu : (fun x ↦ u x - (x + c₃ * x ^ 3 + c₄ * x ^ 4)) =O[𝓝 0] (fun x ↦ x ^ 5))
    (hv : (fun s ↦ v s - (s + d₃ * s ^ 3 + d₄ * s ^ 4)) =O[𝓝 0] (fun s ↦ s ^ 5)) :
    (fun s ↦ u (v s) - (s + (d₃ + c₃) * s ^ 3 + (d₄ + c₄) * s ^ 4)) =O[𝓝 0] (fun s ↦ s ^ 5) := by
  have hv3 : (fun s ↦ v s - s) =O[𝓝 0] (fun s ↦ s ^ 3) :=
    ((hv.trans (isBigO_pow_of_le (m := 3) (n := 5) (by omega))).add
      (((Asymptotics.isBigO_refl _ _).const_mul_left d₃).add
        ((isBigO_pow_of_le (m := 3) (n := 4) (by omega)).const_mul_left d₄))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hv_lin : v =O[𝓝 0] (fun s : ℝ ↦ s) :=
    ((by simpa [pow_one] using hv3.trans (isBigO_pow_of_le (m := 1) (n := 3) (by omega)) :
        (fun s ↦ v s - s) =O[𝓝 0] (fun s : ℝ ↦ s)).add (Asymptotics.isBigO_refl _ _)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  exact ((((isBigO_comp_of_linear hu hv_lin).add hv).add
    ((isBigO_pow_sub (m := 3) (by omega) hv3 hv_lin (Asymptotics.isBigO_refl _ _)
      ).const_mul_left c₃)).add (((isBigO_pow_sub (m := 4) (by omega) hv3 hv_lin
      (Asymptotics.isBigO_refl _ _)).trans (isBigO_pow_of_le (m := 5) (n := 6) (by omega))
      ).const_mul_left c₄)).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    EventuallyEq.rfl

private lemma scalarTransition_quartic_isBigO_of_c4 (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0) :
    (fun s ↦ G.scalarTransition k s -
        (s + G.cubicCoeff k * s ^ 3 + G.quarticCoeff k * s ^ 4)) =O[𝓝 0] (fun s ↦ s ^ 5) := by
  have hX := (normalTargetX_quartic_isBigO G k hf₀ hf₁).congr'
    (Eventually.of_forall fun x ↦ show G.normalTargetX k x - _ = G.normalTargetX k x -
      (x + (-(G.curvature k * (G.curvature (k + 1) - G.curvature k) / 2)) * x ^ 3 +
        (G.curvature k * (G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) / 6 +
          G.cubicBoundaryJet k * (G.curvature (k + 1) - G.curvature k) / 4) * x ^ 4) by ring)
    EventuallyEq.rfl
  have hinv := (arclengthInv_quartic_isBigO G k hf₀).congr'
    (Eventually.of_forall fun s ↦ show G.arclengthInv k s - _ = G.arclengthInv k s -
      (s + (-(G.curvature k ^ 2 / 6)) * s ^ 3 +
        (G.curvature k * G.cubicBoundaryJet k / 8) * s ^ 4) by ring) EventuallyEq.rfl
  have hs₁ := (signedArclength_quartic_isBigO G (k + 1) hf₁).congr'
    (Eventually.of_forall fun x ↦ show signedArclength (G.f (k + 1)) x - _ =
      signedArclength (G.f (k + 1)) x - (x + (G.curvature (k + 1) ^ 2 / 6) * x ^ 3 +
        (-(G.curvature (k + 1) * G.cubicBoundaryJet (k + 1) / 8)) * x ^ 4) by ring)
    EventuallyEq.rfl
  refine (comp_quartic_isBigO5 hs₁ (comp_quartic_isBigO5 hX hinv)).congr'
    (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [scalarTransition_def, cubicCoeff_def, quarticCoeff_def]; ring

/-- Cubic asymptotic normal form `G_k(s) = s + β_k s^3 + O(s^4)` for `C^4` boundary graphs. -/
theorem scalarTransition_cubic_isBigO (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0) :
    (fun s ↦ G.scalarTransition k s - (s + G.cubicCoeff k * s ^ 3))
      =O[𝓝 0] (fun s ↦ s ^ 4) :=
  (((scalarTransition_quartic_isBigO_of_c4 G k hf₀ hf₁).trans
    (isBigO_pow_of_le (m := 4) (n := 5) (by omega))).add
    ((Asymptotics.isBigO_refl _ _).const_mul_left (G.quarticCoeff k))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Exact identification `G.transitionTaylorCoeff k 3 = G.cubicCoeff k` for `C^4` graphs. -/
theorem transitionTaylorCoeff_three (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0) :
    G.transitionTaylorCoeff k 3 = G.cubicCoeff k := by
  have htay := taylor_isLittleO_at_zero
    ((contDiffAt_scalarTransition_zero G k (m := 3) (by omega) hf₀ hf₁).sub contDiffAt_id)
  let b : ℕ → ℝ := fun i ↦ if i = 3 then G.cubicCoeff k else 0
  have hb : (fun s ↦ (G.scalarTransition k s - s) - ∑ i ∈ Finset.range 4, b i * s ^ i)
      =o[𝓝 0] (fun s ↦ s ^ 3) := by
    refine ((scalarTransition_cubic_isBigO G k hf₀ hf₁).trans_isLittleO
      (isLittleO_pow_of_lt (m := 3) (n := 4) (by omega))).congr'
      (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
    dsimp only [b]; simp; ring
  simpa [transitionTaylorCoeff_def, b] using taylor_coeff_unique_of_isLittleO htay hb 3 le_rfl

/-- **Cubic tangency law**: if `G.f k` and `G.f (k + 1)` are `C^4` at `0`, then
`G.transitionTaylorCoeff k 3 = G.cubicCoeff k`, `G_k(s) = s + β_k s^3 + O(s^4)` as `s → 0`, and
for every parallel offset `d > 0` and `|s| ≤ G.r₀`, the first intersection of the forward offset
inward normal ray occurs at `d + u₀ > 0` with signed arclength `G.scalarTransition k s`. -/
theorem cubic_tangency_law (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0) :
    G.transitionTaylorCoeff k 3 = G.cubicCoeff k ∧
    ((fun s ↦ G.scalarTransition k s - (s + G.cubicCoeff k * s ^ 3))
      =O[𝓝 0] (fun s ↦ s ^ 4)) ∧
    (∀ d > 0, ∀ s, |s| ≤ G.r₀ →
      let x := G.arclengthInv k s; let c := graphPt (G.f k) x; let ν := outwardNormal (G.f k) x
      let u₀ := G.normalParam k x * Real.sqrt (1 + deriv (G.f k) x ^ 2)
      0 < d + u₀ ∧ (c + d • ν) - (d + u₀) • ν ∈ localBody G.ρ₀ (G.f (k + 1)) ∧
      (∀ t, 0 ≤ t → t < d + u₀ → (c + d • ν) - t • ν ∉ localBody G.ρ₀ (G.f (k + 1))) ∧
      signedArclength (G.f (k + 1)) (((c + d • ν) - (d + u₀) • ν) 0) =
        G.scalarTransition k s) := by
  refine ⟨transitionTaylorCoeff_three G k hf₀ hf₁, scalarTransition_cubic_isBigO G k hf₀ hf₁, ?_⟩
  intro d hd s hs x c ν u₀
  have hx_abs : |x| ≤ G.r₀ :=
    abs_le.2 (arclengthInv_mem_Icc G k (mem_arclength_image_of_abs_le_r₀ G k hs))
  obtain ⟨hpos, hmem, hfirst, hpt⟩ := geomTransition_offset_independence G k hx_abs hd
  refine ⟨hpos, hmem, hfirst, ?_⟩
  dsimp only [c, ν, u₀] at hpt ⊢
  rw [hpt, geomTransition_def, graphPt_zero, ← scalarTransition_def]

/-- Characterization of negativity `G.cubicCoeff k < 0` under nesting monotonicity. -/
theorem cubicCoeff_neg_iff (G : NestedConvexGraphs) (k : ℕ) :
    G.cubicCoeff k < 0 ↔
      G.curvature k < G.curvature (k + 1) ∧ G.curvature (k + 1) < 2 * G.curvature k := by
  have hmono := curvature_le_succ G k; rw [cubicCoeff_def]; constructor
  · intro hlt
    have hprod : (G.curvature (k + 1) - G.curvature k) *
        (G.curvature (k + 1) - 2 * G.curvature k) < 0 := by linarith
    have hpos : 0 < G.curvature (k + 1) - G.curvature k := lt_of_le_of_ne (sub_nonneg.mpr hmono)
      fun heq ↦ by rw [← heq, zero_mul] at hprod; exact lt_irrefl 0 hprod
    exact ⟨by linarith, by linarith [neg_of_mul_neg_right hprod hpos.le]⟩
  · rintro ⟨h1, h2⟩
    linarith [mul_neg_of_pos_of_neg (by linarith : 0 < G.curvature (k + 1) - G.curvature k)
      (by linarith : G.curvature (k + 1) - 2 * G.curvature k < 0)]

/-- Characterization of positivity `0 < G.cubicCoeff k` under nesting monotonicity. -/
theorem cubicCoeff_pos_iff (G : NestedConvexGraphs) (k : ℕ) :
    0 < G.cubicCoeff k ↔ 2 * G.curvature k < G.curvature (k + 1) := by
  have h0 := curvature_nonneg G k; have hmono := curvature_le_succ G k
  rw [cubicCoeff_def]; constructor
  · intro hgt
    have hprod : 0 < (G.curvature (k + 1) - G.curvature k) *
        (G.curvature (k + 1) - 2 * G.curvature k) := by linarith
    have hpos : 0 < G.curvature (k + 1) - G.curvature k := lt_of_le_of_ne (sub_nonneg.mpr hmono)
      fun heq ↦ by rw [← heq, zero_mul] at hprod; exact lt_irrefl 0 hprod
    linarith [pos_of_mul_pos_right hprod hpos.le]
  · intro hgt
    linarith [mul_pos (by linarith : 0 < G.curvature (k + 1) - G.curvature k)
      (by linarith : 0 < G.curvature (k + 1) - 2 * G.curvature k)]

/-- Characterization of vanishing `G.cubicCoeff k = 0`. -/
theorem cubicCoeff_eq_zero_iff (G : NestedConvexGraphs) (k : ℕ) :
    G.cubicCoeff k = 0 ↔
      G.curvature (k + 1) = G.curvature k ∨ G.curvature (k + 1) = 2 * G.curvature k := by
  rw [cubicCoeff_def, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]; norm_num

/-- Exact identification `G.transitionTaylorCoeff k 4 = G.quarticCoeff k` for `C^5` graphs. -/
theorem transitionTaylorCoeff_four (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 5 (G.f k) 0) (hf₁ : ContDiffAt ℝ 5 (G.f (k + 1)) 0) :
    G.transitionTaylorCoeff k 4 = G.quarticCoeff k := by
  have htay := taylor_isLittleO_at_zero
    ((contDiffAt_scalarTransition_zero G k (m := 4) (by omega) hf₀ hf₁).sub contDiffAt_id)
  let b : ℕ → ℝ := fun i ↦
    if i = 3 then G.cubicCoeff k else if i = 4 then G.quarticCoeff k else 0
  have hb : (fun s ↦ (G.scalarTransition k s - s) - ∑ i ∈ Finset.range 5, b i * s ^ i)
      =o[𝓝 0] (fun s ↦ s ^ 4) := by
    refine ((scalarTransition_quartic_isBigO_of_c4 G k
      (hf₀.of_le (by norm_num)) (hf₁.of_le (by norm_num))).trans_isLittleO
        (isLittleO_pow_of_lt (m := 4) (n := 5) (by omega))).congr'
      (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
    dsimp only [b]; simp [Finset.sum_range_succ]; ring
  simpa [transitionTaylorCoeff_def, b] using taylor_coeff_unique_of_isLittleO htay hb 4 le_rfl

/-- **Quartic normal-form proposition**: if `G.f k` and `G.f (k + 1)` are `C^5` at `0`, then
`G.transitionTaylorCoeff k 4 = G.quarticCoeff k` and
`G_k(s) = s + β_k s^3 + δ_k s^4 + O(s^5)` as `s → 0`. -/
theorem quartic_coefficient (G : NestedConvexGraphs) (k : ℕ)
    (hf₀ : ContDiffAt ℝ 5 (G.f k) 0) (hf₁ : ContDiffAt ℝ 5 (G.f (k + 1)) 0) :
    G.transitionTaylorCoeff k 4 = G.quarticCoeff k ∧
    ((fun s ↦ G.scalarTransition k s -
        (s + G.cubicCoeff k * s ^ 3 + G.quarticCoeff k * s ^ 4))
      =O[𝓝 0] (fun s ↦ s ^ 5)) :=
  ⟨transitionTaylorCoeff_four G k hf₀ hf₁,
   scalarTransition_quartic_isBigO_of_c4 G k (hf₀.of_le (by norm_num)) (hf₁.of_le (by norm_num))⟩

/-! ### Symmetry, symmetric normal form, jet-variation bounds, and cubic summability -/

private lemma deriv_odd_of_even_Ioo {r : ℝ} {f : ℝ → ℝ}
    (heven : ∀ x ∈ Set.Ioo (-r) r, f (-x) = f x) {x : ℝ} (hx : x ∈ Set.Ioo (-r) r) :
    deriv f (-x) = -deriv f x := by
  have hev : (fun t ↦ f (-t)) =ᶠ[𝓝 x] f := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) heven
  have hcomp := iteratedDeriv_comp_neg 1 f x
  simp only [iteratedDeriv_one, pow_one, neg_one_smul] at hcomp; linarith [hev.deriv_eq]

/-- Evenness `λ_k(-x) = λ_k(x)` of `normalParam` on `[-G.r₀, G.r₀]` under local even symmetry. -/
theorem normalParam_even_of_even (G : NestedConvexGraphs) (k : ℕ)
    (heven₀ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k (-x) = G.f k x)
    (heven₁ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f (k + 1) (-x) = G.f (k + 1) x)
    {x : ℝ} (hx : |x| ≤ G.r₀) : G.normalParam k (-x) = G.normalParam k x := by
  have hx_mem : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := abs_lt.1 (lt_of_le_of_lt hx G.r₀_lt)
  have harg : -x + G.normalParam k x * deriv (G.f k) (-x) =
      -(x + G.normalParam k x * deriv (G.f k) x) := by
    rw [deriv_odd_of_even_Ioo heven₀ hx_mem]; ring
  have hmem : -x + G.normalParam k x * deriv (G.f k) (-x) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := by
    have h0 := normalParam_target_mem_Ioo G k hx
    rw [harg]; exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
  have heq : G.f k (-x) - G.normalParam k x =
      G.f (k + 1) (-x + G.normalParam k x * deriv (G.f k) (-x)) := by
    rw [heven₀ x hx_mem, harg, heven₁ _ (normalParam_target_mem_Ioo G k hx)]
    exact normalParam_eq_graph G k hx
  exact (normalParam_unique G k (by rwa [abs_neg]) hmem heq).symm

/-- Oddness `X_k(-x) = -X_k(x)` of `normalTargetX` on `[-G.r₀, G.r₀]` under local even symmetry. -/
theorem normalTargetX_odd_of_even (G : NestedConvexGraphs) (k : ℕ)
    (heven₀ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k (-x) = G.f k x)
    (heven₁ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f (k + 1) (-x) = G.f (k + 1) x)
    {x : ℝ} (hx : |x| ≤ G.r₀) : G.normalTargetX k (-x) = -G.normalTargetX k x := by
  have hx_mem : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := abs_lt.1 (lt_of_le_of_lt hx G.r₀_lt)
  rw [normalTargetX_def, normalTargetX_def, normalParam_even_of_even G k heven₀ heven₁ hx,
    deriv_odd_of_even_Ioo heven₀ hx_mem]; ring

/-- Oddness `s(-x) = -s(x)` of `signedArclength f` on `Set.Ioo (-ρ₀) ρ₀` for locally even `f`. -/
theorem signedArclength_odd_of_even {ρ₀ : ℝ} {f : ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (heven : ∀ x ∈ Set.Ioo (-ρ₀) ρ₀, f (-x) = f x)
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ₀) ρ₀) : signedArclength f (-x) = -signedArclength f x := by
  have hsub : Set.uIcc 0 x ⊆ Set.Ioo (-ρ₀) ρ₀ :=
    (convex_Ioo (-ρ₀) ρ₀).ordConnected.uIcc_subset ⟨neg_lt_zero.mpr hρ₀, hρ₀⟩ hx
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (1 + deriv f u ^ 2)
  have hcongr : ∫ u in (0 : ℝ)..x, g u = ∫ u in (0 : ℝ)..x, g (-u) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      dsimp only [g]; rw [deriv_odd_of_even_Ioo heven (hsub hu), neg_sq]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) g
  rw [neg_zero, intervalIntegral.integral_symm 0 (-x)] at hcomp
  rw [signedArclength_def, signedArclength_def]
  change (∫ u in (0 : ℝ)..(-x), g u) = -(∫ u in (0 : ℝ)..x, g u)
  rw [hcongr, hcomp, neg_neg]

/-- Oddness `s_k⁻¹(-s) = -s_k⁻¹(s)` of `arclengthInv` on `[-G.r₀, G.r₀]` for locally even `f_k`. -/
theorem arclengthInv_odd_of_even (G : NestedConvexGraphs) (k : ℕ)
    (heven₀ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k (-x) = G.f k x)
    {s : ℝ} (hs : |s| ≤ G.r₀) : G.arclengthInv k (-s) = -G.arclengthInv k s := by
  have hs_mem := mem_arclength_image_of_abs_le_r₀ G k hs
  have hx_abs : |G.arclengthInv k s| ≤ G.r₀ := abs_le.2 (arclengthInv_mem_Icc G k hs_mem)
  have hs_neg : signedArclength (G.f k) (-G.arclengthInv k s) = -s := by
    rw [signedArclength_odd_of_even G.hρ₀ heven₀ (abs_lt.1 (lt_of_le_of_lt hx_abs G.r₀_lt)),
      signedArclength_arclengthInv G k hs_mem]
  rw [← hs_neg, arclengthInv_signedArclength G k (by rwa [abs_neg])]

/-- Oddness `G_k(-s) = -G_k(s)` of `scalarTransition` on `[-G.r₀, G.r₀]` under local even
symmetry of `G.f k` and `G.f (k + 1)`. -/
theorem scalarTransition_odd_of_even (G : NestedConvexGraphs) (k : ℕ)
    (heven₀ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k (-x) = G.f k x)
    (heven₁ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f (k + 1) (-x) = G.f (k + 1) x)
    {s : ℝ} (hs : |s| ≤ G.r₀) : G.scalarTransition k (-s) = -G.scalarTransition k s := by
  have hx_abs : |G.arclengthInv k s| ≤ G.r₀ :=
    abs_le.2 (arclengthInv_mem_Icc G k (mem_arclength_image_of_abs_le_r₀ G k hs))
  rw [scalarTransition_def, scalarTransition_def, arclengthInv_odd_of_even G k heven₀ hs,
    normalTargetX_odd_of_even G k heven₀ heven₁ hx_abs,
    signedArclength_odd_of_even G.hρ₀ heven₁ (normalTargetX_mem_Ioo G k hx_abs)]

private lemma iteratedDeriv_even_eq_zero_of_odd {g : ℝ → ℝ}
    (hodd : ∀ᶠ s in 𝓝 (0 : ℝ), g (-s) = -g s) (m : ℕ) : iteratedDeriv (2 * m) g 0 = 0 := by
  have h1 := (show (fun s ↦ g (-s)) =ᶠ[𝓝 (0 : ℝ)] -g from hodd).iteratedDeriv_eq (2 * m)
  rw [iteratedDeriv_comp_neg, iteratedDeriv_neg, neg_zero, pow_mul, neg_one_sq, one_pow,
    one_smul] at h1; linarith

/-- Vanishing of all even Taylor coefficients `G.transitionTaylorCoeff k (2 * m) = 0` under local
even symmetry of `G.f k` and `G.f (k + 1)`. -/
theorem transitionTaylorCoeff_even_eq_zero_of_even (G : NestedConvexGraphs) (k : ℕ)
    (heven₀ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k (-x) = G.f k x)
    (heven₁ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f (k + 1) (-x) = G.f (k + 1) x) (m : ℕ) :
    G.transitionTaylorCoeff k (2 * m) = 0 := by
  have hodd : ∀ᶠ s in 𝓝 (0 : ℝ),
      (fun u ↦ G.scalarTransition k u - u) (-s) = -(fun u ↦ G.scalarTransition k u - u) s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [scalarTransition_odd_of_even G k heven₀ heven₁ hs.le]; ring
  rw [transitionTaylorCoeff_def, iteratedDeriv_even_eq_zero_of_odd hodd m, zero_div]

/-- The quintic Taylor coefficient `γ_k = (G_k - Id)^{(5)}(0) / 5!`. -/
noncomputable def NestedConvexGraphs.quinticCoeff (G : NestedConvexGraphs) (k : ℕ) : ℝ :=
  G.transitionTaylorCoeff k 5

theorem quinticCoeff_def (G : NestedConvexGraphs) (k : ℕ) :
    G.quinticCoeff k = G.transitionTaylorCoeff k 5 := by rw [NestedConvexGraphs.quinticCoeff]

/-- Remainder `R_k(s) = G_k(s) - (s + β_k s^3 + γ_k s^5)` in the symmetric normal form. -/
noncomputable def NestedConvexGraphs.symmetricRemainder (G : NestedConvexGraphs) (k : ℕ)
    (s : ℝ) : ℝ :=
  G.scalarTransition k s - (s + G.cubicCoeff k * s ^ 3 + G.quinticCoeff k * s ^ 5)

theorem symmetricRemainder_def (G : NestedConvexGraphs) (k : ℕ) (s : ℝ) :
    G.symmetricRemainder k s =
      G.scalarTransition k s - (s + G.cubicCoeff k * s ^ 3 + G.quinticCoeff k * s ^ 5) := by
  rw [NestedConvexGraphs.symmetricRemainder]

/-- Decomposition `G_k(s) = s + β_k s^3 + γ_k s^5 + R_k(s)`. -/
theorem scalarTransition_eq_symmetricNormalForm (G : NestedConvexGraphs) (k : ℕ) (s : ℝ) :
    G.scalarTransition k s =
      s + G.cubicCoeff k * s ^ 3 + G.quinticCoeff k * s ^ 5 + G.symmetricRemainder k s := by
  rw [symmetricRemainder_def]; ring

private lemma symmetric_taylor6_sum_eq (G : NestedConvexGraphs) (k : ℕ)
    (heven₀ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k (-x) = G.f k x)
    (heven₁ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f (k + 1) (-x) = G.f (k + 1) x)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0)
    (hcd5 : ContDiffAt ℝ 5 (G.scalarTransition k) 0) (s : ℝ) :
    ∑ i ∈ Finset.range 7,
        (iteratedDeriv i (G.scalarTransition k) 0 / (i.factorial : ℝ)) * s ^ i =
      s + G.cubicCoeff k * s ^ 3 + G.quinticCoeff k * s ^ 5 := by
  have hoddG : ∀ᶠ u in 𝓝 (0 : ℝ), G.scalarTransition k (-u) = -G.scalarTransition k u := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    exact scalarTransition_odd_of_even G k heven₀ heven₁ hu.le
  have h0 : iteratedDeriv 0 (G.scalarTransition k) 0 = 0 := by simp
  have h2 := iteratedDeriv_even_eq_zero_of_odd hoddG 1
  have h4 := iteratedDeriv_even_eq_zero_of_odd hoddG 2
  have h6 := iteratedDeriv_even_eq_zero_of_odd hoddG 3
  have h1 : iteratedDeriv 1 (G.scalarTransition k) 0 / ((1 : ℕ).factorial : ℝ) = 1 := by
    have hpt := (parabolic_tangency G k (hf₀.of_le (by norm_num)) (hf₁.of_le (by norm_num))).2.2.1
    simp [iteratedDeriv_one, hpt]
  have hsub_id : ∀ (n : ℕ), 2 ≤ n → n ≤ 5 →
      iteratedDeriv n (fun u ↦ G.scalarTransition k u - u) 0 =
        iteratedDeriv n (G.scalarTransition k) 0 := fun n hn hle ↦ by
    have hcd : ContDiffAt ℝ n (G.scalarTransition k) 0 := hcd5.of_le (by norm_cast)
    have hs : iteratedDeriv n (fun u ↦ G.scalarTransition k u - u) 0 =
        iteratedDeriv n (G.scalarTransition k) 0 - iteratedDeriv n (fun u : ℝ ↦ u) 0 :=
      iteratedDeriv_fun_sub hcd contDiffAt_id
    rw [hs, iteratedDeriv_fun_id_zero, ite_eq_right (by omega), sub_zero]
  have h3 : iteratedDeriv 3 (G.scalarTransition k) 0 / ((3 : ℕ).factorial : ℝ) =
      G.cubicCoeff k := by
    rw [← hsub_id 3 (by omega) (by omega), ← transitionTaylorCoeff_def,
      transitionTaylorCoeff_three G k hf₀ hf₁]
  have h5 : iteratedDeriv 5 (G.scalarTransition k) 0 / ((5 : ℕ).factorial : ℝ) =
      G.quinticCoeff k := by
    rw [← hsub_id 5 (by omega) (by omega), ← transitionTaylorCoeff_def, quinticCoeff_def]
  simp only [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, h6]; ring

/-- **Symmetric parabolic normal form (`C^6` case)**: under local even symmetry of `G.f k` and
`G.f (k + 1)` (`C^4` at `0`) and `ContDiffAt ℝ 6 (G.scalarTransition k) 0`,
`G_k(s) = s + β_k s^3 + γ_k s^5 + R_k(s)` with `β_k = G.cubicCoeff k` and `R_k(s) = o(|s|^6)`. -/
theorem symmetric_normal_form (G : NestedConvexGraphs) (k : ℕ)
    (heven₀ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k (-x) = G.f k x)
    (heven₁ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f (k + 1) (-x) = G.f (k + 1) x)
    (hf₀ : ContDiffAt ℝ 4 (G.f k) 0) (hf₁ : ContDiffAt ℝ 4 (G.f (k + 1)) 0)
    (hcd6 : ContDiffAt ℝ 6 (G.scalarTransition k) 0) :
    (∀ s, G.scalarTransition k s =
      s + G.cubicCoeff k * s ^ 3 + G.quinticCoeff k * s ^ 5 + G.symmetricRemainder k s) ∧
    G.transitionTaylorCoeff k 3 = G.cubicCoeff k ∧
    (G.symmetricRemainder k =o[𝓝 0] (fun s : ℝ ↦ |s| ^ 6)) :=
  ⟨scalarTransition_eq_symmetricNormalForm G k, transitionTaylorCoeff_three G k hf₀ hf₁,
   (taylor_isLittleO_at_zero hcd6).congr'
     (Eventually.of_forall fun s ↦ by
       dsimp only
       rw [symmetric_taylor6_sum_eq G k heven₀ heven₁ hf₀ hf₁ (hcd6.of_le (by norm_num)) s,
         ← symmetricRemainder_def])
     (Eventually.of_forall fun s ↦ by
       dsimp only; rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, ← sq_abs s]; ring)⟩

/-- **Uniform seventh-order Taylor remainder**: under local even symmetry, `C^4` boundary graphs
at `0`, and a uniform bound `|G_k^{(7)}(s)| ≤ M₇` on `(-r, r)`, `|R_k(s)| ≤ C |s|^7` with
`C = M₇ / 7!` independent of `k`. -/
theorem symmetric_normal_form_uniform_remainder (G : NestedConvexGraphs) {r M₇ : ℝ}
    (hr : 0 < r) (hM₇ : 0 ≤ M₇)
    (heven : ∀ k, ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k (-x) = G.f k x)
    (hreg4 : ∀ k, ContDiffAt ℝ 4 (G.f k) 0)
    (hcd7 : ∀ k, ContDiffOn ℝ 7 (G.scalarTransition k) (Set.Ioo (-r) r))
    (hbd7 : ∀ k, ∀ s ∈ Set.Ioo (-r) r, |iteratedDeriv 7 (G.scalarTransition k) s| ≤ M₇) :
    ∃ C ≥ 0, ∀ k, ∀ s ∈ Set.Ioo (-r) r, |G.symmetricRemainder k s| ≤ C * |s| ^ 7 := by
  refine ⟨M₇ / ((7 : ℕ).factorial : ℝ), by positivity, fun k s hs ↦ ?_⟩
  have hcd5 : ContDiffAt ℝ 5 (G.scalarTransition k) 0 :=
    ((hcd7 k).of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩)
  have hbound := taylor_lagrange_bound_Ioo (n := 6) hr hM₇ (hcd7 k) (hbd7 k) hs
  rwa [symmetric_taylor6_sum_eq G k (heven k) (heven (k + 1)) (hreg4 k) (hreg4 (k + 1)) hcd5 s,
    ← symmetricRemainder_def] at hbound

/-! ### Explicit jet-variation bounds and unconditional cubic summability -/

/-- Exact curvature-variation bound `|β_k| ≤ (M₂ / 2) * (κ_{k+1} - κ_k)`. -/
theorem abs_cubicCoeff_le (G : NestedConvexGraphs) (k : ℕ) :
    |G.cubicCoeff k| ≤ (G.M₂ / 2) * (G.curvature (k + 1) - G.curvature k) := by
  have hdiff : 0 ≤ G.curvature (k + 1) - G.curvature k := sub_nonneg.mpr (curvature_le_succ G k)
  have hfac : |G.curvature (k + 1) - 2 * G.curvature k| ≤ 3 * G.M₂ := by
    rw [abs_le]; constructor <;>
      linarith [curvature_nonneg G k, curvature_nonneg G (k + 1),
        curvature_le_M2 G k, curvature_le_M2 G (k + 1)]
  rw [cubicCoeff_def, abs_div, abs_mul, abs_of_nonneg hdiff,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  linarith [mul_le_mul_of_nonneg_left hfac hdiff]

/-- Explicit jet-variation bound on `|G.quarticCoeff k|` when `|a_k| ≤ M₃`. -/
theorem abs_quarticCoeff_le (G : NestedConvexGraphs) (k : ℕ) {M₃ : ℝ}
    (ha₀ : |G.cubicBoundaryJet k| ≤ M₃) :
    |G.quarticCoeff k| ≤
      max (M₃ / 8) ((7 * G.M₂) / 24) *
        (|G.curvature (k + 1) - G.curvature k| +
          |G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k|) := by
  have hlin : |4 * G.curvature k - 3 * G.curvature (k + 1)| ≤ 7 * G.M₂ := by
    rw [abs_le]; constructor <;>
      linarith [curvature_nonneg G k, curvature_nonneg G (k + 1),
        curvature_le_M2 G k, curvature_le_M2 G (k + 1)]
  rw [quarticCoeff_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have htri := abs_add_le
    (3 * G.cubicBoundaryJet k * (G.curvature (k + 1) - G.curvature k))
    ((G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) *
      (4 * G.curvature k - 3 * G.curvature (k + 1)))
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
  nlinarith [mul_le_mul_of_nonneg_right hlin (abs_nonneg (G.cubicBoundaryJet (k + 1) -
      G.cubicBoundaryJet k)), le_max_left (M₃ / 8) ((7 * G.M₂) / 24),
    le_max_right (M₃ / 8) ((7 * G.M₂) / 24), abs_nonneg (G.curvature (k + 1) - G.curvature k),
    abs_nonneg (G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k)]

/-- Uniform jet-variation bound `|γ_k| ≤ C * ‖J_0^7 f_{k+1} - J_0^7 f_k‖` for `G.quinticCoeff`. -/
theorem abs_quinticCoeff_le (G : NestedConvexGraphs) {B : ℝ}
    (hreg : ∀ k, ContDiffAt ℝ 7 (G.f k) 0)
    (hbdd : ∀ k, ‖boundaryJet 7 (G.f k)‖ ≤ B) :
    ∃ C ≥ 0, ∀ k, |G.quinticCoeff k| ≤
      C * ‖boundaryJet 7 (G.f (k + 1)) - boundaryJet 7 (G.f k)‖ :=
  abs_transitionTaylorCoeff_le G 5 hreg hbdd

/-- Convergence `G.quarticCoeff k → 0` whenever the third boundary jets `a_k` converge. -/
theorem tendsto_quarticCoeff_zero_of_tendsto (G : NestedConvexGraphs)
    (ha_conv : ∃ a_lim, Tendsto G.cubicBoundaryJet atTop (𝓝 a_lim)) :
    Tendsto G.quarticCoeff atTop (𝓝 0) := by
  have hκ := tendsto_atTop_ciSup (curvature_mono G)
    ⟨G.M₂, by rintro _ ⟨k, rfl⟩; exact curvature_le_M2 G k⟩
  have hκ₁ := (Filter.tendsto_add_atTop_iff_nat 1).mpr hκ
  obtain ⟨a_lim, ha_lim⟩ := ha_conv
  have hκd : Tendsto (fun k ↦ G.curvature (k + 1) - G.curvature k) atTop (𝓝 0) := by
    simpa [sub_self] using hκ₁.sub hκ
  have had : Tendsto (fun k ↦ G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) atTop (𝓝 0) := by
    simpa [sub_self] using ((Filter.tendsto_add_atTop_iff_nat 1).mpr ha_lim).sub ha_lim
  have hnum : Tendsto (fun k ↦ (3 * G.cubicBoundaryJet k * (G.curvature (k + 1) - G.curvature k) +
      (G.cubicBoundaryJet (k + 1) - G.cubicBoundaryJet k) *
        (4 * G.curvature k - 3 * G.curvature (k + 1))) / 24) atTop (𝓝 0) := by
    simpa using ((((tendsto_const_nhds (x := (3 : ℝ)).mul ha_lim).mul hκd).add
      (had.mul ((tendsto_const_nhds (x := (4 : ℝ)).mul hκ).sub
        (tendsto_const_nhds (x := (3 : ℝ)).mul hκ₁)))).div_const (24 : ℝ))
  exact hnum.congr fun k ↦ (quarticCoeff_def G k).symm

/-- Convergence `G.quinticCoeff k → 0` when each `G.f k` is `C^7` at `0` and the 7-jets
`boundaryJet 7 (G.f k)` converge. -/
theorem tendsto_quinticCoeff_zero_of_tendsto_jet (G : NestedConvexGraphs)
    (hreg : ∀ k, ContDiffAt ℝ 7 (G.f k) 0)
    (hconv : ∃ v_lim, Tendsto (fun k ↦ boundaryJet 7 (G.f k)) atTop (𝓝 v_lim)) :
    Tendsto G.quinticCoeff atTop (𝓝 0) :=
  tendsto_transitionTaylorCoeff_zero_of_tendsto_jet G 5 hreg hconv

/-- **Absolute summability of the cubic coefficients**: unconditionally under `NestedConvexGraphs`,
`0 ≤ κ_k ≤ M₂`, `κ_k ≤ κ_{k+1}`, `|β_k| ≤ (M₂ / 2) * (κ_{k+1} - κ_k)`, `Summable (|β_k|)`, and
`∑' k, |β_k| ≤ (M₂ / 2) * (κ_∞ - κ_0)` with `κ_∞ = lim κ_k ≤ M₂`. -/
theorem cubic_summability (G : NestedConvexGraphs) :
    (∀ k, 0 ≤ G.curvature k ∧ G.curvature k ≤ G.M₂ ∧ G.curvature k ≤ G.curvature (k + 1)) ∧
    (∀ k, |G.cubicCoeff k| ≤ (G.M₂ / 2) * (G.curvature (k + 1) - G.curvature k)) ∧
    Summable (fun k ↦ |G.cubicCoeff k|) ∧
    ∃ κ_inf : ℝ, Tendsto G.curvature atTop (𝓝 κ_inf) ∧ κ_inf ≤ G.M₂ ∧
      ∑' k, |G.cubicCoeff k| ≤ (G.M₂ / 2) * (κ_inf - G.curvature 0) := by
  have hbdd : BddAbove (Set.range G.curvature) :=
    ⟨G.M₂, by rintro _ ⟨k, rfl⟩; exact curvature_le_M2 G k⟩
  set κ_inf := ⨆ k, G.curvature k
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, |G.cubicCoeff k| ≤ (G.M₂ / 2) * (κ_inf - G.curvature 0) := fun N ↦ by
    have htele : ∑ k ∈ Finset.range N, (G.M₂ / 2) * (G.curvature (k + 1) - G.curvature k) =
        (G.M₂ / 2) * (G.curvature N - G.curvature 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub G.curvature N]
    exact ((Finset.sum_le_sum fun k _ ↦ abs_cubicCoeff_le G k).trans_eq htele).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_ciSup hbdd N]) (by linarith [G.hM₂]))
  have hsum := summable_of_sum_range_le (fun k ↦ abs_nonneg (G.cubicCoeff k)) hpartial
  exact ⟨fun k ↦ ⟨curvature_nonneg G k, curvature_le_M2 G k, curvature_le_succ G k⟩,
    abs_cubicCoeff_le G, hsum, κ_inf, tendsto_atTop_ciSup (curvature_mono G) hbdd,
    ciSup_le (curvature_le_M2 G), hsum.tsum_le_of_sum_range_le hpartial⟩

/-- Summability of the signed cubic coefficients `G.cubicCoeff`. -/
theorem summable_cubicCoeff (G : NestedConvexGraphs) : Summable G.cubicCoeff :=
  (cubic_summability G).2.2.1.of_abs

/-- Summability of `k ↦ G.transitionTaylorCoeff k 3` (and its absolute values) for `C^4` graphs. -/
theorem summable_transitionTaylorCoeff_three (G : NestedConvexGraphs)
    (hreg : ∀ k, ContDiffAt ℝ 4 (G.f k) 0) :
    Summable (fun k ↦ |G.transitionTaylorCoeff k 3|) ∧
    Summable (fun k ↦ G.transitionTaylorCoeff k 3) := by
  have hpt : ∀ k, G.transitionTaylorCoeff k 3 = G.cubicCoeff k :=
    fun k ↦ transitionTaylorCoeff_three G k (hreg k) (hreg (k + 1))
  exact ⟨(cubic_summability G).2.2.1.congr fun k ↦ by rw [hpt k],
    (summable_cubicCoeff G).congr fun k ↦ (hpt k).symm⟩

/-- Impossibility of a nonsummable harmonic cubic drift `-β_k ~ c / k` (`c > 0`). -/
theorem not_cubicCoeff_asymptotic_harmonic (G : NestedConvexGraphs) {c : ℝ} (hc : 0 < c) :
    ¬ Tendsto (fun k : ℕ ↦ -(G.cubicCoeff k) * (k : ℝ)) atTop (𝓝 c) := by
  intro hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <| hlim.eventually
    (Filter.mem_of_superset (Icc_mem_nhds (by linarith : c / 2 < c) (by linarith : c < c + 1))
      fun _ hx ↦ hx.1)
  have hdom : ∀ k : ℕ, N + 1 ≤ k → (c / 2) * ((k : ℝ)⁻¹) ≤ |G.cubicCoeff k| := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_right (hN k (by omega)) (inv_nonneg.mpr hk_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hk_pos.ne', mul_one] at hmul; exact hmul.trans (neg_le_abs _)
  have hsum_tail : Summable (fun k : ℕ ↦ (c / 2) * (((k + (N + 1) : ℕ) : ℝ)⁻¹)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ hdom (k + (N + 1)) (by omega))
      ((summable_nat_add_iff (N + 1)).mpr (cubic_summability G).2.2.1)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N + 1)).mp <|
    (hsum_tail.mul_left (c / 2)⁻¹).congr fun k ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (by linarith : c / 2 ≠ 0), one_mul])

/-! ### Explicit quintic normal form for quadratic boundary germs -/

/-- Cubic polynomial `Q(a, b) = -3 b^3 - 33 a b^2 + 47 a^2 b + 17 a^3` in `parabolic_quintic`. -/
def parabolicQ (a b : ℝ) : ℝ :=
  -3 * b ^ 3 - 33 * a * b ^ 2 + 47 * a ^ 2 * b + 17 * a ^ 3

theorem parabolicQ_def (a b : ℝ) :
    parabolicQ a b = -3 * b ^ 3 - 33 * a * b ^ 2 + 47 * a ^ 2 * b + 17 * a ^ 3 := by rw [parabolicQ]

/-- Closed-form quintic coefficient `γ(a, b) = (b - a) * Q(a, b) / 120` for quadratic germs. -/
noncomputable def parabolicQuinticFormula (a b : ℝ) : ℝ :=
  (b - a) * parabolicQ a b / 120

theorem parabolicQuinticFormula_def (a b : ℝ) :
    parabolicQuinticFormula a b = (b - a) * parabolicQ a b / 120 := by rw [parabolicQuinticFormula]

/-- Expanded quintic polynomial identity
`120 * parabolicQuinticFormula a b = -3 b^4 - 30 a b^3 + 80 a^2 b^2 - 30 a^3 b - 17 a^4`. -/
theorem parabolicQuinticFormula_mul_120 (a b : ℝ) :
    120 * parabolicQuinticFormula a b =
      -3 * b ^ 4 - 30 * a * b ^ 3 + 80 * a ^ 2 * b ^ 2 - 30 * a ^ 3 * b - 17 * a ^ 4 := by
  rw [parabolicQuinticFormula_def, parabolicQ_def]; ring

/-- Diagonal vanishing `parabolicQuinticFormula a a = 0`. -/
@[simp]
theorem parabolicQuinticFormula_self (a : ℝ) : parabolicQuinticFormula a a = 0 := by
  rw [parabolicQuinticFormula_def]; ring

/-- Curvature-ratio factorization
`γ(a, b) = (a^4 / 120) * (r - 1) * (-3 r^3 - 33 r^2 + 47 r + 17)` for `r = b / a`, `a ≠ 0`. -/
theorem parabolicQuinticFormula_ratio {a b : ℝ} (ha : a ≠ 0) :
    let r := b / a
    parabolicQuinticFormula a b =
      (a ^ 4 / 120) * (r - 1) * (-3 * r ^ 3 - 33 * r ^ 2 + 47 * r + 17) := by
  intro r; rw [parabolicQuinticFormula_def, parabolicQ_def]; dsimp only [r]; field_simp [ha]

/-- Vanishing of `parabolicQuinticFormula (a k) (b k)` as `b k - a k → 0` with uniformly bounded
curvatures. -/
theorem tendsto_parabolicQuinticFormula_zero {a b : ℕ → ℝ} {B : ℝ}
    (ha : ∀ k, |a k| ≤ B) (hb : ∀ k, |b k| ≤ B)
    (hdiff : Tendsto (fun k ↦ b k - a k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ parabolicQuinticFormula (a k) (b k)) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg (a 0)).trans (ha 0)
  have hQ_bd : ∀ k, |parabolicQ (a k) (b k)| ≤ 100 * B ^ 3 := fun k ↦ by
    have hmul3 : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x| * |y| ^ 2 ≤ B ^ 3 := fun x y hx hy ↦ by
      have := mul_le_mul hx (pow_le_pow_left₀ (abs_nonneg y) hy 2) (sq_nonneg _) hB
      linarith [show B * B ^ 2 = B ^ 3 by ring]
    rw [parabolicQ_def]
    have h1 := abs_add_le (-3 * b k ^ 3 - 33 * a k * b k ^ 2 + 47 * a k ^ 2 * b k) (17 * a k ^ 3)
    have h2 := abs_add_le (-3 * b k ^ 3 - 33 * a k * b k ^ 2) (47 * a k ^ 2 * b k)
    have h3 := abs_sub (-3 * b k ^ 3) (33 * a k * b k ^ 2)
    simp only [abs_mul, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 33), abs_of_pos (by norm_num : (0 : ℝ) < 47),
      abs_of_pos (by norm_num : (0 : ℝ) < 17)] at h1 h2 h3
    nlinarith [pow_le_pow_left₀ (abs_nonneg (a k)) (ha k) 3,
      pow_le_pow_left₀ (abs_nonneg (b k)) (hb k) 3,
      hmul3 (a k) (b k) (ha k) (hb k), hmul3 (b k) (a k) (hb k) (ha k)]
  refine squeeze_zero_norm (fun k ↦ ?_)
    (by simpa using (tendsto_const_nhds (x := 100 * B ^ 3 / 120).mul hdiff.abs))
  rw [Real.norm_eq_abs, parabolicQuinticFormula_def, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 120)]
  calc |b k - a k| * |parabolicQ (a k) (b k)| / 120
      ≤ |b k - a k| * (100 * B ^ 3) / 120 := by gcongr; exact hQ_bd k
    _ = (100 * B ^ 3 / 120) * |b k - a k| := by ring

/-- Off-diagonal zero of the parabolic quintic factor: there exists a root `r ∈ (1.54, 1.55)`
of `-3 r^3 - 33 r^2 + 47 r + 17 = 0`, so `parabolicQuinticFormula a (r * a) = 0`. -/
theorem exists_secondary_zero_parabolicQuinticFormula :
    ∃ r ∈ Set.Ioo (154 / 100 : ℝ) (155 / 100),
      -3 * r ^ 3 - 33 * r ^ 2 + 47 * r + 17 = 0 ∧
      ∀ a : ℝ, parabolicQuinticFormula a (r * a) = 0 := by
  let p : ℝ → ℝ := fun r ↦ -3 * r ^ 3 - 33 * r ^ 2 + 47 * r + 17
  have hp_l : 0 < p (154 / 100) := by dsimp only [p]; norm_num
  have hp_r : p (155 / 100) < 0 := by dsimp only [p]; norm_num
  obtain ⟨r, hr_Icc, hpr⟩ := intermediate_value_Icc' (by norm_num : (154 / 100 : ℝ) ≤ 155 / 100)
    (by dsimp only [p]; fun_prop : ContinuousOn p _) ⟨hp_r.le, hp_l.le⟩
  refine ⟨r, ⟨lt_of_le_of_ne hr_Icc.1 (fun h ↦ by rw [← h] at hpr; linarith),
    lt_of_le_of_ne hr_Icc.2 (fun h ↦ by rw [h] at hpr; linarith)⟩, hpr, fun a ↦ ?_⟩
  rw [parabolicQuinticFormula_def, parabolicQ_def]
  have hid : (r * a - a) * (-3 * (r * a) ^ 3 - 33 * a * (r * a) ^ 2 +
      47 * a ^ 2 * (r * a) + 17 * a ^ 3) / 120 = (a ^ 4 / 120) * (r - 1) * p r := by
    dsimp only [p]; ring
  rw [hid, hpr, mul_zero]

/-- Seventh-order signed arclength expansion
`s_κ(x) = x + (κ^2 / 6) x^3 - (κ^4 / 40) x^5 + O(x^7)` for `x ↦ -(κ / 2) x^2`. -/
theorem signedArclength_quadratic_isBigO (κ : ℝ) :
    (fun x ↦ signedArclength (fun t ↦ -(κ / 2) * t ^ 2) x -
        (x + (κ ^ 2 / 6) * x ^ 3 - (κ ^ 4 / 40) * x ^ 5)) =O[𝓝 0] (fun x ↦ x ^ 7) := by
  have hderiv : ∀ u : ℝ, deriv (fun t : ℝ ↦ -(κ / 2) * t ^ 2) u = -(κ * u) := fun u ↦ by
    convert ((hasDerivAt_pow 2 u).const_mul (-(κ / 2))).deriv using 1; ring
  let poly : ℝ → ℝ := fun u ↦ 1 + (κ ^ 2 / 2) * u ^ 2 - (κ ^ 4 / 8) * u ^ 4
  have hintegrand : (fun u ↦ Real.sqrt (1 + κ ^ 2 * u ^ 2) - poly u) =O[𝓝 0] (fun u ↦ u ^ 6) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨κ ^ 6 / 16, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (|κ| + 1))] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    have hku : |κ| * |u| ≤ 1 := (mul_le_mul_of_nonneg_left hu.le (abs_nonneg κ)).trans
      (by rw [mul_one_div, div_le_one (by positivity : 0 < |κ| + 1)]; linarith)
    have ht1 : κ ^ 2 * u ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |κ| * |u|) hku 2
      rwa [mul_pow, sq_abs, sq_abs, one_pow] at hsq
    have hb := abs_sqrt_one_add_sub_quad (by positivity : 0 ≤ κ ^ 2 * u ^ 2) ht1
    rw [show 1 + κ ^ 2 * u ^ 2 / 2 - (κ ^ 2 * u ^ 2) ^ 2 / 8 = poly u by
      dsimp only [poly]; ring] at hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc |Real.sqrt (1 + κ ^ 2 * u ^ 2) - poly u| ≤ (κ ^ 2 * u ^ 2) ^ 3 / 16 := hb
      _ = (κ ^ 6 / 16) * |u| ^ 6 := by
          rw [show (κ ^ 2 * u ^ 2) ^ 3 = κ ^ 6 * (u ^ 2) ^ 3 by ring, ← sq_abs u]; ring
  refine (integral_isBigO_pow hintegrand).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  have hP_d : ∀ u : ℝ, HasDerivAt
      (fun t ↦ t + (κ ^ 2 / 6) * t ^ 3 - (κ ^ 4 / 40) * t ^ 5) (poly u) u := fun u ↦ by
    have h1 := ((hasDerivAt_id' u).fun_add ((hasDerivAt_pow 3 u).const_mul (κ ^ 2 / 6))).fun_sub
      ((hasDerivAt_pow 5 u).const_mul (κ ^ 4 / 40))
    convert h1 using 1; dsimp only [poly]; ring
  have hint_poly : IntervalIntegrable poly MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous poly).intervalIntegrable 0 x
  have hint_P : ∫ u in (0 : ℝ)..x, poly u = x + (κ ^ 2 / 6) * x ^ 3 - (κ ^ 4 / 40) * x ^ 5 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_d u) hint_poly
  have hfn_eq : (fun u ↦ Real.sqrt (1 + deriv (fun t : ℝ ↦ -(κ / 2) * t ^ 2) u ^ 2)) =
      fun u ↦ Real.sqrt (1 + κ ^ 2 * u ^ 2) := funext fun u ↦ by rw [hderiv u]; ring_nf
  dsimp only
  rw [intervalIntegral.integral_sub ((Continuous.sqrt (by fun_prop)).intervalIntegrable 0 x)
    hint_poly, hint_P, signedArclength_def, hfn_eq]

private lemma quad_arclengthInv_isBigO7 (G : NestedConvexGraphs) (k : ℕ) {a : ℝ}
    (hs₀ : (fun x ↦ signedArclength (G.f k) x -
        (x + (a ^ 2 / 6) * x ^ 3 - (a ^ 4 / 40) * x ^ 5)) =O[𝓝 0] (fun x ↦ x ^ 7)) :
    (fun s ↦ G.arclengthInv k s -
        (s - (a ^ 2 / 6) * s ^ 3 + (13 * a ^ 4 / 120) * s ^ 5)) =O[𝓝 0] (fun s ↦ s ^ 7) := by
  have hinv := arclengthInv_isBigO_linear G k
  have hid : (fun s ↦ s - (G.arclengthInv k s + (a ^ 2 / 6) * G.arclengthInv k s ^ 3 -
      (a ^ 4 / 40) * G.arclengthInv k s ^ 5)) =O[𝓝 0] (fun s ↦ s ^ 7) := by
    refine (isBigO_comp_of_linear hs₀ hinv).congr' ?_ EventuallyEq.rfl
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [signedArclength_arclengthInv G k (mem_arclength_image_of_abs_le_r₀ G k hs.le)]
  have hsub3 : (fun s ↦ G.arclengthInv k s - s) =O[𝓝 0] (fun s ↦ s ^ 3) :=
    (((hid.neg_left.trans (isBigO_pow_of_le (m := 3) (n := 7) (by omega))).add
      ((hinv.pow 3).const_mul_left (-(a ^ 2 / 6)))).add
      (((hinv.pow 5).trans (isBigO_pow_of_le (m := 3) (n := 5) (by omega))).const_mul_left
        (a ^ 4 / 40))).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hsub5 : (fun s ↦ G.arclengthInv k s - (s - (a ^ 2 / 6) * s ^ 3))
      =O[𝓝 0] (fun s ↦ s ^ 5) :=
    (((hid.neg_left.trans (isBigO_pow_of_le (m := 5) (n := 7) (by omega))).sub
      ((isBigO_pow_sub (m := 3) (by omega) hsub3 hinv (Asymptotics.isBigO_refl _ _)
        ).const_mul_left (a ^ 2 / 6))).add
      ((hinv.pow 5).const_mul_left (a ^ 4 / 40))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  let pInv : ℝ → ℝ := fun s ↦ s - (a ^ 2 / 6) * s ^ 3
  have hpInv : pInv =O[𝓝 0] (fun s : ℝ ↦ s) := (Asymptotics.isBigO_refl _ _).sub
    (by simpa [pow_one] using (isBigO_pow_of_le (m := 1) (n := 3) (by omega)).const_mul_left _)
  have hpoly7 : (fun s : ℝ ↦ (a ^ 2 / 6) * (pInv s ^ 3 - (s ^ 3 - (a ^ 2 / 2) * s ^ 5)))
      =O[𝓝 0] (fun s ↦ s ^ 7) :=
    (((Asymptotics.isBigO_refl (fun s : ℝ ↦ s ^ 7) (𝓝 0)).const_mul_left
      ((a ^ 2 / 6) * (a ^ 4 / 12))).add
      ((isBigO_pow_of_le (m := 7) (n := 9) (by omega)).const_mul_left
        ((a ^ 2 / 6) * (-(a ^ 6 / 216))))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [pInv]; ring) EventuallyEq.rfl
  exact (((hid.neg_left.sub ((isBigO_pow_sub (m := 3) (by omega) hsub5 hinv hpInv
    ).const_mul_left (a ^ 2 / 6))).sub hpoly7).add
    ((isBigO_pow_sub (m := 5) (by omega) hsub3 hinv (Asymptotics.isBigO_refl _ _)
      ).const_mul_left (a ^ 4 / 40))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [pInv]; ring) EventuallyEq.rfl

private lemma comp_odd5_isBigO7 {u v : ℝ → ℝ} {c₃ c₅ d₃ d₅ : ℝ}
    (hu : (fun x ↦ u x - (x + c₃ * x ^ 3 + c₅ * x ^ 5)) =O[𝓝 0] (fun x ↦ x ^ 7))
    (hv : (fun s ↦ v s - (s + d₃ * s ^ 3 + d₅ * s ^ 5)) =O[𝓝 0] (fun s ↦ s ^ 7)) :
    (fun s ↦ u (v s) - (s + (d₃ + c₃) * s ^ 3 + (d₅ + 3 * c₃ * d₃ + c₅) * s ^ 5))
      =O[𝓝 0] (fun s ↦ s ^ 7) := by
  let pv : ℝ → ℝ := fun s ↦ s + d₃ * s ^ 3
  have hpv : pv =O[𝓝 0] (fun s : ℝ ↦ s) := (Asymptotics.isBigO_refl _ _).add
    (by simpa [pow_one] using (isBigO_pow_of_le (m := 1) (n := 3) (by omega)).const_mul_left _)
  have hv5 : (fun s ↦ v s - pv s) =O[𝓝 0] (fun s ↦ s ^ 5) :=
    ((hv.trans (isBigO_pow_of_le (m := 5) (n := 7) (by omega))).add
      ((Asymptotics.isBigO_refl _ _).const_mul_left d₅)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [pv]; ring) EventuallyEq.rfl
  have hv3 : (fun s ↦ v s - s) =O[𝓝 0] (fun s ↦ s ^ 3) :=
    ((hv5.trans (isBigO_pow_of_le (m := 3) (n := 5) (by omega))).add
      ((Asymptotics.isBigO_refl _ _).const_mul_left d₃)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [pv]; ring) EventuallyEq.rfl
  have hv_lin : v =O[𝓝 0] (fun s : ℝ ↦ s) :=
    ((by simpa [pow_one] using hv3.trans (isBigO_pow_of_le (m := 1) (n := 3) (by omega)) :
        (fun s ↦ v s - s) =O[𝓝 0] (fun s : ℝ ↦ s)).add (Asymptotics.isBigO_refl _ _)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hpoly7 : (fun s : ℝ ↦ c₃ * (pv s ^ 3 - (s ^ 3 + (3 * d₃) * s ^ 5)))
      =O[𝓝 0] (fun s ↦ s ^ 7) :=
    (((Asymptotics.isBigO_refl (fun s : ℝ ↦ s ^ 7) (𝓝 0)).const_mul_left
      (c₃ * (3 * d₃ ^ 2))).add
      ((isBigO_pow_of_le (m := 7) (n := 9) (by omega)).const_mul_left (c₃ * d₃ ^ 3))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [pv]; ring) EventuallyEq.rfl
  exact (((((isBigO_comp_of_linear hu hv_lin).add hv).add
    ((isBigO_pow_sub (m := 3) (by omega) hv5 hv_lin hpv).const_mul_left c₃)).add hpoly7).add
    ((isBigO_pow_sub (m := 5) (by omega) hv3 hv_lin (Asymptotics.isBigO_refl _ _)
      ).const_mul_left c₅)).congr' (Eventually.of_forall fun _ ↦ by dsimp only [pv]; ring)
    EventuallyEq.rfl

/-- **Explicit quintic coefficient for the parabolic local model**: whenever two consecutive
boundary graphs of `G : NestedConvexGraphs` agree locally on `Set.Ioo (-G.ρ₀) G.ρ₀` with
`-(a / 2) x^2` and `-(b / 2) x^2`, `G_k(s) = s + ((b - a)(b - 2a) / 6) s^3 +
((b - a) Q(a, b) / 120) s^5 + O(s^7)` and `G.transitionTaylorCoeff k 5 =
parabolicQuinticFormula a b`. -/
theorem parabolic_quintic (G : NestedConvexGraphs) (k : ℕ) {a b : ℝ}
    (hf₀ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f k x = -(a / 2) * x ^ 2)
    (hf₁ : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f (k + 1) x = -(b / 2) * x ^ 2) :
    G.curvature k = a ∧ G.curvature (k + 1) = b ∧
    G.transitionTaylorCoeff k 3 = (b - a) * (b - 2 * a) / 6 ∧
    G.transitionTaylorCoeff k 5 = parabolicQuinticFormula a b ∧
    ((fun s ↦ G.scalarTransition k s -
        (s + ((b - a) * (b - 2 * a) / 6) * s ^ 3 + parabolicQuinticFormula a b * s ^ 5))
      =O[𝓝 0] (fun s ↦ s ^ 7)) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have hquad_d : ∀ c x : ℝ, deriv (fun t : ℝ ↦ -(c / 2) * t ^ 2) x = -(c * x) := fun c x ↦ by
    convert ((hasDerivAt_pow 2 x).const_mul (-(c / 2))).deriv using 1; ring
  have hquad_loc : ∀ (j : ℕ) (c : ℝ),
      (∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, G.f j x = -(c / 2) * x ^ 2) →
      ContDiffAt ℝ 7 (G.f j) 0 ∧ G.curvature j = c ∧
      (∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, deriv (G.f j) x = -(c * x)) ∧
      signedArclength (G.f j) =ᶠ[𝓝 0] signedArclength (fun t ↦ -(c / 2) * t ^ 2) :=
    fun j c hfj ↦ by
      have hev0 : G.f j =ᶠ[𝓝 0] fun t ↦ -(c / 2) * t ^ 2 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) hfj
      have hdj : ∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, deriv (G.f j) x = -(c * x) := fun x hx ↦ by
        have hevx : G.f j =ᶠ[𝓝 x] fun t ↦ -(c / 2) * t ^ 2 :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hfj
        rw [hevx.deriv_eq, hquad_d c x]
      refine ⟨((contDiff_const.mul (contDiff_id.pow 2)).contDiffAt).congr_of_eventuallyEq hev0,
        ?_, hdj, ?_⟩
      · have hevd : deriv (G.f j) =ᶠ[𝓝 0] fun t ↦ -(c * t) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) hdj
        have hd2 : deriv (deriv (G.f j)) 0 = -c := by
          rw [hevd.deriv_eq]
          convert (((hasDerivAt_id' (0 : ℝ)).const_mul c).neg).deriv using 1; ring
        rw [curvature_def, hd2, neg_neg]
      · filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with x hx
        rw [signedArclength_def, signedArclength_def]
        exact intervalIntegral.integral_congr fun u hu ↦ by
          rw [hdj u ((convex_Ioo (-G.ρ₀) G.ρ₀).ordConnected.uIcc_subset h0_mem hx hu), hquad_d c u]
  obtain ⟨hcd₀, hκ₀, hf₀_d, hs₀_eq⟩ := hquad_loc k a hf₀
  obtain ⟨hcd₁, hκ₁, _, hs₁_eq⟩ := hquad_loc (k + 1) b hf₁
  have hlam_sq : G.normalParam k =O[𝓝 0] (fun x ↦ x ^ 2) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨(2 / 3) * G.geomVariation k, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (normalParam_nonneg G k x), abs_pow]
    exact normalParam_le G k hx.le
  have hlam_ev : ∀ᶠ x in 𝓝 (0 : ℝ), G.normalParam k x = ((b - a) / 2) * x ^ 2 -
      a * b * x ^ 2 * G.normalParam k x + (a ^ 2 * b / 2) * x ^ 2 * G.normalParam k x ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) G.r₀_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hx_mem : x ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := abs_lt.1 (lt_of_lt_of_le hx G.r₀_lt.le)
    have heq := normalParam_eq_graph G k hx.le
    rw [hf₀ x hx_mem, hf₁ _ (normalParam_target_mem_Ioo G k hx.le), hf₀_d x hx_mem] at heq
    linarith
  have hmul_x2 : ∀ {g : ℝ → ℝ} {m : ℕ}, (g =O[𝓝 0] (fun x ↦ x ^ m)) →
      (fun x ↦ x ^ 2 * g x) =O[𝓝 0] (fun x ↦ x ^ (m + 2)) := fun hg ↦
    ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ 2) (𝓝 0)).mul hg).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hlam2_sq : (fun x ↦ G.normalParam k x ^ 2) =O[𝓝 0] (fun x ↦ x ^ 4) :=
    (hlam_sq.pow 2).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hlam2 : (fun x ↦ G.normalParam k x - ((b - a) / 2) * x ^ 2) =O[𝓝 0] (fun x ↦ x ^ 4) :=
    (((hmul_x2 hlam_sq).const_mul_left (-(a * b))).add
      (((hmul_x2 hlam2_sq).trans (isBigO_pow_of_le (m := 4) (n := 6) (by omega))).const_mul_left
        (a ^ 2 * b / 2))).congr' (hlam_ev.mono fun _ hx ↦ by dsimp only; linarith) EventuallyEq.rfl
  have hlam4 : (fun x ↦ G.normalParam k x -
      (((b - a) / 2) * x ^ 2 - (a * b * (b - a) / 2) * x ^ 4)) =O[𝓝 0] (fun x ↦ x ^ 6) :=
    (((hmul_x2 hlam2).const_mul_left (-(a * b))).add
      ((hmul_x2 hlam2_sq).const_mul_left (a ^ 2 * b / 2))).congr'
      (hlam_ev.mono fun _ hx ↦ by dsimp only; linarith) EventuallyEq.rfl
  have hX5 : (fun x ↦ G.normalTargetX k x -
      (x + (-(a * (b - a) / 2)) * x ^ 3 + (a ^ 2 * b * (b - a) / 2) * x ^ 5))
      =O[𝓝 0] (fun x ↦ x ^ 7) := by
    have hmul : (fun x ↦ (-a) * (x * (G.normalParam k x -
        (((b - a) / 2) * x ^ 2 - (a * b * (b - a) / 2) * x ^ 4)))) =O[𝓝 0] (fun x ↦ x ^ 7) :=
      (((Asymptotics.isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).mul hlam4).const_mul_left (-a)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with x hx
    rw [normalTargetX_def, hf₀_d x hx]; ring
  have hs₀ : (fun x ↦ signedArclength (G.f k) x -
      (x + (a ^ 2 / 6) * x ^ 3 - (a ^ 4 / 40) * x ^ 5)) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    refine (signedArclength_quadratic_isBigO a).congr' ?_ EventuallyEq.rfl
    filter_upwards [hs₀_eq] with x hx; rw [hx]
  have hs₁ : (fun x ↦ signedArclength (G.f (k + 1)) x -
      (x + (b ^ 2 / 6) * x ^ 3 + (-(b ^ 4 / 40)) * x ^ 5)) =O[𝓝 0] (fun x ↦ x ^ 7) := by
    refine (signedArclength_quadratic_isBigO b).congr' ?_ EventuallyEq.rfl
    filter_upwards [hs₁_eq] with x hx; rw [hx]; ring
  have hinv7 : (fun s ↦ G.arclengthInv k s -
      (s + (-(a ^ 2 / 6)) * s ^ 3 + (13 * a ^ 4 / 120) * s ^ 5)) =O[𝓝 0] (fun s ↦ s ^ 7) :=
    (quad_arclengthInv_isBigO7 G k hs₀).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hG_exp7 : (fun s ↦ G.scalarTransition k s -
      (s + ((b - a) * (b - 2 * a) / 6) * s ^ 3 + parabolicQuinticFormula a b * s ^ 5))
      =O[𝓝 0] (fun s ↦ s ^ 7) :=
    (comp_odd5_isBigO7 hs₁ (comp_odd5_isBigO7 hX5 hinv7)).congr'
      (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [scalarTransition_def, parabolicQuinticFormula_def, parabolicQ_def]; ring)
      EventuallyEq.rfl
  have htay5 := taylor_isLittleO_at_zero (N := 5)
    (((contDiffAt_scalarTransition_zero G k (m := 6) (by omega) hcd₀ hcd₁).of_le (by norm_num)).sub
      contDiffAt_id)
  let c : ℕ → ℝ := fun i ↦
    if i = 3 then (b - a) * (b - 2 * a) / 6
    else if i = 5 then parabolicQuinticFormula a b else 0
  have hc5 : (fun s ↦ (G.scalarTransition k s - s) - ∑ i ∈ Finset.range 6, c i * s ^ i)
      =o[𝓝 0] (fun s ↦ s ^ 5) :=
    (hG_exp7.trans_isLittleO (isLittleO_pow_of_lt (m := 5) (n := 7) (by omega))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [c]; simp [Finset.sum_range_succ]; ring)
      EventuallyEq.rfl
  have hc3 : G.transitionTaylorCoeff k 3 = (b - a) * (b - 2 * a) / 6 := by
    simpa [transitionTaylorCoeff_def, c] using
      taylor_coeff_unique_of_isLittleO htay5 hc5 3 (by decide)
  have hc5' : G.transitionTaylorCoeff k 5 = parabolicQuinticFormula a b := by
    simpa [transitionTaylorCoeff_def, c] using taylor_coeff_unique_of_isLittleO htay5 hc5 5 le_rfl
  exact ⟨hκ₀, hκ₁, hc3, hc5', hG_exp7⟩

/-- Explicit two-curvature `NestedConvexGraphs` instance realizing `-(a / 2) x^2` and
`-(b / 2) x^2` over `Set.Ioo (-1) 1` for all `0 ≤ a ≤ b`. -/
noncomputable def quadraticPairGraphs {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    NestedConvexGraphs where
  ρ₀ := 1
  hρ₀ := zero_lt_one
  M₂ := b
  hM₂ := ha.trans hab
  f k := fun x ↦ -((if k = 0 then a else b) / 2) * x ^ 2
  smooth k := ((contDiff_const.mul (contDiff_id.pow 2)).of_le le_top).contDiffOn
  bounded k := isC2Bounded_quadratic 1 (if k = 0 then a else b)
  c2_le k := (c2Norm_quadratic_le_of_le_one zero_lt_one le_rfl _).trans
    (by split_ifs <;> [rwa [abs_of_nonneg ha]; rw [abs_of_nonneg (ha.trans hab)]])
  value_zero k := by simp
  deriv_zero k := by
    rw [((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-((if k = 0 then a else b) / 2))).deriv]; ring
  concave k := by
    have hc : 0 ≤ (if k = 0 then a else b) := by split_ifs <;> linarith
    refine ⟨convex_Ioo (-1) 1, fun x _ y _ t u ht hu htu ↦ ?_⟩
    simp only [smul_eq_mul]
    have hxy : t * x ^ 2 + u * y ^ 2 - (t * x + u * y) ^ 2 = t * u * (x - y) ^ 2 := by
      rw [show t = 1 - u by linarith]; ring
    nlinarith [show 0 ≤ ((if k = 0 then a else b) / 2) * (t * u * (x - y) ^ 2) by positivity]
  nested k x _ := by simp only [Nat.succ_ne_zero, ↓reduceIte]; split_ifs <;> nlinarith [sq_nonneg x]

/-- Direct instantiation of `parabolic_quintic` on `quadraticPairGraphs ha hab` for `0 ≤ a ≤ b`. -/
theorem parabolic_quintic_quadraticPair {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (quadraticPairGraphs ha hab).transitionTaylorCoeff 0 3 = (b - a) * (b - 2 * a) / 6 ∧
    (quadraticPairGraphs ha hab).transitionTaylorCoeff 0 5 = parabolicQuinticFormula a b ∧
    ((fun s ↦ (quadraticPairGraphs ha hab).scalarTransition 0 s -
        (s + ((b - a) * (b - 2 * a) / 6) * s ^ 3 + parabolicQuinticFormula a b * s ^ 5))
      =O[𝓝 0] (fun s ↦ s ^ 7)) := by
  have h := parabolic_quintic (quadraticPairGraphs ha hab) 0 (a := a) (b := b)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Papers.arxiv_2604_09872

end

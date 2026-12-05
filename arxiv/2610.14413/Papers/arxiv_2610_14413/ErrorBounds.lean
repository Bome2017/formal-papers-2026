module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihua Yu, Yanzhi Wang, Tianchi Chen,
   "Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure
   Modes", arXiv:2610.14413, https://arxiv.org/abs/2610.14413. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14413.Defs
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Bounds, Identifiability, and Routing Stability (`arXiv:2610.14413`)

This module formalizes the error-propagation, mixture-perturbation, expert-identifiability,
top-$k$ logit-stability, and executed-support floor results from Appendix A.3.2--A.3.5 of
Yu, Wang, and Chen, *Coarse-Graining Recursive Expert Computation: Continuation-Relative
Interfaces and Failure Modes* (`arXiv:2610.14413`).

## Main definitions

* `descSort`: permutation sorting a vector `g : Fin E → ℝ` in descending order.
* `descVal`: sorted values $g_{(1)} \ge \dots \ge g_{(E)}$ of `g : Fin E → ℝ`.

## Main results

* `two_interval_state_error_bound`: two-interval state composition error bound.
* `sequential_error_bound_sum`, `sequential_error_bound_eq_one`,
  `sequential_error_bound_ne_one`, `sequential_trajectory_error_bound`:
  sequential $N$-step error accumulation bounds.
* `two_interval_route_error_bound`: two-interval weighted route-summary TV bound.
* `mixture_perturbation_bound`, `mixture_perturbation_integral_bound`:
  pointwise and integrated mixture-perturbation bounds in terms of `tvDist`.
* `nonidentifiability_of_nullspace`, `exists_nullspace_direction_of_gt`,
  `nonidentifiability_of_gt`, `exists_optimal_calibration_alignment`:
  expert-allocation non-identifiability and optimal fixed calibration permutation alignment.
* `topk_margin_stability`, `topk_margin_stability_of_sorted_gap`, `topk_margin_sharp`,
  `topk_full_bank`: top-$k$ logit stability margin and sharpness.
* `executed_experts_card_le`, `tvDist_ge_tail_mass_of_support_card_le`,
  `exists_sparse_simplex_attaining_tvDist_floor`, `isLeast_tvDist_sparse_simplex`,
  `executed_support_tvDist_floor`: executed-support cardinality bound and sharp TV distance floor.
-/

namespace Papers.arxiv_2610_14413

public section

/-! ### Private `Convexity.StdSimplex` helpers -/

private lemma stdSimplex_sum_eq_one {E : ℕ} (q : Convexity.StdSimplex ℝ (Fin E)) :
    ∑ e : Fin E, q.weights e = 1 := by
  rw [← q.total, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

private noncomputable def mkStdSimplex {E : ℕ} (f : Fin E → ℝ)
    (hnonneg : ∀ e : Fin E, 0 ≤ f e) (hsum : ∑ e : Fin E, f e = 1) :
    Convexity.StdSimplex ℝ (Fin E) where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg := fun e ↦ hnonneg e
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact hsum

private lemma mkStdSimplex_weights {E : ℕ} (f : Fin E → ℝ)
    (hnonneg : ∀ e : Fin E, 0 ≤ f e) (hsum : ∑ e : Fin E, f e = 1) :
    ((mkStdSimplex f hnonneg hsum).weights : Fin E → ℝ) = f := rfl

private lemma tvDist_eq_half_sum {E : ℕ} (q p : Fin E → ℝ) :
    tvDist q p = (1 / 2 : ℝ) * ∑ e : Fin E, |q e - p e| := rfl

/-! ### Two-interval state composition error bound -/

/-- Two-interval state composition error bound: combining composition defect, local approximation
error at the predicted successor `Φ₁ z`, and teacher Lipschitz propagation bounds the two-interval
endpoint discrepancy. -/
public theorem two_interval_state_error_bound {Z : Type*} [NormedAddCommGroup Z]
    (Ψ₁ Ψ₂ Ψ₁₂ Φ₁ Φ₂ Φ₁₂ : Z → Z) (z : Z) {δ_z ε₁ ε₂ L₂ : ℝ}
    (hproc : Ψ₁₂ z = Ψ₂ (Ψ₁ z))
    (hcomp : ‖Φ₁₂ z - Φ₂ (Φ₁ z)‖ ≤ δ_z)
    (herr₁ : ‖Φ₁ z - Ψ₁ z‖ ≤ ε₁)
    (herr₂ : ‖Φ₂ (Φ₁ z) - Ψ₂ (Φ₁ z)‖ ≤ ε₂)
    (hL₂ : 0 ≤ L₂)
    (hlip : ‖Ψ₂ (Φ₁ z) - Ψ₂ (Ψ₁ z)‖ ≤ L₂ * ‖Φ₁ z - Ψ₁ z‖) :
    ‖Φ₁₂ z - Ψ₁₂ z‖ ≤ δ_z + ε₂ + L₂ * ε₁ := by
  rw [hproc]
  have htri : ‖Φ₁₂ z - Ψ₂ (Ψ₁ z)‖ ≤
      ‖Φ₁₂ z - Φ₂ (Φ₁ z)‖ + ‖Φ₂ (Φ₁ z) - Ψ₂ (Φ₁ z)‖ + ‖Ψ₂ (Φ₁ z) - Ψ₂ (Ψ₁ z)‖ := by
    calc ‖Φ₁₂ z - Ψ₂ (Ψ₁ z)‖
        ≤ ‖Φ₁₂ z - Φ₂ (Φ₁ z)‖ + ‖Φ₂ (Φ₁ z) - Ψ₂ (Ψ₁ z)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖Φ₁₂ z - Φ₂ (Φ₁ z)‖ + (‖Φ₂ (Φ₁ z) - Ψ₂ (Φ₁ z)‖ + ‖Ψ₂ (Φ₁ z) - Ψ₂ (Ψ₁ z)‖) := by
          gcongr
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := by ring
  have hprop : ‖Ψ₂ (Φ₁ z) - Ψ₂ (Ψ₁ z)‖ ≤ L₂ * ε₁ :=
    hlip.trans (mul_le_mul_of_nonneg_left herr₁ hL₂)
  linarith

/-! ### Sequential $N$-step error accumulation -/

/-- Discrete Gronwall / geometric-series accumulation for `e (j + 1) ≤ ε + L * e j` with
`e 0 = 0` and `0 ≤ L`. -/
public theorem sequential_error_bound_sum {e : ℕ → ℝ} {ε L : ℝ} {N : ℕ}
    (h0 : e 0 = 0) (hL : 0 ≤ L) (hstep : ∀ j < N, e (j + 1) ≤ ε + L * e j) :
    e N ≤ ε * ∑ j ∈ Finset.range N, L ^ j := by
  induction N with
  | zero =>
    simp [h0]
  | succ n ih =>
    have ihn : e n ≤ ε * ∑ j ∈ Finset.range n, L ^ j :=
      ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    have hnext : e (n + 1) ≤ ε + L * e n := hstep n (Nat.lt_succ_self n)
    have hmul : L * e n ≤ L * (ε * ∑ j ∈ Finset.range n, L ^ j) :=
      mul_le_mul_of_nonneg_left ihn hL
    have hsum : ∑ j ∈ Finset.range (n + 1), L ^ j = 1 + L * ∑ j ∈ Finset.range n, L ^ j := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
    rw [hsum]
    linarith

/-- Sequential $N$-step error accumulation in the unit-Lipschitz case `L = 1`. -/
public theorem sequential_error_bound_eq_one {e : ℕ → ℝ} {ε L : ℝ} {N : ℕ}
    (h0 : e 0 = 0) (hL : L = 1) (hstep : ∀ j < N, e (j + 1) ≤ ε + L * e j) :
    e N ≤ ε * (N : ℝ) := by
  have h := sequential_error_bound_sum h0 (by linarith) hstep
  simpa [hL] using h

/-- Sequential $N$-step error accumulation in the non-unit Lipschitz case `L ≠ 1`. -/
public theorem sequential_error_bound_ne_one {e : ℕ → ℝ} {ε L : ℝ} {N : ℕ}
    (h0 : e 0 = 0) (hL : 0 ≤ L) (hLne : L ≠ 1) (hstep : ∀ j < N, e (j + 1) ≤ ε + L * e j) :
    e N ≤ ε * (L ^ N - 1) / (L - 1) := by
  have h := sequential_error_bound_sum h0 hL hstep
  rw [geom_sum_eq hLne, ← mul_div_assoc] at h
  exact h

/-- Sequential $N$-step trajectory discrepancy bound under uniform local approximation error `ε`
at the predicted states and teacher Lipschitz constant `L`. -/
public theorem sequential_trajectory_error_bound {Z : Type*} [NormedAddCommGroup Z]
    (Φ Ψ : ℕ → Z → Z) (zHat zStar : ℕ → Z) {ε L : ℝ} {N : ℕ}
    (h0 : zHat 0 = zStar 0)
    (hstepHat : ∀ j < N, zHat (j + 1) = Φ j (zHat j))
    (hstepStar : ∀ j < N, zStar (j + 1) = Ψ j (zStar j))
    (hL : 0 ≤ L)
    (hlocal : ∀ j < N, ‖Φ j (zHat j) - Ψ j (zHat j)‖ ≤ ε)
    (hlip : ∀ j < N, ‖Ψ j (zHat j) - Ψ j (zStar j)‖ ≤ L * ‖zHat j - zStar j‖) :
    ‖zHat N - zStar N‖ ≤ ε * ∑ j ∈ Finset.range N, L ^ j := by
  refine sequential_error_bound_sum (e := fun j ↦ ‖zHat j - zStar j‖) (by simp [h0]) hL ?_
  intro j hj
  rw [hstepHat j hj, hstepStar j hj]
  have htri : ‖Φ j (zHat j) - Ψ j (zStar j)‖ ≤
      ‖Φ j (zHat j) - Ψ j (zHat j)‖ + ‖Ψ j (zHat j) - Ψ j (zStar j)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [hlocal j hj, hlip j hj]

/-! ### Two-interval route-summary TV bound -/

/-- Two-interval route-summary total variation bound combining composition defect, local
occupancy errors, interval-length weights, and Lipschitz sensitivity to successor state error. -/
public theorem two_interval_route_error_bound {Z : Type*} [NormedAddCommGroup Z] {E : ℕ}
    {Δ₁ Δ₂ δ_q η₁ η₂ K_q ε₁ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (Qstar₁ Qstar₂ Qstar₁₂ Q₁ Q₂ Q₁₂ : Z → Fin E → ℝ)
    (z z1hat z1star : Z)
    (hcocycle : Qstar₁₂ z =
      (Δ₁ / (Δ₁ + Δ₂)) • Qstar₁ z + (Δ₂ / (Δ₁ + Δ₂)) • Qstar₂ z1star)
    (hstate : ‖z1hat - z1star‖ ≤ ε₁)
    (hcomp : tvDist (Q₁₂ z)
      ((Δ₁ / (Δ₁ + Δ₂)) • Q₁ z + (Δ₂ / (Δ₁ + Δ₂)) • Q₂ z1hat) ≤ δ_q)
    (hη₁ : tvDist (Q₁ z) (Qstar₁ z) ≤ η₁)
    (hη₂ : tvDist (Q₂ z1star) (Qstar₂ z1star) ≤ η₂)
    (hKq : 0 ≤ K_q)
    (hlip : tvDist (Q₂ z1hat) (Q₂ z1star) ≤ K_q * ‖z1hat - z1star‖) :
    tvDist (Q₁₂ z) (Qstar₁₂ z) ≤
      δ_q + (Δ₁ * η₁ + Δ₂ * (η₂ + K_q * ε₁)) / (Δ₁ + Δ₂) := by
  have hΔ : 0 < Δ₁ + Δ₂ := add_pos hΔ₁ hΔ₂
  have hw₁ : 0 ≤ Δ₁ / (Δ₁ + Δ₂) := div_nonneg hΔ₁.le hΔ.le
  have hw₂ : 0 ≤ Δ₂ / (Δ₁ + Δ₂) := div_nonneg hΔ₂.le hΔ.le
  set w₁ : ℝ := Δ₁ / (Δ₁ + Δ₂)
  set w₂ : ℝ := Δ₂ / (Δ₁ + Δ₂)
  have htri₁ : tvDist (Q₁₂ z) (Qstar₁₂ z) ≤
      tvDist (Q₁₂ z) (w₁ • Q₁ z + w₂ • Q₂ z1hat) +
      tvDist (w₁ • Q₁ z + w₂ • Q₂ z1hat) (w₁ • Qstar₁ z + w₂ • Qstar₂ z1star) := by
    rw [hcocycle]
    exact tvDist_triangle _ _ _
  have hweighted :
      tvDist (w₁ • Q₁ z + w₂ • Q₂ z1hat) (w₁ • Qstar₁ z + w₂ • Qstar₂ z1star) ≤
        w₁ * tvDist (Q₁ z) (Qstar₁ z) + w₂ * tvDist (Q₂ z1hat) (Qstar₂ z1star) :=
    tvDist_weighted_add_le hw₁ hw₂ (Q₁ z) (Q₂ z1hat) (Qstar₁ z) (Qstar₂ z1star)
  have htri₂ : tvDist (Q₂ z1hat) (Qstar₂ z1star) ≤ η₂ + K_q * ε₁ := by
    have h1 : tvDist (Q₂ z1hat) (Qstar₂ z1star) ≤
        tvDist (Q₂ z1hat) (Q₂ z1star) + tvDist (Q₂ z1star) (Qstar₂ z1star) :=
      tvDist_triangle _ _ _
    have h2 : tvDist (Q₂ z1hat) (Q₂ z1star) ≤ K_q * ε₁ :=
      hlip.trans (mul_le_mul_of_nonneg_left hstate hKq)
    linarith
  have hterm₁ : w₁ * tvDist (Q₁ z) (Qstar₁ z) ≤ w₁ * η₁ :=
    mul_le_mul_of_nonneg_left hη₁ hw₁
  have hterm₂ : w₂ * tvDist (Q₂ z1hat) (Qstar₂ z1star) ≤ w₂ * (η₂ + K_q * ε₁) :=
    mul_le_mul_of_nonneg_left htri₂ hw₂
  have hcombine : w₁ * η₁ + w₂ * (η₂ + K_q * ε₁) =
      (Δ₁ * η₁ + Δ₂ * (η₂ + K_q * ε₁)) / (Δ₁ + Δ₂) := by
    simp only [w₁, w₂]
    field_simp
  linarith

/-! ### Mixture perturbation bound and continuous integral version -/

/-- Pointwise mixture perturbation bound: the norm of a difference of expert mixtures is bounded
by the $\ell_1$-weighted norm sum and hence by `2 * M * tvDist q p` under uniform expert bound `M`.
-/
public theorem mixture_perturbation_bound {E : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Fin E → Y) {M : ℝ} (hf : ∀ e : Fin E, ‖f e‖ ≤ M) (q p : Fin E → ℝ) :
    ‖∑ e : Fin E, (q e - p e) • f e‖ ≤ ∑ e : Fin E, |q e - p e| * ‖f e‖ ∧
      ∑ e : Fin E, |q e - p e| * ‖f e‖ ≤ 2 * M * tvDist q p := by
  constructor
  · calc ‖∑ e : Fin E, (q e - p e) • f e‖
        ≤ ∑ e : Fin E, ‖(q e - p e) • f e‖ := norm_sum_le _ _
      _ = ∑ e : Fin E, |q e - p e| * ‖f e‖ := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
  · calc ∑ e : Fin E, |q e - p e| * ‖f e‖
        ≤ ∑ e : Fin E, |q e - p e| * M := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hf e) (abs_nonneg _)
      _ = (∑ e : Fin E, |q e - p e|) * M := (Finset.sum_mul _ _ _).symm
      _ = 2 * M * tvDist q p := by
          rw [tvDist_eq_half_sum]
          ring

/-- Continuous integral mixture perturbation bound over `[s, s + Δ]`. -/
public theorem mixture_perturbation_integral_bound {E : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s Δ M : ℝ} (hΔ : 0 < Δ)
    (f : Fin E → ℝ → Y) (hf : ∀ e r, r ∈ Set.Icc s (s + Δ) → ‖f e r‖ ≤ M)
    (q p : ℝ → Fin E → ℝ)
    (hint_vec : IntervalIntegrable (fun r ↦ ∑ e : Fin E, (q r e - p r e) • f e r)
      MeasureTheory.volume s (s + Δ))
    (hint_tv : IntervalIntegrable (fun r ↦ tvDist (q r) (p r))
      MeasureTheory.volume s (s + Δ)) :
    ‖∫ r in s..(s + Δ), ∑ e : Fin E, (q r e - p r e) • f e r‖ ≤
      2 * M * Δ * (Δ⁻¹ * ∫ r in s..(s + Δ), tvDist (q r) (p r)) := by
  have hsle : s ≤ s + Δ := by linarith
  have h1 : ‖∫ r in s..(s + Δ), ∑ e : Fin E, (q r e - p r e) • f e r‖ ≤
      ∫ r in s..(s + Δ), ‖∑ e : Fin E, (q r e - p r e) • f e r‖ :=
    intervalIntegral.norm_integral_le_integral_norm hsle
  have h2 : ∫ r in s..(s + Δ), ‖∑ e : Fin E, (q r e - p r e) • f e r‖ ≤
      ∫ r in s..(s + Δ), 2 * M * tvDist (q r) (p r) := by
    refine intervalIntegral.integral_mono_on hsle hint_vec.norm (hint_tv.const_mul (2 * M)) ?_
    intro r hr
    have hpt := mixture_perturbation_bound (fun e ↦ f e r) (fun e ↦ hf e r hr) (q r) (p r)
    exact hpt.1.trans hpt.2
  have h3 : ∫ r in s..(s + Δ), 2 * M * tvDist (q r) (p r) =
      2 * M * ∫ r in s..(s + Δ), tvDist (q r) (p r) :=
    intervalIntegral.integral_const_mul (2 * M) _
  have h4 : 2 * M * ∫ r in s..(s + Δ), tvDist (q r) (p r) =
      2 * M * Δ * (Δ⁻¹ * ∫ r in s..(s + Δ), tvDist (q r) (p r)) := by
    have hΔne : Δ ≠ 0 := hΔ.ne'
    field_simp
  linarith

/-! ### Expert-allocation non-identifiability and fixed calibration alignment -/

/-- If a nonzero direction `a` lies in the kernel of both `V` and the sum functional `∑ e, a e`,
then every strictly interior simplex allocation `q` admits a nontrivial open segment of distinct
simplex allocations with identical mixture output, yielding infinitely many solutions. -/
public theorem nonidentifiability_of_nullspace {d E : ℕ}
    (V : Matrix (Fin d) (Fin E) ℝ) (q : Convexity.StdSimplex ℝ (Fin E))
    (hq_pos : ∀ e : Fin E, 0 < q.weights e)
    {a : Fin E → ℝ} (ha_ne : a ≠ 0) (hVa : V.mulVec a = 0) (hsum_a : ∑ e : Fin E, a e = 0) :
    (∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ∃ p : Convexity.StdSimplex ℝ (Fin E),
        (p.weights : Fin E → ℝ) = (q.weights : Fin E → ℝ) + t • a ∧
        V.mulVec p.weights = V.mulVec q.weights) ∧
    ({p : Convexity.StdSimplex ℝ (Fin E) | V.mulVec p.weights = V.mulVec q.weights}).Infinite := by
  have ⟨e₀, he₀⟩ : ∃ e₀ : Fin E, a e₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha_ne (funext h)
  have hne : (Finset.univ : Finset (Fin E)).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
  set qmin : ℝ := Finset.univ.inf' hne q.weights
  have hqmin_pos : 0 < qmin := (Finset.lt_inf'_iff hne).mpr fun e _ ↦ hq_pos e
  set Ma : ℝ := ∑ e : Fin E, |a e|
  have hMa_pos : 0 < Ma := by
    refine lt_of_lt_of_le (abs_pos.mpr he₀) ?_
    exact Finset.single_le_sum (fun e _ ↦ abs_nonneg (a e)) (Finset.mem_univ e₀)
  set δ : ℝ := qmin / Ma
  have hδ_pos : 0 < δ := div_pos hqmin_pos hMa_pos
  have hnonneg_t : ∀ t : ℝ, |t| < δ → ∀ e : Fin E, 0 ≤ ((q.weights : Fin E → ℝ) + t • a) e := by
    intro t ht e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle_qmin : qmin ≤ q.weights e := Finset.inf'_le q.weights (Finset.mem_univ e)
    have ha_le : |a e| ≤ Ma :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (a i)) (Finset.mem_univ e)
    have hta : |t * a e| < qmin := by
      rw [abs_mul]
      calc |t| * |a e|
          ≤ |t| * Ma := mul_le_mul_of_nonneg_left ha_le (abs_nonneg t)
        _ < δ * Ma := mul_lt_mul_of_pos_right ht hMa_pos
        _ = qmin := div_mul_cancel₀ qmin hMa_pos.ne'
    have hneg : -(t * a e) ≤ |t * a e| := neg_le_abs (t * a e)
    linarith
  have hsum_t : ∀ t : ℝ, ∑ e : Fin E, ((q.weights : Fin E → ℝ) + t • a) e = 1 := by
    intro t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, stdSimplex_sum_eq_one q, hsum_a]
    ring
  have hmul_t : ∀ t : ℝ, V.mulVec ((q.weights : Fin E → ℝ) + t • a) = V.mulVec q.weights := by
    intro t
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hVa, smul_zero, add_zero]
  have hseg : ∀ t : ℝ, |t| < δ →
      ∃ p : Convexity.StdSimplex ℝ (Fin E),
        (p.weights : Fin E → ℝ) = (q.weights : Fin E → ℝ) + t • a ∧
        V.mulVec p.weights = V.mulVec q.weights := by
    intro t ht
    refine ⟨mkStdSimplex _ (hnonneg_t t ht) (hsum_t t), mkStdSimplex_weights _ _ _, ?_⟩
    rw [mkStdSimplex_weights]
    exact hmul_t t
  refine ⟨⟨δ, hδ_pos, hseg⟩, ?_⟩
  let φ : Set.Ioo (-δ) δ → Convexity.StdSimplex ℝ (Fin E) :=
    fun t ↦ mkStdSimplex _ (hnonneg_t t.1 (abs_lt.mpr t.2)) (hsum_t t.1)
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ hEq
    have hAt : ((φ t₁).weights : Fin E → ℝ) e₀ = ((φ t₂).weights : Fin E → ℝ) e₀ :=
      congrArg (fun p : Convexity.StdSimplex ℝ (Fin E) ↦ p.weights e₀) hEq
    simp only [φ, mkStdSimplex_weights, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hAt
    have hmul : t₁.1 * a e₀ = t₂.1 * a e₀ := by linarith
    exact Subtype.ext (mul_right_cancel₀ he₀ hmul)
  have hIoo_inf : (Set.Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
  have : Infinite (Set.Ioo (-δ) δ) := hIoo_inf.to_subtype
  have hRange_inf : (Set.range φ).Infinite := Set.infinite_range_of_injective hφ_inj
  refine hRange_inf.mono ?_
  rintro _ ⟨t, rfl⟩
  change V.mulVec (φ t).weights = V.mulVec q.weights
  simp only [φ, mkStdSimplex_weights]
  exact hmul_t t.1

/-- Dimension count: whenever `d + 1 < E`, every `d × E` expert output matrix admits a nonzero
sum-zero nullspace direction. -/
public theorem exists_nullspace_direction_of_gt {d E : ℕ} (h : d + 1 < E)
    (V : Matrix (Fin d) (Fin E) ℝ) :
    ∃ a : Fin E → ℝ, a ≠ 0 ∧ V.mulVec a = 0 ∧ ∑ e : Fin E, a e = 0 := by
  let L : (Fin E → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ :=
    { toFun := fun a ↦ (V.mulVec a, ∑ e : Fin E, a e)
      map_add' := fun a b ↦ by
        ext i
        · simp [Matrix.mulVec_add]
        · simp [Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext i
        · simp [Matrix.mulVec_smul]
        · simp [Finset.mul_sum] }
  have hdom : Module.finrank ℝ (Fin E → ℝ) = E := by simp
  have hcod : Module.finrank ℝ ((Fin d → ℝ) × ℝ) = d + 1 := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
    simp
  have hrank : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) = E := by
    rw [LinearMap.finrank_range_add_finrank_ker L, hdom]
  have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ d + 1 := by
    calc Module.finrank ℝ (LinearMap.range L)
        ≤ Module.finrank ℝ ((Fin d → ℝ) × ℝ) := Submodule.finrank_le _
      _ = d + 1 := hcod
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hLa : L a = 0 := LinearMap.mem_ker.mp ha_mem
  have hpair : V.mulVec a = 0 ∧ ∑ e : Fin E, a e = 0 := by
    simpa [L, Prod.mk_eq_zero] using hLa
  exact ⟨a, ha0, hpair.1, hpair.2⟩

/-- Whenever `d + 1 < E`, every strictly interior simplex allocation has infinitely many distinct
simplex allocations producing the exact same `d`-dimensional expert mixture output. -/
public theorem nonidentifiability_of_gt {d E : ℕ} (h : d + 1 < E)
    (V : Matrix (Fin d) (Fin E) ℝ) (q : Convexity.StdSimplex ℝ (Fin E))
    (hq_pos : ∀ e : Fin E, 0 < q.weights e) :
    ({p : Convexity.StdSimplex ℝ (Fin E) | V.mulVec p.weights = V.mulVec q.weights}).Infinite := by
  obtain ⟨a, ha_ne, hVa, hsum_a⟩ := exists_nullspace_direction_of_gt h V
  exact (nonidentifiability_of_nullspace V q hq_pos ha_ne hVa hsum_a).2

/-- Existence of an optimal fixed coordinate-alignment permutation minimizing average total
variation discrepancy over any nonempty finite calibration set. -/
public theorem exists_optimal_calibration_alignment {ι : Type*} {E : ℕ}
    (cal : Finset ι) (hcal : cal.Nonempty) (q p : ι → Fin E → ℝ) :
    ∃ σ : Equiv.Perm (Fin E), ∀ τ : Equiv.Perm (Fin E),
      ((cal.card : ℝ)⁻¹) * ∑ i ∈ cal, tvDist (q i) (p i ∘ σ) ≤
        ((cal.card : ℝ)⁻¹) * ∑ i ∈ cal, tvDist (q i) (p i ∘ τ) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin E))).Nonempty :=
    ⟨1, Finset.mem_univ 1⟩
  obtain ⟨σ, -, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin E)))
      (fun τ ↦ ∑ i ∈ cal, tvDist (q i) (p i ∘ τ)) huniv
  refine ⟨σ, fun τ ↦ ?_⟩
  have hpos : 0 < ((cal.card : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hcal.card_pos)
  exact mul_le_mul_of_nonneg_left (hmin τ (Finset.mem_univ τ)) hpos.le

/-! ### Top-$k$ logit stability margin -/

/-- Permutation sorting a real vector `g : Fin E → ℝ` in descending order. -/
@[expose] public noncomputable def descSort {E : ℕ} (g : Fin E → ℝ) : Equiv.Perm (Fin E) :=
  Tuple.sort (fun e ↦ OrderDual.toDual (g e))

/-- Values of `g : Fin E → ℝ` arranged in descending order: `descVal g 0 ≥ descVal g 1 ≥ ⋯`. -/
@[expose] public noncomputable def descVal {E : ℕ} (g : Fin E → ℝ) (i : Fin E) : ℝ :=
  g (descSort g i)

/-- `descVal g` is antitone (nonincreasing). -/
public theorem descVal_antitone {E : ℕ} (g : Fin E → ℝ) : Antitone (descVal g) := by
  intro i j hij
  exact Tuple.monotone_sort (fun e ↦ OrderDual.toDual (g e)) hij

/-- Top-$k$ logit stability margin: if a subset `S` is separated from its complement by gap `γ`
and `‖gHat - g‖ < γ / 2` in $\ell_\infty$, then `S` remains strictly separated under `gHat` and
is the unique `S.card`-subset of largest entries of `gHat`. -/
public theorem topk_margin_stability {E : ℕ} (g gHat : Fin E → ℝ)
    (S : Finset (Fin E)) {γ : ℝ}
    (hgap : ∀ i ∈ S, ∀ j ∉ S, γ ≤ g i - g j)
    (hpert : ‖gHat - g‖ < γ / 2) :
    (∀ i ∈ S, ∀ j ∉ S, g i - g j - 2 * ‖gHat - g‖ ≤ gHat i - gHat j) ∧
    (∀ i ∈ S, ∀ j ∉ S, 0 < gHat i - gHat j) ∧
    (∀ T : Finset (Fin E), T.card = S.card →
      (∀ i ∈ T, ∀ j ∉ T, gHat j ≤ gHat i) → T = S) := by
  have hcoord : ∀ e : Fin E, |gHat e - g e| ≤ ‖gHat - g‖ := fun e ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (gHat - g) e
  have hmargin : ∀ i ∈ S, ∀ j ∉ S, g i - g j - 2 * ‖gHat - g‖ ≤ gHat i - gHat j := by
    intro i _ j _
    have hi : -(gHat i - g i) ≤ ‖gHat - g‖ := (neg_le_abs _).trans (hcoord i)
    have hj : gHat j - g j ≤ ‖gHat - g‖ := (le_abs_self _).trans (hcoord j)
    linarith
  have hpos : ∀ i ∈ S, ∀ j ∉ S, 0 < gHat i - gHat j := by
    intro i hi j hj
    have hm := hmargin i hi j hj
    have hg := hgap i hi j hj
    linarith
  refine ⟨hmargin, hpos, ?_⟩
  intro T hcard hT
  by_contra hne
  have hnot_sub : ¬ S ⊆ T := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  have hnot_sub' : ¬ T ⊆ S := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hnot_sub'
  have hle : gHat i ≤ gHat j := hT j hjT i hiT
  have hgt : 0 < gHat i - gHat j := hpos i hiS j hjS
  linarith

/-- Top-$k$ stability expressed directly in terms of the sorted logit gap
`γ = descVal g ⟨k - 1, _⟩ - descVal g ⟨k, _⟩` for `1 ≤ k < E`. -/
public theorem topk_margin_stability_of_sorted_gap {E k : ℕ}
    (hk1 : 1 ≤ k) (hkE : k < E) (g gHat : Fin E → ℝ)
    (hpert : ‖gHat - g‖ <
      (descVal g ⟨k - 1, by omega⟩ - descVal g ⟨k, hkE⟩) / 2) :
    let S : Finset (Fin E) :=
      Finset.univ.image (fun j : Fin k ↦ descSort g ⟨j.1, by omega⟩)
    S.card = k ∧
    (∀ i ∈ S, ∀ j ∉ S, g i - g j - 2 * ‖gHat - g‖ ≤ gHat i - gHat j) ∧
    (∀ i ∈ S, ∀ j ∉ S, 0 < gHat i - gHat j) ∧
    (∀ T : Finset (Fin E), T.card = k →
      (∀ i ∈ T, ∀ j ∉ T, gHat j ≤ gHat i) → T = S) := by
  intro S
  have hinj : Function.Injective (fun j : Fin k ↦ descSort g ⟨j.1, by omega⟩) := by
    intro a b hab
    have hEq := (descSort g).injective hab
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hgap : ∀ i ∈ S, ∀ j ∉ S,
      descVal g ⟨k - 1, by omega⟩ - descVal g ⟨k, hkE⟩ ≤ g i - g j := by
    intro i hi j hj
    rcases Finset.mem_image.mp hi with ⟨r, -, rfl⟩
    have hi_ge : descVal g ⟨k - 1, by omega⟩ ≤ g (descSort g ⟨r.1, by omega⟩) :=
      descVal_antitone g (show (⟨r.1, by omega⟩ : Fin E) ≤ ⟨k - 1, by omega⟩ by
        change r.1 ≤ k - 1; omega)
    set idx : Fin E := (descSort g).symm j
    have hidx_ge : k ≤ idx.1 := by
      by_contra hlt
      push Not at hlt
      apply hj
      refine Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, ?_⟩
      change descSort g idx = j
      exact (descSort g).apply_symm_apply j
    have hj_le : g j ≤ descVal g ⟨k, hkE⟩ := by
      have hrew : g j = descVal g idx := by
        simp [descVal, idx]
      rw [hrew]
      exact descVal_antitone g (show (⟨k, hkE⟩ : Fin E) ≤ idx from hidx_ge)
    linarith
  have hstab := topk_margin_stability g gHat S hgap hpert
  refine ⟨hScard, hstab.1, hstab.2.1, fun T hTcard hT ↦ hstab.2.2 T (hTcard.trans hScard.symm) hT⟩

/-- Sharpness of the `γ / 2` top-$k$ margin threshold: at equality `‖gHat - g‖ = γ / 2`, a
ranking tie occurs and the top-$1$ set is no longer unique. -/
public theorem topk_margin_sharp :
    ∃ (g gHat : Fin 2 → ℝ),
      let γ : ℝ := descVal g 0 - descVal g 1
      γ = 2 ∧
      ‖gHat - g‖ = γ / 2 ∧
      gHat 0 = gHat 1 ∧
      (∀ i ∈ ({0} : Finset (Fin 2)), ∀ j ∉ ({0} : Finset (Fin 2)), gHat j ≤ gHat i) ∧
      (∀ i ∈ ({1} : Finset (Fin 2)), ∀ j ∉ ({1} : Finset (Fin 2)), gHat j ≤ gHat i) ∧
      ({0} : Finset (Fin 2)) ≠ {1} := by
  let g : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  let gHat : Fin 2 → ℝ := fun _ ↦ 1
  have hγ : descVal g 0 - descVal g 1 = 2 := by
    have hsum : descVal g 0 + descVal g 1 = 2 := by
      have h1 : ∑ i : Fin 2, descVal g i = ∑ i : Fin 2, g i :=
        Equiv.sum_comp (descSort g) g
      simpa [Fin.sum_univ_two, g] using h1
    have hprod : descVal g 0 * descVal g 1 = 0 := by
      have h1 : ∏ i : Fin 2, descVal g i = ∏ i : Fin 2, g i :=
        Equiv.prod_comp (descSort g) g
      simpa [Fin.prod_univ_two, g] using h1
    have hanti : descVal g 1 ≤ descVal g 0 := descVal_antitone g (by decide)
    rcases mul_eq_zero.mp hprod with h0 | h1 <;> linarith
  have hnorm : ‖gHat - g‖ = 1 := by
    rw [Pi.norm_def]
    have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖(gHat - g) i‖₊) = 1 := by
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
      simp only [Finset.sup_insert, Finset.sup_singleton, Pi.sub_apply, g, gHat]
      norm_num
    rw [hsup]
    norm_num
  refine ⟨g, gHat, hγ, by linarith, rfl, ?_, ?_, by decide⟩
  · intro i _ j _; simp [gHat]
  · intro i _ j _; simp [gHat]

/-- Full-bank case `k = E`: `Finset.univ` is the unique `E`-element subset of `Fin E`. -/
public theorem topk_full_bank {E : ℕ} (S : Finset (Fin E)) (hcard : S.card = E) :
    S = Finset.univ :=
  Finset.eq_univ_of_card S (by simpa using hcard)

/-! ### Executed-support TV floor -/

/-- Over `N` macrosteps each selecting at most `k` experts from `Fin E`, the union of executed
experts has cardinality at most `min E (N * k)`. -/
public theorem executed_experts_card_le {E N k : ℕ}
    (S : Fin N → Finset (Fin E)) (hcard : ∀ t : Fin N, (S t).card ≤ k) :
    (Finset.univ.biUnion S).card ≤ min E (N * k) := by
  refine le_min ?_ ?_
  · calc (Finset.univ.biUnion S).card
        ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_le_univ _
      _ = E := by simp
  · calc (Finset.univ.biUnion S).card
        ≤ ∑ t : Fin N, (S t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin N, k := Finset.sum_le_sum fun t _ ↦ hcard t
      _ = N * k := by simp

private lemma sum_subset_le_descVal_sum {E m : ℕ} {q : Fin E → ℝ}
    (hq_nonneg : ∀ e : Fin E, 0 ≤ q e) (hm : m ≤ E)
    (S : Finset (Fin E)) (hS : S.card ≤ m) :
    ∑ e ∈ S, q e ≤ ∑ j : Fin m, descVal q ⟨j.1, by omega⟩ := by
  set T : Finset (Fin E) := S.image (descSort q).symm
  have hT_card : T.card = S.card :=
    Finset.card_image_of_injective S (descSort q).symm.injective
  have hsum_T : ∑ e ∈ S, q e = ∑ i ∈ T, descVal q i := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ (descSort q).symm.injective hab)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [descVal]
  set Mset : Finset (Fin E) := Finset.univ.filter fun i : Fin E ↦ i.1 < m
  have hMset_eq : Mset = Finset.univ.image (fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin E)) := by
    ext i
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.2
  have hinj : Function.Injective (fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin E)) := by
    intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hMset_card : Mset.card = m := by
    rw [hMset_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum_Mset : ∑ i ∈ Mset, descVal q i = ∑ j : Fin m, descVal q ⟨j.1, by omega⟩ := by
    rw [hMset_eq, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  rw [hsum_T, ← hsum_Mset]
  have hsplit_T : ∑ i ∈ T, descVal q i =
      ∑ i ∈ T ∩ Mset, descVal q i + ∑ i ∈ T \ Mset, descVal q i :=
    (Finset.sum_inter_add_sum_sdiff T Mset (descVal q)).symm
  have hsplit_M : ∑ i ∈ Mset, descVal q i =
      ∑ i ∈ Mset ∩ T, descVal q i + ∑ i ∈ Mset \ T, descVal q i :=
    (Finset.sum_inter_add_sum_sdiff Mset T (descVal q)).symm
  rw [hsplit_T, hsplit_M, Finset.inter_comm Mset T]
  suffices hdiff : ∑ i ∈ T \ Mset, descVal q i ≤ ∑ i ∈ Mset \ T, descVal q i by linarith
  by_cases hmE : m = E
  · have hMuniv : Mset = Finset.univ := by
      ext i
      simp [Mset, hmE]
    have hsdiff : T \ Finset.univ = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ T)
    rw [hMuniv, hsdiff, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ ↦ hq_nonneg (descSort q i)
  · have hm_lt : m < E := lt_of_le_of_ne hm hmE
    set c : ℝ := descVal q ⟨m, hm_lt⟩
    have hc_nonneg : 0 ≤ c := hq_nonneg (descSort q ⟨m, hm_lt⟩)
    have hcard_le : (T \ Mset).card ≤ (Mset \ T).card := by
      have h1 : (T ∩ Mset).card + (T \ Mset).card = T.card :=
        Finset.card_inter_add_card_sdiff T Mset
      have h2 : (Mset ∩ T).card + (Mset \ T).card = Mset.card :=
        Finset.card_inter_add_card_sdiff Mset T
      rw [Finset.inter_comm] at h2
      omega
    have hupper : ∑ i ∈ T \ Mset, descVal q i ≤ ((T \ Mset).card : ℝ) * c := by
      calc ∑ i ∈ T \ Mset, descVal q i
          ≤ ∑ _i ∈ T \ Mset, c := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hnotM : ¬ i.1 < m := by
              simpa [Mset] using (Finset.mem_sdiff.mp hi).2
            exact descVal_antitone q (by omega : m ≤ i.1)
        _ = ((T \ Mset).card : ℝ) * c := by simp
    have hlower : ((Mset \ T).card : ℝ) * c ≤ ∑ i ∈ Mset \ T, descVal q i := by
      calc ((Mset \ T).card : ℝ) * c
          = ∑ _i ∈ Mset \ T, c := by simp
        _ ≤ ∑ i ∈ Mset \ T, descVal q i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hinM : i.1 < m := by
              simpa [Mset] using (Finset.mem_sdiff.mp hi).1
            exact descVal_antitone q (by omega : i.1 ≤ m)
    have hmid : ((T \ Mset).card : ℝ) * c ≤ ((Mset \ T).card : ℝ) * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hc_nonneg
    exact hupper.trans (hmid.trans hlower)

/-- Executed-support TV floor: any simplex vector `p` supported on at most `m` coordinates has
total variation distance from `q : Convexity.StdSimplex ℝ (Fin E)` at least the omitted tail mass
`1 - ∑ j : Fin m, descVal q.weights ⟨j.1, _⟩`. -/
public theorem tvDist_ge_tail_mass_of_support_card_le {E m : ℕ}
    (q p : Convexity.StdSimplex ℝ (Fin E)) (hm : m ≤ E) (hsupp : p.support.card ≤ m) :
    1 - ∑ j : Fin m, descVal q.weights ⟨j.1, by omega⟩ ≤ tvDist p.weights q.weights := by
  set S : Finset (Fin E) := p.support
  have hp_zero : ∀ e ∈ Sᶜ, p.weights e = 0 := by
    intro e he
    exact Finsupp.notMem_support_iff.mp (Finset.mem_compl.mp he)
  have hsum_pS : ∑ e ∈ S, p.weights e = 1 := by
    have hsplit := Finset.sum_add_sum_compl S p.weights
    have hcompl : ∑ e ∈ Sᶜ, p.weights e = 0 := Finset.sum_eq_zero hp_zero
    linarith [stdSimplex_sum_eq_one p]
  have hsum_q : ∑ e ∈ S, q.weights e + ∑ e ∈ Sᶜ, q.weights e = 1 := by
    rw [Finset.sum_add_sum_compl S q.weights]
    exact stdSimplex_sum_eq_one q
  have hdiff_S : ∑ e ∈ S, (p.weights e - q.weights e) = ∑ e ∈ Sᶜ, q.weights e := by
    rw [Finset.sum_sub_distrib, hsum_pS]
    linarith
  have hS_bound : ∑ e ∈ Sᶜ, q.weights e ≤ ∑ e ∈ S, |p.weights e - q.weights e| := by
    rw [← hdiff_S]
    exact Finset.sum_le_sum fun e _ ↦ le_abs_self (p.weights e - q.weights e)
  have hSc_eq : ∑ e ∈ Sᶜ, |p.weights e - q.weights e| = ∑ e ∈ Sᶜ, q.weights e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hp_zero e he, zero_sub, abs_neg, abs_of_nonneg (q.nonneg e)]
  have htv_ge : ∑ e ∈ Sᶜ, q.weights e ≤ tvDist p.weights q.weights := by
    rw [tvDist_eq_half_sum]
    have hsplit : ∑ e : Fin E, |p.weights e - q.weights e| =
        ∑ e ∈ S, |p.weights e - q.weights e| + ∑ e ∈ Sᶜ, |p.weights e - q.weights e| :=
      (Finset.sum_add_sum_compl S fun e ↦ |p.weights e - q.weights e|).symm
    linarith
  have htop := sum_subset_le_descVal_sum (fun e ↦ q.nonneg e) hm S hsupp
  linarith

/-- Attainment of the executed-support TV floor: for `1 ≤ m ≤ E`, keeping the `m` largest
coordinates of `q` and adding the omitted tail mass to the top coordinate produces an `m`-sparse
simplex vector attaining equality in `tvDist_ge_tail_mass_of_support_card_le`. -/
public theorem exists_sparse_simplex_attaining_tvDist_floor {E m : ℕ}
    (q : Convexity.StdSimplex ℝ (Fin E)) (hm1 : 1 ≤ m) (hmE : m ≤ E) :
    ∃ p : Convexity.StdSimplex ℝ (Fin E),
      p.support.card ≤ m ∧
      tvDist p.weights q.weights = 1 - ∑ j : Fin m, descVal q.weights ⟨j.1, by omega⟩ := by
  let emb : Fin m → Fin E := fun j ↦ descSort q.weights ⟨j.1, by omega⟩
  have hinj : Function.Injective emb := by
    intro a b hab
    have hEq := (descSort q.weights).injective hab
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  set Mset : Finset (Fin E) := Finset.univ.image emb
  have hMcard : Mset.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum_M : ∑ e ∈ Mset, q.weights e = ∑ j : Fin m, descVal q.weights ⟨j.1, by omega⟩ := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
    rfl
  have hsum_compl : ∑ e ∈ Msetᶜ, q.weights e =
      1 - ∑ j : Fin m, descVal q.weights ⟨j.1, by omega⟩ := by
    have h := Finset.sum_add_sum_compl Mset q.weights
    rw [stdSimplex_sum_eq_one q, hsum_M] at h
    linarith
  set r : ℝ := 1 - ∑ j : Fin m, descVal q.weights ⟨j.1, by omega⟩
  have hr_nonneg : 0 ≤ r := by
    rw [← hsum_compl]
    exact Finset.sum_nonneg fun e _ ↦ q.nonneg e
  let e₀ : Fin E := emb ⟨0, by omega⟩
  have he₀ : e₀ ∈ Mset := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  let pf : Fin E → ℝ :=
    fun e ↦ if e = e₀ then q.weights e₀ + r else if e ∈ Mset then q.weights e else 0
  have hpf_nonneg : ∀ e : Fin E, 0 ≤ pf e := by
    intro e
    dsimp only [pf]
    split_ifs
    · exact add_nonneg (q.nonneg e₀) hr_nonneg
    · exact q.nonneg e
    · exact le_rfl
  have hpf_sum : ∑ e : Fin E, pf e = 1 := by
    rw [← Finset.sum_add_sum_compl Mset pf]
    have hcompl : ∑ e ∈ Msetᶜ, pf e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hnotM : e ∉ Mset := Finset.mem_compl.mp he
      have hne0 : e ≠ e₀ := fun hEq ↦ hnotM (hEq ▸ he₀)
      simp [pf, hne0, hnotM]
    have hM : ∑ e ∈ Mset, pf e = (∑ e ∈ Mset, q.weights e) + r := by
      have hrew : ∀ e ∈ Mset, pf e = q.weights e + (if e = e₀ then r else 0) := by
        intro e he
        dsimp only [pf]
        split_ifs with h0
        · subst h0; ring
        · ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
      simp [he₀]
    rw [hcompl, hM, hsum_M]
    dsimp only [r]
    ring
  let p : Convexity.StdSimplex ℝ (Fin E) := mkStdSimplex pf hpf_nonneg hpf_sum
  have hp_eq : (p.weights : Fin E → ℝ) = pf := mkStdSimplex_weights pf hpf_nonneg hpf_sum
  have hsupp : p.support.card ≤ m := by
    have hsub : p.support ⊆ Mset := by
      intro e he
      have hne : pf e ≠ 0 := by
        simpa [hp_eq] using Finsupp.mem_support_iff.mp he
      by_contra hnotM
      have hne0 : e ≠ e₀ := fun hEq ↦ hnotM (hEq ▸ he₀)
      exact hne (by simp [pf, hne0, hnotM])
    exact (Finset.card_le_card hsub).trans hMcard.le
  have htv : tvDist p.weights q.weights = r := by
    rw [hp_eq]
    rw [tvDist_eq_half_sum]
    rw [← Finset.sum_add_sum_compl Mset (fun e ↦ |pf e - q.weights e|)]
    have hMabs : ∑ e ∈ Mset, |pf e - q.weights e| = r := by
      have hrew : ∀ e ∈ Mset, |pf e - q.weights e| = if e = e₀ then r else 0 := by
        intro e he
        dsimp only [pf]
        split_ifs with h0
        · subst h0
          rw [add_sub_cancel_left, abs_of_nonneg hr_nonneg]
        · rw [sub_self, abs_zero]
      rw [Finset.sum_congr rfl hrew]
      simp [he₀]
    have hCabs : ∑ e ∈ Msetᶜ, |pf e - q.weights e| = r := by
      have hrew : ∀ e ∈ Msetᶜ, |pf e - q.weights e| = q.weights e := by
        intro e he
        have hnotM : e ∉ Mset := Finset.mem_compl.mp he
        have hne0 : e ≠ e₀ := fun hEq ↦ hnotM (hEq ▸ he₀)
        simp [pf, hne0, hnotM, abs_of_nonneg (q.nonneg e)]
      rw [Finset.sum_congr rfl hrew, hsum_compl]
    rw [hMabs, hCabs]
    ring
  exact ⟨p, hsupp, htv⟩

/-- Exact minimum characterization of the executed-support TV floor: `1 - ∑_{j<m} q_{(j)}` is
the least TV distance from `q : Convexity.StdSimplex ℝ (Fin E)` over all `m`-sparse simplex
vectors. -/
public theorem isLeast_tvDist_sparse_simplex {E m : ℕ}
    (q : Convexity.StdSimplex ℝ (Fin E)) (hm1 : 1 ≤ m) (hmE : m ≤ E) :
    IsLeast
      {d : ℝ | ∃ p : Convexity.StdSimplex ℝ (Fin E),
        p.support.card ≤ m ∧ d = tvDist p.weights q.weights}
      (1 - ∑ j : Fin m, descVal q.weights ⟨j.1, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hsupp, htv⟩ := exists_sparse_simplex_attaining_tvDist_floor q hm1 hmE
    exact ⟨p, hsupp, htv.symm⟩
  · rintro d ⟨p, hsupp, rfl⟩
    exact tvDist_ge_tail_mass_of_support_card_le q p hmE hsupp

/-- Combined executed-support floor for an `N`-step schedule selecting at most `k` experts per step:
any executed simplex occupancy supported inside the executed union has TV distance from `q` at
least `1 - ∑_{j < min E (N * k)} q_{(j)}`. -/
public theorem executed_support_tvDist_floor {E N k : ℕ}
    (q p : Convexity.StdSimplex ℝ (Fin E))
    (S : Fin N → Finset (Fin E)) (hcard : ∀ t : Fin N, (S t).card ≤ k)
    (hsupp : p.support ⊆ Finset.univ.biUnion S) :
    1 - ∑ j : Fin (min E (N * k)), descVal q.weights ⟨j.1, by omega⟩ ≤
      tvDist p.weights q.weights := by
  refine tvDist_ge_tail_mass_of_support_card_le q p (min_le_left E (N * k)) ?_
  exact (Finset.card_le_card hsupp).trans (executed_experts_card_le S hcard)

end

end Papers.arxiv_2610_14413

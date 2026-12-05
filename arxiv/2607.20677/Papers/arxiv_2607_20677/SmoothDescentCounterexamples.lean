module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20677.Smoothness
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Counterexample for Smooth Basic Descent (Theorem 3.6)

Explicit counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` witnessing the sharp continuity hypothesis of
Theorem 3.6 in `arXiv:2607.20677v1` (*First-Order Analysis of Optimization in Uniformly Convex
Metric Spaces: Directional Subderivatives and Basic Descent* by D. Russell Luke, Titus Pinta, and
Qinyu Yan), formalized under standard Lean axioms inside `namespace Papers.arxiv_2607_20677`.
The Theorem 1.1 non-open domain counterexample (`theorem11_nonopen_counterexample`) lives in
`Papers.arxiv_2607_20677.Theorem11Counterexample`.

## Main declarations

- `theorem36_lev_counterexample`: on `G = lp (fun _ : ℕ ↦ ℝ) 2`, a closed convex subset `U`,
  `x₀ ∈ U`, and a bounded-below function `f : G → ℝ` with `lowerLevelSet (ofRealFn f) (f x₀) ⊆ U`
  and `HasLocalUniformLipschitzGradOn U 1 f` (hence `ContinuousOn f U`) — omitting global
  `Continuous f` (`C(G)`) — together with `y ∈ descentSetOn U (ofRealFn f) x₀` where every
  `lam ∈ Ioc 0 1` leaves `f (uniqueGeodesic x₀ y lam) = f x₀` and Assumption 3.1(d) fails for all
  `M > 0` and `σ ∈ Ioc 0 1`.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

/-! ### 1. Theorem 3.6 Counterexample Without Global Continuity `C(G)` -/

section Theorem36Counterexample

private def ce36U : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {v | 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ (∀ m : ℕ, 0 ≤ v (m + 1)) ∧
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * v (m + 1)) ∧
    (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * v (m + 1)) ≤ 1 ∧
    (∑' m : ℕ, ((m : ℝ) + 1) * v (m + 1)) ≤ v 0}

private noncomputable def ce36Fn (v : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ := by
  classical
  exact if v ∈ ce36U then -(∑' m : ℕ, ((m : ℝ) + 1) * v (m + 1)) else 1

private lemma ce36Fn_of_mem {v : lp (fun _ : ℕ ↦ ℝ) 2} (hv : v ∈ ce36U) :
    ce36Fn v = -(∑' m : ℕ, ((m : ℝ) + 1) * v (m + 1)) := by
  classical
  rw [ce36Fn]
  exact ite_eq_left hv

private lemma ce36Fn_of_not_mem {v : lp (fun _ : ℕ ↦ ℝ) 2} (hv : v ∉ ce36U) : ce36Fn v = 1 := by
  classical
  rw [ce36Fn]
  exact ite_eq_right fun h ↦ absurd h hv

private lemma ce36_coord_sub_le_dist (w u : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    |w i - u i| ≤ dist w u := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (w - u) i
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  simpa only [lp.coeFn_sub, Pi.sub_apply] using h

private lemma ce36_continuous_coord (i : ℕ) :
    Continuous (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v i) :=
  Metric.continuous_iff.2 fun u ε hε ↦ ⟨ε, hε, fun w hw ↦
    (ce36_coord_sub_le_dist w u i).trans_lt hw⟩

private lemma ce36_summable_lin {v : lp (fun _ : ℕ ↦ ℝ) 2} (hv : v ∈ ce36U) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * v (m + 1)) := by
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (hv.2.2.1 m))
    (fun m ↦ ?_) hv.2.2.2.1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmul : ((m : ℝ) + 1) * 1 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hm1 (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith) (hv.2.2.1 m)

private lemma ce36_zero_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ ce36U := by
  refine ⟨by simp, by simp, fun m ↦ by simp, by simp, by simp, by simp⟩

private lemma ce36Fn_zero : ce36Fn 0 = 0 := by
  rw [ce36Fn_of_mem ce36_zero_mem]
  simp

private lemma ce36Fn_neg_one_le (v : lp (fun _ : ℕ ↦ ℝ) 2) : -1 ≤ ce36Fn v := by
  by_cases hv : v ∈ ce36U
  · rw [ce36Fn_of_mem hv]; linarith [hv.2.1, hv.2.2.2.2.2]
  · rw [ce36Fn_of_not_mem hv]; norm_num

private lemma ce36U_convex : IsGeodesicallyConvex ce36U := by
  rw [isGeodesicallyConvex_iff_uniqueGeodesic]
  intro u hu v hv t ht
  rw [mem_ofPred, uniqueGeodesic_eq_lineMap u v ht]
  have hz_coord (i : ℕ) : ((1 - t) • u + t • v) i = (1 - t) * u i + t * v i := by
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hsum_sq : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * ((1 - t) • u + t • v) (m + 1)) := by
    have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * ((1 - t) • u + t • v) (m + 1)) =
        fun m : ℕ ↦ (1 - t) * (((m : ℝ) + 1) ^ 2 * u (m + 1)) +
          t * (((m : ℝ) + 1) ^ 2 * v (m + 1)) := by
      ext m; rw [hz_coord]; ring
    rw [heq]
    exact (hu.2.2.2.1.mul_left (1 - t)).add (hv.2.2.2.1.mul_left t)
  refine ⟨?_, ?_, fun m ↦ ?_, hsum_sq, ?_, ?_⟩
  · rw [hz_coord]; exact add_nonneg (mul_nonneg h1t hu.1) (mul_nonneg ht.1 hv.1)
  · rw [hz_coord]; nlinarith [ht.1, h1t, hu.2.1, hv.2.1]
  · rw [hz_coord]; exact add_nonneg (mul_nonneg h1t (hu.2.2.1 m)) (mul_nonneg ht.1 (hv.2.2.1 m))
  · have hts : (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * ((1 - t) • u + t • v) (m + 1)) =
        (1 - t) * (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * u (m + 1)) +
          t * (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * v (m + 1)) := by
      calc (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * ((1 - t) • u + t • v) (m + 1))
          = ∑' m : ℕ, ((1 - t) * (((m : ℝ) + 1) ^ 2 * u (m + 1)) +
              t * (((m : ℝ) + 1) ^ 2 * v (m + 1))) := by
            congr 1; ext m; rw [hz_coord]; ring
        _ = (∑' m : ℕ, (1 - t) * (((m : ℝ) + 1) ^ 2 * u (m + 1))) +
              ∑' m : ℕ, t * (((m : ℝ) + 1) ^ 2 * v (m + 1)) :=
            (hu.2.2.2.1.mul_left (1 - t)).tsum_add (hv.2.2.2.1.mul_left t)
        _ = (1 - t) * (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * u (m + 1)) +
              t * (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * v (m + 1)) := by
            rw [tsum_mul_left, tsum_mul_left]
    rw [hts]
    nlinarith [ht.1, h1t, hu.2.2.2.2.1, hv.2.2.2.2.1]
  · have hts : (∑' m : ℕ, ((m : ℝ) + 1) * ((1 - t) • u + t • v) (m + 1)) =
        (1 - t) * (∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1)) +
          t * (∑' m : ℕ, ((m : ℝ) + 1) * v (m + 1)) := by
      calc (∑' m : ℕ, ((m : ℝ) + 1) * ((1 - t) • u + t • v) (m + 1))
          = ∑' m : ℕ, ((1 - t) * (((m : ℝ) + 1) * u (m + 1)) +
              t * (((m : ℝ) + 1) * v (m + 1))) := by
            congr 1; ext m; rw [hz_coord]; ring
        _ = (∑' m : ℕ, (1 - t) * (((m : ℝ) + 1) * u (m + 1))) +
              ∑' m : ℕ, t * (((m : ℝ) + 1) * v (m + 1)) :=
            ((ce36_summable_lin hu).mul_left (1 - t)).tsum_add
              ((ce36_summable_lin hv).mul_left t)
        _ = (1 - t) * (∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1)) +
              t * (∑' m : ℕ, ((m : ℝ) + 1) * v (m + 1)) := by
            rw [tsum_mul_left, tsum_mul_left]
    rw [hts, hz_coord]
    nlinarith [ht.1, h1t, hu.2.2.2.2.2, hv.2.2.2.2.2]

private lemma ce36_tendsto_range_sum {w : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {u : lp (fun _ : ℕ ↦ ℝ) 2}
    (hcoord : ∀ i : ℕ, Tendsto (fun n ↦ w n i) atTop (𝓝 (u i))) (c : ℕ → ℝ) (N : ℕ) :
    Tendsto (fun n ↦ ∑ m ∈ Finset.range N, c m * w n (m + 1)) atTop
      (𝓝 (∑ m ∈ Finset.range N, c m * u (m + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simpa only [Finset.sum_range_succ] using ih.add (tendsto_const_nhds.mul (hcoord (N + 1)))

private lemma ce36U_closed : IsClosed ce36U := by
  rw [← isSeqClosed_iff_isClosed]
  intro w u hw hlim
  have hcoord (i : ℕ) : Tendsto (fun n ↦ w n i) atTop (𝓝 (u i)) :=
    ((ce36_continuous_coord i).continuousAt (x := u)).tendsto.comp hlim
  have hu0_nonneg : 0 ≤ u 0 := ge_of_tendsto (hcoord 0) (Eventually.of_forall fun n ↦ (hw n).1)
  have hu0_le : u 0 ≤ 1 := le_of_tendsto (hcoord 0) (Eventually.of_forall fun n ↦ (hw n).2.1)
  have hu_nonneg (m : ℕ) : 0 ≤ u (m + 1) :=
    ge_of_tendsto (hcoord (m + 1)) (Eventually.of_forall fun n ↦ (hw n).2.2.1 m)
  have hsq_partial (N : ℕ) :
      ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ 2 * u (m + 1) ≤ 1 := by
    have htend := ce36_tendsto_range_sum hcoord (fun m ↦ ((m : ℝ) + 1) ^ 2) N
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    exact ((hw n).2.2.2.1.sum_le_tsum (Finset.range N)
      fun m _ ↦ mul_nonneg (by positivity) ((hw n).2.2.1 m)).trans (hw n).2.2.2.2.1
  have hsq_summable : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * u (m + 1)) :=
    summable_of_sum_range_le (fun m ↦ mul_nonneg (by positivity) (hu_nonneg m)) hsq_partial
  have hsq_tsum : ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * u (m + 1) ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun m ↦ mul_nonneg (by positivity) (hu_nonneg m)) hsq_partial
  have hlin_partial (N : ℕ) :
      ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * u (m + 1) ≤ u 0 := by
    have htend := (ce36_tendsto_range_sum hcoord (fun m ↦ (m : ℝ) + 1) N).sub (hcoord 0)
    have hle0 : (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * u (m + 1)) - u 0 ≤ 0 := by
      refine le_of_tendsto htend (Eventually.of_forall fun n ↦ sub_nonpos.2 ?_)
      exact ((ce36_summable_lin (hw n)).sum_le_tsum (Finset.range N)
        fun m _ ↦ mul_nonneg (by positivity) ((hw n).2.2.1 m)).trans (hw n).2.2.2.2.2
    linarith
  have hlin_tsum : ∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1) ≤ u 0 :=
    Real.tsum_le_of_sum_range_le (fun m ↦ mul_nonneg (by positivity) (hu_nonneg m)) hlin_partial
  exact ⟨hu0_nonneg, hu0_le, hu_nonneg, hsq_summable, hsq_tsum, hlin_tsum⟩

private lemma ce36Fn_tail_le {w : lp (fun _ : ℕ ↦ ℝ) 2} (hw : w ∈ ce36U) (N : ℕ) :
    0 ≤ ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1) ∧
      ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1) ≤ 1 / ((N : ℝ) + 1) := by
  have hlin_shift : Summable (fun k : ℕ ↦ (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1)) := by
    have h := (summable_nat_add_iff N).2 (ce36_summable_lin hw)
    simpa only [add_right_comm _ 1 N] using h
  have hsq_shift : Summable (fun k : ℕ ↦ (((k + N : ℕ) : ℝ) + 1) ^ 2 * w (k + N + 1)) := by
    have h := (summable_nat_add_iff N).2 hw.2.2.2.1
    simpa only [add_right_comm _ 1 N] using h
  have hnn : 0 ≤ ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1) :=
    tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hw.2.2.1 (k + N))
  have hsq_le : ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) ^ 2 * w (k + N + 1) ≤ 1 := by
    have hsplit := hw.2.2.2.1.sum_add_tsum_nat_add N
    have hhead : 0 ≤ ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ 2 * w (m + 1) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hw.2.2.1 m)
    have hsum_eq :
        (∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ 2 * w (m + 1)) +
          ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) ^ 2 * w (k + N + 1) =
          ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * w (m + 1) := by
      simpa only [add_right_comm _ 1 N] using hsplit
    linarith [hw.2.2.2.2.1]
  have hpt (k : ℕ) :
      (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1) ≤
        (1 / ((N : ℝ) + 1)) * ((((k + N : ℕ) : ℝ) + 1) ^ 2 * w (k + N + 1)) := by
    have hN : (N : ℝ) + 1 ≤ ((k + N : ℕ) : ℝ) + 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfrac : ((k + N : ℕ) : ℝ) + 1 ≤
        (1 / ((N : ℝ) + 1)) * (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), sq]
      exact mul_le_mul_of_nonneg_left hN (by positivity)
    calc (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1)
        ≤ ((1 / ((N : ℝ) + 1)) * (((k + N : ℕ) : ℝ) + 1) ^ 2) * w (k + N + 1) :=
          mul_le_mul_of_nonneg_right hfrac (hw.2.2.1 (k + N))
      _ = (1 / ((N : ℝ) + 1)) * ((((k + N : ℕ) : ℝ) + 1) ^ 2 * w (k + N + 1)) := by ring
  have hbound : ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1) ≤
      (1 / ((N : ℝ) + 1)) * ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) ^ 2 * w (k + N + 1) := by
    rw [← tsum_mul_left]
    exact hlin_shift.tsum_le_tsum hpt (hsq_shift.mul_left _)
  exact ⟨hnn, hbound.trans (by nlinarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity])⟩

private lemma ce36Fn_continuousOn : ContinuousOn ce36Fn ce36U := by
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  set C : ℝ := (∑ m ∈ Finset.range N, ((m : ℝ) + 1)) + 1
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ m ∈ Finset.range N, ((m : ℝ) + 1) :=
      Finset.sum_nonneg fun m _ ↦ by positivity
    linarith
  refine ⟨ε / (2 * C), div_pos hε (by positivity), fun {w} hw hdist ↦ ?_⟩
  rw [Real.dist_eq, ce36Fn_of_mem hw, ce36Fn_of_mem hu]
  have hsplit_w := (ce36_summable_lin hw).sum_add_tsum_nat_add N
  have hsplit_u := (ce36_summable_lin hu).sum_add_tsum_nat_add N
  have htw := ce36Fn_tail_le hw N
  have htu := ce36Fn_tail_le hu N
  have htail_diff :
      |(∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * u (k + N + 1)) -
        (∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1))| < ε / 2 :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  have hhead_diff :
      |(∑ m ∈ Finset.range N, ((m : ℝ) + 1) * u (m + 1)) -
        (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * w (m + 1))| < ε / 2 := by
    rw [abs_sub_comm]
    have hsum :
        (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * w (m + 1)) -
          (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * u (m + 1)) =
          ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * (w (m + 1) - u (m + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum]
    have htri : |∑ m ∈ Finset.range N, ((m : ℝ) + 1) * (w (m + 1) - u (m + 1))| ≤
        (∑ m ∈ Finset.range N, ((m : ℝ) + 1)) * dist w u := by
      calc |∑ m ∈ Finset.range N, ((m : ℝ) + 1) * (w (m + 1) - u (m + 1))|
          ≤ ∑ m ∈ Finset.range N, |((m : ℝ) + 1) * (w (m + 1) - u (m + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * dist w u := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (ce36_coord_sub_le_dist w u (m + 1)) (by positivity)
        _ = (∑ m ∈ Finset.range N, ((m : ℝ) + 1)) * dist w u := by rw [← Finset.sum_mul]
    have hC1 : (∑ m ∈ Finset.range N, ((m : ℝ) + 1)) * dist w u <
        (∑ m ∈ Finset.range N, ((m : ℝ) + 1) + 1) * (ε / (2 * C)) := by
      refine mul_lt_mul_of_nonneg_of_pos' (by linarith) hdist (by positivity) hC
    have hEq : (∑ m ∈ Finset.range N, ((m : ℝ) + 1) + 1) * (ε / (2 * C)) = ε / 2 := by
      dsimp only [C]; field_simp [hC.ne']
    exact htri.trans_lt (hC1.trans_eq hEq)
  have hdiff_eq :
      -(∑' m : ℕ, ((m : ℝ) + 1) * w (m + 1)) - -(∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1)) =
        ((∑ m ∈ Finset.range N, ((m : ℝ) + 1) * u (m + 1)) -
          (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * w (m + 1))) +
        ((∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * u (k + N + 1)) -
          (∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1))) := by
    have hw_eq : (∑' m : ℕ, ((m : ℝ) + 1) * w (m + 1)) =
        (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * w (m + 1)) +
          ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * w (k + N + 1) := by
      simpa only [add_right_comm _ 1 N] using hsplit_w.symm
    have hu_eq : (∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1)) =
        (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * u (m + 1)) +
          ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) * u (k + N + 1) := by
      simpa only [add_right_comm _ 1 N] using hsplit_u.symm
    rw [hw_eq, hu_eq]; ring
  rw [hdiff_eq]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hhead_diff htail_diff).trans_eq (by ring))

private lemma ce36Fn_affine {u v : lp (fun _ : ℕ ↦ ℝ) 2} (hu : u ∈ ce36U) (hv : v ∈ ce36U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ce36Fn (uniqueGeodesic u v t) = (1 - t) * ce36Fn u + t * ce36Fn v := by
  have hz : uniqueGeodesic u v t ∈ ce36U :=
    (isGeodesicallyConvex_iff_uniqueGeodesic.1 ce36U_convex) u hu v hv t ht
  rw [ce36Fn_of_mem hz, ce36Fn_of_mem hu, ce36Fn_of_mem hv]
  have hz_coord (m : ℕ) :
      (uniqueGeodesic u v t) (m + 1) = (1 - t) * u (m + 1) + t * v (m + 1) := by
    rw [uniqueGeodesic_eq_lineMap u v ht, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hts : (∑' m : ℕ, ((m : ℝ) + 1) * (uniqueGeodesic u v t) (m + 1)) =
      (1 - t) * (∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1)) +
        t * (∑' m : ℕ, ((m : ℝ) + 1) * v (m + 1)) := by
    calc (∑' m : ℕ, ((m : ℝ) + 1) * (uniqueGeodesic u v t) (m + 1))
        = ∑' m : ℕ, ((1 - t) * (((m : ℝ) + 1) * u (m + 1)) +
            t * (((m : ℝ) + 1) * v (m + 1))) := by
          congr 1; ext m; rw [hz_coord]; ring
      _ = (∑' m : ℕ, (1 - t) * (((m : ℝ) + 1) * u (m + 1))) +
            ∑' m : ℕ, t * (((m : ℝ) + 1) * v (m + 1)) :=
          ((ce36_summable_lin hu).mul_left (1 - t)).tsum_add ((ce36_summable_lin hv).mul_left t)
      _ = (1 - t) * (∑' m : ℕ, ((m : ℝ) + 1) * u (m + 1)) +
            t * (∑' m : ℕ, ((m : ℝ) + 1) * v (m + 1)) := by
          rw [tsum_mul_left, tsum_mul_left]
  rw [hts]; ring

private lemma ce36Fn_lipschitzGrad : HasLocalUniformLipschitzGradOn ce36U 1 ce36Fn := by
  rw [hasLocalUniformLipschitzGradOn_iff]
  refine ⟨zero_lt_one, isGeodesicallyC1On_iff.2 ⟨ce36Fn_continuousOn, fun u hu v hv _ ↦ ?_⟩,
    fun u hu v hv t ht s hs ↦ ?_⟩
  · rw [isGeodesicallyC1Along_iff]
    have hlin : ContDiff ℝ 1 (fun τ : ℝ ↦ (1 - τ) * ce36Fn u + τ * ce36Fn v) := by fun_prop
    exact hlin.contDiffOn.congr fun τ hτ ↦ by
      rw [CenteredGeodesic.ofEndpoint_apply, ce36Fn_affine hu hv hτ]
  · rcases eq_or_ne u v with rfl | huv
    · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
        normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
    · have hnorm_at (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
          normDirDeriv (ofRealFn ce36Fn) (uniqueGeodesic u v r)
            (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
            (ce36Fn v - ce36Fn u) / dist u v := by
        have hxr : uniqueGeodesic u v r ∈ ce36U :=
          (isGeodesicallyConvex_iff_uniqueGeodesic.1 ce36U_convex) u hu v hv r ⟨hr.1, hr.2.le⟩
        have hdir :
            dirDeriv (ofRealFn ce36Fn) (uniqueGeodesic u v r)
              (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
              ce36Fn v - ce36Fn (uniqueGeodesic u v r) := by
          have hd : HasDerivAt
              (fun τ : ℝ ↦ (1 - τ) * ce36Fn (uniqueGeodesic u v r) + τ * ce36Fn v)
              (ce36Fn v - ce36Fn (uniqueGeodesic u v r)) 0 := by
            have hg :=
              (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))).mul_const
                (ce36Fn (uniqueGeodesic u v r))).fun_add
                ((hasDerivAt_id' (0 : ℝ)).mul_const (ce36Fn v))
            simpa using hg.congr_deriv (by ring)
          refine (hasRadialDirDerivAt_of_hasDerivWithinAt_Ioi <|
            hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_).2
          · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
            rw [CenteredGeodesic.ofEndpoint_apply, ce36Fn_affine hxr hv ⟨hτ.1.le, hτ.2.le⟩]
          · rw [(CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v).apply_zero]; ring
        rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
          CenteredGeodesic.endpoint_ofEndpoint, hdir, ce36Fn_affine hu hv ⟨hr.1, hr.2.le⟩,
          dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩]
        have h1r : 1 - r ≠ 0 := (sub_pos.2 hr.2).ne'
        have hd0 : dist u v ≠ 0 := (dist_pos.2 huv).ne'
        have hnum : ce36Fn v - ((1 - r) * ce36Fn u + r * ce36Fn v) =
            (1 - r) * (ce36Fn v - ce36Fn u) := by ring
        rw [hnum]
        field_simp [h1r, hd0]
      rw [hnorm_at t ht, hnorm_at s hs, sub_self, abs_zero]
      exact dist_nonneg.trans_eq (one_mul _).symm

private lemma ce36_ereal_coe_mul_le {s r : ℝ} (hs : 0 ≤ s) {a : EReal}
    (ha : a ≤ (r : EReal)) : (s : EReal) * a ≤ ((s * r : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot =>
    rcases hs.eq_or_lt with rfl | hsp
    · simp
    · rw [EReal.coe_mul_bot_of_pos hsp]; exact bot_le
  | coe b =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 ha) hs
  | top => exact absurd ha (not_le_of_gt (EReal.coe_lt_top r))

/-- **Theorem 3.6 Level-Set Counterexample**: on the Hilbert space `G = lp (fun _ : ℕ ↦ ℝ) 2`
(which is `CompleteSpace` and `IsPUniformlyConvexMetricSpace G 2 2`), there exist a closed convex
set `U`, `x₀ ∈ U`, and a bounded-below function `f : G → ℝ` with `lowerLevelSet (ofRealFn f) (f x₀)
⊆ U` and `HasLocalUniformLipschitzGradOn U 1 f` (hence `ContinuousOn f U`) — omitting global
continuity `Continuous f` (`C(G)`) — together with `y ∈ descentSetOn U (ofRealFn f) x₀` such that:
1. `f (uniqueGeodesic x₀ y lam) = f x₀` (so `¬ f (uniqueGeodesic x₀ y lam) < f x₀`) for all
   `lam ∈ Ioc 0 1`, refuting literal Theorem 3.6(i)'s small-step strict decrease when `C(G)` and
   `U ∈ 𝓝 x₀` are absent;
2. Assumption 3.1(d) fails for every `M > 0` and `σ ∈ Ioc 0 1`. -/
theorem theorem36_lev_counterexample :
    let G := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (U : Set G) (f : G → ℝ) (x₀ y : G),
      IsPUniformlyConvexMetricSpace G 2 2 ∧
        CompleteSpace G ∧
        IsGeodesicallyConvex U ∧
        IsClosed U ∧
        x₀ ∈ U ∧
        lowerLevelSet (ofRealFn f) (f x₀) ⊆ U ∧
        (∀ v : G, -1 ≤ f v) ∧
        HasLocalUniformLipschitzGradOn U 1 f ∧
        ¬ Continuous f ∧
        y ∈ descentSetOn U (ofRealFn f) x₀ ∧
        (∀ lam ∈ Ioc (0 : ℝ) 1,
          f (uniqueGeodesic x₀ y lam) = f x₀ ∧
          ¬ f (uniqueGeodesic x₀ y lam) < f x₀) ∧
        (∀ M > (0 : ℝ), ∀ σ ∈ Ioc (0 : ℝ) 1, ∃ lam ∈ Ioc (0 : ℝ) 1,
          (ofRealFn f x₀).toEReal +
            ((lam * σ : ℝ) : EReal) *
              dirSubderiv (ofRealFn f) x₀ (CenteredGeodesic.ofEndpoint x₀ y) +
            ((lam ^ 2 * M * dist x₀ y ^ 2 : ℝ) : EReal) <
            (ofRealFn f (uniqueGeodesic x₀ y lam)).toEReal) := by
  let G := lp (fun _ : ℕ ↦ ℝ) 2
  let x₀ : G := 0
  let y : G := lp.single 2 0 (1 : ℝ)
  refine ⟨ce36U, ce36Fn, x₀, y, inferInstance, inferInstance, ce36U_convex, ce36U_closed,
    ce36_zero_mem, ?_, ce36Fn_neg_one_le, ce36Fn_lipschitzGrad, ?_⟩
  · intro v hv
    rw [mem_lowerLevelSet_iff, ofRealFn_apply, WithTop.coe_le_coe, ce36Fn_zero] at hv
    by_contra hvU
    have h1 : ce36Fn v = 1 := ce36Fn_of_not_mem hvU
    linarith
  · have hy0 : y 0 = 1 := by simp [y]
    have hy_succ (m : ℕ) : y (m + 1) = 0 := by simp [y]
    have hy_mem : y ∈ ce36U := by
      refine ⟨by rw [hy0]; exact zero_le_one, by rw [hy0], fun m ↦ by rw [hy_succ], ?_, ?_, ?_⟩
      · simpa only [hy_succ, mul_zero] using summable_zero
      · simp [hy_succ]
      · simp [hy_succ, hy0]
    have hy_fn : ce36Fn y = 0 := by
      rw [ce36Fn_of_mem hy_mem]
      simp [hy_succ]
    have hdy : dist x₀ y = 1 := by
      rw [dist_zero_left, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    have hyx : y ≠ x₀ := by
      intro h
      rw [h, dist_self] at hdy
      norm_num at hdy
    let w : ℕ → G := fun m ↦ y + (1 / ((m : ℝ) + 1)) • lp.single 2 (m + 1) (1 : ℝ)
    have hw_dist (m : ℕ) : dist (w m) y = 1 / ((m : ℝ) + 1) := by
      rw [dist_eq_norm, show w m - y = (1 / ((m : ℝ) + 1)) • lp.single 2 (m + 1) 1 by
        dsimp only [w]; abel]
      rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hw_tend : Tendsto w atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [hw_dist m]
      have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact hle.trans_lt hN
    have hnot_cont : ¬ Continuous ce36Fn := by
      intro hc
      have hw_ge1 (m : ℕ) (hm : 1 ≤ m) : w m ∉ ce36U := by
        intro hwU
        have hcoord : w m (m + 1) = 1 / ((m : ℝ) + 1) := by
          rw [lp.coeFn_add, Pi.add_apply, hy_succ, zero_add, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul, lp.coeFn_single, Pi.single_eq_same, mul_one]
        have hterm_le : ((m : ℝ) + 1) ^ 2 * w m (m + 1) ≤
            ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * w m (j + 1) :=
          hwU.2.2.2.1.le_tsum m fun j _ ↦ mul_nonneg (by positivity) (hwU.2.2.1 j)
        have hterm_eq : ((m : ℝ) + 1) ^ 2 * w m (m + 1) = (m : ℝ) + 1 := by
          rw [hcoord]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
        have hm1 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
          linarith
        linarith [hwU.2.2.2.2.1]
      have hfw (m : ℕ) (hm : 1 ≤ m) : ce36Fn (w m) = 1 := ce36Fn_of_not_mem (hw_ge1 m hm)
      have htend_1 : Tendsto (fun m ↦ ce36Fn (w m)) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun m hm ↦ (hfw m hm).symm⟩)
      have htend_0 : Tendsto (fun m ↦ ce36Fn (w m)) atTop (𝓝 0) := by
        rw [← hy_fn]
        exact (hc.continuousAt (x := y)).tendsto.comp hw_tend
      exact absurd (tendsto_nhds_unique htend_1 htend_0) one_ne_zero
    have hsub_w (m : ℕ) :
        geodesicSubslope (ofRealFn ce36Fn) x₀ (CenteredGeodesic.ofEndpoint x₀ (w m)) ≤
          ((-1 : ℝ) : EReal) := by
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hcongr : diffQuotient (ofRealFn ce36Fn) x₀ (CenteredGeodesic.ofEndpoint x₀ (w m)) =ᶠ[
          𝓝[>] (0 : ℝ)] fun _ ↦ ((-1 : ℝ) : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)] with t ht
        have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
        have ht1 : t ≤ 1 := ht.2.le.trans hm1
        rw [diffQuotient_ofRealFn, CenteredGeodesic.ofEndpoint_apply,
          uniqueGeodesic_eq_lineMap x₀ (w m) ⟨ht.1.le, ht1⟩, smul_zero, zero_add]
        have hcoord0 : (t • w m) 0 = t := by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, hy0,
            lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single,
            Pi.single_eq_of_ne (Nat.succ_ne_zero m).symm, mul_zero, add_zero, mul_one]
        have hcoord_s (j : ℕ) :
            (t • w m) (j + 1) = if j = m then t / ((m : ℝ) + 1) else 0 := by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, hy_succ,
            zero_add, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
          split_ifs with hjm
          · subst hjm; rw [Pi.single_eq_same]; ring
          · rw [Pi.single_eq_of_ne (fun h ↦ hjm (Nat.succ.inj h)), mul_zero, mul_zero]
        have hsq_single (j : ℕ) :
            ((j : ℝ) + 1) ^ 2 * (t • w m) (j + 1) =
              if j = m then ((m : ℝ) + 1) * t else 0 := by
          rw [hcoord_s]
          split_ifs with hjm
          · subst hjm; field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]
          · ring
        have hlin_single (j : ℕ) :
            ((j : ℝ) + 1) * (t • w m) (j + 1) = if j = m then t else 0 := by
          rw [hcoord_s]
          split_ifs with hjm
          · subst hjm; field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]
          · ring
        have hmem_t : t • w m ∈ ce36U := by
          refine ⟨by rw [hcoord0]; exact ht.1.le, by rw [hcoord0]; exact ht1, fun j ↦ ?_,
            ?_, ?_, ?_⟩
          · rw [hcoord_s]
            split_ifs
            · exact div_nonneg ht.1.le (by positivity)
            · exact le_rfl
          · simp_rw [hsq_single]
            exact summable_of_ne_finset_zero (s := {m}) fun j hj ↦
              ite_eq_right fun h ↦ absurd h (Finset.mem_singleton.not.1 hj)
          · simp_rw [hsq_single]
            rw [tsum_ite_eq]
            calc ((m : ℝ) + 1) * t ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left ht.2.le (by positivity)
              _ = 1 := by field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
          · simp_rw [hlin_single]
            rw [tsum_ite_eq, hcoord0]
        have hft : ce36Fn (t • w m) = -t := by
          rw [ce36Fn_of_mem hmem_t]
          simp_rw [hlin_single]
          rw [tsum_ite_eq]
        rw [hft, ce36Fn_zero, sub_zero, neg_div, div_self ht.1.ne']
      rw [geodesicSubslope_def, (tendsto_const_nhds.congr' hcongr.symm).liminf_eq]
    have hdir_sub :
        dirSubderiv (ofRealFn ce36Fn) x₀ (CenteredGeodesic.ofEndpoint x₀ y) ≤
          ((-1 : ℝ) : EReal) := by
      rw [dirSubderiv_def, liminf_eq]
      refine sSup_le fun a ha ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (mem_ofPred.1 ha)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
      have hdist : dist (CenteredGeodesic.ofEndpoint x₀ (w m)) (CenteredGeodesic.ofEndpoint x₀ y) <
          r := by
        rw [CenteredGeodesic.dist_def, CenteredGeodesic.endpoint_ofEndpoint,
          CenteredGeodesic.endpoint_ofEndpoint, hw_dist m]
        exact hm
      exact (hball hdist).trans (hsub_w m)
    have hnorm_neg :
        normDirSubderiv (ofRealFn ce36Fn) x₀ (CenteredGeodesic.ofEndpoint x₀ y) < 0 := by
      rw [normDirSubderiv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, hdy, EReal.coe_one, div_one]
      exact hdir_sub.trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))
    have hy_desc : y ∈ descentSetOn ce36U (ofRealFn ce36Fn) x₀ :=
      mem_descentSetOn_iff.2 ⟨hy_mem, hyx, hnorm_neg⟩
    have hflat (lam : ℝ) (hlam : lam ∈ Ioc (0 : ℝ) 1) :
        ce36Fn (uniqueGeodesic x₀ y lam) = ce36Fn x₀ := by
      rw [ce36Fn_affine ce36_zero_mem hy_mem ⟨hlam.1.le, hlam.2⟩, ce36Fn_zero, hy_fn, mul_zero,
        mul_zero, add_zero]
    refine ⟨hnot_cont, hy_desc, fun lam hlam ↦ ⟨hflat lam hlam, fun hlt ↦ ?_⟩,
      fun M hM σ hσ ↦ ?_⟩
    · rw [hflat lam hlam] at hlt
      exact lt_irrefl _ hlt
    · set lam : ℝ := min 1 (σ / (2 * M))
      have hlam_pos : 0 < lam := lt_min zero_lt_one (div_pos hσ.1 (by positivity))
      have hlam_mem : lam ∈ Ioc (0 : ℝ) 1 := ⟨hlam_pos, min_le_left _ _⟩
      refine ⟨lam, hlam_mem, ?_⟩
      rw [ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe, WithTop.toEReal_coe, hdy,
        hflat lam hlam_mem, ce36Fn_zero, EReal.coe_zero, zero_add]
      have hmul_le : ((lam * σ : ℝ) : EReal) *
          dirSubderiv (ofRealFn ce36Fn) x₀ (CenteredGeodesic.ofEndpoint x₀ y) ≤
          ((-(lam * σ) : ℝ) : EReal) := by
        simpa only [mul_neg, mul_one] using
          ce36_ereal_coe_mul_le (mul_pos hlam_pos hσ.1).le hdir_sub
      have hsum_lt : ((-(lam * σ) : ℝ) : EReal) + ((lam ^ 2 * M * 1 ^ 2 : ℝ) : EReal) <
          (0 : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        have hlam_M : lam * M ≤ σ / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq (by
            field_simp [hM.ne'])
        nlinarith [hlam_pos, hσ.1]
      exact (calc ((lam * σ : ℝ) : EReal) *
              dirSubderiv (ofRealFn ce36Fn) x₀ (CenteredGeodesic.ofEndpoint x₀ y) +
            ((lam ^ 2 * M * 1 ^ 2 : ℝ) : EReal)
          ≤ ((-(lam * σ) : ℝ) : EReal) + ((lam ^ 2 * M * 1 ^ 2 : ℝ) : EReal) := by gcongr
        _ < (0 : EReal) := hsum_lt)

end Theorem36Counterexample

end Papers.arxiv_2607_20677

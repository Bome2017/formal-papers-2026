/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "Hardy Subspaces with Sparse
   Fourier Spectrum and Muntz Space", arXiv:2606.01105, https://arxiv.org/abs/2606.01105.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01105.Defs
public import Papers.arxiv_2606_01105.HilbertInequality

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Radial $L^2(0, 1)$ Bounds for $H^2(\mathbb{D})$ and Converse to Clarkson–Erdős

This module formalizes Section 3 of `arXiv:2606.01105` (*Hardy Subspaces with Sparse Fourier
Spectrum and Müntz Spaces* by Elias Zikkos):

* `radialSlice`: the radial slice $t \mapsto f(t e^{i\theta})$ of $f \in H^2(\mathbb{D})$.
* `radial_memLp`, `radial_integral_norm_sq_le`: Lemma 3.1, proving that for
  every $f \in H^2(\mathbb{D})$ and $\theta \in \mathbb{R}$, the radial function
  $t \mapsto f(t e^{i\theta})$ belongs to $L^2(0, 1)$ and satisfies
  $\int_0^1 |f(t e^{i\theta})|^2 \, dt \le \pi \|f\|_{H^2}^2$.
* `mem_muntzClosedSpanSeq_of_tendstoLocallyUniformlyOn`: Lemma 3.2, proving
  the converse to Clarkson–Erdős without assuming $\sum_{n=0}^\infty 1 / \lambda_n < \infty$:
  any $f \in L^2(0, 1)$ represented on $[0, 1)$ as a locally uniformly convergent series
  $f(t) = \sum_{n=0}^\infty c_n t^{\lambda_n}$ belongs to the closed span $\overline{M_\Lambda}$
  in $L^2(0, 1)$.

## Source correspondence

In `EliasZikkos2026HardyMuntzMay31.tex`:

* Section 3.1 (`\label{1}`, lines 258–297): `radialSlice`,
  `radial_memLp`, `radial_integral_norm_sq_le`.
* Section 3.2 (`\label{converse}`, lines 311–377):
  `mem_muntzClosedSpanSeq_of_tendstoLocallyUniformlyOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2606_01105

/-! ### 1. Radial $L^2(0, 1)$ Bound for Hardy Functions -/

/-- The radial slice $t \mapsto f(t e^{i\theta})$ of $f \in H^2(\mathbb{D})$. -/
def radialSlice (f : TauCeti.HardySpace) (θ : ℝ) (t : ℝ) : ℂ :=
  f.diskFunction ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Definitional unfolding for `radialSlice`. -/
theorem radialSlice_def (f : TauCeti.HardySpace) (θ t : ℝ) :
    radialSlice f θ t = f.diskFunction ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := rfl

private lemma continuous_finset_sum_aux {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ℕ) (f : ℕ → α → β)
    (hf : ∀ n ∈ s, Continuous (f n)) :
    Continuous fun a : α ↦ ∑ n ∈ s, f n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x : α ↦ ∑ n ∈ insert a s, f n x) = fun x : α ↦ f a x + ∑ n ∈ s, f n x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn))

private lemma integral_finset_sum_Ioc_aux {a b : ℝ} (s : Finset ℕ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n ∈ s, Continuous (f n)) :
    (∫ t in a..b, ∑ n ∈ s, f n t) = ∑ n ∈ s, ∫ t in a..b, f n t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h1 : (fun t : ℝ ↦ ∑ n ∈ insert k s, f n t) = fun t : ℝ ↦ f k t + ∑ n ∈ s, f n t := by
      ext t; exact Finset.sum_insert hk
    rw [h1, Finset.sum_insert hk, intervalIntegral.integral_add
      ((hf k (Finset.mem_insert_self k s)).intervalIntegrable a b)
      ((continuous_finset_sum_aux s f fun n hn ↦
        hf n (Finset.mem_insert_of_mem hn)).intervalIntegrable a b), ih]
    exact fun n hn ↦ hf n (Finset.mem_insert_of_mem hn)

private lemma norm_mul_exp_ofReal_mul_I (t θ : ℝ) :
    ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = |t| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuousOn_radialSlice (f : TauCeti.HardySpace) (θ : ℝ) :
    ContinuousOn (radialSlice f θ) (Set.Ioo (0 : ℝ) 1) := by
  refine f.analyticOnNhd_diskFunction.continuousOn.comp
    (Complex.continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, norm_mul_exp_ofReal_mul_I, abs_of_pos ht.1]
  exact ht.2

private lemma radialSlice_partialSum_tendstoUniformlyOn (f : TauCeti.HardySpace) (θ : ℝ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N,
        fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ n * (t : ℂ) ^ n)
      (radialSlice f θ) atTop (Set.Icc 0 ρ) := by
  have hM_summ : Summable fun n : ℕ ↦ ‖f‖ * ρ ^ n :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left ‖f‖
  have hunif := tendstoUniformlyOn_tsum hM_summ
    (f := fun n : ℕ ↦ fun t : ℝ ↦
      fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) *
        Complex.exp ((θ : ℂ) * Complex.I) ^ n * (t : ℂ) ^ n)
    fun n t (ht : t ∈ Set.Icc 0 ρ) ↦ by
      have hn1 : ‖fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ)‖ ≤ ‖f‖ :=
        f.norm_fourierCoeff_le n
      have hn2 : ‖Complex.exp ((θ : ℂ) * Complex.I) ^ n‖ = 1 := by
        rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
      have hn3 : ‖(t : ℂ) ^ n‖ ≤ ρ ^ n := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact pow_le_pow_left₀ ht.1 ht.2 n
      rw [norm_mul, norm_mul, hn2, mul_one]
      exact mul_le_mul hn1 hn3 (norm_nonneg _) (norm_nonneg f)
  have hunif_eq : TendstoUniformlyOn
      (fun s : Finset ℕ ↦ fun t : ℝ ↦ ∑ n ∈ s,
        fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ n * (t : ℂ) ^ n)
      (radialSlice f θ) atTop (Set.Icc 0 ρ) := by
    refine hunif.congr_right fun t ht ↦ ?_
    have hz_mem : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul_exp_ofReal_mul_I, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hρ1
    dsimp only
    rw [radialSlice_def]
    refine Eq.trans ?_ (f.hasSum_diskFunction hz_mem).tsum_eq
    congr 1; funext n
    rw [mul_pow]; ring
  rw [Metric.tendstoUniformlyOn_iff] at hunif_eq ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hunif_eq ε hε)
  refine Filter.eventually_atTop.mpr ⟨s₀.sup id + 1, fun N hN t ht ↦ ?_⟩
  refine hs₀ (Finset.range N) (fun k hk ↦ ?_) t ht
  have hle : k ≤ s₀.sup id := Finset.le_sup (f := id) hk
  rw [Finset.mem_range]
  omega

private lemma radialSlice_partialSum_integral_norm_sq_le (f : TauCeti.HardySpace) (θ : ℝ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∫ t in (0 : ℝ)..ρ,
      ‖∑ n ∈ Finset.range N,
        fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ n * (t : ℂ) ^ n‖ ^ 2 ≤
      Real.pi * ‖f‖ ^ 2 := by
  let c : ℕ → ℂ := fun n ↦
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ)
  let a : ℕ → ℂ := fun n ↦ c n * Complex.exp ((θ : ℂ) * Complex.I) ^ n
  have ha_norm : ∀ n : ℕ, ‖a n‖ = ‖c n‖ := fun n ↦ by
    dsimp only [a]
    rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  have hnorm_sq : ∀ t : ℝ,
      ‖∑ n ∈ Finset.range N, a n * (t : ℂ) ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (a n * star (a k)).re * t ^ (n + k) := by
    intro t
    have hnsq : (‖∑ n ∈ Finset.range N, a n * (t : ℂ) ^ n‖ ^ 2 : ℝ) =
        ((∑ n ∈ Finset.range N, a n * (t : ℂ) ^ n) *
          star (∑ k ∈ Finset.range N, a k * (t : ℂ) ^ k)).re := by
      have hmc := Complex.mul_conj' (∑ n ∈ Finset.range N, a n * (t : ℂ) ^ n)
      have hre : ((∑ n ∈ Finset.range N, a n * (t : ℂ) ^ n) *
          starRingEnd ℂ (∑ k ∈ Finset.range N, a k * (t : ℂ) ^ k)).re =
          ‖∑ n ∈ Finset.range N, a n * (t : ℂ) ^ n‖ ^ 2 := by
        rw [hmc, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact hre.symm
    rw [hnsq]
    have hconj : star (∑ k ∈ Finset.range N, a k * (t : ℂ) ^ k) =
        ∑ k ∈ Finset.range N, star (a k) * (t : ℂ) ^ k := by
      change starRingEnd ℂ (∑ k ∈ Finset.range N, a k * (t : ℂ) ^ k) =
        ∑ k ∈ Finset.range N, starRingEnd ℂ (a k) * (t : ℂ) ^ k
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, Complex.conj_ofReal]
    rw [hconj, Finset.sum_mul]
    change Complex.reAddGroupHom
      (∑ i ∈ Finset.range N, a i * (t : ℂ) ^ i *
        ∑ k ∈ Finset.range N, star (a k) * (t : ℂ) ^ k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    change Complex.reAddGroupHom
      (∑ k ∈ Finset.range N, (a n * (t : ℂ) ^ n) * (star (a k) * (t : ℂ) ^ k)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : (a n * (t : ℂ) ^ n) * (star (a k) * (t : ℂ) ^ k) =
        (a n * star (a k)) * ((t ^ (n + k) : ℝ) : ℂ) := by
      push_cast; rw [pow_add]; ring
    change ((a n * (t : ℂ) ^ n) * (star (a k) * (t : ℂ) ^ k)).re = _
    rw [hterm, Complex.re_mul_ofReal]
  have hint_expand :
      ∫ t in (0 : ℝ)..ρ, ‖∑ n ∈ Finset.range N, a n * (t : ℂ) ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (a n * star (a k)).re * (ρ ^ (n + k + 1) / ((n + k + 1 : ℕ) : ℝ)) := by
    simp_rw [hnorm_sq]
    rw [integral_finset_sum_Ioc_aux (Finset.range N)
      (fun n t ↦ ∑ k ∈ Finset.range N, (a n * star (a k)).re * t ^ (n + k))
      fun n _ ↦ continuous_finset_sum_aux (Finset.range N)
        (fun k t ↦ (a n * star (a k)).re * t ^ (n + k))
        fun k _ ↦ continuous_const.mul (continuous_pow (n + k))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finset_sum_Ioc_aux (Finset.range N)
      (fun k t ↦ (a n * star (a k)).re * t ^ (n + k))
      fun k _ ↦ continuous_const.mul (continuous_pow (n + k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero]
    push_cast
    rfl
  calc ∫ t in (0 : ℝ)..ρ, ‖∑ n ∈ Finset.range N, a n * (t : ℂ) ^ n‖ ^ 2
      = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (a n * star (a k)).re * (ρ ^ (n + k + 1) / ((n + k + 1 : ℕ) : ℝ)) := hint_expand
    _ ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ‖c n‖ * ‖c k‖ / ((n + k + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        have hre : (a n * star (a k)).re ≤ ‖c n‖ * ‖c k‖ := by
          calc (a n * star (a k)).re ≤ ‖a n * star (a k)‖ := Complex.re_le_norm _
            _ = ‖a n‖ * ‖a k‖ := by rw [norm_mul, norm_star]
            _ = ‖c n‖ * ‖c k‖ := by rw [ha_norm n, ha_norm k]
        have hpow : ρ ^ (n + k + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
        have hfrac : ρ ^ (n + k + 1) / ((n + k + 1 : ℕ) : ℝ) ≤
            1 / ((n + k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hpow (by positivity)
        calc (a n * star (a k)).re * (ρ ^ (n + k + 1) / ((n + k + 1 : ℕ) : ℝ))
            ≤ (‖c n‖ * ‖c k‖) * (1 / ((n + k + 1 : ℕ) : ℝ)) :=
              mul_le_mul hre hfrac (by positivity) (by positivity)
          _ = ‖c n‖ * ‖c k‖ / ((n + k + 1 : ℕ) : ℝ) := by ring
    _ ≤ Real.pi * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 :=
        hilbert_inequality_finset N (fun n ↦ ‖c n‖)
    _ ≤ Real.pi * ∑' n : ℕ, ‖c n‖ ^ 2 := by
        obtain ⟨hsumm, _⟩ := hardySpace_summable_and_norm_sq f
        exact mul_le_mul_of_nonneg_left
          (hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _) Real.pi_pos.le
    _ = Real.pi * ‖f‖ ^ 2 := by
        rw [(hardySpace_summable_and_norm_sq f).2]

private lemma radialSlice_integral_Ioc_le (f : TauCeti.HardySpace) (θ : ℝ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ t in (0 : ℝ)..ρ, ‖radialSlice f θ t‖ ^ 2 ≤ Real.pi * ‖f‖ ^ 2 := by
  let S : ℕ → ℝ → ℂ := fun N t ↦ ∑ n ∈ Finset.range N,
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) *
      Complex.exp ((θ : ℂ) * Complex.I) ^ n * (t : ℂ) ^ n
  have hcont : ContinuousOn (radialSlice f θ) (Set.Icc 0 ρ) := by
    refine f.analyticOnNhd_diskFunction.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul_exp_ofReal_mul_I, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hρ1
  have hunif_sq : TendstoUniformlyOn (fun N t ↦ ‖S N t‖ ^ 2)
      (fun t ↦ ‖radialSlice f θ t‖ ^ 2) atTop (Set.Icc 0 ρ) := by
    have hunif := radialSlice_partialSum_tendstoUniformlyOn f θ hρ0 hρ1
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    let K : ℝ := max B 0 + 1
    have hK : 0 < K := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    have hδ : 0 < min 1 (ε / (2 * K)) := lt_min zero_lt_one (div_pos hε (by positivity))
    filter_upwards [hunif (min 1 (ε / (2 * K))) hδ] with N hN t ht
    have hdist : dist (radialSlice f θ t) (S N t) < min 1 (ε / (2 * K)) := hN t ht
    rw [Real.dist_eq, sq_sub_sq, abs_mul]
    have hsub : |‖radialSlice f θ t‖ - ‖S N t‖| ≤ dist (radialSlice f θ t) (S N t) := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
    have hgt : ‖radialSlice f θ t‖ ≤ max B 0 := (hB t ht).trans (le_max_left _ _)
    have hsn : ‖S N t‖ ≤ max B 0 + 1 := by
      have h1 : ‖S N t‖ - ‖radialSlice f θ t‖ ≤ dist (radialSlice f θ t) (S N t) := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
      linarith [lt_of_lt_of_le hdist (min_le_left _ _)]
    have hadd : |‖radialSlice f θ t‖ + ‖S N t‖| ≤ 2 * K := by
      rw [abs_of_nonneg (by positivity)]
      dsimp only [K]; linarith
    have hmul : |‖radialSlice f θ t‖ + ‖S N t‖| * |‖radialSlice f θ t‖ - ‖S N t‖| <
        (2 * K) * (ε / (2 * K)) := by
      have hsub_lt : |‖radialSlice f θ t‖ - ‖S N t‖| < ε / (2 * K) :=
        hsub.trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
      calc |‖radialSlice f θ t‖ + ‖S N t‖| * |‖radialSlice f θ t‖ - ‖S N t‖|
          ≤ (2 * K) * |‖radialSlice f θ t‖ - ‖S N t‖| :=
            mul_le_mul_of_nonneg_right hadd (abs_nonneg _)
        _ < (2 * K) * (ε / (2 * K)) :=
            mul_lt_mul_of_pos_left hsub_lt (by positivity)
    calc |‖radialSlice f θ t‖ + ‖S N t‖| * |‖radialSlice f θ t‖ - ‖S N t‖|
        < (2 * K) * (ε / (2 * K)) := hmul
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..ρ, ‖S N t‖ ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..ρ, ‖radialSlice f θ t‖ ^ 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hunif_sq
    filter_upwards [hunif_sq (ε / (2 * ρ)) (div_pos hε (by positivity))] with N hN
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖S N t‖ ^ 2) volume 0 ρ :=
      ((continuous_finset_sum_aux (Finset.range N) _ fun n _ ↦
        continuous_const.mul (Complex.continuous_ofReal.pow n)).norm.pow 2).intervalIntegrable 0 ρ
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ‖radialSlice f θ t‖ ^ 2) volume 0 ρ :=
      (hcont.norm.pow 2).intervalIntegrable_of_Icc hρ0.le
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
    have hbound : ‖∫ t in (0 : ℝ)..ρ, (‖S N t‖ ^ 2 - ‖radialSlice f θ t‖ ^ 2)‖ ≤
        (ε / (2 * ρ)) * |ρ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Set.uIoc_of_le hρ0.le] at ht
      have hlt := hN t ⟨ht.1.le, ht.2⟩
      rw [dist_comm, Real.dist_eq] at hlt
      exact hlt.le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hρ0] at hbound
    calc |∫ t in (0 : ℝ)..ρ, (‖S N t‖ ^ 2 - ‖radialSlice f θ t‖ ^ 2)|
        ≤ (ε / (2 * ρ)) * ρ := hbound
      _ = ε / 2 := by field_simp [hρ0.ne']
      _ < ε := half_lt_self hε
  refine le_of_tendsto hint_lim ?_
  exact Eventually.of_forall fun N ↦ radialSlice_partialSum_integral_norm_sq_le f θ hρ0 hρ1 N

private lemma radialSlice_lintegral_le (f : TauCeti.HardySpace) (θ : ℝ) :
    (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖radialSlice f θ t‖ₑ ^ 2) ≤
      ENNReal.ofReal (Real.pi * ‖f‖ ^ 2) := by
  let ρ : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hρ0 : ∀ m : ℕ, 0 < ρ m := fun m ↦ by
    have hden : (0 : ℝ) < (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hlt1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hden]; linarith
    dsimp [ρ]; linarith
  have hρ1 : ∀ m : ℕ, ρ m < 1 := fun m ↦ by
    have hden : (0 : ℝ) < (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := div_pos zero_lt_one hden
    dsimp [ρ]
    linarith
  have hρ_mono : Monotone ρ := fun m n hmn ↦ by
    dsimp only [ρ]
    have hle : ((m : ℝ) + 2) ≤ ((n : ℝ) + 2) := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (m : ℝ) + 2) hle]
  let g : ℕ → ℝ → ℝ≥0∞ := fun m ↦
    (Set.Ioo (0 : ℝ) (ρ m)).indicator (fun t ↦ ‖radialSlice f θ t‖ₑ ^ 2)
  have h_aem : AEMeasurable (fun t : ℝ ↦ ‖radialSlice f θ t‖ₑ ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((continuousOn_radialSlice f θ).aestronglyMeasurable measurableSet_Ioo).eNorm.pow_const 2
  have hg_aem : ∀ m : ℕ, AEMeasurable (g m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun m ↦
    h_aem.indicator measurableSet_Ioo
  have hg_mono : Monotone g := fun m n hmn t ↦
    Set.indicator_le_indicator_of_subset (Set.Ioo_subset_Ioo_right (hρ_mono hmn))
      (fun _ ↦ zero_le) t
  have hsup_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (⨆ m : ℕ, g m t) = ‖radialSlice f θ t‖ₑ ^ 2 := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - t))
    have ht_lt : t < ρ m := by
      dsimp only [ρ]
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hm2 : 1 / (1 - t) < (m : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ h1t] at hm2
      have hdiv : 1 / ((m : ℝ) + 2) < 1 - t := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    refine le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ _ t) ?_
    have hmem_m : t ∈ Set.Ioo (0 : ℝ) (ρ m) := ⟨ht.1, ht_lt⟩
    calc ‖radialSlice f θ t‖ₑ ^ 2
        = (Set.Ioo (0 : ℝ) (ρ m)).indicator (fun s ↦ ‖radialSlice f θ s‖ₑ ^ 2) t :=
          (Set.indicator_of_mem hmem_m (fun s ↦ ‖radialSlice f θ s‖ₑ ^ 2)).symm
      _ ≤ ⨆ k : ℕ, g k t := le_iSup (fun k ↦ g k t) m
  have hae_sup : (fun t : ℝ ↦ ‖radialSlice f θ t‖ₑ ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ ⨆ m : ℕ, g m t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hsup_eq t ht).symm
  rw [lintegral_congr_ae hae_sup,
    lintegral_iSup' hg_aem (Eventually.of_forall fun t m n hmn ↦ hg_mono hmn t)]
  refine iSup_le fun m ↦ ?_
  have hset_eq : (∫⁻ t in Set.Ioo (0 : ℝ) 1, g m t) =
      ∫⁻ t in Set.Ioo (0 : ℝ) (ρ m), ‖radialSlice f θ t‖ₑ ^ 2 := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases htm : t ∈ Set.Ioo (0 : ℝ) (ρ m)
    · have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨htm.1, htm.2.trans (hρ1 m)⟩
      simp [g, htm, ht1]
    · simp [g, htm]
  rw [hset_eq]
  have hcont_m : ContinuousOn (fun t : ℝ ↦ ‖radialSlice f θ t‖ ^ 2) (Set.Icc 0 (ρ m)) := by
    refine ContinuousOn.pow ?_ 2
    exact Continuous.comp_continuousOn continuous_norm
      (f.analyticOnNhd_diskFunction.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_mul_exp_ofReal_mul_I, abs_of_nonneg ht.1]
          exact ht.2.trans_lt (hρ1 m))
  have hint_m : IntegrableOn (fun t : ℝ ↦ ‖radialSlice f θ t‖ ^ 2) (Set.Ioo 0 (ρ m)) volume :=
    (hcont_m.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hofReal : (∫⁻ t in Set.Ioo (0 : ℝ) (ρ m), ‖radialSlice f θ t‖ₑ ^ 2) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..(ρ m), ‖radialSlice f θ t‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le (hρ0 m).le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint_m (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hofReal]
  exact ENNReal.ofReal_le_ofReal (radialSlice_integral_Ioc_le f θ (hρ0 m) (hρ1 m))

/-- **Lemma 3.1**:
For every $f \in H^2(\mathbb{D})$ and every $\theta \in \mathbb{R}$, the radial function
$t \mapsto f(t e^{i\theta})$ belongs to $L^2(0, 1)$. -/
theorem radial_memLp (f : TauCeti.HardySpace) (θ : ℝ) :
    MemLp (radialSlice f θ) 2 unitIntervalMeasure := by
  have hmeas : AEStronglyMeasurable (radialSlice f θ) unitIntervalMeasure :=
    (continuousOn_radialSlice f θ).aestronglyMeasurable measurableSet_Ioo
  have hnorm_mem : MemLp (fun t : ℝ ↦ ‖radialSlice f θ t‖) 2 unitIntervalMeasure := by
    refine (memLp_two_iff_integrable_sq hmeas.norm).mpr ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_def, unitIntervalMeasure_def]
    have h_eq : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖‖radialSlice f θ t‖ ^ 2‖ₑ) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖radialSlice f θ t‖ₑ ^ 2 := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h_eq]
    exact (radialSlice_lintegral_le f θ).trans_lt ENNReal.ofReal_lt_top
  exact (memLp_norm_iff hmeas).mp hnorm_mem

/-- **Lemma 3.1**:
For every $f \in H^2(\mathbb{D})$ and every $\theta \in \mathbb{R}$ (in particular
$\theta \in [0, 2\pi]$),
$$
  \int_0^1 |f(t e^{i\theta})|^2 \, dt \le \pi \|f\|_{H^2}^2.
$$ -/
theorem radial_integral_norm_sq_le (f : TauCeti.HardySpace) (θ : ℝ) :
    ∫ t : ℝ, ‖radialSlice f θ t‖ ^ 2 ∂unitIntervalMeasure ≤ Real.pi * ‖f‖ ^ 2 := by
  have hint : Integrable (fun t : ℝ ↦ ‖radialSlice f θ t‖ ^ 2) unitIntervalMeasure := by
    simpa [Real.rpow_two] using (radial_memLp f θ).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top
  have hofReal_eq : ENNReal.ofReal (∫ t : ℝ, ‖radialSlice f θ t‖ ^ 2 ∂unitIntervalMeasure) =
      ∫⁻ t : ℝ, ‖radialSlice f θ t‖ₑ ^ 2 ∂unitIntervalMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun t ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hofReal_eq, unitIntervalMeasure_def]
  exact radialSlice_lintegral_le f θ

/-! ### 2. Converse to Clarkson–Erdős Without Müntz Summability -/

private lemma continuousOn_memLp_dilation {f : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Ico (0 : ℝ) 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    MemLp (fun t : ℝ ↦ f (ρ * t)) 2 unitIntervalMeasure := by
  have hc : ContinuousOn (fun t : ℝ ↦ f (ρ * t)) (Set.Icc (0 : ℝ) 1) := by
    refine hf_cont.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦ ?_
    exact ⟨mul_nonneg hρ0.le ht.1, by nlinarith [ht.2]⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.aestronglyMeasurable measurableSet_Icc).mono_measure
    (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)) (max B 0) ?_
  rw [unitIntervalMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (hB t (Set.Ioo_subset_Icc_self ht)).trans (le_max_left B 0)

private lemma dilation_integral_norm_sq_le {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ t : ℝ, ‖f (ρ * t)‖ ^ 2 ∂unitIntervalMeasure ≤
      ρ⁻¹ * ∫ t : ℝ, ‖f t‖ ^ 2 ∂unitIntervalMeasure := by
  have hint_f : Integrable (fun u : ℝ ↦ ‖f u‖ ^ 2) unitIntervalMeasure := by
    simpa [Real.rpow_two] using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have h_lhs : (∫ t : ℝ, ‖f (ρ * t)‖ ^ 2 ∂unitIntervalMeasure) =
      ∫ t in (0 : ℝ)..1, ‖f (ρ * t)‖ ^ 2 := by
    rw [unitIntervalMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
  have h_rhs : (∫ t : ℝ, ‖f t‖ ^ 2 ∂unitIntervalMeasure) =
      ∫ t in Set.Ioo (0 : ℝ) 1, ‖f t‖ ^ 2 := rfl
  have h_irho : (∫ t in (0 : ℝ)..ρ, ‖f t‖ ^ 2) =
      ∫ t in Set.Ioo (0 : ℝ) ρ, ‖f t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hρ0.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [h_lhs, h_rhs]
  have hsm := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ ‖f u‖ ^ 2) hρ0.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsm
  rw [hsm, h_irho]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hρ0.le)
  exact setIntegral_mono_set hint_f (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans hρ1⟩)

private lemma exists_dilation_l2_close {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure)
    (hf_cont : ContinuousOn f (Set.Ico (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∃ hρ : MemLp (fun t : ℝ ↦ f (ρ * t)) 2 unitIntervalMeasure,
        ‖hρ.toLp (fun t : ℝ ↦ f (ρ * t)) - hf.toLp f‖ < ε := by
  let ρ : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hρ0 : ∀ m : ℕ, 0 < ρ m := fun m ↦ by
    have hden : (0 : ℝ) < (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hlt1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hden]; linarith
    dsimp [ρ]; linarith
  have hρ1 : ∀ m : ℕ, ρ m < 1 := fun m ↦ by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hden : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := div_pos zero_lt_one hden
    dsimp [ρ]
    linarith
  have hρ_lim : Tendsto ρ atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ρ] using tendsto_const_nhds.sub h0
  let I₀ : ℝ := ∫ t : ℝ, ‖f t‖ ^ 2 ∂unitIntervalMeasure
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_f : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) unitIntervalMeasure := by
    simpa [Real.rpow_two] using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hmem_m : ∀ m : ℕ, MemLp (fun t : ℝ ↦ f (ρ m * t)) 2 unitIntervalMeasure :=
    fun m ↦ continuousOn_memLp_dilation hf_cont (hρ0 m) (hρ1 m)
  have hint_m : ∀ m : ℕ, Integrable (fun t : ℝ ↦ ‖f (ρ m * t)‖ ^ 2) unitIntervalMeasure :=
    fun m ↦ by
      simpa [Real.rpow_two] using (hmem_m m).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  by_cases hI₀_zero : I₀ = 0
  · refine ⟨(1 / 2 : ℝ), by norm_num, by norm_num,
      continuousOn_memLp_dilation hf_cont (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1), ?_⟩
    set hhalf := continuousOn_memLp_dilation hf_cont (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hnorm_f : ‖hf.toLp f‖ = 0 := by
      have hsq : ‖hf.toLp f‖ ^ 2 = 0 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have heq : ∫ t : ℝ, ‖hf.toLp f t‖ ^ 2 ∂unitIntervalMeasure = I₀ := by
          refine integral_congr_ae ?_
          filter_upwards [hf.coeFn_toLp] with t ht
          rw [ht]
        rw [heq, hI₀_zero]
      exact sq_eq_zero_iff.mp hsq
    have hnorm_half : ‖hhalf.toLp (fun t : ℝ ↦ f ((1 / 2 : ℝ) * t))‖ = 0 := by
      have hsq : ‖hhalf.toLp (fun t : ℝ ↦ f ((1 / 2 : ℝ) * t))‖ ^ 2 = 0 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have heq : ∫ t : ℝ, ‖hhalf.toLp (fun s : ℝ ↦ f ((1 / 2 : ℝ) * s)) t‖ ^ 2
            ∂unitIntervalMeasure = ∫ t : ℝ, ‖f ((1 / 2 : ℝ) * t)‖ ^ 2 ∂unitIntervalMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hhalf.coeFn_toLp] with t ht
          rw [ht]
        rw [heq]
        have hub := dilation_integral_norm_sq_le hf (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        have hnn : 0 ≤ ∫ t : ℝ, ‖f ((1 / 2 : ℝ) * t)‖ ^ 2 ∂unitIntervalMeasure :=
          integral_nonneg fun _ ↦ sq_nonneg _
        change ∫ t : ℝ, ‖f ((1 / 2 : ℝ) * t)‖ ^ 2 ∂unitIntervalMeasure ≤ (1 / 2 : ℝ)⁻¹ * I₀ at hub
        rw [hI₀_zero, mul_zero] at hub
        linarith
      exact sq_eq_zero_iff.mp hsq
    calc ‖hhalf.toLp (fun t : ℝ ↦ f ((1 / 2 : ℝ) * t)) - hf.toLp f‖
        ≤ ‖hhalf.toLp (fun t : ℝ ↦ f ((1 / 2 : ℝ) * t))‖ + ‖hf.toLp f‖ := norm_sub_le _ _
      _ = 0 := by rw [hnorm_half, hnorm_f, add_zero]
      _ < ε := hε
  have hI₀_pos : 0 < I₀ := lt_of_le_of_ne hI₀_nn (Ne.symm hI₀_zero)
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun m : ℕ ↦ f (ρ m * t)) atTop (𝓝 (f t)) := by
    intro t ht
    have hcont_at : ContinuousAt f t :=
      hf_cont.continuousAt (Ico_mem_nhds ht.1 ht.2)
    have hmul_lim : Tendsto (fun m : ℕ ↦ ρ m * t) atTop (𝓝 t) := by
      simpa using hρ_lim.mul_const t
    exact hcont_at.tendsto.comp hmul_lim
  have hupper : ∀ m : ℕ, ∫ t : ℝ, ‖f (ρ m * t)‖ ^ 2 ∂unitIntervalMeasure ≤ (ρ m)⁻¹ * I₀ :=
    fun m ↦ dilation_integral_norm_sq_le hf (hρ0 m) (hρ1 m)
  let G : ℕ → ℝ → ℝ≥0∞ := fun m t ↦
    ENNReal.ofReal (2 * (‖f (ρ m * t)‖ ^ 2 + ‖f t‖ ^ 2) - ‖f (ρ m * t) - f t‖ ^ 2)
  have hG_nonneg : ∀ m : ℕ, ∀ t : ℝ,
      0 ≤ 2 * (‖f (ρ m * t)‖ ^ 2 + ‖f t‖ ^ 2) - ‖f (ρ m * t) - f t‖ ^ 2 := by
    intro m t
    have htri := norm_sub_le (f (ρ m * t)) (f t)
    nlinarith [sq_nonneg (‖f (ρ m * t)‖ - ‖f t‖), norm_nonneg (f (ρ m * t) - f t),
      norm_nonneg (f (ρ m * t)), norm_nonneg (f t)]
  have hG_meas : ∀ m : ℕ, AEMeasurable (G m) unitIntervalMeasure := fun m ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hint_m m).1.add hint_f.1).const_mul 2 |>.sub
        (((hmem_m m).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2)).aemeasurable
  have hG_lim : ∀ᵐ t ∂unitIntervalMeasure,
      Tendsto (fun m : ℕ ↦ G m t) atTop (𝓝 (ENNReal.ofReal (4 * ‖f t‖ ^ 2))) := by
    rw [unitIntervalMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := (hpt t ht).norm.pow 2
    have h2 := ((hpt t ht).sub (tendsto_const_nhds (x := f t))).norm.pow 2
    have h3 : Tendsto
        (fun m : ℕ ↦ 2 * (‖f (ρ m * t)‖ ^ 2 + ‖f t‖ ^ 2) - ‖f (ρ m * t) - f t‖ ^ 2)
        atTop (𝓝 (4 * ‖f t‖ ^ 2)) := by
      have hsub_zero : Tendsto (fun m : ℕ ↦ ‖f (ρ m * t) - f t‖ ^ 2) atTop (𝓝 0) := by
        simpa using h2
      have hcomb := ((h1.add (tendsto_const_nhds (x := ‖f t‖ ^ 2))).const_mul 2).sub hsub_zero
      have heq : 2 * (‖f t‖ ^ 2 + ‖f t‖ ^ 2) - 0 = 4 * ‖f t‖ ^ 2 := by ring
      simpa [heq] using hcomb
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h3
  have hfatou : ∫⁻ t : ℝ, Filter.liminf (fun m : ℕ ↦ G m t) atTop ∂unitIntervalMeasure ≤
      Filter.liminf (fun m : ℕ ↦ ∫⁻ t : ℝ, G m t ∂unitIntervalMeasure) atTop :=
    lintegral_liminf_le' hG_meas
  have hliminf_eq : ∫⁻ t : ℝ, Filter.liminf (fun m : ℕ ↦ G m t) atTop ∂unitIntervalMeasure =
      ENNReal.ofReal (4 * I₀) := by
    have hae : (fun t : ℝ ↦ Filter.liminf (fun m : ℕ ↦ G m t) atTop) =ᵐ[unitIntervalMeasure]
        fun t : ℝ ↦ ENNReal.ofReal (4 * ‖f t‖ ^ 2) :=
      hG_lim.mono fun _ ht ↦ ht.liminf_eq
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (hint_f.const_mul 4)
        (Eventually.of_forall fun _ ↦ by positivity),
      integral_const_mul]
  have hG_int_eq : ∀ m : ℕ, (∫⁻ t : ℝ, G m t ∂unitIntervalMeasure) =
      ENNReal.ofReal (2 * (∫ t : ℝ, ‖f (ρ m * t)‖ ^ 2 ∂unitIntervalMeasure + I₀) -
        ∫ t : ℝ, ‖f (ρ m * t) - f t‖ ^ 2 ∂unitIntervalMeasure) := by
    intro m
    have hint_diff : Integrable (fun t : ℝ ↦ ‖f (ρ m * t) - f t‖ ^ 2) unitIntervalMeasure := by
      simpa [Real.rpow_two] using ((hmem_m m).sub hf).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top
    have hint_sub : Integrable
        (fun t : ℝ ↦ 2 * (‖f (ρ m * t)‖ ^ 2 + ‖f t‖ ^ 2) - ‖f (ρ m * t) - f t‖ ^ 2)
        unitIntervalMeasure :=
      ((hint_m m).add hint_f).const_mul 2 |>.sub hint_diff
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (Eventually.of_forall (hG_nonneg m))]
    congr 1
    rw [integral_sub
        (f := fun t ↦ 2 * (‖f (ρ m * t)‖ ^ 2 + ‖f t‖ ^ 2))
        (g := fun t ↦ ‖f (ρ m * t) - f t‖ ^ 2)
        (((hint_m m).add hint_f).const_mul 2) hint_diff,
      integral_const_mul,
      integral_add (f := fun t ↦ ‖f (ρ m * t)‖ ^ 2) (g := fun t ↦ ‖f t‖ ^ 2) (hint_m m) hint_f]
  have hlim_err : Tendsto (fun m : ℕ ↦ 2 * ((ρ m)⁻¹ - 1) * I₀) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ (ρ m)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      hρ_lim.inv₀ one_ne_zero
    have hsub1 : Tendsto (fun m : ℕ ↦ (ρ m)⁻¹ - 1) atTop (𝓝 0) := by
      simpa using hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (hsub1.const_mul 2).mul_const I₀
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlim_err.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 2)))
  have hliminf_le_sup : ENNReal.ofReal (4 * I₀) ≤
      Filter.liminf (fun m : ℕ ↦ ∫⁻ t : ℝ, G m t ∂unitIntervalMeasure) atTop :=
    hliminf_eq ▸ hfatou
  have hlt_bar : ENNReal.ofReal (4 * I₀ - ε ^ 2 / 2) <
      Filter.liminf (fun m : ℕ ↦ ∫⁻ t : ℝ, G m t ∂unitIntervalMeasure) atTop := by
    refine lt_of_lt_of_le ?_ hliminf_le_sup
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [sq_pos_of_pos hε]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Filter.eventually_lt_of_lt_liminf hlt_bar
      ⟨(0 : ℝ≥0∞), eventually_atTop.mpr ⟨0, fun _ _ ↦ by dsimp only; exact zero_le (α := ℝ≥0∞)⟩⟩)
  let m : ℕ := max M N₀
  have hm_M : 2 * ((ρ m)⁻¹ - 1) * I₀ < ε ^ 2 / 2 := hM m (le_max_left M N₀)
  have hm_N : ENNReal.ofReal (4 * I₀ - ε ^ 2 / 2) <
      ∫⁻ t : ℝ, G m t ∂unitIntervalMeasure := hN₀ m (le_max_right M N₀)
  have hX_pos : 0 < 2 * (∫ t : ℝ, ‖f (ρ m * t)‖ ^ 2 ∂unitIntervalMeasure + I₀) -
      ∫ t : ℝ, ‖f (ρ m * t) - f t‖ ^ 2 ∂unitIntervalMeasure := by
    by_contra hle
    push Not at hle
    have h0 : ENNReal.ofReal (2 * (∫ t : ℝ, ‖f (ρ m * t)‖ ^ 2 ∂unitIntervalMeasure + I₀) -
        ∫ t : ℝ, ‖f (ρ m * t) - f t‖ ^ 2 ∂unitIntervalMeasure) = 0 :=
      ENNReal.ofReal_of_nonpos hle
    rw [hG_int_eq m, h0] at hm_N
    exact not_lt_zero hm_N
  rw [hG_int_eq m, ENNReal.ofReal_lt_ofReal_iff hX_pos] at hm_N
  have hdiff_lt : ∫ t : ℝ, ‖f (ρ m * t) - f t‖ ^ 2 ∂unitIntervalMeasure < ε ^ 2 := by
    have hub := hupper m
    linarith
  refine ⟨ρ m, hρ0 m, hρ1 m, hmem_m m, ?_⟩
  have hnorm_sq : ‖(hmem_m m).toLp (fun t : ℝ ↦ f (ρ m * t)) - hf.toLp f‖ ^ 2 =
      ∫ t : ℝ, ‖f (ρ m * t) - f t‖ ^ 2 ∂unitIntervalMeasure := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(hmem_m m).coeFn_toLp, hf.coeFn_toLp,
      Lp.coeFn_sub ((hmem_m m).toLp (fun t : ℝ ↦ f (ρ m * t))) (hf.toLp f)] with t ht1 ht2 ht3
    rw [ht3, Pi.sub_apply, ht1, ht2]
  have hnorm_nonneg : 0 ≤ ‖(hmem_m m).toLp (fun t : ℝ ↦ f (ρ m * t)) - hf.toLp f‖ :=
    norm_nonneg _
  nlinarith [sq_pos_of_pos hε]

/-- **Lemma 3.2** (`\label{converse}`, Converse to Clarkson–Erdős, generalized to arbitrary `Λ`):
Let $\Lambda = \{\lambda_n\}_{n=0}^\infty$ be any sequence of natural numbers (dropping both the
strictly increasing hypothesis and $\sum_{n=0}^\infty 1/\lambda_n < \infty$). If $f \in L^2(0, 1)$
satisfies $f(t) = \sum_{n=0}^\infty c_n t^{\lambda_n}$ on $[0, 1)$ with the series converging
uniformly on compact subsets of $[0, 1)$, then $f$ belongs to the closed span $\overline{M_\Lambda}$
in $L^2(0, 1)$. -/
theorem mem_muntzClosedSpanSeq_of_tendstoLocallyUniformlyOn
    {Λ : ℕ → ℕ} {f : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure)
    {c : ℕ → ℂ}
    (hconv : TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ Λ n)
      f atTop (Set.Ico (0 : ℝ) 1)) :
    hf.toLp f ∈ muntzClosedSpanSeq Λ := by
  have hf_cont : ContinuousOn f (Set.Ico (0 : ℝ) 1) :=
    hconv.continuousOn ((Eventually.of_forall fun N ↦
      (continuous_finset_sum_aux _ _ fun n _ ↦
        continuous_const.mul (Complex.continuous_ofReal.pow (Λ n))).continuousOn).frequently)
  change hf.toLp f ∈ (Submodule.span ℂ (muntzMonomialLp '' Set.range Λ)).topologicalClosure
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨ρ, hρ0, hρ1, hρ_lp, hρ_dist⟩ := exists_dilation_l2_close hf hf_cont (half_pos hε)
  have hunif_sub : TendstoUniformlyOn
      (fun N : ℕ ↦ fun u : ℝ ↦ ∑ n ∈ Finset.range N, c n * (u : ℂ) ^ Λ n)
      f atTop (Set.Icc 0 ρ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hconv
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hcov_data : ∀ x : Set.Icc (0 : ℝ) ρ,
        ∃ (U : Set ℝ) (s : Set ℝ),
          IsOpen U ∧ x.1 ∈ U ∧ U ∩ Set.Ico (0 : ℝ) 1 ⊆ s ∧
          ∀ᶠ N in atTop, ∀ y ∈ s,
            dist (f y) (∑ n ∈ Finset.range N, c n * (y : ℂ) ^ Λ n) < δ := by
      rintro ⟨x, hx0, hxρ⟩
      obtain ⟨s, hs_nhds, hs_ev⟩ := hconv δ hδ x ⟨hx0, hxρ.trans_lt hρ1⟩
      obtain ⟨U, hU_open, hxU, hUs⟩ := mem_nhdsWithin.mp hs_nhds
      exact ⟨U, s, hU_open, hxU, hUs, hs_ev⟩
    choose U s hU_open hxU hUs hs_ev using hcov_data
    obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover U hU_open fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
    filter_upwards [fin.eventually_all.mpr fun i _ ↦ hs_ev i] with N hN y hy
    obtain ⟨i, hi_mem, hyU⟩ := Set.mem_iUnion₂.mp (hfin hy)
    exact hN i hi_mem y (hUs i ⟨hyU, hy.1, hy.2.trans_lt hρ1⟩)
  have hunif_Icc : TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, (c n * (ρ : ℂ) ^ Λ n) * (t : ℂ) ^ Λ n)
      (fun t : ℝ ↦ f (ρ * t)) atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_sub ⊢
    intro δ hδ
    filter_upwards [hunif_sub δ hδ] with N hN t ht
    have hρt : ρ * t ∈ Set.Icc (0 : ℝ) ρ :=
      ⟨mul_nonneg hρ0.le ht.1, by nlinarith [ht.2]⟩
    have hsum_eq :
        (∑ n ∈ Finset.range N, c n * ((ρ * t : ℝ) : ℂ) ^ Λ n) =
        (∑ n ∈ Finset.range N, (c n * (ρ : ℂ) ^ Λ n) * (t : ℂ) ^ Λ n) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      push_cast; rw [mul_pow]; ring
    rw [← hsum_eq]
    exact hN (ρ * t) hρt
  rw [Metric.tendstoUniformlyOn_iff] at hunif_Icc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_Icc (ε / 2) (half_pos hε))
  let Pseq : ℕ → UnitIntervalL2 := fun M ↦
    ∑ n ∈ Finset.range M, (c n * (ρ : ℂ) ^ Λ n) • muntzMonomialLp (Λ n)
  let P : UnitIntervalL2 := Pseq N
  have hP_mem : P ∈ Submodule.span ℂ (muntzMonomialLp '' Set.range Λ) := by
    refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨Λ n, ⟨n, rfl⟩, rfl⟩
  have hP_ae : ∀ M : ℕ, (Pseq M : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
      fun t : ℝ ↦ ∑ n ∈ Finset.range M, (c n * (ρ : ℂ) ^ Λ n) * (t : ℂ) ^ Λ n := by
    intro M
    induction M with
    | zero =>
      simp only [Pseq, Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | succ m ih =>
      simp only [Pseq, Finset.sum_range_succ] at ih ⊢
      filter_upwards [ih,
        Lp.coeFn_add (Pseq m) ((c m * (ρ : ℂ) ^ Λ m) • muntzMonomialLp (Λ m)),
        Lp.coeFn_smul (c m * (ρ : ℂ) ^ Λ m) (muntzMonomialLp (Λ m)),
        coeFn_muntzMonomialLp (Λ m)] with t ht1 ht2 ht3 ht4
      rw [ht2, Pi.add_apply, ht1, ht3, Pi.smul_apply, smul_eq_mul, ht4, muntzMonomial_apply]
  have hP_dist : ‖hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P‖ ≤ ε / 2 := by
    have h_ae_le : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖(hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P) t‖ ≤ ε / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        hρ_lp.coeFn_toLp, hP_ae N,
        Lp.coeFn_sub (hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t))) P] with t ht ht1 ht2 ht3
      rw [ht3, Pi.sub_apply, ht1, ht2]
      have hlt := hN N le_rfl t (Set.Ioo_subset_Icc_self ht)
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have hnorm_sq : ‖hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hint1 : Integrable
          (fun t : ℝ ↦ ‖(hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P) t‖ ^ 2)
          unitIntervalMeasure := by
        simpa [Real.rpow_two] using
          (Lp.memLp (hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P)).integrable_norm_rpow
            two_ne_zero ENNReal.ofNat_ne_top
      have hint2 : Integrable (fun _ : ℝ ↦ (ε / 2) ^ 2) unitIntervalMeasure :=
        integrable_const _
      calc ∫ t : ℝ, ‖(hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P) t‖ ^ 2 ∂unitIntervalMeasure
          ≤ ∫ _ : ℝ, (ε / 2) ^ 2 ∂unitIntervalMeasure :=
            integral_mono_ae hint1 hint2 (h_ae_le.mono fun t ht ↦
              pow_le_pow_left₀ (norm_nonneg _) ht 2)
        _ = (ε / 2) ^ 2 := by
            simp [integral_const, unitIntervalMeasure_def]
    have hnn : 0 ≤ ‖hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P‖ := norm_nonneg _
    nlinarith [half_pos hε]
  refine ⟨P, hP_mem, ?_⟩
  rw [dist_eq_norm]
  calc ‖hf.toLp f - P‖
      = ‖(hf.toLp f - hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t))) +
          (hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P)‖ := by congr 1; abel
    _ ≤ ‖hf.toLp f - hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t))‖ +
          ‖hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P‖ := norm_add_le _ _
    _ = ‖hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - hf.toLp f‖ +
          ‖hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - P‖ := by rw [norm_sub_rev]
    _ ≤ ‖hρ_lp.toLp (fun t : ℝ ↦ f (ρ * t)) - hf.toLp f‖ + ε / 2 :=
          add_le_add_right hP_dist _
    _ < ε / 2 + ε / 2 := add_lt_add_left hρ_dist _
    _ = ε := add_halves ε

end Papers.arxiv_2606_01105

end

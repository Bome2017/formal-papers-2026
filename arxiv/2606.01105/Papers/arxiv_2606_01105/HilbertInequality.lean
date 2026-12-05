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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Hilbert's Double-Series Inequality

This module proves the classical Hilbert double-series inequality (Hardy–Littlewood–Pólya,
*Inequalities*, 2nd ed., Theorem 323): for every square-summable sequence $\{c_n\}_{n=0}^\infty$,
$$
  \sum_{n=0}^\infty \sum_{k=0}^\infty \frac{\|c_n\|\,\|c_k\|}{n + k + 1}
  \le \pi \sum_{n=0}^\infty \|c_n\|^2.
$$
The proof uses Schur's test with weights $w_n = (n + 1/2)^{-1/2}$ and the elementary
integral bound
$$
  \sum_{k=0}^{N-1} \frac{1}{(n + k + 1)\sqrt{k + 1/2}}
  \le \int_0^{N - 1/2} \frac{dx}{(n + 1/2 + x)\sqrt{x}}
  < \frac{\pi}{\sqrt{n + 1/2}}.
$$

## Source correspondence

In `EliasZikkos2026HardyMuntzMay31.tex`:

* Section 3.1 (`\label{1}`, lines 281–289): `hilbert_inequality_tsum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2606_01105

/-! ### 1. Schur Weight Integral Bound -/

private noncomputable def schurIntegrand (a x : ℝ) : ℝ :=
  1 / ((a + x) * Real.sqrt x)

private noncomputable def schurAntideriv (a x : ℝ) : ℝ :=
  (2 / Real.sqrt a) * Real.arctan (Real.sqrt (x / a))

private lemma hasDerivAt_real_sqrt {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
  have h1 := (hasDerivAt_id u).rpow_const (p := (1 : ℝ) / 2) (Or.inl hu.ne')
  have hfun : (fun x : ℝ ↦ (id x) ^ ((1 : ℝ) / 2)) = Real.sqrt := by
    ext x; exact (Real.sqrt_eq_rpow x).symm
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  have hpow : u ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt u)⁻¹ := by
    have heq : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [heq, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  rw [id_eq, hpow]
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  field_simp [hsu]

private lemma hasDerivAt_schurAntideriv {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (schurAntideriv a) (schurIntegrand a x) x := by
  have hxa : 0 < x / a := div_pos hx ha
  have h1 : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const a⁻¹
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t / a))
      ((1 / (2 * Real.sqrt (x / a))) * (1 / a)) x := by
    change HasDerivAt (Real.sqrt ∘ fun t : ℝ ↦ t / a) _ x
    exact (hasDerivAt_real_sqrt hxa).comp x h1
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.arctan (Real.sqrt (t / a)))
      ((1 / (1 + (Real.sqrt (x / a)) ^ 2)) * ((1 / (2 * Real.sqrt (x / a))) * (1 / a))) x := by
    change HasDerivAt (Real.arctan ∘ fun t : ℝ ↦ Real.sqrt (t / a)) _ x
    exact (Real.hasDerivAt_arctan _).comp x h2
  have h4 := h3.const_mul (2 / Real.sqrt a)
  refine h4.congr_deriv ?_
  have hsq : (Real.sqrt (x / a)) ^ 2 = x / a := Real.sq_sqrt hxa.le
  have hmul_sqrt : Real.sqrt a * Real.sqrt (x / a) = Real.sqrt x := by
    rw [← Real.sqrt_mul ha.le, mul_div_cancel₀ x ha.ne']
  rw [hsq]
  dsimp only [schurIntegrand]
  have h1xa : 1 + x / a = (a + x) / a := by field_simp [ha.ne']
  rw [h1xa]
  have hpos_ax : 0 < a + x := by linarith
  have hpos_sa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpos_sx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hpos_sxa : 0 < Real.sqrt (x / a) := Real.sqrt_pos.mpr hxa
  calc (2 / Real.sqrt a) * ((1 / ((a + x) / a)) * ((1 / (2 * Real.sqrt (x / a))) * (1 / a)))
      = 1 / (((a + x) / a * a) * (Real.sqrt a * Real.sqrt (x / a))) := by
          field_simp [ha.ne', hpos_ax.ne', hpos_sa.ne', hpos_sxa.ne']
    _ = 1 / ((a + x) * Real.sqrt x) := by
          rw [div_mul_cancel₀ _ ha.ne', hmul_sqrt]

private lemma continuousOn_schurIntegrand {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    ContinuousOn (schurIntegrand a) (uIcc u v) := by
  intro x hx
  have hx0 : 0 < x := by
    rcases le_total u v with huv | huv
    · rw [Set.uIcc_of_le huv] at hx; exact hu.trans_le hx.1
    · rw [Set.uIcc_of_ge huv] at hx; exact hv.trans_le hx.1
  have hax : a + x ≠ 0 := by linarith
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  have hmul : (a + x) * Real.sqrt x ≠ 0 := mul_ne_zero hax hsx
  exact (continuousAt_const.div ((continuousAt_const.add continuousAt_id).mul
    Real.continuous_sqrt.continuousAt) hmul).continuousWithinAt

private lemma integral_schurIntegrand_eq {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) :
    ∫ x in u..v, schurIntegrand a x = schurAntideriv a v - schurAntideriv a u := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
    (continuousOn_schurIntegrand ha hu hv).intervalIntegrable
  have hx0 : 0 < x := by
    rcases le_total u v with huv | huv
    · rw [Set.uIcc_of_le huv] at hx; exact hu.trans_le hx.1
    · rw [Set.uIcc_of_ge huv] at hx; exact hv.trans_le hx.1
  exact hasDerivAt_schurAntideriv ha hx0

private lemma hilbert_step_ge_one (n k : ℕ) (hk : 1 ≤ k) :
    1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) ≤
      ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), schurIntegrand ((n : ℝ) + 1 / 2) x := by
  set a : ℝ := (n : ℝ) + 1 / 2
  set u : ℝ := (k : ℝ) - 1 / 2
  set v : ℝ := (k : ℝ) + 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have huv : u ≤ v := by dsimp [u, v]; linarith
  set C : ℝ := 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt v)
  have hconst : ∫ _x in u..v, C = C := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, u, v]
    ring
  rw [← hconst]
  refine intervalIntegral.integral_mono_on huv intervalIntegrable_const
    (continuousOn_schurIntegrand ha hu hv).intervalIntegrable fun x hx ↦ ?_
  dsimp only [C, schurIntegrand]
  have hx0 : 0 < x := hu.trans_le hx.1
  have hden1 : 0 < (a + x) * Real.sqrt x := by positivity
  refine div_le_div_of_nonneg_left zero_le_one hden1 ?_
  have hax_le : a + x ≤ ((n + k + 1 : ℕ) : ℝ) := by
    push_cast; dsimp [a, v] at *; linarith [hx.2]
  have hsx_le : Real.sqrt x ≤ Real.sqrt v := Real.sqrt_le_sqrt hx.2
  exact mul_le_mul hax_le hsx_le (Real.sqrt_nonneg _) (by positivity)

private lemma hilbert_step_zero (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (Real.sqrt 2 - 2 * Real.sqrt ε) / ((n + 1 : ℕ) : ℝ) ≤
      ∫ x in ε..(1 / 2 : ℝ), schurIntegrand ((n : ℝ) + 1 / 2) x := by
  set a : ℝ := (n : ℝ) + 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  set g : ℝ → ℝ := fun x ↦ (2 / ((n + 1 : ℕ) : ℝ)) * Real.sqrt x
  have hderiv : ∀ x ∈ Set.uIcc ε (1 / 2 : ℝ),
      HasDerivAt g (1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hε1.le] at hx
    have hx0 : 0 < x := hε0.trans_le hx.1
    have h1 := (hasDerivAt_real_sqrt hx0).const_mul (2 / ((n + 1 : ℕ) : ℝ))
    refine h1.congr_deriv ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    field_simp [hn1, hsx]
  have hcont_lhs : ContinuousOn (fun x : ℝ ↦ 1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt x))
      (Set.uIcc ε (1 / 2 : ℝ)) := by
    intro x hx
    rw [Set.uIcc_of_le hε1.le] at hx
    have hx0 : 0 < x := hε0.trans_le hx.1
    have hne : ((n + 1 : ℕ) : ℝ) * Real.sqrt x ≠ 0 := by positivity
    exact (continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
      hne).continuousWithinAt
  have hint_lhs : ∫ x in ε..(1 / 2 : ℝ), 1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt x) =
      (Real.sqrt 2 - 2 * Real.sqrt ε) / ((n + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_lhs.intervalIntegrable]
    dsimp only [g]
    have hhalf : 2 * Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      calc 2 * (1 / Real.sqrt 2) = (Real.sqrt 2 ^ 2) / Real.sqrt 2 := by
            rw [Real.sq_sqrt zero_le_two]; ring
        _ = Real.sqrt 2 := by field_simp [hs2]
    calc (2 / ((n + 1 : ℕ) : ℝ)) * Real.sqrt (1 / 2 : ℝ) -
            (2 / ((n + 1 : ℕ) : ℝ)) * Real.sqrt ε
        = (2 * Real.sqrt (1 / 2 : ℝ) - 2 * Real.sqrt ε) / ((n + 1 : ℕ) : ℝ) := by ring
      _ = (Real.sqrt 2 - 2 * Real.sqrt ε) / ((n + 1 : ℕ) : ℝ) := by rw [hhalf]
  rw [← hint_lhs]
  refine intervalIntegral.integral_mono_on hε1.le hcont_lhs.intervalIntegrable
    (continuousOn_schurIntegrand ha hε0 (by norm_num)).intervalIntegrable fun x hx ↦ ?_
  dsimp only [schurIntegrand]
  have hx0 : 0 < x := hε0.trans_le hx.1
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have hax : a + x ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast; dsimp [a]; linarith [hx.2]
  exact mul_le_mul_of_nonneg_right hax (Real.sqrt_nonneg x)

private lemma hilbert_partial_sum_eps (n N : ℕ) (hN : 1 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (Real.sqrt 2 - 2 * Real.sqrt ε) / ((n + 1 : ℕ) : ℝ) +
      ∑ k ∈ Finset.Ico 1 N, 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) ≤
      Real.pi / Real.sqrt ((n : ℝ) + 1 / 2) := by
  set a : ℝ := (n : ℝ) + 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have htail : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Ico 1 M, 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) ≤
        ∫ x in (1 / 2 : ℝ)..((M : ℝ) - 1 / 2), schurIntegrand a x := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_one]
      have h0 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h0, intervalIntegral.integral_same]
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      have hint_split :
          (∫ x in (1 / 2 : ℝ)..((m : ℝ) - 1 / 2), schurIntegrand a x) +
            ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), schurIntegrand a x =
          ∫ x in (1 / 2 : ℝ)..(((m + 1 : ℕ) : ℝ) - 1 / 2), schurIntegrand a x := by
        have heq : ((m : ℝ) + 1 / 2) = (((m + 1 : ℕ) : ℝ) - 1 / 2) := by push_cast; ring
        rw [heq]
        exact intervalIntegral.integral_add_adjacent_intervals
          (continuousOn_schurIntegrand ha (by norm_num) (by linarith)).intervalIntegrable
          (continuousOn_schurIntegrand ha (by linarith) (by linarith)).intervalIntegrable
      linarith [hilbert_step_ge_one n m hm]
  have hNpos : 0 < (N : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith
  have hcomb :
      (∫ x in ε..(1 / 2 : ℝ), schurIntegrand a x) +
        ∫ x in (1 / 2 : ℝ)..((N : ℝ) - 1 / 2), schurIntegrand a x =
      ∫ x in ε..((N : ℝ) - 1 / 2), schurIntegrand a x :=
    intervalIntegral.integral_add_adjacent_intervals
      (continuousOn_schurIntegrand ha hε0 (by norm_num)).intervalIntegrable
      (continuousOn_schurIntegrand ha (by norm_num) hNpos).intervalIntegrable
  have hint_eval := integral_schurIntegrand_eq ha hε0 hNpos
  have hanti_le : schurAntideriv a ((N : ℝ) - 1 / 2) - schurAntideriv a ε ≤
      Real.pi / Real.sqrt a := by
    dsimp only [schurAntideriv]
    have hnonneg : 0 ≤ (2 / Real.sqrt a) * Real.arctan (Real.sqrt (ε / a)) :=
      mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
    have hlt : Real.arctan (Real.sqrt (((N : ℝ) - 1 / 2) / a)) < Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    have hmul : (2 / Real.sqrt a) * Real.arctan (Real.sqrt (((N : ℝ) - 1 / 2) / a)) ≤
        (2 / Real.sqrt a) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have hpi : (2 / Real.sqrt a) * (Real.pi / 2) = Real.pi / Real.sqrt a := by ring
    linarith
  linarith [hilbert_step_zero n hε0 hε1, htail N hN]

/-- Key Schur row-sum inequality for the Hilbert kernel $\frac{1}{n + k + 1}$. -/
theorem hilbert_kernel_weight_sum_le (n N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) ≤
      Real.pi / Real.sqrt ((n : ℝ) + 1 / 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · have hsplit :
        ∑ k ∈ Finset.range N, 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) =
        Real.sqrt 2 / ((n + 1 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Ico 1 N, 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) := by
      have hr : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp)]
      congr 1
      have hhalf : Real.sqrt (((0 : ℕ) : ℝ) + 1 / 2) = 1 / Real.sqrt 2 := by
        norm_num [Real.sqrt_div]
      rw [hhalf]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      simp only [Nat.add_zero]
      field_simp [hn1, hs2]
    rw [hsplit]
    have hlim : Tendsto
        (fun ε : ℝ ↦ (Real.sqrt 2 - 2 * Real.sqrt ε) / ((n + 1 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Ico 1 N, 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (Real.sqrt 2 / ((n + 1 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Ico 1 N, 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)))) := by
      have hc : Continuous fun ε : ℝ ↦
          (Real.sqrt 2 - 2 * Real.sqrt ε) / ((n + 1 : ℕ) : ℝ) +
            ∑ k ∈ Finset.Ico 1 N, 1 / (((n + k + 1 : ℕ) : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact hilbert_partial_sum_eps n N hN hε.1 hε.2

/-! ### 2. Finite and Infinite Hilbert Inequalities -/

/-- Finite-section Hilbert inequality for non-negative real sequences. -/
theorem hilbert_inequality_finset (N : ℕ) (x : ℕ → ℝ) :
    ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, x n * x k / ((n + k + 1 : ℕ) : ℝ) ≤
      Real.pi * ∑ n ∈ Finset.range N, x n ^ 2 := by
  let w : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) + 1 / 2)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ Real.sqrt_pos.mpr (by positivity)
  have hpoint : ∀ n k : ℕ,
      x n * x k ≤ (1 / 2 : ℝ) * (x n ^ 2 * (w n / w k) + x k ^ 2 * (w k / w n)) := by
    intro n k
    have hwn := (hw_pos n).ne'
    have hwk := (hw_pos k).ne'
    have hsq : 0 ≤ (x n * Real.sqrt (w n / w k) - x k * Real.sqrt (w k / w n)) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt (w n / w k) ^ 2 = w n / w k := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (w k / w n) ^ 2 = w k / w n := Real.sq_sqrt (by positivity)
    have hprod : Real.sqrt (w n / w k) * Real.sqrt (w k / w n) = 1 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hwk, div_self hwn, Real.sqrt_one]
    have hexp :
        (x n * Real.sqrt (w n / w k) - x k * Real.sqrt (w k / w n)) ^ 2 =
        x n ^ 2 * (Real.sqrt (w n / w k) ^ 2) + x k ^ 2 * (Real.sqrt (w k / w n) ^ 2) -
          2 * (x n * x k) * (Real.sqrt (w n / w k) * Real.sqrt (w k / w n)) := by ring
    rw [hexp, hs1, hs2, hprod] at hsq
    linarith
  calc ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, x n * x k / ((n + k + 1 : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((1 / 2 : ℝ) * (x n ^ 2 * (w n / w k) + x k ^ 2 * (w k / w n))) /
            ((n + k + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        exact div_le_div_of_nonneg_right (hpoint n k) (by positivity)
    _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((1 / 2 : ℝ) * (x n ^ 2 * (w n / w k) / ((n + k + 1 : ℕ) : ℝ)) +
           (1 / 2 : ℝ) * (x k ^ 2 * (w k / w n) / ((n + k + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 / 2 : ℝ) *
          (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
            x n ^ 2 * (w n / w k) / ((n + k + 1 : ℕ) : ℝ)) +
        (1 / 2 : ℝ) *
          (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
            x k ^ 2 * (w k / w n) / ((n + k + 1 : ℕ) : ℝ)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          x n ^ 2 * (w n / w k) / ((n + k + 1 : ℕ) : ℝ) := by
        have hswap :
            (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
              x k ^ 2 * (w k / w n) / ((n + k + 1 : ℕ) : ℝ)) =
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
              x n ^ 2 * (w n / w k) / ((n + k + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.add_comm k n]
        rw [hswap]; ring
    _ = ∑ n ∈ Finset.range N, x n ^ 2 * w n *
          ∑ k ∈ Finset.range N, 1 / (((n + k + 1 : ℕ) : ℝ) * w k) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hwk := (hw_pos k).ne'
        have hden : ((n + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hwk, hden]
    _ ≤ ∑ n ∈ Finset.range N, x n ^ 2 * w n * (Real.pi / w n) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hilbert_kernel_weight_sum_le n N) (by positivity)
    _ = Real.pi * ∑ n ∈ Finset.range N, x n ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hwn := (hw_pos n).ne'
        field_simp [hwn]

/-- **Hilbert's Inequality** (`\cite[Theorem 323]{Polya}`):
for every square-summable sequence $c : \mathbb{N} \to \mathbb{C}$, the double series
$\sum_{(n,k) \in \mathbb{N} \times \mathbb{N}} \frac{\|c_n\|\,\|c_k\|}{n + k + 1}$
is summable and bounded by $\pi \sum_{n=0}^\infty \|c_n\|^2$. -/
theorem hilbert_inequality_tsum {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ ‖c n‖ ^ 2) :
    Summable (fun p : ℕ × ℕ ↦ ‖c p.1‖ * ‖c p.2‖ / ((p.1 + p.2 + 1 : ℕ) : ℝ)) ∧
    ∑' p : ℕ × ℕ, ‖c p.1‖ * ‖c p.2‖ / ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤
      Real.pi * ∑' n : ℕ, ‖c n‖ ^ 2 := by
  let f : ℕ × ℕ → ℝ := fun p ↦ ‖c p.1‖ * ‖c p.2‖ / ((p.1 + p.2 + 1 : ℕ) : ℝ)
  have hf_nn : ∀ p : ℕ × ℕ, 0 ≤ f p := fun p ↦ by dsimp [f]; positivity
  have hbound : ∀ s : Finset (ℕ × ℕ), ∑ p ∈ s, f p ≤ Real.pi * ∑' n : ℕ, ‖c n‖ ^ 2 := by
    intro s
    set N : ℕ := s.sup (fun p ↦ max p.1 p.2) + 1
    have hsub : s ⊆ Finset.range N ×ˢ Finset.range N := by
      intro p hp
      have hle : max p.1 p.2 ≤ s.sup (fun q ↦ max q.1 q.2) :=
        Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
      simp only [Finset.mem_product, Finset.mem_range, N]
      omega
    have h1 : ∑ p ∈ s, f p ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nn _
    rw [Finset.sum_product] at h1
    have h2 := hilbert_inequality_finset N (fun n ↦ ‖c n‖)
    have h3 : ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 ≤ ∑' n : ℕ, ‖c n‖ ^ 2 :=
      hc.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 Real.pi_pos.le))
  have hsumm : Summable f := summable_of_sum_le hf_nn hbound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hbound⟩

end Papers.arxiv_2606_01105

end

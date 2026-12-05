module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Rayna Andreeva, Vladimir A.
   Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie, "Neural collapse in the
   orthoplex regime", arXiv:2603.20587 (v1), https://arxiv.org/abs/2603.20587. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20587.Defs
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strict Concavity and Convexity of the Scalar Simplex-Dimension Objective

This module establishes the low-temperature strict concavity and high-temperature strict convexity
of the scalar simplex-dimension objective $f_{n,\tau}(x)$ on $[1, n - 1]$, together with the
discrete majorization characterizations of minimizers over positive integer partitions of $d$.

## Main declarations

- `scalarBatchObj_strictConcave_strictConvex`: for every integer $n > 1$, there exist temperature
  thresholds $0 < \tau_-(n) < \tau_+(n)$ such that $f_{n,\tau}$ is strictly concave on
  $[1, n - 1]$ for all $0 < \tau < \tau_-(n)$ and strictly convex on $[1, n - 1]$ for all
  $\tau > \tau_+(n)$.
- `strictConcave_sum_minimizer_imp_low_entropy_dims`: when $f_{n,\tau}$ is strictly concave on
  $[1, n - 1]$, any positive integer tuple $(d_1, \dots, d_l)$ summing to $d \le n - 2$ that
  minimizes $\sum_{i=1}^l f_{n,\tau}(d_i)$ has $d_i = 1$ for all indices $i$ except at most one.
- `strictConvex_sum_minimizer_imp_high_entropy_dims`: when $f_{n,\tau}$ is strictly convex on
  $[1, n - 1]$, any positive integer tuple $(d_1, \dots, d_l)$ summing to $d \le n - 2$ that
  minimizes $\sum_{i=1}^l f_{n,\tau}(d_i)$ satisfies $d_i \in \{q, q + 1\}$ for a uniform
  integer $q \ge 1$.
- `exists_strictConcave_sum_minimizer_witness` and `exists_strictConvex_sum_minimizer_witness`:
  unconditional non-degenerate joint-hypothesis witnesses for the low- and high-entropy discrete
  minimizer theorems in $(n, l, d) = (6, 2, 4)$.

## Source correspondence

- `nc_submitted_version.tex`, Section 4 (`\label{lem.concave-convex}` and the Case I / Case II
  simplex-dimension optimization steps inside the proof of `\label{thm.low high entropy}`).
-/

namespace Papers.arxiv_2603_20587

open Finset Set

public section

/-! ### Auxiliary Inner Function and Its First Two Derivatives -/

private noncomputable def gAux (n : ℕ) (β x : ℝ) : ℝ :=
  (n : ℝ) - x - 1 + Real.exp β + x * Real.exp (-β / x)

private noncomputable def gAuxDeriv (β x : ℝ) : ℝ :=
  -1 + (1 + β / x) * Real.exp (-β / x)

private noncomputable def gAuxDeriv2 (β x : ℝ) : ℝ :=
  (β / x) ^ 2 * Real.exp (-β / x) / x

private noncomputable def scalarBatchObjDeriv (n : ℕ) (β x : ℝ) : ℝ :=
  Real.log (gAux n β x) + (x + 1) * (gAuxDeriv β x / gAux n β x)

private noncomputable def scalarBatchObjDeriv2 (n : ℕ) (β x : ℝ) : ℝ :=
  ((x + 1) * gAuxDeriv2 β x + 2 * gAuxDeriv β x -
    (x + 1) * (gAuxDeriv β x ^ 2 / gAux n β x)) / gAux n β x

private lemma scalarBatchObj_eq_mul_log_gAux (n : ℕ) (τ x : ℝ) :
    scalarBatchObj n τ x = (x + 1) * Real.log (gAux n (1 / τ) x) := by
  rw [scalarBatchObj_def, gAux]
  have harg : -1 / (τ * x) = -(1 / τ) / x := by
    rw [neg_div, neg_div, div_div]
  rw [harg]

private lemma gAux_pos_of_mem_Ioo {n : ℕ} {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Set.Ioo (0 : ℝ) (n : ℝ)) : 0 < gAux n β x := by
  have hexp1 : 1 < Real.exp β := Real.one_lt_exp_iff.mpr hβ
  have hexp2 : 0 < x * Real.exp (-β / x) := mul_pos hx.1 (Real.exp_pos _)
  unfold gAux
  linarith [hx.2]

private lemma gAux_pos_of_mem_Icc {n : ℕ} {β x : ℝ}
    (hx : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1)) : 0 < gAux n β x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hexp1 : 0 < Real.exp β := Real.exp_pos β
  have hexp2 : 0 < x * Real.exp (-β / x) := mul_pos hx0 (Real.exp_pos _)
  unfold gAux
  linarith [hx.2]

private lemma hasDerivAt_neg_div (β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ -β / y) (β / x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -β * y⁻¹) (-β * -(x ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx).const_mul (-β)
  have hfun : (fun y : ℝ ↦ -β * y⁻¹) = fun y : ℝ ↦ -β / y := by
    ext y
    exact (div_eq_mul_inv (-β) y).symm
  rw [hfun] at h1
  convert h1 using 1
  field_simp

private lemma hasDerivAt_exp_neg_div (β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-β / y)) (Real.exp (-β / x) * (β / x ^ 2)) x :=
  (hasDerivAt_neg_div β hx).exp

private lemma hasDerivAt_gAux (n : ℕ) (β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (gAux n β) (gAuxDeriv β x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (n : ℝ) - y - 1 + Real.exp β) (-1) x := by
    have h0 := ((((hasDerivAt_id' x).const_sub (n : ℝ)).sub_const (1 : ℝ)).add_const
      (Real.exp β))
    convert h0 using 1
  have hprod : HasDerivAt (fun y : ℝ ↦ y * Real.exp (-β / y))
      (1 * Real.exp (-β / x) + x * (Real.exp (-β / x) * (β / x ^ 2))) x :=
    (hasDerivAt_id' x).mul (hasDerivAt_exp_neg_div β hx)
  have hsum := hlin.add hprod
  have hfun : ((fun y : ℝ ↦ (n : ℝ) - y - 1 + Real.exp β) +
      fun y : ℝ ↦ y * Real.exp (-β / y)) = gAux n β := by
    ext y
    rfl
  rw [hfun] at hsum
  convert hsum using 1
  unfold gAuxDeriv
  field_simp

private lemma hasDerivAt_gAuxDeriv (β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (gAuxDeriv β) (gAuxDeriv2 β x) x := by
  have hfactor : HasDerivAt (fun y : ℝ ↦ 1 + β / y) (-(β / x ^ 2)) x := by
    have hneg := hasDerivAt_neg_div (-β) hx
    have hfun : (fun y : ℝ ↦ -(-β) / y) = fun y : ℝ ↦ β / y := by
      ext y
      simp
    rw [hfun] at hneg
    convert hneg.const_add (1 : ℝ) using 1
    ring
  have hprod : HasDerivAt (fun y : ℝ ↦ (1 + β / y) * Real.exp (-β / y))
      (-(β / x ^ 2) * Real.exp (-β / x) +
        (1 + β / x) * (Real.exp (-β / x) * (β / x ^ 2))) x :=
    hfactor.mul (hasDerivAt_exp_neg_div β hx)
  have hsum := hprod.const_add (-1 : ℝ)
  have hfun : (fun y : ℝ ↦ -1 + (1 + β / y) * Real.exp (-β / y)) = gAuxDeriv β := rfl
  rw [hfun] at hsum
  convert hsum using 1
  unfold gAuxDeriv2
  field_simp
  ring

private lemma hasDerivAt_scalarBatchObj (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (n : ℝ)) :
    HasDerivAt (scalarBatchObj n τ) (scalarBatchObjDeriv n (1 / τ) x) x := by
  have hβ : 0 < 1 / τ := one_div_pos.mpr hτ
  have hx0 : x ≠ 0 := hx.1.ne'
  have hg0 : gAux n (1 / τ) x ≠ 0 := (gAux_pos_of_mem_Ioo hβ hx).ne'
  have hfun : scalarBatchObj n τ = fun y : ℝ ↦ (y + 1) * Real.log (gAux n (1 / τ) y) := by
    ext y
    exact scalarBatchObj_eq_mul_log_gAux n τ y
  rw [hfun]
  have hx1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id' x).add_const (1 : ℝ)
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (gAux n (1 / τ) y))
      (gAuxDeriv (1 / τ) x / gAux n (1 / τ) x) x :=
    (hasDerivAt_gAux n (1 / τ) hx0).log hg0
  convert hx1.mul hlog using 1
  unfold scalarBatchObjDeriv
  ring

private lemma hasDerivAt_scalarBatchObjDeriv (n : ℕ) {β : ℝ} (hβ : 0 < β)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (n : ℝ)) :
    HasDerivAt (scalarBatchObjDeriv n β) (scalarBatchObjDeriv2 n β x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hg0 : gAux n β x ≠ 0 := (gAux_pos_of_mem_Ioo hβ hx).ne'
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (gAux n β y))
      (gAuxDeriv β x / gAux n β x) x :=
    (hasDerivAt_gAux n β hx0).log hg0
  have hx1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id' x).add_const (1 : ℝ)
  have hquot : HasDerivAt (fun y : ℝ ↦ gAuxDeriv β y / gAux n β y)
      ((gAuxDeriv2 β x * gAux n β x - gAuxDeriv β x * gAuxDeriv β x) /
        gAux n β x ^ 2) x :=
    (hasDerivAt_gAuxDeriv β hx0).div (hasDerivAt_gAux n β hx0) hg0
  have hsum := hlog.add (hx1.mul hquot)
  have hfun : ((fun y : ℝ ↦ Real.log (gAux n β y)) +
      (fun y : ℝ ↦ y + 1) * fun y : ℝ ↦ gAuxDeriv β y / gAux n β y) =
      scalarBatchObjDeriv n β := by
    ext y
    rfl
  rw [hfun] at hsum
  convert hsum using 1
  unfold scalarBatchObjDeriv2
  field_simp
  ring

private lemma deriv2_scalarBatchObj_eq (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (n : ℝ)) :
    (deriv^[2] (scalarBatchObj n τ)) x = scalarBatchObjDeriv2 n (1 / τ) x := by
  have hev : deriv (scalarBatchObj n τ) =ᶠ[nhds x] scalarBatchObjDeriv n (1 / τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_scalarBatchObj n hτ hy).deriv
  have hd2 : HasDerivAt (deriv (scalarBatchObj n τ))
      (scalarBatchObjDeriv2 n (1 / τ) x) x :=
    (hasDerivAt_scalarBatchObjDeriv n (one_div_pos.mpr hτ) hx).congr_of_eventuallyEq hev
  simpa [Function.iterate_succ_apply'] using hd2.deriv

private lemma continuousOn_scalarBatchObj (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (scalarBatchObj n τ) (Set.Icc (1 : ℝ) ((n : ℝ) - 1)) := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hx_lt : x < (n : ℝ) := by linarith [hx.2]
  exact (hasDerivAt_scalarBatchObj n hτ ⟨hx0, hx_lt⟩).continuousAt.continuousWithinAt

/-! ### Second-Derivative Sign Bounds in the Low- and High-Temperature Regimes -/

private lemma scalarBatchObjDeriv2_neg_of_large_beta {n : ℕ} (hn : 1 < n)
    {β x : ℝ} (hβ : 6 * (n : ℝ) ^ 3 + 1 ≤ β)
    (hx : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1)) :
    scalarBatchObjDeriv2 n β x < 0 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hx_lt : x < (n : ℝ) := by linarith [hx.2]
  have hg_pos : 0 < gAux n β x := gAux_pos_of_mem_Icc hx
  set u : ℝ := β / x
  have hu_def : u = β / x := rfl
  set y : ℝ := β / (n : ℝ)
  have hu_pos : 0 < u := div_pos hβ_pos hx0
  have hu_le_β : u ≤ β := div_le_self hβ_pos.le hx.1
  have hy_le_u : y ≤ u := div_le_div_of_nonneg_left hβ_pos.le hx0 hx_lt.le
  have hexp_le : Real.exp (-u) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (neg_le_neg hy_le_u)
  have hx_inv_le : 1 / x ≤ 1 := div_le_one_of_le₀ hx.1 hx0.le
  have hterm1 : (x + 1) * gAuxDeriv2 β x ≤ 2 * β ^ 2 * Real.exp (-y) := by
    have heq : (x + 1) * gAuxDeriv2 β x = (1 + 1 / x) * u ^ 2 * Real.exp (-u) := by
      unfold gAuxDeriv2 u
      field_simp
    rw [heq]
    have h1 : (1 + 1 / x) * u ^ 2 ≤ 2 * β ^ 2 := by nlinarith
    exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
  have hterm2 : 2 * gAuxDeriv β x ≤ 2 * (-1 + (1 + β) * Real.exp (-y)) := by
    unfold gAuxDeriv
    rw [neg_div, ← hu_def]
    have h1 : (1 + u) * Real.exp (-u) ≤ (1 + β) * Real.exp (-y) :=
      mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
    linarith
  have hterm3 : 0 ≤ (x + 1) * (gAuxDeriv β x ^ 2 / gAux n β x) := by
    have : 0 ≤ gAuxDeriv β x ^ 2 / gAux n β x := div_nonneg (sq_nonneg _) hg_pos.le
    nlinarith
  have hy_pos : 0 < y := div_pos hβ_pos hn_pos
  have hβ_eq : β = (n : ℝ) * y := (mul_div_cancel₀ β hn_pos.ne').symm
  have hy_lb : 6 * (n : ℝ) ^ 2 < y := by
    have hstrict : 6 * (n : ℝ) ^ 3 < (n : ℝ) * y := by linarith
    nlinarith [sq_nonneg (n : ℝ)]
  have hexp_y_lb : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    linarith
  have hpoly : 1 + β + β ^ 2 < Real.exp y := by
    have hc3 : β ^ 2 < y ^ 3 / 6 := by
      rw [hβ_eq]
      have : (n : ℝ) ^ 2 * y ^ 2 < (y / 6) * y ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hy_pos)
      linarith
    have hc2 : β < y ^ 2 / 2 := by
      rw [hβ_eq]
      have : (n : ℝ) * y < (y / 2) * y :=
        mul_lt_mul_of_pos_right (by nlinarith) hy_pos
      linarith
    linarith
  have hprod_lt : (1 + β + β ^ 2) * Real.exp (-y) < 1 := by
    have h1 : (1 + β + β ^ 2) * Real.exp (-y) < Real.exp y * Real.exp (-y) :=
      mul_lt_mul_of_pos_right hpoly (Real.exp_pos (-y))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  have hnum_neg : (x + 1) * gAuxDeriv2 β x + 2 * gAuxDeriv β x -
      (x + 1) * (gAuxDeriv β x ^ 2 / gAux n β x) < 0 := by
    linarith
  unfold scalarBatchObjDeriv2
  exact div_neg_of_neg_of_pos hnum_neg hg_pos

private lemma gAux_lower_bound_small_beta {n : ℕ} (hn : 1 < n) {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1)) :
    (x + 1) / (n : ℝ) ≤ gAux n β x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx1_le_n : x + 1 ≤ (n : ℝ) := by linarith [hx.2]
  have hdiv1 : (x + 1) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hx1_le_n
  have hexp1 : 1 ≤ Real.exp β := Real.one_le_exp hβ.le
  have hexp2 : 0 ≤ x * Real.exp (-β / x) :=
    mul_nonneg (lt_of_lt_of_le zero_lt_one hx.1).le (Real.exp_pos _).le
  unfold gAux
  linarith [hx.2]

private lemma gAuxDeriv_sq_le_pow_four {u : ℝ} (hu0 : 0 ≤ u) :
    (-1 + (1 + u) * Real.exp (-u)) ^ 2 ≤ u ^ 4 := by
  have h_upper : -1 + (1 + u) * Real.exp (-u) ≤ 0 := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h2 : (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    linarith
  have h_lower : -(u ^ 2) ≤ -1 + (1 + u) * Real.exp (-u) := by
    have h1 : 1 - u ≤ Real.exp (-u) := Real.one_sub_le_exp_neg u
    have h2 : (1 + u) * (1 - u) ≤ (1 + u) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have habs : |-1 + (1 + u) * Real.exp (-u)| ≤ u ^ 2 :=
    abs_le.mpr ⟨h_lower, h_upper.trans (sq_nonneg u)⟩
  have hsq : |-1 + (1 + u) * Real.exp (-u)| ^ 2 ≤ (u ^ 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  linarith [show (u ^ 2) ^ 2 = u ^ 4 by ring]

private lemma scalarBatchObjDeriv2_pos_of_small_beta {n : ℕ} (hn : 1 < n)
    {β x : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / (6 * (n : ℝ)))
    (hx : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1)) :
    0 < scalarBatchObjDeriv2 n β x := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hx_lt : x < (n : ℝ) := by linarith [hx.2]
  have hg_pos : 0 < gAux n β x := gAux_pos_of_mem_Icc hx
  set u : ℝ := β / x
  have hu_def : u = β / x := rfl
  have hu_pos : 0 < u := div_pos hβ_pos hx0
  have hu_le_β : u ≤ β := div_le_self hβ_pos.le hx.1
  have hu_lt_bound : u < 1 / (6 * (n : ℝ)) := lt_of_le_of_lt hu_le_β hβ_lt
  have hu_lt_one : u < 1 := by
    have : 1 / (6 * (n : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hterm1 : (1 + 1 / (n : ℝ)) * u ^ 2 * Real.exp (-u) ≤ (x + 1) * gAuxDeriv2 β x := by
    have heq : (x + 1) * gAuxDeriv2 β x = (1 + 1 / x) * u ^ 2 * Real.exp (-u) := by
      unfold gAuxDeriv2 u
      field_simp
    rw [heq]
    have hinv : 1 / (n : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx0 hx_lt.le
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) (Real.exp_pos _).le
  have hexp_u_ub : Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 := by
    have hb := Real.exp_bound' hu_pos.le hu_lt_one.le (n := 3) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat] at hb
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu_pos.le 3
    linarith
  have hterm2 : 2 * Real.exp (-u) * (-u ^ 2 / 2 - u ^ 3) ≤ 2 * gAuxDeriv β x := by
    unfold gAuxDeriv
    have hneg_u : -β / x = -u := by simp [u, neg_div]
    rw [hneg_u, ← hu_def]
    have hprod : Real.exp (-u) * (1 + u - Real.exp u) = -1 + (1 + u) * Real.exp (-u) := by
      have hexp_id : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [show Real.exp (-u) * (1 + u - Real.exp u) =
        (1 + u) * Real.exp (-u) - Real.exp (-u) * Real.exp u by ring]
    have hdiff : -u ^ 2 / 2 - u ^ 3 ≤ 1 + u - Real.exp u := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (-u)).le
    linarith
  have hterm3 : (x + 1) * (gAuxDeriv β x ^ 2 / gAux n β x) ≤ (n : ℝ) * u ^ 4 := by
    have hg_lb : (x + 1) / (n : ℝ) ≤ gAux n β x := gAux_lower_bound_small_beta hn hβ_pos hx
    have hdiv_pos : 0 < (x + 1) / (n : ℝ) := div_pos (by linarith) hn_pos
    have hsq_nonneg : 0 ≤ gAuxDeriv β x ^ 2 := sq_nonneg _
    have h1 : gAuxDeriv β x ^ 2 / gAux n β x ≤ gAuxDeriv β x ^ 2 / ((x + 1) / (n : ℝ)) :=
      div_le_div_of_nonneg_left hsq_nonneg hdiv_pos hg_lb
    have h2 : (x + 1) * (gAuxDeriv β x ^ 2 / ((x + 1) / (n : ℝ))) =
        (n : ℝ) * gAuxDeriv β x ^ 2 := by
      have hx1_ne : x + 1 ≠ 0 := by linarith
      field_simp
    have h3 : gAuxDeriv β x ^ 2 ≤ u ^ 4 := by
      unfold gAuxDeriv
      rw [neg_div, ← hu_def]
      exact gAuxDeriv_sq_le_pow_four hu_pos.le
    calc (x + 1) * (gAuxDeriv β x ^ 2 / gAux n β x)
        ≤ (x + 1) * (gAuxDeriv β x ^ 2 / ((x + 1) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (n : ℝ) * gAuxDeriv β x ^ 2 := h2
      _ ≤ (n : ℝ) * u ^ 4 := mul_le_mul_of_nonneg_left h3 hn_pos.le
  have hcombine : u ^ 2 * (Real.exp (-u) * (1 / (n : ℝ) - 2 * u) - (n : ℝ) * u ^ 2) ≤
      (x + 1) * gAuxDeriv2 β x + 2 * gAuxDeriv β x -
        (x + 1) * (gAuxDeriv β x ^ 2 / gAux n β x) := by
    have hid : u ^ 2 * (Real.exp (-u) * (1 / (n : ℝ) - 2 * u) - (n : ℝ) * u ^ 2) =
        (1 + 1 / (n : ℝ)) * u ^ 2 * Real.exp (-u) +
          2 * Real.exp (-u) * (-u ^ 2 / 2 - u ^ 3) - (n : ℝ) * u ^ 4 := by ring
    linarith
  have h6nu : 6 * (n : ℝ) * u < 1 := by
    have hmul := mul_lt_mul_of_pos_left hu_lt_bound (by positivity : 0 < 6 * (n : ℝ))
    have hne : 6 * (n : ℝ) ≠ 0 := by positivity
    rwa [mul_one_div_cancel hne] at hmul
  have hexp_neg_u_lb : 1 / 2 ≤ Real.exp (-u) := by
    have h1 : 1 - u ≤ Real.exp (-u) := Real.one_sub_le_exp_neg u
    have hu_half : u ≤ 1 / 2 := by nlinarith
    linarith
  have hlin_pos : 2 / (3 * (n : ℝ)) < 1 / (n : ℝ) - 2 * u := by
    have h1 : 2 * u < 1 / (3 * (n : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have h2 : 1 / (n : ℝ) = 3 / (3 * (n : ℝ)) := by
      field_simp
    have h3 : 3 / (3 * (n : ℝ)) - 1 / (3 * (n : ℝ)) = 2 / (3 * (n : ℝ)) := by ring
    linarith
  have hprod_pos : 1 / (3 * (n : ℝ)) < Real.exp (-u) * (1 / (n : ℝ) - 2 * u) := by
    have h1 : 0 < 2 / (3 * (n : ℝ)) := by positivity
    calc 1 / (3 * (n : ℝ)) = (1 / 2) * (2 / (3 * (n : ℝ))) := by ring
      _ < (1 / 2) * (1 / (n : ℝ) - 2 * u) := mul_lt_mul_of_pos_left hlin_pos (by norm_num)
      _ ≤ Real.exp (-u) * (1 / (n : ℝ) - 2 * u) :=
        mul_le_mul_of_nonneg_right hexp_neg_u_lb (by linarith)
  have hquad_lt : (n : ℝ) * u ^ 2 < 1 / (36 * (n : ℝ)) := by
    have hu_sq : u ^ 2 < (1 / (6 * (n : ℝ))) ^ 2 :=
      pow_lt_pow_left₀ hu_lt_bound hu_pos.le (by omega)
    have hmul := mul_lt_mul_of_pos_left hu_sq hn_pos
    have hid : (n : ℝ) * (1 / (6 * (n : ℝ))) ^ 2 = 1 / (36 * (n : ℝ)) := by
      field_simp
      ring
    rwa [hid] at hmul
  have hbracket_pos : 0 < Real.exp (-u) * (1 / (n : ℝ) - 2 * u) - (n : ℝ) * u ^ 2 := by
    have h36 : 1 / (36 * (n : ℝ)) < 1 / (3 * (n : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hnum_pos : 0 < (x + 1) * gAuxDeriv2 β x + 2 * gAuxDeriv β x -
      (x + 1) * (gAuxDeriv β x ^ 2 / gAux n β x) :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hu_pos) hbracket_pos) hcombine
  unfold scalarBatchObjDeriv2
  exact div_pos hnum_pos hg_pos

/-! ### Lemma 15: Low-Temperature Strict Concavity and High-Temperature Strict Convexity -/

/-- **Lemma 15 (`\label{lem.concave-convex}`)**: For every integer $n > 1$, there exist temperature
thresholds $0 < \tau_-(n) < \tau_+(n)$ such that $f_{n,\tau}$ is strictly concave on $[1, n - 1]$
whenever $0 < \tau < \tau_-(n)$ and strictly convex on $[1, n - 1]$ whenever $\tau > \tau_+(n)$. -/
theorem scalarBatchObj_strictConcave_strictConvex {n : ℕ} (hn : 1 < n) :
    ∃ (τ_minus τ_plus : ℝ), 0 < τ_minus ∧ τ_minus < τ_plus ∧
      (∀ τ : ℝ, 0 < τ → τ < τ_minus →
        StrictConcaveOn ℝ (Set.Icc (1 : ℝ) ((n : ℝ) - 1)) (scalarBatchObj n τ)) ∧
      (∀ τ : ℝ, τ_plus < τ →
        StrictConvexOn ℝ (Set.Icc (1 : ℝ) ((n : ℝ) - 1)) (scalarBatchObj n τ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let β_minus : ℝ := 6 * (n : ℝ) ^ 3 + 1
  have hβ_minus_pos : 0 < β_minus := by positivity
  let τ_minus : ℝ := 1 / β_minus
  have hτ_minus_pos : 0 < τ_minus := one_div_pos.mpr hβ_minus_pos
  let τ_plus : ℝ := max (τ_minus + 1) (6 * (n : ℝ))
  refine ⟨τ_minus, τ_plus, hτ_minus_pos, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (lt_add_one τ_minus) (le_max_left _ _)
  · intro τ hτ_pos hτ_lt
    refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
      (continuousOn_scalarBatchObj n hτ_pos) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) (n : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [deriv2_scalarBatchObj_eq n hτ_pos hx_Ioo]
    have hβ_ge : β_minus ≤ 1 / τ := by
      have h1 : 1 / τ_minus < 1 / τ := one_div_lt_one_div_of_lt hτ_pos hτ_lt
      have h2 : 1 / τ_minus = β_minus := one_div_one_div β_minus
      linarith
    exact scalarBatchObjDeriv2_neg_of_large_beta hn hβ_ge ⟨hx.1.le, hx.2.le⟩
  · intro τ hτ_gt
    have h6n_lt : 6 * (n : ℝ) < τ := lt_of_le_of_lt (le_max_right _ _) hτ_gt
    have hτ_pos : 0 < τ := lt_trans (by positivity) h6n_lt
    refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (continuousOn_scalarBatchObj n hτ_pos) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) (n : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [deriv2_scalarBatchObj_eq n hτ_pos hx_Ioo]
    have hβ_lt : 1 / τ < 1 / (6 * (n : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) h6n_lt
    exact scalarBatchObjDeriv2_pos_of_small_beta hn (one_div_pos.mpr hτ_pos) hβ_lt
      ⟨hx.1.le, hx.2.le⟩

/-! ### Discrete Majorization and Minimizer Characterization Lemmas -/

private lemma strictConcaveOn_add_one_sub_one_gt {D : Set ℝ} {f : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ D f) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a + 2 ≤ b) :
    f a + f b < f (a + 1) + f (b - 1) := by
  have hba : 0 < b - a := by linarith
  set t : ℝ := (b - a - 1) / (b - a)
  set s : ℝ := 1 / (b - a)
  have ht_pos : 0 < t := div_pos (by linarith) hba
  have hs_pos : 0 < s := one_div_pos.mpr hba
  have hts : t + s = 1 := by
    unfold t s
    field_simp
    ring
  have hcomb1 : t • a + s • b = a + 1 := by
    simp only [smul_eq_mul, t, s]
    field_simp
    ring
  have hcomb2 : s • a + t • b = b - 1 := by
    simp only [smul_eq_mul, t, s]
    field_simp
    ring
  have h1 : t • f a + s • f b < f (a + 1) := by
    rw [← hcomb1]
    exact hconc.2 ha hb (by linarith) ht_pos hs_pos hts
  have h2 : s • f a + t • f b < f (b - 1) := by
    rw [← hcomb2]
    exact hconc.2 ha hb (by linarith) hs_pos ht_pos (by linarith)
  simp only [smul_eq_mul] at h1 h2
  have hsum_id : (t + s) * f a + (s + t) * f b = f a + f b := by
    rw [hts, add_comm s t, hts]
    ring
  linarith

private lemma strictConvexOn_add_one_sub_one_lt {D : Set ℝ} {f : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ D f) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a + 2 ≤ b) :
    f (a + 1) + f (b - 1) < f a + f b := by
  have hba : 0 < b - a := by linarith
  set t : ℝ := (b - a - 1) / (b - a)
  set s : ℝ := 1 / (b - a)
  have ht_pos : 0 < t := div_pos (by linarith) hba
  have hs_pos : 0 < s := one_div_pos.mpr hba
  have hts : t + s = 1 := by
    unfold t s
    field_simp
    ring
  have hcomb1 : t • a + s • b = a + 1 := by
    simp only [smul_eq_mul, t, s]
    field_simp
    ring
  have hcomb2 : s • a + t • b = b - 1 := by
    simp only [smul_eq_mul, t, s]
    field_simp
    ring
  have h1 : f (a + 1) < t • f a + s • f b := by
    rw [← hcomb1]
    exact hconv.2 ha hb (by linarith) ht_pos hs_pos hts
  have h2 : f (b - 1) < s • f a + t • f b := by
    rw [← hcomb2]
    exact hconv.2 ha hb (by linarith) hs_pos ht_pos (by linarith)
  simp only [smul_eq_mul] at h1 h2
  have hsum_id : (t + s) * f a + (s + t) * f b = f a + f b := by
    rw [hts, add_comm s t, hts]
    ring
  linarith

private lemma sum_update_two_real {l : ℕ} (g : Fin l → ℝ) {i₁ i₂ : Fin l} (hne : i₁ ≠ i₂)
    (v₁ v₂ : ℝ) :
    ∑ k : Fin l, Function.update (Function.update g i₁ v₁) i₂ v₂ k =
      (∑ k : Fin l, g k) - g i₁ - g i₂ + v₁ + v₂ := by
  let g' : Fin l → ℝ := Function.update (Function.update g i₁ v₁) i₂ v₂
  have h1 : ∑ k : Fin l, g' k = g' i₂ + ∑ k ∈ Finset.univ.erase i₂, g' k :=
    (Finset.add_sum_erase Finset.univ g' (Finset.mem_univ i₂)).symm
  have h2 : ∑ k : Fin l, g k = g i₂ + ∑ k ∈ Finset.univ.erase i₂, g k :=
    (Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₂)).symm
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
  have h3 : ∑ k ∈ Finset.univ.erase i₂, g' k =
      g' i₁ + ∑ k ∈ (Finset.univ.erase i₂).erase i₁, g' k :=
    (Finset.add_sum_erase (Finset.univ.erase i₂) g' hi₁_mem).symm
  have h4 : ∑ k ∈ Finset.univ.erase i₂, g k =
      g i₁ + ∑ k ∈ (Finset.univ.erase i₂).erase i₁, g k :=
    (Finset.add_sum_erase (Finset.univ.erase i₂) g hi₁_mem).symm
  have hrest : ∑ k ∈ (Finset.univ.erase i₂).erase i₁, g' k =
      ∑ k ∈ (Finset.univ.erase i₂).erase i₁, g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    simp [g', Function.update_of_ne hk.1, Function.update_of_ne hk.2.1]
  have hgi₂ : g' i₂ = v₂ := by simp [g']
  have hgi₁ : g' i₁ = v₁ := by simp [g', Function.update_of_ne hne]
  linarith

private lemma sum_update_two_nat {l : ℕ} (g : Fin l → ℕ) {i₁ i₂ : Fin l} (hne : i₁ ≠ i₂)
    {v₁ v₂ : ℕ} (heq : v₁ + v₂ = g i₁ + g i₂) :
    ∑ k : Fin l, Function.update (Function.update g i₁ v₁) i₂ v₂ k = ∑ k : Fin l, g k := by
  let g' : Fin l → ℕ := Function.update (Function.update g i₁ v₁) i₂ v₂
  have h1 : ∑ k : Fin l, g' k = g' i₂ + ∑ k ∈ Finset.univ.erase i₂, g' k :=
    (Finset.add_sum_erase Finset.univ g' (Finset.mem_univ i₂)).symm
  have h2 : ∑ k : Fin l, g k = g i₂ + ∑ k ∈ Finset.univ.erase i₂, g k :=
    (Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₂)).symm
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
  have h3 : ∑ k ∈ Finset.univ.erase i₂, g' k =
      g' i₁ + ∑ k ∈ (Finset.univ.erase i₂).erase i₁, g' k :=
    (Finset.add_sum_erase (Finset.univ.erase i₂) g' hi₁_mem).symm
  have h4 : ∑ k ∈ Finset.univ.erase i₂, g k =
      g i₁ + ∑ k ∈ (Finset.univ.erase i₂).erase i₁, g k :=
    (Finset.add_sum_erase (Finset.univ.erase i₂) g hi₁_mem).symm
  have hrest : ∑ k ∈ (Finset.univ.erase i₂).erase i₁, g' k =
      ∑ k ∈ (Finset.univ.erase i₂).erase i₁, g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    simp [g', Function.update_of_ne hk.1, Function.update_of_ne hk.2.1]
  have hgi₂ : g' i₂ = v₂ := by simp [g']
  have hgi₁ : g' i₁ = v₁ := by simp [g', Function.update_of_ne hne]
  rw [hgi₂] at h1
  rw [hgi₁, hrest] at h3
  change ∑ k : Fin l, g' k = ∑ k : Fin l, g k
  omega

private lemma entry_add_one_le_sub_one {n l d : ℕ} (hl : 2 ≤ l) (hd_hi : d ≤ n - 2)
    {d_vec : Fin l → ℕ} (hpos : ∀ i : Fin l, 1 ≤ d_vec i)
    (hsum : ∑ i : Fin l, d_vec i = d) (i : Fin l) :
    d_vec i + 1 ≤ n - 1 := by
  have ⟨j, hj⟩ : ∃ j : Fin l, j ≠ i := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      subst hi0
      simp [Fin.ext_iff]
    · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
  have hpair : d_vec i + d_vec j ≤ d := by
    rw [← hsum]
    exact Finset.add_le_sum (fun k _ ↦ Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
  have hj1 : 1 ≤ d_vec j := hpos j
  omega

/-- When $f_{n,\tau}$ is strictly concave on $[1, n - 1]$, any positive integer partition
$(d_1, \dots, d_l)$ of $d \le n - 2$ minimizing $\sum_{i=1}^l f_{n,\tau}(d_i)$ concentrates all
excess dimension into at most one component, i.e., $d_i = 1$ for all $i \neq i_0$. -/
theorem strictConcave_sum_minimizer_imp_low_entropy_dims {n l d : ℕ} {τ : ℝ}
    (hl : 2 ≤ l) (hd_hi : d ≤ n - 2)
    (hconc : StrictConcaveOn ℝ (Set.Icc (1 : ℝ) ((n : ℝ) - 1)) (scalarBatchObj n τ))
    {d_vec : Fin l → ℕ}
    (hpos : ∀ i : Fin l, 1 ≤ d_vec i) (hsum : ∑ i : Fin l, d_vec i = d)
    (hmin : ∀ d' : Fin l → ℕ, (∀ i : Fin l, 1 ≤ d' i) → ∑ i : Fin l, d' i = d →
      ∑ i : Fin l, scalarBatchObj n τ (d_vec i) ≤
        ∑ i : Fin l, scalarBatchObj n τ (d' i)) :
    ∃ i₀ : Fin l, ∀ i : Fin l, i ≠ i₀ → d_vec i = 1 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, _, hi₀_ne1⟩ := hnot ⟨0, by omega⟩
  obtain ⟨i₁, hi₁_ne, hi₁_ne1⟩ := hnot i₀
  have h_imp_lt : ∀ {a b : Fin l}, a ≠ b → 2 ≤ d_vec b → d_vec b ≤ d_vec a → False := by
    intro a b hab hb2 hba
    have ha_hi : d_vec a + 1 ≤ n - 1 := entry_add_one_le_sub_one hl hd_hi hpos hsum a
    have hn_ge2 : 2 ≤ n := by omega
    have ha_mem : ((d_vec a + 1 : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1) := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast (by omega : 1 ≤ d_vec a + 1)
      · have hle : ((d_vec a + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast ha_hi
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hle
    have hb_mem : ((d_vec b - 1 : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1) := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast (by omega : 1 ≤ d_vec b - 1)
      · have hle : ((d_vec b - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : d_vec b - 1 ≤ n - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hle
    have hab_gap : ((d_vec b - 1 : ℕ) : ℝ) + 2 ≤ ((d_vec a + 1 : ℕ) : ℝ) := by
      have : (d_vec b - 1) + 2 ≤ d_vec a + 1 := by omega
      exact_mod_cast this
    have hgt := strictConcaveOn_add_one_sub_one_gt hconc hb_mem ha_mem hab_gap
    have hadd1 : ((d_vec b - 1 : ℕ) : ℝ) + 1 = (d_vec b : ℝ) := by
      have : (d_vec b - 1) + 1 = d_vec b := by omega
      exact_mod_cast this
    have hsub1 : ((d_vec a + 1 : ℕ) : ℝ) - 1 = (d_vec a : ℝ) := by
      push_cast
      ring
    rw [hadd1, hsub1] at hgt
    let d' : Fin l → ℕ := Function.update (Function.update d_vec a (d_vec a + 1)) b (d_vec b - 1)
    have hd'_pos : ∀ k : Fin l, 1 ≤ d' k := by
      intro k
      by_cases hkb : k = b
      · subst hkb
        simp [d']
        omega
      · by_cases hka : k = a
        · subst hka
          simp [d', Function.update_of_ne hkb]
        · simp [d', Function.update_of_ne hkb, Function.update_of_ne hka, hpos k]
    have hd'_sum : ∑ k : Fin l, d' k = d := by
      rw [sum_update_two_nat d_vec hab (by omega), hsum]
    have hmin' := hmin d' hd'_pos hd'_sum
    have hsum_d' : ∑ k : Fin l, scalarBatchObj n τ (d' k) =
        (∑ k : Fin l, scalarBatchObj n τ (d_vec k)) -
          scalarBatchObj n τ (d_vec a) - scalarBatchObj n τ (d_vec b) +
          scalarBatchObj n τ ((d_vec a + 1 : ℕ) : ℝ) +
          scalarBatchObj n τ ((d_vec b - 1 : ℕ) : ℝ) := by
      have hfn : (fun k : Fin l ↦ scalarBatchObj n τ (d' k)) =
          Function.update
            (Function.update (fun k : Fin l ↦ scalarBatchObj n τ (d_vec k)) a
              (scalarBatchObj n τ ((d_vec a + 1 : ℕ) : ℝ))) b
            (scalarBatchObj n τ ((d_vec b - 1 : ℕ) : ℝ)) := by
        ext k
        by_cases hkb : k = b
        · subst hkb
          simp [d']
        · by_cases hka : k = a
          · subst hka
            simp [d', Function.update_of_ne hkb]
          · simp [d', Function.update_of_ne hkb, Function.update_of_ne hka]
      rw [hfn]
      exact sum_update_two_real _ hab _ _
    linarith
  have hi₀_ge2 : 2 ≤ d_vec i₀ := by
    have := hpos i₀
    omega
  have hi₁_ge2 : 2 ≤ d_vec i₁ := by
    have := hpos i₁
    omega
  rcases le_total (d_vec i₁) (d_vec i₀) with hle | hle
  · exact h_imp_lt hi₁_ne.symm hi₁_ge2 hle
  · exact h_imp_lt hi₁_ne hi₀_ge2 hle

/-- When $f_{n,\tau}$ is strictly convex on $[1, n - 1]$, any positive integer partition
$(d_1, \dots, d_l)$ of $d \le n - 2$ minimizing $\sum_{i=1}^l f_{n,\tau}(d_i)$ is balanced,
i.e., $d_i \in \{q, q + 1\}$ for a uniform integer $q \ge 1$. -/
theorem strictConvex_sum_minimizer_imp_high_entropy_dims {n l d : ℕ} {τ : ℝ}
    (hl : 2 ≤ l) (hd_hi : d ≤ n - 2)
    (hconv : StrictConvexOn ℝ (Set.Icc (1 : ℝ) ((n : ℝ) - 1)) (scalarBatchObj n τ))
    {d_vec : Fin l → ℕ}
    (hpos : ∀ i : Fin l, 1 ≤ d_vec i) (hsum : ∑ i : Fin l, d_vec i = d)
    (hmin : ∀ d' : Fin l → ℕ, (∀ i : Fin l, 1 ≤ d' i) → ∑ i : Fin l, d' i = d →
      ∑ i : Fin l, scalarBatchObj n τ (d_vec i) ≤
        ∑ i : Fin l, scalarBatchObj n τ (d' i)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ i : Fin l, d_vec i = q ∨ d_vec i = q + 1 := by
  have : NeZero l := ⟨by omega⟩
  have hdiff : ∀ i j : Fin l, d_vec i ≤ d_vec j + 1 := by
    intro i j
    by_contra hgt
    have hij_gap : d_vec j + 2 ≤ d_vec i := by omega
    have hij_ne : i ≠ j := by
      rintro rfl
      omega
    have hi_hi : d_vec i + 1 ≤ n - 1 := entry_add_one_le_sub_one hl hd_hi hpos hsum i
    have hn_ge2 : 2 ≤ n := by omega
    have hj_mem : (d_vec j : ℝ) ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1) := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast hpos j
      · have hle : (d_vec j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : d_vec j ≤ n - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hle
    have hi_mem : (d_vec i : ℝ) ∈ Set.Icc (1 : ℝ) ((n : ℝ) - 1) := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast hpos i
      · have hle : (d_vec i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : d_vec i ≤ n - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hle
    have hab_gap : (d_vec j : ℝ) + 2 ≤ (d_vec i : ℝ) := by exact_mod_cast hij_gap
    have hlt := strictConvexOn_add_one_sub_one_lt hconv hj_mem hi_mem hab_gap
    have hadd1 : (d_vec j : ℝ) + 1 = ((d_vec j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hsub1 : (d_vec i : ℝ) - 1 = ((d_vec i - 1 : ℕ) : ℝ) := by
      have : (d_vec i - 1) + 1 = d_vec i := by omega
      have hcast : ((d_vec i - 1 : ℕ) : ℝ) + 1 = (d_vec i : ℝ) := by exact_mod_cast this
      linarith
    rw [hadd1, hsub1] at hlt
    let d' : Fin l → ℕ := Function.update (Function.update d_vec i (d_vec i - 1)) j (d_vec j + 1)
    have hd'_pos : ∀ k : Fin l, 1 ≤ d' k := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        simp [d']
      · by_cases hki : k = i
        · subst hki
          simp [d', Function.update_of_ne hkj]
          omega
        · simp [d', Function.update_of_ne hkj, Function.update_of_ne hki, hpos k]
    have hd'_sum : ∑ k : Fin l, d' k = d := by
      rw [sum_update_two_nat d_vec hij_ne (by omega), hsum]
    have hmin' := hmin d' hd'_pos hd'_sum
    have hsum_d' : ∑ k : Fin l, scalarBatchObj n τ (d' k) =
        (∑ k : Fin l, scalarBatchObj n τ (d_vec k)) -
          scalarBatchObj n τ (d_vec i) - scalarBatchObj n τ (d_vec j) +
          scalarBatchObj n τ ((d_vec i - 1 : ℕ) : ℝ) +
          scalarBatchObj n τ ((d_vec j + 1 : ℕ) : ℝ) := by
      have hfn : (fun k : Fin l ↦ scalarBatchObj n τ (d' k)) =
          Function.update
            (Function.update (fun k : Fin l ↦ scalarBatchObj n τ (d_vec k)) i
              (scalarBatchObj n τ ((d_vec i - 1 : ℕ) : ℝ))) j
            (scalarBatchObj n τ ((d_vec j + 1 : ℕ) : ℝ)) := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          simp [d']
        · by_cases hki : k = i
          · subst hki
            simp [d', Function.update_of_ne hkj]
          · simp [d', Function.update_of_ne hkj, Function.update_of_ne hki]
      rw [hfn]
      exact sum_update_two_real _ hij_ne _ _
    linarith
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ d_vec Finset.univ_nonempty
  refine ⟨d_vec j₀, hpos j₀, fun i ↦ ?_⟩
  have hlo : d_vec j₀ ≤ d_vec i := hj₀_min i (Finset.mem_univ i)
  have hhi : d_vec i ≤ d_vec j₀ + 1 := hdiff i j₀
  omega

private lemma exists_positive_partition_minimizer_six_two_four (τ : ℝ) :
    ∃ d_vec : Fin 2 → ℕ,
      (∀ i : Fin 2, 1 ≤ d_vec i) ∧
      ∑ i : Fin 2, d_vec i = 4 ∧
      ∀ d' : Fin 2 → ℕ, (∀ i : Fin 2, 1 ≤ d' i) → ∑ i : Fin 2, d' i = 4 →
        ∑ i : Fin 2, scalarBatchObj 6 τ (d_vec i) ≤
          ∑ i : Fin 2, scalarBatchObj 6 τ (d' i) := by
  classical
  let S : Finset (Fin 2 → Fin 5) :=
    (Finset.univ : Finset (Fin 2 → Fin 5)).filter
      fun p ↦ (∀ i : Fin 2, 1 ≤ (p i).1) ∧ ∑ i : Fin 2, (p i).1 = 4
  let p₀ : Fin 2 → Fin 5 := ![⟨1, by decide⟩, ⟨3, by decide⟩]
  have hp₀_mem : p₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, ⟨fun i ↦ ?_, ?_⟩⟩
    · fin_cases i <;> decide
    · simp [p₀, Fin.sum_univ_two]
  obtain ⟨p, hp_mem, hp_min⟩ :=
    Finset.exists_min_image S (fun q : Fin 2 → Fin 5 ↦ ∑ i : Fin 2, scalarBatchObj 6 τ (q i).1)
      ⟨p₀, hp₀_mem⟩
  rw [Finset.mem_filter] at hp_mem
  obtain ⟨_, hp_pos, hp_sum⟩ := hp_mem
  let d_vec : Fin 2 → ℕ := fun i ↦ (p i).1
  refine ⟨d_vec, hp_pos, hp_sum, fun d' hd'_pos hd'_sum ↦ ?_⟩
  have hd'_lt : ∀ i : Fin 2, d' i < 5 := by
    intro i
    have hi_le : d' i ≤ ∑ j : Fin 2, d' j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  let q : Fin 2 → Fin 5 := fun i ↦ ⟨d' i, hd'_lt i⟩
  have hq_mem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨hd'_pos, hd'_sum⟩⟩
  exact hp_min q hq_mem

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness for
`strictConcave_sum_minimizer_imp_low_entropy_dims` in $(n, l, d) = (6, 2, 4)$ at low temperature
$\tau = \tau_-(6) / 2 > 0$. -/
theorem exists_strictConcave_sum_minimizer_witness :
    ∃ (τ : ℝ) (d_vec : Fin 2 → ℕ),
      0 < τ ∧
      2 ≤ 2 ∧
      4 ≤ 6 - 2 ∧
      StrictConcaveOn ℝ (Set.Icc (1 : ℝ) ((6 : ℕ) - 1)) (scalarBatchObj 6 τ) ∧
      (∀ i : Fin 2, 1 ≤ d_vec i) ∧
      ∑ i : Fin 2, d_vec i = 4 ∧
      (∀ d' : Fin 2 → ℕ, (∀ i : Fin 2, 1 ≤ d' i) → ∑ i : Fin 2, d' i = 4 →
        ∑ i : Fin 2, scalarBatchObj 6 τ (d_vec i) ≤
          ∑ i : Fin 2, scalarBatchObj 6 τ (d' i)) ∧
      (∃ i₀ : Fin 2, ∀ i : Fin 2, i ≠ i₀ → d_vec i = 1) := by
  obtain ⟨τ_minus, _, hτ_minus_pos, _, hconc_all, _⟩ :=
    scalarBatchObj_strictConcave_strictConvex (by decide : 1 < 6)
  let τ : ℝ := τ_minus / 2
  have hτ_pos : 0 < τ := by positivity
  have hτ_lt : τ < τ_minus := half_lt_self hτ_minus_pos
  have hconc : StrictConcaveOn ℝ (Set.Icc (1 : ℝ) ((6 : ℕ) - 1)) (scalarBatchObj 6 τ) :=
    hconc_all τ hτ_pos hτ_lt
  obtain ⟨d_vec, hpos, hsum, hmin⟩ := exists_positive_partition_minimizer_six_two_four τ
  have hlow := strictConcave_sum_minimizer_imp_low_entropy_dims
    (by decide : 2 ≤ 2) (by decide : 4 ≤ 6 - 2) hconc hpos hsum hmin
  exact ⟨τ, d_vec, hτ_pos, by decide, by decide, hconc, hpos, hsum, hmin, hlow⟩

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness for
`strictConvex_sum_minimizer_imp_high_entropy_dims` in $(n, l, d) = (6, 2, 4)$ at high temperature
$\tau = \tau_+(6) + 1 > 0$. -/
theorem exists_strictConvex_sum_minimizer_witness :
    ∃ (τ : ℝ) (d_vec : Fin 2 → ℕ),
      0 < τ ∧
      2 ≤ 2 ∧
      4 ≤ 6 - 2 ∧
      StrictConvexOn ℝ (Set.Icc (1 : ℝ) ((6 : ℕ) - 1)) (scalarBatchObj 6 τ) ∧
      (∀ i : Fin 2, 1 ≤ d_vec i) ∧
      ∑ i : Fin 2, d_vec i = 4 ∧
      (∀ d' : Fin 2 → ℕ, (∀ i : Fin 2, 1 ≤ d' i) → ∑ i : Fin 2, d' i = 4 →
        ∑ i : Fin 2, scalarBatchObj 6 τ (d_vec i) ≤
          ∑ i : Fin 2, scalarBatchObj 6 τ (d' i)) ∧
      (∃ q : ℕ, 1 ≤ q ∧ ∀ i : Fin 2, d_vec i = q ∨ d_vec i = q + 1) := by
  obtain ⟨_, τ_plus, hτ_minus_pos, hτ_lt, _, hconv_all⟩ :=
    scalarBatchObj_strictConcave_strictConvex (by decide : 1 < 6)
  let τ : ℝ := τ_plus + 1
  have hτ_pos : 0 < τ := by linarith
  have hτ_gt : τ_plus < τ := by linarith
  have hconv : StrictConvexOn ℝ (Set.Icc (1 : ℝ) ((6 : ℕ) - 1)) (scalarBatchObj 6 τ) :=
    hconv_all τ hτ_gt
  obtain ⟨d_vec, hpos, hsum, hmin⟩ := exists_positive_partition_minimizer_six_two_four τ
  have hhigh := strictConvex_sum_minimizer_imp_high_entropy_dims
    (by decide : 2 ≤ 2) (by decide : 4 ≤ 6 - 2) hconv hpos hsum hmin
  exact ⟨τ, d_vec, hτ_pos, by decide, by decide, hconv, hpos, hsum, hmin, hhigh⟩

end

end Papers.arxiv_2603_20587

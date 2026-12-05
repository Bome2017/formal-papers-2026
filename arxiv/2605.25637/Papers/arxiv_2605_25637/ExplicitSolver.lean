module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2605_25637.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Explicit Polyharmonic Solver, Vandermonde Matrix, and Derivative Formulas

This module formalizes the explicit linear polyharmonic solver, Vandermonde matrix inversion, and
integral formulas for `1 / μ`.

## Main declarations

* `Papers.arxiv_2605_25637.cauchyKernelIntegral`: Cauchy repeated integral of order `n` on
  `[0, x]`.
* `Papers.arxiv_2605_25637.polyBasis` and `Papers.arxiv_2605_25637.polyharmonicMatrix`:
  monomial basis `x^n / n!` and `k × k` Vandermonde-type matrix `A_{mj} = (k + m)! / (k + m - j)!`,
  proved invertible (`det_polyharmonicMatrix_ne_zero`).
* `Papers.arxiv_2605_25637.explicitBVPSolution`,
  `Papers.arxiv_2605_25637.isPolyharmonicBVP_explicitBVPSolution`, and
  `Papers.arxiv_2605_25637.isPolyharmonicBVP_unique`: explicit existence and uniqueness for
  `IsPolyharmonicBVP`.
* `Papers.arxiv_2605_25637.isPolyharmonicBVP_iteratedDeriv_k`,
  `Papers.arxiv_2605_25637.polyharmonicMatrix_mulVec_init_eq_mu_mul`,
  `Papers.arxiv_2605_25637.init_eq_mu_mul_inv_polyharmonicMatrix_mulVec`,
  `Papers.arxiv_2605_25637.inv_mu_explicit_eq`, `inv_mu_k1_eq`, and `inv_mu_k2_eq`:
  explicit `u^{(k)}` representation, boundary matrix system `A u = μ b`, and `1 / μ` formulas.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1, `\eqref{u_k}` (lines 153–158), `A u = μ b` and Vandermonde invertibility
    (lines 160–173), general `1 / μ` formula (lines 176–183), and `k = 1, 2` specializations
    (lines 187–214).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff ENNReal Matrix

private lemma zero_le_one_s : (0 : ℝ) ≤ 1 := zero_le_one

private lemma zero_mem_uIcc_s : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_s]
  exact left_mem_Icc.mpr zero_le_one_s

private lemma mem_uIcc_s {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_s]
  exact hx

/-! ### Uniform derivative bound in `H^k_0(0, 1)` -/

/-- For `u ∈ H^k_0(0, 1)`, `j < k`, and `x ∈ [0, 1]`,
`|u^{(j)}(x)| ≤ (∫_0^1 (u^{(k)}(t))^2 dt)^{1/2}`. -/
theorem abs_iteratedDerivWithin_le_sqrt_integral_sq {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    ∀ j < k, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin j u (Icc (0 : ℝ) 1) x| ≤
        Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) := by
  have hbase : ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin (k - 1) u (Icc (0 : ℝ) 1) x| ≤
        Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) := by
    intro x hx
    have hk1 : 1 ≤ k := hu.hk
    have hk_pred : k - 1 < k := by omega
    rw [hu.integral_iteratedDeriv (k - 1) hk_pred x hx, show k - 1 + 1 = k by omega]
    have hsq_int := hu.intervalIntegrable_top_sq
    have hsq_x := hsq_int.mono_set (uIcc_subset_uIcc zero_mem_uIcc_s (mem_uIcc_s hx))
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq
      (g := fun t => |iteratedDerivWithin k u (Icc (0 : ℝ) 1) t|)
      hx.1 (by simpa only [sq_abs] using hsq_x)
    have hmono :
        ∫ t in (0 : ℝ)..x, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2 ≤
          ∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsq_int
    calc
      |∫ t in (0 : ℝ)..x, iteratedDerivWithin k u (Icc (0 : ℝ) 1) t|
        ≤ ∫ t in (0 : ℝ)..x, |iteratedDerivWithin k u (Icc (0 : ℝ) 1) t| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ Real.sqrt (x - 0) * Real.sqrt
            (∫ t in (0 : ℝ)..x, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) := by
          simpa only [sq_abs] using hcs
      _ ≤ 1 * Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) :=
          mul_le_mul (by rw [sub_zero]; exact Real.sqrt_le_one.mpr hx.2)
            (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _) zero_le_one
      _ = _ := one_mul _
  intro j hj
  induction hd : (k - 1 - j) generalizing j with
  | zero =>
    have hjk : j = k - 1 := by omega
    subst hjk
    exact hbase
  | succ r ih =>
    intro x hx
    have hj1 : j + 1 < k := by omega
    have h_ih := ih (j + 1) hj1 (by omega)
    rw [hu.integral_iteratedDeriv j hj x hx]
    have h_int_next := hu.intervalIntegrable_iteratedDeriv (Nat.succ_le_of_lt hj)
    have h_int_x := h_int_next.mono_set (uIcc_subset_uIcc zero_mem_uIcc_s (mem_uIcc_s hx))
    have hsqrt_nn :
        0 ≤ Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) :=
      Real.sqrt_nonneg _
    calc
      |∫ t in (0 : ℝ)..x, iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) t|
        ≤ ∫ t in (0 : ℝ)..x, |iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) t| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ _t in (0 : ℝ)..x,
            Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) := by
          refine intervalIntegral.integral_mono_on hx.1 h_int_x.abs intervalIntegrable_const ?_
          intro t ht
          exact h_ih t ⟨ht.1, ht.2.trans hx.2⟩
      _ = (x - 0) *
            Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 1 * Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [hx.2]) hsqrt_nn
      _ = _ := one_mul _

/-! ### Cauchy repeated integral -/

/-- Cauchy kernel integral `∫_0^x ((x - t)^n / n!) f(t) dt`. -/
noncomputable def cauchyKernelIntegral (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, ((x - t) ^ n / (n.factorial : ℝ)) * f t

/-- Vanishing of the Cauchy kernel integral at the left endpoint `x = 0`. -/
@[simp]
theorem cauchyKernelIntegral_zero (f : ℝ → ℝ) (n : ℕ) :
    cauchyKernelIntegral f n 0 = 0 := by
  simp [cauchyKernelIntegral]

/-- At order `n = 0`, `cauchyKernelIntegral f 0 x` is the plain integral `∫ t in 0..x, f t`. -/
theorem cauchyKernelIntegral_zero_order (f : ℝ → ℝ) (x : ℝ) :
    cauchyKernelIntegral f 0 x = ∫ t in (0 : ℝ)..x, f t := by
  simp [cauchyKernelIntegral]

/-- Scalar homogeneity of `cauchyKernelIntegral`. -/
theorem cauchyKernelIntegral_const_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    cauchyKernelIntegral (fun t => c * f t) n x = c * cauchyKernelIntegral f n x := by
  simp only [cauchyKernelIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

private lemma cauchyKernelIntegral_integrableOn {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (n : ℕ) {x : ℝ} (_hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => ((x - t) ^ n / (n.factorial : ℝ)) * f t) volume 0 1 := by
  have hf_int : IntegrableOn f (Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one_s).mp hf
  have hcont : ContinuousOn (fun t : ℝ => (x - t) ^ n / (n.factorial : ℝ)) (Icc (0 : ℝ) 1) := by
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one_s]
  exact hf_int.continuousOn_mul hcont isCompact_Icc

/-- Iterated integral recursion `cauchyKernelIntegral f (n + 1) x = ∫ s in 0..x, C_n f s`
for `f ∈ L^1(0, 1)` and `x ∈ [0, 1]`. -/
theorem cauchyKernelIntegral_succ_eq_integral {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cauchyKernelIntegral f (n + 1) x = ∫ s in (0 : ℝ)..x, cauchyKernelIntegral f n s := by
  let F : ℝ → ℝ → ℝ := fun s t =>
    if t ≤ s then ((s - t) ^ n / (n.factorial : ℝ)) * f t else 0
  have h_inner_s : ∀ s ∈ Icc (0 : ℝ) x,
      cauchyKernelIntegral f n s = ∫ t in (0 : ℝ)..x, F s t := by
    intro s hs
    have h_F_int1 : IntervalIntegrable (F s) volume 0 s := by
      have h1 := (cauchyKernelIntegral_integrableOn hf n
        ⟨hs.1, hs.2.trans hx.2⟩).mono_set (uIcc_subset_uIcc zero_mem_uIcc_s
        (mem_uIcc_s ⟨hs.1, hs.2.trans hx.2⟩))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp h1).congr_fun
          (fun t ht => by simp [F, ht.2]) measurableSet_Ioc)
    have h_F_int2 : IntervalIntegrable (F s) volume s x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mpr
        ((integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioc s x) volume).congr_fun
          (fun t ht => by simp [F, ht.1]) measurableSet_Ioc)
    rw [← intervalIntegral.integral_add_adjacent_intervals h_F_int1 h_F_int2]
    have hleft : ∫ t in (0 : ℝ)..s, F s t = cauchyKernelIntegral f n s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le hs.1] at ht
      simp [F, ht.2]
    have hright : ∫ t in s..x, F s t = 0 := by
      have hz : ∫ t in s..x, F s t = ∫ _t in s..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [uIoc_of_le hs.2] at ht
        simp [F, ht.1]
      rw [hz, intervalIntegral.integral_zero]
    rw [hleft, hright, add_zero]
  have hL : (∫ s in (0 : ℝ)..x, cauchyKernelIntegral f n s) =
      ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..x, F s t :=
    intervalIntegral.integral_congr fun s hs => h_inner_s s (uIcc_of_le hx.1 ▸ hs)
  have hfx_int : Integrable f (volume.restrict (uIoc (0 : ℝ) x)) := by
    have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp
      (hf.mono_set (uIcc_subset_uIcc zero_mem_uIcc_s (mem_uIcc_s hx)))
    rw [uIoc_of_le hx.1]
    exact hm
  have hfin : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) x)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, uIoc_of_le hx.1, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
  have hprod_f : Integrable (fun z : ℝ × ℝ => f z.2)
      ((volume.restrict (uIoc (0 : ℝ) x)).prod (volume.restrict (uIoc (0 : ℝ) x))) :=
    hfx_int.comp_snd (volume.restrict (uIoc (0 : ℝ) x))
  have hker_meas : Measurable (fun z : ℝ × ℝ =>
      if z.2 ≤ z.1 then (z.1 - z.2) ^ n / (n.factorial : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (((measurable_fst.sub measurable_snd).pow_const n).div_const _) measurable_const
  have hker_bdd : ∀ᵐ z ∂((volume.restrict (uIoc (0 : ℝ) x)).prod
      (volume.restrict (uIoc (0 : ℝ) x))),
      ‖if z.2 ≤ z.1 then (z.1 - z.2) ^ n / (n.factorial : ℝ) else 0‖ ≤
        x ^ n / (n.factorial : ℝ) := by
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_uIoc)]
    refine Filter.Eventually.of_forall fun z hz => ?_
    rw [mem_prod, uIoc_of_le hx.1] at hz
    by_cases hle : z.2 ≤ z.1
    · simp only [hle, ↓reduceIte, Real.norm_of_nonneg (div_nonneg
        (pow_nonneg (sub_nonneg.mpr hle) n) (Nat.cast_nonneg _))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hle)
        (by linarith [hz.1.2, hz.2.1]) n) (Nat.cast_nonneg _)
    · simp only [hle, ↓reduceIte, norm_zero]
      exact div_nonneg (pow_nonneg hx.1 n) (Nat.cast_nonneg _)
  have hF_int : IntegrableOn F.uncurry (uIoc (0 : ℝ) x ×ˢ uIoc (0 : ℝ) x) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine (hprod_f.bdd_mul hker_meas.aestronglyMeasurable hker_bdd).congr
      (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.uncurry, F]
    split_ifs <;> ring
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int
  have hR : (∫ t in (0 : ℝ)..x, ∫ s in (0 : ℝ)..x, F s t) =
      cauchyKernelIntegral f (n + 1) x := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1] at ht
    have h1 : IntervalIntegrable (fun s => F s t) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        ((integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioc 0 t) volume).congr ?_)
      filter_upwards [ae_restrict_of_ae (volume.ae_ne t),
        ae_restrict_mem measurableSet_Ioc] with s hst hs
      simp [F, not_le.mpr (lt_of_le_of_ne hs.2 hst)]
    have h2 : IntervalIntegrable (fun s => F s t) volume t x := by
      have hc : ContinuousOn (fun s => ((s - t) ^ n / (n.factorial : ℝ)) * f t) (uIcc t x) := by
        fun_prop
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp
        (hc.intervalIntegrable (μ := volume))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
        (hi.congr_fun (fun s hs => by simp [F, hs.1.le]) measurableSet_Ioc)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hzero : ∫ s in (0 : ℝ)..t, F s t = 0 := by
      have hz : ∫ s in (0 : ℝ)..t, F s t = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [volume.ae_ne t] with s hst hs
        rw [uIoc_of_le ht.1] at hs
        have hlt : ¬ (t ≤ s) := not_le.mpr (lt_of_le_of_ne hs.2 hst)
        simp [F, hlt]
      rw [hz, intervalIntegral.integral_zero]
    have hmain : ∫ s in t..x, F s t = ((x - t) ^ (n + 1) / ((n + 1).factorial : ℝ)) * f t := by
      have heq : ∫ s in t..x, F s t =
          ∫ s in t..x, ((s - t) ^ n / (n.factorial : ℝ)) * f t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [uIoc_of_le ht.2] at hs
        simp [F, hs.1.le]
      rw [heq, intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_right (fun s => s ^ n) t, sub_self, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
      push_cast
      have hne : (n.factorial : ℝ) ≠ 0 := by positivity
      have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne, hne1]
    rw [hzero, zero_add, hmain]
  rw [hL, hswap, hR]

/-- Continuity of `cauchyKernelIntegral f n` on `[0, 1]` for `f ∈ L^1(0, 1)`. -/
theorem cauchyKernelIntegral_continuousOn {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (n : ℕ) :
    ContinuousOn (cauchyKernelIntegral f n) (Icc (0 : ℝ) 1) := by
  induction n with
  | zero =>
    have hc := intervalIntegral.continuousOn_primitive_interval' hf zero_mem_uIcc_s
    rw [uIcc_of_le zero_le_one_s] at hc
    exact hc.congr fun x _ => cauchyKernelIntegral_zero_order f x
  | succ n ih =>
    have hint : IntervalIntegrable (cauchyKernelIntegral f n) volume 0 1 :=
      ih.intervalIntegrable_of_Icc zero_le_one_s
    have hc := intervalIntegral.continuousOn_primitive_interval' hint zero_mem_uIcc_s
    rw [uIcc_of_le zero_le_one_s] at hc
    exact hc.congr fun x hx => cauchyKernelIntegral_succ_eq_integral hf n hx

/-- Derivative within `[0, 1]` of `cauchyKernelIntegral f (n + 1)` equals
`cauchyKernelIntegral f n`. -/
theorem cauchyKernelIntegral_hasDerivWithinAt {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (cauchyKernelIntegral f (n + 1)) (cauchyKernelIntegral f n x)
      (Icc (0 : ℝ) 1) x := by
  have hcont := cauchyKernelIntegral_continuousOn hf n
  have hint : IntervalIntegrable (cauchyKernelIntegral f n) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one_s
  have hmeas : StronglyMeasurableAtFilter (cauchyKernelIntegral f n) (𝓝[Icc (0 : ℝ) 1] x) volume :=
    ⟨Icc (0 : ℝ) 1, self_mem_nhdsWithin, hcont.aestronglyMeasurable measurableSet_Icc⟩
  have hfact : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  have hd : HasDerivWithinAt (fun y => ∫ s in (0 : ℝ)..y, cauchyKernelIntegral f n s)
      (cauchyKernelIntegral f n x) (Icc (0 : ℝ) 1) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hint.mono_set (uIcc_subset_uIcc zero_mem_uIcc_s (mem_uIcc_s hx))) hmeas (hcont x hx)
  exact hd.congr (fun y hy => cauchyKernelIntegral_succ_eq_integral hf n hy)
    (cauchyKernelIntegral_succ_eq_integral hf n hx)

/-- `C^n([0, 1])` regularity and iterated derivatives within `[0, 1]` of
`cauchyKernelIntegral f n` for `f ∈ L^1(0, 1)`. -/
theorem cauchyKernelIntegral_contDiffOn_and_iteratedDerivWithin {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (n : ℕ) :
    ContDiffOn ℝ n (cauchyKernelIntegral f n) (Icc (0 : ℝ) 1) ∧
      ∀ j ≤ n, EqOn (iteratedDerivWithin j (cauchyKernelIntegral f n) (Icc (0 : ℝ) 1))
        (cauchyKernelIntegral f (n - j)) (Icc (0 : ℝ) 1) := by
  induction n with
  | zero =>
    refine ⟨?_, fun j hj x _ => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact cauchyKernelIntegral_continuousOn hf 0
    · obtain rfl : j = 0 := by omega
      simp
  | succ n ih =>
    have h_deriv_eq : EqOn (derivWithin (cauchyKernelIntegral f (n + 1)) (Icc (0 : ℝ) 1))
        (cauchyKernelIntegral f n) (Icc (0 : ℝ) 1) := fun x hx =>
      (cauchyKernelIntegral_hasDerivWithinAt hf n hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
    have hcd1 : ContDiffOn ℝ 1 (cauchyKernelIntegral f (n + 1)) (Icc (0 : ℝ) 1) := by
      rw [contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one]
      exact ⟨fun x hx => (cauchyKernelIntegral_hasDerivWithinAt hf n hx).differentiableWithinAt,
        (cauchyKernelIntegral_continuousOn hf n).congr h_deriv_eq⟩
    have hcd : ContDiffOn ℝ (n + 1 : ℕ) (cauchyKernelIntegral f (n + 1)) (Icc (0 : ℝ) 1) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one]
      exact ⟨hcd1.differentiableOn one_ne_zero, fun h => absurd h (by simp), ih.1.congr h_deriv_eq⟩
    refine ⟨hcd, fun j hj x hx => ?_⟩
    cases j with
    | zero => simp
    | succ r =>
      have hr : r ≤ n := Nat.le_of_succ_le_succ hj
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr h_deriv_eq hx]
      simpa only [Nat.succ_sub_succ] using ih.2 r hr hx

/-! ### Polynomial basis and Vandermonde matrix -/

/-- Normalized monomial basis function `x^n / n!`. -/
noncomputable def polyBasis (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n / (n.factorial : ℝ)

/-- Iterated derivative within `[0, 1]` of `polyBasis n` is `polyBasis (n - j)` for `j ≤ n` and
`0` otherwise. -/
theorem iteratedDerivWithin_polyBasis (n j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin j (polyBasis n) (Icc (0 : ℝ) 1) x =
      if j ≤ n then polyBasis (n - j) x else 0 := by
  have heq : polyBasis n = (1 / (n.factorial : ℝ)) • (fun t : ℝ => t ^ n) := by
    ext t
    simp [polyBasis, smul_eq_mul, div_eq_inv_mul]
  rw [heq, iteratedDerivWithin_const_smul_field, iteratedDerivWithin_pow (𝕜 := ℝ) hx
    uniqueDiffOn_Icc_zero_one n j, smul_eq_mul]
  by_cases hjn : j ≤ n
  · simp only [hjn, ↓reduceIte, polyBasis]
    have hfac_cast : ((n - j).factorial : ℝ) * (n.descFactorial j : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hjn
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hfac_sub_ne : ((n - j).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac_ne, hfac_sub_ne]
    rw [mul_comm ((n - j).factorial : ℝ) _] at hfac_cast
    linear_combination x ^ (n - j) * hfac_cast
  · simp only [hjn, ↓reduceIte, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_le hjn),
      Nat.cast_zero, zero_mul, mul_zero]

/-- The `k × k` Vandermonde-type boundary matrix `A_{mj} = (k + m)! / (k + m - j)!`. -/
def polyharmonicMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun m j => ((k + (m : ℕ)).descFactorial (j : ℕ) : ℝ)

/-- Factorial-ratio form of the entries `polyharmonicMatrix k m j = (k + m)! / (k + m - j)!`. -/
theorem polyharmonicMatrix_apply_eq_factorial_div (k : ℕ) (m j : Fin k) :
    polyharmonicMatrix k m j =
      ((k + (m : ℕ)).factorial : ℝ) / ((k + (m : ℕ) - (j : ℕ)).factorial : ℝ) := by
  have hle : (j : ℕ) ≤ k + (m : ℕ) := by omega
  have hfac : ((k + (m : ℕ) - (j : ℕ)).factorial : ℝ) *
      ((k + (m : ℕ)).descFactorial (j : ℕ) : ℝ) = ((k + (m : ℕ)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hle
  have hne : ((k + (m : ℕ) - (j : ℕ)).factorial : ℝ) ≠ 0 := by positivity
  dsimp only [polyharmonicMatrix, Matrix.of_apply]
  exact eq_div_of_mul_eq hne (by linarith)

/-- `polyharmonicMatrix k` has nonzero determinant for every `k : ℕ`. -/
theorem det_polyharmonicMatrix_ne_zero (k : ℕ) : (polyharmonicMatrix k).det ≠ 0 := by
  let v : Fin k → ℝ := fun m => ((k + (m : ℕ) : ℕ) : ℝ)
  let p : Fin k → Polynomial ℝ := fun j => descPochhammer ℝ (j : ℕ)
  have h_eq : polyharmonicMatrix k = Matrix.of (fun m j => (p j).eval (v m)) := by
    ext m j
    dsimp only [polyharmonicMatrix, Matrix.of_apply, p, v]
    rw [descPochhammer_eval_eq_descFactorial]
  rw [h_eq, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v p
    (fun j => descPochhammer_natDegree ℝ (j : ℕ))
    (fun j => monic_descPochhammer ℝ (j : ℕ)), Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hval : k + (i : ℕ) = k + (j : ℕ) := Nat.cast_injective hij
  exact Fin.ext (by omega)

/-- Invertibility unit witness for `(polyharmonicMatrix k).det`. -/
theorem isUnit_det_polyharmonicMatrix (k : ℕ) : IsUnit (polyharmonicMatrix k).det :=
  (det_polyharmonicMatrix_ne_zero k).isUnit

/-! ### Explicit BVP solver, existence, and uniqueness -/

/-- Right-hand side vector `b_m = (-1)^{k+1} ∫_0^1 (1 - t)^{k + m} f(t) dt`. -/
noncomputable def polyharmonicBVPRHS (k : ℕ) (f : ℝ → ℝ) : Fin k → ℝ :=
  fun m => (-1 : ℝ) ^ (k + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + (m : ℕ)) * f t

/-- Initial derivative coefficients `c_j = u^{(2k - 1 - j)}(0)` obtained by solving `A c = b`. -/
noncomputable def polyharmonicInitCoeffs (k : ℕ) (f : ℝ → ℝ) : Fin k → ℝ :=
  (polyharmonicMatrix k)⁻¹ *ᵥ polyharmonicBVPRHS k f

/-- Explicit solution `w(x)` to `(-1)^k w^{(2k)} = f` with `dirichletBC k w`. -/
noncomputable def explicitBVPSolution (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin k, polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ)) x) +
    (-1 : ℝ) ^ k * cauchyKernelIntegral f (2 * k - 1) x

/-- The initial coefficients `polyharmonicInitCoeffs k f` satisfy
`polyharmonicMatrix k *ᵥ polyharmonicInitCoeffs k f = polyharmonicBVPRHS k f`. -/
theorem polyharmonicMatrix_mulVec_initCoeffs (k : ℕ) (f : ℝ → ℝ) :
    polyharmonicMatrix k *ᵥ polyharmonicInitCoeffs k f = polyharmonicBVPRHS k f := by
  dsimp only [polyharmonicInitCoeffs]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_polyharmonicMatrix k),
    Matrix.one_mulVec]

private lemma explicitBVPSolution_iteratedDerivWithin_eq {k : ℕ} (_hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {r : ℕ} (hr : r ≤ 2 * k - 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin r (explicitBVPSolution k f) (Icc (0 : ℝ) 1) x =
      (∑ j : Fin k, if r ≤ 2 * k - 1 - (j : ℕ) then
          polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ) - r) x else 0) +
        (-1 : ℝ) ^ k * cauchyKernelIntegral f (2 * k - 1 - r) x := by
  let P : ℝ → ℝ := fun y =>
    ∑ j : Fin k, polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ)) y
  let Q : ℝ → ℝ := fun y => (-1 : ℝ) ^ k * cauchyKernelIntegral f (2 * k - 1) y
  have hP_cd : ContDiffOn ℝ (2 * k - 1 : ℕ) P (Icc (0 : ℝ) 1) :=
    (ContDiff.sum fun j _ =>
      contDiff_const.mul ((contDiff_id.pow _).div_const _)).contDiffOn.of_le le_top
  have hQ_cd_base := cauchyKernelIntegral_contDiffOn_and_iteratedDerivWithin hf (2 * k - 1)
  have hQ_cd : ContDiffOn ℝ (2 * k - 1 : ℕ) Q (Icc (0 : ℝ) 1) :=
    hQ_cd_base.1.const_smul ((-1 : ℝ) ^ k)
  have heq : explicitBVPSolution k f = P + Q := funext fun _ => rfl
  rw [heq, iteratedDerivWithin_Icc_add hr hP_cd hQ_cd hx]
  have hP_deriv : iteratedDerivWithin r P (Icc (0 : ℝ) 1) x =
      ∑ j : Fin k, if r ≤ 2 * k - 1 - (j : ℕ) then
        polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ) - r) x else 0 := by
    have hf_sum : (P : ℝ → ℝ) =
        ∑ j : Fin k, fun y => polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ)) y := by
      ext y
      simp [P]
    have hcd_j : ∀ j : Fin k, ContDiff ℝ (2 * k - 1 : ℕ)
        (fun y => polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ)) y) := fun j => by
      unfold polyBasis
      fun_prop
    rw [hf_sum, iteratedDerivWithin_sum hx uniqueDiffOn_Icc_zero_one
      (fun j _ => (hcd_j j).contDiffAt.contDiffWithinAt.of_le (by exact_mod_cast hr))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change iteratedDerivWithin r ((polyharmonicInitCoeffs k f j) •
      polyBasis (2 * k - 1 - (j : ℕ))) (Icc (0 : ℝ) 1) x = _
    rw [iteratedDerivWithin_const_smul_field, iteratedDerivWithin_polyBasis _ _ hx, smul_eq_mul]
    split_ifs <;> simp
  have hQ_deriv : iteratedDerivWithin r Q (Icc (0 : ℝ) 1) x =
      (-1 : ℝ) ^ k * cauchyKernelIntegral f (2 * k - 1 - r) x := by
    have hsm : Q = ((-1 : ℝ) ^ k) • cauchyKernelIntegral f (2 * k - 1) := by
      ext y
      simp [Q, smul_eq_mul]
    rw [hsm, iteratedDerivWithin_const_smul_field, hQ_cd_base.2 r hr hx, smul_eq_mul]
  rw [hP_deriv, hQ_deriv]

/-- The explicit solution satisfies `IsPolyharmonicBVP k (explicitBVPSolution k f) f`. -/
theorem isPolyharmonicBVP_explicitBVPSolution {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    IsPolyharmonicBVP k (explicitBVPSolution k f) f := by
  have hQ_base := cauchyKernelIntegral_contDiffOn_and_iteratedDerivWithin hf (2 * k - 1)
  have hP_cd : ContDiffOn ℝ (2 * k - 1 : ℕ)
      (fun y => ∑ j : Fin k, polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ)) y)
      (Icc (0 : ℝ) 1) :=
    (ContDiff.sum fun j _ =>
      contDiff_const.mul ((contDiff_id.pow _).div_const _)).contDiffOn.of_le le_top
  have hcd : ContDiffOn ℝ (2 * k - 1 : ℕ) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) :=
    hP_cd.add (hQ_base.1.const_smul ((-1 : ℝ) ^ k))
  let c₀ : ℝ := polyharmonicInitCoeffs k f ⟨0, hk⟩
  have htop_eq : EqOn (iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1))
      (fun x => c₀ + (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..x, f t) (Icc (0 : ℝ) 1) := by
    intro x hx
    rw [explicitBVPSolution_iteratedDerivWithin_eq hk hf le_rfl hx, Nat.sub_self,
      cauchyKernelIntegral_zero_order]
    have hsing : ∀ j : Fin k, (if 2 * k - 1 ≤ 2 * k - 1 - (j : ℕ) then
        polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ) - (2 * k - 1)) x else 0) =
        if j = ⟨0, hk⟩ then c₀ else 0 := fun j => by
      by_cases hj0 : (j : ℕ) = 0
      · have hj_eq : j = ⟨0, hk⟩ := Fin.ext hj0
        simp [hj_eq, polyBasis, c₀]
      · have hj_ne : j ≠ ⟨0, hk⟩ := fun h => hj0 (congrArg Fin.val h)
        have hnot : ¬ (2 * k - 1 ≤ 2 * k - 1 - (j : ℕ)) := by omega
        simp [hj_ne, hnot]
    simp only [hsing, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hf_neg : IntervalIntegrable (fun t => (-1 : ℝ) ^ k * f t) volume 0 1 := hf.const_mul _
  have hac_base := hf_neg.absolutelyContinuousOnInterval_intervalIntegral zero_mem_uIcc_s
  have hac_top : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1)) 0 1 := by
    rw [absolutelyContinuousOnInterval_iff] at hac_base ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hac_base ε hε
    refine ⟨δ, hδ, fun E hE => ?_⟩
    have h_congr : ∑ i ∈ Finset.range E.1,
        dist (iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) (E.2 i).1)
          (iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) (E.2 i).2) =
        ∑ i ∈ Finset.range E.1,
          dist (∫ v in (0 : ℝ)..(E.2 i).1, (-1 : ℝ) ^ k * f v)
            (∫ v in (0 : ℝ)..(E.2 i).2, (-1 : ℝ) ^ k * f v) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hE_sub := hE.1 i hi
      rw [uIcc_of_le zero_le_one_s] at hE_sub
      rw [htop_eq hE_sub.1, htop_eq hE_sub.2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp only [Real.dist_eq, add_sub_add_left_eq_sub]
    rw [h_congr]
    exact hbound E hE
  have hae_deriv : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1))
        (iteratedDerivWithin (2 * k) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) x) x := by
    filter_upwards [hf_neg.ae_hasDerivAt_integral, volume.ae_ne 1] with x hdx hx1 hxmem
    have hmem_uIcc : x ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hxmem
    rw [uIoc_of_le zero_le_one_s] at hxmem
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hx1⟩
    have hprim := (hdx hmem_uIcc 0 zero_mem_uIcc_s).const_add c₀
    have h_nhds : (fun y => c₀ + ∫ t in (0 : ℝ)..y, (-1 : ℝ) ^ k * f t) =ᶠ[𝓝 x]
        iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) := by
      refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_oo.1 hx_oo.2) fun y hy => ?_
      rw [htop_eq (Ioo_subset_Icc_self hy), intervalIntegral.integral_const_mul]
    have hdw : HasDerivWithinAt
        (iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1))
        ((-1 : ℝ) ^ k * f x) (Icc (0 : ℝ) 1) x :=
      (hprim.congr_of_eventuallyEq h_nhds.symm).hasDerivWithinAt
    have h_succ : iteratedDerivWithin (2 * k) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) x =
        derivWithin (iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1))
          (Icc (0 : ℝ) 1) x := by
      have h2k : 2 * k = (2 * k - 1).succ := by omega
      conv_lhs => rw [h2k, iteratedDerivWithin_succ]
    rw [h_succ, hdw.derivWithin (uniqueDiffOn_Icc_zero_one x (Ioo_subset_Icc_self hx_oo))]
    exact hprim.congr_of_eventuallyEq h_nhds.symm
  have hode : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 →
      (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) x =
        f x := by
    filter_upwards [hf_neg.ae_hasDerivAt_integral, volume.ae_ne 1] with x hdx hx1 hx_oo
    have hx_uoc : x ∈ uIoc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one_s]
      exact ⟨hx_oo.1, hx_oo.2.le⟩
    have hprim := (hdx (uIoc_subset_uIcc hx_uoc) 0 zero_mem_uIcc_s).const_add c₀
    have h_nhds : (fun y => c₀ + ∫ t in (0 : ℝ)..y, (-1 : ℝ) ^ k * f t) =ᶠ[𝓝 x]
        iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) := by
      refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_oo.1 hx_oo.2) fun y hy => ?_
      rw [htop_eq (Ioo_subset_Icc_self hy), intervalIntegral.integral_const_mul]
    have hdw : HasDerivWithinAt
        (iteratedDerivWithin (2 * k - 1) (explicitBVPSolution k f) (Icc (0 : ℝ) 1))
        ((-1 : ℝ) ^ k * f x) (Icc (0 : ℝ) 1) x :=
      (hprim.congr_of_eventuallyEq h_nhds.symm).hasDerivWithinAt
    have hval : iteratedDerivWithin (2 * k) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) x =
        (-1 : ℝ) ^ k * f x := by
      have h2k : 2 * k = (2 * k - 1).succ := by omega
      conv_lhs => rw [h2k, iteratedDerivWithin_succ]
      exact hdw.derivWithin (uniqueDiffOn_Icc_zero_one x (Ioo_subset_Icc_self hx_oo))
    rw [hval, ← mul_assoc, ← mul_pow]
    norm_num
  have hbc : dirichletBC k (explicitBVPSolution k f) := fun r hr => by
    have hr_le : r ≤ 2 * k - 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [explicitBVPSolution_iteratedDerivWithin_eq hk hf hr_le (left_mem_Icc.mpr zero_le_one_s),
        cauchyKernelIntegral_zero, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hpos : 0 < 2 * k - 1 - (j : ℕ) - r := by omega
      have hle : r ≤ 2 * k - 1 - (j : ℕ) := by omega
      simp [hle, polyBasis, zero_pow hpos.ne']
    · let m : Fin k := ⟨k - 1 - r, by omega⟩
      have hmul := congrFun (polyharmonicMatrix_mulVec_initCoeffs k f) m
      rw [Matrix.mulVec_apply_eq_sum] at hmul
      rw [explicitBVPSolution_iteratedDerivWithin_eq hk hf hr_le (right_mem_Icc.mpr zero_le_one_s)]
      have h_sub_order : 2 * k - 1 - r = k + (m : ℕ) := by dsimp [m]; omega
      have h_term : ∀ j : Fin k, (if r ≤ 2 * k - 1 - (j : ℕ) then
          polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ) - r) 1 else 0) =
          polyharmonicInitCoeffs k f j * ((k + (m : ℕ) - (j : ℕ)).factorial : ℝ)⁻¹ := fun j => by
        have hjr : r ≤ 2 * k - 1 - (j : ℕ) := by omega
        have hord : 2 * k - 1 - (j : ℕ) - r = k + (m : ℕ) - (j : ℕ) := by dsimp [m]; omega
        simp [hjr, polyBasis, hord]
      simp_rw [h_term, h_sub_order]
      have h_ker_one : cauchyKernelIntegral f (k + (m : ℕ)) 1 =
          ((k + (m : ℕ)).factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + (m : ℕ)) * f t := by
        simp only [cauchyKernelIntegral, div_eq_inv_mul, mul_assoc,
          intervalIntegral.integral_const_mul]
      have h_fac_ne : ((k + (m : ℕ)).factorial : ℝ) ≠ 0 := by positivity
      have hsum_scaled : ((k + (m : ℕ)).factorial : ℝ) *
          (∑ j : Fin k, polyharmonicInitCoeffs k f j *
            ((k + (m : ℕ) - (j : ℕ)).factorial : ℝ)⁻¹) =
          polyharmonicBVPRHS k f m := by
        rw [Finset.mul_sum]
        calc
          ∑ j : Fin k, ((k + (m : ℕ)).factorial : ℝ) *
              (polyharmonicInitCoeffs k f j * ((k + (m : ℕ) - (j : ℕ)).factorial : ℝ)⁻¹)
            = ∑ j : Fin k, polyharmonicMatrix k m j * polyharmonicInitCoeffs k f j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [polyharmonicMatrix_apply_eq_factorial_div, div_eq_mul_inv]
              ring
          _ = polyharmonicBVPRHS k f m := hmul
      have h_total_scaled : ((k + (m : ℕ)).factorial : ℝ) *
          ((∑ j : Fin k, polyharmonicInitCoeffs k f j *
            ((k + (m : ℕ) - (j : ℕ)).factorial : ℝ)⁻¹) +
          (-1 : ℝ) ^ k * (((k + (m : ℕ)).factorial : ℝ)⁻¹ *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + (m : ℕ)) * f t)) = 0 := by
        rw [mul_add, hsum_scaled]
        dsimp only [polyharmonicBVPRHS]
        have hinv : ((k + (m : ℕ)).factorial : ℝ) *
            ((-1 : ℝ) ^ k * (((k + (m : ℕ)).factorial : ℝ)⁻¹ *
              ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + (m : ℕ)) * f t)) =
            (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + (m : ℕ)) * f t := by
          field_simp [h_fac_ne]
        rw [hinv, pow_succ]
        ring
      rw [h_ker_one]
      exact (mul_eq_zero.mp h_total_scaled).resolve_left h_fac_ne
  exact ⟨hk, hf, hcd, hac_top, hae_deriv, hbc, hode⟩

/-- Initial values `(explicitBVPSolution k f)^{(2k - 1 - j)}(0)` recover
`polyharmonicInitCoeffs k f j`. -/
theorem explicitBVPSolution_iteratedDerivWithin_init {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (j : Fin k) :
    iteratedDerivWithin (2 * k - 1 - (j : ℕ)) (explicitBVPSolution k f) (Icc (0 : ℝ) 1) 0 =
      polyharmonicInitCoeffs k f j := by
  have hj_le : 2 * k - 1 - (j : ℕ) ≤ 2 * k - 1 := Nat.sub_le _ _
  rw [explicitBVPSolution_iteratedDerivWithin_eq hk hf hj_le (left_mem_Icc.mpr zero_le_one_s),
    cauchyKernelIntegral_zero, mul_zero, add_zero]
  have hsum : ∀ l : Fin k,
      (if 2 * k - 1 - (j : ℕ) ≤ 2 * k - 1 - (l : ℕ) then
        polyharmonicInitCoeffs k f l *
          polyBasis (2 * k - 1 - (l : ℕ) - (2 * k - 1 - (j : ℕ))) 0 else 0) =
      if l = j then polyharmonicInitCoeffs k f j else 0 := fun l => by
    by_cases hlj : l = j
    · subst hlj
      simp [polyBasis]
    · have hne : (l : ℕ) ≠ (j : ℕ) := fun h => hlj (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h_sub_pos : 0 < 2 * k - 1 - (l : ℕ) - (2 * k - 1 - (j : ℕ)) := by omega
        have hle : 2 * k - 1 - (j : ℕ) ≤ 2 * k - 1 - (l : ℕ) := by omega
        simp [hlj, hle, polyBasis, zero_pow h_sub_pos.ne']
      · have hnot : ¬ (2 * k - 1 - (j : ℕ) ≤ 2 * k - 1 - (l : ℕ)) := by omega
        simp [hlj, hnot]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Any `u ∈ H^k_0(0, 1)` with `∫_0^1 (u^{(k)})^2 = 0` vanishes identically on `[0, 1]`. -/
theorem eqOn_zero_of_inH1k0_integral_sq_zero {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u)
    (h0 : ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 = 0) :
    EqOn u 0 (Icc (0 : ℝ) 1) := by
  intro x hx
  have hle := abs_iteratedDerivWithin_le_sqrt_integral_sq hu 0 hu.hk x hx
  rw [h0, Real.sqrt_zero, iteratedDerivWithin_zero] at hle
  exact abs_nonpos_iff.mp hle

/-- Uniqueness of solutions to `IsPolyharmonicBVP k w f` on `[0, 1]`. -/
theorem isPolyharmonicBVP_unique {k : ℕ} {w₁ w₂ f : ℝ → ℝ}
    (hw₁ : IsPolyharmonicBVP k w₁ f) (hw₂ : IsPolyharmonicBVP k w₂ f) :
    EqOn w₁ w₂ (Icc (0 : ℝ) 1) := by
  have hk1 := hw₁.hk
  have h1 := integral_iteratedDeriv_mul_polyharmonicBVP (hw₁.inH1k0.sub hw₂.inH1k0) hw₁
  have h2 := integral_iteratedDeriv_mul_polyharmonicBVP (hw₁.inH1k0.sub hw₂.inH1k0) hw₂
  have h_sub_top :
      EqOn (iteratedDerivWithin k (w₁ - w₂) (Icc (0 : ℝ) 1))
        (fun x => iteratedDerivWithin k w₁ (Icc (0 : ℝ) 1) x -
          iteratedDerivWithin k w₂ (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) := fun x hx =>
    iteratedDerivWithin_Icc_sub (by omega : k ≤ 2 * k - 1) hw₁.contDiff hw₂.contDiff hx
  have h_prod_int₁ :
      IntervalIntegrable (fun x => iteratedDerivWithin k (w₁ - w₂) (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin k w₁ (Icc (0 : ℝ) 1) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_s]
    exact (hw₁.inH1k0.sub hw₂.inH1k0).memLp_top.integrable_mul hw₁.inH1k0.memLp_top
  have h_prod_int₂ :
      IntervalIntegrable (fun x => iteratedDerivWithin k (w₁ - w₂) (Icc (0 : ℝ) 1) x *
        iteratedDerivWithin k w₂ (Icc (0 : ℝ) 1) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_s]
    exact (hw₁.inH1k0.sub hw₂.inH1k0).memLp_top.integrable_mul hw₂.inH1k0.memLp_top
  have hsq0 :
      ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k (w₁ - w₂) (Icc (0 : ℝ) 1) x) ^ 2 = 0 := by
    have heq :
        ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k (w₁ - w₂) (Icc (0 : ℝ) 1) x) ^ 2 =
          (∫ x in (0 : ℝ)..1,
            iteratedDerivWithin k (w₁ - w₂) (Icc (0 : ℝ) 1) x *
              iteratedDerivWithin k w₁ (Icc (0 : ℝ) 1) x) -
          ∫ x in (0 : ℝ)..1,
            iteratedDerivWithin k (w₁ - w₂) (Icc (0 : ℝ) 1) x *
              iteratedDerivWithin k w₂ (Icc (0 : ℝ) 1) x := by
      rw [← intervalIntegral.integral_sub h_prod_int₁ h_prod_int₂]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [uIoc_of_le zero_le_one_s] at hx
      rw [h_sub_top ⟨hx.1.le, hx.2⟩]
      ring
    rw [heq, h1, h2, sub_self]
  intro x hx
  exact sub_eq_zero.mp (eqOn_zero_of_inH1k0_integral_sq_zero (hw₁.inH1k0.sub hw₂.inH1k0) hsq0 hx)

/-- Every strong solution of `IsPolyharmonicBVP k w f` agrees with `explicitBVPSolution k f` on
`[0, 1]`. -/
theorem isPolyharmonicBVP_eqOn_explicitBVPSolution {k : ℕ} {w f : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f) :
    EqOn w (explicitBVPSolution k f) (Icc (0 : ℝ) 1) :=
  isPolyharmonicBVP_unique hw (isPolyharmonicBVP_explicitBVPSolution hw.hk hw.f_int)

/-- Every iterated derivative of `IsPolyharmonicBVP k w f` agrees on `[0, 1]` with the
corresponding iterated derivative of `explicitBVPSolution k f`. -/
theorem isPolyharmonicBVP_iteratedDeriv_eqOn_explicit {k : ℕ} {w f : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f) (j : ℕ) :
    EqOn (iteratedDerivWithin j w (Icc (0 : ℝ) 1))
      (iteratedDerivWithin j (explicitBVPSolution k f) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  fun _ hx => iteratedDerivWithin_congr (isPolyharmonicBVP_eqOn_explicitBVPSolution hw) hx

/-! ### Explicit `u^{(k)}`, matrix system `A u = μ b`, `1/μ`, and `k = 1, 2` formulas -/

/-- Cauchy integral representation of `w^{(k)}(x)` on `[0, 1]` for any `IsPolyharmonicBVP k w f`
in terms of initial derivatives `w^{(2k - 1 - j)}(0)` (`j < k`) and `f`. -/
theorem isPolyharmonicBVP_iteratedDeriv_k {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k w (Icc (0 : ℝ) 1) x =
      (∑ j : Fin k,
          iteratedDerivWithin (2 * k - 1 - (j : ℕ)) w (Icc (0 : ℝ) 1) 0 *
            (x ^ (k - 1 - (j : ℕ)) / ((k - 1 - (j : ℕ)).factorial : ℝ))) +
        (-1 : ℝ) ^ k *
          ∫ t in (0 : ℝ)..x, ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * f t := by
  have hk1 : 1 ≤ k := hw.hk
  have hk_le : k ≤ 2 * k - 1 := by omega
  rw [isPolyharmonicBVP_iteratedDeriv_eqOn_explicit hw k hx,
    explicitBVPSolution_iteratedDerivWithin_eq hk1 hw.f_int hk_le hx]
  have h_sum :
      (∑ j : Fin k, if k ≤ 2 * k - 1 - (j : ℕ) then
          polyharmonicInitCoeffs k f j * polyBasis (2 * k - 1 - (j : ℕ) - k) x else 0) =
        ∑ j : Fin k,
          iteratedDerivWithin (2 * k - 1 - (j : ℕ)) w (Icc (0 : ℝ) 1) 0 *
            (x ^ (k - 1 - (j : ℕ)) / ((k - 1 - (j : ℕ)).factorial : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_le : k ≤ 2 * k - 1 - (j : ℕ) := by omega
    have hinit :
        iteratedDerivWithin (2 * k - 1 - (j : ℕ)) w (Icc (0 : ℝ) 1) 0 =
          polyharmonicInitCoeffs k f j := by
      rw [isPolyharmonicBVP_iteratedDeriv_eqOn_explicit hw (2 * k - 1 - (j : ℕ))
        (left_mem_Icc.mpr zero_le_one_s),
        explicitBVPSolution_iteratedDerivWithin_init hk1 hw.f_int j]
    simp [hj_le, hinit, polyBasis, show 2 * k - 1 - (j : ℕ) - k = k - 1 - (j : ℕ) by omega]
  rw [h_sum, show 2 * k - 1 - k = k - 1 by omega]
  rfl

/-- Linear boundary matrix system `A u = μ b` relating initial derivatives
`u^{(2k - 1 - j)}(0)` of a solution to `(-1)^k u^{(2k)} = μ ρ` and `polyharmonicBVPRHS k ρ`. -/
theorem polyharmonicMatrix_mulVec_init_eq_mu_mul {k : ℕ} {ρ u : ℝ → ℝ} {μ : ℝ}
    (hu : IsPolyharmonicBVP k u (fun x => μ * ρ x)) :
    polyharmonicMatrix k *ᵥ
        (fun j : Fin k => iteratedDerivWithin (2 * k - 1 - (j : ℕ)) u (Icc (0 : ℝ) 1) 0) =
      μ • polyharmonicBVPRHS k ρ := by
  have hinit :
      (fun j : Fin k => iteratedDerivWithin (2 * k - 1 - (j : ℕ)) u (Icc (0 : ℝ) 1) 0) =
        polyharmonicInitCoeffs k (fun x => μ * ρ x) := by
    ext j
    rw [isPolyharmonicBVP_iteratedDeriv_eqOn_explicit hu (2 * k - 1 - (j : ℕ))
      (left_mem_Icc.mpr zero_le_one_s),
      explicitBVPSolution_iteratedDerivWithin_init hu.hk hu.f_int j]
  rw [hinit, polyharmonicMatrix_mulVec_initCoeffs]
  ext m
  simp only [Pi.smul_apply, smul_eq_mul, polyharmonicBVPRHS, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- Explicit inversion formula `u^{(2k - 1 - j)}(0) = μ ∑_m (A⁻¹)_{jm} b_m` for solutions of
`(-1)^k u^{(2k)} = μ ρ` with homogeneous Dirichlet boundary conditions. -/
theorem init_eq_mu_mul_inv_polyharmonicMatrix_mulVec {k : ℕ} {ρ u : ℝ → ℝ} {μ : ℝ}
    (hu : IsPolyharmonicBVP k u (fun x => μ * ρ x)) (j : Fin k) :
    iteratedDerivWithin (2 * k - 1 - (j : ℕ)) u (Icc (0 : ℝ) 1) 0 =
      μ * ∑ m : Fin k, (polyharmonicMatrix k)⁻¹ j m * polyharmonicBVPRHS k ρ m := by
  have hsys := polyharmonicMatrix_mulVec_init_eq_mu_mul hu
  have hinv := congrArg ((polyharmonicMatrix k)⁻¹ *ᵥ ·) hsys
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_polyharmonicMatrix k),
    Matrix.one_mulVec, Matrix.mulVec_smul] at hinv
  have hcomp := congrFun hinv j
  simpa [Matrix.mulVec_apply_eq_sum] using hcomp

/-- Explicit integral formula for `μ⁻¹` for any normalized solution of `(-1)^k u^{(2k)} = μ ρ`
with `μ ≠ 0`, homogeneous Dirichlet boundary conditions, and `∫_0^1 u(x) ρ(x) dx = 1`. -/
theorem inv_mu_explicit_eq {k : ℕ} {ρ u : ℝ → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hu : IsPolyharmonicBVP k u (fun x => μ * ρ x))
    (hnorm : ∫ x in (0 : ℝ)..1, u x * ρ x = 1) :
    μ⁻¹ =
      ∫ x in (0 : ℝ)..1,
        ((∑ j : Fin k,
            (x ^ (k - 1 - (j : ℕ)) / ((k - 1 - (j : ℕ)).factorial : ℝ)) *
              ∑ m : Fin k, (polyharmonicMatrix k)⁻¹ j m * polyharmonicBVPRHS k ρ m) +
          (-1 : ℝ) ^ k *
            ∫ t in (0 : ℝ)..x, ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ρ t) ^ 2 := by
  have henergy := integral_iteratedDeriv_sq_of_polyharmonicBVP hu
  have hrhs : ∫ x in (0 : ℝ)..1, u x * (μ * ρ x) = μ := by
    have hmul : (fun x => u x * (μ * ρ x)) = fun x => μ * (u x * ρ x) := funext fun x => by ring
    rw [hmul, intervalIntegral.integral_const_mul, hnorm, mul_one]
  rw [hrhs] at henergy
  have h_uk : ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin k u (Icc (0 : ℝ) 1) x =
        μ * ((∑ j : Fin k,
            (x ^ (k - 1 - (j : ℕ)) / ((k - 1 - (j : ℕ)).factorial : ℝ)) *
              ∑ m : Fin k, (polyharmonicMatrix k)⁻¹ j m * polyharmonicBVPRHS k ρ m) +
          (-1 : ℝ) ^ k *
            ∫ t in (0 : ℝ)..x, ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ρ t) := by
    intro x hx
    rw [isPolyharmonicBVP_iteratedDeriv_k hu hx]
    have h1 :
        (∑ j : Fin k,
            iteratedDerivWithin (2 * k - 1 - (j : ℕ)) u (Icc (0 : ℝ) 1) 0 *
              (x ^ (k - 1 - (j : ℕ)) / ((k - 1 - (j : ℕ)).factorial : ℝ))) =
          μ * ∑ j : Fin k,
            (x ^ (k - 1 - (j : ℕ)) / ((k - 1 - (j : ℕ)).factorial : ℝ)) *
              ∑ m : Fin k, (polyharmonicMatrix k)⁻¹ j m * polyharmonicBVPRHS k ρ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [init_eq_mu_mul_inv_polyharmonicMatrix_mulVec hu j]
      ring
    have h2 :
        (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..x,
            ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (μ * ρ t) =
          μ * ((-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..x,
            ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ρ t) := by
      have heq : (fun t => ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * (μ * ρ t)) =
          fun t => μ * (((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ρ t) :=
        funext fun t => by ring
      rw [heq, intervalIntegral.integral_const_mul]
      ring
    rw [h1, h2, ← mul_add]
  let I : ℝ := ∫ x in (0 : ℝ)..1,
      ((∑ j : Fin k,
          (x ^ (k - 1 - (j : ℕ)) / ((k - 1 - (j : ℕ)).factorial : ℝ)) *
            ∑ m : Fin k, (polyharmonicMatrix k)⁻¹ j m * polyharmonicBVPRHS k ρ m) +
        (-1 : ℝ) ^ k *
          ∫ t in (0 : ℝ)..x, ((x - t) ^ (k - 1) / ((k - 1).factorial : ℝ)) * ρ t) ^ 2
  have hsq : μ = μ ^ 2 * I := by
    calc
      μ = ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 := henergy.symm
      _ = ∫ x in (0 : ℝ)..1, μ ^ 2 * _ := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with x hx
          rw [uIoc_of_le zero_le_one_s] at hx
          rw [h_uk x ⟨hx.1.le, hx.2⟩, mul_pow]
      _ = μ ^ 2 * I := intervalIntegral.integral_const_mul _ _
  calc
    μ⁻¹ = μ⁻¹ ^ 2 * μ := by field_simp [hμ]
    _ = μ⁻¹ ^ 2 * (μ ^ 2 * I) := congrArg (μ⁻¹ ^ 2 * ·) hsq
    _ = I := by field_simp [hμ]

/-- Second-order (`k = 1`) specialization of the explicit formula for `μ⁻¹`:
`μ⁻¹ = ∫_0^1 (∫_0^1 (1 - t) ρ(t) dt - ∫_0^x ρ(t) dt)^2 dx`. -/
theorem inv_mu_k1_eq {ρ u : ℝ → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hu : IsPolyharmonicBVP 1 u (fun x => μ * ρ x))
    (hnorm : ∫ x in (0 : ℝ)..1, u x * ρ x = 1) :
    μ⁻¹ =
      ∫ x in (0 : ℝ)..1,
        ((∫ t in (0 : ℝ)..1, (1 - t) * ρ t) - ∫ t in (0 : ℝ)..x, ρ t) ^ 2 := by
  have hgen := inv_mu_explicit_eq hμ hu hnorm
  have hA1 : (polyharmonicMatrix 1)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hA : polyharmonicMatrix 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [polyharmonicMatrix]
    rw [hA, inv_one]
  rw [hgen, hA1]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [polyharmonicBVPRHS, sub_eq_add_neg]

/-- Fourth-order (`k = 2`) specialization of the explicit formula for `μ⁻¹` in terms of
`∫_0^1 (1 - t)^2 ρ`, `∫_0^1 (1 - t)^3 ρ`, and `∫_0^x (x - t) ρ`. -/
theorem inv_mu_k2_eq {ρ u : ℝ → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hu : IsPolyharmonicBVP 2 u (fun x => μ * ρ x))
    (hnorm : ∫ x in (0 : ℝ)..1, u x * ρ x = 1) :
    μ⁻¹ =
      ∫ x in (0 : ℝ)..1,
        (((∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * ρ t) - (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * ρ t)) +
          ((-3) * (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * ρ t) +
            2 * (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * ρ t)) * x +
          ∫ t in (0 : ℝ)..x, (x - t) * ρ t) ^ 2 := by
  have hgen := inv_mu_explicit_eq hμ hu hnorm
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![3, -2; -1, 1]
  have hA_inv : (polyharmonicMatrix 2)⁻¹ = B := by
    have hAB : polyharmonicMatrix 2 * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [polyharmonicMatrix, B, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals norm_num
    calc
      (polyharmonicMatrix 2)⁻¹ = (polyharmonicMatrix 2)⁻¹ * (polyharmonicMatrix 2 * B) := by
        rw [hAB, mul_one]
      _ = ((polyharmonicMatrix 2)⁻¹ * polyharmonicMatrix 2) * B := by rw [mul_assoc]
      _ = 1 * B := by rw [Matrix.nonsing_inv_mul _ (isUnit_det_polyharmonicMatrix 2)]
      _ = B := one_mul B
  rw [hgen, hA_inv]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Fin.sum_univ_two, polyharmonicBVPRHS, B, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  norm_num
  ring

end Papers.arxiv_2605_25637

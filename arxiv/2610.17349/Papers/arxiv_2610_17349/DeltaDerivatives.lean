module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17349.DeltaIntegral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by Parts and Higher Derivatives of $j(t)$

This module establishes the integration-by-parts identity
$j(t) = 128 \int_0^\infty \frac{\sigma(u)(4u + 1)}{((4u + 1)^2 + (2t)^2)^2}\,du$
(`deltaIntegral_eq_integral_sigma`), smoothness of $j(t)$ on $(0, \infty)$
(`contDiffOn_deltaIntegral`), and the asymptotic decay $j^{(k)}(t) = O(t^{-k-2})$ as
$t \to +\infty$ for every $k \ge 0$ (`isBigO_iteratedDeriv_deltaIntegral`).

## Main declarations

- `Papers.arxiv_2610_17349.deltaIntegral_eq_integral_sigma`.
- `Papers.arxiv_2610_17349.contDiffOn_deltaIntegral`.
- `Papers.arxiv_2610_17349.isBigO_iteratedDeriv_deltaIntegral`.

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- Section 2 (`Proof of Theorem 1`, lines 257–305): integration by parts for $j(t)$, differentiation
  under the integral sign, and $j^{(n)}(t) \ll_n t^{-n-2}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_17349

open Asymptotics Filter MeasureTheory Real Set Topology

/-! ### Integration by parts and higher derivatives of `deltaIntegral` -/

private noncomputable def scaledDeltaIntegral (y : ℝ) : ℝ :=
  128 * ∫ u in Ioi (0 : ℝ), sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + y ^ 2) ^ 2

private lemma integrableOn_sigma_kernel (y : ℝ) :
    IntegrableOn (fun u : ℝ ↦ sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + y ^ 2) ^ 2) (Ioi 0) := by
  have hmaj : IntegrableOn (fun u : ℝ ↦ ((4 * u + 1) ^ 2)⁻¹) (Ioi 0) := by
    have hcont : ContinuousWithinAt (fun u : ℝ ↦ -((4 * (4 * u + 1))⁻¹)) (Ici 0) 0 :=
      ((((continuousAt_const.mul continuousAt_id).add continuousAt_const).const_mul 4).inv₀
        (by norm_num)).neg.continuousWithinAt
    have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -((4 * (4 * x + 1))⁻¹))
        (((4 * u + 1) ^ 2)⁻¹) u := fun u hu ↦ by
      have hu0 : (0 : ℝ) < u := hu
      have hlin : HasDerivAt (fun x : ℝ ↦ 4 * (4 * x + 1)) 16 u := by
        simpa using
          ((((hasDerivAt_id u).const_mul 4).add_const 1).const_mul 4).congr_deriv (by ring)
      refine (hlin.inv (by linarith)).neg.congr_deriv ?_
      field_simp; ring
    have hlim : Tendsto (fun u : ℝ ↦ -((4 * (4 * u + 1))⁻¹)) atTop (𝓝 0) := by
      have htop : Tendsto (fun u : ℝ ↦ 4 * (4 * u + 1)) atTop atTop :=
        tendsto_const_nhds.pos_mul_atTop (by norm_num)
          (tendsto_atTop_add_const_right atTop 1
            (tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_id))
      simpa using (tendsto_inv_atTop_zero.comp htop).neg
    exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun _ _ ↦ by positivity) hlim
  refine (hmaj.const_mul (1 / 8 : ℝ)).mono' ?_ ?_
  · refine ((continuous_sigma.measurable.mul (by fun_prop)).div (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sigma_bounds u).1,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hden : (4 * u + 1) ^ 3 ≤ ((4 * u + 1) ^ 2 + y ^ 2) ^ 2 := by
      have h1 : 1 ≤ 4 * u + 1 := by linarith
      have h2 : (4 * u + 1) ^ 2 ≤ (4 * u + 1) ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      calc (4 * u + 1) ^ 3 = (4 * u + 1) ^ 3 * 1 := by ring
        _ ≤ (4 * u + 1) ^ 3 * (4 * u + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((4 * u + 1) ^ 2) ^ 2 := by ring
        _ ≤ ((4 * u + 1) ^ 2 + y ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    calc sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + y ^ 2) ^ 2
      _ ≤ (1 / 8) * (4 * u + 1) / (4 * u + 1) ^ 3 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (sigma_bounds u).2 (by positivity))
            (by positivity) hden
      _ = (1 / 8) * ((4 * u + 1) ^ 2)⁻¹ := by field_simp

/-- Integration by parts representation of `deltaIntegral`:
$j(t) = 128 \int_0^\infty \frac{\sigma(u)(4u + 1)}{((4u + 1)^2 + (2t)^2)^2}\,du$. -/
theorem deltaIntegral_eq_integral_sigma (t : ℝ) :
    deltaIntegral t =
      128 * ∫ u in Ioi (0 : ℝ), sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2 := by
  have hunit (k : ℕ) :
      ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2) =
      128 * ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2 := by
    let H : ℝ → ℝ := fun u ↦ sigma u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2)
    have hcont : ContinuousOn H (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      continuous_sigma.continuousOn.div
        (((continuous_id.add continuous_const).pow 2).add continuous_const).continuousOn
        (fun u hu ↦ by
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hu0 : (k : ℝ) ≤ u := hu.1
          have hpos : 0 < u + 1 / 4 := by linarith
          positivity)
    have hderiv : ∀ u ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt H
          (rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2) -
            128 * (sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2)) u := by
      intro u hu
      have hu_noint : ∀ m : ℤ, (m : ℝ) ≠ u := by
        intro m hm
        have hlt1 : (k : ℝ) < u := hu.1
        have hlt2 : u < ((k + 1 : ℕ) : ℝ) := hu.2
        rw [← hm] at hlt1 hlt2
        have hm1 : (k : ℤ) < m := by exact_mod_cast hlt1
        have hm2 : m < (k : ℤ) + 1 := by exact_mod_cast hlt2
        omega
      have hden : HasDerivAt (fun x : ℝ ↦ (x + 1 / 4) ^ 2 + (t / 2) ^ 2) (2 * (u + 1 / 4)) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1 / 4) ^ 2) (2 * (u + 1 / 4)) u := by
          simpa using ((hasDerivAt_id u).add_const (1 / 4 : ℝ)).fun_pow 2
        exact h1.add_const ((t / 2) ^ 2)
      have hne : (u + 1 / 4) ^ 2 + (t / 2) ^ 2 ≠ 0 := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hu0 : (k : ℝ) < u := hu.1
        have hpos : 0 < u + 1 / 4 := by linarith
        positivity
      refine ((hasDerivAt_sigma_of_not_int hu_noint).div hden hne).congr_deriv ?_
      have hquad : (4 * u + 1) ^ 2 + (2 * t) ^ 2 = 16 * ((u + 1 / 4) ^ 2 + (t / 2) ^ 2) := by ring
      rw [hquad]
      field_simp [hne]
      ring
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2))
        volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).2
        ((integrableOn_rho_kernel t).mono_set fun u hu ↦
          lt_of_le_of_lt (Nat.cast_nonneg k) hu.1)
    have hint2 : IntervalIntegrable
        (fun u : ℝ ↦ 128 * (sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2))
        volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).2
        (((integrableOn_sigma_kernel (2 * t)).mono_set
          (fun u (hu : u ∈ Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) ↦
            lt_of_le_of_lt (Nat.cast_nonneg k) hu.1)).const_mul 128)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by push_cast; linarith)
      hcont hderiv (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    have hH0 : H (k : ℝ) = 0 := by
      dsimp only [H]
      rw [show (k : ℝ) = ((k : ℤ) : ℝ) by norm_cast, sigma_intCast, zero_div]
    have hH1 : H ((k + 1 : ℕ) : ℝ) = 0 := by
      dsimp only [H]
      rw [show ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℤ) : ℝ) by norm_cast, sigma_intCast, zero_div]
    rw [hH1, hH0, sub_zero] at hftc
    linarith
  have htele (N : ℕ) :
      (∫ u in (0 : ℝ)..(N : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2)) =
      128 * ∫ u in (0 : ℝ)..(N : ℝ),
        sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2))
          volume 0 N :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).2
          ((integrableOn_rho_kernel t).mono_set Ioc_subset_Ioi_self)
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2))
          volume N ((N + 1 : ℕ) : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).2
          ((integrableOn_rho_kernel t).mono_set fun u hu ↦
            lt_of_le_of_lt (Nat.cast_nonneg N) hu.1)
      have hs1 : IntervalIntegrable
          (fun u : ℝ ↦ sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2) volume 0 N :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).2
          ((integrableOn_sigma_kernel (2 * t)).mono_set Ioc_subset_Ioi_self)
      have hs2 : IntervalIntegrable
          (fun u : ℝ ↦ sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2)
          volume N ((N + 1 : ℕ) : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).2
          ((integrableOn_sigma_kernel (2 * t)).mono_set fun u hu ↦
            lt_of_le_of_lt (Nat.cast_nonneg N) hu.1)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        ← intervalIntegral.integral_add_adjacent_intervals hs1 hs2, ih, hunit N]
      ring
  have hlim1 : Tendsto (fun N : ℕ ↦
      ∫ u in (0 : ℝ)..(N : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2))
      atTop (𝓝 (deltaIntegral t)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_rho_kernel t)
      tendsto_id).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun N : ℕ ↦
      128 * ∫ u in (0 : ℝ)..(N : ℝ), sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2)
      atTop (𝓝 (128 * ∫ u in Ioi (0 : ℝ),
        sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_sigma_kernel (2 * t))
      tendsto_id).comp tendsto_natCast_atTop_atTop).const_mul 128
  have heq : (fun N : ℕ ↦ ∫ u in (0 : ℝ)..(N : ℝ), rho u / ((u + 1 / 4) ^ 2 + (t / 2) ^ 2)) =
      (fun N : ℕ ↦ 128 * ∫ u in (0 : ℝ)..(N : ℝ),
        sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2) := funext htele
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

private lemma contDiff_iteratedDeriv {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (j : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv j g) :=
  contDiff_of_differentiable_iteratedDeriv (f := iteratedDeriv j g) (n := (⊤ : ℕ∞)) fun m _ ↦ by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact hg.differentiable_iteratedDeriv (m + j)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m + j)))

private noncomputable def kernelNum : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, b, t =>
    deriv (kernelNum k b) t * (b ^ 2 + t ^ 2) - 2 * ((k : ℝ) + 2) * t * kernelNum k b t

private lemma contDiff_kernelNum :
    ∀ (k : ℕ) (b : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kernelNum k b)
  | 0, _ => contDiff_const
  | k + 1, b => by
    have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (kernelNum k b)) := by
      rw [← iteratedDeriv_one]
      exact contDiff_iteratedDeriv (contDiff_kernelNum k b) 1
    exact (hd.mul (contDiff_const.add (contDiff_id.pow 2))).sub
      ((contDiff_const.mul contDiff_id).mul (contDiff_kernelNum k b))

private lemma iteratedDeriv_inv_sq_add_sq_sq :
    ∀ (k : ℕ) {b : ℝ} (_ : 0 < b) (t : ℝ),
      iteratedDeriv k (fun x : ℝ ↦ ((b ^ 2 + x ^ 2) ^ 2)⁻¹) t =
        kernelNum k b t / (b ^ 2 + t ^ 2) ^ (k + 2)
  | 0, _, _, t => by simp [kernelNum]
  | k + 1, b, hb, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun x : ℝ ↦ ((b ^ 2 + x ^ 2) ^ 2)⁻¹) =
        kernelNum k b / fun x : ℝ ↦ (b ^ 2 + x ^ 2) ^ (k + 2) :=
      funext fun x ↦ iteratedDeriv_inv_sq_add_sq_sq k hb x
    rw [hfun]
    have hnum : HasDerivAt (kernelNum k b) (deriv (kernelNum k b) t) t :=
      ((contDiff_kernelNum k b).differentiable (by decide) t).hasDerivAt
    have hden : HasDerivAt (fun x : ℝ ↦ (b ^ 2 + x ^ 2) ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * (b ^ 2 + t ^ 2) ^ (k + 1) * (2 * t)) t := by
      have hq : HasDerivAt (fun x : ℝ ↦ b ^ 2 + x ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_id t).fun_pow 2).const_add (b ^ 2)
      simpa using hq.fun_pow (k + 2)
    have hne : (b ^ 2 + t ^ 2) ^ (k + 2) ≠ 0 := by positivity
    have hd := hnum.div hden hne
    rw [hd.deriv, kernelNum]
    push_cast
    have hne0 : b ^ 2 + t ^ 2 ≠ 0 := by positivity
    field_simp [hne0]
    ring

private lemma iteratedDeriv_mul_id {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ∀ (m : ℕ) (t : ℝ),
      iteratedDeriv m (fun x : ℝ ↦ x * g x) t =
        t * iteratedDeriv m g t + (m : ℝ) * iteratedDeriv (m - 1) g t
  | 0, t => by simp
  | m + 1, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun x : ℝ ↦ x * g x) =
        fun x : ℝ ↦ id x * iteratedDeriv m g x + (m : ℝ) * iteratedDeriv (m - 1) g x :=
      funext fun x ↦ iteratedDeriv_mul_id hg m x
    rw [hfun]
    have hg_m : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t := by
      rw [iteratedDeriv_succ]
      exact (hg.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) t).hasDerivAt
    have hg_m1 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * iteratedDeriv (m - 1) g x)
        ((m : ℝ) * iteratedDeriv m g t) t := by
      rcases m with _ | m
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simp only [Nat.succ_sub_one]
        have h1 : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t := by
          rw [iteratedDeriv_succ]
          exact (hg.differentiable_iteratedDeriv m
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) t).hasDerivAt
        exact h1.const_mul ((m + 1 : ℕ) : ℝ)
    have hd := ((hasDerivAt_id t).fun_mul hg_m).fun_add hg_m1
    have hd_eq :
        deriv (fun x : ℝ ↦ id x * iteratedDeriv m g x + (m : ℝ) * iteratedDeriv (m - 1) g x) t =
          1 * iteratedDeriv m g t + id t * iteratedDeriv (m + 1) g t +
            (m : ℝ) * iteratedDeriv m g t := hd.deriv
    rw [hd_eq]
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, id_eq, one_mul]
    ring

private lemma iteratedDeriv_mul_quad {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (b : ℝ) :
    ∀ (m : ℕ) (t : ℝ),
      iteratedDeriv m (fun x : ℝ ↦ (b ^ 2 + x ^ 2) * g x) t =
        (b ^ 2 + t ^ 2) * iteratedDeriv m g t +
          2 * (m : ℝ) * t * iteratedDeriv (m - 1) g t +
          (m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 2) g t
  | 0, t => by simp
  | m + 1, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun x : ℝ ↦ (b ^ 2 + x ^ 2) * g x) =
        fun x : ℝ ↦ (b ^ 2 + x ^ 2) * iteratedDeriv m g x +
          2 * (m : ℝ) * x * iteratedDeriv (m - 1) g x +
          (m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 2) g x :=
      funext fun x ↦ iteratedDeriv_mul_quad hg b m x
    rw [hfun]
    have hq : HasDerivAt (fun x : ℝ ↦ b ^ 2 + x ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).fun_pow 2).const_add (b ^ 2)
    have hg_m : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t := by
      rw [iteratedDeriv_succ]
      exact (hg.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) t).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (m : ℝ) * x) (2 * (m : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * (m : ℝ)))
    have hg_m1 : HasDerivAt (fun x : ℝ ↦ 2 * (m : ℝ) * x * iteratedDeriv (m - 1) g x)
        (2 * (m : ℝ) * iteratedDeriv (m - 1) g t + 2 * (m : ℝ) * t * iteratedDeriv m g t) t := by
      rcases m with _ | m
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simp only [Nat.succ_sub_one]
        have h1 : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t := by
          rw [iteratedDeriv_succ]
          exact (hg.differentiable_iteratedDeriv m
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) t).hasDerivAt
        exact hlin.fun_mul h1
    have hg_m2 :
        HasDerivAt (fun x : ℝ ↦ (m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 2) g x)
          ((m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 1) g t) t := by
      rcases m with _ | _ | m
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simp only [Nat.reduceSubDiff]
        have h1 : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t := by
          rw [iteratedDeriv_succ]
          exact (hg.differentiable_iteratedDeriv m
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) t).hasDerivAt
        exact h1.const_mul (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))
    have hd := ((hq.fun_mul hg_m).fun_add hg_m1).fun_add hg_m2
    have hd_eq : deriv (fun x : ℝ ↦ (b ^ 2 + x ^ 2) * iteratedDeriv m g x +
          2 * (m : ℝ) * x * iteratedDeriv (m - 1) g x +
          (m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 2) g x) t =
        2 * t * iteratedDeriv m g t + (b ^ 2 + t ^ 2) * iteratedDeriv (m + 1) g t +
          (2 * (m : ℝ) * iteratedDeriv (m - 1) g t + 2 * (m : ℝ) * t * iteratedDeriv m g t) +
          (m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 1) g t := hd.deriv
    rw [hd_eq]
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    rcases m with _ | m
    · simp; ring
    · simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
      rw [show m + 1 + 1 - 2 = m by omega]
      ring

private lemma exists_abs_iteratedDeriv_kernelNum_le :
    ∀ (k m : ℕ), ∃ C ≥ 0, ∀ b : ℝ, 1 ≤ b → ∀ t : ℝ,
      |iteratedDeriv m (kernelNum k b) t| ≤ C * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2)
  | 0, 0 => ⟨1, zero_le_one, fun b hb t ↦ by
      have hpos : 0 < b ^ 2 + t ^ 2 := by positivity
      simp [kernelNum, Real.rpow_zero]⟩
  | 0, m + 1 => ⟨0, le_rfl, fun b hb t ↦ by
      have : kernelNum 0 b = fun _ ↦ (1 : ℝ) := rfl
      rw [this, iteratedDeriv_const]
      simp⟩
  | k + 1, m => by
    obtain ⟨C1, hC1, h1⟩ := exists_abs_iteratedDeriv_kernelNum_le k (m + 1)
    obtain ⟨C2, hC2, h2⟩ := exists_abs_iteratedDeriv_kernelNum_le k m
    obtain ⟨C3, hC3, h3⟩ := exists_abs_iteratedDeriv_kernelNum_le k (m - 1)
    have hcoeff3 : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      rcases m with _ | m
      · simp
      · simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
    refine ⟨C1 + 2 * (m : ℝ) * C2 + (m : ℝ) * ((m : ℝ) - 1) * C3 +
      2 * ((k : ℝ) + 2) * (C2 + (m : ℝ) * C3), by positivity, fun b hb t ↦ ?_⟩
    have hpos : 0 < b ^ 2 + t ^ 2 := by positivity
    have ht_le : |t| ≤ (b ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (abs_nonneg t) hpos.le, sq_abs]
      nlinarith
    have hfn : kernelNum (k + 1) b =
        (fun x : ℝ ↦ (b ^ 2 + x ^ 2) * iteratedDeriv 1 (kernelNum k b) x) -
          (fun x : ℝ ↦ (2 * ((k : ℝ) + 2)) * (x * kernelNum k b x)) := by
      ext x; simp [kernelNum, iteratedDeriv_one]; ring
    have hcd1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv 1 (kernelNum k b)) :=
      contDiff_iteratedDeriv (contDiff_kernelNum k b) 1
    have hcd_mul : ContDiffAt ℝ (m : WithTop ℕ∞) (fun x : ℝ ↦ x * kernelNum k b x) t :=
      ((contDiff_id.mul (contDiff_kernelNum k b)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hcd_lhs : ContDiffAt ℝ (m : WithTop ℕ∞)
        (fun x : ℝ ↦ (b ^ 2 + x ^ 2) * iteratedDeriv 1 (kernelNum k b) x) t :=
      (((contDiff_const.add (contDiff_id.pow 2)).mul hcd1).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hcd_rhs : ContDiffAt ℝ (m : WithTop ℕ∞)
        (fun x : ℝ ↦ (2 * ((k : ℝ) + 2)) * (x * kernelNum k b x)) t :=
      ((contDiff_const.mul (contDiff_id.mul (contDiff_kernelNum k b))).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [hfn, iteratedDeriv_sub hcd_lhs hcd_rhs,
      iteratedDeriv_const_mul _ hcd_mul,
      iteratedDeriv_mul_quad hcd1 b m t,
      iteratedDeriv_mul_id (contDiff_kernelNum k b) m t]
    have hd1 : ∀ j : ℕ, iteratedDeriv j (iteratedDeriv 1 (kernelNum k b)) t =
        iteratedDeriv (j + 1) (kernelNum k b) t := fun j ↦ by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate]
    rw [hd1 m, hd1 (m - 1), hd1 (m - 2)]
    have hp1 : (b ^ 2 + t ^ 2) * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2) =
        (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (b ^ 2 + t ^ 2)]
      rw [← Real.rpow_add hpos]
      congr 1; push_cast; ring
    have hp2 : (b ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) *
        (b ^ 2 + t ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2) =
        (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
      rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
    have hp3 : (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2) ≤
        (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
      have hge1 : 1 ≤ b ^ 2 + t ^ 2 := by nlinarith
      refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
      rcases m with _ | m
      · simp; linarith
      · simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]; linarith
    have hb_k1 : |iteratedDeriv (m + 1) (kernelNum k b) t| ≤
        C1 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2) := h1 b hb t
    have hb_k : |iteratedDeriv m (kernelNum k b) t| ≤
        C2 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2) := h2 b hb t
    have hb_km1 : |iteratedDeriv (m - 1) (kernelNum k b) t| ≤
        C3 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2) := h3 b hb t
    have hm1_bound : (m : ℝ) * |iteratedDeriv (m - 1 + 1) (kernelNum k b) t| ≤
        (m : ℝ) * (C2 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2)) := by
      rcases m with _ | m
      · simp
      · simp only [Nat.succ_sub_one]
        exact mul_le_mul_of_nonneg_left hb_k (Nat.cast_nonneg _)
    have hm2_bound : (m : ℝ) * ((m : ℝ) - 1) * |iteratedDeriv (m - 2 + 1) (kernelNum k b) t| ≤
        (m : ℝ) * ((m : ℝ) - 1) *
          (C3 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2)) := by
      rcases m with _ | _ | m
      · simp
      · simp
      · simp only [Nat.reduceSubDiff]
        exact mul_le_mul_of_nonneg_left hb_km1 hcoeff3
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc |((b ^ 2 + t ^ 2) * iteratedDeriv (m + 1) (kernelNum k b) t +
            2 * (m : ℝ) * t * iteratedDeriv (m - 1 + 1) (kernelNum k b) t +
            (m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 2 + 1) (kernelNum k b) t) -
          2 * ((k : ℝ) + 2) * (t * iteratedDeriv m (kernelNum k b) t +
            (m : ℝ) * iteratedDeriv (m - 1) (kernelNum k b) t)|
      _ ≤ (b ^ 2 + t ^ 2) * |iteratedDeriv (m + 1) (kernelNum k b) t| +
            2 * (m : ℝ) * |t| * |iteratedDeriv (m - 1 + 1) (kernelNum k b) t| +
            (m : ℝ) * ((m : ℝ) - 1) * |iteratedDeriv (m - 2 + 1) (kernelNum k b) t| +
            2 * ((k : ℝ) + 2) * (|t| * |iteratedDeriv m (kernelNum k b) t| +
              (m : ℝ) * |iteratedDeriv (m - 1) (kernelNum k b) t|) := by
          have htri := abs_sub
            ((b ^ 2 + t ^ 2) * iteratedDeriv (m + 1) (kernelNum k b) t +
              2 * (m : ℝ) * t * iteratedDeriv (m - 1 + 1) (kernelNum k b) t +
              (m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 2 + 1) (kernelNum k b) t)
            (2 * ((k : ℝ) + 2) * (t * iteratedDeriv m (kernelNum k b) t +
              (m : ℝ) * iteratedDeriv (m - 1) (kernelNum k b) t))
          have htri1 := abs_add_le
            ((b ^ 2 + t ^ 2) * iteratedDeriv (m + 1) (kernelNum k b) t +
              2 * (m : ℝ) * t * iteratedDeriv (m - 1 + 1) (kernelNum k b) t)
            ((m : ℝ) * ((m : ℝ) - 1) * iteratedDeriv (m - 2 + 1) (kernelNum k b) t)
          have htri2 := abs_add_le
            ((b ^ 2 + t ^ 2) * iteratedDeriv (m + 1) (kernelNum k b) t)
            (2 * (m : ℝ) * t * iteratedDeriv (m - 1 + 1) (kernelNum k b) t)
          have htri3 := abs_add_le
            (t * iteratedDeriv m (kernelNum k b) t)
            ((m : ℝ) * iteratedDeriv (m - 1) (kernelNum k b) t)
          simp only [abs_mul, abs_of_pos hpos, abs_of_nonneg hm_nonneg,
            abs_of_nonneg hcoeff3, abs_of_pos (by positivity : (0 : ℝ) < 2)] at htri1 htri2 htri3 ⊢
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))] at htri
          nlinarith
      _ ≤ C1 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) +
            2 * (m : ℝ) * C2 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) +
            (m : ℝ) * ((m : ℝ) - 1) * C3 *
              (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) +
            2 * ((k : ℝ) + 2) * (C2 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) +
              (m : ℝ) * C3 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2)) := by
          have hs1 : (b ^ 2 + t ^ 2) * |iteratedDeriv (m + 1) (kernelNum k b) t| ≤
              C1 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
            calc (b ^ 2 + t ^ 2) * |iteratedDeriv (m + 1) (kernelNum k b) t|
              _ ≤ (b ^ 2 + t ^ 2) * (C1 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2)) :=
                  mul_le_mul_of_nonneg_left hb_k1 hpos.le
              _ = C1 * ((b ^ 2 + t ^ 2) *
                    (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2)) := by ring
              _ = C1 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by rw [hp1]
          have hs2 : 2 * (m : ℝ) * |t| * |iteratedDeriv (m - 1 + 1) (kernelNum k b) t| ≤
              2 * (m : ℝ) * C2 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
            calc 2 * (m : ℝ) * |t| * |iteratedDeriv (m - 1 + 1) (kernelNum k b) t|
              _ = 2 * |t| * ((m : ℝ) * |iteratedDeriv (m - 1 + 1) (kernelNum k b) t|) := by ring
              _ ≤ 2 * (b ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) *
                    ((m : ℝ) * (C2 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left ht_le (by positivity)) hm1_bound
                    (by positivity) (by positivity)
              _ = 2 * (m : ℝ) * C2 * ((b ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) *
                    (b ^ 2 + t ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2)) := by ring
              _ = 2 * (m : ℝ) * C2 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
                  rw [hp2]
          have hs3 : (m : ℝ) * ((m : ℝ) - 1) * |iteratedDeriv (m - 2 + 1) (kernelNum k b) t| ≤
              (m : ℝ) * ((m : ℝ) - 1) * C3 *
                (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
            calc (m : ℝ) * ((m : ℝ) - 1) * |iteratedDeriv (m - 2 + 1) (kernelNum k b) t|
              _ ≤ (m : ℝ) * ((m : ℝ) - 1) *
                    (C3 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2)) := hm2_bound
              _ ≤ (m : ℝ) * ((m : ℝ) - 1) *
                    (C3 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp3 hC3) hcoeff3
              _ = (m : ℝ) * ((m : ℝ) - 1) * C3 *
                    (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by ring
          have hs4 : |t| * |iteratedDeriv m (kernelNum k b) t| ≤
              C2 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
            calc |t| * |iteratedDeriv m (kernelNum k b) t|
              _ ≤ (b ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) *
                    (C2 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2)) :=
                  mul_le_mul ht_le hb_k (abs_nonneg _) (by positivity)
              _ = C2 * ((b ^ 2 + t ^ 2) ^ ((1 : ℝ) / 2) *
                    (b ^ 2 + t ^ 2) ^ (((k : ℝ) - (m : ℝ)) / 2)) := by ring
              _ = C2 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by rw [hp2]
          have hs5 : (m : ℝ) * |iteratedDeriv (m - 1) (kernelNum k b) t| ≤
              (m : ℝ) * C3 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by
            calc (m : ℝ) * |iteratedDeriv (m - 1) (kernelNum k b) t|
              _ ≤ (m : ℝ) * (C3 * (b ^ 2 + t ^ 2) ^ (((k : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2)) :=
                  mul_le_mul_of_nonneg_left hb_km1 (Nat.cast_nonneg m)
              _ ≤ (m : ℝ) * (C3 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp3 hC3) (Nat.cast_nonneg m)
              _ = (m : ℝ) * C3 * (b ^ 2 + t ^ 2) ^ ((((k + 1 : ℕ) : ℝ) - (m : ℝ)) / 2) := by ring
          nlinarith
      _ = _ := by ring

private lemma integral_Ioi_majorant (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦
      (4 * u + 1) / ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2)) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), (4 * u + 1) / ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2) ≤
      t ^ (-(k : ℝ) - 2) := by
  let p : ℝ := ((k : ℝ) + 2) / 2
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  let H : ℝ → ℝ := fun u ↦ -(1 / (8 * p)) * ((4 * u + 1) ^ 2 + t ^ 2) ^ (-p)
  have hcont : ContinuousWithinAt H (Ici 0) 0 := by
    refine Continuous.continuousWithinAt ?_
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl ?_)
    have : 0 < t ^ 2 := sq_pos_of_pos ht
    linarith [sq_nonneg (4 * u + 1)]
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt H ((4 * u + 1) / ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2)) u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have hbase : 0 < (4 * u + 1) ^ 2 + t ^ 2 := by positivity
    have hq : HasDerivAt (fun x : ℝ ↦ (4 * x + 1) ^ 2 + t ^ 2) (8 * (4 * u + 1)) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 4 * x + 1) 4 u := by
        simpa using ((hasDerivAt_id u).const_mul 4).add_const 1
      simpa using ((hlin.fun_pow 2).add_const (t ^ 2)).congr_deriv (by ring)
    have hrpow := (hq.rpow_const (p := -p) (Or.inl hbase.ne')).const_mul (-(1 / (8 * p)))
    refine hrpow.congr_deriv ?_
    have hexp : -p - 1 = -(((k : ℝ) + 4) / 2) := by dsimp only [p]; ring
    rw [hexp, Real.rpow_neg hbase.le]
    field_simp [hp_pos.ne']
  have hlim : Tendsto H atTop (𝓝 0) := by
    have hbase_top : Tendsto (fun u : ℝ ↦ (4 * u + 1) ^ 2 + t ^ 2) atTop atTop := by
      have hlin_top : Tendsto (fun u : ℝ ↦ 4 * u + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1
          (tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_id)
      exact tendsto_atTop_add_const_right atTop (t ^ 2)
        ((tendsto_pow_atTop (by norm_num)).comp hlin_top)
    have hrpow_zero : Tendsto (fun u : ℝ ↦ ((4 * u + 1) ^ 2 + t ^ 2) ^ (-p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp_pos).comp hbase_top
    simpa [H] using hrpow_zero.const_mul (-(1 / (8 * p)))
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ),
      0 ≤ (4 * u + 1) / ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2) := fun u hu ↦ by
    have hu0 : (0 : ℝ) < u := hu; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim]
  simp only [H, mul_zero, zero_add, one_pow, zero_sub, neg_mul, neg_neg]
  have hge : t ^ 2 ≤ 1 + t ^ 2 := by linarith
  have hrpow_le : (1 + t ^ 2) ^ (-p) ≤ (t ^ 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht) hge (by linarith)
  have ht_eq : (t ^ 2) ^ (-p) = t ^ (-(k : ℝ) - 2) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    congr 1; dsimp only [p]; push_cast; ring
  have h8p : 1 ≤ 8 * p := by dsimp only [p]; linarith [Nat.cast_nonneg (α := ℝ) k]
  calc (1 / (8 * p)) * (1 + t ^ 2) ^ (-p)
    _ ≤ 1 * (t ^ 2) ^ (-p) :=
        mul_le_mul ((one_div_le_one_div_of_le zero_lt_one h8p).trans_eq one_div_one) hrpow_le
          (Real.rpow_nonneg (by positivity) _) zero_le_one
    _ = t ^ (-(k : ℝ) - 2) := by rw [one_mul, ht_eq]

private lemma kernelNum_eq_pow_mul (k : ℕ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    kernelNum k b t = b ^ k * kernelNum k 1 (t / b) := by
  have hfn : (fun x : ℝ ↦ ((b ^ 2 + x ^ 2) ^ 2)⁻¹) =
      fun x : ℝ ↦ b ^ (-4 : ℤ) * ((1 ^ 2 + (b⁻¹ * x) ^ 2) ^ 2)⁻¹ := by
    ext x
    have h1 : b ^ 2 + x ^ 2 = b ^ 2 * (1 ^ 2 + (b⁻¹ * x) ^ 2) := by
      field_simp [hb.ne']
    rw [h1, mul_pow, mul_inv, zpow_neg, zpow_ofNat]
    have hpow4 : (b ^ 2) ^ 2 = b ^ 4 := by ring
    rw [hpow4]
  have h1 := iteratedDeriv_inv_sq_add_sq_sq k hb t
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ ↦ ((1 ^ 2 + y ^ 2) ^ 2)⁻¹) :=
    ContDiff.inv ((contDiff_const.add (contDiff_id.pow 2)).pow 2) (fun y ↦ by positivity)
  rw [hfn, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (hcd.of_le (WithTop.coe_le_coe.mpr le_top)) b⁻¹] at h1
  simp only [inv_mul_eq_div] at h1
  rw [iteratedDeriv_inv_sq_add_sq_sq k zero_lt_one (t / b)] at h1
  have hden1 : (b ^ 2 + t ^ 2) ^ (k + 2) ≠ 0 := by positivity
  have hden2 : (1 ^ 2 + (t / b) ^ 2) ^ (k + 2) =
      (b ^ 2 + t ^ 2) ^ (k + 2) / (b ^ 2) ^ (k + 2) := by
    have h1' : 1 ^ 2 + (t / b) ^ 2 = (b ^ 2 + t ^ 2) / b ^ 2 := by field_simp [hb.ne']
    rw [h1', div_pow]
  rw [hden2] at h1
  have h1'' : kernelNum k b t / (b ^ 2 + t ^ 2) ^ (k + 2) =
      (b ^ k * kernelNum k 1 (t / b)) / (b ^ 2 + t ^ 2) ^ (k + 2) := by
    rw [← h1]
    have hpow_eq : (b ^ 2) ^ (k + 2) = b ^ 4 * (b ^ k) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    rw [zpow_neg, zpow_ofNat, inv_pow, hpow_eq]
    field_simp [hb.ne', hden1]
  exact mul_right_cancel₀ hden1 ((div_eq_div_iff hden1 hden1).mp h1'')

private lemma integrableOn_sigma_deriv_kernel (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦
      sigma u * (4 * u + 1) * kernelNum k (4 * u + 1) t / ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2))
      (Ioi 0) := by
  obtain ⟨A, hA, hAb⟩ := exists_abs_iteratedDeriv_kernelNum_le k 0
  have hmaj := (integral_Ioi_majorant k ht).1.const_mul ((1 / 8 : ℝ) * A)
  refine hmaj.mono' ?_ ?_
  · have hcongr : ∀ u ∈ Ioi (0 : ℝ),
        sigma u * (4 * u + 1) * ((4 * u + 1) ^ k * kernelNum k 1 (t / (4 * u + 1))) /
          ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2) =
        sigma u * (4 * u + 1) * kernelNum k (4 * u + 1) t /
          ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2) := fun u hu ↦ by
      have hu0 : 0 < u := hu
      rw [kernelNum_eq_pow_mul k (by linarith) t]
    have hk1_cont : Continuous (kernelNum k 1) := (contDiff_kernelNum k 1).continuous
    have hmeas : Measurable (fun u : ℝ ↦
        sigma u * (4 * u + 1) * ((4 * u + 1) ^ k * kernelNum k 1 (t / (4 * u + 1))) /
          ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2)) :=
      (((continuous_sigma.measurable.mul (by fun_prop)).mul
        ((by fun_prop : Measurable (fun u : ℝ ↦ (4 * u + 1) ^ k)).mul
          (hk1_cont.measurable.comp (measurable_const.div (by fun_prop))))).div (by fun_prop))
    exact hmeas.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi hcongr)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hb1 : 1 ≤ 4 * u + 1 := by linarith
    have hbase : 0 < (4 * u + 1) ^ 2 + t ^ 2 := by positivity
    have hden_pos : 0 < ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2) := pow_pos hbase (k + 2)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (sigma_bounds u).1,
      abs_of_pos (by positivity : 0 < 4 * u + 1), abs_of_pos hden_pos]
    have hk0 : |kernelNum k (4 * u + 1) t| ≤ A * ((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) := by
      simpa [iteratedDeriv_zero] using hAb (4 * u + 1) hb1 t
    have hden_eq : (((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2) : ℝ) =
        ((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) *
          ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2) := by
      rw [← Real.rpow_add hbase, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rw [hden_eq]
    calc sigma u * (4 * u + 1) * |kernelNum k (4 * u + 1) t| /
          (((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) *
            ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2))
      _ ≤ (1 / 8) * (4 * u + 1) * (A * ((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2)) /
            (((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) *
              ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right (sigma_bounds u).2 (by positivity)) hk0
              (abs_nonneg _) (by positivity)) (by positivity)
      _ = (1 / 8) * A *
            ((4 * u + 1) / ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2)) := by
          have hr_ne : ((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos hbase _).ne'
          field_simp [hr_ne]

private lemma hasDerivAt_iteratedDeriv_scaledDeltaIntegral_of_eq {k : ℕ}
    (ih : ∀ {x : ℝ}, 0 < x → iteratedDeriv k scaledDeltaIntegral x =
      128 * ∫ u in Ioi (0 : ℝ),
        sigma u * (4 * u + 1) * kernelNum k (4 * u + 1) x /
          ((4 * u + 1) ^ 2 + x ^ 2) ^ (k + 2))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iteratedDeriv k scaledDeltaIntegral)
      (128 * ∫ u in Ioi (0 : ℝ),
        sigma u * (4 * u + 1) * kernelNum (k + 1) (4 * u + 1) t /
          ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 3)) t := by
    have hfun : EqOn (iteratedDeriv k scaledDeltaIntegral)
        (fun x : ℝ ↦ 128 * ∫ u in Ioi (0 : ℝ),
          sigma u * (4 * u + 1) * kernelNum k (4 * u + 1) x /
            ((4 * u + 1) ^ 2 + x ^ 2) ^ (k + 2)) (Ioi (t / 2)) := fun x hx ↦
      ih (lt_trans (half_pos ht) hx)
    have hnhds : Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht)
    obtain ⟨A, hA, hAb⟩ := exists_abs_iteratedDeriv_kernelNum_le (k + 1) 0
    let F : ℝ → ℝ → ℝ := fun x u ↦
      sigma u * (4 * u + 1) * kernelNum k (4 * u + 1) x / ((4 * u + 1) ^ 2 + x ^ 2) ^ (k + 2)
    let F' : ℝ → ℝ → ℝ := fun x u ↦
      sigma u * (4 * u + 1) * kernelNum (k + 1) (4 * u + 1) x /
        ((4 * u + 1) ^ 2 + x ^ 2) ^ (k + 3)
    have hdiff : ∀ u ∈ Ioi (0 : ℝ), ∀ x ∈ Ioi (t / 2), HasDerivAt (F · u) (F' x u) x := by
      intro u hu x hx
      have hx0 : 0 < x := lt_trans (half_pos ht) hx
      have hnum : HasDerivAt (kernelNum k (4 * u + 1)) (deriv (kernelNum k (4 * u + 1)) x) x :=
        ((contDiff_kernelNum k (4 * u + 1)).differentiable (by decide) x).hasDerivAt
      have hden : HasDerivAt (fun y : ℝ ↦ ((4 * u + 1) ^ 2 + y ^ 2) ^ (k + 2))
          (((k + 2 : ℕ) : ℝ) * ((4 * u + 1) ^ 2 + x ^ 2) ^ (k + 1) * (2 * x)) x := by
        have hq : HasDerivAt (fun y : ℝ ↦ (4 * u + 1) ^ 2 + y ^ 2) (2 * x) x := by
          simpa using ((hasDerivAt_id x).fun_pow 2).const_add ((4 * u + 1) ^ 2)
        simpa using hq.fun_pow (k + 2)
      have hne : ((4 * u + 1) ^ 2 + x ^ 2) ^ (k + 2) ≠ 0 := by positivity
      refine ((hnum.const_mul (sigma u * (4 * u + 1))).div hden hne).congr_deriv ?_
      dsimp only [F', kernelNum]
      push_cast
      have hne0 : (4 * u + 1) ^ 2 + x ^ 2 ≠ 0 := by positivity
      field_simp [hne0]
      ring
    have hbound : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Ioi (t / 2),
        ‖F' x u‖ ≤ (1 / 8) * A *
          ((4 * u + 1) / ((4 * u + 1) ^ 2 + (t / 2) ^ 2) ^ ((((k + 1 : ℕ) : ℝ) + 4) / 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu x hx
      have hu0 : 0 < u := hu
      have hx0 : 0 < x := lt_trans (half_pos ht) hx
      have hb1 : 1 ≤ 4 * u + 1 := by linarith
      have hbase_x : 0 < (4 * u + 1) ^ 2 + x ^ 2 := by positivity
      have hbase_t : 0 < (4 * u + 1) ^ 2 + (t / 2) ^ 2 := by positivity
      have hden_pos : 0 < ((4 * u + 1) ^ 2 + x ^ 2) ^ (k + 3) := pow_pos hbase_x (k + 3)
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (sigma_bounds u).1,
        abs_of_pos (by positivity : 0 < 4 * u + 1), abs_of_pos hden_pos]
      have hk1 : |kernelNum (k + 1) (4 * u + 1) x| ≤
          A * ((4 * u + 1) ^ 2 + x ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
        simpa [iteratedDeriv_zero] using hAb (4 * u + 1) hb1 x
      have hden_eq : (((4 * u + 1) ^ 2 + x ^ 2) ^ (k + 3) : ℝ) =
          ((4 * u + 1) ^ 2 + x ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((4 * u + 1) ^ 2 + x ^ 2) ^ ((((k + 1 : ℕ) : ℝ) + 4) / 2) := by
        rw [← Real.rpow_add hbase_x, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [hden_eq]
      have hmon : ((4 * u + 1) ^ 2 + (t / 2) ^ 2) ^ ((((k + 1 : ℕ) : ℝ) + 4) / 2) ≤
          ((4 * u + 1) ^ 2 + x ^ 2) ^ ((((k + 1 : ℕ) : ℝ) + 4) / 2) := by
        refine Real.rpow_le_rpow hbase_t.le ?_ (by positivity)
        have : (t / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (half_pos ht).le (le_of_lt hx) 2
        linarith
      calc sigma u * (4 * u + 1) * |kernelNum (k + 1) (4 * u + 1) x| /
            (((4 * u + 1) ^ 2 + x ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) *
              ((4 * u + 1) ^ 2 + x ^ 2) ^ ((((k + 1 : ℕ) : ℝ) + 4) / 2))
        _ ≤ (1 / 8) * (4 * u + 1) * (A * ((4 * u + 1) ^ 2 + x ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2)) /
              (((4 * u + 1) ^ 2 + x ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) *
                ((4 * u + 1) ^ 2 + (t / 2) ^ 2) ^ ((((k + 1 : ℕ) : ℝ) + 4) / 2)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul_of_nonneg_right (sigma_bounds u).2 (by positivity)) hk1
                (abs_nonneg _) (by positivity)) (by positivity)
              (mul_le_mul_of_nonneg_left hmon (by positivity))
        _ = (1 / 8) * A *
              ((4 * u + 1) / ((4 * u + 1) ^ 2 + (t / 2) ^ 2) ^ ((((k + 1 : ℕ) : ℝ) + 4) / 2)) := by
            have hr_ne : ((4 * u + 1) ^ 2 + x ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
              (Real.rpow_pos_of_pos hbase_x _).ne'
            field_simp [hr_ne]
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := t) (s := Ioi (t / 2))
      hnhds
      (eventually_of_mem hnhds fun x hx ↦
        (integrableOn_sigma_deriv_kernel k (lt_trans (half_pos ht) hx)).aestronglyMeasurable)
      (integrableOn_sigma_deriv_kernel k ht)
      (integrableOn_sigma_deriv_kernel (k + 1) ht).aestronglyMeasurable
      hbound
      ((integral_Ioi_majorant (k + 1) (half_pos ht)).1.const_mul ((1 / 8 : ℝ) * A))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu x hx ↦ hdiff u hu x hx)
    exact (hdom.2.const_mul 128).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds hfun)

private lemma iteratedDeriv_scaledDeltaIntegral_eq :
    ∀ (k : ℕ) {t : ℝ} (_ : 0 < t),
      iteratedDeriv k scaledDeltaIntegral t =
        128 * ∫ u in Ioi (0 : ℝ),
          sigma u * (4 * u + 1) * kernelNum k (4 * u + 1) t /
            ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2)
  | 0, t, _ => by
    simp only [iteratedDeriv_zero, kernelNum, mul_one, zero_add]
    rfl
  | k + 1, t, ht => by
    rw [iteratedDeriv_succ]
    exact (hasDerivAt_iteratedDeriv_scaledDeltaIntegral_of_eq
      (iteratedDeriv_scaledDeltaIntegral_eq k) ht).deriv

private lemma contDiffOn_scaledDeltaIntegral :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) scaledDeltaIntegral (Ioi 0) := by
  refine contDiffOn_of_differentiableOn_deriv (f := scaledDeltaIntegral) (n := (⊤ : ℕ∞))
    fun k _ x hx ↦ ?_
  have hd : DifferentiableWithinAt ℝ (iteratedDeriv k scaledDeltaIntegral) (Ioi 0) x :=
    (hasDerivAt_iteratedDeriv_scaledDeltaIntegral_of_eq
      (iteratedDeriv_scaledDeltaIntegral_eq k) hx).differentiableAt.differentiableWithinAt
  exact hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hx))
      (iteratedDerivWithin_of_isOpen isOpen_Ioi))
    (iteratedDerivWithin_of_isOpen isOpen_Ioi hx)

private lemma isBigO_iteratedDeriv_scaledDeltaIntegral (k : ℕ) :
    iteratedDeriv k scaledDeltaIntegral =O[atTop] (fun t : ℝ ↦ t ^ (-(k : ℝ) - 2)) := by
  obtain ⟨A, hA, hAb⟩ := exists_abs_iteratedDeriv_kernelNum_le k 0
  rw [isBigO_iff]
  refine ⟨16 * A, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [iteratedDeriv_scaledDeltaIntegral_eq k ht0, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 128), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  have hmaj := integral_Ioi_majorant k ht0
  have hint_le : ‖∫ u in Ioi (0 : ℝ),
      sigma u * (4 * u + 1) * kernelNum k (4 * u + 1) t /
        ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2)‖ ≤
      ∫ u in Ioi (0 : ℝ), (1 / 8) * A *
        ((4 * u + 1) / ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2)) := by
    refine norm_integral_le_of_norm_le (hmaj.1.const_mul ((1 / 8 : ℝ) * A)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hb1 : 1 ≤ 4 * u + 1 := by linarith
    have hbase : 0 < (4 * u + 1) ^ 2 + t ^ 2 := by positivity
    have hden_pos : 0 < ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2) := pow_pos hbase (k + 2)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (sigma_bounds u).1,
      abs_of_pos (by positivity : 0 < 4 * u + 1), abs_of_pos hden_pos]
    have hk0 : |kernelNum k (4 * u + 1) t| ≤ A * ((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) := by
      simpa [iteratedDeriv_zero] using hAb (4 * u + 1) hb1 t
    have hden_eq : (((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2) : ℝ) =
        ((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) *
          ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2) := by
      rw [← Real.rpow_add hbase, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rw [hden_eq]
    calc sigma u * (4 * u + 1) * |kernelNum k (4 * u + 1) t| /
          (((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) *
            ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2))
      _ ≤ (1 / 8) * (4 * u + 1) * (A * ((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2)) /
            (((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) *
              ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right (sigma_bounds u).2 (by positivity)) hk0
              (abs_nonneg _) (by positivity)) (by positivity)
      _ = (1 / 8) * A *
            ((4 * u + 1) / ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2)) := by
          have hr_ne : ((4 * u + 1) ^ 2 + t ^ 2) ^ ((k : ℝ) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos hbase _).ne'
          field_simp [hr_ne]
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at hint_le
  calc 128 * |∫ u in Ioi (0 : ℝ),
        sigma u * (4 * u + 1) * kernelNum k (4 * u + 1) t /
          ((4 * u + 1) ^ 2 + t ^ 2) ^ (k + 2)|
    _ ≤ 128 * ((1 / 8) * A * ∫ u in Ioi (0 : ℝ),
          (4 * u + 1) / ((4 * u + 1) ^ 2 + t ^ 2) ^ (((k : ℝ) + 4) / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by norm_num)
    _ ≤ 128 * ((1 / 8) * A * t ^ (-(k : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmaj.2 (by positivity)) (by norm_num)
    _ = 16 * A * t ^ (-(k : ℝ) - 2) := by ring

private lemma deltaIntegral_eq_scaled (t : ℝ) : deltaIntegral t = scaledDeltaIntegral (2 * t) :=
  deltaIntegral_eq_integral_sigma t

private lemma iteratedDeriv_comp_two_mul :
    ∀ (k : ℕ) {t : ℝ}, 0 < t →
      iteratedDeriv k (fun x : ℝ ↦ scaledDeltaIntegral (2 * x)) t =
        (2 : ℝ) ^ k * iteratedDeriv k scaledDeltaIntegral (2 * t)
  | 0, _, _ => by simp
  | k + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hfun : EqOn (iteratedDeriv k (fun x : ℝ ↦ scaledDeltaIntegral (2 * x)))
        (fun x : ℝ ↦ (2 : ℝ) ^ k * iteratedDeriv k scaledDeltaIntegral (2 * x)) (Ioi 0) :=
      fun x (hx : 0 < x) ↦ iteratedDeriv_comp_two_mul k hx
    have hnhds : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    have hdiff : HasDerivAt (iteratedDeriv k scaledDeltaIntegral)
        (iteratedDeriv (k + 1) scaledDeltaIntegral (2 * t)) (2 * t) := by
      rw [iteratedDeriv_succ]
      exact (hasDerivAt_iteratedDeriv_scaledDeltaIntegral_of_eq
        (iteratedDeriv_scaledDeltaIntegral_eq k) (by linarith)).differentiableAt.hasDerivAt
    have hmul := (hdiff.comp t ((hasDerivAt_id t).const_mul 2)).const_mul ((2 : ℝ) ^ k)
    rw [(hmul.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds hfun)).deriv,
      iteratedDeriv_succ]
    simp only [mul_one, pow_succ]
    ring

/-- Smoothness of `deltaIntegral` on `(0, ∞)`. -/
theorem contDiffOn_deltaIntegral :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) deltaIntegral (Ioi 0) := by
  have heq : deltaIntegral = fun t : ℝ ↦ scaledDeltaIntegral (2 * t) :=
    funext deltaIntegral_eq_scaled
  rw [heq]
  exact contDiffOn_scaledDeltaIntegral.comp (contDiff_const.mul contDiff_id).contDiffOn
    (fun t (ht : 0 < t) ↦ mul_pos zero_lt_two ht)

/-- Asymptotic bound $j^{(k)}(t) = O(t^{-k-2})$ as $t \to +\infty$ for all $k \ge 0$. -/
theorem isBigO_iteratedDeriv_deltaIntegral (k : ℕ) :
    iteratedDeriv k deltaIntegral =O[atTop] (fun t : ℝ ↦ t ^ (-(k : ℝ) - 2)) := by
  have hcomp := (isBigO_iteratedDeriv_scaledDeltaIntegral k).comp_tendsto
    (tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
  have hscale : ((fun t : ℝ ↦ t ^ (-(k : ℝ) - 2)) ∘ fun x : ℝ ↦ 2 * id x) =O[atTop]
      (fun t : ℝ ↦ t ^ (-(k : ℝ) - 2)) := by
    rw [isBigO_iff]
    refine ⟨(2 : ℝ) ^ (-(k : ℝ) - 2), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Function.comp_apply, id_eq, Real.mul_rpow zero_le_two (by linarith : 0 ≤ t),
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < t) _)]
  have hmul := (hcomp.const_mul_left ((2 : ℝ) ^ k)).trans hscale
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have heq : deltaIntegral = fun x : ℝ ↦ scaledDeltaIntegral (2 * x) :=
    funext deltaIntegral_eq_scaled
  rw [heq, iteratedDeriv_comp_two_mul k (by linarith)]
  rfl

/-- Quantitative bound $|j(t)| \le 1 / (2 t^2)$ for $t \ge 1$. -/
theorem abs_deltaIntegral_le {t : ℝ} (ht : 1 ≤ t) :
    |deltaIntegral t| ≤ 1 / (2 * t ^ 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hy : 0 < 2 * t := by linarith
  have hmaj := integral_Ioi_majorant 0 hy
  rw [deltaIntegral_eq_scaled, scaledDeltaIntegral, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 128)]
  have hint_le : ‖∫ u in Ioi (0 : ℝ),
      sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2‖ ≤
      ∫ u in Ioi (0 : ℝ), (1 / 8 : ℝ) *
        ((4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ (((0 : ℕ) + 4 : ℝ) / 2)) := by
    refine norm_integral_le_of_norm_le (hmaj.1.const_mul (1 / 8 : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sigma_bounds u).1,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hexp : (((0 : ℕ) + 4 : ℝ) / 2) = (2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_two, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (sigma_bounds u).2 (by positivity)
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at hint_le
  let H0 : ℝ → ℝ := fun u ↦ -(1 / 8) * ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ (-1 : ℝ)
  have hcont0 : ContinuousWithinAt H0 (Ici 0) 0 := by
    refine Continuous.continuousWithinAt ?_
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl ?_)
    have : 0 < (2 * t) ^ 2 := sq_pos_of_pos hy
    linarith [sq_nonneg (4 * u + 1)]
  have hderiv0 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt H0
      ((4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ (((0 : ℕ) + 4 : ℝ) / 2)) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have hbase : 0 < (4 * u + 1) ^ 2 + (2 * t) ^ 2 := by positivity
    have hq : HasDerivAt (fun x : ℝ ↦ (4 * x + 1) ^ 2 + (2 * t) ^ 2) (8 * (4 * u + 1)) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 4 * x + 1) 4 u := by
        simpa using ((hasDerivAt_id u).const_mul 4).add_const 1
      simpa using ((hlin.fun_pow 2).add_const ((2 * t) ^ 2)).congr_deriv (by ring)
    have hrpow := (hq.rpow_const (p := (-1 : ℝ)) (Or.inl hbase.ne')).const_mul (-(1 / 8 : ℝ))
    refine hrpow.congr_deriv ?_
    have hexp : (-1 : ℝ) - 1 = -(((0 : ℕ) + 4 : ℝ) / 2) := by norm_num
    rw [hexp, Real.rpow_neg hbase.le]
    field_simp
  have hlim0 : Tendsto H0 atTop (𝓝 0) := by
    have hbase_top : Tendsto (fun u : ℝ ↦ (4 * u + 1) ^ 2 + (2 * t) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop ((2 * t) ^ 2)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_right atTop 1
            (tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_id)))
    simpa [H0] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp hbase_top).const_mul
      (-(1 / 8 : ℝ))
  have hint0_val : ∫ u in Ioi (0 : ℝ),
      (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ (((0 : ℕ) + 4 : ℝ) / 2) = 0 - H0 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv0 hmaj.1 hlim0
  have hH0_le : 0 - H0 0 ≤ 1 / (32 * t ^ 2) := by
    dsimp [H0]
    have h1 : (4 * (0 : ℝ) + 1) ^ 2 + (2 * t) ^ 2 = 1 + 4 * t ^ 2 := by ring
    rw [h1, Real.rpow_neg (by positivity), Real.rpow_one]
    have hinv : (1 + 4 * t ^ 2)⁻¹ ≤ (4 * t ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have hrhs : (1 / 8 : ℝ) * (4 * t ^ 2)⁻¹ = 1 / (32 * t ^ 2) := by ring
    linarith
  have h2 : |∫ u in Ioi (0 : ℝ),
      sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2| ≤
      1 / 8 * (1 / (32 * t ^ 2)) := by
    rw [hint0_val] at hint_le
    exact le_trans hint_le (mul_le_mul_of_nonneg_left hH0_le (by norm_num))
  calc
    128 * |∫ u in Ioi (0 : ℝ),
        sigma u * (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 2|
      ≤ 128 * (1 / 8 * (1 / (32 * t ^ 2))) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 1 / (2 * t ^ 2) := by ring

/-- Quantitative bound $|j'(t)| \le 1 / t^3$ for $t \ge 1$. -/
theorem abs_deriv_deltaIntegral_le {t : ℝ} (ht : 1 ≤ t) :
    |deriv deltaIntegral t| ≤ 1 / t ^ 3 := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hy : 0 < 2 * t := by linarith
  have heq : deltaIntegral = fun x : ℝ ↦ scaledDeltaIntegral (2 * x) :=
    funext deltaIntegral_eq_scaled
  rw [← iteratedDeriv_one, heq, iteratedDeriv_comp_two_mul 1 ht0,
    iteratedDeriv_scaledDeltaIntegral_eq 1 hy, pow_one, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 128)]
  let H : ℝ → ℝ := fun u ↦ -(1 / 16) * ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ (-2 : ℝ)
  have hcont : ContinuousWithinAt H (Ici 0) 0 := by
    refine Continuous.continuousWithinAt ?_
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl ?_)
    have : 0 < (2 * t) ^ 2 := sq_pos_of_pos hy
    linarith [sq_nonneg (4 * u + 1)]
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt H ((4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 3) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have hbase : 0 < (4 * u + 1) ^ 2 + (2 * t) ^ 2 := by positivity
    have hq : HasDerivAt (fun x : ℝ ↦ (4 * x + 1) ^ 2 + (2 * t) ^ 2) (8 * (4 * u + 1)) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 4 * x + 1) 4 u := by
        simpa using ((hasDerivAt_id u).const_mul 4).add_const 1
      simpa using ((hlin.fun_pow 2).add_const ((2 * t) ^ 2)).congr_deriv (by ring)
    have hrpow := (hq.rpow_const (p := (-2 : ℝ)) (Or.inl hbase.ne')).const_mul (-(1 / 16 : ℝ))
    refine hrpow.congr_deriv ?_
    have hexp : (-2 : ℝ) - 1 = (-3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hbase.le]
    norm_cast
    field_simp
    norm_num
  have hlim : Tendsto H atTop (𝓝 0) := by
    have hbase_top : Tendsto (fun u : ℝ ↦ (4 * u + 1) ^ 2 + (2 * t) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop ((2 * t) ^ 2)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_right atTop 1
            (tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_id)))
    simpa [H] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hbase_top).const_mul
      (-(1 / 16 : ℝ))
  have hint_pos := integrableOn_Ioi_deriv_of_nonneg hcont hderiv
    (fun u (hu : 0 < u) ↦ by positivity) hlim
  have hint_val : ∫ u in Ioi (0 : ℝ), (4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 3 =
      0 - H 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_pos hlim
  have hint_le : ‖∫ u in Ioi (0 : ℝ),
      sigma u * (4 * u + 1) * kernelNum 1 (4 * u + 1) (2 * t) /
        ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 3‖ ≤
      ∫ u in Ioi (0 : ℝ), ((1 / 8 : ℝ) * (8 * t)) *
        ((4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 3) := by
    refine norm_integral_le_of_norm_le (hint_pos.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have h4u : 0 < 4 * u + 1 := by linarith
    have hbase : 0 < (4 * u + 1) ^ 2 + (2 * t) ^ 2 := by positivity
    have hk1 : |kernelNum 1 (4 * u + 1) (2 * t)| ≤ 8 * t := by
      simp only [kernelNum, deriv_const', zero_mul, zero_sub, Nat.cast_zero, zero_add]
      rw [abs_neg, abs_of_pos (by positivity)]
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (sigma_bounds u).1,
      abs_of_pos h4u, abs_of_pos (pow_pos hbase 3)]
    have hnum : sigma u * (4 * u + 1) * |kernelNum 1 (4 * u + 1) (2 * t)| ≤
        ((1 / 8 : ℝ) * (8 * t)) * (4 * u + 1) := by
      calc
        sigma u * (4 * u + 1) * |kernelNum 1 (4 * u + 1) (2 * t)|
            ≤ (1 / 8) * (4 * u + 1) * (8 * t) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (sigma_bounds u).2 h4u.le) hk1
                (abs_nonneg _) (by positivity)
        _ = ((1 / 8 : ℝ) * (8 * t)) * (4 * u + 1) := by ring
    calc
      sigma u * (4 * u + 1) * |kernelNum 1 (4 * u + 1) (2 * t)| /
          ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 3
        ≤ (((1 / 8 : ℝ) * (8 * t)) * (4 * u + 1)) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 3 :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((1 / 8 : ℝ) * (8 * t)) * ((4 * u + 1) / ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 3) := by ring
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul, hint_val] at hint_le
  have hH0 : 0 - H 0 ≤ 1 / (256 * t ^ 4) := by
    dsimp [H]
    have h1 : (4 * (0 : ℝ) + 1) ^ 2 + (2 * t) ^ 2 = 1 + 4 * t ^ 2 := by ring
    rw [h1, Real.rpow_neg (by positivity), Real.rpow_two]
    have hden : 16 * t ^ 4 ≤ (1 + 4 * t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
    have hinv : ((1 + 4 * t ^ 2) ^ 2)⁻¹ ≤ (16 * t ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) hden
    have hrhs : (1 / 16 : ℝ) * (16 * t ^ 4)⁻¹ = 1 / (256 * t ^ 4) := by ring
    linarith
  have hfinal := le_trans hint_le (mul_le_mul_of_nonneg_left hH0 (by positivity))
  calc
    2 * (128 * |∫ u in Ioi (0 : ℝ),
        sigma u * (4 * u + 1) * kernelNum 1 (4 * u + 1) (2 * t) /
          ((4 * u + 1) ^ 2 + (2 * t) ^ 2) ^ 3|)
      ≤ 2 * (128 * ((1 / 8 * (8 * t)) * (1 / (256 * t ^ 4)))) := by gcongr
    _ = 1 / t ^ 3 := by
        field_simp [ht0.ne']
        ring

end Papers.arxiv_2610_17349

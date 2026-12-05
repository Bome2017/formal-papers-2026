module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Saddle-Point Asymptotics for the Pure-Interaction IMF Propagator

This module formalizes the symmetric Beta-kernel integral `imfKernel` appearing in the
pure-interaction matrix elements of the interfering mean-field (IMF) propagator
(`arXiv:2606.30276v2`, `RESUMBIT.tex`, Section 3.1 lines 306–344, Section 4 lines 478–493, and
Appendix D lines 744–801), its vanishing-interaction identity via the Beta function, its `N → ∞`
asymptotics in both the boundary cases (`m = ±j`) and the interior saddle-point regime
(`m / j → B ∈ (-1, 1)`), its exact small-`A` derivative at `A = 0` (giving an auxiliary finite-`N`
pure-Kerr scaling shift vanishing at `N = 6`, i.e., `j = 3`), and the time-slicing exponential
limits and large-`j` effective interaction scaling factor.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_30276

open Complex Filter MeasureTheory Real intervalIntegral
open scoped Nat Topology

/-- Symmetric Beta-kernel integral for the pure-interaction interfering mean-field propagator,
indexed by `N = 2j` and `k = j - m` (`k ≤ N`), with saddle center `(N - 2k) / N`. -/
noncomputable def imfKernel (N k : ℕ) (A : ℝ) : ℂ :=
  (((N + 1).factorial : ℂ) /
    ((2 : ℂ) ^ (N + 1) * ((N - k).factorial : ℂ) * (k.factorial : ℂ))) *
    ∫ z₀ in (-1 : ℝ)..1,
      ((1 + z₀ : ℝ) : ℂ) ^ (N - k) * ((1 - z₀ : ℝ) : ℂ) ^ k *
        Complex.exp (Complex.I * (A : ℂ) * ((N : ℂ) / 2) *
          (((z₀ : ℂ) - (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ))) ^ 2))

/-- Definitional equation for `imfKernel`. -/
theorem imfKernel_def (N k : ℕ) (A : ℝ) :
    imfKernel N k A =
      (((N + 1).factorial : ℂ) /
        ((2 : ℂ) ^ (N + 1) * ((N - k).factorial : ℂ) * (k.factorial : ℂ))) *
        ∫ z₀ in (-1 : ℝ)..1,
          ((1 + z₀ : ℝ) : ℂ) ^ (N - k) * ((1 - z₀ : ℝ) : ℂ) ^ k *
            Complex.exp (Complex.I * (A : ℂ) * ((N : ℂ) / 2) *
              (((z₀ : ℂ) - (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ))) ^ 2)) := by
  rfl

/-- Symmetry of `imfKernel` under `k ↦ N - k` (i.e. `m ↦ -m`) via `z₀ ↦ -z₀`. -/
theorem imfKernel_symm (N k : ℕ) (hk : k ≤ N) (A : ℝ) :
    imfKernel N (N - k) A = imfKernel N k A := by
  rw [imfKernel_def, imfKernel_def]
  have hsub : N - (N - k) = k := Nat.sub_sub_self hk
  have hcenter : ((N : ℂ) - 2 * ((N - k : ℕ) : ℂ)) / (N : ℂ) =
      -(((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ)) := by
    rw [Nat.cast_sub hk]
    ring
  rw [hsub, hcenter]
  have hpref :
      ((N + 1).factorial : ℂ) /
        ((2 : ℂ) ^ (N + 1) * (k.factorial : ℂ) * ((N - k).factorial : ℂ)) =
      ((N + 1).factorial : ℂ) /
        ((2 : ℂ) ^ (N + 1) * ((N - k).factorial : ℂ) * (k.factorial : ℂ)) := by
    ring
  rw [hpref]
  congr 1
  have hint := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (1 : ℝ))
    (fun z₀ : ℝ ↦
      ((1 + z₀ : ℝ) : ℂ) ^ k * ((1 - z₀ : ℝ) : ℂ) ^ (N - k) *
        Complex.exp (Complex.I * (A : ℂ) * ((N : ℂ) / 2) *
          (((z₀ : ℂ) + (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ))) ^ 2)))
  simp only [neg_neg] at hint
  simp_rw [sub_neg_eq_add]
  rw [← hint]
  refine intervalIntegral.integral_congr fun z₀ _ ↦ ?_
  have hsq : ((-z₀ : ℝ) : ℂ) + (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ)) =
      -(((z₀ : ℂ) - (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ)))) := by
    push_cast; ring
  have h1 : ((1 + -z₀ : ℝ) : ℂ) = ((1 - z₀ : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((1 - -z₀ : ℝ) : ℂ) = ((1 + z₀ : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, hsq, neg_sq]
  ring

private lemma factorial_mul_prod_range_add_one (a b : ℕ) :
    (a.factorial : ℂ) * ∏ j ∈ Finset.range (b + 1), (((a + 1 : ℕ) : ℂ) + (j : ℂ)) =
      ((a + b + 1).factorial : ℂ) := by
  induction b with
  | zero =>
    simp [Nat.factorial_succ]
    ring
  | succ b ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih,
      show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Nat.factorial_succ (a + b + 1)]
    push_cast
    ring

/-- Beta-integral evaluation of `∫ z in (-1)..1, (1 + z)^a * (1 - z)^b`. -/
theorem integral_one_add_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ z in (-1 : ℝ)..1, (1 + z) ^ a * (1 - z) ^ b =
      (2 : ℝ) ^ (a + b + 1) * ((a.factorial : ℝ) * (b.factorial : ℝ)) /
        ((a + b + 1).factorial : ℝ) := by
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := (2 : ℝ)) (d := (-1 : ℝ)) (fun z : ℝ ↦ (1 + z) ^ a * (1 - z) ^ b) two_ne_zero
  have hlim1 : (2 : ℝ) * 0 + -1 = -1 := by norm_num
  have hlim2 : (2 : ℝ) * 1 + -1 = 1 := by norm_num
  rw [hlim1, hlim2] at hsub
  have heq : ∫ z in (-1 : ℝ)..1, (1 + z) ^ a * (1 - z) ^ b =
      (2 : ℝ) ^ (a + b + 1) * ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b := by
    have h2 : (2 : ℝ) * ∫ u in (0 : ℝ)..1,
        (1 + (2 * u + -1)) ^ a * (1 - (2 * u + -1)) ^ b =
        ∫ z in (-1 : ℝ)..1, (1 + z) ^ a * (1 - z) ^ b := by
      have := congrArg ((2 : ℝ) * ·) hsub
      simpa [smul_eq_mul] using this
    rw [← h2]
    calc
      (2 : ℝ) * ∫ u in (0 : ℝ)..1, (1 + (2 * u + -1)) ^ a * (1 - (2 * u + -1)) ^ b
          = (2 : ℝ) * ∫ u in (0 : ℝ)..1, (2 : ℝ) ^ (a + b) * (u ^ a * (1 - u) ^ b) := by
        congr 1
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [show 1 + (2 * u + -1) = 2 * u by ring, show 1 - (2 * u + -1) = 2 * (1 - u) by ring,
          mul_pow, mul_pow, pow_add]
        ring
      _ = (2 : ℝ) ^ (a + b + 1) * ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b := by
        rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← pow_succ']
  rw [heq]
  rw [← Complex.ofReal_inj]
  push_cast
  have hintC :
      (((∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b : ℝ) : ℂ)) =
        Complex.betaIntegral ((a + 1 : ℕ) : ℂ) ((b + 1 : ℕ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have ha : (((a + 1 : ℕ) : ℂ) - 1) = (a : ℂ) := by push_cast; ring
    have hb : (((b + 1 : ℕ) : ℂ) - 1) = (b : ℂ) := by push_cast; ring
    rw [ha, hb, Complex.cpow_natCast, Complex.cpow_natCast]
    push_cast
    ring
  rw [hintC]
  have hu : 0 < (((a + 1 : ℕ) : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    positivity
  rw [show ((b + 1 : ℕ) : ℂ) = (b : ℂ) + 1 by push_cast; ring]
  rw [Complex.betaIntegral_eval_nat_add_one_right hu b]
  have hden := factorial_mul_prod_range_add_one a b
  have hne : ((a + b + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha_ne : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_ne : (∏ j ∈ Finset.range (b + 1), (((a + 1 : ℕ) : ℂ) + (j : ℂ))) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hden
    exact hne hden.symm
  have h1 : (b.factorial : ℂ) /
      (∏ j ∈ Finset.range (b + 1), (((a + 1 : ℕ) : ℂ) + (j : ℂ))) =
      ((a.factorial : ℂ) * (b.factorial : ℂ)) / ((a + b + 1).factorial : ℂ) := by
    rw [← hden, div_eq_div_iff hprod_ne (mul_ne_zero ha_ne hprod_ne)]
    ring
  rw [h1]
  ring

/-- For vanishing interaction `A = 0` and `k ≤ N`, `imfKernel N k 0 = 1`. -/
@[simp]
theorem imfKernel_zero (N k : ℕ) (hk : k ≤ N) : imfKernel N k 0 = 1 := by
  rw [imfKernel_def]
  have hint :
      (∫ z₀ in (-1 : ℝ)..1,
        ((1 + z₀ : ℝ) : ℂ) ^ (N - k) * ((1 - z₀ : ℝ) : ℂ) ^ k *
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * ((N : ℂ) / 2) *
            (((z₀ : ℂ) - (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ))) ^ 2))) =
        (((∫ z₀ in (-1 : ℝ)..1, (1 + z₀) ^ (N - k) * (1 - z₀) ^ k : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun z₀ _ ↦ ?_
    simp
  rw [hint, integral_one_add_pow_mul_one_sub_pow (N - k) k]
  have hadd : N - k + k + 1 = N + 1 := by omega
  rw [hadd]
  push_cast
  have hden : ((N + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha : ((N - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 : ℂ) ^ (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

private lemma imfKernel_top_eq (N : ℕ) (hN : 1 ≤ N) (A : ℝ) :
    imfKernel N 0 A =
      (((N : ℂ) + 1) / (2 * (N : ℂ))) *
        ∫ u in (0 : ℝ)..(2 * (N : ℝ)),
          (((1 - u / (2 * (N : ℝ))) ^ N : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((A * u ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ)) := by
  rw [imfKernel_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpref :
      ((N + 1).factorial : ℂ) /
          ((2 : ℂ) ^ (N + 1) * ((N - 0).factorial : ℂ) * ((0 : ℕ).factorial : ℂ)) =
        (((N : ℂ) + 1) / (2 : ℂ) ^ (N + 1)) := by
    rw [Nat.sub_zero, Nat.factorial_zero, Nat.factorial_succ N]
    push_cast
    have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    field_simp
  rw [hpref]
  have hcenter : (((N : ℂ) - 2 * ((0 : ℕ) : ℂ)) / (N : ℂ)) = 1 := by
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact div_self hN0C
  let f : ℝ → ℂ := fun z₀ ↦
    ((1 + z₀ : ℝ) : ℂ) ^ N *
      Complex.exp (Complex.I * (A : ℂ) * ((N : ℂ) / 2) * (((z₀ : ℂ) - 1) ^ 2))
  have hint1 :
      (∫ z₀ in (-1 : ℝ)..1,
        ((1 + z₀ : ℝ) : ℂ) ^ (N - 0) * ((1 - z₀ : ℝ) : ℂ) ^ 0 *
          Complex.exp (Complex.I * (A : ℂ) * ((N : ℂ) / 2) *
            (((z₀ : ℂ) - (((N : ℂ) - 2 * ((0 : ℕ) : ℂ)) / (N : ℂ))) ^ 2))) =
        ∫ z₀ in (-1 : ℝ)..1, f z₀ := by
    rw [Nat.sub_zero, hcenter]
    refine intervalIntegral.integral_congr fun z₀ _ ↦ ?_
    simp [f]
  rw [hint1]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (2 * (N : ℝ)))
    (c := -(N : ℝ)⁻¹) (d := (1 : ℝ)) f (neg_ne_zero.mpr (inv_ne_zero hN0))
  have hl1 : -(N : ℝ)⁻¹ * 0 + 1 = 1 := by ring
  have hl2 : -(N : ℝ)⁻¹ * (2 * (N : ℝ)) + 1 = -1 := by field_simp; ring
  rw [hl1, hl2, intervalIntegral.integral_symm (-1) 1, inv_neg, inv_inv, neg_smul,
    smul_neg, neg_neg, real_smul, Complex.ofReal_natCast] at hsub
  have hint2 : ∫ z₀ in (-1 : ℝ)..1, f z₀ =
      (N : ℂ)⁻¹ * ∫ u in (0 : ℝ)..(2 * (N : ℝ)), f (-(N : ℝ)⁻¹ * u + 1) := by
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hN0C, one_mul]
  rw [hint2]
  have hint3 :
      ∫ u in (0 : ℝ)..(2 * (N : ℝ)), f (-(N : ℝ)⁻¹ * u + 1) =
        (2 : ℂ) ^ N * ∫ u in (0 : ℝ)..(2 * (N : ℝ)),
          (((1 - u / (2 * (N : ℝ))) ^ N : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((A * u ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [f]
    have h1 : ((1 + (-(N : ℝ)⁻¹ * u + 1) : ℝ) : ℂ) =
        (2 : ℂ) * ((1 - u / (2 * (N : ℝ)) : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    have h2 : (((-(N : ℝ)⁻¹ * u + 1 : ℝ) : ℂ) - 1) ^ 2 =
        ((u ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    have h3 : Complex.I * (A : ℂ) * ((N : ℂ) / 2) * ((u ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) =
        Complex.I * ((A * u ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [h1, h2, h3, mul_pow, ← Complex.ofReal_pow]
    ring
  rw [hint3, ← mul_assoc, ← mul_assoc]
  congr 1
  have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
  field_simp
  ring

/-- Boundary asymptotics at the north pole `m = j` (`k = 0`). -/
theorem tendsto_imfKernel_top (A : ℝ) :
    Tendsto (fun N : ℕ ↦ imfKernel N 0 A) atTop (𝓝 1) := by
  let g : ℕ → ℝ → ℂ := fun N u ↦
    (((1 - u / (2 * (N : ℝ))) ^ N : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((A * u ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ))
  let F : ℕ → ℝ → ℂ := fun N u ↦
    Set.indicator (Set.Ioc 0 (2 * (N : ℝ))) (g N) u
  have hF_meas : ∀ N : ℕ,
      AEStronglyMeasurable (F N) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro N
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hbound_int : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hF_bound : ∀ N : ℕ, ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖F N u‖ ≤ Real.exp (-(1 / 2 : ℝ) * u) := by
    intro N
    filter_upwards with u
    by_cases hu : u ∈ Set.Ioc 0 (2 * (N : ℝ))
    · dsimp only [F, g]
      rw [Set.indicator_of_mem hu, norm_mul, mul_comm Complex.I _,
        Complex.norm_exp_ofReal_mul_I]
      rw [mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hnonneg : 0 ≤ 1 - u / (2 * (N : ℝ)) := by
        rcases eq_or_lt_of_le hNpos with hN0 | hNgt
        · rw [← hN0, mul_zero, div_zero, sub_zero]; norm_num
        · have : u / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hu.2
          linarith
      rw [abs_of_nonneg (pow_nonneg hnonneg N)]
      have hle : 1 - u / (2 * (N : ℝ)) ≤ Real.exp (-(u / (2 * (N : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(u / (2 * (N : ℝ))))]
      calc (1 - u / (2 * (N : ℝ))) ^ N
          ≤ (Real.exp (-(u / (2 * (N : ℝ))))) ^ N := pow_le_pow_left₀ hnonneg hle N
        _ = Real.exp ((N : ℝ) * -(u / (2 * (N : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(1 / 2 : ℝ) * u) := by
          apply Real.exp_le_exp.mpr
          rcases Nat.eq_zero_or_pos N with rfl | hNpos'
          · exfalso
            simp only [Nat.cast_zero, mul_zero, Set.mem_Ioc] at hu
            linarith
          · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos'.ne'
            rw [show (N : ℝ) * -(u / (2 * (N : ℝ))) = -(1 / 2 : ℝ) * u by
              field_simp]
    · dsimp only [F]
      rw [Set.indicator_of_notMem hu, norm_zero]
      exact (Real.exp_pos _).le
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun N : ℕ ↦ F N u) atTop (𝓝 ((Real.exp (-(1 / 2 : ℝ) * u) : ℝ) : ℂ)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun u hu ↦ ?_
    rw [Set.mem_Ioi] at hu
    have hev : ∀ᶠ N : ℕ in atTop, F N u = g N u := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (u / 2) + 1)] with N hN
      have hle : u ≤ 2 * (N : ℝ) := by
        have h1 : u / 2 ≤ (Nat.ceil (u / 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (u / 2) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) hN
        linarith
      exact Set.indicator_of_mem (⟨hu, hle⟩ : u ∈ Set.Ioc 0 (2 * (N : ℝ))) _
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hbase : Tendsto (fun N : ℕ ↦ (1 - u / (2 * (N : ℝ))) ^ N) atTop
        (𝓝 (Real.exp (-(1 / 2 : ℝ) * u))) := by
      have h1 := Real.tendsto_one_add_div_pow_exp (-(1 / 2 : ℝ) * u)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      congr 1
      ring
    have hexp_arg : Tendsto (fun N : ℕ ↦ A * u ^ 2 / (2 * (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hexp : Tendsto (fun N : ℕ ↦
        Complex.exp (Complex.I * ((A * u ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ))) atTop (𝓝 1) := by
      have hcont : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) := by fun_prop
      have hlim := (hcont.tendsto 0).comp hexp_arg
      simpa [Function.comp_def] using hlim
    have hmul := ((Complex.continuous_ofReal.tendsto _).comp hbase).mul hexp
    simpa [g, Function.comp_def] using hmul
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), F N u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-(1 / 2 : ℝ) * u) : ℝ) : ℂ))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u)) hF_meas hbound_int hF_bound hF_lim
  have hint_val : (∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-(1 / 2 : ℝ) * u) : ℝ) : ℂ)) = 2 := by
    have hR := _root_.integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u))
    change ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-(1 / 2 : ℝ) * u) : ℂ) = 2
    have hR' : (∫ u in Set.Ioi (0 : ℝ), (Real.exp (-(1 / 2 : ℝ) * u) : ℂ)) =
        ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u) : ℝ) : ℂ) := by
      simpa [RCLike.ofReal_real_eq_id] using hR
    rw [hR', integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]
    norm_num
  rw [hint_val] at hint_lim
  have hpref_lim :
      Tendsto (fun N : ℕ ↦ (((N : ℂ) + 1) / (2 * (N : ℂ)))) atTop (𝓝 (1 / 2 : ℂ)) := by
    have hr : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (2 * (N : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)⁻¹) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
        (tendsto_const_nhds.add hinv).div_const 2
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hc := (Complex.continuous_ofReal.tendsto _).comp hr
    simpa [Function.comp_def] using hc
  have hprod := hpref_lim.mul hint_lim
  rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [imfKernel_top_eq N hN A]
  congr 1
  dsimp only [F, g]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]

/-- Boundary asymptotics at the south pole `m = -j` (`k = N`), deduced by symmetry. -/
theorem tendsto_imfKernel_bot (A : ℝ) :
    Tendsto (fun N : ℕ ↦ imfKernel N N A) atTop (𝓝 1) := by
  have hsymm : (fun N : ℕ ↦ imfKernel N N A) = (fun N : ℕ ↦ imfKernel N 0 A) := by
    ext N
    simpa only [Nat.sub_zero] using imfKernel_symm N 0 (Nat.zero_le N) A
  rw [hsymm]
  exact tendsto_imfKernel_top A

private lemma saddle_log_upper_bound {b₀ t : ℝ} (hb₀ : b₀ ∈ Set.Ioo (-1 : ℝ) 1)
    (ht : t ∈ Set.Ioo (-(1 + b₀)) (1 - b₀)) :
    (1 + b₀) * Real.log (1 + t / (1 + b₀)) + (1 - b₀) * Real.log (1 - t / (1 - b₀)) ≤
      -t ^ 2 / 4 := by
  have hb1 : 0 < 1 + b₀ := by linarith [hb₀.1]
  have hb2 : 0 < 1 - b₀ := by linarith [hb₀.2]
  let D : Set ℝ := Set.Ioo (-(1 + b₀)) (1 - b₀)
  let k : ℝ → ℝ := fun x ↦
    (1 + b₀) * Real.log (1 + x / (1 + b₀)) + (1 - b₀) * Real.log (1 - x / (1 - b₀)) + x ^ 2 / 4
  let k' : ℝ → ℝ := fun x ↦ (1 + b₀) / (1 + b₀ + x) - (1 - b₀) / (1 - b₀ - x) + x / 2
  let k'' : ℝ → ℝ := fun x ↦
    -((1 + b₀) / (1 + b₀ + x) ^ 2) - (1 - b₀) / (1 - b₀ - x) ^ 2 + 1 / 2
  have hk_deriv : ∀ x ∈ D, HasDerivAt k (k' x) x := by
    intro x hx
    have hx1 : 0 < 1 + b₀ + x := by linarith [hx.1]
    have hx2 : 0 < 1 - b₀ - x := by linarith [hx.2]
    have harg1 : 1 + x / (1 + b₀) ≠ 0 := by
      rw [show 1 + x / (1 + b₀) = (1 + b₀ + x) / (1 + b₀) by field_simp]
      exact div_ne_zero hx1.ne' hb1.ne'
    have harg2 : 1 - x / (1 - b₀) ≠ 0 := by
      rw [show 1 - x / (1 - b₀) = (1 - b₀ - x) / (1 - b₀) by field_simp]
      exact div_ne_zero hx2.ne' hb2.ne'
    have d1 : HasDerivAt (fun x : ℝ ↦ 1 + x / (1 + b₀)) (1 / (1 + b₀)) x := by
      simpa using ((hasDerivAt_id x).div_const (1 + b₀)).const_add 1
    have d2 : HasDerivAt (fun x : ℝ ↦ 1 - x / (1 - b₀)) (-(1 / (1 - b₀))) x := by
      simpa using ((hasDerivAt_id x).div_const (1 - b₀)).const_sub 1
    have dl1 : HasDerivAt (fun x : ℝ ↦ (1 + b₀) * Real.log (1 + x / (1 + b₀)))
        ((1 + b₀) / (1 + b₀ + x)) x := by
      convert (d1.log harg1).const_mul (1 + b₀) using 1
      field_simp
    have dl2 : HasDerivAt (fun x : ℝ ↦ (1 - b₀) * Real.log (1 - x / (1 - b₀)))
        (-((1 - b₀) / (1 - b₀ - x))) x := by
      convert (d2.log harg2).const_mul (1 - b₀) using 1
      field_simp
    have dq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (x / 2) x := by
      convert ((hasDerivAt_pow 2 x).div_const 4) using 1; ring
    convert (dl1.add dl2).add dq using 1
  have hk'_deriv : ∀ x ∈ D, HasDerivAt k' (k'' x) x := by
    intro x hx
    have ha : HasDerivAt (fun x : ℝ ↦ 1 + b₀ + x) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 + b₀)
    have hb : HasDerivAt (fun x : ℝ ↦ 1 - b₀ - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 - b₀)
    have d1 : HasDerivAt (fun x : ℝ ↦ (1 + b₀) / (1 + b₀ + x))
        (-((1 + b₀) / (1 + b₀ + x) ^ 2)) x := by
      convert (ha.inv (by linarith [hx.1])).const_mul (1 + b₀) using 1
      · ext y; simp [div_eq_mul_inv]
      · ring
    have d2 : HasDerivAt (fun x : ℝ ↦ (1 - b₀) / (1 - b₀ - x))
        ((1 - b₀) / (1 - b₀ - x) ^ 2) x := by
      convert (hb.inv (by linarith [hx.2])).const_mul (1 - b₀) using 1
      · ext y; simp [div_eq_mul_inv]
      · ring
    have d3 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    convert (d1.sub d2).add d3 using 1
  have hk''_nonpos : ∀ x ∈ D, k'' x ≤ 0 := by
    intro x hx
    have hx1_pos : 0 < 1 + b₀ + x := by linarith [hx.1]
    have hx2_pos : 0 < 1 - b₀ - x := by linarith [hx.2]
    have hq1 : (1 + b₀) / 4 ≤ (1 + b₀) / (1 + b₀ + x) ^ 2 :=
      div_le_div_of_nonneg_left hb1.le (sq_pos_of_pos hx1_pos)
        (by nlinarith [show 1 + b₀ + x < 2 by linarith [hx.2]])
    have hq2 : (1 - b₀) / 4 ≤ (1 - b₀) / (1 - b₀ - x) ^ 2 :=
      div_le_div_of_nonneg_left hb2.le (sq_pos_of_pos hx2_pos)
        (by nlinarith [show 1 - b₀ - x < 2 by linarith [hx.1]])
    dsimp only [k'']; linarith
  have hk'_anti : AntitoneOn k' D := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _) (f' := k'')
      (continuousOn_of_forall_continuousAt fun x hx ↦ (hk'_deriv x hx).continuousAt) ?_ ?_
    · intro x hx; rw [isOpen_Ioo.interior_eq] at hx; exact (hk'_deriv x hx).hasDerivWithinAt
    · intro x hx; rw [isOpen_Ioo.interior_eq] at hx; exact hk''_nonpos x hx
  have h0D : (0 : ℝ) ∈ D := ⟨by linarith, by linarith⟩
  have hk'0 : k' 0 = 0 := by
    dsimp only [k']
    rw [add_zero, sub_zero, zero_div, add_zero, div_self hb1.ne', div_self hb2.ne', sub_self]
  have hk0 : k 0 = 0 := by dsimp only [k]; simp
  have hk_le : k t ≤ 0 := by
    rcases le_total 0 t with ht0 | ht0
    · have hsub : Set.Icc (0 : ℝ) t ⊆ D := fun x hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
      have hk_anti : AntitoneOn k (Set.Icc (0 : ℝ) t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (f' := k')
          (continuousOn_of_forall_continuousAt fun x hx ↦ (hk_deriv x (hsub hx)).continuousAt)
          ?_ ?_
        · intro x hx; exact (hk_deriv x (hsub (interior_subset hx))).hasDerivWithinAt
        · intro x hx
          rw [← hk'0]
          exact hk'_anti h0D (hsub (interior_subset hx)) (interior_subset hx).1
      rw [← hk0]; exact hk_anti (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    · have hsub : Set.Icc t (0 : ℝ) ⊆ D := fun x hx ↦
        ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩
      have hk_mono : MonotoneOn k (Set.Icc t (0 : ℝ)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 0) (f' := k')
          (continuousOn_of_forall_continuousAt fun x hx ↦ (hk_deriv x (hsub hx)).continuousAt)
          ?_ ?_
        · intro x hx; exact (hk_deriv x (hsub (interior_subset hx))).hasDerivWithinAt
        · intro x hx
          rw [← hk'0]
          exact hk'_anti (hsub (interior_subset hx)) h0D (interior_subset hx).2
      rw [← hk0]; exact hk_mono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  dsimp only [k] at hk_le; linarith

private lemma abs_log_one_add_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x + x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  let g' : ℝ → ℝ := fun t ↦ t ^ 2 / (1 + t)
  have ht_abs : ∀ t ∈ Set.uIcc (0 : ℝ) x, |t| ≤ |x| := by
    intro t ht
    rcases le_total 0 x with hx0 | hx0
    · rw [Set.uIcc_of_le hx0] at ht; rw [abs_of_nonneg hx0, abs_of_nonneg ht.1]; exact ht.2
    · rw [Set.uIcc_of_ge hx0] at ht; rw [abs_of_nonpos hx0, abs_of_nonpos ht.2]; linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivWithinAt g (g' t) (Set.uIcc (0 : ℝ) x) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [(abs_le.mp ((ht_abs t ht).trans hx)).1]
    have d0 : HasDerivAt (fun y : ℝ ↦ y) 1 t := hasDerivAt_id t
    have d1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1t
    have d2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have d : HasDerivAt g (g' t) t := by
      convert (d1.sub d0).add d2 using 1
      dsimp only [g']; field_simp; ring
    exact d.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) x, ‖g' t‖ ≤ 2 * |x| ^ 2 := by
    intro t ht
    have htab := ht_abs t ht
    have h1t_ge : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.mp (htab.trans hx)).1]
    have htsq : t ^ 2 ≤ |x| ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) htab 2
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos (by linarith)]
    exact (div_le_div₀ (sq_nonneg _) htsq (by norm_num) h1t_ge).trans_eq (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_uIcc 0 x) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  simpa [g, pow_succ, mul_assoc] using hmvt

private lemma factorial_eq_stirlingSeq_mul {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
  rw [Stirling.stirlingSeq]
  have h1 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 :=
    pow_ne_zero n (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Real.exp_pos 1).ne')
  field_simp

private lemma imfKernel_interior_split {N a b : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = N) (A : ℝ) :
    imfKernel N b A =
      ((((N : ℝ) + 1) / (N : ℝ)) *
        (Stirling.stirlingSeq N / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) /
        Real.sqrt (1 - (((N : ℝ) - 2 * (b : ℝ)) / (N : ℝ)) ^ 2) : ℂ) *
      ∫ u in (-Real.sqrt ((N : ℝ) / 2) * (1 + ((N : ℝ) - 2 * (b : ℝ)) / (N : ℝ)))..
             (Real.sqrt ((N : ℝ) / 2) * (1 - ((N : ℝ) - 2 * (b : ℝ)) / (N : ℝ))),
        (((1 + u / (Real.sqrt ((N : ℝ) / 2) * (1 + ((N : ℝ) - 2 * (b : ℝ)) / (N : ℝ)))) ^ a *
          (1 - u / (Real.sqrt ((N : ℝ) / 2) * (1 - ((N : ℝ) - 2 * (b : ℝ)) / (N : ℝ)))) ^ b : ℝ) :
            ℂ) *
          Complex.exp (Complex.I * (A : ℂ) * (u : ℂ) ^ 2) := by
  have hbN : b ≤ N := by omega
  have hsub_eq : N - b = a := by omega
  set B : ℝ := ((N : ℝ) - 2 * (b : ℝ)) / (N : ℝ)
  set j : ℝ := (N : ℝ) / 2
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1B : 1 + B = 2 * (a : ℝ) / (N : ℝ) := by
    dsimp only [B]; rw [show (a : ℝ) = (N : ℝ) - (b : ℝ) by rw [← hsub_eq, Nat.cast_sub hbN]]
    field_simp; ring
  have h1mB : 1 - B = 2 * (b : ℝ) / (N : ℝ) := by dsimp only [B]; field_simp; ring
  have h1B_pos : 0 < 1 + B := by rw [h1B]; positivity
  have h1mB_pos : 0 < 1 - B := by rw [h1mB]; positivity
  have hj_pos : 0 < j := by dsimp only [j]; positivity
  have hsqj_pos : 0 < Real.sqrt j := Real.sqrt_pos.mpr hj_pos
  let f : ℝ → ℂ := fun z₀ ↦
    (((1 + z₀) ^ a * (1 - z₀) ^ b : ℝ) : ℂ) *
      Complex.exp (Complex.I * (A : ℂ) * (j : ℂ) * ((z₀ : ℂ) - (B : ℂ)) ^ 2)
  have himf : imfKernel N b A =
      (((N + 1).factorial : ℝ) /
        ((2 : ℝ) ^ (N + 1) * (a.factorial : ℝ) * (b.factorial : ℝ)) : ℂ) *
        ∫ z₀ in (-1 : ℝ)..1, f z₀ := by
    rw [imfKernel_def, hsub_eq]; push_cast; congr 1
    refine intervalIntegral.integral_congr fun z₀ _ ↦ ?_; simp [f, j, B]
  rw [himf]
  have hsub_int := intervalIntegral.integral_comp_mul_add
    (a := -Real.sqrt j * (1 + B)) (b := Real.sqrt j * (1 - B))
    (c := (Real.sqrt j)⁻¹) (d := B) f (inv_ne_zero hsqj_pos.ne')
  rw [show (Real.sqrt j)⁻¹ * (-Real.sqrt j * (1 + B)) + B = -1 by field_simp [hsqj_pos.ne']; ring,
    show (Real.sqrt j)⁻¹ * (Real.sqrt j * (1 - B)) + B = 1 by field_simp [hsqj_pos.ne']; ring,
    inv_inv, real_smul] at hsub_int
  have hint_factor :
      ∫ z₀ in (-1 : ℝ)..1, f z₀ =
        (((Real.sqrt j)⁻¹ * ((1 + B) ^ a * (1 - B) ^ b) : ℝ) : ℂ) *
          ∫ u in (-Real.sqrt j * (1 + B))..(Real.sqrt j * (1 - B)),
            (((1 + u / (Real.sqrt j * (1 + B))) ^ a *
              (1 - u / (Real.sqrt j * (1 - B))) ^ b : ℝ) : ℂ) *
              Complex.exp (Complex.I * (A : ℂ) * (u : ℂ) ^ 2) := by
    have h1 : ∫ z₀ in (-1 : ℝ)..1, f z₀ = (((Real.sqrt j)⁻¹ : ℝ) : ℂ) *
        ∫ u in (-Real.sqrt j * (1 + B))..(Real.sqrt j * (1 - B)),
          f ((Real.sqrt j)⁻¹ * u + B) := by
      rw [hsub_int, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqj_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [h1, Complex.ofReal_mul, mul_assoc]; congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_; simp only [f]
    have ha_eq : 1 + ((Real.sqrt j)⁻¹ * u + B) = (1 + B) * (1 + u / (Real.sqrt j * (1 + B))) := by
      field_simp [hsqj_pos.ne', h1B_pos.ne']; ring
    have hb_eq : 1 - ((Real.sqrt j)⁻¹ * u + B) = (1 - B) * (1 - u / (Real.sqrt j * (1 - B))) := by
      field_simp [hsqj_pos.ne', h1mB_pos.ne']; ring
    have hexp_eq :
        (j : ℂ) * ((((Real.sqrt j)⁻¹ * u + B : ℝ) : ℂ) - (B : ℂ)) ^ 2 = (u : ℂ) ^ 2 := by
      rw [show (j : ℂ) = ((Real.sqrt j : ℝ) : ℂ) ^ 2 by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hj_pos.le]]
      push_cast
      have hsqC : (Real.sqrt j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqj_pos.ne'
      field_simp; ring
    rw [ha_eq, hb_eq, mul_pow, mul_pow, mul_assoc (Complex.I * (A : ℂ)) (j : ℂ), hexp_eq]
    push_cast; ring
  rw [hint_factor, ← mul_assoc]; congr 1
  have hsq1mB2 : Real.sqrt (1 - B ^ 2) = 2 * Real.sqrt ((a : ℝ) * (b : ℝ)) / (N : ℝ) := by
    rw [show 1 - B ^ 2 = (1 + B) * (1 - B) by ring, h1B, h1mB,
      show (2 * (a : ℝ) / (N : ℝ)) * (2 * (b : ℝ) / (N : ℝ)) =
        ((2 : ℝ) ^ 2 * ((a : ℝ) * (b : ℝ))) / (N : ℝ) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsq_ratio : Real.sqrt (2 * (N : ℝ)) /
      (Real.sqrt (2 * (a : ℝ)) * Real.sqrt (2 * (b : ℝ)) * Real.sqrt j) =
      1 / Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, mul_pow, div_pow, one_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hj_pos.le, Real.sq_sqrt (by positivity)]
    dsimp only [j]; field_simp
  have hexp_comb : ((N : ℝ) / Real.exp 1) ^ N /
      (((a : ℝ) / Real.exp 1) ^ a * ((b : ℝ) / Real.exp 1) ^ b) *
      ((1 + B) ^ a * (1 - B) ^ b) = (2 : ℝ) ^ N := by
    rw [h1B, h1mB]; simp only [div_pow, mul_pow]
    have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    rw [show (N : ℝ) ^ N = (N : ℝ) ^ a * (N : ℝ) ^ b by rw [← pow_add, hab],
      show Real.exp 1 ^ N = Real.exp 1 ^ a * Real.exp 1 ^ b by rw [← pow_add, hab],
      show (2 : ℝ) ^ N = (2 : ℝ) ^ a * (2 : ℝ) ^ b by rw [← pow_add, hab]]
    field_simp
  have hreal_pref :
      (((N + 1).factorial : ℝ) /
        ((2 : ℝ) ^ (N + 1) * (a.factorial : ℝ) * (b.factorial : ℝ))) *
        ((Real.sqrt j)⁻¹ * ((1 + B) ^ a * (1 - B) ^ b)) =
      ((N : ℝ) + 1) / (N : ℝ) *
        (Stirling.stirlingSeq N / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) /
        Real.sqrt (1 - B ^ 2) := by
    rw [Nat.factorial_succ N, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      factorial_eq_stirlingSeq_mul hN, factorial_eq_stirlingSeq_mul ha,
      factorial_eq_stirlingSeq_mul hb]
    calc (((N : ℝ) + 1) * (Stirling.stirlingSeq N * Real.sqrt (2 * (N : ℝ)) *
            ((N : ℝ) / Real.exp 1) ^ N)) /
          ((2 : ℝ) ^ (N + 1) * (Stirling.stirlingSeq a * Real.sqrt (2 * (a : ℝ)) *
            ((a : ℝ) / Real.exp 1) ^ a) *
            (Stirling.stirlingSeq b * Real.sqrt (2 * (b : ℝ)) * ((b : ℝ) / Real.exp 1) ^ b)) *
          ((Real.sqrt j)⁻¹ * ((1 + B) ^ a * (1 - B) ^ b))
        = ((N : ℝ) + 1) *
            (Stirling.stirlingSeq N / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
            (Real.sqrt (2 * (N : ℝ)) /
              (Real.sqrt (2 * (a : ℝ)) * Real.sqrt (2 * (b : ℝ)) * Real.sqrt j)) *
            (((N : ℝ) / Real.exp 1) ^ N /
              (((a : ℝ) / Real.exp 1) ^ a * ((b : ℝ) / Real.exp 1) ^ b) *
              ((1 + B) ^ a * (1 - B) ^ b)) / (2 : ℝ) ^ (N + 1) := by ring
      _ = ((N : ℝ) + 1) *
            (Stirling.stirlingSeq N / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) *
            (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) * (2 : ℝ) ^ N / (2 : ℝ) ^ (N + 1) := by
          rw [hsq_ratio, hexp_comb]
      _ = ((N : ℝ) + 1) / (N : ℝ) *
            (Stirling.stirlingSeq N / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) /
            (2 * Real.sqrt ((a : ℝ) * (b : ℝ)) / (N : ℝ)) := by
          rw [pow_succ']
          have hsqab : Real.sqrt ((a : ℝ) * (b : ℝ)) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          have h2N : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
          field_simp
      _ = ((N : ℝ) + 1) / (N : ℝ) *
            (Stirling.stirlingSeq N / (Stirling.stirlingSeq a * Stirling.stirlingSeq b)) /
            Real.sqrt (1 - B ^ 2) := by rw [hsq1mB2]
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal_pref
  convert hC using 1 <;> push_cast <;> rfl

private lemma complex_cpow_neg_half_mul_pi (B A : ℝ) (hB : B ∈ Set.Ioo (-1 : ℝ) 1) :
    (((Real.sqrt (Real.pi * (1 - B ^ 2)))⁻¹ : ℝ) : ℂ) *
        ((Real.pi : ℂ) / ((1 / (1 - B ^ 2) : ℝ) - Complex.I * (A : ℂ))) ^ (1 / 2 : ℂ) =
      (1 - Complex.I * (A : ℂ) * (1 - (B : ℂ) ^ 2)) ^ (-1 / 2 : ℂ) := by
  have h1mB2_pos : 0 < 1 - B ^ 2 := by nlinarith [hB.1, hB.2]
  have hr_pos : 0 < Real.pi * (1 - B ^ 2) := mul_pos Real.pi_pos h1mB2_pos
  set r : ℝ := Real.pi * (1 - B ^ 2)
  set z : ℂ := 1 - Complex.I * (A : ℂ) * (1 - (B : ℂ) ^ 2)
  have hz_re : z.re = 1 := by
    dsimp only [z]
    rw [← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz_re
    linarith
  have hz_arg : z.arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr (Or.inl (by linarith))).ne
  have hdiv : (Real.pi : ℂ) / ((1 / (1 - B ^ 2) : ℝ) - Complex.I * (A : ℂ)) =
      (r : ℂ) * z⁻¹ := by
    have h1mB2C : (1 - (B : ℂ) ^ 2) ≠ 0 := by
      rw [show (1 - (B : ℂ) ^ 2) = ((1 - B ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr h1mB2_pos.ne'
    have hden : ((1 / (1 - B ^ 2) : ℝ) - Complex.I * (A : ℂ)) = z / (1 - (B : ℂ) ^ 2) := by
      simp only [z]
      push_cast
      field_simp
    rw [hden, div_div_eq_mul_div, div_eq_mul_inv]
    simp only [r]
    push_cast
    ring
  have hcpow_split : ((r : ℂ) * z⁻¹) ^ (1 / 2 : ℂ) =
      (r : ℂ) ^ (1 / 2 : ℂ) * z⁻¹ ^ (1 / 2 : ℂ) := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hrz : (r : ℂ) * z⁻¹ ≠ 0 := mul_ne_zero hrC (inv_ne_zero hz_ne)
    rw [Complex.cpow_def_of_ne_zero hrz, Complex.cpow_def_of_ne_zero hrC,
      Complex.cpow_def_of_ne_zero (inv_ne_zero hz_ne),
      Complex.log_ofReal_mul hr_pos (inv_ne_zero hz_ne),
      ← Complex.ofReal_log hr_pos.le, add_mul, Complex.exp_add]
  have hr_sqrt : (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hr_pos.le (1 / 2 : ℝ)]
  have hz_inv : z⁻¹ ^ (1 / 2 : ℂ) = z ^ (-1 / 2 : ℂ) := by
    rw [Complex.inv_cpow z (1 / 2 : ℂ) hz_arg, ← Complex.cpow_neg, neg_div]
  rw [hdiv, hcpow_split, hr_sqrt, hz_inv, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hr_pos).ne', Complex.ofReal_one, one_mul]

private lemma tendsto_coeff_mul_log_rem {cSeq sSeq dSeq : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (hs : Tendsto sSeq atTop atTop) (hd_lim : Tendsto dSeq atTop (𝓝 d))
    (hc_eq : ∀ᶠ r in atTop, cSeq r = sSeq r ^ 2 * dSeq r) (u : ℝ) :
    Tendsto (fun r ↦ cSeq r * (Real.log (1 + u / (sSeq r * dSeq r)) -
        u / (sSeq r * dSeq r) + (u / (sSeq r * dSeq r)) ^ 2 / 2)) atTop (𝓝 0) := by
  have hden : Tendsto (fun r ↦ sSeq r * dSeq r ^ 2) atTop atTop :=
    hs.atTop_mul_pos (pow_pos hd 2) (hd_lim.pow 2)
  have hzero : Tendsto (fun r ↦ 2 * |u| ^ 3 / (sSeq r * dSeq r ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have harg_lim : Tendsto (fun r ↦ u / (sSeq r * dSeq r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hs.atTop_mul_pos hd hd_lim)
  have hev_half : ∀ᶠ r in atTop, |u / (sSeq r * dSeq r)| ≤ 1 / 2 :=
    (harg_lim.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))).mono
      fun _ h ↦ h.le
  have hev_s : ∀ᶠ r in atTop, 0 < sSeq r := hs (Filter.eventually_gt_atTop 0)
  have hev_d : ∀ᶠ r in atTop, 0 < dSeq r := hd_lim (Ioi_mem_nhds hd)
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [hc_eq, hev_s, hev_d, hev_half] with r hc hs_pos hd_pos hhalf
  have hc_nonneg : 0 ≤ cSeq r := by rw [hc]; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nonneg]
  calc cSeq r * |Real.log (1 + u / (sSeq r * dSeq r)) -
          u / (sSeq r * dSeq r) + (u / (sSeq r * dSeq r)) ^ 2 / 2|
      ≤ cSeq r * (2 * |u / (sSeq r * dSeq r)| ^ 3) :=
        mul_le_mul_of_nonneg_left (abs_log_one_add_sub_quadratic_le hhalf) hc_nonneg
    _ = 2 * |u| ^ 3 / (sSeq r * dSeq r ^ 2) := by
        rw [hc, abs_div, abs_of_pos (mul_pos hs_pos hd_pos), div_pow, mul_pow]
        have hs0 : sSeq r ≠ 0 := hs_pos.ne'
        have hd0 : dSeq r ≠ 0 := hd_pos.ne'
        field_simp

private theorem tendsto_imfKernel_interior_subseq {B : ℝ} (hB : B ∈ Set.Ioo (-1 : ℝ) 1)
    {ns mseq : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (hm_le : ∀ᶠ r in atTop, mseq r ≤ ns r)
    (hm_lim : Tendsto (fun r : ℕ ↦ ((ns r : ℝ) - 2 * (mseq r : ℝ)) / (ns r : ℝ)) atTop (𝓝 B))
    (A : ℝ) :
    Tendsto (fun r : ℕ ↦ imfKernel (ns r) (mseq r) A) atTop
      (𝓝 ((1 - Complex.I * (A : ℂ) * (1 - (B : ℂ) ^ 2)) ^ (-1 / 2 : ℂ))) := by
  let bSeq : ℕ → ℕ := mseq
  let aSeq : ℕ → ℕ := fun r ↦ ns r - mseq r
  let BSeq : ℕ → ℝ := fun r ↦ ((ns r : ℝ) - 2 * (bSeq r : ℝ)) / (ns r : ℝ)
  let jSeq : ℕ → ℝ := fun r ↦ (ns r : ℝ) / 2
  have h1B_pos : 0 < 1 + B := by linarith [hB.1]
  have h1mB_pos : 0 < 1 - B := by linarith [hB.2]
  have hev_ns : ∀ᶠ r in atTop, 1 ≤ ns r := hns (Filter.eventually_ge_atTop 1)
  have hev_B : ∀ᶠ r in atTop, BSeq r ∈ Set.Ioo (-1 : ℝ) 1 := hm_lim (isOpen_Ioo.mem_nhds hB)
  have ha_eq (r : ℕ) (h1 : 1 ≤ ns r) (h2 : mseq r ≤ ns r) :
      (aSeq r : ℝ) = jSeq r * (1 + BSeq r) := by
    have hN0 : (ns r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [aSeq, bSeq, BSeq, jSeq]; rw [Nat.cast_sub h2]; field_simp; ring
  have hb_eq (r : ℕ) (h1 : 1 ≤ ns r) : (bSeq r : ℝ) = jSeq r * (1 - BSeq r) := by
    have hN0 : (ns r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [bSeq, BSeq, jSeq]; field_simp; ring
  have hev_a : ∀ᶠ r in atTop, 1 ≤ aSeq r := by
    filter_upwards [hev_ns, hm_le, hev_B] with r hr_ns hr_le hr_B
    have hpos : (0 : ℝ) < (aSeq r : ℝ) := by
      rw [ha_eq r hr_ns hr_le]
      exact mul_pos (div_pos (Nat.cast_pos.mpr (by omega)) two_pos) (by linarith [hr_B.1])
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.cast_zero] at hpos; linarith
  have hev_b : ∀ᶠ r in atTop, 1 ≤ bSeq r := by
    filter_upwards [hev_ns, hev_B] with r hr_ns hr_B
    have hpos : (0 : ℝ) < (bSeq r : ℝ) := by
      rw [hb_eq r hr_ns]
      exact mul_pos (div_pos (Nat.cast_pos.mpr (by omega)) two_pos) (by linarith [hr_B.2])
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.cast_zero] at hpos; linarith
  have hnsR : Tendsto (fun r ↦ (ns r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hns
  have ha_tendsto : Tendsto aSeq atTop atTop := by
    have hdiv : Tendsto (fun r ↦ (aSeq r : ℝ) / (ns r : ℝ)) atTop (𝓝 ((1 + B) / 2)) := by
      refine ((tendsto_const_nhds.add hm_lim).div_const 2).congr' ?_
      filter_upwards [hev_ns, hm_le] with r hr_ns hr_le
      have hN0 : (ns r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [ha_eq r hr_ns hr_le]; dsimp only [BSeq, jSeq]; field_simp; ring
    refine (_root_.tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    refine (Filter.Tendsto.pos_mul_atTop (by positivity) hdiv hnsR).congr' ?_
    filter_upwards [hev_ns] with r hr_ns
    have hN0 : (ns r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hb_tendsto : Tendsto bSeq atTop atTop := by
    have hdiv : Tendsto (fun r ↦ (bSeq r : ℝ) / (ns r : ℝ)) atTop (𝓝 ((1 - B) / 2)) := by
      refine ((tendsto_const_nhds.sub hm_lim).div_const 2).congr' ?_
      filter_upwards [hev_ns] with r hr_ns
      have hN0 : (ns r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hb_eq r hr_ns]; dsimp only [BSeq, jSeq]; field_simp; ring
    refine (_root_.tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    refine (Filter.Tendsto.pos_mul_atTop (by positivity) hdiv hnsR).congr' ?_
    filter_upwards [hev_ns] with r hr_ns
    have hN0 : (ns r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hj_tendsto : Tendsto jSeq atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hns).atTop_div_const (by norm_num)
  have hsqj_tendsto : Tendsto (fun r ↦ Real.sqrt (jSeq r)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hj_tendsto
  have hpref_lim :
      Tendsto (fun r : ℕ ↦
          ((((ns r : ℝ) + 1) / (ns r : ℝ)) *
            (Stirling.stirlingSeq (ns r) /
              (Stirling.stirlingSeq (aSeq r) * Stirling.stirlingSeq (bSeq r))) /
            Real.sqrt (1 - BSeq r ^ 2) : ℂ))
        atTop (𝓝 (((Real.sqrt (Real.pi * (1 - B ^ 2)))⁻¹ : ℝ) : ℂ)) := by
    have h1 : Tendsto (fun r ↦ ((ns r : ℝ) + 1) / (ns r : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun r ↦ (ns r : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hns)
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [hev_ns] with r hr_ns
      have hN0 : (ns r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hsq_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hst_ratio :
        Tendsto (fun r ↦ Stirling.stirlingSeq (ns r) /
            (Stirling.stirlingSeq (aSeq r) * Stirling.stirlingSeq (bSeq r)))
          atTop (𝓝 ((Real.sqrt Real.pi)⁻¹)) := by
      have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hns).div
        ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp ha_tendsto).mul
          (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hb_tendsto))
        (mul_ne_zero hsq_pi_ne hsq_pi_ne)
      have hpi_eq : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) =
          (Real.sqrt Real.pi)⁻¹ := by field_simp
      rwa [hpi_eq] at h
    have h1mB2_pos : 0 < 1 - B ^ 2 := by nlinarith [hB.1, hB.2]
    have hsq1mB2 : Tendsto (fun r ↦ Real.sqrt (1 - BSeq r ^ 2)) atTop
        (𝓝 (Real.sqrt (1 - B ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub (hm_lim.pow 2))
    have hreal :
        Tendsto (fun r ↦ ((ns r : ℝ) + 1) / (ns r : ℝ) *
            (Stirling.stirlingSeq (ns r) /
              (Stirling.stirlingSeq (aSeq r) * Stirling.stirlingSeq (bSeq r))) /
            Real.sqrt (1 - BSeq r ^ 2))
          atTop (𝓝 ((Real.sqrt (Real.pi * (1 - B ^ 2)))⁻¹)) := by
      have h := (h1.mul hst_ratio).div hsq1mB2 (Real.sqrt_pos.mpr h1mB2_pos).ne'
      have hlim_eq : (1 * (Real.sqrt Real.pi)⁻¹ / Real.sqrt (1 - B ^ 2)) =
          (Real.sqrt (Real.pi * (1 - B ^ 2)))⁻¹ := by
        rw [Real.sqrt_mul Real.pi_pos.le]
        have h1m : Real.sqrt (1 - B ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mB2_pos).ne'
        field_simp
      rwa [hlim_eq] at h
    have hc := (Complex.continuous_ofReal.tendsto _).comp hreal
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast] using hc
  let g : ℕ → ℝ → ℂ := fun r u ↦
    (((1 + u / (Real.sqrt (jSeq r) * (1 + BSeq r))) ^ aSeq r *
      (1 - u / (Real.sqrt (jSeq r) * (1 - BSeq r))) ^ bSeq r : ℝ) : ℂ) *
      Complex.exp (Complex.I * (A : ℂ) * (u : ℂ) ^ 2)
  let F : ℕ → ℝ → ℂ := fun r u ↦
    if hr : 1 ≤ ns r ∧ mseq r ≤ ns r ∧ BSeq r ∈ Set.Ioo (-1 : ℝ) 1 then
      Set.indicator (Set.Ioc (-Real.sqrt (jSeq r) * (1 + BSeq r))
        (Real.sqrt (jSeq r) * (1 - BSeq r))) (g r) u
    else 0
  have hF_meas : ∀ r : ℕ, AEStronglyMeasurable (F r) volume := by
    intro r; dsimp only [F]; split_ifs
    · exact AEStronglyMeasurable.indicator (Continuous.aestronglyMeasurable (by fun_prop))
        measurableSet_Ioc
    · exact aestronglyMeasurable_zero
  have hbound_int : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hF_bound : ∀ r : ℕ, ∀ᵐ u ∂volume, ‖F r u‖ ≤ Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
    intro r; refine ae_of_all _ fun u ↦ ?_; dsimp only [F]; split_ifs with hr
    · obtain ⟨hr_ns, hr_le, hr_B⟩ := hr
      have hj_pos : 0 < jSeq r := by dsimp only [jSeq]; positivity
      have hsqj_pos : 0 < Real.sqrt (jSeq r) := Real.sqrt_pos.mpr hj_pos
      have h1B_r : 0 < 1 + BSeq r := by linarith [hr_B.1]
      have h1mB_r : 0 < 1 - BSeq r := by linarith [hr_B.2]
      by_cases hu : u ∈ Set.Ioc (-Real.sqrt (jSeq r) * (1 + BSeq r))
          (Real.sqrt (jSeq r) * (1 - BSeq r))
      · dsimp only [g]; rw [Set.indicator_of_mem hu, norm_mul]
        have hexp_norm : ‖Complex.exp (Complex.I * (A : ℂ) * (u : ℂ) ^ 2)‖ = 1 := by
          rw [show Complex.I * (A : ℂ) * (u : ℂ) ^ 2 = ((A * u ^ 2 : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rcases eq_or_lt_of_le hu.2 with hu_eq | hu_lt
        · have hb_pos : 1 ≤ bSeq r := by
            have hpos : (0 : ℝ) < (bSeq r : ℝ) := by
              rw [hb_eq r hr_ns]; exact mul_pos hj_pos h1mB_r
            exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.cast_zero] at hpos; linarith
          rw [hu_eq, div_self (mul_pos hsqj_pos h1mB_r).ne', sub_self,
            zero_pow (by omega), mul_zero, abs_zero]
          exact (Real.exp_pos _).le
        · have ht_mem : u / Real.sqrt (jSeq r) ∈ Set.Ioo (-(1 + BSeq r)) (1 - BSeq r) :=
            ⟨(lt_div_iff₀ hsqj_pos).mpr (by linarith [hu.1]),
              (div_lt_iff₀ hsqj_pos).mpr (by linarith [hu_lt])⟩
          have harg1 : 0 < 1 + u / (Real.sqrt (jSeq r) * (1 + BSeq r)) := by
            rw [show 1 + u / (Real.sqrt (jSeq r) * (1 + BSeq r)) =
                (1 + BSeq r + u / Real.sqrt (jSeq r)) / (1 + BSeq r) by field_simp [h1B_r.ne']]
            exact div_pos (by linarith [ht_mem.1]) h1B_r
          have harg2 : 0 < 1 - u / (Real.sqrt (jSeq r) * (1 - BSeq r)) := by
            rw [show 1 - u / (Real.sqrt (jSeq r) * (1 - BSeq r)) =
                (1 - BSeq r - u / Real.sqrt (jSeq r)) / (1 - BSeq r) by field_simp [h1mB_r.ne']]
            exact div_pos (by linarith [ht_mem.2]) h1mB_r
          rw [abs_of_pos (mul_pos (pow_pos harg1 _) (pow_pos harg2 _)),
            ← Real.rpow_natCast _ (aSeq r), ← Real.rpow_natCast _ (bSeq r),
            Real.rpow_def_of_pos harg1, Real.rpow_def_of_pos harg2, ← Real.exp_add,
            ha_eq r hr_ns hr_le, hb_eq r hr_ns]
          apply Real.exp_le_exp.mpr
          have harg_eq : Real.log (1 + u / (Real.sqrt (jSeq r) * (1 + BSeq r))) *
                (jSeq r * (1 + BSeq r)) +
              Real.log (1 - u / (Real.sqrt (jSeq r) * (1 - BSeq r))) *
                (jSeq r * (1 - BSeq r)) =
              jSeq r * ((1 + BSeq r) * Real.log (1 + (u / Real.sqrt (jSeq r)) / (1 + BSeq r)) +
                (1 - BSeq r) * Real.log (1 - (u / Real.sqrt (jSeq r)) / (1 - BSeq r))) := by
            rw [div_div, div_div]; ring
          rw [harg_eq]
          calc jSeq r * ((1 + BSeq r) * Real.log (1 + (u / Real.sqrt (jSeq r)) / (1 + BSeq r)) +
                (1 - BSeq r) * Real.log (1 - (u / Real.sqrt (jSeq r)) / (1 - BSeq r)))
              ≤ jSeq r * (-(u / Real.sqrt (jSeq r)) ^ 2 / 4) :=
                mul_le_mul_of_nonneg_left (saddle_log_upper_bound hr_B ht_mem) hj_pos.le
            _ = -(1 / 4 : ℝ) * u ^ 2 := by
                rw [div_pow, Real.sq_sqrt hj_pos.le]; field_simp
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le
    · rw [norm_zero]; exact (Real.exp_pos _).le
  let bC : ℂ := ((1 / (1 - B ^ 2) : ℝ) : ℂ) - Complex.I * (A : ℂ)
  have hbC_re : 0 < bC.re := by
    have h1mB2_pos : 0 < 1 - B ^ 2 := by nlinarith [hB.1, hB.2]
    simp only [bC, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
    exact div_pos one_pos h1mB2_pos
  have hF_lim : ∀ᵐ u ∂volume,
      Tendsto (fun r : ℕ ↦ F r u) atTop (𝓝 (Complex.exp (-bC * (u : ℂ) ^ 2))) := by
    refine ae_of_all _ fun u ↦ ?_
    have hlim_lo : Tendsto (fun r ↦ -Real.sqrt (jSeq r) * (1 + BSeq r)) atTop atBot := by
      convert tendsto_neg_atTop_atBot.comp
        (hsqj_tendsto.atTop_mul_pos h1B_pos (tendsto_const_nhds.add hm_lim)) using 1
      ext r; simp [neg_mul, BSeq, bSeq]
    have hlim_hi : Tendsto (fun r ↦ Real.sqrt (jSeq r) * (1 - BSeq r)) atTop atTop :=
      hsqj_tendsto.atTop_mul_pos h1mB_pos (tendsto_const_nhds.sub hm_lim)
    have hev_lo := hlim_lo (Filter.eventually_lt_atBot u)
    have hev_hi := Filter.Eventually.mono (hlim_hi (Filter.eventually_gt_atTop u)) fun _ h ↦ h.le
    have halpha_lim : Tendsto (fun r ↦ u / (Real.sqrt (jSeq r) * (1 + BSeq r))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (hsqj_tendsto.atTop_mul_pos h1B_pos (tendsto_const_nhds.add hm_lim))
    have hbeta_lim :
        Tendsto (fun r ↦ -(u / (Real.sqrt (jSeq r) * (1 - BSeq r)))) atTop (𝓝 0) := by
      rw [← neg_zero]
      exact (tendsto_const_nhds.div_atTop
        (hsqj_tendsto.atTop_mul_pos h1mB_pos (tendsto_const_nhds.sub hm_lim))).neg
    have hev_alpha : ∀ᶠ r in atTop, |u / (Real.sqrt (jSeq r) * (1 + BSeq r))| ≤ 1 / 2 :=
      (halpha_lim.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))).mono
        fun _ h ↦ h.le
    have hev_beta : ∀ᶠ r in atTop, |-(u / (Real.sqrt (jSeq r) * (1 - BSeq r)))| ≤ 1 / 2 :=
      (hbeta_lim.abs.eventually (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))).mono
        fun _ h ↦ h.le
    have hev_eq : ∀ᶠ r in atTop, F r u = g r u := by
      filter_upwards [hev_ns, hm_le, hev_B, hev_lo, hev_hi] with r hr_ns hr_le hr_B hlo hhi
      dsimp only [F]; split_ifs with h
      · exact Set.indicator_of_mem (⟨hlo, hhi⟩ : u ∈ Set.Ioc _ _) _
      · exact (h ⟨hr_ns, hr_le, hr_B⟩).elim
    refine Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
    let L : ℕ → ℝ := fun r ↦
      (aSeq r : ℝ) * Real.log (1 + u / (Real.sqrt (jSeq r) * (1 + BSeq r))) +
      (bSeq r : ℝ) * Real.log (1 - u / (Real.sqrt (jSeq r) * (1 - BSeq r)))
    have hL_lim : Tendsto L atTop (𝓝 (-(u ^ 2 / (1 - B ^ 2)))) := by
      have ha_sq_ev : ∀ᶠ r in atTop, (aSeq r : ℝ) = Real.sqrt (jSeq r) ^ 2 * (1 + BSeq r) := by
        filter_upwards [hev_ns, hm_le] with r hr_ns hr_le
        rw [Real.sq_sqrt (by dsimp only [jSeq]; positivity), ha_eq r hr_ns hr_le]
      have hb_sq_ev : ∀ᶠ r in atTop, (bSeq r : ℝ) = Real.sqrt (jSeq r) ^ 2 * (1 - BSeq r) := by
        filter_upwards [hev_ns] with r hr_ns
        rw [Real.sq_sqrt (by dsimp only [jSeq]; positivity), hb_eq r hr_ns]
      have ha_rem := tendsto_coeff_mul_log_rem h1B_pos hsqj_tendsto
        (tendsto_const_nhds.add hm_lim) ha_sq_ev u
      have hb_rem := tendsto_coeff_mul_log_rem h1mB_pos hsqj_tendsto
        (tendsto_const_nhds.sub hm_lim) hb_sq_ev (-u)
      have hquad :
          Tendsto (fun r ↦ -(u ^ 2 / (1 - BSeq r ^ 2))) atTop (𝓝 (-(u ^ 2 / (1 - B ^ 2)))) :=
        (tendsto_const_nhds.div (tendsto_const_nhds.sub (hm_lim.pow 2))
          (by nlinarith [hB.1, hB.2] : 1 - B ^ 2 ≠ 0)).neg
      have hsum := (ha_rem.add hb_rem).add hquad
      rw [zero_add, zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [hev_ns, hm_le, hev_B] with r hr_ns hr_le hr_B
      have hj_pos : 0 < jSeq r := by
        dsimp only [jSeq]; exact div_pos (Nat.cast_pos.mpr (by omega)) two_pos
      have hsqj_pos : 0 < Real.sqrt (jSeq r) := Real.sqrt_pos.mpr hj_pos
      have h1B_r : 0 < 1 + BSeq r := by linarith [hr_B.1]
      have h1mB_r : 0 < 1 - BSeq r := by linarith [hr_B.2]
      have hsqj2 : Real.sqrt (jSeq r) ^ 2 = jSeq r := Real.sq_sqrt hj_pos.le
      set x₁ : ℝ := u / (Real.sqrt (jSeq r) * (1 + BSeq r))
      set x₂ : ℝ := (-u) / (Real.sqrt (jSeq r) * (1 - BSeq r))
      have hlin : (aSeq r : ℝ) * x₁ + (bSeq r : ℝ) * x₂ = 0 := by
        dsimp only [x₁, x₂]; rw [ha_eq r hr_ns hr_le, hb_eq r hr_ns]
        field_simp [hsqj_pos.ne', h1B_r.ne', h1mB_r.ne']; ring
      have hq_id : (aSeq r : ℝ) * (x₁ ^ 2 / 2) + (bSeq r : ℝ) * (x₂ ^ 2 / 2) =
          u ^ 2 / (1 - BSeq r ^ 2) := by
        dsimp only [x₁, x₂]
        rw [ha_eq r hr_ns hr_le, hb_eq r hr_ns, div_pow, mul_pow, div_pow, mul_pow, hsqj2,
          show 1 - BSeq r ^ 2 = (1 + BSeq r) * (1 - BSeq r) by ring]
        field_simp [hj_pos.ne', h1B_r.ne', h1mB_r.ne']; ring
      dsimp only [L]; rw [← show 1 + x₂ = 1 - u / (Real.sqrt (jSeq r) * (1 - BSeq r)) by
        dsimp only [x₂]; ring]
      change (aSeq r : ℝ) * (Real.log (1 + x₁) - x₁ + x₁ ^ 2 / 2) +
          (bSeq r : ℝ) * (Real.log (1 + x₂) - x₂ + x₂ ^ 2 / 2) + -(u ^ 2 / (1 - BSeq r ^ 2)) =
        (aSeq r : ℝ) * Real.log (1 + x₁) + (bSeq r : ℝ) * Real.log (1 + x₂)
      linarith [hlin, hq_id]
    have hpow_lim :
        Tendsto (fun r ↦
            ((1 + u / (Real.sqrt (jSeq r) * (1 + BSeq r))) ^ aSeq r *
              (1 - u / (Real.sqrt (jSeq r) * (1 - BSeq r))) ^ bSeq r : ℝ))
          atTop (𝓝 (Real.exp (-(u ^ 2 / (1 - B ^ 2))))) := by
      refine ((Real.continuous_exp.tendsto _).comp hL_lim).congr' ?_
      filter_upwards [hev_alpha, hev_beta] with r ha_half hb_half
      have harg1 : 0 < 1 + u / (Real.sqrt (jSeq r) * (1 + BSeq r)) := by
        linarith [(abs_le.mp ha_half).1]
      have harg2 : 0 < 1 - u / (Real.sqrt (jSeq r) * (1 - BSeq r)) := by
        linarith [(abs_le.mp hb_half).1]
      dsimp only [Function.comp_def, L]
      rw [← Real.rpow_natCast _ (aSeq r), ← Real.rpow_natCast _ (bSeq r),
        Real.rpow_def_of_pos harg1, Real.rpow_def_of_pos harg2, ← Real.exp_add,
        mul_comm (Real.log _) (aSeq r : ℝ), mul_comm (Real.log _) (bSeq r : ℝ)]
    have hmul := ((Complex.continuous_ofReal.tendsto _).comp hpow_lim).mul_const
      (Complex.exp (Complex.I * (A : ℂ) * (u : ℂ) ^ 2))
    dsimp only [Function.comp_def] at hmul
    have hlim_eq : ((Real.exp (-(u ^ 2 / (1 - B ^ 2))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (A : ℂ) * (u : ℂ) ^ 2) = Complex.exp (-bC * (u : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp only [bC]; push_cast; ring
    simpa only [g, hlim_eq] using hmul
  have hint_lim :
      Tendsto (fun r : ℕ ↦ ∫ u : ℝ, F r u) atTop
        (𝓝 (∫ u : ℝ, Complex.exp (-bC * (u : ℂ) ^ 2))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) hF_meas hbound_int hF_bound hF_lim
  rw [integral_gaussian_complex hbC_re] at hint_lim
  have hprod := hpref_lim.mul hint_lim
  rw [complex_cpow_neg_half_mul_pi B A hB] at hprod
  refine hprod.congr' ?_
  filter_upwards [hev_ns, hm_le, hev_B, hev_a, hev_b] with r hr_ns hr_le hr_B hr_a hr_b
  rw [imfKernel_interior_split hr_ns hr_a hr_b (Nat.sub_add_cancel hr_le) A]
  congr 1
  have hF_eq : F r = Set.indicator (Set.Ioc (-Real.sqrt (jSeq r) * (1 + BSeq r))
      (Real.sqrt (jSeq r) * (1 - BSeq r))) (g r) := by
    ext u; dsimp only [F]; split_ifs with h
    · rfl
    · exact (h ⟨hr_ns, hr_le, hr_B⟩).elim
  have hle_int : -Real.sqrt (jSeq r) * (1 + BSeq r) ≤ Real.sqrt (jSeq r) * (1 - BSeq r) := by
    have hsqj_nn : 0 ≤ Real.sqrt (jSeq r) := Real.sqrt_nonneg _
    nlinarith [hr_B.1, hr_B.2]
  rw [hF_eq, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hle_int]

/-- Interior saddle-point asymptotics for `imfKernel N (mseq N) A` when
`(N - 2 * mseq N) / N → B ∈ (-1, 1)`. -/
theorem tendsto_imfKernel_interior {B : ℝ} (hB : B ∈ Set.Ioo (-1 : ℝ) 1)
    {mseq : ℕ → ℕ} (hm_le : ∀ᶠ N in atTop, mseq N ≤ N)
    (hm_lim : Tendsto (fun N : ℕ ↦ ((N : ℝ) - 2 * (mseq N : ℝ)) / (N : ℝ)) atTop (𝓝 B))
    (A : ℝ) :
    Tendsto (fun N : ℕ ↦ imfKernel N (mseq N) A) atTop
      (𝓝 ((1 - Complex.I * (A : ℂ) * (1 - (B : ℂ) ^ 2)) ^ (-1 / 2 : ℂ))) :=
  tendsto_imfKernel_interior_subseq hB tendsto_id hm_le hm_lim A

/-- Rational specialization along `N = 2 * q * r`, `k = (q - p) * r` for `B = p / q ∈ (-1, 1)`. -/
theorem tendsto_imfKernel_rational {p : ℤ} {q : ℕ} (hq : 0 < q) (hp : |p| < (q : ℤ)) (A : ℝ) :
    Tendsto (fun r : ℕ ↦ imfKernel (2 * q * r) (((q : ℤ) - p).toNat * r) A) atTop
      (𝓝 ((1 - Complex.I * (A : ℂ) * (1 - (((p : ℝ) / (q : ℝ)) : ℂ) ^ 2)) ^
        (-1 / 2 : ℂ))) := by
  have hB : ((p : ℝ) / (q : ℝ)) ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hp_lt : -(q : ℝ) < (p : ℝ) ∧ (p : ℝ) < (q : ℝ) := by
      have h := abs_lt.mp hp
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    constructor
    · rw [lt_div_iff₀ hqR]; linarith [hp_lt.1]
    · rw [div_lt_iff₀ hqR]; linarith [hp_lt.2]
  have hns : Tendsto (fun r : ℕ ↦ 2 * q * r) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun r hr ↦ by nlinarith⟩
  have hqp_pos : 0 ≤ (q : ℤ) - p := by linarith [(abs_lt.mp hp).2]
  have hqp_le : ((q : ℤ) - p).toNat ≤ 2 * q := by
    have h1 : (q : ℤ) - p ≤ 2 * (q : ℤ) := by linarith [(abs_lt.mp hp).1]
    omega
  have hm_le : ∀ᶠ r in atTop, ((q : ℤ) - p).toNat * r ≤ 2 * q * r :=
    Eventually.of_forall fun r ↦ Nat.mul_le_mul_right r hqp_le
  have hm_lim :
      Tendsto (fun r : ℕ ↦
          (((2 * q * r : ℕ) : ℝ) - 2 * ((((q : ℤ) - p).toNat * r : ℕ) : ℝ)) /
            ((2 * q * r : ℕ) : ℝ))
        atTop (𝓝 ((p : ℝ) / (q : ℝ))) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hcast : ((((q : ℤ) - p).toNat : ℝ)) = (q : ℝ) - (p : ℝ) := by
      have : ((((q : ℤ) - p).toNat : ℤ)) = (q : ℤ) - p := Int.toNat_of_nonneg hqp_pos
      exact_mod_cast this
    push_cast
    rw [hcast]
    field_simp
    ring
  simpa using tendsto_imfKernel_interior_subseq hB hns hm_le hm_lim A

/-- Large-`j` time-slicing exponential limit (`RESUMBIT.tex`, lines 478–488). -/
theorem tendsto_ts_largeJ_factor (κ t j m : ℝ) (hj : j ≠ 0) :
    Tendsto (fun M : ℕ ↦
        Complex.exp (-2 * Complex.I * (κ : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) *
          (1 - 2 * Complex.I * (κ : ℂ) * ((t : ℂ) / (M : ℂ)) *
            (1 - (m : ℂ) ^ 2 / (j : ℂ) ^ 2)) ^ (-(M : ℂ) / 2))
      atTop
      (𝓝 (Complex.exp (-2 * Complex.I * (κ : ℂ) * (1 + 1 / (2 * (j : ℂ))) *
            (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) *
          Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)))) := by
  set w : ℂ := -2 * Complex.I * (κ : ℂ) * (t : ℂ) * (1 - (m : ℂ) ^ 2 / (j : ℂ) ^ 2)
  let g : ℕ → ℂ := fun M ↦ w / (M : ℂ)
  have hg_lim : Tendsto (fun M : ℕ ↦ (M : ℂ) * g M) atTop (𝓝 w) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact mul_div_cancel₀ w (Nat.cast_ne_zero.mpr (by omega))
  have hmul_log : Tendsto (fun M : ℕ ↦ Complex.log (1 + g M) * (-(M : ℂ) / 2)) atTop
      (𝓝 ((-1 / 2 : ℂ) * w)) := by
    refine ((Complex.tendsto_nat_mul_log_one_add_of_tendsto hg_lim).const_mul
      (-1 / 2 : ℂ)).congr fun M ↦ ?_
    ring
  have hexp_lim := (Complex.continuous_exp.tendsto _).comp hmul_log
  have hne : ∀ M : ℕ, 1 + g M ≠ 0 := by
    intro M h0
    have hw : g M = (((-2 * κ * t * (1 - m ^ 2 / j ^ 2) / (M : ℝ) : ℝ) : ℂ)) * Complex.I := by
      dsimp only [g, w]; push_cast; ring
    have hre : (1 + g M).re = 1 := by
      rw [hw, Complex.add_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    rw [h0, Complex.zero_re] at hre
    norm_num at hre
  have hprod := hexp_lim.const_mul
    (Complex.exp (-2 * Complex.I * (κ : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)))
  have hlim_eq : Complex.exp (-2 * Complex.I * (κ : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) *
      Complex.exp ((-1 / 2 : ℂ) * w) =
      Complex.exp (-2 * Complex.I * (κ : ℂ) * (1 + 1 / (2 * (j : ℂ))) *
        (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) * Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [w]
    have hjC : (j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
    field_simp; ring
  rw [hlim_eq] at hprod
  refine hprod.congr fun M ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Complex.cpow_def_of_ne_zero (hne M)]
  congr 2; dsimp only [g, w]; ring

/-- Algebraic identity for the large-`j` effective interaction scaling factor. -/
theorem effective_scaling_eq (j : ℝ) (hj : 0 < j) :
    (1 + 1 / (2 * j))⁻¹ = 1 - 1 / (2 * j + 1) := by
  have h1 : 2 * j + 1 ≠ 0 := by positivity
  have h2 : j ≠ 0 := hj.ne'
  field_simp; ring

/-- The large-`j` effective interaction scaling factor converges to `1` as `j → ∞`. -/
theorem tendsto_effective_scaling :
    Tendsto (fun j : ℝ ↦ (1 + 1 / (2 * j))⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun j : ℝ ↦ 1 + 1 / (2 * j)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  rw [add_zero] at h
  simpa using h.inv₀ one_ne_zero

private lemma cexp_I_mul_sub_one_sub_norm_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  let ψ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (y : ℂ))
  let ϕ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ)
  have hψ (y : ℝ) : HasDerivAt ψ (Complex.exp (Complex.I * (y : ℂ)) * Complex.I) y := by
    simpa [ψ] using ((hasDerivAt_id y).ofReal_comp.const_mul Complex.I).cexp
  have hϕ (y : ℝ) : HasDerivAt ϕ (Complex.I * (Complex.exp (Complex.I * (y : ℂ)) - 1)) y := by
    convert ((hψ y).sub_const 1).sub ((hasDerivAt_id y).ofReal_comp.const_mul Complex.I) using 1
    · ext x; dsimp only [ϕ, ψ]; simp
    · simp; ring
  have h1 (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hψ y).hasDerivWithinAt)
      (fun y _ ↦ by
        rw [norm_mul, Complex.norm_I, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
          mul_one])
      (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [ψ, sub_zero, Real.norm_eq_abs] using hmvt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hϕ y).hasDerivWithinAt)
    (fun y hy ↦ by
      have hy_abs : |y| ≤ |θ| := by
        rcases le_total 0 θ with hθ | hθ
        · rw [Set.uIcc_of_le hθ] at hy; rw [abs_of_nonneg hθ, abs_of_nonneg hy.1]; exact hy.2
        · rw [Set.uIcc_of_ge hθ] at hy
          rw [abs_of_nonpos hθ, abs_of_nonpos hy.2]; linarith [hy.1]
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (h1 y).trans hy_abs)
    (convex_uIcc 0 θ) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show ϕ 0 = 0 by simp [ϕ], sub_zero, sub_zero, Real.norm_eq_abs, ← sq, sq_abs] at hmvt
  exact hmvt

private lemma imf_second_moment (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) :
    (((N + 1).factorial : ℂ) /
        ((2 : ℂ) ^ (N + 1) * ((N - k).factorial : ℂ) * (k.factorial : ℂ))) *
      ∫ z₀ in (-1 : ℝ)..1,
        (((1 + z₀) ^ (N - k) * (1 - z₀) ^ k *
          (z₀ - ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)) ^ 2 : ℝ) : ℂ) =
      (((N : ℂ) + 2 - ((N : ℂ) - 6) * (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ)) ^ 2) /
        (((N : ℂ) + 2) * ((N : ℂ) + 3))) := by
  set a : ℕ := N - k
  set B : ℝ := ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1B : 1 + B = 2 * (a : ℝ) / (N : ℝ) := by
    dsimp only [a, B]; rw [Nat.cast_sub hk]; field_simp; ring
  let f : ℕ → ℝ → ℝ := fun m z₀ ↦ (1 + z₀) ^ (a + m) * (1 - z₀) ^ k
  have hi (m : ℕ) : IntervalIntegrable (f m) volume (-1) 1 :=
    (by fun_prop : Continuous (f m)).intervalIntegrable _ _
  have hint_eq :
      ∫ z₀ in (-1 : ℝ)..1, (1 + z₀) ^ a * (1 - z₀) ^ k * (z₀ - B) ^ 2 =
        (∫ z₀ in (-1 : ℝ)..1, f 2 z₀) - 2 * (1 + B) * (∫ z₀ in (-1 : ℝ)..1, f 1 z₀) +
          (1 + B) ^ 2 * (∫ z₀ in (-1 : ℝ)..1, f 0 z₀) := by
    have heq : (fun z₀ : ℝ ↦ (1 + z₀) ^ a * (1 - z₀) ^ k * (z₀ - B) ^ 2) =
        fun z₀ : ℝ ↦ f 2 z₀ - 2 * (1 + B) * f 1 z₀ + (1 + B) ^ 2 * f 0 z₀ := by
      ext z₀; dsimp only [f]; rw [add_zero, pow_succ, pow_succ]; ring
    rw [heq, intervalIntegral.integral_add ((hi 2).sub ((hi 1).const_mul _)) ((hi 0).const_mul _),
      intervalIntegral.integral_sub (hi 2) ((hi 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hreal :
      (((N + 1).factorial : ℝ) /
          ((2 : ℝ) ^ (N + 1) * (a.factorial : ℝ) * (k.factorial : ℝ))) *
        ∫ z₀ in (-1 : ℝ)..1, (1 + z₀) ^ a * (1 - z₀) ^ k * (z₀ - B) ^ 2 =
      ((N : ℝ) + 2 - ((N : ℝ) - 6) * B ^ 2) / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
    rw [hint_eq]; dsimp only [f]
    rw [add_zero, integral_one_add_pow_mul_one_sub_pow (a + 2) k,
      integral_one_add_pow_mul_one_sub_pow (a + 1) k,
      integral_one_add_pow_mul_one_sub_pow a k,
      show a + 2 + k + 1 = N + 3 by omega,
      show a + 1 + k + 1 = N + 2 by omega, show a + k + 1 = N + 1 by omega]
    have hfacN3 : ((N + 3).factorial : ℝ) =
        ((N : ℝ) + 3) * ((N : ℝ) + 2) * ((N + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (N + 2), Nat.factorial_succ (N + 1)]; push_cast; ring
    have hfacN2 : ((N + 2).factorial : ℝ) = ((N : ℝ) + 2) * ((N + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (N + 1)]; push_cast; ring
    have hfaca2 : ((a + 2).factorial : ℝ) =
        ((a : ℝ) + 2) * ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ (a + 1), Nat.factorial_succ a]; push_cast; ring
    have hfaca1 : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ a]; push_cast; ring
    rw [hfacN3, hfacN2, hfaca2, hfaca1, h1B,
      show (2 : ℝ) ^ (N + 3) = 4 * (2 : ℝ) ^ (N + 1) by rw [pow_add]; ring,
      show (2 : ℝ) ^ (N + 2) = 2 * (2 : ℝ) ^ (N + 1) by rw [pow_add]; ring]
    have h2N : (2 : ℝ) ^ (N + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have ha_fac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hN1_fac : ((N + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have hN3 : (N : ℝ) + 3 ≠ 0 := by positivity
    rw [show (a : ℝ) = (N : ℝ) - (k : ℝ) by dsimp only [a]; rw [Nat.cast_sub hk]]
    dsimp only [B]; field_simp; ring
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  dsimp only [B] at hC; push_cast at hC
  simpa only [← intervalIntegral.integral_ofReal] using hC

/-- Exact derivative of `imfKernel N k` at `A = 0`, showing the `(N - 6)` sign flip at
`N = 6` (`j = 3`). -/
theorem hasDerivAt_imfKernel_zero (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) :
    HasDerivAt (imfKernel N k)
      (Complex.I * ((N : ℂ) / 2) *
        (((N : ℂ) + 2 - ((N : ℂ) - 6) * (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ)) ^ 2) /
          (((N : ℂ) + 2) * ((N : ℂ) + 3))))
      0 := by
  set c : ℂ := ((N + 1).factorial : ℂ) /
    ((2 : ℂ) ^ (N + 1) * ((N - k).factorial : ℂ) * (k.factorial : ℂ))
  set B : ℝ := ((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ)
  set j : ℝ := (N : ℝ) / 2
  set d : ℂ := Complex.I * ((N : ℂ) / 2) *
    (((N : ℂ) + 2 - ((N : ℂ) - 6) * (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ)) ^ 2) /
      (((N : ℂ) + 2) * ((N : ℂ) + 3)))
  have hd_eq : d = c * ∫ z₀ in (-1 : ℝ)..1,
      (((1 + z₀) ^ (N - k) * (1 - z₀) ^ k : ℝ) : ℂ) *
        (Complex.I * (j : ℂ) * ((z₀ : ℂ) - (B : ℂ)) ^ 2) := by
    dsimp only [d]; rw [← imf_second_moment N k hN hk]; dsimp only [c, j, B]; push_cast
    rw [mul_left_comm (Complex.I * ((N : ℂ) / 2)) c, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun z₀ _ ↦ ?_; ring
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_le : |B| ≤ 1 := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · dsimp only [B]; rw [le_div_iff₀ hNpos]
      linarith [show (k : ℝ) ≤ (N : ℝ) by exact_mod_cast hk]
    · dsimp only [B]; rw [div_le_iff₀ hNpos]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  let C : ℝ := ‖c‖ * (2 * ((2 : ℝ) ^ N * (16 * j ^ 2)))
  have hbound : ∀ A : ℝ, ‖imfKernel N k A - imfKernel N k 0 - (A - 0) • d‖ ≤ C * A ^ 2 := by
    intro A
    have hdiff : imfKernel N k A - imfKernel N k 0 - (A - 0) • d =
        c * ∫ z₀ in (-1 : ℝ)..1,
          (((1 + z₀) ^ (N - k) * (1 - z₀) ^ k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ)) - 1 -
              Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ)) := by
      rw [sub_zero, real_smul, hd_eq, imfKernel_def, imfKernel_def]
      change c * (∫ z₀ in (-1 : ℝ)..1, _) - c * (∫ z₀ in (-1 : ℝ)..1, _) -
        (A : ℂ) * (c * ∫ z₀ in (-1 : ℝ)..1, _) = _
      have hiA : IntervalIntegrable (fun z₀ : ℝ ↦ ((1 + z₀ : ℝ) : ℂ) ^ (N - k) *
          ((1 - z₀ : ℝ) : ℂ) ^ k * Complex.exp (Complex.I * (A : ℂ) * ((N : ℂ) / 2) *
            (((z₀ : ℂ) - (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ))) ^ 2))) volume (-1) 1 :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi0 : IntervalIntegrable (fun z₀ : ℝ ↦ ((1 + z₀ : ℝ) : ℂ) ^ (N - k) *
          ((1 - z₀ : ℝ) : ℂ) ^ k * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * ((N : ℂ) / 2) *
            (((z₀ : ℂ) - (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ))) ^ 2))) volume (-1) 1 :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hiD : IntervalIntegrable (fun z₀ : ℝ ↦
          (((1 + z₀) ^ (N - k) * (1 - z₀) ^ k : ℝ) : ℂ) *
            (Complex.I * (j : ℂ) * ((z₀ : ℂ) - (B : ℂ)) ^ 2)) volume (-1) 1 :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [← mul_sub, mul_left_comm (A : ℂ) c, ← intervalIntegral.integral_const_mul (A : ℂ),
        ← mul_sub, ← intervalIntegral.integral_sub hiA hi0,
        ← intervalIntegral.integral_sub (hiA.sub hi0) (hiD.const_mul (A : ℂ))]
      congr 1; refine intervalIntegral.integral_congr fun z₀ _ ↦ ?_
      dsimp only [j, B]; push_cast; simp only [mul_zero, zero_mul, Complex.exp_zero]; ring
    rw [hdiff, norm_mul]
    have hnorm_int : ‖∫ z₀ in (-1 : ℝ)..1,
          (((1 + z₀) ^ (N - k) * (1 - z₀) ^ k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ)) - 1 -
              Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ))‖ ≤
        2 * ((2 : ℝ) ^ N * (16 * j ^ 2 * A ^ 2)) := by
      have hint1 := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
        (f := fun z₀ : ℝ ↦ (((1 + z₀) ^ (N - k) * (1 - z₀) ^ k : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ)) - 1 -
            Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ)))
      have hint2 : (∫ z₀ in (-1 : ℝ)..1,
            ‖(((1 + z₀) ^ (N - k) * (1 - z₀) ^ k : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ)) - 1 -
                Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ))‖) ≤
          ∫ _ in (-1 : ℝ)..1, ((2 : ℝ) ^ N * (16 * j ^ 2 * A ^ 2)) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((by fun_prop : Continuous _).norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun z₀ hz₀ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1z : 0 ≤ 1 + z₀ := by linarith [hz₀.1]
        have h2z : 0 ≤ 1 - z₀ := by linarith [hz₀.2]
        have hw_le : |(1 + z₀) ^ (N - k) * (1 - z₀) ^ k| ≤ (2 : ℝ) ^ N := by
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg h1z _) (pow_nonneg h2z _))]
          calc (1 + z₀) ^ (N - k) * (1 - z₀) ^ k
              ≤ (2 : ℝ) ^ (N - k) * (2 : ℝ) ^ k :=
                mul_le_mul (pow_le_pow_left₀ h1z (by linarith [hz₀.2]) _)
                  (pow_le_pow_left₀ h2z (by linarith [hz₀.1]) _)
                  (pow_nonneg h2z _) (by positivity)
            _ = (2 : ℝ) ^ N := by rw [← pow_add, Nat.sub_add_cancel hk]
        have hzb2 : (z₀ - B) ^ 2 ≤ 4 := by
          have h1 := abs_le.mp hB_le
          have hzb : |z₀ - B| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz₀.1, hz₀.2]
          rw [← sq_abs (z₀ - B)]; nlinarith [abs_nonneg (z₀ - B)]
        have hrem : ‖Complex.exp (Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ)) - 1 -
              Complex.I * ((A * j * (z₀ - B) ^ 2 : ℝ) : ℂ)‖ ≤ 16 * j ^ 2 * A ^ 2 := by
          calc _ ≤ (A * j * (z₀ - B) ^ 2) ^ 2 := cexp_I_mul_sub_one_sub_norm_le _
            _ = A ^ 2 * j ^ 2 * ((z₀ - B) ^ 2) ^ 2 := by ring
            _ ≤ A ^ 2 * j ^ 2 * 4 ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hzb2 2) (by positivity)
            _ = 16 * j ^ 2 * A ^ 2 := by ring
        exact mul_le_mul hw_le hrem (norm_nonneg _) (by positivity)
      have hconst : (∫ _ in (-1 : ℝ)..1, ((2 : ℝ) ^ N * (16 * j ^ 2 * A ^ 2))) =
          2 * ((2 : ℝ) ^ N * (16 * j ^ 2 * A ^ 2)) := by simp [sub_neg_eq_add]; ring
      exact hint1.trans (hint2.trans_eq hconst)
    calc ‖c‖ * ‖∫ z₀ in (-1 : ℝ)..1, _‖
        ≤ ‖c‖ * (2 * ((2 : ℝ) ^ N * (16 * j ^ 2 * A ^ 2))) :=
          mul_le_mul_of_nonneg_left hnorm_int (norm_nonneg _)
      _ = C * A ^ 2 := by dsimp only [C]; ring
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero_norm' (a := fun A : ℝ ↦ C * |A|) ?_ ?_
  · refine Eventually.of_forall fun A ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
    by_cases hA : A = 0
    · simp [hA]
    · rw [sub_zero, Real.norm_eq_abs]
      calc |A|⁻¹ * ‖imfKernel N k A - imfKernel N k 0 - A • d‖
          ≤ |A|⁻¹ * (C * A ^ 2) := mul_le_mul_of_nonneg_left
              (by simpa only [sub_zero] using hbound A) (inv_nonneg.mpr (abs_nonneg A))
        _ = C * |A| := by
            rw [← sq_abs A, sq]; have hA_ne : |A| ≠ 0 := abs_ne_zero.mpr hA; field_simp
  · simpa [abs_zero, mul_zero] using (continuous_abs.tendsto (0 : ℝ)).const_mul C

/-- Auxiliary exact finite-`j` (`N = 2j`) pure-Kerr time-slicing limit deduced from
`hasDerivAt_imfKernel_zero`, showing the `(N - 6)` shift vanishing at `N = 6` (`j = 3`). -/
theorem tendsto_ts_finiteJ_factor (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) (κ t : ℝ) :
    Tendsto (fun M : ℕ ↦
        (Complex.exp (-2 * Complex.I * (κ : ℂ) * ((N : ℂ) / 2 - (k : ℂ)) ^ 2 *
          ((t : ℂ) / (M : ℂ)) / ((N : ℂ) / 2)) *
            imfKernel N k (2 * κ * t / (M : ℝ))) ^ M)
      atTop
      (𝓝 (Complex.exp (-2 * Complex.I * (κ : ℂ) *
            (1 + ((N : ℂ) - 6) / (((N : ℂ) + 2) * ((N : ℂ) + 3))) *
            ((N : ℂ) / 2 - (k : ℂ)) ^ 2 * (t : ℂ) / ((N : ℂ) / 2)) *
          Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) * ((N : ℂ) / ((N : ℂ) + 3))))) := by
  set d : ℂ := Complex.I * ((N : ℂ) / 2) *
    (((N : ℂ) + 2 - ((N : ℂ) - 6) * (((N : ℂ) - 2 * (k : ℂ)) / (N : ℂ)) ^ 2) /
      (((N : ℂ) + 2) * ((N : ℂ) + 3)))
  have hderiv := hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_imfKernel_zero N k hN hk)
  have ht_lim : Tendsto (fun M : ℕ ↦ 2 * κ * t / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbig : (fun M : ℕ ↦ 2 * κ * t / (M : ℝ)) =O[atTop] (fun M : ℕ ↦ (1 : ℂ) / (M : ℂ)) :=
    Asymptotics.isBigO_iff.mpr ⟨|2 * κ * t|, Eventually.of_forall fun M ↦ by
      rw [Real.norm_eq_abs, abs_div,
        show |(M : ℝ)| = (M : ℝ) from abs_of_nonneg (Nat.cast_nonneg M),
        norm_div, norm_one, Complex.norm_natCast, one_div, div_eq_mul_inv]⟩
  have ho2 : (fun M : ℕ ↦ imfKernel N k (2 * κ * t / (M : ℝ)) -
        (1 + 2 * (κ : ℂ) * (t : ℂ) * d / (M : ℂ))) =o[atTop] fun M : ℕ ↦ (1 : ℂ) / (M : ℂ) := by
    refine ((hderiv.comp_tendsto ht_lim).trans_isBigO hbig).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    refine Eventually.of_forall fun M ↦ ?_
    dsimp only [Function.comp_def]; rw [zero_add, imfKernel_zero N k hk, real_smul]
    push_cast; ring
  have hpow := Complex.tendsto_pow_exp_of_isLittleO_sub_add_div (2 * (κ : ℂ) * (t : ℂ) * d) ho2
  have hprod := hpow.const_mul
    (Complex.exp (-2 * Complex.I * (κ : ℂ) * ((N : ℂ) / 2 - (k : ℂ)) ^ 2 *
      (t : ℂ) / ((N : ℂ) / 2)))
  have hlim_eq :
      Complex.exp (-2 * Complex.I * (κ : ℂ) * ((N : ℂ) / 2 - (k : ℂ)) ^ 2 *
          (t : ℂ) / ((N : ℂ) / 2)) * Complex.exp (2 * (κ : ℂ) * (t : ℂ) * d) =
      Complex.exp (-2 * Complex.I * (κ : ℂ) *
          (1 + ((N : ℂ) - 6) / (((N : ℂ) + 2) * ((N : ℂ) + 3))) *
          ((N : ℂ) / 2 - (k : ℂ)) ^ 2 * (t : ℂ) / ((N : ℂ) / 2)) *
        Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) * ((N : ℂ) / ((N : ℂ) + 3))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [d]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN2 : (N : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : N + 2 ≠ 0)
    have hN3 : (N : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : N + 3 ≠ 0)
    field_simp; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 2; field_simp

/-- At `N = 6` (`j = 3`), the auxiliary pure-Kerr finite-`N` scaling factor equals `1`
(coinciding with the `j = 3` crossing `1.000` in Table 1's numerical Bose–Hubbard fit). -/
theorem finiteJ_effective_scaling_six :
    (1 + (((6 : ℕ) : ℝ) - 6) / ((((6 : ℕ) : ℝ) + 2) * (((6 : ℕ) : ℝ) + 3)))⁻¹ = 1 := by
  norm_num

end Papers.arxiv_2606_30276

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.EscapeSets
public import Papers.arxiv_2608_16445.LeftToRightAndDistortion

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Four-Step Expansion Near the Origin

This module defines the expansion constant $\eta = 1.1$, develops rational Taylor and exponential
enclosures on the strip $[-3, \ln(\eta)] \times [0, 2\pi]$, and proves Lemma `\label{lem:eta^4}`
(`norm_deriv_iterExp_four_ge` and `norm_deriv_iterExp_four_ge_of_lt`) from Subsection 3.2
(`lines 385--414`) of `arXiv:2608.16445`.

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsection 3.2):

* `etaConst`: the expansion constant $\eta = 1.1$ (`line 189`).
* `\label{lem:eta^4}`: `norm_deriv_iterExp_four_ge` and `norm_deriv_iterExp_four_ge_of_lt`
  (`lines 385--414`).
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology
/-! ### Expansion Constant $\eta = 1.1$ -/

/-- The geometric derivative-expansion constant $\eta = 1.1$ (`final.tex`, line 189). -/
noncomputable def etaConst : ℝ :=
  11 / 10

lemma etaConst_def : etaConst = 11 / 10 := by
  unfold etaConst; rfl

lemma one_lt_etaConst : 1 < etaConst := by
  rw [etaConst_def]
  norm_num

lemma etaConst_pos : 0 < etaConst :=
  zero_lt_one.trans one_lt_etaConst

lemma etaConst_lt_two : etaConst < 2 := by
  rw [etaConst_def]
  norm_num

lemma four_mul_log_etaConst_lt : 4 * Real.log etaConst < 2 / 5 := by
  have h1 : etaConst ^ 4 < Real.exp (2 / 5 : ℝ) := by
    have hpow : etaConst ^ 4 = 14641 / 10000 := by
      rw [etaConst_def]
      norm_num
    have hexp := Real.sum_le_exp_of_nonneg (x := (2 / 5 : ℝ)) (by norm_num) 3
    have hsum : (∑ i ∈ Finset.range 3, (2 / 5 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 37 / 25 := by
      simp [Finset.sum_range_succ]
      norm_num
    linarith
  have h2 : Real.exp (4 * Real.log etaConst) < Real.exp (2 / 5 : ℝ) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log etaConst_pos]
    exact_mod_cast h1
  exact Real.exp_lt_exp.mp h2

lemma log_etaConst_gt : (95 / 1000 : ℝ) < Real.log etaConst := by
  have h1 : Real.exp (95 / 1000 : ℝ) < etaConst := by
    have hpow : Real.exp (95 / 1000 : ℝ) ^ 20 = Real.exp (19 / 10 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hbnd := Complex.exp_bound' (x := ((19 / 10 : ℝ) : ℂ)) (n := 8) (by norm_num)
    have hsumC : (∑ m ∈ Finset.range 8, ((19 / 10 : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) =
        (((∑ i ∈ Finset.range 8, (19 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    have hpos : (∑ i ∈ Finset.range 8, (19 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤
        Real.exp (19 / 10 : ℝ) := by
      exact Real.sum_le_exp_of_nonneg (by norm_num) 8
    rw [← Complex.ofReal_exp, hsumC, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hpos)] at hbnd
    norm_num at hbnd
    have he19 : Real.exp (19 / 10 : ℝ) < 67 / 10 := by
      linarith
    have heta20 : (67 / 10 : ℝ) < etaConst ^ 20 := by
      rw [etaConst_def]
      norm_num
    have hlt20 : Real.exp (95 / 1000 : ℝ) ^ 20 < etaConst ^ 20 := by linarith
    by_contra hge
    push Not at hge
    have hpow_ge : etaConst ^ 20 ≤ Real.exp (95 / 1000 : ℝ) ^ 20 :=
      pow_le_pow_left₀ etaConst_pos.le hge 20
    linarith
  have h2 : Real.exp (95 / 1000 : ℝ) < Real.exp (Real.log etaConst) := by
    rwa [Real.exp_log etaConst_pos]
  exact Real.exp_lt_exp.mp h2

lemma log_etaConst_lt : Real.log etaConst < 1 / 10 := by
  have h1 : etaConst < Real.exp (1 / 10 : ℝ) := by
    have hexp := Real.sum_le_exp_of_nonneg (x := (1 / 10 : ℝ)) (by norm_num) 3
    have hsum : (∑ i ∈ Finset.range 3, (1 / 10 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 221 / 200 := by
      simp [Finset.sum_range_succ]
      norm_num
    rw [etaConst_def]
    linarith
  have h2 : Real.exp (Real.log etaConst) < Real.exp (1 / 10 : ℝ) := by
    rwa [Real.exp_log etaConst_pos]
  exact Real.exp_lt_exp.mp h2

/-! ### Taylor Polynomial Bounds for `Real.cos`, `Real.sin`, and `Real.exp` -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hdiff : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hpos : ∀ t : ℝ, 0 < t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdiff t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hdiff t).deriv]
    exact hpos t ht
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  linarith

private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h0 := nonneg_of_deriv_nonneg
    (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (fun t ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)) using 1
        ring
      convert hp.sub (Real.hasDerivAt_cos t) using 1
      ring) (by norm_num) (fun t ht ↦ by linarith [Real.sin_gt_sub_cube ht]) hx
  linarith

private lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h0 := nonneg_of_deriv_nonneg
    (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (fun t ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        convert (((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)) using 1
        · ext u; simp
        · ring
      exact hp.sub (Real.hasDerivAt_sin t))
    (by norm_num) (fun t ht ↦ by linarith [cos_le_quartic ht.le]) hx
  linarith

private lemma sextic_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h0 := nonneg_of_deriv_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (fun t ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        convert ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720)) using 1
        ring
      convert (Real.hasDerivAt_cos t).sub hp using 1
      ring) (by norm_num) (fun t ht ↦ by linarith [sin_le_quintic ht.le]) hx
  linarith

private lemma septic_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h0 := nonneg_of_deriv_nonneg
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (fun t ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
        convert ((((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040)) using 1
        · ext u; simp
        · ring
      exact (Real.hasDerivAt_sin t).sub hp)
    (by norm_num) (fun t ht ↦ by linarith [sextic_le_cos ht.le]) hx
  linarith

private lemma exp_le_of_nonneg_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ ∑ i ∈ Finset.range 7, x ^ i / (Nat.factorial i : ℝ) + x ^ 7 / 2520 := by
  have hbnd := Complex.exp_bound' (x := (x : ℂ)) (n := 7) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0]; linarith)
  have hpos : (∑ i ∈ Finset.range 7, x ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 7
  have hsumC : (∑ m ∈ Finset.range 7, (x : ℂ) ^ m / (m.factorial : ℂ)) =
      (((∑ i ∈ Finset.range 7, x ^ i / (Nat.factorial i : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [← Complex.ofReal_exp, hsumC, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hpos)] at hbnd
  simp only [Complex.norm_real, Real.norm_of_nonneg hx0] at hbnd
  have hfact : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num
  rw [hfact] at hbnd
  linarith

/-- Degree-5 Taylor lower polynomial for $\exp(r/8)^8$ (`r ≥ 0`). -/
noncomputable def polyExpPosLo (r : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 6, (r / 8) ^ i / (Nat.factorial i : ℝ)) ^ 8

lemma polyExpPosLo_def (r : ℝ) :
    polyExpPosLo r = (∑ i ∈ Finset.range 6, (r / 8) ^ i / (Nat.factorial i : ℝ)) ^ 8 := by
  unfold polyExpPosLo; rfl

/-- Degree-6 Taylor upper polynomial with remainder for $\exp(r/32)^{32}$ (`0 ≤ r ≤ 16`). -/
noncomputable def polyExpPosHi (r : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 7, (r / 32) ^ i / (Nat.factorial i : ℝ) + (r / 32) ^ 7 / 2520) ^ 32

lemma polyExpPosHi_def (r : ℝ) :
    polyExpPosHi r =
      (∑ i ∈ Finset.range 7, (r / 32) ^ i / (Nat.factorial i : ℝ) + (r / 32) ^ 7 / 2520) ^ 32 := by
  unfold polyExpPosHi; rfl

private lemma polyExpPosLo_pos {r : ℝ} (hr0 : 0 ≤ r) : 0 < polyExpPosLo r := by
  have h1 : 1 ≤ ∑ i ∈ Finset.range 6, (r / 8) ^ i / (Nat.factorial i : ℝ) := by
    have h0 : ∑ i ∈ Finset.range 1, (r / 8) ^ i / (Nat.factorial i : ℝ) = 1 := by simp
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by norm_num))
      (fun _ _ _ ↦ by positivity : ∀ i ∈ Finset.range 6, i ∉ Finset.range 1 →
        0 ≤ (r / 8) ^ i / (Nat.factorial i : ℝ))
    linarith
  dsimp [polyExpPosLo]
  positivity

/-- Rational Taylor lower bound `polyExpPosLo r ≤ Real.exp x` for `0 ≤ r ≤ x`. -/
lemma exp_lower_rat_eight {x r : ℝ} (hr0 : 0 ≤ r) (hx : r ≤ x) :
    polyExpPosLo r ≤ Real.exp x := by
  have h1 := Real.sum_le_exp_of_nonneg (x := r / 8) (by positivity) 6
  have h2 : polyExpPosLo r ≤ Real.exp (r / 8) ^ 8 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) h1 8
  have h3 : Real.exp (r / 8) ^ 8 = Real.exp r := by
    rw [← Real.exp_nat_mul]; ring_nf
  linarith [Real.exp_le_exp.mpr hx]

/-- Rational Taylor upper bound `Real.exp x ≤ polyExpPosHi r` for `0 ≤ x ≤ r ≤ 16`. -/
lemma exp_upper_rat_eight {x r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 16) (hx : x ≤ r) :
    Real.exp x ≤ polyExpPosHi r := by
  have h1 := exp_le_of_nonneg_le_half (x := r / 32) (by positivity) (by linarith)
  have h2 : Real.exp (r / 32) ^ 32 ≤ polyExpPosHi r :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 32
  have h3 : Real.exp (r / 32) ^ 32 = Real.exp r := by
    rw [← Real.exp_nat_mul]; ring_nf
  linarith [Real.exp_le_exp.mpr hx]

private noncomputable def polyExpLo (x : ℝ) : ℝ :=
  if 0 ≤ x then polyExpPosLo x else (polyExpPosHi (-x))⁻¹

private noncomputable def polyExpHi (x : ℝ) : ℝ :=
  if 0 ≤ x then polyExpPosHi x else (polyExpPosLo (-x))⁻¹

private lemma polyExpLo_le_exp {x : ℝ} (hx : -16 ≤ x) : polyExpLo x ≤ Real.exp x := by
  dsimp [polyExpLo]
  split_ifs with h0
  · exact exp_lower_rat_eight h0 le_rfl
  · have hup := exp_upper_rat_eight (x := -x) (r := -x) (by linarith) (by linarith) le_rfl
    have hinv := inv_anti₀ (Real.exp_pos (-x)) hup
    rwa [Real.exp_neg, inv_inv] at hinv

private lemma exp_le_polyExpHi {x : ℝ} (hx : x ≤ 16) : Real.exp x ≤ polyExpHi x := by
  dsimp [polyExpHi]
  split_ifs with h0
  · exact exp_upper_rat_eight h0 hx le_rfl
  · have hlo := exp_lower_rat_eight (x := -x) (r := -x) (by linarith) le_rfl
    have hinv := inv_anti₀ (polyExpPosLo_pos (by linarith)) hlo
    rwa [Real.exp_neg, inv_inv] at hinv

/-! ### Lemma `\label{lem:eta^4}`: Expansion Near $0$ -/

private noncomputable def fourStepLogSum (z : ℂ) : ℝ :=
  z.re + (iterExp 1 z).re + (iterExp 2 z).re + (iterExp 3 z).re

private lemma fourStepLogSum_eq (z : ℂ) :
    fourStepLogSum z = z.re + (iterExp 1 z).re + (iterExp 2 z).re + (iterExp 3 z).re :=
  rfl

private lemma norm_deriv_iterExp_four_eq_exp (z : ℂ) :
    ‖deriv (iterExp 4) z‖ = Real.exp (fourStepLogSum z) := by
  rw [norm_deriv_iterExp_eq_exp_sum 4 z]
  simp [Finset.sum_range_succ, fourStepLogSum_eq, add_assoc]

private lemma iterExp_add_int_mul_two_pi_mul_I (n : ℕ) (z : ℂ) (k : ℤ) :
    iterExp (n + 1) (z + (k : ℤ) * (2 * Real.pi * Complex.I)) = iterExp (n + 1) z := by
  rw [iterExp_succ', iterExp_succ', Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
  simp

private lemma fourStepLogSum_add_int_mul_two_pi_mul_I (z : ℂ) (k : ℤ) :
    fourStepLogSum (z + (k : ℤ) * (2 * Real.pi * Complex.I)) = fourStepLogSum z := by
  simp only [fourStepLogSum_eq, iterExp_add_int_mul_two_pi_mul_I]
  have hre : (z + (k : ℤ) * (2 * Real.pi * Complex.I)).re = z.re := by simp
  rw [hre]

private lemma fourStepLogSum_conj (z : ℂ) :
    fourStepLogSum (starRingEnd ℂ z) = fourStepLogSum z := by
  have hconj : ∀ n : ℕ, iterExp n (starRingEnd ℂ z) = starRingEnd ℂ (iterExp n z) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterExp_succ, iterExp_succ, ih, Complex.exp_conj]
  simp only [fourStepLogSum_eq, hconj, Complex.conj_re]

private lemma fourStepLogSum_bottom_ge {x : ℝ} (hx : -3 ≤ x) :
    (2 / 5 : ℝ) ≤ fourStepLogSum (x : ℂ) := by
  simp only [fourStepLogSum_eq, iterExp_ofReal, Complex.ofReal_re]
  have h1 : 0 < iterRealExp 1 x := by
    rw [iterRealExp_succ, iterRealExp_zero]; exact Real.exp_pos x
  have h2 : 1 ≤ iterRealExp 2 x := by
    rw [iterRealExp_succ]; exact Real.one_le_exp h1.le
  have h3 : Real.exp 1 ≤ iterRealExp 3 x := by
    rw [iterRealExp_succ]; exact Real.exp_le_exp.mpr h2
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    have hsum : (∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 5 / 2 := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  linarith

private lemma fourStepLogSum_left_edge_ge (y : ℝ) :
    (2 / 5 : ℝ) ≤ fourStepLogSum ((-3 : ℝ) + (y : ℂ) * Complex.I) := by
  let w : ℂ := (-3 : ℝ) + (y : ℂ) * Complex.I
  have hw_re : w.re = -3 := by simp [w]
  have hw_im : w.im = y := by simp [w]
  have he3_lt : Real.exp (-3 : ℝ) < 1 / 20 := by
    have hexp3 : (20 : ℝ) < Real.exp 3 := by
      have hs := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 9
      norm_num [Finset.sum_range_succ] at hs
      linarith
    rw [Real.exp_neg 3, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 3) (by norm_num : (0 : ℝ) < 20)).mpr hexp3
  set u₁ : ℝ := (iterExp 1 w).re
  set v₁ : ℝ := (iterExp 1 w).im
  have hu₁_eq : u₁ = Real.exp (-3 : ℝ) * Real.cos y := by
    simp [u₁, iterExp_succ, Complex.exp_re, hw_re, hw_im]
  have hv₁_eq : v₁ = Real.exp (-3 : ℝ) * Real.sin y := by
    simp [v₁, iterExp_succ, Complex.exp_im, hw_re, hw_im]
  have hu₁_abs : |u₁| ≤ 1 / 20 := by
    rw [hu₁_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_cos_le_one y, Real.exp_pos (-3 : ℝ)]
  have hv₁_abs : |v₁| ≤ 1 / 20 := by
    rw [hv₁_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_sin_le_one y, Real.exp_pos (-3 : ℝ)]
  have heu₁_lo : (19 / 20 : ℝ) ≤ Real.exp u₁ := by
    linarith [Real.add_one_le_exp (-(1 / 20 : ℝ)), Real.exp_le_exp.mpr (abs_le.mp hu₁_abs).1]
  have heu₁_hi : Real.exp u₁ ≤ 106 / 100 := by
    have h2 := exp_upper_rat_eight (x := 1 / 20) (r := 1 / 20) (by norm_num) (by norm_num) le_rfl
    have h3 : polyExpPosHi (1 / 20) < 106 / 100 := by
      have hbase : ∑ i ∈ Finset.range 7, ((1 / 20 : ℝ) / 32) ^ i / (Nat.factorial i : ℝ) +
          ((1 / 20 : ℝ) / 32) ^ 7 / 2520 ≤ 10016 / 10000 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num
      have hpow : ((10016 / 10000 : ℝ)) ^ 32 < 106 / 100 := by norm_num
      dsimp [polyExpPosHi]
      exact (pow_le_pow_left₀ (by positivity) hbase 32).trans_lt hpow
    exact (Real.exp_le_exp.mpr (abs_le.mp hu₁_abs).2).trans (by linarith)
  have hcv₁_lo : (799 / 800 : ℝ) ≤ Real.cos v₁ := by
    have hvsq : v₁ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_le.mp hv₁_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := v₁)]
  set u₂ : ℝ := (iterExp 2 w).re
  set v₂ : ℝ := (iterExp 2 w).im
  have hu₂_lo : (94 / 100 : ℝ) ≤ u₂ := by
    have hu₂_eq : u₂ = Real.exp u₁ * Real.cos v₁ := by
      simp [u₂, u₁, v₁, iterExp_succ, Complex.exp_re]
    rw [hu₂_eq]; nlinarith [Real.exp_pos u₁]
  have hv₂_abs : |v₂| ≤ 1 / 15 := by
    have hv₂_eq : v₂ = Real.exp u₁ * Real.sin v₁ := by
      simp [v₂, u₁, v₁, iterExp_succ, Complex.exp_im]
    rw [hv₂_eq, abs_mul, abs_of_pos (Real.exp_pos u₁)]
    have hsin_le : |Real.sin v₁| ≤ 1 / 20 := Real.abs_sin_le_abs.trans hv₁_abs
    nlinarith [Real.exp_pos u₁]
  have heu₂_lo : (51 / 20 : ℝ) ≤ Real.exp u₂ := by
    have h2 := Real.sum_le_exp_of_nonneg (x := (94 / 100 : ℝ)) (by norm_num) 6
    have h3 : (51 / 20 : ℝ) ≤
        ∑ i ∈ Finset.range 6, (94 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      simp [Finset.sum_range_succ]; norm_num
    linarith [Real.exp_le_exp.mpr hu₂_lo]
  have hcv₂_lo : (449 / 450 : ℝ) ≤ Real.cos v₂ := by
    have hvsq : v₂ ^ 2 ≤ (1 / 15 : ℝ) ^ 2 := by nlinarith [abs_le.mp hv₂_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := v₂)]
  have hu₃_lo : (254 / 100 : ℝ) ≤ (iterExp 3 w).re := by
    have hu₃_eq : (iterExp 3 w).re = Real.exp u₂ * Real.cos v₂ := by
      simp [u₂, v₂, iterExp_succ, Complex.exp_re]
    rw [hu₃_eq]; nlinarith [Real.exp_pos u₂]
  rw [fourStepLogSum_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  change -3 + u₁ + u₂ + (iterExp 3 w).re ≥ 2 / 5
  linarith [(abs_le.mp hu₁_abs).1]

private noncomputable def polyCosLo (t : ℝ) : ℝ :=
  1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720

private noncomputable def polyCosHi (t : ℝ) : ℝ :=
  1 - t ^ 2 / 2 + t ^ 4 / 24

private noncomputable def polySinLo (t : ℝ) : ℝ :=
  max 0 (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)

private noncomputable def polySinHi (t : ℝ) : ℝ :=
  min 1 (t - t ^ 3 / 6 + t ^ 5 / 120)

private noncomputable def rightBoxLower (c_lo c_hi s_lo s_hi : ℝ) : ℝ :=
  let u1_lo := (11 / 10 : ℝ) * c_lo
  let u1_hi := (11 / 10 : ℝ) * c_hi
  let v1_hi := (11 / 10 : ℝ) * s_hi
  let v1_lo := (11 / 10 : ℝ) * s_lo
  let cv1_lo := polyCosLo v1_hi
  let cv1_hi := polyCosHi v1_lo
  let sv1_hi := polySinHi v1_hi
  let eu1_lo := polyExpLo u1_lo
  let eu1_hi := polyExpHi u1_hi
  let u2_lo := min (eu1_lo * cv1_lo) (eu1_hi * cv1_lo)
  let u2_hi := max (eu1_lo * cv1_hi) (eu1_hi * cv1_hi)
  let v2_hi := eu1_hi * sv1_hi
  let cv2_lo := polyCosLo v2_hi
  let eu2_lo := polyExpLo u2_lo
  let eu2_hi := polyExpHi u2_hi
  let u3_lo := min (eu2_lo * cv2_lo) (eu2_hi * cv2_lo)
  (95 / 1000 : ℝ) + u1_lo + u2_lo + u3_lo

private def rightBoxValid (c_lo c_hi s_lo s_hi : ℝ) : Prop :=
  -1 ≤ c_lo ∧ c_hi ≤ 1 ∧
  -16 ≤ min (polyExpLo ((11 / 10 : ℝ) * c_lo) * polyCosLo ((11 / 10 : ℝ) * s_hi))
    (polyExpHi ((11 / 10 : ℝ) * c_hi) * polyCosLo ((11 / 10 : ℝ) * s_hi)) ∧
  max (polyExpLo ((11 / 10 : ℝ) * c_lo) * polyCosHi ((11 / 10 : ℝ) * s_lo))
    (polyExpHi ((11 / 10 : ℝ) * c_hi) * polyCosHi ((11 / 10 : ℝ) * s_lo)) ≤ 16 ∧
  polyExpHi ((11 / 10 : ℝ) * c_hi) * polySinHi ((11 / 10 : ℝ) * s_hi) ≤ 314 / 100 ∧
  (2 / 5 : ℝ) ≤ rightBoxLower c_lo c_hi s_lo s_hi

private lemma fourStepLogSum_right_of_bounds {y c_lo c_hi s_lo s_hi : ℝ}
    (hc_lo : c_lo ≤ Real.cos y) (hc_hi : Real.cos y ≤ c_hi)
    (hs_lo : s_lo ≤ Real.sin y) (hs_hi : Real.sin y ≤ s_hi)
    (hs_nonneg : 0 ≤ s_lo) (hs_hi_le : s_hi ≤ 1)
    (hvalid : rightBoxValid c_lo c_hi s_lo s_hi) :
    (2 / 5 : ℝ) ≤ fourStepLogSum ((Real.log etaConst : ℝ) + (y : ℂ) * Complex.I) := by
  rcases hvalid with ⟨hc_lo_ge, hc_hi_le, hu2_lo_ge, hu2_hi_le, hv2_lt, hge⟩
  let w : ℂ := (Real.log etaConst : ℝ) + (y : ℂ) * Complex.I
  have hw_re : w.re = Real.log etaConst := by simp [w]
  have hw_im : w.im = y := by simp [w]
  have hexp_re : Real.exp w.re = 11 / 10 := by
    rw [hw_re, Real.exp_log etaConst_pos, etaConst_def]
  set u₁ : ℝ := (iterExp 1 w).re
  set v₁ : ℝ := (iterExp 1 w).im
  have hu₁_b : (11 / 10 : ℝ) * c_lo ≤ u₁ ∧ u₁ ≤ (11 / 10 : ℝ) * c_hi := by
    have : u₁ = (11 / 10 : ℝ) * Real.cos y := by
      simp [u₁, iterExp_succ, Complex.exp_re, hexp_re, hw_im]
    rw [this]; constructor <;> linarith
  have hv₁_b : (11 / 10 : ℝ) * s_lo ≤ v₁ ∧ v₁ ≤ (11 / 10 : ℝ) * s_hi := by
    have : v₁ = (11 / 10 : ℝ) * Real.sin y := by
      simp [v₁, iterExp_succ, Complex.exp_im, hexp_re, hw_im]
    rw [this]; constructor <;> linarith
  have hv₁_nonneg : 0 ≤ v₁ := by linarith
  have heu₁_lo : polyExpLo ((11 / 10 : ℝ) * c_lo) ≤ Real.exp u₁ :=
    (polyExpLo_le_exp (by linarith)).trans (Real.exp_le_exp.mpr hu₁_b.1)
  have heu₁_hi : Real.exp u₁ ≤ polyExpHi ((11 / 10 : ℝ) * c_hi) :=
    (Real.exp_le_exp.mpr hu₁_b.2).trans (exp_le_polyExpHi (by linarith))
  have hcv₁_lo : polyCosLo ((11 / 10 : ℝ) * s_hi) ≤ Real.cos v₁ :=
    (sextic_le_cos (by linarith)).trans (Real.strictAntiOn_cos.antitoneOn
      ⟨hv₁_nonneg, by linarith [Real.two_le_pi]⟩
      ⟨by linarith, by linarith [Real.two_le_pi]⟩ hv₁_b.2)
  have hcv₁_hi : Real.cos v₁ ≤ polyCosHi ((11 / 10 : ℝ) * s_lo) :=
    (Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.two_le_pi]⟩
      ⟨hv₁_nonneg, by linarith [Real.two_le_pi]⟩ hv₁_b.1).trans (cos_le_quartic (by linarith))
  have hsv₁_lo : 0 ≤ Real.sin v₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hv₁_nonneg (by linarith [Real.two_le_pi])
  have hpi2_gt : (314 / 100 : ℝ) < Real.pi := by
    have := Real.pi_gt_d2; norm_num at this; linarith
  have hsv₁_hi : Real.sin v₁ ≤ polySinHi ((11 / 10 : ℝ) * s_hi) := by
    refine le_min (Real.sin_le_one v₁) ?_
    have hm := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hv₁_b.2
    exact hm.trans (sin_le_quintic (by linarith))
  set u₂ : ℝ := (iterExp 2 w).re
  set v₂ : ℝ := (iterExp 2 w).im
  set u2_lo := min (polyExpLo ((11 / 10 : ℝ) * c_lo) * polyCosLo ((11 / 10 : ℝ) * s_hi))
    (polyExpHi ((11 / 10 : ℝ) * c_hi) * polyCosLo ((11 / 10 : ℝ) * s_hi))
  set u2_hi := max (polyExpLo ((11 / 10 : ℝ) * c_lo) * polyCosHi ((11 / 10 : ℝ) * s_lo))
    (polyExpHi ((11 / 10 : ℝ) * c_hi) * polyCosHi ((11 / 10 : ℝ) * s_lo))
  have hu₂_b : u2_lo ≤ u₂ ∧ u₂ ≤ u2_hi := by
    have hu₂_eq : u₂ = Real.exp u₁ * Real.cos v₁ := by
      simp [u₂, u₁, v₁, iterExp_succ, Complex.exp_re]
    rw [hu₂_eq]
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hcv₁_lo (Real.exp_pos u₁).le
      have h2 : u2_lo ≤ Real.exp u₁ * polyCosLo ((11 / 10 : ℝ) * s_hi) := by
        rcases le_total 0 (polyCosLo ((11 / 10 : ℝ) * s_hi)) with hc | hc
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right heu₁_lo hc)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right heu₁_hi hc)
      exact h2.trans h1
    · have h1 := mul_le_mul_of_nonneg_left hcv₁_hi (Real.exp_pos u₁).le
      have h2 : Real.exp u₁ * polyCosHi ((11 / 10 : ℝ) * s_lo) ≤ u2_hi := by
        rcases le_total 0 (polyCosHi ((11 / 10 : ℝ) * s_lo)) with hc | hc
        · exact (mul_le_mul_of_nonneg_right heu₁_hi hc).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_right heu₁_lo hc).trans (le_max_left _ _)
      exact h1.trans h2
  set v2_hi := polyExpHi ((11 / 10 : ℝ) * c_hi) * polySinHi ((11 / 10 : ℝ) * s_hi)
  have hv₂_b : 0 ≤ v₂ ∧ v₂ ≤ v2_hi := by
    have hv₂_eq : v₂ = Real.exp u₁ * Real.sin v₁ := by
      simp [v₂, u₁, v₁, iterExp_succ, Complex.exp_im]
    rw [hv₂_eq]
    exact ⟨mul_nonneg (Real.exp_pos u₁).le hsv₁_lo,
      mul_le_mul heu₁_hi hsv₁_hi hsv₁_lo ((Real.exp_pos u₁).le.trans heu₁_hi)⟩
  have heu₂_lo : polyExpLo u2_lo ≤ Real.exp u₂ :=
    (polyExpLo_le_exp hu2_lo_ge).trans (Real.exp_le_exp.mpr hu₂_b.1)
  have heu₂_hi : Real.exp u₂ ≤ polyExpHi u2_hi :=
    (Real.exp_le_exp.mpr hu₂_b.2).trans (exp_le_polyExpHi hu2_hi_le)
  have hv2_pi : v2_hi ≤ Real.pi := hv2_lt.trans (by linarith [Real.pi_gt_d2])
  have hcv₂_lo : polyCosLo v2_hi ≤ Real.cos v₂ :=
    (sextic_le_cos (hv₂_b.1.trans hv₂_b.2)).trans
      (Real.strictAntiOn_cos.antitoneOn ⟨hv₂_b.1, hv₂_b.2.trans hv2_pi⟩
        ⟨hv₂_b.1.trans hv₂_b.2, hv2_pi⟩ hv₂_b.2)
  set u3_lo := min (polyExpLo u2_lo * polyCosLo v2_hi) (polyExpHi u2_hi * polyCosLo v2_hi)
  have hu₃_ge : u3_lo ≤ (iterExp 3 w).re := by
    have hu₃_eq : (iterExp 3 w).re = Real.exp u₂ * Real.cos v₂ := by
      simp [u₂, v₂, iterExp_succ, Complex.exp_re]
    rw [hu₃_eq]
    have h1 := mul_le_mul_of_nonneg_left hcv₂_lo (Real.exp_pos u₂).le
    have h2 : u3_lo ≤ Real.exp u₂ * polyCosLo v2_hi := by
      rcases le_total 0 (polyCosLo v2_hi) with hc | hc
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right heu₂_lo hc)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right heu₂_hi hc)
    exact h2.trans h1
  rw [fourStepLogSum_eq, hw_re]
  have hrb : rightBoxLower c_lo c_hi s_lo s_hi =
      (95 / 1000 : ℝ) + (11 / 10 : ℝ) * c_lo + u2_lo + u3_lo := rfl
  linarith [log_etaConst_gt, hu₁_b.1, hu₂_b.1]

private lemma sin_le_polySinHi_of_le {y b : ℝ} (hy0 : 0 ≤ y) (hyb : y ≤ b) (hb : b ≤ 158 / 100) :
    Real.sin y ≤ polySinHi b := by
  refine le_min (Real.sin_le_one y) ?_
  have hb0 : 0 ≤ b := hy0.trans hyb
  set S : ℝ := b ^ 2 + b * y + y ^ 2
  have hS_nonneg : 0 ≤ S := by dsimp [S]; positivity
  have hS_le : S ≤ 3 * (158 / 100 : ℝ) ^ 2 := by dsimp [S]; nlinarith
  have hquart_id : 9 * (b ^ 4 + b ^ 3 * y + b ^ 2 * y ^ 2 + b * y ^ 3 + y ^ 4) =
      5 * S ^ 2 + 4 * (b - y) ^ 2 * S + 3 * b * y * (b - y) ^ 2 := by dsimp [S]; ring
  have hquart_ge : 5 * S ^ 2 ≤ 9 * (b ^ 4 + b ^ 3 * y + b ^ 2 * y ^ 2 + b * y ^ 3 + y ^ 4) := by
    have : 0 ≤ 4 * (b - y) ^ 2 * S + 3 * b * y * (b - y) ^ 2 := by positivity
    linarith
  have hdiff : (b - b ^ 3 / 6 + b ^ 5 / 120) - (y - y ^ 3 / 6 + y ^ 5 / 120) =
      (b - y) * (1 - S / 6 +
        (b ^ 4 + b ^ 3 * y + b ^ 2 * y ^ 2 + b * y ^ 3 + y ^ 4) / 120) := by dsimp [S]; ring
  have hnonneg : 0 ≤ 1 - S / 6 +
      (b ^ 4 + b ^ 3 * y + b ^ 2 * y ^ 2 + b * y ^ 3 + y ^ 4) / 120 := by
    nlinarith [sq_nonneg (S - 18)]
  have hmono : y - y ^ 3 / 6 + y ^ 5 / 120 ≤ b - b ^ 3 / 6 + b ^ 5 / 120 := by nlinarith
  exact (sin_le_quintic hy0).trans hmono

private lemma septic_sin_le_of_le {a y : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 131 / 100) (hay : a ≤ y) (hy : y ≤ 158 / 100) :
    a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 ≤ Real.sin y := by
  have hpi2 : (314 / 100 : ℝ) < Real.pi := by
    have := Real.pi_gt_d2; norm_num at this; linarith
  rcases le_or_gt y (Real.pi / 2) with hy2 | hy2
  · exact (septic_le_sin ha0).trans (Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, hy2⟩ hay)
  · have hsym : Real.sin y = Real.sin (Real.pi - y) := (Real.sin_pi_sub y).symm
    rw [hsym]
    have hrem_lo : (156 / 100 : ℝ) ≤ Real.pi - y := by linarith
    have hrem_hi : Real.pi - y ≤ Real.pi / 2 := by linarith
    have hsin_rem : (999 / 1000 : ℝ) ≤ Real.sin (Real.pi - y) := by
      have h1 := (septic_le_sin (by norm_num : (0 : ℝ) ≤ 156 / 100)).trans
        (Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, hrem_hi⟩ hrem_lo)
      norm_num at h1
      linarith
    have ha_up : a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 ≤ 99 / 100 := by
      have h7 : 0 ≤ a ^ 7 / 5040 := by positivity
      have hcoeff : a ^ 5 / 120 ≤ (1 / 6 - 152 / 1000) * a ^ 3 := by
        have hsq : a ^ 2 ≤ (131 / 100 : ℝ) ^ 2 := by nlinarith
        have h3 : 0 ≤ a ^ 3 := by positivity
        nlinarith
      rcases le_or_gt a 1 with ha1 | ha1
      · rcases le_or_gt a (98 / 100) with ha98 | ha98
        · have : 0 ≤ (1 / 6 : ℝ) * a ^ 3 - a ^ 5 / 120 := by
            have : a ^ 2 ≤ 1 := by nlinarith
            have : 0 ≤ a ^ 3 := by positivity
            nlinarith
          linarith
        · have : (98 / 100 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha98.le 3
          linarith
      · have hcube : 1 + 3 * (a - 1) + 3 * (a - 1) ^ 2 ≤ a ^ 3 := by
          have : a ^ 3 = 1 + 3 * (a - 1) + 3 * (a - 1) ^ 2 + (a - 1) ^ 3 := by ring
          have : 0 ≤ (a - 1) ^ 3 := by positivity
          linarith
        nlinarith [sq_nonneg (a - 1)]
    linarith

private lemma fourStepLogSum_right_of_interval {y a b : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 131 / 100) (hay : a ≤ y) (hyb : y ≤ b) (hb : b ≤ 158 / 100)
    (hvalid : rightBoxValid (polyCosLo b) (polyCosHi a) (polySinLo a) (polySinHi b)) :
    (2 / 5 : ℝ) ≤ fourStepLogSum ((Real.log etaConst : ℝ) + (y : ℂ) * Complex.I) := by
  have hy0 : 0 ≤ y := ha0.trans hay
  have hpi2 : (314 / 100 : ℝ) < Real.pi := by
    have := Real.pi_gt_d2; norm_num at this; linarith
  have hypi : y ≤ Real.pi := by linarith
  have hbpi : b ≤ Real.pi := by linarith
  refine fourStepLogSum_right_of_bounds ?_ ?_ ?_ ?_ (le_max_left _ _) (min_le_left _ _) hvalid
  · exact (sextic_le_cos (ha0.trans (hay.trans hyb))).trans
      (Real.strictAntiOn_cos.antitoneOn ⟨hy0, hypi⟩ ⟨ha0.trans (hay.trans hyb), hbpi⟩ hyb)
  · exact (Real.strictAntiOn_cos.antitoneOn ⟨ha0, hay.trans hypi⟩ ⟨hy0, hypi⟩ hay).trans
      (cos_le_quartic ha0)
  · exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi hy0 hypi)
      (septic_sin_le_of_le ha0 ha hay (hyb.trans hb))
  · exact sin_le_polySinHi_of_le hy0 hyb hb

private lemma fourStepLogSum_right_of_pi_sub {y a b : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 131 / 100) (hay : a ≤ Real.pi - y) (hyb : Real.pi - y ≤ b)
    (hb : b ≤ 158 / 100)
    (hvalid : rightBoxValid (-polyCosHi a) (-polyCosLo b) (polySinLo a) (polySinHi b)) :
    (2 / 5 : ℝ) ≤ fourStepLogSum ((Real.log etaConst : ℝ) + (y : ℂ) * Complex.I) := by
  set t : ℝ := Real.pi - y
  have ht0 : 0 ≤ t := ha0.trans hay
  have hpi2 : (314 / 100 : ℝ) < Real.pi := by
    have := Real.pi_gt_d2; norm_num at this; linarith
  have htpi : t ≤ Real.pi := by linarith
  have hbpi : b ≤ Real.pi := by linarith
  have hcos_eq : Real.cos y = -Real.cos t := by
    have : y = Real.pi - t := by dsimp [t]; ring
    rw [this, Real.cos_pi_sub]
  have hsin_eq : Real.sin y = Real.sin t := by
    have : y = Real.pi - t := by dsimp [t]; ring
    rw [this, Real.sin_pi_sub]
  refine fourStepLogSum_right_of_bounds ?_ ?_ ?_ ?_ (le_max_left _ _) (min_le_left _ _) hvalid
  · rw [hcos_eq]
    exact neg_le_neg ((Real.strictAntiOn_cos.antitoneOn ⟨ha0, hay.trans htpi⟩
      ⟨ht0, htpi⟩ hay).trans (cos_le_quartic ha0))
  · rw [hcos_eq]
    exact neg_le_neg ((sextic_le_cos (ha0.trans (hay.trans hyb))).trans
      (Real.strictAntiOn_cos.antitoneOn ⟨ht0, htpi⟩ ⟨ha0.trans (hay.trans hyb), hbpi⟩ hyb))
  · rw [hsin_eq]
    exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi)
      (septic_sin_le_of_le ha0 ha hay (hyb.trans hb))
  · rw [hsin_eq]
    exact sin_le_polySinHi_of_le ht0 hyb hb

private lemma rightBoxValid_direct_check (k0 k1 : ℕ)
    (h : rightBoxValid (polyCosLo (k1 * 314160 / 2400000)) (polyCosHi (k0 * 314159 / 2400000))
      (polySinLo (k0 * 314159 / 2400000)) (polySinHi (k1 * 314160 / 2400000))) :
    rightBoxValid (polyCosLo (k1 * 314160 / 2400000)) (polyCosHi (k0 * 314159 / 2400000))
      (polySinLo (k0 * 314159 / 2400000)) (polySinHi (k1 * 314160 / 2400000)) :=
  h

private lemma rightBoxValid_pi_sub_check (k0 k1 : ℕ)
    (h : rightBoxValid (-polyCosHi (k0 * 314159 / 2400000)) (-polyCosLo (k1 * 314160 / 2400000))
      (polySinLo (k0 * 314159 / 2400000)) (polySinHi (k1 * 314160 / 2400000))) :
    rightBoxValid (-polyCosHi (k0 * 314159 / 2400000)) (-polyCosLo (k1 * 314160 / 2400000))
      (polySinLo (k0 * 314159 / 2400000)) (polySinHi (k1 * 314160 / 2400000)) :=
  h

private lemma fourStepLogSum_right_edge_ge {y : ℝ} (hy0 : 0 ≤ y) (hypi : y ≤ Real.pi) :
    (2 / 5 : ℝ) ≤ fourStepLogSum ((Real.log etaConst : ℝ) + (y : ℂ) * Complex.I) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hstep_dir : ∀ k0 k1 : ℕ, k0 ≤ 10 → k1 ≤ 12 →
      (k0 : ℝ) * Real.pi / 24 ≤ y → y ≤ (k1 : ℝ) * Real.pi / 24 →
      rightBoxValid (polyCosLo (k1 * 31416 / 240000)) (polyCosHi (k0 * 31415 / 240000))
        (polySinLo (k0 * 31415 / 240000)) (polySinHi (k1 * 31416 / 240000)) →
      (2 / 5 : ℝ) ≤ fourStepLogSum ((Real.log etaConst : ℝ) + (y : ℂ) * Complex.I) := by
    intro k0 k1 hk0 hk1 hlo hhi hv
    have hk1R : (k1 : ℝ) ≤ 12 := by exact_mod_cast hk1
    have hk0R : (k0 : ℝ) ≤ 10 := by exact_mod_cast hk0
    exact fourStepLogSum_right_of_interval (by positivity) (by nlinarith)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k0])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k1]) (by nlinarith) hv
  have hstep_sub : ∀ k0 k1 : ℕ, k0 ≤ 10 → k1 ≤ 12 →
      (k0 : ℝ) * Real.pi / 24 ≤ Real.pi - y → Real.pi - y ≤ (k1 : ℝ) * Real.pi / 24 →
      rightBoxValid (-polyCosHi (k0 * 31415 / 240000)) (-polyCosLo (k1 * 31416 / 240000))
        (polySinLo (k0 * 31415 / 240000)) (polySinHi (k1 * 31416 / 240000)) →
      (2 / 5 : ℝ) ≤ fourStepLogSum ((Real.log etaConst : ℝ) + (y : ℂ) * Complex.I) := by
    intro k0 k1 hk0 hk1 hlo hhi hv
    have hk1R : (k1 : ℝ) ≤ 12 := by exact_mod_cast hk1
    have hk0R : (k0 : ℝ) ≤ 10 := by exact_mod_cast hk0
    exact fourStepLogSum_right_of_pi_sub (by positivity) (by nlinarith)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k0])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k1]) (by nlinarith) hv
  by_cases h2 : y ≤ 2 * Real.pi / 24
  · exact hstep_dir 0 2 (by norm_num) (by norm_num) (by linarith) h2 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases h4 : y ≤ 4 * Real.pi / 24
  · exact hstep_dir 2 4 (by norm_num) (by norm_num) (by linarith) h4 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases h5 : y ≤ 5 * Real.pi / 24
  · exact hstep_dir 4 5 (by norm_num) (by norm_num) (by linarith) h5 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases h6 : y ≤ 6 * Real.pi / 24
  · exact hstep_dir 5 6 (by norm_num) (by norm_num) (by linarith) h6 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases h8 : y ≤ 8 * Real.pi / 24
  · exact hstep_dir 6 8 (by norm_num) (by norm_num) (by linarith) h8 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases h10 : y ≤ 10 * Real.pi / 24
  · exact hstep_dir 8 10 (by norm_num) (by norm_num) (by linarith) h10 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases h12 : y ≤ 12 * Real.pi / 24
  · exact hstep_dir 10 12 (by norm_num) (by norm_num) (by linarith) h12 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases hs2 : Real.pi - y ≤ 2 * Real.pi / 24
  · exact hstep_sub 0 2 (by norm_num) (by norm_num) (by linarith) hs2 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases hs4 : Real.pi - y ≤ 4 * Real.pi / 24
  · exact hstep_sub 2 4 (by norm_num) (by norm_num) (by linarith) hs4 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases hs6 : Real.pi - y ≤ 6 * Real.pi / 24
  · exact hstep_sub 4 6 (by norm_num) (by norm_num) (by linarith) hs6 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases hs8 : Real.pi - y ≤ 8 * Real.pi / 24
  · exact hstep_sub 6 8 (by norm_num) (by norm_num) (by linarith) hs8 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  by_cases hs10 : Real.pi - y ≤ 10 * Real.pi / 24
  · exact hstep_sub 8 10 (by norm_num) (by norm_num) (by linarith) hs10 (by
      norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
        polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])
  exact hstep_sub 10 12 (by norm_num) (by norm_num) (by linarith) (by linarith) (by
    norm_num [rightBoxValid, rightBoxLower, polyCosLo, polyCosHi, polySinLo, polySinHi,
      polyExpLo, polyExpHi, polyExpPosLo, polyExpPosHi, Finset.sum_range_succ])

private lemma fourStepLogSum_ge_two_fifths {z : ℂ}
    (hlo : -3 ≤ z.re) (hhi : z.re ≤ Real.log etaConst) :
    (2 / 5 : ℝ) ≤ fourStepLogSum z := by
  let k : ℤ := ⌊z.im / (2 * Real.pi)⌋
  let w₀ : ℂ := z + (-k : ℤ) * (2 * Real.pi * Complex.I)
  have hw₀_eq : fourStepLogSum w₀ = fourStepLogSum z :=
    fourStepLogSum_add_int_mul_two_pi_mul_I z (-k)
  have hw₀_re : w₀.re = z.re := by simp [w₀]
  have hw₀_im : 0 ≤ w₀.im ∧ w₀.im ≤ 2 * Real.pi := by
    have him : w₀.im = z.im - (k : ℝ) * (2 * Real.pi) := by
      dsimp [w₀]
      simp
      ring
    rw [him]
    constructor
    · have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (z.im / (2 * Real.pi))); linarith
    · have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (z.im / (2 * Real.pi)))
      linarith
  let U : Set ℂ := Set.Ioo (-3 : ℝ) (Real.log etaConst) ×ℂ Set.Ioo (0 : ℝ) (2 * Real.pi)
  let Φ : ℂ → ℂ := fun w ↦ Complex.exp (-((w + iterExp 1 w + iterExp 2 w + iterExp 3 w)))
  have hU_bdd : Bornology.IsBounded U :=
    (Metric.isBounded_Ioo (-3 : ℝ) (Real.log etaConst)).reProdIm
      (Metric.isBounded_Ioo (0 : ℝ) (2 * Real.pi))
  have hΦ_diff : Differentiable ℂ Φ := fun w ↦
    (((differentiableAt_id.add (differentiableAt_iterExp 1 w)).add
      (differentiableAt_iterExp 2 w)).add (differentiableAt_iterExp 3 w)).neg.cexp
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hcl_eq :
      closure U = Set.Icc (-3 : ℝ) (Real.log etaConst) ×ℂ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [U]
    rw [closure_reProdIm, closure_Ioo (by linarith [log_etaConst_gt]),
      closure_Ioo (by linarith [Real.two_pi_pos])]
  have hw₀_cl : w₀ ∈ closure U := by
    rw [hcl_eq, Complex.mem_reProdIm]
    exact ⟨⟨by linarith, by linarith⟩, hw₀_im⟩
  have hfr_bound : ∀ w ∈ frontier U, ‖Φ w‖ ≤ Real.exp (-(2 / 5 : ℝ)) := by
    intro w hw
    have hw_cl : w ∈ closure U := hw.1
    have hw_not_U : w ∉ U := by
      rw [frontier, hU_open.interior_eq] at hw
      exact hw.2
    rw [hcl_eq, Complex.mem_reProdIm] at hw_cl
    simp only [U, Complex.mem_reProdIm, Set.mem_Ioo, not_and_or, not_lt] at hw_not_U
    have hfour : (2 / 5 : ℝ) ≤ fourStepLogSum w := by
      rcases hw_not_U with (hre_le | hre_ge) | (him_le | him_ge)
      · have hre_eq : w.re = -3 := le_antisymm hre_le hw_cl.1.1
        rw [show w = (-3 : ℝ) + (w.im : ℂ) * Complex.I from
          Complex.ext (by simpa using hre_eq) (by simp)]
        exact fourStepLogSum_left_edge_ge w.im
      · have hre_eq : w.re = Real.log etaConst := le_antisymm hw_cl.1.2 hre_ge
        rcases le_or_gt w.im Real.pi with hypi | hypi
        · rw [show w = (Real.log etaConst : ℝ) + (w.im : ℂ) * Complex.I from
            Complex.ext (by simpa using hre_eq) (by simp)]
          exact fourStepLogSum_right_edge_ge hw_cl.2.1 hypi
        · let y' : ℝ := 2 * Real.pi - w.im
          have hshift : w + (-1 : ℤ) * (2 * Real.pi * Complex.I) =
              starRingEnd ℂ ((Real.log etaConst : ℝ) + (y' : ℂ) * Complex.I) := by
            apply Complex.ext
            · simp [hre_eq]
            · simp [y']; ring
          have h1 := fourStepLogSum_add_int_mul_two_pi_mul_I w (-1)
          rw [hshift, fourStepLogSum_conj] at h1
          rw [← h1]
          exact fourStepLogSum_right_edge_ge (by dsimp [y']; linarith [hw_cl.2.2])
            (by dsimp [y']; linarith)
      · have him_eq : w.im = 0 := le_antisymm him_le hw_cl.2.1
        rw [show w = (w.re : ℂ) from Complex.ext rfl him_eq]
        exact fourStepLogSum_bottom_ge hw_cl.1.1
      · have him_eq : w.im = 2 * Real.pi := le_antisymm hw_cl.2.2 him_ge
        have hshift : w + (-1 : ℤ) * (2 * Real.pi * Complex.I) = (w.re : ℂ) := by
          apply Complex.ext <;> simp [him_eq]
        have h1 := fourStepLogSum_add_int_mul_two_pi_mul_I w (-1)
        rw [hshift] at h1
        rw [← h1]
        exact fourStepLogSum_bottom_ge hw_cl.1.1
    have hnorm_Φ : ‖Φ w‖ = Real.exp (-fourStepLogSum w) := by
      simp [Φ, Complex.norm_exp, fourStepLogSum_eq, add_assoc]
    rw [hnorm_Φ]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hΦ_diff.diffContOnCl
    hfr_bound hw₀_cl
  have hnorm_w₀ : ‖Φ w₀‖ = Real.exp (-fourStepLogSum w₀) := by
    simp [Φ, Complex.norm_exp, fourStepLogSum_eq, add_assoc]
  rw [hnorm_w₀] at hmax
  linarith [Real.exp_le_exp.mp hmax]

/-- **Lemma `\label{lem:eta^4}`**: for $\eta = 1.1$ and every $z \in \mathbb{C}$ with
$-3 \le \mathrm{Re}(z) \le \ln(\eta)$, we have $|(\exp^{[4]})'(z)| \ge \eta^4$. -/
theorem norm_deriv_iterExp_four_ge {z : ℂ} (hlo : -3 ≤ z.re) (hhi : z.re ≤ Real.log etaConst) :
    etaConst ^ 4 ≤ ‖deriv (iterExp 4) z‖ := by
  rw [norm_deriv_iterExp_four_eq_exp]
  have h1 : 4 * Real.log etaConst ≤ fourStepLogSum z :=
    four_mul_log_etaConst_lt.le.trans (fourStepLogSum_ge_two_fifths hlo hhi)
  have h2 : Real.exp (4 * Real.log etaConst) ≤ Real.exp (fourStepLogSum z) :=
    Real.exp_le_exp.mpr h1
  rw [mul_comm, Real.exp_mul, Real.exp_log etaConst_pos, Real.rpow_ofNat] at h2
  exact h2

/-- Strict-upper-bound form of Lemma `\label{lem:eta^4}` (`final.tex`, lines 385--388). -/
theorem norm_deriv_iterExp_four_ge_of_lt {z : ℂ}
    (hlo : -3 ≤ z.re) (hhi : z.re < Real.log etaConst) :
    etaConst ^ 4 ≤ ‖deriv (iterExp 4) z‖ :=
  norm_deriv_iterExp_four_ge hlo hhi.le


end Papers.arxiv_2608_16445

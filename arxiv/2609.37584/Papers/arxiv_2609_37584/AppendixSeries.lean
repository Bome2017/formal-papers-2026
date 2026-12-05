module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval

import PaperLib.Analysis.Contour.CosecantSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.ZetaValues

/-!
# Auxiliary Series, Alternating Finite-Sum Estimates, and Numerical Bounds

This module formalizes the auxiliary bilateral series evaluations, partial-sum bounds,
triangular-lattice alternating kernel estimates, and explicit numerical inequalities used in the
analysis of discrete localized plastic increments on square and triangular lattices.

## Main declarations

- `ShearBand.Series.aTerm`: the rational term `(l^2 - b^2) / (l^2 + b^2)^2`.
- `ShearBand.Series.hasSum_int_sq_sub_div_sq_add_sq`,
  `ShearBand.Series.tsum_int_sq_sub_div_sq_add_sq`,
  `ShearBand.Series.hasSum_int_odd_sq_sub_div_sq_add_sq`,
  `ShearBand.Series.tsum_int_odd_sq_sub_div_sq_add_sq`: closed-form hyperbolic evaluations of
  the integer and odd-integer bilateral series.
- `ShearBand.Series.sum_Icc_aTerm_nonpos_of_one_le_abs`,
  `ShearBand.Series.sum_Icc_aTerm_two_mul_sub_one_le`: finite partial-sum upper bounds for
  `|b| ≥ 1`.
- `ShearBand.Series.triBandKernel`, `ShearBand.Series.triBandKernel_odd`,
  `ShearBand.Series.triBandKernel_even`, `ShearBand.Series.abs_triBandKernel_succ_lt`,
  `ShearBand.Series.abs_triBandKernel_pair_succ_lt`: triangular-band kernel evaluation and
  strict alternating decay.
- `ShearBand.Series.sum_range_triBandKernel_pos`,
  `ShearBand.Series.sum_range_triBandKernel_add_lt`,
  `ShearBand.Series.sum_range_triBandKernel_nonneg_and_le`: finite alternating-sum bounds.
- `ShearBand.Series.hasSum_pnat_inv_sq`, `ShearBand.Series.tsum_pnat_inv_sq`,
  `ShearBand.Series.hasSum_nat_odd_inv_sq`, `ShearBand.Series.hasSum_int_odd_inv_sq`,
  `ShearBand.Series.hasSum_int_inv_sq`: Basel-type reciprocal-square series identities.
- `ShearBand.Series.triBandKernel_one_lt`,
  `ShearBand.Series.half_sub_pi_sq_div_24_sub_three_triBandKernel_one_pos`,
  `ShearBand.Series.triBandKernel_one_add_tri_const_sq_div_two_lt`,
  `ShearBand.Series.sq_const_sq_div_two_lt`,
  `ShearBand.Series.one_div_16_lt_half_sub_pi_sq_div_24`,
  `ShearBand.Series.pi_sq_div_eight_sinh_sq_lt_one_div_four`,
  `ShearBand.Series.sq_sub_div_sq_add_sq_ge`,
  `ShearBand.Series.two_mul_abs_div_sq_add_sq_le`: explicit numerical and term bounds.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, `\label{sec:auxiliary_series}`):

- `\label{le:sums}`: `hasSum_int_sq_sub_div_sq_add_sq`, `tsum_int_sq_sub_div_sq_add_sq`,
  `hasSum_int_odd_sq_sub_div_sq_add_sq`, `tsum_int_odd_sq_sub_div_sq_add_sq`.
- `\label{lem:sumleq0}`: `aTerm`, `sum_Icc_aTerm_nonpos_of_one_le_abs`,
  `sum_Icc_aTerm_two_mul_sub_one_le`.
- `\label{le:sums2}` (`\eqref{eq:monotone}`): `triBandKernel`, `triBandKernel_odd`,
  `triBandKernel_even`, `abs_triBandKernel_succ_lt`, `abs_triBandKernel_pair_succ_lt`.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2609_37584.ShearBand.Series

/-! ### Bilateral rational series identities -/

private lemma hasDerivAt_inv_sq_add_sq (j : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ 1 / ((j : ℝ) ^ 2 + x ^ 2))
      (-2 * y / ((j : ℝ) ^ 2 + y ^ 2) ^ 2) y := by
  have hden : (j : ℝ) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hpow : HasDerivAt (fun x : ℝ ↦ (j : ℝ) ^ 2 + x ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add ((j : ℝ) ^ 2)
  convert hpow.inv hden using 1
  · ext x; simp [one_div]
  · ring

private lemma norm_deriv_inv_sq_add_sq_le {c : ℝ} (hc : 0 < c) (j : ℤ) {y : ℝ} (hy : c < y) :
    ‖-2 * y / ((j : ℝ) ^ 2 + y ^ 2) ^ 2‖ ≤
      (if j = 0 then 2 / c ^ 3 else 0) + 1 / (2 * c * (j : ℝ) ^ 2) := by
  have hy_pos : 0 < y := hc.trans hy
  have hden_pos : 0 < ((j : ℝ) ^ 2 + y ^ 2) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_mul, abs_neg, abs_two,
    abs_of_pos hy_pos]
  by_cases hj : j = 0
  · subst hj
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      mul_zero, div_zero, add_zero, ↓reduceIte]
    rw [show 2 * y / (y ^ 2) ^ 2 = 2 / y ^ 3 by field_simp [hy_pos.ne']]
    gcongr
  · simp only [hj, ↓reduceIte, zero_add]
    have hj_pos : (0 : ℝ) < (j : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)
    have hsq : 4 * (j : ℝ) ^ 2 * y ^ 2 ≤ ((j : ℝ) ^ 2 + y ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((j : ℝ) ^ 2 - y ^ 2)]
    have hbound1 : 2 * y / ((j : ℝ) ^ 2 + y ^ 2) ^ 2 ≤ 1 / (2 * y * (j : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith
    have hbound2 : 1 / (2 * y * (j : ℝ) ^ 2) ≤ 1 / (2 * c * (j : ℝ) ^ 2) := by
      gcongr
    exact hbound1.trans hbound2

private lemma summable_deriv_bound {c : ℝ} :
    Summable (fun j : ℤ ↦ (if j = 0 then 2 / c ^ 3 else 0) + 1 / (2 * c * (j : ℝ) ^ 2)) := by
  refine (hasSum_ite_eq (0 : ℤ) (2 / c ^ 3)).summable.add ?_
  have hsq : Summable (fun j : ℤ ↦ 1 / (j : ℝ) ^ 2) := by
    simpa [one_div] using Real.summable_one_div_int_pow.mpr one_lt_two
  simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hsq.mul_left (1 / (2 * c))

private lemma hasDerivAt_coth_div {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ Real.pi * (Real.cosh (Real.pi * x) / Real.sinh (Real.pi * x)) / x)
      (-(Real.pi ^ 2 / (a * Real.sinh (Real.pi * a) ^ 2) +
        Real.pi * Real.cosh (Real.pi * a) / (a ^ 2 * Real.sinh (Real.pi * a)))) a := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsh_pos : 0 < Real.sinh (Real.pi * a) := Real.sinh_pos_iff.mpr (mul_pos hpi ha)
  have hsh_ne : Real.sinh (Real.pi * a) ≠ 0 := hsh_pos.ne'
  have hcosh : HasDerivAt (fun x : ℝ ↦ Real.cosh (Real.pi * x))
      (Real.sinh (Real.pi * a) * Real.pi) a := by
    have h := (Real.hasDerivAt_cosh (Real.pi * a)).comp a
      ((hasDerivAt_id a).const_mul Real.pi)
    rw [mul_one] at h
    exact h
  have hsinh : HasDerivAt (fun x : ℝ ↦ Real.sinh (Real.pi * x))
      (Real.cosh (Real.pi * a) * Real.pi) a := by
    have h := (Real.hasDerivAt_sinh (Real.pi * a)).comp a
      ((hasDerivAt_id a).const_mul Real.pi)
    rw [mul_one] at h
    exact h
  have hF := ((hcosh.div hsinh hsh_ne).const_mul Real.pi).div (hasDerivAt_id a) ha.ne'
  refine hF.congr_deriv ?_
  simp only [Pi.div_apply, id_eq]
  have hcs := Real.cosh_sq (Real.pi * a)
  field_simp [ha.ne', hsh_ne]
  rw [hcs]
  ring

private lemma hasSum_int_inv_sq_add_sq_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℤ ↦ 1 / ((j : ℝ) ^ 2 + a ^ 2) ^ 2)
      (Real.pi ^ 2 / (2 * a ^ 2 * Real.sinh (Real.pi * a) ^ 2) +
        Real.pi * Real.cosh (Real.pi * a) / (2 * a ^ 3 * Real.sinh (Real.pi * a))) := by
  set c : ℝ := a / 2
  have hc : 0 < c := half_pos ha
  have hu : Summable (fun j : ℤ ↦
      (if j = 0 then 2 / c ^ 3 else 0) + 1 / (2 * c * (j : ℝ) ^ 2)) := summable_deriv_bound
  have ha_mem : a ∈ Ioi c := half_lt_self ha
  have hdiff := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    (fun j y hy ↦ hasDerivAt_inv_sq_add_sq j (hc.trans hy))
    (fun j y hy ↦ norm_deriv_inv_sq_add_sq_le hc j hy)
    ha_mem (TauCeti.Contour.hasSum_int_inv_sq_add_sq ha).summable ha_mem
  have heq : (fun x : ℝ ↦ Real.pi * (Real.cosh (Real.pi * x) / Real.sinh (Real.pi * x)) / x)
      =ᶠ[𝓝 a] fun x : ℝ ↦ ∑' j : ℤ, 1 / ((j : ℝ) ^ 2 + x ^ 2) := by
    filter_upwards [Ioi_mem_nhds ha_mem] with x hx
    exact (TauCeti.Contour.tsum_int_inv_sq_add_sq (hc.trans hx)).symm
  have huniq : (∑' j : ℤ, -2 * a / ((j : ℝ) ^ 2 + a ^ 2) ^ 2) =
      -(Real.pi ^ 2 / (a * Real.sinh (Real.pi * a) ^ 2) +
        Real.pi * Real.cosh (Real.pi * a) / (a ^ 2 * Real.sinh (Real.pi * a))) :=
    (hdiff.congr_of_eventuallyEq heq).unique (hasDerivAt_coth_div ha)
  have hsum_deriv : Summable (fun j : ℤ ↦ -2 * a / ((j : ℝ) ^ 2 + a ^ 2) ^ 2) :=
    Summable.of_norm_bounded hu (fun j ↦ norm_deriv_inv_sq_add_sq_le hc j ha_mem)
  have hscaled : HasSum (fun j : ℤ ↦ 1 / ((j : ℝ) ^ 2 + a ^ 2) ^ 2)
      (-1 / (2 * a) * ∑' j : ℤ, -2 * a / ((j : ℝ) ^ 2 + a ^ 2) ^ 2) :=
    (hsum_deriv.hasSum.mul_left (-1 / (2 * a))).congr_fun fun j ↦ by
      have hden : (j : ℝ) ^ 2 + a ^ 2 ≠ 0 := by positivity
      field_simp [ha.ne', hden]
  convert hscaled using 1
  rw [huniq]
  have hsh_ne : Real.sinh (Real.pi * a) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ha)).ne'
  field_simp [ha.ne', hsh_ne]

/-- Closed-form `HasSum` evaluation of
$\sum_{j \in \mathbb{Z}} \frac{j^2 - a^2}{(j^2 + a^2)^2}$ for every real $a > 0$. -/
theorem hasSum_int_sq_sub_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℤ ↦ ((j : ℝ) ^ 2 - a ^ 2) / ((j : ℝ) ^ 2 + a ^ 2) ^ 2)
      (-Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2) := by
  have h1 := TauCeti.Contour.hasSum_int_inv_sq_add_sq ha
  have h2 := (hasSum_int_inv_sq_add_sq_sq ha).mul_left (2 * a ^ 2)
  have hsub := h1.sub h2
  have hfun : (fun j : ℤ ↦ 1 / ((j : ℝ) ^ 2 + a ^ 2) -
      2 * a ^ 2 * (1 / ((j : ℝ) ^ 2 + a ^ 2) ^ 2)) =
      fun j : ℤ ↦ ((j : ℝ) ^ 2 - a ^ 2) / ((j : ℝ) ^ 2 + a ^ 2) ^ 2 := by
    ext j
    have hden : (j : ℝ) ^ 2 + a ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [hfun] at hsub
  convert hsub using 1
  have hsh_ne : Real.sinh (Real.pi * a) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ha)).ne'
  field_simp [ha.ne', hsh_ne]
  ring

/-- Closed-form `tsum` evaluation of
$\sum_{j \in \mathbb{Z}} \frac{j^2 - a^2}{(j^2 + a^2)^2}$ for every real $a > 0$. -/
theorem tsum_int_sq_sub_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    (∑' j : ℤ, ((j : ℝ) ^ 2 - a ^ 2) / ((j : ℝ) ^ 2 + a ^ 2) ^ 2) =
      -Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2 :=
  (hasSum_int_sq_sub_div_sq_add_sq ha).tsum_eq

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun j ↦ 2 * j) (fun j ↦ 2 * j + 1)
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr ((k - 1) / 2)
  left_inv x := by
    cases x with
    | inl j => simp
    | inr j =>
      dsimp
      split_ifs with h
      · omega
      · congr 1
        omega
  right_inv k := by
    dsimp
    split_ifs with h <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private def natEvenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun j ↦ 2 * j) (fun j ↦ 2 * j + 1)
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr ((k - 1) / 2)
  left_inv x := by
    cases x with
    | inl j => simp
    | inr j =>
      dsimp
      split_ifs with h
      · omega
      · congr 1
        omega
  right_inv k := by
    dsimp
    split_ifs with h <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

/-- Closed-form `HasSum` evaluation of
$\sum_{j \in \mathbb{Z}} \frac{(2j+1)^2 - a^2}{((2j+1)^2 + a^2)^2}$ for every real $a > 0$. -/
theorem hasSum_int_odd_sq_sub_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℤ ↦ ((2 * (j : ℝ) + 1) ^ 2 - a ^ 2) / ((2 * (j : ℝ) + 1) ^ 2 + a ^ 2) ^ 2)
      (Real.pi ^ 2 / (4 * Real.cosh (Real.pi * a / 2) ^ 2)) := by
  let f : ℤ → ℝ := fun k ↦ ((k : ℝ) ^ 2 - a ^ 2) / ((k : ℝ) ^ 2 + a ^ 2) ^ 2
  have hfull : HasSum (fun x : ℤ ⊕ ℤ ↦ f (intEvenOddEquiv x))
      (-Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2) :=
    intEvenOddEquiv.hasSum_iff.mpr (hasSum_int_sq_sub_div_sq_add_sq ha)
  have heven : HasSum (fun j : ℤ ↦ f (intEvenOddEquiv (Sum.inl j)))
      ((1 / 4 : ℝ) * (-Real.pi ^ 2 / Real.sinh (Real.pi * (a / 2)) ^ 2)) := by
    have hhalf := (hasSum_int_sq_sub_div_sq_add_sq (half_pos ha)).mul_left (1 / 4 : ℝ)
    refine hhalf.congr_fun fun j ↦ ?_
    simp only [f, intEvenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Int.cast_mul, Int.cast_ofNat]
    have hden : (j : ℝ) ^ 2 + (a / 2) ^ 2 ≠ 0 := by positivity
    have hden2 : (2 * (j : ℝ)) ^ 2 + a ^ 2 ≠ 0 := by positivity
    field_simp [hden, hden2]
    ring
  have hodd_sum : Summable (fun j : ℤ ↦ f (intEvenOddEquiv (Sum.inr j))) :=
    hfull.summable.comp_injective Sum.inr_injective
  have heq_sum := hfull.unique (heven.sum hodd_sum.hasSum)
  have hodd_val : (∑' j : ℤ, f (intEvenOddEquiv (Sum.inr j))) =
      Real.pi ^ 2 / (4 * Real.cosh (Real.pi * a / 2) ^ 2) := by
    have hsub : (∑' j : ℤ, f (intEvenOddEquiv (Sum.inr j))) =
        -Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2 -
          (1 / 4 : ℝ) * (-Real.pi ^ 2 / Real.sinh (Real.pi * (a / 2)) ^ 2) := by
      linarith
    rw [hsub]
    set u : ℝ := Real.pi * a / 2
    have hu : 0 < u := by positivity
    have h2u : Real.pi * a = 2 * u := by simp only [u]; ring
    have hu' : Real.pi * (a / 2) = u := by simp only [u]; ring
    rw [h2u, hu', Real.sinh_two_mul]
    have hsh_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
    have hch_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hcs := Real.cosh_sq u
    field_simp [hsh_ne, hch_ne]
    rw [hcs]
    ring
  refine (hodd_val ▸ hodd_sum.hasSum).congr_fun fun j ↦ ?_
  simp only [f, intEvenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_one]

/-- Closed-form `tsum` evaluation of
$\sum_{j \in \mathbb{Z}} \frac{(2j+1)^2 - a^2}{((2j+1)^2 + a^2)^2}$ for every real $a > 0$. -/
theorem tsum_int_odd_sq_sub_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    (∑' j : ℤ, ((2 * (j : ℝ) + 1) ^ 2 - a ^ 2) / ((2 * (j : ℝ) + 1) ^ 2 + a ^ 2) ^ 2) =
      Real.pi ^ 2 / (4 * Real.cosh (Real.pi * a / 2) ^ 2) :=
  (hasSum_int_odd_sq_sub_div_sq_add_sq ha).tsum_eq

/-! ### Basel-type reciprocal-square series identities -/

/-- Closed-form `HasSum` evaluation of $\sum_{n \in \mathbb{N}_+} \frac{1}{n^2} = \frac{\pi^2}{6}$.
-/
theorem hasSum_pnat_inv_sq :
    HasSum (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  rw [hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)]
  have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)).mpr hasSum_zeta_two
  simpa using h

/-- Closed-form `tsum` evaluation of $\sum_{n \in \mathbb{N}_+} \frac{1}{n^2} = \frac{\pi^2}{6}$. -/
theorem tsum_pnat_inv_sq :
    (∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 :=
  hasSum_pnat_inv_sq.tsum_eq

/-- Closed-form `HasSum` evaluation of
$\sum_{j \in \mathbb{N}} \frac{1}{(2j+1)^2} = \frac{\pi^2}{8}$. -/
theorem hasSum_nat_odd_inv_sq :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hfull : HasSum (fun x : ℕ ⊕ ℕ ↦ f (natEvenOddEquiv x)) (Real.pi ^ 2 / 6) :=
    natEvenOddEquiv.hasSum_iff.mpr hasSum_zeta_two
  have heven : HasSum (fun j : ℕ ↦ f (natEvenOddEquiv (Sum.inl j))) (Real.pi ^ 2 / 24) := by
    have hquarter := hasSum_zeta_two.mul_left (1 / 4 : ℝ)
    convert hquarter.congr_fun (fun j ↦ ?_) using 1
    · ring
    · simp only [f, natEvenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have hodd_sum : Summable (fun j : ℕ ↦ f (natEvenOddEquiv (Sum.inr j))) :=
    hfull.summable.comp_injective Sum.inr_injective
  have heq := hfull.unique (heven.sum hodd_sum.hasSum)
  have hodd_val : (∑' j : ℕ, f (natEvenOddEquiv (Sum.inr j))) = Real.pi ^ 2 / 8 := by
    linarith
  refine (hodd_val ▸ hodd_sum.hasSum).congr_fun fun j ↦ ?_
  simp only [f, natEvenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]

/-- Closed-form `HasSum` evaluation of
$\sum_{j \in \mathbb{Z}} \frac{1}{(2j+1)^2} = \frac{\pi^2}{4}$. -/
theorem hasSum_int_odd_inv_sq :
    HasSum (fun j : ℤ ↦ (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 4) := by
  let f : ℤ → ℝ := fun j ↦ (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2
  have hpos : HasSum (fun n : ℕ ↦ f (n : ℤ)) (Real.pi ^ 2 / 8) :=
    hasSum_nat_odd_inv_sq.congr_fun fun n ↦ by simp [f]
  have hneg : HasSum (fun n : ℕ ↦ f (-(n + 1 : ℕ))) (Real.pi ^ 2 / 8) :=
    hasSum_nat_odd_inv_sq.congr_fun fun n ↦ by simp only [f]; push_cast; ring
  have hcomb : HasSum f (Real.pi ^ 2 / 8 + Real.pi ^ 2 / 8) :=
    HasSum.of_nat_of_neg_add_one hpos hneg
  convert hcomb using 1
  ring

/-- Closed-form `HasSum` evaluation of $\sum_{j \in \mathbb{Z}} \frac{1}{j^2} = \frac{\pi^2}{3}$.
-/
theorem hasSum_int_inv_sq :
    HasSum (fun j : ℤ ↦ (1 : ℝ) / (j : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
  let f : ℤ → ℝ := fun j ↦ (1 : ℝ) / (j : ℝ) ^ 2
  have hpos : HasSum (fun n : ℕ ↦ f (n : ℤ)) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two.congr_fun fun n ↦ by simp [f]
  have hneg : HasSum (fun n : ℕ ↦ f (-(n : ℤ))) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two.congr_fun fun n ↦ by simp [f]
  have hcomb := HasSum.of_nat_of_neg hpos hneg
  convert hcomb using 1
  simp only [f, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    sub_zero]
  ring

/-! ### Partial-sum bounds for $|b| \ge 1$ -/

/-- The rational term $a_\ell(b) = \frac{\ell^2 - b^2}{(\ell^2 + b^2)^2}$. -/
@[expose] def aTerm (b : ℝ) (l : ℤ) : ℝ :=
  ((l : ℝ) ^ 2 - b ^ 2) / ((l : ℝ) ^ 2 + b ^ 2) ^ 2

/-- Definitional expansion of `aTerm`. -/
theorem aTerm_def (b : ℝ) (l : ℤ) :
    aTerm b l = ((l : ℝ) ^ 2 - b ^ 2) / ((l : ℝ) ^ 2 + b ^ 2) ^ 2 :=
  rfl

/-- Evenness of `aTerm` in the parameter `b`. -/
@[simp]
theorem aTerm_neg_left (b : ℝ) (l : ℤ) : aTerm (-b) l = aTerm b l := by
  simp [aTerm]

/-- Replacing `b` by `|b|` leaves `aTerm b l` unchanged. -/
@[simp]
theorem aTerm_abs_left (b : ℝ) (l : ℤ) : aTerm |b| l = aTerm b l := by
  simp [aTerm]

/-- Evenness of `aTerm` in the integer index `l`. -/
@[simp]
theorem aTerm_neg_right (b : ℝ) (l : ℤ) : aTerm b (-l) = aTerm b l := by
  simp [aTerm]

/-- Evaluation of `aTerm` at `l = 0`. -/
@[simp]
theorem aTerm_zero_right (b : ℝ) : aTerm b 0 = -(1 / b ^ 2) := by
  by_cases hb : b = 0
  · subst hb
    simp [aTerm]
  · simp only [aTerm, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_sub, zero_add]
    field_simp [hb]

private lemma aTerm_nonpos_of_le {a : ℝ} {l : ℤ} (hl : |(l : ℝ)| ≤ a) : aTerm a l ≤ 0 := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hl
  have hsq : (l : ℝ) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (l : ℝ)]
    nlinarith [abs_nonneg (l : ℝ)]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (sq_nonneg _)

private lemma aTerm_nonneg_of_ge {a : ℝ} (ha : 0 ≤ a) {l : ℤ} (hl : a ≤ |(l : ℝ)|) :
    0 ≤ aTerm a l := by
  have hsq : a ^ 2 ≤ (l : ℝ) ^ 2 := by
    rw [← sq_abs (l : ℝ)]
    nlinarith
  exact div_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)

private lemma sum_Icc_neg_to_pos_even {f : ℤ → ℝ} (heven : ∀ l : ℤ, f (-l) = f l)
    (A B : ℕ) :
    ∑ l ∈ Finset.Icc (-(A : ℤ)) (B : ℤ), f l =
      (∑ n ∈ Finset.range (A + 1), f (n : ℤ)) +
        (∑ n ∈ Finset.range (B + 1), f (n : ℤ)) - f 0 := by
  have hsplit : Finset.Icc (-(A : ℤ)) (B : ℤ) =
      Finset.Icc (-(A : ℤ)) (-1) ∪ Finset.Icc 0 (B : ℤ) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(A : ℤ)) (-1)) (Finset.Icc 0 (B : ℤ)) := by
    rw [Finset.disjoint_left]; intro l hl1 hl2; simp only [Finset.mem_Icc] at hl1 hl2; omega
  have hneg : ∑ l ∈ Finset.Icc (-(A : ℤ)) (-1), f l =
      ∑ n ∈ Finset.range A, f ((n + 1 : ℕ) : ℤ) := by
    refine Finset.sum_bij (fun (l : ℤ) _ ↦ (-(l + 1)).toNat)
      (fun l hl ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun n hn ↦ ⟨-((n + 1 : ℕ) : ℤ),
        by simp only [Finset.mem_Icc]; simp only [Finset.mem_range] at hn; omega, by omega⟩)
      (fun l hl ↦ by
        simp only [Finset.mem_Icc] at hl
        rw [← heven l]
        congr 1
        omega)
  have hpos : ∀ M : ℕ, ∑ l ∈ Finset.Icc (0 : ℤ) (M : ℤ), f l =
      ∑ n ∈ Finset.range (M + 1), f (n : ℤ) := fun M ↦
    Finset.sum_bij (fun (l : ℤ) _ ↦ l.toNat)
      (fun l hl ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun n hn ↦ ⟨(n : ℤ),
        by simp only [Finset.mem_Icc]; simp only [Finset.mem_range] at hn; omega, by simp⟩)
      (fun l hl ↦ by simp only [Finset.mem_Icc] at hl; congr 1; omega)
  rw [hsplit, Finset.sum_union hdisj, hneg, hpos B,
    Finset.sum_range_succ' (fun n : ℕ ↦ f (n : ℤ)) A]
  simp only [Nat.cast_zero]
  ring

private lemma partial_sum_aTerm_le {a : ℝ} (ha : 1 ≤ a) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), aTerm a (n : ℤ) ≤ -(1 / (2 * a ^ 2)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  set N₀ : ℕ := Nat.floor a + 1
  by_cases hN : N + 1 ≤ N₀
  · have hsum_neg : ∑ n ∈ Finset.Ico 1 (N + 1), aTerm a (n : ℤ) ≤ 0 := by
      refine Finset.sum_nonpos fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hn_le : ((n : ℤ) : ℝ) ≤ a := by
        push_cast
        exact (Nat.cast_le.mpr (by omega : n ≤ Nat.floor a)).trans (Nat.floor_le ha_pos.le)
      have hpos : (0 : ℝ) ≤ ((n : ℤ) : ℝ) := by positivity
      exact aTerm_nonpos_of_le (by rw [abs_of_nonneg hpos]; exact hn_le)
    have hsplit : ∑ n ∈ Finset.range (N + 1), aTerm a (n : ℤ) =
        aTerm a 0 + ∑ n ∈ Finset.Ico 1 (N + 1), aTerm a (n : ℤ) := by
      have hU : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hU, Finset.sum_insert (by simp), Nat.cast_zero]
    rw [hsplit, aTerm_zero_right]
    have hsq_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hbase : -(1 / a ^ 2) ≤ -(1 / (2 * a ^ 2)) := by
      have hdiv : (1 / (2 * a ^ 2) : ℝ) ≤ 1 / a ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hsq_pos]
        linarith
      linarith
    linarith
  · have hN₀ : N₀ ≤ N + 1 := by omega
    have hfull : HasSum (fun n : ℕ ↦ aTerm a (n : ℤ))
        (((-Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2) + aTerm a 0) / 2) := by
      have hnat := (hasSum_int_sq_sub_div_sq_add_sq ha_pos).nat_add_neg
      have hnat' : HasSum (fun n : ℕ ↦ 2 * aTerm a (n : ℤ))
          (-Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2 + aTerm a 0) := by
        convert hnat using 1
        · ext n
          simp only [aTerm, Int.cast_neg, Int.cast_natCast, neg_sq]
          ring
        · simp [aTerm]
      exact (hnat'.div_const 2).congr_fun fun n ↦ by ring
    have hmono : ∀ K : ℕ, N + 1 ≤ K →
        ∑ n ∈ Finset.range (N + 1), aTerm a (n : ℤ) ≤
          ∑ n ∈ Finset.range K, aTerm a (n : ℤ) := by
      intro K hK
      have hsub : ∑ n ∈ Finset.range K, aTerm a (n : ℤ) -
          ∑ n ∈ Finset.range (N + 1), aTerm a (n : ℤ) =
          ∑ n ∈ Finset.Ico (N + 1) K, aTerm a (n : ℤ) := by
        rw [← Finset.sum_range_add_sum_Ico _ hK]; ring
      have hnonneg : 0 ≤ ∑ n ∈ Finset.Ico (N + 1) K, aTerm a (n : ℤ) := by
        refine Finset.sum_nonneg fun n hn ↦ ?_
        rw [Finset.mem_Ico] at hn
        have ha_lt : a < ((n : ℤ) : ℝ) := by
          push_cast
          exact (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast (show N₀ ≤ n by omega))
        have hpos : (0 : ℝ) ≤ ((n : ℤ) : ℝ) := by positivity
        refine aTerm_nonneg_of_ge ha_pos.le ?_
        rw [abs_of_nonneg hpos]
        exact ha_lt.le
      linarith
    have hlim_le : ∑ n ∈ Finset.range (N + 1), aTerm a (n : ℤ) ≤
        ((-Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2) + aTerm a 0) / 2 :=
      ge_of_tendsto hfull.tendsto_sum_nat (Filter.eventually_atTop.mpr ⟨N + 1, hmono⟩)
    have hterm_neg : -Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg Real.pi]) (sq_nonneg _)
    have hrhs_le : ((-Real.pi ^ 2 / Real.sinh (Real.pi * a) ^ 2) + aTerm a 0) / 2 ≤
        -(1 / (2 * a ^ 2)) := by
      rw [aTerm_zero_right]
      linarith [show (-(1 / a ^ 2) / 2 : ℝ) = -(1 / (2 * a ^ 2)) by ring]
    exact hlim_le.trans hrhs_le

/-- For $|b| \ge 1$ and any $A, B \in \mathbb{N}$ (in particular $A, B \ge 1$ as in
`\label{lem:sumleq0}`), the finite partial sum
$\sum_{\ell = -A}^{B} \frac{\ell^2 - b^2}{(\ell^2 + b^2)^2}$ is nonpositive. -/
theorem sum_Icc_aTerm_nonpos_of_one_le_abs {b : ℝ} (hb : 1 ≤ |b|) (A B : ℕ) :
    ∑ l ∈ Finset.Icc (-(A : ℤ)) (B : ℤ), aTerm b l ≤ 0 := by
  have heq : ∑ l ∈ Finset.Icc (-(A : ℤ)) (B : ℤ), aTerm b l =
      ∑ l ∈ Finset.Icc (-(A : ℤ)) (B : ℤ), aTerm |b| l :=
    Finset.sum_congr rfl fun l _ ↦ (aTerm_abs_left b l).symm
  rw [heq, sum_Icc_neg_to_pos_even (aTerm_neg_right |b|) A B]
  have hA := partial_sum_aTerm_le hb A
  have hB := partial_sum_aTerm_le hb B
  rw [aTerm_zero_right, sq_abs]
  have hsq : |b| ^ 2 = b ^ 2 := sq_abs b
  rw [hsq] at hA hB
  have hid : -(1 / (2 * b ^ 2)) + -(1 / (2 * b ^ 2)) - -(1 / b ^ 2) = 0 := by ring
  linarith

private lemma partial_sum_aTerm_odd_le {a : ℝ} (ha : 1 ≤ a) (M : ℕ) :
    ∑ n ∈ Finset.range M, aTerm a (2 * (n : ℤ) + 1) ≤
      Real.pi ^ 2 / (8 * Real.cosh (Real.pi * a / 2) ^ 2) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hrhs_pos : 0 ≤ Real.pi ^ 2 / (8 * Real.cosh (Real.pi * a / 2) ^ 2) := by positivity
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp [hrhs_pos]
  set M₀ : ℕ := Nat.floor ((a + 1) / 2)
  have hM₀_ge : 1 ≤ M₀ := Nat.le_floor (by linarith)
  by_cases hM : M ≤ M₀
  · have hsum_nonpos : ∑ n ∈ Finset.range M, aTerm a (2 * (n : ℤ) + 1) ≤ 0 := by
      refine Finset.sum_nonpos fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ (a + 1) / 2 :=
        (Nat.cast_le.mpr (by omega : n + 1 ≤ M₀)).trans (Nat.floor_le (by positivity))
      push_cast at h1
      have hpos : (0 : ℝ) ≤ ((2 * (n : ℤ) + 1 : ℤ) : ℝ) := by positivity
      refine aTerm_nonpos_of_le ?_
      rw [abs_of_nonneg hpos]
      push_cast
      linarith
    exact hsum_nonpos.trans hrhs_pos
  · have hfull : HasSum (fun n : ℕ ↦ aTerm a (2 * (n : ℤ) + 1))
        (Real.pi ^ 2 / (8 * Real.cosh (Real.pi * a / 2) ^ 2)) := by
      have hZ := (hasSum_int_odd_sq_sub_div_sq_add_sq ha_pos).nat_add_neg_add_one
      have hZ' : HasSum (fun n : ℕ ↦ 2 * aTerm a (2 * (n : ℤ) + 1))
          (Real.pi ^ 2 / (4 * Real.cosh (Real.pi * a / 2) ^ 2)) := by
        refine hZ.congr_fun fun n ↦ ?_
        simp only [aTerm]
        push_cast
        ring
      have hdiv := (hZ'.div_const 2).congr_fun fun n ↦ by ring
      convert hdiv using 1
      ring
    have hmono : ∀ K : ℕ, M ≤ K →
        ∑ n ∈ Finset.range M, aTerm a (2 * (n : ℤ) + 1) ≤
          ∑ n ∈ Finset.range K, aTerm a (2 * (n : ℤ) + 1) := by
      intro K hK
      have hsub : ∑ n ∈ Finset.range K, aTerm a (2 * (n : ℤ) + 1) -
          ∑ n ∈ Finset.range M, aTerm a (2 * (n : ℤ) + 1) =
          ∑ n ∈ Finset.Ico M K, aTerm a (2 * (n : ℤ) + 1) := by
        rw [← Finset.sum_range_add_sum_Ico _ hK]; ring
      have hnonneg : 0 ≤ ∑ n ∈ Finset.Ico M K, aTerm a (2 * (n : ℤ) + 1) := by
        refine Finset.sum_nonneg fun n hn ↦ ?_
        rw [Finset.mem_Ico] at hn
        have ha_lt : a < 2 * (n : ℝ) + 1 := by
          have h1 : (a + 1) / 2 < (M₀ + 1 : ℝ) := Nat.lt_floor_add_one _
          have h2 : (M₀ + 1 : ℝ) ≤ (n + 1 : ℝ) := by
            exact_mod_cast (show M₀ + 1 ≤ n + 1 by omega)
          linarith
        have hpos : (0 : ℝ) ≤ ((2 * (n : ℤ) + 1 : ℤ) : ℝ) := by positivity
        refine aTerm_nonneg_of_ge ha_pos.le ?_
        rw [abs_of_nonneg hpos]
        push_cast
        exact ha_lt.le
      linarith
    exact ge_of_tendsto hfull.tendsto_sum_nat (Filter.eventually_atTop.mpr ⟨M, hmono⟩)

/-- Upper bound for $\sum_{\ell = 1}^{B} a_{2\ell - 1}(b)$ when $|b| \ge 1$. -/
theorem sum_Icc_one_aTerm_two_mul_sub_one_le {b : ℝ} (hb : 1 ≤ |b|) (B : ℕ) :
    ∑ l ∈ Finset.Icc (1 : ℤ) (B : ℤ), aTerm b (2 * l - 1) ≤
      Real.pi ^ 2 / (8 * Real.cosh (Real.pi * b / 2) ^ 2) := by
  have heq : ∑ l ∈ Finset.Icc (1 : ℤ) (B : ℤ), aTerm b (2 * l - 1) =
      ∑ n ∈ Finset.range B, aTerm |b| (2 * (n : ℤ) + 1) :=
    Finset.sum_bij (fun (l : ℤ) _ ↦ (l - 1).toNat)
      (fun l hl ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun n hn ↦ ⟨(n + 1 : ℕ),
        by simp only [Finset.mem_Icc]; simp only [Finset.mem_range] at hn; omega, by omega⟩)
      (fun l hl ↦ by
        simp only [Finset.mem_Icc] at hl
        rw [← aTerm_abs_left b (2 * l - 1)]
        congr 1
        omega)
  rw [heq]
  have hcosh : Real.cosh (Real.pi * |b| / 2) = Real.cosh (Real.pi * b / 2) := by
    rw [← Real.cosh_abs (Real.pi * b / 2), abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [← hcosh]
  exact partial_sum_aTerm_odd_le hb B

/-- For $|b| \ge 1$ and $A, B \in \mathbb{N}$, the odd-index partial sum satisfies
$\sum_{\ell = -A}^{B} a_{2\ell - 1}(b) \le \frac{\pi^2}{4 \cosh^2(\pi b / 2)}$. -/
theorem sum_Icc_aTerm_two_mul_sub_one_le {b : ℝ} (hb : 1 ≤ |b|) (A B : ℕ) :
    ∑ l ∈ Finset.Icc (-(A : ℤ)) (B : ℤ), aTerm b (2 * l - 1) ≤
      Real.pi ^ 2 / (4 * Real.cosh (Real.pi * b / 2) ^ 2) := by
  have hsplit : Finset.Icc (-(A : ℤ)) (B : ℤ) =
      Finset.Icc (-(A : ℤ)) 0 ∪ Finset.Icc 1 (B : ℤ) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(A : ℤ)) 0) (Finset.Icc 1 (B : ℤ)) := by
    rw [Finset.disjoint_left]; intro l hl1 hl2; simp only [Finset.mem_Icc] at hl1 hl2; omega
  have hneg : ∑ l ∈ Finset.Icc (-(A : ℤ)) 0, aTerm b (2 * l - 1) =
      ∑ l ∈ Finset.Icc (1 : ℤ) ((A + 1 : ℕ) : ℤ), aTerm b (2 * l - 1) :=
    Finset.sum_bij (fun (l : ℤ) _ ↦ 1 - l)
      (fun l hl ↦ by simp only [Finset.mem_Icc] at hl ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨1 - m, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
      (fun l _ ↦ by rw [← aTerm_neg_right b (2 * (1 - l) - 1)]; congr 1; omega)
  rw [hsplit, Finset.sum_union hdisj, hneg]
  have h1 := sum_Icc_one_aTerm_two_mul_sub_one_le hb (A + 1)
  have h2 := sum_Icc_one_aTerm_two_mul_sub_one_le hb B
  linarith [show Real.pi ^ 2 / (8 * Real.cosh (Real.pi * b / 2) ^ 2) +
      Real.pi ^ 2 / (8 * Real.cosh (Real.pi * b / 2) ^ 2) =
      Real.pi ^ 2 / (4 * Real.cosh (Real.pi * b / 2) ^ 2) by ring]

/-! ### Triangular-band kernel, strict alternating decay, and finite sums -/

/-- The triangular-band interaction kernel
$f(k) = \frac{1}{2} \sum_{j \in \mathbb{Z}} \frac{(k - 2j)^2 - 3k^2}{((k - 2j)^2 + 3k^2)^2}$. -/
@[expose] def triBandKernel (k : ℕ) : ℝ :=
  (1 / 2) * ∑' j : ℤ,
    (((k : ℝ) - 2 * j) ^ 2 - 3 * (k : ℝ) ^ 2) /
      (((k : ℝ) - 2 * j) ^ 2 + 3 * (k : ℝ) ^ 2) ^ 2

/-- Definitional expansion of `triBandKernel`. -/
theorem triBandKernel_def (k : ℕ) :
    triBandKernel k = (1 / 2) * ∑' j : ℤ,
      (((k : ℝ) - 2 * j) ^ 2 - 3 * (k : ℝ) ^ 2) /
        (((k : ℝ) - 2 * j) ^ 2 + 3 * (k : ℝ) ^ 2) ^ 2 :=
  rfl

/-- Exact evaluation of `triBandKernel k` for odd integers $k$. -/
theorem triBandKernel_odd {k : ℕ} (hodd : Odd k) :
    triBandKernel k = Real.pi ^ 2 / (8 * Real.cosh (Real.pi * k * √3 / 2) ^ 2) := by
  obtain ⟨m, rfl⟩ := hodd
  let a : ℝ := ((2 * m + 1 : ℕ) : ℝ) * √3
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = 3 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  let e : ℤ ≃ ℤ := Equiv.subLeft (m : ℤ)
  have hsum : (∑' j : ℤ,
      ((((2 * m + 1 : ℕ) : ℝ) - 2 * j) ^ 2 - 3 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) /
        ((((2 * m + 1 : ℕ) : ℝ) - 2 * j) ^ 2 + 3 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) ^ 2) =
      ∑' i : ℤ, ((2 * (i : ℝ) + 1) ^ 2 - a ^ 2) / ((2 * (i : ℝ) + 1) ^ 2 + a ^ 2) ^ 2 := by
    rw [← e.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp only [e, Equiv.subLeft_apply, Int.cast_sub, Int.cast_natCast]
    rw [ha_sq]
    push_cast
    have hlin : 2 * (m : ℝ) + 1 - 2 * ((m : ℝ) - (j : ℝ)) = 2 * (j : ℝ) + 1 := by ring
    rw [hlin]
  rw [triBandKernel_def, hsum, tsum_int_odd_sq_sub_div_sq_add_sq ha_pos]
  have harg : Real.pi * a / 2 = Real.pi * ((2 * m + 1 : ℕ) : ℝ) * √3 / 2 := by
    simp only [a]; ring
  rw [harg]
  ring

/-- Exact evaluation of `triBandKernel k` for even positive integers $k$. -/
theorem triBandKernel_even {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    triBandKernel k = -Real.pi ^ 2 / (8 * Real.sinh (Real.pi * k * √3 / 2) ^ 2) := by
  obtain ⟨m, rfl⟩ := heven
  have hm_pos : 1 ≤ m := by omega
  let a : ℝ := (m : ℝ) * √3
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = 3 * (m : ℝ) ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  let e : ℤ ≃ ℤ := Equiv.subLeft (m : ℤ)
  have hsum : (∑' j : ℤ,
      ((((m + m : ℕ) : ℝ) - 2 * j) ^ 2 - 3 * ((m + m : ℕ) : ℝ) ^ 2) /
        ((((m + m : ℕ) : ℝ) - 2 * j) ^ 2 + 3 * ((m + m : ℕ) : ℝ) ^ 2) ^ 2) =
      (1 / 4 : ℝ) * ∑' i : ℤ, ((i : ℝ) ^ 2 - a ^ 2) / ((i : ℝ) ^ 2 + a ^ 2) ^ 2 := by
    rw [← tsum_mul_left, ← e.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp only [e, Equiv.subLeft_apply, Int.cast_sub, Int.cast_natCast, Nat.cast_add]
    rw [ha_sq]
    have harg_eq : (m : ℝ) + (m : ℝ) - 2 * ((m : ℝ) - (j : ℝ)) = 2 * (j : ℝ) := by ring
    rw [harg_eq]
    have hden_ne : (j : ℝ) ^ 2 + 3 * (m : ℝ) ^ 2 ≠ 0 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      positivity
    have hden2_ne : (2 * (j : ℝ)) ^ 2 + 3 * ((m : ℝ) + (m : ℝ)) ^ 2 ≠ 0 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      positivity
    field_simp [hden_ne, hden2_ne]
    ring
  rw [triBandKernel_def, hsum, tsum_int_sq_sub_div_sq_add_sq ha_pos]
  have harg : Real.pi * a = Real.pi * ((m + m : ℕ) : ℝ) * √3 / 2 := by
    simp only [a, Nat.cast_add]; ring
  rw [harg]
  ring

/-- Strict positivity of `triBandKernel k` for odd integers $k$. -/
theorem triBandKernel_pos_of_odd {k : ℕ} (hodd : Odd k) :
    0 < triBandKernel k := by
  rw [triBandKernel_odd hodd]
  positivity

/-- Strict negativity of `triBandKernel k` for even positive integers $k$. -/
theorem triBandKernel_neg_of_even {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    triBandKernel k < 0 := by
  rw [triBandKernel_even hk heven]
  have harg_pos : 0 < Real.pi * k * √3 / 2 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have hsh_pos : 0 < Real.sinh (Real.pi * k * √3 / 2) := Real.sinh_pos_iff.mpr harg_pos
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpi_pos) (by positivity)

private lemma two_lt_sinh_pi_sqrt_three_div_two : (2 : ℝ) < Real.sinh (Real.pi * √3 / 2) := by
  have hs3 : (1.7 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have harg : (2.55 : ℝ) < Real.pi * √3 / 2 := by nlinarith
  have hself := Real.self_lt_sinh_iff.mpr (by positivity : 0 < Real.pi * √3 / 2)
  linarith

/-- Strong decay estimate $|f(k + 1)| < \frac{1}{2}|f(k)|$ (in fact factor $< \frac{1}{4}$) for
every integer $k \ge 1$. -/
theorem two_mul_abs_triBandKernel_succ_lt {k : ℕ} (hk : 1 ≤ k) :
    2 * |triBandKernel (k + 1)| < |triBandKernel k| := by
  set α : ℝ := Real.pi * √3 / 2
  set x : ℝ := k * α
  have hx_pos : 0 < x := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have hα_gt : 2 < Real.sinh α := two_lt_sinh_pi_sqrt_three_div_two
  have hch_α : 0 < Real.cosh α := Real.cosh_pos α
  have hsh_x : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
  have hch_x : 0 < Real.cosh x := Real.cosh_pos x
  have harg_k : Real.pi * k * √3 / 2 = x := by simp only [x, α]; ring
  have harg_k1 : Real.pi * ((k + 1 : ℕ) : ℝ) * √3 / 2 = x + α := by
    simp only [x, α, Nat.cast_add, Nat.cast_one]; ring
  have h4_lt_2 : ∀ A B : ℝ, 0 < A → 0 < B → 2 * A < B →
      2 * (Real.pi ^ 2 / (8 * B ^ 2)) < Real.pi ^ 2 / (8 * A ^ 2) := by
    intro A B hA hB hAB
    have hsq : 2 * A ^ 2 < B ^ 2 := by nlinarith
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [show 2 * (Real.pi ^ 2 / (8 * B ^ 2)) = Real.pi ^ 2 / (4 * B ^ 2) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rcases Nat.even_or_odd k with heven | hodd
  · rw [abs_of_neg (triBandKernel_neg_of_even hk heven),
      abs_of_pos (triBandKernel_pos_of_odd heven.add_one),
      triBandKernel_even hk heven, triBandKernel_odd heven.add_one,
      harg_k, harg_k1, neg_div, neg_neg]
    refine h4_lt_2 (Real.sinh x) (Real.cosh (x + α)) hsh_x (Real.cosh_pos _) ?_
    rw [Real.cosh_add]
    nlinarith [mul_pos hch_x hch_α]
  · rw [abs_of_pos (triBandKernel_pos_of_odd hodd),
      abs_of_neg (triBandKernel_neg_of_even (by omega) hodd.add_one),
      triBandKernel_odd hodd, triBandKernel_even (by omega) hodd.add_one,
      harg_k, harg_k1, neg_div, neg_neg]
    refine h4_lt_2 (Real.cosh x) (Real.sinh (x + α)) hch_x
      (Real.sinh_pos_iff.mpr (add_pos hx_pos (by positivity))) ?_
    rw [Real.sinh_add]
    nlinarith [mul_pos hsh_x hch_α]

/-- Strict monotone decay of $|f(k)|$ for all integers $k \ge 1$. -/
theorem abs_triBandKernel_succ_lt {k : ℕ} (hk : 1 ≤ k) :
    |triBandKernel (k + 1)| < |triBandKernel k| := by
  linarith [two_mul_abs_triBandKernel_succ_lt hk, abs_nonneg (triBandKernel (k + 1))]

/-- Strict monotone decay of consecutive pair magnitudes $|f(k) + f(k + 1)|$ for all $k \ge 1$. -/
theorem abs_triBandKernel_pair_succ_lt {k : ℕ} (hk : 1 ≤ k) :
    |triBandKernel (k + 1) + triBandKernel (k + 2)| <
      |triBandKernel k + triBandKernel (k + 1)| := by
  have h1 := two_mul_abs_triBandKernel_succ_lt hk
  have ha1 : |triBandKernel (k + 1)| < |triBandKernel k| := abs_triBandKernel_succ_lt hk
  have ha2 : |triBandKernel (k + 2)| < |triBandKernel (k + 1)| :=
    abs_triBandKernel_succ_lt (by omega)
  have ha2_pos : 0 < |triBandKernel (k + 2)| := by
    rcases Nat.even_or_odd (k + 2) with he | ho
    · exact abs_pos.mpr (triBandKernel_neg_of_even (by omega) he).ne
    · exact abs_pos.mpr (triBandKernel_pos_of_odd ho).ne'
  rcases Nat.even_or_odd k with he | ho
  · have hfk : triBandKernel k = -|triBandKernel k| :=
      (abs_of_neg (triBandKernel_neg_of_even hk he)).symm ▸ (neg_neg _).symm
    have hfk1 : triBandKernel (k + 1) = |triBandKernel (k + 1)| :=
      (abs_of_pos (triBandKernel_pos_of_odd he.add_one)).symm
    have hfk2 : triBandKernel (k + 2) = -|triBandKernel (k + 2)| :=
      (abs_of_neg (triBandKernel_neg_of_even (by omega) he.add_one.add_one)).symm ▸
        (neg_neg _).symm
    rw [abs_of_pos (by linarith : 0 < triBandKernel (k + 1) + triBandKernel (k + 2)),
      abs_of_neg (by linarith : triBandKernel k + triBandKernel (k + 1) < 0)]
    linarith
  · have hfk : triBandKernel k = |triBandKernel k| :=
      (abs_of_pos (triBandKernel_pos_of_odd ho)).symm
    have hfk1 : triBandKernel (k + 1) = -|triBandKernel (k + 1)| :=
      (abs_of_neg (triBandKernel_neg_of_even (by omega) ho.add_one)).symm ▸ (neg_neg _).symm
    have hfk2 : triBandKernel (k + 2) = |triBandKernel (k + 2)| :=
      (abs_of_pos (triBandKernel_pos_of_odd ho.add_one.add_one)).symm
    rw [abs_of_neg (by linarith : triBandKernel (k + 1) + triBandKernel (k + 2) < 0),
      abs_of_pos (by linarith : 0 < triBandKernel k + triBandKernel (k + 1))]
    linarith

private lemma pair_pos_of_odd {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) :
    0 < triBandKernel k + triBandKernel (k + 1) := by
  have h1 := triBandKernel_pos_of_odd hodd
  have h2 := triBandKernel_neg_of_even (by omega) hodd.add_one
  have hdec := abs_triBandKernel_succ_lt hk
  rw [abs_of_pos h1, abs_of_neg h2] at hdec
  linarith

private lemma pair_neg_of_even {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    triBandKernel k + triBandKernel (k + 1) < 0 := by
  have h1 := triBandKernel_neg_of_even hk heven
  have h2 := triBandKernel_pos_of_odd heven.add_one
  have hdec := abs_triBandKernel_succ_lt hk
  rw [abs_of_neg h1, abs_of_pos h2] at hdec
  linarith

private lemma sum_range_triBandKernel_odd_bounds :
    ∀ M : ℕ, ∀ k₀ : ℕ, 1 ≤ k₀ → Odd k₀ →
      (0 ≤ ∑ n ∈ Finset.range M, triBandKernel (n + k₀) ∧
        ∑ n ∈ Finset.range M, triBandKernel (n + k₀) ≤ triBandKernel k₀) ∧
      (1 ≤ M → 0 < ∑ n ∈ Finset.range M, triBandKernel (n + k₀) ∧
        triBandKernel k₀ + triBandKernel (k₀ + 1) ≤
          ∑ n ∈ Finset.range M, triBandKernel (n + k₀)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro k₀ hk₀ hodd
    rcases M with _ | _ | M'
    · refine ⟨⟨by simp, by simp [(triBandKernel_pos_of_odd hodd).le]⟩, fun h ↦ by omega⟩
    · have hk1_neg : triBandKernel (k₀ + 1) < 0 :=
        triBandKernel_neg_of_even (by omega) hodd.add_one
      have hk_pos : 0 < triBandKernel k₀ := triBandKernel_pos_of_odd hodd
      simp only [Finset.sum_range_one, zero_add]
      refine ⟨⟨hk_pos.le, le_rfl⟩, fun _ ↦ ⟨hk_pos, by linarith⟩⟩
    · have hk₀2_odd : Odd (k₀ + 2) := hodd.add_even even_two
      have hsub := ih M' (by omega) (k₀ + 2) (by omega) hk₀2_odd
      have hshift : ∑ n ∈ Finset.range (M' + 2), triBandKernel (n + k₀) =
          triBandKernel k₀ + triBandKernel (k₀ + 1) +
            ∑ n ∈ Finset.range M', triBandKernel (n + (k₀ + 2)) := by
        rw [Nat.add_comm M' 2, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [zero_add]
        have h1 : triBandKernel (1 + k₀) = triBandKernel (k₀ + 1) :=
          congrArg triBandKernel (by omega)
        have h2 : ∑ x ∈ Finset.range M', triBandKernel (2 + x + k₀) =
            ∑ n ∈ Finset.range M', triBandKernel (n + (k₀ + 2)) :=
          Finset.sum_congr rfl fun x _ ↦ congrArg triBandKernel (by omega)
        rw [h1, h2]
      have hpair_pos : 0 < triBandKernel k₀ + triBandKernel (k₀ + 1) :=
        pair_pos_of_odd hk₀ hodd
      have hpair_neg : triBandKernel (k₀ + 1) + triBandKernel (k₀ + 2) < 0 :=
        pair_neg_of_even (by omega) hodd.add_one
      rw [hshift]
      refine ⟨⟨by linarith [hsub.1.1], by linarith [hsub.1.2]⟩,
        fun _ ↦ ⟨by linarith [hsub.1.1], by linarith [hsub.1.1]⟩⟩

private lemma sum_range_triBandKernel_even_neg {M k₀ : ℕ} (hM : 1 ≤ M) (hk₀ : 1 ≤ k₀)
    (heven : Even k₀) :
    ∑ n ∈ Finset.range M, triBandKernel (n + k₀) < 0 := by
  rcases M with _ | M'
  · omega
  · have hshift : ∑ n ∈ Finset.range (M' + 1), triBandKernel (n + k₀) =
        triBandKernel k₀ + ∑ n ∈ Finset.range M', triBandKernel (n + (k₀ + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [zero_add]
      have hcongr : ∑ x ∈ Finset.range M', triBandKernel (x + 1 + k₀) =
          ∑ n ∈ Finset.range M', triBandKernel (n + (k₀ + 1)) :=
        Finset.sum_congr rfl fun x _ ↦ by ring_nf
      rw [hcongr, add_comm]
    have hrem := (sum_range_triBandKernel_odd_bounds M' (k₀ + 1) (by omega) heven.add_one).1.2
    have hpair := pair_neg_of_even hk₀ heven
    linarith

/-- For every $\ell \ge 1$, the alternating sum $\sum_{n = 0}^{\ell - 1} f(n + 1)$ is strictly
positive. -/
theorem sum_range_triBandKernel_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    0 < ∑ n ∈ Finset.range ℓ, triBandKernel (n + 1) :=
  ((sum_range_triBandKernel_odd_bounds ℓ 1 le_rfl odd_one).2 hℓ).1

/-- For every $\ell \ge 1$ and $l_0 \ge 2$, the shifted sum $\sum_{n = 0}^{\ell - 1} f(n + l_0)$ is
strictly less than $\sum_{n = 0}^{\ell - 1} f(n + 1)$. -/
theorem sum_range_triBandKernel_add_lt {ℓ l₀ : ℕ} (hℓ : 1 ≤ ℓ) (hl₀ : 2 ≤ l₀) :
    ∑ n ∈ Finset.range ℓ, triBandKernel (n + l₀) <
      ∑ n ∈ Finset.range ℓ, triBandKernel (n + 1) := by
  have hrhs_pos := sum_range_triBandKernel_pos hℓ
  rcases Nat.even_or_odd l₀ with heven | hodd
  · exact (sum_range_triBandKernel_even_neg hℓ (by omega) heven).trans hrhs_pos
  · obtain ⟨t, rfl⟩ := hodd
    have hl₀3 : 3 ≤ 2 * t + 1 := by omega
    have hlhs_le : ∑ n ∈ Finset.range ℓ, triBandKernel (n + (2 * t + 1)) ≤
        triBandKernel (2 * t + 1) :=
      (sum_range_triBandKernel_odd_bounds ℓ (2 * t + 1) (by omega) ⟨t, rfl⟩).1.2
    have hrhs_ge : triBandKernel 1 + triBandKernel 2 ≤
        ∑ n ∈ Finset.range ℓ, triBandKernel (n + 1) :=
      ((sum_range_triBandKernel_odd_bounds ℓ 1 le_rfl odd_one).2 hℓ).2
    have hodd_mono : ∀ s : ℕ, 1 ≤ s → triBandKernel (2 * s + 1) ≤ triBandKernel 3 := by
      intro s hs
      induction s with
      | zero => omega
      | succ s' ih =>
        rcases eq_or_lt_of_le hs with h1 | hgt
        · obtain rfl : s' = 0 := by omega
          exact le_rfl
        · have hs'_ge : 1 ≤ s' := by omega
          have hih := ih hs'_ge
          have hdec1 := abs_triBandKernel_succ_lt (by omega : 1 ≤ 2 * s' + 1)
          have hdec2 := abs_triBandKernel_succ_lt (by omega : 1 ≤ 2 * s' + 2)
          have hp1 := triBandKernel_pos_of_odd ⟨s', rfl⟩
          have hp2 := triBandKernel_pos_of_odd ⟨s' + 1, rfl⟩
          rw [show 2 * s' + 1 + 1 = 2 * s' + 2 by ring] at hdec1
          rw [show 2 * s' + 2 + 1 = 2 * (s' + 1) + 1 by ring] at hdec2
          rw [abs_of_pos hp1] at hdec1
          rw [abs_of_pos hp2] at hdec2
          linarith
    have h3_le : triBandKernel (2 * t + 1) ≤ triBandKernel 3 := hodd_mono t (by omega)
    have hd1 := two_mul_abs_triBandKernel_succ_lt (k := 1) le_rfl
    have hd2 := two_mul_abs_triBandKernel_succ_lt (k := 2) (by omega)
    have hf1_pos : 0 < triBandKernel 1 := triBandKernel_pos_of_odd odd_one
    have hf2_neg : triBandKernel 2 < 0 := triBandKernel_neg_of_even (by omega) even_two
    have hf3_pos : 0 < triBandKernel 3 := triBandKernel_pos_of_odd (by decide)
    rw [abs_of_pos hf1_pos, abs_of_neg hf2_neg] at hd1
    rw [abs_of_neg hf2_neg, abs_of_pos hf3_pos] at hd2
    linarith

/-- For every $M \in \mathbb{N}$, $0 \le \sum_{n = 0}^{M - 1} f(n + 1) \le f(1)$. -/
theorem sum_range_triBandKernel_nonneg_and_le (M : ℕ) :
    0 ≤ ∑ n ∈ Finset.range M, triBandKernel (n + 1) ∧
      ∑ n ∈ Finset.range M, triBandKernel (n + 1) ≤ triBandKernel 1 :=
  (sum_range_triBandKernel_odd_bounds M 1 le_rfl odd_one).1

/-! ### Explicit numerical bounds -/

/-- Explicit upper bound `triBandKernel 1 < 1 / 40`. -/
theorem triBandKernel_one_lt : triBandKernel 1 < 1 / 40 := by
  rw [triBandKernel_odd odd_one, Nat.cast_one, mul_one]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hs3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have harg : (2.72 : ℝ) < Real.pi * √3 / 2 := by
    have hmul : (3.1415 : ℝ) * 1.732 < Real.pi * √3 := by nlinarith
    linarith
  have hexp072 : (1.9792 : ℝ) ≤ Real.exp 0.72 := by
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.72)]
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp272 : (14.6 : ℝ) < Real.exp 2.72 := by
    rw [show (2.72 : ℝ) = 1 + 1 + 0.72 by norm_num, Real.exp_add, Real.exp_add]
    have hmul : (2.718 : ℝ) * 2.718 * 1.9792 < Real.exp 1 * Real.exp 1 * Real.exp 0.72 := by
      nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (0.72 : ℝ)]
    linarith
  have hexp_arg : (14.6 : ℝ) < Real.exp (Real.pi * √3 / 2) :=
    hexp272.trans (Real.exp_lt_exp.mpr harg)
  have hcosh_gt : (7.3 : ℝ) < Real.cosh (Real.pi * √3 / 2) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * √3 / 2))]
  have hcosh_sq : (53.29 : ℝ) < Real.cosh (Real.pi * √3 / 2) ^ 2 := by nlinarith
  have hpi_sq : Real.pi ^ 2 < 9.9225 := by nlinarith [Real.pi_pos]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Explicit positivity bound `0 < 1 / 2 - Real.pi ^ 2 / 24 - 3 * triBandKernel 1`. -/
theorem half_sub_pi_sq_div_24_sub_three_triBandKernel_one_pos :
    0 < 1 / 2 - Real.pi ^ 2 / 24 - 3 * triBandKernel 1 := by
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 9.9225 := by nlinarith [Real.pi_pos]
  linarith [triBandKernel_one_lt]

/-- Explicit bound `triBandKernel 1 + (3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2 < 1 / 8`. -/
theorem triBandKernel_one_add_tri_const_sq_div_two_lt :
    triBandKernel 1 + (3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2 < 1 / 8 := by
  have hf1 : triBandKernel 1 < 1 / 40 := triBandKernel_one_lt
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 9.9225 := by nlinarith [Real.pi_pos]
  have hpi_4 : Real.pi ^ 4 < 98.46 := by nlinarith [sq_nonneg Real.pi]
  have hsq_eq : (3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2 = 27 * Real.pi ^ 4 / 32768 := by
    have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (3 * √3 * Real.pi ^ 2 / 128) ^ 2 / 2
        = 9 * (√3) ^ 2 * Real.pi ^ 4 / 32768 := by ring
      _ = 27 * Real.pi ^ 4 / 32768 := by rw [hs3]; ring
  rw [hsq_eq]
  linarith

/-- Explicit bound `(√3 * Real.pi ^ 2 / 128) ^ 2 / 2 < 1 / 16`. -/
theorem sq_const_sq_div_two_lt : (√3 * Real.pi ^ 2 / 128) ^ 2 / 2 < 1 / 16 := by
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
  have hpi_4 : Real.pi ^ 4 < 256 := by nlinarith [sq_nonneg Real.pi]
  have hsq_eq : (√3 * Real.pi ^ 2 / 128) ^ 2 / 2 = 3 * Real.pi ^ 4 / 32768 := by
    have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (√3 * Real.pi ^ 2 / 128) ^ 2 / 2
        = (√3) ^ 2 * Real.pi ^ 4 / 32768 := by ring
      _ = 3 * Real.pi ^ 4 / 32768 := by rw [hs3]
  rw [hsq_eq]
  linarith

/-- Explicit bound `1 / 16 < 1 / 2 - Real.pi ^ 2 / 24`. -/
theorem one_div_16_lt_half_sub_pi_sq_div_24 : 1 / 16 < 1 / 2 - Real.pi ^ 2 / 24 := by
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 9.9225 := by nlinarith [Real.pi_pos]
  linarith

/-- Explicit bound `Real.pi ^ 2 / (8 * Real.sinh (Real.pi * n) ^ 2) < 1 / 4` for `n ≠ 0`. -/
theorem pi_sq_div_eight_sinh_sq_lt_one_div_four {n : ℤ} (hn : n ≠ 0) :
    Real.pi ^ 2 / (8 * Real.sinh (Real.pi * n) ^ 2) < 1 / 4 := by
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have harg : 3 < |Real.pi * n| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith
  have hsh : 3 < Real.sinh |Real.pi * n| :=
    harg.trans (Real.self_lt_sinh_iff.mpr (by linarith))
  have hsh_sq : 9 < Real.sinh (Real.pi * n) ^ 2 := by
    have hsq : Real.sinh (Real.pi * n) ^ 2 = Real.sinh |Real.pi * n| ^ 2 := by
      rw [← sq_abs (Real.sinh (Real.pi * n)), Real.abs_sinh]
    rw [hsq]
    nlinarith
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Lower bound `(a^2 - t^2) / (a^2 + t^2)^2 ≥ -1 / (8 * a^2)` for `a ≠ 0` and `t : ℝ`. -/
theorem sq_sub_div_sq_add_sq_ge {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    -(1 / (8 * a ^ 2)) ≤ (a ^ 2 - t ^ 2) / (a ^ 2 + t ^ 2) ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  rw [← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (3 * a ^ 2 - t ^ 2)]

/-- Upper bound `2 * a * |t| / (a^2 + t^2)^2 ≤ 3 * √3 / (8 * a^2)` for `a > 0` and `t : ℝ`. -/
theorem two_mul_abs_div_sq_add_sq_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    2 * a * |t| / (a ^ 2 + t ^ 2) ^ 2 ≤ 3 * √3 / (8 * a ^ 2) := by
  have hden_pos : 0 < (a ^ 2 + t ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  set s : ℝ := |t|
  have hs : 0 ≤ s := abs_nonneg t
  have ht2 : t ^ 2 = s ^ 2 := (sq_abs t).symm
  rw [ht2]
  have hsq_le : (16 * a ^ 3 * s) ^ 2 ≤ (3 * √3 * (a ^ 2 + s ^ 2) ^ 2) ^ 2 := by
    have hsqrt : (3 * √3) ^ 2 = 27 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [mul_pow (3 * √3), hsqrt, ← pow_mul, show (2 * 2 : ℕ) = 4 by norm_num]
    have hfac : 27 * (a ^ 2 + s ^ 2) ^ 4 - (16 * a ^ 3 * s) ^ 2 =
        (3 * s ^ 2 - a ^ 2) ^ 2 * (3 * s ^ 4 + 14 * a ^ 2 * s ^ 2 + 27 * a ^ 4) := by ring
    have hnn : 0 ≤ (3 * s ^ 2 - a ^ 2) ^ 2 * (3 * s ^ 4 + 14 * a ^ 2 * s ^ 2 + 27 * a ^ 4) := by
      positivity
    linarith
  have hlhs_nn : 0 ≤ 16 * a ^ 3 * s := by positivity
  have hrhs_nn : 0 ≤ 3 * √3 * (a ^ 2 + s ^ 2) ^ 2 := by positivity
  have hlin := (sq_le_sq₀ hlhs_nn hrhs_nn).mp hsq_le
  linarith

end Papers.arxiv_2609_37584.ShearBand.Series

end

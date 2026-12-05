module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, "On Necessary and
   Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle",
   arXiv:2601.10669 (v1), https://arxiv.org/abs/2601.10669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Differentiable Iterates and Example 1 Map Bounds

Formalization of Proposition 1 and the derivative, step-size, and invariant-interval estimates for
Example 1 in Section 4 of Vasil Zhelinski, *On Necessary and Sufficient Conditions for Fixed Point
Convergence: A Contractive Iteration Principle* (`arXiv:2601.10669v1`), proven under standard Lean
axioms.

## Main declarations

- `dist_iterate_le_of_prod_derivWithin_le`, `dist_iterate_le_of_prod_deriv_le`: derivative-product
  contraction criterion for iterates on convex real subsets (Proposition 1).
- `exampleOneMap`: the nonlinear test mapping
  $T(x) = 1.5 + x - \frac{3}{1 + e^{-x}} + 0.5 \cos(x/2)$ on $\mathbb{R}$.
- `hasDerivAt_exampleOneMap`, `differentiable_exampleOneMap`, `deriv_exampleOneMap`,
  `deriv_exampleOneMap_nonneg`, `monotone_exampleOneMap`: differentiability and monotonicity of
  `exampleOneMap`.
- `mapsTo_exampleOneMap_Icc`, `abs_deriv_exampleOneMap_le_of_mem_Icc`,
  `abs_deriv_exampleOneMap_le`, `exampleOneMap_sub_self_mem_Icc_of_gt_three`,
  `exampleOneMap_sub_self_mem_Icc_of_lt_neg_one`: invariant-interval, derivative, and step-size
  bounds for `exampleOneMap`.

## Source correspondence

- `arXiv:2601.10669v1`, `Zhelinski.tex`
- Proposition 1: `dist_iterate_le_of_prod_derivWithin_le`,
  `dist_iterate_le_of_prod_deriv_le`
- Example 1 (`\label{e1e1}`–`\label{e1e4}`): `exampleOneMap`, `mapsTo_exampleOneMap_Icc`,
  `abs_deriv_exampleOneMap_le_of_mem_Icc`, `abs_deriv_exampleOneMap_le`,
  `exampleOneMap_sub_self_mem_Icc_of_gt_three`, `exampleOneMap_sub_self_mem_Icc_of_lt_neg_one`
-/

@[expose] public section

namespace Papers.arxiv_2601_10669

open Function Set

section DifferentiableIterates

/-- Chain rule for `HasDerivWithinAt` along iterates of a self-map `f : ℝ → ℝ` on `A`. -/
theorem hasDerivWithinAt_iterate_of_mapsTo {A : Set ℝ} {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f A A) (hf : DifferentiableOn ℝ f A) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ A →
      HasDerivWithinAt (f^[n]) (∏ i ∈ Finset.range n, derivWithin f A (f^[i] x)) A x
  | 0, x, _ => by
    simpa only [iterate_zero, Finset.range_zero, Finset.prod_empty] using hasDerivWithinAt_id x A
  | n + 1, x, hx => by
    have hfn : f^[n] x ∈ A := hf_maps.iterate n hx
    have houter : HasDerivWithinAt f (derivWithin f A (f^[n] x)) A (f^[n] x) :=
      (hf (f^[n] x) hfn).hasDerivWithinAt
    have hinner : HasDerivWithinAt (f^[n])
        (∏ i ∈ Finset.range n, derivWithin f A (f^[i] x)) A x :=
      hasDerivWithinAt_iterate_of_mapsTo hf_maps hf n hx
    have hcomp := houter.comp x hinner (hf_maps.iterate n)
    rw [← iterate_succ'] at hcomp
    simpa only [Finset.prod_range_succ, mul_comm] using hcomp

/-- **Proposition 1 (`derivWithin` version)**: If `A ⊆ ℝ` is convex, `f` maps `A` into `A` and
is differentiable on `A`, and `|∏_{i < n} derivWithin f A (f^[i] x)| ≤ k` on `A`, then `f^[n]`
is `k`-Lipschitz on `A`. -/
theorem dist_iterate_le_of_prod_derivWithin_le {A : Set ℝ} (hA : Convex ℝ A) {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f A A) (hf : DifferentiableOn ℝ f A)
    (n : ℕ) {k : ℝ} (hprod : ∀ x ∈ A, |∏ i ∈ Finset.range n, derivWithin f A (f^[i] x)| ≤ k)
    {u v : ℝ} (hu : u ∈ A) (hv : v ∈ A) :
    dist (f^[n] u) (f^[n] v) ≤ k * dist u v := by
  have hbound : ∀ x ∈ A, ‖∏ i ∈ Finset.range n, derivWithin f A (f^[i] x)‖ ≤ k := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact hprod x hx
  have hmv := hA.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ hasDerivWithinAt_iterate_of_mapsTo hf_maps hf n hx) hbound hv hu
  simpa only [Real.dist_eq, Real.norm_eq_abs] using hmv

/-- Chain rule for `HasDerivAt` along iterates of a self-map `f : ℝ → ℝ` on `A`. -/
theorem hasDerivAt_iterate_of_mapsTo {A : Set ℝ} {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f A A) (hf : ∀ x ∈ A, DifferentiableAt ℝ f x) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ A →
      HasDerivAt (f^[n]) (∏ i ∈ Finset.range n, deriv f (f^[i] x)) x
  | 0, x, _ => by
    simpa only [iterate_zero, Finset.range_zero, Finset.prod_empty] using hasDerivAt_id x
  | n + 1, x, hx => by
    have hfn : f^[n] x ∈ A := hf_maps.iterate n hx
    have houter : HasDerivAt f (deriv f (f^[n] x)) (f^[n] x) :=
      (hf (f^[n] x) hfn).hasDerivAt
    have hinner : HasDerivAt (f^[n]) (∏ i ∈ Finset.range n, deriv f (f^[i] x)) x :=
      hasDerivAt_iterate_of_mapsTo hf_maps hf n hx
    have hcomp := houter.comp x hinner
    rw [← iterate_succ'] at hcomp
    simpa only [Finset.prod_range_succ, mul_comm] using hcomp

/-- Derivative formula for `f^[n]` at `x ∈ A` when `Set.MapsTo f A A` and `f` is differentiable
at every point of `A`. -/
theorem deriv_iterate_eq_prod {A : Set ℝ} {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f A A) (hf : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (n : ℕ) {x : ℝ} (hx : x ∈ A) :
    deriv (f^[n]) x = ∏ i ∈ Finset.range n, deriv f (f^[i] x) :=
  (hasDerivAt_iterate_of_mapsTo hf_maps hf n hx).deriv

/-- **Proposition 1**: Let `A ⊆ ℝ` be convex and `f : ℝ → ℝ` satisfy `Set.MapsTo f A A` and
`DifferentiableAt ℝ f x` for all `x ∈ A`. If `|∏_{i < n} f'(f^[i] x)| ≤ k` for all `x ∈ A`,
then `dist (f^[n] u) (f^[n] v) ≤ k * dist u v` for all `u, v ∈ A`. -/
theorem dist_iterate_le_of_prod_deriv_le {A : Set ℝ} (hA : Convex ℝ A) {f : ℝ → ℝ}
    (hf_maps : Set.MapsTo f A A) (hf : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (n : ℕ) {k : ℝ} (hprod : ∀ x ∈ A, |∏ i ∈ Finset.range n, deriv f (f^[i] x)| ≤ k)
    {u v : ℝ} (hu : u ∈ A) (hv : v ∈ A) :
    dist (f^[n] u) (f^[n] v) ≤ k * dist u v := by
  have hbound : ∀ x ∈ A, ‖∏ i ∈ Finset.range n, deriv f (f^[i] x)‖ ≤ k := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact hprod x hx
  have hmv := hA.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hasDerivAt_iterate_of_mapsTo hf_maps hf n hx).hasDerivWithinAt) hbound hv hu
  simpa only [Real.dist_eq, Real.norm_eq_abs] using hmv

end DifferentiableIterates

section ExampleOne

/-- The self-mapping $T : \mathbb{R} \to \mathbb{R}$ of Example 1, defined by
$T(x) = 1.5 + x - \frac{3}{1 + e^{-x}} + 0.5 \cos(x/2)$. -/
noncomputable def exampleOneMap (x : ℝ) : ℝ :=
  1.5 + x - 3 / (1 + Real.exp (-x)) + 0.5 * Real.cos (x / 2)

/-- Unfolding equation for `exampleOneMap`. -/
lemma exampleOneMap_apply (x : ℝ) :
    exampleOneMap x = 1.5 + x - 3 / (1 + Real.exp (-x)) + 0.5 * Real.cos (x / 2) :=
  rfl

/-- Pointwise derivative `HasDerivAt` for `exampleOneMap`. -/
theorem hasDerivAt_exampleOneMap (x : ℝ) :
    HasDerivAt exampleOneMap
      (1 - 3 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 - 0.25 * Real.sin (x / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1.5 + t) 1 x :=
    ((hasDerivAt_id x).const_add (1.5 : ℝ)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    exact ((hneg.exp).const_add (1 : ℝ)).congr_deriv (by ring)
  have hpos : 1 + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
  have hquot : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) / (1 + Real.exp (-t)))
      (3 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
    refine ((hasDerivAt_const x (3 : ℝ)).div hexp hpos).congr_deriv ?_
    ring
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x :=
    (hasDerivAt_id x).div_const (2 : ℝ)
  have hcos : HasDerivAt (fun t : ℝ ↦ 0.5 * Real.cos (t / 2)) (-0.25 * Real.sin (x / 2)) x := by
    have hcomp := (Real.hasDerivAt_cos (x / 2)).comp x hhalf
    exact (hcomp.const_mul (0.5 : ℝ)).congr_deriv (by ring)
  exact ((h1.sub hquot).add hcos).congr_deriv (by ring)

/-- `exampleOneMap` is differentiable everywhere on `ℝ`. -/
theorem differentiable_exampleOneMap : Differentiable ℝ exampleOneMap :=
  fun x ↦ (hasDerivAt_exampleOneMap x).differentiableAt

/-- Explicit formula for the derivative of `exampleOneMap`. -/
theorem deriv_exampleOneMap (x : ℝ) :
    deriv exampleOneMap x =
      1 - 3 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 - 0.25 * Real.sin (x / 2) :=
  (hasDerivAt_exampleOneMap x).deriv

section NumericHelpers

private lemma exp_nat_eq_pow (n : ℕ) : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
  rw [← Real.exp_nat_mul, mul_one]

private lemma exp_one_gt_2718 : (2.718 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

private lemma exp_one_lt_27183 : Real.exp 1 < 2.7183 :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma exp_three_gt : (20 : ℝ) < Real.exp 3 := by
  have h1 : (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
  have h2 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr; exact exp_one_gt_2718
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← exp_nat_eq_pow]; norm_num
  linarith

private lemma exp_three_lt : Real.exp 3 < 20.09 := by
  have h1 : (Real.exp 1) ^ 3 < (2.7183 : ℝ) ^ 3 := by gcongr; exact exp_one_lt_27183
  have h2 : (2.7183 : ℝ) ^ 3 < 20.09 := by norm_num
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← exp_nat_eq_pow]; norm_num
  linarith

private lemma exp_six_gt : (400 : ℝ) < Real.exp 6 := by
  have h : Real.exp 6 = Real.exp 3 * Real.exp 3 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [exp_three_gt]

private lemma exp_one_half_gt : (4.47 : ℝ) < Real.exp 1.5 := by
  have hsq : (Real.exp 1.5) ^ 2 = Real.exp 3 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [exp_three_gt, Real.exp_pos 1.5]

private lemma exp_one_half_lt : Real.exp 1.5 < 4.5 := by
  have hsq : (Real.exp 1.5) ^ 2 = Real.exp 3 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [exp_three_lt, Real.exp_pos 1.5]

private lemma exp_two_two_gt : (9 : ℝ) < Real.exp 2.2 := by
  have hpow : (Real.exp 2.2) ^ 5 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul, ← exp_nat_eq_pow]; norm_num
  have h1 : (9 : ℝ) ^ 5 < (2.718 : ℝ) ^ 11 := by norm_num
  have h2 : (2.718 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := by gcongr; exact exp_one_gt_2718
  have hgt : (9 : ℝ) ^ 5 < (Real.exp 2.2) ^ 5 := by linarith
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos 2.2).le (by norm_num)).mp hgt

private lemma exp_two_four_gt : (11 : ℝ) < Real.exp 2.4 := by
  have hpow : (Real.exp 2.4) ^ 5 = (Real.exp 1) ^ 12 := by
    rw [← Real.exp_nat_mul, ← exp_nat_eq_pow]; norm_num
  have h1 : (11 : ℝ) ^ 5 < (2.718 : ℝ) ^ 12 := by norm_num
  have h2 : (2.718 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := by gcongr; exact exp_one_gt_2718
  have hgt : (11 : ℝ) ^ 5 < (Real.exp 2.4) ^ 5 := by linarith
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos 2.4).le (by norm_num)).mp hgt

private lemma exp_two_four_lt : Real.exp 2.4 < 11.1 := by
  have hpow : (Real.exp 2.4) ^ 5 = (Real.exp 1) ^ 12 := by
    rw [← Real.exp_nat_mul, ← exp_nat_eq_pow]; norm_num
  have h1 : (Real.exp 1) ^ 12 < (2.7183 : ℝ) ^ 12 := by gcongr; exact exp_one_lt_27183
  have h2 : (2.7183 : ℝ) ^ 12 < (11.1 : ℝ) ^ 5 := by norm_num
  have hlt : (Real.exp 2.4) ^ 5 < (11.1 : ℝ) ^ 5 := by linarith
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos 2.4).le (by norm_num) (by norm_num)).mp hlt

private lemma exp_two_seven_five_lt : Real.exp 2.75 < 15.65 := by
  have hpow : (Real.exp 2.75) ^ 4 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul, ← exp_nat_eq_pow]; norm_num
  have h1 : (Real.exp 1) ^ 11 < (2.7183 : ℝ) ^ 11 := by gcongr; exact exp_one_lt_27183
  have h2 : (2.7183 : ℝ) ^ 11 < (15.65 : ℝ) ^ 4 := by norm_num
  have hlt : (Real.exp 2.75) ^ 4 < (15.65 : ℝ) ^ 4 := by linarith
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos 2.75).le (by norm_num) (by norm_num)).mp hlt

private lemma exp_four_half_gt : (80 : ℝ) < Real.exp 4.5 := by
  have hpow : Real.exp 4.5 = (Real.exp 1.5) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : (80 : ℝ) < (4.47 : ℝ) ^ 3 := by norm_num
  have h2 : (4.47 : ℝ) ^ 3 < (Real.exp 1.5) ^ 3 := by gcongr; exact exp_one_half_gt
  linarith

private lemma exp_five_two_gt : (180 : ℝ) < Real.exp 5.2 := by
  have hpow : (Real.exp 5.2) ^ 5 = (Real.exp 1) ^ 26 := by
    rw [← Real.exp_nat_mul, ← exp_nat_eq_pow]; norm_num
  have h1 : (180 : ℝ) ^ 5 < (2.71828 : ℝ) ^ 26 := by norm_num
  have h2 : (2.71828 : ℝ) ^ 26 < (Real.exp 1) ^ 26 := by
    gcongr
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hgt : (180 : ℝ) ^ 5 < (Real.exp 5.2) ^ 5 := by linarith
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos 5.2).le (by norm_num)).mp hgt

private lemma exp_five_seven_five_gt : (300 : ℝ) < Real.exp 5.75 := by
  have hpow : (Real.exp 1.15) ^ 20 = (Real.exp 1) ^ 23 := by
    rw [← Real.exp_nat_mul, ← exp_nat_eq_pow]; norm_num
  have h1 : (3.15 : ℝ) ^ 20 < (2.71828 : ℝ) ^ 23 := by norm_num
  have h2 : (2.71828 : ℝ) ^ 23 < (Real.exp 1) ^ 23 := by
    gcongr
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have hgt1 : (3.15 : ℝ) ^ 20 < (Real.exp 1.15) ^ 20 := by linarith
  have hbase : (3.15 : ℝ) < Real.exp 1.15 :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos 1.15).le (by norm_num)).mp hgt1
  have hpow5 : Real.exp 5.75 = (Real.exp 1.15) ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (300 : ℝ) < (3.15 : ℝ) ^ 5 := by norm_num
  have h4 : (3.15 : ℝ) ^ 5 < (Real.exp 1.15) ^ 5 := by gcongr
  linarith

private lemma exp_pi_gt : (22 : ℝ) < Real.exp Real.pi := by
  have hpi : (25 / 8 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d2
  have hpow : (Real.exp (25 / 8)) ^ 8 = (Real.exp 1) ^ 25 := by
    rw [← Real.exp_nat_mul, ← exp_nat_eq_pow]; norm_num
  have h1 : (22 : ℝ) ^ 8 < (2.718 : ℝ) ^ 25 := by norm_num
  have h2 : (2.718 : ℝ) ^ 25 < (Real.exp 1) ^ 25 := by gcongr; exact exp_one_gt_2718
  have hgt : (22 : ℝ) ^ 8 < (Real.exp (25 / 8)) ^ 8 := by linarith
  have hbase : (22 : ℝ) < Real.exp (25 / 8) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp hgt
  exact hbase.trans (Real.exp_lt_exp.mpr hpi)

private lemma cos_eq_one_sub_two_sin_sq_half (y : ℝ) :
    Real.cos y = 1 - 2 * (Real.sin (y / 2)) ^ 2 := by
  have h2 : Real.cos y = 2 * (Real.cos (y / 2)) ^ 2 - 1 := by
    have h := Real.cos_two_mul (y / 2)
    have hy : 2 * (y / 2) = y := by ring
    rwa [hy] at h
  have hpyth : (Real.cos (y / 2)) ^ 2 + (Real.sin (y / 2)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (y / 2)
  linarith

private lemma one_sub_sq_div_two_le_cos (y : ℝ) : 1 - y ^ 2 / 2 ≤ Real.cos y := by
  have hcos := cos_eq_one_sub_two_sin_sq_half y
  have hsin_abs : |Real.sin (y / 2)| ≤ |y / 2| := Real.abs_sin_le_abs
  have hsq : (Real.sin (y / 2)) ^ 2 ≤ (y / 2) ^ 2 := sq_le_sq.mpr hsin_abs
  linarith [show (y / 2) ^ 2 = y ^ 2 / 4 by ring]

private lemma sigmoid_deriv_eq_inv_sum (x : ℝ) :
    Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 = 1 / (Real.exp x + 2 + Real.exp (-x)) := by
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden1 : 1 + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
  have hden2 : Real.exp x + 2 + Real.exp (-x) ≠ 0 := by
    linarith [Real.exp_pos x, Real.exp_pos (-x)]
  field_simp [hden1, hden2]
  linear_combination hmul

end NumericHelpers

/-- The derivative of `exampleOneMap` is everywhere nonnegative on `ℝ`. -/
theorem deriv_exampleOneMap_nonneg (x : ℝ) : 0 ≤ deriv exampleOneMap x := by
  rw [deriv_exampleOneMap]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 0 < (1 + Real.exp (-x)) ^ 2 := sq_pos_of_pos (by linarith)
  have hsq : 4 * Real.exp (-x) ≤ (1 + Real.exp (-x)) ^ 2 := by
    nlinarith [sq_nonneg (1 - Real.exp (-x))]
  have hsig : 3 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  have hsin : Real.sin (x / 2) ≤ 1 := Real.sin_le_one (x / 2)
  linarith

/-- `exampleOneMap` is monotone increasing on `ℝ`. -/
theorem monotone_exampleOneMap : Monotone exampleOneMap :=
  monotone_of_deriv_nonneg differentiable_exampleOneMap deriv_exampleOneMap_nonneg

/-- Global derivative bound (`\label{e1e2}`, second part): $|T'(x)| \le 1.25$ for all
$x \in \mathbb{R}$. -/
theorem abs_deriv_exampleOneMap_le (x : ℝ) : |deriv exampleOneMap x| ≤ 1.25 := by
  rw [abs_of_nonneg (deriv_exampleOneMap_nonneg x), deriv_exampleOneMap]
  have hexp : 0 ≤ Real.exp (-x) := (Real.exp_pos (-x)).le
  have hden : 0 < (1 + Real.exp (-x)) ^ 2 := sq_pos_of_pos (by linarith)
  have hsig : 0 ≤ 3 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := div_nonneg (by linarith) hden.le
  have hsin : -1 ≤ Real.sin (x / 2) := Real.neg_one_le_sin (x / 2)
  linarith

/-- Interval derivative bound (`\label{e1e2}`, first part): $|T'(x)| \le 0.62$ for all
$x \in [-1, 3]$. -/
theorem abs_deriv_exampleOneMap_le_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 3) :
    |deriv exampleOneMap x| ≤ 0.62 := by
  rw [abs_of_nonneg (deriv_exampleOneMap_nonneg x), deriv_exampleOneMap, mul_div_assoc,
    sigmoid_deriv_eq_inv_sum]
  have hpos_sum : ∀ y : ℝ, 0 < Real.exp y + 2 + Real.exp (-y) := fun y ↦ by
    linarith [Real.exp_pos y, Real.exp_pos (-y)]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hexp_x : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0
    have hexp_nx : Real.exp (-x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hx.1])
    have hsum : Real.exp x + 2 + Real.exp (-x) ≤ 5.8 := by
      linarith [exp_one_lt_27183]
    have hsig : 3 * (1 / 5.8) ≤ 3 * (1 / (Real.exp x + 2 + Real.exp (-x))) := by
      gcongr
    have hsin_ge : -(1 / 2 : ℝ) ≤ Real.sin (x / 2) := by
      have habs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
      have hx2 : |x / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith⟩
      exact (abs_le.mp (habs.trans hx2)).1
    linarith
  · have hsin_nonneg : 0 ≤ Real.sin (x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2, Real.pi_gt_three])
    rcases le_or_gt x 1.5 with hx15 | hx15
    · have hexp_x : Real.exp x ≤ Real.exp 1.5 := Real.exp_le_exp.mpr hx15
      have hexp_nx : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsum : Real.exp x + 2 + Real.exp (-x) ≤ 7.5 := by linarith [exp_one_half_lt]
      have hsig : 3 * (1 / 7.5) ≤ 3 * (1 / (Real.exp x + 2 + Real.exp (-x))) := by
        gcongr
      linarith
    · have hexp_nx : Real.exp (-x) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by norm_num)]
        have : Real.exp 1.5 ≤ Real.exp x := Real.exp_le_exp.mpr hx15.le
        linarith [exp_one_half_gt]
      rcases le_or_gt x 2.4 with hx24 | hx24
      · have hexp_x : Real.exp x ≤ Real.exp 2.4 := Real.exp_le_exp.mpr hx24
        have hsum : Real.exp x + 2 + Real.exp (-x) ≤ 13.5 := by linarith [exp_two_four_lt]
        have hsig : 3 * (1 / 13.5) ≤ 3 * (1 / (Real.exp x + 2 + Real.exp (-x))) := by
          gcongr
        have hsin_ge : (2 / 3 : ℝ) ≤ Real.sin (x / 2) := by
          have h1 : Real.sin 0.75 ≤ Real.sin (x / 2) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_gt_three]) (by linarith [hx.2, Real.pi_gt_d2]) (by linarith)
          have h2 : (0.75 : ℝ) - (0.75 : ℝ) ^ 3 / 6 < Real.sin 0.75 :=
            Real.sin_gt_sub_cube (by norm_num)
          linarith
        linarith
      · have hexp_nx2 : Real.exp (-x) ≤ 1 / 11 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by norm_num)]
          have h11 : ((1 / 11 : ℝ))⁻¹ = 11 := by norm_num
          rw [h11]
          have : Real.exp 2.4 ≤ Real.exp x := Real.exp_le_exp.mpr hx24.le
          linarith [exp_two_four_gt]
        rcases le_or_gt x 2.75 with hx275 | hx275
        · have hexp_x : Real.exp x ≤ Real.exp 2.75 := Real.exp_le_exp.mpr hx275
          have hsum : Real.exp x + 2 + Real.exp (-x) ≤ 17.75 := by
            linarith [exp_two_seven_five_lt]
          have hsig : 3 * (1 / 17.75) ≤ 3 * (1 / (Real.exp x + 2 + Real.exp (-x))) := by
            gcongr
          have hsin_ge : (119 / 128 : ℝ) ≤ Real.sin (x / 2) := by
            have h1 : Real.sin 1.2 ≤ Real.sin (x / 2) :=
              Real.sin_le_sin_of_le_of_le_pi_div_two
                (by linarith [Real.pi_gt_three]) (by linarith [hx.2, Real.pi_gt_d2]) (by linarith)
            rw [← Real.cos_pi_div_two_sub] at h1
            have h2 := one_sub_sq_div_two_le_cos (Real.pi / 2 - 1.2)
            have hdiff1 : 0 ≤ Real.pi / 2 - 1.2 := by linarith [Real.pi_gt_d2]
            have hdiff2 : Real.pi / 2 - 1.2 ≤ 3 / 8 := by linarith [Real.pi_lt_d4]
            have hsq : (Real.pi / 2 - 1.2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by nlinarith
            linarith
          linarith
        · have hexp_x : Real.exp x ≤ Real.exp 3 := Real.exp_le_exp.mpr hx.2
          have hsum : Real.exp x + 2 + Real.exp (-x) ≤ 22.2 := by linarith [exp_three_lt]
          have hsig : 3 * (1 / 22.2) ≤ 3 * (1 / (Real.exp x + 2 + Real.exp (-x))) := by
            gcongr
          have hsin_ge : (49 / 50 : ℝ) ≤ Real.sin (x / 2) := by
            have h1 : Real.sin 1.375 ≤ Real.sin (x / 2) :=
              Real.sin_le_sin_of_le_of_le_pi_div_two
                (by linarith [Real.pi_gt_three]) (by linarith [hx.2, Real.pi_gt_d2]) (by linarith)
            rw [← Real.cos_pi_div_two_sub] at h1
            have h2 := one_sub_sq_div_two_le_cos (Real.pi / 2 - 1.375)
            have hdiff1 : 0 ≤ Real.pi / 2 - 1.375 := by linarith [Real.pi_gt_d2]
            have hdiff2 : Real.pi / 2 - 1.375 ≤ 1 / 5 := by linarith [Real.pi_lt_d4]
            have hsq : (Real.pi / 2 - 1.375) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by nlinarith
            linarith
          linarith

/-- Step bound for $x > 3$: $-2.0 \le T(x) - x \le -0.99$ for all $x > 3$. -/
theorem exampleOneMap_sub_self_mem_Icc_of_gt_three {x : ℝ} (hx : 3 < x) :
    exampleOneMap x - x ∈ Set.Icc (-2 : ℝ) (-0.99) := by
  have hsub : exampleOneMap x - x = 1.5 - 3 / (1 + Real.exp (-x)) + 0.5 * Real.cos (x / 2) := by
    rw [exampleOneMap_apply]; ring
  rw [hsub]
  refine ⟨?_, ?_⟩
  · have hden : 1 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    have hfrac : 3 / (1 + Real.exp (-x)) < 3 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hcos : -1 ≤ Real.cos (x / 2) := Real.neg_one_le_cos (x / 2)
    linarith
  · rcases le_or_gt x 6 with hx6 | hx6
    · have hexp_nx : Real.exp (-x) < 1 / 20 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos x) (by norm_num)]
        have h20 : ((1 / 20 : ℝ))⁻¹ = 20 := by norm_num
        rw [h20]
        exact exp_three_gt.trans (Real.exp_lt_exp.mpr hx)
      have hfrac : 60 / 21 < 3 / (1 + Real.exp (-x)) := by
        rw [lt_div_iff₀ (by linarith [Real.exp_pos (-x)])]; linarith
      have hcos : Real.cos (x / 2) ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
          (by linarith [Real.pi_lt_four])
      linarith
    · have hexp_nx : Real.exp (-x) < 1 / 400 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos x) (by norm_num)]
        have h400 : ((1 / 400 : ℝ))⁻¹ = 400 := by norm_num
        rw [h400]
        exact exp_six_gt.trans (Real.exp_lt_exp.mpr hx6)
      have hfrac : 1200 / 401 < 3 / (1 + Real.exp (-x)) := by
        rw [lt_div_iff₀ (by linarith [Real.exp_pos (-x)])]; linarith
      have hcos : Real.cos (x / 2) ≤ 1 := Real.cos_le_one (x / 2)
      linarith

/-- Step bound for $x < -1$: $0.99 \le T(x) - x \le 2$ for all $x < -1$. -/
theorem exampleOneMap_sub_self_mem_Icc_of_lt_neg_one {x : ℝ} (hx : x < -1) :
    exampleOneMap x - x ∈ Set.Icc (0.99 : ℝ) 2 := by
  have hsub : exampleOneMap x - x = 1.5 - 3 / (1 + Real.exp (-x)) + 0.5 * Real.cos (x / 2) := by
    rw [exampleOneMap_apply]; ring
  rw [hsub]
  refine ⟨?_, ?_⟩
  · set y : ℝ := -x
    have hy : 1 < y := by linarith
    have hcos_even : Real.cos (x / 2) = Real.cos (y / 2) := by
      have : x / 2 = -(y / 2) := by simp [y]; ring
      rw [this, Real.cos_neg]
    rw [hcos_even]
    rcases le_or_gt y 1.5 with hy15 | hy15
    · have hexp : 2.718 < Real.exp y := exp_one_gt_2718.trans (Real.exp_lt_exp.mpr hy)
      have hfrac : 3 / (1 + Real.exp y) < 0.81 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      have hcos : (0.7 : ℝ) ≤ Real.cos (y / 2) := by
        have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (y / 2) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
            (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_d2])
        rw [Real.cos_pi_div_four] at h1
        have hsqrt : (1.4 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      linarith
    · rcases le_or_gt y 2.2 with hy22 | hy22
      · have hexp : 4.47 < Real.exp y := exp_one_half_gt.trans (Real.exp_lt_exp.mpr hy15)
        have hfrac : 3 / (1 + Real.exp y) < 0.55 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        have hcos : (0.45 : ℝ) ≤ Real.cos (y / 2) := by
          have h1 : Real.cos 1.1 ≤ Real.cos (y / 2) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
              (by linarith [Real.pi_gt_three]) (by linarith)
          rw [← Real.sin_pi_div_two_sub] at h1
          have h2 : (Real.pi / 2 - 1.1) - (Real.pi / 2 - 1.1) ^ 3 / 6 <
              Real.sin (Real.pi / 2 - 1.1) :=
            Real.sin_gt_sub_cube (by linarith [Real.pi_gt_d2])
          have hd1 : 0.4707 ≤ Real.pi / 2 - 1.1 := by linarith [Real.pi_gt_d4]
          have hd2 : Real.pi / 2 - 1.1 ≤ 0.471 := by linarith [Real.pi_lt_d4]
          have hcube : (Real.pi / 2 - 1.1) ^ 3 ≤ (0.471 : ℝ) ^ 3 := by gcongr
          linarith
        linarith
      · rcases le_or_gt y Real.pi with hypi | hypi
        · have hexp : 9 < Real.exp y := exp_two_two_gt.trans (Real.exp_lt_exp.mpr hy22)
          have hfrac : 3 / (1 + Real.exp y) < 0.3 := by
            rw [div_lt_iff₀ (by linarith)]; linarith
          have hcos : 0 ≤ Real.cos (y / 2) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith⟩
          linarith
        · rcases le_or_gt y 4.5 with hy45 | hy45
          · have hexp : 22 < Real.exp y := exp_pi_gt.trans (Real.exp_lt_exp.mpr hypi)
            have hfrac : 3 / (1 + Real.exp y) < 3 / 23 := by
              rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
            have hcos : -(3 / 4 : ℝ) ≤ Real.cos (y / 2) := by
              have h1 : Real.cos (3 * Real.pi / 4) ≤ Real.cos (y / 2) :=
                Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
                  (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_gt_d2])
              have hval : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
                have hsplit : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
                rw [hsplit, Real.cos_pi_sub, Real.cos_pi_div_four]
              rw [hval] at h1
              have hsqrt : Real.sqrt 2 ≤ 1.5 := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.5)]
                exact Real.sqrt_le_sqrt (by norm_num)
              linarith
            linarith
          · rcases le_or_gt y 5.2 with hy52 | hy52
            · have hexp : 80 < Real.exp y := exp_four_half_gt.trans (Real.exp_lt_exp.mpr hy45)
              have hfrac : 3 / (1 + Real.exp y) < 3 / 81 := by
                rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
              have hcos : -(0.86 : ℝ) ≤ Real.cos (y / 2) := by
                have h1 : Real.cos 2.6 ≤ Real.cos (y / 2) :=
                  Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
                    (by linarith [Real.pi_gt_three]) (by linarith)
                have hpi : Real.cos 2.6 = -Real.cos (Real.pi - 2.6) := by
                  rw [Real.cos_pi_sub]; ring
                rw [hpi] at h1
                have h2 := cos_eq_one_sub_two_sin_sq_half (Real.pi - 2.6)
                have hsin := Real.sin_gt_sub_cube
                  (by linarith [Real.pi_gt_d2] : 0 < (Real.pi - 2.6) / 2)
                have hd1 : 0.27 ≤ (Real.pi - 2.6) / 2 := by linarith [Real.pi_gt_d2]
                have hd2 : (Real.pi - 2.6) / 2 ≤ 0.28 := by linarith [Real.pi_lt_d4]
                have hcube : ((Real.pi - 2.6) / 2) ^ 3 ≤ (0.28 : ℝ) ^ 3 := by gcongr
                have hsq : (0.266 : ℝ) ^ 2 ≤ (Real.sin ((Real.pi - 2.6) / 2)) ^ 2 := by nlinarith
                linarith
              linarith
            · rcases le_or_gt y 5.75 with hy575 | hy575
              · have hexp : 180 < Real.exp y :=
                  exp_five_two_gt.trans (Real.exp_lt_exp.mpr hy52)
                have hfrac : 3 / (1 + Real.exp y) < 3 / 181 := by
                  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
                have hcos : -(0.965 : ℝ) ≤ Real.cos (y / 2) := by
                  have h1 : Real.cos 2.875 ≤ Real.cos (y / 2) :=
                    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
                      (by linarith [Real.pi_gt_three]) (by linarith)
                  have hpi : Real.cos 2.875 = -Real.cos (Real.pi - 2.875) := by
                    rw [Real.cos_pi_sub]; ring
                  rw [hpi] at h1
                  have h2 := cos_eq_one_sub_two_sin_sq_half (Real.pi - 2.875)
                  have hsin := Real.sin_gt_sub_cube
                    (by linarith [Real.pi_gt_d2] : 0 < (Real.pi - 2.875) / 2)
                  have hd1 : 0.13325 ≤ (Real.pi - 2.875) / 2 := by linarith [Real.pi_gt_d4]
                  have hd2 : (Real.pi - 2.875) / 2 ≤ 0.134 := by linarith [Real.pi_lt_d4]
                  have hcube : ((Real.pi - 2.875) / 2) ^ 3 ≤ (0.134 : ℝ) ^ 3 := by gcongr
                  have hsq : (0.1328 : ℝ) ^ 2 ≤ (Real.sin ((Real.pi - 2.875) / 2)) ^ 2 := by
                    nlinarith
                  linarith
                linarith
              · have hexp : 300 < Real.exp y :=
                  exp_five_seven_five_gt.trans (Real.exp_lt_exp.mpr hy575)
                have hfrac : 3 / (1 + Real.exp y) < 3 / 301 := by
                  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
                have hcos : -1 ≤ Real.cos (y / 2) := Real.neg_one_le_cos (y / 2)
                linarith
  · have hpos : 0 < 3 / (1 + Real.exp (-x)) :=
      div_pos (by norm_num) (by linarith [Real.exp_pos (-x)])
    have hcos : Real.cos (x / 2) ≤ 1 := Real.cos_le_one (x / 2)
    linarith

/-- Invariant-interval inclusion: for every $a \le -1$ and $b \ge 3$,
$T([a, b]) \subseteq [a, b]$. -/
theorem mapsTo_exampleOneMap_Icc {a b : ℝ} (ha : a ≤ -1) (hb : 3 ≤ b) :
    Set.MapsTo exampleOneMap (Set.Icc a b) (Set.Icc a b) := by
  intro x hx
  have hlower : a ≤ exampleOneMap a := by
    rcases lt_or_eq_of_le ha with ha_lt | rfl
    · linarith [(exampleOneMap_sub_self_mem_Icc_of_lt_neg_one ha_lt).1]
    · rw [exampleOneMap_apply]
      have hexp : 2.718 < Real.exp 1 := exp_one_gt_2718
      have hfrac : 3 / (1 + Real.exp (-(-1 : ℝ))) < 1 := by
        simp only [neg_neg]
        rw [div_lt_iff₀ (by linarith)]; linarith
      have hcos : 0 ≤ Real.cos ((-1 : ℝ) / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      linarith
  have hupper : exampleOneMap b ≤ b := by
    rcases lt_or_eq_of_le hb with hb_lt | rfl
    · linarith [(exampleOneMap_sub_self_mem_Icc_of_gt_three hb_lt).2]
    · rw [exampleOneMap_apply]
      have hexp_nx : Real.exp (-(3 : ℝ)) < 1 / 20 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)]
        have h20 : ((1 / 20 : ℝ))⁻¹ = 20 := by norm_num
        rw [h20]
        exact exp_three_gt
      have hfrac : 60 / 21 < 3 / (1 + Real.exp (-(3 : ℝ))) := by
        rw [lt_div_iff₀ (by linarith [Real.exp_pos (-(3 : ℝ))])]; linarith
      have hcos : Real.cos ((3 : ℝ) / 2) ≤ 1 := Real.cos_le_one _
      linarith
  exact ⟨hlower.trans (monotone_exampleOneMap hx.1),
    (monotone_exampleOneMap hx.2).trans hupper⟩

end ExampleOne

end Papers.arxiv_2601_10669

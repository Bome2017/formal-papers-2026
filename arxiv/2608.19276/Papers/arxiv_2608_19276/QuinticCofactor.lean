module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "${}_5F_4$
   evaluations and a family of $\pi^2+\log^2$ identities", arXiv:2608.19276v1,
   https://arxiv.org/abs/2608.19276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19276.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quintic Cubic Cofactor Irrational-Angle Analysis

This module formalizes the Galois-theoretic and complex-analytic proof that the cubic cofactor
$p(X) = X^3 - 2X^2 + 2$ of the $s = 5$, $\theta = \pi/2$ quintic fiber
$(X^2 + 1)(X^3 - 2X^2 + 2)$ in `arXiv:2608.19276v1` has a unique real root $a \in (-1, 0)$ and a
conjugate pair of complex roots $\zeta, \bar{\zeta}$ whose ratio $\zeta / \bar{\zeta}$ is not a
root of unity, so that $\arg(\zeta) \notin \mathbb{Q}\pi$.

## Main declarations

* `quintic_cubic_cofactor_irrational_angle`

## Source correspondence

* Section 5 (`sec:boundary`): quintic (`s = 5`, $\theta = \pi / 2$) remark (`main.tex:707-711`)

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_19276

open Polynomial
open scoped IntermediateField

section QuinticCubicCofactor

private lemma quinticCofactor_strictMonoOn_Iic :
    StrictMonoOn (fun x : ℝ ↦ x ^ 3 - 2 * x ^ 2 + 2) (Set.Iic 0) := by
  intro x _ y hy hxy
  dsimp only
  have hx : x < 0 := lt_of_lt_of_le hxy hy
  have hdiff : (y ^ 3 - 2 * y ^ 2 + 2) - (x ^ 3 - 2 * x ^ 2 + 2) =
      (y - x) * (y ^ 2 + x * y + x ^ 2 - 2 * x - 2 * y) := by ring
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos hx.le hy
  have h3 : 0 < y ^ 2 + x * y + x ^ 2 - 2 * x - 2 * y := by
    nlinarith [sq_nonneg y, sq_pos_of_neg hx]
  linarith [mul_pos h1 h3]

private lemma quinticCofactor_ge_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (22 / 27 : ℝ) ≤ x ^ 3 - 2 * x ^ 2 + 2 := by
  rcases le_or_gt x 2 with hx2 | hx2
  · have hsub : x ^ 2 * (2 - x) ≤ 32 / 27 := by
      have hsq : 0 ≤ (3 * x - 4) ^ 2 * (3 * x + 2) := by positivity
      linarith
    linarith
  · have hgt : 2 < x ^ 3 - 2 * x ^ 2 + 2 := by
      have hmul : 0 < x ^ 2 * (x - 2) :=
        mul_pos (sq_pos_of_pos (by linarith)) (sub_pos.mpr hx2)
      linarith
    linarith

private lemma quinticCofactor_existsUnique_real_root :
    ∃ a : ℝ, (-1 < a ∧ a < 0) ∧
      (X ^ 3 - 2 * X ^ 2 + 2 : ℝ[X]).IsRoot a ∧
      (∀ x : ℝ, (X ^ 3 - 2 * X ^ 2 + 2 : ℝ[X]).IsRoot x → x = a) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - 2 * x ^ 2 + 2
  have hcont : Continuous f := by fun_prop
  have hf_neg1 : f (-1) = -1 := by dsimp [f]; norm_num
  have hf_zero : f 0 = 2 := by dsimp [f]; norm_num
  have hivt := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont.continuousOn
  have h0mem : (0 : ℝ) ∈ Set.Icc (f (-1)) (f 0) := by rw [hf_neg1, hf_zero]; norm_num
  obtain ⟨a, haIcc, ha0⟩ := hivt h0mem
  have ha_ne_neg1 : a ≠ -1 := fun h ↦ by rw [h, hf_neg1] at ha0; norm_num at ha0
  have ha_ne_zero : a ≠ 0 := fun h ↦ by rw [h, hf_zero] at ha0; norm_num at ha0
  have ha_bounds : -1 < a ∧ a < 0 :=
    ⟨lt_of_le_of_ne haIcc.1 ha_ne_neg1.symm, lt_of_le_of_ne haIcc.2 ha_ne_zero⟩
  have ha_root : (X ^ 3 - 2 * X ^ 2 + 2 : ℝ[X]).IsRoot a := by
    rw [IsRoot.def]
    simpa [f] using ha0
  refine ⟨a, ha_bounds, ha_root, fun x hx ↦ ?_⟩
  rw [IsRoot.def] at hx
  have hx_eq : f x = 0 := by simpa [f] using hx
  have hx_lt : x < 0 := by
    by_contra hge
    have hpos := quinticCofactor_ge_of_nonneg (not_lt.mp hge)
    dsimp [f] at hx_eq
    linarith
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have hlt := quinticCofactor_strictMonoOn_Iic hx_lt.le ha_bounds.2.le hxa
    dsimp only at hlt
    linarith
  · rfl
  · have hlt := quinticCofactor_strictMonoOn_Iic ha_bounds.2.le hx_lt.le hax
    dsimp only at hlt
    linarith

private lemma quinticCofactor_complex_factorization {a : ℝ} (ha_lt : a < 0)
    (ha_root : (X ^ 3 - 2 * X ^ 2 + 2 : ℝ[X]).IsRoot a) :
    ∃ ζ : ℂ, 0 < ζ.im ∧
      (X ^ 3 - 2 * X ^ 2 + 2 : ℂ[X]) =
        (X - C (a : ℂ)) * (X - C ζ) * (X - C (starRingEnd ℂ ζ)) := by
  have ha_eq : a ^ 3 - 2 * a ^ 2 + 2 = 0 := by
    rw [IsRoot.def] at ha_root
    simpa using ha_root
  have ha_lt_neg45 : a < -4 / 5 := by
    by_contra hge
    have hle : (-4 / 5 : ℝ) ≤ a := not_lt.mp hge
    rcases eq_or_lt_of_le hle with rfl | hlt
    · norm_num at ha_eq
    · have hmono := quinticCofactor_strictMonoOn_Iic (by norm_num : (-4 / 5 : ℝ) ≤ 0)
        ha_lt.le hlt
      dsimp only at hmono
      norm_num [ha_eq] at hmono
  set d : ℝ := 3 * a ^ 2 - 4 * a - 4
  have hd_pos : 0 < d := by
    have hfac : d = (3 * a + 2) * (a - 2) := by dsimp [d]; ring
    rw [hfac]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  set ζ : ℂ := (((2 - a) / 2 : ℝ) : ℂ) + ((Real.sqrt d / 2 : ℝ) : ℂ) * Complex.I
  have hζ_im : 0 < ζ.im := by
    simp only [ζ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    exact half_pos (Real.sqrt_pos.mpr hd_pos)
  refine ⟨ζ, hζ_im, ?_⟩
  have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hconj : starRingEnd ℂ ζ =
      (((2 - a) / 2 : ℝ) : ℂ) - ((Real.sqrt d / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [ζ]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hsum : ζ + starRingEnd ℂ ζ = ((2 - a : ℝ) : ℂ) := by
    rw [hconj]
    dsimp [ζ]
    push_cast
    ring
  have hprod : ζ * starRingEnd ℂ ζ = ((a ^ 2 - 2 * a : ℝ) : ℂ) := by
    rw [hconj]
    dsimp [ζ]
    have h1 : ((((2 - a) / 2 : ℝ) : ℂ) + ((Real.sqrt d / 2 : ℝ) : ℂ) * Complex.I) *
        ((((2 - a) / 2 : ℝ) : ℂ) - ((Real.sqrt d / 2 : ℝ) : ℂ) * Complex.I) =
        (((((2 - a) / 2) ^ 2 + (Real.sqrt d / 2) ^ 2 : ℝ)) : ℂ) := by
      push_cast
      linear_combination -((Real.sqrt d / 2 : ℂ) ^ 2) * Complex.I_sq
    rw [h1]
    congr 1
    dsimp [d]
    linear_combination (1 / 4 : ℝ) * hsqd
  have haC : (a : ℂ) ^ 3 - 2 * (a : ℂ) ^ 2 + 2 = 0 := by exact_mod_cast ha_eq
  have hC : C (a : ℂ) ^ 3 - 2 * C (a : ℂ) ^ 2 + 2 = 0 := by
    have hmap : C ((a : ℂ) ^ 3 - 2 * (a : ℂ) ^ 2 + 2) =
        C (a : ℂ) ^ 3 - 2 * C (a : ℂ) ^ 2 + 2 := by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [← hmap, haC, map_zero]
  calc
    (X ^ 3 - 2 * X ^ 2 + 2 : ℂ[X])
      = (X ^ 3 - 2 * X ^ 2 + 2 : ℂ[X]) - (C (a : ℂ) ^ 3 - 2 * C (a : ℂ) ^ 2 + 2) := by
          rw [hC, sub_zero]
    _ = (X - C (a : ℂ)) *
          (X ^ 2 - C ((2 - a : ℝ) : ℂ) * X + C ((a ^ 2 - 2 * a : ℝ) : ℂ)) := by
          simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
            Complex.ofReal_ofNat, map_sub, map_mul, map_pow, map_ofNat]
          ring
    _ = (X - C (a : ℂ)) * ((X - C ζ) * (X - C (starRingEnd ℂ ζ))) := by
          congr 1
          rw [← hsum, ← hprod]
          simp only [map_add, map_mul]
          ring
    _ = (X - C (a : ℂ)) * (X - C ζ) * (X - C (starRingEnd ℂ ζ)) := by ring

private lemma cubicAux_strictMonoOn_Ici :
    StrictMonoOn (fun t : ℝ ↦ t ^ 3 + 3 * t ^ 2 - t - 7) (Set.Ici 1) := by
  intro x hx y _ hxy
  dsimp only
  set u := x + 1
  set v := y + 1
  have hu : 2 ≤ u := by dsimp [u]; linarith [Set.mem_Ici.mp hx]
  have huv : u < v := by dsimp [u, v]; linarith
  have h1 : x ^ 3 + 3 * x ^ 2 - x - 7 = u ^ 3 - 4 * u - 4 := by dsimp [u]; ring
  have h2 : y ^ 3 + 3 * y ^ 2 - y - 7 = v ^ 3 - 4 * v - 4 := by dsimp [v]; ring
  rw [h1, h2]
  have hdiff : (v ^ 3 - 4 * v - 4) - (u ^ 3 - 4 * u - 4) =
      (v - u) * (v ^ 2 + u * v + u ^ 2 - 4) := by ring
  have hpos1 : 0 < v - u := sub_pos.mpr huv
  have hpos2 : 0 < v ^ 2 + u * v + u ^ 2 - 4 := by nlinarith
  linarith [mul_pos hpos1 hpos2]

private lemma cubicAux_neg_of_le_one {t : ℝ} (ht : t ≤ 1) :
    t ^ 3 + 3 * t ^ 2 - t - 7 < 0 := by
  set w' := t + 1
  have hw' : w' ≤ 2 := by dsimp [w']; linarith
  have hrewrite : t ^ 3 + 3 * t ^ 2 - t - 7 = w' ^ 3 - 4 * w' - 4 := by dsimp [w']; ring
  rw [hrewrite]
  rcases le_or_gt 0 w' with h0 | h0
  · have hfac : w' ^ 3 - 4 * w' - 4 = -(w' + 1) ^ 2 * (2 - w') - (w' + 2) := by ring
    have h1 : 0 ≤ (w' + 1) ^ 2 * (2 - w') := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · set s := -w'
    have hs : 0 < s := neg_pos.mpr h0
    have hneg : w' ^ 3 - 4 * w' - 4 = -(s ^ 3 - 4 * s + 4) := by dsimp [s]; ring
    rw [hneg]
    rcases le_or_gt s 2 with hs2 | hs2
    · have hfac : s ^ 3 - 4 * s + 4 = (s - 1) ^ 2 * (s + 2) + (2 - s) := by ring
      have h1 : 0 ≤ (s - 1) ^ 2 * (s + 2) := mul_nonneg (sq_nonneg _) (by linarith)
      rcases eq_or_lt_of_le hs2 with hs_eq | hs_lt
      · rw [hs_eq]; norm_num
      · linarith
    · have hfac : s ^ 3 - 4 * s + 4 = s * (s ^ 2 - 4) + 4 := by ring
      have h1 : 0 < s * (s ^ 2 - 4) := mul_pos hs (by nlinarith)
      linarith

private lemma cubicAux_exists_nonreal_root :
    ∃ w : ℂ, Polynomial.aeval w (X ^ 3 + 3 * X ^ 2 - X - 7 : ℚ[X]) = 0 ∧ w.im ≠ 0 := by
  by_contra hnot
  push Not at hnot
  set fC : ℂ[X] := X ^ 3 + 3 * X ^ 2 - X - 7
  have hreal : ∀ w : ℂ, fC.IsRoot w → w.im = 0 := by
    intro w hw
    apply hnot w
    rw [IsRoot.def] at hw
    simpa [fC, Polynomial.aeval_def] using hw
  have hfC_monic : fC.Monic := by dsimp [fC]; monicity!
  have hfC_deg : fC.natDegree = 3 := by dsimp [fC]; compute_degree!
  have hfC_splits : fC.Splits := IsAlgClosed.splits fC
  have hcard : fC.roots.card = 3 := by
    rw [← hfC_splits.natDegree_eq_card_roots, hfC_deg]
  obtain ⟨w₀, hw₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < fC.roots.card)
  have hw₀_im : w₀.im = 0 := hreal w₀ ((Polynomial.mem_roots hfC_monic.ne_zero).mp hw₀)
  have hre_uniq : ∀ x y : ℝ, x ^ 3 + 3 * x ^ 2 - x - 7 = 0 →
      y ^ 3 + 3 * y ^ 2 - y - 7 = 0 → x = y := by
    intro x y hx hy
    have hx1 : 1 < x := by
      by_contra hle
      linarith [cubicAux_neg_of_le_one (not_lt.mp hle)]
    have hy1 : 1 < y := by
      by_contra hle
      linarith [cubicAux_neg_of_le_one (not_lt.mp hle)]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hlt := cubicAux_strictMonoOn_Ici hx1.le hy1.le hxy
      dsimp only at hlt
      linarith
    · rfl
    · have hlt := cubicAux_strictMonoOn_Ici hy1.le hx1.le hyx
      dsimp only at hlt
      linarith
  have hroot_re : ∀ w : ℂ, fC.IsRoot w → w.re ^ 3 + 3 * w.re ^ 2 - w.re - 7 = 0 := by
    intro w hw
    have him := hreal w hw
    have heq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [IsRoot.def] at hw
    have hw' : (((w.re ^ 3 + 3 * w.re ^ 2 - w.re - 7 : ℝ)) : ℂ) = 0 := by
      push_cast
      rw [← heq]
      simpa [fC] using hw
    exact Complex.ofReal_eq_zero.mp hw'
  have hall_eq : ∀ w ∈ fC.roots, w = w₀ := by
    intro w hw
    have hw_root : fC.IsRoot w := (Polynomial.mem_roots hfC_monic.ne_zero).mp hw
    have hw₀_root : fC.IsRoot w₀ := (Polynomial.mem_roots hfC_monic.ne_zero).mp hw₀
    have hre : w.re = w₀.re := hre_uniq w.re w₀.re (hroot_re w hw_root) (hroot_re w₀ hw₀_root)
    exact Complex.ext hre (by rw [hreal w hw_root, hw₀_im])
  have hrep : fC.roots = Multiset.replicate 3 w₀ :=
    Multiset.eq_replicate.mpr ⟨hcard, hall_eq⟩
  have hfac : fC = (X - C w₀) ^ 3 := by
    have hprod := hfC_splits.eq_prod_roots_of_monic hfC_monic
    rwa [hrep, Multiset.map_replicate, Multiset.prod_replicate] at hprod
  have hd2_1 : (Polynomial.derivative (Polynomial.derivative fC)).eval w₀ = 6 * w₀ + 6 := by
    simp [fC, map_ofNat]
    ring
  have hd2_2 : (Polynomial.derivative (Polynomial.derivative ((X - C w₀) ^ 3))).eval w₀ = 0 := by
    have hd1 : Polynomial.derivative ((X - C w₀) ^ 3) = 3 * (X - C w₀) ^ 2 := by
      simp only [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
        Nat.cast_ofNat]
      rw [show (C 3 : ℂ[X]) = 3 from rfl]
    have hd2 : Polynomial.derivative (3 * (X - C w₀) ^ 2) = 6 * (X - C w₀) := by
      simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_pow,
        derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, Nat.cast_ofNat]
      rw [show (C 2 : ℂ[X]) = 2 from rfl]
      ring
    rw [hd1, hd2]
    simp
  rw [hfac, hd2_2] at hd2_1
  have hw₀_val : w₀ = -1 := by linear_combination -(1 / 6 : ℂ) * hd2_1
  have hw₀_root : fC.IsRoot w₀ := (Polynomial.mem_roots hfC_monic.ne_zero).mp hw₀
  rw [IsRoot.def, hw₀_val] at hw₀_root
  dsimp [fC] at hw₀_root
  norm_num at hw₀_root

private lemma cubicAux_irreducible :
    Irreducible (X ^ 3 + 3 * X ^ 2 - X - 7 : ℚ[X]) := by
  set f : ℚ[X] := X ^ 3 + 3 * X ^ 2 - X - 7
  have hdeg : f.natDegree = 3 := by
    dsimp [f]
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun q hq ↦ ?_
  rw [IsRoot.def] at hq
  set fZ : ℤ[X] := X ^ 3 + 3 * X ^ 2 - X - 7
  have haeval : Polynomial.aeval q fZ = 0 := by
    have hmap : fZ.map (algebraMap ℤ ℚ) = f := by
      dsimp [fZ, f]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap]
    exact hq
  have hnum : IsFractionRing.num ℤ q ∣ fZ.coeff 0 := num_dvd_of_is_root haeval
  have hden : (IsFractionRing.den ℤ q : ℤ) ∣ fZ.leadingCoeff := den_dvd_of_is_root haeval
  have hfZ_c0 : fZ.coeff 0 = -7 := by
    dsimp [fZ]
    simp only [coeff_X, coeff_X_pow]
    norm_num
  have hfZ_lc : fZ.leadingCoeff = 1 := by
    have hm : fZ.Monic := by
      dsimp [fZ]
      monicity!
    exact hm.leadingCoeff
  rw [hfZ_c0] at hnum
  rw [hfZ_lc] at hden
  have hden_unit : IsUnit (IsFractionRing.den ℤ q : ℤ) := isUnit_of_dvd_one hden
  have hq_pm_num : q = (IsFractionRing.num ℤ q : ℚ) ∨ q = -(IsFractionRing.num ℤ q : ℚ) := by
    have hmk := IsFractionRing.mk'_num_den ℤ q
    rw [IsFractionRing.mk'_eq_div] at hmk
    rcases Int.isUnit_iff.mp hden_unit with hd1 | hdm1
    · left
      rw [hd1] at hmk
      simpa using hmk.symm
    · right
      rw [hdm1] at hmk
      simp only [map_neg, map_one, div_neg, div_one] at hmk
      linear_combination -hmk
  have hnum_abs : (IsFractionRing.num ℤ q).natAbs ∣ 7 := by
    have := Int.natAbs_dvd_natAbs.mpr hnum
    simpa using this
  have hprime7 : Nat.Prime 7 := by decide
  have hq_cand : q = 1 ∨ q = -1 ∨ q = 7 ∨ q = -7 := by
    rcases (Nat.dvd_prime hprime7).mp hnum_abs with h1 | h7
    · rcases Int.natAbs_eq_iff.mp h1 with hpos | hneg <;>
        rcases hq_pm_num with hq1 | hq2
      · left; rw [hq1, hpos]; norm_num
      · right; left; rw [hq2, hpos]; norm_num
      · right; left; rw [hq1, hneg]; norm_num
      · left; rw [hq2, hneg]; norm_num
    · rcases Int.natAbs_eq_iff.mp h7 with hpos | hneg <;>
        rcases hq_pm_num with hq1 | hq2
      · right; right; left; rw [hq1, hpos]; norm_num
      · right; right; right; rw [hq2, hpos]; norm_num
      · right; right; right; rw [hq1, hneg]; norm_num
      · right; right; left; rw [hq2, hneg]; norm_num
  rcases hq_cand with rfl | rfl | rfl | rfl <;>
    (dsimp [f] at hq; norm_num at hq)

private lemma exists_gal_map_eq_of_minpoly_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Normal F E] {x y : E} (hxy : minpoly F x = minpoly F y) :
    ∃ σ : Gal(E/F), σ x = y := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hy : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  let e₁ : AdjoinRoot (minpoly F x) ≃ₐ[F] F⟮x⟯ :=
    IntermediateField.adjoinRootEquivAdjoin F hx
  let pb := IntermediateField.adjoin.powerBasis hy
  have hgen_pb : pb.gen = IntermediateField.AdjoinSimple.gen F y :=
    IntermediateField.adjoin.powerBasis_gen hy
  have hmin_pb : minpoly F y = minpoly F pb.gen := by
    refine (minpoly.eq_iff_aeval_eq_zero (minpoly.irreducible hy) (minpoly.monic hy)).mpr ?_
    apply (F⟮y⟯).val.injective
    change (F⟮y⟯).val (Polynomial.aeval pb.gen (minpoly F y)) = 0
    rw [← Polynomial.aeval_algHom_apply (F⟮y⟯).val]
    have hval : (F⟮y⟯).val pb.gen = y := by
      rw [hgen_pb]
      exact IntermediateField.AdjoinSimple.algebraMap_gen F y
    rw [hval]
    exact minpoly.aeval F y
  have h₁ : Polynomial.aeval (AdjoinRoot.root (minpoly F x)) (minpoly F pb.gen) = 0 := by
    rw [← hmin_pb, ← hxy]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have h₂ : Polynomial.aeval pb.gen (minpoly F x) = 0 := by
    rw [hxy, hmin_pb]
    exact minpoly.aeval F pb.gen
  let e₂ : AdjoinRoot (minpoly F x) ≃ₐ[F] F⟮y⟯ := AdjoinRoot.equiv' (minpoly F x) pb h₁ h₂
  let χ : F⟮x⟯ ≃ₐ[F] F⟮y⟯ := e₁.symm.trans e₂
  refine ⟨χ.liftNormal E, ?_⟩
  have hgen : χ (IntermediateField.AdjoinSimple.gen F x) =
      IntermediateField.AdjoinSimple.gen F y := by
    dsimp [χ, e₁, e₂]
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen]
    have hroot : AdjoinRoot.equiv' (minpoly F x) pb h₁ h₂ (AdjoinRoot.root (minpoly F x)) =
        pb.gen := by
      change (AdjoinRoot.equiv' (minpoly F x) pb h₁ h₂).toAlgHom
        (AdjoinRoot.root (minpoly F x)) = pb.gen
      rw [AdjoinRoot.equiv'_toAlgHom]
      exact AdjoinRoot.liftAlgHom_root _ _ _ h₂
    rw [hroot, hgen_pb]
  have hcomm := AlgEquiv.liftNormal_commutes χ E (IntermediateField.AdjoinSimple.gen F x)
  rw [hgen, IntermediateField.AdjoinSimple.algebraMap_gen,
    IntermediateField.AdjoinSimple.algebraMap_gen] at hcomm
  exact hcomm

private lemma quinticCofactor_ratio_not_rootOfUnity {a : ℝ} (ha_lt : a < 0)
    (ha_root : (X ^ 3 - 2 * X ^ 2 + 2 : ℝ[X]).IsRoot a) {ζ : ℂ} (hζ_im : 0 < ζ.im)
    (hfac : (X ^ 3 - 2 * X ^ 2 + 2 : ℂ[X]) =
      (X - C (a : ℂ)) * (X - C ζ) * (X - C (starRingEnd ℂ ζ))) :
    ∀ n : ℕ, 0 < n → (ζ / starRingEnd ℂ ζ) ^ n ≠ 1 := by
  intro n hn hpow
  have hζ_ne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hζbar_ne : starRingEnd ℂ ζ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hζ_ne
  set η : ℂ := ζ / starRingEnd ℂ ζ
  have ha_eq : a ^ 3 - 2 * a ^ 2 + 2 = 0 := by
    rw [IsRoot.def] at ha_root
    simpa using ha_root
  have hsum : ζ + starRingEnd ℂ ζ = ((2 - a : ℝ) : ℂ) := by
    have hc := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hfac
    have h1 : (X ^ 3 - 2 * X ^ 2 + 2 : ℂ[X]).coeff 2 = -2 := by
      simp only [coeff_add, coeff_sub, coeff_X_pow]
      norm_num
    have h2 : ((X - C (a : ℂ)) * (X - C ζ) * (X - C (starRingEnd ℂ ζ))).coeff 2 =
        -((a : ℂ) + ζ + starRingEnd ℂ ζ) := by
      have hexp : (X - C (a : ℂ)) * (X - C ζ) * (X - C (starRingEnd ℂ ζ)) =
          X ^ 3 - C ((a : ℂ) + ζ + starRingEnd ℂ ζ) * X ^ 2 +
            C ((a : ℂ) * ζ + (a : ℂ) * starRingEnd ℂ ζ + ζ * starRingEnd ℂ ζ) * X -
            C ((a : ℂ) * ζ * starRingEnd ℂ ζ) := by
        simp only [map_add, map_mul]
        ring
      rw [hexp]
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    rw [h1, h2] at hc
    have hc' : (a : ℂ) + ζ + starRingEnd ℂ ζ = 2 := by linear_combination hc
    push_cast
    linear_combination hc'
  have hprod : ζ * starRingEnd ℂ ζ = ((a ^ 2 - 2 * a : ℝ) : ℂ) := by
    have hev := congrArg (fun P : ℂ[X] ↦ P.eval 0) hfac
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hev
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_lt.ne
    have ha3 : (a : ℂ) ^ 3 - 2 * (a : ℂ) ^ 2 + 2 = 0 := by exact_mod_cast ha_eq
    have h1 : (a : ℂ) * (ζ * starRingEnd ℂ ζ) = (a : ℂ) * ((a ^ 2 - 2 * a : ℝ) : ℂ) := by
      push_cast
      linear_combination hev - ha3
    exact mul_left_cancel₀ haC h1
  set u : ℝ := a ^ 2 - 2 * a - 1
  have hu_eq : η + η⁻¹ = ((u : ℝ) : ℂ) := by
    have ha2_ne : a ^ 2 - 2 * a ≠ 0 := by
      have : 0 < a ^ 2 - 2 * a := by nlinarith [sq_pos_of_neg ha_lt]
      exact this.ne'
    have hprod_ne : ζ * starRingEnd ℂ ζ ≠ 0 := mul_ne_zero hζ_ne hζbar_ne
    have hinv : η⁻¹ = starRingEnd ℂ ζ / ζ := inv_div ζ (starRingEnd ℂ ζ)
    have hnum : (2 - a) ^ 2 - 2 * (a ^ 2 - 2 * a) = (a ^ 2 - 2 * a) * u := by
      dsimp [u]
      linear_combination -(a - 2) * ha_eq
    calc
      η + η⁻¹ = ζ / starRingEnd ℂ ζ + starRingEnd ℂ ζ / ζ := by rw [hinv]
      _ = ((ζ + starRingEnd ℂ ζ) ^ 2 - 2 * (ζ * starRingEnd ℂ ζ)) /
            (ζ * starRingEnd ℂ ζ) := by
          field_simp [hζ_ne, hζbar_ne]
          ring
      _ = ((((2 - a) ^ 2 - 2 * (a ^ 2 - 2 * a) : ℝ)) : ℂ) /
            ((a ^ 2 - 2 * a : ℝ) : ℂ) := by
          rw [hsum, hprod]
          push_cast
          rfl
      _ = (((a ^ 2 - 2 * a : ℝ) : ℂ) * ((u : ℝ) : ℂ)) / ((a ^ 2 - 2 * a : ℝ) : ℂ) := by
          rw [hnum]
          push_cast
          rfl
      _ = ((u : ℝ) : ℂ) :=
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha2_ne)
  have hu_cubic : u ^ 3 + 3 * u ^ 2 - u - 7 = 0 := by
    dsimp [u]
    linear_combination (a ^ 3 - 4 * a ^ 2 + 4 * a - 2) * ha_eq
  set η₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have : NeZero n := ⟨hn.ne'⟩
  have hη₀ : IsPrimitiveRoot η₀ n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨k, _, hk⟩ := hη₀.eq_pow_of_pow_eq_one hpow
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {η₀}
  have hη₀_mem : η₀ ∈ K := IntermediateField.subset_adjoin ℚ {η₀} (Set.mem_singleton η₀)
  have hη_mem : η ∈ K := by
    rw [← hk]
    exact K.pow_mem hη₀_mem k
  have hu_mem : ((u : ℝ) : ℂ) ∈ K := by
    rw [← hu_eq]
    exact K.add_mem hη_mem (K.inv_mem hη_mem)
  have : IsCyclotomicExtension {n} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ ℂ K hη₀).mpr rfl
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hη₀_int : IsIntegral ℚ η₀ :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by simp [hη₀.pow_eq_one]⟩
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hη₀_int
  let η₀K : K := ⟨η₀, hη₀_mem⟩
  have hgal_comm : ∀ (σ₁ σ₂ : Gal(K/ℚ)) (x : K), σ₁ (σ₂ x) = σ₂ (σ₁ x) := by
    have hpow_gal : ∀ σ : Gal(K/ℚ), ∃ i : ℕ, σ η₀K = η₀K ^ i := by
      intro σ
      have h1 : ((σ η₀K : ℂ)) ^ n = 1 := by
        have h2 : (σ η₀K) ^ n = 1 := by
          rw [← map_pow]
          have h3 : η₀K ^ n = 1 := Subtype.ext hη₀.pow_eq_one
          rw [h3, map_one]
        exact congrArg (fun z : K ↦ (z : ℂ)) h2
      obtain ⟨i, _, hi⟩ := hη₀.eq_pow_of_pow_eq_one h1
      exact ⟨i, Subtype.ext hi.symm⟩
    intro σ₁ σ₂
    obtain ⟨i, hi⟩ := hpow_gal σ₁
    obtain ⟨j, hj⟩ := hpow_gal σ₂
    have heq : (σ₁.toAlgHom.comp σ₂.toAlgHom : K →ₐ[ℚ] K) =
        σ₂.toAlgHom.comp σ₁.toAlgHom := by
      refine IntermediateField.algHom_ext_of_eq_adjoin ℚ rfl fun z hz ↦ ?_
      rcases Set.mem_singleton_iff.mp hz with rfl
      change σ₁ (σ₂ η₀K) = σ₂ (σ₁ η₀K)
      rw [hj, map_pow, hi, ← pow_mul, mul_comm i j, pow_mul, ← hj, ← map_pow, ← hi]
    exact fun x ↦ AlgHom.congr_fun heq x
  let conjQ : ℂ →ₐ[ℚ] ℂ :=
    { toRingHom := starRingEnd ℂ
      commutes' := fun q ↦ by simp [map_ratCast] }
  let fK : K →ₐ[ℚ] ℂ := conjQ.comp K.val
  have hconj_mem : ∀ x : K, starRingEnd ℂ (x : ℂ) ∈ K := by
    intro x
    have hx : fK x ∈ fK.fieldRange := AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩
    rw [AlgHom.fieldRange_of_normal fK] at hx
    exact hx
  let τHom : K →ₐ[ℚ] K :=
    { toFun := fun x ↦ ⟨starRingEnd ℂ (x : ℂ), hconj_mem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp)
      commutes' := fun q ↦ Subtype.ext (by simp) }
  let τ : Gal(K/ℚ) :=
    AlgEquiv.ofAlgHom τHom τHom
      (AlgHom.ext fun x ↦ Subtype.ext (starRingEnd_self_apply _))
      (AlgHom.ext fun x ↦ Subtype.ext (starRingEnd_self_apply _))
  let uK : K := ⟨((u : ℝ) : ℂ), hu_mem⟩
  have hτu : τ uK = uK := Subtype.ext (Complex.conj_ofReal u)
  set f : ℚ[X] := X ^ 3 + 3 * X ^ 2 - X - 7
  have hf_irred : Irreducible f := cubicAux_irreducible
  have hf_monic : f.Monic := by dsimp [f]; monicity!
  have huK_root : Polynomial.aeval uK f = 0 := by
    apply Subtype.ext
    change K.val (Polynomial.aeval uK f) = 0
    rw [← Polynomial.aeval_algHom_apply]
    have h1 : Polynomial.aeval (K.val uK) f = (((u ^ 3 + 3 * u ^ 2 - u - 7 : ℝ)) : ℂ) := by
      dsimp [uK, f]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
      push_cast
      rfl
    rw [h1, hu_cubic, Complex.ofReal_zero]
  have hmin_u : f = minpoly ℚ uK :=
    (minpoly.eq_iff_aeval_eq_zero hf_irred hf_monic).mpr huK_root
  have hf_splits : (f.map (algebraMap ℚ K)).Splits := by
    rw [hmin_u]
    exact Normal.splits (inferInstance : Normal ℚ K) uK
  obtain ⟨w, hw_root, hw_im⟩ := cubicAux_exists_nonreal_root
  have hw_mem : w ∈ K := by
    have hfK_monic : (f.map (algebraMap ℚ K)).Monic := hf_monic.map (algebraMap ℚ K)
    have hprod_K := hf_splits.eq_prod_roots_of_monic hfK_monic
    have hmap_eq : (f.map (algebraMap ℚ K)).map K.val = f.map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    have hprod_C : f.map (algebraMap ℚ ℂ) =
        (((f.map (algebraMap ℚ K)).roots.map K.val).map (X - C ·)).prod := by
      rw [← hmap_eq, hprod_K, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      ext r
      simp
    have hroots_eq : (f.map (algebraMap ℚ ℂ)).roots =
        (f.map (algebraMap ℚ K)).roots.map K.val := by
      rw [hprod_C, Polynomial.roots_multiset_prod_X_sub_C]
    have hw_in_roots : w ∈ (f.map (algebraMap ℚ ℂ)).roots := by
      rw [Polynomial.mem_roots (hf_monic.map (algebraMap ℚ ℂ)).ne_zero, IsRoot.def,
        ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hw_root
    rw [hroots_eq, Multiset.mem_map] at hw_in_roots
    obtain ⟨wK, _, rfl⟩ := hw_in_roots
    exact wK.2
  let wK : K := ⟨w, hw_mem⟩
  have hwK_root : Polynomial.aeval wK f = 0 := by
    apply Subtype.ext
    change K.val (Polynomial.aeval wK f) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hw_root
  have hmin_w : f = minpoly ℚ wK :=
    (minpoly.eq_iff_aeval_eq_zero hf_irred hf_monic).mpr hwK_root
  obtain ⟨σ, hσ⟩ := exists_gal_map_eq_of_minpoly_eq (hmin_u.symm.trans hmin_w)
  have hτw : τ wK = wK := by
    rw [← hσ, hgal_comm τ σ uK, hτu]
  have hw_conj : starRingEnd ℂ w = w := by
    have h1 := congrArg (fun z : K ↦ (z : ℂ)) hτw
    exact h1
  have him_neg : -w.im = w.im := by
    have h1 := congrArg Complex.im hw_conj
    simpa using h1
  exact hw_im (by linarith)

private lemma arg_ne_rat_mul_pi_of_ratio_pow_ne_one {ζ : ℂ} (hζ_im : 0 < ζ.im)
    (hno : ∀ n : ℕ, 0 < n → (ζ / starRingEnd ℂ ζ) ^ n ≠ 1) (q : ℚ) :
    Complex.arg ζ ≠ (q : ℝ) * Real.pi := by
  intro harg
  have hζ_ne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_im
  have hnorm_ne : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ_ne)
  set θ : ℝ := Complex.arg ζ
  have hpolar : ζ = (‖ζ‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I ζ).symm
  have hconj : starRingEnd ℂ ζ = (‖ζ‖ : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    conv_lhs => rw [hpolar]
    have h1 : starRingEnd ℂ ((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, h1]
  have hdiv : ζ / starRingEnd ℂ ζ = Complex.exp ((2 * θ : ℂ) * Complex.I) := by
    calc
      ζ / starRingEnd ℂ ζ
        = ((‖ζ‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            ((‖ζ‖ : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) := by
          congr 1
      _ = Complex.exp ((2 * θ : ℂ) * Complex.I) := by
          rw [mul_div_mul_left _ _ hnorm_ne, ← Complex.exp_sub]
          congr 1
          ring
  have hpow : (ζ / starRingEnd ℂ ζ) ^ q.den = 1 := by
    rw [hdiv, ← Complex.exp_nat_mul]
    have hden_ne : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hθq : (θ : ℂ) = (q.num : ℂ) / (q.den : ℂ) * (Real.pi : ℂ) := by
      have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
        exact_mod_cast (Rat.num_div_den q).symm
      rw [harg, hq]
      push_cast
      rfl
    have hexp_arg : (q.den : ℂ) * ((2 * θ : ℂ) * Complex.I) =
        (q.num : ℤ) * (2 * Real.pi * Complex.I) := by
      rw [hθq]
      field_simp [hden_ne]
    rw [hexp_arg, Complex.exp_int_mul_two_pi_mul_I]
  exact hno q.den q.pos hpow

/-- Complete analysis of the cubic cofactor $p(X) = X^3 - 2X^2 + 2$ in the $s = 5$,
$\theta = \pi / 2$ quintic fiber $(X^2 + 1)(X^3 - 2X^2 + 2)$ (`main.tex:707-711`):
1. $p(X)$ has a unique real root $a \in (-1, 0)$;
2. Over $\mathbb{C}$, $p(X) = (X - a)(X - \zeta)(X - \bar{\zeta})$ for a root $\zeta$ with
   $\mathrm{Im}(\zeta) > 0$;
3. $\zeta / \bar{\zeta}$ is not a root of unity and $\arg(\zeta) \notin \mathbb{Q}\pi$. -/
theorem quintic_cubic_cofactor_irrational_angle :
    ∃ a : ℝ,
      (-1 < a ∧ a < 0) ∧
      (X ^ 3 - 2 * X ^ 2 + 2 : ℝ[X]).IsRoot a ∧
      (∀ x : ℝ, (X ^ 3 - 2 * X ^ 2 + 2 : ℝ[X]).IsRoot x → x = a) ∧
      ∃ ζ : ℂ,
        0 < ζ.im ∧
        (X ^ 3 - 2 * X ^ 2 + 2 : ℂ[X]) =
          (X - C (a : ℂ)) * (X - C ζ) * (X - C (starRingEnd ℂ ζ)) ∧
        (∀ n : ℕ, 0 < n → (ζ / starRingEnd ℂ ζ) ^ n ≠ 1) ∧
        (∀ q : ℚ, Complex.arg ζ ≠ (q : ℝ) * Real.pi) := by
  obtain ⟨a, ha_bounds, ha_root, ha_uniq⟩ := quinticCofactor_existsUnique_real_root
  obtain ⟨ζ, hζ_im, hfac⟩ := quinticCofactor_complex_factorization ha_bounds.2 ha_root
  have hno := quinticCofactor_ratio_not_rootOfUnity ha_bounds.2 ha_root hζ_im hfac
  have harg := arg_ne_rat_mul_pi_of_ratio_pow_ne_one hζ_im hno
  exact ⟨a, ha_bounds, ha_root, ha_uniq, ζ, hζ_im, hfac, hno, harg⟩

end QuinticCubicCofactor

end Papers.arxiv_2608_19276

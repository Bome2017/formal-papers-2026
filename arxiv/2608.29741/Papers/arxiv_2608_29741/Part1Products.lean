module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. E. Farrell, "Wallis-type products
   with polynomial exponents and the Dirichlet beta function at negative integers",
   arXiv:2608.29741, https://arxiv.org/abs/2608.29741. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import PaperLib.Analysis.SpecialFunctions.BarnesGRatio
public import PaperLib.Analysis.SpecialFunctions.LogGammaFourier

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.NumberTheory.LanglandsTrace.BarnesDoubleGamma

/-!
# Part I: Type-1 and Type-2 Wallis-Type Products

This module formalizes Sections 2 and 3 of Farrell's paper, covering the Weierstrass
factorizations of the gamma and Barnes $G$-functions, the Type-1 and Type-2 block product theorems,
the double-product rearrangement, the Type-1 to Type-2 analogue finder, and the associated
explicit product evaluations (Wallis, golden ratio, nested radicals, rational targets, the
exponential Catalan product, and Type-2 $\sqrt{2}$ and Wallis evaluations).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_29741

open Complex Filter Topology
open scoped Real

/-! ### Section 2: Gamma Weierstrass product and Type-1 products -/

private lemma hasProd_of_ofReal {f : ℕ → ℝ} {L : ℝ}
    (h : HasProd (fun k : ℕ ↦ (f k : ℂ)) (L : ℂ)) : HasProd f L :=
  (Complex.continuous_re.continuousAt.tendsto.comp h).congr fun s ↦ by
    dsimp only [Function.comp_apply]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]

private lemma nat_add_one_ne_zero (k : ℕ) : ((k : ℂ) + 1) ≠ 0 := by
  rw [show (k : ℂ) + 1 = (((k + 1 : ℕ) : ℂ)) by push_cast; rfl]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)

private lemma norm_nat_add_one (k : ℕ) : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
  have hm : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]

private lemma one_add_ne_zero_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : 1 + w ≠ 0 := by
  intro h0
  have htri := norm_sub_norm_le (1 : ℂ) (-w)
  simp only [sub_neg_eq_add, norm_one, norm_neg, h0, norm_zero] at htri
  linarith

private lemma summable_inv_nat_add_one_sq : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1

private lemma ne_neg_nat_add_one_of_neg_one_lt (x : ℝ) (hx : -1 < x) (m : ℕ) :
    x ≠ -((m + 1 : ℕ) : ℝ) := fun hm ↦ by
  push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma ne_neg_nat_of_pos (x : ℝ) (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := fun hm ↦ by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma ofReal_ne_neg_nat_add_one {i : ℕ} {a : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ)) :
    ∀ l (m : ℕ), (a l : ℂ) ≠ -((m + 1 : ℕ) : ℂ) := fun l m hm ↦
  ha l m (by exact_mod_cast hm)

private lemma add_nat_ne_neg_nat_add_one {i : ℕ} {a : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ)) (r : ℕ) :
    ∀ l (m : ℕ), (r : ℂ) + a l ≠ -((m + 1 : ℕ) : ℂ) := fun l m hm ↦
  ha l (m + r) (by push_cast at hm ⊢; linear_combination hm)

private lemma multipliable_gammaWeierstrassFactor (z : ℂ) :
    Multipliable (fun k : ℕ ↦
      (1 + z / ((k : ℂ) + 1))⁻¹ * Complex.exp (z / ((k : ℂ) + 1))) := by
  let f : ℕ → ℂ := fun k ↦
    (1 + z / ((k : ℂ) + 1))⁻¹ * Complex.exp (z / ((k : ℂ) + 1)) - 1
  have hs : Summable (fun k : ℕ ↦ ‖f k‖) := by
    have hbase : Summable (fun k : ℕ ↦ 2 * ‖z‖ ^ 2 / ((k : ℝ) + 1) ^ 2) := by
      simpa only [mul_one_div] using summable_inv_nat_add_one_sq.mul_left (2 * ‖z‖ ^ 2)
    refine hbase.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop (⌈2 * ‖z‖⌉₊ + 1)] with k hk
    have hk_ge : 2 * ‖z‖ ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hm_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set w : ℂ := z / ((k : ℂ) + 1) with hw_def
    have hw_le : ‖w‖ ≤ 1 / 2 := by
      rw [hw_def, norm_div, norm_nat_add_one, div_le_iff₀ hm_pos]; linarith
    have hE_le : ‖w - Complex.log (1 + w)‖ ≤ ‖w‖ ^ 2 := by
      have hlog := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hw_le (by norm_num))
      have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      rw [norm_sub_rev]
      calc ‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := hlog
        _ ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
        _ = ‖w‖ ^ 2 := by ring
    have hE_le1 : ‖w - Complex.log (1 + w)‖ ≤ 1 := hE_le.trans (by nlinarith [norm_nonneg w])
    have hE_z : ‖w - Complex.log (1 + w)‖ ≤ ‖z‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
      hE_le.trans_eq (by rw [hw_def, norm_div, norm_nat_add_one, div_pow])
    have hf_eq : f k = Complex.exp (w - Complex.log (1 + w)) - 1 := by
      dsimp only [f]
      rw [← hw_def, Complex.exp_sub, Complex.exp_log (one_add_ne_zero_of_norm_le hw_le),
        div_eq_inv_mul, mul_comm]
    rw [Real.norm_eq_abs, abs_norm, hf_eq]
    exact (Complex.norm_exp_sub_one_le hE_le1).trans <|
      (mul_le_mul_of_nonneg_left hE_z (by norm_num)).trans_eq (by ring)
  simpa only [f, add_sub_cancel] using multipliable_one_add_of_summable hs

/-- **Weierstrass product for $\Gamma(z + 1)$** valid for all $z \in \mathbb{C} \setminus
\{-1, -2, \dots\}$. -/
theorem gamma_add_one_weierstrass {z : ℂ} (hz : ∀ m : ℕ, z ≠ -((m + 1 : ℕ) : ℂ)) :
    HasProd (fun k : ℕ ↦ (1 + z / ((k : ℂ) + 1))⁻¹ * Complex.exp (z / ((k : ℂ) + 1)))
      (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) * Complex.Gamma (z + 1)) := by
  refine (multipliable_gammaWeierstrassFactor z).hasProd_iff_tendsto_nat.mpr ?_
  have heq :
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N,
        ((1 + z / ((k : ℂ) + 1))⁻¹ * Complex.exp (z / ((k : ℂ) + 1)))) =ᶠ[atTop]
      fun N : ℕ ↦
        Complex.exp (z * (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)) *
          ((z + 1 + (N : ℂ)) / (N : ℂ)) * Complex.GammaSeq (z + 1) N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hexp_part : ∏ k ∈ Finset.range N, Complex.exp (z / ((k : ℂ) + 1)) =
        Complex.exp (z * ((harmonic N : ℝ) : ℂ)) := by
      rw [← Complex.exp_sum]; congr 1; rw [harmonic]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv]
    have hfrac_part : ∏ k ∈ Finset.range N, (1 + z / ((k : ℂ) + 1))⁻¹ =
        ((N.factorial : ℂ)) / (∏ k ∈ Finset.range N, (z + 1 + (k : ℂ))) := by
      have hterm (k : ℕ) : (1 + z / ((k : ℂ) + 1))⁻¹ = ((k : ℂ) + 1) / (z + 1 + (k : ℂ)) := by
        rw [show 1 + z / ((k : ℂ) + 1) = (z + 1 + (k : ℂ)) / ((k : ℂ) + 1) by
          field_simp [nat_add_one_ne_zero k]; ring, inv_div]
      rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_div_distrib,
        show (∏ k ∈ Finset.range N, ((k : ℂ) + 1)) =
          ((∏ k ∈ Finset.range N, (k + 1) : ℕ) : ℂ) by push_cast; rfl,
        Finset.prod_range_add_one_eq_factorial]
    have hcpow : (N : ℂ) ^ (z + 1) = Complex.exp (z * (Real.log N : ℂ)) * (N : ℂ) := by
      rw [Complex.cpow_add _ _ hN0, Complex.cpow_one, Complex.cpow_def_of_ne_zero hN0,
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hN_pos.le, mul_comm z _]
    have hgam_seq : Complex.GammaSeq (z + 1) N =
        (Complex.exp (z * (Real.log N : ℂ)) * (N : ℂ)) * (N.factorial : ℂ) /
          ((∏ k ∈ Finset.range N, (z + 1 + (k : ℂ))) * (z + 1 + (N : ℂ))) := by
      rw [Complex.GammaSeq, hcpow, Finset.prod_range_succ]
    have hden1 : (∏ k ∈ Finset.range N, (z + 1 + (k : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ hz k (by push_cast; linear_combination h0)
    have hden2 : z + 1 + (N : ℂ) ≠ 0 := fun h0 ↦ hz N (by push_cast; linear_combination h0)
    rw [Finset.prod_mul_distrib, hfrac_part, hexp_part, hgam_seq, Complex.ofReal_sub, mul_sub,
      Complex.exp_sub]
    field_simp [hN0, hden1, hden2, Complex.exp_ne_zero _]
  have h1 :
      Tendsto (fun N : ℕ ↦ Complex.exp (z * (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have hcomp := Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := z)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_harmonic_sub_log))
    rw [mul_comm z _] at hcomp; exact hcomp
  have h2 : Tendsto (fun N : ℕ ↦ (z + 1 + (N : ℂ)) / (N : ℂ)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun N : ℕ ↦ (1 : ℂ) + (z + 1) / (N : ℂ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).congr fun N ↦ by
          rw [norm_div, Complex.norm_natCast]
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]; ring
  have hlim := (h1.mul h2).mul (Complex.GammaSeq_tendsto_Gamma (z + 1))
  rw [mul_one] at hlim
  exact hlim.congr' heq.symm

/-- **Weierstrass product for $\Gamma(z)$** on $\mathbb{C} \setminus \mathbb{Z}_{\le 0}$. -/
theorem gamma_weierstrass {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    HasProd (fun k : ℕ ↦ (1 + z / ((k : ℂ) + 1))⁻¹ * Complex.exp (z / ((k : ℂ) + 1)))
      (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) * z * Complex.Gamma z) := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  simpa only [Complex.Gamma_add_one z hz0, mul_assoc] using
    gamma_add_one_weierstrass fun m hm ↦ hz (m + 1) hm

/-- **Explicit Weierstrass product equality for $\Gamma(z)$** on
$\mathbb{C} \setminus \mathbb{Z}_{\le 0}$. -/
theorem gamma_eq_weierstrass_tprod {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.Gamma z =
      Complex.exp (-((Real.eulerMascheroniConstant : ℂ) * z)) / z *
        ∏' k : ℕ, ((1 + z / ((k : ℂ) + 1))⁻¹ * Complex.exp (z / ((k : ℂ) + 1))) := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  rw [(gamma_weierstrass hz).tprod_eq, Complex.exp_neg]
  field_simp [hz0, Complex.exp_ne_zero _]

/-- **Type-1 product** ($k \ge 1$ shifted form): if $a_\ell, b_\ell \notin \mathbb{Z}_{< 0}$
and $\sum_{\ell} a_\ell = \sum_{\ell} b_\ell$, then
$\prod_{k=1}^{\infty} \frac{\prod_\ell (k + a_\ell)}{\prod_\ell (k + b_\ell)} =
\frac{\prod_\ell \Gamma(b_\ell + 1)}{\prod_\ell \Gamma(a_\ell + 1)}$. -/
theorem type1_product_alt {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    HasProd (fun k : ℕ ↦ (∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l)))
      ((∏ l, Complex.Gamma (b l + 1)) / (∏ l, Complex.Gamma (a l + 1))) := by
  have ha_prod :
      HasProd (fun k : ℕ ↦ ∏ l : Fin i,
        ((1 + a l / ((k : ℂ) + 1)) * Complex.exp (-a l / ((k : ℂ) + 1))))
        (∏ l : Fin i, (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * a l) *
          Complex.Gamma (a l + 1))⁻¹) := by
    refine hasProd_prod fun l _ ↦ ?_
    have hne : Complex.exp ((Real.eulerMascheroniConstant : ℂ) * a l) *
        Complex.Gamma (a l + 1) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero fun m hm ↦
        ha l m (by push_cast; linear_combination hm))
    refine ((gamma_add_one_weierstrass (ha l)).inv₀ hne).congr_fun fun k ↦ ?_
    rw [mul_inv, inv_inv, ← Complex.exp_neg, neg_div]
  have hb_prod :
      HasProd (fun k : ℕ ↦ ∏ l : Fin i,
        ((1 + b l / ((k : ℂ) + 1))⁻¹ * Complex.exp (b l / ((k : ℂ) + 1))))
        (∏ l : Fin i, (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * b l) *
          Complex.Gamma (b l + 1))) :=
    hasProd_prod fun l _ ↦ gamma_add_one_weierstrass (hb l)
  have hmul := ha_prod.mul hb_prod
  have hterm (k : ℕ) :
      (∏ l : Fin i, ((1 + a l / ((k : ℂ) + 1)) * Complex.exp (-a l / ((k : ℂ) + 1)))) *
        (∏ l : Fin i, ((1 + b l / ((k : ℂ) + 1))⁻¹ * Complex.exp (b l / ((k : ℂ) + 1)))) =
      (∏ l : Fin i, ((k + 1 : ℂ) + a l)) / (∏ l : Fin i, ((k + 1 : ℂ) + b l)) := by
    have hk1 := nat_add_one_ne_zero k
    have hfa (l : Fin i) : 1 + a l / ((k : ℂ) + 1) = ((k + 1 : ℂ) + a l) / ((k : ℂ) + 1) := by
      field_simp [hk1]
    have hfb (l : Fin i) : (1 + b l / ((k : ℂ) + 1))⁻¹ = ((k : ℂ) + 1) / ((k + 1 : ℂ) + b l) := by
      rw [show 1 + b l / ((k : ℂ) + 1) = ((k + 1 : ℂ) + b l) / ((k : ℂ) + 1) by
        field_simp [hk1], inv_div]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp_rw [hfa, hfb, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    have hexp_cancel :
        (∏ l : Fin i, Complex.exp (-a l / ((k : ℂ) + 1))) *
          (∏ l : Fin i, Complex.exp (b l / ((k : ℂ) + 1))) = 1 := by
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, ← Finset.sum_add_distrib]
      convert Complex.exp_zero
      simp_rw [← add_div, neg_add_eq_sub, ← Finset.sum_div, Finset.sum_sub_distrib, hsum,
        sub_self, zero_div]
    rw [mul_mul_mul_comm, hexp_cancel, mul_one, div_mul_div_cancel₀ (pow_ne_zero i hk1)]
  have hrhs :
      (∏ l : Fin i, (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * a l) *
          Complex.Gamma (a l + 1))⁻¹) *
        (∏ l : Fin i, (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * b l) *
          Complex.Gamma (b l + 1))) =
      (∏ l : Fin i, Complex.Gamma (b l + 1)) / (∏ l : Fin i, Complex.Gamma (a l + 1)) := by
    simp_rw [mul_inv, ← Complex.exp_neg, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hexp_rhs :
        (∏ l : Fin i, Complex.exp (-((Real.eulerMascheroniConstant : ℂ) * a l))) *
          (∏ l : Fin i, Complex.exp ((Real.eulerMascheroniConstant : ℂ) * b l)) = 1 := by
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, ← Finset.sum_add_distrib]
      convert Complex.exp_zero
      simp_rw [← mul_neg, ← mul_add, ← Finset.mul_sum, neg_add_eq_sub, Finset.sum_sub_distrib,
        hsum, sub_self, mul_zero]
    rw [mul_mul_mul_comm, hexp_rhs, one_mul, inv_mul_eq_div]
  rw [hrhs] at hmul
  exact hmul.congr_fun fun k ↦ (hterm k).symm

/-- `tprod` form of `type1_product_alt`. -/
theorem type1_product_alt_tprod {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ, (∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l)) =
      (∏ l, Complex.Gamma (b l + 1)) / (∏ l, Complex.Gamma (a l + 1)) :=
  (type1_product_alt ha hb hsum).tprod_eq

/-- Real specialization of `type1_product_alt`. -/
theorem type1_product_alt_real {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    HasProd (fun k : ℕ ↦ (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l)))
      ((∏ l, Real.Gamma (b l + 1)) / (∏ l, Real.Gamma (a l + 1))) := by
  have hC := type1_product_alt
    (ofReal_ne_neg_nat_add_one ha) (ofReal_ne_neg_nat_add_one hb) (by exact_mod_cast hsum)
  refine hasProd_of_ofReal ?_
  convert hC using 1
  · ext k; push_cast; rfl
  · push_cast; simp [← Complex.Gamma_ofReal]

/-- `tprod` form of `type1_product_alt_real`. -/
theorem type1_product_alt_real_tprod {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ, (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l)) =
      (∏ l, Real.Gamma (b l + 1)) / (∏ l, Real.Gamma (a l + 1)) :=
  (type1_product_alt_real ha hb hsum).tprod_eq

/-- **Type-1 product** ($k \ge 0$ form): if $a_\ell, b_\ell \notin \mathbb{Z}_{\le 0}$ and
$\sum_{\ell} a_\ell = \sum_{\ell} b_\ell$, then
$\prod_{k=0}^{\infty} \frac{\prod_\ell (k + a_\ell)}{\prod_\ell (k + b_\ell)} =
\frac{\prod_\ell \Gamma(b_\ell)}{\prod_\ell \Gamma(a_\ell)}$. -/
theorem type1_product {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -(m : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    HasProd (fun k : ℕ ↦ (∏ l, ((k : ℂ) + a l)) / (∏ l, ((k : ℂ) + b l)))
      ((∏ l, Complex.Gamma (b l)) / (∏ l, Complex.Gamma (a l))) := by
  have ha' : ∀ l (m : ℕ), a l - 1 ≠ -((m + 1 : ℕ) : ℂ) := fun l m hm ↦
    ha l m (by push_cast at hm; linear_combination hm)
  have hb' : ∀ l (m : ℕ), b l - 1 ≠ -((m + 1 : ℕ) : ℂ) := fun l m hm ↦
    hb l m (by push_cast at hm; linear_combination hm)
  have hsum' : ∑ l, (a l - 1) = ∑ l, (b l - 1) := by simp only [Finset.sum_sub_distrib, hsum]
  convert type1_product_alt ha' hb' hsum' using 1
  · ext k; congr 1 <;> refine Finset.prod_congr rfl fun l _ ↦ by ring
  · simp [sub_add_cancel]

/-- `tprod` form of `type1_product`. -/
theorem type1_product_tprod {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -(m : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ, (∏ l, ((k : ℂ) + a l)) / (∏ l, ((k : ℂ) + b l)) =
      (∏ l, Complex.Gamma (b l)) / (∏ l, Complex.Gamma (a l)) :=
  (type1_product ha hb hsum).tprod_eq

/-- Real specialization of `type1_product`. -/
theorem type1_product_real {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -(m : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    HasProd (fun k : ℕ ↦ (∏ l, ((k : ℝ) + a l)) / (∏ l, ((k : ℝ) + b l)))
      ((∏ l, Real.Gamma (b l)) / (∏ l, Real.Gamma (a l))) := by
  have ha' : ∀ l (m : ℕ), a l - 1 ≠ -((m + 1 : ℕ) : ℝ) := fun l m hm ↦
    ha l m (by push_cast at hm; linarith)
  have hb' : ∀ l (m : ℕ), b l - 1 ≠ -((m + 1 : ℕ) : ℝ) := fun l m hm ↦
    hb l m (by push_cast at hm; linarith)
  have hsum' : ∑ l, (a l - 1) = ∑ l, (b l - 1) := by simp only [Finset.sum_sub_distrib, hsum]
  convert type1_product_alt_real ha' hb' hsum' using 1
  · ext k; congr 1 <;> refine Finset.prod_congr rfl fun l _ ↦ by ring
  · simp [sub_add_cancel]

/-- `tprod` form of `type1_product_real`. -/
theorem type1_product_real_tprod {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -(m : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -(m : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ, (∏ l, ((k : ℝ) + a l)) / (∏ l, ((k : ℝ) + b l)) =
      (∏ l, Real.Gamma (b l)) / (∏ l, Real.Gamma (a l)) :=
  (type1_product_real ha hb hsum).tprod_eq

/-- **Wallis product** $\prod_{k=1}^{\infty} \frac{(2k)^2}{(2k-1)(2k+1)} = \frac{\pi}{2}$. -/
theorem wallis_product :
    HasProd (fun k : ℕ ↦ (2 * ((k + 1 : ℝ))) ^ 2 /
      ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 1))) (Real.pi / 2) := by
  let a : Fin 2 → ℝ := ![0, 0]
  let b : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
  have ha (l : Fin 2) := ne_neg_nat_add_one_of_neg_one_lt (a l)
    (by fin_cases l <;> dsimp [a] <;> norm_num)
  have hb (l : Fin 2) := ne_neg_nat_add_one_of_neg_one_lt (b l)
    (by fin_cases l <;> dsimp [b] <;> norm_num)
  have hsum : ∑ l, a l = ∑ l, b l := by
    simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h := type1_product_alt_real ha hb hsum
  have hrhs : (∏ l : Fin 2, Real.Gamma (b l + 1)) / (∏ l : Fin 2, Real.Gamma (a l + 1)) =
      Real.pi / 2 := by
    simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
      Real.Gamma_one, mul_one, div_one]
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [mul_left_comm, Real.mul_self_sqrt Real.pi_pos.le]; ring
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  field_simp; ring

/-- `tprod` form of `wallis_product`. -/
theorem wallis_product_tprod :
    ∏' k : ℕ, (2 * ((k + 1 : ℝ))) ^ 2 /
      ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 1)) = Real.pi / 2 :=
  wallis_product.tprod_eq

/-- **Golden ratio Type-1 product**:
$\prod_{k=0}^{\infty} \frac{(30k + 9)(30k + 21)}{(30k + 5)(30k + 25)} =
\frac{1 + \sqrt{5}}{2}$. -/
theorem golden_ratio_product :
    HasProd (fun k : ℕ ↦ ((30 * (k : ℝ) + 9) * (30 * (k : ℝ) + 21)) /
      ((30 * (k : ℝ) + 5) * (30 * (k : ℝ) + 25))) ((1 + Real.sqrt 5) / 2) := by
  let a : Fin 2 → ℝ := ![3 / 10, 7 / 10]
  let b : Fin 2 → ℝ := ![1 / 6, 5 / 6]
  have ha (l : Fin 2) := ne_neg_nat_of_pos (a l) (by fin_cases l <;> dsimp [a] <;> norm_num)
  have hb (l : Fin 2) := ne_neg_nat_of_pos (b l) (by fin_cases l <;> dsimp [b] <;> norm_num)
  have hsum : ∑ l, a l = ∑ l, b l := by
    simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h := type1_product_real ha hb hsum
  have hrhs : (∏ l : Fin 2, Real.Gamma (b l)) / (∏ l : Fin 2, Real.Gamma (a l)) =
      (1 + Real.sqrt 5) / 2 := by
    simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (5 / 6 : ℝ) = 1 - 1 / 6 by norm_num, show (7 / 10 : ℝ) = 1 - 3 / 10 by norm_num,
      Real.Gamma_mul_Gamma_one_sub (1 / 6), Real.Gamma_mul_Gamma_one_sub (3 / 10),
      show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six,
      show Real.pi * (3 / 10 : ℝ) = Real.pi / 2 - Real.pi / 5 by ring,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_five]
    have hsq : 0 < 1 + Real.sqrt 5 := by linarith [Real.sqrt_nonneg 5]
    field_simp [Real.pi_ne_zero, hsq.ne']; ring
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp; ring

/-- `tprod` form of `golden_ratio_product`. -/
theorem golden_ratio_product_tprod :
    ∏' k : ℕ, ((30 * (k : ℝ) + 9) * (30 * (k : ℝ) + 21)) /
      ((30 * (k : ℝ) + 5) * (30 * (k : ℝ) + 25)) = (1 + Real.sqrt 5) / 2 :=
  golden_ratio_product.tprod_eq

/-- The $m$-fold nested radical $\sqrt{2 + \sqrt{2 + \cdots}}$, with base value $0$ at $m = 0$. -/
@[expose] noncomputable def nestedRadical : ℕ → ℝ
  | 0 => 0
  | m + 1 => Real.sqrt (2 + nestedRadical m)

/-- Base value `nestedRadical 0 = 0`. -/
@[simp]
theorem nestedRadical_zero : nestedRadical 0 = 0 := rfl

/-- Recurrence `nestedRadical (m + 1) = Real.sqrt (2 + nestedRadical m)`. -/
@[simp]
theorem nestedRadical_succ (m : ℕ) :
    nestedRadical (m + 1) = Real.sqrt (2 + nestedRadical m) := rfl

/-- Closed form for `nestedRadical m` for every `m ≥ 1`:
`nestedRadical m = 2 * Real.cos (Real.pi / 2 ^ (m + 1))`. -/
theorem nestedRadical_eq_two_mul_cos (m : ℕ) (hm : 1 ≤ m) :
    nestedRadical m = 2 * Real.cos (Real.pi / 2 ^ (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [nestedRadical_succ, nestedRadical_zero, add_zero,
      show (1 : ℕ) + 1 = 2 by rfl, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.cos_pi_div_four]; ring
  | succ n hn ih =>
    rw [nestedRadical_succ, ih]
    have hangle : Real.pi / 2 ^ (n + 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      refine ⟨by linarith [Real.pi_pos,
        div_nonneg Real.pi_pos.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 2))], ?_⟩
      rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n + 2)
    have hcos_nonneg : 0 ≤ 2 * Real.cos (Real.pi / 2 ^ (n + 2)) :=
      mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc hangle)
    have hsq : (2 * Real.cos (Real.pi / 2 ^ (n + 2))) ^ 2 =
        2 + 2 * Real.cos (Real.pi / 2 ^ (n + 1)) := by
      have h2 := Real.cos_two_mul (Real.pi / 2 ^ (n + 2))
      rw [show 2 * (Real.pi / 2 ^ (n + 2)) = Real.pi / 2 ^ (n + 1) by rw [pow_succ]; ring] at h2
      linarith
    rw [← hsq, Real.sqrt_sq hcos_nonneg]

/-- **Nested radical Type-1 product**: for every $m \ge 1$,
$\prod_{k=0}^{\infty} \frac{(2^{m+1}k + 2)(2^{m+1}k + 2^{m+1} - 2)}
{(2^{m+1}k + 1)(2^{m+1}k + 2^{m+1} - 1)} = \mathrm{nestedRadical}(m)$. -/
theorem nested_radical_product {m : ℕ} (hm : 1 ≤ m) :
    HasProd (fun k : ℕ ↦
      ((2 ^ (m + 1) * (k : ℝ) + 2) * (2 ^ (m + 1) * (k : ℝ) + 2 ^ (m + 1) - 2)) /
        ((2 ^ (m + 1) * (k : ℝ) + 1) * (2 ^ (m + 1) * (k : ℝ) + 2 ^ (m + 1) - 1)))
      (nestedRadical m) := by
  let a : Fin 2 → ℝ := ![1 / (2 : ℝ) ^ m, 1 - 1 / (2 : ℝ) ^ m]
  let b : Fin 2 → ℝ := ![1 / (2 : ℝ) ^ (m + 1), 1 - 1 / (2 : ℝ) ^ (m + 1)]
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have h2m1 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; linarith
  have ha_pos (l : Fin 2) : 0 < a l := by
    fin_cases l <;> dsimp [a] <;> [positivity;
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2m]]
  have hb_pos (l : Fin 2) : 0 < b l := by
    fin_cases l <;> dsimp [b] <;> [positivity;
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h2m1]]
  have hsum : ∑ l, a l = ∑ l, b l := by
    simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h := type1_product_real (fun l ↦ ne_neg_nat_of_pos (a l) (ha_pos l))
    (fun l ↦ ne_neg_nat_of_pos (b l) (hb_pos l)) hsum
  have hrhs :
      (∏ l : Fin 2, Real.Gamma (b l)) / (∏ l : Fin 2, Real.Gamma (a l)) = nestedRadical m := by
    simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.Gamma_mul_Gamma_one_sub (1 / (2 : ℝ) ^ (m + 1)),
      Real.Gamma_mul_Gamma_one_sub (1 / (2 : ℝ) ^ m)]
    have hmul_pi1 : Real.pi * (1 / (2 : ℝ) ^ (m + 1)) = Real.pi / 2 ^ (m + 1) := by ring
    have hmul_pi0 : Real.pi * (1 / (2 : ℝ) ^ m) = 2 * (Real.pi / 2 ^ (m + 1)) := by
      rw [pow_succ]; ring
    rw [hmul_pi1, hmul_pi0, Real.sin_two_mul]
    have hsin1_pos : 0 < Real.sin (Real.pi / 2 ^ (m + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, h2m1]))
    have hsin0_pos : 0 < Real.sin (2 * (Real.pi / 2 ^ (m + 1))) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        rw [← hmul_pi0, mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, h2m])
    rw [nestedRadical_eq_two_mul_cos m hm]
    field_simp [Real.pi_ne_zero, hsin1_pos.ne', hsin0_pos.ne']
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pow_succ]; field_simp; ring

/-- `tprod` form of `nested_radical_product`. -/
theorem nested_radical_product_tprod {m : ℕ} (hm : 1 ≤ m) :
    ∏' k : ℕ,
      ((2 ^ (m + 1) * (k : ℝ) + 2) * (2 ^ (m + 1) * (k : ℝ) + 2 ^ (m + 1) - 2)) /
        ((2 ^ (m + 1) * (k : ℝ) + 1) * (2 ^ (m + 1) * (k : ℝ) + 2 ^ (m + 1) - 1)) =
      nestedRadical m :=
  (nested_radical_product hm).tprod_eq

/-- **Rational Type-1 product**: for positive integers $p, q$,
$\prod_{k=1}^{\infty} \frac{(k + 1)(qk + p - q)}{k(qk + p)} = \frac{p}{q}$. -/
theorem rational_pq_product {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    HasProd (fun k : ℕ ↦
      (((k + 1 : ℝ) + 1) * ((q : ℝ) * (k + 1) + p - q)) /
        ((k + 1 : ℝ) * ((q : ℝ) * (k + 1) + p))) ((p : ℝ) / q) := by
  let a : Fin 2 → ℝ := ![1, ((p : ℝ) - q) / q]
  let b : Fin 2 → ℝ := ![0, (p : ℝ) / q]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have ha (l : Fin 2) := ne_neg_nat_add_one_of_neg_one_lt (a l)
    (by fin_cases l <;> dsimp [a] <;> [norm_num; (rw [lt_div_iff₀ hq_pos]; linarith)])
  have hb (l : Fin 2) := ne_neg_nat_add_one_of_neg_one_lt (b l)
    (by fin_cases l <;> dsimp [b] <;> [norm_num; linarith [div_pos hp_pos hq_pos]])
  have hsum : ∑ l, a l = ∑ l, b l := by
    simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hq_pos.ne']; ring
  have h := type1_product_alt_real ha hb hsum
  have hrhs :
      (∏ l : Fin 2, Real.Gamma (b l + 1)) / (∏ l : Fin 2, Real.Gamma (a l + 1)) =
        (p : ℝ) / q := by
    simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
      Real.Gamma_one, one_mul]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, one_mul,
      show ((p : ℝ) - q) / q + 1 = (p : ℝ) / q by field_simp [hq_pos.ne']; ring,
      Real.Gamma_add_one (div_pos hp_pos hq_pos).ne']
    field_simp [(Real.Gamma_pos_of_pos (div_pos hp_pos hq_pos)).ne']
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  field_simp; ring

/-- `tprod` form of `rational_pq_product`. -/
theorem rational_pq_product_tprod {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∏' k : ℕ,
      (((k + 1 : ℝ) + 1) * ((q : ℝ) * (k + 1) + p - q)) /
        ((k + 1 : ℝ) * ((q : ℝ) * (k + 1) + p)) = (p : ℝ) / q :=
  (rational_pq_product hp hq).tprod_eq

/-! ### Section 3: Barnes $G$-function, constants, and Type-2 products -/

private lemma norm_log_one_add_sub_two_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ 2 * ‖w‖ ^ 3 / 3 := by
  have hlt := Complex.norm_log_sub_logTaylor_le 2 (lt_of_le_of_lt hw (by norm_num))
  have hT : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
    rw [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp [sub_eq_add_neg]; ring
  rw [hT] at hlt; norm_num at hlt
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  exact hlt.trans <| (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinv (by positivity)) (by norm_num)).trans_eq (by ring)

private lemma multipliable_barnesFactor (z : ℂ) :
    Multipliable (fun k : ℕ ↦ AutomorphicForm.barnesFactor k z) := by
  let f : ℕ → ℂ := fun k ↦ AutomorphicForm.barnesFactor k z - 1
  have hs : Summable (fun k : ℕ ↦ ‖f k‖) := by
    have hbase : Summable (fun k : ℕ ↦ 4 * ‖z‖ ^ 3 / ((k : ℝ) + 1) ^ 2) := by
      simpa only [mul_one_div] using summable_inv_nat_add_one_sq.mul_left (4 * ‖z‖ ^ 3)
    refine hbase.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop (⌈max (2 * ‖z‖) (2 * ‖z‖ ^ 3)⌉₊ + 1)] with k hk
    have hk_ge : max (2 * ‖z‖) (2 * ‖z‖ ^ 3) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hm_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set w : ℂ := z / ((k : ℂ) + 1) with hw_def
    have hw_le : ‖w‖ ≤ 1 / 2 := by
      rw [hw_def, norm_div, norm_nat_add_one, div_le_iff₀ hm_pos]
      linarith [le_max_left (2 * ‖z‖) (2 * ‖z‖ ^ 3)]
    have hlog_bd : ‖Complex.log (1 + w) - w + w ^ 2 / 2‖ ≤ 2 * ‖w‖ ^ 3 := by
      rw [show Complex.log (1 + w) - w + w ^ 2 / 2 =
        Complex.log (1 + w) - (w - w ^ 2 / 2) by ring]
      exact (norm_log_one_add_sub_two_le hw_le).trans (by linarith [pow_nonneg (norm_nonneg w) 3])
    set E : ℂ := ((k : ℂ) + 1) * (Complex.log (1 + w) - w + w ^ 2 / 2)
    have hE_le : ‖E‖ ≤ 2 * ‖z‖ ^ 3 / ((k : ℝ) + 1) ^ 2 := by
      have hw3 : ‖w‖ ^ 3 = ‖z‖ ^ 3 / ((k : ℝ) + 1) ^ 3 := by
        rw [hw_def, norm_div, norm_nat_add_one, div_pow]
      dsimp only [E]; rw [norm_mul, norm_nat_add_one]
      refine (mul_le_mul_of_nonneg_left hlog_bd hm_pos.le).trans_eq ?_
      rw [hw3]; field_simp [hm_pos.ne']
    have hE_le1 : ‖E‖ ≤ 1 := hE_le.trans <| (div_le_one (by positivity)).mpr <| by
      have hm1 : 1 ≤ (k : ℝ) + 1 := by linarith
      have hkz : 2 * ‖z‖ ^ 3 ≤ (k : ℝ) + 1 := by linarith [le_max_right (2 * ‖z‖) (2 * ‖z‖ ^ 3)]
      nlinarith [pow_nonneg (norm_nonneg z) 3]
    have hf_eq : f k = Complex.exp E - 1 := by
      dsimp only [f, E]; rw [AutomorphicForm.barnesFactor_def]
      have hpow : (1 + w) ^ (k + 1) = Complex.exp (((k : ℂ) + 1) * Complex.log (1 + w)) := by
        rw [show ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℂ)) by push_cast; rfl,
          Complex.exp_nat_mul, Complex.exp_log (one_add_ne_zero_of_norm_le hw_le)]
      rw [← hw_def, hpow, ← Complex.exp_add]; congr 2
      have hmC := nat_add_one_ne_zero k
      rw [hw_def]; field_simp [hmC]; ring
    rw [Real.norm_eq_abs, abs_norm, hf_eq]
    exact (Complex.norm_exp_sub_one_le hE_le1).trans <|
      (mul_le_mul_of_nonneg_left hE_le (by norm_num)).trans_eq (by ring)
  simpa only [f, add_sub_cancel] using multipliable_one_add_of_summable hs

private noncomputable def barnesPrefactor (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (z / 2) *
    Complex.exp (-z / 2 - (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * z ^ 2)

private lemma two_mul_pi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma barnesPrefactor_ne_zero (z : ℂ) : barnesPrefactor z ≠ 0 := by
  dsimp only [barnesPrefactor]
  rw [Complex.cpow_def_of_ne_zero two_mul_pi_ne_zero]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

private lemma prod_barnesPrefactor_eq {i : ℕ} {a b : Fin i → ℂ}
    (hsum1 : ∑ l, a l = ∑ l, b l) (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    (∏ l : Fin i, barnesPrefactor (a l)) = ∏ l : Fin i, barnesPrefactor (b l) := by
  have hcpow (c : Fin i → ℂ) : ∏ l : Fin i, (2 * (Real.pi : ℂ)) ^ (c l / 2) =
      Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * ((∑ l, c l) / 2)) := by
    simp_rw [Complex.cpow_def_of_ne_zero two_mul_pi_ne_zero, ← Complex.exp_sum,
      ← Finset.mul_sum, ← Finset.sum_div]
  have hexp (c : Fin i → ℂ) :
      ∏ l : Fin i, Complex.exp (-c l / 2 -
          (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * c l ^ 2) =
        Complex.exp (-(∑ l, c l) / 2 -
          (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * ∑ l, c l ^ 2) := by
    rw [← Complex.exp_sum]; congr 1
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [barnesPrefactor, Finset.prod_mul_distrib, hcpow, hexp, hsum1, hsum2]

/-- **Weierstrass product for the Barnes $G$-function** $G(z + 1)$. -/
theorem barnesG_weierstrass (z : ℂ) :
    HasProd (fun k : ℕ ↦ AutomorphicForm.barnesFactor k z)
      (AutomorphicForm.barnesG (z + 1) /
        ((2 * (Real.pi : ℂ)) ^ (z / 2) *
          Complex.exp (-z / 2 -
            (((Real.eulerMascheroniConstant + 1) / 2 : ℝ) : ℂ) * z ^ 2))) := by
  change HasProd (fun k : ℕ ↦ AutomorphicForm.barnesFactor k z)
    (AutomorphicForm.barnesG (z + 1) / barnesPrefactor z)
  have hdef : AutomorphicForm.barnesG (z + 1) =
      barnesPrefactor z * ∏' k : ℕ, AutomorphicForm.barnesFactor k z := by
    rw [AutomorphicForm.barnesG_def, add_sub_cancel_right, AutomorphicForm.barnesGPlusOne_def]
    rfl
  rw [hdef, mul_div_cancel_left₀ _ (barnesPrefactor_ne_zero z)]
  exact (multipliable_barnesFactor z).hasProd

/-- Explicit Weierstrass formula matching the paper normalization for $G(z + 1)$. -/
theorem barnesG_eq_weierstrass_tprod (z : ℂ) :
    AutomorphicForm.barnesG (z + 1) =
      (2 * (Real.pi : ℂ)) ^ (z / 2) *
        Complex.exp (-((z + z ^ 2 * (1 + (Real.eulerMascheroniConstant : ℂ))) / 2)) *
        ∏' k : ℕ, ((1 + z / ((k : ℂ) + 1)) ^ (k + 1) *
          Complex.exp (z ^ 2 / (2 * ((k : ℂ) + 1)) - z)) := by
  rw [AutomorphicForm.barnesG_def, add_sub_cancel_right, AutomorphicForm.barnesGPlusOne_def]
  congr 1
  · congr 2; push_cast; ring
  · exact tprod_congr fun k ↦ by rw [AutomorphicForm.barnesFactor_def]; congr 2; ring

private lemma joinedIn_segment_compl {S : Set ℂ} {a b : ℂ}
    (h : ∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ∈ S) : JoinedIn S a b :=
  ⟨Path.mk ⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩
    (by simp) (by simp), h⟩

/-- **Functional equation for the complex Barnes $G$-function**:
$G(u + 1) = \Gamma(u)\, G(u)$ for all $u \neq 0$. -/
theorem barnesG_add_one {u : ℂ} (hu : u ≠ 0) :
    AutomorphicForm.barnesG (u + 1) = Complex.Gamma u * AutomorphicForm.barnesG u := by
  by_cases hneg : ∃ m : ℕ, u = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hneg
    rcases m with _ | m
    · simp at hu
    · have h1 : AutomorphicForm.barnesG (-(m : ℂ)) = 0 :=
        (AutomorphicForm.barnesG_eq_zero_iff _).mpr ⟨m, rfl⟩
      have h2 : AutomorphicForm.barnesG (-((m + 1 : ℕ) : ℂ)) = 0 :=
        (AutomorphicForm.barnesG_eq_zero_iff _).mpr ⟨m + 1, rfl⟩
      rw [show -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) by push_cast; ring, h1, h2, mul_zero]
  · push Not at hneg
    let S : Set ℂ := {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)}
    have hS_open : IsOpen S := by
      have heq : S = {z : ℂ | ∀ m : ℕ, z + m ≠ 0} := by
        dsimp only [S]; ext z; simp only [Set.mem_ofPred_eq, ne_eq, add_eq_zero_iff_eq_neg]
      rw [heq]; exact Complex.isOpen_forall_add_natCast_ne_zero
    have hS_path : IsPathConnected S := by
      have hre_pos {w : ℂ} (hw : 0 < w.re) : w ∈ S := fun m hm ↦ by
        have h := congrArg Complex.re hm; simp at h; linarith [Nat.cast_nonneg (α := ℝ) m]
      have him_ne {w : ℂ} (hw : w.im ≠ 0) : w ∈ S := fun m hm ↦ hw (by rw [hm]; simp)
      refine ⟨1, hre_pos (by simp), fun z hz ↦ ?_⟩
      by_cases hzim : z.im = 0
      · have h1 := joinedIn_segment_compl (a := (1 : ℂ)) (b := 1 + Complex.I)
          fun _ ↦ hre_pos (by simp)
        have h2 := joinedIn_segment_compl (a := 1 + Complex.I) (b := z + Complex.I)
          fun _ ↦ him_ne (by simp [hzim])
        have h3 : JoinedIn S (z + Complex.I) z := joinedIn_segment_compl fun t ↦ by
          rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
          · simpa [ht1] using hz
          · exact him_ne (by simp [hzim]; linarith)
        exact (h1.trans h2).trans h3
      · have h1 := joinedIn_segment_compl (a := (1 : ℂ)) (b := 1 + (z.im : ℂ) * Complex.I)
          fun _ ↦ hre_pos (by simp)
        have h2 := joinedIn_segment_compl (a := 1 + (z.im : ℂ) * Complex.I) (b := z)
          fun _ ↦ him_ne (by simp [Complex.add_im, Complex.mul_im]; ring_nf; exact hzim)
        exact h1.trans h2
    have hf_an : AnalyticOnNhd ℂ (fun z ↦ AutomorphicForm.barnesG (z + 1)) S :=
      ((AutomorphicForm.differentiable_barnesG.comp
        (differentiable_id.add_const 1)).differentiableOn.analyticOnNhd isOpen_univ).mono
        (Set.subset_univ _)
    have hg_an : AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma z * AutomorphicForm.barnesG z) S :=
      AnalyticOnNhd.mul
        (DifferentiableOn.analyticOnNhd
          (fun z hz ↦ (Complex.differentiableAt_Gamma z hz).differentiableWithinAt) hS_open)
        ((AutomorphicForm.differentiable_barnesG.differentiableOn.analyticOnNhd
          isOpen_univ).mono (Set.subset_univ _))
    let v : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
    have hv_lim : Tendsto (fun n ↦ (v n : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h ↦ ?_⟩
      · have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hreal : Tendsto v atTop (𝓝 1) := by
          simpa only [v, add_zero] using tendsto_const_nhds.add hinv
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      · have hr := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re, v] at hr
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
        AutomorphicForm.barnesG (z + 1) = Complex.Gamma z * AutomorphicForm.barnesG z := by
      refine hv_lim.frequently (Eventually.of_forall fun n ↦ ?_).frequently
      have hvn : (v n : ℝ) ≠ 0 := by dsimp [v]; positivity
      simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
        Real.ofReal_barnesG, ← Complex.Gamma_ofReal] using
        congrArg (fun r : ℝ ↦ (r : ℂ)) (Real.barnesG_add_one hvn)
    exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hS_path.isConnected.isPreconnected
      (fun m hm ↦ by
        have h := congrArg Complex.re hm; simp at h; linarith [Nat.cast_nonneg (α := ℝ) m])
      hfreq hneg

/-- Functional equation for `Real.barnesG`: $G(x + 1) = \Gamma(x)\, G(x)$ for $x \neq 0$. -/
theorem barnesG_add_one_real {x : ℝ} (hx : x ≠ 0) :
    Real.barnesG (x + 1) = Real.Gamma x * Real.barnesG x :=
  Real.barnesG_add_one hx

/-- Infinite series evaluation of Catalan's constant:
$\mathrm{Im}\,\mathrm{Li}_2(i) = \sum_{k=0}^{\infty} (-1)^k / (2k + 1)^2$. -/
theorem catalanConstant_eq_tsum :
    (TauCeti.Polylog.polylog 2 Complex.I).im =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2 :=
  TauCeti.Polylog.polylog_two_I_im

/-- `HasSum` series evaluation for Catalan's constant $\mathrm{Im}\,\mathrm{Li}_2(i)$. -/
theorem hasSum_catalanConstant :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2)
      (TauCeti.Polylog.polylog 2 Complex.I).im := by
  rw [catalanConstant_eq_tsum]
  refine Summable.hasSum ?_
  have hs : Summable (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    exact hbase.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by gcongr; linarith)
  refine hs.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

/-- Exact formula for Glaisher--Kinkelin's constant:
$A = \exp(\frac{1}{12} - \mathrm{Re}\,\zeta'(-1))$. -/
theorem glaisherKinkelinConstant_eq :
    Real.glaisherKinkelinConstant = Real.exp (1 / 12 - (deriv riemannZeta (-1 : ℂ)).re) :=
  Real.glaisherKinkelinConstant_def

/-- **Type-2 product**: if $a_\ell, b_\ell \notin \mathbb{Z}_{< 0}$, $\sum_\ell a_\ell =
\sum_\ell b_\ell$, and $\sum_\ell a_\ell^2 = \sum_\ell b_\ell^2$, then
$\prod_{k=1}^{\infty} \left(\frac{\prod_\ell (k + a_\ell)}{\prod_\ell (k + b_\ell)}\right)^k =
\frac{\prod_\ell G(a_\ell + 1)}{\prod_\ell G(b_\ell + 1)}$. -/
theorem type2_product {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum1 : ∑ l, a l = ∑ l, b l)
    (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    HasProd
      (fun k : ℕ ↦ ((∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))) ^ (k + 1))
      ((∏ l, AutomorphicForm.barnesG (a l + 1)) / (∏ l, AutomorphicForm.barnesG (b l + 1))) := by
  have hG_ne {c : Fin i → ℂ} (hc : ∀ l (m : ℕ), c l ≠ -((m + 1 : ℕ) : ℂ)) (l : Fin i) :
      AutomorphicForm.barnesG (c l + 1) ≠ 0 := fun h0 ↦ by
    obtain ⟨n, hn⟩ := (AutomorphicForm.barnesG_eq_zero_iff (c l + 1)).mp h0
    exact hc l n (by push_cast; linear_combination hn)
  have hb_prod :
      HasProd (fun k : ℕ ↦ ∏ l : Fin i, AutomorphicForm.barnesFactor k (b l))
        (∏ l : Fin i, (AutomorphicForm.barnesG (b l + 1) / barnesPrefactor (b l))) :=
    hasProd_prod fun l _ ↦ barnesG_weierstrass (b l)
  have ha_prod :
      HasProd (fun k : ℕ ↦ ∏ l : Fin i, (AutomorphicForm.barnesFactor k (a l))⁻¹)
        (∏ l : Fin i, (AutomorphicForm.barnesG (a l + 1) / barnesPrefactor (a l))⁻¹) :=
    hasProd_prod fun l _ ↦
      (barnesG_weierstrass (a l)).inv₀ (div_ne_zero (hG_ne ha l) (barnesPrefactor_ne_zero _))
  have hmul := hb_prod.mul ha_prod
  have hterm (k : ℕ) :
      (∏ l : Fin i, AutomorphicForm.barnesFactor k (b l)) *
        (∏ l : Fin i, (AutomorphicForm.barnesFactor k (a l))⁻¹) =
      ((∏ l, ((k + 1 : ℂ) + b l)) / (∏ l, ((k + 1 : ℂ) + a l))) ^ (k + 1) := by
    have hk1 := nat_add_one_ne_zero k
    have hfb (l : Fin i) : 1 + b l / ((k : ℂ) + 1) = ((k + 1 : ℂ) + b l) / ((k : ℂ) + 1) := by
      field_simp [hk1]
    have hfa (l : Fin i) : (1 + a l / ((k : ℂ) + 1))⁻¹ = ((k : ℂ) + 1) / ((k + 1 : ℂ) + a l) := by
      rw [show 1 + a l / ((k : ℂ) + 1) = ((k + 1 : ℂ) + a l) / ((k : ℂ) + 1) by
        field_simp [hk1], inv_div]
    simp_rw [AutomorphicForm.barnesFactor_def, mul_inv, ← inv_pow, ← Complex.exp_neg, hfb, hfa,
      Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_fin]
    have hexp_cancel :
        (∏ l : Fin i, Complex.exp (-b l + (b l) ^ 2 / (2 * ((k : ℂ) + 1)))) *
          (∏ l : Fin i, Complex.exp (-(-a l + (a l) ^ 2 / (2 * ((k : ℂ) + 1))))) = 1 := by
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, ← Finset.sum_add_distrib]
      convert Complex.exp_zero
      simp_rw [show ∀ l : Fin i, (-b l + (b l) ^ 2 / (2 * ((k : ℂ) + 1))) +
          -(-a l + (a l) ^ 2 / (2 * ((k : ℂ) + 1))) =
          (a l - b l) + ((b l) ^ 2 - (a l) ^ 2) / (2 * ((k : ℂ) + 1)) by intro l; ring,
        Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        hsum1, hsum2, sub_self, zero_div, add_zero]
    rw [mul_mul_mul_comm, hexp_cancel, mul_one]
    simp_rw [div_pow]
    rw [div_mul_div_cancel₀ (pow_ne_zero (k + 1) (pow_ne_zero i hk1)), ← div_pow]
  have hrhs :
      (∏ l : Fin i, (AutomorphicForm.barnesG (b l + 1) / barnesPrefactor (b l))) *
        (∏ l : Fin i, (AutomorphicForm.barnesG (a l + 1) / barnesPrefactor (a l))⁻¹) =
      (∏ l : Fin i, AutomorphicForm.barnesG (b l + 1)) /
        (∏ l : Fin i, AutomorphicForm.barnesG (a l + 1)) := by
    simp_rw [inv_div, Finset.prod_div_distrib]
    have hp_ne : (∏ l : Fin i, barnesPrefactor (a l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ barnesPrefactor_ne_zero (a l)
    rw [← prod_barnesPrefactor_eq hsum1 hsum2, div_mul_div_cancel₀ hp_ne]
  rw [hrhs] at hmul
  have hswap := hmul.congr_fun fun k ↦ (hterm k).symm
  have hne : (∏ l : Fin i, AutomorphicForm.barnesG (b l + 1)) /
      (∏ l : Fin i, AutomorphicForm.barnesG (a l + 1)) ≠ 0 :=
    div_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hG_ne hb l)
      (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hG_ne ha l)
  simpa only [← inv_pow, inv_div] using hswap.inv₀ hne

/-- `tprod` form of `type2_product`. -/
theorem type2_product_tprod {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum1 : ∑ l, a l = ∑ l, b l) (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    ∏' k : ℕ, ((∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))) ^ (k + 1) =
      (∏ l, AutomorphicForm.barnesG (a l + 1)) / (∏ l, AutomorphicForm.barnesG (b l + 1)) :=
  (type2_product ha hb hsum1 hsum2).tprod_eq

/-- Real specialization of `type2_product`. -/
theorem type2_product_real {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum1 : ∑ l, a l = ∑ l, b l) (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    HasProd
      (fun k : ℕ ↦ ((∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))) ^ (k + 1))
      ((∏ l, Real.barnesG (a l + 1)) / (∏ l, Real.barnesG (b l + 1))) := by
  refine hasProd_of_ofReal ?_
  convert type2_product (ofReal_ne_neg_nat_add_one ha) (ofReal_ne_neg_nat_add_one hb)
    (by exact_mod_cast hsum1) (by exact_mod_cast hsum2) using 1
  · ext k; push_cast; rfl
  · push_cast; simp [Real.ofReal_barnesG]

/-- `tprod` form of `type2_product_real`. -/
theorem type2_product_real_tprod {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum1 : ∑ l, a l = ∑ l, b l) (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    ∏' k : ℕ, ((∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))) ^ (k + 1) =
      (∏ l, Real.barnesG (a l + 1)) / (∏ l, Real.barnesG (b l + 1)) :=
  (type2_product_real ha hb hsum1 hsum2).tprod_eq

private lemma type2_product_real_fin4 {a b : Fin 4 → ℝ}
    (ha : ∀ l : Fin 4, -1 < a l) (hb : ∀ l : Fin 4, -1 < b l)
    (hsum1 : a 0 + a 1 + a 2 + a 3 = b 0 + b 1 + b 2 + b 3)
    (hsum2 : (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 =
      (b 0) ^ 2 + (b 1) ^ 2 + (b 2) ^ 2 + (b 3) ^ 2) :
    HasProd
      (fun k : ℕ ↦ ((∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))) ^ (k + 1))
      ((∏ l, Real.barnesG (a l + 1)) / (∏ l, Real.barnesG (b l + 1))) :=
  type2_product_real
    (fun l ↦ ne_neg_nat_add_one_of_neg_one_lt (a l) (ha l))
    (fun l ↦ ne_neg_nat_add_one_of_neg_one_lt (b l) (hb l))
    (by simp only [Fin.sum_univ_four]; exact hsum1)
    (by simp only [Fin.sum_univ_four]; exact hsum2)

/-- **Exponential Catalan product**:
$\prod_{k=1}^{\infty} \left[\frac{(4k - 1)^3 (4k + 3)}{(4k - 3)(4k + 1)^3}\right]^k =
\exp\left(\frac{2K}{\pi}\right)$. -/
theorem exponential_catalan_product :
    HasProd (fun k : ℕ ↦
      (((4 * (k + 1 : ℝ) - 1) ^ 3 * (4 * (k + 1 : ℝ) + 3)) /
        ((4 * (k + 1 : ℝ) - 3) * (4 * (k + 1 : ℝ) + 1) ^ 3)) ^ (k + 1))
      (Real.exp (2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi)) := by
  let a : Fin 4 → ℝ := ![-1 / 4, -1 / 4, -1 / 4, 3 / 4]
  let b : Fin 4 → ℝ := ![-3 / 4, 1 / 4, 1 / 4, 1 / 4]
  have h := type2_product_real_fin4 (a := a) (b := b)
    (fun l ↦ by fin_cases l <;> dsimp [a] <;> norm_num)
    (fun l ↦ by fin_cases l <;> dsimp [b] <;> norm_num)
    (by simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
    (by simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hrhs :
      (∏ l : Fin 4, Real.barnesG (a l + 1)) / (∏ l : Fin 4, Real.barnesG (b l + 1)) =
        Real.exp (2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi) := by
    simp only [Fin.prod_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
    rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
      Real.barnesG_add_one (by norm_num), Real.barnesG_add_one (by norm_num)]
    have hG34 : Real.barnesG (3 / 4) ≠ 0 := (Real.barnesG_pos (by norm_num)).ne'
    have hG14 : Real.barnesG (1 / 4) ≠ 0 := (Real.barnesG_pos (by norm_num)).ne'
    have hGam34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGam14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hpow_eq :
        Real.barnesG (3 / 4) * Real.barnesG (3 / 4) * Real.barnesG (3 / 4) *
            (Real.Gamma (3 / 4) * Real.barnesG (3 / 4)) /
            (Real.barnesG (1 / 4) * (Real.Gamma (1 / 4) * Real.barnesG (1 / 4)) *
              (Real.Gamma (1 / 4) * Real.barnesG (1 / 4)) *
              (Real.Gamma (1 / 4) * Real.barnesG (1 / 4))) =
          (Real.Gamma (3 / 4) / Real.Gamma (1 / 4) ^ 3) *
            (Real.barnesG (3 / 4) / Real.barnesG (1 / 4)) ^ 4 := by
      field_simp [hG34, hG14, hGam34, hGam14]
    have hlog :
        Real.log ((Real.Gamma (3 / 4) / Real.Gamma (1 / 4) ^ 3) *
            (Real.barnesG (3 / 4) / Real.barnesG (1 / 4)) ^ 4) =
          2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div hGam34 (pow_ne_zero 3 hGam14), Real.log_pow, Real.log_pow,
        Real.log_barnesG_three_quarters_div_one_quarter]
      push_cast; ring
    rw [hpow_eq, ← hlog, Real.exp_log (by positivity)]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  congr 1
  simp only [Fin.prod_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp; ring

/-- `tprod` form of `exponential_catalan_product`. -/
theorem exponential_catalan_product_tprod :
    ∏' k : ℕ,
      (((4 * (k + 1 : ℝ) - 1) ^ 3 * (4 * (k + 1 : ℝ) + 3)) /
        ((4 * (k + 1 : ℝ) - 3) * (4 * (k + 1 : ℝ) + 1) ^ 3)) ^ (k + 1) =
      Real.exp (2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi) :=
  exponential_catalan_product.tprod_eq

/-- **Rational Type-2 product**:
$\prod_{k=1}^{\infty} \left[\frac{(3k + 1)(3k + 5)^2(3k + 7)}{(3k + 2)(3k + 4)^2(3k + 8)}\right]^k
= \frac{4}{5}$. -/
theorem type2_rational_product :
    HasProd (fun k : ℕ ↦
      (((3 * (k + 1 : ℝ) + 1) * (3 * (k + 1 : ℝ) + 5) ^ 2 * (3 * (k + 1 : ℝ) + 7)) /
        ((3 * (k + 1 : ℝ) + 2) * (3 * (k + 1 : ℝ) + 4) ^ 2 * (3 * (k + 1 : ℝ) + 8))) ^ (k + 1))
      (4 / 5) := by
  let a : Fin 4 → ℝ := ![1 / 3, 5 / 3, 5 / 3, 7 / 3]
  let b : Fin 4 → ℝ := ![2 / 3, 4 / 3, 4 / 3, 8 / 3]
  have h := type2_product_real_fin4 (a := a) (b := b)
    (fun l ↦ by fin_cases l <;> dsimp [a] <;> norm_num)
    (fun l ↦ by fin_cases l <;> dsimp [b] <;> norm_num)
    (by simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
    (by simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  have hrhs :
      (∏ l : Fin 4, Real.barnesG (a l + 1)) / (∏ l : Fin 4, Real.barnesG (b l + 1)) = 4 / 5 := by
    simp only [Fin.prod_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
    rw [show (11 / 3 : ℝ) = 8 / 3 + 1 by norm_num, Real.barnesG_add_one (by norm_num),
      show (10 / 3 : ℝ) = 7 / 3 + 1 by norm_num, Real.barnesG_add_one (by norm_num),
      show (8 / 3 : ℝ) = 5 / 3 + 1 by norm_num, Real.barnesG_add_one (by norm_num),
      show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, Real.barnesG_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num : (4 / 3 : ℝ) ≠ 0),
      Real.Gamma_add_one (by norm_num : (5 / 3 : ℝ) ≠ 0)]
    have hG43 : Real.barnesG (4 / 3) ≠ 0 := (Real.barnesG_pos (by norm_num)).ne'
    have hG53 : Real.barnesG (5 / 3) ≠ 0 := (Real.barnesG_pos (by norm_num)).ne'
    have hGam43 : Real.Gamma (4 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGam53 : Real.Gamma (5 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG43, hG53, hGam43, hGam53]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  congr 1
  simp only [Fin.prod_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp

/-- `tprod` form of `type2_rational_product`. -/
theorem type2_rational_product_tprod :
    ∏' k : ℕ,
      (((3 * (k + 1 : ℝ) + 1) * (3 * (k + 1 : ℝ) + 5) ^ 2 * (3 * (k + 1 : ℝ) + 7)) /
        ((3 * (k + 1 : ℝ) + 2) * (3 * (k + 1 : ℝ) + 4) ^ 2 * (3 * (k + 1 : ℝ) + 8))) ^ (k + 1) =
      4 / 5 :=
  type2_rational_product.tprod_eq

private lemma type2_block_bound {i : ℕ} {a b : Fin i → ℂ}
    (hsum1 : ∑ l, a l = ∑ l, b l) (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖((∏ l, ((n + 1 : ℂ) + a l)) / (∏ l, ((n + 1 : ℂ) + b l))) - 1‖ ≤
        C / ((n : ℝ) + 1) ^ 3 := by
  let R : ℝ := ∑ l, (‖a l‖ + ‖b l‖) + ∑ l, (‖a l‖ ^ 3 + ‖b l‖ ^ 3) + 1
  have hR_pos : 0 < R := by positivity
  let N0 : ℕ := ⌈4 * R⌉₊ + 1
  have htail : ∀ n : ℕ, N0 ≤ n →
      ‖((∏ l, ((n + 1 : ℂ) + a l)) / (∏ l, ((n + 1 : ℂ) + b l))) - 1‖ ≤
        (4 * R) / ((n : ℝ) + 1) ^ 3 := by
    intro n hn
    have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmC := nat_add_one_ne_zero n
    have hge_4R : 4 * R ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hnorm_le (c : Fin i → ℂ) (hc : ∀ l, ‖c l‖ ≤ R) (l : Fin i) :
        ‖c l / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_nat_add_one, div_le_iff₀ hm_pos]; linarith [hc l]
    have habR (l : Fin i) : ‖a l‖ + ‖b l‖ ≤ R := by
      have hs := Finset.single_le_sum (f := fun l' ↦ ‖a l'‖ + ‖b l'‖)
        (fun _ _ ↦ by positivity) (Finset.mem_univ l)
      have hs3 : 0 ≤ ∑ l', (‖a l'‖ ^ 3 + ‖b l'‖ ^ 3) := Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp only [R]; linarith
    have haR (l : Fin i) : ‖a l‖ ≤ R := by linarith [habR l, norm_nonneg (b l)]
    have hbR (l : Fin i) : ‖b l‖ ≤ R := by linarith [habR l, norm_nonneg (a l)]
    let errTerm (c : Fin i → ℂ) : ℂ :=
      ∑ l : Fin i, (Complex.log (1 + c l / ((n : ℂ) + 1)) -
        (c l / ((n : ℂ) + 1) - (c l / ((n : ℂ) + 1)) ^ 2 / 2))
    let E : ℂ := errTerm a - errTerm b
    have hblock_eq : (∏ l, ((n + 1 : ℂ) + a l)) / (∏ l, ((n + 1 : ℂ) + b l)) = Complex.exp E := by
      have hf (c : Fin i → ℂ) (l : Fin i) :
          1 + c l / ((n : ℂ) + 1) = ((n + 1 : ℂ) + c l) / ((n : ℂ) + 1) := by field_simp [hmC]
      have hdiv_pow : (∏ l, ((n + 1 : ℂ) + a l)) / (∏ l, ((n + 1 : ℂ) + b l)) =
          (∏ l, (1 + a l / ((n : ℂ) + 1))) / (∏ l, (1 + b l / ((n : ℂ) + 1))) := by
        simp_rw [hf, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
          div_div_div_cancel_right₀ (pow_ne_zero i hmC)]
      have hexp (c : Fin i → ℂ) (hc : ∀ l, ‖c l / ((n : ℂ) + 1)‖ ≤ 1 / 2) :
          ∏ l, (1 + c l / ((n : ℂ) + 1)) =
            Complex.exp (∑ l, Complex.log (1 + c l / ((n : ℂ) + 1))) := by
        rw [Complex.exp_sum]
        exact Finset.prod_congr rfl fun l _ ↦
          (Complex.exp_log (one_add_ne_zero_of_norm_le (hc l))).symm
      rw [hdiv_pow, hexp a (hnorm_le a haR), hexp b (hnorm_le b hbR), ← Complex.exp_sub]
      congr 1
      have hpoly_eq :
          ∑ l : Fin i, (a l / ((n : ℂ) + 1) - (a l / ((n : ℂ) + 1)) ^ 2 / 2) =
            ∑ l : Fin i, (b l / ((n : ℂ) + 1) - (b l / ((n : ℂ) + 1)) ^ 2 / 2) := by
        simp_rw [Finset.sum_sub_distrib, div_pow, div_div, ← Finset.sum_div, hsum1, hsum2]
      have herr (c : Fin i → ℂ) : errTerm c =
          (∑ l, Complex.log (1 + c l / ((n : ℂ) + 1))) -
            ∑ l, (c l / ((n : ℂ) + 1) - (c l / ((n : ℂ) + 1)) ^ 2 / 2) :=
        Finset.sum_sub_distrib _ _
      dsimp only [E]; rw [herr a, herr b, hpoly_eq]; ring
    have hnorm_sum (c : Fin i → ℂ) (hc : ∀ l, ‖c l / ((n : ℂ) + 1)‖ ≤ 1 / 2) :
        ‖errTerm c‖ ≤ ∑ l : Fin i, ‖c l‖ ^ 3 / ((n : ℝ) + 1) ^ 3 := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun l _ ↦ norm_log_one_add_sub_two_le (hc l)).trans
          (Finset.sum_le_sum fun l _ ↦ ?_))
      rw [norm_div, norm_nat_add_one, div_pow]
      linarith [show 0 ≤ ‖c l‖ ^ 3 / ((n : ℝ) + 1) ^ 3 by positivity]
    have hE_le : ‖E‖ ≤ 2 * R / ((n : ℝ) + 1) ^ 3 := by
      have hsum3 : (∑ l : Fin i, ‖a l‖ ^ 3 / ((n : ℝ) + 1) ^ 3) +
          (∑ l : Fin i, ‖b l‖ ^ 3 / ((n : ℝ) + 1) ^ 3) ≤ 2 * R / ((n : ℝ) + 1) ^ 3 := by
        rw [← Finset.sum_add_distrib]
        simp_rw [← add_div, ← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hs1 : 0 ≤ ∑ l', (‖a l'‖ + ‖b l'‖) := Finset.sum_nonneg fun _ _ ↦ by positivity
        dsimp only [R]; linarith
      exact (norm_sub_le _ _).trans
        ((add_le_add (hnorm_sum a (hnorm_le a haR)) (hnorm_sum b (hnorm_le b hbR))).trans hsum3)
    have hE_le1 : ‖E‖ ≤ 1 := hE_le.trans <| (div_le_one (by positivity)).mpr <| by
      have : 1 ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    rw [hblock_eq]
    exact (Complex.norm_exp_sub_one_le hE_le1).trans <|
      (mul_le_mul_of_nonneg_left hE_le (by norm_num)).trans_eq (by ring)
  let C_head : ℝ := ∑ k ∈ Finset.range N0,
    ((k : ℝ) + 1) ^ 3 * ‖((∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))) - 1‖
  refine ⟨max (4 * R) C_head, fun n ↦ ?_⟩
  rcases lt_or_ge n N0 with hn | hn
  · have hle : ((n : ℝ) + 1) ^ 3 *
        ‖((∏ l, ((n + 1 : ℂ) + a l)) / (∏ l, ((n + 1 : ℂ) + b l))) - 1‖ ≤ C_head :=
      Finset.single_le_sum (f := fun k : ℕ ↦ ((k : ℝ) + 1) ^ 3 *
        ‖((∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))) - 1‖)
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr hn)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hle.trans (le_max_right _ _)
  · exact (htail n hn).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma type2_double_summable_norm {i : ℕ} {a b : Fin i → ℂ}
    (hsum1 : ∑ l, a l = ∑ l, b l) (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    Summable (fun p : ℕ × ℕ ↦
      ‖((∏ l, ((p.1 + p.2 + 1 : ℂ) + a l)) / (∏ l, ((p.1 + p.2 + 1 : ℂ) + b l))) - 1‖) := by
  obtain ⟨C, hC⟩ := type2_block_bound hsum1 hsum2
  have hp : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
  have hdom := (hp.mul_of_nonneg hp (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
    (max C 0)
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  have hbd := hC (p.1 + p.2)
  rw [show ((p.1 + p.2 : ℕ) + 1 : ℂ) = (p.1 + p.2 + 1 : ℂ) by push_cast; ring] at hbd
  have hprod_le : (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (3 / 2 : ℝ) ≤
      ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ 3 := by
    have hbase : ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ≤ ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    refine (Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq ?_
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hinv_le : 1 / ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ 3 ≤
      (1 / ((p.1 : ℝ) + 1) ^ (3 / 2 : ℝ)) * (1 / ((p.2 : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    rw [div_mul_div_comm, one_mul, ← Real.mul_rpow (by positivity) (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) hprod_le
  calc ‖((∏ l, ((p.1 + p.2 + 1 : ℂ) + a l)) / (∏ l, ((p.1 + p.2 + 1 : ℂ) + b l))) - 1‖
      ≤ C / ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ 3 := hbd
    _ ≤ (max C 0) * (1 / ((p.1 + p.2 : ℕ) + 1 : ℝ) ^ 3) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ (max C 0) * ((1 / ((p.1 : ℝ) + 1) ^ (3 / 2 : ℝ)) *
          (1 / ((p.2 : ℝ) + 1) ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv_le (le_max_right _ _)

/-- **Double-product multipliability**: under Type-2 hypotheses $a_\ell, b_\ell \notin
\mathbb{Z}_{< 0}$, $\sum_\ell a_\ell = \sum_\ell b_\ell$, and
$\sum_\ell a_\ell^2 = \sum_\ell b_\ell^2$, the `ℕ × ℕ`-indexed product is multipliable. -/
theorem type2_double_multipliable {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum1 : ∑ l, a l = ∑ l, b l) (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    Multipliable (fun p : ℕ × ℕ ↦
      (∏ l, ((p.1 + p.2 + 1 : ℂ) + a l)) / (∏ l, ((p.1 + p.2 + 1 : ℂ) + b l))) := by
  let f : ℕ × ℕ → ℂ := fun p ↦
    (∏ l, ((p.1 + p.2 + 1 : ℂ) + a l)) / (∏ l, ((p.1 + p.2 + 1 : ℂ) + b l))
  have hf_ne (p : ℕ × ℕ) : f p ≠ 0 :=
    have nz {c : Fin i → ℂ} (hc : ∀ l (m : ℕ), c l ≠ -((m + 1 : ℕ) : ℂ)) :
        (∏ l, ((p.1 + p.2 + 1 : ℂ) + c l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ h ↦ hc l (p.1 + p.2) (by push_cast; linear_combination h)
    div_ne_zero (nz ha) (nz hb)
  have hnorm : Summable (fun p : ℕ × ℕ ↦ ‖f p - 1‖) := type2_double_summable_norm hsum1 hsum2
  have hlog : Summable (fun p : ℕ × ℕ ↦ Complex.log (f p)) := by
    refine (hnorm.mul_left 2).of_norm_bounded_eventually <|
      (hnorm.tendsto_cofinite_zero.eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun p hp ↦ ?_
    have hinv : (1 - ‖f p - 1‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hbd := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hp (by norm_num))
    have htri := norm_add_le (Complex.log (f p) - (f p - 1)) (f p - 1)
    rw [show 1 + (f p - 1) = f p by ring] at hbd; rw [sub_add_cancel] at htri
    nlinarith [sq_nonneg ‖f p - 1‖, norm_nonneg (f p - 1)]
  exact HasProd.multipliable (a := Complex.exp (∑' p : ℕ × ℕ, Complex.log (f p))) <|
    (Complex.continuous_exp.continuousAt.tendsto.comp hlog.hasSum).congr fun s ↦ by
      simp only [Function.comp_apply, Complex.exp_sum]
      exact Finset.prod_congr rfl fun p _ ↦ Complex.exp_log (hf_ne p)

/-- **Double-product joint convergence**: under Type-2 hypotheses, the `ℕ × ℕ`-indexed product
has value equal to the Type-2 limit. -/
theorem type2_double_hasProd {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum1 : ∑ l, a l = ∑ l, b l) (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    HasProd (fun p : ℕ × ℕ ↦
      (∏ l, ((p.1 + p.2 + 1 : ℂ) + a l)) / (∏ l, ((p.1 + p.2 + 1 : ℂ) + b l)))
      ((∏ l, AutomorphicForm.barnesG (a l + 1)) / (∏ l, AutomorphicForm.barnesG (b l + 1))) := by
  let u : ℕ → ℂ := fun n ↦ (∏ l, ((n + 1 : ℂ) + a l)) / (∏ l, ((n + 1 : ℂ) + b l))
  let f : ℕ × ℕ → ℂ := fun p ↦ u (p.1 + p.2)
  have hf_eq : (fun p : ℕ × ℕ ↦
      (∏ l, ((p.1 + p.2 + 1 : ℂ) + a l)) / (∏ l, ((p.1 + p.2 + 1 : ℂ) + b l))) = f := by
    ext p; dsimp only [f, u]
    congr 1 <;> refine Finset.prod_congr rfl fun l _ ↦ by push_cast; ring
  rw [hf_eq]
  have hm : Multipliable f := by rw [← hf_eq]; exact type2_double_multipliable ha hb hsum1 hsum2
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 + p.2
  have hsig : HasProd (fun x : Σ n : ℕ, g ⁻¹' {n} ↦ f x.2.1) (∏' p : ℕ × ℕ, f p) :=
    (Equiv.sigmaFiberEquiv g).hasProd_iff.mpr hm.hasProd
  have hfiber (n : ℕ) : HasProd (fun c : g ⁻¹' {n} ↦ f c.1) ((u n) ^ (n + 1)) := by
    let e : g ⁻¹' {n} ≃ Fin (n + 1) :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, by have : p.1 + p.2 = n := hp; omega⟩
        invFun := fun k ↦ ⟨⟨k.1, n - k.1⟩, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)⟩
        left_inv := fun ⟨⟨p1, p2⟩, hp⟩ ↦ Subtype.ext
          (Prod.ext rfl (by change n - p1 = p2; have : p1 + p2 = n := hp; omega))
        right_inv := fun k ↦ by ext; dsimp }
    rw [← e.symm.hasProd_iff]
    change HasProd (fun k : Fin (n + 1) ↦ f (e.symm k).1) ((u n) ^ (n + 1))
    have hconst : (fun k : Fin (n + 1) ↦ f (e.symm k).1) = fun _ ↦ u n := by
      ext k; dsimp only [f, e, Equiv.coe_fn_symm_mk]
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
    rw [hconst]
    simpa only [Finset.prod_const, Finset.card_fin] using
      hasProd_fintype fun _ : Fin (n + 1) ↦ u n
  have htype2 : HasProd (fun n : ℕ ↦ (u n) ^ (n + 1))
      ((∏ l, AutomorphicForm.barnesG (a l + 1)) / (∏ l, AutomorphicForm.barnesG (b l + 1))) := by
    simpa only [u] using type2_product ha hb hsum1 hsum2
  rw [← (hsig.sigma hfiber).unique htype2]
  exact hm.hasProd

/-- Each inner `r`-slice of the Type-2 double product converges to a Type-1 gamma ratio. -/
theorem type2_double_inner_hasProd {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum1 : ∑ l, a l = ∑ l, b l) (r : ℕ) :
    HasProd (fun k : ℕ ↦ (∏ l, ((k + 1 : ℂ) + (r : ℂ) + a l)) /
      (∏ l, ((k + 1 : ℂ) + (r : ℂ) + b l)))
      ((∏ l, Complex.Gamma ((r : ℂ) + b l + 1)) /
        (∏ l, Complex.Gamma ((r : ℂ) + a l + 1))) := by
  have hsum' : ∑ l, ((r : ℂ) + a l) = ∑ l, ((r : ℂ) + b l) := by
    simp only [Finset.sum_add_distrib, hsum1]
  convert type1_product_alt (add_nat_ne_neg_nat_add_one ha r)
    (add_nat_ne_neg_nat_add_one hb r) hsum' using 1
  ext k; congr 1 <;> refine Finset.prod_congr rfl fun l _ ↦ by ring

/-- **Double-product rearrangement** (Proposition `prop:double-product`): under Type-2 hypotheses,
$\prod_{r=0}^{\infty} \prod_{k=1}^{\infty} \frac{\prod_\ell (k + r + a_\ell)}
{\prod_\ell (k + r + b_\ell)} = \frac{\prod_\ell G(a_\ell + 1)}{\prod_\ell G(b_\ell + 1)}$. -/
theorem type2_double_product {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum1 : ∑ l, a l = ∑ l, b l)
    (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    HasProd
      (fun r : ℕ ↦ ∏' k : ℕ,
        (∏ l, ((k + 1 : ℂ) + (r : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + (r : ℂ) + b l)))
      ((∏ l, AutomorphicForm.barnesG (a l + 1)) / (∏ l, AutomorphicForm.barnesG (b l + 1))) := by
  have hd : HasProd (fun p : ℕ × ℕ ↦
      (∏ l, ((p.2 + 1 : ℂ) + (p.1 : ℂ) + a l)) / (∏ l, ((p.2 + 1 : ℂ) + (p.1 : ℂ) + b l)))
      ((∏ l, AutomorphicForm.barnesG (a l + 1)) / (∏ l, AutomorphicForm.barnesG (b l + 1))) :=
    (type2_double_hasProd ha hb hsum1 hsum2).congr_fun fun p ↦ by
      congr 1 <;> refine Finset.prod_congr rfl fun l _ ↦ by ring
  exact hd.prod_fiberwise fun r ↦ (type2_double_inner_hasProd ha hb hsum1 r).multipliable.hasProd

/-- Equality of the Type-2 single-product and iterated double-product `tprod`s. -/
theorem type2_double_product_tprod {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum1 : ∑ l, a l = ∑ l, b l)
    (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    ∏' k : ℕ, ((∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))) ^ (k + 1) =
      ∏' r : ℕ, ∏' k : ℕ,
        (∏ l, ((k + 1 : ℂ) + (r : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + (r : ℂ) + b l)) := by
  rw [(type2_product ha hb hsum1 hsum2).tprod_eq,
    (type2_double_product ha hb hsum1 hsum2).tprod_eq]

/-- Real specialization of `type2_double_inner_hasProd`. -/
theorem type2_double_inner_hasProd_real {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum1 : ∑ l, a l = ∑ l, b l) (r : ℕ) :
    HasProd (fun k : ℕ ↦ (∏ l, ((k + 1 : ℝ) + (r : ℝ) + a l)) /
      (∏ l, ((k + 1 : ℝ) + (r : ℝ) + b l)))
      ((∏ l, Real.Gamma ((r : ℝ) + b l + 1)) / (∏ l, Real.Gamma ((r : ℝ) + a l + 1))) := by
  have ha' : ∀ l (m : ℕ), (r : ℝ) + a l ≠ -((m + 1 : ℕ) : ℝ) := fun l m hm ↦ by
    push_cast at hm; exact ha l (m + r) (by push_cast; linarith)
  have hb' : ∀ l (m : ℕ), (r : ℝ) + b l ≠ -((m + 1 : ℕ) : ℝ) := fun l m hm ↦ by
    push_cast at hm; exact hb l (m + r) (by push_cast; linarith)
  have hsum' : ∑ l, ((r : ℝ) + a l) = ∑ l, ((r : ℝ) + b l) := by
    simp only [Finset.sum_add_distrib, hsum1]
  convert type1_product_alt_real ha' hb' hsum' using 1
  ext k; congr 1 <;> refine Finset.prod_congr rfl fun l _ ↦ by ring

/-- Real specialization of `type2_double_product`. -/
theorem type2_double_product_real {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum1 : ∑ l, a l = ∑ l, b l)
    (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    HasProd
      (fun r : ℕ ↦ ∏' k : ℕ,
        (∏ l, ((k + 1 : ℝ) + (r : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + (r : ℝ) + b l)))
      ((∏ l, Real.barnesG (a l + 1)) / (∏ l, Real.barnesG (b l + 1))) := by
  have hsum1C : ∑ l : Fin i, (a l : ℂ) = ∑ l : Fin i, (b l : ℂ) := by exact_mod_cast hsum1
  have hC := type2_double_product
    (ofReal_ne_neg_nat_add_one ha) (ofReal_ne_neg_nat_add_one hb) hsum1C (by exact_mod_cast hsum2)
  refine hasProd_of_ofReal ?_
  have hslice (r : ℕ) :
      ((∏' k : ℕ, (∏ l, ((k + 1 : ℝ) + (r : ℝ) + a l)) /
        (∏ l, ((k + 1 : ℝ) + (r : ℝ) + b l)) : ℝ) : ℂ) =
        ∏' k : ℕ, (∏ l, ((k + 1 : ℂ) + (r : ℂ) + (a l : ℂ))) /
          (∏ l, ((k + 1 : ℂ) + (r : ℂ) + (b l : ℂ))) := by
    rw [(type2_double_inner_hasProd_real ha hb hsum1 r).tprod_eq,
      (type2_double_inner_hasProd
        (ofReal_ne_neg_nat_add_one ha) (ofReal_ne_neg_nat_add_one hb) hsum1C r).tprod_eq]
    push_cast; simp [← Complex.Gamma_ofReal]
  convert hC using 1
  · ext r; exact hslice r
  · push_cast; simp [Real.ofReal_barnesG]

/-- Real `tprod` equality matching `type2_double_product_tprod`. -/
theorem type2_double_product_real_tprod {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum1 : ∑ l, a l = ∑ l, b l)
    (hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2) :
    ∏' k : ℕ, ((∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))) ^ (k + 1) =
      ∏' r : ℕ, ∏' k : ℕ,
        (∏ l, ((k + 1 : ℝ) + (r : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + (r : ℝ) + b l)) := by
  rw [(type2_product_real ha hb hsum1 hsum2).tprod_eq,
    (type2_double_product_real ha hb hsum1 hsum2).tprod_eq]

/-- **Type-2 $\sqrt{2}$ product**:
$\prod_{k=1}^{\infty} \left[\frac{(4k - 2)^2(4k + 1)(4k + 3)}{(4k - 3)(4k - 1)(4k + 2)^2}\right]^k
= \sqrt{2}$. -/
theorem root2_type2_product :
    HasProd (fun k : ℕ ↦
      (((4 * (k + 1 : ℝ) - 2) ^ 2 * (4 * (k + 1 : ℝ) + 1) * (4 * (k + 1 : ℝ) + 3)) /
        ((4 * (k + 1 : ℝ) - 3) * (4 * (k + 1 : ℝ) - 1) *
          (4 * (k + 1 : ℝ) + 2) ^ 2)) ^ (k + 1)) (Real.sqrt 2) := by
  let a : Fin 4 → ℝ := ![-1 / 2, -1 / 2, 1 / 4, 3 / 4]
  let b : Fin 4 → ℝ := ![-3 / 4, -1 / 4, 1 / 2, 1 / 2]
  have ha (l : Fin 4) := ne_neg_nat_add_one_of_neg_one_lt (a l)
    (by fin_cases l <;> dsimp [a] <;> norm_num)
  have hb (l : Fin 4) := ne_neg_nat_add_one_of_neg_one_lt (b l)
    (by fin_cases l <;> dsimp [b] <;> norm_num)
  have hsum1 : ∑ l, a l = ∑ l, b l := by
    simp only [Fin.sum_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  have hsum2 : ∑ l, (a l) ^ 2 = ∑ l, (b l) ^ 2 := by
    simp only [Fin.sum_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  have h_type2 := type2_product_real ha hb hsum1 hsum2
  have h_dbl := type2_double_product_real ha hb hsum1 hsum2
  have h_slice (r : ℕ) :
      ∏' k : ℕ, (∏ l, ((k + 1 : ℝ) + (r : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + (r : ℝ) + b l)) =
        ((4 * (r : ℝ) + 2) * (4 * (r : ℝ) + 2)) / ((4 * (r : ℝ) + 1) * (4 * (r : ℝ) + 3)) := by
    rw [(type2_double_inner_hasProd_real ha hb hsum1 r).tprod_eq]
    simp only [Fin.prod_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hG14 : Real.Gamma ((r : ℝ) + 1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG34 : Real.Gamma ((r : ℝ) + 3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG12 : Real.Gamma ((r : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [show (r : ℝ) + (-3 / 4 : ℝ) + 1 = (r : ℝ) + 1 / 4 by ring,
      show (r : ℝ) + (-1 / 4 : ℝ) + 1 = (r : ℝ) + 3 / 4 by ring,
      show (r : ℝ) + (1 / 2 : ℝ) + 1 = ((r : ℝ) + 1 / 2) + 1 by ring,
      show (r : ℝ) + (-1 / 2 : ℝ) + 1 = (r : ℝ) + 1 / 2 by ring,
      show (r : ℝ) + (1 / 4 : ℝ) + 1 = ((r : ℝ) + 1 / 4) + 1 by ring,
      show (r : ℝ) + (3 / 4 : ℝ) + 1 = ((r : ℝ) + 3 / 4) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one (by positivity)]
    field_simp [hG14, hG34, hG12]; ring
  have h_nest' : HasProd (fun r : ℕ ↦
      ((4 * (r : ℝ) + 2) * (4 * (r : ℝ) + 2)) / ((4 * (r : ℝ) + 1) * (4 * (r : ℝ) + 3)))
      (Real.sqrt 2) := by
    convert nested_radical_product (m := 1) le_rfl using 1 <;> [ext r; simp]
    norm_num; ring
  have h_dbl' := h_dbl.congr_fun fun r ↦ (h_slice r).symm
  rw [h_dbl'.unique h_nest'] at h_type2
  refine h_type2.congr_fun fun k ↦ ?_
  congr 1
  simp only [Fin.prod_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp; ring

/-- `tprod` form of `root2_type2_product`. -/
theorem root2_type2_product_tprod :
    ∏' k : ℕ,
      (((4 * (k + 1 : ℝ) - 2) ^ 2 * (4 * (k + 1 : ℝ) + 1) * (4 * (k + 1 : ℝ) + 3)) /
        ((4 * (k + 1 : ℝ) - 3) * (4 * (k + 1 : ℝ) - 1) *
          (4 * (k + 1 : ℝ) + 2) ^ 2)) ^ (k + 1) = Real.sqrt 2 :=
  root2_type2_product.tprod_eq

/-- **Type-1 to Type-2 analogue finder**: every Type-1 evaluation lifts to a Type-2 product
with exponent $k$ converging to the exact same value. -/
theorem type1_to_type2_analogue {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    HasProd
      (fun k : ℕ ↦
        (((∏ l, ((k + 1 : ℂ) + a l)) * (∏ l, ((k + 1 : ℂ) + b l + 1))) /
          ((∏ l, ((k + 1 : ℂ) + a l + 1)) * (∏ l, ((k + 1 : ℂ) + b l)))) ^ (k + 1))
      (∏' k : ℕ, (∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l))) := by
  let a' : Fin (i + i) → ℂ := Fin.addCases a (fun l ↦ b l + 1)
  let b' : Fin (i + i) → ℂ := Fin.addCases (fun l ↦ a l + 1) b
  have ha' : ∀ l (m : ℕ), a' l ≠ -((m + 1 : ℕ) : ℂ) := fun l m hm ↦
    Fin.addCases (motive := fun x ↦ a' x = -((m + 1 : ℕ) : ℂ) → False)
      (fun j hj ↦ ha j m (by simp only [a', Fin.addCases_left] at hj; exact hj))
      (fun j hj ↦ hb j (m + 1) (by
        simp only [a', Fin.addCases_right] at hj; push_cast at hj ⊢; linear_combination hj)) l hm
  have hb' : ∀ l (m : ℕ), b' l ≠ -((m + 1 : ℕ) : ℂ) := fun l m hm ↦
    Fin.addCases (motive := fun x ↦ b' x = -((m + 1 : ℕ) : ℂ) → False)
      (fun j hj ↦ ha j (m + 1) (by
        simp only [b', Fin.addCases_left] at hj; push_cast at hj ⊢; linear_combination hj))
      (fun j hj ↦ hb j m (by simp only [b', Fin.addCases_right] at hj; exact hj)) l hm
  have hsum1 : ∑ l, a' l = ∑ l, b' l := by
    simp only [a', b', Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Finset.sum_add_distrib]; ring
  have hsum2 : ∑ l, (a' l) ^ 2 = ∑ l, (b' l) ^ 2 := by
    simp only [a', b', Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    have h0 : ∑ l : Fin i, (b l + 1) ^ 2 - ∑ l : Fin i, (a l + 1) ^ 2 =
        ∑ l : Fin i, (b l) ^ 2 - ∑ l : Fin i, (a l) ^ 2 := by
      simp_rw [← Finset.sum_sub_distrib, add_sq, one_pow, mul_one,
        show ∀ x y : ℂ, x ^ 2 + 2 * x + 1 - (y ^ 2 + 2 * y + 1) =
          (x ^ 2 - y ^ 2) + 2 * (x - y) by intro x y; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sub_self,
        mul_zero, add_zero]
    linear_combination h0
  have h := type2_product ha' hb' hsum1 hsum2
  have hrhs :
      (∏ l : Fin (i + i), AutomorphicForm.barnesG (a' l + 1)) /
        (∏ l : Fin (i + i), AutomorphicForm.barnesG (b' l + 1)) =
      ∏' k : ℕ, (∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l)) := by
    rw [type1_product_alt_tprod ha hb hsum]
    simp only [a', b', Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]
    have hrec {c : Fin i → ℂ} (hc : ∀ l (m : ℕ), c l ≠ -((m + 1 : ℕ) : ℂ)) (l : Fin i) :
        AutomorphicForm.barnesG (c l + 1 + 1) =
          Complex.Gamma (c l + 1) * AutomorphicForm.barnesG (c l + 1) :=
      barnesG_add_one fun h0 ↦ hc l 0 (by push_cast; linear_combination h0)
    have hG_ne {c : Fin i → ℂ} (hc : ∀ l (m : ℕ), c l ≠ -((m + 1 : ℕ) : ℂ)) :
        (∏ l : Fin i, AutomorphicForm.barnesG (c l + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦ by
        obtain ⟨n, hn⟩ := (AutomorphicForm.barnesG_eq_zero_iff _).mp h0
        exact hc l n (by push_cast; linear_combination hn)
    have hGamA_ne : (∏ l : Fin i, Complex.Gamma (a l + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ Complex.Gamma_ne_zero fun n hn ↦
        ha l n (by push_cast; linear_combination hn)
    simp_rw [hrec ha, hrec hb, Finset.prod_mul_distrib]
    field_simp [hG_ne ha, hG_ne hb, hGamA_ne]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  congr 1; simp only [a', b', Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right]
  congr 1 <;> congr 1 <;> refine Finset.prod_congr rfl fun l _ ↦ by ring

/-- `tprod` form of `type1_to_type2_analogue`. -/
theorem type1_to_type2_analogue_tprod {i : ℕ} {a b : Fin i → ℂ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℂ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℂ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ,
      (((∏ l, ((k + 1 : ℂ) + a l)) * (∏ l, ((k + 1 : ℂ) + b l + 1))) /
        ((∏ l, ((k + 1 : ℂ) + a l + 1)) * (∏ l, ((k + 1 : ℂ) + b l)))) ^ (k + 1) =
      ∏' k : ℕ, (∏ l, ((k + 1 : ℂ) + a l)) / (∏ l, ((k + 1 : ℂ) + b l)) :=
  (type1_to_type2_analogue ha hb hsum).tprod_eq

/-- Real specialization of `type1_to_type2_analogue`. -/
theorem type1_to_type2_analogue_real {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    HasProd
      (fun k : ℕ ↦
        (((∏ l, ((k + 1 : ℝ) + a l)) * (∏ l, ((k + 1 : ℝ) + b l + 1))) /
          ((∏ l, ((k + 1 : ℝ) + a l + 1)) * (∏ l, ((k + 1 : ℝ) + b l)))) ^ (k + 1))
      (∏' k : ℕ, (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))) := by
  have hsumC : ∑ l : Fin i, (a l : ℂ) = ∑ l : Fin i, (b l : ℂ) := by exact_mod_cast hsum
  have hC := type1_to_type2_analogue
    (ofReal_ne_neg_nat_add_one ha) (ofReal_ne_neg_nat_add_one hb) hsumC
  refine hasProd_of_ofReal ?_
  have hrhs :
      ((∏' k : ℕ, (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l)) : ℝ) : ℂ) =
        ∏' k : ℕ, (∏ l, ((k + 1 : ℂ) + (a l : ℂ))) / (∏ l, ((k + 1 : ℂ) + (b l : ℂ))) := by
    rw [type1_product_alt_real_tprod ha hb hsum,
      type1_product_alt_tprod (ofReal_ne_neg_nat_add_one ha) (ofReal_ne_neg_nat_add_one hb) hsumC]
    push_cast; simp [← Complex.Gamma_ofReal]
  convert hC using 1
  · ext k; push_cast; rfl

/-- `tprod` form of `type1_to_type2_analogue_real`. -/
theorem type1_to_type2_analogue_real_tprod {i : ℕ} {a b : Fin i → ℝ}
    (ha : ∀ l (m : ℕ), a l ≠ -((m + 1 : ℕ) : ℝ))
    (hb : ∀ l (m : ℕ), b l ≠ -((m + 1 : ℕ) : ℝ))
    (hsum : ∑ l, a l = ∑ l, b l) :
    ∏' k : ℕ,
      (((∏ l, ((k + 1 : ℝ) + a l)) * (∏ l, ((k + 1 : ℝ) + b l + 1))) /
        ((∏ l, ((k + 1 : ℝ) + a l + 1)) * (∏ l, ((k + 1 : ℝ) + b l)))) ^ (k + 1) =
      ∏' k : ℕ, (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l)) :=
  (type1_to_type2_analogue_real ha hb hsum).tprod_eq

/-- **Type-2 Wallis product**:
$\prod_{k=1}^{\infty} \left[\frac{(2k)^2(2k+3)}{(2k-1)(2k+2)^2}\right]^k = \frac{\pi}{2}$. -/
theorem wallis_type2_product :
    HasProd (fun k : ℕ ↦
      (((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 3)) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 2)) ^ (k + 1))
      (Real.pi / 2) := by
  let a : Fin 2 → ℝ := ![0, 0]
  let b : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
  have ha (l : Fin 2) := ne_neg_nat_add_one_of_neg_one_lt (a l)
    (by fin_cases l <;> dsimp [a] <;> norm_num)
  have hb (l : Fin 2) := ne_neg_nat_add_one_of_neg_one_lt (b l)
    (by fin_cases l <;> dsimp [b] <;> norm_num)
  have hsum : ∑ l, a l = ∑ l, b l := by
    simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h := type1_to_type2_analogue_real ha hb hsum
  have hrhs :
      ∏' k : ℕ, (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l)) = Real.pi / 2 := by
    have heq : (fun k : ℕ ↦ (∏ l, ((k + 1 : ℝ) + a l)) / (∏ l, ((k + 1 : ℝ) + b l))) =
        fun k : ℕ ↦ (2 * ((k + 1 : ℝ))) ^ 2 /
          ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 1)) := by
      ext k
      simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      field_simp; ring
    rw [heq, wallis_product_tprod]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  congr 1
  simp only [Fin.prod_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  field_simp; ring

/-- `tprod` form of `wallis_type2_product`. -/
theorem wallis_type2_product_tprod :
    ∏' k : ℕ,
      (((2 * (k + 1 : ℝ)) ^ 2 * (2 * (k + 1 : ℝ) + 3)) /
        ((2 * (k + 1 : ℝ) - 1) * (2 * (k + 1 : ℝ) + 2) ^ 2)) ^ (k + 1) =
      Real.pi / 2 :=
  wallis_type2_product.tprod_eq

end Papers.arxiv_2608_29741

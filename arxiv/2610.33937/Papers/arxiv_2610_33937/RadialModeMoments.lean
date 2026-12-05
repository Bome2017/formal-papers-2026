module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33937.BerezinBoundedness
public import Papers.arxiv_2610_33937.FockSeries

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Angular Mode Preservation and Iterated Berezin Commutator

This module formalizes the angular-mode action of the Berezin transform $\mathcal B_{m,\alpha}$,
the radial-power test functions $F_{N,\delta}(z) = z^N \mathrm{e}^{-\delta |z|^m}$, and the
pointwise iterated Berezin commutator $\mathcal B_{m,\alpha}\mathcal B_{m,\beta} -
\mathcal B_{m,\beta}\mathcal B_{m,\alpha}$ from Section 6 (lines 1041–1065) of Alexander
Borichev, Gérard Fantolini, and El-Hassan Youssfi, *Berezin Transform Commutators*
(`arXiv:2610.33937`):

1. **Radial-power test functions**: `radialPowerTestFun m δ N`, $L^2(\mathbb C, dA)$ membership
   `memLp_radialPowerTestFun`, and `radialPowerTestLp`.
2. **Angular mode preservation**: `berezinTransform_radialMode` for $f(z) = z^N g(|z|)$ and
   explicit evaluation `berezinTransform_radialPowerTestFun` for $F_{N,\delta}$.
3. **Iterated Berezin commutator**: `berezinIteratedDiff m α β f z`, agreement
   `coeFn_berezinCommutator_eq_berezinIteratedDiff` with `berezinCommutator` for $m \ge 2$, and
   Gaussian convolution vanishing `berezinIteratedDiff_two_eq_zero` at $m = 2$.

## Main declarations

- `Papers.«arxiv-2610.33937».radialPowerTestFun`
- `Papers.«arxiv-2610.33937».memLp_radialPowerTestFun`
- `Papers.«arxiv-2610.33937».radialPowerTestLp`
- `Papers.«arxiv-2610.33937».berezinTransform_radialMode`
- `Papers.«arxiv-2610.33937».berezinTransform_radialPowerTestFun`
- `Papers.«arxiv-2610.33937».berezinIteratedDiff`
- `Papers.«arxiv-2610.33937».coeFn_berezinCommutator_eq_berezinIteratedDiff`
- `Papers.«arxiv-2610.33937».berezinIteratedDiff_two_eq_zero`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Section 6 (lines 1041–1065): `radialPowerTestFun`, `berezinTransform_radialMode`,
  `berezinTransform_radialPowerTestFun`.
- Section 1 (`m = 2` commutativity, lines 257–264): `berezinIteratedDiff_two_eq_zero`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology ENNReal NNReal Real ComplexConjugate InnerProductSpace
open Filter Function MeasureTheory Set

/-! ### 1. Series Domination Bounds for Radial-Mode Integrals -/

private lemma gamma_le_one_add_gamma {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.Gamma x ≤ 1 + Real.Gamma y := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  rw [Real.Gamma_eq_integral hx_pos, Real.Gamma_eq_integral hy_pos]
  have hint_x := Real.GammaIntegral_convergent hx_pos
  have hint_y := Real.GammaIntegral_convergent hy_pos
  have hsplit_x : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)) =
      (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) +
        ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_x.mono_set Ioc_subset_Ioi_self) (hint_x.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have h1 : (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) ≤ 1 := by
    have hconst : (∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
      simp [Real.volume_real_Ioc_of_le zero_le_one]
    calc (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1))
        ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (hint_x.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (hs := by simp)) measurableSet_Ioc fun t ht ↦ ?_
          have ht1 : t ^ (x - 1) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
          have ht2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          nlinarith [Real.rpow_nonneg ht.1.le (x - 1), Real.exp_pos (-t)]
      _ = 1 := hconst
  have h2 : (∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1)) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (y - 1) := by
    refine (setIntegral_mono_on (hint_x.mono_set (Ioi_subset_Ioi zero_le_one))
      (hint_y.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun t ht ↦ ?_).trans
      (setIntegral_mono_set hint_y
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.exp_pos (-t)).le (Real.rpow_nonneg ht.le _))
        (Eventually.of_forall (Ioi_subset_Ioi zero_le_one)))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht.out.le (by linarith)) (Real.exp_pos (-t)).le
  linarith

private lemma factorial_mul_gamma_le_gamma_add {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    (k.factorial : ℝ) * Real.Gamma x ≤ Real.Gamma (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (k : ℝ) + 1 ≤ x + (k : ℝ) := by linarith
    have hx_pos : 0 < x + (k : ℝ) := by positivity
    rw [show x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hx_pos.ne', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc ((k : ℝ) + 1) * (k.factorial : ℝ) * Real.Gamma x
        = ((k : ℝ) + 1) * ((k.factorial : ℝ) * Real.Gamma x) := by ring
      _ ≤ (x + (k : ℝ)) * Real.Gamma (x + (k : ℝ)) :=
          mul_le_mul hk1 ih (by positivity) (by positivity)

private lemma summable_rpow_mul_ceil_factorial {m α α' R : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hα' : 0 < α') (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦
      (R ^ n / stieltjesMoment m α n) *
        (1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((n : ℝ) / m))) := by
  let N₀ : ℕ := max 2 (Nat.ceil (6 * m))
  let B : ℝ := (R + 1) * α ^ (2 / m) * (1 + (α'⁻¹) ^ (1 / m + 1))
  rw [← summable_nat_add_iff N₀]
  have hre : 0 < ((1 / m : ℝ) : ℂ).re := by simpa using div_pos one_pos hm
  have hs := (Complex.summable_pow_div_norm_Gamma hre (4 : ℂ) (R := B) (by positivity)).mul_left
    (4 * B ^ N₀)
  have hden_norm : ∀ j : ℕ,
      ‖Complex.Gamma (((1 / m : ℝ) : ℂ) * (j : ℂ) + (4 : ℂ))‖ =
        Real.Gamma ((j : ℝ) / m + 4) := fun j ↦ by
    have hGj : 0 < Real.Gamma ((j : ℝ) / m + 4) := Real.Gamma_pos_of_pos (by positivity)
    have harg : ((1 / m : ℝ) : ℂ) * (j : ℂ) + (4 : ℂ) = (((j : ℝ) / m + 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hGj.le]
  have hs' : Summable fun j : ℕ ↦ 4 * B ^ N₀ * (B ^ j / Real.Gamma ((j : ℝ) / m + 4)) :=
    hs.congr fun j ↦ by simp only [hden_norm]
  refine Summable.of_nonneg_of_le (fun j ↦ by
    have := stieltjesMoment_pos hm hα (j + N₀); positivity) (fun j ↦ ?_) hs'
  set n := j + N₀
  set k := Nat.ceil ((n : ℝ) / m)
  set y : ℝ := (j : ℝ) / m + 4
  set x : ℝ := (2 * (n : ℝ) + 2) / m - (k : ℝ)
  have hN₀_ge : 6 * m ≤ (N₀ : ℝ) := (Nat.le_ceil (6 * m)).trans
    (by exact_mod_cast le_max_right 2 (Nat.ceil (6 * m)))
  have hN₀_div : 6 ≤ (N₀ : ℝ) / m := (le_div_iff₀ hm).mpr hN₀_ge
  have hk_le : (k : ℝ) ≤ (n : ℝ) / m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hy_ge4 : 4 ≤ y := by dsimp only [y]; linarith [show 0 ≤ (j : ℝ) / m by positivity]
  have hy_le_x : y ≤ x := by
    dsimp only [y, x]
    have hn_eq : (n : ℝ) / m = (j : ℝ) / m + (N₀ : ℝ) / m := by
      dsimp only [n]; push_cast; ring
    have hx_ge : (n : ℝ) / m + 2 / m - 1 ≤ x := by
      dsimp only [x]; linarith [show (2 * (n : ℝ) + 2) / m = 2 * ((n : ℝ) / m) + 2 / m by ring]
    linarith [show 0 < 2 / m by positivity]
  have hx_le_top : x ≤ (2 * (n : ℝ) + 2) / m := by
    dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hy_le_top : y ≤ (2 * (n : ℝ) + 2) / m := hy_le_x.trans hx_le_top
  have hGy_ge5 : 5 ≤ Real.Gamma y := by
    have h4 : Real.Gamma 4 ≤ 1 + Real.Gamma y := gamma_le_one_add_gamma (by norm_num) hy_ge4
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    linarith
  have hGx_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
  have hGy_pos : 0 < Real.Gamma y := by linarith
  have hGtop_pos : 0 < Real.Gamma ((2 * (n : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  have hGy_le_2Gx : Real.Gamma y ≤ 2 * Real.Gamma x := by
    have h := gamma_le_one_add_gamma (by linarith) hy_le_x
    linarith
  have hGy_le_2Gtop : Real.Gamma y ≤ 2 * Real.Gamma ((2 * (n : ℝ) + 2) / m) := by
    have h := gamma_le_one_add_gamma (by linarith) hy_le_top
    linarith
  have hGtop_inv : (Real.Gamma ((2 * (n : ℝ) + 2) / m))⁻¹ ≤ 2 * (Real.Gamma y)⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hGtop_pos hGy_pos]
    linarith
  have hk_div_top :
      (k.factorial : ℝ) / Real.Gamma ((2 * (n : ℝ) + 2) / m) ≤ 2 * (Real.Gamma y)⁻¹ := by
    have hfk := factorial_mul_gamma_le_gamma_add (by linarith : 1 ≤ x) k
    have hxk : x + (k : ℝ) = (2 * (n : ℝ) + 2) / m := by dsimp only [x]; ring
    rw [hxk] at hfk
    have h1 : (k.factorial : ℝ) / Real.Gamma ((2 * (n : ℝ) + 2) / m) ≤ (Real.Gamma x)⁻¹ := by
      rw [div_le_iff₀ hGtop_pos]
      calc (k.factorial : ℝ) = ((k.factorial : ℝ) * Real.Gamma x) * (Real.Gamma x)⁻¹ := by
            field_simp [hGx_pos.ne']
        _ ≤ Real.Gamma ((2 * (n : ℝ) + 2) / m) * (Real.Gamma x)⁻¹ := by gcongr
        _ = (Real.Gamma x)⁻¹ * Real.Gamma ((2 * (n : ℝ) + 2) / m) := mul_comm _ _
    have h2 : (Real.Gamma x)⁻¹ ≤ 2 * (Real.Gamma y)⁻¹ := by
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hGx_pos hGy_pos]; linarith
    exact h1.trans h2
  have hbase : 1 ≤ 1 + (α'⁻¹) ^ (1 / m + 1) :=
    le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  have hinv_pow : (α' ^ k)⁻¹ ≤ (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n := by
    rw [← inv_pow]
    by_cases hα'1 : α'⁻¹ ≤ 1
    · exact (pow_le_one₀ (by positivity) hα'1).trans (one_le_pow₀ hbase)
    · push Not at hα'1
      have h1 : (α'⁻¹) ^ (k : ℝ) ≤ (α'⁻¹) ^ ((n : ℝ) * (1 / m + 1)) := by
        refine Real.rpow_le_rpow_of_exponent_le hα'1.le ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (by omega : 1 ≤ 2)
            (le_trans (le_max_left 2 (Nat.ceil (6 * m))) (Nat.le_add_left N₀ j))
        have hdiv_eq : (n : ℝ) / m = (n : ℝ) * (1 / m) := div_eq_mul_one_div _ _
        nlinarith
      rw [Real.rpow_natCast] at h1
      have h2 : (α'⁻¹) ^ ((n : ℝ) * (1 / m + 1)) = ((α'⁻¹) ^ (1 / m + 1)) ^ n := by
        rw [mul_comm (n : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
      exact h1.trans (h2.trans_le (pow_le_pow_left₀ (by positivity) (by linarith) n))
  have hR_le : R ^ n ≤ (R + 1) ^ n := pow_le_pow_left₀ hR (by linarith) n
  have hα_pow : (α ^ (-(2 * (n : ℝ) / m)))⁻¹ = (α ^ (2 / m)) ^ n := by
    rw [← Real.rpow_neg hα.le, neg_neg, ← Real.rpow_natCast (α ^ (2 / m)) n,
      ← Real.rpow_mul hα.le]; congr 2; ring
  have hBn : ((R + 1) * α ^ (2 / m) * (1 + (α'⁻¹) ^ (1 / m + 1))) ^ n = B ^ N₀ * B ^ j := by
    dsimp only [B, n]; rw [add_comm j N₀, pow_add]
  have hcomb : (Real.Gamma ((2 * (n : ℝ) + 2) / m))⁻¹ * (1 + (k.factorial : ℝ) / α' ^ k) ≤
      4 * (Real.Gamma y)⁻¹ * (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n := by
    have h1pow : (1 : ℝ) ≤ (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n := one_le_pow₀ hbase
    have hadd : (Real.Gamma ((2 * (n : ℝ) + 2) / m))⁻¹ +
          ((k.factorial : ℝ) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) * (α' ^ k)⁻¹ ≤
        2 * (Real.Gamma y)⁻¹ * (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n +
          2 * (Real.Gamma y)⁻¹ * (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n := by
      refine add_le_add (hGtop_inv.trans (le_mul_of_one_le_right (by positivity) h1pow)) ?_
      exact mul_le_mul hk_div_top hinv_pow (by positivity) (by positivity)
    calc (Real.Gamma ((2 * (n : ℝ) + 2) / m))⁻¹ * (1 + (k.factorial : ℝ) / α' ^ k)
        = (Real.Gamma ((2 * (n : ℝ) + 2) / m))⁻¹ +
            ((k.factorial : ℝ) / Real.Gamma ((2 * (n : ℝ) + 2) / m)) * (α' ^ k)⁻¹ := by ring
      _ ≤ 2 * (Real.Gamma y)⁻¹ * (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n +
            2 * (Real.Gamma y)⁻¹ * (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n := hadd
      _ = 4 * (Real.Gamma y)⁻¹ * (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n := by ring
  rw [stieltjesMoment_def, div_eq_mul_inv _ (α ^ _ * Real.Gamma _), mul_inv, hα_pow]
  calc R ^ n * ((α ^ (2 / m)) ^ n * (Real.Gamma ((2 * (n : ℝ) + 2) / m))⁻¹) *
          (1 + (k.factorial : ℝ) / α' ^ k)
      = (R ^ n * (α ^ (2 / m)) ^ n) *
          ((Real.Gamma ((2 * (n : ℝ) + 2) / m))⁻¹ * (1 + (k.factorial : ℝ) / α' ^ k)) := by ring
    _ ≤ ((R + 1) ^ n * (α ^ (2 / m)) ^ n) *
          (4 * (Real.Gamma y)⁻¹ * (1 + (α'⁻¹) ^ (1 / m + 1)) ^ n) := by
        refine mul_le_mul (mul_le_mul hR_le le_rfl (by positivity) (by positivity)) hcomb
          (by positivity) (by positivity)
    _ = 4 * ((R + 1) * α ^ (2 / m) * (1 + (α'⁻¹) ^ (1 / m + 1))) ^ n * (Real.Gamma y)⁻¹ := by
        rw [mul_pow, mul_pow]; ring
    _ = 4 * B ^ N₀ * (B ^ j / Real.Gamma y) := by rw [hBn, div_eq_mul_inv]; ring

private lemma rpow_le_ceil_factorial_mul_exp {m α' r : ℝ} (hm : 0 < m) (hα' : 0 < α')
    (hr : 0 ≤ r) (n : ℕ) :
    r ^ n ≤
      (1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((n : ℝ) / m))) *
        Real.exp (α' * r ^ m) := by
  set k := Nat.ceil ((n : ℝ) / m)
  by_cases hr1 : r ≤ 1
  · have h1 : r ^ n ≤ 1 := pow_le_one₀ hr hr1
    have h2 : 1 ≤ 1 + (k.factorial : ℝ) / α' ^ k := le_add_of_nonneg_right (by positivity)
    have h3 : 1 ≤ Real.exp (α' * r ^ m) :=
      Real.one_le_exp (mul_nonneg hα'.le (Real.rpow_nonneg hr m))
    nlinarith
  · push Not at hr1
    have hpow_le : r ^ n ≤ (r ^ m) ^ k := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_natCast (r ^ m) k, ← Real.rpow_mul hr]
      refine Real.rpow_le_rpow_of_exponent_le hr1.le ?_
      have hceil : (n : ℝ) / m ≤ (k : ℝ) := Nat.le_ceil ((n : ℝ) / m)
      calc (n : ℝ) = ((n : ℝ) / m) * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ (k : ℝ) * m := mul_le_mul_of_nonneg_right hceil hm.le
        _ = m * (k : ℝ) := mul_comm _ _
    have hexp_term : (α' * r ^ m) ^ k / (k.factorial : ℝ) ≤ Real.exp (α' * r ^ m) :=
      (Finset.single_le_sum (f := fun i ↦ (α' * r ^ m) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg (by positivity) (k + 1))
    have hrm_le : (r ^ m) ^ k ≤ ((k.factorial : ℝ) / α' ^ k) * Real.exp (α' * r ^ m) := by
      have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
      have hαk_pos : 0 < α' ^ k := pow_pos hα' k
      rw [div_le_iff₀ hfac_pos, mul_pow] at hexp_term
      calc (r ^ m) ^ k = (α' ^ k * (r ^ m) ^ k) / α' ^ k := by field_simp [hαk_pos.ne']
        _ ≤ (Real.exp (α' * r ^ m) * (k.factorial : ℝ)) / α' ^ k := by gcongr
        _ = ((k.factorial : ℝ) / α' ^ k) * Real.exp (α' * r ^ m) := by ring
    have hexp_pos : 0 < Real.exp (α' * r ^ m) := Real.exp_pos _
    linarith

private lemma exists_fockEntireSeries_re_le_exp {m α α' R : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hα' : 0 < α') (hR : 0 ≤ R) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → (fockEntireSeries m α ((R * r : ℝ) : ℂ)).re ≤
      C * Real.exp (α' * r ^ m) := by
  have ha_sum := summable_rpow_mul_ceil_factorial hm hα hα' hR
  have ha_nn : ∀ n : ℕ, 0 ≤ (R ^ n / stieltjesMoment m α n) *
      (1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((n : ℝ) / m))) :=
    fun n ↦ by have := stieltjesMoment_pos hm hα n; positivity
  let C : ℝ := (∑' n : ℕ, (R ^ n / stieltjesMoment m α n) *
    (1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((n : ℝ) / m)))) + 1
  have htsum_nn : 0 ≤ ∑' n : ℕ, (R ^ n / stieltjesMoment m α n) *
      (1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((n : ℝ) / m))) :=
    tsum_nonneg ha_nn
  refine ⟨C, by linarith, fun r hr ↦ ?_⟩
  rw [fockEntireSeries_ofReal_eq_tsum m α (R * r), Complex.ofReal_re]
  have hs_lhs := summable_rpow_div_stieltjesMoment hm hα (mul_nonneg hR hr)
  have hterm_le : ∀ n : ℕ, (R * r) ^ n / stieltjesMoment m α n ≤
      ((R ^ n / stieltjesMoment m α n) *
        (1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((n : ℝ) / m)))) *
      Real.exp (α' * r ^ m) := fun n ↦ by
    have hsm_nn : 0 ≤ stieltjesMoment m α n := (stieltjesMoment_pos hm hα n).le
    have hrn := rpow_le_ceil_factorial_mul_exp hm hα' hr n
    rw [mul_pow, mul_div_assoc]
    calc R ^ n * (r ^ n / stieltjesMoment m α n)
        ≤ R ^ n * (((1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) /
              α' ^ (Nat.ceil ((n : ℝ) / m))) * Real.exp (α' * r ^ m)) /
            stieltjesMoment m α n) := by gcongr
      _ = _ := by ring
  calc (∑' n : ℕ, (R * r) ^ n / stieltjesMoment m α n)
      ≤ ∑' n : ℕ, ((R ^ n / stieltjesMoment m α n) *
          (1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((n : ℝ) / m)))) *
          Real.exp (α' * r ^ m) := hs_lhs.tsum_le_tsum hterm_le (ha_sum.mul_right _)
    _ = (∑' n : ℕ, (R ^ n / stieltjesMoment m α n) *
          (1 + ((Nat.ceil ((n : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((n : ℝ) / m)))) *
          Real.exp (α' * r ^ m) := tsum_mul_right
    _ ≤ C * Real.exp (α' * r ^ m) := by dsimp only [C]; gcongr; linarith

private lemma integral_tsum_of_bound {F : ℕ → ℂ → ℂ} {b : ℕ → ℝ} {D : ℂ → ℝ}
    (hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume) (hb_nn : ∀ k : ℕ, 0 ≤ b k)
    (hb_sum : Summable b) (hD_nn : ∀ w : ℂ, 0 ≤ D w) (hD_int : Integrable D volume)
    (hbound : ∀ (k : ℕ) (w : ℂ), ‖F k w‖ ≤ b k * D w) :
    (∫ w : ℂ, ∑' k : ℕ, F k w) = ∑' k : ℕ, ∫ w : ℂ, F k w := by
  refine integral_tsum hF_meas ?_
  have hle : (∑' k : ℕ, ∫⁻ w : ℂ, ‖F k w‖ₑ) ≤
      ∫⁻ w : ℂ, ENNReal.ofReal ((∑' k : ℕ, b k) * D w) := by
    rw [← lintegral_tsum fun k ↦ (hF_meas k).eNorm]
    refine lintegral_mono fun w ↦ ?_
    have hs : Summable fun k : ℕ ↦ ‖F k w‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbound k w)
        (hb_sum.mul_right (D w))
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
    exact ENNReal.ofReal_le_ofReal
      ((hs.tsum_le_tsum (fun k ↦ hbound k w) (hb_sum.mul_right (D w))).trans_eq tsum_mul_right)
  have hdom : Integrable (fun w : ℂ ↦ (∑' k : ℕ, b k) * D w) volume :=
    hD_int.const_mul (∑' k : ℕ, b k)
  have hfin : (∫⁻ w : ℂ, ENNReal.ofReal ((∑' k : ℕ, b k) * D w)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w ↦
      mul_nonneg (tsum_nonneg hb_nn) (hD_nn w))).mp hdom.2
  exact ne_top_of_le_ne_top hfin.ne hle

/-! ### 2. Angular Mode Preservation and Radial-Power Test Functions -/

public section

/-- Radial-power test function $F_{N,\delta}(z) = z^N \mathrm{e}^{-\delta |z|^m}$ on $\mathbb{C}$.
-/
def radialPowerTestFun (m δ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  z ^ N * ((Real.exp (-δ * ‖z‖ ^ m) : ℝ) : ℂ)

/-- Definitional unfolding of `radialPowerTestFun`. -/
theorem radialPowerTestFun_def (m δ : ℝ) (N : ℕ) (z : ℂ) :
    radialPowerTestFun m δ N z = z ^ N * ((Real.exp (-δ * ‖z‖ ^ m) : ℝ) : ℂ) := by
  rw [radialPowerTestFun]

/-- `radialPowerTestFun m δ N` belongs to $L^2(\mathbb C, dA)$ whenever `m > 0` and `δ > 0`. -/
theorem memLp_radialPowerTestFun {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (N : ℕ) :
    MemLp (radialPowerTestFun m δ N) 2 (volume : Measure ℂ) := by
  have hcont : Continuous (radialPowerTestFun m δ N) := by
    have heq : radialPowerTestFun m δ N =
        fun z : ℂ ↦ z ^ N * ((Real.exp (-δ * ‖z‖ ^ m) : ℝ) : ℂ) :=
      funext (radialPowerTestFun_def m δ N)
    rw [heq]
    have hrpow : Continuous (fun z : ℂ ↦ ‖z‖ ^ m) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine Integrable.of_integral_ne_zero ?_
  have heq : (fun z : ℂ ↦ ‖radialPowerTestFun m δ N z‖ ^ 2) =
      fun z : ℂ ↦ ‖z‖ ^ (2 * (N : ℝ)) * Real.exp (-(2 * δ) * ‖z‖ ^ m) := by
    ext z
    rw [radialPowerTestFun_def, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← pow_mul, mul_comm N 2,
      ← Real.rpow_natCast ‖z‖ (2 * N), Nat.cast_mul, Nat.cast_ofNat, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [heq, integral_norm_pow_mul_exp_neg_rpow hm (by linarith : (-2 : ℝ) < 2 * (N : ℝ))
    (by positivity : 0 < 2 * δ)]
  have h1 : 0 < 2 * Real.pi / m := by positivity
  have h2 : 0 < (2 * δ) ^ (-(2 * (N : ℝ) + 2) / m) := Real.rpow_pos_of_pos (by positivity) _
  have h3 : 0 < Real.Gamma ((2 * (N : ℝ) + 2) / m) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- The $L^2(\mathbb C, dA)$ element represented by `radialPowerTestFun m δ N` for `m > 0`, `δ > 0`.
-/
def radialPowerTestLp {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (N : ℕ) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  (memLp_radialPowerTestFun hm hδ N).toLp (radialPowerTestFun m δ N)

/-- Almost-everywhere representative of `radialPowerTestLp`. -/
theorem coeFn_radialPowerTestLp {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (N : ℕ) :
    (radialPowerTestLp hm hδ N : ℂ → ℂ) =ᵐ[volume] radialPowerTestFun m δ N :=
  MemLp.coeFn_toLp _

end

private lemma circleIntegral_fockEntireSeries_mul_conj_monomials {m α r : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hr : 0 < r) (z : ℂ) (k N : ℕ) :
    (∫ θ in -π..π,
      fockEntireSeries m α (z * starRingEnd ℂ (circleMap 0 r θ)) *
        (starRingEnd ℂ z * circleMap 0 r θ) ^ k * (circleMap 0 r θ) ^ N) =
      ((2 * Real.pi : ℝ) : ℂ) * z ^ N * ((‖z‖ ^ (2 * k) : ℝ) : ℂ) *
        (((r ^ (2 * k + 2 * N) : ℝ) : ℂ) / (stieltjesMoment m α (k + N) : ℂ)) := by
  let term : ℕ → ℝ → ℂ := fun j θ ↦
    ((z * starRingEnd ℂ (circleMap 0 r θ)) ^ j / (stieltjesMoment m α j : ℂ)) *
      (starRingEnd ℂ z * circleMap 0 r θ) ^ k * (circleMap 0 r θ) ^ N
  have hterm_eq : ∀ θ : ℝ,
      fockEntireSeries m α (z * starRingEnd ℂ (circleMap 0 r θ)) *
        (starRingEnd ℂ z * circleMap 0 r θ) ^ k * (circleMap 0 r θ) ^ N =
      ∑' j : ℕ, term j θ := fun θ ↦ by
    rw [fockEntireSeries_def, ← tsum_mul_right, ← tsum_mul_right]
  have hnorm_cm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [circleMap, abs_of_pos hr]
  have hbound : ∀ (j : ℕ) (θ : ℝ),
      ‖term j θ‖ ≤
        ((‖z‖ * r) ^ j / stieltjesMoment m α j) * (‖z‖ * r) ^ k * r ^ N := fun j θ ↦ by
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_conj, hnorm_cm θ,
      Complex.norm_real, Real.norm_of_nonneg (stieltjesMoment_pos hm hα j).le, norm_pow,
      norm_mul, Complex.norm_conj, hnorm_cm θ, norm_pow, hnorm_cm θ]
  have hsum_bound : Summable fun j : ℕ ↦
      ((‖z‖ * r) ^ j / stieltjesMoment m α j) * (‖z‖ * r) ^ k * r ^ N :=
    ((summable_rpow_div_stieltjesMoment hm hα (mul_nonneg (norm_nonneg z) hr.le)).mul_right
      _).mul_right _
  have hcont_term : ∀ j : ℕ, Continuous (term j) := fun j ↦ by
    dsimp only [term, circleMap]; fun_prop
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hsum_int : Summable fun j : ℕ ↦ ∫ θ in Ioc (-π) π, ‖term j θ‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hsum_bound.mul_left (2 * Real.pi))
    have hconst : (∫ _ in Ioc (-π) π,
        ((‖z‖ * r) ^ j / stieltjesMoment m α j) * (‖z‖ * r) ^ k * r ^ N) =
        (2 * Real.pi) *
          (((‖z‖ * r) ^ j / stieltjesMoment m α j) * (‖z‖ * r) ^ k * r ^ N) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hpi, smul_eq_mul]; ring
    rw [← hconst]
    exact setIntegral_mono_on (hcont_term j).norm.integrableOn_Ioc
      (integrableOn_const (hs := by simp)) measurableSet_Ioc fun θ _ ↦ hbound j θ
  rw [intervalIntegral.integral_of_le hpi]
  simp_rw [hterm_eq]
  have hlint_eq : (fun j : ℕ ↦ ∫⁻ θ in Ioc (-π) π, ‖term j θ‖ₑ) =
      fun j : ℕ ↦ ((∫ θ in Ioc (-π) π, ‖term j θ‖).toNNReal : ℝ≥0∞) := by
    ext j
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hcont_term j).integrableOn_Ioc]
    rfl
  have hsum_nnreal : Summable fun j : ℕ ↦ ((∫ θ in Ioc (-π) π, ‖term j θ‖).toNNReal : ℝ) :=
    NNReal.summable_coe.mpr hsum_int.toNNReal
  rw [integral_tsum (fun j ↦ (hcont_term j).aestronglyMeasurable)
    (by rw [hlint_eq]; exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hsum_nnreal),
    tsum_eq_single (k + N)]
  · dsimp only [term]
    have hpt : ∀ θ : ℝ,
        ((z * starRingEnd ℂ (circleMap 0 r θ)) ^ (k + N) /
            (stieltjesMoment m α (k + N) : ℂ)) *
          (starRingEnd ℂ z * circleMap 0 r θ) ^ k * (circleMap 0 r θ) ^ N =
        z ^ N * ((‖z‖ ^ (2 * k) : ℝ) : ℂ) *
          (((r ^ (2 * k + 2 * N) : ℝ) : ℂ) / (stieltjesMoment m α (k + N) : ℂ)) := fun θ ↦ by
      have hw : circleMap 0 r θ * starRingEnd ℂ (circleMap 0 r θ) = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', hnorm_cm θ, Complex.ofReal_pow]
      have hz : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      calc ((z * starRingEnd ℂ (circleMap 0 r θ)) ^ (k + N) /
              (stieltjesMoment m α (k + N) : ℂ)) *
              (starRingEnd ℂ z * circleMap 0 r θ) ^ k * (circleMap 0 r θ) ^ N
          = (z ^ N * (z * starRingEnd ℂ z) ^ k *
              (circleMap 0 r θ * starRingEnd ℂ (circleMap 0 r θ)) ^ (k + N)) /
              (stieltjesMoment m α (k + N) : ℂ) := by
            rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow, pow_add]; ring
        _ = z ^ N * ((‖z‖ ^ (2 * k) : ℝ) : ℂ) *
              (((r ^ (2 * k + 2 * N) : ℝ) : ℂ) / (stieltjesMoment m α (k + N) : ℂ)) := by
            rw [hz, hw]
            push_cast
            rw [← pow_mul, ← pow_mul, mul_add, mul_comm 2 k, mul_comm 2 N]; ring
    simp_rw [hpt]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hpi, Complex.real_smul]; ring
  · intro j hj
    dsimp only [term]
    have hpt : ∀ θ : ℝ,
        ((z * starRingEnd ℂ (circleMap 0 r θ)) ^ j / (stieltjesMoment m α j : ℂ)) *
          (starRingEnd ℂ z * circleMap 0 r θ) ^ k * (circleMap 0 r θ) ^ N =
        ((z ^ j * starRingEnd ℂ z ^ k * (r ^ (j + k + N) : ℂ)) /
          (stieltjesMoment m α j : ℂ)) *
          Complex.exp ((((k + N : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * θ) := fun θ ↦ by
      have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hcmc : starRingEnd ℂ (circleMap 0 r θ) =
          (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [hcm, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp [Complex.conj_I]
      have hexp_mul :
          Complex.exp ((j : ℂ) * -((θ : ℂ) * Complex.I)) *
            Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp ((N : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp ((((k + N : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hcmc, hcm]
      simp only [mul_pow, ← Complex.exp_nat_mul]
      calc (z ^ j * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * -((θ : ℂ) * Complex.I))) /
              (stieltjesMoment m α j : ℂ)) *
              (starRingEnd ℂ z ^ k *
                ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)))) *
              ((r : ℂ) ^ N * Complex.exp ((N : ℂ) * ((θ : ℂ) * Complex.I)))
          = ((z ^ j * starRingEnd ℂ z ^ k * ((r : ℂ) ^ j * (r : ℂ) ^ k * (r : ℂ) ^ N)) /
              (stieltjesMoment m α j : ℂ)) *
              (Complex.exp ((j : ℂ) * -((θ : ℂ) * Complex.I)) *
                Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp ((N : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
        _ = ((z ^ j * starRingEnd ℂ z ^ k * (r ^ (j + k + N) : ℂ)) /
              (stieltjesMoment m α j : ℂ)) *
              Complex.exp ((((k + N : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by
            rw [← pow_add, ← pow_add, hexp_mul]
    rw [← intervalIntegral.integral_of_le hpi]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [integral_exp_mul_complex
      (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero)]
    have hexp : Complex.exp ((((k + N : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * (π : ℂ)) =
        Complex.exp ((((k + N : ℤ) - (j : ℤ) : ℤ) : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨(k + N : ℤ) - (j : ℤ), by push_cast; ring⟩
    rw [hexp, sub_self, zero_div, mul_zero]

public section

/-- Angular mode preservation of the Berezin transform: for $f(w) = w^N g(|w|)$,
$(\mathcal B_{m,\alpha} f)(z) = z^N \frac{m\alpha^{2/m}}{2\pi H_\alpha(|z|^2)}
\sum_{k \ge 0} \frac{|z|^{2k}}{s_{k,\alpha} s_{k+N,\alpha}}
\int_{\mathbb C} |w|^{2k+2N} g(|w|)\,\mathrm{e}^{-\alpha|w|^m}\,dA(w)$
for all `m > 0`, `α > 0`, `N : ℕ`, and `z : ℂ`. -/
theorem berezinTransform_radialMode {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (N : ℕ)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable (fun w : ℂ ↦ g ‖w‖) volume)
    (hg_bd : ∃ C c : ℝ, 0 ≤ C ∧ c < α ∧ ∀ r : ℝ, 0 ≤ r → ‖g r‖ ≤ C * Real.exp (c * r ^ m))
    (z : ℂ) :
    berezinTransform m α (fun w : ℂ ↦ w ^ N * g ‖w‖) z =
      (z ^ N * ((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) /
        fockEntireSeries m α (‖z‖ ^ 2)) *
        ∑' k : ℕ,
          (((‖z‖ ^ (2 * k) : ℝ) : ℂ) /
            ((stieltjesMoment m α k : ℂ) * (stieltjesMoment m α (k + N) : ℂ))) *
            ∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) * g ‖w‖ * Real.exp (-α * ‖w‖ ^ m) := by
  obtain ⟨C, c, hC, hc, hg_le⟩ := hg_bd
  let α' : ℝ := (α - c) / 4
  have hα' : 0 < α' := by positivity
  obtain ⟨C₁, hC₁, hH_le⟩ := exists_fockEntireSeries_re_le_exp hm hα hα' (norm_nonneg z)
  let F : ℕ → ℂ → ℂ := fun k w ↦
    ((starRingEnd ℂ z * w) ^ k / (stieltjesMoment m α k : ℂ)) *
      fockEntireSeries m α (z * starRingEnd ℂ w) *
      (w ^ N * g ‖w‖ * Real.exp (-α * ‖w‖ ^ m))
  let b : ℕ → ℝ := fun k ↦
    (‖z‖ ^ k / stieltjesMoment m α k) *
      (1 + ((Nat.ceil ((k : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((k : ℝ) / m)))
  let D : ℂ → ℝ := fun w ↦ C * C₁ * ‖w‖ ^ N * Real.exp (-((α - c) / 2) * ‖w‖ ^ m)
  have hb_sum : Summable b := summable_rpow_mul_ceil_factorial hm hα hα' (norm_nonneg z)
  have hD_int : Integrable D volume :=
    ((integrable_norm_pow_mul_exp_neg_rpow hm (by positivity : 0 < (α - c) / 2) N).const_mul
      (C * C₁)).congr (ae_of_all _ fun w ↦ by dsimp only [D]; ring)
  have hF_bound : ∀ (k : ℕ) (w : ℂ), ‖F k w‖ ≤ b k * D w := by
    intro k w
    have hwk := rpow_le_ceil_factorial_mul_exp hm hα' (norm_nonneg w) k
    have hH1 : ‖fockEntireSeries m α (z * starRingEnd ℂ w)‖ ≤ C₁ * Real.exp (α' * ‖w‖ ^ m) := by
      have h1 := norm_fockEntireSeries_le_re hm hα (z * starRingEnd ℂ w)
      rw [norm_mul, Complex.norm_conj] at h1
      exact h1.trans (hH_le ‖w‖ (norm_nonneg w))
    have hg1 : ‖g ‖w‖‖ ≤ C * Real.exp (c * ‖w‖ ^ m) := hg_le ‖w‖ (norm_nonneg w)
    dsimp only [F, b, D]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (stieltjesMoment_pos hm hα k).le, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have hsm_nn : 0 ≤ ‖z‖ ^ k / stieltjesMoment m α k :=
      div_nonneg (pow_nonneg (norm_nonneg z) k) (stieltjesMoment_pos hm hα k).le
    have hexp : Real.exp (α' * ‖w‖ ^ m) * Real.exp (α' * ‖w‖ ^ m) *
        Real.exp (c * ‖w‖ ^ m) * Real.exp (-α * ‖w‖ ^ m) =
        Real.exp (-((α - c) / 2) * ‖w‖ ^ m) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; dsimp only [α']; congr 1; ring
    calc (‖z‖ ^ k * ‖w‖ ^ k / stieltjesMoment m α k) *
            ‖fockEntireSeries m α (z * starRingEnd ℂ w)‖ *
            (‖w‖ ^ N * ‖g ‖w‖‖ * Real.exp (-α * ‖w‖ ^ m))
        ≤ (‖z‖ ^ k / stieltjesMoment m α k) *
            ((1 + ((Nat.ceil ((k : ℝ) / m)).factorial : ℝ) /
              α' ^ (Nat.ceil ((k : ℝ) / m))) * Real.exp (α' * ‖w‖ ^ m)) *
            (C₁ * Real.exp (α' * ‖w‖ ^ m)) *
            (‖w‖ ^ N * (C * Real.exp (c * ‖w‖ ^ m)) * Real.exp (-α * ‖w‖ ^ m)) := by
          rw [show ‖z‖ ^ k * ‖w‖ ^ k / stieltjesMoment m α k =
              (‖z‖ ^ k / stieltjesMoment m α k) * ‖w‖ ^ k by ring]
          gcongr
      _ = ((‖z‖ ^ k / stieltjesMoment m α k) *
            (1 + ((Nat.ceil ((k : ℝ) / m)).factorial : ℝ) / α' ^ (Nat.ceil ((k : ℝ) / m)))) *
            (C * C₁ * ‖w‖ ^ N * (Real.exp (α' * ‖w‖ ^ m) * Real.exp (α' * ‖w‖ ^ m) *
              Real.exp (c * ‖w‖ ^ m) * Real.exp (-α * ‖w‖ ^ m))) := by ring
      _ = _ := by rw [hexp]
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k ↦ by
    have hH_cont : Continuous (fun w : ℂ ↦
        fockEntireSeries m α (z * starRingEnd ℂ w)) :=
      (differentiable_fockEntireSeries hm hα).continuous.comp
        (continuous_const.mul Complex.continuous_conj)
    have hexp_cont : Continuous (fun w : ℂ ↦ (Real.exp (-α * ‖w‖ ^ m) : ℂ)) := by
      have hrpow : Continuous (fun w : ℂ ↦ ‖w‖ ^ m) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
      fun_prop
    have h1 : Continuous fun w : ℂ ↦
        ((starRingEnd ℂ z * w) ^ k / (stieltjesMoment m α k : ℂ)) *
          fockEntireSeries m α (z * starRingEnd ℂ w) * w ^ N := by fun_prop
    exact (h1.aestronglyMeasurable.mul (hg_meas.mul hexp_cont.aestronglyMeasurable)).congr
      (ae_of_all _ fun w ↦ by dsimp only [F, Pi.mul_apply]; ring)
  have hF_int : ∀ k : ℕ, Integrable (F k) volume := fun k ↦
    (hD_int.const_mul (b k)).mono' (hF_meas k) (ae_of_all _ (hF_bound k))
  have hker_sum : ∀ w : ℂ,
      (berezinKernel m α z w : ℂ) * (w ^ N * g ‖w‖) =
        (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) /
          fockEntireSeries m α ((‖z‖ ^ 2 : ℝ) : ℂ)) *
          ∑' k : ℕ, F k w := fun w ↦ by
    have hnorm_sq : ((‖fockEntireSeries m α (z * starRingEnd ℂ w)‖ ^ 2 : ℝ) : ℂ) =
        fockEntireSeries m α (z * starRingEnd ℂ w) *
          starRingEnd ℂ (fockEntireSeries m α (z * starRingEnd ℂ w)) := by
      rw [Complex.ofReal_pow]; exact (Complex.mul_conj' _).symm
    have hconj_ser : starRingEnd ℂ (fockEntireSeries m α (z * starRingEnd ℂ w)) =
        ∑' k : ℕ, (starRingEnd ℂ z * w) ^ k / (stieltjesMoment m α k : ℂ) := by
      rw [fockEntireSeries_def, Complex.conj_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [map_div₀, map_pow, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    have hre_z : ((fockEntireSeries m α ((‖z‖ : ℂ) ^ 2)).re : ℂ) =
        fockEntireSeries m α ((‖z‖ : ℂ) ^ 2) := by
      have h := ofReal_fockEntireSeries_re m α (‖z‖ ^ 2)
      rw [Complex.ofReal_pow] at h
      exact h
    have hker : (berezinKernel m α z w : ℂ) =
        (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) /
          fockEntireSeries m α ((‖z‖ ^ 2 : ℝ) : ℂ)) *
          (fockEntireSeries m α (z * starRingEnd ℂ w) *
            (∑' k : ℕ, (starRingEnd ℂ z * w) ^ k / (stieltjesMoment m α k : ℂ)) *
            ((Real.exp (-α * ‖w‖ ^ m) : ℝ) : ℂ)) := by
      rw [berezinKernel_eq_fockEntireSeries hm hα z w]
      simp only [Complex.ofReal_mul, Complex.ofReal_div]
      rw [hnorm_sq, hconj_ser, hre_z]
      push_cast; ring
    rw [hker]
    calc (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) /
            fockEntireSeries m α ((‖z‖ ^ 2 : ℝ) : ℂ)) *
            (fockEntireSeries m α (z * starRingEnd ℂ w) *
              (∑' k : ℕ, (starRingEnd ℂ z * w) ^ k / (stieltjesMoment m α k : ℂ)) *
              ((Real.exp (-α * ‖w‖ ^ m) : ℝ) : ℂ)) *
            (w ^ N * g ‖w‖)
        = (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) /
            fockEntireSeries m α ((‖z‖ ^ 2 : ℝ) : ℂ)) *
            (fockEntireSeries m α (z * starRingEnd ℂ w) *
              (∑' k : ℕ, (starRingEnd ℂ z * w) ^ k / (stieltjesMoment m α k : ℂ)) *
              (w ^ N * g ‖w‖ * ((Real.exp (-α * ‖w‖ ^ m) : ℝ) : ℂ))) := by ring
      _ = (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ) /
            fockEntireSeries m α ((‖z‖ ^ 2 : ℝ) : ℂ)) *
            ∑' k : ℕ, F k w := by
          congr 1
          rw [← tsum_mul_left, ← tsum_mul_right]
          refine tsum_congr fun k ↦ ?_
          dsimp only [F]; ring
  rw [berezinTransform_def]
  simp_rw [hker_sum]
  rw [integral_const_mul, integral_tsum_of_bound hF_meas
    (fun k ↦ by dsimp only [b]; have := stieltjesMoment_pos hm hα k; positivity)
    hb_sum (fun w ↦ by dsimp only [D]; positivity) hD_int hF_bound]
  have hterm_eval : ∀ k : ℕ, (∫ w : ℂ, F k w) =
      z ^ N * (((‖z‖ ^ (2 * k) : ℝ) : ℂ) /
        ((stieltjesMoment m α k : ℂ) * (stieltjesMoment m α (k + N) : ℂ))) *
        ∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) * g ‖w‖ * Real.exp (-α * ‖w‖ ^ m) := by
    intro k
    have hint_rad : Integrable
        (fun w : ℂ ↦ ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) * g ‖w‖ * Real.exp (-α * ‖w‖ ^ m))
        volume := by
      have hdom2 : Integrable
          (fun w : ℂ ↦ C * (‖w‖ ^ (2 * k + 2 * N) * Real.exp (-(α - c) * ‖w‖ ^ m))) volume :=
        (integrable_norm_pow_mul_exp_neg_rpow hm (by linarith) (2 * k + 2 * N)).const_mul C
      have hc1 : Continuous (fun w : ℂ ↦
          ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) * (Real.exp (-α * ‖w‖ ^ m) : ℂ)) := by
        have hrpow : Continuous (fun w : ℂ ↦ ‖w‖ ^ m) :=
          continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
        fun_prop
      refine hdom2.mono' ((hc1.aestronglyMeasurable.mul hg_meas).congr (ae_of_all _ fun w ↦ by
        dsimp only [Pi.mul_apply]; ring)) (ae_of_all _ fun w ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hg1 : ‖g ‖w‖‖ ≤ C * Real.exp (c * ‖w‖ ^ m) := hg_le ‖w‖ (norm_nonneg w)
      calc ‖w‖ ^ (2 * k + 2 * N) * ‖g ‖w‖‖ * Real.exp (-α * ‖w‖ ^ m)
          ≤ ‖w‖ ^ (2 * k + 2 * N) * (C * Real.exp (c * ‖w‖ ^ m)) * Real.exp (-α * ‖w‖ ^ m) := by
            gcongr
        _ = C * (‖w‖ ^ (2 * k + 2 * N) * (Real.exp (c * ‖w‖ ^ m) * Real.exp (-α * ‖w‖ ^ m))) := by
            ring
        _ = C * (‖w‖ ^ (2 * k + 2 * N) * Real.exp (-(α - c) * ‖w‖ ^ m)) := by
            rw [← Real.exp_add]; ring_nf
    rw [(hF_int k).integral_eq_integral_circleMap 0, hint_rad.integral_eq_integral_circleMap 0,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hnorm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [circleMap, abs_of_pos hr]
    have hpt1 : ∀ θ : ℝ, F k (circleMap 0 r θ) =
        ((g r * Real.exp (-α * r ^ m)) / (stieltjesMoment m α k : ℂ)) *
          (fockEntireSeries m α (z * starRingEnd ℂ (circleMap 0 r θ)) *
            (starRingEnd ℂ z * circleMap 0 r θ) ^ k * (circleMap 0 r θ) ^ N) := fun θ ↦ by
      dsimp only [F]; rw [hnorm θ]; ring
    have hpt2 : (fun θ : ℝ ↦
        ((‖circleMap 0 r θ‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) * g ‖circleMap 0 r θ‖ *
          Real.exp (-α * ‖circleMap 0 r θ‖ ^ m)) =
        fun _ : ℝ ↦ ((r ^ (2 * k + 2 * N) : ℝ) : ℂ) * g r * Real.exp (-α * r ^ m) := by
      ext θ; rw [hnorm θ]
    rw [hpt2, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul]
    simp_rw [hpt1, intervalIntegral.integral_const_mul,
      circleIntegral_fockEntireSeries_mul_conj_monomials hm hα hr z k N]
    simp only [Complex.real_smul]; ring
  simp_rw [hterm_eval, mul_assoc (z ^ N), tsum_mul_left]; rw [Complex.ofReal_pow]; ring

/-- Explicit Berezin transform of the radial-power test function
$F_{N,\delta}(z) = z^N \mathrm{e}^{-\delta |z|^m}$:
$(\mathcal B_{m,\alpha} F_{N,\delta})(z) = \frac{z^N}{H_\alpha(|z|^2)}
\sum_{k \ge 0} \left(\frac{\alpha}{\alpha+\delta}\right)^{(2k+2N+2)/m}\frac{|z|^{2k}}{s_{k,\alpha}}$
for all `m > 0`, `α > 0`, `δ ≥ 0`, `N : ℕ`, and `z : ℂ`. -/
theorem berezinTransform_radialPowerTestFun {m α δ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hδ : 0 ≤ δ) (N : ℕ) (z : ℂ) :
    berezinTransform m α (radialPowerTestFun m δ N) z =
      (z ^ N / fockEntireSeries m α (‖z‖ ^ 2)) *
        ∑' k : ℕ,
          (((α / (α + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) *
            (((‖z‖ ^ (2 * k) : ℝ) : ℂ) / (stieltjesMoment m α k : ℂ)) := by
  have heq : radialPowerTestFun m δ N =
      fun w : ℂ ↦ w ^ N * ((Real.exp (-δ * ‖w‖ ^ m) : ℝ) : ℂ) := by
    ext w; rw [radialPowerTestFun_def]
  have hg_meas : AEStronglyMeasurable
      (fun w : ℂ ↦ ((Real.exp (-δ * ‖w‖ ^ m) : ℝ) : ℂ)) volume := by
    have hrpow : Continuous (fun w : ℂ ↦ ‖w‖ ^ m) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
    fun_prop
  have hg_bd : ∃ C c : ℝ, 0 ≤ C ∧ c < α ∧
      ∀ r : ℝ, 0 ≤ r → ‖((Real.exp (-δ * r ^ m) : ℝ) : ℂ)‖ ≤ C * Real.exp (c * r ^ m) := by
    refine ⟨1, 0, zero_le_one, hα, fun r hr ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, Real.exp_zero,
      one_mul, Real.exp_le_one_iff]
    have : 0 ≤ δ * r ^ m := mul_nonneg hδ (Real.rpow_nonneg hr m)
    linarith
  rw [heq, berezinTransform_radialMode hm hα N hg_meas hg_bd z]
  have hterm : ∀ k : ℕ,
      (((‖z‖ ^ (2 * k) : ℝ) : ℂ) /
          ((stieltjesMoment m α k : ℂ) * (stieltjesMoment m α (k + N) : ℂ))) *
        (∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
          ((Real.exp (-δ * ‖w‖ ^ m) : ℝ) : ℂ) * Real.exp (-α * ‖w‖ ^ m)) =
      (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ))⁻¹ *
        ((((α / (α + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) : ℝ) : ℂ) *
          (((‖z‖ ^ (2 * k) : ℝ) : ℂ) / (stieltjesMoment m α k : ℂ))) := by
    intro k
    have hint_eq : (∫ w : ℂ, ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
          ((Real.exp (-δ * ‖w‖ ^ m) : ℝ) : ℂ) * Real.exp (-α * ‖w‖ ^ m)) =
        ((∫ w : ℂ, ‖w‖ ^ (2 * (k + N : ℕ) : ℝ) * Real.exp (-(α + δ) * ‖w‖ ^ m) : ℝ) : ℂ) := by
      have hfn : (fun w : ℂ ↦ ((‖w‖ ^ (2 * k + 2 * N) : ℝ) : ℂ) *
            ((Real.exp (-δ * ‖w‖ ^ m) : ℝ) : ℂ) * Real.exp (-α * ‖w‖ ^ m)) =
          fun w : ℂ ↦ ((‖w‖ ^ (2 * (k + N : ℕ) : ℝ) *
            Real.exp (-(α + δ) * ‖w‖ ^ m) : ℝ) : ℂ) := by
        ext w
        rw [← Real.rpow_natCast ‖w‖ (2 * k + 2 * N), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          mul_assoc (‖w‖ ^ _), ← Real.exp_add]
        congr 2
        · congr 1; push_cast; ring
        · ring
      rw [hfn]; exact integral_ofReal
    rw [hint_eq, integral_norm_pow_mul_exp_neg_rpow hm
      (by linarith : (-2 : ℝ) < 2 * (k + N : ℕ)) (by positivity : 0 < α + δ)]
    have hreal :
        ((‖z‖ ^ (2 * k)) / (stieltjesMoment m α k * stieltjesMoment m α (k + N))) *
          (2 * Real.pi / m * (α + δ) ^ (-(2 * ((k + N : ℕ) : ℝ) + 2) / m) *
            Real.Gamma ((2 * ((k + N : ℕ) : ℝ) + 2) / m)) =
        (m * α ^ (2 / m) / (2 * Real.pi))⁻¹ *
          ((α / (α + δ)) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
            (‖z‖ ^ (2 * k) / stieltjesMoment m α k)) := by
      rw [stieltjesMoment_def m α (k + N)]
      have hG_ne : Real.Gamma ((2 * ((k + N : ℕ) : ℝ) + 2) / m) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hsm_k : stieltjesMoment m α k ≠ 0 := (stieltjesMoment_pos hm hα k).ne'
      have hα_neg : α ^ (-(2 * ((k + N : ℕ) : ℝ) / m)) =
          (α ^ (2 * ((k + N : ℕ) : ℝ) / m))⁻¹ := Real.rpow_neg hα.le _
      have hα_comb : α ^ (2 / m) * α ^ (2 * ((k + N : ℕ) : ℝ) / m) =
          α ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) := by
        rw [← Real.rpow_add hα]; congr 1; push_cast; ring
      have had_neg : (α + δ) ^ (-(2 * ((k + N : ℕ) : ℝ) + 2) / m) =
          ((α + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m))⁻¹ := by
        rw [← Real.rpow_neg (by positivity)]; congr 1; push_cast; ring
      rw [hα_neg, had_neg, Real.div_rpow hα.le (by positivity), div_eq_mul_inv]
      calc (‖z‖ ^ (2 * k) * (stieltjesMoment m α k *
              ((α ^ (2 * ((k + N : ℕ) : ℝ) / m))⁻¹ *
                Real.Gamma ((2 * ((k + N : ℕ) : ℝ) + 2) / m)))⁻¹) *
            (2 * Real.pi * m⁻¹ * ((α + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m))⁻¹ *
              Real.Gamma ((2 * ((k + N : ℕ) : ℝ) + 2) / m))
          = (‖z‖ ^ (2 * k) * (stieltjesMoment m α k)⁻¹) *
              (Real.Gamma ((2 * ((k + N : ℕ) : ℝ) + 2) / m) *
                (Real.Gamma ((2 * ((k + N : ℕ) : ℝ) + 2) / m))⁻¹) *
              (2 * Real.pi * m⁻¹) *
              (α ^ (2 * ((k + N : ℕ) : ℝ) / m) *
                ((α + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m))⁻¹) := by
            rw [mul_inv, mul_inv, inv_inv]; ring
        _ = (m * α ^ (2 / m) * (2 * Real.pi)⁻¹)⁻¹ *
              (α ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m) *
                ((α + δ) ^ ((2 * (k : ℝ) + 2 * (N : ℝ) + 2) / m))⁻¹ *
                (‖z‖ ^ (2 * k) * (stieltjesMoment m α k)⁻¹)) := by
            rw [mul_inv_cancel₀ hG_ne, mul_one, ← hα_comb]
            field_simp [hm.ne', Real.pi_pos.ne', hsm_k, hα.ne']
    exact_mod_cast hreal
  simp_rw [hterm, tsum_mul_left]
  have hpre_c : (((m * α ^ (2 / m) / (2 * Real.pi) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hpre_c]

/-! ### 3. Iterated Berezin Commutator and `L²(ℂ, dA)` Bridge -/

/-- Pointwise iterated Berezin commutator
$(\mathcal B_{m,\alpha}\mathcal B_{m,\beta} f - \mathcal B_{m,\beta}\mathcal B_{m,\alpha} f)(z)$
defined for all $m > 0$ and $\alpha, \beta > 0$. -/
def berezinIteratedDiff (m α β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  berezinTransform m α (berezinTransform m β f) z -
    berezinTransform m β (berezinTransform m α f) z

/-- Definitional unfolding of `berezinIteratedDiff`. -/
theorem berezinIteratedDiff_def (m α β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    berezinIteratedDiff m α β f z =
      berezinTransform m α (berezinTransform m β f) z -
        berezinTransform m β (berezinTransform m α f) z := by
  rw [berezinIteratedDiff]

/-- Vanishing of `berezinIteratedDiff` when `α = β`. -/
@[simp] theorem berezinIteratedDiff_self (m α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    berezinIteratedDiff m α α f z = 0 := by
  rw [berezinIteratedDiff_def, sub_self]

/-- Almost-everywhere agreement of the bounded $L^2(\mathbb C, dA)$ commutator `berezinCommutator`
with the pointwise iterated integral operator `berezinIteratedDiff` for `2 ≤ m`. -/
theorem coeFn_berezinCommutator_eq_berezinIteratedDiff {m α β : ℝ} (hm : 2 ≤ m)
    (hα : 0 < α) (hβ : 0 < β) (u : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ))
    {f : ℂ → ℂ} (huf : (u : ℂ → ℂ) =ᵐ[volume] f) :
    (berezinCommutator m α β hm hα hβ u : ℂ → ℂ) =ᵐ[volume] berezinIteratedDiff m α β f := by
  have hstep : ∀ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      (berezinTransformCLM m γ₁ hm hγ₁ (berezinTransformCLM m γ₂ hm hγ₂ u) : ℂ → ℂ) =ᵐ[volume]
        berezinTransform m γ₁ (berezinTransform m γ₂ f) := by
    intro γ₁ γ₂ hγ₁ hγ₂
    have hinner : ∀ w : ℂ, berezinTransform m γ₂ u w = berezinTransform m γ₂ f w := fun w ↦ by
      rw [berezinTransform_def, berezinTransform_def]
      exact integral_congr_ae (huf.mono fun x hx ↦ by dsimp only; rw [hx])
    have hclm2 : (berezinTransformCLM m γ₂ hm hγ₂ u : ℂ → ℂ) =ᵐ[volume]
        berezinTransform m γ₂ f :=
      (coeFn_berezinTransformCLM m γ₂ hm hγ₂ u).mono fun w hw ↦ by rw [hw, hinner w]
    filter_upwards [coeFn_berezinTransformCLM m γ₁ hm hγ₁
      (berezinTransformCLM m γ₂ hm hγ₂ u)] with z hz
    rw [hz, berezinTransform_def, berezinTransform_def]
    exact integral_congr_ae (hclm2.mono fun w hw ↦ by dsimp only; rw [hw])
  rw [berezinCommutator_def, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_sub
      (berezinTransformCLM m α hm hα (berezinTransformCLM m β hm hβ u))
      (berezinTransformCLM m β hm hβ (berezinTransformCLM m α hm hα u)),
    hstep α β hα hβ, hstep β α hβ hα] with z hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, berezinIteratedDiff_def]

end

private lemma gaussian_square_completion {α β : ℝ} (hαβ : α + β ≠ 0) (z u w : ℂ) :
    α * ‖z - u‖ ^ 2 + β * ‖u - w‖ ^ 2 =
      (α + β) *
        ‖u - (((α / (α + β) : ℝ) : ℂ) * z + ((β / (α + β) : ℝ) : ℂ) * w)‖ ^ 2 +
        (α * β / (α + β)) * ‖z - w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp [hαβ]; ring

private lemma integral_berezinKernel_two_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z w : ℂ) :
    (∫ u : ℂ, berezinKernel 2 α z u * berezinKernel 2 β u w) =
      berezinKernel 2 (α * β / (α + β)) z w := by
  have hαβ : 0 < α + β := by linarith
  have hγ : 0 < α * β / (α + β) := by positivity
  let c : ℂ := ((α / (α + β) : ℝ) : ℂ) * z + ((β / (α + β) : ℝ) : ℂ) * w
  have hpt : ∀ u : ℂ, berezinKernel 2 α z u * berezinKernel 2 β u w =
      ((α / Real.pi) * (β / Real.pi) * Real.exp (-(α * β / (α + β)) * ‖z - w‖ ^ 2)) *
        Real.exp (-(α + β) * ‖u - c‖ ^ 2) := fun u ↦ by
    rw [berezinKernel_two hα z u, berezinKernel_two hβ u w]
    have hsq := gaussian_square_completion hαβ.ne' z u w
    have hexp : Real.exp (-α * ‖z - u‖ ^ 2) * Real.exp (-β * ‖u - w‖ ^ 2) =
        Real.exp (-(α * β / (α + β)) * ‖z - w‖ ^ 2) * Real.exp (-(α + β) * ‖u - c‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c]; linarith
    calc (α / Real.pi * Real.exp (-α * ‖z - u‖ ^ 2)) *
            (β / Real.pi * Real.exp (-β * ‖u - w‖ ^ 2))
        = (α / Real.pi) * (β / Real.pi) *
            (Real.exp (-α * ‖z - u‖ ^ 2) * Real.exp (-β * ‖u - w‖ ^ 2)) := by ring
      _ = ((α / Real.pi) * (β / Real.pi) * Real.exp (-(α * β / (α + β)) * ‖z - w‖ ^ 2)) *
            Real.exp (-(α + β) * ‖u - c‖ ^ 2) := by rw [hexp]; ring
  simp_rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun v : ℂ ↦
    Real.exp (-(α + β) * ‖v‖ ^ 2)) c]
  have hint : (∫ v : ℂ, Real.exp (-(α + β) * ‖v‖ ^ 2)) = Real.pi / (α + β) := by
    have h := integral_norm_pow_mul_exp_neg_rpow zero_lt_two (by norm_num : (-2 : ℝ) < 0) hαβ
    simp only [Real.rpow_zero, one_mul, zero_add, Real.rpow_two] at h
    rw [h, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
      show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    field_simp [hαβ.ne']
  rw [hint, berezinKernel_two hγ z w]; field_simp [Real.pi_pos.ne', hαβ.ne']

private lemma integrable_berezinKernel_two_mul_norm {γ : ℝ} (hγ : 0 < γ) (z : ℂ)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume : Measure ℂ)) :
    Integrable (fun w : ℂ ↦ berezinKernel 2 γ z w * ‖f w‖) volume := by
  rw [show berezinKernel 2 γ z = fun w : ℂ ↦ (γ / Real.pi) * Real.exp (-γ * ‖z - w‖ ^ 2) from
    funext (berezinKernel_two hγ z)]
  have hker_sq : Integrable (fun w : ℂ ↦ ((γ / Real.pi) * Real.exp (-γ * ‖z - w‖ ^ 2)) ^ 2)
      volume := by
    have heq : (fun w : ℂ ↦ ((γ / Real.pi) * Real.exp (-γ * ‖z - w‖ ^ 2)) ^ 2) =
        fun w : ℂ ↦ (γ / Real.pi) ^ 2 * Real.exp (-(2 * γ) * ‖w - z‖ ^ 2) := by
      ext w; rw [mul_pow, ← Real.exp_nat_mul, norm_sub_rev]; congr 2; push_cast; ring
    rw [heq]
    have h0 :=
      (integrable_norm_pow_mul_exp_neg_rpow zero_lt_two (by positivity : 0 < 2 * γ) 0).const_mul
        ((γ / Real.pi) ^ 2)
    exact (h0.comp_sub_right z).congr (ae_of_all _ fun w ↦ by simp)
  have hf_sq : Integrable (fun w : ℂ ↦ ‖f w‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hcont : Continuous (fun w : ℂ ↦ (γ / Real.pi) * Real.exp (-γ * ‖z - w‖ ^ 2)) := by fun_prop
  refine (hker_sq.add hf_sq).mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable.norm)
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg ((γ / Real.pi) * Real.exp (-γ * ‖z - w‖ ^ 2) - ‖f w‖)]

public section

/-- Gaussian convolution commutativity at `m = 2`: for all `α > 0`, `β > 0`, and
`f ∈ L²(ℂ, dA)`, `berezinIteratedDiff 2 α β f z = 0` everywhere on `ℂ`. -/
theorem berezinIteratedDiff_two_eq_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℂ → ℂ} (hf : MemLp f 2 (volume : Measure ℂ)) (z : ℂ) :
    berezinIteratedDiff 2 α β f z = 0 := by
  have hstep : ∀ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      berezinTransform 2 γ₁ (berezinTransform 2 γ₂ f) z =
        berezinTransform 2 (γ₁ * γ₂ / (γ₁ + γ₂)) f z := by
    intro γ₁ γ₂ hγ₁ hγ₂
    let γ₁₂ := γ₁ * γ₂ / (γ₁ + γ₂)
    have hγ₁₂ : 0 < γ₁₂ := by positivity
    have hk1_eq : ∀ u : ℂ, (berezinKernel 2 γ₁ z u : ℂ) =
        (((γ₁ / Real.pi) * Real.exp (-γ₁ * ‖z - u‖ ^ 2) : ℝ) : ℂ) := fun u ↦ by
      rw [berezinKernel_two hγ₁ z u]
    have hk2_eq : ∀ u w : ℂ, (berezinKernel 2 γ₂ u w : ℂ) =
        (((γ₂ / Real.pi) * Real.exp (-γ₂ * ‖u - w‖ ^ 2) : ℝ) : ℂ) := fun u w ↦ by
      rw [berezinKernel_two hγ₂ u w]
    let Φ : ℂ × ℂ → ℂ := fun p ↦
      (berezinKernel 2 γ₁ z p.1 : ℂ) * ((berezinKernel 2 γ₂ p.1 p.2 : ℂ) * f p.2)
    have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) := by
      have hk1 : Continuous (fun p : ℂ × ℂ ↦ (berezinKernel 2 γ₁ z p.1 : ℂ)) := by
        simp_rw [hk1_eq]; fun_prop
      have hk2 : Continuous (fun p : ℂ × ℂ ↦ (berezinKernel 2 γ₂ p.1 p.2 : ℂ)) := by
        simp_rw [hk2_eq]; fun_prop
      exact ((hk1.mul hk2).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_snd (μ := volume))).congr
        (ae_of_all _ fun p ↦ by dsimp only [Φ, Pi.mul_apply]; ring)
    have hΦ_int : Integrable Φ (volume.prod volume) := by
      rw [integrable_prod_iff' hΦ_meas]
      refine ⟨ae_of_all _ fun w ↦ ?_, ?_⟩
      · have hint_u : Integrable (fun u : ℂ ↦ berezinKernel 2 γ₁ z u * berezinKernel 2 γ₂ u w)
            volume := by
          refine Integrable.of_integral_ne_zero ?_
          rw [integral_berezinKernel_two_mul hγ₁ hγ₂ z w, berezinKernel_two hγ₁₂ z w]; positivity
        have hm_u : AEStronglyMeasurable (fun u : ℂ ↦ Φ (u, w)) volume := by
          have hc : Continuous (fun u : ℂ ↦
              (berezinKernel 2 γ₁ z u : ℂ) * (berezinKernel 2 γ₂ u w : ℂ)) := by
            simp_rw [hk1_eq, hk2_eq]; fun_prop
          exact (hc.mul_const (f w)).aestronglyMeasurable.congr
            (ae_of_all _ fun u ↦ by dsimp only [Φ]; ring)
        refine (hint_u.mul_const ‖f w‖).mono' hm_u (ae_of_all _ fun u ↦ ?_)
        dsimp only [Φ]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (berezinKernel_nonneg zero_lt_two hγ₁ z u),
          Real.norm_of_nonneg (berezinKernel_nonneg zero_lt_two hγ₂ u w)]
        ring_nf; rfl
      · have hpt_int : ∀ w : ℂ,
            (∫ u : ℂ, ‖Φ (u, w)‖) = berezinKernel 2 γ₁₂ z w * ‖f w‖ := fun w ↦ by
          have hpt : (fun u : ℂ ↦ ‖Φ (u, w)‖) =
              fun u : ℂ ↦ (berezinKernel 2 γ₁ z u * berezinKernel 2 γ₂ u w) * ‖f w‖ := by
            ext u; dsimp only [Φ]
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (berezinKernel_nonneg zero_lt_two hγ₁ z u),
              Real.norm_of_nonneg (berezinKernel_nonneg zero_lt_two hγ₂ u w)]; ring
          rw [hpt, integral_mul_const, integral_berezinKernel_two_mul hγ₁ hγ₂ z w]
        exact (integrable_berezinKernel_two_mul_norm hγ₁₂ z hf).congr
          (ae_of_all _ fun w ↦ (hpt_int w).symm)
    simp_rw [berezinTransform_def]
    have hpull : (fun u : ℂ ↦ (berezinKernel 2 γ₁ z u : ℂ) *
          ∫ w : ℂ, (berezinKernel 2 γ₂ u w : ℂ) * f w) =
        fun u : ℂ ↦ ∫ w : ℂ, Φ (u, w) := by
      ext u; exact integral_const_mul _ _ |>.symm
    rw [hpull, integral_integral_swap hΦ_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hpt2 : (fun u : ℂ ↦ Φ (u, w)) =
        fun u : ℂ ↦ ((berezinKernel 2 γ₁ z u * berezinKernel 2 γ₂ u w : ℝ) : ℂ) * f w := by
      ext u; dsimp only [Φ]; push_cast; ring
    simp_rw [hpt2, integral_mul_const]
    have hre_int : (∫ u : ℂ, ((berezinKernel 2 γ₁ z u * berezinKernel 2 γ₂ u w : ℝ) : ℂ)) =
        ((∫ u : ℂ, berezinKernel 2 γ₁ z u * berezinKernel 2 γ₂ u w : ℝ) : ℂ) :=
      integral_ofReal
    rw [hre_int, integral_berezinKernel_two_mul hγ₁ hγ₂ z w]
  rw [berezinIteratedDiff_def, hstep α β hα hβ, hstep β α hβ hα, mul_comm α β, add_comm α β,
    sub_self]

end

end

end Papers.arxiv_2610_33937

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xucheng Bu, Lihua Feng, Lu Lu, Rongrong Lu,
   "A Spectral Hilton--Milner--Frankl Theorem for $t$-Intersecting Families", arXiv:2608.06810,
   https://arxiv.org/abs/2608.06810. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06810/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_06810.Defs

import PaperLib.NumberTheory.ExponentialEquation.Catalan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Absorption Inequalities, Phase Transition `κ_t`, and Asymptotics (`arXiv:2608.06810`)

Formalizes the absorption lemma (`lem:absorption`), the asymptotic log-ratio function `Φ_t`,
the existence, uniqueness, sign classification, and asymptotic expansion of `κ_t`, and the
appendix proof that `κ_t ∉ ℤ` via Mihăilescu's Catalan theorem.

## Main declarations

- Section 4 absorption inequalities (standard Lean axioms):
  `lossS_ge_constP_div`, `lossS_pos`, `lossT_ge_constP_div`, `lossT_pos`,
  `absorption_inequalities`.
- Phase function `Φ_t` and transition root `κ_t` (standard Lean axioms):
  `constA0_div_constH0_eq_exp`, `phiFun_eq_zero_iff_transition`, `phiFun_strictAntiOn`,
  `phiFun_pos_on_Ioc`, `tendsto_phiFun_atTop`, `existsUnique_phiFun_eq_zero`,
  `existsUnique_transition_eq`, `kappaTransition`, `kappaTransition_gt_add_two`,
  `phiFun_kappaTransition`, `kappaTransition_unique`, `phiFun_pos_of_lt_kappa`,
  `phiFun_neg_of_gt_kappa`, `phiFun_pos_of_le_floor`, `kappaTransition_asymptotic`.
- Appendix non-integrality (`Nat.mihailescu_catalan`):
  `kappaTransition_not_int`, `phiFun_pos_of_le_floor_kappa`, `phiFun_neg_of_ceil_le_kappa`.

## Source correspondence

`SpectraHMFtheoremFinal.tex` (`arXiv:2608.06810`):
-  (--):
  `lossS_ge_constP_div`, `lossT_ge_constP_div`, `absorption_inequalities`.
- , , :
  `constA0_div_constH0_eq_exp`, `phiFun_strictAntiOn`, `phiFun_pos_on_Ioc`,
  `tendsto_phiFun_atTop`, `existsUnique_phiFun_eq_zero`, `kappaTransition`,
  `kappaTransition_asymptotic`.
- : `kappaTransition_not_int`, `phiFun_pos_of_le_floor_kappa`,
  `phiFun_neg_of_ceil_le_kappa`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06810

/-! ### 1. Section 4 Absorption Lemma (`lem:absorption`, standard Lean axioms) -/

section Absorption

private lemma cast_sub_add_one {a b : ℕ} (h : b ≤ a) :
    ((a - b + 1 : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) + 1 := by
  have h1 : b ≤ a := h
  rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_one]

private lemma constZ_le_mul_constP {k t : ℕ} (hk : 3 ≤ k) (htk : t + 2 ≤ k) :
    constZ (k - t - 1) k ≤ (k : ℝ) * constP (k - t - 1) k := by
  set d := k - t - 1
  have hd1 : 1 ≤ d := by omega
  have hdk : d ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hP_pos := constP_pos (d := d) (by omega : 1 ≤ k)
  rw [constZ_def, constP_def]
  have hfact : (k.factorial : ℝ) / ((d - 1).factorial : ℝ) =
      (d : ℝ) * ((k.factorial : ℝ) / (d.factorial : ℝ)) := by
    have hdf : d.factorial = d * (d - 1).factorial :=
      (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
    have hdm_ne : ((d - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    rw [hdf, Nat.cast_mul]
    field_simp
  have hrpow : ((d - 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (k : ℝ)) ≤
      (d : ℝ) ^ ((d : ℝ) / (k : ℝ)) := by
    rcases eq_or_lt_of_le hd1 with hd_eq | hd_gt
    · rw [← hd_eq]
      norm_num
    · have hdm1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ d - 1)
      have hdm_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (by omega : d - 1 ≤ d)
      have hexp_le : ((d - 1 : ℕ) : ℝ) / (k : ℝ) ≤ (d : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right hdm_le hk_pos.le
      have h1 : ((d - 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (k : ℝ)) ≤
          ((d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hdm1 hexp_le
      have h2 : ((d - 1 : ℕ) : ℝ) ^ ((d : ℝ) / (k : ℝ)) ≤ (d : ℝ) ^ ((d : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hdm_le (by positivity)
      exact h1.trans h2
  have hZ_le_dP :
      (k.factorial : ℝ) / ((d - 1).factorial : ℝ) * (k : ℝ)⁻¹ *
        ((d - 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (k : ℝ)) ≤
      (d : ℝ) * ((k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹ *
        (d : ℝ) ^ ((d : ℝ) / (k : ℝ))) := by
    rw [hfact]
    calc
      (d : ℝ) * ((k.factorial : ℝ) / (d.factorial : ℝ)) * (k : ℝ)⁻¹ *
          ((d - 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (k : ℝ))
        = (d : ℝ) * ((k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹) *
            ((d - 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (k : ℝ)) := by ring
      _ ≤ (d : ℝ) * ((k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹) *
            (d : ℝ) ^ ((d : ℝ) / (k : ℝ)) := by gcongr
      _ = (d : ℝ) * ((k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹ *
            (d : ℝ) ^ ((d : ℝ) / (k : ℝ))) := by ring
  have hdk_real : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
  have hP_raw : 0 ≤ (k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹ *
      (d : ℝ) ^ ((d : ℝ) / (k : ℝ)) := by
    rw [constP_def] at hP_pos
    exact hP_pos.le
  calc
    (k.factorial : ℝ) / ((d - 1).factorial : ℝ) * (k : ℝ)⁻¹ *
        ((d - 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (k : ℝ))
      ≤ (d : ℝ) * ((k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹ *
          (d : ℝ) ^ ((d : ℝ) / (k : ℝ))) := hZ_le_dP
    _ ≤ (k : ℝ) * ((k.factorial : ℝ) / (d.factorial : ℝ) * (k : ℝ)⁻¹ *
          (d : ℝ) ^ ((d : ℝ) / (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hdk_real hP_raw

private lemma constP_le_constH0 {k t : ℕ} (htk : t + 2 ≤ k) :
    constP (k - t - 1) k ≤ constH0 k t := by
  rw [constH0_def]
  have hP := constP_pos (d := k - t - 1) (by omega : 1 ≤ k)
  have hq1 : (1 : ℝ) ≤ ((k - t + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k - t + 1)
  have hrpow : (1 : ℝ) ≤ ((k - t + 1 : ℕ) : ℝ) ^ thetaVal k :=
    Real.one_le_rpow hq1 (thetaVal_nonneg (by omega : 1 ≤ k))
  simpa using mul_le_mul_of_nonneg_left hrpow hP.le

private lemma constH0_le_mul_constP {k t : ℕ} (ht1 : 1 ≤ t) (htk : t + 2 ≤ k) :
    constH0 k t ≤ (k : ℝ) * constP (k - t - 1) k := by
  rw [constH0_def]
  have hP := constP_pos (d := k - t - 1) (by omega : 1 ≤ k)
  have hq1 : (1 : ℝ) ≤ ((k - t + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k - t + 1)
  have hqk : ((k - t + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (by omega : k - t + 1 ≤ k)
  have hrpow : ((k - t + 1 : ℕ) : ℝ) ^ thetaVal k ≤ (k : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hq1 (thetaVal_le_one k)
    rw [Real.rpow_one] at h1
    exact h1.trans hqk
  calc
    constP (k - t - 1) k * ((k - t + 1 : ℕ) : ℝ) ^ thetaVal k
      ≤ constP (k - t - 1) k * (k : ℝ) := mul_le_mul_of_nonneg_left hrpow hP.le
    _ = (k : ℝ) * constP (k - t - 1) k := mul_comm _ _

/-- Lower bound `Δ_S ≥ P / k` for the star-kernel deletion loss. -/
theorem lossS_ge_constP_div {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k) :
    constP (k - t - 1) k / (k : ℝ) ≤ lossS k t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP := constP_pos (d := k - t - 1) (by omega : 1 ≤ k)
  have ha1 : (1 : ℝ) ≤ ((k - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - t)
  have hab : ((k - t : ℕ) : ℝ) < ((k - t + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k - t < k - t + 1)
  have hba : ((k - t + 1 : ℕ) : ℝ) - ((k - t : ℕ) : ℝ) = 1 := by
    have hb_eq : ((k - t + 1 : ℕ) : ℝ) = ((k - t : ℕ) : ℝ) + 1 := by
      push_cast; rfl
    rw [hb_eq]
    ring
  have hbk : ((k - t + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (by omega : k - t + 1 ≤ k)
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ thetaVal k)
      (Set.Icc ((k - t : ℕ) : ℝ) ((k - t + 1 : ℕ) : ℝ)) := by
    refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
    linarith [hx.1, ha1]
  have hderiv : ∀ x ∈ Set.Ioo ((k - t : ℕ) : ℝ) ((k - t + 1 : ℕ) : ℝ),
      HasDerivAt (fun y : ℝ ↦ y ^ thetaVal k) (thetaVal k * x ^ (thetaVal k - 1)) x := by
    intro x hx
    have hx_ne : x ≠ 0 := by linarith [hx.1, ha1]
    exact ((hasDerivAt_id' x).rpow_const (Or.inl hx_ne)).congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont hderiv
  have hdiff : ((k - t + 1 : ℕ) : ℝ) ^ thetaVal k - ((k - t : ℕ) : ℝ) ^ thetaVal k =
      thetaVal k * ξ ^ (thetaVal k - 1) := by
    rw [hba, div_one] at hslope
    exact hslope.symm
  have hξ_pos : 0 < ξ := by linarith [hξ.1, ha1]
  have hξ_le_k : ξ ≤ (k : ℝ) := hξ.2.le.trans hbk
  have hexp_eq : thetaVal k - 1 = -(1 / (k : ℝ)) := by
    rw [thetaVal_def]
    field_simp
    ring
  have hξ_rpow : (k : ℝ) ^ (-(1 / (k : ℝ))) ≤ ξ ^ (thetaVal k - 1) := by
    rw [hexp_eq]
    exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le_k (neg_nonpos.mpr (by positivity))
  have hk_le_two_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hk_rpow_le_two : (k : ℝ) ^ (1 / (k : ℝ)) ≤ 2 := by
    have h2 : ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
      have hne : (k : ℝ) ≠ 0 := hk_pos.ne'
      simp [hne]
    calc
      (k : ℝ) ^ (1 / (k : ℝ)) ≤ ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow hk_pos.le hk_le_two_pow (by positivity)
      _ = 2 := h2
  have hk_sub_one : (2 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hinv_le : 1 ≤ ((k : ℝ) - 1) * (k : ℝ) ^ (-(1 / (k : ℝ))) := by
    have hpos_rpow : 0 < (k : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hk_pos _
    rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, le_div_iff₀ hpos_rpow, one_mul]
    exact hk_rpow_le_two.trans hk_sub_one
  have htheta_rpow : 1 / (k : ℝ) ≤ thetaVal k * (k : ℝ) ^ (-(1 / (k : ℝ))) := by
    rw [thetaVal_def, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk_pos]
    exact hinv_le
  have hgap : 1 / (k : ℝ) ≤
      ((k - t + 1 : ℕ) : ℝ) ^ thetaVal k - ((k - t : ℕ) : ℝ) ^ thetaVal k := by
    rw [hdiff]
    calc
      1 / (k : ℝ) ≤ thetaVal k * (k : ℝ) ^ (-(1 / (k : ℝ))) := htheta_rpow
      _ ≤ thetaVal k * ξ ^ (thetaVal k - 1) :=
        mul_le_mul_of_nonneg_left hξ_rpow (thetaVal_nonneg (by omega : 1 ≤ k))
  rw [lossS_def, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hgap hP.le

/-- Positivity `0 < Δ_S` of the star-kernel deletion loss. -/
theorem lossS_pos {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k) : 0 < lossS k t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP := constP_pos (d := k - t - 1) (by omega : 1 ≤ k)
  exact (div_pos hP hk_pos).trans_le (lossS_ge_constP_div hk ht1 htk)

/-- Lower bound `Δ_T ≥ P / k` for the complete-kernel deletion loss. -/
theorem lossT_ge_constP_div {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k) :
    constP (k - t - 1) k / (k : ℝ) ≤ lossT k t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP := constP_pos (d := k - t - 1) (by omega : 1 ≤ k)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hr_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hr_eq : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; rfl
  have hr1_le : ((t + 1 : ℕ) : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : t + 1 ≤ t + 2)
  have hexp1_nn : 0 ≤ 1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ) := by
    have : ((t + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ k)
    rw [sub_nonneg, div_le_one hk_pos]
    exact this
  have hterm1 : ((t + 1 : ℕ) : ℝ) ≤
      ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) *
        ((t + 2 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    have hpow_le : ((t + 1 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) ≤
        ((t + 2 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow hr_pos.le hr1_le hexp1_nn
    calc
      ((t + 1 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = ((t + 1 : ℕ) : ℝ) ^
            (((t + 1 : ℕ) : ℝ) / (k : ℝ) + (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ))) := by
          congr 1; ring
      _ = ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) *
            ((t + 1 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          Real.rpow_add hr_pos _ _
      _ ≤ ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) *
            ((t + 2 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hw2_nn : 0 ≤ (t : ℝ) / (k : ℝ) := by positivity
  have hw1_nn : 0 ≤ 1 - (t : ℝ) / (k : ℝ) := by
    have : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : t ≤ k)
    rw [sub_nonneg, div_le_one hk_pos]
    exact this
  have hw_sum : (1 - (t : ℝ) / (k : ℝ)) + (t : ℝ) / (k : ℝ) = 1 := by ring
  have hterm2 : ((t + 1 : ℕ) : ℝ) ^ (1 - (t : ℝ) / (k : ℝ)) * (t : ℝ) ^ ((t : ℝ) / (k : ℝ)) ≤
      ((t + 1 : ℕ) : ℝ) - (t : ℝ) / (k : ℝ) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw1_nn hw2_nn hr_pos.le ht_pos.le hw_sum
    have harith : (1 - (t : ℝ) / (k : ℝ)) * ((t + 1 : ℕ) : ℝ) + (t : ℝ) / (k : ℝ) * (t : ℝ) =
        ((t + 1 : ℕ) : ℝ) - (t : ℝ) / (k : ℝ) := by
      rw [hr_eq]
      ring
    exact hgm.trans_eq harith
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have hgap : 1 / (k : ℝ) ≤
      ((t + 1 : ℕ) : ℝ) ^ (((t + 1 : ℕ) : ℝ) / (k : ℝ)) *
        ((t + 2 : ℕ) : ℝ) ^ (1 - ((t + 1 : ℕ) : ℝ) / (k : ℝ)) -
      ((t + 1 : ℕ) : ℝ) ^ (1 - (t : ℝ) / (k : ℝ)) * (t : ℝ) ^ ((t : ℝ) / (k : ℝ)) := by
    have htk_ge : 1 / (k : ℝ) ≤ (t : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right ht_ge1 hk_pos.le
    linarith
  rw [lossT_def, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hgap hP.le

/-- Positivity `0 < Δ_T` of the complete-kernel deletion loss. -/
theorem lossT_pos {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k) : 0 < lossT k t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP := constP_pos (d := k - t - 1) (by omega : 1 ≤ k)
  exact (div_pos hP hk_pos).trans_le (lossT_ge_constP_div hk ht1 htk)

/-- Numerical power estimate `16 ≤ 100 ^ θ` for `k ≥ 3`. -/
theorem sixteen_le_hundred_rpow_theta {k : ℕ} (hk : 3 ≤ k) :
    (16 : ℝ) ≤ (100 : ℝ) ^ thetaVal k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have htheta_ge : (2 : ℝ) / 3 ≤ thetaVal k := by
    rw [thetaVal_def, le_div_iff₀ hk_pos]
    linarith
  have h1 : (16 : ℝ) ≤ (100 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hpow : (16 : ℝ) ^ (3 : ℕ) ≤ ((100 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((100 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) htheta_ge)

private lemma rpow_theta_lower {n k : ℕ} (hk : 3 ≤ k) (hn : 100 * 2 ^ k * k ^ 7 ≤ n) :
    8 * (2 : ℝ) ^ k * (k : ℝ) ^ 4 ≤ (n : ℝ) ^ thetaVal k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have htheta_nn : 0 ≤ thetaVal k := thetaVal_nonneg (by omega : 1 ≤ k)
  have htheta_ge : (2 : ℝ) / 3 ≤ thetaVal k := by
    rw [thetaVal_def, le_div_iff₀ hk_pos]
    linarith
  have hn_real : (100 : ℝ) * (2 : ℝ) ^ k * (k : ℝ) ^ 7 ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hbase : ((100 : ℝ) * (2 : ℝ) ^ k * (k : ℝ) ^ 7) ^ thetaVal k ≤ (n : ℝ) ^ thetaVal k :=
    Real.rpow_le_rpow (by positivity) hn_real htheta_nn
  have hmul : ((100 : ℝ) * (2 : ℝ) ^ k * (k : ℝ) ^ 7) ^ thetaVal k =
      (100 : ℝ) ^ thetaVal k * ((2 : ℝ) ^ k) ^ thetaVal k * ((k : ℝ) ^ 7) ^ thetaVal k := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have h2pow : ((2 : ℝ) ^ k) ^ thetaVal k = (2 : ℝ) ^ k / 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), thetaVal_def]
    have hne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hmul_div : (k : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) = (k : ℝ) - 1 := by
      field_simp
    rw [hmul_div, Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
  have hkpow : (k : ℝ) ^ 4 ≤ ((k : ℝ) ^ 7) ^ thetaVal k := by
    rw [← Real.rpow_natCast (k : ℝ) 7, ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (k : ℝ) 4]
    refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
    push_cast
    linarith
  have h16 := sixteen_le_hundred_rpow_theta hk
  calc
    8 * (2 : ℝ) ^ k * (k : ℝ) ^ 4
      = 16 * ((2 : ℝ) ^ k / 2) * (k : ℝ) ^ 4 := by ring
    _ ≤ (100 : ℝ) ^ thetaVal k * ((2 : ℝ) ^ k / 2) * (k : ℝ) ^ 4 := by
        gcongr
    _ = (100 : ℝ) ^ thetaVal k * ((2 : ℝ) ^ k) ^ thetaVal k * (k : ℝ) ^ 4 := by
        rw [h2pow]
    _ ≤ (100 : ℝ) ^ thetaVal k * ((2 : ℝ) ^ k) ^ thetaVal k * ((k : ℝ) ^ 7) ^ thetaVal k := by
        gcongr
    _ = ((100 : ℝ) * (2 : ℝ) ^ k * (k : ℝ) ^ 7) ^ thetaVal k := hmul.symm
    _ ≤ (n : ℝ) ^ thetaVal k := hbase

private lemma luBound_le_four_sq {k d u : ℕ} (hk : 3 ≤ k) (hdk : d ≤ k) (huk : u ≤ k + 1) :
    luBound d k u ≤ 4 * (k : ℝ) ^ 2 := by
  rw [luBound_def]
  have hd : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
  have hu : (u : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast huk
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have htheta : thetaVal k ≤ 1 := thetaVal_le_one k
  have htheta_nn : 0 ≤ thetaVal k := thetaVal_nonneg (by omega : 1 ≤ k)
  have h1 : 2 * (d : ℝ) * thetaVal k * (u : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) := by
    have hdt : (d : ℝ) * thetaVal k ≤ (k : ℝ) * 1 := mul_le_mul hd htheta htheta_nn (by linarith)
    nlinarith
  have h2 : (d : ℝ) * ((d : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by
    nlinarith
  nlinarith

/-- The seven absorption inequalities of the main theorem (`lem:absorption`). -/
theorem absorption_inequalities {n k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k)
    (hn : 100 * 2 ^ k * k ^ 7 ≤ n) :
    2 * (k + 1) ≤ n ∧
    2 * luBound (k - t - 1) k (k + 1) ≤ (n : ℝ) ∧
    2 * luBound (k - t - 1) k (t + 2) ≤ (n : ℝ) ∧
    2 * constH0 k t * luBound (k - t - 1) k (k + 1) / lossS k t ≤ (n : ℝ) ∧
    4 * (constB0 k t : ℝ) * constZ (k - t - 1) k / constH0 k t ≤ (n : ℝ) ^ thetaVal k ∧
    4 * ((constBR k t + constBS k t : ℕ) : ℝ) * constZ (k - t - 1) k / lossS k t ≤
      (n : ℝ) ^ thetaVal k ∧
    4 * ((constBR k t + 1 : ℕ) : ℝ) * constZ (k - t - 1) k / lossT k t ≤
      (n : ℝ) ^ thetaVal k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hP := constP_pos (d := k - t - 1) (by omega : 1 ≤ k)
  have hZ_le := constZ_le_mul_constP hk htk
  have hZ_nn : 0 ≤ constZ (k - t - 1) k := (constZ_pos (d := k - t - 1) (by omega : 1 ≤ k)).le
  have hP_le_H0 := constP_le_constH0 htk
  have hH0_le := constH0_le_mul_constP ht1 htk
  have hS_ge := lossS_ge_constP_div hk ht1 htk
  have hT_ge := lossT_ge_constP_div hk ht1 htk
  have hS_pos := lossS_pos hk ht1 htk
  have hT_pos := lossT_pos hk ht1 htk
  have hH0_pos := constH0_pos (k := k) (t := t) (by omega : 1 ≤ k)
  have hLu1 : luBound (k - t - 1) k (k + 1) ≤ 4 * (k : ℝ) ^ 2 :=
    luBound_le_four_sq hk (by omega) le_rfl
  have hLu2 : luBound (k - t - 1) k (t + 2) ≤ 4 * (k : ℝ) ^ 2 :=
    luBound_le_four_sq hk (by omega) (by omega)
  have hLu1_nn : 0 ≤ luBound (k - t - 1) k (k + 1) := by
    rw [luBound_def]
    have hd1 : (1 : ℝ) ≤ ((k - t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - t - 1)
    have hdm : 0 ≤ ((k - t - 1 : ℕ) : ℝ) - 1 := by linarith
    have htheta_nn := thetaVal_nonneg (by omega : 1 ≤ k)
    positivity
  have hn_theta := rpow_theta_lower hk hn
  have hk_le_two_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h8k5_le_theta : 8 * (k : ℝ) ^ 5 ≤ (n : ℝ) ^ thetaVal k := by
    calc
      8 * (k : ℝ) ^ 5 = 8 * (k : ℝ) * (k : ℝ) ^ 4 := by ring
      _ ≤ 8 * (2 : ℝ) ^ k * (k : ℝ) ^ 4 := by gcongr
      _ ≤ (n : ℝ) ^ thetaVal k := hn_theta
  have hn_theta_le_n : (n : ℝ) ^ thetaVal k ≤ (n : ℝ) := by
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ 100 * 2 ^ k * k ^ 7 := by
        have h2p : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hkp : 1 ≤ k ^ 7 := Nat.one_le_pow 7 k (by omega)
        nlinarith
      exact_mod_cast this.trans hn
    calc
      (n : ℝ) ^ thetaVal k ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le_n (thetaVal_le_one k)
      _ = (n : ℝ) := Real.rpow_one _
  have hk4_le_k5 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by
    calc
      (k : ℝ) ^ 4 = (k : ℝ) ^ 4 * 1 := by ring
      _ ≤ (k : ℝ) ^ 4 * (k : ℝ) := by gcongr; linarith
      _ = (k : ℝ) ^ 5 := by ring
  have hk2_le_k4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
    have h1k2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
    calc
      (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := by ring
      _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by gcongr
      _ = (k : ℝ) ^ 4 := by ring
  have h8k4_le_n : 8 * (k : ℝ) ^ 4 ≤ (n : ℝ) := by
    have : 8 * (k : ℝ) ^ 4 ≤ 8 * (k : ℝ) ^ 5 := by gcongr
    exact this.trans (h8k5_le_theta.trans hn_theta_le_n)
  have h2_pow3 : 8 ≤ 2 ^ k := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hk7_ge : k ≤ k ^ 7 := Nat.le_self_pow (by norm_num) k
  have h1 : 2 * (k + 1) ≤ n := by nlinarith
  have h2 : 2 * luBound (k - t - 1) k (k + 1) ≤ (n : ℝ) := by
    calc
      2 * luBound (k - t - 1) k (k + 1) ≤ 2 * (4 * (k : ℝ) ^ 2) := by gcongr
      _ = 8 * (k : ℝ) ^ 2 := by ring
      _ ≤ 8 * (k : ℝ) ^ 4 := by gcongr
      _ ≤ (n : ℝ) := h8k4_le_n
  have h3 : 2 * luBound (k - t - 1) k (t + 2) ≤ (n : ℝ) := by
    calc
      2 * luBound (k - t - 1) k (t + 2) ≤ 2 * (4 * (k : ℝ) ^ 2) := by gcongr
      _ = 8 * (k : ℝ) ^ 2 := by ring
      _ ≤ 8 * (k : ℝ) ^ 4 := by gcongr
      _ ≤ (n : ℝ) := h8k4_le_n
  have h4 : 2 * constH0 k t * luBound (k - t - 1) k (k + 1) / lossS k t ≤ (n : ℝ) := by
    rw [div_le_iff₀ hS_pos]
    have hnum : 2 * constH0 k t * luBound (k - t - 1) k (k + 1) ≤
        8 * (k : ℝ) ^ 3 * constP (k - t - 1) k := by
      calc
        2 * constH0 k t * luBound (k - t - 1) k (k + 1)
          ≤ 2 * ((k : ℝ) * constP (k - t - 1) k) * (4 * (k : ℝ) ^ 2) := by
            gcongr
        _ = 8 * (k : ℝ) ^ 3 * constP (k - t - 1) k := by ring
    have hden : 8 * (k : ℝ) ^ 3 * constP (k - t - 1) k ≤ (n : ℝ) * lossS k t := by
      calc
        8 * (k : ℝ) ^ 3 * constP (k - t - 1) k
          = (8 * (k : ℝ) ^ 4) * (constP (k - t - 1) k / (k : ℝ)) := by
            field_simp
        _ ≤ (n : ℝ) * lossS k t := by
            exact mul_le_mul h8k4_le_n hS_ge (by positivity) (by positivity)
    exact hnum.trans hden
  have h5 : 4 * (constB0 k t : ℝ) * constZ (k - t - 1) k / constH0 k t ≤
      (n : ℝ) ^ thetaVal k := by
    have hchoose : k.choose t ≤ 2 ^ k := by
      rw [← Nat.sum_range_choose k]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : t < k + 1))
    have hB0 : (constB0 k t : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 2 := by
      rw [constB0_def]
      exact_mod_cast Nat.mul_le_mul_right (k ^ 2) hchoose
    rw [div_le_iff₀ hH0_pos]
    calc
      4 * (constB0 k t : ℝ) * constZ (k - t - 1) k
        ≤ 4 * ((2 : ℝ) ^ k * (k : ℝ) ^ 2) * ((k : ℝ) * constP (k - t - 1) k) := by
          gcongr
      _ = 4 * (2 : ℝ) ^ k * (k : ℝ) ^ 3 * constP (k - t - 1) k := by ring
      _ ≤ (8 * (2 : ℝ) ^ k * (k : ℝ) ^ 4) * constP (k - t - 1) k := by
          have h48 : 4 * (2 : ℝ) ^ k * (k : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ k * (k : ℝ) ^ 4 := by
            calc
              4 * (2 : ℝ) ^ k * (k : ℝ) ^ 3
                = 4 * (2 : ℝ) ^ k * (k : ℝ) ^ 3 * 1 := by ring
              _ ≤ 4 * (2 : ℝ) ^ k * (k : ℝ) ^ 3 * (2 * (k : ℝ)) := by
                  gcongr; linarith
              _ = 8 * (2 : ℝ) ^ k * (k : ℝ) ^ 4 := by ring
          exact mul_le_mul_of_nonneg_right h48 hP.le
      _ ≤ (n : ℝ) ^ thetaVal k * constH0 k t := by
          exact mul_le_mul hn_theta hP_le_H0 hP.le (by positivity)
  have hBR_le : constBR k t ≤ k ^ 3 := by
    rw [constBR_def]
    have ht1k : t + 1 ≤ k := by omega
    calc
      (t + 1) * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ ht1k
      _ = k ^ 3 := by ring
  have hBS_le : constBS k t ≤ k ^ 2 := by
    rw [constBS_def]
    have hq_le : k - t + 1 ≤ k := by omega
    have h2c : (k - t + 1).choose 2 * 2 = (k - t + 1) * (k - t) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ k - t + 1)
      have hsub1 : k - t + 1 - 2 = k - t - 1 := by omega
      have hfact_eq : (k - t + 1).factorial = (k - t + 1) * (k - t) * (k - t - 1).factorial := by
        rw [← Nat.mul_factorial_pred (by omega : k - t + 1 ≠ 0)]
        have hsub2 : k - t + 1 - 1 = k - t := by omega
        rw [hsub2, ← Nat.mul_factorial_pred (by omega : k - t ≠ 0), mul_assoc]
      rw [hsub1, hfact_eq, show Nat.factorial 2 = 2 by decide] at hfac
      have hmul_eq : ((k - t + 1).choose 2 * 2) * (k - t - 1).factorial =
          ((k - t + 1) * (k - t)) * (k - t - 1).factorial := by
        calc
          ((k - t + 1).choose 2 * 2) * (k - t - 1).factorial
            = (k - t + 1).choose 2 * 2 * (k - t - 1).factorial := by ring
          _ = (k - t + 1) * (k - t) * (k - t - 1).factorial := hfac
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hmul_eq
    have hprod : (k - t + 1) * (k - t) ≤ k * k := Nat.mul_le_mul hq_le (by omega)
    nlinarith
  have h6 : 4 * ((constBR k t + constBS k t : ℕ) : ℝ) * constZ (k - t - 1) k / lossS k t ≤
      (n : ℝ) ^ thetaVal k := by
    have hsum_le : ((constBR k t + constBS k t : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
      exact_mod_cast Nat.add_le_add hBR_le hBS_le
    rw [div_le_iff₀ hS_pos]
    calc
      4 * ((constBR k t + constBS k t : ℕ) : ℝ) * constZ (k - t - 1) k
        ≤ 4 * ((k : ℝ) ^ 3 + (k : ℝ) ^ 2) * ((k : ℝ) * constP (k - t - 1) k) := by
          gcongr
      _ = (4 * (k : ℝ) ^ 5 + 4 * (k : ℝ) ^ 4) * (constP (k - t - 1) k / (k : ℝ)) := by
          field_simp
      _ ≤ (8 * (k : ℝ) ^ 5) * (constP (k - t - 1) k / (k : ℝ)) := by
          have : 4 * (k : ℝ) ^ 5 + 4 * (k : ℝ) ^ 4 ≤ 8 * (k : ℝ) ^ 5 := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ (n : ℝ) ^ thetaVal k * lossS k t := by
          exact mul_le_mul h8k5_le_theta hS_ge (by positivity) (by positivity)
  have h7 : 4 * ((constBR k t + 1 : ℕ) : ℝ) * constZ (k - t - 1) k / lossT k t ≤
      (n : ℝ) ^ thetaVal k := by
    have hsum_le : ((constBR k t + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
      have : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
      exact_mod_cast Nat.add_le_add hBR_le this
    rw [div_le_iff₀ hT_pos]
    calc
      4 * ((constBR k t + 1 : ℕ) : ℝ) * constZ (k - t - 1) k
        ≤ 4 * ((k : ℝ) ^ 3 + (k : ℝ) ^ 2) * ((k : ℝ) * constP (k - t - 1) k) := by
          gcongr
      _ = (4 * (k : ℝ) ^ 5 + 4 * (k : ℝ) ^ 4) * (constP (k - t - 1) k / (k : ℝ)) := by
          field_simp
      _ ≤ (8 * (k : ℝ) ^ 5) * (constP (k - t - 1) k / (k : ℝ)) := by
          have : 4 * (k : ℝ) ^ 5 + 4 * (k : ℝ) ^ 4 ≤ 8 * (k : ℝ) ^ 5 := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ (n : ℝ) ^ thetaVal k * lossT k t := by
          exact mul_le_mul h8k5_le_theta hT_ge (by positivity) (by positivity)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end Absorption

/-! ### 2. Phase Function `Φ_t(x)`, Transition Point `κ_t`, and Asymptotics -/

section PhaseTransition

/-- Ratio of leading Frankl and Hilton--Milner coefficients expressed via `phiFun`. -/
theorem constA0_div_constH0_eq_exp {k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k) :
    constA0 k t / constH0 k t = Real.exp (phiFun t (k : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hP := constP_pos (d := k - t - 1) (by omega : 1 ≤ k)
  have hr1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hr2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have hq : (0 : ℝ) < (k : ℝ) - (t : ℝ) + 1 := by
    have : (t : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast htk
    linarith
  have hcast_q : ((k - t + 1 : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) + 1 :=
    cast_sub_add_one (by omega : t ≤ k)
  have hcast_t1 : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; rfl
  have hcast_t2 : ((t + 2 : ℕ) : ℝ) = (t : ℝ) + 2 := by push_cast; rfl
  rw [constA0_def, constH0_def, hcast_q, hcast_t1, hcast_t2, thetaVal_def]
  have hcancel :
      constP (k - t - 1) k * ((t : ℝ) + 1) ^ (((t : ℝ) + 1) / (k : ℝ)) *
          ((t : ℝ) + 2) ^ (1 - ((t : ℝ) + 1) / (k : ℝ)) /
        (constP (k - t - 1) k * ((k : ℝ) - (t : ℝ) + 1) ^ (((k : ℝ) - 1) / (k : ℝ))) =
      ((t : ℝ) + 1) ^ (((t : ℝ) + 1) / (k : ℝ)) *
          ((t : ℝ) + 2) ^ (((k : ℝ) - (t : ℝ) - 1) / (k : ℝ)) /
        ((k : ℝ) - (t : ℝ) + 1) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    have hexp : 1 - ((t : ℝ) + 1) / (k : ℝ) = ((k : ℝ) - (t : ℝ) - 1) / (k : ℝ) := by
      field_simp
      ring
    rw [hexp]
    have hP_ne : constP (k - t - 1) k ≠ 0 := hP.ne'
    field_simp
  rw [hcancel, Real.rpow_def_of_pos hr1, Real.rpow_def_of_pos hr2, Real.rpow_def_of_pos hq,
    ← Real.exp_add, ← Real.exp_sub, phiFun_def]
  congr 1
  ring

/-- Equivalence between `phiFun t x = 0` and the transition equation for `x > t + 1`. -/
theorem phiFun_eq_zero_iff_transition {t : ℕ} {x : ℝ} (hx : (t : ℝ) + 1 < x) :
    phiFun t x = 0 ↔
      ((t : ℝ) + 2) ^ (x - (t : ℝ) - 1) * ((t : ℝ) + 1) ^ ((t : ℝ) + 1) =
        (x - (t : ℝ) + 1) ^ (x - 1) := by
  have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) < x - (t : ℝ) + 1 := by linarith
  rw [phiFun_def, sub_eq_zero, ← Real.exp_eq_exp, Real.exp_add,
    Real.rpow_def_of_pos ht2, Real.rpow_def_of_pos ht1, Real.rpow_def_of_pos hy,
    mul_comm (Real.log ((t : ℝ) + 2)), mul_comm (Real.log ((t : ℝ) + 1)),
    mul_comm (Real.log (x - (t : ℝ) + 1))]

private noncomputable def gDerivFun (t : ℕ) (y : ℝ) : ℝ :=
  Real.log (((t : ℝ) + 2) / y) - 1 - ((t : ℝ) - 2) / y

private lemma hasDerivAt_phiFun {t : ℕ} {x : ℝ} (hx : (t : ℝ) + 1 < x) :
    HasDerivAt (phiFun t) (gDerivFun t (x - (t : ℝ) + 1)) x := by
  have hy_pos : 0 < x - (t : ℝ) + 1 := by linarith
  have hy_ne : x - (t : ℝ) + 1 ≠ 0 := hy_pos.ne'
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have h1 : HasDerivAt (fun z : ℝ ↦ (z - (t : ℝ) - 1) * Real.log ((t : ℝ) + 2))
      (1 * Real.log ((t : ℝ) + 2)) x := by
    have hsub : HasDerivAt (fun z : ℝ ↦ z - (t : ℝ) - 1) 1 x :=
      ((hasDerivAt_id' x).sub_const (t : ℝ)).sub_const 1
    exact hsub.mul_const _
  have h2 : HasDerivAt (fun _ : ℝ ↦ ((t : ℝ) + 1) * Real.log ((t : ℝ) + 1)) 0 x :=
    hasDerivAt_const x _
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (z - (t : ℝ) + 1))
      (1 / (x - (t : ℝ) + 1)) x :=
    (((hasDerivAt_id' x).sub_const (t : ℝ)).add_const 1).log hy_ne
  have h3 : HasDerivAt (fun z : ℝ ↦ (z - 1) * Real.log (z - (t : ℝ) + 1))
      (1 * Real.log (x - (t : ℝ) + 1) + (x - 1) * (1 / (x - (t : ℝ) + 1))) x :=
    ((hasDerivAt_id' x).sub_const 1).fun_mul hlog
  have hcomb : HasDerivAt (phiFun t)
      (1 * Real.log ((t : ℝ) + 2) + 0 -
        (1 * Real.log (x - (t : ℝ) + 1) + (x - 1) * (1 / (x - (t : ℝ) + 1)))) x := by
    have heq : phiFun t = fun z : ℝ ↦
        (z - (t : ℝ) - 1) * Real.log ((t : ℝ) + 2) +
          ((t : ℝ) + 1) * Real.log ((t : ℝ) + 1) -
          (z - 1) * Real.log (z - (t : ℝ) + 1) := by
      ext z; exact phiFun_def t z
    rw [heq]
    exact (h1.fun_add h2).fun_sub h3
  refine hcomb.congr_deriv ?_
  rw [gDerivFun, Real.log_div ht2_pos.ne' hy_ne]
  field_simp
  ring

private lemma hasDerivAt_gDerivFun {t : ℕ} {y : ℝ} (hy : 0 < y) :
    HasDerivAt (gDerivFun t) (((t : ℝ) - 2 - y) / y ^ 2) y := by
  have hy_ne : y ≠ 0 := hy.ne'
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (((t : ℝ) + 2) / z)) (-(y⁻¹)) y := by
    have heq : (fun z : ℝ ↦ Real.log (((t : ℝ) + 2) / z)) =ᶠ[nhds y]
        fun z : ℝ ↦ Real.log ((t : ℝ) + 2) - Real.log z := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact Real.log_div ht2_pos.ne' hz.ne'
    have hsub := (hasDerivAt_const y (Real.log ((t : ℝ) + 2))).fun_sub (Real.hasDerivAt_log hy_ne)
    exact (hsub.congr_of_eventuallyEq heq).congr_deriv (by ring)
  have hinv : HasDerivAt (fun z : ℝ ↦ ((t : ℝ) - 2) / z) (-((t : ℝ) - 2) / y ^ 2) y :=
    ((hasDerivAt_const y ((t : ℝ) - 2)).fun_div (hasDerivAt_id' y) hy_ne).congr_deriv
      (by ring)
  have hcomb : HasDerivAt (gDerivFun t) (-y⁻¹ - -((t : ℝ) - 2) / y ^ 2) y := by
    have heq : gDerivFun t = fun z ↦ Real.log (((t : ℝ) + 2) / z) - 1 - ((t : ℝ) - 2) / z := rfl
    rw [heq]
    exact (hlog.sub_const 1).fun_sub hinv
  refine hcomb.congr_deriv ?_
  field_simp
  ring

private lemma gDerivFun_neg {t : ℕ} {y : ℝ} (hy : 3 ≤ y) :
    gDerivFun t y < 0 := by
  have hcont_ici : ContinuousOn (gDerivFun t) (Set.Ici 3) := fun z hz ↦
    (hasDerivAt_gDerivFun (by linarith [Set.mem_Ici.mp hz])).continuousAt.continuousWithinAt
  rcases le_or_gt t 5 with ht5 | ht6
  · have hanti : AntitoneOn (gDerivFun t) (Set.Ici 3) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 3) hcont_ici ?_ ?_
      · intro z hz
        rw [interior_Ici] at hz
        have hz_pos : 0 < z := by linarith [Set.mem_Ioi.mp hz]
        exact (hasDerivAt_gDerivFun hz_pos).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        have hz_pos : 0 < z := by linarith [Set.mem_Ioi.mp hz]
        rw [(hasDerivAt_gDerivFun hz_pos).deriv]
        have ht_le : (t : ℝ) ≤ 5 := by exact_mod_cast ht5
        have hnum : (t : ℝ) - 2 - z ≤ 0 := by linarith [Set.mem_Ioi.mp hz]
        exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg z)
    have hle : gDerivFun t y ≤ gDerivFun t 3 := hanti (by simp) hy hy
    have hg3 : gDerivFun t 3 ≤ -(2 / 3 : ℝ) := by
      rw [gDerivFun]
      have hlog_le : Real.log (((t : ℝ) + 2) / 3) ≤ ((t : ℝ) + 2) / 3 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      linarith
    linarith
  · have ht_ge : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht6
    have hm_gt : (3 : ℝ) < (t : ℝ) - 2 := by linarith
    have hmono : MonotoneOn (gDerivFun t) (Set.Icc 3 ((t : ℝ) - 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 3 ((t : ℝ) - 2))
        (hcont_ici.mono Set.Icc_subset_Ici_self) ?_ ?_
      · intro z hz
        rw [interior_Icc] at hz
        exact (hasDerivAt_gDerivFun (by linarith [hz.1])).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hz_pos : 0 < z := by linarith [hz.1]
        rw [(hasDerivAt_gDerivFun hz_pos).deriv]
        exact div_nonneg (by linarith [hz.2]) (sq_nonneg z)
    have hanti : AntitoneOn (gDerivFun t) (Set.Ici ((t : ℝ) - 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici ((t : ℝ) - 2))
        (hcont_ici.mono (Set.Ici_subset_Ici.mpr hm_gt.le)) ?_ ?_
      · intro z hz
        rw [interior_Ici] at hz
        have hz_pos : 0 < z := by linarith [Set.mem_Ioi.mp hz, hm_gt]
        exact (hasDerivAt_gDerivFun hz_pos).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        have hz_pos : 0 < z := by linarith [Set.mem_Ioi.mp hz, hm_gt]
        rw [(hasDerivAt_gDerivFun hz_pos).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.mp hz]) (sq_nonneg z)
    have hle_max : gDerivFun t y ≤ gDerivFun t ((t : ℝ) - 2) := by
      rcases le_or_gt y ((t : ℝ) - 2) with hy_le | hy_gt
      · exact hmono ⟨hy, hy_le⟩ ⟨hm_gt.le, le_rfl⟩ hy_le
      · exact hanti (le_refl _) hy_gt.le hy_gt.le
    have hg_max : gDerivFun t ((t : ℝ) - 2) ≤ -1 := by
      rw [gDerivFun]
      have hm_pos : 0 < (t : ℝ) - 2 := by linarith
      have hdiv_self : ((t : ℝ) - 2) / ((t : ℝ) - 2) = 1 := div_self hm_pos.ne'
      have hdiv_le : ((t : ℝ) + 2) / ((t : ℝ) - 2) ≤ 2 := by
        rw [div_le_iff₀ hm_pos]
        linarith
      have hlog_le : Real.log (((t : ℝ) + 2) / ((t : ℝ) - 2)) ≤
          ((t : ℝ) + 2) / ((t : ℝ) - 2) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by positivity) hm_pos)
      linarith
    linarith

/-- Strict antitonicity of `phiFun t` on `[t + 2, ∞)`. -/
theorem phiFun_strictAntiOn (t : ℕ) :
    StrictAntiOn (phiFun t) (Set.Ici ((t : ℝ) + 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici ((t : ℝ) + 2)) ?_ ?_
  · intro x hx
    have hx' : (t : ℝ) + 1 < x := by linarith [Set.mem_Ici.mp hx]
    exact (hasDerivAt_phiFun hx').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (t : ℝ) + 1 < x := by linarith [Set.mem_Ioi.mp hx]
    rw [(hasDerivAt_phiFun hx').deriv]
    exact gDerivFun_neg (by linarith [Set.mem_Ioi.mp hx])

/-- Positivity of `phiFun t` on `(t + 1, t + 2]`. -/
theorem phiFun_pos_on_Ioc {t : ℕ} (ht : 1 ≤ t) :
    ∀ x ∈ Set.Ioc ((t : ℝ) + 1) ((t : ℝ) + 2), 0 < phiFun t x := by
  intro x hx
  have hx1 : (t : ℝ) + 1 < x := hx.1
  have hx2 : x ≤ (t : ℝ) + 2 := hx.2
  have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hy_pos : 0 < x - (t : ℝ) + 1 := by linarith
  have hy_le3 : x - (t : ℝ) + 1 ≤ 3 := by linarith
  have hexp_lt : (x - (t : ℝ) + 1) ^ (x - 1) <
      ((t : ℝ) + 2) ^ (x - (t : ℝ) - 1) * ((t : ℝ) + 1) ^ ((t : ℝ) + 1) := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · have hexp_nn : 0 ≤ x - 1 := by norm_num at hx1 ⊢; linarith
      have h1 : (x - ((1 : ℕ) : ℝ) + 1) ^ (x - 1) ≤ (3 : ℝ) ^ (x - 1) :=
        Real.rpow_le_rpow hy_pos.le (by norm_num at hy_le3 ⊢; linarith) hexp_nn
      have h3 : (3 : ℝ) ^ (x - 1) = 3 * (3 : ℝ) ^ (x - 2) := by
        calc
          (3 : ℝ) ^ (x - 1) = (3 : ℝ) ^ (1 + (x - 2)) := by ring_nf
          _ = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (x - 2) := Real.rpow_add (by norm_num) _ _
          _ = 3 * (3 : ℝ) ^ (x - 2) := by rw [Real.rpow_one]
      have hlt : 3 * (3 : ℝ) ^ (x - 2) < 4 * (3 : ℝ) ^ (x - 2) := by
        have : 0 < (3 : ℝ) ^ (x - 2) := Real.rpow_pos_of_pos (by norm_num) _
        linarith
      calc
        (x - ((1 : ℕ) : ℝ) + 1) ^ (x - 1) ≤ (3 : ℝ) ^ (x - 1) := h1
        _ = 3 * (3 : ℝ) ^ (x - 2) := h3
        _ < 4 * (3 : ℝ) ^ (x - 2) := hlt
        _ = ((1 : ℕ) + 2 : ℝ) ^ (x - ((1 : ℕ) : ℝ) - 1) *
              ((1 : ℕ) + 1 : ℝ) ^ (((1 : ℕ) : ℝ) + 1) := by
            norm_num
            ring_nf
    · have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hx1_nn : 0 ≤ x - 1 := by linarith
      have h1 : (x - (t : ℝ) + 1) ^ (x - 1) ≤ (3 : ℝ) ^ (x - 1) :=
        Real.rpow_le_rpow hy_pos.le hy_le3 hx1_nn
      have h2 : (3 : ℝ) ^ (x - 1) ≤ (3 : ℝ) ^ ((t : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (3 : ℝ) ^ ((t : ℝ) + 1) ≤ ((t : ℝ) + 1) ^ ((t : ℝ) + 1) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
      have h4 : 1 < ((t : ℝ) + 2) ^ (x - (t : ℝ) - 1) :=
        Real.one_lt_rpow (by linarith) (by linarith)
      have h5 : ((t : ℝ) + 1) ^ ((t : ℝ) + 1) <
          ((t : ℝ) + 2) ^ (x - (t : ℝ) - 1) * ((t : ℝ) + 1) ^ ((t : ℝ) + 1) := by
        have hpos : 0 < ((t : ℝ) + 1) ^ ((t : ℝ) + 1) := Real.rpow_pos_of_pos ht1_pos _
        simpa using mul_lt_mul_of_pos_right h4 hpos
      exact ((h1.trans h2).trans h3).trans_lt h5
  rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos ht2_pos, Real.rpow_def_of_pos ht1_pos,
    ← Real.exp_add, Real.exp_lt_exp] at hexp_lt
  rw [phiFun_def]
  linarith

/-- Divergence of `phiFun t x` to `-∞` as `x → ∞`. -/
theorem tendsto_phiFun_atTop (t : ℕ) :
    Filter.Tendsto (phiFun t) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro b
  set C : ℝ := ((t : ℝ) + 1) * Real.log ((t : ℝ) + 1) - (t : ℝ) * Real.log ((t : ℝ) + 2)
  set X : ℝ := max ((t : ℝ) + 2)
    (max (((t : ℝ) + 2) * Real.exp 1 + (t : ℝ) - 1) (C - b + 1))
  refine Filter.eventually_atTop.mpr ⟨X, fun x hx ↦ ?_⟩
  have hx1 : (t : ℝ) + 2 ≤ x := (le_max_left _ _).trans hx
  have hx2 : ((t : ℝ) + 2) * Real.exp 1 + (t : ℝ) - 1 ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx3 : C - b + 1 ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hlog_ge : Real.log ((t : ℝ) + 2) + 1 ≤ Real.log (x - (t : ℝ) + 1) := by
    have hprod : ((t : ℝ) + 2) * Real.exp 1 ≤ x - (t : ℝ) + 1 := by linarith
    have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    calc
      Real.log ((t : ℝ) + 2) + 1
        = Real.log ((t : ℝ) + 2) + Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ = Real.log (((t : ℝ) + 2) * Real.exp 1) :=
          (Real.log_mul ht2_pos.ne' (Real.exp_pos 1).ne').symm
      _ ≤ Real.log (x - (t : ℝ) + 1) :=
          Real.log_le_log (mul_pos ht2_pos (Real.exp_pos 1)) hprod
  have hx_ge1 : 0 ≤ x - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
    linarith
  have hphi_eq : phiFun t x =
      (x - 1) * (Real.log ((t : ℝ) + 2) - Real.log (x - (t : ℝ) + 1)) + C := by
    rw [phiFun_def]
    simp only [C]
    ring
  rw [hphi_eq]
  have hdiff_le : Real.log ((t : ℝ) + 2) - Real.log (x - (t : ℝ) + 1) ≤ -1 := by linarith
  have hmul_le : (x - 1) * (Real.log ((t : ℝ) + 2) - Real.log (x - (t : ℝ) + 1)) ≤ -(x - 1) := by
    simpa using mul_le_mul_of_nonneg_left hdiff_le hx_ge1
  linarith

/-- Existence and uniqueness of the root of `phiFun t` in `(t + 1, ∞)`. -/
theorem existsUnique_phiFun_eq_zero {t : ℕ} (ht : 1 ≤ t) :
    ∃! x : ℝ, (t : ℝ) + 1 < x ∧ phiFun t x = 0 := by
  have ha_pos : 0 < phiFun t ((t : ℝ) + 2) :=
    phiFun_pos_on_Ioc ht ((t : ℝ) + 2) ⟨by linarith, le_rfl⟩
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_phiFun_atTop t).eventually_lt_atBot 0)
  set b : ℝ := max ((t : ℝ) + 3) B
  have hab : (t : ℝ) + 2 < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_neg : phiFun t b < 0 := hB b (le_max_right _ _)
  have hcont : ContinuousOn (phiFun t) (Set.Icc ((t : ℝ) + 2) b) := fun x hx ↦
    (hasDerivAt_phiFun (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨κ, hκ_mem, hκ_zero⟩ := intermediate_value_Ioo' hab.le hcont ⟨hb_neg, ha_pos⟩
  refine ⟨κ, ⟨by linarith [hκ_mem.1], hκ_zero⟩, ?_⟩
  intro x ⟨hx1, hx_zero⟩
  rcases le_or_gt x ((t : ℝ) + 2) with hx2 | hx2
  · exfalso
    have hpos := phiFun_pos_on_Ioc ht x ⟨hx1, hx2⟩
    linarith
  · exact (phiFun_strictAntiOn t).injOn hx2.le hκ_mem.1.le (hx_zero.trans hκ_zero.symm)

/-- Existence and uniqueness of the real solution to the transition equation. -/
theorem existsUnique_transition_eq {t : ℕ} (ht : 1 ≤ t) :
    ∃! x : ℝ, (t : ℝ) + 1 < x ∧
      ((t : ℝ) + 2) ^ (x - (t : ℝ) - 1) * ((t : ℝ) + 1) ^ ((t : ℝ) + 1) =
        (x - (t : ℝ) + 1) ^ (x - 1) := by
  obtain ⟨κ, ⟨hκ1, hκ_zero⟩, hκ_uniq⟩ := existsUnique_phiFun_eq_zero ht
  refine ⟨κ, ⟨hκ1, (phiFun_eq_zero_iff_transition hκ1).mp hκ_zero⟩, ?_⟩
  intro x ⟨hx1, hxeq⟩
  exact hκ_uniq x ⟨hx1, (phiFun_eq_zero_iff_transition hx1).mpr hxeq⟩

/-- Unique real transition root `κ_t` of `phiFun t x = 0` on `(t + 1, ∞)`. -/
noncomputable def kappaTransition (t : ℕ) : ℝ :=
  if ht : 1 ≤ t then Classical.choose (existsUnique_phiFun_eq_zero ht).exists else 0

/-- The transition root `κ_t` vanishes under `phiFun t`. -/
theorem phiFun_kappaTransition {t : ℕ} (ht : 1 ≤ t) : phiFun t (kappaTransition t) = 0 := by
  dsimp [kappaTransition]
  split_ifs
  exact (Classical.choose_spec (existsUnique_phiFun_eq_zero ht).exists).2

/-- Lower bound `t + 2 < κ_t` for `t ≥ 1`. -/
theorem kappaTransition_gt_add_two {t : ℕ} (ht : 1 ≤ t) : (t : ℝ) + 2 < kappaTransition t := by
  have hk1 : (t : ℝ) + 1 < kappaTransition t := by
    dsimp [kappaTransition]
    split_ifs
    exact (Classical.choose_spec (existsUnique_phiFun_eq_zero ht).exists).1
  by_contra hle
  push Not at hle
  have hpos := phiFun_pos_on_Ioc ht (kappaTransition t) ⟨hk1, hle⟩
  linarith [phiFun_kappaTransition ht]

/-- Uniqueness characterization of `κ_t`. -/
theorem kappaTransition_unique {t : ℕ} {x : ℝ} (ht : 1 ≤ t) (hx : (t : ℝ) + 1 < x)
    (hphi : phiFun t x = 0) : x = kappaTransition t := by
  obtain ⟨κ, _, huniq⟩ := existsUnique_phiFun_eq_zero ht
  have h1 : x = κ := huniq x ⟨hx, hphi⟩
  have hk1 : (t : ℝ) + 1 < kappaTransition t :=
    lt_trans (by linarith) (kappaTransition_gt_add_two ht)
  have h2 : kappaTransition t = κ := huniq (kappaTransition t) ⟨hk1, phiFun_kappaTransition ht⟩
  exact h1.trans h2.symm

/-- Positivity `0 < phiFun t x` for `t + 1 < x < κ_t`. -/
theorem phiFun_pos_of_lt_kappa {t : ℕ} {x : ℝ} (ht : 1 ≤ t) (hx₁ : (t : ℝ) + 1 < x)
    (hx₂ : x < kappaTransition t) : 0 < phiFun t x := by
  rcases le_or_gt x ((t : ℝ) + 2) with hx_le | hx_gt
  · exact phiFun_pos_on_Ioc ht x ⟨hx₁, hx_le⟩
  · have hlt := (phiFun_strictAntiOn t) hx_gt.le (kappaTransition_gt_add_two ht).le hx₂
    linarith [phiFun_kappaTransition ht]

/-- Negativity `phiFun t x < 0` for `κ_t < x`. -/
theorem phiFun_neg_of_gt_kappa {t : ℕ} {x : ℝ} (ht : 1 ≤ t) (hx : kappaTransition t < x) :
    phiFun t x < 0 := by
  have hgt := kappaTransition_gt_add_two ht
  have hlt := (phiFun_strictAntiOn t) hgt.le (hgt.trans hx).le hx
  linarith [phiFun_kappaTransition ht]

/-- Positivity `0 < phiFun t k` for `t + 2 ≤ k ≤ ⌊κ_t⌋` given `κ_t ∉ ℤ`. -/
theorem phiFun_pos_of_le_floor {k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hnot : ¬ ∃ m : ℤ, (m : ℝ) = kappaTransition t)
    (hle : k ≤ Nat.floor (kappaTransition t)) : 0 < phiFun t (k : ℝ) := by
  have hk_nn : 0 ≤ kappaTransition t := by
    have hgt := kappaTransition_gt_add_two ht
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith
  have hfloor_le : ((Nat.floor (kappaTransition t) : ℕ) : ℝ) ≤ kappaTransition t :=
    Nat.floor_le hk_nn
  have hk_le_kappa : (k : ℝ) ≤ kappaTransition t :=
    (by exact_mod_cast hle : (k : ℝ) ≤ (Nat.floor (kappaTransition t) : ℝ)).trans hfloor_le
  have hk_ne_kappa : (k : ℝ) ≠ kappaTransition t := fun heq ↦ hnot ⟨(k : ℤ), by simpa using heq⟩
  have hk1 : (t : ℝ) + 1 < (k : ℝ) := by
    have : (t : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast htk
    linarith
  exact phiFun_pos_of_lt_kappa ht hk1 (lt_of_le_of_ne hk_le_kappa hk_ne_kappa)

private lemma log_one_add_sub_sq_nonneg {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let h : ℝ → ℝ := fun z ↦ Real.log (1 + z) - (z - z ^ 2)
  have hderiv : ∀ z : ℝ, -(1 / 2 : ℝ) ≤ z →
      HasDerivAt h (z * (2 * z + 1) / (1 + z)) z := by
    intro z hz
    have hz_pos : 0 < 1 + z := by linarith
    have hlog : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) (1 / (1 + z)) z :=
      ((hasDerivAt_id' z).const_add 1).log hz_pos.ne'
    have hpoly : HasDerivAt (fun w : ℝ ↦ w - w ^ 2) (1 - 2 * z) z := by
      have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z ^ (2 - 1) * 1) z :=
        (hasDerivAt_id' z).fun_pow 2
      exact ((hasDerivAt_id' z).fun_sub hsq).congr_deriv (by norm_num)
    refine (hlog.fun_sub hpoly).congr_deriv ?_
    field_simp
    ring
  have h0 : h 0 = 0 := by simp [h]
  rcases le_or_gt u 0 with hu0 | hu0
  · have hcont : ContinuousOn h (Set.Icc (-(1 / 2 : ℝ)) 0) := fun z hz ↦
      (hderiv z hz.1).continuousAt.continuousWithinAt
    have hanti : AntitoneOn h (Set.Icc (-(1 / 2 : ℝ)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2 : ℝ)) 0) hcont ?_ ?_
      · intro z hz
        rw [interior_Icc] at hz
        exact (hderiv z hz.1.le).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hderiv z hz.1.le).deriv]
        have hz1 : 0 ≤ 2 * z + 1 := by linarith [hz.1]
        have hz2 : 0 < 1 + z := by linarith [hz.1]
        have hz3 : z ≤ 0 := hz.2.le
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz3 hz1) hz2.le
    have hge := hanti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    linarith [h0, hge]
  · have hcont : ContinuousOn h (Set.Ici 0) := fun z hz ↦
      (hderiv z (by linarith [Set.mem_Ici.mp hz])).continuousAt.continuousWithinAt
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
      · intro z hz
        rw [interior_Ici] at hz
        exact (hderiv z (by linarith [Set.mem_Ioi.mp hz])).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Ici] at hz
        rw [(hderiv z (by linarith [Set.mem_Ioi.mp hz])).deriv]
        have hz_pos : 0 < z := Set.mem_Ioi.mp hz
        exact div_nonneg (by positivity) (by linarith)
    have hge := hmono (by simp) hu0.le hu0.le
    linarith [h0, hge]

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  rw [abs_le]
  have hup : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith
  have hlo : u - u ^ 2 ≤ Real.log (1 + u) := log_one_add_sub_sq_nonneg hu
  exact ⟨by linarith, by linarith [sq_nonneg u]⟩

private lemma two_lt_log_of_ge {t : ℕ} (ht : 30000 ≤ t) : 2 < Real.log (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge : (30000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hexp_half : (2 : ℝ)⁻¹ ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    norm_num at this ⊢
    linarith
  have hexp_two : Real.exp 2 ≤ 16 := by
    have hhalf_le2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at hexp_half
      rw [← inv_inv (Real.exp (1 / 2 : ℝ))]
      exact inv_le_of_inv_le₀ (by norm_num) hexp_half
    have heq2 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq2]
    calc
      (Real.exp (1 / 2 : ℝ)) ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  rw [← Real.exp_lt_exp, Real.exp_log ht_pos]
  linarith

private lemma log_le_div_eighty {t : ℕ} (ht : 30000 ≤ t) : Real.log (t : ℝ) ≤ (t : ℝ) / 80 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge : (30000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsqrt_ge : 160 ≤ Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 160)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hlog_sqrt : Real.log (t : ℝ) = 2 * Real.log (Real.sqrt (t : ℝ)) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt ht_pos.le]
  have hle1 : Real.log (Real.sqrt (t : ℝ)) ≤ Real.sqrt (t : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt (t : ℝ))
    linarith
  have hmul_sq : 160 * Real.sqrt (t : ℝ) ≤ (t : ℝ) := by
    calc
      160 * Real.sqrt (t : ℝ) ≤ Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
      _ = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
  linarith

private lemma phiFun_two_mul_add_approx {t : ℕ} {c : ℝ} (ht : 30000 ≤ t) (hc0 : 0 ≤ c)
    (hc_log : c ≤ Real.log (t : ℝ)) :
    |phiFun t (2 * (t : ℝ) + c) - (Real.log (t : ℝ) + 1 - 2 * c)| ≤
      20 * (Real.log (t : ℝ)) ^ 2 / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have ht_ge : (30000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htwo_lt_log : 2 < Real.log (t : ℝ) := two_lt_log_of_ge ht
  have hlog_le_div : Real.log (t : ℝ) ≤ (t : ℝ) / 80 := log_le_div_eighty ht
  have hc_le_t : c ≤ (t : ℝ) := hc_log.trans (by linarith)
  have hsplit1 : Real.log ((t : ℝ) + 2) =
      Real.log (t : ℝ) + Real.log (1 + 2 / (t : ℝ)) := by
    have heq : (t : ℝ) + 2 = (t : ℝ) * (1 + 2 / (t : ℝ)) := by field_simp
    have hpos1 : (0 : ℝ) < 1 + 2 / (t : ℝ) := by positivity
    rw [heq, Real.log_mul ht_ne hpos1.ne']
  have hsplit2 : Real.log ((t : ℝ) + 1) =
      Real.log (t : ℝ) + Real.log (1 + 1 / (t : ℝ)) := by
    have heq : (t : ℝ) + 1 = (t : ℝ) * (1 + 1 / (t : ℝ)) := by field_simp
    have hpos2 : (0 : ℝ) < 1 + 1 / (t : ℝ) := by positivity
    rw [heq, Real.log_mul ht_ne hpos2.ne']
  have hsplit3 : Real.log (2 * (t : ℝ) + c - (t : ℝ) + 1) =
      Real.log (t : ℝ) + Real.log (1 + (c + 1) / (t : ℝ)) := by
    have heq : 2 * (t : ℝ) + c - (t : ℝ) + 1 = (t : ℝ) * (1 + (c + 1) / (t : ℝ)) := by
      field_simp
      ring
    have hpos3 : (0 : ℝ) < 1 + (c + 1) / (t : ℝ) := by positivity
    rw [heq, Real.log_mul ht_ne hpos3.ne']
  have hdiff_eq : phiFun t (2 * (t : ℝ) + c) - (Real.log (t : ℝ) + 1 - 2 * c) =
      ((t : ℝ) + c - 1) * (Real.log (1 + 2 / (t : ℝ)) - 2 / (t : ℝ)) +
      ((t : ℝ) + 1) * (Real.log (1 + 1 / (t : ℝ)) - 1 / (t : ℝ)) -
      (2 * (t : ℝ) + c - 1) * (Real.log (1 + (c + 1) / (t : ℝ)) - (c + 1) / (t : ℝ)) +
      (2 * c - c ^ 2) / (t : ℝ) := by
    rw [phiFun_def, hsplit1, hsplit2, hsplit3]
    field_simp
    ring
  have he1 : |Real.log (1 + 2 / (t : ℝ)) - 2 / (t : ℝ)| ≤ (2 / (t : ℝ)) ^ 2 :=
    abs_log_one_add_sub_le (by linarith [show (0 : ℝ) ≤ 2 / (t : ℝ) by positivity])
  have he2 : |Real.log (1 + 1 / (t : ℝ)) - 1 / (t : ℝ)| ≤ (1 / (t : ℝ)) ^ 2 :=
    abs_log_one_add_sub_le (by linarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity])
  have he3 : |Real.log (1 + (c + 1) / (t : ℝ)) - (c + 1) / (t : ℝ)| ≤ ((c + 1) / (t : ℝ)) ^ 2 :=
    abs_log_one_add_sub_le (by linarith [show (0 : ℝ) ≤ (c + 1) / (t : ℝ) by positivity])
  have ht1_nn : 0 ≤ (t : ℝ) + c - 1 := by linarith
  have ht1_le : (t : ℝ) + c - 1 ≤ 2 * (t : ℝ) := by linarith
  have ht2_nn : 0 ≤ (t : ℝ) + 1 := by linarith
  have ht2_le : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by linarith
  have ht3_nn : 0 ≤ 2 * (t : ℝ) + c - 1 := by linarith
  have ht3_le : 2 * (t : ℝ) + c - 1 ≤ 3 * (t : ℝ) := by linarith
  have hterm1 : |((t : ℝ) + c - 1) * (Real.log (1 + 2 / (t : ℝ)) - 2 / (t : ℝ))| ≤
      8 / (t : ℝ) := by
    rw [abs_mul, abs_of_nonneg ht1_nn]
    calc
      ((t : ℝ) + c - 1) * |Real.log (1 + 2 / (t : ℝ)) - 2 / (t : ℝ)|
        ≤ (2 * (t : ℝ)) * (2 / (t : ℝ)) ^ 2 :=
          mul_le_mul ht1_le he1 (abs_nonneg _) (by positivity)
      _ = 8 / (t : ℝ) := by field_simp; ring
  have hterm2 : |((t : ℝ) + 1) * (Real.log (1 + 1 / (t : ℝ)) - 1 / (t : ℝ))| ≤
      2 / (t : ℝ) := by
    rw [abs_mul, abs_of_nonneg ht2_nn]
    calc
      ((t : ℝ) + 1) * |Real.log (1 + 1 / (t : ℝ)) - 1 / (t : ℝ)|
        ≤ (2 * (t : ℝ)) * (1 / (t : ℝ)) ^ 2 :=
          mul_le_mul ht2_le he2 (abs_nonneg _) (by positivity)
      _ = 2 / (t : ℝ) := by field_simp
  have hterm3 : |(2 * (t : ℝ) + c - 1) *
      (Real.log (1 + (c + 1) / (t : ℝ)) - (c + 1) / (t : ℝ))| ≤
      3 * (c + 1) ^ 2 / (t : ℝ) := by
    rw [abs_mul, abs_of_nonneg ht3_nn]
    calc
      (2 * (t : ℝ) + c - 1) * |Real.log (1 + (c + 1) / (t : ℝ)) - (c + 1) / (t : ℝ)|
        ≤ (3 * (t : ℝ)) * ((c + 1) / (t : ℝ)) ^ 2 :=
          mul_le_mul ht3_le he3 (abs_nonneg _) (by positivity)
      _ = 3 * (c + 1) ^ 2 / (t : ℝ) := by field_simp
  have hterm4 : |(2 * c - c ^ 2) / (t : ℝ)| ≤ (2 * c + c ^ 2) / (t : ℝ) := by
    rw [abs_div, abs_of_pos ht_pos]
    refine div_le_div_of_nonneg_right ?_ ht_pos.le
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * c), abs_of_nonneg (sq_nonneg c)])
  have htri1 : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b ↦ by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have hsum : |phiFun t (2 * (t : ℝ) + c) - (Real.log (t : ℝ) + 1 - 2 * c)| ≤
      (8 + 2 + 3 * (c + 1) ^ 2 + (2 * c + c ^ 2)) / (t : ℝ) := by
    rw [hdiff_eq]
    have h1 := abs_add_le
      (((t : ℝ) + c - 1) * (Real.log (1 + 2 / (t : ℝ)) - 2 / (t : ℝ)) +
        ((t : ℝ) + 1) * (Real.log (1 + 1 / (t : ℝ)) - 1 / (t : ℝ)) -
        (2 * (t : ℝ) + c - 1) * (Real.log (1 + (c + 1) / (t : ℝ)) - (c + 1) / (t : ℝ)))
      ((2 * c - c ^ 2) / (t : ℝ))
    have h2 := htri1
      (((t : ℝ) + c - 1) * (Real.log (1 + 2 / (t : ℝ)) - 2 / (t : ℝ)) +
        ((t : ℝ) + 1) * (Real.log (1 + 1 / (t : ℝ)) - 1 / (t : ℝ)))
      ((2 * (t : ℝ) + c - 1) * (Real.log (1 + (c + 1) / (t : ℝ)) - (c + 1) / (t : ℝ)))
    have h3 := abs_add_le
      (((t : ℝ) + c - 1) * (Real.log (1 + 2 / (t : ℝ)) - 2 / (t : ℝ)))
      (((t : ℝ) + 1) * (Real.log (1 + 1 / (t : ℝ)) - 1 / (t : ℝ)))
    have hcomb : (8 + 2 + 3 * (c + 1) ^ 2 + (2 * c + c ^ 2)) / (t : ℝ) =
        8 / (t : ℝ) + 2 / (t : ℝ) + 3 * (c + 1) ^ 2 / (t : ℝ) + (2 * c + c ^ 2) / (t : ℝ) := by
      ring
    rw [hcomb]
    linarith
  have hnum : 8 + 2 + 3 * (c + 1) ^ 2 + (2 * c + c ^ 2) ≤ 20 * (Real.log (t : ℝ)) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := by linarith
    have h1_le_L : 1 ≤ Real.log (t : ℝ) := by linarith
    have h4_le_L2 : 4 ≤ (Real.log (t : ℝ)) ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.log (t : ℝ)) ^ 2 := by gcongr
    have hc_le_L2 : c ≤ (Real.log (t : ℝ)) ^ 2 := by
      calc c ≤ Real.log (t : ℝ) := hc_log
        _ = 1 * Real.log (t : ℝ) := by ring
        _ ≤ Real.log (t : ℝ) * Real.log (t : ℝ) := by gcongr
        _ = (Real.log (t : ℝ)) ^ 2 := by ring
    have hc2_le_L2 : c ^ 2 ≤ (Real.log (t : ℝ)) ^ 2 := by gcongr
    have hcp1_sq : (c + 1) ^ 2 ≤ 4 * (Real.log (t : ℝ)) ^ 2 := by
      have hcp1 : c + 1 ≤ 2 * Real.log (t : ℝ) := by linarith
      calc (c + 1) ^ 2 ≤ (2 * Real.log (t : ℝ)) ^ 2 := by gcongr
        _ = 4 * (Real.log (t : ℝ)) ^ 2 := by ring
    linarith
  exact hsum.trans (div_le_div_of_nonneg_right hnum ht_pos.le)

/-- Asymptotic expansion `κ_t = 2t + (1/2) log t + 1/2 + O((log t)^2 / t)`. -/
theorem kappaTransition_asymptotic :
    (fun t : ℕ ↦ kappaTransition t - (2 * (t : ℝ) + (1 / 2 : ℝ) * Real.log (t : ℝ) + 1 / 2))
      =O[Filter.atTop] (fun t : ℕ ↦ (Real.log (t : ℝ)) ^ 2 / (t : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, Filter.eventually_atTop.mpr ⟨30000, fun t ht ↦ ?_⟩⟩
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge : (30000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htwo_lt_log : 2 < Real.log (t : ℝ) := two_lt_log_of_ge ht
  have hlog_le_div : Real.log (t : ℝ) ≤ (t : ℝ) / 80 := log_le_div_eighty ht
  set err : ℝ := 20 * (Real.log (t : ℝ)) ^ 2 / (t : ℝ)
  have herr_pos : 0 < err := by positivity
  have herr_le : err ≤ (1 / 4 : ℝ) * Real.log (t : ℝ) := by
    simp only [err]
    rw [div_le_iff₀ ht_pos]
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := by linarith
    calc
      20 * (Real.log (t : ℝ)) ^ 2
        = 20 * Real.log (t : ℝ) * Real.log (t : ℝ) := by ring
      _ ≤ 20 * ((t : ℝ) / 80) * Real.log (t : ℝ) := by gcongr
      _ = (1 / 4 : ℝ) * Real.log (t : ℝ) * (t : ℝ) := by ring
  set c0 : ℝ := (1 / 2 : ℝ) * Real.log (t : ℝ) + 1 / 2
  set c_lo : ℝ := c0 - err
  set c_hi : ℝ := c0 + err
  have hc0_ub : c0 ≤ (3 / 4 : ℝ) * Real.log (t : ℝ) := by
    simp only [c0]; linarith
  have hc_lo_nn : 0 ≤ c_lo := by
    simp only [c_lo, c0]; linarith
  have hc_lo_ub : c_lo ≤ Real.log (t : ℝ) := by
    simp only [c_lo]; linarith
  have hc_hi_nn : 0 ≤ c_hi := by linarith
  have hc_hi_ub : c_hi ≤ Real.log (t : ℝ) := by
    simp only [c_hi]; linarith
  have hapx_lo := phiFun_two_mul_add_approx ht hc_lo_nn hc_lo_ub
  have hapx_hi := phiFun_two_mul_add_approx ht hc_hi_nn hc_hi_ub
  have hphi_lo : 0 < phiFun t (2 * (t : ℝ) + c_lo) := by
    have hlead : Real.log (t : ℝ) + 1 - 2 * c_lo = 2 * err := by
      simp only [c_lo, c0]; ring
    have hlow := (abs_le.mp hapx_lo).1
    rw [hlead] at hlow
    linarith
  have hphi_hi : phiFun t (2 * (t : ℝ) + c_hi) < 0 := by
    have hlead : Real.log (t : ℝ) + 1 - 2 * c_hi = -(2 * err) := by
      simp only [c_hi, c0]; ring
    have hhigh := (abs_le.mp hapx_hi).2
    rw [hlead] at hhigh
    linarith
  have hlt_lo : 2 * (t : ℝ) + c_lo < kappaTransition t := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq, phiFun_kappaTransition ht1] at hphi_lo
      exact lt_irrefl 0 hphi_lo
    · have := phiFun_neg_of_gt_kappa ht1 hgt
      linarith
  have hlt_hi : kappaTransition t < 2 * (t : ℝ) + c_hi := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, phiFun_kappaTransition ht1] at hphi_hi
      exact lt_irrefl 0 hphi_hi
    · have hx1 : (t : ℝ) + 1 < 2 * (t : ℝ) + c_hi := by linarith
      have := phiFun_pos_of_lt_kappa ht1 hx1 hlt
      linarith
  have habs_diff : |kappaTransition t - (2 * (t : ℝ) + c0)| ≤ err := by
    rw [abs_le]
    simp only [c_lo, c_hi] at hlt_lo hlt_hi
    exact ⟨by linarith, by linarith⟩
  have hnorm_rhs : ‖(Real.log (t : ℝ)) ^ 2 / (t : ℝ)‖ = (Real.log (t : ℝ)) ^ 2 / (t : ℝ) := by
    rw [Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, hnorm_rhs]
  calc
    |kappaTransition t - (2 * (t : ℝ) + (1 / 2 : ℝ) * Real.log (t : ℝ) + 1 / 2)|
      = |kappaTransition t - (2 * (t : ℝ) + c0)| := by simp only [c0]; ring_nf
    _ ≤ err := habs_diff
    _ = 20 * ((Real.log (t : ℝ)) ^ 2 / (t : ℝ)) := by simp only [err]; ring

end PhaseTransition

/-! ### 3. Appendix: Non-integrality of `κ_t` (`Nat.mihailescu_catalan`) -/

section NonIntegrality

private lemma exists_pow_of_factorization_eq {n y e f : ℕ} (hn : 1 < n) (he : 0 < e) (hef : e < f)
    (hval : ∀ p : ℕ, p.Prime → p ∣ n → e * n.factorization p = f * y.factorization p) :
    ∃ X b : ℕ, 1 < X ∧ 1 < b ∧ n = X ^ b := by
  set g : ℕ := Nat.gcd e f
  set a : ℕ := e / g
  set b : ℕ := f / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left f he
  have ha_mul : a * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_left e f)
  have hb_mul : b * g = f := Nat.div_mul_cancel (Nat.gcd_dvd_right e f)
  have hab_cop : Nat.Coprime b a := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦ by
    rw [ha0, zero_mul] at ha_mul
    exact he.ne' ha_mul.symm
  have hab_lt : a < b := by
    by_contra hle
    push Not at hle
    have hfe : f ≤ e := by
      rw [← hb_mul, ← ha_mul]
      exact Nat.mul_le_mul_right g hle
    linarith
  have hb_gt1 : 1 < b := by omega
  have hdvd : ∀ p : ℕ, b ∣ n.factorization p := by
    intro p
    by_cases hp : p.Prime ∧ p ∣ n
    · have hmul := hval p hp.1 hp.2
      have hmul' : g * (a * n.factorization p) = g * (b * y.factorization p) := by
        calc
          g * (a * n.factorization p) = (a * g) * n.factorization p := by ring
          _ = e * n.factorization p := by rw [ha_mul]
          _ = f * y.factorization p := hmul
          _ = (b * g) * y.factorization p := by rw [hb_mul]
          _ = g * (b * y.factorization p) := by ring
      have hcancel : a * n.factorization p = b * y.factorization p :=
        Nat.eq_of_mul_eq_mul_left hg_pos hmul'
      have hdvd_mul : b ∣ a * n.factorization p := ⟨y.factorization p, hcancel⟩
      exact hab_cop.dvd_of_dvd_mul_left hdvd_mul
    · rw [not_and_or] at hp
      rcases hp with hp_np | hp_ndvd
      · rw [Nat.factorization_eq_zero_of_not_prime n hp_np]
        exact dvd_zero b
      · rw [Nat.factorization_eq_zero_of_not_dvd hp_ndvd]
        exact dvd_zero b
  set X : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / b)
  have hX_pow : X ^ b = n := by
    calc
      X ^ b = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / b)) ^ b := by
          simp only [X, Finset.prod_pow]
      _ = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]
      _ = n := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  have hX_gt1 : 1 < X := by
    by_contra hX_le
    have hX01 : X = 0 ∨ X = 1 := by omega
    rcases hX01 with hX0 | hX1
    · rw [hX0, zero_pow (by omega)] at hX_pow
      omega
    · rw [hX1, one_pow] at hX_pow
      omega
  exact ⟨X, b, hX_gt1, hb_gt1, hX_pow.symm⟩

/-- Non-integrality of the transition threshold `κ_t` (`Nat.mihailescu_catalan`). -/
theorem kappaTransition_not_int {t : ℕ} (ht : 1 ≤ t) :
    ¬ ∃ m : ℤ, (m : ℝ) = kappaTransition t := by
  rintro ⟨m, hm⟩
  have hgt := kappaTransition_gt_add_two ht
  rw [← hm] at hgt
  have hm_gt : (t : ℤ) + 2 < m := by exact_mod_cast hgt
  have hm_nn : 0 ≤ m := by omega
  set x : ℕ := m.toNat
  have hx_cast : (x : ℝ) = kappaTransition t := by
    rw [← hm]
    exact_mod_cast Int.toNat_of_nonneg hm_nn
  have hx_gt : t + 2 < x := by
    have : ((t + 2 : ℕ) : ℝ) < (x : ℝ) := by
      rw [hx_cast]
      simpa [Nat.cast_add] using kappaTransition_gt_add_two ht
    exact_mod_cast this
  set y : ℕ := x - t + 1
  have hy4 : 4 ≤ y := by omega
  have htrans := (phiFun_eq_zero_iff_transition (by
    have : ((t + 1 : ℕ) : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : t + 1 < x)
    simpa [Nat.cast_add] using this)).mp (by rw [hx_cast]; exact phiFun_kappaTransition ht)
  have heq_nat : (t + 2) ^ (y - 2) * (t + 1) ^ (t + 1) = y ^ (y + t - 2) := by
    have h1 : (((t + 2 : ℕ) : ℝ) ^ ((y - 2 : ℕ) : ℝ)) *
        (((t + 1 : ℕ) : ℝ) ^ ((t + 1 : ℕ) : ℝ)) =
        ((y : ℝ) ^ ((y + t - 2 : ℕ) : ℝ)) := by
      have hc1 : ((y - 2 : ℕ) : ℝ) = (x : ℝ) - (t : ℝ) - 1 := by
        have h : y - 2 = x - t - 1 := by omega
        rw [h, Nat.cast_sub (by omega : 1 ≤ x - t), Nat.cast_sub (by omega : t ≤ x)]
        norm_num
      have hc2 : ((y + t - 2 : ℕ) : ℝ) = (x : ℝ) - 1 := by
        have h : y + t - 2 = x - 1 := by omega
        rw [h, Nat.cast_sub (by omega : 1 ≤ x)]
        norm_num
      have hc3 : (y : ℝ) = (x : ℝ) - (t : ℝ) + 1 := by
        simp only [y]
        rw [Nat.cast_add, Nat.cast_sub (by omega : t ≤ x), Nat.cast_one]
      have hc4 : ((t + 2 : ℕ) : ℝ) = (t : ℝ) + 2 := by push_cast; rfl
      have hc5 : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; rfl
      rw [hc1, hc2, hc3, hc4, hc5]
      exact htrans
    simp only [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hcop : Nat.Coprime (t + 1) (t + 2) := by
    rw [show t + 2 = (t + 1) + 1 by ring]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hval_t2 : ∀ p : ℕ, p.Prime → p ∣ t + 2 →
      (y - 2) * (t + 2).factorization p = (y + t - 2) * y.factorization p := by
    intro p hp hpdvd
    have hnotdvd : ¬ p ∣ t + 1 := fun h1 ↦
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt h1 hpdvd hcop
    have hfac_eq := congrArg (fun z : ℕ ↦ z.factorization p) heq_nat
    have hmul := Nat.factorization_mul (pow_ne_zero (y - 2) (by omega : t + 2 ≠ 0))
      (pow_ne_zero (t + 1) (by omega : t + 1 ≠ 0))
    rw [hmul, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hnotdvd, mul_zero, add_zero] at hfac_eq
    exact hfac_eq
  have hval_t1 : ∀ p : ℕ, p.Prime → p ∣ t + 1 →
      (t + 1) * (t + 1).factorization p = (y + t - 2) * y.factorization p := by
    intro p hp hpdvd
    have hnotdvd : ¬ p ∣ t + 2 := fun h2 ↦
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpdvd h2 hcop
    have hfac_eq := congrArg (fun z : ℕ ↦ z.factorization p) heq_nat
    have hmul := Nat.factorization_mul (pow_ne_zero (y - 2) (by omega : t + 2 ≠ 0))
      (pow_ne_zero (t + 1) (by omega : t + 1 ≠ 0))
    rw [hmul, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hnotdvd, mul_zero, zero_add] at hfac_eq
    exact hfac_eq
  obtain ⟨X, b, hX, hb, hXt2⟩ := exists_pow_of_factorization_eq
    (by omega : 1 < t + 2) (by omega : 0 < y - 2) (by omega : y - 2 < y + t - 2) hval_t2
  obtain ⟨Y, c, hY, hc, hYt1⟩ := exists_pow_of_factorization_eq
    (by omega : 1 < t + 1) (by omega : 0 < t + 1) (by omega : t + 1 < y + t - 2) hval_t1
  have hcat_eq : X ^ b = Y ^ c + 1 := by
    rw [← hXt2, ← hYt1]
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Nat.mihailescu_catalan hX hY hb hc hcat_eq
  have ht7 : t = 7 := by omega
  subst ht7
  have heq7 : 3 ^ (2 * (y - 2)) * 2 ^ 24 = y ^ (y + 5) := by
    have h9 : 9 ^ (y - 2) * 8 ^ 8 = y ^ (y + 5) := by simpa using heq_nat
    have h3 : (9 : ℕ) ^ (y - 2) = 3 ^ (2 * (y - 2)) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    have h2 : (8 : ℕ) ^ 8 = 2 ^ 24 := by norm_num
    rw [← h3, ← h2]
    exact h9
  have hval2 := congrArg (fun z : ℕ ↦ z.factorization 2) heq7
  rw [Nat.factorization_mul (pow_ne_zero (2 * (y - 2)) (by norm_num))
      (pow_ne_zero 24 (by norm_num)),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3), mul_zero,
    zero_add, Nat.Prime.factorization_self Nat.prime_two, mul_one] at hval2
  have h2_dvd_y : 2 ∣ y := by
    by_contra hndvd
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero] at hval2
    norm_num at hval2
  have hy5_dvd : y + 5 ∣ 24 := ⟨y.factorization 2, hval2⟩
  have hy5_odd_cop : Nat.Coprime (y + 5) 8 := by
    obtain ⟨q, hq⟩ := h2_dvd_y
    rw [hq, show 2 * q + 5 = 2 * (q + 2) + 1 by ring, show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact Nat.Coprime.pow_right 3 (by simp)
  have hy5_dvd_3 : y + 5 ∣ 3 := by
    rw [show (24 : ℕ) = 8 * 3 by norm_num] at hy5_dvd
    exact hy5_odd_cop.dvd_of_dvd_mul_left hy5_dvd
  have hy5_le_3 : y + 5 ≤ 3 := Nat.le_of_dvd (by norm_num) hy5_dvd_3
  omega

/-- Positivity `0 < phiFun t k` for `t + 2 ≤ k ≤ ⌊κ_t⌋` (`Nat.mihailescu_catalan`). -/
theorem phiFun_pos_of_le_floor_kappa {k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hle : k ≤ Nat.floor (kappaTransition t)) : 0 < phiFun t (k : ℝ) :=
  phiFun_pos_of_le_floor ht htk (kappaTransition_not_int ht) hle

/-- Negativity `phiFun t k < 0` for `⌈κ_t⌉ ≤ k` (`Nat.mihailescu_catalan`). -/
theorem phiFun_neg_of_ceil_le_kappa {k t : ℕ} (ht : 1 ≤ t)
    (hle : Nat.ceil (kappaTransition t) ≤ k) : phiFun t (k : ℝ) < 0 := by
  have hle_kappa : kappaTransition t ≤ (k : ℝ) :=
    (Nat.le_ceil (kappaTransition t)).trans (by exact_mod_cast hle)
  have hne_kappa : kappaTransition t ≠ (k : ℝ) := fun heq ↦
    kappaTransition_not_int ht ⟨(k : ℤ), by simpa using heq.symm⟩
  exact phiFun_neg_of_gt_kappa ht (lt_of_le_of_ne hle_kappa hne_kappa)

end NonIntegrality

end Papers.arxiv_2608_06810

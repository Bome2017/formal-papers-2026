module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.GeneralRates
public import Papers.arxiv_2605_28613.GeneralRatesGap
public import Papers.arxiv_2605_28613.GeneralRatesGapNeg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# General-`N` Scaling and Unconditional Power Convergence (`arXiv:2605.28613`)

Establishes scaling identities for `scalarRec`, `tNPlus`, `tNId`, `t1ThresholdN`, and
positivity/bound properties of `t0ThresholdN`, together with the unconditional general-`N`
(`N ≥ 2`) power-level convergence rate (`scalarRec_pow_close_of_ge_tNId`) under `tNId`.
-/

public section

noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2605_28613

/-! ### 1. Rescaling Identities and `t0ThresholdN` Basic Properties -/

theorem scalarRec_scale {N : ℕ} (hN : 1 ≤ N) (α η μ : ℝ) (hμ₀ : 0 < μ) (k : ℕ) :
    let M := μ ^ ((1 : ℝ) / (N : ℝ))
    scalarRec N α η μ k = M * scalarRec N (α / M) (η * M ^ (2 * N - 2)) 1 k := by
  intro M
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀.le hN
  induction k with
  | zero => simp only [scalarRec_zero]; field_simp [hM₀.ne']
  | succ k ih =>
      set y := scalarRec N (α / M) (η * M ^ (2 * N - 2)) 1 k
      rw [scalarRec_succ, ih, scalarRec_succ]
      have hp1 : M ^ (N - 1) * M ^ N = M ^ (2 * N - 2) * M := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [mul_pow, mul_pow, ← hMN]
      linear_combination -(η * y ^ (N - 1) * (y ^ N - 1)) * hp1

theorem tNPlus_scale {N : ℕ} (hN : 2 ≤ N) {μ y α : ℝ} (hμ₀ : 0 < μ) (_hα : 0 < α)
    (_hαy : α ≤ y) (_hyμ : y ^ N < μ) :
    let M := μ ^ ((1 : ℝ) / (N : ℝ))
    tNPlus N μ y α = (1 / M ^ (2 * N - 2)) * tNPlus N 1 (y / M) (α / M) := by
  intro M
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀.le (by omega)
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ ↦ 1 / (x ^ (N - 1) * (μ - x ^ N))) hM₀.ne'
    (a := α / M) (b := y / M)
  rw [mul_div_cancel₀ _ hM₀.ne', mul_div_cancel₀ _ hM₀.ne'] at hcomp
  have hcomp' : ∫ x in α..y, 1 / (x ^ (N - 1) * (μ - x ^ N)) =
      M * ∫ x in α / M..y / M, 1 / ((M * x) ^ (N - 1) * (μ - (M * x) ^ N)) := by
    rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hM₀.ne', one_mul]
  rw [tNPlus_def, tNPlus_def, hcomp', ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hneM : M ≠ 0 := hM₀.ne'
  have hp1 : M ^ (N - 1) * M ^ N = M ^ (2 * N - 2) * M := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [mul_pow, mul_pow, ← hMN]
  have hfac : M ^ (N - 1) * x ^ (N - 1) * (M ^ N - M ^ N * x ^ N) =
      (M ^ (N - 1) * M ^ N) * (x ^ (N - 1) * (1 - x ^ N)) := by ring
  rw [hfac, hp1]
  have hmul_div : M * (1 / ((M ^ (2 * N - 2) * M) * (x ^ (N - 1) * (1 - x ^ N)))) =
      1 / M ^ (2 * N - 2) * (1 / (x ^ (N - 1) * (1 - x ^ N))) := by
    rw [one_div, mul_inv, mul_inv]
    calc M * ((M ^ (2 * N - 2))⁻¹ * M⁻¹ * (x ^ (N - 1) * (1 - x ^ N))⁻¹)
        = (M * M⁻¹) * (M ^ (2 * N - 2))⁻¹ * (x ^ (N - 1) * (1 - x ^ N))⁻¹ := by ring
      _ = 1 * (M ^ (2 * N - 2))⁻¹ * (x ^ (N - 1) * (1 - x ^ N))⁻¹ := by
          rw [mul_inv_cancel₀ hneM]
      _ = 1 / M ^ (2 * N - 2) * (1 / (x ^ (N - 1) * (1 - x ^ N))) := by
          rw [one_mul, one_div, one_div]
  exact hmul_div

theorem tNId_scale {N : ℕ} (hN : 2 ≤ N) {α η μ eps : ℝ} (hα : 0 < α) (hμ₀ : 0 < μ) :
    let M := μ ^ ((1 : ℝ) / (N : ℝ))
    tNId N μ eps α η = tNId N 1 (eps / M) (α / M) (η * M ^ (2 * N - 2)) := by
  intro M
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ₀ _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ₀.le (by omega)
  have hM2 : M ^ (2 * N - 2) = μ ^ (2 - 2 / (N : ℝ)) := rpow_one_div_pow_two_sub hμ₀.le hN
  have hc₀ : 0 < cConst N := cConst_pos hN
  have hc₁ : cConst N < 1 := cConst_lt_one hN
  have hgt_iff : α ^ N < μ ↔ (α / M) ^ N < 1 := by rw [div_pow, hMN, div_lt_one hμ₀]
  have hinfl_iff : α ^ N < cConst N * μ ↔ (α / M) ^ N < cConst N * 1 := by
    rw [div_pow, hMN, div_lt_iff₀ hμ₀, mul_one]
  rw [tNId_def, tNId_def]
  by_cases hgt : α ^ N < μ
  · have hgt' : (α / M) ^ N < 1 := hgt_iff.mp hgt
    rw [ite_eq_left hgt, ite_eq_left hgt']
    have hphase2 :
        (Real.log (μ ^ ((1 : ℝ) / (N : ℝ)) / eps) -
          |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) /
          |Real.log (1 - η * (N : ℝ) * cConst N * μ ^ (2 - 2 / (N : ℝ)))| =
        (Real.log ((1 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) / (eps / M)) -
          |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) /
          |Real.log (1 - (η * M ^ (2 * N - 2)) * (N : ℝ) * cConst N *
            (1 : ℝ) ^ (2 - 2 / (N : ℝ)))| := by
      rw [Real.one_rpow, Real.one_rpow, mul_one, ← hM2, div_div_eq_mul_div, one_mul]
      change (Real.log (M / eps) - |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) /
          |Real.log (1 - η * (N : ℝ) * cConst N * M ^ (2 * N - 2))| = _
      rw [show η * M ^ (2 * N - 2) * (N : ℝ) * cConst N =
        η * (N : ℝ) * cConst N * M ^ (2 * N - 2) by ring]
    by_cases hinfl : α ^ N < cConst N * μ
    · have hinfl' : (α / M) ^ N < cConst N * 1 := hinfl_iff.mp hinfl
      rw [ite_eq_left hinfl, ite_eq_left hinfl', hphase2]
      have hxc_div : (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) / M =
          (cConst N * 1) ^ ((1 : ℝ) / (N : ℝ)) := by
        rw [Real.mul_rpow hc₀.le hμ₀.le, mul_one]; field_simp [hM₀.ne']; rfl
      have hα_lt_xc : α / M < (cConst N * 1) ^ ((1 : ℝ) / (N : ℝ)) := by
        rw [← hxc_div]; exact div_lt_div_of_pos_right (by
          by_contra hle; push Not at hle
          have := pow_le_pow_left₀ (Real.rpow_nonneg (mul_pos hc₀ hμ₀).le _) hle N
          rw [rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)] at this; linarith) hM₀
      have hxcN : ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) ^ N < μ := by
        rw [rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)]
        exact mul_lt_of_lt_one_left hμ₀ hc₁
      have hα_le_xc : α ≤ (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) :=
        (div_le_div_iff_of_pos_right hM₀).mp (by rw [hxc_div]; exact hα_lt_xc.le)
      have htp := tNPlus_scale hN hμ₀ hα hα_le_xc hxcN
      dsimp only at htp
      rw [show (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) / μ ^ ((1 : ℝ) / (N : ℝ)) =
        (cConst N * 1) ^ ((1 : ℝ) / (N : ℝ)) from hxc_div] at htp
      have ht1 : (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α =
          (1 / (η * M ^ (2 * N - 2))) * tNPlus N 1 ((cConst N * 1) ^ ((1 : ℝ) / (N : ℝ)))
            (α / M) := by
        rw [htp]; dsimp only [M]; field_simp [hM₀.ne']
      have hceil_arg : ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) - α) /
            (η * α ^ (N - 1) * (1 - cConst N) * μ) =
          ((cConst N * 1) ^ ((1 : ℝ) / (N : ℝ)) - α / M) /
            ((η * M ^ (2 * N - 2)) * (α / M) ^ (N - 1) * (1 - cConst N) * 1) := by
        have hxc_mul : (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) =
            (cConst N * 1) ^ ((1 : ℝ) / (N : ℝ)) * M := by
          rw [Real.mul_rpow hc₀.le hμ₀.le, mul_one]
        have hp2 : M ^ (2 * N - 2) = M ^ (N - 1) * M ^ (N - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hxc_mul, div_pow, hp2, ← hMN]
        have hpN : M ^ N = M ^ (N - 1) * M := by rw [← pow_succ]; congr 1; omega
        rw [hpN]; field_simp [hM₀.ne']
      rw [ht1, hceil_arg]
    · have hinfl' : ¬ ((α / M) ^ N < cConst N * 1) := by rwa [← hinfl_iff]
      rw [ite_eq_right hinfl, ite_eq_right hinfl', zero_add, zero_add, hphase2]
  · have hgt' : ¬ ((α / M) ^ N < 1) := by rwa [← hgt_iff]
    rw [ite_eq_right hgt, ite_eq_right hgt', ite_eq_left hμ₀, ite_eq_left zero_lt_one,
      ← hM2, Real.one_rpow, mul_one]
    have harg : α / eps = (α / M) / (eps / M) := by field_simp [hM₀.ne']
    rw [harg, show η * (N : ℝ) * M ^ (2 * N - 2) = η * M ^ (2 * N - 2) * (N : ℝ) by ring]

theorem t1ThresholdN_scale {N : ℕ} (hN : 2 ≤ N) {lamNext eps' α η : ℝ}
    (hlam₀ : 0 < lamNext) (hα : 0 < α) (hα_le : α ^ N ≤ eps' * lamNext)
    (hε'₀ : 0 < eps') (hε'₁ : eps' < 1) :
    let M := lamNext ^ ((1 : ℝ) / (N : ℝ))
    t1ThresholdN N lamNext eps' α η =
      t1ThresholdN N 1 eps' (α / M) (η * M ^ (2 * N - 2)) := by
  intro M
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hlam₀ _
  have hMN : M ^ N = lamNext := rpow_one_div_pow_nat hlam₀.le (by omega)
  have hy_div : (eps' * lamNext) ^ ((1 : ℝ) / (N : ℝ)) / M =
      (eps' * 1) ^ ((1 : ℝ) / (N : ℝ)) := by
    rw [Real.mul_rpow hε'₀.le hlam₀.le, mul_one]; field_simp [hM₀.ne']; rfl
  have hαy : α ≤ (eps' * lamNext) ^ ((1 : ℝ) / (N : ℝ)) := by
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (mul_pos hε'₀ hlam₀).le _) (by omega : N ≠ 0)
    rw [rpow_one_div_pow_nat (mul_pos hε'₀ hlam₀).le (by omega)] at this; linarith
  have hyN : ((eps' * lamNext) ^ ((1 : ℝ) / (N : ℝ))) ^ N < lamNext := by
    rw [rpow_one_div_pow_nat (mul_pos hε'₀ hlam₀).le (by omega)]
    exact mul_lt_of_lt_one_left hlam₀ hε'₁
  rw [t1ThresholdN_def, t1ThresholdN_def, tNPlus_scale hN hlam₀ hα hαy hyN]
  rw [show (eps' * lamNext) ^ ((1 : ℝ) / (N : ℝ)) / lamNext ^ ((1 : ℝ) / (N : ℝ)) =
    (eps' * 1) ^ ((1 : ℝ) / (N : ℝ)) from hy_div, mul_one]
  dsimp only [M]; field_simp [hM₀.ne']

theorem t0ThresholdN_mode_le (N : ℕ) {L : ℕ} (hL : 0 < L) (lams : Fin L → ℝ) (ε α η : ℝ)
    (j : Fin L) :
    tNId N (lams j) ((lams j) ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε) α η ≤
      t0ThresholdN N hL lams ε α η := by
  rw [t0ThresholdN_def]
  exact Finset.le_sup' (fun l : Fin L ↦
    tNId N (lams l) ((lams l) ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε) α η)
    (Finset.mem_univ j)

theorem t0ThresholdN_pos {N L : ℕ} (hN : 2 ≤ N) (hL : 0 < L) {lams : Fin L → ℝ}
    {ε α η : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hα : 0 < α) (hη₀ : 0 < η)
    (hα_lt : α ^ N < lams ⟨0, hL⟩)
    (hη_lt : η * (N : ℝ) * cConst N * (lams ⟨0, hL⟩) ^ (2 - 2 / (N : ℝ)) < 1) :
    0 < t0ThresholdN N hL lams ε α η := by
  set μ := lams ⟨0, hL⟩
  have hc₀ : 0 < cConst N := cConst_pos hN
  have hc₁ : cConst N < 1 := cConst_lt_one hN
  have hμ_gt : α ^ N < μ := hα_lt
  have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hμ_gt
  set tol := μ ^ ((1 : ℝ) / (N : ℝ)) / (4 * (N : ℝ)) * ε
  have htol_pos : 0 < tol := by positivity
  have hc_pow : (cConst N) ^ ((1 : ℝ) / (N : ℝ)) < 1 := cConst_one_div_rpow_lt_one hN
  have h1c : 0 < 1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)) := sub_pos.mpr hc_pow
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have htol_lt : tol < μ ^ ((1 : ℝ) / (N : ℝ)) * (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ))) := by
    set t := 1 / (4 * (N : ℝ))
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one (by positivity)]; linarith
    have hbern : 1 - (N : ℝ) * t ≤ (1 - t) ^ N := by
      have hgen : ∀ k : ℕ, 1 - (k : ℝ) * t ≤ (1 - t) ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
            push_cast
            calc 1 - ((k : ℝ) + 1) * t
                ≤ 1 - ((k : ℝ) + 1) * t + (k : ℝ) * t ^ 2 :=
                  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t))
              _ = (1 - t) * (1 - (k : ℝ) * t) := by ring
              _ ≤ (1 - t) * (1 - t) ^ k := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht1)
              _ = (1 - t) ^ (k + 1) := (pow_succ' _ _).symm
      exact hgen N
    have hNt : (N : ℝ) * t = 1 / 4 := by
      have hNne : (N : ℝ) ≠ 0 := by linarith
      dsimp only [t]; field_simp [hNne]
    have hc_pow_lt : (cConst N) ^ ((1 : ℝ) / (N : ℝ)) < 1 - t := by
      have hc12 : cConst N < 1 / 2 := cConst_lt_half hN
      by_contra hge; push Not at hge
      have hp := pow_le_pow_left₀ (sub_nonneg.mpr ht1) hge N
      rw [rpow_one_div_pow_nat hc₀.le (by omega)] at hp
      linarith
    have hM₀ : 0 < μ ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos hμ₀ _
    calc tol = μ ^ ((1 : ℝ) / (N : ℝ)) * (t * ε) := by dsimp only [tol, t]; ring
      _ < μ ^ ((1 : ℝ) / (N : ℝ)) * t :=
          mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right ht0 hε₁) hM₀
      _ ≤ μ ^ ((1 : ℝ) / (N : ℝ)) * (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hM₀.le
  refine lt_of_lt_of_le ?_ (t0ThresholdN_mode_le N hL lams ε α η ⟨0, hL⟩)
  rw [tNId_def, ite_eq_left hμ_gt]
  have hp1_nn : 0 ≤ (if α ^ N < cConst N * μ then
      (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α +
        (⌈((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) - α) /
          (η * α ^ (N - 1) * (1 - cConst N) * μ)⌉ : ℝ)
      else 0) := by
    split_ifs with hαc
    · have hxc_le : α ≤ (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt
          (Real.rpow_nonneg (mul_pos hc₀ hμ₀).le _) (by omega : N ≠ 0)
        rw [rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)] at this; linarith
      have hxcN : ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) ^ N < μ := by
        rw [rpow_one_div_pow_nat (mul_pos hc₀ hμ₀).le (by omega)]
        exact mul_lt_of_lt_one_left hμ₀ hc₁
      have hp1 : 0 ≤ (1 / η) * tNPlus N μ ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))) α :=
        mul_nonneg (by positivity) (tNPlus_nonneg hα hxc_le hxcN)
      have hceil : 0 ≤ (⌈((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)) - α) /
          (η * α ^ (N - 1) * (1 - cConst N) * μ)⌉ : ℝ) := by
        exact_mod_cast Int.ceil_nonneg (div_nonneg (sub_nonneg.mpr hxc_le) (by
          have : 0 ≤ 1 - cConst N := (sub_pos.mpr hc₁).le; positivity))
      linarith
    · exact le_rfl
  have hnum_pos : 0 < Real.log (μ ^ ((1 : ℝ) / (N : ℝ)) / tol) -
      |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))| := by
    rw [abs_of_neg (Real.log_neg h1c (by linarith [Real.rpow_pos_of_pos hc₀ ((1 : ℝ) / (N : ℝ))])),
      sub_neg_eq_add, ← Real.log_mul (div_pos (Real.rpow_pos_of_pos hμ₀ _) htol_pos).ne' h1c.ne']
    refine Real.log_pos ?_
    rw [div_mul_eq_mul_div, one_lt_div htol_pos]
    exact htol_lt
  have hden_pos : 0 < |Real.log (1 - η * (N : ℝ) * cConst N * μ ^ (2 - 2 / (N : ℝ)))| := by
    have hr₀ : 0 < η * (N : ℝ) * cConst N * μ ^ (2 - 2 / (N : ℝ)) := by positivity
    exact abs_pos.mpr (Real.log_neg (sub_pos.mpr hη_lt) (by linarith)).ne
  linarith [div_pos hnum_pos hden_pos]

/-! ### 2. Normalized `μ = 1` Power Contraction for `N ≥ 4` -/

private theorem scalarRec_shift (N : ℕ) (α η μ : ℝ) (m t : ℕ) :
    scalarRec N α η μ (m + t) = scalarRec N (scalarRec N α η μ m) η μ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.add_succ, scalarRec_succ, scalarRec_succ, ih]

private theorem pow_one_sub_step_le {N : ℕ} (hN : 2 ≤ N) {η x : ℝ} (hη₀ : 0 ≤ η) (hx₀ : 0 < x)
    (hx₁ : x ≤ 1) (_hx'₁ : x - η * x ^ (N - 1) * (x ^ N - 1) ≤ 1) :
    let x' := x - η * x ^ (N - 1) * (x ^ N - 1)
    1 - x' ^ N ≤ (1 - η * (N : ℝ) * x ^ (2 * N - 2)) * (1 - x ^ N) := by
  intro x'
  have hxN : x ^ N ≤ 1 := pow_le_one₀ hx₀.le hx₁
  have hinc : 0 ≤ η * x ^ (N - 1) * (1 - x ^ N) :=
    mul_nonneg (mul_nonneg hη₀ (pow_nonneg hx₀.le (N - 1))) (sub_nonneg.mpr hxN)
  have hx_le : x ≤ x' := by
    linarith [show x' = x + η * x ^ (N - 1) * (1 - x ^ N) by dsimp only [x']; ring]
  have hsub := geom_sum_pow_sub x' x (by omega : 1 ≤ N)
  have hsum_ge : (N : ℝ) * x ^ (N - 1) ≤ ∑ i ∈ Finset.range N, x' ^ (N - 1 - i) * x ^ i :=
    geom_sum_ge_of_ge hx₀.le hx_le (le_rfl : x ≤ x) (N := N)
  have hp : x ^ (N - 1) * x ^ (N - 1) = x ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
  have hdiff_eq : x' - x = η * x ^ (N - 1) * (1 - x ^ N) := by dsimp only [x']; ring
  have hpow_ge : η * (N : ℝ) * x ^ (2 * N - 2) * (1 - x ^ N) ≤ x' ^ N - x ^ N := by
    rw [hsub, hdiff_eq]
    calc η * (N : ℝ) * x ^ (2 * N - 2) * (1 - x ^ N)
        = (η * x ^ (N - 1) * (1 - x ^ N)) * ((N : ℝ) * x ^ (N - 1)) := by
          linear_combination η * (N : ℝ) * (1 - x ^ N) * hp.symm
      _ ≤ (η * x ^ (N - 1) * (1 - x ^ N)) *
            ∑ i ∈ Finset.range N, x' ^ (N - 1 - i) * x ^ i :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  linarith

private theorem fHyb_monotoneOn {N : ℕ} (hN : 4 ≤ N) :
    MonotoneOn (fHyb N) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hxN1 : 0 < 1 - x ^ N := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by omega))
  have hyN1 : 0 < 1 - y ^ N := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
  have ht1 : -1 / (((N : ℝ) - 2) * x ^ (N - 2)) ≤ -1 / (((N : ℝ) - 2) * y ^ (N - 2)) := by
    have hpow := pow_le_pow_left₀ hx.1.le hxy (N - 2)
    have hden : 0 < ((N : ℝ) - 2) * x ^ (N - 2) := mul_pos hN2 (pow_pos hx.1 _)
    have h1 := one_div_le_one_div_of_le hden (mul_le_mul_of_nonneg_left hpow hN2.le)
    linarith [show -1 / (((N : ℝ) - 2) * x ^ (N - 2)) =
      -(1 / (((N : ℝ) - 2) * x ^ (N - 2))) by ring,
      show -1 / (((N : ℝ) - 2) * y ^ (N - 2)) = -(1 / (((N : ℝ) - 2) * y ^ (N - 2))) by ring]
  have ht2 : (1 / (N : ℝ)) * Real.log (x ^ N / (1 - x ^ N)) ≤
      (1 / (N : ℝ)) * Real.log (y ^ N / (1 - y ^ N)) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (pow_pos hx.1 N) hxN1) ?_)
      (by positivity)
    exact div_le_div₀ (pow_nonneg hy.1.le N) (pow_le_pow_left₀ hx.1.le hxy N) hyN1
      (sub_le_sub_left (pow_le_pow_left₀ hx.1.le hxy N) 1)
  rw [fHyb_def, fHyb_def]; exact add_le_add ht1 ht2

private theorem phase1_reach_xc_norm {N : ℕ} {α η : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (hinfl : α ^ N < cConst N) (hη₀ : 0 < η) (hη₁ : η < 1 / (N : ℝ)) :
    let xc := (cConst N) ^ ((1 : ℝ) / (N : ℝ))
    let m := (⌈(xc - α) / (η * α ^ (N - 1) * (1 - cConst N))⌉).toNat
    xc ≤ scalarRec N α η 1 m := by
  intro xc m
  have hc₀ : 0 < cConst N := cConst_pos hN
  have hc₁ : cConst N < 1 := cConst_lt_one hN
  have hxcN : xc ^ N = cConst N := rpow_one_div_pow_nat hc₀.le (by omega)
  have hηN : η < 1 / ((N : ℝ) * (1 : ℝ) ^ (2 - 2 / (N : ℝ))) := by
    simpa [Real.one_rpow, mul_one] using hη₁
  have hinv := scalarRec_mem_Icc_of_gt hN hα (lt_trans hinfl hc₁) hη₀ hηN
  have hmono : Monotone (scalarRec N α η 1) := monotone_nat_of_le_succ fun j ↦ (hinv j).2.1
  by_contra hlt; push Not at hlt
  set δ := η * α ^ (N - 1) * (1 - cConst N)
  have hδ₀ : 0 < δ := by have := sub_pos.mpr hc₁; positivity
  have hstep_lb : ∀ j : ℕ, j < m → δ ≤ scalarRec N α η 1 (j + 1) - scalarRec N α η 1 j :=
    fun j hjm ↦ by
    have hjN : scalarRec N α η 1 j ^ N < cConst N := by
      rw [← hxcN]; exact pow_lt_pow_left₀ (lt_of_le_of_lt (hmono hjm.le) hlt)
        (lt_of_lt_of_le hα (hinv j).1).le (by omega)
    rw [scalarRec_succ]
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le (hinv j).1 (N - 1)) hη₀.le)
      (show 1 - cConst N ≤ 1 - scalarRec N α η 1 j ^ N by linarith)
      (sub_pos.mpr hc₁).le (mul_nonneg hη₀.le (pow_nonneg (lt_of_lt_of_le hα (hinv j).1).le _))
    linarith [show δ = η * α ^ (N - 1) * (1 - cConst N) by rfl]
  have hsum_lb : ∀ n : ℕ, n ≤ m → (n : ℝ) * δ ≤ scalarRec N α η 1 n - α := fun n hnm ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        push_cast; linarith [ih (Nat.le_of_succ_le hnm), hstep_lb n (Nat.lt_of_succ_le hnm)]
  have hα_le_xc : α ≤ xc := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h (Real.rpow_nonneg hc₀.le _) (by omega : N ≠ 0)
    rw [hxcN] at this; linarith
  have hm_cast : (m : ℝ) = (⌈(xc - α) / δ⌉ : ℝ) := by
    dsimp only [m, δ]; exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))
  linarith [(div_le_iff₀ hδ₀).mp (hm_cast ▸ Int.le_ceil ((xc - α) / δ)), hsum_lb m le_rfl]

private theorem phase1_sub_xc_le_eps_norm {N : ℕ} {α η eps : ℝ} (hN : 4 ≤ N) (hα : 0 < α)
    (hμ : α ^ N < 1) (hη₀ : 0 < η) (hη₁ : η < 1 / (N : ℝ))
    (heps_big : 1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)) ≤ eps) {k : ℕ}
    (hk : (if α ^ N < cConst N * 1 then
      (1 / η) * tNPlus N 1 ((cConst N * 1) ^ ((1 : ℝ) / (N : ℝ))) α +
        (⌈((cConst N * 1) ^ ((1 : ℝ) / (N : ℝ)) - α) /
          (η * α ^ (N - 1) * (1 - cConst N) * 1)⌉ : ℝ) else 0) +
        (Real.log ((1 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) / eps) -
          |Real.log (1 - (cConst N) ^ ((1 : ℝ) / (N : ℝ)))|) /
          |Real.log (1 - η * (N : ℝ) * cConst N * (1 : ℝ) ^ (2 - 2 / (N : ℝ)))| ≤
        (k : ℝ)) :
    1 - scalarRec N α η 1 k ≤ eps := by
  set c := cConst N; set xc := c ^ ((1 : ℝ) / (N : ℝ))
  have hc₀ : 0 < c := cConst_pos (by omega)
  have hc₁ : c < 1 := cConst_lt_one (by omega)
  have hxc₀ : 0 < xc := Real.rpow_pos_of_pos hc₀ _
  have hxcN : xc ^ N = c := rpow_one_div_pow_nat hc₀.le (by omega)
  have hxc₁ : xc < 1 := cConst_one_div_rpow_lt_one (by omega)
  have h1xc₀ : 0 < 1 - xc := sub_pos.mpr hxc₁
  have hηN : η < 1 / ((N : ℝ) * (1 : ℝ) ^ (2 - 2 / (N : ℝ))) := by
    simpa [Real.one_rpow, mul_one] using hη₁
  have hinv := scalarRec_mem_Icc_of_gt (by omega) hα hμ hη₀ hηN
  have hmono : Monotone (scalarRec N α η 1) := monotone_nat_of_le_succ fun j ↦ (hinv j).2.1
  by_cases heps_init : 1 - α ≤ eps
  · linarith [(hinv k).1]
  · push Not at heps_init
    by_contra hfail; push Not at hfail
    set y := 1 - eps
    have hα_y : α < y := by dsimp only [y]; linarith
    have hy_xc : y ≤ xc := by dsimp only [y]; linarith
    have hdk_lt_y : scalarRec N α η 1 k < y := by dsimp only [y]; linarith
    have hinfl : α ^ N < c := by
      rw [← hxcN]; exact pow_lt_pow_left₀ (lt_of_lt_of_le hα_y hy_xc) hα.le (by omega)
    rw [ite_eq_left (by simpa using hinfl), mul_one, mul_one, Real.one_rpow, Real.one_rpow,
      mul_one] at hk
    set δ := η * α ^ (N - 1) * (1 - c)
    have hδ₀ : 0 < δ := by have := sub_pos.mpr hc₁; positivity
    have hstep_lb : ∀ j : ℕ, j < k → δ ≤ scalarRec N α η 1 (j + 1) - scalarRec N α η 1 j :=
      fun j hjk ↦ by
      have hjN : scalarRec N α η 1 j ^ N < c := by
        rw [← hxcN]
        exact pow_lt_pow_left₀ (lt_of_le_of_lt (hmono hjk.le) (lt_of_lt_of_le hdk_lt_y hy_xc))
          (lt_of_lt_of_le hα (hinv j).1).le (by omega)
      rw [scalarRec_succ]
      have hmul := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le (hinv j).1 (N - 1)) hη₀.le)
        (show 1 - c ≤ 1 - scalarRec N α η 1 j ^ N by linarith) (sub_pos.mpr hc₁).le
        (mul_nonneg hη₀.le (pow_nonneg (lt_of_lt_of_le hα (hinv j).1).le _))
      linarith [show δ = η * α ^ (N - 1) * (1 - c) by rfl]
    have hk_sum : (k : ℝ) * δ ≤ scalarRec N α η 1 k - α := by
      have hrec : ∀ n : ℕ, n ≤ k → (n : ℝ) * δ ≤ scalarRec N α η 1 n - α := fun n hnk ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
            push_cast; linarith [ih (Nat.le_of_succ_le hnk), hstep_lb n (Nat.lt_of_succ_le hnk)]
      exact hrec k le_rfl
    have hk_lt_div : (k : ℝ) < (y - α) / δ := by rw [lt_div_iff₀ hδ₀]; linarith
    have hy_pos : 0 < y := lt_trans hα hα_y
    have hint_split : tNPlus N 1 xc α = tNPlus N 1 y α + tNPlus N 1 xc y :=
      (tNPlus_add hα hα_y.le hy_xc (by rw [hxcN]; exact hc₁)).symm
    have hint1_nn : 0 ≤ tNPlus N 1 y α :=
      tNPlus_nonneg hα hα_y.le (lt_of_le_of_lt (pow_le_pow_left₀ hy_pos.le hy_xc N)
        (by rw [hxcN]; exact hc₁))
    set gxc := xc ^ (N - 1) * (1 - c)
    have hgxc_pos : 0 < gxc := mul_pos (pow_pos hxc₀ _) (sub_pos.mpr hc₁)
    have hint2_lb : (xc - y) / gxc ≤ tNPlus N 1 xc y := by
      rw [tNPlus_def]
      have hm := intervalIntegral.integral_mono_on hy_xc intervalIntegrable_const
        (tNPlus_integrable hy_pos hy_xc (by rw [hxcN]; exact hc₁)) fun x hx ↦ by
        have hx₀ : 0 < x := lt_of_lt_of_le hy_pos hx.1
        have hxN : x ^ N ≤ xc ^ N := pow_le_pow_left₀ hx₀.le hx.2 N
        have hxg : x ^ (N - 1) * (1 - x ^ N) ≤ gxc := by
          rw [show gxc = xc ^ (N - 1) * (1 - xc ^ N) by dsimp only [gxc]; rw [hxcN]]
          have hgm := gFun_monotoneOn (N := N) (μ := 1) (by omega) zero_lt_one
          rw [mul_one] at hgm
          exact hgm ⟨hx₀.le, hx.2⟩ ⟨hxc₀.le, le_rfl⟩ hx.2
        exact one_div_le_one_div_of_le
          (mul_pos (pow_pos hx₀ _) (sub_pos.mpr (lt_of_le_of_lt hxN (by rw [hxcN]; exact hc₁))))
          hxg
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith [show (xc - y) * (1 / gxc) = (xc - y) / gxc by ring]
    have hδ_le : δ ≤ η * gxc := by
      dsimp only [δ, gxc]; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hα.le (le_trans hα_y.le hy_xc) (N - 1)) hη₀.le) (sub_pos.mpr hc₁).le
    have hceil_split : (y - α) / δ + (xc - y) / (η * gxc) ≤ (⌈(xc - α) / δ⌉ : ℝ) := by
      have h1 : (xc - y) / (η * gxc) ≤ (xc - y) / δ :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hy_xc) hδ₀ hδ_le
      have h2 : (y - α) / δ + (xc - y) / δ = (xc - α) / δ := by ring
      linarith [Int.le_ceil ((xc - α) / δ)]
    set r := η * (N : ℝ) * c
    have hr₀ : 0 < r := by positivity
    have hr₁ : r < 1 := by
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hη_mul : η * (N : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp hη₁
      nlinarith
    have heps₀ : 0 < eps := lt_of_lt_of_le h1xc₀ heps_big
    have hxc_half : (1 / 2 : ℝ) ≤ xc := by
      by_contra hlt'; push Not at hlt'
      have hp := pow_lt_pow_left₀ hlt' hxc₀.le (by omega : N ≠ 0)
      rw [hxcN] at hp
      have h24 : (1 / 2 : ℝ) ^ N ≤ 1 / 16 :=
        le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN) (by norm_num)
      have hc3 : (3 / 7 : ℝ) ≤ c := by
        have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        dsimp only [c]; rw [cConst_def, le_div_iff₀ (by linarith)]; linarith
      linarith
    have h1c_le : 1 - c ≤ (N : ℝ) * (1 - xc) := by
      rw [← hxcN]
      have hsum := geom_sum_pow_sub 1 xc (by omega : 1 ≤ N)
      simp only [one_pow, one_mul] at hsum
      have hg : ∑ j ∈ Finset.range N, xc ^ j ≤ (N : ℝ) := by
        refine le_trans (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hxc₀.le hxc₁.le) ?_; simp
      rw [hsum]; linarith [mul_le_mul_of_nonneg_left hg h1xc₀.le]
    have hxc_pow_le : xc ^ (N - 1) ≤ 2 * c := by
      have hp : xc ^ (N - 1) * xc = c := by
        rw [← hxcN, ← pow_succ]; congr 1; omega
      nlinarith [pow_nonneg hxc₀.le (N - 1)]
    have hr_xc : η * gxc ≤ 2 * r * (1 - xc) := by
      dsimp only [gxc, r]
      have h1 : xc ^ (N - 1) * (1 - c) ≤ 2 * c * ((N : ℝ) * (1 - xc)) :=
        mul_le_mul hxc_pow_le h1c_le (sub_pos.mpr hc₁).le (by positivity)
      nlinarith
    have hlog_c : |Real.log (1 - xc)| = -Real.log (1 - xc) :=
      abs_of_neg (Real.log_neg h1xc₀ (by linarith))
    have hp2_lb : -((xc - y) / (r * (1 - xc))) ≤
        (Real.log (1 / eps) - |Real.log (1 - xc)|) / |Real.log (1 - r)| := by
      rw [hlog_c, sub_neg_eq_add, ← Real.log_mul (div_pos one_pos heps₀).ne' h1xc₀.ne',
        div_mul_eq_mul_div, one_mul, show (1 - xc) / eps = (eps / (1 - xc))⁻¹ by rw [inv_div],
        Real.log_inv, neg_div]
      have hlog_le : Real.log (eps / (1 - xc)) ≤ (xc - y) / (1 - xc) := by
        have := Real.log_le_sub_one_of_pos (div_pos heps₀ h1xc₀)
        have h2 : eps / (1 - xc) - 1 = (xc - y) / (1 - xc) := by
          dsimp only [y]; field_simp [h1xc₀.ne']; ring
        linarith
      have hlog_r : r ≤ |Real.log (1 - r)| := by
        have h1r : 0 < 1 - r := sub_pos.mpr hr₁
        rw [abs_of_neg (Real.log_neg h1r (by linarith))]
        linarith [Real.log_le_sub_one_of_pos h1r]
      have hle := div_le_div₀ (div_nonneg (sub_nonneg.mpr hy_xc) h1xc₀.le) hlog_le hr₀ hlog_r
      rw [div_div, mul_comm (1 - xc) r] at hle; linarith
    have hr_cmp : (xc - y) / (r * (1 - xc)) ≤ 2 * ((xc - y) / (η * gxc)) := by
      rw [show 2 * ((xc - y) / (η * gxc)) = (xc - y) / ((η * gxc) / 2) by field_simp]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hy_xc) (by positivity) (by linarith [hr_xc])
    have ht1 : (xc - y) / (η * gxc) ≤ (1 / η) * tNPlus N 1 xc α := by
      rw [show (xc - y) / (η * gxc) = (1 / η) * ((xc - y) / gxc) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

private theorem scalarRec_pow_close_norm_ge4 {N : ℕ} (hN : 4 ≤ N) {α η eps : ℝ} (hα : 0 < α)
    (hμ : α ^ N < 1) (hη₀ : 0 < η) (hη₁ : η < 1 / (3 * (N : ℝ) - 2)) (heps : 0 < eps) {k : ℕ}
    (hk : tNId N 1 eps α η ≤ (k : ℝ)) :
    1 - scalarRec N α η 1 k ^ N < (N : ℝ) * eps := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hη_N : η < 1 / (N : ℝ) := lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by positivity)
    (by linarith))
  have hη_2N1 : η < 1 / ((2 * (N : ℝ) - 1) * (1 : ℝ) ^ (2 - 2 / (N : ℝ))) := by
    rw [Real.one_rpow, mul_one]
    exact lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hηN' : η < 1 / ((N : ℝ) * (1 : ℝ) ^ (2 - 2 / (N : ℝ))) := by
    simpa [Real.one_rpow, mul_one] using hη_N
  have hinv := scalarRec_mem_Icc_of_gt (by omega) hα hμ hη₀ hηN'
  have hlt := scalarRec_lt_of_gt (by omega) hα hμ hη₀ hηN'
  have hmono : Monotone (scalarRec N α η 1) := monotone_nat_of_le_succ fun j ↦ (hinv j).2.1
  have hdk₀ : 0 < scalarRec N α η 1 k := lt_of_lt_of_le hα (hinv k).1
  have hdk₁ : scalarRec N α η 1 k ≤ 1 := by simpa using (hinv k).2.2
  have hdk_lt1 : scalarRec N α η 1 k < 1 := by simpa using (hlt k).2.2
  set c := cConst N
  set xc := c ^ ((1 : ℝ) / (N : ℝ))
  set xm := c ^ ((1 : ℝ) / (2 * (N : ℝ) - 2))
  have hc₀ : 0 < c := cConst_pos (by omega)
  have hc₁ : c < 1 := cConst_lt_one (by omega)
  have hxc₀ : 0 < xc := Real.rpow_pos_of_pos hc₀ _
  have hxm₀ : 0 < xm := Real.rpow_pos_of_pos hc₀ _
  have hxc₁ : xc < 1 := cConst_one_div_rpow_lt_one (by omega)
  have hxm₁ : xm < 1 := Real.rpow_lt_one hc₀.le hc₁ (by
    rw [div_pos_iff]; left; exact ⟨zero_lt_one, by linarith⟩)
  have hxcN : xc ^ N = c := rpow_one_div_pow_nat hc₀.le (by omega)
  have hxm_pow : xm ^ (2 * N - 2) = c := xmid_pow_eq hN
  have hxc_le_xm : xc ≤ xm := Real.rpow_le_rpow_of_exponent_ge hc₀ hc₁.le (by
    rw [one_div_le_one_div (by linarith) (by positivity)]; linarith)
  have h1xc₀ : 0 < 1 - xc := sub_pos.mpr hxc₁
  rw [tNId_def, ite_eq_left hμ] at hk
  by_cases heps_big : 1 - xc ≤ eps
  · have hdk_close := phase1_sub_xc_le_eps_norm hN hα hμ hη₀ hη_N heps_big hk
    have hsub := geom_sum_pow_sub 1 (scalarRec N α η 1 k) (by omega : 1 ≤ N)
    simp only [one_pow, one_mul] at hsub
    have hsum : ∑ j ∈ Finset.range N, scalarRec N α η 1 k ^ j < (N : ℝ) := by
      have hle : ∀ j ∈ Finset.range N, scalarRec N α η 1 k ^ j ≤ (1 : ℝ) :=
        fun j _ ↦ pow_le_one₀ hdk₀.le hdk₁
      have hlt1 : scalarRec N α η 1 k ^ 1 < (1 : ℝ) := by simpa using hdk_lt1
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_lt_sum hle ⟨1, Finset.mem_range.mpr (by omega), hlt1⟩
    rw [hsub]
    calc (1 - scalarRec N α η 1 k) * ∑ j ∈ Finset.range N, scalarRec N α η 1 k ^ j
        < (1 - scalarRec N α η 1 k) * (N : ℝ) :=
          mul_lt_mul_of_pos_left hsum (sub_pos.mpr hdk_lt1)
      _ ≤ eps * (N : ℝ) := mul_le_mul_of_nonneg_right hdk_close (by positivity)
      _ = (N : ℝ) * eps := mul_comm _ _
  · push Not at heps_big
    set r := η * (N : ℝ) * c
    have hr_le : r ≤ 6 / 35 := by
      have h35 : 35 * (N : ℝ) * ((N : ℝ) - 1) ≤ 6 * (2 * (N : ℝ) - 1) * (3 * (N : ℝ) - 2) := by
        nlinarith [show 6 * (2 * (N : ℝ) - 1) * (3 * (N : ℝ) - 2) - 35 * (N : ℝ) * ((N : ℝ) - 1) =
          ((N : ℝ) - 3) * ((N : ℝ) - 4) by ring]
      have h2N1 : 0 < 2 * (N : ℝ) - 1 := by linarith
      have h3N2 : 0 < 3 * (N : ℝ) - 2 := by linarith
      dsimp only [r, c]; rw [cConst_def, mul_div_assoc', div_le_iff₀ h2N1]
      calc η * (N : ℝ) * ((N : ℝ) - 1) = η * ((N : ℝ) * ((N : ℝ) - 1)) := by ring
        _ ≤ (1 / (3 * (N : ℝ) - 2)) * ((N : ℝ) * ((N : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hη₁.le (mul_nonneg (by positivity) (by linarith))
        _ ≤ 6 / 35 * (2 * (N : ℝ) - 1) := by
            rw [one_div_mul_eq_div, div_le_iff₀ h3N2]; linarith
    have hr₀ : 0 < r := by positivity
    have h1r : 0 < 1 - r := by linarith
    have hlog_r_le := (abs_log_one_sub_le_eleven_tenths hr₀ hr_le).2
    have hlog_c : |Real.log (1 - xc)| = -Real.log (1 - xc) :=
      abs_of_neg (Real.log_neg h1xc₀ (by linarith))
    have hp2_eq :
        (Real.log ((1 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) / eps) - |Real.log (1 - xc)|) /
          |Real.log (1 - η * (N : ℝ) * c * (1 : ℝ) ^ (2 - 2 / (N : ℝ)))| =
        Real.log ((1 - xc) / eps) / |Real.log (1 - r)| := by
      rw [Real.one_rpow, Real.one_rpow, mul_one, hlog_c, sub_neg_eq_add,
        ← Real.log_mul (div_pos one_pos heps).ne' h1xc₀.ne', div_mul_eq_mul_div, one_mul]
    rw [hp2_eq] at hk
    have hp2_pos : 0 < Real.log ((1 - xc) / eps) / |Real.log (1 - r)| := by
      have hnum := Real.log_pos ((one_lt_div heps).mpr heps_big)
      have hden := abs_pos.mpr (Real.log_neg h1r (by linarith)).ne
      exact div_pos hnum hden
    set m0 := if α ^ N < c * 1 then
      (⌈((c * 1) ^ ((1 : ℝ) / (N : ℝ)) - α) / (η * α ^ (N - 1) * (1 - c) * 1)⌉).toNat else 0
    have hm0_xc : xc ≤ scalarRec N α η 1 m0 := by
      dsimp only [m0]; split_ifs with hinfl
      · rw [mul_one] at hinfl ⊢
        simpa only [mul_one] using phase1_reach_xc_norm (by omega) hα hinfl hη₀ hη_N
      · rw [mul_one] at hinfl; by_contra hlt'; push Not at hlt'
        have := pow_lt_pow_left₀ hlt' hα.le (by omega : N ≠ 0)
        rw [hxcN] at this; exact hinfl (by simpa [scalarRec_zero] using this)
    have hm0_le_p1 : (m0 : ℝ) ≤ if α ^ N < c * 1 then
        (1 / η) * tNPlus N 1 ((c * 1) ^ ((1 : ℝ) / (N : ℝ))) α +
          (⌈((c * 1) ^ ((1 : ℝ) / (N : ℝ)) - α) / (η * α ^ (N - 1) * (1 - c) * 1)⌉ : ℝ) else 0 := by
      dsimp only [m0]; split_ifs with hinfl
      · simp only [mul_one] at hinfl ⊢
        have hα_le : α ≤ xc := by
          by_contra h; push Not at h
          have := pow_lt_pow_left₀ h hxc₀.le (by omega : N ≠ 0)
          rw [hxcN] at this; linarith
        have ht_nn : 0 ≤ (1 / η) * tNPlus N 1 xc α :=
          mul_nonneg (by positivity) (tNPlus_nonneg hα hα_le (by rw [hxcN]; exact hc₁))
        have hceil : ((⌈(xc - α) / (η * α ^ (N - 1) * (1 - c))⌉).toNat : ℝ) =
            (⌈(xc - α) / (η * α ^ (N - 1) * (1 - c))⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg (sub_nonneg.mpr hα_le)
            (by have := sub_pos.mpr hc₁; positivity)))
        change ((⌈(xc - α) / (η * α ^ (N - 1) * (1 - c))⌉).toNat : ℝ) ≤
          (1 / η) * tNPlus N 1 xc α + (⌈(xc - α) / (η * α ^ (N - 1) * (1 - c))⌉ : ℝ)
        rw [hceil]; linarith
      · simp
    have hm0_lt_k : m0 < k := by
      have : (m0 : ℝ) < (k : ℝ) := by linarith
      exact Nat.cast_lt.mp this
    set j := k - m0
    have hj_pos : 0 < j := Nat.sub_pos_of_lt hm0_lt_k
    have hkj : m0 + j = k := Nat.add_sub_of_le hm0_lt_k.le
    have hj_lb : Real.log ((1 - xc) / eps) ≤ (j : ℝ) * |Real.log (1 - r)| := by
      have hden_pos : 0 < |Real.log (1 - r)| := abs_pos.mpr (Real.log_neg h1r (by linarith)).ne
      rw [← div_le_iff₀ hden_pos, Nat.cast_sub hm0_lt_k.le]; linarith
    have hstep_contr : ∀ t : ℕ, xm ≤ scalarRec N α η 1 t →
        1 - scalarRec N α η 1 (t + 1) ^ N ≤ (1 - r) * (1 - scalarRec N α η 1 t ^ N) := by
      intro t htm
      set x := scalarRec N α η 1 t
      have hx₀ : 0 < x := lt_of_lt_of_le hα (hinv t).1
      have hx₁ : x ≤ 1 := by simpa using (hinv t).2.2
      have hx'₁ : scalarRec N α η 1 (t + 1) ≤ 1 := by simpa using (hinv (t + 1)).2.2
      have hsc := pow_one_sub_step_le (by omega : 2 ≤ N) hη₀.le hx₀ hx₁
        (by simpa [scalarRec_succ] using hx'₁)
      have hx_pow : c ≤ x ^ (2 * N - 2) := by
        rw [← hxm_pow]; exact pow_le_pow_left₀ hxm₀.le htm _
      have hr_le_x : r ≤ η * (N : ℝ) * x ^ (2 * N - 2) :=
        mul_le_mul_of_nonneg_left hx_pow (by positivity)
      have h1xN : 0 ≤ 1 - x ^ N := sub_nonneg.mpr (pow_le_one₀ hx₀.le hx₁)
      rw [scalarRec_succ]
      exact le_trans hsc (mul_le_mul_of_nonneg_right (by linarith) h1xN)
    have hpow_contr : ∀ m d : ℕ, xm ≤ scalarRec N α η 1 m →
        1 - scalarRec N α η 1 (m + d) ^ N ≤ (1 - r) ^ d * (1 - scalarRec N α η 1 m ^ N) := by
      intro m d hm
      induction d with
      | zero => simp
      | succ d ih =>
          have hmd : xm ≤ scalarRec N α η 1 (m + d) := le_trans hm (hmono (Nat.le_add_right m d))
          calc 1 - scalarRec N α η 1 (m + (d + 1)) ^ N
              = 1 - scalarRec N α η 1 ((m + d) + 1) ^ N := by rw [Nat.add_assoc]
            _ ≤ (1 - r) * (1 - scalarRec N α η 1 (m + d) ^ N) := hstep_contr (m + d) hmd
            _ ≤ (1 - r) * ((1 - r) ^ d * (1 - scalarRec N α η 1 m ^ N)) :=
                mul_le_mul_of_nonneg_left ih h1r.le
            _ = (1 - r) ^ (d + 1) * (1 - scalarRec N α η 1 m ^ N) := by ring
    have hlog_pow : ∀ d : ℕ, Real.log ((1 - r) ^ d) = -(d : ℝ) * |Real.log (1 - r)| := fun d ↦ by
      rw [Real.log_pow, abs_of_neg (Real.log_neg h1r (by linarith))]; ring
    have hgap_neg : gapH N xm + 1 / (29 * xc * xm) < 0 := gapH_add_err_lt_zero hN
    by_cases hm0_xm : xm ≤ scalarRec N α η 1 m0
    · have h1 := hpow_contr m0 j hm0_xm
      rw [hkj] at h1
      have hdm0_N : 1 - scalarRec N α η 1 m0 ^ N ≤ 1 - c := by
        rw [← hxm_pow]
        have hxmN : xm ^ N ≥ c := by
          rw [← hxcN]; exact pow_le_pow_left₀ hxc₀.le hxc_le_xm N
        linarith [pow_le_pow_left₀ hxm₀.le hm0_xm N]
      have hpow_le_eps : (1 - r) ^ j ≤ eps / (1 - xc) := by
        rw [← Real.log_le_log_iff (pow_pos h1r j) (div_pos heps h1xc₀), hlog_pow,
          show eps / (1 - xc) = ((1 - xc) / eps)⁻¹ by rw [inv_div], Real.log_inv]
        linarith
      have h1c_lt : 1 - c < (N : ℝ) * (1 - xc) := by
        rw [← hxcN]
        have hsum := geom_sum_pow_sub 1 xc (by omega : 1 ≤ N)
        simp only [one_pow, one_mul] at hsum
        have hg : ∑ i ∈ Finset.range N, xc ^ i < (N : ℝ) := by
          have hle : ∀ i ∈ Finset.range N, xc ^ i ≤ (1 : ℝ) := fun i _ ↦ pow_le_one₀ hxc₀.le hxc₁.le
          have hlt1 : xc ^ 1 < (1 : ℝ) := by simpa using hxc₁
          simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
            Finset.sum_lt_sum hle ⟨1, Finset.mem_range.mpr (by omega), hlt1⟩
        rw [hsum]
        calc (1 - xc) * ∑ i ∈ Finset.range N, xc ^ i
            < (1 - xc) * (N : ℝ) := mul_lt_mul_of_pos_left hg h1xc₀
          _ = (N : ℝ) * (1 - xc) := mul_comm _ _
      calc 1 - scalarRec N α η 1 k ^ N ≤ (1 - r) ^ j * (1 - scalarRec N α η 1 m0 ^ N) := h1
        _ ≤ (1 - r) ^ j * (1 - c) := mul_le_mul_of_nonneg_left hdm0_N (pow_pos h1r j).le
        _ < (1 - r) ^ j * ((N : ℝ) * (1 - xc)) := mul_lt_mul_of_pos_left h1c_lt (pow_pos h1r j)
        _ ≤ (eps / (1 - xc)) * ((N : ℝ) * (1 - xc)) :=
            mul_le_mul_of_nonneg_right hpow_le_eps (by positivity)
        _ = (N : ℝ) * eps := by field_simp [h1xc₀.ne']
    · push Not at hm0_xm
      by_cases hdk_xm : scalarRec N α η 1 k < xm
      · set z := scalarRec N α η 1 k
        have hz_ge : xc ≤ z := le_trans hm0_xc (hmono hm0_lt_k.le)
        have hz_lt1 : z < 1 := lt_trans hdk_xm hxm₁
        have h1zN : 0 < 1 - z ^ N := sub_pos.mpr (pow_lt_one₀ (lt_of_lt_of_le hxc₀ hz_ge).le
          hz_lt1 (by omega))
        have hmono_a := scalarRec_mono_alpha (by omega : 2 ≤ N) hxc₀ hm0_xc
          (by rw [Real.one_rpow]; exact hm0_xm.le.trans hxm₁.le) zero_lt_one hη₀ hη_2N1 j
        rw [← scalarRec_shift, hkj] at hmono_a
        have hf_ge := fHyb_step_ge hN hη₀ hη_2N1 j
        have hrec_j := scalarRec_lt_of_gt (by omega) hxc₀ (by rw [hxcN]; exact hc₁) hη₀ hηN' j
        have hf_mono : fHyb N (scalarRec N xc η 1 j) ≤ fHyb N z :=
          fHyb_monotoneOn hN
            ⟨lt_of_lt_of_le hxc₀ hrec_j.1, by simpa [Real.one_rpow] using hrec_j.2.2⟩
            ⟨lt_of_lt_of_le hxc₀ hz_ge, hz_lt1⟩ hmono_a
        have hj_eta : (j : ℝ) * η ≤ fHyb N z - fHyb N xc := by linarith
        have hgap_z : gapH N z ≤ gapH N xm :=
          gapH_mono hN ⟨hz_ge, hdk_xm.le⟩ ⟨hxc_le_xm, le_rfl⟩ hdk_xm.le
        have hlog_lt : Real.log ((1 - z ^ N) / ((N : ℝ) * eps)) < 0 := by
          have hid : Real.log ((1 - z ^ N) / ((N : ℝ) * eps)) =
              Real.log ((1 - xc) / eps) - Real.log ((N : ℝ) * (1 - xc) / (1 - z ^ N)) := by
            rw [Real.log_div h1zN.ne' (by positivity),
              Real.log_div h1xc₀.ne' heps.ne',
              Real.log_div (mul_pos (by positivity) h1xc₀).ne' h1zN.ne',
              Real.log_mul (by positivity : (N : ℝ) ≠ 0) h1xc₀.ne',
              Real.log_mul (by positivity : (N : ℝ) ≠ 0) heps.ne']
            ring
          have h1 : Real.log ((1 - xc) / eps) ≤
              (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N z - fHyb N xc) := by
            calc Real.log ((1 - xc) / eps) ≤ (j : ℝ) * |Real.log (1 - r)| := hj_lb
              _ ≤ (j : ℝ) * ((11 / 10 : ℝ) * r) :=
                  mul_le_mul_of_nonneg_left hlog_r_le (Nat.cast_nonneg j)
              _ = (11 / 10 : ℝ) * c * (N : ℝ) * ((j : ℝ) * η) := by dsimp only [r]; ring
              _ ≤ (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N z - fHyb N xc) :=
                  mul_le_mul_of_nonneg_left hj_eta (by positivity)
          have hgap_xm_neg :
              (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N xm - fHyb N xc) -
                Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N)) < 0 := by
            have herr_pos : 0 < 1 / (29 * xc * xm) := by positivity
            rw [gapH_def] at hgap_neg; dsimp only at hgap_neg
            have hneg' : (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N xm - fHyb N xc) -
                Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N)) + 1 / (29 * xc * xm) < 0 := hgap_neg
            linarith only [hneg', herr_pos]
          rw [gapH_def] at hgap_z; dsimp only at hgap_z
          have hgap_z_le :
              (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N z - fHyb N xc) -
                Real.log ((N : ℝ) * (1 - xc) / (1 - z ^ N)) ≤
              (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N xm - fHyb N xc) -
                Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N)) := hgap_z
          linarith only [hid, h1, hgap_z_le, hgap_xm_neg]
        have hdiv_lt : (1 - z ^ N) / ((N : ℝ) * eps) < 1 := by
          simpa [Real.exp_zero] using
            (Real.log_lt_iff_lt_exp (div_pos h1zN (mul_pos (by positivity) heps))).mp hlog_lt
        exact (div_lt_one (mul_pos (by positivity) heps)).mp hdiv_lt
      · push Not at hdk_xm
        have hex_cross : ∃ t < j, xm ≤ scalarRec N α η 1 (m0 + t + 1) :=
          ⟨j - 1, Nat.sub_lt hj_pos zero_lt_one, by
            rw [show m0 + (j - 1) + 1 = m0 + j by omega, hkj]; exact hdk_xm⟩
        classical
        set t := Nat.find hex_cross
        have ht_spec := Nat.find_spec hex_cross
        have ht_lt_j : t < j := ht_spec.1
        have htp1_ge : xm ≤ scalarRec N α η 1 (m0 + t + 1) := ht_spec.2
        have ht_lt_xm : scalarRec N α η 1 (m0 + t) < xm := by
          by_contra hge; push Not at hge
          rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
          · rw [ht0, Nat.add_zero] at hge; exact absurd hge (not_le.mpr hm0_xm)
          · refine Nat.find_min hex_cross (Nat.sub_lt ht_pos zero_lt_one)
              ⟨lt_trans (Nat.sub_lt ht_pos zero_lt_one) ht_lt_j, ?_⟩
            change xm ≤ scalarRec N α η 1 (m0 + (t - 1) + 1)
            rwa [Nat.add_assoc, Nat.sub_add_cancel ht_pos]
        set z := scalarRec N α η 1 (m0 + t)
        have hz_ge : xc ≤ z := le_trans hm0_xc (hmono (Nat.le_add_right m0 t))
        have hz_lt1 : z < 1 := lt_trans ht_lt_xm hxm₁
        have h1zN : 0 < 1 - z ^ N := sub_pos.mpr (pow_lt_one₀ (lt_of_lt_of_le hxc₀ hz_ge).le
          hz_lt1 (by omega))
        have hstep_ub : scalarRec N α η 1 (m0 + t + 1) - z ≤ η * xc ^ (N - 1) * (1 - c) := by
          rw [scalarRec_succ]
          have hgm := gFun_antitoneOn (N := N) (μ := 1) (by omega) zero_lt_one
          rw [mul_one] at hgm
          have hle := hgm (le_rfl : xc ≤ xc) hz_ge hz_ge
          dsimp only [z] at hle ⊢
          rw [← hxcN]; nlinarith
        have hz_lo : xm - η * xc ^ (N - 1) * (1 - c) ≤ z := by linarith
        obtain ⟨_, hrlo₀, hrlo_le, hcross_log⟩ := crossing_log_ratio_le hN hη₀ hη₁ hz_lo
          ht_lt_xm.le
        set rlo := η * (N : ℝ) * z ^ (2 * N - 2)
        have h1rlo : 0 < 1 - rlo := by linarith
        have hstep1 : 1 - scalarRec N α η 1 (m0 + t + 1) ^ N ≤ (1 - rlo) * (1 - z ^ N) := by
          have hz1_le : scalarRec N α η 1 (m0 + t + 1) ≤ 1 := by
            simpa using (hinv (m0 + t + 1)).2.2
          rw [scalarRec_succ]
          exact pow_one_sub_step_le (by omega : 2 ≤ N) hη₀.le (lt_of_lt_of_le hxc₀ hz_ge)
            hz_lt1.le (by simpa [scalarRec_succ] using hz1_le)
        set drem := j - t - 1
        have hrem_eq : m0 + t + 1 + drem = k := by omega
        have htail := hpow_contr (m0 + t + 1) drem htp1_ge
        rw [hrem_eq] at htail
        have hprod_le : 1 - scalarRec N α η 1 k ^ N ≤
            (1 - r) ^ drem * (1 - rlo) * (1 - z ^ N) := by
          calc 1 - scalarRec N α η 1 k ^ N
              ≤ (1 - r) ^ drem * (1 - scalarRec N α η 1 (m0 + t + 1) ^ N) := htail
            _ ≤ (1 - r) ^ drem * ((1 - rlo) * (1 - z ^ N)) :=
                mul_le_mul_of_nonneg_left hstep1 (pow_nonneg h1r.le _)
            _ = (1 - r) ^ drem * (1 - rlo) * (1 - z ^ N) := by ring
        have hmono_a := scalarRec_mono_alpha (by omega : 2 ≤ N) hxc₀ hm0_xc
          (by rw [Real.one_rpow]; exact hm0_xm.le.trans hxm₁.le) zero_lt_one hη₀ hη_2N1 t
        rw [← scalarRec_shift] at hmono_a
        have hf_ge := fHyb_step_ge hN hη₀ hη_2N1 t
        have hrec_t := scalarRec_lt_of_gt (by omega) hxc₀ (by rw [hxcN]; exact hc₁) hη₀ hηN' t
        have hf_mono : fHyb N (scalarRec N xc η 1 t) ≤ fHyb N z :=
          fHyb_monotoneOn hN
            ⟨lt_of_lt_of_le hxc₀ hrec_t.1, by simpa [Real.one_rpow] using hrec_t.2.2⟩
            ⟨lt_of_lt_of_le hxc₀ hz_ge, hz_lt1⟩ hmono_a
        have ht_eta : (t : ℝ) * η ≤ fHyb N z - fHyb N xc := by linarith
        have hgap_z : gapH N z ≤ gapH N xm :=
          gapH_mono hN ⟨hz_ge, ht_lt_xm.le⟩ ⟨hxc_le_xm, le_rfl⟩ ht_lt_xm.le
        have hjd_eq : (drem : ℝ) = (j : ℝ) - (t : ℝ) - 1 := by
          dsimp only [drem]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have hlog_prod :
            Real.log (((1 - r) ^ drem * (1 - rlo) * (1 - z ^ N)) / ((N : ℝ) * eps)) < 0 := by
          have hid :
              Real.log (((1 - r) ^ drem * (1 - rlo) * (1 - z ^ N)) / ((N : ℝ) * eps)) =
              Real.log ((1 - r) ^ drem) + Real.log ((1 - rlo) / (1 - r)) + Real.log (1 - r) -
                Real.log ((N : ℝ) * (1 - xc) / (1 - z ^ N)) + Real.log ((1 - xc) / eps) := by
            rw [Real.log_div (by positivity) (by positivity),
              Real.log_mul (by positivity) h1zN.ne',
              Real.log_mul (pow_pos h1r drem).ne' h1rlo.ne',
              Real.log_div h1rlo.ne' h1r.ne',
              Real.log_div (mul_pos (by positivity) h1xc₀).ne' h1zN.ne',
              Real.log_div h1xc₀.ne' heps.ne',
              Real.log_mul (by positivity : (N : ℝ) ≠ 0) h1xc₀.ne',
              Real.log_mul (by positivity : (N : ℝ) ≠ 0) heps.ne']
            ring
          have hlog_drem : Real.log ((1 - r) ^ drem) + Real.log (1 - r) =
              -(j : ℝ) * |Real.log (1 - r)| + (t : ℝ) * |Real.log (1 - r)| := by
            rw [hlog_pow, hjd_eq, abs_of_neg (Real.log_neg h1r (by linarith))]; ring
          have ht_bound : (t : ℝ) * |Real.log (1 - r)| ≤
              (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N z - fHyb N xc) := by
            calc (t : ℝ) * |Real.log (1 - r)| ≤ (t : ℝ) * ((11 / 10 : ℝ) * r) :=
                  mul_le_mul_of_nonneg_left hlog_r_le (Nat.cast_nonneg t)
              _ = (11 / 10 : ℝ) * c * (N : ℝ) * ((t : ℝ) * η) := by dsimp only [r]; ring
              _ ≤ (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N z - fHyb N xc) :=
                  mul_le_mul_of_nonneg_left ht_eta (by positivity)
          rw [gapH_def] at hgap_z hgap_neg; dsimp only at hgap_z hgap_neg hcross_log
          have hgap_z_le :
              (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N z - fHyb N xc) -
                Real.log ((N : ℝ) * (1 - xc) / (1 - z ^ N)) ≤
              (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N xm - fHyb N xc) -
                Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N)) := hgap_z
          have hgap_xm_neg :
              (11 / 10 : ℝ) * c * (N : ℝ) * (fHyb N xm - fHyb N xc) -
                Real.log ((N : ℝ) * (1 - xc) / (1 - xm ^ N)) + 1 / (29 * xc * xm) < 0 :=
            hgap_neg
          have hcross_le : Real.log ((1 - rlo) / (1 - r)) ≤ 1 / (29 * xc * xm) := hcross_log
          linarith only [hid, hlog_drem, hj_lb, ht_bound, hgap_z_le, hcross_le, hgap_xm_neg]
        have hpos_num : 0 < (1 - r) ^ drem * (1 - rlo) * (1 - z ^ N) :=
          mul_pos (mul_pos (pow_pos h1r drem) h1rlo) h1zN
        have hpos_den : 0 < (N : ℝ) * eps := mul_pos (by positivity) heps
        have hdiv_lt : ((1 - r) ^ drem * (1 - rlo) * (1 - z ^ N)) / ((N : ℝ) * eps) < 1 := by
          simpa [Real.exp_zero] using
            (Real.log_lt_iff_lt_exp (div_pos hpos_num hpos_den)).mp hlog_prod
        have hmul_lt := (div_lt_one hpos_den).mp hdiv_lt
        linarith only [hprod_le, hmul_lt]

/-! ### 3. Unconditional General-`N` Power Convergence Theorem -/

/-- **Strict general-`N` power convergence under `tNId` when `α^N < μ`**:
for `N ≥ 2`, `0 < α`, `α^N < μ`, `0 < eps`, and `k ≥ tNId N μ eps α η`,
`|(scalarRec N α η μ k)^N - μ| < eps * N * μ^{1 - 1/N}`. -/
theorem scalarRec_pow_close_lt_of_ge_tNId {N : ℕ} {α η μ eps : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (heps : 0 < eps) (hμ_pos : 0 < μ) (h_lt : α ^ N < μ) (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    {k : ℕ} (hk : tNId N μ eps α η ≤ (k : ℝ)) :
    |scalarRec N α η μ k ^ N - μ| < eps * (N : ℝ) * μ ^ (1 - 1 / (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3N_ge : 2 * (N : ℝ) ≤ 3 * (N : ℝ) - 2 := by linarith
  have h3N_pos : 0 < 3 * (N : ℝ) - 2 := by linarith
  set M := μ ^ ((1 : ℝ) / (N : ℝ))
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ_pos _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ_pos.le hN1
  have hαM : α ≤ M := by
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hM₀.le (by omega : N ≠ 0)
    rw [hMN] at this; linarith
  have hη_norm₀ : 0 < η * M ^ (2 * N - 2) := by positivity
  have hη_norm₁ : η * M ^ (2 * N - 2) < 1 / (3 * (N : ℝ) - 2) := by
    rw [abs_of_pos hμ_pos, max_eq_right hαM] at hη₁
    have hlt := (lt_div_iff₀ (by positivity)).mp hη₁
    rw [lt_div_iff₀ h3N_pos]; linarith
  have hα_norm₀ : 0 < α / M := div_pos hα hM₀
  have hα_norm_lt : (α / M) ^ N < 1 := by rw [div_pow, hMN, div_lt_one hμ_pos]; exact h_lt
  have heps_norm : 0 < eps / M := div_pos heps hM₀
  have hk_norm : tNId N 1 (eps / M) (α / M) (η * M ^ (2 * N - 2)) ≤ (k : ℝ) := by
    rwa [← tNId_scale hN hα hμ_pos]
  have hnorm_pow_diff : 1 - scalarRec N (α / M) (η * M ^ (2 * N - 2)) 1 k ^ N <
      (N : ℝ) * (eps / M) := by
    by_cases h3 : N ≤ 3
    · have hchou0 : chouStepCond N (α / M) (η * M ^ (2 * N - 2)) 1 := by
        refine ⟨hη_norm₀, ?_⟩
        rw [ite_eq_left (zero_le_one' ℝ), abs_one, Real.one_rpow,
          max_eq_right (div_le_one hM₀ |>.mpr hαM), one_pow, mul_one]
        exact lt_of_lt_of_le hη_norm₁ (one_div_le_one_div_of_le (by positivity) h3N_ge)
      have hclose := scalarRec_close_of_ge_tNId_of_le_three hN h3 hα_norm₀ heps_norm
        hchou0 hk_norm
      have hη_N0 : η * M ^ (2 * N - 2) < 1 / ((N : ℝ) * (1 : ℝ) ^ (2 - 2 / (N : ℝ))) := by
        rw [Real.one_rpow, mul_one]
        exact lt_of_lt_of_le hη_norm₁ (one_div_le_one_div_of_le (by positivity) (by linarith))
      have hlt0 := scalarRec_lt_of_gt hN hα_norm₀ hα_norm_lt hη_norm₀ hη_N0 k
      set d0 := scalarRec N (α / M) (η * M ^ (2 * N - 2)) 1 k
      have hd0_pos : 0 < d0 := lt_of_lt_of_le hα_norm₀ hlt0.1
      have hd0_lt1 : d0 < 1 := by simpa using hlt0.2.2
      have hd0_close : 1 - d0 ≤ eps / M := by
        rw [max_eq_left zero_le_one, Real.one_rpow] at hclose
        rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hd0_lt1)] at hclose
      have hsub := geom_sum_pow_sub 1 d0 (by omega : 1 ≤ N)
      simp only [one_pow, one_mul] at hsub
      have hsum : ∑ i ∈ Finset.range N, d0 ^ i < (N : ℝ) := by
        have hle : ∀ i ∈ Finset.range N, d0 ^ i ≤ (1 : ℝ) :=
          fun i _ ↦ pow_le_one₀ hd0_pos.le hd0_lt1.le
        have hlt1 : d0 ^ 1 < (1 : ℝ) := by simpa using hd0_lt1
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
          Finset.sum_lt_sum hle ⟨1, Finset.mem_range.mpr (by omega), hlt1⟩
      rw [hsub]
      calc (1 - d0) * ∑ i ∈ Finset.range N, d0 ^ i
          < (1 - d0) * (N : ℝ) := mul_lt_mul_of_pos_left hsum (sub_pos.mpr hd0_lt1)
        _ ≤ (eps / M) * (N : ℝ) := mul_le_mul_of_nonneg_right hd0_close (by positivity)
        _ = (N : ℝ) * (eps / M) := mul_comm _ _
    · exact scalarRec_pow_close_norm_ge4 (by omega) hα_norm₀ hα_norm_lt hη_norm₀ hη_norm₁
        heps_norm hk_norm
  have hscale := scalarRec_scale hN1 α η μ hμ_pos k
  have hη_N0 : η * M ^ (2 * N - 2) < 1 / ((N : ℝ) * (1 : ℝ) ^ (2 - 2 / (N : ℝ))) := by
    rw [Real.one_rpow, mul_one]
    exact lt_of_lt_of_le hη_norm₁ (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hinv0 := scalarRec_mem_Icc_of_gt hN hα_norm₀ hα_norm_lt hη_norm₀ hη_N0 k
  have hdk_nn : 0 ≤ scalarRec N α η μ k := by
    rw [hscale]
    exact mul_nonneg hM₀.le (le_trans hα_norm₀.le hinv0.1)
  have hdk_le : scalarRec N α η μ k ≤ M := by
    rw [hscale]
    calc M * scalarRec N (α / M) (η * M ^ (2 * N - 2)) 1 k ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (by simpa using hinv0.2.2) hM₀.le
      _ = M := mul_one M
  have hdkN_le : scalarRec N α η μ k ^ N ≤ μ := by
    calc scalarRec N α η μ k ^ N ≤ M ^ N := pow_le_pow_left₀ hdk_nn hdk_le N
      _ = μ := hMN
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdkN_le)]
  have hpow_eq : μ - scalarRec N α η μ k ^ N =
      μ * (1 - scalarRec N (α / M) (η * M ^ (2 * N - 2)) 1 k ^ N) := by
    rw [hscale, mul_pow, hMN]; ring
  have hrhs_eq : (N : ℝ) * (eps / M) * μ = eps * (N : ℝ) * μ ^ (1 - 1 / (N : ℝ)) := by
    have hsub_pow : μ ^ (1 - 1 / (N : ℝ)) = M ^ (N - 1) :=
      (rpow_one_div_pow_sub_one hμ_pos.le hN1).symm
    have hp : M ^ (N - 1) * M = M ^ N := by rw [← pow_succ]; congr 1; omega
    rw [hsub_pow, ← hMN, ← hp]; field_simp [hM₀.ne']
  rw [hpow_eq, mul_comm μ _]
  calc (1 - scalarRec N (α / M) (η * M ^ (2 * N - 2)) 1 k ^ N) * μ
      < ((N : ℝ) * (eps / M)) * μ := mul_lt_mul_of_pos_right hnorm_pow_diff hμ_pos
    _ = eps * (N : ℝ) * μ ^ (1 - 1 / (N : ℝ)) := hrhs_eq

/-- **Unconditional general-`N` power convergence under `tNId`**: for every `N ≥ 2` and every
`eps > 0`, under `0 < α`, `α^N ≤ μ` (for `μ > 0`) or `μ ≤ 0`, and the global step-size bound
`η < 1 / ((3 N - 2) M^{2N - 2})`, reaching `k ≥ tNId N μ eps α η` ensures
`|(scalarRec N α η μ k)^N - μ| ≤ eps * N * μ^{1 - 1/N}` when `μ > 0`, and
`|(scalarRec N α η μ k)^N - 0| ≤ eps^N` when `μ ≤ 0`. -/
theorem scalarRec_pow_close_of_ge_tNId {N : ℕ} {α η μ eps : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (heps : 0 < eps)
    (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    (hinit : 0 < μ → α ^ N ≤ μ) {k : ℕ} (hk : tNId N μ eps α η ≤ (k : ℝ)) :
    |scalarRec N α η μ k ^ N - max μ 0| ≤
      if 0 < μ then eps * (N : ℝ) * μ ^ (1 - 1 / (N : ℝ)) else eps ^ N := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3N_ge : 2 * (N : ℝ) ≤ 3 * (N : ℝ) - 2 := by linarith
  have hchou : chouStepCond N α η μ := by
    refine ⟨hη₀, ?_⟩
    split_ifs
    · exact lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by
        have : 0 < max α (|μ| ^ ((1 : ℝ) / (N : ℝ))) := lt_of_lt_of_le hα (le_max_left _ _)
        positivity) (mul_le_mul_of_nonneg_right h3N_ge (by positivity)))
    · exact hη₁
  by_cases hμ_pos : 0 < μ
  · rw [ite_eq_left hμ_pos, max_eq_left hμ_pos.le]
    rcases eq_or_lt_of_le (hinit hμ_pos) with h_eq | h_lt
    · have hrec : ∀ j : ℕ, scalarRec N α η μ j = α := fun j ↦ by
        induction j with
        | zero => rfl
        | succ j ih => rw [scalarRec_succ, ih, h_eq, sub_self, mul_zero, sub_zero]
      rw [hrec k, h_eq, sub_self, abs_zero]
      have := Real.rpow_nonneg hμ_pos.le (1 - 1 / (N : ℝ))
      positivity
    · exact (scalarRec_pow_close_lt_of_ge_tNId hN hα heps hμ_pos h_lt hη₀ hη₁ hk).le
  · rw [ite_eq_right hμ_pos]
    have hμ_le0 : μ ≤ 0 := not_lt.mp hμ_pos
    rw [max_eq_right hμ_le0]
    have heq : tNIdExact N μ eps α η = tNId N μ eps α η := by
      rw [tNIdExact_def, ite_eq_right (not_lt.mpr (le_trans hμ_le0 (pow_nonneg hα.le N)))]
    have hclose := scalarRec_close_of_ge_tNIdExact hN hα heps hchou (heq ▸ hk)
    rw [max_eq_right hμ_le0, Real.zero_rpow (by positivity), sub_zero] at hclose
    have hpos_all : 0 < scalarRec N α η μ k := by
      obtain ⟨_, hreg⟩ := chouStepCond_imp_regimeStepCond hN hα hchou
      rcases eq_or_lt_of_le hμ_le0 with rfl | hneg
      · exact (scalarRec_mem_Ioc_of_zero hN hα hη₀
          (by simpa [ite_eq_right (lt_irrefl (0 : ℝ))] using hreg) k).1
      · exact (scalarRec_mem_Ioc_of_neg hN hα hneg hη₀
          (by simpa [ite_eq_right hμ_pos, ite_eq_right hneg.ne] using hreg) k).1
    rw [abs_of_pos hpos_all] at hclose
    rw [sub_zero, abs_of_nonneg (pow_nonneg hpos_all.le N)]
    exact pow_le_pow_left₀ hpos_all.le hclose N

end Papers.arxiv_2605_28613

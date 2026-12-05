module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2606_02541.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_02541.AnalyticPrimes
import Papers.arxiv_2606_02541.DenseAPFree
import Papers.arxiv_2606_02541.MasterPower

/-!
# Polylogarithmic-Color and Canonical van der Waerden Lower Bounds

This module formalizes the multicolor van der Waerden lower bounds for polylogarithmically many
colors and the resulting canonical van der Waerden lower bounds of Jacob Fox and Zach Hunter,
*Three-color van der Waerden numbers grow super-exponentially* (`arXiv:2606.02541`), proved under
standard Lean axioms:

1. **Power-of-logarithm van der Waerden bounds** (`vanDerWaerden_ge_of_log_pow`,
   `vanDerWaerden_ge_rpow_of_log_rpow`): for `α > 0` and `ε > 0`, if `r ≥ (log k) ^ (2 + α)` for
   large `k`, then `w(k; r) ≥ r ^ ((1 - 2 / (2 + α) - ε) * k * log k)`; in particular, for
   `ε ∈ (0, 1)` and `r ≥ (log k) ^ (3 / ε)`, `w(k; r) ≥ r ^ ((1 - ε) * k * log k)`.
2. **Canonical van der Waerden lower bounds and Erdős–Graham resolution**
   (`canonicalVanDerWaerden_ge_rpow_eventually`, `canonicalVanDerWaerden_ge_rpow_o_one`,
   `tendsto_canonicalVanDerWaerden_rpow_inv_div_atTop`): `H(k) ≥ k ^ ((1 - o(1)) * k * log k)`,
   whence `H(k) ^ (1 / k) / k → ∞` as `k → ∞`.

## Main declarations

- `Papers.arxiv_2606_02541.vanDerWaerden_ge_of_log_pow`
- `Papers.arxiv_2606_02541.vanDerWaerden_ge_rpow_of_log_rpow`
- `Papers.arxiv_2606_02541.canonicalVanDerWaerden_ge_rpow_eventually`
- `Papers.arxiv_2606_02541.canonicalVanDerWaerden_ge_rpow_o_one`
- `Papers.arxiv_2606_02541.tendsto_canonicalVanDerWaerden_rpow_inv_div_atTop`

## Source correspondence

- `main_5_.tex`:
  - `\label{lastcor}` (L619–628): `Papers.arxiv_2606_02541.vanDerWaerden_ge_of_log_pow`.
  - `\label{powervdw}` (L243–245): `Papers.arxiv_2606_02541.vanDerWaerden_ge_rpow_of_log_rpow`.
  - `\label{canonicallower}` and Erdős–Graham limit (L253, L257–259):
    `Papers.arxiv_2606_02541.canonicalVanDerWaerden_ge_rpow_eventually`,
    `Papers.arxiv_2606_02541.canonicalVanDerWaerden_ge_rpow_o_one`, and
    `Papers.arxiv_2606_02541.tendsto_canonicalVanDerWaerden_rpow_inv_div_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

open Filter Finset
open scoped Topology

/-! ### 1. Elementary Real and Density Estimates -/

section Helpers

private lemma log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) : Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η :=
    by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)]
  rw [Real.log_rpow hx] at h1; exact (le_div_iff₀ hη).mpr (by linarith)

private lemma one_sub_ge_exp_neg_sub_two_sq {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  have h1x_pos : 0 < 1 - x := by linarith
  have hsub_eq : (1 - x)⁻¹ - 1 = x + x ^ 2 * (1 - x)⁻¹ := by field_simp [h1x_pos.ne']; ring
  have hinv_le : (1 - x)⁻¹ ≤ 2 := (inv_le_comm₀ h1x_pos (by norm_num)).mpr (by linarith)
  have hle : Real.log ((1 - x)⁻¹) ≤ x + 2 * x ^ 2 :=
    (Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)).trans (by
      rw [hsub_eq]; calc x + x ^ 2 * (1 - x)⁻¹ ≤ x + x ^ 2 * 2 := by gcongr
        _ = x + 2 * x ^ 2 := by ring)
  rw [Real.log_inv] at hle
  have hexp := Real.exp_le_exp.mpr (by linarith : -x - 2 * x ^ 2 ≤ Real.log (1 - x))
  rwa [Real.exp_log h1x_pos] at hexp

private lemma maxAPFreeCard_self_le_sub_one {k : ℕ} (hk : 1 ≤ k) : maxAPFreeCard k k ≤ k - 1 := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · obtain ⟨S, hS_sub, hS_free, hS_card⟩ := exists_subset_Icc_card_eq_maxAPFreeCard (N := k) hk
    have hlt : S.card < k := by
      by_contra hge; push Not at hge
      have hEq : S = Finset.Icc 1 k :=
        Finset.eq_of_subset_of_card_le hS_sub (by simpa [Nat.card_Icc] using hge)
      obtain ⟨j, hj⟩ := hS_free 1 1 one_ne_zero
      apply hj; rw [hEq, Finset.mem_coe, Finset.mem_Icc, smul_eq_mul, mul_one]; have := j.2; omega
    omega

private lemma one_sub_apFreeDensity_pos_of_le {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    0 < 1 - apFreeDensity k M := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle : apFreeDensity k M ≤ ((k - 1 : ℕ) : ℝ) / (k : ℝ) :=
    (apFreeDensity_le_div hk hkM).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast maxAPFreeCard_self_le_sub_one hk) hk_pos.le)
  have hlt1 : ((k - 1 : ℕ) : ℝ) / (k : ℝ) < 1 := by
    rw [div_lt_one hk_pos, Nat.cast_sub hk, Nat.cast_one]; linarith
  linarith

end Helpers

/-! ### 2. Power-of-Logarithm van der Waerden Bounds -/

section PowerBounds

private lemma lastcor_m_s_bounds {k r : ℕ} {cα : ℝ}
    (hk_pos : (0 : ℝ) < (k : ℝ)) (h_kr_eta : 4 / ((1 - cα) / 2) ≤ (k : ℝ))
    (hcα_lt1 : cα < 1) (hlogk_cm : 280 / ((1 - cα) / 2) ≤ Real.log (k : ℝ))
    (hlogk_ge1 : 1 ≤ Real.log (k : ℝ)) (hlogr_ge1 : 1 ≤ Real.log (r : ℝ))
    (hr_ge100 : (100 : ℝ) ≤ (r : ℝ)) (hrc_log : (Real.log (k : ℝ)) ^ 2 ≤ (r : ℝ) ^ cα) :
    let m := Nat.ceil (6 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ))
    5 ≤ (r : ℝ) / (4 * (m : ℝ)) ∧ 1 ≤ m ∧ 1 ≤ r / (4 * m) ∧
      (m : ℝ) < 7 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ) := by
  let η : ℝ := (1 - cα) / 2; have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h12 : 1 ≤ Real.log (r : ℝ) * Real.log (k : ℝ) := by nlinarith
  have hr2k : 1 ≤ (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
  have hA1 : 1 ≤ (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ) := by nlinarith
  have h6_ge1 : 1 ≤ 6 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ) := by
    linarith
  let m := Nat.ceil (6 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ))
  have hm_ge1 : 1 ≤ m := Nat.one_le_cast.mp (h6_ge1.trans (Nat.le_ceil _))
  have hm_lt : (m : ℝ) <
      7 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ) :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 6 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) *
      Real.log (r : ℝ) * Real.log (k : ℝ))).trans_le (by linarith)
  have hs_ge5 : 5 ≤ (r : ℝ) / (4 * (m : ℝ)) := by
    have h2k_le : (2 : ℝ) / (k : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ hk_pos]; have hmul := mul_le_mul_of_nonneg_right h_kr_eta hη_pos.le
      dsimp only [η] at hmul ⊢; rw [div_mul_cancel₀ _ hη_pos.ne'] at hmul; linarith
    have hlogr_le : Real.log (r : ℝ) ≤ (2 / η) * (r : ℝ) ^ (η / 2) := by
      have h := log_le_rpow_div hr_pos (by positivity : 0 < η / 2)
      rwa [div_eq_inv_mul, show (η / 2)⁻¹ = 2 / η by field_simp [hη_pos.ne']] at h
    have hprod_le : 20 * (m : ℝ) ≤ (r : ℝ) := by
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogr_le (by positivity : 0 ≤ 140 * (r : ℝ) ^ ((2 : ℝ) / k)))
        (by linarith : 0 ≤ Real.log (k : ℝ))
      have h2 : 140 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ) ≤
          (280 / η) * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ) + η / 2) * Real.log (k : ℝ) := by
        rw [Real.rpow_add hr_pos]; linarith [show 140 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) *
          ((2 / η) * (r : ℝ) ^ (η / 2)) * Real.log (k : ℝ) =
          280 / η * ((r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * (r : ℝ) ^ (η / 2)) * Real.log (k : ℝ) by ring]
      have h3 : (280 / η) * Real.log (k : ℝ) ≤ (r : ℝ) ^ cα :=
        (mul_le_mul_of_nonneg_right hlogk_cm (by linarith)).trans (by simpa [sq] using hrc_log)
      have h4 : (r : ℝ) ^ cα * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ) + η / 2) ≤ (r : ℝ) := by
        rw [← Real.rpow_add hr_pos]; nth_rw 2 [← Real.rpow_one (r : ℝ)]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        dsimp only [η] at h2k_le ⊢; linarith
      have h5 : (280 / η) * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ) + η / 2) * Real.log (k : ℝ) ≤ (r : ℝ) :=
        (calc (280 / η) * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ) + η / 2) * Real.log (k : ℝ)
            = ((280 / η) * Real.log (k : ℝ)) * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ) + η / 2) := by ring
          _ ≤ (r : ℝ) ^ cα * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ) + η / 2) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr_pos.le _)).trans h4
      linarith
    rw [le_div_iff₀ (by positivity)]; linarith
  have hs_ge1 : 1 ≤ r / (4 * m) := by
    have h20m : 20 * m ≤ r := by
      exact_mod_cast (by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * m)).mp hs_ge5] :
        20 * (m : ℝ) ≤ (r : ℝ))
    have : 5 ≤ r / (4 * m) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega); omega
  exact ⟨hs_ge5, hm_ge1, hs_ge1, hm_lt⟩

private lemma lastcor_N_le_prime_pow {k r p N : ℕ} {cα ε' : ℝ}
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hN1 : 1 ≤ N) (hp : p.Prime)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 10) (hε'_small : ε' ≤ (1 - cα) / 10)
    (hcα0 : 0 ≤ cα) (hcα1 : cα < 1)
    (hp_lo : (1 - ε' / 10) * (k : ℝ) ≤ (p : ℝ)) (hlogk_2 : 2 ≤ Real.log (k : ℝ))
    (hlogr_eps : 10 ≤ ε' * Real.log (r : ℝ)) (hk_200 : 200 / (ε' * (1 - cα)) ≤ (k : ℝ))
    (hN_le : (N : ℝ) ≤ (r : ℝ) ^ ((1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ)))
    (hr_ge100 : (100 : ℝ) ≤ (r : ℝ)) :
    N ≤ p ^ Nat.floor ((1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ)) := by
  let t : ℕ := Nat.floor ((1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
  have hlogp_ge : Real.log (k : ℝ) - ε' / 5 ≤ Real.log (p : ℝ) := by
    have h1c_pos : 0 < 1 - ε' / 10 := by linarith
    have h1 := Real.log_le_log (mul_pos h1c_pos hk_pos) hp_lo
    rw [Real.log_mul h1c_pos.ne' hk_pos.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1c_pos)
    have h3 : (1 - ε' / 10)⁻¹ ≤ 1 + ε' / 5 := (inv_le_iff_one_le_mul₀' h1c_pos).mpr (by nlinarith)
    rw [Real.log_inv] at h2; linarith
  have ht_lo : (1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ) - 1 < (t : ℝ) :=
    sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
  have hlogN : Real.log (N : ℝ) ≤
      (1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) :=
    (Real.log_le_log (by exact_mod_cast hN1) hN_le).trans_eq (Real.log_rpow hr_pos _)
  have h_term2 : Real.log (k : ℝ) ≤ (ε' / 4) * (k : ℝ) * Real.log (r : ℝ) := by
    have hk_logk : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      linarith [log_le_rpow_div hk_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have := Real.exp_le_exp.mpr hlogk_2; rw [Real.exp_log hk_pos] at this
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
    have hk_half : 1 ≤ (k : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    have hmul : 2 * (k : ℝ) ^ (1 / 2 : ℝ) ≤
        ((ε' * Real.log (r : ℝ) / 4) * (k : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hk_pos.le _)
    rw [mul_assoc, ← Real.rpow_add hk_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one] at hmul
    linarith
  have h_c_pos : 0 ≤ 1 - cα - ε' / 2 := by linarith
  have hklog_nn : 0 ≤ (k : ℝ) * Real.log (r : ℝ) := by positivity
  have h_term1 : (ε' / 5) * (1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ) ≤
      (ε' / 4) * (k : ℝ) * Real.log (r : ℝ) := by nlinarith
  have h_tlogp : (1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) ≤
      (t : ℝ) * Real.log (p : ℝ) := by
    have h200 : 200 ≤ (1 - cα) * (k : ℝ) * ε' :=
      by linarith [(div_le_iff₀ (by positivity : 0 < ε' * (1 - cα))).mp hk_200]
    have h2000 : 2000 ≤ (1 - cα) * (k : ℝ) := by nlinarith
    have h_c2 : 1 ≤ (1 - cα - ε' / 2) * (k : ℝ) := by nlinarith
    have hlogr_ge1 : 1 ≤ Real.log (r : ℝ) := by nlinarith
    have h1 := mul_le_mul ht_lo.le hlogp_ge (by linarith : 0 ≤ Real.log (k : ℝ) - ε' / 5)
      (by positivity)
    have h_eps_comb : (ε' / 2) * (k : ℝ) * Real.log (r : ℝ) ≤
        (ε' / 2) * (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) := by
      have hnn : 0 ≤ (ε' / 2) * (k : ℝ) * Real.log (r : ℝ) := by positivity
      nlinarith
    exact (calc (1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ)
        = (1 - cα - ε' / 2) * (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) -
            (ε' / 2) * (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) := by ring
      _ ≤ (1 - cα - ε' / 2) * (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) -
            ((ε' / 5) * (1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ) +
              Real.log (k : ℝ)) + ε' / 5 := by linarith
      _ = ((1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ) - 1) *
            (Real.log (k : ℝ) - ε' / 5) := by ring).trans h1
  have hN_pt_r : (N : ℝ) ≤ ((p ^ t : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by exact_mod_cast hN1) (by exact_mod_cast pow_pos hp.pos t)).mp
      (hlogN.trans (h_tlogp.trans_eq (by rw [Nat.cast_pow, Real.log_pow])))
  exact_mod_cast hN_pt_r

private lemma lastcor_apFreeDensity_ge {k r p N t : ℕ} {cα ε' : ℝ}
    (hk10 : 10 ≤ k) (hN1 : 1 ≤ N) (hp : p.Prime) (hN_pt : N ≤ p ^ t)
    (hp_lo : (1 - ε' / 10) * (k : ℝ) ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ (k : ℝ))
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 10) (hcα0 : 0 ≤ cα) (h400 : 400 / ε' ≤ (k : ℝ))
    (ht_le : (t : ℝ) ≤ (1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ))
    (hr_pos : (0 : ℝ) < (r : ℝ)) (hlogr_nn : 0 ≤ Real.log (r : ℝ)) :
    (r : ℝ) ^ (-(1 - cα - ε' / 4)) ≤ apFreeDensity k N := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [le_apFreeDensity_iff hN1]; intro M hM_mem; obtain ⟨hM1, hMN⟩ := Finset.mem_Icc.mp hM_mem
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hdiv_ge : (1 - 1 / (p : ℝ)) ^ t ≤ (maxAPFreeCard k M : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]; exact (le_maxAPFreeCard_of_prime_pow hp (hMN.trans hN_pt)).trans
      (by exact_mod_cast maxAPFreeCard_mono_length (by exact_mod_cast hp_hi))
  have hx1 : 1 / (p : ℝ) ≤ 1 / 2 := by
    rw [one_div_le (by exact_mod_cast hp.pos) (by norm_num)]
    have : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
    nlinarith
  have hexp_pow : Real.exp ((-(1 / (p : ℝ)) - 2 * (1 / (p : ℝ)) ^ 2) * (t : ℝ)) ≤
      (1 - 1 / (p : ℝ)) ^ t := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp_neg_sub_two_sq hx1) t
    rwa [← Real.exp_nat_mul, mul_comm (t : ℝ)] at h1
  have hp_eps : (1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2) * (t : ℝ) ≤
      (1 - cα - ε' / 4) * Real.log (r : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1_p : 1 / (p : ℝ) ≤ (1 + ε' / 8) / (k : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hk_pos]
      nlinarith [show 1 ≤ (1 - ε' / 10) * (1 + ε' / 8) by nlinarith]
    have h2_p : 2 / (p : ℝ) ≤ ε' / 100 := by
      have h_9 := mul_le_mul (by linarith : (0.9 : ℝ) ≤ 1 - ε' / 10) h400
        (by positivity) (by linarith)
      have h_360 : 360 / ε' ≤ (p : ℝ) := by linarith [show 0.9 * (400 / ε') = 360 / ε' by ring]
      rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith [(div_le_iff₀ hε'0).mp h_360]
    have hsum_p : 1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2 ≤ (1 + ε' / 6) / (k : ℝ) :=
      calc 1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2
          = (1 + 2 / (p : ℝ)) * (1 / (p : ℝ)) := by ring
        _ ≤ (1 + ε' / 100) * ((1 + ε' / 8) / (k : ℝ)) :=
            mul_le_mul (by linarith) h1_p (by positivity) (by linarith)
        _ = ((1 + ε' / 100) * (1 + ε' / 8)) / (k : ℝ) := by ring
        _ ≤ (1 + ε' / 6) / (k : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hk_pos.le
    have hcoef_le : (1 + ε' / 6) * (1 - cα - ε' / 2) ≤ 1 - cα - ε' / 4 := by nlinarith
    calc (1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2) * (t : ℝ)
        ≤ ((1 + ε' / 6) / (k : ℝ)) * ((1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ)) := by gcongr
      _ = (1 + ε' / 6) * (1 - cα - ε' / 2) * Real.log (r : ℝ) := by field_simp [hk_pos.ne']
      _ ≤ (1 - cα - ε' / 4) * Real.log (r : ℝ) := mul_le_mul_of_nonneg_right hcoef_le hlogr_nn
  calc (r : ℝ) ^ (-(1 - cα - ε' / 4))
      = Real.exp (-(1 - cα - ε' / 4) * Real.log (r : ℝ)) := by
          rw [Real.rpow_def_of_pos hr_pos]; ring_nf
    _ ≤ Real.exp ((-(1 / (p : ℝ)) - 2 * (1 / (p : ℝ)) ^ 2) * (t : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1 - 1 / (p : ℝ)) ^ t := hexp_pow
    _ ≤ (maxAPFreeCard k M : ℝ) / (M : ℝ) := hdiv_ge

private lemma lastcor_N_lt_one_sub_dens_rpow {k r m s N : ℕ} {cα ε' : ℝ}
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hr_pos : (0 : ℝ) < (r : ℝ)) (hlogk_pos : 0 < Real.log (k : ℝ))
    (hε'0 : 0 < ε') (hm1 : 1 ≤ m) (hs_ge5 : 5 ≤ (r : ℝ) / (4 * (m : ℝ)))
    (hm_lt : (m : ℝ) < 7 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ))
    (hk_16ε : 16 / ε' ≤ (k : ℝ)) (hB_r : (3500 * (32 / ε') ^ 2 + 2) ^ (16 / ε') ≤ (r : ℝ))
    (hrc_log : (Real.log (k : ℝ)) ^ 2 ≤ (r : ℝ) ^ cα)
    (hN_le : (N : ℝ) ≤ (r : ℝ) ^ ((k : ℝ) * Real.log (k : ℝ)))
    (hs_eq : s = r / (4 * m)) (h1sub_pos : 0 < 1 - apFreeDensity k N)
    (hdelta_ge : (r : ℝ) ^ (-(1 - cα - ε' / 4)) ≤ apFreeDensity k N)
    (hlogr_ge1 : 1 ≤ Real.log (r : ℝ)) :
    (N : ℝ) < (1 - apFreeDensity k N) ^ (-((s : ℝ) * (k : ℝ) / 100)) := by
  have h1sub_le_exp : 1 - apFreeDensity k N ≤ Real.exp (-((r : ℝ) ^ (-(1 - cα - ε' / 4)))) :=
    (by linarith : 1 - apFreeDensity k N ≤ 1 - (r : ℝ) ^ (-(1 - cα - ε' / 4))).trans
      (by linarith [Real.add_one_le_exp (-((r : ℝ) ^ (-(1 - cα - ε' / 4))))])
  have hpow : Real.exp ((s : ℝ) * (k : ℝ) / 100 * (r : ℝ) ^ (-(1 - cα - ε' / 4))) ≤
      (1 - apFreeDensity k N) ^ (-((s : ℝ) * (k : ℝ) / 100)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos h1sub_pos h1sub_le_exp
      (neg_nonpos.mpr (by positivity : 0 ≤ (s : ℝ) * (k : ℝ) / 100))
    rw [← Real.exp_mul] at h1
    exact (by ring_nf : Real.exp ((s : ℝ) * (k : ℝ) / 100 * (r : ℝ) ^ (-(1 - cα - ε' / 4))) =
      Real.exp (-((r : ℝ) ^ (-(1 - cα - ε' / 4))) * -((s : ℝ) * (k : ℝ) / 100))).symm ▸ h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hs_lo : (r : ℝ) / (35 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) *
      Real.log (k : ℝ)) ≤ (s : ℝ) := by
    have h_div_sub : (r : ℝ) / (4 * (m : ℝ)) - 1 < (s : ℝ) := by
      have h1 : (r : ℝ) < 4 * (m : ℝ) * ((s : ℝ) + 1) := by
        exact_mod_cast (by rw [hs_eq]; exact Nat.lt_mul_div_succ r (by omega) : r < 4 * m * (s + 1))
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith
    have h_4_5 : (r : ℝ) / (5 * (m : ℝ)) ≤ (r : ℝ) / (4 * (m : ℝ)) - 1 := by
      linarith [hs_ge5, show (r : ℝ) / (4 * (m : ℝ)) - (r : ℝ) / (5 * (m : ℝ)) =
        ((r : ℝ) / (4 * (m : ℝ))) / 5 by ring]
    exact (div_le_div_of_nonneg_left hr_pos.le (by positivity)
      (by linarith : 5 * (m : ℝ) ≤ 35 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) *
        Real.log (k : ℝ))).trans (h_4_5.trans h_div_sub.le)
  have h2k_le : (2 : ℝ) / (k : ℝ) ≤ ε' / 8 := by
    rw [div_le_iff₀ hk_pos]; have := mul_le_mul_of_nonneg_right hk_16ε hε'0.le
    rw [div_mul_cancel₀ _ hε'0.ne'] at this; linarith
  have hr_comb : (r : ℝ) ^ cα * (r : ℝ) ^ (ε' / 8) ≤
      (r : ℝ) * (r : ℝ) ^ (-((2 : ℝ) / (k : ℝ))) * (r : ℝ) ^ (-(1 - cα - ε' / 4)) := by
    have h1_r : (1 : ℝ) ≤ (r : ℝ) :=
      (Real.one_le_rpow (by linarith [sq_nonneg (32 / ε')]) (by positivity)).trans hB_r
    rw [← Real.rpow_add hr_pos]
    conv_rhs => rw [mul_assoc, ← Real.rpow_add hr_pos]; lhs; rw [← Real.rpow_one (r : ℝ)]
    rw [← Real.rpow_add hr_pos]; exact Real.rpow_le_rpow_of_exponent_le h1_r (by linarith)
  have hlogr_sq : 3500 * (Real.log (r : ℝ)) ^ 2 < (r : ℝ) ^ (ε' / 8) := by
    have hlogr_1 : Real.log (r : ℝ) ≤ (32 / ε') * (r : ℝ) ^ (ε' / 32) := by
      have h := log_le_rpow_div hr_pos (by positivity : 0 < ε' / 32)
      rwa [div_eq_inv_mul, show (ε' / 32)⁻¹ = 32 / ε' by field_simp [hε'0.ne']] at h
    have hsq : (Real.log (r : ℝ)) ^ 2 ≤ (32 / ε') ^ 2 * (r : ℝ) ^ (ε' / 16) := by
      have h1 := pow_le_pow_left₀ (by linarith) hlogr_1 2
      rwa [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ _) 2, ← Real.rpow_mul hr_pos.le,
        show (ε' / 32) * ((2 : ℕ) : ℝ) = ε' / 16 by ring] at h1
    have hr16 : 3500 * (32 / ε') ^ 2 + 1 < (r : ℝ) ^ (ε' / 16) := by
      have hB := Real.rpow_le_rpow (by positivity) hB_r (by positivity : 0 ≤ ε' / 16)
      rw [← Real.rpow_mul (by positivity), show (16 / ε') * (ε' / 16) = 1 by
        field_simp [hε'0.ne'], Real.rpow_one] at hB; linarith
    have hr16_pos : 0 < (r : ℝ) ^ (ε' / 16) := Real.rpow_pos_of_pos hr_pos _
    rw [show (r : ℝ) ^ (ε' / 8) = (r : ℝ) ^ (ε' / 16) * (r : ℝ) ^ (ε' / 16) by
      rw [← Real.rpow_add hr_pos]; congr 1; ring]
    calc 3500 * (Real.log (r : ℝ)) ^ 2 ≤ 3500 * ((32 / ε') ^ 2 * (r : ℝ) ^ (ε' / 16)) := by gcongr
      _ = (3500 * (32 / ε') ^ 2) * (r : ℝ) ^ (ε' / 16) := by ring
      _ < (r : ℝ) ^ (ε' / 16) * (r : ℝ) ^ (ε' / 16) := by nlinarith
  have h_sdelta : (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) <
      (s : ℝ) * (k : ℝ) / 100 * (r : ℝ) ^ (-(1 - cα - ε' / 4)) := by
    have hlogr_ne : Real.log (r : ℝ) ≠ 0 := by linarith
    have hr2k_ne : (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    have h_eq1 :
        (r : ℝ) / (35 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) *
          Real.log (k : ℝ)) * ((k : ℝ) / 100) * (r : ℝ) ^ (-(1 - cα - ε' / 4)) =
          (k : ℝ) * ((r : ℝ) * (r : ℝ) ^ (-((2 : ℝ) / (k : ℝ))) *
            (r : ℝ) ^ (-(1 - cα - ε' / 4))) / (3500 * Real.log (r : ℝ) * Real.log (k : ℝ)) := by
      rw [Real.rpow_neg hr_pos.le ((2 : ℝ) / (k : ℝ))]
      field_simp [hr_pos.ne', hr2k_ne, hlogr_ne, hlogk_pos.ne']; ring
    have h_num_le :
        (k : ℝ) * (Real.log (k : ℝ)) ^ 2 * (r : ℝ) ^ (ε' / 8) ≤
          (k : ℝ) * ((r : ℝ) * (r : ℝ) ^ (-((2 : ℝ) / (k : ℝ))) *
            (r : ℝ) ^ (-(1 - cα - ε' / 4))) := by
      have h1 := mul_le_mul hrc_log le_rfl (Real.rpow_nonneg hr_pos.le (ε' / 8)) (by positivity)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1.trans hr_comb) hk_pos.le
    have h_sdelta_ge :
        (k : ℝ) * (Real.log (k : ℝ)) ^ 2 * (r : ℝ) ^ (ε' / 8) / (3500 * Real.log (r : ℝ) *
          Real.log (k : ℝ)) ≤ (s : ℝ) * (k : ℝ) / 100 * (r : ℝ) ^ (-(1 - cα - ε' / 4)) :=
      calc (k : ℝ) * (Real.log (k : ℝ)) ^ 2 * (r : ℝ) ^ (ε' / 8) /
            (3500 * Real.log (r : ℝ) * Real.log (k : ℝ))
          ≤ (k : ℝ) * ((r : ℝ) * (r : ℝ) ^ (-((2 : ℝ) / (k : ℝ))) *
              (r : ℝ) ^ (-(1 - cα - ε' / 4))) / (3500 * Real.log (r : ℝ) * Real.log (k : ℝ)) :=
            div_le_div_of_nonneg_right h_num_le (by positivity)
        _ = (r : ℝ) / (35 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) *
              Real.log (k : ℝ)) * ((k : ℝ) / 100) * (r : ℝ) ^ (-(1 - cα - ε' / 4)) := h_eq1.symm
        _ ≤ (s : ℝ) * ((k : ℝ) / 100) * (r : ℝ) ^ (-(1 - cα - ε' / 4)) := by gcongr
        _ = (s : ℝ) * (k : ℝ) / 100 * (r : ℝ) ^ (-(1 - cα - ε' / 4)) := by ring
    have h_lhs_lt :
        (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) <
          (k : ℝ) * (Real.log (k : ℝ)) ^ 2 * (r : ℝ) ^ (ε' / 8) /
            (3500 * Real.log (r : ℝ) * Real.log (k : ℝ)) := by
      rw [lt_div_iff₀ (by positivity), show (k : ℝ) * Real.log (k : ℝ) * Real.log (r : ℝ) *
          (3500 * Real.log (r : ℝ) * Real.log (k : ℝ)) =
          ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) * (3500 * (Real.log (r : ℝ)) ^ 2) by ring]
      exact mul_lt_mul_of_pos_left hlogr_sq (by positivity)
    exact h_lhs_lt.trans_le h_sdelta_ge
  exact ((hN_le.trans_eq (by rw [Real.rpow_def_of_pos hr_pos]; ring_nf)).trans_lt
    (Real.exp_lt_exp.mpr h_sdelta)).trans_le hpow

private lemma lastcor_core {k r p : ℕ} {cα ε' : ℝ}
    (hk10 : 10 ≤ k) (hcα0 : 0 ≤ cα) (hcα1 : cα < 1)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 10) (hε'_small : ε' ≤ (1 - cα) / 10)
    (hp_prime : p.Prime) (hp_lo : (1 - ε' / 10) * (k : ℝ) ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ (k : ℝ))
    (hlogk_cm280 : 280 / ((1 - cα) / 2) ≤ Real.log (k : ℝ)) (hlogk_ge100 : 100 ≤ Real.log (k : ℝ))
    (hr_ge_B : (3500 * (32 / ε') ^ 2 + 2) ^ (16 / ε') ≤ (r : ℝ))
    (hk_ge_4η : 4 / ((1 - cα) / 2) ≤ (k : ℝ)) (hk_ge_16ε : 16 / ε' ≤ (k : ℝ))
    (hk_ge_400ε : 400 / ε' ≤ (k : ℝ)) (hk_ge_200 : 200 / (ε' * (1 - cα)) ≤ (k : ℝ))
    (hr_ge_100 : (100 : ℝ) ≤ (r : ℝ)) (hlogr_ge4 : 4 ≤ Real.log (r : ℝ))
    (hrc_ge_logk2 : (Real.log (k : ℝ)) ^ 2 ≤ (r : ℝ) ^ cα)
    (hlogr_eps : 10 ≤ ε' * Real.log (r : ℝ))
    (hmp : ∀ m s N : ℕ, 1 ≤ r → 1 ≤ m → 1 ≤ s →
      4 * m * s ≤ r → (r : ℝ) ≤ (m : ℝ) ^ ((k : ℝ) / 2) →
      (N : ℝ) < (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3) →
      (N : ℝ) < (1 - apFreeDensity k N) ^ (-((s : ℝ) * (k : ℝ) / 100)) →
      N < Nat.vanDerWaerden r k) :
    (r : ℝ) ^ ((1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ)) ≤ (Nat.vanDerWaerden r k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  let m : ℕ := Nat.ceil (6 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ))
  let s : ℕ := r / (4 * m)
  let N_real : ℝ := (r : ℝ) ^ ((1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ))
  let N : ℕ := Nat.floor N_real
  obtain ⟨hs_ge5, hm_ge1, hs_ge1, hm_lt⟩ := lastcor_m_s_bounds hk_pos hk_ge_4η hcα1
    hlogk_cm280 (by linarith) (by linarith) hr_ge_100 hrc_ge_logk2
  have hr_ge1 : 1 ≤ r := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (r : ℝ))
  have hrms : 4 * m * s ≤ r := Nat.mul_div_le r (4 * m)
  have hr_up : (r : ℝ) ≤ (m : ℝ) ^ ((k : ℝ) / 2) := by
    have h6_ge1_log : 1 ≤ 6 * Real.log (r : ℝ) * Real.log (k : ℝ) := by nlinarith
    have hm_lo : (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤ (m : ℝ) :=
      (by nlinarith [Real.rpow_pos_of_pos hr_pos ((2 : ℝ) / (k : ℝ))] :
        (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) ≤
          6 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ)).trans
        (Nat.le_ceil _)
    have hpow := Real.rpow_le_rpow (by positivity) hm_lo (by positivity : 0 ≤ (k : ℝ) / 2)
    rwa [← Real.rpow_mul hr_pos.le,
      show ((2 : ℝ) / (k : ℝ)) * ((k : ℝ) / 2) = 1 by field_simp [hk_pos.ne'],
      Real.rpow_one] at hpow
  have hN_real_ge2 : 2 ≤ N_real := by
    have h200 : 200 ≤ (1 - cα) * (k : ℝ) * ε' := by
      have := (div_le_iff₀ (by positivity : 0 < ε' * (1 - cα))).mp hk_ge_200; linarith
    have h2000 : 2000 ≤ (1 - cα) * (k : ℝ) := by nlinarith
    have h9 : 0.9 * (1 - cα) ≤ 1 - cα - ε' := by linarith
    have h1800 : 1800 ≤ (1 - cα - ε') * (k : ℝ) := by nlinarith only [h2000, h9, hk_pos]
    have h1 : 1 ≤ (1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ) := by
      nlinarith only [h1800, hlogk_ge100]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (r : ℝ)) h1
    rw [Real.rpow_one] at hpow; linarith
  have hN_ge1 : 1 ≤ N := by have : 2 ≤ N := Nat.le_floor hN_real_ge2; omega
  have hN_le_real : (N : ℝ) ≤ N_real := Nat.floor_le (by linarith)
  have hN_le_rklogk : (N : ℝ) ≤ (r : ℝ) ^ ((k : ℝ) * Real.log (k : ℝ)) := by
    have hklog_nn : 0 ≤ (k : ℝ) * Real.log (k : ℝ) := mul_nonneg hk_pos.le (by linarith)
    have hle : (1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right (by linarith) hklog_nn).trans_eq (one_mul _)
    exact hN_le_real.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hle)
  have hN_up : (N : ℝ) < (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3) := by
    have hr2k : 1 ≤ (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
    have h6log : 0 ≤ 6 * Real.log (r : ℝ) * Real.log (k : ℝ) := by
      nlinarith only [hlogr_ge4, hlogk_ge100]
    have hm_lo : 6 * Real.log (r : ℝ) * Real.log (k : ℝ) ≤ (m : ℝ) :=
      (by nlinarith only [hr2k, h6log] : 6 * Real.log (r : ℝ) * Real.log (k : ℝ) ≤
        6 * (r : ℝ) ^ ((2 : ℝ) / (k : ℝ)) * Real.log (r : ℝ) * Real.log (k : ℝ)).trans
        (Nat.le_ceil _)
    have hexp_ge : 2 * (k : ℝ) * Real.log (r : ℝ) * Real.log (k : ℝ) ≤ (m : ℝ) * (k : ℝ) / 3 := by
      nlinarith only [hm_lo, hk_pos]
    have hr_eq_exp : (r : ℝ) ^ ((k : ℝ) * Real.log (k : ℝ)) =
        (Real.exp 1) ^ ((k : ℝ) * Real.log (r : ℝ) * Real.log (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]
      congr 1; ring
    have he_lt_4 := Real.rpow_lt_rpow (Real.exp_pos 1).le
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4))
      (by positivity : 0 < (k : ℝ) * Real.log (r : ℝ) * Real.log (k : ℝ))
    have h4_eq_2 : (4 : ℝ) ^ ((k : ℝ) * Real.log (r : ℝ) * Real.log (k : ℝ)) =
        (2 : ℝ) ^ (2 * (k : ℝ) * Real.log (r : ℝ) * Real.log (k : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hm_r1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have h2_le : (2 : ℝ) ^ (2 * (k : ℝ) * Real.log (r : ℝ) * Real.log (k : ℝ)) ≤
        (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge).trans
        (Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity))
    exact hN_le_rklogk.trans_lt (hr_eq_exp ▸ he_lt_4.trans_le (h4_eq_2 ▸ h2_le))
  have hN_le_pt := lastcor_N_le_prime_pow hk_pos hN_ge1 hp_prime hε'0 hε'1 hε'_small
    hcα0 hcα1 hp_lo (by linarith) hlogr_eps hk_ge_200 hN_le_real hr_ge_100
  have ht_pos_real : 0 ≤ (1 - cα - ε' / 2) * (k : ℝ) * Real.log (r : ℝ) := by
    have h_rem_nn : 0 ≤ 1 - cα - ε' / 2 := by linarith
    positivity
  have hdelta_ge := lastcor_apFreeDensity_ge hk10 hN_ge1 hp_prime hN_le_pt hp_lo hp_hi hε'0
    hε'1 hcα0 hk_ge_400ε (Nat.floor_le ht_pos_real) hr_pos (by linarith)
  have h1sub_pos : 0 < 1 - apFreeDensity k N := by
    refine one_sub_apFreeDensity_pos_of_le (by omega : 1 ≤ k) (Nat.le_floor ?_)
    have hcm_r : 560 ≤ (1 - cα) * Real.log (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogk_cm280 (by linarith : 0 ≤ (1 - cα))
      rw [show (1 - cα) * (280 / ((1 - cα) / 2)) = 560 by
        field_simp [(by linarith : 1 - cα ≠ 0)]; norm_num] at this; exact this
    have hcm1 : 1 ≤ (1 - cα - ε') * Real.log (k : ℝ) := by
      have h9 : 0.9 * (1 - cα) ≤ 1 - cα - ε' := by linarith
      nlinarith only [hcm_r, h9, hlogk_ge100]
    have hexp_ge1 : (k : ℝ) ≤ (1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ) := by
      nlinarith only [hcm1, hk_pos]
    have h100 : (100 : ℝ) ^ (k : ℝ) ≤ N_real :=
      (Real.rpow_le_rpow (by norm_num) hr_ge_100 hk_pos.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge1)
    have hk_pow : (k : ℝ) ≤ (100 : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by norm_num) k)
    linarith
  have hN_dens := lastcor_N_lt_one_sub_dens_rpow hk_pos hr_pos (by linarith) hε'0 hm_ge1 hs_ge5
    hm_lt hk_ge_16ε hr_ge_B hrc_ge_logk2 hN_le_rklogk rfl h1sub_pos hdelta_ge (by linarith)
  have h_N1_le : (N : ℝ) + 1 ≤ (Nat.vanDerWaerden r k : ℝ) := by
    exact_mod_cast hmp m s N hr_ge1 hm_ge1 hs_ge1 hrms hr_up hN_up hN_dens
  exact (Nat.lt_floor_add_one N_real).le.trans h_N1_le

/-- **Power-of-logarithm van der Waerden lower bound**: for fixed `α > 0` and `ε > 0`, and for all
sufficiently large `k`, if `(Real.log k) ^ (2 + α) ≤ r`, then
`w(k; r) ≥ r ^ ((1 - 2 / (2 + α) - ε) * k * Real.log k)`. -/
theorem vanDerWaerden_ge_of_log_pow (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → (Real.log (k : ℝ)) ^ (2 + α) ≤ (r : ℝ) →
      (r : ℝ) ^ ((1 - 2 / (2 + α) - ε) * (k : ℝ) * Real.log (k : ℝ)) ≤
        (Nat.vanDerWaerden r k : ℝ) := by
  let cα : ℝ := 2 / (2 + α); have hcα_pos : 0 < cα := by positivity
  have hcα_lt1 : cα < 1 := by dsimp only [cα]; rw [div_lt_one (by linarith)]; linarith
  let ε' : ℝ := min ε ((1 - cα) / 10); have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _; have hε'_small : ε' ≤ (1 - cα) / 10 := min_le_right _ _
  have hε'_10 : ε' ≤ 1 / 10 := by linarith
  suffices hmain : ∃ k₀ : ℕ, 10 ≤ k₀ ∧ ∀ k r : ℕ, k₀ ≤ k →
      (Real.log (k : ℝ)) ^ (2 + α) ≤ (r : ℝ) →
      (r : ℝ) ^ ((1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ)) ≤
        (Nat.vanDerWaerden r k : ℝ) by
    obtain ⟨k₀, hk₀10, hk₀⟩ := hmain; refine ⟨k₀, fun k r hk hr ↦ ?_⟩
    have hk_r1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hlogk1 : 1 ≤ Real.log (k : ℝ) := by
      have hk10_r : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₀10.trans hk
      have hlg := Real.log_lt_log (Real.exp_pos 1)
        ((lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 10)).trans_le hk10_r)
      rw [Real.log_exp] at hlg; exact hlg.le
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := le_trans (Real.one_le_rpow hlogk1 (by linarith)) hr
    have hexp_le : (1 - cα - ε) * (k : ℝ) * Real.log (k : ℝ) ≤
        (1 - cα - ε') * (k : ℝ) * Real.log (k : ℝ) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hk_r1))
    exact (Real.rpow_le_rpow_of_exponent_le hr1 hexp_le).trans (hk₀ k r hk hr)
  obtain ⟨k₀_mp, hk₀_mp⟩ := lt_vanDerWaerden_of_masterpower
  obtain ⟨k₀_p, hk₀_p⟩ := exists_prime_in_short_top_interval hε'0
  let η : ℝ := (1 - cα) / 2; let C_m : ℝ := 280 / η + 100 / ε' + 2000
  let B_r : ℝ := (3500 * (32 / ε') ^ 2 + 2) ^ (16 / ε')
  let K_real : ℝ := max (Real.exp (max C_m 100)) (max (Real.exp (B_r ^ (1 / (2 + α))))
    (max (4 / η) (max (16 / ε') (max (400 / ε') (200 / (ε' * (1 - cα)))))))
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt K_real
  refine ⟨max 10 (max k₀_mp (max k₀_p K_nat)), le_max_left _ _, fun k r hk hr ↦ ?_⟩
  have hk10 : 10 ≤ k := (le_max_left _ _).trans hk
  have hk_mp : k₀_mp ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk_p : k₀_p ≤ k :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk
  have hk_K : K_real < (k : ℝ) := lt_of_lt_of_le hK_nat (by exact_mod_cast
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk))
  have hlogk_max : max C_m 100 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_left _ _) hk_K)
    rw [Real.log_exp] at h1; exact h1.le
  have hlogk_ge_cm : C_m ≤ Real.log (k : ℝ) := (le_max_left _ _).trans hlogk_max
  have hlogk_ge100 : 100 ≤ Real.log (k : ℝ) := (le_max_right _ _).trans hlogk_max
  have hr_ge_B : B_r ≤ (r : ℝ) := by
    have h1 := Real.log_lt_log (Real.exp_pos _)
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_K)
    rw [Real.log_exp] at h1; have hB_pos : 0 ≤ B_r := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos _) h1.le (by positivity : 0 ≤ 2 + α)
    rw [← Real.rpow_mul hB_pos, show (1 / (2 + α)) * (2 + α) = 1 by
      field_simp [(by linarith : 2 + α ≠ 0)], Real.rpow_one] at hpow
    exact hpow.trans hr
  have hr_ge_100 : (100 : ℝ) ≤ (r : ℝ) := by
    have h1 : (100 : ℝ) ≤ (100 : ℝ) ^ (2 + α) := by
      nth_rw 1 [← Real.rpow_one (100 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact (h1.trans (Real.rpow_le_rpow (by norm_num) hlogk_ge100 (by positivity))).trans hr
  have hlogr_ge4 : 4 ≤ Real.log (r : ℝ) := by
    have h4 : Real.exp 4 < 100 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      linarith [pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0),
        show (2.7182818286 : ℝ) ^ 4 < 100 by norm_num]
    have hlg := Real.log_lt_log (Real.exp_pos 4) (lt_of_lt_of_le h4 hr_ge_100)
    rw [Real.log_exp] at hlg; exact hlg.le
  have hrc_ge_logk2 : (Real.log (k : ℝ)) ^ 2 ≤ (r : ℝ) ^ cα := by
    have h1 := Real.rpow_le_rpow (by positivity) hr (by positivity : 0 ≤ cα)
    rwa [← Real.rpow_mul (by positivity), show (2 + α) * cα = (2 : ℕ) by
      dsimp only [cα]; field_simp [(by linarith : 2 + α ≠ 0)]; ring, Real.rpow_natCast] at h1
  have hlogk_cm280 : 280 / η ≤ Real.log (k : ℝ) :=
    (show 280 / η ≤ C_m by dsimp only [C_m]; linarith [show (0 : ℝ) < 100 / ε' by positivity]).trans
      hlogk_ge_cm
  obtain ⟨p, hp_prime, hp_lo, hp_hi⟩ := hk₀_p k hk_p
  have hlogr_eps : 10 ≤ ε' * Real.log (r : ℝ) := by
    have hB2 : (2 : ℝ) ^ (16 / ε') ≤ B_r :=
      Real.rpow_le_rpow (by norm_num) (by linarith [sq_nonneg (32 / ε')]) (by positivity)
    have h_lg := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) (hB2.trans hr_ge_B)
    rw [Real.log_rpow (by norm_num)] at h_lg
    have hmul := mul_le_mul_of_nonneg_left h_lg hε'0.le
    rw [← mul_assoc, mul_div_cancel₀ _ hε'0.ne'] at hmul; linarith [Real.log_two_gt_d9]
  have hk_r_sub : max (4 / η) (max (16 / ε') (max (400 / ε') (200 / (ε' * (1 - cα))))) < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk_K
  have hk_r_sub2 := lt_of_le_of_lt (le_max_right _ _) hk_r_sub
  have hk_r_sub3 := lt_of_le_of_lt (le_max_right _ _) hk_r_sub2
  exact lastcor_core hk10 hcα_pos.le hcα_lt1 hε'0 hε'_10 hε'_small hp_prime hp_lo hp_hi
    hlogk_cm280 hlogk_ge100 hr_ge_B (lt_of_le_of_lt (le_max_left _ _) hk_r_sub).le
    (lt_of_le_of_lt (le_max_left _ _) hk_r_sub2).le
    (lt_of_le_of_lt (le_max_left _ _) hk_r_sub3).le
    (lt_of_le_of_lt (le_max_right _ _) hk_r_sub3).le
    hr_ge_100 hlogr_ge4 hrc_ge_logk2 hlogr_eps (fun m s N hr1 hm1 hs1 hrms hrup hNup hNdens ↦
      hk₀_mp k r m s N hk_mp hr1 hm1 hs1 hrms hrup hNup hNdens)

/-- **Many-color van der Waerden lower bound**: for each `ε ∈ (0, 1)`, there exists `k₀` such that
whenever `k₀ ≤ k` and `(Real.log k) ^ (3 / ε) ≤ r`, we have
`(r : ℝ) ^ ((1 - ε) * k * Real.log k) ≤ (Nat.vanDerWaerden r k : ℝ)`. -/
theorem vanDerWaerden_ge_rpow_of_log_rpow (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → (Real.log (k : ℝ)) ^ (3 / ε) ≤ (r : ℝ) →
      (r : ℝ) ^ ((1 - ε) * (k : ℝ) * Real.log (k : ℝ)) ≤ (Nat.vanDerWaerden r k : ℝ) := by
  let α : ℝ := 3 / ε - 2
  have hα : 0 < α := by have := (lt_div_iff₀ hε0).mpr (by linarith : 3 * ε < 3); dsimp [α]; linarith
  obtain ⟨k₀, hk₀⟩ := vanDerWaerden_ge_of_log_pow α (ε / 3) hα (by linarith)
  refine ⟨k₀, fun k r hk hr ↦ ?_⟩
  have h2α : 2 + α = 3 / ε := by dsimp only [α]; ring
  have hcα : 1 - 2 / (2 + α) - ε / 3 = 1 - ε := by rw [h2α]; field_simp [hε0.ne']; ring
  rw [h2α] at hk₀ hcα; rw [← hcα]; exact hk₀ k r hk hr

end PowerBounds

/-! ### 3. Canonical van der Waerden Lower Bounds -/

section CanonicalBounds

/-- **Canonical van der Waerden lower bound (epsilon-form)**: for every `ε > 0`, for all
sufficiently large `k`, `canonicalVanDerWaerden k ≥ k ^ ((1 - ε) * k * Real.log k)`. -/
theorem canonicalVanDerWaerden_ge_rpow_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (k : ℝ) ^ ((1 - ε) * (k : ℝ) * Real.log (k : ℝ)) ≤ (canonicalVanDerWaerden k : ℝ) := by
  let ε' : ℝ := min (ε / 2) (1 / 2); have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨k₀_vdw, hk₀_vdw⟩ := vanDerWaerden_ge_rpow_of_log_rpow ε' hε'0 hε'1
  let d : ℝ := 3 / ε'; have hd_pos : 0 < d := by positivity
  let η : ℝ := 1 / (2 * d); have hη_pos : 0 < η := by positivity
  let C_log : ℝ := (2 / η) ^ d * 2
  obtain ⟨K_k, hK_k⟩ := exists_nat_gt (max 4 (max ((2 : ℝ) ^ (2 / ε)) (C_log ^ (2 : ℕ))))
  refine ⟨max k₀_vdw K_k, fun k hk ↦ ?_⟩
  have hk_r : max 4 (max ((2 : ℝ) ^ (2 / ε)) (C_log ^ (2 : ℕ))) < (k : ℝ) :=
    lt_of_lt_of_le hK_k (by exact_mod_cast (le_max_right _ _).trans hk)
  have hk4_r : (4 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_r
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ge2pow : (2 : ℝ) ^ (2 / ε) < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_r
  have hk_ge_C2 : C_log ^ (2 : ℕ) < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk_r
  have hk_sub_ge : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by exact_mod_cast hk1_r : 1 ≤ k), Nat.cast_one]; linarith
  have hlogk_d_le : (Real.log (k : ℝ)) ^ d ≤ ((k - 1 : ℕ) : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.log_nonneg hk1_r) (log_le_rpow_div hk_pos hη_pos) hd_pos.le
    rw [Real.div_rpow (Real.rpow_nonneg hk_pos.le _) hη_pos.le, ← Real.rpow_mul hk_pos.le,
      show η * d = 1 / 2 by dsimp only [η]; field_simp [hd_pos.ne'], div_eq_mul_inv,
      ← Real.inv_rpow hη_pos.le, ← one_div, mul_comm ((k : ℝ) ^ (1 / 2 : ℝ)) _] at hpow
    have h_C_le : C_log ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : C_log ^ 2 < ((k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rwa [← Real.rpow_natCast ((k : ℝ) ^ _) 2, ← Real.rpow_mul hk_pos.le,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      by_contra hgt; push Not at hgt
      linarith [pow_le_pow_left₀ (Real.rpow_nonneg hk_pos.le _) hgt.le 2]
    have h_eta_le : (1 / η) ^ d ≤ (2 / η) ^ d := Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by norm_num) hη_pos.le) hd_pos.le
    have h_1div_le : (1 / η) ^ d * (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) / 2 :=
      calc (1 / η) ^ d * (k : ℝ) ^ (1 / 2 : ℝ) ≤ (2 / η) ^ d * (k : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        _ = (C_log / 2) * (k : ℝ) ^ (1 / 2 : ℝ) := by dsimp only [C_log]; ring
        _ ≤ ((k : ℝ) ^ (1 / 2 : ℝ) / 2) * (k : ℝ) ^ (1 / 2 : ℝ) := by gcongr
        _ = (k : ℝ) / 2 := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hk_pos,
              show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    exact hpow.trans (h_1div_le.trans hk_sub_ge)
  have hvdw := hk₀_vdw k (k - 1) ((le_max_left _ _).trans hk) hlogk_d_le
  have hcan_r : (Nat.vanDerWaerden (k - 1) k : ℝ) ≤ (canonicalVanDerWaerden k : ℝ) := by
    exact_mod_cast vanDerWaerden_sub_one_le_canonicalVanDerWaerden
      (by exact_mod_cast hk1_r : 1 ≤ k)
  have hk_pow_ge2 : (2 : ℝ) ≤ (k : ℝ) ^ (ε / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hk_ge2pow.le (by positivity : 0 ≤ ε / 2)
    rwa [← Real.rpow_mul (by norm_num),
      show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'], Real.rpow_one] at h1
  have h_base : (k : ℝ) ^ (1 - ε) ≤ ((k - 1 : ℕ) : ℝ) ^ (1 - ε') := by
    have h2_inv : (2 : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (1 - ε'))⁻¹ := inv_anti₀
      (Real.rpow_pos_of_pos (by norm_num) _) (by
        nth_rw 2 [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have h1 : (k : ℝ) ^ (1 - ε) ≤ ((k : ℝ) / 2) ^ (1 - ε') :=
      calc (k : ℝ) ^ (1 - ε) ≤ (k : ℝ) ^ ((1 - ε') - ε / 2) :=
            Real.rpow_le_rpow_of_exponent_le hk1_r (by linarith [min_le_left (ε / 2) (1 / 2)])
        _ = (k : ℝ) ^ (1 - ε') * ((k : ℝ) ^ (ε / 2))⁻¹ := by
            rw [sub_eq_add_neg, Real.rpow_add hk_pos, Real.rpow_neg hk_pos.le]
        _ ≤ (k : ℝ) ^ (1 - ε') * (2 : ℝ)⁻¹ := by gcongr
        _ ≤ (k : ℝ) ^ (1 - ε') * ((2 : ℝ) ^ (1 - ε'))⁻¹ := by gcongr
        _ = ((k : ℝ) / 2) ^ (1 - ε') := by
            rw [div_eq_mul_inv, Real.mul_rpow hk_pos.le (by norm_num), Real.inv_rpow (by norm_num)]
    exact h1.trans (Real.rpow_le_rpow (by positivity) hk_sub_ge (by linarith))
  have h_rpow_cmp : (k : ℝ) ^ ((1 - ε) * (k : ℝ) * Real.log (k : ℝ)) ≤
      ((k - 1 : ℕ) : ℝ) ^ ((1 - ε') * (k : ℝ) * Real.log (k : ℝ)) := by
    have hlogk_nn := Real.log_nonneg hk1_r
    rw [show (k : ℝ) ^ ((1 - ε) * (k : ℝ) * Real.log (k : ℝ)) =
        ((k : ℝ) ^ (1 - ε)) ^ ((k : ℝ) * Real.log (k : ℝ)) by
          rw [← Real.rpow_mul hk_pos.le]; congr 1; ring,
      show ((k - 1 : ℕ) : ℝ) ^ ((1 - ε') * (k : ℝ) * Real.log (k : ℝ)) =
        (((k - 1 : ℕ) : ℝ) ^ (1 - ε')) ^ ((k : ℝ) * Real.log (k : ℝ)) by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) h_base (by positivity)
  exact h_rpow_cmp.trans (hvdw.trans hcan_r)

/-- **Canonical van der Waerden lower bound (`o(1)` form)**: there exists `f : ℕ → ℝ` with
`f k → 0` as `k → ∞` such that `canonicalVanDerWaerden k ≥ k ^ ((1 - f k) * k * Real.log k)`
for all positive integers `k ≥ 1`. -/
theorem canonicalVanDerWaerden_ge_rpow_o_one :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
      ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) ^ ((1 - f k) * (k : ℝ) * Real.log (k : ℝ)) ≤ (canonicalVanDerWaerden k : ℝ) := by
  let f : ℕ → ℝ := fun k ↦
    if k < 2 then 0
    else max 0 (1 - Real.log (canonicalVanDerWaerden k : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2))
  refine ⟨f, ?_, fun k hk1 ↦ ?_⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k₀, hk₀⟩ := canonicalVanDerWaerden_ge_rpow_eventually (ε / 2) (by linarith)
    refine ⟨max 2 k₀, fun k hk ↦ ?_⟩
    have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
    have hk_not_lt : ¬ k < 2 := by omega
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlog_bd := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _)
      (hk₀ k ((le_max_right _ _).trans hk))
    rw [Real.log_rpow (by linarith)] at hlog_bd
    have hdenom_pos : 0 < (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by positivity
    have hdiv_ge : 1 - ε / 2 ≤
        Real.log (canonicalVanDerWaerden k : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := by
      rw [le_div_iff₀ hdenom_pos]; linarith [show (1 - ε / 2) * (k : ℝ) * Real.log (k : ℝ) *
        Real.log (k : ℝ) = (1 - ε / 2) * ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) by ring]
    have hfk : f k =
        max 0 (1 - Real.log (canonicalVanDerWaerden k : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) :=
      ite_eq_right hk_not_lt
    rw [Real.dist_eq, sub_zero, hfk, abs_of_nonneg (le_max_left _ _)]
    have hfk_le : max 0 (1 - Real.log (canonicalVanDerWaerden k : ℝ) /
        ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) ≤ ε / 2 := max_le (by linarith) (by linarith)
    linarith
  · by_cases hk2 : k < 2
    · have hk_eq : k = 1 := by omega
      subst hk_eq; simp
    · have hk2_le : 2 ≤ k := by omega
      have hfk : f k = max 0 (1 - Real.log (canonicalVanDerWaerden k : ℝ) /
          ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) := ite_eq_right hk2
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_le
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
      have hH2 := canonicalVanDerWaerden_two ▸ canonicalVanDerWaerden_mono hk2_le
      have hH_pos : (0 : ℝ) < (canonicalVanDerWaerden k : ℝ) :=
        by exact_mod_cast (by omega : 0 < canonicalVanDerWaerden k)
      have hdenom_pos : 0 < (k : ℝ) * (Real.log (k : ℝ)) ^ 2 := by positivity
      have hf_ge : 1 - Real.log (canonicalVanDerWaerden k : ℝ) /
          ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤ f k := hfk ▸ le_max_right 0 _
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 - f k ≤
          Real.log (canonicalVanDerWaerden k : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2))
        hdenom_pos.le
      rw [div_mul_cancel₀ _ hdenom_pos.ne'] at h2
      calc (k : ℝ) ^ ((1 - f k) * (k : ℝ) * Real.log (k : ℝ))
          = Real.exp ((1 - f k) * (k : ℝ) * Real.log (k : ℝ) * Real.log (k : ℝ)) := by
            rw [Real.rpow_def_of_pos hk_pos]; ring_nf
        _ ≤ Real.exp (Real.log (canonicalVanDerWaerden k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (canonicalVanDerWaerden k : ℝ) := Real.exp_log hH_pos

/-- **Resolution of the Erdős–Graham problem on canonical van der Waerden numbers**:
`(canonicalVanDerWaerden k : ℝ) ^ (1 / (k : ℝ)) / (k : ℝ) → ∞` as `k → ∞`. -/
theorem tendsto_canonicalVanDerWaerden_rpow_inv_div_atTop :
    Tendsto (fun k : ℕ ↦ (canonicalVanDerWaerden k : ℝ) ^ (1 / (k : ℝ)) / (k : ℝ))
      atTop atTop := by
  obtain ⟨k₀, hk₀⟩ := canonicalVanDerWaerden_ge_rpow_eventually (1 / 2) (by norm_num)
  have htend_sub : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((1 / 2 : ℝ) * Real.log (k : ℝ) - 1))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let M : ℕ := max 64 (Nat.ceil (max 1 B))
    refine ⟨M, fun k hk ↦ ?_⟩
    have hk64 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left _ _).trans hk
    have hk_ge_B : max 1 B ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    have hlog4 : 4 < Real.log (k : ℝ) := by
      have he4 : Real.exp 4 < 64 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        linarith [pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0),
          show (2.7182818286 : ℝ) ^ 4 < 64 by norm_num]
      have hlg := Real.log_lt_log (Real.exp_pos 4) (lt_of_lt_of_le he4 hk64)
      rwa [Real.log_exp] at hlg
    have hexp_ge1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) - 1 := by linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
    calc B ≤ max 1 B := le_max_right 1 B
      _ ≤ (k : ℝ) := hk_ge_B
      _ = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one (k : ℝ)).symm
      _ ≤ (k : ℝ) ^ ((1 / 2 : ℝ) * Real.log (k : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le hk1 hexp_ge1
  refine tendsto_atTop_mono' atTop ?_ htend_sub
  filter_upwards [eventually_ge_atTop (max k₀ 2)] with k hk
  have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hrpow :=
    Real.rpow_le_rpow (by positivity) (hk₀ k hk0) (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  have hdiv := div_le_div_of_nonneg_right hrpow hk_pos.le
  calc (k : ℝ) ^ ((1 / 2 : ℝ) * Real.log (k : ℝ) - 1)
      = (k : ℝ) ^ ((1 / 2 : ℝ) * Real.log (k : ℝ)) * (k : ℝ) ^ (-1 : ℝ) := by
          rw [sub_eq_add_neg, Real.rpow_add hk_pos]
    _ = ((k : ℝ) ^ ((1 - 1 / 2) * (k : ℝ) * Real.log (k : ℝ))) ^ (1 / (k : ℝ)) / (k : ℝ) := by
          rw [← Real.rpow_mul hk_pos.le, Real.rpow_neg_one, div_eq_mul_inv]
          congr 2; field_simp; ring
    _ ≤ (canonicalVanDerWaerden k : ℝ) ^ (1 / (k : ℝ)) / (k : ℝ) := hdiv

end CanonicalBounds

end Papers.arxiv_2606_02541

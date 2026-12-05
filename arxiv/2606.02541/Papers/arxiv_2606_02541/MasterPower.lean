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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_02541.Basic
public import Papers.arxiv_2606_02541.DenseAPFree

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_02541.AnalyticPrimes
import Papers.arxiv_2606_02541.LocalLemma
import Papers.arxiv_2606_02541.ShiftedProduct

/-!
# Master Power Bound for Multicolor van der Waerden Numbers

This module formalizes the master inductive shifted-product lower bound in Section 5.2 of Jacob Fox
and Zach Hunter, *Three-color van der Waerden numbers grow super-exponentially*
(`arXiv:2606.02541`), proved under standard Lean axioms:

- **Master power bound** (`exists_zmod_kapFreeColoring_masterpower`,
  `lt_vanDerWaerden_of_masterpower`): for sufficiently large `k`, positive integers `r, m, s`
  satisfying `4 * m * s ≤ r ≤ m ^ (k / 2)`, and any natural number `N` satisfying
  `N < (2 * m) ^ (m * k / 3)` and `N < (1 - δ_k(N)) ^ (-s * k / 100)`, there exists `N' ≥ N` with
  a `k`-AP-free `r`-coloring of `ZMod N'`, whence `N < w(k; r)`.

## Main declarations

- `Papers.arxiv_2606_02541.exists_zmod_kapFreeColoring_masterpower`
- `Papers.arxiv_2606_02541.lt_vanDerWaerden_of_masterpower`

## Source correspondence

- `main_5_.tex` (Section 5.2, L597–615):
  - `\label{masterpower}`: `Papers.arxiv_2606_02541.exists_zmod_kapFreeColoring_masterpower` and
    `Papers.arxiv_2606_02541.lt_vanDerWaerden_of_masterpower`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

open Finset

/-! ### 1. Elementary Real and Density Estimates -/

section Helpers

private lemma log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) : Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η :=
    by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)]
  rw [Real.log_rpow hx] at h1; exact (le_div_iff₀ hη).mpr (by linarith)

private lemma exists_const_mul_rpow_lt_rpow {b : ℝ} (hb : 1 < b) (C d : ℝ) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → C * (k : ℝ) ^ d < b ^ (k : ℝ) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb; have hb_pos : 0 < b := lt_trans zero_lt_one hb
  let C' : ℝ := max 1 C; let d' : ℝ := max 0 d
  let M : ℝ := (2 * (Real.log C' + 2 * d' + 1)) / Real.log b
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max 1 (M ^ 2))
  refine ⟨K₀, by exact_mod_cast ((le_max_left 1 (M ^ 2)).trans hK₀.le), fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) :=
    (lt_of_le_of_lt (le_max_left _ _) hK₀).le.trans (by exact_mod_cast hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have hM2_lt : M ^ 2 < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hK₀ (by exact_mod_cast hk))
  have hsqrt_gt : M < (k : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : M ^ 2 < ((k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rwa [← Real.rpow_natCast ((k : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hk_pos.le,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    by_contra hle; push Not at hle
    by_cases hM_nn : 0 ≤ M
    · exact absurd (pow_le_pow_left₀ (Real.rpow_nonneg hk_pos.le _) hle 2) (not_le_of_gt hsq)
    · linarith [Real.rpow_pos_of_pos hk_pos (1 / 2 : ℝ)]
  have hlogk_le : Real.log (k : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
    linarith [log_le_rpow_div hk_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hLHS_le : C * (k : ℝ) ^ d ≤ C' * (k : ℝ) ^ d' := by
    have hkd := Real.rpow_le_rpow_of_exponent_le hk1 (le_max_right 0 d)
    by_cases hC_nn : 0 ≤ C
    · exact mul_le_mul (le_max_right _ _) hkd (Real.rpow_nonneg hk_pos.le _) (by positivity)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC_nn)
        (Real.rpow_nonneg hk_pos.le _)).trans (by positivity)
  have hlog_lt : Real.log (C' * (k : ℝ) ^ d') < Real.log (b ^ (k : ℝ)) := by
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [Real.log_mul hC'_pos.ne' (Real.rpow_pos_of_pos hk_pos _).ne',
      Real.log_rpow hk_pos, Real.log_rpow hb_pos]
    have hk_half_pos : 0 < (k : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
    have hk_half_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    have hdm := mul_le_mul_of_nonneg_left hlogk_le (le_max_left 0 d)
    have h1 := le_mul_of_one_le_right (Real.log_nonneg (le_max_left 1 C)) hk_half_ge1
    have hmul_lt : 2 * (Real.log C' + 2 * d' + 1) < (k : ℝ) ^ (1 / 2 : ℝ) * Real.log b := by
      simpa [M] using (div_lt_iff₀ hlogb).mp hsqrt_gt
    have hk_eq : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hsum_pos : 0 ≤ Real.log C' + 2 * d' + 1 := by
      have := Real.log_nonneg (le_max_left (1 : ℝ) C); have := le_max_left (0 : ℝ) d; linarith
    have hbound2 : (Real.log C' + 2 * d' + 1) * (k : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) * Real.log b :=
      calc (Real.log C' + 2 * d' + 1) * (k : ℝ) ^ (1 / 2 : ℝ)
          ≤ (2 * (Real.log C' + 2 * d' + 1)) * (k : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
        _ < ((k : ℝ) ^ (1 / 2 : ℝ) * Real.log b) * (k : ℝ) ^ (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_right hmul_lt hk_half_pos
        _ = (k : ℝ) * Real.log b := by rw [mul_assoc, mul_comm (Real.log b), ← mul_assoc, hk_eq]
    linarith
  exact lt_of_le_of_lt hLHS_le
    ((Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hb_pos _)).mp hlog_lt)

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

private lemma one_sub_apFreeDensity_pos_of_lt_rpow {k s N : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hN_dens : (N : ℝ) < (1 - apFreeDensity k N) ^ (-((s : ℝ) * (k : ℝ) / 100))) :
    0 < 1 - apFreeDensity k N := by
  refine lt_of_le_of_ne (sub_nonneg.mpr (apFreeDensity_le_one k N)) fun h0 ↦ ?_
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← h0, Real.zero_rpow (neg_ne_zero.mpr (by positivity))] at hN_dens
  linarith [Nat.cast_nonneg (α := ℝ) N]

end Helpers

/-! ### 2. Master Power Bound -/

section MasterPower

private lemma lll_single_coloring_prime {k r p : ℕ} (hk : 24 ≤ k) (hp : p.Prime)
    (hkp : k ≤ p) (hr : 4 ≤ r)
    (hbound : (p : ℝ) ≤ (r : ℝ) ^ (k - 2) / ((Real.exp 1) ^ 2 * (k : ℝ) ^ 3)) :
    ∃ _ : NeZero p, ∃ c : ZMod p → Fin r, IsKAPFreeColoring k c := by
  have : NeZero p := ⟨hp.ne_zero⟩; refine ⟨this, ?_⟩
  have hN_fac : ∀ q : ℕ, q.Prime → q ∣ Fintype.card (ZMod p) → k ≤ q := fun q hq hdvd ↦ by
    rw [ZMod.card] at hdvd; rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hpow_eq : (((1 : ℝ) / ((k : ℝ) * Real.exp 1)) ^ ((1 : ℝ) / (k : ℝ)) *
      (r : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) ^ k = (r : ℝ) ^ (k - 1) / ((k : ℝ) * Real.exp 1) := by
    rw [mul_pow, ← Real.rpow_natCast _ k, ← Real.rpow_natCast _ k,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hr_pos.le,
      one_div_mul_cancel hk_pos.ne', Real.rpow_one,
      show (1 - (1 : ℝ) / (k : ℝ)) * (k : ℝ) = ((k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; field_simp [hk_pos.ne'],
      Real.rpow_natCast]; ring
  have hRHS_eq : 1 / (Real.exp 1 * (k : ℝ) ^ 2 * (r : ℝ)) *
      ((r : ℝ) ^ (k - 1) / ((k : ℝ) * Real.exp 1)) =
      (r : ℝ) ^ (k - 2) / ((Real.exp 1) ^ 2 * (k : ℝ) ^ 3) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    field_simp [hr_pos.ne', hk_pos.ne', (Real.exp_pos 1).ne']; ring
  have hN_bound : (Fintype.card (ZMod p) : ℝ) ≤ 1 / (Real.exp 1 * (k : ℝ) ^ 2 * (r : ℝ)) *
      (((1 : ℝ) / ((k : ℝ) * Real.exp 1)) ^ ((1 : ℝ) / (k : ℝ)) *
        (r : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) ^ k := by
    rw [ZMod.card, hpow_eq, hRHS_eq]; exact hbound
  obtain ⟨c, hc⟩ := abelianGroup_lll_monochromeFree (ZMod p) (by omega) (by omega) hN_fac hN_bound
  exact ⟨c, (isKAPFreeColoring_iff_forall (by omega : 1 ≤ k)).mpr hc⟩

private lemma masterpower_small_m_lll :
    ∃ k₀ : ℕ, 24 ≤ k₀ ∧ ∀ k r N : ℕ, k₀ ≤ k → 8 ≤ r → 1 ≤ N → (N : ℝ) < (6 : ℝ) ^ (k : ℝ) →
      ∃ N' ≥ N, ∃ _ : NeZero N', ∃ c : ZMod N' → Fin r, IsKAPFreeColoring k c := by
  obtain ⟨K₀, _, hK₀⟩ :=
    exists_const_mul_rpow_lt_rpow (b := (4 / 3 : ℝ)) (by norm_num) (128 * (Real.exp 1) ^ 2) 3
  refine ⟨max 24 K₀, le_max_left _ _, fun k r N hk hr hN hN6 ↦ ?_⟩
  have hk24 : 24 ≤ k := (le_max_left _ _).trans hk; let M : ℕ := max N k
  obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega : M ≠ 0)
  have hp_le_real : (p : ℝ) ≤ 2 * (6 : ℝ) ^ (k : ℝ) := by
    have hM_le : (M : ℝ) ≤ (6 : ℝ) ^ (k : ℝ) := by
      rw [Nat.cast_max]; refine max_le hN6.le ?_
      have h6k : k ≤ 6 ^ k :=
        le_trans (Nat.lt_two_pow_self (n := k)).le (Nat.pow_le_pow_left (by norm_num) k)
      simpa [← Real.rpow_natCast] using (by exact_mod_cast h6k : (k : ℝ) ≤ ((6 ^ k : ℕ) : ℝ))
    linarith [show (p : ℝ) ≤ 2 * (M : ℝ) by exact_mod_cast hp2M]
  have h_ratio := hK₀ k ((le_max_right _ _).trans hk)
  rw [show (4 / 3 : ℝ) ^ (k : ℝ) = (8 : ℝ) ^ (k : ℝ) / (6 : ℝ) ^ (k : ℝ) by
    rw [← Real.div_rpow (by norm_num) (by norm_num)]; norm_num,
    lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at h_ratio
  have h_rat : 128 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 3 * (6 : ℝ) ^ (k : ℝ) < (8 : ℝ) ^ (k : ℝ) := by
    simpa [Real.rpow_natCast] using h_ratio
  have h8_pow : (8 : ℝ) ^ (k : ℝ) ≤ 64 * (r : ℝ) ^ (k - 2) := by
    rw [Real.rpow_natCast, show (8 : ℝ) ^ k = (8 : ℝ) ^ (k - 2) * 64 by
      conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add, show (8 : ℝ) ^ 2 = 64 by norm_num]]
    have hr8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hr8 (k - 2)]
  have h_prod_lt :
      2 * (6 : ℝ) ^ (k : ℝ) * ((Real.exp 1) ^ 2 * (k : ℝ) ^ 3) < (r : ℝ) ^ (k - 2) :=
    lt_of_mul_lt_mul_left (a := (64 : ℝ)) (by
      calc (64 : ℝ) * (2 * (6 : ℝ) ^ (k : ℝ) * ((Real.exp 1) ^ 2 * (k : ℝ) ^ 3))
          = 128 * (Real.exp 1) ^ 2 * (k : ℝ) ^ 3 * (6 : ℝ) ^ (k : ℝ) := by ring
        _ < (8 : ℝ) ^ (k : ℝ) := h_rat
        _ ≤ 64 * (r : ℝ) ^ (k - 2) := h8_pow) (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨hNp_nz, c, hc⟩ := lll_single_coloring_prime hk24 hp (le_trans (le_max_right _ _) hMp.le)
    (by omega) (hp_le_real.trans ((le_div_iff₀ (by positivity)).mpr h_prod_lt.le))
  exact ⟨p, le_trans (le_max_left _ _) hMp.le, hNp_nz, c, hc⟩

private lemma const_point_seven_le_lll_factor : (0.7 : ℝ) ≤ (0.1 / Real.exp 1) ^ (0.1 : ℝ) := by
  have hexp_pos : 0 < 0.1 / Real.exp 1 := div_pos (by norm_num) (Real.exp_pos 1)
  refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (Real.rpow_nonneg hexp_pos.le _) ?_
  rw [← Real.rpow_natCast ((0.1 / Real.exp 1) ^ (0.1 : ℝ)) 10, ← Real.rpow_mul hexp_pos.le,
    show (0.1 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 0.1) (Real.exp_pos 1)
    Real.exp_one_lt_d9, show (0.7 : ℝ) ^ (10 : ℕ) ≤ 0.1 / 2.7182818286 by norm_num]

private lemma const_point_six_seven_le_lll_factor :
    (0.67 : ℝ) ≤ (0.125 / Real.exp 1) ^ (0.125 : ℝ) := by
  have hexp_pos : 0 < 0.125 / Real.exp 1 := div_pos (by norm_num) (Real.exp_pos 1)
  refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (Real.rpow_nonneg hexp_pos.le _) ?_
  rw [← Real.rpow_natCast ((0.125 / Real.exp 1) ^ (0.125 : ℝ)) 8, ← Real.rpow_mul hexp_pos.le,
    show (0.125 : ℝ) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 0.125) (Real.exp_pos 1)
    Real.exp_one_lt_d9, show (0.67 : ℝ) ^ (8 : ℕ) ≤ 0.125 / 2.7182818286 by norm_num]

private lemma lll_base_ge_caseA_large_m {m : ℕ} (hm : 30000 ≤ m) {M : ℝ} (hMm : (m : ℝ) ≤ M)
    (hM : 30000 ≤ M) :
    (1.02 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (2 * (m : ℝ)) ^ (1 / 3 + 1 / 500 : ℝ) ≤
      (0.7 : ℝ) * M ^ (0.9 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hm_pow := Real.rpow_le_rpow hm_pos.le hMm (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2m_split : (2 * (m : ℝ)) ^ (1 / 3 + 1 / 500 : ℝ) ≤
      (2 : ℝ) ^ (1 / 3 + 1 / 48 : ℝ) * M ^ (1 / 3 + 1 / 500 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) (by linarith : 2 * (m : ℝ) ≤ 2 * M)
      (by norm_num : (0 : ℝ) ≤ 1 / 3 + 1 / 500)
    rw [Real.mul_rpow (by norm_num) hM_pos.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity))
  have hM_exp : M ^ (1 / 2 : ℝ) * M ^ (1 / 3 + 1 / 500 : ℝ) * M ^ (1 / 16 : ℝ) ≤ M ^ (0.9 : ℝ) := by
    rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hnum : (1.02 : ℝ) * (2 : ℝ) ^ (1 / 3 + 1 / 48 : ℝ) ≤ (0.7 : ℝ) * M ^ (1 / 16 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 48 ≠ 0) (by positivity) ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 48,
      ← Real.rpow_natCast (M ^ _) 48, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hM_pos.le,
      show (1 / 3 + 1 / 48 : ℝ) * ((48 : ℕ) : ℝ) = (17 : ℕ) by norm_num,
      show (1 / 16 : ℝ) * ((48 : ℕ) : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    nlinarith [pow_le_pow_left₀ (by norm_num) hM 3, pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 48,
      show (1.02 : ℝ) ^ 48 * (2 : ℝ) ^ 17 ≤ (0.7 : ℝ) ^ 48 * (30000 : ℝ) ^ 3 by norm_num]
  calc (1.02 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (2 * (m : ℝ)) ^ (1 / 3 + 1 / 500 : ℝ)
      ≤ (1.02 : ℝ) * M ^ (1 / 2 : ℝ) *
          ((2 : ℝ) ^ (1 / 3 + 1 / 48 : ℝ) * M ^ (1 / 3 + 1 / 500 : ℝ)) := by gcongr
    _ = ((1.02 : ℝ) * (2 : ℝ) ^ (1 / 3 + 1 / 48 : ℝ)) *
          (M ^ (1 / 2 : ℝ) * M ^ (1 / 3 + 1 / 500 : ℝ)) := by ring
    _ ≤ ((0.7 : ℝ) * M ^ (1 / 16 : ℝ)) * (M ^ (1 / 2 : ℝ) * M ^ (1 / 3 + 1 / 500 : ℝ)) := by gcongr
    _ = (0.7 : ℝ) * (M ^ (1 / 2 : ℝ) * M ^ (1 / 3 + 1 / 500 : ℝ) * M ^ (1 / 16 : ℝ)) := by ring
    _ ≤ (0.7 : ℝ) * M ^ (0.9 : ℝ) := by gcongr

private lemma lll_base_ge_caseA_large_r {m : ℕ} (hm_lt : m < 30000) {M : ℝ} (hM : 30000 ≤ M) :
    (1.02 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (2 * (m : ℝ)) ^ (1 / 3 : ℝ) ≤
      (0.7 : ℝ) * M ^ (0.9 : ℝ) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hMm : (m : ℝ) ≤ M := (by exact_mod_cast hm_lt.le : (m : ℝ) ≤ 30000).trans hM
  refine le_of_pow_le_pow_left₀ (by norm_num : 30 ≠ 0) (by positivity) ?_
  rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 30,
    ← Real.rpow_natCast ((2 * (m : ℝ)) ^ _) 30, ← Real.rpow_natCast (M ^ _) 30,
    ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (by positivity), ← Real.rpow_mul hM_pos.le,
    show (1 / 2 : ℝ) * ((30 : ℕ) : ℝ) = (15 : ℕ) by norm_num,
    show (1 / 3 : ℝ) * ((30 : ℕ) : ℝ) = (10 : ℕ) by norm_num,
    show (0.9 : ℝ) * ((30 : ℕ) : ℝ) = (27 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  have hM27 : (m : ℝ) ^ 25 * (30000 : ℝ) ^ 2 ≤ M ^ 27 :=
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hMm 25)
      (pow_le_pow_left₀ (by norm_num) hM 2) (by positivity) (by positivity)).trans_eq (by ring)
  have hconst : (1.02 : ℝ) ^ 30 * (2 : ℝ) ^ 10 ≤ (0.7 : ℝ) ^ 30 * (30000 : ℝ) ^ 2 := by norm_num
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 25]

private lemma lll_base_ge_caseB {m : ℕ} (hm : 4 ≤ m) :
    (1.02 : ℝ) * (1.1 : ℝ) * (2 * (m : ℝ)) ^ (1 / 3 : ℝ) ≤ (0.7 : ℝ) * (m : ℝ) ^ (0.9 : ℝ) := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine le_of_pow_le_pow_left₀ (by norm_num : 30 ≠ 0) (by positivity) ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 * (m : ℝ)) ^ _) 30, ← Real.rpow_mul (by positivity),
    show (1 / 3 : ℝ) * ((30 : ℕ) : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  conv_rhs => rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 30,
    ← Real.rpow_mul (Nat.cast_nonneg _), show (0.9 : ℝ) * ((30 : ℕ) : ℝ) = (27 : ℕ) by norm_num,
    Real.rpow_natCast]
  have hm27 : (m : ℝ) ^ 10 * (4 : ℝ) ^ 17 ≤ (m : ℝ) ^ 27 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm4 17)
      (by positivity)).trans_eq (by ring)
  have hconst : ((1.02 : ℝ) * (1.1 : ℝ)) ^ 30 * (2 : ℝ) ^ 10 ≤ (0.7 : ℝ) ^ 30 * (4 : ℝ) ^ 17 := by
    norm_num
  rw [← mul_pow (1.02 : ℝ) 1.1 30]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 10]

private lemma lll_base_ge_caseC {m : ℕ} (hm : 4 ≤ m) :
    (1.02 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (2 * (m : ℝ)) ^ (1 / 3 : ℝ) ≤
      (0.67 : ℝ) * (2 * (m : ℝ)) ^ (1 - 0.125 : ℝ) := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine le_of_pow_le_pow_left₀ (by norm_num : 24 ≠ 0) (by positivity) ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg _),
    show (1 / 2 : ℝ) * ((24 : ℕ) : ℝ) = (12 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.rpow_natCast ((2 * (m : ℝ)) ^ _) 24, ← Real.rpow_mul (by positivity),
    show (1 / 3 : ℝ) * ((24 : ℕ) : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  conv_rhs => rw [mul_pow, ← Real.rpow_natCast ((2 * (m : ℝ)) ^ _) 24,
    ← Real.rpow_mul (by positivity), show (1 - 0.125 : ℝ) * ((24 : ℕ) : ℝ) = (21 : ℕ) by norm_num,
    Real.rpow_natCast, mul_pow]
  have hconst : (1.02 : ℝ) ^ 24 ≤ (0.67 : ℝ) ^ 24 * (2 : ℝ) ^ 13 * (4 : ℝ) := by norm_num
  have hm20_nn : (0 : ℝ) ≤ (m : ℝ) ^ 20 := by positivity
  calc (1.02 : ℝ) ^ 24 * (m : ℝ) ^ 12 * ((2 : ℝ) ^ 8 * (m : ℝ) ^ 8)
      = (1.02 : ℝ) ^ 24 * (2 : ℝ) ^ 8 * (m : ℝ) ^ 20 := by ring
    _ ≤ ((0.67 : ℝ) ^ 24 * (2 : ℝ) ^ 13 * (m : ℝ)) * (2 : ℝ) ^ 8 * (m : ℝ) ^ 20 := by nlinarith
    _ = (0.67 : ℝ) ^ 24 * ((2 : ℝ) ^ 21 * (m : ℝ) ^ 21) := by ring

private lemma masterpower_ri_bounds {m s_add r i : ℕ} (hm : 4 ≤ m) (hs : 1 ≤ s_add)
    (hrms : 4 * m * s_add ≤ r) :
    2 * m * s_add ≤ r - 2 * s_add * (m - i) ∧ r - 2 * s_add * (m - i) ≤ r ∧
      r ≤ 2 * (r - 2 * s_add * (m - i)) ∧ 2 * s_add < r - 2 * s_add * (m - i) := by
  have hsub : 2 * s_add * (m - i) ≤ 2 * m * s_add := by nlinarith [Nat.sub_le m i]
  have hlt : 2 * s_add < 2 * m * s_add := by nlinarith
  have h4 : 2 * m * s_add + 2 * m * s_add = 4 * m * s_add := by ring
  refine ⟨by omega, Nat.sub_le _ _, by omega, by omega⟩

private lemma masterpower_iter {k r m s_add N : ℕ} (hk : 500 ≤ k) (hm : 4 ≤ m)
    (hs_add : 1 ≤ s_add) (hrms : 4 * m * s_add ≤ r) (p : Fin (m + 1) → ℕ)
    (hp_inj : Function.Injective p) (hp_prime : ∀ i : Fin (m + 1), (p i).Prime)
    (hp_lo : ∀ i : Fin (m + 1), (2 * (m : ℝ)) ^ ((k : ℝ) / 3) ≤ (p i : ℝ))
    (hN_up : (N : ℝ) < (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3))
    (δ_lll : ℝ) (hδ0 : 0 < δ_lll) (hδ1 : δ_lll < 1 / 2)
    (hlll : ∀ i : Fin (m + 1),
      let ri := r - 2 * s_add * (m - i.1)
      (p i : ℝ) ≤ 1 / (Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ)) *
        ((δ_lll / Real.exp 1) ^ δ_lll * ((ri : ℝ) / ((2 * s_add : ℕ) : ℝ)) ^ (1 - δ_lll)) ^ k)
    (hprod : ∀ i : Fin (m + 1), i.1 ≠ 0 →
      (∏ j ∈ Finset.range i.1, if hj : j < m + 1 then p ⟨j, hj⟩ else 1) ≤ N →
      let ri := r - 2 * s_add * (m - i.1)
      let ni := ∏ j ∈ Finset.range (i.1 + 1), if hj : j < m + 1 then p ⟨j, hj⟩ else 1
      (ri : ℝ) * (ni : ℝ) ^ 2 <
        ((1 - apFreeDensity k N) ^ s_add) ^ (-(Nat.ceil (δ_lll * (k : ℝ)) : ℝ))) :
    ∃ N' ≥ N, ∃ _ : NeZero N', ∃ c : ZMod N' → Fin r, IsKAPFreeColoring k c := by
  let n : ℕ → ℕ := fun i ↦ ∏ j ∈ Finset.range (i + 1), if hj : j < m + 1 then p ⟨j, hj⟩ else 1
  have hn_pos : ∀ i : ℕ, 0 < n i := fun i ↦ Finset.prod_pos fun j _ ↦ by
    split_ifs with hj <;> [exact (hp_prime ⟨j, hj⟩).pos; exact Nat.one_pos]
  have hn_zero : n 0 = p ⟨0, Nat.succ_pos m⟩ := by simp [n]
  have hn_succ : ∀ (i : ℕ) (hi : i + 1 < m + 1), n (i + 1) = n i * p ⟨i + 1, hi⟩ :=
    fun i hi ↦ by dsimp only [n]; rw [Finset.prod_range_succ, dite_eq_left hi]
  have hm1_gt : N < n (m - 1) := by
    have hrange_eq : n (m - 1) = ∏ j ∈ Finset.range m, if hj : j < m + 1 then p ⟨j, hj⟩ else 1 := by
      dsimp only [n]; rw [show m - 1 + 1 = m by omega]
    have hreal_ge : (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3) ≤ (n (m - 1) : ℝ) := by
      rw [hrange_eq, Nat.cast_prod, show (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3) =
          ∏ _j ∈ Finset.range m, (2 * (m : ℝ)) ^ ((k : ℝ) / 3) by
        rw [Finset.prod_const, Finset.card_range, ← Real.rpow_natCast _ m,
          ← Real.rpow_mul (by positivity)]; congr 1; ring]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hj_lt : j < m + 1 := by have := Finset.mem_range.mp hj; omega
      rw [dite_eq_left hj_lt]; exact hp_lo ⟨j, hj_lt⟩
    exact_mod_cast lt_of_lt_of_le hN_up hreal_ge
  let S : Finset ℕ := (Finset.range m).filter (fun i ↦ N < n i)
  have hS_ne : S.Nonempty :=
    ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm1_gt⟩⟩
  let m' : ℕ := S.min' hS_ne
  have hm'_lt_m : m' < m := Finset.mem_range.mp (Finset.mem_filter.mp (S.min'_mem hS_ne)).1
  have hm'_gt : N < n m' := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hm'_min : ∀ j < m', n j ≤ N := fun j hj ↦ by
    by_contra hgt; push Not at hgt
    exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩))
      (by omega)
  have hk_le_p : ∀ i : Fin (m + 1), k ≤ p i := fun i ↦ by
    have hk_r : (k : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      simpa [← Real.rpow_natCast] using
        (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))
    have h8 : (2 : ℝ) ^ (k : ℝ) = (8 : ℝ) ^ ((k : ℝ) / 3) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
        ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h8m : (8 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * m)
    have hpi_r : (k : ℝ) ≤ (p i : ℝ) := (hk_r.trans_eq h8).trans
      ((Real.rpow_le_rpow (by norm_num) h8m (by positivity)).trans (hp_lo i))
    exact_mod_cast hpi_r
  have hp_fac : ∀ i : Fin (m + 1), [NeZero (p i)] →
      ∀ q : ℕ, q.Prime → q ∣ Fintype.card (ZMod (p i)) → k ≤ q := fun i _ q hq hdvd ↦ by
    rw [ZMod.card] at hdvd
    rw [(Nat.prime_dvd_prime_iff_eq hq (hp_prime i)).mp hdvd]; exact hk_le_p i
  have hstep : ∀ i : ℕ, i ≤ m' →
      ∃ c : ZMod (n i) → Fin (r - 2 * s_add * (m - i)), IsKAPFreeColoring k c := by
    intro i; induction i with
    | zero =>
      intro _; let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      have : NeZero (p i0) := ⟨(hp_prime i0).ne_zero⟩
      obtain ⟨cset, hcset⟩ := abelianGroup_lll_coloring (ZMod (p i0)) (by omega : 1 ≤ 2 * s_add)
        (masterpower_ri_bounds hm hs_add hrms).2.2.2 hδ0 hδ1 (hp_fac i0)
        (by simpa [ZMod.card] using hlll i0)
      let c0 : ZMod (p i0) → Fin (r - 2 * s_add * (m - 0)) := fun x ↦
        (cset x).1.min' (Finset.card_pos.mp (by rw [(cset x).2]; omega))
      have hc0_free : IsKAPFreeColoring k c0 := fun j a d hd ↦ by
        by_contra hmono; push Not at hmono
        have hhall : Finset.univ.filter (fun u : Fin k ↦ j ∈ (cset (a + u.1 • d)).1) =
            Finset.univ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [← hmono u]; exact Finset.min'_mem _ _
        have hle_r : (k : ℝ) ≤
            ((Finset.univ.filter fun u : Fin k ↦ j ∈ (cset (a + u.1 • d)).1).card : ℝ) := by
          exact_mod_cast (by rw [hhall, Finset.card_univ, Fintype.card_fin] :
            k ≤ (Finset.univ.filter fun u : Fin k ↦ j ∈ (cset (a + u.1 • d)).1).card)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        nlinarith [hle_r.trans (hcset a d hd j)]
      let e0 : ZMod (n 0) ≃+ ZMod (p i0) := by rw [hn_zero]
      exact ⟨c0 ∘ e0, (isKAPFreeColoring_comp_addEquiv e0 c0).mpr hc0_free⟩
    | succ i ih =>
      intro hi1; obtain ⟨c_prev, hc_prev⟩ := ih (by omega)
      let i1 : Fin (m + 1) := ⟨i + 1, by omega⟩; let ri := r - 2 * s_add * (m - (i + 1))
      have hr_prev_eq : r - 2 * s_add * (m - i) = ri - 2 * s_add := by
        dsimp only [ri]; rw [show 2 * s_add * (m - i) = 2 * s_add * (m - (i + 1)) + 2 * s_add by
          rw [show m - i = m - (i + 1) + 1 by omega]; ring]; omega
      have : NeZero (n i) := ⟨(hn_pos i).ne'⟩; have : NeZero (p i1) := ⟨(hp_prime i1).ne_zero⟩
      obtain ⟨c₂, hc₂_free, hc₂_dens, _⟩ := exists_coloring_add_colors (s := s_add) (r := ri)
        (by omega : 1 ≤ k) (Fin.cast hr_prev_eq ∘ c_prev)
        (hc_prev.comp_injective (Fin.cast_injective hr_prev_eq))
      obtain ⟨c₁, hc₁⟩ := abelianGroup_lll_coloring (ZMod (p i1)) (by omega : 1 ≤ 2 * s_add)
        (masterpower_ri_bounds hm hs_add hrms).2.2.2 hδ0 hδ1 (hp_fac i1)
        (by simpa [ZMod.card] using hlll i1)
      let k' : ℕ := Nat.ceil (δ_lll * (k : ℝ))
      have hk'_ap : ∀ (a d : ZMod (p i1)) (j : Fin ri), d ≠ 0 →
          ∃ S₁ : Finset (ZMod (p i1)),
            (∀ x ∈ S₁, (∃ u : Fin k, a + u.1 • d = x) ∧ j ∉ (c₁ x).1) ∧ k' ≤ S₁.card := by
        intro a d j hd
        let A := Finset.univ.filter fun u : Fin k ↦ j ∉ (c₁ (a + u.1 • d)).1
        let B := Finset.univ.filter fun u : Fin k ↦ j ∈ (c₁ (a + u.1 • d)).1
        have hsum_nat : A.card + B.card = k := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2),
            show A ∪ B = Finset.univ by ext u; simp only [A, B, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true]; exact (Classical.em _).symm,
            Finset.card_univ, Fintype.card_fin]
        have hA_k' : k' ≤ A.card := Nat.ceil_le.mpr (by
          have : (A.card : ℝ) + (B.card : ℝ) = (k : ℝ) := by exact_mod_cast hsum_nat
          linarith [hc₁ a d hd j])
        refine ⟨A.image (fun u : Fin k ↦ a + u.1 • d), fun x hx ↦ ?_,
          by rwa [Finset.card_image_of_injective _
            (ap_injective_of_no_small_prime_factor (hp_fac i1) a hd)]⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨⟨u, rfl⟩, (Finset.mem_filter.mp hu).2⟩
      let εi : ℝ := (1 - apFreeDensity k (n i)) ^ s_add
      have hni_ge_k : k ≤ n i := (hn_zero ▸ hk_le_p ⟨0, Nat.succ_pos m⟩).trans
        (Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (by omega : 0 + 1 ≤ i + 1))
          fun j _ _ ↦ by split_ifs with hj <;> [exact (hp_prime ⟨j, hj⟩).one_lt.le; exact le_rfl])
      have h1sub_pos := one_sub_apFreeDensity_pos_of_le (by omega : 1 ≤ k) hni_ge_k
      have hεi_pos : 0 < εi := pow_pos h1sub_pos s_add
      have hni_le_N : n i ≤ N := hm'_min i (by omega)
      have h_ant := apFreeDensity_antitone (k := k) (hn_pos i) hni_le_N
      have hεi_le : εi ≤ (1 - apFreeDensity k N) ^ s_add :=
        pow_le_pow_left₀ h1sub_pos.le (by linarith) s_add
      have hdense_compl : 1 - εi ≤
          ((Finset.univ.filter fun y : ZMod (n i) ↦ ri - 2 * s_add ≤ (c₂ y).1).card : ℝ) /
            (Fintype.card (ZMod (n i)) : ℝ) := by
        let F_old := Finset.univ.filter fun y : ZMod (n i) ↦ (c₂ y).1 < ri - 2 * s_add
        let F_new := Finset.univ.filter fun y : ZMod (n i) ↦ ri - 2 * s_add ≤ (c₂ y).1
        have hsum_r : (F_old.card : ℝ) + (F_new.card : ℝ) = (n i : ℝ) := by
          exact_mod_cast (by
            rw [← Finset.card_union_of_disjoint
                (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
              show F_old ∪ F_new = Finset.univ by
                ext y; simp only [F_old, F_new, Finset.mem_union, Finset.mem_filter,
                  Finset.mem_univ, true_and, iff_true]; exact lt_or_ge _ _,
              Finset.card_univ, ZMod.card] : F_old.card + F_new.card = n i)
        have hni_pos_r : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast hn_pos i
        rw [ZMod.card]
        have hdiv1 : (F_old.card : ℝ) / (n i : ℝ) + (F_new.card : ℝ) / (n i : ℝ) = 1 := by
          rw [← add_div, hsum_r, div_self hni_pos_r.ne']
        linarith
      have hni_eq : n (i + 1) = p i1 * n i := by rw [hn_succ i (by omega), mul_comm]
      have hprod_bound : (ri : ℝ) * (Fintype.card (ZMod (p i1) × ZMod (n i)) : ℝ) ^ 2 <
          εi ^ (-(k' : ℝ)) := by
        rw [show (Fintype.card (ZMod (p i1) × ZMod (n i)) : ℝ) = (n (i + 1) : ℝ) by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, hni_eq, Nat.cast_mul]]
        exact lt_of_lt_of_le (hprod i1 (by simp [i1]) (by simpa [i1, n] using hni_le_N))
          (Real.rpow_le_rpow_of_nonpos hεi_pos hεi_le (neg_nonpos.mpr (Nat.cast_nonneg k')))
      obtain ⟨c_prod, hc_prod⟩ := shiftedProduct_setColoring_no_mono_ap_color
        (by omega : 1 ≤ k) hεi_pos c₁ c₂ (fun j a d hd ↦ hc₂_free j a d hd) hk'_ap
        hdense_compl hprod_bound
      have hcop : Nat.Coprime (p i1) (n i) := by
        rw [(hp_prime i1).coprime_iff_not_dvd]; intro hdvd
        obtain ⟨j, hj_mem, hjdvd⟩ : ∃ j ∈ Finset.range (i + 1),
            p i1 ∣ (if hj : j < m + 1 then p ⟨j, hj⟩ else 1) := by
          by_contra hnone; push Not at hnone
          have hcop_prod := Nat.Coprime.prod_right fun j hj ↦
            (hp_prime i1).coprime_iff_not_dvd.mpr (hnone j hj)
          have := Nat.dvd_gcd dvd_rfl hdvd; rw [hcop_prod.gcd_eq_one] at this
          exact (hp_prime i1).not_dvd_one this
        have hj_m : j < m + 1 := by have := Finset.mem_range.mp hj_mem; omega
        rw [dite_eq_left hj_m] at hjdvd
        have hv := congrArg Fin.val (hp_inj ((Nat.prime_dvd_prime_iff_eq (hp_prime i1)
          (hp_prime ⟨j, hj_m⟩)).mp hjdvd))
        have hj_lt := Finset.mem_range.mp hj_mem; dsimp only [i1] at hv; omega
      let e_crt : ZMod (n (i + 1)) ≃+ ZMod (p i1) × ZMod (n i) := by
        rw [hni_eq]; exact (ZMod.chineseRemainder hcop).toAddEquiv
      exact ⟨c_prod ∘ e_crt, (isKAPFreeColoring_comp_addEquiv e_crt c_prod).mpr fun j ↦ hc_prod j⟩
  obtain ⟨cm', hcm'⟩ := hstep m' le_rfl
  have hrm'_le := (masterpower_ri_bounds (i := m') hm hs_add hrms).2.1
  exact ⟨n m', hm'_gt.le, ⟨(hn_pos m').ne'⟩, Fin.castLE hrm'_le ∘ cm',
    hcm'.comp_injective (Fin.castLE_injective hrm'_le)⟩

private lemma masterpower_ri_ni_sq_le_N_pow_six {k r m p₀ pᵢ n_prev ri ni N : ℕ}
    (hk : 500 ≤ k) (hm : 4 ≤ m) (hr : (r : ℝ) ≤ (m : ℝ) ^ ((k : ℝ) / 2))
    (hp₀_lo : (2 * (m : ℝ)) ^ ((k : ℝ) / 3) ≤ (p₀ : ℝ)) (hp₀_le_N : p₀ ≤ N)
    (hn_prev_le : n_prev ≤ N) (hpᵢ_hi : (pᵢ : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 + 1))
    (hri_le : ri ≤ r) (hni_eq : ni = n_prev * pᵢ) :
    (ri : ℝ) * (ni : ℝ) ^ 2 ≤ (N : ℝ) ^ (6 : ℕ) := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_pos : 0 < 2 * (m : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hbase_le_N : (2 * (m : ℝ)) ^ ((k : ℝ) / 3) ≤ (N : ℝ) :=
    hp₀_lo.trans (by exact_mod_cast hp₀_le_N)
  have h2_le_pow : (2 : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3) := by
    have hk500 : (500 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2_p := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (1 : ℝ) ≤ (k : ℝ) / 3)
    rw [Real.rpow_one] at h2_p
    exact h2_p.trans (Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity))
  have hN_pos : 0 < (N : ℝ) := by linarith
  have h2m_le_N : 2 * (m : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / (k : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hbase_le_N (by positivity : 0 ≤ (3 : ℝ) / k)
    rwa [← Real.rpow_mul h2m_pos.le,
      show ((k : ℝ) / 3) * ((3 : ℝ) / (k : ℝ)) = 1 by field_simp [hk_pos.ne'], Real.rpow_one] at h1
  have hpᵢ_le : (pᵢ : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / (k : ℝ)) :=
    (hpᵢ_hi.trans_eq (by rw [Real.rpow_add h2m_pos, Real.rpow_one])).trans
      (mul_le_mul hbase_le_N h2m_le_N (by positivity) hN_pos.le)
  have hni_le : (ni : ℝ) ≤ (N : ℝ) ^ (2 + (3 : ℝ) / (k : ℝ)) := by
    rw [hni_eq, Nat.cast_mul, Real.rpow_add hN_pos, Real.rpow_two,
      show (N : ℝ) ^ 2 * (N : ℝ) ^ ((3 : ℝ) / (k : ℝ)) =
        (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ ((3 : ℝ) / (k : ℝ))) by ring]
    exact mul_le_mul (by exact_mod_cast hn_prev_le) hpᵢ_le (Nat.cast_nonneg _) hN_pos.le
  have hni_sq : (ni : ℝ) ^ 2 ≤ (N : ℝ) ^ (4 + (6 : ℝ) / (k : ℝ)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hni_le 2
    rwa [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le,
      show (2 + (3 : ℝ) / (k : ℝ)) * ((2 : ℕ) : ℝ) = 4 + (6 : ℝ) / (k : ℝ) by ring] at h1
  have hri_r_le : (ri : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    have hm_2m := Real.rpow_le_rpow (by positivity) (by linarith : (m : ℝ) ≤ 2 * (m : ℝ))
      (by positivity : 0 ≤ (k : ℝ) / 2)
    have h2m_eq : (2 * (m : ℝ)) ^ ((k : ℝ) / 2) = ((2 * (m : ℝ)) ^ ((k : ℝ) / 3)) ^ (3 / 2 : ℝ) :=
      by rw [← Real.rpow_mul h2m_pos.le]; congr 1; ring
    exact (by exact_mod_cast hri_le : (ri : ℝ) ≤ (r : ℝ)).trans (hr.trans (hm_2m.trans
      (h2m_eq.trans_le (Real.rpow_le_rpow (by positivity) hbase_le_N (by norm_num)))))
  calc (ri : ℝ) * (ni : ℝ) ^ 2 ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (4 + (6 : ℝ) / (k : ℝ)) :=
        mul_le_mul hri_r_le hni_sq (sq_nonneg _) (by positivity)
    _ = (N : ℝ) ^ (5.5 + (6 : ℝ) / (k : ℝ)) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    _ ≤ (N : ℝ) ^ ((6 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by norm_num)
          (by exact_mod_cast hk : (500 : ℝ) ≤ k)])
    _ = (N : ℝ) ^ (6 : ℕ) := Real.rpow_natCast _ _

private lemma prod_range_zero_le {m : ℕ} {p : Fin (m + 1) → ℕ}
    (hp_prime : ∀ i, (p i).Prime) {i : ℕ} (hi0 : i ≠ 0) :
    p ⟨0, Nat.succ_pos m⟩ ≤ ∏ j ∈ Finset.range i, if hj : j < m + 1 then p ⟨j, hj⟩ else 1 := by
  rw [show p ⟨0, Nat.succ_pos m⟩ =
      ∏ j ∈ Finset.range 1, if hj : j < m + 1 then p ⟨j, hj⟩ else 1 by simp]
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (Nat.pos_of_ne_zero hi0))
    fun j _ _ ↦ by split_ifs with hj <;> [exact (hp_prime ⟨j, hj⟩).one_lt.le; exact le_rfl]

private lemma masterpower_N6_lt_rpow {k s s_add N : ℕ} {δ_lll : ℝ}
    (h1sub_pos : 0 < 1 - apFreeDensity k N) (h1sub_le1 : 1 - apFreeDensity k N ≤ 1)
    (hN_dens : (N : ℝ) < (1 - apFreeDensity k N) ^ (-((s : ℝ) * (k : ℝ) / 100)))
    (hexp : (s_add : ℝ) * -(δ_lll * (k : ℝ)) ≤ -((s : ℝ) * (k : ℝ) / 100) * 6) :
    (N : ℝ) ^ (6 : ℕ) <
      ((1 - apFreeDensity k N) ^ s_add) ^ (-(Nat.ceil (δ_lll * (k : ℝ)) : ℝ)) := by
  have h6' : (N : ℝ) ^ (6 : ℕ) < (1 - apFreeDensity k N) ^ (-((s : ℝ) * (k : ℝ) / 100) * (6 : ℝ)) :=
    by simpa [← Real.rpow_mul h1sub_pos.le, Real.rpow_natCast] using
      Real.rpow_lt_rpow (Nat.cast_nonneg N) hN_dens (by positivity : (0 : ℝ) < ((6 : ℕ) : ℝ))
  have hmono := Real.rpow_le_rpow_of_exponent_ge h1sub_pos h1sub_le1 hexp
  conv_rhs at hmono => rw [Real.rpow_mul h1sub_pos.le, Real.rpow_natCast]
  exact (h6'.trans_le hmono).trans_le (Real.rpow_le_rpow_of_exponent_ge (pow_pos h1sub_pos s_add)
    (pow_le_one₀ h1sub_pos.le h1sub_le1) (by linarith [Nat.le_ceil (δ_lll * (k : ℝ))]))

/-- **Master power bound (`ZMod` coloring form)**: for sufficiently large `k`, positive integers
`r, m, s` satisfying `4 * m * s ≤ r ≤ m ^ (k / 2)`, and any natural number `N` satisfying
`N < (2 * m) ^ (m * k / 3)` and `N < (1 - δ_k(N)) ^ (-s * k / 100)`, there exists `N' ≥ N` and a
`k`-AP-free `r`-coloring of `ZMod N'`. -/
theorem exists_zmod_kapFreeColoring_masterpower :
    ∃ k₀ : ℕ, ∀ k r m s N : ℕ, k₀ ≤ k → 1 ≤ r → 1 ≤ m → 1 ≤ s →
      4 * m * s ≤ r → (r : ℝ) ≤ (m : ℝ) ^ ((k : ℝ) / 2) →
      (N : ℝ) < (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3) →
      (N : ℝ) < (1 - apFreeDensity k N) ^ (-((s : ℝ) * (k : ℝ) / 100)) →
      ∃ N' ≥ N, ∃ _ : NeZero N', ∃ c : ZMod N' → Fin r, IsKAPFreeColoring k c := by
  obtain ⟨k₀_pr, hk₀_pr⟩ := exists_k0_primes_for_masterpower
  obtain ⟨k₀_sm, _, hk₀_sm⟩ := masterpower_small_m_lll
  obtain ⟨k₀_e1, _, hk₀_e1⟩ := exists_const_mul_rpow_lt_rpow (b := (1.02 : ℝ)) (by norm_num)
    (Real.exp 1) 2
  obtain ⟨k₀_e2, _, hk₀_e2⟩ := exists_const_mul_rpow_lt_rpow (b := (1.02 : ℝ)) (by norm_num)
    (60000 * Real.exp 1) 2
  obtain ⟨k₀_s, _, hk₀_s⟩ := exists_const_mul_rpow_lt_rpow (b := (1.1 : ℝ)) (by norm_num)
    (120000000 : ℝ) 0
  refine ⟨max 500 (max k₀_pr (max k₀_sm (max k₀_e1 (max k₀_e2 k₀_s)))),
    fun k r m s N hk hr1 hm1 hs1 hrms hr_up hN_up hN_dens ↦ ?_⟩
  have hk500 : 500 ≤ k := (le_max_left _ _).trans hk
  by_cases hm1_eq : m = 1
  · subst hm1_eq
    linarith [show (r : ℝ) ≤ 1 by simpa using hr_up,
      show (4 : ℝ) ≤ (r : ℝ) by exact_mod_cast (by nlinarith : 4 ≤ r)]
  · rcases Nat.eq_zero_or_pos N with rfl | hN1
    · have hm_ge2 : 2 ≤ m := by omega
      have h1_lt6 : ((1 : ℕ) : ℝ) < (6 : ℝ) ^ (k : ℝ) := by
        rw [Nat.cast_one]
        exact Real.one_lt_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < k))
      obtain ⟨N', _, hN'_nz, c, hc⟩ := hk₀_sm k r 1
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk)
        (by nlinarith) le_rfl h1_lt6
      exact ⟨N', Nat.zero_le N', hN'_nz, c, hc⟩
    · by_cases hm23 : m ≤ 3
      · have hm_ge2 : 2 ≤ m := by omega
        have h6_ge : (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3) ≤ (6 : ℝ) ^ (k : ℝ) :=
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : 2 * m ≤ 6))
            (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (m : ℝ) ≤ 3 := by exact_mod_cast hm23
              have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith))
        exact hk₀_sm k r N
          (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk)
          (by nlinarith) hN1 (lt_of_lt_of_le hN_up h6_ge)
      · have hm4 : 4 ≤ m := by omega
        obtain ⟨p, hp_inj, hp_spec⟩ := hk₀_pr k
          (((le_max_left _ _).trans (le_max_right _ _)).trans hk) m hm1
        have hp_prime : ∀ i, (p i).Prime := fun i ↦ (hp_spec i).1
        have hp_lo : ∀ i, (2 * (m : ℝ)) ^ ((k : ℝ) / 3) ≤ (p i : ℝ) := fun i ↦ (hp_spec i).2.1
        have hp_hi : ∀ i, (p i : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 + 1) := fun i ↦ (hp_spec i).2.2
        have h1sub_pos := one_sub_apFreeDensity_pos_of_lt_rpow (by omega : 1 ≤ k) hs1 hN_dens
        have h1sub_le1 : 1 - apFreeDensity k N ≤ 1 := by linarith [apFreeDensity_nonneg k N]
        have he1 : Real.exp 1 * (k : ℝ) ^ 2 < (1.02 : ℝ) ^ (k : ℝ) := by
          simpa [Real.rpow_two] using hk₀_e1 k (((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _)))).trans hk)
        have he2 : 60000 * Real.exp 1 * (k : ℝ) ^ 2 < (1.02 : ℝ) ^ (k : ℝ) := by
          simpa [Real.rpow_two] using hk₀_e2 k (((le_max_left _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hk)
        have hprod_wrap : ∀ s_add : ℕ, ∀ δ_lll : ℝ,
            ((s_add : ℝ) * -(δ_lll * (k : ℝ)) ≤ -((s : ℝ) * (k : ℝ) / 100) * 6) →
            ∀ i : Fin (m + 1), i.1 ≠ 0 →
              (∏ j ∈ Finset.range i.1, if hj : j < m + 1 then p ⟨j, hj⟩ else 1) ≤ N →
              let ri := r - 2 * s_add * (m - i.1)
              let ni := ∏ j ∈ Finset.range (i.1 + 1), if hj : j < m + 1 then p ⟨j, hj⟩ else 1
              (ri : ℝ) * (ni : ℝ) ^ 2 <
                ((1 - apFreeDensity k N) ^ s_add) ^ (-(Nat.ceil (δ_lll * (k : ℝ)) : ℝ)) := by
          intro s_add δ_lll hexp i hi0 hprev_le ri ni
          have hp₀_le_prev := prod_range_zero_le hp_prime hi0
          have hni_eq : ni = (∏ j ∈ Finset.range i.1, if hj : j < m + 1 then p ⟨j, hj⟩ else 1) *
              p i := by dsimp only [ni]; rw [Finset.prod_range_succ, dite_eq_left i.2]
          exact lt_of_le_of_lt (masterpower_ri_ni_sq_le_N_pow_six hk500 hm4 hr_up
              (hp_lo ⟨0, Nat.succ_pos m⟩) (hp₀_le_prev.trans hprev_le) hprev_le (hp_hi i)
              (Nat.sub_le _ _) hni_eq)
            (masterpower_N6_lt_rpow h1sub_pos h1sub_le1 hN_dens hexp)
        have hexp_std : (s : ℝ) * -(0.1 * (k : ℝ)) ≤ -((s : ℝ) * (k : ℝ) / 100) * 6 := by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; nlinarith
        have hlll_pack_smallm : ∀ (s_add : ℕ) (hs_add : 1 ≤ s_add) (hrms_a : 4 * m * s_add ≤ r)
            (i : Fin (m + 1)) (A_base B_base : ℝ), 0 ≤ A_base →
            (Real.exp 1 * (k : ℝ) ^ 2 * (2 * (m : ℝ)) ≤ (1.02 : ℝ) ^ (k : ℝ)) →
            (∀ ri : ℕ, ri ≤ r → (ri : ℝ) ≤ A_base ^ k) →
            ((1.02 : ℝ) * A_base * (2 * (m : ℝ)) ^ (1 / 3 : ℝ) ≤ B_base) →
            let ri := r - 2 * s_add * (m - i.1)
            (p i : ℝ) ≤ 1 / (Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ)) * B_base ^ k := by
          intro s_add hs_add hrms_a i A_base B_base hA_nn he2_m hri_bound hbase_le ri
          have hri_pos : 0 < ri := by
            have := (masterpower_ri_bounds (i := i.1) hm4 hs_add hrms_a).2.2.2; omega
          have hprod_le : Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ) * (p i : ℝ) ≤
              ((1.02 : ℝ) * A_base * (2 * (m : ℝ)) ^ (1 / 3 : ℝ)) ^ k := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (1.02 : ℝ) k,
              ← Real.rpow_natCast ((2 * (m : ℝ)) ^ _) k, ← Real.rpow_mul (by positivity),
              show (1 / 3 : ℝ) * (k : ℝ) = (k : ℝ) / 3 by ring]
            have hp_eq : (p i : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3) * (2 * (m : ℝ)) := by
              simpa [Real.rpow_add (by positivity : 0 < 2 * (m : ℝ)), Real.rpow_one] using hp_hi i
            calc Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ) * (p i : ℝ)
                ≤ (Real.exp 1 * (k : ℝ) ^ 2 * (2 * (m : ℝ))) * (ri : ℝ) *
                    (2 * (m : ℝ)) ^ ((k : ℝ) / 3) := by
                  have := mul_le_mul_of_nonneg_left hp_eq (by positivity :
                    0 ≤ Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ)); linarith
              _ ≤ (1.02 : ℝ) ^ (k : ℝ) * A_base ^ k * (2 * (m : ℝ)) ^ ((k : ℝ) / 3) := by
                  have := hri_bound ri (Nat.sub_le _ _); gcongr
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          exact (by ring : (p i : ℝ) * (Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ)) =
            Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ) * (p i : ℝ)).symm ▸
              hprod_le.trans (pow_le_pow_left₀ (by positivity) hbase_le k)
        by_cases hm30 : 30000 ≤ m
        · refine masterpower_iter hk500 hm4 hs1 hrms p hp_inj hp_prime hp_lo hN_up
            (0.1 : ℝ) (by norm_num) (by norm_num) ?_ (hprod_wrap s 0.1 hexp_std)
          intro i; let ri := r - 2 * s * (m - i.1); let M : ℝ := (ri : ℝ) / ((2 * s : ℕ) : ℝ)
          have hri_pos : 0 < ri := by
            have := (masterpower_ri_bounds (i := i.1) hm4 hs1 hrms).2.2.2; dsimp only [ri]; omega
          have hMm : (m : ℝ) ≤ M := by
            dsimp only [M]; rw [le_div_iff₀ (by positivity)]
            have : ((2 * m * s : ℕ) : ℝ) ≤ (ri : ℝ) :=
              by exact_mod_cast (masterpower_ri_bounds (i := i.1) hm4 hs1 hrms).1
            push_cast at this ⊢; linarith
          have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
          have hp_split : (p i : ℝ) ≤ (2 * (m : ℝ)) ^ ((k : ℝ) / 3 + (k : ℝ) / 500) := by
            refine (hp_hi i).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
            have : 1 ≤ (k : ℝ) / 500 := (one_le_div (by norm_num)).mpr (by exact_mod_cast hk500)
            linarith
          have hprod_le : Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ) * (p i : ℝ) ≤
              ((1.02 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) *
                (2 * (m : ℝ)) ^ (1 / 3 + 1 / 500 : ℝ)) ^ k := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (1.02 : ℝ) k,
              ← Real.rpow_natCast ((m : ℝ) ^ _) k, ← Real.rpow_natCast ((2 * (m : ℝ)) ^ _) k,
              ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul (by positivity),
              show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring,
              show (1 / 3 + 1 / 500 : ℝ) * (k : ℝ) = (k : ℝ) / 3 + (k : ℝ) / 500 by ring]
            exact mul_le_mul (mul_le_mul he1.le (le_trans (by exact_mod_cast Nat.sub_le _ _) hr_up)
              (Nat.cast_nonneg _) (by positivity)) hp_split (Nat.cast_nonneg _) (by positivity)
          have hbase_le :
              (1.02 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (2 * (m : ℝ)) ^ (1 / 3 + 1 / 500 : ℝ) ≤
                (0.1 / Real.exp 1) ^ (0.1 : ℝ) * M ^ (1 - 0.1 : ℝ) := by
            rw [show (1 - 0.1 : ℝ) = 0.9 by norm_num]
            exact (lll_base_ge_caseA_large_m hm30 hMm (le_trans (by exact_mod_cast hm30) hMm)).trans
              (mul_le_mul_of_nonneg_right const_point_seven_le_lll_factor (by positivity))
          dsimp only; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          exact (by ring : (p i : ℝ) * (Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ)) =
            Real.exp 1 * (k : ℝ) ^ 2 * (ri : ℝ) * (p i : ℝ)).symm ▸
              hprod_le.trans (pow_le_pow_left₀ (by positivity) hbase_le k)
        · have hm_lt30 : m < 30000 := by omega
          have he2_m : Real.exp 1 * (k : ℝ) ^ 2 * (2 * (m : ℝ)) ≤ (1.02 : ℝ) ^ (k : ℝ) := by
            have hm_r : 2 * (m : ℝ) ≤ 60000 := by exact_mod_cast (by omega : 2 * m ≤ 60000)
            linarith [mul_le_mul_of_nonneg_left hm_r (by positivity : 0 ≤ Real.exp 1 * (k : ℝ) ^ 2)]
          have hri_m_pow : ∀ ri : ℕ, ri ≤ r → (ri : ℝ) ≤ ((m : ℝ) ^ (1 / 2 : ℝ)) ^ k :=
            fun ri hri ↦ by
              rw [← Real.rpow_natCast ((m : ℝ) ^ _) k, ← Real.rpow_mul (Nat.cast_nonneg _),
                show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring]
              exact (by exact_mod_cast hri : (ri : ℝ) ≤ (r : ℝ)).trans hr_up
          by_cases hr120 : 120000 * s ≤ r
          · refine masterpower_iter hk500 hm4 hs1 hrms p hp_inj hp_prime hp_lo hN_up
              (0.1 : ℝ) (by norm_num) (by norm_num) ?_ (hprod_wrap s 0.1 hexp_std)
            intro i; let ri := r - 2 * s * (m - i.1); let M : ℝ := (ri : ℝ) / ((2 * s : ℕ) : ℝ)
            have hM30 : (30000 : ℝ) ≤ M := by
              dsimp only [M]; rw [le_div_iff₀ (by positivity)]
              have h3 : ((60000 * s : ℕ) : ℝ) ≤ (ri : ℝ) := by
                have := (masterpower_ri_bounds (i := i.1) hm4 hs1 hrms).2.2.1
                exact_mod_cast (by omega : 60000 * s ≤ ri)
              push_cast at h3 ⊢; linarith
            refine hlll_pack_smallm s hs1 hrms i ((m : ℝ) ^ (1 / 2 : ℝ))
              ((0.1 / Real.exp 1) ^ (0.1 : ℝ) * M ^ (1 - 0.1 : ℝ)) (by positivity) he2_m
              hri_m_pow ?_
            rw [show (1 - 0.1 : ℝ) = 0.9 by norm_num]
            exact (lll_base_ge_caseA_large_r hm_lt30 hM30).trans
              (mul_le_mul_of_nonneg_right const_point_seven_le_lll_factor (by positivity))
          · push Not at hr120
            by_cases hr_small : (r : ℝ) ≤ (1.1 : ℝ) ^ (k : ℝ)
            · refine masterpower_iter hk500 hm4 hs1 hrms p hp_inj hp_prime hp_lo hN_up
                (0.1 : ℝ) (by norm_num) (by norm_num) ?_ (hprod_wrap s 0.1 hexp_std)
              intro i; let ri := r - 2 * s * (m - i.1); let M : ℝ := (ri : ℝ) / ((2 * s : ℕ) : ℝ)
              have hMm : (m : ℝ) ≤ M := by
                dsimp only [M]; rw [le_div_iff₀ (by positivity)]
                have : ((2 * m * s : ℕ) : ℝ) ≤ (ri : ℝ) :=
                  by exact_mod_cast (masterpower_ri_bounds (i := i.1) hm4 hs1 hrms).1
                push_cast at this ⊢; linarith
              refine hlll_pack_smallm s hs1 hrms i (1.1 : ℝ)
                ((0.1 / Real.exp 1) ^ (0.1 : ℝ) * M ^ (1 - 0.1 : ℝ)) (by norm_num) he2_m
                (fun ri hri ↦ by
                  rw [← Real.rpow_natCast (1.1 : ℝ) k]
                  exact (by exact_mod_cast hri : (ri : ℝ) ≤ (r : ℝ)).trans hr_small) ?_
              rw [show (1 - 0.1 : ℝ) = 0.9 by norm_num]
              exact (lll_base_ge_caseB hm4).trans (mul_le_mul const_point_seven_le_lll_factor
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hMm (by norm_num))
                (by positivity) (by positivity))
            · push Not at hr_small
              have hs_gt1000 : 1000 < s := by
                have h1 : (120000000 : ℝ) < (1.1 : ℝ) ^ (k : ℝ) := by
                  have h_s : k₀_s ≤ k := by omega
                  simpa using hk₀_s k h_s
                have h2 : (120000000 : ℝ) < ((120000 * s : ℕ) : ℝ) :=
                  lt_trans (h1.trans hr_small) (by exact_mod_cast hr120)
                push_cast at h2; exact_mod_cast (by linarith : (1000 : ℝ) < (s : ℝ))
              let s_add : ℕ := s / 2; have hs_add1 : 1 ≤ s_add := by dsimp only [s_add]; omega
              have hrms_half : 4 * m * s_add ≤ r :=
                le_trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) hrms
              have hs_add_ge : 0.499 * (s : ℝ) ≤ (s_add : ℝ) := by
                have h2 : ((s - 1 : ℕ) : ℝ) ≤ ((2 * s_add : ℕ) : ℝ) :=
                  by exact_mod_cast (by dsimp only [s_add]; omega : s - 1 ≤ 2 * s_add)
                rw [Nat.cast_sub hs1, Nat.cast_one] at h2; push_cast at h2
                have hs_r : (1000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_gt1000.le
                linarith
              have hexp_half :
                  (s_add : ℝ) * -(0.125 * (k : ℝ)) ≤ -((s : ℝ) * (k : ℝ) / 100) * 6 := by
                have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
              refine masterpower_iter hk500 hm4 hs_add1 hrms_half p hp_inj hp_prime hp_lo hN_up
                (0.125 : ℝ) (by norm_num) (by norm_num) ?_ (hprod_wrap s_add 0.125 hexp_half)
              intro i; let ri := r - 2 * s_add * (m - i.1)
              let M : ℝ := (ri : ℝ) / ((2 * s_add : ℕ) : ℝ)
              have hM_ge_2m : 2 * (m : ℝ) ≤ M := by
                dsimp only [M]; rw [le_div_iff₀ (by positivity)]
                have h2s : 2 * s_add ≤ s := by dsimp only [s_add]; omega
                have hsub : 2 * s_add * (m - i.1) ≤ 2 * m * s_add := by nlinarith [Nat.sub_le m i.1]
                have hle_sum : 4 * m * s_add + 2 * s_add * (m - i.1) ≤ 4 * m * s := by nlinarith
                have h1 : 4 * m * s_add ≤ ri := by dsimp only [ri]; omega
                rw [show 2 * (m : ℝ) * ((2 * s_add : ℕ) : ℝ) = ((4 * m * s_add : ℕ) : ℝ) by
                  push_cast; ring]; exact_mod_cast h1
              refine hlll_pack_smallm s_add hs_add1 hrms_half i ((m : ℝ) ^ (1 / 2 : ℝ))
                ((0.125 / Real.exp 1) ^ (0.125 : ℝ) * M ^ (1 - 0.125 : ℝ)) (by positivity)
                he2_m hri_m_pow ?_
              exact (lll_base_ge_caseC hm4).trans (mul_le_mul const_point_six_seven_le_lll_factor
                (Real.rpow_le_rpow (by positivity) hM_ge_2m (by norm_num))
                (by positivity) (by positivity))

/-- **Master power bound (`Nat.vanDerWaerden` form)**: for sufficiently large `k`, positive integers
`r, m, s` satisfying `4 * m * s ≤ r ≤ m ^ (k / 2)`, and any natural number `N` satisfying
`N < (2 * m) ^ (m * k / 3)` and `N < (1 - δ_k(N)) ^ (-s * k / 100)`, we have
`N < Nat.vanDerWaerden r k`. -/
theorem lt_vanDerWaerden_of_masterpower :
    ∃ k₀ : ℕ, ∀ k r m s N : ℕ, k₀ ≤ k → 1 ≤ r → 1 ≤ m → 1 ≤ s →
      4 * m * s ≤ r → (r : ℝ) ≤ (m : ℝ) ^ ((k : ℝ) / 2) →
      (N : ℝ) < (2 * (m : ℝ)) ^ ((m : ℝ) * (k : ℝ) / 3) →
      (N : ℝ) < (1 - apFreeDensity k N) ^ (-((s : ℝ) * (k : ℝ) / 100)) →
      N < Nat.vanDerWaerden r k := by
  obtain ⟨k₀, hk₀⟩ := exists_zmod_kapFreeColoring_masterpower
  refine ⟨max 2 k₀, fun k r m s N hk hr hm hs hrms hr_up hN_up hN_dens ↦ ?_⟩
  obtain ⟨N', hNN', _, c, hc⟩ :=
    hk₀ k r m s N ((le_max_right _ _).trans hk) hr hm hs hrms hr_up hN_up hN_dens
  exact lt_of_le_of_lt hNN'
    (lt_vanDerWaerden_of_isKAPFreeColoring_zmod ((le_max_left _ _).trans hk) hc)

end MasterPower

end Papers.arxiv_2606_02541

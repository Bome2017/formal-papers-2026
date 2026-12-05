/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cortild, Mathias Staudigl, Juan
   Peypouquet, Coralia Cartis, "Stochastic Nonconvex Bilevel Optimization: Improved Rates
   Without Rare-Visit Assumption", arXiv:2609.06580 (v1), https://arxiv.org/abs/2609.06580v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06580.Descent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Series Bounds, Power-Schedule Scaling, and Horizon-Dependent Convergence Rates

Formalization of the discrete partial-sum bounds, per-step power-schedule error scaling, and
Part 1 (Horizon-Dependent) of Corollary 3.1 for Stochastic Dynamic Barrier
Gradient Descent (SDBGD). Part 2 (Anytime) is formalized in
`Papers.arxiv_2609_06580.AnytimeRates`.

1. **Discrete `p`-series partial-sum bounds**: explicit upper and lower bounds on
   `\sum_{k=0}^{K-1} (k + 1)^p` for `p ∈ (-1, 0)`, `p = -1`, and `p < -1`, using the mean value
   theorem on `t ↦ t ^ (p + 1)` and `ProbabilityTheory.sum_inv_succ_le_one_add_log`.
2. **Power-schedule per-step scaling bounds**: uniform bounds on `\tau_k`, `C_{f,k}`, `C_{g,k}`,
   and `R_k` along power schedules `\eta_k \propto t^{-a}`, `\beta_k \propto \eta_k^{-3} t^{-1}`,
   `\rho_k \propto \eta_k^{-2} t^{-2}`, `B_{f,k} \ge c_{B_f} \eta_k^4 t^2`, and
   `B_{g,k} \ge c_{B_g} \eta_k^6 t^4`.
3. **Horizon-dependent rates (`\label{coro:rates}`, Part 1)**: explicit non-asymptotic bounds and
   `O(K^{2a - 1})` / `O(K^{-2a})` rates for `a ∈ (0, 1/3)` and `K ≥ 1`.

## Main declarations

- `Papers.arxiv_2609_06580.sum_rpow_ge_of_neg_one_lt_nonpos`:
  `\sum_{k=0}^{K-1} (k + 1)^p \ge K^{p + 1}` for `-1 < p ≤ 0`.
- `Papers.arxiv_2609_06580.sum_rpow_le_of_lt_neg_one`:
  `\sum_{k=0}^{K-1} (k + 1)^p \le 1 + (-1 - p)^{-1}` for `p < -1`.
- `Papers.arxiv_2609_06580.horizonDependent_rates`: explicit non-asymptotic bounds for Part 1
  of `\label{coro:rates}`.
- `Papers.arxiv_2609_06580.horizonDependent_isBigO`: `Asymptotics.IsBigO` rate statement for
  Part 1 of `\label{coro:rates}`.

## Source correspondence

From `arXiv:2609.06580v1`:

- `S3_Algorithm.tex`: `\label{coro:rates}`, Part 1 (`horizonDependent_rates`,
  `horizonDependent_isBigO`).
- `SA_Proofs.tex`: `\label{app:proof_coro_rates}` (horizon-dependent schedule analysis).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2609_06580

/-! ### Discrete `p`-series partial-sum bounds -/

section DiscreteSeries

/-- For `-1 < p ≤ 0` and `K : ℕ`, `(K : ℝ) ^ (p + 1) ≤ ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ p`. -/
theorem sum_rpow_ge_of_neg_one_lt_nonpos {p : ℝ} (hp1 : -1 < p) (hp0 : p ≤ 0) (K : ℕ) :
    (K : ℝ) ^ (p + 1) ≤ ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ p := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hsum :
        ∑ _ ∈ Finset.range K, (K : ℝ) ^ p ≤ ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ p :=
      Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hk)) hp0
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have heq : (K : ℝ) * (K : ℝ) ^ p = (K : ℝ) ^ (p + 1) := by
      rw [mul_comm, Real.rpow_add hK_pos, Real.rpow_one]
    linarith

private lemma rpow_succ_le_integral_step {p : ℝ} (hp : p < -1) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ p ≤
      (((k : ℝ) ^ (p + 1) - ((k : ℝ) + 1) ^ (p + 1)) / (-1 - p)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hden_pos : 0 < -1 - p := by linarith
  have hdiff : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (p + 1)) ((p + 1) * x ^ p) x := fun x hx ↦ by
    have hx_pos : 0 < x := hk_pos.trans_le hx.1
    simpa only [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hx_pos.ne')
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (p + 1))
    (fun t : ℝ ↦ (p + 1) * t ^ p) (by linarith : (k : ℝ) < (k : ℝ) + 1)
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdiff x ⟨hx.1.le, hx.2.le⟩)
  have hslope : ((k : ℝ) + 1) ^ (p + 1) - (k : ℝ) ^ (p + 1) = (p + 1) * c ^ p := by
    rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, div_one] at hmv
    exact hmv.symm
  have hrpow_le : ((k : ℝ) + 1) ^ p ≤ c ^ p :=
    Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith)
  rw [le_div_iff₀ hden_pos, show (k : ℝ) ^ (p + 1) - ((k : ℝ) + 1) ^ (p + 1) = (-1 - p) * c ^ p by
    linarith]
  nlinarith

/-- For `p < -1` and `K : ℕ`,
`∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ p ≤ 1 + (-1 - p)⁻¹`. -/
theorem sum_rpow_le_of_lt_neg_one {p : ℝ} (hp : p < -1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ p ≤ 1 + (-1 - p)⁻¹ := by
  have hden_pos : 0 < -1 - p := by linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · have haux : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p ≤
          1 + (1 - (n : ℝ) ^ (p + 1)) / (-1 - p) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_range_succ]
        have hstep := rpow_succ_le_integral_step hp hk
        have hadd : (1 - (k : ℝ) ^ (p + 1)) / (-1 - p) +
            ((k : ℝ) ^ (p + 1) - ((k : ℝ) + 1) ^ (p + 1)) / (-1 - p) =
            (1 - ((k : ℝ) + 1) ^ (p + 1)) / (-1 - p) := by
          rw [← add_div]; ring
        push_cast
        linarith
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) ^ (p + 1) := Real.rpow_nonneg (Nat.cast_nonneg K) _
    have hle := haux K hK
    have hdiv : (1 - (K : ℝ) ^ (p + 1)) / (-1 - p) ≤ 1 / (-1 - p) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    rw [one_div] at hdiv
    linarith

private lemma real_rpow_eq_inv_of_neg_one {t : ℝ} (ht : 0 < t) :
    t ^ (-1 : ℝ) = t⁻¹ := by
  rw [Real.rpow_neg ht.le, Real.rpow_one]

private lemma rpow_mul_rpow_add {t p q : ℝ} (ht : 0 < t) :
    t ^ p * t ^ q = t ^ (p + q) :=
  (Real.rpow_add ht p q).symm

private lemma rpow_div_rpow_sub {t p q : ℝ} (ht : 0 < t) :
    t ^ p / t ^ q = t ^ (p - q) :=
  (Real.rpow_sub ht p q).symm

end DiscreteSeries

/-! ### Per-step error scaling along power schedules -/

section ScheduleBounds

/-- Constant coefficient in the `tau_k^2` scaling bound for power schedules. -/
def powerTauSqConst (Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ) : ℝ :=
  2 * σfSq / (cBf * cη ^ 4) +
    (9 * σgSq * cβ ^ 2 / (cBg * cη ^ 12) + 16 * σgSq * Gf ^ 2 / (cBg * cρ * cη ^ 4))

/-- Definitional formula for `Papers.arxiv_2609_06580.powerTauSqConst`. -/
theorem powerTauSqConst_def (Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ) :
    powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg =
      2 * σfSq / (cBf * cη ^ 4) +
        (9 * σgSq * cβ ^ 2 / (cBg * cη ^ 12) + 16 * σgSq * Gf ^ 2 / (cBg * cρ * cη ^ 4)) :=
  rfl

/-- Constant coefficient in the `C_{f,k}` scaling bound for power schedules. -/
def powerCfConst (Lf Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ) : ℝ :=
  let cτ := powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg
  Gf * Real.sqrt cτ + Lf * cη * cτ

/-- Definitional formula for `Papers.arxiv_2609_06580.powerCfConst`. -/
theorem powerCfConst_def (Lf Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ) :
    powerCfConst Lf Gf σfSq σgSq cη cβ cρ cBf cBg =
      Gf * Real.sqrt (powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg) +
        Lf * cη * powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg :=
  rfl

/-- Constant coefficient in the `C_{g,k}` scaling bound for power schedules. -/
def powerCgConst (Lg Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ) : ℝ :=
  let cτ := powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg
  cβ * cρ / cη ^ 5 + Gf / 2 * Real.sqrt (cρ / cη ^ 2) +
    cτ * cη ^ 3 / (2 * cβ) + Lg * cη * cτ

/-- Definitional formula for `Papers.arxiv_2609_06580.powerCgConst`. -/
theorem powerCgConst_def (Lg Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ) :
    powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg =
      cβ * cρ / cη ^ 5 + Gf / 2 * Real.sqrt (cρ / cη ^ 2) +
        powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg * cη ^ 3 / (2 * cβ) +
        Lg * cη * powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg :=
  rfl

/-- Constant coefficient in the `R_k` scaling bound for power schedules. -/
def powerRConst (Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ) : ℝ :=
  let cCf := powerCfConst Lf Gf σfSq σgSq cη cβ cρ cBf cBg
  let cCg := powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  4 * cCf + 8 * cCg + cCg / (Lg * cη) + 8 * Lg * cβ * Gf ^ 2 / cη ^ 2

/-- Definitional formula for `Papers.arxiv_2609_06580.powerRConst`. -/
theorem powerRConst_def (Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ) :
    powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg =
      4 * powerCfConst Lf Gf σfSq σgSq cη cβ cρ cBf cBg +
        8 * powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg +
        powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg / (Lg * cη) +
        8 * Lg * cβ * Gf ^ 2 / cη ^ 2 :=
  rfl

/-- Nonnegativity of all power-schedule scaling constants. -/
theorem powerConsts_nonneg {Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg : ℝ}
    (hLf : 0 < Lf) (hLg : 0 < Lg) (hGf : 0 < Gf) (hσf : 0 ≤ σfSq) (hσg : 0 ≤ σgSq)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg) :
    0 ≤ powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg ∧
      0 ≤ powerCfConst Lf Gf σfSq σgSq cη cβ cρ cBf cBg ∧
      0 ≤ powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg ∧
      0 ≤ powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg := by
  have h1 : 0 ≤ powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg := by
    unfold powerTauSqConst; positivity
  have h2 : 0 ≤ powerCfConst Lf Gf σfSq σgSq cη cβ cρ cBf cBg := by
    unfold powerCfConst; positivity
  have h3 : 0 ≤ powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg := by
    unfold powerCgConst; positivity
  have h4 : 0 ≤ powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg := by
    unfold powerRConst; positivity
  exact ⟨h1, h2, h3, h4⟩

/-- Algebraic identities expressing `\beta`, `\rho`, `B_f`, and `B_g` scalings in `t`. -/
theorem power_param_identities {a cη cβ cρ cBf cBg t η β ρ : ℝ}
    (hcη : 0 < cη) (ht_pos : 0 < t)
    (hη_eq : η = cη * t ^ (-a))
    (hβ_eq : β = cβ * η ^ (-3 : ℝ) * t ^ (-1 : ℝ))
    (hρ_eq : ρ = cρ * η ^ (-2 : ℝ) * t ^ (-2 : ℝ)) :
    (β = (cβ / cη ^ 3) * t ^ (3 * a - 1)) ∧
      (ρ = (cρ / cη ^ 2) * t ^ (2 * a - 2)) ∧
      (cBf * η ^ (4 : ℝ) * t ^ (2 : ℝ) = cBf * cη ^ 4 * t ^ (2 - 4 * a)) ∧
      (cBg * η ^ (6 : ℝ) * t ^ (4 : ℝ) = cBg * cη ^ 6 * t ^ (4 - 6 * a)) := by
  have hη_pow : ∀ r : ℝ, η ^ r = cη ^ r * t ^ (-a * r) := fun r ↦ by
    rw [hη_eq, Real.mul_rpow hcη.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hβ_eq, hη_pow (-3), show cη ^ (-3 : ℝ) = (cη ^ 3)⁻¹ by
      rw [Real.rpow_neg hcη.le]; norm_cast]
    have hpow : t ^ (-a * -3) * t ^ (-1 : ℝ) = t ^ (3 * a - 1) := by
      rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
    calc
      cβ * ((cη ^ 3)⁻¹ * t ^ (-a * -3)) * t ^ (-1 : ℝ)
          = (cβ / cη ^ 3) * (t ^ (-a * -3) * t ^ (-1 : ℝ)) := by ring
      _ = (cβ / cη ^ 3) * t ^ (3 * a - 1) := by rw [hpow]
  · rw [hρ_eq, hη_pow (-2), show cη ^ (-2 : ℝ) = (cη ^ 2)⁻¹ by
      rw [Real.rpow_neg hcη.le]; norm_cast]
    have hpow : t ^ (-a * -2) * t ^ (-2 : ℝ) = t ^ (2 * a - 2) := by
      rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
    calc
      cρ * ((cη ^ 2)⁻¹ * t ^ (-a * -2)) * t ^ (-2 : ℝ)
          = (cρ / cη ^ 2) * (t ^ (-a * -2) * t ^ (-2 : ℝ)) := by ring
      _ = (cρ / cη ^ 2) * t ^ (2 * a - 2) := by rw [hpow]
  · rw [hη_pow 4, show cη ^ (4 : ℝ) = cη ^ 4 by norm_cast]
    have hpow : t ^ (-a * 4) * t ^ (2 : ℝ) = t ^ (2 - 4 * a) := by
      rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
    calc
      cBf * (cη ^ 4 * t ^ (-a * 4)) * t ^ (2 : ℝ)
          = (cBf * cη ^ 4) * (t ^ (-a * 4) * t ^ (2 : ℝ)) := by ring
      _ = cBf * cη ^ 4 * t ^ (2 - 4 * a) := by rw [hpow]
  · rw [hη_pow 6, show cη ^ (6 : ℝ) = cη ^ 6 by norm_cast]
    have hpow : t ^ (-a * 6) * t ^ (4 : ℝ) = t ^ (4 - 6 * a) := by
      rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
    calc
      cBg * (cη ^ 6 * t ^ (-a * 6)) * t ^ (4 : ℝ)
          = (cBg * cη ^ 6) * (t ^ (-a * 6) * t ^ (4 : ℝ)) := by ring
      _ = cBg * cη ^ 6 * t ^ (4 - 6 * a) := by rw [hpow]

private lemma power_tauSq_le {Gf σfSq σgSq : ℝ} (hGf : 0 < Gf) (hσf : 0 ≤ σfSq) (hσg : 0 ≤ σgSq)
    {a cη cβ cρ cBf cBg t β ρ : ℝ} (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg)
    (ht : 1 ≤ t) {Bf Bg : ℕ}
    (hβ_simp : β = (cβ / cη ^ 3) * t ^ (3 * a - 1))
    (hρ_simp : ρ = (cρ / cη ^ 2) * t ^ (2 * a - 2))
    (hBf_low : cBf * cη ^ 4 * t ^ (2 - 4 * a) ≤ Bf)
    (hBg_low : cBg * cη ^ 6 * t ^ (4 - 6 * a) ≤ Bg) :
    (tauConst β ρ Gf σfSq σgSq Bf Bg) ^ 2 ≤
      powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg * t ^ (4 * a - 2) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hρ_pos : 0 < ρ := by rw [hρ_simp]; positivity
  rw [tauConst_sq β ρ Gf hσf hσg Bf Bg, tauSq_def, nuSq_def, nuSq_def]
  have hsq_split : (3 * β / 2 + 2 * Gf / Real.sqrt ρ) ^ 2 ≤
      2 * (3 * β / 2) ^ 2 + 2 * (2 * Gf / Real.sqrt ρ) ^ 2 := by
    nlinarith [sq_nonneg (3 * β / 2 - 2 * Gf / Real.sqrt ρ)]
  have hterm1 : 2 * (σfSq / Bf) ≤ (2 * σfSq / (cBf * cη ^ 4)) * t ^ (4 * a - 2) := by
    have hdiv : σfSq / Bf ≤ σfSq / (cBf * cη ^ 4 * t ^ (2 - 4 * a)) :=
      div_le_div_of_nonneg_left hσf (by positivity) hBf_low
    have hrew : 2 * (σfSq / (cBf * cη ^ 4 * t ^ (2 - 4 * a))) =
        (2 * σfSq / (cBf * cη ^ 4)) * t ^ (4 * a - 2) := by
      rw [show t ^ (4 * a - 2) = (t ^ (2 - 4 * a))⁻¹ by
        rw [← Real.rpow_neg ht_pos.le]; congr 1; ring]
      field_simp [hcBf.ne', hcη.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
    linarith
  have hterm2a : 4 * (3 * β / 2) ^ 2 * (σgSq / Bg) ≤
      (9 * σgSq * cβ ^ 2 / (cBg * cη ^ 12)) * t ^ (4 * a - 2) := by
    have hβ2 : β ^ 2 = (cβ ^ 2 / cη ^ 6) * t ^ (6 * a - 2) := by
      rw [hβ_simp, mul_pow, div_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]
      push_cast; rw [show (3 * a - 1) * 2 = 6 * a - 2 by ring]; ring
    have hdiv : σgSq / Bg ≤ σgSq / (cBg * cη ^ 6 * t ^ (4 - 6 * a)) :=
      div_le_div_of_nonneg_left hσg (by positivity) hBg_low
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 4 * (3 * β / 2) ^ 2)
    have hrew : 4 * (3 * β / 2) ^ 2 * (σgSq / (cBg * cη ^ 6 * t ^ (4 - 6 * a))) =
        (9 * σgSq * cβ ^ 2 / (cBg * cη ^ 12)) * t ^ (12 * a - 6) := by
      rw [show 4 * (3 * β / 2) ^ 2 = 9 * β ^ 2 by ring, hβ2]
      have hpow : t ^ (6 * a - 2) / t ^ (4 - 6 * a) = t ^ (12 * a - 6) := by
        rw [rpow_div_rpow_sub ht_pos]; congr 1; ring
      calc
        9 * (cβ ^ 2 / cη ^ 6 * t ^ (6 * a - 2)) * (σgSq / (cBg * cη ^ 6 * t ^ (4 - 6 * a)))
            = (9 * σgSq * cβ ^ 2 / (cBg * cη ^ 12)) * (t ^ (6 * a - 2) / t ^ (4 - 6 * a)) := by
              field_simp [hcBg.ne', hcη.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
        _ = (9 * σgSq * cβ ^ 2 / (cBg * cη ^ 12)) * t ^ (12 * a - 6) := by rw [hpow]
    have hmul2 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith : 12 * a - 6 ≤ 4 * a - 2))
      (by positivity : 0 ≤ 9 * σgSq * cβ ^ 2 / (cBg * cη ^ 12))
    linarith
  have hterm2b : 4 * (2 * Gf / Real.sqrt ρ) ^ 2 * (σgSq / Bg) ≤
      (16 * σgSq * Gf ^ 2 / (cBg * cρ * cη ^ 4)) * t ^ (4 * a - 2) := by
    rw [show 4 * (2 * Gf / Real.sqrt ρ) ^ 2 = 16 * Gf ^ 2 / ρ by
      rw [div_pow, Real.sq_sqrt hρ_pos.le]; ring]
    have hdiv : σgSq / Bg ≤ σgSq / (cBg * cη ^ 6 * t ^ (4 - 6 * a)) :=
      div_le_div_of_nonneg_left hσg (by positivity) hBg_low
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 16 * Gf ^ 2 / ρ)
    have hrew : 16 * Gf ^ 2 / ρ * (σgSq / (cBg * cη ^ 6 * t ^ (4 - 6 * a))) =
        (16 * σgSq * Gf ^ 2 / (cBg * cρ * cη ^ 4)) * t ^ (4 * a - 2) := by
      rw [hρ_simp]
      have hpow : (t ^ (2 * a - 2) * t ^ (4 - 6 * a))⁻¹ = t ^ (4 * a - 2) := by
        rw [rpow_mul_rpow_add ht_pos, ← Real.rpow_neg ht_pos.le]; congr 1; ring
      calc
        16 * Gf ^ 2 / (cρ / cη ^ 2 * t ^ (2 * a - 2)) *
              (σgSq / (cBg * cη ^ 6 * t ^ (4 - 6 * a)))
            = (16 * σgSq * Gf ^ 2 / (cBg * cρ * cη ^ 4)) *
                (t ^ (2 * a - 2) * t ^ (4 - 6 * a))⁻¹ := by
              field_simp [hcBg.ne', hcρ.ne', hcη.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
        _ = (16 * σgSq * Gf ^ 2 / (cBg * cρ * cη ^ 4)) * t ^ (4 * a - 2) := by rw [hpow]
    linarith
  have hcomb : 2 * (3 * β / 2 + 2 * Gf / Real.sqrt ρ) ^ 2 * (σgSq / Bg) ≤
      4 * (3 * β / 2) ^ 2 * (σgSq / Bg) + 4 * (2 * Gf / Real.sqrt ρ) ^ 2 * (σgSq / Bg) := by
    linarith [mul_le_mul_of_nonneg_right hsq_split (by positivity : 0 ≤ 2 * (σgSq / Bg))]
  have hsum_rew : (2 * σfSq / (cBf * cη ^ 4)) * t ^ (4 * a - 2) +
      ((9 * σgSq * cβ ^ 2 / (cBg * cη ^ 12)) * t ^ (4 * a - 2) +
        (16 * σgSq * Gf ^ 2 / (cBg * cρ * cη ^ 4)) * t ^ (4 * a - 2)) =
      powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg * t ^ (4 * a - 2) := by
    unfold powerTauSqConst; ring
  linarith

/-- Per-step bounds on `lowerErrConst` and `combinedErrConst` under power-law parameter scaling. -/
theorem step_err_bounds_of_power_scaling {Lf Lg Gf σfSq σgSq : ℝ}
    (hLf : 0 < Lf) (hLg : 0 < Lg) (hGf : 0 < Gf) (hσf : 0 ≤ σfSq) (hσg : 0 ≤ σgSq)
    {a cη cβ cρ cBf cBg : ℝ} (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg)
    {t η β ρ : ℝ} (ht : 1 ≤ t) {Bf Bg : ℕ}
    (hη_eq : η = cη * t ^ (-a))
    (hβ_eq : β = cβ * η ^ (-3 : ℝ) * t ^ (-1 : ℝ)) (hβ_le : β ≤ 1)
    (hρ_eq : ρ = cρ * η ^ (-2 : ℝ) * t ^ (-2 : ℝ))
    (hBf_ge : cBf * η ^ (4 : ℝ) * t ^ (2 : ℝ) ≤ Bf)
    (hBg_ge : cBg * η ^ (6 : ℝ) * t ^ (4 : ℝ) ≤ Bg) :
    let τ := tauConst β ρ Gf σfSq σgSq Bf Bg
    let Cf := upperErrConst Lf Gf η τ
    let Cg := lowerErrConst Lg Gf η β ρ τ
    let R := combinedErrConst Lg Gf η β Cf Cg
    Cg ≤ powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg * t ^ (a - 1) ∧
      R ≤ powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg * t ^ (2 * a - 1) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  obtain ⟨hβ_simp, hρ_simp, hBf_id, hBg_id⟩ :=
    power_param_identities (cBf := cBf) (cBg := cBg) hcη ht_pos hη_eq hβ_eq hρ_eq
  have hβ_pos : 0 < β := by rw [hβ_simp]; positivity
  have hρ_pos : 0 < ρ := by rw [hρ_simp]; positivity
  have hBf_low : cBf * cη ^ 4 * t ^ (2 - 4 * a) ≤ Bf := hBf_id ▸ hBf_ge
  have hBg_low : cBg * cη ^ 6 * t ^ (4 - 6 * a) ≤ Bg := hBg_id ▸ hBg_ge
  obtain ⟨hcτ_nn, _, _, _⟩ :=
    powerConsts_nonneg hLf hLg hGf hσf hσg hcη hcβ hcρ hcBf hcBg
  set cτ := powerTauSqConst Gf σfSq σgSq cη cβ cρ cBf cBg
  set cCf := powerCfConst Lf Gf σfSq σgSq cη cβ cρ cBf cBg
  set cCg := powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  set cR := powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  have hτsq_le : (tauConst β ρ Gf σfSq σgSq Bf Bg) ^ 2 ≤ cτ * t ^ (4 * a - 2) :=
    power_tauSq_le hGf hσf hσg ha3 hcη hcβ hcρ hcBf hcBg ht hβ_simp hρ_simp hBf_low hBg_low
  have hτ_le : tauConst β ρ Gf σfSq σgSq Bf Bg ≤ Real.sqrt cτ * t ^ (2 * a - 1) := by
    have hsq := Real.sqrt_le_sqrt hτsq_le
    rw [Real.sqrt_sq (tauConst_nonneg ..), Real.sqrt_mul hcτ_nn, Real.sqrt_eq_rpow (t ^ _),
      ← Real.rpow_mul ht_pos.le] at hsq
    simpa only [show (4 * a - 2) * (1 / 2 : ℝ) = 2 * a - 1 by ring] using hsq
  have hCf_le : upperErrConst Lf Gf η (tauConst β ρ Gf σfSq σgSq Bf Bg) ≤
      cCf * t ^ (2 * a - 1) := by
    rw [upperErrConst_def]
    have h1 : Gf * tauConst β ρ Gf σfSq σgSq Bf Bg ≤ Gf * Real.sqrt cτ * t ^ (2 * a - 1) := by
      linarith [mul_le_mul_of_nonneg_left hτ_le hGf.le]
    have h2 : Lf * η * (tauConst β ρ Gf σfSq σgSq Bf Bg) ^ 2 ≤
        Lf * cη * cτ * t ^ (2 * a - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hτsq_le (by positivity : 0 ≤ Lf * η)
      have hrew : Lf * η * (cτ * t ^ (4 * a - 2)) = Lf * cη * cτ * t ^ (3 * a - 2) := by
        rw [hη_eq]
        have hpow : t ^ (-a) * t ^ (4 * a - 2) = t ^ (3 * a - 2) := by
          rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
        calc
          Lf * (cη * t ^ (-a)) * (cτ * t ^ (4 * a - 2))
              = Lf * cη * cτ * (t ^ (-a) * t ^ (4 * a - 2)) := by ring
          _ = Lf * cη * cτ * t ^ (3 * a - 2) := by rw [hpow]
      have hmul2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith : 3 * a - 2 ≤ 2 * a - 1))
        (by positivity : 0 ≤ Lf * cη * cτ)
      linarith
    have hsum : Gf * Real.sqrt cτ * t ^ (2 * a - 1) + Lf * cη * cτ * t ^ (2 * a - 1) =
        cCf * t ^ (2 * a - 1) := by dsimp only [cCf, cτ, powerCfConst]; ring
    linarith
  have hCg_le : lowerErrConst Lg Gf η β ρ (tauConst β ρ Gf σfSq σgSq Bf Bg) ≤
      cCg * t ^ (a - 1) := by
    rw [lowerErrConst_def]
    have h1 : β * ρ ≤ (cβ * cρ / cη ^ 5) * t ^ (a - 1) := by
      have hrew : β * ρ = (cβ * cρ / cη ^ 5) * t ^ (5 * a - 3) := by
        rw [hβ_simp, hρ_simp]
        have hpow : t ^ (3 * a - 1) * t ^ (2 * a - 2) = t ^ (5 * a - 3) := by
          rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
        calc
          cβ / cη ^ 3 * t ^ (3 * a - 1) * (cρ / cη ^ 2 * t ^ (2 * a - 2))
              = (cβ * cρ / cη ^ 5) * (t ^ (3 * a - 1) * t ^ (2 * a - 2)) := by ring
          _ = (cβ * cρ / cη ^ 5) * t ^ (5 * a - 3) := by rw [hpow]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
        (by positivity)
    have h2 : Gf / 2 * Real.sqrt ρ = (Gf / 2 * Real.sqrt (cρ / cη ^ 2)) * t ^ (a - 1) := by
      have hsqt : Real.sqrt (t ^ (2 * a - 2)) = t ^ (a - 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
      rw [hρ_simp, Real.sqrt_mul (by positivity), hsqt]; ring
    have h3 : (tauConst β ρ Gf σfSq σgSq Bf Bg) ^ 2 / (2 * β) ≤
        (cτ * cη ^ 3 / (2 * cβ)) * t ^ (a - 1) := by
      have hdiv := div_le_div_of_nonneg_right hτsq_le (by positivity : 0 ≤ 2 * β)
      have hrew : cτ * t ^ (4 * a - 2) / (2 * β) = (cτ * cη ^ 3 / (2 * cβ)) * t ^ (a - 1) := by
        rw [hβ_simp]
        have hpow : t ^ (4 * a - 2) / t ^ (3 * a - 1) = t ^ (a - 1) := by
          rw [rpow_div_rpow_sub ht_pos]; congr 1; ring
        calc
          cτ * t ^ (4 * a - 2) / (2 * (cβ / cη ^ 3 * t ^ (3 * a - 1)))
              = (cτ * cη ^ 3 / (2 * cβ)) * (t ^ (4 * a - 2) / t ^ (3 * a - 1)) := by
                field_simp [hcβ.ne', hcη.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
          _ = (cτ * cη ^ 3 / (2 * cβ)) * t ^ (a - 1) := by rw [hpow]
      linarith
    have h4 : Lg * η * (tauConst β ρ Gf σfSq σgSq Bf Bg) ^ 2 ≤ (Lg * cη * cτ) * t ^ (a - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hτsq_le (by positivity : 0 ≤ Lg * η)
      have hrew : Lg * η * (cτ * t ^ (4 * a - 2)) = (Lg * cη * cτ) * t ^ (3 * a - 2) := by
        rw [hη_eq]
        have hpow : t ^ (-a) * t ^ (4 * a - 2) = t ^ (3 * a - 2) := by
          rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
        calc
          Lg * (cη * t ^ (-a)) * (cτ * t ^ (4 * a - 2))
              = (Lg * cη * cτ) * (t ^ (-a) * t ^ (4 * a - 2)) := by ring
          _ = (Lg * cη * cτ) * t ^ (3 * a - 2) := by rw [hpow]
      have hmul2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith : 3 * a - 2 ≤ a - 1))
        (by positivity : 0 ≤ Lg * cη * cτ)
      linarith
    have hsum : (cβ * cρ / cη ^ 5) * t ^ (a - 1) +
        (Gf / 2 * Real.sqrt (cρ / cη ^ 2)) * t ^ (a - 1) +
        (cτ * cη ^ 3 / (2 * cβ)) * t ^ (a - 1) +
        (Lg * cη * cτ) * t ^ (a - 1) = cCg * t ^ (a - 1) := by
      dsimp only [cCg, cτ, powerCgConst]; ring
    linarith
  have hR_le : combinedErrConst Lg Gf η β
      (upperErrConst Lf Gf η (tauConst β ρ Gf σfSq σgSq Bf Bg))
      (lowerErrConst Lg Gf η β ρ (tauConst β ρ Gf σfSq σgSq Bf Bg)) ≤
      cR * t ^ (2 * a - 1) := by
    rw [combinedErrConst_def]
    have h2 : 8 * β * lowerErrConst Lg Gf η β ρ (tauConst β ρ Gf σfSq σgSq Bf Bg) ≤
        8 * cCg * t ^ (2 * a - 1) := by
      have hstep1 := mul_le_mul hβ_le hCg_le
        (lowerErrConst_nonneg _ hLg.le hGf.le hη_pos.le hβ_pos.le hρ_pos.le) zero_le_one
      have hmul2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith : a - 1 ≤ 2 * a - 1))
        (by dsimp only [cCg, powerCgConst]; positivity : 0 ≤ 8 * cCg)
      linarith
    have h3 : lowerErrConst Lg Gf η β ρ (tauConst β ρ Gf σfSq σgSq Bf Bg) / (Lg * η) ≤
        (cCg / (Lg * cη)) * t ^ (2 * a - 1) := by
      have hdiv := div_le_div_of_nonneg_right hCg_le (by positivity : 0 ≤ Lg * η)
      have hrew : cCg * t ^ (a - 1) / (Lg * η) = (cCg / (Lg * cη)) * t ^ (2 * a - 1) := by
        rw [hη_eq]
        have hpow : t ^ (a - 1) / t ^ (-a) = t ^ (2 * a - 1) := by
          rw [rpow_div_rpow_sub ht_pos]; congr 1; ring
        calc
          cCg * t ^ (a - 1) / (Lg * (cη * t ^ (-a)))
              = (cCg / (Lg * cη)) * (t ^ (a - 1) / t ^ (-a)) := by
                field_simp [hLg.ne', hcη.ne', (Real.rpow_pos_of_pos ht_pos _).ne']
          _ = (cCg / (Lg * cη)) * t ^ (2 * a - 1) := by rw [hpow]
      linarith
    have h4 : 8 * β * Lg * η * Gf ^ 2 = (8 * Lg * cβ * Gf ^ 2 / cη ^ 2) * t ^ (2 * a - 1) := by
      rw [hβ_simp, hη_eq]
      have hpow : t ^ (3 * a - 1) * t ^ (-a) = t ^ (2 * a - 1) := by
        rw [rpow_mul_rpow_add ht_pos]; congr 1; ring
      calc
        8 * (cβ / cη ^ 3 * t ^ (3 * a - 1)) * Lg * (cη * t ^ (-a)) * Gf ^ 2
            = (8 * Lg * cβ * Gf ^ 2 / cη ^ 2) * (t ^ (3 * a - 1) * t ^ (-a)) := by
              field_simp [hcη.ne']
        _ = (8 * Lg * cβ * Gf ^ 2 / cη ^ 2) * t ^ (2 * a - 1) := by rw [hpow]
    have hsum : 4 * (cCf * t ^ (2 * a - 1)) + 8 * cCg * t ^ (2 * a - 1) +
        (cCg / (Lg * cη)) * t ^ (2 * a - 1) +
        (8 * Lg * cβ * Gf ^ 2 / cη ^ 2) * t ^ (2 * a - 1) = cR * t ^ (2 * a - 1) := by
      dsimp only [cR, cCf, cCg, powerRConst]; ring
    linarith
  exact ⟨hCg_le, hR_le⟩

private lemma rpow_mul_self_inv_eq {t p : ℝ} (ht : 0 < t) :
    (t ^ p * t)⁻¹ = t ^ (-p - 1) := by
  have h1 : t ^ p * t ^ (1 : ℝ) = t ^ (p + 1) := rpow_mul_rpow_add ht
  rw [Real.rpow_one] at h1
  rw [h1, ← Real.rpow_neg ht.le]
  congr 1; ring

end ScheduleBounds

/-! ### Corollary 3.1, Part 1: Horizon-dependent convergence rates -/

section HorizonDependent

variable {H Ω Ξ Ζ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- **Horizon-Dependent Convergence Rates (Part 1 — Explicit Constants):**
for `a ∈ (0, 1/3)` and `K ≥ 1`, under the constant horizon-dependent schedule
`\eta_k \equiv c_\eta K^{-a} \le (2(L_f + 2L_g))^{-1}`,
`\beta_k \equiv c_\beta \eta^{-3} K^{-1} \le 1`,
`\rho_k \equiv c_\rho \eta^{-2} K^{-2}`,
`B_{f,k} \equiv B_f \ge c_{B_f} \eta^4 K^2`, and
`B_{g,k} \equiv B_g \ge c_{B_g} \eta^6 K^4`, there exist explicit constants `Cd, Cg ≥ 0`
(independent of `K`, the probability space `Ω`, and the sample draws `ξ, ζ, N_K`) such that
`\mathbb{E}[\|d_{N_K}\|^2] \le C_d K^{2a - 1}` and
`\mathbb{E}[\|\nabla g(x_{N_K})\|^2] \le C_g K^{-2a}`. -/
theorem horizonDependent_rates
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (x₀ : H) {a cη cβ cρ cBf cBg : ℝ} (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg) :
    ∃ Cd Cg : ℝ, 0 ≤ Cd ∧ 0 ≤ Cg ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (K : ℕ), 1 ≤ K →
        ∀ (ηv βv ρv : ℝ) (Bfv Bgv : ℕ),
          ηv = cη * (K : ℝ) ^ (-a) →
          ηv ≤ 1 / (2 * (Lf + 2 * Lg)) →
          βv = cβ * ηv ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ) →
          βv ≤ 1 →
          ρv = cρ * ηv ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ) →
          1 ≤ Bfv → 1 ≤ Bgv →
          cBf * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ) ≤ Bfv →
          cBg * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ) ≤ Bgv →
          ∀ (ξ : ℕ → Fin Bfv → Ω → Ξ) (ζ : ℕ → Fin Bgv → Ω → Ζ)
            (hξ_meas : ∀ k i, Measurable (ξ k i)) (hζ_meas : ∀ k j, Measurable (ζ k j)),
            (∀ k i, P.map (ξ k i) = μξ) → (∀ k j, P.map (ζ k j) = μζ) →
            iIndepFun (sdbgdSample ξ ζ) P →
            ∀ (N_K : Ω → Fin K), Measurable N_K →
              (∀ k : Fin K, P {ω | N_K ω = k} =
                ENNReal.ofReal ((ηv * βv) / ∑ _ ∈ Finset.range K, ηv * βv)) →
              Indep (MeasurableSpace.comap N_K inferInstance)
                (sdbgdFiltration ξ ζ hξ_meas hζ_meas K) P →
              let x := sdbgdIterates fStoc gStoc (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                (fun _ ↦ Bfv) (fun _ ↦ Bgv) ξ ζ x₀
              (∫ ω, ‖sdbgdAnalysisDir f g (fun _ ↦ βv) (fun _ ↦ ρv) x (N_K ω) ω‖ ^ 2 ∂P ≤
                  Cd * (K : ℝ) ^ (2 * a - 1)) ∧
              (∫ ω, ‖∇ g (x (N_K ω) ω)‖ ^ 2 ∂P ≤ Cg * (K : ℝ) ^ (-2 * a)) := by
  have hLf := hsmooth.lf_pos
  have hLg := hsmooth.lg_pos
  have hGf := hsmooth.gf_pos
  have hσf := hsmooth.σfSq_nonneg
  have hσg := hsmooth.σgSq_nonneg
  have hΔf_nn : 0 ≤ deltaF f x₀ := deltaF_nonneg hprob.bddBelow_range_f x₀
  have hΔg_nn : 0 ≤ deltaG g x₀ := deltaG_nonneg hprob.bddBelow_range_g x₀
  obtain ⟨_, _, hcCg_nn, hcR_nn⟩ :=
    powerConsts_nonneg hLf hLg hGf hσf hσg hcη hcβ hcρ hcBf hcBg
  set cCg := powerCgConst Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  set cR := powerRConst Lf Lg Gf σfSq σgSq cη cβ cρ cBf cBg
  let Cd : ℝ :=
    4 / cη * deltaF f x₀ + (8 / cη + 1 / (Lg * cη ^ 2)) * deltaG g x₀ + cR
  let Cg : ℝ :=
    8 * Lg * cη ^ 3 / cβ * deltaF f x₀ +
      (16 * Lg + 4 * cη ^ 2 / cβ) * deltaG g x₀ +
      2 * (Lg * cη ^ 4 / cβ * cR + cη ^ 3 / cβ * cCg)
  refine ⟨Cd, Cg, by positivity, by positivity, ?_⟩
  intro P _ K hK ηv βv ρv Bfv Bgv hη_eq hη_le hβ_eq hβ_le hρ_eq hBf1 hBg1 hBf_ge hBg_ge
    ξ ζ hξ_meas hζ_meas hξ_law hζ_law hindep N_K hNK hNK_law hNK_indep
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hη_pos : 0 < ηv := by rw [hη_eq]; positivity
  obtain ⟨hβ_simp, hρ_simp, _, _⟩ :=
    power_param_identities (cBf := cBf) (cBg := cBg) hcη hK_pos hη_eq hβ_eq hρ_eq
  have hβ_pos : 0 < βv := by rw [hβ_simp]; positivity
  have hρ_pos : 0 < ρv := by rw [hρ_simp]; positivity
  have hηβ_simp : ηv * βv = (cβ / cη ^ 2) * (K : ℝ) ^ (2 * a - 1) := by
    rw [hη_eq, hβ_simp]
    have hpow : (K : ℝ) ^ (-a) * (K : ℝ) ^ (3 * a - 1) = (K : ℝ) ^ (2 * a - 1) := by
      rw [rpow_mul_rpow_add hK_pos]; congr 1; ring
    calc
      cη * (K : ℝ) ^ (-a) * (cβ / cη ^ 3 * (K : ℝ) ^ (3 * a - 1))
          = (cβ / cη ^ 2) * ((K : ℝ) ^ (-a) * (K : ℝ) ^ (3 * a - 1)) := by field_simp [hcη.ne']
      _ = (cβ / cη ^ 2) * (K : ℝ) ^ (2 * a - 1) := by rw [hpow]
  have hsum_w : ∑ _ ∈ Finset.range K, ηv * βv = (K : ℝ) * (ηv * βv) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨hCg_bd, hR_bd⟩ :=
    step_err_bounds_of_power_scaling hLf hLg hGf hσf hσg ha0 ha3 hcη hcβ hcρ hcBf hcBg
      hK1 hη_eq hβ_eq hβ_le hρ_eq hBf_ge hBg_ge
  have hCg_const : ∀ k, sdbgdStepCg Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
      (fun _ ↦ Bfv) (fun _ ↦ Bgv) k =
      sdbgdStepCg Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
        (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 := fun _ ↦ rfl
  have hR_const : ∀ k, sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
      (fun _ ↦ Bfv) (fun _ ↦ Bgv) k =
      sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
        (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 := fun _ ↦ rfl
  have hCg0 : sdbgdStepCg Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
      (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 ≤ cCg * (K : ℝ) ^ (a - 1) := hCg_bd
  have hR0 : sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
      (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 ≤ cR * (K : ℝ) ^ (2 * a - 1) := hR_bd
  have hdir_thm := expected_norm_sq_dir_stopping_le_of_ratio_antitone
    (η := fun _ ↦ ηv) (β := fun _ ↦ βv) (ρ := fun _ ↦ ρv)
    (Bf := fun _ ↦ Bfv) (Bg := fun _ ↦ Bgv)
    hprob hsmooth hf_meas hg_meas
    (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) (fun _ ↦ hρ_pos) (fun _ ↦ hBf1) (fun _ ↦ hBg1)
    hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK
    (fun _ _ ↦ hη_le) (fun _ _ ↦ hβ_le) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    hNK hNK_law hNK_indep
  have hgrad_thm := expected_norm_sq_grad_g_stopping_le
    (η := fun _ ↦ ηv) (β := fun _ ↦ βv) (ρ := fun _ ↦ ρv)
    (Bf := fun _ ↦ Bfv) (Bg := fun _ ↦ Bgv)
    hprob hsmooth hf_meas hg_meas
    (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) (fun _ ↦ hρ_pos) (fun _ ↦ hBf1) (fun _ ↦ hBg1)
    hξ_meas hζ_meas hξ_law hζ_law hindep x₀ hK
    (fun _ _ ↦ hη_le) (fun _ _ ↦ hβ_le) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    hNK hNK_law hNK_indep
  constructor
  · have hrhs_simp :
        (4 * βv / ∑ _ ∈ Finset.range K, ηv * βv) * deltaF f x₀ +
            ((8 * βv ^ 2 * Lg + βv / ηv) / (Lg * ∑ _ ∈ Finset.range K, ηv * βv)) *
              deltaG g x₀ +
            (∑ k ∈ Finset.range K,
              ηv * βv * sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                (fun _ ↦ Bfv) (fun _ ↦ Bgv) k) /
              ∑ _ ∈ Finset.range K, ηv * βv =
          (4 / (ηv * K)) * deltaF f x₀ +
            (8 * βv / (ηv * K) + 1 / (Lg * ηv ^ 2 * K)) * deltaG g x₀ +
            sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
              (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 := by
      have hsum_R :
          ∑ k ∈ Finset.range K,
              ηv * βv * sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                (fun _ ↦ Bfv) (fun _ ↦ Bgv) k =
            (K : ℝ) * (ηv * βv) * sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv)
              (fun _ ↦ ρv) (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 := by
        simp_rw [hR_const]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [hsum_R, hsum_w]
      field_simp [hη_pos.ne', hβ_pos.ne', hK_pos.ne', hLg.ne']
    rw [hrhs_simp] at hdir_thm
    have h1 : 1 / (ηv * K) ≤ (1 / cη) * (K : ℝ) ^ (2 * a - 1) := by
      have heq : 1 / (ηv * K) = (1 / cη) * (K : ℝ) ^ (a - 1) := by
        rw [hη_eq]
        have hpow : ((K : ℝ) ^ (-a) * (K : ℝ))⁻¹ = (K : ℝ) ^ (a - 1) := by
          rw [rpow_mul_self_inv_eq hK_pos]; congr 1; ring
        calc
          1 / (cη * (K : ℝ) ^ (-a) * K)
              = (1 / cη) * ((K : ℝ) ^ (-a) * K)⁻¹ := by
                field_simp [hcη.ne', hK_pos.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
          _ = (1 / cη) * (K : ℝ) ^ (a - 1) := by rw [hpow]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith))
        (by positivity)
    have h2 : 1 / (Lg * ηv ^ 2 * K) = (1 / (Lg * cη ^ 2)) * (K : ℝ) ^ (2 * a - 1) := by
      rw [hη_eq, mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ _), ← Real.rpow_mul hK_pos.le]
      push_cast
      have hpow : ((K : ℝ) ^ (-a * 2) * (K : ℝ))⁻¹ = (K : ℝ) ^ (2 * a - 1) := by
        rw [rpow_mul_self_inv_eq hK_pos]; congr 1; ring
      calc
        1 / (Lg * (cη ^ 2 * (K : ℝ) ^ (-a * 2)) * K)
            = (1 / (Lg * cη ^ 2)) * ((K : ℝ) ^ (-a * 2) * K)⁻¹ := by
              field_simp [hLg.ne', hcη.ne', hK_pos.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
        _ = (1 / (Lg * cη ^ 2)) * (K : ℝ) ^ (2 * a - 1) := by rw [hpow]
    have h3 : 8 * βv / (ηv * K) ≤ (8 / cη) * (K : ℝ) ^ (2 * a - 1) := by
      have ha : 8 * βv / (ηv * K) ≤ 8 * (1 / (ηv * K)) := by
        have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le
          (by norm_num : (0 : ℝ) ≤ 8)) (by positivity : 0 ≤ ηv * K)
        have hl : 8 * 1 / (ηv * K) = 8 * (1 / (ηv * K)) := by ring
        linarith
      have hb := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
      have hc : 8 * (1 / cη * (K : ℝ) ^ (2 * a - 1)) = (8 / cη) * (K : ℝ) ^ (2 * a - 1) := by ring
      linarith
    have h4a : 4 / (ηv * K) ≤ (4 / cη) * (K : ℝ) ^ (2 * a - 1) := by
      have hm := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
      have hl : 4 * (1 / (ηv * K)) = 4 / (ηv * K) := by ring
      have hr : 4 * (1 / cη * (K : ℝ) ^ (2 * a - 1)) = (4 / cη) * (K : ℝ) ^ (2 * a - 1) := by ring
      linarith
    have h4 : (4 / (ηv * K)) * deltaF f x₀ ≤ (4 / cη * deltaF f x₀) * (K : ℝ) ^ (2 * a - 1) := by
      linarith [mul_le_mul_of_nonneg_right h4a hΔf_nn]
    have h5 : (8 * βv / (ηv * K) + 1 / (Lg * ηv ^ 2 * K)) * deltaG g x₀ ≤
        ((8 / cη + 1 / (Lg * cη ^ 2)) * deltaG g x₀) * (K : ℝ) ^ (2 * a - 1) := by
      linarith [mul_le_mul_of_nonneg_right
        (show 8 * βv / (ηv * K) + 1 / (Lg * ηv ^ 2 * K) ≤
          (8 / cη + 1 / (Lg * cη ^ 2)) * (K : ℝ) ^ (2 * a - 1) by linarith) hΔg_nn]
    have hCd_eq : (4 / cη * deltaF f x₀) * (K : ℝ) ^ (2 * a - 1) +
        ((8 / cη + 1 / (Lg * cη ^ 2)) * deltaG g x₀) * (K : ℝ) ^ (2 * a - 1) +
        cR * (K : ℝ) ^ (2 * a - 1) = Cd * (K : ℝ) ^ (2 * a - 1) := by
      dsimp only [Cd]; ring
    linarith
  · have hrhs_simp :
        (8 * ηv * Lg / ∑ _ ∈ Finset.range K, ηv * βv) * deltaF f x₀ +
            ((16 * ηv * βv * Lg + 4) / ∑ _ ∈ Finset.range K, ηv * βv) * deltaG g x₀ +
            (2 * ∑ k ∈ Finset.range K,
              (ηv ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                  (fun _ ↦ Bfv) (fun _ ↦ Bgv) k +
                ηv * sdbgdStepCg Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                  (fun _ ↦ Bfv) (fun _ ↦ Bgv) k)) /
              ∑ _ ∈ Finset.range K, ηv * βv =
          (8 * Lg / (βv * K)) * deltaF f x₀ +
            (16 * Lg / K + 4 / (ηv * βv * K)) * deltaG g x₀ +
            2 * (ηv * Lg / βv * sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv)
                (fun _ ↦ ρv) (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 +
              sdbgdStepCg Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 / βv) := by
      have hsum_err :
          ∑ k ∈ Finset.range K,
              (ηv ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                  (fun _ ↦ Bfv) (fun _ ↦ Bgv) k +
                ηv * sdbgdStepCg Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                  (fun _ ↦ Bfv) (fun _ ↦ Bgv) k) =
            (K : ℝ) * (ηv ^ 2 * Lg * sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv)
                (fun _ ↦ ρv) (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 +
              ηv * sdbgdStepCg Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
                (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0) := by
        simp_rw [hR_const, hCg_const]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_err, hsum_w]
      field_simp [hη_pos.ne', hβ_pos.ne', hK_pos.ne']
    rw [hrhs_simp] at hgrad_thm
    have h1 : 8 * Lg / (βv * K) ≤ (8 * Lg * cη ^ 3 / cβ) * (K : ℝ) ^ (-2 * a) := by
      have heq : 8 * Lg / (βv * K) = (8 * Lg * cη ^ 3 / cβ) * (K : ℝ) ^ (-3 * a) := by
        rw [hβ_simp]
        have hpow : ((K : ℝ) ^ (3 * a - 1) * (K : ℝ))⁻¹ = (K : ℝ) ^ (-3 * a) := by
          rw [rpow_mul_self_inv_eq hK_pos]; congr 1; ring
        calc
          8 * Lg / (cβ / cη ^ 3 * (K : ℝ) ^ (3 * a - 1) * K)
              = (8 * Lg * cη ^ 3 / cβ) * ((K : ℝ) ^ (3 * a - 1) * K)⁻¹ := by
                field_simp [hcβ.ne', hcη.ne', hK_pos.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
          _ = (8 * Lg * cη ^ 3 / cβ) * (K : ℝ) ^ (-3 * a) := by rw [hpow]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith))
        (by positivity)
    have h2a : 16 * Lg / K ≤ 16 * Lg * (K : ℝ) ^ (-2 * a) := by
      rw [div_eq_mul_inv, ← real_rpow_eq_inv_of_neg_one hK_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith))
        (by positivity)
    have h2b : 4 / (ηv * βv * K) = (4 * cη ^ 2 / cβ) * (K : ℝ) ^ (-2 * a) := by
      rw [hηβ_simp]
      have hpow : ((K : ℝ) ^ (2 * a - 1) * (K : ℝ))⁻¹ = (K : ℝ) ^ (-2 * a) := by
        rw [rpow_mul_self_inv_eq hK_pos]; congr 1; ring
      calc
        4 / (cβ / cη ^ 2 * (K : ℝ) ^ (2 * a - 1) * K)
            = (4 * cη ^ 2 / cβ) * ((K : ℝ) ^ (2 * a - 1) * K)⁻¹ := by
              field_simp [hcβ.ne', hcη.ne', hK_pos.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
        _ = (4 * cη ^ 2 / cβ) * (K : ℝ) ^ (-2 * a) := by rw [hpow]
    have h3 : ηv * Lg / βv * sdbgdStepR Lf Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv)
        (fun _ ↦ ρv) (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 ≤
        (Lg * cη ^ 4 / cβ * cR) * (K : ℝ) ^ (-2 * a) := by
      have hmul := mul_le_mul_of_nonneg_left hR0 (by positivity : 0 ≤ ηv * Lg / βv)
      have hrew : ηv * Lg / βv * (cR * (K : ℝ) ^ (2 * a - 1)) =
          (Lg * cη ^ 4 / cβ * cR) * (K : ℝ) ^ (-2 * a) := by
        rw [hη_eq, hβ_simp]
        have hpow : (K : ℝ) ^ (-a) * (K : ℝ) ^ (2 * a - 1) / (K : ℝ) ^ (3 * a - 1) =
            (K : ℝ) ^ (-2 * a) := by
          rw [rpow_mul_rpow_add hK_pos, rpow_div_rpow_sub hK_pos]; congr 1; ring
        calc
          cη * (K : ℝ) ^ (-a) * Lg / (cβ / cη ^ 3 * (K : ℝ) ^ (3 * a - 1)) *
                (cR * (K : ℝ) ^ (2 * a - 1))
              = (Lg * cη ^ 4 / cβ * cR) *
                  ((K : ℝ) ^ (-a) * (K : ℝ) ^ (2 * a - 1) / (K : ℝ) ^ (3 * a - 1)) := by
                field_simp [hcβ.ne', hcη.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
          _ = (Lg * cη ^ 4 / cβ * cR) * (K : ℝ) ^ (-2 * a) := by rw [hpow]
      linarith
    have h4 : sdbgdStepCg Lg Gf σfSq σgSq (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
        (fun _ ↦ Bfv) (fun _ ↦ Bgv) 0 / βv ≤ (cη ^ 3 / cβ * cCg) * (K : ℝ) ^ (-2 * a) := by
      have hdiv := div_le_div_of_nonneg_right hCg0 hβ_pos.le
      have hrew : cCg * (K : ℝ) ^ (a - 1) / βv =
          (cη ^ 3 / cβ * cCg) * (K : ℝ) ^ (-2 * a) := by
        rw [hβ_simp]
        have hpow : (K : ℝ) ^ (a - 1) / (K : ℝ) ^ (3 * a - 1) = (K : ℝ) ^ (-2 * a) := by
          rw [rpow_div_rpow_sub hK_pos]; congr 1; ring
        calc
          cCg * (K : ℝ) ^ (a - 1) / (cβ / cη ^ 3 * (K : ℝ) ^ (3 * a - 1))
              = (cη ^ 3 / cβ * cCg) * ((K : ℝ) ^ (a - 1) / (K : ℝ) ^ (3 * a - 1)) := by
                field_simp [hcβ.ne', hcη.ne', (Real.rpow_pos_of_pos hK_pos _).ne']
          _ = (cη ^ 3 / cβ * cCg) * (K : ℝ) ^ (-2 * a) := by rw [hpow]
      linarith
    have hΔf_bd := mul_le_mul_of_nonneg_right h1 hΔf_nn
    have hΔg_bd := mul_le_mul_of_nonneg_right (show 16 * Lg / K + 4 / (ηv * βv * K) ≤
      (16 * Lg + 4 * cη ^ 2 / cβ) * (K : ℝ) ^ (-2 * a) by linarith) hΔg_nn
    have hCg_eq : (8 * Lg * cη ^ 3 / cβ) * (K : ℝ) ^ (-2 * a) * deltaF f x₀ +
        (16 * Lg + 4 * cη ^ 2 / cβ) * (K : ℝ) ^ (-2 * a) * deltaG g x₀ +
        2 * ((Lg * cη ^ 4 / cβ * cR) * (K : ℝ) ^ (-2 * a) +
          (cη ^ 3 / cβ * cCg) * (K : ℝ) ^ (-2 * a)) = Cg * (K : ℝ) ^ (-2 * a) := by
      dsimp only [Cg]; ring
    linarith

omit [MeasurableSpace H] [BorelSpace H] in
/-- Coercing a bounded measurable `ℕ`-valued random index `N ω < K` into `Fin K` preserves
measurability. -/
theorem measurable_finMk {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} {N : Ω → ℕ}
    (hN : Measurable N) (hlt : ∀ ω, N ω < K) :
    Measurable (fun ω ↦ (⟨N ω, hlt ω⟩ : Fin K)) :=
  measurable_to_countable' fun k ↦ by
    have : (fun ω ↦ (⟨N ω, hlt ω⟩ : Fin K)) ⁻¹' {k} = N ⁻¹' {k.1} := by
      ext ω; simp [Fin.ext_iff]
    rw [this]
    exact hN (measurableSet_singleton k.1)

omit [MeasurableSpace H] [BorelSpace H] in
/-- Coercing a bounded random index `N ω < K` into `Fin K` preserves independence from a
sub-σ-algebra `mℱ`. -/
theorem indep_finMk {Ω : Type*} {mΩ mℱ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {K : ℕ} {N : Ω → ℕ} (hlt : ∀ ω, N ω < K)
    (hind : @Indep Ω (MeasurableSpace.comap N inferInstance) mℱ mΩ P) :
    @Indep Ω (MeasurableSpace.comap (fun ω ↦ (⟨N ω, hlt ω⟩ : Fin K)) inferInstance) mℱ mΩ P := by
  refine indep_of_indep_of_le_left hind ?_
  rintro _ ⟨t, _, rfl⟩
  refine ⟨{n : ℕ | ∃ h : n < K, (⟨n, h⟩ : Fin K) ∈ t}, (Set.to_countable _).measurableSet, ?_⟩
  ext ω
  simp [hlt ω]

/-- **Horizon-Dependent Convergence Rates (Part 1 — `Asymptotics.IsBigO`):**
for any family of horizon-dependent runs indexed by `K : ℕ` satisfying the Part 1 schedule for
sufficiently large `K`, `\mathbb{E}[\|d_{N_K}\|^2] = O(K^{2a - 1})` and
`\mathbb{E}[\|\nabla g(x_{N_K})\|^2] = O(K^{-2a})` as `K → ∞`. -/
theorem horizonDependent_isBigO {P : Measure Ω} [IsProbabilityMeasure P]
    {μξ : Measure Ξ} {μζ : Measure Ζ} [IsProbabilityMeasure μξ] [IsProbabilityMeasure μζ]
    {f g : H → ℝ} {fStoc : Ξ → H → ℝ} {gStoc : Ζ → H → ℝ}
    {Lf Lg Gf σfSq σgSq : ℝ}
    (hprob : IsBilevelProblem μξ μζ f g fStoc gStoc)
    (hsmooth : HasSmoothBoundedVariance μξ μζ f g fStoc gStoc Lf Lg Gf σfSq σgSq)
    (hf_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ξ ↦ ∇ (fStoc p.2) p.1.1))
    (hg_meas : ∀ {S : Set H}, TopologicalSpace.IsSeparable S →
      StronglyMeasurable (fun p : ↥S × Ζ ↦ ∇ (gStoc p.2) p.1.1))
    (x₀ : H) {a cη cβ cρ cBf cBg : ℝ} (ha0 : 0 < a) (ha3 : a < 1 / 3)
    (hcη : 0 < cη) (hcβ : 0 < cβ) (hcρ : 0 < cρ) (hcBf : 0 < cBf) (hcBg : 0 < cBg)
    (ηv βv ρv : ℕ → ℝ) (Bfv Bgv : ℕ → ℕ)
    (ξ : ∀ K : ℕ, ℕ → Fin (Bfv K) → Ω → Ξ)
    (ζ : ∀ K : ℕ, ℕ → Fin (Bgv K) → Ω → Ζ)
    (hξ_meas : ∀ K k i, Measurable (ξ K k i))
    (hζ_meas : ∀ K k j, Measurable (ζ K k j))
    (hξ_law : ∀ K k i, P.map (ξ K k i) = μξ)
    (hζ_law : ∀ K k j, P.map (ζ K k j) = μζ)
    (hindep : ∀ K, iIndepFun (sdbgdSample (ξ K) (ζ K)) P)
    (N : ℕ → Ω → ℕ) (hN : ∀ K, 1 ≤ K → Measurable (N K))
    (hN_lt : ∀ K, 1 ≤ K → ∀ ω, N K ω < K)
    (hN_law : ∀ K, 1 ≤ K → ∀ k : Fin K, P {ω | N K ω = k.1} =
      ENNReal.ofReal ((ηv K * βv K) / ∑ _ ∈ Finset.range K, ηv K * βv K))
    (hN_indep : ∀ K, 1 ≤ K → Indep (MeasurableSpace.comap (N K) inferInstance)
      (sdbgdFiltration (ξ K) (ζ K) (hξ_meas K) (hζ_meas K) K) P)
    (hsched : ∀ᶠ K : ℕ in atTop,
      1 ≤ K ∧ ηv K = cη * (K : ℝ) ^ (-a) ∧ ηv K ≤ 1 / (2 * (Lf + 2 * Lg)) ∧
      βv K = cβ * (ηv K) ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ) ∧ βv K ≤ 1 ∧
      ρv K = cρ * (ηv K) ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ) ∧
      1 ≤ Bfv K ∧ 1 ≤ Bgv K ∧
      cBf * (ηv K) ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ) ≤ Bfv K ∧
      cBg * (ηv K) ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ) ≤ Bgv K) :
    ((fun K : ℕ ↦
        ∫ ω, ‖sdbgdAnalysisDir f g (fun _ ↦ βv K) (fun _ ↦ ρv K)
          (sdbgdIterates fStoc gStoc (fun _ ↦ ηv K) (fun _ ↦ βv K) (fun _ ↦ ρv K)
            (fun _ ↦ Bfv K) (fun _ ↦ Bgv K) (ξ K) (ζ K) x₀) (N K ω) ω‖ ^ 2 ∂P) =O[atTop]
      fun K : ℕ ↦ (K : ℝ) ^ (2 * a - 1)) ∧
    ((fun K : ℕ ↦
        ∫ ω, ‖∇ g (sdbgdIterates fStoc gStoc (fun _ ↦ ηv K) (fun _ ↦ βv K) (fun _ ↦ ρv K)
          (fun _ ↦ Bfv K) (fun _ ↦ Bgv K) (ξ K) (ζ K) x₀ (N K ω) ω)‖ ^ 2 ∂P) =O[atTop]
      fun K : ℕ ↦ (K : ℝ) ^ (-2 * a)) := by
  obtain ⟨Cd, Cg, _, _, hbound⟩ := horizonDependent_rates (Ω := Ω) hprob hsmooth hf_meas
    hg_meas x₀ ha0 ha3 hcη hcβ hcρ hcBf hcBg
  refine ⟨IsBigO.of_bound Cd ?_, IsBigO.of_bound Cg ?_⟩
  · filter_upwards [hsched] with K ⟨hK, hη1, hη2, hβ1, hβ2, hρ1, hBf1, hBg1, hBf2, hBg2⟩
    let N_K : Ω → Fin K := fun ω ↦ ⟨N K ω, hN_lt K hK ω⟩
    have hlaw : ∀ k : Fin K, P {ω | N_K ω = k} =
        ENNReal.ofReal ((ηv K * βv K) / ∑ _ ∈ Finset.range K, ηv K * βv K) := fun k ↦ by
      have hset : {ω | N_K ω = k} = {ω | N K ω = k.1} := by ext ω; simp [N_K, Fin.ext_iff]
      rw [hset]
      exact hN_law K hK k
    have h := (hbound P K hK (ηv K) (βv K) (ρv K) (Bfv K) (Bgv K) hη1 hη2 hβ1 hβ2 hρ1 hBf1 hBg1
      hBf2 hBg2 (ξ K) (ζ K) (hξ_meas K) (hζ_meas K) (hξ_law K) (hζ_law K) (hindep K) N_K
      (measurable_finMk (hN K hK) (hN_lt K hK)) hlaw
      (indep_finMk (hN_lt K hK) (hN_indep K hK))).1
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _)]
    exact h
  · filter_upwards [hsched] with K ⟨hK, hη1, hη2, hβ1, hβ2, hρ1, hBf1, hBg1, hBf2, hBg2⟩
    let N_K : Ω → Fin K := fun ω ↦ ⟨N K ω, hN_lt K hK ω⟩
    have hlaw : ∀ k : Fin K, P {ω | N_K ω = k} =
        ENNReal.ofReal ((ηv K * βv K) / ∑ _ ∈ Finset.range K, ηv K * βv K) := fun k ↦ by
      have hset : {ω | N_K ω = k} = {ω | N K ω = k.1} := by ext ω; simp [N_K, Fin.ext_iff]
      rw [hset]
      exact hN_law K hK k
    have h := (hbound P K hK (ηv K) (βv K) (ρv K) (Bfv K) (Bgv K) hη1 hη2 hβ1 hβ2 hρ1 hBf1 hBg1
      hBf2 hBg2 (ξ K) (ζ K) (hξ_meas K) (hζ_meas K) (hξ_law K) (hζ_law K) (hindep K) N_K
      (measurable_finMk (hN K hK) (hN_lt K hK)) hlaw
      (indep_finMk (hN_lt K hK) (hN_indep K hK))).2
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _)]
    exact h

end HorizonDependent

end Papers.arxiv_2609_06580

end

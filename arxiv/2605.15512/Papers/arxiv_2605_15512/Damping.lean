module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15512.Framework

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Admissible Damping Schedule

Verification that the canonical damping sequence
`r_t = 1 - 1 / ((t + 1) * (log (t + 3)) ^ (1 + δ))` (`\label{eq:r_t}`) for `δ > 0` satisfies
Condition 1 (`\label{cond:r_t}`), corresponding to `\label{lemma:damping}` of
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512`).

## Main declarations

- `Papers.«arxiv-2605.15512».paperDamping`: canonical damping schedule (`\label{eq:r_t}`).
- `Papers.«arxiv-2605.15512».paperDamping_mem_Ioo`: strict `(0, 1)` bounds for all `t`.
- `Papers.«arxiv-2605.15512».summable_one_sub_paperDamping`: summability of `1 - r_t`.
- `Papers.«arxiv-2605.15512».isAdmissibleDamping_paperDamping`: `\label{lemma:damping}`.

## Source correspondence

- `unified.tex` (`arXiv:2605.15512`): `\label{eq:r_t}`, `\label{lemma:damping}`.
-/

public section

namespace Papers.arxiv_2605_15512

/-- Explicit damping schedule `r_t = 1 - 1 / ((t + 1) * (Real.log (t + 3)) ^ (1 + δ))` from
`\label{eq:r_t}` (`unified.tex:209`). -/
noncomputable def paperDamping (δ : ℝ) (t : ℕ) : ℝ :=
  1 - 1 / (((t : ℝ) + 1) * (Real.log ((t : ℝ) + 3)) ^ (1 + δ))

theorem paperDamping_def (δ : ℝ) (t : ℕ) :
    paperDamping δ t = 1 - 1 / (((t : ℝ) + 1) * (Real.log ((t : ℝ) + 3)) ^ (1 + δ)) := by
  simp [paperDamping]

private lemma one_lt_log_add_three (t : ℕ) : 1 < Real.log ((t : ℝ) + 3) := by
  have h_e : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h_e
  have hle : (3 : ℝ) ≤ (t : ℝ) + 3 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  exact h1.trans_le (Real.log_le_log (by norm_num) hle)

/-- For every `δ > 0` and `t : ℕ`, `paperDamping δ t ∈ (0, 1)`. -/
theorem paperDamping_mem_Ioo {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    paperDamping δ t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlog : 1 < Real.log ((t : ℝ) + 3) := one_lt_log_add_three t
  have hrpow : 1 < (Real.log ((t : ℝ) + 3)) ^ (1 + δ) := Real.one_lt_rpow hlog (by linarith)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hden : 1 < ((t : ℝ) + 1) * (Real.log ((t : ℝ) + 3)) ^ (1 + δ) :=
    lt_of_lt_of_le hrpow (le_mul_of_one_le_left (by positivity) ht1)
  have hfrac_pos : 0 < 1 / (((t : ℝ) + 1) * (Real.log ((t : ℝ) + 3)) ^ (1 + δ)) := by positivity
  have hfrac_lt : 1 / (((t : ℝ) + 1) * (Real.log ((t : ℝ) + 3)) ^ (1 + δ)) < 1 :=
    div_lt_one (by linarith) |>.mpr hden
  rw [paperDamping_def]
  exact ⟨by linarith, by linarith⟩

/-- Summability of `∑_{t ≥ 0} (1 - r_t)` for `r_t = paperDamping δ t` (`δ > 0`), proved via the
Cauchy condensation test. -/
theorem summable_one_sub_paperDamping {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun t : ℕ ↦ 1 - paperDamping δ t) := by
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else 1 / ((n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ (1 + δ))
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ by
    dsimp [u]
    split_ifs with hn
    · exact le_rfl
    · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
      positivity
  have hu_mono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → u n ≤ u m := by
    intro m n hm hmn
    have hm_ne : m ≠ 0 := hm.ne'
    have hn_ne : n ≠ 0 := (hm.trans_le hmn).ne'
    dsimp [u]
    simp only [hn_ne, hm_ne, ↓reduceIte]
    have hlog_m : 1 < Real.log ((m : ℝ) + 2) := by
      have : (3 : ℝ) ≤ (m : ℝ) + 2 := by
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
        linarith
      have h_e : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : 1 < Real.log 3 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) h_e
      exact h1.trans_le (Real.log_le_log (by norm_num) this)
    have hlog_le : Real.log ((m : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hrpow_le :
        (Real.log ((m : ℝ) + 2)) ^ (1 + δ) ≤ (Real.log ((n : ℝ) + 2)) ^ (1 + δ) :=
      Real.rpow_le_rpow (by linarith) hlog_le (by linarith)
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_mul (Nat.cast_le.mpr hmn) hrpow_le (by positivity) (by positivity)
  have hcond_sum : Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * u (2 ^ k)) := by
    let C : ℝ := (Real.log 2) ^ (-(1 + δ))
    have hp_sum : Summable (fun k : ℕ ↦ C * (1 / (k : ℝ) ^ (1 + δ))) :=
      (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left C
    rw [← summable_nat_add_iff 1] at hp_sum ⊢
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (by norm_num) _) (hu_nonneg _)) (fun k ↦ ?_) hp_sum
    have hpow_ne : (2 : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    dsimp [u]
    simp only [hpow_ne, ↓reduceIte]
    have h2k_eq :
        (2 : ℝ) ^ (k + 1) *
            (1 / (((2 ^ (k + 1) : ℕ) : ℝ) * (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ (1 + δ))) =
          1 / (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ (1 + δ) := by
      have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
      rw [hcast]
      field_simp
    rw [h2k_eq]
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) := by
      calc ((k + 1 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (k + 1)) := by rw [Real.log_pow]
        _ = Real.log (((2 ^ (k + 1) : ℕ) : ℝ)) := by push_cast; rfl
        _ ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by linarith)
    have hrpow_ge :
        (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ (1 + δ) ≤
          (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ (1 + δ) :=
      Real.rpow_le_rpow (mul_nonneg hk_pos.le hlog2_pos.le) hlog_ge (by linarith)
    calc 1 / (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 2)) ^ (1 + δ)
        ≤ 1 / (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ (1 + δ) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos (mul_pos hk_pos hlog2_pos) _) hrpow_ge
      _ = C * (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + δ)) := by
          dsimp [C]
          rw [Real.mul_rpow hk_pos.le hlog2_pos.le, Real.rpow_neg hlog2_pos.le]
          ring
  have hu_sum : Summable u := (summable_condensed_iff_of_nonneg hu_nonneg hu_mono).mp hcond_sum
  have hshift := (summable_nat_add_iff 1).mpr hu_sum
  refine hshift.congr fun t ↦ ?_
  simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, paperDamping_def,
    sub_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- **Lemma (`\label{lemma:damping}`):** for any `δ > 0`, the damping schedule
`paperDamping δ` satisfies Condition 1 (`IsAdmissibleDamping`). -/
theorem isAdmissibleDamping_paperDamping {δ : ℝ} (hδ : 0 < δ) :
    IsAdmissibleDamping (paperDamping δ) := by
  rw [isAdmissibleDamping_iff]
  have hmem : ∀ t, paperDamping δ t ∈ Set.Ioo (0 : ℝ) 1 := paperDamping_mem_Ioo hδ
  refine ⟨fun t ↦ Set.Ioo_subset_Ioc_self (hmem t), ?_⟩
  have hsub_sum : Summable (fun t ↦ -(1 - paperDamping δ t)) :=
    (summable_one_sub_paperDamping hδ).neg
  have hlog_sum : Summable (fun t ↦ Real.log (paperDamping δ t)) := by
    refine (Real.summable_log_one_add_of_summable hsub_sum).congr fun t ↦ ?_
    ring_nf
  have hprod : HasProd (paperDamping δ) (Real.exp (∑' t, Real.log (paperDamping δ t))) :=
    Real.hasProd_of_hasSum_log (fun t ↦ (hmem t).1) hlog_sum.hasSum
  refine ⟨Real.exp (∑' t, Real.log (paperDamping δ t)), ⟨Real.exp_pos _, ?_⟩, hprod⟩
  rw [Real.exp_le_one_iff]
  exact tsum_nonpos fun t ↦ (Real.log_neg (hmem t).1 (hmem t).2).le

end Papers.arxiv_2605_15512

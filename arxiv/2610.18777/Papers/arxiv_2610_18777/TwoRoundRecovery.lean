module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.TwoRoundRecoveryCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Round Layer-Recovery Algorithm: Main Proposition `prop:two-round-layer-recovery`

Formalizes Proposition `prop:two-round-layer-recovery` (`k-round-lb-updated.tex:1039-1269`) of
"Bipartite Matching with Few Rounds of Demand Queries" (`arXiv:2610.18777`):

- Combines the two-stage factorization (`layeredConfigDist_factor`) with the Stage-1, Stage-2, and
  Stage-3 concentration bounds (`prob_not_GoodA_le`, `prob_acceptedSetA_small_le`,
  `prob_round2_matched_small_le`) to show that `twoRoundRecoveryAlg` outputs a valid matching of
  size `Ω(n^{3/4} / log n)` — and hence an `O(n^{1/4} log n)`-approximation — with probability at
  least `1 - n^{-c}` on `layeredConfigDist (k := 2)` with dense-layer mass `a₀ n^{-1/4}`.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Probability.PMF
open scoped BigOperators

/-- For any `A, B > 0` and `d : ℝ`, `exp (-A * n^{1/4}) ≤ B * n^{-d}` for all sufficiently large
`n`. -/
private theorem exists_exp_neg_rpow_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (d : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Real.exp (-A * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ B * (n : ℝ) ^ (-d) := by
  let K : ℕ := Nat.ceil (4 * max d 0 + 4) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_ge : 4 * d + 4 ≤ (K : ℝ) := by
    have h1 := Nat.le_ceil (4 * max d 0 + 4)
    have h2 : d ≤ max d 0 := le_max_left d 0
    have h3 : (Nat.ceil (4 * max d 0 + 4) : ℝ) + 1 = (K : ℝ) := by simp [K]
    linarith
  let C0 : ℝ := ((K : ℝ) / A) ^ K / B
  let N : ℕ := max 2 (Nat.ceil C0 + 1)
  refine ⟨N, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 2 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hC0_le : C0 ≤ (n : ℝ) := by
    have h1 : C0 ≤ (Nat.ceil C0 : ℝ) := Nat.le_ceil C0
    have h2 : Nat.ceil C0 + 1 ≤ n := (le_max_right 2 _).trans hn
    have h3 : (Nat.ceil C0 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  set u : ℝ := A * (n : ℝ) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := by positivity
  have h1 : (u / (K : ℝ)) ^ K ≤ Real.exp u := by
    calc
      (u / (K : ℝ)) ^ K ≤ (u / (K : ℝ) + 1) ^ K :=
            pow_le_pow_left₀ (by positivity) (by linarith) K
      _ ≤ (Real.exp (u / (K : ℝ))) ^ K :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) K
      _ = Real.exp ((K : ℝ) * (u / (K : ℝ))) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp u := by congr 1; field_simp [hK_pos.ne']
  have hexp_le : Real.exp (-u) ≤ ((K : ℝ) / A) ^ K * (n : ℝ) ^ (-((K : ℝ) / 4)) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp u)⁻¹ ≤ ((u / (K : ℝ)) ^ K)⁻¹ := inv_anti₀ (by positivity) h1
    refine hinv.trans_eq ?_
    have hrp : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ K = (n : ℝ) ^ ((K : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) K, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    rw [← inv_pow, inv_div, div_pow, show u = A * (n : ℝ) ^ (1 / 4 : ℝ) from rfl,
      mul_pow, hrp, Real.rpow_neg hn_pos.le]
    field_simp [hA.ne', (Real.rpow_pos_of_pos hn_pos _).ne']
    rw [← mul_pow, mul_div_cancel₀ _ hA.ne']
  have hpow_le : (n : ℝ) ^ (-((K : ℝ) / 4)) ≤ (n : ℝ) ^ (-d - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hfin : ((K : ℝ) / A) ^ K * (n : ℝ) ^ (-d - 1) ≤ B * (n : ℝ) ^ (-d) := by
    have hsplit : (n : ℝ) ^ (-d - 1) = (n : ℝ) ^ (-d) * (n : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one]
    rw [hsplit]
    have hC : ((K : ℝ) / A) ^ K * (n : ℝ)⁻¹ ≤ B := by
      rw [mul_inv_le_iff₀ hn_pos]
      have : ((K : ℝ) / A) ^ K = B * C0 := by dsimp only [C0]; field_simp [hB.ne']
      nlinarith
    calc
      ((K : ℝ) / A) ^ K * ((n : ℝ) ^ (-d) * (n : ℝ)⁻¹)
          = (((K : ℝ) / A) ^ K * (n : ℝ)⁻¹) * (n : ℝ) ^ (-d) := by ring
      _ ≤ B * (n : ℝ) ^ (-d) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hn_pos.le _)
  have hneg : -A * (n : ℝ) ^ (1 / 4 : ℝ) = -u := by dsimp only [u]; ring
  rw [hneg]
  exact hexp_le.trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hfin)

/-- Elementary logarithmic growth bound: for any `x > 0` and `γ > 0`, `log x ≤ x ^ γ / γ`. -/
private theorem log_le_rpow_div {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    Real.log x ≤ x ^ γ / γ := by
  have h1 : Real.log (x ^ γ) ≤ x ^ γ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx γ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀' hγ]
  linarith

/-- Parameter-bound package for `prop_two_round_layer_recovery`, factored out so the main theorem
body keeps a small local context and avoids `whnf` overhead. -/
private lemma twoRoundRecovery_params {a₀ c : ℝ} (ha₀ : 0 < a₀) (hc : 0 < c) :
    let c₁ : ℝ := 1 / (4 * (4 * a₀ + 3))
    let C_sz : ℝ := c₁ / (8192 * (c + 6))
    ∃ N_p : ℕ, 16 ≤ N_p ∧ ∀ {n : ℕ}, N_p ≤ n →
      let α : ℝ := a₀ * (n : ℝ) ^ (-(1 / 4 : ℝ))
      let t : ℕ := Nat.ceil ((c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))
      let g : ℕ := (n / 2) / t
      let ℓ : ℕ := Nat.floor (c₁ * (n : ℝ) ^ (1 / 4 : ℝ))
      0 ≤ α ∧ (2 : ℝ) * α ≤ 1 / 4 ∧ 1 ≤ t ∧ 1 ≤ g ∧ 1 ≤ ℓ ∧
      (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) ∧ g * t ≤ n / 2 ∧
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ (g : ℝ) ∧ (g : ℝ) ≤ (n : ℝ) ∧
      C_sz * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ)) ≤ (g : ℝ) * (ℓ : ℝ) / 512 ∧
      (g : ℝ) * (ℓ : ℝ) ≤ (n : ℝ) / 2 ∧
      ((4 * a₀ + 2) * (n : ℝ) ^ (3 / 4 : ℝ) + 1) * (ℓ : ℝ) ≤ (n : ℝ) / 2 ∧
      (n : ℝ) ^ (5 / 8 : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 32 := by
  intro c₁ C_sz
  have hc₁ : 0 < c₁ := by positivity
  let M_poly : ℝ :=
    max (max ((8 * a₀) ^ 4) ((2 / c₁) ^ 4))
        (max ((32 * (c + 6)) ^ 16)
             (max ((384 * (c + 6)) ^ 16)
                  ((16 * 512 * (c + 6) / c₁) ^ 16)))
  refine ⟨max 16 (Nat.ceil M_poly + 1), le_max_left _ _, fun {n} hn ↦ ?_⟩
  have hn16_nat : 16 ≤ n := le_trans (le_max_left 16 _) hn
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    simpa [Real.log_exp] using this
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hM_le : M_poly ≤ (n : ℝ) := by
    have h1 : M_poly ≤ (Nat.ceil M_poly : ℝ) := Nat.le_ceil M_poly
    have h2 : Nat.ceil M_poly + 1 ≤ n := le_trans (le_max_right 16 _) hn
    have h3 : (Nat.ceil M_poly : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_le_16 : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have := log_le_rpow_div hn_pos (by norm_num : (0 : ℝ) < 1 / 16)
    linarith [show (n : ℝ) ^ (1 / 16 : ℝ) / (1 / 16 : ℝ) = 16 * (n : ℝ) ^ (1 / 16 : ℝ) by ring]
  have hroot4 : ∀ {x : ℝ}, 0 ≤ x → x ^ 4 ≤ (n : ℝ) → x ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    intro x hx hle
    have h := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx] at h
    have hexp : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h
  have hroot16 : ∀ {x : ℝ}, 0 ≤ x → x ^ 16 ≤ (n : ℝ) → x ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    intro x hx hle
    have h := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_natCast x 16, ← Real.rpow_mul hx] at h
    have hexp : ((16 : ℕ) : ℝ) * (1 / 16 : ℝ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h
  have h8a_le : 8 * a₀ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    hroot4 (by positivity) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_le)
  have h2c1_le : 2 / c₁ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    hroot4 (by positivity) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM_le)
  have h32c_le : 32 * (c + 6) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    hroot16 (by positivity) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_le)
  have h384c_le : 384 * (c + 6) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    hroot16 (by positivity)
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM_le)
  have h512c_le : 16 * 512 * (c + 6) / c₁ ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    hroot16 (by positivity)
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        hM_le)
  dsimp only
  set α : ℝ := a₀ * (n : ℝ) ^ (-(1 / 4 : ℝ))
  set t : ℕ := Nat.ceil ((c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))
  set g : ℕ := (n / 2) / t
  set ℓ : ℕ := Nat.floor (c₁ * (n : ℝ) ^ (1 / 4 : ℝ))
  have hα0 : 0 ≤ α := by positivity
  have h2α_quarter : (2 : ℝ) * α ≤ 1 / 4 := by
    dsimp only [α]
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have ht_ge : (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn_gt1.le (by norm_num)
  have hc6_sq : (1 : ℝ) ≤ (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
  have hc6_log : (1 : ℝ) ≤ (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by nlinarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := hc6_log.trans ht_ge
    exact_mod_cast this
  have ht_le_2 : (t : ℝ) ≤ 2 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one
      (show 0 ≤ (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) by positivity)
    linarith
  have ht_le_34 : (t : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hprod : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) ≤
        (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
    have h1 : (t : ℝ) ≤ 2 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) :=
      ht_le_2.trans (mul_le_mul_of_nonneg_left hlog_le_16 (by positivity))
    calc
      (t : ℝ) ≤ 2 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) := h1
      _ = (32 * (c + 6)) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_right h32c_le (by positivity)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hprod
  have hgt : g * t ≤ n / 2 := Nat.div_mul_le_self (n / 2) t
  have hℓ_le : (ℓ : ℝ) ≤ c₁ * (n : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have h2_le_c1n : (2 : ℝ) ≤ c₁ * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2c1_le hc₁.le
    rwa [mul_div_cancel₀ _ hc₁.ne'] at this
  have hℓ_ge : (c₁ / 2) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (ℓ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c₁ * (n : ℝ) ^ (1 / 4 : ℝ))
    linarith
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hg_ge_ratio :
      (n : ℝ) / (8 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) ≤ (g : ℝ) := by
    have hdiv : n / 2 < (g + 1) * t := by
      have h1 := Nat.div_add_mod (n / 2) t
      have h2 := Nat.mod_lt (n / 2) (by omega : 0 < t)
      dsimp only [g]; nlinarith
    have hhalf : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
      have h1 : n ≤ 2 * (n / 2) + 1 := by omega
      have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hcast : ((n / 2 : ℕ) : ℝ) ≤ ((g : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hdiv.le
    have ht_le_n12 : (t : ℝ) ≤ (n : ℝ) / 12 := by
      have hp : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) ≤
          (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hn_gt1.le
          (by norm_num : (1 / 2 : ℝ) + 1 / 16 + 1 / 16 ≤ 1)).trans (by rw [Real.rpow_one])
      have h12t : 12 * (t : ℝ) ≤ (n : ℝ) := by
        have h1 : (t : ℝ) ≤ 2 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) :=
          ht_le_2.trans (mul_le_mul_of_nonneg_left hlog_le_16 (by positivity))
        calc
          12 * (t : ℝ)
              ≤ 12 * (2 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = (384 * (c + 6)) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
          _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) :=
                mul_le_mul_of_nonneg_right h384c_le (by positivity)
          _ = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by ring
          _ ≤ (n : ℝ) := hp
      linarith
    have hgt_ge : (n : ℝ) / 4 ≤ (g : ℝ) * (t : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have hg_mul := mul_le_mul_of_nonneg_left ht_le_2 (Nat.cast_nonneg (α := ℝ) g)
    linarith
  have hg_ge_14 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (g : ℝ) := by
    have hden : 8 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
        (n : ℝ) := by
      have hp : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) *
          (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hn_gt1.le
          (by norm_num : (1 / 16 : ℝ) + 1 / 16 + 1 / 2 + 1 / 4 ≤ 1)).trans (by rw [Real.rpow_one])
      have hnn : 0 ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _))
          (Real.rpow_nonneg hn_pos.le _)
      have h128 : 128 * (c + 6) ≤ 384 * (c + 6) := by linarith
      calc
        8 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
            ≤ 8 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) *
                (n : ℝ) ^ (1 / 4 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hlog_le_16
                (show 0 ≤ 8 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) by positivity)
              exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hn_pos.le _)
        _ = (128 * (c + 6)) *
              ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (384 * (c + 6)) *
              ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right h128 hnn
        _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) *
              ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right h384c_le hnn
        _ = (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) *
              (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ (n : ℝ) := hp
    have hdiv : (n : ℝ) ^ (1 / 4 : ℝ) ≤
        (n : ℝ) / (8 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact hdiv.trans hg_ge_ratio
  have hg1 : 1 ≤ g := by
    have : (1 : ℝ) ≤ (g : ℝ) := (Real.one_le_rpow hn_gt1.le (by norm_num)).trans hg_ge_14
    exact_mod_cast this
  have hg_le_n : (g : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (Nat.div_le_self (n / 2) t) (Nat.div_le_self n 2)
  have hgl_ge : (c₁ / (16 * (c + 6))) * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ)) ≤
      (g : ℝ) * (ℓ : ℝ) := by
    have hprod := mul_le_mul hg_ge_ratio hℓ_ge (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) hprod
    have hrp : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_one_add' hn_pos.le (by norm_num),
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      norm_num
    calc
      c₁ / (16 * (c + 6)) * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ))
          = c₁ / (16 * (c + 6)) *
              (((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) / Real.log (n : ℝ)) := by
            rw [hrp]
      _ = (n : ℝ) / (8 * (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) *
            (c₁ / 2 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            field_simp [(Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)).ne', hlog_pos.ne']
            ring
  have hCsz_le : C_sz * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ)) ≤ (g : ℝ) * (ℓ : ℝ) / 512 := by
    have hC_eq : C_sz = (c₁ / (16 * (c + 6))) / 512 := by
      dsimp only [C_sz]; field_simp [show (c + 6 : ℝ) ≠ 0 by positivity]; ring
    rw [hC_eq]; linarith
  have hgl_le_half : (g : ℝ) * (ℓ : ℝ) ≤ (n : ℝ) / 2 := by
    have hgt_r : (g : ℝ) * (t : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) * ((g : ℝ) * (t : ℝ)) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_left 2 hgt).trans (Nat.mul_div_le n 2)
      linarith
    have hℓ_le_t : (ℓ : ℝ) ≤ (t : ℝ) := by
      have hc1_le1 : c₁ ≤ 1 := by dsimp only [c₁]; rw [div_le_one (by positivity)]; linarith
      have hrp : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
      have h1 : (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        hℓ_le.trans (mul_le_mul hc1_le1 hrp (Real.rpow_nonneg hn_pos.le _) zero_le_one |>.trans
          (by rw [one_mul]))
      have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
        have ha : (1 : ℝ) ≤ (c + 6) * Real.log (n : ℝ) := by nlinarith
        calc
          (n : ℝ) ^ (1 / 2 : ℝ) = 1 * (n : ℝ) ^ (1 / 2 : ℝ) := (one_mul _).symm
          _ ≤ ((c + 6) * Real.log (n : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hn_pos.le _)
          _ = (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by ring
      exact (h1.trans h2).trans ht_ge
    exact (mul_le_mul_of_nonneg_left hℓ_le_t (Nat.cast_nonneg g)).trans hgt_r
  have hbl : ((4 * a₀ + 2) * (n : ℝ) ^ (3 / 4 : ℝ) + 1) * (ℓ : ℝ) ≤ (n : ℝ) / 2 := by
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hn_gt1.le (by norm_num)
    have hprod : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul : ((4 * a₀ + 2) * (n : ℝ) ^ (3 / 4 : ℝ) + 1) * (ℓ : ℝ) ≤
        ((4 * a₀ + 3) * (n : ℝ) ^ (3 / 4 : ℝ)) * (c₁ * (n : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul (by linarith) hℓ_le (Nat.cast_nonneg _) (by positivity)
    have heq : ((4 * a₀ + 3) * (n : ℝ) ^ (3 / 4 : ℝ)) * (c₁ * (n : ℝ) ^ (1 / 4 : ℝ)) =
        (n : ℝ) / 4 := by
      have hc1_mul : (4 * a₀ + 3) * c₁ = 1 / 4 := by
        dsimp only [c₁]; field_simp [show (4 * a₀ + 3 : ℝ) ≠ 0 by positivity]
      calc
        ((4 * a₀ + 3) * (n : ℝ) ^ (3 / 4 : ℝ)) * (c₁ * (n : ℝ) ^ (1 / 4 : ℝ))
            = ((4 * a₀ + 3) * c₁) * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (1 / 4) * (n : ℝ) := by rw [hc1_mul, hprod]
        _ = (n : ℝ) / 4 := by ring
    linarith
  have hm_ge_58 : (n : ℝ) ^ (5 / 8 : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 32 := by
    have hp : (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) =
        (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    have hden : (n : ℝ) ^ (5 / 8 : ℝ) * Real.log (n : ℝ) ≤
        (c₁ / (512 * (c + 6))) * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have h3 : (n : ℝ) ^ (5 / 8 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) *
          (512 * (c + 6) / c₁) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        calc
          (n : ℝ) ^ (5 / 8 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) * (512 * (c + 6) / c₁)
              = (16 * 512 * (c + 6) / c₁) * ((n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by
                ring
          _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) * ((n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) :=
                mul_le_mul_of_nonneg_right h512c_le (by positivity)
          _ = (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by ring
          _ = (n : ℝ) ^ (3 / 4 : ℝ) := hp
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ c₁ / (512 * (c + 6)) by positivity)
      have h5 : c₁ / (512 * (c + 6)) *
          ((n : ℝ) ^ (5 / 8 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) * (512 * (c + 6) / c₁)) =
          (n : ℝ) ^ (5 / 8 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) := by
        field_simp [hc₁.ne', show (c + 6 : ℝ) ≠ 0 by positivity]
      have h6 : (n : ℝ) ^ (5 / 8 : ℝ) * Real.log (n : ℝ) ≤
          (n : ℝ) ^ (5 / 8 : ℝ) * (16 * (n : ℝ) ^ (1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le_16 (by positivity)
      linarith
    have hdiv : (n : ℝ) ^ (5 / 8 : ℝ) ≤
        (c₁ / (512 * (c + 6))) * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log (n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]; exact hden
    have h32 : c₁ / (512 * (c + 6)) = (c₁ / (16 * (c + 6))) / 32 := by
      field_simp [show (c + 6 : ℝ) ≠ 0 by positivity]; ring
    rw [h32] at hdiv
    linarith [hgl_ge]
  exact ⟨hα0, h2α_quarter, ht1, hg1, hℓ1, ht_ge, ht_le_34, hgt, hg_ge_14, hg_le_n,
    hCsz_le, hgl_le_half, hbl, hm_ge_58⟩

/-- **Proposition `prop:two-round-layer-recovery`** (`k-round-lb-updated.tex:1039-1269`):
On the 3-layer distribution `layeredConfigDist (k := 2)` with dense-layer probabilities
`Pr[v ∈ T₀] = Pr[v ∈ T₁] = a₀ n^{-1/4}` and `Pr[v ∈ T₂] = 1 - 2 a₀ n^{-1/4}`, for any fixed
`a₀ > 0` and high-probability exponent `c > 0`, there exist `C_sz > 0` and `N₀ ≥ 2` such that for
all `n ≥ N₀`, a two-round randomised demand-query algorithm using at most `n` demand queries per
round always outputs a valid matching and achieves size at least `C_sz * (n^{3/4} / log n)` — and
consequently an `O(n^{1/4} log n)`-approximation — with probability at least `1 - n^{-c}` over the
joint distribution of the graph and the algorithm's randomness. -/
theorem prop_two_round_layer_recovery {a₀ c : ℝ} (ha₀ : 0 < a₀) (hc : 0 < c) :
    ∃ (C_sz : ℝ) (N₀ : ℕ), 0 < C_sz ∧ 2 ≤ N₀ ∧
      ∀ {n : ℕ} (_hn : N₀ ≤ n) (hn1 : 1 ≤ n),
        let α : ℝ := a₀ * (n : ℝ) ^ (-(1 / 4 : ℝ))
        ∃ (hα0 : 0 ≤ α) (h2α : (2 : ℝ) * α ≤ 1)
          (Ω : Type) (_ : Fintype Ω)
          (A : RandDemandAlg n 2 n Ω (Finset (Fin n × Fin n))),
          A.AlwaysValid ∧
          let μ := (layeredConfigDist (n := n) (k := 2) hn1 α hα0 h2α).bind fun cfg ↦
            A.dist.map fun ω ↦ (cfg, ω)
          1 - (n : ℝ) ^ (-c) ≤
            pmfProb μ {p |
              C_sz * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log n) ≤
                (validMatchingSize p.1.graph ((A.alg p.2).eval p.1.graph) : ℝ) ∧
              (maxMatchingSize p.1.graph : ℝ) /
                  ((1 / C_sz) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log n)) ≤
                (validMatchingSize p.1.graph ((A.alg p.2).eval p.1.graph) : ℝ)} := by
  classical
  let c₁ : ℝ := 1 / (4 * (4 * a₀ + 3))
  have hc₁ : 0 < c₁ := by positivity
  let C_sz : ℝ := c₁ / (8192 * (c + 6))
  have hCsz : 0 < C_sz := by positivity
  obtain ⟨N_p, hNp16, hNp⟩ := twoRoundRecovery_params ha₀ hc
  obtain ⟨N_e1, _, hN_e1⟩ := exists_exp_neg_rpow_le (A := 8 * a₀ ^ 2) (B := 1 / 6)
    (by positivity) (by norm_num) c
  obtain ⟨N_e2, _, hN_e2⟩ := exists_exp_neg_rpow_le (A := 2) (B := 1 / 6)
    (by norm_num) (by norm_num) (c + 1)
  obtain ⟨N_e4, _, hN_e4⟩ := exists_exp_neg_rpow_le (A := 1 / 32) (B := 1 / 6)
    (by norm_num) (by norm_num) c
  obtain ⟨N_e5, _, hN_e5⟩ := exists_exp_neg_rpow_le (A := 1 / 512) (B := 1 / 6)
    (by norm_num) (by norm_num) c
  obtain ⟨N_e6, _, hN_e6⟩ := exists_exp_neg_rpow_le (A := 1 / 128) (B := 1 / 6)
    (by norm_num) (by norm_num) c
  let N₀ : ℕ :=
    max N_p (max (max N_e1 N_e2) (max N_e4 (max N_e5 N_e6)))
  refine ⟨C_sz, N₀, hCsz, le_trans (by omega : 2 ≤ 16) (le_trans hNp16 (le_max_left _ _)),
    fun {n} hn hn1 ↦ ?_⟩
  have hn_p : N_p ≤ n := le_trans (le_max_left _ _) hn
  have hn16_nat : 16 ≤ n := le_trans hNp16 hn_p
  have hn2 : 2 ≤ n := by omega
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  obtain ⟨hα0, h2α_quarter, ht1, hg1, hℓ1, ht_ge, ht_le_34, hgt, hg_ge_14, hg_le_n,
    hCsz_le, hgl_le_half, hbl, hm_ge_58⟩ := hNp hn_p
  set α : ℝ := a₀ * (n : ℝ) ^ (-(1 / 4 : ℝ))
  have h2α : (2 : ℝ) * α ≤ 1 := by linarith
  set t : ℕ := Nat.ceil ((c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))
  set g : ℕ := (n / 2) / t
  set ℓ : ℕ := Nat.floor (c₁ * (n : ℝ) ^ (1 / 4 : ℝ))
  refine ⟨hα0, h2α, TwoRoundTape n g ℓ, inferInstance,
    twoRoundRecoveryAlg (g := g) (t := t) (ℓ := ℓ) hn1 hgt,
    twoRoundRecoveryAlg_alwaysValid hn1 ht1 hgt, ?_⟩
  set A := twoRoundRecoveryAlg (g := g) (t := t) (ℓ := ℓ) hn1 hgt
  set μ := (layeredConfigDist (n := n) (k := 2) hn1 α hα0 h2α).bind fun cfg ↦
    A.dist.map fun ω ↦ (cfg, ω)
  set Target : Set (LayeredConfig n 2 × TwoRoundTape n g ℓ) :=
    {p | C_sz * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log n) ≤
          (validMatchingSize p.1.graph ((A.alg p.2).eval p.1.graph) : ℝ) ∧
        (maxMatchingSize p.1.graph : ℝ) /
            ((1 / C_sz) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log n)) ≤
          (validMatchingSize p.1.graph ((A.alg p.2).eval p.1.graph) : ℝ)}
  have hcomp := pmfProb_compl μ Target
  suffices hbad : pmfProb μ Targetᶜ ≤ (n : ℝ) ^ (-c) by linarith
  have hBad_sub : Targetᶜ ⊆
      {p : LayeredConfig n 2 × TwoRoundTape n g ℓ |
        (((A.alg p.2).eval p.1.graph).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 512} := by
    intro ⟨cfg, ω⟩ hp
    by_contra hgt_sz
    simp only [Set.mem_ofPred_eq, not_le] at hgt_sz
    apply hp
    have hval := twoRoundRecoveryDet_eval ht1 hgt cfg.graph ω
    have hvs : (validMatchingSize cfg.graph ((A.alg ω).eval cfg.graph) : ℝ) =
        (((A.alg ω).eval cfg.graph).card : ℝ) := by
      dsimp only [A]
      rw [twoRoundRecoveryAlg_alg, validMatchingSize_eq_card hval.1]
    simp only [Target, Set.mem_ofPred_eq]
    rw [hvs]
    have hsz : C_sz * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log n) ≤
        (((A.alg ω).eval cfg.graph).card : ℝ) := by
      linarith [hCsz_le]
    refine ⟨hsz, ?_⟩
    have hmax_le_n : (maxMatchingSize cfg.graph : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast maxMatchingSize_le_n cfg.graph
    have hden_pos : 0 < (1 / C_sz) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log n) := by positivity
    have happrox_eq : (n : ℝ) / ((1 / C_sz) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log n)) =
        C_sz * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log n) := by
      have hrp : (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_one_add' hn_pos.le (by norm_num)]
        norm_num
      calc
        (n : ℝ) / ((1 / C_sz) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log n))
            = C_sz * (((n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) / Real.log n) := by
              field_simp [hCsz.ne', hlog_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)).ne']
        _ = C_sz * ((n : ℝ) ^ (3 / 4 : ℝ) / Real.log n) := by rw [hrp]
    exact ((div_le_div_of_nonneg_right hmax_le_n hden_pos.le).trans_eq happrox_eq).trans hsz
  refine (pmfProb_mono μ hBad_sub).trans ?_
  set Bad : Set (LayeredConfig n 2 × TwoRoundTape n g ℓ) :=
    {p | (((A.alg p.2).eval p.1.graph).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 512}
  have hfactor : pmfProb μ Bad =
      ∑ cA : Fin n → ColA n, (distA hn1 α hα0 h2α cA).toReal *
        ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal *
          pmfProb (distR2Joint hn1 cA)
            {y | (((acceptedSetA hgt cA ω₁).filter fun v ↦
              ∃ idx : Fin (n - n / 2),
                rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
                  (y idx).1 (y idx).2 = some v).card : ℝ) ≤
              (g : ℝ) * (ℓ : ℝ) / 512} := by
    let zipE : ((Fin (n - n / 2) → Fin n → Bool) × (Fin (n - n / 2) → Equiv.Perm (Fin n))) ≃
        (Fin (n - n / 2) → (Fin n → Bool) × Equiv.Perm (Fin n)) :=
      { toFun := fun p idx ↦ (p.1 idx, p.2 idx)
        invFun := fun y ↦ (fun idx ↦ (y idx).1, fun idx ↦ (y idx).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hzip_mass : ∀ (cA : Fin n → ColA n) rB ω₂,
        (distB hn1 cA rB).toReal * (distR2Perm n ω₂).toReal =
        (distR2Joint hn1 cA (zipE (rB, ω₂))).toReal := fun cA rB ω₂ ↦ by
      simp only [distB_eq, distR2Perm_eq, distR2Joint_eq, pi_apply, ENNReal.toReal_prod,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun idx _ ↦ ?_
      have hraw : rowJointDist hn1 cA (rB idx, ω₂ idx) =
          rowBDist hn1 cA (rB idx) * uniformOfFintype (Equiv.Perm (Fin n)) (ω₂ idx) := by
        simp only [rowJointDist_eq, PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single (rB idx)]
        · congr 1
          rw [tsum_eq_single (ω₂ idx)]
          · simp
          · intro π' hπ'
            have hne : (rB idx, ω₂ idx) ≠ (rB idx, π') := fun h ↦ hπ' (congrArg Prod.snd h).symm
            simp [hne]
        · intro r' hr'
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun π' ↦ ?_)
          have hne : (rB idx, ω₂ idx) ≠ (r', π') := fun h ↦ hr' (congrArg Prod.fst h).symm
          simp [hne]
      rw [show zipE (rB, ω₂) idx = (rB idx, ω₂ idx) from rfl, hraw, ENNReal.toReal_mul]
    rw [pmfProb_eq_sum, Fintype.sum_prod_type, ← Equiv.sum_comp (assembleCfgEquiv n),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun cA _ ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    rw [pmfProb_eq_sum, ← Equiv.sum_comp zipE, Fintype.sum_prod_type, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun rB _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
    have hμ_mass : (μ (assembleCfg cA rB, (ω₁, ω₂))).toReal =
        (distA hn1 α hα0 h2α cA).toReal *
          ((distR1 n g ℓ hn1 ω₁).toReal * (distR2Joint hn1 cA (zipE (rB, ω₂))).toReal) := by
      have h1 : μ (assembleCfg cA rB, (ω₁, ω₂)) =
          layeredConfigDist (n := n) (k := 2) hn1 α hα0 h2α (assembleCfg cA rB) *
            twoRoundDist n g ℓ hn1 (ω₁, ω₂) := by
        simp only [μ, A, twoRoundRecoveryAlg_dist, PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single (assembleCfg cA rB)]
        · congr 1
          rw [tsum_eq_single (ω₁, ω₂)]
          · simp
          · intro ω' hω'
            have hne : (assembleCfg cA rB, (ω₁, ω₂)) ≠ (assembleCfg cA rB, ω') :=
              fun h ↦ hω' (congrArg Prod.snd h).symm
            simp [hne]
        · intro cfg' hcfg'
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun ω' ↦ ?_)
          have hne : (assembleCfg cA rB, (ω₁, ω₂)) ≠ (cfg', ω') :=
            fun h ↦ hcfg' (congrArg Prod.fst h).symm
          simp [hne]
      have h2 : layeredConfigDist (n := n) (k := 2) hn1 α hα0 h2α (assembleCfg cA rB) =
          distA hn1 α hα0 h2α cA * distB hn1 cA rB := by
        rw [layeredConfigDist_factor hn1 α hα0 h2α]
        simp only [PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single cA]
        · congr 1
          rw [tsum_eq_single rB]
          · simp
          · intro rB' hrB'
            have hne : assembleCfg cA rB ≠ assembleCfg cA rB' := fun h ↦ by
              have h' : assembleCfgEquiv n (cA, rB) = assembleCfgEquiv n (cA, rB') := by
                simpa only [assembleCfgEquiv_apply] using h
              exact hrB' (congrArg Prod.snd ((assembleCfgEquiv n).injective h')).symm
            simp [hne]
        · intro cA' hcA'
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun rB' ↦ ?_)
          have hne : assembleCfg cA rB ≠ assembleCfg cA' rB' := fun h ↦ by
            have h' : assembleCfgEquiv n (cA, rB) = assembleCfgEquiv n (cA', rB') := by
              simpa only [assembleCfgEquiv_apply] using h
            exact hcA' (congrArg Prod.fst ((assembleCfgEquiv n).injective h')).symm
          simp [hne]
      have h3 : twoRoundDist n g ℓ hn1 (ω₁, ω₂) = distR1 n g ℓ hn1 ω₁ * distR2Perm n ω₂ := by
        simp only [twoRoundDist_eq, PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single ω₁]
        · congr 1
          rw [tsum_eq_single ω₂]
          · simp
          · intro ω₂' hω₂'
            have hne : (ω₁, ω₂) ≠ (ω₁, ω₂') := fun h ↦ hω₂' (congrArg Prod.snd h).symm
            simp [hne]
        · intro ω₁' hω₁'
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun ω₂' ↦ ?_)
          have hne : (ω₁, ω₂) ≠ (ω₁', ω₂') := fun h ↦ hω₁' (congrArg Prod.fst h).symm
          simp [hne]
      rw [h1, h2, h3, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ← hzip_mass cA rB ω₂]
      ring
    have hcard_eq : ((A.alg (ω₁, ω₂)).eval (assembleCfg cA rB).graph).card =
        ((acceptedSetA hgt cA ω₁).filter fun v ↦
          ∃ idx : Fin (n - n / 2),
            rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
              (zipE (rB, ω₂) idx).1 (zipE (rB, ω₂) idx).2 = some v).card := by
      have hdet := (twoRoundRecoveryDet_eval ht1 hgt (assembleCfg cA rB).graph (ω₁, ω₂)).2
      rw [acceptedSetGraph_assembleCfg] at hdet
      dsimp only [A]
      rw [twoRoundRecoveryAlg_alg, hdet]
      congr 1; ext v
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ exists_congr fun idx ↦ ?_
      rw [dem_assembleCfg_eq_rowResp]
      rfl
    have hiff : (assembleCfg cA rB, (ω₁, ω₂)) ∈ Bad ↔
        zipE (rB, ω₂) ∈ {y | (((acceptedSetA hgt cA ω₁).filter fun v ↦
          ∃ idx : Fin (n - n / 2),
            rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
              (y idx).1 (y idx).2 = some v).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 512} := by
      simp only [Bad, Set.mem_ofPred_eq, hcard_eq]
    rw [assembleCfgEquiv_apply]
    simp only [hiff, hμ_mass]
    split_ifs <;> ring
  rw [hfactor]
  have hstage123 :
      ∑ cA : Fin n → ColA n, (distA hn1 α hα0 h2α cA).toReal *
        ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal *
          pmfProb (distR2Joint hn1 cA)
            {y | (((acceptedSetA hgt cA ω₁).filter fun v ↦
              ∃ idx : Fin (n - n / 2),
                rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
                  (y idx).1 (y idx).2 = some v).card : ℝ) ≤
              (g : ℝ) * (ℓ : ℝ) / 512} ≤
      pmfProb (distA hn1 α hα0 h2α) {cA | ¬ GoodA a₀ hgt cA} +
        Real.exp (-(g : ℝ) / 512) +
        Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128) := by
    have hinner : ∀ cA : Fin n → ColA n,
        ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal *
          pmfProb (distR2Joint hn1 cA)
            {y | (((acceptedSetA hgt cA ω₁).filter fun v ↦
              ∃ idx : Fin (n - n / 2),
                rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
                  (y idx).1 (y idx).2 = some v).card : ℝ) ≤
              (g : ℝ) * (ℓ : ℝ) / 512} ≤
        (if ¬ GoodA a₀ hgt cA then (1 : ℝ) else 0) +
          Real.exp (-(g : ℝ) / 512) + Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128) := by
      intro cA
      by_cases hG : GoodA a₀ hgt cA
      · simp only [hG, not_true_eq_false, ↓reduceIte, zero_add]
        have hstep : ∀ ω₁ : Fin g → Fin ℓ → Fin n,
            pmfProb (distR2Joint hn1 cA)
              {y | (((acceptedSetA hgt cA ω₁).filter fun v ↦
                ∃ idx : Fin (n - n / 2),
                  rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
                    (y idx).1 (y idx).2 = some v).card : ℝ) ≤
                (g : ℝ) * (ℓ : ℝ) / 512} ≤
            (if ((acceptedSetA hgt cA ω₁).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 32 then 1 else 0) +
              Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128) := fun ω₁ ↦ by
          by_cases hsmall : ((acceptedSetA hgt cA ω₁).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 32
          · simp only [hsmall, ↓reduceIte]
            linarith [pmfProb_le_one (distR2Joint hn1 cA)
              {y | (((acceptedSetA hgt cA ω₁).filter fun v ↦
                ∃ idx : Fin (n - n / 2),
                  rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
                    (y idx).1 (y idx).2 = some v).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 512},
              Real.exp_pos (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128)]
          · simp only [hsmall, ↓reduceIte, zero_add]
            push Not at hsmall
            have hS_info := acceptedSetA_subset_T2_and_card_le hgt hG ω₁
            have hS_ge_58 : (n : ℝ) ^ (5 / 8 : ℝ) ≤ ((acceptedSetA hgt cA ω₁).card : ℝ) :=
              hm_ge_58.trans hsmall.le
            have hS_pos : 1 ≤ (acceptedSetA hgt cA ω₁).card := by
              have : (1 : ℝ) ≤ ((acceptedSetA hgt cA ω₁).card : ℝ) :=
                (Real.one_le_rpow hn_gt1.le (by norm_num)).trans hS_ge_58
              exact_mod_cast this
            have hS_le : ((acceptedSetA hgt cA ω₁).card : ℝ) ≤ (n : ℝ) / 2 :=
              (show ((acceptedSetA hgt cA ω₁).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) by
                exact_mod_cast hS_info.2).trans hgl_le_half
            have hsub2 : {y : Fin (n - n / 2) → (Fin n → Bool) × Equiv.Perm (Fin n) |
                (((acceptedSetA hgt cA ω₁).filter fun v ↦
                  ∃ idx : Fin (n - n / 2),
                    rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
                      (y idx).1 (y idx).2 = some v).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 512} ⊆
                {y | (((acceptedSetA hgt cA ω₁).filter fun v ↦
                  ∃ idx : Fin (n - n / 2),
                    rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
                      (y idx).1 (y idx).2 = some v).card : ℝ) ≤
                  ((acceptedSetA hgt cA ω₁).card : ℝ) / 16} := fun y hy ↦ by
              simp only [Set.mem_ofPred_eq] at hy ⊢; linarith
            have hr2 := (pmfProb_mono (distR2Joint hn1 cA) hsub2).trans
              (prob_round2_matched_small_le hn2 cA (acceptedSetA hgt cA ω₁)
                hS_info.1 hS_pos hS_le)
            refine hr2.trans (Real.exp_le_exp.mpr ?_)
            have hsq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ≤
                ((acceptedSetA hgt cA ω₁).card : ℝ) ^ 2 := by
              have h1 : ((n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ (5 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
                  ← Real.rpow_add_one hn_pos.ne']
                norm_num
              have h2 : ((n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 ≤ ((acceptedSetA hgt cA ω₁).card : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hS_ge_58 2
              linarith
            rw [neg_div, neg_div, neg_le_neg_iff]
            have : (n : ℝ) ^ (1 / 4 : ℝ) / 128 =
                ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ)) / (128 * (n : ℝ)) := by
              field_simp [hn_pos.ne']
            rw [this]
            exact div_le_div_of_nonneg_right hsq (by positivity)
        have hsum1 : ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal = 1 := by
          have := pmfExpect_const (distR1 n g ℓ hn1) (1 : ℝ)
          rw [pmfExpect_eq_sum] at this; simpa using this
        calc
          ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal *
              pmfProb (distR2Joint hn1 cA) _
              ≤ ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal *
                ((if ((acceptedSetA hgt cA ω₁).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 32 then 1 else 0) +
                  Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128)) :=
                Finset.sum_le_sum fun ω₁ _ ↦
                  mul_le_mul_of_nonneg_left (hstep ω₁) ENNReal.toReal_nonneg
          _ = pmfProb (distR1 n g ℓ hn1)
                {ω₁ | ((acceptedSetA hgt cA ω₁).card : ℝ) ≤ (g : ℝ) * (ℓ : ℝ) / 32} +
                Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
                congr 1; rw [pmfProb_eq_expect, pmfExpect_eq_sum]; rfl
          _ ≤ Real.exp (-(g : ℝ) / 512) + Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128) := by
                linarith [prob_acceptedSetA_small_le hn1 hg1 hℓ1 hgt hG hbl hgl_le_half]
      · simp only [hG, not_false_eq_true, ↓reduceIte]
        have hsum1 : ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal = 1 := by
          have := pmfExpect_const (distR1 n g ℓ hn1) (1 : ℝ)
          rw [pmfExpect_eq_sum] at this; simpa using this
        have hle1 : ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal *
            pmfProb (distR2Joint hn1 cA)
              {y | (((acceptedSetA hgt cA ω₁).filter fun v ↦
                ∃ idx : Fin (n - n / 2),
                  rowResp (acceptedSetA hgt cA ω₁) ⟨n / 2 + idx.1, by omega⟩
                    (y idx).1 (y idx).2 = some v).card : ℝ) ≤
                (g : ℝ) * (ℓ : ℝ) / 512} ≤ 1 := by
          calc
            _ ≤ ∑ ω₁ : Fin g → Fin ℓ → Fin n, (distR1 n g ℓ hn1 ω₁).toReal * 1 :=
                  Finset.sum_le_sum fun ω₁ _ ↦
                    mul_le_mul_of_nonneg_left (pmfProb_le_one _ _) ENNReal.toReal_nonneg
            _ = 1 := by simpa using hsum1
        linarith only [hle1, Real.exp_pos (-(g : ℝ) / 512),
          Real.exp_pos (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128)]
    have hsumA : ∑ cA : Fin n → ColA n, (distA hn1 α hα0 h2α cA).toReal = 1 := by
      have := pmfExpect_const (distA hn1 α hα0 h2α) (1 : ℝ)
      rw [pmfExpect_eq_sum] at this; simpa using this
    calc
      ∑ cA : Fin n → ColA n, (distA hn1 α hα0 h2α cA).toReal * _
          ≤ ∑ cA : Fin n → ColA n, (distA hn1 α hα0 h2α cA).toReal *
              ((if ¬ GoodA a₀ hgt cA then (1 : ℝ) else 0) +
                Real.exp (-(g : ℝ) / 512) + Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128)) :=
            Finset.sum_le_sum fun cA _ ↦
              mul_le_mul_of_nonneg_left (hinner cA) ENNReal.toReal_nonneg
      _ = pmfProb (distA hn1 α hα0 h2α) {cA | ¬ GoodA a₀ hgt cA} +
            Real.exp (-(g : ℝ) / 512) + Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsumA, one_mul]
            congr 2; rw [pmfProb_eq_expect, pmfExpect_eq_sum]; rfl
  refine hstage123.trans ?_
  have hGA := prob_not_GoodA_le hn2 ht1 hgt ha₀ h2α_quarter ht_le_34
  have h14_le_12 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num)
  have h14_le_1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one])
  have ht1_le : Real.exp (-8 * a₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by
    have hmono : Real.exp (-8 * a₀ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤
        Real.exp (-(8 * a₀ ^ 2) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left h14_le_12 (show 0 ≤ 8 * a₀ ^ 2 by positivity)
      linarith only [hmul]
    exact hmono.trans (hN_e1 n (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))) hn))
  have ht2_le : (g : ℝ) * Real.exp (-2 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤
      (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by
    have hmono : Real.exp (-2 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.exp (-2 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [h14_le_12])
    have h2 := hN_e2 n (le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))) hn)
    have hrp : (n : ℝ) * (n : ℝ) ^ (-(c + 1)) = (n : ℝ) ^ (-c) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith only [hc] : (1 : ℝ) + -(c + 1) ≠ 0)]
      congr 1; ring
    have hmul : (n : ℝ) * ((1 / 6 : ℝ) * (n : ℝ) ^ (-(c + 1))) = (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by
      calc
        (n : ℝ) * ((1 / 6 : ℝ) * (n : ℝ) ^ (-(c + 1)))
            = (1 / 6 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(c + 1))) := by ring
        _ = (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by rw [hrp]
    calc
      (g : ℝ) * Real.exp (-2 * (n : ℝ) ^ (1 / 2 : ℝ))
          ≤ (n : ℝ) * Real.exp (-2 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul hg_le_n hmono (Real.exp_pos _).le hn_pos.le
      _ ≤ (n : ℝ) * ((1 / 6 : ℝ) * (n : ℝ) ^ (-(c + 1))) :=
            mul_le_mul_of_nonneg_left h2 hn_pos.le
      _ = (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := hmul
  have ht3_le : (n : ℝ) * (g : ℝ) * Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) ≤
      (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by
    have hexp : Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(c + 6)) := by
      have hdiv : (c + 6) * Real.log (n : ℝ) ≤ (t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        have hr : (c + 6) * Real.log (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) =
            (c + 6) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by ring
        linarith only [ht_ge, hr]
      have hneg_le : -(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ -(c + 6) * Real.log (n : ℝ) := by
        have h1 : -(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) = -((t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
        have h2 : -(c + 6) * Real.log (n : ℝ) = -((c + 6) * Real.log (n : ℝ)) := by ring
        linarith only [hdiv, h1, h2]
      calc
        Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))
            ≤ Real.exp (-(c + 6) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hneg_le
        _ = Real.exp (Real.log (n : ℝ) * -(c + 6)) := by congr 1; ring
        _ = (n : ℝ) ^ (-(c + 6)) := (Real.rpow_def_of_pos hn_pos _).symm
    have hng : (n : ℝ) * (g : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) by rw [Real.rpow_two, sq]]
      exact mul_le_mul_of_nonneg_left hg_le_n hn_pos.le
    calc
      (n : ℝ) * (g : ℝ) * Real.exp (-(t : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))
          ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(c + 6)) :=
            mul_le_mul hng hexp (Real.exp_pos _).le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(c + 4)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ = (n : ℝ) ^ (-c) * (n : ℝ) ^ (-4 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-c) * (1 / 6 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _)
            have h4 : (6 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
              have h2n : (2 : ℝ) ≤ (n : ℝ) := by linarith only [hn16]
              calc
                (6 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
                _ ≤ (n : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h2n 4
            rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
              Real.rpow_natCast, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) h4
      _ = (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by ring
  have ht4_le : Real.exp (-(n : ℝ) / 32) ≤ (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by
    have hmono : Real.exp (-(n : ℝ) / 32) ≤ Real.exp (-(1 / 32 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [h14_le_1])
    exact hmono.trans (hN_e4 n (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hn))
  have ht5_le : Real.exp (-(g : ℝ) / 512) ≤ (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by
    have hmono : Real.exp (-(g : ℝ) / 512) ≤ Real.exp (-(1 / 512 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hg_ge_14])
    exact hmono.trans (hN_e5 n (le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn))
  have ht6_le : Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 128) ≤ (1 / 6 : ℝ) * (n : ℝ) ^ (-c) := by
    have heq : -((n : ℝ) ^ (1 / 4 : ℝ)) / 128 = -(1 / 128 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
    rw [heq]
    exact hN_e6 n (le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn)
  linarith only [hGA, ht1_le, ht2_le, ht3_le, ht4_le, ht5_le, ht6_le]

end Papers.arxiv_2610_18777

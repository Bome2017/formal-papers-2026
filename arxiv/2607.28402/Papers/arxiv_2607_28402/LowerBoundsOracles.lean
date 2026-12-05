module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.LowerBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Partial & Sparse Boolean Oracle Lower Bounds (`arXiv:2607.28402`, §3.2)

This module proves:

* `thm_lower_bound_partial` (`thm:lower_bound_partial`, `main.tex:236-238`)
* `thm_lower_bound_sparse` (`thm:lower_bound_sparse`, `main.tex:240-242`)
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem logb_two_le_half {x : ℝ} (hx : 16 ≤ x) : Real.logb 2 x ≤ x / 2 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h1
    linarith
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 4 by linarith)
  have h2 : Real.log x = Real.log 4 + Real.log (x / 4) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- Helper isolating the real-arithmetic light-cone inequality for `thm_lower_bound_partial`. -/
private theorem partial_cone_bound {k C_poly n b d_sz d : ℕ} {A L_k c_d₂ : ℝ}
    (hk : 2 ≤ k) (hCpoly : 1 ≤ C_poly) (hd_pos : 1 ≤ d_sz) (hb : 1 ≤ b)
    (hA_ge : 1 ≤ A) (hLk_eq : L_k = Real.logb 2 k) (hLk_ge : 1 ≤ L_k)
    (hcd2_eq : c_d₂ = 1 / (2 * L_k * (8 + A + (k : ℝ) * (4 + (C_poly : ℝ)))))
    (hbd2 : 2 ≤ b * d_sz) (hnpoly : n ≤ (b * d_sz) ^ C_poly)
    (hr : 1 ≤ c_d₂ * (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 ((b * d_sz : ℕ) : ℝ))))
    (hd_le : (d : ℝ) ≤ c_d₂ * (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 ((b * d_sz : ℕ) : ℝ)))) :
    ((b * k ^ d : ℕ) : ℝ) *
      (A + (k : ℝ) * Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * ((b * d_sz : ℕ) : ℝ) := by
  let H : ℝ := ((b * d_sz : ℕ) : ℝ)
  let B : ℝ := 8 + A + (k : ℝ) * (4 + (C_poly : ℝ))
  have hH_ge2 : (2 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast hbd2
  have hB_ge16 : (16 : ℝ) ≤ B := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hC1 : (1 : ℝ) ≤ (C_poly : ℝ) := by exact_mod_cast hCpoly
    dsimp only [B]; nlinarith
  have hlogH_ge1 : (1 : ℝ) ≤ Real.logb 2 H := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
  have hdLk : (d : ℝ) * L_k ≤ (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) / (2 * B) := by
    have h1 : (d : ℝ) * L_k ≤
        (c_d₂ * (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H))) * L_k :=
      mul_le_mul_of_nonneg_right hd_le (by linarith)
    have hrL : c_d₂ * (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) * L_k =
        (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) / (2 * B) := by
      rw [hcd2_eq]; dsimp only [B]
      have hLk_ne : L_k ≠ 0 := by linarith
      field_simp [hLk_ne]
    linarith
  have hgap_ge : 2 * B ≤ Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H) := by
    have hpos_d : (0 : ℝ) < 2 * L_k * B := by positivity
    have hr1 : 1 ≤ (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) / (2 * L_k * B) := by
      have heq : c_d₂ * (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) =
          (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) / (2 * L_k * B) := by
        rw [hcd2_eq]; dsimp only [B]; ring
      linarith
    have h2 := (one_le_div hpos_d).mp hr1
    nlinarith
  have hkd_eq : ((k ^ d : ℕ) : ℝ) = (2 : ℝ) ^ ((d : ℝ) * L_k) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [hLk_eq, Nat.cast_pow, mul_comm (d : ℝ) (Real.logb 2 k), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hkpos, Real.rpow_natCast]
  have hkd_le_d : ((k ^ d : ℕ) : ℝ) ≤ (d_sz : ℝ) := by
    rw [hkd_eq]
    have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 H) := Real.logb_nonneg (by norm_num) hlogH_ge1
    calc (2 : ℝ) ^ ((d : ℝ) * L_k)
        ≤ (2 : ℝ) ^ (Real.logb 2 d_sz) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have h2B : (1 : ℝ) ≤ 2 * B := by linarith
            have := div_le_self
              (by linarith : 0 ≤ Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) h2B
            linarith)
      _ = (d_sz : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd_pos)
  have hW_bound : ((n + b + b * k ^ d : ℕ) : ℝ) ≤ 3 * H ^ C_poly := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have hn_le : (n : ℝ) ≤ H ^ C_poly := by dsimp only [H]; exact_mod_cast hnpoly
    have hH_pow : H ≤ H ^ C_poly := le_self_pow₀ (by linarith) (by omega)
    have hb_le : (b : ℝ) ≤ H := by
      dsimp only [H]; exact_mod_cast Nat.le_mul_of_pos_right b hd_pos
    have hbkd : (b : ℝ) * ((k ^ d : ℕ) : ℝ) ≤ H := by
      have : H = (b : ℝ) * (d_sz : ℝ) := by dsimp only [H]; exact Nat.cast_mul b d_sz
      rw [this]; exact mul_le_mul_of_nonneg_left hkd_le_d (Nat.cast_nonneg b)
    linarith
  have hlogW_le : Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ) ≤
      2 + (C_poly : ℝ) * Real.logb 2 H := by
    calc Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ)
        ≤ Real.logb 2 (3 * H ^ C_poly) :=
          Real.logb_le_logb_of_le (by norm_num)
            (by exact_mod_cast (by omega : 0 < n + b + b * k ^ d)) hW_bound
      _ = Real.logb 2 3 + (C_poly : ℝ) * Real.logb 2 H := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
      _ ≤ 2 + (C_poly : ℝ) * Real.logb 2 H := by
          have h3 : Real.logb 2 3 ≤ 2 := by
            rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
          linarith
  have hfac : A + (k : ℝ) * Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ) ≤ B * Real.logb 2 H := by
    dsimp only [B]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hlogB_half : Real.logb 2 B ≤ B / 2 := logb_two_le_half hB_ge16
  have hexp_split : 1 + Real.logb 2 B + (d : ℝ) * L_k ≤
      Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H) := by
    have hd_q : (d : ℝ) * L_k ≤ (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) / 4 :=
      hdLk.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
    linarith
  have hpow_main : 2 * B * ((k ^ d : ℕ) : ℝ) ≤ (d_sz : ℝ) / Real.logb 2 H := by
    have h1 : (2 : ℝ) ^ (1 + Real.logb 2 B + (d : ℝ) * L_k) ≤
        (2 : ℝ) ^ (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_split
    have hlhs : (2 : ℝ) ^ (1 + Real.logb 2 B + (d : ℝ) * L_k) = 2 * B * ((k ^ d : ℕ) : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith), ← hkd_eq]
    have hrhs : (2 : ℝ) ^ (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)) =
        (d_sz : ℝ) / Real.logb 2 H := by
      rw [Real.rpow_sub (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd_pos),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    linarith
  have hmul : 2 * B * ((k ^ d : ℕ) : ℝ) * Real.logb 2 H ≤ (d_sz : ℝ) :=
    (le_div_iff₀ (by linarith)).mp hpow_main
  have hH_mul : H = (b : ℝ) * (d_sz : ℝ) := by dsimp only [H]; exact Nat.cast_mul b d_sz
  have hbkd_eq : ((b * k ^ d : ℕ) : ℝ) = (b : ℝ) * ((k ^ d : ℕ) : ℝ) := Nat.cast_mul b (k ^ d)
  change ((b * k ^ d : ℕ) : ℝ) * _ ≤ (1 / 2 : ℝ) * H
  rw [hH_mul, hbkd_eq]
  calc (b : ℝ) * ((k ^ d : ℕ) : ℝ) *
        (A + (k : ℝ) * Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ))
      ≤ (b : ℝ) * ((k ^ d : ℕ) : ℝ) * (B * Real.logb 2 H) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (1 / 2 : ℝ) * (b : ℝ) * (2 * B * ((k ^ d : ℕ) : ℝ) * Real.logb 2 H) := by ring
    _ ≤ (1 / 2 : ℝ) * (b : ℝ) * (d_sz : ℝ) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 / 2 : ℝ) * ((b : ℝ) * (d_sz : ℝ)) := by ring

/-- Helper isolating the real-arithmetic light-cone inequality for `thm_lower_bound_sparse`. -/
private theorem sparse_cone_bound {k n t : ℕ} {A L_k c_d₂ H₀ : ℝ}
    (hk : 2 ≤ k) (hA_ge : 1 ≤ A) (hLk_eq : L_k = Real.logb 2 k) (hLk_ge : 1 ≤ L_k)
    (hcd2_eq : c_d₂ = 1 / (4 * L_k * (8 + A + 4 * (k : ℝ))))
    (hH₀_ge1 : 1 ≤ H₀) (hn_le_2H₀ : (n : ℝ) ≤ 2 * H₀)
    (hr : 1 ≤ c_d₂ * Real.logb 2 H₀) (ht_le : (t : ℝ) ≤ c_d₂ * Real.logb 2 H₀) :
    ((1 * k ^ t : ℕ) : ℝ) * (A + (k : ℝ) * Real.logb 2 ((n + 1 + 1 * k ^ t : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * H₀ := by
  let B : ℝ := 8 + A + 4 * (k : ℝ)
  have hB_ge16 : (16 : ℝ) ≤ B := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [B]; linarith
  have htLk : (t : ℝ) * L_k ≤ Real.logb 2 H₀ / (4 * B) := by
    have h1 : (t : ℝ) * L_k ≤ (c_d₂ * Real.logb 2 H₀) * L_k :=
      mul_le_mul_of_nonneg_right ht_le (by linarith)
    have hrL : c_d₂ * Real.logb 2 H₀ * L_k = Real.logb 2 H₀ / (4 * B) := by
      rw [hcd2_eq]; dsimp only [B]
      have hLk_ne : L_k ≠ 0 := by linarith
      field_simp [hLk_ne]
    linarith
  have hlogH₀_ge : 4 * B ≤ Real.logb 2 H₀ := by
    have hpos_d : (0 : ℝ) < 4 * L_k * B := by positivity
    have hr1 : 1 ≤ Real.logb 2 H₀ / (4 * L_k * B) := by
      have heq : c_d₂ * Real.logb 2 H₀ = Real.logb 2 H₀ / (4 * L_k * B) := by
        rw [hcd2_eq]; dsimp only [B]; ring
      linarith
    have h2 := (one_le_div hpos_d).mp hr1
    nlinarith
  have hkt_eq : ((k ^ t : ℕ) : ℝ) = (2 : ℝ) ^ ((t : ℝ) * L_k) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [hLk_eq, Nat.cast_pow, mul_comm (t : ℝ) (Real.logb 2 k), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hkpos, Real.rpow_natCast]
  have hkt_le_H₀ : ((k ^ t : ℕ) : ℝ) ≤ H₀ := by
    rw [hkt_eq]
    calc (2 : ℝ) ^ ((t : ℝ) * L_k) ≤ (2 : ℝ) ^ Real.logb 2 H₀ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (htLk.trans (div_le_self (by linarith) (by linarith)))
      _ = H₀ := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hW_bound : ((n + 1 + 1 * k ^ t : ℕ) : ℝ) ≤ 4 * H₀ := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, one_mul]; linarith
  have hlogW_le : Real.logb 2 ((n + 1 + 1 * k ^ t : ℕ) : ℝ) ≤ 2 + Real.logb 2 H₀ := by
    calc Real.logb 2 ((n + 1 + 1 * k ^ t : ℕ) : ℝ)
        ≤ Real.logb 2 (4 * H₀) :=
          Real.logb_le_logb_of_le (by norm_num)
            (by exact_mod_cast (by omega : 0 < n + 1 + 1 * k ^ t)) hW_bound
      _ = 2 + Real.logb 2 H₀ := by
          rw [Real.logb_mul (by norm_num) (by linarith)]
          have : Real.logb 2 4 = 2 := by
            have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
          rw [this]
  have hfac : A + (k : ℝ) * Real.logb 2 ((n + 1 + 1 * k ^ t : ℕ) : ℝ) ≤ B * Real.logb 2 H₀ := by
    dsimp only [B]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hexp : 1 + Real.logb 2 B + Real.logb 2 (Real.logb 2 H₀) + (t : ℝ) * L_k ≤
      Real.logb 2 H₀ := by
    have h1 := logb_two_le_half hB_ge16
    have h2 := logb_two_le_half (by linarith : (16 : ℝ) ≤ Real.logb 2 H₀)
    have h3 : (t : ℝ) * L_k ≤ Real.logb 2 H₀ / 4 :=
      htLk.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
    linarith
  have hpow_main : 2 * B * Real.logb 2 H₀ * ((k ^ t : ℕ) : ℝ) ≤ H₀ := by
    have h1 : (2 : ℝ) ^ (1 + Real.logb 2 B + Real.logb 2 (Real.logb 2 H₀) + (t : ℝ) * L_k) ≤
        (2 : ℝ) ^ Real.logb 2 H₀ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hlhs : (2 : ℝ) ^ (1 + Real.logb 2 B + Real.logb 2 (Real.logb 2 H₀) + (t : ℝ) * L_k) =
        2 * B * Real.logb 2 H₀ * ((k ^ t : ℕ) : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith), ← hkt_eq]
    rw [hlhs, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
    exact h1
  calc ((1 * k ^ t : ℕ) : ℝ) * (A + (k : ℝ) * Real.logb 2 ((n + 1 + 1 * k ^ t : ℕ) : ℝ))
      = ((k ^ t : ℕ) : ℝ) * (A + (k : ℝ) * Real.logb 2 ((n + 1 + 1 * k ^ t : ℕ) : ℝ)) := by
        rw [one_mul]
    _ ≤ ((k ^ t : ℕ) : ℝ) * (B * Real.logb 2 H₀) :=
        mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
    _ = (1 / 2 : ℝ) * (2 * B * Real.logb 2 H₀ * ((k ^ t : ℕ) : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * H₀ := mul_le_mul_of_nonneg_left hpow_main (by norm_num)

/-- **Theorem (`thm:lower_bound_partial`, `main.tex:236-238`)**:
For any fixed nonempty finite gate set `G` of max width `k ≥ 2` and polynomial exponent
`C_poly ≥ 1`, for any fixed effective support `X ⊆ {0,1}^n` of size `d ≥ 1` with
`n ≤ (b * d) ^ C_poly` (`b ≥ 1`), all but a `2 ^ (-Ω(b * d))` fraction of partial Boolean
functions on `X` with output size `b` require size `Ω(b * d / log₂ min(W, b * d))` and depth
`Ω(max(b * d / (W * log₂ W), log₂ d - log₂ log₂ (b * d)))`, where `W = n + b + m`. -/
theorem thm_lower_bound_partial {k : ℕ} (hk : 2 ≤ k)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (C_poly : ℕ) (hCpoly : 1 ≤ C_poly) :
    ∃ c_frac c_s c_d₁ c_d₂ : ℝ, 0 < c_frac ∧ 0 < c_s ∧ 0 < c_d₁ ∧ 0 < c_d₂ ∧
      ∀ (n b m : ℕ) (X : Finset (Fin n → Bool)), 1 ≤ n → 1 ≤ b → 2 ≤ b * X.card →
        n ≤ (b * X.card) ^ C_poly →
        let F : Finset ((Fin n → Bool) → (Fin b → Option Bool)) :=
          @Finset.filter _ (IsPartialBooleanFun X) (Classical.decPred _) Finset.univ
        let d_sz : ℕ := X.card
        let W : ℝ := (n + b + m : ℕ)
        let H : ℝ := (b * d_sz : ℕ)
        let s_lb : ℝ := c_s * H / (1 + Real.logb 2 (min W H))
        let d_lb : ℝ := max (c_d₁ * H / (W * (1 + Real.logb 2 W)))
          (c_d₂ * (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)))
        ((@Finset.filter _ (fun f =>
            (∃ s : ℕ, optPartialSize G X f m = s ∧ (s : ℝ) ≤ s_lb) ∨
            (∃ t : ℕ, optPartialDepth G X f m = t ∧ (t : ℝ) ≤ d_lb))
            (Classical.decPred _) F).card : ℝ) / F.card ≤
          3 * (2 : ℝ) ^ (-c_frac * H) := by
  classical
  let A : ℝ := 1 + Real.logb 2 G.card
  have hA_ge : (1 : ℝ) ≤ A := by
    have : 0 ≤ Real.logb 2 G.card :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hGne.card_pos)
    linarith
  let L_k : ℝ := Real.logb 2 k
  have hLk_ge : (1 : ℝ) ≤ L_k := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
    norm_num; exact_mod_cast hk
  have hlog2k_nn : 0 ≤ Real.logb 2 (2 + (k : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 2 + k))
  let c_s : ℝ := 1 / (2 * (A + (k : ℝ) * (2 + Real.logb 2 (2 + k) + (C_poly : ℝ))))
  let c_d₁ : ℝ := 1 / (2 * (A + (k : ℝ)))
  let c_d₂ : ℝ := 1 / (2 * L_k * (8 + A + (k : ℝ) * (4 + (C_poly : ℝ))))
  have hcs_pos : (0 : ℝ) < c_s := by positivity
  refine ⟨1 / 2, c_s, c_d₁, c_d₂, by norm_num, hcs_pos, by positivity, by positivity,
    fun n b m X hn hb hbd2 hnpoly => ?_⟩
  intro F d_sz W H s_lb d_lb
  have hd_pos : 1 ≤ d_sz := by
    by_contra h0; push Not at h0
    have : X.card = 0 := by omega
    rw [this, mul_zero] at hbd2; omega
  have hF_valid : ∀ f ∈ F, IsPartialBooleanFun X f := fun f hf => (Finset.mem_filter.mp hf).2
  -- Compute exact cardinality `F.card = 2 ^ (b * d_sz)`.
  have hFcard : F.card = 2 ^ (b * d_sz) := by
    let φ : (({x // x ∈ X} → (Fin b → Bool))) → ((Fin n → Bool) → (Fin b → Option Bool)) :=
      fun g x j => if hx : x ∈ X then some (g ⟨x, hx⟩ j) else none
    have hbij : F.card = Fintype.card ({x // x ∈ X} → (Fin b → Bool)) := by
      have h1 : (Finset.univ : Finset ({x // x ∈ X} → (Fin b → Bool))).card = F.card := by
        refine Finset.card_bij (fun g _ => φ g) ?_ ?_ ?_
        · intro g _
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (isPartialBooleanFun_iff X _).mpr ⟨?_, ?_⟩⟩
          · intro x hx j; simp [φ, hx]
          · intro x hx j; simp [φ, hx]
        · intro g₁ _ g₂ _ heq
          funext ⟨x, hx⟩ j
          have := congrFun (congrFun heq x) j
          simpa [φ, hx] using this
        · intro f hf
          have hp := (isPartialBooleanFun_iff X f).mp (hF_valid f hf)
          refine ⟨fun ⟨x, hx⟩ j => (f x j).getD false, Finset.mem_univ _, ?_⟩
          funext x j
          by_cases hx : x ∈ X
          · simp only [φ, hx, ↓reduceDIte]
            have hs := hp.1 x hx j
            cases hfx : f x j <;> simp_all
          · simp [φ, hx, hp.2 x hx j]
      simpa using h1.symm
    rw [hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe, ← pow_mul, mul_comm]
  have hF_ge2 : 2 ≤ F.card := by
    rw [hFcard]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hbd2)
  have hH_eq : Real.logb 2 F.card = H := by
    rw [hFcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  have hH_ge2 : (2 : ℝ) ≤ H := by dsimp only [H]; exact_mod_cast hbd2
  have hW_ge2 : (2 : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast (by omega : 2 ≤ n + b + m)
  let E_s := F.filter (fun f => ∃ s : ℕ, optPartialSize G X f m = s ∧ (s : ℝ) ≤ s_lb)
  let E_d1 := F.filter (fun f => ∃ t : ℕ, optPartialDepth G X f m = t ∧
    (t : ℝ) ≤ c_d₁ * H / (W * (1 + Real.logb 2 W)))
  let E_d2 := F.filter (fun f => ∃ t : ℕ, optPartialDepth G X f m = t ∧
    (t : ℝ) ≤ c_d₂ * (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H)))
  have hunion : F.filter (fun f =>
        (∃ s : ℕ, optPartialSize G X f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ t : ℕ, optPartialDepth G X f m = t ∧ (t : ℝ) ≤ d_lb)) ⊆ E_s ∪ (E_d1 ∪ E_d2) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfF, hs | ⟨t, ht, htle⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfF, hs⟩)
    · rcases le_max_iff.mp htle with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hfF, t, ht, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfF, t, ht, h2⟩))
  -- 1. Size event via `lem_lower_bound_partial_size`:
  have hEs : (E_s.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by
    have hs_nn : 0 ≤ s_lb := by
      have h1 : 1 ≤ min W H := le_min (by linarith) (by linarith)
      have : 0 ≤ Real.logb 2 (min W H) := Real.logb_nonneg (by norm_num) h1
      positivity
    let s : ℕ := Nat.floor s_lb
    have hs_le : (s : ℝ) ≤ s_lb := Nat.floor_le hs_nn
    have hsub : E_s ⊆ F.filter (fun f => optPartialSize G X f m ≤ (s : ENat)) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
      exact Finset.mem_filter.mpr ⟨hfF, by rw [ht, Nat.cast_le]; exact Nat.le_floor htle⟩
    have hcnt := (Finset.card_le_card hsub).trans
      (lem_lower_bound_partial_size (n := n) (b := b) (m := m) (by omega) G hGne hG X F hF_valid s)
    -- Bound `W_s = n + b + min m (k s) ≤ (2 + k) * (min W H) ^ C_poly`!
    have hmin_ge1 : (1 : ℝ) ≤ min W H := le_min (by linarith) (by linarith)
    have hs_le_H : (s : ℝ) ≤ H := by
      have h1 : (1 : ℝ) ≤ 1 + Real.logb 2 (min W H) := by
        have := Real.logb_nonneg (b := 2) (by norm_num) hmin_ge1
        linarith
      have hcs_le1 : c_s ≤ 1 := by
        dsimp only [c_s]
        have : (0 : ℝ) ≤ (k : ℝ) * (2 + Real.logb 2 (2 + k) + (C_poly : ℝ)) := by positivity
        rw [div_le_one (by linarith)]; linarith
      calc (s : ℝ) ≤ s_lb := hs_le
        _ ≤ c_s * H := div_le_self (by positivity) h1
        _ ≤ 1 * H := mul_le_mul_of_nonneg_right hcs_le1 (by linarith)
        _ = H := one_mul H
    have hWs_le : ((n + b + min m (k * s) : ℕ) : ℝ) ≤ (2 + (k : ℝ)) * (min W H) ^ C_poly := by
      have hn_le : (n : ℝ) ≤ H ^ C_poly := by dsimp only [H]; exact_mod_cast hnpoly
      have hb_le : (b : ℝ) ≤ H := by
        have : b ≤ b * d_sz := Nat.le_mul_of_pos_right b hd_pos
        dsimp only [H]; exact_mod_cast this
      have hH_pow : H ≤ H ^ C_poly := le_self_pow₀ (by linarith) (by omega)
      have hW_pow : W ≤ W ^ C_poly := le_self_pow₀ (by linarith) (by omega)
      rw [Nat.cast_add, Nat.cast_add]
      rcases le_total W H with hWH | hHW
      · rw [min_eq_left hWH]
        have h1 : ((min m (k * s) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.min_le_left _ _
        have hWeq : (n : ℝ) + (b : ℝ) + (m : ℝ) = W := by dsimp only [W]; push_cast; ring
        nlinarith
      · rw [min_eq_right hHW]
        have h1 : ((min m (k * s) : ℕ) : ℝ) ≤ (k : ℝ) * H := by
          have : ((min m (k * s) : ℕ) : ℝ) ≤ (k : ℝ) * (s : ℝ) := by
            exact_mod_cast Nat.min_le_right m (k * s)
          nlinarith
        nlinarith
    have hW_R_ge : (1 : ℝ) ≤ (2 + (k : ℝ)) * (min W H) ^ C_poly := by
      have : (1 : ℝ) ≤ (min W H) ^ C_poly := one_le_pow₀ (le_min (by linarith) (by linarith))
      nlinarith
    have hcountR : (E_s.card : ℝ) ≤
        ((s + 1 : ℕ) : ℝ) * ((G.card : ℝ) * ((2 + (k : ℝ)) * (min W H) ^ C_poly) ^ k) ^ s := by
      have h1 : (E_s.card : ℝ) ≤ ((s + 1 : ℕ) : ℝ) *
          ((G.card : ℝ) * ((n + b + min m (k * s) : ℕ) : ℝ) ^ k) ^ s := by exact_mod_cast hcnt
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hWs_le k)
          (Nat.cast_nonneg _)) s
    rw [← hH_eq]
    refine prob_bound_of_count_le hF_ge2 hGne.card_pos hW_R_ge (by norm_num) (by norm_num)
      hcountR ?_
    rw [hH_eq]
    have hmin_ge1 : (1 : ℝ) ≤ min W H := le_min (by linarith) (by linarith)
    have hlog_min_nn : 0 ≤ Real.logb 2 (min W H) := Real.logb_nonneg (by norm_num) hmin_ge1
    have hlog_rhs : Real.logb 2 ((2 + (k : ℝ)) * (min W H) ^ C_poly) =
        Real.logb 2 (2 + (k : ℝ)) + (C_poly : ℝ) * Real.logb 2 (min W H) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
    have hden_pos : (0 : ℝ) < 1 + Real.logb 2 G.card +
        (k : ℝ) * Real.logb 2 ((2 + (k : ℝ)) * (min W H) ^ C_poly) := by
      rw [hlog_rhs]
      have : 0 ≤ Real.logb 2 (2 + (k : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 2 + k))
      positivity
    refine hs_le.trans ?_
    change c_s * H / (1 + Real.logb 2 (min W H)) ≤
      (1 - (1 / 2 : ℝ)) * H /
        (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 ((2 + (k : ℝ)) * (min W H) ^ C_poly))
    rw [div_le_div_iff₀ (by linarith) hden_pos, hlog_rhs]
    have hcs_eq : c_s * (2 * (A + (k : ℝ) * (2 + Real.logb 2 (2 + k) + (C_poly : ℝ)))) = 1 := by
      dsimp only [c_s]; field_simp
    have hlk_nn : 0 ≤ Real.logb 2 (2 + (k : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 2 + k))
    have hcmp : A + (k : ℝ) * (Real.logb 2 (2 + (k : ℝ)) + (C_poly : ℝ) * Real.logb 2 (min W H)) ≤
        (A + (k : ℝ) * (2 + Real.logb 2 (2 + k) + (C_poly : ℝ))) * (1 + Real.logb 2 (min W H)) := by
      have hC1 : (1 : ℝ) ≤ (C_poly : ℝ) := by exact_mod_cast hCpoly
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h2 : 0 ≤ (A + (k : ℝ) * (2 + Real.logb 2 (2 + k))) * Real.logb 2 (min W H) := by
        positivity
      nlinarith
    have hcsH_nn : 0 ≤ c_s * H := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcmp hcsH_nn
    have hcancel : c_s * H * ((A + (k : ℝ) * (2 + Real.logb 2 (2 + k) + (C_poly : ℝ))) *
        (1 + Real.logb 2 (min W H))) = (1 - (1 / 2 : ℝ)) * H * (1 + Real.logb 2 (min W H)) := by
      linear_combination (1 / 2 : ℝ) * H * (1 + Real.logb 2 (min W H)) * hcs_eq
    linarith
  -- 2. Width-based depth event:
  have hEd1 : (E_d1.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by
    have hlogW_nn : 0 ≤ Real.logb 2 W := Real.logb_nonneg (by norm_num) (by linarith)
    have hd_nn : 0 ≤ c_d₁ * H / (W * (1 + Real.logb 2 W)) := by positivity
    let d : ℕ := Nat.floor (c_d₁ * H / (W * (1 + Real.logb 2 W)))
    have hd_le : (d : ℝ) ≤ c_d₁ * H / (W * (1 + Real.logb 2 W)) := Nat.floor_le hd_nn
    have hsub : E_d1 ⊆
        F.filter (fun f => optPartialSize G X f m ≤ (((n + b + m) * d : ℕ) : ENat)) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
      refine Finset.mem_filter.mpr ⟨hfF, (optPartialSize_le_iff G X f m _).mpr ?_⟩
      have ht_le : t ≤ d := Nat.le_floor htle
      obtain ⟨C, hOver, hImpl, hdC⟩ :=
        (hasPartialDepthAtMost_iff G X f m t).mp
          ((optPartialDepth_le_iff G X f m t).mp (by rw [ht]))
      refine (hasPartialSizeAtMost_iff G X f m _).mpr ⟨C, hOver, hImpl, ?_⟩
      exact (length_le_mul_circuitDepth C (fun g hg => (hG _ (hOver g hg)).1)).trans
        (Nat.mul_le_mul_left _ (hdC.trans ht_le))
    have hcnt : E_d1.card ≤
        ((n + b + m) * d + 1) * (G.card * (n + b + m) ^ k) ^ ((n + b + m) * d) := by
      refine (Finset.card_le_card hsub).trans
        ((lem_lower_bound_partial_size (by omega) G hGne hG X F hF_valid
          ((n + b + m) * d)).trans ?_)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)) _)
    rw [← hH_eq]
    refine prob_bound_of_count_le hF_ge2 hGne.card_pos (by linarith : (1 : ℝ) ≤ W)
      (by norm_num) (by norm_num) (by dsimp only [W]; exact_mod_cast hcnt) ?_
    rw [hH_eq]
    have hWd : (((n + b + m) * d : ℕ) : ℝ) ≤ c_d₁ * H / (1 + Real.logb 2 W) := by
      rw [Nat.cast_mul]
      calc W * (d : ℝ) ≤ W * (c_d₁ * H / (W * (1 + Real.logb 2 W))) :=
            mul_le_mul_of_nonneg_left hd_le (by linarith)
        _ = c_d₁ * H / (1 + Real.logb 2 W) := by field_simp [show W ≠ 0 by linarith]
    refine hWd.trans ?_
    have hden2 : (0 : ℝ) < A + (k : ℝ) * Real.logb 2 W := by positivity
    change c_d₁ * H / (1 + Real.logb 2 W) ≤ (1 - (1 / 2 : ℝ)) * H / (A + (k : ℝ) * Real.logb 2 W)
    rw [div_le_div_iff₀ (by linarith) hden2]
    have hcd1 : c_d₁ * (2 * (A + (k : ℝ))) = 1 := by dsimp only [c_d₁]; field_simp
    have hden_le : A + (k : ℝ) * Real.logb 2 W ≤ (A + (k : ℝ)) * (1 + Real.logb 2 W) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hcd1_nn : 0 ≤ c_d₁ := by dsimp only [c_d₁]; positivity
    have hmul := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ c_d₁ * H by positivity)
    have hcancel : c_d₁ * H * ((A + (k : ℝ)) * (1 + Real.logb 2 W)) =
        (1 - (1 / 2 : ℝ)) * H * (1 + Real.logb 2 W) := by
      linear_combination (1 / 2 : ℝ) * H * (1 + Real.logb 2 W) * hcd1
    linarith
  -- 3. Causal light-cone depth event via `lem_lower_bound_partial_depth_2`:
  have hEd2 : (E_d2.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by
    let r : ℝ := c_d₂ * (Real.logb 2 d_sz - Real.logb 2 (Real.logb 2 H))
    by_cases hr : r < 1
    · have hsub0 : E_d2 ⊆ F.filter (fun f => optPartialDepth G X f m ≤ (0 : ENat)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
        have ht0 : t = 0 := Nat.lt_one_iff.mp (by exact_mod_cast lt_of_le_of_lt htle hr)
        exact Finset.mem_filter.mpr ⟨hfF, by rw [ht, ht0]; exact le_rfl⟩
      have hcard0 : E_d2.card ≤ 1 := by
        have h := (Finset.card_le_card hsub0).trans
          (lem_lower_bound_partial_depth_2 (by omega) hk G hGne hG X F hF_valid 0)
        simpa using h
      have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (by omega : 0 < F.card)
      rw [div_le_iff₀ hFpos]
      have h1 : (E_d2.card : ℝ) ≤ 1 := by exact_mod_cast hcard0
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) * (F.card : ℝ) := by
        have hFrw : (F.card : ℝ) = (2 : ℝ) ^ H := by
          rw [← hH_eq, Real.rpow_logb (by norm_num) (by norm_num) hFpos]
        rw [hFrw, ← Real.rpow_add (by norm_num)]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    · push Not at hr
      let d : ℕ := Nat.floor r
      have hd_le : (d : ℝ) ≤ r := Nat.floor_le (by linarith)
      have hsubd : E_d2 ⊆ F.filter (fun f => optPartialDepth G X f m ≤ (d : ENat)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
        exact Finset.mem_filter.mpr ⟨hfF, by rw [ht, Nat.cast_le]; exact Nat.le_floor htle⟩
      have hcnt := (Finset.card_le_card hsubd).trans
        (lem_lower_bound_partial_depth_2 (by omega) hk G hGne hG X F hF_valid d)
      rw [← hH_eq]
      refine lightCone_prob_half hk G hGne hF_ge2 hcnt ?_ (by omega)
      rw [hH_eq]
      exact partial_cone_bound hk hCpoly hd_pos hb hA_ge rfl hLk_ge rfl hbd2 hnpoly hr hd_le
  have hcard_u : (F.filter (fun f =>
        (∃ s : ℕ, optPartialSize G X f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ t : ℕ, optPartialDepth G X f m = t ∧ (t : ℝ) ≤ d_lb))).card ≤
      E_s.card + E_d1.card + E_d2.card := by
    calc _ ≤ (E_s ∪ (E_d1 ∪ E_d2)).card := Finset.card_le_card hunion
      _ ≤ E_s.card + (E_d1 ∪ E_d2).card := Finset.card_union_le _ _
      _ ≤ E_s.card + (E_d1.card + E_d2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = E_s.card + E_d1.card + E_d2.card := by omega
  have hcard_uR : ((F.filter (fun f =>
        (∃ s : ℕ, optPartialSize G X f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ t : ℕ, optPartialDepth G X f m = t ∧ (t : ℝ) ≤ d_lb))).card : ℝ) ≤
      (E_s.card : ℝ) + (E_d1.card : ℝ) + (E_d2.card : ℝ) := by exact_mod_cast hcard_u
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (by omega : 0 < F.card)
  convert (show ((F.filter (fun f =>
        (∃ s : ℕ, optPartialSize G X f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ t : ℕ, optPartialDepth G X f m = t ∧ (t : ℝ) ≤ d_lb))).card : ℝ) / F.card ≤
      3 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) from
    calc ((F.filter _).card : ℝ) / F.card
        ≤ ((E_s.card : ℝ) + (E_d1.card : ℝ) + (E_d2.card : ℝ)) / F.card :=
          div_le_div_of_nonneg_right hcard_uR hFpos.le
      _ = (E_s.card : ℝ) / F.card + (E_d1.card : ℝ) / F.card + (E_d2.card : ℝ) / F.card := by ring
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) + (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) +
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by linarith
      _ = 3 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by ring) using 2
  congr 2; ext; simp

/-- **Theorem (`thm:lower_bound_sparse`, `main.tex:240-242`)**:
For any fixed nonempty finite gate set `G` of max width `k ≥ 2`, `n ≥ 2`, and `1 ≤ d ≤ 2 ^ (n - 1)`,
let `F` be all sparse Boolean functions `{0,1}^n → {0,1}` of Hamming weight `d`, `W = n + 1 + m`,
and `H₀ = d * (n - log₂ d)`. All but a `2 ^ (-Ω(H₀))` fraction of `f ∈ F` require size
`Ω(H₀ / log₂ min(W, H₀))` and depth `Ω(max(H₀ / (W * log₂ W), log₂ d + log₂ (n - log₂ d)))`. -/
theorem thm_lower_bound_sparse {k : ℕ} (hk : 2 ≤ k)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k) :
    ∃ c_frac c_s c_d₁ c_d₂ : ℝ, 0 < c_frac ∧ 0 < c_s ∧ 0 < c_d₁ ∧ 0 < c_d₂ ∧
      ∀ (n d m : ℕ), 2 ≤ n → 1 ≤ d → d ≤ 2 ^ (n - 1) →
        let F : Finset ((Fin n → Bool) → (Fin 1 → Bool)) :=
          Finset.univ.filter fun f =>
            (Finset.univ.filter fun x : Fin n → Bool => f x 0 = true).card = d
        let W : ℝ := (n + 1 + m : ℕ)
        let H₀ : ℝ := (d : ℝ) * ((n : ℝ) - Real.logb 2 d)
        let s_lb : ℝ := c_s * H₀ / (1 + Real.logb 2 (min W H₀))
        let d_lb : ℝ := max (c_d₁ * H₀ / (W * (1 + Real.logb 2 W)))
          (c_d₂ * (Real.logb 2 d + Real.logb 2 ((n : ℝ) - Real.logb 2 d)))
        ((@Finset.filter _ (fun f =>
            (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
            (∃ t : ℕ, optDepth G f m = t ∧ (t : ℝ) ≤ d_lb))
            (Classical.decPred _) F).card : ℝ) / F.card ≤
          3 * (2 : ℝ) ^ (-c_frac * H₀) := by
  classical
  let A : ℝ := 1 + Real.logb 2 G.card
  have hA_ge : (1 : ℝ) ≤ A := by
    have : 0 ≤ Real.logb 2 G.card :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hGne.card_pos)
    linarith
  let L_k : ℝ := Real.logb 2 k
  have hLk_ge : (1 : ℝ) ≤ L_k := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
    norm_num; exact_mod_cast hk
  have hlog3k_nn : 0 ≤ Real.logb 2 (3 + (k : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 3 + k))
  let c_s : ℝ := 1 / (2 * (A + (k : ℝ) * (3 + Real.logb 2 (3 + k))))
  let c_d₁ : ℝ := 1 / (2 * (A + (k : ℝ)))
  let c_d₂ : ℝ := 1 / (4 * L_k * (8 + A + 4 * (k : ℝ)))
  have hcs_pos : (0 : ℝ) < c_s := by positivity
  refine ⟨1 / 2, c_s, c_d₁, c_d₂, by norm_num, hcs_pos, by positivity, by positivity,
    fun n d m hn hd hd_le => ?_⟩
  intro F W H₀ s_lb d_lb
  -- Compute `F.card = Nat.choose (2 ^ n) d`.
  have hFcard : F.card = Nat.choose (2 ^ n) d := by
    let φ : Finset (Fin n → Bool) → ((Fin n → Bool) → (Fin 1 → Bool)) :=
      fun X x _ => decide (x ∈ X)
    have hbij : F.card = (Finset.powersetCard d (Finset.univ : Finset (Fin n → Bool))).card := by
      refine (Finset.card_bij (fun X _ => φ X) ?_ ?_ ?_).symm
      · intro X hX
        rcases Finset.mem_powersetCard.mp hX with ⟨_, hcard⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hflt : Finset.univ.filter (fun x : Fin n → Bool => φ X x 0 = true) = X := by
          ext x; simp [φ]
        rw [hflt, hcard]
      · intro X₁ _ X₂ _ heq
        ext x
        have := congrFun (congrFun heq x) 0
        simpa [φ] using this
      · intro f hf
        let X := Finset.univ.filter fun x : Fin n → Bool => f x 0 = true
        refine ⟨X, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩, ?_⟩
        funext x j; fin_cases j
        simp [φ, X]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hd_le_2n : d ≤ 2 ^ n := hd_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  -- Lower bound `Real.logb 2 F.card ≥ H₀` via `pow_le_pow_mul_choose`:
  have hgap_ge1 : (1 : ℝ) ≤ (n : ℝ) - Real.logb 2 d := by
    have h1 : Real.logb 2 d ≤ (n - 1 : ℕ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hd)]
      rw [Real.rpow_natCast]
      exact_mod_cast hd_le
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
    linarith
  have hH₀_ge1 : (1 : ℝ) ≤ H₀ := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  -- Also `n ≤ 2 * H₀` for all `n ≥ 2`, `1 ≤ d ≤ 2^(n - 1)`!
  have hn_le_2H₀ : (n : ℝ) ≤ 2 * H₀ := by
    by_cases hd1 : d = 1
    · subst hd1; simp only [H₀, Nat.cast_one, Real.logb_one, sub_zero, one_mul]; linarith
    · by_cases hdh : d ≤ 2 ^ (n / 2)
      · have hlogd : Real.logb 2 d ≤ (n : ℝ) / 2 := by
          have h1 : Real.logb 2 d ≤ ((n / 2 : ℕ) : ℝ) := by
            rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hd), Real.rpow_natCast]
            exact_mod_cast hdh
          have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
            have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
            have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          linarith
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
        nlinarith
      · push Not at hdh
        have hpow : (n : ℝ) ≤ 2 * (2 : ℝ) ^ (n / 2) := by
          have hnat : n ≤ 2 * 2 ^ (n / 2) := by
            have h1 : n / 2 + 1 ≤ 2 ^ (n / 2) := succ_le_two_pow (n / 2)
            omega
          exact_mod_cast hnat
        have hd_gt : (2 : ℝ) ^ (n / 2) < (d : ℝ) := by exact_mod_cast hdh
        nlinarith
  have hH_ge_H₀ : H₀ ≤ Real.logb 2 F.card := by
    have hpow := pow_le_pow_mul_choose hd_le_2n
    have hpowR : ((2 ^ n : ℕ) : ℝ) ^ d ≤ (d : ℝ) ^ d * (F.card : ℝ) := by
      rw [hFcard]; exact_mod_cast hpow
    have hFpos : 0 < F.card := by
      rw [hFcard]; exact Nat.choose_pos hd_le_2n
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpowR
    rw [Real.logb_pow, Real.logb_mul (by positivity) (by exact_mod_cast hFpos.ne'),
      Real.logb_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    dsimp only [H₀]; linarith
  have hF_ge2 : 2 ≤ F.card := by
    have hFpos : (0 : ℝ) < (F.card : ℝ) := by
      rw [hFcard]; exact_mod_cast Nat.choose_pos hd_le_2n
    have h1 : (1 : ℝ) ≤ Real.logb 2 F.card := hH₀_ge1.trans hH_ge_H₀
    rw [Real.le_logb_iff_rpow_le (by norm_num) hFpos, Real.rpow_one] at h1
    exact_mod_cast h1
  have hH_le : (2 : ℝ) ^ (-(1 / 2 : ℝ) * Real.logb 2 F.card) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hW_ge2 : (2 : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast (by omega : 2 ≤ n + 1 + m)
  let E_s := F.filter (fun f => ∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb)
  let E_d1 := F.filter (fun f => ∃ t : ℕ, optDepth G f m = t ∧
    (t : ℝ) ≤ c_d₁ * H₀ / (W * (1 + Real.logb 2 W)))
  let E_d2 := F.filter (fun f => ∃ t : ℕ, optDepth G f m = t ∧
    (t : ℝ) ≤ c_d₂ * (Real.logb 2 d + Real.logb 2 ((n : ℝ) - Real.logb 2 d)))
  have hunion : F.filter (fun f =>
        (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ t : ℕ, optDepth G f m = t ∧ (t : ℝ) ≤ d_lb)) ⊆ E_s ∪ (E_d1 ∪ E_d2) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfF, hs | ⟨t, ht, htle⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfF, hs⟩)
    · rcases le_max_iff.mp htle with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hfF, t, ht, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfF, t, ht, h2⟩))
  -- 1. Size event via `lem_lower_bound_size`:
  have hEs : (E_s.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) := by
    have hmin_ge1 : (1 : ℝ) ≤ min W H₀ := le_min (by linarith) (by linarith)
    have hlog_min_nn : 0 ≤ Real.logb 2 (min W H₀) := Real.logb_nonneg (by norm_num) hmin_ge1
    have hs_nn : 0 ≤ s_lb := by positivity
    let s : ℕ := Nat.floor s_lb
    have hs_le : (s : ℝ) ≤ s_lb := Nat.floor_le hs_nn
    have hsub : E_s ⊆ F.filter (fun f => optSize G f m ≤ (s : ENat)) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
      exact Finset.mem_filter.mpr ⟨hfF, by rw [ht, Nat.cast_le]; exact Nat.le_floor htle⟩
    have hcnt := (Finset.card_le_card hsub).trans
      (lem_lower_bound_size (n := n) (b := 1) (m := m) (by omega) G hGne hG F s)
    have hs_le_H₀ : (s : ℝ) ≤ H₀ := by
      have hcs_le1 : c_s ≤ 1 := by
        dsimp only [c_s]
        have : 0 ≤ Real.logb 2 (3 + (k : ℝ)) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 3 + k))
        rw [div_le_one (by positivity)]; nlinarith
      calc (s : ℝ) ≤ s_lb := hs_le
        _ ≤ c_s * H₀ := div_le_self (by positivity) (by linarith)
        _ ≤ H₀ := by nlinarith
    have hWs_le : ((n + 1 + min m (k * s) : ℕ) : ℝ) ≤ (3 + (k : ℝ)) * min W H₀ := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rcases le_total W H₀ with hWH | hHW
      · rw [min_eq_left hWH]
        have h1 : ((min m (k * s) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.min_le_left _ _
        have hWeq : (n : ℝ) + 1 + (m : ℝ) = W := by dsimp only [W]; push_cast; ring
        nlinarith
      · rw [min_eq_right hHW]
        have h1 : ((min m (k * s) : ℕ) : ℝ) ≤ (k : ℝ) * H₀ := by
          have : ((min m (k * s) : ℕ) : ℝ) ≤ (k : ℝ) * (s : ℝ) := by
            exact_mod_cast Nat.min_le_right _ _
          nlinarith
        nlinarith
    have hWR_ge1 : (1 : ℝ) ≤ (3 + (k : ℝ)) * min W H₀ := by nlinarith
    have hcountR : (E_s.card : ℝ) ≤
        ((s + 1 : ℕ) : ℝ) * ((G.card : ℝ) * ((3 + (k : ℝ)) * min W H₀) ^ k) ^ s := by
      have h1 : (E_s.card : ℝ) ≤ ((s + 1 : ℕ) : ℝ) *
          ((G.card : ℝ) * ((n + 1 + min m (k * s) : ℕ) : ℝ) ^ k) ^ s := by exact_mod_cast hcnt
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hWs_le k)
          (Nat.cast_nonneg _)) s
    refine (prob_bound_of_count_le hF_ge2 hGne.card_pos hWR_ge1 (by norm_num) (by norm_num)
      hcountR ?_).trans hH_le
    have hlog_rhs : Real.logb 2 ((3 + (k : ℝ)) * min W H₀) =
        Real.logb 2 (3 + (k : ℝ)) + Real.logb 2 (min W H₀) :=
      Real.logb_mul (by positivity) (by linarith)
    have hlk_nn : 0 ≤ Real.logb 2 (3 + (k : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 3 + k))
    have hden_pos : (0 : ℝ) < 1 + Real.logb 2 G.card +
        (k : ℝ) * Real.logb 2 ((3 + (k : ℝ)) * min W H₀) := by rw [hlog_rhs]; positivity
    refine hs_le.trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH_ge_H₀ (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)) hden_pos.le)
    change c_s * H₀ / (1 + Real.logb 2 (min W H₀)) ≤
      (1 - (1 / 2 : ℝ)) * H₀ /
        (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 ((3 + (k : ℝ)) * min W H₀))
    rw [div_le_div_iff₀ (by linarith) hden_pos, hlog_rhs]
    have hcs_eq : c_s * (2 * (A + (k : ℝ) * (3 + Real.logb 2 (3 + k)))) = 1 := by
      dsimp only [c_s]; field_simp
    have hcmp : A + (k : ℝ) * (Real.logb 2 (3 + (k : ℝ)) + Real.logb 2 (min W H₀)) ≤
        (A + (k : ℝ) * (3 + Real.logb 2 (3 + k))) * (1 + Real.logb 2 (min W H₀)) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h2 : 0 ≤ (A + (k : ℝ) * (2 + Real.logb 2 (3 + k))) * Real.logb 2 (min W H₀) := by
        positivity
      nlinarith
    have hcsH_nn : 0 ≤ c_s * H₀ := by dsimp only [c_s]; positivity
    have hmul := mul_le_mul_of_nonneg_left hcmp hcsH_nn
    have hcancel : c_s * H₀ * ((A + (k : ℝ) * (3 + Real.logb 2 (3 + k))) *
        (1 + Real.logb 2 (min W H₀))) = (1 - (1 / 2 : ℝ)) * H₀ * (1 + Real.logb 2 (min W H₀)) := by
      linear_combination (1 / 2 : ℝ) * H₀ * (1 + Real.logb 2 (min W H₀)) * hcs_eq
    linarith
  -- 2. Width-based depth event via `lem_lower_bound_depth_1_prob`:
  have hEd1 : (E_d1.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) := by
    have hprob := lem_lower_bound_depth_1_prob (n := n) (b := 1) (m := m) (by omega)
      G hGne hG F hF_ge2 (ε := 1 / 2) (by norm_num) (by norm_num)
    refine ((div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hprob).trans hH_le
    exact_mod_cast Finset.card_le_card (fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
      refine Finset.mem_filter.mpr ⟨hfF, t, ht, htle.trans ?_⟩
      have hlogW_nn : 0 ≤ Real.logb 2 W := Real.logb_nonneg (by norm_num) (by linarith)
      have hden1 : (0 : ℝ) < W * (1 + Real.logb 2 W) := by positivity
      have hden2 : (0 : ℝ) < W * (A + (k : ℝ) * Real.logb 2 W) := by positivity
      refine le_trans ?_ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH_ge_H₀ (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)) hden2.le)
      change c_d₁ * H₀ / (W * (1 + Real.logb 2 W)) ≤
        (1 - (1 / 2 : ℝ)) * H₀ / (W * (A + (k : ℝ) * Real.logb 2 W))
      rw [div_le_div_iff₀ hden1 hden2]
      have hcd1 : c_d₁ * (2 * (A + (k : ℝ))) = 1 := by dsimp only [c_d₁]; field_simp
      have hden_le : A + (k : ℝ) * Real.logb 2 W ≤ (A + (k : ℝ)) * (1 + Real.logb 2 W) := by
        nlinarith
      have hcd1_nn : 0 ≤ c_d₁ := by dsimp only [c_d₁]; positivity
      have hHW_nn : 0 ≤ c_d₁ * H₀ * W := by positivity
      have hmul := mul_le_mul_of_nonneg_left hden_le hHW_nn
      have hcancel : c_d₁ * H₀ * W * ((A + (k : ℝ)) * (1 + Real.logb 2 W)) =
          (1 - (1 / 2 : ℝ)) * H₀ * (W * (1 + Real.logb 2 W)) := by
        linear_combination (1 / 2 : ℝ) * H₀ * W * (1 + Real.logb 2 W) * hcd1
      linarith)
  -- 3. Causal light-cone depth event via `lem_lower_bound_depth_2`:
  have hEd2 : (E_d2.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) := by
    have hlogH₀_eq : Real.logb 2 d + Real.logb 2 ((n : ℝ) - Real.logb 2 d) = Real.logb 2 H₀ := by
      dsimp only [H₀]
      rw [Real.logb_mul (by exact_mod_cast (by omega : d ≠ 0)) (by linarith)]
    let r : ℝ := c_d₂ * (Real.logb 2 d + Real.logb 2 ((n : ℝ) - Real.logb 2 d))
    by_cases hr : r < 1
    · have hsub0 : E_d2 ⊆ F.filter (fun f => optDepth G f m ≤ (0 : ENat)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
        have ht0 : t = 0 := Nat.lt_one_iff.mp (by exact_mod_cast lt_of_le_of_lt htle hr)
        exact Finset.mem_filter.mpr ⟨hfF, by rw [ht, ht0]; exact le_rfl⟩
      have hcard0 : E_d2.card ≤ 1 := by
        have h := (Finset.card_le_card hsub0).trans
          (lem_lower_bound_depth_2 (n := n) (b := 1) (m := m) (by omega) hk G hGne hG F 0)
        simpa using h
      have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (by omega : 0 < F.card)
      refine le_trans ?_ hH_le
      rw [div_le_iff₀ hFpos]
      have h1 : (E_d2.card : ℝ) ≤ 1 := by exact_mod_cast hcard0
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * Real.logb 2 F.card) * (F.card : ℝ) := by
        have hFrw : (F.card : ℝ) = (2 : ℝ) ^ Real.logb 2 F.card :=
          (Real.rpow_logb (by norm_num) (by norm_num) hFpos).symm
        conv_rhs => arg 2; rw [hFrw]
        rw [← Real.rpow_add (by norm_num)]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    · push Not at hr
      let t : ℕ := Nat.floor r
      have ht_le : (t : ℝ) ≤ r := Nat.floor_le (by linarith)
      have hsubt : E_d2 ⊆ F.filter (fun f => optDepth G f m ≤ (t : ENat)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfF, u, hu, hule⟩
        exact Finset.mem_filter.mpr ⟨hfF, by rw [hu, Nat.cast_le]; exact Nat.le_floor hule⟩
      have hcnt := (Finset.card_le_card hsubt).trans
        (lem_lower_bound_depth_2 (n := n) (b := 1) (m := m) (by omega) hk G hGne hG F t)
      refine (lightCone_prob_half hk G hGne hF_ge2 hcnt ?_ (by omega)).trans hH_le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hH_ge_H₀ (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have hr' : 1 ≤ c_d₂ * Real.logb 2 H₀ := by rw [← hlogH₀_eq]; exact hr
      have ht' : (t : ℝ) ≤ c_d₂ * Real.logb 2 H₀ := by rw [← hlogH₀_eq]; exact ht_le
      exact sparse_cone_bound hk hA_ge rfl hLk_ge rfl hH₀_ge1 hn_le_2H₀ hr' ht'
  have hcard_u : (F.filter (fun f =>
        (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ t : ℕ, optDepth G f m = t ∧ (t : ℝ) ≤ d_lb))).card ≤
      E_s.card + E_d1.card + E_d2.card := by
    calc _ ≤ (E_s ∪ (E_d1 ∪ E_d2)).card := Finset.card_le_card hunion
      _ ≤ E_s.card + (E_d1 ∪ E_d2).card := Finset.card_union_le _ _
      _ ≤ E_s.card + (E_d1.card + E_d2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = E_s.card + E_d1.card + E_d2.card := by omega
  have hcard_uR : ((F.filter (fun f =>
        (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ t : ℕ, optDepth G f m = t ∧ (t : ℝ) ≤ d_lb))).card : ℝ) ≤
      (E_s.card : ℝ) + (E_d1.card : ℝ) + (E_d2.card : ℝ) := by exact_mod_cast hcard_u
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (by omega : 0 < F.card)
  convert (show ((F.filter (fun f =>
        (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ t : ℕ, optDepth G f m = t ∧ (t : ℝ) ≤ d_lb))).card : ℝ) / F.card ≤
      3 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) from
    calc ((F.filter _).card : ℝ) / F.card
        ≤ ((E_s.card : ℝ) + (E_d1.card : ℝ) + (E_d2.card : ℝ)) / F.card :=
          div_le_div_of_nonneg_right hcard_uR hFpos.le
      _ = (E_s.card : ℝ) / F.card + (E_d1.card : ℝ) / F.card + (E_d2.card : ℝ) / F.card := by ring
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) + (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) +
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) := by linarith
      _ = 3 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * H₀) := by ring) using 2
  congr 2; ext; simp


end Papers.arxiv_2607_28402

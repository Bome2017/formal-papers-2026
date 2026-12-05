module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.Stage3Verifier

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage 3 Sub-`2 ^ n` Randomized Algorithm (`alg:coloring`, `main.tex:409-529`)

This module performs the real-analytic parameter selection (`η_q`, `ζ_q`, `D_A`, `T`, `N_0`) for
Stage 3 of `Algorithm alg:coloring` (`main.tex:409-529`) and assembles **`stage3_raw`**, proving
that for every `k ≥ 3` there exist parameters `T ≥ 1`, `η > 0`, `d = degenDegree k (k * T)`,
`ε ∈ (0, 1)`, a coin-length function `ℓ` depending only on `x.G.n`, and a verifier `V` running in
multi-tape TM time and space `O((2 - ε) ^ n)` with unconditional soundness and one-sided rejection
error `≤ 3 / 4` on every `k`-colorable profile instance outside Branches 1 and 2.

## Main results

* `Papers.arxiv_2607_27159.stage3_raw`: raw Stage 3 verifier, coin-length certificate (depending
  only on `G.n`), `O((2 - ε) ^ n)` time/space bounds, unconditional soundness, and one-sided error
  `≤ 3 / 4` on Stage-3 instances.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Elementary real-analytic rounding helpers for Stage 3 -/

private theorem ceil_div_le_real {a b : ℕ} (hb : 0 < b) :
    (((a + b - 1) / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_iff_lt_or_eq]; left
  have h1 : b * ((a + b - 1) / b) ≤ a + b - 1 := Nat.mul_div_le (a + b - 1) b
  have h2 : ((b : ℝ) * (((a + b - 1) / b : ℕ) : ℝ)) ≤ (a : ℝ) + (b : ℝ) - 1 := by
    have hge1 : 1 ≤ a + b := by omega
    have hcast : ((b * ((a + b - 1) / b) : ℕ) : ℝ) ≤ ((a + b - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  rw [← sub_pos]
  have hdiff : (a : ℝ) / (b : ℝ) + 1 - (((a + b - 1) / b : ℕ) : ℝ) =
      ((a : ℝ) + (b : ℝ) - (b : ℝ) * (((a + b - 1) / b : ℕ) : ℝ)) / (b : ℝ) := by
    field_simp [hb_pos.ne']
  rw [hdiff]
  exact div_pos (by linarith) hb_pos

private theorem sub_floor_div_le_real {D : ℕ} (hD : 0 < D) (n : ℕ) :
    ((n - n / D : ℕ) : ℝ) ≤ (1 - 1 / (D : ℝ)) * (n : ℝ) + 1 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hle : n / D ≤ n := Nat.div_le_self n D
  rw [Nat.cast_sub hle]
  have hdm : n < D * (n / D) + D := by
    have h1 := Nat.div_add_mod n D
    have h2 := Nat.mod_lt n hD
    omega
  have hdm_r : (n : ℝ) < (D : ℝ) * ((n / D : ℕ) : ℝ) + (D : ℝ) := by exact_mod_cast hdm
  have hdiv : (n : ℝ) / (D : ℝ) - 1 ≤ ((n / D : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hD_pos]; linarith
  have h1 : (1 - 1 / (D : ℝ)) * (n : ℝ) + 1 = (n : ℝ) - (n : ℝ) / (D : ℝ) + 1 := by ring
  linarith

private theorem nat_pow_le_two_rpow_stage3 {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    ((a ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (a : ℝ) * (m : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbase : (2 : ℝ) ^ Real.logb 2 (a : ℝ) = (a : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) ha_pos
  rw [Real.rpow_mul (by norm_num), hbase, Real.rpow_natCast, Nat.cast_pow]

private theorem two_rpow_of_le_lin_stage3 {A C r : ℝ} {n : ℕ} (hA : A ≤ r * (n : ℝ) + C) :
    (2 : ℝ) ^ A ≤ (2 : ℝ) ^ C * (2 : ℝ) ^ (r * (n : ℝ)) := by
  calc (2 : ℝ) ^ A ≤ (2 : ℝ) ^ (r * (n : ℝ) + C) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hA
    _ = (2 : ℝ) ^ (r * (n : ℝ)) * (2 : ℝ) ^ C := Real.rpow_add (by norm_num) _ _
    _ = (2 : ℝ) ^ C * (2 : ℝ) ^ (r * (n : ℝ)) := mul_comm _ _

private theorem div_two_pow_le_inv {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (2 : ℝ) ^ (2 * n + 10) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hsq : n * n ≤ 2 ^ (2 * n + 10) := by
    calc n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hlt.le hlt.le
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (2 * n + 10) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsq_r : (n : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (2 * n + 10) := by exact_mod_cast hsq
  rw [div_le_div_iff₀ (by positivity) hn_pos, one_mul]
  exact hsq_r

/-! ### Asymptotic sub-`2 ^ n` envelope for Stage 3 -/

private theorem stage3_asymptotics
    {k num den D_A T N_0 num_z den_z d_exp d_w d_poly d_p : ℕ}
    {η_q ζ_q : ℚ} {H_eta σ δ_all : ℝ}
    (hk : 3 ≤ k) (hD1 : 1 ≤ D_A) (hT1 : 1 ≤ T) (hdenz_pos : 0 < den_z)
    (hηq0 : 0 < (η_q : ℝ)) (hηq_lt_half : (η_q : ℝ) < 1 / 2)
    (hnum_den_le : ∀ n : ℕ, (((num * n) / den : ℕ) : ℝ) ≤ (1 / 2 - (η_q : ℝ)) * (n : ℝ))
    (hH_eq : H_eta = binEntropyBits (1 / 2 - (η_q : ℝ))) (hH_nn : 0 ≤ H_eta)
    (hζ_pos : 0 < (ζ_q : ℝ)) (hζ_eq : (ζ_q : ℝ) = (num_z : ℝ) / (den_z : ℝ))
    (hσ_pos : 0 < σ) (hσ_eq : σ = 2 * ((k + 4 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) / (T : ℝ))
    (hδ_pos : 0 < δ_all) (hδ_lt1 : δ_all < 1)
    (hrate_Q : σ + (ζ_q : ℝ) / (D_A : ℝ) + (1 - 1 / (D_A : ℝ)) ≤ δ_all)
    (hrate_H : σ + (ζ_q : ℝ) / (D_A : ℝ) + H_eta ≤ δ_all)
    (hrate_W : σ + (ζ_q : ℝ) / (D_A : ℝ) + (d_w : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ)) ≤ δ_all)
    (hrate_C : (d_exp : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ)) ≤ δ_all) :
    ∃ (ε : ℝ) (C : ℕ), 0 < ε ∧ ε < 1 ∧
      (∀ x : ProfileInput k,
        let e_reps := (num_z * (x.G.n / D_A) + den_z - 1) / den_z
        (stage3CoinLen k D_A T N_0 num_z den_z x : ℝ) +
          (((2 ^ e_reps + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) +
          (((2 ^ e_reps + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ (x : ProfileInput k) (w : List Bool),
        w.length = stage3CoinLen k D_A T N_0 num_z den_z x →
        let n := x.G.n
        let m_S := (2 * (k + 4) * n + T - 1) / T
        let a_fixed := n / D_A
        let e_reps := (num_z * a_fixed + den_z - 1) / den_z
        let t_reps := 2 ^ e_reps
        let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
        ((encProfileInput k x).length : ℝ) +
          (((2 ^ e_reps + 1) ^ d_exp * (n + 1) ^ d_poly : ℕ) : ℝ) +
          (((2 ^ e_reps + 1) ^ d_exp * (n + 1) ^ d_poly : ℕ) : ℝ) +
          (((k ^ m_S * t_reps + 1) * (2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1) *
            (n + 1) ^ d_p : ℕ) : ℝ) +
          (((k ^ m_S * t_reps + 1) * (2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1) *
            (n + 1) ^ d_p : ℕ) : ℝ) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n + C) := by
  have hD_pos : (0 : ℝ) < (D_A : ℝ) := by exact_mod_cast hD1
  have hlogk_pos : 0 < Real.logb 2 (k : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < k by omega))
  set e_fin := max (d_poly + 4) (d_p + 2 * d_w + 4)
  obtain ⟨ε, hε0, hε1, C_sub, _, hsub⟩ := exists_subtwo_of_exp_lt_one hδ_lt1 e_fin
  let K_km : ℝ := (2 : ℝ) ^ Real.logb 2 (k : ℝ)
  let K_tr : ℝ := 4
  let K_M : ℝ := (((2 * (k + 4) + T + 16) * 20 : ℕ) : ℝ)
  let K_c : ℝ := K_tr ^ d_exp + 2 * K_M * K_tr + 4
  let K_v : ℝ := 2 * K_km * K_tr * (2 + 1 + (2 * K_M * K_tr) ^ d_w + 1) + 5 * k + 64
  let C : ℕ := Nat.ceil (C_sub * (4 * K_c + 4 * K_v + 16)) + 16
  have hKkm_ge1 : (1 : ℝ) ≤ K_km := Real.one_le_rpow (by norm_num) hlogk_pos.le
  have hKM_ge1 : (1 : ℝ) ≤ K_M := by dsimp only [K_M]; norm_cast; omega
  have hkm_bd : ∀ n : ℕ,
      (((k ^ ((2 * (k + 4) * n + T - 1) / T) : ℕ) : ℝ)) ≤ K_km * (2 : ℝ) ^ (σ * (n : ℝ)) := by
    intro n
    set m_S := (2 * (k + 4) * n + T - 1) / T
    have hm_r : (m_S : ℝ) ≤ (2 * ((k + 4 : ℕ) : ℝ) * (n : ℝ)) / (T : ℝ) + 1 := by
      have h := ceil_div_le_real (a := 2 * (k + 4) * n) hT1
      simpa [m_S, Nat.cast_mul, mul_assoc] using h
    have hexp : Real.logb 2 (k : ℝ) * (m_S : ℝ) ≤ σ * (n : ℝ) + Real.logb 2 (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hm_r hlogk_pos.le
      have heq : Real.logb 2 (k : ℝ) * ((2 * ((k + 4 : ℕ) : ℝ) * (n : ℝ)) / (T : ℝ) + 1) =
          σ * (n : ℝ) + Real.logb 2 (k : ℝ) := by rw [hσ_eq]; ring
      linarith only [h1, heq]
    exact (nat_pow_le_two_rpow_stage3 (by omega) m_S).trans (two_rpow_of_le_lin_stage3 hexp)
  have htr_bd : ∀ n : ℕ,
      let e_reps := (num_z * (n / D_A) + den_z - 1) / den_z
      ((2 ^ e_reps + 1 : ℕ) : ℝ) ≤ K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) := by
    intro n e_reps
    have ha_r : ((n / D_A : ℕ) : ℝ) ≤ (n : ℝ) / (D_A : ℝ) := by
      rw [le_div_iff₀ hD_pos]; exact_mod_cast Nat.div_mul_le_self n D_A
    have he_r : (e_reps : ℝ) ≤ ((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ) + 1 := by
      have h1 := ceil_div_le_real (a := num_z * (n / D_A)) hdenz_pos
      have h2 : ((num_z * (n / D_A) : ℕ) : ℝ) / (den_z : ℝ) = (ζ_q : ℝ) * ((n / D_A : ℕ) : ℝ) := by
        rw [Nat.cast_mul, hζ_eq, div_mul_eq_mul_div]
      have h3 : (ζ_q : ℝ) * ((n / D_A : ℕ) : ℝ) ≤ ((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left ha_r hζ_pos.le
        have heq : (ζ_q : ℝ) * ((n : ℝ) / (D_A : ℝ)) = ((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ) := by ring
        linarith only [hmul, heq]
      dsimp only [e_reps]; linarith only [h1, h2, h3]
    have h2e : ((2 ^ e_reps : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) := by
      have hcast : ((2 ^ e_reps : ℕ) : ℝ) = (2 : ℝ) ^ (e_reps : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; rfl
      rw [hcast]
      simpa [Real.rpow_one] using two_rpow_of_le_lin_stage3 he_r
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    rw [Nat.cast_add, Nat.cast_one]; dsimp only [K_tr]; linarith only [h2e, hge1]
  have hcoin_len_bd : ∀ x : ProfileInput k,
      ((stage3CoinLen k D_A T N_0 num_z den_z x + 1 : ℕ) : ℝ) ≤
        2 * K_M * K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (x.G.n : ℝ)) *
          ((x.G.n : ℝ) + 1) ^ 2 := by
    intro x
    set n := x.G.n
    set m_S := (2 * (k + 4) * n + T - 1) / T
    set a_fixed := n / D_A
    set e_reps := (num_z * a_fixed + den_z - 1) / den_z
    have hnat_le : stage3CoinLen k D_A T N_0 num_z den_z x ≤
        (2 ^ e_reps + 1) * ((2 * (k + 4) + T + 16) * 20 * (n + 1) ^ 2) := by
      by_cases hlt : n < N_0
      · rw [stage3CoinLen_of_lt hlt]; exact Nat.zero_le _
      · rw [stage3CoinLen_of_ge (by omega : N_0 ≤ n)]
        have hN1 : 1 ≤ n + 1 := Nat.succ_pos _
        have hmS : m_S ≤ (2 * (k + 4) + T + 16) * (n + 1) := by
          have h1 : m_S ≤ 2 * (k + 4) * n + T := (Nat.div_le_self _ _).trans (by omega)
          have h2 : T ≤ T * (n + 1) := Nat.le_mul_of_pos_right T hN1
          have h3 : 2 * (k + 4) * n ≤ 2 * (k + 4) * (n + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
          have hdist : (2 * (k + 4) + T + 16) * (n + 1) =
              2 * (k + 4) * (n + 1) + T * (n + 1) + 16 * (n + 1) := by ring
          omega
        have hSb : m_S * (n + 10) ≤ (2 * (k + 4) + T + 16) * 10 * (n + 1) ^ 2 := by
          calc _ ≤ ((2 * (k + 4) + T + 16) * (n + 1)) * (10 * (n + 1)) :=
                Nat.mul_le_mul hmS (by omega)
            _ = (2 * (k + 4) + T + 16) * 10 * (n + 1) ^ 2 := by ring
        have hAb : a_fixed * (2 * n + 10) ≤ (2 * (k + 4) + T + 16) * 10 * (n + 1) ^ 2 := by
          have ha : a_fixed ≤ (2 * (k + 4) + T + 16) * (n + 1) :=
            ((Nat.div_le_self n D_A).trans (Nat.le_succ n)).trans
              (Nat.le_mul_of_pos_left _ (by omega))
          calc _ ≤ ((2 * (k + 4) + T + 16) * (n + 1)) * (10 * (n + 1)) :=
                Nat.mul_le_mul ha (by omega)
            _ = (2 * (k + 4) + T + 16) * 10 * (n + 1) ^ 2 := by ring
        have h1 : m_S * (n + 10) ≤ (2 ^ e_reps + 1) * ((2 * (k + 4) + T + 16) * 10 * (n + 1) ^ 2) :=
          hSb.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        have h2 : 2 ^ e_reps * (a_fixed * (2 * n + 10)) ≤
            (2 ^ e_reps + 1) * ((2 * (k + 4) + T + 16) * 10 * (n + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.le_succ _) hAb
        have hdist : (2 ^ e_reps + 1) * ((2 * (k + 4) + T + 16) * 20 * (n + 1) ^ 2) =
            (2 ^ e_reps + 1) * ((2 * (k + 4) + T + 16) * 10 * (n + 1) ^ 2) +
            (2 ^ e_reps + 1) * ((2 * (k + 4) + T + 16) * 10 * (n + 1) ^ 2) := by ring
        exact (Nat.add_le_add h1 h2).trans_eq hdist.symm
    have hcast : (stage3CoinLen k D_A T N_0 num_z den_z x : ℝ) ≤
        K_M * K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) * ((n : ℝ) + 1) ^ 2 := by
      have h1 : (stage3CoinLen k D_A T N_0 num_z den_z x : ℝ) ≤
          ((2 ^ e_reps + 1 : ℕ) : ℝ) * (K_M * ((n : ℝ) + 1) ^ 2) := by
        dsimp only [K_M]; exact_mod_cast hnat_le
      calc _ ≤ (K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ))) *
            (K_M * ((n : ℝ) + 1) ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_right (htr_bd n) (by positivity))
        _ = K_M * K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) * ((n : ℝ) + 1) ^ 2 := by
            ring
    have hge1 : (1 : ℝ) ≤ K_M * K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) *
        ((n : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h3 : (1 : ℝ) ≤ K_M * K_tr := by dsimp only [K_tr]; linarith only [hKM_ge1]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h1) h2
    rw [Nat.cast_add, Nat.cast_one]; linarith only [hcast, hge1]
  have hTcoin_bd : ∀ x : ProfileInput k,
      let e_reps := (num_z * (x.G.n / D_A) + den_z - 1) / den_z
      ((((2 ^ e_reps + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ)) ≤
        K_c * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
    intro x e_reps
    set n := x.G.n
    have hnr1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (((2 ^ e_reps + 1 : ℕ) : ℝ)) ^ d_exp ≤
        K_tr ^ d_exp * (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
      calc _ ≤ (K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ))) ^ d_exp :=
            pow_le_pow_left₀ (by positivity) (htr_bd n) d_exp
        _ = K_tr ^ d_exp * ((2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ))) ^ d_exp :=
            mul_pow _ _ _
        _ = K_tr ^ d_exp * (2 : ℝ) ^ (((d_exp : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ))) * (n : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; congr 2; ring
        _ ≤ K_tr ^ d_exp * (2 : ℝ) ^ (δ_all * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hrate_C (Nat.cast_nonneg n))) (by positivity)
    have h2 : (((n + 1 : ℕ) : ℝ)) ^ d_poly ≤ ((n : ℝ) + 1) ^ e_fin := by
      rw [Nat.cast_add, Nat.cast_one]; exact pow_le_pow_right₀ hnr1 (by omega)
    have hK_le : K_tr ^ d_exp ≤ K_c := by
      have hnn : (0 : ℝ) ≤ 2 * K_M * K_tr + 4 := by positivity
      dsimp only [K_c]; linarith only [hnn]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    calc _ ≤ (K_tr ^ d_exp * (2 : ℝ) ^ (δ_all * (n : ℝ))) * ((n : ℝ) + 1) ^ e_fin :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = K_tr ^ d_exp * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ e_fin) := by ring
      _ ≤ K_c * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ e_fin) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
  have hTver_bd : ∀ (x : ProfileInput k) (w : List Bool),
      w.length = stage3CoinLen k D_A T N_0 num_z den_z x →
      let n := x.G.n
      let m_S := (2 * (k + 4) * n + T - 1) / T
      let a_fixed := n / D_A
      let e_reps := (num_z * a_fixed + den_z - 1) / den_z
      let t_reps := 2 ^ e_reps
      let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
      (((k ^ m_S * t_reps + 1) * (2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1) *
          (n + 1) ^ d_p : ℕ) : ℝ) ≤
        K_v * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ e_fin) := by
    intro x w hw n m_S a_fixed e_reps t_reps Sx
    have hnr1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hkm := hkm_bd n
    have htr := htr_bd n
    have hkt_ge1 : (1 : ℝ) ≤ K_km * K_tr * (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (1 : ℝ) ≤ K_km * K_tr := by dsimp only [K_tr]; linarith only [hKkm_ge1]
      exact one_le_mul_of_one_le_of_one_le h2 h1
    have hkt_bd : ((k ^ m_S * t_reps + 1 : ℕ) : ℝ) ≤
        2 * K_km * K_tr * (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) := by
      have ht_le : ((t_reps : ℕ) : ℝ) ≤ ((2 ^ e_reps + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      have hmul : ((k ^ m_S * t_reps : ℕ) : ℝ) ≤
          K_km * K_tr * (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) := by
        rw [Nat.cast_mul]
        calc _ ≤ (K_km * (2 : ℝ) ^ (σ * (n : ℝ))) *
              (K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ))) :=
              mul_le_mul hkm (ht_le.trans htr) (by positivity) (by positivity)
          _ = K_km * K_tr * ((2 : ℝ) ^ (σ * (n : ℝ)) *
              (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ))) := by ring
          _ = K_km * K_tr * (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 2; ring
      rw [Nat.cast_add, Nat.cast_one]; linarith only [hmul, hkt_ge1]
    set E_pre : ℝ := (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ))
    have hP1 : E_pre * ((2 ^ (n - a_fixed) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
      have h2a : ((2 ^ (n - a_fixed) : ℕ) : ℝ) ≤
          2 * (2 : ℝ) ^ ((1 - 1 / (D_A : ℝ)) * (n : ℝ)) := by
        have hcast : ((2 ^ (n - a_fixed) : ℕ) : ℝ) = (2 : ℝ) ^ ((n - a_fixed : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; push_cast; rfl
        rw [hcast]
        simpa [Real.rpow_one] using two_rpow_of_le_lin_stage3 (sub_floor_div_le_real hD1 n)
      calc _ ≤ E_pre * (2 * (2 : ℝ) ^ ((1 - 1 / (D_A : ℝ)) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h2a (by positivity)
        _ = 2 * (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ) + (1 - 1 / (D_A : ℝ))) * (n : ℝ)) := by
            dsimp only [E_pre]
            rw [mul_left_comm, ← Real.rpow_add (by norm_num)]; congr 2; ring
        _ ≤ 2 * (2 : ℝ) ^ (δ_all * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hrate_Q (Nat.cast_nonneg n))) (by norm_num)
    have hP2 : E_pre * (Sx : ℝ) ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
      have hSx : (Sx : ℝ) ≤ (2 : ℝ) ^ (H_eta * (n : ℝ)) := by
        rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · simp [Sx, hn0]
        · rw [hH_eq]
          exact sum_choose_le_two_rpow_binEntropyBits_of_le (by linarith only [hηq0])
            (by linarith only [hηq_lt_half]) (hnum_den_le n)
      calc _ ≤ E_pre * (2 : ℝ) ^ (H_eta * (n : ℝ)) := mul_le_mul_of_nonneg_left hSx (by positivity)
        _ = (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ) + H_eta) * (n : ℝ)) := by
            dsimp only [E_pre]; rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hrate_H (Nat.cast_nonneg n))
    have hP3 : E_pre * (((w.length + 1) ^ d_w : ℕ) : ℝ) ≤
        (2 * K_M * K_tr) ^ d_w * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w)) := by
      have hcl := hcoin_len_bd x
      rw [← hw] at hcl
      have hpow : (((w.length + 1 : ℕ) : ℝ)) ^ d_w ≤
          (2 * K_M * K_tr) ^ d_w * (2 : ℝ) ^ (((d_w : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ))) * (n : ℝ)) *
            ((n : ℝ) + 1) ^ (2 * d_w) := by
        calc _ ≤ (2 * K_M * K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) *
              ((n : ℝ) + 1) ^ 2) ^ d_w := pow_le_pow_left₀ (by positivity) hcl d_w
          _ = (2 * K_M * K_tr) ^ d_w *
              ((2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ))) ^ d_w *
              (((n : ℝ) + 1) ^ 2) ^ d_w := by rw [mul_pow, mul_pow]
          _ = (2 * K_M * K_tr) ^ d_w *
              (2 : ℝ) ^ (((d_w : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ))) * (n : ℝ)) *
              ((n : ℝ) + 1) ^ (2 * d_w) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), ← pow_mul]
              congr 3; ring
      have hcast_eq : (((w.length + 1) ^ d_w : ℕ) : ℝ) = (((w.length + 1 : ℕ) : ℝ)) ^ d_w := by
        push_cast; rfl
      rw [hcast_eq]
      calc _ ≤ E_pre * ((2 * K_M * K_tr) ^ d_w *
            (2 : ℝ) ^ (((d_w : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ))) * (n : ℝ)) *
            ((n : ℝ) + 1) ^ (2 * d_w)) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * K_M * K_tr) ^ d_w *
            ((2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ) +
              (d_w : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ))) * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w)) := by
            dsimp only [E_pre]
            rw [show (2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) *
                ((2 * K_M * K_tr) ^ d_w *
                  (2 : ℝ) ^ (((d_w : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ))) * (n : ℝ)) *
                  ((n : ℝ) + 1) ^ (2 * d_w)) =
                (2 * K_M * K_tr) ^ d_w *
                  (((2 : ℝ) ^ ((σ + (ζ_q : ℝ) / (D_A : ℝ)) * (n : ℝ)) *
                    (2 : ℝ) ^ (((d_w : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ))) * (n : ℝ))) *
                    ((n : ℝ) + 1) ^ (2 * d_w)) by ring]
            rw [← Real.rpow_add (by norm_num)]; congr 3; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hrate_W (Nat.cast_nonneg n))) (by positivity))
            (by positivity)
    have hP4 : E_pre ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
      have hle : σ + (ζ_q : ℝ) / (D_A : ℝ) ≤ δ_all := by linarith only [hH_nn, hrate_H]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))
    have hP1' : E_pre * ((2 ^ (n - a_fixed) : ℕ) : ℝ) ≤
        2 * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w)) :=
      hP1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hnr1)) (by norm_num))
    have hP2' : E_pre * (Sx : ℝ) ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w) :=
      hP2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnr1))
    have hP4' : E_pre * 1 ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w) := by
      rw [mul_one]; exact hP4.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnr1))
    have hsum4 : E_pre * (((2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1 : ℕ) : ℝ)) ≤
        (2 + 1 + (2 * K_M * K_tr) ^ d_w + 1) *
          ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w)) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hdist : E_pre * (((2 ^ (n - a_fixed) : ℕ) : ℝ) + (Sx : ℝ) +
          (((w.length + 1) ^ d_w : ℕ) : ℝ) + 1) =
          E_pre * ((2 ^ (n - a_fixed) : ℕ) : ℝ) + E_pre * (Sx : ℝ) +
          E_pre * (((w.length + 1) ^ d_w : ℕ) : ℝ) + E_pre * 1 := by ring
      have hdist2 : (2 + 1 + (2 * K_M * K_tr) ^ d_w + 1) *
          ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w)) =
          2 * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w)) +
          (2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w) +
          (2 * K_M * K_tr) ^ d_w * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w)) +
          (2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w) := by ring
      rw [hdist, hdist2]
      linarith only [hP1', hP2', hP3, hP4']
    have hP_tot : ((n : ℝ) + 1) ^ (2 * d_w) * ((n : ℝ) + 1) ^ d_p ≤ ((n : ℝ) + 1) ^ e_fin := by
      rw [← pow_add]; exact pow_le_pow_right₀ hnr1 (by omega)
    have hK_le : 2 * K_km * K_tr * (2 + 1 + (2 * K_M * K_tr) ^ d_w + 1) ≤ K_v := by
      have hk_nn : (0 : ℝ) ≤ 5 * (k : ℝ) + 64 := by positivity
      dsimp only [K_v]; linarith only [hk_nn]
    rw [Nat.cast_mul, Nat.cast_mul]
    calc _ ≤ (2 * K_km * K_tr * E_pre) *
          (((2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1 : ℕ) : ℝ)) *
          ((n : ℝ) + 1) ^ d_p := by
          have h1 : (((n + 1) ^ d_p : ℕ) : ℝ) = ((n : ℝ) + 1) ^ d_p := by push_cast; rfl
          rw [h1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkt_bd (by positivity))
            (by positivity)
      _ = (2 * K_km * K_tr) *
          (E_pre * (((2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1 : ℕ) : ℝ))) *
          ((n : ℝ) + 1) ^ d_p := by ring
      _ ≤ (2 * K_km * K_tr) *
          ((2 + 1 + (2 * K_M * K_tr) ^ d_w + 1) *
            ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w))) *
          ((n : ℝ) + 1) ^ d_p := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum4 (by positivity)
      _ = (2 * K_km * K_tr * (2 + 1 + (2 * K_M * K_tr) ^ d_w + 1)) *
          ((2 : ℝ) ^ (δ_all * (n : ℝ)) * (((n : ℝ) + 1) ^ (2 * d_w) * ((n : ℝ) + 1) ^ d_p)) := by
          ring
      _ ≤ K_v * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ e_fin) :=
          mul_le_mul hK_le (mul_le_mul_of_nonneg_left hP_tot (by positivity))
            (by positivity) (by positivity)
  refine ⟨ε, C, hε0, hε1, ?_, ?_⟩
  · intro x e_reps
    have hTc := hTcoin_bd x
    have hcl := hcoin_len_bd x
    have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
    have hcl' : (stage3CoinLen k D_A T N_0 num_z den_z x : ℝ) ≤
        2 * K_M * K_tr * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
      have h1 : (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (x.G.n : ℝ)) ≤
          (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
          (by linarith only [hH_nn, hσ_pos, hrate_H]) (Nat.cast_nonneg _))
      have h2 : ((x.G.n : ℝ) + 1) ^ 2 ≤ ((x.G.n : ℝ) + 1) ^ e_fin :=
        pow_le_pow_right₀ hnr1 (by omega)
      have h3 : (stage3CoinLen k D_A T N_0 num_z den_z x : ℝ) ≤
          2 * K_M * K_tr * (2 : ℝ) ^ (((ζ_q : ℝ) / (D_A : ℝ)) * (x.G.n : ℝ)) *
            ((x.G.n : ℝ) + 1) ^ 2 := by
        rw [Nat.cast_add, Nat.cast_one] at hcl; linarith only [hcl]
      rw [mul_assoc] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity)
        (by positivity)) (by positivity))
    have hKc_ge : 2 * K_M * K_tr ≤ K_c := by
      have hnn : (0 : ℝ) ≤ K_tr ^ d_exp + 4 := by positivity
      dsimp only [K_c]; linarith only [hnn]
    have hsum : (stage3CoinLen k D_A T N_0 num_z den_z x : ℝ) +
        ((((2 ^ e_reps + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ)) +
        ((((2 ^ e_reps + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ)) ≤
        (4 * K_c + 4 * K_v + 16) *
          ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
      have h1 : 2 * K_M * K_tr * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) ≤
          K_c * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) :=
        mul_le_mul_of_nonneg_right hKc_ge (by positivity)
      have hKv_nn : (0 : ℝ) ≤ K_v := by positivity
      have hKc_nn : (0 : ℝ) ≤ K_c := by positivity
      have hE_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin := by
        positivity
      have hcoef : 3 * K_c ≤ 4 * K_c + 4 * K_v + 16 := by linarith only [hKc_nn, hKv_nn]
      have hm := mul_le_mul_of_nonneg_right hcoef hE_nn
      linarith only [hcl', h1, hTc, hm]
    have hC_ge : C_sub * (4 * K_c + 4 * K_v + 16) ≤ (C : ℝ) := by
      have hceil := Nat.le_ceil (C_sub * (4 * K_c + 4 * K_v + 16))
      dsimp only [C]; rw [Nat.cast_add]; linarith only [hceil]
    calc _ ≤ (4 * K_c + 4 * K_v + 16) * (C_sub * (2 - ε) ^ x.G.n) :=
          hsum.trans (mul_le_mul_of_nonneg_left (hsub x.G.n) (by positivity))
      _ = C_sub * (4 * K_c + 4 * K_v + 16) * (2 - ε) ^ x.G.n := by ring
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n :=
          mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith only [hε1]) _)
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n + (C : ℝ) := by exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · intro x w hw n m_S a_fixed e_reps t_reps Sx
    have hTc := hTcoin_bd x
    have hTv := hTver_bd x w hw
    have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
    have hLx : ((encProfileInput k x).length : ℝ) ≤
        K_v * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
      have h1 : ((encProfileInput k x).length + 1 : ℝ) ≤ (5 * k + 32 : ℝ) * ((x.G.n : ℝ) + 1) ^ 2 :=
        by exact_mod_cast length_encProfileInput_poly k x
      have h2 : (5 * (k : ℝ) + 32) ≤ K_v := by
        have hnn : 0 ≤ 2 * K_km * K_tr * (2 + 1 + (2 * K_M * K_tr) ^ d_w + 1) := by positivity
        dsimp only [K_v]; linarith only [hnn]
      have h3 : ((x.G.n : ℝ) + 1) ^ 2 ≤
          (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin :=
        (pow_le_pow_right₀ hnr1 (by omega)).trans
          (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity)))
      have h4 : (5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ 2 ≤
          K_v * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      linarith only [h1, h4]
    have hsum : ((encProfileInput k x).length : ℝ) +
        ((((2 ^ e_reps + 1) ^ d_exp * (n + 1) ^ d_poly : ℕ) : ℝ)) +
        ((((2 ^ e_reps + 1) ^ d_exp * (n + 1) ^ d_poly : ℕ) : ℝ)) +
        (((k ^ m_S * t_reps + 1) * (2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1) *
          (n + 1) ^ d_p : ℕ) : ℝ) +
        (((k ^ m_S * t_reps + 1) * (2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1) *
          (n + 1) ^ d_p : ℕ) : ℝ) ≤
        (4 * K_c + 4 * K_v + 16) *
          ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
      have hKv_nn : (0 : ℝ) ≤ K_v := by positivity
      have hKc_nn : (0 : ℝ) ≤ K_c := by positivity
      have hE_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin := by
        positivity
      have hcoef : 2 * K_c + 3 * K_v ≤ 4 * K_c + 4 * K_v + 16 := by linarith only [hKc_nn, hKv_nn]
      have hm := mul_le_mul_of_nonneg_right hcoef hE_nn
      linarith only [hLx, hTc, hTv, hm]
    have hC_ge : C_sub * (4 * K_c + 4 * K_v + 16) ≤ (C : ℝ) := by
      have hceil := Nat.le_ceil (C_sub * (4 * K_c + 4 * K_v + 16))
      dsimp only [C]; rw [Nat.cast_add]; linarith only [hceil]
    calc _ ≤ (4 * K_c + 4 * K_v + 16) * (C_sub * (2 - ε) ^ x.G.n) :=
          hsum.trans (mul_le_mul_of_nonneg_left (hsub x.G.n) (by positivity))
      _ = C_sub * (4 * K_c + 4 * K_v + 16) * (2 - ε) ^ x.G.n := by ring
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n :=
          mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith only [hε1]) _)
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n + (C : ℝ) := by exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-! ### Main Stage 3 sub-`2 ^ n` theorem (`stage3_raw`) -/

/-- **Stage 3 of `Algorithm alg:coloring` (`main.tex:409-529`)**:
for every `k ≥ 3`, there exist `T ≥ 1`, `η > 0`, `ε ∈ (0, 1)`, a coin-length function `ℓ`
depending only on `x.G.n`, and a verifier `V` running in multi-tape TM time and space
`O((2 - ε) ^ n)` with unconditional soundness and one-sided rejection error `≤ 3 / 4` on every
`k`-colorable profile instance outside Branches 1 and 2 (with `d = degenDegree k (k * T)`). -/
theorem stage3_raw {k : ℕ} (hk : 3 ≤ k) :
    ∃ (T : ℕ) (η ε : ℝ) (ℓ : ProfileInput k → ℕ) (V : ProfileInput k × List Bool → Bool)
      (Tℓ Sℓ : ProfileInput k → ℕ) (Tv Sv : ProfileInput k × List Bool → ℕ) (C : ℕ),
      1 ≤ T ∧ 0 < η ∧ 0 < ε ∧ ε < 1 ∧
      ComputableInO ℓ (encProfileInput k) encUnary Tℓ Sℓ ∧
      ComputableInO V (encPair (encProfileInput k) encBits) encBool Tv Sv ∧
      (∀ x y, x.G.n = y.G.n → ℓ x = ℓ y) ∧
      (∀ x, (ℓ x : ℝ) + (Tℓ x : ℝ) + (Sℓ x : ℝ) ≤ (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ x w, w.length = ℓ x →
        ((encProfileInput k x).length + Tℓ x + Sℓ x + Tv (x, w) + Sv (x, w) : ℝ) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ x w, V (x, w) = true → HasProfileColoring x.G.toSimpleGraph x.p) ∧
      (∀ (x : ProfileInput k) (col : x.G.toSimpleGraph.Coloring (Fin k)),
        ColoringHasProfile col x.p →
        ¬ IsAlphaDeltaBounded x.G.toSimpleGraph ((1 : ℝ) / 100) (degenDegree k (k * T)) →
        ¬ ((15 : ℝ) / 16 * (x.G.n : ℝ) ≤
          ((mostlyLightFinset x.G.toSimpleGraph
            (by simpa [Fintype.card_fin] using x.p) col
            (degenDegree k (k * T)) (k * T) η).card : ℝ)) →
        (acceptCount (fun p => !V p) x (ℓ x) : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (ℓ x)) := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_nat : 2 ≤ k - 1 := by omega
  -- Step 1: Fix exact rational `η_q = 1 / (6 * (k - 1))` and `ζ_q ∈ (log₂(2 - 1/(3k)), 1)`.
  let η_q : ℚ := 1 / (6 * ((k - 1 : ℕ) : ℚ))
  have hηq_pos_q : (0 : ℚ) < η_q := by
    dsimp only [η_q]; positivity
  have hηq_pos : (0 : ℝ) < (η_q : ℝ) := by exact_mod_cast hηq_pos_q
  have hηq_eq : (η_q : ℝ) = 1 / (6 * ((k : ℝ) - 1)) := by
    dsimp only [η_q]; push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; rfl
  have hηq_le12 : (η_q : ℝ) ≤ 1 / 12 := by
    rw [hηq_eq, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hηq_lt_half_r : (η_q : ℝ) < 1 / 2 := by linarith
  have hηq_lt_half : η_q < 1 / 2 := by
    exact_mod_cast (show (η_q : ℝ) < ((1 / 2 : ℚ) : ℝ) by simpa using hηq_lt_half_r)
  set num := (1 / 2 - η_q).num.toNat
  set den := (1 / 2 - η_q).den
  have hq_cast : ((1 / 2 - η_q : ℚ) : ℝ) = (num : ℝ) / (den : ℝ) := by
    have hq_pos : (0 : ℚ) < 1 / 2 - η_q := sub_pos.mpr hηq_lt_half
    have hnum_pos : (0 : ℤ) < (1 / 2 - η_q).num := Rat.num_pos.mpr hq_pos
    rw [Rat.cast_def]; congr 1
    have h1 : ((num : ℤ) : ℝ) = ((1 / 2 - η_q).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast h1.symm
  have hnum_den_le : ∀ n : ℕ, (((num * n) / den : ℕ) : ℝ) ≤ (1 / 2 - (η_q : ℝ)) * (n : ℝ) := by
    intro n
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (1 / 2 - η_q).pos
    have hdiv : (((num * n) / den : ℕ) : ℝ) ≤ ((num * n : ℕ) : ℝ) / (den : ℝ) := by
      rw [le_div_iff₀ hden_pos]; exact_mod_cast Nat.div_mul_le_self (num * n) den
    have h1 : (1 / 2 - (η_q : ℝ)) = (num : ℝ) / (den : ℝ) := by simpa [Rat.cast_sub] using hq_cast
    rw [h1, div_mul_eq_mul_div]; simpa [Nat.cast_mul] using hdiv
  set H_eta := binEntropyBits (1 / 2 - (η_q : ℝ))
  have hH_lt1 : H_eta < 1 := binEntropyBits_lt_one (by linarith)
  have hH_nn : 0 ≤ H_eta := binEntropyBits_nonneg (by linarith) (by linarith)
  -- Pick rational `ζ_q ∈ (Real.logb 2 (2 - 1 / (3 * k)), 1)`.
  have hbase_gt1 : (1 : ℝ) < 2 - 1 / (3 * (k : ℝ)) := by
    have : 1 / (3 * (k : ℝ)) ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hbase_lt2 : 2 - 1 / (3 * (k : ℝ)) < 2 := by
    have : (0 : ℝ) < 1 / (3 * (k : ℝ)) := by positivity
    linarith
  have hlog_lt1 : Real.logb 2 (2 - 1 / (3 * (k : ℝ))) < 1 := by
    calc Real.logb 2 (2 - 1 / (3 * (k : ℝ))) < Real.logb 2 2 :=
          Real.logb_lt_logb (by norm_num) (by linarith) hbase_lt2
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog_pos : 0 < Real.logb 2 (2 - 1 / (3 * (k : ℝ))) :=
    Real.logb_pos (by norm_num) hbase_gt1
  obtain ⟨ζ_q, hζ_gt, hζ_lt1⟩ := exists_rat_btwn hlog_lt1
  have hζ_pos : (0 : ℝ) < (ζ_q : ℝ) := hlog_pos.trans hζ_gt
  have hζ_pos_q : (0 : ℚ) < ζ_q := by exact_mod_cast hζ_pos
  set num_z := ζ_q.num.toNat
  set den_z := ζ_q.den
  have hdenz_pos : 0 < den_z := ζ_q.pos
  have hζ_eq : (ζ_q : ℝ) = (num_z : ℝ) / (den_z : ℝ) := by
    have hnum_pos : (0 : ℤ) < ζ_q.num := Rat.num_pos.mpr hζ_pos_q
    rw [Rat.cast_def]; congr 1
    have h1 : ((num_z : ℤ) : ℝ) = (ζ_q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    exact_mod_cast h1.symm
  set δ_gap : ℝ := 1 / (2 - 1 / (3 * (k : ℝ))) - (2 : ℝ) ^ (-(ζ_q : ℝ))
  have hgap_pos : 0 < δ_gap := by
    have h1 : 2 - 1 / (3 * (k : ℝ)) < (2 : ℝ) ^ (ζ_q : ℝ) := by
      have heq : (2 : ℝ) ^ Real.logb 2 (2 - 1 / (3 * (k : ℝ))) = 2 - 1 / (3 * (k : ℝ)) :=
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      rw [← heq]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hζ_gt
    have h2 : (2 : ℝ) ^ (-(ζ_q : ℝ)) = 1 / (2 : ℝ) ^ (ζ_q : ℝ) := by
      rw [Real.rpow_neg (by norm_num), one_div]
    dsimp only [δ_gap]; rw [h2, sub_pos]
    exact one_div_lt_one_div_of_lt (by linarith) h1
  -- Step 2: Obtain parameter-independent degrees `d_exp` and `d_w`, then pick `D_A`, `T`, `N_0`.
  obtain ⟨d_exp, hcoin_all⟩ := computableInO_stage3CoinLen
  obtain ⟨d_w, hver_all⟩ := computableInO_stage3Verifier k num den
  set M_D : ℝ := max (4 * (ζ_q : ℝ) / (1 - H_eta))
    (4 * ((d_exp + d_w + 2 : ℕ) : ℝ) * (ζ_q : ℝ))
  set D_A : ℕ := max (2 ^ (2 * k + 7) * (6 * k)) (Nat.ceil M_D + 1)
  have hD_ge : 2 ^ (2 * k + 7) * (6 * k) ≤ D_A := le_max_left _ _
  have hD1 : 1 ≤ D_A := (Nat.mul_pos Nat.one_le_two_pow (by omega)).trans_le hD_ge
  have hD_pos : (0 : ℝ) < (D_A : ℝ) := by exact_mod_cast hD1
  have hD_gt_MD : M_D < (D_A : ℝ) := by
    have h1 : (Nat.ceil M_D + 1 : ℕ) ≤ D_A := le_max_right _ _
    have h2 : (Nat.ceil M_D : ℝ) + 1 ≤ (D_A : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil M_D]
  have hζD_H : (ζ_q : ℝ) / (D_A : ℝ) < (1 - H_eta) / 4 := by
    have h1 : 4 * (ζ_q : ℝ) / (1 - H_eta) < (D_A : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hD_gt_MD
    have h2 : 4 * (ζ_q : ℝ) < (D_A : ℝ) * (1 - H_eta) := (div_lt_iff₀ (by linarith)).mp h1
    rw [div_lt_div_iff₀ hD_pos (by norm_num)]; linarith
  have hζD_W : ((d_exp + d_w + 2 : ℕ) : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ)) < 1 / 4 := by
    have h1 : 4 * ((d_exp + d_w + 2 : ℕ) : ℝ) * (ζ_q : ℝ) < (D_A : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hD_gt_MD
    rw [mul_div_assoc', div_lt_div_iff₀ hD_pos (by norm_num)]; linarith
  set gap_T : ℝ := min ((1 - (ζ_q : ℝ)) / (2 * (D_A : ℝ))) (min ((1 - H_eta) / 4) (1 / 4))
  have hgapT_pos : 0 < gap_T := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have hlogk_pos : 0 < Real.logb 2 (k : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  set T : ℕ := max 1 (Nat.ceil (2 * ((k + 4 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) / gap_T) + 1)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  set σ : ℝ := 2 * ((k + 4 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) / (T : ℝ)
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt : σ < gap_T := by
    have h1 : (Nat.ceil (2 * ((k + 4 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) / gap_T) + 1 : ℕ) ≤ T :=
      le_max_right _ _
    have h2 : (Nat.ceil (2 * ((k + 4 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) / gap_T) : ℝ) + 1 ≤
        (T : ℝ) := by exact_mod_cast h1
    have h3 : 2 * ((k + 4 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) / gap_T < (T : ℝ) := by
      linarith [Nat.le_ceil (2 * ((k + 4 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) / gap_T)]
    have h4 : 2 * ((k + 4 : ℕ) : ℝ) * Real.logb 2 (k : ℝ) < (T : ℝ) * gap_T :=
      (div_lt_iff₀ hgapT_pos).mp h3
    dsimp only [σ]; rw [div_lt_iff₀ hT_pos]; linarith
  set N_0 : ℕ := max D_A (Nat.ceil (1 / δ_gap) + 1)
  have hN0_D : D_A ≤ N_0 := le_max_left _ _
  have hgap_all : ∀ n ≥ N_0, (n : ℝ) / (2 : ℝ) ^ (2 * n + 10) ≤ δ_gap := fun n hn => by
    have hn1 : 1 ≤ n := hD1.trans (hN0_D.trans hn)
    have h1 : (Nat.ceil (1 / δ_gap) + 1 : ℕ) ≤ n := (le_max_right _ _).trans hn
    have h2 : (Nat.ceil (1 / δ_gap) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    have h3 : 1 / δ_gap < (n : ℝ) := by linarith [Nat.le_ceil (1 / δ_gap)]
    have h4 : 1 / (n : ℝ) < δ_gap := by
      rw [div_lt_iff₀ (by exact_mod_cast hn1)]
      have := (div_lt_iff₀ hgap_pos).mp h3
      linarith
    exact (div_two_pow_le_inv hn1).trans h4.le
  -- Step 3: All four exponential rates lie strictly below `δ_all < 1`.
  set δ_all : ℝ := max (1 - (1 - (ζ_q : ℝ)) / (2 * (D_A : ℝ))) (max ((1 + H_eta) / 2) (1 / 2))
  have hδ_lt1 : δ_all < 1 := by
    have hpos : 0 < (1 - (ζ_q : ℝ)) / (2 * (D_A : ℝ)) := by
      have : 0 < 1 - (ζ_q : ℝ) := by linarith
      positivity
    exact max_lt (by linarith) (max_lt (by linarith) (by norm_num))
  have hδ_pos : 0 < δ_all :=
    lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hrate_Q : σ + (ζ_q : ℝ) / (D_A : ℝ) + (1 - 1 / (D_A : ℝ)) ≤ δ_all := by
    have hσ1 : σ < (1 - (ζ_q : ℝ)) / (2 * (D_A : ℝ)) := hσ_lt.trans_le (min_le_left _ _)
    have heq : (ζ_q : ℝ) / (D_A : ℝ) + (1 - 1 / (D_A : ℝ)) + (1 - (ζ_q : ℝ)) / (2 * (D_A : ℝ)) =
        1 - (1 - (ζ_q : ℝ)) / (2 * (D_A : ℝ)) := by field_simp [hD_pos.ne']; ring
    exact (by linarith : _ ≤ 1 - (1 - (ζ_q : ℝ)) / (2 * (D_A : ℝ))).trans (le_max_left _ _)
  have hrate_H : σ + (ζ_q : ℝ) / (D_A : ℝ) + H_eta ≤ δ_all := by
    have hσ2 : σ < (1 - H_eta) / 4 := hσ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (by linarith : _ ≤ (1 + H_eta) / 2).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hrate_W : σ + (ζ_q : ℝ) / (D_A : ℝ) + (d_w : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ)) ≤ δ_all := by
    have hσ3 : σ < 1 / 4 := hσ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hdw_le : (1 + (d_w : ℝ)) * ((ζ_q : ℝ) / (D_A : ℝ)) ≤
        ((d_exp + d_w + 2 : ℕ) : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ)) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
    exact (by linarith : _ ≤ (1 / 2 : ℝ)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hrate_C : (d_exp : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ)) ≤ δ_all := by
    have hde_le : (d_exp : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ)) ≤
        ((d_exp + d_w + 2 : ℕ) : ℝ) * ((ζ_q : ℝ) / (D_A : ℝ)) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
    exact (by linarith : _ ≤ (1 / 2 : ℝ)).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Step 4: Instantiate coin-length and verifier certificates at `(D_A, T, N_0, num_z, den_z)`.
  obtain ⟨d_poly, hcoin_o⟩ := hcoin_all k D_A T N_0 num_z den_z
  obtain ⟨d_p, hver_o⟩ := hver_all D_A T N_0 num_z den_z
  obtain ⟨ε, C, hε0, hε1, hbd_c, hbd_v⟩ := stage3_asymptotics
    (k := k) (num := num) (den := den) (D_A := D_A) (T := T) (N_0 := N_0)
    (num_z := num_z) (den_z := den_z) (d_exp := d_exp) (d_w := d_w)
    (d_poly := d_poly) (d_p := d_p) (η_q := η_q) (ζ_q := ζ_q)
    (H_eta := H_eta) (σ := σ) (δ_all := δ_all)
    hk hD1 hT1 hdenz_pos hηq_pos hηq_lt_half_r hnum_den_le rfl hH_nn
    hζ_pos hζ_eq hσ_pos rfl hδ_pos hδ_lt1 hrate_Q hrate_H hrate_W hrate_C
  -- Step 5: Assemble `stage3_raw`.
  refine ⟨T, (η_q : ℝ), ε, stage3CoinLen k D_A T N_0 num_z den_z,
    stage3Verifier k num den D_A T N_0 num_z den_z, _, _, _, _, C,
    hT1, hηq_pos, hε0, hε1, hcoin_o, hver_o, fun _ _ h => stage3CoinLen_eq_of_eq_n h,
    hbd_c, hbd_v, ?_, ?_⟩
  · intro x w hacc
    exact stage3Verifier_sound hacc
  · intro x col hcol_p hnot_low hnot_ml
    exact stage3Verifier_complete_prob hk hT1 hηq_lt_half hηq_eq.le hD_ge hN0_D hdenz_pos hζ_eq
      hgap_all hnot_low hcol_p hnot_ml

end Papers.arxiv_2607_27159

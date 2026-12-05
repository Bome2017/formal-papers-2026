module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, "Further Remarks on Separating
   Words", arXiv:2608.30928, https://arxiv.org/abs/2608.30928. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30928.Defs
public import Papers.arxiv_2608_30928.Reversals

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic vs. Nondeterministic Separation and Reversal Consequences

Formalization of Section 4.2 (`main.tex:440-513`) and the unbounded forward/reversed ratio
consequence for Open Problem 1 (`main.tex:83-89`) of John W. Nicol, "Further Remarks on Separating
Words" (`arXiv:2608.30928`).

## Main results

* `sep_reversal_ratio_unbounded`: forward and reversed deterministic separation can differ by an
  unbounded factor (Ebrahimnejad's follow-up to Open Problem 1, `main.tex:85-89`).
* `nsep_reversal_gap_theta`: the reversal-gap pairs satisfy `nsep(x, y) = Θ(log N)`
  (`main.tex:481-487`).
* `H_lower_bound`: `H(L) = Ω(log L / (log log L)^2)` for every sufficiently large `L`
  (Open Problem 3, `main.tex:489-501`).
* `sep_exp_nsep`: `sep(w, x) = 2^{Θ(nsep(w, x))}` on an unbounded family of pairs
  (`main.tex:503-512`).
-/

public section

namespace Papers.arxiv_2608_30928

private theorem sq_lt_two_pow {m : ℕ} (hm : 5 ≤ m) : m ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [← pow_succ']

/-- Addressing Ebrahimnejad's follow-up to Open Problem 1 (`main.tex:85-89`): the ratio
`sep(x, y) / sep(x^R, y^R)` is unbounded. -/
theorem sep_reversal_ratio_unbounded (K : ℝ) :
    ∃ x y : List Bool,
      x.length = y.length ∧ x ≠ y ∧
      K < (sep x y : ℝ) / (sep x.reverse y.reverse : ℝ) := by
  obtain ⟨c₀, hc₀_pos, C, hC_pos, hgap⟩ := thm_reversal_gap
  let m : ℕ := max 5 (Nat.ceil (C * max K 0) + 1)
  have hm5 : 5 ≤ m := le_max_left _ _
  have hm_gt : C * max K 0 < (m : ℝ) := by
    have h1 : Nat.ceil (C * max K 0) + 1 ≤ m := le_max_right _ _
    have h2 : C * max K 0 ≤ (Nat.ceil (C * max K 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (C * max K 0) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  let N : ℕ := 2 ^ m
  have hN2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  let L : ℕ := Nat.ceil ((N : ℝ) ^ (c₀ * (N : ℝ)))
  have hL : (N : ℝ) ^ (c₀ * (N : ℝ)) ≤ (L : ℝ) := Nat.le_ceil _
  obtain ⟨x, y, hxL, hyL, hxy_ne, hfwd, hrev⟩ := hgap N L hN2 hL
  refine ⟨x, y, hxL.trans hyL.symm, hxy_ne, ?_⟩
  have hrev_ne : x.reverse ≠ y.reverse := fun h ↦ hxy_ne (List.reverse_injective h)
  have hrev_pos : (0 : ℝ) < (sep x.reverse y.reverse : ℝ) := by
    have := two_le_sep hrev_ne
    exact_mod_cast (show 0 < sep x.reverse y.reverse by omega)
  rw [lt_div_iff₀ hrev_pos]
  have hlogN : Real.logb 2 (N : ℝ) = (m : ℝ) := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlogN] at hrev
  have hsq : ((m : ℝ) ^ 2) < (N : ℝ) := by
    have h := sq_lt_two_pow hm5
    exact_mod_cast h
  have hfwd_r : (N : ℝ) < (sep x y : ℝ) := by exact_mod_cast hfwd
  have hK_le : K ≤ max K 0 := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  calc K * (sep x.reverse y.reverse : ℝ)
      ≤ max K 0 * (sep x.reverse y.reverse : ℝ) :=
        mul_le_mul_of_nonneg_right hK_le hrev_pos.le
    _ ≤ max K 0 * (C * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hrev (le_max_right K 0)
    _ = (C * max K 0) * (m : ℝ) := by ring
    _ < (m : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right hm_gt hm_pos
    _ = (m : ℝ) ^ 2 := by ring
    _ < (N : ℝ) := hsq
    _ < (sep x y : ℝ) := hfwd_r

/-- For the pairs from `thm_reversal_gap`, `nsep(x, y) = Θ(log N)` (`main.tex:481-487`). -/
theorem nsep_reversal_gap_theta :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (N L : ℕ), 2 ≤ N → (N : ℝ) ^ (c₀ * (N : ℝ)) ≤ (L : ℝ) →
        ∃ x y : List Bool,
          x.length = L ∧ y.length = L ∧ x ≠ y ∧
          N < sep x y ∧
          Real.logb 2 N < (nsep x y : ℝ) ∧
          (nsep x y : ℝ) ≤ C * Real.logb 2 N := by
  obtain ⟨c₀, hc₀_pos, C, hC_pos, hgap⟩ := thm_reversal_gap
  refine ⟨c₀, hc₀_pos, C, hC_pos, fun N L hN hL ↦ ?_⟩
  obtain ⟨x, y, hxL, hyL, hxy_ne, hfwd, hrev⟩ := hgap N L hN hL
  have hlow : Real.logb 2 N < (nsep x y : ℝ) := by
    have hlt_pow : N < 2 ^ nsep x y := lt_of_lt_of_le hfwd (sep_le_two_pow_nsep hxy_ne)
    have hlt_r : (N : ℝ) < (2 : ℝ) ^ nsep x y := by exact_mod_cast hlt_pow
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast (show 0 < N by omega)) hlt_r
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hup : (nsep x y : ℝ) ≤ C * Real.logb 2 N := by
    have h1 : nsep x y ≤ sep x.reverse y.reverse := by
      rw [← nsep_reverse]
      exact nsep_le_sep x.reverse y.reverse
    exact le_trans (by exact_mod_cast h1) hrev
  exact ⟨x, y, hxL, hyL, hxy_ne, hfwd, hlow, hup⟩

/-- Elementary bound `Real.logb 2 u ≤ 4 * Real.sqrt u` for `u > 0`. -/
private theorem logb_two_le_four_sqrt {u : ℝ} (hu : 0 < u) :
    Real.logb 2 u ≤ 4 * Real.sqrt u := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hlog_sqrt : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
    le_trans (Real.log_le_sub_one_of_pos hsqrt_pos) (by linarith)
  have hlog_u : Real.log u ≤ 2 * Real.sqrt u := by
    rw [Real.log_sqrt hu.le] at hlog_sqrt
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  nlinarith

/-- **Open Problem 3 improvement** (`main.tex:489-501`): for every sufficiently large `L`,
`H(L) = Ω(log L / (log log L)^2)`. -/
theorem H_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      c * (Real.logb 2 L / (Real.logb 2 (Real.logb 2 L)) ^ 2) ≤ H L := by
  obtain ⟨c₀, hc₀_pos, C, hC_pos, hgap⟩ := nsep_reversal_gap_theta
  let c₁ : ℝ := max c₀ 1
  have hc₁_ge1 : (1 : ℝ) ≤ c₁ := le_max_right _ _
  have hc₀_le : c₀ ≤ c₁ := le_max_left _ _
  have hc₁_pos : 0 < c₁ := by linarith
  let K₀ : ℕ := max 4 (Nat.ceil ((32 * c₁) ^ 2) + 1)
  let L₀ : ℕ := 2 ^ K₀
  refine ⟨1 / (4 * c₁ * C), by positivity, L₀, fun L hL ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have h1 : 1 ≤ L₀ := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (show 0 < L by omega)
  set u : ℝ := Real.logb 2 (L : ℝ)
  have hu_ge_K₀ : (K₀ : ℝ) ≤ u := by
    have hL_r : ((2 : ℝ) ^ K₀) ≤ (L : ℝ) := by exact_mod_cast hL
    calc (K₀ : ℝ) = Real.logb 2 ((2 : ℝ) ^ K₀) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (L : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hL_r
  have hu_ge4 : (4 : ℝ) ≤ u := by
    have h4 : (4 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (le_max_left 4 _)
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_ge_sq : (32 * c₁) ^ 2 ≤ u := by
    have h1 : Nat.ceil ((32 * c₁) ^ 2) + 1 ≤ K₀ := le_max_right _ _
    have h2 : (32 * c₁) ^ 2 ≤ (Nat.ceil ((32 * c₁) ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((32 * c₁) ^ 2) : ℝ) + 1 ≤ (K₀ : ℝ) := by exact_mod_cast h1
    linarith
  set lu : ℝ := Real.logb 2 u
  have hlu_ge2 : (2 : ℝ) ≤ lu := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [← h4]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hu_ge4
  have hlu_pos : 0 < lu := by linarith
  have hlu_le : lu ≤ 4 * Real.sqrt u := logb_two_le_four_sqrt hu_pos
  have hsqrt_ge : 32 * c₁ ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 32 * c₁)]
    exact Real.sqrt_le_sqrt hu_ge_sq
  have htarget_ge4 : (4 : ℝ) ≤ u / (2 * c₁ * lu) := by
    rw [le_div_iff₀ (by positivity)]
    have hsqrt_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    calc 4 * (2 * c₁ * lu) = 8 * c₁ * lu := by ring
      _ ≤ 8 * c₁ * (4 * Real.sqrt u) := by nlinarith
      _ = (32 * c₁) * Real.sqrt u := by ring
      _ ≤ Real.sqrt u * Real.sqrt u := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg u)
      _ = u := hsqrt_sq
  set N : ℕ := Nat.floor (u / (2 * c₁ * lu))
  have hN_ge4 : 4 ≤ N := Nat.le_floor htarget_ge4
  have hN_ge2 : 2 ≤ N := by omega
  have hN_le_target : (N : ℝ) ≤ u / (2 * c₁ * lu) := Nat.floor_le (by positivity)
  have hN_ge_half : u / (4 * c₁ * lu) ≤ (N : ℝ) := by
    have hlt : u / (2 * c₁ * lu) - 1 < (N : ℝ) := by
      have := Nat.lt_floor_add_one (u / (2 * c₁ * lu))
      linarith
    have hhalf : u / (4 * c₁ * lu) = (1 / 2) * (u / (2 * c₁ * lu)) := by ring
    rw [hhalf]
    linarith
  have hN_le_u : (N : ℝ) ≤ u := by
    have hden_ge1 : (1 : ℝ) ≤ 2 * c₁ * lu := by nlinarith
    have hdiv_le : u / (2 * c₁ * lu) ≤ u := div_le_self hu_pos.le hden_ge1
    linarith
  have hlogN_le : Real.logb 2 (N : ℝ) ≤ lu :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < N by omega)) hN_le_u
  have hN_pow_le_L : (N : ℝ) ^ (c₀ * (N : ℝ)) ≤ (L : ℝ) := by
    have hlog_pow : Real.logb 2 ((N : ℝ) ^ (c₀ * (N : ℝ))) ≤ Real.logb 2 (L : ℝ) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos (by exact_mod_cast (show 0 < N by omega))]
      have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
      calc c₀ * (N : ℝ) * Real.logb 2 (N : ℝ)
          ≤ c₁ * (N : ℝ) * Real.logb 2 (N : ℝ) := by
            have : 0 ≤ (N : ℝ) * Real.logb 2 (N : ℝ) := by positivity
            nlinarith
        _ ≤ c₁ * (u / (2 * c₁ * lu)) * lu := by
            have h1 : (N : ℝ) * Real.logb 2 (N : ℝ) ≤ (u / (2 * c₁ * lu)) * lu :=
              mul_le_mul hN_le_target hlogN_le hlogN_nn (by positivity)
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left h1 hc₁_pos.le
        _ = u / 2 := by field_simp
        _ ≤ u := by linarith
    have h2pow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_pow
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num) hL_pos] at h2pow
  obtain ⟨x, y, hxL, hyL, hxy_ne, hfwd, _, hnsep_le⟩ := hgap N L hN_ge2 hN_pow_le_L
  have hnsep_pos : (0 : ℝ) < (nsep x y : ℝ) := by
    exact_mod_cast one_le_nsep hxy_ne
  have hnsep_le_Clu : (nsep x y : ℝ) ≤ C * lu :=
    le_trans hnsep_le (mul_le_mul_of_nonneg_left hlogN_le hC_pos.le)
  have hratio_ge :
      (1 / (4 * c₁ * C)) * (u / lu ^ 2) ≤ (sep x y : ℝ) / (nsep x y : ℝ) := by
    have hsep_ge : (N : ℝ) ≤ (sep x y : ℝ) := by exact_mod_cast hfwd.le
    calc (1 / (4 * c₁ * C)) * (u / lu ^ 2)
        = (u / (4 * c₁ * lu)) / (C * lu) := by field_simp
      _ ≤ (N : ℝ) / (C * lu) := div_le_div_of_nonneg_right hN_ge_half (by positivity)
      _ ≤ (sep x y : ℝ) / (C * lu) := div_le_div_of_nonneg_right hsep_ge (by positivity)
      _ ≤ (sep x y : ℝ) / (nsep x y : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hnsep_pos hnsep_le_Clu
  exact le_trans hratio_ge (ratio_le_H hxL hyL hxy_ne)

/-- Exponential separation in terms of NFA size (`main.tex:503-512`):
`sep(w, x) = 2^{Θ(nsep(w, x))}` for arbitrarily large `nsep(w, x)`. -/
theorem sep_exp_nsep :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ M : ℕ, ∃ w x : List Bool,
      w.length = x.length ∧ w ≠ x ∧
      M ≤ nsep w x ∧
      (2 : ℝ) ^ (c₁ * (nsep w x : ℝ)) ≤ (sep w x : ℝ) ∧
      (sep w x : ℝ) ≤ (2 : ℝ) ^ (nsep w x : ℝ) := by
  obtain ⟨c₀, hc₀_pos, C, hC_pos, hgap⟩ := nsep_reversal_gap_theta
  refine ⟨1 / C, by positivity, fun M ↦ ?_⟩
  let m : ℕ := max 1 M
  let N : ℕ := 2 ^ m
  have hN2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (le_max_left 1 M)
  let L : ℕ := Nat.ceil ((N : ℝ) ^ (c₀ * (N : ℝ)))
  obtain ⟨w, x, hwL, hxL, hwx_ne, hfwd, hlow, hup⟩ := hgap N L hN2 (Nat.le_ceil _)
  have hlogN : Real.logb 2 (N : ℝ) = (m : ℝ) := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hM_le : M ≤ nsep w x := by
    rw [hlogN] at hlow
    have hm_lt : m < nsep w x := by exact_mod_cast hlow
    have hMm : M ≤ m := le_max_right 1 M
    omega
  have hlow_exp : (2 : ℝ) ^ ((1 / C) * (nsep w x : ℝ)) ≤ (sep w x : ℝ) := by
    have hexp : (1 / C) * (nsep w x : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      rw [one_div, inv_mul_le_iff₀ hC_pos]
      exact hup
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (show 0 < N by omega))]
      at hpow
    have hfwd_r : (N : ℝ) ≤ (sep w x : ℝ) := by exact_mod_cast hfwd.le
    exact le_trans hpow hfwd_r
  have hup_exp : (sep w x : ℝ) ≤ (2 : ℝ) ^ (nsep w x : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast sep_le_two_pow_nsep hwx_ne
  exact ⟨w, x, hwL.trans hxL.symm, hwx_ne, hM_le, hlow_exp, hup_exp⟩

end Papers.arxiv_2608_30928

end

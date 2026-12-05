module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Discrete Weighted Hardy Inequality

This module formalizes `Lemma 2.5` (`discrete weighted Hardy`, `main.tex:631-641`) of
`arxiv-2610.24752` under standard Lean axioms, in finite-cutoff real and `ℝ≥0∞` forms as well as
infinite-series `ℝ≥0∞` form.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_24752

section DiscreteHardy

private lemma concave_rpow_sub_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x y : ℝ}
    (hx : 0 < x) (hy0 : 0 ≤ y) :
    α * x ^ (α - 1) * (x - y) ≤ x ^ α - y ^ α := by
  have hyx_ge : y / x ≥ 0 := div_nonneg hy0 hx.le
  have hgm := Real.geom_mean_le_arith_mean2_weighted hα0.le (sub_nonneg.mpr hα1.le)
    hyx_ge zero_le_one (by ring : α + (1 - α) = 1)
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_pos_of_pos hx α).le
  rw [Real.div_rpow hy0 hx.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx α).ne'] at hmul
  have hrhs : (α * (y / x) + (1 - α)) * x ^ α = x ^ α - α * x ^ (α - 1) * (x - y) := by
    have hsplit : x ^ α = x ^ (α - 1) * x := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    calc (α * (y / x) + (1 - α)) * x ^ α
      _ = x ^ α - α * ((1 - y / x) * x ^ α) := by ring
      _ = x ^ α - α * ((1 - y / x) * (x ^ (α - 1) * x)) := by rw [hsplit]
      _ = x ^ α - α * x ^ (α - 1) * (x - y) := by field_simp [hx.ne']
  linarith

private lemma sum_Icc_one_sub (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (f k - f (k - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    change (∑ k ∈ Finset.Icc 1 n, (f k - f (k - 1))) + (f (n + 1) - f n) = f (n + 1) - f 0
    rw [ih]; ring

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) (k N : ℕ) :
    ∑ n ∈ Finset.Icc k N, (f n - f (n + 1)) = if k ≤ N then f k - f (N + 1) else 0 := by
  induction N with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp [Nat.not_le_of_lt hk]
  | succ N ih =>
    by_cases hkN : k ≤ N + 1
    · rw [Finset.sum_Icc_succ_top hkN, ih]
      simp only [hkN, ↓reduceIte]
      split_ifs with h
      · ring
      · have hkeq : k = N + 1 := by omega
        subst hkeq; ring
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      simp [hkN]

private lemma sum_Icc_Icc_comm (N : ℕ) (G : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, G n k =
      ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc k N, G n k := by
  have hL : ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, G n k =
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if k ≤ n then G n k else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := (Finset.mem_Icc.mp hn).2
    omega
  have hR : ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc k N, G n k =
      ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if k ≤ n then G n k else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := (Finset.mem_Icc.mp hk).1
    omega
  rw [hL, hR, Finset.sum_comm]

private lemma ennreal_rpow_ne_top_of_ne_zero {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxtop : x ≠ ⊤)
    (y : ℝ) : x ^ y ≠ ⊤ := by
  by_cases hy : 0 ≤ y
  · exact ENNReal.rpow_ne_top_of_nonneg hy hxtop
  · have hpos : 0 < x ^ (-y) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hx0) hxtop
    rw [← neg_neg y, ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr hpos.ne'

/-- Finite-cutoff discrete weighted Hardy inequality (`Lemma 2.5`, `main.tex:631-641`):
for `1 < p`, `N : ℕ`, `u v : ℕ → ℝ` with `u ≥ 0` and `v > 0` on `1..N`, if
`(∑_{n=k}^N u_n)^{1/p} * (∑_{n=1}^k v_n^{1-p'})^{1/p'} ≤ A` for all `1 ≤ k ≤ N`, then
`∑_{n=1}^N u_n (∑_{k=1}^n a_k)^p ≤ (p^(p-1) * p' * A^p) * ∑_{n=1}^N v_n a_n^p`. -/
theorem discrete_weighted_hardy_fin {p A : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (N : ℕ)
    (u v a : ℕ → ℝ) (hu : ∀ n ∈ Finset.Icc 1 N, 0 ≤ u n)
    (hv : ∀ n ∈ Finset.Icc 1 N, 0 < v n) (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n)
    (hcond : ∀ k ∈ Finset.Icc 1 N,
      (∑ n ∈ Finset.Icc k N, u n) ^ (1 / p) *
        (∑ n ∈ Finset.Icc 1 k, v n ^ (1 - p / (p - 1))) ^ (1 / (p / (p - 1))) ≤ A) :
    ∑ n ∈ Finset.Icc 1 N, u n * (∑ k ∈ Finset.Icc 1 n, a k) ^ p ≤
      (p ^ (p - 1) * (p / (p - 1)) * A ^ p) * ∑ n ∈ Finset.Icc 1 N, v n * a n ^ p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let p' : ℝ := p / (p - 1)
  have hconj : Real.HolderConjugate p p' := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    dsimp [p']; field_simp [hp0.ne', hp1.ne']; ring
  have hp' : 1 < p' := hconj.symm.lt
  have hp'0 : 0 < p' := zero_lt_one.trans hp'
  have hinv_sum : 1 / p + 1 / p' = 1 := by
    simpa only [one_div] using hconj.inv_add_inv_eq_one
  have hp_div_p' : p / p' = p - 1 := by dsimp [p']; field_simp [hp0.ne', hp1.ne']
  have hpp' : (p - 1) / p = 1 / p' := by
    have : 1 - 1 / p = 1 / p' := by linarith
    calc (p - 1) / p = 1 - 1 / p := by field_simp [hp0.ne']
      _ = 1 / p' := this
  let w : ℕ → ℝ := fun k ↦ v k ^ (1 - p')
  let W : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, w j
  let U : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Icc k N, u n
  have hw_pos : ∀ k ∈ Finset.Icc 1 N, 0 < w k := fun k hk ↦
    Real.rpow_pos_of_pos (hv k hk) _
  have hW_pos : ∀ k ∈ Finset.Icc 1 N, 0 < W k := fun k hk ↦
    Finset.sum_pos (fun j hj ↦ hw_pos j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk).2⟩))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hk).1⟩⟩
  have hW_nonneg : ∀ k ≤ N, 0 ≤ W k := fun k hk ↦
    Finset.sum_nonneg fun j hj ↦ (hw_pos j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans hk⟩)).le
  have hW_diff : ∀ k ≥ 1, W k - W (k - 1) = w k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    dsimp [W]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    change (∑ j ∈ Finset.Icc 1 m, w j) + w (m + 1) - ∑ j ∈ Finset.Icc 1 m, w j = w (m + 1)
    ring
  have hU_diff : ∀ k ≤ N, U k - U (k + 1) = u k := fun k hk ↦ by
    dsimp [U]
    have hset : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : k ∉ Finset.Icc (k + 1) N := by simp [Finset.mem_Icc]
    rw [hset, Finset.sum_insert hnot]; ring
  have hU_nonneg : ∀ k ≥ 1, 0 ≤ U k := fun k hk ↦
    Finset.sum_nonneg fun n hn ↦ hu n (Finset.mem_Icc.mpr
      ⟨hk.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩)
  let θ : ℝ := 1 / p
  have hθ0 : 0 < θ := one_div_pos.mpr hp0
  have hθ1 : θ < 1 := div_lt_one hp0 |>.mpr hp
  have h1θ : 1 - θ = 1 / p' := by dsimp [θ]; linarith
  have hinner : ∀ n ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc 1 n, a k) ^ p ≤
      p ^ (p - 1) * W n ^ (1 / p') *
        ∑ k ∈ Finset.Icc 1 n, a k ^ p * v k * W k ^ ((1 - θ) * (p - 1)) := fun n hn ↦ by
    let f : ℕ → ℝ := fun k ↦ a k * v k ^ (1 / p) * W k ^ ((1 - θ) / p')
    let g : ℕ → ℝ := fun k ↦ w k ^ (1 / p') * W k ^ ((θ - 1) / p')
    have hfg : ∀ k ∈ Finset.Icc 1 n, a k = f k * g k := fun k hk ↦ by
      have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩
      have hvk := hv k hkN
      have hWk := hW_pos k hkN
      have hvw : v k ^ (1 / p) * w k ^ (1 / p') = 1 := by
        dsimp [w]
        rw [← Real.rpow_mul hvk.le, ← Real.rpow_add hvk]
        have hexp : 1 / p + (1 - p') * (1 / p') = 0 := by
          have h1 : (1 - p') * (1 / p') = 1 / p' - 1 := by field_simp [hp'0.ne']
          rw [h1, ← add_sub_assoc, hinv_sum, sub_self]
        rw [hexp, Real.rpow_zero]
      have hWW : W k ^ ((1 - θ) / p') * W k ^ ((θ - 1) / p') = 1 := by
        rw [← Real.rpow_add hWk, show (1 - θ) / p' + (θ - 1) / p' = 0 by ring, Real.rpow_zero]
      calc a k = a k * (v k ^ (1 / p) * w k ^ (1 / p')) *
            (W k ^ ((1 - θ) / p') * W k ^ ((θ - 1) / p')) := by rw [hvw, hWW, mul_one, mul_one]
        _ = f k * g k := by dsimp [f, g]; ring
    have hf0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ f k := fun k hk ↦ by
      have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩
      exact mul_nonneg (mul_nonneg (ha k hkN) (Real.rpow_nonneg (hv k hkN).le _))
        (Real.rpow_nonneg (hW_pos k hkN).le _)
    have hg0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ g k := fun k hk ↦ by
      have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩
      exact mul_nonneg (Real.rpow_nonneg (hw_pos k hkN).le _)
        (Real.rpow_nonneg (hW_pos k hkN).le _)
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.Icc 1 n) (f := f) (g := g)
      hconj hf0 hg0
    rw [Finset.sum_congr rfl hfg]
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hf0 k hk) (hg0 k hk)) hholder hp0.le
    have hfpow : ∑ k ∈ Finset.Icc 1 n, f k ^ p =
        ∑ k ∈ Finset.Icc 1 n, a k ^ p * v k * W k ^ ((1 - θ) * (p - 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩
      have ha0 := ha k hkN
      have hv0 := (hv k hkN).le
      have hW0 := (hW_pos k hkN).le
      dsimp [f]
      rw [Real.mul_rpow (mul_nonneg ha0 (Real.rpow_nonneg hv0 _)) (Real.rpow_nonneg hW0 _),
        Real.mul_rpow ha0 (Real.rpow_nonneg hv0 _),
        ← Real.rpow_mul hv0, one_div_mul_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul hW0]
      congr 2; rw [div_mul_eq_mul_div, mul_div_assoc, hp_div_p']
    have hgpow : ∑ k ∈ Finset.Icc 1 n, g k ^ p' ≤ p * W n ^ θ := by
      have hterm : ∀ k ∈ Finset.Icc 1 n, g k ^ p' ≤ p * (W k ^ θ - W (k - 1) ^ θ) := fun k hk ↦ by
        have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩
        have hw0 := (hw_pos k hkN).le
        have hWk := hW_pos k hkN
        have hWkm1 : 0 ≤ W (k - 1) :=
          hW_nonneg (k - 1) (by have := (Finset.mem_Icc.mp hkN).2; omega)
        have hconc := concave_rpow_sub_ge hθ0 hθ1 hWk hWkm1
        rw [hW_diff k (Finset.mem_Icc.mp hk).1] at hconc
        have hconc' : w k * W k ^ (θ - 1) ≤ p * (W k ^ θ - W (k - 1) ^ θ) := by
          have hpθ : p * θ = 1 := mul_one_div_cancel hp0.ne'
          calc w k * W k ^ (θ - 1) = (p * θ) * W k ^ (θ - 1) * w k := by rw [hpθ]; ring
            _ = p * (θ * W k ^ (θ - 1) * w k) := by ring
            _ ≤ p * (W k ^ θ - W (k - 1) ^ θ) := mul_le_mul_of_nonneg_left hconc hp0.le
        have hgp' : g k ^ p' = w k * W k ^ (θ - 1) := by
          dsimp [g]
          rw [Real.mul_rpow (Real.rpow_nonneg hw0 _) (Real.rpow_nonneg hWk.le _),
            ← Real.rpow_mul hw0, one_div_mul_cancel hp'0.ne', Real.rpow_one,
            ← Real.rpow_mul hWk.le, div_mul_cancel₀ _ hp'0.ne']
        exact hgp'.le.trans hconc'
      calc ∑ k ∈ Finset.Icc 1 n, g k ^ p'
        _ ≤ ∑ k ∈ Finset.Icc 1 n, p * (W k ^ θ - W (k - 1) ^ θ) := Finset.sum_le_sum hterm
        _ = p * ∑ k ∈ Finset.Icc 1 n, (W k ^ θ - W (k - 1) ^ θ) := (Finset.mul_sum _ _ _).symm
        _ = p * (W n ^ θ - W 0 ^ θ) := by rw [sum_Icc_one_sub (fun m ↦ W m ^ θ) n]
        _ = p * W n ^ θ := by
          have hW0 : W 0 = 0 := by simp [W]
          rw [hW0, Real.zero_rpow hθ0.ne', sub_zero]
    have hg_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 n, g k ^ p' :=
      Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (hg0 k hk) _
    have hgp_pow : ((∑ k ∈ Finset.Icc 1 n, g k ^ p') ^ (1 / p')) ^ p ≤
        p ^ (p - 1) * W n ^ (1 / p') := by
      rw [← Real.rpow_mul hg_nonneg, one_div_mul_eq_div, hp_div_p']
      calc (∑ k ∈ Finset.Icc 1 n, g k ^ p') ^ (p - 1)
        _ ≤ (p * W n ^ θ) ^ (p - 1) := Real.rpow_le_rpow hg_nonneg hgpow hp1.le
        _ = p ^ (p - 1) * (W n ^ θ) ^ (p - 1) :=
          Real.mul_rpow hp0.le (Real.rpow_nonneg (hW_pos n hn).le _)
        _ = p ^ (p - 1) * W n ^ (1 / p') := by
          rw [← Real.rpow_mul (hW_pos n hn).le]
          congr 2; dsimp [θ]; rw [one_div_mul_eq_div, hpp']
    have hf_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 n, f k ^ p :=
      Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (hf0 k hk) _
    have hrhs : ((∑ k ∈ Finset.Icc 1 n, f k ^ p) ^ (1 / p) *
        (∑ k ∈ Finset.Icc 1 n, g k ^ p') ^ (1 / p')) ^ p ≤
        p ^ (p - 1) * W n ^ (1 / p') *
          ∑ k ∈ Finset.Icc 1 n, a k ^ p * v k * W k ^ ((1 - θ) * (p - 1)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hf_nonneg _) (Real.rpow_nonneg hg_nonneg _),
        ← Real.rpow_mul hf_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one, hfpow, mul_comm]
      exact mul_le_mul_of_nonneg_right hgp_pow (hfpow ▸ hf_nonneg)
    exact hpow.trans hrhs
  let β : ℝ := 1 / p'
  have hβ0 : 0 < β := one_div_pos.mpr hp'0
  have hβ1 : β < 1 := div_lt_one hp'0 |>.mpr hp'
  have hβsub : β - 1 = -(1 / p) := by dsimp [β]; linarith
  have houter_term : ∀ n ∈ Finset.Icc 1 N,
      u n * W n ^ β ≤ A * p' * (U n ^ β - U (n + 1) ^ β) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hun0 : 0 ≤ u n := hu n hn
    rcases eq_or_lt_of_le (hU_nonneg n hn1) with hU0 | hUpos
    · have hun_le : u n ≤ U n :=
        Finset.single_le_sum (fun m hm ↦ hu m (Finset.mem_Icc.mpr
          ⟨hn1.trans (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩))
          (Finset.mem_Icc.mpr ⟨le_rfl, hnN⟩)
      have hun_zero : u n = 0 := le_antisymm (hun_le.trans hU0.symm.le) hun0
      have hUn1_zero : U (n + 1) = 0 := by
        have hsub : U (n + 1) = U n - u n := by linarith [hU_diff n hnN]
        linarith
      rw [hun_zero, ← hU0, hUn1_zero]
      simp
    · have hc := hcond n hn
      change U n ^ (1 / p) * W n ^ β ≤ A at hc
      have hUp : 0 < U n ^ (1 / p) := Real.rpow_pos_of_pos hUpos _
      have hW_le : W n ^ β ≤ A * U n ^ (β - 1) := by
        rw [hβsub, Real.rpow_neg hUpos.le]
        rw [mul_comm] at hc
        exact (le_mul_inv_iff₀ hUp).mpr hc
      have hconc := concave_rpow_sub_ge hβ0 hβ1 hUpos (hU_nonneg (n + 1) (by omega))
      rw [hU_diff n hnN] at hconc
      have huU : u n * U n ^ (β - 1) ≤ p' * (U n ^ β - U (n + 1) ^ β) := by
        have hp'β : p' * β = 1 := mul_one_div_cancel hp'0.ne'
        calc u n * U n ^ (β - 1) = (p' * β) * U n ^ (β - 1) * u n := by rw [hp'β]; ring
          _ = p' * (β * U n ^ (β - 1) * u n) := by ring
          _ ≤ p' * (U n ^ β - U (n + 1) ^ β) := mul_le_mul_of_nonneg_left hconc hp'0.le
      calc u n * W n ^ β ≤ u n * (A * U n ^ (β - 1)) := mul_le_mul_of_nonneg_left hW_le hun0
        _ = A * (u n * U n ^ (β - 1)) := by ring
        _ ≤ A * (p' * (U n ^ β - U (n + 1) ^ β)) := mul_le_mul_of_nonneg_left huU hA
        _ = A * p' * (U n ^ β - U (n + 1) ^ β) := by ring
  have houter_sum : ∀ k ∈ Finset.Icc 1 N,
      ∑ n ∈ Finset.Icc k N, u n * W n ^ β ≤ A * p' * U k ^ β := fun k hk ↦ by
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hUN1 : U (N + 1) = 0 := by simp [U]
    calc ∑ n ∈ Finset.Icc k N, u n * W n ^ β
      _ ≤ ∑ n ∈ Finset.Icc k N, A * p' * (U n ^ β - U (n + 1) ^ β) :=
        Finset.sum_le_sum fun n hn ↦ houter_term n (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩)
      _ = A * p' * ∑ n ∈ Finset.Icc k N, (U n ^ β - U (n + 1) ^ β) :=
        (Finset.mul_sum _ _ _).symm
      _ = A * p' * (U k ^ β - U (N + 1) ^ β) := by
        rw [sum_Icc_sub_succ (fun m ↦ U m ^ β) k N]; simp [hkN]
      _ = A * p' * U k ^ β := by rw [hUN1, Real.zero_rpow hβ0.ne', sub_zero]
  have hprod : ∀ k ∈ Finset.Icc 1 N,
      W k ^ ((1 - θ) * (p - 1)) * (A * p' * U k ^ β) ≤ p' * A ^ p := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hUk0 : 0 ≤ U k := hU_nonneg k hk1
    have hWk0 : 0 ≤ W k := (hW_pos k hk).le
    have hc := hcond k hk
    change U k ^ (1 / p) * W k ^ β ≤ A at hc
    have hc_pow : U k ^ β * W k ^ ((1 - θ) * (p - 1)) ≤ A ^ (p - 1) := by
      have hUW : (U k ^ (1 / p) * W k ^ β) ^ (p - 1) =
          U k ^ β * W k ^ ((1 - θ) * (p - 1)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hUk0 _) (Real.rpow_nonneg hWk0 _),
          ← Real.rpow_mul hUk0, ← Real.rpow_mul hWk0]
        congr 2
        · dsimp [β]; rw [one_div_mul_eq_div, hpp']
        · dsimp [β]; rw [h1θ]
      rw [← hUW]
      exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hUk0 _) (Real.rpow_nonneg hWk0 _))
        hc hp1.le
    have hAA : A * A ^ (p - 1) = A ^ p := by
      rcases eq_or_lt_of_le hA with rfl | hApos
      · rw [zero_mul, Real.zero_rpow hp0.ne']
      · rw [mul_comm, ← Real.rpow_add_one hApos.ne', sub_add_cancel]
    calc W k ^ ((1 - θ) * (p - 1)) * (A * p' * U k ^ β)
      _ = A * p' * (U k ^ β * W k ^ ((1 - θ) * (p - 1))) := by ring
      _ ≤ A * p' * A ^ (p - 1) := mul_le_mul_of_nonneg_left hc_pow (mul_nonneg hA hp'0.le)
      _ = p' * (A * A ^ (p - 1)) := by ring
      _ = p' * A ^ p := by rw [hAA]
  calc ∑ n ∈ Finset.Icc 1 N, u n * (∑ k ∈ Finset.Icc 1 n, a k) ^ p
    _ ≤ ∑ n ∈ Finset.Icc 1 N, u n * (p ^ (p - 1) * W n ^ (1 / p') *
          ∑ k ∈ Finset.Icc 1 n, a k ^ p * v k * W k ^ ((1 - θ) * (p - 1))) :=
      Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hinner n hn) (hu n hn)
    _ = p ^ (p - 1) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n,
          (u n * W n ^ β) * (a k ^ p * v k * W k ^ ((1 - θ) * (p - 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc u n * (p ^ (p - 1) * W n ^ (1 / p') *
            ∑ k ∈ Finset.Icc 1 n, a k ^ p * v k * W k ^ ((1 - θ) * (p - 1)))
        _ = ∑ k ∈ Finset.Icc 1 n, u n * (p ^ (p - 1) * W n ^ (1 / p') *
              (a k ^ p * v k * W k ^ ((1 - θ) * (p - 1)))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ k ∈ Finset.Icc 1 n, p ^ (p - 1) * ((u n * W n ^ β) *
              (a k ^ p * v k * W k ^ ((1 - θ) * (p - 1)))) :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp [β]; ring
        _ = p ^ (p - 1) * ∑ k ∈ Finset.Icc 1 n, (u n * W n ^ β) *
              (a k ^ p * v k * W k ^ ((1 - θ) * (p - 1))) :=
          (Finset.mul_sum _ _ _).symm
    _ = p ^ (p - 1) * ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc k N,
          (u n * W n ^ β) * (a k ^ p * v k * W k ^ ((1 - θ) * (p - 1))) := by
      congr 1; exact sum_Icc_Icc_comm N _
    _ = p ^ (p - 1) * ∑ k ∈ Finset.Icc 1 N, (a k ^ p * v k) *
          (W k ^ ((1 - θ) * (p - 1)) * ∑ n ∈ Finset.Icc k N, u n * W n ^ β) := by
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    _ ≤ p ^ (p - 1) * ∑ k ∈ Finset.Icc 1 N, (a k ^ p * v k) *
          (W k ^ ((1 - θ) * (p - 1)) * (A * p' * U k ^ β)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (houter_sum k hk) (Real.rpow_nonneg (hW_pos k hk).le _))
        (mul_nonneg (Real.rpow_nonneg (ha k hk) _) (hv k hk).le)
    _ ≤ p ^ (p - 1) * ∑ k ∈ Finset.Icc 1 N, (a k ^ p * v k) * (p' * A ^ p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (hprod k hk)
        (mul_nonneg (Real.rpow_nonneg (ha k hk) _) (hv k hk).le)
    _ = (p ^ (p - 1) * p' * A ^ p) * ∑ k ∈ Finset.Icc 1 N, v k * a k ^ p := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring

/-- Finite-cutoff discrete weighted Hardy inequality in `ℝ≥0∞` (`Lemma 2.5`). -/
theorem discrete_weighted_hardy_ennreal_fin {p A : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (N : ℕ)
    (u v a : ℕ → ℝ≥0∞) (hv0 : ∀ n ∈ Finset.Icc 1 N, v n ≠ 0)
    (hvtop : ∀ n ∈ Finset.Icc 1 N, v n ≠ ⊤)
    (hcond : ∀ k ∈ Finset.Icc 1 N,
      (∑ n ∈ Finset.Icc k N, u n) ^ (1 / p) *
        (∑ n ∈ Finset.Icc 1 k, v n ^ (1 - p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
          ENNReal.ofReal A) :
    ∑ n ∈ Finset.Icc 1 N, u n * (∑ k ∈ Finset.Icc 1 n, a k) ^ p ≤
      ENNReal.ofReal (p ^ (p - 1) * (p / (p - 1)) * A ^ p) *
        ∑ n ∈ Finset.Icc 1 N, v n * a n ^ p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let p' : ℝ := p / (p - 1)
  have hp'0 : 0 < p' := div_pos hp0 hp1
  rcases eq_or_lt_of_le hA with rfl | hApos
  · have hu0 : ∀ k ∈ Finset.Icc 1 N, u k = 0 := fun k hk ↦ by
      have hc := hcond k hk
      rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, mul_eq_zero] at hc
      have hW_pos : 0 < (∑ n ∈ Finset.Icc 1 k, v n ^ (1 - p')) ^ (1 / p') := by
        refine ENNReal.rpow_pos ?_ ?_
        · have hv1 := Finset.single_le_sum (f := fun n ↦ v n ^ (1 - p'))
            (fun _ _ ↦ zero_le) (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hk).1⟩)
          have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
          exact lt_of_lt_of_le (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (hv0 1 h1mem))
            (hvtop 1 h1mem)) hv1
        · refine ENNReal.sum_ne_top.mpr fun n hn ↦ ?_
          have hnN : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans (Finset.mem_Icc.mp hk).2⟩
          exact ennreal_rpow_ne_top_of_ne_zero (hv0 n hnN) (hvtop n hnN) _
      rcases hc with hU | hW
      · have hU0 : ∑ n ∈ Finset.Icc k N, u n = 0 := by
          rw [ENNReal.rpow_eq_zero_iff] at hU
          rcases hU with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · linarith [one_div_pos.mpr hp0]
        have hu_le : u k ≤ ∑ n ∈ Finset.Icc k N, u n :=
          Finset.single_le_sum (f := u) (fun _ _ ↦ zero_le)
            (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hk).2⟩)
        exact le_antisymm (hu_le.trans hU0.le) zero_le
      · exact absurd hW hW_pos.ne'
    calc ∑ n ∈ Finset.Icc 1 N, u n * (∑ k ∈ Finset.Icc 1 n, a k) ^ p
      _ = ∑ n ∈ Finset.Icc 1 N, 0 := Finset.sum_congr rfl fun n hn ↦ by simp [hu0 n hn]
      _ = 0 := by simp
      _ ≤ _ := zero_le
  by_cases ha_top : ∃ n ∈ Finset.Icc 1 N, a n = ⊤
  · rcases ha_top with ⟨n₀, hn₀, ha₀⟩
    have hconst_pos : 0 < ENNReal.ofReal (p ^ (p - 1) * p' * A ^ p) :=
      ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (Real.rpow_pos_of_pos hp0 _) hp'0)
        (Real.rpow_pos_of_pos hApos _))
    have hterm_top : ∑ n ∈ Finset.Icc 1 N, v n * a n ^ p = ⊤ := by
      refine eq_top_iff.mpr ?_
      calc ⊤ = v n₀ * a n₀ ^ p := by
            rw [ha₀, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top (hv0 n₀ hn₀)]
        _ ≤ ∑ n ∈ Finset.Icc 1 N, v n * a n ^ p :=
          Finset.single_le_sum (f := fun n ↦ v n * a n ^ p) (fun _ _ ↦ zero_le) hn₀
    rw [hterm_top, ENNReal.mul_top hconst_pos.ne']
    exact le_top
  push Not at ha_top
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hU_ne_top : ∑ n ∈ Finset.Icc 1 N, u n ≠ ⊤ := by
    have hc1 := hcond 1 h1mem
    have hW1_pos : 0 < (∑ n ∈ Finset.Icc 1 1, v n ^ (1 - p')) ^ (1 / p') := by
      refine ENNReal.rpow_pos ?_ ?_
      · simp only [Finset.Icc_self, Finset.sum_singleton]
        exact ENNReal.rpow_pos (pos_iff_ne_zero.mpr (hv0 1 h1mem)) (hvtop 1 h1mem)
      · simp only [Finset.Icc_self, Finset.sum_singleton]
        exact ennreal_rpow_ne_top_of_ne_zero (hv0 1 h1mem) (hvtop 1 h1mem) _
    intro hUtop
    rw [hUtop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
      ENNReal.top_mul hW1_pos.ne'] at hc1
    exact not_le_of_gt ENNReal.ofReal_lt_top hc1
  have hu_ne_top : ∀ n ∈ Finset.Icc 1 N, u n ≠ ⊤ := fun n hn htop ↦
    hU_ne_top (eq_top_iff.mpr (htop ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) hn))
  let uR : ℕ → ℝ := fun n ↦ (u n).toReal
  let vR : ℕ → ℝ := fun n ↦ (v n).toReal
  let aR : ℕ → ℝ := fun n ↦ (a n).toReal
  have huR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ uR n := fun _ _ ↦ ENNReal.toReal_nonneg
  have hvR : ∀ n ∈ Finset.Icc 1 N, 0 < vR n := fun n hn ↦
    ENNReal.toReal_pos (hv0 n hn) (hvtop n hn)
  have haR : ∀ n ∈ Finset.Icc 1 N, 0 ≤ aR n := fun _ _ ↦ ENNReal.toReal_nonneg
  have hcondR : ∀ k ∈ Finset.Icc 1 N,
      (∑ n ∈ Finset.Icc k N, uR n) ^ (1 / p) *
        (∑ n ∈ Finset.Icc 1 k, vR n ^ (1 - p')) ^ (1 / p') ≤ A := fun k hk ↦ by
    have hUk : ∑ n ∈ Finset.Icc k N, u n ≠ ⊤ := ENNReal.sum_ne_top.mpr fun n hn ↦
      hu_ne_top n (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩)
    have hWk : ∑ n ∈ Finset.Icc 1 k, v n ^ (1 - p') ≠ ⊤ := by
      refine ENNReal.sum_ne_top.mpr fun n hn ↦ ?_
      have hnN : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans (Finset.mem_Icc.mp hk).2⟩
      exact ennreal_rpow_ne_top_of_ne_zero (hv0 n hnN) (hvtop n hnN) _
    have hUeq : (∑ n ∈ Finset.Icc k N, u n).toReal = ∑ n ∈ Finset.Icc k N, uR n := by
      rw [ENNReal.toReal_sum]; intro n hn; exact hu_ne_top n (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩)
    have hWeq : (∑ n ∈ Finset.Icc 1 k, v n ^ (1 - p')).toReal =
        ∑ n ∈ Finset.Icc 1 k, vR n ^ (1 - p') := by
      rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [ENNReal.toReal_rpow]
      · intro n hn
        have hnN : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans (Finset.mem_Icc.mp hk).2⟩
        exact ennreal_rpow_ne_top_of_ne_zero (hv0 n hnN) (hvtop n hnN) _
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcond k hk)
    rw [ENNReal.toReal_ofReal hA, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow, hUeq, hWeq] at hto
    exact hto
  have hfin := discrete_weighted_hardy_fin hp hA N uR vR aR huR hvR haR hcondR
  have hL_eq : ∑ n ∈ Finset.Icc 1 N, u n * (∑ k ∈ Finset.Icc 1 n, a k) ^ p =
      ENNReal.ofReal (∑ n ∈ Finset.Icc 1 N, uR n * (∑ k ∈ Finset.Icc 1 n, aR k) ^ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n hn ↦
      mul_nonneg (huR n hn) (Real.rpow_nonneg (Finset.sum_nonneg fun k hk ↦
        haR k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩)) _)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 n, aR k := Finset.sum_nonneg fun k hk ↦
      haR k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩)
    rw [ENNReal.ofReal_mul (huR n hn), ENNReal.ofReal_toReal (hu_ne_top n hn),
      ← ENNReal.ofReal_rpow_of_nonneg hsum_nonneg hp0.le,
      ENNReal.ofReal_sum_of_nonneg fun k hk ↦ haR k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩)]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (ENNReal.ofReal_toReal (ha_top k (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Finset.mem_Icc.mp hn).2⟩))).symm
  have hR_eq : ∑ n ∈ Finset.Icc 1 N, v n * a n ^ p =
      ENNReal.ofReal (∑ n ∈ Finset.Icc 1 N, vR n * aR n ^ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n hn ↦
      mul_nonneg (hvR n hn).le (Real.rpow_nonneg (haR n hn) _)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ENNReal.ofReal_mul (hvR n hn).le, ENNReal.ofReal_toReal (hvtop n hn),
      ← ENNReal.ofReal_rpow_of_nonneg (haR n hn) hp0.le, ENNReal.ofReal_toReal (ha_top n hn)]
  rw [hL_eq, hR_eq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

/-- Infinite-series discrete weighted Hardy inequality in `ℝ≥0∞` (`Lemma 2.5`, `main.tex:631-641`).
-/
theorem discrete_weighted_hardy_ennreal_tsum {p A : ℝ} (hp : 1 < p) (hA : 0 ≤ A)
    (u v a : ℕ → ℝ≥0∞) (hv0 : ∀ n : ℕ, v n ≠ 0) (hvtop : ∀ n : ℕ, v n ≠ ⊤)
    (hcond : ∀ k : ℕ,
      (∑' m : ℕ, u (k + m)) ^ (1 / p) *
        (∑ n ∈ Finset.range (k + 1), v n ^ (1 - p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
          ENNReal.ofReal A) :
    ∑' n : ℕ, u n * (∑ k ∈ Finset.range (n + 1), a k) ^ p ≤
      ENNReal.ofReal (p ^ (p - 1) * (p / (p - 1)) * A ^ p) * ∑' n : ℕ, v n * a n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  let u' : ℕ → ℝ≥0∞ := fun n ↦ u (n - 1)
  let v' : ℕ → ℝ≥0∞ := fun n ↦ v (n - 1)
  let a' : ℕ → ℝ≥0∞ := fun n ↦ a (n - 1)
  have hshift_range : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k =
      ∑ k ∈ Finset.Icc 1 (m + 1), a' k := fun m ↦ by
    have heq : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map
        ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [heq, Finset.sum_map]
    simp [a']
  have hL_eq : ∑ n ∈ Finset.range N, u n * (∑ k ∈ Finset.range (n + 1), a k) ^ p =
      ∑ n ∈ Finset.Icc 1 N, u' n * (∑ k ∈ Finset.Icc 1 n, a' k) ^ p := by
    have heq : Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [heq, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [u', hshift_range n]
  have hR_le : ∑ n ∈ Finset.Icc 1 N, v' n * a' n ^ p ≤ ∑' n : ℕ, v n * a n ^ p := by
    have heq : Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [heq, Finset.sum_map]
    simpa [v', a'] using sum_le_tsum (f := fun n ↦ v n * a n ^ p) (Finset.range N)
  have hcond' : ∀ k ∈ Finset.Icc 1 N,
      (∑ n ∈ Finset.Icc k N, u' n) ^ (1 / p) *
        (∑ n ∈ Finset.Icc 1 k, v' n ^ (1 - p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
          ENNReal.ofReal A := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hU_le : ∑ n ∈ Finset.Icc k N, u' n ≤ ∑' m : ℕ, u ((k - 1) + m) := by
      let f : ℕ ↪ ℕ := ⟨fun m ↦ k + m, add_right_injective k⟩
      have heq : Finset.Icc k N = (Finset.range (N - k + 1)).map f := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, f, Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨x - k, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [heq, Finset.sum_map]
      have hterm : ∑ m ∈ Finset.range (N - k + 1), u' (f m) =
          ∑ m ∈ Finset.range (N - k + 1), u ((k - 1) + m) :=
        Finset.sum_congr rfl fun m _ ↦ by dsimp [u', f]; congr 1; omega
      rw [hterm]
      exact sum_le_tsum (f := fun m ↦ u ((k - 1) + m)) (Finset.range (N - k + 1))
    have hW_eq : ∑ n ∈ Finset.Icc 1 k, v' n ^ (1 - p / (p - 1)) =
        ∑ n ∈ Finset.range ((k - 1) + 1), v n ^ (1 - p / (p - 1)) := by
      have heq : Finset.Icc 1 k = (Finset.range ((k - 1) + 1)).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [heq, Finset.sum_map]; simp [v']
    calc (∑ n ∈ Finset.Icc k N, u' n) ^ (1 / p) *
          (∑ n ∈ Finset.Icc 1 k, v' n ^ (1 - p / (p - 1))) ^ (1 / (p / (p - 1)))
      _ ≤ (∑' m : ℕ, u ((k - 1) + m)) ^ (1 / p) *
          (∑ n ∈ Finset.range ((k - 1) + 1), v n ^ (1 - p / (p - 1))) ^ (1 / (p / (p - 1))) := by
        rw [hW_eq]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hU_le (one_div_nonneg.mpr hp0.le)) _
      _ ≤ ENNReal.ofReal A := hcond (k - 1)
  rw [hL_eq]
  exact (discrete_weighted_hardy_ennreal_fin hp hA N u' v' a'
    (fun n _ ↦ hv0 _) (fun n _ ↦ hvtop _) hcond').trans (mul_le_mul_right hR_le _)

end DiscreteHardy

end Papers.arxiv_2610_24752

end

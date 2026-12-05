module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Stumpenhusen, "On the Log-Concavity
   of the D'Arcais Polynomials for Normalised Functions", arXiv:2607.14961,
   https://arxiv.org/abs/2607.14961v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14961.LogConcavityDefs
public import Papers.arxiv_2607_14961.PolyRepresentation
public import Mathlib.Algebra.Order.Archimedean.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems on Horizontal, Vertical, and Skew Log-Concavity of D'Arcais Polynomials

This module formalizes the main theorems and auxiliary polynomial log-concavity lemma of
Stumpenhusen (`arXiv:2607.14961`):

1. **Theorem 2.1 (`general_logConcavity`, `general_logConcavity_int`)**: for any normalised
   arithmetic function $g$ with $g(2) \ne 0$ and any $k \in \mathbb{N}$, there exist thresholds
   $n_h(g, k), n_v(g, k) \in \mathbb{N}$ such that both $A_n^g(X)$ and $P_n^g(X)$ are
   horizontally log-concave at $n - k$ for all $n \ge n_h(g, k)$ and vertically log-concave at
   $n$ for $n - k$ for all $n \ge n_v(g, k)$.
2. **Lemma 4.4 (`poly_sq_sub_shift_mul`, `errata_lemma_4_4_counterexample`)**: for any polynomial
   $f(X) \in R[X]$ of degree $d$ and leading coefficient $a_d$,
   $f(X)^2 - f(X + 1) f(X - 1) = 0$ if $d = 0$, and has degree $2d - 2$ and exact leading
   coefficient $d a_d^2$ if $d \ge 1$ (correcting the factor of $2$ in the paper's formula
   $2 d a_d^2 X^{2d - 2}$, witnessed by $f(X) = X$ where $X^2 - (X + 1)(X - 1) = 1$).
3. **Theorem 2.2 (`skewLogConcavity_part_a_sharp`, `skewLogConcavity_part_a`,
   `skewLogConcavity_all_nonneg`, `skewLogConcavity_part_b`)**: for every normalised
   non-negative arithmetic function $g$ and every $k \in \mathbb{N}$, both $A_n^g(X)$ and
   $P_n^g(X)$ are skewly log-concave at $k$ for all sufficiently large $n$ (and for all
   $n \ge k + 1$ when $g = e$).

## Main declarations

- `poly_sq_sub_shift_mul`: exact degree and leading coefficient $d a_d^2$ of
  $f(X)^2 - f(X + 1) f(X - 1)$.
- `errata_lemma_4_4_counterexample`: counterexample $f(X) = X$ showing the leading coefficient
  of $f(X)^2 - f(X + 1) f(X - 1)$ is $d a_d^2 = 1$, not $2 d a_d^2 = 2$.
- `general_logConcavity`, `general_logConcavity_int`: asymptotic horizontal and vertical
  log-concavity at $n - k$.
- `skewLogConcavity_part_a_sharp`, `skewLogConcavity_part_a`, `skewLogConcavity_all_nonneg`,
  `skewLogConcavity_part_b`: asymptotic and global skew log-concavity.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.14961`):

- Theorem 2.1: `general_logConcavity`,
  `general_logConcavity_int`.
- Lemma 4.4: `poly_sq_sub_shift_mul`,
  `errata_lemma_4_4_counterexample`.
- Theorem 2.2: `skewLogConcavity_part_a_sharp`,
  `skewLogConcavity_part_a`, `skewLogConcavity_all_nonneg`, `skewLogConcavity_part_b`.

## Formalization Notes

- `Lemma 4.4`: states that
  for $\deg f = d \ge 1$, $f(X)^2 - f(X + 1) f(X - 1) = 2 d a_d^2 X^{2d - 2} + O(X^{2d - 3})$;
  the exact leading term is $d a_d^2 X^{2d - 2}$ (since $2 \binom{d}{2} - d^2 = -d$), witnessed by
  $f(X) = X$ (`errata_lemma_4_4_counterexample`). Positivity $d a_d^2 > 0$ still holds, so
  Theorem 2.2(a) is unaffected.
- `Theorem 2.2(a)`: the range $2 \le m \le \kappa$ in the
  condition $g(m) = 0$ is a typographical slip for $2 \le m \le \kappa - 1$ (matching
  Proposition 4.3(a)); both the sharp range (`skewLogConcavity_part_a_sharp`) and the literal
  statement (`skewLogConcavity_part_a`) hold.
-/

@[expose] public section

namespace Papers.arxiv_2607_14961

open ArithmeticFunction Finset Nat Polynomial

/-! ### Asymptotic positivity of polynomials with positive leading coefficient -/

section PolyPositivity

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

private lemma eventually_eval_pos_of_leadingCoeff_pos {P : Polynomial R}
    (hpos : 0 < P.leadingCoeff) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < P.eval (n : R) := by
  set d : ℕ := P.natDegree
  set a : R := P.leadingCoeff
  by_cases hd0 : d = 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have ha0 : P.coeff 0 = a := by
      dsimp only [a, d] at hd0 ⊢
      rw [Polynomial.leadingCoeff, hd0]
    rw [hP, Polynomial.eval_C, ha0]
    exact hpos
  · set B : R := ∑ i ∈ Finset.range d, |P.coeff i|
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / a)
    refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
    have hnN₀ : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
    have hn_pos : (0 : R) < (n : R) := Nat.cast_pos.mpr (by omega)
    have hn_gt_div : B / a < (n : R) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hnN₀)
    have ha_mul_gt : B < a * (n : R) := by
      rw [div_lt_iff₀ hpos] at hn_gt_div
      linarith
    have heval_split : P.eval (n : R) =
        (∑ i ∈ Finset.range d, P.coeff i * (n : R) ^ i) + a * (n : R) ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
      rfl
    have hlower_le : |∑ i ∈ Finset.range d, P.coeff i * (n : R) ^ i| ≤
        B * (n : R) ^ (d - 1) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      dsimp only [B]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [abs_mul, abs_pow, abs_of_pos hn_pos]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)
    have hneg_lower : -(B * (n : R) ^ (d - 1)) ≤
        ∑ i ∈ Finset.range d, P.coeff i * (n : R) ^ i :=
      (abs_le.mp hlower_le).1
    have hpow_split : (n : R) ^ d = (n : R) * (n : R) ^ (d - 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
      rw [hm, Nat.add_sub_cancel, pow_succ' _ m]
    have hpow_pos : (0 : R) < (n : R) ^ (d - 1) := pow_pos hn_pos (d - 1)
    have hmain_gt : B * (n : R) ^ (d - 1) < a * (n : R) ^ d := by
      rw [hpow_split, ← mul_assoc]
      exact mul_lt_mul_of_pos_right ha_mul_gt hpow_pos
    linarith

end PolyPositivity

/-! ### Theorem 2.1: Horizontal and vertical log-concavity at $n - k$ -/

section GeneralLogConcavity

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Theorem 2.1**: for any normalised arithmetic function
$g : \mathbb{N} \to R$ with $g(2) \ne 0$ and any $k \in \mathbb{N}$, there exist thresholds
$n_h, n_v \in \mathbb{N}$ such that both $A_n^g(X)$ and $P_n^g(X)$ are horizontally log-concave
at $n - k$ for all $n \ge n_h$ and vertically log-concave at $n$ for $n - k$ for all
$n \ge n_v$. -/
theorem general_logConcavity {g : ArithmeticFunction R} (hg : IsNormalised g)
    (hg2 : g 2 ≠ 0) (k : ℕ) :
    (∃ nh : ℕ, ∀ n ≥ nh,
      IsHorizLogConcaveAt (dArcaisRenormPoly g) n (n - k) ∧
        IsHorizLogConcaveAt (dArcaisPoly g) n (n - k)) ∧
    (∃ nv : ℕ, ∀ n ≥ nv,
      IsVertLogConcaveAt (dArcaisRenormPoly g) (n - k) n ∧
        IsVertLogConcaveAt (dArcaisPoly g) (n - k) n) := by
  cases k with
  | zero =>
    refine ⟨⟨1, fun n hn ↦ ?_⟩, ⟨1, fun n hn ↦ ?_⟩⟩
    · have hren : IsHorizLogConcaveAt (dArcaisRenormPoly g) n (n - 0) := by
        rw [isHorizLogConcaveAt_iff, Nat.sub_zero]
        simp only [← dArcaisRenormCoeff_def]
        refine ⟨hn, ?_⟩
        rw [dArcaisRenormCoeff_eq_zero_of_lt (g := g) (by omega : n < n + 1), mul_zero]
        exact sq_nonneg _
      exact ⟨hren, (isHorizLogConcaveAt_dArcaisRenormPoly_iff g n (n - 0)).mp hren⟩
    · have hren : IsVertLogConcaveAt (dArcaisRenormPoly g) (n - 0) n := by
        rw [isVertLogConcaveAt_iff, Nat.sub_zero]
        simp only [← dArcaisRenormCoeff_def]
        refine ⟨hn, ?_⟩
        rw [dArcaisRenormCoeff_eq_zero_of_lt (g := g) (by omega : n - 1 < n), zero_mul]
        exact sq_nonneg _
      refine ⟨hren, isVertLogConcaveAt_dArcaisPoly_of_renorm ?_ hren⟩
      rw [Nat.sub_zero, dArcaisRenormCoeff_eq_zero_of_lt (g := g) (by omega : n - 1 < n), zero_mul]
  | succ j =>
    obtain ⟨c₀, hc₀_ne, hc₀_deg, hc₀_lc, hc₀_eval⟩ :=
      exists_poly_dArcaisRenormCoeff_kappa_two hg hg2 j
    obtain ⟨c₁, hc₁_ne, hc₁_deg, hc₁_lc, hc₁_eval⟩ :=
      exists_poly_dArcaisRenormCoeff_kappa_two hg hg2 (j + 1)
    obtain ⟨c₂, hc₂_ne, hc₂_deg, hc₂_lc, hc₂_eval⟩ :=
      exists_poly_dArcaisRenormCoeff_kappa_two hg hg2 (j + 2)
    have hg2_sq_pos : (0 : R) < g 2 ^ (2 * j + 2) := by
      have hpow : g 2 ^ (2 * j + 2) = (g 2 ^ (j + 1)) ^ 2 := by ring
      rw [hpow]
      exact sq_pos_of_ne_zero (pow_ne_zero _ hg2)
    have hc₁_sq_ne : c₁ ^ 2 ≠ 0 := pow_ne_zero 2 hc₁_ne
    have hc₁_sq_deg : (c₁ ^ 2).natDegree = 4 * j + 4 := by
      rw [Polynomial.natDegree_pow' (pow_ne_zero 2 (by
        rw [hc₁_lc]
        refine div_ne_zero (pow_ne_zero _ hg2) ?_
        positivity)), hc₁_deg]
      omega
    have hc₁_sq_lc : (c₁ ^ 2).leadingCoeff =
        g 2 ^ (2 * j + 2) / ((2 : R) ^ (2 * j + 2) * (((j + 1).factorial : R) ^ 2)) := by
      rw [Polynomial.leadingCoeff_pow, hc₁_lc]
      have hpow2 : ((2 : R) ^ (j + 1)) ^ 2 = (2 : R) ^ (2 * j + 2) := by ring
      rw [div_pow, mul_pow, hpow2]
      congr 1
      ring
    have hdiff_lc_pos :
        (0 : R) < g 2 ^ (2 * j + 2) /
          ((2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * ((j + 1).factorial : R))) := by
      positivity
    have hlc_identity :
        g 2 ^ (2 * j + 2) / ((2 : R) ^ (2 * j + 2) * (((j + 1).factorial : R) ^ 2)) -
          g 2 ^ (2 * j + 2) /
            ((2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * (j.factorial : R))) =
          g 2 ^ (2 * j + 2) /
            ((2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * ((j + 1).factorial : R))) := by
      have hfac1 : ((j + 1).factorial : R) = ((j + 1 : ℕ) : R) * (j.factorial : R) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac2 : ((j + 2).factorial : R) = ((j + 2 : ℕ) : R) * ((j + 1).factorial : R) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hj1_ne : ((j + 1 : ℕ) : R) ≠ 0 := (Nat.cast_ne_zero (R := R)).mpr (by omega)
      have hj2_ne : ((j + 2 : ℕ) : R) ≠ 0 := (Nat.cast_ne_zero (R := R)).mpr (by omega)
      have hjf_ne : (j.factorial : R) ≠ 0 :=
        (Nat.cast_ne_zero (R := R)).mpr (Nat.factorial_ne_zero j)
      have h2_ne : (2 : R) ^ (2 * j + 2) ≠ 0 := by positivity
      rw [hfac2, hfac1]
      push_cast
      field_simp
      ring
    refine ⟨?_, ?_⟩
    · -- Horizontal log-concavity: P_h = c₁^2 - c₂ * c₀
      set P_h : Polynomial R := c₁ ^ 2 - c₂ * c₀
      have hc₂₀_ne : c₂ * c₀ ≠ 0 := mul_ne_zero hc₂_ne hc₀_ne
      have hc₂₀_deg : (c₂ * c₀).natDegree = 4 * j + 4 := by
        rw [Polynomial.natDegree_mul hc₂_ne hc₀_ne, hc₂_deg, hc₀_deg]
        omega
      have hc₂₀_lc : (c₂ * c₀).leadingCoeff =
          g 2 ^ (2 * j + 2) /
            ((2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * (j.factorial : R))) := by
        rw [Polynomial.leadingCoeff_mul, hc₂_lc, hc₀_lc, _root_.div_mul_div_comm]
        congr 1
        · ring
        · have h2p : (2 : R) ^ (j + 2) * (2 : R) ^ j = (2 : R) ^ (2 * j + 2) := by
            rw [← pow_add]
            congr 1
            omega
          calc
            ((2 : R) ^ (j + 2) * ((j + 2).factorial : R)) * ((2 : R) ^ j * (j.factorial : R))
              = ((2 : R) ^ (j + 2) * (2 : R) ^ j) *
                  (((j + 2).factorial : R) * (j.factorial : R)) := by ring
            _ = (2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * (j.factorial : R)) := by
                  rw [h2p]
      have hPh_coeff : P_h.coeff (4 * j + 4) =
          g 2 ^ (2 * j + 2) /
            ((2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * ((j + 1).factorial : R))) := by
        dsimp only [P_h]
        rw [Polynomial.coeff_sub, ← hc₁_sq_deg, ← Polynomial.leadingCoeff, hc₁_sq_lc,
          hc₁_sq_deg, ← hc₂₀_deg, ← Polynomial.leadingCoeff, hc₂₀_lc, hlc_identity]
      have hPh_deg_le : P_h.natDegree ≤ 4 * j + 4 := by
        dsimp only [P_h]
        exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hc₁_sq_deg.le hc₂₀_deg.le)
      have hPh_deg : P_h.natDegree = 4 * j + 4 :=
        le_antisymm hPh_deg_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [hPh_coeff]; exact hdiff_lc_pos.ne'))
      have hPh_lc_pos : 0 < P_h.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hPh_deg, hPh_coeff]
        exact hdiff_lc_pos
      obtain ⟨N, hN⟩ := eventually_eval_pos_of_leadingCoeff_pos hPh_lc_pos
      refine ⟨max (j + 2) N, fun n hn ↦ ?_⟩
      have hnj2 : j + 2 ≤ n := le_trans (le_max_left _ _) hn
      have hnN : N ≤ n := le_trans (le_max_right _ _) hn
      have hev := hN n hnN
      dsimp only [P_h] at hev
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul] at hev
      rw [← hc₁_eval n (by omega), ← hc₂_eval n (by omega), ← hc₀_eval n (by omega)] at hev
      simp only [dArcaisRenormCoeff_def] at hev
      have hren : IsHorizLogConcaveAt (dArcaisRenormPoly g) n (n - (j + 1)) := by
        rw [isHorizLogConcaveAt_iff]
        refine ⟨by omega, ?_⟩
        have hsub1 : n - (j + 1) - 1 = n - (j + 2) := by omega
        have hadd1 : n - (j + 1) + 1 = n - j := by omega
        rw [hsub1, hadd1]
        linarith
      exact ⟨hren, (isHorizLogConcaveAt_dArcaisRenormPoly_iff g n (n - (j + 1))).mp hren⟩
    · -- Vertical log-concavity: P_v = c₁^2 - c₂(X + 1) * c₀(X - 1)
      set c₂_up : Polynomial R := c₂.comp (Polynomial.X + 1)
      set c₀_dn : Polynomial R := c₀.comp (Polynomial.X - 1)
      have hXp1 : (Polynomial.X + 1 : Polynomial R) = Polynomial.X + Polynomial.C 1 := by simp
      have hXm1 : (Polynomial.X - 1 : Polynomial R) = Polynomial.X - Polynomial.C 1 := by simp
      have hc₂_up_deg : c₂_up.natDegree = 2 * j + 4 := by
        dsimp only [c₂_up]
        rw [hXp1, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hc₂_deg]
        omega
      have hc₀_dn_deg : c₀_dn.natDegree = 2 * j := by
        dsimp only [c₀_dn]
        rw [hXm1, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, hc₀_deg]
      have hc₂_up_lc : c₂_up.leadingCoeff = c₂.leadingCoeff := by
        dsimp only [c₂_up]
        rw [hXp1, Polynomial.leadingCoeff_comp (by
          rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
          (Polynomial.monic_X_add_C (1 : R)).leadingCoeff, one_pow, mul_one]
      have hc₀_dn_lc : c₀_dn.leadingCoeff = c₀.leadingCoeff := by
        dsimp only [c₀_dn]
        rw [hXm1, Polynomial.leadingCoeff_comp (by
          rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero),
          (Polynomial.monic_X_sub_C (1 : R)).leadingCoeff, one_pow, mul_one]
      have hc₂_up_ne : c₂_up ≠ 0 := by
        intro h0
        have hlc0 := congrArg Polynomial.leadingCoeff h0
        rw [hc₂_up_lc, Polynomial.leadingCoeff_zero] at hlc0
        exact Polynomial.leadingCoeff_ne_zero.mpr hc₂_ne hlc0
      have hc₀_dn_ne : c₀_dn ≠ 0 := by
        intro h0
        have hlc0 := congrArg Polynomial.leadingCoeff h0
        rw [hc₀_dn_lc, Polynomial.leadingCoeff_zero] at hlc0
        exact Polynomial.leadingCoeff_ne_zero.mpr hc₀_ne hlc0
      have hprod_deg : (c₂_up * c₀_dn).natDegree = 4 * j + 4 := by
        rw [Polynomial.natDegree_mul hc₂_up_ne hc₀_dn_ne, hc₂_up_deg, hc₀_dn_deg]
        omega
      have hprod_lc : (c₂_up * c₀_dn).leadingCoeff =
          g 2 ^ (2 * j + 2) /
            ((2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * (j.factorial : R))) := by
        rw [Polynomial.leadingCoeff_mul, hc₂_up_lc, hc₀_dn_lc, hc₂_lc, hc₀_lc,
          _root_.div_mul_div_comm]
        congr 1
        · ring
        · have h2p : (2 : R) ^ (j + 2) * (2 : R) ^ j = (2 : R) ^ (2 * j + 2) := by
            rw [← pow_add]
            congr 1
            omega
          calc
            ((2 : R) ^ (j + 2) * ((j + 2).factorial : R)) * ((2 : R) ^ j * (j.factorial : R))
              = ((2 : R) ^ (j + 2) * (2 : R) ^ j) *
                  (((j + 2).factorial : R) * (j.factorial : R)) := by ring
            _ = (2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * (j.factorial : R)) := by
                  rw [h2p]
      set P_v : Polynomial R := c₁ ^ 2 - c₂_up * c₀_dn
      have hPv_coeff : P_v.coeff (4 * j + 4) =
          g 2 ^ (2 * j + 2) /
            ((2 : R) ^ (2 * j + 2) * (((j + 2).factorial : R) * ((j + 1).factorial : R))) := by
        dsimp only [P_v]
        rw [Polynomial.coeff_sub, ← hc₁_sq_deg, ← Polynomial.leadingCoeff, hc₁_sq_lc,
          hc₁_sq_deg, ← hprod_deg, ← Polynomial.leadingCoeff, hprod_lc, hlc_identity]
      have hPv_deg_le : P_v.natDegree ≤ 4 * j + 4 := by
        dsimp only [P_v]
        exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hc₁_sq_deg.le hprod_deg.le)
      have hPv_deg : P_v.natDegree = 4 * j + 4 :=
        le_antisymm hPv_deg_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [hPv_coeff]; exact hdiff_lc_pos.ne'))
      have hPv_lc_pos : 0 < P_v.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hPv_deg, hPv_coeff]
        exact hdiff_lc_pos
      have hprod_lc_pos : 0 < (c₂_up * c₀_dn).leadingCoeff := by
        rw [hprod_lc]
        positivity
      obtain ⟨N₁, hN₁⟩ := eventually_eval_pos_of_leadingCoeff_pos hPv_lc_pos
      obtain ⟨N₂, hN₂⟩ := eventually_eval_pos_of_leadingCoeff_pos hprod_lc_pos
      refine ⟨max (j + 2) (max N₁ N₂), fun n hn ↦ ?_⟩
      have hnj2 : j + 2 ≤ n := le_trans (le_max_left _ _) hn
      have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hev₁ := hN₁ n hnN₁
      have hev₂ := hN₂ n hnN₂
      have hcast_up : ((n + 1 : ℕ) : R) = (n : R) + 1 := by push_cast; ring
      have hcast_dn : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
        have hnat : (n - 1) + 1 = n := by omega
        have hcast : (((n - 1) + 1 : ℕ) : R) = (n : R) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      have hc₂_at : c₂_up.eval (n : R) = dArcaisRenormCoeff g (n + 1) (n - (j + 1)) := by
        dsimp only [c₂_up]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
          ← hcast_up, ← hc₂_eval (n + 1) (by omega)]
        have hidx : n + 1 - (j + 2) = n - (j + 1) := by omega
        rw [hidx]
      have hc₀_at : c₀_dn.eval (n : R) = dArcaisRenormCoeff g (n - 1) (n - (j + 1)) := by
        dsimp only [c₀_dn]
        rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
          ← hcast_dn, ← hc₀_eval (n - 1) (by omega)]
        have hidx : n - 1 - j = n - (j + 1) := by omega
        rw [hidx]
      dsimp only [P_v] at hev₁
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul] at hev₁ hev₂
      rw [← hc₁_eval n (by omega), hc₂_at, hc₀_at] at hev₁
      rw [hc₂_at, hc₀_at] at hev₂
      simp only [dArcaisRenormCoeff_def] at hev₁ hev₂
      have hren : IsVertLogConcaveAt (dArcaisRenormPoly g) (n - (j + 1)) n := by
        rw [isVertLogConcaveAt_iff]
        refine ⟨by omega, ?_⟩
        linarith
      refine ⟨hren, isVertLogConcaveAt_dArcaisPoly_of_renorm ?_ hren⟩
      simp only [dArcaisRenormCoeff_def]
      linarith

/-- Specialization of `general_logConcavity` to $\mathbb{Z}$-valued normalised arithmetic functions
$g : \mathbb{N} \to \mathbb{Z}$ with $g(2) \ne 0$, matching the statement of Theorem 2.1 in
Stumpenhusen (`arXiv:2607.14961`). -/
theorem general_logConcavity_int {g : ArithmeticFunction ℤ} (hg : IsNormalised g)
    (hg2 : g 2 ≠ 0) (k : ℕ) :
    let gR : ArithmeticFunction R := ⟨fun n ↦ (g n : R), by simp⟩
    (∃ nh : ℕ, ∀ n ≥ nh,
      IsHorizLogConcaveAt (dArcaisRenormPoly gR) n (n - k) ∧
        IsHorizLogConcaveAt (dArcaisPoly gR) n (n - k)) ∧
    (∃ nv : ℕ, ∀ n ≥ nv,
      IsVertLogConcaveAt (dArcaisRenormPoly gR) (n - k) n ∧
        IsVertLogConcaveAt (dArcaisPoly gR) (n - k) n) := by
  intro gR
  have hgR : IsNormalised gR := by
    rw [isNormalised_iff] at hg ⊢
    simp [gR, hg]
  have hg2R : gR 2 ≠ 0 := by
    simp [gR, hg2]
  exact general_logConcavity hgR hg2R k

end GeneralLogConcavity

/-! ### Lemma 4.4: Polynomial log-concavity operator $f(X)^2 - f(X + 1) f(X - 1)$ -/

section SkewPolyLemma

variable {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
private lemma even_shift_sum_sub_two_X_pow_natDegree_le (t : ℕ) :
    ((Polynomial.X + 1 : Polynomial R) ^ t + (Polynomial.X - 1 : Polynomial R) ^ t -
      2 * Polynomial.X ^ t).natDegree ≤ t - 2 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | m
    · have h0 : ((Polynomial.X + 1 : Polynomial R) ^ 0 + (Polynomial.X - 1 : Polynomial R) ^ 0 -
          2 * Polynomial.X ^ 0) = 0 := by
        simp only [pow_zero]
        ring
      rw [h0]
      simp
    · have h1 : ((Polynomial.X + 1 : Polynomial R) ^ 1 + (Polynomial.X - 1 : Polynomial R) ^ 1 -
          2 * Polynomial.X ^ 1) = 0 := by
        simp only [pow_one]
        ring
      rw [h1]
      simp
    · set E₁ : Polynomial R :=
        (Polynomial.X + 1 : Polynomial R) ^ (m + 1) + (Polynomial.X - 1 : Polynomial R) ^ (m + 1) -
          2 * Polynomial.X ^ (m + 1)
      set E₀ : Polynomial R :=
        (Polynomial.X + 1 : Polynomial R) ^ m + (Polynomial.X - 1 : Polynomial R) ^ m -
          2 * Polynomial.X ^ m
      have hrec : (Polynomial.X + 1 : Polynomial R) ^ (m + 2) +
          (Polynomial.X - 1 : Polynomial R) ^ (m + 2) - 2 * Polynomial.X ^ (m + 2) =
          2 * Polynomial.X * E₁ - (Polynomial.X ^ 2 - 1) * E₀ + 2 * Polynomial.X ^ m := by
        dsimp only [E₁, E₀]
        have hp1 : (Polynomial.X + 1 : Polynomial R) ^ (m + 2) =
            (Polynomial.X + 1) ^ 2 * (Polynomial.X + 1) ^ m := by ring
        have hm1 : (Polynomial.X - 1 : Polynomial R) ^ (m + 2) =
            (Polynomial.X - 1) ^ 2 * (Polynomial.X - 1) ^ m := by ring
        have hp1' : (Polynomial.X + 1 : Polynomial R) ^ (m + 1) =
            (Polynomial.X + 1) * (Polynomial.X + 1) ^ m := by ring
        have hm1' : (Polynomial.X - 1 : Polynomial R) ^ (m + 1) =
            (Polynomial.X - 1) * (Polynomial.X - 1) ^ m := by ring
        rw [hp1, hm1, hp1', hm1']
        ring
      have hE₁_deg : E₁.natDegree ≤ m - 1 := by
        have h := ih (m + 1) (by omega)
        simpa [E₁] using h
      have hE₀_deg : E₀.natDegree ≤ m - 2 := ih m (by omega)
      have ht1 : (2 * Polynomial.X * E₁).natDegree ≤ m := by
        by_cases hm0 : m = 0
        · subst hm0
          have hE1_0 : E₁ = 0 := by
            dsimp only [E₁]
            simp only [Nat.zero_add, pow_one]
            ring
          simp [hE1_0]
        · have h2X : (2 * Polynomial.X : Polynomial R).natDegree ≤ 1 :=
            le_trans Polynomial.natDegree_mul_le (by simp)
          exact le_trans Polynomial.natDegree_mul_le
            (le_trans (Nat.add_le_add h2X hE₁_deg) (by omega))
      have ht2 : ((Polynomial.X ^ 2 - 1 : Polynomial R) * E₀).natDegree ≤ m := by
        by_cases hm1 : m ≤ 1
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
          · have hE0_0 : E₀ = 0 := by
              dsimp only [E₀]
              simp only [pow_zero]
              ring
            simp [hE0_0]
          · have hE0_1 : E₀ = 0 := by
              dsimp only [E₀]
              simp only [pow_one]
              ring
            simp [hE0_1]
        · have hX2 : (Polynomial.X ^ 2 - 1 : Polynomial R).natDegree ≤ 2 :=
            le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
          exact le_trans Polynomial.natDegree_mul_le
            (le_trans (Nat.add_le_add hX2 hE₀_deg) (by omega))
      have ht3 : (2 * Polynomial.X ^ m : Polynomial R).natDegree ≤ m := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp
      rw [hrec]
      have hsub2 : m + 2 - 2 = m := by omega
      rw [hsub2]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht3)
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le ht1 ht2)

omit [CharZero R] in
private lemma X_sq_sub_one_pow_sub_X_pow_natDegree_le (j : ℕ) :
    ((Polynomial.X ^ 2 - 1 : Polynomial R) ^ j - Polynomial.X ^ (2 * j)).natDegree ≤
      2 * j - 2 := by
  induction j with
  | zero =>
    have h0 : ((Polynomial.X ^ 2 - 1 : Polynomial R) ^ 0 - Polynomial.X ^ (2 * 0)) = 0 := by
      simp
    rw [h0]
    simp
  | succ j ih =>
    set F : Polynomial R := (Polynomial.X ^ 2 - 1 : Polynomial R) ^ j - Polynomial.X ^ (2 * j)
    have hrec : (Polynomial.X ^ 2 - 1 : Polynomial R) ^ (j + 1) - Polynomial.X ^ (2 * (j + 1)) =
        (Polynomial.X ^ 2 - 1) * F - Polynomial.X ^ (2 * j) := by
      dsimp only [F]
      have hp : (Polynomial.X ^ 2 - 1 : Polynomial R) ^ (j + 1) =
          (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 1) ^ j := by ring
      have hx : (Polynomial.X : Polynomial R) ^ (2 * (j + 1)) =
          Polynomial.X ^ 2 * Polynomial.X ^ (2 * j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp, hx]
      ring
    have ht1 : ((Polynomial.X ^ 2 - 1 : Polynomial R) * F).natDegree ≤ 2 * j := by
      by_cases hj0 : j = 0
      · subst hj0
        have hF0 : F = 0 := by
          dsimp only [F]
          simp
        simp [hF0]
      · have hX2 : (Polynomial.X ^ 2 - 1 : Polynomial R).natDegree ≤ 2 :=
          le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
        exact le_trans Polynomial.natDegree_mul_le (le_trans (Nat.add_le_add hX2 ih) (by omega))
    have ht2 : (Polynomial.X ^ (2 * j) : Polynomial R).natDegree ≤ 2 * j :=
      Polynomial.natDegree_X_pow_le (2 * j)
    rw [hrec]
    have hsub : 2 * (j + 1) - 2 = 2 * j := by omega
    rw [hsub]
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le ht1 ht2)

omit [CharZero R] in
private lemma crossShiftOp_monomial_natDegree_le {d j : ℕ} (hjd : j + 1 ≤ d) :
    (2 * (Polynomial.X : Polynomial R) ^ (j + d) -
      (Polynomial.X + 1) ^ j * (Polynomial.X - 1) ^ d -
      (Polynomial.X - 1) ^ j * (Polynomial.X + 1) ^ d).natDegree ≤ 2 * d - 3 := by
  set t : ℕ := d - j
  have hdt : d = j + t := by omega
  set F : Polynomial R := (Polynomial.X ^ 2 - 1 : Polynomial R) ^ j - Polynomial.X ^ (2 * j)
  set E : Polynomial R :=
    (Polynomial.X + 1 : Polynomial R) ^ t + (Polynomial.X - 1 : Polynomial R) ^ t -
      2 * Polynomial.X ^ t
  have hF_deg : F.natDegree ≤ 2 * j - 2 := X_sq_sub_one_pow_sub_X_pow_natDegree_le j
  have hE_deg : E.natDegree ≤ t - 2 := even_shift_sum_sub_two_X_pow_natDegree_le t
  have hdecomp :
      2 * (Polynomial.X : Polynomial R) ^ (j + d) -
        (Polynomial.X + 1) ^ j * (Polynomial.X - 1) ^ d -
        (Polynomial.X - 1) ^ j * (Polynomial.X + 1) ^ d =
      -(Polynomial.X ^ (2 * j) * E + 2 * F * Polynomial.X ^ t + F * E) := by
    have h1 : (Polynomial.X + 1 : Polynomial R) ^ j * (Polynomial.X - 1) ^ d =
        (Polynomial.X ^ 2 - 1) ^ j * (Polynomial.X - 1) ^ t := by
      rw [hdt, pow_add]
      calc
        (Polynomial.X + 1 : Polynomial R) ^ j *
            ((Polynomial.X - 1) ^ j * (Polynomial.X - 1) ^ t)
          = ((Polynomial.X + 1) * (Polynomial.X - 1)) ^ j * (Polynomial.X - 1) ^ t := by
              rw [mul_pow]
              ring
        _ = (Polynomial.X ^ 2 - 1) ^ j * (Polynomial.X - 1) ^ t := by
              have hdiff : (Polynomial.X + 1 : Polynomial R) * (Polynomial.X - 1) =
                  Polynomial.X ^ 2 - 1 := by ring
              rw [hdiff]
    have h2 : (Polynomial.X - 1 : Polynomial R) ^ j * (Polynomial.X + 1) ^ d =
        (Polynomial.X ^ 2 - 1) ^ j * (Polynomial.X + 1) ^ t := by
      rw [hdt, pow_add]
      calc
        (Polynomial.X - 1 : Polynomial R) ^ j *
            ((Polynomial.X + 1) ^ j * (Polynomial.X + 1) ^ t)
          = ((Polynomial.X + 1) * (Polynomial.X - 1)) ^ j * (Polynomial.X + 1) ^ t := by
              rw [mul_pow]
              ring
        _ = (Polynomial.X ^ 2 - 1) ^ j * (Polynomial.X + 1) ^ t := by
              have hdiff : (Polynomial.X + 1 : Polynomial R) * (Polynomial.X - 1) =
                  Polynomial.X ^ 2 - 1 := by ring
              rw [hdiff]
    have h3 : (Polynomial.X ^ 2 - 1 : Polynomial R) ^ j = Polynomial.X ^ (2 * j) + F := by
      dsimp only [F]
      ring
    have h4 : (Polynomial.X + 1 : Polynomial R) ^ t + (Polynomial.X - 1 : Polynomial R) ^ t =
        2 * Polynomial.X ^ t + E := by
      dsimp only [E]
      ring
    have h5 : (Polynomial.X : Polynomial R) ^ (j + d) =
        Polynomial.X ^ (2 * j) * Polynomial.X ^ t := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, h2]
    calc
      2 * (Polynomial.X : Polynomial R) ^ (j + d) -
          (Polynomial.X ^ 2 - 1) ^ j * (Polynomial.X - 1) ^ t -
          (Polynomial.X ^ 2 - 1) ^ j * (Polynomial.X + 1) ^ t
        = 2 * (Polynomial.X ^ (2 * j) * Polynomial.X ^ t) -
            (Polynomial.X ^ 2 - 1) ^ j *
              ((Polynomial.X + 1) ^ t + (Polynomial.X - 1) ^ t) := by
            rw [h5]
            ring
      _ = 2 * (Polynomial.X ^ (2 * j) * Polynomial.X ^ t) -
            (Polynomial.X ^ (2 * j) + F) * (2 * Polynomial.X ^ t + E) := by
            rw [h3, h4]
      _ = -(Polynomial.X ^ (2 * j) * E + 2 * F * Polynomial.X ^ t + F * E) := by ring
  rw [hdecomp, Polynomial.natDegree_neg]
  have ht1 : (Polynomial.X ^ (2 * j) * E).natDegree ≤ 2 * d - 3 := by
    by_cases ht_le1 : t ≤ 1
    · have ht_eq1 : t = 1 := by omega
      have hE0 : E = 0 := by
        dsimp only [E]
        rw [ht_eq1]
        simp only [pow_one]
        ring
      simp [hE0]
    · have hX2j := Polynomial.natDegree_X_pow_le (R := R) (2 * j)
      exact le_trans Polynomial.natDegree_mul_le (le_trans (Nat.add_le_add hX2j hE_deg) (by omega))
  have ht2 : (2 * F * Polynomial.X ^ t).natDegree ≤ 2 * d - 3 := by
    by_cases hj0 : j = 0
    · have hF0 : F = 0 := by
        dsimp only [F]
        rw [hj0]
        simp
      simp [hF0]
    · have h2F : (2 * F).natDegree ≤ 2 * j - 2 :=
        le_trans Polynomial.natDegree_mul_le (by simp [hF_deg])
      have hXt := Polynomial.natDegree_X_pow_le (R := R) t
      exact le_trans Polynomial.natDegree_mul_le (le_trans (Nat.add_le_add h2F hXt) (by omega))
  have ht3 : (F * E).natDegree ≤ 2 * d - 3 :=
    le_trans Polynomial.natDegree_mul_le (le_trans (Nat.add_le_add hF_deg hE_deg) (by omega))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht3)
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ht1 ht2)

omit [CharZero R] in
private lemma crossShiftOp_natDegree_le {d : ℕ} {r : Polynomial R} (hr : r.natDegree ≤ d - 1) :
    (2 * r * Polynomial.X ^ d -
      r.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ d -
      r.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ d).natDegree ≤ 2 * d - 3 := by
  induction hd : r.natDegree using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    by_cases hr0 : r = 0
    · subst hr0
      simp
    · by_cases hm0 : m = 0
      · subst hm0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
        have hconst : (2 * Polynomial.C (r.coeff 0) * Polynomial.X ^ d -
            (Polynomial.C (r.coeff 0)).comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ d -
            (Polynomial.C (r.coeff 0)).comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ d) =
          Polynomial.C (r.coeff 0) *
            (2 * Polynomial.X ^ (0 + d) -
              (Polynomial.X + 1) ^ 0 * (Polynomial.X - 1) ^ d -
              (Polynomial.X - 1) ^ 0 * (Polynomial.X + 1) ^ d) := by
          simp only [Polynomial.C_comp, zero_add, pow_zero, one_mul]
          ring
        rw [hconst]
        by_cases hd0 : d = 0
        · subst hd0
          have h0 : Polynomial.C (r.coeff 0) *
              (2 * (Polynomial.X : Polynomial R) ^ (0 + 0) -
                (Polynomial.X + 1) ^ 0 * (Polynomial.X - 1) ^ 0 -
                (Polynomial.X - 1) ^ 0 * (Polynomial.X + 1) ^ 0) = 0 := by
            simp only [pow_zero]
            ring
          rw [h0]
          simp
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
            (crossShiftOp_monomial_natDegree_le (by omega))
      · have hdecomp : r = r.eraseLead +
            Polynomial.C r.leadingCoeff * Polynomial.X ^ m := by
          rw [← hd]
          exact (Polynomial.eraseLead_add_C_mul_X_pow r).symm
        have hel_deg_lt : r.eraseLead.natDegree < m ∨ r.eraseLead = 0 := by
          rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero r with hlt | h0
          · exact Or.inl (by omega)
          · exact Or.inr h0
        have hih_el :
            (2 * r.eraseLead * Polynomial.X ^ d -
              r.eraseLead.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ d -
              r.eraseLead.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ d).natDegree ≤
                2 * d - 3 := by
          rcases hel_deg_lt with hlt | h0
          · exact ih r.eraseLead.natDegree hlt (by omega) rfl
          · rw [h0]
            simp
        have hlead_term :
            (2 * (Polynomial.C r.leadingCoeff * Polynomial.X ^ m) * Polynomial.X ^ d -
              (Polynomial.C r.leadingCoeff * Polynomial.X ^ m).comp (Polynomial.X + 1) *
                (Polynomial.X - 1) ^ d -
              (Polynomial.C r.leadingCoeff * Polynomial.X ^ m).comp (Polynomial.X - 1) *
                (Polynomial.X + 1) ^ d) =
            Polynomial.C r.leadingCoeff *
              (2 * Polynomial.X ^ (m + d) -
                (Polynomial.X + 1) ^ m * (Polynomial.X - 1) ^ d -
                (Polynomial.X - 1) ^ m * (Polynomial.X + 1) ^ d) := by
          simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
          rw [pow_add]
          ring
        have hsplit : (2 * r * Polynomial.X ^ d -
            r.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ d -
            r.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ d) =
          (2 * r.eraseLead * Polynomial.X ^ d -
            r.eraseLead.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ d -
            r.eraseLead.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ d) +
          (2 * (Polynomial.C r.leadingCoeff * Polynomial.X ^ m) * Polynomial.X ^ d -
            (Polynomial.C r.leadingCoeff * Polynomial.X ^ m).comp (Polynomial.X + 1) *
              (Polynomial.X - 1) ^ d -
            (Polynomial.C r.leadingCoeff * Polynomial.X ^ m).comp (Polynomial.X - 1) *
              (Polynomial.X + 1) ^ d) := by
          conv_lhs => rw [hdecomp]
          simp only [Polynomial.add_comp]
          ring
        rw [hsplit]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hih_el ?_)
        rw [hlead_term]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (crossShiftOp_monomial_natDegree_le (by omega))

omit [CharZero R] in
private lemma poly_sq_sub_shift_mul_natDegree_le {m : ℕ} {r : Polynomial R} (hr : r.natDegree ≤ m) :
    (r ^ 2 - r.comp (Polynomial.X + 1) * r.comp (Polynomial.X - 1)).natDegree ≤ 2 * m - 2 := by
  induction m generalizing r with
  | zero =>
    have hr0 : r.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero, Polynomial.degree_le_zero_iff] at hr0
    rw [hr0]
    simp only [Polynomial.C_comp]
    have h0 : Polynomial.C (r.coeff 0) ^ 2 -
        Polynomial.C (r.coeff 0) * Polynomial.C (r.coeff 0) = 0 := by ring
    rw [h0]
    simp
  | succ m ihm =>
    by_cases hr0 : r = 0
    · simp [hr0]
    · set b : R := r.leadingCoeff
      set s : Polynomial R := r.eraseLead
      have hr_decomp : r = s + Polynomial.C b * Polynomial.X ^ r.natDegree := by
        simp [s, b]
      have hs_deg : s.natDegree ≤ m := by
        rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero r with hlt | h0
        · dsimp only [s]; omega
        · simp [s, h0]
      have hsplit : r ^ 2 - r.comp (Polynomial.X + 1) * r.comp (Polynomial.X - 1) =
          (s ^ 2 - s.comp (Polynomial.X + 1) * s.comp (Polynomial.X - 1)) +
          Polynomial.C b *
            (2 * s * Polynomial.X ^ r.natDegree -
              s.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ r.natDegree -
              s.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ r.natDegree) +
          Polynomial.C (b ^ 2) *
            (Polynomial.X ^ (2 * r.natDegree) -
              (Polynomial.X ^ 2 - 1) ^ r.natDegree) := by
        conv_lhs => rw [hr_decomp]
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, map_pow]
        have hdiff_pow : (Polynomial.X + 1 : Polynomial R) ^ r.natDegree *
            (Polynomial.X - 1 : Polynomial R) ^ r.natDegree =
            (Polynomial.X ^ 2 - 1 : Polynomial R) ^ r.natDegree := by
          rw [← mul_pow]
          have hdiff : (Polynomial.X + 1 : Polynomial R) * (Polynomial.X - 1) =
              Polynomial.X ^ 2 - 1 := by ring
          rw [hdiff]
        have h2pow : ((Polynomial.X : Polynomial R) ^ r.natDegree) ^ 2 =
            Polynomial.X ^ (2 * r.natDegree) := by
          rw [← pow_mul]
          congr 1
          omega
        calc
          (s + Polynomial.C b * Polynomial.X ^ r.natDegree) ^ 2 -
              (s.comp (Polynomial.X + 1) + Polynomial.C b * (Polynomial.X + 1) ^ r.natDegree) *
              (s.comp (Polynomial.X - 1) + Polynomial.C b * (Polynomial.X - 1) ^ r.natDegree)
            = (s ^ 2 - s.comp (Polynomial.X + 1) * s.comp (Polynomial.X - 1)) +
              Polynomial.C b *
                (2 * s * Polynomial.X ^ r.natDegree -
                  s.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ r.natDegree -
                  s.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ r.natDegree) +
              (Polynomial.C b) ^ 2 *
                (((Polynomial.X : Polynomial R) ^ r.natDegree) ^ 2 -
                  (Polynomial.X + 1) ^ r.natDegree * (Polynomial.X - 1) ^ r.natDegree) := by ring
          _ = _ := by rw [hdiff_pow, h2pow]
      have ht1 : (s ^ 2 - s.comp (Polynomial.X + 1) * s.comp (Polynomial.X - 1)).natDegree ≤
          2 * m :=
        le_trans (ihm hs_deg) (by omega)
      have ht2 : (Polynomial.C b *
          (2 * s * Polynomial.X ^ r.natDegree -
            s.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ r.natDegree -
            s.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ r.natDegree)).natDegree ≤ 2 * m := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        by_cases hrd0 : r.natDegree = 0
        · rw [hrd0]
          simp only [pow_zero, mul_one]
          have hzero : 2 * s - s.comp (Polynomial.X + 1) - s.comp (Polynomial.X - 1) = 0 := by
            have hs0 : s.natDegree = 0 :=
              le_antisymm
                (le_trans (Polynomial.eraseLead_natDegree_le r) (by omega)) (Nat.zero_le _)
            rw [Polynomial.eq_C_of_natDegree_eq_zero hs0]
            simp only [Polynomial.C_comp]
            ring
          rw [hzero]
          simp
        · have hs_le_rd : s.natDegree ≤ r.natDegree - 1 := by
            rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero r with hlt | h0
            · dsimp only [s]; omega
            · simp [s, h0]
          exact le_trans (crossShiftOp_natDegree_le hs_le_rd) (by omega)
      have ht3 : (Polynomial.C (b ^ 2) *
          (Polynomial.X ^ (2 * r.natDegree) -
            (Polynomial.X ^ 2 - 1) ^ r.natDegree)).natDegree ≤ 2 * m := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        have hneg : (Polynomial.X ^ (2 * r.natDegree) -
            (Polynomial.X ^ 2 - 1 : Polynomial R) ^ r.natDegree) =
            -((Polynomial.X ^ 2 - 1 : Polynomial R) ^ r.natDegree -
              Polynomial.X ^ (2 * r.natDegree)) := by ring
        rw [hneg, Polynomial.natDegree_neg]
        exact le_trans (X_sq_sub_one_pow_sub_X_pow_natDegree_le r.natDegree) (by omega)
      rw [hsplit]
      have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [hsub]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht3)
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ht1 ht2)

private lemma X_pow_two_d_sub_X_sq_sub_one_pow_spec {d : ℕ} (hd : 1 ≤ d) :
    ((Polynomial.X : Polynomial R) ^ (2 * d) - (Polynomial.X ^ 2 - 1) ^ d) ≠ 0 ∧
      ((Polynomial.X : Polynomial R) ^ (2 * d) - (Polynomial.X ^ 2 - 1) ^ d).natDegree =
        2 * d - 2 ∧
      ((Polynomial.X : Polynomial R) ^ (2 * d) - (Polynomial.X ^ 2 - 1) ^ d).leadingCoeff =
        (d : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    have h1 : ((Polynomial.X : Polynomial R) ^ (2 * (0 + 1)) - (Polynomial.X ^ 2 - 1) ^ (0 + 1)) =
        1 := by ring
    rw [h1]
    simp
  | succ k ih =>
    obtain ⟨hne_k, hdeg_k, hlc_k⟩ := ih (by omega)
    set Dk : Polynomial R :=
      (Polynomial.X : Polynomial R) ^ (2 * (k + 1)) - (Polynomial.X ^ 2 - 1) ^ (k + 1)
    set Mk : Polynomial R := (Polynomial.X ^ 2 - 1 : Polynomial R) ^ (k + 1)
    have hsplit : (Polynomial.X : Polynomial R) ^ (2 * (k + 1 + 1)) -
        (Polynomial.X ^ 2 - 1) ^ (k + 1 + 1) =
        Polynomial.X ^ 2 * Dk + Mk := by
      dsimp only [Dk, Mk]
      have hp1 : (Polynomial.X : Polynomial R) ^ (2 * (k + 1 + 1)) =
          Polynomial.X ^ 2 * Polynomial.X ^ (2 * (k + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (Polynomial.X ^ 2 - 1 : Polynomial R) ^ (k + 1 + 1) =
          (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 1) ^ (k + 1) := by ring
      rw [hp1, hp2]
      ring
    have hX2m1_monic : (Polynomial.X ^ 2 - 1 : Polynomial R).Monic := by
      have h1 : (Polynomial.X ^ 2 - 1 : Polynomial R) = Polynomial.X ^ 2 - Polynomial.C 1 := by
        simp
      rw [h1]
      exact Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hMk_monic : Mk.Monic := hX2m1_monic.pow (k + 1)
    have hX2m1_deg : (Polynomial.X ^ 2 - 1 : Polynomial R).natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 - 1 : Polynomial R) = Polynomial.X ^ 2 - Polynomial.C 1 := by
        simp
      rw [h1, Polynomial.natDegree_X_pow_sub_C]
    have hMk_deg : Mk.natDegree = 2 * k + 2 := by
      dsimp only [Mk]
      rw [hX2m1_monic.natDegree_pow, hX2m1_deg]
      omega
    have hMk_coeff : Mk.coeff (2 * k + 2) = 1 := by
      rw [← hMk_deg]
      exact hMk_monic.leadingCoeff
    have hdeg_k' : Dk.natDegree = 2 * k := by omega
    have hDk_coeff : Dk.coeff (2 * k) = ((k + 1 : ℕ) : R) := by
      rw [← hdeg_k', Polynomial.coeff_natDegree, hlc_k]
    have hX2dk_deg : (Polynomial.X ^ 2 * Dk).natDegree ≤ 2 * k + 2 := by
      rw [Polynomial.natDegree_X_pow_mul (n := 2) hne_k, hdeg_k]
      omega
    have hsum_deg_le : (Polynomial.X ^ 2 * Dk + Mk).natDegree ≤ 2 * k + 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hX2dk_deg hMk_deg.le)
    have hcoeff_top :
        (Polynomial.X ^ 2 * Dk + Mk).coeff (2 * k + 2) = ((k + 1 + 1 : ℕ) : R) := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul, hDk_coeff, hMk_coeff]
      push_cast
      ring
    have htop_ne : ((k + 1 + 1 : ℕ) : R) ≠ 0 :=
      (Nat.cast_ne_zero (R := R)).mpr (by omega)
    have hne_succ : Polynomial.X ^ 2 * Dk + Mk ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcoeff_top
      exact htop_ne hcoeff_top.symm
    have hdeg_succ : (Polynomial.X ^ 2 * Dk + Mk).natDegree = 2 * k + 2 := by
      refine le_antisymm hsum_deg_le ?_
      exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact htop_ne)
    rw [hsplit]
    refine ⟨hne_succ, ?_, ?_⟩
    · rw [hdeg_succ]
      omega
    · rw [Polynomial.leadingCoeff, hdeg_succ, hcoeff_top]

/-- **Lemma 4.4**: for any polynomial
$f(X) \in R[X]$ of degree $d$ and leading coefficient $a_d$,
$f(X)^2 - f(X + 1) f(X - 1) = 0$ when $d = 0$, and when $d \ge 1$ it is nonzero of degree
$2d - 2$ with exact leading coefficient $d a_d^2$. -/
theorem poly_sq_sub_shift_mul (f : Polynomial R) :
    (f.natDegree = 0 →
      f ^ 2 - f.comp (Polynomial.X + 1) * f.comp (Polynomial.X - 1) = 0) ∧
    (1 ≤ f.natDegree →
      (f ^ 2 - f.comp (Polynomial.X + 1) * f.comp (Polynomial.X - 1)) ≠ 0 ∧
        (f ^ 2 - f.comp (Polynomial.X + 1) * f.comp (Polynomial.X - 1)).natDegree =
          2 * f.natDegree - 2 ∧
        (f ^ 2 - f.comp (Polynomial.X + 1) * f.comp (Polynomial.X - 1)).leadingCoeff =
          (f.natDegree : R) * f.leadingCoeff ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro hd0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    simp only [Polynomial.C_comp]
    ring
  · intro hd1
    set d : ℕ := f.natDegree
    set a : R := f.leadingCoeff
    set r : Polynomial R := f.eraseLead
    have hf_ne : f ≠ 0 := by
      intro h0
      simp [d, h0] at hd1
    have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hf_decomp : f = r + Polynomial.C a * Polynomial.X ^ d := by
      simp [r, a, d]
    have hr_deg : r.natDegree ≤ d - 1 := by
      rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero f with hlt | h0
      · dsimp only [r]; omega
      · simp [r, h0]
    set mainTerm : Polynomial R :=
      Polynomial.C (a ^ 2) * (Polynomial.X ^ (2 * d) - (Polynomial.X ^ 2 - 1) ^ d)
    set remTerm : Polynomial R :=
      (r ^ 2 - r.comp (Polynomial.X + 1) * r.comp (Polynomial.X - 1)) +
        Polynomial.C a *
          (2 * r * Polynomial.X ^ d -
            r.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ d -
            r.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ d)
    have hsplit : f ^ 2 - f.comp (Polynomial.X + 1) * f.comp (Polynomial.X - 1) =
        mainTerm + remTerm := by
      dsimp only [mainTerm, remTerm]
      conv_lhs => rw [hf_decomp]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_pow]
      have hdiff_pow : (Polynomial.X + 1 : Polynomial R) ^ d *
          (Polynomial.X - 1 : Polynomial R) ^ d =
          (Polynomial.X ^ 2 - 1 : Polynomial R) ^ d := by
        rw [← mul_pow]
        have hdiff : (Polynomial.X + 1 : Polynomial R) * (Polynomial.X - 1) =
            Polynomial.X ^ 2 - 1 := by ring
        rw [hdiff]
      have h2pow : ((Polynomial.X : Polynomial R) ^ d) ^ 2 = Polynomial.X ^ (2 * d) := by
        rw [← pow_mul]
        congr 1
        omega
      calc
        (r + Polynomial.C a * Polynomial.X ^ d) ^ 2 -
            (r.comp (Polynomial.X + 1) + Polynomial.C a * (Polynomial.X + 1) ^ d) *
            (r.comp (Polynomial.X - 1) + Polynomial.C a * (Polynomial.X - 1) ^ d)
          = (r ^ 2 - r.comp (Polynomial.X + 1) * r.comp (Polynomial.X - 1)) +
            Polynomial.C a *
              (2 * r * Polynomial.X ^ d -
                r.comp (Polynomial.X + 1) * (Polynomial.X - 1) ^ d -
                r.comp (Polynomial.X - 1) * (Polynomial.X + 1) ^ d) +
            (Polynomial.C a) ^ 2 *
              (((Polynomial.X : Polynomial R) ^ d) ^ 2 -
                (Polynomial.X + 1) ^ d * (Polynomial.X - 1) ^ d) := by ring
        _ = _ := by rw [hdiff_pow, h2pow]; ring
    obtain ⟨hxd_ne, hxd_deg, hxd_lc⟩ := X_pow_two_d_sub_X_sq_sub_one_pow_spec (R := R) hd1
    have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
    have hmain_deg : mainTerm.natDegree = 2 * d - 2 := by
      dsimp only [mainTerm]
      rw [Polynomial.natDegree_C_mul ha2_ne, hxd_deg]
    have hmain_lc : mainTerm.leadingCoeff = (d : R) * a ^ 2 := by
      dsimp only [mainTerm]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hxd_lc, mul_comm]
    have hrem_deg : remTerm.natDegree ≤ 2 * d - 3 := by
      dsimp only [remTerm]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (poly_sq_sub_shift_mul_natDegree_le hr_deg) (by omega)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (crossShiftOp_natDegree_le hr_deg)
    have hd_ne : (d : R) ≠ 0 := (Nat.cast_ne_zero (R := R)).mpr (by omega)
    have hlc_prod_ne : (d : R) * a ^ 2 ≠ 0 := mul_ne_zero hd_ne ha2_ne
    have hrem_coeff0 : remTerm.coeff (2 * d - 2) = 0 := by
      by_cases hd2 : 2 ≤ d
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · have hd_eq1 : d = 1 := by omega
        have hr0 : r.natDegree = 0 := by omega
        rw [hd_eq1]
        dsimp only [remTerm]
        rw [hd_eq1, Polynomial.eq_C_of_natDegree_eq_zero hr0]
        simp only [pow_one, Polynomial.C_comp]
        ring_nf
        simp
    have hcoeff_top : (mainTerm + remTerm).coeff (2 * d - 2) = (d : R) * a ^ 2 := by
      rw [Polynomial.coeff_add, hrem_coeff0, add_zero, ← hmain_deg,
        Polynomial.coeff_natDegree, hmain_lc]
    have htot_deg_le : (mainTerm + remTerm).natDegree ≤ 2 * d - 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hmain_deg.le (by omega))
    have htot_ne : mainTerm + remTerm ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcoeff_top
      exact hlc_prod_ne hcoeff_top.symm
    have htot_deg : (mainTerm + remTerm).natDegree = 2 * d - 2 :=
      le_antisymm htot_deg_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact hlc_prod_ne))
    rw [hsplit]
    refine ⟨htot_ne, htot_deg, ?_⟩
    rw [Polynomial.leadingCoeff, htot_deg, hcoeff_top]

/-- Counterexample to the leading coefficient $2 d a_d^2$ stated in Lemma 4.4 of
Stumpenhusen (`arXiv:2607.14961`): for $f(X) = X \in \mathbb{Q}[X]$ ($d = 1$, $a_1 = 1$),
$f(X)^2 - f(X + 1) f(X - 1) = X^2 - (X + 1)(X - 1) = 1$, whose leading coefficient is
$d a_1^2 = 1 \ne 2 = 2 d a_1^2$. -/
theorem errata_lemma_4_4_counterexample :
    let f : Polynomial ℚ := Polynomial.X
    f.natDegree = 1 ∧
      f.leadingCoeff = 1 ∧
      (f ^ 2 - f.comp (Polynomial.X + 1) * f.comp (Polynomial.X - 1)) = 1 ∧
      (f ^ 2 - f.comp (Polynomial.X + 1) * f.comp (Polynomial.X - 1)).leadingCoeff = 1 ∧
      (f ^ 2 - f.comp (Polynomial.X + 1) * f.comp (Polynomial.X - 1)).leadingCoeff ≠
        2 * (f.natDegree : ℚ) * f.leadingCoeff ^ 2 := by
  dsimp only
  have hpoly : (Polynomial.X : Polynomial ℚ) ^ 2 -
      (Polynomial.X : Polynomial ℚ).comp (Polynomial.X + 1) *
      (Polynomial.X : Polynomial ℚ).comp (Polynomial.X - 1) = 1 := by
    simp only [Polynomial.X_comp]
    ring
  refine ⟨Polynomial.natDegree_X, Polynomial.leadingCoeff_X, hpoly, ?_, ?_⟩
  · rw [hpoly, Polynomial.leadingCoeff_one]
  · rw [hpoly, Polynomial.leadingCoeff_one, Polynomial.natDegree_X, Polynomial.leadingCoeff_X]
    norm_num

end SkewPolyLemma

/-! ### Theorem 2.2: Skew log-concavity of D'Arcais polynomials -/

section SkewLogConcavity

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

omit [Archimedean R] in
/-- **Theorem 2.2(b)**: for the Dirichlet identity
$g = e = 1$, both $A_n^e(X)$ and $P_n^e(X)$ are skewly log-concave at every $k \in \mathbb{N}$
and every $n \ge k + 1$. -/
theorem skewLogConcavity_part_b (k n : ℕ) (hn : k + 1 ≤ n) :
    IsSkewLogConcaveAt (dArcaisRenormPoly (1 : ArithmeticFunction R)) k n ∧
      IsSkewLogConcaveAt (dArcaisPoly (1 : ArithmeticFunction R)) k n := by
  have hg1 : IsNormalised (1 : ArithmeticFunction R) := isNormalised_one
  have hg0 : ∀ m ≥ 2, (1 : ArithmeticFunction R) m = 0 := by
    intro m hm
    rw [ArithmeticFunction.one_apply]
    exact ite_eq_right_iff.mpr (fun h ↦ by omega)
  have hren : IsSkewLogConcaveAt (dArcaisRenormPoly (1 : ArithmeticFunction R)) k n := by
    rw [isSkewLogConcaveAt_iff]
    simp only [← dArcaisRenormCoeff_def]
    refine ⟨hn, ?_⟩
    rw [dArcaisRenormCoeff_sub_eq_of_eq_zero hg1 hg0 (by omega : k ≤ n - 1),
      dArcaisRenormCoeff_sub_eq_of_eq_zero hg1 hg0 (by omega : k ≤ n + 1),
      dArcaisRenormCoeff_sub_eq_of_eq_zero hg1 hg0 (by omega : k ≤ n)]
    split_ifs <;> norm_num
  refine ⟨hren, isSkewLogConcaveAt_dArcaisPoly_of_renorm ?_ hren⟩
  rw [dArcaisRenormCoeff_sub_eq_of_eq_zero hg1 hg0 (by omega : k ≤ n - 1),
    dArcaisRenormCoeff_sub_eq_of_eq_zero hg1 hg0 (by omega : k ≤ n + 1)]
  split_ifs <;> norm_num

/-- **Theorem 2.2(a)**: if $g$ is normalised and non-negative and
there exists $\kappa \ge 2$ such that $g(\kappa) \ne 0$ and $g(m) = 0$ for $2 \le m \le \kappa - 1$,
then for every $k \in \mathbb{N}$ there exists $n_0 \in \mathbb{N}$ such that both $A_n^g(X)$ and
$P_n^g(X)$ are skewly log-concave at $k$ for all $n \ge n_0$. -/
theorem skewLogConcavity_part_a_sharp {g : ArithmeticFunction R} (hg : IsNormalised g)
    (hnonneg : ∀ m, 0 ≤ g m) {κ : ℕ} (hκ : 2 ≤ κ) (hgκ : g κ ≠ 0)
    (hg_zero : ∀ m, 2 ≤ m → m ≤ κ - 1 → g m = 0) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      IsSkewLogConcaveAt (dArcaisRenormPoly g) k n ∧
        IsSkewLogConcaveAt (dArcaisPoly g) k n := by
  obtain ⟨c, _, hc_lc_nonneg, _, hc_eval⟩ :=
    exists_poly_dArcaisRenormCoeff_of_nonneg hg hnonneg hκ hgκ hg_zero k
  set Q : Polynomial R := c ^ 2 - c.comp (Polynomial.X + 1) * c.comp (Polynomial.X - 1)
  have hQ_eval_nonneg : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ Q.eval (n : R) := by
    by_cases hdeg0 : c.natDegree = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      dsimp only [Q]
      rw [(poly_sq_sub_shift_mul c).1 hdeg0, Polynomial.eval_zero]
    · obtain ⟨_, _, hQ_lc⟩ := (poly_sq_sub_shift_mul c).2 (by omega)
      have hc_ne : c ≠ 0 := by
        intro h0
        simp [h0] at hdeg0
      have hc_lc_pos : 0 < c.leadingCoeff :=
        lt_of_le_of_ne hc_lc_nonneg (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hc_ne))
      have hdeg_pos : (0 : R) < (c.natDegree : R) := Nat.cast_pos.mpr (by omega)
      have hQ_lc_pos : 0 < Q.leadingCoeff := by
        dsimp only [Q]
        rw [hQ_lc]
        exact mul_pos hdeg_pos (sq_pos_of_pos hc_lc_pos)
      obtain ⟨N, hN⟩ := eventually_eval_pos_of_leadingCoeff_pos hQ_lc_pos
      exact ⟨N, fun n hn ↦ (hN n hn).le⟩
  obtain ⟨N, hN⟩ := hQ_eval_nonneg
  refine ⟨max (k + 1) N, fun n hn ↦ ?_⟩
  have hnk1 : k + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  have hev := hN n hnN
  have hcast_up : ((n + 1 : ℕ) : R) = (n : R) + 1 := by push_cast; ring
  have hcast_dn : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
    have hnat : (n - 1) + 1 = n := by omega
    have hcast : (((n - 1) + 1 : ℕ) : R) = (n : R) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  dsimp only [Q] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hev
  rw [← hcast_up, ← hcast_dn, ← hc_eval n (by omega), ← hc_eval (n + 1) (by omega),
    ← hc_eval (n - 1) (by omega)] at hev
  simp only [dArcaisRenormCoeff_def] at hev
  have hren : IsSkewLogConcaveAt (dArcaisRenormPoly g) k n := by
    rw [isSkewLogConcaveAt_iff]
    refine ⟨hnk1, ?_⟩
    linarith
  refine ⟨hren, isSkewLogConcaveAt_dArcaisPoly_of_renorm ?_ hren⟩
  exact mul_nonneg (dArcaisRenormCoeff_nonneg hnonneg _ _) (dArcaisRenormCoeff_nonneg hnonneg _ _)

/-- **Theorem 2.2 (unified non-negative case)**: for *every* normalised non-negative arithmetic
function $g : \mathbb{N} \to R$ (whether $g = e$ or $g$ has a smallest index $\kappa \ge 2$ with
$g(\kappa) \ne 0$) and every $k \in \mathbb{N}$, there exists $n_0 \in \mathbb{N}$ such that both
$A_n^g(X)$ and $P_n^g(X)$ are skewly log-concave at $k$ for all $n \ge n_0$. -/
theorem skewLogConcavity_all_nonneg {g : ArithmeticFunction R} (hg : IsNormalised g)
    (hnonneg : ∀ m, 0 ≤ g m) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      IsSkewLogConcaveAt (dArcaisRenormPoly g) k n ∧
        IsSkewLogConcaveAt (dArcaisPoly g) k n := by
  by_cases hall0 : ∀ m ≥ 2, g m = 0
  · have hgeq1 : g = (1 : ArithmeticFunction R) := by
      ext m
      rcases m with _ | _ | m
      · simp
      · rw [isNormalised_iff] at hg
        simp [hg]
      · simp [hall0 (m + 2) (by omega)]
    rw [hgeq1]
    exact ⟨k + 1, fun n hn ↦ skewLogConcavity_part_b k n hn⟩
  · classical
    let P : ℕ → Prop := fun m ↦ 2 ≤ m ∧ g m ≠ 0
    have hex : ∃ m, P m := by
      obtain ⟨m, hm⟩ := not_forall.mp hall0
      obtain ⟨hm2, hgm⟩ := Classical.not_imp.mp hm
      exact ⟨m, hm2, hgm⟩
    set κ : ℕ := Nat.find hex
    have hκ_spec : 2 ≤ κ ∧ g κ ≠ 0 := Nat.find_spec hex
    have hκ_min : ∀ m, 2 ≤ m → m ≤ κ - 1 → g m = 0 := by
      intro m hm2 hm_lt
      by_contra hgm
      have hle : κ ≤ m := Nat.find_min' hex ⟨hm2, hgm⟩
      omega
    exact skewLogConcavity_part_a_sharp hg hnonneg hκ_spec.1 hκ_spec.2 hκ_min k

/-- Literal statement of Theorem 2.2(a) for $\mathbb{N}$-valued
normalised arithmetic functions $g : \mathbb{N} \to \mathbb{N}$ satisfying the paper's condition
$\exists \kappa \in \mathbb{N},\; g(\kappa) \ne 0 \land \forall 2 \le m \le \kappa,\; g(m) = 0$. -/
theorem skewLogConcavity_part_a {g : ArithmeticFunction ℕ} (hg : IsNormalised g)
    (_hκ : ∃ κ : ℕ, g κ ≠ 0 ∧ ∀ m, 2 ≤ m → m ≤ κ → g m = 0) (k : ℕ) :
    let gR : ArithmeticFunction R := ⟨fun n ↦ (g n : R), by simp⟩
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      IsSkewLogConcaveAt (dArcaisRenormPoly gR) k n ∧
        IsSkewLogConcaveAt (dArcaisPoly gR) k n := by
  intro gR
  have hgR : IsNormalised gR := by
    rw [isNormalised_iff] at hg ⊢
    simp [gR, hg]
  have hnonneg : ∀ m, 0 ≤ gR m := by
    intro m
    simp [gR]
  exact skewLogConcavity_all_nonneg hgR hnonneg k

end SkewLogConcavity

end Papers.arxiv_2607_14961

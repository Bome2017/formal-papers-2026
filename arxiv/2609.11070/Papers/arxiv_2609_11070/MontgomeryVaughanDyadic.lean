module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2609_11070.Defs

import Mathlib.Algebra.Field.GeomSum
import Papers.arxiv_2609_11070.MontgomeryVaughanPartition

/-!
# Dyadic Bilinear Estimate for the Montgomery–Vaughan Partition

Dyadic prime-interval bilinear exponential sum bound derived from the Whitney binary-tree
partition and Fejér-smoothed Cauchy–Schwarz level bounds (`MontgomeryVaughanPartition`) under
standard Lean axioms for Nicolas Robles, *Effective estimates for exponential sums with
multiplicative coefficients* (`arXiv:2609.11070`):

- Base-rectangle estimate (`whitney_base_bound`), refinement-level aggregation
  (`whitney_long_levels_bound`), and Brun–Titchmarsh / short-step residual cell bound
  (`whitney_rem_bound`).
- Combined dyadic prime-block bound `exists_dyadic_prime_div_le` for rational phases $a / q$.

## Main declarations

- `Papers.«arxiv-2609.11070».exists_dyadic_prime_div_le`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{prop:MV}`, `\label{eq:MV-input}` (dyadic Whitney level aggregation and residual cell
  estimates at rational phases): `exists_dyadic_prime_div_le`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-! ### Algebraic and geometric-series helpers -/

private lemma sqrt_add_le_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb]⟩

private lemma sqrt_add4_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a + b + c + d) ≤
      Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  have h1 := sqrt_add_le_sqrt_add (a := a + b + c) (b := d) (by linarith) hd
  have h2 := sqrt_add_le_sqrt_add (a := a + b) (b := c) (by linarith) hc
  have h3 := sqrt_add_le_sqrt_add ha hb
  linarith

private lemma nat_succ_cube_le_sixteen_pow_two : ∀ k : ℕ, (k + 1) ^ 3 ≤ 16 * 2 ^ k := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 4 with hk4 | hk4
    · interval_cases k <;> norm_num
    · have hpow : 16 * 2 ^ (k + 1) = 2 * (16 * 2 ^ k) := by rw [pow_succ']; ring
      have hk_sq : 16 ≤ k ^ 2 := by nlinarith
      have hcube : (k + 1 + 1) ^ 3 ≤ 2 * (k + 1) ^ 3 := by nlinarith
      omega

private lemma succ_mul_sqrt_succ_le_four_sqrt_pow (k : ℕ) :
    ((k + 1 : ℝ)) * Real.sqrt ((k + 1 : ℝ)) ≤ 4 * Real.sqrt ((2 ^ k : ℝ)) := by
  have hsq : (((k + 1 : ℝ)) * Real.sqrt ((k + 1 : ℝ))) ^ 2 ≤
      (4 * Real.sqrt ((2 ^ k : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hnat : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 16 * ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast nat_succ_cube_le_sixteen_pow_two k
    push_cast at hnat ⊢
    nlinarith
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq

private lemma sum_Icc_half_pow_le (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ j ≤ 1 := by
  have hgeo := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (J + 1)
  have h0 : Finset.range (J + 1) = insert 0 (Finset.Icc 1 J) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (J + 1) := by positivity
  have hrhs : ((1 / 2 : ℝ) ^ (J + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (J + 1) := by ring
  rw [h0, Finset.sum_insert (by simp), pow_zero, hrhs] at hgeo
  linarith

private lemma sum_Icc_inv_sqrt_two_pow_le (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1 / Real.sqrt 2) ^ j ≤ 3 := by
  have hsqrt2_gt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h1 : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt2_gt
  have hgeo := geom_sum_eq h1.ne (J + 1)
  have hle : ∑ j ∈ Finset.range (J + 1), (1 / Real.sqrt 2) ^ j ≤ 1 / (1 - 1 / Real.sqrt 2) := by
    rw [hgeo, ← neg_div_neg_eq, neg_sub, neg_sub]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr h1).le
    have : 0 ≤ (1 / Real.sqrt 2) ^ (J + 1) := by positivity
    linarith
  have h0 : Finset.range (J + 1) = insert 0 (Finset.Icc 1 J) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h0, Finset.sum_insert (by simp), pow_zero] at hle
  have hbound : 1 / (1 - 1 / Real.sqrt 2) - 1 ≤ 3 := by
    have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hinv : 1 / (1 - 1 / Real.sqrt 2) - 1 = 1 / (Real.sqrt 2 - 1) := by
      field_simp [(by linarith : Real.sqrt 2 ≠ 0), (by linarith : Real.sqrt 2 - 1 ≠ 0)]
      ring
    have hden : (1 / 3 : ℝ) ≤ Real.sqrt 2 - 1 := by
      have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
      linarith
    rw [hinv, div_le_iff₀ (by linarith)]
    linarith
  linarith

private lemma log_two_mul_pow_two_le (k : ℕ) :
    Real.log (2 * ((2 ^ k : ℕ) : ℝ)) ≤ (k + 1 : ℝ) := by
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  have heq : (2 * ((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ (k + 1) := by push_cast; rw [pow_succ']
  rw [heq, Real.log_pow]
  push_cast
  nlinarith

/-! ### Base-rectangle and refinement-level bounds -/

private lemma whitney_base_bound {A : ℝ} {f : ℕ → ℂ} {k q t : ℕ} {a : ℤ}
    (hf : IsMontgomeryVaughanClass A f) (hk : 4 ≤ k) (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hkt : 2 ^ k ≤ t) :
    ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
        ∑ n ∈ Finset.Ioc 0 (t / (2 * 2 ^ k)),
          f p * (Real.log (p : ℝ) : ℂ) *
            (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖ ≤
      2 ^ 16 * A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
        (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
        Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by
  have hA_nn : 0 ≤ A := hf.pos.le
  rcases Nat.eq_zero_or_pos (t / (2 * 2 ^ k)) with hY0 | hY_pos
  · rw [hY0]
    simp only [Finset.Ioc_self, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    have hlog_nn0 : 0 ≤ Real.log (2 + 2 * (t : ℝ) / (q : ℝ)) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 2 * (t : ℝ) / (q : ℝ) by positivity])
    positivity
  · set P : ℕ := 2 ^ k
    set Y : ℕ := t / (2 * 2 ^ k)
    have hP16 : 16 ≤ P := by
      have : (2 ^ 4 : ℕ) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk
      omega
    have hP1R : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
    have hP_pos : (0 : ℝ) < P := zero_lt_one.trans_le hP1R
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    let S : ℕ → Finset ℕ := fun _ ↦ (Finset.Ioc P (2 * P)).filter Nat.Prime
    let K : ℕ → Finset ℕ := fun _ ↦ Finset.Ioc 0 Y
    have hI_disj_S : (({0} : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
      intro x hx y hy hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      subst hx hy
      exact absurd rfl hne
    have hI_disj_K : (({0} : Finset ℕ) : Set ℕ).PairwiseDisjoint K := by
      intro x hx y hy hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      subst hx hy
      exact absurd rfl hne
    have hsub_K : ∀ i ∈ ({0} : Finset ℕ), K i ⊆ Finset.Icc 1 (t / P) := fun i _ n hn ↦ by
      have hnI := Finset.mem_Ioc.mp hn
      have hdiv : Y ≤ t / P := Nat.div_le_div_left (by omega) (by positivity)
      exact Finset.mem_Icc.mpr ⟨hnI.1, hnI.2.trans hdiv⟩
    have hdiam_S : ∀ i ∈ ({0} : Finset ℕ), ∀ p₁ ∈ S i, ∀ p₂ ∈ S i, p₂ < p₁ → p₁ - p₂ ≤ P :=
      fun i _ p₁ hp₁ p₂ hp₂ _ ↦ by
        have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
        have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
        omega
    have hcs := whitney_level_cs_fejer hf hP16 (by omega : 1 ≤ P) hY_pos hq hcop hkt
      (I := {0}) (S := S) (K := K) (fun _ _ ↦ Finset.Subset.rfl) hI_disj_S hdiam_S hsub_K hI_disj_K
      (fun _ _ ↦ ⟨0, Y, rfl, by omega⟩)
    simp only [Finset.sum_singleton, S, K] at hcs
    have hrew : ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime,
          f p * (Real.log (p : ℝ) : ℂ) *
            ∑ n ∈ Finset.Ioc 0 Y,
              f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))) =
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          ∑ n ∈ Finset.Ioc 0 (t / (2 * 2 ^ k)),
            f p * (Real.log (p : ℝ) : ℂ) *
              (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    have hY_le : (Y : ℝ) ≤ (t : ℝ) / (2 * (P : ℝ)) := by
      have : (Y : ℝ) ≤ (t : ℝ) / ((2 * P : ℕ) : ℝ) := Nat.cast_div_le
      simpa using this
    have hlog_le : Real.log (2 * (P : ℝ)) ≤ (k + 1 : ℝ) := by
      simpa [P] using log_two_mul_pow_two_le k
    have hXY_le : (P : ℝ) * (Y : ℝ) ≤ (t : ℝ) := by
      calc (P : ℝ) * (Y : ℝ) ≤ (P : ℝ) * ((t : ℝ) / (2 * (P : ℝ))) :=
            mul_le_mul_of_nonneg_left hY_le hP_pos.le
        _ = (t : ℝ) / 2 := by field_simp [hP_pos.ne']
        _ ≤ (t : ℝ) := by linarith
    have h1 : 16 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) ≤
        (2 ^ 30) * A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ))) := by
      have hsub1 : (t : ℝ) / (P : ℝ) * (P : ℝ) * (Y : ℝ) ≤ (t : ℝ) ^ 2 / (P : ℝ) := by
        calc (t : ℝ) / (P : ℝ) * (P : ℝ) * (Y : ℝ) = (t : ℝ) * (Y : ℝ) := by
              field_simp [hP_pos.ne']
          _ ≤ (t : ℝ) * ((t : ℝ) / (2 * (P : ℝ))) := mul_le_mul_of_nonneg_left hY_le (by positivity)
          _ ≤ (t : ℝ) * ((t : ℝ) / (P : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hP_pos
                (by linarith)) (by positivity)
          _ = (t : ℝ) ^ 2 / (P : ℝ) := by ring
      calc 16 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ))
          ≤ 16 * A ^ 4 * ((t : ℝ) ^ 2 / (P : ℝ)) * (k + 1 : ℝ) := by
            have heq : 16 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (Y : ℝ) =
                16 * A ^ 4 * ((t : ℝ) / (P : ℝ) * (P : ℝ) * (Y : ℝ)) := by ring
            rw [heq]
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsub1 (by positivity)) hlog_le
              (Real.log_nonneg (by linarith)) (by positivity)
        _ ≤ (2 ^ 30) * A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ))) := by
            have hP_eq : (P : ℝ) = (2 ^ k : ℝ) := by dsimp [P]; push_cast; rfl
            rw [hP_eq, show 16 * A ^ 4 * ((t : ℝ) ^ 2 / (2 ^ k : ℝ)) * (k + 1 : ℝ) =
              16 * (A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)))) by ring]
            have hnn : 0 ≤ A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ))) := by positivity
            nlinarith
    have h2 : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
          ((P : ℝ) * (Y : ℝ) / (q.totient : ℝ)) ≤
        (2 ^ 30) * A ^ 4 * ((t : ℝ) ^ 2 / (q.totient : ℝ)) := by
      have heq : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
            ((P : ℝ) * (Y : ℝ) / (q.totient : ℝ)) =
          (2 ^ 30) * A ^ 4 * ((t : ℝ) * ((P : ℝ) * (Y : ℝ)) / (q.totient : ℝ)) := by
        field_simp [hP_pos.ne', htot_pos.ne']; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hXY_le (by positivity)) htot_pos.le) (by positivity)
      |>.trans_eq (by ring)
    have h3 : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (P : ℝ) ≤
        (2 ^ 30) * A ^ 4 * ((t : ℝ) * (2 ^ k : ℝ)) := by
      have hP_eq : (P : ℝ) = (2 ^ k : ℝ) := by dsimp [P]; push_cast; rfl
      rw [← hP_eq]
      have heq : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (P : ℝ) =
          (2 ^ 30) * A ^ 4 * ((t : ℝ) * (P : ℝ)) := by
        field_simp [hP_pos.ne']; ring
      rw [heq]
    have h4 : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
          ((q : ℝ) * Real.log (2 + (P : ℝ) * (Y : ℝ) / (q : ℝ))) ≤
        (2 ^ 30) * A ^ 4 * ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) := by
      have heq : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
            ((q : ℝ) * Real.log (2 + (P : ℝ) * (Y : ℝ) / (q : ℝ))) =
          (2 ^ 30) * A ^ 4 * ((t : ℝ) * (q : ℝ) * Real.log (2 + (P : ℝ) * (Y : ℝ) / (q : ℝ))) := by
        field_simp [hP_pos.ne']; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by
          have : (P : ℝ) * (Y : ℝ) / (q : ℝ) ≤ 2 * (t : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hq_pos.le
          linarith)) (by positivity)) (by positivity)
    set T1 : ℝ := (2 ^ 30) * A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)))
    set T2 : ℝ := (2 ^ 30) * A ^ 4 * ((t : ℝ) ^ 2 / (q.totient : ℝ))
    set T3 : ℝ := (2 ^ 30) * A ^ 4 * ((t : ℝ) * (2 ^ k : ℝ))
    set T4 : ℝ := (2 ^ 30) * A ^ 4 * ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))
    have hsq_le : ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          ∑ n ∈ Finset.Ioc 0 (t / (2 * 2 ^ k)),
            f p * (Real.log (p : ℝ) : ℂ) *
              (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖ ^ 2 ≤
        T1 + T2 + T3 + T4 := by
      rw [← hrew]
      refine hcs.trans ?_
      have hexp : A ^ 2 * ((t : ℝ) / (P : ℝ)) *
            (16 * A ^ 2 * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) +
              4 * 2 ^ 28 * A ^ 2 * (P : ℝ) *
                ((P : ℝ) * (Y : ℝ) / (q.totient : ℝ) + (P : ℝ) +
                  (q : ℝ) * Real.log (2 + (P : ℝ) * (Y : ℝ) / (q : ℝ)))) =
          16 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) +
            4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
              ((P : ℝ) * (Y : ℝ) / (q.totient : ℝ)) +
            4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (P : ℝ) +
            4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
              ((q : ℝ) * Real.log (2 + (P : ℝ) * (Y : ℝ) / (q : ℝ))) := by ring
      rw [hexp]
      linarith
    have hlog_nn : 0 ≤ Real.log (2 + 2 * (t : ℝ) / (q : ℝ)) := Real.log_nonneg (by
      have : 0 ≤ 2 * (t : ℝ) / (q : ℝ) := by positivity
      linarith)
    have hsqrt_le := (Real.le_sqrt_of_sq_le hsq_le).trans
      (sqrt_add4_le (by dsimp [T1]; positivity) (by dsimp [T2]; positivity)
        (by dsimp [T3]; positivity) (by dsimp [T4]; positivity))
    have hT1 :
        Real.sqrt T1 = 2 ^ 15 * A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ))) := by
      dsimp [T1]
      rw [show (2 ^ 30 : ℝ) * A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ))) =
          (2 ^ 15 * A ^ 2 * (t : ℝ)) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]
    have hT2 : Real.sqrt T2 = 2 ^ 15 * A ^ 2 * ((t : ℝ) / Real.sqrt (q.totient : ℝ)) := by
      dsimp [T2]
      rw [show (2 ^ 30 : ℝ) * A ^ 4 * ((t : ℝ) ^ 2 / (q.totient : ℝ)) =
          (2 ^ 15 * A ^ 2 * (t : ℝ)) ^ 2 / (q.totient : ℝ) by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), mul_div_assoc]
    have hT3 : Real.sqrt T3 = 2 ^ 15 * A ^ 2 * Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) := by
      dsimp [T3]
      rw [show (2 ^ 30 : ℝ) * A ^ 4 * ((t : ℝ) * (2 ^ k : ℝ)) =
          (2 ^ 15 * A ^ 2) ^ 2 * ((t : ℝ) * (2 ^ k : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hT4 : Real.sqrt T4 =
        2 ^ 15 * A ^ 2 * Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) := by
      dsimp [T4]
      rw [show (2 ^ 30 : ℝ) * A ^ 4 * ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) =
          (2 ^ 15 * A ^ 2) ^ 2 * ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) by
            ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hT1, hT2, hT3, hT4] at hsqrt_le
    have hsum_nn : 0 ≤ A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
        (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
        Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by positivity
    dsimp [P, Y] at hsqrt_le ⊢
    linarith

private lemma whitney_single_level_bound {A : ℝ} {f : ℕ → ℂ} {k j q t : ℕ} {a : ℤ}
    (hf : IsMontgomeryVaughanClass A f) (hk : 4 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ)) (hkt : 2 ^ k ≤ t) :
    ‖∑ m ∈ Finset.range (2 ^ (j - 1)), ∑ p ∈ whitneyPrimeSet k j m,
        ∑ n ∈ whitneyIntSet k j m t,
          f p * (Real.log (p : ℝ) : ℂ) *
            (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖ ≤
      2 ^ 16 * A ^ 2 *
        ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j +
          (t : ℝ) / Real.sqrt (q.totient : ℝ) * (1 / 2 : ℝ) ^ j +
          Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j +
          Real.sqrt ((k + 1 : ℝ) * (t : ℝ)) +
          Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by
  have hA_nn : 0 ≤ A := hf.pos.le
  set P : ℕ := 2 ^ k
  set X : ℕ := whitneyStep k j
  set Y : ℕ := t / (2 ^ j * 2 ^ k) + 1
  have hP16 : 16 ≤ P := by
    have : (2 ^ 4 : ℕ) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk
    omega
  have hX1 : 1 ≤ X := by dsimp [X]; rw [whitneyStep_def]; exact Nat.one_le_two_pow
  have hY1 : 1 ≤ Y := Nat.le_add_left 1 _
  have hP1R : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
  have hP_pos : (0 : ℝ) < P := zero_lt_one.trans_le hP1R
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hsub_S : ∀ m ∈ Finset.range (2 ^ (j - 1)),
      whitneyPrimeSet k j m ⊆ (Finset.Ioc P (2 * P)).filter Nat.Prime := fun m hm ↦
    whitneyPrimeSet_subset hj hjk (Finset.mem_range.mp hm)
  have hdiam_S : ∀ m ∈ Finset.range (2 ^ (j - 1)),
      ∀ p₁ ∈ whitneyPrimeSet k j m, ∀ p₂ ∈ whitneyPrimeSet k j m, p₂ < p₁ → p₁ - p₂ ≤ X :=
    fun m _ p₁ hp₁ p₂ hp₂ _ ↦ by
      rw [whitneyPrimeSet_def] at hp₁ hp₂
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
      have hstep_add : (2 * m + 1) * whitneyStep k j =
          2 * m * whitneyStep k j + whitneyStep k j := add_one_mul _ _
      rw [hstep_add] at h1 h2
      dsimp [X]
      omega
  have hK_Ioc : ∀ m ∈ Finset.range (2 ^ (j - 1)),
      ∃ a₀ b₀ : ℕ, whitneyIntSet k j m t = Finset.Ioc a₀ b₀ ∧ b₀ - a₀ ≤ Y := fun m _ ↦ by
    refine ⟨t / (2 ^ k + (2 * m + 2) * whitneyStep k j),
      t / (2 ^ k + (2 * m + 1) * whitneyStep k j), whitneyIntSet_def k j m t, ?_⟩
    simpa [whitneyIntSet_def, Nat.card_Ioc] using card_whitneyIntSet_le (k := k) (j := j) (m := m)
      (t := t) hjk
  have hcs := whitney_level_cs_fejer hf hP16 hX1 hY1 hq hcop hkt (I := Finset.range (2 ^ (j - 1)))
    (S := whitneyPrimeSet k j) (K := fun m ↦ whitneyIntSet k j m t) hsub_S
    (whitneyPrimeSet_pairwiseDisjoint k j) hdiam_S (fun _ _ ↦ whitneyIntSet_subset)
    (whitneyIntSet_pairwiseDisjoint k j t) hK_Ioc
  have hrew : ∑ m ∈ Finset.range (2 ^ (j - 1)), ∑ p ∈ whitneyPrimeSet k j m,
        f p * (Real.log (p : ℝ) : ℂ) *
          ∑ n ∈ whitneyIntSet k j m t,
            f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))) =
      ∑ m ∈ Finset.range (2 ^ (j - 1)), ∑ p ∈ whitneyPrimeSet k j m,
        ∑ n ∈ whitneyIntSet k j m t,
          f p * (Real.log (p : ℝ) : ℂ) *
            (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
  have hX_eq : (X : ℝ) = (P : ℝ) / (2 : ℝ) ^ j := by
    have hnat : X * 2 ^ j = P := by
      rw [show X = whitneyStep k j from rfl, whitneyStep_def, ← pow_add, Nat.sub_add_cancel hjk]
    have hreal : (X : ℝ) * (2 : ℝ) ^ j = (P : ℝ) := by exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) hreal
  have hY_le : (Y : ℝ) ≤ (t : ℝ) / ((2 : ℝ) ^ j * (P : ℝ)) + 1 := by
    have h1 : ((t / (2 ^ j * 2 ^ k) : ℕ) : ℝ) ≤ (t : ℝ) / ((2 ^ j * 2 ^ k : ℕ) : ℝ) :=
      Nat.cast_div_le
    dsimp [Y, P]
    push_cast at h1 ⊢
    linarith
  have hXY_le : (X : ℝ) * (Y : ℝ) ≤ (t : ℝ) / (4 : ℝ) ^ j + (P : ℝ) / (2 : ℝ) ^ j := by
    rw [hX_eq]
    calc ((P : ℝ) / (2 : ℝ) ^ j) * (Y : ℝ)
        ≤ ((P : ℝ) / (2 : ℝ) ^ j) * ((t : ℝ) / ((2 : ℝ) ^ j * (P : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left hY_le (by positivity)
      _ = (t : ℝ) / (4 : ℝ) ^ j + (P : ℝ) / (2 : ℝ) ^ j := by
          rw [show (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j by
            rw [← mul_pow]; norm_num]
          field_simp [hP_pos.ne', (by positivity : (2 : ℝ) ^ j ≠ 0)]
  have hXY_le2 : (X : ℝ) * (Y : ℝ) ≤ 2 * (t : ℝ) := by
    have h1 : (t : ℝ) / (4 : ℝ) ^ j ≤ (t : ℝ) :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : (P : ℝ) / (2 : ℝ) ^ j ≤ (P : ℝ) :=
      div_le_self hP_pos.le (one_le_pow₀ (by norm_num))
    have hPt : (P : ℝ) ≤ (t : ℝ) := by exact_mod_cast hkt
    linarith
  have hlog_le : Real.log (2 * (P : ℝ)) ≤ (k + 1 : ℝ) := by
    simpa [P] using log_two_mul_pow_two_le k
  have hlog2P_nn : 0 ≤ Real.log (2 * (P : ℝ)) := Real.log_nonneg (by linarith)
  have hdiag1 : 16 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) ≤
      (2 ^ 30) * A ^ 4 *
        ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / 2 : ℝ) ^ j + (k + 1 : ℝ) * (t : ℝ)) := by
    have hP_eq : (P : ℝ) = (2 ^ k : ℝ) := by dsimp [P]; push_cast; rfl
    calc 16 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ))
        = 16 * A ^ 4 * ((t : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ))) := by
          field_simp [hP_pos.ne']
      _ ≤ 16 * A ^ 4 * ((t : ℝ) * ((t : ℝ) / ((2 : ℝ) ^ j * (P : ℝ)) + 1) * (k + 1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hY_le
            (by positivity)) hlog_le hlog2P_nn (by positivity)) (by positivity)
      _ = 16 * A ^ 4 *
            ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / 2 : ℝ) ^ j +
              (k + 1 : ℝ) * (t : ℝ)) := by
          rw [← hP_eq, one_div, inv_pow]; ring
      _ ≤ (2 ^ 30) * A ^ 4 *
            ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / 2 : ℝ) ^ j +
              (k + 1 : ℝ) * (t : ℝ)) := by
          have hnn : 0 ≤ A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / 2 : ℝ) ^ j +
              (k + 1 : ℝ) * (t : ℝ)) := by positivity
          linarith [show (16 : ℝ) ≤ 2 ^ 30 by norm_num]
  have hoff1 : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
        ((X : ℝ) * (Y : ℝ) / (q.totient : ℝ)) ≤
      (2 ^ 30) * A ^ 4 *
        ((t : ℝ) ^ 2 / (q.totient : ℝ) * (1 / 4 : ℝ) ^ j +
          (t : ℝ) * (2 ^ k : ℝ) * (1 / 2 : ℝ) ^ j) := by
    have hP_eq : (P : ℝ) = (2 ^ k : ℝ) := by dsimp [P]; push_cast; rfl
    have htot1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    calc 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
          ((X : ℝ) * (Y : ℝ) / (q.totient : ℝ))
        = (2 ^ 30) * A ^ 4 * ((t : ℝ) * ((X : ℝ) * (Y : ℝ)) / (q.totient : ℝ)) := by
          field_simp [hP_pos.ne', htot_pos.ne']; ring
      _ ≤ (2 ^ 30) * A ^ 4 *
            ((t : ℝ) * ((t : ℝ) / (4 : ℝ) ^ j + (P : ℝ) / (2 : ℝ) ^ j) / (q.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hXY_le (by positivity)) htot_pos.le) (by positivity)
      _ = (2 ^ 30) * A ^ 4 *
            ((t : ℝ) ^ 2 / (q.totient : ℝ) * (1 / 4 : ℝ) ^ j +
              (t : ℝ) * (2 ^ k : ℝ) * (1 / 2 : ℝ) ^ j / (q.totient : ℝ)) := by
          rw [← hP_eq, one_div, one_div, inv_pow, inv_pow]; ring
      _ ≤ (2 ^ 30) * A ^ 4 *
            ((t : ℝ) ^ 2 / (q.totient : ℝ) * (1 / 4 : ℝ) ^ j +
              (t : ℝ) * (2 ^ k : ℝ) * (1 / 2 : ℝ) ^ j) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (div_le_self (by positivity) htot1)) (by positivity)
  have hoff2 : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (X : ℝ) =
      (2 ^ 30) * A ^ 4 * ((t : ℝ) * (2 ^ k : ℝ) * (1 / 2 : ℝ) ^ j) := by
    have hP_eq : (P : ℝ) = (2 ^ k : ℝ) := by dsimp [P]; push_cast; rfl
    rw [hX_eq, ← hP_eq, one_div, inv_pow]
    field_simp [hP_pos.ne', (by positivity : (2 : ℝ) ^ j ≠ 0)]
    ring
  have hoff3 : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
        ((q : ℝ) * Real.log (2 + (X : ℝ) * (Y : ℝ) / (q : ℝ))) ≤
      (2 ^ 30) * A ^ 4 * ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) := by
    have heq : 4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
          ((q : ℝ) * Real.log (2 + (X : ℝ) * (Y : ℝ) / (q : ℝ))) =
        (2 ^ 30) * A ^ 4 *
          ((t : ℝ) * (q : ℝ) * Real.log (2 + (X : ℝ) * (Y : ℝ) / (q : ℝ))) := by
      field_simp [hP_pos.ne']; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by
        have := div_le_div_of_nonneg_right hXY_le2 hq_pos.le
        linarith)) (by positivity)) (by positivity)
  set A1 : ℝ := (2 ^ 30) * A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / 2 : ℝ) ^ j)
  set A2 : ℝ := (2 ^ 30) * A ^ 4 * ((t : ℝ) ^ 2 / (q.totient : ℝ) * (1 / 4 : ℝ) ^ j)
  set A3 : ℝ := (2 ^ 30) * A ^ 4 * (2 * ((t : ℝ) * (2 ^ k : ℝ) * (1 / 2 : ℝ) ^ j))
  set A4 : ℝ := (2 ^ 30) * A ^ 4 *
    ((k + 1 : ℝ) * (t : ℝ) + (t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))
  have hlog_nn : 0 ≤ Real.log (2 + 2 * (t : ℝ) / (q : ℝ)) := Real.log_nonneg (by
    have : 0 ≤ 2 * (t : ℝ) / (q : ℝ) := by positivity
    linarith)
  have hsq_le : ‖∑ m ∈ Finset.range (2 ^ (j - 1)), ∑ p ∈ whitneyPrimeSet k j m,
        ∑ n ∈ whitneyIntSet k j m t,
          f p * (Real.log (p : ℝ) : ℂ) *
            (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖ ^ 2 ≤
      A1 + A2 + A3 + A4 := by
    rw [← hrew]
    refine hcs.trans ?_
    have hexp : A ^ 2 * ((t : ℝ) / (P : ℝ)) *
          (16 * A ^ 2 * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) +
            4 * 2 ^ 28 * A ^ 2 * (P : ℝ) *
              ((X : ℝ) * (Y : ℝ) / (q.totient : ℝ) + (X : ℝ) +
                (q : ℝ) * Real.log (2 + (X : ℝ) * (Y : ℝ) / (q : ℝ)))) =
        16 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (Y : ℝ) * Real.log (2 * (P : ℝ)) +
          4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
            ((X : ℝ) * (Y : ℝ) / (q.totient : ℝ)) +
          4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) * (X : ℝ) +
          4 * 2 ^ 28 * A ^ 4 * ((t : ℝ) / (P : ℝ)) * (P : ℝ) *
            ((q : ℝ) * Real.log (2 + (X : ℝ) * (Y : ℝ) / (q : ℝ))) := by ring
    rw [hexp]
    dsimp [A1, A2, A3, A4]
    linarith
  have hsqrt_le := (Real.le_sqrt_of_sq_le hsq_le).trans
    (sqrt_add4_le (by dsimp [A1]; positivity) (by dsimp [A2]; positivity)
      (by dsimp [A3]; positivity) (by dsimp [A4]; positivity))
  have hsqrt_pow : ∀ a : ℝ, 0 ≤ a → ∀ m : ℕ, Real.sqrt (a ^ m) = Real.sqrt a ^ m := by
    intro a ha m
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha _), ih, pow_succ]
  have hA1 : Real.sqrt A1 =
      2 ^ 15 * A ^ 2 *
        ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j) := by
    dsimp [A1]
    rw [show (2 ^ 30 : ℝ) * A ^ 4 * ((t : ℝ) ^ 2 * ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / 2 : ℝ) ^ j) =
        (2 ^ 15 * A ^ 2 * (t : ℝ)) ^ 2 * (((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / 2 : ℝ) ^ j) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), hsqrt_pow (1 / 2) (by positivity) j, one_div,
      Real.sqrt_inv, ← one_div]
    ring
  have hA2 : Real.sqrt A2 =
      2 ^ 15 * A ^ 2 * ((t : ℝ) / Real.sqrt (q.totient : ℝ) * (1 / 2 : ℝ) ^ j) := by
    dsimp [A2]
    rw [show (2 ^ 30 : ℝ) * A ^ 4 * ((t : ℝ) ^ 2 / (q.totient : ℝ) * (1 / 4 : ℝ) ^ j) =
        (2 ^ 15 * A ^ 2 * (t : ℝ)) ^ 2 * ((1 / (q.totient : ℝ)) * (1 / 4 : ℝ) ^ j) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      hsqrt_pow (1 / 4) (by positivity) j,
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq two_pos.le]]
    ring
  have hA3 : Real.sqrt A3 ≤
      2 ^ 16 * A ^ 2 * (Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j) := by
    dsimp [A3]
    rw [show (2 ^ 30 : ℝ) * A ^ 4 * (2 * ((t : ℝ) * (2 ^ k : ℝ) * (1 / 2 : ℝ) ^ j)) =
        (2 ^ 15 * A ^ 2) ^ 2 * (2 * ((t : ℝ) * (2 ^ k : ℝ)) * (1 / 2 : ℝ) ^ j) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      hsqrt_pow (1 / 2) (by positivity) j, one_div, Real.sqrt_inv, ← one_div]
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by positivity)).mpr (by norm_num)
    have hnn :
        0 ≤ 2 ^ 15 * A ^ 2 * (Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j) := by
      positivity
    calc 2 ^ 15 * A ^ 2 * (Real.sqrt 2 * Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j)
        = Real.sqrt 2 *
            (2 ^ 15 * A ^ 2 * (Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j)) := by
          ring
      _ ≤ 2 * (2 ^ 15 * A ^ 2 * (Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j)) :=
          mul_le_mul_of_nonneg_right hsqrt2_le2 hnn
      _ = 2 ^ 16 * A ^ 2 * (Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j) := by ring
  have hA4 : Real.sqrt A4 ≤
      2 ^ 15 * A ^ 2 * (Real.sqrt ((k + 1 : ℝ) * (t : ℝ)) +
        Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by
    dsimp [A4]
    rw [show (2 ^ 30 : ℝ) * A ^ 4 = (2 ^ 15 * A ^ 2) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left (sqrt_add_le_sqrt_add (by positivity) (by positivity))
      (by positivity)
  rw [hA1, hA2] at hsqrt_le
  have hpow15 : (2 ^ 15 : ℝ) ≤ 2 ^ 16 := by norm_num
  have h1nn :
      0 ≤ A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j) := by
    positivity
  have h2nn : 0 ≤ A ^ 2 * ((t : ℝ) / Real.sqrt (q.totient : ℝ) * (1 / 2 : ℝ) ^ j) := by positivity
  have h4nn : 0 ≤ A ^ 2 * (Real.sqrt ((k + 1 : ℝ) * (t : ℝ)) +
      Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by positivity
  linarith

/-! ### Residual cell bound -/

private lemma whitney_rem_cell_sum_le :
    ∃ C > 0, ∀ ⦃A : ℝ⦄ ⦃f : ℕ → ℂ⦄ ⦃k J q t : ℕ⦄ ⦃a : ℤ⦄,
      IsMontgomeryVaughanClass A f → 4 ≤ k → J < k → 2 ^ k ≤ t →
      ‖∑ r ∈ Finset.range (2 ^ J), whitneyRemSum k J r t (fun p n ↦
          f p * (Real.log (p : ℝ) : ℂ) *
            (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))))‖ ≤
        C * A ^ 2 * ((t : ℝ) / (2 ^ J : ℝ)) *
          (if (whitneyStep k J) ^ 3 < 2 ^ k then Real.log (2 * (2 ^ k : ℝ)) else 1) := by
  obtain ⟨C_BT, hCBT_pos, hBT⟩ := exists_brun_titchmarsh_interval_le
  refine ⟨max 1 (3 * C_BT), by positivity, fun {A f k J q t a} hf hk hJk hkt ↦ ?_⟩
  have hA_nn : 0 ≤ A := hf.pos.le
  set P : ℕ := 2 ^ k
  set s : ℕ := whitneyStep k J
  have hP16 : 16 ≤ P := by
    have : (2 ^ 4 : ℕ) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk
    omega
  have hs2 : 2 ≤ s := by
    have h1 : 1 ≤ k - J := by omega
    have h2 : 2 ^ 1 ≤ 2 ^ (k - J) := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) h1
    simpa [s, whitneyStep_def] using h2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have h2J_eq : 2 ^ J * s = P := by
    rw [show s = whitneyStep k J from rfl, whitneyStep_def, ← pow_add, Nat.add_sub_cancel' hJk.le]
  have hlog2P_nn : 0 ≤ Real.log (2 * (P : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * P))
  let I_int : ℕ → Finset ℕ := fun r ↦
    Finset.Ioc (t / (P + (r + 1) * s)) (t / (P + r * s))
  have hsub_I : ∀ r ∈ Finset.range (2 ^ J), I_int r ⊆ Finset.Icc 1 (t / P) := fun r _ n hn ↦ by
    obtain ⟨h0, hhi⟩ := Finset.mem_Ioc.mp hn
    have hdiv : t / (P + r * s) ≤ t / P := Nat.div_le_div_left (Nat.le_add_right P _) (by omega)
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h0, hhi.trans hdiv⟩
  have hdisj_I : ((Finset.range (2 ^ J) : Finset ℕ) : Set ℕ).PairwiseDisjoint I_int := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Ioc.mp hn₁
    obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Ioc.mp hn₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (r₁ + 1) * s ≤ r₂ * s := Nat.mul_le_mul_right s (by omega)
      have hdiv : t / (P + r₂ * s) ≤ t / (P + (r₁ + 1) * s) :=
        Nat.div_le_div_left (Nat.add_le_add_left hle P) (by omega)
      omega
    · have hle : (r₂ + 1) * s ≤ r₁ * s := Nat.mul_le_mul_right s (by omega)
      have hdiv : t / (P + r₁ * s) ≤ t / (P + (r₂ + 1) * s) :=
        Nat.div_le_div_left (Nat.add_le_add_left hle P) (by omega)
      omega
  have hcell : ∀ r ∈ Finset.range (2 ^ J),
      ‖whitneyRemSum k J r t (fun p n ↦ f p * (Real.log (p : ℝ) : ℂ) *
          (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))))‖ ≤
        A * Real.log (2 * (P : ℝ)) *
          ((((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card : ℝ)) *
          ∑ n ∈ I_int r, ‖f n‖ := fun r hr ↦ by
    rw [whitneyRemSum_def]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ (Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime,
        ‖∑ n ∈ Finset.Ioc (t / (P + (r + 1) * s)) (t / p),
            f p * (Real.log (p : ℝ) : ℂ) *
              (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖ ≤
          A * Real.log (2 * (P : ℝ)) * ∑ n ∈ I_int r, ‖f n‖ := fun p hp ↦ by
      have hp_mem := Finset.mem_filter.mp hp
      have hp_prime := hp_mem.2
      obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioc.mp hp_mem.1
      have hfp := hf.norm_prime_le hp_prime
      have hr1_le : r + 1 ≤ 2 ^ J := Finset.mem_range.mp hr
      have hp_le_2P : p ≤ 2 * P := by
        have hmul : (r + 1) * s ≤ 2 ^ J * s := Nat.mul_le_mul_right s hr1_le
        omega
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (2 * (P : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) (by exact_mod_cast hp_le_2P)
      have hnorm_p : ‖f p * (Real.log (p : ℝ) : ℂ)‖ ≤ A * Real.log (2 * (P : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogp_nn]
        exact mul_le_mul hfp hlogp_le hlogp_nn hA_nn
      have hsub_n : Finset.Ioc (t / (P + (r + 1) * s)) (t / p) ⊆ I_int r := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
        have hdiv : t / p ≤ t / (P + r * s) := Nat.div_le_div_left hp_lo.le (by omega)
        exact Finset.mem_Ioc.mpr ⟨hn1, hn2.trans hdiv⟩
      calc ‖∑ n ∈ Finset.Ioc (t / (P + (r + 1) * s)) (t / p),
              f p * (Real.log (p : ℝ) : ℂ) *
                (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖
          ≤ ∑ n ∈ Finset.Ioc (t / (P + (r + 1) * s)) (t / p),
              ‖f p * (Real.log (p : ℝ) : ℂ)‖ * ‖f n‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
            rw [norm_mul, norm_mul (f n), CircleMethod.norm_stdExp, mul_one]
        _ = ‖f p * (Real.log (p : ℝ) : ℂ)‖ *
              ∑ n ∈ Finset.Ioc (t / (P + (r + 1) * s)) (t / p), ‖f n‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ A * Real.log (2 * (P : ℝ)) * ∑ n ∈ I_int r, ‖f n‖ :=
            mul_le_mul hnorm_p
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun _ _ _ ↦ norm_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    calc ∑ p ∈ (Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime,
          ‖∑ n ∈ Finset.Ioc (t / (P + (r + 1) * s)) (t / p),
              f p * (Real.log (p : ℝ) : ℂ) *
                (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖
        ≤ ∑ _p ∈ (Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime,
            A * Real.log (2 * (P : ℝ)) * ∑ n ∈ I_int r, ‖f n‖ := Finset.sum_le_sum hterm
      _ = A * Real.log (2 * (P : ℝ)) *
            ((((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card : ℝ)) *
            ∑ n ∈ I_int r, ‖f n‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_f_I : ∑ r ∈ Finset.range (2 ^ J), ∑ n ∈ I_int r, ‖f n‖ ≤ A * ((t : ℝ) / (P : ℝ)) := by
    rw [← Finset.sum_biUnion hdisj_I]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub_I)
      fun _ _ _ ↦ norm_nonneg _).trans ?_
    have htp1 : 1 ≤ t / P := Nat.div_pos hkt (by omega)
    have hfl : ⌊((t / P : ℕ) : ℝ)⌋₊ = t / P := Nat.floor_natCast _
    calc ∑ n ∈ Finset.Icc 1 (t / P), ‖f n‖
        ≤ A * ((t / P : ℕ) : ℝ) := by
          have := hf.sum_norm_le (x := ((t / P : ℕ) : ℝ)) (by exact_mod_cast htp1)
          rwa [hfl] at this
      _ ≤ A * ((t : ℝ) / (P : ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le hA_nn
  have h_eq_div : A ^ 2 * (s : ℝ) * ((t : ℝ) / (P : ℝ)) = A ^ 2 * ((t : ℝ) / (2 ^ J : ℝ)) := by
    have h2JsR : ((2 ^ J : ℕ) : ℝ) * (s : ℝ) = (P : ℝ) := by exact_mod_cast h2J_eq
    have h2J_ne : ((2 ^ J : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at h2JsR ⊢
    rw [← h2JsR]
    field_simp [h2J_ne, hs_pos.ne']
  by_cases hsmall : s ^ 3 < P
  · have hcard : ∀ r : ℕ,
        (((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card : ℝ) ≤ (s : ℝ) := by
      intro r
      have hc : ((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card ≤
          (Finset.Ioc (P + r * s) (P + (r + 1) * s)).card := Finset.card_filter_le _ _
      have hsub : P + (r + 1) * s - (P + r * s) = s := by
        rw [add_one_mul, ← add_assoc, Nat.add_sub_cancel_left]
      rw [Nat.card_Ioc, hsub] at hc
      exact_mod_cast hc
    rw [ite_eq_left (show (whitneyStep k J) ^ 3 < 2 ^ k from hsmall)]
    calc ‖∑ r ∈ Finset.range (2 ^ J), whitneyRemSum k J r t _‖
        ≤ ∑ r ∈ Finset.range (2 ^ J), ‖whitneyRemSum k J r t _‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (2 ^ J),
            A * Real.log (2 * (P : ℝ)) * (s : ℝ) * ∑ n ∈ I_int r, ‖f n‖ := by
          refine Finset.sum_le_sum fun r hr ↦ (hcell r hr).trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcard r) (by positivity))
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = A * Real.log (2 * (P : ℝ)) * (s : ℝ) *
            ∑ r ∈ Finset.range (2 ^ J), ∑ n ∈ I_int r, ‖f n‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ A * Real.log (2 * (P : ℝ)) * (s : ℝ) * (A * ((t : ℝ) / (P : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_f_I (by positivity)
      _ = (A ^ 2 * (s : ℝ) * ((t : ℝ) / (P : ℝ))) * Real.log (2 * (P : ℝ)) := by ring
      _ = 1 * A ^ 2 * ((t : ℝ) / (2 ^ J : ℝ)) * Real.log (2 * (P : ℝ)) := by rw [h_eq_div]; ring
      _ ≤ max 1 (3 * C_BT) * A ^ 2 * ((t : ℝ) / (2 ^ J : ℝ)) * Real.log (2 * (2 ^ k : ℝ)) := by
          have hP_eq : (P : ℝ) = (2 ^ k : ℝ) := by dsimp [P]; push_cast; rfl
          rw [← hP_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left 1 (3 * C_BT)) (sq_nonneg A))
            (by positivity)) hlog2P_nn
  · rw [ite_eq_right (show ¬ ((whitneyStep k J) ^ 3 < 2 ^ k) from hsmall), mul_one]
    have hPs : P ≤ s ^ 3 := le_of_not_gt hsmall
    have hs3_ge : 3 ≤ s := by
      by_contra! hs2'
      have hs3_le : s ^ 3 ≤ 8 := Nat.pow_le_pow_left (by omega : s ≤ 2) 3
      omega
    have hlogs_pos : 0 < Real.log (2 * (s : ℝ)) := Real.log_pos (by
      have : (3 : ℝ) ≤ s := by exact_mod_cast hs3_ge
      linarith)
    have hlog_ratio : Real.log (2 * (P : ℝ)) ≤ 3 * Real.log (2 * (s : ℝ)) := by
      have hpow_le : 2 * (P : ℝ) ≤ (2 * (s : ℝ)) ^ 3 := by
        have h1 : (P : ℝ) ≤ (s : ℝ) ^ 3 := by exact_mod_cast hPs
        rw [mul_pow]; norm_num; linarith [pow_nonneg hs_pos.le 3]
      calc Real.log (2 * (P : ℝ)) ≤ Real.log ((2 * (s : ℝ)) ^ 3) :=
            Real.log_le_log (by positivity) hpow_le
        _ = 3 * Real.log (2 * (s : ℝ)) := by rw [Real.log_pow]; push_cast; rfl
    have hcard_bt : ∀ r : ℕ,
        (((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card : ℝ) ≤
          C_BT * ((s : ℝ) / Real.log (2 * (s : ℝ))) := fun r ↦ by
      let x : ℝ := ((P + (r + 1) * s : ℕ) : ℝ)
      let h : ℝ := (s : ℝ)
      have hflt : (Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime =
          (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
            p.Prime ∧ x - h < (p : ℝ) ∧ (p : ℤ) ≡ 0 [ZMOD (1 : ℤ)]) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, x, h, Nat.floor_natCast,
          Int.modEq_one, and_true]
        have hcast_eq : ((P + (r + 1) * s : ℕ) : ℝ) - (s : ℝ) = ((P + r * s : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast_eq, Nat.cast_lt]
        exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨hp.one_le, h2⟩, hp, h1⟩,
          fun ⟨⟨_, h2⟩, hp, h1⟩ ↦ ⟨⟨h1, h2⟩, hp⟩⟩
      have hs_le_x : h ≤ x := by
        dsimp [x, h]
        have hmul : s ≤ (r + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos r)
        exact_mod_cast (by omega : s ≤ P + (r + 1) * s)
      have hs1_real : ((1 : ℕ) : ℝ) ≤ h := by
        change ((1 : ℕ) : ℝ) ≤ (s : ℝ)
        exact_mod_cast (by omega : 1 ≤ s)
      have hbt := hBT (x := x) (h := h) (r := 1) (b := 0) le_rfl hs1_real hs_le_x
        (isCoprime_zero_left.mpr isUnit_one)
      rw [hflt]
      simpa [Nat.totient_one, h] using hbt
    have hprod_bt : ∀ r : ℕ, Real.log (2 * (P : ℝ)) *
          ((((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card : ℝ)) ≤
        3 * C_BT * (s : ℝ) := fun r ↦ by
      calc Real.log (2 * (P : ℝ)) *
            ((((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card : ℝ))
          ≤ (3 * Real.log (2 * (s : ℝ))) * (C_BT * ((s : ℝ) / Real.log (2 * (s : ℝ)))) :=
            mul_le_mul hlog_ratio (hcard_bt r) (by positivity) (by positivity)
        _ = 3 * C_BT * (s : ℝ) := by field_simp [hlogs_pos.ne']
    calc ‖∑ r ∈ Finset.range (2 ^ J), whitneyRemSum k J r t _‖
        ≤ ∑ r ∈ Finset.range (2 ^ J), ‖whitneyRemSum k J r t _‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (2 ^ J),
            A * (3 * C_BT * (s : ℝ)) * ∑ n ∈ I_int r, ‖f n‖ := by
          refine Finset.sum_le_sum fun r hr ↦ (hcell r hr).trans ?_
          have hrw : A * Real.log (2 * (P : ℝ)) *
                ((((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card : ℝ)) =
              A * (Real.log (2 * (P : ℝ)) *
                ((((Finset.Ioc (P + r * s) (P + (r + 1) * s)).filter Nat.Prime).card : ℝ))) := by
            ring
          rw [hrw]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprod_bt r) hA_nn)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = A * (3 * C_BT * (s : ℝ)) *
            ∑ r ∈ Finset.range (2 ^ J), ∑ n ∈ I_int r, ‖f n‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ A * (3 * C_BT * (s : ℝ)) * (A * ((t : ℝ) / (P : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_f_I (by positivity)
      _ = (3 * C_BT) * (A ^ 2 * (s : ℝ) * ((t : ℝ) / (P : ℝ))) := by ring
      _ = (3 * C_BT) * A ^ 2 * ((t : ℝ) / (2 ^ J : ℝ)) := by rw [h_eq_div]; ring
      _ ≤ max 1 (3 * C_BT) * A ^ 2 * ((t : ℝ) / (2 ^ J : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_right 1 (3 * C_BT)) (sq_nonneg A)) (by positivity)

private lemma whitney_long_levels_bound {A : ℝ} {f : ℕ → ℂ} {k J q t : ℕ} {a : ℤ}
    (hf : IsMontgomeryVaughanClass A f) (hk : 4 ≤ k) (hJk : J ≤ k) (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hkt : 2 ^ k ≤ t) :
    ‖∑ j ∈ Finset.Icc 1 J, ∑ m ∈ Finset.range (2 ^ (j - 1)), ∑ p ∈ whitneyPrimeSet k j m,
        ∑ n ∈ whitneyIntSet k j m t,
          f p * (Real.log (p : ℝ) : ℂ) *
            (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖ ≤
      2 ^ 19 * A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
        (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
        ((J : ℝ) + 1) * Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by
  have hA_nn : 0 ≤ A := hf.pos.le
  have hlog_nn : 0 ≤ Real.log (2 + 2 * (t : ℝ) / (q : ℝ)) := Real.log_nonneg (by
    have : 0 ≤ 2 * (t : ℝ) / (q : ℝ) := by positivity
    linarith)
  have hsum_single : ∀ j ∈ Finset.Icc 1 J,
      ‖∑ m ∈ Finset.range (2 ^ (j - 1)), ∑ p ∈ whitneyPrimeSet k j m,
          ∑ n ∈ whitneyIntSet k j m t,
            f p * (Real.log (p : ℝ) : ℂ) *
              (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))‖ ≤
        2 ^ 16 * A ^ 2 *
          ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j +
            (t : ℝ) / Real.sqrt (q.totient : ℝ) * (1 / 2 : ℝ) ^ j +
            Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j +
            Real.sqrt ((k + 1 : ℝ) * (t : ℝ)) +
            Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := fun j hj ↦ by
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj
    exact whitney_single_level_bound hf hk hj1 (hjJ.trans hJk) hq hcop hkt
  calc ‖∑ j ∈ Finset.Icc 1 J, _‖
      ≤ ∑ j ∈ Finset.Icc 1 J, ‖∑ m ∈ Finset.range (2 ^ (j - 1)), _‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 J, 2 ^ 16 * A ^ 2 *
          ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j +
            (t : ℝ) / Real.sqrt (q.totient : ℝ) * (1 / 2 : ℝ) ^ j +
            Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * (1 / Real.sqrt 2) ^ j +
            Real.sqrt ((k + 1 : ℝ) * (t : ℝ)) +
            Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) :=
        Finset.sum_le_sum hsum_single
    _ = 2 ^ 16 * A ^ 2 *
          (((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ))) *
              ∑ j ∈ Finset.Icc 1 J, (1 / Real.sqrt 2) ^ j +
            ((t : ℝ) / Real.sqrt (q.totient : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ j +
            Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (1 / Real.sqrt 2) ^ j +
            (J : ℝ) * Real.sqrt ((k + 1 : ℝ) * (t : ℝ)) +
            (J : ℝ) * Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ 2 ^ 16 * A ^ 2 *
          (3 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ))) +
            1 * ((t : ℝ) / Real.sqrt (q.totient : ℝ)) +
            3 * Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
            4 * Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
            ((J : ℝ) + 1) *
              Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hgeo1 := sum_Icc_inv_sqrt_two_pow_le J
        have hgeo2 := sum_Icc_half_pow_le J
        have hJ_rt : (J : ℝ) * Real.sqrt ((k + 1 : ℝ) * (t : ℝ)) ≤
            4 * Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) := by
          have hJk_real : (J : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hJk.trans (Nat.le_succ k)
          calc (J : ℝ) * Real.sqrt ((k + 1 : ℝ) * (t : ℝ))
              ≤ (k + 1 : ℝ) * Real.sqrt ((k + 1 : ℝ) * (t : ℝ)) :=
                mul_le_mul_of_nonneg_right hJk_real (by positivity)
            _ = ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) * Real.sqrt (t : ℝ) := by
                rw [Real.sqrt_mul (by positivity), mul_assoc]
            _ ≤ (4 * Real.sqrt (2 ^ k : ℝ)) * Real.sqrt (t : ℝ) :=
                mul_le_mul_of_nonneg_right (succ_mul_sqrt_succ_le_four_sqrt_pow k) (by positivity)
            _ = 4 * Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) := by
                rw [Real.sqrt_mul (by positivity)]; ring
        have hJ_log :
            (J : ℝ) * Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) ≤
              ((J : ℝ) + 1) *
                Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have ht1 : ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ))) *
              ∑ j ∈ Finset.Icc 1 J, (1 / Real.sqrt 2) ^ j ≤
            3 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ))) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgeo1 (by positivity)
        have ht2 : ((t : ℝ) / Real.sqrt (q.totient : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ j ≤
            1 * ((t : ℝ) / Real.sqrt (q.totient : ℝ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgeo2 (by positivity)
        have ht3 : Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) * ∑ j ∈ Finset.Icc 1 J, (1 / Real.sqrt 2) ^ j ≤
            3 * Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgeo1 (by positivity)
        linarith
    _ ≤ 2 ^ 19 * A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
          (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
          ((J : ℝ) + 1) *
            Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by
        have ha1 : 0 ≤ (t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) := by positivity
        have ha2 : 0 ≤ (t : ℝ) / Real.sqrt (q.totient : ℝ) := by positivity
        have ha3 : 0 ≤ Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) := by positivity
        have ha4 : 0 ≤ ((J : ℝ) + 1) * Real.sqrt ((t : ℝ) * (q : ℝ) *
            Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) := by positivity
        calc 2 ^ 16 * A ^ 2 * _
            ≤ 2 ^ 16 * A ^ 2 * (8 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
                (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
                ((J : ℝ) + 1) * Real.sqrt ((t : ℝ) * (q : ℝ) *
                  Real.log (2 + 2 * (t : ℝ) / (q : ℝ))))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 ^ 19 * A ^ 2 * _ := by ring

/-! ### Combined dyadic bilinear estimate -/

/-- **Dyadic Whitney bilinear prime-block estimate**: for any dyadic block $2^k \le t$ with
$k \ge 4$, any refinement depth $J \le k$, and any reduced rational phase $a / q$ ($q \ge 1$), the
bilinear sum over $2^k < p \le 2 \cdot 2^k$ and $1 \le n \le \lfloor t / p \rfloor$ satisfies the
combined base, refinement, and residual cell upper bound. -/
theorem exists_dyadic_prime_div_le :
    ∃ C > 0, ∀ ⦃A : ℝ⦄ ⦃f : ℕ → ℂ⦄ ⦃k J q t : ℕ⦄ ⦃a : ℤ⦄,
      IsMontgomeryVaughanClass A f → 4 ≤ k → J ≤ k → 1 ≤ q → IsCoprime a (q : ℤ) →
      2 ^ k ≤ t →
      ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          f p * (Real.log (p : ℝ) : ℂ) *
            ∑ n ∈ Finset.Ioc 0 (t / p),
              f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
        C * A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
          (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
          ((J : ℝ) + 1) * Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) +
          (if J < k then ((t : ℝ) / (2 ^ J : ℝ)) *
            (if (2 ^ (k - J)) ^ 3 < 2 ^ k then Real.log (2 * (2 ^ k : ℝ)) else 1) else 0)) := by
  obtain ⟨C_rem, hCrem_pos, hrem⟩ := whitney_rem_cell_sum_le
  refine ⟨2 ^ 20 + C_rem, by positivity, fun {A f k J q t a} hf hk hJk hq hcop hkt ↦ ?_⟩
  have hA_nn : 0 ≤ A := hf.pos.le
  let G : ℕ → ℕ → ℂ := fun p n ↦
    f p * (Real.log (p : ℝ) : ℂ) *
      (f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))))
  have hrew : ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
        f p * (Real.log (p : ℝ) : ℂ) *
          ∑ n ∈ Finset.Ioc 0 (t / p),
            f n * CircleMethod.stdExp ((p : ℝ) * (n : ℝ) * ((a : ℝ) / (q : ℝ))) =
      ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
        ∑ n ∈ Finset.Ioc 0 (t / p), G p n := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hrew, whitney_decomp k J t hJk G]
  have hbase := whitney_base_bound (a := a) hf hk hq hcop hkt
  have hlong := whitney_long_levels_bound (a := a) hf hk hJk hq hcop hkt
  have hlog_nn : 0 ≤ Real.log (2 + 2 * (t : ℝ) / (q : ℝ)) := Real.log_nonneg (by
    have : 0 ≤ 2 * (t : ℝ) / (q : ℝ) := by positivity
    linarith)
  have hbase_adj :
      2 ^ 16 * A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
          (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
          Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) ≤
        2 ^ 16 * A ^ 2 * ((t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
          (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
          ((J : ℝ) + 1) *
            Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) ≤
        ((J : ℝ) + 1) * Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ))) :=
      le_mul_of_one_le_left (by positivity) (by linarith [show (0 : ℝ) ≤ J by positivity])
    linarith
  have hrem_bd :
      ‖if J < k then ∑ r ∈ Finset.range (2 ^ J), whitneyRemSum k J r t G else 0‖ ≤
        C_rem * A ^ 2 *
          (if J < k then ((t : ℝ) / (2 ^ J : ℝ)) *
            (if (2 ^ (k - J)) ^ 3 < 2 ^ k then Real.log (2 * (2 ^ k : ℝ)) else 1) else 0) := by
    by_cases hlt : J < k
    · simp only [hlt, ↓reduceIte]
      have hsub := hrem (a := a) (q := q) hf hk hlt hkt
      rw [← whitneyStep_def k J]
      calc ‖∑ r ∈ Finset.range (2 ^ J), whitneyRemSum k J r t G‖
          ≤ C_rem * A ^ 2 * ((t : ℝ) / (2 ^ J : ℝ)) *
              (if (whitneyStep k J) ^ 3 < 2 ^ k then Real.log (2 * (2 ^ k : ℝ)) else 1) := hsub
        _ = C_rem * A ^ 2 * (((t : ℝ) / (2 ^ J : ℝ)) *
              (if (whitneyStep k J) ^ 3 < 2 ^ k then Real.log (2 * (2 ^ k : ℝ)) else 1)) := by
            ring
    · simp [hlt]
  have htri : ‖(∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          ∑ n ∈ Finset.Ioc 0 (t / (2 * 2 ^ k)), G p n) +
        (∑ j ∈ Finset.Icc 1 J, ∑ m ∈ Finset.range (2 ^ (j - 1)),
          ∑ p ∈ whitneyPrimeSet k j m, ∑ n ∈ whitneyIntSet k j m t, G p n) +
        (if J < k then ∑ r ∈ Finset.range (2 ^ J), whitneyRemSum k J r t G else 0)‖ ≤
      ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
          ∑ n ∈ Finset.Ioc 0 (t / (2 * 2 ^ k)), G p n‖ +
        ‖∑ j ∈ Finset.Icc 1 J, ∑ m ∈ Finset.range (2 ^ (j - 1)),
          ∑ p ∈ whitneyPrimeSet k j m, ∑ n ∈ whitneyIntSet k j m t, G p n‖ +
        ‖if J < k then ∑ r ∈ Finset.range (2 ^ J), whitneyRemSum k J r t G else 0‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  set M_term : ℝ := (t : ℝ) * Real.sqrt ((k + 1 : ℝ) / (2 ^ k : ℝ)) +
      (t : ℝ) / Real.sqrt (q.totient : ℝ) + Real.sqrt ((t : ℝ) * (2 ^ k : ℝ)) +
      ((J : ℝ) + 1) * Real.sqrt ((t : ℝ) * (q : ℝ) * Real.log (2 + 2 * (t : ℝ) / (q : ℝ)))
  set R_term : ℝ := if J < k then ((t : ℝ) / (2 ^ J : ℝ)) *
      (if (2 ^ (k - J)) ^ 3 < 2 ^ k then Real.log (2 * (2 ^ k : ℝ)) else 1) else 0
  have hmain_nn : 0 ≤ M_term := by dsimp [M_term]; positivity
  have hrem_nn : 0 ≤ R_term := by
    dsimp [R_term]
    split_ifs
    · have hlog_nn : 0 ≤ Real.log (2 * (2 ^ k : ℝ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
        linarith)
      positivity
    · exact mul_nonneg (by positivity) zero_le_one
    · exact le_rfl
  calc ‖_‖
      ≤ 2 ^ 16 * A ^ 2 * M_term + 2 ^ 19 * A ^ 2 * M_term + C_rem * A ^ 2 * R_term :=
        htri.trans (add_le_add (add_le_add (hbase.trans hbase_adj) hlong) hrem_bd)
    _ ≤ 2 ^ 20 * A ^ 2 * (M_term + R_term) + C_rem * A ^ 2 * (M_term + R_term) := by
        have hM_le : A ^ 2 * M_term ≤ A ^ 2 * (M_term + R_term) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrem_nn) (sq_nonneg A)
        have hR_le : A ^ 2 * R_term ≤ A ^ 2 * (M_term + R_term) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmain_nn) (sq_nonneg A)
        have hsum_coef : (2 ^ 16 : ℝ) + 2 ^ 19 ≤ 2 ^ 20 := by norm_num
        have hA2M_nn : 0 ≤ A ^ 2 * M_term := mul_nonneg (sq_nonneg A) hmain_nn
        calc 2 ^ 16 * A ^ 2 * M_term + 2 ^ 19 * A ^ 2 * M_term + C_rem * A ^ 2 * R_term
            = (2 ^ 16 + 2 ^ 19) * (A ^ 2 * M_term) + C_rem * (A ^ 2 * R_term) := by ring
          _ ≤ 2 ^ 20 * (A ^ 2 * M_term) + C_rem * (A ^ 2 * R_term) :=
              add_le_add (mul_le_mul_of_nonneg_right hsum_coef hA2M_nn) le_rfl
          _ ≤ 2 ^ 20 * (A ^ 2 * (M_term + R_term)) + C_rem * (A ^ 2 * (M_term + R_term)) :=
              add_le_add (mul_le_mul_of_nonneg_left hM_le (by positivity))
                (mul_le_mul_of_nonneg_left hR_le hCrem_pos.le)
          _ = 2 ^ 20 * A ^ 2 * (M_term + R_term) + C_rem * A ^ 2 * (M_term + R_term) := by ring
    _ = (2 ^ 20 + C_rem) * A ^ 2 * (M_term + R_term) := by ring

end Papers.arxiv_2609_11070


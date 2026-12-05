module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Md Rabiul Islam Khan, Veli
   Mäkinen, "Quantum Pattern Matching in Generalised Degenerate Strings", arXiv:2603.16297,
   https://arxiv.org/abs/2603.16297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16297.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Inequalities for Quantum Pattern Matching in GD Strings

Formalizes Appendix A, Lemma 3 of `arXiv:2603.16297`, its corollary used
in the proof of Theorem 1, and elementary geometric/logarithmic
amplification bounds used to control nested Grover error budgets.

## Main results

* `sum_sqrt_segment_size_le_shape`, `sum_sqrt_segment_size_le`: Appendix A, Lemma 3: `∑ i,
  √(|T[i]| * k_i) ≤ √(n * N)`.
* `sqrt_mul_sum_sqrt_segment_size_le_shape`, `sqrt_mul_sum_sqrt_segment_size_le`:
  `√m * ∑ i, √(|T[i]| * k_i) ≤ √(m * n * N)`.
* `three_fourths_pow_log_le`: `(3 / 4) ^ (3 * (Nat.log 2 M + 1)) ≤ M⁻¹`.
-/

public section

namespace Papers.arxiv_2603_16297

open Finset Real

universe u

/-! ### Appendix A, Lemma 3 -/

/-- **Appendix A, Lemma 3**: for any GD shape `sh` with `n` segments and
total size `N = ∑ i, |T[i]| * k_i`, we have `∑ i, √(|T[i]| * k_i) ≤ √(n * N)`. -/
theorem sum_sqrt_segment_size_le_shape (sh : GDShape) :
    ∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) ≤
      Real.sqrt ((sh.numSegments : ℝ) * sh.size) := by
  have hcs :
      (∑ i : Fin sh.numSegments,
        (1 : ℝ) * Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)) ^ 2 ≤
        (∑ _i : Fin sh.numSegments, (1 : ℝ) ^ 2) *
          (∑ i : Fin sh.numSegments,
            (Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ))
      (fun i => Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width))
  have h1 : ∑ _i : Fin sh.numSegments, (1 : ℝ) ^ 2 = (sh.numSegments : ℝ) := by
    simp
  have h2 :
      ∑ i : Fin sh.numSegments, (Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)) ^ 2 =
        (sh.size : ℝ) := by
    rw [GDShape.size_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.sq_sqrt (by positivity)
  have hsq :
      (∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)) ^ 2 ≤
        (sh.numSegments : ℝ) * sh.size := by
    rw [h1, h2] at hcs
    simp only [one_mul] at hcs
    exact hcs
  exact Real.le_sqrt_of_sq_le hsq

/-- **Appendix A, Lemma 3**: for any GD string `T` with `n` segments and
total size `N = ∑ i, |T[i]| * k_i`, we have `∑ i, √(|T[i]| * k_i) ≤ √(n * N)`. -/
theorem sum_sqrt_segment_size_le {α : Type u} (T : GDString α) :
    ∑ i : Fin T.numSegments, Real.sqrt (((T.segments i).card : ℝ) * (T.segments i).width) ≤
      Real.sqrt ((T.numSegments : ℝ) * T.size) :=
  sum_sqrt_segment_size_le_shape T.shape

/-- Complexity bound combining the outer `√m` search with Appendix A, Lemma 3:
`√m * ∑ i, √(|T[i]| * k_i) ≤ √(m * n * N)`. -/
theorem sqrt_mul_sum_sqrt_segment_size_le_shape (m : ℕ) (sh : GDShape) :
    Real.sqrt (m : ℝ) *
        ∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width) ≤
      Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by
  calc
    Real.sqrt (m : ℝ) *
        ∑ i : Fin sh.numSegments, Real.sqrt (((sh.seg i).card : ℝ) * (sh.seg i).width)
      ≤ Real.sqrt (m : ℝ) * Real.sqrt ((sh.numSegments : ℝ) * sh.size) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_segment_size_le_shape sh) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((m : ℝ) * ((sh.numSegments : ℝ) * sh.size)) :=
        (Real.sqrt_mul (Nat.cast_nonneg m) _).symm
    _ = Real.sqrt ((m : ℝ) * sh.numSegments * sh.size) := by ring_nf

/-- Complexity bound for a GD string `T`: `√m * ∑ i, √(|T[i]| * k_i) ≤ √(m * n * N)`. -/
theorem sqrt_mul_sum_sqrt_segment_size_le {α : Type u} (m : ℕ) (T : GDString α) :
    Real.sqrt (m : ℝ) *
        ∑ i : Fin T.numSegments, Real.sqrt (((T.segments i).card : ℝ) * (T.segments i).width) ≤
      Real.sqrt ((m : ℝ) * T.numSegments * T.size) :=
  sqrt_mul_sum_sqrt_segment_size_le_shape m T.shape

/-! ### Amplification and Logarithmic Helper Bounds -/

/-- `(3 / 4) ^ (3 * k) ≤ (1 / 2) ^ k` since `(3 / 4) ^ 3 = 27 / 64 ≤ 1 / 2`. -/
theorem three_fourths_pow_three_mul_le (k : ℕ) :
    ((3 : ℝ) / 4) ^ (3 * k) ≤ ((1 : ℝ) / 2) ^ k := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) k

/-- Choosing `3 * (Nat.log 2 M + 1)` repetitions drives `(3 / 4) ^ r` below `1 / M`. -/
theorem three_fourths_pow_log_le {M : ℕ} (hM : 0 < M) :
    ((3 : ℝ) / 4) ^ (3 * (Nat.log 2 M + 1)) ≤ (M : ℝ)⁻¹ := by
  have hpow : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hpowR : (M : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 M + 1)) := by
    exact_mod_cast hpow.le
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  calc
    ((3 : ℝ) / 4) ^ (3 * (Nat.log 2 M + 1))
      ≤ ((1 : ℝ) / 2) ^ (Nat.log 2 M + 1) := three_fourths_pow_three_mul_le _
    _ = ((2 : ℝ) ^ (Nat.log 2 M + 1))⁻¹ := by
        rw [one_div, inv_pow]
    _ ≤ (M : ℝ)⁻¹ := inv_anti₀ hMpos hpowR

/-- For `k > 0`, `⌊√k⌋ + 1 ≤ 2 √k`. -/
theorem nat_sqrt_add_one_le_two_sqrt {k : ℕ} (hk : 0 < k) :
    ((Nat.sqrt k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt k := by
  have h1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have h2 : (Nat.sqrt k : ℝ) ≤ Real.sqrt k := Real.nat_sqrt_le_real_sqrt
  push_cast
  linarith

/-- Binary logarithm of a product: `Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem nat_log_mul_le (a b : ℕ) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hlt_a : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hlt_b : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have hlt_ab : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc
      a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt_a hlt_b
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← pow_add]; ring_nf
  have hlog : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
    Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha.ne' hb.ne') hlt_ab
  omega

/-- Binary logarithm of a power: `Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1)`. -/
theorem nat_log_pow_le (a k : ℕ) :
    Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_pow hk.ne']; simp
  have hlt : a ^ k < 2 ^ (k * (Nat.log 2 a + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) a) hk.ne'
  exact le_of_lt (Nat.log_lt_of_lt_pow (pow_ne_zero k ha.ne') hlt)

/-- For every `x : ℕ`, `Nat.log 2 x ≤ x`. -/
theorem nat_log_le_self (x : ℕ) : Nat.log 2 x ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have h : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx.ne'
  have h2 : Nat.log 2 x < 2 ^ Nat.log 2 x := Nat.lt_two_pow_self
  omega

end Papers.arxiv_2603_16297

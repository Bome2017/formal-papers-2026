module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aung Phone Maw, "Revisiting an infinitely
   nested radical", arXiv:2602.07122, https://arxiv.org/abs/2602.07122v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07122.Identities

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Boundary Counterexamples for `arXiv:2602.07122` (`README.md#formalization-notes`)

This module establishes the concrete boundary counterexamples accompanying
`README.md#formalization-notes`:

1. **Line 86 display note (`counterexample_line86_typo`)**: at depth 2 of the formal iteration for
   Identity 1, writing `F(x + n₂)` instead of the cumulative shift `F(x + n₁ + n₂)` does not equal
   `x` for the concrete parameters `x = 3`, `a = 0`, `n₁ = 1`, `n₂ = 3` of Corollary 4.
2. **Sign necessity (`counterexample_prop1_negative_x`, `counterexample_prop3_negative_x`)**:
   Propositions 1 and 3 state formal identities `x = √(⋯)` "for all `x`", which over `ℝ` requires
   `x ≥ 0` because principal square roots are nonnegative.
3. **Vijayaraghavan-type superexponential tail sensitivity
   (`counterexample_prop1_superexp_zero_tail`, `counterexample_prop2_superexp_zero_tail`,
   `counterexample_prop3_superexp_zero_tail`)**: Propositions 1–3 hold unconditionally as finite
   formal substitutions `F(x + ∑_{i < N} n_i)`, whereas interpreting the infinite nested radicals
   analytically via zero-terminated truncations requires an asymptotic growth condition: even for
   strictly positive parameters `x > 0`, `n_k > 0`, and positive layer constants and multipliers,
   superexponentially decaying shifts produce convergent infinite nested radicals whose limits are
   strictly smaller than `x` (or `x ^ 2`).

## Main declarations

* `Papers.arxiv_2602_07122.counterexample_line86_typo`
* `Papers.arxiv_2602_07122.counterexample_prop1_negative_x`
* `Papers.arxiv_2602_07122.counterexample_prop1_superexp_zero_tail`
* `Papers.arxiv_2602_07122.counterexample_prop2_superexp_zero_tail`
* `Papers.arxiv_2602_07122.counterexample_prop3_negative_x`
* `Papers.arxiv_2602_07122.counterexample_prop3_superexp_zero_tail`

## Source correspondence

* `main.tex` (`arXiv:2602.07122`):
  - Line 86 (`F(x + n_2)` vs. `F(x + n_1 + n_2)`): `counterexample_line86_typo`.
  - Proposition 1 (`\label{identity1}`, lines 93–99): `counterexample_prop1_negative_x`,
    `counterexample_prop1_superexp_zero_tail`.
  - Proposition 2 (`\label{identity2}`, lines 115–121): `counterexample_prop2_superexp_zero_tail`.
  - Proposition 3 (`\label{identity3}`, lines 137–142): `counterexample_prop3_negative_x`,
    `counterexample_prop3_superexp_zero_tail`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2602_07122

/-- Display note on line 86 of `main.tex`: with `x = 3`, `a = 0`, `n 0 = 1`, `n 1 = 3` (the exact
parameters of Corollary 4), substituting `F(x + n 1) = 6` at depth 2 instead of the cumulative sum
`F(x + n 0 + n 1) = 7` yields `√(1 + 2 * √15) ≠ 3`. -/
theorem counterexample_line86_typo :
    let x : ℝ := 3
    let a : ℕ → ℝ := fun _ ↦ 0
    let n : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 1
    √(n 0 ^ 2 + a 0 * n 0 + a 0 * x +
      (x - n 0 - a 0) *
        √(n 1 ^ 2 + a 1 * n 1 + a 1 * (x + n 0) +
          (x + n 0 - n 1 - a 1) * (x + n 1))) ≠ x := by
  dsimp only
  push_cast
  intro h
  have h1 : (2 * (0 : ℝ) + 1) ^ 2 + 0 * (2 * 0 + 1) + 0 * 3 +
      (3 - (2 * 0 + 1) - 0) * √((2 * (1 : ℝ) + 1) ^ 2 + 0 * (2 * 1 + 1) + 0 * (3 + (2 * 0 + 1)) +
        (3 + (2 * 0 + 1) - (2 * 1 + 1) - 0) * (3 + (2 * 1 + 1))) = 1 + 2 * √15 := by
    norm_num
  rw [h1] at h
  have hsq : 1 + 2 * √15 = 3 ^ 2 := (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mp h
  have h15 : √15 = 4 := by linarith
  have h15_sq : (15 : ℝ) = 4 ^ 2 :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mp h15
  norm_num at h15_sq

/-- Sign necessity in Proposition 1: for `x = -1 < 0`, `a = 0`, `n = 4`, every positive-depth
iterate `ramanujanIter a n (-1) N t` (`N ≥ 1`) is nonnegative (`≥ 0`), so neither the exact finite
evaluation nor any positive-depth truncation can equal `x = -1`. -/
theorem counterexample_prop1_negative_x :
    ∃ (a n : ℕ → ℝ) (x : ℝ), x < 0 ∧
      ∀ N ≥ 1, ∀ t : ℝ, ramanujanIter a n x N t ≠ x := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 4, -1, by norm_num, ?_⟩
  intro N hN t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hnn : 0 ≤ ramanujanIter (fun _ ↦ 0) (fun _ ↦ 4) (-1) (m + 1) t := by
    rw [ramanujanIter_succ]
    exact Real.sqrt_nonneg _
  linarith

private lemma add_one_le_two_pow (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    omega

private lemma sum_geom_two_pow_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 9) (k : ℕ) :
    ∑ i ∈ Finset.range k, r ^ (2 ^ i) < 1 := by
  have hterm : ∀ i ∈ Finset.range k, r ^ (2 ^ i) ≤ (1 / 9 : ℝ) ^ (i + 1) := by
    intro i _
    calc
      r ^ (2 ^ i) ≤ (1 / 9 : ℝ) ^ (2 ^ i) := pow_le_pow_left₀ hr0 hr1 _
      _ ≤ (1 / 9 : ℝ) ^ (i + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (add_one_le_two_pow i)
  have hgeom : ∑ i ∈ Finset.range k, (1 / 9 : ℝ) ^ (i + 1) < 1 := by
    have hsum :
        (∑ i ∈ Finset.range k, (1 / 9 : ℝ) ^ (i + 1)) =
          (1 / 9 : ℝ) * ∑ i ∈ Finset.range k, (1 / 9 : ℝ) ^ i := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hsum, geom_sum_eq (by norm_num : (1 / 9 : ℝ) ≠ 1)]
    have hpow : 0 ≤ (1 / 9 : ℝ) ^ k := by positivity
    have hcalc : (1 / 9 : ℝ) * (((1 / 9 : ℝ) ^ k - 1) / (1 / 9 - 1)) =
        (1 - (1 / 9 : ℝ) ^ k) / 8 := by ring
    rw [hcalc]
    linarith
  exact (Finset.sum_le_sum hterm).trans_lt hgeom

private lemma nestedSqrt_upper_of_step {a b M : ℕ → ℝ}
    (hM : ∀ k, 0 ≤ M k) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, a k + b k * M (k + 1) ≤ M k ^ 2) :
    ∀ N k, Real.nestedSqrt (fun j ↦ a (k + j)) (fun j ↦ b (k + j)) N 0 ≤ M k
  | 0, k => by
    rw [Real.nestedSqrt_zero]
    exact hM k
  | N + 1, k => by
    rw [Real.nestedSqrt_succ]
    simp only [Nat.add_zero]
    have hih :
        Real.nestedSqrt (fun j ↦ a (k + 1 + j)) (fun j ↦ b (k + 1 + j)) N 0 ≤ M (k + 1) :=
      nestedSqrt_upper_of_step hM hb hstep N (k + 1)
    have heq :
        Real.nestedSqrt (fun j ↦ a (k + (j + 1))) (fun j ↦ b (k + (j + 1))) N 0 =
          Real.nestedSqrt (fun j ↦ a (k + 1 + j)) (fun j ↦ b (k + 1 + j)) N 0 := by
      congr 1 <;> ext j <;> ring_nf
    rw [heq, Real.sqrt_le_left (hM k)]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hih (hb k)) (a k)).trans (hstep k)

private lemma nestedRadical_upper_of_step {α : ℝ} (hα : 0 ≤ α) {a b M : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hM : ∀ k, 0 ≤ M k)
    (hstep : ∀ k, (a k + b k * M (k + 1)) ^ α ≤ M k) :
    ∀ N k, Real.nestedRadical α (fun j ↦ a (k + j)) (fun j ↦ b (k + j)) N 0 ≤ M k
  | 0, k => by
    rw [Real.nestedRadical_zero]
    exact hM k
  | N + 1, k => by
    rw [Real.nestedRadical_succ]
    simp only [Nat.add_zero]
    have hih :
        Real.nestedRadical α (fun j ↦ a (k + 1 + j)) (fun j ↦ b (k + 1 + j)) N 0 ≤ M (k + 1) :=
      nestedRadical_upper_of_step hα ha hb hM hstep N (k + 1)
    have heq :
        Real.nestedRadical α (fun j ↦ a (k + (j + 1))) (fun j ↦ b (k + (j + 1))) N 0 =
          Real.nestedRadical α (fun j ↦ a (k + 1 + j)) (fun j ↦ b (k + 1 + j)) N 0 := by
      congr 1 <;> ext j <;> ring_nf
    have hnn : 0 ≤ Real.nestedRadical α (fun j ↦ a (k + 1 + j)) (fun j ↦ b (k + 1 + j)) N 0 :=
      Real.nestedRadical_nonneg (fun j ↦ ha (k + 1 + j)) (fun j ↦ hb (k + 1 + j)) N le_rfl
    rw [heq]
    refine (Real.rpow_le_rpow (add_nonneg (ha k) (mul_nonneg (hb k) hnn)) ?_ hα).trans (hstep k)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hih (hb k)) (a k)

/-- Tail-sensitivity counterexample for Proposition 1: with `x = 2 > 0`,
`a k = 0`, and `n k = (1 / 9) ^ (2 ^ k) > 0`, all layer constants and multipliers in Identity 1 are
strictly positive and every finite exact evaluation equals `2`, yet the zero-terminated nested
radicals `ramanujanIter a n 2 N 0` converge to a finite limit `L ≤ 4 / 3 < 2`. -/
theorem counterexample_prop1_superexp_zero_tail :
    ∃ (a n : ℕ → ℝ) (x : ℝ),
      0 < x ∧ (∀ k, 0 ≤ a k) ∧ (∀ k, 0 < n k) ∧
      (∀ k, 0 < ramanujanConst a n x k) ∧ (∀ k, 0 < ramanujanCoeff a n x k) ∧
      (∀ N, ramanujanIter a n x N (partialSum x n N) = x) ∧
      ∃ L : ℝ, L < x ∧ Tendsto (fun N ↦ ramanujanIter a n x N 0) atTop (𝓝 L) := by
  let a : ℕ → ℝ := fun _ ↦ 0
  let n : ℕ → ℝ := fun k ↦ (1 / 9 : ℝ) ^ (2 ^ k)
  let x : ℝ := 2
  let M : ℕ → ℝ := fun k ↦ 4 * (1 / 3 : ℝ) ^ (2 ^ k)
  have hn_pos : ∀ k, 0 < n k := fun k ↦ by positivity
  have hn_le : ∀ k, n k ≤ 1 / 9 := fun k ↦ by
    dsimp [n]
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 9) (by norm_num)
      (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
    simpa only [pow_one] using hpow
  have hps_ge : ∀ k, 2 ≤ partialSum x n k := fun k ↦ by
    rw [partialSum_def]
    have hsum : 0 ≤ ∑ i ∈ Finset.range k, n i := Finset.sum_nonneg fun i _ ↦ (hn_pos i).le
    linarith
  have hps_lt : ∀ k, partialSum x n k < 3 := fun k ↦ by
    rw [partialSum_def]
    have hsum : ∑ i ∈ Finset.range k, n i < 1 :=
      sum_geom_two_pow_lt (by positivity) le_rfl k
    linarith
  have hconst_pos : ∀ k, 0 < ramanujanConst a n x k := fun k ↦ by
    rw [ramanujanConst_def]
    dsimp [a]
    have := sq_pos_of_pos (hn_pos k)
    linarith
  have hcoeff_pos : ∀ k, 0 < ramanujanCoeff a n x k := fun k ↦ by
    rw [ramanujanCoeff_def]
    dsimp [a]
    linarith [hps_ge k, hn_le k]
  have hM_step : ∀ k, ramanujanConst a n x k + ramanujanCoeff a n x k * M (k + 1) ≤ M k ^ 2 := by
    intro k
    have h9 : (1 / 9 : ℝ) ^ (2 ^ k) = ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h3_succ : (1 / 3 : ℝ) ^ (2 ^ (k + 1)) = ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    set u := ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2
    have hu_pos : 0 < u := by positivity
    have hu_le_one : u ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    have hc1 : ramanujanConst a n x k ≤ u := by
      rw [ramanujanConst_def]
      dsimp [a, n]
      rw [h9]
      nlinarith
    have hc2 : ramanujanCoeff a n x k ≤ 3 := by
      rw [ramanujanCoeff_def]
      dsimp [a]
      linarith [hps_lt k, (hn_pos k).le]
    have hM1 : M (k + 1) = 4 * u := by
      dsimp [M]
      rw [h3_succ]
    have hMk2 : M k ^ 2 = 16 * u := by
      dsimp [M, u]
      ring
    rw [hM1, hMk2]
    nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 4 * u)]
  have hbound : ∀ N, ramanujanIter a n x N 0 ≤ 4 / 3 := by
    intro N
    rw [ramanujanIter_def]
    have h0 := nestedSqrt_upper_of_step (fun k ↦ by positivity) (fun k ↦ (hcoeff_pos k).le)
      hM_step N 0
    have hM0 : M 0 = 4 / 3 := by norm_num [M]
    simpa [hM0] using h0
  have hmono : Monotone (fun N ↦ ramanujanIter a n x N 0) := by
    simpa only [ramanujanIter_def] using
      Real.nestedSqrt_mono_depth (fun k ↦ (hconst_pos k).le) (fun k ↦ (hcoeff_pos k).le)
  have hbdd : BddAbove (Set.range fun N ↦ ramanujanIter a n x N 0) :=
    ⟨4 / 3, by rintro _ ⟨N, rfl⟩; exact hbound N⟩
  refine ⟨a, n, x, by norm_num, fun _ ↦ le_rfl, hn_pos, hconst_pos, hcoeff_pos,
    fun N ↦ proposition_one_exact a n x N (fun k _ ↦ by linarith [hps_ge k]),
    ⨆ N, ramanujanIter a n x N 0, ?_, tendsto_atTop_ciSup hmono hbdd⟩
  exact (ciSup_le hbound).trans_lt (by norm_num [x])

/-- Tail-sensitivity counterexample for Proposition 2: with `x = 3 > 0`
(`x ^ 2 = 9`) and `n k = (1 / 27) ^ (2 ^ k) > 0`, all layer constants and multipliers in Identity 2
are strictly positive and every finite exact evaluation equals `9`, yet the zero-terminated nested
radicals `degreeThreeIter n 3 N 0` converge to a finite limit `L ≤ 25 / 9 < 9`. -/
theorem counterexample_prop2_superexp_zero_tail :
    ∃ (n : ℕ → ℝ) (x : ℝ),
      0 < x ∧ (∀ k, 0 < n k) ∧
      (∀ k, 0 < degreeThreeConst n x k) ∧ (∀ k, 0 < degreeThreeCoeff n x k) ∧
      (∀ N, degreeThreeIter n x N ((partialSum x n N) ^ 2) = x ^ 2) ∧
      ∃ L : ℝ, L < x ^ 2 ∧ Tendsto (fun N ↦ degreeThreeIter n x N 0) atTop (𝓝 L) := by
  let n : ℕ → ℝ := fun k ↦ (1 / 27 : ℝ) ^ (2 ^ k)
  let x : ℝ := 3
  let m : ℕ → ℝ := fun k ↦ 5 * (1 / 3 : ℝ) ^ (2 ^ k)
  let M : ℕ → ℝ := fun k ↦ m k ^ 2
  have hn_pos : ∀ k, 0 < n k := fun k ↦ by positivity
  have hn_le : ∀ k, n k ≤ 1 / 27 := fun k ↦ by
    dsimp [n]
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 27) (by norm_num)
      (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
    simpa only [pow_one] using hpow
  have hps_ge : ∀ k, 3 ≤ partialSum x n k := fun k ↦ by
    rw [partialSum_def]
    have hsum : 0 ≤ ∑ i ∈ Finset.range k, n i := Finset.sum_nonneg fun i _ ↦ (hn_pos i).le
    linarith
  have hps_lt : ∀ k, partialSum x n k < 4 := fun k ↦ by
    rw [partialSum_def]
    have hsum : ∑ i ∈ Finset.range k, n i < 1 :=
      sum_geom_two_pow_lt (by positivity) (by norm_num) k
    linarith
  have hconst_pos : ∀ k, 0 < degreeThreeConst n x k := fun k ↦ by
    rw [degreeThreeConst_def]
    have h1 : 0 < n k ^ 3 := pow_pos (hn_pos k) 3
    have h2 : 0 < n k ^ 2 := sq_pos_of_pos (hn_pos k)
    have h3 : 0 < partialSum x n k := by linarith [hps_ge k]
    positivity
  have hcoeff_pos : ∀ k, 0 < degreeThreeCoeff n x k := fun k ↦ by
    rw [degreeThreeCoeff_def]
    linarith [hps_ge k, hn_le k]
  have hM_step :
      ∀ k, (degreeThreeConst n x k + degreeThreeCoeff n x k * M (k + 1)) ^ (2 / 3 : ℝ) ≤ M k := by
    intro k
    have hm_nn : 0 ≤ m k := by positivity
    have h27 : (1 / 27 : ℝ) ^ (2 ^ k) = ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h3_succ : (1 / 3 : ℝ) ^ (2 ^ (k + 1)) = ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    set r := (1 / 3 : ℝ) ^ (2 ^ k)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hnk_le : n k ≤ r ^ 3 := by
      dsimp [n]
      rw [h27]
    have hr6_le : r ^ 6 ≤ r ^ 3 := by
      have : r ^ 6 = r ^ 3 * r ^ 3 := by ring
      rw [this]
      have hr3_le : r ^ 3 ≤ 1 := pow_le_one₀ hr_pos.le hr_le
      nlinarith [pow_pos hr_pos 3]
    have hr9_le : r ^ 9 ≤ r ^ 3 := by
      have : r ^ 9 = r ^ 6 * r ^ 3 := by ring
      rw [this]
      have hr6_le1 : r ^ 6 ≤ 1 := pow_le_one₀ hr_pos.le hr_le
      nlinarith [pow_pos hr_pos 3]
    have hr4_le : r ^ 4 ≤ r ^ 3 := by
      have : r ^ 4 = r * r ^ 3 := by ring
      rw [this]
      nlinarith [pow_pos hr_pos 3]
    have hc1 : degreeThreeConst n x k ≤ 14 * r ^ 3 := by
      rw [degreeThreeConst_def]
      have hps4 : partialSum x n k ≤ 4 := (hps_lt k).le
      have hn3 : n k ^ 3 ≤ r ^ 9 := by
        calc
          n k ^ 3 ≤ (r ^ 3) ^ 3 := pow_le_pow_left₀ (hn_pos k).le hnk_le 3
          _ = r ^ 9 := by ring
      have hn2 : n k ^ 2 ≤ r ^ 6 := by
        calc
          n k ^ 2 ≤ (r ^ 3) ^ 2 := pow_le_pow_left₀ (hn_pos k).le hnk_le 2
          _ = r ^ 6 := by ring
      have hmul : 3 * n k ^ 2 * partialSum x n k ≤ 12 * r ^ 6 := by
        nlinarith [sq_nonneg (n k)]
      linarith
    have hc2 : degreeThreeCoeff n x k * M (k + 1) ≤ 100 * r ^ 3 := by
      have hcf4 : degreeThreeCoeff n x k ≤ 4 := by
        rw [degreeThreeCoeff_def]
        linarith [hps_lt k, (hn_pos k).le]
      have hM1 : M (k + 1) = 25 * r ^ 4 := by
        dsimp [M, m]
        rw [h3_succ]
        ring
      rw [hM1]
      nlinarith [pow_pos hr_pos 4]
    have hcube_le :
        degreeThreeConst n x k + degreeThreeCoeff n x k * M (k + 1) ≤ m k ^ 3 := by
      have hmk3 : m k ^ 3 = 125 * r ^ 3 := by
        dsimp [m]
        ring
      rw [hmk3]
      linarith [pow_pos hr_pos 3]
    have hrad_nn : 0 ≤ degreeThreeConst n x k + degreeThreeCoeff n x k * M (k + 1) :=
      add_nonneg (hconst_pos k).le (mul_nonneg (hcoeff_pos k).le (sq_nonneg _))
    calc
      (degreeThreeConst n x k + degreeThreeCoeff n x k * M (k + 1)) ^ (2 / 3 : ℝ)
          ≤ (m k ^ 3) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hrad_nn hcube_le (by norm_num)
      _ = M k := by
        dsimp [M]
        rw [← Real.rpow_natCast (m k) 3, ← Real.rpow_mul hm_nn]
        norm_num
  have hbound : ∀ N, degreeThreeIter n x N 0 ≤ 25 / 9 := by
    intro N
    rw [degreeThreeIter_def]
    have h0 :
        Real.nestedRadical (2 / 3 : ℝ) (degreeThreeConst n x) (degreeThreeCoeff n x) N 0 ≤ M 0 := by
      simpa using nestedRadical_upper_of_step (by norm_num) (fun k ↦ (hconst_pos k).le)
        (fun k ↦ (hcoeff_pos k).le) (fun k ↦ sq_nonneg _) hM_step N 0
    have hM0 : M 0 = 25 / 9 := by norm_num [M, m]
    exact hM0 ▸ h0
  have hmono : Monotone (fun N ↦ degreeThreeIter n x N 0) := by
    simpa only [degreeThreeIter_def] using
      Real.nestedRadical_mono_depth (α := (2 / 3 : ℝ)) (by norm_num)
        (fun k ↦ (hconst_pos k).le) (fun k ↦ (hcoeff_pos k).le)
  have hbdd : BddAbove (Set.range fun N ↦ degreeThreeIter n x N 0) :=
    ⟨25 / 9, by rintro _ ⟨N, rfl⟩; exact hbound N⟩
  refine ⟨n, x, by norm_num, hn_pos, hconst_pos, hcoeff_pos,
    fun N ↦ proposition_two_exact n x N (fun k _ ↦ by linarith [hps_ge k]),
    ⨆ N, degreeThreeIter n x N 0, ?_, tendsto_atTop_ciSup hmono hbdd⟩
  exact (ciSup_le hbound).trans_lt (by norm_num [x])

/-- Sign necessity in Proposition 3: for `x = -1 < 0`, `a = 1`, `n = 1`, every positive-depth
iterate `nestedSqrtIter a n (-1) N t` (`N ≥ 1`) is nonnegative (`≥ 0`), so it cannot equal `x = -1`.
-/
theorem counterexample_prop3_negative_x :
    ∃ (a n : ℕ → ℝ) (x : ℝ), x < 0 ∧ (∀ k, 0 < radicandSum x n k) ∧
      ∀ N ≥ 1, ∀ t : ℝ, nestedSqrtIter a n x N t ≠ x := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, -1, by norm_num, ?_, ?_⟩
  · intro k
    rw [radicandSum_def]
    have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1), (1 : ℝ) := by positivity
    linarith
  · intro N hN t
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hnn : 0 ≤ nestedSqrtIter (fun _ ↦ 1) (fun _ ↦ 1) (-1) (m + 1) t := by
      rw [nestedSqrtIter_def, Real.nestedSqrt_succ]
      exact Real.sqrt_nonneg _
    linarith

/-- Tail-sensitivity counterexample for Proposition 3: with `x = 2 > 0`,
`a k = (1 / 9) ^ (2 ^ k) > 0`, and `n k = (1 / 81) ^ (2 ^ k) > 0`, all radicands, layer constants,
and multipliers in Identity 3 are strictly positive and every finite exact evaluation equals `2`,
yet the zero-terminated nested radicals `nestedSqrtIter a n 2 N 0` converge to a finite limit
`L ≤ 4 / 3 < 2`. -/
theorem counterexample_prop3_superexp_zero_tail :
    ∃ (a n : ℕ → ℝ) (x : ℝ),
      0 < x ∧ (∀ k, 0 < a k) ∧ (∀ k, 0 < n k) ∧
      (∀ k, 0 < radicandSum x n k) ∧
      (∀ k, 0 < nestedSqrtConst a n x k) ∧ (∀ k, 0 < nestedSqrtCoeff a n x k) ∧
      (∀ N, nestedSqrtIter a n x N (nestedSqrtTrajectory x n N) = x) ∧
      ∃ L : ℝ, L < x ∧ Tendsto (fun N ↦ nestedSqrtIter a n x N 0) atTop (𝓝 L) := by
  let a : ℕ → ℝ := fun k ↦ (1 / 9 : ℝ) ^ (2 ^ k)
  let n : ℕ → ℝ := fun k ↦ (1 / 81 : ℝ) ^ (2 ^ k)
  let x : ℝ := 2
  let M : ℕ → ℝ := fun k ↦ 4 * (1 / 3 : ℝ) ^ (2 ^ k)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by positivity
  have hn_pos : ∀ k, 0 < n k := fun k ↦ by positivity
  have ha_le : ∀ k, a k ≤ 1 / 9 := fun k ↦ by
    dsimp [a]
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 9) (by norm_num)
      (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
    simpa only [pow_one] using hpow
  have hrad_ge : ∀ k, 4 ≤ radicandSum x n k := fun k ↦ by
    rw [radicandSum_def]
    have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1), n i := Finset.sum_nonneg fun i _ ↦ (hn_pos i).le
    norm_num [x]
    linarith
  have hrad_lt : ∀ k, radicandSum x n k < 5 := fun k ↦ by
    rw [radicandSum_def]
    have hsum : ∑ i ∈ Finset.range (k + 1), n i < 1 :=
      sum_geom_two_pow_lt (by positivity) (by norm_num) (k + 1)
    norm_num [x]
    linarith
  have hsh_ge : ∀ k, 2 ≤ shiftedSqrt x n k := fun k ↦ by
    rw [shiftedSqrt_def, Real.le_sqrt (by norm_num) (by linarith [hrad_ge k])]
    linarith [hrad_ge k]
  have hsh_lt : ∀ k, shiftedSqrt x n k < 3 := fun k ↦ by
    rw [shiftedSqrt_def, Real.sqrt_lt' (by norm_num)]
    linarith [hrad_lt k]
  have hconst_pos : ∀ k, 0 < nestedSqrtConst a n x k := fun k ↦ by
    rw [nestedSqrtConst_def]
    have h81 : n k = a k ^ 2 := by
      dsimp [a, n]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h81]
    have hak_lt : a k < 2 := by linarith [ha_le k]
    have hsh2 := hsh_ge k
    nlinarith [ha_pos k]
  have hcoeff_pos : ∀ k, 0 < nestedSqrtCoeff a n x k := fun k ↦ by
    rw [nestedSqrtCoeff_def]
    linarith [hsh_ge k, ha_le k]
  have hM_step :
      ∀ k, nestedSqrtConst a n x k + nestedSqrtCoeff a n x k * M (k + 1) ≤ M k ^ 2 := by
    intro k
    have h9 : (1 / 9 : ℝ) ^ (2 ^ k) = ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h3_succ : (1 / 3 : ℝ) ^ (2 ^ (k + 1)) = ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    set u := ((1 / 3 : ℝ) ^ (2 ^ k)) ^ 2
    have hu_pos : 0 < u := by positivity
    have hc1 : nestedSqrtConst a n x k ≤ 3 * u := by
      rw [nestedSqrtConst_def]
      have hak_u : a k = u := by
        dsimp [a, u]
        exact h9
      rw [hak_u]
      linarith [mul_le_mul_of_nonneg_left (hsh_lt k).le hu_pos.le, hn_pos k]
    have hc2 : nestedSqrtCoeff a n x k ≤ 3 := by
      rw [nestedSqrtCoeff_def]
      linarith [hsh_lt k, ha_pos k]
    have hM1 : M (k + 1) = 4 * u := by
      dsimp [M]
      rw [h3_succ]
    have hMk2 : M k ^ 2 = 16 * u := by
      dsimp [M, u]
      ring
    rw [hM1, hMk2]
    nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 4 * u)]
  have hbound : ∀ N, nestedSqrtIter a n x N 0 ≤ 4 / 3 := by
    intro N
    rw [nestedSqrtIter_def]
    have h0 := nestedSqrt_upper_of_step (fun k ↦ by positivity) (fun k ↦ (hcoeff_pos k).le)
      hM_step N 0
    have hM0 : M 0 = 4 / 3 := by norm_num [M]
    simpa [hM0] using h0
  have hmono : Monotone (fun N ↦ nestedSqrtIter a n x N 0) := by
    simpa only [nestedSqrtIter_def] using
      Real.nestedSqrt_mono_depth (fun k ↦ (hconst_pos k).le) (fun k ↦ (hcoeff_pos k).le)
  have hbdd : BddAbove (Set.range fun N ↦ nestedSqrtIter a n x N 0) :=
    ⟨4 / 3, by rintro _ ⟨N, rfl⟩; exact hbound N⟩
  refine ⟨a, n, x, by norm_num, ha_pos, hn_pos, fun k ↦ by linarith [hrad_ge k],
    hconst_pos, hcoeff_pos,
    fun N ↦ proposition_three_exact a n (by norm_num) N (fun k _ ↦ by linarith [hrad_ge k]),
    ⨆ N, nestedSqrtIter a n x N 0, ?_, tendsto_atTop_ciSup hmono hbdd⟩
  exact (ciSup_le hbound).trans_lt (by norm_num [x])

end Papers.arxiv_2602_07122

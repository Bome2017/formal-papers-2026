module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Jurga, Dmytro Karvatskyi, "From
   Dimension Drop to Aperiodic Order", arXiv:2609.24623 (v1), https://arxiv.org/abs/2609.24623v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24623.Defs
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Kakeya
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Trichotomy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Classification of Interval and Finite-Union Parameters for `E(x, y)`

This module formalizes Section 3.4 of Natalia Jurga and Dmytro Karvatskyi, *"From Dimension Drop
to Aperiodic Order"* (`arXiv:2609.24623v1`), inside `namespace Papers.arxiv_2609_24623`, under
standard Lean axioms:

1. **Kakeya–Hornich–Menon classification (`khm_interval`, `khm_finiteUnionClosedIntervals`,
   `khm_cantorSet`)**: specialization of `PaperLib.Analysis.AchievementSet.Kakeya`.
2. **Ordering threshold and monotone rearrangement (`orderThreshold`, `orderThreshold_bounds`,
   `orderedBiGeomTerms`, `antitone_orderedBiGeomTerms`, `achievementSet_orderedBiGeomTerms`,
   `seriesTail_orderedBiGeomTerms_tail`)**: monotone rearrangement of `biGeomTerms x y` for
   `0 < x < y` via $t = \lceil \log_4(y/x) \rceil - 1$.
3. **Finite-union classification (`isFiniteUnionClosedIntervals_biGeomSet_iff`)**:
   `biGeomSet x y` is a finite union of bounded closed intervals iff $y = 2 \cdot 4^t \cdot x$
   for some $t \in \mathbb{Z}$.
4. **Single-interval and component count (`biGeomSet_eq_Icc_iff`,
   `biGeomSet_eq_biUnion_disjoint_Icc_of_eq`, `card_connectedComponents_biGeomSet_of_eq`)**:
   `biGeomSet x y = Set.Icc 0 ((x + y) / 3)` iff $y = 2x$ or $y = x/2$, and on $y = 2 \cdot 4^t
   \cdot x$, `biGeomSet x y` consists of $2^\alpha$ pairwise disjoint nondegenerate closed
   intervals ($\alpha = t$ for $t \ge 0$, $\alpha = -t - 1$ for $t < 0$).

## Source correspondence

- `aperiodic3.tex` (`arXiv:2609.24623v1`), Section 3.4:
  - Theorem 3.5: `khm_interval`, `khm_finiteUnionClosedIntervals`, `khm_cantorSet`.
  - Lemma 3.6: `orderThreshold`, `orderThreshold_log_bounds`,
    `orderThreshold_bounds`, `orderedBiGeomTerms`, `antitone_orderedBiGeomTerms`,
    `achievementSet_orderedBiGeomTerms`, `seriesTail_orderedBiGeomTerms_tail`.
  - Theorem 3.7: `isFiniteUnionClosedIntervals_biGeomSet_iff`.
  - Corollary 3.8: `biGeomSet_eq_Icc_iff`, `seriesTail_orderedBiGeomTerms_lt_of_lt`.
  - Corollary 3.9: `biGeomSet_eq_biUnion_disjoint_Icc_of_eq`,
    `card_connectedComponents_biGeomSet_of_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24623

open Real PaperLib
open scoped Pointwise

/-! ### Kakeya–Hornich–Menon classification -/

section KakeyaHornichMenon

/-- For a positive, non-increasing, summable sequence `u`, `Real.achievementSet u` equals
`Set.Icc 0 (∑' n, u n)` if and only if `u n ≤ Real.seriesTail u n` for every `n : ℕ`. -/
theorem khm_interval {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u)
    (hu_sum : Summable u) :
    Real.achievementSet u = Set.Icc 0 (∑' n, u n) ↔ ∀ n, u n ≤ Real.seriesTail u n :=
  Real.achievementSet_eq_Icc_iff hu_pos hu_anti hu_sum

/-- For a positive, non-increasing, summable sequence `u`, `Real.achievementSet u` is a finite
union of bounded closed intervals if and only if `u n ≤ Real.seriesTail u n` eventually along
`Filter.atTop`. -/
theorem khm_finiteUnionClosedIntervals {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n)
    (hu_anti : Antitone u) (hu_sum : Summable u) :
    Real.IsFiniteUnionClosedIntervals (Real.achievementSet u) ↔
      ∀ᶠ n in Filter.atTop, u n ≤ Real.seriesTail u n :=
  Real.isFiniteUnionClosedIntervals_achievementSet_iff hu_pos hu_anti hu_sum

/-- If `u` is a positive, non-increasing, summable sequence satisfying
`Real.seriesTail u n < u n` eventually along `Filter.atTop`, then `Real.achievementSet u` is
homeomorphic to `cantorSet`. -/
theorem khm_cantorSet {u : ℕ → ℝ} (hu_pos : ∀ n, 0 < u n) (hu_anti : Antitone u)
    (hu_sum : Summable u) (h : ∀ᶠ n in Filter.atTop, Real.seriesTail u n < u n) :
    Nonempty (↥(Real.achievementSet u) ≃ₜ cantorSet) :=
  Real.nonempty_homeomorph_cantorSet_of_eventually_seriesTail_lt hu_pos hu_anti hu_sum h

end KakeyaHornichMenon

/-! ### Ordering threshold and non-increasing rearrangement of the bi-geometric series -/

section OrderedBiGeometric

/-- The ordering threshold `Int.toNat (Int.ceil (Real.log (y / x) / Real.log 4) - 1)` counting
leading `y / 4^j` terms before `x / 4` in the monotone rearrangement of `biGeomTerms x y`. -/
noncomputable def orderThreshold (x y : ℝ) : ℕ :=
  Int.toNat (Int.ceil (Real.log (y / x) / Real.log 4) - 1)

/-- Definitional unfolding of `orderThreshold`. -/
lemma orderThreshold_def (x y : ℝ) :
    orderThreshold x y = Int.toNat (Int.ceil (Real.log (y / x) / Real.log 4) - 1) := by rfl

/-- Logarithmic sandwich `t < log(y / x) / log 4 ≤ t + 1` for `t = orderThreshold x y` when
`0 < x < y`. -/
theorem orderThreshold_log_bounds {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (orderThreshold x y : ℝ) < Real.log (y / x) / Real.log 4 ∧
      Real.log (y / x) / Real.log 4 ≤ (orderThreshold x y : ℝ) + 1 := by
  have hlog_pos : 0 < Real.log (y / x) := Real.log_pos ((one_lt_div hx).mpr hxy)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hm_pos : 0 < Int.ceil (Real.log (y / x) / Real.log 4) :=
    Int.ceil_pos.mpr (div_pos hlog_pos hlog4_pos)
  have hm_sub : 0 ≤ Int.ceil (Real.log (y / x) / Real.log 4) - 1 := by omega
  have ht_cast :
      (orderThreshold x y : ℝ) = (Int.ceil (Real.log (y / x) / Real.log 4) : ℝ) - 1 := by
    rw [orderThreshold_def]
    have hz : ((Int.toNat (Int.ceil (Real.log (y / x) / Real.log 4) - 1) : ℤ) : ℝ) =
        ((Int.ceil (Real.log (y / x) / Real.log 4) - 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hm_sub]
    simpa [Int.cast_sub, Int.cast_one] using hz
  rw [ht_cast]
  exact ⟨by linarith [Int.ceil_lt_add_one (Real.log (y / x) / Real.log 4)],
    by linarith [Int.le_ceil (Real.log (y / x) / Real.log 4)]⟩

/-- Exponential bounds `4 ^ t < y / x ≤ 4 ^ (t + 1)` for `t = orderThreshold x y` when
`0 < x < y`. -/
theorem orderThreshold_bounds {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (4 : ℝ) ^ orderThreshold x y < y / x ∧ y / x ≤ (4 : ℝ) ^ (orderThreshold x y + 1) := by
  obtain ⟨hlt, hle⟩ := orderThreshold_log_bounds hx hxy
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hdiv_pos : 0 < y / x := div_pos (hx.trans hxy) hx
  have hmul_lt : Real.log ((4 : ℝ) ^ orderThreshold x y) < Real.log (y / x) := by
    rw [Real.log_pow]; exact (lt_div_iff₀ hlog4_pos).mp hlt
  have hmul_le : Real.log (y / x) ≤ Real.log ((4 : ℝ) ^ (orderThreshold x y + 1)) := by
    rw [Real.log_pow, Nat.cast_succ]; exact (div_le_iff₀ hlog4_pos).mp hle
  exact ⟨(Real.log_lt_log_iff (by positivity) hdiv_pos).mp hmul_lt,
    (Real.log_le_log_iff hdiv_pos (by positivity)).mp hmul_le⟩

/-- The rearranged bi-geometric sequence placing `y / 4, …, y / 4^t` before the alternating
tail `y / 4^(t+1), x / 4, y / 4^(t+2), x / 4^2, …`. -/
noncomputable def orderedBiGeomTerms (x y : ℝ) (t : ℕ) (n : ℕ) : ℝ :=
  if n < t then y / 4 ^ (n + 1)
  else if Even (n - t) then y / 4 ^ (t + (n - t) / 2 + 1)
  else x / 4 ^ ((n - t) / 2 + 1)

/-- Definitional unfolding of `orderedBiGeomTerms`. -/
lemma orderedBiGeomTerms_def (x y : ℝ) (t : ℕ) (n : ℕ) :
    orderedBiGeomTerms x y t n =
      if n < t then y / 4 ^ (n + 1)
      else if Even (n - t) then y / 4 ^ (t + (n - t) / 2 + 1)
      else x / 4 ^ ((n - t) / 2 + 1) := by rfl

@[simp, grind =]
lemma orderedBiGeomTerms_of_lt {x y : ℝ} {t n : ℕ} (hn : n < t) :
    orderedBiGeomTerms x y t n = y / 4 ^ (n + 1) := by
  simp [orderedBiGeomTerms_def, hn]

@[simp, grind =]
lemma orderedBiGeomTerms_add_two_mul (x y : ℝ) (t k : ℕ) :
    orderedBiGeomTerms x y t (t + 2 * k) = y / 4 ^ (t + k + 1) := by
  have h1 : ¬ (t + 2 * k < t) := by omega
  have h3 : (2 * k) / 2 = k := by omega
  simp [orderedBiGeomTerms_def, h1, h3]

@[simp, grind =]
lemma orderedBiGeomTerms_add_two_mul_add_one (x y : ℝ) (t k : ℕ) :
    orderedBiGeomTerms x y t (t + (2 * k + 1)) = x / 4 ^ (k + 1) := by
  have h1 : ¬ (t + (2 * k + 1) < t) := by omega
  have h2 : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  have h3 : (2 * k + 1) / 2 = k := by omega
  simp [orderedBiGeomTerms_def, h1, h2, h3]

/-- Evaluation of `orderedBiGeomTerms` at `(t + 2 * k) + 1`. -/
lemma orderedBiGeomTerms_add_two_mul_succ (x y : ℝ) (t k : ℕ) :
    orderedBiGeomTerms x y t (t + 2 * k + 1) = x / 4 ^ (k + 1) := by
  rw [Nat.add_assoc, orderedBiGeomTerms_add_two_mul_add_one]

/-- Strict positivity of `orderedBiGeomTerms x y t n` for `0 < x` and `0 < y`. -/
lemma orderedBiGeomTerms_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t n : ℕ) :
    0 < orderedBiGeomTerms x y t n := by
  rw [orderedBiGeomTerms_def]; split_ifs <;> positivity

private def orderedBiGeomEquiv (t : ℕ) : ℕ ≃ ℕ where
  toFun n := if n < t then 2 * n else if Even (n - t) then t + n else n - t
  invFun m := if Even m then (if m < 2 * t then m / 2 else m - t) else t + m
  left_inv n := by
    by_cases hlt : n < t
    · simp [hlt, even_two_mul n, show 2 * n < 2 * t by omega]
    · by_cases hev : Even (n - t)
      · have hev' : Even (t + n) := by obtain ⟨k, hk⟩ := hev; exact ⟨t + k, by omega⟩
        simp [hlt, hev, hev', show ¬ (t + n < 2 * t) by omega]
      · simp [hlt, hev, show t + (n - t) = n by omega]
  right_inv m := by
    by_cases hev : Even m
    · by_cases hlt : m < 2 * t
      · have hmul : 2 * (m / 2) = m := by obtain ⟨k, hk⟩ := hev; omega
        simp [hev, hlt, show m / 2 < t by omega, hmul]
      · have hev_sub : Even (m - t - t) := by obtain ⟨k, hk⟩ := hev; exact ⟨k - t, by omega⟩
        simp [hev, hlt, show ¬ (m - t < t) by omega, hev_sub]; omega
    · simp [hev, show ¬ (t + m < t) by omega]

private lemma orderedBiGeomTerms_eq_biGeomTerms_comp (x y : ℝ) (t : ℕ) :
    orderedBiGeomTerms x y t = biGeomTerms x y ∘ orderedBiGeomEquiv t := by
  ext n
  change orderedBiGeomTerms x y t n = biGeomTerms x y (orderedBiGeomEquiv t n)
  by_cases hlt : n < t
  · simp [orderedBiGeomEquiv, hlt]
  · rcases Nat.even_or_odd' (n - t) with ⟨k, hk | hk⟩
    · have hn : n = t + 2 * k := by omega
      have hev : Even (n - t) := by rw [hk]; exact even_two_mul k
      have hσ : orderedBiGeomEquiv t n = 2 * (t + k) := by
        simp [orderedBiGeomEquiv, hlt, hev]; omega
      rw [hn, orderedBiGeomTerms_add_two_mul, ← hn, hσ, biGeomTerms_two_mul]
    · have hn : n = t + (2 * k + 1) := by omega
      have hodd : ¬ Even (n - t) := by rw [hk]; exact Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      have hσ : orderedBiGeomEquiv t n = 2 * k + 1 := by simp [orderedBiGeomEquiv, hlt, hodd]; omega
      rw [hn, orderedBiGeomTerms_add_two_mul_add_one, ← hn, hσ, biGeomTerms_two_mul_add_one]

/-- Summability of `orderedBiGeomTerms x y t` for all `x, y : ℝ` and `t : ℕ`. -/
lemma summable_orderedBiGeomTerms (x y : ℝ) (t : ℕ) : Summable (orderedBiGeomTerms x y t) := by
  rw [orderedBiGeomTerms_eq_biGeomTerms_comp]
  exact (orderedBiGeomEquiv t).summable_iff.mpr (summable_biGeomTerms x y)

/-- Total sum of `orderedBiGeomTerms x y t`: `(∑' n, orderedBiGeomTerms x y t n) = (x + y) / 3`.
-/
theorem tsum_orderedBiGeomTerms (x y : ℝ) (t : ℕ) :
    (∑' n : ℕ, orderedBiGeomTerms x y t n) = (x + y) / 3 := by
  rw [orderedBiGeomTerms_eq_biGeomTerms_comp]
  change (∑' n : ℕ, biGeomTerms x y (orderedBiGeomEquiv t n)) = (x + y) / 3
  rw [(orderedBiGeomEquiv t).tsum_eq (biGeomTerms x y), tsum_biGeomTerms]

/-- The achievement set of `orderedBiGeomTerms x y t` coincides with `biGeomSet x y`. -/
theorem achievementSet_orderedBiGeomTerms (x y : ℝ) (t : ℕ) :
    Real.achievementSet (orderedBiGeomTerms x y t) = biGeomSet x y := by
  rw [orderedBiGeomTerms_eq_biGeomTerms_comp,
    Real.achievementSet_comp_equiv (orderedBiGeomEquiv t) (summable_biGeomTerms x y),
    ← biGeomSet_eq_achievementSet]

/-- For `0 < x < y` and `t = orderThreshold x y`, the tail terms satisfy
`x / 4 ^ (k + 1) < y / 4 ^ (t + k + 1)` and `y / 4 ^ (t + k + 2) ≤ x / 4 ^ (k + 1)`. -/
lemma orderedBiGeomTerms_interleave {x y : ℝ} (hx : 0 < x) (hxy : x < y) (k : ℕ) :
    x / 4 ^ (k + 1) < y / 4 ^ (orderThreshold x y + k + 1) ∧
      y / 4 ^ (orderThreshold x y + k + 2) ≤ x / 4 ^ (k + 1) := by
  set t : ℕ := orderThreshold x y
  obtain ⟨ht_lt, ht_le⟩ := orderThreshold_bounds hx hxy
  have hlt1 : (4 : ℝ) ^ t * x < y := (lt_div_iff₀ hx).mp ht_lt
  have hle1 : y ≤ (4 : ℝ) ^ (t + 1) * x := (div_le_iff₀ hx).mp ht_le
  constructor
  · have hmul : x / 4 ^ (k + 1) = (4 ^ t * x) / 4 ^ (t + k + 1) := by
      rw [← mul_div_mul_left x ((4 : ℝ) ^ (k + 1)) (by positivity : (4 : ℝ) ^ t ≠ 0),
        ← pow_add, show t + (k + 1) = t + k + 1 by omega]
    rw [hmul]; exact div_lt_div_of_pos_right hlt1 (by positivity)
  · have hmul : x / 4 ^ (k + 1) = (4 ^ (t + 1) * x) / 4 ^ (t + k + 2) := by
      rw [← mul_div_mul_left x ((4 : ℝ) ^ (k + 1)) (by positivity : (4 : ℝ) ^ (t + 1) ≠ 0),
        ← pow_add, show t + 1 + (k + 1) = t + k + 2 by omega]
    rw [hmul]; exact div_le_div_of_nonneg_right hle1 (by positivity)

/-- Non-increasing monotonicity of `orderedBiGeomTerms x y (orderThreshold x y)` for `0 < x < y`.
-/
theorem antitone_orderedBiGeomTerms {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Antitone (orderedBiGeomTerms x y (orderThreshold x y)) := by
  set t : ℕ := orderThreshold x y
  have hy : 0 < y := hx.trans hxy
  refine antitone_nat_of_succ_le fun n ↦ ?_
  by_cases h1 : n + 1 < t
  · rw [orderedBiGeomTerms_of_lt h1, orderedBiGeomTerms_of_lt (Nat.lt_of_succ_lt h1)]
    exact div_le_div_of_nonneg_left hy.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · by_cases h2 : n + 1 = t
    · have hval : orderedBiGeomTerms x y t t = y / 4 ^ (t + 1) := by
        simpa using orderedBiGeomTerms_add_two_mul x y t 0
      rw [h2, hval, orderedBiGeomTerms_of_lt (by omega)]
      exact div_le_div_of_nonneg_left hy.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    · rcases Nat.even_or_odd' (n - t) with ⟨k, hk | hk⟩
      · have hn : n = t + 2 * k := by omega
        have hn1 : n + 1 = t + (2 * k + 1) := by omega
        rw [hn1, hn, orderedBiGeomTerms_add_two_mul_add_one, orderedBiGeomTerms_add_two_mul]
        exact (orderedBiGeomTerms_interleave hx hxy k).1.le
      · have hn : n = t + (2 * k + 1) := by omega
        have hn1 : n + 1 = t + 2 * (k + 1) := by omega
        rw [hn1, hn, orderedBiGeomTerms_add_two_mul, orderedBiGeomTerms_add_two_mul_add_one]
        simpa [Nat.add_assoc] using (orderedBiGeomTerms_interleave hx hxy k).2

private lemma biGeomTerms_zero (x y : ℝ) : biGeomTerms x y 0 = y / 4 := by
  simpa using biGeomTerms_two_mul x y 0

private lemma biGeomTerms_one (x y : ℝ) : biGeomTerms x y 1 = x / 4 := by
  simpa using biGeomTerms_two_mul_add_one x y 0

private lemma biGeomTerms_eq_multigeom (x y : ℝ) :
    biGeomTerms x y = multigeomTerm ![y, x] (1 / 4) :=
  funext (biGeomTerms_eq_multigeomTerm x y)

private lemma seriesTail_biGeomTerms_zero (x y : ℝ) :
    Real.seriesTail (biGeomTerms x y) 0 = (4 * x + y) / 12 := by
  have h := Real.add_seriesTail_zero (summable_biGeomTerms x y)
  rw [biGeomTerms_zero, tsum_biGeomTerms] at h; linarith

private lemma seriesTail_biGeomTerms_one (x y : ℝ) :
    Real.seriesTail (biGeomTerms x y) 1 = (x + y) / 12 := by
  have h := Real.seriesTail_eq_add (summable_biGeomTerms x y) 0
  rw [seriesTail_biGeomTerms_zero] at h
  change (4 * x + y) / 12 = biGeomTerms x y 1 + Real.seriesTail (biGeomTerms x y) 1 at h
  rw [biGeomTerms_one] at h; linarith

private lemma orderedBiGeomTerms_shift_eq_biGeomTerms (x y : ℝ) (t m : ℕ) :
    orderedBiGeomTerms x y t (t + m) = biGeomTerms x (y / 4 ^ t) m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [orderedBiGeomTerms_add_two_mul, biGeomTerms_two_mul,
      show t + k + 1 = t + (k + 1) by omega, pow_add, div_div]
  · rw [orderedBiGeomTerms_add_two_mul_add_one, biGeomTerms_two_mul_add_one]

private lemma orderedBiGeomTerms_shift_eq_multigeom (x y : ℝ) (t : ℕ) :
    (fun m ↦ orderedBiGeomTerms x y t (t + m)) = multigeomTerm ![y / 4 ^ t, x] (1 / 4) := by
  ext m; rw [orderedBiGeomTerms_shift_eq_biGeomTerms, biGeomTerms_eq_multigeomTerm]

/-- Exact formula for `Real.seriesTail (orderedBiGeomTerms x y t)` at `t + 2 * k`. -/
lemma seriesTail_orderedBiGeomTerms_even (x y : ℝ) (t k : ℕ) :
    Real.seriesTail (orderedBiGeomTerms x y t) (t + 2 * k) =
      (1 / 4 : ℝ) ^ k * ((4 * x + y / 4 ^ t) / 12) := by
  rw [← Real.seriesTail_add, orderedBiGeomTerms_shift_eq_multigeom,
    show (2 * k : ℕ) = 0 + k * 2 by omega,
    seriesTail_multigeomTerm_add_mul ![y / 4 ^ t, x] (by norm_num) (by norm_num) 0 k,
    ← biGeomTerms_eq_multigeom, seriesTail_biGeomTerms_zero]

/-- Exact formula for `Real.seriesTail (orderedBiGeomTerms x y t)` at `t + 2 * k + 1`. -/
lemma seriesTail_orderedBiGeomTerms_odd (x y : ℝ) (t k : ℕ) :
    Real.seriesTail (orderedBiGeomTerms x y t) (t + 2 * k + 1) =
      (1 / 4 : ℝ) ^ k * ((x + y / 4 ^ t) / 12) := by
  rw [Nat.add_assoc, ← Real.seriesTail_add, orderedBiGeomTerms_shift_eq_multigeom,
    show (2 * k + 1 : ℕ) = 1 + k * 2 by omega,
    seriesTail_multigeomTerm_add_mul ![y / 4 ^ t, x] (by norm_num) (by norm_num) 1 k,
    ← biGeomTerms_eq_multigeom, seriesTail_biGeomTerms_one]

/-- Tail-dominance equivalences for the bi-geometric tail of `orderedBiGeomTerms x y t`:
even-offset terms `t + 2 * k` are bounded by their tails iff `y ≤ 2 * 4^t * x`, and
odd-offset terms `t + 2 * k + 1` are bounded by their tails iff `2 * 4^t * x ≤ y`. -/
theorem seriesTail_orderedBiGeomTerms_tail (x y : ℝ) (t k : ℕ) :
    (orderedBiGeomTerms x y t (t + 2 * k) ≤
        Real.seriesTail (orderedBiGeomTerms x y t) (t + 2 * k) ↔ y ≤ 2 * (4 : ℝ) ^ t * x) ∧
      (orderedBiGeomTerms x y t (t + 2 * k + 1) ≤
        Real.seriesTail (orderedBiGeomTerms x y t) (t + 2 * k + 1) ↔
        2 * (4 : ℝ) ^ t * x ≤ y) := by
  have hpowt : (0 : ℝ) < 4 ^ t := by positivity
  have hpowk : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
  constructor
  · rw [orderedBiGeomTerms_add_two_mul, seriesTail_orderedBiGeomTerms_even,
      show y / (4 : ℝ) ^ (t + k + 1) = (1 / 4 : ℝ) ^ k * ((y / 4 ^ t) / 4) by
        rw [show t + k + 1 = t + 1 + k by omega, pow_add, pow_succ, one_div, inv_pow]; ring,
      mul_le_mul_iff_right₀ hpowk]
    constructor <;> intro h
    · have h1 : y / 4 ^ t ≤ 2 * x := by linarith
      linarith [(div_le_iff₀ hpowt).mp h1]
    · have h1 : y / 4 ^ t ≤ 2 * x := (div_le_iff₀ hpowt).mpr (by linarith)
      linarith
  · rw [orderedBiGeomTerms_add_two_mul_succ, seriesTail_orderedBiGeomTerms_odd,
      show x / (4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) ^ k * (x / 4) by
        rw [pow_succ', one_div, inv_pow]; ring,
      mul_le_mul_iff_right₀ hpowk]
    constructor <;> intro h
    · have h1 : 2 * x ≤ y / 4 ^ t := by linarith
      linarith [(le_div_iff₀ hpowt).mp h1]
    · have h1 : 2 * x ≤ y / 4 ^ t := (le_div_iff₀ hpowt).mpr (by linarith)
      linarith

/-- For `0 < x < y` and `t = orderThreshold x y`, every initial term with `n < t` strictly
exceeds its series tail. -/
lemma seriesTail_orderedBiGeomTerms_lt_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    {n : ℕ} (hn : n < orderThreshold x y) :
    Real.seriesTail (orderedBiGeomTerms x y (orderThreshold x y)) n <
      orderedBiGeomTerms x y (orderThreshold x y) n := by
  set t : ℕ := orderThreshold x y
  have hpart : ∀ m : ℕ, m < t →
      (∑ i ∈ Finset.range (m + 1), orderedBiGeomTerms x y t i) =
        y / 3 - y / (3 * (4 : ℝ) ^ (m + 1)) := by
    intro m hm
    induction m with
    | zero => rw [Finset.sum_range_one, orderedBiGeomTerms_of_lt hm]; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hm), orderedBiGeomTerms_of_lt hm,
        pow_succ]
      ring
  have htot := Real.sum_range_add_seriesTail (summable_orderedBiGeomTerms x y t) n
  rw [hpart n hn, tsum_orderedBiGeomTerms] at htot
  have htail : Real.seriesTail (orderedBiGeomTerms x y t) n =
      x / 3 + y / (3 * (4 : ℝ) ^ (n + 1)) := by linarith
  have h4t : (4 : ℝ) ^ t * x < y := (lt_div_iff₀ hx).mp (orderThreshold_bounds hx hxy).1
  have h4le : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) hn
  have h4x : (4 : ℝ) ^ (n + 1) * x < y := by nlinarith
  have hxlt : x / 3 < y / (3 * (4 : ℝ) ^ (n + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hy_pos : 0 < y / (3 * (4 : ℝ) ^ (n + 1)) := by
    have := hx.trans hxy; positivity
  rw [htail, orderedBiGeomTerms_of_lt hn]
  linarith [show y / (4 : ℝ) ^ (n + 1) = 3 * (y / (3 * (4 : ℝ) ^ (n + 1))) by ring]

end OrderedBiGeometric

/-! ### Finite union of closed intervals (`FUIT`) and single interval characterization -/

section Classification

private lemma eq_two_mul_four_zpow_symm (x y : ℝ) :
    (∃ s : ℤ, x = 2 * (4 : ℝ) ^ s * y) ↔ ∃ t : ℤ, y = 2 * (4 : ℝ) ^ t * x := by
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hinv : (4 : ℝ) * (4 : ℝ) ^ (-1 : ℤ) = 1 := by norm_num
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨-s - 1, ?_⟩
    rw [hs]
    calc y = (4 : ℝ) * (4 : ℝ) ^ (-1 : ℤ) * y := by rw [hinv, one_mul]
      _ = (4 : ℝ) * (4 : ℝ) ^ ((-s - 1) + s) * y := by rw [show (-s - 1) + s = -1 by ring]
      _ = 2 * (4 : ℝ) ^ (-s - 1) * (2 * (4 : ℝ) ^ s * y) := by rw [zpow_add₀ h4]; ring
  · rintro ⟨s, hs⟩
    refine ⟨-s - 1, ?_⟩
    rw [hs]
    calc x = (4 : ℝ) * (4 : ℝ) ^ (-1 : ℤ) * x := by rw [hinv, one_mul]
      _ = (4 : ℝ) * (4 : ℝ) ^ ((-s - 1) + s) * x := by rw [show (-s - 1) + s = -1 by ring]
      _ = 2 * (4 : ℝ) ^ (-s - 1) * (2 * (4 : ℝ) ^ s * x) := by rw [zpow_add₀ h4]; ring

private lemma two_mul_four_zpow_ne_one (t : ℤ) : 2 * (4 : ℝ) ^ t ≠ 1 := by
  intro h
  rcases le_or_gt 0 t with ht | ht
  · linarith [one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 4) ht]
  · have h1 : (4 : ℝ) ^ t ≤ (4 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (4 : ℝ) ^ (-1 : ℤ) = 1 / 4 by norm_num] at h1
    linarith

private lemma antitone_biGeomTerms {x y : ℝ} (hxy : x ≤ y) (hy4 : y / 4 ≤ x) :
    Antitone (biGeomTerms x y) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [biGeomTerms_two_mul, biGeomTerms_two_mul_add_one]
    exact div_le_div_of_nonneg_right hxy (by positivity)
  · rw [biGeomTerms_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      biGeomTerms_two_mul, pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right hy4 (by positivity)

private lemma isFiniteUnionClosedIntervals_biGeomSet_iff_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.IsFiniteUnionClosedIntervals (biGeomSet x y) ↔ ∃ t : ℤ, y = 2 * (4 : ℝ) ^ t * x := by
  set t₀ : ℕ := orderThreshold x y
  have hy : 0 < y := hx.trans hxy
  rw [← achievementSet_orderedBiGeomTerms x y t₀,
    khm_finiteUnionClosedIntervals (orderedBiGeomTerms_pos hx hy t₀)
      (antitone_orderedBiGeomTerms hx hxy) (summable_orderedBiGeomTerms x y t₀)]
  constructor
  · intro hev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have h1 := ((seriesTail_orderedBiGeomTerms_tail x y t₀ N).1).mp (hN (t₀ + 2 * N) (by omega))
    have h2 := ((seriesTail_orderedBiGeomTerms_tail x y t₀ N).2).mp
      (hN (t₀ + 2 * N + 1) (by omega))
    exact ⟨(t₀ : ℤ), by rw [zpow_natCast]; linarith⟩
  · rintro ⟨t, ht⟩
    have ht_nonneg : 0 ≤ t := by
      by_contra hlt
      have h1 : (4 : ℝ) ^ t ≤ (4 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [show (4 : ℝ) ^ (-1 : ℤ) = 1 / 4 by norm_num] at h1
      nlinarith
    lift t to ℕ using ht_nonneg
    rw [zpow_natCast] at ht
    obtain ⟨hb_lt, hb_le⟩ := orderThreshold_bounds hx hxy
    have ht_eq : t = t₀ := by
      have hdiv : y / x = 2 * (4 : ℝ) ^ t := by rw [ht]; field_simp
      rw [hdiv] at hb_lt hb_le
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : (4 : ℝ) ^ (t + 1) ≤ (4 : ℝ) ^ t₀ :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at hpow; linarith [pow_pos (by norm_num : (0 : ℝ) < 4) t]
      · have hpow : (4 : ℝ) ^ (t₀ + 1) ≤ (4 : ℝ) ^ t :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [pow_pos (by norm_num : (0 : ℝ) < 4) t]
    subst ht_eq
    refine Filter.eventually_atTop.mpr ⟨t₀, fun n hn ↦ ?_⟩
    rcases Nat.even_or_odd' (n - t₀) with ⟨k, hk | hk⟩
    · rw [show n = t₀ + 2 * k by omega]
      exact (seriesTail_orderedBiGeomTerms_tail x y t₀ k).1.mpr ht.le
    · rw [show n = t₀ + 2 * k + 1 by omega]
      exact (seriesTail_orderedBiGeomTerms_tail x y t₀ k).2.mpr ht.ge

/-- Characterization of when `biGeomSet x y` is a finite union of bounded closed intervals:
for `0 < x` and `0 < y`, `Real.IsFiniteUnionClosedIntervals (biGeomSet x y)` holds if and only
if `y = 2 * (4 : ℝ) ^ t * x` for some `t : ℤ`. -/
theorem isFiniteUnionClosedIntervals_biGeomSet_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.IsFiniteUnionClosedIntervals (biGeomSet x y) ↔ ∃ t : ℤ, y = 2 * (4 : ℝ) ^ t * x := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact isFiniteUnionClosedIntervals_biGeomSet_iff_lt hx hlt
  · constructor
    · intro hfin; exfalso
      rw [biGeomSet_eq_achievementSet, khm_finiteUnionClosedIntervals (biGeomTerms_pos hx hx)
        (antitone_biGeomTerms le_rfl (by linarith)) (summable_biGeomTerms x x)] at hfin
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfin
      have hstep : Real.seriesTail (multigeomTerm ![x, x] (1 / 4)) (1 + N * 2) <
          multigeomTerm ![x, x] (1 / 4) (1 + N * 2) := by
        refine multigeom_strict_tail_step (m := 2) (k := ![x, x]) (q := 1 / 4)
          (by norm_num) (by norm_num) 1 N ?_
        rw [← biGeomTerms_eq_multigeom, seriesTail_biGeomTerms_one, biGeomTerms_one]; linarith
      rw [← biGeomTerms_eq_multigeom] at hstep
      linarith [hN (1 + N * 2) (by omega)]
    · rintro ⟨t, ht⟩; exfalso
      have hmul : 2 * (4 : ℝ) ^ t = 1 := by
        calc 2 * (4 : ℝ) ^ t = (2 * (4 : ℝ) ^ t * x) / x := by field_simp
          _ = x / x := by rw [← ht]
          _ = 1 := div_self hx.ne'
      exact two_mul_four_zpow_ne_one t hmul
  · rw [biGeomSet_comm, ← eq_two_mul_four_zpow_symm x y]
    exact isFiniteUnionClosedIntervals_biGeomSet_iff_lt hy hgt

private lemma biGeomSet_eq_Icc_iff_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    biGeomSet x y = Set.Icc 0 ((x + y) / 3) ↔ y = 2 * x := by
  have hy : 0 < y := hx.trans_le hxy
  by_cases hy4 : y / 4 ≤ x
  · rw [biGeomSet_eq_achievementSet, ← tsum_biGeomTerms x y,
      khm_interval (biGeomTerms_pos hx hy) (antitone_biGeomTerms hxy hy4)
        (summable_biGeomTerms x y)]
    constructor
    · intro hall
      have h0 := hall 0; have h1 := hall 1
      rw [biGeomTerms_zero, seriesTail_biGeomTerms_zero] at h0
      rw [biGeomTerms_one, seriesTail_biGeomTerms_one] at h1
      linarith
    · rintro rfl n
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hm := multigeom_tail_step (m := 2) (k := ![2 * x, x]) (q := 1 / 4)
          (by norm_num) (by norm_num) 0 k (by
            rw [← biGeomTerms_eq_multigeom, biGeomTerms_zero, seriesTail_biGeomTerms_zero]
            linarith)
        rw [← biGeomTerms_eq_multigeom] at hm; simpa [Nat.mul_comm] using hm
      · have hm := multigeom_tail_step (m := 2) (k := ![2 * x, x]) (q := 1 / 4)
          (by norm_num) (by norm_num) 1 k (by
            rw [← biGeomTerms_eq_multigeom, biGeomTerms_one, seriesTail_biGeomTerms_one]; linarith)
        rw [← biGeomTerms_eq_multigeom] at hm; simpa [Nat.mul_comm, Nat.add_comm] using hm
  · have hlt : x < y := by linarith
    set t : ℕ := orderThreshold x y
    have ht_pos : 0 < t := by
      have hpow : y / x ≤ (4 : ℝ) ^ (t + 1) := (orderThreshold_bounds hx hlt).2
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, zero_add, pow_one] at hpow
      linarith [(div_le_iff₀ hx).mp hpow]
    have hne : biGeomSet x y ≠ Set.Icc 0 ((x + y) / 3) := by
      intro heq
      rw [← achievementSet_orderedBiGeomTerms x y t, ← tsum_orderedBiGeomTerms x y t,
        khm_interval (orderedBiGeomTerms_pos hx hy t) (antitone_orderedBiGeomTerms hx hlt)
          (summable_orderedBiGeomTerms x y t)] at heq
      linarith [heq 0, seriesTail_orderedBiGeomTerms_lt_of_lt hx hlt ht_pos]
    exact ⟨fun h ↦ absurd h hne, fun h ↦ by linarith⟩

/-- Single closed interval characterization: for `0 < x` and `0 < y`,
`biGeomSet x y = Set.Icc 0 ((x + y) / 3)` if and only if `y = 2 * x` or `y = x / 2`. -/
theorem biGeomSet_eq_Icc_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    biGeomSet x y = Set.Icc 0 ((x + y) / 3) ↔ y = 2 * x ∨ y = x / 2 := by
  rcases le_or_gt x y with hle | hgt
  · rw [biGeomSet_eq_Icc_iff_le hx hle]
    exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun h' ↦ by linarith⟩
  · rw [biGeomSet_comm, add_comm x y, biGeomSet_eq_Icc_iff_le hy hgt.le]
    exact ⟨fun h ↦ Or.inr (by linarith),
      fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ by linarith)⟩

end Classification

/-! ### Exact component decomposition on `y = 2 * 4^t * x` -/

section Components

private lemma sum_bool_four_pow_inj :
    ∀ {α : ℕ} {δ₁ δ₂ : Fin α → Bool},
      (∑ j : Fin α, if δ₁ j then (4 : ℕ) ^ j.1 else 0) =
        (∑ j : Fin α, if δ₂ j then (4 : ℕ) ^ j.1 else 0) → δ₁ = δ₂
  | 0, _, _, _ => Subsingleton.elim _ _
  | α + 1, δ₁, δ₂, h => by
    have hsplit (δ : Fin (α + 1) → Bool) :
        (∑ j : Fin (α + 1), if δ j then (4 : ℕ) ^ j.1 else 0) =
          (if δ 0 then 1 else 0) +
            4 * (∑ j : Fin α, if δ j.succ then (4 : ℕ) ^ j.1 else 0) := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; cases δ j.succ <;> simp
    rw [hsplit δ₁, hsplit δ₂] at h
    have hmod_eq := congrArg (· % 4) h
    simp only [Nat.add_mul_mod_self_left] at hmod_eq
    have h0 : δ₁ 0 = δ₂ 0 := by cases h1 : δ₁ 0 <;> cases h2 : δ₂ 0 <;> simp_all
    have hsuc := sum_bool_four_pow_inj (by rw [h0] at h; omega :
      (∑ j : Fin α, if δ₁ j.succ then (4 : ℕ) ^ j.1 else 0) =
        ∑ j : Fin α, if δ₂ j.succ then (4 : ℕ) ^ j.1 else 0)
    ext j; exact Fin.cases h0 (fun k ↦ congrFun hsuc k) j

private lemma biGeomSet_eq_biUnion_disjoint_Icc_of_nat {x y : ℝ} (hx : 0 < x)
    (α : ℕ) (ht : y = 2 * (4 : ℝ) ^ α * x) :
    ∃ F : Finset (ℝ × ℝ), F.card = 2 ^ α ∧ (∀ p ∈ F, p.1 < p.2) ∧
      (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Set.Icc p.1 p.2) ∧
      biGeomSet x y = ⋃ p ∈ F, Set.Icc p.1 p.2 := by
  let P (w : Fin α → Bool) : ℝ := ∑ i : Fin α, if w i then orderedBiGeomTerms x y α i else 0
  have hP_eq (w : Fin α → Bool) :
      P w = 2 * x * ((∑ j : Fin α, if w (Fin.rev j) then (4 : ℕ) ^ j.1 else 0 : ℕ) : ℝ) := by
    simp only [P, Nat.cast_sum]; rw [Finset.mul_sum]
    refine Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective (fun _ ↦ by simp)
      fun j _ ↦ ?_
    rw [orderedBiGeomTerms_of_lt j.isLt, Fin.rev_rev]
    cases w j
    · simp
    · simp only [↓reduceIte, Fin.val_rev, Nat.cast_pow, Nat.cast_ofNat]
      have hsub : (4 : ℝ) ^ α = (4 : ℝ) ^ (j.1 + 1) * (4 : ℝ) ^ (α - (j.1 + 1)) := by
        rw [← pow_add]; congr 1; have := j.isLt; omega
      rw [ht, hsub]; have hpos : (4 : ℝ) ^ (j.1 + 1) ≠ 0 := by positivity
      field_simp
  have hP_sep : ∀ {w₁ w₂ : Fin α → Bool}, w₁ ≠ w₂ → 2 * x ≤ |P w₁ - P w₂| := by
    intro w₁ w₂ hne
    let N (w : Fin α → Bool) : ℕ := ∑ j : Fin α, if w (Fin.rev j) then 4 ^ j.1 else 0
    have hN_ne : N w₁ ≠ N w₂ := fun heq ↦ hne (by
      have hrev := sum_bool_four_pow_inj heq
      ext i; simpa using congrFun hrev (Fin.rev i))
    rw [hP_eq w₁, hP_eq w₂, ← mul_sub]
    change 2 * x ≤ |2 * x * ((N w₁ : ℝ) - (N w₂ : ℝ))|
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * x)]
    have hge1 : (1 : ℝ) ≤ |(N w₁ : ℝ) - (N w₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hN_ne with hlt | hgt
      · have : (N w₁ : ℝ) + 1 ≤ (N w₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (N w₂ : ℝ) + 1 ≤ (N w₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    exact le_mul_of_one_le_right (by positivity) hge1
  have hP_inj : Function.Injective (fun w : Fin α → Bool ↦ (P w, P w + x)) := by
    intro w₁ w₂ heq; by_contra hne
    have h1 : P w₁ = P w₂ := congrArg Prod.fst heq
    have hsep := hP_sep hne; rw [h1, sub_self, abs_zero] at hsep; linarith
  let F : Finset (ℝ × ℝ) := Finset.univ.image (fun w : Fin α → Bool ↦ (P w, P w + x))
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  · intro p hp; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp; linarith
  · intro p hp q hq hpq
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hq
    have hw : w₁ ≠ w₂ := fun h ↦ hpq (congrArg (fun w ↦ (P w, P w + x)) h)
    have hsep := hP_sep hw
    rw [Function.onFun, Set.disjoint_left]; intro z hz1 hz2
    rcases le_or_gt (P w₁) (P w₂) with hle | hgt
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsep; linarith [hz1.2, hz2.1]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hsep; linarith [hz1.1, hz2.2]
  · have htail_eq : (fun k ↦ orderedBiGeomTerms x y α (α + k)) = biGeomTerms x (2 * x) := by
      ext k; rw [orderedBiGeomTerms_shift_eq_biGeomTerms, ht,
        show 2 * (4 : ℝ) ^ α * x / (4 : ℝ) ^ α = 2 * x by
          have : (4 : ℝ) ^ α ≠ 0 := by positivity
          field_simp]
    have hIcc : biGeomSet x (2 * x) = Set.Icc 0 x := by
      simpa [show (x + 2 * x) / 3 = x by ring] using
        (biGeomSet_eq_Icc_iff hx (by positivity : 0 < 2 * x)).mpr (Or.inl rfl)
    rw [← achievementSet_orderedBiGeomTerms x y α,
      Real.achievementSet_eq_biUnion_shift (summable_orderedBiGeomTerms x y α) α,
      htail_eq, ← biGeomSet_eq_achievementSet, hIcc]
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Icc, exists_prop]
    constructor
    · rintro ⟨w, u, ⟨hu0, hux⟩, rfl⟩
      refine ⟨(P w, P w + x), Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, ?_⟩
      dsimp [P]; exact ⟨by linarith, by linarith⟩
    · rintro ⟨p, hpF, hz1, hz2⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hpF
      exact ⟨w, z - P w, ⟨by linarith, by linarith⟩, by dsimp [P]; ring⟩

/-- Exact disjoint closed-interval decomposition on the finite-union rays: if `0 < x`, `0 < y`,
and `y = 2 * (4 : ℝ) ^ t * x` for `t : ℤ`, then `biGeomSet x y` is a pairwise disjoint union of
`2 ^ α` nondegenerate closed intervals `Set.Icc p.1 p.2` (`p.1 < p.2`), where `α = t` if `t ≥ 0`
and `α = -t - 1` if `t < 0`. -/
theorem biGeomSet_eq_biUnion_disjoint_Icc_of_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {t : ℤ} (ht : y = 2 * (4 : ℝ) ^ t * x) :
    ∃ F : Finset (ℝ × ℝ),
      F.card = 2 ^ (if 0 ≤ t then t.toNat else (-t - 1).toNat) ∧
        (∀ p ∈ F, p.1 < p.2) ∧
        (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Set.Icc p.1 p.2) ∧
        biGeomSet x y = ⋃ p ∈ F, Set.Icc p.1 p.2 := by
  by_cases h0 : 0 ≤ t
  · simp only [h0, ↓reduceIte]; lift t to ℕ using h0; rw [zpow_natCast] at ht
    simpa using biGeomSet_eq_biUnion_disjoint_Icc_of_nat hx t ht
  · simp only [h0, ↓reduceIte]
    set α : ℕ := (-t - 1).toNat
    have hα : (α : ℤ) = -t - 1 := Int.toNat_of_nonneg (by omega)
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    have hinv : (4 : ℝ) * (4 : ℝ) ^ (-1 : ℤ) = 1 := by norm_num
    have hx_eq : x = 2 * (4 : ℝ) ^ α * y := by
      calc x = (4 : ℝ) * (4 : ℝ) ^ (-1 : ℤ) * x := by rw [hinv, one_mul]
        _ = (4 : ℝ) * (4 : ℝ) ^ ((α : ℤ) + t) * x := by rw [show (α : ℤ) + t = -1 by omega]
        _ = 2 * (4 : ℝ) ^ α * (2 * (4 : ℝ) ^ t * x) := by rw [zpow_add₀ h4, zpow_natCast]; ring
        _ = 2 * (4 : ℝ) ^ α * y := by rw [← ht]
    rw [biGeomSet_comm]; exact biGeomSet_eq_biUnion_disjoint_Icc_of_nat hy α hx_eq

private lemma card_connectedComponents_of_pairwiseDisjoint_Icc {S : Set ℝ}
    {F : Finset (ℝ × ℝ)} (hle : ∀ p ∈ F, p.1 ≤ p.2)
    (hdisj : (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Set.Icc p.1 p.2))
    (hS : S = ⋃ p ∈ F, Set.Icc p.1 p.2) :
    Nat.card (ConnectedComponents ↥S) = F.card := by
  have hmem (p : ↥F) : p.1.1 ∈ S := by rw [hS]; exact Set.mem_biUnion p.2 ⟨le_rfl, hle p.1 p.2⟩
  let φ : ↥F → ConnectedComponents ↥S := fun p ↦ ConnectedComponents.mk ⟨p.1.1, hmem p⟩
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨⟨z, hzS⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, hpF, hzp⟩ := Set.mem_iUnion₂.mp (hS ▸ hzS)
    refine ⟨⟨p, hpF⟩, ?_⟩; symm
    change ((⟨z, hzS⟩ : ↥S) : ConnectedComponents ↥S) =
      ((⟨p.1, hmem ⟨p, hpF⟩⟩ : ↥S) : ConnectedComponents ↥S)
    rw [ConnectedComponents.coe_eq_coe']
    let g : ↥(Set.Icc p.1 p.2) → ↥S := fun w ↦ ⟨w.1, hS ▸ Set.mem_biUnion hpF w.2⟩
    have hpre : IsPreconnected (Set.range g) :=
      @isPreconnected_range _ _ _ _ (Subtype.preconnectedSpace isPreconnected_Icc) g
        (continuous_subtype_val.subtype_mk _)
    exact hpre.subset_connectedComponent ⟨⟨p.1, le_rfl, hle p hpF⟩, rfl⟩ ⟨⟨z, hzp⟩, rfl⟩
  have hinj : Function.Injective φ := by
    intro p q hφ; by_contra hpq
    have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
    let C : Set ℝ := Subtype.val '' connectedComponent (⟨q.1.1, hmem q⟩ : ↥S)
    have hC_pre : IsPreconnected C :=
      isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hp_C : p.1.1 ∈ C := ⟨⟨p.1.1, hmem p⟩, ConnectedComponents.coe_eq_coe'.mp hφ, rfl⟩
    have hq_C : q.1.1 ∈ C := ⟨⟨q.1.1, hmem q⟩, mem_connectedComponent, rfl⟩
    let U : Set ℝ := Set.Icc p.1.1 p.1.2
    let V : Set ℝ := ⋃ r ∈ F.erase p.1, Set.Icc r.1 r.2
    have hUV : U ∩ V = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro w ⟨hwU, hwV⟩
      obtain ⟨r, hr, hwr⟩ := Set.mem_iUnion₂.mp hwV
      exact Set.disjoint_left.mp
        (hdisj p.2 (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr).symm) hwU hwr
    have hC_sub : C ⊆ U ∪ V := by
      rintro w ⟨⟨w', hw'S⟩, _, rfl⟩
      obtain ⟨r, hrF, hwr⟩ := Set.mem_iUnion₂.mp (hS ▸ hw'S)
      by_cases hrp : r = p.1
      · left; subst hrp; exact hwr
      · right; exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hrp, hrF⟩) hwr
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hC_pre) U V isClosed_Icc
        (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc) hC_sub (by rw [hUV, Set.inter_empty]) with
        hCU | hCV
    · exact Set.disjoint_left.mp (hdisj p.2 q.2 hpq') (hCU hq_C)
        (⟨le_rfl, hle q.1 q.2⟩ : q.1.1 ∈ Set.Icc q.1.1 q.1.2)
    · have hp_UV : p.1.1 ∈ U ∩ V := ⟨⟨le_rfl, hle p.1 p.2⟩, hCV hp_C⟩
      rw [hUV] at hp_UV; exact hp_UV
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)]
  simp [Nat.card_eq_fintype_card]

/-- Exact connected-component count on the finite-union rays: if `0 < x`, `0 < y`, and
`y = 2 * (4 : ℝ) ^ t * x` for `t : ℤ`, then `↥(biGeomSet x y)` has `2 ^ α` connected
components, where `α = t` if `t ≥ 0` and `α = -t - 1` if `t < 0`. -/
theorem card_connectedComponents_biGeomSet_of_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {t : ℤ} (ht : y = 2 * (4 : ℝ) ^ t * x) :
    Nat.card (ConnectedComponents ↥(biGeomSet x y)) =
      2 ^ (if 0 ≤ t then t.toNat else (-t - 1).toNat) := by
  obtain ⟨F, hcard, hlt, hdisj, hS⟩ := biGeomSet_eq_biUnion_disjoint_Icc_of_eq hx hy ht
  rw [card_connectedComponents_of_pairwiseDisjoint_Icc (fun p hp ↦ (hlt p hp).le) hdisj hS, hcard]

end Components

end Papers.arxiv_2609_24623

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Leung, "Shifted Lévy's Dragon
   Curve and Directed Graph", arXiv:2605.02988 (v1), https://arxiv.org/abs/2605.02988. Original
   paper copyright (c) 2026 Jonathan Leung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Canonical Binary Expansions, the Generalized Revolving Condition, and Revolving Digraphs

This module formalizes canonical binary expansions on $[0, 1]$, open dyadic rationals, the
Generalized Revolving Condition (GRC) on complex sequences, and the 8-vertex directed graphs
$\mathcal{G}_1$ and $\mathcal{G}_2$ governing Lévy's dragon curve and its shifted counterpart in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_02988.binaryDigit`, `Papers.arxiv_2605_02988.onesCount`,
  `Papers.arxiv_2605_02988.hasSum_binaryDigit`, `Papers.arxiv_2605_02988.binaryDigit_unique`,
  `Papers.arxiv_2605_02988.IsOpenDyadic`, `Papers.arxiv_2605_02988.dense_openDyadic`.
* `Papers.arxiv_2605_02988.IsRationalAngle`, `Papers.arxiv_2605_02988.revolvingAlphabet`,
  `Papers.arxiv_2605_02988.nonzeroPrefixCount`, `Papers.arxiv_2605_02988.SatisfiesGRC`,
  `Papers.arxiv_2605_02988.satisfiesGRC_iff_consecutive`,
  `Papers.arxiv_2605_02988.satisfiesGRC_pi_div_two_iff`.
* `Papers.arxiv_2605_02988.RevolvingVertex`, `Papers.arxiv_2605_02988.blueTarget`,
  `Papers.arxiv_2605_02988.redTarget`, `Papers.arxiv_2605_02988.revolvingPathOfSeq`,
  `Papers.arxiv_2605_02988.levyGraphLabel₁`, `Papers.arxiv_2605_02988.levyGraphLabel₂`,
  `Papers.arxiv_2605_02988.FollowsGraphG₁`, `Papers.arxiv_2605_02988.FollowsGraphG₂`,
  `Papers.arxiv_2605_02988.followsGraphG₁_iff_satisfiesGRC_pi_div_two`.

## Source correspondence

Corresponds to `main.tex`:
* Section 3 (Definition 3.1, lines 318–329): `binaryDigit`, `onesCount`, `hasSum_binaryDigit`,
  `exists_binaryDigit_eq_zero_of_lt_one`, `binaryDigit_unique`.
* Section 3 (lines 349–388, Definition 3.3, Figure 5): `IsRationalAngle`,
  `revolvingAlphabet`, `revolvingAlphabet_pi_div_two`, `SatisfiesGRC`, `RevolvingVertex`,
  `levyGraphLabel₁`, `FollowsGraphG₁`, `followsGraphG₁_iff_satisfiesGRC_pi_div_two`.
* Section 4 (lines 444–602, Lemma 4.2 dyadic preliminaries, Figure 6):
  `IsOpenDyadic`, `isOpenDyadic_iff_exists_odd_div_two_pow`,
  `onesCount_eq_of_gt_last_one`, `dense_openDyadic`, `levyGraphLabel₂`, `FollowsGraphG₂`.
-/

public section

namespace Papers.arxiv_2605_02988

/-! ### 1. Canonical binary expansion, ones count, and open dyadic points -/

/-- Canonical 1-indexed binary digit $\omega_n(x) \in \{0, 1\}$ of $x \in [0, 1]$, choosing trailing
zeros on $[0, 1)$, fixing $\omega_n(1) = 1$ for $n \ge 1$, and $\omega_0(x) = 0$. -/
noncomputable def binaryDigit (x : unitInterval) (n : ℕ) : ℕ :=
  if n = 0 then 0 else if (x : ℝ) = 1 then 1 else ⌊(x : ℝ) * (2 : ℝ) ^ n⌋₊ % 2
/-- Defining equation for `binaryDigit`. -/
lemma binaryDigit_def (x : unitInterval) (n : ℕ) : binaryDigit x n =
    if n = 0 then 0 else if (x : ℝ) = 1 then 1 else ⌊(x : ℝ) * (2 : ℝ) ^ n⌋₊ % 2 := by
  unfold binaryDigit; rfl
/-- At index `0`, `binaryDigit x 0` is `0`. -/
@[simp, grind =] theorem binaryDigit_zero (x : unitInterval) : binaryDigit x 0 = 0 := by
  simp [binaryDigit]
/-- For `(x : ℝ) < 1` and `1 ≤ n`, `binaryDigit x n` is `⌊(x : ℝ) * 2 ^ n⌋₊ % 2`. -/
theorem binaryDigit_of_lt_one {x : unitInterval} (hx : (x : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    binaryDigit x n = ⌊(x : ℝ) * (2 : ℝ) ^ n⌋₊ % 2 := by
  simp [binaryDigit, show n ≠ 0 by omega, ne_of_lt hx]
/-- Every binary digit of `0 ∈ [0, 1]` is `0`. -/
@[simp, grind =] theorem binaryDigit_zero_point (n : ℕ) : binaryDigit 0 n = 0 := by
  by_cases hn : n = 0 <;> simp [binaryDigit, hn]
/-- Every positive-index binary digit of `1 ∈ [0, 1]` is `1`. -/
@[simp, grind =] theorem binaryDigit_one_point {n : ℕ} (hn : 1 ≤ n) : binaryDigit 1 n = 1 := by
  simp [binaryDigit, show n ≠ 0 by omega]
/-- Every binary digit is strictly less than `2`. -/
theorem binaryDigit_lt_two (x : unitInterval) (n : ℕ) : binaryDigit x n < 2 := by
  rw [binaryDigit_def]; split_ifs <;> omega
/-- Every binary digit is at most `1`. -/
theorem binaryDigit_le_one (x : unitInterval) (n : ℕ) : binaryDigit x n ≤ 1 :=
  Nat.lt_succ_iff.mp (binaryDigit_lt_two x n)
/-- Every binary digit is either `0` or `1`. -/
theorem binaryDigit_eq_zero_or_one (x : unitInterval) (n : ℕ) :
    binaryDigit x n = 0 ∨ binaryDigit x n = 1 := by have := binaryDigit_le_one x n; omega

/-- If `(x : ℝ) < 1 / 2`, the first binary digit of `x` is `0`. -/
theorem binaryDigit_one_of_lt_half {x : unitInterval} (hx : (x : ℝ) < 1 / 2) :
    binaryDigit x 1 = 0 := by
  rw [binaryDigit_of_lt_one (by linarith) le_rfl, pow_one, Nat.floor_eq_zero.mpr (by linarith)]
/-- If `1 / 2 ≤ (x : ℝ)`, the first binary digit of `x` is `1`. -/
theorem binaryDigit_one_of_half_le {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) :
    binaryDigit x 1 = 1 := by
  by_cases hx1 : (x : ℝ) = 1
  · simp [binaryDigit, hx1]
  · rw [binaryDigit_of_lt_one (lt_of_le_of_ne x.2.2 hx1) le_rfl, pow_one]
    have hfl : ⌊(x : ℝ) * 2⌋₊ = 1 := by
      have := lt_of_le_of_ne x.2.2 hx1
      rw [Nat.floor_eq_iff (by linarith)]; push_cast; exact ⟨by linarith, by linarith⟩
    simp [hfl]

/-- Doubling shift law on `[0, 1 / 2)`: for `y = 2x` and `n ≥ 1`,
`binaryDigit x (n + 1) = binaryDigit y n`. -/
theorem binaryDigit_succ_of_lt_half {x y : unitInterval} (hx : (x : ℝ) < 1 / 2)
    (hy : (y : ℝ) = 2 * (x : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    binaryDigit x (n + 1) = binaryDigit y n := by
  rw [binaryDigit_of_lt_one (by linarith) (by omega), binaryDigit_of_lt_one (by linarith) hn,
    show (x : ℝ) * (2 : ℝ) ^ (n + 1) = (y : ℝ) * (2 : ℝ) ^ n by rw [hy]; ring]
/-- Doubling-and-shift law on `[1 / 2, 1]`: for `y = 2x - 1` and `n ≥ 1`,
`binaryDigit x (n + 1) = binaryDigit y n`. -/
theorem binaryDigit_succ_of_half_le {x y : unitInterval} (hx : 1 / 2 ≤ (x : ℝ))
    (hy : (y : ℝ) = 2 * (x : ℝ) - 1) {n : ℕ} (hn : 1 ≤ n) :
    binaryDigit x (n + 1) = binaryDigit y n := by
  have hy0 : 0 ≤ (y : ℝ) := by linarith
  by_cases hx1 : (x : ℝ) = 1
  · simp [binaryDigit, hx1, show (y : ℝ) = 1 by linarith, show n ≠ 0 by omega]
  · have hlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
    rw [binaryDigit_of_lt_one hlt (by omega), binaryDigit_of_lt_one (by linarith) hn]
    have hmul : (x : ℝ) * (2 : ℝ) ^ (n + 1) = (y : ℝ) * (2 : ℝ) ^ n + ((2 ^ n : ℕ) : ℝ) := by
      push_cast; rw [hy]; ring
    rw [hmul, Nat.floor_add_natCast (mul_nonneg hy0 (by positivity))]
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    rw [Nat.pow_succ]; omega

private lemma floor_mul_two_pow_succ {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ⌊r * (2 : ℝ) ^ (k + 1)⌋₊ = 2 * ⌊r * (2 : ℝ) ^ k⌋₊ + ⌊r * (2 : ℝ) ^ (k + 1)⌋₊ % 2 := by
  set m := ⌊r * (2 : ℝ) ^ k⌋₊
  have hle : (m : ℝ) ≤ r * (2 : ℝ) ^ k := Nat.floor_le (mul_nonneg hr (by positivity))
  have hlt : r * (2 : ℝ) ^ k < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hge : 2 * m ≤ ⌊r * (2 : ℝ) ^ (k + 1)⌋₊ := by
    refine Nat.le_floor ?_; push_cast; rw [pow_succ]; linarith
  have hlt_nat : ⌊r * (2 : ℝ) ^ (k + 1)⌋₊ < 2 * m + 2 := by
    rw [Nat.floor_lt (mul_nonneg hr (by positivity))]; push_cast; rw [pow_succ]; linarith
  omega

/-- For `(x : ℝ) < 1`, the partial binary sum up to `N` telescopes to `⌊x * 2 ^ N⌋₊ / 2 ^ N`. -/
theorem sum_Icc_binaryDigit_div_two_pow {x : unitInterval} (hx : (x : ℝ) < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (binaryDigit x k : ℝ) / (2 : ℝ) ^ k =
      (⌊(x : ℝ) * (2 : ℝ) ^ N⌋₊ : ℝ) / (2 : ℝ) ^ N := by
  induction N with
  | zero => simp [Nat.floor_eq_zero.mpr hx]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih,
      binaryDigit_of_lt_one hx (Nat.le_add_left 1 N)]
    conv_rhs => rw [floor_mul_two_pow_succ x.2.1 N]
    push_cast; ring

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range N, f (m + 1)) = ∑ k ∈ Finset.Icc 1 N, f k := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih]

/-- The canonical binary expansion of any `x ∈ [0, 1]` sums to `(x : ℝ)`. -/
theorem hasSum_binaryDigit (x : unitInterval) :
    HasSum (fun m : ℕ ↦ (binaryDigit x (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) (x : ℝ) := by
  by_cases hx1 : (x : ℝ) = 1
  · have hx_eq : x = 1 := Subtype.ext hx1; subst hx_eq
    convert hasSum_geometric_two.mul_left (1 / 2 : ℝ) using 1
    · ext m
      rw [binaryDigit_one_point (Nat.le_add_left 1 m), Nat.cast_one, one_div, one_div, ← inv_pow,
        pow_succ']
    · simp
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    have hx : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
    have hpart : ∀ N : ℕ,
        (∑ m ∈ Finset.range N, (binaryDigit x (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) =
          (⌊(x : ℝ) * (2 : ℝ) ^ N⌋₊ : ℝ) / (2 : ℝ) ^ N := fun N ↦
      (sum_range_succ_eq_sum_Icc (fun k ↦ (binaryDigit x k : ℝ) / (2 : ℝ) ^ k) N).trans
        (sum_Icc_binaryDigit_div_two_pow hx N)
    simp_rw [hpart]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun N : ℕ ↦ (x : ℝ) - (1 / 2 : ℝ) ^ N) (h := fun _ ↦ (x : ℝ)) ?_ tendsto_const_nhds
      ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1))
    · intro N
      have hlt : (x : ℝ) * (2 : ℝ) ^ N - 1 ≤ (⌊(x : ℝ) * (2 : ℝ) ^ N⌋₊ : ℝ) :=
        le_of_lt (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _))
      have hdiv := div_le_div_of_nonneg_right hlt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
      have heq : ((x : ℝ) * (2 : ℝ) ^ N - 1) / (2 : ℝ) ^ N = (x : ℝ) - (1 / 2 : ℝ) ^ N := by
        rw [sub_div, mul_div_cancel_right₀ _ (by positivity), one_div, ← inv_pow, one_div]
      linarith
    · intro N
      exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg x.2.1 (by positivity)))
/-- Topological sum identity `∑' m, binaryDigit x (m + 1) / 2 ^ (m + 1) = x`. -/
theorem tsum_binaryDigit (x : unitInterval) :
    (∑' m : ℕ, (binaryDigit x (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) = (x : ℝ) :=
  (hasSum_binaryDigit x).tsum_eq

private lemma hasSum_one_div_two_pow_shift (M : ℕ) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (M + 1 + k)) (1 / (2 : ℝ) ^ M) := by
  convert hasSum_geometric_two.mul_left (1 / (2 : ℝ) ^ (M + 1)) using 1
  · ext k; rw [one_div, one_div, one_div, pow_add, mul_inv, inv_pow]
  · ring

/-- Every `x ∈ [0, 1)` has arbitrarily far `0` digits in its canonical binary expansion. -/
theorem exists_binaryDigit_eq_zero_of_lt_one {x : unitInterval} (hx : (x : ℝ) < 1) (N : ℕ) :
    ∃ n : ℕ, max 1 N ≤ n ∧ binaryDigit x n = 0 := by
  by_contra! h
  set M := max 1 N
  have hone : ∀ k : ℕ, binaryDigit x (M + 1 + k) = 1 := fun k ↦
    (binaryDigit_eq_zero_or_one x _).resolve_left (h (M + 1 + k) (by omega))
  have htail := (hasSum_nat_add_iff' M).mpr (hasSum_binaryDigit x)
  have htail_eq : (fun k : ℕ ↦ (binaryDigit x (k + M + 1) : ℝ) / (2 : ℝ) ^ (k + M + 1)) =
      fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (M + 1 + k) := by
    ext k; rw [show k + M + 1 = M + 1 + k by omega, hone k, Nat.cast_one]
  rw [htail_eq] at htail
  have huniq := htail.unique (hasSum_one_div_two_pow_shift M)
  rw [sum_range_succ_eq_sum_Icc (fun k ↦ (binaryDigit x k : ℝ) / (2 : ℝ) ^ k) M,
    sum_Icc_binaryDigit_div_two_pow hx M] at huniq
  have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hmul := congrArg (· * (2 : ℝ) ^ M) huniq
  field_simp at hmul
  linarith [Nat.lt_floor_add_one ((x : ℝ) * (2 : ℝ) ^ M)]

private lemma binary_tail_hasSum_lt {a : ℕ → ℕ} (ha : ∀ k, a k ≤ 1) {k₀ : ℕ} (hk₀ : a k₀ = 0)
    (M : ℕ) : ∃ s : ℝ, HasSum (fun k : ℕ ↦ (a k : ℝ) / (2 : ℝ) ^ (M + 1 + k)) s ∧
      0 ≤ s ∧ s < 1 / (2 : ℝ) ^ M := by
  have href := hasSum_one_div_two_pow_shift M
  have hsum_a : Summable (fun k : ℕ ↦ (a k : ℝ) / (2 : ℝ) ^ (M + 1 + k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by gcongr; exact_mod_cast ha k) href.summable
  have hsum_b : Summable (fun k : ℕ ↦ (1 - (a k : ℝ)) / (2 : ℝ) ^ (M + 1 + k)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha k)) (by positivity))
      (fun k ↦ by gcongr; linarith [show (0 : ℝ) ≤ (a k : ℝ) by positivity]) href.summable
  refine ⟨∑' k : ℕ, (a k : ℝ) / (2 : ℝ) ^ (M + 1 + k), hsum_a.hasSum,
    tsum_nonneg (fun _ ↦ by positivity), ?_⟩
  have hadd := hsum_a.hasSum.add hsum_b.hasSum
  have hadd_eq :
      (fun k : ℕ ↦ (a k : ℝ) / (2 : ℝ) ^ (M + 1 + k) + (1 - (a k : ℝ)) / (2 : ℝ) ^ (M + 1 + k)) =
        fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (M + 1 + k) := by ext k; ring
  rw [hadd_eq] at hadd
  have htot := hadd.unique href
  have hle := hsum_b.le_tsum k₀ (fun k _ ↦
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha k)) (by positivity))
  have hk₀_pos : 0 < (1 - (a k₀ : ℝ)) / (2 : ℝ) ^ (M + 1 + k₀) := by rw [hk₀]; positivity
  linarith

/-- Uniqueness of the canonical binary expansion on `[0, 1]` under the trailing-zero convention
for `x < 1` and the all-ones convention at `x = 1`. -/
theorem binaryDigit_unique {x : unitInterval} {ω : ℕ → ℕ} (hω_le : ∀ n ≥ 1, ω n ≤ 1)
    (hsum : HasSum (fun m : ℕ ↦ (ω (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) (x : ℝ))
    (htrail : (x : ℝ) < 1 → ∀ N : ℕ, ∃ n ≥ N + 1, ω n = 0)
    (hone : (x : ℝ) = 1 → ∀ n ≥ 1, ω n = 1) : ∀ n ≥ 1, ω n = binaryDigit x n := by
  by_cases hx1 : (x : ℝ) = 1
  · intro n hn; have hx_eq : x = 1 := Subtype.ext hx1
    rw [hx_eq, hone hx1 n hn, binaryDigit_one_point hn]
  · have hx : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
    by_contra! hne; classical
    have hex : ∃ m : ℕ, ω (m + 1) ≠ binaryDigit x (m + 1) := by
      obtain ⟨n, hn1, hdiff⟩ := hne; exact ⟨n - 1, by rwa [Nat.sub_add_cancel hn1]⟩
    set m₀ := Nat.find hex
    have hm₀_ne : ω (m₀ + 1) ≠ binaryDigit x (m₀ + 1) := Nat.find_spec hex
    have hpref_eq : (∑ m ∈ Finset.range m₀, (ω (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) =
        ∑ m ∈ Finset.range m₀, (binaryDigit x (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [not_not.mp (Nat.find_min hex (Finset.mem_range.mp hm))]
    obtain ⟨n₁, hn₁, hω0⟩ := htrail hx (m₀ + 1)
    obtain ⟨s₁, hs₁, hs₁_nonneg, hs₁_lt⟩ := binary_tail_hasSum_lt (a := fun k ↦ ω (m₀ + 2 + k))
      (fun _ ↦ hω_le _ (by omega)) (k₀ := n₁ - (m₀ + 2)) (by rwa [Nat.add_sub_cancel' hn₁]) (m₀ + 1)
    obtain ⟨n₂, hn₂, hb0⟩ := exists_binaryDigit_eq_zero_of_lt_one hx (m₀ + 2)
    obtain ⟨s₂, hs₂, hs₂_nonneg, hs₂_lt⟩ := binary_tail_hasSum_lt
      (a := fun k ↦ binaryDigit x (m₀ + 2 + k)) (fun _ ↦ binaryDigit_le_one x _)
      (k₀ := n₂ - (m₀ + 2))
      (by have : m₀ + 2 ≤ n₂ := le_trans (le_max_right 1 _) hn₂; rwa [Nat.add_sub_cancel' this])
      (m₀ + 1)
    have hs₁' : HasSum (fun k : ℕ ↦ (ω (k + 1 + m₀ + 1) : ℝ) / (2 : ℝ) ^ (k + 1 + m₀ + 1)) s₁ := by
      convert hs₁ using 1; ext k; rw [show k + 1 + m₀ + 1 = m₀ + 2 + k by omega]
    have hs₂' : HasSum
        (fun k : ℕ ↦ (binaryDigit x (k + 1 + m₀ + 1) : ℝ) / (2 : ℝ) ^ (k + 1 + m₀ + 1)) s₂ := by
      convert hs₂ using 1; ext k; rw [show k + 1 + m₀ + 1 = m₀ + 2 + k by omega]
    have hω_split : (x : ℝ) - ∑ m ∈ Finset.range m₀, (ω (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1) -
        (ω (m₀ + 1) : ℝ) / (2 : ℝ) ^ (m₀ + 1) = s₁ := by
      have h1 := (hasSum_nat_add_iff' 1).mpr ((hasSum_nat_add_iff' m₀).mpr hsum)
      rw [Finset.sum_range_one, zero_add] at h1; exact h1.unique hs₁'
    have hb_split :
        (x : ℝ) - ∑ m ∈ Finset.range m₀, (binaryDigit x (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1) -
          (binaryDigit x (m₀ + 1) : ℝ) / (2 : ℝ) ^ (m₀ + 1) = s₂ := by
      have h2 := (hasSum_nat_add_iff' 1).mpr ((hasSum_nat_add_iff' m₀).mpr (hasSum_binaryDigit x))
      rw [Finset.sum_range_one, zero_add] at h2; exact h2.unique hs₂'
    have heq_sum : (ω (m₀ + 1) : ℝ) / (2 : ℝ) ^ (m₀ + 1) + s₁ =
        (binaryDigit x (m₀ + 1) : ℝ) / (2 : ℝ) ^ (m₀ + 1) + s₂ := by
      rw [hpref_eq] at hω_split; linarith
    have hω_01 : ω (m₀ + 1) = 0 ∨ ω (m₀ + 1) = 1 := by have := hω_le (m₀ + 1) (by omega); omega
    rcases hω_01 with hω0' | hω1' <;>
      rcases binaryDigit_eq_zero_or_one x (m₀ + 1) with hb0' | hb1'
    · exact hm₀_ne (by rw [hω0', hb0'])
    · rw [hω0', hb1', Nat.cast_zero, zero_div, zero_add, Nat.cast_one] at heq_sum; linarith
    · rw [hω1', hb0', Nat.cast_zero, zero_div, zero_add, Nat.cast_one] at heq_sum; linarith
    · exact hm₀_ne (by rw [hω1', hb1'])

/-- Prefix ones count $q(x, n) = \sum_{k=1}^n \omega_k(x)$ of $x \in [0, 1]$. -/
noncomputable def onesCount (x : unitInterval) (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, binaryDigit x k
/-- Defining equation for `onesCount`. -/
lemma onesCount_def (x : unitInterval) (n : ℕ) :
    onesCount x n = ∑ k ∈ Finset.Icc 1 n, binaryDigit x k := by unfold onesCount; rfl
/-- By convention, `onesCount x 0 = 0`. -/
@[simp, grind =] theorem onesCount_zero (x : unitInterval) : onesCount x 0 = 0 := by
  simp [onesCount]
/-- Step recurrence `onesCount x (n + 1) = onesCount x n + binaryDigit x (n + 1)`. -/
theorem onesCount_succ (x : unitInterval) (n : ℕ) :
    onesCount x (n + 1) = onesCount x n + binaryDigit x (n + 1) :=
  Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (binaryDigit x)
/-- Re-indexing `onesCount x n` over `Finset.range n`. -/
theorem onesCount_eq_sum_range (x : unitInterval) (n : ℕ) :
    onesCount x n = ∑ k ∈ Finset.range n, binaryDigit x (k + 1) := by
  induction n with | zero => simp | succ n ih => rw [onesCount_succ, Finset.sum_range_succ, ih]
/-- The number of `1`s in the first `n` binary digits is at most `n`. -/
theorem onesCount_le (x : unitInterval) (n : ℕ) : onesCount x n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => have := binaryDigit_le_one x (n + 1); rw [onesCount_succ]; omega
/-- At `x = 0`, `onesCount 0 n = 0` for all `n`. -/
@[simp, grind =] theorem onesCount_zero_point (n : ℕ) : onesCount 0 n = 0 := by simp [onesCount]
/-- At `x = 1`, `onesCount 1 n = n` for all `n`. -/
@[simp, grind =] theorem onesCount_one_point (n : ℕ) : onesCount 1 n = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [onesCount_succ, ih, binaryDigit_one_point (Nat.le_add_left 1 n)]
/-- Shift law for `onesCount` on `[0, 1 / 2)` with `y = 2x`:
`onesCount x (m + 1) = onesCount y m`. -/
theorem onesCount_succ_of_lt_half {x y : unitInterval} (hx : (x : ℝ) < 1 / 2)
    (hy : (y : ℝ) = 2 * (x : ℝ)) (m : ℕ) : onesCount x (m + 1) = onesCount y m := by
  induction m with
  | zero => simp [onesCount_succ, binaryDigit_one_of_lt_half hx]
  | succ m ih =>
    rw [onesCount_succ x (m + 1), ih,
      binaryDigit_succ_of_lt_half hx hy (Nat.le_add_left 1 m), ← onesCount_succ]
/-- Shift law for `onesCount` on `[1 / 2, 1]` with `y = 2x - 1`:
`onesCount x (m + 1) = onesCount y m + 1`. -/
theorem onesCount_succ_of_half_le {x y : unitInterval} (hx : 1 / 2 ≤ (x : ℝ))
    (hy : (y : ℝ) = 2 * (x : ℝ) - 1) (m : ℕ) : onesCount x (m + 1) = onesCount y m + 1 := by
  induction m with
  | zero => simp [onesCount_succ, binaryDigit_one_of_half_le hx]
  | succ m ih =>
    rw [onesCount_succ x (m + 1), ih,
      binaryDigit_succ_of_half_le hx hy (Nat.le_add_left 1 m), onesCount_succ]; omega

/-- An *open dyadic point* $x \in (0, 1)$ has a last `1` binary digit at some $k \ge 1$ followed
by all `0`s. -/
def IsOpenDyadic (x : unitInterval) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ binaryDigit x k = 1 ∧ ∀ n : ℕ, k < n → binaryDigit x n = 0
/-- Defining equation for `IsOpenDyadic`. -/
lemma isOpenDyadic_def (x : unitInterval) : IsOpenDyadic x =
    (∃ k : ℕ, 1 ≤ k ∧ binaryDigit x k = 1 ∧ ∀ n : ℕ, k < n → binaryDigit x n = 0) := by
  unfold IsOpenDyadic; rfl
/-- Unfolding equivalence for `IsOpenDyadic`. -/
@[grind =] theorem isOpenDyadic_iff {x : unitInterval} : IsOpenDyadic x ↔
    ∃ k : ℕ, 1 ≤ k ∧ binaryDigit x k = 1 ∧ ∀ n : ℕ, k < n → binaryDigit x n = 0 := Iff.rfl
/-- Every open dyadic point lies strictly inside `(0, 1)`. -/
theorem IsOpenDyadic.pos_and_lt_one {x : unitInterval} (hx : IsOpenDyadic x) :
    0 < (x : ℝ) ∧ (x : ℝ) < 1 := by
  obtain ⟨k, hk1, hbk, hgt⟩ := hx
  refine ⟨lt_of_le_of_ne x.2.1 fun h0 ↦ ?_, lt_of_le_of_ne x.2.2 fun h1 ↦ ?_⟩
  · have hx0 : x = 0 := Subtype.ext h0.symm; subst hx0; simp at hbk
  · have hx1 : x = 1 := Subtype.ext h1; subst hx1
    have hsucc := hgt (k + 1) (by omega)
    rw [binaryDigit_one_point (by omega)] at hsucc; exact one_ne_zero hsucc
/-- Characterization of open dyadic points as odd-numerator dyadic fractions `m / 2 ^ k` with
`1 ≤ k`, `Odd m`, and `m < 2 ^ k`. -/
theorem isOpenDyadic_iff_exists_odd_div_two_pow {x : unitInterval} : IsOpenDyadic x ↔
    ∃ m k : ℕ, 1 ≤ k ∧ Odd m ∧ m < 2 ^ k ∧ (x : ℝ) = (m : ℝ) / (2 : ℝ) ^ k := by
  constructor
  · intro hx; obtain ⟨_, hlt⟩ := hx.pos_and_lt_one; obtain ⟨k, hk1, hbk, hgt⟩ := hx
    have hfin : HasSum (fun m : ℕ ↦ (binaryDigit x (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1))
        (∑ m ∈ Finset.range k, (binaryDigit x (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1)) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        have hmge : k ≤ m := not_lt.mp (mt Finset.mem_range.mpr hm)
        rw [hgt (m + 1) (by omega), Nat.cast_zero, zero_div]
    have hx_eq := (hasSum_binaryDigit x).unique hfin
    rw [sum_range_succ_eq_sum_Icc (fun j ↦ (binaryDigit x j : ℝ) / (2 : ℝ) ^ j) k,
      sum_Icc_binaryDigit_div_two_pow hlt k] at hx_eq
    set m := ⌊(x : ℝ) * (2 : ℝ) ^ k⌋₊
    refine ⟨m, k, hk1, by rwa [Nat.odd_iff, ← binaryDigit_of_lt_one hlt hk1], ?_, hx_eq⟩
    refine (Nat.cast_lt (α := ℝ)).mp ?_
    have hm_eq : (m : ℝ) = (x : ℝ) * (2 : ℝ) ^ k := by
      rw [hx_eq, div_mul_cancel₀ _ (by positivity)]
    push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
  · rintro ⟨m, k, hk1, hodd, hmlt, hx_eq⟩
    have hlt : (x : ℝ) < 1 := by rw [hx_eq, div_lt_one (by positivity)]; exact_mod_cast hmlt
    refine ⟨k, hk1, ?_, fun n hn ↦ ?_⟩
    · rw [binaryDigit_of_lt_one hlt hk1, hx_eq, div_mul_cancel₀ _ (by positivity),
        Nat.floor_natCast, Nat.odd_iff.mp hodd]
    · rw [binaryDigit_of_lt_one hlt (by omega)]
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = k + (d + 1) := ⟨n - k - 1, by omega⟩
      have hmul : (x : ℝ) * (2 : ℝ) ^ (k + (d + 1)) = ((m * 2 ^ (d + 1) : ℕ) : ℝ) := by
        rw [hx_eq, pow_add]; push_cast; have : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
      rw [hmul, Nat.floor_natCast, Nat.pow_succ, ← mul_assoc, Nat.mul_mod_left]
/-- Once the binary digits of `x` have their last `1` at `k ≥ 1`, `onesCount x (k + l)` stabilizes
at `onesCount x (k - 1) + 1` for all `l : ℕ`. -/
theorem onesCount_eq_of_gt_last_one {x : unitInterval} {k : ℕ} (hk : 1 ≤ k)
    (hbk : binaryDigit x k = 1) (hgt : ∀ n : ℕ, k < n → binaryDigit x n = 0) (l : ℕ) :
    onesCount x (k + l) = onesCount x (k - 1) + 1 := by
  induction l with
  | zero =>
    rw [Nat.add_zero, show k = k - 1 + 1 by omega, onesCount_succ, Nat.sub_add_cancel hk, hbk]
  | succ l ih => rw [← Nat.add_assoc, onesCount_succ, ih, hgt (k + l + 1) (by omega), add_zero]
/-- The open dyadic points are dense in `unitInterval`. -/
theorem dense_openDyadic : Dense {x : unitInterval | IsOpenDyadic x} := by
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_lt : (1 : ℝ) / (2 : ℝ) ^ (K + 1) < ε := by
    have hle : (1 : ℝ) / (2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K := by
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)
    linarith
  by_cases hx1 : (x : ℝ) = 1
  · set m := 2 ^ (K + 1) - 1
    have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have hmlt : m < 2 ^ (K + 1) := by omega
    have hodd : Odd m := ⟨2 ^ K - 1, by dsimp [m]; rw [Nat.pow_succ']; omega⟩
    let y : unitInterval := ⟨(m : ℝ) / (2 : ℝ) ^ (K + 1), by positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt hmlt)⟩
    refine ⟨y, ?_,
      (isOpenDyadic_iff_exists_odd_div_two_pow (x := y)).mpr ⟨m, K + 1, by omega, hodd, hmlt, rfl⟩⟩
    rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, Real.dist_eq, hx1]
    have hm_cast : (m : ℝ) = (2 : ℝ) ^ (K + 1) - 1 := by
      simp [m, Nat.cast_sub (Nat.one_le_two_pow (n := K + 1))]
    have hdiff : (1 : ℝ) - (m : ℝ) / (2 : ℝ) ^ (K + 1) = 1 / (2 : ℝ) ^ (K + 1) := by
      rw [hm_cast]; field_simp; ring
    rw [show (y : ℝ) = (m : ℝ) / (2 : ℝ) ^ (K + 1) from rfl, hdiff, abs_of_pos (by positivity)]
    exact hpow_lt
  · have hlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
    set q := ⌊(x : ℝ) * (2 : ℝ) ^ K⌋₊; set m := 2 * q + 1
    have hq_lo : (q : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ K :=
      Nat.floor_le (mul_nonneg x.2.1 (by positivity))
    have hq_hi : (x : ℝ) * (2 : ℝ) ^ K < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hq_lt : q < 2 ^ K := (Nat.cast_lt (α := ℝ)).mp (by
      push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity])
    have hmlt : m < 2 ^ (K + 1) := by rw [Nat.pow_succ']; omega
    let y : unitInterval := ⟨(m : ℝ) / (2 : ℝ) ^ (K + 1), by positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt hmlt)⟩
    refine ⟨y, ?_, (isOpenDyadic_iff_exists_odd_div_two_pow (x := y)).mpr
      ⟨m, K + 1, by omega, ⟨q, rfl⟩, hmlt, rfl⟩⟩
    rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, Real.dist_eq]
    have hm_cast : (m : ℝ) = 2 * (q : ℝ) + 1 := by simp [m]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
    have hlo : (m : ℝ) / (2 : ℝ) ^ (K + 1) - 1 / (2 : ℝ) ^ (K + 1) ≤ (x : ℝ) := by
      rw [← sub_div, div_le_iff₀ hpos, pow_succ']; linarith
    have hhi : (x : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ (K + 1) + 1 / (2 : ℝ) ^ (K + 1) := by
      rw [← add_div, le_div_iff₀ hpos, pow_succ']; linarith
    have habs : |(x : ℝ) - (y : ℝ)| ≤ 1 / (2 : ℝ) ^ (K + 1) := by
      change |(x : ℝ) - (m : ℝ) / (2 : ℝ) ^ (K + 1)| ≤ 1 / (2 : ℝ) ^ (K + 1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt habs hpow_lt

/-! ### 2. Generalized Revolving Condition (GRC) -/

/-- A rotation angle $\theta \in (-\pi, \pi]$ that is a rational multiple of $2\pi$, i.e.
$|\theta| = 2\pi q / p$ for natural numbers $p \ge 1$ and $q \ge 0$. -/
def IsRationalAngle (θ : ℝ) : Prop :=
  -Real.pi < θ ∧ θ ≤ Real.pi ∧ ∃ p q : ℕ, 1 ≤ p ∧ |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)
/-- Defining equation for `IsRationalAngle`. -/
lemma isRationalAngle_def (θ : ℝ) : IsRationalAngle θ = (-Real.pi < θ ∧ θ ≤ Real.pi ∧
    ∃ p q : ℕ, 1 ≤ p ∧ |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) := by unfold IsRationalAngle; rfl
/-- Unfolding equivalence for `IsRationalAngle`. -/
@[grind =] theorem isRationalAngle_iff {θ : ℝ} : IsRationalAngle θ ↔ -Real.pi < θ ∧ θ ≤ Real.pi ∧
    ∃ p q : ℕ, 1 ≤ p ∧ |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ) := Iff.rfl
/-- The quarter-turn angle $\theta = \pi / 2$ satisfies `IsRationalAngle`. -/
theorem isRationalAngle_pi_div_two : IsRationalAngle (Real.pi / 2) := by
  have hpi := Real.pi_pos
  refine ⟨by linarith, by linarith, 4, 1, by omega, ?_⟩
  rw [abs_of_pos (by positivity)]; push_cast; ring

/-- The revolving alphabet $\Delta_\theta = \{0\} \cup \{e^{k i \theta} : k \in \mathbb{N}\}$. -/
noncomputable def revolvingAlphabet (θ : ℝ) : Set ℂ :=
  insert 0 (Set.range fun k : ℕ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
/-- Defining equation for `revolvingAlphabet`. -/
lemma revolvingAlphabet_def (θ : ℝ) : revolvingAlphabet θ =
    insert 0 (Set.range fun k : ℕ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) := by
  unfold revolvingAlphabet; rfl
/-- Membership characterization for `revolvingAlphabet θ`. -/
@[simp, grind =] theorem mem_revolvingAlphabet_iff {θ : ℝ} {z : ℂ} : z ∈ revolvingAlphabet θ ↔
    z = 0 ∨ ∃ k : ℕ, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) = z := Iff.rfl

/-- When $|\theta| = 2\pi q / p$ with $p \ge 1$, the revolving alphabet $\Delta_\theta$ coincides
with the finite set $\{0, 1, e^{i\theta}, \dots, e^{(p - 1)i\theta}\}$. -/
theorem revolvingAlphabet_eq_insert_image_Iio {θ : ℝ} {p q : ℕ} (hp : 1 ≤ p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) : revolvingAlphabet θ =
      insert 0 ((fun k : ℕ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) '' Set.Iio p) := by
  rw [revolvingAlphabet_def]; congr 1
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨n, rfl⟩
  refine ⟨n % p, Nat.mod_lt n (by omega), ?_⟩
  dsimp only
  have hn : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  have habs_mul : |θ| * (p : ℝ) = 2 * Real.pi * (q : ℝ) := by
    rw [hθ, div_mul_cancel₀ _ (by positivity)]
  have hexp_period : Complex.exp (((p * (n / p) : ℕ) : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
    rcases le_or_gt 0 θ with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at habs_mul
      have h1 : (θ : ℂ) * (p : ℂ) = 2 * (Real.pi : ℂ) * (q : ℂ) := by exact_mod_cast habs_mul
      have hmul_c : ((p * (n / p) : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
          ((n / p * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; linear_combination ((n / p : ℕ) : ℂ) * Complex.I * h1
      rw [hmul_c, Complex.exp_nat_mul_two_pi_mul_I]
    · rw [abs_of_neg hneg] at habs_mul
      have h1 : -(θ : ℂ) * (p : ℂ) = 2 * (Real.pi : ℂ) * (q : ℂ) := by exact_mod_cast habs_mul
      have hmul_c : ((p * (n / p) : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
          -(((n / p * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        push_cast; linear_combination -((n / p : ℕ) : ℂ) * Complex.I * h1
      rw [hmul_c, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  conv_rhs => rw [hn]
  have hadd : ((p * (n / p) + n % p : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
      ((p * (n / p) : ℕ) : ℂ) * (θ : ℂ) * Complex.I +
        ((n % p : ℕ) : ℂ) * (θ : ℂ) * Complex.I := by push_cast; ring
  rw [hadd, Complex.exp_add, hexp_period, one_mul]

/-- At $\theta = \pi / 2$, $e^{k i (\pi / 2)} = i^k$ for all $k \in \mathbb{N}$. -/
theorem exp_nat_mul_pi_div_two_mul_I (k : ℕ) :
    Complex.exp ((k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I ^ k := by
  have h1 : (k : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
/-- For $\theta = \pi / 2$, the revolving alphabet is $\{0, 1, i, -1, -i\}$. -/
theorem revolvingAlphabet_pi_div_two :
    revolvingAlphabet (Real.pi / 2) = {0, 1, Complex.I, -1, -Complex.I} := by
  have hθ : |Real.pi / 2| = 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by
    rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]; push_cast; ring
  rw [revolvingAlphabet_eq_insert_image_Iio (by omega : 1 ≤ 4) hθ]; ext z
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff,
    exp_nat_mul_pi_div_two_mul_I]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl rfl
    · have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by omega, by simp⟩
    · exact Or.inr ⟨1, by omega, by simp⟩
    · exact Or.inr ⟨2, by omega, by simp⟩
    · exact Or.inr ⟨3, by omega, by simp⟩

/-- Number of nonzero entries among the strict prefix $\delta_0, \dots, \delta_{m - 1}$. -/
noncomputable def nonzeroPrefixCount (δ : ℕ → ℂ) (m : ℕ) : ℕ := by
  classical exact ((Finset.range m).filter (fun k ↦ δ k ≠ 0)).card
/-- Defining equation for `nonzeroPrefixCount`. -/
lemma nonzeroPrefixCount_def (δ : ℕ → ℂ) (m : ℕ) : nonzeroPrefixCount δ m =
    (by classical exact ((Finset.range m).filter (fun k ↦ δ k ≠ 0)).card) := by
  unfold nonzeroPrefixCount; rfl
private lemma nonzeroPrefixCount_eq_card (δ : ℕ → ℂ) (m : ℕ) [DecidablePred fun k ↦ δ k ≠ 0] :
    nonzeroPrefixCount δ m = ((Finset.range m).filter (fun k ↦ δ k ≠ 0)).card := by
  rw [nonzeroPrefixCount_def]
  exact congrArg Finset.card (Finset.filter_congr_decidable (Finset.range m) (fun k ↦ δ k ≠ 0) _)
/-- At `m = 0`, `nonzeroPrefixCount δ 0 = 0`. -/
@[simp, grind =] theorem nonzeroPrefixCount_zero (δ : ℕ → ℂ) : nonzeroPrefixCount δ 0 = 0 := by
  classical simp [nonzeroPrefixCount_eq_card]
/-- If `δ m = 0`, advancing past `m` leaves `nonzeroPrefixCount` unchanged. -/
theorem nonzeroPrefixCount_succ_of_eq_zero {δ : ℕ → ℂ} {m : ℕ} (h : δ m = 0) :
    nonzeroPrefixCount δ (m + 1) = nonzeroPrefixCount δ m := by
  classical simp [nonzeroPrefixCount_eq_card, Finset.range_add_one, Finset.filter_insert, h]
/-- If `δ m ≠ 0`, advancing past `m` increments `nonzeroPrefixCount` by `1`. -/
theorem nonzeroPrefixCount_succ_of_ne_zero {δ : ℕ → ℂ} {m : ℕ} (h : δ m ≠ 0) :
    nonzeroPrefixCount δ (m + 1) = nonzeroPrefixCount δ m + 1 := by
  classical simp [nonzeroPrefixCount_eq_card, Finset.range_add_one, Finset.filter_insert, h]

/-- A sequence $\delta : \mathbb{N} \to \mathbb{C}$ satisfies the *Generalized Revolving Condition*
($\mathrm{GRC}(\theta)$) if removing its zero entries yields a prefix of
$(1, e^{i\theta}, e^{2i\theta}, \dots)$. -/
def SatisfiesGRC (θ : ℝ) (δ : ℕ → ℂ) : Prop :=
  ∀ m : ℕ, δ m ≠ 0 → δ m = Complex.exp ((nonzeroPrefixCount δ m : ℂ) * (θ : ℂ) * Complex.I)
/-- Defining equation for `SatisfiesGRC`. -/
lemma satisfiesGRC_def (θ : ℝ) (δ : ℕ → ℂ) : SatisfiesGRC θ δ = ∀ m : ℕ, δ m ≠ 0 →
    δ m = Complex.exp ((nonzeroPrefixCount δ m : ℂ) * (θ : ℂ) * Complex.I) := by
  unfold SatisfiesGRC; rfl
/-- Unfolding equivalence for `SatisfiesGRC`. -/
@[grind =] theorem satisfiesGRC_iff {θ : ℝ} {δ : ℕ → ℂ} : SatisfiesGRC θ δ ↔ ∀ m : ℕ, δ m ≠ 0 →
    δ m = Complex.exp ((nonzeroPrefixCount δ m : ℂ) * (θ : ℂ) * Complex.I) := Iff.rfl
/-- Every entry of a sequence satisfying `SatisfiesGRC θ δ` belongs to `revolvingAlphabet θ`. -/
theorem SatisfiesGRC.mem_revolvingAlphabet {θ : ℝ} {δ : ℕ → ℂ} (h : SatisfiesGRC θ δ) (m : ℕ) :
    δ m ∈ revolvingAlphabet θ := by
  by_cases hm : δ m = 0 <;> [exact Or.inl hm; exact Or.inr ⟨nonzeroPrefixCount δ m, (h m hm).symm⟩]
private lemma nonzeroPrefixCount_eq_succ_of_consecutive {δ : ℕ → ℂ} {m₁ m₂ : ℕ} (hlt : m₁ < m₂)
    (hm₁ : δ m₁ ≠ 0) (hmid : ∀ k : ℕ, m₁ < k → k < m₂ → δ k = 0) :
    nonzeroPrefixCount δ m₂ = nonzeroPrefixCount δ m₁ + 1 := by
  classical simp only [nonzeroPrefixCount_eq_card]
  have hset : (Finset.range m₂).filter (fun k ↦ δ k ≠ 0) =
      insert m₁ ((Finset.range m₁).filter (fun k ↦ δ k ≠ 0)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    refine ⟨fun ⟨hk_lt, hk_ne⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy k m₁ with hlt' | rfl | hgt'
      · exact Or.inr ⟨hlt', hk_ne⟩
      · exact Or.inl rfl
      · exact absurd (hmid k hgt' hk_lt) hk_ne
    · rintro (rfl | ⟨hk_lt, hk_ne⟩) <;> [exact ⟨hlt, hm₁⟩; exact ⟨lt_trans hk_lt hlt, hk_ne⟩]
  rw [hset, Finset.card_insert_of_notMem]; simp
/-- Equivalence between `SatisfiesGRC θ δ` and the consecutive-nonzero formulation: the first
nonzero entry (if any) equals `1`, and consecutive nonzero entries satisfy
`δ m₂ = exp (θ * I) * δ m₁`. -/
theorem satisfiesGRC_iff_consecutive {θ : ℝ} {δ : ℕ → ℂ} : SatisfiesGRC θ δ ↔
    (∀ m : ℕ, δ m ≠ 0 → (∀ k : ℕ, k < m → δ k = 0) → δ m = 1) ∧
      (∀ m₁ m₂ : ℕ, m₁ < m₂ → δ m₁ ≠ 0 → δ m₂ ≠ 0 → (∀ k : ℕ, m₁ < k → k < m₂ → δ k = 0) →
        δ m₂ = Complex.exp ((θ : ℂ) * Complex.I) * δ m₁) := by
  classical constructor
  · intro h; refine ⟨fun m hm hzero ↦ ?_, fun m₁ m₂ hlt hm₁ hm₂ hmid ↦ ?_⟩
    · have hcnt : nonzeroPrefixCount δ m = 0 := by
        rw [nonzeroPrefixCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk; rw [not_not]; exact hzero k (Finset.mem_range.mp hk)
      rw [h m hm, hcnt]; simp
    · rw [h m₂ hm₂, h m₁ hm₁, nonzeroPrefixCount_eq_succ_of_consecutive hlt hm₁ hmid]
      have hadd : ((nonzeroPrefixCount δ m₁ + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I + (nonzeroPrefixCount δ m₁ : ℂ) * (θ : ℂ) * Complex.I := by
        push_cast; ring
      rw [hadd, Complex.exp_add]
  · rintro ⟨hfirst, hstep⟩ m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; set S := (Finset.range m).filter (fun k ↦ δ k ≠ 0)
      by_cases hS : S.Nonempty
      · set m₁ := S.max' hS
        have hm₁_mem : m₁ ∈ S := Finset.max'_mem S hS
        have hm₁_lt : m₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hm₁_mem).1
        have hm₁_ne : δ m₁ ≠ 0 := (Finset.mem_filter.mp hm₁_mem).2
        have hmid : ∀ k : ℕ, m₁ < k → k < m → δ k = 0 := fun k hgt hlt ↦ by
          by_contra hk_ne
          exact not_le_of_gt hgt (Finset.le_max' S k
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hk_ne⟩))
        rw [hstep m₁ m hm₁_lt hm₁_ne hm hmid, ih m₁ hm₁_lt hm₁_ne,
          nonzeroPrefixCount_eq_succ_of_consecutive hm₁_lt hm₁_ne hmid]
        have hadd : ((nonzeroPrefixCount δ m₁ + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
            (θ : ℂ) * Complex.I + (nonzeroPrefixCount δ m₁ : ℂ) * (θ : ℂ) * Complex.I := by
          push_cast; ring
        rw [hadd, Complex.exp_add]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hzero : ∀ k : ℕ, k < m → δ k = 0 := fun k hk ↦ by
          by_contra hk_ne
          have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk_ne⟩
          rw [hS] at hk_mem; exact Finset.notMem_empty k hk_mem
        rw [hfirst m hm hzero, nonzeroPrefixCount_eq_card, Finset.card_eq_zero.mpr hS]; simp
/-- At $\theta = \pi / 2$, `SatisfiesGRC (Real.pi / 2) δ` holds iff every nonzero entry satisfies
`δ m = Complex.I ^ nonzeroPrefixCount δ m`. -/
theorem satisfiesGRC_pi_div_two_iff {δ : ℕ → ℂ} : SatisfiesGRC (Real.pi / 2) δ ↔
    ∀ m : ℕ, δ m ≠ 0 → δ m = Complex.I ^ nonzeroPrefixCount δ m := by
  simp_rw [satisfiesGRC_iff, exp_nat_mul_pi_div_two_mul_I]

/-! ### 3. Directed graphs $\mathcal{G}_1$ and $\mathcal{G}_2$ -/

/-- Vertex of the 8-state revolving directed graphs $\mathcal{G}_1$ and $\mathcal{G}_2$, storing
the current binary digit `bit : Fin 2` and accumulated ones count `phase : ZMod 4`. -/
@[ext] structure RevolvingVertex where
  /-- Current binary digit (`0` for a blue incoming step, `1` for a red incoming step). -/
  bit : Fin 2
  /-- Quarter-turn phase modulo `4` counting preceding `1`s. -/
  phase : ZMod 4
/-- Equivalence between `RevolvingVertex` and `Fin 2 × ZMod 4`. -/
def RevolvingVertex.equivProd : RevolvingVertex ≃ Fin 2 × ZMod 4 where
  toFun v := (v.bit, v.phase)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Applying `RevolvingVertex.equivProd` extracts `(v.bit, v.phase)`. -/
@[simp, grind =] theorem RevolvingVertex.equivProd_apply (v : RevolvingVertex) :
    RevolvingVertex.equivProd v = (v.bit, v.phase) := by unfold equivProd; rfl
/-- Applying `RevolvingVertex.equivProd.symm` constructs `⟨p.1, p.2⟩`. -/
@[simp, grind =] theorem RevolvingVertex.equivProd_symm_apply (p : Fin 2 × ZMod 4) :
    RevolvingVertex.equivProd.symm p = ⟨p.1, p.2⟩ := by unfold equivProd; rfl
/-- Decidable equality on `RevolvingVertex`. -/
@[instance_reducible] def instDecidableEqRevolvingVertex : DecidableEq RevolvingVertex :=
  fun u v ↦ decidable_of_iff (u.bit = v.bit ∧ u.phase = v.phase) RevolvingVertex.ext_iff.symm
attribute [instance] instDecidableEqRevolvingVertex
/-- Finite enumeration of the 8 vertices of `RevolvingVertex`. -/
instance instFintypeRevolvingVertex : Fintype RevolvingVertex :=
  Fintype.ofEquiv (Fin 2 × ZMod 4) RevolvingVertex.equivProd.symm
/-- The revolving graph vertex type has exactly `8` vertices. -/
@[simp, grind =] theorem card_revolvingVertex : Fintype.card RevolvingVertex = 8 := by
  rw [Fintype.card_congr RevolvingVertex.equivProd, Fintype.card_prod, Fintype.card_fin, ZMod.card]
/-- Quiver structure on `RevolvingVertex`: an arrow `u ⟶ v` updates the phase by `u.bit`. -/
instance instQuiverRevolvingVertex : Quiver RevolvingVertex where
  Hom u v := PLift (v.phase = u.phase + (u.bit.val : ZMod 4))
instance instSubsingletonHomRevolvingVertex (u v : RevolvingVertex) : Subsingleton (u ⟶ v) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
instance instFiniteHomRevolvingVertex (u v : RevolvingVertex) : Finite (u ⟶ v) :=
  Finite.of_subsingleton

/-- Target vertex along the blue outgoing arrow (`bit = 0`) from `u`. -/
def blueTarget (u : RevolvingVertex) : RevolvingVertex := ⟨0, u.phase + (u.bit.val : ZMod 4)⟩
/-- Defining equation for `blueTarget`. -/
lemma blueTarget_def (u : RevolvingVertex) :
    blueTarget u = ⟨0, u.phase + (u.bit.val : ZMod 4)⟩ := by unfold blueTarget; rfl
/-- The `bit` field of `blueTarget u` is `0`. -/
@[simp, grind =] theorem blueTarget_bit (u : RevolvingVertex) : (blueTarget u).bit = 0 := by
  unfold blueTarget; rfl
/-- The `phase` field of `blueTarget u` is `u.phase + u.bit.val`. -/
@[simp, grind =] theorem blueTarget_phase (u : RevolvingVertex) :
    (blueTarget u).phase = u.phase + (u.bit.val : ZMod 4) := by unfold blueTarget; rfl
/-- Target vertex along the red outgoing arrow (`bit = 1`) from `u`. -/
def redTarget (u : RevolvingVertex) : RevolvingVertex := ⟨1, u.phase + (u.bit.val : ZMod 4)⟩
/-- Defining equation for `redTarget`. -/
lemma redTarget_def (u : RevolvingVertex) :
    redTarget u = ⟨1, u.phase + (u.bit.val : ZMod 4)⟩ := by unfold redTarget; rfl
/-- The `bit` field of `redTarget u` is `1`. -/
@[simp, grind =] theorem redTarget_bit (u : RevolvingVertex) : (redTarget u).bit = 1 := by
  unfold redTarget; rfl
/-- The `phase` field of `redTarget u` is `u.phase + u.bit.val`. -/
@[simp, grind =] theorem redTarget_phase (u : RevolvingVertex) :
    (redTarget u).phase = u.phase + (u.bit.val : ZMod 4) := by unfold redTarget; rfl
/-- The blue outgoing arrow from `u` to `blueTarget u` (corresponding to reading digit `0`). -/
def blueArrow (u : RevolvingVertex) : u ⟶ blueTarget u := ⟨rfl⟩
/-- The red outgoing arrow from `u` to `redTarget u` (corresponding to reading digit `1`). -/
def redArrow (u : RevolvingVertex) : u ⟶ redTarget u := ⟨rfl⟩
/-- The blue and red targets of any vertex `u` are distinct. -/
theorem blueTarget_ne_redTarget (u : RevolvingVertex) : blueTarget u ≠ redTarget u := fun h ↦ by
  have hbit := congrArg RevolvingVertex.bit h; simp at hbit
private lemma fin_two_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
/-- Every vertex `u` has arrows precisely to `blueTarget u` and `redTarget u`. -/
theorem nonempty_hom_revolvingVertex_iff {u v : RevolvingVertex} :
    Nonempty (u ⟶ v) ↔ v = blueTarget u ∨ v = redTarget u := by
  refine ⟨fun ⟨⟨hphase⟩⟩ ↦ ?_, ?_⟩
  · rcases fin_two_eq_zero_or_one v.bit with hb0 | hb1
    · left; ext <;> simp [hb0, hphase]
    · right; ext <;> simp [hb1, hphase]
  · rintro (rfl | rfl) <;> [exact ⟨blueArrow u⟩; exact ⟨redArrow u⟩]
/-- The revolving quiver `RevolvingVertex` has no sinks. -/
theorem hasNoSinks_revolvingVertex : Quiver.HasNoSinks RevolvingVertex := fun u ↦
  Quiver.not_isSink_iff_nonempty_star.mpr ⟨⟨blueTarget u, blueArrow u⟩⟩
/-- Every vertex of `RevolvingVertex` is a regular quiver vertex (nonempty finite outgoing star). -/
theorem isRegularVertex_revolvingVertex (u : RevolvingVertex) : Quiver.IsRegularVertex u :=
  Quiver.isRegularVertex_iff_not_isSink_of_finite.mpr (hasNoSinks_revolvingVertex u)

/-- The two initial vertices `{⟨0, 0⟩, ⟨1, 0⟩}` with phase `0`. -/
def initialRevolvingVertices : Set RevolvingVertex := {⟨0, 0⟩, ⟨1, 0⟩}
/-- Defining equation for `initialRevolvingVertices`. -/
lemma initialRevolvingVertices_def :
    initialRevolvingVertices = ({⟨0, 0⟩, ⟨1, 0⟩} : Set RevolvingVertex) := by
  unfold initialRevolvingVertices; rfl
/-- A vertex belongs to `initialRevolvingVertices` iff its phase is `0`. -/
@[simp, grind =] theorem mem_initialRevolvingVertices_iff {v : RevolvingVertex} :
    v ∈ initialRevolvingVertices ↔ v.phase = 0 := by
  rw [initialRevolvingVertices_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hphase ↦ ?_⟩
  · rintro (rfl | rfl) <;> rfl
  · rcases v with ⟨b, ph⟩; simp only at hphase; subst hphase
    rcases fin_two_eq_zero_or_one b with rfl | rfl <;> simp
/-- Canonical infinite directed ray in `RevolvingVertex` driven by `ω : ℕ → Fin 2`. -/
def revolvingPathOfSeq (ω : ℕ → Fin 2) : Quiver.InfinitePath RevolvingVertex where
  vertex m := ⟨ω m, ((∑ k ∈ Finset.range m, (ω k).val : ℕ) : ZMod 4)⟩
  arrow m := ⟨by simp [Finset.sum_range_succ]⟩
/-- The `m`-th vertex along `revolvingPathOfSeq ω`. -/
@[simp, grind =] theorem revolvingPathOfSeq_vertex (ω : ℕ → Fin 2) (m : ℕ) :
    (revolvingPathOfSeq ω).vertex m =
      ⟨ω m, ((∑ k ∈ Finset.range m, (ω k).val : ℕ) : ZMod 4)⟩ := by
  unfold revolvingPathOfSeq; rfl
/-- Every ray `revolvingPathOfSeq ω` starts in `initialRevolvingVertices`. -/
theorem revolvingPathOfSeq_head_mem_initialRevolvingVertices (ω : ℕ → Fin 2) :
    (revolvingPathOfSeq ω).head ∈ initialRevolvingVertices := by
  simp [Quiver.InfinitePath.head_def]
/-- Along any infinite ray `π` starting in `initialRevolvingVertices`, the phase at step `m` is
the accumulated sum of preceding vertex bits modulo `4`. -/
theorem infinitePath_phase_eq_sum_range {π : Quiver.InfinitePath RevolvingVertex}
    (hπ : π.head ∈ initialRevolvingVertices) (m : ℕ) :
    (π.vertex m).phase = ((∑ k ∈ Finset.range m, (π.vertex k).bit.val : ℕ) : ZMod 4) := by
  induction m with
  | zero => simpa [Quiver.InfinitePath.head_def] using mem_initialRevolvingVertices_iff.mp hπ
  | succ m ih => rw [(π.arrow m).down, ih, Finset.sum_range_succ, Nat.cast_add]

private lemma I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [(Nat.div_add_mod n 4).symm]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
private lemma I_pow_zmodFour_val_natCast (n : ℕ) :
    Complex.I ^ ((n : ZMod 4).val) = Complex.I ^ n := by rw [ZMod.val_natCast, I_pow_mod_four]
private lemma I_pow_zmodFour_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, I_pow_mod_four, pow_add]
/-- Node labeling for $\mathcal{G}_1$: `v ↦ v.bit * I ^ v.phase.val`. -/
noncomputable def levyGraphLabel₁ (v : RevolvingVertex) : ℂ :=
  (v.bit.val : ℂ) * Complex.I ^ v.phase.val
/-- Defining equation for `levyGraphLabel₁`. -/
lemma levyGraphLabel₁_def (v : RevolvingVertex) :
    levyGraphLabel₁ v = (v.bit.val : ℂ) * Complex.I ^ v.phase.val := by unfold levyGraphLabel₁; rfl
/-- Node labeling for $\mathcal{G}_2$: `v ↦ (-1) ^ (1 - v.bit) * I ^ v.phase.val`. -/
noncomputable def levyGraphLabel₂ (v : RevolvingVertex) : ℂ :=
  (-1 : ℂ) ^ (1 - v.bit.val) * Complex.I ^ v.phase.val
/-- Defining equation for `levyGraphLabel₂`. -/
lemma levyGraphLabel₂_def (v : RevolvingVertex) :
    levyGraphLabel₂ v = (-1 : ℂ) ^ (1 - v.bit.val) * Complex.I ^ v.phase.val := by
  unfold levyGraphLabel₂; rfl
private lemma I_pow_zmodFour_mem (p : ZMod 4) :
    Complex.I ^ p.val ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  have hp : p.val < 4 := p.val_lt
  have hcases : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3 <;> [simp [h0]; simp [h1]; simp [h2]; simp [h3]]
/-- Every node label of $\mathcal{G}_1$ lies in `{0, 1, -1, I, -I}`. -/
theorem levyGraphLabel₁_mem (v : RevolvingVertex) :
    levyGraphLabel₁ v ∈ ({0, 1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  rw [levyGraphLabel₁_def]
  rcases fin_two_eq_zero_or_one v.bit with hb0 | hb1
  · simp [hb0]
  · simp only [hb1, Fin.val_one, Nat.cast_one, one_mul]
    exact Set.mem_insert_of_mem 0 (I_pow_zmodFour_mem v.phase)
/-- Every node label of $\mathcal{G}_2$ lies in `{1, -1, I, -I}`. -/
theorem levyGraphLabel₂_mem (v : RevolvingVertex) :
    levyGraphLabel₂ v ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
  rw [levyGraphLabel₂_def]; have hmem := I_pow_zmodFour_mem v.phase
  rcases fin_two_eq_zero_or_one v.bit with hb0 | hb1
  · simp only [hb0, Fin.val_zero, Nat.sub_zero, pow_one, neg_one_mul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h | h <;> simp [h]
  · simp only [hb1, Fin.val_one, Nat.sub_self, pow_zero, one_mul]; exact hmem
/-- Every node label of $\mathcal{G}_1$ has norm at most `1`. -/
theorem norm_levyGraphLabel₁_le_one (v : RevolvingVertex) : ‖levyGraphLabel₁ v‖ ≤ 1 := by
  rw [levyGraphLabel₁_def, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
    Complex.norm_natCast]
  have := v.bit.isLt; exact_mod_cast (by omega : v.bit.val ≤ 1)
/-- Every node label of $\mathcal{G}_2$ lies on the unit circle (`‖levyGraphLabel₂ v‖ = 1`). -/
@[simp, grind =] theorem norm_levyGraphLabel₂ (v : RevolvingVertex) : ‖levyGraphLabel₂ v‖ = 1 := by
  simp [levyGraphLabel₂_def]
/-- Transition of `levyGraphLabel₂` along `blueTarget u`: stays fixed if `u.bit = 0` and rotates
clockwise by `-I` if `u.bit = 1`. -/
theorem levyGraphLabel₂_blueTarget (u : RevolvingVertex) :
    levyGraphLabel₂ (blueTarget u) = (if u.bit = 0 then 1 else -Complex.I) * levyGraphLabel₂ u := by
  rcases u with ⟨b, ph⟩; rcases fin_two_eq_zero_or_one b with rfl | rfl
  · simp [levyGraphLabel₂_def, blueTarget_def]
  · split_ifs with h0
    · simp at h0
    · rw [levyGraphLabel₂_def, levyGraphLabel₂_def]
      simp only [blueTarget_bit, blueTarget_phase, Fin.val_zero, Nat.sub_zero, pow_one, Fin.val_one,
        Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      rw [I_pow_zmodFour_val_add, show ((1 : ZMod 4).val) = 1 from rfl, pow_one]; ring
/-- Transition of `levyGraphLabel₂` along `redTarget u`: negates (`-1`, two quarter-turns) if
`u.bit = 0` and rotates counterclockwise by `I` if `u.bit = 1`. -/
theorem levyGraphLabel₂_redTarget (u : RevolvingVertex) :
    levyGraphLabel₂ (redTarget u) = (if u.bit = 0 then -1 else Complex.I) * levyGraphLabel₂ u := by
  rcases u with ⟨b, ph⟩; rcases fin_two_eq_zero_or_one b with rfl | rfl
  · simp [levyGraphLabel₂_def, redTarget_def]
  · split_ifs with h0
    · simp at h0
    · rw [levyGraphLabel₂_def, levyGraphLabel₂_def]
      simp only [redTarget_bit, redTarget_phase, Fin.val_one, Nat.sub_self, pow_zero, one_mul,
        Nat.cast_one]
      rw [I_pow_zmodFour_val_add, show ((1 : ZMod 4).val) = 1 from rfl, pow_one]; ring
/-- Along any arrow `u ⟶ v` in $\mathcal{G}_2$, the unit-circle label stays in place, rotates one
step counterclockwise (`* I`), rotates two steps (`* (-1)`), or rotates one step clockwise
(`* (-I)`). -/
theorem levyGraphLabel₂_arrow_step {u v : RevolvingVertex} (e : u ⟶ v) :
    levyGraphLabel₂ v = levyGraphLabel₂ u ∨ levyGraphLabel₂ v = Complex.I * levyGraphLabel₂ u ∨
      levyGraphLabel₂ v = -levyGraphLabel₂ u ∨
      levyGraphLabel₂ v = -Complex.I * levyGraphLabel₂ u := by
  rcases nonempty_hom_revolvingVertex_iff.mp ⟨e⟩ with rfl | rfl
  · rw [levyGraphLabel₂_blueTarget]; split_ifs <;> [left; exact Or.inr (Or.inr (Or.inr rfl))]; ring
  · rw [levyGraphLabel₂_redTarget]; split_ifs
    · right; right; left; ring
    · exact Or.inr (Or.inl rfl)

/-- A complex sequence `ξ : ℕ → ℂ` *follows $\mathcal{G}_1$* if it arises as the `levyGraphLabel₁`
readout along an infinite ray starting in `initialRevolvingVertices`. -/
def FollowsGraphG₁ (ξ : ℕ → ℂ) : Prop :=
  ∃ π : Quiver.InfinitePath RevolvingVertex,
    π.head ∈ initialRevolvingVertices ∧ ∀ m : ℕ, ξ m = levyGraphLabel₁ (π.vertex m)
/-- Defining equation for `FollowsGraphG₁`. -/
lemma followsGraphG₁_def (ξ : ℕ → ℂ) : FollowsGraphG₁ ξ =
    (∃ π : Quiver.InfinitePath RevolvingVertex,
      π.head ∈ initialRevolvingVertices ∧ ∀ m : ℕ, ξ m = levyGraphLabel₁ (π.vertex m)) := by
  unfold FollowsGraphG₁; rfl
/-- Unfolding equivalence for `FollowsGraphG₁`. -/
@[grind =] theorem followsGraphG₁_iff {ξ : ℕ → ℂ} : FollowsGraphG₁ ξ ↔
    ∃ π : Quiver.InfinitePath RevolvingVertex,
      π.head ∈ initialRevolvingVertices ∧ ∀ m : ℕ, ξ m = levyGraphLabel₁ (π.vertex m) := Iff.rfl
/-- A complex sequence `γ : ℕ → ℂ` *follows $\mathcal{G}_2$* if it arises as the `levyGraphLabel₂`
readout along an infinite ray starting in `initialRevolvingVertices`. -/
def FollowsGraphG₂ (γ : ℕ → ℂ) : Prop :=
  ∃ π : Quiver.InfinitePath RevolvingVertex,
    π.head ∈ initialRevolvingVertices ∧ ∀ m : ℕ, γ m = levyGraphLabel₂ (π.vertex m)
/-- Defining equation for `FollowsGraphG₂`. -/
lemma followsGraphG₂_def (γ : ℕ → ℂ) : FollowsGraphG₂ γ =
    (∃ π : Quiver.InfinitePath RevolvingVertex,
      π.head ∈ initialRevolvingVertices ∧ ∀ m : ℕ, γ m = levyGraphLabel₂ (π.vertex m)) := by
  unfold FollowsGraphG₂; rfl
/-- Unfolding equivalence for `FollowsGraphG₂`. -/
@[grind =] theorem followsGraphG₂_iff {γ : ℕ → ℂ} : FollowsGraphG₂ γ ↔
    ∃ π : Quiver.InfinitePath RevolvingVertex,
      π.head ∈ initialRevolvingVertices ∧ ∀ m : ℕ, γ m = levyGraphLabel₂ (π.vertex m) := Iff.rfl
/-- Binary-sequence characterization of `FollowsGraphG₁`. -/
theorem followsGraphG₁_iff_exists_binarySeq {ξ : ℕ → ℂ} : FollowsGraphG₁ ξ ↔
    ∃ ω : ℕ → Fin 2,
      ∀ m : ℕ, ξ m = ((ω m).val : ℂ) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) := by
  refine ⟨fun ⟨π, hhead, hξ⟩ ↦ ⟨fun m ↦ (π.vertex m).bit, fun m ↦ ?_⟩, fun ⟨ω, hξ⟩ ↦
    ⟨revolvingPathOfSeq ω, revolvingPathOfSeq_head_mem_initialRevolvingVertices ω, fun m ↦ ?_⟩⟩
  · rw [hξ m, levyGraphLabel₁_def, infinitePath_phase_eq_sum_range hhead m,
      I_pow_zmodFour_val_natCast]
  · rw [hξ m, levyGraphLabel₁_def, revolvingPathOfSeq_vertex, I_pow_zmodFour_val_natCast]
/-- Binary-sequence characterization of `FollowsGraphG₂`. -/
theorem followsGraphG₂_iff_exists_binarySeq {γ : ℕ → ℂ} : FollowsGraphG₂ γ ↔
    ∃ ω : ℕ → Fin 2, ∀ m : ℕ,
      γ m = (-1 : ℂ) ^ (1 - (ω m).val) * Complex.I ^ (∑ k ∈ Finset.range m, (ω k).val) := by
  refine ⟨fun ⟨π, hhead, hγ⟩ ↦ ⟨fun m ↦ (π.vertex m).bit, fun m ↦ ?_⟩, fun ⟨ω, hγ⟩ ↦
    ⟨revolvingPathOfSeq ω, revolvingPathOfSeq_head_mem_initialRevolvingVertices ω, fun m ↦ ?_⟩⟩
  · rw [hγ m, levyGraphLabel₂_def, infinitePath_phase_eq_sum_range hhead m,
      I_pow_zmodFour_val_natCast]
  · rw [hγ m, levyGraphLabel₂_def, revolvingPathOfSeq_vertex, I_pow_zmodFour_val_natCast]
/-- A sequence `ξ : ℕ → ℂ` follows $\mathcal{G}_1$ iff it satisfies $\mathrm{GRC}(\pi / 2)$. -/
theorem followsGraphG₁_iff_satisfiesGRC_pi_div_two {ξ : ℕ → ℂ} :
    FollowsGraphG₁ ξ ↔ SatisfiesGRC (Real.pi / 2) ξ := by
  classical rw [followsGraphG₁_iff_exists_binarySeq, satisfiesGRC_pi_div_two_iff]
  constructor
  · rintro ⟨ω, hξ⟩ m hm
    have hne_iff : ∀ k : ℕ, ξ k ≠ 0 ↔ (ω k).val = 1 := fun k ↦ by
      rw [hξ k]; rcases fin_two_eq_zero_or_one (ω k) with hk0 | hk1 <;>
        [simp [hk0]; simp [hk1, pow_ne_zero _ Complex.I_ne_zero]]
    have hcnt : nonzeroPrefixCount ξ m = ∑ k ∈ Finset.range m, (ω k).val := by
      rw [nonzeroPrefixCount_eq_card]
      have hsum_boole : (∑ k ∈ Finset.range m, (ω k).val) =
          ∑ k ∈ Finset.range m, if ξ k ≠ 0 then 1 else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : ξ k ≠ 0
          · simp [hk, (hne_iff k).mp hk]
          · have hk0 : (ω k).val ≠ 1 := mt (hne_iff k).mpr hk
            have := (ω k).isLt; simp [hk, show (ω k).val = 0 by omega]
      rw [hsum_boole, Finset.sum_boole, Nat.cast_id]
    rw [hξ m, (hne_iff m).mp hm, Nat.cast_one, one_mul, hcnt]
  · intro hgrc
    let ω : ℕ → Fin 2 := fun k ↦ if ξ k = 0 then 0 else 1
    refine ⟨ω, fun m ↦ ?_⟩
    have hcnt : (∑ k ∈ Finset.range m, (ω k).val) = nonzeroPrefixCount ξ m := by
      rw [nonzeroPrefixCount_eq_card]
      have hsum_boole : (∑ k ∈ Finset.range m, (ω k).val) =
          ∑ k ∈ Finset.range m, if ξ k ≠ 0 then 1 else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : ξ k = 0 <;> simp [ω, hk]
      rw [hsum_boole, Finset.sum_boole, Nat.cast_id]
    by_cases hm : ξ m = 0 <;> [simp [ω, hm]; (rw [hcnt, ← hgrc m hm]; simp [ω, hm])]

/-- Revolving digit sequence $\xi_{m+1}(x) = \omega_{m+1}(x) i^{q(x, m)}$ on $\mathcal{G}_1$. -/
noncomputable def levyDigitSeq₁ (x : unitInterval) (m : ℕ) : ℂ :=
  (binaryDigit x (m + 1) : ℂ) * Complex.I ^ onesCount x m
/-- Defining equation for `levyDigitSeq₁`. -/
lemma levyDigitSeq₁_def (x : unitInterval) (m : ℕ) :
    levyDigitSeq₁ x m = (binaryDigit x (m + 1) : ℂ) * Complex.I ^ onesCount x m := by
  unfold levyDigitSeq₁; rfl
/-- Shifted revolving digit sequence $\gamma_{m+1}(x) = (-1)^{1 - \omega_{m+1}(x)} i^{q(x, m)}$ on
$\mathcal{G}_2$. -/
noncomputable def levyDigitSeq₂ (x : unitInterval) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (1 - binaryDigit x (m + 1)) * Complex.I ^ onesCount x m
/-- Defining equation for `levyDigitSeq₂`. -/
lemma levyDigitSeq₂_def (x : unitInterval) (m : ℕ) :
    levyDigitSeq₂ x m = (-1 : ℂ) ^ (1 - binaryDigit x (m + 1)) * Complex.I ^ onesCount x m := by
  unfold levyDigitSeq₂; rfl
/-- For every `x ∈ [0, 1]`, `levyDigitSeq₁ x` follows $\mathcal{G}_1$. -/
theorem followsGraphG₁_levyDigitSeq₁ (x : unitInterval) : FollowsGraphG₁ (levyDigitSeq₁ x) :=
  followsGraphG₁_iff_exists_binarySeq.mpr
    ⟨fun m ↦ ⟨binaryDigit x (m + 1), binaryDigit_lt_two x (m + 1)⟩, fun m ↦ by
      simp [levyDigitSeq₁_def, onesCount_eq_sum_range]⟩
/-- For every `x ∈ [0, 1]`, `levyDigitSeq₁ x` satisfies $\mathrm{GRC}(\pi / 2)$. -/
theorem satisfiesGRC_pi_div_two_levyDigitSeq₁ (x : unitInterval) :
    SatisfiesGRC (Real.pi / 2) (levyDigitSeq₁ x) :=
  followsGraphG₁_iff_satisfiesGRC_pi_div_two.mp (followsGraphG₁_levyDigitSeq₁ x)
/-- For every `x ∈ [0, 1]`, `levyDigitSeq₂ x` follows $\mathcal{G}_2$. -/
theorem followsGraphG₂_levyDigitSeq₂ (x : unitInterval) : FollowsGraphG₂ (levyDigitSeq₂ x) :=
  followsGraphG₂_iff_exists_binarySeq.mpr
    ⟨fun m ↦ ⟨binaryDigit x (m + 1), binaryDigit_lt_two x (m + 1)⟩, fun m ↦ by
      simp [levyDigitSeq₂_def, onesCount_eq_sum_range]⟩
/-- For every `x ∈ [0, 1)`, `levyDigitSeq₂ x` does *not* satisfy $\mathrm{GRC}(\pi / 2)$. -/
theorem not_satisfiesGRC_pi_div_two_levyDigitSeq₂_of_lt_one {x : unitInterval}
    (hx : (x : ℝ) < 1) : ¬ SatisfiesGRC (Real.pi / 2) (levyDigitSeq₂ x) := by
  classical rw [satisfiesGRC_pi_div_two_iff]; intro hgrc
  have hex : ∃ m : ℕ, binaryDigit x (m + 1) = 0 := by
    obtain ⟨n, hn, h0⟩ := exists_binaryDigit_eq_zero_of_lt_one hx 1
    exact ⟨n - 1, by rwa [Nat.sub_add_cancel (le_trans (le_max_left 1 1) hn)]⟩
  set m₀ := Nat.find hex
  have hm₀ : binaryDigit x (m₀ + 1) = 0 := Nat.find_spec hex
  have hones : onesCount x m₀ = m₀ := by
    rw [onesCount_eq_sum_range]
    have : (∑ k ∈ Finset.range m₀, binaryDigit x (k + 1)) = ∑ _k ∈ Finset.range m₀, 1 :=
      Finset.sum_congr rfl fun k hk ↦ (binaryDigit_eq_zero_or_one x (k + 1)).resolve_left
        (Nat.find_min hex (Finset.mem_range.mp hk))
    simpa using this
  have hne : ∀ k : ℕ, levyDigitSeq₂ x k ≠ 0 := fun k hk0 ↦ by
    have hnorm : ‖levyDigitSeq₂ x k‖ = 1 := by simp [levyDigitSeq₂_def]
    simp [hk0] at hnorm
  have hgrc_m₀ := hgrc m₀ (hne m₀)
  rw [show levyDigitSeq₂ x m₀ = -Complex.I ^ m₀ by simp [levyDigitSeq₂_def, hm₀, hones],
    nonzeroPrefixCount_eq_card, Finset.filter_true_of_mem (fun k _ ↦ hne k), Finset.card_range]
    at hgrc_m₀
  have hzero : (2 : ℂ) * Complex.I ^ m₀ = 0 := by linear_combination -hgrc_m₀
  rcases mul_eq_zero.mp hzero with h2 | hpow <;>
    [norm_num at h2; exact pow_ne_zero m₀ Complex.I_ne_zero hpow]

end Papers.arxiv_2605_02988

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Stephan, "Isaac's Condition (TU) is
   false", arXiv:2610.21899 (v1), https://arxiv.org/abs/2610.21899v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_21899/README.md.
-/

public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Papers.arxiv_2610_21899.Setting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# First Proof of the Refutation of Isaac's Condition (TU): The Bootstrap

This module formalizes the elementary bootstrap refutation of Isaac's Condition (TU) from
Ralf Stephan, *"Isaac's Condition (TU) is false"* (`arXiv:2610.21899v1`), proving all claims under
standard Lean axioms:

1. **Local one-sided frequency lower bound**: assuming `ConditionTUFull`, any irrational
   `y ∈ (1 / 2, 1)` with `y ^ 2 ∈ dyadicSubring` satisfies `2 / 5 ≤ freq y N` for infinitely many
   `N`.
2. **Non-square dyadic radicands**: for `q ≥ 2` and odd `A < 2 ^ (q - 1)`, `A ^ 2 + 4 ^ q` is not
   a perfect square; consequently `y(A / 2 ^ n) = √((A / 2 ^ n) ^ 2 + 1 / 4)` is irrational, lies
   in `(1 / 2, 1)`, and has square in `dyadicSubring` whenever `n ≥ 3` and `A < 2 ^ (n - 2)` is
   odd.
3. **Bootstrap step and sparse dyadic construction**: under `ConditionTUFull`, each odd dyadic
   numerator yields arbitrarily large indices `m` where `bdig (ysq (A / 2 ^ n)) m = 0` and
   `2 / 5 ≤ freq (ysq (A / 2 ^ n)) (m - 1)`. Iterating this step builds a rapidly growing index
   sequence `bootstrapN hTU j`, partial sums `bootstrapX hTU j = bootstrapA hTU j / 2 ^ n_j`, and
   limit `bootstrapXLim hTU = ∑' i, 2 ^ (-n_i)`.
4. **Properties of the limit and refutation**: `bootstrapXLim hTU ^ 2` is a Liouville number
   (hence irrational), `cnt (bootstrapXLim hTU) N ^ 2 ≤ N + 1` (hence
   `freq (bootstrapXLim hTU) → 0`), and `2 / 5 ≤ freq (ysq (bootstrapXLim hTU)) N` infinitely
   often. Together these contradict `ConditionTUFull`, refuting `ConditionTUFull`,
   `ConditionTU`, and `ConditionTU_pos` and yielding a same-tail counterexample pair `(ν, ν')`.

## Main declarations

* `Papers.arxiv_2610_21899.frequently_freq_ge`
* `Papers.arxiv_2610_21899.half_le_ysq`, `Papers.arxiv_2610_21899.half_lt_ysq`,
  `Papers.arxiv_2610_21899.ysq_lt_one`, `Papers.arxiv_2610_21899.sameTail_sq_ysq_sq`
  (building on `ysq`, `ysq_def`, and `ysq_sq` imported from `Defs`)
* `Papers.arxiv_2610_21899.not_isSquare_add_four_pow`,
  `Papers.arxiv_2610_21899.ysq_dyadic_irrational`,
  `Papers.arxiv_2610_21899.ysq_dyadic_bounds`
* `Papers.arxiv_2610_21899.bootstrap_step`
* `Papers.arxiv_2610_21899.bootstrapN`, `Papers.arxiv_2610_21899.bootstrapA`,
  `Papers.arxiv_2610_21899.bootstrapX`, `Papers.arxiv_2610_21899.bootstrapXLim`,
  `Papers.arxiv_2610_21899.bootstrapY`
* `Papers.arxiv_2610_21899.liouville_sq_bootstrapXLim`,
  `Papers.arxiv_2610_21899.irrational_sq_bootstrapXLim`,
  `Papers.arxiv_2610_21899.cnt_bootstrapXLim_sq_le`,
  `Papers.arxiv_2610_21899.tendsto_freq_bootstrapXLim`,
  `Papers.arxiv_2610_21899.frequently_freq_ysq_bootstrapXLim`
* `Papers.arxiv_2610_21899.not_conditionTUFull_bootstrap`,
  `Papers.arxiv_2610_21899.not_conditionTU_bootstrap`,
  `Papers.arxiv_2610_21899.not_conditionTU_pos_bootstrap`,
  `Papers.arxiv_2610_21899.exists_counterexample_bootstrap`

## Source correspondence

* `paper-Isaac-TU.tex`:
  * `\label{prop:local}` — `frequently_freq_ge`
  * Properties of $y(x) = \sqrt{x^2 + 1/4}$ (`ysq`, `ysq_def`, `ysq_sq` imported from `Defs`) —
    `half_le_ysq`, `half_lt_ysq`, `ysq_lt_one`, `sameTail_sq_ysq_sq`
  * `\label{lem:nonsquare}` — `not_isSquare_add_four_pow`, `ysq_dyadic_irrational`,
    `ysq_dyadic_bounds`
  * `\label{lem:step}` — `bootstrap_step`
  * Sparse dyadic construction — `bootstrapN`, `bootstrapA`, `bootstrapX`, `bootstrapXLim`,
    `bootstrapY` and their invariant lemmas
  * `\label{lem:x}` — `liouville_sq_bootstrapXLim`, `irrational_sq_bootstrapXLim`,
    `cnt_bootstrapXLim_sq_le`, `tendsto_freq_bootstrapXLim`, `frequently_freq_ysq_bootstrapXLim`
  * First proof of `\label{thm:main}` — `not_conditionTUFull_bootstrap`,
    `not_conditionTU_bootstrap`, `not_conditionTU_pos_bootstrap`,
    `exists_counterexample_bootstrap`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21899

/-! ### Local one-sided frequency lower bound -/

private lemma bdig_half_sub_quarter {y : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    bdig (y / 2 - 1 / 4) (k + 1) = bdig y k := by
  have hmul : (2 : ℝ) ^ (k + 1) * (y / 2 - 1 / 4) =
      (2 : ℝ) ^ k * y + ((-(2 : ℤ) ^ (k - 1) : ℤ) : ℝ) := by
    have hpow : (2 : ℝ) ^ (k + 1) / 4 = (2 : ℝ) ^ (k - 1) := by
      have hk_eq : k + 1 = (k - 1) + 2 := by omega
      rw [hk_eq, pow_add]
      norm_num
    have hsplit : (2 : ℝ) ^ (k + 1) * (y / 2 - 1 / 4) =
        (2 : ℝ) ^ k * y - (2 : ℝ) ^ (k + 1) / 4 := by
      rw [pow_succ']
      ring
    rw [hsplit, hpow]
    push_cast
    ring
  have heven : 2 ∣ (-(2 : ℤ) ^ (k - 1)) := by
    have hk_sub : k - 1 = (k - 2) + 1 := by omega
    rw [hk_sub, pow_succ']
    exact ⟨-(2 : ℤ) ^ (k - 2), by ring⟩
  obtain ⟨m, hm⟩ := heven
  rw [bdig_def, bdig_def, hmul, Int.floor_add_intCast, hm]
  omega

private lemma floor_neg_of_irrational {z : ℝ} (hz : Irrational z) :
    ⌊-z⌋ = -⌊z⌋ - 1 := by
  have hne : (⌊z⌋ : ℝ) ≠ z := fun h ↦ hz ⟨⌊z⌋, by simpa using h⟩
  have hlt : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) hne
  have hgt : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

private lemma bdig_one_sub_div_eight {y : ℝ} (hy_irr : Irrational y) (k : ℕ) :
    bdig (1 - y / 8) (k + 3) = 1 - bdig y k := by
  have hmul : (2 : ℝ) ^ (k + 3) * (1 - y / 8) =
      -((2 : ℝ) ^ k * y) + (((2 : ℤ) ^ (k + 3) : ℤ) : ℝ) := by
    rw [pow_add]
    push_cast
    ring
  have hirr : Irrational ((2 : ℝ) ^ k * y) := by
    simpa [Rat.cast_pow, Rat.cast_ofNat] using
      hy_irr.ratCast_mul (q := (2 : ℚ) ^ k) (by positivity)
  have hfl : ⌊(2 : ℝ) ^ (k + 3) * (1 - y / 8)⌋ =
      -⌊(2 : ℝ) ^ k * y⌋ - 1 + (2 : ℤ) ^ (k + 3) := by
    rw [hmul, Int.floor_add_intCast, floor_neg_of_irrational hirr]
  have heven : 2 ∣ (2 : ℤ) ^ (k + 3) := by
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
    exact ⟨(2 : ℤ) ^ (k + 2), by ring⟩
  obtain ⟨m, hm⟩ := heven
  rw [bdig_def, bdig_def, hfl, hm]
  omega

private lemma irrational_omega1_sq {y : ℝ} (hy_irr : Irrational y)
    (hy_sq : y ^ 2 ∈ dyadicSubring) :
    Irrational ((y / 2 - 1 / 4) ^ 2) := by
  intro ⟨q, hq⟩
  obtain ⟨m, k, hy2⟩ := mem_dyadicSubring_iff.mp hy_sq
  have hring : y = (y ^ 2 + 1 / 4 - 4 * (y / 2 - 1 / 4) ^ 2) := by ring
  apply hy_irr
  refine ⟨(m : ℚ) / (2 : ℚ) ^ k + 1 / 4 - 4 * q, ?_⟩
  push_cast
  rw [hq, ← hy2]
  linarith

/-- Assuming `ConditionTUFull`, every irrational `y ∈ (1 / 2, 1)` with `y ^ 2 ∈ dyadicSubring`
satisfies `2 / 5 ≤ freq y N` for infinitely many `N`. -/
theorem frequently_freq_ge (hTU : ConditionTUFull) {y : ℝ} (hy_irr : Irrational y)
    (hy_lo : 1 / 2 < y) (hy_hi : y < 1) (hy_sq : y ^ 2 ∈ dyadicSubring) :
    ∃ᶠ N in Filter.atTop, (2 / 5 : ℝ) ≤ freq y N := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hev_lt : ∀ᶠ N in Filter.atTop, freq y N < (2 / 5 : ℝ) := by
    filter_upwards [hnot] with N hN
    exact lt_of_not_ge hN
  let ω₁ : ℝ := y / 2 - 1 / 4
  let ω₂ : ℝ := 1 - y / 8
  have hω₁_pos : 0 < ω₁ := by dsimp [ω₁]; linarith
  have hω₁_lt : ω₁ < 1 := by dsimp [ω₁]; linarith
  have hω₂_pos : 0 < ω₂ := by dsimp [ω₂]; linarith
  have hω₂_lt : ω₂ < 1 := by dsimp [ω₂]; linarith
  have hν₁_mem : ω₁ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hν₂_mem : ω₂ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hν₁_irr : Irrational (ω₁ ^ 2) := irrational_omega1_sq hy_irr hy_sq
  have htail : SameTail (ω₁ ^ 2) (ω₂ ^ 2) := by
    rw [sameTail_iff]
    have hdiff : ω₂ ^ 2 - ω₁ ^ 2 = (15 : ℤ) / (2 : ℝ) ^ 4 - ((15 : ℤ) / (2 : ℝ) ^ 6) * y ^ 2 := by
      dsimp [ω₁, ω₂]
      norm_num
      ring
    rw [hdiff]
    exact dyadicSubring.sub_mem (div_two_pow_mem_dyadicSubring 15 4)
      (dyadicSubring.mul_mem (div_two_pow_mem_dyadicSubring 15 6) hy_sq)
  have hsub : Filter.Tendsto (fun N ↦ freq ω₁ N - freq y N) Filter.atTop (nhds 0) :=
    tendsto_freq_sub (s := 1) (K := 2) fun k hk ↦ bdig_half_sub_quarter hk
  have hadd : Filter.Tendsto (fun N ↦ freq ω₂ N + freq y N) Filter.atTop (nhds 1) :=
    tendsto_freq_add (s := 3) (K := 0) fun k _ ↦ bdig_one_sub_div_eight hy_irr k
  have hω₁_ev : ∀ᶠ N in Filter.atTop, freq ω₁ N ≤ (9 / 20 : ℝ) := by
    have hsmall : ∀ᶠ N in Filter.atTop, freq ω₁ N - freq y N < (1 / 20 : ℝ) :=
      hsub.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
    filter_upwards [hev_lt, hsmall] with N h1 h2
    linarith
  have hω₂_ev : ∀ᶠ N in Filter.atTop, (11 / 20 : ℝ) ≤ freq ω₂ N := by
    have hbig : ∀ᶠ N in Filter.atTop, (19 / 20 : ℝ) < freq ω₂ N + freq y N :=
      hadd.eventually (Ioi_mem_nhds (by norm_num : (19 / 20 : ℝ) < 1))
    filter_upwards [hev_lt, hbig] with N h1 h2
    linarith
  have hls₁ : Filter.limsup (freq ω₁) Filter.atTop ≤ (9 / 20 : ℝ) :=
    Filter.limsup_le_of_le (isCoboundedUnder_freq ω₁ id) hω₁_ev
  have hls₂ : (11 / 20 : ℝ) ≤ Filter.limsup (freq ω₂) Filter.atTop :=
    Filter.le_limsup_of_frequently_le hω₂_ev.frequently (isBoundedUnder_freq ω₂ id)
  have heq := (conditionTUFull_iff.mp hTU) hν₁_mem hν₂_mem hν₁_irr htail
  rw [Real.sqrt_sq hω₁_pos.le, Real.sqrt_sq hω₂_pos.le] at heq
  linarith

/-! ### The map `ysq x = √(x ^ 2 + 1 / 4)` and non-square dyadic radicands -/

/-- Lower bound `1 / 2 ≤ ysq x` for every real `x`. -/
theorem half_le_ysq (x : ℝ) : (1 / 2 : ℝ) ≤ ysq x := by
  rw [ysq_def]
  have h : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Strict lower bound `1 / 2 < ysq x` whenever `x ≠ 0`. -/
theorem half_lt_ysq {x : ℝ} (hx : x ≠ 0) : (1 / 2 : ℝ) < ysq x := by
  rw [ysq_def]
  have h : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_pos_of_ne_zero hx])

/-- Upper bound `ysq x < 1` whenever `|x| < 1 / 2`. -/
theorem ysq_lt_one {x : ℝ} (hx : |x| < 1 / 2) : ysq x < 1 := by
  rw [ysq_def]
  have hx2 : x ^ 2 < 1 / 4 := by
    have habs : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x]
  calc
    Real.sqrt (x ^ 2 + 1 / 4) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    _ = 1 := Real.sqrt_one

/-- For every real `x`, `x ^ 2` and `ysq x ^ 2` have the same dyadic tail. -/
theorem sameTail_sq_ysq_sq (x : ℝ) : SameTail (x ^ 2) (ysq x ^ 2) := by
  rw [sameTail_iff, ysq_sq]
  have hdiff : x ^ 2 + 1 / 4 - x ^ 2 = ((1 : ℤ) : ℝ) / (2 : ℝ) ^ 2 := by norm_num
  rw [hdiff]
  exact div_two_pow_mem_dyadicSubring 1 2

/-- For `q ≥ 2` and odd `A < 2 ^ (q - 1)`, the integer `A ^ 2 + 4 ^ q` is not a perfect square. -/
theorem not_isSquare_add_four_pow {q A : ℕ} (hq : 2 ≤ q) (hA_odd : Odd A)
    (hA_lt : A < 2 ^ (q - 1)) :
    ¬ IsSquare (A ^ 2 + 4 ^ q) := by
  rintro ⟨Z, hZ⟩
  have hZ_sq : A ^ 2 + 4 ^ q = Z ^ 2 := by simpa [sq] using hZ
  have hA_le_Z : A ≤ Z := by
    by_contra hlt
    have hZA : Z < A := Nat.lt_of_not_ge hlt
    have hsq : Z ^ 2 < A ^ 2 := Nat.pow_lt_pow_left hZA (by norm_num)
    have h4pos : 0 < 4 ^ q := by positivity
    omega
  have hfact : (Z - A) * (Z + A) = 2 ^ (2 * q) := by
    have h4 : 4 ^ q = 2 ^ (2 * q) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    zify [hA_le_Z] at hZ_sq ⊢
    have h4z : ((4 : ℕ) ^ q : ℤ) = ((2 : ℕ) ^ (2 * q) : ℤ) := by exact_mod_cast h4
    nlinarith
  have hdvd₁ : (Z - A) ∣ 2 ^ (2 * q) := ⟨Z + A, hfact.symm⟩
  have hdvd₂ : (Z + A) ∣ 2 ^ (2 * q) := ⟨Z - A, by
    rw [mul_comm (Z + A) (Z - A)]
    exact hfact.symm⟩
  obtain ⟨α, _, hα⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd₁
  obtain ⟨β, _, hβ⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd₂
  have hsum_exp : α + β = 2 * q := by
    have hpow : 2 ^ (α + β) = 2 ^ (2 * q) := by rw [pow_add, ← hα, ← hβ, hfact]
    exact Nat.pow_right_injective (by norm_num : 1 < 2) hpow
  have hA_pos : 0 < A := by
    rcases hA_odd with ⟨t, rfl⟩
    omega
  have hlt_pow : 2 ^ α < 2 ^ β := by omega
  have hα_lt_β : α < β := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt_pow
  have h2A : 2 * A = 2 ^ β - 2 ^ α := by omega
  have hα_ne_zero : α ≠ 0 := by
    intro h0
    subst h0
    have hβ_pos : 1 ≤ β := by omega
    have h2dvd : 2 ∣ 2 ^ β := dvd_pow_self 2 (by omega)
    have hodd_rhs : Odd (2 ^ β - 1) := by
      obtain ⟨t, ht⟩ := h2dvd
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        subst this
        have hpos : 0 < 2 ^ β := by positivity
        omega
      refine ⟨t - 1, by omega⟩
    have heven_lhs : Even (2 * A) := ⟨A, by ring⟩
    have h2A' : 2 * A = 2 ^ β - 1 := by simpa using h2A
    rw [← h2A'] at hodd_rhs
    exact (Nat.not_even_iff_odd.mpr hodd_rhs) heven_lhs
  have hα_le_one : α ≤ 1 := by
    by_contra hge2
    have hα2 : 2 ≤ α := by omega
    have hβ2 : 2 ≤ β := by omega
    have h4α : 4 ∣ 2 ^ α := by
      rw [show α = (α - 2) + 2 by omega, pow_add]
      exact ⟨2 ^ (α - 2), by ring⟩
    have h4β : 4 ∣ 2 ^ β := by
      rw [show β = (β - 2) + 2 by omega, pow_add]
      exact ⟨2 ^ (β - 2), by ring⟩
    have h4_2A : 4 ∣ 2 * A := by
      rw [h2A]
      exact Nat.dvd_sub h4β h4α
    rcases hA_odd with ⟨t, rfl⟩
    omega
  have hα_eq : α = 1 := by omega
  have hβ_eq : β = 2 * q - 1 := by omega
  have hA_eq : A = 2 ^ (2 * q - 2) - 1 := by
    have hpowβ : 2 ^ β = 2 * 2 ^ (2 * q - 2) := by
      rw [hβ_eq, show 2 * q - 1 = (2 * q - 2) + 1 by omega, pow_succ']
    have hpowα : 2 ^ α = 2 := by rw [hα_eq]; norm_num
    have hpos : 1 ≤ 2 ^ (2 * q - 2) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hge : 2 ^ (q - 1) + 1 ≤ 2 ^ (2 * q - 2) := by
    have hq_le : q ≤ 2 * q - 2 := by omega
    have hpow_le : 2 ^ q ≤ 2 ^ (2 * q - 2) :=
      Nat.pow_le_pow_right (by norm_num) hq_le
    have hdouble : 2 ^ q = 2 * 2 ^ (q - 1) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  omega

/-- For `n ≥ 3` and odd `A < 2 ^ (n - 2)`, the value `ysq (A / 2 ^ n)` is irrational. -/
theorem ysq_dyadic_irrational {n A : ℕ} (hn : 3 ≤ n) (hA_odd : Odd A) (hA_lt : A < 2 ^ (n - 2)) :
    Irrational (ysq ((A : ℝ) / (2 : ℝ) ^ n)) := by
  have hns : ¬ IsSquare (A ^ 2 + 4 ^ (n - 1)) :=
    not_isSquare_add_four_pow (q := n - 1) (by omega) hA_odd (by simpa [Nat.sub_sub] using hA_lt)
  have hirr_sqrt : Irrational (Real.sqrt ((A ^ 2 + 4 ^ (n - 1) : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr hns
  have heq : ysq ((A : ℝ) / (2 : ℝ) ^ n) =
      Real.sqrt ((A ^ 2 + 4 ^ (n - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [ysq_def]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hrad : ((A : ℝ) / (2 : ℝ) ^ n) ^ 2 + 1 / 4 =
        ((A ^ 2 + 4 ^ (n - 1) : ℕ) : ℝ) / ((2 : ℝ) ^ n) ^ 2 := by
      have h4 : (4 : ℝ) ^ (n - 1) = ((2 : ℝ) ^ n) ^ 2 / 4 := by
        have hn_eq : 2 * n = 2 * (n - 1) + 2 := by omega
        calc
          (4 : ℝ) ^ (n - 1) = ((2 : ℝ) ^ 2) ^ (n - 1) := by norm_num
          _ = (2 : ℝ) ^ (2 * (n - 1)) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ (2 * (n - 1) + 2) / 4 := by rw [pow_add]; norm_num
          _ = (2 : ℝ) ^ (2 * n) / 4 := by rw [← hn_eq]
          _ = ((2 : ℝ) ^ n) ^ 2 / 4 := by rw [mul_comm, pow_mul]
      push_cast
      rw [h4]
      field_simp [hpow_pos.ne']
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hpow_pos.le]
  rw [heq]
  have hq : ((2 : ℚ) ^ n) ≠ 0 := by positivity
  simpa [Rat.cast_pow, Rat.cast_ofNat] using hirr_sqrt.div_ratCast hq

/-- For `n ≥ 3` and odd `A < 2 ^ (n - 2)`, `ysq (A / 2 ^ n)` lies in `(1 / 2, 1)` and has square
in `dyadicSubring`. -/
theorem ysq_dyadic_bounds {n A : ℕ} (hn : 3 ≤ n) (hA_odd : Odd A) (hA_lt : A < 2 ^ (n - 2)) :
    1 / 2 < ysq ((A : ℝ) / (2 : ℝ) ^ n) ∧ ysq ((A : ℝ) / (2 : ℝ) ^ n) < 1 ∧
      (ysq ((A : ℝ) / (2 : ℝ) ^ n)) ^ 2 ∈ dyadicSubring := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by
    rcases hA_odd with ⟨t, rfl⟩
    positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hx_pos : (0 : ℝ) < (A : ℝ) / (2 : ℝ) ^ n := div_pos hA_pos hpow_pos
  have hx_lt_quarter : (A : ℝ) / (2 : ℝ) ^ n < 1 / 4 := by
    have hA_ltR : (A : ℝ) < (2 : ℝ) ^ (n - 2) := by exact_mod_cast hA_lt
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 4 := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      norm_num
    rw [div_lt_iff₀ hpow_pos, hpow]
    linarith
  refine ⟨half_lt_ysq hx_pos.ne', ysq_lt_one ?_, ?_⟩
  · rw [abs_of_pos hx_pos]
    linarith
  · rw [ysq_sq]
    have hx_mem : (A : ℝ) / (2 : ℝ) ^ n ∈ dyadicSubring := by
      simpa using div_two_pow_mem_dyadicSubring (A : ℤ) n
    have hquarter : (1 / 4 : ℝ) ∈ dyadicSubring := by
      simpa [show (1 / 4 : ℝ) = ((1 : ℤ) : ℝ) / (2 : ℝ) ^ 2 by norm_num] using
        div_two_pow_mem_dyadicSubring 1 2
    exact dyadicSubring.add_mem (dyadicSubring.pow_mem hx_mem 2) hquarter

/-! ### Bootstrap step -/

/-- Under `ConditionTUFull`, for `n ≥ 3`, odd `A < 2 ^ (n - 2)`, and any threshold `B : ℕ`, there
exists `m ≥ B` such that `bdig (ysq (A / 2 ^ n)) m = 0` and
`2 / 5 ≤ freq (ysq (A / 2 ^ n)) (m - 1)`. -/
theorem bootstrap_step (hTU : ConditionTUFull) {n A : ℕ} (hn : 3 ≤ n) (hA_odd : Odd A)
    (hA_lt : A < 2 ^ (n - 2)) (B : ℕ) :
    ∃ m ≥ B, bdig (ysq ((A : ℝ) / (2 : ℝ) ^ n)) m = 0 ∧
      (2 / 5 : ℝ) ≤ freq (ysq ((A : ℝ) / (2 : ℝ) ^ n)) (m - 1) := by
  have hirr := ysq_dyadic_irrational hn hA_odd hA_lt
  obtain ⟨hlo, hhi, hsq⟩ := ysq_dyadic_bounds hn hA_odd hA_lt
  have hfreq := frequently_freq_ge hTU hirr hlo hhi hsq
  obtain ⟨M, hMB, hM_ge⟩ := (Filter.frequently_atTop.mp hfreq) (B + 1)
  obtain ⟨m, hm_gt, hm_zero, hm_freq⟩ := exists_zero_freq (ysq ((A : ℝ) / (2 : ℝ) ^ n))
    (M := M) (by omega)
  exact ⟨m, by omega, hm_zero, le_trans hM_ge hm_freq⟩

/-! ### The sparse dyadic construction -/

private structure BootstrapState (hTU : ConditionTUFull) where
  n : ℕ
  A : ℕ
  hn : 3 ≤ n
  hA_odd : Odd A
  hA_lt : A < 2 ^ (n - 2)

private noncomputable def bootstrapStepState (hTU : ConditionTUFull) (j : ℕ)
    (s : BootstrapState hTU) : BootstrapState hTU :=
  let hex := bootstrap_step hTU s.hn s.hA_odd s.hA_lt (4 * (j + 1) * s.n + 4)
  let m : ℕ := Classical.choose hex
  have hm_spec := Classical.choose_spec hex
  have hm_ge : 4 * (j + 1) * s.n + 4 ≤ m := hm_spec.1
  have hm_ge3 : 3 ≤ m := by omega
  have hsn_lt_m : s.n < m := by
    have : 4 * (j + 1) * s.n ≥ 4 * s.n := by
      have h1 : 1 ≤ j + 1 := Nat.succ_pos j
      nlinarith
    omega
  have hA'_odd : Odd (2 ^ (m - s.n) * s.A + 1) := by
    have hd : 1 ≤ m - s.n := by omega
    have hpow_even : Even (2 ^ (m - s.n)) := by
      rw [show m - s.n = (m - s.n - 1) + 1 by omega, pow_succ']
      exact ⟨2 ^ (m - s.n - 1), by ring⟩
    obtain ⟨t, ht⟩ := hpow_even
    refine ⟨t * s.A, ?_⟩
    rw [ht]
    ring
  have hA'_lt : 2 ^ (m - s.n) * s.A + 1 < 2 ^ (m - 2) := by
    have h1 : s.A + 1 ≤ 2 ^ (s.n - 2) := s.hA_lt
    have h2 : 2 ^ (m - s.n) * s.A + 2 ^ (m - s.n) ≤ 2 ^ (m - s.n) * 2 ^ (s.n - 2) := by
      have := Nat.mul_le_mul_left (2 ^ (m - s.n)) h1
      linarith
    have hpow_eq : 2 ^ (m - s.n) * 2 ^ (s.n - 2) = 2 ^ (m - 2) := by
      rw [← pow_add]
      congr 1
      have := s.hn
      omega
    have hpow_gt1 : 1 < 2 ^ (m - s.n) := by
      have : 1 ≤ m - s.n := by omega
      calc
        1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - s.n) := Nat.pow_le_pow_right (by norm_num) this
    omega
  ⟨m, 2 ^ (m - s.n) * s.A + 1, hm_ge3, hA'_odd, hA'_lt⟩

private noncomputable def bootstrapState (hTU : ConditionTUFull) : ℕ → BootstrapState hTU
  | 0 => ⟨3, 1, le_rfl, ⟨0, rfl⟩, by norm_num⟩
  | j + 1 => bootstrapStepState hTU j (bootstrapState hTU j)

/-- The `j`-th exponent `n_j` in the sparse dyadic bootstrap construction under `hTU`. -/
noncomputable def bootstrapN (hTU : ConditionTUFull) (j : ℕ) : ℕ :=
  (bootstrapState hTU j).n

/-- The `j`-th odd dyadic numerator `A_j` in the sparse dyadic bootstrap construction under
`hTU`. -/
noncomputable def bootstrapA (hTU : ConditionTUFull) (j : ℕ) : ℕ :=
  (bootstrapState hTU j).A

/-- The `j`-th partial dyadic sum `x_j = A_j / 2 ^ n_j` in the bootstrap construction. -/
noncomputable def bootstrapX (hTU : ConditionTUFull) (j : ℕ) : ℝ :=
  (bootstrapA hTU j : ℝ) / (2 : ℝ) ^ (bootstrapN hTU j)

/-- Definitional unfolding of `bootstrapX`. -/
theorem bootstrapX_def (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapX hTU j = (bootstrapA hTU j : ℝ) / (2 : ℝ) ^ (bootstrapN hTU j) := by
  rfl

/-- The sparse dyadic series limit `x = ∑' i, 2 ^ (-n_i)` in the bootstrap construction. -/
noncomputable def bootstrapXLim (hTU : ConditionTUFull) : ℝ :=
  ∑' i : ℕ, (2 : ℝ) ^ (-(bootstrapN hTU i : ℤ))

/-- Definitional unfolding of `bootstrapXLim`. -/
theorem bootstrapXLim_def (hTU : ConditionTUFull) :
    bootstrapXLim hTU = ∑' i : ℕ, (2 : ℝ) ^ (-(bootstrapN hTU i : ℤ)) := by
  rfl

/-- The `j`-th shifted square root `y_j = ysq (bootstrapX hTU j)` in the bootstrap
construction. -/
noncomputable def bootstrapY (hTU : ConditionTUFull) (j : ℕ) : ℝ :=
  ysq (bootstrapX hTU j)

/-- Definitional unfolding of `bootstrapY`. -/
theorem bootstrapY_def (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapY hTU j = ysq (bootstrapX hTU j) := by
  rfl

/-- Initial value `bootstrapN hTU 0 = 3`. -/
@[simp]
theorem bootstrapN_zero (hTU : ConditionTUFull) : bootstrapN hTU 0 = 3 := by
  rfl

/-- Initial value `bootstrapA hTU 0 = 1`. -/
@[simp]
theorem bootstrapA_zero (hTU : ConditionTUFull) : bootstrapA hTU 0 = 1 := by
  rfl

/-- Lower bound `3 ≤ bootstrapN hTU j` for every `j`. -/
theorem bootstrapN_ge_three (hTU : ConditionTUFull) (j : ℕ) : 3 ≤ bootstrapN hTU j := by
  exact (bootstrapState hTU j).hn

/-- Oddness of `bootstrapA hTU j` for every `j`. -/
theorem bootstrapA_odd (hTU : ConditionTUFull) (j : ℕ) : Odd (bootstrapA hTU j) := by
  exact (bootstrapState hTU j).hA_odd

/-- Upper bound `bootstrapA hTU j < 2 ^ (bootstrapN hTU j - 2)` for every `j`. -/
theorem bootstrapA_lt (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapA hTU j < 2 ^ (bootstrapN hTU j - 2) := by
  exact (bootstrapState hTU j).hA_lt

/-- Step recurrence `bootstrapA hTU (j + 1) = 2 ^ (n_{j+1} - n_j) * A_j + 1`. -/
theorem bootstrapA_succ (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapA hTU (j + 1) =
      2 ^ (bootstrapN hTU (j + 1) - bootstrapN hTU j) * bootstrapA hTU j + 1 := by
  rfl

/-- Gap lower bound `4 * (j + 1) * bootstrapN hTU j + 4 ≤ bootstrapN hTU (j + 1)`. -/
theorem bootstrapN_succ_ge (hTU : ConditionTUFull) (j : ℕ) :
    4 * (j + 1) * bootstrapN hTU j + 4 ≤ bootstrapN hTU (j + 1) := by
  let s := bootstrapState hTU j
  exact (Classical.choose_spec
    (bootstrap_step hTU s.hn s.hA_odd s.hA_lt (4 * (j + 1) * s.n + 4))).1

/-- At the chosen index `n_{j+1}`, the `n_{j+1}`-th dyadic digit of `y_j` vanishes. -/
theorem bdig_bootstrapY_succ_eq_zero (hTU : ConditionTUFull) (j : ℕ) :
    bdig (bootstrapY hTU j) (bootstrapN hTU (j + 1)) = 0 := by
  let s := bootstrapState hTU j
  exact (Classical.choose_spec
    (bootstrap_step hTU s.hn s.hA_odd s.hA_lt (4 * (j + 1) * s.n + 4))).2.1

/-- At horizon `n_{j+1} - 1`, the relative `1`-frequency of `y_j` is at least `2 / 5`. -/
theorem freq_bootstrapY_ge (hTU : ConditionTUFull) (j : ℕ) :
    (2 / 5 : ℝ) ≤ freq (bootstrapY hTU j) (bootstrapN hTU (j + 1) - 1) := by
  let s := bootstrapState hTU j
  exact (Classical.choose_spec
    (bootstrap_step hTU s.hn s.hA_odd s.hA_lt (4 * (j + 1) * s.n + 4))).2.2

/-- Strict monotonicity of the exponent sequence `j ↦ bootstrapN hTU j`. -/
theorem bootstrapN_strictMono (hTU : ConditionTUFull) : StrictMono (bootstrapN hTU) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hge := bootstrapN_succ_ge hTU j
  have h3 := bootstrapN_ge_three hTU j
  nlinarith

/-- Exponential lower bound `3 * 4 ^ j ≤ bootstrapN hTU j` for every `j`. -/
theorem bootstrapN_ge_three_mul_four_pow (hTU : ConditionTUFull) (j : ℕ) :
    3 * 4 ^ j ≤ bootstrapN hTU j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := bootstrapN_succ_ge hTU j
    have h4 : 4 * bootstrapN hTU j ≤ 4 * (j + 1) * bootstrapN hTU j := by
      have : 1 ≤ j + 1 := Nat.succ_pos j
      nlinarith
    rw [pow_succ']
    omega

/-- Step recurrence `bootstrapX hTU (j + 1) = bootstrapX hTU j + 2 ^ (-n_{j+1})`. -/
theorem bootstrapX_succ (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapX hTU (j + 1) =
      bootstrapX hTU j + (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) := by
  rw [bootstrapX_def, bootstrapX_def, bootstrapA_succ]
  have hlt : bootstrapN hTU j < bootstrapN hTU (j + 1) :=
    bootstrapN_strictMono hTU (Nat.lt_succ_self j)
  have hpow : (2 : ℝ) ^ bootstrapN hTU (j + 1) =
      (2 : ℝ) ^ (bootstrapN hTU (j + 1) - bootstrapN hTU j) * (2 : ℝ) ^ bootstrapN hTU j := by
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
  have h1 : (2 : ℝ) ^ (bootstrapN hTU (j + 1) - bootstrapN hTU j) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ bootstrapN hTU j ≠ 0 := by positivity
  rw [zpow_neg, zpow_natCast, inv_eq_one_div]
  push_cast
  rw [add_div, hpow]
  field_simp [h1, h2]

/-- Partial-sum identity `bootstrapX hTU j = ∑ i ∈ Finset.range (j + 1), 2 ^ (-n_i)`. -/
theorem bootstrapX_eq_sum (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapX hTU j = ∑ i ∈ Finset.range (j + 1), (2 : ℝ) ^ (-(bootstrapN hTU i : ℤ)) := by
  induction j with
  | zero =>
    rw [bootstrapX_def, bootstrapA_zero, bootstrapN_zero, Finset.sum_range_one,
      bootstrapN_zero, zpow_neg, zpow_natCast]
    norm_num
  | succ j ih =>
    rw [bootstrapX_succ, ih, ← Finset.sum_range_succ]

private lemma bootstrapN_add_ge (hTU : ConditionTUFull) (k i : ℕ) :
    bootstrapN hTU k + 2 * i ≤ bootstrapN hTU (i + k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := bootstrapN_succ_ge hTU (i + k)
    have h3 := bootstrapN_ge_three hTU (i + k)
    have hinc : bootstrapN hTU (i + k) + 2 ≤ bootstrapN hTU (i + k + 1) := by nlinarith
    have hidx : i + 1 + k = i + k + 1 := by omega
    rw [hidx]
    omega

private lemma summable_bootstrap_terms (hTU : ConditionTUFull) :
    Summable fun i : ℕ ↦ (2 : ℝ) ^ (-(bootstrapN hTU i : ℤ)) := by
  have hgeom : Summable fun i : ℕ ↦ ((1 / 2 : ℝ) ^ i) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hgeom
  have hi_le : i ≤ bootstrapN hTU i := by
    have h := bootstrapN_add_ge hTU 0 i
    simp at h
    omega
  rw [zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
  have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ bootstrapN hTU i :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi_le
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- Tail bound `bootstrapXLim hTU - bootstrapX hTU j ≤ (3 / 2) * 2 ^ (-n_{j+1})`. -/
theorem bootstrapXLim_sub_le (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapXLim hTU - bootstrapX hTU j ≤
      (3 / 2 : ℝ) * (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) := by
  have hsum := summable_bootstrap_terms hTU
  have hdecomp := hsum.sum_add_tsum_nat_add (j + 1)
  have hdiff : bootstrapXLim hTU - bootstrapX hTU j =
      ∑' i : ℕ, (2 : ℝ) ^ (-(bootstrapN hTU (i + (j + 1)) : ℤ)) := by
    rw [bootstrapXLim_def, bootstrapX_eq_sum]
    linarith
  rw [hdiff]
  have htail_sum : Summable fun i : ℕ ↦ (2 : ℝ) ^ (-(bootstrapN hTU (i + (j + 1)) : ℤ)) :=
    (summable_nat_add_iff (j + 1)).mpr hsum
  have hgeom : HasSum (fun i : ℕ ↦ (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) * (1 / 4 : ℝ) ^ i)
      ((2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) * (1 - 1 / 4 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ i : ℕ, (2 : ℝ) ^ (-(bootstrapN hTU (i + (j + 1)) : ℤ)) ≤
      (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) * (1 / 4 : ℝ) ^ i := fun i ↦ by
    have hni : bootstrapN hTU (j + 1) + 2 * i ≤ bootstrapN hTU (i + (j + 1)) :=
      bootstrapN_add_ge hTU (j + 1) i
    have hrhs : (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) * (1 / 4 : ℝ) ^ i =
        1 / (2 : ℝ) ^ (bootstrapN hTU (j + 1) + 2 * i) := by
      have h4 : (1 / 4 : ℝ) ^ i = 1 / (2 : ℝ) ^ (2 * i) := by
        rw [one_div_pow, pow_mul]
        norm_num
      rw [zpow_neg, zpow_natCast, inv_eq_one_div, h4, pow_add, one_div_mul_one_div]
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, hrhs]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hni)
  have htsum_le := htail_sum.tsum_le_tsum hle hgeom.summable
  rw [hgeom.tsum_eq] at htsum_le
  have h43 : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) := by positivity
  rw [h43] at htsum_le
  linarith

/-- Positivity of the tail `0 < bootstrapXLim hTU - bootstrapX hTU j`. -/
theorem bootstrapXLim_sub_pos (hTU : ConditionTUFull) (j : ℕ) :
    0 < bootstrapXLim hTU - bootstrapX hTU j := by
  have hsum := summable_bootstrap_terms hTU
  have hdecomp := hsum.sum_add_tsum_nat_add (j + 1)
  have hdiff : bootstrapXLim hTU - bootstrapX hTU j =
      ∑' i : ℕ, (2 : ℝ) ^ (-(bootstrapN hTU (i + (j + 1)) : ℤ)) := by
    rw [bootstrapXLim_def, bootstrapX_eq_sum]
    linarith
  rw [hdiff]
  have htail_sum : Summable fun i : ℕ ↦ (2 : ℝ) ^ (-(bootstrapN hTU (i + (j + 1)) : ℤ)) :=
    (summable_nat_add_iff (j + 1)).mpr hsum
  exact htail_sum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

/-- Positivity of `bootstrapXLim hTU`. -/
theorem bootstrapXLim_pos (hTU : ConditionTUFull) : 0 < bootstrapXLim hTU := by
  rw [bootstrapXLim_def]
  exact (summable_bootstrap_terms hTU).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

/-- Upper bound `bootstrapXLim hTU < 1 / 4`. -/
theorem bootstrapXLim_lt_quarter (hTU : ConditionTUFull) : bootstrapXLim hTU < 1 / 4 := by
  have hx0 : bootstrapX hTU 0 = 1 / 8 := by
    rw [bootstrapX_def, bootstrapA_zero, bootstrapN_zero]
    norm_num
  have htail := bootstrapXLim_sub_le hTU 0
  have hn1 : 16 ≤ bootstrapN hTU 1 := by
    have := bootstrapN_succ_ge hTU 0
    simp at this
    omega
  have hpow_le : (2 : ℝ) ^ (-(bootstrapN hTU 1 : ℤ)) ≤ 1 / 16 := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div]
    have h2 : (16 : ℝ) ≤ (2 : ℝ) ^ bootstrapN hTU 1 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ bootstrapN hTU 1 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) h2
  linarith

/-! ### Properties of the limit `x` -/

private lemma bootstrapX_pos (hTU : ConditionTUFull) (j : ℕ) : 0 < bootstrapX hTU j := by
  rw [bootstrapX_def]
  have hA_pos : (0 : ℝ) < (bootstrapA hTU j : ℝ) := by
    rcases bootstrapA_odd hTU j with ⟨t, ht⟩
    rw [ht]
    positivity
  exact div_pos hA_pos (by positivity)

private lemma bootstrapX_lt_quarter (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapX hTU j < 1 / 4 := by
  linarith [bootstrapXLim_sub_pos hTU j, bootstrapXLim_lt_quarter hTU]

private lemma bootstrapXLim_sq_sub_le (hTU : ConditionTUFull) (j : ℕ) :
    bootstrapXLim hTU ^ 2 - bootstrapX hTU j ^ 2 ≤
      (3 / 4 : ℝ) * (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) := by
  have hdiff_pos : 0 < bootstrapXLim hTU - bootstrapX hTU j := bootstrapXLim_sub_pos hTU j
  have hdiff_le := bootstrapXLim_sub_le hTU j
  have hsum_lt : bootstrapXLim hTU + bootstrapX hTU j < 1 / 2 := by
    linarith [bootstrapXLim_lt_quarter hTU, bootstrapX_lt_quarter hTU j]
  have hfact : bootstrapXLim hTU ^ 2 - bootstrapX hTU j ^ 2 =
      (bootstrapXLim hTU + bootstrapX hTU j) * (bootstrapXLim hTU - bootstrapX hTU j) := by ring
  rw [hfact]
  nlinarith

/-- The square `bootstrapXLim hTU ^ 2` is a Liouville number. -/
theorem liouville_sq_bootstrapXLim (hTU : ConditionTUFull) :
    Liouville (bootstrapXLim hTU ^ 2) := by
  intro k
  refine ⟨(bootstrapA hTU k : ℤ) ^ 2, (4 : ℤ) ^ (bootstrapN hTU k), ?_, ?_, ?_⟩
  · have h3 := bootstrapN_ge_three hTU k
    have : (4 : ℤ) ^ 1 ≤ (4 : ℤ) ^ bootstrapN hTU k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  · have hcast : (((bootstrapA hTU k : ℤ) ^ 2 : ℤ) : ℝ) /
        (((4 : ℤ) ^ bootstrapN hTU k : ℤ) : ℝ) = bootstrapX hTU k ^ 2 := by
      rw [bootstrapX_def, div_pow, ← pow_mul, mul_comm, pow_mul]
      push_cast
      norm_num
    rw [hcast]
    have hlt : bootstrapX hTU k < bootstrapXLim hTU := by linarith [bootstrapXLim_sub_pos hTU k]
    have hpos := bootstrapX_pos hTU k
    exact ne_of_gt (by nlinarith)
  · have hcast : (((bootstrapA hTU k : ℤ) ^ 2 : ℤ) : ℝ) /
        (((4 : ℤ) ^ bootstrapN hTU k : ℤ) : ℝ) = bootstrapX hTU k ^ 2 := by
      rw [bootstrapX_def, div_pow, ← pow_mul, mul_comm, pow_mul]
      push_cast
      norm_num
    rw [hcast]
    have hlt : bootstrapX hTU k < bootstrapXLim hTU := by linarith [bootstrapXLim_sub_pos hTU k]
    have hpos := bootstrapX_pos hTU k
    have hsub_pos : 0 < bootstrapXLim hTU ^ 2 - bootstrapX hTU k ^ 2 := by nlinarith
    rw [abs_of_pos hsub_pos]
    have hgap : 2 * k * bootstrapN hTU k ≤ bootstrapN hTU (k + 1) := by
      have hstep := bootstrapN_succ_ge hTU k
      nlinarith
    have hbound := bootstrapXLim_sq_sub_le hTU k
    have h2pow : (2 : ℝ) ^ (-(bootstrapN hTU (k + 1) : ℤ)) ≤
        1 / ((((4 : ℤ) ^ bootstrapN hTU k : ℤ) : ℝ) ^ k) := by
      have hrhs : (((4 : ℤ) ^ bootstrapN hTU k : ℤ) : ℝ) ^ k =
          (2 : ℝ) ^ (2 * k * bootstrapN hTU k) := by
        push_cast
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [zpow_neg, zpow_natCast, inv_eq_one_div, hrhs]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgap)
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (-(bootstrapN hTU (k + 1) : ℤ)) := by positivity
    linarith

/-- The square `bootstrapXLim hTU ^ 2` is irrational. -/
theorem irrational_sq_bootstrapXLim (hTU : ConditionTUFull) :
    Irrational (bootstrapXLim hTU ^ 2) :=
  (liouville_sq_bootstrapXLim hTU).irrational

private lemma bdig_bootstrapX_gt_eq_zero (hTU : ConditionTUFull) (j : ℕ) {m : ℕ}
    (hm : bootstrapN hTU j < m) : bdig (bootstrapX hTU j) m = 0 := by
  rw [bdig_def, bootstrapX_def]
  have hmul : (2 : ℝ) ^ m * ((bootstrapA hTU j : ℝ) / (2 : ℝ) ^ bootstrapN hTU j) =
      (((2 : ℤ) ^ (m - bootstrapN hTU j) * (bootstrapA hTU j : ℤ) : ℤ) : ℝ) := by
    have hpow : (2 : ℝ) ^ m =
        (2 : ℝ) ^ (m - bootstrapN hTU j) * (2 : ℝ) ^ bootstrapN hTU j := by
      rw [← pow_add, Nat.sub_add_cancel hm.le]
    have hne : (2 : ℝ) ^ bootstrapN hTU j ≠ 0 := by positivity
    push_cast
    rw [hpow]
    field_simp [hne]
  rw [hmul, Int.floor_intCast]
  have hd : 1 ≤ m - bootstrapN hTU j := by omega
  have heven : 2 ∣ (2 : ℤ) ^ (m - bootstrapN hTU j) := by
    rw [show m - bootstrapN hTU j = (m - bootstrapN hTU j - 1) + 1 by omega, pow_succ']
    exact ⟨(2 : ℤ) ^ (m - bootstrapN hTU j - 1), by ring⟩
  obtain ⟨t, ht⟩ := heven
  rw [ht]
  have hmod : (2 * t * (bootstrapA hTU j : ℤ)) % 2 = 0 := by
    rw [mul_assoc]
    exact Int.mul_emod_right 2 (t * (bootstrapA hTU j : ℤ))
  exact hmod

private lemma cnt_bootstrapX_le (hTU : ConditionTUFull) (j N : ℕ) :
    cnt (bootstrapX hTU j) N ≤ (j : ℤ) + 1 := by
  induction j with
  | zero =>
    have hx0 : bootstrapX hTU 0 = 0 + (2 : ℝ) ^ (-(3 : ℤ)) := by
      rw [bootstrapX_def, bootstrapA_zero, bootstrapN_zero]
      norm_num
    rw [hx0]
    have h := cnt_add_pow (z := (0 : ℝ)) (n := 3) (bdig_zero_real 3) N
    simpa using h
  | succ j ih =>
    rw [bootstrapX_succ]
    have hlt : bootstrapN hTU j < bootstrapN hTU (j + 1) :=
      bootstrapN_strictMono hTU (Nat.lt_succ_self j)
    have hzero := bdig_bootstrapX_gt_eq_zero hTU j hlt
    have hstep := cnt_add_pow hzero N
    push_cast
    linarith

private lemma four_pow_ge_sq (j : ℕ) : (j + 1) ^ 2 ≤ 3 * 4 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hbase : 2 * j + 3 ≤ 9 * 4 ^ j := by
      have : j + 1 ≤ 3 * 4 ^ j := by nlinarith
      nlinarith
    have hsq_exp : (j + 1 + 1) ^ 2 = (j + 1) ^ 2 + (2 * j + 3) := by ring
    have h4_exp : 3 * 4 ^ (j + 1) = 3 * 4 ^ j + 9 * 4 ^ j := by
      rw [pow_succ']
      ring
    omega

/-- Quadratic digit-count upper bound `cnt (bootstrapXLim hTU) N ^ 2 ≤ N + 1` for every `N`. -/
theorem cnt_bootstrapXLim_sq_le (hTU : ConditionTUFull) (N : ℕ) :
    (cnt (bootstrapXLim hTU) N) ^ 2 ≤ (N : ℤ) + 1 := by
  classical
  have hex : ∃ j : ℕ, N < bootstrapN hTU (j + 1) - 1 := by
    refine ⟨N, ?_⟩
    have hge := bootstrapN_ge_three_mul_four_pow hTU (N + 1)
    have hsq := four_pow_ge_sq (N + 1)
    have hlin : N + 2 ≤ (N + 1 + 1) ^ 2 := by nlinarith
    omega
  let j : ℕ := Nat.find hex
  have hj_lt : N < bootstrapN hTU (j + 1) - 1 := Nat.find_spec hex
  let m : ℕ := bootstrapN hTU (j + 1) - 1
  have hm_gt : bootstrapN hTU j < m := by
    have hstep := bootstrapN_succ_ge hTU j
    have h3 := bootstrapN_ge_three hTU j
    have h1 : 4 * bootstrapN hTU j + 4 ≤ bootstrapN hTU (j + 1) := by nlinarith
    dsimp [m]
    omega
  have hzero : bdig (bootstrapX hTU j) m = 0 := bdig_bootstrapX_gt_eq_zero hTU j hm_gt
  have hfl_ge : ⌊(2 : ℝ) ^ m * bootstrapX hTU j⌋ ≤ ⌊(2 : ℝ) ^ m * bootstrapXLim hTU⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith [bootstrapXLim_sub_pos hTU j])
      (by positivity))
  have hfl_le : ⌊(2 : ℝ) ^ m * bootstrapXLim hTU⌋ ≤ ⌊(2 : ℝ) ^ m * bootstrapX hTU j⌋ + 1 := by
    have hdiff_le := bootstrapXLim_sub_le hTU j
    have hmul_le : (2 : ℝ) ^ m * (bootstrapXLim hTU - bootstrapX hTU j) ≤ 3 / 4 := by
      have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ)) = 1 / 2 := by
        have hm1 : bootstrapN hTU (j + 1) = m + 1 := by
          have := bootstrapN_ge_three hTU (j + 1)
          omega
        rw [hm1, zpow_neg, zpow_natCast, pow_succ]
        have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hne]
      calc
        (2 : ℝ) ^ m * (bootstrapXLim hTU - bootstrapX hTU j)
            ≤ (2 : ℝ) ^ m * ((3 / 2 : ℝ) * (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ))) :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = (3 / 2 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(bootstrapN hTU (j + 1) : ℤ))) := by ring
        _ = 3 / 4 := by rw [hpow]; norm_num
    have hlt_floor : (2 : ℝ) ^ m * bootstrapXLim hTU <
        ((⌊(2 : ℝ) ^ m * bootstrapX hTU j⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * bootstrapX hTU j)]
    have hlt_int := Int.floor_lt.mpr hlt_floor
    omega
  have hcnt_eq : cnt (bootstrapXLim hTU) N = cnt (bootstrapX hTU j) N :=
    cnt_agree hzero hfl_ge hfl_le hj_lt
  have hcnt_le : cnt (bootstrapXLim hTU) N ≤ (j : ℤ) + 1 := by
    rw [hcnt_eq]
    exact cnt_bootstrapX_le hTU j N
  have hcnt_nonneg : 0 ≤ cnt (bootstrapXLim hTU) N := cnt_nonneg (bootstrapXLim hTU) N
  rcases eq_or_ne j 0 with hj0 | hj_pos
  · rw [hj0] at hcnt_le
    have hle1 : cnt (bootstrapXLim hTU) N ≤ 1 := by simpa using hcnt_le
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    nlinarith
  · have hN_ge : bootstrapN hTU j - 1 ≤ N := by
      have hmin := Nat.find_min hex (show j - 1 < j by omega)
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub] at hmin
      omega
    have h4pow : (j + 1) ^ 2 ≤ bootstrapN hTU j :=
      (four_pow_ge_sq j).trans (bootstrapN_ge_three_mul_four_pow hTU j)
    have hN_ge_sq : ((j : ℤ) + 1) ^ 2 ≤ (N : ℤ) + 1 := by
      have : (j + 1) ^ 2 ≤ N + 1 := by omega
      exact_mod_cast this
    nlinarith

/-- The relative `1`-frequency `freq (bootstrapXLim hTU)` converges to `0`. -/
theorem tendsto_freq_bootstrapXLim (hTU : ConditionTUFull) :
    Filter.Tendsto (freq (bootstrapXLim hTU)) Filter.atTop (nhds 0) := by
  have hsqrt_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (((N : ℝ) + 1) / (N : ℝ) ^ 2))
        Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ) ^ 2) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ 2) Filter.atTop (nhds 0) := by
        have hmul := h1.mul h1
        rw [mul_zero] at hmul
        refine hmul.congr fun N ↦ ?_
        ring
      have hsum : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) + (1 : ℝ) / (N : ℝ) ^ 2)
          Filter.atTop (nhds 0) := by
        simpa using h1.add h2
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        exact this.ne'
      field_simp [hN0]
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ freq_nonneg _ N) ?_ hsqrt_tendsto
  filter_upwards [Filter.eventually_ge_atTop 1] with N _
  have hsq_le : (freq (bootstrapXLim hTU) N) ^ 2 ≤ ((N : ℝ) + 1) / (N : ℝ) ^ 2 := by
    rw [freq_def, div_pow]
    have hcnt : ((cnt (bootstrapXLim hTU) N : ℝ) ^ 2) ≤ (N : ℝ) + 1 := by
      exact_mod_cast cnt_bootstrapXLim_sq_le hTU N
    exact div_le_div_of_nonneg_right hcnt (by positivity)
  calc
    freq (bootstrapXLim hTU) N = Real.sqrt ((freq (bootstrapXLim hTU) N) ^ 2) :=
      (Real.sqrt_sq (freq_nonneg _ N)).symm
    _ ≤ Real.sqrt (((N : ℝ) + 1) / (N : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq_le

/-- The relative `1`-frequency `freq (ysq (bootstrapXLim hTU)) N` is at least `2 / 5` infinitely
often. -/
theorem frequently_freq_ysq_bootstrapXLim (hTU : ConditionTUFull) :
    ∃ᶠ N in Filter.atTop, (2 / 5 : ℝ) ≤ freq (ysq (bootstrapXLim hTU)) N := by
  rw [Filter.frequently_atTop]
  intro K
  refine ⟨bootstrapN hTU (K + 1) - 1, ?_, ?_⟩
  · have hge := bootstrapN_ge_three_mul_four_pow hTU (K + 1)
    have hsq := four_pow_ge_sq (K + 1)
    have hlin : K + 1 ≤ (K + 1 + 1) ^ 2 := by nlinarith
    omega
  · let m : ℕ := bootstrapN hTU (K + 1)
    have hzero : bdig (bootstrapY hTU K) m = 0 := bdig_bootstrapY_succ_eq_zero hTU K
    have hfreqK : (2 / 5 : ℝ) ≤ freq (bootstrapY hTU K) (m - 1) := freq_bootstrapY_ge hTU K
    have hy_le : bootstrapY hTU K ≤ ysq (bootstrapXLim hTU) := by
      rw [bootstrapY_def, ysq_def, ysq_def]
      have hx_le : bootstrapX hTU K ≤ bootstrapXLim hTU :=
        le_of_lt (by linarith [bootstrapXLim_sub_pos hTU K])
      have hx_pos := bootstrapX_pos hTU K
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hy_diff_le : ysq (bootstrapXLim hTU) - bootstrapY hTU K ≤
        (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      have hy_sum_gt : 1 < ysq (bootstrapXLim hTU) + bootstrapY hTU K := by
        have h1 := half_lt_ysq (bootstrapXLim_pos hTU).ne'
        have h2 := half_lt_ysq (bootstrapX_pos hTU K).ne'
        rw [bootstrapY_def]
        linarith
      have hsq_diff : (ysq (bootstrapXLim hTU) + bootstrapY hTU K) *
          (ysq (bootstrapXLim hTU) - bootstrapY hTU K) =
          bootstrapXLim hTU ^ 2 - bootstrapX hTU K ^ 2 := by
        have h1 := ysq_sq (bootstrapXLim hTU)
        have h2 := ysq_sq (bootstrapX hTU K)
        rw [bootstrapY_def]
        nlinarith
      have hdiff_nonneg : 0 ≤ ysq (bootstrapXLim hTU) - bootstrapY hTU K := sub_nonneg.mpr hy_le
      have hle_sq : ysq (bootstrapXLim hTU) - bootstrapY hTU K ≤
          bootstrapXLim hTU ^ 2 - bootstrapX hTU K ^ 2 := by nlinarith
      exact hle_sq.trans (bootstrapXLim_sq_sub_le hTU K)
    have hfl_ge : ⌊(2 : ℝ) ^ m * bootstrapY hTU K⌋ ≤ ⌊(2 : ℝ) ^ m * ysq (bootstrapXLim hTU)⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hy_le (by positivity))
    have hfl_le : ⌊(2 : ℝ) ^ m * ysq (bootstrapXLim hTU)⌋ ≤
        ⌊(2 : ℝ) ^ m * bootstrapY hTU K⌋ + 1 := by
      have hmul_le : (2 : ℝ) ^ m * (ysq (bootstrapXLim hTU) - bootstrapY hTU K) ≤ 3 / 4 := by
        have hcancel : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
        calc
          (2 : ℝ) ^ m * (ysq (bootstrapXLim hTU) - bootstrapY hTU K)
              ≤ (2 : ℝ) ^ m * ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) :=
                mul_le_mul_of_nonneg_left hy_diff_le (by positivity)
          _ = (3 / 4 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ))) := by ring
          _ = 3 / 4 := by rw [hcancel, mul_one]
      have hlt_floor : (2 : ℝ) ^ m * ysq (bootstrapXLim hTU) <
          ((⌊(2 : ℝ) ^ m * bootstrapY hTU K⌋ + 2 : ℤ) : ℝ) := by
        push_cast
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * bootstrapY hTU K)]
      have hlt_int := Int.floor_lt.mpr hlt_floor
      omega
    have hm_lt : m - 1 < m :=
      Nat.sub_lt (by have := bootstrapN_ge_three hTU (K + 1); omega) one_pos
    have hcnt_eq : cnt (ysq (bootstrapXLim hTU)) (m - 1) = cnt (bootstrapY hTU K) (m - 1) :=
      cnt_agree hzero hfl_ge hfl_le hm_lt
    rw [freq_def, hcnt_eq, ← freq_def]
    exact hfreqK

/-! ### First proof of the refutation of Condition (TU) -/

/-- The full-sequence form `ConditionTUFull` of Isaac's Condition (TU) is false
(bootstrap proof). -/
theorem not_conditionTUFull_bootstrap : ¬ ConditionTUFull := by
  intro hTU
  let x : ℝ := bootstrapXLim hTU
  let ν : ℝ := x ^ 2
  let ν' : ℝ := x ^ 2 + 1 / 4
  have hx_pos : 0 < x := bootstrapXLim_pos hTU
  have hx_lt : x < 1 / 4 := bootstrapXLim_lt_quarter hTU
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ν]; nlinarith, by dsimp [ν]; nlinarith⟩
  have hν'_mem : ν' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ν']; nlinarith, by dsimp [ν']; nlinarith⟩
  have hν_irr : Irrational ν := irrational_sq_bootstrapXLim hTU
  have htail : SameTail ν ν' := by
    simpa [ν, ν', ysq_sq] using sameTail_sq_ysq_sq x
  have hls_ν : Filter.limsup (freq √ν) Filter.atTop = 0 := by
    have hsqrt : √ν = x := Real.sqrt_sq hx_pos.le
    rw [hsqrt]
    exact limsup_freq_eq_of_tendsto (tendsto_freq_bootstrapXLim hTU)
  have hls_ν' : (2 / 5 : ℝ) ≤ Filter.limsup (freq √ν') Filter.atTop := by
    have hsqrt : √ν' = ysq x := (ysq_def x).symm
    rw [hsqrt]
    exact Filter.le_limsup_of_frequently_le (frequently_freq_ysq_bootstrapXLim hTU)
      (isBoundedUnder_freq (ysq x) id)
  have heq := (conditionTUFull_iff.mp hTU) hν_mem hν'_mem hν_irr htail
  linarith

/-- Isaac's Condition (TU) is false (bootstrap proof). -/
theorem not_conditionTU_bootstrap : ¬ ConditionTU :=
  fun hTU ↦ not_conditionTUFull_bootstrap hTU.conditionTUFull

/-- The positive-index variant `ConditionTU_pos` of Isaac's Condition (TU) is false
(bootstrap proof). -/
theorem not_conditionTU_pos_bootstrap : ¬ ConditionTU_pos :=
  fun hTU ↦ not_conditionTUFull_bootstrap hTU.conditionTUFull

/-- Existence of a counterexample pair `(ν, ν')` to Condition (TU) along the full sequence
(derived from the bootstrap refutation). -/
theorem exists_counterexample_bootstrap :
    ∃ ν ν' : ℝ, ν ∈ Set.Ioo (0 : ℝ) 1 ∧ ν' ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational ν ∧ SameTail ν ν' ∧
      Filter.limsup (freq √ν) Filter.atTop ≠ Filter.limsup (freq √ν') Filter.atTop := by
  by_contra hno
  push Not at hno
  exact not_conditionTUFull_bootstrap (conditionTUFull_iff.mpr fun _ _ hν hν' hirr htail ↦
    hno _ _ hν hν' hirr htail)

end Papers.arxiv_2610_21899

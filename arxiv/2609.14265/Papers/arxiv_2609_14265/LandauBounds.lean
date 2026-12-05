module
/- Source paper attribution (adapted work):
   Adapted from Nathan Myles Nichols (https://arxiv.org/abs/2609.14265); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2609_14265/README.md. -/
public import PaperLib.NumberTheory.SelbergDelange.SatheSelberg
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# Fixed-Order Landau Bounds, Prime Avoidance, and Moving-Mask Estimates

Fixed-order Landau asymptotics, uniform window bounds, anchor weights, finite-prime-avoidance
asymptotics, and uniform moving-mask bounds for `arXiv:2609.14265`.

## Main declarations

- Counting functions and basic comparisons:
  `EnotsWolley.mem_Ico_one_ceil_iff`, `EnotsWolley.piEq`, `EnotsWolley.piEq_def`,
  `EnotsWolley.piLe`, `EnotsWolley.piLe_def`, `EnotsWolley.piEq_of_le_one`,
  `EnotsWolley.piLe_of_le_one`, `EnotsWolley.piEq_zero_of_one_lt`,
  `EnotsWolley.piLe_zero_of_one_lt`, `EnotsWolley.piEq_mono`, `EnotsWolley.piLe_mono`,
  `EnotsWolley.piEq_le_piLe`, `EnotsWolley.piEq_le_cardDistinctFactorsCount`,
  `EnotsWolley.cardDistinctFactorsCount_le_piEq_add_one`, `EnotsWolley.piLe_eq_sum_piEq`,
  `EnotsWolley.piLe_eq_one_add_sum_piEq`.
- Landau scale and uniform window estimates:
  `EnotsWolley.landauScale`, `EnotsWolley.landauScale_def`, `EnotsWolley.landauScale_pos`,
  `EnotsWolley.landauScale_div_isEquivalent`, `EnotsWolley.piEq_isEquivalent_landau`,
  `EnotsWolley.piLe_isEquivalent_landau`, `EnotsWolley.exists_piLe_le_landauScale`,
  `EnotsWolley.exists_piLe_div_le_window`, `EnotsWolley.exists_sSup_piLe_div_le_window`.
- Anchor weights:
  `EnotsWolley.anchorWeight`, `EnotsWolley.anchorWeight_def`,
  `EnotsWolley.anchorWeight_empty`, `EnotsWolley.anchorWeight_insert`,
  `EnotsWolley.anchorWeight_pos`.
- Finite prime avoidance:
  `EnotsWolley.piEqAvoid`, `EnotsWolley.piEqAvoid_def`,
  `EnotsWolley.piLeAvoid`, `EnotsWolley.piLeAvoid_def`,
  `EnotsWolley.piEqAvoid_empty`, `EnotsWolley.piLeAvoid_empty`,
  `EnotsWolley.piEqAvoid_le_piEq`, `EnotsWolley.piLeAvoid_le_piLe`,
  `EnotsWolley.piEqAvoid_le_piLeAvoid`, `EnotsWolley.piEqAvoid_mono`,
  `EnotsWolley.piLeAvoid_mono`, `EnotsWolley.piEqAvoid_isEquivalent_piEq`,
  `EnotsWolley.piLeAvoid_isEquivalent_piEq`.
- Moving forbidden prime bound:
  `EnotsWolley.pairMaskCount`, `EnotsWolley.pairMaskCount_def`,
  `EnotsWolley.exists_pairMaskCount_le_uniform`.

## Source correspondence

- `05-counting.tex` (`\label{sec:counting}`, lines 4–154 and
  266–308): fixed-order Landau asymptotic `\eqref{eq:landau}`, cumulative bound
  `\eqref{eq:landau-upper}`, uniform window bound `\eqref{eq:landau-window}`, anchor weight
  `\eqref{eq:anchor-weight}`, log-scaling `\eqref{eq:lambda-scaling}`, prime-avoidance lemma
  `\label{lem:forbidden-primes}`, and uniform moving-mask bound `\label{lem:moving-mask}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics

namespace EnotsWolley

/-! ### Counting functions and elementary comparisons -/

/-- Membership in `Finset.Ico 1 ⌈X⌉₊` characterizes positive integers strictly below `X`. -/
theorem mem_Ico_one_ceil_iff {n : ℕ} {X : ℝ} :
    n ∈ Finset.Ico 1 ⌈X⌉₊ ↔ 1 ≤ n ∧ (n : ℝ) < X := by
  rw [Finset.mem_Ico, Nat.lt_ceil]

/-- Number of positive integers `n < X` with exactly `j` distinct prime factors. -/
noncomputable def piEq (j : ℕ) (X : ℝ) : ℕ :=
  ((Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j)).card

/-- Number of positive integers `n < X` with at most `j` distinct prime factors. -/
noncomputable def piLe (j : ℕ) (X : ℝ) : ℕ :=
  ((Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n ≤ j)).card

/-- Definitional expansion of `piEq`. -/
theorem piEq_def (j : ℕ) (X : ℝ) :
    piEq j X =
      ((Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j)).card :=
  rfl

/-- Definitional expansion of `piLe`. -/
theorem piLe_def (j : ℕ) (X : ℝ) :
    piLe j X =
      ((Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n ≤ j)).card :=
  rfl

/-- For `X ≤ 1`, there are no positive integers `n < X`, so `piEq j X = 0`. -/
@[simp, grind =]
theorem piEq_of_le_one (j : ℕ) {X : ℝ} (hX : X ≤ 1) : piEq j X = 0 := by
  have hceil : ⌈X⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hX)
  rw [piEq_def, Finset.Ico_eq_empty_iff.mpr (not_lt.mpr hceil)]
  simp

/-- For `X ≤ 1`, there are no positive integers `n < X`, so `piLe j X = 0`. -/
@[simp, grind =]
theorem piLe_of_le_one (j : ℕ) {X : ℝ} (hX : X ≤ 1) : piLe j X = 0 := by
  have hceil : ⌈X⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hX)
  rw [piLe_def, Finset.Ico_eq_empty_iff.mpr (not_lt.mpr hceil)]
  simp

/-- For `1 < X`, `1` is the sole positive integer below `X` with `0` distinct prime factors. -/
@[simp, grind =]
theorem piEq_zero_of_one_lt {X : ℝ} (hX : 1 < X) : piEq 0 X = 1 := by
  have hset :
      (Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = 0) =
        {1} := by
    ext n
    simp only [Finset.mem_filter, mem_Ico_one_ceil_iff, Finset.mem_singleton,
      ArithmeticFunction.cardDistinctFactors_eq_zero]
    constructor
    · rintro ⟨⟨hn1, _⟩, hn0⟩; omega
    · rintro rfl; exact ⟨⟨le_rfl, by exact_mod_cast hX⟩, le_rfl⟩
  rw [piEq_def, hset, Finset.card_singleton]

/-- For `1 < X`, `1` is the sole positive integer below `X` with at most `0` distinct prime
factors. -/
@[simp, grind =]
theorem piLe_zero_of_one_lt {X : ℝ} (hX : 1 < X) : piLe 0 X = 1 := by
  have hset :
      (Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n ≤ 0) =
        {1} := by
    ext n
    simp only [Finset.mem_filter, mem_Ico_one_ceil_iff, Finset.mem_singleton, Nat.le_zero,
      ArithmeticFunction.cardDistinctFactors_eq_zero]
    constructor
    · rintro ⟨⟨hn1, _⟩, hn0⟩; omega
    · rintro rfl; exact ⟨⟨le_rfl, by exact_mod_cast hX⟩, le_rfl⟩
  rw [piLe_def, hset, Finset.card_singleton]

/-- `piEq j` is monotone in its real upper bound. -/
theorem piEq_mono (j : ℕ) : Monotone (piEq j) :=
  fun _ _ hxy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Ico_subset_Ico_right (Nat.ceil_mono hxy)

/-- `piLe j` is monotone in its real upper bound. -/
theorem piLe_mono (j : ℕ) : Monotone (piLe j) :=
  fun _ _ hxy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Ico_subset_Ico_right (Nat.ceil_mono hxy)

/-- Every integer counted by `piEq j X` is counted by `piLe j X`. -/
theorem piEq_le_piLe (j : ℕ) (X : ℝ) : piEq j X ≤ piLe j X :=
  Finset.card_le_card fun _ hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.le⟩

/-- Strict-cutoff counting is bounded above by the floor-based `cardDistinctFactorsCount`. -/
theorem piEq_le_cardDistinctFactorsCount (j : ℕ) (X : ℝ) :
    piEq j X ≤ ArithmeticFunction.cardDistinctFactorsCount j X := by
  rw [piEq_def, ArithmeticFunction.cardDistinctFactorsCount_def]
  refine Finset.card_le_card (Finset.filter_subset_filter _ fun n hn ↦ ?_)
  rw [mem_Ico_one_ceil_iff] at hn
  exact Finset.mem_Icc.mpr ⟨hn.1, Nat.le_floor hn.2.le⟩

/-- Floor-based `cardDistinctFactorsCount` exceeds `piEq` by at most `1` (from the possible
integer endpoint `X`). -/
theorem cardDistinctFactorsCount_le_piEq_add_one (j : ℕ) (X : ℝ) :
    ArithmeticFunction.cardDistinctFactorsCount j X ≤ piEq j X + 1 := by
  rw [ArithmeticFunction.cardDistinctFactorsCount_def, piEq_def]
  set S := (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j)
  set T := (Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j)
  have hsub : S ⊆ insert ⌊X⌋₊ T := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    have hX1 : 1 ≤ X := by
      by_contra hlt
      push Not at hlt
      have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
      omega
    have hn_le : (n : ℝ) ≤ X :=
      (by exact_mod_cast hn.1.2 : (n : ℝ) ≤ ⌊X⌋₊).trans (Nat.floor_le (by linarith))
    rcases lt_or_eq_of_le hn_le with hlt | heq
    · exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨mem_Ico_one_ceil_iff.mpr ⟨hn.1.1, hlt⟩, hn.2⟩)
    · have hn_fl : n = ⌊X⌋₊ := by
        have hfl_n : ⌊X⌋₊ = n := by rw [← heq, Nat.floor_natCast]
        exact hfl_n.symm
      rw [hn_fl]
      exact Finset.mem_insert_self _ _
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Cumulative decomposition of `piLe` as the sum of `piEq k X` over `0 ≤ k ≤ j`. -/
theorem piLe_eq_sum_piEq (j : ℕ) (X : ℝ) :
    piLe j X = ∑ k ∈ Finset.range (j + 1), piEq k X := by
  let f : ℕ → Finset ℕ := fun k ↦
    (Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = k)
  have hdisj : Set.PairwiseDisjoint (Finset.range (j + 1) : Set ℕ) f := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hna hnb
    simp only [f, Finset.mem_filter] at hna hnb
    exact hab (hna.2.symm.trans hnb.2)
  have hset :
      (Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n ≤ j) =
        (Finset.range (j + 1)).biUnion f := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, f]
    constructor
    · rintro ⟨hn, hle⟩
      exact ⟨ArithmeticFunction.cardDistinctFactors n, Nat.lt_succ_of_le hle, hn, rfl⟩
    · rintro ⟨k, hk, hn, rfl⟩
      exact ⟨hn, Nat.lt_succ_iff.mp hk⟩
  rw [piLe_def, hset, Finset.card_biUnion hdisj]
  rfl

/-- For `1 < X`, `piLe j X` splits into the rank-`0` singleton `{1}` and the positive ranks
`1 ≤ k ≤ j`. -/
theorem piLe_eq_one_add_sum_piEq {j : ℕ} {X : ℝ} (hX : 1 < X) :
    piLe j X = 1 + ∑ k ∈ Finset.Icc 1 j, piEq k X := by
  rw [piLe_eq_sum_piEq, Finset.sum_range_succ', piEq_zero_of_one_lt hX, add_comm]
  congr 1
  have himg : Finset.Icc 1 j = (Finset.range j).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hj⟩ ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩
  rw [himg, Finset.sum_image fun _ _ _ _ h ↦ by omega]

/-! ### Landau scale and fixed-order asymptotics -/

/-- The classical Landau scale `(X / log X) * (log (log X)) ^ (j - 1)`. -/
noncomputable def landauScale (j : ℕ) (X : ℝ) : ℝ :=
  X / Real.log X * (Real.log (Real.log X)) ^ (j - 1)

/-- Definitional expansion of `landauScale`. -/
theorem landauScale_def (j : ℕ) (X : ℝ) :
    landauScale j X = X / Real.log X * (Real.log (Real.log X)) ^ (j - 1) :=
  rfl

/-- Positivity of `landauScale j X` for `exp 1 < X`. -/
theorem landauScale_pos (j : ℕ) {X : ℝ} (hX : Real.exp 1 < X) : 0 < landauScale j X := by
  have hX0 : 0 < X := (Real.exp_pos 1).trans hX
  have hlog : 1 < Real.log X := (Real.lt_log_iff_exp_lt hX0).mpr hX
  have hll : 0 < Real.log (Real.log X) := Real.log_pos hlog
  rw [landauScale_def]
  positivity

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have h := two_lt_exp_one
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

private lemma tendsto_log_log_atTop :
    Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun X : ℝ ↦ Real.log (Real.log (Real.log X))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

private lemma tendsto_sqrt_atTop' : Tendsto Real.sqrt atTop atTop := by
  rw [Tendsto, Filter.map_le_iff_le_comap]
  intro s hs
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
  rw [Filter.mem_atTop_sets] at ht ⊢
  obtain ⟨b, hb⟩ := ht
  refine ⟨(max b 0) ^ 2, fun y hy ↦ hts (hb (Real.sqrt y) ?_)⟩
  exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm ▸ Real.sqrt_le_sqrt hy)

private lemma tendsto_pow_log_div_sqrt_atTop (k : ℕ) :
    Tendsto (fun X : ℝ ↦ (Real.log X) ^ k / Real.sqrt X) atTop (nhds 0) := by
  have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_sqrt_atTop').const_mul ((2 : ℝ) ^ k)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  dsimp only [Function.comp_apply]
  have hX0 : 0 ≤ X := by linarith
  rw [Real.log_sqrt hX0, one_mul, add_zero, div_pow, ← mul_div_assoc,
    mul_comm ((2 : ℝ) ^ k), div_mul_cancel₀ _ (pow_ne_zero k two_ne_zero)]

private lemma tendsto_landauScale_atTop (j : ℕ) :
    Tendsto (landauScale j) atTop atTop := by
  have h1 : ∀ᶠ X : ℝ in atTop, Real.sqrt X ≤ landauScale j X := by
    have hlim := tendsto_pow_log_div_sqrt_atTop 1
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
      hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with X hX hrat
    have hX_pos : 0 < X := (Real.exp_pos _).trans_le hX
    have hX_exp1 : Real.exp 1 < X :=
      (Real.exp_lt_exp.mpr (by linarith [two_lt_exp_one])).trans_le hX
    have hlog_pos : 0 < Real.log X :=
      Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX_exp1)
    have hll_ge1 : 1 ≤ Real.log (Real.log X) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1)
        ((Real.le_log_iff_exp_le hX_pos).mpr hX)
    have hpow_ge1 : 1 ≤ (Real.log (Real.log X)) ^ (j - 1) := one_le_pow₀ hll_ge1
    have hs_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
    have hlog_le_sqrt : Real.log X ≤ Real.sqrt X := by
      rw [pow_one] at hrat
      exact (div_le_one hs_pos).mp hrat
    have hsqrt_le : Real.sqrt X ≤ X / Real.log X := by
      rw [le_div_iff₀ hlog_pos]
      calc Real.sqrt X * Real.log X ≤ Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_left hlog_le_sqrt hs_pos.le
        _ = X := Real.mul_self_sqrt hX_pos.le
    calc Real.sqrt X ≤ X / Real.log X := hsqrt_le
      _ ≤ X / Real.log X * (Real.log (Real.log X)) ^ (j - 1) :=
          le_mul_of_one_le_right (div_nonneg hX_pos.le hlog_pos.le) hpow_ge1
      _ = landauScale j X := (landauScale_def j X).symm
  exact tendsto_atTop_mono' atTop h1 tendsto_sqrt_atTop'

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s his ih =>
      have hi : Tendsto (f i) l (nhds 0) := hf i (Finset.mem_insert_self i s)
      have hs : Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (nhds 0) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sum_insert his, add_zero] using hi.add hs

private lemma log_div_isEquivalent_log {u : ℝ} (hu : 0 < u) :
    (fun X : ℝ ↦ Real.log (X / u)) ~[atTop] Real.log := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun X : ℝ ↦ 1 - Real.log u / Real.log X) atTop (nhds 1) := by
      have h0 : Tendsto (fun X : ℝ ↦ Real.log u / Real.log X) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      simpa using tendsto_const_nhds.sub h0
    refine hlim.congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop 1] with X hlog hX
    have hX_ne : X ≠ 0 := by linarith
    have hlog_ne : Real.log X ≠ 0 := by linarith
    dsimp only [Pi.div_apply]
    rw [Real.log_div hX_ne hu.ne', sub_div, div_self hlog_ne]
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hlog
    linarith

private lemma log_log_div_isEquivalent_log_log {u : ℝ} (hu : 0 < u) :
    (fun X : ℝ ↦ Real.log (Real.log (X / u))) ~[atTop] (fun X ↦ Real.log (Real.log X)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hsub : Tendsto (fun X : ℝ ↦ 1 - Real.log u / Real.log X) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hlog_sub :
        Tendsto (fun X : ℝ ↦ Real.log (1 - Real.log u / Real.log X)) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hsub
    have hquot :
        Tendsto (fun X : ℝ ↦ Real.log (1 - Real.log u / Real.log X) / Real.log (Real.log X))
          atTop (nhds 0) :=
      hlog_sub.div_atTop tendsto_log_log_atTop
    have hlim :
        Tendsto (fun X : ℝ ↦ 1 + Real.log (1 - Real.log u / Real.log X) / Real.log (Real.log X))
          atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hquot
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2 * |Real.log u|)),
      tendsto_log_log_atTop.eventually_ge_atTop 1] with X hX hlog hll
    have hX_ne : X ≠ 0 := by linarith
    have hlog_pos : 0 < Real.log X := by linarith [le_max_left 2 (2 * |Real.log u|)]
    have hlog_abs : 2 * |Real.log u| ≤ Real.log X := (le_max_right 2 _).trans hlog
    have hfac_pos : 0 < 1 - Real.log u / Real.log X := by
      have hdiv : |Real.log u| / Real.log X ≤ 1 / 2 := by
        rw [div_le_iff₀ hlog_pos]; linarith
      have : -(1 / 2 : ℝ) ≤ -(Real.log u / Real.log X) := by
        linarith [le_abs_self (Real.log u), div_le_div_of_nonneg_right
          (le_abs_self (Real.log u)) hlog_pos.le]
      linarith
    have hll_ne : Real.log (Real.log X) ≠ 0 := by linarith
    have hsplit : Real.log (X / u) = Real.log X * (1 - Real.log u / Real.log X) := by
      rw [Real.log_div hX_ne hu.ne', mul_sub, mul_one, mul_div_cancel₀ _ hlog_pos.ne']
    dsimp only [Pi.div_apply]
    rw [hsplit, Real.log_mul hlog_pos.ne' hfac_pos.ne', add_div, div_self hll_ne]
  · filter_upwards [tendsto_log_log_atTop.eventually_ge_atTop 1] with X hll
    linarith

/-- Scaling property `\eqref{eq:lambda-scaling}`: for fixed `u > 0`,
`landauScale j (X / u) ~ u⁻¹ * landauScale j X` as `X → ∞`. -/
theorem landauScale_div_isEquivalent (j : ℕ) {u : ℝ} (hu : 0 < u) :
    (fun X : ℝ ↦ landauScale j (X / u)) ~[atTop] (fun X ↦ u⁻¹ * landauScale j X) := by
  have h1 : (fun X : ℝ ↦ X / u) ~[atTop] (fun X : ℝ ↦ u⁻¹ * X) := by
    simp only [div_eq_inv_mul]; exact Asymptotics.IsEquivalent.refl
  have h2 := h1.div (log_div_isEquivalent_log hu)
  have h3 := (log_log_div_isEquivalent_log_log hu).pow (j - 1)
  have h4 := h2.mul h3
  refine (h4.congr_left (Eventually.of_forall fun X ↦ by
    simp [landauScale_def])).congr_right (Eventually.of_forall fun X ↦ by
    simp [landauScale_def]; ring)

/-- Landau's fixed-order asymptotic `\eqref{eq:landau}`: for every fixed `j ≥ 1`,
`piEq j X ~ landauScale j X / (j - 1)!` as `X → ∞`. -/
theorem piEq_isEquivalent_landau {j : ℕ} (hj : 1 ≤ j) :
    (fun X : ℝ ↦ (piEq j X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ landauScale j X / ((j - 1).factorial : ℝ)) := by
  let M : ℝ → ℝ := fun X ↦ landauScale j X / ((j - 1).factorial : ℝ)
  have hM_pos : ∀ᶠ X : ℝ in atTop, 0 < M X := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    exact div_pos (landauScale_pos j hX) (by exact_mod_cast Nat.factorial_pos (j - 1))
  have hM_ne : ∀ᶠ X : ℝ in atTop, M X ≠ 0 := hM_pos.mono fun _ h ↦ h.ne'
  have hM_atTop : Tendsto M atTop atTop :=
    (tendsto_landauScale_atTop j).atTop_div_const
      (by exact_mod_cast Nat.factorial_pos (j - 1))
  have hcdf : Tendsto (fun X : ℝ ↦
      (ArithmeticFunction.cardDistinctFactorsCount j X : ℝ) / M X) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hunif := ArithmeticFunction.uniform_satheSelberg_cardDistinctFactors
      (C := 1) zero_lt_one (ε / 2) (half_pos hε)
    have hev : ∀ᶠ y : ℝ in atTop,
        |(ArithmeticFunction.cardDistinctFactorsCount j y : ℝ) / M y - 1| ≤ ε / 2 := by
      filter_upwards [hunif, tendsto_log_log_log_atTop.eventually_ge_atTop (j : ℝ)]
        with y hy hjy
      have hres := hy j hj (by linarith)
      simpa [M, landauScale_def] using hres
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
    exact ⟨B, fun y hy ↦ by rw [Real.dist_eq]; exact (hB y hy).trans_lt (half_lt_self hε)⟩
  have hinv_zero : Tendsto (fun X : ℝ ↦ (M X)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hM_atTop
  have hlo : Tendsto (fun X : ℝ ↦
      ((ArithmeticFunction.cardDistinctFactorsCount j X : ℝ) - 1) / M X) atTop (nhds 1) := by
    have heq : (fun X : ℝ ↦
        ((ArithmeticFunction.cardDistinctFactorsCount j X : ℝ) - 1) / M X) =
        (fun X : ℝ ↦ (ArithmeticFunction.cardDistinctFactorsCount j X : ℝ) / M X - (M X)⁻¹) := by
      ext X; rw [sub_div, one_div]
    rw [heq]
    simpa using hcdf.sub hinv_zero
  have hpi_lim : Tendsto (fun X : ℝ ↦ (piEq j X : ℝ) / M X) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hcdf ?_ ?_
    · filter_upwards [hM_pos] with X hMX
      refine div_le_div_of_nonneg_right ?_ hMX.le
      have h := cardDistinctFactorsCount_le_piEq_add_one j X
      have h' : (ArithmeticFunction.cardDistinctFactorsCount j X : ℝ) ≤ (piEq j X : ℝ) + 1 := by
        exact_mod_cast h
      linarith
    · filter_upwards [hM_pos] with X hMX
      refine div_le_div_of_nonneg_right ?_ hMX.le
      exact_mod_cast piEq_le_cardDistinctFactorsCount j X
  exact (Asymptotics.isEquivalent_iff_tendsto_one hM_ne).mpr hpi_lim

/-- Cumulative Landau asymptotic: for every fixed `j ≥ 1`,
`piLe j X ~ landauScale j X / (j - 1)!` as `X → ∞`. -/
theorem piLe_isEquivalent_landau {j : ℕ} (hj : 1 ≤ j) :
    (fun X : ℝ ↦ (piLe j X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ landauScale j X / ((j - 1).factorial : ℝ)) := by
  let M : ℕ → ℝ → ℝ := fun k X ↦ landauScale k X / ((k - 1).factorial : ℝ)
  have hM_pos : ∀ k : ℕ, ∀ᶠ X : ℝ in atTop, 0 < M k X := fun k ↦ by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    exact div_pos (landauScale_pos k hX) (by exact_mod_cast Nat.factorial_pos (k - 1))
  have hM_ne : ∀ᶠ X : ℝ in atTop, M j X ≠ 0 := (hM_pos j).mono fun _ h ↦ h.ne'
  have hM_atTop : Tendsto (M j) atTop atTop :=
    (tendsto_landauScale_atTop j).atTop_div_const
      (by exact_mod_cast Nat.factorial_pos (j - 1))
  have hmain : Tendsto (fun X : ℝ ↦ (piEq j X : ℝ) / M j X) atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hM_ne).mp (piEq_isEquivalent_landau hj)
  have hinv_zero : Tendsto (fun X : ℝ ↦ (M j X)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hM_atTop
  have hlow_zero : ∀ k ∈ Finset.Icc 1 (j - 1),
      Tendsto (fun X : ℝ ↦ (piEq k X : ℝ) / M j X) atTop (nhds 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_eq : Tendsto (fun X : ℝ ↦ (piEq k X : ℝ) / M k X) atTop (nhds 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one ((hM_pos k).mono fun _ h ↦ h.ne')).mp
        (piEq_isEquivalent_landau hk.1)
    have hpow_zero :
        Tendsto (fun X : ℝ ↦
            (((j - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
              ((Real.log (Real.log X)) ^ (j - k))⁻¹)
          atTop (nhds 0) := by
      have hll_pow : Tendsto (fun X : ℝ ↦ (Real.log (Real.log X)) ^ (j - k)) atTop atTop :=
        (tendsto_pow_atTop (by omega : j - k ≠ 0)).comp tendsto_log_log_atTop
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hll_pow)
    have hprod := hk_eq.mul hpow_zero
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hX0 : 0 < X := (Real.exp_pos 1).trans hX
    have hlog_pos : 0 < Real.log X :=
      Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX)
    have hll_pos : 0 < Real.log (Real.log X) :=
      Real.log_pos ((Real.lt_log_iff_exp_lt hX0).mpr hX)
    have hfac_k : ((k - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - 1)).ne'
    have hfac_j : ((j - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (j - 1)).ne'
    have hpow_split :
        (Real.log (Real.log X)) ^ (j - 1) =
          (Real.log (Real.log X)) ^ (k - 1) * (Real.log (Real.log X)) ^ (j - k) := by
      rw [← pow_add, show k - 1 + (j - k) = j - 1 by omega]
    simp only [M, landauScale_def]
    rw [hpow_split]
    have hne_ll : (Real.log (Real.log X)) ^ (k - 1) ≠ 0 := (pow_pos hll_pos _).ne'
    have hne_jk : (Real.log (Real.log X)) ^ (j - k) ≠ 0 := (pow_pos hll_pos _).ne'
    have hne_X : X / Real.log X ≠ 0 := (div_pos hX0 hlog_pos).ne'
    field_simp
  have hsum_zero :
      Tendsto (fun X : ℝ ↦ ∑ k ∈ Finset.Icc 1 (j - 1), (piEq k X : ℝ) / M j X)
        atTop (nhds 0) :=
    tendsto_finset_sum_zero (Finset.Icc 1 (j - 1)) hlow_zero
  have hpiLe_lim : Tendsto (fun X : ℝ ↦ (piLe j X : ℝ) / M j X) atTop (nhds 1) := by
    have hcomb := hmain.add (hinv_zero.add hsum_zero)
    rw [add_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hj_not : j ∉ Finset.Icc 1 (j - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [piLe_eq_one_add_sum_piEq hX, hIcc, Finset.sum_insert hj_not]
    push_cast
    rw [add_div, add_div, one_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    ring
  exact (Asymptotics.isEquivalent_iff_tendsto_one hM_ne).mpr hpiLe_lim

/-- Cumulative Landau upper bound `\eqref{eq:landau-upper}`: for `j ≥ 1`, there exist `C > 0`
and `X₀ ≥ exp (exp 1)` such that `piLe j X ≤ C * landauScale j X` for all `X ≥ X₀`. -/
theorem exists_piLe_le_landauScale {j : ℕ} (hj : 1 ≤ j) :
    ∃ C > 0, ∃ X₀ ≥ Real.exp (Real.exp 1), ∀ X ≥ X₀,
      (piLe j X : ℝ) ≤ C * landauScale j X := by
  let M : ℝ → ℝ := fun X ↦ landauScale j X / ((j - 1).factorial : ℝ)
  have hM_ne : ∀ᶠ X : ℝ in atTop, M X ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    exact (div_pos (landauScale_pos j hX)
      (by exact_mod_cast Nat.factorial_pos (j - 1))).ne'
  have hlim : Tendsto (fun X : ℝ ↦ (piLe j X : ℝ) / M X) atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hM_ne).mp (piLe_isEquivalent_landau hj)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨2, by norm_num, max (Real.exp (Real.exp 1)) X₁, le_max_left _ _, fun X hX ↦ ?_⟩
  have hX_exp : Real.exp 1 < X := by
    have hlt : Real.exp 1 < Real.exp (Real.exp 1) :=
      Real.exp_lt_exp.mpr (by linarith [two_lt_exp_one])
    exact hlt.trans_le ((le_max_left _ _).trans hX)
  have hscale_pos : 0 < landauScale j X := landauScale_pos j hX_exp
  have hfac_ge1 : (1 : ℝ) ≤ ((j - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (j - 1)
  have hM_pos : 0 < M X := div_pos hscale_pos (by linarith)
  have hle2 := hX₁ X ((le_max_right _ _).trans hX)
  have hpi_le : (piLe j X : ℝ) ≤ 2 * M X := (div_le_iff₀ hM_pos).mp hle2
  have hM_le : M X ≤ landauScale j X := div_le_self hscale_pos.le hfac_ge1
  linarith

/-- Uniform window estimate `\eqref{eq:landau-window}`: for `j ≥ 1`, there exist `C > 0` and
`X₀ ≥ exp (exp 2)` such that for all `X ≥ X₀` and all `Y ∈ [√X, X]`,
`(piLe j Y : ℝ) / Y ≤ C * ((log (log X)) ^ (j - 1) / log X)`. -/
theorem exists_piLe_div_le_window {j : ℕ} (hj : 1 ≤ j) :
    ∃ C > 0, ∃ X₀ ≥ Real.exp (Real.exp 2), ∀ X ≥ X₀, ∀ Y : ℝ,
      Real.sqrt X ≤ Y → Y ≤ X →
        (piLe j Y : ℝ) / Y ≤ C * ((Real.log (Real.log X)) ^ (j - 1) / Real.log X) := by
  obtain ⟨C₁, hC₁_pos, X₁, hX₁, hbound⟩ := exists_piLe_le_landauScale hj
  refine ⟨2 * C₁, by positivity, max (Real.exp (Real.exp 2)) (X₁ ^ 2), le_max_left _ _,
    fun X hX Y hY_lo hY_hi ↦ ?_⟩
  have hX_exp2 : Real.exp (Real.exp 2) ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := (Real.exp_pos _).trans_le hX_exp2
  have hX_X1 : X₁ ≤ Real.sqrt X := by
    have hX1_nn : 0 ≤ X₁ := (Real.exp_pos _).le.trans hX₁
    calc X₁ = Real.sqrt (X₁ ^ 2) := (Real.sqrt_sq hX1_nn).symm
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt ((le_max_right _ _).trans hX)
  have hY_X1 : X₁ ≤ Y := hX_X1.trans hY_lo
  have hlogX_ge : Real.exp 2 ≤ Real.log X := (Real.le_log_iff_exp_le hX_pos).mpr hX_exp2
  have hlogX_pos : 0 < Real.log X := (Real.exp_pos 2).trans_le hlogX_ge
  have hsqrt_gt_exp1 : Real.exp 1 < Real.sqrt X := by
    have hlog_sqrt : 1 < Real.log (Real.sqrt X) := by
      rw [Real.log_sqrt hX_pos.le]
      linarith [four_lt_exp_two]
    exact (Real.lt_log_iff_exp_lt (Real.sqrt_pos.mpr hX_pos)).mp hlog_sqrt
  have hY_exp1 : Real.exp 1 < Y := hsqrt_gt_exp1.trans_le hY_lo
  have hY_pos : 0 < Y := (Real.exp_pos 1).trans hY_exp1
  have hlogY_lo : Real.log X / 2 ≤ Real.log Y := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hY_lo
    rwa [Real.log_sqrt hX_pos.le] at h1
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hlogY_hi : Real.log Y ≤ Real.log X := Real.log_le_log hY_pos hY_hi
  have hllY_pos : 0 < Real.log (Real.log Y) :=
    Real.log_pos ((Real.lt_log_iff_exp_lt hY_pos).mpr hY_exp1)
  have hll_le : Real.log (Real.log Y) ≤ Real.log (Real.log X) :=
    Real.log_le_log hlogY_pos hlogY_hi
  have hpow_le : (Real.log (Real.log Y)) ^ (j - 1) ≤ (Real.log (Real.log X)) ^ (j - 1) :=
    pow_le_pow_left₀ hllY_pos.le hll_le (j - 1)
  have hpi_Y := hbound Y hY_X1
  rw [landauScale_def] at hpi_Y
  have hdiv_Y : (piLe j Y : ℝ) / Y ≤ C₁ * ((Real.log (Real.log Y)) ^ (j - 1) / Real.log Y) := by
    rw [div_le_iff₀ hY_pos]
    calc (piLe j Y : ℝ) ≤ C₁ * (Y / Real.log Y * (Real.log (Real.log Y)) ^ (j - 1)) := hpi_Y
      _ = C₁ * ((Real.log (Real.log Y)) ^ (j - 1) / Real.log Y) * Y := by ring
  have hfrac_le :
      (Real.log (Real.log Y)) ^ (j - 1) / Real.log Y ≤
        2 * ((Real.log (Real.log X)) ^ (j - 1) / Real.log X) := by
    calc (Real.log (Real.log Y)) ^ (j - 1) / Real.log Y
        ≤ (Real.log (Real.log X)) ^ (j - 1) / (Real.log X / 2) :=
          div_le_div₀ (pow_nonneg (hllY_pos.le.trans hll_le) _) hpow_le (by linarith) hlogY_lo
      _ = 2 * ((Real.log (Real.log X)) ^ (j - 1) / Real.log X) := by ring
  calc (piLe j Y : ℝ) / Y
      ≤ C₁ * ((Real.log (Real.log Y)) ^ (j - 1) / Real.log Y) := hdiv_Y
    _ ≤ C₁ * (2 * ((Real.log (Real.log X)) ^ (j - 1) / Real.log X)) :=
        mul_le_mul_of_nonneg_left hfrac_le hC₁_pos.le
    _ = 2 * C₁ * ((Real.log (Real.log X)) ^ (j - 1) / Real.log X) := by ring

/-- Supremum form of the uniform window bound `\eqref{eq:landau-window}`. -/
theorem exists_sSup_piLe_div_le_window {j : ℕ} (hj : 1 ≤ j) :
    ∃ C > 0, ∃ X₀ ≥ Real.exp (Real.exp 2), ∀ X ≥ X₀,
      sSup ((fun Y ↦ (piLe j Y : ℝ) / Y) '' Set.Icc (Real.sqrt X) X) ≤
        C * ((Real.log (Real.log X)) ^ (j - 1) / Real.log X) := by
  obtain ⟨C, hC, X₀, hX₀, hwin⟩ := exists_piLe_div_le_window hj
  refine ⟨C, hC, X₀, hX₀, fun X hX ↦ ?_⟩
  have hX1 : 1 ≤ X := (Real.one_le_exp (Real.exp_pos 2).le).trans (hX₀.trans hX)
  have hne : ((fun Y ↦ (piLe j Y : ℝ) / Y) '' Set.Icc (Real.sqrt X) X).Nonempty :=
    ⟨(piLe j X : ℝ) / X, X, ⟨Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩, le_rfl⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨Y, ⟨hlo, hhi⟩, rfl⟩
  exact hwin X hX Y hlo hhi

/-! ### Anchor weight -/

/-- Anchor weight `\kappa(S) := \prod_{s \in S} (s - 1)^{-1}` (`\eqref{eq:anchor-weight}`). -/
noncomputable def anchorWeight (S : Finset ℕ) : ℝ :=
  ∏ s ∈ S, ((s : ℝ) - 1)⁻¹

/-- Definitional expansion of `anchorWeight`. -/
theorem anchorWeight_def (S : Finset ℕ) :
    anchorWeight S = ∏ s ∈ S, ((s : ℝ) - 1)⁻¹ :=
  rfl

/-- Anchor weight of the empty set is `1`. -/
@[simp, grind =]
theorem anchorWeight_empty : anchorWeight ∅ = 1 := by
  rw [anchorWeight_def, Finset.prod_empty]

/-- Insertion formula for `anchorWeight`. -/
@[simp, grind =]
theorem anchorWeight_insert {s : ℕ} {S : Finset ℕ} (hs : s ∉ S) :
    anchorWeight (insert s S) = ((s : ℝ) - 1)⁻¹ * anchorWeight S := by
  rw [anchorWeight_def, Finset.prod_insert hs, anchorWeight_def]

/-- Positivity of `anchorWeight S` whenever every element of `S` is prime. -/
theorem anchorWeight_pos {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) : 0 < anchorWeight S := by
  rw [anchorWeight_def]
  refine Finset.prod_pos fun s hs ↦ ?_
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (hS s hs).two_le
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  exact inv_pos.mpr hs1

/-! ### Removing finitely many primes -/

/-- Number of positive integers `n < X` with `ω(n) = j` and no prime factor in `Q`. -/
noncomputable def piEqAvoid (j : ℕ) (Q : Finset ℕ) (X : ℝ) : ℕ :=
  ((Finset.Ico 1 ⌈X⌉₊).filter
    (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ Disjoint n.primeFactors Q)).card

/-- Number of positive integers `n < X` with `ω(n) ≤ j` and no prime factor in `Q`. -/
noncomputable def piLeAvoid (j : ℕ) (Q : Finset ℕ) (X : ℝ) : ℕ :=
  ((Finset.Ico 1 ⌈X⌉₊).filter
    (fun n ↦ ArithmeticFunction.cardDistinctFactors n ≤ j ∧ Disjoint n.primeFactors Q)).card

/-- Definitional expansion of `piEqAvoid`. -/
theorem piEqAvoid_def (j : ℕ) (Q : Finset ℕ) (X : ℝ) :
    piEqAvoid j Q X =
      ((Finset.Ico 1 ⌈X⌉₊).filter
        (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ Disjoint n.primeFactors Q)).card :=
  rfl

/-- Definitional expansion of `piLeAvoid`. -/
theorem piLeAvoid_def (j : ℕ) (Q : Finset ℕ) (X : ℝ) :
    piLeAvoid j Q X =
      ((Finset.Ico 1 ⌈X⌉₊).filter
        (fun n ↦ ArithmeticFunction.cardDistinctFactors n ≤ j ∧ Disjoint n.primeFactors Q)).card :=
  rfl

/-- Avoiding the empty set of primes reduces `piEqAvoid` to `piEq`. -/
@[simp, grind =]
theorem piEqAvoid_empty (j : ℕ) (X : ℝ) : piEqAvoid j ∅ X = piEq j X := by
  simp [piEqAvoid_def, piEq_def]

/-- Avoiding the empty set of primes reduces `piLeAvoid` to `piLe`. -/
@[simp, grind =]
theorem piLeAvoid_empty (j : ℕ) (X : ℝ) : piLeAvoid j ∅ X = piLe j X := by
  simp [piLeAvoid_def, piLe_def]

/-- `piEqAvoid j Q X ≤ piEq j X`. -/
theorem piEqAvoid_le_piEq (j : ℕ) (Q : Finset ℕ) (X : ℝ) :
    piEqAvoid j Q X ≤ piEq j X :=
  Finset.card_le_card fun _ hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩

/-- `piLeAvoid j Q X ≤ piLe j X`. -/
theorem piLeAvoid_le_piLe (j : ℕ) (Q : Finset ℕ) (X : ℝ) :
    piLeAvoid j Q X ≤ piLe j X :=
  Finset.card_le_card fun _ hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩

/-- `piEqAvoid j Q X ≤ piLeAvoid j Q X`. -/
theorem piEqAvoid_le_piLeAvoid (j : ℕ) (Q : Finset ℕ) (X : ℝ) :
    piEqAvoid j Q X ≤ piLeAvoid j Q X :=
  Finset.card_le_card fun _ hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1.le, hn.2.2⟩

/-- `piEqAvoid j Q` is monotone in its real upper bound. -/
theorem piEqAvoid_mono (j : ℕ) (Q : Finset ℕ) : Monotone (piEqAvoid j Q) :=
  fun _ _ hxy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Ico_subset_Ico_right (Nat.ceil_mono hxy)

/-- `piLeAvoid j Q` is monotone in its real upper bound. -/
theorem piLeAvoid_mono (j : ℕ) (Q : Finset ℕ) : Monotone (piLeAvoid j Q) :=
  fun _ _ hxy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Ico_subset_Ico_right (Nat.ceil_mono hxy)

private lemma sum_Icc_inv_pow_le {q : ℝ} (hq : 1 < q) (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, (q ^ a)⁻¹ ≤ (q - 1)⁻¹ := by
  have himg : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hN⟩ ↦ ⟨a - 1, by omega, by omega⟩, by rintro ⟨b, hb, rfl⟩; omega⟩
  have hq0 : 0 < q := by linarith
  have hsum : ∑ a ∈ Finset.Icc 1 N, (q ^ a)⁻¹ =
      q⁻¹ * ((1 - (q⁻¹) ^ N) / (1 - q⁻¹)) := by
    rw [himg, Finset.sum_image fun _ _ _ _ h ↦ by omega]
    calc ∑ k ∈ Finset.range N, (q ^ (k + 1))⁻¹
        = ∑ k ∈ Finset.range N, q⁻¹ * (q⁻¹) ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ', mul_inv, inv_pow]
      _ = q⁻¹ * ∑ k ∈ Finset.range N, (q⁻¹) ^ k := (Finset.mul_sum _ _ _).symm
      _ = q⁻¹ * ((1 - (q⁻¹) ^ N) / (1 - q⁻¹)) := by
          rw [geom_sum_eq (inv_lt_one_of_one_lt₀ hq).ne]
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hsum]
  have h1_sub_le : 1 - (q⁻¹) ^ N ≤ 1 := by
    have : 0 ≤ (q⁻¹) ^ N := by positivity
    linarith
  have hden : 0 < 1 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    linarith
  have hinv_nn : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  calc q⁻¹ * ((1 - (q⁻¹) ^ N) / (1 - q⁻¹))
      ≤ q⁻¹ * (1 / (1 - q⁻¹)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1_sub_le hden.le) hinv_nn
    _ = (q - 1)⁻¹ := by
        have hq_ne : q ≠ 0 := hq0.ne'
        have hqm1 : q - 1 ≠ 0 := by linarith
        field_simp

private lemma card_Ico_one_ceil_sqrt_le (X : ℝ) :
    ((Finset.Ico 1 ⌈Real.sqrt X⌉₊).card : ℝ) ≤ Real.sqrt X := by
  rw [Nat.card_Ico]
  by_cases h0 : Real.sqrt X ≤ 0
  · have hc : ⌈Real.sqrt X⌉₊ = 0 := Nat.ceil_eq_zero.mpr h0
    rw [hc]
    simp [Real.sqrt_nonneg X]
  · push Not at h0
    have hlt : (⌈Real.sqrt X⌉₊ : ℝ) < Real.sqrt X + 1 := Nat.ceil_lt_add_one h0.le
    rcases le_or_gt 1 ⌈Real.sqrt X⌉₊ with h1 | h1
    · have hcast : ((⌈Real.sqrt X⌉₊ - 1 : ℕ) : ℝ) = (⌈Real.sqrt X⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
      linarith
    · have : ⌈Real.sqrt X⌉₊ - 1 = 0 := by omega
      rw [this, Nat.cast_zero]
      exact h0.le

private lemma exponent_le_floor_log_div_log_two {p a : ℕ} {X : ℝ} (hp : 2 ≤ p)
    (hpa : (p ^ a : ℝ) < X) :
    a ≤ ⌊Real.log X / Real.log 2⌋₊ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : (2 : ℝ) ^ a < X :=
    lt_of_le_of_lt (pow_le_pow_left₀ zero_le_two hp2 a) hpa
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_pow : Real.log ((2 : ℝ) ^ a) < Real.log X :=
    Real.log_lt_log (pow_pos zero_lt_two a) hpow
  rw [Real.log_pow] at hlog_pow
  exact Nat.le_floor ((le_div_iff₀ hlog2).mpr hlog_pow.le)

private lemma not_dvd_of_dvd_mul_pow_factorization {p k m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hdvd : p ^ m.factorization p * k ∣ m) :
    ¬ p ∣ m / (p ^ m.factorization p * k) := by
  intro ⟨w, hw⟩
  have hmul : p ^ m.factorization p * k * (m / (p ^ m.factorization p * k)) = m :=
    Nat.mul_div_cancel' hdvd
  have hpow : p ^ (m.factorization p + 1) ∣ m := ⟨k * w, by
    calc m = p ^ m.factorization p * k * (m / (p ^ m.factorization p * k)) := hmul.symm
      _ = p ^ m.factorization p * k * (p * w) := by rw [hw]
      _ = p ^ (m.factorization p + 1) * (k * w) := by rw [pow_succ]; ring⟩
  exact Nat.pow_succ_factorization_not_dvd hm hp hpow

private lemma sum_window_filter_card_le {ι : Type*} (Box : Finset ι) (u : ι → ℝ)
    (hu_ge1 : ∀ x ∈ Box, 1 ≤ u x) {j' : ℕ} {C X₀ X : ℝ} (hC_pos : 0 < C)
    (hX₀ : Real.exp (Real.exp 2) ≤ X₀) (hX : X₀ ≤ X)
    (hwin : ∀ X ≥ X₀, ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      (piLe j' Y : ℝ) / Y ≤ C * ((Real.log (Real.log X)) ^ (j' - 1) / Real.log X)) :
    (∑ x ∈ Box,
      ((if u x ≤ Real.sqrt X then
          (Finset.Ico 1 ⌈X / u x⌉₊).filter
            (fun v ↦ ArithmeticFunction.cardDistinctFactors v ≤ j')
        else Finset.Ico 1 ⌈Real.sqrt X⌉₊).card : ℝ)) ≤
      C * (X * (Real.log (Real.log X)) ^ (j' - 1) / Real.log X) * (∑ x ∈ Box, (u x)⁻¹) +
        (Box.card : ℝ) * Real.sqrt X := by
  have hX_exp2 : Real.exp (Real.exp 2) ≤ X := hX₀.trans hX
  have hX_pos : 0 < X := (Real.exp_pos _).trans_le hX_exp2
  have hlogX_pos : 0 < Real.log X := by
    have h2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    exact h2.trans_le ((Real.le_log_iff_exp_le hX_pos).mpr hX_exp2)
  have hllX_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    exact h1.trans ((Real.le_log_iff_exp_le hX_pos).mpr hX_exp2))
  let F : ι → Finset ℕ := fun x ↦
    if u x ≤ Real.sqrt X then
      (Finset.Ico 1 ⌈X / u x⌉₊).filter (fun v ↦ ArithmeticFunction.cardDistinctFactors v ≤ j')
    else Finset.Ico 1 ⌈Real.sqrt X⌉₊
  set P₁ := Box.filter (fun x ↦ u x ≤ Real.sqrt X)
  set P₂ := Box.filter (fun x ↦ ¬ u x ≤ Real.sqrt X)
  have hsplit :
      (∑ x ∈ Box, ((F x).card : ℝ)) =
        ∑ x ∈ P₁, (piLe j' (X / u x) : ℝ) +
        ∑ _x ∈ P₂, ((Finset.Ico 1 ⌈Real.sqrt X⌉₊).card : ℝ) := by
    have hnat : ∑ x ∈ Box, (F x).card =
        ∑ x ∈ P₁, piLe j' (X / u x) + ∑ _x ∈ P₂, (Finset.Ico 1 ⌈Real.sqrt X⌉₊).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Box (fun x ↦ u x ≤ Real.sqrt X)
        (fun x ↦ (F x).card)]
      congr 1
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [F, ite_eq_left (Finset.mem_filter.mp hx).2, piLe_def]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [F, ite_eq_right (Finset.mem_filter.mp hx).2]
    exact_mod_cast hnat
  have hP1_le :
      ∑ x ∈ P₁, (piLe j' (X / u x) : ℝ) ≤
        C * (X * (Real.log (Real.log X)) ^ (j' - 1) / Real.log X) * (∑ x ∈ Box, (u x)⁻¹) := by
    have hterm : ∀ x ∈ P₁,
        (piLe j' (X / u x) : ℝ) ≤
          C * (X * (Real.log (Real.log X)) ^ (j' - 1) / Real.log X) * (u x)⁻¹ := by
      intro x hx
      obtain ⟨hxB, hx_le⟩ := Finset.mem_filter.mp hx
      have hux1 : 1 ≤ u x := hu_ge1 x hxB
      have hux0 : 0 < u x := by linarith
      set Y := X / u x
      have hY_lo : Real.sqrt X ≤ Y := by
        rw [le_div_iff₀ hux0]
        calc Real.sqrt X * u x ≤ Real.sqrt X * Real.sqrt X :=
              mul_le_mul_of_nonneg_left hx_le (Real.sqrt_nonneg X)
          _ = X := Real.mul_self_sqrt hX_pos.le
      have hY_hi : Y ≤ X := div_le_self hX_pos.le hux1
      have hY_pos : 0 < Y := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hY_lo
      have h1 := hwin X hX Y hY_lo hY_hi
      rw [div_le_iff₀ hY_pos] at h1
      calc (piLe j' Y : ℝ) ≤ C * ((Real.log (Real.log X)) ^ (j' - 1) / Real.log X) * Y := h1
        _ = C * (X * (Real.log (Real.log X)) ^ (j' - 1) / Real.log X) * (u x)⁻¹ := by
            simp only [Y]; ring
    calc ∑ x ∈ P₁, (piLe j' (X / u x) : ℝ)
        ≤ ∑ x ∈ P₁, C * (X * (Real.log (Real.log X)) ^ (j' - 1) / Real.log X) * (u x)⁻¹ :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ x ∈ Box, C * (X * (Real.log (Real.log X)) ^ (j' - 1) / Real.log X) * (u x)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ ↦ by
            have : 0 ≤ u x := by linarith [hu_ge1 x hx]
            positivity
      _ = C * (X * (Real.log (Real.log X)) ^ (j' - 1) / Real.log X) * (∑ x ∈ Box, (u x)⁻¹) :=
          (Finset.mul_sum _ _ _).symm
  have hP2_le :
      ∑ _x ∈ P₂, ((Finset.Ico 1 ⌈Real.sqrt X⌉₊).card : ℝ) ≤ (Box.card : ℝ) * Real.sqrt X := by
    have hcard_P2 : (P₂.card : ℝ) ≤ (Box.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc ∑ _x ∈ P₂, ((Finset.Ico 1 ⌈Real.sqrt X⌉₊).card : ℝ)
        = (P₂.card : ℝ) * ((Finset.Ico 1 ⌈Real.sqrt X⌉₊).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Box.card : ℝ) * Real.sqrt X :=
          mul_le_mul hcard_P2 (card_Ico_one_ceil_sqrt_le X) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

private lemma prime_dvd_piEq_isLittleO_one {q : ℕ} (hq : q.Prime) :
    (fun X : ℝ ↦
        (((Finset.Ico 1 ⌈X⌉₊).filter
          (fun n ↦ ArithmeticFunction.cardDistinctFactors n = 1 ∧ q ∣ n)).card : ℝ)) =o[atTop]
      landauScale 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbound : ∀ X : ℝ, 2 ≤ X →
      (((Finset.Ico 1 ⌈X⌉₊).filter
        (fun n ↦ ArithmeticFunction.cardDistinctFactors n = 1 ∧ q ∣ n)).card : ℝ) ≤
        Real.log X / Real.log 2 := by
    intro X hX
    set S := (Finset.Ico 1 ⌈X⌉₊).filter
      (fun n ↦ ArithmeticFunction.cardDistinctFactors n = 1 ∧ q ∣ n)
    set N := ⌊Real.log X / Real.log 2⌋₊
    have hinj : Set.InjOn (fun n : ℕ ↦ n.factorization q) (S : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, mem_Ico_one_ceil_iff,
        ArithmeticFunction.cardDistinctFactors_eq_one_iff] at hn₁ hn₂
      obtain ⟨⟨_, _⟩, ⟨p₁, k₁, hp₁, hk₁, rfl⟩, hqn₁⟩ := hn₁
      obtain ⟨⟨_, _⟩, ⟨p₂, k₂, hp₂, hk₂, rfl⟩, hqn₂⟩ := hn₂
      rw [← Nat.prime_iff] at hp₁ hp₂
      have hp₁_eq : q = p₁ := (Nat.prime_dvd_prime_iff_eq hq hp₁).mp (hq.dvd_of_dvd_pow hqn₁)
      have hp₂_eq : q = p₂ := (Nat.prime_dvd_prime_iff_eq hq hp₂).mp (hq.dvd_of_dvd_pow hqn₂)
      subst hp₁_eq hp₂_eq
      dsimp only at heq
      rw [hq.factorization_pow, Finsupp.single_eq_same,
        hq.factorization_pow, Finsupp.single_eq_same] at heq
      rw [heq]
    have hmaps :
        Set.MapsTo (fun n : ℕ ↦ n.factorization q) (S : Set ℕ) (Finset.Icc 1 N : Set ℕ) := by
      intro n hn
      simp only [Finset.mem_coe, S, Finset.mem_filter, mem_Ico_one_ceil_iff,
        Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨hn1, hnX⟩, _, hqn⟩ := hn
      have ha1 : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd (by omega) hqn
      have hqa_le : q ^ n.factorization q ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n q)
      have hqa_lt : ((q ^ n.factorization q : ℕ) : ℝ) < X :=
        (Nat.cast_le.mpr hqa_le).trans_lt hnX
      rw [Nat.cast_pow] at hqa_lt
      exact ⟨ha1, exponent_le_floor_log_div_log_two hq.two_le hqa_lt⟩
    have hcard : S.card ≤ N := by
      have h1 := Finset.card_le_card_of_injOn (fun n : ℕ ↦ n.factorization q) hmaps hinj
      simpa using h1
    have hlog_nn : 0 ≤ Real.log X / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ N).trans (Nat.floor_le hlog_nn)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun X : ℝ ↦ (Real.log X / Real.log 2) / landauScale 1 X)
        atTop (nhds 0) := by
      have h2 := (tendsto_pow_log_div_sqrt_atTop 1).pow 2
      have h3 := h2.const_mul (Real.log 2)⁻¹
      rw [zero_pow two_ne_zero, mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
      have hX0 : 0 < X := (Real.exp_pos 1).trans hX
      have hlog_ne : Real.log X ≠ 0 :=
        (Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX)).ne'
      simp only [landauScale_def, Nat.sub_self, pow_zero, mul_one, pow_one]
      calc (Real.log 2)⁻¹ * (Real.log X / Real.sqrt X) ^ 2
          = (Real.log 2)⁻¹ * ((Real.log X) ^ 2 / (Real.sqrt X * Real.sqrt X)) := by
            rw [div_pow, sq (Real.sqrt X)]
        _ = (Real.log 2)⁻¹ * ((Real.log X) ^ 2 / X) := by rw [Real.mul_self_sqrt hX0.le]
        _ = (Real.log X / Real.log 2) / (X / Real.log X) := by field_simp
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
      exact div_nonneg (Nat.cast_nonneg _) (landauScale_pos 1 hX).le
    · filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1)),
        eventually_gt_atTop (Real.exp 1)] with X hX hX1
      exact div_le_div_of_nonneg_right (hbound X ((le_max_left _ _).trans hX))
        (landauScale_pos 1 hX1).le
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX h0
    exact absurd h0 (landauScale_pos 1 hX).ne'

private lemma lt_sqrt_of_lt_div {X u v : ℝ} (hX_pos : 0 < X) (hu : Real.sqrt X < u)
    (hv : v < X / u) : v < Real.sqrt X := by
  have hdiv_lt : X / u < X / Real.sqrt X :=
    div_lt_div_of_pos_left hX_pos (Real.sqrt_pos.mpr hX_pos) hu
  have hsq : X / Real.sqrt X = Real.sqrt X := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hX_pos).ne', Real.mul_self_sqrt hX_pos.le]
  linarith

private lemma prime_dvd_piEq_bound_ge_two {j : ℕ} (hj : 2 ≤ j) {q : ℕ} (hq : q.Prime)
    {C X₀ X : ℝ} (hC_pos : 0 < C) (hX₀ : Real.exp (Real.exp 2) ≤ X₀) (hX : X₀ ≤ X)
    (hwin : ∀ X ≥ X₀, ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      (piLe (j - 1) Y : ℝ) / Y ≤ C * ((Real.log (Real.log X)) ^ (j - 2) / Real.log X)) :
    (((Finset.Ico 1 ⌈X⌉₊).filter
      (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ) ≤
      C * ((q : ℝ) - 1)⁻¹ * (X * (Real.log (Real.log X)) ^ (j - 2) / Real.log X) +
        (Real.log 2)⁻¹ * (Real.sqrt X * Real.log X) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq_real : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hX_exp2 : Real.exp (Real.exp 2) ≤ X := hX₀.trans hX
  have hX_pos : 0 < X := (Real.exp_pos _).trans_le hX_exp2
  have hlogX_pos : 0 < Real.log X :=
    (Real.exp_pos 2).trans_le ((Real.le_log_iff_exp_le hX_pos).mpr hX_exp2)
  set S := (Finset.Ico 1 ⌈X⌉₊).filter
    (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)
  set N := ⌊Real.log X / Real.log 2⌋₊
  let u : ℕ → ℝ := fun a ↦ (q : ℝ) ^ a
  let F : ℕ → Finset ℕ := fun a ↦
    if u a ≤ Real.sqrt X then
      (Finset.Ico 1 ⌈X / u a⌉₊).filter
        (fun v ↦ ArithmeticFunction.cardDistinctFactors v ≤ j - 1)
    else Finset.Ico 1 ⌈Real.sqrt X⌉₊
  let φ : ℕ → (a : ℕ) × (fun _ ↦ ℕ) a := fun n ↦
    ⟨n.factorization q, n / q ^ n.factorization q⟩
  have hmaps : Set.MapsTo φ (S : Set ℕ) ((Finset.Icc 1 N).sigma F : Set _) := by
    intro n hn
    simp only [Finset.mem_coe, S, Finset.mem_filter, mem_Ico_one_ceil_iff,
      Finset.mem_sigma] at hn ⊢
    obtain ⟨⟨hn1, hnX⟩, hnj, hqn⟩ := hn
    have hn_ne : n ≠ 0 := by omega
    set a := n.factorization q
    set v := n / q ^ a
    have ha1 : 1 ≤ a := hq.factorization_pos_of_dvd hn_ne hqn
    have hqa_dvd : q ^ a ∣ n := Nat.ordProj_dvd n q
    have hmul : q ^ a * v = n := Nat.mul_div_cancel' hqa_dvd
    have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr fun hv0 ↦ by
      rw [hv0, mul_zero] at hmul; omega
    have hnqv : ¬ q ∣ v := by
      have h := not_dvd_of_dvd_mul_pow_factorization (k := 1) hq hn_ne
        (by simpa only [mul_one] using hqa_dvd)
      simpa only [v, a, mul_one] using h
    have hcop : Nat.Coprime (q ^ a) v := (hq.coprime_iff_not_dvd.mpr hnqv).pow_left a
    have hv_om : ArithmeticFunction.cardDistinctFactors v ≤ j - 1 := by
      have h1 := ArithmeticFunction.cardDistinctFactors_mul hcop
      rw [hmul, hnj, ArithmeticFunction.cardDistinctFactors_apply_prime_pow hq (by omega)] at h1
      omega
    have hqa_lt : ((q ^ a : ℕ) : ℝ) < X :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hqa_dvd)).trans_lt hnX
    rw [Nat.cast_pow] at hqa_lt
    have haN : a ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨ha1, exponent_le_floor_log_div_log_two hq.two_le hqa_lt⟩
    have hmul_real : (q : ℝ) ^ a * (v : ℝ) = (n : ℝ) := by exact_mod_cast hmul
    have hqa_pos : (0 : ℝ) < u a := pow_pos (by exact_mod_cast hq.pos) a
    have hv_lt : (v : ℝ) < X / u a := by rw [lt_div_iff₀ hqa_pos, mul_comm]; linarith
    refine ⟨haN, ?_⟩
    dsimp only [φ, F]
    split_ifs with hle
    · exact Finset.mem_filter.mpr ⟨mem_Ico_one_ceil_iff.mpr ⟨hv1, hv_lt⟩, hv_om⟩
    · push Not at hle
      exact mem_Ico_one_ceil_iff.mpr ⟨hv1, lt_sqrt_of_lt_div hX_pos hle hv_lt⟩
  have hinj : Set.InjOn φ (S : Set ℕ) := by
    intro n₁ _ n₂ _ heq
    simp only [φ, Sigma.mk.inj_iff] at heq
    obtain ⟨ha_eq, hv_eq⟩ := heq
    have hv_eq' : n₁ / q ^ n₁.factorization q = n₂ / q ^ n₂.factorization q := eq_of_heq hv_eq
    calc n₁ = q ^ n₁.factorization q * (n₁ / q ^ n₁.factorization q) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ q)).symm
      _ = q ^ n₁.factorization q * (n₂ / q ^ n₂.factorization q) := by rw [hv_eq']
      _ = q ^ n₂.factorization q * (n₂ / q ^ n₂.factorization q) := by rw [ha_eq]
      _ = n₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ q)
  have hcard_real : (S.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 N, ((F a).card : ℝ) := by
    have h1 := Finset.card_le_card_of_injOn φ hmaps hinj
    rw [Finset.card_sigma] at h1
    exact_mod_cast h1
  have hwin' : ∀ X ≥ X₀, ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      (piLe (j - 1) Y : ℝ) / Y ≤ C * ((Real.log (Real.log X)) ^ (j - 1 - 1) / Real.log X) := by
    intro X' hX' Y hlo hhi
    rw [show j - 1 - 1 = j - 2 by omega]
    exact hwin X' hX' Y hlo hhi
  have hwin_sum := sum_window_filter_card_le (Finset.Icc 1 N) u
    (fun a _ ↦ one_le_pow₀ hq_real.le) hC_pos hX₀ hX hwin'
  rw [show j - 1 - 1 = j - 2 by omega] at hwin_sum
  have hsum_inv : ∑ a ∈ Finset.Icc 1 N, (u a)⁻¹ ≤ ((q : ℝ) - 1)⁻¹ :=
    sum_Icc_inv_pow_le hq_real N
  have hll_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    exact h1.trans ((Real.le_log_iff_exp_le hX_pos).mpr hX_exp2))
  have hterm1 :
      C * (X * (Real.log (Real.log X)) ^ (j - 2) / Real.log X) * (∑ a ∈ Finset.Icc 1 N, (u a)⁻¹) ≤
        C * ((q : ℝ) - 1)⁻¹ * (X * (Real.log (Real.log X)) ^ (j - 2) / Real.log X) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_inv (by positivity :
      0 ≤ C * (X * (Real.log (Real.log X)) ^ (j - 2) / Real.log X))
    linarith
  have hterm2 :
      (((Finset.Icc 1 N).card : ℕ) : ℝ) * Real.sqrt X ≤
        (Real.log 2)⁻¹ * (Real.sqrt X * Real.log X) := by
    have hN : ((Finset.Icc 1 N).card : ℝ) ≤ Real.log X / Real.log 2 := by
      simpa using Nat.floor_le (div_nonneg hlogX_pos.le hlog2.le)
    calc (((Finset.Icc 1 N).card : ℕ) : ℝ) * Real.sqrt X
        ≤ (Real.log X / Real.log 2) * Real.sqrt X :=
          mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg X)
      _ = (Real.log 2)⁻¹ * (Real.sqrt X * Real.log X) := by ring
  linarith

private lemma prime_dvd_piEq_isLittleO_ge_two {j : ℕ} (hj : 2 ≤ j) {q : ℕ} (hq : q.Prime) :
    (fun X : ℝ ↦
        (((Finset.Ico 1 ⌈X⌉₊).filter
          (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ)) =o[atTop]
      landauScale j := by
  obtain ⟨C, hC_pos, X₀, hX₀, hwin⟩ := exists_piLe_div_le_window (j := j - 1) (by omega)
  have hwin' : ∀ X ≥ X₀, ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      (piLe (j - 1) Y : ℝ) / Y ≤ C * ((Real.log (Real.log X)) ^ (j - 2) / Real.log X) := by
    intro X hX Y hlo hhi
    simpa [show j - 1 - 1 = j - 2 by omega] using hwin X hX Y hlo hhi
  have hbound : ∀ X : ℝ, X₀ ≤ X →
      (((Finset.Ico 1 ⌈X⌉₊).filter
        (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ) ≤
        C * ((q : ℝ) - 1)⁻¹ * (X * (Real.log (Real.log X)) ^ (j - 2) / Real.log X) +
          (Real.log 2)⁻¹ * (Real.sqrt X * Real.log X) :=
    fun X hX ↦ prime_dvd_piEq_bound_ge_two hj hq hC_pos hX₀ hX hwin'
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim1 : Tendsto (fun X : ℝ ↦
        (C * ((q : ℝ) - 1)⁻¹ * (X * (Real.log (Real.log X)) ^ (j - 2) / Real.log X)) /
          landauScale j X) atTop (nhds 0) := by
      have hinv : Tendsto (fun X : ℝ ↦ (C * ((q : ℝ) - 1)⁻¹) * (Real.log (Real.log X))⁻¹)
          atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_log_log_atTop)
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
      have hX0 : 0 < X := (Real.exp_pos 1).trans hX
      have hlog_ne : Real.log X ≠ 0 :=
        (Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX)).ne'
      have hll_ne : Real.log (Real.log X) ≠ 0 :=
        (Real.log_pos ((Real.lt_log_iff_exp_lt hX0).mpr hX)).ne'
      have hexp : (Real.log (Real.log X)) ^ (j - 1) =
          (Real.log (Real.log X)) ^ (j - 2) * Real.log (Real.log X) := by
        rw [← pow_succ, show j - 2 + 1 = j - 1 by omega]
      rw [landauScale_def, hexp]
      have hpow_ne : (Real.log (Real.log X)) ^ (j - 2) ≠ 0 := pow_ne_zero _ hll_ne
      have hX_ne : X ≠ 0 := hX0.ne'
      field_simp
    have hlim2 : Tendsto (fun X : ℝ ↦
        ((Real.log 2)⁻¹ * (Real.sqrt X * Real.log X)) / landauScale j X) atTop (nhds 0) := by
      have h2 := (tendsto_pow_log_div_sqrt_atTop 2).const_mul (Real.log 2)⁻¹
      rw [mul_zero] at h2
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
        have hX0 : 0 < X := (Real.exp_pos 1).trans hX
        have hlog_pos : 0 < Real.log X :=
          Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX)
        have hscale_pos := landauScale_pos j hX
        positivity
      · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with X hX
        have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
        have hX_exp1 : Real.exp 1 < X :=
          (Real.exp_lt_exp.mpr (by linarith [two_lt_exp_one])).trans_le hX
        have hll_ge1 : 1 ≤ Real.log (Real.log X) := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) ((Real.le_log_iff_exp_le hX0).mpr hX)
        have hpow_ge1 : 1 ≤ (Real.log (Real.log X)) ^ (j - 1) := one_le_pow₀ hll_ge1
        have hlog_pos : 0 < Real.log X :=
          Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hX_exp1)
        have hscale_ge : X / Real.log X ≤ landauScale j X :=
          le_mul_of_one_le_right (div_nonneg hX0.le hlog_pos.le) hpow_ge1
        calc ((Real.log 2)⁻¹ * (Real.sqrt X * Real.log X)) / landauScale j X
            ≤ ((Real.log 2)⁻¹ * (Real.sqrt X * Real.log X)) / (X / Real.log X) := by
              refine div_le_div_of_nonneg_left ?_ (div_pos hX0 hlog_pos) hscale_ge
              positivity
          _ = (Real.log 2)⁻¹ * ((Real.log X) ^ 2 / Real.sqrt X) := by
              have hs_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX0).ne'
              have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
              field_simp
              nlinarith [hsq]
    have hlim_sum := hlim1.add hlim2
    rw [add_zero] at hlim_sum
    refine squeeze_zero' ?_ ?_ hlim_sum
    · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
      exact div_nonneg (Nat.cast_nonneg _) (landauScale_pos j hX).le
    · filter_upwards [eventually_ge_atTop (max X₀ (Real.exp (Real.exp 1)))] with X hX
      have hX_exp1 : Real.exp 1 < X :=
        (Real.exp_lt_exp.mpr (by linarith [two_lt_exp_one])).trans_le ((le_max_right _ _).trans hX)
      have hscale_pos := landauScale_pos j hX_exp1
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hbound X ((le_max_left _ _).trans hX)) hscale_pos.le
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX h0
    exact absurd h0 (landauScale_pos j hX).ne'

private lemma prime_dvd_piEq_isLittleO {j : ℕ} (hj : 1 ≤ j) {q : ℕ} (hq : q.Prime) :
    (fun X : ℝ ↦
        (((Finset.Ico 1 ⌈X⌉₊).filter
          (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ)) =o[atTop]
      (fun X : ℝ ↦ (piEq j X : ℝ)) := by
  let f : ℝ → ℝ := fun X ↦
    (((Finset.Ico 1 ⌈X⌉₊).filter
      (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ)
  have ho_scale : f =o[atTop] landauScale j := by
    rcases eq_or_lt_of_le hj with rfl | hj2
    · exact prime_dvd_piEq_isLittleO_one hq
    · exact prime_dvd_piEq_isLittleO_ge_two hj2 hq
  have hM_ne : ∀ᶠ X : ℝ in atTop, landauScale j X / ((j - 1).factorial : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    exact (div_pos (landauScale_pos j hX) (by exact_mod_cast Nat.factorial_pos (j - 1))).ne'
  have hpi_M : Tendsto (fun X : ℝ ↦ (piEq j X : ℝ) / (landauScale j X / ((j - 1).factorial : ℝ)))
      atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hM_ne).mp (piEq_isEquivalent_landau hj)
  have hpi_pos : ∀ᶠ X : ℝ in atTop, 0 < (piEq j X : ℝ) := by
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      hpi_M.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with X hX hrat
    have hM_pos : 0 < landauScale j X / ((j - 1).factorial : ℝ) :=
      div_pos (landauScale_pos j hX) (by exact_mod_cast Nat.factorial_pos (j - 1))
    have hmul : 0 < ((piEq j X : ℝ) / (landauScale j X / ((j - 1).factorial : ℝ))) *
        (landauScale j X / ((j - 1).factorial : ℝ)) := mul_pos hrat hM_pos
    rwa [div_mul_cancel₀ _ hM_pos.ne'] at hmul
  have ho_lim : Tendsto (fun X : ℝ ↦ f X / landauScale j X) atTop (nhds 0) :=
    (Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX h0
      exact absurd h0 (landauScale_pos j hX).ne')).mp ho_scale
  have hM_div_pi :
      Tendsto (fun X : ℝ ↦ landauScale j X / (piEq j X : ℝ)) atTop
        (nhds (((j - 1).factorial : ℝ))) := by
    have h1 := (tendsto_const_nhds (x := ((j - 1).factorial : ℝ))).mul (hpi_M.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1), hpi_pos] with X hX hpi
    have hfac : ((j - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (j - 1)).ne'
    field_simp
  have hf_pi : Tendsto (fun X : ℝ ↦ f X / (piEq j X : ℝ)) atTop (nhds 0) := by
    have h1 := ho_lim.mul hM_div_pi
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hne : landauScale j X ≠ 0 := (landauScale_pos j hX).ne'
    field_simp
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact hf_pi
  · filter_upwards [hpi_pos] with X hX h0
    exact absurd h0 hX.ne'

/-- Removing finitely many primes does not change the leading asymptotic of `piEq j X`. -/
theorem piEqAvoid_isEquivalent_piEq {j : ℕ} (hj : 1 ≤ j) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) :
    (fun X : ℝ ↦ (piEqAvoid j Q X : ℝ)) ~[atTop] (fun X : ℝ ↦ (piEq j X : ℝ)) := by
  have hdiff_le : ∀ X : ℝ,
      (piEq j X : ℝ) - (piEqAvoid j Q X : ℝ) ≤
        ∑ q ∈ Q,
          (((Finset.Ico 1 ⌈X⌉₊).filter
            (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ) := by
    intro X
    set A := (Finset.Ico 1 ⌈X⌉₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j)
    set B := (Finset.Ico 1 ⌈X⌉₊).filter
      (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ Disjoint n.primeFactors Q)
    have hBA : B ⊆ A := fun n hn ↦ by
      rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    have hsub : A \ B ⊆ Q.biUnion (fun q ↦
        (Finset.Ico 1 ⌈X⌉₊).filter
          (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)) := by
      intro n hn
      simp only [Finset.mem_sdiff, Finset.mem_filter, A, B, Finset.mem_biUnion] at hn ⊢
      obtain ⟨⟨hnIco, hnj⟩, hnotB⟩ := hn
      have hnotDisj : ¬ Disjoint n.primeFactors Q := fun hd ↦ hnotB ⟨hnIco, hnj, hd⟩
      rw [Finset.not_disjoint_iff] at hnotDisj
      obtain ⟨q, hqn, hqQ⟩ := hnotDisj
      exact ⟨q, hqQ, hnIco, hnj, Nat.dvd_of_mem_primeFactors hqn⟩
    have hnat : piEq j X - piEqAvoid j Q X ≤
        ∑ q ∈ Q, ((Finset.Ico 1 ⌈X⌉₊).filter
          (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card := by
      rw [piEq_def, piEqAvoid_def, ← Finset.card_sdiff_of_subset hBA]
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcast_le : piEqAvoid j Q X ≤ piEq j X := piEqAvoid_le_piEq j Q X
    have hsub_cast : (piEq j X : ℝ) - (piEqAvoid j Q X : ℝ) =
        ((piEq j X - piEqAvoid j Q X : ℕ) : ℝ) := (Nat.cast_sub hcast_le).symm
    rw [hsub_cast]
    exact_mod_cast hnat
  have hsum_o :
      (fun X : ℝ ↦ ∑ q ∈ Q,
        (((Finset.Ico 1 ⌈X⌉₊).filter
          (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ)) =o[atTop]
        (fun X : ℝ ↦ (piEq j X : ℝ)) :=
    (Asymptotics.IsLittleO.sum fun q hq ↦ prime_dvd_piEq_isLittleO hj (hQ q hq)).congr_left
      fun X ↦ Finset.sum_apply X Q _
  have hdiff_O :
      (fun X : ℝ ↦ (piEqAvoid j Q X : ℝ) - (piEq j X : ℝ)) =O[atTop]
        (fun X : ℝ ↦ ∑ q ∈ Q,
          (((Finset.Ico 1 ⌈X⌉₊).filter
            (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun X ↦ ?_)
    have h1 : (piEqAvoid j Q X : ℝ) ≤ (piEq j X : ℝ) := by
      exact_mod_cast piEqAvoid_le_piEq j Q X
    have h2 : 0 ≤ ∑ q ∈ Q,
        (((Finset.Ico 1 ⌈X⌉₊).filter
          (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j ∧ q ∣ n)).card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [one_mul, Real.norm_of_nonpos (by linarith), Real.norm_of_nonneg h2, neg_sub]
    exact hdiff_le X
  exact (hdiff_O.trans_isLittleO hsum_o).isEquivalent

/-- Removing finitely many primes does not change the leading asymptotic of `piLe j X`. -/
theorem piLeAvoid_isEquivalent_piEq {j : ℕ} (hj : 1 ≤ j) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) :
    (fun X : ℝ ↦ (piLeAvoid j Q X : ℝ)) ~[atTop] (fun X : ℝ ↦ (piEq j X : ℝ)) := by
  have hpi_eq_M := piEq_isEquivalent_landau hj
  have hpi_le_M := piLe_isEquivalent_landau hj
  have hle_eq_pi : (fun X : ℝ ↦ (piLe j X : ℝ)) ~[atTop] (fun X : ℝ ↦ (piEq j X : ℝ)) :=
    hpi_le_M.trans hpi_eq_M.symm
  have hpi_pos : ∀ᶠ X : ℝ in atTop, 0 < (piEq j X : ℝ) := by
    have hM_pos : ∀ᶠ X : ℝ in atTop, 0 < landauScale j X / ((j - 1).factorial : ℝ) := by
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
      exact div_pos (landauScale_pos j hX) (by exact_mod_cast Nat.factorial_pos (j - 1))
    have hM_ne : ∀ᶠ X : ℝ in atTop, landauScale j X / ((j - 1).factorial : ℝ) ≠ 0 :=
      hM_pos.mono fun _ h ↦ h.ne'
    have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hM_ne).mp hpi_eq_M
    filter_upwards [hM_pos, hlim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with X hMX hrat
    have : 0 < ((piEq j X : ℝ) / (landauScale j X / ((j - 1).factorial : ℝ))) *
        (landauScale j X / ((j - 1).factorial : ℝ)) := mul_pos hrat hMX
    rwa [div_mul_cancel₀ _ hMX.ne'] at this
  have hpi_ne : ∀ᶠ X : ℝ in atTop, (piEq j X : ℝ) ≠ 0 := hpi_pos.mono fun _ h ↦ h.ne'
  have hlo : Tendsto (fun X : ℝ ↦ (piEqAvoid j Q X : ℝ) / (piEq j X : ℝ)) atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hpi_ne).mp (piEqAvoid_isEquivalent_piEq hj hQ)
  have hhi : Tendsto (fun X : ℝ ↦ (piLe j X : ℝ) / (piEq j X : ℝ)) atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hpi_ne).mp hle_eq_pi
  have hlim : Tendsto (fun X : ℝ ↦ (piLeAvoid j Q X : ℝ) / (piEq j X : ℝ)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hpi_pos] with X hX
      exact div_le_div_of_nonneg_right (by exact_mod_cast piEqAvoid_le_piLeAvoid j Q X) hX.le
    · filter_upwards [hpi_pos] with X hX
      exact div_le_div_of_nonneg_right (by exact_mod_cast piLeAvoid_le_piLe j Q X) hX.le
  exact (Asymptotics.isEquivalent_iff_tendsto_one hpi_ne).mpr hlim

/-! ### Uniform cost of one moving forbidden prime -/

/-- Number of positive integers `m < X` divisible by primes `t` and `r` with `ω(m) ≤ K`. -/
noncomputable def pairMaskCount (K t r : ℕ) (X : ℝ) : ℕ :=
  ((Finset.Ico 1 ⌈X⌉₊).filter
    (fun m ↦ t ∣ m ∧ r ∣ m ∧ ArithmeticFunction.cardDistinctFactors m ≤ K)).card

/-- Definitional expansion of `pairMaskCount`. -/
theorem pairMaskCount_def (K t r : ℕ) (X : ℝ) :
    pairMaskCount K t r X =
      ((Finset.Ico 1 ⌈X⌉₊).filter
        (fun m ↦ t ∣ m ∧ r ∣ m ∧ ArithmeticFunction.cardDistinctFactors m ≤ K)).card :=
  rfl

private lemma pairMaskCount_le_sum_box {K t r : ℕ} (hK : 3 ≤ K) (ht : t.Prime) (hr : r.Prime)
    (hrt : r ≠ t) {X : ℝ} (hX : Real.exp (Real.exp 2) ≤ X) :
    let N := ⌊Real.log X / Real.log 2⌋₊
    let Box := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
    let u : ℕ × ℕ → ℝ := fun ab ↦ (t : ℝ) ^ ab.1 * (r : ℝ) ^ ab.2
    (pairMaskCount K t r X : ℝ) ≤ ∑ ab ∈ Box,
      ((if u ab ≤ Real.sqrt X then
          (Finset.Ico 1 ⌈X / u ab⌉₊).filter
            (fun v ↦ ArithmeticFunction.cardDistinctFactors v ≤ K - 2)
        else Finset.Ico 1 ⌈Real.sqrt X⌉₊).card : ℝ) := by
  intro N Box u
  have hX_pos : 0 < X := (Real.exp_pos _).trans_le hX
  set S := (Finset.Ico 1 ⌈X⌉₊).filter
    (fun m ↦ t ∣ m ∧ r ∣ m ∧ ArithmeticFunction.cardDistinctFactors m ≤ K)
  let G : ℕ × ℕ → Finset ℕ := fun ab ↦
    if u ab ≤ Real.sqrt X then
      (Finset.Ico 1 ⌈X / u ab⌉₊).filter
        (fun v ↦ ArithmeticFunction.cardDistinctFactors v ≤ K - 2)
    else Finset.Ico 1 ⌈Real.sqrt X⌉₊
  let ψ : ℕ → (ab : ℕ × ℕ) × (fun _ ↦ ℕ) ab := fun m ↦
    ⟨(m.factorization t, m.factorization r),
      m / (t ^ m.factorization t * r ^ m.factorization r)⟩
  have hcop_tr : Nat.Coprime t r := (Nat.coprime_primes ht hr).mpr hrt.symm
  have hmaps : Set.MapsTo ψ (S : Set ℕ) (Box.sigma G : Set _) := by
    intro m hm
    simp only [Finset.mem_coe, S, Finset.mem_filter, mem_Ico_one_ceil_iff,
      Finset.mem_sigma] at hm ⊢
    obtain ⟨⟨hm1, hmX⟩, htm, hrm, hmK⟩ := hm
    have hm_ne : m ≠ 0 := by omega
    set a := m.factorization t
    set b := m.factorization r
    have hcop_ab : Nat.Coprime (t ^ a) (r ^ b) := hcop_tr.pow a b
    have hdvd_a : t ^ a ∣ m := Nat.ordProj_dvd m t
    have hdvd_b : r ^ b ∣ m := Nat.ordProj_dvd m r
    have hdvd_ab : t ^ a * r ^ b ∣ m := hcop_ab.mul_dvd_of_dvd_of_dvd hdvd_a hdvd_b
    set v := m / (t ^ a * r ^ b)
    have hmul : t ^ a * r ^ b * v = m := Nat.mul_div_cancel' hdvd_ab
    have ha1 : 1 ≤ a := ht.factorization_pos_of_dvd hm_ne htm
    have hb1 : 1 ≤ b := hr.factorization_pos_of_dvd hm_ne hrm
    have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr fun hv0 ↦ by
      rw [hv0, mul_zero] at hmul; omega
    have hntv : ¬ t ∣ v := not_dvd_of_dvd_mul_pow_factorization ht hm_ne hdvd_ab
    have hnrv : ¬ r ∣ v := by
      have hdvd_ba : r ^ b * t ^ a ∣ m := by rwa [mul_comm]
      have h := not_dvd_of_dvd_mul_pow_factorization hr hm_ne hdvd_ba
      rwa [mul_comm] at h
    have hcop_v : Nat.Coprime (t ^ a * r ^ b) v :=
      ((ht.coprime_iff_not_dvd.mpr hntv).pow_left a).mul_left
        ((hr.coprime_iff_not_dvd.mpr hnrv).pow_left b)
    have hv_om : ArithmeticFunction.cardDistinctFactors v ≤ K - 2 := by
      have h1 := ArithmeticFunction.cardDistinctFactors_mul hcop_v
      have h2 := ArithmeticFunction.cardDistinctFactors_mul hcop_ab
      rw [hmul, h2, ArithmeticFunction.cardDistinctFactors_apply_prime_pow ht (by omega),
        ArithmeticFunction.cardDistinctFactors_apply_prime_pow hr (by omega)] at h1
      omega
    have hta_lt : ((t ^ a : ℕ) : ℝ) < X :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hdvd_a)).trans_lt hmX
    have hrb_lt : ((r ^ b : ℕ) : ℝ) < X :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hdvd_b)).trans_lt hmX
    rw [Nat.cast_pow] at hta_lt hrb_lt
    have hab_box : (a, b) ∈ Box :=
      Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, exponent_le_floor_log_div_log_two ht.two_le hta_lt⟩,
         Finset.mem_Icc.mpr ⟨hb1, exponent_le_floor_log_div_log_two hr.two_le hrb_lt⟩⟩
    have hmul_real : u (a, b) * (v : ℝ) = (m : ℝ) := by
      simp only [u]; exact_mod_cast hmul
    have htr_pos : 0 < u (a, b) :=
      mul_pos (pow_pos (by exact_mod_cast ht.pos) a) (pow_pos (by exact_mod_cast hr.pos) b)
    have hv_lt : (v : ℝ) < X / u (a, b) := by rw [lt_div_iff₀ htr_pos, mul_comm]; linarith
    refine ⟨hab_box, ?_⟩
    dsimp only [ψ, G]
    split_ifs with hle
    · exact Finset.mem_filter.mpr ⟨mem_Ico_one_ceil_iff.mpr ⟨hv1, hv_lt⟩, hv_om⟩
    · push Not at hle
      exact mem_Ico_one_ceil_iff.mpr ⟨hv1, lt_sqrt_of_lt_div hX_pos hle hv_lt⟩
  have hinj : Set.InjOn ψ (S : Set ℕ) := by
    intro m₁ _ m₂ _ heq
    simp only [ψ, Sigma.mk.inj_iff] at heq
    obtain ⟨hab_eq, hv_eq⟩ := heq
    have ha_eq : m₁.factorization t = m₂.factorization t := congrArg Prod.fst hab_eq
    have hb_eq : m₁.factorization r = m₂.factorization r := congrArg Prod.snd hab_eq
    have hv_eq' : m₁ / (t ^ m₁.factorization t * r ^ m₁.factorization r) =
        m₂ / (t ^ m₂.factorization t * r ^ m₂.factorization r) := eq_of_heq hv_eq
    have hdvd₁ : t ^ m₁.factorization t * r ^ m₁.factorization r ∣ m₁ :=
      (hcop_tr.pow _ _).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m₁ t) (Nat.ordProj_dvd m₁ r)
    have hdvd₂ : t ^ m₂.factorization t * r ^ m₂.factorization r ∣ m₂ :=
      (hcop_tr.pow _ _).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m₂ t) (Nat.ordProj_dvd m₂ r)
    calc m₁ = t ^ m₁.factorization t * r ^ m₁.factorization r *
          (m₁ / (t ^ m₁.factorization t * r ^ m₁.factorization r)) :=
          (Nat.mul_div_cancel' hdvd₁).symm
      _ = t ^ m₁.factorization t * r ^ m₁.factorization r *
          (m₂ / (t ^ m₂.factorization t * r ^ m₂.factorization r)) := by rw [hv_eq']
      _ = t ^ m₂.factorization t * r ^ m₂.factorization r *
          (m₂ / (t ^ m₂.factorization t * r ^ m₂.factorization r)) := by rw [ha_eq, hb_eq]
      _ = m₂ := Nat.mul_div_cancel' hdvd₂
  have h1 := Finset.card_le_card_of_injOn ψ hmaps hinj
  rw [Finset.card_sigma] at h1
  rw [pairMaskCount_def]
  exact_mod_cast h1

private lemma pairMaskCount_le_bound {K t r : ℕ} (hK : 3 ≤ K) (ht : t.Prime) (hr : r.Prime)
    (hrt : r ≠ t) {C₁ X₀ X : ℝ} (hC₁_pos : 0 < C₁) (hX₀ : Real.exp (Real.exp 2) ≤ X₀)
    (hX : X₀ ≤ X)
    (hwin : ∀ X ≥ X₀, ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      (piLe (K - 2) Y : ℝ) / Y ≤ C₁ * ((Real.log (Real.log X)) ^ (K - 3) / Real.log X)) :
    (pairMaskCount K t r X : ℝ) ≤
      max C₁ ((Real.log 2)⁻¹ ^ 2) *
        (X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X + Real.sqrt X * (Real.log X) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hX_exp2 : Real.exp (Real.exp 2) ≤ X := hX₀.trans hX
  have hX_pos : 0 < X := (Real.exp_pos _).trans_le hX_exp2
  have hlogX_pos : 0 < Real.log X :=
    (Real.exp_pos 2).trans_le ((Real.le_log_iff_exp_le hX_pos).mpr hX_exp2)
  have hllX_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by
    have h2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    exact h2.trans ((Real.le_log_iff_exp_le hX_pos).mpr hX_exp2))
  set N := ⌊Real.log X / Real.log 2⌋₊
  set Box := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let u : ℕ × ℕ → ℝ := fun ab ↦ (t : ℝ) ^ ab.1 * (r : ℝ) ^ ab.2
  have hcard_real := pairMaskCount_le_sum_box hK ht hr hrt hX_exp2
  have ht_real : (1 : ℝ) < t := by exact_mod_cast ht.one_lt
  have hr_real : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have hu_ge1 : ∀ ab ∈ Box, 1 ≤ u ab := fun ab _ ↦
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht_real.le) (one_le_pow₀ hr_real.le)
  have hwin' : ∀ X ≥ X₀, ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      (piLe (K - 2) Y : ℝ) / Y ≤ C₁ * ((Real.log (Real.log X)) ^ (K - 2 - 1) / Real.log X) := by
    intro X' hX' Y hlo hhi
    rw [show K - 2 - 1 = K - 3 by omega]
    exact hwin X' hX' Y hlo hhi
  have hwin_sum := sum_window_filter_card_le Box u hu_ge1 hC₁_pos hX₀ hX hwin'
  rw [show K - 2 - 1 = K - 3 by omega] at hwin_sum
  have hprod_sum : ∑ ab ∈ Box, (u ab)⁻¹ ≤ 1 := by
    have heq : ∑ ab ∈ Box, (u ab)⁻¹ =
        (∑ a ∈ Finset.Icc 1 N, ((t : ℝ) ^ a)⁻¹) * ∑ b ∈ Finset.Icc 1 N, ((r : ℝ) ^ b)⁻¹ := by
      simp only [Box, u, mul_inv, Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [heq]
    have hsum_r_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 N, ((r : ℝ) ^ b)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht.two_le
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    have ht_sub1 : ((t : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hr_sub1 : ((r : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have htm1_nn : 0 ≤ ((t : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
    calc (∑ a ∈ Finset.Icc 1 N, ((t : ℝ) ^ a)⁻¹) * ∑ b ∈ Finset.Icc 1 N, ((r : ℝ) ^ b)⁻¹
        ≤ ((t : ℝ) - 1)⁻¹ * ((r : ℝ) - 1)⁻¹ :=
          mul_le_mul (sum_Icc_inv_pow_le ht_real N) (sum_Icc_inv_pow_le hr_real N)
            hsum_r_nn htm1_nn
      _ ≤ 1 * 1 := mul_le_mul ht_sub1 hr_sub1 (inv_nonneg.mpr (by linarith)) zero_le_one
      _ = 1 := one_mul 1
  have hterm1 :
      C₁ * (X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X) * (∑ ab ∈ Box, (u ab)⁻¹) ≤
        C₁ * (X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X) := by
    have h1 := mul_le_mul_of_nonneg_left hprod_sum (by positivity :
      0 ≤ C₁ * (X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X))
    linarith
  have hterm2 :
      (Box.card : ℝ) * Real.sqrt X ≤ (Real.log 2)⁻¹ ^ 2 * (Real.sqrt X * (Real.log X) ^ 2) := by
    have hbox : (Box.card : ℝ) ≤ (Real.log X / Real.log 2) ^ 2 := by
      have h2 : Box.card = N ^ 2 := by simp [Box, Finset.card_product, sq]
      have hN : (N : ℝ) ≤ Real.log X / Real.log 2 := Nat.floor_le (div_nonneg hlogX_pos.le hlog2.le)
      rw [h2, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2
    calc (Box.card : ℝ) * Real.sqrt X ≤ (Real.log X / Real.log 2) ^ 2 * Real.sqrt X :=
          mul_le_mul_of_nonneg_right hbox (Real.sqrt_nonneg X)
      _ = (Real.log 2)⁻¹ ^ 2 * (Real.sqrt X * (Real.log X) ^ 2) := by ring
  have hmain_nn : 0 ≤ X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X := by positivity
  have herr_nn : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 := by positivity
  calc (pairMaskCount K t r X : ℝ)
      ≤ C₁ * (X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X) +
          (Real.log 2)⁻¹ ^ 2 * (Real.sqrt X * (Real.log X) ^ 2) := by linarith
    _ ≤ max C₁ ((Real.log 2)⁻¹ ^ 2) * (X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X) +
          max C₁ ((Real.log 2)⁻¹ ^ 2) * (Real.sqrt X * (Real.log X) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hmain_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) herr_nn)
    _ = max C₁ ((Real.log 2)⁻¹ ^ 2) *
          (X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X +
            Real.sqrt X * (Real.log X) ^ 2) := by ring

/-- Uniform moving-mask bound: for fixed `K ≥ 3` and prime `t`,
uniformly over primes `r ≠ t` and `X ≥ X₀`,
`pairMaskCount K t r X ≤ C * (X * (log (log X)) ^ (K - 3) / log X + √X * (log X) ^ 2)`. -/
theorem exists_pairMaskCount_le_uniform {K t : ℕ} (hK : 3 ≤ K) (ht : t.Prime) :
    ∃ C > 0, ∃ X₀ ≥ Real.exp (Real.exp 2),
      ∀ r : ℕ, r.Prime → r ≠ t → ∀ X ≥ X₀,
        (pairMaskCount K t r X : ℝ) ≤
          C * (X * (Real.log (Real.log X)) ^ (K - 3) / Real.log X +
            Real.sqrt X * (Real.log X) ^ 2) := by
  obtain ⟨C₁, hC₁_pos, X₀, hX₀, hwin⟩ := exists_piLe_div_le_window (j := K - 2) (by omega)
  have hwin' : ∀ X ≥ X₀, ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
      (piLe (K - 2) Y : ℝ) / Y ≤ C₁ * ((Real.log (Real.log X)) ^ (K - 3) / Real.log X) := by
    intro X hX Y hlo hhi
    simpa [show K - 2 - 1 = K - 3 by omega] using hwin X hX Y hlo hhi
  exact ⟨max C₁ ((Real.log 2)⁻¹ ^ 2), lt_of_lt_of_le hC₁_pos (le_max_left _ _),
    X₀, hX₀, fun r hr hrt X hX ↦
      pairMaskCount_le_bound hK ht hr hrt hC₁_pos hX₀ hX hwin'⟩

end EnotsWolley

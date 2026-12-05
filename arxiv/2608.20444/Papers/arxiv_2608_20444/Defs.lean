module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Alvarez Cruz, E. A. Alvarez Gutierrez,
   "A generalized monoid of infinite words: asymptotic prefix-suffix quotients and algebraic
   structure", arXiv:2608.20444v1, https://arxiv.org/abs/2608.20444. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Star.Free
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.EReal.Basic
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.Data.List.CommonPrefix

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bidirectional Word Ultrametric and the Generalized Monoid of Words (`arXiv:2608.20444v1`)

This module formalizes the foundational definitions, metric structures, asymptotic word nets,
and generalized quotient monoid over an alphabet `α` (`arXiv:2608.20444v1`) under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2608.20444».Ioc01`, `Papers.«arxiv-2608.20444».atZeroIoc`,
  `Papers.«arxiv-2608.20444».logWindow`, `Papers.«arxiv-2608.20444».invWindow`: the
  small-parameter interval `(0, 1]`, right-hand filter `ε → 0⁺`, logarithmic window
  `⌊log₂(1 / ε)⌋₊`, and polynomial window `⌊ε⁻¹⌋₊`.
* `Papers.«arxiv-2608.20444».wordPrefix`, `Papers.«arxiv-2608.20444».lcp`,
  `Papers.«arxiv-2608.20444».lcs`: word prefixes and longest common prefix and suffix lengths
  valued in `ℕ∞`.
* `Papers.«arxiv-2608.20444».dP`, `Papers.«arxiv-2608.20444».dS`,
  `Papers.«arxiv-2608.20444».dPS`, `Papers.«arxiv-2608.20444».PrefixWord`,
  `Papers.«arxiv-2608.20444».BidirectionalWord`: the prefix, suffix, and bidirectional
  ultrametrics on `FreeMonoid α` and their bundled `MetricSpace` and `IsUltrametricDist`
  wrappers.
* `Papers.«arxiv-2608.20444».IsModerateWordNet`, `Papers.«arxiv-2608.20444».ModerateWordNet`,
  `Papers.«arxiv-2608.20444».IsNegligibleWordNet`,
  `Papers.«arxiv-2608.20444».isNegligibleWordNet_iff_eventually_one`: moderate word nets, the
  submonoid of moderate nets with reversal involution, negligible word nets, and their
  characterization as eventually empty nets.
* `Papers.«arxiv-2608.20444».AsymptoticWordEquiv`,
  `Papers.«arxiv-2608.20444».asymptoticWordEquiv_iff_bigO`,
  `Papers.«arxiv-2608.20444».asymptoticWordEquiv_iff_logb`,
  `Papers.«arxiv-2608.20444».asymptoticWordCon`,
  `Papers.«arxiv-2608.20444».GeneralizedWordMonoid`: asymptotic equivalence of moderate nets,
  equivalence with `O(ε^m)` decay, logarithm-base invariance, multiplicative congruence, and the
  generalized monoid `widetilde(Σ^*)`.
* `Papers.«arxiv-2608.20444».GradedWordFunctional`,
  `Papers.«arxiv-2608.20444».multiplicativeMould`, `Papers.«arxiv-2608.20444».additiveMould`:
  word-indexed functionals (simplified moulds) and their multiplicative and additive
  specializations.

## Source correspondence

* `\label{sec:prelim}` — small-parameter domain `(0, 1]`, `logWindow`, `invWindow`, `wordPrefix`.
* `\label{eq:dPS}` — `dPS`, `dPS_eq_enatTwoNegPow_min`, `dPS_le_two_zpow_neg_iff`,
  `dPS_ultrametric`, `BidirectionalWord`.
* `\label{prop:subadditivity}` — `min_lcp_le_lcp_mul`, `min_lcs_le_lcs_mul`, `dPS_mul_le_max`.
* `\label{def:moderate}` — `IsModerateWordNet`, `moderateWordSubmonoid`, `ModerateWordNet`.
* `\label{def:negligible}` — `IsNegligibleWordNet`, `negligibleWordSubmonoid`.
* `\label{prop:negligible_eventually_empty}` — `isNegligibleWordNet_iff_eventually_one`.
* `\label{def:equiv}` — `AsymptoticWordEquiv`, `dPS_le_pow_iff`, benchmark examples on `invWindow`
  and `logWindow`.
* `\label{lem:equiv_O}` — `asymptoticWordEquiv_iff_bigO`, `asymptoticWordEquiv_iff_isBigO`.
* `\label{rem:log_base}` — `asymptoticWordEquiv_iff_logb`.
* `\label{lem:empty_class}` — `asymptoticWordEquiv_one_iff_isNegligible`.
* `\label{lem:finite_classes}` — `mkGeneralizedWord_eq_constModerateNet_iff`.
* `\label{def:genmonoid}`, `\label{thm:monoid_well_def}` — `asymptoticWordCon`,
  `GeneralizedWordMonoid`, `instMonoidGeneralizedWordMonoid`, `mkGeneralizedWord`,
  `eventually_wordPrefix_logWindow_eq_of_equiv`.
* `\label{def:mould}` — `GradedWordFunctional`, `gradedWordFunctionalEquiv`,
  `multiplicativeMould`, `additiveMould`.
-/

@[expose] public section

namespace Papers.arxiv_2608_20444

open Filter Topology

/-! ### 1. Small-parameter domain `(0, 1]`, windows, and word prefixes -/

/-- The small-parameter index interval `(0, 1] ⊆ ℝ` for asymptotic nets of words. -/
abbrev Ioc01 : Type := Set.Ioc (0 : ℝ) 1

/-- Every parameter `ε ∈ (0, 1]` is strictly positive. -/
theorem Ioc01.coe_pos (ε : Ioc01) : 0 < (ε : ℝ) := ε.2.1

/-- Every parameter `ε ∈ (0, 1]` is at most `1`. -/
theorem Ioc01.coe_le_one (ε : Ioc01) : (ε : ℝ) ≤ 1 := ε.2.2

/-- Every parameter `ε ∈ (0, 1]` is nonzero. -/
theorem Ioc01.coe_ne_zero (ε : Ioc01) : (ε : ℝ) ≠ 0 := (Ioc01.coe_pos ε).ne'

/-- Every parameter `ε ∈ (0, 1]` is nonnegative. -/
theorem Ioc01.coe_nonneg (ε : Ioc01) : 0 ≤ (ε : ℝ) := (Ioc01.coe_pos ε).le

/-- For `ε ∈ (0, 1]`, the reciprocal `1 / ε` is at least `1`. -/
theorem one_div_ge_one (ε : Ioc01) : 1 ≤ 1 / (ε : ℝ) :=
  one_le_one_div (Ioc01.coe_pos ε) (Ioc01.coe_le_one ε)

/-- For `ε ∈ (0, 1]`, the reciprocal `ε⁻¹` is at least `1`. -/
theorem inv_ge_one (ε : Ioc01) : 1 ≤ (ε : ℝ)⁻¹ := by
  simpa only [one_div] using one_div_ge_one ε

/-- For `ε ∈ (0, 1]`, the base-`2` logarithm `log₂(1 / ε)` is nonnegative. -/
theorem logb_two_one_div_nonneg (ε : Ioc01) : 0 ≤ Real.logb 2 (1 / (ε : ℝ)) :=
  Real.logb_nonneg one_lt_two (one_div_ge_one ε)

/-- For `ε ∈ (0, 1]` with `ε < 1`, the base-`2` logarithm `log₂(1 / ε)` is strictly positive. -/
theorem logb_two_one_div_pos_of_lt_one {ε : Ioc01} (h : (ε : ℝ) < 1) :
    0 < Real.logb 2 (1 / (ε : ℝ)) :=
  Real.logb_pos one_lt_two (one_lt_one_div (Ioc01.coe_pos ε) h)

private noncomputable def smallIoc01 {ε₀ : ℝ} (hε₀ : 0 < ε₀) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c ≤ 1) : Ioc01 :=
  ⟨min (ε₀ / 2) c, lt_min (half_pos hε₀) hc0, (min_le_right _ _).trans hc1⟩

private theorem smallIoc01_lt {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ((smallIoc01 hε₀ c hc0 hc1 : Ioc01) : ℝ) < ε₀ :=
  (min_le_left _ _).trans_lt (half_lt_self hε₀)

private theorem smallIoc01_le_const {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) : ((smallIoc01 hε₀ c hc0 hc1 : Ioc01) : ℝ) ≤ c :=
  min_le_right _ _

/-- The right-hand small-parameter filter `ε → 0⁺` on `(0, 1]`. -/
def atZeroIoc : Filter Ioc01 := Filter.comap Subtype.val (𝓝 (0 : ℝ))

theorem atZeroIoc_def : atZeroIoc = Filter.comap Subtype.val (𝓝 (0 : ℝ)) := rfl

/-- Characterization of eventual properties along `ε → 0⁺` on `(0, 1]`. -/
theorem eventually_atZeroIoc_iff {P : Ioc01 → Prop} :
    (∀ᶠ ε in atZeroIoc, P ε) ↔ ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → P ε := by
  rw [atZeroIoc, Filter.eventually_comap, Metric.eventually_nhds_iff]
  refine ⟨fun ⟨ε₀, hε₀, h⟩ ↦ ⟨ε₀, hε₀, fun ε hε ↦ h ?_ ε rfl⟩,
    fun ⟨ε₀, hε₀, h⟩ ↦ ⟨ε₀, hε₀, fun {y} hy ε hε ↦ h ε ?_⟩⟩
  · rwa [Real.dist_eq, sub_zero, abs_of_pos (Ioc01.coe_pos ε)]
  · subst hε
    have hy' : |(ε : ℝ)| < ε₀ := by simpa [Real.dist_eq] using hy
    rwa [abs_of_pos (Ioc01.coe_pos ε)] at hy'

/-- The filter `atZeroIoc` is nontrivial because `(0, 1]` accumulates at `0`. -/
instance instNeBotAtZeroIoc : Filter.NeBot atZeroIoc :=
  ⟨fun hbot ↦ by
    have hev : ∀ᶠ _ : Ioc01 in atZeroIoc, False := by simp [hbot]
    obtain ⟨ε₀, hε₀, h⟩ := eventually_atZeroIoc_iff.mp hev
    exact h (smallIoc01 hε₀ (1 / 2) (by norm_num) (by norm_num))
      (smallIoc01_lt hε₀ (by norm_num) (by norm_num))⟩

/-- Along `atZeroIoc`, the coercion `(ε : ℝ)` tends to `0` through positive reals. -/
theorem tendsto_coe_atZeroIoc_nhdsGT :
    Filter.Tendsto (Subtype.val : Ioc01 → ℝ) atZeroIoc (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Filter.tendsto_comap,
    eventually_atZeroIoc_iff.mpr ⟨1, zero_lt_one, fun ε _ ↦ Ioc01.coe_pos ε⟩⟩

/-- Along `atZeroIoc`, the reciprocal `(ε : ℝ)⁻¹` tends to `+∞`. -/
theorem tendsto_inv_atZeroIoc_atTop :
    Filter.Tendsto (fun ε : Ioc01 ↦ (ε : ℝ)⁻¹) atZeroIoc Filter.atTop :=
  tendsto_inv_nhdsGT_zero.comp tendsto_coe_atZeroIoc_nhdsGT

/-- Along `atZeroIoc`, `log₂(1 / ε)` tends to `+∞`. -/
theorem tendsto_logb_two_one_div_atZeroIoc_atTop :
    Filter.Tendsto (fun ε : Ioc01 ↦ Real.logb 2 (1 / (ε : ℝ))) atZeroIoc Filter.atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp (by simpa [one_div] using tendsto_inv_atZeroIoc_atTop)

/-- The logarithmic window length `N₀(ε) = ⌊log₂(1 / ε)⌋₊` for `ε ∈ (0, 1]`. -/
noncomputable def logWindow (ε : Ioc01) : ℕ := ⌊Real.logb 2 (1 / (ε : ℝ))⌋₊

theorem logWindow_def (ε : Ioc01) : logWindow ε = ⌊Real.logb 2 (1 / (ε : ℝ))⌋₊ := rfl

/-- Since `log₂(1 / ε) ≥ 0` on `(0, 1]`, the `ℕ`-valued floor `logWindow ε` agrees with the
integer floor `⌊log₂(1 / ε)⌋`. -/
theorem intCast_logWindow (ε : Ioc01) : (logWindow ε : ℤ) = ⌊Real.logb 2 (1 / (ε : ℝ))⌋ :=
  Int.natCast_floor_eq_floor (logb_two_one_div_nonneg ε)

/-- Upper bound `(logWindow ε : ℝ) ≤ log₂(1 / ε)` for `ε ∈ (0, 1]`. -/
theorem logWindow_le_logb (ε : Ioc01) : (logWindow ε : ℝ) ≤ Real.logb 2 (1 / (ε : ℝ)) :=
  Nat.floor_le (logb_two_one_div_nonneg ε)

/-- Strict lower bound `log₂(1 / ε) - 1 < (logWindow ε : ℝ)` for `ε ∈ (0, 1]`. -/
theorem sub_one_lt_logWindow (ε : Ioc01) : Real.logb 2 (1 / (ε : ℝ)) - 1 < (logWindow ε : ℝ) := by
  have h := Nat.lt_floor_add_one (Real.logb 2 (1 / (ε : ℝ)))
  change Real.logb 2 (1 / (ε : ℝ)) < (logWindow ε : ℝ) + 1 at h
  linarith

/-- The logarithmic window `logWindow ε` tends to `+∞` as `ε → 0⁺`. -/
theorem tendsto_logWindow_atZeroIoc : Filter.Tendsto logWindow atZeroIoc Filter.atTop :=
  tendsto_nat_floor_atTop.comp tendsto_logb_two_one_div_atZeroIoc_atTop

/-- The inverse-linear window length `L(ε) = ⌊ε⁻¹⌋₊` for `ε ∈ (0, 1]`. -/
noncomputable def invWindow (ε : Ioc01) : ℕ := ⌊(ε : ℝ)⁻¹⌋₊

theorem invWindow_def (ε : Ioc01) : invWindow ε = ⌊(ε : ℝ)⁻¹⌋₊ := rfl

/-- For every `ε ∈ (0, 1]`, `1 ≤ invWindow ε`. -/
theorem one_le_invWindow (ε : Ioc01) : 1 ≤ invWindow ε :=
  Nat.le_floor (by exact_mod_cast inv_ge_one ε)

/-- For every `ε ∈ (0, 1]`, `invWindow ε` is strictly positive. -/
theorem invWindow_pos (ε : Ioc01) : 0 < invWindow ε :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_invWindow ε)

/-- Upper bound `(invWindow ε : ℝ) ≤ ε⁻¹` for `ε ∈ (0, 1]`. -/
theorem invWindow_le_inv (ε : Ioc01) : (invWindow ε : ℝ) ≤ (ε : ℝ)⁻¹ :=
  Nat.floor_le (inv_nonneg.mpr (Ioc01.coe_nonneg ε))

/-- Strict lower bound `ε⁻¹ - 1 < (invWindow ε : ℝ)` for `ε ∈ (0, 1]`. -/
theorem inv_sub_one_lt_invWindow (ε : Ioc01) : (ε : ℝ)⁻¹ - 1 < (invWindow ε : ℝ) := by
  have h := Nat.lt_floor_add_one (ε : ℝ)⁻¹
  change (ε : ℝ)⁻¹ < (invWindow ε : ℝ) + 1 at h
  linarith

/-- The polynomial window `invWindow ε` tends to `+∞` as `ε → 0⁺`. -/
theorem tendsto_invWindow_atZeroIoc : Filter.Tendsto invWindow atZeroIoc Filter.atTop :=
  tendsto_nat_floor_atTop.comp tendsto_inv_atZeroIoc_atTop

/-- The ratio `L(ε) / log₂(1 / ε)` tends to `+∞` as `ε → 0⁺`. -/
theorem tendsto_invWindow_div_logb_atZeroIoc :
    Filter.Tendsto (fun ε : Ioc01 ↦ (invWindow ε : ℝ) / Real.logb 2 (1 / (ε : ℝ)))
      atZeroIoc Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let C : ℝ := max B 1 + 1
  have hC : 0 < C := by positivity
  have hev := tendsto_inv_atZeroIoc_atTop.eventually
    (Asymptotics.isLittleO_iff.mp (Real.isLittleO_logb_id_atTop (b := 2))
      (c := 1 / (2 * C)) (by positivity))
  filter_upwards [hev, tendsto_inv_atZeroIoc_atTop.eventually_ge_atTop 4] with ε hε hε4
  have hlog_pos : 0 < Real.logb 2 (1 / (ε : ℝ)) := by
    apply Real.logb_pos one_lt_two; rw [one_div]; linarith
  have hε_raw : ‖Real.logb 2 (ε : ℝ)⁻¹‖ ≤ 1 / (2 * C) * ‖(ε : ℝ)⁻¹‖ := hε
  have hε' : Real.logb 2 (1 / (ε : ℝ)) ≤ (2 * C)⁻¹ * (ε : ℝ)⁻¹ := by
    rw [one_div] at hlog_pos ⊢
    rw [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (inv_nonneg.mpr (Ioc01.coe_nonneg ε)), one_div] at hε_raw
    exact hε_raw
  have hmul : C * Real.logb 2 (1 / (ε : ℝ)) ≤ (invWindow ε : ℝ) := by
    have h1 : C * Real.logb 2 (1 / (ε : ℝ)) ≤ C * ((2 * C)⁻¹ * (ε : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hε' hC.le
    have h2 : C * ((2 * C)⁻¹ * (ε : ℝ)⁻¹) = (ε : ℝ)⁻¹ / 2 := by field_simp [hC.ne']
    linarith [inv_sub_one_lt_invWindow ε]
  have hBC : B ≤ C := (le_max_left B 1).trans (le_add_of_nonneg_right zero_le_one)
  exact hBC.trans ((le_div_iff₀ hlog_pos).mpr hmul)

/-- For every `m : ℕ`, `m * log₂(1 / ε) ≤ invWindow ε` for all sufficiently small `ε ∈ (0, 1]`. -/
theorem exists_mul_logb_le_invWindow (m : ℕ) :
    ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
      (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (invWindow ε : ℝ) := by
  obtain ⟨ε₀, hε₀, h⟩ := eventually_atZeroIoc_iff.mp
    (tendsto_invWindow_div_logb_atZeroIoc.eventually_ge_atTop (m : ℝ))
  refine ⟨min ε₀ 1, lt_min hε₀ zero_lt_one, fun ε hε ↦ ?_⟩
  have hlog := logb_two_one_div_pos_of_lt_one (hε.trans_le (min_le_right _ _))
  exact (le_div_iff₀ hlog).mp (h ε (hε.trans_le (min_le_left _ _)))

/-- The prefix `w[1..k]` of length at most `k` of a word `w ∈ FreeMonoid α`. -/
def wordPrefix {α : Type*} (k : ℕ) (w : FreeMonoid α) : FreeMonoid α :=
  FreeMonoid.ofList (w.toList.take k)

theorem wordPrefix_def {α : Type*} (k : ℕ) (w : FreeMonoid α) :
    wordPrefix k w = FreeMonoid.ofList (w.toList.take k) := rfl

@[simp, grind =]
theorem toList_wordPrefix {α : Type*} (k : ℕ) (w : FreeMonoid α) :
    (wordPrefix k w).toList = w.toList.take k := rfl

@[grind =]
theorem length_toList_wordPrefix {α : Type*} (k : ℕ) (w : FreeMonoid α) :
    (wordPrefix k w).toList.length = min k w.toList.length := by simp [wordPrefix]

@[simp]
theorem wordPrefix_zero {α : Type*} (w : FreeMonoid α) : wordPrefix 0 w = 1 := rfl

theorem wordPrefix_one {α : Type*} (k : ℕ) : wordPrefix k (1 : FreeMonoid α) = 1 := by
  ext1; simp

@[simp]
theorem wordPrefix_of_length_le {α : Type*} {k : ℕ} {w : FreeMonoid α}
    (h : w.toList.length ≤ k) : wordPrefix k w = w := by
  ext1; simp [List.take_of_length_le h]

@[simp]
theorem wordPrefix_mul_of_le_length {α : Type*} {k : ℕ} {u : FreeMonoid α} (v : FreeMonoid α)
    (h : k ≤ u.toList.length) : wordPrefix k (u * v) = wordPrefix k u := by
  ext1; simp [List.take_append_of_le_length h]

/-! ### 2. Longest common prefix/suffix (`lcp`, `lcs`) and bidirectional ultrametric (`dPS`) -/

private theorem toList_star {α : Type*} (w : FreeMonoid α) :
    (star w).toList = w.toList.reverse := rfl

private theorem length_toList_star {α : Type*} (w : FreeMonoid α) :
    (star w).toList.length = w.toList.length := List.length_reverse

private theorem toList_of_pow {α : Type*} (a : α) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ', ih, List.replicate_succ]

private theorem star_of_pow {α : Type*} (a : α) (n : ℕ) :
    star (FreeMonoid.of a ^ n) = FreeMonoid.of a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, star_mul, ih, FreeMonoid.star_of, ← pow_succ', pow_succ]

/-- Length of the longest common prefix of two words in `FreeMonoid α`, valued in `ℕ∞` with
`lcp u u = ⊤`. -/
noncomputable def lcp {α : Type*} (u v : FreeMonoid α) : ℕ∞ := by
  classical
  exact if u = v then ⊤ else (List.commonPrefixLength u.toList v.toList : ℕ∞)

/-- Length of the longest common suffix of two words in `FreeMonoid α`, defined via word reversal
`lcs u v = lcp (star u) (star v)`. -/
noncomputable def lcs {α : Type*} (u v : FreeMonoid α) : ℕ∞ := lcp (star u) (star v)

theorem lcs_def {α : Type*} (u v : FreeMonoid α) : lcs u v = lcp (star u) (star v) := rfl

@[simp, grind =]
theorem lcp_self {α : Type*} (u : FreeMonoid α) : lcp u u = ⊤ := by classical simp [lcp]

@[simp, grind =]
theorem lcs_self {α : Type*} (u : FreeMonoid α) : lcs u u = ⊤ := lcp_self (star u)

@[simp, grind =]
theorem lcp_eq_top_iff {α : Type*} {u v : FreeMonoid α} : lcp u v = ⊤ ↔ u = v := by
  classical by_cases h : u = v <;> simp [lcp, h]

@[simp, grind =]
theorem lcs_eq_top_iff {α : Type*} {u v : FreeMonoid α} : lcs u v = ⊤ ↔ u = v := by
  rw [lcs, lcp_eq_top_iff, star_inj]

theorem lcp_comm {α : Type*} (u v : FreeMonoid α) : lcp u v = lcp v u := by
  classical
  by_cases h : u = v
  · subst h; rfl
  · simp [lcp, h, Ne.symm h, List.commonPrefixLength_comm]

theorem lcs_comm {α : Type*} (u v : FreeMonoid α) : lcs u v = lcs v u :=
  lcp_comm (star u) (star v)

@[simp]
theorem lcp_star {α : Type*} (u v : FreeMonoid α) : lcp (star u) (star v) = lcs u v := rfl

@[simp]
theorem lcs_star {α : Type*} (u v : FreeMonoid α) : lcs (star u) (star v) = lcp u v := by
  rw [lcs, star_star, star_star]

/-- Prefix characterization of `(k : ℕ∞) ≤ lcp u v`: either `u = v` or both words have length at
least `k` and share the same prefix of length `k`. -/
theorem natCast_le_lcp_iff {α : Type*} {u v : FreeMonoid α} {k : ℕ} :
    (k : ℕ∞) ≤ lcp u v ↔
      u = v ∨ (k ≤ u.toList.length ∧ k ≤ v.toList.length ∧ wordPrefix k u = wordPrefix k v) := by
  classical
  by_cases h : u = v
  · subst h; simp
  · simp [lcp, h, List.le_commonPrefixLength_iff, FreeMonoid.ext_iff]

/-- If `(k : ℕ∞) ≤ lcp u v`, then `u` and `v` have the same prefix of length `k`. -/
theorem wordPrefix_eq_of_le_lcp {α : Type*} {u v : FreeMonoid α} {k : ℕ}
    (h : (k : ℕ∞) ≤ lcp u v) : wordPrefix k u = wordPrefix k v := by
  rcases natCast_le_lcp_iff.mp h with rfl | ⟨_, _, hpref⟩
  · rfl
  · exact hpref

/-- Direct suffix characterization of `(k : ℕ∞) ≤ lcs u v` in terms of dropping the leading
`|u| - k` and `|v| - k` letters. -/
theorem natCast_le_lcs_iff {α : Type*} {u v : FreeMonoid α} {k : ℕ} :
    (k : ℕ∞) ≤ lcs u v ↔
      u = v ∨ (k ≤ u.toList.length ∧ k ≤ v.toList.length ∧
        u.toList.drop (u.toList.length - k) = v.toList.drop (v.toList.length - k)) := by
  rw [lcs, natCast_le_lcp_iff, star_inj, length_toList_star, length_toList_star]
  refine or_congr_right (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  rw [FreeMonoid.ext_iff, toList_wordPrefix, toList_wordPrefix, toList_star, toList_star,
    List.take_reverse, List.take_reverse, List.reverse_inj]

theorem lcp_one_right_of_ne_one {α : Type*} {w : FreeMonoid α} (hw : w ≠ 1) : lcp w 1 = 0 := by
  classical simp [lcp, hw]

theorem lcs_one_right_of_ne_one {α : Type*} {w : FreeMonoid α} (hw : w ≠ 1) : lcs w 1 = 0 := by
  have hstar : star w ≠ 1 := fun h ↦ hw (by simpa using congrArg star h)
  rw [lcs, FreeMonoid.star_one, lcp_one_right_of_ne_one hstar]

theorem lcp_le_length_of_ne {α : Type*} {u v : FreeMonoid α} (h : u ≠ v) :
    lcp u v ≤ (u.toList.length : ℕ∞) := by
  classical simp [lcp, h, List.commonPrefixLength_le_length_left]

theorem lcp_le_length_right_of_ne {α : Type*} {u v : FreeMonoid α} (h : u ≠ v) :
    lcp u v ≤ (v.toList.length : ℕ∞) :=
  lcp_comm u v ▸ lcp_le_length_of_ne h.symm

theorem lcs_le_length_of_ne {α : Type*} {u v : FreeMonoid α} (h : u ≠ v) :
    lcs u v ≤ (u.toList.length : ℕ∞) := by
  have hstar : star u ≠ star v := mt star_inj.mp h
  rw [lcs, ← length_toList_star u]
  exact lcp_le_length_of_ne hstar

theorem lcs_le_length_right_of_ne {α : Type*} {u v : FreeMonoid α} (h : u ≠ v) :
    lcs u v ≤ (v.toList.length : ℕ∞) :=
  lcs_comm u v ▸ lcs_le_length_of_ne h.symm

/-- Common left factor bound `(w.toList.length : ℕ∞) ≤ lcp (w * x) (w * y)`. -/
theorem length_le_lcp_mul_right {α : Type*} (w x y : FreeMonoid α) :
    (w.toList.length : ℕ∞) ≤ lcp (w * x) (w * y) := by
  rw [natCast_le_lcp_iff]
  exact Or.inr ⟨by simp, by simp, by
    rw [wordPrefix_mul_of_le_length x le_rfl, wordPrefix_mul_of_le_length y le_rfl]⟩

/-- Common right factor bound `(w.toList.length : ℕ∞) ≤ lcs (x * w) (y * w)`. -/
theorem length_le_lcs_mul_left {α : Type*} (x y w : FreeMonoid α) :
    (w.toList.length : ℕ∞) ≤ lcs (x * w) (y * w) := by
  rw [lcs, star_mul, star_mul, ← length_toList_star w]
  exact length_le_lcp_mul_right (star w) (star x) (star y)

/-- Distinct leading letters force `lcp (of a * x) (of b * y) = 0`. -/
theorem lcp_of_mul_eq_zero_of_ne {α : Type*} {a b : α} (hab : a ≠ b) (x y : FreeMonoid α) :
    lcp (FreeMonoid.of a * x) (FreeMonoid.of b * y) = 0 := by
  classical
  have hne : FreeMonoid.of a * x ≠ FreeMonoid.of b * y := fun h ↦
    hab (List.cons.inj (congrArg FreeMonoid.toList h)).1
  simp [lcp, hne, hab]

/-- Distinct trailing letters force `lcs (x * of a) (y * of b) = 0`. -/
theorem lcs_mul_of_eq_zero_of_ne {α : Type*} {a b : α} (hab : a ≠ b) (x y : FreeMonoid α) :
    lcs (x * FreeMonoid.of a) (y * FreeMonoid.of b) = 0 := by
  rw [lcs, star_mul, star_mul, FreeMonoid.star_of, FreeMonoid.star_of]
  exact lcp_of_mul_eq_zero_of_ne hab (star x) (star y)

/-- Distinct powers of a single letter have longest common prefix `min m n`. -/
theorem lcp_pow_single {α : Type*} {a : α} {m n : ℕ} (h : m ≠ n) :
    lcp (FreeMonoid.of a ^ m) (FreeMonoid.of a ^ n) = ((min m n : ℕ) : ℕ∞) := by
  have hne : FreeMonoid.of a ^ m ≠ FreeMonoid.of a ^ n := fun heq ↦
    h (by simpa [toList_of_pow] using congrArg (fun w ↦ w.toList.length) heq)
  apply le_antisymm
  · have h1 := lcp_le_length_of_ne hne
    have h2 := lcp_le_length_right_of_ne hne
    simp only [toList_of_pow, List.length_replicate] at h1 h2
    rcases le_total m n with hmn | hnm
    · simpa [min_eq_left hmn] using h1
    · simpa [min_eq_right hnm] using h2
  · rw [natCast_le_lcp_iff]
    refine Or.inr ⟨by simp [toList_of_pow], by simp [toList_of_pow], ?_⟩
    ext1
    simp [toList_of_pow, List.take_replicate]

/-- Distinct powers of a single letter have longest common suffix `min m n`. -/
theorem lcs_pow_single {α : Type*} {a : α} {m n : ℕ} (h : m ≠ n) :
    lcs (FreeMonoid.of a ^ m) (FreeMonoid.of a ^ n) = ((min m n : ℕ) : ℕ∞) := by
  rw [lcs, star_of_pow, star_of_pow, lcp_pow_single h]

/-- Base-`2` negative exponential `n ↦ 2^{-n}` on `ℕ∞`, sending `⊤` to `0`. -/
noncomputable def enatTwoNegPow (n : ℕ∞) : ℝ :=
  ENat.recTopCoe 0 (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) n

@[simp, grind =]
theorem enatTwoNegPow_top : enatTwoNegPow ⊤ = 0 := rfl

@[simp, grind =]
theorem enatTwoNegPow_natCast (k : ℕ) : enatTwoNegPow (k : ℕ∞) = (2 : ℝ) ^ (-(k : ℤ)) := rfl

@[simp, grind =]
theorem enatTwoNegPow_zero : enatTwoNegPow 0 = 1 := by
  rw [← Nat.cast_zero, enatTwoNegPow_natCast]; simp

theorem enatTwoNegPow_nonneg (n : ℕ∞) : 0 ≤ enatTwoNegPow n := by
  cases n using ENat.recTopCoe with
  | top => simp
  | coe k => exact zpow_nonneg (by norm_num) _

@[simp, grind =]
theorem enatTwoNegPow_eq_zero_iff {n : ℕ∞} : enatTwoNegPow n = 0 ↔ n = ⊤ := by
  cases n using ENat.recTopCoe with
  | top => simp
  | coe k =>
    simp only [enatTwoNegPow_natCast, ENat.natCast_ne_top, iff_false]
    positivity

/-- The map `n ↦ 2^{-n}` on `ℕ∞` is strictly antitone. -/
theorem enatTwoNegPow_strictAnti : StrictAnti enatTwoNegPow := by
  intro m n hmn
  cases m using ENat.recTopCoe with
  | top => exact (not_top_lt hmn).elim
  | coe j =>
    cases n using ENat.recTopCoe with
    | top => simp only [enatTwoNegPow_top, enatTwoNegPow_natCast]; positivity
    | coe k =>
      have hjk : j < k := ENat.natCast_lt_natCast.mp hmn
      exact zpow_lt_zpow_right₀ one_lt_two (by omega)

theorem enatTwoNegPow_antitone : Antitone enatTwoNegPow :=
  enatTwoNegPow_strictAnti.antitone

@[simp]
theorem enatTwoNegPow_le_enatTwoNegPow_iff {m n : ℕ∞} :
    enatTwoNegPow n ≤ enatTwoNegPow m ↔ m ≤ n :=
  enatTwoNegPow_strictAnti.le_iff_ge

@[simp]
theorem enatTwoNegPow_lt_enatTwoNegPow_iff {m n : ℕ∞} :
    enatTwoNegPow n < enatTwoNegPow m ↔ m < n :=
  enatTwoNegPow_strictAnti.lt_iff_gt

theorem enatTwoNegPow_min (m n : ℕ∞) :
    enatTwoNegPow (min m n) = max (enatTwoNegPow m) (enatTwoNegPow n) :=
  enatTwoNegPow_antitone.map_min

/-- Prefix ultrametric distance `d_P(u, v) = 2^{-lcp(u, v)}` on `FreeMonoid α`. -/
noncomputable def dP {α : Type*} (u v : FreeMonoid α) : ℝ := enatTwoNegPow (lcp u v)

/-- Suffix ultrametric distance `d_S(u, v) = 2^{-lcs(u, v)}` on `FreeMonoid α`. -/
noncomputable def dS {α : Type*} (u v : FreeMonoid α) : ℝ := enatTwoNegPow (lcs u v)

/-- Bidirectional ultrametric distance `d_{PS}(u, v) = max (d_P u v) (d_S u v)` on
`FreeMonoid α`. -/
noncomputable def dPS {α : Type*} (u v : FreeMonoid α) : ℝ := max (dP u v) (dS u v)

theorem dP_def {α : Type*} (u v : FreeMonoid α) : dP u v = enatTwoNegPow (lcp u v) := rfl
theorem dS_def {α : Type*} (u v : FreeMonoid α) : dS u v = enatTwoNegPow (lcs u v) := rfl
theorem dPS_def {α : Type*} (u v : FreeMonoid α) : dPS u v = max (dP u v) (dS u v) := rfl

/-- Expression of `dPS` as `2^{-min(lcp(u, v), lcs(u, v))}`. -/
theorem dPS_eq_enatTwoNegPow_min {α : Type*} (u v : FreeMonoid α) :
    dPS u v = enatTwoNegPow (min (lcp u v) (lcs u v)) :=
  (enatTwoNegPow_min (lcp u v) (lcs u v)).symm

/-- Dyadic ball characterization `dPS u v ≤ 2^{-k} ↔ k ≤ min (lcp u v) (lcs u v)`. -/
theorem dPS_le_two_zpow_neg_iff {α : Type*} {u v : FreeMonoid α} (k : ℕ) :
    dPS u v ≤ (2 : ℝ) ^ (-(k : ℤ)) ↔ (k : ℕ∞) ≤ min (lcp u v) (lcs u v) := by
  rw [dPS_eq_enatTwoNegPow_min, ← enatTwoNegPow_natCast k, enatTwoNegPow_le_enatTwoNegPow_iff]

private theorem enat_coe_ereal_le_iff {a b : ℕ∞} :
    ((a : ℕ∞) : EReal) ≤ ((b : ℕ∞) : EReal) ↔ a ≤ b :=
  EReal.coe_ennreal_le_coe_ennreal_iff.trans ENat.toENNReal_le

private theorem ereal_le_enat_natCast_iff {x : EReal} {r : ℝ} (hx : x = (r : EReal)) {k : ℕ} :
    x ≤ (((k : ℕ) : ℕ∞) : EReal) ↔ r ≤ (k : ℝ) := by
  have hk : (((k : ℕ) : ℕ∞) : EReal) = ((k : ℝ) : EReal) := by simp
  rw [hx, hk, EReal.coe_le_coe_iff]

/-- Equivalence between `dPS u v ≤ ε^m` and `m * log₂(1 / ε) ≤ min (lcp u v) (lcs u v)` in
`EReal` for `ε ∈ (0, 1]`. -/
theorem dPS_le_pow_iff {α : Type*} {u v : FreeMonoid α} (ε : Ioc01) (m : ℕ) :
    dPS u v ≤ (ε : ℝ) ^ m ↔
      ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) ≤
        ((min (lcp u v) (lcs u v) : ℕ∞) : EReal) := by
  rw [dPS_eq_enatTwoNegPow_min]
  generalize min (lcp u v) (lcs u v) = n
  cases n using ENat.recTopCoe with
  | top => simp [pow_nonneg (Ioc01.coe_nonneg ε) m]
  | coe k =>
    rw [enatTwoNegPow_natCast,
      ereal_le_enat_natCast_iff (r := (m : ℝ) * Real.logb 2 (1 / (ε : ℝ))) (by simp)]
    have hpos1 : 0 < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    have hpos2 : 0 < (ε : ℝ) ^ m := pow_pos (Ioc01.coe_pos ε) m
    rw [← inv_le_inv₀ hpos2 hpos1]
    have hinv1 : ((2 : ℝ) ^ (-(k : ℤ)))⁻¹ = (2 : ℝ) ^ (k : ℝ) := by
      rw [← zpow_neg, neg_neg, ← Real.rpow_intCast, Int.cast_natCast]
    have hinv2 : ((ε : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ))) := by
      have hlog : (2 : ℝ) ^ Real.logb 2 (1 / (ε : ℝ)) = 1 / (ε : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr (Ioc01.coe_pos ε))
      calc
        ((ε : ℝ) ^ m)⁻¹ = (1 / (ε : ℝ)) ^ m := by rw [one_div, inv_pow]
        _ = ((2 : ℝ) ^ Real.logb 2 (1 / (ε : ℝ))) ^ m := by rw [hlog]
        _ = (2 : ℝ) ^ (Real.logb 2 (1 / (ε : ℝ)) * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ))) := by rw [mul_comm]
    rw [hinv1, hinv2, Real.rpow_le_rpow_left_iff one_lt_two]

theorem dP_nonneg {α : Type*} (u v : FreeMonoid α) : 0 ≤ dP u v := enatTwoNegPow_nonneg _
theorem dS_nonneg {α : Type*} (u v : FreeMonoid α) : 0 ≤ dS u v := enatTwoNegPow_nonneg _
theorem dPS_nonneg {α : Type*} (u v : FreeMonoid α) : 0 ≤ dPS u v :=
  le_max_of_le_left (dP_nonneg u v)

@[simp, grind =] theorem dP_self {α : Type*} (u : FreeMonoid α) : dP u u = 0 := by simp [dP]
@[simp, grind =] theorem dS_self {α : Type*} (u : FreeMonoid α) : dS u u = 0 := by simp [dS]
@[simp, grind =] theorem dPS_self {α : Type*} (u : FreeMonoid α) : dPS u u = 0 := by simp [dPS]

@[simp, grind =]
theorem dP_eq_zero_iff {α : Type*} {u v : FreeMonoid α} : dP u v = 0 ↔ u = v := by simp [dP]

@[simp, grind =]
theorem dS_eq_zero_iff {α : Type*} {u v : FreeMonoid α} : dS u v = 0 ↔ u = v := by simp [dS]

@[simp, grind =]
theorem dPS_eq_zero_iff {α : Type*} {u v : FreeMonoid α} : dPS u v = 0 ↔ u = v := by
  rw [dPS_eq_enatTwoNegPow_min, enatTwoNegPow_eq_zero_iff, min_eq_top, lcp_eq_top_iff,
    lcs_eq_top_iff, and_self]

theorem dP_symm {α : Type*} (u v : FreeMonoid α) : dP u v = dP v u := by simp [dP, lcp_comm]
theorem dS_symm {α : Type*} (u v : FreeMonoid α) : dS u v = dS v u := by simp [dS, lcs_comm]
theorem dPS_symm {α : Type*} (u v : FreeMonoid α) : dPS u v = dPS v u := by
  simp [dPS, dP_symm, dS_symm]

@[simp]
theorem dPS_star {α : Type*} (u v : FreeMonoid α) : dPS (star u) (star v) = dPS u v := by
  rw [dPS, dP, dS, lcp_star, lcs_star, max_comm]; rfl

/-- Any nonempty word `w ≠ 1` has distance `1` from the empty word `1` in `dPS`. -/
theorem dPS_one_right_of_ne_one {α : Type*} {w : FreeMonoid α} (hw : w ≠ 1) : dPS w 1 = 1 := by
  simp [dPS, dP, dS, lcp_one_right_of_ne_one hw, lcs_one_right_of_ne_one hw]

/-- For every word `w`, `dPS w 1` takes values exclusively in `{0, 1}`. -/
theorem dPS_one_right_mem_pair {α : Type*} (w : FreeMonoid α) : dPS w 1 = 0 ∨ dPS w 1 = 1 := by
  by_cases hw : w = 1
  · subst hw; exact Or.inl (dPS_self 1)
  · exact Or.inr (dPS_one_right_of_ne_one hw)

/-- Ultrametric inequality for longest common prefixes on `FreeMonoid α`. -/
theorem min_lcp_le {α : Type*} (u v w : FreeMonoid α) :
    min (lcp u v) (lcp v w) ≤ lcp u w := by
  classical
  by_cases huv : u = v; · subst huv; simp
  by_cases hvw : v = w; · subst hvw; simp
  by_cases huw : u = w; · subst huw; simp
  simp only [lcp, huv, hvw, huw, ↓reduceIte]
  exact le_trans (le_min (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_le.mpr (min_le_right _ _)))
    (Nat.cast_le.mpr (List.min_commonPrefixLength_le u.toList v.toList w.toList))

/-- Ultrametric inequality for longest common suffixes on `FreeMonoid α`. -/
theorem min_lcs_le {α : Type*} (u v w : FreeMonoid α) :
    min (lcs u v) (lcs v w) ≤ lcs u w :=
  min_lcp_le (star u) (star v) (star w)

/-- Ultrametric triangle inequality for `dP`. -/
theorem dP_ultrametric {α : Type*} (u v w : FreeMonoid α) :
    dP u w ≤ max (dP u v) (dP v w) := by
  simpa only [dP, enatTwoNegPow_min] using enatTwoNegPow_antitone (min_lcp_le u v w)

/-- Ultrametric triangle inequality for `dS`. -/
theorem dS_ultrametric {α : Type*} (u v w : FreeMonoid α) :
    dS u w ≤ max (dS u v) (dS v w) := by
  simpa only [dS, enatTwoNegPow_min] using enatTwoNegPow_antitone (min_lcs_le u v w)

/-- Ultrametric property of the bidirectional metric `dPS`. -/
theorem dPS_ultrametric {α : Type*} (u v w : FreeMonoid α) :
    dPS u w ≤ max (dPS u v) (dPS v w) :=
  max_le ((dP_ultrametric u v w).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((dS_ultrametric u v w).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- Type wrapper equipping `FreeMonoid α` with the prefix ultrametric `dP`. -/
@[ext]
structure PrefixWord (α : Type*) where
  /-- Wrap a word in `FreeMonoid α` for the prefix metric. -/
  ofWord ::
  /-- Underlying word in `FreeMonoid α`. -/
  toWord : FreeMonoid α

@[simp]
theorem PrefixWord.toWord_ofWord {α : Type*} (w : FreeMonoid α) :
    (PrefixWord.ofWord w).toWord = w := rfl

@[simp]
theorem PrefixWord.ofWord_toWord {α : Type*} (x : PrefixWord α) :
    PrefixWord.ofWord x.toWord = x := rfl

/-- Metric space structure on `PrefixWord α` induced by `dP`. -/
noncomputable instance instMetricSpacePrefixWord (α : Type*) : MetricSpace (PrefixWord α) where
  dist x y := dP x.toWord y.toWord
  dist_self x := dP_self x.toWord
  dist_comm x y := dP_symm x.toWord y.toWord
  dist_triangle x y z := (dP_ultrametric x.toWord y.toWord z.toWord).trans
    (max_le_add_of_nonneg (dP_nonneg _ _) (dP_nonneg _ _))
  edist x y := ENNReal.ofReal (dP x.toWord y.toWord)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero h := PrefixWord.ext (dP_eq_zero_iff.mp h)

@[simp, grind =]
theorem PrefixWord.dist_eq {α : Type*} (x y : PrefixWord α) :
    dist x y = dP x.toWord y.toWord := rfl

/-- Ultrametric typeclass instance on `PrefixWord α`. -/
instance instIsUltrametricDistPrefixWord (α : Type*) : IsUltrametricDist (PrefixWord α) where
  dist_triangle_max x y z := dP_ultrametric x.toWord y.toWord z.toWord

/-- Type wrapper equipping `FreeMonoid α` with the bidirectional ultrametric `dPS`. -/
@[ext]
structure BidirectionalWord (α : Type*) where
  /-- Wrap a word in `FreeMonoid α` for the bidirectional metric. -/
  ofWord ::
  /-- Underlying word in `FreeMonoid α`. -/
  toWord : FreeMonoid α

@[simp]
theorem BidirectionalWord.toWord_ofWord {α : Type*} (w : FreeMonoid α) :
    (BidirectionalWord.ofWord w).toWord = w := rfl

@[simp]
theorem BidirectionalWord.ofWord_toWord {α : Type*} (x : BidirectionalWord α) :
    BidirectionalWord.ofWord x.toWord = x := rfl

/-- Metric space structure on `BidirectionalWord α` induced by `dPS`. -/
noncomputable instance instMetricSpaceBidirectionalWord (α : Type*) :
    MetricSpace (BidirectionalWord α) where
  dist x y := dPS x.toWord y.toWord
  dist_self x := dPS_self x.toWord
  dist_comm x y := dPS_symm x.toWord y.toWord
  dist_triangle x y z := (dPS_ultrametric x.toWord y.toWord z.toWord).trans
    (max_le_add_of_nonneg (dPS_nonneg _ _) (dPS_nonneg _ _))
  edist x y := ENNReal.ofReal (dPS x.toWord y.toWord)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero h := BidirectionalWord.ext (dPS_eq_zero_iff.mp h)

@[simp, grind =]
theorem BidirectionalWord.dist_eq {α : Type*} (x y : BidirectionalWord α) :
    dist x y = dPS x.toWord y.toWord := rfl

/-- Ultrametric typeclass instance on `BidirectionalWord α`. -/
instance instIsUltrametricDistBidirectionalWord (α : Type*) :
    IsUltrametricDist (BidirectionalWord α) where
  dist_triangle_max x y z := dPS_ultrametric x.toWord y.toWord z.toWord

/-- Super-min inequality for `lcp` under word concatenation. -/
theorem min_lcp_le_lcp_mul {α : Type*} (u₁ u₂ v₁ v₂ : FreeMonoid α) :
    min (lcp u₁ v₁) (lcp u₂ v₂) ≤ lcp (u₁ * u₂) (v₁ * v₂) := by
  by_cases h1 : u₁ = v₁
  · subst h1
    simp only [lcp_self, top_inf_eq]
    cases h2 : lcp u₂ v₂ using ENat.recTopCoe with
    | top => obtain rfl := lcp_eq_top_iff.mp h2; simp
    | coe k =>
      rcases natCast_le_lcp_iff.mp h2.ge with rfl | ⟨hku, hkv, hpref⟩
      · simp
      · refine le_trans (Nat.cast_le.mpr (Nat.le_add_left k u₁.toList.length)) ?_
        rw [natCast_le_lcp_iff]
        refine Or.inr ⟨by simp [hku], by simp [hkv], ?_⟩
        ext1
        have hpref' : u₂.toList.take k = v₂.toList.take k := congrArg FreeMonoid.toList hpref
        simp [List.take_append, hpref']
  · cases h1' : lcp u₁ v₁ using ENat.recTopCoe with
    | top => exact (h1 (lcp_eq_top_iff.mp h1')).elim
    | coe k =>
      refine (min_le_left _ _).trans ?_
      rcases natCast_le_lcp_iff.mp h1'.ge with rfl | ⟨hku, hkv, hpref⟩
      · exact (h1 rfl).elim
      · rw [natCast_le_lcp_iff]
        exact Or.inr ⟨hku.trans (by simp), hkv.trans (by simp), by
          rw [wordPrefix_mul_of_le_length u₂ hku, wordPrefix_mul_of_le_length v₂ hkv, hpref]⟩

/-- Super-min inequality for `lcs` under word concatenation. -/
theorem min_lcs_le_lcs_mul {α : Type*} (u₁ u₂ v₁ v₂ : FreeMonoid α) :
    min (lcs u₁ v₁) (lcs u₂ v₂) ≤ lcs (u₁ * u₂) (v₁ * v₂) := by
  simp only [lcs_def, star_mul]
  rw [min_comm]
  exact min_lcp_le_lcp_mul (star u₂) (star u₁) (star v₂) (star v₁)

/-- Strong subadditivity (ultrametric non-expansiveness) of `dPS` under concatenation. -/
theorem dPS_mul_le_max {α : Type*} (u₁ u₂ v₁ v₂ : FreeMonoid α) :
    dPS (u₁ * u₂) (v₁ * v₂) ≤ max (dPS u₁ v₁) (dPS u₂ v₂) := by
  have hP : dP (u₁ * u₂) (v₁ * v₂) ≤ max (dP u₁ v₁) (dP u₂ v₂) := by
    simpa only [dP, enatTwoNegPow_min] using
      enatTwoNegPow_antitone (min_lcp_le_lcp_mul u₁ u₂ v₁ v₂)
  have hS : dS (u₁ * u₂) (v₁ * v₂) ≤ max (dS u₁ v₁) (dS u₂ v₂) := by
    simpa only [dS, enatTwoNegPow_min] using
      enatTwoNegPow_antitone (min_lcs_le_lcs_mul u₁ u₂ v₁ v₂)
  exact max_le (hP.trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    (hS.trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-! ### 3. Moderate word nets and negligible word nets -/

/-- A net of words `w : Ioc01 → FreeMonoid α` is moderate if its word length grows at most
polynomially in `ε⁻¹` as `ε → 0⁺`. -/
def IsModerateWordNet {α : Type*} (w : Ioc01 → FreeMonoid α) : Prop :=
  ∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
    ((w ε).toList.length : ℝ) ≤ C * (ε : ℝ) ^ (-(N : ℤ))

theorem isModerateWordNet_def {α : Type*} (w : Ioc01 → FreeMonoid α) :
    IsModerateWordNet w =
      (∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ((w ε).toList.length : ℝ) ≤ C * (ε : ℝ) ^ (-(N : ℤ))) := rfl

@[grind =]
theorem isModerateWordNet_iff {α : Type*} {w : Ioc01 → FreeMonoid α} :
    IsModerateWordNet w ↔
      ∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ((w ε).toList.length : ℝ) ≤ C * (ε : ℝ) ^ (-(N : ℤ)) := Iff.rfl

@[simp]
theorem isModerateWordNet_one {α : Type*} : IsModerateWordNet (1 : Ioc01 → FreeMonoid α) :=
  ⟨0, 1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by simp⟩

@[simp]
theorem isModerateWordNet_const {α : Type*} (w : FreeMonoid α) :
    IsModerateWordNet (fun _ : Ioc01 ↦ w) :=
  ⟨0, (w.toList.length : ℝ) + 1, by positivity, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Moderate word nets are closed under pointwise concatenation. -/
theorem IsModerateWordNet.mul {α : Type*} {u v : Ioc01 → FreeMonoid α}
    (hu : IsModerateWordNet u) (hv : IsModerateWordNet v) :
    IsModerateWordNet (u * v) := by
  obtain ⟨N₁, C₁, hC₁, ε₁, hε₁, h₁⟩ := hu
  obtain ⟨N₂, C₂, hC₂, ε₂, hε₂, h₂⟩ := hv
  refine ⟨max N₁ N₂, C₁ + C₂, add_pos hC₁ hC₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  have hu' := h₁ ε (hε.trans_le (min_le_left _ _))
  have hv' := h₂ ε (hε.trans_le (min_le_right _ _))
  have hp1 : (ε : ℝ) ^ (-(N₁ : ℤ)) ≤ (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ (inv_ge_one ε) (le_max_left N₁ N₂)
  have hp2 : (ε : ℝ) ^ (-(N₂ : ℤ)) ≤ (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ (inv_ge_one ε) (le_max_right N₁ N₂)
  simp only [Pi.mul_apply, FreeMonoid.toList_mul, List.length_append, Nat.cast_add]
  calc
    ((u ε).toList.length : ℝ) + ((v ε).toList.length : ℝ)
      ≤ C₁ * (ε : ℝ) ^ (-(N₁ : ℤ)) + C₂ * (ε : ℝ) ^ (-(N₂ : ℤ)) := add_le_add hu' hv'
    _ ≤ C₁ * (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) + C₂ * (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hp1 hC₁.le) (mul_le_mul_of_nonneg_left hp2 hC₂.le)
    _ = (C₁ + C₂) * (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) := (add_mul _ _ _).symm

/-- Moderate word nets are closed under pointwise word reversal. -/
theorem IsModerateWordNet.star {α : Type*} {w : Ioc01 → FreeMonoid α}
    (hw : IsModerateWordNet w) : IsModerateWordNet (fun ε ↦ star (w ε)) := by
  simpa only [IsModerateWordNet, length_toList_star] using hw

@[simp]
theorem isModerateWordNet_star_iff {α : Type*} {w : Ioc01 → FreeMonoid α} :
    IsModerateWordNet (fun ε ↦ star (w ε)) ↔ IsModerateWordNet w :=
  ⟨fun h ↦ by simpa using h.star, IsModerateWordNet.star⟩

/-- Any net whose length is eventually bounded by `k * invWindow ε + c` is moderate. -/
theorem isModerateWordNet_of_eventually_length_le_invWindow {α : Type*}
    {w : Ioc01 → FreeMonoid α} (k c : ℕ)
    (h : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → (w ε).toList.length ≤ k * invWindow ε + c) :
    IsModerateWordNet w := by
  obtain ⟨ε₀, hε₀, hlen⟩ := h
  refine ⟨1, (k : ℝ) + (c : ℝ) + 1, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hw : ((w ε).toList.length : ℝ) ≤ (k : ℝ) * (invWindow ε : ℝ) + (c : ℝ) := by
    exact_mod_cast hlen ε hε
  simp only [Nat.cast_one, zpow_neg_one]
  calc
    ((w ε).toList.length : ℝ) ≤ (k : ℝ) * (invWindow ε : ℝ) + (c : ℝ) := hw
    _ ≤ (k : ℝ) * (ε : ℝ)⁻¹ + (c : ℝ) * (ε : ℝ)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left (invWindow_le_inv ε) (Nat.cast_nonneg k))
        (by simpa using mul_le_mul_of_nonneg_left (inv_ge_one ε) (Nat.cast_nonneg c))
    _ ≤ ((k : ℝ) + (c : ℝ) + 1) * (ε : ℝ)⁻¹ := by
      have : 0 ≤ (ε : ℝ)⁻¹ := inv_nonneg.mpr (Ioc01.coe_nonneg ε)
      nlinarith

/-- Any net satisfying `(w ε).toList.length ≤ k * invWindow ε + c` for all `ε` is moderate. -/
theorem isModerateWordNet_of_length_le_invWindow {α : Type*} {w : Ioc01 → FreeMonoid α}
    (k c : ℕ) (h : ∀ ε : Ioc01, (w ε).toList.length ≤ k * invWindow ε + c) :
    IsModerateWordNet w :=
  isModerateWordNet_of_eventually_length_le_invWindow k c ⟨1, zero_lt_one, fun ε _ ↦ h ε⟩

/-- Submonoid `ℰ_M(α^*)` of moderate word nets inside `Ioc01 → FreeMonoid α`. -/
def moderateWordSubmonoid (α : Type*) : Submonoid (Ioc01 → FreeMonoid α) where
  carrier := {w | IsModerateWordNet w}
  one_mem' := isModerateWordNet_one
  mul_mem' := IsModerateWordNet.mul

@[simp, grind =]
theorem mem_moderateWordSubmonoid_iff {α : Type*} {w : Ioc01 → FreeMonoid α} :
    w ∈ moderateWordSubmonoid α ↔ IsModerateWordNet w := Iff.rfl

/-- Type of moderate nets of words `ℰ_M(α^*)`. -/
abbrev ModerateWordNet (α : Type*) : Type _ := ↥(moderateWordSubmonoid α)

@[simp]
theorem ModerateWordNet.one_apply {α : Type*} (ε : Ioc01) :
    (1 : ModerateWordNet α).1 ε = 1 := rfl

@[simp, grind =]
theorem ModerateWordNet.mul_apply {α : Type*} (u v : ModerateWordNet α) (ε : Ioc01) :
    (u * v).1 ε = u.1 ε * v.1 ε := rfl

@[simp, grind =]
theorem ModerateWordNet.pow_apply {α : Type*} (u : ModerateWordNet α) (n : ℕ) (ε : Ioc01) :
    (u ^ n).1 ε = u.1 ε ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

/-- Pointwise word reversal makes `ModerateWordNet α` a `StarMul` monoid. -/
instance instStarMulModerateWordNet (α : Type*) : StarMul (ModerateWordNet α) where
  star w := ⟨fun ε ↦ star (w.1 ε), w.2.star⟩
  star_involutive w := Subtype.ext (funext fun ε ↦ star_star (w.1 ε))
  star_mul u v := Subtype.ext (funext fun ε ↦ star_mul (u.1 ε) (v.1 ε))

@[simp, grind =]
theorem ModerateWordNet.star_apply {α : Type*} (w : ModerateWordNet α) (ε : Ioc01) :
    (star w).1 ε = star (w.1 ε) := rfl

/-- Constant moderate word net `(w)_ε` associated to a finite word `w ∈ FreeMonoid α`. -/
def constModerateNet {α : Type*} (w : FreeMonoid α) : ModerateWordNet α :=
  ⟨fun _ ↦ w, isModerateWordNet_const w⟩

@[simp, grind =]
theorem constModerateNet_apply {α : Type*} (w : FreeMonoid α) (ε : Ioc01) :
    (constModerateNet w).1 ε = w := rfl

@[simp]
theorem constModerateNet_one {α : Type*} : constModerateNet (1 : FreeMonoid α) = 1 := rfl

@[simp]
theorem constModerateNet_mul {α : Type*} (u v : FreeMonoid α) :
    constModerateNet (u * v) = constModerateNet u * constModerateNet v := rfl

@[simp]
theorem constModerateNet_star {α : Type*} (w : FreeMonoid α) :
    constModerateNet (star w) = star (constModerateNet w) := rfl

/-- Canonical monoid homomorphism embedding `FreeMonoid α` as constant moderate word nets. -/
def constModerateNetHom {α : Type*} : FreeMonoid α →* ModerateWordNet α where
  toFun := constModerateNet
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem constModerateNetHom_apply {α : Type*} (w : FreeMonoid α) :
    constModerateNetHom w = constModerateNet w := rfl

/-- A moderate word net `w` is negligible (`w ∈ 𝒩(α^*)`) if `dPS (w ε) 1 = O(ε^m)` for every
`m : ℕ` as `ε → 0⁺`. -/
def IsNegligibleWordNet {α : Type*} (w : ModerateWordNet α) : Prop :=
  ∀ m : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → dPS (w.1 ε) 1 ≤ C * (ε : ℝ) ^ m

theorem isNegligibleWordNet_def {α : Type*} (w : ModerateWordNet α) :
    IsNegligibleWordNet w =
      (∀ m : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        dPS (w.1 ε) 1 ≤ C * (ε : ℝ) ^ m) := rfl

@[grind =]
theorem isNegligibleWordNet_iff {α : Type*} {w : ModerateWordNet α} :
    IsNegligibleWordNet w ↔
      ∀ m : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        dPS (w.1 ε) 1 ≤ C * (ε : ℝ) ^ m := Iff.rfl

/-- Characterization of negligible word nets: because `dPS w 1 ∈ {0, 1}`, a moderate net is
negligible if and only if it is eventually equal to the empty word `1`. -/
theorem isNegligibleWordNet_iff_eventually_one {α : Type*} {w : ModerateWordNet α} :
    IsNegligibleWordNet w ↔ ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → w.1 ε = 1 := by
  constructor
  · intro h
    obtain ⟨C, hC, ε₁, hε₁, h1⟩ := h 1
    refine ⟨min ε₁ (1 / C), lt_min hε₁ (one_div_pos.mpr hC), fun ε hε ↦ ?_⟩
    have hd : dPS (w.1 ε) 1 < 1 :=
      calc
        dPS (w.1 ε) 1 ≤ C * (ε : ℝ) ^ 1 := h1 ε (hε.trans_le (min_le_left _ _))
        _ = C * (ε : ℝ) := by rw [pow_one]
        _ < C * (1 / C) := mul_lt_mul_of_pos_left (hε.trans_le (min_le_right _ _)) hC
        _ = 1 := mul_one_div_cancel hC.ne'
    rcases dPS_one_right_mem_pair (w.1 ε) with h0 | h1'
    · exact dPS_eq_zero_iff.mp h0
    · linarith
  · rintro ⟨ε₀, hε₀, hev⟩ m
    refine ⟨1, zero_lt_one, ε₀, hε₀, fun ε hε ↦ ?_⟩
    rw [hev ε hε, dPS_self]
    exact mul_nonneg zero_le_one (pow_nonneg (Ioc01.coe_nonneg ε) m)

/-- Submonoid `𝒩(α^*)` of negligible word nets inside `ModerateWordNet α`. -/
def negligibleWordSubmonoid (α : Type*) : Submonoid (ModerateWordNet α) where
  carrier := {w | IsNegligibleWordNet w}
  one_mem' := isNegligibleWordNet_iff_eventually_one.mpr ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩
  mul_mem' {u v} hu hv := by
    obtain ⟨ε₁, hε₁, hu'⟩ := isNegligibleWordNet_iff_eventually_one.mp hu
    obtain ⟨ε₂, hε₂, hv'⟩ := isNegligibleWordNet_iff_eventually_one.mp hv
    exact isNegligibleWordNet_iff_eventually_one.mpr ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ by
      simp [hu' ε (hε.trans_le (min_le_left _ _)), hv' ε (hε.trans_le (min_le_right _ _))]⟩

@[simp, grind =]
theorem mem_negligibleWordSubmonoid_iff {α : Type*} {w : ModerateWordNet α} :
    w ∈ negligibleWordSubmonoid α ↔ IsNegligibleWordNet w := Iff.rfl

/-! ### 4. Asymptotic equivalence, benchmarks, generalized monoid, and simplified moulds -/

/-- Asymptotic equivalence `u ~ v` of moderate word nets: for every `m : ℕ`, both `lcp` and `lcs`
eventually exceed `m * log₂(1 / ε)`. -/
def AsymptoticWordEquiv {α : Type*} (u v : ModerateWordNet α) : Prop :=
  ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
    ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) ≤
      ((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal)

theorem asymptoticWordEquiv_def {α : Type*} (u v : ModerateWordNet α) :
    AsymptoticWordEquiv u v =
      (∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) ≤
          ((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal)) := rfl

@[grind =]
theorem asymptoticWordEquiv_iff {α : Type*} {u v : ModerateWordNet α} :
    AsymptoticWordEquiv u v ↔
      ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) ≤
          ((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal) := Iff.rfl

/-- Reformulation of `AsymptoticWordEquiv` via unit-constant power bounds `dPS ≤ ε^m`. -/
theorem asymptoticWordEquiv_iff_dPS_le_pow {α : Type*} {u v : ModerateWordNet α} :
    AsymptoticWordEquiv u v ↔
      ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → dPS (u.1 ε) (v.1 ε) ≤ (ε : ℝ) ^ m := by
  simp only [AsymptoticWordEquiv, dPS_le_pow_iff]

/-- Equivalence of `AsymptoticWordEquiv` with rapid decay `dPS (u ε) (v ε) ≤ C_m * ε^m`. -/
theorem asymptoticWordEquiv_iff_bigO {α : Type*} {u v : ModerateWordNet α} :
    AsymptoticWordEquiv u v ↔
      ∀ m : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        dPS (u.1 ε) (v.1 ε) ≤ C * (ε : ℝ) ^ m := by
  rw [asymptoticWordEquiv_iff_dPS_le_pow]
  refine ⟨fun h m ↦ let ⟨ε₀, hε₀, hm⟩ := h m
    ⟨1, zero_lt_one, ε₀, hε₀, fun ε hε ↦ by simpa using hm ε hε⟩, fun h m ↦ ?_⟩
  obtain ⟨C, hC, ε₁, hε₁, hm⟩ := h (m + 1)
  refine ⟨min ε₁ (1 / C), lt_min hε₁ (one_div_pos.mpr hC), fun ε hε ↦ ?_⟩
  have hCε : C * (ε : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hε.le.trans (min_le_right _ _)) hC.le).trans
      (mul_one_div_cancel hC.ne').le
  calc
    dPS (u.1 ε) (v.1 ε) ≤ C * (ε : ℝ) ^ (m + 1) := hm ε (hε.trans_le (min_le_left _ _))
    _ = C * (ε : ℝ) * (ε : ℝ) ^ m := by rw [pow_succ', ← mul_assoc]
    _ ≤ 1 * (ε : ℝ) ^ m := mul_le_mul_of_nonneg_right hCε (pow_nonneg (Ioc01.coe_nonneg ε) m)
    _ = (ε : ℝ) ^ m := one_mul _

/-- Bridge from `AsymptoticWordEquiv` to `Asymptotics.IsBigO` along `atZeroIoc`. -/
theorem asymptoticWordEquiv_iff_isBigO {α : Type*} {u v : ModerateWordNet α} :
    AsymptoticWordEquiv u v ↔
      ∀ m : ℕ, Asymptotics.IsBigO atZeroIoc
        (fun ε ↦ dPS (u.1 ε) (v.1 ε)) (fun ε ↦ (ε : ℝ) ^ m) := by
  rw [asymptoticWordEquiv_iff_bigO]
  refine forall_congr' fun m ↦ ?_
  rw [Asymptotics.isBigO_iff']
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  rw [eventually_atZeroIoc_iff]
  refine exists_congr fun ε₀ ↦ and_congr_right fun _ ↦ forall_congr' fun ε ↦ imp_congr_right
    fun _ ↦ ?_
  rw [Real.norm_of_nonneg (dPS_nonneg _ _), Real.norm_of_nonneg (pow_nonneg (Ioc01.coe_nonneg ε) m)]

/-- Base invariance of asymptotic equivalence: replacing `log₂` by `log_c` for any `c > 1`
defines the exact same equivalence relation on moderate word nets. -/
theorem asymptoticWordEquiv_iff_logb {α : Type*} {c : ℝ} (hc : 1 < c)
    {u v : ModerateWordNet α} :
    AsymptoticWordEquiv u v ↔
      ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ((m : ℝ) * Real.logb c (1 / (ε : ℝ)) : EReal) ≤
          ((min (lcp (u.1 ε) (v.1 ε)) (lcs (u.1 ε) (v.1 ε)) : ℕ∞) : EReal) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogc : 0 < Real.log c := Real.log_pos hc
  constructor
  · intro h m
    let k : ℕ := ⌈(m : ℝ) * (Real.log 2 / Real.log c)⌉₊
    obtain ⟨ε₀, hε₀, hk⟩ := h k
    refine ⟨ε₀, hε₀, fun ε hε ↦ le_trans ?_ (hk ε hε)⟩
    have hle : (m : ℝ) * Real.logb c (1 / (ε : ℝ)) ≤ (k : ℝ) * Real.logb 2 (1 / (ε : ℝ)) := by
      have hconv : Real.logb c (1 / (ε : ℝ)) =
          Real.log 2 / Real.log c * Real.logb 2 (1 / (ε : ℝ)) := by
        simp only [Real.logb]; field_simp [hlog2.ne', hlogc.ne']
      rw [hconv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (logb_two_one_div_nonneg ε)
    exact_mod_cast hle
  · intro h m
    let k : ℕ := ⌈(m : ℝ) * (Real.log c / Real.log 2)⌉₊
    obtain ⟨ε₀, hε₀, hk⟩ := h k
    refine ⟨ε₀, hε₀, fun ε hε ↦ le_trans ?_ (hk ε hε)⟩
    have hle : (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (k : ℝ) * Real.logb c (1 / (ε : ℝ)) := by
      have hconv : Real.logb 2 (1 / (ε : ℝ)) =
          Real.log c / Real.log 2 * Real.logb c (1 / (ε : ℝ)) := by
        simp only [Real.logb]; field_simp [hlog2.ne', hlogc.ne']
      rw [hconv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.logb_nonneg hc (one_div_ge_one ε))
    exact_mod_cast hle

/-- Reflexivity of `AsymptoticWordEquiv`. -/
theorem AsymptoticWordEquiv.refl {α : Type*} (u : ModerateWordNet α) :
    AsymptoticWordEquiv u u := fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Symmetry of `AsymptoticWordEquiv`. -/
theorem AsymptoticWordEquiv.symm {α : Type*} {u v : ModerateWordNet α}
    (h : AsymptoticWordEquiv u v) : AsymptoticWordEquiv v u := by
  rw [asymptoticWordEquiv_iff_dPS_le_pow] at h ⊢
  simpa only [dPS_symm] using h

/-- Transitivity of `AsymptoticWordEquiv` via the ultrametric inequality for `dPS`. -/
theorem AsymptoticWordEquiv.trans {α : Type*} {u v w : ModerateWordNet α}
    (huv : AsymptoticWordEquiv u v) (hvw : AsymptoticWordEquiv v w) :
    AsymptoticWordEquiv u w := by
  rw [asymptoticWordEquiv_iff_dPS_le_pow] at huv hvw ⊢
  intro m
  obtain ⟨ε₁, hε₁, h₁⟩ := huv m
  obtain ⟨ε₂, hε₂, h₂⟩ := hvw m
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ (dPS_ultrametric _ _ _).trans
    (max_le (h₁ ε (hε.trans_le (min_le_left _ _))) (h₂ ε (hε.trans_le (min_le_right _ _))))⟩

/-- `AsymptoticWordEquiv` is an equivalence relation on `ModerateWordNet α`. -/
theorem asymptoticWordEquiv_equivalence (α : Type*) :
    Equivalence (AsymptoticWordEquiv (α := α)) :=
  ⟨AsymptoticWordEquiv.refl, AsymptoticWordEquiv.symm, AsymptoticWordEquiv.trans⟩

/-- Compatibility of `AsymptoticWordEquiv` with pointwise word concatenation. -/
theorem AsymptoticWordEquiv.mul {α : Type*} {u₁ u₂ v₁ v₂ : ModerateWordNet α}
    (h₁ : AsymptoticWordEquiv u₁ v₁) (h₂ : AsymptoticWordEquiv u₂ v₂) :
    AsymptoticWordEquiv (u₁ * u₂) (v₁ * v₂) := by
  rw [asymptoticWordEquiv_iff_dPS_le_pow] at h₁ h₂ ⊢
  intro m
  obtain ⟨ε₁, hε₁, hm₁⟩ := h₁ m
  obtain ⟨ε₂, hε₂, hm₂⟩ := h₂ m
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ (dPS_mul_le_max _ _ _ _).trans
    (max_le (hm₁ ε (hε.trans_le (min_le_left _ _))) (hm₂ ε (hε.trans_le (min_le_right _ _))))⟩

/-- Compatibility of `AsymptoticWordEquiv` with word reversal `star`. -/
theorem AsymptoticWordEquiv.star {α : Type*} {u v : ModerateWordNet α}
    (h : AsymptoticWordEquiv u v) : AsymptoticWordEquiv (star u) (star v) := by
  rw [asymptoticWordEquiv_iff_dPS_le_pow] at h ⊢
  simpa only [ModerateWordNet.star_apply, dPS_star] using h

@[simp]
theorem asymptoticWordEquiv_star_iff {α : Type*} {u v : ModerateWordNet α} :
    AsymptoticWordEquiv (star u) (star v) ↔ AsymptoticWordEquiv u v :=
  ⟨fun h ↦ by simpa using h.star, AsymptoticWordEquiv.star⟩

/-- Multiplicative congruence on `ModerateWordNet α` induced by `AsymptoticWordEquiv`. -/
def asymptoticWordCon (α : Type*) : Con (ModerateWordNet α) where
  r := AsymptoticWordEquiv
  iseqv := asymptoticWordEquiv_equivalence α
  mul' := AsymptoticWordEquiv.mul

@[simp, grind =]
theorem asymptoticWordCon_rel {α : Type*} {u v : ModerateWordNet α} :
    asymptoticWordCon α u v ↔ AsymptoticWordEquiv u v := Iff.rfl

/-- Moderate word net `ε ↦ (of a) ^ (k * invWindow ε)` of polynomial length growth. -/
noncomputable def invWindowPowNet {α : Type*} (a : α) (k : ℕ) : ModerateWordNet α :=
  ⟨fun ε ↦ FreeMonoid.of a ^ (k * invWindow ε),
    isModerateWordNet_of_length_le_invWindow k 0 fun _ ↦ by simp [toList_of_pow]⟩

@[simp, grind =]
theorem invWindowPowNet_apply {α : Type*} (a : α) (k : ℕ) (ε : Ioc01) :
    (invWindowPowNet a k).1 ε = FreeMonoid.of a ^ (k * invWindow ε) := rfl

/-- Moderate word net `ε ↦ (of a) ^ (k * logWindow ε)` of logarithmic length growth. -/
noncomputable def logWindowPowNet {α : Type*} (a : α) (k : ℕ) : ModerateWordNet α :=
  ⟨fun ε ↦ FreeMonoid.of a ^ (k * logWindow ε), by
    obtain ⟨ε₀, hε₀, h⟩ := exists_mul_logb_le_invWindow 1
    refine isModerateWordNet_of_eventually_length_le_invWindow k 0 ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    have hreal : (logWindow ε : ℝ) ≤ (invWindow ε : ℝ) :=
      (logWindow_le_logb ε).trans (by simpa using h ε hε)
    have hle : logWindow ε ≤ invWindow ε := Nat.cast_le.mp hreal
    simpa [toList_of_pow] using Nat.mul_le_mul_left k hle⟩

@[simp, grind =]
theorem logWindowPowNet_apply {α : Type*} (a : α) (k : ℕ) (ε : Ioc01) :
    (logWindowPowNet a k).1 ε = FreeMonoid.of a ^ (k * logWindow ε) := rfl

/-- Middle-letter indifference: `a^{L(ε)} b a^{L(ε)} ~ a^{L(ε)} c a^{L(ε)}`. -/
theorem asymptoticWordEquiv_middle_letter {α : Type*} (a b c : α) :
    AsymptoticWordEquiv
      (invWindowPowNet a 1 * constModerateNet (FreeMonoid.of b) * invWindowPowNet a 1)
      (invWindowPowNet a 1 * constModerateNet (FreeMonoid.of c) * invWindowPowNet a 1) := by
  intro m
  obtain ⟨ε₀, hε₀, hm⟩ := exists_mul_logb_le_invWindow m
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hpref : (invWindow ε : ℕ∞) ≤
      lcp (FreeMonoid.of a ^ invWindow ε * (FreeMonoid.of b * FreeMonoid.of a ^ invWindow ε))
        (FreeMonoid.of a ^ invWindow ε * (FreeMonoid.of c * FreeMonoid.of a ^ invWindow ε)) := by
    simpa [toList_of_pow] using length_le_lcp_mul_right (FreeMonoid.of a ^ invWindow ε)
      (FreeMonoid.of b * FreeMonoid.of a ^ invWindow ε)
      (FreeMonoid.of c * FreeMonoid.of a ^ invWindow ε)
  have hsuf : (invWindow ε : ℕ∞) ≤
      lcs (FreeMonoid.of a ^ invWindow ε * FreeMonoid.of b * FreeMonoid.of a ^ invWindow ε)
        (FreeMonoid.of a ^ invWindow ε * FreeMonoid.of c * FreeMonoid.of a ^ invWindow ε) := by
    simpa [toList_of_pow] using length_le_lcs_mul_left
      (FreeMonoid.of a ^ invWindow ε * FreeMonoid.of b)
      (FreeMonoid.of a ^ invWindow ε * FreeMonoid.of c) (FreeMonoid.of a ^ invWindow ε)
  have hm' : ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) ≤
      (((invWindow ε : ℕ) : ℕ∞) : EReal) :=
    (ereal_le_enat_natCast_iff (by simp)).mpr (hm ε hε)
  simp only [ModerateWordNet.mul_apply, invWindowPowNet_apply, constModerateNet_apply, one_mul]
  exact hm'.trans (enat_coe_ereal_le_iff.mpr (le_min (by simpa [mul_assoc] using hpref) hsuf))

/-- End-letter sensitivity: for `a ≠ b`, `a^{L(ε)}` is not asymptotically equivalent to
`a^{L(ε)} b`. -/
theorem not_asymptoticWordEquiv_end_letter {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ AsymptoticWordEquiv (invWindowPowNet a 1)
      (invWindowPowNet a 1 * constModerateNet (FreeMonoid.of b)) := by
  intro h
  obtain ⟨ε₀, hε₀, h1⟩ := h 1
  let ε : Ioc01 := smallIoc01 hε₀ (1 / 2) (by norm_num) (by norm_num)
  have hlt1 : (ε : ℝ) < 1 :=
    (smallIoc01_le_const hε₀ (by norm_num) (by norm_num)).trans_lt (by norm_num)
  have hlcs : lcs (FreeMonoid.of a ^ invWindow ε)
      (FreeMonoid.of a ^ invWindow ε * FreeMonoid.of b) = 0 := by
    have hL : invWindow ε = (invWindow ε - 1) + 1 := (Nat.sub_add_cancel (one_le_invWindow ε)).symm
    conv_lhs => rw [hL, pow_succ]
    exact lcs_mul_of_eq_zero_of_ne hab _ _
  have hbound := h1 ε (smallIoc01_lt hε₀ (by norm_num) (by norm_num))
  simp only [ModerateWordNet.mul_apply, invWindowPowNet_apply, constModerateNet_apply, one_mul,
    hlcs, min_zero] at hbound
  have h0 : (((0 : ℕ∞) : EReal)) = (((0 : ℕ) : ℕ∞) : EReal) := rfl
  rw [h0] at hbound
  have hbound' : ((1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ ((0 : ℕ) : ℝ) :=
    (ereal_le_enat_natCast_iff (r := ((1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ))) rfl).mp hbound
  push_cast at hbound'
  linarith [logb_two_one_div_pos_of_lt_one hlt1]

/-- Polynomial length doubling: `a^{L(ε)} ~ a^{2 L(ε)}`. -/
theorem asymptoticWordEquiv_invWindow_double {α : Type*} (a : α) :
    AsymptoticWordEquiv (invWindowPowNet a 1) (invWindowPowNet a 2) := by
  intro m
  obtain ⟨ε₀, hε₀, hm⟩ := exists_mul_logb_le_invWindow m
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hne : invWindow ε ≠ 2 * invWindow ε := by have := invWindow_pos ε; omega
  have hmin : min (invWindow ε) (2 * invWindow ε) = invWindow ε := by omega
  simp only [invWindowPowNet_apply, one_mul, lcp_pow_single hne, lcs_pow_single hne, min_self,
    hmin]
  exact (ereal_le_enat_natCast_iff (by simp)).mpr (hm ε hε)

/-- Logarithmic non-doubling: `a^{N₀(ε)}` is not asymptotically equivalent to `a^{2 N₀(ε)}`. -/
theorem not_asymptoticWordEquiv_logWindow_double {α : Type*} (a : α) :
    ¬ AsymptoticWordEquiv (logWindowPowNet a 1) (logWindowPowNet a 2) := by
  intro h
  obtain ⟨ε₀, hε₀, h2⟩ := h 2
  let ε : Ioc01 := smallIoc01 hε₀ (1 / 4) (by norm_num) (by norm_num)
  have hle4 : (ε : ℝ) ≤ 1 / 4 := smallIoc01_le_const hε₀ (by norm_num) (by norm_num)
  have hdiv4 : (4 : ℝ) ≤ 1 / (ε : ℝ) := (le_div_iff₀ (Ioc01.coe_pos ε)).mpr (by linarith)
  have hlog2 : 2 ≤ Real.logb 2 (1 / (ε : ℝ)) := by
    have hmono := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 4) hdiv4
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hval : Real.logb 2 4 = 2 := by
      rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    linarith
  have hP2 : 2 ≤ logWindow ε := Nat.le_floor (by exact_mod_cast hlog2)
  have hne : logWindow ε ≠ 2 * logWindow ε := by omega
  have hmin : min (logWindow ε) (2 * logWindow ε) = logWindow ε := by omega
  have hbound := h2 ε (smallIoc01_lt hε₀ (by norm_num) (by norm_num))
  simp only [logWindowPowNet_apply, one_mul, lcp_pow_single hne, lcs_pow_single hne, min_self,
    hmin] at hbound
  have hbound' : ((2 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (logWindow ε : ℝ) :=
    (ereal_le_enat_natCast_iff (by simp)).mp hbound
  push_cast at hbound'
  linarith [logWindow_le_logb ε]

/-- Characterization of the equivalence class of the empty net `1`: `w ~ 1` if and only if `w`
is negligible. -/
theorem asymptoticWordEquiv_one_iff_isNegligible {α : Type*} {w : ModerateWordNet α} :
    AsymptoticWordEquiv w 1 ↔ IsNegligibleWordNet w := by
  simp only [asymptoticWordEquiv_iff_bigO, IsNegligibleWordNet, ModerateWordNet.one_apply]

/-- Generalized monoid of words `widetilde(α^*) = ℰ_M(α^*) / ~`. -/
def GeneralizedWordMonoid (α : Type*) : Type _ := (asymptoticWordCon α).Quotient

/-- Monoid structure on `GeneralizedWordMonoid α` induced by pointwise word concatenation. -/
instance instMonoidGeneralizedWordMonoid (α : Type*) : Monoid (GeneralizedWordMonoid α) :=
  inferInstanceAs (Monoid (asymptoticWordCon α).Quotient)

/-- Default identity element on `GeneralizedWordMonoid α`. -/
instance instInhabitedGeneralizedWordMonoid (α : Type*) : Inhabited (GeneralizedWordMonoid α) :=
  ⟨1⟩

/-- Canonical quotient monoid homomorphism `ModerateWordNet α →* GeneralizedWordMonoid α`. -/
def mkGeneralizedWord {α : Type*} : ModerateWordNet α →* GeneralizedWordMonoid α :=
  (asymptoticWordCon α).mk'

theorem mkGeneralizedWord_def {α : Type*} :
    (mkGeneralizedWord (α := α)) = (asymptoticWordCon α).mk' := rfl

/-- Every element of `GeneralizedWordMonoid α` is represented by a moderate word net. -/
theorem mkGeneralizedWord_surjective {α : Type*} :
    Function.Surjective (mkGeneralizedWord (α := α)) := Con.mk'_surjective

/-- Induction principle for `GeneralizedWordMonoid α` along `mkGeneralizedWord`. -/
theorem GeneralizedWordMonoid.ind {α : Type*} {motive : GeneralizedWordMonoid α → Prop}
    (mk : ∀ u : ModerateWordNet α, motive (mkGeneralizedWord u))
    (x : GeneralizedWordMonoid α) : motive x :=
  Quotient.inductionOn' x mk

/-- Descend a function on `ModerateWordNet α` invariant under `AsymptoticWordEquiv` to
`GeneralizedWordMonoid α`. -/
def GeneralizedWordMonoid.lift {α β : Type*} (f : ModerateWordNet α → β)
    (hf : ∀ u v, AsymptoticWordEquiv u v → f u = f v) : GeneralizedWordMonoid α → β :=
  fun x ↦ Con.liftOn x f hf

@[simp, grind =]
theorem GeneralizedWordMonoid.lift_mk {α β : Type*} (f : ModerateWordNet α → β)
    (hf : ∀ u v, AsymptoticWordEquiv u v → f u = f v) (u : ModerateWordNet α) :
    GeneralizedWordMonoid.lift f hf (mkGeneralizedWord u) = f u := rfl

/-- Descend a monoid homomorphism on `ModerateWordNet α` invariant under `AsymptoticWordEquiv`
to `GeneralizedWordMonoid α`. -/
def GeneralizedWordMonoid.liftMonoidHom {α M : Type*} [Monoid M] (f : ModerateWordNet α →* M)
    (hf : ∀ u v, AsymptoticWordEquiv u v → f u = f v) : GeneralizedWordMonoid α →* M :=
  (asymptoticWordCon α).lift f fun _ _ h ↦ hf _ _ h

@[simp, grind =]
theorem GeneralizedWordMonoid.liftMonoidHom_mk {α M : Type*} [Monoid M]
    (f : ModerateWordNet α →* M) (hf : ∀ u v, AsymptoticWordEquiv u v → f u = f v)
    (u : ModerateWordNet α) :
    GeneralizedWordMonoid.liftMonoidHom f hf (mkGeneralizedWord u) = f u := rfl

/-- Exactness of `mkGeneralizedWord`: two moderate nets define the same generalized word if and
only if they are asymptotically equivalent. -/
@[simp, grind =]
theorem mkGeneralizedWord_eq_iff {α : Type*} {u v : ModerateWordNet α} :
    mkGeneralizedWord u = mkGeneralizedWord v ↔ AsymptoticWordEquiv u v :=
  (asymptoticWordCon α).eq

/-- A moderate net represents `1` in `GeneralizedWordMonoid α` if and only if it is negligible. -/
theorem mkGeneralizedWord_eq_one_iff_isNegligible {α : Type*} {w : ModerateWordNet α} :
    mkGeneralizedWord w = 1 ↔ IsNegligibleWordNet w := by
  rw [← map_one mkGeneralizedWord, mkGeneralizedWord_eq_iff,
    asymptoticWordEquiv_one_iff_isNegligible]

/-- A moderate net represents `1` in `GeneralizedWordMonoid α` if and only if it is eventually
the empty word `1`. -/
theorem mkGeneralizedWord_eq_one_iff_eventually_one {α : Type*} {w : ModerateWordNet α} :
    mkGeneralizedWord w = 1 ↔ ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → w.1 ε = 1 :=
  mkGeneralizedWord_eq_one_iff_isNegligible.trans isNegligibleWordNet_iff_eventually_one

/-- Equivalence class of a constant finite word `w`: a moderate net `u` is equivalent to
`constModerateNet w` if and only if `u.1 ε = w` for all sufficiently small `ε`. -/
theorem mkGeneralizedWord_eq_constModerateNet_iff {α : Type*} {u : ModerateWordNet α}
    {w : FreeMonoid α} :
    mkGeneralizedWord u = mkGeneralizedWord (constModerateNet w) ↔
      ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → u.1 ε = w := by
  rw [mkGeneralizedWord_eq_iff]
  refine ⟨fun h ↦ ?_, fun ⟨ε₀, hε₀, hev⟩ m ↦ ⟨ε₀, hε₀, fun ε hε ↦ by simp [hev ε hε]⟩⟩
  obtain ⟨ε₁, hε₁, hm⟩ := h (w.toList.length + 1)
  refine ⟨min ε₁ (1 / 4), lt_min hε₁ (by norm_num), fun ε hε ↦ ?_⟩
  by_contra hne
  have hlt4 : (ε : ℝ) < 1 / 4 := hε.trans_le (min_le_right _ _)
  have hgt4 : (4 : ℝ) < 1 / (ε : ℝ) := (lt_div_iff₀ (Ioc01.coe_pos ε)).mpr (by linarith)
  have hlog : 1 < Real.logb 2 (1 / (ε : ℝ)) := by
    have := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) < _)
    rwa [Real.logb_self_eq_one one_lt_two] at this
  have hlcp : min (lcp (u.1 ε) w) (lcs (u.1 ε) w) ≤ (w.toList.length : ℕ∞) :=
    (min_le_left _ _).trans (lcp_le_length_right_of_ne hne)
  have hbound := (hm ε (hε.trans_le (min_le_left _ _))).trans (enat_coe_ereal_le_iff.mpr hlcp)
  have hbound' : ((w.toList.length + 1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤
      (w.toList.length : ℝ) :=
    (ereal_le_enat_natCast_iff (by simp)).mp hbound
  push_cast at hbound'
  have hlen0 : 0 ≤ (w.toList.length : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Logarithmic-prefix coincidence: if `u ~ v`, then their prefixes of length `logWindow ε`
coincide for all sufficiently small `ε ∈ (0, 1]`. -/
theorem eventually_wordPrefix_logWindow_eq_of_equiv {α : Type*} {u v : ModerateWordNet α}
    (h : AsymptoticWordEquiv u v) :
    ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
      wordPrefix (logWindow ε) (u.1 ε) = wordPrefix (logWindow ε) (v.1 ε) := by
  obtain ⟨ε₀, hε₀, h1⟩ := h 1
  refine ⟨ε₀, hε₀, fun ε hε ↦ wordPrefix_eq_of_le_lcp ?_⟩
  rw [← enat_coe_ereal_le_iff]
  have hle1 : (((logWindow ε : ℕ) : ℕ∞) : EReal) ≤
      (((1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) := by
    have hreal : (logWindow ε : ℝ) ≤ ((1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) := by
      simpa using logWindow_le_logb ε
    have hcast : (((logWindow ε : ℕ) : ℕ∞) : EReal) = ((logWindow ε : ℝ) : EReal) := by simp
    rw [hcast]
    exact_mod_cast hreal
  exact (hle1.trans (h1 ε hε)).trans (enat_coe_ereal_le_iff.mpr (min_le_left _ _))

/-- Graded word-indexed functional (simplified mould) `M = (M_n)_{n ≥ 0}` with
`M_n : {w ∈ FreeMonoid α // |w| = n} → ℂ`. -/
def GradedWordFunctional (α : Type*) : Type _ :=
  (n : ℕ) → {w : FreeMonoid α // w.toList.length = n} → ℂ

/-- Canonical bijection between graded word functionals `(M_n)_{n ≥ 0}` and functions
`FreeMonoid α → ℂ`. -/
def gradedWordFunctionalEquiv (α : Type*) :
    GradedWordFunctional α ≃ (FreeMonoid α → ℂ) where
  toFun M w := M w.toList.length ⟨w, rfl⟩
  invFun F _ w := F w.1
  left_inv M := by funext n ⟨w, hw⟩; subst hw; rfl
  right_inv _ := rfl

@[simp, grind =]
theorem gradedWordFunctionalEquiv_apply {α : Type*} (M : GradedWordFunctional α)
    (w : FreeMonoid α) :
    gradedWordFunctionalEquiv α M w = M w.toList.length ⟨w, rfl⟩ := rfl

@[simp, grind =]
theorem gradedWordFunctionalEquiv_symm_apply {α : Type*} (F : FreeMonoid α → ℂ) (n : ℕ)
    (w : {w : FreeMonoid α // w.toList.length = n}) :
    (gradedWordFunctionalEquiv α).symm F n w = F w.1 := rfl

/-- Multiplicative word-indexed functional `M(w) = ∏_{k = 1}^{|w|} f(k, w_k)` with `1`-based
letter position indexing. -/
def multiplicativeMould {α : Type*} (f : ℕ → α → ℂ) (w : FreeMonoid α) : ℂ :=
  ∏ k : Fin w.toList.length, f ((k : ℕ) + 1) w.toList[k]

theorem multiplicativeMould_def {α : Type*} (f : ℕ → α → ℂ) (w : FreeMonoid α) :
    multiplicativeMould f w = ∏ k : Fin w.toList.length, f ((k : ℕ) + 1) w.toList[k] := rfl

@[simp, grind =]
theorem multiplicativeMould_one {α : Type*} (f : ℕ → α → ℂ) :
    multiplicativeMould f (1 : FreeMonoid α) = 1 := by simp [multiplicativeMould]

@[simp, grind =]
theorem multiplicativeMould_of {α : Type*} (f : ℕ → α → ℂ) (a : α) :
    multiplicativeMould f (FreeMonoid.of a) = f 1 a := by
  change (∏ k : Fin 1, f ((k : ℕ) + 1) [a][k]) = f 1 a
  rw [Fin.prod_univ_one]; rfl

@[simp]
theorem multiplicativeMould_mul {α : Type*} (f : ℕ → α → ℂ) (u v : FreeMonoid α) :
    multiplicativeMould f (u * v) =
      multiplicativeMould f u *
        multiplicativeMould (fun k a ↦ f (u.toList.length + k) a) v := by
  unfold multiplicativeMould
  let e : Fin (u.toList.length + v.toList.length) ≃ Fin (u * v).toList.length :=
    finCongr List.length_append.symm
  rw [← Equiv.prod_comp e, Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by
      simp [e, FreeMonoid.toList_mul, List.getElem_append_left i.isLt]
  · exact Finset.prod_congr rfl fun j _ ↦ by
      simp [e, FreeMonoid.toList_mul, List.getElem_append_right (Nat.le_add_right _ _), add_assoc]

/-- Additive word-indexed functional `Λ(w) = ∑_{k = 1}^{|w|} g(k, w_k)` with `1`-based letter
position indexing. -/
def additiveMould {α : Type*} (g : ℕ → α → ℂ) (w : FreeMonoid α) : ℂ :=
  ∑ k : Fin w.toList.length, g ((k : ℕ) + 1) w.toList[k]

theorem additiveMould_def {α : Type*} (g : ℕ → α → ℂ) (w : FreeMonoid α) :
    additiveMould g w = ∑ k : Fin w.toList.length, g ((k : ℕ) + 1) w.toList[k] := rfl

@[simp, grind =]
theorem additiveMould_one {α : Type*} (g : ℕ → α → ℂ) :
    additiveMould g (1 : FreeMonoid α) = 0 := by simp [additiveMould]

@[simp, grind =]
theorem additiveMould_of {α : Type*} (g : ℕ → α → ℂ) (a : α) :
    additiveMould g (FreeMonoid.of a) = g 1 a := by
  change (∑ k : Fin 1, g ((k : ℕ) + 1) [a][k]) = g 1 a
  rw [Fin.sum_univ_one]; rfl

@[simp]
theorem additiveMould_mul {α : Type*} (g : ℕ → α → ℂ) (u v : FreeMonoid α) :
    additiveMould g (u * v) =
      additiveMould g u +
        additiveMould (fun k a ↦ g (u.toList.length + k) a) v := by
  unfold additiveMould
  let e : Fin (u.toList.length + v.toList.length) ≃ Fin (u * v).toList.length :=
    finCongr List.length_append.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp [e, FreeMonoid.toList_mul, List.getElem_append_left i.isLt]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      simp [e, FreeMonoid.toList_mul, List.getElem_append_right (Nat.le_add_right _ _), add_assoc]

end Papers.arxiv_2608_20444

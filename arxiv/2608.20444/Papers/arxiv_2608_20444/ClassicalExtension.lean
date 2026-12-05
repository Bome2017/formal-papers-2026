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

public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2608_20444.AlgebraicStructure
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Classical Word Spaces and Strict Extension (`arXiv:2608.20444v1`)

This module formalizes the classical Cantor prefix framework for infinite words, the failure of
classical descriptions for the dyadically oscillating word net, the truncation injection from the
classical universe `Σ^∞ = Σ^* ∪ Σ^ω` into `GeneralizedWordMonoid α`, its scale dependence and
failure to preserve classical finite-infinite concatenation, its injectivity, and the strict
inclusion of `iotaInfty '' univ` inside `GeneralizedWordMonoid α` (`arXiv:2608.20444v1`) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.20444».omegaPrefix`, `Papers.«arxiv-2608.20444».omegaLcp`,
  `Papers.«arxiv-2608.20444».piNat_dist_eq_enatTwoNegPow_omegaLcp`,
  `Papers.«arxiv-2608.20444».lcpFiniteOmega`,
  `Papers.«arxiv-2608.20444».ConvergesInCantorPrefix`,
  `Papers.«arxiv-2608.20444».convergesInCantorPrefix_iff_tendsto`: finite prefix truncations of
  infinite words in `ℕ → α`, longest common prefix bridge to `PiNat.dist`, and prefix
  stabilization convergence along `atZeroIoc` together with its metric reformulation.
* `Papers.«arxiv-2608.20444».dyadicEvenIoc01`, `Papers.«arxiv-2608.20444».dyadicOddIoc01`,
  `Papers.«arxiv-2608.20444».lcp_oscillatingRawNet_dyadicEven_dyadicOdd`,
  `Papers.«arxiv-2608.20444».dP_oscillatingRawNet_dyadicEven_dyadicOdd`,
  `Papers.«arxiv-2608.20444».not_cauchy_oscillatingRawNet_prefixWord`,
  `Papers.«arxiv-2608.20444».not_exists_convergesInCantorPrefix_oscillatingRawNet`: dyadic
  subsequences witnessing persistent first-letter oscillation, failure of the Cauchy property in
  `(PrefixWord α, dP)`, and non-convergence in Cantor prefix topology.
* `Papers.«arxiv-2608.20444».ClassicalWord`, `Papers.«arxiv-2608.20444».prependFiniteWord`,
  `Papers.«arxiv-2608.20444».eq_left_of_forall_omegaPrefix_mul_eq`,
  `Papers.«arxiv-2608.20444».not_exists_classicalWord_monoid_rightCancel_or_starMul`: classical
  finite-or-infinite word universe `FreeMonoid α ⊕ (ℕ → α)`, left action of `FreeMonoid α` on
  `ℕ → α`, collapse of prefix-stable products on `ℕ → α` to left-zero projection, and the
  Perrin–Pin obstruction to extending concatenation on `ClassicalWord α` to a right-cancellative
  or reversal-involutive monoid.
* `Papers.«arxiv-2608.20444».truncationRawNet`, `Papers.«arxiv-2608.20444».truncationNet`,
  `Papers.«arxiv-2608.20444».iotaOmega`, `Papers.«arxiv-2608.20444».iotaInfty`: linear-window
  truncation nets `u[1..⌊ε⁻¹⌋₊]` and the induced set-theoretic map
  `ClassicalWord α → GeneralizedWordMonoid α`.
* `Papers.«arxiv-2608.20444».alternatingOmega`,
  `Papers.«arxiv-2608.20444».iotaOmega_prependFiniteWord_ne_mul`,
  `Papers.«arxiv-2608.20444».quadTruncationNet`,
  `Papers.«arxiv-2608.20444».mkGeneralizedWord_truncationNet_ne_quadTruncationNet`: failure of
  `iotaOmega` to intertwine classical finite-infinite concatenation and dependence of the
  induced generalized word on the truncation exponent (`⌊ε⁻¹⌋₊` vs `⌊ε⁻²⌋₊`).
* `Papers.«arxiv-2608.20444».iotaOmega_injective`, `Papers.«arxiv-2608.20444».iota_ne_iotaOmega`,
  `Papers.«arxiv-2608.20444».iotaInfty_injective`,
  `Papers.«arxiv-2608.20444».oscillatingClass_notMem_range_iota`,
  `Papers.«arxiv-2608.20444».oscillatingClass_notMem_range_iotaOmega`,
  `Papers.«arxiv-2608.20444».oscillatingClass_notMem_range_iotaInfty`,
  `Papers.«arxiv-2608.20444».range_iotaInfty_ssubset_univ`,
  `Papers.«arxiv-2608.20444».not_surjective_iotaInfty`: injectivity of `iotaInfty` and strict
  inclusion of `Set.range iotaInfty` inside `GeneralizedWordMonoid α` witnessed by the
  oscillating class.

## Source correspondence

* `\label{prop:classical_fail}` — `omegaPrefix`, `omegaLcp`,
  `piNat_dist_eq_enatTwoNegPow_omegaLcp`, `ConvergesInCantorPrefix`,
  `convergesInCantorPrefix_iff_tendsto`, `dyadicEvenIoc01`, `dyadicOddIoc01`,
  `logWindow_dyadicEvenIoc01`, `logWindow_dyadicOddIoc01`,
  `wordPrefix_one_oscillatingRawNet_dyadicEvenIoc01`,
  `wordPrefix_one_oscillatingRawNet_dyadicOddIoc01`,
  `lcp_oscillatingRawNet_dyadicEven_dyadicOdd`, `dP_oscillatingRawNet_dyadicEven_dyadicOdd`,
  `not_cauchy_oscillatingRawNet_prefixWord`,
  `not_exists_eventually_wordPrefix_one_oscillatingRawNet`,
  `not_exists_convergesInCantorPrefix_oscillatingRawNet`, `ClassicalWord`, `prependFiniteWord`,
  `eq_left_of_forall_omegaPrefix_mul_eq`,
  `not_exists_classicalWord_monoid_rightCancel_or_starMul`.
* `\label{def:iota_infty}` — `truncationRawNet`, `isModerateWordNet_truncationRawNet`,
  `truncationNet`, `iotaOmega`, `iotaInfty`.
* `\label{rem:truncation_dep}` — `alternatingOmega`, `omegaPrefix_alternatingOmega_odd`,
  `omegaPrefix_alternatingOmega_even_succ`, `iotaOmega_prependFiniteWord_ne_mul`,
  `quadTruncationNet`, `mkGeneralizedWord_truncationNet_ne_quadTruncationNet`.
* `\label{lem:iota_infty_injective}` — `lcp_omegaPrefix_eq_firstDiff`, `iotaOmega_injective`,
  `iota_ne_iotaOmega`, `iotaInfty_injective`.
* `\label{thm:strict_inclusion}` — `oscillatingClass_notMem_range_iota`,
  `oscillatingClass_notMem_range_iotaOmega`, `oscillatingClass_notMem_range_iotaInfty`.
* `\label{cor:strict_inclusion}` — `range_iotaInfty_ssubset_univ`, `not_surjective_iotaInfty`.
-/

public section

namespace Papers.arxiv_2608_20444

open Filter Topology

/-! ### Private helper lemmas on small parameters, casts, and dyadic scales -/

private noncomputable def mkSmallIoc01 {ε₀ : ℝ} (hε₀ : 0 < ε₀) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c ≤ 1) : Ioc01 :=
  ⟨min (ε₀ / 2) c, lt_min (half_pos hε₀) hc0, (min_le_right _ _).trans hc1⟩

private theorem mkSmallIoc01_lt {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ((mkSmallIoc01 hε₀ c hc0 hc1 : Ioc01) : ℝ) < ε₀ :=
  (min_le_left _ _).trans_lt (half_lt_self hε₀)

private theorem enat_to_ereal_le_iff {a b : ℕ∞} :
    ((a : ℕ∞) : EReal) ≤ ((b : ℕ∞) : EReal) ↔ a ≤ b :=
  EReal.coe_ennreal_le_coe_ennreal_iff.trans ENat.toENNReal_le

private theorem ereal_coe_le_natCast_enat_iff {r : ℝ} {k : ℕ} :
    (r : EReal) ≤ (((k : ℕ) : ℕ∞) : EReal) ↔ r ≤ (k : ℝ) := by
  have hk : (((k : ℕ) : ℕ∞) : EReal) = ((k : ℝ) : EReal) := by simp
  rw [hk, EReal.coe_le_coe_iff]

private theorem two_zpow_neg_natCast_mem_Ioc01 (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(n : ℤ) ≤ 0))

private theorem one_half_pow_eq_two_zpow_neg (n : ℕ) :
    (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [one_div, inv_pow, zpow_neg, zpow_natCast]

private noncomputable def dyadicIoc01 (n : ℕ) : Ioc01 :=
  ⟨(2 : ℝ) ^ (-(n : ℤ)), two_zpow_neg_natCast_mem_Ioc01 n⟩

private theorem logWindow_dyadicIoc01 (n : ℕ) : logWindow (dyadicIoc01 n) = n := by
  rw [logWindow_def]
  have hdiv : 1 / ((dyadicIoc01 n : Ioc01) : ℝ) = (2 : ℝ) ^ n := by
    change 1 / (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ n
    rw [one_div, ← zpow_neg, neg_neg, zpow_natCast]
  have hlog : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hdiv, hlog, Nat.floor_natCast]

private theorem tendsto_dyadicIoc01 :
    Filter.Tendsto dyadicIoc01 Filter.atTop atZeroIoc := by
  rw [atZeroIoc_def, Filter.tendsto_comap_iff]
  have h : (Subtype.val ∘ dyadicIoc01) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
    funext n
    exact (one_half_pow_eq_two_zpow_neg n).symm
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ### 1. Cantor space `(ℕ → α, d_P)` and prefix stabilization -/

/-- Finite prefix `u[1..k]` of length `k` extracted from a right-infinite word `u : ℕ → α`. -/
def omegaPrefix {α : Type*} (k : ℕ) (u : ℕ → α) : FreeMonoid α :=
  FreeMonoid.ofList (List.ofFn fun i : Fin k ↦ u i)

theorem omegaPrefix_def {α : Type*} (k : ℕ) (u : ℕ → α) :
    omegaPrefix k u = FreeMonoid.ofList (List.ofFn fun i : Fin k ↦ u i) := by rfl

@[simp, grind =]
theorem toList_omegaPrefix {α : Type*} (k : ℕ) (u : ℕ → α) :
    (omegaPrefix k u).toList = List.ofFn (fun i : Fin k ↦ u i) := by rfl

@[grind =]
theorem length_toList_omegaPrefix {α : Type*} (k : ℕ) (u : ℕ → α) :
    (omegaPrefix k u).toList.length = k := by
  simp

@[simp]
theorem omegaPrefix_zero {α : Type*} (u : ℕ → α) : omegaPrefix 0 u = 1 := by rfl

@[simp]
theorem omegaPrefix_one_eq_of {α : Type*} (u : ℕ → α) :
    omegaPrefix 1 u = FreeMonoid.of (u 0) := by
  ext1
  simp

/-- Extending an infinite-word prefix from length `k` to `k + 1` appends `u k` on the right. -/
theorem omegaPrefix_succ {α : Type*} (k : ℕ) (u : ℕ → α) :
    omegaPrefix (k + 1) u = omegaPrefix k u * FreeMonoid.of (u k) := by
  ext1
  rw [toList_omegaPrefix, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- Bridge between `omegaPrefix` and `PiNat.res` via list reversal. -/
theorem toList_omegaPrefix_eq_reverse_res {α : Type*} (k : ℕ) (u : ℕ → α) :
    (omegaPrefix k u).toList = (PiNat.res u k).reverse :=
  (PiNat.reverse_res u k).symm

/-- Taking a `j`-symbol prefix of `omegaPrefix k u` for `j ≤ k` yields `omegaPrefix j u`. -/
@[simp]
theorem wordPrefix_omegaPrefix_of_le {α : Type*} {j k : ℕ} (hjk : j ≤ k) (u : ℕ → α) :
    wordPrefix j (omegaPrefix k u) = omegaPrefix j u := by
  ext1
  rw [toList_wordPrefix, toList_omegaPrefix, toList_omegaPrefix]
  refine List.ext_getElem (by simp [Nat.min_eq_left hjk]) fun i h₁ h₂ ↦ ?_
  simp

/-- Two infinite words have the same prefix of length `k` iff they agree on `{0, ..., k - 1}`. -/
@[grind =]
theorem omegaPrefix_eq_omegaPrefix_iff {α : Type*} {k : ℕ} {u v : ℕ → α} :
    omegaPrefix k u = omegaPrefix k v ↔ ∀ i < k, u i = v i := by
  rw [FreeMonoid.ext_iff, toList_omegaPrefix, toList_omegaPrefix]
  constructor
  · intro h i hi
    have hget := congrArg (fun l : List α ↦ l[i]?) h
    simpa [hi] using hget
  · intro h
    exact List.ext_getElem (by simp) fun i h₁ _ ↦ by
      simp only [List.length_ofFn] at h₁
      simpa using h i h₁

/-- Two infinite words in `ℕ → α` are equal iff all of their finite prefixes coincide. -/
theorem eq_iff_forall_omegaPrefix_eq {α : Type*} {u v : ℕ → α} :
    u = v ↔ ∀ k : ℕ, omegaPrefix k u = omegaPrefix k v := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ funext fun i ↦ ?_⟩
  exact omegaPrefix_eq_omegaPrefix_iff.mp (h (i + 1)) i (Nat.lt_succ_self i)

/-- Longest common prefix length of two right-infinite words in `ℕ → α`, valued in `ℕ∞` with
`omegaLcp u u = ⊤` and `omegaLcp u v = PiNat.firstDiff u v` for `u ≠ v`. -/
noncomputable def omegaLcp {α : Type*} (u v : ℕ → α) : ℕ∞ := by
  classical
  exact if u = v then ⊤ else (PiNat.firstDiff u v : ℕ∞)

theorem omegaLcp_def {α : Type*} (u v : ℕ → α) :
    omegaLcp u v = by classical exact if u = v then ⊤ else (PiNat.firstDiff u v : ℕ∞) := by rfl

@[simp, grind =]
theorem omegaLcp_self {α : Type*} (u : ℕ → α) : omegaLcp u u = ⊤ := by
  classical simp [omegaLcp]

theorem omegaLcp_of_ne {α : Type*} {u v : ℕ → α} (h : u ≠ v) :
    omegaLcp u v = (PiNat.firstDiff u v : ℕ∞) := by
  classical simp [omegaLcp, h]

@[simp, grind =]
theorem omegaLcp_eq_top_iff {α : Type*} {u v : ℕ → α} : omegaLcp u v = ⊤ ↔ u = v := by
  classical by_cases h : u = v <;> simp [omegaLcp, h]

theorem omegaLcp_comm {α : Type*} (u v : ℕ → α) : omegaLcp u v = omegaLcp v u := by
  classical
  by_cases h : u = v
  · subst h; rfl
  · simp [omegaLcp, h, Ne.symm h, PiNat.firstDiff_comm]

/-- For `k : ℕ`, `(k : ℕ∞) ≤ omegaLcp u v` iff `u` and `v` share their `k`-letter prefix. -/
@[grind =]
theorem natCast_le_omegaLcp_iff {α : Type*} {u v : ℕ → α} {k : ℕ} :
    (k : ℕ∞) ≤ omegaLcp u v ↔ omegaPrefix k u = omegaPrefix k v := by
  by_cases h : u = v
  · subst h; simp
  · rw [omegaLcp_of_ne h, Nat.cast_le, ← PiNat.mem_cylinder_iff_le_firstDiff h k,
      PiNat.mem_cylinder_iff, omegaPrefix_eq_omegaPrefix_iff]

/-- The Cantor metric `PiNat.dist` on `ℕ → α` equals `2^{-omegaLcp u v}`. -/
theorem piNat_dist_eq_enatTwoNegPow_omegaLcp {α : Type*} (u v : ℕ → α) :
    @Dist.dist (ℕ → α) PiNat.dist u v = enatTwoNegPow (omegaLcp u v) := by
  let _ : Dist (ℕ → α) := PiNat.dist
  by_cases h : u = v
  · subst h
    rw [PiNat.dist_self, omegaLcp_self, enatTwoNegPow_top]
  · rw [PiNat.dist_eq_of_ne h, omegaLcp_of_ne h, enatTwoNegPow_natCast,
      one_half_pow_eq_two_zpow_neg]

/-- Length of the longest common prefix between a finite word `w : FreeMonoid α` and a
right-infinite word `u : ℕ → α`. -/
noncomputable def lcpFiniteOmega {α : Type*} (w : FreeMonoid α) (u : ℕ → α) : ℕ := by
  classical
  exact List.commonPrefixLength w.toList (List.ofFn fun i : Fin w.toList.length ↦ u i)

theorem lcpFiniteOmega_def {α : Type*} (w : FreeMonoid α) (u : ℕ → α) :
    lcpFiniteOmega w u = by
      classical
      exact List.commonPrefixLength w.toList (List.ofFn fun i : Fin w.toList.length ↦ u i) := by
  rfl

/-- Characterization of `k ≤ lcpFiniteOmega w u`: `w` has length at least `k` and its `k`-prefix
equals `omegaPrefix k u`. -/
@[grind =]
theorem le_lcpFiniteOmega_iff {α : Type*} {w : FreeMonoid α} {u : ℕ → α} {k : ℕ} :
    k ≤ lcpFiniteOmega w u ↔ k ≤ w.toList.length ∧ wordPrefix k w = omegaPrefix k u := by
  classical
  rw [lcpFiniteOmega_def, List.le_commonPrefixLength_iff, List.length_ofFn]
  constructor
  · rintro ⟨hk, _, htake⟩
    refine ⟨hk, FreeMonoid.ext ?_⟩
    rw [toList_wordPrefix, toList_omegaPrefix, htake]
    exact List.ext_getElem (by simp [Nat.min_eq_left hk]) fun i h₁ h₂ ↦ by simp
  · rintro ⟨hk, hpref⟩
    refine ⟨hk, hk, ?_⟩
    have hlist : w.toList.take k = List.ofFn (fun i : Fin k ↦ u i) := by
      simpa only [toList_wordPrefix, toList_omegaPrefix] using congrArg FreeMonoid.toList hpref
    rw [hlist]
    exact List.ext_getElem (by simp [Nat.min_eq_left hk]) fun i h₁ h₂ ↦ by simp

/-- Prefix convergence of a finite-word net `w : Ioc01 → FreeMonoid α` to an infinite word
`u : ℕ → α` as `ε → 0⁺`: every fixed prefix of length `k` eventually stabilizes to `u[1..k]`. -/
def ConvergesInCantorPrefix {α : Type*} (w : Ioc01 → FreeMonoid α) (u : ℕ → α) : Prop :=
  ∀ k : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
    k ≤ (w ε).toList.length ∧ wordPrefix k (w ε) = omegaPrefix k u

theorem convergesInCantorPrefix_def {α : Type*} (w : Ioc01 → FreeMonoid α) (u : ℕ → α) :
    ConvergesInCantorPrefix w u =
      (∀ k : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        k ≤ (w ε).toList.length ∧ wordPrefix k (w ε) = omegaPrefix k u) := by rfl

@[grind =]
theorem convergesInCantorPrefix_iff {α : Type*} {w : Ioc01 → FreeMonoid α} {u : ℕ → α} :
    ConvergesInCantorPrefix w u ↔
      ∀ k : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        k ≤ (w ε).toList.length ∧ wordPrefix k (w ε) = omegaPrefix k u := by rfl

/-- Metric equivalence: `ConvergesInCantorPrefix w u` holds iff the prefix distance
`2^{-lcpFiniteOmega (w ε) u}` tends to `0` along `atZeroIoc`. -/
theorem convergesInCantorPrefix_iff_tendsto {α : Type*} {w : Ioc01 → FreeMonoid α}
    {u : ℕ → α} :
    ConvergesInCantorPrefix w u ↔
      Filter.Tendsto (fun ε : Ioc01 ↦ enatTwoNegPow (lcpFiniteOmega (w ε) u : ℕ∞))
        atZeroIoc (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h δ hδ
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_half_pow_eq_two_zpow_neg] at hk
    obtain ⟨ε₀, hε₀, hev⟩ := h k
    refine eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    have hlcp : (k : ℕ∞) ≤ (lcpFiniteOmega (w ε) u : ℕ∞) :=
      Nat.cast_le.mpr (le_lcpFiniteOmega_iff.mpr (hev ε hε))
    have hle : enatTwoNegPow (lcpFiniteOmega (w ε) u : ℕ∞) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [← enatTwoNegPow_natCast k]
      exact enatTwoNegPow_antitone hlcp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (enatTwoNegPow_nonneg _)]
    exact hle.trans_lt hk
  · intro h k
    rcases k with _ | k
    · exact ⟨1, zero_lt_one, fun ε _ ↦ ⟨Nat.zero_le _, by rw [wordPrefix_zero, omegaPrefix_zero]⟩⟩
    · have hpos : 0 < enatTwoNegPow (k : ℕ∞) := by
        rw [enatTwoNegPow_natCast]; positivity
      obtain ⟨ε₀, hε₀, hev⟩ := eventually_atZeroIoc_iff.mp (h (enatTwoNegPow (k : ℕ∞)) hpos)
      refine ⟨ε₀, hε₀, fun ε hε ↦ le_lcpFiniteOmega_iff.mp ?_⟩
      have hdist := hev ε hε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (enatTwoNegPow_nonneg _),
        enatTwoNegPow_lt_enatTwoNegPow_iff, Nat.cast_lt] at hdist
      omega

/-- Limits under `ConvergesInCantorPrefix` are unique whenever they exist. -/
theorem ConvergesInCantorPrefix.unique {α : Type*} {w : Ioc01 → FreeMonoid α} {u v : ℕ → α}
    (hu : ConvergesInCantorPrefix w u) (hv : ConvergesInCantorPrefix w v) : u = v := by
  rw [eq_iff_forall_omegaPrefix_eq]
  intro k
  obtain ⟨ε₁, hε₁, hu'⟩ := hu k
  obtain ⟨ε₂, hε₂, hv'⟩ := hv k
  let ε : Ioc01 := mkSmallIoc01 (lt_min hε₁ hε₂) 1 zero_lt_one le_rfl
  have hlt : (ε : ℝ) < min ε₁ ε₂ := mkSmallIoc01_lt (lt_min hε₁ hε₂) zero_lt_one le_rfl
  rw [← (hu' ε (hlt.trans_le (min_le_left _ _))).2, (hv' ε (hlt.trans_le (min_le_right _ _))).2]

/-! ### 2. Failure of classical Cantor convergence for the oscillating net -/

/-- Even-exponent dyadic small-parameter sequence `ε_j = 2^{-2 j} ∈ (0, 1]`. -/
noncomputable def dyadicEvenIoc01 (j : ℕ) : Ioc01 := dyadicIoc01 (2 * j)

/-- Odd-exponent dyadic small-parameter sequence `ε'_j = 2^{-(2 j + 1)} ∈ (0, 1]`. -/
noncomputable def dyadicOddIoc01 (j : ℕ) : Ioc01 := dyadicIoc01 (2 * j + 1)

theorem dyadicEvenIoc01_def (j : ℕ) :
    ((dyadicEvenIoc01 j : Ioc01) : ℝ) = (2 : ℝ) ^ (-((2 * j : ℕ) : ℤ)) := by rfl

theorem dyadicOddIoc01_def (j : ℕ) :
    ((dyadicOddIoc01 j : Ioc01) : ℝ) = (2 : ℝ) ^ (-((2 * j + 1 : ℕ) : ℤ)) := by rfl

@[simp, grind =]
theorem coe_dyadicEvenIoc01 (j : ℕ) :
    ((dyadicEvenIoc01 j : Ioc01) : ℝ) = (2 : ℝ) ^ (-((2 * j : ℕ) : ℤ)) := by rfl

@[simp, grind =]
theorem coe_dyadicOddIoc01 (j : ℕ) :
    ((dyadicOddIoc01 j : Ioc01) : ℝ) = (2 : ℝ) ^ (-((2 * j + 1 : ℕ) : ℤ)) := by rfl

/-- The even dyadic parameter sequence `dyadicEvenIoc01` tends to `0⁺` as `j → ∞`. -/
theorem tendsto_dyadicEvenIoc01 :
    Filter.Tendsto dyadicEvenIoc01 Filter.atTop atZeroIoc :=
  tendsto_dyadicIoc01.comp
    (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) fun n ↦ ⟨n, by omega⟩)

/-- The odd dyadic parameter sequence `dyadicOddIoc01` tends to `0⁺` as `j → ∞`. -/
theorem tendsto_dyadicOddIoc01 :
    Filter.Tendsto dyadicOddIoc01 Filter.atTop atZeroIoc :=
  tendsto_dyadicIoc01.comp
    (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun n ↦ ⟨n, by omega⟩)

/-- Along `dyadicEvenIoc01`, `logWindow` takes the exact even value `2 * j`. -/
@[simp, grind =]
theorem logWindow_dyadicEvenIoc01 (j : ℕ) : logWindow (dyadicEvenIoc01 j) = 2 * j :=
  logWindow_dyadicIoc01 (2 * j)

/-- Along `dyadicOddIoc01`, `logWindow` takes the exact odd value `2 * j + 1`. -/
@[simp, grind =]
theorem logWindow_dyadicOddIoc01 (j : ℕ) : logWindow (dyadicOddIoc01 j) = 2 * j + 1 :=
  logWindow_dyadicIoc01 (2 * j + 1)

private theorem oscillatingRawNet_eq_of_mul_of_even {α : Type*} (a b : α) {ε : Ioc01}
    (h : Even (logWindow ε)) :
    oscillatingRawNet a b ε =
      FreeMonoid.of a *
        (FreeMonoid.of b * (FreeMonoid.of a * FreeMonoid.of b) ^ (invWindow ε - 1)) := by
  rw [oscillatingRawNet_of_even a b h]
  have hL : invWindow ε = 1 + (invWindow ε - 1) := by
    have := one_le_invWindow ε; omega
  conv_lhs => rw [hL, pow_add, pow_one]
  rw [mul_assoc]

private theorem oscillatingRawNet_eq_of_mul_of_odd {α : Type*} (a b : α) {ε : Ioc01}
    (h : Odd (logWindow ε)) :
    oscillatingRawNet a b ε =
      FreeMonoid.of b *
        (FreeMonoid.of a * (FreeMonoid.of b * FreeMonoid.of a) ^ (invWindow ε - 1)) := by
  rw [oscillatingRawNet_of_odd a b h]
  have hL : invWindow ε = 1 + (invWindow ε - 1) := by
    have := one_le_invWindow ε; omega
  conv_lhs => rw [hL, pow_add, pow_one]
  rw [mul_assoc]

/-- When `logWindow ε` is even, the first letter of `oscillatingRawNet a b ε` is `a`. -/
theorem wordPrefix_one_oscillatingRawNet_of_even {α : Type*} (a b : α) {ε : Ioc01}
    (h : Even (logWindow ε)) :
    wordPrefix 1 (oscillatingRawNet a b ε) = FreeMonoid.of a := by
  rw [oscillatingRawNet_eq_of_mul_of_even a b h,
    wordPrefix_mul_of_le_length _ (by simp), wordPrefix_of_length_le (by simp)]

/-- When `logWindow ε` is odd, the first letter of `oscillatingRawNet a b ε` is `b`. -/
theorem wordPrefix_one_oscillatingRawNet_of_odd {α : Type*} (a b : α) {ε : Ioc01}
    (h : Odd (logWindow ε)) :
    wordPrefix 1 (oscillatingRawNet a b ε) = FreeMonoid.of b := by
  rw [oscillatingRawNet_eq_of_mul_of_odd a b h,
    wordPrefix_mul_of_le_length _ (by simp), wordPrefix_of_length_le (by simp)]

/-- Along `dyadicEvenIoc01`, `oscillatingRawNet a b` always starts with `a`. -/
@[simp, grind =]
theorem wordPrefix_one_oscillatingRawNet_dyadicEvenIoc01 {α : Type*} (a b : α) (j : ℕ) :
    wordPrefix 1 (oscillatingRawNet a b (dyadicEvenIoc01 j)) = FreeMonoid.of a :=
  wordPrefix_one_oscillatingRawNet_of_even a b ⟨j, by rw [logWindow_dyadicEvenIoc01]; ring⟩

/-- Along `dyadicOddIoc01`, `oscillatingRawNet a b` always starts with `b`. -/
@[simp, grind =]
theorem wordPrefix_one_oscillatingRawNet_dyadicOddIoc01 {α : Type*} (a b : α) (j : ℕ) :
    wordPrefix 1 (oscillatingRawNet a b (dyadicOddIoc01 j)) = FreeMonoid.of b :=
  wordPrefix_one_oscillatingRawNet_of_odd a b ⟨j, by rw [logWindow_dyadicOddIoc01]⟩

/-- For `a ≠ b`, any even-dyadic and odd-dyadic evaluations of `oscillatingRawNet a b` have zero
longest common prefix. -/
theorem lcp_oscillatingRawNet_dyadicEven_dyadicOdd_general {α : Type*} {a b : α} (hab : a ≠ b)
    (j k : ℕ) :
    lcp (oscillatingRawNet a b (dyadicEvenIoc01 j))
      (oscillatingRawNet a b (dyadicOddIoc01 k)) = 0 := by
  rw [oscillatingRawNet_eq_of_mul_of_even a b ⟨j, by rw [logWindow_dyadicEvenIoc01]; ring⟩,
    oscillatingRawNet_eq_of_mul_of_odd a b ⟨k, by rw [logWindow_dyadicOddIoc01]⟩]
  exact lcp_of_mul_eq_zero_of_ne hab _ _

/-- For `a ≠ b` and every `j : ℕ`, `lcp (w_{ε_j}, w_{ε'_j}) = 0`. -/
@[simp, grind =]
theorem lcp_oscillatingRawNet_dyadicEven_dyadicOdd {α : Type*} {a b : α} (hab : a ≠ b) (j : ℕ) :
    lcp (oscillatingRawNet a b (dyadicEvenIoc01 j))
      (oscillatingRawNet a b (dyadicOddIoc01 j)) = 0 :=
  lcp_oscillatingRawNet_dyadicEven_dyadicOdd_general hab j j

/-- For `a ≠ b` and every `j : ℕ`, the prefix distance `dP (w_{ε_j}, w_{ε'_j})` equals `1`. -/
@[simp, grind =]
theorem dP_oscillatingRawNet_dyadicEven_dyadicOdd {α : Type*} {a b : α} (hab : a ≠ b) (j : ℕ) :
    dP (oscillatingRawNet a b (dyadicEvenIoc01 j))
      (oscillatingRawNet a b (dyadicOddIoc01 j)) = 1 := by
  rw [dP_def, lcp_oscillatingRawNet_dyadicEven_dyadicOdd hab j, enatTwoNegPow_zero]

/-- For `a ≠ b`, the oscillating word net is not Cauchy in `(PrefixWord α, dP)` along `ε → 0⁺`. -/
theorem not_cauchy_oscillatingRawNet_prefixWord {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ Cauchy (Filter.map (fun ε : Ioc01 ↦ PrefixWord.ofWord (oscillatingRawNet a b ε))
      atZeroIoc) := by
  intro hcauchy
  obtain ⟨_, hmem⟩ := Metric.cauchy_iff.mp hcauchy
  obtain ⟨t, ht, hdiam⟩ := hmem (1 / 2) (by norm_num)
  have ht' : ∀ᶠ ε : Ioc01 in atZeroIoc, PrefixWord.ofWord (oscillatingRawNet a b ε) ∈ t :=
    Filter.mem_map.mp ht
  obtain ⟨j, hje, hjo⟩ :=
    ((tendsto_dyadicEvenIoc01.eventually ht').and (tendsto_dyadicOddIoc01.eventually ht')).exists
  have hlt := hdiam (PrefixWord.ofWord (oscillatingRawNet a b (dyadicEvenIoc01 j))) hje
    (PrefixWord.ofWord (oscillatingRawNet a b (dyadicOddIoc01 j))) hjo
  rw [PrefixWord.dist_eq, PrefixWord.toWord_ofWord, PrefixWord.toWord_ofWord,
    dP_oscillatingRawNet_dyadicEven_dyadicOdd hab j] at hlt
  linarith

/-- For `a ≠ b`, the first letter of `oscillatingRawNet a b ε` does not stabilize as `ε → 0⁺`. -/
theorem not_exists_eventually_wordPrefix_one_oscillatingRawNet {α : Type*} {a b : α}
    (hab : a ≠ b) :
    ¬ ∃ c : α, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        wordPrefix 1 (oscillatingRawNet a b ε) = FreeMonoid.of c := by
  rintro ⟨c, ε₀, hε₀, hev⟩
  have heven : ∀ᶠ j : ℕ in Filter.atTop, ((dyadicEvenIoc01 j : Ioc01) : ℝ) < ε₀ :=
    tendsto_dyadicEvenIoc01.eventually (eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, fun _ h ↦ h⟩)
  have hodd : ∀ᶠ j : ℕ in Filter.atTop, ((dyadicOddIoc01 j : Ioc01) : ℝ) < ε₀ :=
    tendsto_dyadicOddIoc01.eventually (eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, fun _ h ↦ h⟩)
  obtain ⟨j, hje, hjo⟩ := (heven.and hodd).exists
  have ha : FreeMonoid.of a = FreeMonoid.of c := by
    rw [← wordPrefix_one_oscillatingRawNet_dyadicEvenIoc01 a b j, hev _ hje]
  have hb : FreeMonoid.of b = FreeMonoid.of c := by
    rw [← wordPrefix_one_oscillatingRawNet_dyadicOddIoc01 a b j, hev _ hjo]
  exact hab (FreeMonoid.of_injective (ha.trans hb.symm))

/-- For `a ≠ b`, `oscillatingRawNet a b` has no limit in Cantor prefix space `ℕ → α`. -/
theorem not_exists_convergesInCantorPrefix_oscillatingRawNet {α : Type*} {a b : α}
    (hab : a ≠ b) :
    ¬ ∃ u : ℕ → α, ConvergesInCantorPrefix (oscillatingRawNet a b) u := by
  rintro ⟨u, hu⟩
  obtain ⟨ε₀, hε₀, hu1⟩ := hu 1
  refine not_exists_eventually_wordPrefix_one_oscillatingRawNet hab ⟨u 0, ε₀, hε₀, fun ε hε ↦ ?_⟩
  rw [(hu1 ε hε).2, omegaPrefix_one_eq_of]

/-! ### 3. Classical word universe `Σ^∞` and the Perrin–Pin monoid obstruction -/

/-- The classical universe `Σ^∞ = Σ^* ∪ Σ^ω` of finite words and right-infinite words over `α`. -/
abbrev ClassicalWord (α : Type*) : Type _ := FreeMonoid α ⊕ (ℕ → α)

/-- Classical left concatenation of a finite word `w : FreeMonoid α` onto a right-infinite word
`u : ℕ → α`. -/
def prependFiniteWord {α : Type*} (w : FreeMonoid α) (u : ℕ → α) : ℕ → α :=
  PiNat.prependWord w.toList u

theorem prependFiniteWord_def {α : Type*} (w : FreeMonoid α) (u : ℕ → α) :
    prependFiniteWord w u = PiNat.prependWord w.toList u := by rfl

@[simp, grind =]
theorem prependFiniteWord_one {α : Type*} (u : ℕ → α) :
    prependFiniteWord 1 u = u :=
  PiNat.prependWord_nil u

@[simp, grind =]
theorem prependFiniteWord_mul {α : Type*} (v w : FreeMonoid α) (u : ℕ → α) :
    prependFiniteWord (v * w) u = prependFiniteWord v (prependFiniteWord w u) :=
  PiNat.prependWord_append v.toList w.toList u

/-- Left concatenation by any fixed finite word `w` is injective on `ℕ → α`. -/
theorem prependFiniteWord_injective {α : Type*} (w : FreeMonoid α) :
    Function.Injective (prependFiniteWord w) :=
  PiNat.prependWord_injective w.toList

/-- Scoped `MulAction` of `FreeMonoid α` on right-infinite words `ℕ → α` via
`prependFiniteWord`. -/
scoped instance instMulActionFreeMonoidOmega (α : Type*) :
    MulAction (FreeMonoid α) (ℕ → α) where
  smul := prependFiniteWord
  one_smul := prependFiniteWord_one
  mul_smul := prependFiniteWord_mul

@[scoped simp]
theorem smul_omega_eq_prependFiniteWord {α : Type*} (w : FreeMonoid α) (u : ℕ → α) :
    w • u = prependFiniteWord w u := by rfl

/-- A single-letter left shift `prependFiniteWord (of c)` fixes an infinite word `u` if and only
if `u` is the constant infinite word `c^ω`. -/
theorem prependFiniteWord_of_eq_self_iff {α : Type*} {c : α} {u : ℕ → α} :
    prependFiniteWord (FreeMonoid.of c) u = u ↔ u = Function.const ℕ c := by
  constructor
  · intro h
    funext n
    induction n with
    | zero =>
      have h0 := congrFun h 0
      rw [prependFiniteWord_def,
        PiNat.prependWord_apply_of_lt (by simp : 0 < (FreeMonoid.of c).toList.length)] at h0
      exact h0.symm
    | succ n ih =>
      have hn := congrFun h (1 + n)
      rw [prependFiniteWord_def] at hn
      have hlen : (FreeMonoid.of c).toList.length = 1 := rfl
      rw [← hlen, PiNat.prependWord_apply_length_add, hlen, Nat.add_comm 1 n] at hn
      exact hn.symm.trans ih
  · rintro rfl
    funext n
    rcases n with _ | n
    · rw [prependFiniteWord_def,
        PiNat.prependWord_apply_of_lt (by simp : 0 < (FreeMonoid.of c).toList.length)]
      rfl
    · rw [prependFiniteWord_def]
      have hlen : (FreeMonoid.of c).toList.length = 1 := rfl
      rw [Nat.add_comm n 1, ← hlen, PiNat.prependWord_apply_length_add]
      rfl

/-- Any binary operation on `ℕ → α` whose finite prefixes agree with those of the left factor
collapses identically to the left-zero projection `mul u v = u`, erasing the right factor. -/
theorem eq_left_of_forall_omegaPrefix_mul_eq {α : Type*} (mul : (ℕ → α) → (ℕ → α) → (ℕ → α))
    (hpref : ∀ (u v : ℕ → α) (k : ℕ), omegaPrefix k (mul u v) = omegaPrefix k u)
    (u v : ℕ → α) : mul u v = u :=
  eq_iff_forall_omegaPrefix_eq.mpr (hpref u v)

/-- Over an alphabet with at least two letters, no binary operation on `ℕ → α` satisfying prefix
stability `omegaPrefix k (u * v) = omegaPrefix k u` admits a left identity element. -/
theorem not_exists_left_id_omega_of_prefix_stable {α : Type*} [Nontrivial α]
    (mul : (ℕ → α) → (ℕ → α) → (ℕ → α))
    (hpref : ∀ (u v : ℕ → α) (k : ℕ), omegaPrefix k (mul u v) = omegaPrefix k u) :
    ¬ ∃ e : ℕ → α, ∀ v : ℕ → α, mul e v = v := by
  rintro ⟨e, hid⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have ha : e = Function.const ℕ a :=
    (eq_left_of_forall_omegaPrefix_mul_eq mul hpref e (Function.const ℕ a)).symm.trans (hid _)
  have hb : e = Function.const ℕ b :=
    (eq_left_of_forall_omegaPrefix_mul_eq mul hpref e (Function.const ℕ b)).symm.trans (hid _)
  exact hab (congrFun (ha.symm.trans hb) 0)

/-- Over any nonempty alphabet, no `Monoid (ClassicalWord α)` structure extending the left action
`prependFiniteWord` on `Sum.inl w * Sum.inr u` is right-cancellative. -/
theorem not_exists_classicalWord_monoid_rightCancel {α : Type*} [Nonempty α] :
    ¬ ∃ (_ : Monoid (ClassicalWord α)),
        (∀ (w : FreeMonoid α) (u : ℕ → α),
          (Sum.inl w : ClassicalWord α) * Sum.inr u = Sum.inr (prependFiniteWord w u)) ∧
        IsRightCancelMul (ClassicalWord α) := by
  rintro ⟨_, hact, hrc⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  let u : ℕ → α := Function.const ℕ a
  have hfix : prependFiniteWord (FreeMonoid.of a) u = u :=
    prependFiniteWord_of_eq_self_iff.mpr rfl
  have heq : (Sum.inl (FreeMonoid.of a) : ClassicalWord α) * Sum.inr u =
      (Sum.inl (1 : FreeMonoid α) : ClassicalWord α) * Sum.inr u := by
    rw [hact, hact, hfix, prependFiniteWord_one]
  have hinl : (Sum.inl (FreeMonoid.of a) : ClassicalWord α) = Sum.inl 1 :=
    mul_right_cancel heq
  have hne : FreeMonoid.of a ≠ (1 : FreeMonoid α) := fun h ↦ by
    simpa using congrArg (fun w : FreeMonoid α ↦ w.toList.length) h
  exact hne (Sum.inl.inj hinl)

/-- Over any alphabet with at least two distinct letters, no `Monoid (ClassicalWord α)` structure
extending `prependFiniteWord` admits a word-reversal anti-involution (`StarMul`) extending `star`
on `FreeMonoid α`. -/
theorem not_exists_classicalWord_monoid_starMul {α : Type*} [Nontrivial α] :
    ¬ ∃ (_ : Monoid (ClassicalWord α)),
        (∀ (w : FreeMonoid α) (u : ℕ → α),
          (Sum.inl w : ClassicalWord α) * Sum.inr u = Sum.inr (prependFiniteWord w u)) ∧
        ∃ (_ : StarMul (ClassicalWord α)),
          ∀ w : FreeMonoid α, star (Sum.inl w : ClassicalWord α) = Sum.inl (star w) := by
  rintro ⟨_, hact, _, hstar⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hstar_inr : ∀ u : ℕ → α, ∃ v : ℕ → α,
      star (Sum.inr u : ClassicalWord α) = Sum.inr v := fun u ↦ by
    rcases h : star (Sum.inr u : ClassicalWord α) with w | v
    · have hinv : (Sum.inr u : ClassicalWord α) = Sum.inl (star w) := by
        rw [← star_star (Sum.inr u : ClassicalWord α), h, hstar w]
      exact (Sum.inr_ne_inl hinv).elim
    · exact ⟨v, rfl⟩
  let ub : ℕ → α := Function.const ℕ b
  obtain ⟨v, hv⟩ := hstar_inr ub
  have hv_star : star (Sum.inr v : ClassicalWord α) = Sum.inr ub := by
    rw [← hv, star_star]
  have hrfix : (Sum.inr v : ClassicalWord α) * Sum.inl (FreeMonoid.of b) = Sum.inr v := by
    apply star_involutive.injective
    rw [star_mul, hstar, FreeMonoid.star_of, hv_star, hact,
      prependFiniteWord_of_eq_self_iff.mpr rfl]
  have hconst : ∀ c : α, v = Function.const ℕ c := fun c ↦ by
    have hc_mul : (Sum.inr (prependFiniteWord (FreeMonoid.of c) v) : ClassicalWord α) *
        Sum.inl (FreeMonoid.of b) =
        Sum.inr (prependFiniteWord (FreeMonoid.of c) v) := by
      calc
        (Sum.inr (prependFiniteWord (FreeMonoid.of c) v) : ClassicalWord α) *
            Sum.inl (FreeMonoid.of b)
          = (Sum.inl (FreeMonoid.of c) * Sum.inr v) * Sum.inl (FreeMonoid.of b) := by rw [hact]
        _ = Sum.inl (FreeMonoid.of c) * (Sum.inr v * Sum.inl (FreeMonoid.of b)) := mul_assoc _ _ _
        _ = Sum.inl (FreeMonoid.of c) * Sum.inr v := by rw [hrfix]
        _ = Sum.inr (prependFiniteWord (FreeMonoid.of c) v) := hact _ _
    obtain ⟨zc, hzc⟩ := hstar_inr (prependFiniteWord (FreeMonoid.of c) v)
    have hzc_eq : zc = ub := by
      have h1 := congrArg star hc_mul
      rw [star_mul, hstar, FreeMonoid.star_of, hzc, hact] at h1
      exact prependFiniteWord_of_eq_self_iff.mp (Sum.inr.inj h1)
    have hstar_eq : star (Sum.inr (prependFiniteWord (FreeMonoid.of c) v) : ClassicalWord α) =
        star (Sum.inr v : ClassicalWord α) := by
      rw [hzc, hzc_eq, ← hv_star]
    exact prependFiniteWord_of_eq_self_iff.mp (Sum.inr.inj (star_involutive.injective hstar_eq))
  exact hab (congrFun ((hconst a).symm.trans (hconst b)) 0)

/-- Combined Perrin–Pin algebraic obstruction on `ClassicalWord α`: over `[Nontrivial α]`, no
`Monoid (ClassicalWord α)` extending `FreeMonoid α` on `Sum.inl` and `prependFiniteWord` on
`Sum.inl w * Sum.inr u` is either right-cancellative or equipped with a `StarMul` anti-involution
extending `star` on `FreeMonoid α`. -/
theorem not_exists_classicalWord_monoid_rightCancel_or_starMul {α : Type*} [Nontrivial α] :
    ¬ ∃ (_ : Monoid (ClassicalWord α)),
        (∀ w₁ w₂ : FreeMonoid α,
          (Sum.inl w₁ : ClassicalWord α) * Sum.inl w₂ = Sum.inl (w₁ * w₂)) ∧
        (∀ (w : FreeMonoid α) (u : ℕ → α),
          (Sum.inl w : ClassicalWord α) * Sum.inr u = Sum.inr (prependFiniteWord w u)) ∧
        (IsRightCancelMul (ClassicalWord α) ∨
          ∃ (_ : StarMul (ClassicalWord α)),
            ∀ w : FreeMonoid α, star (Sum.inl w : ClassicalWord α) = Sum.inl (star w)) := by
  rintro ⟨hM, _, hact, hrc | hstar⟩
  · exact not_exists_classicalWord_monoid_rightCancel ⟨hM, hact, hrc⟩
  · exact not_exists_classicalWord_monoid_starMul ⟨hM, hact, hstar⟩

/-! ### 4. Truncation map `iotaInfty : ClassicalWord α → GeneralizedWordMonoid α` -/

/-- Linear-window truncation net `T_ε(u) = u[1..⌊ε⁻¹⌋₊]` associated to an infinite word
`u : ℕ → α`. -/
noncomputable def truncationRawNet {α : Type*} (u : ℕ → α) (ε : Ioc01) : FreeMonoid α :=
  omegaPrefix (invWindow ε) u

theorem truncationRawNet_def {α : Type*} (u : ℕ → α) (ε : Ioc01) :
    truncationRawNet u ε = omegaPrefix (invWindow ε) u := by rfl

@[simp, grind =]
theorem length_toList_truncationRawNet {α : Type*} (u : ℕ → α) (ε : Ioc01) :
    (truncationRawNet u ε).toList.length = invWindow ε :=
  length_toList_omegaPrefix (invWindow ε) u

/-- Linear upper bound `|T_ε(u)| ≤ ε⁻¹` on the length of the truncation net. -/
theorem length_truncationRawNet_le_inv {α : Type*} (u : ℕ → α) (ε : Ioc01) :
    ((truncationRawNet u ε).toList.length : ℝ) ≤ (ε : ℝ)⁻¹ := by
  rw [length_toList_truncationRawNet]
  exact invWindow_le_inv ε

/-- For every infinite word `u : ℕ → α`, its truncation net converges back to `u` in Cantor
prefix topology as `ε → 0⁺`. -/
theorem convergesInCantorPrefix_truncationRawNet {α : Type*} (u : ℕ → α) :
    ConvergesInCantorPrefix (truncationRawNet u) u := by
  intro k
  obtain ⟨ε₀, hε₀, hev⟩ := eventually_atZeroIoc_iff.mp
    (tendsto_invWindow_atZeroIoc.eventually_ge_atTop k)
  exact ⟨ε₀, hε₀, fun ε hε ↦ ⟨by rw [length_toList_truncationRawNet]; exact hev ε hε,
    by rw [truncationRawNet_def, wordPrefix_omegaPrefix_of_le (hev ε hε)]⟩⟩

/-- For every infinite word `u : ℕ → α`, `truncationRawNet u` is a moderate word net. -/
theorem isModerateWordNet_truncationRawNet {α : Type*} (u : ℕ → α) :
    IsModerateWordNet (truncationRawNet u) :=
  isModerateWordNet_of_length_le_invWindow 1 0 fun ε ↦ by simp

/-- Bundled moderate word net `(T_ε(u))` of `⌊ε⁻¹⌋₊`-truncations of `u : ℕ → α`. -/
noncomputable def truncationNet {α : Type*} (u : ℕ → α) : ModerateWordNet α :=
  ⟨truncationRawNet u, isModerateWordNet_truncationRawNet u⟩

theorem truncationNet_def {α : Type*} (u : ℕ → α) :
    truncationNet u = ⟨truncationRawNet u, isModerateWordNet_truncationRawNet u⟩ := by rfl

@[simp, grind =]
theorem truncationNet_apply {α : Type*} (u : ℕ → α) (ε : Ioc01) :
    (truncationNet u).1 ε = truncationRawNet u ε := by rfl

/-- Generalized word `ι_ω(u) = [(T_ε(u))]` associated to a right-infinite word `u : ℕ → α` under
linear truncation `⌊ε⁻¹⌋₊`. -/
noncomputable def iotaOmega {α : Type*} (u : ℕ → α) : GeneralizedWordMonoid α :=
  mkGeneralizedWord (truncationNet u)

theorem iotaOmega_def {α : Type*} (u : ℕ → α) :
    iotaOmega u = mkGeneralizedWord (truncationNet u) := by rfl

/-- Combined truncation map `ι^∞ : ClassicalWord α → GeneralizedWordMonoid α` sending finite words
via `iota` and right-infinite words via `iotaOmega`. -/
noncomputable def iotaInfty {α : Type*} : ClassicalWord α → GeneralizedWordMonoid α :=
  Sum.elim iota iotaOmega

theorem iotaInfty_def {α : Type*} : (iotaInfty (α := α)) = Sum.elim iota iotaOmega := by rfl

@[simp, grind =]
theorem iotaInfty_inl {α : Type*} (u : FreeMonoid α) : iotaInfty (Sum.inl u) = iota u := by rfl

@[simp, grind =]
theorem iotaInfty_inr {α : Type*} (u : ℕ → α) : iotaInfty (Sum.inr u) = iotaOmega u := by rfl

/-! ### 5. Non-canonicity and failure to preserve classical concatenation -/

/-- Periodic alternating right-infinite word `(a b)^ω : ℕ → α` with `a` at even `0`-based indices
and `b` at odd `0`-based indices. -/
def alternatingOmega {α : Type*} (a b : α) : ℕ → α :=
  fun n ↦ if Even n then a else b

theorem alternatingOmega_def {α : Type*} (a b : α) :
    alternatingOmega a b = fun n ↦ if Even n then a else b := by rfl

@[simp, grind =]
theorem alternatingOmega_apply {α : Type*} (a b : α) (n : ℕ) :
    alternatingOmega a b n = if Even n then a else b := by rfl

theorem alternatingOmega_of_even {α : Type*} (a b : α) {n : ℕ} (hn : Even n) :
    alternatingOmega a b n = a := by
  simp [alternatingOmega_apply, hn]

theorem alternatingOmega_of_odd {α : Type*} (a b : α) {n : ℕ} (hn : Odd n) :
    alternatingOmega a b n = b := by
  simp [alternatingOmega_apply, Nat.not_even_iff_odd.mpr hn]

/-- Truncating `(a b)^ω` to an odd length `2 * k + 1` produces a word ending in `a`. -/
theorem omegaPrefix_alternatingOmega_odd {α : Type*} (a b : α) (k : ℕ) :
    omegaPrefix (2 * k + 1) (alternatingOmega a b) =
      omegaPrefix (2 * k) (alternatingOmega a b) * FreeMonoid.of a := by
  rw [omegaPrefix_succ, alternatingOmega_of_even a b ⟨k, by ring⟩]

/-- Truncating `(a b)^ω` to a positive even length `2 * (k + 1)` produces a word ending in `b`. -/
theorem omegaPrefix_alternatingOmega_even_succ {α : Type*} (a b : α) (k : ℕ) :
    omegaPrefix (2 * (k + 1)) (alternatingOmega a b) =
      omegaPrefix (2 * k + 1) (alternatingOmega a b) * FreeMonoid.of b := by
  have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [hlen, omegaPrefix_succ, alternatingOmega_of_odd a b ⟨k, rfl⟩]

/-- For distinct letters `a ≠ b`, `iotaOmega` fails to intertwine classical finite-infinite
concatenation with multiplication in `GeneralizedWordMonoid α`:
`ι_ω(a · (a b)^ω) ≠ ι(a) * ι_ω((a b)^ω)`. -/
theorem iotaOmega_prependFiniteWord_ne_mul {α : Type*} {a b : α} (hab : a ≠ b) :
    iotaOmega (prependFiniteWord (FreeMonoid.of a) (alternatingOmega a b)) ≠
      iota (FreeMonoid.of a) * iotaOmega (alternatingOmega a b) := by
  intro heq
  set v : ℕ → α := prependFiniteWord (FreeMonoid.of a) (alternatingOmega a b)
  rw [iotaOmega_def, iota_apply, iotaOmega_def, ← map_mul, mkGeneralizedWord_eq_iff,
    asymptoticWordEquiv_iff] at heq
  obtain ⟨ε₀, hε₀, h1⟩ := heq 1
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε₀)
  have hk_pos : 0 < (2 * (k + 1) : ℝ) := by positivity
  let ε : Ioc01 := ⟨1 / (2 * (k + 1) : ℝ), one_div_pos.mpr hk_pos,
    div_le_one_of_le₀ (by linarith) hk_pos.le⟩
  have hε_lt : (ε : ℝ) < ε₀ := by
    have hgt : 1 / ε₀ < 2 * ((k : ℝ) + 1) := by linarith
    exact (div_lt_iff₀ hk_pos).mpr
      (by have := (div_lt_iff₀ hε₀).mp hgt; linarith)
  have hε_lt1 : (ε : ℝ) < 1 := by
    change 1 / (2 * ((k : ℝ) + 1)) < 1
    exact (div_lt_one hk_pos).mpr (by linarith)
  have hinv : invWindow ε = 2 * (k + 1) := by
    rw [invWindow_def]
    have hval : (ε : ℝ)⁻¹ = ((2 * (k + 1) : ℕ) : ℝ) := by
      change (1 / (2 * ((k : ℝ) + 1)))⁻¹ = ((2 * (k + 1) : ℕ) : ℝ)
      rw [one_div, inv_inv]
      push_cast
      ring
    rw [hval, Nat.floor_natCast]
  have hv_last : v (2 * k + 1) = a := by
    have hle : (FreeMonoid.of a).toList.length ≤ 2 * k + 1 := by simp
    dsimp only [v]
    rw [prependFiniteWord_def, PiNat.prependWord_apply_of_le hle]
    have hsub : 2 * k + 1 - (FreeMonoid.of a).toList.length = 2 * k := by simp
    rw [hsub, alternatingOmega_of_even a b ⟨k, by ring⟩]
  have hlcs : lcs (truncationRawNet v ε)
      (FreeMonoid.of a * truncationRawNet (alternatingOmega a b) ε) = 0 := by
    rw [truncationRawNet_def, truncationRawNet_def, hinv]
    have hv_pref : omegaPrefix (2 * (k + 1)) v = omegaPrefix (2 * k + 1) v * FreeMonoid.of a := by
      have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [hlen, omegaPrefix_succ, hv_last]
    rw [hv_pref, omegaPrefix_alternatingOmega_even_succ, ← mul_assoc]
    exact lcs_mul_of_eq_zero_of_ne hab _ _
  have hbound := h1 ε hε_lt
  simp only [ModerateWordNet.mul_apply, truncationNet_apply, constModerateNet_apply, hlcs,
    min_zero] at hbound
  have h0 : (((0 : ℕ∞) : EReal)) = (((0 : ℕ) : ℕ∞) : EReal) := rfl
  rw [h0] at hbound
  have hbound' : ((1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ ((0 : ℕ) : ℝ) :=
    ereal_coe_le_natCast_enat_iff.mp hbound
  push_cast at hbound'
  linarith [logb_two_one_div_pos_of_lt_one hε_lt1]

/-- Reformulation of `iotaOmega_prependFiniteWord_ne_mul` in terms of `iotaInfty`. -/
theorem iotaInfty_prependFiniteWord_ne_mul {α : Type*} {a b : α} (hab : a ≠ b) :
    iotaInfty (Sum.inr (prependFiniteWord (FreeMonoid.of a) (alternatingOmega a b))) ≠
      iotaInfty (Sum.inl (FreeMonoid.of a)) * iotaInfty (Sum.inr (alternatingOmega a b)) :=
  iotaOmega_prependFiniteWord_ne_mul hab

/-- Quadratic-window truncation raw net `u[1..⌊ε⁻²⌋₊]` associated to `u : ℕ → α`. -/
noncomputable def quadTruncationRawNet {α : Type*} (u : ℕ → α) (ε : Ioc01) : FreeMonoid α :=
  omegaPrefix ⌊(ε : ℝ) ^ (-(2 : ℤ))⌋₊ u

theorem quadTruncationRawNet_def {α : Type*} (u : ℕ → α) (ε : Ioc01) :
    quadTruncationRawNet u ε = omegaPrefix ⌊(ε : ℝ) ^ (-(2 : ℤ))⌋₊ u := by rfl

/-- For every `u : ℕ → α`, the quadratic-window truncation net `quadTruncationRawNet u` is
moderate with growth exponent `N = 2`. -/
theorem isModerateWordNet_quadTruncationRawNet {α : Type*} (u : ℕ → α) :
    IsModerateWordNet (quadTruncationRawNet u) := by
  refine ⟨2, 1, zero_lt_one, 1, zero_lt_one, fun ε _ ↦ ?_⟩
  rw [quadTruncationRawNet_def, length_toList_omegaPrefix, one_mul]
  exact Nat.floor_le (zpow_nonneg (Ioc01.coe_nonneg ε) _)

/-- Bundled moderate word net of `⌊ε⁻²⌋₊`-truncations of `u : ℕ → α`. -/
noncomputable def quadTruncationNet {α : Type*} (u : ℕ → α) : ModerateWordNet α :=
  ⟨quadTruncationRawNet u, isModerateWordNet_quadTruncationRawNet u⟩

theorem quadTruncationNet_def {α : Type*} (u : ℕ → α) :
    quadTruncationNet u =
      ⟨quadTruncationRawNet u, isModerateWordNet_quadTruncationRawNet u⟩ := by rfl

@[simp, grind =]
theorem quadTruncationNet_apply {α : Type*} (u : ℕ → α) (ε : Ioc01) :
    (quadTruncationNet u).1 ε = quadTruncationRawNet u ε := by rfl

/-- Scale dependence of truncation: for distinct letters `a ≠ b`, truncating `(a b)^ω` at length
`⌊ε⁻¹⌋₊` and at length `⌊ε⁻²⌋₊` yields distinct elements of `GeneralizedWordMonoid α`. -/
theorem mkGeneralizedWord_truncationNet_ne_quadTruncationNet {α : Type*} {a b : α}
    (hab : a ≠ b) :
    mkGeneralizedWord (truncationNet (alternatingOmega a b)) ≠
      mkGeneralizedWord (quadTruncationNet (alternatingOmega a b)) := by
  intro heq
  rw [mkGeneralizedWord_eq_iff, asymptoticWordEquiv_iff] at heq
  obtain ⟨ε₀, hε₀, h1⟩ := heq 1
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε₀)
  have hden_pos : 0 < 4 * (k : ℝ) + 3 := by positivity
  let ε : Ioc01 := ⟨2 / (4 * (k : ℝ) + 3), div_pos zero_lt_two hden_pos,
    div_le_one_of_le₀ (by linarith) hden_pos.le⟩
  have hε_lt : (ε : ℝ) < ε₀ := by
    have hgt : 2 / ε₀ < 4 * (k : ℝ) + 3 := by linarith
    exact (div_lt_iff₀ hden_pos).mpr
      (by have := (div_lt_iff₀ hε₀).mp hgt; linarith)
  have hε_lt1 : (ε : ℝ) < 1 :=
    (div_lt_one hden_pos).mpr (by linarith)
  have hlin : invWindow ε = 2 * k + 1 := by
    rw [invWindow_def]
    have hinv : (ε : ℝ)⁻¹ = (4 * (k : ℝ) + 3) / 2 := by
      change (2 / (4 * (k : ℝ) + 3))⁻¹ = (4 * (k : ℝ) + 3) / 2
      rw [inv_div]
    rw [hinv, Nat.floor_eq_iff (by positivity)]
    constructor <;> (push_cast; linarith)
  have hquad : ⌊(ε : ℝ) ^ (-(2 : ℤ))⌋₊ = 2 * (2 * k ^ 2 + 3 * k + 1) := by
    have hsq : (ε : ℝ) ^ (-(2 : ℤ)) = ((4 * (k : ℝ) + 3) / 2) ^ 2 := by
      change (2 / (4 * (k : ℝ) + 3)) ^ (-(2 : ℤ)) = ((4 * (k : ℝ) + 3) / 2) ^ 2
      rw [zpow_neg, zpow_ofNat, ← inv_pow, inv_div]
    rw [hsq, Nat.floor_eq_iff (by positivity)]
    constructor <;> (push_cast; nlinarith)
  have hlcs : lcs (truncationRawNet (alternatingOmega a b) ε)
      (quadTruncationRawNet (alternatingOmega a b) ε) = 0 := by
    rw [truncationRawNet_def, quadTruncationRawNet_def, hlin, hquad,
      omegaPrefix_alternatingOmega_odd, omegaPrefix_alternatingOmega_even_succ]
    exact lcs_mul_of_eq_zero_of_ne hab _ _
  have hbound := h1 ε hε_lt
  simp only [truncationNet_apply, quadTruncationNet_apply, hlcs, min_zero] at hbound
  have h0 : (((0 : ℕ∞) : EReal)) = (((0 : ℕ) : ℕ∞) : EReal) := rfl
  rw [h0] at hbound
  have hbound' : ((1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ ((0 : ℕ) : ℝ) :=
    ereal_coe_le_natCast_enat_iff.mp hbound
  push_cast at hbound'
  linarith [logb_two_one_div_pos_of_lt_one hε_lt1]

/-! ### 6. Injectivity of `iotaInfty` and strict inclusion -/

/-- Whenever two distinct infinite words `u ≠ v` are truncated beyond their first difference
`PiNat.firstDiff u v < n`, their longest common prefix has exact length `PiNat.firstDiff u v`. -/
theorem lcp_omegaPrefix_eq_firstDiff {α : Type*} {u v : ℕ → α} (hne : u ≠ v) {n : ℕ}
    (hn : PiNat.firstDiff u v < n) :
    lcp (omegaPrefix n u) (omegaPrefix n v) = (PiNat.firstDiff u v : ℕ∞) := by
  set d := PiNat.firstDiff u v
  have hd_le : d ≤ n := hn.le
  have hge : (d : ℕ∞) ≤ lcp (omegaPrefix n u) (omegaPrefix n v) := by
    rw [natCast_le_lcp_iff]
    refine Or.inr ⟨by simp [hd_le], by simp [hd_le], ?_⟩
    rw [wordPrefix_omegaPrefix_of_le hd_le, wordPrefix_omegaPrefix_of_le hd_le,
      omegaPrefix_eq_omegaPrefix_iff]
    exact fun i hi ↦ PiNat.apply_eq_of_lt_firstDiff hi
  have hpref_ne : omegaPrefix n u ≠ omegaPrefix n v := fun heq ↦
    PiNat.apply_firstDiff_ne hne (omegaPrefix_eq_omegaPrefix_iff.mp heq d hn)
  cases hlcp : lcp (omegaPrefix n u) (omegaPrefix n v) using ENat.recTopCoe with
  | top => exact (hpref_ne (lcp_eq_top_iff.mp hlcp)).elim
  | coe m =>
    rw [hlcp] at hge
    have hdm : d ≤ m := Nat.cast_le.mp hge
    have hnot : ¬ (d + 1 ≤ m) := fun hdm1 ↦ by
      have h1 : ((d + 1 : ℕ) : ℕ∞) ≤ lcp (omegaPrefix n u) (omegaPrefix n v) := by
        rw [hlcp]; exact Nat.cast_le.mpr hdm1
      have hpref := wordPrefix_eq_of_le_lcp h1
      rw [wordPrefix_omegaPrefix_of_le hn, wordPrefix_omegaPrefix_of_le hn] at hpref
      exact PiNat.apply_firstDiff_ne hne
        (omegaPrefix_eq_omegaPrefix_iff.mp hpref d (Nat.lt_succ_self d))
    exact congrArg Nat.cast (by omega : m = d)

/-- The infinite-word truncation map `iotaOmega : (ℕ → α) → GeneralizedWordMonoid α` is
injective. -/
theorem iotaOmega_injective {α : Type*} : Function.Injective (iotaOmega (α := α)) := by
  intro u v huv
  by_contra hne
  rw [iotaOmega_def, iotaOmega_def, mkGeneralizedWord_eq_iff, asymptoticWordEquiv_iff] at huv
  let d : ℕ := PiNat.firstDiff u v
  obtain ⟨ε₀, hε₀, hd1⟩ := huv (d + 1)
  have hev1 := eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, hd1⟩
  have hev2 := tendsto_invWindow_atZeroIoc.eventually_gt_atTop d
  have hev3 := tendsto_logb_two_one_div_atZeroIoc_atTop.eventually_gt_atTop 1
  obtain ⟨ε, hbound0, hd_lt_inv, hlog_gt1⟩ := (hev1.and (hev2.and hev3)).exists
  have hlcp : lcp (truncationRawNet u ε) (truncationRawNet v ε) = (d : ℕ∞) :=
    lcp_omegaPrefix_eq_firstDiff hne hd_lt_inv
  have hbound := hbound0.trans (enat_to_ereal_le_iff.mpr (min_le_left _ _))
  simp only [truncationNet_apply, hlcp] at hbound
  have hbound' : ((d + 1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (d : ℝ) :=
    ereal_coe_le_natCast_enat_iff.mp hbound
  push_cast at hbound'
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

@[grind =]
theorem iotaOmega_inj {α : Type*} {u v : ℕ → α} : iotaOmega u = iotaOmega v ↔ u = v :=
  iotaOmega_injective.eq_iff

/-- No embedded finite word `iota u` coincides with the truncation class `iotaOmega v` of an
infinite word. -/
theorem iota_ne_iotaOmega {α : Type*} (u : FreeMonoid α) (v : ℕ → α) :
    iota u ≠ iotaOmega v := by
  intro heq
  rw [iotaOmega_def] at heq
  obtain ⟨ε₀, hε₀, hev⟩ := mkGeneralizedWord_eq_iota_iff.mp heq.symm
  have hev1 : ∀ᶠ ε : Ioc01 in atZeroIoc, truncationRawNet v ε = u :=
    eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, hev⟩
  have hev2 : ∀ᶠ ε : Ioc01 in atZeroIoc, u.toList.length < invWindow ε :=
    tendsto_invWindow_atZeroIoc.eventually_gt_atTop u.toList.length
  obtain ⟨ε, h1, h2⟩ := (hev1.and hev2).exists
  have hlen := congrArg (fun w : FreeMonoid α ↦ w.toList.length) h1
  rw [length_toList_truncationRawNet] at hlen
  omega

/-- The combined truncation map `iotaInfty : ClassicalWord α → GeneralizedWordMonoid α` is
injective for every alphabet `α`. -/
theorem iotaInfty_injective {α : Type*} : Function.Injective (iotaInfty (α := α)) := by
  rintro (u₁ | u₁) (u₂ | u₂) h
  · exact congrArg Sum.inl (iota_injective h)
  · exact (iota_ne_iotaOmega u₁ u₂ h).elim
  · exact (iota_ne_iotaOmega u₂ u₁ h.symm).elim
  · exact congrArg Sum.inr (iotaOmega_injective h)

@[grind =]
theorem iotaInfty_inj {α : Type*} {x y : ClassicalWord α} :
    iotaInfty x = iotaInfty y ↔ x = y :=
  iotaInfty_injective.eq_iff

/-- The oscillating generalized word `oscillatingClass a b` does not belong to the embedded free
monoid `Set.range iota`. -/
theorem oscillatingClass_notMem_range_iota {α : Type*} (a b : α) :
    oscillatingClass a b ∉ Set.range (iota (α := α)) := by
  rintro ⟨u, hu⟩
  rw [oscillatingClass_def] at hu
  obtain ⟨ε₀, hε₀, hev⟩ := mkGeneralizedWord_eq_iota_iff.mp hu.symm
  have hev1 : ∀ᶠ ε : Ioc01 in atZeroIoc, oscillatingRawNet a b ε = u :=
    eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, fun ε hε ↦ by
      simpa only [oscillatingNet_apply] using hev ε hε⟩
  have hev2 : ∀ᶠ ε : Ioc01 in atZeroIoc, u.toList.length < invWindow ε :=
    tendsto_invWindow_atZeroIoc.eventually_gt_atTop u.toList.length
  obtain ⟨ε, h1, h2⟩ := (hev1.and hev2).exists
  have hlen := congrArg (fun w : FreeMonoid α ↦ w.toList.length) h1
  rw [length_toList_oscillatingRawNet] at hlen
  omega

/-- Reformulation of `oscillatingClass_notMem_range_iota` via `iotaInfty '' Set.range Sum.inl`. -/
theorem oscillatingClass_notMem_image_inl_iotaInfty {α : Type*} (a b : α) :
    oscillatingClass a b ∉ iotaInfty '' Set.range (Sum.inl : FreeMonoid α → ClassicalWord α) := by
  rintro ⟨_, ⟨u, rfl⟩, hu⟩
  exact oscillatingClass_notMem_range_iota a b ⟨u, hu⟩

/-- For distinct letters `a ≠ b`, the oscillating generalized word `oscillatingClass a b` does
not belong to `Set.range iotaOmega`: no classical right-infinite word represents it under
`⌊ε⁻¹⌋₊`-truncation. -/
theorem oscillatingClass_notMem_range_iotaOmega {α : Type*} {a b : α} (hab : a ≠ b) :
    oscillatingClass a b ∉ Set.range (iotaOmega (α := α)) := by
  rintro ⟨u, hu⟩
  rw [iotaOmega_def, oscillatingClass_def, mkGeneralizedWord_eq_iff,
    asymptoticWordEquiv_iff] at hu
  obtain ⟨ε₀, hε₀, h2⟩ := hu 2
  refine not_exists_eventually_wordPrefix_one_oscillatingRawNet hab
    ⟨u 0, min ε₀ (1 / 2), lt_min hε₀ (by norm_num), fun ε hε ↦ ?_⟩
  have hε₀_lt : (ε : ℝ) < ε₀ := hε.trans_le (min_le_left _ _)
  have hε_le2 : (ε : ℝ) ≤ 1 / 2 := (hε.trans_le (min_le_right _ _)).le
  have hlog_ge1 : 1 ≤ Real.logb 2 (1 / (ε : ℝ)) := by
    have hge2 : (2 : ℝ) ≤ 1 / (ε : ℝ) :=
      (le_div_iff₀ (Ioc01.coe_pos ε)).mpr (by linarith)
    have hmono := Real.logb_le_logb_of_le one_lt_two (by norm_num : (0 : ℝ) < 2) hge2
    rwa [Real.logb_self_eq_one one_lt_two] at hmono
  have h2ε := h2 ε hε₀_lt
  simp only [truncationNet_apply, oscillatingNet_apply] at h2ε
  have hreal : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) := by
    push_cast
    linarith
  have h1_le_ereal : (((1 : ℕ) : ℕ∞) : EReal) ≤
      (((2 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) := by
    have hcast : (((1 : ℕ) : ℕ∞) : EReal) = ((1 : ℝ) : EReal) := by simp
    rw [hcast]
    exact_mod_cast hreal
  have hlcp : ((1 : ℕ) : ℕ∞) ≤ lcp (truncationRawNet u ε) (oscillatingRawNet a b ε) := by
    rw [← enat_to_ereal_le_iff]
    exact (h1_le_ereal.trans h2ε).trans (enat_to_ereal_le_iff.mpr (min_le_left _ _))
  have hpref := wordPrefix_eq_of_le_lcp hlcp
  rw [truncationRawNet_def, wordPrefix_omegaPrefix_of_le (one_le_invWindow ε),
    omegaPrefix_one_eq_of] at hpref
  exact hpref.symm

/-- Reformulation of `oscillatingClass_notMem_range_iotaOmega` via
`iotaInfty '' Set.range Sum.inr`. -/
theorem oscillatingClass_notMem_image_inr_iotaInfty {α : Type*} {a b : α} (hab : a ≠ b) :
    oscillatingClass a b ∉
      iotaInfty '' Set.range (Sum.inr : (ℕ → α) → ClassicalWord α) := by
  rintro ⟨_, ⟨u, rfl⟩, hu⟩
  exact oscillatingClass_notMem_range_iotaOmega hab ⟨u, hu⟩

/-- Proper extension over classical words: for `a ≠ b`, `oscillatingClass a b` lies outside the
entire image `Set.range iotaInfty` of `ClassicalWord α`. -/
theorem oscillatingClass_notMem_range_iotaInfty {α : Type*} {a b : α} (hab : a ≠ b) :
    oscillatingClass a b ∉ Set.range (iotaInfty (α := α)) := by
  rintro ⟨u | u, h⟩
  · exact oscillatingClass_notMem_range_iota a b ⟨u, h⟩
  · exact oscillatingClass_notMem_range_iotaOmega hab ⟨u, h⟩

/-- Strict inclusion of the classical word universe in `GeneralizedWordMonoid α`: over any
alphabet with at least two distinct letters, `Set.range iotaInfty ⊂ Set.univ`. -/
theorem range_iotaInfty_ssubset_univ {α : Type*} [Nontrivial α] :
    Set.range (iotaInfty (α := α)) ⊂ Set.univ := by
  rw [Set.ssubset_univ_iff, Set.ne_univ_iff_exists_notMem]
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨oscillatingClass a b, oscillatingClass_notMem_range_iotaInfty hab⟩

/-- Over any alphabet with at least two distinct letters, the truncation injection
`iotaInfty : ClassicalWord α → GeneralizedWordMonoid α` is not surjective. -/
theorem not_surjective_iotaInfty {α : Type*} [Nontrivial α] :
    ¬ Function.Surjective (iotaInfty (α := α)) := by
  intro hsurj
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact oscillatingClass_notMem_range_iotaInfty hab (hsurj (oscillatingClass a b))

end Papers.arxiv_2608_20444

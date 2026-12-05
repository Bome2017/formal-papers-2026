module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "On Constructive
   Connectedness Properties", arXiv:2606.08455 (v1, June 2026),
   https://arxiv.org/abs/2606.08455. Original paper copyright (c) 2026 Douglas S. Bridges,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2606_08455.RealIntervals

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Constructive Interval Density and Bishop's Brouwerian Counterexample

This module formalizes Subsection *Concluding remarks* (`ll. 330–384`) of Douglas S. Bridges,
*On Constructive Connectedness Properties* (`arXiv:2606.08455v1`), covering:

1. **Open-interval density for constructively connected subsets of `ℝ`** (,
   ll. 335–348): whenever `S ⊆ ℝ` is constructively connected and `a, b ∈ S` satisfy `a < b`, the
   open-set cover `S ∩ (-∞, x + δ)` and `S ∩ (x - δ, ∞)` yields `S ∩ (a, b)` dense in `[a, b]`
   (`IsConstructiveConnected.exists_mem_inter_Ioo_dist_lt`,
   `IsConstructiveConnected.Icc_subset_closure_inter_Ioo`,
   `IsConstructiveConnected.dense_inter_Ioo`).
2. **Bishop's Brouwerian example and `LLPO`** (ll. 356–384):
   - Binary sequences (`IsBinarySeq`), the at-most-one-`1` condition `a m * a n = 0` for `m ≠ n`
     (`AtMostOneOne`), and the Lesser Limited Principle of Omniscience (`LLPO`).
   - Bishop's signed fleeing real `bishopSignedReal a ∈ [-1 / 2, 1 / 2] ⊂ (-1, 1)` and the
     uniformly continuous piecewise linear map `bishopCounterexampleMap c : [0, 1] → [-1, 1]`,
     whose range is totally bounded, located, constructively connected, and contains `-1` and
     `1`.
   - Reductions proving `LLPO` from the hypothesis that every uniformly continuous map
     `[0, 1] → [-1, 1]` has property (ii) of Theorem 1 or Theorem 2
     (`llpo_of_forall_range_uniformContinuous_Ioo_subset`,
     `llpo_of_forall_range_uniformContinuous_Icc_subset`), and hence from the constructive
     implication `connected → O-connected` or `connected → C-connected`
     (`llpo_of_isConstructiveConnected_implies_isOConnected`,
     `llpo_of_isConstructiveConnected_implies_isCConnected`).

## Main declarations

- `Papers.arxiv_2606_08455.IsConstructiveConnected.exists_mem_inter_Ioo_dist_lt`,
  `Papers.arxiv_2606_08455.IsConstructiveConnected.Icc_subset_closure_inter_Ioo`,
  `Papers.arxiv_2606_08455.IsConstructiveConnected.dense_inter_Ioo`:
  Lemma 3 and metric and subspace-density formulations.
- `Papers.arxiv_2606_08455.IsBinarySeq`, `Papers.arxiv_2606_08455.AtMostOneOne`,
  `Papers.arxiv_2606_08455.LLPO`, `Papers.arxiv_2606_08455.bishopSignedReal`,
  `Papers.arxiv_2606_08455.bishopCounterexampleFn`,
  `Papers.arxiv_2606_08455.bishopCounterexampleMap`:
  binary sequences, `LLPO`, Bishop's signed fleeing real, and the uniformly continuous
  counterexample family `[0, 1] → [-1, 1]`.
- `Papers.arxiv_2606_08455.llpo_of_forall_range_uniformContinuous_Ioo_subset`,
  `Papers.arxiv_2606_08455.llpo_of_forall_range_uniformContinuous_Icc_subset`,
  `Papers.arxiv_2606_08455.llpo_of_isConstructiveConnected_implies_isOConnected`,
  `Papers.arxiv_2606_08455.llpo_of_isConstructiveConnected_implies_isCConnected`:
  Brouwerian reductions from the interval properties and connectedness implications to `LLPO`.

## Source correspondence

- `On_constructive_connectedness_properties.tex`
  (`arXiv:2606.08455v1`), `\subsection{Concluding remarks}`:
  -  (Lemma 3, ll. 335–348):
    `IsConstructiveConnected.exists_mem_inter_Ioo_dist_lt`,
    `IsConstructiveConnected.Icc_subset_closure_inter_Ioo`,
    `IsConstructiveConnected.dense_inter_Ioo`.
  - Bishop's Brouwerian example and `LLPO` (ll. 356–384):
    `LLPO`, `bishopSignedReal`, `bishopCounterexampleFn`, `bishopCounterexampleMap`,
    `llpo_of_forall_range_uniformContinuous_Ioo_subset`,
    `llpo_of_forall_range_uniformContinuous_Icc_subset`,
    `llpo_of_isConstructiveConnected_implies_isOConnected`,
    `llpo_of_isConstructiveConnected_implies_isCConnected`.

## Formalization Notes

- In `On_constructive_connectedness_properties.tex` (`arXiv:2606.08455v1`), lines 371–373
  state `LLPO` in prose for "a binary sequence with at most one term equal to $0$" while the
  accompanying parenthetical formula `$a_m a_n = 0$ for all distinct $m$ and $n$` and conclusion
  require at most one term equal to `1` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_08455

open Filter Metric Set
open scoped Topology

/-! ### Lemma 3: Open-Interval Density for Constructively Connected Subsets of `ℝ` -/

section OpenIntervalDensity

/-- Metric `ε`-approximation core of **Lemma 3**: if `S ⊆ ℝ` is
constructively connected, `a, b ∈ S`, and `x ∈ (a, b)`, then for every `ε > 0` there exists
`y ∈ S ∩ (a, b)` with `dist x y < ε`, proved via the open cover `S ∩ (-∞, x + δ)` and
`S ∩ (x - δ, ∞)`. -/
theorem IsConstructiveConnected.exists_mem_inter_Ioo_dist_lt {S : Set ℝ}
    (hS : IsConstructiveConnected S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) {x : ℝ}
    (hx : x ∈ Set.Ioo a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S ∩ Set.Ioo a b, dist x y < ε := by
  let δ : ℝ := min ε (min (x - a) (b - x))
  have hδ_pos : 0 < δ := lt_min hε (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  let U : Set ↥S := (Subtype.val : ↥S → ℝ) ⁻¹' Set.Iio (x + δ)
  let V : Set ↥S := (Subtype.val : ↥S → ℝ) ⁻¹' Set.Ioi (x - δ)
  have hUa : (⟨a, ha⟩ : ↥S) ∈ U := by
    rw [mem_preimage, mem_Iio]
    linarith [hx.1, hδ_pos]
  have hVb : (⟨b, hb⟩ : ↥S) ∈ V := by
    rw [mem_preimage, mem_Ioi]
    linarith [hx.2, hδ_pos]
  have hUV : U ∪ V = Set.univ := by
    ext z
    simp only [U, V, mem_union, mem_preimage, mem_Iio, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge (z : ℝ) (x + δ) with hz | hz
    · exact Or.inl hz
    · exact Or.inr (by linarith)
  obtain ⟨y, hyU, hyV⟩ := isConstructiveConnected_iff.mp hS U V ⟨_, hUa⟩ ⟨_, hVb⟩
    (isOpen_preimage_val isOpen_Iio) (isOpen_preimage_val isOpen_Ioi) hUV
  have hy_lt : (y : ℝ) < x + δ := mem_preimage.mp hyU
  have hy_gt : x - δ < (y : ℝ) := mem_preimage.mp hyV
  have hδ_eps : δ ≤ ε := min_le_left _ _
  have hδ_left : δ ≤ x - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_right : δ ≤ b - x := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(y : ℝ), ⟨y.2, by linarith, by linarith⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lemma 3**: if `S ⊆ ℝ` is constructively connected and `a, b ∈ S` with
`a < b`, then `S ∩ (a, b)` is dense in `[a, b]`. -/
theorem IsConstructiveConnected.Icc_subset_closure_inter_Ioo {S : Set ℝ}
    (hS : IsConstructiveConnected S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    Set.Icc a b ⊆ closure (S ∩ Set.Ioo a b) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let m : ℝ := (a + b) / 2
  let r : ℝ := min (1 / 2 : ℝ) ((ε / 2) / (b - a + 1))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (half_pos hε) (by linarith))
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_le_eps : r ≤ (ε / 2) / (b - a + 1) := min_le_right _ _
  let x' : ℝ := (1 - r) * x + r * m
  have hx'_mem : x' ∈ Set.Ioo a b := by
    have ha_lt_m : a < m := by dsimp only [m]; linarith
    have hm_lt_b : m < b := by dsimp only [m]; linarith
    have hx_ge : (1 - r) * a + r * m ≤ x' := by
      dsimp only [x']
      nlinarith [hx.1, hr_le_half]
    have hx_le : x' ≤ (1 - r) * b + r * m := by
      dsimp only [x']
      nlinarith [hx.2, hr_le_half]
    refine ⟨?_, ?_⟩
    · calc
        a < a + r * (m - a) := lt_add_of_pos_right a (mul_pos hr_pos (sub_pos.mpr ha_lt_m))
        _ = (1 - r) * a + r * m := by ring
        _ ≤ x' := hx_ge
    · calc
        x' ≤ (1 - r) * b + r * m := hx_le
        _ = b - r * (b - m) := by ring
        _ < b := sub_lt_self b (mul_pos hr_pos (sub_pos.mpr hm_lt_b))
  have hx_dist : dist x x' < ε / 2 := by
    have hxm : |x - m| ≤ b - a := by
      rw [abs_le]
      dsimp only [m]
      exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    have hdiff : x - x' = r * (x - m) := by dsimp only [x']; ring
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hr_pos]
    have hbound : r * |x - m| ≤ ((ε / 2) / (b - a + 1)) * (b - a) :=
      mul_le_mul hr_le_eps hxm (abs_nonneg _) (by positivity)
    have hlt : ((ε / 2) / (b - a + 1)) * (b - a) < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith [hε]
    exact hbound.trans_lt hlt
  obtain ⟨y, hyS, hy_dist⟩ := hS.exists_mem_inter_Ioo_dist_lt ha hb hx'_mem (half_pos hε)
  refine ⟨y, hyS, (dist_triangle x x' y).trans_lt ?_⟩
  linarith

/-- Subspace density formulation of Lemma : for a constructively connected set
`S ⊆ ℝ` with `a, b ∈ S` and `a < b`, the preimage of `S ∩ (a, b)` in `↥[a, b]` is dense. -/
theorem IsConstructiveConnected.dense_inter_Ioo {S : Set ℝ}
    (hS : IsConstructiveConnected S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    Dense ((Subtype.val : ↥(Set.Icc a b) → ℝ) ⁻¹' (S ∩ Set.Ioo a b)) := by
  intro ⟨x, hx⟩
  rw [mem_closure_subtype_iff_image]
  have himg : (Subtype.val : ↥(Set.Icc a b) → ℝ) ''
      ((Subtype.val : ↥(Set.Icc a b) → ℝ) ⁻¹' (S ∩ Set.Ioo a b)) = S ∩ Set.Ioo a b := by
    ext y
    exact ⟨fun ⟨_, hy, heq⟩ ↦ heq ▸ hy, fun hy ↦ ⟨⟨y, hy.2.1.le, hy.2.2.le⟩, hy, rfl⟩⟩
  rw [himg]
  exact hS.Icc_subset_closure_inter_Ioo ha hb hab hx

end OpenIntervalDensity

/-! ### `LLPO`, Bishop's Signed Fleeing Real, and the Counterexample Family -/

section OmniscienceAndSignedReal

/-- A binary sequence `a : ℕ → ℕ` takes values only in `{0, 1}`. -/
def IsBinarySeq (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, a n = 0 ∨ a n = 1

/-- Equational unfolding of `IsBinarySeq`. -/
theorem isBinarySeq_def (a : ℕ → ℕ) :
    IsBinarySeq a ↔ ∀ n : ℕ, a n = 0 ∨ a n = 1 :=
  Iff.rfl

/-- Characterization of `IsBinarySeq`. -/
@[simp, grind =]
theorem isBinarySeq_iff {a : ℕ → ℕ} :
    IsBinarySeq a ↔ ∀ n : ℕ, a n = 0 ∨ a n = 1 :=
  Iff.rfl

/-- Every entry of a binary sequence is `≤ 1`. -/
theorem IsBinarySeq.le_one {a : ℕ → ℕ} (ha : IsBinarySeq a) (n : ℕ) : a n ≤ 1 := by
  rcases ha n with h | h <;> omega

/-- A sequence `a : ℕ → ℕ` has at most one nonzero entry (and in particular at most one `1` when
binary) in Bridges' formulation `a m * a n = 0` for all `m ≠ n`. -/
def AtMostOneOne (a : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, m ≠ n → a m * a n = 0

/-- Equational unfolding of `AtMostOneOne`. -/
theorem atMostOneOne_def (a : ℕ → ℕ) :
    AtMostOneOne a ↔ ∀ m n : ℕ, m ≠ n → a m * a n = 0 :=
  Iff.rfl

/-- Characterization of `AtMostOneOne`. -/
@[simp, grind =]
theorem atMostOneOne_iff {a : ℕ → ℕ} :
    AtMostOneOne a ↔ ∀ m n : ℕ, m ≠ n → a m * a n = 0 :=
  Iff.rfl

/-- A sequence satisfies `AtMostOneOne` if and only if at most one index has a nonzero value. -/
theorem atMostOneOne_iff_unique_nonzero {a : ℕ → ℕ} :
    AtMostOneOne a ↔ ∀ m n : ℕ, a m ≠ 0 → a n ≠ 0 → m = n := by
  constructor
  · intro h m n hm hn
    by_contra hne
    exact mul_ne_zero hm hn (h m n hne)
  · intro h m n hne
    by_contra hmul
    exact hne (h m n (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul))

/-- If `AtMostOneOne a` and `a k ≠ 0`, then `a j = 0` for every `j ≠ k`. -/
theorem AtMostOneOne.eq_zero_of_ne_of_ne_zero {a : ℕ → ℕ} (h : AtMostOneOne a) {j k : ℕ}
    (hjk : j ≠ k) (hk : a k ≠ 0) : a j = 0 :=
  (mul_eq_zero.mp (h j k hjk)).resolve_right hk

/-- The *Lesser Limited Principle of Omniscience* (`LLPO`): for every binary sequence `a : ℕ → ℕ`
with at most one term equal to `1` (`a m * a n = 0` for all `m ≠ n`), either `a (2 * k) = 0` for
all `k` or `a (2 * k + 1) = 0` for all `k`. -/
def LLPO : Prop :=
  ∀ a : ℕ → ℕ, IsBinarySeq a → AtMostOneOne a →
    (∀ k : ℕ, a (2 * k) = 0) ∨ (∀ k : ℕ, a (2 * k + 1) = 0)

/-- Equational unfolding of `LLPO`. -/
theorem llpo_def :
    LLPO ↔ ∀ a : ℕ → ℕ, IsBinarySeq a → AtMostOneOne a →
      (∀ k : ℕ, a (2 * k) = 0) ∨ (∀ k : ℕ, a (2 * k + 1) = 0) :=
  Iff.rfl

/-- Characterization of `LLPO`. -/
@[simp, grind =]
theorem llpo_iff :
    LLPO ↔ ∀ a : ℕ → ℕ, IsBinarySeq a → AtMostOneOne a →
      (∀ k : ℕ, a (2 * k) = 0) ∨ (∀ k : ℕ, a (2 * k + 1) = 0) :=
  Iff.rfl

/-- Bishop's signed fleeing real `∑' n, (-1) ^ n * a n / 2 ^ (n + 1)` associated to a binary
sequence `a : ℕ → ℕ`. -/
noncomputable def bishopSignedReal (a : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n * (a n : ℝ)) / (2 : ℝ) ^ (n + 1)

/-- Equational unfolding of `bishopSignedReal`. -/
theorem bishopSignedReal_def (a : ℕ → ℕ) :
    bishopSignedReal a = ∑' n : ℕ, ((-1 : ℝ) ^ n * (a n : ℝ)) / (2 : ℝ) ^ (n + 1) := by
  rfl

/-- For the all-zero sequence, `bishopSignedReal` equals `0`. -/
@[simp]
theorem bishopSignedReal_zero : bishopSignedReal (fun _ ↦ 0) = 0 := by
  simp [bishopSignedReal_def]

/-- If `a N = 1` and `a m = 0` for all `m ≠ N`, then
`bishopSignedReal a = (-1) ^ N / 2 ^ (N + 1)`. -/
theorem bishopSignedReal_single_one {a : ℕ → ℕ} {N : ℕ} (hN : a N = 1)
    (hother : ∀ m : ℕ, m ≠ N → a m = 0) :
    bishopSignedReal a = (-1 : ℝ) ^ N / (2 : ℝ) ^ (N + 1) := by
  rw [bishopSignedReal_def, tsum_eq_single N]
  · simp [hN]
  · intro m hm
    simp [hother m hm]

private theorem bishopSignedReal_dichotomy {a : ℕ → ℕ} (hbin : IsBinarySeq a)
    (hone : AtMostOneOne a) :
    bishopSignedReal a = 0 ∨
      ∃ N : ℕ, a N = 1 ∧ bishopSignedReal a = (-1 : ℝ) ^ N / (2 : ℝ) ^ (N + 1) := by
  classical
  by_cases hzero : ∀ n : ℕ, a n = 0
  · left
    have hfun : a = fun _ ↦ 0 := funext hzero
    rw [hfun, bishopSignedReal_zero]
  · push Not at hzero
    obtain ⟨N, hN_ne⟩ := hzero
    have hN : a N = 1 := (hbin N).resolve_left hN_ne
    have hother : ∀ m : ℕ, m ≠ N → a m = 0 :=
      fun m hm ↦ hone.eq_zero_of_ne_of_ne_zero hm hN_ne
    exact Or.inr ⟨N, hN, bishopSignedReal_single_one hN hother⟩

/-- For a binary sequence with `AtMostOneOne`, `bishopSignedReal a ∈ [-1 / 2, 1 / 2]`. -/
theorem bishopSignedReal_mem_Icc {a : ℕ → ℕ} (hbin : IsBinarySeq a) (hone : AtMostOneOne a) :
    bishopSignedReal a ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  rcases bishopSignedReal_dichotomy hbin hone with h0 | ⟨N, _, hval⟩
  · rw [h0]
    norm_num
  · rw [hval]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (N + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_pos N)
      simpa using this
    have hinv : (1 : ℝ) / (2 : ℝ) ^ (N + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hpow
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (N + 1) := by positivity
    rcases neg_one_pow_eq_or ℝ N with hs | hs <;> rw [hs]
    · exact ⟨by linarith, hinv⟩
    · have h_eq : (-1 : ℝ) / (2 : ℝ) ^ (N + 1) = -(1 / (2 : ℝ) ^ (N + 1)) := by ring
      rw [h_eq]
      exact ⟨by linarith, by linarith⟩

/-- For a binary sequence with `AtMostOneOne`, `bishopSignedReal a ∈ (-1, 1)`. -/
theorem bishopSignedReal_mem_Ioo {a : ℕ → ℕ} (hbin : IsBinarySeq a) (hone : AtMostOneOne a) :
    bishopSignedReal a ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h := bishopSignedReal_mem_Icc hbin hone
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- If `bishopSignedReal a ≤ 0`, then `a (2 * k) = 0` for every `k : ℕ`. -/
theorem even_eq_zero_of_bishopSignedReal_nonpos {a : ℕ → ℕ} (hbin : IsBinarySeq a)
    (hone : AtMostOneOne a) (hle : bishopSignedReal a ≤ 0) (k : ℕ) : a (2 * k) = 0 := by
  by_contra hne
  have h1 : a (2 * k) = 1 := (hbin (2 * k)).resolve_left hne
  have hother : ∀ m : ℕ, m ≠ 2 * k → a m = 0 :=
    fun m hm ↦ hone.eq_zero_of_ne_of_ne_zero hm hne
  have hval := bishopSignedReal_single_one h1 hother
  have hpow_even : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow (even_two_mul k)
  rw [hpow_even] at hval
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (2 * k + 1) := by positivity
  linarith

/-- If `0 ≤ bishopSignedReal a`, then `a (2 * k + 1) = 0` for every `k : ℕ`. -/
theorem odd_eq_zero_of_bishopSignedReal_nonneg {a : ℕ → ℕ} (hbin : IsBinarySeq a)
    (hone : AtMostOneOne a) (hle : 0 ≤ bishopSignedReal a) (k : ℕ) : a (2 * k + 1) = 0 := by
  by_contra hne
  have h1 : a (2 * k + 1) = 1 := (hbin (2 * k + 1)).resolve_left hne
  have hother : ∀ m : ℕ, m ≠ 2 * k + 1 → a m = 0 :=
    fun m hm ↦ hone.eq_zero_of_ne_of_ne_zero hm hne
  have hval := bishopSignedReal_single_one h1 hother
  have hpow_odd : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow (odd_two_mul_add_one k)
  rw [hpow_odd, neg_div] at hval
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (2 * k + 2) := by positivity
  linarith

end OmniscienceAndSignedReal

section CounterexampleMap

/-- Bishop's three-piece linear map `bishopCounterexampleFn c : ℝ → ℝ` on `[0, 1]`:
linear from `(0, -1)` to `(1 / 3, c)` on `(-∞, 1 / 3]`, constant `c` on `[1 / 3, 2 / 3]`,
and linear from `(2 / 3, c)` to `(1, 1)` on `[2 / 3, ∞)`. -/
noncomputable def bishopCounterexampleFn (c x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then
    -1 + 3 * (c + 1) * x
  else if x ≤ 2 / 3 then
    c
  else
    c + 3 * (1 - c) * (x - 2 / 3)

/-- Equational unfolding of `bishopCounterexampleFn`. -/
theorem bishopCounterexampleFn_def (c x : ℝ) :
    bishopCounterexampleFn c x =
      if x ≤ 1 / 3 then -1 + 3 * (c + 1) * x
      else if x ≤ 2 / 3 then c
      else c + 3 * (1 - c) * (x - 2 / 3) := by
  rfl

/-- At `x = 0`, `bishopCounterexampleFn c 0 = -1`. -/
@[simp]
theorem bishopCounterexampleFn_zero (c : ℝ) : bishopCounterexampleFn c 0 = -1 := by
  rw [bishopCounterexampleFn_def]
  split_ifs <;> linarith

/-- At `x = 1`, `bishopCounterexampleFn c 1 = 1`. -/
@[simp]
theorem bishopCounterexampleFn_one (c : ℝ) : bishopCounterexampleFn c 1 = 1 := by
  rw [bishopCounterexampleFn_def]
  split_ifs <;> linarith

/-- On `[1 / 3, 2 / 3]`, `bishopCounterexampleFn c x = c`. -/
theorem bishopCounterexampleFn_of_mem_Icc {c x : ℝ} (hx : x ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
    bishopCounterexampleFn c x = c := by
  rw [bishopCounterexampleFn_def]
  rcases hx with ⟨h1, h2⟩
  split_ifs with hle1
  · have heq : x = 1 / 3 := le_antisymm hle1 h1
    rw [heq]
    ring
  · rfl

/-- For `x ≤ 1 / 3`, `bishopCounterexampleFn c x = -1 + 3 * (c + 1) * x`. -/
theorem bishopCounterexampleFn_of_le_third {c x : ℝ} (hx : x ≤ 1 / 3) :
    bishopCounterexampleFn c x = -1 + 3 * (c + 1) * x := by
  rw [bishopCounterexampleFn_def]
  split_ifs; rfl

/-- For `2 / 3 ≤ x`, `bishopCounterexampleFn c x = c + 3 * (1 - c) * (x - 2 / 3)`. -/
theorem bishopCounterexampleFn_of_two_thirds_le {c x : ℝ} (hx : 2 / 3 ≤ x) :
    bishopCounterexampleFn c x = c + 3 * (1 - c) * (x - 2 / 3) := by
  rw [bishopCounterexampleFn_def]
  split_ifs with h1 h2
  · linarith
  · have heq : x = 2 / 3 := le_antisymm h2 hx
    rw [heq]
    ring
  · rfl

/-- For every `c : ℝ`, `bishopCounterexampleFn c` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_bishopCounterexampleFn (c : ℝ) :
    Continuous (bishopCounterexampleFn c) := by
  have heq : bishopCounterexampleFn c = fun x ↦
      if x ≤ 1 / 3 then -1 + 3 * (c + 1) * x
      else if x ≤ 2 / 3 then c
      else c + 3 * (1 - c) * (x - 2 / 3) :=
    funext (bishopCounterexampleFn_def c)
  rw [heq]
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun x hx ↦ ?_
  · refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
      fun x hx ↦ ?_
    rw [hx]
    ring
  · rw [hx]
    split_ifs <;> linarith

/-- For `c ∈ [-1, 1]`, `bishopCounterexampleFn c` is monotone on `ℝ`. -/
theorem monotone_bishopCounterexampleFn {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    Monotone (bishopCounterexampleFn c) := by
  intro x y hxy
  rcases hc with ⟨hc1, hc2⟩
  simp_rw [bishopCounterexampleFn_def]
  split_ifs <;> nlinarith

/-- For `c ∈ [-1, 1]` and `x ∈ [0, 1]`, `bishopCounterexampleFn c x ∈ [-1, 1]`. -/
theorem bishopCounterexampleFn_mem_Icc {c x : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : bishopCounterexampleFn c x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmono := monotone_bishopCounterexampleFn hc
  have h0 : bishopCounterexampleFn c 0 ≤ bishopCounterexampleFn c x := hmono hx.1
  have h1 : bishopCounterexampleFn c x ≤ bishopCounterexampleFn c 1 := hmono hx.2
  rw [bishopCounterexampleFn_zero] at h0
  rw [bishopCounterexampleFn_one] at h1
  exact ⟨h0, h1⟩

/-- If `c < 1`, `1 / 3 ≤ x`, and `bishopCounterexampleFn c x = 0`, then `c ≤ 0`. -/
theorem le_zero_of_bishopCounterexampleFn_eq_zero_of_third_le {c x : ℝ} (hc : c < 1)
    (hx : 1 / 3 ≤ x) (hroot : bishopCounterexampleFn c x = 0) : c ≤ 0 := by
  rcases le_total x (2 / 3) with hle | hge
  · rw [bishopCounterexampleFn_of_mem_Icc ⟨hx, hle⟩] at hroot
    exact hroot.le
  · rw [bishopCounterexampleFn_of_two_thirds_le hge] at hroot
    have hnonneg : 0 ≤ 3 * (1 - c) * (x - 2 / 3) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.le)) (sub_nonneg.mpr hge)
    linarith

/-- If `-1 < c`, `x ≤ 2 / 3`, and `bishopCounterexampleFn c x = 0`, then `0 ≤ c`. -/
theorem zero_le_of_bishopCounterexampleFn_eq_zero_of_le_two_thirds {c x : ℝ} (hc : -1 < c)
    (hx : x ≤ 2 / 3) (hroot : bishopCounterexampleFn c x = 0) : 0 ≤ c := by
  rcases le_total (1 / 3) x with hge | hle
  · rw [bishopCounterexampleFn_of_mem_Icc ⟨hge, hx⟩] at hroot
    exact hroot.ge
  · rw [bishopCounterexampleFn_of_le_third hle] at hroot
    have hident : -1 + 3 * (c + 1) * x = c + 3 * (c + 1) * (x - 1 / 3) := by ring
    rw [hident] at hroot
    have hnonpos : 3 * (c + 1) * (x - 1 / 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

/-- Cotransitivity root-to-sign extraction: if `c ∈ (-1, 1)` and `bishopCounterexampleFn c x = 0`,
then `1 / 3 < x ∨ x < 2 / 3` resolves `c ≤ 0 ∨ 0 ≤ c`. -/
theorem le_zero_or_zero_le_of_bishopCounterexampleFn_eq_zero {c x : ℝ}
    (hc₁ : -1 < c) (hc₂ : c < 1) (hroot : bishopCounterexampleFn c x = 0) :
    c ≤ 0 ∨ 0 ≤ c := by
  have hcotrans : (1 / 3 : ℝ) < x ∨ x < 2 / 3 := by
    by_cases hx : (1 / 3 : ℝ) < x
    · exact Or.inl hx
    · exact Or.inr (lt_of_le_of_lt (le_of_not_gt hx) (by norm_num))
  rcases hcotrans with hgt | hlt
  · exact Or.inl (le_zero_of_bishopCounterexampleFn_eq_zero_of_third_le hc₂ hgt.le hroot)
  · exact Or.inr (zero_le_of_bishopCounterexampleFn_eq_zero_of_le_two_thirds hc₁ hlt.le hroot)

/-- Restriction of `bishopCounterexampleFn c` to a map `[0, 1] → [-1, 1]`. -/
noncomputable def bishopCounterexampleMap (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (x : ↥(Set.Icc (0 : ℝ) 1)) : ↥(Set.Icc (-1 : ℝ) 1) :=
  ⟨bishopCounterexampleFn c x.1, bishopCounterexampleFn_mem_Icc hc x.2⟩

/-- Equational unfolding of `bishopCounterexampleMap`. -/
theorem bishopCounterexampleMap_def (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (x : ↥(Set.Icc (0 : ℝ) 1)) :
    bishopCounterexampleMap c hc x =
      ⟨bishopCounterexampleFn c x.1, bishopCounterexampleFn_mem_Icc hc x.2⟩ := by
  rfl

/-- Real value of `bishopCounterexampleMap`. -/
@[simp]
theorem coe_bishopCounterexampleMap (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (x : ↥(Set.Icc (0 : ℝ) 1)) :
    (bishopCounterexampleMap c hc x : ℝ) = bishopCounterexampleFn c x.1 := by
  rfl

/-- `bishopCounterexampleMap c hc` is continuous on `[0, 1]`. -/
@[continuity, fun_prop]
theorem continuous_bishopCounterexampleMap (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    Continuous (bishopCounterexampleMap c hc) := by
  have heq : bishopCounterexampleMap c hc =
      fun x ↦ ⟨bishopCounterexampleFn c x.1, bishopCounterexampleFn_mem_Icc hc x.2⟩ :=
    funext (bishopCounterexampleMap_def c hc)
  rw [heq]
  exact ((continuous_bishopCounterexampleFn c).comp continuous_subtype_val).subtype_mk _

/-- `bishopCounterexampleMap c hc` is uniformly continuous on `[0, 1]`. -/
theorem uniformContinuous_bishopCounterexampleMap (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    UniformContinuous (bishopCounterexampleMap c hc) := by
  have : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact CompactSpace.uniformContinuous_of_continuous (continuous_bishopCounterexampleMap c hc)

/-- The ambient real range `Set.range (Subtype.val ∘ bishopCounterexampleMap c hc)` is located. -/
theorem isLocated_range_bishopCounterexampleMap (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    IsLocated (Set.range (Subtype.val ∘ bishopCounterexampleMap c hc)) :=
  isLocated_iff_nonempty.mpr ⟨-1, ⟨0, by norm_num⟩, by simp⟩

/-- The ambient real range `Set.range (Subtype.val ∘ bishopCounterexampleMap c hc)` is totally
bounded. -/
theorem totallyBounded_range_bishopCounterexampleMap (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    TotallyBounded (Set.range (Subtype.val ∘ bishopCounterexampleMap c hc)) := by
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).totallyBounded.subset ?_
  rintro y ⟨x, rfl⟩
  exact (bishopCounterexampleMap c hc x).2

/-- The ambient real range `Set.range (Subtype.val ∘ bishopCounterexampleMap c hc)` is
constructively connected. -/
theorem isConstructiveConnected_range_bishopCounterexampleMap (c : ℝ)
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    IsConstructiveConnected (Set.range (Subtype.val ∘ bishopCounterexampleMap c hc)) := by
  have hconn : IsConstructiveConnected ↥(Set.Icc (0 : ℝ) 1) :=
    isConstructiveConnected_Icc (by norm_num)
  exact hconn.range (continuous_subtype_val.comp (continuous_bishopCounterexampleMap c hc))

/-- `-1` belongs to `Set.range (Subtype.val ∘ bishopCounterexampleMap c hc)`. -/
theorem neg_one_mem_range_bishopCounterexampleMap (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    (-1 : ℝ) ∈ Set.range (Subtype.val ∘ bishopCounterexampleMap c hc) :=
  ⟨⟨0, by norm_num, by norm_num⟩, by simp⟩

/-- `1` belongs to `Set.range (Subtype.val ∘ bishopCounterexampleMap c hc)`. -/
theorem one_mem_range_bishopCounterexampleMap (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    (1 : ℝ) ∈ Set.range (Subtype.val ∘ bishopCounterexampleMap c hc) :=
  ⟨⟨1, by norm_num, by norm_num⟩, by simp⟩

end CounterexampleMap

/-! ### Brouwerian Reductions from Connectedness Properties to `LLPO` -/

section BrouwerianReductions

private theorem isLocated_totallyBounded_isConstructiveConnected_range_of_uniformContinuous
    {f : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (-1 : ℝ) 1)} (hf : UniformContinuous f) :
    IsLocated (Set.range (Subtype.val ∘ f)) ∧
      TotallyBounded (Set.range (Subtype.val ∘ f)) ∧
      IsConstructiveConnected (Set.range (Subtype.val ∘ f)) := by
  have hne : (Set.range (Subtype.val ∘ f)).Nonempty := ⟨_, ⟨⟨0, by norm_num, by norm_num⟩, rfl⟩⟩
  refine ⟨isLocated_iff_nonempty.mpr hne, ?_, ?_⟩
  · refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).totallyBounded.subset ?_
    rintro _ ⟨x, rfl⟩
    exact (f x).2
  · exact (isConstructiveConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).range
      (continuous_subtype_val.comp hf.continuous)

/-- If every uniformly continuous map `[0, 1] → [-1, 1]` has property (ii) of Theorem 2
(`a, b ∈ range f → a < b → (a, b) ⊆ range f`), then `LLPO` holds. -/
theorem llpo_of_forall_range_uniformContinuous_Ioo_subset
    (h : ∀ f : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (-1 : ℝ) 1), UniformContinuous f →
      ∀ a ∈ Set.range (Subtype.val ∘ f), ∀ b ∈ Set.range (Subtype.val ∘ f), a < b →
        Set.Ioo a b ⊆ Set.range (Subtype.val ∘ f)) :
    LLPO := by
  intro a hbin hone
  let c : ℝ := bishopSignedReal a
  have hc_Ioo : c ∈ Set.Ioo (-1 : ℝ) 1 := bishopSignedReal_mem_Ioo hbin hone
  have hc_Icc : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
  let f := bishopCounterexampleMap c hc_Icc
  have hsub := h f (uniformContinuous_bishopCounterexampleMap c hc_Icc)
    (-1) (neg_one_mem_range_bishopCounterexampleMap c hc_Icc)
    1 (one_mem_range_bishopCounterexampleMap c hc_Icc) (by norm_num)
  have hzero_mem : (0 : ℝ) ∈ Set.range (Subtype.val ∘ f) := hsub ⟨by norm_num, by norm_num⟩
  obtain ⟨x, hx⟩ := hzero_mem
  have hroot : bishopCounterexampleFn c x.1 = 0 := by simpa [f] using hx
  rcases le_zero_or_zero_le_of_bishopCounterexampleFn_eq_zero hc_Ioo.1 hc_Ioo.2 hroot with
      hle | hge
  · exact Or.inl (even_eq_zero_of_bishopSignedReal_nonpos hbin hone hle)
  · exact Or.inr (odd_eq_zero_of_bishopSignedReal_nonneg hbin hone hge)

/-- If every uniformly continuous map `[0, 1] → [-1, 1]` has property (ii) of Theorem 1
(`a, b ∈ range f → a < b → [a, b] ⊆ range f`), then `LLPO` holds. -/
theorem llpo_of_forall_range_uniformContinuous_Icc_subset
    (h : ∀ f : ↥(Set.Icc (0 : ℝ) 1) → ↥(Set.Icc (-1 : ℝ) 1), UniformContinuous f →
      ∀ a ∈ Set.range (Subtype.val ∘ f), ∀ b ∈ Set.range (Subtype.val ∘ f), a < b →
        Set.Icc a b ⊆ Set.range (Subtype.val ∘ f)) :
    LLPO :=
  llpo_of_forall_range_uniformContinuous_Ioo_subset fun f hf a ha b hb hab ↦
    Set.Ioo_subset_Icc_self.trans (h f hf a ha b hb hab)

/-- If every located, totally bounded, constructively connected subset of `ℝ` is O-connected, then
via Theorem  `LLPO` holds. -/
theorem llpo_of_isConstructiveConnected_implies_isOConnected
    (h : ∀ S : Set ℝ, IsLocated S → TotallyBounded S → IsConstructiveConnected S →
      IsOConnected S) :
    LLPO := by
  refine llpo_of_forall_range_uniformContinuous_Ioo_subset fun f hf a ha b hb hab ↦ ?_
  obtain ⟨hloc, htb, hconn⟩ :=
    isLocated_totallyBounded_isConstructiveConnected_range_of_uniformContinuous hf
  exact (h (Set.range (Subtype.val ∘ f)) hloc htb hconn).Ioo_subset_direct ha hb hab

/-- If every located, totally bounded, constructively connected subset of `ℝ` is C-connected, then
via Theorem  `LLPO` holds. -/
theorem llpo_of_isConstructiveConnected_implies_isCConnected
    (h : ∀ S : Set ℝ, IsLocated S → TotallyBounded S → IsConstructiveConnected S →
      IsCConnected S) :
    LLPO := by
  refine llpo_of_forall_range_uniformContinuous_Icc_subset fun f hf a ha b hb hab ↦ ?_
  obtain ⟨hloc, htb, hconn⟩ :=
    isLocated_totallyBounded_isConstructiveConnected_range_of_uniformContinuous hf
  exact (h (Set.range (Subtype.val ∘ f)) hloc htb hconn).Icc_subset_direct ha hb hab

end BrouwerianReductions

end Papers.arxiv_2606_08455

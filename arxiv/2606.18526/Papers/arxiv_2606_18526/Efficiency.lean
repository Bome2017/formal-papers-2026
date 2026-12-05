module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio F. G. Buono, "From Bits to
   Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD
   Interface of the MR-OTP", arXiv:2606.18526 (v1), https://arxiv.org/abs/2606.18526v1, DOI:
   https://doi.org/10.5281/zenodo.20723997. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2606_18526.Horner
public import Papers.arxiv_2606_18526.RejectionSampling
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Representational Efficiency over Binary OTP and Batched Key Extraction

This module formalizes Sections 5 and 9 of Fabio F. G. Buono, *"From Bits to Mixed-Radix Keys:
Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD Interface of the
MR-OTP"* (`arXiv:2606.18526v1`).

## Main declarations

* `binaryOverhead`, `prop_overhead_eq_zero_iff`, `prop_overhead_lt_len`, `prop_overhead_const`,
  `prop_overhead_pos_max`, `relativeBinarySaving`, `prop_efficiency_formula`,
  `multiSessionBinarySaving`, `table_overhead_and_efficiency_bounds`: binary overhead, relative
  savings over binary OTP, and numerical evaluations for natural alphabets.
* `batchedSamplerLaw`, `batchedSampler_stream_terminates`, `thm_batched_uniform`,
  `batchedMixedSamplerLaw`, `batchedMixedSampler_stream_terminates`, `thm_batched_mixed_uniform`,
  `sequentialExpectedBits`, `batchedExpectedBits`, `batchedExpectedBits_eq_expectedBits`,
  `deltaBatch`, `deltaBatch_eq_zero_iff`, `erratum_deltaBatch_three_counterexample`,
  `erratum_example_26_10_and_four`, `tendsto_deltaBatch_div_atTop`,
  `tendsto_clog_pow_div_atTop`: batched rejection sampling on `PMF.uniformFintype` and
  `streamMeasure`, sequential-vs-batched bit-cost comparison, and asymptotic per-digit saving.

## Source correspondence

* `sec:efficiency`, `def:overhead`, `prop:overhead`, `tab:overhead`, `prop:efficiency`:
  `binaryOverhead`, `prop_overhead_eq_zero_iff`, `prop_overhead_lt_len`, `prop_overhead_const`,
  `prop_overhead_pos_max`, `relativeBinarySaving`, `prop_efficiency_formula`,
  `multiSessionBinarySaving`, `table_overhead_and_efficiency_bounds`.
* `sec:batched`, `def:batched`, `thm:batched`, `prop:batched-cost`: `batchedSamplerLaw`,
  `batchedSampler_stream_terminates`, `thm_batched_uniform`, `batchedMixedSamplerLaw`,
  `batchedMixedSampler_stream_terminates`, `thm_batched_mixed_uniform`, `sequentialExpectedBits`,
  `batchedExpectedBits`, `batchedExpectedBits_eq_expectedBits`, `deltaBatch`,
  `deltaBatch_eq_zero_iff`, `tendsto_deltaBatch_div_atTop`, `tendsto_clog_pow_div_atTop`.

## Formalization Notes

* `prop:batched-cost` (`MR-OTPHorner.tex:1738-1763`): `deltaBatch b N = 0` holds iff
  `N * (⌈log₂ b⌉ - log₂ b) < 1` (`deltaBatch_eq_zero_iff`), rather than iff `b` is a power of `2`
  (counterexample `(b, N) = (3, 2)` in `erratum_deltaBatch_three_counterexample`).
* Unlabelled Example & Remark (`MR-OTPHorner.tex:1775-1798`): for `(b, N) = (26, 10)`,
  `⌈10 log₂ 26⌉ = 48` and `Δ_batch(26, 10) = 2` (`erratum_example_26_10_and_four`); as `N → ∞`,
  `Δ_batch(b, N) / N → ⌈log₂ b⌉ - log₂ b` (`tendsto_deltaBatch_div_atTop`) rather than
  `⌊log₂ b⌋ - log₂ b`.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_18526

open Filter Topology NNReal ENNReal

/-! ### Bridges between `⌈log₂ m⌉` and `Nat.clog 2 m` -/

/-- For every positive natural number `m`, the real ceiling `⌈Real.logb 2 m⌉` coincides with
`Nat.clog 2 m`. -/
theorem ceil_logb_two_natCast {m : ℕ} (hm : 0 < m) :
    ⌈Real.logb 2 (m : ℝ)⌉ = (Nat.clog 2 m : ℤ) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm1
  · simp
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hclog_pos : 0 < Nat.clog 2 m := Nat.clog_pos Nat.one_lt_two hm1
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · have hsub : ((Nat.clog 2 m : ℤ) - 1 : ℝ) = ((Nat.clog 2 m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hclog_pos]; push_cast; ring
      rw [hsub, Real.lt_logb_iff_rpow_lt one_lt_two hmR, Real.rpow_natCast]
      norm_cast
      by_contra hle
      push Not at hle
      have hclog_le := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hle
      omega
    · rw [Int.cast_natCast, Real.logb_le_iff_le_rpow one_lt_two hmR, Real.rpow_natCast]
      exact_mod_cast (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le_rfl

/-- Real-cast equality `(Nat.clog 2 m : ℝ) = (⌈Real.logb 2 (m : ℝ)⌉ : ℝ)` for `0 < m`. -/
private lemma natCast_clog_two_eq_ceil_logb {m : ℕ} (hm : 0 < m) :
    (Nat.clog 2 m : ℝ) = (⌈Real.logb 2 (m : ℝ)⌉ : ℝ) := by
  rw [ceil_logb_two_natCast hm, Int.cast_natCast]

/-- For `2 ≤ m`, `⌈Real.logb 2 m⌉ - Real.logb 2 m = 0` if and only if `m` is a power of `2`. -/
theorem ceil_logb_two_sub_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) :
    (⌈Real.logb 2 (m : ℝ)⌉ : ℝ) - Real.logb 2 (m : ℝ) = 0 ↔ ∃ k : ℕ, m = 2 ^ k := by
  have hm0 : 0 < m := by omega
  constructor
  · intro h
    have hlog : Real.logb 2 (m : ℝ) = (Nat.clog 2 m : ℝ) := by
      rw [natCast_clog_two_eq_ceil_logb hm0]; linarith
    refine ⟨Nat.clog 2 m, ?_⟩
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    have hrpow : (2 : ℝ) ^ Real.logb 2 (m : ℝ) = (m : ℝ) :=
      Real.rpow_logb zero_lt_two (by norm_num) hmR
    rw [hlog, Real.rpow_natCast] at hrpow
    exact_mod_cast hrpow.symm
  · rintro ⟨k, rfl⟩
    have hlog : Real.logb 2 (((2 ^ k : ℕ) : ℝ)) = (k : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        mul_one]
    rw [hlog, Int.ceil_natCast, Int.cast_natCast]
    ring

/-- For every positive `m`, `2 ^ Nat.clog 2 m ≤ 2 * m`. -/
theorem two_pow_clog_two_le_two_mul {m : ℕ} (hm : 0 < m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm1
  · norm_num
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos Nat.one_lt_two hm1
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hle
      push Not at hle
      have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hle
      omega
    calc
      2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hlt.le

/-- Rational lower bound `(p : ℝ) / q ≤ Real.logb 2 m` from integer power inequality
`2 ^ p ≤ m ^ q`. -/
theorem div_le_logb_two_of_pow_le {m p q : ℕ} (hm : 0 < m) (hq : 0 < q) (h : 2 ^ p ≤ m ^ q) :
    (p : ℝ) / (q : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hqR, mul_comm, ← Real.logb_pow, ← Nat.cast_pow]
  rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_natCast]
  exact_mod_cast h

/-- Rational upper bound `Real.logb 2 m ≤ (p : ℝ) / q` from integer power inequality
`m ^ q ≤ 2 ^ p`. -/
theorem logb_two_le_div_of_pow_le {m p q : ℕ} (hm : 0 < m) (hq : 0 < q) (h : m ^ q ≤ 2 ^ p) :
    Real.logb 2 (m : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hqR, mul_comm, ← Real.logb_pow, ← Nat.cast_pow]
  rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast]
  exact_mod_cast h

/-! ### Section 5: Representational Efficiency over Binary OTP -/

/-- Binary overhead `Δ(B) = ∑_{i=1}^L (⌈log₂ b_i⌉ - log₂ b_i)` of a base sequence `b` with respect
to binary OTP (`def:overhead`). -/
noncomputable def binaryOverhead {L : ℕ} (b : Fin L → ℕ) : ℝ :=
  ∑ i : Fin L, ((⌈Real.logb 2 (b i : ℝ)⌉ : ℝ) - Real.logb 2 (b i : ℝ))

/-- Definitional unfolding of `binaryOverhead`. -/
theorem binaryOverhead_def {L : ℕ} (b : Fin L → ℕ) :
    binaryOverhead b =
      ∑ i : Fin L, ((⌈Real.logb 2 (b i : ℝ)⌉ : ℝ) - Real.logb 2 (b i : ℝ)) := by rfl

/-- Expression of `binaryOverhead` in terms of `Nat.clog 2 (b i)` when all bases are positive. -/
theorem binaryOverhead_eq_clog {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 0 < b i) :
    binaryOverhead b = ∑ i : Fin L, ((Nat.clog 2 (b i) : ℝ) - Real.logb 2 (b i : ℝ)) := by
  rw [binaryOverhead]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [natCast_clog_two_eq_ceil_logb (hb i)]

/-- Nonnegativity of `binaryOverhead` (`def:overhead`). -/
theorem binaryOverhead_nonneg {L : ℕ} (b : Fin L → ℕ) : 0 ≤ binaryOverhead b := by
  rw [binaryOverhead]
  exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (Int.le_ceil _)

/-- Zero-overhead characterization (`prop:overhead` (i)): `Δ(B) = 0` if and only if every `b_i` is
a power of `2`. -/
theorem prop_overhead_eq_zero_iff {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 2 ≤ b i) :
    binaryOverhead b = 0 ↔ ∀ i, ∃ k : ℕ, b i = 2 ^ k := by
  rw [binaryOverhead,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (Int.le_ceil _)]
  exact ⟨fun h i ↦ (ceil_logb_two_sub_eq_zero_iff (hb i)).mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ (ceil_logb_two_sub_eq_zero_iff (hb i)).mpr (h i)⟩

/-- Strict length bound (`prop:overhead` (ii)): for any nonempty base sequence (`0 < L`),
`Δ(B) < L`. -/
theorem prop_overhead_lt_len {L : ℕ} (hL : 0 < L) (b : Fin L → ℕ) :
    binaryOverhead b < (L : ℝ) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [binaryOverhead]
  calc
    ∑ i : Fin L, ((⌈Real.logb 2 (b i : ℝ)⌉ : ℝ) - Real.logb 2 (b i : ℝ))
      < ∑ _i : Fin L, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
          linarith [Int.ceil_lt_add_one (Real.logb 2 (b i : ℝ))]
    _ = (L : ℝ) := by simp

/-- Constant-radix binary overhead (`prop:overhead` (iii)): for a uniform base sequence `b_i = m`,
`Δ(B) = L (⌈log₂ m⌉ - log₂ m)`. -/
theorem prop_overhead_const (L m : ℕ) :
    binaryOverhead (fun _ : Fin L ↦ m) =
      (L : ℝ) * ((⌈Real.logb 2 (m : ℝ)⌉ : ℝ) - Real.logb 2 (m : ℝ)) := by
  simp [binaryOverhead, mul_sub]

/-- Worst-case per-position overhead (`prop:overhead` (iv)): for every integer `k ≥ 1`, among all
bases `m` with `Nat.clog 2 m = k` (i.e. `2^(k-1) < m ≤ 2^k`), the per-position overhead
`⌈log₂ m⌉ - log₂ m` is maximized uniquely at `m = 2^(k-1) + 1`, and approaches `1` bit per position
as `k → ∞`. -/
theorem prop_overhead_pos_max :
    (∀ k : ℕ, 1 ≤ k →
      Nat.clog 2 (2 ^ (k - 1) + 1) = k ∧
      (∀ m : ℕ, Nat.clog 2 m = k →
        (⌈Real.logb 2 (m : ℝ)⌉ : ℝ) - Real.logb 2 (m : ℝ) ≤
          (k : ℝ) - Real.logb 2 ((2 ^ (k - 1) + 1 : ℕ) : ℝ)) ∧
      (∀ m : ℕ, Nat.clog 2 m = k →
        (((⌈Real.logb 2 (m : ℝ)⌉ : ℝ) - Real.logb 2 (m : ℝ) =
          (k : ℝ) - Real.logb 2 ((2 ^ (k - 1) + 1 : ℕ) : ℝ)) ↔ m = 2 ^ (k - 1) + 1))) ∧
    Tendsto (fun k : ℕ ↦ (k : ℝ) - Real.logb 2 ((2 ^ (k - 1) + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hpow_lt : 2 ^ (k - 1) < 2 ^ (k - 1) + 1 := Nat.lt_succ_self _
    have hpow_le : 2 ^ (k - 1) + 1 ≤ 2 ^ k := by
      have : 2 ^ (k - 1) + 1 ≤ 2 ^ (k - 1) + 2 ^ (k - 1) :=
        Nat.add_le_add_left Nat.one_le_two_pow _
      calc
        2 ^ (k - 1) + 1 ≤ 2 * 2 ^ (k - 1) := by omega
        _ = 2 ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hclog_max : Nat.clog 2 (2 ^ (k - 1) + 1) = k := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hpow_le
      · by_contra hlt
        push Not at hlt
        have hle' : Nat.clog 2 (2 ^ (k - 1) + 1) ≤ k - 1 := by omega
        have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hle'
        omega
    refine ⟨hclog_max, ?_, fun m hm ↦ ?_⟩
    · intro m hm
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp at hm; omega
        · exact hm_pos
      have hlow : 2 ^ (k - 1) < m := by
        by_contra hle; push Not at hle
        have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hle
        omega
      have hge : ((2 ^ (k - 1) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlow
      rw [← natCast_clog_two_eq_ceil_logb hm_pos, hm]
      have hlog_mono :
          Real.logb 2 ((2 ^ (k - 1) + 1 : ℕ) : ℝ) ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hge
      linarith
    · have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp at hm; omega
        · exact hm_pos
      rw [← natCast_clog_two_eq_ceil_logb hm_pos, hm]
      constructor
      · intro heq
        have hlog_eq : Real.logb 2 (m : ℝ) = Real.logb 2 ((2 ^ (k - 1) + 1 : ℕ) : ℝ) := by
          linarith
        have hinj := Real.logb_injOn_pos one_lt_two
          (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < m))
          (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < ((2 ^ (k - 1) + 1 : ℕ) : ℝ))) hlog_eq
        exact_mod_cast hinj
      · rintro rfl; rfl
  · have h_eq : ∀ᶠ k : ℕ in atTop,
        (k : ℝ) - Real.logb 2 ((2 ^ (k - 1) + 1 : ℕ) : ℝ) =
          1 - Real.logb 2 (1 + (2 : ℝ)⁻¹ ^ (k - 1)) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      have hpos2 : (0 : ℝ) < 1 + (2 : ℝ)⁻¹ ^ (k - 1) := by positivity
      have hcast : ((2 ^ (k - 1) + 1 : ℕ) : ℝ) =
          (2 : ℝ) ^ (k - 1) * (1 + (2 : ℝ)⁻¹ ^ (k - 1)) := by
        push_cast
        rw [mul_add, mul_one, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      rw [hcast, Real.logb_mul hpos1.ne' hpos2.ne', Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_sub hk, Nat.cast_one]
      ring
    rw [tendsto_congr' h_eq]
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k - 1)) atTop (𝓝 0) :=
      (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat 1)
    have hinner : Tendsto (fun k : ℕ ↦ 1 + (2 : ℝ)⁻¹ ^ (k - 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hpow
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) 1 :=
      Real.continuousOn_logb.continuousAt (compl_singleton_mem_nhds one_ne_zero)
    have hlog : Tendsto (fun k : ℕ ↦ Real.logb 2 (1 + (2 : ℝ)⁻¹ ^ (k - 1))) atTop (𝓝 0) := by
      simpa [Real.logb_one, Function.comp_def] using hcont.tendsto.comp hinner
    simpa using tendsto_const_nhds.sub hlog

/-- Relative binary saving `Δ(B) / (L ⌈log₂ b⌉)` for a uniform alphabet of size `b` and length
`L` (`prop:efficiency`). -/
noncomputable def relativeBinarySaving (b L : ℕ) : ℝ :=
  binaryOverhead (fun _ : Fin L ↦ b) / ((L : ℝ) * (⌈Real.logb 2 (b : ℝ)⌉ : ℝ))

/-- Definitional unfolding of `relativeBinarySaving`. -/
theorem relativeBinarySaving_def (b L : ℕ) :
    relativeBinarySaving b L =
      binaryOverhead (fun _ : Fin L ↦ b) / ((L : ℝ) * (⌈Real.logb 2 (b : ℝ)⌉ : ℝ)) := by rfl

/-- Closed-form relative binary saving (`prop:efficiency`): for a uniform alphabet of size `b ≥ 2`
and length `L > 0`, the relative binary saving equals `1 - log₂ b / ⌈log₂ b⌉`. -/
theorem prop_efficiency_formula {b L : ℕ} (hb : 2 ≤ b) (hL : 0 < L) :
    relativeBinarySaving b L = 1 - Real.logb 2 (b : ℝ) / (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) := by
  have hb0 : 0 < b := by omega
  have hclog_pos : 0 < Nat.clog 2 b := Nat.clog_pos Nat.one_lt_two hb
  have hceil_ne : (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) ≠ 0 := by
    rw [← natCast_clog_two_eq_ceil_logb hb0]
    exact Nat.cast_ne_zero.mpr hclog_pos.ne'
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [relativeBinarySaving, prop_overhead_const]
  field_simp [hL_ne, hceil_ne]

/-- Multi-session binary key material saving `N · L · (⌈log₂ b⌉ - log₂ b)` across `N` messages
of length `L` over an alphabet of size `b`. -/
noncomputable def multiSessionBinarySaving (N L b : ℕ) : ℝ :=
  (N : ℝ) * binaryOverhead (fun _ : Fin L ↦ b)

/-- Definitional unfolding of `multiSessionBinarySaving`. -/
theorem multiSessionBinarySaving_def (N L b : ℕ) :
    multiSessionBinarySaving N L b = (N : ℝ) * binaryOverhead (fun _ : Fin L ↦ b) := by rfl

/-- Closed-form expression for `multiSessionBinarySaving`. -/
theorem multiSessionBinarySaving_eq (N L b : ℕ) :
    multiSessionBinarySaving N L b =
      (N : ℝ) * (L : ℝ) * ((⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ)) := by
  rw [multiSessionBinarySaving, prop_overhead_const, mul_assoc]

/-- Verified numerical bounds for all nine alphabets in `tab:overhead`, the relative
savings in `prop:efficiency` (`≈ 6.0%` for `b = 26`, `≈ 16.9%` for `b = 10`, `≈ 13.6%` for
`b = 20`), and the multi-session amino-acid saving (`≈ 6.78 × 10^8` bits for `N = 10^6`,
`L = 1000`). -/
theorem table_overhead_and_efficiency_bounds :
    (binaryOverhead (fun _ : Fin 1 ↦ 2) = 0 ∧
      binaryOverhead (fun _ : Fin 1 ↦ 4) = 0 ∧
      binaryOverhead (fun _ : Fin 1 ↦ 8) = 0 ∧
      binaryOverhead (fun _ : Fin 1 ↦ 16) = 0 ∧
      binaryOverhead (fun _ : Fin 1 ↦ 256) = 0) ∧
    (0.67 ≤ binaryOverhead (fun _ : Fin 1 ↦ 10) ∧
      binaryOverhead (fun _ : Fin 1 ↦ 10) ≤ 0.68 ∧
      0.1675 ≤ relativeBinarySaving 10 1 ∧ relativeBinarySaving 10 1 ≤ 0.17) ∧
    (0.67 ≤ binaryOverhead (fun _ : Fin 1 ↦ 20) ∧
      binaryOverhead (fun _ : Fin 1 ↦ 20) ≤ 0.68 ∧
      0.134 ≤ relativeBinarySaving 20 1 ∧ relativeBinarySaving 20 1 ≤ 0.136 ∧
      6.7e8 ≤ multiSessionBinarySaving (10 ^ 6) 1000 20 ∧
      multiSessionBinarySaving (10 ^ 6) 1000 20 ≤ 6.8e8) ∧
    (0.29 ≤ binaryOverhead (fun _ : Fin 1 ↦ 26) ∧
      binaryOverhead (fun _ : Fin 1 ↦ 26) ≤ 0.30 ∧
      0.058 ≤ relativeBinarySaving 26 1 ∧ relativeBinarySaving 26 1 ≤ 0.060) ∧
    (0.42 ≤ binaryOverhead (fun _ : Fin 1 ↦ 95) ∧
      binaryOverhead (fun _ : Fin 1 ↦ 95) ≤ 0.44) := by
  have hpow2 :
      binaryOverhead (fun _ : Fin 1 ↦ 2) = 0 ∧
      binaryOverhead (fun _ : Fin 1 ↦ 4) = 0 ∧
      binaryOverhead (fun _ : Fin 1 ↦ 8) = 0 ∧
      binaryOverhead (fun _ : Fin 1 ↦ 16) = 0 ∧
      binaryOverhead (fun _ : Fin 1 ↦ 256) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [prop_overhead_eq_zero_iff (fun _ ↦ le_rfl)]; exact fun _ ↦ ⟨1, rfl⟩
    · rw [prop_overhead_eq_zero_iff (fun _ ↦ by decide)]; exact fun _ ↦ ⟨2, rfl⟩
    · rw [prop_overhead_eq_zero_iff (fun _ ↦ by decide)]; exact fun _ ↦ ⟨3, rfl⟩
    · rw [prop_overhead_eq_zero_iff (fun _ ↦ by decide)]; exact fun _ ↦ ⟨4, rfl⟩
    · rw [prop_overhead_eq_zero_iff (fun _ ↦ by decide)]; exact fun _ ↦ ⟨8, rfl⟩
  have h10_low : (3.32 : ℝ) ≤ Real.logb 2 (10 : ℕ) := by
    have hpow : 2 ^ 332 ≤ 10 ^ 100 := by
      rw [pow_mul 2 83 4, pow_mul 10 25 4]
      exact Nat.pow_le_pow_left (by norm_num) 4
    have h := div_le_logb_two_of_pow_le (m := 10) (p := 332) (q := 100)
      (by decide) (by decide) hpow
    linarith
  have h10_high : Real.logb 2 (10 : ℕ) ≤ (3.33 : ℝ) := by
    have h1 : 10 ^ 25 * 1000 ≤ 2 ^ 83 * 1034 := by norm_num
    have h2 : (10 ^ 25 * 1000) ^ 4 ≤ (2 ^ 83 * 1034) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : 1034 ^ 4 ≤ 2 * 1000 ^ 4 := by norm_num
    have hmul : 10 ^ 100 * 1000 ^ 4 ≤ 2 ^ 333 * 1000 ^ 4 := by
      calc
        10 ^ 100 * 1000 ^ 4 = (10 ^ 25 * 1000) ^ 4 := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 ^ 83 * 1034) ^ 4 := h2
        _ = (2 ^ 83) ^ 4 * 1034 ^ 4 := mul_pow _ _ 4
        _ ≤ (2 ^ 83) ^ 4 * (2 * 1000 ^ 4) := Nat.mul_le_mul_left _ h3
        _ = 2 ^ 333 * 1000 ^ 4 := by rw [← pow_mul, ← mul_assoc, mul_comm _ 2, ← pow_succ']
    have hpow : 10 ^ 100 ≤ 2 ^ 333 := Nat.le_of_mul_le_mul_right hmul (by positivity)
    have h := logb_two_le_div_of_pow_le (m := 10) (p := 333) (q := 100)
      (by decide) (by decide) hpow
    linarith
  have hceil10 : (⌈Real.logb 2 ((10 : ℕ) : ℝ)⌉ : ℝ) = 4 := by
    rw [← natCast_clog_two_eq_ceil_logb (by decide)]
    have : Nat.clog 2 10 = 4 := by decide
    rw [this]; norm_num
  have hov10 : binaryOverhead (fun _ : Fin 1 ↦ 10) = 4 - Real.logb 2 (10 : ℕ) := by
    rw [prop_overhead_const, hceil10]; norm_num
  have h20_log : Real.logb 2 (20 : ℕ) = 1 + Real.logb 2 (10 : ℕ) := by
    have hcast : ((20 : ℕ) : ℝ) = (2 : ℝ) * ((10 : ℕ) : ℝ) := by norm_num
    rw [hcast, Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one one_lt_two]
  have hceil20 : (⌈Real.logb 2 ((20 : ℕ) : ℝ)⌉ : ℝ) = 5 := by
    rw [← natCast_clog_two_eq_ceil_logb (by decide)]
    have : Nat.clog 2 20 = 5 := by decide
    rw [this]; norm_num
  have hov20 : binaryOverhead (fun _ : Fin 1 ↦ 20) = 4 - Real.logb 2 (10 : ℕ) := by
    rw [prop_overhead_const, hceil20, h20_log]; norm_num; ring
  have h26_low : (4.70 : ℝ) ≤ Real.logb 2 (26 : ℕ) := by
    have h := div_le_logb_two_of_pow_le (m := 26) (p := 47) (q := 10)
      (by decide) (by decide) (by norm_num)
    linarith
  have h26_high : Real.logb 2 (26 : ℕ) ≤ (4.71 : ℝ) := by
    have h1 : 26 ^ 25 * 100 ≤ 2 ^ 117 * 143 := by norm_num
    have h2 : (26 ^ 25 * 100) ^ 4 ≤ (2 ^ 117 * 143) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : 143 ^ 4 ≤ 2 ^ 3 * 100 ^ 4 := by norm_num
    have hmul : 26 ^ 100 * 100 ^ 4 ≤ 2 ^ 471 * 100 ^ 4 := by
      calc
        26 ^ 100 * 100 ^ 4 = (26 ^ 25 * 100) ^ 4 := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 ^ 117 * 143) ^ 4 := h2
        _ = (2 ^ 117) ^ 4 * 143 ^ 4 := mul_pow _ _ 4
        _ ≤ (2 ^ 117) ^ 4 * (2 ^ 3 * 100 ^ 4) := Nat.mul_le_mul_left _ h3
        _ = 2 ^ 471 * 100 ^ 4 := by rw [← pow_mul, ← mul_assoc, mul_comm _ (2 ^ 3), ← pow_add]
    have hpow : 26 ^ 100 ≤ 2 ^ 471 := Nat.le_of_mul_le_mul_right hmul (by positivity)
    have h := logb_two_le_div_of_pow_le (m := 26) (p := 471) (q := 100)
      (by decide) (by decide) hpow
    linarith
  have hceil26 : (⌈Real.logb 2 ((26 : ℕ) : ℝ)⌉ : ℝ) = 5 := by
    rw [← natCast_clog_two_eq_ceil_logb (by decide)]
    have : Nat.clog 2 26 = 5 := by decide
    rw [this]; norm_num
  have hov26 : binaryOverhead (fun _ : Fin 1 ↦ 26) = 5 - Real.logb 2 (26 : ℕ) := by
    rw [prop_overhead_const, hceil26]; norm_num
  have h95_low : (6.56 : ℝ) ≤ Real.logb 2 (95 : ℕ) := by
    have hpow : 2 ^ 656 ≤ 95 ^ 100 := by
      rw [pow_mul 2 164 4, pow_mul 95 25 4]
      exact Nat.pow_le_pow_left (by norm_num) 4
    have h := div_le_logb_two_of_pow_le (m := 95) (p := 656) (q := 100)
      (by decide) (by decide) hpow
    linarith
  have h95_high : Real.logb 2 (95 : ℕ) ≤ (6.58 : ℝ) := by
    have h1 : 95 ^ 25 * 100 ≤ 2 ^ 164 * 133 := by norm_num
    have h2 : (95 ^ 25 * 100) ^ 4 ≤ (2 ^ 164 * 133) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : 133 ^ 4 ≤ 2 ^ 2 * 100 ^ 4 := by norm_num
    have hmul : 95 ^ 100 * 100 ^ 4 ≤ 2 ^ 658 * 100 ^ 4 := by
      calc
        95 ^ 100 * 100 ^ 4 = (95 ^ 25 * 100) ^ 4 := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 ^ 164 * 133) ^ 4 := h2
        _ = (2 ^ 164) ^ 4 * 133 ^ 4 := mul_pow _ _ 4
        _ ≤ (2 ^ 164) ^ 4 * (2 ^ 2 * 100 ^ 4) := Nat.mul_le_mul_left _ h3
        _ = 2 ^ 658 * 100 ^ 4 := by rw [← pow_mul, ← mul_assoc, mul_comm _ (2 ^ 2), ← pow_add]
    have hpow : 95 ^ 100 ≤ 2 ^ 658 := Nat.le_of_mul_le_mul_right hmul (by positivity)
    have h := logb_two_le_div_of_pow_le (m := 95) (p := 658) (q := 100)
      (by decide) (by decide) hpow
    linarith
  have hceil95 : (⌈Real.logb 2 ((95 : ℕ) : ℝ)⌉ : ℝ) = 7 := by
    rw [← natCast_clog_two_eq_ceil_logb (by decide)]
    have : Nat.clog 2 95 = 7 := by decide
    rw [this]; norm_num
  have hov95 : binaryOverhead (fun _ : Fin 1 ↦ 95) = 7 - Real.logb 2 (95 : ℕ) := by
    rw [prop_overhead_const, hceil95]; norm_num
  refine ⟨hpow2, ?_, ?_, ?_, ?_⟩
  · rw [prop_efficiency_formula (by decide) (by decide), hceil10, hov10]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [prop_efficiency_formula (by decide) (by decide), multiSessionBinarySaving_eq,
      hceil20, hov20, h20_log]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · rw [prop_efficiency_formula (by decide) (by decide), hceil26, hov26]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [hov95]
    exact ⟨by linarith, by linarith⟩

/-! ### Section 9: Batched Key Extraction and Cost Comparison -/

/-- Per-round acceptance probability `Q / 2^q = b^N / 2^{⌈log₂(b^N)⌉}` of the batched rejection
sampler `𝒮_N(b)` (`def:batched` and `thm:batched`). -/
noncomputable def batchedAcceptProb (b N : ℕ) : ℝ :=
  (b ^ N : ℝ) / (2 : ℝ) ^ Nat.clog 2 (b ^ N)

/-- Definitional unfolding of `batchedAcceptProb`. -/
theorem batchedAcceptProb_def (b N : ℕ) :
    batchedAcceptProb b N = (b ^ N : ℝ) / (2 : ℝ) ^ Nat.clog 2 (b ^ N) := by rfl

/-- Acceptance probability bounds `1 / 2 ≤ b^N / 2^q ≤ 1` (`thm:batched`). -/
theorem batchedAcceptProb_bounds {b N : ℕ} (hb : 2 ≤ b) :
    1 / 2 ≤ batchedAcceptProb b N ∧ batchedAcceptProb b N ≤ 1 := by
  have hQ_pos : 0 < b ^ N := Nat.pow_pos (by omega)
  have hle : b ^ N ≤ 2 ^ Nat.clog 2 (b ^ N) :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le_rfl
  have h2le : 2 ^ Nat.clog 2 (b ^ N) ≤ 2 * b ^ N := two_pow_clog_two_le_two_mul hQ_pos
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (b ^ N) := by positivity
  rw [batchedAcceptProb]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have h2leR : (2 : ℝ) ^ Nat.clog 2 (b ^ N) ≤ 2 * (b ^ N : ℝ) := by exact_mod_cast h2le
    linarith
  · rw [div_le_one hden_pos]
    exact_mod_cast hle

/-- Geometric round-probability sum `∑' n : ℕ, (1 - p)^n * p = 1` for `p = batchedAcceptProb b N`
(`thm:batched`). -/
theorem batchedSampler_terminates_almost_surely {b N : ℕ} (hb : 2 ≤ b) :
    ∑' n : ℕ, (1 - batchedAcceptProb b N) ^ n * batchedAcceptProb b N = 1 := by
  rcases batchedAcceptProb_bounds (N := N) hb with ⟨hp_half, hp_le⟩
  have hp_pos : 0 < batchedAcceptProb b N := by linarith
  have hnonneg : 0 ≤ 1 - batchedAcceptProb b N := by linarith
  have hlt_one : 1 - batchedAcceptProb b N < 1 := by linarith
  have hsum := (hasSum_geometric_of_lt_one hnonneg hlt_one).mul_right (batchedAcceptProb b N)
  have hne : 1 - (1 - batchedAcceptProb b N) ≠ 0 := by linarith
  rw [hsum.tsum_eq]
  field_simp [hne]
  ring

/-- Stream-level stopping-time termination and pushforward uniformity of the batched rejection
sampler `𝒮_N(b)` on `(fun _ : Fin N ↦ b)` (`def:batched`, `thm:batched`): under the infinite i.i.d.
`q`-bit round stream `streamMeasure (sampleBitLen (fun _ : Fin N ↦ b))`, a round `t` with
`(ω t).val < b^N` exists almost surely (`= 1`) and `rejectionSampleKey` pushes forward to the
uniform measure on `KeySpace (fun _ : Fin N ↦ b)`. -/
theorem batchedSampler_stream_terminates (b N : ℕ) (hb : 2 ≤ b) :
    let bVec : Fin N → ℕ := fun _ ↦ b
    let hbPos : ∀ i : Fin N, 0 < bVec i := fun _ ↦ lt_of_lt_of_le Nat.zero_lt_two hb
    let q := sampleBitLen bVec
    (∀ᵐ ω ∂streamMeasure q, ∃ t : ℕ, (ω t).val < b ^ N) ∧
      streamMeasure q {ω | ∃ t : ℕ, (ω t).val < b ^ N} = 1 ∧
      (streamMeasure q).map (rejectionSampleKey bVec hbPos) =
        MeasureTheory.Measure.uniformOfFinset Finset.univ := by
  intro bVec hbPos q
  have hprod : radixProd bVec = b ^ N := by
    rw [radixProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hQ_pos : 0 < b ^ N := Nat.pow_pos (lt_of_lt_of_le Nat.zero_lt_two hb)
  have hQ_le : b ^ N ≤ 2 ^ q := hprod ▸ radixProd_le_two_pow_sampleBitLen bVec
  exact ⟨ae_rejectionSampler_terminates (b ^ N) q hQ_pos hQ_le,
    prob_rejectionSampler_terminates_eq_one (b ^ N) q hQ_pos hQ_le,
    map_rejectionSampleKey_eq_uniform bVec hbPos⟩

/-- Output distribution of the batched rejection sampler `𝒮_N(b)` (`def:batched`), defined as
`rejectionSamplerPMF` on the constant base vector `fun _ : Fin N ↦ b`. -/
noncomputable def batchedSamplerLaw (b N : ℕ) (hb : 2 ≤ b) :
    PMF (KeySpace (fun _ : Fin N ↦ b)) :=
  rejectionSamplerPMF (fun _ : Fin N ↦ b) (fun _ ↦ lt_of_lt_of_le Nat.zero_lt_two hb)

/-- Definitional unfolding of `batchedSamplerLaw`. -/
theorem batchedSamplerLaw_def (b N : ℕ) (hb : 2 ≤ b) :
    batchedSamplerLaw b N hb =
      rejectionSamplerPMF (fun _ : Fin N ↦ b) (fun _ ↦ lt_of_lt_of_le Nat.zero_lt_two hb) := by
  rfl

/-- Batched uniform sampling (`thm:batched`): the batched sampler `𝒮_N(b)` outputs a tuple
`(k_1, ..., k_N)` whose distribution equals canonical `PMF.uniformFintype` on
`KeySpace (fun _ : Fin N ↦ b)`, factors as `PMF.pi` of `PMF.uniformFintype (Fin b)`, and has
mutually independent uniform digits (`ProbabilityTheory.iIndepFun`). -/
theorem thm_batched_uniform (b N : ℕ) (hb : 2 ≤ b) :
    let bVec : Fin N → ℕ := fun _ ↦ b
    let hbPos : ∀ i : Fin N, 0 < bVec i := fun _ ↦ lt_of_lt_of_le Nat.zero_lt_two hb
    let _ : Nonempty (Fin b) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_two hb⟩⟩
    let _ : Nonempty (KeySpace bVec) := nonempty_keySpace hbPos
    batchedSamplerLaw b N hb = PMF.uniformFintype (KeySpace bVec) ∧
      batchedSamplerLaw b N hb = PMF.pi (fun _ : Fin N ↦ PMF.uniformFintype (Fin b)) ∧
      ProbabilityTheory.iIndepFun (fun (i : Fin N) (k : KeySpace bVec) ↦ k i)
        (batchedSamplerLaw b N hb).toMeasure := by
  intro bVec hbPos _ _
  exact ⟨rejectionSamplerPMF_eq_uniformFintype bVec hbPos,
    thm_uniformity_pmf_eq bVec hbPos,
    (thm_uniformity_digits_iIndepFun bVec hbPos).2⟩

/-! ### Section 9.4: Extension to Mixed Base Sequences -/

/-- Repeated mixed-radix base sequence of length `N * L` obtained by repeating `b : Fin L → ℕ`
`N` times. -/
def repeatedBase {L : ℕ} (b : Fin L → ℕ) (N : ℕ) : Fin (N * L) → ℕ :=
  fun idx ↦ b (finProdFinEquiv.symm idx).2

/-- Definitional unfolding of `repeatedBase`. -/
theorem repeatedBase_def {L : ℕ} (b : Fin L → ℕ) (N : ℕ) :
    repeatedBase b N = fun idx ↦ b (finProdFinEquiv.symm idx).2 := by rfl

/-- Pointwise evaluation of `repeatedBase`. -/
theorem repeatedBase_apply {L : ℕ} (b : Fin L → ℕ) (N : ℕ) (idx : Fin (N * L)) :
    repeatedBase b N idx = b (finProdFinEquiv.symm idx).2 := by rfl

/-- Evaluation of `repeatedBase` on `finProdFinEquiv (t, i)`. -/
@[simp]
theorem repeatedBase_finProdFinEquiv {L : ℕ} (b : Fin L → ℕ) (N : ℕ) (t : Fin N) (i : Fin L) :
    repeatedBase b N (finProdFinEquiv (t, i)) = b i := by
  simp [repeatedBase]

/-- Total key-space cardinality of `repeatedBase b N` equals `(radixProd b) ^ N`. -/
theorem radixProd_repeatedBase {L : ℕ} (b : Fin L → ℕ) (N : ℕ) :
    radixProd (repeatedBase b N) = (radixProd b) ^ N := by
  rw [radixProd_def, radixProd_def, ← Equiv.prod_comp finProdFinEquiv (repeatedBase b N),
    Fintype.prod_prod_type]
  simp [repeatedBase]

/-- Positivity witness for `repeatedBase b N` inherited from `∀ i, 2 ≤ b i`. -/
lemma repeatedBase_pos {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 2 ≤ b i) (N : ℕ)
    (idx : Fin (N * L)) : 0 < repeatedBase b N idx := by
  rw [repeatedBase_apply]
  exact lt_of_lt_of_le Nat.zero_lt_two (hb _)

/-- Output distribution of the batched rejection sampler for a repeated mixed-radix base sequence
`repeatedBase b N` with `Q = (radixProd b)^N`, defined via `rejectionSamplerPMF`. -/
noncomputable def batchedMixedSamplerLaw {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 2 ≤ b i)
    (N : ℕ) : PMF (KeySpace (repeatedBase b N)) :=
  rejectionSamplerPMF (repeatedBase b N) (repeatedBase_pos hb N)

/-- Definitional unfolding of `batchedMixedSamplerLaw`. -/
theorem batchedMixedSamplerLaw_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 2 ≤ b i) (N : ℕ) :
    batchedMixedSamplerLaw b hb N =
      rejectionSamplerPMF (repeatedBase b N) (repeatedBase_pos hb N) := by rfl

/-- Stream-level almost-sure termination and uniform pushforward for the mixed-base batched
sampler on `repeatedBase b N`. -/
theorem batchedMixedSampler_stream_terminates {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 2 ≤ b i)
    (N : ℕ) :
    let bRep := repeatedBase b N
    let hbPos : ∀ idx : Fin (N * L), 0 < bRep idx := repeatedBase_pos hb N
    let q := sampleBitLen bRep
    (∀ᵐ ω ∂streamMeasure q, ∃ t : ℕ, (ω t).val < (radixProd b) ^ N) ∧
      streamMeasure q {ω | ∃ t : ℕ, (ω t).val < (radixProd b) ^ N} = 1 ∧
      (streamMeasure q).map (rejectionSampleKey bRep hbPos) =
        MeasureTheory.Measure.uniformOfFinset Finset.univ := by
  intro bRep hbPos q
  have hprod : radixProd bRep = (radixProd b) ^ N := radixProd_repeatedBase b N
  have hQ_pos : 0 < (radixProd b) ^ N :=
    Nat.pow_pos (radixProd_pos fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb i))
  have hQ_le : (radixProd b) ^ N ≤ 2 ^ q := hprod ▸ radixProd_le_two_pow_sampleBitLen bRep
  exact ⟨ae_rejectionSampler_terminates ((radixProd b) ^ N) q hQ_pos hQ_le,
    prob_rejectionSampler_terminates_eq_one ((radixProd b) ^ N) q hQ_pos hQ_le,
    map_rejectionSampleKey_eq_uniform bRep hbPos⟩

/-- Mixed-base batched uniform sampling: `batchedMixedSamplerLaw b hb N` equals canonical
`PMF.uniformFintype (KeySpace (repeatedBase b N))`, factors as `PMF.pi` of coordinate
`PMF.uniformFintype`s, and has mutually independent digits (`ProbabilityTheory.iIndepFun`). -/
theorem thm_batched_mixed_uniform {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 2 ≤ b i) (N : ℕ) :
    let bRep := repeatedBase b N
    let hbPos : ∀ idx : Fin (N * L), 0 < bRep idx := repeatedBase_pos hb N
    let _ : ∀ idx : Fin (N * L), Nonempty (Fin (bRep idx)) := fun idx ↦ ⟨⟨0, hbPos idx⟩⟩
    let _ : Nonempty (KeySpace bRep) := nonempty_keySpace hbPos
    batchedMixedSamplerLaw b hb N = PMF.uniformFintype (KeySpace bRep) ∧
      batchedMixedSamplerLaw b hb N =
        PMF.pi (fun idx : Fin (N * L) ↦ PMF.uniformFintype (Fin (bRep idx))) ∧
      ProbabilityTheory.iIndepFun (fun (idx : Fin (N * L)) (k : KeySpace bRep) ↦ k idx)
        (batchedMixedSamplerLaw b hb N).toMeasure := by
  intro bRep hbPos _ _
  exact ⟨rejectionSamplerPMF_eq_uniformFintype bRep hbPos,
    thm_uniformity_pmf_eq bRep hbPos,
    (thm_uniformity_digits_iIndepFun bRep hbPos).2⟩

/-! ### Section 9.3: Cost Comparison, Sharp Equality Condition, and Errata -/

/-- Expected bit cost `N · k · (2^k / b)` of `N` sequential invocations of `𝒮(b)` where
`k = ⌈log₂ b⌉` (`prop:batched-cost`). -/
noncomputable def sequentialExpectedBits (b N : ℕ) : ℝ :=
  (N : ℝ) * (Nat.clog 2 b : ℝ) * ((2 : ℝ) ^ Nat.clog 2 b / (b : ℝ))

/-- Definitional unfolding of `sequentialExpectedBits`. -/
theorem sequentialExpectedBits_def (b N : ℕ) :
    sequentialExpectedBits b N =
      (N : ℝ) * (Nat.clog 2 b : ℝ) * ((2 : ℝ) ^ Nat.clog 2 b / (b : ℝ)) := by rfl

/-- Expected bit cost `q · (2^q / b^N)` of one invocation of `𝒮_N(b)` where `q = ⌈log₂(b^N)⌉`
(`prop:batched-cost`). -/
noncomputable def batchedExpectedBits (b N : ℕ) : ℝ :=
  (Nat.clog 2 (b ^ N) : ℝ) * ((2 : ℝ) ^ Nat.clog 2 (b ^ N) / ((b ^ N : ℕ) : ℝ))

/-- Definitional unfolding of `batchedExpectedBits`. -/
theorem batchedExpectedBits_def (b N : ℕ) :
    batchedExpectedBits b N =
      (Nat.clog 2 (b ^ N) : ℝ) * ((2 : ℝ) ^ Nat.clog 2 (b ^ N) / ((b ^ N : ℕ) : ℝ)) := by rfl

/-- Sequential bit-cost bound (`prop:batched-cost`): `sequentialExpectedBits b N ≤ 2 N ⌈log₂ b⌉`. -/
theorem sequentialExpectedBits_le {b N : ℕ} (hb : 2 ≤ b) :
    sequentialExpectedBits b N ≤ 2 * (N : ℝ) * (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) := by
  have hb0 : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have h2le : (2 : ℝ) ^ Nat.clog 2 b ≤ 2 * (b : ℝ) := by
    exact_mod_cast two_pow_clog_two_le_two_mul hb0
  have hdiv : (2 : ℝ) ^ Nat.clog 2 b / (b : ℝ) ≤ 2 := (div_le_iff₀ hbR).mpr h2le
  rw [sequentialExpectedBits, ← natCast_clog_two_eq_ceil_logb hb0]
  calc
    (N : ℝ) * (Nat.clog 2 b : ℝ) * ((2 : ℝ) ^ Nat.clog 2 b / (b : ℝ))
      ≤ (N : ℝ) * (Nat.clog 2 b : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 2 * (N : ℝ) * (Nat.clog 2 b : ℝ) := by ring

/-- Batched bit-cost bound (`prop:batched-cost`): `batchedExpectedBits b N ≤ 2 ⌈log₂(b^N)⌉`. -/
theorem batchedExpectedBits_le {b N : ℕ} (hb : 2 ≤ b) :
    batchedExpectedBits b N ≤ 2 * (⌈Real.logb 2 ((b ^ N : ℕ) : ℝ)⌉ : ℝ) := by
  have hQ0 : 0 < b ^ N := Nat.pow_pos (by omega)
  have hQR : (0 : ℝ) < (b ^ N : ℕ) := by exact_mod_cast hQ0
  have h2le : (2 : ℝ) ^ Nat.clog 2 (b ^ N) ≤ 2 * ((b ^ N : ℕ) : ℝ) := by
    exact_mod_cast two_pow_clog_two_le_two_mul hQ0
  have hdiv : (2 : ℝ) ^ Nat.clog 2 (b ^ N) / ((b ^ N : ℕ) : ℝ) ≤ 2 :=
    (div_le_iff₀ hQR).mpr h2le
  rw [batchedExpectedBits, ← natCast_clog_two_eq_ceil_logb hQ0]
  calc
    (Nat.clog 2 (b ^ N) : ℝ) * ((2 : ℝ) ^ Nat.clog 2 (b ^ N) / ((b ^ N : ℕ) : ℝ))
      ≤ (Nat.clog 2 (b ^ N) : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 2 * (Nat.clog 2 (b ^ N) : ℝ) := by ring

/-- Reduction `Δ_batch(b, N) = N ⌈log₂ b⌉ - ⌈log₂(b^N)⌉` in required random bits per batch
(`prop:batched-cost`). -/
noncomputable def deltaBatch (b N : ℕ) : ℝ :=
  (N : ℝ) * (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - (⌈Real.logb 2 ((b ^ N : ℕ) : ℝ)⌉ : ℝ)

/-- Definitional unfolding of `deltaBatch`. -/
theorem deltaBatch_def (b N : ℕ) :
    deltaBatch b N =
      (N : ℝ) * (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - (⌈Real.logb 2 ((b ^ N : ℕ) : ℝ)⌉ : ℝ) := by rfl

/-- Sub-multiplicativity bound `Nat.clog 2 (b ^ N) ≤ N * Nat.clog 2 b` (`prop:batched-cost`). -/
theorem clog_pow_le_mul_clog (b N : ℕ) :
    Nat.clog 2 (b ^ N) ≤ N * Nat.clog 2 b := by
  refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
  calc
    b ^ N ≤ (2 ^ Nat.clog 2 b) ^ N :=
      Nat.pow_le_pow_left ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le_rfl) N
    _ = 2 ^ (Nat.clog 2 b * N) := (pow_mul 2 _ N).symm
    _ = 2 ^ (N * Nat.clog 2 b) := by rw [Nat.mul_comm]

/-- Natural-number expression `deltaBatch b N = (N * Nat.clog 2 b - Nat.clog 2 (b ^ N) : ℕ)`
for `2 ≤ b`. -/
theorem deltaBatch_eq_natCast {b N : ℕ} (hb : 2 ≤ b) :
    deltaBatch b N = ((N * Nat.clog 2 b - Nat.clog 2 (b ^ N) : ℕ) : ℝ) := by
  have hb0 : 0 < b := by omega
  have hQ0 : 0 < b ^ N := Nat.pow_pos hb0
  rw [deltaBatch, ← natCast_clog_two_eq_ceil_logb hb0, ← natCast_clog_two_eq_ceil_logb hQ0,
    Nat.cast_sub (clog_pow_le_mul_clog b N), Nat.cast_mul]

/-- Nonnegativity `0 ≤ deltaBatch b N` for `2 ≤ b` (`prop:batched-cost`). -/
theorem deltaBatch_nonneg {b N : ℕ} (hb : 2 ≤ b) : 0 ≤ deltaBatch b N := by
  rw [deltaBatch_eq_natCast hb]
  exact Nat.cast_nonneg _

/-- Repaired exact equality criterion for `Nat.clog 2 (b ^ N) = N * Nat.clog 2 b`: equality holds
if and only if the cumulative binary overhead `N (⌈log₂ b⌉ - log₂ b)` is strictly less than `1`. -/
theorem clog_pow_eq_mul_clog_iff {b N : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N) :
    Nat.clog 2 (b ^ N) = N * Nat.clog 2 b ↔
      (N : ℝ) * ((⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ)) < 1 := by
  have hb0 : 0 < b := by omega
  have hQ0 : 0 < b ^ N := Nat.pow_pos hb0
  have hclog_pos : 0 < Nat.clog 2 b := Nat.clog_pos Nat.one_lt_two hb
  have hmul_pos : 0 < N * Nat.clog 2 b := Nat.mul_pos hN hclog_pos
  have hle : Nat.clog 2 (b ^ N) ≤ N * Nat.clog 2 b := clog_pow_le_mul_clog b N
  have hlog_pow : Real.logb 2 ((b ^ N : ℕ) : ℝ) = (N : ℝ) * Real.logb 2 (b : ℝ) := by
    rw [Nat.cast_pow, Real.logb_pow]
  have h1 : Nat.clog 2 (b ^ N) = N * Nat.clog 2 b ↔ 2 ^ (N * Nat.clog 2 b - 1) < b ^ N := by
    constructor
    · intro heq
      by_contra hnot
      push Not at hnot
      have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hnot
      omega
    · intro hlt
      apply le_antisymm hle
      by_contra hnot
      push Not at hnot
      have hle' : Nat.clog 2 (b ^ N) ≤ N * Nat.clog 2 b - 1 := by omega
      have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hle'
      omega
  rw [h1, ← natCast_clog_two_eq_ceil_logb hb0]
  have hQR : (0 : ℝ) < (b ^ N : ℕ) := by exact_mod_cast hQ0
  constructor
  · intro hlt
    have hltR : ((2 ^ (N * Nat.clog 2 b - 1) : ℕ) : ℝ) < ((b ^ N : ℕ) : ℝ) := by
      exact_mod_cast hlt
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.lt_logb_iff_rpow_lt one_lt_two hQR, hlog_pow,
      Nat.cast_sub hmul_pos, Nat.cast_mul, Nat.cast_one] at hltR
    linarith
  · intro hlt
    have hltR : ((N * Nat.clog 2 b - 1 : ℕ) : ℝ) < Real.logb 2 ((b ^ N : ℕ) : ℝ) := by
      rw [hlog_pow, Nat.cast_sub hmul_pos, Nat.cast_mul, Nat.cast_one]
      linarith
    rw [Real.lt_logb_iff_rpow_lt one_lt_two hQR, Real.rpow_natCast] at hltR
    exact_mod_cast hltR

/-- Repaired exact zero-saving criterion for `deltaBatch b N` (resolving `prop:batched-cost`):
`deltaBatch b N = 0` if and only if `N (⌈log₂ b⌉ - log₂ b) < 1`. -/
theorem deltaBatch_eq_zero_iff {b N : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N) :
    deltaBatch b N = 0 ↔
      (N : ℝ) * ((⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ)) < 1 := by
  rw [deltaBatch_eq_natCast hb, Nat.cast_eq_zero, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h ↦ (clog_pow_eq_mul_clog_iff hb hN).mp (le_antisymm (clog_pow_le_mul_clog b N) h),
    fun h ↦ ((clog_pow_eq_mul_clog_iff hb hN).mpr h).ge⟩

/-- Sufficient condition in `prop:batched-cost`: whenever `b` is a power of `2`,
`deltaBatch b N = 0` for all `N ≥ 1`. -/
theorem deltaBatch_eq_zero_of_isTwoPow {b N k : ℕ} (hb : b = 2 ^ k) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    deltaBatch b N = 0 := by
  have hb2 : 2 ≤ b := by
    rw [hb]
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [deltaBatch_eq_zero_iff hb2 hN]
  have hzero : (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ) = 0 :=
    (ceil_logb_two_sub_eq_zero_iff hb2).mpr ⟨k, hb⟩
  rw [hzero, mul_zero]
  exact zero_lt_one

/-- Counterexample to the necessity claim in `prop:batched-cost`: for `b = 3` and `N = 2`,
`deltaBatch 3 2 = 0` even though `3` is not a power of `2` (and likewise for `N = 1`). -/
theorem erratum_deltaBatch_three_counterexample :
    deltaBatch 3 2 = 0 ∧ deltaBatch 3 1 = 0 ∧ ¬ ∃ k : ℕ, 3 = 2 ^ k := by
  have h32 : deltaBatch 3 2 = 0 := by
    rw [deltaBatch_eq_natCast (by decide)]
    have h1 : Nat.clog 2 3 = 2 := by decide
    have h2 : Nat.clog 2 (3 ^ 2) = 4 := by decide
    rw [h1, h2]; norm_num
  have h31 : deltaBatch 3 1 = 0 := by
    rw [deltaBatch_eq_natCast (by decide)]
    simp
  refine ⟨h32, h31, ?_⟩
  rintro ⟨k, hk⟩
  rcases k with _ | _ | k
  · norm_num at hk
  · norm_num at hk
  · have h4 : 4 ≤ 2 ^ (k + 2) := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Repaired batched evaluation for `b = 26`, `N = 10` and `b = 4` nucleotides: for `b = 26` and
`N = 10`, `2^47 < 26^10 ≤ 2^48` gives `q = Nat.clog 2 (26 ^ 10) = 48` (rather than `47`), so
`deltaBatch 26 10 = 2` and the cost-bound difference is `100 - 96 = 4` bits (rather than `6`).
For `b = 4`, `q = 2 N` and sequential and batched expected bit costs are identical. -/
theorem erratum_example_26_10_and_four :
    (Nat.clog 2 26 = 5 ∧ 2 ^ 47 < 26 ^ 10 ∧ 26 ^ 10 ≤ 2 ^ 48 ∧
      Nat.clog 2 (26 ^ 10) = 48 ∧ deltaBatch 26 10 = 2 ∧
      2 * (Nat.clog 2 (26 ^ 10) : ℝ) = 96 ∧
      2 * (10 * Nat.clog 2 26 : ℝ) - 2 * (Nat.clog 2 (26 ^ 10) : ℝ) = 4) ∧
    (∀ N : ℕ, 1 ≤ N →
      Nat.clog 2 4 = 2 ∧ Nat.clog 2 (4 ^ N) = 2 * N ∧
      deltaBatch 4 N = 0 ∧ batchedExpectedBits 4 N = sequentialExpectedBits 4 N) := by
  refine ⟨?_, ?_⟩
  · have hclog26 : Nat.clog 2 26 = 5 := by decide
    have hlow : 2 ^ 47 < 26 ^ 10 := by norm_num
    have hhigh : 26 ^ 10 ≤ 2 ^ 48 := by norm_num
    have hclog26_10 : Nat.clog 2 (26 ^ 10) = 48 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hhigh
      · by_contra hlt
        push Not at hlt
        have hle' : Nat.clog 2 (26 ^ 10) ≤ 47 := by omega
        have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hle'
        omega
    have hdelta : deltaBatch 26 10 = 2 := by
      rw [deltaBatch_eq_natCast (by decide), hclog26, hclog26_10]; norm_num
    refine ⟨hclog26, hlow, hhigh, hclog26_10, hdelta, ?_, ?_⟩
    · rw [hclog26_10]; norm_num
    · rw [hclog26, hclog26_10]; norm_num
  · intro N hN
    have hclog4 : Nat.clog 2 4 = 2 := by decide
    have hpow4 : 4 ^ N = 2 ^ (2 * N) := by
      calc
        4 ^ N = (2 ^ 2) ^ N := by norm_num
        _ = 2 ^ (2 * N) := (pow_mul 2 2 N).symm
    have hclog4N : Nat.clog 2 (4 ^ N) = 2 * N := by
      rw [hpow4, Nat.clog_pow 2 (2 * N) Nat.one_lt_two]
    have hdelta4 : deltaBatch 4 N = 0 :=
      deltaBatch_eq_zero_of_isTwoPow (k := 2) (by norm_num) (by decide) hN
    have hbits : batchedExpectedBits 4 N = sequentialExpectedBits 4 N := by
      rw [batchedExpectedBits, sequentialExpectedBits, hclog4, hclog4N, hpow4]
      push_cast
      rw [pow_mul]
      field_simp
      ring
    exact ⟨hclog4, hclog4N, hdelta4, hbits⟩

/-- Quantitative bounds on `deltaBatch b N / N` for `b ≥ 2` and `N ≥ 1`. -/
theorem deltaBatch_div_bounds {b N : ℕ} (hN : 1 ≤ N) :
    (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ) - 1 / (N : ℝ) <
        deltaBatch b N / (N : ℝ) ∧
      deltaBatch b N / (N : ℝ) ≤ (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog_pow : Real.logb 2 ((b ^ N : ℕ) : ℝ) = (N : ℝ) * Real.logb 2 (b : ℝ) := by
    rw [Nat.cast_pow, Real.logb_pow]
  have hceil_low : (N : ℝ) * Real.logb 2 (b : ℝ) ≤ (⌈Real.logb 2 ((b ^ N : ℕ) : ℝ)⌉ : ℝ) := by
    rw [← hlog_pow]; exact Int.le_ceil _
  have hceil_high :
      (⌈Real.logb 2 ((b ^ N : ℕ) : ℝ)⌉ : ℝ) < (N : ℝ) * Real.logb 2 (b : ℝ) + 1 := by
    rw [← hlog_pow]; exact Int.ceil_lt_add_one _
  rw [deltaBatch]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hNR, sub_mul, sub_mul, one_div_mul_cancel hNR.ne']
    linarith
  · rw [div_le_iff₀ hNR]
    linarith

/-- Repaired asymptotic per-digit batch saving: as `N → ∞`, `deltaBatch b N / N` converges to
`⌈log₂ b⌉ - log₂ b` (which equals `1 - Int.fract (log₂ b)` when `b` is not a power of `2`, whereas
`⌊log₂ b⌋ - log₂ b = -Int.fract (log₂ b) ≤ 0`). -/
theorem tendsto_deltaBatch_div_atTop (b : ℕ) :
    Tendsto (fun N : ℕ ↦ deltaBatch b N / (N : ℝ)) atTop
      (𝓝 ((⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ))) := by
  set c : ℝ := (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ)
  have hlow : ∀ᶠ N : ℕ in atTop, c - (1 : ℝ) / (N : ℝ) ≤ deltaBatch b N / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (deltaBatch_div_bounds hN).1.le
  have hhigh : ∀ᶠ N : ℕ in atTop, deltaBatch b N / (N : ℝ) ≤ c := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (deltaBatch_div_bounds hN).2
  have hlim_low : Tendsto (fun N : ℕ ↦ c - (1 : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh

/-- Relation between `⌈log₂ b⌉ - log₂ b` and `Int.fract (log₂ b)` when `b ≥ 2` is not a power of
`2`. -/
theorem ceil_sub_logb_two_eq_one_sub_fract {b : ℕ} (hb : 2 ≤ b) (hnot2 : ¬ ∃ k : ℕ, b = 2 ^ k) :
    (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ) =
      1 - Int.fract (Real.logb 2 (b : ℝ)) := by
  have hfract_ne : Int.fract (Real.logb 2 (b : ℝ)) ≠ 0 := by
    intro h0
    have hint : ∃ z : ℤ, Real.logb 2 (b : ℝ) = z := by
      refine ⟨⌊Real.logb 2 (b : ℝ)⌋, ?_⟩
      linarith [Int.floor_add_fract (Real.logb 2 (b : ℝ))]
    rcases hint with ⟨z, hz⟩
    have hceil : (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - Real.logb 2 (b : ℝ) = 0 := by
      rw [hz, Int.ceil_intCast]; ring
    exact hnot2 ((ceil_logb_two_sub_eq_zero_iff hb).mp hceil)
  have hceil_eq : (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) = (⌊Real.logb 2 (b : ℝ)⌋ : ℝ) + 1 := by
    have hlt : (⌊Real.logb 2 (b : ℝ)⌋ : ℝ) < Real.logb 2 (b : ℝ) := by
      have hpos : 0 < Int.fract (Real.logb 2 (b : ℝ)) :=
        lt_of_le_of_ne (Int.fract_nonneg _) hfract_ne.symm
      linarith [Int.floor_add_fract (Real.logb 2 (b : ℝ))]
    have hle : Real.logb 2 (b : ℝ) ≤ (⌊Real.logb 2 (b : ℝ)⌋ : ℝ) + 1 :=
      (Int.lt_floor_add_one _).le
    have h1 : ⌈Real.logb 2 (b : ℝ)⌉ = ⌊Real.logb 2 (b : ℝ)⌋ + 1 := by
      rw [Int.ceil_eq_iff]; push_cast; exact ⟨by linarith, hle⟩
    rw [h1]; push_cast; ring
  rw [hceil_eq]
  linarith [Int.floor_add_fract (Real.logb 2 (b : ℝ))]

/-- Connection between `batchedExpectedBits` and `expectedBits` from `RejectionSampling.lean`:
`batchedExpectedBits b N` equals `expectedBits (fun _ : Fin N ↦ b) hbPos`. -/
theorem batchedExpectedBits_eq_expectedBits {b N : ℕ} (hb : 2 ≤ b) :
    let hbPos : ∀ _ : Fin N, 0 < b := fun _ ↦ lt_of_lt_of_le Nat.zero_lt_two hb
    batchedExpectedBits b N = expectedBits (fun _ : Fin N ↦ b) hbPos := by
  intro hbPos
  have hprod : radixProd (fun _ : Fin N ↦ b) = b ^ N := by
    rw [radixProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hk : sampleBitLen (fun _ : Fin N ↦ b) = Nat.clog 2 (b ^ N) := by
    rw [sampleBitLen_def, hprod]
  rw [batchedExpectedBits_def, expectedBits_def, prop_cost_expected_rounds, hk, hprod, Nat.cast_pow]

/-- Per-symbol batched bit-width `⌈log₂(b^N)⌉ / N` converges to `log₂ b` as `N → ∞` (`b ≥ 1`). -/
theorem tendsto_clog_pow_div_atTop {b : ℕ} (hb : 1 ≤ b) :
    Tendsto (fun N : ℕ ↦ (Nat.clog 2 (b ^ N) : ℝ) / (N : ℝ)) atTop
      (𝓝 (Real.logb 2 (b : ℝ))) := by
  have hev : ∀ᶠ N : ℕ in atTop,
      (Nat.clog 2 (b ^ N) : ℝ) / (N : ℝ) =
        (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - deltaBatch b N / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQ0 : 0 < b ^ N := Nat.pow_pos (by omega)
    rw [natCast_clog_two_eq_ceil_logb hQ0, deltaBatch]
    field_simp [hNR]
    ring
  have hlim :
      Tendsto (fun N : ℕ ↦ (⌈Real.logb 2 (b : ℝ)⌉ : ℝ) - deltaBatch b N / (N : ℝ)) atTop
        (𝓝 (Real.logb 2 (b : ℝ))) := by
    have h := (tendsto_const_nhds (x := (⌈Real.logb 2 (b : ℝ)⌉ : ℝ))).sub
      (tendsto_deltaBatch_div_atTop b)
    simpa [sub_sub_cancel] using h
  exact hlim.congr' (Filter.Eventually.mono hev fun _ h ↦ h.symm)

end Papers.arxiv_2606_18526

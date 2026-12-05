module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Prefix-Free Zeta-Distribution Binary Code (`arXiv:2607.03392`)

Constructs an explicit prefix-free binary arithmetic / Shannon–Fano code
`zetaCode s : ℕ → List Bool` from the zeta distribution `p_s(k) = (k + 1)^(-s) / ζ(s)` (`s > 1`,
the positive integer `k + 1 ≥ 1`) as used in Definitions 1 and 2 (`def:ppr`,
`def:step_limited_ppr`, `eq:ppr_codelength`, `main.tex:942-949, 1031`).

## Main definitions

- `Papers.arxiv_2607_03392.zetaSum`: Riemann zeta normalizing constant
  `∑' k : ℕ, (k + 1)^(-s)`.
- `Papers.arxiv_2607_03392.zetaProb`: zeta probability mass `(k + 1)^(-s) / zetaSum s`.
- `Papers.arxiv_2607_03392.zetaCodeLen`: Shannon codeword length `⌈-log₂ (zetaProb s k)⌉₊`.
- `Papers.arxiv_2607_03392.zetaCode`: explicit prefix-free binary code of length
  `zetaCodeLen s k`.
- `Papers.arxiv_2607_03392.zetaDecode`: left inverse decoder for `zetaCode s`.

## Main results

- `zetaSum_ge`, `zetaSum_le`: elementary bounds `(s - 1)⁻¹ ≤ zetaSum s ≤ 1 + (s - 1)⁻¹`.
- `isPrefixFree_range_zetaCode`, `injective_zetaCode`, `zetaDecode_zetaCode`: prefix-freeness,
  injectivity, and exact decoding.
- `expected_length_zetaCode_le`: for `ℓ > 0`, `s = 1 + 1 / ℓ`, and any `K : Ω → ℕ` with
  `E[log₂(K + 1)] ≤ ℓ`, the expected codelength satisfies
  `E[|zetaCode s K|] ≤ ℓ + log₂(ℓ + 1) + 2`.
- `length_zetaCode_ge`: pointwise lower bound `s * log₂(k + 1) + log₂(zetaSum s) ≤ |zetaCode s k|`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2607_03392

/-! ### Riemann Zeta Normalizing Constant and Bounds -/

/-- Normalizing constant `ζ(s) = ∑' k : ℕ, (k + 1)^(-s)` for the zeta distribution on positive
integers (indexed by `k : ℕ` representing `k + 1`). -/
def zetaSum (s : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)

/-- Summability of `k ↦ (k + 1)^(-s)` for `s > 1`. -/
theorem summable_zetaTerm {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-s)) := by
  have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have h1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ s)⁻¹) :=
    h0.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  refine h1.congr fun k ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

/-- `zetaSum s` is strictly positive (in fact `≥ 1`) for `s > 1`. -/
theorem one_le_zetaSum {s : ℝ} (hs : 1 < s) : 1 ≤ zetaSum s := by
  have hsum := summable_zetaTerm hs
  have hle := hsum.le_tsum 0 (fun k _ ↦ Real.rpow_nonneg (by positivity) (-s))
  simpa [zetaSum] using hle

/-- `zetaSum s` is strictly positive for `s > 1`. -/
theorem zetaSum_pos {s : ℝ} (hs : 1 < s) : 0 < zetaSum s :=
  lt_of_lt_of_le zero_lt_one (one_le_zetaSum hs)

private lemma mvt_zeta_step {s : ℝ} (hs : 1 < s) (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (-s) ≤
        ((k : ℝ) ^ (1 - s) - ((k : ℝ) + 1) ^ (1 - s)) / (s - 1) ∧
      ((k : ℝ) ^ (1 - s) - ((k : ℝ) + 1) ^ (1 - s)) / (s - 1) ≤ (k : ℝ) ^ (-s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1 : (0 : ℝ) < s - 1 := sub_pos.mpr hs
  let f : ℝ → ℝ := fun x ↦ x ^ (1 - s) / (1 - s)
  have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), HasDerivAt f (x ^ (-s)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne') (p := 1 - s)).div_const (1 - s)
    have h1s : 1 - s ≠ 0 := by linarith
    convert h1 using 1
    field_simp [h1s]
    ring_nf
  have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt f (x ^ (-s)) x :=
    fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (-s))
    (lt_add_one (k : ℝ)) hcont hdiff
  have hval : c ^ (-s) = ((k : ℝ) ^ (1 - s) - ((k : ℝ) + 1) ^ (1 - s)) / (s - 1) := by
    have heq : f ((k : ℝ) + 1) - f (k : ℝ) =
        ((k : ℝ) ^ (1 - s) - ((k : ℝ) + 1) ^ (1 - s)) / (s - 1) := by
      simp only [f]
      have h1s : 1 - s ≠ 0 := by linarith
      have hs1' : s - 1 ≠ 0 := hs1.ne'
      field_simp [h1s, hs1']
      ring
    rw [← heq]
    simpa [add_sub_cancel_left, div_one] using hslope
  rw [← hval]
  have hneg : -s ≤ 0 := by linarith
  exact ⟨Real.rpow_le_rpow_of_nonpos (lt_trans hk_pos hc.1) hc.2.le hneg,
    Real.rpow_le_rpow_of_nonpos hk_pos hc.1.le hneg⟩

/-- Elementary upper bound `ζ(s) ≤ 1 + (s - 1)⁻¹` for `s > 1`. -/
theorem zetaSum_le {s : ℝ} (hs : 1 < s) : zetaSum s ≤ 1 + 1 / (s - 1) := by
  have hsum := summable_zetaTerm hs
  have hs1 : (0 : ℝ) < s - 1 := sub_pos.mpr hs
  have hpart (N : ℕ) :
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ (-s) ≤ 1 + 1 / (s - 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have htail : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-s) ≤ 1 / (s - 1) := by
      let g : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1)
      have hstep (k : ℕ) : (((k + 1 : ℕ) : ℝ) + 1) ^ (-s) ≤ g k - g (k + 1) := by
        have h := (mvt_zeta_step hs (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).1
        simpa only [g, Nat.cast_add, Nat.cast_one, sub_div] using h
      calc
        ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-s)
          ≤ ∑ k ∈ Finset.range N, (g k - g (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
        _ = g 0 - g N := Finset.sum_range_sub' g N
        _ ≤ g 0 := sub_le_self _ (div_nonneg (Real.rpow_nonneg (by positivity) _) hs1.le)
        _ = 1 / (s - 1) := by simp [g]
    linarith
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ (-s))
      atTop (𝓝 (zetaSum s)) :=
    (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto htend (Eventually.of_forall hpart)

/-- Elementary lower bound `(s - 1)⁻¹ ≤ ζ(s)` for `s > 1`. -/
theorem zetaSum_ge {s : ℝ} (hs : 1 < s) : 1 / (s - 1) ≤ zetaSum s := by
  have hsum := summable_zetaTerm hs
  have hs1 : (0 : ℝ) < s - 1 := sub_pos.mpr hs
  let g : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1)
  have hpart (N : ℕ) : g 0 - g N ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-s) := by
    have hstep (k : ℕ) : g k - g (k + 1) ≤ ((k : ℝ) + 1) ^ (-s) := by
      have h := (mvt_zeta_step hs (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2
      simpa only [g, Nat.cast_add, Nat.cast_one, sub_div] using h
    calc
      g 0 - g N = ∑ k ∈ Finset.range N, (g k - g (k + 1)) := (Finset.sum_range_sub' g N).symm
      _ ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-s) := Finset.sum_le_sum fun k _ ↦ hstep k
  have hgN : Tendsto g atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h2 := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp h1
      simpa only [Function.comp_def, neg_sub] using h2
    have hdiv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1)) atTop
        (𝓝 (0 / (s - 1))) := hpow.div_const (s - 1)
    simpa [g] using hdiv
  have hlhs : Tendsto (fun N : ℕ ↦ g 0 - g N) atTop (𝓝 (1 / (s - 1))) := by
    have h0 : g 0 = 1 / (s - 1) := by simp [g]
    simpa [h0] using tendsto_const_nhds.sub hgN
  exact le_of_tendsto_of_tendsto hlhs hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)

/-! ### Zeta Distribution and Shannon Codeword Lengths -/

/-- Zeta distribution probability mass `p_s(k) = (k + 1)^(-s) / ζ(s)` (`k : ℕ`). -/
def zetaProb (s : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (-s) / zetaSum s

/-- `zetaProb s k` is strictly positive for `s > 1`. -/
theorem zetaProb_pos {s : ℝ} (hs : 1 < s) (k : ℕ) : 0 < zetaProb s k :=
  div_pos (Real.rpow_pos_of_pos (by positivity) (-s)) (zetaSum_pos hs)

/-- `zetaProb s` is antitone in `k` for `s > 1`. -/
theorem zetaProb_anti {s : ℝ} (hs : 1 < s) : Antitone (zetaProb s) := by
  intro a b hab
  unfold zetaProb
  refine div_le_div_of_nonneg_right ?_ (zetaSum_pos hs).le
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)

/-- `zetaProb s` sums to `1` over `ℕ`. -/
theorem tsum_zetaProb {s : ℝ} (hs : 1 < s) : ∑' k : ℕ, zetaProb s k = 1 := by
  unfold zetaProb
  rw [tsum_div_const, ← zetaSum, div_self (zetaSum_pos hs).ne']

/-- Summability of `zetaProb s`. -/
theorem summable_zetaProb {s : ℝ} (hs : 1 < s) : Summable (zetaProb s) :=
  (summable_zetaTerm hs).div_const (zetaSum s)

/-- Shannon codeword length `L_s(k) = ⌈-log₂ (p_s(k))⌉₊` for the zeta distribution. -/
def zetaCodeLen (s : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (-Real.logb 2 (zetaProb s k))

/-- `zetaCodeLen s` is monotone in `k` for `s > 1`. -/
theorem zetaCodeLen_mono {s : ℝ} (hs : 1 < s) : Monotone (zetaCodeLen s) := by
  intro a b hab
  unfold zetaCodeLen
  apply Nat.ceil_mono
  rw [neg_le_neg_iff]
  exact Real.logb_le_logb_of_le one_lt_two (zetaProb_pos hs b) (zetaProb_anti hs hab)

/-- Exact formula `-log₂ (p_s(k)) = s * log₂(k + 1) + log₂(ζ(s))`. -/
theorem neg_logb_zetaProb {s : ℝ} (hs : 1 < s) (k : ℕ) :
    -Real.logb 2 (zetaProb s k) =
      s * Real.logb 2 ((k : ℝ) + 1) + Real.logb 2 (zetaSum s) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hZpos : 0 < zetaSum s := zetaSum_pos hs
  unfold zetaProb
  rw [Real.logb_div (Real.rpow_pos_of_pos hkpos (-s)).ne' hZpos.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hkpos]
  ring

/-- Lower bound `s * log₂(k + 1) + log₂(ζ(s)) ≤ zetaCodeLen s k`. -/
theorem zetaCodeLen_ge {s : ℝ} (hs : 1 < s) (k : ℕ) :
    s * Real.logb 2 ((k : ℝ) + 1) + Real.logb 2 (zetaSum s) ≤ (zetaCodeLen s k : ℝ) := by
  rw [← neg_logb_zetaProb hs k]
  exact Nat.le_ceil _

/-- Upper bound `zetaCodeLen s k ≤ s * log₂(k + 1) + log₂(ζ(s)) + 1`. -/
theorem zetaCodeLen_le {s : ℝ} (hs : 1 < s) (k : ℕ) :
    (zetaCodeLen s k : ℝ) ≤
      s * Real.logb 2 ((k : ℝ) + 1) + Real.logb 2 (zetaSum s) + 1 := by
  have hnonneg : 0 ≤ -Real.logb 2 (zetaProb s k) := by
    rw [neg_logb_zetaProb hs k]
    have h1 : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
      Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h2 : 0 ≤ Real.logb 2 (zetaSum s) := Real.logb_nonneg one_lt_two (one_le_zetaSum hs)
    nlinarith
  rw [← neg_logb_zetaProb hs k]
  exact (Nat.ceil_lt_add_one hnonneg).le

/-- Kraft term bound `2^(-L_s(k)) ≤ p_s(k)`. -/
theorem two_pow_neg_zetaCodeLen_le {s : ℝ} (hs : 1 < s) (k : ℕ) :
    ((2 : ℝ) ^ (zetaCodeLen s k))⁻¹ ≤ zetaProb s k := by
  have hceil : -Real.logb 2 (zetaProb s k) ≤ (zetaCodeLen s k : ℝ) := Nat.le_ceil _
  have hneg : -(zetaCodeLen s k : ℝ) ≤ Real.logb 2 (zetaProb s k) := by linarith
  calc
    ((2 : ℝ) ^ (zetaCodeLen s k))⁻¹ = (2 : ℝ) ^ (-(zetaCodeLen s k : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (zetaProb s k)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hneg
    _ = zetaProb s k := Real.rpow_logb zero_lt_two one_lt_two.ne' (zetaProb_pos hs k)

/-! ### Explicit Prefix-Free Binary Arithmetic / Shannon–Fano Code -/

/-- Big-endian `len`-bit binary representation of `n` (with MSB first, LSB last). -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | len + 1, n => (natToBits len (n / 2)).concat (decide (n % 2 = 1))

/-- Length of `natToBits len n` is `len`. -/
@[simp]
theorem length_natToBits (len n : ℕ) : (natToBits len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [natToBits, ih]

/-- Big-endian unsigned integer value of a bitstring. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) * 2 ^ w.length + bitsToNat w

private lemma bitsToNat_concat (w : List Bool) (b : Bool) :
    bitsToNat (w.concat b) = 2 * bitsToNat w + if b then 1 else 0 := by
  induction w with
  | nil => simp [bitsToNat]
  | cons a t ih =>
    simp only [List.concat_eq_append, List.cons_append, bitsToNat, List.length_append,
      List.length_singleton]
    rw [← List.concat_eq_append, ih, pow_succ]
    ring

private lemma bitsToNat_append (w u : List Bool) :
    bitsToNat (w ++ u) = bitsToNat w * 2 ^ u.length + bitsToNat u := by
  induction u using List.reverseRecOn with
  | nil => simp [bitsToNat]
  | append_singleton u b ih =>
    rw [← List.append_assoc, ← List.concat_eq_append, bitsToNat_concat,
      ← List.concat_eq_append, bitsToNat_concat, ih]
    simp only [List.concat_eq_append, List.length_append, List.length_singleton, pow_succ]
    ring

private lemma bitsToNat_lt (w : List Bool) : bitsToNat w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [bitsToNat]
  | append_singleton w b ih =>
    rw [← List.concat_eq_append, bitsToNat_concat]
    simp only [List.concat_eq_append, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega

private lemma bitsToNat_natToBits {len n : ℕ} (hn : n < 2 ^ len) :
    bitsToNat (natToBits len n) = n := by
  induction len generalizing n with
  | zero => simp at hn; simp [hn, natToBits, bitsToNat]
  | succ len ih =>
    rw [natToBits, bitsToNat_concat, ih (by rw [pow_succ'] at hn; omega)]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Dyadic cumulative offset `N_s(k) = ∑_{j < k} 2^(L_s(k) - L_s(j))` for the arithmetic /
Shannon–Fano zeta code. -/
def zetaCodeOffset (s : ℝ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 2 ^ (zetaCodeLen s k - zetaCodeLen s j)

private lemma zetaCodeOffset_lt {s : ℝ} (hs : 1 < s) (k : ℕ) :
    zetaCodeOffset s k < 2 ^ zetaCodeLen s k := by
  have hreal : (zetaCodeOffset s k : ℝ) < (2 : ℝ) ^ zetaCodeLen s k := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ zetaCodeLen s k := by positivity
    rw [← div_lt_one hpow_pos]
    have hdiv : (zetaCodeOffset s k : ℝ) / (2 : ℝ) ^ zetaCodeLen s k =
        ∑ j ∈ Finset.range k, ((2 : ℝ) ^ zetaCodeLen s j)⁻¹ := by
      unfold zetaCodeOffset
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : zetaCodeLen s j ≤ zetaCodeLen s k :=
        zetaCodeLen_mono hs (Finset.mem_range.mp hj).le
      rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_iff hpow_pos.ne']
      have hsub : (2 : ℝ) ^ (zetaCodeLen s k - zetaCodeLen s j) * (2 : ℝ) ^ zetaCodeLen s j =
          (2 : ℝ) ^ zetaCodeLen s k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      calc
        (2 : ℝ) ^ (zetaCodeLen s k - zetaCodeLen s j)
          = ((2 : ℝ) ^ zetaCodeLen s j)⁻¹ *
              ((2 : ℝ) ^ (zetaCodeLen s k - zetaCodeLen s j) * (2 : ℝ) ^ zetaCodeLen s j) := by
            field_simp
        _ = ((2 : ℝ) ^ zetaCodeLen s j)⁻¹ * (2 : ℝ) ^ zetaCodeLen s k := by rw [hsub]
    rw [hdiv]
    have hle_sum : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ zetaCodeLen s j)⁻¹ ≤
        ∑ j ∈ Finset.range k, zetaProb s j :=
      Finset.sum_le_sum fun j _ ↦ two_pow_neg_zetaCodeLen_le hs j
    have hlt_one : ∑ j ∈ Finset.range k, zetaProb s j < 1 := by
      rw [← tsum_zetaProb hs]
      have hsub : ∑ j ∈ Finset.range (k + 1), zetaProb s j ≤ ∑' j : ℕ, zetaProb s j :=
        (summable_zetaProb hs).sum_le_tsum (Finset.range (k + 1))
          (fun j _ ↦ (zetaProb_pos hs j).le)
      rw [Finset.sum_range_succ] at hsub
      linarith [zetaProb_pos hs k]
    exact lt_of_le_of_lt hle_sum hlt_one
  exact_mod_cast hreal

/-- Explicit prefix-free binary arithmetic / Shannon–Fano code for the zeta distribution `p_s`
(Definitions 1 & 2, `main.tex:942, 1031`). -/
def zetaCode (s : ℝ) (k : ℕ) : List Bool :=
  natToBits (zetaCodeLen s k) (zetaCodeOffset s k)

/-- Exact length of `zetaCode s k`. -/
@[simp]
theorem length_zetaCode (s : ℝ) (k : ℕ) : (zetaCode s k).length = zetaCodeLen s k :=
  length_natToBits _ _

private lemma not_isPrefix_zetaCode_of_lt {s : ℝ} (hs : 1 < s) {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    ¬ (zetaCode s k₁ <+: zetaCode s k₂) := by
  rintro ⟨u, hu⟩
  have hlen : zetaCodeLen s k₁ + u.length = zetaCodeLen s k₂ := by
    have := congrArg List.length hu
    simpa [length_zetaCode] using this
  have hval := congrArg bitsToNat hu
  rw [bitsToNat_append, zetaCode, zetaCode,
    bitsToNat_natToBits (zetaCodeOffset_lt hs k₁),
    bitsToNat_natToBits (zetaCodeOffset_lt hs k₂)] at hval
  have hupper : zetaCodeOffset s k₂ < (zetaCodeOffset s k₁ + 1) * 2 ^ u.length := by
    rw [← hval, add_mul, one_mul]
    exact Nat.add_lt_add_left (bitsToNat_lt u) _
  have hlower : (zetaCodeOffset s k₁ + 1) * 2 ^ u.length ≤ zetaCodeOffset s k₂ := by
    have hsplit : Finset.range (k₁ + 1) ⊆ Finset.range k₂ :=
      Finset.range_mono (Nat.succ_le_of_lt hlt)
    have hsum1 : ∑ j ∈ Finset.range (k₁ + 1), 2 ^ (zetaCodeLen s k₂ - zetaCodeLen s j) ≤
        zetaCodeOffset s k₂ :=
      Finset.sum_le_sum_of_subset hsplit
    rw [Finset.sum_range_succ] at hsum1
    have hu_eq : zetaCodeLen s k₂ - zetaCodeLen s k₁ = u.length := by omega
    have hmul : ∑ j ∈ Finset.range k₁, 2 ^ (zetaCodeLen s k₂ - zetaCodeLen s j) =
        zetaCodeOffset s k₁ * 2 ^ u.length := by
      unfold zetaCodeOffset
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : zetaCodeLen s j ≤ zetaCodeLen s k₁ :=
        zetaCodeLen_mono hs (Finset.mem_range.mp hj).le
      rw [← pow_add]
      congr 1
      omega
    rw [hmul, hu_eq] at hsum1
    simpa [add_mul, one_mul] using hsum1
  omega

/-- For `s > 1`, `zetaCode s` is injective. -/
theorem injective_zetaCode {s : ℝ} (hs : 1 < s) : Function.Injective (zetaCode s) := by
  intro k₁ k₂ heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (not_isPrefix_zetaCode_of_lt hs hlt (heq ▸ List.prefix_refl _)).elim
  · rfl
  · exact (not_isPrefix_zetaCode_of_lt hs hgt (heq.symm ▸ List.prefix_refl _)).elim

/-- For `s > 1`, the range of `zetaCode s` is a prefix-free binary code
(`InformationTheory.IsPrefixFree`). -/
theorem isPrefixFree_range_zetaCode {s : ℝ} (hs : 1 < s) :
    InformationTheory.IsPrefixFree (Set.range (zetaCode s)) := by
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hpre
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (not_isPrefix_zetaCode_of_lt hs hlt hpre).elim
  · rfl
  · have hlen1 : zetaCodeLen s k₂ ≤ zetaCodeLen s k₁ := zetaCodeLen_mono hs hgt.le
    have hlen2 : zetaCodeLen s k₁ ≤ zetaCodeLen s k₂ := by
      simpa [length_zetaCode] using hpre.length_le
    exact List.IsPrefix.eq_of_length hpre (by simp [length_zetaCode, le_antisymm hlen2 hlen1])

/-- Decoder `ζ⁻¹` for `zetaCode s`, recovering `k` from `zetaCode s k`. -/
def zetaDecode (s : ℝ) (w : List Bool) : ℕ :=
  Function.invFun (zetaCode s) w

/-- Exact decoding identity `zetaDecode s (zetaCode s k) = k` (`main.tex:953, 1035`). -/
@[simp]
theorem zetaDecode_zetaCode {s : ℝ} (hs : 1 < s) (k : ℕ) :
    zetaDecode s (zetaCode s k) = k :=
  Function.leftInverse_invFun (injective_zetaCode hs) k

/-! ### Codelength Bounds (`eq:ppr_codelength`, `thm:approximate_ppr_properties` Part 2) -/

/-- Pointwise codelength upper bound for `zetaCode s`. -/
theorem length_zetaCode_le {s : ℝ} (hs : 1 < s) (k : ℕ) :
    ((zetaCode s k).length : ℝ) ≤
      s * Real.logb 2 ((k : ℝ) + 1) + Real.logb 2 (zetaSum s) + 1 := by
  rw [length_zetaCode]
  exact zetaCodeLen_le hs k

/-- Pointwise codelength lower bound for `zetaCode s`. -/
theorem length_zetaCode_ge {s : ℝ} (hs : 1 < s) (k : ℕ) :
    s * Real.logb 2 ((k : ℝ) + 1) + Real.logb 2 (zetaSum s) ≤ ((zetaCode s k).length : ℝ) := by
  rw [length_zetaCode]
  exact zetaCodeLen_ge hs k

/-- Expected codelength upper bound for the zeta code with parameter `s = 1 + 1 / ℓ`:
whenever `E[log₂(K + 1)] ≤ ℓ` (`ℓ > 0`), `E[|zetaCode (1 + 1 / ℓ) K|] ≤ ℓ + log₂(ℓ + 1) + 2`
(`eq:ppr_codelength`, `main.tex:947, 1056`). -/
theorem expected_length_zetaCode_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} (hK : AEMeasurable K P) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hint : Integrable (fun ω ↦ Real.logb 2 ((K ω : ℝ) + 1)) P)
    (hbound : ∫ ω, Real.logb 2 ((K ω : ℝ) + 1) ∂P ≤ ℓ) :
    Integrable (fun ω ↦ ((zetaCode (1 + 1 / ℓ) (K ω)).length : ℝ)) P ∧
      ∫ ω, ((zetaCode (1 + 1 / ℓ) (K ω)).length : ℝ) ∂P ≤
        ℓ + Real.logb 2 (ℓ + 1) + 2 := by
  set s : ℝ := 1 + 1 / ℓ
  have hs : 1 < s := by
    have : 0 < 1 / ℓ := div_pos one_pos hℓ
    linarith
  have hmeas : AEMeasurable (fun ω ↦ ((zetaCode s (K ω)).length : ℝ)) P :=
    (measurable_from_top (f := fun k : ℕ ↦ ((zetaCode s k).length : ℝ))).comp_aemeasurable hK
  have hrhs_int : Integrable
      (fun ω ↦ s * Real.logb 2 ((K ω : ℝ) + 1) + (Real.logb 2 (zetaSum s) + 1)) P :=
    (hint.const_mul s).add (integrable_const _)
  have hlen_int : Integrable (fun ω ↦ ((zetaCode s (K ω)).length : ℝ)) P := by
    refine Integrable.mono' hrhs_int hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have := length_zetaCode_le hs (K ω)
    linarith
  refine ⟨hlen_int, ?_⟩
  have hZ : zetaSum s ≤ ℓ + 1 := by
    have h1 := zetaSum_le hs
    have hsub : s - 1 = 1 / ℓ := by simp [s]
    rw [hsub, one_div_one_div] at h1
    linarith
  have hlogZ : Real.logb 2 (zetaSum s) ≤ Real.logb 2 (ℓ + 1) :=
    Real.logb_le_logb_of_le one_lt_two (zetaSum_pos hs) hZ
  calc
    ∫ ω, ((zetaCode s (K ω)).length : ℝ) ∂P
      ≤ ∫ ω, (s * Real.logb 2 ((K ω : ℝ) + 1) + (Real.logb 2 (zetaSum s) + 1)) ∂P := by
        refine integral_mono hlen_int hrhs_int fun ω ↦ ?_
        have := length_zetaCode_le hs (K ω)
        linarith
    _ = s * (∫ ω, Real.logb 2 ((K ω : ℝ) + 1) ∂P) + (Real.logb 2 (zetaSum s) + 1) := by
        rw [integral_add (hint.const_mul s) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ s * ℓ + (Real.logb 2 (ℓ + 1) + 1) := by
        have hs0 : 0 ≤ s := by linarith
        nlinarith
    _ = ℓ + Real.logb 2 (ℓ + 1) + 2 := by
        have hmul : s * ℓ = ℓ + 1 := by
          simp only [s]
          field_simp [hℓ.ne']
        linarith

end Papers.arxiv_2607_03392

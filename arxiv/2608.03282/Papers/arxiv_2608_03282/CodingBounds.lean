module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicheng Liu, Liuquan Yao, Guiying Yan,
   Zhiming Ma, Zechun Hu, "Reliability-Dependent Scaling Laws of Deterministic Identification
   over Binary Symmetric Channels", arXiv:2608.03282 (v1), https://arxiv.org/abs/2608.03282.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import Papers.arxiv_2608_03282.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Auxiliary Coding-Theoretic Bounds and Binary Rate Estimates

Classical Gilbert–Varshamov and Hamming bounds for binary block codes in `𝔽₂ⁿ`, finite-blocklength
and asymptotic base-`2` rate estimates in terms of normalized binary entropy
`Real.qaryEntropyBase 2`, and extraction of maximal Hamming-separated deterministic identification
codes with `bscHammingShell` decoding regions over `BSC(δ)`.

## Main declarations

- `Papers.arxiv_2608_03282.gv_coding_bound`,
  `Papers.arxiv_2608_03282.hamming_coding_bound`,
  `Papers.arxiv_2608_03282.coding_bounds_pair`.
- `Papers.arxiv_2608_03282.coding_rate_lower_bound`,
  `Papers.arxiv_2608_03282.coding_rate_upper_bound_repaired`,
  `Papers.arxiv_2608_03282.coding_rate_upper_bound_asymptotic`,
  `Papers.arxiv_2608_03282.coding_rate_upper_bound_asymptotic_dist`.
- `Papers.arxiv_2608_03282.bscHammingShellDIDCode`,
  `Papers.arxiv_2608_03282.exists_bscHammingShell_didCode`,
  `Papers.arxiv_2608_03282.optimalDIDRate_ge_of_bscHammingShell`,
  `Papers.arxiv_2608_03282.optimalDIDRate_bsc_le_coding_rate`.

## Source correspondence

In `arXiv:2608.03282v1`, proved under standard Lean axioms:
- Section II-C, Lemma: `gv_coding_bound`,
  `hamming_coding_bound`, `coding_bounds_pair`.
- Section II-C, normalized rate bounds:
  `coding_rate_lower_bound`, `coding_rate_upper_bound_repaired`,
  `coding_rate_upper_bound_asymptotic`, `coding_rate_upper_bound_asymptotic_dist`.
- Section III, binary code extraction and DID rate bridges:
  `bscHammingShellDIDCode`, `exists_bscHammingShell_didCode`,
  `optimalDIDRate_ge_of_bscHammingShell`, `optimalDIDRate_bsc_le_coding_rate`.

## Formalization Notes

See `README.md#formalization-notes` regarding the finite-blocklength polynomial sublinear term
`Real.logb 2 (n + 1) / n` and integer floor `⌊(d - 1) / 2⌋` in the upper bound of
.
-/

@[expose] public section

namespace Papers.arxiv_2608_03282

open InformationTheory MeasureTheory ProbabilityTheory Filter Finset Set
open scoped BigOperators Topology

/-! ### 1. Binary entropy and extremal Hamming code preliminaries -/

section EntropyAndCodePrelims

/-- Normalized binary entropy `Real.qaryEntropyBase 2 x` equals `Real.binEntropy x / Real.log 2`. -/
theorem qaryEntropyBase_two_eq_binEntropy_div_log (x : ℝ) :
    Real.qaryEntropyBase 2 x = Real.binEntropy x / Real.log 2 := by
  rw [Real.qaryEntropyBase_eq_logb, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  push_cast; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one]
  simp only [Real.negMulLog_def, Real.logb]; ring

/-- Base-`2` logarithmic formula `h(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
theorem qaryEntropyBase_two_eq_logb (x : ℝ) :
    Real.qaryEntropyBase 2 x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
  rw [Real.qaryEntropyBase_eq_logb]
  push_cast; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one]; ring

/-- Symmetry `h(1 - x) = h(x)` of normalized binary entropy. -/
theorem qaryEntropyBase_two_symm (x : ℝ) :
    Real.qaryEntropyBase 2 (1 - x) = Real.qaryEntropyBase 2 x := by
  rw [qaryEntropyBase_two_eq_binEntropy_div_log, qaryEntropyBase_two_eq_binEntropy_div_log,
    Real.binEntropy_one_sub]

/-- `Real.qaryEntropyBase 2` is strictly increasing on `[0, 1 / 2]`. -/
theorem qaryEntropyBase_two_strictMonoOn :
    StrictMonoOn (Real.qaryEntropyBase 2) (Set.Icc 0 (1 / 2)) := by
  have h := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  norm_num at h; exact h

/-- `Real.qaryEntropyBase 2` is monotone nondecreasing on `[0, 1 / 2]`. -/
theorem qaryEntropyBase_two_monoOn :
    MonotoneOn (Real.qaryEntropyBase 2) (Set.Icc 0 (1 / 2)) :=
  qaryEntropyBase_two_strictMonoOn.monotoneOn

private theorem sub_le_qaryEntropyBase_two_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 3) :
    b - a ≤ Real.qaryEntropyBase 2 b - Real.qaryEntropyBase 2 a := by
  let g : ℝ → ℝ := fun x ↦ Real.qaryEntropyBase 2 x - x
  have hg_cont : Continuous g := (Real.qaryEntropyBase_continuous 2).sub continuous_id
  have hg_deriv : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 3)),
      HasDerivAt g
        ((Real.log ((2 : ℝ) - 1) + Real.log (1 - x) - Real.log x) / Real.log 2 - 1) x := by
    intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    exact (Real.hasDerivAt_qaryEntropyBase 2 hx.1.ne' (by linarith)).sub (hasDerivAt_id x)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) (1 / 3))) := fun x hx ↦
    (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 3)), 0 ≤ deriv g x := by
    intro x hx
    rw [(hg_deriv x hx).deriv]
    rw [interior_Icc, Set.mem_Ioo] at hx
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le : Real.log (2 * x) ≤ Real.log (1 - x) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul two_ne_zero hx.1.ne'] at hlog_le
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, Real.log_one, zero_add, sub_nonneg, one_le_div hlog2_pos]
    linarith
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 3)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) hg_cont.continuousOn hdiff hnonneg
  have hle : g a ≤ g b := hmono ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  dsimp [g] at hle
  linarith

/-- Antitonicity of `TauCeti.maxHammingCodeCard q n d` in the minimum distance `d`. -/
theorem maxHammingCodeCard_anti_dist (q n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    TauCeti.maxHammingCodeCard q n d₂ ≤ TauCeti.maxHammingCodeCard q n d₁ := by
  obtain ⟨C, hC, hcard⟩ := TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard q n d₂
  rw [← hcard]
  exact TauCeti.card_le_maxHammingCodeCard
    (fun x hx y hy hne ↦ hd.trans (hC x hx y hy hne))
    (Fintype.card_fin n) (Fintype.card_fin q)

/-- Universal upper bound `TauCeti.maxHammingCodeCard q n d ≤ q ^ n`. -/
theorem maxHammingCodeCard_le_pow (q n d : ℕ) :
    TauCeti.maxHammingCodeCard q n d ≤ q ^ n := by
  obtain ⟨C, -, hcard⟩ := TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard q n d
  rw [← hcard]
  exact (Finset.card_le_univ C).trans_eq (by simp)

/-- When `n < d` and `1 ≤ q`, no two distinct words in `Fin n → Fin q` have Hamming distance
at least `d`, so `TauCeti.maxHammingCodeCard q n d = 1`. -/
theorem maxHammingCodeCard_eq_one_of_gt {q n d : ℕ} (hq : 1 ≤ q) (hgt : n < d) :
    TauCeti.maxHammingCodeCard q n d = 1 := by
  obtain ⟨C, hC, hcard⟩ := TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard q n d
  have hpos : 0 < TauCeti.maxHammingCodeCard q n d := TauCeti.maxHammingCodeCard_pos hq n d
  have hle1 : C.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro x y hx hy
    by_contra hne
    have hd_le : d ≤ hammingDist x y := hC x hx y hy hne
    have hle_n : hammingDist x y ≤ n := by
      simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := x) (y := y)
    omega
  omega

/-- Binary Hamming ball volume `hammingBallVolume 2 n r` casted to `ℝ` as a binomial sum. -/
theorem hammingBallVolume_two_cast (n r : ℕ) :
    (TauCeti.hammingBallVolume 2 n r : ℝ) =
      ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) := by
  rw [TauCeti.hammingBallVolume_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  norm_num

end EntropyAndCodePrelims

/-! ### 2. Classical Gilbert–Varshamov and Hamming bounds (`Lemma_Coding_Bounds`) -/

section ClassicalCodingBounds

/-- Binary Gilbert–Varshamov lower bound on `A₂(n, d)`: for `1 ≤ d`,
`2 ^ n / ∑_{i = 0}^{d - 1} n.choose i ≤ A₂(n, d)`. -/
theorem gv_coding_bound {n d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) ^ n / (∑ i ∈ Finset.range d, (n.choose i : ℝ)) ≤
      (TauCeti.maxHammingCodeCard 2 n d : ℝ) := by
  have hvol_eq : (∑ i ∈ Finset.range d, (n.choose i : ℝ)) =
      (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) := by
    rw [hammingBallVolume_two_cast, Nat.sub_add_cancel hd]
  have hvol_pos : (0 : ℝ) < TauCeti.hammingBallVolume 2 n (d - 1) :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 2 n (d - 1))
  rw [hvol_eq, div_le_iff₀ hvol_pos]
  exact_mod_cast TauCeti.pow_le_maxHammingCodeCard_mul_hammingBallVolume (by decide) n hd

/-- Binary Hamming (sphere-packing) upper bound on `A₂(n, d)`: for `1 ≤ d`,
`A₂(n, d) ≤ 2 ^ n / ∑_{i = 0}^{⌊(d - 1) / 2⌋} n.choose i`. -/
theorem hamming_coding_bound {n d : ℕ} (hd : 1 ≤ d) :
    (TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤
      (2 : ℝ) ^ n / (∑ i ∈ Finset.range ((d - 1) / 2 + 1), (n.choose i : ℝ)) := by
  set t : ℕ := (d - 1) / 2
  have hvol_eq : (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) =
      (TauCeti.hammingBallVolume 2 n t : ℝ) :=
    (hammingBallVolume_two_cast n t).symm
  have hvol_pos : (0 : ℝ) < TauCeti.hammingBallVolume 2 n t :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 2 n t)
  rw [hvol_eq, le_div_iff₀ hvol_pos]
  have htd : 2 * t + 1 ≤ d := by omega
  have hanti : TauCeti.maxHammingCodeCard 2 n d ≤
      TauCeti.maxHammingCodeCard 2 n (2 * t + 1) :=
    maxHammingCodeCard_anti_dist 2 n htd
  have hsp : TauCeti.maxHammingCodeCard 2 n d * TauCeti.hammingBallVolume 2 n t ≤ 2 ^ n :=
    (Nat.mul_le_mul_right _ hanti).trans
      (TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le 2 n t)
  exact_mod_cast hsp

/-- Combined Gilbert–Varshamov and Hamming two-sided bounds on `A₂(n, d)` for `1 ≤ d`. -/
theorem coding_bounds_pair {n d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) ^ n / (∑ i ∈ Finset.range d, (n.choose i : ℝ)) ≤
        (TauCeti.maxHammingCodeCard 2 n d : ℝ) ∧
      (TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤
        (2 : ℝ) ^ n / (∑ i ∈ Finset.range ((d - 1) / 2 + 1), (n.choose i : ℝ)) :=
  ⟨gv_coding_bound hd, hamming_coding_bound hd⟩

end ClassicalCodingBounds

/-! ### 3. Normalized binary coding rate bounds -/

section CodingRateBounds

/-- Nonasymptotic Gilbert–Varshamov rate lower bound: for `1 ≤ d` and `2 * d ≤ n`,
`1 - h(d / n) ≤ (log₂ A₂(n, d)) / n`. -/
theorem coding_rate_lower_bound {n d : ℕ} (hd : 1 ≤ d) (hdn : 2 * d ≤ n) :
    1 - Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) ≤
      Real.logb 2 (TauCeti.maxHammingCodeCard 2 n d : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hd_div_le : (d : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h2d : (2 : ℝ) * d ≤ n := by exact_mod_cast hdn
    linarith
  have hd1_le : ((d - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    exact_mod_cast Nat.sub_le d 1
  have hr_bound : ((d - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 - 1 / (2 : ℝ) := by
    linarith
  have hvol_ub : (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (n : ℝ))) :=
    TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (by decide) hn1 hr_bound
  have hent_mono : Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) :=
    qaryEntropyBase_two_monoOn
      ⟨by positivity, hd1_le.trans hd_div_le⟩
      ⟨by positivity, hd_div_le⟩
      hd1_le
  have hvol_pos : (0 : ℝ) < TauCeti.hammingBallVolume 2 n (d - 1) :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 2 n (d - 1))
  have hlog_vol : Real.logb 2 (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) ≤
      (n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) := by
    calc Real.logb 2 (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ)
        ≤ Real.logb 2
            ((2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (n : ℝ)))) :=
          Real.logb_le_logb_of_le one_lt_two hvol_pos hvol_ub
      _ = (n : ℝ) * Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (n : ℝ)) :=
          Real.logb_rpow two_pos one_lt_two.ne'
      _ ≤ (n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hent_mono hn_pos.le
  have hgv : (2 : ℝ) ^ n / (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) ≤
      (TauCeti.maxHammingCodeCard 2 n d : ℝ) := by
    have hsum : (∑ i ∈ Finset.range d, (n.choose i : ℝ)) =
        (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) := by
      rw [hammingBallVolume_two_cast, Nat.sub_add_cancel hd]
    simpa [hsum] using gv_coding_bound (n := n) hd
  have hquot_pos : (0 : ℝ) < (2 : ℝ) ^ n / (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) :=
    div_pos (by positivity) hvol_pos
  have hlog_gv : (n : ℝ) - Real.logb 2 (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) ≤
      Real.logb 2 (TauCeti.maxHammingCodeCard 2 n d : ℝ) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two hquot_pos hgv
    rw [Real.logb_div (by positivity) hvol_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at h1
    exact h1
  rw [le_div_iff₀ hn_pos]
  linarith

/-- Convenience form of `coding_rate_lower_bound` under `1 ≤ d` and `d ≤ n / 2`. -/
theorem coding_rate_lower_bound_div_two {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n / 2) :
    1 - Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) ≤
      Real.logb 2 (TauCeti.maxHammingCodeCard 2 n d : ℝ) / (n : ℝ) :=
  coding_rate_lower_bound hd1 (by omega)

/-- Nonasymptotic sphere-packing rate upper bound at odd minimum distance `2 * t + 1`:
for `1 ≤ n` and `t ≤ n`, `(log₂ A₂(n, 2t + 1)) / n ≤ 1 - h(t / n) + log₂(n + 1) / n`. -/
theorem coding_rate_upper_bound_odd {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) :
    Real.logb 2 (TauCeti.maxHammingCodeCard 2 n (2 * t + 1) : ℝ) / (n : ℝ) ≤
      1 - Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ)) +
        Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcard_pos : (0 : ℝ) < TauCeti.maxHammingCodeCard 2 n (2 * t + 1) :=
    Nat.cast_pos.mpr (TauCeti.maxHammingCodeCard_pos (by decide) n (2 * t + 1))
  have hvol_pos : (0 : ℝ) < TauCeti.hammingBallVolume 2 n t :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos 2 n t)
  have hsp : (TauCeti.maxHammingCodeCard 2 n (2 * t + 1) : ℝ) *
      (TauCeti.hammingBallVolume 2 n t : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le 2 n t
  have hvol_lb : (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ))) /
      ((n : ℝ) + 1) ≤ (TauCeti.hammingBallVolume 2 n t : ℝ) :=
    TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume (by decide) hn ht
  have hmul : (TauCeti.maxHammingCodeCard 2 n (2 * t + 1) : ℝ) *
      (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ))) ≤
      (2 : ℝ) ^ n * ((n : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hvol_lb hcard_pos.le
    rw [← mul_div_assoc, div_le_iff₀ hn1_pos] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsp hn1_pos.le)
  have hrpow_pos : (0 : ℝ) <
      (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ))) := by positivity
  have hlog := Real.logb_le_logb_of_le one_lt_two (mul_pos hcard_pos hrpow_pos) hmul
  rw [Real.logb_mul hcard_pos.ne' hrpow_pos.ne',
    Real.logb_rpow two_pos one_lt_two.ne',
    Real.logb_mul (by positivity) hn1_pos.ne',
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  have hdiv : Real.logb 2 (TauCeti.maxHammingCodeCard 2 n (2 * t + 1) : ℝ) / (n : ℝ) ≤
      ((n : ℝ) - (n : ℝ) * Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ)) +
        Real.logb 2 ((n : ℝ) + 1)) / (n : ℝ) := by
    rw [div_le_div_iff_of_pos_right hn_pos]
    linarith
  have hrhs : ((n : ℝ) - (n : ℝ) * Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ)) +
      Real.logb 2 ((n : ℝ) + 1)) / (n : ℝ) =
      1 - Real.qaryEntropyBase 2 ((t : ℝ) / (n : ℝ)) +
        Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp
  rwa [hrhs] at hdiv

/-- Nonasymptotic Hamming rate upper bound (including the finite-blocklength polynomial term
`log₂(n + 1) / n` and integer floor `⌊(d - 1) / 2⌋`): for `1 ≤ d` and `d ≤ n`,
`(log₂ A₂(n, d)) / n ≤ 1 - h(⌊(d - 1) / 2⌋ / n) + log₂(n + 1) / n`. -/
theorem coding_rate_upper_bound_repaired {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    Real.logb 2 (TauCeti.maxHammingCodeCard 2 n d : ℝ) / (n : ℝ) ≤
      1 - Real.qaryEntropyBase 2 ((((d - 1) / 2 : ℕ) : ℝ) / (n : ℝ)) +
        Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) := by
  have hn : 1 ≤ n := hd.trans hdn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set t : ℕ := (d - 1) / 2
  have ht_le : t ≤ n := by omega
  have htd : 2 * t + 1 ≤ d := by omega
  have hcard_pos : (0 : ℝ) < TauCeti.maxHammingCodeCard 2 n d :=
    Nat.cast_pos.mpr (TauCeti.maxHammingCodeCard_pos (by decide) n d)
  have hanti : (TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤
      (TauCeti.maxHammingCodeCard 2 n (2 * t + 1) : ℝ) :=
    Nat.cast_le.mpr (maxHammingCodeCard_anti_dist 2 n htd)
  have hlog_le : Real.logb 2 (TauCeti.maxHammingCodeCard 2 n d : ℝ) / (n : ℝ) ≤
      Real.logb 2 (TauCeti.maxHammingCodeCard 2 n (2 * t + 1) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right
      (Real.logb_le_logb_of_le one_lt_two hcard_pos hanti) hn_pos.le
  exact hlog_le.trans (coding_rate_upper_bound_odd hn ht_le)

/-- Subpolynomial decay `log₂(n + 1) / n ^ α → 0` as `n → ∞` for every `0 < α`. -/
theorem tendsto_logb_succ_div_rpow_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) ^ α) atTop (nhds 0) := by
  have hnat_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ α) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ α) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  have hub_lim : Tendsto
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ α + (Real.log (n : ℝ) / (n : ℝ) ^ α) / Real.log 2)
      atTop (nhds 0) := by
    simpa using hinv.add (hnat_log.div_const (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact div_nonneg (Real.logb_nonneg one_lt_two (by linarith)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hle_two : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log (n : ℝ) :=
      (Real.log_le_log (by positivity) hle_two).trans_eq (Real.log_mul two_ne_zero hn_pos.ne')
    have hlogb_le : Real.logb 2 ((n : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) / Real.log 2 := by
      rw [Real.logb]
      exact (div_le_div_of_nonneg_right hlog_le hlog2_pos.le).trans_eq
        (by rw [add_div, div_self hlog2_pos.ne'])
    exact (div_le_div_of_nonneg_right hlogb_le (by positivity)).trans_eq
      (by rw [add_div, div_right_comm])

/-- Asymptotic Hamming rate upper bound absorbing the sublinear `log₂(n + 1) / n` term into a
constant shift inside `Real.qaryEntropyBase 2`: whenever `1 ≤ t n ≤ n / 2` and
`C' * n ^ α ≤ t n` eventually with `0 < α ≤ 1` and `0 < C'`, there exists `C₂ > 0` such that
eventually `(log₂ A₂(n, 2 t n + 1)) / n ≤ 1 - h(C₂ / n ^ (1 - α))`. -/
theorem coding_rate_upper_bound_asymptotic {t : ℕ → ℕ} {α C' : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hC' : 0 < C')
    (ht_range : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ t n ∧ t n ≤ n / 2)
    (ht_lb : ∀ᶠ n : ℕ in Filter.atTop, C' * (n : ℝ) ^ α ≤ (t n : ℝ)) :
    ∃ C₂ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (TauCeti.maxHammingCodeCard 2 n (2 * t n + 1) : ℝ) / (n : ℝ) ≤
        1 - Real.qaryEntropyBase 2 (C₂ / (n : ℝ) ^ (1 - α)) := by
  let C₂ : ℝ := min (C' / 2) (1 / 6)
  have hC₂_pos : 0 < C₂ := lt_min (half_pos hC') (by norm_num)
  have hC₂_le_half : 2 * C₂ ≤ C' := by linarith [min_le_left (C' / 2) (1 / 6)]
  have hC₂_le_sixth : C₂ ≤ 1 / 6 := min_le_right _ _
  refine ⟨C₂, hC₂_pos, ?_⟩
  have hlog_small : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) ^ α ≤ C₂ :=
    (tendsto_logb_succ_div_rpow_atTop hα0).eventually (ge_mem_nhds hC₂_pos)
  filter_upwards [eventually_ge_atTop 2, ht_range, ht_lb, hlog_small] with n hn2 htr htl hls
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hbase := coding_rate_upper_bound_odd hn1 (by omega : t n ≤ n)
  set y : ℝ := C₂ / (n : ℝ) ^ (1 - α)
  set x : ℝ := (t n : ℝ) / (n : ℝ)
  have hy_pos : 0 < y := div_pos hC₂_pos (by positivity)
  have hy_le : y ≤ C₂ :=
    div_le_self hC₂_pos.le (Real.one_le_rpow (by exact_mod_cast hn1) (by linarith))
  have hx_le_half : x ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    linarith [show (2 : ℝ) * (t n : ℝ) ≤ n by exact_mod_cast (by omega : 2 * t n ≤ n)]
  have hpow_split : (n : ℝ) ^ α / (n : ℝ) = 1 / (n : ℝ) ^ (1 - α) := by
    rw [div_eq_div_iff hn_pos.ne' (by positivity), ← Real.rpow_add hn_pos,
      show α + (1 - α) = 1 by ring, Real.rpow_one, one_mul]
  have h2y_le_x : 2 * y ≤ x := by
    calc 2 * y = 2 * C₂ * (1 / (n : ℝ) ^ (1 - α)) := by dsimp [y]; ring
      _ ≤ C' * (1 / (n : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_right hC₂_le_half (by positivity)
      _ = C' * (n : ℝ) ^ α / (n : ℝ) := by rw [← hpow_split, mul_div_assoc]
      _ ≤ (t n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right htl hn_pos.le
  have hent_chord : y ≤ Real.qaryEntropyBase 2 (2 * y) - Real.qaryEntropyBase 2 y := by
    linarith [sub_le_qaryEntropyBase_two_sub hy_pos.le (by linarith : y ≤ 2 * y) (by linarith)]
  have hent_mono : Real.qaryEntropyBase 2 (2 * y) ≤ Real.qaryEntropyBase 2 x :=
    qaryEntropyBase_two_monoOn ⟨by positivity, by linarith⟩ ⟨by linarith, hx_le_half⟩ h2y_le_x
  have hlog_le_y : Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) ≤ y := by
    have h1 : Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) =
        (Real.logb 2 ((n : ℝ) + 1) / (n : ℝ) ^ α) * (1 / (n : ℝ) ^ (1 - α)) := by
      rw [div_mul_div_comm, mul_one, ← Real.rpow_add hn_pos,
        show α + (1 - α) = 1 by ring, Real.rpow_one]
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hls (by positivity)).trans_eq (by dsimp [y]; ring)
  linarith

/-- General-distance version of `coding_rate_upper_bound_asymptotic`: if `d : ℕ → ℕ` satisfies
`C' * n ^ α ≤ d n` eventually with `0 < α ≤ 1` and `0 < C'`, there exists `C₂ > 0` such that
eventually `(log₂ A₂(n, d n)) / n ≤ 1 - h(C₂ / n ^ (1 - α))`. -/
theorem coding_rate_upper_bound_asymptotic_dist {d : ℕ → ℕ} {α C' : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hC' : 0 < C')
    (hd_lb : ∀ᶠ n : ℕ in Filter.atTop, C' * (n : ℝ) ^ α ≤ (d n : ℝ)) :
    ∃ C₂ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (TauCeti.maxHammingCodeCard 2 n (d n) : ℝ) / (n : ℝ) ≤
        1 - Real.qaryEntropyBase 2 (C₂ / (n : ℝ) ^ (1 - α)) := by
  let t : ℕ → ℕ := fun n ↦ min ((d n - 1) / 2) (n / 2)
  let C'' : ℝ := min (C' / 4) (1 / 4)
  have hC'' : 0 < C'' := lt_min (by positivity) (by norm_num)
  have hrpow_large : ∀ᶠ n : ℕ in Filter.atTop, 4 / C' ≤ (n : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.mem_atTop (4 / C'))
  have hd_ge4_ev : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n ∧ (4 : ℝ) ≤ C' * (n : ℝ) ^ α := by
    filter_upwards [hd_lb, hrpow_large] with n hdl hrp
    have h4 : (4 : ℝ) ≤ C' * (n : ℝ) ^ α := by
      simpa [mul_div_cancel₀ _ hC'.ne'] using mul_le_mul_of_nonneg_left hrp hC'.le
    exact ⟨by exact_mod_cast h4.trans hdl, h4⟩
  have ht_range : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ t n ∧ t n ≤ n / 2 := by
    filter_upwards [eventually_ge_atTop 4, hd_ge4_ev] with n hn4 ⟨hd4, _⟩
    exact ⟨le_min (by omega) (by omega), min_le_right _ _⟩
  have ht_lb : ∀ᶠ n : ℕ in Filter.atTop, C'' * (n : ℝ) ^ α ≤ (t n : ℝ) := by
    filter_upwards [eventually_ge_atTop 4, hd_lb, hd_ge4_ev] with n hn4 hdl ⟨hd4, h4⟩
    rcases min_cases ((d n - 1) / 2) (n / 2) with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp only [t]; rw [heq]
      have hdiv_real : (d n : ℝ) ≤ 2 * (((d n - 1) / 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : d n ≤ 2 * ((d n - 1) / 2) + 2)
      have hc_mul : C'' * (n : ℝ) ^ α ≤ (C' / 4) * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      linarith
    · dsimp only [t]; rw [heq]
      have hn_div_real : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      have hn4_real : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      have hrpow_le_n : (n : ℝ) ^ α ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hα1).trans_eq (Real.rpow_one _)
      have hc_mul : C'' * (n : ℝ) ^ α ≤ (1 / 4) * (n : ℝ) :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hrpow_le_n (by norm_num))
      linarith
  obtain ⟨C₂, hC₂_pos, hev⟩ :=
    coding_rate_upper_bound_asymptotic hα0 hα1 hC'' ht_range ht_lb
  refine ⟨C₂, hC₂_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hd_ge4_ev, hev] with n hn1 ⟨hd4, _⟩ hub
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have htd : 2 * t n + 1 ≤ d n := by
    have : t n ≤ (d n - 1) / 2 := min_le_left _ _
    omega
  have hcard_pos : (0 : ℝ) < TauCeti.maxHammingCodeCard 2 n (d n) :=
    Nat.cast_pos.mpr (TauCeti.maxHammingCodeCard_pos (by decide) n (d n))
  have hanti : (TauCeti.maxHammingCodeCard 2 n (d n) : ℝ) ≤
      (TauCeti.maxHammingCodeCard 2 n (2 * t n + 1) : ℝ) :=
    Nat.cast_le.mpr (maxHammingCodeCard_anti_dist 2 n htd)
  exact (div_le_div_of_nonneg_right
    (Real.logb_le_logb_of_le one_lt_two hcard_pos hanti) hn_pos.le).trans hub

end CodingRateBounds

/-! ### 4. Binary Hamming-shell DID code extraction and rate bridges -/

section DIDCodeExtraction

private lemma hammingDist_comp_finTwoEquiv {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist (fun k ↦ finTwoEquiv (x k)) (fun k ↦ finTwoEquiv (y k)) = hammingDist x y := by
  simp only [hammingDist]
  congr 1; ext k; simp [finTwoEquiv.injective.eq_iff]

/-- Canonical deterministic identification code of size `A₂(n, d)` over `Bool` with pairwise
Hamming distance at least `d` and decoding regions `bscHammingShell δ r`. -/
noncomputable def bscHammingShellDIDCode (δ : ℝ) (n d : ℕ) (r : ℝ) :
    DIDCode Bool Bool n (TauCeti.maxHammingCodeCard 2 n d) :=
  let S : Finset (Fin n → Fin 2) :=
    (TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 n d).choose
  let hcard : S.card = TauCeti.maxHammingCodeCard 2 n d :=
    (TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 n d).choose_spec.2
  let enum : Fin (TauCeti.maxHammingCodeCard 2 n d) ≃ S :=
    Fintype.equivOfCardEq (by simp [hcard])
  let cw : Fin (TauCeti.maxHammingCodeCard 2 n d) → (Fin n → Bool) :=
    fun i k ↦ finTwoEquiv ((enum i).1 k)
  { codewords := cw
    regions := fun i ↦ bscHammingShell δ r (cw i) }

/-- Decoding region of `bscHammingShellDIDCode` at message `i`. -/
@[simp]
theorem bscHammingShellDIDCode_regions (δ : ℝ) (n d : ℕ) (r : ℝ)
    (i : Fin (TauCeti.maxHammingCodeCard 2 n d)) :
    (bscHammingShellDIDCode δ n d r).regions i =
      bscHammingShell δ r ((bscHammingShellDIDCode δ n d r).codewords i) := rfl

/-- The codewords of `bscHammingShellDIDCode δ n d r` are injective. -/
theorem injective_bscHammingShellDIDCode_codewords (δ : ℝ) (n d : ℕ) (r : ℝ) :
    Function.Injective (bscHammingShellDIDCode δ n d r).codewords := by
  intro i j hij
  dsimp only [bscHammingShellDIDCode] at hij
  exact (Fintype.equivOfCardEq _).injective
    (Subtype.ext (funext fun k ↦ finTwoEquiv.injective (congr_fun hij k)))

/-- Distinct messages in `bscHammingShellDIDCode δ n d r` have Hamming distance at least `d`. -/
theorem le_hammingDist_bscHammingShellDIDCode (δ : ℝ) (n d : ℕ) (r : ℝ)
    {i j : Fin (TauCeti.maxHammingCodeCard 2 n d)} (hij : i ≠ j) :
    d ≤ hammingDist ((bscHammingShellDIDCode δ n d r).codewords i)
      ((bscHammingShellDIDCode δ n d r).codewords j) := by
  dsimp only [bscHammingShellDIDCode]
  rw [hammingDist_comp_finTwoEquiv]
  exact (TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard 2 n d).choose_spec.1
    _ (Subtype.mem _) _ (Subtype.mem _) fun heq ↦
      hij ((Fintype.equivOfCardEq _).injective (Subtype.ext heq))

/-- Existence of a binary DID code of size `A₂(n, d)` with injective codewords, pairwise Hamming
distance at least `d`, and `bscHammingShell δ r` decoding regions. -/
theorem exists_bscHammingShell_didCode (δ : ℝ) (n d : ℕ) (r : ℝ) :
    ∃ C : DIDCode Bool Bool n (TauCeti.maxHammingCodeCard 2 n d),
      Function.Injective C.codewords ∧
        (∀ i j : Fin (TauCeti.maxHammingCodeCard 2 n d),
          i ≠ j → d ≤ hammingDist (C.codewords i) (C.codewords j)) ∧
        (∀ i : Fin (TauCeti.maxHammingCodeCard 2 n d),
          C.regions i = bscHammingShell δ r (C.codewords i)) :=
  ⟨bscHammingShellDIDCode δ n d r,
    injective_bscHammingShellDIDCode_codewords δ n d r,
    fun _ _ hij ↦ le_hammingDist_bscHammingShellDIDCode δ n d r hij,
    bscHammingShellDIDCode_regions δ n d r⟩

/-- Type-I error of `bscHammingShellDIDCode` over `BSC(δ)` equals the two-sided binomial tail. -/
theorem didTypeIError_bscHammingShellDIDCode (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (n d : ℕ) (r : ℝ) (i : Fin (TauCeti.maxHammingCodeCard 2 n d)) :
    didTypeIError (bsc δ hδ0 hδ1) (bscHammingShellDIDCode δ n d r) i =
      Bin(n, bscUnitInterval δ hδ0 hδ1).real {k : ℕ | r < |(k : ℝ) - (n : ℝ) * δ|} :=
  didTypeIError_bscHammingShell_eq_binomial δ hδ0 hδ1
    (bscHammingShellDIDCode δ n d r).codewords r i

/-- Type-II error of `bscHammingShellDIDCode` over `BSC(δ)` in shifted `bscOutputPMF` form. -/
theorem didTypeIIError_bscHammingShellDIDCode (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (n d : ℕ) (r : ℝ) (i j : Fin (TauCeti.maxHammingCodeCard 2 n d)) :
    didTypeIIError (bsc δ hδ0 hδ1) (bscHammingShellDIDCode δ n d r) i j =
      ∑ y : Fin n → Bool,
        if |(hammingDist (boolWordXor ((bscHammingShellDIDCode δ n d r).codewords i)
              ((bscHammingShellDIDCode δ n d r).codewords j)) y : ℝ) - (n : ℝ) * δ| ≤ r
        then (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal else 0 :=
  didTypeIIError_bscHammingShell_eq_shift δ hδ0 hδ1
    (bscHammingShellDIDCode δ n d r).codewords r i j

/-- Achievability bridge from `bscHammingShellDIDCode` and `coding_rate_lower_bound` to
`optimalDIDRate`: if `bscHammingShellDIDCode δ n d r` is `(lam1, lam2)`-achievable for `BSC(δ)`
with `1 ≤ d` and `2 * d ≤ n`, then `1 - h(d / n) ≤ R*(BSC(δ), n, lam1, lam2)`. -/
theorem optimalDIDRate_ge_of_bscHammingShell (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n d : ℕ} (hd : 1 ≤ d) (hdn : 2 * d ≤ n) {r lam1 lam2 : ℝ}
    (hach : IsAchievableDID (bsc δ hδ0 hδ1) (bscHammingShellDIDCode δ n d r) lam1 lam2) :
    1 - Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) ≤
      optimalDIDRate (bsc δ hδ0 hδ1) n lam1 lam2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcard_le : TauCeti.maxHammingCodeCard 2 n d ≤
      maxDIDCard (bsc δ hδ0 hδ1) n lam1 lam2 :=
    card_le_maxDIDCard (bscHammingShellDIDCode δ n d r)
      (injective_bscHammingShellDIDCode_codewords δ n d r) hach
  have hcard_pos : (0 : ℝ) < TauCeti.maxHammingCodeCard 2 n d :=
    Nat.cast_pos.mpr (TauCeti.maxHammingCodeCard_pos (by decide) n d)
  have hrate_le : Real.logb 2 (TauCeti.maxHammingCodeCard 2 n d : ℝ) / (n : ℝ) ≤
      optimalDIDRate (bsc δ hδ0 hδ1) n lam1 lam2 := by
    rw [optimalDIDRate_def]
    exact div_le_div_of_nonneg_right
      (Real.logb_le_logb_of_le one_lt_two hcard_pos (Nat.cast_le.mpr hcard_le)) hn_pos.le
  exact (coding_rate_lower_bound hd hdn).trans hrate_le

/-- Converse cardinality bridge: any binary DID code with injective codewords and pairwise
Hamming distance at least `d` has size at most `A₂(n, d)`. -/
theorem card_didCode_le_maxHammingCodeCard {Y : Type*} {n N d : ℕ}
    (C : DIDCode Bool Y n N) (hinj : Function.Injective C.codewords)
    (hdist : ∀ i j : Fin N, i ≠ j → d ≤ hammingDist (C.codewords i) (C.codewords j)) :
    N ≤ TauCeti.maxHammingCodeCard 2 n d := by
  classical
  let S : Finset (Fin n → Bool) := Finset.univ.image C.codewords
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rw [← hScard]
  refine TauCeti.card_le_maxHammingCodeCard (fun x hx y hy hne ↦ ?_)
    (Fintype.card_fin n) Fintype.card_bool
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  exact hdist i j (fun hij ↦ hne (congr_arg C.codewords hij))

/-- Converse rate bridge: if every `(lam1, lam2)`-achievable binary DID code with injective
codewords has pairwise Hamming distance at least `d`, then for `1 ≤ n` and `0 ≤ lam1`,
`R*(W, n, lam1, lam2) ≤ (log₂ A₂(n, d)) / n`. -/
theorem optimalDIDRate_bsc_le_coding_rate (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n d : ℕ} (hn : 1 ≤ n) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1)
    (hdist : ∀ (N : ℕ) (C : DIDCode Bool Bool n N),
      Function.Injective C.codewords →
      IsAchievableDID (bsc δ hδ0 hδ1) C lam1 lam2 →
      ∀ i j : Fin N, i ≠ j → d ≤ hammingDist (C.codewords i) (C.codewords j)) :
    optimalDIDRate (bsc δ hδ0 hδ1) n lam1 lam2 ≤
      Real.logb 2 (TauCeti.maxHammingCodeCard 2 n d : ℝ) / (n : ℝ) := by
  obtain ⟨C, hinj, hach⟩ :=
    exists_didCode_card_eq_maxDIDCard (bsc δ hδ0 hδ1) n hlam1 lam2
  have hcard_le : maxDIDCard (bsc δ hδ0 hδ1) n lam1 lam2 ≤
      TauCeti.maxHammingCodeCard 2 n d :=
    card_didCode_le_maxHammingCodeCard C hinj (hdist _ C hinj hach)
  have hcard_pos : (0 : ℝ) < maxDIDCard (bsc δ hδ0 hδ1) n lam1 lam2 :=
    Nat.cast_pos.mpr (one_le_maxDIDCard (bsc δ hδ0 hδ1) n hlam1 lam2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [optimalDIDRate_def]
  exact div_le_div_of_nonneg_right
    (Real.logb_le_logb_of_le one_lt_two hcard_pos (Nat.cast_le.mpr hcard_le)) hn_pos.le

end DIDCodeExtraction

end Papers.arxiv_2608_03282

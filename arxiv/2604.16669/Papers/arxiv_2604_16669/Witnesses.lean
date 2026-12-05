module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Stringology Based
   Cryptology", arXiv:2604.16669, https://arxiv.org/abs/2604.16669. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16669.Defs
public import Papers.arxiv_2604_16669.PatternAnalysis
public import Papers.arxiv_2604_16669.ThreatModel
public import Papers.arxiv_2604_16669.EntropyAndPinsker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Non-Degenerate Witnesses (`arXiv:2604.16669`)

Unconditional, non-degenerate ground witnesses jointly instantiating the SBC pipeline definitions
and theorems on genuine finite binary sequences and keystream distributions.

## Main results

- `witness_alg1_concrete`: on the 8-bit sequence `10110100` and 3-bit pattern `101`, Algorithm 1
  computes exact count `2` and normalized frequency `1 / 3`.
- `witness_fig5_uniform_entropies`: uniform bitstring distributions for `m ∈ {8, 16, 32}` attain
  exact entropies `8`, `16`, and `32` bits (matching Figure 5's Random baseline, `main.tex:514`).
- `witness_single_seq_entropy_lt_twelve`: for the paper's sequence length `n = 2^12 = 4096` and
  `m = 32` (`main.tex:305, 315`), any single sequence has empirical pattern entropy strictly below
  `12` bits (`log₂ 4065 < 12`).
- `witness_nonuniform_keystream_sbc`: concrete 3-bit (`8`-state) colliding keystream generator
  achieving exact `L¹` deviation `1 / 4`, Bayes distinguishing advantage `1 / 8`, exact pattern
  entropy `11 / 4 < 3`, and strictly positive Pinsker gap bound.
-/

public section

namespace Papers.arxiv_2604_16669

open scoped BigOperators

/-! ### Concrete Algorithm 1 sliding-window witness (`n = 8, m = 3`) -/

/-- Concrete 8-bit test sequence `10110100`. -/
def witnessSeq8 : BitSeq 8 :=
  ![true, false, true, true, false, true, false, false]

/-- Concrete 3-bit test pattern `101`. -/
def witnessPat3 : BitSeq 3 :=
  ![true, false, true]

/-- On `witnessSeq8` and `witnessPat3`, `patternFreq` equals `2` and Algorithm 1 outputs `1 / 3`. -/
theorem witness_alg1_concrete (hm : 3 ≤ 8) :
    patternFreq hm witnessPat3 witnessSeq8 = 2 ∧
      algorithm1PatternExtraction hm witnessSeq8 witnessPat3 = 1 / 3 := by
  have hfreq : patternFreq hm witnessPat3 witnessSeq8 = 2 := by
    rw [patternFreq_eq_card, Finset.card_filter, Fin.sum_univ_six]
    have hchk : ∀ i : Fin 6,
        (substring hm witnessSeq8 i = witnessPat3) ↔
          (i = 0 ∨ i = 3) := by
      intro i
      fin_cases i <;> simp [funext_iff, Fin.forall_fin_succ, witnessSeq8, witnessPat3]
    simp only [hchk]
    decide
  refine ⟨hfreq, ?_⟩
  rw [algorithm1PatternExtraction_eq_normalizedPatternFreq, normalizedPatternFreq_eq_div, hfreq]
  norm_num

/-! ### Concrete uniform-entropy evaluations for `m ∈ {8, 16, 32}` (Figure 5) -/

/-- Uniform pattern entropies at `m = 8, 16, 32` match the Figure 5 baseline `8, 16, 32` bits. -/
theorem witness_fig5_uniform_entropies :
    patternEntropy (uniformDist (BitSeq 8)) = 8 ∧
      patternEntropy (uniformDist (BitSeq 16)) = 16 ∧
      patternEntropy (uniformDist (BitSeq 32)) = 32 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using patternEntropy_uniform_bitSeq 8
  · simpa using patternEntropy_uniform_bitSeq 16
  · simpa using patternEntropy_uniform_bitSeq 32

/-- At the paper's dataset parameters `n = 2^12 = 4096` and `m = 32` (`main.tex:305, 315`), the
empirical pattern entropy of any single sequence is strictly below `12` bits (`4065 < 2^12`). -/
theorem witness_single_seq_entropy_lt_twelve {n m : ℕ} (hn : n = 4096) (hm : m = 32)
    (hle : m ≤ n) (S : BitSeq n) :
    patternEntropy (normalizedPatternFreq hle S) < 12 := by
  subst hn
  subst hm
  have hbound := empiricalPatternEntropy_le_log2_windows hle S
  have hlt : Real.logb 2 ((4096 - 32 + 1 : ℕ) : ℝ) < 12 := by
    have h1 : ((4096 - 32 + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by norm_num
    have hpos : (0 : ℝ) < ((4096 - 32 + 1 : ℕ) : ℝ) := by norm_num
    have hlog := Real.logb_lt_logb one_lt_two hpos h1
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  exact lt_of_le_of_lt hbound hlt

/-! ### Concrete 3-bit colliding keystream generator witness (`8` patterns) -/

/-- Binary encoding of `k : Fin 8` as a 3-bit sequence. -/
def bitSeqOfFin8 (k : Fin 8) : BitSeq 3 :=
  fun j ↦ decide ((k.val / 2 ^ j.val) % 2 = 1)

/-- Concrete colliding 3-bit keystream generator: keys `0` and `7` both map to `000`, while keys
`1, ..., 6` map bijectively onto the six intermediate 3-bit strings (omitting `111`). -/
def witnessKeystreamGen (k : Fin 8) (_ : Unit) : BitSeq 3 :=
  if k.val = 7 then bitSeqOfFin8 0 else bitSeqOfFin8 k

/-- Uniform key-nonce distribution over `Fin 8 × Unit`. -/
noncomputable def witnessKeyNoncePMF : PMF (Fin 8 × Unit) :=
  pmfUniform (Fin 8 × Unit)

/-- Output distribution of `witnessKeystreamGen` under `witnessKeyNoncePMF`. -/
noncomputable def witnessCipherPMF : PMF (BitSeq 3) :=
  keystreamDist witnessKeystreamGen witnessKeyNoncePMF

private lemma bitSeqOfFin8_bijective : Function.Bijective bitSeqOfFin8 := by
  have hinj : Function.Injective bitSeqOfFin8 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  exact (Fintype.bijective_iff_injective_and_card bitSeqOfFin8).mpr ⟨hinj, by decide⟩

private noncomputable def bitSeq3EquivFin8 : Fin 8 ≃ BitSeq 3 :=
  Equiv.ofBijective bitSeqOfFin8 bitSeqOfFin8_bijective

private lemma toReal_witnessCipherPMF_bitSeqOfFin8 (k : Fin 8) :
    (witnessCipherPMF (bitSeqOfFin8 k)).toReal =
      if k.val = 0 then (1 / 4 : ℝ) else if k.val = 7 then 0 else (1 / 8 : ℝ) := by
  rw [witnessCipherPMF, keystreamDist_eq_map, pmfMap_apply, tsum_fintype]
  have hcard : Fintype.card (Fin 8 × Unit) = 8 := by decide
  have hmass : ∀ x : Fin 8 × Unit, witnessKeyNoncePMF x = (8 : ENNReal)⁻¹ := by
    intro x
    simp [witnessKeyNoncePMF, pmfUniform_apply, hcard]
  simp_rw [hmass]
  rw [ENNReal.toReal_sum (fun x _ ↦ by
    split_ifs
    · exact ENNReal.inv_ne_top.mpr (by norm_num)
    · exact ENNReal.zero_ne_top)]
  have htoReal : ∀ x : Fin 8 × Unit,
      (if bitSeqOfFin8 k = witnessKeystreamGen x.1 x.2 then (8 : ENNReal)⁻¹ else 0).toReal =
        if bitSeqOfFin8 k = witnessKeystreamGen x.1 x.2 then (1 / 8 : ℝ) else 0 := by
    intro x
    split_ifs <;> norm_num
  simp_rw [htoReal]
  have hprod :
      (∑ x : Fin 8 × Unit,
        if bitSeqOfFin8 k = witnessKeystreamGen x.1 x.2 then (1 / 8 : ℝ) else 0) =
        ∑ j : Fin 8, if bitSeqOfFin8 k = witnessKeystreamGen j () then (1 / 8 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    simp
  rw [hprod]
  fin_cases k <;>
    simp [Fin.sum_univ_eight, witnessKeystreamGen, bitSeqOfFin8_bijective.injective.eq_iff]
  norm_num

/-- Joint non-vacuity and exact quantitative evaluation witness on `witnessCipherPMF` (`8`-element
domain `BitSeq 3`):
1. `L¹` deviation from `U_3` equals `1 / 4`.
2. Optimal Bayes distinguishing advantage equals `1 / 8` (strictly positive).
3. Base-2 pattern Shannon entropy equals `11 / 4 < 3`.
4. The Pinsker deviation-to-entropy gap bound holds strictly (`0 < (1/4)² / (2 ln 2) ≤ 1/4`). -/
theorem witness_nonuniform_keystream_sbc :
    pmfDeviation witnessCipherPMF (uniformBitSeqPMF 3) = 1 / 4 ∧
      distinguishingAdv witnessCipherPMF (uniformBitSeqPMF 3)
        (bayesDistinguisher witnessCipherPMF (uniformBitSeqPMF 3)) = 1 / 8 ∧
      patternEntropy (fun P ↦ (witnessCipherPMF P).toReal) = 11 / 4 ∧
      0 < pmfDeviation witnessCipherPMF (uniformBitSeqPMF 3) ^ 2 / (2 * Real.log 2) ∧
      pmfDeviation witnessCipherPMF (uniformBitSeqPMF 3) ^ 2 / (2 * Real.log 2) ≤
        3 - patternEntropy (fun P ↦ (witnessCipherPMF P).toReal) := by
  have hdev : pmfDeviation witnessCipherPMF (uniformBitSeqPMF 3) = 1 / 4 := by
    rw [pmfDeviation_eq_sum]
    rw [← Equiv.sum_comp bitSeq3EquivFin8]
    simp only [bitSeq3EquivFin8, Equiv.ofBijective_apply, toReal_witnessCipherPMF_bitSeqOfFin8,
      toReal_uniformBitSeqPMF_apply]
    rw [Fin.sum_univ_eight]
    norm_num
  have hadv :
      distinguishingAdv witnessCipherPMF (uniformBitSeqPMF 3)
        (bayesDistinguisher witnessCipherPMF (uniformBitSeqPMF 3)) = 1 / 8 := by
    rw [distinguishingAdv_bayesDistinguisher, hdev]
    norm_num
  have hent : patternEntropy (fun P ↦ (witnessCipherPMF P).toReal) = 11 / 4 := by
    rw [patternEntropy_eq_neg_sum]
    rw [← Equiv.sum_comp bitSeq3EquivFin8]
    simp only [bitSeq3EquivFin8, Equiv.ofBijective_apply, toReal_witnessCipherPMF_bitSeqOfFin8]
    rw [Fin.sum_univ_eight]
    have hlog4 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      have h : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
      rw [h, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      norm_num
    have hlog8 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
      have h : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
      rw [h, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      norm_num
    simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, OfNat.one_ne_ofNat,
      Fin.val_two, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    norm_num [hlog4, hlog8]
  have hpos :
      0 < pmfDeviation witnessCipherPMF (uniformBitSeqPMF 3) ^ 2 / (2 * Real.log 2) := by
    rw [hdev]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hpin := pinsker_deviation_sq_le_entropy_gap (m := 3) (isProbDist_pmf witnessCipherPMF)
  have hdev_eq :
      deviationMetric (fun P ↦ (witnessCipherPMF P).toReal) (uniformDist (BitSeq 3)) =
        pmfDeviation witnessCipherPMF (uniformBitSeqPMF 3) := by
    rw [pmfDeviation_eq_sum, deviationMetric_eq_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [uniformDist_bitSeq_apply, toReal_uniformBitSeqPMF_apply]
  rw [hdev_eq] at hpin
  exact ⟨hdev, hadv, hent, hpos, by simpa using hpin⟩

end Papers.arxiv_2604_16669

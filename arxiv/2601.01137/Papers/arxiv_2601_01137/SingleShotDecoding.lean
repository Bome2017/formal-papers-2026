module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Single-Shot and Few-Shot
   Decoding via Stabilizer Redundancy in Bivariate Bicycle Codes", arXiv:2601.01137 (v1),
   https://arxiv.org/abs/2601.01137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2601_01137.DistanceBounds
public import TauCeti.InformationTheory.Coding.Elementary.Basic

import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# One-Round Bounded-Distance Decoding and Repeated-Round Comparison

This module formalizes Section IV and Equation (10) of `arXiv:2601.01137v1`:
* Classical bounded-distance decoders of radius `t` and their constructive existence whenever
  `2 * t + 1 ≤ d`.
* CSS data bounded-distance decoders up to stabilizers of radii `tX, tZ` and their existence
  whenever `2 * tX + 1 ≤ C.xDist` and `2 * tZ + 1 ≤ C.zDist`.
* Theorem 4 (`thm:single-shot`): correctness and existence of the two-stage one-round decoder
  (syndrome cleaning followed by data decoding) under `wX ≤ tX`, `uZ ≤ t_S^Z`, `wZ ≤ tZ`,
  `uX ≤ t_S^X`.
* Theorem 5 (`thm:compare-repeated`): majority-vote correctness for the `R`-round temporal
  repetition baseline, repaired total-weight domination `u ≤ t_time ≤ t_S`, refutation of
  per-check domination on weight-`3` syndrome codewords (Section IV-B source divergence), and
  the coprime BB comparison bound `⌊(R - 1)/2⌋ ≤ t_S^{X/Z} ≤ ⌊deg g(z)/2⌋ = ⌊k/4⌋`.
* Equation (10): the ideal bounded-distance syndrome decoder failure probability
  `P_fail(q) = 1 - ∑_{i=0}^{t_S} \binom{N}{i} q^i (1 - q)^{N - i}`, tail-sum identity,
  `O(q^{t_S + 1})` upper bound, and small-`q` derivative `P_fail'(0) = N` at `t_S = 0`.

## Main declarations

* `Papers.arxiv_2601_01137.isBoundedDistanceDecoder_def`,
  `Papers.arxiv_2601_01137.exists_isBoundedDistanceDecoder`.
* `Papers.arxiv_2601_01137.isCSSDataDecoderX_def`,
  `Papers.arxiv_2601_01137.isCSSDataDecoderZ_def`,
  `Papers.arxiv_2601_01137.exists_isCSSDataDecoderX`,
  `Papers.arxiv_2601_01137.exists_isCSSDataDecoderZ`.
* `Papers.arxiv_2601_01137.oneRound_correct_Z_sector`,
  `Papers.arxiv_2601_01137.oneRound_correct_X_sector`,
  `Papers.arxiv_2601_01137.oneRound_correct`,
  `Papers.arxiv_2601_01137.oneRound_correct_of_syndromeCode_eq`,
  `Papers.arxiv_2601_01137.exists_oneRound_decoders_correct` (Theorem 4, `thm:single-shot`).
* `Papers.arxiv_2601_01137.temporalRepetitionRadius_def`,
  `Papers.arxiv_2601_01137.temporalRepetitionRadius_eq_repetitionCode_radius`,
  `Papers.arxiv_2601_01137.majorityVoteBit_correct`,
  `Papers.arxiv_2601_01137.temporalMajorityVote_correct`,
  `Papers.arxiv_2601_01137.oneRound_dominates_repeated`,
  `Papers.arxiv_2601_01137.not_oneRound_dominates_perCheck_of_weight_three`,
  `Papers.arxiv_2601_01137.CoprimeBBCode.repeated_comparison_condition`
  (Theorem 5, `thm:compare-repeated`).
* `Papers.arxiv_2601_01137.idealDecoderFailProb_def`,
  `Papers.arxiv_2601_01137.idealDecoderFailProb_zero_radius`,
  `Papers.arxiv_2601_01137.idealDecoderFailProb_eq_zero_of_le`,
  `Papers.arxiv_2601_01137.idealDecoderFailProb_nonneg_and_le_one`,
  `Papers.arxiv_2601_01137.idealDecoderFailProb_eq_tail_sum`,
  `Papers.arxiv_2601_01137.idealDecoderFailProb_le_mul_pow`,
  `Papers.arxiv_2601_01137.idealDecoderFailProb_zero_radius_hasDerivAt` (Equation (10)).

## Source correspondence

* Section IV (`Single-Shot_Decoding_from_Stabilizer_Redundancy_in_Bivariate_Bicycle_Codes5.tex`,
  lines 412–571) and Section V-A (lines 661–665).
* Target preprint: `arXiv:2601.01137v1`.

## Formalization notes

See `Papers/arxiv_2601_01137/README.md` (`## Formalization Notes`) for full details and
counterexamples:
* Sector pairing in Theorem 4 (`oneRound_correct`): `C.xSyndrome eX ∈ C_S^Z` (`uZ ≤ t_S^Z`) and
  `C.zSyndrome eZ ∈ C_S^X` (`uX ≤ t_S^X`).
* `oneRound_correct_of_syndromeCode_eq` requires `syndromeCodeZ C RZ = syndromeCodeX C RX`.
* Theorem 5's prose claim that one-round decoding dominates `R`-round per-check majority voting
  (`≤ t_time` errors per check per round) fails whenever `C_S` contains a weight-`3` codeword
  (`not_oneRound_dominates_perCheck_of_weight_three`); the valid statement is total syndrome error
  weight domination `hammingNorm ν ≤ temporalRepetitionRadius R ≤ tS`
  (`oneRound_dominates_repeated`).
-/

public section

namespace Papers.arxiv_2601_01137

open QuantumCoding TauCeti

/-! ### Classical Bounded-Distance Decoders -/

/-- Defining characterization of `IsBoundedDistanceDecoder`. -/
theorem isBoundedDistanceDecoder_def {m : ℕ} (D : LinearCode (ZMod 2) (Fin m)) (t : ℕ)
    (dec : (Fin m → ZMod 2) → (Fin m → ZMod 2)) :
    IsBoundedDistanceDecoder D t dec ↔
      ∀ c ∈ D, ∀ e : Fin m → ZMod 2, hammingNorm e ≤ t → dec (c + e) = c :=
  Iff.rfl

/-- Constructive existence of an ideal bounded-distance decoder of radius `t` for any linear code
`D` satisfying `2 * t + 1 ≤ D.hammingMinDist`. -/
theorem exists_isBoundedDistanceDecoder {m : ℕ} (D : LinearCode (ZMod 2) (Fin m)) {t : ℕ}
    (hd : 2 * t + 1 ≤ (D : Set (Fin m → ZMod 2)).hammingMinDist) :
    ∃ dec : (Fin m → ZMod 2) → (Fin m → ZMod 2), IsBoundedDistanceDecoder D t dec := by
  classical
  let P : (Fin m → ZMod 2) → Prop := fun y ↦ ∃ c ∈ D, y ∈ hammingBall c t
  let dec : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun y ↦
    if h : P y then Classical.choose h else 0
  refine ⟨dec, fun c hc e he ↦ ?_⟩
  have hmem : P (c + e) := by
    refine ⟨c, hc, mem_hammingBall.mpr ?_⟩
    rw [hammingDist_eq_hammingNorm_sub]
    have hsub : c - (c + e) = -e := by ring
    rw [hsub, hammingNorm_neg]
    exact he
  dsimp only [dec]
  split_ifs
  obtain ⟨hc_choose, hball_choose⟩ := Classical.choose_spec hmem
  exact eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist
    hd hc_choose hc hball_choose (mem_hammingBall.mpr (by
      rw [hammingDist_eq_hammingNorm_sub]
      have hsub : c - (c + e) = -e := by ring
      rw [hsub, hammingNorm_neg]
      exact he))

/-! ### CSS Data Bounded-Distance Decoders -/

/-- Defining characterization of `IsCSSDataDecoderX`. -/
theorem isCSSDataDecoderX_def {mX mZ n : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ)) (tX : ℕ)
    (decX : (Fin mZ → ZMod 2) → (Fin n → ZMod 2)) :
    IsCSSDataDecoderX C tX decX ↔
      ∀ eX : Fin n → ZMod 2, hammingNorm eX ≤ tX →
        decX (C.xSyndrome eX) - eX ∈ C.xStabilizerCode :=
  Iff.rfl

/-- Defining characterization of `IsCSSDataDecoderZ`. -/
theorem isCSSDataDecoderZ_def {mX mZ n : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ)) (tZ : ℕ)
    (decZ : (Fin mX → ZMod 2) → (Fin n → ZMod 2)) :
    IsCSSDataDecoderZ C tZ decZ ↔
      ∀ eZ : Fin n → ZMod 2, hammingNorm eZ ≤ tZ →
        decZ (C.zSyndrome eZ) - eZ ∈ C.zStabilizerCode :=
  Iff.rfl

private lemma mem_xStabilizerCode_of_mem_xNormalizerCode_of_lt_xDist {mX mZ n : ℕ}
    {C : CSSCode (Fin n) (Fin mX) (Fin mZ)} {v : Fin n → ZMod 2}
    (hv : v ∈ C.xNormalizerCode) (hlt : hammingNorm v < C.xDist) :
    v ∈ C.xStabilizerCode := by
  have hpos : 0 < C.xDist := by omega
  have hne_top : C.xDistENat ≠ ⊤ := fun htop ↦ by
    rw [C.xDist_def, htop] at hpos
    simp at hpos
  by_contra hnot
  have hle := C.xDistENat_le_hammingNorm hv hnot
  rw [C.xDistENat_eq_coe_xDist hne_top] at hle
  exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

private lemma mem_zStabilizerCode_of_mem_zNormalizerCode_of_lt_zDist {mX mZ n : ℕ}
    {C : CSSCode (Fin n) (Fin mX) (Fin mZ)} {v : Fin n → ZMod 2}
    (hv : v ∈ C.zNormalizerCode) (hlt : hammingNorm v < C.zDist) :
    v ∈ C.zStabilizerCode := by
  have hpos : 0 < C.zDist := by omega
  have hne_top : C.zDistENat ≠ ⊤ := fun htop ↦ by
    rw [C.zDist_def, htop] at hpos
    simp at hpos
  by_contra hnot
  have hle := C.zDistENat_le_hammingNorm hv hnot
  rw [C.zDistENat_eq_coe_zDist hne_top] at hle
  exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

/-- Constructive existence of an ideal X-sector data bounded-distance decoder of radius `tX`
whenever `2 * tX + 1 ≤ C.xDist`. -/
theorem exists_isCSSDataDecoderX {mX mZ n : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ)) {tX : ℕ}
    (hdX : 2 * tX + 1 ≤ C.xDist) :
    ∃ decX : (Fin mZ → ZMod 2) → (Fin n → ZMod 2), IsCSSDataDecoderX C tX decX := by
  classical
  let P : (Fin mZ → ZMod 2) → Prop := fun s ↦
    ∃ e : Fin n → ZMod 2, hammingNorm e ≤ tX ∧ C.xSyndrome e = s
  let decX : (Fin mZ → ZMod 2) → (Fin n → ZMod 2) := fun s ↦
    if h : P s then Classical.choose h else 0
  refine ⟨decX, fun eX heX ↦ ?_⟩
  have hmem : P (C.xSyndrome eX) := ⟨eX, heX, rfl⟩
  dsimp only [decX]
  split_ifs
  obtain ⟨he_wt, he_syn⟩ := Classical.choose_spec hmem
  have hker : Classical.choose hmem - eX ∈ C.xNormalizerCode := by
    rw [C.mem_xNormalizerCode_iff_xSyndrome, C.xSyndrome_def, Matrix.mulVec_sub,
      ← C.xSyndrome_def, ← C.xSyndrome_def, he_syn, sub_self]
  have hwt_lt : hammingNorm (Classical.choose hmem - eX) < C.xDist := by
    rw [← hammingDist_eq_hammingNorm_sub]
    have htri := hammingDist_triangle (Classical.choose hmem) 0 eX
    rw [hammingDist_zero_right, hammingDist_zero_left] at htri
    omega
  exact mem_xStabilizerCode_of_mem_xNormalizerCode_of_lt_xDist hker hwt_lt

/-- Constructive existence of an ideal Z-sector data bounded-distance decoder of radius `tZ`
whenever `2 * tZ + 1 ≤ C.zDist`. -/
theorem exists_isCSSDataDecoderZ {mX mZ n : ℕ} (C : CSSCode (Fin n) (Fin mX) (Fin mZ)) {tZ : ℕ}
    (hdZ : 2 * tZ + 1 ≤ C.zDist) :
    ∃ decZ : (Fin mX → ZMod 2) → (Fin n → ZMod 2), IsCSSDataDecoderZ C tZ decZ := by
  classical
  let P : (Fin mX → ZMod 2) → Prop := fun s ↦
    ∃ e : Fin n → ZMod 2, hammingNorm e ≤ tZ ∧ C.zSyndrome e = s
  let decZ : (Fin mX → ZMod 2) → (Fin n → ZMod 2) := fun s ↦
    if h : P s then Classical.choose h else 0
  refine ⟨decZ, fun eZ heZ ↦ ?_⟩
  have hmem : P (C.zSyndrome eZ) := ⟨eZ, heZ, rfl⟩
  dsimp only [decZ]
  split_ifs
  obtain ⟨he_wt, he_syn⟩ := Classical.choose_spec hmem
  have hker : Classical.choose hmem - eZ ∈ C.zNormalizerCode := by
    rw [C.mem_zNormalizerCode_iff_zSyndrome, C.zSyndrome_def, Matrix.mulVec_sub,
      ← C.zSyndrome_def, ← C.zSyndrome_def, he_syn, sub_self]
  have hwt_lt : hammingNorm (Classical.choose hmem - eZ) < C.zDist := by
    rw [← hammingDist_eq_hammingNorm_sub]
    have htri := hammingDist_triangle (Classical.choose hmem) 0 eZ
    rw [hammingDist_zero_right, hammingDist_zero_left] at htri
    omega
  exact mem_zStabilizerCode_of_mem_zNormalizerCode_of_lt_zDist hker hwt_lt

/-! ### Theorem 4 (`thm:single-shot`): One-Round Correctness Condition -/

/-- **Theorem 4 (Z-error / X-syndrome sector, `thm:single-shot`)**: if `decSynX` is a
bounded-distance decoder of radius `tSX` for `syndromeCodeX C RX`, `decDataZ` is a bounded-distance
data decoder of radius `tZ` up to Z-stabilizers, `hammingNorm eZ ≤ tZ`, and `hammingNorm νX ≤ tSX`,
then on the noisy X-syndrome `sX' = C.zSyndrome eZ + νX`, the two-stage decoder
`decDataZ (decSynX sX')` recovers `eZ` up to Z-stabilizers. -/
theorem oneRound_correct_Z_sector {mX mZ n rX : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.hX RX)
    {tZ tSX : ℕ}
    {decSynX : (Fin mX → ZMod 2) → (Fin mX → ZMod 2)}
    (hSynX : IsBoundedDistanceDecoder (syndromeCodeX C RX) tSX decSynX)
    {decDataZ : (Fin mX → ZMod 2) → (Fin n → ZMod 2)}
    (hDataZ : IsCSSDataDecoderZ C tZ decDataZ)
    {eZ : Fin n → ZMod 2} {νX : Fin mX → ZMod 2}
    (heZ : hammingNorm eZ ≤ tZ) (hνX : hammingNorm νX ≤ tSX) :
    decDataZ (decSynX (C.zSyndrome eZ + νX)) - eZ ∈ C.zStabilizerCode := by
  have hsX_mem : C.zSyndrome eZ ∈ syndromeCodeX C RX := zSyndrome_mem_syndromeCodeX hRX eZ
  have hclean : decSynX (C.zSyndrome eZ + νX) = C.zSyndrome eZ :=
    hSynX (C.zSyndrome eZ) hsX_mem νX hνX
  rw [hclean]
  exact hDataZ eZ heZ

/-- **Theorem 4 (X-error / Z-syndrome sector, `thm:single-shot`)**: if `decSynZ` is a
bounded-distance decoder of radius `tSZ` for `syndromeCodeZ C RZ`, `decDataX` is a bounded-distance
data decoder of radius `tX` up to X-stabilizers, `hammingNorm eX ≤ tX`, and `hammingNorm νZ ≤ tSZ`,
then on the noisy Z-syndrome `sZ' = C.xSyndrome eX + νZ`, the two-stage decoder
`decDataX (decSynZ sZ')` recovers `eX` up to X-stabilizers. -/
theorem oneRound_correct_X_sector {mX mZ n rZ : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.hZ RZ)
    {tX tSZ : ℕ}
    {decSynZ : (Fin mZ → ZMod 2) → (Fin mZ → ZMod 2)}
    (hSynZ : IsBoundedDistanceDecoder (syndromeCodeZ C RZ) tSZ decSynZ)
    {decDataX : (Fin mZ → ZMod 2) → (Fin n → ZMod 2)}
    (hDataX : IsCSSDataDecoderX C tX decDataX)
    {eX : Fin n → ZMod 2} {νZ : Fin mZ → ZMod 2}
    (heX : hammingNorm eX ≤ tX) (hνZ : hammingNorm νZ ≤ tSZ) :
    decDataX (decSynZ (C.xSyndrome eX + νZ)) - eX ∈ C.xStabilizerCode := by
  have hsZ_mem : C.xSyndrome eX ∈ syndromeCodeZ C RZ := xSyndrome_mem_syndromeCodeZ hRZ eX
  have hclean : decSynZ (C.xSyndrome eX + νZ) = C.xSyndrome eX :=
    hSynZ (C.xSyndrome eX) hsZ_mem νZ hνZ
  rw [hclean]
  exact hDataX eX heX

/-- **Theorem 4 (Combined CSS one-round correctness condition, `thm:single-shot`)**: under
`hammingNorm eX ≤ tX`, `hammingNorm νZ ≤ tSZ`, `hammingNorm eZ ≤ tZ`, and
`hammingNorm νX ≤ tSX`, the one-round two-stage decoder recovers both the X-error and Z-error
patterns up to stabilizers. -/
theorem oneRound_correct {mX mZ n rX rZ : ℕ} {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.hX RX)
    {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.hZ RZ)
    {tX tZ tSX tSZ : ℕ}
    {decSynX : (Fin mX → ZMod 2) → (Fin mX → ZMod 2)}
    (hSynX : IsBoundedDistanceDecoder (syndromeCodeX C RX) tSX decSynX)
    {decSynZ : (Fin mZ → ZMod 2) → (Fin mZ → ZMod 2)}
    (hSynZ : IsBoundedDistanceDecoder (syndromeCodeZ C RZ) tSZ decSynZ)
    {decDataX : (Fin mZ → ZMod 2) → (Fin n → ZMod 2)}
    (hDataX : IsCSSDataDecoderX C tX decDataX)
    {decDataZ : (Fin mX → ZMod 2) → (Fin n → ZMod 2)}
    (hDataZ : IsCSSDataDecoderZ C tZ decDataZ)
    {eX eZ : Fin n → ZMod 2} {νX : Fin mX → ZMod 2} {νZ : Fin mZ → ZMod 2}
    (heX : hammingNorm eX ≤ tX) (hνZ : hammingNorm νZ ≤ tSZ)
    (heZ : hammingNorm eZ ≤ tZ) (hνX : hammingNorm νX ≤ tSX) :
    decDataX (decSynZ (C.xSyndrome eX + νZ)) - eX ∈ C.xStabilizerCode ∧
      decDataZ (decSynX (C.zSyndrome eZ + νX)) - eZ ∈ C.zStabilizerCode :=
  ⟨oneRound_correct_X_sector hRZ hSynZ hDataX heX hνZ,
    oneRound_correct_Z_sector hRX hSynX hDataZ heZ hνX⟩

/-- Corollary when `mX = mZ` and `syndromeCodeZ C RZ = syndromeCodeX C RX` (as in
self-reciprocal coprime BB codes): a single bounded-distance syndrome decoder of radius `tS` for
`syndromeCodeX C RX` cleans both `sZ' = C.xSyndrome eX + νZ` and `sX' = C.zSyndrome eZ + νX`
whenever `hammingNorm νZ ≤ tS` and `hammingNorm νX ≤ tS`. -/
theorem oneRound_correct_of_syndromeCode_eq {m n rX rZ : ℕ} {C : CSSCode (Fin n) (Fin m) (Fin m)}
    {RX : Matrix (Fin rX) (Fin m) (ZMod 2)}
    {RZ : Matrix (Fin rZ) (Fin m) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.hZ RZ)
    (hcode_eq : syndromeCodeZ C RZ = syndromeCodeX C RX)
    {tX tS : ℕ}
    {decSyn : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hSyn : IsBoundedDistanceDecoder (syndromeCodeX C RX) tS decSyn)
    {decDataX : (Fin m → ZMod 2) → (Fin n → ZMod 2)}
    (hDataX : IsCSSDataDecoderX C tX decDataX)
    {eX : Fin n → ZMod 2} {νZ : Fin m → ZMod 2}
    (heX : hammingNorm eX ≤ tX) (hνZ : hammingNorm νZ ≤ tS) :
    decDataX (decSyn (C.xSyndrome eX + νZ)) - eX ∈ C.xStabilizerCode := by
  have hSynZ : IsBoundedDistanceDecoder (syndromeCodeZ C RZ) tS decSyn := by
    rwa [hcode_eq]
  exact oneRound_correct_X_sector hRZ hSynZ hDataX heX hνZ

/-- **Theorem 4 (Existence of one-round decoders, `thm:single-shot`)**: whenever `1 ≤ C.xDist`,
`1 ≤ C.zDist`, `1 ≤ syndromeDistanceX C RX`, and `1 ≤ syndromeDistanceZ C RZ`, there exist
syndrome and data decoders correcting all X-errors of weight `≤ ⌊(dX - 1)/2⌋`, Z-syndrome noise
of weight `≤ t_S^Z`, Z-errors of weight `≤ ⌊(dZ - 1)/2⌋`, and X-syndrome noise of weight
`≤ t_S^X`. -/
theorem exists_oneRound_decoders_correct {mX mZ n rX rZ : ℕ}
    {C : CSSCode (Fin n) (Fin mX) (Fin mZ)}
    {RX : Matrix (Fin rX) (Fin mX) (ZMod 2)} (hRX : IsLeftNullspaceBasis C.hX RX)
    {RZ : Matrix (Fin rZ) (Fin mZ) (ZMod 2)} (hRZ : IsLeftNullspaceBasis C.hZ RZ)
    (hdX : 1 ≤ C.xDist) (hdZ : 1 ≤ C.zDist)
    (hdSX : 1 ≤ syndromeDistanceX C RX) (hdSZ : 1 ≤ syndromeDistanceZ C RZ) :
    ∃ (decSynX : (Fin mX → ZMod 2) → (Fin mX → ZMod 2))
      (decSynZ : (Fin mZ → ZMod 2) → (Fin mZ → ZMod 2))
      (decDataX : (Fin mZ → ZMod 2) → (Fin n → ZMod 2))
      (decDataZ : (Fin mX → ZMod 2) → (Fin n → ZMod 2)),
      ∀ (eX eZ : Fin n → ZMod 2) (νX : Fin mX → ZMod 2) (νZ : Fin mZ → ZMod 2),
        hammingNorm eX ≤ (C.xDist - 1) / 2 →
        hammingNorm νZ ≤ oneRoundRadiusZ C RZ →
        hammingNorm eZ ≤ (C.zDist - 1) / 2 →
        hammingNorm νX ≤ oneRoundRadiusX C RX →
        decDataX (decSynZ (C.xSyndrome eX + νZ)) - eX ∈ C.xStabilizerCode ∧
          decDataZ (decSynX (C.zSyndrome eZ + νX)) - eZ ∈ C.zStabilizerCode := by
  have hSX_pack : 2 * oneRoundRadiusX C RX + 1 ≤ syndromeDistanceX C RX :=
    two_mul_oneRoundRadiusX_add_one_le C RX hdSX
  have hSZ_pack : 2 * oneRoundRadiusZ C RZ + 1 ≤ syndromeDistanceZ C RZ :=
    two_mul_oneRoundRadiusZ_add_one_le C RZ hdSZ
  rw [syndromeDistanceX_def] at hSX_pack
  rw [syndromeDistanceZ_def] at hSZ_pack
  obtain ⟨decSynX, hSynX⟩ := exists_isBoundedDistanceDecoder (syndromeCodeX C RX) hSX_pack
  obtain ⟨decSynZ, hSynZ⟩ := exists_isBoundedDistanceDecoder (syndromeCodeZ C RZ) hSZ_pack
  obtain ⟨decDataX, hDataX⟩ := exists_isCSSDataDecoderX C (tX := (C.xDist - 1) / 2) (by omega)
  obtain ⟨decDataZ, hDataZ⟩ := exists_isCSSDataDecoderZ C (tZ := (C.zDist - 1) / 2) (by omega)
  exact ⟨decSynX, decSynZ, decDataX, decDataZ, fun eX eZ νX νZ heX hνZ heZ hνX ↦
    oneRound_correct hRX hRZ hSynX hSynZ hDataX hDataZ heX hνZ heZ hνX⟩

/-! ### Theorem 5 (`thm:compare-repeated`): Comparison with Repeated-Round Decoding -/

/-- Defining equation for `temporalRepetitionRadius`. -/
theorem temporalRepetitionRadius_def (R : ℕ) :
    temporalRepetitionRadius R = (R - 1) / 2 := rfl

/-- For `1 ≤ R`, `temporalRepetitionRadius R` equals the bounded-distance radius
`⌊(d - 1)/2⌋` of the binary length-`R` repetition code `repetitionCode (ZMod 2) (Fin R)`. -/
theorem temporalRepetitionRadius_eq_repetitionCode_radius {R : ℕ} (hR : 1 ≤ R) :
    temporalRepetitionRadius R =
      ((repetitionCode (ZMod 2) (Fin R) : Set (Fin R → ZMod 2)).hammingMinDist - 1) / 2 := by
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp hR
  rw [temporalRepetitionRadius_def, TauCeti.hammingMinDist_repetitionCode, Fintype.card_fin]

/-- Single-check majority-vote correctness: for `1 ≤ R`, if at most `⌊(R - 1)/2⌋` out of `R`
measurement rounds experience a bit flip, `majorityVoteBit` recovers the true syndrome bit `b`. -/
theorem majorityVoteBit_correct {R : ℕ} (hR : 1 ≤ R) (b : ZMod 2) (e : Fin R → ZMod 2)
    (he : hammingNorm e ≤ temporalRepetitionRadius R) :
    majorityVoteBit (fun r ↦ b + e r) = b := by
  rw [temporalRepetitionRadius_def] at he
  have h2w : 2 * hammingNorm e ≤ R - 1 := by omega
  have hnorm_eq : hammingNorm e = (Finset.univ.filter fun r : Fin R ↦ e r ≠ 0).card := rfl
  have hbit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    rcases x with ⟨_ | _ | k, hk⟩
    · left; rfl
    · right; rfl
    · change k + 2 < 2 at hk; omega
  rcases hbit b with rfl | rfl
  · have hfilt : (Finset.univ.filter fun r : Fin R ↦ (0 : ZMod 2) + e r = 1) =
        Finset.univ.filter fun r : Fin R ↦ e r ≠ 0 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
      rcases hbit (e r) with hx | hx <;> simp [hx]
    rw [majorityVoteBit_def, hfilt, ← hnorm_eq]
    split_ifs
    · omega
    · rfl
  · have hfilt : (Finset.univ.filter fun r : Fin R ↦ (1 : ZMod 2) + e r = 1) =
        Finset.univ.filter fun r : Fin R ↦ ¬ (e r ≠ 0) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rcases hbit (e r) with hx | hx <;> simp [hx]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin R))) (p := fun r ↦ e r ≠ 0)
    rw [Finset.card_univ, Fintype.card_fin, ← hnorm_eq] at hpart
    rw [majorityVoteBit_def, hfilt]
    split_ifs
    · rfl
    · omega

/-- Multi-check `R`-round temporal majority-vote correctness: if each check `i` has at most
`⌊(R - 1)/2⌋` measurement errors across `R` rounds (`1 ≤ R`), then `temporalMajorityVote` recovers
the noiseless syndrome vector `s`. -/
theorem temporalMajorityVote_correct {m R : ℕ} (hR : 1 ≤ R)
    (s : Fin m → ZMod 2) (E : Fin m → Fin R → ZMod 2)
    (hE : ∀ i, hammingNorm (E i) ≤ temporalRepetitionRadius R) :
    temporalMajorityVote (fun i r ↦ s i + E i r) = s := by
  ext i
  exact majorityVoteBit_correct hR (s i) (E i) (hE i)

/-- **Theorem 5 (Part 1, `thm:compare-repeated`)**: if `t_time = ⌊(R - 1)/2⌋ ≤ tS`, then every
syndrome error pattern `ν` corrected by the per-check `R`-round repetition baseline
(`hammingNorm ν ≤ t_time`) has weight at most `tS` and is therefore corrected by a radius-`tS`
one-round syndrome decoder. -/
theorem oneRound_dominates_repeated {m R tS : ℕ}
    {D : LinearCode (ZMod 2) (Fin m)}
    {decSyn : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hSyn : IsBoundedDistanceDecoder D tS decSyn)
    (hrad : temporalRepetitionRadius R ≤ tS)
    {s ν : Fin m → ZMod 2} (hs : s ∈ D)
    (hν : hammingNorm ν ≤ temporalRepetitionRadius R) :
    decSyn (s + ν) = s :=
  hSyn s hs ν (hν.trans hrad)

/-- **Section IV-B Theorem 5 disproof**: for any classical syndrome code `D` containing a codeword
`c` of Hamming weight `3` (such as Code 1 or Code 2 in Section V, which have `d_S = 3` and
`t_S = 1`), there exists a weight-`2` syndrome error pattern `ν` whose round-`0` embedding into
`R = 3` rounds has per-check weight `≤ 1 = t_time(3)` and is decoded to `0` by
`temporalMajorityVote`, yet every radius-`1` bounded-distance decoder `decSyn` for `D` misdecodes
`0 + ν` to `c ≠ 0`. -/
theorem not_oneRound_dominates_perCheck_of_weight_three {m : ℕ}
    (D : LinearCode (ZMod 2) (Fin m)) {c : Fin m → ZMod 2}
    (hc : c ∈ D) (hc_wt : hammingNorm c = 3) :
    ∃ ν : Fin m → ZMod 2, hammingNorm ν = 2 ∧
      (∀ i, hammingNorm (fun r : Fin 3 ↦ if r.val = 0 then ν i else 0) ≤
        temporalRepetitionRadius 3) ∧
      temporalMajorityVote (fun i (r : Fin 3) ↦
        (0 : Fin m → ZMod 2) i + (if r.val = 0 then ν i else 0)) = 0 ∧
      ∀ decSyn : (Fin m → ZMod 2) → (Fin m → ZMod 2),
        IsBoundedDistanceDecoder D 1 decSyn → decSyn (0 + ν) ≠ 0 := by
  have hc_pos : 0 < (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).card := by
    change 0 < hammingNorm c
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hc_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
  let e₁ : Fin m → ZMod 2 := Pi.single i₀ 1
  have he₁_filt : (Finset.univ.filter fun i : Fin m ↦ e₁ i ≠ 0) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e₁]
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  have he₁_wt : hammingNorm e₁ = 1 := by
    change (Finset.univ.filter fun i : Fin m ↦ e₁ i ≠ 0).card = 1
    rw [he₁_filt, Finset.card_singleton]
  have hinter_filt : (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0 ∧ e₁ i ≠ 0) = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e₁]
    by_cases h : i = i₀
    · subst h; simp [hi₀]
    · simp [h]
  have hsum_wt := TauCeti.hammingNorm_add_add_two_mul_card_support_inter c e₁
  rw [hinter_filt, Finset.card_singleton, hc_wt, he₁_wt] at hsum_wt
  have hν_wt : hammingNorm (c + e₁) = 2 := by omega
  have hE_wt : ∀ i : Fin m,
      hammingNorm (fun r : Fin 3 ↦ if r.val = 0 then (c + e₁) i else 0) ≤
        temporalRepetitionRadius 3 := by
    intro i
    have hsub : (Finset.univ.filter fun r : Fin 3 ↦
        (if r.val = 0 then (c + e₁) i else 0) ≠ 0) ⊆ {0} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_singleton]
      by_cases hr0 : r.val = 0
      · exact Fin.ext hr0
      · simp [hr0] at hr
    have hcard : (Finset.univ.filter fun r : Fin 3 ↦
        (if r.val = 0 then (c + e₁) i else 0) ≠ 0).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    change (Finset.univ.filter fun r : Fin 3 ↦ (if r.val = 0 then (c + e₁) i else 0) ≠ 0).card ≤
      (3 - 1) / 2
    omega
  refine ⟨c + e₁, hν_wt, hE_wt,
    temporalMajorityVote_correct (by decide : 1 ≤ 3) 0
      (fun i (r : Fin 3) ↦ if r.val = 0 then (c + e₁) i else 0) hE_wt,
    fun decSyn hSyn h0 ↦ ?_⟩
  have hdec : decSyn (0 + (c + e₁)) = c := by
    rw [zero_add]
    exact hSyn c hc e₁ (by omega)
  rw [hdec] at h0
  rw [h0, hammingNorm_zero] at hc_wt
  omega

/-- **Theorem 5 (Part 2, `eq:bb-repeated-condition`)**: for every coprime BB code, matching an
`R`-round repetition baseline (`temporalRepetitionRadius R ≤ t_S^{X/Z}`) implies
`(R - 1) / 2 ≤ t_S^{X/Z} ≤ ⌊deg g(z)/2⌋ = ⌊k/4⌋`. -/
theorem CoprimeBBCode.repeated_comparison_condition {ℓ m R : ℕ} (C : CoprimeBBCode ℓ m)
    {rX rZ : ℕ} {RX : Matrix (Fin rX) (Fin C.N) (ZMod 2)}
    (hRX : IsLeftNullspaceBasis C.toCSSCode.hX RX)
    {RZ : Matrix (Fin rZ) (Fin C.N) (ZMod 2)}
    (hRZ : IsLeftNullspaceBasis C.toCSSCode.hZ RZ)
    (hrepX : temporalRepetitionRadius R ≤ oneRoundRadiusX C.toCSSCode RX)
    (hrepZ : temporalRepetitionRadius R ≤ oneRoundRadiusZ C.toCSSCode RZ) :
    ((R - 1) / 2 ≤ oneRoundRadiusX C.toCSSCode RX ∧
      oneRoundRadiusX C.toCSSCode RX ≤ C.g.natDegree / 2 ∧
      oneRoundRadiusX C.toCSSCode RX ≤ C.toCSSCode.logicalDim / 4) ∧
    ((R - 1) / 2 ≤ oneRoundRadiusZ C.toCSSCode RZ ∧
      oneRoundRadiusZ C.toCSSCode RZ ≤ C.g.natDegree / 2 ∧
      oneRoundRadiusZ C.toCSSCode RZ ≤ C.toCSSCode.logicalDim / 4) := by
  obtain ⟨hX1, hZ1, hX2, hZ2⟩ := C.singleton_bound_oneRoundRadius hRX hRZ
  rw [temporalRepetitionRadius_def] at hrepX hrepZ
  exact ⟨⟨hrepX, hX1, hX2⟩, ⟨hrepZ, hZ1, hZ2⟩⟩

/-! ### Equation (10): Ideal Bounded-Distance Syndrome Decoder Failure Probability -/

/-- Defining equation for `idealDecoderFailProb`. -/
theorem idealDecoderFailProb_def (N tS : ℕ) (q : ℝ) :
    idealDecoderFailProb N tS q =
      1 - ∑ i ∈ Finset.range (tS + 1), (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) := rfl

private lemma binom_sum_eq_one (N : ℕ) (q : ℝ) :
    ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) = 1 := by
  have hp := add_pow q (1 - q) N
  rw [add_sub_cancel, one_pow] at hp
  conv_rhs => rw [hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Baseline case `tS = 0` (`d_S = 2`): `P_fail(q) = 1 - (1 - q)^N`, scaling linearly as `N q`
for small `q`. -/
theorem idealDecoderFailProb_zero_radius (N : ℕ) (q : ℝ) :
    idealDecoderFailProb N 0 q = 1 - (1 - q) ^ N := by
  simp [idealDecoderFailProb_def]

/-- When `N ≤ tS`, all `N + 1` binomial terms are summed so `P_fail(q) = 0`. -/
theorem idealDecoderFailProb_eq_zero_of_le {N tS : ℕ} (h : N ≤ tS) (q : ℝ) :
    idealDecoderFailProb N tS q = 0 := by
  rw [idealDecoderFailProb_def]
  have hsplit : Finset.range (tS + 1) = Finset.range (N + 1) ∪ Finset.Ico (N + 1) (tS + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ico] at hx2
    omega)]
  have htail : ∑ i ∈ Finset.Ico (N + 1) (tS + 1),
      (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [binom_sum_eq_one, htail, add_zero, sub_self]

/-- For every `q ∈ [0, 1]` and every `N, tS : ℕ`, `0 ≤ idealDecoderFailProb N tS q ≤ 1`. -/
theorem idealDecoderFailProb_nonneg_and_le_one (N tS : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ idealDecoderFailProb N tS q ∧ idealDecoderFailProb N tS q ≤ 1 := by
  rw [idealDecoderFailProb_def]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hterm_nonneg : ∀ i ∈ Finset.range (tS + 1),
      0 ≤ (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) := fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg h1q _)
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (tS + 1),
      (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) :=
    Finset.sum_nonneg hterm_nonneg
  have hsum_le_one : ∑ i ∈ Finset.range (tS + 1),
      (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) ≤ 1 := by
    by_cases hle : N ≤ tS
    · have h0 := idealDecoderFailProb_eq_zero_of_le hle q
      rw [idealDecoderFailProb_def, sub_eq_zero] at h0
      exact h0.symm.le
    · have hsub : Finset.range (tS + 1) ⊆ Finset.range (N + 1) :=
        Finset.range_mono (by omega)
      have hle_full :
          ∑ i ∈ Finset.range (tS + 1), (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) ≤
            ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg h1q _)
      rwa [binom_sum_eq_one] at hle_full
  exact ⟨sub_nonneg.mpr hsum_le_one, sub_le_self 1 hsum_nonneg⟩

/-- Tail-sum form of Equation (10): for `tS ≤ N`,
`P_fail(q) = ∑_{i = tS + 1}^{N} \binom{N}{i} q^i (1 - q)^{N - i}`. -/
theorem idealDecoderFailProb_eq_tail_sum {N tS : ℕ} (h : tS ≤ N) (q : ℝ) :
    idealDecoderFailProb N tS q =
      ∑ i ∈ Finset.Ico (tS + 1) (N + 1), (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i) := by
  rw [idealDecoderFailProb_def]
  have hsplit : Finset.range (N + 1) =
      Finset.range (tS + 1) ∪ Finset.Ico (tS + 1) (N + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hsum := binom_sum_eq_one N q
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ico] at hx2
    omega)] at hsum
  linarith

/-- Polynomial tail bound for Equation (10): for `q ∈ [0, 1]`,
`P_fail(q) ≤ (∑_{i = tS + 1}^{N} \binom{N}{i}) q^{tS + 1}`. -/
theorem idealDecoderFailProb_le_mul_pow (N tS : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    idealDecoderFailProb N tS q ≤
      (∑ i ∈ Finset.Ico (tS + 1) (N + 1), (N.choose i : ℝ)) * q ^ (tS + 1) := by
  by_cases hle : N ≤ tS
  · rw [idealDecoderFailProb_eq_zero_of_le hle q]
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _) (pow_nonneg hq0 _)
  · rw [idealDecoderFailProb_eq_tail_sum (by omega) q, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have h1q_le : (1 - q) ^ (N - i) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hq1) (sub_le_self 1 hq0)
    have hq_pow : q ^ i ≤ q ^ (tS + 1) :=
      pow_le_pow_of_le_one hq0 hq1 hi.1
    calc
      (N.choose i : ℝ) * q ^ i * (1 - q) ^ (N - i)
        ≤ (N.choose i : ℝ) * q ^ i * 1 :=
          mul_le_mul_of_nonneg_left h1q_le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
      _ = (N.choose i : ℝ) * q ^ i := mul_one _
      _ ≤ (N.choose i : ℝ) * q ^ (tS + 1) :=
          mul_le_mul_of_nonneg_left hq_pow (Nat.cast_nonneg _)

/-- Small-`q` linear scaling at `tS = 0`: `idealDecoderFailProb N 0` has derivative `N` at `0`. -/
theorem idealDecoderFailProb_zero_radius_hasDerivAt (N : ℕ) :
    HasDerivAt (idealDecoderFailProb N 0) (N : ℝ) 0 := by
  have hfun : idealDecoderFailProb N 0 = fun q : ℝ ↦ 1 - (1 - q) ^ N :=
    funext (idealDecoderFailProb_zero_radius N)
  rw [hfun]
  simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_pow N).const_sub 1

end Papers.arxiv_2601_01137

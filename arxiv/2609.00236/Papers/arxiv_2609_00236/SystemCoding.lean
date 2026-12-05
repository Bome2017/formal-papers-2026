module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Karami, Dmitry Trukhachev, "An
   Approach to Asynchronous Unsourced Random Access", arXiv:2609.00236 (v1),
   https://arxiv.org/abs/2609.00236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Papers.arxiv_2609_00236.SystemModel
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Section IV System Parameters, CRC-8 Code, and Shortened Binary Hamming Codes

This module formalizes the Section IV coding specifications and
numerical system parameters of Alireza Karami and Dmitry Trukhachev, *"An Approach to Asynchronous
Unsourced Random Access"*, `arXiv:2609.00236v1`, built on `TauCeti.LinearCode`,
`TauCeti.cyclicCodeOfGenPoly`, `TauCeti.binaryHammingCode`, and `TauCeti.shorten`, all proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_00236.sectionIV_repetition_factors_for_10k_packets`,
  `Papers.arxiv_2609_00236.restartingErroneousBlocks`,
  `Papers.arxiv_2609_00236.restartingErroneousBlocks_default_window`:
  repetition factors `M = ⌊10000 / (100 + N_p)⌉` for `N_p ∈ {20, 25, ..., 60}` and
  restarting-window block error count `W_{in} K_a`.
- `Papers.arxiv_2609_00236.crc8GeneratorPoly`, `Papers.arxiv_2609_00236.crc8Code`,
  `Papers.arxiv_2609_00236.finrank_crc8Code`,
  `Papers.arxiv_2609_00236.crc8Code_le_singleParityCheckCode`,
  `Papers.arxiv_2609_00236.crc8Code_detects_short_burst`,
  `Papers.arxiv_2609_00236.crc8SystematicEncode`,
  `Papers.arxiv_2609_00236.passesCRC8`:
  CRC-8 generator polynomial `X^8 + X^7 + X^6 + X^4 + X^2 + 1`, its `(108, 100)` binary code,
  even-parity containment, burst-error detection of degree `< 8`, systematic encoder, and
  integration with `removeCRCPassedPackets`.
- `Papers.arxiv_2609_00236.finrank_shorten_binaryHammingCode`,
  `Papers.arxiv_2609_00236.hammingMinDist_shorten_binaryHammingCode`,
  `Papers.arxiv_2609_00236.exists_shortenedBinaryHamming_109_100`,
  `Papers.arxiv_2609_00236.exists_shortenedBinaryHamming_117_108`,
  `Papers.arxiv_2609_00236.sectionIV_hamming_code_bounds`:
  dimension and minimum-distance theorems for shortened binary Hamming codes and existence of the
  Section IV `[109, 100, 3]_2` and `[117, 108, 3]_2` shortened Hamming codes.

## Source correspondence

- Section IV, system parameters, CRC-8 polynomial, and shortened
  binary Hamming codes `(109, 100)` and `(117, 108)`.
- Section II-B.3, CRC-based packet removal bridge.

## Formalization Notes

None in Section IV coding specifications.
-/

public section

namespace Papers.arxiv_2609_00236

open Finset Polynomial

/-! ### 1. Section IV Repetition Factors and Restarting Block Errors -/

/-- Verification of all 9 repetition factors `M = ⌊10000 / (100 + N_p)⌉` in Section IV for
`N = 100` information bits and preamble lengths `N_p ∈ {20, 25, 30, 35, 40, 45, 50, 55, 60}`. -/
theorem sectionIV_repetition_factors_for_10k_packets :
    nearestIntDiv 10000 (100 + 20) = 83 ∧
      nearestIntDiv 10000 (100 + 25) = 80 ∧
      nearestIntDiv 10000 (100 + 30) = 77 ∧
      nearestIntDiv 10000 (100 + 35) = 74 ∧
      nearestIntDiv 10000 (100 + 40) = 71 ∧
      nearestIntDiv 10000 (100 + 45) = 69 ∧
      nearestIntDiv 10000 (100 + 50) = 67 ∧
      nearestIntDiv 10000 (100 + 55) = 65 ∧
      nearestIntDiv 10000 (100 + 60) = 63 := by
  decide

/-- Number of erroneous blocks `W_{in} K_a` resulting from a decoding-window restart in
Section IV. -/
def restartingErroneousBlocks (W_in K_a : ℕ) : ℕ :=
  W_in * K_a

/-- Definitional formula for `restartingErroneousBlocks`. -/
theorem restartingErroneousBlocks_def (W_in K_a : ℕ) :
    restartingErroneousBlocks W_in K_a = W_in * K_a := by
  unfold restartingErroneousBlocks
  rfl

/-- For the typical MUD and decoding window length `W_{in} = 5` in Section IV, a restart
contributes `5 * K_a` erroneous blocks. -/
@[simp]
theorem restartingErroneousBlocks_default_window (K_a : ℕ) :
    restartingErroneousBlocks 5 K_a = 5 * K_a := by
  rw [restartingErroneousBlocks_def]

/-! ### 2. CRC-8 Generator Polynomial and `(108, 100)` Linear Code -/

/-- The 8-bit CRC generator polynomial `X^8 + X^7 + X^6 + X^4 + X^2 + 1` over `GF(2)` used in the
ITD/MUD-CRC receiver (Section IV). -/
noncomputable def crc8GeneratorPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
    Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1

/-- Definitional expression for `crc8GeneratorPoly`. -/
theorem crc8GeneratorPoly_def :
    crc8GeneratorPoly =
      Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
        Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 := by
  unfold crc8GeneratorPoly
  rfl

/-- `crc8GeneratorPoly` is monic. -/
theorem crc8GeneratorPoly_monic : crc8GeneratorPoly.Monic := by
  rw [crc8GeneratorPoly_def]
  have h1 : (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 +
      Polynomial.X ^ 2 + (1 : Polynomial (ZMod 2))).degree <
      (Polynomial.X ^ 8 : Polynomial (ZMod 2)).degree := by
    compute_degree!
  have h2 : (Polynomial.X ^ 8 + (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 +
      Polynomial.X ^ 2 + (1 : Polynomial (ZMod 2)))).Monic :=
    (Polynomial.monic_X_pow 8).add_of_left h1
  simpa [add_assoc] using h2

/-- The CRC-8 generator polynomial has degree `8` (Section IV). -/
theorem crc8GeneratorPoly_natDegree : crc8GeneratorPoly.natDegree = 8 := by
  rw [crc8GeneratorPoly_def]
  compute_degree!

/-- `crc8GeneratorPoly` is nonzero. -/
theorem crc8GeneratorPoly_ne_zero : crc8GeneratorPoly ≠ 0 :=
  crc8GeneratorPoly_monic.ne_zero

/-- The constant term of `crc8GeneratorPoly` is `1`. -/
theorem crc8GeneratorPoly_coeff_zero : crc8GeneratorPoly.coeff 0 = 1 := by
  rw [crc8GeneratorPoly_def]
  simp [Polynomial.coeff_X_pow]

/-- `Polynomial.X` does not divide `crc8GeneratorPoly` (nonzero constant term). -/
theorem not_X_dvd_crc8GeneratorPoly : ¬ Polynomial.X ∣ crc8GeneratorPoly := by
  intro hdvd
  have h0 : crc8GeneratorPoly.coeff 0 = 0 := Polynomial.X_dvd_iff.mp hdvd
  rw [crc8GeneratorPoly_coeff_zero] at h0
  exact one_ne_zero h0

/-- `Polynomial.X - 1` divides `crc8GeneratorPoly` over `ZMod 2` (even weight `6`), so every
CRC-8 codeword has even parity. -/
theorem X_sub_one_dvd_crc8GeneratorPoly :
    (Polynomial.X - 1 : (ZMod 2)[X]) ∣ crc8GeneratorPoly := by
  rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, crc8GeneratorPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    one_pow]
  decide

/-- The binary `(108, 100)` CRC-8 code `crc8Code` for `100` information bits and `8` CRC check
bits, defined as `TauCeti.cyclicCodeOfGenPoly 108 crc8GeneratorPoly`. -/
noncomputable def crc8Code : TauCeti.LinearCode (ZMod 2) (Fin 108) :=
  TauCeti.cyclicCodeOfGenPoly 108 crc8GeneratorPoly

/-- Definitional expression for `crc8Code`. -/
theorem crc8Code_def :
    crc8Code = TauCeti.cyclicCodeOfGenPoly 108 crc8GeneratorPoly := by
  unfold crc8Code
  rfl

/-- Membership characterization for `crc8Code`. -/
@[simp]
theorem mem_crc8Code_iff {v : Fin 108 → ZMod 2} :
    v ∈ crc8Code ↔ crc8GeneratorPoly ∣ TauCeti.codewordToPoly v := by
  rw [crc8Code_def, TauCeti.mem_cyclicCodeOfGenPoly]

/-- `crc8Code` has `ZMod 2`-dimension `100` (encoding `100` information bits into `108`-bit
words), proved directly via the `Polynomial.degreeLT (ZMod 2) 100` linear bijection. -/
theorem finrank_crc8Code : Module.finrank (ZMod 2) crc8Code = 100 := by
  have hg0 : crc8GeneratorPoly ≠ 0 := crc8GeneratorPoly_ne_zero
  have hgdeg : crc8GeneratorPoly.natDegree = 8 := crc8GeneratorPoly_natDegree
  have hdeg_mul : ∀ q : Polynomial.degreeLT (ZMod 2) 100,
      (q.1 * crc8GeneratorPoly).degree < (108 : WithBot ℕ) := fun q ↦ by
    by_cases hq0 : q.1 = 0
    · rw [hq0, zero_mul, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 108
    · have hqdeg := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr
        (Polynomial.mem_degreeLT.mp q.2)
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hg0),
        Polynomial.natDegree_mul hq0 hg0, hgdeg]
      have hlt : q.1.natDegree + 8 < 108 := by omega
      exact_mod_cast hlt
  let φ : Polynomial.degreeLT (ZMod 2) 100 →ₗ[ZMod 2] crc8Code :=
    { toFun := fun q ↦ ⟨TauCeti.polyToCodeword 108 (q.1 * crc8GeneratorPoly), by
        rw [crc8Code_def]
        exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
          (hdeg_mul q) (dvd_mul_left crc8GeneratorPoly q.1)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (mul_right_cancel₀ hg0 ?_), fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₁),
        ← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₂)]
      exact congrArg TauCeti.codewordToPoly (congrArg Subtype.val hq)
    · obtain ⟨q, hq⟩ := mem_crc8Code_iff.mp hv
      have hq_mem : q ∈ Polynomial.degreeLT (ZMod 2) 100 := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hvdeg := TauCeti.degree_codewordToPoly_lt v
          rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
            Polynomial.natDegree_mul hg0 hq0, hgdeg, Nat.cast_lt] at hvdeg
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]
          omega
      refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
      change TauCeti.polyToCodeword 108 (q * crc8GeneratorPoly) = v
      rw [mul_comm, ← hq, TauCeti.polyToCodeword_codewordToPoly]
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq,
    (Polynomial.degreeLTEquiv (ZMod 2) 100).finrank_eq, Module.finrank_fin_fun]

/-- Every codeword in `crc8Code` lies in `TauCeti.singleParityCheckCode (ZMod 2) (Fin 108)`
(has even Hamming weight). -/
theorem crc8Code_le_singleParityCheckCode :
    crc8Code ≤ TauCeti.singleParityCheckCode (ZMod 2) (Fin 108) := by
  rw [crc8Code_def, ← TauCeti.cyclicCodeOfGenPoly_X_sub_one (R := ZMod 2) 108]
  exact TauCeti.cyclicCodeOfGenPoly_antitone X_sub_one_dvd_crc8GeneratorPoly

private lemma crc8GeneratorPoly_dvd_of_dvd_X_pow_mul {a : ℕ} {e : (ZMod 2)[X]}
    (hdvd : crc8GeneratorPoly ∣ Polynomial.X ^ a * e) : crc8GeneratorPoly ∣ e := by
  induction a with
  | zero => simpa using hdvd
  | succ k ih =>
    obtain ⟨q, hq⟩ := hdvd
    have hcoeff0 : (crc8GeneratorPoly * q).coeff 0 = 0 := by
      have hmul : Polynomial.X ^ (k + 1) * e = Polynomial.X * (Polynomial.X ^ k * e) := by ring
      rw [← hq, hmul, Polynomial.coeff_X_mul_zero]
    rw [Polynomial.mul_coeff_zero, crc8GeneratorPoly_coeff_zero, one_mul] at hcoeff0
    obtain ⟨q', rfl⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
    have hmul : Polynomial.X * (crc8GeneratorPoly * q') =
        Polynomial.X * (Polynomial.X ^ k * e) := by
      calc
        Polynomial.X * (crc8GeneratorPoly * q') = crc8GeneratorPoly * (Polynomial.X * q') := by
          ring
        _ = Polynomial.X ^ (k + 1) * e := hq.symm
        _ = Polynomial.X * (Polynomial.X ^ k * e) := by ring
    exact ih ⟨q', mul_left_cancel₀ Polynomial.X_ne_zero hmul.symm⟩

/-- Burst-error detection of `crc8Code`: any nonzero polynomial burst `X^a * e` of burst span
`e.natDegree < 8` fitting within block length `108` (`a + e.natDegree < 108`) is not a
codeword of `crc8Code`. -/
theorem crc8Code_detects_short_burst (a : ℕ) (e : (ZMod 2)[X]) (he0 : e ≠ 0)
    (hedeg : e.natDegree < 8) (hlen : a + e.natDegree < 108) :
    TauCeti.polyToCodeword 108 (Polynomial.X ^ a * e) ∉ crc8Code := by
  intro hmem
  rw [mem_crc8Code_iff] at hmem
  have hXa0 : (Polynomial.X ^ a : (ZMod 2)[X]) ≠ 0 := pow_ne_zero a Polynomial.X_ne_zero
  have hdeg : (Polynomial.X ^ a * e).natDegree < 108 := by
    rw [Polynomial.natDegree_mul hXa0 he0, Polynomial.natDegree_X_pow]
    exact hlen
  rw [TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hdeg] at hmem
  have hdvd_e : crc8GeneratorPoly ∣ e := crc8GeneratorPoly_dvd_of_dvd_X_pow_mul hmem
  have hle := Polynomial.natDegree_le_of_dvd hdvd_e he0
  rw [crc8GeneratorPoly_natDegree] at hle
  omega

/-- Systematic CRC-8 encoder `(Fin 100 → ZMod 2) →ₗ[ZMod 2] (Fin 108 → ZMod 2)` sending
message `m` to
`polyToCodeword 108 (X^8 * codewordToPoly m - (X^8 * codewordToPoly m) %ₘ crc8GeneratorPoly)`. -/
noncomputable def crc8SystematicEncode :
    (Fin 100 → ZMod 2) →ₗ[ZMod 2] (Fin 108 → ZMod 2) where
  toFun m :=
    TauCeti.polyToCodeword 108
      (Polynomial.X ^ 8 * TauCeti.codewordToPoly m -
        (Polynomial.X ^ 8 * TauCeti.codewordToPoly m) %ₘ crc8GeneratorPoly)
  map_add' m₁ m₂ := by
    rw [map_add, mul_add, Polynomial.add_modByMonic,
      show Polynomial.X ^ 8 * TauCeti.codewordToPoly m₁ +
          Polynomial.X ^ 8 * TauCeti.codewordToPoly m₂ -
          ((Polynomial.X ^ 8 * TauCeti.codewordToPoly m₁) %ₘ crc8GeneratorPoly +
            (Polynomial.X ^ 8 * TauCeti.codewordToPoly m₂) %ₘ crc8GeneratorPoly) =
        (Polynomial.X ^ 8 * TauCeti.codewordToPoly m₁ -
          (Polynomial.X ^ 8 * TauCeti.codewordToPoly m₁) %ₘ crc8GeneratorPoly) +
        (Polynomial.X ^ 8 * TauCeti.codewordToPoly m₂ -
          (Polynomial.X ^ 8 * TauCeti.codewordToPoly m₂) %ₘ crc8GeneratorPoly) by ring,
      map_add]
  map_smul' c m := by
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl <;> simp

/-- Definitional expression for the underlying function of `crc8SystematicEncode`. -/
theorem crc8SystematicEncode_def :
    ⇑crc8SystematicEncode = fun m ↦
      TauCeti.polyToCodeword 108
        (Polynomial.X ^ 8 * TauCeti.codewordToPoly m -
          (Polynomial.X ^ 8 * TauCeti.codewordToPoly m) %ₘ crc8GeneratorPoly) := by
  unfold crc8SystematicEncode
  rfl

/-- Evaluation formula for `crc8SystematicEncode`. -/
theorem crc8SystematicEncode_apply (m : Fin 100 → ZMod 2) :
    crc8SystematicEncode m =
      TauCeti.polyToCodeword 108
        (Polynomial.X ^ 8 * TauCeti.codewordToPoly m -
          (Polynomial.X ^ 8 * TauCeti.codewordToPoly m) %ₘ crc8GeneratorPoly) := by
  rw [crc8SystematicEncode_def]

private lemma degree_crc8SystematicEncode_poly_lt (m : Fin 100 → ZMod 2) :
    (Polynomial.X ^ 8 * TauCeti.codewordToPoly m -
      (Polynomial.X ^ 8 * TauCeti.codewordToPoly m) %ₘ crc8GeneratorPoly).degree <
      (108 : WithBot ℕ) := by
  have hm_deg : (Polynomial.X ^ 8 * TauCeti.codewordToPoly m).degree < (108 : WithBot ℕ) := by
    by_cases hm0 : TauCeti.codewordToPoly m = 0
    · rw [hm0, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 108
    · have hlt := TauCeti.natDegree_codewordToPoly_lt m
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero 8 Polynomial.X_ne_zero) hm0),
        Polynomial.natDegree_mul (pow_ne_zero 8 Polynomial.X_ne_zero) hm0,
        Polynomial.natDegree_X_pow]
      have hsum : 8 + (TauCeti.codewordToPoly m).natDegree < 108 := by omega
      exact_mod_cast hsum
  have hrem_deg :
      ((Polynomial.X ^ 8 * TauCeti.codewordToPoly m) %ₘ crc8GeneratorPoly).degree <
        (108 : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt
      (Polynomial.X ^ 8 * TauCeti.codewordToPoly m) crc8GeneratorPoly_monic
    have hgen : crc8GeneratorPoly.degree = (8 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree crc8GeneratorPoly_ne_zero, crc8GeneratorPoly_natDegree]
      rfl
    rw [hgen] at hlt
    exact hlt.trans (Nat.cast_lt.mpr (by norm_num))
  exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hm_deg hrem_deg)

/-- Every encoded word `crc8SystematicEncode m` belongs to `crc8Code`. -/
theorem crc8SystematicEncode_mem_crc8Code (m : Fin 100 → ZMod 2) :
    crc8SystematicEncode m ∈ crc8Code := by
  rw [crc8SystematicEncode_apply, crc8Code_def]
  refine TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
    (degree_crc8SystematicEncode_poly_lt m) ?_
  have hdvd := Polynomial.dvd_modByMonic_sub
    (Polynomial.X ^ 8 * TauCeti.codewordToPoly m) crc8GeneratorPoly
  simpa only [neg_sub] using hdvd.neg_right

/-- `crc8SystematicEncode` is systematic in the upper `100` coordinates `8, ..., 107`. -/
@[simp]
theorem crc8SystematicEncode_systematic (m : Fin 100 → ZMod 2) (i : Fin 100) :
    crc8SystematicEncode m ⟨8 + i.1, by omega⟩ = m i := by
  rw [crc8SystematicEncode_apply, TauCeti.polyToCodeword_apply, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow_mul']
  have hle : 8 ≤ 8 + i.1 := by omega
  have hrem_deg :
      ((Polynomial.X ^ 8 * TauCeti.codewordToPoly m) %ₘ crc8GeneratorPoly).degree <
        (8 : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt
      (Polynomial.X ^ 8 * TauCeti.codewordToPoly m) crc8GeneratorPoly_monic
    have hgen : crc8GeneratorPoly.degree = (8 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree crc8GeneratorPoly_ne_zero, crc8GeneratorPoly_natDegree]
      rfl
    rwa [hgen] at hlt
  have hrem_coeff :
      ((Polynomial.X ^ 8 * TauCeti.codewordToPoly m) %ₘ crc8GeneratorPoly).coeff (8 + i.1) = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (hrem_deg.trans_le (Nat.cast_le.mpr hle))
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left, hrem_coeff, sub_zero]
  exact TauCeti.coeff_codewordToPoly m i

/-- `crc8SystematicEncode` is injective. -/
theorem crc8SystematicEncode_injective : Function.Injective crc8SystematicEncode := by
  intro m₁ m₂ h
  ext i
  have hi := congrFun h ⟨8 + i.1, by omega⟩
  simpa using hi

/-- Adding any nonzero short burst error of degree `< 8` to a systematic CRC-8 codeword yields a
word outside `crc8Code`. -/
theorem crc8SystematicEncode_add_short_burst_not_mem (m : Fin 100 → ZMod 2) (a : ℕ)
    (e : (ZMod 2)[X]) (he0 : e ≠ 0) (hedeg : e.natDegree < 8) (hlen : a + e.natDegree < 108) :
    crc8SystematicEncode m + TauCeti.polyToCodeword 108 (Polynomial.X ^ a * e) ∉ crc8Code := by
  intro hsum
  have hsub := crc8Code.sub_mem hsum (crc8SystematicEncode_mem_crc8Code m)
  rw [add_sub_cancel_left] at hsub
  exact crc8Code_detects_short_burst a e he0 hedeg hlen hsub

/-- Boolean CRC-8 verification predicate checking membership in `crc8Code`. -/
noncomputable def passesCRC8 (v : Fin 108 → ZMod 2) : Bool :=
  @decide (v ∈ crc8Code) (Classical.propDecidable _)

/-- Definitional formula for `passesCRC8`. -/
theorem passesCRC8_def (v : Fin 108 → ZMod 2) :
    passesCRC8 v = @decide (v ∈ crc8Code) (Classical.propDecidable _) := by
  unfold passesCRC8
  rfl

/-- `passesCRC8 v = true` if and only if `v ∈ crc8Code`. -/
@[simp]
theorem passesCRC8_eq_true_iff (v : Fin 108 → ZMod 2) :
    passesCRC8 v = true ↔ v ∈ crc8Code := by
  rw [passesCRC8_def]
  exact @decide_eq_true_iff (v ∈ crc8Code) (Classical.propDecidable _)

/-- `passesCRC8 v = false` if and only if `v ∉ crc8Code`. -/
@[simp]
theorem passesCRC8_eq_false_iff (v : Fin 108 → ZMod 2) :
    passesCRC8 v = false ↔ v ∉ crc8Code := by
  rw [Bool.eq_false_iff, ne_eq, passesCRC8_eq_true_iff]

/-- Every systematic CRC-8 codeword passes `passesCRC8`. -/
theorem passesCRC8_crc8SystematicEncode (m : Fin 100 → ZMod 2) :
    passesCRC8 (crc8SystematicEncode m) = true :=
  (passesCRC8_eq_true_iff _).mpr (crc8SystematicEncode_mem_crc8Code m)

/-- ITD/MUD-CRC packet removal with `passesCRC8`: whenever every detected packet passing CRC-8
is a true transmitted packet, `removeCRCPassedPackets` cancels all CRC-8 verified packets from
the received sum while leaving every unverified true packet (including words failing CRC-8)
in `truePackets \ detected.filter (fun p ↦ passesCRC8 (word p) = true)`. -/
theorem removeCRCPassedPackets_crc8_cancels_verified {ι : Type*} [DecidableEq ι]
    (truePackets detected : Finset ι) (word : ι → Fin 108 → ZMod 2)
    (reconstructed : ι → ℤ → ℝ) (residual : ℤ → ℝ)
    (hver : ∀ p ∈ detected, word p ∈ crc8Code → p ∈ truePackets) (t : ℤ) :
    removeCRCPassedPackets detected (fun p ↦ passesCRC8 (word p)) reconstructed
        (fun s ↦ (∑ p ∈ truePackets, reconstructed p s) + residual s) t =
      (∑ p ∈ truePackets \ detected.filter (fun p ↦ passesCRC8 (word p) = true),
        reconstructed p t) + residual t := by
  refine removeCRCPassedPackets_cancels_verified truePackets detected
    (fun p ↦ passesCRC8 (word p)) reconstructed residual ?_ t
  intro p hp
  rw [mem_filter, passesCRC8_eq_true_iff] at hp
  exact hver p hp.1 hp.2

/-- Every true packet whose decoded word fails CRC-8 remains in the uncancelled packet set after
`removeCRCPassedPackets`. -/
theorem mem_sdiff_filter_passesCRC8_of_not_mem {ι : Type*} [DecidableEq ι]
    (truePackets detected : Finset ι) (word : ι → Fin 108 → ZMod 2) {p : ι}
    (hp : p ∈ truePackets) (hfail : word p ∉ crc8Code) :
    p ∈ truePackets \ detected.filter (fun q ↦ passesCRC8 (word q) = true) := by
  rw [mem_sdiff, mem_filter, passesCRC8_eq_true_iff]
  exact ⟨hp, fun h ↦ hfail h.2⟩

/-- When all detected words fail CRC-8, `removeCRCPassedPackets` leaves the signal unchanged. -/
theorem removeCRCPassedPackets_crc8_preserves_failing {ι : Type*}
    (detected : Finset ι) (word : ι → Fin 108 → ZMod 2)
    (reconstructed : ι → ℤ → ℝ) (y : ℤ → ℝ) (t : ℤ)
    (hfail : ∀ p ∈ detected, word p ∉ crc8Code) :
    removeCRCPassedPackets detected (fun p ↦ passesCRC8 (word p)) reconstructed y t = y t := by
  rw [removeCRCPassedPackets_def]
  have hempty : detected.filter (fun p ↦ passesCRC8 (word p) = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpass
    exact hfail p hp ((passesCRC8_eq_true_iff (word p)).mp hpass)
  simp [hempty]

/-! ### 3. Shortened Binary Hamming Codes `(109, 100)` and `(117, 108)` -/

private lemma fin_zero_ne_one {m : ℕ} (hm : 2 ≤ m) :
    (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦
  Nat.zero_ne_one (congrArg Fin.val h)

/-- The `i`-th standard basis vector as a nonzero binary vector in `TauCeti.NonzeroBitVec m`. -/
def unitBitVec (m : ℕ) (i : Fin m) : TauCeti.NonzeroBitVec m :=
  ⟨Pi.single i (1 : ZMod 2), fun h ↦ by
    have h1 := congrFun h i
    simp at h1⟩

/-- Coordinate vector of `unitBitVec m i`. -/
@[simp]
theorem unitBitVec_val (m : ℕ) (i : Fin m) :
    (unitBitVec m i).1 = Pi.single i (1 : ZMod 2) := by
  unfold unitBitVec
  rfl

/-- `unitBitVec m` is injective. -/
theorem unitBitVec_injective (m : ℕ) : Function.Injective (unitBitVec m) := by
  intro i j hij
  have hv := congrFun (congrArg Subtype.val hij) i
  simp only [unitBitVec_val, Pi.single_apply] at hv
  by_contra hne
  simp only [hne, ↓reduceIte] at hv
  exact one_ne_zero hv

/-- The weight-2 vector `e_0 + e_1` in `TauCeti.NonzeroBitVec m` for `2 ≤ m`, ensuring a weight-3
codeword in any shortening retaining `e_0`, `e_1`, and `e_0 + e_1`. -/
def sumZeroOneBitVec (m : ℕ) (hm : 2 ≤ m) : TauCeti.NonzeroBitVec m :=
  ⟨Pi.single ⟨0, by omega⟩ (1 : ZMod 2) + Pi.single ⟨1, by omega⟩ 1, fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    simp [fin_zero_ne_one hm] at h0⟩

/-- Coordinate vector of `sumZeroOneBitVec m hm`. -/
@[simp]
theorem sumZeroOneBitVec_val (m : ℕ) (hm : 2 ≤ m) :
    (sumZeroOneBitVec m hm).1 =
      Pi.single ⟨0, by omega⟩ (1 : ZMod 2) + Pi.single ⟨1, by omega⟩ 1 := by
  unfold sumZeroOneBitVec
  rfl

/-- `sumZeroOneBitVec m hm` is distinct from every `unitBitVec m i`. -/
theorem sumZeroOneBitVec_not_mem_image_unitBitVec {m : ℕ} (hm : 2 ≤ m) :
    sumZeroOneBitVec m hm ∉ Finset.univ.image (unitBitVec m) := by
  rw [Finset.mem_image]
  rintro ⟨i, _, hi⟩
  have h01 := fin_zero_ne_one hm
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0
    have hv := congrFun (congrArg Subtype.val hi) ⟨1, by omega⟩
    simp [h01.symm] at hv
  · have hv := congrFun (congrArg Subtype.val hi) ⟨0, by omega⟩
    have hi0' : (⟨0, by omega⟩ : Fin m) ≠ i := fun h ↦ hi0 h.symm
    simp [hi0', h01] at hv

private def restrictedHammingParityCheck (m : ℕ) (s : Finset (TauCeti.NonzeroBitVec m)) :
    (↥(s : Set (TauCeti.NonzeroBitVec m)) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun y := ∑ v : ↥(s : Set (TauCeti.NonzeroBitVec m)), y v • v.1.1
  map_add' y₁ y₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← smul_smul, RingHom.id_apply]

private lemma restrictedHammingParityCheck_single {m : ℕ}
    (s : Finset (TauCeti.NonzeroBitVec m))
    (v : ↥(s : Set (TauCeti.NonzeroBitVec m))) (c : ZMod 2) :
    restrictedHammingParityCheck m s (Pi.single v c) = c • v.1.1 := by
  change ∑ w : ↥(s : Set (TauCeti.NonzeroBitVec m)),
    (Pi.single v c : ↥(s : Set (TauCeti.NonzeroBitVec m)) → ZMod 2) w • w.1.1 = c • v.1.1
  rw [Fintype.sum_eq_single v] <;> simp +contextual

private lemma ker_restrictedHammingParityCheck (m : ℕ)
    (s : Finset (TauCeti.NonzeroBitVec m)) :
    LinearMap.ker (restrictedHammingParityCheck m s) =
      TauCeti.shorten (TauCeti.binaryHammingCode m) (s : Set (TauCeti.NonzeroBitVec m)) := by
  ext y
  rw [LinearMap.mem_ker, TauCeti.mem_shorten_iff_extend_mem, TauCeti.mem_binaryHammingCode_iff]
  change (∑ v : ↥(s : Set (TauCeti.NonzeroBitVec m)), y v • v.1.1) = 0 ↔
    ∑ u : TauCeti.NonzeroBitVec m, Subtype.val.extend y 0 u • u.1 = 0
  have hsum :
      ∑ u : TauCeti.NonzeroBitVec m, Subtype.val.extend y 0 u • u.1 =
        ∑ v : ↥(s : Set (TauCeti.NonzeroBitVec m)), y v • v.1.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ (s : Set _))]
    have hzero :
        ∑ u ∈ Finset.univ.filter (fun u ↦ ¬ u ∈ (s : Set (TauCeti.NonzeroBitVec m))),
          Subtype.val.extend y 0 u • u.1 = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_filter] at hu
      rw [Function.extend_val_apply' hu.2, Pi.zero_apply, zero_smul]
    rw [hzero, add_zero]
    have hfilt :
        Finset.univ.filter (fun u ↦ u ∈ (s : Set (TauCeti.NonzeroBitVec m))) = s := by
      ext u
      simp
    rw [hfilt, ← Finset.sum_attach s (fun u ↦ Subtype.val.extend y 0 u • u.1)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change Subtype.val.extend y 0 v.1 • v.1.1 = y v • v.1.1
    rw [Subtype.val_injective.extend_apply y 0 v]
  rw [hsum]

private lemma restrictedHammingParityCheck_surjective {m : ℕ}
    (s : Finset (TauCeti.NonzeroBitVec m)) (hs : ∀ i : Fin m, unitBitVec m i ∈ s) :
    Function.Surjective (restrictedHammingParityCheck m s) := by
  intro z
  refine ⟨∑ i : Fin m, z i • Pi.single (⟨unitBitVec m i, hs i⟩ :
    ↥(s : Set (TauCeti.NonzeroBitVec m))) (1 : ZMod 2), ?_⟩
  rw [map_sum]
  simp only [map_smul, restrictedHammingParityCheck_single, one_smul, unitBitVec_val]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Dimension of a shortened binary Hamming code `TauCeti.shorten (TauCeti.binaryHammingCode m) s`
when `s` contains all `m` standard basis vectors `unitBitVec m i`: `dim = s.card - m`. -/
theorem finrank_shorten_binaryHammingCode {m : ℕ}
    (s : Finset (TauCeti.NonzeroBitVec m)) (hs : ∀ i : Fin m, unitBitVec m i ∈ s) :
    Module.finrank (ZMod 2)
        (TauCeti.shorten (TauCeti.binaryHammingCode m)
          (s : Set (TauCeti.NonzeroBitVec m))) =
      s.card - m := by
  have hrn := (restrictedHammingParityCheck m s).finrank_range_add_finrank_ker
  have hrange : LinearMap.range (restrictedHammingParityCheck m s) = ⊤ :=
    LinearMap.range_eq_top.mpr (restrictedHammingParityCheck_surjective s hs)
  have hcard : Fintype.card ↥(s : Set (TauCeti.NonzeroBitVec m)) = s.card := by
    simp
  rw [hrange, finrank_top, Module.finrank_fin_fun, ker_restrictedHammingParityCheck,
    Module.finrank_fintype_fun_eq_card, hcard] at hrn
  omega

/-- Minimum distance of a shortened binary Hamming code retaining all `m` standard basis vectors
`unitBitVec m i` and `sumZeroOneBitVec m hm` (`2 ≤ m`) equals `3`. -/
theorem hammingMinDist_shorten_binaryHammingCode {m : ℕ} (hm : 2 ≤ m)
    (s : Finset (TauCeti.NonzeroBitVec m))
    (hs : ∀ i : Fin m, unitBitVec m i ∈ s) (h01 : sumZeroOneBitVec m hm ∈ s) :
    (TauCeti.shorten (TauCeti.binaryHammingCode m)
      (s : Set (TauCeti.NonzeroBitVec m)) :
        Set (↥(s : Set (TauCeti.NonzeroBitVec m)) → ZMod 2)).hammingMinDist = 3 := by
  let v0 : ↥(s : Set (TauCeti.NonzeroBitVec m)) := ⟨unitBitVec m ⟨0, by omega⟩, hs _⟩
  let v1 : ↥(s : Set (TauCeti.NonzeroBitVec m)) := ⟨unitBitVec m ⟨1, by omega⟩, hs _⟩
  let v01 : ↥(s : Set (TauCeti.NonzeroBitVec m)) := ⟨sumZeroOneBitVec m hm, h01⟩
  let w : ↥(s : Set (TauCeti.NonzeroBitVec m)) → ZMod 2 :=
    Pi.single v0 1 + Pi.single v1 1 + Pi.single v01 1
  have hv0_ne_v1 : v0 ≠ v1 := fun h ↦
    fin_zero_ne_one hm (unitBitVec_injective m (congrArg Subtype.val h))
  have hv0_ne_v01 : v0 ≠ v01 := fun h ↦
    sumZeroOneBitVec_not_mem_image_unitBitVec hm
      (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, congrArg Subtype.val h⟩)
  have hv1_ne_v01 : v1 ≠ v01 := fun h ↦
    sumZeroOneBitVec_not_mem_image_unitBitVec hm
      (Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, congrArg Subtype.val h⟩)
  have hw_mem :
      w ∈ TauCeti.shorten (TauCeti.binaryHammingCode m)
        (s : Set (TauCeti.NonzeroBitVec m)) := by
    rw [← ker_restrictedHammingParityCheck, LinearMap.mem_ker]
    simp only [w, map_add, restrictedHammingParityCheck_single, one_smul]
    ext j
    have hz2 : ∀ x : ZMod 2, x + x = 0 := by decide
    simp only [v0, v1, v01, unitBitVec_val, sumZeroOneBitVec_val, Pi.add_apply]
    have h1 := hz2 ((Pi.single (⟨0, by omega⟩ : Fin m) (1 : ZMod 2) : Fin m → ZMod 2) j +
      (Pi.single (⟨1, by omega⟩ : Fin m) (1 : ZMod 2) : Fin m → ZMod 2) j)
    simpa [add_assoc] using h1
  have hw0 : w ≠ 0 := by
    intro h
    have hv := congrFun h v0
    simp [w, hv0_ne_v1, hv0_ne_v01] at hv
  have hne_bot :
      TauCeti.shorten (TauCeti.binaryHammingCode m)
        (s : Set (TauCeti.NonzeroBitVec m)) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hw_mem
    exact hw0 hw_mem
  have hw_norm : hammingNorm w ≤ 3 := by
    rw [hammingNorm]
    have hsub :
        Finset.univ.filter (fun v : ↥(s : Set (TauCeti.NonzeroBitVec m)) ↦ w v ≠ 0) ⊆
          {v0, v1, v01} := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hv0' : w v = 0 := by
        simp [w, hnot.1, hnot.2.1, hnot.2.2]
      exact hv.2 hv0'
    exact (Finset.card_le_card hsub).trans (Finset.card_le_three)
  have hupper :
      (TauCeti.shorten (TauCeti.binaryHammingCode m)
        (s : Set (TauCeti.NonzeroBitVec m)) :
          Set (↥(s : Set (TauCeti.NonzeroBitVec m)) → ZMod 2)).hammingMinDist ≤ 3 :=
    (Set.hammingMinDist_le_hammingNorm
      (TauCeti.shorten (TauCeti.binaryHammingCode m) _).zero_mem hw_mem hw0).trans hw_norm
  have hlower :
      3 ≤ (TauCeti.shorten (TauCeti.binaryHammingCode m)
        (s : Set (TauCeti.NonzeroBitVec m)) :
          Set (↥(s : Set (TauCeti.NonzeroBitVec m)) → ZMod 2)).hammingMinDist := by
    have hH := TauCeti.hammingMinDist_binaryHammingCode hm
    have hshort := TauCeti.hammingMinDist_le_hammingMinDist_shorten
      (TauCeti.binaryHammingCode m) (s : Set (TauCeti.NonzeroBitVec m)) hne_bot
    have hshort' :
        (TauCeti.binaryHammingCode m : Set (TauCeti.NonzeroBitVec m → ZMod 2)).hammingMinDist ≤
          (TauCeti.shorten (TauCeti.binaryHammingCode m)
            (s : Set (TauCeti.NonzeroBitVec m)) :
              Set (↥(s : Set (TauCeti.NonzeroBitVec m)) → ZMod 2)).hammingMinDist := by
      convert hshort
    omega
  exact le_antisymm hupper hlower

/-- General existence of a `[n, n - m, 3]_2` shortened binary Hamming code for any `2 ≤ m` and
`m + 1 ≤ n ≤ 2 ^ m - 1`. -/
theorem exists_shortenedBinaryHammingCode {m n : ℕ} (hm : 2 ≤ m)
    (hn_lo : m + 1 ≤ n) (hn_hi : n ≤ 2 ^ m - 1) :
    ∃ s : Finset (TauCeti.NonzeroBitVec m),
      s.card = n ∧
        Module.finrank (ZMod 2)
            (TauCeti.shorten (TauCeti.binaryHammingCode m)
              (s : Set (TauCeti.NonzeroBitVec m))) =
          n - m ∧
        (TauCeti.shorten (TauCeti.binaryHammingCode m)
          (s : Set (TauCeti.NonzeroBitVec m)) :
            Set (↥(s : Set (TauCeti.NonzeroBitVec m)) → ZMod 2)).hammingMinDist = 3 := by
  let imgs : Finset (TauCeti.NonzeroBitVec m) := Finset.univ.image (unitBitVec m)
  let s0 : Finset (TauCeti.NonzeroBitVec m) := insert (sumZeroOneBitVec m hm) imgs
  have himgs_card : imgs.card = m := by
    rw [Finset.card_image_of_injective _ (unitBitVec_injective m), Finset.card_fin]
  have hs0_card : s0.card = m + 1 := by
    rw [Finset.card_insert_of_notMem (sumZeroOneBitVec_not_mem_image_unitBitVec hm), himgs_card]
  have hcompl_card : (Finset.univ \ s0).card = (2 ^ m - 1) - (m + 1) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, TauCeti.card_nonzeroBitVec,
      hs0_card]
  have hrem_le : n - (m + 1) ≤ (Finset.univ \ s0).card := by
    rw [hcompl_card]
    omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hrem_le
  refine ⟨s0 ∪ t, ?_, ?_, ?_⟩
  · have hdisj : Disjoint s0 t := disjoint_sdiff_self_right.mono_right ht_sub
    rw [Finset.card_union_of_disjoint hdisj, hs0_card, ht_card]
    omega
  · have hs : ∀ i : Fin m, unitBitVec m i ∈ s0 ∪ t := fun i ↦
      Finset.mem_union_left t (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_univ i)))
    rw [finrank_shorten_binaryHammingCode _ hs]
    have hdisj : Disjoint s0 t := disjoint_sdiff_self_right.mono_right ht_sub
    rw [Finset.card_union_of_disjoint hdisj, hs0_card, ht_card]
    omega
  · have hs : ∀ i : Fin m, unitBitVec m i ∈ s0 ∪ t := fun i ↦
      Finset.mem_union_left t (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_univ i)))
    have h01 : sumZeroOneBitVec m hm ∈ s0 ∪ t :=
      Finset.mem_union_left t (Finset.mem_insert_self _ _)
    exact hammingMinDist_shorten_binaryHammingCode hm (s0 ∪ t) hs h01

/-- Section IV known-timing coded system: existence of a `[109, 100, 3]_2` shortened binary
Hamming code obtained by shortening `TauCeti.binaryHammingCode 9` (`n = 511 → 109`,
`k = 502 → 100`, `d = 3`). -/
theorem exists_shortenedBinaryHamming_109_100 :
    ∃ s : Finset (TauCeti.NonzeroBitVec 9),
      s.card = 109 ∧
        Module.finrank (ZMod 2)
            (TauCeti.shorten (TauCeti.binaryHammingCode 9)
              (s : Set (TauCeti.NonzeroBitVec 9))) =
          100 ∧
        (TauCeti.shorten (TauCeti.binaryHammingCode 9)
          (s : Set (TauCeti.NonzeroBitVec 9)) :
            Set (↥(s : Set (TauCeti.NonzeroBitVec 9)) → ZMod 2)).hammingMinDist = 3 := by
  simpa using exists_shortenedBinaryHammingCode (m := 9) (n := 109)
    (by norm_num) (by norm_num) (by norm_num)

/-- Section IV ITD/MUD-CRC coded system: existence of a `[117, 108, 3]_2` shortened binary
Hamming code obtained by shortening `TauCeti.binaryHammingCode 9` (`n = 511 → 117`,
`k = 502 → 108`, `d = 3`, encoding `100` information bits plus `8` CRC bits). -/
theorem exists_shortenedBinaryHamming_117_108 :
    ∃ s : Finset (TauCeti.NonzeroBitVec 9),
      s.card = 117 ∧
        Module.finrank (ZMod 2)
            (TauCeti.shorten (TauCeti.binaryHammingCode 9)
              (s : Set (TauCeti.NonzeroBitVec 9))) =
          108 ∧
        (TauCeti.shorten (TauCeti.binaryHammingCode 9)
          (s : Set (TauCeti.NonzeroBitVec 9)) :
            Set (↥(s : Set (TauCeti.NonzeroBitVec 9)) → ZMod 2)).hammingMinDist = 3 := by
  simpa using exists_shortenedBinaryHammingCode (m := 9) (n := 117)
    (by norm_num) (by norm_num) (by norm_num)

/-- Shortened binary Hamming code parameter bounds in Section IV:
- Known-timing coded system uses shortened Hamming code `(109, 100)` (`r = 9`,
  `109 ≤ 2^9 - 1 = 511`).
- ITD/MUD-CRC coded system uses shortened Hamming code `(117, 108)` (`r = 9`,
  `117 ≤ 2^9 - 1 = 511`, encoding `100` information bits plus `8` CRC bits). -/
theorem sectionIV_hamming_code_bounds :
    109 ≤ 2 ^ (109 - 100) - 1 ∧
      117 ≤ 2 ^ (117 - 108) - 1 ∧
      108 = 100 + crc8GeneratorPoly.natDegree := by
  rw [crc8GeneratorPoly_natDegree]
  decide

end Papers.arxiv_2609_00236

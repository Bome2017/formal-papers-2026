module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Jaudou, Hélène Gasnier, Elias
   Boudjella, Marc Canève, Victoria Bloquert, Vasily Shenshin, Tilio Pilet, Sacha Gaucher, Soo
   Hyeon Kim, Philippe Gaborit, Gouenou Coatrieux, Matthieu Labousse, Anthony Genot, Yannick
   Rondelez, "Synchronized DNA sources for unconditionally secure cryptography",
   arXiv:2603.17149, https://arxiv.org/abs/2603.17149. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.MinEntropy.LeftoverHash
public import Papers.arxiv_2603_17149.Defs

import CslibFrontier.Probability.PMF.Bool
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomness Extraction, Min-Entropy, DNA-OTP Secrecy, and Privacy Amplification

Probabilistic and cryptographic foundations of the DNA-synchronized One-Time Pad in
`arXiv:2603.17149`, built directly on canonical `Cslib` and `CslibFrontier` carriers:

- **Piling-up bias suppression (`main.tex:119`)**: exact product identity for independent bases
  under `purineParity`, showing that `5PPD` suppresses position-dependent purine bias `ε` to at
  most `16 * ε ^ 5`.
- **NIST-style min-entropy (`main.tex:121-122`)**: exact min-entropy formula for any Boolean
  `PMF` and for `purineParity` over independent biased DNA bases (`minEntropy`), showing uniform
  DNA blocks yield `1` bit/block and `B * M` bits for column-wise assembled masks, plus
  superadditivity across independent bits.
- **Shannon One-Time Pad perfect secrecy (`main.tex:73, 86, 91`)**: direct recall of
  `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret` and proof that the DNA-derived
  column-wise `kPPD`/`5PPD` OTP scheme `dnaBlockOtpScheme` achieves `PerfectlySecret`.
- **Privacy amplification (`main.tex:138`)**: leftover hash lemma bounds with and without
  adversarial side information via `Cslib.Probability.IsTwoUniversal`.

## Main results

- `Papers.arxiv_2603_17149.purineParity_bias_prod`,
  `Papers.arxiv_2603_17149.abs_fivePPD_bias_le`.
- `Papers.arxiv_2603_17149.minEntropy_bool_eq`,
  `Papers.arxiv_2603_17149.minEntropy_purineParity_eq`,
  `Papers.arxiv_2603_17149.minEntropy_fivePPD_uniform`.
- `Papers.arxiv_2603_17149.assembleMaskBitVec_map_uniform`,
  `Papers.arxiv_2603_17149.minEntropy_assembleMaskBitVec_uniform`.
- `Papers.arxiv_2603_17149.dnaOtp_perfectlySecret`,
  `Papers.arxiv_2603_17149.dnaOtp_ciphertextDist_uniform`,
  `Papers.arxiv_2603_17149.dnaOtp_keySpace_ge`,
  `Papers.arxiv_2603_17149.dnaBlockOtpScheme_ciphertextDist_uniform`,
  `Papers.arxiv_2603_17149.dnaBlockOtpScheme_perfectlySecret`,
  `Papers.arxiv_2603_17149.dnaFivePPDOtp_perfectlySecret`.
- `Papers.arxiv_2603_17149.privacyAmplification_conditional_bound`.
-/

public section

namespace Papers.arxiv_2603_17149

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability
open Cslib.Probability.PMF
open scoped NNReal

/-! ### Piling-Up Bias Suppression for `kPPD` and `5PPD` -/

private lemma xor_pmf_true_toReal (q₁ q₂ : PMF Bool) :
    ((q₁.bind fun a ↦ q₂.map (xor a)) true).toReal =
      (q₁ true).toReal * (q₂ false).toReal + (q₁ false).toReal * (q₂ true).toReal := by
  rw [PMF.bind_apply, tsum_bool]
  have h1 : (q₂.map (xor true)) true = q₂ false := by
    rw [PMF.map_apply, tsum_bool]
    simp
  have h2 : (q₂.map (xor false)) true = q₂ true := by
    rw [PMF.map_apply, tsum_bool]
    simp
  rw [h1, h2, ENNReal.toReal_add (ENNReal.mul_ne_top (q₁.apply_ne_top _) (q₂.apply_ne_top _))
    (ENNReal.mul_ne_top (q₁.apply_ne_top _) (q₂.apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, add_comm]

private lemma one_sub_two_mul_xor (q₁ q₂ : PMF Bool) :
    1 - 2 * ((q₁.bind fun a ↦ q₂.map (xor a)) true).toReal =
      (1 - 2 * (q₁ true).toReal) * (1 - 2 * (q₂ true).toReal) := by
  rw [xor_pmf_true_toReal, toReal_false_eq_one_sub q₁, toReal_false_eq_one_sub q₂]
  ring

/-- **Exact piling-up identity for block-`k` purine parity (`main.tex:119`)**: for independent
nucleobases drawn from `p : Fin k → PMF Base`, the signed parity bias `1 - 2 * P(kPPD = true)`
factors as the product of the per-position signed purine biases. -/
theorem purineParity_bias_prod {k : ℕ} (p : Fin k → PMF Base) :
    1 - 2 * (((piFin p).map (purineParity k)) true).toReal =
      ∏ j : Fin k, (1 - 2 * (((p j).map Base.isPurine) true).toReal) := by
  induction k with
  | zero =>
    have hmap : (piFin p).map (purineParity 0) = PMF.pure false := by
      ext b
      simp [piFin, PMF.pure_apply]
    rw [hmap, Fin.prod_univ_zero]
    simp
  | succ k ih =>
    have hmap :
        (piFin p).map (purineParity (k + 1)) =
          ((p 0).map Base.isPurine).bind fun b₀ ↦
            ((piFin fun j ↦ p j.succ).map (purineParity k)).map (xor b₀) := by
      simp only [piFin, PMF.map_bind, PMF.bind_map, PMF.map_comp]
      congr 1
      funext a
      change PMF.map (purineParity (k + 1) ∘ Fin.cons a) (piFin fun j ↦ p j.succ) =
        PMF.map (xor a.isPurine ∘ purineParity k) (piFin fun j ↦ p j.succ)
      congr 1
      funext v
      simp only [Function.comp_apply, purineParity_succ, Fin.cons_zero, Fin.tail_cons]
    rw [hmap, one_sub_two_mul_xor, ih (fun j ↦ p j.succ), Fin.prod_univ_succ]

/-- Exact magnitude of the deviation from `1 / 2` under `purineParity` on independent bases. -/
theorem abs_purineParity_bias_eq {k : ℕ} (p : Fin k → PMF Base) :
    |(((piFin p).map (purineParity k)) true).toReal - 1 / 2| =
      (1 / 2) * ∏ j : Fin k, |1 - 2 * (((p j).map Base.isPurine) true).toReal| := by
  have h1 :
      |(((piFin p).map (purineParity k)) true).toReal - 1 / 2| =
        (1 / 2) * |1 - 2 * (((piFin p).map (purineParity k)) true).toReal| := by
    have hEq :
        (((piFin p).map (purineParity k)) true).toReal - 1 / 2 =
          -(1 / 2) * (1 - 2 * (((piFin p).map (purineParity k)) true).toReal) := by ring
    rw [hEq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [h1, purineParity_bias_prod, Finset.abs_prod]

/-- Exponential bias suppression under `kPPD`: if every base position has purine probability within
`ε` of `1 / 2`, then the output parity bit is within `(2 * ε) ^ k / 2` of `1 / 2`. -/
theorem abs_purineParity_bias_le {k : ℕ} (p : Fin k → PMF Base) {ε : ℝ}
    (hε : ∀ j : Fin k, |(((p j).map Base.isPurine) true).toReal - 1 / 2| ≤ ε) :
    |(((piFin p).map (purineParity k)) true).toReal - 1 / 2| ≤ (2 * ε) ^ k / 2 := by
  rw [abs_purineParity_bias_eq]
  have hterm : ∀ j : Fin k, |1 - 2 * (((p j).map Base.isPurine) true).toReal| ≤ 2 * ε := by
    intro j
    have hrewrite :
        |1 - 2 * (((p j).map Base.isPurine) true).toReal| =
          2 * |(((p j).map Base.isPurine) true).toReal - 1 / 2| := by
      have hEq :
          1 - 2 * (((p j).map Base.isPurine) true).toReal =
            (-2) * ((((p j).map Base.isPurine) true).toReal - 1 / 2) := by ring
      rw [hEq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hrewrite]
    linarith [hε j]
  have hprod :
      ∏ j : Fin k, |1 - 2 * (((p j).map Base.isPurine) true).toReal| ≤ (2 * ε) ^ k := by
    calc ∏ j : Fin k, |1 - 2 * (((p j).map Base.isPurine) true).toReal|
        ≤ ∏ _j : Fin k, (2 * ε) := by
          gcongr with j
          exact hterm j
      _ = (2 * ε) ^ k := by simp
  linarith

/-- Fifth-power bias suppression for `5PPD` (`main.tex:119`): per-base purine bias `ε` is reduced
to at most `16 * ε ^ 5`. -/
theorem abs_fivePPD_bias_le (p : Fin 5 → PMF Base) {ε : ℝ}
    (hε : ∀ j : Fin 5, |(((p j).map Base.isPurine) true).toReal - 1 / 2| ≤ ε) :
    |(((piFin p).map fivePPD) true).toReal - 1 / 2| ≤ 16 * ε ^ 5 := by
  have h := abs_purineParity_bias_le p hε
  calc |(((piFin p).map fivePPD) true).toReal - 1 / 2|
      ≤ (2 * ε) ^ 5 / 2 := h
    _ = 16 * ε ^ 5 := by ring

/-! ### Exact Min-Entropy Formula and Uniform DNA Mask Extraction -/

/-- Exact min-entropy of any Boolean distribution `q : PMF Bool` in terms of its bias from `1 / 2`
(`main.tex:121-122`). -/
theorem minEntropy_bool_eq (q : PMF Bool) :
    minEntropy q = 1 - Real.logb 2 (1 + 2 * |(q true).toReal - 1 / 2|) := by
  set t : ℝ := (q true).toReal
  set b : ℝ := |t - 1 / 2|
  have hmax_pos : (0 : ℝ) < (1 + 2 * b) / 2 := by positivity
  have hmax_eq : max t (1 - t) = (1 + 2 * b) / 2 := by
    rw [max_def]
    split_ifs with h
    · have hle : t - 1 / 2 ≤ 0 := by linarith
      have hb : b = -(t - 1 / 2) := abs_of_nonpos hle
      linarith
    · have hgt : 0 ≤ t - 1 / 2 := by linarith
      have hb : b = t - 1 / 2 := abs_of_nonneg hgt
      linarith
  have hrpow :
      (2 : ℝ) ^ (-(1 - Real.logb 2 (1 + 2 * b))) = (1 + 2 * b) / 2 := by
    rw [neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity), Real.rpow_one]
  apply le_antisymm
  · rcases le_total t (1 - t) with hle | hle
    · have hf : (q false).toReal = (1 + 2 * b) / 2 := by
        rw [toReal_false_eq_one_sub, ← max_eq_right hle, hmax_eq]
      have hsupp : false ∈ q.support := by
        rw [PMF.mem_support_iff]
        intro hzero
        rw [hzero, ENNReal.toReal_zero] at hf
        linarith
      refine (minEntropy_le_surprisal q hsupp).trans_eq ?_
      rw [surprisal, hf, Real.logb_div (by positivity) (by norm_num),
        Real.logb_self_eq_one (by norm_num)]
      ring
    · have ht : (q true).toReal = (1 + 2 * b) / 2 := by
        change t = (1 + 2 * b) / 2
        rw [← max_eq_left hle, hmax_eq]
      have hsupp : true ∈ q.support := by
        rw [PMF.mem_support_iff]
        intro hzero
        rw [hzero, ENNReal.toReal_zero] at ht
        linarith
      refine (minEntropy_le_surprisal q hsupp).trans_eq ?_
      rw [surprisal, ht, Real.logb_div (by positivity) (by norm_num),
        Real.logb_self_eq_one (by norm_num)]
      ring
  · rw [le_minEntropy_iff, hrpow]
    intro a
    cases a
    · rw [toReal_false_eq_one_sub, ← hmax_eq]
      exact le_max_right t (1 - t)
    · change t ≤ (1 + 2 * b) / 2
      rw [← hmax_eq]
      exact le_max_left t (1 - t)

/-- Exact min-entropy of a single `purineParity` output bit from independent DNA bases. -/
theorem minEntropy_purineParity_eq {k : ℕ} (p : Fin k → PMF Base) :
    minEntropy ((piFin p).map (purineParity k)) =
      1 - Real.logb 2 (1 + ∏ j : Fin k, |1 - 2 * (((p j).map Base.isPurine) true).toReal|) := by
  rw [minEntropy_bool_eq, abs_purineParity_bias_eq]
  ring_nf

/-- Min-entropy lower bound for a `5PPD` bit under bounded per-base purine bias `ε`. -/
theorem le_minEntropy_fivePPD (p : Fin 5 → PMF Base) {ε : ℝ}
    (hε : ∀ j : Fin 5, |(((p j).map Base.isPurine) true).toReal - 1 / 2| ≤ ε) :
    1 - Real.logb 2 (1 + 32 * ε ^ 5) ≤ minEntropy ((piFin p).map fivePPD) := by
  rw [minEntropy_bool_eq]
  have hbias : |(((piFin p).map fivePPD) true).toReal - 1 / 2| ≤ 16 * ε ^ 5 :=
    abs_fivePPD_bias_le p hε
  have hlog :
      Real.logb 2 (1 + 2 * |(((piFin p).map fivePPD) true).toReal - 1 / 2|) ≤
        Real.logb 2 (1 + 32 * ε ^ 5) := by
    refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) ?_
    linarith
  linarith

/-- On uniformly random `k`-base DNA blocks (`k ≥ 1`), `purineParity` produces an exact uniform
random bit. -/
theorem purineParity_map_uniform (k : ℕ) (hk : 1 ≤ k) :
    (uniformOfFintype (DnaBlock k)).map (purineParity k) = uniformOfFintype Bool := by
  ext v
  rw [PMF.map_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_bool]
  simp only [uniformOfFintype_apply, card_dnaBlock]
  have hsum :
      ∑ a : DnaBlock k, (if v = purineParity k a then ((4 ^ k : ℕ) : ENNReal)⁻¹ else 0) =
        ((Finset.univ.filter fun a : DnaBlock k ↦ purineParity k a = v).card : ENNReal) *
          ((4 ^ k : ℕ) : ENNReal)⁻¹ := by
    rw [← Finset.sum_filter]
    have hfilt :
        (Finset.univ.filter fun a : DnaBlock k ↦ v = purineParity k a) =
          (Finset.univ.filter fun a : DnaBlock k ↦ purineParity k a = v) := by
      ext a
      simp [eq_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, card_purineParity_eq k hk v]
  have h4 : (4 : ℕ) ^ k = 2 * 2 ^ (2 * k - 1) := by
    have hpow : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [hpow, ← pow_succ']
    congr 1
    omega
  rw [h4, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have hne0 : ((2 ^ (2 * k - 1) : ℕ) : ENNReal) ≠ 0 := by positivity
  have hneTop : ((2 ^ (2 * k - 1) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((2 ^ (2 * k - 1) : ℕ) : ENNReal) * ((2 : ENNReal)⁻¹ * ((2 ^ (2 * k - 1) : ℕ) : ENNReal)⁻¹)
      = (2 : ENNReal)⁻¹ * (((2 ^ (2 * k - 1) : ℕ) : ENNReal) *
          ((2 ^ (2 * k - 1) : ℕ) : ENNReal)⁻¹) := by ring
    _ = (2 : ENNReal)⁻¹ * 1 := by rw [ENNReal.mul_inv_cancel hne0 hneTop]
    _ = (2 : ENNReal)⁻¹ := mul_one _

/-- A uniform DNA block digitized by `purineParity` (`k ≥ 1`) achieves the maximum possible
min-entropy of `1` bit. -/
theorem minEntropy_purineParity_uniform (k : ℕ) (hk : 1 ≤ k) :
    minEntropy ((uniformOfFintype (DnaBlock k)).map (purineParity k)) = 1 := by
  rw [purineParity_map_uniform k hk, minEntropy_uniformOfFintype, Fintype.card_bool]
  norm_num

/-- A uniform 5-base DNA block digitized by `5PPD` achieves min-entropy `1` bit. -/
theorem minEntropy_fivePPD_uniform :
    minEntropy ((uniformOfFintype (DnaBlock 5)).map fivePPD) = 1 :=
  minEntropy_purineParity_uniform 5 (by norm_num)

/-- Min-entropy is superadditive across independent bits (`piFin`): a length-`L` mask of
independent bits has min-entropy at least the sum of the per-bit min-entropies. -/
theorem sum_minEntropy_le_minEntropy_piFin {L : ℕ} (q : Fin L → PMF Bool) :
    ∑ j : Fin L, minEntropy (q j) ≤ minEntropy (piFin q) := by
  rw [le_minEntropy_iff]
  intro v
  rw [piFin_apply, ENNReal.toReal_prod, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr with j
  exact toReal_apply_le_rpow_neg_minEntropy (q j) (v j)

/-- Column-wise `kPPD` assembly (`k ≥ 1`) maps uniformly distributed payload sequences to the exact
uniform distribution on `Cslib.BitString (B * M)`. -/
theorem assembleMaskBits_map_uniform (B M k : ℕ) (hk : 1 ≤ k) :
    (uniformOfFintype (Fin M → DnaDomain B k)).map assembleMaskBits =
      uniformOfFintype (Cslib.BitString (B * M)) := by
  ext w
  rw [PMF.map_apply, tsum_fintype, uniformOfFintype_apply]
  simp only [uniformOfFintype_apply]
  have hsum :
      ∑ p : Fin M → DnaDomain B k,
          (if w = assembleMaskBits p then
            (Fintype.card (Fin M → DnaDomain B k) : ENNReal)⁻¹ else 0) =
        ((Finset.univ.filter fun p : Fin M → DnaDomain B k ↦ assembleMaskBits p = w).card :
          ENNReal) * (Fintype.card (Fin M → DnaDomain B k) : ENNReal)⁻¹ := by
    rw [← Finset.sum_filter]
    have hfilt :
        (Finset.univ.filter fun p : Fin M → DnaDomain B k ↦ w = assembleMaskBits p) =
          (Finset.univ.filter fun p : Fin M → DnaDomain B k ↦ assembleMaskBits p = w) := by
      ext p
      simp [eq_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hfiber :
      (Finset.univ.filter fun p : Fin M → DnaDomain B k ↦ assembleMaskBits p = w).card =
        (2 ^ (2 * k - 1)) ^ (B * M) := by
    have hset :
        (Finset.univ.filter fun p : Fin M → DnaDomain B k ↦ assembleMaskBits p = w) =
          Fintype.piFinset fun m : Fin M ↦
            Fintype.piFinset fun b : Fin B ↦
              Finset.univ.filter fun blk : DnaBlock k ↦
                purineParity k blk = w (finProdFinEquiv (b, m)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro hp m b
        rw [← hp, assembleMaskBits_finProdFinEquiv]
      · intro hp
        ext idx
        obtain ⟨⟨b, m⟩, rfl⟩ := finProdFinEquiv.surjective idx
        rw [assembleMaskBits_finProdFinEquiv]
        exact hp m b
    rw [hset, Fintype.card_piFinset]
    simp only [Fintype.card_piFinset, card_purineParity_eq k hk, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_assoc]
  have hcardDom :
      Fintype.card (Fin M → DnaDomain B k) = 2 ^ (B * M) * (2 ^ (2 * k - 1)) ^ (B * M) := by
    rw [Fintype.card_fun, card_dnaDomain, Fintype.card_fin, ← pow_mul, ← mul_pow]
    have h4 : (4 : ℕ) ^ k = 2 * 2 ^ (2 * k - 1) := by
      have hpow : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [hpow, ← pow_succ']
      congr 1
      omega
    calc 4 ^ (B * k * M) = (4 ^ k) ^ (B * M) := by
          rw [← pow_mul]
          congr 1
          ring
      _ = (2 * 2 ^ (2 * k - 1)) ^ (B * M) := by rw [h4]
  have hcardBits : Fintype.card (Cslib.BitString (B * M)) = 2 ^ (B * M) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hfiber, hcardDom, hcardBits, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
  have hne0 : (((2 ^ (2 * k - 1)) ^ (B * M) : ℕ) : ENNReal) ≠ 0 := by positivity
  have hneTop : (((2 ^ (2 * k - 1)) ^ (B * M) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (((2 ^ (2 * k - 1)) ^ (B * M) : ℕ) : ENNReal) *
        (((2 ^ (B * M) : ℕ) : ENNReal)⁻¹ * (((2 ^ (2 * k - 1)) ^ (B * M) : ℕ) : ENNReal)⁻¹)
      = ((2 ^ (B * M) : ℕ) : ENNReal)⁻¹ *
          ((((2 ^ (2 * k - 1)) ^ (B * M) : ℕ) : ENNReal) *
            (((2 ^ (2 * k - 1)) ^ (B * M) : ℕ) : ENNReal)⁻¹) := by ring
    _ = ((2 ^ (B * M) : ℕ) : ENNReal)⁻¹ * 1 := by rw [ENNReal.mul_inv_cancel hne0 hneTop]
    _ = ((2 ^ (B * M) : ℕ) : ENNReal)⁻¹ := mul_one _

/-- Column-wise `kPPD` assembly (`k ≥ 1`) maps uniform DNA payload pools to the exact uniform
distribution on `BitVec (B * M)`. -/
theorem assembleMaskBitVec_map_uniform (B M k : ℕ) (hk : 1 ≤ k) :
    (uniformOfFintype (Fin M → DnaDomain B k)).map assembleMaskBitVec =
      uniformOfFintype (BitVec (B * M)) := by
  have hcomp :
      (assembleMaskBitVec (B := B) (M := M) (k := k)) =
        Cslib.BitString.equivBitVec ∘ assembleMaskBits := by
    funext p
    exact assembleMaskBitVec_eq_equivBitVec p
  rw [hcomp, ← PMF.map_comp, assembleMaskBits_map_uniform B M k hk]
  exact uniformOfFintype_map_equiv Cslib.BitString.equivBitVec

/-- A column-wise assembled binary mask from `M` uniform `B`-block DNA payloads (`k ≥ 1`) has full
min-entropy `B * M` bits (`main.tex:122`). -/
theorem minEntropy_assembleMaskBitVec_uniform (B M k : ℕ) (hk : 1 ≤ k) :
    minEntropy ((uniformOfFintype (Fin M → DnaDomain B k)).map assembleMaskBitVec) =
      (B * M : ℝ) := by
  rw [assembleMaskBitVec_map_uniform B M k hk, minEntropy_uniformOfFintype,
    Fintype.card_congr Cslib.BitString.equivBitVec.symm]
  have hcard : Fintype.card (Cslib.BitString (B * M)) = 2 ^ (B * M) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_mul]

/-! ### Shannon One-Time Pad Perfect Secrecy and DNA-OTP -/

/-- Canonical `L`-bit One-Time Pad encryption scheme (`Cslib.Crypto.Protocols.PerfectSecrecy.otp`;
`main.tex:73, 86, 91`). -/
noncomputable abbrev dnaOtpScheme (L : ℕ) : EncScheme (BitVec L) (BitVec L) (BitVec L) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp L

/-- Shannon's theorem: the One-Time Pad achieves unconditional perfect secrecy (`main.tex:73, 86`;
recalled directly from `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`). -/
theorem dnaOtp_perfectlySecret (L : ℕ) : (dnaOtpScheme L).PerfectlySecret :=
  otp_perfectlySecret L

/-- Every message encrypted under the One-Time Pad induces the exact uniform ciphertext
distribution (`Cslib.Crypto.Protocols.PerfectSecrecy.otp_ciphertextDist_eq_uniform`). -/
theorem dnaOtp_ciphertextDist_uniform (L : ℕ) (m : BitVec L) :
    (dnaOtpScheme L).ciphertextDist m = uniformOfFintype (BitVec L) :=
  otp_ciphertextDist_eq_uniform L m

/-- Shannon's key-length necessity bound (`main.tex:73, 86`: the shared random key must be at least
as large as the message space; recalled from `EncScheme.perfectlySecret_keySpace_ge`). -/
theorem dnaOtp_keySpace_ge.{u} {M K C : Type u} [Finite K] (scheme : EncScheme M K C)
    (h : scheme.PerfectlySecret) : Nat.card M ≤ Nat.card K :=
  EncScheme.perfectlySecret_keySpace_ge scheme h

/-- End-to-end DNA-synchronized One-Time Pad encryption scheme: generates a `(B * M)`-bit secret
mask by drawing `M` random `B`-block DNA payloads of length `k` and applying column-wise `kPPD`,
then XOR-encrypting the message (`main.tex:86, 91, 119, 212`). -/
noncomputable def dnaBlockOtpScheme (B M k : ℕ) :
    EncScheme (BitVec (B * M)) (BitVec (B * M)) (BitVec (B * M)) :=
  EncScheme.ofPure
    ((uniformOfFintype (Fin M → DnaDomain B k)).map assembleMaskBitVec)
    (· ^^^ ·)
    (· ^^^ ·)
    fun key msg ↦ by simp [xor_cancel_left]

/-- For every `k ≥ 1` and message `m`, encrypting `m` under `dnaBlockOtpScheme B M k` yields the
exact uniform ciphertext distribution over `BitVec (B * M)`. -/
theorem dnaBlockOtpScheme_ciphertextDist_uniform (B M k : ℕ) (hk : 1 ≤ k) (m : BitVec (B * M)) :
    (dnaBlockOtpScheme B M k).ciphertextDist m = uniformOfFintype (BitVec (B * M)) := by
  have hgen : (dnaBlockOtpScheme B M k).gen = uniformOfFintype (BitVec (B * M)) := by
    unfold dnaBlockOtpScheme
    exact assembleMaskBitVec_map_uniform B M k hk
  have hdist :
      (dnaBlockOtpScheme B M k).ciphertextDist m =
        (uniformOfFintype (BitVec (B * M))).bind fun key ↦ PMF.pure (key ^^^ m) := by
    rw [EncScheme.ciphertextDist, hgen]
    rfl
  have hperm :
      (fun key : BitVec (B * M) ↦ PMF.pure (key ^^^ m)) = PMF.pure ∘ ⇑(Equiv.xor m) :=
    congrArg (PMF.pure ∘ ·) xor_right_eq
  rw [hdist, hperm, PMF.bind_pure_comp, uniformOfFintype_map_equiv]

/-- Unconditional perfect secrecy of the DNA-synchronized `kPPD` One-Time Pad
(`main.tex:73, 86`). -/
theorem dnaBlockOtpScheme_perfectlySecret (B M k : ℕ) (hk : 1 ≤ k) :
    (dnaBlockOtpScheme B M k).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ ↦
    (dnaBlockOtpScheme_ciphertextDist_uniform B M k hk m₀).trans
      (dnaBlockOtpScheme_ciphertextDist_uniform B M k hk m₁).symm

/-- Unconditional perfect secrecy for the paper's `14`-domain `5PPD` DNA-OTP protocol
(`main.tex:110, 119, 212`). -/
theorem dnaFivePPDOtp_perfectlySecret (M : ℕ) :
    (dnaBlockOtpScheme 14 M 5).PerfectlySecret :=
  dnaBlockOtpScheme_perfectlySecret 14 M 5 (by norm_num)

/-! ### Privacy Amplification via Two-Universal Hashing (`main.tex:138`) -/

/-- **Privacy amplification against partial key leakage (`main.tex:138`)**: if conditioned on Eve's
adversarial side information every conditional distribution of the shared DNA key is a
`(k, ε)`-source, hashing with an independent public two-universal seed produces a key within
statistical distance `ε + √(|Output| · 2⁻ᵏ) / 2` of uniform, even given the side information and
seed (recalled from `Cslib.Probability.IsTwoUniversal.leftover_hash_conditional_of_isSource`). -/
theorem privacyAmplification_conditional_bound
    {Seed Input Output Side : Type*} [Fintype Seed] [Fintype Input] [Fintype Output]
    [Nonempty Output] [Fintype Side]
    {seed : PMF Seed} {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    (side : PMF Side) {source : Side → PMF Input} {k : ℝ} {ε : ℝ≥0}
    (hsource : ∀ info ∈ side.support, IsSource (source info) k ε) :
    dist (side.bind fun info ↦ (seededHash seed (source info) hash).map (info, ·))
        (side.bind fun info ↦
          (seed.bind fun s ↦ (PMF.uniformOfFintype Output).map (s, ·)).map (info, ·)) ≤
      ε + Real.sqrt (Fintype.card Output * 2 ^ (-k)) / 2 :=
  hhash.leftover_hash_conditional_of_isSource side hsource

/-- **Privacy amplification entropy-loss bound (`main.tex:138`)**: if a DNA mask distribution is a
`(k, ε)`-source with `log₂ |Output| + 2 log₂ (1 / δ) ≤ k`, two-universal hashing yields a key within
statistical distance `ε + δ / 2` of uniform. -/
theorem privacyAmplification_entropy_loss
    {Seed Input Output : Type*} [Fintype Seed] [Fintype Input] [Fintype Output] [Nonempty Output]
    {seed : PMF Seed} {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    {source : PMF Input} {k : ℝ} {ε : ℝ≥0} (hsource : IsSource source k ε)
    {δ : ℝ} (hδ : 0 < δ)
    (hk : Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 δ⁻¹ ≤ k) :
    dist (seededHash seed source hash)
        (seed.bind fun s ↦ (PMF.uniformOfFintype Output).map (s, ·)) ≤ ε + δ / 2 :=
  hhash.leftover_hash_of_isSource_of_logb_le hsource hδ hk

/-! ### Non-Degenerate Intended-Domain Witness for Biased Synthesis -/

/-- A non-uniform nucleobase distribution (`60%` purines: `P(A) = P(G) = 3/10`,
`P(C) = P(T) = 2/10`) modeling biased degenerate DNA synthesis (`main.tex:118`). -/
noncomputable def biasedBasePMF : PMF Base :=
  PMF.ofFintype
    (fun b : Base ↦ match b with
      | .A => ENNReal.ofReal (3 / 10)
      | .G => ENNReal.ofReal (3 / 10)
      | .C => ENNReal.ofReal (2 / 10)
      | .T => ENNReal.ofReal (2 / 10))
    (by
      rw [Base.sum_univ]
      repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Concrete witness: under `60%` purine synthesis bias (`ε = 1 / 10`), `5PPD` suppresses the bit
bias from `0.1` down to at most `16 * (1 / 10) ^ 5 = 0.00016`. -/
theorem biasedFivePPD_witness :
    |(((piFin fun _ : Fin 5 ↦ biasedBasePMF).map fivePPD) true).toReal - 1 / 2| ≤
      16 * (1 / 10 : ℝ) ^ 5 := by
  refine abs_fivePPD_bias_le (fun _ ↦ biasedBasePMF) fun _ ↦ ?_
  have hpur : ((biasedBasePMF.map Base.isPurine) true).toReal = 3 / 5 := by
    rw [PMF.map_apply, tsum_fintype, Base.sum_univ]
    simp only [Base.isPurine_A, Base.isPurine_C, Base.isPurine_G, Base.isPurine_T,
      ↓reduceIte, Bool.true_eq_false, add_zero, biasedBasePMF, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hpur]
  norm_num

end Papers.arxiv_2603_17149

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2604_03831.Defs
public import Papers.arxiv_2604_03831.TermLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_03831.GaussianMatrixNorm

/-!
# Lemma 2.6: Sharp Quadratic Cross-Term Bound with Literal Constant `4`

Proves **Lemma 2.6** (`lemma:fourth-term`, `main.tex:251-254`) of *SVD Provably Denoises Nearest
Neighbor Data* (`arXiv:2604.03831`) with the paper's exact literal constant `4` and probability at
least `1 - 1 / (2 n²)` for every even `n = 2m ≥ 2`, `d ≤ n`, `1 ≤ k ≤ min d m`, and
`rank(B^{(2)}[1, m]) = k`, unconditionally under standard Lean axioms.

The proof combines:
* The exact quadratic projection identity `⟪w, (P_U - P_V) w⟫ = -‖(P_U - P_V) w‖²` for `w ∈ V`;
* Orthogonal invariance of standard Gaussian matrices (`orthConjEquiv`) to pass to SVD coordinates
  of `B^{(2)}[1, m]`;
* A deterministic 3-block perturbation inequality (`three_block_perturbation_bound`) decomposing
  the rotated noise matrix `G` into the three disjoint blocks `(block11, block21, blockR)` and
  bounding `s_{k+1}(B₂ + E) ≤ σ ‖blockR G‖` via Weyl's inequality;
* Joint Gaussian concentration (`stdGaussian_three_block_opNorm_tail`) and sharp numerical
  calibration (`three_block_mean_plus_dev_lt`) using exact Gamma-recurrence χ-mean bounds for
  `1 ≤ m ≤ 9` and Cauchy--Schwarz for `m ≥ 10`.
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD Real Set Filter
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Section 1: Numerical Calibration (`1 ≤ m ≤ 9` Exact Recurrence + `m ≥ 10` Asymptotic) -/

section NumericalCalibration

/-- `10000`-scaled upper bound on `gaussianNormMean k` computed via exact integer recurrence. -/
private def eChi10k : ℕ → ℕ
  | 0 => 0
  | 1 => 7980
  | 2 => 12540
  | k + 3 => ((k + 2) * eChi10k (k + 1) + k) / (k + 1)

private theorem eChi10k_mono_le18 :
    ∀ x y : Fin 19, x.1 ≤ y.1 → eChi10k x.1 ≤ eChi10k y.1 := by
  decide

private theorem gaussianNormMean_le_eChi10k (k : ℕ) :
    gaussianNormMean k ≤ (eChi10k k : ℝ) / 10000 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      have h0 : gaussianNormMean 0 = 0 := by
        have hle := gaussianNormMean_le_sqrt 0
        have hnn := gaussianNormMean_nonneg 0
        simp only [Nat.cast_zero, Real.sqrt_zero] at hle
        linarith
      simp [eChi10k, h0]
    | 1 =>
      rw [gaussianNormMean_one]
      have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
      have hsq : 2 / π ≤ ((eChi10k 1 : ℝ) / 10000) ^ 2 := by
        rw [div_le_iff₀ Real.pi_pos]
        simp only [eChi10k, Nat.cast_ofNat]
        nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num [eChi10k]))
    | 2 =>
      rw [gaussianNormMean_two]
      have hpi : π < (3.1416 : ℝ) := Real.pi_lt_d4
      have hsq : π / 2 ≤ ((eChi10k 2 : ℝ) / 10000) ^ 2 := by
        simp only [eChi10k, Nat.cast_ofNat]
        nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num [eChi10k]))
    | k + 3 =>
      rw [gaussianNormMean_add_two (by omega : 1 ≤ k + 1)]
      have hrec := ih (k + 1) (by omega)
      have hmul : (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) * gaussianNormMean (k + 1) ≤
          (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) * ((eChi10k (k + 1) : ℝ) / 10000) :=
        mul_le_mul_of_nonneg_left hrec (by positivity)
      refine hmul.trans ?_
      have hnat : (k + 2) * eChi10k (k + 1) ≤ (k + 1) * eChi10k (k + 3) := by
        simp only [eChi10k]
        have hpos : 0 < k + 1 := Nat.succ_pos k
        have hmod := Nat.div_add_mod ((k + 2) * eChi10k (k + 1) + k) (k + 1)
        have hlt := Nat.mod_lt ((k + 2) * eChi10k (k + 1) + k) hpos
        omega
      have hreal : (((k + 2 : ℕ) : ℝ) * (eChi10k (k + 1) : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) * (eChi10k (k + 3) : ℝ) := by exact_mod_cast hnat
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10000)]
      push_cast at hreal ⊢
      nlinarith

/-- `10000`-scaled upper bound on expected spectral norm of an `a × b` standard Gaussian matrix. -/
private def eOp10k (a b : ℕ) : ℕ :=
  if a = 0 ∨ b = 0 then 0
  else if a * b ≤ 18 then min (eChi10k (a * b)) (eChi10k a + eChi10k b)
  else eChi10k a + eChi10k b

private theorem integral_spectralOpNorm_le_eOp10k {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (ha18 : a' ≤ 18) (hb18 : b' ≤ 18) :
    ∫ y : EuclideanSpace ℝ (Fin a × Fin b), spectralOpNorm (vecToMatrix y)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin a × Fin b))) ≤
      (eOp10k a' b' : ℝ) / 10000 := by
  by_cases hz : a = 0 ∨ b = 0
  · have hzero : ∀ y : EuclideanSpace ℝ (Fin a × Fin b), spectralOpNorm (vecToMatrix y) = 0 := by
      intro y; rw [spectralOpNorm_def]; have : min a b = 0 := by omega
      simp [this]
    simp_rw [hzero, integral_zero]
    positivity
  · push Not at hz
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hnot : ¬ (a' = 0 ∨ b' = 0) := by omega
    have hmono : ∀ {x y : ℕ}, x ≤ y → y ≤ 18 → (eChi10k x : ℝ) ≤ (eChi10k y : ℝ) :=
      fun {x y} hxy hy18 ↦ by
        exact_mod_cast eChi10k_mono_le18 ⟨x, by omega⟩ ⟨y, by omega⟩ hxy
    have hadd : ∫ y : EuclideanSpace ℝ (Fin a × Fin b), spectralOpNorm (vecToMatrix y)
          ∂(stdGaussian _) ≤ ((eChi10k a' + eChi10k b' : ℕ) : ℝ) / 10000 := by
      have h1 := integral_spectralOpNorm_stdGaussian_le_normMean_add ha1 hb1
      have h2 := (gaussianNormMean_le_eChi10k a).trans
        (div_le_div_of_nonneg_right (hmono ha ha18) (by norm_num : (0 : ℝ) ≤ 10000))
      have h3 := (gaussianNormMean_le_eChi10k b).trans
        (div_le_div_of_nonneg_right (hmono hb hb18) (by norm_num : (0 : ℝ) ≤ 10000))
      push_cast; linarith
    simp only [eOp10k, hnot, ↓reduceIte]
    split_ifs with hmul18
    · have hmul : ∫ y : EuclideanSpace ℝ (Fin a × Fin b), spectralOpNorm (vecToMatrix y)
            ∂(stdGaussian _) ≤ (eChi10k (a' * b') : ℝ) / 10000 := by
        have h1 := integral_spectralOpNorm_stdGaussian_le_normMean_mul a b
        have h2 := (gaussianNormMean_le_eChi10k (a * b)).trans
          (div_le_div_of_nonneg_right (hmono (Nat.mul_le_mul ha hb) hmul18)
            (by norm_num : (0 : ℝ) ≤ 10000))
        exact h1.trans h2
      rw [Nat.cast_min, le_div_iff₀ (by norm_num : (0 : ℝ) < 10000), le_min_iff]
      exact ⟨(le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp hmul,
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp (by simpa using hadd)⟩
    · exact hadd

/-- `10000`-scaled upper bound on `log (2 * (2 * m)²)` for `1 ≤ m ≤ 9`. -/
private def log2n2_10k : ℕ → ℕ
  | 1 => 20795
  | 2 => 34658
  | 3 => 42839
  | 4 => 48521
  | 5 => 53142
  | 6 => 56702
  | 7 => 59751
  | 8 => 62384
  | 9 => 64884
  | _ => 0

private theorem log_two_mul_sq_le_log2n2_10k {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) :
    Real.log (2 * ((2 * m : ℕ) : ℝ) ^ 2) ≤ (log2n2_10k m : ℝ) / 10000 := by
  have hl2 : Real.log 2 ≤ 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have hl3 : Real.log 3 ≤ (3 * (693148 / 1000000 : ℝ) + 1 / 8) / 2 := by
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hdiv : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    rw [Real.log_div (by norm_num) (by norm_num), h9, h8] at hdiv
    linarith
  have hl5 : Real.log 5 ≤ (7 / 3 : ℝ) * (693148 / 1000000) := by
    have h125 : Real.log (5 ^ (3 : ℕ) : ℝ) ≤ Real.log (2 ^ (7 : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h125
    push_cast at h125; linarith
  have hl7 : Real.log 7 ≤
      (4 * (693148 / 1000000 : ℝ) + (3 * (693148 / 1000000) + 1 / 8) / 2 + 1 / 48) / 2 := by
    have h49 : Real.log 49 = 2 * Real.log 7 := by
      rw [show (49 : ℝ) = 7 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h48 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
      rw [show (48 : ℝ) = 2 ^ (4 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    have hdiv : Real.log (49 / 48 : ℝ) ≤ 1 / 48 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49 / 48)]
    rw [Real.log_div (by norm_num) (by norm_num), h49, h48] at hdiv
    linarith
  interval_cases m <;> simp only [log2n2_10k]
  · rw [show 2 * ((2 * 1 : ℕ) : ℝ) ^ 2 = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  · rw [show 2 * ((2 * 2 : ℕ) : ℝ) ^ 2 = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  · rw [show 2 * ((2 * 3 : ℕ) : ℝ) ^ 2 = 2 ^ (3 : ℕ) * 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith
  · rw [show 2 * ((2 * 4 : ℕ) : ℝ) ^ 2 = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  · rw [show 2 * ((2 * 5 : ℕ) : ℝ) ^ 2 = 2 ^ (3 : ℕ) * 5 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith
  · rw [show 2 * ((2 * 6 : ℕ) : ℝ) ^ 2 = 2 ^ (5 : ℕ) * 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith
  · rw [show 2 * ((2 * 7 : ℕ) : ℝ) ^ 2 = 2 ^ (3 : ℕ) * 7 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith
  · rw [show 2 * ((2 * 8 : ℕ) : ℝ) ^ 2 = 2 ^ (9 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  · rw [show 2 * ((2 * 9 : ℕ) : ℝ) ^ 2 = 2 ^ (3 : ℕ) * 3 ^ (4 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith

/-- `10000`-scaled lower bound on `√(2 * m)` for `1 ≤ m ≤ 9`. -/
private def sLo10k : ℕ → ℕ
  | 1 => 14142
  | 2 => 20000
  | 3 => 24494
  | 4 => 28284
  | 5 => 31622
  | 6 => 34641
  | 7 => 37416
  | 8 => 40000
  | 9 => 42426
  | _ => 0

private theorem sLo10k_le_sqrt {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) :
    (sLo10k m : ℝ) / 10000 ≤ √((2 * m : ℕ) : ℝ) := by
  have hsq : ((sLo10k m : ℝ) / 10000) ^ 2 ≤ ((2 * m : ℕ) : ℝ) := by
    interval_cases m <;> norm_num [sLo10k]
  exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Pure `ℕ`-decidable finite verification covering all 45 pairs `(m, k)` with
`1 ≤ m ≤ 9` and `1 ≤ k ≤ m`. -/
private def smallCheckPair (m k : ℕ) : Bool :=
  let n := 2 * m
  let E1 := eOp10k k k
  let E2 := eOp10k (n - k) k
  let ER := eOp10k n (m - k)
  let Lc := if k < m then 2 else 1
  let Lt := Lc * 2 * log2n2_10k m * 10000
  let S1 := 7 * E1 + E2 + 7 * ER
  let R1 := 28 * sLo10k m
  let S0 := 7 * E2 + 2 * ER
  let R0 := 16 * sLo10k m
  decide (S1 < R1 ∧ 49 * Lt < (R1 - S1) ^ 2 ∧ S0 < R0 ∧ 4 * Lt < (R0 - S0) ^ 2)

private theorem smallCheck_all :
    ∀ m : Fin 9, ∀ k : Fin (m.1 + 1), smallCheckPair (m.1 + 1) (k.1 + 1) = true := by
  decide

/-- Core Lemma 2.6 numerical bound: for every `m ≥ 1`, `d ≤ 2m`, `1 ≤ k ≤ min d m`, and
`0 < r ≤ 1`,
`r * E1 + √(r * (1 - r)) * E2 + √r * (ER + √(Lc * 2 * log(2 * (2m)²))) < 4 * √(2m)`. -/
private theorem three_block_mean_plus_dev_lt {d m k : ℕ} (hm : 1 ≤ m) (hd : d ≤ 2 * m)
    (hk1 : 1 ≤ k) (hkm : k ≤ min d m) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let E1 := ∫ y, spectralOpNorm (vecToMatrix y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k × Fin k)))
    let E2 := ∫ y, spectralOpNorm (vecToMatrix y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin (d - k) × Fin k)))
    let ER := ∫ y, spectralOpNorm (vecToMatrix y)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d × Fin (m - k))))
    let Lc : ℝ := if k < m then 2 else 1
    r * E1 + √(r * (1 - r)) * E2 +
        √r * (ER + √(Lc * (2 * Real.log (2 * ((2 * m : ℕ) : ℝ) ^ 2)))) <
      4 * √((2 * m : ℕ) : ℝ) := by
  intro E1 E2 ER Lc
  have hE1_nn : 0 ≤ E1 := integral_nonneg fun _ ↦ spectralOpNorm_nonneg _
  have hE2_nn : 0 ≤ E2 := integral_nonneg fun _ ↦ spectralOpNorm_nonneg _
  have hER_nn : 0 ≤ ER := integral_nonneg fun _ ↦ spectralOpNorm_nonneg _
  have hLc_pos : 0 < Lc := by dsimp only [Lc]; split_ifs <;> norm_num
  have hlog_nn : 0 ≤ Real.log (2 * ((2 * m : ℕ) : ℝ) ^ 2) :=
    Real.log_nonneg (by
      have : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
      nlinarith)
  set B : ℝ := ER + √(Lc * (2 * Real.log (2 * ((2 * m : ℕ) : ℝ) ^ 2)))
  have hB_nn : 0 ≤ B := by positivity
  -- Eliminate `r ∈ (0, 1]` via AM-GM:
  have ham1 : √(r * (1 - r)) ≤ (1 / 7) * r + (7 / 4) * (1 - r) := by
    have hsq : r * (1 - r) ≤ ((1 / 7) * r + (7 / 4) * (1 - r)) ^ 2 := by
      have hid : ((1 / 7 : ℝ) * r + (7 / 4) * (1 - r)) ^ 2 - r * (1 - r) =
          ((1 / 7 : ℝ) * r - (7 / 4) * (1 - r)) ^ 2 := by ring
      linarith [sq_nonneg ((1 / 7 : ℝ) * r - (7 / 4) * (1 - r))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  have ham2 : √r ≤ r + (1 / 2) * (1 - r) := by
    have hsq : r ≤ (r + (1 / 2) * (1 - r)) ^ 2 := by
      have hid : (r + (1 / 2 : ℝ) * (1 - r)) ^ 2 - r = ((1 / 2 : ℝ) * (1 - r)) ^ 2 := by ring
      linarith [sq_nonneg ((1 / 2 : ℝ) * (1 - r))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  have hlin : r * E1 + √(r * (1 - r)) * E2 + √r * B ≤
      r * (E1 + (1 / 7) * E2 + B) + (1 - r) * ((7 / 4) * E2 + (1 / 2) * B) := by
    have h1 := mul_le_mul_of_nonneg_right ham1 hE2_nn
    have h2 := mul_le_mul_of_nonneg_right ham2 hB_nn
    linarith
  suffices hboth : E1 + (1 / 7) * E2 + B < 4 * √((2 * m : ℕ) : ℝ) ∧
      (7 / 4) * E2 + (1 / 2) * B < 4 * √((2 * m : ℕ) : ℝ) by
    refine hlin.trans_lt ?_
    have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    nlinarith only [hboth.1, hboth.2, hr0, h1mr]
  have hk_le_m : k ≤ m := le_trans hkm (Nat.min_le_right d m)
  have hkd : k ≤ d := le_trans hkm (Nat.min_le_left d m)
  by_cases hm9 : m ≤ 9
  · let mFin : Fin 9 := ⟨m - 1, by omega⟩
    let kFin : Fin (mFin.1 + 1) := ⟨k - 1, by dsimp only [mFin]; omega⟩
    have hchk := smallCheck_all mFin kFin
    have hm_eq : mFin.1 + 1 = m := by dsimp only [mFin]; omega
    have hk_eq : kFin.1 + 1 = k := by dsimp only [kFin]; omega
    simp only [smallCheckPair, hm_eq, hk_eq, decide_eq_true_eq] at hchk
    obtain ⟨hS1_lt, hV1_sq, hS0_lt, hV0_sq⟩ := hchk
    have hE1_le : E1 ≤ (eOp10k k k : ℝ) / 10000 :=
      integral_spectralOpNorm_le_eOp10k le_rfl le_rfl (by omega) (by omega)
    have hE2_le : E2 ≤ (eOp10k (2 * m - k) k : ℝ) / 10000 :=
      integral_spectralOpNorm_le_eOp10k (by omega) le_rfl (by omega) (by omega)
    have hER_le : ER ≤ (eOp10k (2 * m) (m - k) : ℝ) / 10000 :=
      integral_spectralOpNorm_le_eOp10k hd le_rfl (by omega) (by omega)
    have hlog_le : Real.log (2 * ((2 * m : ℕ) : ℝ) ^ 2) ≤ (log2n2_10k m : ℝ) / 10000 :=
      log_two_mul_sq_le_log2n2_10k hm hm9
    have hsLo : (sLo10k m : ℝ) / 10000 ≤ √((2 * m : ℕ) : ℝ) := sLo10k_le_sqrt hm hm9
    set LcN : ℕ := if k < m then 2 else 1
    have hLc_cast : Lc = (LcN : ℝ) := by dsimp only [Lc, LcN]; split_ifs <;> norm_num
    set dev : ℝ := √(Lc * (2 * Real.log (2 * ((2 * m : ℕ) : ℝ) ^ 2)))
    have hdev_nn : 0 ≤ dev := Real.sqrt_nonneg _
    have hdev_sq : dev ^ 2 ≤ (LcN : ℝ) * 2 * (log2n2_10k m : ℝ) / 10000 := by
      dsimp only [dev]
      rw [Real.sq_sqrt (by positivity), hLc_cast]
      have hLnn : 0 ≤ (LcN : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ (LcN : ℝ) * 2 by positivity)
      linarith
    set A1 : ℝ := (28 * (sLo10k m : ℝ) -
      (7 * (eOp10k k k : ℝ) + (eOp10k (2 * m - k) k : ℝ) +
        7 * (eOp10k (2 * m) (m - k) : ℝ))) / 10000
    set A0 : ℝ := (16 * (sLo10k m : ℝ) -
      (7 * (eOp10k (2 * m - k) k : ℝ) + 2 * (eOp10k (2 * m) (m - k) : ℝ))) / 10000
    have hS1_real : ((7 * eOp10k k k + eOp10k (2 * m - k) k +
        7 * eOp10k (2 * m) (m - k) : ℕ) : ℝ) < ((28 * sLo10k m : ℕ) : ℝ) := by
      exact_mod_cast hS1_lt
    have hV1_real : ((49 * (LcN * 2 * log2n2_10k m * 10000) : ℕ) : ℝ) <
        (((28 * sLo10k m - (7 * eOp10k k k + eOp10k (2 * m - k) k +
          7 * eOp10k (2 * m) (m - k)) : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hV1_sq
    have hS0_real : ((7 * eOp10k (2 * m - k) k + 2 * eOp10k (2 * m) (m - k) : ℕ) : ℝ) <
        ((16 * sLo10k m : ℕ) : ℝ) := by exact_mod_cast hS0_lt
    have hV0_real : ((4 * (LcN * 2 * log2n2_10k m * 10000) : ℕ) : ℝ) <
        (((16 * sLo10k m - (7 * eOp10k (2 * m - k) k +
          2 * eOp10k (2 * m) (m - k)) : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hV0_sq
    rw [Nat.cast_sub hS1_lt.le] at hV1_real
    rw [Nat.cast_sub hS0_lt.le] at hV0_real
    push_cast at hS1_real hV1_real hS0_real hV0_real
    have hA1_pos : 0 < A1 := by dsimp only [A1]; linarith only [hS1_real]
    have hA0_pos : 0 < A0 := by dsimp only [A0]; linarith only [hS0_real]
    have hsq1 : (7 * dev) ^ 2 < A1 ^ 2 := by
      have h1 : 49 * (LcN : ℝ) * 2 * (log2n2_10k m : ℝ) / 10000 < A1 ^ 2 := by
        have hA1_eq : (28 * (sLo10k m : ℝ) -
            (7 * (eOp10k k k : ℝ) + (eOp10k (2 * m - k) k : ℝ) +
              7 * (eOp10k (2 * m) (m - k) : ℝ))) = 10000 * A1 := by dsimp only [A1]; ring
        rw [hA1_eq] at hV1_real
        nlinarith only [hV1_real]
      nlinarith only [hdev_sq, h1]
    have hsq0 : (2 * dev) ^ 2 < A0 ^ 2 := by
      have h0 : 4 * (LcN : ℝ) * 2 * (log2n2_10k m : ℝ) / 10000 < A0 ^ 2 := by
        have hA0_eq : (16 * (sLo10k m : ℝ) -
            (7 * (eOp10k (2 * m - k) k : ℝ) + 2 * (eOp10k (2 * m) (m - k) : ℝ))) =
            10000 * A0 := by dsimp only [A0]; ring
        rw [hA0_eq] at hV0_real
        nlinarith only [hV0_real]
      nlinarith only [hdev_sq, h0]
    have h7dev : 7 * dev < A1 := by nlinarith only [hsq1, hA1_pos, hdev_nn]
    have h2dev : 2 * dev < A0 := by nlinarith only [hsq0, hA0_pos, hdev_nn]
    constructor
    · dsimp only [B, A1] at h7dev ⊢; linarith only [hE1_le, hE2_le, hER_le, hsLo, h7dev]
    · dsimp only [B, A0] at h2dev ⊢; linarith only [hE2_le, hER_le, hsLo, h2dev]
  · -- Universal asymptotic branch `m ≥ 10` (`n = 2m ≥ 20`) via plain `√` + Cauchy--Schwarz:
    set nR : ℝ := ((2 * m : ℕ) : ℝ)
    have hn_ge20 : (20 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast (by omega : 20 ≤ 2 * m)
    have hn_pos : 0 < nR := by linarith
    have hlog_bound : Real.log (2 * nR ^ 2) ≤ (34 / 100 : ℝ) * nR := by
      have hsplit : Real.log (2 * nR ^ 2) = Real.log 800 + 2 * Real.log (nR / 20) := by
        rw [show 2 * nR ^ 2 = 800 * (nR / 20) ^ 2 by ring,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      have hl2 : Real.log 2 ≤ 69315 / 100000 := by linarith [Real.log_two_lt_d9]
      have hl5 : Real.log 5 ≤ (7 / 3 : ℝ) * (69315 / 100000) := by
        have h125 : Real.log (5 ^ (3 : ℕ) : ℝ) ≤ Real.log (2 ^ (7 : ℕ) : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow, Real.log_pow] at h125
        push_cast at h125; linarith
      have hl800 : Real.log 800 ≤ 671 / 100 := by
        rw [show (800 : ℝ) = 2 ^ (5 : ℕ) * 5 ^ (2 : ℕ) by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
        push_cast; linarith
      have hln20 : Real.log (nR / 20) ≤ nR / 20 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      linarith
    have hLc_le2 : Lc ≤ 2 := by dsimp only [Lc]; split_ifs <;> norm_num
    have hdev_le : √(Lc * (2 * Real.log (2 * nR ^ 2))) ≤ (117 / 100 : ℝ) * √nR := by
      have hsq : Lc * (2 * Real.log (2 * nR ^ 2)) ≤ ((117 / 100 : ℝ) * √nR) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        have : Lc * (2 * Real.log (2 * nR ^ 2)) ≤ 2 * (2 * ((34 / 100 : ℝ) * nR)) := by
          nlinarith only [hLc_le2, hLc_pos, hlog_bound, hlog_nn]
        linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hE1_le : E1 ≤ 2 * √(k : ℝ) := by
      have h := integral_spectralOpNorm_stdGaussian_le_sqrt_add k k; linarith
    have hE2_le : E2 ≤ √((2 * m - k : ℕ) : ℝ) + √(k : ℝ) := by
      refine (integral_spectralOpNorm_stdGaussian_le_sqrt_add (d - k) k).trans ?_
      have : ((d - k : ℕ) : ℝ) ≤ ((2 * m - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : d - k ≤ 2 * m - k)
      linarith [Real.sqrt_le_sqrt this]
    have hER_le : ER ≤ √nR + √((m - k : ℕ) : ℝ) := by
      refine (integral_spectralOpNorm_stdGaussian_le_sqrt_add d (m - k)).trans ?_
      have : (d : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hd
      linarith [Real.sqrt_le_sqrt this]
    have hsn_pos : 0 < √nR := Real.sqrt_pos.mpr hn_pos
    have h2m_sub : ((2 * m - k : ℕ) : ℝ) + (k : ℝ) = nR := by
      dsimp only [nR]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hm_sub : ((m - k : ℕ) : ℝ) + (k : ℝ) = nR / 2 := by
      dsimp only [nR]; rw [Nat.cast_sub hk_le_m]; push_cast; ring
    constructor
    · have hcs1 : (15 / 7 : ℝ) * √(k : ℝ) + √((m - k : ℕ) : ℝ) ≤ (1171 / 700 : ℝ) * √nR := by
        have hsq : ((15 / 7 : ℝ) * √(k : ℝ) + √((m - k : ℕ) : ℝ)) ^ 2 ≤
            ((1171 / 700 : ℝ) * √nR) ^ 2 := by
          have h1 : ((15 / 7 : ℝ) * √(k : ℝ) + √((m - k : ℕ) : ℝ)) ^ 2 ≤
              ((15 / 7 : ℝ) ^ 2 + 1) * (√(k : ℝ) ^ 2 + √((m - k : ℕ) : ℝ) ^ 2) := by
            nlinarith [sq_nonneg (√(k : ℝ) - (15 / 7 : ℝ) * √((m - k : ℕ) : ℝ))]
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at h1
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          nlinarith only [h1, hm_sub, hn_pos]
        have hnn : 0 ≤ (15 / 7 : ℝ) * √(k : ℝ) + √((m - k : ℕ) : ℝ) := by positivity
        nlinarith only [hsq, hnn, hsn_pos]
      have hdk_le : √((2 * m - k : ℕ) : ℝ) ≤ √nR :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp only [B]
      linarith only [hE1_le, hE2_le, hER_le, hdev_le, hcs1, hdk_le, hsn_pos]
    · have hcs2 : √((2 * m - k : ℕ) : ℝ) + √(k : ℝ) ≤ (1415 / 1000 : ℝ) * √nR := by
        have hsq : (√((2 * m - k : ℕ) : ℝ) + √(k : ℝ)) ^ 2 ≤ ((1415 / 1000 : ℝ) * √nR) ^ 2 := by
          have h1 : (√((2 * m - k : ℕ) : ℝ) + √(k : ℝ)) ^ 2 ≤
              2 * (√((2 * m - k : ℕ) : ℝ) ^ 2 + √(k : ℝ) ^ 2) := by
            nlinarith [sq_nonneg (√((2 * m - k : ℕ) : ℝ) - √(k : ℝ))]
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at h1
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          nlinarith only [h1, h2m_sub, hn_pos]
        have hnn : 0 ≤ √((2 * m - k : ℕ) : ℝ) + √(k : ℝ) := by positivity
        nlinarith only [hsq, hnn, hsn_pos]
      have hmk_le : √((m - k : ℕ) : ℝ) ≤ (708 / 1000 : ℝ) * √nR := by
        have hsq : ((m - k : ℕ) : ℝ) ≤ ((708 / 1000 : ℝ) * √nR) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          nlinarith only [hm_sub, hn_pos, Nat.cast_nonneg (α := ℝ) k]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      dsimp only [B]
      linarith only [hE2_le, hER_le, hdev_le, hcs2, hmk_le, hsn_pos]

end NumericalCalibration

/-! ### Section 2: Orthogonal Rotation, Projection Helpers, and 3-Block Inequality -/

section OrthogonalRotationAndBlocks

private theorem toEuclideanLin_mul_l26 {p q s : ℕ}
    (X : Matrix (Fin p) (Fin q) ℝ) (Y : Matrix (Fin q) (Fin s) ℝ) :
    Matrix.toEuclideanLin (X * Y) = Matrix.toEuclideanLin X ∘ₗ Matrix.toEuclideanLin Y := by
  ext x i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_l26 {p : ℕ} :
    Matrix.toEuclideanLin (1 : Matrix (Fin p) (Fin p) ℝ) = LinearMap.id := by
  ext x i; simp [Matrix.toEuclideanLin]

private theorem norm_toEuclideanLin_unitary {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x‖ = ‖x‖ := by
  have hU2 : (U : Matrix (Fin p) (Fin p) ℝ)ᴴ * (U : Matrix (Fin p) (Fin p) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsq : ‖Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← toEuclideanLin_mul_l26, hU2, toEuclideanLin_one_l26,
      LinearMap.id_apply]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x), norm_nonneg x]

private theorem norm_toEuclideanLin_unitary_conjTranspose {p : ℕ}
    (U : Matrix.unitaryGroup (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ)ᴴ x‖ = ‖x‖ :=
  norm_toEuclideanLin_unitary (star U) x

private theorem adjoint_starProjection_eq_self {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ContinuousLinearMap.adjoint K.starProjection = K.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.inner_starProjection_left_eq_right K x y).symm

private theorem eq_starProjection_of_mem_of_orth {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {x y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ K) (horth : ∀ w ∈ K, ⟪x - y, w⟫ = 0) :
    K.starProjection x = y := by
  have hmem : K.starProjection x - y ∈ K := Submodule.sub_mem K (K.starProjection_apply_mem x) hy
  have h0 : ⟪K.starProjection x - y, K.starProjection x - y⟫ = 0 := by
    have h1 := (Submodule.mem_orthogonal' K _).mp (K.sub_starProjection_mem_orthogonal x) _ hmem
    have h2 := horth _ hmem
    have hdiff : (x - y) - (x - K.starProjection x) = K.starProjection x - y := by abel
    calc ⟪K.starProjection x - y, K.starProjection x - y⟫
        = ⟪(x - y) - (x - K.starProjection x), K.starProjection x - y⟫ := by rw [hdiff]
      _ = ⟪x - y, K.starProjection x - y⟫ -
            ⟪x - K.starProjection x, K.starProjection x - y⟫ := inner_sub_left _ _ _
      _ = 0 := by rw [h2, h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Orthogonal conjugation `M ↦ Uᵀ * M * V` is a `LinearIsometryEquiv` on vectorized matrices. -/
private noncomputable def orthConjEquiv {d m : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℝ) (V : Matrix.unitaryGroup (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin m) := by
  have hU1 : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
    have h : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hU2 : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    have h : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hV1 : (V : Matrix (Fin m) (Fin m) ℝ) * (V : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
    have h : (V : Matrix (Fin m) (Fin m) ℝ) * (V : Matrix (Fin m) (Fin m) ℝ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V.2
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hV2 : (V : Matrix (Fin m) (Fin m) ℝ)ᵀ * (V : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    have h : (V : Matrix (Fin m) (Fin m) ℝ)ᴴ * (V : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  let fwd : EuclideanSpace ℝ (Fin d × Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin m) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦
        ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * vecToMatrix x * (V : Matrix (Fin m) (Fin m) ℝ)) p.1 p.2
      map_add' := fun x y ↦ by
        ext p; rw [vecToMatrix_add, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c x ↦ by
        ext p; rw [vecToMatrix_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let bwd : EuclideanSpace ℝ (Fin d × Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin m) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦
        ((U : Matrix (Fin d) (Fin d) ℝ) * vecToMatrix x * (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) p.1 p.2
      map_add' := fun x y ↦ by
        ext p; rw [vecToMatrix_add, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c x ↦ by
        ext p; rw [vecToMatrix_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap fwd bwd ?_ ?_
      norm_map' := ?_ }
  · ext x p
    change ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ *
        vecToMatrix (WithLp.toLp 2 fun q ↦
          ((U : Matrix (Fin d) (Fin d) ℝ) * vecToMatrix x *
            (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) q.1 q.2) *
        (V : Matrix (Fin m) (Fin m) ℝ)) p.1 p.2 = x.ofLp p
    rw [vecToMatrix_toLp]
    have hmul : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ *
        ((U : Matrix (Fin d) (Fin d) ℝ) * vecToMatrix x * (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
        (V : Matrix (Fin m) (Fin m) ℝ) = vecToMatrix x := by
      calc (U : Matrix (Fin d) (Fin d) ℝ)ᵀ *
            ((U : Matrix (Fin d) (Fin d) ℝ) * vecToMatrix x * (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
            (V : Matrix (Fin m) (Fin m) ℝ)
          = ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ)) * vecToMatrix x *
              ((V : Matrix (Fin m) (Fin m) ℝ)ᵀ * (V : Matrix (Fin m) (Fin m) ℝ)) := by
            simp only [Matrix.mul_assoc]
        _ = vecToMatrix x := by rw [hU2, hV2, Matrix.one_mul, Matrix.mul_one]
    rw [hmul, vecToMatrix_apply]
  · ext x p
    change ((U : Matrix (Fin d) (Fin d) ℝ) *
        vecToMatrix (WithLp.toLp 2 fun q ↦
          ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * vecToMatrix x *
            (V : Matrix (Fin m) (Fin m) ℝ)) q.1 q.2) *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) p.1 p.2 = x.ofLp p
    rw [vecToMatrix_toLp]
    have hmul : (U : Matrix (Fin d) (Fin d) ℝ) *
        ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * vecToMatrix x * (V : Matrix (Fin m) (Fin m) ℝ)) *
        (V : Matrix (Fin m) (Fin m) ℝ)ᵀ = vecToMatrix x := by
      calc (U : Matrix (Fin d) (Fin d) ℝ) *
            ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * vecToMatrix x * (V : Matrix (Fin m) (Fin m) ℝ)) *
            (V : Matrix (Fin m) (Fin m) ℝ)ᵀ
          = ((U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ) * vecToMatrix x *
              ((V : Matrix (Fin m) (Fin m) ℝ) * (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = vecToMatrix x := by rw [hU1, hV1, Matrix.one_mul, Matrix.mul_one]
    rw [hmul, vecToMatrix_apply]
  · intro x
    have htr : ∀ M : Matrix (Fin d) (Fin m) ℝ,
        ‖WithLp.toLp 2 (fun p : Fin d × Fin m ↦ M p.1 p.2)‖ ^ 2 = (Mᵀ * M).trace := fun M ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Matrix.trace]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.diag_apply, Matrix.mul_apply, sq]
    set M := vecToMatrix x
    set M' := (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * M * (V : Matrix (Fin m) (Fin m) ℝ)
    have hsq : ‖fwd x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hx_eq : x = WithLp.toLp 2 (fun p : Fin d × Fin m ↦ M p.1 p.2) := by
        ext p; exact (vecToMatrix_apply x p.1 p.2).symm
      have hfx : fwd x = WithLp.toLp 2 (fun p : Fin d × Fin m ↦ M' p.1 p.2) := rfl
      rw [hfx, htr M', hx_eq, htr M]
      have hM' : M'ᵀ * M' = (V : Matrix (Fin m) (Fin m) ℝ)ᵀ * (Mᵀ * M) *
          (V : Matrix (Fin m) (Fin m) ℝ) := by
        dsimp only [M']
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc (V : Matrix (Fin m) (Fin m) ℝ)ᵀ * (Mᵀ * (U : Matrix (Fin d) (Fin d) ℝ)) *
              ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * M * (V : Matrix (Fin m) (Fin m) ℝ))
            = (V : Matrix (Fin m) (Fin m) ℝ)ᵀ * Mᵀ *
                ((U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ) * M *
                (V : Matrix (Fin m) (Fin m) ℝ) := by simp only [Matrix.mul_assoc]
          _ = (V : Matrix (Fin m) (Fin m) ℝ)ᵀ * (Mᵀ * M) * (V : Matrix (Fin m) (Fin m) ℝ) := by
              rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hM', Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV1, Matrix.one_mul]
    change ‖fwd x‖ = ‖x‖
    nlinarith [norm_nonneg (fwd x), norm_nonneg x]

private theorem orthConjEquiv_apply {d m : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℝ) (V : Matrix.unitaryGroup (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d × Fin m)) (p : Fin d × Fin m) :
    (orthConjEquiv U V x).ofLp p =
      ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * vecToMatrix x * (V : Matrix (Fin m) (Fin m) ℝ)) p.1 p.2 :=
  rfl

/-- Pushing an i.i.d. `N(0, σ²)` matrix `E` through `M ↦ σ⁻¹ • (Uᵀ * M * V)` produces a standard
Gaussian vector in `EuclideanSpace ℝ (Fin d × Fin m)`. -/
private theorem law_orthConj_scaled_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {E : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hE : HasLaw (fun w (p : Fin d × Fin m) ↦ E w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (U : Matrix.unitaryGroup (Fin d) ℝ) (V : Matrix.unitaryGroup (Fin m) ℝ) :
    P.map (fun w ↦ WithLp.toLp 2 (fun p : Fin d × Fin m ↦
        (σ⁻¹ • ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * E w *
          (V : Matrix (Fin m) (Fin m) ℝ))) p.1 p.2)) =
      stdGaussian (EuclideanSpace ℝ (Fin d × Fin m)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let scale : (Fin d × Fin m → ℝ) → EuclideanSpace ℝ (Fin d × Fin m) :=
    fun f ↦ WithLp.toLp 2 fun p ↦ σ⁻¹ * f p
  have hm_scale : Measurable scale := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun p ↦ measurable_const.mul (measurable_pi_apply p))
  have hcomp : (fun w ↦ WithLp.toLp 2 (fun p : Fin d × Fin m ↦
      (σ⁻¹ • ((U : Matrix (Fin d) (Fin d) ℝ)ᵀ * E w *
        (V : Matrix (Fin m) (Fin m) ℝ))) p.1 p.2)) =
      (orthConjEquiv U V) ∘ scale ∘ (fun w (p : Fin d × Fin m) ↦ E w p.1 p.2) := by
    ext w p
    simp only [Function.comp_apply, orthConjEquiv_apply, scale]
    have hsc : vecToMatrix (WithLp.toLp 2 fun q : Fin d × Fin m ↦ σ⁻¹ * E w q.1 q.2) =
        σ⁻¹ • E w := by
      ext i j; rw [vecToMatrix_apply]; rfl
    rw [hsc, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcomp,
    ← AEMeasurable.map_map_of_aemeasurable (orthConjEquiv U V).continuous.measurable.aemeasurable
      (hm_scale.comp_aemeasurable hE.aemeasurable),
    ← AEMeasurable.map_map_of_aemeasurable hm_scale.aemeasurable hE.aemeasurable, hE.map_eq]
  have hstd : (Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 v).map scale =
      stdGaussian (EuclideanSpace ℝ (Fin d × Fin m)) := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
    have hcomp_s : scale = (WithLp.toLp 2 : (Fin d × Fin m → ℝ) → _) ∘
        (fun f (p : Fin d × Fin m) ↦ σ⁻¹ * f p) := rfl
    have hm_mul : Measurable (fun (f : Fin d × Fin m → ℝ) (p : Fin d × Fin m) ↦ σ⁻¹ * f p) :=
      measurable_pi_iff.mpr fun p ↦ measurable_const.mul (measurable_pi_apply p)
    rw [hcomp_s, ← Measure.map_map (WithLp.measurable_toLp 2 _) hm_mul]
    congr 1
    have h1 : (gaussianReal 0 v).map (fun x : ℝ ↦ σ⁻¹ * x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply NNReal.eq
        change (σ⁻¹) ^ 2 * σ ^ 2 = 1
        field_simp [hσ.ne']
    have hsf : ∀ _ : Fin d × Fin m,
        SigmaFinite ((gaussianReal 0 v).map (fun x : ℝ ↦ σ⁻¹ * x)) :=
      fun _ ↦ by rw [h1]; infer_instance
    rw [Measure.pi_map_pi (f := fun (_ : Fin d × Fin m) (x : ℝ) ↦ σ⁻¹ * x)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
    congr 1; funext _; exact h1
  rw [hstd, ProbabilityTheory.stdGaussian_map (orthConjEquiv U V)]

/-- A matrix supported in its first `k` columns has rank at most `k`. -/
private theorem rank_firstKCols_le {d m k : ℕ} (hkm : k ≤ m) (M : Matrix (Fin d) (Fin m) ℝ) :
    (Matrix.of fun (i : Fin d) (j : Fin m) ↦ if j.1 < k then M i j else 0).rank ≤ k := by
  classical
  set M_L : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i j ↦ if j.1 < k then M i j else 0
  let cols : Fin k → (Fin d → ℝ) := fun j i ↦ M_L i ⟨j.1, by omega⟩
  have hle_span : LinearMap.range (Matrix.mulVecLin M_L) ≤ Submodule.span ℝ (Set.range cols) := by
    rintro _ ⟨v, rfl⟩
    have hrepr : Matrix.mulVecLin M_L v = ∑ j : Fin k, v ⟨j.1, by omega⟩ • cols j := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, cols]
      have hcast : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
      trans ∑ j : Fin (k + (m - k)), M_L i ⟨j.1, by omega⟩ * v ⟨j.1, by omega⟩
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]
        have h0 : ∑ j : Fin (m - k),
            M_L i ⟨(Fin.natAdd k j).1, by omega⟩ * v ⟨(Fin.natAdd k j).1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have : ¬ (k + j.1 < k) := by omega
            simp [M_L, Fin.val_natAdd, this]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_castAdd]; ring
    rw [hrepr]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcard : (Set.range cols).toFinset.card ≤ k := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  calc M_L.rank
      = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M_L)) := rfl
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range cols)) := Submodule.finrank_mono hle_span
    _ ≤ (Set.range cols).toFinset.card := finrank_span_le_card (Set.range cols)
    _ ≤ k := hcard

/-- Bounding `s_{k+1}(B₂ + E) ≤ σ * ‖blockR G‖` in SVD coordinates via Weyl's inequality. -/
private theorem kthSingVal_succ_le_blockR {d m k : ℕ} (hkm : k ≤ m)
    {σ : ℝ} (hσ : 0 < σ)
    {B₂ E G : Matrix (Fin d) (Fin m) ℝ}
    {U_B : Matrix.unitaryGroup (Fin d) ℝ} {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    (hD0 : ∀ (i : Fin d) (j : Fin m), k ≤ j.1 → rectDiag d m (singVal B₂) i j = 0)
    (hBE : B₂ + E = (U_B : Matrix (Fin d) (Fin d) ℝ) *
      (rectDiag d m (singVal B₂) + σ • G) * (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ) :
    kthSingVal (B₂ + E) (k + 1) ≤ σ * spectralOpNorm (blockR hkm G) := by
  set M := rectDiag d m (singVal B₂) + σ • G
  let M_L : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i j ↦ if j.1 < k then M i j else 0
  let M_R : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i j ↦ if j.1 < k then 0 else M i j
  have hM_split : M = M_L + M_R := by
    ext i j; simp only [M_L, M_R, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> ring
  set A_L := (U_B : Matrix (Fin d) (Fin d) ℝ) * M_L * (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ
  set A_R := (U_B : Matrix (Fin d) (Fin d) ℝ) * M_R * (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ
  have hsplit_A : B₂ + E = A_L + A_R := by
    rw [hBE, hM_split, Matrix.mul_add, Matrix.add_mul]
  have hrank_AL : A_L.rank ≤ k :=
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
      (rank_firstKCols_le hkm M)
  have hAL_zero : kthSingVal A_L (k + 1) = 0 := kthSingVal_eq_zero_of_rank_lt A_L (by omega)
  have hop_U : spectralOpNorm (U_B : Matrix (Fin d) (Fin d) ℝ) ≤ 1 := by
    rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖Matrix.toEuclideanLin (U_B : Matrix (Fin d) (Fin d) ℝ) v‖ ≤ 1 * ‖v‖
    rw [norm_toEuclideanLin_unitary, one_mul]
  have hop_V : spectralOpNorm (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ ≤ 1 := by
    rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖Matrix.toEuclideanLin (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ v‖ ≤ 1 * ‖v‖
    rw [norm_toEuclideanLin_unitary_conjTranspose, one_mul]
  have hop_MR : spectralOpNorm M_R ≤ σ * spectralOpNorm (blockR hkm G) := by
    rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hσ.le (spectralOpNorm_nonneg _)) fun v ↦ ?_
    let vR : EuclideanSpace ℝ (Fin (m - k)) := WithLp.toLp 2 fun j ↦ v.ofLp ⟨k + j.1, by omega⟩
    have hvR_le : ‖vR‖ ≤ ‖v‖ := by
      have hsq : ‖vR‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hcast : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
        have hsplit_v : ∑ j : Fin m, ‖v.ofLp j‖ ^ 2 =
            (∑ j : Fin k, ‖v.ofLp ⟨j.1, by omega⟩‖ ^ 2) +
              (∑ j : Fin (m - k), ‖v.ofLp ⟨k + j.1, by omega⟩‖ ^ 2) := by
          trans ∑ j : Fin (k + (m - k)), ‖v.ofLp ⟨j.1, by omega⟩‖ ^ 2
          · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
          · rw [Fin.sum_univ_add]; rfl
        have hnn : 0 ≤ ∑ j : Fin k, ‖v.ofLp ⟨j.1, by omega⟩‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hR_eq : ∑ j : Fin (m - k), ‖vR.ofLp j‖ ^ 2 =
            ∑ j : Fin (m - k), ‖v.ofLp ⟨k + j.1, by omega⟩‖ ^ 2 := rfl
        linarith
      nlinarith [norm_nonneg vR, norm_nonneg v]
    have hMR_v : Matrix.toEuclideanLin M_R v = σ • Matrix.toEuclideanLin (blockR hkm G) vR := by
      ext i
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      change ∑ j : Fin m, M_R i j * v.ofLp j =
        σ * ∑ j : Fin (m - k), blockR hkm G i j * vR.ofLp j
      rw [Finset.mul_sum]
      have hcast : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
      trans ∑ j : Fin (k + (m - k)), M_R i ⟨j.1, by omega⟩ * v.ofLp ⟨j.1, by omega⟩
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]
        have hleft : ∑ j : Fin k, M_R i ⟨(Fin.castAdd (m - k) j).1, by omega⟩ *
            v.ofLp ⟨(Fin.castAdd (m - k) j).1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [M_R, Fin.val_castAdd, j.2]
        rw [hleft, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnot : ¬ (k + j.1 < k) := by omega
        have hD := hD0 i ⟨k + j.1, by omega⟩ (by dsimp only; omega)
        simp only [M_R, Matrix.of_apply, Fin.val_natAdd, hnot, ↓reduceIte, M, Matrix.add_apply,
          hD, zero_add, Matrix.smul_apply, smul_eq_mul, blockR_apply, vR]
        ring
    change ‖Matrix.toEuclideanLin M_R v‖ ≤ _
    rw [hMR_v, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    calc σ * ‖Matrix.toEuclideanLin (blockR hkm G) vR‖
        ≤ σ * (spectralOpNorm (blockR hkm G) * ‖vR‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralOpNorm_mul _ vR) hσ.le
      _ ≤ σ * (spectralOpNorm (blockR hkm G) * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hvR_le (spectralOpNorm_nonneg _)) hσ.le
      _ = σ * spectralOpNorm (blockR hkm G) * ‖v‖ := by ring
  have hAR_norm : spectralOpNorm A_R ≤ σ * spectralOpNorm (blockR hkm G) := by
    calc spectralOpNorm A_R
        ≤ spectralOpNorm ((U_B : Matrix (Fin d) (Fin d) ℝ) * M_R) *
            spectralOpNorm (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ := spectralOpNorm_mul_le _ _
      _ ≤ (spectralOpNorm (U_B : Matrix (Fin d) (Fin d) ℝ) * spectralOpNorm M_R) *
            spectralOpNorm (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ :=
          mul_le_mul_of_nonneg_right (spectralOpNorm_mul_le _ _) (spectralOpNorm_nonneg _)
      _ ≤ (1 * (σ * spectralOpNorm (blockR hkm G))) * 1 := by
          have h1 : spectralOpNorm (U_B : Matrix (Fin d) (Fin d) ℝ) * spectralOpNorm M_R ≤
              1 * (σ * spectralOpNorm (blockR hkm G)) :=
            mul_le_mul hop_U hop_MR (spectralOpNorm_nonneg _) zero_le_one
          exact mul_le_mul h1 hop_V (spectralOpNorm_nonneg _)
            (mul_nonneg zero_le_one (mul_nonneg hσ.le (spectralOpNorm_nonneg _)))
      _ = σ * spectralOpNorm (blockR hkm G) := by ring
  rw [hsplit_A]
  calc kthSingVal (A_L + A_R) (k + 1)
      ≤ kthSingVal A_L (k + 1) + spectralOpNorm A_R :=
        kthSingVal_add_le_add_spectralOpNorm A_L A_R (k + 1)
    _ = spectralOpNorm A_R := by rw [hAL_zero, zero_add]
    _ ≤ σ * spectralOpNorm (blockR hkm G) := hAR_norm

/-- Deterministic 3-block singular-subspace inequality:
given `B₂ = U_B * D * V_Bᴴ` of rank `k` with column space `V`, perturbation `E`, rotated
normalized noise `G = σ⁻¹ • (U_Bᵀ * E * V_B)`, and `0 < r < 1`, if
`r < ‖P_{U_A} - P_V‖_op²`, then
`r * s_k(B₂) / σ ≤ r * ‖block11 G‖ + √(r * (1 - r)) * ‖block21 G‖ + √r * ‖blockR G‖`. -/
private theorem three_block_perturbation_bound {d m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    {σ r : ℝ} (hσ : 0 < σ) (hr0 : 0 < r) (hr1 : r < 1)
    {B₂ E : Matrix (Fin d) (Fin m) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hdimV : Module.finrank ℝ V = k)
    (hcols : ∀ j : Fin m, WithLp.toLp 2 (fun i ↦ B₂ i j) ∈ V)
    (hrank : B₂.rank = k)
    {U_B : Matrix.unitaryGroup (Fin d) ℝ} {V_B : Matrix.unitaryGroup (Fin m) ℝ}
    (hsvd : B₂ = (U_B : Matrix (Fin d) (Fin d) ℝ) * rectDiag d m (singVal B₂) *
      (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ)
    (hgt : r < spectralOpNorm (orthProjMatrix (topLeftSingularSubspace (B₂ + E) k hkm) -
      orthProjMatrix V) ^ 2) :
    let hkd : k ≤ d := le_trans hkm (Nat.min_le_left d m)
    let hkm' : k ≤ m := le_trans hkm (Nat.min_le_right d m)
    let G := σ⁻¹ • ((U_B : Matrix (Fin d) (Fin d) ℝ)ᵀ * E * (V_B : Matrix (Fin m) (Fin m) ℝ))
    r * kthSingVal B₂ k / σ ≤
      r * spectralOpNorm (block11 hkd hkm' G) +
        √(r * (1 - r)) * spectralOpNorm (block21 hkd hkm' G) +
        √r * spectralOpNorm (blockR hkm' G) := by
  intro hkd hkm' G
  set U_A := topLeftSingularSubspace (B₂ + E) k hkm
  set D := rectDiag d m (singVal B₂)
  have hU1 : (U_B : Matrix (Fin d) (Fin d) ℝ) * (U_B : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U_B.2
  have hU2 : (U_B : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U_B : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U_B.2
  have hV1 : (V_B : Matrix (Fin m) (Fin m) ℝ) * (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp V_B.2
  have hV2 : (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ * (V_B : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V_B.2
  let eU : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (Matrix.toEuclideanLin (U_B : Matrix (Fin d) (Fin d) ℝ))
        (Matrix.toEuclideanLin (U_B : Matrix (Fin d) (Fin d) ℝ)ᴴ)
        (by rw [← toEuclideanLin_mul_l26, hU1, toEuclideanLin_one_l26])
        (by rw [← toEuclideanLin_mul_l26, hU2, toEuclideanLin_one_l26])
      norm_map' := norm_toEuclideanLin_unitary U_B }
  -- Identify `V = W.map eU.toLinearMap` where `W` is the first-`k` coordinate subspace of `ℝ^d`:
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin k ↦
      EuclideanSpace.single (⟨i.1, by omega⟩ : Fin d) (1 : ℝ))
  have hW_mem : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ W ↔ ∀ i : Fin d, k ≤ i.1 → z.ofLp i = 0 := by
    intro z
    constructor
    · intro hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩ i hi
        have hne : i ≠ ⟨j.1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [hne]
      · intro i _; simp
      · intro a b _ _ ha hb i hi; simp [ha i hi, hb i hi]
      · intro c a _ ha i hi; simp [ha i hi]
    · intro hz
      have hrepr : z = ∑ i : Fin k,
          z.ofLp ⟨i.1, by omega⟩ • EuclideanSpace.single (⟨i.1, by omega⟩ : Fin d) (1 : ℝ) := by
        ext l
        have hsum_ofLp : ∀ (s : Finset (Fin k)) (f : Fin k → EuclideanSpace ℝ (Fin d)),
            (∑ i ∈ s, f i).ofLp l = ∑ i ∈ s, (f i).ofLp l := by
          intro s f; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_ofLp]
        by_cases hl : l.1 < k
        · rw [Finset.sum_eq_single (⟨l.1, hl⟩ : Fin k)]
          · simp
          · intro i _ hi
            have hne : l ≠ ⟨i.1, by omega⟩ := fun h ↦ hi (Fin.ext (congrArg Fin.val h).symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hz l (by omega)]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : l ≠ ⟨i.1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [hne]
      rw [hrepr]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdimW : Module.finrank ℝ W = k := by
    let bW : Fin k → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ EuclideanSpace.single (⟨i.1, by omega⟩ : Fin d) (1 : ℝ)
    have horth : Orthonormal ℝ bW := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [bW, EuclideanSpace.inner_single_right]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.1, by omega⟩ : Fin d) ≠ ⟨j.1, by omega⟩ := fun h ↦ by
          have : (⟨i.1, by omega⟩ : Fin d).1 = (⟨j.1, by omega⟩ : Fin d).1 := congrArg Fin.val h
          exact hij (Fin.ext this)
        simp [hij, hne]
    rw [show W = Submodule.span ℝ (Set.range bW) from rfl,
      finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  have hD_zero_ge : ∀ (i : Fin d) (j : Fin m), k ≤ i.1 ∨ k ≤ j.1 → D i j = 0 := by
    intro i j hij
    by_cases heq : i.1 = j.1
    · rw [show D i j = singVal B₂ ⟨i.1, by omega⟩ from rectDiag_apply_of_eq d m (singVal B₂) heq]
      exact (singVal_eq_zero_iff_rank_le B₂ ⟨i.1, by omega⟩).mpr (by dsimp only; omega)
    · exact rectDiag_apply_of_ne d m (singVal B₂) heq
  have hrange_le_V : LinearMap.range (Matrix.toEuclideanLin B₂) ≤ V := by
    rintro _ ⟨v, rfl⟩; exact mem_of_cols_mem hcols v
  have hrange_le_eUW : LinearMap.range (Matrix.toEuclideanLin B₂) ≤ W.map eU.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    rw [hsvd, toEuclideanLin_mul_l26, toEuclideanLin_mul_l26]
    refine ⟨Matrix.toEuclideanLin D (Matrix.toEuclideanLin (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ v),
      ?_, rfl⟩
    change Matrix.toEuclideanLin D (Matrix.toEuclideanLin (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ v) ∈ W
    rw [hW_mem]
    intro i hi
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hD_zero_ge i j (Or.inl hi), zero_mul]
  have hdim_range : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin B₂)) = k := by
    have h1 : LinearMap.range (Matrix.toEuclideanLin B₂) =
        (LinearMap.range (Matrix.mulVecLin B₂)).map
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨Matrix.mulVec B₂ x.ofLp, ⟨x.ofLp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨WithLp.toLp 2 x, rfl⟩
    rw [h1, LinearEquiv.finrank_map_eq, ← Matrix.rank, hrank]
  have hV_eq_eUW : V = W.map eU.toLinearMap := by
    have h1 : LinearMap.range (Matrix.toEuclideanLin B₂) = V :=
      Submodule.eq_of_le_of_finrank_eq hrange_le_V (hdim_range.trans hdimV.symm)
    have h2 : LinearMap.range (Matrix.toEuclideanLin B₂) = W.map eU.toLinearMap :=
      Submodule.eq_of_le_of_finrank_eq hrange_le_eUW
        (hdim_range.trans (by rw [LinearEquiv.finrank_map_eq, hdimW]))
    exact h1.symm.trans h2
  -- Step 1: Extract unit `x ∈ ℝ^d` with `eU x ∈ U_Aᗮ` and `‖W.starProjection x‖ > √r`:
  have hU_spec := topSingularSubspacePair_spec (B₂ + E) hkm
  have hsin_gt : √r < spectralOpNorm (orthProjMatrix U_A - orthProjMatrix V) := by
    have hnn := spectralOpNorm_nonneg (orthProjMatrix U_A - orthProjMatrix V)
    have hsq : √r ^ 2 < spectralOpNorm (orthProjMatrix U_A - orthProjMatrix V) ^ 2 := by
      rwa [Real.sq_sqrt hr0.le]
    nlinarith [Real.sqrt_nonneg r]
  have hop_eq : spectralOpNorm (orthProjMatrix U_A - orthProjMatrix V) =
      ‖V.starProjection.comp (U_Aᗮ).starProjection‖ := by
    have h1 : spectralOpNorm (orthProjMatrix U_A - orthProjMatrix V) = sinThetaOpDist V U_A := by
      rw [sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq (hdimV.trans hU_spec.2.1.symm),
        show orthProjMatrix U_A - orthProjMatrix V = -(orthProjMatrix V - orthProjMatrix U_A) by
          abel, spectralOpNorm_neg]
    rw [h1, sinThetaOpDist_eq_norm_sinThetaMap]
    have hadj : ContinuousLinearMap.adjoint (V.sinThetaMap U_A) =
        V.starProjection.comp (U_Aᗮ).starProjection := by
      rw [Submodule.sinThetaMap_def, ContinuousLinearMap.adjoint_comp,
        adjoint_starProjection_eq_self V, adjoint_starProjection_eq_self U_Aᗮ]
    rw [← hadj]
    exact (ContinuousLinearMap.adjoint.norm_map (V.sinThetaMap U_A)).symm
  rw [hop_eq] at hsin_gt
  have hex_z : ∃ z : EuclideanSpace ℝ (Fin d),
      √r * ‖z‖ < ‖V.starProjection ((U_Aᗮ).starProjection z)‖ := by
    by_contra hall
    push Not at hall
    have hle := ContinuousLinearMap.opNorm_le_bound (V.starProjection.comp (U_Aᗮ).starProjection)
      (Real.sqrt_nonneg r) hall
    linarith
  obtain ⟨z, hz⟩ := hex_z
  set u := (U_Aᗮ).starProjection z
  have hu_mem : u ∈ U_Aᗮ := (U_Aᗮ).starProjection_apply_mem z
  have hu_le_z : ‖u‖ ≤ ‖z‖ := Submodule.norm_starProjection_apply_le U_Aᗮ z
  have hu_ne : u ≠ 0 := by
    intro h0; simp only [h0, map_zero, norm_zero] at hz
    linarith [mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg z)]
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set x : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • eU.symm u
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnu_pos, eU.symm.norm_map,
      inv_mul_cancel₀ hnu_pos.ne']
  have heUx_eq : eU x = ‖u‖⁻¹ • u := by simp [x]
  have heUx_orth : eU x ∈ U_Aᗮ := by rw [heUx_eq]; exact Submodule.smul_mem _ _ hu_mem
  have hproj_intertwine : eU (W.starProjection x) = V.starProjection (eU x) := by
    symm
    refine eq_starProjection_of_mem_of_orth V ?_ ?_
    · rw [hV_eq_eUW]; exact ⟨W.starProjection x, W.starProjection_apply_mem x, rfl⟩
    · intro y hy
      rw [hV_eq_eUW] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      change ⟪eU x - eU (W.starProjection x), eU w⟫ = 0
      rw [← map_sub, eU.inner_map_map]
      exact (Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal x) w hw
  have hWx_gt : √r < ‖W.starProjection x‖ := by
    rw [← eU.norm_map, hproj_intertwine, heUx_eq, map_smul, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hnu_pos, inv_mul_eq_div, lt_div_iff₀ hnu_pos]
    have h1 : √r * ‖u‖ ≤ √r * ‖z‖ := mul_le_mul_of_nonneg_left hu_le_z (Real.sqrt_nonneg r)
    linarith
  let x₁ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ x.ofLp ⟨i.1, by omega⟩
  let x₂ : EuclideanSpace ℝ (Fin (d - k)) := WithLp.toLp 2 fun i ↦ x.ofLp ⟨k + i.1, by omega⟩
  have hWx_eq_x1 : ‖W.starProjection x‖ = ‖x₁‖ := by
    have hproj_coord : W.starProjection x =
        WithLp.toLp 2 (fun i : Fin d ↦ if i.1 < k then x.ofLp i else 0) := by
      refine eq_starProjection_of_mem_of_orth W ?_ ?_
      · rw [hW_mem]; intro i hi; simp [show ¬ i.1 < k by omega]
      · intro w hw
        rw [hW_mem] at hw
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i.1 < k
        · simp [hi]
        · simp [hw i (by omega)]
    have hsq : ‖W.starProjection x‖ ^ 2 = ‖x₁‖ ^ 2 := by
      rw [hproj_coord, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcast : d = k + (d - k) := (Nat.add_sub_cancel' hkd).symm
      trans ∑ i : Fin (k + (d - k)), ‖(if i.1 < k then x.ofLp ⟨i.1, by omega⟩ else 0)‖ ^ 2
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]
        have hright : ∑ i : Fin (d - k),
            ‖(if (Fin.natAdd k i).1 < k then x.ofLp ⟨(Fin.natAdd k i).1, by omega⟩ else 0)‖ ^ 2 =
            0 := Finset.sum_eq_zero fun i _ ↦ by
          have : ¬ (k + i.1 < k) := by omega
          simp [Fin.val_natAdd, this]
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2, x₁]
    nlinarith [norm_nonneg (W.starProjection x), norm_nonneg x₁]
  have hx1_gt : √r < ‖x₁‖ := hWx_eq_x1 ▸ hWx_gt
  have hx1_pos : 0 < ‖x₁‖ := lt_trans (Real.sqrt_pos.mpr hr0) hx1_gt
  have hpyth_x : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1 := by
    have h1 : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcast : d = k + (d - k) := (Nat.add_sub_cancel' hkd).symm
      symm
      trans ∑ i : Fin (k + (d - k)), ‖x.ofLp ⟨i.1, by omega⟩‖ ^ 2
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]; rfl
    rw [h1, hx_norm, one_pow]
  -- Step 2: Upper bound `s_{k+1}(B₂ + E) ≤ σ * ‖blockR G‖`:
  set M := D + σ • G
  have hBE_eq : B₂ + E = (U_B : Matrix (Fin d) (Fin d) ℝ) * M *
      (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
    have hE_eq : E = (U_B : Matrix (Fin d) (Fin d) ℝ) * (σ • G) *
        (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
      dsimp only [G]
      rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
        ← Matrix.conjTranspose_eq_transpose_of_trivial (U_B : Matrix (Fin d) (Fin d) ℝ)]
      calc E = (1 : Matrix (Fin d) (Fin d) ℝ) * E * (1 : Matrix (Fin m) (Fin m) ℝ) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((U_B : Matrix (Fin d) (Fin d) ℝ) * (U_B : Matrix (Fin d) (Fin d) ℝ)ᴴ) * E *
              ((V_B : Matrix (Fin m) (Fin m) ℝ) * (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ) := by
            rw [hU1, hV1]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hsvd, hE_eq]
    dsimp only [M]
    rw [Matrix.mul_add, Matrix.add_mul]
  have hsk1_le : kthSingVal (B₂ + E) (k + 1) ≤ σ * spectralOpNorm (blockR hkm' G) :=
    kthSingVal_succ_le_blockR hkm' hσ (fun i j hj ↦ hD_zero_ge i j (Or.inr hj)) hBE_eq
  -- Step 3: Evaluate the first `k` coordinates of `Mᴴ x`!
  let πk : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) :=
    fun y ↦ WithLp.toLp 2 fun j ↦ y.ofLp ⟨j.1, by omega⟩
  have hπk_le : ∀ y : EuclideanSpace ℝ (Fin m), ‖πk y‖ ≤ ‖y‖ := fun y ↦ by
    have hsq : ‖πk y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcast : m = k + (m - k) := (Nat.add_sub_cancel' hkm').symm
      have hsplit_y : ∑ j : Fin m, ‖y.ofLp j‖ ^ 2 =
          (∑ j : Fin k, ‖y.ofLp ⟨j.1, by omega⟩‖ ^ 2) +
            (∑ j : Fin (m - k), ‖y.ofLp ⟨k + j.1, by omega⟩‖ ^ 2) := by
        trans ∑ j : Fin (k + (m - k)), ‖y.ofLp ⟨j.1, by omega⟩‖ ^ 2
        · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add]; rfl
      have hnn : 0 ≤ ∑ j : Fin (m - k), ‖y.ofLp ⟨k + j.1, by omega⟩‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hk_eq : ∑ j : Fin k, ‖(πk y).ofLp j‖ ^ 2 =
          ∑ j : Fin k, ‖y.ofLp ⟨j.1, by omega⟩‖ ^ 2 := rfl
      linarith
    nlinarith [norm_nonneg (πk y), norm_nonneg y]
  have hMhx_le : ‖πk (Matrix.toEuclideanLin Mᴴ x)‖ ≤ σ * spectralOpNorm (blockR hkm' G) := by
    have hMh_eq : Mᴴ = (V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ * (B₂ + E)ᴴ *
        (U_B : Matrix (Fin d) (Fin d) ℝ) := by
      rw [hBE_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc Mᴴ = (1 : Matrix (Fin m) (Fin m) ℝ) * Mᴴ * (1 : Matrix (Fin d) (Fin d) ℝ) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((V_B : Matrix (Fin m) (Fin m) ℝ)ᴴ * (V_B : Matrix (Fin m) (Fin m) ℝ)) * Mᴴ *
              ((U_B : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U_B : Matrix (Fin d) (Fin d) ℝ)) := by
            rw [hV2, hU2]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hnorm_Mh : ‖Matrix.toEuclideanLin Mᴴ x‖ = ‖Matrix.toEuclideanLin (B₂ + E)ᴴ (eU x)‖ := by
      rw [hMh_eq, toEuclideanLin_mul_l26, toEuclideanLin_mul_l26]
      exact norm_toEuclideanLin_unitary_conjTranspose V_B _
    calc ‖πk (Matrix.toEuclideanLin Mᴴ x)‖
        ≤ ‖Matrix.toEuclideanLin Mᴴ x‖ := hπk_le _
      _ = ‖Matrix.toEuclideanLin (B₂ + E)ᴴ (eU x)‖ := hnorm_Mh
      _ ≤ kthSingVal (B₂ + E) (k + 1) * ‖eU x‖ := hU_spec.2.2.2.2.2.2 (eU x) heUx_orth
      _ = kthSingVal (B₂ + E) (k + 1) := by rw [eU.norm_map, hx_norm, mul_one]
      _ ≤ σ * spectralOpNorm (blockR hkm' G) := hsk1_le
  -- Decompose `πk (Mᴴ x) = D_k x₁ + σ • (block11 G)ᴴ x₁ + σ • (block21 G)ᴴ x₂`:
  let Dkx₁ : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 fun j ↦ singVal B₂ ⟨j.1, by omega⟩ * x₁.ofLp j
  have hdecomp : πk (Matrix.toEuclideanLin Mᴴ x) =
      Dkx₁ + σ • Matrix.toEuclideanLin (block11 hkd hkm' G)ᴴ x₁ +
        σ • Matrix.toEuclideanLin (block21 hkd hkm' G)ᴴ x₂ := by
    ext j
    simp only [πk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Dkx₁,
      Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum]
    have hcast : d = k + (d - k) := (Nat.add_sub_cancel' hkd).symm
    trans ∑ i : Fin (k + (d - k)), M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ * x.ofLp ⟨i.1, by omega⟩
    · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
    · rw [Fin.sum_univ_add]
      have hleft : ∑ i : Fin k, M ⟨(Fin.castAdd (d - k) i).1, by omega⟩ ⟨j.1, by omega⟩ *
            x.ofLp ⟨(Fin.castAdd (d - k) i).1, by omega⟩ =
          singVal B₂ ⟨j.1, by omega⟩ * x₁.ofLp j +
            ∑ i : Fin k, σ * (block11 hkd hkm' G i j * x₁.ofLp i) := by
        have hsplit_l : ∀ i : Fin k,
            M ⟨(Fin.castAdd (d - k) i).1, by omega⟩ ⟨j.1, by omega⟩ *
              x.ofLp ⟨(Fin.castAdd (d - k) i).1, by omega⟩ =
            D ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ * x₁.ofLp i +
              σ * (block11 hkd hkm' G i j * x₁.ofLp i) := fun i ↦ by
          simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.val_castAdd,
            block11_apply, x₁]
          ring
        simp_rw [hsplit_l, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · dsimp only [D]; rw [rectDiag_apply_of_eq d m (singVal B₂) rfl]
        · intro i _ hij
          have hne : (⟨i.1, by omega⟩ : Fin d).1 ≠ (⟨j.1, by omega⟩ : Fin m).1 :=
            fun h ↦ hij (Fin.ext h)
          dsimp only [D]; rw [rectDiag_apply_of_ne d m (singVal B₂) hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hright : ∑ i : Fin (d - k),
            M ⟨(Fin.natAdd k i).1, by omega⟩ ⟨j.1, by omega⟩ *
              x.ofLp ⟨(Fin.natAdd k i).1, by omega⟩ =
          ∑ i : Fin (d - k), σ * (block21 hkd hkm' G i j * x₂.ofLp i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hD0 : D ⟨k + i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 :=
          hD_zero_ge _ _ (Or.inl (by dsimp only; omega))
        simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.val_natAdd, block21_apply, x₂]
        rw [hD0]
        ring
      rw [hleft, hright]
  have hDkx1_lb : kthSingVal B₂ k * ‖x₁‖ ≤ ‖Dkx₁‖ := by
    have hsq : (kthSingVal B₂ k * ‖x₁‖) ^ 2 ≤ ‖Dkx₁‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
        kthSingVal_eq_singVal B₂ hk1 hkm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Dkx₁, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
      have hge : singVal B₂ ⟨k - 1, by omega⟩ ≤ singVal B₂ ⟨j.1, by omega⟩ :=
        singVal_antitone B₂ (show (⟨j.1, by omega⟩ : Fin (min d m)) ≤ ⟨k - 1, by omega⟩ by
          change j.1 ≤ k - 1; omega)
      have hsq_ge : singVal B₂ ⟨k - 1, by omega⟩ ^ 2 ≤ singVal B₂ ⟨j.1, by omega⟩ ^ 2 :=
        pow_le_pow_left₀ (singVal_nonneg B₂ _) hge 2
      exact mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
    nlinarith only [hsq, mul_nonneg (kthSingVal_nonneg B₂ k) (norm_nonneg x₁), norm_nonneg Dkx₁]
  have hDkx1_ub : ‖Dkx₁‖ ≤ σ * spectralOpNorm (blockR hkm' G) +
      σ * spectralOpNorm (block11 hkd hkm' G) * ‖x₁‖ +
      σ * spectralOpNorm (block21 hkd hkm' G) * ‖x₂‖ := by
    have heq : Dkx₁ = πk (Matrix.toEuclideanLin Mᴴ x) -
        σ • Matrix.toEuclideanLin (block11 hkd hkm' G)ᴴ x₁ -
        σ • Matrix.toEuclideanLin (block21 hkd hkm' G)ᴴ x₂ := by rw [hdecomp]; abel
    rw [heq]
    have h1 := norm_sub_le (πk (Matrix.toEuclideanLin Mᴴ x) -
        σ • Matrix.toEuclideanLin (block11 hkd hkm' G)ᴴ x₁)
      (σ • Matrix.toEuclideanLin (block21 hkd hkm' G)ᴴ x₂)
    have h2 := norm_sub_le (πk (Matrix.toEuclideanLin Mᴴ x))
      (σ • Matrix.toEuclideanLin (block11 hkd hkm' G)ᴴ x₁)
    have h11 : ‖σ • Matrix.toEuclideanLin (block11 hkd hkm' G)ᴴ x₁‖ ≤
        σ * spectralOpNorm (block11 hkd hkm' G) * ‖x₁‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le_spectralOpNorm_mul _ x₁).trans_eq
        (by rw [spectralOpNorm_conjTranspose])) hσ.le
    have h21 : ‖σ • Matrix.toEuclideanLin (block21 hkd hkm' G)ᴴ x₂‖ ≤
        σ * spectralOpNorm (block21 hkd hkm' G) * ‖x₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le_spectralOpNorm_mul _ x₂).trans_eq
        (by rw [spectralOpNorm_conjTranspose])) hσ.le
    linarith only [h1, h2, h11, h21, hMhx_le]
  -- Step 4: Multiply `kthSingVal B₂ k * ‖x₁‖ ≤ ...` by `r / (σ * ‖x₁‖)` and use `‖x₁‖ > √r`:
  have hbase : kthSingVal B₂ k * ‖x₁‖ ≤
      σ * (spectralOpNorm (block11 hkd hkm' G) * ‖x₁‖ +
        spectralOpNorm (block21 hkd hkm' G) * ‖x₂‖ +
        spectralOpNorm (blockR hkm' G)) := by
    have hdist : σ * (spectralOpNorm (block11 hkd hkm' G) * ‖x₁‖ +
          spectralOpNorm (block21 hkd hkm' G) * ‖x₂‖ +
          spectralOpNorm (blockR hkm' G)) =
        σ * spectralOpNorm (blockR hkm' G) +
          σ * spectralOpNorm (block11 hkd hkm' G) * ‖x₁‖ +
          σ * spectralOpNorm (block21 hkd hkm' G) * ‖x₂‖ := by ring
    linarith only [hDkx1_lb, hDkx1_ub, hdist]
  have hx2_ratio : r * ‖x₂‖ / ‖x₁‖ ≤ √(r * (1 - r)) := by
    rw [div_le_iff₀ hx1_pos]
    have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
    have hsq : (r * ‖x₂‖) ^ 2 ≤ (√(r * (1 - r)) * ‖x₁‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hr0.le h1mr)]
      have hx1_sq : r < ‖x₁‖ ^ 2 := by
        have hsr := Real.sq_sqrt hr0.le
        have hsr_nn := Real.sqrt_nonneg r
        nlinarith only [hx1_gt, hsr, hsr_nn]
      have hx2_sq : ‖x₂‖ ^ 2 = 1 - ‖x₁‖ ^ 2 := by linarith only [hpyth_x]
      rw [hx2_sq]
      nlinarith only [hr0, hx1_sq]
    have hnn1 : 0 ≤ r * ‖x₂‖ := mul_nonneg hr0.le (norm_nonneg x₂)
    have hnn2 : 0 ≤ √(r * (1 - r)) * ‖x₁‖ := mul_nonneg (Real.sqrt_nonneg _) hx1_pos.le
    nlinarith only [hsq, hnn1, hnn2]
  have h1_ratio : r / ‖x₁‖ ≤ √r := by
    rw [div_le_iff₀ hx1_pos]
    have hsq : r = √r * √r := (Real.mul_self_sqrt hr0.le).symm
    have hsr_nn := Real.sqrt_nonneg r
    nlinarith only [hsq, hx1_gt, hsr_nn]
  have hdiv : r * kthSingVal B₂ k / σ ≤
      r * spectralOpNorm (block11 hkd hkm' G) +
        (r * ‖x₂‖ / ‖x₁‖) * spectralOpNorm (block21 hkd hkm' G) +
        (r / ‖x₁‖) * spectralOpNorm (blockR hkm' G) := by
    have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ r / (σ * ‖x₁‖) by positivity)
    refine le_of_eq_of_le ?_ (hmul.trans_eq ?_)
    · field_simp [hσ.ne', hx1_pos.ne']
    · field_simp [hσ.ne', hx1_pos.ne']
  refine hdiv.trans ?_
  have hb21 := mul_le_mul_of_nonneg_right hx2_ratio (spectralOpNorm_nonneg (block21 hkd hkm' G))
  have hbR := mul_le_mul_of_nonneg_right h1_ratio (spectralOpNorm_nonneg (blockR hkm' G))
  linarith only [hb21, hbR]

end OrthogonalRotationAndBlocks

/-! ### Section 3: Lemma 2.6 (`lemma:fourth-term`, `main.tex:251-254`) -/

section Lemma26Theorem

/-- **Lemma 2.6** (`lemma:fourth-term`, `main.tex:251-254`, literal constant `4`):
for all even `n = 2m ≥ 2`, `d ≤ n`, `1 ≤ k ≤ min d m`, `0 < σ`, `k`-dimensional subspace `V`
containing all columns of `B`, and `rank (secondHalfData B) = k`, with probability at least
`1 - 1 / (2 n²)`, simultaneously for all `j : Fin m`,
`|⟪B^{(1)} x_j, (P_{U^{(2)}} - P_V) B^{(1)} x_j⟫| ≤ (4 σ √n / s_k(B^{(2)})) ‖B^{(1)} x_j‖²`. -/
theorem lemma_fourth_term {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 1 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    {σ : ℝ} (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : (secondHalfData B).rank = k)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 - 1 / (2 * ((2 * m : ℕ) : ℝ) ^ 2) ≤
      P.real {w | ∀ j : Fin m,
        |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
            (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
              (Matrix.toEuclideanLin (firstHalf B) (diffVec m j)) -
            V.starProjection (Matrix.toEuclideanLin (firstHalf B) (diffVec m j))⟫| ≤
        (4 * σ * √((2 * m : ℕ) : ℝ) / kthSingVal (secondHalfData B) k) *
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  set B₂ := secondHalfData B
  set nR : ℝ := ((2 * m : ℕ) : ℝ)
  have hsk_pos : 0 < kthSingVal B₂ k := (kthSingVal_pos_iff B₂ hk1).mpr hrank.ge
  have hn_pos : 0 < nR := by dsimp only [nR]; positivity
  set r : ℝ := 4 * σ * √nR / kthSingVal B₂ k
  have hr_pos : 0 < r := by positivity
  have hdet_imp : ∀ w : Ω,
      spectralOpNorm (orthProjMatrix (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm) -
        orthProjMatrix V) ^ 2 ≤ r →
      ∀ j : Fin m,
        |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
            (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
              (Matrix.toEuclideanLin (firstHalf B) (diffVec m j)) -
            V.starProjection (Matrix.toEuclideanLin (firstHalf B) (diffVec m j))⟫| ≤
          r * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2 := by
    intro w hw j
    set U₂ := topLeftSingularSubspace (secondHalfData (B + C w)) k hkm
    set v := Matrix.toEuclideanLin (firstHalf B) (diffVec m j)
    have hv_mem : v ∈ V := mem_of_cols_mem (cols_mem_firstHalf hV) (diffVec m j)
    rw [inner_proj_sub_proj_eq_neg_norm_sq U₂ V hv_mem, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hdiff_eq : U₂.starProjection v - V.starProjection v =
        Matrix.toEuclideanLin (orthProjMatrix U₂ - orthProjMatrix V) v := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_orthProjMatrix,
        toEuclideanLin_orthProjMatrix]
      rfl
    rw [hdiff_eq]
    have hnorm := norm_toEuclideanLin_le_spectralOpNorm_mul
      (orthProjMatrix U₂ - orthProjMatrix V) v
    calc ‖Matrix.toEuclideanLin (orthProjMatrix U₂ - orthProjMatrix V) v‖ ^ 2
        ≤ (spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
      _ ≤ r * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  -- Case 1: `1 ≤ r` — holds deterministically with probability `1`:
  by_cases hr1 : 1 ≤ r
  · have huniv : Set.univ ⊆ {w : Ω | ∀ j : Fin m,
        |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
            (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
              (Matrix.toEuclideanLin (firstHalf B) (diffVec m j)) -
            V.starProjection (Matrix.toEuclideanLin (firstHalf B) (diffVec m j))⟫| ≤
          r * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2} := by
      intro w _
      refine hdet_imp w ?_
      set U₂ := topLeftSingularSubspace (secondHalfData (B + C w)) k hkm
      have hU2_dim : Module.finrank ℝ U₂ = k :=
        (topSingularSubspacePair_spec (secondHalfData (B + C w)) hkm).2.1
      have hle1 : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ≤ 1 := by
        rw [← sinThetaOpDist_eq_spectralOpNorm_proj_sub_of_finrank_eq (hU2_dim.trans hdimV.symm)]
        exact sinThetaOpDist_le_one U₂ V
      have hsq1 : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ^ 2 ≤ 1 := by
        nlinarith [spectralOpNorm_nonneg (orthProjMatrix U₂ - orthProjMatrix V)]
      exact hsq1.trans hr1
    have h1 : (1 : ℝ) ≤
        P.real {w | ∀ j : Fin m,
          |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
              (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
                (Matrix.toEuclideanLin (firstHalf B) (diffVec m j)) -
              V.starProjection (Matrix.toEuclideanLin (firstHalf B) (diffVec m j))⟫| ≤
            r * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2} := by
      rw [← probReal_univ (μ := P)]; exact measureReal_mono huniv
    have hpos : 0 ≤ 1 / (2 * nR ^ 2) := by positivity
    linarith
  -- Case 2: `0 < r < 1` — SVD rotation + 3-block Gaussian concentration:
  push Not at hr1
  obtain ⟨U_B, V_B, hsvd⟩ := exists_svd_factorization B₂
  have hkd : k ≤ d := le_trans hkm (Nat.min_le_left d m)
  have hkm' : k ≤ m := le_trans hkm (Nat.min_le_right d m)
  let Gvec : Ω → EuclideanSpace ℝ (Fin d × Fin m) := fun w ↦
    WithLp.toLp 2 (fun p : Fin d × Fin m ↦
      (σ⁻¹ • ((U_B : Matrix (Fin d) (Fin d) ℝ)ᵀ * secondHalfData (C w) *
        (V_B : Matrix (Fin m) (Fin m) ℝ))) p.1 p.2)
  have hlaw_G : P.map Gvec = stdGaussian (EuclideanSpace ℝ (Fin d × Fin m)) :=
    law_orthConj_scaled_noise hσ (hasLaw_secondHalfData hC) U_B V_B
  have hG_aem : AEMeasurable Gvec P := by
    let φ : (Fin d × Fin m → ℝ) → EuclideanSpace ℝ (Fin d × Fin m) :=
      fun f ↦ WithLp.toLp 2 fun p ↦
        (σ⁻¹ • ((U_B : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Matrix.of fun i j ↦ f (i, j)) *
          (V_B : Matrix (Fin m) (Fin m) ℝ))) p.1 p.2
    have hm_φ : Measurable φ := by
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun p ↦ ?_)
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun c _ ↦ ?_)
      exact (Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul (measurable_pi_apply (a, c))).mul measurable_const
    have hcomp : Gvec = φ ∘ (fun w p ↦ secondHalfData (C w) p.1 p.2) := by
      ext w p; rfl
    rw [hcomp]
    exact hm_φ.comp_aemeasurable (hasLaw_secondHalfData hC).aemeasurable
  let a : ℝ := r
  let b : ℝ := √(r * (1 - r))
  let c : ℝ := √r
  let Lc : ℝ := if k < m then 2 else 1
  let L : ℝ := √(r * Lc)
  let t : ℝ := √(2 * Real.log (2 * nR ^ 2))
  have hLc_pos : 0 < Lc := by dsimp only [Lc]; split_ifs <;> norm_num
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have h2n2_ge : (1 : ℝ) ≤ 2 * nR ^ 2 := by
    have : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast (by omega : 2 ≤ 2 * m)
    nlinarith
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hL_sq : a ^ 2 + b ^ 2 + (if k < m then c ^ 2 else 0) ≤ L ^ 2 := by
    dsimp only [a, b, c, L, Lc]
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt hr_pos.le]
    split_ifs <;> rw [Real.sq_sqrt (by positivity)] <;> ring_nf <;> linarith
  let E1 := ∫ y, spectralOpNorm (vecToMatrix y) ∂(stdGaussian (EuclideanSpace ℝ (Fin k × Fin k)))
  let E2 := ∫ y, spectralOpNorm (vecToMatrix y)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin (d - k) × Fin k)))
  let ER := ∫ y, spectralOpNorm (vecToMatrix y)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d × Fin (m - k))))
  let S_bad : Set (EuclideanSpace ℝ (Fin d × Fin m)) :=
    {x | a * E1 + b * E2 + c * ER + L * t <
      a * spectralOpNorm (block11 hkd hkm' (vecToMatrix x)) +
        b * spectralOpNorm (block21 hkd hkm' (vecToMatrix x)) +
        c * spectralOpNorm (blockR hkm' (vecToMatrix x))}
  have hm_Sbad : MeasurableSet S_bad := by
    have hc11 : Continuous (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
        spectralOpNorm (block11 hkd hkm' (vecToMatrix x))) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
          spectralOpNorm (block11 hkd hkm' (vecToMatrix x))) =
          (fun y : EuclideanSpace ℝ (Fin k × Fin k) ↦ spectralOpNorm (vecToMatrix y)) ∘
            (fun x ↦ WithLp.toLp 2 fun q : Fin k × Fin k ↦
              x.ofLp (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩)) := by
        ext x; congr 1; ext i j; rw [block11_apply, vecToMatrix_apply, vecToMatrix_apply]
      rw [heq]
      exact (lipschitzWith_spectralOpNorm_vecToMatrix k k).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦
          (continuous_apply ((⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩) : Fin d × Fin m)).comp
            (PiLp.continuous_ofLp 2 _)))
    have hc21 : Continuous (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
        spectralOpNorm (block21 hkd hkm' (vecToMatrix x))) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
          spectralOpNorm (block21 hkd hkm' (vecToMatrix x))) =
          (fun y : EuclideanSpace ℝ (Fin (d - k) × Fin k) ↦ spectralOpNorm (vecToMatrix y)) ∘
            (fun x ↦ WithLp.toLp 2 fun q : Fin (d - k) × Fin k ↦
              x.ofLp (⟨k + q.1.1, by omega⟩, ⟨q.2.1, by omega⟩)) := by
        ext x; congr 1; ext i j; rw [block21_apply, vecToMatrix_apply, vecToMatrix_apply]
      rw [heq]
      exact (lipschitzWith_spectralOpNorm_vecToMatrix (d - k) k).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦
          (continuous_apply ((⟨k + q.1.1, by omega⟩, ⟨q.2.1, by omega⟩) : Fin d × Fin m)).comp
            (PiLp.continuous_ofLp 2 _)))
    have hcR : Continuous (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
        spectralOpNorm (blockR hkm' (vecToMatrix x))) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d × Fin m) ↦
          spectralOpNorm (blockR hkm' (vecToMatrix x))) =
          (fun y : EuclideanSpace ℝ (Fin d × Fin (m - k)) ↦ spectralOpNorm (vecToMatrix y)) ∘
            (fun x ↦ WithLp.toLp 2 fun q : Fin d × Fin (m - k) ↦
              x.ofLp (q.1, ⟨k + q.2.1, by omega⟩)) := by
        ext x; congr 1; ext i j; rw [blockR_apply, vecToMatrix_apply, vecToMatrix_apply]
      rw [heq]
      exact (lipschitzWith_spectralOpNorm_vecToMatrix d (m - k)).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦
          (continuous_apply ((q.1, ⟨k + q.2.1, by omega⟩) : Fin d × Fin m)).comp
            (PiLp.continuous_ofLp 2 _)))
    exact measurableSet_lt measurable_const
      (((continuous_const.mul hc11).add (continuous_const.mul hc21)).add
        (continuous_const.mul hcR)).measurable
  have hP_bad : P.real (Gvec ⁻¹' S_bad) ≤ 1 / (2 * nR ^ 2) := by
    have hmap_eq : P.real (Gvec ⁻¹' S_bad) =
        (stdGaussian (EuclideanSpace ℝ (Fin d × Fin m))).real S_bad := by
      rw [Measure.real_def, Measure.real_def, ← Measure.map_apply_of_aemeasurable hG_aem hm_Sbad,
        hlaw_G]
    rw [hmap_eq]
    have htail := stdGaussian_three_block_opNorm_tail hkd hkm' hr_pos.le (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hL_pos ht_nn hL_sq
    refine htail.trans_eq ?_
    have harg : -t ^ 2 / 2 = -Real.log (2 * nR ^ 2) := by
      have hlog_nn : 0 ≤ Real.log (2 * nR ^ 2) := Real.log_nonneg h2n2_ge
      dsimp only [t]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (2 * nR ^ 2))]
      ring
    rw [harg, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 * nR ^ 2), one_div]
  have hnum := three_block_mean_plus_dev_lt hm hd hk1 hkm hr_pos hr1.le
  have hLt_eq : L * t = √r * √(Lc * (2 * Real.log (2 * nR ^ 2))) := by
    dsimp only [L, t]
    rw [Real.sqrt_mul hr_pos.le, mul_assoc, ← Real.sqrt_mul hLc_pos.le]
  have hnum' : a * E1 + b * E2 + c * ER + L * t < 4 * √nR := by
    dsimp only [a, b, c]
    rw [hLt_eq]
    have : r * E1 + √(r * (1 - r)) * E2 + √r * ER +
        √r * √(Lc * (2 * Real.log (2 * nR ^ 2))) =
        r * E1 + √(r * (1 - r)) * E2 +
        √r * (ER + √(Lc * (2 * Real.log (2 * nR ^ 2)))) := by ring
    linarith
  refine probReal_ge_of_bad_compl_subset ?_ hP_bad
  intro w hw
  refine hdet_imp w ?_
  by_contra hgt
  push Not at hgt
  have hgt' : r < spectralOpNorm
      (orthProjMatrix (topLeftSingularSubspace (B₂ + secondHalfData (C w)) k hkm) -
        orthProjMatrix V) ^ 2 := by
    rwa [← secondHalfData_add]
  have hpert := three_block_perturbation_bound hk1 hkm hσ hr_pos hr1 hdimV
    (cols_mem_secondHalfData hV) hrank hsvd hgt'
  have hr_eq : r * kthSingVal B₂ k / σ = 4 * √nR := by
    dsimp only [r]; field_simp [hsk_pos.ne', hσ.ne']
  rw [hr_eq] at hpert
  have hGmat : vecToMatrix (Gvec w) =
      σ⁻¹ • ((U_B : Matrix (Fin d) (Fin d) ℝ)ᵀ * secondHalfData (C w) *
        (V_B : Matrix (Fin m) (Fin m) ℝ)) := vecToMatrix_toLp _
  simp only [Set.mem_compl_iff, Set.mem_preimage, S_bad, Set.mem_ofPred_eq, hGmat] at hw
  exact hw (lt_of_lt_of_le hnum' hpert)

end Lemma26Theorem

end Papers.arxiv_2604_03831

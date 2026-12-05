module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu,
   Xiaofeng Zhang, Li Zhang, "Image Encryption via Data-Identified Discrete Chaotic Maps",
   arXiv:2605.21118, https://arxiv.org/abs/2605.21118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.ChiSquare
public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2605_21118.Encryption

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptographic Security and Statistical Evaluation Metrics (`arXiv:2605.21118`)

Formalizes the quantitative security evaluation metrics and theoretical benchmarks from
Section 5.2–5.5 (Eqs. 18–26) of Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu, Xiaofeng Zhang,
and Li Zhang, *Image Encryption via Data-Identified Discrete Chaotic Maps* (`arXiv:2605.21118`),
reusing `Cslib.Probability.PMF`, `Cslib.Probability.StatisticalDistance`,
`CslibFrontier.Probability.ChiSquare`, and `CslibFrontier.Probability.Entropy`.

## Main definitions

- `Papers.arxiv_2605_21118.npcrGen`, `Papers.arxiv_2605_21118.uaciGen`,
  `Papers.arxiv_2605_21118.npcr`, and `Papers.arxiv_2605_21118.uaci`: Normalized Pixel
  Change Rate (Eq. 18) and Unified Average Change Intensity (Eq. 19).
- `Papers.arxiv_2605_21118.observedCount`, `Papers.arxiv_2605_21118.histogramPMF`,
  `Papers.arxiv_2605_21118.expectedFreq`, and `Papers.arxiv_2605_21118.chiSquareStat`:
  empirical grayscale histogram PMF and chi-square uniformity statistic (Eq. 21).
- `Papers.arxiv_2605_21118.sampleMean`, `Papers.arxiv_2605_21118.sampleVar`,
  `Papers.arxiv_2605_21118.sampleCov`, and `Papers.arxiv_2605_21118.pearsonCorr`:
  adjacent-pixel sample statistics and correlation coefficient `r_{xy}` (Eqs. 22–25).
- `Papers.arxiv_2605_21118.imageEntropy`: base-2 Shannon information entropy in bits
  (Eq. 26) via `Cslib.Probability.PMF.entropy`.

## Main results

- `Papers.arxiv_2605_21118.expected_npcr_256` and
  `Papers.arxiv_2605_21118.expected_uaci_256`: exact closed-form expectations of NPCR
  (`255 / 256 * 100 = 99.609375%`) and UACI (`257 / 768 * 100 ≈ 33.4635%`) for two
  independent uniformly distributed `M × N` 8-bit grayscale images (Eq. 20, `main.tex:404-410`).
- `Papers.arxiv_2605_21118.chiSquareStat_eq_mul_pmfChiSquare` and
  `Papers.arxiv_2605_21118.chiSquareStat_eq_zero_iff`: exact bridge to
  `Cslib.Probability.PMF.chiSquare` and uniformity characterization (`main.tex:459-464`).
- `Papers.arxiv_2605_21118.abs_pearsonCorr_le_one` and
  `Papers.arxiv_2605_21118.pearsonCorr_self`: Cauchy–Schwarz bound `|r_{xy}| ≤ 1` and
  unit self-correlation (`main.tex:485-496`).
- `Papers.arxiv_2605_21118.imageEntropy_le_eight`,
  `Papers.arxiv_2605_21118.pmf_entropy_eq_eight_iff`, and
  `Papers.arxiv_2605_21118.imageEntropy_eq_eight_iff`: proof that 8-bit grayscale
  information entropy lies in `[0, 8]` and attains its maximum value `8` if and only if all
  256 gray levels are equally likely (`main.tex:565-568`).
- `Papers.arxiv_2605_21118.histogramPMF_scrambleImage`,
  `Papers.arxiv_2605_21118.chiSquareStat_scrambleImage`, and
  `Papers.arxiv_2605_21118.imageEntropy_scrambleImage`: invariance of histogram,
  chi-square statistic, and information entropy under row/column scrambling (Eq. 11).
-/

public section

namespace Papers.arxiv_2605_21118

open Cslib.Probability
open scoped Cslib.Probability.PMF

/-! ### NPCR and UACI Definitions and Basic Properties (Section 5.2, Eqs. 18–19) -/

/-- Indicator function `D(i, j) = 1` if `a ≠ b` and `0` otherwise (`main.tex:397`). -/
noncomputable def pixelDiff {L : ℕ} (a b : ZMod L) : ℝ := by
  classical exact if a ≠ b then 1 else 0

/-- General `L`-level Normalized Pixel Change Rate (percentage, `main.tex:395`, Eq. 18). -/
noncomputable def npcrGen {M N L : ℕ}
    (C₁ C₂ : Matrix (Fin M) (Fin N) (ZMod L)) : ℝ :=
  (1 / ((M * N : ℕ) : ℝ)) * (∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j)) * 100

/-- General `L`-level Unified Average Change Intensity (percentage, `main.tex:401`, Eq. 19). -/
noncomputable def uaciGen {M N L : ℕ}
    (C₁ C₂ : Matrix (Fin M) (Fin N) (ZMod L)) : ℝ :=
  (∑ i : Fin M, ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)|) * 100 /
    (((M * N : ℕ) * (L - 1 : ℕ) : ℕ) : ℝ)

/-- Degenerate `L = 1` gray-level UACI vanishes identically (showing `2 ≤ L` is sharp in
`expected_uaciGen`). -/
theorem uaciGen_one {M N : ℕ} (C₁ C₂ : Matrix (Fin M) (Fin N) (ZMod 1)) :
    uaciGen C₁ C₂ = 0 := by
  unfold uaciGen
  simp

/-- Normalized Pixel Change Rate (NPCR, Eq. 18) for `M × N` 8-bit grayscale images
(`main.tex:395`). -/
noncomputable def npcr {M N : ℕ} (C₁ C₂ : GrayImage M N) : ℝ :=
  npcrGen C₁ C₂

/-- Unified Average Change Intensity (UACI, Eq. 19) for `M × N` 8-bit grayscale images
(`main.tex:401`). -/
noncomputable def uaci {M N : ℕ} (C₁ C₂ : GrayImage M N) : ℝ :=
  uaciGen C₁ C₂

/-- `pixelDiff` is nonnegative. -/
theorem pixelDiff_nonneg {L : ℕ} (a b : ZMod L) : 0 ≤ pixelDiff a b := by
  classical
  unfold pixelDiff
  split_ifs <;> norm_num

/-- `pixelDiff` is bounded above by `1`. -/
theorem pixelDiff_le_one {L : ℕ} (a b : ZMod L) : pixelDiff a b ≤ 1 := by
  classical
  unfold pixelDiff
  split_ifs <;> norm_num

/-- Symmetry of `pixelDiff`. -/
theorem pixelDiff_symm {L : ℕ} (a b : ZMod L) : pixelDiff a b = pixelDiff b a := by
  classical
  unfold pixelDiff
  by_cases h : a = b
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- NPCR is nonnegative. -/
theorem npcr_nonneg {M N : ℕ} (C₁ C₂ : GrayImage M N) : 0 ≤ npcr C₁ C₂ := by
  unfold npcr npcrGen
  have hsum : 0 ≤ ∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pixelDiff_nonneg _ _
  positivity

/-- NPCR is bounded above by `100%` for any nonempty image dimensions `M, N > 0`. -/
theorem npcr_le_100 {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (C₁ C₂ : GrayImage M N) :
    npcr C₁ C₂ ≤ 100 := by
  unfold npcr npcrGen
  have hMN : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hM hN
  have hsum : (∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j)) ≤ ((M * N : ℕ) : ℝ) := by
    calc
      (∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j))
          ≤ ∑ _i : Fin M, ∑ _j : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ pixelDiff_le_one _ _
      _ = ((M * N : ℕ) : ℝ) := by simp
  have hdiv : (1 / ((M * N : ℕ) : ℝ)) *
      (∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j)) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hMN]
    linarith
  linarith

/-- Symmetry of NPCR. -/
theorem npcr_symm {M N : ℕ} (C₁ C₂ : GrayImage M N) : npcr C₁ C₂ = npcr C₂ C₁ := by
  unfold npcr npcrGen
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ pixelDiff_symm _ _

/-- NPCR vanishes if and only if the two images are identical (when `M, N > 0`). -/
theorem npcr_eq_zero_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (C₁ C₂ : GrayImage M N) :
    npcr C₁ C₂ = 0 ↔ C₁ = C₂ := by
  unfold npcr npcrGen
  have hMN : ((M * N : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hM hN).ne'
  constructor
  · intro h
    have hsum0 : ∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j) = 0 := by
      have h1 : (1 / ((M * N : ℕ) : ℝ)) *
          (∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j)) = 0 := by
        linarith
      rcases mul_eq_zero.1 h1 with hinv | hs
      · exact absurd hinv (by positivity)
      · exact hs
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ pixelDiff_nonneg _ _).1 hsum0
    ext i j
    have hij : pixelDiff (C₁ i j) (C₂ i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ pixelDiff_nonneg _ _).1
        (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
    classical
    unfold pixelDiff at hij
    by_contra hne
    simp [hne] at hij
  · intro heq
    subst heq
    have hzero : ∀ i j, pixelDiff (C₁ i j) (C₁ i j) = 0 := fun i j ↦ by
      classical
      simp [pixelDiff]
    simp [hzero]

/-- UACI is nonnegative. -/
theorem uaci_nonneg {M N : ℕ} (C₁ C₂ : GrayImage M N) : 0 ≤ uaci C₁ C₂ := by
  unfold uaci uaciGen
  have hsum : 0 ≤ ∑ i : Fin M, ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

/-- Pixelwise bound `|a.val - b.val| ≤ 255 * D(a, b)` for 8-bit grayscale values. -/
private theorem abs_val_sub_le_255_mul_pixelDiff (a b : ZMod 256) :
    |(a.val : ℝ) - (b.val : ℝ)| ≤ 255 * pixelDiff a b := by
  classical
  by_cases h : a = b
  · subst h
    simp [pixelDiff]
  · simp only [pixelDiff, ne_eq, h, not_false_eq_true, ↓reduceIte, mul_one]
    have ha : (a.val : ℝ) ≤ 255 := by
      have : a.val ≤ 255 := Nat.lt_succ_iff.1 (ZMod.val_lt a)
      exact_mod_cast this
    have hb : (b.val : ℝ) ≤ 255 := by
      have : b.val ≤ 255 := Nat.lt_succ_iff.1 (ZMod.val_lt b)
      exact_mod_cast this
    have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- UACI never exceeds NPCR (for `M, N > 0`). -/
theorem uaci_le_npcr {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (C₁ C₂ : GrayImage M N) :
    uaci C₁ C₂ ≤ npcr C₁ C₂ := by
  unfold uaci uaciGen npcr npcrGen
  have hMN : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hN
  have hsum :
      (∑ i : Fin M, ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)|) ≤
        255 * ∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ abs_val_sub_le_255_mul_pixelDiff _ _
  have hden : (((M * N : ℕ) * (256 - 1 : ℕ) : ℕ) : ℝ) = ((M * N : ℕ) : ℝ) * 255 := by
    push_cast
    ring
  rw [hden, div_le_iff₀ (by positivity)]
  calc
    (∑ i : Fin M, ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)|) * 100
        ≤ (255 * ∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j)) * 100 := by
            linarith
    _ = 1 / ((M * N : ℕ) : ℝ) *
          (∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j)) * 100 *
          (((M * N : ℕ) : ℝ) * 255) := by
            field_simp [hMN.ne']

/-- UACI is bounded above by `100%` for any nonempty image dimensions `M, N > 0`. -/
theorem uaci_le_100 {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (C₁ C₂ : GrayImage M N) :
    uaci C₁ C₂ ≤ 100 :=
  (uaci_le_npcr hM hN C₁ C₂).trans (npcr_le_100 hM hN C₁ C₂)

/-- Symmetry of UACI. -/
theorem uaci_symm {M N : ℕ} (C₁ C₂ : GrayImage M N) : uaci C₁ C₂ = uaci C₂ C₁ := by
  unfold uaci uaciGen
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _

/-- UACI vanishes if and only if the two images are identical (when `M, N > 0`). -/
theorem uaci_eq_zero_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (C₁ C₂ : GrayImage M N) :
    uaci C₁ C₂ = 0 ↔ C₁ = C₂ := by
  unfold uaci uaciGen
  have hden : (0 : ℝ) < (((M * N : ℕ) * (256 - 1 : ℕ) : ℕ) : ℝ) := by
    have h1 : 0 < M * N * 255 := Nat.mul_pos (Nat.mul_pos hM hN) (by decide)
    exact_mod_cast h1
  constructor
  · intro h
    have hmul0 :
        (∑ i : Fin M, ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)|) * 100 = 0 :=
      (div_eq_zero_iff.1 h).resolve_right hden.ne'
    have hsum0 : ∑ i : Fin M, ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)| = 0 := by
      linarith
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin M)),
        ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ abs_nonneg _).1 hsum0
    ext i j
    have hij : |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg _).1
        (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hval : ((C₁ i j).val : ℝ) = ((C₂ i j).val : ℝ) := sub_eq_zero.1 (abs_eq_zero.1 hij)
    have hnat : (C₁ i j).val = (C₂ i j).val := by exact_mod_cast hval
    exact ZMod.val_injective 256 hnat
  · intro heq
    subst heq
    simp

/-- Simultaneous row/column scrambling leaves NPCR unchanged. -/
theorem npcr_scrambleImage {M N : ℕ} (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N))
    (C₁ C₂ : GrayImage M N) :
    npcr (scrambleImage rPerm cPerm C₁) (scrambleImage rPerm cPerm C₂) = npcr C₁ C₂ := by
  unfold npcr npcrGen
  congr 2
  simp only [scrambleImage_apply]
  calc
    (∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ (rPerm i) (cPerm j)) (C₂ (rPerm i) (cPerm j)))
        = ∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ (rPerm i) j) (C₂ (rPerm i) j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Equiv.sum_comp cPerm (fun j ↦ pixelDiff (C₁ (rPerm i) j) (C₂ (rPerm i) j))
    _ = ∑ i : Fin M, ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j) :=
          Equiv.sum_comp rPerm (fun i ↦ ∑ j : Fin N, pixelDiff (C₁ i j) (C₂ i j))

/-- Simultaneous row/column scrambling leaves UACI unchanged. -/
theorem uaci_scrambleImage {M N : ℕ} (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N))
    (C₁ C₂ : GrayImage M N) :
    uaci (scrambleImage rPerm cPerm C₁) (scrambleImage rPerm cPerm C₂) = uaci C₁ C₂ := by
  unfold uaci uaciGen
  congr 2
  simp only [scrambleImage_apply]
  calc
    (∑ i : Fin M, ∑ j : Fin N,
        |((C₁ (rPerm i) (cPerm j)).val : ℝ) - ((C₂ (rPerm i) (cPerm j)).val : ℝ)|)
        = ∑ i : Fin M, ∑ j : Fin N,
            |((C₁ (rPerm i) j).val : ℝ) - ((C₂ (rPerm i) j).val : ℝ)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Equiv.sum_comp cPerm
              (fun j ↦ |((C₁ (rPerm i) j).val : ℝ) - ((C₂ (rPerm i) j).val : ℝ)|)
    _ = ∑ i : Fin M, ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)| :=
          Equiv.sum_comp rPerm
            (fun i ↦ ∑ j : Fin N, |((C₁ i j).val : ℝ) - ((C₂ i j).val : ℝ)|)

/-! ### Exact Theoretical Ideal Expectations for NPCR and UACI (Section 5.2, Eq. 20) -/

private theorem sum_weighted_double_sum {α : Type*} [Fintype α] {M N : ℕ}
    (w : α → ℝ) (f : α → Fin M → Fin N → ℝ) (c : ℝ) :
    (∑ x : α, w x * (c * ∑ i : Fin M, ∑ j : Fin N, f x i j)) =
      c * ∑ i : Fin M, ∑ j : Fin N, ∑ x : α, w x * f x i j := by
  calc
    (∑ x : α, w x * (c * ∑ i : Fin M, ∑ j : Fin N, f x i j))
        = ∑ x : α, c * ∑ i : Fin M, ∑ j : Fin N, w x * f x i j := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hinner :
                (∑ i : Fin M, ∑ j : Fin N, w x * f x i j) =
                  w x * ∑ i : Fin M, ∑ j : Fin N, f x i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
            rw [hinner]
            ring
    _ = c * ∑ x : α, ∑ i : Fin M, ∑ j : Fin N, w x * f x i j := by
          rw [← Finset.mul_sum]
    _ = c * ∑ i : Fin M, ∑ j : Fin N, ∑ x : α, w x * f x i j := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_comm

private theorem sum_pixelDiff_zmod (L : ℕ) [NeZero L] :
    (∑ a : ZMod L, ∑ b : ZMod L, pixelDiff a b) = ((L : ℝ) * ((L - 1 : ℕ) : ℝ)) := by
  classical
  have hinner : ∀ a : ZMod L, ∑ b : ZMod L, pixelDiff a b = ((L - 1 : ℕ) : ℝ) := by
    intro a
    unfold pixelDiff
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun b : ZMod L ↦ a ≠ b) = Finset.univ.erase a := by
      ext b
      simp [ne_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ZMod.card]
  simp [hinner, ZMod.card]

private theorem sum_fin_sub_self (n : ℕ) :
    (∑ k : Fin n, ((n : ℝ) - (k.val : ℝ))) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit :
        (∑ k : Fin n, (((n + 1 : ℕ) : ℝ) - (k.val : ℝ))) =
          (∑ k : Fin n, ((n : ℝ) - (k.val : ℝ))) + ∑ _k : Fin n, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hsplit, ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring

private theorem sum_abs_sub_fin (L : ℕ) :
    (∑ a : Fin L, ∑ b : Fin L, |(a.val : ℝ) - (b.val : ℝ)|) =
      (L : ℝ) * ((L : ℝ) ^ 2 - 1) / 3 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hrow :
        (∑ a : Fin n, ∑ b : Fin (n + 1), |((a.castSucc).val : ℝ) - (b.val : ℝ)|) =
          (∑ a : Fin n, ∑ b : Fin n, |(a.val : ℝ) - (b.val : ℝ)|) +
            ∑ a : Fin n, ((n : ℝ) - (a.val : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      have hle : (a.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast a.isLt.le
      rw [abs_of_nonpos (by linarith)]
      ring
    have hlast :
        (∑ b : Fin (n + 1), |((Fin.last n).val : ℝ) - (b.val : ℝ)|) =
          ∑ b : Fin n, ((n : ℝ) - (b.val : ℝ)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, sub_self, abs_zero, add_zero]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hle : (b.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast b.isLt.le
      exact abs_of_nonneg (by linarith)
    rw [hrow, hlast, ih, sum_fin_sub_self]
    push_cast
    ring

private theorem sum_abs_val_sub_zmod (L : ℕ) [NeZero L] :
    (∑ a : ZMod L, ∑ b : ZMod L, |(a.val : ℝ) - (b.val : ℝ)|) =
      (L : ℝ) * ((L : ℝ) ^ 2 - 1) / 3 := by
  let e : Fin L ≃ ZMod L :=
    { toFun := fun x ↦ (x.val : ZMod L)
      invFun := fun a ↦ ⟨a.val, ZMod.val_lt a⟩
      left_inv := fun x ↦ Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      right_inv := fun a ↦ ZMod.natCast_zmod_val a }
  have hval : ∀ x : Fin L, (e x).val = x.val := fun x ↦ ZMod.val_natCast_of_lt x.isLt
  rw [← Equiv.sum_comp e]
  calc
    (∑ a : Fin L, ∑ b : ZMod L, |((e a).val : ℝ) - (b.val : ℝ)|)
        = ∑ a : Fin L, ∑ b : Fin L, |((e a).val : ℝ) - ((e b).val : ℝ)| := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            exact (Equiv.sum_comp e _).symm
    _ = ∑ a : Fin L, ∑ b : Fin L, |(a.val : ℝ) - (b.val : ℝ)| := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hval a, hval b]
    _ = (L : ℝ) * ((L : ℝ) ^ 2 - 1) / 3 := sum_abs_sub_fin L

private theorem uniformOfFintype_matrix_map_entry {M N L : ℕ} [NeZero L]
    (i : Fin M) (j : Fin N) :
    (PMF.uniformOfFintype (Matrix (Fin M) (Fin N) (ZMod L))).map (fun C ↦ C i j) =
      PMF.uniformOfFintype (ZMod L) := by
  classical
  let eSplit :
      Matrix (Fin M) (Fin N) (ZMod L) ≃
        ZMod L × ({ p : Fin M × Fin N // p ≠ (i, j) } → ZMod L) :=
    { toFun := fun C ↦ (C i j, fun p ↦ C p.1.1 p.1.2)
      invFun := fun pair r c ↦ if h : (r, c) = (i, j) then pair.1 else pair.2 ⟨(r, c), h⟩
      left_inv := fun C ↦ by
        ext r c
        by_cases h : (r, c) = (i, j)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp
        · simp [h]
      right_inv := fun pair ↦ by
        ext
        · simp
        · rename_i p
          simp [p.2] }
  have hcomp : (fun C : Matrix (Fin M) (Fin N) (ZMod L) ↦ C i j) = Prod.fst ∘ eSplit := by
    funext C
    rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv eSplit]
  exact PMF.uniformOfFintype_prod_map_fst

private theorem expected_pixelwise_uniform {M N L : ℕ} [NeZero L]
    (g : ZMod L → ZMod L → ℝ) (i : Fin M) (j : Fin N) :
    ∑ pair : Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L),
      ((PMF.uniformOfFintype _) pair).toReal * g (pair.1 i j) (pair.2 i j) =
      (1 / ((L : ℝ) ^ 2)) * ∑ a : ZMod L, ∑ b : ZMod L, g a b := by
  let evalPair :
      Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L) →
        ZMod L × ZMod L :=
    fun pair ↦ (pair.1 i j, pair.2 i j)
  have hmap :
      (PMF.uniformOfFintype
        (Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L))).map evalPair =
        PMF.uniformOfFintype (ZMod L × ZMod L) := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    have hinner : ∀ C₁ : Matrix (Fin M) (Fin N) (ZMod L),
        ((PMF.uniformOfFintype (Matrix (Fin M) (Fin N) (ZMod L))).map fun C₂ ↦ (C₁, C₂)).map
          evalPair = (PMF.uniformOfFintype (ZMod L)).map fun b ↦ (C₁ i j, b) := by
      intro C₁
      rw [PMF.map_comp]
      have hfn : evalPair ∘ (fun C₂ ↦ (C₁, C₂)) = (fun b ↦ (C₁ i j, b)) ∘ (fun C₂ ↦ C₂ i j) := rfl
      rw [hfn, ← PMF.map_comp, uniformOfFintype_matrix_map_entry i j]
    simp only [hinner]
    have houter :
        ((PMF.uniformOfFintype (Matrix (Fin M) (Fin N) (ZMod L))).bind
          fun C₁ ↦ (PMF.uniformOfFintype (ZMod L)).map fun b ↦ (C₁ i j, b)) =
          ((PMF.uniformOfFintype (Matrix (Fin M) (Fin N) (ZMod L))).map fun C₁ ↦ C₁ i j).bind
            fun a ↦ (PMF.uniformOfFintype (ZMod L)).map fun b ↦ (a, b) := by
      rw [PMF.bind_map]
      rfl
    rw [houter, uniformOfFintype_matrix_map_entry i j, PMF.uniformOfFintype_prod]
  have hsum := PMF.sum_map_mul
    (PMF.uniformOfFintype (Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L)))
    evalPair (fun p : ZMod L × ZMod L ↦ g p.1 p.2)
  rw [hmap] at hsum
  rw [← hsum, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_prod, ZMod.card]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  push_cast
  ring

/-- General theoretical ideal expected NPCR for two independent uniformly distributed `M × N`
`L`-level grayscale images: `E[NPCR] = ((L - 1) / L) * 100%` (Eq. 20, `main.tex:404-410`). -/
theorem expected_npcrGen {M N L : ℕ} [NeZero L] (hM : 0 < M) (hN : 0 < N) :
    ∑ pair : Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L),
      ((PMF.uniformOfFintype _) pair).toReal * npcrGen pair.1 pair.2 =
      ((L - 1 : ℕ) : ℝ) / (L : ℝ) * 100 := by
  have hMN : ((M * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hM hN).ne'
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hrew :
      (∑ pair : Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L),
          ((PMF.uniformOfFintype _) pair).toReal * npcrGen pair.1 pair.2) =
        ∑ pair : Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L),
          ((PMF.uniformOfFintype _) pair).toReal *
            ((1 / ((M * N : ℕ) : ℝ) * 100) *
              ∑ i : Fin M, ∑ j : Fin N, pixelDiff (pair.1 i j) (pair.2 i j)) := by
    refine Finset.sum_congr rfl fun pair _ ↦ ?_
    unfold npcrGen
    ring
  rw [hrew, sum_weighted_double_sum]
  simp only [expected_pixelwise_uniform, sum_pixelDiff_zmod, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hMN, hL]

/-- General theoretical ideal expected UACI for two independent uniformly distributed `M × N`
`L`-level grayscale images (`L ≥ 2`): `E[UACI] = ((L + 1) / (3 L)) * 100%`
(Eq. 20, `main.tex:404-410`). -/
theorem expected_uaciGen {M N L : ℕ} [NeZero L] (hM : 0 < M) (hN : 0 < N) (hL : 2 ≤ L) :
    ∑ pair : Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L),
      ((PMF.uniformOfFintype _) pair).toReal * uaciGen pair.1 pair.2 =
      ((L : ℝ) + 1) / (3 * (L : ℝ)) * 100 := by
  have hMN : ((M * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hM hN).ne'
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hLm1_pos : 0 < L - 1 := by omega
  have hLm1 : ((L - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hLm1_pos.ne'
  have hLm1_eq : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hrew :
      (∑ pair : Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L),
          ((PMF.uniformOfFintype _) pair).toReal * uaciGen pair.1 pair.2) =
        ∑ pair : Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L),
          ((PMF.uniformOfFintype _) pair).toReal *
            ((100 / (((M * N : ℕ) * (L - 1 : ℕ) : ℕ) : ℝ)) *
              ∑ i : Fin M, ∑ j : Fin N, |((pair.1 i j).val : ℝ) - ((pair.2 i j).val : ℝ)|) := by
    refine Finset.sum_congr rfl fun pair _ ↦ ?_
    unfold uaciGen
    ring
  rw [hrew, sum_weighted_double_sum]
  have hterm : ∀ (i : Fin M) (j : Fin N),
      (∑ pair : Matrix (Fin M) (Fin N) (ZMod L) × Matrix (Fin M) (Fin N) (ZMod L),
          ((PMF.uniformOfFintype _) pair).toReal *
            |((pair.1 i j).val : ℝ) - ((pair.2 i j).val : ℝ)|) =
        (1 / ((L : ℝ) ^ 2)) * ((L : ℝ) * ((L : ℝ) ^ 2 - 1) / 3) := by
    intro i j
    rw [expected_pixelwise_uniform (fun a b : ZMod L ↦ |(a.val : ℝ) - (b.val : ℝ)|) i j,
      sum_abs_val_sub_zmod]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfact : (L : ℝ) ^ 2 - 1 = ((L : ℝ) - 1) * ((L : ℝ) + 1) := by ring
  rw [hfact]
  push_cast
  rw [hLm1_eq]
  have hLm1' : (L : ℝ) - 1 ≠ 0 := by
    rw [← hLm1_eq]
    exact hLm1
  field_simp [hMN, hL0, hLm1']

/-- Exact theoretical ideal NPCR for 8-bit grayscale images (`L = 256`, Eq. 20,
`main.tex:408`): `E[NPCR] = 255 / 256 * 100 = 99.609375%` (rounded to `99.6094%` in Eq. 20). -/
theorem expected_npcr_256 {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    ∑ pair : GrayImage M N × GrayImage M N,
      ((PMF.uniformOfFintype _) pair).toReal * npcr pair.1 pair.2 =
      (255 : ℝ) / 256 * 100 := by
  simpa [npcr] using expected_npcrGen (L := 256) hM hN

/-- Four-decimal bracket verifying `99.6094%` in Eq. (20) (`main.tex:408`):
`99.60935 < 255 / 256 * 100 < 99.60945`. -/
theorem expected_npcr_256_approx :
    (9960935 / 100000 : ℝ) < (255 : ℝ) / 256 * 100 ∧
      (255 : ℝ) / 256 * 100 < (9960945 / 100000 : ℝ) := by
  norm_num

/-- Exact theoretical ideal UACI for 8-bit grayscale images (`L = 256`, Eq. 20,
`main.tex:409`): `E[UACI] = 257 / 768 * 100 ≈ 33.46354%` (rounded to `33.4635%` in Eq. 20). -/
theorem expected_uaci_256 {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    ∑ pair : GrayImage M N × GrayImage M N,
      ((PMF.uniformOfFintype _) pair).toReal * uaci pair.1 pair.2 =
      (257 : ℝ) / 768 * 100 := by
  have h := expected_uaciGen (L := 256) hM hN (by decide)
  simpa [uaci] using h.trans (by norm_num)

/-- Four-decimal bracket verifying `33.4635%` in Eq. (20) (`main.tex:409`):
`33.46345 < 257 / 768 * 100 < 33.46355`. -/
theorem expected_uaci_256_approx :
    (3346345 / 100000 : ℝ) < (257 : ℝ) / 768 * 100 ∧
      (257 : ℝ) / 768 * 100 < (3346355 / 100000 : ℝ) := by
  norm_num

/-! ### Grayscale Histogram and Chi-Square Uniformity Test (Section 5.3, Eq. 21) -/

/-- Observed pixel count `O_g` at gray level `g ∈ ZMod 256` (`main.tex:464`). -/
def observedCount {M N : ℕ} (img : GrayImage M N) (g : ZMod 256) : ℕ :=
  (Finset.univ.filter fun p : Fin M × Fin N ↦ img p.1 p.2 = g).card

/-- The observed histogram counts sum to the total number of pixels `M * N`. -/
theorem sum_observedCount {M N : ℕ} (img : GrayImage M N) :
    ∑ g : ZMod 256, observedCount img g = M * N := by
  unfold observedCount
  rw [← Finset.card_biUnion]
  · have hunion :
        (Finset.univ.biUnion fun g : ZMod 256 ↦
            Finset.univ.filter fun p : Fin M × Fin N ↦ img p.1 p.2 = g) = Finset.univ := by
      ext p
      simp
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)

/-- Empirical pixel grayscale distribution `p : PMF (ZMod 256)` induced by drawing a uniform
pixel position `(i, j)` in `Fin M × Fin N` (`main.tex:459, 565`). -/
noncomputable def histogramPMF {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N) :
    PMF (ZMod 256) :=
  (PMF.uniformOfFintype (Fin M × Fin N)).map fun p ↦ img p.1 p.2

/-- Exact empirical probability mass `p(g) = O_g / (M * N)` of gray level `g`. -/
theorem histogramPMF_apply_toReal {M N : ℕ} [NeZero M] [NeZero N]
    (img : GrayImage M N) (g : ZMod 256) :
    ((histogramPMF img) g).toReal = (observedCount img g : ℝ) / ((M * N : ℕ) : ℝ) := by
  unfold histogramPMF
  rw [PMF.toReal_uniformOfFintype_map_apply]
  simp [Finset.dens, observedCount, Fintype.card_prod]

/-- Row/column scrambling (Eq. 11) preserves the empirical pixel histogram PMF identically. -/
theorem histogramPMF_scrambleImage {M N : ℕ} [NeZero M] [NeZero N]
    (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N)) (img : GrayImage M N) :
    histogramPMF (scrambleImage rPerm cPerm img) = histogramPMF img := by
  unfold histogramPMF
  let e : (Fin M × Fin N) ≃ (Fin M × Fin N) := Equiv.prodCongr rPerm cPerm
  have hfn : (fun p : Fin M × Fin N ↦ scrambleImage rPerm cPerm img p.1 p.2) =
      (fun p : Fin M × Fin N ↦ img p.1 p.2) ∘ e := by
    funext p
    exact scrambleImage_apply rPerm cPerm img p.1 p.2
  rw [hfn, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]

/-- Row/column scrambling preserves every observed gray-level pixel count `O_g`. -/
theorem observedCount_scrambleImage {M N : ℕ}
    (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N)) (img : GrayImage M N)
    (g : ZMod 256) :
    observedCount (scrambleImage rPerm cPerm img) g = observedCount img g := by
  unfold observedCount
  simp only [scrambleImage_apply]
  refine Finset.card_bij (fun p _ ↦ (rPerm p.1, cPerm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (rPerm.injective h1) (cPerm.injective h2)
  · intro p hp
    refine ⟨(rPerm.symm p.1, cPerm.symm p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa using hp

/-- Expected frequency `E = (M * N) / 256` per gray level under uniformity (`main.tex:459`). -/
noncomputable def expectedFreq (M N : ℕ) : ℝ :=
  ((M * N : ℕ) : ℝ) / 256

/-- For a `256 × 256` image, the expected frequency per gray level is `256` (`main.tex:459`). -/
theorem expectedFreq_256 : expectedFreq 256 256 = 256 := by
  unfold expectedFreq
  norm_num

/-- Histogram chi-square goodness-of-fit statistic `χ² = ∑_{i=0}^{255} (O_i - E)^2 / E`
(`main.tex:461`, Eq. 21). -/
noncomputable def chiSquareStat {M N : ℕ} (img : GrayImage M N) : ℝ :=
  ∑ g : ZMod 256, ((observedCount img g : ℝ) - expectedFreq M N) ^ 2 / expectedFreq M N

/-- Exact bridge between Eq. (21) `chiSquareStat` and `Cslib.Probability.PMF.chiSquare`
(`CslibFrontier.Probability.ChiSquare`):
`χ² = (M * N) * PMF.chiSquare (histogramPMF img) (uniformOfFintype (ZMod 256))`. -/
theorem chiSquareStat_eq_mul_pmfChiSquare {M N : ℕ} [NeZero M] [NeZero N]
    (img : GrayImage M N) :
    chiSquareStat img =
      ((M * N : ℕ) : ℝ) * PMF.chiSquare (histogramPMF img) (PMF.uniformOfFintype (ZMod 256)) := by
  have hsupp : (histogramPMF img).support ⊆ (PMF.uniformOfFintype (ZMod 256)).support := by
    intro g _
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    simp [ZMod.card]
  rw [PMF.chiSquare_eq_sum hsupp, Finset.mul_sum]
  unfold chiSquareStat expectedFreq
  have hMN : ((M * N : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne N)
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [histogramPMF_apply_toReal, PMF.uniformOfFintype_apply]
  simp only [ENNReal.toReal_inv, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_ofNat]
  field_simp [hMN]

/-- The histogram chi-square statistic is nonnegative. -/
theorem chiSquareStat_nonneg {M N : ℕ} (img : GrayImage M N) :
    0 ≤ chiSquareStat img :=
  Finset.sum_nonneg fun _ _ ↦
    div_nonneg (sq_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by norm_num))

/-- The histogram chi-square statistic vanishes if and only if the histogram is exactly uniform
(`O_g = E = (M * N) / 256` for every gray level `g`). -/
theorem chiSquareStat_eq_zero_iff {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N) :
    chiSquareStat img = 0 ↔ ∀ g : ZMod 256, (observedCount img g : ℝ) = expectedFreq M N := by
  have hMN : ((M * N : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne N)
  have hsupp : (histogramPMF img).support ⊆ (PMF.uniformOfFintype (ZMod 256)).support := by
    intro g _
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    simp [ZMod.card]
  rw [chiSquareStat_eq_mul_pmfChiSquare, mul_eq_zero, or_iff_right hMN,
    PMF.chiSquare_eq_zero_iff hsupp]
  constructor
  · intro heq g
    have hval := congrArg (fun p : PMF (ZMod 256) ↦ (p g).toReal) heq
    rw [histogramPMF_apply_toReal, PMF.uniformOfFintype_apply] at hval
    simp only [ENNReal.toReal_inv, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_ofNat] at hval
    unfold expectedFreq
    field_simp [hMN] at hval ⊢
    linarith
  · intro hall
    ext g
    have hreal : ((histogramPMF img) g).toReal = ((PMF.uniformOfFintype (ZMod 256)) g).toReal := by
      rw [histogramPMF_apply_toReal, hall g, expectedFreq, PMF.uniformOfFintype_apply]
      simp only [ENNReal.toReal_inv, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_ofNat]
      field_simp [hMN]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 hreal

/-- Quantitative uniformity guarantee via `Cslib.Probability.PMF.dist_le_sqrt_chiSquare_div_two`:
the statistical distance between the empirical histogram and the uniform distribution is bounded
by `√(χ² / (M * N)) / 2`. -/
theorem dist_histogramPMF_uniform_le_sqrt_chiSquare {M N : ℕ} [NeZero M] [NeZero N]
    (img : GrayImage M N) :
    dist (histogramPMF img) (PMF.uniformOfFintype (ZMod 256)) ≤
      Real.sqrt (chiSquareStat img / ((M * N : ℕ) : ℝ)) / 2 := by
  have hMN : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne N))
  have hsupp : (histogramPMF img).support ⊆ (PMF.uniformOfFintype (ZMod 256)).support := by
    intro g _
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    simp [ZMod.card]
  have hdiv : chiSquareStat img / ((M * N : ℕ) : ℝ) =
      PMF.chiSquare (histogramPMF img) (PMF.uniformOfFintype (ZMod 256)) := by
    rw [chiSquareStat_eq_mul_pmfChiSquare, mul_div_cancel_left₀ _ hMN.ne']
  rw [hdiv]
  exact PMF.dist_le_sqrt_chiSquare_div_two hsupp

/-- Row/column scrambling (Eq. 11) leaves the histogram chi-square statistic unchanged. -/
theorem chiSquareStat_scrambleImage {M N : ℕ}
    (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N)) (img : GrayImage M N) :
    chiSquareStat (scrambleImage rPerm cPerm img) = chiSquareStat img := by
  unfold chiSquareStat
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [observedCount_scrambleImage]

/-! ### Adjacent Pixel Correlation Coefficient (Section 5.4, Eqs. 22–25) -/

/-- Sample mean `E(x) = (1 / P) ∑_{i=1}^P x_i` (`main.tex:494`, Eq. 25). -/
noncomputable def sampleMean {P : ℕ} (x : Fin P → ℝ) : ℝ :=
  (1 / (P : ℝ)) * ∑ i : Fin P, x i

/-- Sample variance `D(x) = (1 / P) ∑_{i=1}^P (x_i - E(x))^2` (`main.tex:493`, Eq. 24). -/
noncomputable def sampleVar {P : ℕ} (x : Fin P → ℝ) : ℝ :=
  (1 / (P : ℝ)) * ∑ i : Fin P, (x i - sampleMean x) ^ 2

/-- Sample covariance `cov(x, y) = (1 / P) ∑_{i=1}^P (x_i - E(x))(y_i - E(y))`
(`main.tex:492`, Eq. 23). -/
noncomputable def sampleCov {P : ℕ} (x y : Fin P → ℝ) : ℝ :=
  (1 / (P : ℝ)) * ∑ i : Fin P, (x i - sampleMean x) * (y i - sampleMean y)

/-- Adjacent-pixel Pearson correlation coefficient `r_{xy} = cov(x, y) / (√D(x) √D(y))`
(`main.tex:488`, Eq. 22). -/
noncomputable def pearsonCorr {P : ℕ} (x y : Fin P → ℝ) : ℝ :=
  sampleCov x y / (Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y))

/-- Sample variance is nonnegative. -/
theorem sampleVar_nonneg {P : ℕ} (x : Fin P → ℝ) : 0 ≤ sampleVar x := by
  unfold sampleVar
  have hsum : 0 ≤ ∑ i : Fin P, (x i - sampleMean x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Sample covariance is symmetric. -/
theorem sampleCov_symm {P : ℕ} (x y : Fin P → ℝ) : sampleCov x y = sampleCov y x := by
  unfold sampleCov
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Sample covariance of a vector with itself equals its sample variance. -/
theorem sampleCov_self {P : ℕ} (x : Fin P → ℝ) : sampleCov x x = sampleVar x := by
  unfold sampleCov sampleVar
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- Cauchy–Schwarz inequality for sample covariance: `cov(x, y)^2 ≤ D(x) D(y)`. -/
theorem sampleCov_sq_le {P : ℕ} (x y : Fin P → ℝ) :
    sampleCov x y ^ 2 ≤ sampleVar x * sampleVar y := by
  unfold sampleCov sampleVar
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin P ↦ x i - sampleMean x) (fun i : Fin P ↦ y i - sampleMean y)
  have hnonneg : (0 : ℝ) ≤ (1 / (P : ℝ)) ^ 2 := sq_nonneg _
  calc
    ((1 / (P : ℝ)) * ∑ i : Fin P, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2
        = (1 / (P : ℝ)) ^ 2 * (∑ i : Fin P, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 := by
            ring
    _ ≤ (1 / (P : ℝ)) ^ 2 *
          ((∑ i : Fin P, (x i - sampleMean x) ^ 2) * (∑ i : Fin P, (y i - sampleMean y) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hnonneg
    _ = ((1 / (P : ℝ)) * ∑ i : Fin P, (x i - sampleMean x) ^ 2) *
          ((1 / (P : ℝ)) * ∑ i : Fin P, (y i - sampleMean y) ^ 2) := by
            ring

/-- The Pearson correlation coefficient always satisfies `|r_{xy}| ≤ 1` (`main.tex:488`). -/
theorem abs_pearsonCorr_le_one {P : ℕ} (x y : Fin P → ℝ) :
    |pearsonCorr x y| ≤ 1 := by
  unfold pearsonCorr
  by_cases hden : Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y) = 0
  · rw [hden, div_zero, abs_zero]
    norm_num
  · have hpos : 0 < Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y) :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hden)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have hsq : |sampleCov x y| ^ 2 ≤ (Real.sqrt (sampleVar x) * Real.sqrt (sampleVar y)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (sampleVar_nonneg x), Real.sq_sqrt (sampleVar_nonneg y)]
      exact sampleCov_sq_le x y
    exact le_of_sq_le_sq hsq hpos.le

/-- Symmetry of the Pearson correlation coefficient. -/
theorem pearsonCorr_symm {P : ℕ} (x y : Fin P → ℝ) :
    pearsonCorr x y = pearsonCorr y x := by
  unfold pearsonCorr
  rw [sampleCov_symm, mul_comm (Real.sqrt (sampleVar x))]

/-- Self-correlation equals `1` whenever the sample has positive variance (`main.tex:483`). -/
theorem pearsonCorr_self {P : ℕ} {x : Fin P → ℝ} (hx : 0 < sampleVar x) :
    pearsonCorr x x = 1 := by
  unfold pearsonCorr
  rw [sampleCov_self, Real.mul_self_sqrt hx.le, div_self hx.ne']

/-! ### Base-2 Shannon Information Entropy (Section 5.5, Eq. 26) -/

/-- Base-2 information entropy `H = -∑_{i=0}^{255} p(i) log₂ p(i)` of an 8-bit grayscale image
(`main.tex:565`, Eq. 26), defined directly via `Cslib.Probability.PMF.entropy`. -/
noncomputable def imageEntropy {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N) : ℝ :=
  PMF.entropy (histogramPMF img)

/-- Exact equivalence with the paper's formula Eq. (26): `H = -∑ p(i) log₂ p(i)`
(`main.tex:565`). -/
theorem imageEntropy_eq_neg_sum_logb {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N) :
    imageEntropy img =
      -∑ g : ZMod 256,
        ((histogramPMF img) g).toReal * Real.logb 2 ((histogramPMF img) g).toReal := by
  unfold imageEntropy
  rw [PMF.entropy_eq_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb]
  ring

/-- Information entropy is nonnegative (`0 ≤ H`). -/
theorem imageEntropy_nonneg {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N) :
    0 ≤ imageEntropy img :=
  PMF.entropy_nonneg _

/-- Information entropy of any 8-bit grayscale image is bounded above by `8` bits
(`main.tex:567`). -/
theorem imageEntropy_le_eight {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N) :
    imageEntropy img ≤ 8 := by
  have hle : PMF.entropy (histogramPMF img) ≤ Real.logb 2 (Fintype.card (ZMod 256) : ℝ) :=
    PMF.entropy_le_log_card (histogramPMF img)
  have hlog : Real.logb 2 (Fintype.card (ZMod 256) : ℝ) = 8 := by
    rw [ZMod.card]
    have h256 : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  unfold imageEntropy
  linarith

/-- The uniform distribution on 256 gray levels attains exact entropy `8` bits (`main.tex:567`). -/
theorem pmf_entropy_uniform_256 :
    PMF.entropy (PMF.uniformOfFintype (ZMod 256)) = 8 := by
  rw [PMF.entropy_uniform, ZMod.card]
  have h256 : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Unique maximum characterization (`main.tex:567`): a probability distribution on 256 gray
levels achieves entropy `8` bits if and only if all 256 gray levels are equally likely. -/
theorem pmf_entropy_eq_eight_iff (p : PMF (ZMod 256)) :
    PMF.entropy p = 8 ↔ p = PMF.uniformOfFintype (ZMod 256) := by
  constructor
  · intro hent
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [h256, Real.log_pow]
      norm_num
    have hsum_p : ∑ g : ZMod 256, (p g).toReal = 1 := by
      have htsum : ∑' g : ZMod 256, p g = 1 := p.tsum_coe
      rw [tsum_fintype] at htsum
      have h1 : (∑ g : ZMod 256, p g).toReal = 1 := by rw [htsum]; simp
      rw [ENNReal.toReal_sum (fun g _ ↦ PMF.apply_ne_top p g)] at h1
      exact h1
    have hsum_nml : ∑ g : ZMod 256, Real.negMulLog (p g).toReal = Real.log 256 := by
      rw [PMF.entropy_eq_sum] at hent
      have hmul : ∑ g : ZMod 256, Real.negMulLog (p g).toReal = 8 * Real.log 2 := by
        exact (div_eq_iff hlog2_pos.ne').1 hent
      linarith
    have hscaled : ∑ g : ZMod 256, Real.negMulLog (256 * (p g).toReal) = 0 := by
      have hterm : ∀ g : ZMod 256,
          Real.negMulLog (256 * (p g).toReal) =
            256 * Real.negMulLog (p g).toReal + (p g).toReal * Real.negMulLog 256 := by
        intro g
        rw [Real.negMulLog_mul, mul_comm (p g).toReal (Real.negMulLog 256), add_comm]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hsum_nml, hsum_p, one_mul, Real.negMulLog_def]
      ring
    have hsum_diff :
        ∑ g : ZMod 256, ((1 - 256 * (p g).toReal) - Real.negMulLog (256 * (p g).toReal)) = 0 := by
      rw [Finset.sum_sub_distrib, hscaled, sub_zero, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, hsum_p]
      ring
    have hall_zero : ∀ g : ZMod 256,
        (1 - 256 * (p g).toReal) - Real.negMulLog (256 * (p g).toReal) = 0 := by
      intro g
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
        have hle := Real.negMulLog_le_one_sub_self (x := 256 * (p x).toReal)
          (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
        linarith).1 hsum_diff g (Finset.mem_univ g)
    ext g
    have h256p : 256 * (p g).toReal = 1 := by
      by_contra hne
      have hlt := Real.negMulLog_lt_one_sub_self (x := 256 * (p g).toReal)
        (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hne
      linarith [hall_zero g]
    have hreal : (p g).toReal = ((PMF.uniformOfFintype (ZMod 256)) g).toReal := by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ZMod.card]
      norm_num
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 hreal
  · intro heq
    rw [heq]
    exact pmf_entropy_uniform_256

/-- An 8-bit grayscale image reaches maximum information entropy `8` bits if and only if its
grayscale histogram is exactly uniform (`O_g = (M * N) / 256` for all `g`, `main.tex:567`). -/
theorem imageEntropy_eq_eight_iff {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N) :
    imageEntropy img = 8 ↔ ∀ g : ZMod 256, (observedCount img g : ℝ) = expectedFreq M N := by
  rw [imageEntropy, pmf_entropy_eq_eight_iff, ← chiSquareStat_eq_zero_iff]
  have hMN : ((M * N : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (NeZero.ne M) (NeZero.ne N)
  have hsupp : (histogramPMF img).support ⊆ (PMF.uniformOfFintype (ZMod 256)).support := by
    intro g _
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    simp [ZMod.card]
  rw [chiSquareStat_eq_mul_pmfChiSquare, mul_eq_zero, or_iff_right hMN,
    PMF.chiSquare_eq_zero_iff hsupp]

/-- Row/column scrambling (Eq. 11) preserves image information entropy identically. -/
theorem imageEntropy_scrambleImage {M N : ℕ} [NeZero M] [NeZero N]
    (rPerm : Equiv.Perm (Fin M)) (cPerm : Equiv.Perm (Fin N)) (img : GrayImage M N) :
    imageEntropy (scrambleImage rPerm cPerm img) = imageEntropy img := by
  unfold imageEntropy
  rw [histogramPMF_scrambleImage]

/-! ### Non-Degenerate `16 × 16` Attainability Witness -/

/-- A non-degenerate `16 × 16` 8-bit grayscale image in which every gray level `0..255` appears
exactly once. -/
def uniformPattern16 : GrayImage 16 16 :=
  fun i j ↦ ((finProdFinEquiv (i, j)).val : ZMod 256)

/-- Each gray level occurs with count `1 = (16 * 16) / 256` in `uniformPattern16`. -/
theorem observedCount_uniformPattern16 (g : ZMod 256) :
    observedCount uniformPattern16 g = 1 := by
  unfold observedCount uniformPattern16
  let p0 : Fin 16 × Fin 16 := finProdFinEquiv.symm ⟨g.val, ZMod.val_lt g⟩
  have hfilt :
      (Finset.univ.filter fun p : Fin 16 × Fin 16 ↦
          ((finProdFinEquiv p).val : ZMod 256) = g) = {p0} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hval : (finProdFinEquiv p).val = g.val := by
        have h1 : (((finProdFinEquiv p).val : ZMod 256)).val = g.val := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (finProdFinEquiv p).isLt] at h1
        exact h1
      have hfin : finProdFinEquiv p = ⟨g.val, ZMod.val_lt g⟩ := Fin.ext hval
      exact (finProdFinEquiv.eq_symm_apply).2 hfin
    · intro h
      subst h
      simp only [p0, Equiv.apply_symm_apply, ZMod.natCast_zmod_val]
  rw [hfilt, Finset.card_singleton]

/-- Concrete attainability witness: `uniformPattern16` simultaneously achieves `χ² = 0` and
maximum information entropy `H = 8` bits. -/
theorem uniformPattern16_optimal_metrics :
    chiSquareStat uniformPattern16 = 0 ∧ imageEntropy uniformPattern16 = 8 := by
  have hall : ∀ g : ZMod 256,
      (observedCount uniformPattern16 g : ℝ) = expectedFreq 16 16 := by
    intro g
    rw [observedCount_uniformPattern16]
    unfold expectedFreq
    norm_num
  exact ⟨(chiSquareStat_eq_zero_iff uniformPattern16).2 hall,
    (imageEntropy_eq_eight_iff uniformPattern16).2 hall⟩

end Papers.arxiv_2605_21118

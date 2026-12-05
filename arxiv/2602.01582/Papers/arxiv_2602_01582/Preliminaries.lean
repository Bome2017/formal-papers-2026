module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Lei, Mohammad Jalali, Chin Wa Lau,
   Farzan Farnia, "On the Fragility of AI-Based Channel Decoders under Small Channel
   Perturbations", arXiv:2602.01582 (v1), https://arxiv.org/abs/2602.01582. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Channel Model, BPSK Modulation, Hard-Decision Syndrome, and Preprocessed Decoder Input

This module formalizes the binary linear coding, BPSK modulation, AWGN channel model, hard-decision
syndrome computation, and concatenated neural-decoder feature representation from Section 3 and
Appendix B.1 of Lei, Jalali, Lau, and Farnia (arXiv:2602.01582v1).

## Main declarations

* `Papers.arxiv_2602_01582.encode`, `Papers.arxiv_2602_01582.linearCode`,
  `Papers.arxiv_2602_01582.codebook`: linear encoding $x = m G$ over $\mathbb{F}_2$, the
  generated `TauCeti.LinearCode (ZMod 2) (Fin n)`, and the associated codebook
  $\mathcal{C} \subseteq \mathbb{F}_2^n$.
* `Papers.arxiv_2602_01582.bpskBit`, `Papers.arxiv_2602_01582.bpskModulate`: BPSK bit mapping
  $b \mapsto 1 - 2b$ ($0 \mapsto +1$, $1 \mapsto -1$) and vector modulation into
  $\mathbb{R}^n$.
* `Papers.arxiv_2602_01582.hardSign`, `Papers.arxiv_2602_01582.binMap`,
  `Papers.arxiv_2602_01582.hardDemod`, `Papers.arxiv_2602_01582.syndrome`: coordinatewise sign
  detection, $\{+1, -1\} \to \{0, 1\}$ binarization, hard demodulation $y_b$, and parity-check
  syndrome $s(y) = H y_b^\top$.
* `Papers.arxiv_2602_01582.syndrome_bpskModulate_encode`,
  `Papers.arxiv_2602_01582.not_mem_codebook_of_syndrome_ne_zero`,
  `Papers.arxiv_2602_01582.ne_bpskModulate_of_syndrome_ne_zero`: zero-syndrome property of
  noiseless BPSK codewords and syndrome-based error detection when $G H^\top = 0$.
* `Papers.arxiv_2602_01582.decoderInput`, `Papers.arxiv_2602_01582.finrank_decoderInput`:
  concatenated neural decoder input $\phi(y) = [\,|y|,\; s(y)\,]$ of dimension $n + (n - k)$.
* `Papers.arxiv_2602_01582.awgnCovMatrix`, `Papers.arxiv_2602_01582.awgnNoiseLaw`,
  `Papers.arxiv_2602_01582.awgnReceivedLaw`, `Papers.arxiv_2602_01582.map_add_awgnNoiseLaw`,
  `Papers.arxiv_2602_01582.snrNoiseVariance`: AWGN channel law $y = x_s + z$ with
  $z \sim \mathcal{N}(0, \sigma^2 I_n)$ and SNR-calibrated variance
  $\sigma^2 = (2 R \cdot 10^{\mathrm{SNR}/10})^{-1}$.
* `Papers.arxiv_2602_01582.hammingGenerator`, `Papers.arxiv_2602_01582.hammingParityCheck`,
  `Papers.arxiv_2602_01582.hamming_orth`, `Papers.arxiv_2602_01582.hamming_encode_injective`,
  `Papers.arxiv_2602_01582.hamming_syndrome_codeword`,
  `Papers.arxiv_2602_01582.hamming_syndrome_single_bit_flip`: concrete $[7, 4, 3]$ binary
  Hamming code witness verifying orthogonality, injective encoding, vanishing codeword syndrome,
  and detection of any single-coordinate sign flip.

## Source correspondence

* `main.tex`, Section 3 (`Preliminaries`, lines 189–204): linear
  codebook $\mathcal{C}$, $G H^\top = 0$, BPSK modulation, AWGN channel model (eq. 1), hard-decision
  syndrome $s(y) = H y_b^\top$, and preprocessed input $\phi(y) = [\,|y|,\; s(y)\,]$ (eq. 2).
* `main.tex`, Appendix B.1 (`Data Generation and Code Construction`,
  lines 687–694): BPSK formula $\mathbf{x} = 1 - 2\mathbf{c}$, AWGN channel (eq. 26), and SNR
  noise variance $\sigma^2 = (2 R \cdot 10^{\mathrm{SNR}/10})^{-1}$ with code rate $R = k/n$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2602_01582

/-! ### Linear block codes and encoding -/

/-- Binary linear encoding `m ↦ m ᵥ* G` mapping a `k`-bit message to an `n`-bit codeword. -/
def encode {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (m : Fin k → ZMod 2) :
    Fin n → ZMod 2 :=
  m ᵥ* G

theorem encode_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (m : Fin k → ZMod 2) :
    encode G m = m ᵥ* G :=
  rfl

@[simp, grind =]
theorem encode_apply {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (m : Fin k → ZMod 2)
    (j : Fin n) : encode G m j = ∑ i, m i * G i j :=
  rfl

theorem encode_zero {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    encode G 0 = 0 := by
  ext j
  simp

theorem encode_add {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (m₁ m₂ : Fin k → ZMod 2) :
    encode G (m₁ + m₂) = encode G m₁ + encode G m₂ :=
  Matrix.add_vecMul G m₁ m₂

/-- The binary linear code `C ≤ (Fin n → ZMod 2)` generated by `G` as a `TauCeti.LinearCode`. -/
def linearCode {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (Fin n) :=
  G.generatedBy

theorem linearCode_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    linearCode G = G.generatedBy :=
  rfl

theorem linearCode_isGeneratorMatrix {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (linearCode G).IsGeneratorMatrix G :=
  Matrix.isGeneratorMatrix_generatedBy G

theorem linearCode_le_checkedBy_of_mul_transpose_eq_zero {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    (hGH : G * Hᵀ = 0) :
    linearCode G ≤ H.checkedBy := by
  rw [linearCode_def, Matrix.generatedBy_le_checkedBy_iff]
  calc
    H * Gᵀ = (G * Hᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = 0 := by rw [hGH, Matrix.transpose_zero]

/-- The linear codebook `C ⊆ (Fin n → ZMod 2)` generated by `G`. -/
def codebook {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) : Set (Fin n → ZMod 2) :=
  (linearCode G : Set (Fin n → ZMod 2))

theorem codebook_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    codebook G = (linearCode G : Set (Fin n → ZMod 2)) :=
  rfl

theorem codebook_eq_range {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    codebook G = Set.range (encode G) := by
  ext x
  exact Matrix.mem_generatedBy_iff (G := G) (x := x)

@[simp, grind =]
theorem mem_codebook_iff {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) : x ∈ codebook G ↔ ∃ m, encode G m = x :=
  Matrix.mem_generatedBy_iff (G := G) (x := x)

theorem zero_mem_codebook {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (0 : Fin n → ZMod 2) ∈ codebook G :=
  (linearCode G).zero_mem

theorem add_mem_codebook {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    {x₁ x₂ : Fin n → ZMod 2} (hx₁ : x₁ ∈ codebook G) (hx₂ : x₂ ∈ codebook G) :
    x₁ + x₂ ∈ codebook G :=
  (linearCode G).add_mem hx₁ hx₂

/-! ### BPSK modulation -/

private lemma zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have hlt : b.val < 2 := ZMod.val_lt b
  rw [← ZMod.natCast_zmod_val b]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    simp [Nat.lt_one_iff.mp h0]
  · right
    simp [h1]

/-- Coordinatewise Binary Phase-Shift Keying (BPSK) map `b ↦ 1 - 2 * b`, sending `0 ↦ +1` and
`1 ↦ -1`. -/
def bpskBit (b : ZMod 2) : ℝ :=
  1 - 2 * (b.val : ℝ)

theorem bpskBit_def (b : ZMod 2) : bpskBit b = 1 - 2 * (b.val : ℝ) :=
  rfl

@[simp, grind =]
theorem bpskBit_zero : bpskBit 0 = 1 := by
  simp [bpskBit]

@[simp, grind =]
theorem bpskBit_one : bpskBit 1 = -1 := by
  have hval : (1 : ZMod 2).val = 1 := rfl
  rw [bpskBit_def, hval]
  norm_num

theorem bpskBit_eq_ite (b : ZMod 2) : bpskBit b = if b = 0 then 1 else -1 := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

theorem bpskBit_mem_pair (b : ZMod 2) : bpskBit b ∈ ({1, -1} : Set ℝ) := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

theorem bpskBit_sq (b : ZMod 2) : bpskBit b ^ 2 = 1 := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> norm_num

theorem bpskBit_injective : Function.Injective bpskBit := by
  intro a b h
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl

/-- Vector BPSK modulation mapping a binary word in `Fin n → ZMod 2` to `EuclideanSpace ℝ (Fin n)`.
-/
def bpskModulate {n : ℕ} (x : Fin n → ZMod 2) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ bpskBit (x i))

theorem bpskModulate_def {n : ℕ} (x : Fin n → ZMod 2) :
    bpskModulate x = WithLp.toLp 2 (fun i ↦ bpskBit (x i)) :=
  rfl

@[simp, grind =]
theorem bpskModulate_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    bpskModulate x i = bpskBit (x i) :=
  rfl

theorem norm_sq_bpskModulate {n : ℕ} (x : Fin n → ZMod 2) :
    ‖bpskModulate x‖ ^ 2 = (n : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [bpskBit_sq]

theorem bpskModulate_injective {n : ℕ} : Function.Injective (bpskModulate (n := n)) := by
  intro x₁ x₂ h
  ext i
  exact bpskBit_injective (congr_fun (congr_arg WithLp.ofLp h) i)

/-! ### Hard demodulation and syndrome computation -/

/-- Coordinatewise hard sign function returning `+1` for `r ≥ 0` and `-1` for `r < 0`. -/
def hardSign (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else -1

theorem hardSign_def (r : ℝ) : hardSign r = if 0 ≤ r then 1 else -1 :=
  rfl

theorem hardSign_of_nonneg {r : ℝ} (hr : 0 ≤ r) : hardSign r = 1 := by
  simp [hardSign, hr]

theorem hardSign_of_neg {r : ℝ} (hr : r < 0) : hardSign r = -1 := by
  simp [hardSign, not_le.mpr hr]

theorem hardSign_mem_pair (r : ℝ) : hardSign r ∈ ({1, -1} : Set ℝ) := by
  dsimp [hardSign]
  split_ifs <;> simp

/-- Binarization map sending `-1 ↦ 1` and `+1` (and any value other than `-1`) to `0`. -/
def binMap (s : ℝ) : ZMod 2 :=
  if s = -1 then 1 else 0

theorem binMap_def (s : ℝ) : binMap s = if s = -1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem binMap_one : binMap 1 = 0 := by
  norm_num [binMap]

@[simp, grind =]
theorem binMap_neg_one : binMap (-1) = 1 := by
  simp [binMap]

private lemma binMap_hardSign_bpskBit (b : ZMod 2) :
    binMap (hardSign (bpskBit b)) = b := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · rw [bpskBit_zero, hardSign_of_nonneg zero_le_one, binMap_one]
  · rw [bpskBit_one, hardSign_of_neg (by norm_num), binMap_neg_one]

/-- Hard-decision demodulation `y_b = bin(sign(y))` of a received channel vector. -/
def hardDemod {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Fin n → ZMod 2 :=
  fun i ↦ binMap (hardSign (y i))

theorem hardDemod_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    hardDemod y = fun i ↦ binMap (hardSign (y i)) :=
  rfl

@[simp, grind =]
theorem hardDemod_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardDemod y i = binMap (hardSign (y i)) :=
  rfl

@[simp]
theorem hardDemod_bpskModulate {n : ℕ} (x : Fin n → ZMod 2) :
    hardDemod (bpskModulate x) = x := by
  ext i
  exact binMap_hardSign_bpskBit (x i)

/-- Hard-decision syndrome `s(y) = H *ᵥ hardDemod y` over `ZMod 2`. -/
def syndrome {k n : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (y : EuclideanSpace ℝ (Fin n)) : Fin (n - k) → ZMod 2 :=
  H *ᵥ hardDemod y

theorem syndrome_def {k n : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (y : EuclideanSpace ℝ (Fin n)) : syndrome H y = H *ᵥ hardDemod y :=
  rfl

@[simp, grind =]
theorem syndrome_apply {k n : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (y : EuclideanSpace ℝ (Fin n)) (r : Fin (n - k)) :
    syndrome H y r = ∑ j, H r j * hardDemod y j :=
  rfl

private lemma mulVec_encode_eq_zero {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} (hGH : G * Hᵀ = 0) (m : Fin k → ZMod 2) :
    H *ᵥ encode G m = 0 := by
  rw [encode_def, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hGH, Matrix.vecMul_zero]

/-- Any noiseless BPSK-modulated codeword has zero syndrome whenever `G * Hᵀ = 0`. -/
theorem syndrome_bpskModulate_encode {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} (hGH : G * Hᵀ = 0) (m : Fin k → ZMod 2) :
    syndrome H (bpskModulate (encode G m)) = 0 := by
  rw [syndrome_def, hardDemod_bpskModulate]
  exact mulVec_encode_eq_zero hGH m

/-- A nonzero syndrome certifies that the hard-demodulated word lies outside the codebook. -/
theorem not_mem_codebook_of_syndrome_ne_zero {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} (hGH : G * Hᵀ = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hs : syndrome H y ≠ 0) :
    hardDemod y ∉ codebook G := by
  rw [mem_codebook_iff]
  rintro ⟨m, hm⟩
  apply hs
  rw [syndrome_def, ← hm]
  exact mulVec_encode_eq_zero hGH m

/-- A nonzero syndrome certifies that the received vector is not a noiseless BPSK codeword. -/
theorem ne_bpskModulate_of_syndrome_ne_zero {k n : ℕ} {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} (hGH : G * Hᵀ = 0)
    {y : EuclideanSpace ℝ (Fin n)} (hs : syndrome H y ≠ 0)
    {x : Fin n → ZMod 2} (hx : x ∈ codebook G) :
    y ≠ bpskModulate x := by
  rintro rfl
  exact not_mem_codebook_of_syndrome_ne_zero hGH hs (by simpa using hx)

/-! ### Preprocessed neural decoder input -/

/-- Concatenated feature vector `[|y|, s(y)]` in `EuclideanSpace ℝ (Fin (n + (n - k)))` fed to the
neural channel decoder. -/
def decoderInput {k n : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + (n - k))) :=
  WithLp.toLp 2 (Fin.addCases (fun i ↦ |y i|) (fun j ↦ ((syndrome H y j).val : ℝ)))

theorem decoderInput_def {k n : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (y : EuclideanSpace ℝ (Fin n)) :
    decoderInput H y =
      WithLp.toLp 2 (Fin.addCases (fun i ↦ |y i|) (fun j ↦ ((syndrome H y j).val : ℝ))) :=
  rfl

@[simp, grind =]
theorem decoderInput_castAdd {k n : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    decoderInput H y (Fin.castAdd (n - k) i) = |y i| := by
  simp [decoderInput]

@[simp, grind =]
theorem decoderInput_natAdd {k n : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin (n - k)) :
    decoderInput H y (Fin.natAdd n j) = ((syndrome H y j).val : ℝ) := by
  simp [decoderInput]

theorem finrank_decoderInput (k n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + (n - k)))) = n + (n - k) := by
  rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin (n + (n - k))) ℝ).toBasis,
    Fintype.card_fin]

/-! ### AWGN channel model and SNR noise variance -/

/-- Isotropic AWGN covariance matrix `σ ^ 2 • I_n`. -/
def awgnCovMatrix (n : ℕ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem awgnCovMatrix_def (n : ℕ) (σ : ℝ) :
    awgnCovMatrix n σ = (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

theorem awgnCovMatrix_posSemidef (n : ℕ) (σ : ℝ) : (awgnCovMatrix n σ).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)

theorem awgnCovMatrix_posDef (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) : (awgnCovMatrix n σ).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- Centered Gaussian noise distribution `N(0, σ ^ 2 I_n)` on `EuclideanSpace ℝ (Fin n)`. -/
def awgnNoiseLaw (n : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian 0 (awgnCovMatrix n σ)

theorem awgnNoiseLaw_def (n : ℕ) (σ : ℝ) :
    awgnNoiseLaw n σ = ProbabilityTheory.multivariateGaussian 0 (awgnCovMatrix n σ) :=
  rfl

instance isProbabilityMeasure_awgnNoiseLaw (n : ℕ) (σ : ℝ) :
    MeasureTheory.IsProbabilityMeasure (awgnNoiseLaw n σ) :=
  inferInstanceAs (MeasureTheory.IsProbabilityMeasure
    (ProbabilityTheory.multivariateGaussian 0 (awgnCovMatrix n σ)))

instance isGaussian_awgnNoiseLaw (n : ℕ) (σ : ℝ) :
    ProbabilityTheory.IsGaussian (awgnNoiseLaw n σ) :=
  ProbabilityTheory.isGaussian_multivariateGaussian

/-- Conditional received-signal distribution `N(x_s, σ ^ 2 I_n)` given transmitted codeword `x_s`.
-/
def awgnReceivedLaw {n : ℕ} (x_s : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian x_s (awgnCovMatrix n σ)

theorem awgnReceivedLaw_def {n : ℕ} (x_s : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    awgnReceivedLaw x_s σ = ProbabilityTheory.multivariateGaussian x_s (awgnCovMatrix n σ) :=
  rfl

instance isProbabilityMeasure_awgnReceivedLaw {n : ℕ} (x_s : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    MeasureTheory.IsProbabilityMeasure (awgnReceivedLaw x_s σ) :=
  inferInstanceAs (MeasureTheory.IsProbabilityMeasure
    (ProbabilityTheory.multivariateGaussian x_s (awgnCovMatrix n σ)))

instance isGaussian_awgnReceivedLaw {n : ℕ} (x_s : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    ProbabilityTheory.IsGaussian (awgnReceivedLaw x_s σ) :=
  ProbabilityTheory.isGaussian_multivariateGaussian

/-- Translating centered AWGN noise `z ~ N(0, σ ^ 2 I_n)` by `x_s` yields the received-signal law
`N(x_s, σ ^ 2 I_n)`. -/
theorem map_add_awgnNoiseLaw (n : ℕ) (σ : ℝ) (x_s : EuclideanSpace ℝ (Fin n)) :
    (awgnNoiseLaw n σ).map (fun z ↦ x_s + z) = awgnReceivedLaw x_s σ := by
  simp only [awgnReceivedLaw, awgnNoiseLaw, multivariateGaussian]
  rw [Measure.map_map (measurable_const_add x_s) (by fun_prop)]
  congr 1
  ext z
  simp

/-- Noise variance `σ ^ 2 = (2 * (k / n) * 10 ^ (snrDb / 10))⁻¹` calibrated to code rate `k / n`
and decibel SNR `snrDb`. -/
def snrNoiseVariance (k n : ℕ) (snrDb : ℝ) : ℝ :=
  (2 * ((k : ℝ) / (n : ℝ)) * (10 : ℝ) ^ (snrDb / 10))⁻¹

theorem snrNoiseVariance_def (k n : ℕ) (snrDb : ℝ) :
    snrNoiseVariance k n snrDb = (2 * ((k : ℝ) / (n : ℝ)) * (10 : ℝ) ^ (snrDb / 10))⁻¹ :=
  rfl

theorem snrNoiseVariance_pos {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (snrDb : ℝ) :
    0 < snrNoiseVariance k n snrDb := by
  rw [snrNoiseVariance_def]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrate : (0 : ℝ) < (k : ℝ) / (n : ℝ) := div_pos hk' hn'
  have hpow : (0 : ℝ) < (10 : ℝ) ^ (snrDb / 10) := Real.rpow_pos_of_pos (by norm_num) _
  exact inv_pos.mpr (mul_pos (mul_pos (by norm_num) hrate) hpow)

/-! ### Concrete `[7, 4, 3]` binary Hamming code witness -/

/-- Systematic `4 × 7` generator matrix `G = [I_4 | P]` of the `[7, 4, 3]` binary Hamming code. -/
def hammingGenerator : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 4 | 0, 5 => 1
    | 1, 1 | 1, 4 | 1, 6 => 1
    | 2, 2 | 2, 5 | 2, 6 => 1
    | 3, 3 | 3, 4 | 3, 5 | 3, 6 => 1
    | _, _ => 0

/-- Systematic `3 × 7` parity-check matrix `H = [Pᵀ | I_3]` of the `[7, 4, 3]` binary Hamming code.
-/
def hammingParityCheck : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun r j ↦
    match r.1, j.1 with
    | 0, 0 | 0, 1 | 0, 3 | 0, 4 => 1
    | 1, 0 | 1, 2 | 1, 3 | 1, 5 => 1
    | 2, 1 | 2, 2 | 2, 3 | 2, 6 => 1
    | _, _ => 0

theorem hamming_orth : hammingGenerator * hammingParityCheckᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma encode_hammingGenerator_castAdd (m : Fin 4 → ZMod 2) (i : Fin 4) :
    encode hammingGenerator m ⟨i.1, by omega⟩ = m i := by
  fin_cases i <;>
    simp [encode, hammingGenerator, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

theorem hamming_encode_injective : Function.Injective (encode hammingGenerator) := by
  intro m₁ m₂ h
  ext i
  have hi := congr_fun h ⟨i.1, by omega⟩
  rwa [encode_hammingGenerator_castAdd, encode_hammingGenerator_castAdd] at hi

theorem hamming_syndrome_codeword (m : Fin 4 → ZMod 2) :
    syndrome (k := 4) hammingParityCheck (bpskModulate (encode hammingGenerator m)) = 0 :=
  syndrome_bpskModulate_encode hamming_orth m

private lemma binMap_hardSign_neg_bpskBit (b : ZMod 2) :
    binMap (hardSign (-bpskBit b)) = b + 1 := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · rw [bpskBit_zero, hardSign_of_neg (by norm_num), binMap_neg_one]
    decide
  · rw [bpskBit_one, neg_neg, hardSign_of_nonneg zero_le_one, binMap_one]
    decide

private lemma hammingParityCheck_col_ne_zero (i₀ : Fin 7) :
    ∃ r : Fin 3, hammingParityCheck r i₀ ≠ 0 := by
  fin_cases i₀
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

/-- Flipping the sign of any single coordinate of a BPSK-modulated `[7, 4, 3]` Hamming codeword
yields a nonzero syndrome. -/
theorem hamming_syndrome_single_bit_flip (m : Fin 4 → ZMod 2) (i₀ : Fin 7)
    (y : EuclideanSpace ℝ (Fin 7))
    (hy_flip : y i₀ = -bpskModulate (encode hammingGenerator m) i₀)
    (hy_other : ∀ i : Fin 7, i ≠ i₀ → y i = bpskModulate (encode hammingGenerator m) i) :
    syndrome (k := 4) hammingParityCheck y ≠ 0 := by
  have hdemod : hardDemod y = encode hammingGenerator m + Pi.single i₀ 1 := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp [hardDemod_apply, hy_flip, binMap_hardSign_neg_bpskBit]
    · simp [hardDemod_apply, hy_other i hi, Pi.single_eq_of_ne hi, binMap_hardSign_bpskBit]
  have hsyn : syndrome (k := 4) hammingParityCheck y = fun r ↦ hammingParityCheck r i₀ := by
    rw [syndrome_def, hdemod, Matrix.mulVec_add, mulVec_encode_eq_zero hamming_orth m, zero_add]
    ext r
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  intro hzero
  obtain ⟨r, hr⟩ := hammingParityCheck_col_ne_zero i₀
  have hr0 := congr_fun hzero r
  rw [hsyn] at hr0
  exact hr hr0

theorem hamming_syndrome_update_neg (m : Fin 4 → ZMod 2) (i₀ : Fin 7) :
    syndrome (k := 4) hammingParityCheck
      (WithLp.toLp 2 (Function.update (bpskModulate (encode hammingGenerator m)).ofLp i₀
        (-bpskModulate (encode hammingGenerator m) i₀))) ≠ 0 := by
  refine hamming_syndrome_single_bit_flip m i₀ _ ?_ ?_
  · simp
  · intro i hi
    simp [hi]

end Papers.arxiv_2602_01582

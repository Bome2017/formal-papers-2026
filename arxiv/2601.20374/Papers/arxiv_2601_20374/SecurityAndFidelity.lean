module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sura Khalid Salsal, Eman Shaker Mahmood,
   Farah Tawfiq Abdul Hussien, Maryam Mahdi Alhusseini, Azhar Naji Alyahya, Nikolai Safiullin,
   "A High-Performance Fractal Encryption Framework and Modern Innovations for Secure Image
   Transmission", arXiv:2601.20374v1, https://arxiv.org/abs/2601.20374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2601_20374.BlockFramework

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Histogram Invariance, Secrecy Refutation, and Exact Image Fidelity Criteria

This module formalizes Section 6.2 (Image Fidelity Criteria: MSE, PSNR, SSIM) and Section 7
(Histogram Analysis) of `arXiv:2601.20374`, and embeds the 8-bit channel restriction of the
fractal encryption scheme into Cslib's `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.

## Main definitions

* `Papers.arxiv_2601_20374.pixelHistogram`: exact count of pixels attaining a given intensity
  value `v`.
* `Papers.arxiv_2601_20374.GrayscaleImage`, `FractalKey`, `fractalEncryptChannel`,
  `fractalDecryptChannel`, `fractalEncScheme`: exact 8-bit (`Fin 256`) channel realization of the
  fractal encryption pipeline as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
* `Papers.arxiv_2601_20374.mse`, `psnr`, `imageMean`, `imageVar`, `imageCov`, `ssim`:
  canonical real-valued image fidelity criteria (Section 6.2).

## Main results

* `pixelHistogram_fractalEncrypt` / `pixelHistogram_fractalEncryptPush`: **Exact Histogram
  Invariance**, proving that for every image, block size, iteration count, and pixel permutation,
  the encrypted image produced by Equations (5)–(8) has the exact same pixel histogram as the
  original image.
* `refute_section7_histogram_flattening`: unconditional disproof (under standard Lean axioms) of
  Section 7's claim that Equations (5)–(8) flatten a non-uniform image histogram into a uniform
  histogram differing significantly from the original.
* `fractalEncryptChannel_eq_fractalEncrypt`: exact agreement between the `Fin 256` channel cipher
  and the complex 2D-DFT / Arnold Cat Map / 2D-IDFT / pixel-shuffle pipeline.
* `ciphertextDist_disjoint_support_of_histogram_ne` and `not_perfectlySecret_fractalEncScheme`:
  for any key distribution `gen : PMF (FractalKey r c b)`, images with distinct histograms have
  disjoint ciphertext supports, so `fractalEncScheme` is never `PerfectlySecret`.
* `mse_fractalDecrypt_fractalEncrypt`, `ssim_fractalDecrypt_fractalEncrypt`, and
  `psnr_antitone_mse`: exact lossless fidelity (`MSE = 0`, `SSIM = 1`) under exact arithmetic
  and PSNR monotonicity in MSE.
* `nonvacuity_fractal_encryption_system`: unconditional non-degenerate joint witness on a `4 × 4`
  4-level image partitioned into four `2 × 2` blocks with `iters = 1` and a non-involution
  pixel shuffle.
-/

public section

namespace Papers.arxiv_2601_20374

open Finset Cslib.Crypto.Protocols.PerfectSecrecy

section HistogramAnalysis

/-- Pixel-value histogram: number of pixel coordinates `p` at which image `I` takes value `v`
(Section 7). -/
def pixelHistogram {ι α : Type*} [Fintype ι] [DecidableEq α] (I : ι → α) (v : α) : ℕ :=
  (Finset.univ.filter fun p ↦ I p = v).card

/-- Any coordinate permutation leaves the pixel histogram strictly invariant. -/
theorem pixelHistogram_comp_perm {ι α : Type*} [Fintype ι] [DecidableEq α]
    (e : Equiv.Perm ι) (I : ι → α) (v : α) :
    pixelHistogram (fun p ↦ I (e p)) v = pixelHistogram I v := by
  unfold pixelHistogram
  refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact e.injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact hq

/-- **Exact Histogram Invariance Theorem (Pullback Convention)**:
for every image `I`, block grid `r × c`, block size `b ≥ 1`, Arnold iteration count `iters`,
pixel permutation `P`, and pixel intensity `v`, the encrypted image produced by Equations (5)–(8)
has the exact same histogram count at `v` as the original image `I`. -/
theorem pixelHistogram_fractalEncrypt (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) (v : ℂ) :
    pixelHistogram (fractalEncrypt r c b iters P I) v = pixelHistogram I v := by
  have heq : fractalEncrypt r c b iters P I = fun p ↦ I (effectivePerm r c b iters P p) :=
    funext (fractalEncrypt_eq_comp_effectivePerm r c b iters P I)
  rw [heq]
  exact pixelHistogram_comp_perm (effectivePerm r c b iters P) I v

/-- **Exact Histogram Invariance Theorem (Pushforward Convention)**:
the same exact histogram invariance holds under pushforward frequency scrambling. -/
theorem pixelHistogram_fractalEncryptPush (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℂ) (v : ℂ) :
    pixelHistogram (fractalEncryptPush r c b iters P I) v = pixelHistogram I v := by
  have heq : fractalEncryptPush r c b iters P I =
      fun p ↦ I (effectivePermPush r c b iters P p) :=
    funext (fractalEncryptPush_eq_comp_effectivePermPush r c b iters P I)
  rw [heq]
  exact pixelHistogram_comp_perm (effectivePermPush r c b iters P) I v

/-- **Refutation of Section 7 Histogram Uniformity / Flattening (Section 7)**:
for every image grid `(r * b) × (c * b)` with strictly more than 2 pixels (in particular every
nontrivial block size `b ≥ 2` and every benchmark size `256 × 256` through `2048 × 2048`) and
every pair of distinct real pixel intensities `v₀ ≠ v₁`, there exists a non-constant real-valued
image `I` taking values in `{v₀, v₁}` whose encrypted image under Equations (5)–(8), for ALL
Arnold iteration counts `iters` and ALL pixel permutations `P`, has:
1. the exact same pixel histogram as `I`, and
2. strictly unequal counts at `v₀` and `v₁` (hence non-uniform histogram). -/
theorem refute_section7_histogram_flattening (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (hsize : 2 < (r * b) * (c * b)) {v₀ v₁ : ℝ} (hv : v₀ ≠ v₁) :
    ∃ I : ZMod (r * b) × ZMod (c * b) → ℂ,
      (∀ p, (I p).im = 0) ∧
      (∃ p q, I p ≠ I q) ∧
      ∀ (iters : ℕ) (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b))),
        (∀ v : ℂ, pixelHistogram (fractalEncrypt r c b iters P I) v = pixelHistogram I v) ∧
        pixelHistogram (fractalEncrypt r c b iters P I) (v₀ : ℂ) ≠
          pixelHistogram (fractalEncrypt r c b iters P I) (v₁ : ℂ) := by
  let I : ZMod (r * b) × ZMod (c * b) → ℂ :=
    fun p ↦ if p = (0, 0) then (v₀ : ℂ) else (v₁ : ℂ)
  have hvC : (v₀ : ℂ) ≠ (v₁ : ℂ) := Complex.ofReal_injective.ne hv
  have hcard : Fintype.card (ZMod (r * b) × ZMod (c * b)) = (r * b) * (c * b) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have hne_exists : ∃ q : ZMod (r * b) × ZMod (c * b), q ≠ (0, 0) := by
    have hgt1 : 1 < Fintype.card (ZMod (r * b) × ZMod (c * b)) := by omega
    have : Nontrivial (ZMod (r * b) × ZMod (c * b)) := Fintype.one_lt_card_iff_nontrivial.mp hgt1
    exact exists_ne (0, 0)
  have hhist0 : pixelHistogram I (v₀ : ℂ) = 1 := by
    unfold pixelHistogram
    have hset : (Finset.univ.filter fun p : ZMod (r * b) × ZMod (c * b) ↦ I p = (v₀ : ℂ)) =
        {(0, 0)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, I]
      split_ifs with hp
      · simp [hp]
      · simp [hp, hvC.symm]
    rw [hset, Finset.card_singleton]
  have hhist1 : pixelHistogram I (v₁ : ℂ) = (r * b) * (c * b) - 1 := by
    unfold pixelHistogram
    have hset : (Finset.univ.filter fun p : ZMod (r * b) × ZMod (c * b) ↦ I p = (v₁ : ℂ)) =
        Finset.univ.erase (0, 0) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, I]
      split_ifs with hp
      · simp [hp, hvC]
      · simp [hp]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  refine ⟨I, fun p ↦ by simp only [I]; split_ifs <;> simp, ?_, ?_⟩
  · rcases hne_exists with ⟨q, hq⟩
    refine ⟨(0, 0), q, ?_⟩
    simp [I, hq, hvC]
  · intro iters P
    refine ⟨fun v ↦ pixelHistogram_fractalEncrypt r c b iters P I v, ?_⟩
    rw [pixelHistogram_fractalEncrypt, pixelHistogram_fractalEncrypt, hhist0, hhist1]
    omega

end HistogramAnalysis

section CslibEncryptionScheme

/-- An 8-bit single-channel digital image of dimensions `(r * b) × (c * b)` with pixel values in
`Fin 256` (Section 7 RGB channel carrier). -/
abbrev GrayscaleImage (r c b : ℕ) := ZMod (r * b) × ZMod (c * b) → Fin 256

/-- Secret key of the fractal encryption scheme: Arnold Cat Map iteration count and global pixel
shuffling permutation. -/
abbrev FractalKey (r c b : ℕ) := ℕ × Equiv.Perm (ZMod (r * b) × ZMod (c * b))

/-- Exact 8-bit channel encryption induced by the fractal encryption pipeline (Equations (5)–(8)).
-/
def fractalEncryptChannel (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (key : FractalKey r c b) (I : GrayscaleImage r c b) : GrayscaleImage r c b :=
  fun p ↦ I (effectivePerm r c b key.1 key.2 p)

/-- Exact 8-bit channel decryption inverse to `fractalEncryptChannel`. -/
def fractalDecryptChannel (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (key : FractalKey r c b) (C : GrayscaleImage r c b) : GrayscaleImage r c b :=
  fun p ↦ C ((effectivePerm r c b key.1 key.2).symm p)

/-- Exact agreement between `fractalEncryptChannel` on `Fin 256` and the complex 2D-DFT / Arnold
Cat Map / 2D-IDFT / pixel-shuffle pipeline `fractalEncrypt` on embedded 8-bit images. -/
theorem fractalEncryptChannel_eq_fractalEncrypt (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (key : FractalKey r c b) (I : GrayscaleImage r c b) (p : ZMod (r * b) × ZMod (c * b)) :
    ((fractalEncryptChannel r c b key I p : ℕ) : ℂ) =
      fractalEncrypt r c b key.1 key.2 (fun q ↦ ((I q : ℕ) : ℂ)) p := by
  rw [fractalEncrypt_eq_comp_effectivePerm]
  rfl

/-- Exact left-inversion of `fractalEncryptChannel` by `fractalDecryptChannel`. -/
theorem fractalDecryptChannel_leftInverse (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (key : FractalKey r c b) :
    Function.LeftInverse (fractalDecryptChannel r c b key) (fractalEncryptChannel r c b key) := by
  intro I
  ext p
  simp [fractalDecryptChannel, fractalEncryptChannel]

/-- Bundling the 8-bit fractal encryption framework as a private-key encryption scheme in Cslib's
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, for an arbitrary key distribution `gen`. -/
noncomputable def fractalEncScheme (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (gen : PMF (FractalKey r c b)) :
    EncScheme (GrayscaleImage r c b) (FractalKey r c b) (GrayscaleImage r c b) :=
  EncScheme.ofPure gen (fractalEncryptChannel r c b) (fractalDecryptChannel r c b)
    (fractalDecryptChannel_leftInverse r c b)

/-- Every ciphertext in the support of `(fractalEncScheme r c b gen).ciphertextDist m` has the
exact same `Fin 256` pixel histogram as `m`. -/
theorem pixelHistogram_of_mem_support_ciphertextDist (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (gen : PMF (FractalKey r c b)) (m ciph : GrayscaleImage r c b)
    (hc : ciph ∈ ((fractalEncScheme r c b gen).ciphertextDist m).support) (v : Fin 256) :
    pixelHistogram ciph v = pixelHistogram m v := by
  change ciph ∈ (gen.bind fun k ↦ PMF.pure (fractalEncryptChannel r c b k m)).support at hc
  rw [PMF.mem_support_bind_iff] at hc
  rcases hc with ⟨k, _, hk⟩
  rw [PMF.mem_support_pure_iff] at hk
  subst hk
  exact pixelHistogram_comp_perm (effectivePerm r c b k.1 k.2) m v

/-- **Zero-Error Statistical Distinguishability**:
any two 8-bit images with distinct histograms induce completely disjoint ciphertext supports
under `fractalEncScheme`, regardless of the key distribution `gen`. -/
theorem ciphertextDist_disjoint_support_of_histogram_ne (r c b : ℕ)
    [NeZero r] [NeZero c] [NeZero b] (gen : PMF (FractalKey r c b))
    {m₀ m₁ : GrayscaleImage r c b} (hne : pixelHistogram m₀ ≠ pixelHistogram m₁)
    (ciph : GrayscaleImage r c b)
    (h₀ : ciph ∈ ((fractalEncScheme r c b gen).ciphertextDist m₀).support) :
    ciph ∉ ((fractalEncScheme r c b gen).ciphertextDist m₁).support := by
  intro h₁
  apply hne
  funext v
  rw [← pixelHistogram_of_mem_support_ciphertextDist r c b gen m₀ ciph h₀ v,
    pixelHistogram_of_mem_support_ciphertextDist r c b gen m₁ ciph h₁ v]

/-- **Failure of Perfect Secrecy**:
for every grid size `(r * b) × (c * b)` (`r, c, b ≥ 1`) and every key distribution `gen`, the
fractal encryption scheme `fractalEncScheme r c b gen` is not `PerfectlySecret` (and not
`CiphertextIndist`). -/
theorem not_perfectlySecret_fractalEncScheme (r c b : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (gen : PMF (FractalKey r c b)) :
    ¬ (fractalEncScheme r c b gen).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro hind
  let m₀ : GrayscaleImage r c b := fun _ ↦ 0
  let m₁ : GrayscaleImage r c b := fun _ ↦ 1
  have hne : pixelHistogram m₀ ≠ pixelHistogram m₁ := by
    intro heq
    have h0 := congr_fun heq 0
    have hpos : 0 < pixelHistogram m₀ 0 := by
      unfold pixelHistogram
      have hmem : ((0 : ZMod (r * b)), (0 : ZMod (c * b))) ∈
          Finset.univ.filter fun p : ZMod (r * b) × ZMod (c * b) ↦ m₀ p = 0 := by
        simp [m₀]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    have hzero : pixelHistogram m₁ 0 = 0 := by
      unfold pixelHistogram
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      simp [m₁]
    omega
  obtain ⟨ciph, hc₀⟩ := ((fractalEncScheme r c b gen).ciphertextDist m₀).support_nonempty
  have hc₁ : ciph ∉ ((fractalEncScheme r c b gen).ciphertextDist m₁).support :=
    ciphertextDist_disjoint_support_of_histogram_ne r c b gen hne ciph hc₀
  rw [hind m₀ m₁] at hc₀
  exact hc₁ hc₀

end CslibEncryptionScheme

section FidelityCriteria

/-- Mean Squared Error (MSE) between two real-valued images on a finite pixel domain `ι`. -/
noncomputable def mse {ι : Type*} [Fintype ι] (I J : ι → ℝ) : ℝ :=
  (∑ p : ι, (I p - J p) ^ 2) / (Fintype.card ι : ℝ)

/-- Peak Signal-to-Noise Ratio (PSNR, in dB) between two real-valued images with maximum pixel
intensity `maxVal`: `10 * log₁₀(maxVal² / MSE)` (Section 6.2). -/
noncomputable def psnr {ι : Type*} [Fintype ι] (maxVal : ℝ) (I J : ι → ℝ) : ℝ :=
  10 * (Real.log (maxVal ^ 2 / mse I J) / Real.log 10)

/-- Arithmetic mean pixel intensity of an image `I`. -/
noncomputable def imageMean {ι : Type*} [Fintype ι] (I : ι → ℝ) : ℝ :=
  (∑ p : ι, I p) / (Fintype.card ι : ℝ)

/-- Sample pixel variance of an image `I`. -/
noncomputable def imageVar {ι : Type*} [Fintype ι] (I : ι → ℝ) : ℝ :=
  (∑ p : ι, (I p - imageMean I) ^ 2) / (Fintype.card ι : ℝ)

/-- Sample pixel covariance between images `I` and `J`. -/
noncomputable def imageCov {ι : Type*} [Fintype ι] (I J : ι → ℝ) : ℝ :=
  (∑ p : ι, (I p - imageMean I) * (J p - imageMean J)) / (Fintype.card ι : ℝ)

/-- Structural Similarity Index Measure (SSIM) between images `I` and `J` with positive stability
constants `C₁, C₂ > 0` (Section 6.2). -/
noncomputable def ssim {ι : Type*} [Fintype ι] (C₁ C₂ : ℝ) (I J : ι → ℝ) : ℝ :=
  ((2 * imageMean I * imageMean J + C₁) * (2 * imageCov I J + C₂)) /
    ((imageMean I ^ 2 + imageMean J ^ 2 + C₁) * (imageVar I + imageVar J + C₂))

/-- MSE is always nonnegative. -/
theorem mse_nonneg {ι : Type*} [Fintype ι] (I J : ι → ℝ) : 0 ≤ mse I J := by
  unfold mse
  refine div_nonneg (Finset.sum_nonneg fun p _ ↦ sq_nonneg _) ?_
  positivity

/-- MSE vanishes if and only if the two images are identically equal (on a nonempty domain). -/
theorem mse_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (I J : ι → ℝ) :
    mse I J = 0 ↔ I = J := by
  unfold mse
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hsum | hzero
    · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg (I p - J p)).mp hsum
      ext p
      have hp := sq_eq_zero_iff.mp (hterm p (Finset.mem_univ p))
      linarith
    · linarith
  · rintro rfl
    left
    simp

/-- Image variance is always nonnegative. -/
theorem imageVar_nonneg {ι : Type*} [Fintype ι] (I : ι → ℝ) : 0 ≤ imageVar I := by
  unfold imageVar
  refine div_nonneg (Finset.sum_nonneg fun p _ ↦ sq_nonneg _) ?_
  positivity

/-- Self-covariance equals variance. -/
theorem imageCov_self {ι : Type*} [Fintype ι] (I : ι → ℝ) :
    imageCov I I = imageVar I := by
  unfold imageCov imageVar
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ (sq (I p - imageMean I)).symm

/-- For identical images and positive stability constants `C₁, C₂ > 0`, `SSIM(I, I) = 1`. -/
theorem ssim_self {ι : Type*} [Fintype ι] {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (I : ι → ℝ) :
    ssim C₁ C₂ I I = 1 := by
  unfold ssim
  rw [imageCov_self]
  have h1 : 0 < imageMean I ^ 2 + imageMean I ^ 2 + C₁ := by positivity
  have hvar : 0 ≤ imageVar I := imageVar_nonneg I
  have h2 : 0 < imageVar I + imageVar I + C₂ := by linarith
  have hnum :
      (2 * imageMean I * imageMean I + C₁) * (2 * imageVar I + C₂) =
        (imageMean I ^ 2 + imageMean I ^ 2 + C₁) * (imageVar I + imageVar I + C₂) := by
    ring
  rw [hnum, div_self (mul_ne_zero h1.ne' h2.ne')]

/-- PSNR is antitone in MSE (higher fidelity / lower MSE yields higher PSNR, Section 6.2). -/
theorem psnr_antitone_mse {ι : Type*} [Fintype ι] {maxVal : ℝ}
    (hmax : 0 < maxVal) {I J₁ J₂ : ι → ℝ} (hm₁ : 0 < mse I J₁) (hle : mse I J₁ ≤ mse I J₂) :
    psnr maxVal I J₂ ≤ psnr maxVal I J₁ := by
  unfold psnr
  have hm₂ : 0 < mse I J₂ := lt_of_lt_of_le hm₁ hle
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hratio_pos : 0 < maxVal ^ 2 / mse I J₂ := div_pos (sq_pos_of_pos hmax) hm₂
  have hratio_le : maxVal ^ 2 / mse I J₂ ≤ maxVal ^ 2 / mse I J₁ :=
    div_le_div_of_nonneg_left (sq_nonneg maxVal) hm₁ hle
  have hlog_le : Real.log (maxVal ^ 2 / mse I J₂) ≤ Real.log (maxVal ^ 2 / mse I J₁) :=
    Real.log_le_log hratio_pos hratio_le
  have hdiv_le :
      Real.log (maxVal ^ 2 / mse I J₂) / Real.log 10 ≤
        Real.log (maxVal ^ 2 / mse I J₁) / Real.log 10 :=
    div_le_div_of_nonneg_right hlog_le hlog10.le
  linarith

/-- Under exact arithmetic, decrypting a fractal-encrypted real image achieves `MSE = 0`. -/
theorem mse_fractalDecrypt_fractalEncrypt (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    (I : ZMod (r * b) × ZMod (c * b) → ℝ) :
    mse I (fun p ↦
      (fractalDecrypt r c b iters P
        (fractalEncrypt r c b iters P (fun q ↦ (I q : ℂ))) p).re) = 0 := by
  rw [mse_eq_zero_iff]
  ext p
  rw [fractalDecrypt_fractalEncrypt, Complex.ofReal_re]

/-- Under exact arithmetic, decrypting a fractal-encrypted real image achieves `SSIM = 1` for all
positive stability constants `C₁, C₂ > 0`. -/
theorem ssim_fractalDecrypt_fractalEncrypt (r c b iters : ℕ) [NeZero r] [NeZero c] [NeZero b]
    (P : Equiv.Perm (ZMod (r * b) × ZMod (c * b)))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (I : ZMod (r * b) × ZMod (c * b) → ℝ) :
    ssim C₁ C₂ I (fun p ↦
      (fractalDecrypt r c b iters P
        (fractalEncrypt r c b iters P (fun q ↦ (I q : ℂ))) p).re) = 1 := by
  have heq : (fun p ↦
      (fractalDecrypt r c b iters P
        (fractalEncrypt r c b iters P (fun q ↦ (I q : ℂ))) p).re) = I := by
    ext p
    rw [fractalDecrypt_fractalEncrypt, Complex.ofReal_re]
  rw [heq]
  exact ssim_self hC₁ hC₂ I

end FidelityCriteria

section NonVacuityWitness

/-- **Unconditional Non-Degenerate Joint Witness**:
constructs a `4 × 4` image (`r = 2, c = 2, b = 2`, four `2 × 2` blocks) with 4 distinct pixel
intensities `{10, 80, 160, 240}` (skewed histogram `(10, 3, 2, 1)`), `iters = 1` Arnold Cat Map
iteration (nontrivial since `orderOf (arnoldCatMap 2) = 3`), and a non-involution 3-cycle pixel
shuffle `P`, jointly witnessing:
1. exact lossless decryption (`fractalDecrypt` and `fractalDecryptProse`),
2. exact lossless fidelity (`MSE = 0` and `SSIM = 1`),
3. exact histogram invariance with strictly non-uniform encrypted histogram (`10 ≠ 1`), and
4. failure of `PerfectlySecret` for the resulting Cslib `EncScheme`. -/
theorem nonvacuity_fractal_encryption_system :
    ∃ (P : Equiv.Perm (ZMod (2 * 2) × ZMod (2 * 2)))
      (I : ZMod (2 * 2) × ZMod (2 * 2) → ℝ),
      P ^ 2 ≠ 1 ∧
      (∀ p, fractalDecrypt 2 2 2 1 P
          (fractalEncrypt 2 2 2 1 P (fun q ↦ (I q : ℂ))) p = (I p : ℂ)) ∧
      (∀ p, fractalDecryptProse 2 2 2 1 P
          (fractalEncrypt 2 2 2 1 P (fun q ↦ (I q : ℂ))) p = (I p : ℂ)) ∧
      mse I (fun p ↦
        (fractalDecrypt 2 2 2 1 P
          (fractalEncrypt 2 2 2 1 P (fun q ↦ (I q : ℂ))) p).re) = 0 ∧
      ssim (0.01 : ℝ) (0.03 : ℝ) I (fun p ↦
        (fractalDecrypt 2 2 2 1 P
          (fractalEncrypt 2 2 2 1 P (fun q ↦ (I q : ℂ))) p).re) = 1 ∧
      pixelHistogram (fractalEncrypt 2 2 2 1 P (fun q ↦ (I q : ℂ))) (10 : ℂ) = 10 ∧
      pixelHistogram (fractalEncrypt 2 2 2 1 P (fun q ↦ (I q : ℂ))) (240 : ℂ) = 1 ∧
      ¬ (fractalEncScheme 2 2 2 (PMF.pure (1, P))).PerfectlySecret := by
  let P : Equiv.Perm (ZMod (2 * 2) × ZMod (2 * 2)) :=
    Equiv.swap ((0 : ZMod 4), (0 : ZMod 4)) ((0 : ZMod 4), (1 : ZMod 4)) *
      Equiv.swap ((0 : ZMod 4), (1 : ZMod 4)) ((1 : ZMod 4), (0 : ZMod 4))
  let I : ZMod (2 * 2) × ZMod (2 * 2) → ℝ := fun p ↦
    if p = (0, 0) then 240
    else if p = (0, 1) ∨ p = (0, 2) then 160
    else if p = (0, 3) ∨ p = (1, 0) ∨ p = (1, 1) then 80
    else 10
  have hP2 : P ^ 2 ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_arg DFunLike.coe h) (0, 0)
    have hfst := congr_arg Prod.fst h00
    revert hfst
    decide
  have hhist10 : pixelHistogram (fun q ↦ (I q : ℂ)) (10 : ℂ) = 10 := by
    unfold pixelHistogram
    have hset :
        (Finset.univ.filter fun q : ZMod (2 * 2) × ZMod (2 * 2) ↦ (I q : ℂ) = (10 : ℂ)) =
          Finset.univ.filter fun q : ZMod (2 * 2) × ZMod (2 * 2) ↦
            ¬(q = (0, 0) ∨ q = (0, 1) ∨ q = (0, 2) ∨ q = (0, 3) ∨ q = (1, 0) ∨ q = (1, 1)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, I]
      split_ifs with h1 h2 h3
      · simp [h1]
      · rcases h2 with h2 | h2 <;> simp [h2]
      · rcases h3 with h3 | h3 | h3 <;> simp [h3]
      · push Not at h1 h2 h3
        simp [h1, h2.1, h2.2, h3.1, h3.2.1, h3.2.2]
    rw [hset]
    decide
  have hhist240 : pixelHistogram (fun q ↦ (I q : ℂ)) (240 : ℂ) = 1 := by
    unfold pixelHistogram
    have hset :
        (Finset.univ.filter fun q : ZMod (2 * 2) × ZMod (2 * 2) ↦ (I q : ℂ) = (240 : ℂ)) =
          {(0, 0)} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, I]
      split_ifs with h1 h2 h3
      · simp [h1]
      · simp [h1]
      · simp [h1]
      · simp [h1]
    rw [hset, Finset.card_singleton]
  refine ⟨P, I, hP2,
    fun p ↦ congr_fun (fractalDecrypt_fractalEncrypt 2 2 2 1 P _) p,
    fun p ↦ congr_fun (fractalDecryptProse_fractalEncrypt 2 2 2 1 P _) p,
    mse_fractalDecrypt_fractalEncrypt 2 2 2 1 P I,
    ssim_fractalDecrypt_fractalEncrypt 2 2 2 1 P (by norm_num) (by norm_num) I, ?_, ?_,
    not_perfectlySecret_fractalEncScheme 2 2 2 (PMF.pure (1, P))⟩
  · rw [pixelHistogram_fractalEncrypt, hhist10]
  · rw [pixelHistogram_fractalEncrypt, hhist240]

end NonVacuityWitness

end Papers.arxiv_2601_20374

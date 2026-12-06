module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manan Mittal, Kanad Sarkar, Ryan M. Corey,
   John R. Buck, Andrew C. Singer, "Universal Short-Time Fourier Transform: Data-Adaptive
   Window-Length Selection for Time-Frequency Analysis", arXiv:2610.37795 (v1),
   https://arxiv.org/abs/2610.37795v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2610_37795.Defs

/-!
# Causal Multi-Resolution Candidate Bank for the Universal Short-Time Fourier Transform

This module formalizes concrete right-aligned candidate taper families, windowed frames, and the
unitary $N$-point discrete Fourier transform (DFT) bank for the Universal Short-Time Fourier
Transform (U-STFT), proved under standard Lean axioms.

Building on the causal geometry, resolution states, and `IsCandidateTaper` specification from
`Papers.arxiv_2610_37795.Defs`:

1. **Concrete Candidate Tapers**:
   We construct and verify two concrete taper families satisfying `IsCandidateTaper N L`: the
   uniform rectangular taper (`uniformTaper`) and the paper's normalized truncated-Gaussian taper
   (`gaussianTaper`).
2. **Windowed Frames and Real-to-Complex Embedding**:
   Elementwise multiplication $\mathbf{z}_{m,s} = \mathbf{w}_{L_s} \odot \mathbf{x}_m$
   (`windowedFrame w x`) and canonical embedding into $\mathbb{C}^N$ (`realToComplexFrame`).
3. **Unitary $N$-Point DFT, Parseval Unitarity, Impulse Flatness, and Conjugate Symmetry**:
   The unitary $N$-point DFT $\mathcal{F}_N$ (`unitaryDFT`), its exact inverse $\mathcal{F}_N^{-1}$
   (`invUnitaryDFT`), their direct bridges to `ZMod.dft` (`𝓕` and `𝓕⁻`) and the unitary linear
   isometry equivalence `ZMod.unitaryDFT`, Parseval–Plancherel energy conservation, flat spectral
   magnitude $1/N$ of single-sample impulses, conjugate frequency-bin symmetry (`conjFreqBin`) on
   real signals, and the candidate spectrum $\mathbf{X}_{m,s} = \mathcal{F}_N \mathbf{z}_{m,s}$
   (`candidateSpectrum`).

## Main declarations

* `Papers.arxiv_2610_37795.uniformTaper`, `Papers.arxiv_2610_37795.gaussianTaper`: verified
  uniform and truncated-Gaussian candidate tapers.
* `Papers.arxiv_2610_37795.windowedFrame`, `Papers.arxiv_2610_37795.realToComplexFrame`:
  Hadamard windowed frame $\mathbf{z}_{m,s} = \mathbf{w}_{L_s} \odot \mathbf{x}_m$ and coercion.
* `Papers.arxiv_2610_37795.unitaryDFT`, `Papers.arxiv_2610_37795.invUnitaryDFT`,
  `Papers.arxiv_2610_37795.unitaryDFT_eq_zmodUnitaryDFT`,
  `Papers.arxiv_2610_37795.invUnitaryDFT_eq_zmodUnitaryDFT_symm`: unitary $N$-point DFT, inverse
  DFT, and bridges to `ZMod.unitaryDFT`.
* `Papers.arxiv_2610_37795.conjFreqBin`, `Papers.arxiv_2610_37795.candidateSpectrum`:
  conjugate symmetry on real frames and candidate STFT spectrum.

## Source correspondence

* `paper.tex`, Section II-A (lines 97–125) and Appendix A (lines 676–740):
  - Eq. (5) (`paper.tex:102`): `card_activeSupport`, `uniformTaper`,
    `isCandidateTaper_uniformTaper`, `gaussianTaper`, `isCandidateTaper_gaussianTaper`.
  - Eq. (6) (`paper.tex:109`): `windowedFrame`, `windowedFrame_eq_zero_of_lt`,
    `realToComplexFrame`.
  - Eqs. (7)–(8) (`paper.tex:114-125`) & Appendix A (`paper.tex:676-740`): `unitaryDFT`,
    `invUnitaryDFT`, `unitaryDFT_eq_zmodUnitaryDFT`, `invUnitaryDFT_eq_zmodUnitaryDFT_symm`,
    `invUnitaryDFT_unitaryDFT`, `unitaryDFT_invUnitaryDFT`, `sum_norm_unitaryDFT_sq`,
    `norm_unitaryDFT_single_sq`, `conjFreqBin`, `unitaryDFT_realToComplexFrame_conjFreqBin`,
    `candidateSpectrum`.

## Formalization notes
None.
-/

public section

open scoped BigOperators ZMod

namespace Papers.arxiv_2610_37795

/-! ### Concrete Right-Aligned Candidate Tapers -/

/-- The number of buffer indices in the active right-aligned support $\{ \nu \in \mathrm{Fin}\,N
\mid N - L \le \nu \}$ is equal to $L$ whenever $L \le N$. -/
theorem card_activeSupport {N L : ℕ} (hLN : L ≤ N) :
    (Finset.univ.filter (fun ν : Fin N ↦ N - L ≤ ν.1)).card = L := by
  have hcard : (Finset.univ : Finset (Fin L)).card = L := Finset.card_fin L
  refine (Finset.card_bij (fun (i : Fin L) _ ↦ (⟨N - L + i.1, by omega⟩ : Fin N))
    ?_ ?_ ?_).symm.trans hcard
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_add_right (N - L) i.1
  · intro i₁ _ i₂ _ h
    have hval : N - L + i₁.1 = N - L + i₂.1 := congr_arg Fin.val h
    exact Fin.ext (by omega)
  · intro ν hν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν
    refine ⟨⟨ν.1 - (N - L), by omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp; omega

/-- Uniform rectangular candidate taper of active length $L$ in a buffer of length $N$, taking value
$1/L$ on the rightmost $L$ indices $N - L \le \nu < N$ and $0$ elsewhere. -/
noncomputable def uniformTaper (N L : ℕ) (ν : Fin N) : ℝ :=
  if N - L ≤ ν.1 then (L : ℝ)⁻¹ else 0

/-- Function-level definitional formula for `uniformTaper`. -/
theorem uniformTaper_def (N L : ℕ) :
    uniformTaper N L = fun ν : Fin N ↦ if N - L ≤ ν.1 then (L : ℝ)⁻¹ else 0 := by rfl

/-- Pointwise evaluation formula for `uniformTaper`. -/
@[simp, grind =]
theorem uniformTaper_apply (N L : ℕ) (ν : Fin N) :
    uniformTaper N L ν = if N - L ≤ ν.1 then (L : ℝ)⁻¹ else 0 := by rfl

/-- For every active support length $0 < L \le N$, the uniform rectangular taper `uniformTaper N L`
is a valid right-aligned unit-sum candidate taper (`IsCandidateTaper N L`). -/
theorem isCandidateTaper_uniformTaper {N L : ℕ} (hL : 0 < L) (hLN : L ≤ N) :
    IsCandidateTaper N L (uniformTaper N L) where
  le_length := hLN
  zero_of_lt ν hν := by
    have hnot : ¬(N - L ≤ ν.1) := not_le.mpr hν
    simp [uniformTaper, hnot]
  pos_of_ge ν hν := by
    rw [uniformTaper_apply]; split_ifs; exact inv_pos.mpr (Nat.cast_pos.mpr hL)
  sum_eq_one := by
    simp only [uniformTaper_apply]
    rw [← Finset.sum_filter, Finset.sum_const, card_activeSupport hLN, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))

/-- Unnormalized right-aligned Gaussian taper profile of active support length $L$ and scale
parameter $\sigma \in \mathbb{R}$, centered at $N - L / 2$ on the active support
$N - L \le \nu < N$ and vanishing for $0 \le \nu < N - L$. -/
noncomputable def gaussianTaperProfile (N L : ℕ) (σ : ℝ) (ν : Fin N) : ℝ :=
  if N - L ≤ ν.1 then Real.exp (-(((ν.1 : ℝ) - ((N : ℝ) - (L : ℝ) / 2)) / σ) ^ 2 / 2) else 0

/-- Function-level definitional formula for `gaussianTaperProfile`. -/
theorem gaussianTaperProfile_def (N L : ℕ) (σ : ℝ) :
    gaussianTaperProfile N L σ = fun ν : Fin N ↦
      if N - L ≤ ν.1 then Real.exp (-(((ν.1 : ℝ) - ((N : ℝ) - (L : ℝ) / 2)) / σ) ^ 2 / 2)
      else 0 := by rfl

/-- Pointwise evaluation formula for `gaussianTaperProfile`. -/
@[simp, grind =]
theorem gaussianTaperProfile_apply (N L : ℕ) (σ : ℝ) (ν : Fin N) :
    gaussianTaperProfile N L σ ν =
      if N - L ≤ ν.1 then Real.exp (-(((ν.1 : ℝ) - ((N : ℝ) - (L : ℝ) / 2)) / σ) ^ 2 / 2)
      else 0 := by rfl

/-- The unnormalized Gaussian taper profile is everywhere nonnegative. -/
theorem gaussianTaperProfile_nonneg (N L : ℕ) (σ : ℝ) (ν : Fin N) :
    0 ≤ gaussianTaperProfile N L σ ν := by
  rw [gaussianTaperProfile_apply]; split_ifs
  · exact le_of_lt (Real.exp_pos _)
  · exact le_rfl

/-- The unnormalized Gaussian taper profile is strictly positive on its active support
$N - L \le \nu < N$. -/
theorem gaussianTaperProfile_pos_of_ge (N L : ℕ) (σ : ℝ) {ν : Fin N} (hν : N - L ≤ ν.1) :
    0 < gaussianTaperProfile N L σ ν := by
  rw [gaussianTaperProfile_apply]; split_ifs; exact Real.exp_pos _

/-- When $0 < L \le N$, the total sum of the unnormalized Gaussian taper profile is strictly
positive. -/
theorem sum_gaussianTaperProfile_pos {N L : ℕ} (hL : 0 < L) (hLN : L ≤ N) (σ : ℝ) :
    0 < ∑ ν : Fin N, gaussianTaperProfile N L σ ν := by
  have hN : 0 < N := lt_of_lt_of_le hL hLN
  let ν₀ : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hν₀ : N - L ≤ ν₀.1 := by dsimp [ν₀]; omega
  exact Finset.sum_pos' (fun ν _ ↦ gaussianTaperProfile_nonneg N L σ ν)
    ⟨ν₀, Finset.mem_univ ν₀, gaussianTaperProfile_pos_of_ge N L σ hν₀⟩

/-- Normalized right-aligned truncated-Gaussian candidate taper of active support length $L$ and
scale parameter $\sigma$, obtained by normalizing `gaussianTaperProfile N L σ` to unit sum. -/
noncomputable def gaussianTaper (N L : ℕ) (σ : ℝ) (ν : Fin N) : ℝ :=
  gaussianTaperProfile N L σ ν / ∑ μ : Fin N, gaussianTaperProfile N L σ μ

/-- Function-level definitional formula for `gaussianTaper`. -/
theorem gaussianTaper_def (N L : ℕ) (σ : ℝ) :
    gaussianTaper N L σ = fun ν : Fin N ↦
      gaussianTaperProfile N L σ ν / ∑ μ : Fin N, gaussianTaperProfile N L σ μ := by rfl

/-- Pointwise evaluation formula for `gaussianTaper`. -/
@[simp, grind =]
theorem gaussianTaper_apply (N L : ℕ) (σ : ℝ) (ν : Fin N) :
    gaussianTaper N L σ ν =
      gaussianTaperProfile N L σ ν / ∑ μ : Fin N, gaussianTaperProfile N L σ μ := by rfl

/-- For every active support length $0 < L \le N$ and scale parameter $\sigma \in \mathbb{R}$, the
normalized truncated-Gaussian taper `gaussianTaper N L σ` satisfies `IsCandidateTaper N L`. -/
theorem isCandidateTaper_gaussianTaper {N L : ℕ} (hL : 0 < L) (hLN : L ≤ N) (σ : ℝ) :
    IsCandidateTaper N L (gaussianTaper N L σ) where
  le_length := hLN
  zero_of_lt ν hν := by
    have hnot : ¬(N - L ≤ ν.1) := not_le.mpr hν
    simp [gaussianTaper, gaussianTaperProfile, hnot]
  pos_of_ge ν hν :=
    div_pos (gaussianTaperProfile_pos_of_ge N L σ hν) (sum_gaussianTaperProfile_pos hL hLN σ)
  sum_eq_one := by
    simp only [gaussianTaper_apply]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (sum_gaussianTaperProfile_pos hL hLN σ))

/-! ### Windowed Frames and Real-to-Complex Frame Coercion -/

/-- Elementwise (Hadamard) windowed frame $\mathbf{z}_{m,s} = \mathbf{w}_{L_s} \odot \mathbf{x}_m
\in \mathbb{R}^N$ obtained by multiplying a taper $w$ and an observation buffer $x$ pointwise. -/
def windowedFrame {N : ℕ} (w x : Fin N → ℝ) : Fin N → ℝ := fun ν ↦ w ν * x ν

/-- Function-level definitional formula for `windowedFrame`. -/
theorem windowedFrame_def {N : ℕ} (w x : Fin N → ℝ) :
    windowedFrame w x = fun ν ↦ w ν * x ν := by rfl

/-- Pointwise evaluation formula for `windowedFrame`. -/
@[simp, grind =]
theorem windowedFrame_apply {N : ℕ} (w x : Fin N → ℝ) (ν : Fin N) :
    windowedFrame w x ν = w ν * x ν := by rfl

/-- Windowing with the zero taper yields the zero frame. -/
@[simp]
theorem windowedFrame_zero_left {N : ℕ} (x : Fin N → ℝ) :
    windowedFrame (0 : Fin N → ℝ) x = 0 := by ext ν; simp [windowedFrame]

/-- Windowing the zero signal buffer yields the zero frame. -/
@[simp]
theorem windowedFrame_zero_right {N : ℕ} (w : Fin N → ℝ) :
    windowedFrame w (0 : Fin N → ℝ) = 0 := by ext ν; simp [windowedFrame]

/-- Additivity of `windowedFrame` in the taper argument. -/
theorem windowedFrame_add_left {N : ℕ} (w₁ w₂ x : Fin N → ℝ) :
    windowedFrame (w₁ + w₂) x = windowedFrame w₁ x + windowedFrame w₂ x := by
  ext ν; simp [windowedFrame, add_mul]

/-- Additivity of `windowedFrame` in the signal buffer argument. -/
theorem windowedFrame_add_right {N : ℕ} (w x₁ x₂ : Fin N → ℝ) :
    windowedFrame w (x₁ + x₂) = windowedFrame w x₁ + windowedFrame w x₂ := by
  ext ν; simp [windowedFrame, mul_add]

/-- Scalar homogeneity of `windowedFrame` in the taper argument. -/
theorem windowedFrame_smul_left {N : ℕ} (c : ℝ) (w x : Fin N → ℝ) :
    windowedFrame (c • w) x = c • windowedFrame w x := by ext ν; simp [windowedFrame, mul_assoc]

/-- Scalar homogeneity of `windowedFrame` in the signal buffer argument. -/
theorem windowedFrame_smul_right {N : ℕ} (c : ℝ) (w x : Fin N → ℝ) :
    windowedFrame w (c • x) = c • windowedFrame w x := by
  ext ν; simp [windowedFrame, mul_left_comm]

/-- Linearity of `windowedFrame` across a finite sum of tapers. -/
theorem windowedFrame_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (w : ι → Fin N → ℝ)
    (x : Fin N → ℝ) :
    windowedFrame (fun ν ↦ ∑ i ∈ s, w i ν) x = fun ν ↦ ∑ i ∈ s, windowedFrame (w i) x ν := by
  ext ν; simp [windowedFrame, Finset.sum_mul]

/-- For a candidate taper $w$ of support length $L$, the windowed frame vanishes on the
inactive prefix $0 \le \nu < N - L$. -/
theorem windowedFrame_eq_zero_of_lt {N L : ℕ} {w : Fin N → ℝ} (hw : IsCandidateTaper N L w)
    (x : Fin N → ℝ) (ν : Fin N) (hν : ν.1 < N - L) : windowedFrame w x ν = 0 := by
  rw [windowedFrame_apply, hw.zero_of_lt ν hν, zero_mul]

/-- Canonical embedding of a real frame $z \in \mathbb{R}^N$ into $\mathbb{C}^N$. -/
def realToComplexFrame {N : ℕ} (z : Fin N → ℝ) : Fin N → ℂ := fun ν ↦ (z ν : ℂ)

/-- Function-level definitional formula for `realToComplexFrame`. -/
theorem realToComplexFrame_def {N : ℕ} (z : Fin N → ℝ) :
    realToComplexFrame z = fun ν ↦ (z ν : ℂ) := by rfl

/-- Pointwise evaluation formula for `realToComplexFrame`. -/
@[simp, grind =]
theorem realToComplexFrame_apply {N : ℕ} (z : Fin N → ℝ) (ν : Fin N) :
    realToComplexFrame z ν = (z ν : ℂ) := by rfl

/-- `realToComplexFrame` maps the zero real frame to the zero complex frame. -/
@[simp]
theorem realToComplexFrame_zero {N : ℕ} : realToComplexFrame (0 : Fin N → ℝ) = 0 := by
  ext ν; simp [realToComplexFrame]

/-- Additivity of `realToComplexFrame`. -/
theorem realToComplexFrame_add {N : ℕ} (z₁ z₂ : Fin N → ℝ) :
    realToComplexFrame (z₁ + z₂) = realToComplexFrame z₁ + realToComplexFrame z₂ := by
  ext ν; simp [realToComplexFrame]

/-- Real scalar homogeneity of `realToComplexFrame`. -/
theorem realToComplexFrame_smul {N : ℕ} (c : ℝ) (z : Fin N → ℝ) :
    realToComplexFrame (c • z) = (c : ℂ) • realToComplexFrame z := by
  ext ν; simp [realToComplexFrame]

/-- `realToComplexFrame` commutes with finite sums. -/
theorem realToComplexFrame_sum {N : ℕ} {ι : Type*} (s : Finset ι) (z : ι → Fin N → ℝ) :
    realToComplexFrame (fun ν ↦ ∑ i ∈ s, z i ν) = fun ν ↦ ∑ i ∈ s, realToComplexFrame (z i) ν := by
  ext ν; simp [realToComplexFrame]

/-- Pointwise norm preservation of `realToComplexFrame`. -/
theorem norm_realToComplexFrame {N : ℕ} (z : Fin N → ℝ) (ν : Fin N) :
    ‖realToComplexFrame z ν‖ = ‖z ν‖ := by simp [realToComplexFrame]

/-- Sum of squared norms of `realToComplexFrame z` equals the real $L^2$ energy
$\sum_{\nu=0}^{N-1} z[\nu]^2$. -/
theorem sum_norm_realToComplexFrame_sq {N : ℕ} (z : Fin N → ℝ) :
    ∑ ν : Fin N, ‖realToComplexFrame z ν‖ ^ 2 = ∑ ν : Fin N, (z ν) ^ 2 := by
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [norm_realToComplexFrame, Real.norm_eq_abs, sq_abs]

/-- `realToComplexFrame` is injective. -/
theorem realToComplexFrame_injective (N : ℕ) : Function.Injective (realToComplexFrame (N := N)) :=
  fun _ _ h ↦ funext fun ν ↦ Complex.ofReal_injective (congr_fun h ν)

/-- `realToComplexFrame z` vanishes if and only if $z = 0$. -/
@[simp]
theorem realToComplexFrame_eq_zero_iff {N : ℕ} (z : Fin N → ℝ) :
    realToComplexFrame z = 0 ↔ z = 0 :=
  ⟨fun h ↦ realToComplexFrame_injective N (h.trans realToComplexFrame_zero.symm),
    fun h ↦ by rw [h, realToComplexFrame_zero]⟩

/-! ### Unitary $N$-Point DFT, Inverse DFT, Parseval Unitarity, and Real Conjugate Symmetry -/

/-- The unitary $N$-point discrete Fourier transform $\mathcal{F}_N \colon \mathbb{C}^N \to
\mathbb{C}^N$, defined by $[\mathcal{F}_N \mathbf{z}][k] = \frac{1}{\sqrt{N}} \sum_{\nu=0}^{N-1}
z[\nu] e^{-i 2\pi k \nu / N}$. -/
noncomputable def unitaryDFT {N : ℕ} (z : Fin N → ℂ) (k : Fin N) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℂ))⁻¹ *
    ∑ ν : Fin N, z ν * Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (ν.1 : ℂ) / (N : ℂ))

/-- Function-level definitional formula for `unitaryDFT`. -/
theorem unitaryDFT_def {N : ℕ} (z : Fin N → ℂ) :
    unitaryDFT z = fun k : Fin N ↦ ((Real.sqrt (N : ℝ) : ℂ))⁻¹ *
      ∑ ν : Fin N,
        z ν * Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (ν.1 : ℂ) / (N : ℂ)) := by rfl

/-- Pointwise evaluation formula for `unitaryDFT`. -/
@[simp, grind =]
theorem unitaryDFT_apply {N : ℕ} (z : Fin N → ℂ) (k : Fin N) :
    unitaryDFT z k = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ *
      ∑ ν : Fin N,
        z ν * Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (ν.1 : ℂ) / (N : ℂ)) := by rfl

/-- The inverse unitary $N$-point discrete Fourier transform $\mathcal{F}_N^{-1} \colon
\mathbb{C}^N \to \mathbb{C}^N$, defined by $[\mathcal{F}_N^{-1} \mathbf{X}][\nu] =
\frac{1}{\sqrt{N}} \sum_{k=0}^{N-1} X[k] e^{i 2\pi k \nu / N}$. -/
noncomputable def invUnitaryDFT {N : ℕ} (X : Fin N → ℂ) (ν : Fin N) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℂ))⁻¹ *
    ∑ k : Fin N, X k * Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (ν.1 : ℂ) / (N : ℂ))

/-- Function-level definitional formula for `invUnitaryDFT`. -/
theorem invUnitaryDFT_def {N : ℕ} (X : Fin N → ℂ) :
    invUnitaryDFT X = fun ν : Fin N ↦ ((Real.sqrt (N : ℝ) : ℂ))⁻¹ *
      ∑ k : Fin N,
        X k * Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (ν.1 : ℂ) / (N : ℂ)) := by rfl

/-- Pointwise evaluation formula for `invUnitaryDFT`. -/
@[simp, grind =]
theorem invUnitaryDFT_apply {N : ℕ} (X : Fin N → ℂ) (ν : Fin N) :
    invUnitaryDFT X ν = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ *
      ∑ k : Fin N,
        X k * Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (ν.1 : ℂ) / (N : ℂ)) := by rfl

/-- Canonical bijection between `Fin N` and `ZMod N` for `[NeZero N]` sending `ν ↦ (ν.1 : ZMod N)`
with inverse `j ↦ ⟨j.val, ZMod.val_lt j⟩`. -/
def finEquivZMod (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun ν := (ν.1 : ZMod N)
  invFun j := ⟨j.val, ZMod.val_lt j⟩
  left_inv ν := by ext; exact ZMod.val_natCast_of_lt ν.2
  right_inv j := ZMod.natCast_zmod_val j

/-- Pointwise evaluation formula for `finEquivZMod`. -/
@[simp, grind =]
theorem finEquivZMod_apply (N : ℕ) [NeZero N] (ν : Fin N) :
    finEquivZMod N ν = (ν.1 : ZMod N) := by rfl

/-- Pointwise evaluation formula for `(finEquivZMod N).symm`. -/
@[simp, grind =]
theorem finEquivZMod_symm_apply (N : ℕ) [NeZero N] (j : ZMod N) :
    (finEquivZMod N).symm j = ⟨j.val, ZMod.val_lt j⟩ := by rfl

/-- Identification of the negative Fourier kernel $e^{-i 2\pi k \nu / N}$ with `ZMod.stdAddChar`. -/
private theorem exp_neg_mul_eq_stdAddChar {N : ℕ} [NeZero N] (k ν : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) / (N : ℂ)) =
      ZMod.stdAddChar (-((ν : ZMod N) * (k : ZMod N))) := by
  have hcast : (-((ν : ZMod N) * (k : ZMod N))) = (((-((k : ℤ) * (ν : ℤ))) : ℤ) : ZMod N) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

/-- Identification of the positive Fourier kernel $e^{i 2\pi k \nu / N}$ with `ZMod.stdAddChar`. -/
private theorem exp_pos_mul_eq_stdAddChar {N : ℕ} [NeZero N] (k ν : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) / (N : ℂ)) =
      ZMod.stdAddChar ((k : ZMod N) * (ν : ZMod N)) := by
  have hcast : ((k : ZMod N) * (ν : ZMod N)) = ((((k : ℤ) * (ν : ℤ)) : ℤ) : ZMod N) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

/-- Exact bridge between `unitaryDFT` on `Fin N → ℂ` and Mathlib's `ZMod.dft` (`𝓕`). -/
theorem unitaryDFT_eq_zmodDFT {N : ℕ} [NeZero N] (z : Fin N → ℂ) (k : Fin N) :
    unitaryDFT z k =
      ((Real.sqrt (N : ℝ) : ℂ))⁻¹ * 𝓕 (z ∘ (finEquivZMod N).symm) (finEquivZMod N k) := by
  rw [unitaryDFT_apply, ZMod.dft_apply]; congr 1
  refine Fintype.sum_equiv (finEquivZMod N) _ _ fun ν ↦ ?_
  rw [Function.comp_apply, (finEquivZMod N).symm_apply_apply, finEquivZMod_apply,
    finEquivZMod_apply, exp_neg_mul_eq_stdAddChar, smul_eq_mul, mul_comm]

/-- Exact bridge between `invUnitaryDFT` on `Fin N → ℂ` and Mathlib's inverse DFT `𝓕⁻`. -/
theorem invUnitaryDFT_eq_zmodInvDFT {N : ℕ} [NeZero N] (X : Fin N → ℂ) (ν : Fin N) :
    invUnitaryDFT X ν =
      (Real.sqrt (N : ℝ) : ℂ) * 𝓕⁻ (X ∘ (finEquivZMod N).symm) (finEquivZMod N ν) := by
  have hsqrt : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hsq : (Real.sqrt (N : ℝ) : ℂ) * ((N : ℂ)⁻¹) = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ := by
    have hN : (N : ℂ) = (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
    rw [hN, mul_inv, mul_inv_cancel_left₀ hsqrt]
  rw [invUnitaryDFT_apply, ZMod.invDFT_apply, smul_eq_mul, ← mul_assoc, hsq]; congr 1
  refine Fintype.sum_equiv (finEquivZMod N) _ _ fun k ↦ ?_
  rw [Function.comp_apply, (finEquivZMod N).symm_apply_apply, finEquivZMod_apply,
    finEquivZMod_apply, exp_pos_mul_eq_stdAddChar, smul_eq_mul, mul_comm]

/-- Canonical-carrier bridge identifying `unitaryDFT` with the unitary linear isometry
`ZMod.unitaryDFT` on `EuclideanSpace ℂ (ZMod N)`. -/
theorem unitaryDFT_eq_zmodUnitaryDFT {N : ℕ} [NeZero N] (z : Fin N → ℂ) (k : Fin N) :
    unitaryDFT z k =
      ZMod.unitaryDFT N (WithLp.toLp 2 (z ∘ (finEquivZMod N).symm)) (finEquivZMod N k) := by
  rw [ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, unitaryDFT_eq_zmodDFT]

/-- Canonical-carrier bridge identifying `invUnitaryDFT` with the inverse unitary linear isometry
`(ZMod.unitaryDFT N).symm` on `EuclideanSpace ℂ (ZMod N)`. -/
theorem invUnitaryDFT_eq_zmodUnitaryDFT_symm {N : ℕ} [NeZero N] (X : Fin N → ℂ) (ν : Fin N) :
    invUnitaryDFT X ν =
      (ZMod.unitaryDFT N).symm (WithLp.toLp 2 (X ∘ (finEquivZMod N).symm)) (finEquivZMod N ν) := by
  rw [ZMod.unitaryDFT_symm_apply, WithLp.ofLp_toLp, invUnitaryDFT_eq_zmodInvDFT]

/-- `unitaryDFT` maps the zero vector to the zero spectrum. -/
@[simp]
theorem unitaryDFT_zero {N : ℕ} : unitaryDFT (0 : Fin N → ℂ) = 0 := by ext k; simp [unitaryDFT]

/-- Additivity of `unitaryDFT`. -/
theorem unitaryDFT_add {N : ℕ} (z₁ z₂ : Fin N → ℂ) :
    unitaryDFT (z₁ + z₂) = unitaryDFT z₁ + unitaryDFT z₂ := by
  ext k; simp [unitaryDFT, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex scalar homogeneity of `unitaryDFT`. -/
theorem unitaryDFT_smul {N : ℕ} (c : ℂ) (z : Fin N → ℂ) :
    unitaryDFT (c • z) = c • unitaryDFT z := by
  ext k
  simp only [unitaryDFT_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    mul_left_comm]

/-- Real scalar homogeneity of `unitaryDFT`. -/
theorem unitaryDFT_real_smul {N : ℕ} (c : ℝ) (z : Fin N → ℂ) :
    unitaryDFT (c • z) = c • unitaryDFT z := unitaryDFT_smul (c : ℂ) z

/-- `unitaryDFT` commutes with finite sums of vectors. -/
theorem unitaryDFT_sum {N : ℕ} {ι : Type*} (s : Finset ι) (z : ι → Fin N → ℂ) :
    unitaryDFT (fun ν ↦ ∑ i ∈ s, z i ν) = fun k ↦ ∑ i ∈ s, unitaryDFT (z i) k := by
  ext k; simp only [unitaryDFT_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]

/-- `invUnitaryDFT` maps the zero spectrum to the zero vector. -/
@[simp]
theorem invUnitaryDFT_zero {N : ℕ} : invUnitaryDFT (0 : Fin N → ℂ) = 0 := by
  ext ν; simp [invUnitaryDFT]

/-- Additivity of `invUnitaryDFT`. -/
theorem invUnitaryDFT_add {N : ℕ} (X₁ X₂ : Fin N → ℂ) :
    invUnitaryDFT (X₁ + X₂) = invUnitaryDFT X₁ + invUnitaryDFT X₂ := by
  ext ν; simp [invUnitaryDFT, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex scalar homogeneity of `invUnitaryDFT`. -/
theorem invUnitaryDFT_smul {N : ℕ} (c : ℂ) (X : Fin N → ℂ) :
    invUnitaryDFT (c • X) = c • invUnitaryDFT X := by
  ext ν
  simp only [invUnitaryDFT_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    mul_left_comm]

/-- Real scalar homogeneity of `invUnitaryDFT`. -/
theorem invUnitaryDFT_real_smul {N : ℕ} (c : ℝ) (X : Fin N → ℂ) :
    invUnitaryDFT (c • X) = c • invUnitaryDFT X := invUnitaryDFT_smul (c : ℂ) X

/-- `invUnitaryDFT` commutes with finite sums of spectra. -/
theorem invUnitaryDFT_sum {N : ℕ} {ι : Type*} (s : Finset ι) (X : ι → Fin N → ℂ) :
    invUnitaryDFT (fun k ↦ ∑ i ∈ s, X i k) = fun ν ↦ ∑ i ∈ s, invUnitaryDFT (X i) ν := by
  ext ν; simp only [invUnitaryDFT_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]

/-- Left Fourier inversion for the unitary $N$-point DFT:
$\mathcal{F}_N^{-1}(\mathcal{F}_N \mathbf{z}) = \mathbf{z}$ for $N > 0$. -/
@[simp]
theorem invUnitaryDFT_unitaryDFT {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ) :
    invUnitaryDFT (unitaryDFT z) = z := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hsqrt : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  ext ν; rw [invUnitaryDFT_eq_zmodInvDFT]
  have hcomp : unitaryDFT z ∘ (finEquivZMod N).symm =
      ((Real.sqrt (N : ℝ) : ℂ))⁻¹ • 𝓕 (z ∘ (finEquivZMod N).symm) := by
    ext j
    rw [Function.comp_apply, unitaryDFT_eq_zmodDFT, (finEquivZMod N).apply_symm_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hcomp, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft.symm_apply_apply,
    mul_inv_cancel_left₀ hsqrt, Function.comp_apply, (finEquivZMod N).symm_apply_apply]

/-- Right Fourier inversion for the unitary $N$-point DFT:
$\mathcal{F}_N(\mathcal{F}_N^{-1} \mathbf{X}) = \mathbf{X}$ for $N > 0$. -/
@[simp]
theorem unitaryDFT_invUnitaryDFT {N : ℕ} (hN : 0 < N) (X : Fin N → ℂ) :
    unitaryDFT (invUnitaryDFT X) = X := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hsqrt : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  ext k; rw [unitaryDFT_eq_zmodDFT]
  have hcomp : invUnitaryDFT X ∘ (finEquivZMod N).symm =
      (Real.sqrt (N : ℝ) : ℂ) • 𝓕⁻ (X ∘ (finEquivZMod N).symm) := by
    ext j
    rw [Function.comp_apply, invUnitaryDFT_eq_zmodInvDFT, (finEquivZMod N).apply_symm_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hcomp, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft.apply_symm_apply,
    inv_mul_cancel_left₀ hsqrt, Function.comp_apply, (finEquivZMod N).symm_apply_apply]

/-- Injectivity of the unitary $N$-point DFT for $N > 0$. -/
theorem unitaryDFT_injective {N : ℕ} (hN : 0 < N) : Function.Injective (unitaryDFT (N := N)) :=
  Function.LeftInverse.injective (invUnitaryDFT_unitaryDFT hN)

/-- The unitary $N$-point DFT of $z$ vanishes if and only if $z = 0$ (for $N > 0$). -/
@[simp]
theorem unitaryDFT_eq_zero_iff {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ) :
    unitaryDFT z = 0 ↔ z = 0 :=
  ⟨fun h ↦ unitaryDFT_injective hN (h.trans unitaryDFT_zero.symm),
    fun h ↦ by rw [h, unitaryDFT_zero]⟩

/-- Parseval–Plancherel energy conservation for the unitary $N$-point DFT:
$\sum_{k=0}^{N-1} |[\mathcal{F}_N \mathbf{z}][k]|^2 = \sum_{\nu=0}^{N-1} |z[\nu]|^2$. -/
theorem sum_norm_unitaryDFT_sq {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ) :
    ∑ k : Fin N, ‖unitaryDFT z k‖ ^ 2 = ∑ ν : Fin N, ‖z ν‖ ^ 2 := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h1 : ∑ k : Fin N, ‖unitaryDFT z k‖ ^ 2 =
      ∑ k : Fin N, (N : ℝ)⁻¹ * ‖𝓕 (z ∘ (finEquivZMod N).symm) (finEquivZMod N k)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [unitaryDFT_eq_zmodDFT, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg N), inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [h1, ← Finset.mul_sum]
  have h2 : ∑ k : Fin N, ‖𝓕 (z ∘ (finEquivZMod N).symm) (finEquivZMod N k)‖ ^ 2 =
      ∑ j : ZMod N, ‖𝓕 (z ∘ (finEquivZMod N).symm) j‖ ^ 2 :=
    Fintype.sum_equiv (finEquivZMod N) _ _ fun _ ↦ rfl
  rw [h2, ZMod.sum_norm_dft_sq_eq, inv_mul_cancel_left₀ hN0]
  exact Fintype.sum_equiv (finEquivZMod N).symm _ _ fun _ ↦ rfl

/-- Unitary DFT of a single-coordinate impulse $c \mathbf{e}_{\nu_0}$. -/
theorem unitaryDFT_single {N : ℕ} (ν₀ k : Fin N) (c : ℂ) :
    unitaryDFT (Pi.single ν₀ c) k = ((Real.sqrt (N : ℝ) : ℂ))⁻¹ *
      (c * Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (ν₀.1 : ℂ) / (N : ℂ))) := by
  rw [unitaryDFT_apply, Finset.sum_eq_single ν₀]
  · simp
  · intro ν _ hν; simp [Pi.single_eq_of_ne hν]
  · intro h; exact absurd (Finset.mem_univ ν₀) h

/-- The unitary DFT of a single-coordinate impulse $c \mathbf{e}_{\nu_0}$ has flat squared
magnitude $|c|^2 / N$ across every frequency bin $k$. -/
theorem norm_unitaryDFT_single_sq {N : ℕ} (hN : 0 < N) (ν₀ k : Fin N) (c : ℂ) :
    ‖unitaryDFT (Pi.single ν₀ c) k‖ ^ 2 = ‖c‖ ^ 2 / (N : ℝ) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rw [unitaryDFT_single, exp_neg_mul_eq_stdAddChar, norm_mul, norm_mul,
    (ZMod.stdAddChar (N := N)).norm_apply, mul_one, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg N), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), inv_mul_eq_div]

/-- When $|c| = 1$ (so $z = e^{i\theta} \mathbf{e}_{\nu_0}$ is a unit-norm impulse), its unitary
DFT has flat squared magnitude $1 / N$ across all frequency bins $k \in \{0, \dots, N - 1\}$. -/
theorem norm_unitaryDFT_single_sq_of_norm_eq_one {N : ℕ} (hN : 0 < N) (ν₀ k : Fin N) {c : ℂ}
    (hc : ‖c‖ = 1) : ‖unitaryDFT (Pi.single ν₀ c) k‖ ^ 2 = 1 / (N : ℝ) := by
  rw [norm_unitaryDFT_single_sq hN ν₀ k c, hc, one_pow]

/-- Conjugate frequency bin $(N - k) \bmod N$ in `Fin N`. -/
def conjFreqBin {N : ℕ} (k : Fin N) : Fin N :=
  ⟨(N - k.1) % N,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero k.1 k.2))⟩

/-- Function-level definitional formula for `conjFreqBin`. -/
theorem conjFreqBin_def {N : ℕ} :
    conjFreqBin (N := N) = fun k : Fin N ↦ ⟨(N - k.1) % N,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero k.1 k.2))⟩ := by rfl

/-- Pointwise evaluation formula for `conjFreqBin`. -/
@[simp, grind =]
theorem conjFreqBin_apply {N : ℕ} (k : Fin N) :
    conjFreqBin k = ⟨(N - k.1) % N,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_lt_zero k.1 k.2))⟩ := by rfl

/-- Pointwise evaluation formula for the underlying index of `conjFreqBin`. -/
theorem conjFreqBin_val {N : ℕ} (k : Fin N) : (conjFreqBin k).1 = (N - k.1) % N := by rfl

/-- In `ZMod N`, the conjugate frequency bin `conjFreqBin k` corresponds to $-k$. -/
theorem finEquivZMod_conjFreqBin {N : ℕ} [NeZero N] (k : Fin N) :
    finEquivZMod N (conjFreqBin k) = -finEquivZMod N k := by
  rw [finEquivZMod_apply, finEquivZMod_apply, conjFreqBin_val, ZMod.natCast_mod,
    Nat.cast_sub k.2.le, ZMod.natCast_self, zero_sub]

/-- The DC frequency bin $0$ is fixed by `conjFreqBin`. -/
theorem conjFreqBin_zero {N : ℕ} [NeZero N] : conjFreqBin (0 : Fin N) = 0 := by
  apply (finEquivZMod N).injective
  rw [finEquivZMod_conjFreqBin, finEquivZMod_apply, Fin.val_zero, Nat.cast_zero, neg_zero]

/-- Frequency bin conjugation `conjFreqBin` is an involution on `Fin N`. -/
theorem conjFreqBin_conjFreqBin {N : ℕ} (k : Fin N) : conjFreqBin (conjFreqBin k) = k := by
  have : NeZero N := ⟨by rintro rfl; exact Nat.not_lt_zero k.1 k.2⟩
  apply (finEquivZMod N).injective
  rw [finEquivZMod_conjFreqBin, finEquivZMod_conjFreqBin, neg_neg]

/-- Conjugate symmetry of the unitary $N$-point DFT of a real-valued frame $\mathbf{z} \in
\mathbb{R}^N$: $[\mathcal{F}_N \mathbf{z}][(N - k) \bmod N] = \overline{[\mathcal{F}_N
\mathbf{z}][k]}$. -/
theorem unitaryDFT_realToComplexFrame_conjFreqBin {N : ℕ} (z : Fin N → ℝ) (k : Fin N) :
    unitaryDFT (realToComplexFrame z) (conjFreqBin k) =
      star (unitaryDFT (realToComplexFrame z) k) := by
  have : NeZero N := ⟨by rintro rfl; exact Nat.not_lt_zero k.1 k.2⟩
  change unitaryDFT (realToComplexFrame z) (conjFreqBin k) =
    starRingEnd ℂ (unitaryDFT (realToComplexFrame z) k)
  rw [unitaryDFT_apply, unitaryDFT_apply, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]; congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [realToComplexFrame_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 1
  have hconj :
      starRingEnd ℂ (-2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (ν.1 : ℂ) / (N : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (ν.1 : ℂ) / (N : ℂ) := by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring
  rw [hconj, exp_neg_mul_eq_stdAddChar, exp_pos_mul_eq_stdAddChar]
  have hk : ((conjFreqBin k).1 : ZMod N) = -(k.1 : ZMod N) := finEquivZMod_conjFreqBin k
  rw [hk, mul_neg, neg_neg, mul_comm]

/-- Magnitude symmetry of the unitary $N$-point DFT of a real frame across conjugate bins:
$|[\mathcal{F}_N \mathbf{z}][(N - k) \bmod N]| = |[\mathcal{F}_N \mathbf{z}][k]|$. -/
theorem norm_unitaryDFT_realToComplexFrame_conjFreqBin {N : ℕ} (z : Fin N → ℝ) (k : Fin N) :
    ‖unitaryDFT (realToComplexFrame z) (conjFreqBin k)‖ =
      ‖unitaryDFT (realToComplexFrame z) k‖ := by
  rw [unitaryDFT_realToComplexFrame_conjFreqBin, norm_star]

/-! ### Candidate STFT Spectrum -/

/-- Candidate STFT spectrum $\mathbf{X}_{m,s} = \mathcal{F}_N(\mathbf{w}_{L_s} \odot \mathbf{x}_m)
\in \mathbb{C}^N$ obtained by applying the unitary $N$-point DFT to `windowedFrame w x`. -/
noncomputable def candidateSpectrum {N : ℕ} (w x : Fin N → ℝ) : Fin N → ℂ :=
  unitaryDFT (realToComplexFrame (windowedFrame w x))

/-- Function-level definitional formula for `candidateSpectrum`. -/
theorem candidateSpectrum_def {N : ℕ} (w x : Fin N → ℝ) :
    candidateSpectrum w x = unitaryDFT (realToComplexFrame (windowedFrame w x)) := by rfl

/-- Pointwise evaluation formula for `candidateSpectrum`. -/
@[simp, grind =]
theorem candidateSpectrum_apply {N : ℕ} (w x : Fin N → ℝ) (k : Fin N) :
    candidateSpectrum w x k = unitaryDFT (realToComplexFrame (windowedFrame w x)) k := by rfl

/-- Applying the inverse unitary DFT $\mathcal{F}_N^{-1}$ to the candidate spectrum recovers the
complex-embedded windowed frame $\mathbf{z}_{m,s} = \mathbf{w}_{L_s} \odot \mathbf{x}_m$. -/
@[simp]
theorem invUnitaryDFT_candidateSpectrum {N : ℕ} (hN : 0 < N) (w x : Fin N → ℝ) :
    invUnitaryDFT (candidateSpectrum w x) = realToComplexFrame (windowedFrame w x) :=
  invUnitaryDFT_unitaryDFT hN (realToComplexFrame (windowedFrame w x))

/-- Parseval identity for a candidate STFT spectrum: the spectral energy
$\sum_{k=0}^{N-1} |X_{m,s}[k]|^2$ equals the time-domain windowed frame energy
$\sum_{\nu=0}^{N-1} z_{m,s}[\nu]^2$. -/
theorem sum_norm_candidateSpectrum_sq {N : ℕ} (hN : 0 < N) (w x : Fin N → ℝ) :
    ∑ k : Fin N, ‖candidateSpectrum w x k‖ ^ 2 = ∑ ν : Fin N, (windowedFrame w x ν) ^ 2 := by
  rw [candidateSpectrum_def, sum_norm_unitaryDFT_sq hN, sum_norm_realToComplexFrame_sq]

/-- A candidate STFT spectrum vanishes identically if and only if the windowed frame vanishes
identically (for $N > 0$). -/
@[simp]
theorem candidateSpectrum_eq_zero_iff {N : ℕ} (hN : 0 < N) (w x : Fin N → ℝ) :
    candidateSpectrum w x = 0 ↔ windowedFrame w x = 0 := by
  rw [candidateSpectrum_def, unitaryDFT_eq_zero_iff hN, realToComplexFrame_eq_zero_iff]

/-- Conjugate symmetry of a candidate STFT spectrum across `conjFreqBin`. -/
theorem candidateSpectrum_conjFreqBin {N : ℕ} (w x : Fin N → ℝ) (k : Fin N) :
    candidateSpectrum w x (conjFreqBin k) = star (candidateSpectrum w x k) :=
  unitaryDFT_realToComplexFrame_conjFreqBin (windowedFrame w x) k

attribute [nolint defsWithUnderscore]
  uniformTaper gaussianTaperProfile gaussianTaper windowedFrame realToComplexFrame
  unitaryDFT invUnitaryDFT finEquivZMod conjFreqBin candidateSpectrum

end Papers.arxiv_2610_37795

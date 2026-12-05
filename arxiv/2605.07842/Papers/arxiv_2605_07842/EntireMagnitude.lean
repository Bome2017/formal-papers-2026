module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.StripTrapezoidal
public import Papers.arxiv_2605_07842.Uniqueness

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Analytic Continuation of STLCT Magnitudes, Trapezoidal Rule, and Local Discretization Error

This module formalizes the sampling lattice, noisy phaseless STLCT measurements, analytic
continuation of squared STLCT magnitudes, strip trapezoidal quadrature bound, and explicit local
discretization error theorem from Section 5 (Subsections 5.1--5.2) and Appendices A.4--A.5 of
`arXiv:2605.07842`:

1. **Sampling carriers**: `stlctMag` (`M_f`), `samplingLattice` (`X_{N,H,h}`),
   `noisyStlctSamples` (`Y_{n,k}`), `seqSupNorm` (`‖c‖_∞`), `sampleMatrixInfNorm` (`‖η‖_∞`),
   `trapezoidalTrunc` (`I_h^H`), `trapezoidalInf` (`I_h^∞`), and `localDiscApprox` (`𝒢_p`).
2. **Entire extension of squared STLCT magnitudes (Lemma 5.2)**:
   `trigCoeff` (`r̆_ℓ^x`), `norm_trigCoeff_le`, `trigSeriesComplex` (`V_x`), `stlctMagComplex`,
   `stlctMag_eq_stlctMagComplex`, `differentiable_stlctMagComplex`, and
   `entire_extension_stlctMag`.
3. **Exponentially convergent trapezoidal rule on horizontal strips (Lemma 5.3)**: `stripU`,
`stripL1Sup`, and `trapezoidal_rule_strip_error`
   (proved under standard Lean axioms via `Approximation.tsum_sub_integral_le_of_strip`).
4. **Explicit local discretization error (Theorem 5.1)**:
   `local_discrete_error_of_int_offset` and `local_discrete_error`.

## Main declarations

* `stlctMag`, `samplingLattice`, `noisyStlctSamples`, `seqSupNorm`, `sampleMatrixInfNorm`
* `trigCoeff`, `trigSeriesComplex`, `stlctMagComplex`, `norm_trigCoeff_le`,
  `stlctMag_eq_stlctMagComplex`, `differentiable_stlctMagComplex`, `entire_extension_stlctMag`
* `stripU`, `stripL1Sup`, `trapezoidalTrunc`, `trapezoidalInf`, `trapezoidal_rule_strip_error`
* `localDiscApprox`, `local_discrete_error_of_int_offset`, `local_discrete_error`

## Source correspondence

Corresponds to Section 5 (Subsections 5.1--5.2: `\label{noisy.data.def}`) and Appendices A.4--A.5 of
`stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2605_07842

/-! ### Sampling Lattice, Noisy STLCT Data, and Sequence / Matrix Norms -/

/-- Squared STLCT magnitude `M_f(x, t) := ‖S_{φ̌}^A f(x, t)‖²` with chirp-modulated Gaussian
window `φ̌`. -/
def stlctMag (A : SL(2, ℝ)) (σ : ℝ) (f : ℝ → ℂ) (x t : ℝ) : ℝ :=
  ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f x t‖ ^ 2

theorem stlctMag_def (A : SL(2, ℝ)) (σ : ℝ) (f : ℝ → ℂ) (x t : ℝ) :
    stlctMag A σ f x t =
      ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f x t‖ ^ 2 := by rfl

@[simp, grind =]
theorem stlctMag_apply (A : SL(2, ℝ)) (σ : ℝ) (f : ℝ → ℂ) (x t : ℝ) :
    stlctMag A σ f x t =
      ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f x t‖ ^ 2 := by rfl

theorem stlctMag_nonneg (A : SL(2, ℝ)) (σ : ℝ) (f : ℝ → ℂ) (x t : ℝ) :
    0 ≤ stlctMag A σ f x t := sq_nonneg _

/-- Every `c ∈ ℓ^∞(ℤ)` defines a signal `shiftInvariantSeries φ β c ∈ V_β^∞(φ)`. -/
theorem memShiftInvariantInfty_shiftInvariantSeries {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {c : ℤ → ℂ} (hc : Memℓp c ⊤) :
    MemShiftInvariantInfty σ β
      (shiftInvariantSeries (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β c) := by
  obtain ⟨_, _, hs_pt, _⟩ := summable_and_bound_shiftInvariantSeries_of_memWiener
    (memWienerShiftSpace_gaussianGen hσ) hβ hc
  rw [memShiftInvariantInfty_iff, memGenShiftInvariantInfty_iff]
  exact ⟨c, hc, fun t ↦ (hs_pt t).of_norm, rfl⟩

/-- Finite discrete sampling lattice
`X_{N,H,h} := (β / 2) {-N, …, N} × h {-H, …, H} ⊆ ℝ²` (Section 5.1). -/
def samplingLattice (β h : ℝ) (N H : ℕ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ∃ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    ∃ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), z = ((β / 2) * (n : ℝ), h * (k : ℝ))}

theorem samplingLattice_def (β h : ℝ) (N H : ℕ) :
    samplingLattice β h N H =
      {z : ℝ × ℝ | ∃ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∃ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), z = ((β / 2) * (n : ℝ), h * (k : ℝ))} := by rfl

/-- Noisy phaseless STLCT samples `Y_{n,k} = M_f((β / 2) n, h k) + η_{n,k}`
(Eq. (5.1)). -/
def noisyStlctSamples (A : SL(2, ℝ)) (σ β h : ℝ) (f : ℝ → ℂ) (η : ℤ → ℤ → ℝ) (n k : ℤ) : ℝ :=
  stlctMag A σ f ((β / 2) * (n : ℝ)) (h * (k : ℝ)) + η n k

theorem noisyStlctSamples_def (A : SL(2, ℝ)) (σ β h : ℝ) (f : ℝ → ℂ) (η : ℤ → ℤ → ℝ)
    (n k : ℤ) :
    noisyStlctSamples A σ β h f η n k =
      stlctMag A σ f ((β / 2) * (n : ℝ)) (h * (k : ℝ)) + η n k := by rfl

@[simp, grind =]
theorem noisyStlctSamples_apply (A : SL(2, ℝ)) (σ β h : ℝ) (f : ℝ → ℂ) (η : ℤ → ℤ → ℝ)
    (n k : ℤ) :
    noisyStlctSamples A σ β h f η n k =
      stlctMag A σ f ((β / 2) * (n : ℝ)) (h * (k : ℝ)) + η n k := by rfl

/-- Sequence supremum norm `‖c‖_∞ := ⨆ n : ℤ, ‖c n‖` for `c : ℤ → ℂ`. -/
def seqSupNorm (c : ℤ → ℂ) : ℝ :=
  ⨆ n : ℤ, ‖c n‖

theorem seqSupNorm_def (c : ℤ → ℂ) :
    seqSupNorm c = ⨆ n : ℤ, ‖c n‖ := by rfl

theorem norm_le_seqSupNorm {c : ℤ → ℂ} (hc : Memℓp c ⊤) (n : ℤ) :
    ‖c n‖ ≤ seqSupNorm c :=
  le_ciSup (memℓp_infty_iff.mp hc) n

theorem seqSupNorm_nonneg (c : ℤ → ℂ) :
    0 ≤ seqSupNorm c :=
  Real.iSup_nonneg fun n ↦ norm_nonneg (c n)

/-- Induced `ℓ^∞` row-sum matrix norm on `{-N, …, N} × {-H, …, H}`:
`‖B‖_∞ := max_{n ∈ {-N, …, N}} ∑_{k = -H}^H |B_{n,k}|` (Section 5.1, line 1011). -/
def sampleMatrixInfNorm (N H : ℕ) (B : ℤ → ℤ → ℝ) : ℝ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    (fun n ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |B n k|)

theorem sampleMatrixInfNorm_def (N H : ℕ) (B : ℤ → ℤ → ℝ) :
    sampleMatrixInfNorm N H B =
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        (fun n ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |B n k|) := by rfl

theorem sum_abs_le_sampleMatrixInfNorm {N H : ℕ} (B : ℤ → ℤ → ℝ) {n : ℤ}
    (hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |B n k|) ≤ sampleMatrixInfNorm N H B := by
  rw [sampleMatrixInfNorm_def]
  exact Finset.le_sup' (fun m ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |B m k|) hn

theorem sampleMatrixInfNorm_nonneg (N H : ℕ) (B : ℤ → ℤ → ℝ) :
    0 ≤ sampleMatrixInfNorm N H B := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (sum_abs_le_sampleMatrixInfNorm B h0)

@[simp]
theorem sampleMatrixInfNorm_zero (N H : ℕ) :
    sampleMatrixInfNorm N H (fun _ _ ↦ 0) = 0 := by
  rw [sampleMatrixInfNorm_def]
  refine le_antisymm ?_
    ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun m : ℤ ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |(0 : ℝ)|)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ))))
  exact Finset.sup'_le _ _ fun _ _ ↦ by simp

/-! ### Lemma 5.2: Trigonometric Series and Entire Extension of Squared STLCT Magnitudes -/

/-- Trigonometric coefficient `r̆_ℓ^x` of the STLCT magnitude expansion
(Eq. (5.8)). -/
def trigCoeff (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (ℓ : ℤ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * ((β * A 0 0 * x / A 0 1 : ℝ) : ℂ) * (ℓ : ℂ)) *
    ∑' n : ℤ, c n * star (c (n + ℓ)) *
      ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) *
        Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)

theorem trigCoeff_def (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (ℓ : ℤ) :
    trigCoeff A σ β c x ℓ =
      Complex.exp (-Real.pi * Complex.I * ((β * A 0 0 * x / A 0 1 : ℝ) : ℂ) * (ℓ : ℂ)) *
        ∑' n : ℤ, c n * star (c (n + ℓ)) *
          ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem trigCoeff_apply (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (ℓ : ℤ) :
    trigCoeff A σ β c x ℓ =
      Complex.exp (-Real.pi * Complex.I * ((β * A 0 0 * x / A 0 1 : ℝ) : ℂ) * (ℓ : ℂ)) *
        ∑' n : ℤ, c n * star (c (n + ℓ)) *
          ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) := by rfl

/-- Holomorphic trigonometric series `V_x(z) := ∑_{ℓ ∈ ℤ} r̆_ℓ^x exp(π i (β ℓ / b) z)`
(Lemma 5.2, Eq. (A.5)). -/
def trigSeriesComplex (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  ∑' ℓ : ℤ, trigCoeff A σ β c x ℓ *
    Complex.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) * z)

theorem trigSeriesComplex_def (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (z : ℂ) :
    trigSeriesComplex A σ β c x z =
      ∑' ℓ : ℤ, trigCoeff A σ β c x ℓ *
        Complex.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) * z) := by rfl

@[simp, grind =]
theorem trigSeriesComplex_apply (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (z : ℂ) :
    trigSeriesComplex A σ β c x z =
      ∑' ℓ : ℤ, trigCoeff A σ β c x ℓ *
        Complex.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) * z) := by rfl

/-- Explicit complex analytic extension `(π σ² / b) exp(-2 π² σ² (z - a x)² / b²) V_x(z)` of
`t ↦ M_f(x, t)` (Lemma 5.2). -/
def stlctMagComplex (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  ((Real.pi * σ ^ 2 / A 0 1 : ℝ) : ℂ) *
    Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2 : ℝ) : ℂ) *
      (z - ((A 0 0 * x : ℝ) : ℂ)) ^ 2) *
    trigSeriesComplex A σ β c x z

theorem stlctMagComplex_def (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (z : ℂ) :
    stlctMagComplex A σ β c x z =
      ((Real.pi * σ ^ 2 / A 0 1 : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2 : ℝ) : ℂ) *
          (z - ((A 0 0 * x : ℝ) : ℂ)) ^ 2) *
        trigSeriesComplex A σ β c x z := by rfl

@[simp, grind =]
theorem stlctMagComplex_apply (A : SL(2, ℝ)) (σ β : ℝ) (c : ℤ → ℂ) (x : ℝ) (z : ℂ) :
    stlctMagComplex A σ β c x z =
      ((Real.pi * σ ^ 2 / A 0 1 : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2 : ℝ) : ℂ) *
          (z - ((A 0 0 * x : ℝ) : ℂ)) ^ 2) *
        trigSeriesComplex A σ β c x z := by rfl

/-- Gaussian decay bound on `trigCoeff` (Lemma 5.2):
`‖r̆_ℓ^x‖ ≤ ‖c‖_∞² (1 + σ √(2 π) / β) exp(-β² ℓ² / (8 σ²))`. -/
theorem norm_trigCoeff_le (A : SL(2, ℝ)) {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {c : ℤ → ℂ} (hc : Memℓp c ⊤) (x : ℝ) (ℓ : ℤ) :
    ‖trigCoeff A σ β c x ℓ‖ ≤
      seqSupNorm c ^ 2 * (1 + σ * Real.sqrt (2 * Real.pi) / β) *
        Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2)) := by
  rw [trigCoeff_apply, norm_mul]
  have hunit :
      ‖Complex.exp (-Real.pi * Complex.I * ((β * A 0 0 * x / A 0 1 : ℝ) : ℂ) * (ℓ : ℂ))‖ = 1 := by
    have harg : -Real.pi * Complex.I * ((β * A 0 0 * x / A 0 1 : ℝ) : ℂ) * (ℓ : ℂ) =
        ((-Real.pi * (β * A 0 0 * x / A 0 1) * (ℓ : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]
  let rate : ℝ := β ^ 2 / (2 * σ ^ 2)
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  let α : ℝ := (ℓ : ℝ) / 2 - x / β
  obtain ⟨hs_exp, hsum_exp⟩ := summable_and_tsum_exp_neg_mul_add_sq_le hrate α
  have hexp_id (n : ℤ) :
      Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) =
        Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2)) *
          Real.exp (-rate * ((n : ℝ) + α) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp only [rate, α]; push_cast; field_simp [hσ.ne', hβ.ne']; ring
  have hterm_le (n : ℤ) :
      ‖c n * star (c (n + ℓ)) *
          ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)‖ ≤
        (seqSupNorm c ^ 2 * Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2))) *
          Real.exp (-rate * ((n : ℝ) + α) ^ 2) := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)), hexp_id]
    have hcn : ‖c n‖ * ‖c (n + ℓ)‖ ≤ seqSupNorm c ^ 2 := by
      rw [sq]
      exact mul_le_mul (norm_le_seqSupNorm hc n) (norm_le_seqSupNorm hc (n + ℓ))
        (norm_nonneg _) (seqSupNorm_nonneg c)
    calc ‖c n‖ * ‖c (n + ℓ)‖ *
          (Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2)) *
            Real.exp (-rate * ((n : ℝ) + α) ^ 2))
        ≤ seqSupNorm c ^ 2 *
            (Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2)) *
              Real.exp (-rate * ((n : ℝ) + α) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcn (by positivity)
      _ = _ := by ring
  have hs_norm : Summable fun n : ℤ ↦
      ‖c n * star (c (n + ℓ)) *
        ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hs_exp.mul_left _)
  have hsqrt_eq : Real.sqrt (Real.pi / rate) = σ * Real.sqrt (2 * Real.pi) / β := by
    have hdiv : Real.pi / rate = (2 * Real.pi) * (σ / β) ^ 2 := by
      dsimp only [rate]; field_simp [hσ.ne', hβ.ne']
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq (div_pos hσ hβ).le]
    ring
  calc ‖∑' n : ℤ, c n * star (c (n + ℓ)) *
          ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)‖
      ≤ ∑' n : ℤ, (seqSupNorm c ^ 2 * Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2))) *
          Real.exp (-rate * ((n : ℝ) + α) ^ 2) :=
        (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hterm_le (hs_exp.mul_left _))
    _ = (seqSupNorm c ^ 2 * Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2))) *
          ∑' n : ℤ, Real.exp (-rate * ((n : ℝ) + α) ^ 2) := tsum_mul_left
    _ ≤ (seqSupNorm c ^ 2 * Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2))) *
          (1 + Real.sqrt (Real.pi / rate)) :=
        mul_le_mul_of_nonneg_left hsum_exp (by positivity)
    _ = seqSupNorm c ^ 2 * (1 + σ * Real.sqrt (2 * Real.pi) / β) *
          Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2)) := by
        rw [hsqrt_eq]; ring

private lemma fourier_windowedChirp_gaussianShift {A : SL(2, ℝ)} (hb : 0 < A 0 1)
    {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {c : ℤ → ℂ} (hc : Memℓp c ⊤) (x t : ℝ) :
    𝓕 (windowedChirp A (shiftInvariantSeries (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β c)
        (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) x) (t / A 0 1) =
      Complex.exp (-Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (x : ℂ) ^ 2) *
        ((Real.sqrt Real.pi * σ *
          Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((t - A 0 0 * x) / A 0 1) ^ 2) : ℝ) : ℂ) *
        ∑' k : ℤ, c k * ((Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
          Complex.exp (-Real.pi * Complex.I *
            (((x + β * (k : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ)) := by
  have hb' : (A 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  obtain ⟨_, _, hs_pt, _⟩ := summable_and_bound_shiftInvariantSeries_of_memWiener
    (memWienerShiftSpace_gaussianGen hσ) hβ hc
  let γ : ℝ := (t - A 0 0 * x) / A 0 1
  let F : ℤ → ℝ → ℂ := fun k u ↦
    c k * ((gaussianGen σ (u - β * (k : ℝ)) * gaussianGen σ (u - x) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (u : ℂ))
  have hF_norm (k : ℤ) (u : ℝ) :
      ‖F k u‖ ≤ seqSupNorm c * (gaussianGen σ (u - β * (k : ℝ)) * gaussianGen σ (u - x)) := by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by rw [gaussianGen_apply]; positivity)
        (by rw [gaussianGen_apply]; positivity))]
    have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (u : ℂ))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * (γ : ℂ) * (u : ℂ) =
          ((-2 * Real.pi * γ * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    exact mul_le_mul_of_nonneg_right (norm_le_seqSupNorm hc k)
      (mul_nonneg (by rw [gaussianGen_apply]; positivity) (by rw [gaussianGen_apply]; positivity))
  have hprod_eq (k : ℤ) (u : ℝ) :
      gaussianGen σ (u - β * (k : ℝ)) * gaussianGen σ (u - x) =
        Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(1 / σ ^ 2) * (u - (x + β * (k : ℝ)) / 2) ^ 2) := by
    rw [gaussianGen_apply, gaussianGen_apply, ← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [hσ.ne']; ring
  have hF_int (k : ℤ) : Integrable (F k) volume := by
    have hdom : Integrable (fun u : ℝ ↦
        seqSupNorm c * (Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(1 / σ ^ 2) * (u - (x + β * (k : ℝ)) / 2) ^ 2))) volume :=
      (((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / σ ^ 2)).comp_sub_right
        ((x + β * (k : ℝ)) / 2)).const_mul _).const_mul _
    have hcont : Continuous (F k) := by
      dsimp only [F]
      have h1 : Continuous (fun u : ℝ ↦ gaussianGen σ (u - β * (k : ℝ))) :=
        (continuous_gaussianGen σ).comp (continuous_id.sub continuous_const)
      have h2 : Continuous (fun u : ℝ ↦ gaussianGen σ (u - x)) :=
        (continuous_gaussianGen σ).comp (continuous_id.sub continuous_const)
      exact (continuous_const.mul (Complex.continuous_ofReal.comp (h1.mul h2))).mul (by fun_prop)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [← hprod_eq k u]
    exact hF_norm k u
  have hsum_L1 : Summable fun k : ℤ ↦ ∫ u : ℝ, ‖F k u‖ := by
    let rate : ℝ := β ^ 2 / (4 * σ ^ 2)
    obtain ⟨hs_g, _⟩ := summable_and_tsum_exp_neg_mul_add_sq_le (c := rate)
      (by dsimp only [rate]; positivity) (-x / β)
    have hdom_sum : Summable fun k : ℤ ↦
        seqSupNorm c * Real.sqrt Real.pi * σ *
          Real.exp (-rate * ((k : ℝ) + (-x / β)) ^ 2) :=
      hs_g.mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hdom_sum
    have hint_dom : Integrable (fun u : ℝ ↦
        seqSupNorm c * (Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(1 / σ ^ 2) * (u - (x + β * (k : ℝ)) / 2) ^ 2))) volume :=
      (((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / σ ^ 2)).comp_sub_right
        ((x + β * (k : ℝ)) / 2)).const_mul _).const_mul _
    calc (∫ u : ℝ, ‖F k u‖)
        ≤ ∫ u : ℝ, seqSupNorm c * (Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-(1 / σ ^ 2) * (u - (x + β * (k : ℝ)) / 2) ^ 2)) :=
          integral_mono (hF_int k).norm hint_dom fun u ↦ by rw [← hprod_eq]; exact hF_norm k u
      _ = seqSupNorm c * Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) *
            ∫ u : ℝ, Real.exp (-(1 / σ ^ 2) * (u - (x + β * (k : ℝ)) / 2) ^ 2) := by
          rw [integral_const_mul, integral_const_mul, mul_assoc]
      _ = seqSupNorm c * Real.sqrt Real.pi * σ *
            Real.exp (-rate * ((k : ℝ) + (-x / β)) ^ 2) := by
          rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / σ ^ 2) * u ^ 2)),
            integral_gaussian (1 / σ ^ 2),
            show Real.pi / (1 / σ ^ 2) = Real.pi * σ ^ 2 by field_simp [hσ.ne'],
            Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le]
          have hex : -(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2) =
              -rate * ((k : ℝ) + (-x / β)) ^ 2 := by
            dsimp only [rate]; field_simp [hσ.ne', hβ.ne']; ring
          rw [hex]; ring
  have hlint_ne_top : (∑' k : ℤ, ∫⁻ u : ℝ, ‖F k u‖ₑ ∂volume) ≠ ⊤ := by
    have heq : (∑' k : ℤ, ∫⁻ u : ℝ, ‖F k u‖ₑ ∂volume) =
        ENNReal.ofReal (∑' k : ℤ, ∫ u : ℝ, ‖F k u‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_L1]
      refine tsum_congr fun k ↦ ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int k).norm (Eventually.of_forall fun _ ↦
        norm_nonneg _)]
      exact lintegral_congr fun _ ↦ (ofReal_norm _).symm
    rw [heq]; exact ENNReal.ofReal_ne_top
  have hpointwise :
      𝓕 (windowedChirp A (shiftInvariantSeries (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β c)
          (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) x) (t / A 0 1) =
        Complex.exp (-Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (x : ℂ) ^ 2) *
          ∫ u : ℝ, ∑' k : ℤ, F k u := by
    rw [Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [F]
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, windowedChirp_apply,
      shiftInvariantSeries_apply, chirpMod_apply]
    simp only [Complex.star_def, map_mul, map_pow, map_div₀, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_conj]
    have hch :
        Complex.exp (↑(-2 * Real.pi * (t / A 0 1 * u)) * Complex.I) *
          Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(u - x) ^ 2) *
          Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑u ^ 2) =
        Complex.exp (-Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (x : ℂ) ^ 2) *
          Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [γ]; push_cast; field_simp [hb']; ring
    calc Complex.exp (↑(-2 * Real.pi * (t / A 0 1 * u)) * Complex.I) *
          ((∑' k : ℤ, c k * (gaussianGen σ (u - β * (k : ℝ)) : ℂ)) *
            (Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(u - x) ^ 2) *
              (gaussianGen σ (u - x) : ℂ)) *
            Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑u ^ 2))
        = (Complex.exp (↑(-2 * Real.pi * (t / A 0 1 * u)) * Complex.I) *
            Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(u - x) ^ 2) *
            Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑u ^ 2) *
            (gaussianGen σ (u - x) : ℂ)) *
            ∑' k : ℤ, c k * (gaussianGen σ (u - β * (k : ℝ)) : ℂ) := by ring
      _ = ∑' k : ℤ,
            (Complex.exp (↑(-2 * Real.pi * (t / A 0 1 * u)) * Complex.I) *
              Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(u - x) ^ 2) *
              Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑u ^ 2) *
              (gaussianGen σ (u - x) : ℂ)) *
            (c k * (gaussianGen σ (u - β * (k : ℝ)) : ℂ)) := tsum_mul_left.symm
      _ = ∑' k : ℤ,
            Complex.exp (-Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (x : ℂ) ^ 2) *
              (c k * ((gaussianGen σ (u - β * (k : ℝ)) * gaussianGen σ (u - x) : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (u : ℂ))) := by
          refine tsum_congr fun k ↦ ?_
          have hgmul : (gaussianGen σ (u - x) : ℂ) * (gaussianGen σ (u - β * (k : ℝ)) : ℂ) =
              ((gaussianGen σ (u - β * (k : ℝ)) * gaussianGen σ (u - x) : ℝ) : ℂ) := by
            push_cast; ring
          calc (Complex.exp (↑(-2 * Real.pi * (t / A 0 1 * u)) * Complex.I) *
                Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(u - x) ^ 2) *
                Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑u ^ 2) *
                (gaussianGen σ (u - x) : ℂ)) *
              (c k * (gaussianGen σ (u - β * (k : ℝ)) : ℂ))
              = (Complex.exp (↑(-2 * Real.pi * (t / A 0 1 * u)) * Complex.I) *
                  Complex.exp (-Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑(u - x) ^ 2) *
                  Complex.exp (Complex.I * ↑π * (↑(A 0 0) / ↑(A 0 1)) * ↑u ^ 2)) *
                  c k * ((gaussianGen σ (u - x) : ℂ) *
                    (gaussianGen σ (u - β * (k : ℝ)) : ℂ)) := by ring
            _ = _ := by rw [hch, hgmul]; ring
      _ = Complex.exp (-Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (x : ℂ) ^ 2) *
            ∑' k : ℤ, F k u := tsum_mul_left
  rw [hpointwise, integral_tsum (fun k ↦ (hF_int k).aestronglyMeasurable) hlint_ne_top]
  have hterm_eval (k : ℤ) :
      (∫ u : ℝ, F k u) =
        ((Real.sqrt Real.pi * σ * Real.exp (-Real.pi ^ 2 * σ ^ 2 * γ ^ 2) : ℝ) : ℂ) *
          (c k * ((Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-Real.pi * Complex.I *
              (((x + β * (k : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ))) := by
    have hshift_eq :
        (∫ u : ℝ, F k u) =
          c k * Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) *
            𝓕 (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) (β * (k : ℝ) - x)) γ := by
      rw [Real.fourier_eq', ← integral_add_right_eq_self (F k) x, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      dsimp only [F]
      rw [add_sub_cancel_right, tensorProd_apply, Complex.star_def, Complex.conj_ofReal,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hsub : s + x - β * (k : ℝ) = s - (β * (k : ℝ) - x) := by ring
      have hexp :
          Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * ((s + x : ℝ) : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) *
              Complex.exp (↑(-2 * Real.pi * (γ * s)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsub, hexp]; push_cast; ring
    rw [hshift_eq, fourier_tensorGaussian hσ (β * (k : ℝ) - x) γ]
    have hsq : -(β * (k : ℝ) - x) ^ 2 / (4 * σ ^ 2) = -(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2) := by
      ring
    have hexp_comb :
        Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) *
          Complex.exp (-(Real.pi * γ * (β * (k : ℝ) - x) : ℝ) * Complex.I) =
        Complex.exp (-Real.pi * Complex.I *
          (((x + β * (k : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [γ]; push_cast; ring
    rw [hsq]
    calc c k * Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) *
          (((Real.sqrt Real.pi * σ * Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) *
              Real.exp (-Real.pi ^ 2 * σ ^ 2 * γ ^ 2) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi * γ * (β * (k : ℝ) - x) : ℝ) * Complex.I))
        = ((Real.sqrt Real.pi * σ * Real.exp (-Real.pi ^ 2 * σ ^ 2 * γ ^ 2) : ℝ) : ℂ) *
            (c k * ((Real.exp (-(x - β * (k : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
              (Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) *
                Complex.exp (-(Real.pi * γ * (β * (k : ℝ) - x) : ℝ) * Complex.I))) := by
          push_cast; ring
      _ = _ := by rw [hexp_comb]
  simp_rw [hterm_eval]
  rw [tsum_mul_left, ← mul_assoc]

/-- Real-axis agreement `(M_f(x, t) : ℂ) = stlctMagComplex A σ β c x t` (Lemma 5.2). -/
theorem stlctMag_eq_stlctMagComplex {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {c : ℤ → ℂ} (hc : Memℓp c ⊤) (x t : ℝ) :
    (stlctMag A σ (shiftInvariantSeries (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) β c) x t : ℂ) =
      stlctMagComplex A σ β c x (t : ℂ) := by
  have hb' : (A 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [stlctMag_apply, norm_stlct_sq_eq hb, fourier_windowedChirp_gaussianShift hb hσ hβ hc x t,
    norm_mul, norm_mul, mul_pow, mul_pow]
  have hunit :
      ‖Complex.exp (-Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (x : ℂ) ^ 2)‖ = 1 := by
    have harg : -Complex.I * Real.pi * ((A 0 0 : ℂ) / (A 0 1 : ℂ)) * (x : ℂ) ^ 2 =
        ((-Real.pi * (A 0 0 / A 0 1) * x ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hpre_nn :
      0 ≤ Real.sqrt Real.pi * σ * Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((t - A 0 0 * x) / A 0 1) ^ 2) :=
    by positivity
  rw [hunit, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg hpre_nn]
  let g : ℤ → ℂ := fun n ↦
    c n * ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
      Complex.exp (-Real.pi * Complex.I *
        (((x + β * (n : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ))
  have hg_norm : Summable fun n : ℤ ↦ ‖g n‖ := by
    let rate : ℝ := β ^ 2 / (4 * σ ^ 2)
    obtain ⟨hs_g, _⟩ := summable_and_tsum_exp_neg_mul_add_sq_le (c := rate)
      (by dsimp only [rate]; positivity) (-x / β)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hs_g.mul_left (seqSupNorm c))
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp :
        ‖Complex.exp (-Real.pi * Complex.I *
          (((x + β * (n : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ))‖ = 1 := by
      have harg : -Real.pi * Complex.I *
          (((x + β * (n : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ) =
          ((-Real.pi * ((x + β * (n : ℝ)) * (t - A 0 0 * x) / A 0 1) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hex : -(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2) = -rate * ((n : ℝ) + (-x / β)) ^ 2 := by
      dsimp only [rate]; field_simp [hσ.ne', hβ.ne']; ring
    rw [hexp, mul_one, hex]
    exact mul_le_mul_of_nonneg_right (norm_le_seqSupNorm hc n) (Real.exp_nonneg _)
  have hg_sum : Summable g := hg_norm.of_norm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - p.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  have hprod_sum : Summable (Function.uncurry fun n ℓ : ℤ ↦ g n * star (g (n + ℓ))) := by
    have hmul_norm : Summable (fun p : ℤ × ℤ ↦ ‖g p.1‖ * ‖g p.2‖) :=
      Summable.mul_of_nonneg hg_norm hg_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hpull : Summable (fun p : ℤ × ℤ ↦ ‖g p.1‖ * ‖g (p.1 + p.2)‖) :=
      e.summable_iff.mpr hmul_norm
    exact Summable.of_norm (hpull.congr fun p ↦
      ((norm_mul (g p.1) (star (g (p.1 + p.2)))).trans (by rw [norm_star])).symm)
  have hsq_sum :
      ((‖∑' n : ℤ, g n‖ ^ 2 : ℝ) : ℂ) = trigSeriesComplex A σ β c x (t : ℂ) := by
    have hconj : ((‖∑' n : ℤ, g n‖ ^ 2 : ℝ) : ℂ) = (∑' n : ℤ, g n) * star (∑' k : ℤ, g k) := by
      rw [Complex.star_def, mul_comm, Complex.conj_mul']; norm_cast
    have hstar_tsum : star (∑' k : ℤ, g k) = ∑' k : ℤ, (starRingEnd ℂ) (g k) := by
      simpa [Complex.star_def] using (Complex.conjCLE.map_tsum :
        Complex.conjCLE (∑' k : ℤ, g k) = ∑' k : ℤ, Complex.conjCLE (g k))
    rw [hconj, hstar_tsum]
    have hstep1 :
        (∑' n : ℤ, g n) * (∑' k : ℤ, (starRingEnd ℂ) (g k)) =
          ∑' n : ℤ, ∑' ℓ : ℤ, g n * star (g (n + ℓ)) := by
      rw [← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rw [← tsum_mul_left, ← (Equiv.addLeft n).tsum_eq]
      refine tsum_congr fun ℓ ↦ ?_
      rw [Equiv.coe_addLeft, Complex.star_def]
    rw [hstep1, ← Summable.tsum_comm' hprod_sum
      (fun n ↦ (hg_sum.star.comp_injective (add_right_injective n)).mul_left (g n))
      (fun ℓ ↦ by
        refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (hg_norm.mul_right (seqSupNorm c))
        rw [norm_mul, norm_star]
        have hg_le : ‖g (n + ℓ)‖ ≤ seqSupNorm c := by
          dsimp only [g]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hex1 :
              ‖Complex.exp (-Real.pi * Complex.I *
                (((x + β * ((n + ℓ : ℤ) : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ))‖ = 1 := by
            have harg : -Real.pi * Complex.I *
                (((x + β * ((n + ℓ : ℤ) : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ) =
                ((-Real.pi * ((x + β * ((n + ℓ : ℤ) : ℝ)) * (t - A 0 0 * x) / A 0 1) : ℝ) : ℂ) *
                  Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          have hex2 : Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          rw [hex1, mul_one]
          exact (mul_le_of_le_one_right (norm_nonneg _) hex2).trans (norm_le_seqSupNorm hc _)
        exact mul_le_mul_of_nonneg_left hg_le (norm_nonneg _)),
      trigSeriesComplex_apply]
    refine tsum_congr fun ℓ ↦ ?_
    rw [trigCoeff_apply, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [g]
    let e₁ : ℂ := Complex.exp (-Real.pi * Complex.I *
      (((x + β * (n : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ))
    let e₂ : ℂ := Complex.exp (Real.pi * Complex.I *
      (((x + β * ((n + ℓ : ℤ) : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ))
    have hstar_e2 :
        star (Complex.exp (-Real.pi * Complex.I *
          (((x + β * ((n + ℓ : ℤ) : ℝ)) * (t - A 0 0 * x) / A 0 1 : ℝ) : ℂ))) = e₂ := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hexp_id :
        e₁ * e₂ =
          Complex.exp (-Real.pi * Complex.I * ((β * A 0 0 * x / A 0 1 : ℝ) : ℂ) * (ℓ : ℂ)) *
            Complex.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) * (t : ℂ)) := by
      dsimp only [e₁, e₂]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hb']; ring
    have hstar_re :
        star (((Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)) =
          ((Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [star_mul, star_mul, hstar_e2, hstar_re]
    have hreal_mul :
        ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) =
        ((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) :=
      Complex.ofReal_mul _ _
    refine Eq.trans (b := (c n * star (c (n + ℓ)) *
        (((Real.exp (-(x - β * (n : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(x - β * ((n + ℓ : ℤ) : ℝ)) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ))) *
        (e₁ * e₂)) (by dsimp only [e₁, e₂]; ring) (by rw [hexp_id, hreal_mul]; ring)
  have hpre_eq :
      (((A 0 1)⁻¹ * (Real.sqrt Real.pi * σ *
          Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((t - A 0 0 * x) / A 0 1) ^ 2)) ^ 2 : ℝ) : ℂ) =
        ((Real.pi * σ ^ 2 / A 0 1 : ℝ) : ℂ) *
          Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2 : ℝ) : ℂ) *
            ((t : ℂ) - ((A 0 0 * x : ℝ) : ℂ)) ^ 2) := by
    have hreal :
        (A 0 1)⁻¹ * (Real.sqrt Real.pi * σ *
            Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((t - A 0 0 * x) / A 0 1) ^ 2)) ^ 2 =
          (Real.pi * σ ^ 2 / A 0 1) *
            Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
      have hex : (2 : ℕ) * (-Real.pi ^ 2 * σ ^ 2 * ((t - A 0 0 * x) / A 0 1) ^ 2) =
          -(2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2) * (t - A 0 0 * x) ^ 2 := by
        push_cast; field_simp [hb.ne']
      rw [hex]; field_simp [hb.ne']
    rw [hreal, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [← mul_assoc]
  change (((A 0 1)⁻¹ * (Real.sqrt Real.pi * σ *
      Real.exp (-Real.pi ^ 2 * σ ^ 2 * ((t - A 0 0 * x) / A 0 1) ^ 2)) ^ 2 *
      ‖∑' n : ℤ, g n‖ ^ 2 : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, hpre_eq, hsq_sum, stlctMagComplex_apply]

/-- Holomorphicity of `trigSeriesComplex A σ β c x` on `ℂ` (Lemma 5.2). -/
theorem differentiable_trigSeriesComplex {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {c : ℤ → ℂ} (hc : Memℓp c ⊤) (x : ℝ) :
    Differentiable ℂ (trigSeriesComplex A σ β c x) := by
  intro z
  let R : ℝ := |z.im| + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let U : Set ℂ := {w : ℂ | |w.im| < R}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hzU : z ∈ U := by change |z.im| < |z.im| + 1; linarith
  let K₀ : ℝ := seqSupNorm c ^ 2 * (1 + σ * Real.sqrt (2 * Real.pi) / β)
  let α : ℝ := 4 * Real.pi * σ ^ 2 * R / (A 0 1 * β)
  let rate : ℝ := β ^ 2 / (8 * σ ^ 2)
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  let u : ℤ → ℝ := fun ℓ ↦
    K₀ * Real.exp (rate * α ^ 2) *
      (Real.exp (-rate * ((ℓ : ℝ) - α) ^ 2) + Real.exp (-rate * ((ℓ : ℝ) + α) ^ 2))
  have hu : Summable u := by
    obtain ⟨hs1, _⟩ := summable_and_tsum_exp_neg_mul_add_sq_le hrate (-α)
    obtain ⟨hs2, _⟩ := summable_and_tsum_exp_neg_mul_add_sq_le hrate α
    have hs1' : Summable (fun ℓ : ℤ ↦ Real.exp (-rate * ((ℓ : ℝ) - α) ^ 2)) :=
      hs1.congr fun ℓ ↦ by rw [sub_eq_add_neg]
    exact (hs1'.add hs2).mul_left _
  have hdiff_on : DifferentiableOn ℂ (trigSeriesComplex A σ β c x) U := by
    have hfn : trigSeriesComplex A σ β c x = fun w : ℂ ↦
        ∑' ℓ : ℤ, trigCoeff A σ β c x ℓ *
          Complex.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) * w) :=
      funext fun w ↦ trigSeriesComplex_apply A σ β c x w
    rw [hfn]
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun ℓ ↦ (differentiable_const _).mul
        (Complex.differentiable_exp.comp
          (differentiable_id.const_mul _)) |>.differentiableOn)
      hU fun ℓ w hw ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) * w).re ≤
        (Real.pi * β / A 0 1) * R * |(ℓ : ℝ)| := by
      have him_lt : |w.im| ≤ R := le_of_lt hw
      have hre_eq : (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) * w).re =
          -(Real.pi * β / A 0 1) * (ℓ : ℝ) * w.im := by
        simp only [mul_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im]
        ring
      rw [hre_eq]
      calc -(Real.pi * β / A 0 1) * (ℓ : ℝ) * w.im
          ≤ |-(Real.pi * β / A 0 1) * (ℓ : ℝ) * w.im| := le_abs_self _
        _ = (Real.pi * β / A 0 1) * |(ℓ : ℝ)| * |w.im| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
        _ ≤ (Real.pi * β / A 0 1) * |(ℓ : ℝ)| * R :=
            mul_le_mul_of_nonneg_left him_lt (by positivity)
        _ = (Real.pi * β / A 0 1) * R * |(ℓ : ℝ)| := by ring
    have hcoeff := norm_trigCoeff_le A hσ hβ hc x ℓ
    have hexp_le :
        Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2)) *
            Real.exp ((Real.pi * β / A 0 1) * R * |(ℓ : ℝ)|) ≤
          Real.exp (rate * α ^ 2) *
            (Real.exp (-rate * ((ℓ : ℝ) - α) ^ 2) + Real.exp (-rate * ((ℓ : ℝ) + α) ^ 2)) := by
      have hrate_α : 2 * rate * α = (Real.pi * β / A 0 1) * R := by
        dsimp only [rate, α]; field_simp [hσ.ne', hβ.ne', hb.ne']; ring
      rcases le_total 0 (ℓ : ℝ) with hℓ | hℓ
      · rw [abs_of_nonneg hℓ, ← Real.exp_add]
        have hid : -β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2) + (Real.pi * β / A 0 1) * R * (ℓ : ℝ) =
            rate * α ^ 2 + (-rate * ((ℓ : ℝ) - α) ^ 2) := by
          rw [← hrate_α]; dsimp only [rate]; field_simp [hσ.ne']; ring
        rw [hid, Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg _)
      · rw [abs_of_nonpos hℓ, ← Real.exp_add]
        have hid : -β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2) + (Real.pi * β / A 0 1) * R * -(ℓ : ℝ) =
            rate * α ^ 2 + (-rate * ((ℓ : ℝ) + α) ^ 2) := by
          rw [← hrate_α]; dsimp only [rate]; field_simp [hσ.ne']; ring
        rw [hid, Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.exp_nonneg _)) (Real.exp_nonneg _)
    calc ‖trigCoeff A σ β c x ℓ‖ *
          Real.exp (Real.pi * Complex.I * ((β * (ℓ : ℝ) / A 0 1 : ℝ) : ℂ) * w).re
        ≤ (K₀ * Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2))) *
            Real.exp ((Real.pi * β / A 0 1) * R * |(ℓ : ℝ)|) :=
          mul_le_mul hcoeff (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (by positivity)
      _ = K₀ * (Real.exp (-β ^ 2 * (ℓ : ℝ) ^ 2 / (8 * σ ^ 2)) *
            Real.exp ((Real.pi * β / A 0 1) * R * |(ℓ : ℝ)|)) := by ring
      _ ≤ K₀ * (Real.exp (rate * α ^ 2) *
            (Real.exp (-rate * ((ℓ : ℝ) - α) ^ 2) +
              Real.exp (-rate * ((ℓ : ℝ) + α) ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp_le (by dsimp only [K₀]; positivity)
      _ = u ℓ := by dsimp only [u]; ring
  exact hdiff_on.differentiableAt (hU.mem_nhds hzU)

/-- Holomorphicity of `stlctMagComplex A σ β c x` on `ℂ` (Lemma 5.2). -/
theorem differentiable_stlctMagComplex {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {c : ℤ → ℂ} (hc : Memℓp c ⊤) (x : ℝ) :
    Differentiable ℂ (stlctMagComplex A σ β c x) := by
  have hfn : stlctMagComplex A σ β c x = fun z : ℂ ↦
      ((Real.pi * σ ^ 2 / A 0 1 : ℝ) : ℂ) *
        Complex.exp (-((2 * Real.pi ^ 2 * σ ^ 2 / (A 0 1) ^ 2 : ℝ) : ℂ) *
          (z - ((A 0 0 * x : ℝ) : ℂ)) ^ 2) *
        trigSeriesComplex A σ β c x z :=
    funext fun z ↦ stlctMagComplex_apply A σ β c x z
  rw [hfn]
  refine ((differentiable_const _).mul ?_).mul (differentiable_trigSeriesComplex hb hσ hβ hc x)
  exact Complex.differentiable_exp.comp
    ((differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow 2))

/-- **Entire Extension of STLCT Magnitudes (Lemma 5.2)**:
for every `f ∈ V_β^∞(φ)` and `x ∈ ℝ`, `t ↦ M_f(x, t)` extends to an entire function on `ℂ`. -/
theorem entire_extension_stlctMag {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (x : ℝ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F (t : ℂ) = (stlctMag A σ f x t : ℂ) := by
  rw [memShiftInvariantInfty_iff, memGenShiftInvariantInfty_iff] at hf
  obtain ⟨c, hc, _, rfl⟩ := hf
  exact ⟨stlctMagComplex A σ β c x, differentiable_stlctMagComplex hb hσ hβ hc x,
    fun t ↦ (stlctMag_eq_stlctMagComplex hb hσ hβ hc x t).symm⟩

/-! ### Lemma 5.3: Exponential Convergence of the Trapezoidal Rule on Strips -/

/-- Horizontal strip `U_ζ := {z ∈ ℂ | |Im z| < ζ}` (Lemma 5.3). -/
def stripU (ζ : ℝ) : Set ℂ :=
  {z : ℂ | |z.im| < ζ}

theorem stripU_def (ζ : ℝ) :
    stripU ζ = {z : ℂ | |z.im| < ζ} := by rfl

/-- Uniform `L¹(ℝ)` strip norm `M(W) := sup_{|y| < ζ} ∫_ℝ ‖W(t + i y)‖ₑ dt` in `ℝ≥0∞`
(Lemma 5.3). -/
def stripL1Sup (ζ : ℝ) (W : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ y : Set.Ioo (-ζ) ζ, ∫⁻ t : ℝ, ‖W ((t : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖ₑ ∂volume

theorem stripL1Sup_def (ζ : ℝ) (W : ℂ → ℂ) :
    stripL1Sup ζ W =
      ⨆ y : Set.Ioo (-ζ) ζ, ∫⁻ t : ℝ, ‖W ((t : ℂ) + ((y : ℝ) : ℂ) * Complex.I)‖ₑ ∂volume := by rfl

/-- Truncated trapezoidal rule `I_h^H(W) := h ∑_{k = -H}^H W(h k)` (Section 5.2). -/
def trapezoidalTrunc (h : ℝ) (H : ℕ) (W : ℝ → ℂ) : ℂ :=
  (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), W (h * (k : ℝ))

theorem trapezoidalTrunc_def (h : ℝ) (H : ℕ) (W : ℝ → ℂ) :
    trapezoidalTrunc h H W =
      (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), W (h * (k : ℝ)) := by rfl

@[simp, grind =]
theorem trapezoidalTrunc_apply (h : ℝ) (H : ℕ) (W : ℝ → ℂ) :
    trapezoidalTrunc h H W =
      (h : ℂ) * ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), W (h * (k : ℝ)) := by rfl

/-- Bi-infinite trapezoidal rule `I_h^∞(W) := h ∑_{k ∈ ℤ} W(h k)` (Section 5.2). -/
def trapezoidalInf (h : ℝ) (W : ℝ → ℂ) : ℂ :=
  (h : ℂ) * ∑' k : ℤ, W (h * (k : ℝ))

theorem trapezoidalInf_def (h : ℝ) (W : ℝ → ℂ) :
    trapezoidalInf h W = (h : ℂ) * ∑' k : ℤ, W (h * (k : ℝ)) := by rfl

@[simp, grind =]
theorem trapezoidalInf_apply (h : ℝ) (W : ℝ → ℂ) :
    trapezoidalInf h W = (h : ℂ) * ∑' k : ℤ, W (h * (k : ℝ)) := by rfl

/-- **Trefethen–Weideman Strip Trapezoidal Rule Bound (Lemma 5.3)**:
if `W : ℂ → ℂ` is holomorphic on `U_ζ = {z | |Im z| < ζ}`, `W(z) → 0` uniformly as `|Re z| → ∞`
in `U_ζ` (or on every closed substrip), and `stripL1Sup ζ W < ⊤`, then for every `h > 0`, the
trapezoidal series `k ↦ W(h k)` is summable and
`‖I_h^∞(W) - ∫_ℝ W(t) dt‖ ≤ 2 (stripL1Sup ζ W).toReal / (exp(2 π ζ / h) - 1)`. -/
theorem trapezoidal_rule_strip_error {ζ h : ℝ} (hζ : 0 < ζ) (hh : 0 < h) {W : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ W (stripU ζ))
    (hdecay : ∀ ε > 0, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → ∀ y ∈ Set.Ioo (-ζ) ζ,
      ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε)
    (hM : stripL1Sup ζ W < ⊤) :
    Summable (fun k : ℤ ↦ W (((h * (k : ℝ) : ℝ) : ℂ))) ∧
      ‖trapezoidalInf h (fun t : ℝ ↦ W (t : ℂ)) - ∫ t : ℝ, W (t : ℂ)‖ ≤
        2 * (stripL1Sup ζ W).toReal / (Real.exp (2 * Real.pi * ζ / h) - 1) := by
  let M : ℝ := (stripL1Sup ζ W).toReal
  have hint : ∀ y ∈ Set.Ioo (-ζ) ζ, Integrable (fun t : ℝ ↦ W ((t : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y hy
    have hcont : Continuous (fun t : ℝ ↦ W ((t : ℂ) + (y : ℂ) * Complex.I)) :=
      hdiff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        simp [stripU_def, abs_lt.mpr hy]
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    exact (le_iSup (fun b : Set.Ioo (-ζ) ζ ↦
      ∫⁻ t : ℝ, ‖W ((t : ℂ) + ((b : ℝ) : ℂ) * Complex.I)‖ₑ ∂volume) ⟨y, hy⟩).trans_lt hM
  have hL1 : ∀ y ∈ Set.Ioo (-ζ) ζ,
      (∫ t : ℝ, ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖) ≤ M := by
    intro y hy
    have hle : (∫⁻ t : ℝ, ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖ₑ ∂volume) ≤ stripL1Sup ζ W :=
      le_iSup (fun b : Set.Ioo (-ζ) ζ ↦
        ∫⁻ t : ℝ, ‖W ((t : ℂ) + ((b : ℝ) : ℂ) * Complex.I)‖ₑ ∂volume) ⟨y, hy⟩
    have heq : (∫ t : ℝ, ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖) =
        (∫⁻ t : ℝ, ‖W ((t : ℂ) + (y : ℂ) * Complex.I)‖ₑ ∂volume).toReal :=
      integral_norm_eq_lintegral_eNorm (hint y hy).aestronglyMeasurable
    rw [heq]
    exact ENNReal.toReal_mono hM.ne hle
  have hdecay_sub : ∀ b₀ ∈ Set.Ioo 0 ζ, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖W ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤ ε := by
    intro b₀ hb₀ ε hε
    obtain ⟨R, hR⟩ := hdecay ε hε
    exact ⟨R, fun t ht b hb ↦ hR t ht b ⟨by linarith [hb.1, hb₀.2], by linarith [hb.2, hb₀.2]⟩⟩
  have hsum := Approximation.summable_int_of_strip hζ hh hdiff hint hL1
  have hsum' : Summable (fun k : ℤ ↦ W (((h * (k : ℝ) : ℝ) : ℂ))) :=
    hsum.congr fun k ↦ by rw [mul_comm]
  refine ⟨hsum', ?_⟩
  have herr := Approximation.tsum_sub_integral_le_of_strip hζ hh hdiff hint hL1 hdecay_sub
  have htrap_eq : trapezoidalInf h (fun t : ℝ ↦ W (t : ℂ)) =
      (h : ℂ) * ∑' k : ℤ, W ((((k : ℝ) * h : ℝ) : ℂ)) := by
    rw [trapezoidalInf_apply]; congr 1; refine tsum_congr fun k ↦ by rw [mul_comm]
  rwa [← htrap_eq] at herr


end Papers.arxiv_2605_07842

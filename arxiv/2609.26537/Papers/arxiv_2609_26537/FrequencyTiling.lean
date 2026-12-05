module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Venturotti, Georgios Exarchakis,
   "Notes on Fourier-Bessel wavelets", arXiv:2609.26537 (v1), https://arxiv.org/abs/2609.26537.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26537.Background
public import Papers.arxiv_2609_26537.DiskHarmonics
public import Papers.arxiv_2609_26537.Wavelets
public import Papers.arxiv_2609_26537.Normalisation
public import Papers.arxiv_2609_26537.FourierRepresentation

import PaperLib.Analysis.Fourier.HankelTransform
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Frequency Tiling, Frame Condition, and Eigenvalue Spacing

Formalization of Section 6 (Frequency Tiling and Eigenvalue Spacing) of Venturotti and Exarchakis,
*"Notes on Fourier-Bessel wavelets"* (`arXiv:2609.26537v1`), under standard Lean axioms.

## Main declarations

* **Consecutive eigenvalue spacing and linear asymptotic slope**:
  - `eigenvalueSpacing`, `eigenvalueSpacing_def`, `eigenvalueSpacing_neg_order`,
    `eigenvalueSpacing_pos`, `tendsto_eigenvalueSpacing_atTop`,
    `tendsto_neumannEigenvalue_div_nat`.
  - `mcmahonSecondOrder`, `mcmahonSecondOrder_def`, `mcmahonBeta_natAbs_pos`,
    `tendsto_mcmahonSecondOrder_sub_mcmahonBeta`,
    `tendsto_neumannEigenvalue_sub_mcmahonSecondOrder`.
* **Filter-bank frame condition, 2D Plancherel, and energy conservation**:
  - `filterBankEnergy`, `filterBankEnergy_def`, `filterBankEnergy_nonneg`, `IsFilterBankFrame`,
    `isFilterBankFrame_def`, `IsTightFilterBankFrame`, `isTightFilterBankFrame_def`,
    `IsTightFilterBankFrame.isFilterBankFrame`, `IsTightFilterBankFrame.frame_bounds_ratio_one`.
  - `finiteFilterBankEnergy`, `finiteFilterBankEnergy_def`, `finiteFilterBankEnergy_nonneg`,
    `IsFiniteFilterBankFrame`, `IsPassbandFilterBankFrame`, `isPassbandFilterBankFrame_univ_iff`,
    `isFiniteFilterBankFrame_iff_isFilterBankFrame`.
  - `memLp_fourierTransform2D`, `plancherel_2d`, `tightFilterBankFrame_energy_conservation`,
    `tightFilterBankFrame_subband_energy_eq`, `filterBankFrame_subband_energy_bounds`,
    `exists_isTightFilterBankFrame`.
* **Pyramidal Fourier–Bessel filter bank and passband frequency coverage**:
  - `pyramidalFilterIndices`, `pyramidalFilterIndices_def`, `mem_pyramidalFilterIndices`,
    `card_pyramidalFilterIndices`, `card_pyramidalFilterIndices_eq`,
    `card_pyramidalFilterIndices_benchmark`.
  - `fbLowPassFilter`, `fbWaveletFilter`, `fbL2WaveletFilter`, `fbPeakWaveletFilter`,
    `integrable_fbLowPassFilter`, `integrable_fbWaveletFilter`, `memLp_two_fbWaveletFilter`,
    `finiteFilterBankEnergy_fbWaveletFilter_polar`,
    `finiteFilterBankEnergy_fbWaveletFilter_angle_indep`,
    `isPassbandFilterBankFrame_fbWaveletFilter`,
    `isPassbandFilterBankFrame_pyramidal_benchmark`,
    `tendsto_finiteFilterBankEnergy_fbWaveletFilter_atTop`,
    `not_isFiniteFilterBankFrame_fbWaveletFilter`.

## Source correspondence

* `fourer-bessel-wavelets.tex` (Section 6):
  - Two-term McMahon approximation (lines 1482–1488): `mcmahonSecondOrder`,
    `mcmahonSecondOrder_def`, `mcmahonBeta_natAbs_pos`,
    `tendsto_mcmahonSecondOrder_sub_mcmahonBeta`,
    `tendsto_neumannEigenvalue_sub_mcmahonSecondOrder`.
  - `\label{eq:eigenvalue-spacing}` and `\label{tab:eigen_spacing}` (lines 1490–1553):
    `eigenvalueSpacing`, `eigenvalueSpacing_pos`, `tendsto_eigenvalueSpacing_atTop`,
    `tendsto_neumannEigenvalue_div_nat`.
  - `\label{def:frame}` (lines 1500–1508): `filterBankEnergy`, `IsFilterBankFrame`,
    `IsTightFilterBankFrame`, `finiteFilterBankEnergy`, `IsFiniteFilterBankFrame`,
    `IsPassbandFilterBankFrame`, `plancherel_2d`, `tightFilterBankFrame_energy_conservation`,
    `tightFilterBankFrame_subband_energy_eq`, `filterBankFrame_subband_energy_bounds`,
    `exists_isTightFilterBankFrame`.
  - Pyramidal filter count `\sum_{m=0}^M (K - m)` (line 1556): `pyramidalFilterIndices`,
    `mem_pyramidalFilterIndices`, `card_pyramidalFilterIndices`, `card_pyramidalFilterIndices_eq`,
    `card_pyramidalFilterIndices_benchmark`.
  - Passband frame evaluation on `0.75 * π` (`\label{fig:main_figure_combined}`, lines
    1556–1599): `fbLowPassFilter`, `fbWaveletFilter`,
    `fbL2WaveletFilter`, `fbPeakWaveletFilter`, `finiteFilterBankEnergy_fbWaveletFilter_polar`,
    `finiteFilterBankEnergy_fbWaveletFilter_angle_indep`,
    `isPassbandFilterBankFrame_fbWaveletFilter`,
    `isPassbandFilterBankFrame_pyramidal_benchmark`,
    `tendsto_finiteFilterBankEnergy_fbWaveletFilter_atTop`,
    `not_isFiniteFilterBankFrame_fbWaveletFilter`.

## Formalization Notes

* Carries over the order-`0` McMahon index shift
  (`neumannEigenvalue 0 k - mcmahonBeta 0 (k + 1) → 0` and
  `neumannEigenvalue 0 k - mcmahonBeta 0 k → π`) and the `2π` normalization factor in the 2D
  Fourier transform from Sections 3 and 5 (`DiskHarmonics` and `FourierRepresentation`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators FourierTransform InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_2609_26537

/-! ### Section 1: Consecutive Eigenvalue Spacing and Asymptotic Linear Slope -/

/-- Consecutive Neumann eigenvalue spacing `\Delta \lambda_{m,k} = \lambda_{m,k+1} - \lambda_{m,k}`
for angular order `m : ℤ` and root index `k : ℕ`. -/
def eigenvalueSpacing (m : ℤ) (k : ℕ) : ℝ :=
  neumannEigenvalue m (k + 1) - neumannEigenvalue m k

/-- Unfolding identity for `eigenvalueSpacing`. -/
theorem eigenvalueSpacing_def (m : ℤ) (k : ℕ) :
    eigenvalueSpacing m k = neumannEigenvalue m (k + 1) - neumannEigenvalue m k := rfl

/-- Order-reflection symmetry of `eigenvalueSpacing`. -/
@[simp, grind =]
theorem eigenvalueSpacing_neg_order (m : ℤ) (k : ℕ) :
    eigenvalueSpacing (-m) k = eigenvalueSpacing m k := by
  rw [eigenvalueSpacing_def, eigenvalueSpacing_def, neumannEigenvalue_neg_order,
    neumannEigenvalue_neg_order]

/-- Strict positivity of consecutive Neumann eigenvalue spacings for `1 ≤ k`. -/
theorem eigenvalueSpacing_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    0 < eigenvalueSpacing m k := by
  rw [eigenvalueSpacing_def, sub_pos]
  exact strictMonoOn_neumannEigenvalue m hk (le_add_right hk) (Nat.lt_succ_self k)

/-- Asymptotic spacing `\lambda_{m,k+1} - \lambda_{m,k} \to \pi` as `k \to \infty` for every
integer angular order `m`. -/
theorem tendsto_eigenvalueSpacing_atTop (m : ℤ) :
    Tendsto (eigenvalueSpacing m) atTop (𝓝 π) :=
  tendsto_neumannEigenvalue_succ_sub m

/-- Linear asymptotic radial frequency slope `\lambda_{m,k} / k \to \pi` as `k \to \infty` for
every integer angular order `m`. -/
theorem tendsto_neumannEigenvalue_div_nat (m : ℤ) :
    Tendsto (fun k : ℕ ↦ neumannEigenvalue m k / (k : ℝ)) atTop (𝓝 π) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hr : Tendsto (fun k : ℕ ↦
        (neumannEigenvalue 0 k - mcmahonBeta 0 (k + 1)) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_neumannEigenvalue_zero_sub_mcmahonBeta_succ.div_atTop tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun k : ℕ ↦ (π / 4) * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (π / 4)
    have hsum : Tendsto (fun k : ℕ ↦
        (neumannEigenvalue 0 k - mcmahonBeta 0 (k + 1)) / (k : ℝ) +
          π + (π / 4) * (k : ℝ)⁻¹) atTop (𝓝 (0 + π + 0)) :=
      (hr.add_const π).add hinv
    rw [zero_add, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
    rw [mcmahonBeta_def]
    simp only [Int.cast_zero, zero_div, add_zero, Nat.cast_add, Nat.cast_one]
    field_simp [hk0]
    ring
  · have hr : Tendsto (fun k : ℕ ↦
        (neumannEigenvalue m k - mcmahonBeta m.natAbs k) / (k : ℝ)) atTop (𝓝 0) :=
      (tendsto_neumannEigenvalue_sub_mcmahonBeta hm).div_atTop tendsto_natCast_atTop_atTop
    set c : ℝ := ((m.natAbs : ℝ) / 2 - 3 / 4) * π
    have hinv : Tendsto (fun k : ℕ ↦ c * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c
    have hsum : Tendsto (fun k : ℕ ↦
        (neumannEigenvalue m k - mcmahonBeta m.natAbs k) / (k : ℝ) +
          π + c * (k : ℝ)⁻¹) atTop (𝓝 (0 + π + 0)) :=
      (hr.add_const π).add hinv
    rw [zero_add, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
    rw [mcmahonBeta_def]
    simp only [Int.cast_natCast]
    dsimp only [c]
    field_simp [hk0]
    ring

/-- Two-term McMahon asymptotic approximation
`\beta_{|m|,k} - (4 m^2 + 3) / (8 \beta_{|m|,k})` for `k \ge 1`. -/
def mcmahonSecondOrder (m : ℤ) (k : ℕ) : ℝ :=
  mcmahonBeta m.natAbs k - (4 * (m.natAbs : ℝ) ^ 2 + 3) / (8 * mcmahonBeta m.natAbs k)

/-- Unfolding identity for `mcmahonSecondOrder`. -/
theorem mcmahonSecondOrder_def (m : ℤ) (k : ℕ) :
    mcmahonSecondOrder m k =
      mcmahonBeta m.natAbs k - (4 * (m.natAbs : ℝ) ^ 2 + 3) / (8 * mcmahonBeta m.natAbs k) := rfl

/-- Positivity of `mcmahonBeta m.natAbs k` for every `m : ℤ` and `1 ≤ k`. -/
theorem mcmahonBeta_natAbs_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    0 < mcmahonBeta m.natAbs k := by
  rw [mcmahonBeta_def]
  simp only [Int.cast_natCast]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm0 : (0 : ℝ) ≤ (m.natAbs : ℝ) := Nat.cast_nonneg _
  exact mul_pos (by linarith) Real.pi_pos

/-- Vanishing of the second-order McMahon correction `-(4 m^2 + 3) / (8 \beta_{|m|,k})` as
`k \to \infty`. -/
theorem tendsto_mcmahonSecondOrder_sub_mcmahonBeta (m : ℤ) :
    Tendsto (fun k : ℕ ↦ mcmahonSecondOrder m k - mcmahonBeta m.natAbs k) atTop (𝓝 0) := by
  have hbeta : Tendsto (fun k : ℕ ↦ mcmahonBeta m.natAbs k) atTop atTop := by
    have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + ((m.natAbs : ℝ) / 2 - 3 / 4)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine (hnat.atTop_mul_const Real.pi_pos).congr fun k ↦ ?_
    rw [mcmahonBeta_def]
    simp only [Int.cast_natCast]
    ring
  have hden : Tendsto (fun k : ℕ ↦ 8 * mcmahonBeta m.natAbs k) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hbeta
  have hdiv : Tendsto (fun k : ℕ ↦ -(4 * (m.natAbs : ℝ) ^ 2 + 3) /
      (8 * mcmahonBeta m.natAbs k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine hdiv.congr fun k ↦ ?_
  rw [mcmahonSecondOrder_def]
  ring

/-- Convergence of `\lambda_{m,k}` to the two-term McMahon approximation for `m ≠ 0`. -/
theorem tendsto_neumannEigenvalue_sub_mcmahonSecondOrder {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun k : ℕ ↦ neumannEigenvalue m k - mcmahonSecondOrder m k) atTop (𝓝 0) := by
  have h := (tendsto_neumannEigenvalue_sub_mcmahonBeta hm).sub
    (tendsto_mcmahonSecondOrder_sub_mcmahonBeta m)
  rw [sub_zero] at h
  refine h.congr fun k ↦ ?_
  ring

/-! ### Section 2: Filter Bank Frame Condition, 2D Plancherel, and Energy Conservation -/

/-- Frequency-domain energy sum
`|\widehat{\phi}(\omega)|^2 + \sum_{i=0}^\infty |\widehat{\psi}_i(\omega)|^2`
of a countable filter bank `(\phi, \psi)` at frequency `\omega \in \mathbb{R}^2`. -/
def filterBankEnergy (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖fourierTransform2D φ ω‖ ^ 2 + ∑' i : ℕ, ‖fourierTransform2D (ψ i) ω‖ ^ 2

/-- Unfolding identity for `filterBankEnergy`. -/
theorem filterBankEnergy_def (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (ω : EuclideanSpace ℝ (Fin 2)) :
    filterBankEnergy φ ψ ω =
      ‖fourierTransform2D φ ω‖ ^ 2 + ∑' i : ℕ, ‖fourierTransform2D (ψ i) ω‖ ^ 2 := rfl

/-- Nonnegativity of `filterBankEnergy`. -/
theorem filterBankEnergy_nonneg (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (ω : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ filterBankEnergy φ ψ ω :=
  add_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Frame condition for a countable filter bank `(\phi, \psi)`: pointwise summability of
`\sum_{i=0}^\infty |\widehat{\psi}_i(\omega)|^2` together with uniform positive frame bounds
`0 < A \le B` such that `A \le filterBankEnergy \phi \psi \omega \le B` for all `\omega`. -/
def IsFilterBankFrame (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  (∀ ω : EuclideanSpace ℝ (Fin 2),
    Summable (fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω‖ ^ 2)) ∧
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ ω : EuclideanSpace ℝ (Fin 2),
    A ≤ filterBankEnergy φ ψ ω ∧ filterBankEnergy φ ψ ω ≤ B

/-- Unfolding characterization of `IsFilterBankFrame`. -/
theorem isFilterBankFrame_def (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsFilterBankFrame φ ψ ↔
      (∀ ω : EuclideanSpace ℝ (Fin 2),
        Summable (fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω‖ ^ 2)) ∧
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ ω : EuclideanSpace ℝ (Fin 2),
        A ≤ filterBankEnergy φ ψ ω ∧ filterBankEnergy φ ψ ω ≤ B := Iff.rfl

/-- Tight-frame condition with frame constant `A > 0`: pointwise summability and exact identity
`filterBankEnergy \phi \psi \omega = A` for every frequency `\omega \in \mathbb{R}^2`. -/
def IsTightFilterBankFrame (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (A : ℝ) : Prop :=
  0 < A ∧
  (∀ ω : EuclideanSpace ℝ (Fin 2),
    Summable (fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω‖ ^ 2)) ∧
  ∀ ω : EuclideanSpace ℝ (Fin 2), filterBankEnergy φ ψ ω = A

/-- Unfolding characterization of `IsTightFilterBankFrame`. -/
theorem isTightFilterBankFrame_def (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (A : ℝ) :
    IsTightFilterBankFrame φ ψ A ↔
      0 < A ∧
      (∀ ω : EuclideanSpace ℝ (Fin 2),
        Summable (fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω‖ ^ 2)) ∧
      ∀ ω : EuclideanSpace ℝ (Fin 2), filterBankEnergy φ ψ ω = A := Iff.rfl

/-- Every tight filter-bank frame is a filter-bank frame. -/
theorem IsTightFilterBankFrame.isFilterBankFrame {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ} {A : ℝ}
    (htight : IsTightFilterBankFrame φ ψ A) :
    IsFilterBankFrame φ ψ :=
  ⟨htight.2.1, ⟨A, A, htight.1, le_rfl, fun ω ↦ ⟨(htight.2.2 ω).ge, (htight.2.2 ω).le⟩⟩⟩

/-- A tight filter-bank frame admits equal frame bounds `A = B` with ratio `B / A = 1`. -/
theorem IsTightFilterBankFrame.frame_bounds_ratio_one {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ} {A : ℝ}
    (htight : IsTightFilterBankFrame φ ψ A) :
    ∃ B : ℝ, 0 < A ∧ A ≤ B ∧ B / A = 1 ∧
      ∀ ω : EuclideanSpace ℝ (Fin 2),
        A ≤ filterBankEnergy φ ψ ω ∧ filterBankEnergy φ ψ ω ≤ B :=
  ⟨A, htight.1, le_rfl, div_self htight.1.ne',
    fun ω ↦ ⟨(htight.2.2 ω).ge, (htight.2.2 ω).le⟩⟩

/-- Finite-index filter-bank frequency coverage sum
`|\widehat{\phi}(\omega)|^2 + \sum_{i \in S} |\widehat{\psi}_i(\omega)|^2`
at `\omega \in \mathbb{R}^2`. -/
def finiteFilterBankEnergy (φ : EuclideanSpace ℝ (Fin 2) → ℂ) {ι : Type*} (S : Finset ι)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℂ) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖fourierTransform2D φ ω‖ ^ 2 + ∑ i ∈ S, ‖fourierTransform2D (ψ i) ω‖ ^ 2

/-- Unfolding identity for `finiteFilterBankEnergy`. -/
theorem finiteFilterBankEnergy_def (φ : EuclideanSpace ℝ (Fin 2) → ℂ) {ι : Type*} (S : Finset ι)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℂ) (ω : EuclideanSpace ℝ (Fin 2)) :
    finiteFilterBankEnergy φ S ψ ω =
      ‖fourierTransform2D φ ω‖ ^ 2 + ∑ i ∈ S, ‖fourierTransform2D (ψ i) ω‖ ^ 2 := rfl

/-- Nonnegativity of `finiteFilterBankEnergy`. -/
theorem finiteFilterBankEnergy_nonneg (φ : EuclideanSpace ℝ (Fin 2) → ℂ) {ι : Type*} (S : Finset ι)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℂ) (ω : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ finiteFilterBankEnergy φ S ψ ω :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Global frame condition on `\mathbb{R}^2` for a finite filter bank indexed by `S : Finset ι`. -/
def IsFiniteFilterBankFrame (φ : EuclideanSpace ℝ (Fin 2) → ℂ) {ι : Type*} (S : Finset ι)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ ω : EuclideanSpace ℝ (Fin 2),
    A ≤ finiteFilterBankEnergy φ S ψ ω ∧ finiteFilterBankEnergy φ S ψ ω ≤ B

/-- Passband frame condition on a frequency subset `\Omega \subseteq \mathbb{R}^2` for a finite
filter bank indexed by `S : Finset ι`. -/
def IsPassbandFilterBankFrame (φ : EuclideanSpace ℝ (Fin 2) → ℂ) {ι : Type*} (S : Finset ι)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℂ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ ω ∈ Ω,
    A ≤ finiteFilterBankEnergy φ S ψ ω ∧ finiteFilterBankEnergy φ S ψ ω ≤ B

/-- Equivalence between `IsPassbandFilterBankFrame` on `Set.univ` and `IsFiniteFilterBankFrame`. -/
theorem isPassbandFilterBankFrame_univ_iff (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    {ι : Type*} (S : Finset ι) (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsPassbandFilterBankFrame φ S ψ Set.univ ↔ IsFiniteFilterBankFrame φ S ψ := by
  simp [IsPassbandFilterBankFrame, IsFiniteFilterBankFrame]

/-- Equivalence between a finite filter bank indexed by `Fin N` and its zero-padded countable
sequence in `IsFilterBankFrame`. -/
theorem isFiniteFilterBankFrame_iff_isFilterBankFrame (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (N : ℕ) (ψ : Fin N → EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsFiniteFilterBankFrame φ Finset.univ ψ ↔
      IsFilterBankFrame φ (fun i : ℕ ↦ if h : i < N then ψ ⟨i, h⟩ else 0) := by
  let ψExt : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun i ↦ if h : i < N then ψ ⟨i, h⟩ else 0
  have hzero : ∀ ω : EuclideanSpace ℝ (Fin 2),
      fourierTransform2D (0 : EuclideanSpace ℝ (Fin 2) → ℂ) ω = 0 := fun ω ↦ by
    rw [fourierTransform2D_def, fourierTransformD_def]
    simp
  have hsum_eq : ∀ ω : EuclideanSpace ℝ (Fin 2),
      ∑' i : ℕ, ‖fourierTransform2D (ψExt i) ω‖ ^ 2 =
        ∑ i : Fin N, ‖fourierTransform2D (ψ i) ω‖ ^ 2 := fun ω ↦ by
    have hsupp : ∀ i ∉ Finset.range N, ‖fourierTransform2D (ψExt i) ω‖ ^ 2 = 0 := by
      intro i hi
      have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
      simp [ψExt, hnot, hzero ω]
    rw [tsum_eq_sum hsupp, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ψExt, i.isLt]
  have hsummable : ∀ ω : EuclideanSpace ℝ (Fin 2),
      Summable (fun i : ℕ ↦ ‖fourierTransform2D (ψExt i) ω‖ ^ 2) := fun ω ↦ by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun i hi ↦ ?_
    have hnot : ¬ i < N := by simpa [Finset.mem_range] using hi
    simp [ψExt, hnot, hzero ω]
  rw [isFilterBankFrame_def]
  constructor
  · rintro ⟨A, B, hA, hAB, hbd⟩
    refine ⟨hsummable, A, B, hA, hAB, fun ω ↦ ?_⟩
    rw [filterBankEnergy_def, hsum_eq ω]
    exact hbd ω
  · rintro ⟨_, A, B, hA, hAB, hbd⟩
    refine ⟨A, B, hA, hAB, fun ω ↦ ?_⟩
    have hω := hbd ω
    rw [filterBankEnergy_def, hsum_eq ω] at hω
    exact hω

private lemma eLpNorm_smul_euclideanFinTwo {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : AEStronglyMeasurable g volume) {c : ℝ} (hc : c ≠ 0) :
    eLpNorm (fun ω : EuclideanSpace ℝ (Fin 2) ↦ g (c • ω)) 2 volume =
      ENNReal.ofReal |c|⁻¹ * eLpNorm g 2 volume := by
  have hmeas : Measurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦ c • ω) :=
    measurable_const_smul c
  have hqmp : QuasiMeasurePreserving (fun ω : EuclideanSpace ℝ (Fin 2) ↦ c • ω) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  have hcomp : AEStronglyMeasurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦ g (c • ω)) volume :=
    hg.comp_quasiMeasurePreserving hqmp
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hcomp,
    eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg, eLpNorm', eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ ω : EuclideanSpace ℝ (Fin 2), ‖g (c • ω)‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (|c|⁻¹ ^ 2) *
        ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ‖g ξ‖ₑ ^ (2 : ℝ) ∂volume := by
    have hmap : ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ‖g ξ‖ₑ ^ (2 : ℝ)
          ∂(Measure.map (fun ω : EuclideanSpace ℝ (Fin 2) ↦ c • ω) volume) =
        ∫⁻ ω : EuclideanSpace ℝ (Fin 2), ‖g (c • ω)‖ₑ ^ (2 : ℝ) ∂volume := by
      refine lintegral_map' ?_ hmeas.aemeasurable
      refine (hg.eNorm.pow_const (2 : ℝ)).mono_ac ?_
      rw [Measure.map_addHaar_smul volume hc]
      exact Measure.smul_absolutelyContinuous
    rw [← hmap, Measure.map_addHaar_smul volume hc, finrank_euclideanSpace_fin,
      lintegral_smul_measure, smul_eq_mul, abs_inv, abs_pow, inv_pow]
  rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg |c|⁻¹) (by positivity)]
  have hpow : (|c|⁻¹ ^ 2) ^ (1 / 2 : ℝ) = |c|⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (inv_nonneg.mpr (abs_nonneg c))]
  rw [hpow]

/-- For `f ∈ L¹(ℝ²) ∩ L²(ℝ²)`, the 2D angular-frequency Fourier transform `fourierTransform2D f`
belongs to `L²(ℝ²)`. -/
theorem memLp_fourierTransform2D {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (fourierTransform2D f) 2 volume := by
  have hF : MemLp (𝓕 f) 2 volume := hf₁.memLp_fourier_two hf₂
  have hfun : fourierTransform2D f =
      fun ω : EuclideanSpace ℝ (Fin 2) ↦ 𝓕 f ((2 * π)⁻¹ • ω) :=
    funext (fourierTransformD_eq_fourier f)
  have hc : (2 * π : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [memLp_iff, hfun, eLpNorm_smul_euclideanFinTwo hF.aestronglyMeasurable hc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top

/-- **Two-dimensional Plancherel theorem** on `L¹(ℝ²) ∩ L²(ℝ²)` for `fourierTransform2D`:
`∫ x, ‖f x‖ ^ 2 = (2 * π)⁻¹ ^ 2 * ∫ ω, ‖fourierTransform2D f ω‖ ^ 2`. -/
theorem plancherel_2d {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 =
      (2 * π)⁻¹ ^ 2 * ∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D f ω‖ ^ 2 := by
  have hF2 : MemLp (fourierTransform2D f) 2 volume := memLp_fourierTransform2D hf₁ hf₂
  have hc : (2 * π : ℝ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hpi_pos : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have heLp : eLpNorm (fourierTransform2D f) 2 volume =
      ENNReal.ofReal (2 * π) * eLpNorm f 2 volume := by
    have hfun : fourierTransform2D f =
        fun ω : EuclideanSpace ℝ (Fin 2) ↦ 𝓕 f ((2 * π)⁻¹ • ω) :=
      funext (fourierTransformD_eq_fourier f)
    rw [hfun, eLpNorm_smul_euclideanFinTwo (hf₁.memLp_fourier_two hf₂).aestronglyMeasurable hc,
      abs_of_pos (inv_pos.mpr hpi_pos), inv_inv, hf₁.eLpNorm_fourier_two_eq hf₂]
  have hL : (eLpNorm f 2 volume).toReal ^ 2 = ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 := by
    rw [hf₂.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have hR : (eLpNorm (fourierTransform2D f) 2 volume).toReal ^ 2 =
      ∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D f ω‖ ^ 2 := by
    rw [hF2.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have htoReal : (eLpNorm (fourierTransform2D f) 2 volume).toReal =
      (2 * π) * (eLpNorm f 2 volume).toReal := by
    rw [heLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpi_pos.le]
  rw [← hL, ← hR, htoReal, mul_pow]
  field_simp [hpi_pos.ne']

/-- Frequency-domain energy conservation for a tight filter-bank frame
`IsTightFilterBankFrame φ ψ A` applied to `f ∈ L¹(ℝ²) ∩ L²(ℝ²)`. -/
theorem tightFilterBankFrame_energy_conservation {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ} {A : ℝ}
    (htight : IsTightFilterBankFrame φ ψ A) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ω : EuclideanSpace ℝ (Fin 2), filterBankEnergy φ ψ ω * ‖fourierTransform2D f ω‖ ^ 2 =
      A * (2 * π) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 := by
  have hcongr : (fun ω : EuclideanSpace ℝ (Fin 2) ↦
        filterBankEnergy φ ψ ω * ‖fourierTransform2D f ω‖ ^ 2) =
      fun ω : EuclideanSpace ℝ (Fin 2) ↦ A * ‖fourierTransform2D f ω‖ ^ 2 := by
    ext ω
    rw [htight.2.2 ω]
  rw [hcongr, integral_const_mul, plancherel_2d hf₁ hf₂]
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

private lemma continuous_fourierTransform2D {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : Integrable g volume) : Continuous (fourierTransform2D g) := by
  have hfun : fourierTransform2D g =
      fun ω : EuclideanSpace ℝ (Fin 2) ↦ 𝓕 g ((2 * π)⁻¹ • ω) :=
    funext (fourierTransformD_eq_fourier g)
  rw [hfun]
  exact hg.continuous_fourier.comp (continuous_const_smul _)

private lemma integrable_norm_sq_mul_fourierTransform2D
    {g f : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : Integrable g volume)
    {B : ℝ} (hB : ∀ ω, ‖fourierTransform2D g ω‖ ^ 2 ≤ B)
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierTransform2D g ω * fourierTransform2D f ω‖ ^ 2) volume := by
  have hF2 : Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierTransform2D f ω‖ ^ 2) volume := by
    simpa using (memLp_fourierTransform2D hf₁ hf₂).integrable_norm_pow two_ne_zero
  have hcont : Continuous (fourierTransform2D g) := continuous_fourierTransform2D hg
  have hmeas : AEStronglyMeasurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierTransform2D g ω * fourierTransform2D f ω‖ ^ 2) volume :=
    ((hcont.aestronglyMeasurable.mul
      (memLp_fourierTransform2D hf₁ hf₂).aestronglyMeasurable).norm.pow 2)
  refine Integrable.mono' (hF2.const_mul B) hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (hB ω) (sq_nonneg _)

/-- **Frame subband energy bounds** via 2D Plancherel: for any filter-bank frame
`IsFilterBankFrame φ ψ` with bounds `0 < A ≤ B` and integrable filters `φ, ψ i`, the total
subband `L²` energy of `f ∈ L¹(ℝ²) ∩ L²(ℝ²)` satisfies
`A * (2 * π)^2 * ∫ ‖f‖^2 ≤ subbandEnergy ≤ B * (2 * π)^2 * ∫ ‖f‖^2`. -/
theorem filterBankFrame_subband_energy_bounds {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hframe : IsFilterBankFrame φ ψ) (hφ : Integrable φ volume)
    (hψ : ∀ i : ℕ, Integrable (ψ i) volume)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hbd : ∀ ω : EuclideanSpace ℝ (Fin 2),
      A ≤ filterBankEnergy φ ψ ω ∧ filterBankEnergy φ ψ ω ≤ B)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (Summable (fun i : ℕ ↦
      ∫ ω : EuclideanSpace ℝ (Fin 2),
        ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2)) ∧
    (A * (2 * π) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 ≤
      (∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D φ ω * fourierTransform2D f ω‖ ^ 2) +
        ∑' i : ℕ, ∫ ω : EuclideanSpace ℝ (Fin 2),
          ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) ∧
    ((∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D φ ω * fourierTransform2D f ω‖ ^ 2) +
        ∑' i : ℕ, ∫ ω : EuclideanSpace ℝ (Fin 2),
          ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2 ≤
      B * (2 * π) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) := by
  have hF2 : Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierTransform2D f ω‖ ^ 2) volume := by
    simpa using (memLp_fourierTransform2D hf₁ hf₂).integrable_norm_pow two_ne_zero
  have hBφ : ∀ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D φ ω‖ ^ 2 ≤ B := fun ω ↦ by
    have h1 : ‖fourierTransform2D φ ω‖ ^ 2 ≤ filterBankEnergy φ ψ ω :=
      le_add_of_nonneg_right (tsum_nonneg fun _ ↦ sq_nonneg _)
    exact h1.trans (hbd ω).2
  have hBψ : ∀ i : ℕ, ∀ ω : EuclideanSpace ℝ (Fin 2),
      ‖fourierTransform2D (ψ i) ω‖ ^ 2 ≤ B := fun i ω ↦ by
    have hterm : ‖fourierTransform2D (ψ i) ω‖ ^ 2 ≤
        ∑' j : ℕ, ‖fourierTransform2D (ψ j) ω‖ ^ 2 :=
      (hframe.1 ω).le_tsum i (fun _ _ ↦ sq_nonneg _)
    have h1 : ‖fourierTransform2D (ψ i) ω‖ ^ 2 ≤ filterBankEnergy φ ψ ω :=
      hterm.trans (le_add_of_nonneg_left (sq_nonneg _))
    exact h1.trans (hbd ω).2
  have hint_φ : Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierTransform2D φ ω * fourierTransform2D f ω‖ ^ 2) volume :=
    integrable_norm_sq_mul_fourierTransform2D hφ hBφ hf₁ hf₂
  have hint_ψ : ∀ i : ℕ, Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) volume :=
    fun i ↦ integrable_norm_sq_mul_fourierTransform2D (hψ i) (hBψ i) hf₁ hf₂
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ENNReal := fun i ω ↦
    ENNReal.ofReal (‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2)
  have hu_meas : ∀ i : ℕ, Measurable (u i) := fun i ↦
    ENNReal.continuous_ofReal.measurable.comp
      (((continuous_fourierTransform2D (hψ i)).mul
        (continuous_fourierTransform2D hf₁)).norm.pow 2).measurable
  have htonelli : ∫⁻ ω : EuclideanSpace ℝ (Fin 2), ∑' i : ℕ, u i ω ∂volume =
      ∑' i : ℕ, ∫⁻ ω : EuclideanSpace ℝ (Fin 2), u i ω ∂volume :=
    lintegral_tsum fun i ↦ (hu_meas i).aemeasurable
  have hu_point : ∀ ω : EuclideanSpace ℝ (Fin 2),
      ∑' i : ℕ, u i ω =
        ENNReal.ofReal ((∑' i : ℕ, ‖fourierTransform2D (ψ i) ω‖ ^ 2) *
          ‖fourierTransform2D f ω‖ ^ 2) := fun ω ↦ by
    have hsum_ω : Summable (fun i : ℕ ↦
        ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) := by
      have heq : (fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) =
          fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω‖ ^ 2 * ‖fourierTransform2D f ω‖ ^ 2 := by
        ext i; rw [norm_mul, mul_pow]
      rw [heq]
      exact (hframe.1 ω).mul_right _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_ω]
    congr 1
    have heq : (fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) =
        fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω‖ ^ 2 * ‖fourierTransform2D f ω‖ ^ 2 := by
      ext i; rw [norm_mul, mul_pow]
    rw [heq, Summable.tsum_mul_right _ (hframe.1 ω)]
  have hlin_bd : ∫⁻ ω : EuclideanSpace ℝ (Fin 2), ∑' i : ℕ, u i ω ∂volume ≤
      ENNReal.ofReal (B * ∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D f ω‖ ^ 2) := by
    have hpt : ∀ ω : EuclideanSpace ℝ (Fin 2), ∑' i : ℕ, u i ω ≤
        ENNReal.ofReal (B * ‖fourierTransform2D f ω‖ ^ 2) := fun ω ↦ by
      rw [hu_point ω]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hbd ω).2
    calc ∫⁻ ω, ∑' i, u i ω ∂volume
        ≤ ∫⁻ ω, ENNReal.ofReal (B * ‖fourierTransform2D f ω‖ ^ 2) ∂volume :=
            lintegral_mono hpt
      _ = ENNReal.ofReal (∫ ω, B * ‖fourierTransform2D f ω‖ ^ 2 ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hF2.const_mul B)
              (ae_of_all _ fun _ ↦ mul_nonneg (hA.le.trans hAB) (sq_nonneg _))]
      _ = ENNReal.ofReal (B * ∫ ω, ‖fourierTransform2D f ω‖ ^ 2 ∂volume) := by
            rw [integral_const_mul]
  have hsum_ne_top : (∑' i : ℕ, ∫⁻ ω : EuclideanSpace ℝ (Fin 2), u i ω ∂volume) ≠ ⊤ := by
    rw [← htonelli]
    exact (hlin_bd.trans_lt ENNReal.ofReal_lt_top).ne
  have hsummable_real : Summable (fun i : ℕ ↦
      ∫ ω : EuclideanSpace ℝ (Fin 2),
        ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) := by
    have heq : (fun i : ℕ ↦
        ∫ ω : EuclideanSpace ℝ (Fin 2),
          ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) =
        fun i : ℕ ↦ (∫⁻ ω : EuclideanSpace ℝ (Fin 2), u i ω ∂volume).toReal := by
      ext i
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hint_ψ i).aestronglyMeasurable
    rw [heq]
    exact ENNReal.summable_toReal hsum_ne_top
  have hE_int : Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      filterBankEnergy φ ψ ω * ‖fourierTransform2D f ω‖ ^ 2) volume := by
    have hmeas : AEStronglyMeasurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
        filterBankEnergy φ ψ ω * ‖fourierTransform2D f ω‖ ^ 2) volume := by
      have hsum_meas : Measurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
          ∑' i : ℕ, ‖fourierTransform2D (ψ i) ω‖ ^ 2) := by
        refine measurable_of_tendsto_metrizable
          (f := fun N (ω : EuclideanSpace ℝ (Fin 2)) ↦
            ∑ i ∈ Finset.range N, ‖fourierTransform2D (ψ i) ω‖ ^ 2)
          (fun N ↦ Finset.measurable_sum _ fun i _ ↦
            ((continuous_fourierTransform2D (hψ i)).norm.pow 2).measurable)
          (tendsto_pi_nhds.mpr fun ω ↦ (hframe.1 ω).hasSum.tendsto_sum_nat)
      exact ((((continuous_fourierTransform2D hφ).norm.pow 2).measurable.add hsum_meas).mul
        ((continuous_fourierTransform2D hf₁).norm.pow 2).measurable).aestronglyMeasurable
    refine Integrable.mono' (hF2.const_mul B) hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (filterBankEnergy_nonneg _ _ _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hbd ω).2 (sq_nonneg _)
  have hint_sub : Integrable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      (∑' i : ℕ, ‖fourierTransform2D (ψ i) ω‖ ^ 2) *
        ‖fourierTransform2D f ω‖ ^ 2) volume := by
    have heq : (fun ω : EuclideanSpace ℝ (Fin 2) ↦
        (∑' i : ℕ, ‖fourierTransform2D (ψ i) ω‖ ^ 2) *
          ‖fourierTransform2D f ω‖ ^ 2) =
        fun ω : EuclideanSpace ℝ (Fin 2) ↦
          filterBankEnergy φ ψ ω * ‖fourierTransform2D f ω‖ ^ 2 -
          ‖fourierTransform2D φ ω * fourierTransform2D f ω‖ ^ 2 := by
      ext ω
      rw [filterBankEnergy_def, norm_mul, mul_pow]
      ring
    rw [heq]
    exact hE_int.sub hint_φ
  have htot_eq :
      (∫ ω : EuclideanSpace ℝ (Fin 2),
        ‖fourierTransform2D φ ω * fourierTransform2D f ω‖ ^ 2) +
      (∑' i : ℕ, ∫ ω : EuclideanSpace ℝ (Fin 2),
        ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) =
      ∫ ω : EuclideanSpace ℝ (Fin 2),
        filterBankEnergy φ ψ ω * ‖fourierTransform2D f ω‖ ^ 2 := by
    have htsum_eq : (∑' i : ℕ, ∫ ω : EuclideanSpace ℝ (Fin 2),
        ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2) =
        ∫ ω : EuclideanSpace ℝ (Fin 2),
          (∑' i : ℕ, ‖fourierTransform2D (ψ i) ω‖ ^ 2) *
            ‖fourierTransform2D f ω‖ ^ 2 := by
      have h1 : ∀ i : ℕ, ∫ ω : EuclideanSpace ℝ (Fin 2),
            ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2 =
          (∫⁻ ω : EuclideanSpace ℝ (Fin 2), u i ω ∂volume).toReal := fun i ↦
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          (hint_ψ i).aestronglyMeasurable
      simp_rw [h1]
      have hu_lt_top : ∀ i : ℕ, ∫⁻ ω : EuclideanSpace ℝ (Fin 2), u i ω ∂volume ≠ ⊤ := fun i ↦ by
        dsimp only [u]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_ψ i) (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_ne_top
      have hofReal_tsum : ENNReal.ofReal (∑' i : ℕ,
          (∫⁻ ω : EuclideanSpace ℝ (Fin 2), u i ω ∂volume).toReal) =
          ∑' i : ℕ, ∫⁻ ω : EuclideanSpace ℝ (Fin 2), u i ω ∂volume := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
          (ENNReal.summable_toReal hsum_ne_top)]
        exact tsum_congr fun i ↦ ENNReal.ofReal_toReal (hu_lt_top i)
      have hlin_eq : ∫⁻ ω : EuclideanSpace ℝ (Fin 2), ∑' i : ℕ, u i ω ∂volume =
          ∫⁻ ω : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal ((∑' i : ℕ, ‖fourierTransform2D (ψ i) ω‖ ^ 2) *
              ‖fourierTransform2D f ω‖ ^ 2) ∂volume :=
        lintegral_congr hu_point
      rw [← ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg), hofReal_tsum,
        ← htonelli, hlin_eq, ← ofReal_integral_eq_lintegral_ofReal hint_sub
          (ae_of_all _ fun _ ↦ mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
          mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))]
    rw [htsum_eq, ← integral_add hint_φ hint_sub]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [filterBankEnergy_def, norm_mul, mul_pow]
    ring
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine ⟨hsummable_real, ?_, ?_⟩
  · rw [htot_eq, plancherel_2d hf₁ hf₂]
    have hlow : ∫ ω : EuclideanSpace ℝ (Fin 2), A * ‖fourierTransform2D f ω‖ ^ 2 ≤
        ∫ ω : EuclideanSpace ℝ (Fin 2), filterBankEnergy φ ψ ω * ‖fourierTransform2D f ω‖ ^ 2 :=
      integral_mono (hF2.const_mul A) hE_int fun ω ↦
        mul_le_mul_of_nonneg_right (hbd ω).1 (sq_nonneg _)
    rw [integral_const_mul] at hlow
    have heqA : A * (2 * π) ^ 2 * ((2 * π)⁻¹ ^ 2 *
          ∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D f ω‖ ^ 2) =
        A * ∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D f ω‖ ^ 2 := by
      field_simp [hpi]
    linarith [hlow, heqA]
  · rw [htot_eq, plancherel_2d hf₁ hf₂]
    have hhigh :
        ∫ ω : EuclideanSpace ℝ (Fin 2), filterBankEnergy φ ψ ω * ‖fourierTransform2D f ω‖ ^ 2 ≤
        ∫ ω : EuclideanSpace ℝ (Fin 2), B * ‖fourierTransform2D f ω‖ ^ 2 :=
      integral_mono hE_int (hF2.const_mul B) fun ω ↦
        mul_le_mul_of_nonneg_right (hbd ω).2 (sq_nonneg _)
    rw [integral_const_mul] at hhigh
    have heqB : B * (2 * π) ^ 2 * ((2 * π)⁻¹ ^ 2 *
          ∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D f ω‖ ^ 2) =
        B * ∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D f ω‖ ^ 2 := by
      field_simp [hpi]
    linarith [hhigh, heqB]

/-- **Tight-frame subband energy conservation** via 2D Plancherel: when
`IsTightFilterBankFrame φ ψ A` holds for integrable filters `φ, ψ i`, the sum of subband `L²`
energies equals `A * (2 * π)^2 * ∫ ‖f‖^2`. -/
theorem tightFilterBankFrame_subband_energy_eq {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ} {A : ℝ}
    (htight : IsTightFilterBankFrame φ ψ A) (hφ : Integrable φ volume)
    (hψ : ∀ i : ℕ, Integrable (ψ i) volume)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (Summable (fun i : ℕ ↦
      ∫ ω : EuclideanSpace ℝ (Fin 2),
        ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2)) ∧
    (∫ ω : EuclideanSpace ℝ (Fin 2), ‖fourierTransform2D φ ω * fourierTransform2D f ω‖ ^ 2) +
      ∑' i : ℕ, ∫ ω : EuclideanSpace ℝ (Fin 2),
        ‖fourierTransform2D (ψ i) ω * fourierTransform2D f ω‖ ^ 2 =
      A * (2 * π) ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 := by
  obtain ⟨hsumm, hlo, hhi⟩ := filterBankFrame_subband_energy_bounds htight.isFilterBankFrame hφ hψ
    htight.1 le_rfl (fun ω ↦ ⟨(htight.2.2 ω).ge, (htight.2.2 ω).le⟩) hf₁ hf₂
  exact ⟨hsumm, le_antisymm hhi hlo⟩

/-! ### Section 3: Non-Vacuity Witness for Tight Filter-Bank Frames -/

private def hermiteFreqSchwartz (a b : ℕ) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  let hb : (0 : ℝ) < ((2 * π ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  let g₀ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := SchwartzMap.gaussian hb
  let p₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ (2 * π : ℂ) * (ξ 0 : ℂ)
  let p₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ (2 * π : ℂ) * (ξ 1 : ℂ)
  let c : ℂ := (((Real.sqrt ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
  c • ((SchwartzMap.smulLeftCLM ℂ p₀)^[a] ((SchwartzMap.smulLeftCLM ℂ p₁)^[b] g₀))

private lemma smulLeftCLM_iter_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℂ} (hp : p.HasTemperateGrowth) (n : ℕ) (h : 𝓢(E, ℂ)) (x : E) :
    ((SchwartzMap.smulLeftCLM ℂ p)^[n] h) x = p x ^ n * h x := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.smulLeftCLM_apply_apply hp, ih, smul_eq_mul]
    ring

private lemma hermiteFreqSchwartz_apply (a b : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    hermiteFreqSchwartz a b ξ =
      (((Real.sqrt ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((2 * π : ℂ) * (ξ 0 : ℂ)) ^ a *
          (((2 * π : ℂ) * (ξ 1 : ℂ)) ^ b *
            Complex.exp (-((2 * π ^ 2 : ℝ) : ℂ) * ‖ξ‖ ^ 2))) := by
  dsimp only [hermiteFreqSchwartz]
  have hp₀ : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * π : ℂ) * (x 0 : ℂ)).HasTemperateGrowth := by
    have hlin : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * π : ℂ) * (x 0 : ℂ)) =
        (2 * π : ℂ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) := by
      ext x; simp [smul_eq_mul]
    rw [hlin]
    exact ContinuousLinearMap.hasTemperateGrowth _
  have hp₁ : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * π : ℂ) * (x 1 : ℂ)).HasTemperateGrowth := by
    have hlin : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * π : ℂ) * (x 1 : ℂ)) =
        (2 * π : ℂ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1)) := by
      ext x; simp [smul_eq_mul]
    rw [hlin]
    exact ContinuousLinearMap.hasTemperateGrowth _
  change (((((Real.sqrt ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
      ((SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * π : ℂ) * (x 0 : ℂ)))^[a]
      ((SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * π : ℂ) * (x 1 : ℂ)))^[b]
      (SchwartzMap.gaussian _)))) : EuclideanSpace ℝ (Fin 2) → ℂ) ξ = _
  rw [Pi.smul_apply, smul_eq_mul, smulLeftCLM_iter_apply hp₀,
    smulLeftCLM_iter_apply hp₁, SchwartzMap.gaussian_apply]

private lemma norm_sq_hermiteFreqSchwartz_smul (a b : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) :
    ‖hermiteFreqSchwartz a b ((2 * π)⁻¹ • ω)‖ ^ 2 =
      ((ω 0 ^ 2) ^ a / (Nat.factorial a : ℝ)) *
        ((ω 1 ^ 2) ^ b / (Nat.factorial b : ℝ)) * Real.exp (-‖ω‖ ^ 2) := by
  rw [hermiteFreqSchwartz_apply]
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hpiC : (2 * π : ℂ) ≠ 0 := by exact_mod_cast hpi
  have h0 : (2 * π : ℂ) * ((((2 * π)⁻¹ • ω) 0 : ℝ) : ℂ) = (ω 0 : ℂ) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hpiC]
  have h1 : (2 * π : ℂ) * ((((2 * π)⁻¹ • ω) 1 : ℝ) : ℂ) = (ω 1 : ℂ) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hpiC]
  have hexp : -((2 * π ^ 2 : ℝ) : ℂ) * (‖(2 * π)⁻¹ • ω‖ : ℂ) ^ 2 =
      ((-‖ω‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    push_cast
    field_simp [hpiC]
  rw [h0, h1, hexp, ← Complex.ofReal_exp]
  have hreal : (((Real.sqrt ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        ((ω 0 : ℂ) ^ a * ((ω 1 : ℂ) ^ b * (Real.exp (-‖ω‖ ^ 2 / 2) : ℂ))) =
      ((((Real.sqrt ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ))⁻¹ *
        (ω 0 ^ a * ω 1 ^ b * Real.exp (-‖ω‖ ^ 2 / 2)) : ℝ) : ℂ)) := by
    push_cast
    simp only [mul_assoc]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hab_pos : (0 : ℝ) < ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b)
  rw [mul_pow, inv_pow, Real.sq_sqrt hab_pos.le, mul_pow, mul_pow,
    ← Real.exp_nat_mul]
  push_cast
  have hexp2 : Real.exp (2 * (-‖ω‖ ^ 2 / 2)) = Real.exp (-‖ω‖ ^ 2) := by
    congr 1; ring
  rw [hexp2]
  have hpow0 : (ω 0 ^ a) ^ 2 = (ω 0 ^ 2) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
  have hpow1 : (ω 1 ^ b) ^ 2 = (ω 1 ^ 2) ^ b := by rw [← pow_mul, mul_comm, pow_mul]
  rw [hpow0, hpow1]
  ring

private lemma real_exp_eq_tsum (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Existence of a smooth, `L¹ ∩ L²` tight filter-bank frame `(φ, ψ)` with frame constant `A = 1`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isTightFilterBankFrame :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ),
      Integrable φ volume ∧ (∀ i : ℕ, Integrable (ψ i) volume) ∧
      IsTightFilterBankFrame φ ψ 1 := by
  let G : ℕ × ℕ → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    fun p ↦ 𝓕⁻ (hermiteFreqSchwartz p.1 p.2)
  let F : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ ⇑(G p)
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ := F (0, 0)
  let ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := fun i ↦ F (Nat.unpair (i + 1))
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) volume := fun p ↦
    (G p).integrable (μ := volume)
  have hF_fourier : ∀ p : ℕ × ℕ, ∀ ω : EuclideanSpace ℝ (Fin 2),
      fourierTransform2D (F p) ω = hermiteFreqSchwartz p.1 p.2 ((2 * π)⁻¹ • ω) := by
    intro p ω
    rw [fourierTransform2D_def, fourierTransformD_eq_fourier]
    change 𝓕 ⇑(G p) ((2 * π)⁻¹ • ω) = _
    rw [← SchwartzMap.fourier_coe]
    exact congrArg (fun h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) ↦ h ((2 * π)⁻¹ • ω))
      (FourierTransform.fourier_fourierInv_eq (hermiteFreqSchwartz p.1 p.2))
  have hF_norm_sq : ∀ p : ℕ × ℕ, ∀ ω : EuclideanSpace ℝ (Fin 2),
      ‖fourierTransform2D (F p) ω‖ ^ 2 =
        ((ω 0 ^ 2) ^ p.1 / (Nat.factorial p.1 : ℝ)) *
          ((ω 1 ^ 2) ^ p.2 / (Nat.factorial p.2 : ℝ)) *
          Real.exp (-‖ω‖ ^ 2) := fun p ω ↦ by
    rw [hF_fourier p ω, norm_sq_hermiteFreqSchwartz_smul]
  have hprod_sum : ∀ ω : EuclideanSpace ℝ (Fin 2),
      Summable (fun p : ℕ × ℕ ↦
        ((ω 0 ^ 2) ^ p.1 / (Nat.factorial p.1 : ℝ)) *
          ((ω 1 ^ 2) ^ p.2 / (Nat.factorial p.2 : ℝ)) *
          Real.exp (-‖ω‖ ^ 2)) := fun ω ↦ by
    have h0 : Summable (fun a : ℕ ↦ (ω 0 ^ 2) ^ a / (Nat.factorial a : ℝ)) :=
      Real.summable_pow_div_factorial (ω 0 ^ 2)
    have h1 : Summable (fun b : ℕ ↦ (ω 1 ^ 2) ^ b / (Nat.factorial b : ℝ)) :=
      Real.summable_pow_div_factorial (ω 1 ^ 2)
    exact (h0.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_right _
  have hprod_tsum : ∀ ω : EuclideanSpace ℝ (Fin 2),
      (∑' p : ℕ × ℕ, ‖fourierTransform2D (F p) ω‖ ^ 2) = 1 := fun ω ↦ by
    simp_rw [hF_norm_sq _ ω]
    have h0 : Summable (fun a : ℕ ↦ (ω 0 ^ 2) ^ a / (Nat.factorial a : ℝ)) :=
      Real.summable_pow_div_factorial (ω 0 ^ 2)
    have h1 : Summable (fun b : ℕ ↦ (ω 1 ^ 2) ^ b / (Nat.factorial b : ℝ)) :=
      Real.summable_pow_div_factorial (ω 1 ^ 2)
    rw [Summable.tsum_mul_right _
        (h0.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)),
      ← h0.tsum_mul_tsum h1 (h0.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)),
      ← real_exp_eq_tsum (ω 0 ^ 2), ← real_exp_eq_tsum (ω 1 ^ 2), ← Real.exp_add]
    have hnorm : ‖ω‖ ^ 2 = ω 0 ^ 2 + ω 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hnorm, ← Real.exp_add]
    simp
  have hsum_ψ : ∀ ω : EuclideanSpace ℝ (Fin 2),
      Summable (fun i : ℕ ↦ ‖fourierTransform2D (ψ i) ω‖ ^ 2) := fun ω ↦ by
    have hp : Summable (fun p : ℕ × ℕ ↦ ‖fourierTransform2D (F p) ω‖ ^ 2) := by
      simpa only [hF_norm_sq _ ω] using hprod_sum ω
    have hn : Summable (fun n : ℕ ↦ ‖fourierTransform2D (F (Nat.unpair n)) ω‖ ^ 2) :=
      Nat.pairEquiv.symm.summable_iff.mpr hp
    exact (summable_nat_add_iff 1).mpr hn
  have henergy : ∀ ω : EuclideanSpace ℝ (Fin 2), filterBankEnergy φ ψ ω = 1 := fun ω ↦ by
    have hp : Summable (fun p : ℕ × ℕ ↦ ‖fourierTransform2D (F p) ω‖ ^ 2) := by
      simpa only [hF_norm_sq _ ω] using hprod_sum ω
    have hn : Summable (fun n : ℕ ↦ ‖fourierTransform2D (F (Nat.unpair n)) ω‖ ^ 2) :=
      Nat.pairEquiv.symm.summable_iff.mpr hp
    have htsum_eq : (∑' n : ℕ, ‖fourierTransform2D (F (Nat.unpair n)) ω‖ ^ 2) =
        ∑' p : ℕ × ℕ, ‖fourierTransform2D (F p) ω‖ ^ 2 :=
      Nat.pairEquiv.symm.tsum_eq (fun p ↦ ‖fourierTransform2D (F p) ω‖ ^ 2)
    rw [filterBankEnergy_def]
    have hsplit := hn.tsum_eq_zero_add
    have h00 : Nat.unpair 0 = (0, 0) := Nat.unpair_zero
    rw [h00] at hsplit
    change ‖fourierTransform2D (F (0, 0)) ω‖ ^ 2 +
        ∑' i : ℕ, ‖fourierTransform2D (F (Nat.unpair (i + 1))) ω‖ ^ 2 = 1
    rw [← hsplit, htsum_eq, hprod_tsum ω]
  exact ⟨φ, ψ, hF_int (0, 0), fun i ↦ hF_int (Nat.unpair (i + 1)), ⟨zero_lt_one, hsum_ψ, henergy⟩⟩

/-! ### Section 4: Pyramidal Fourier–Bessel Filter Bank and Frequency Coverage -/

/-- Pyramidal index set
`\{(m, k) \in \mathbb{N} \times \mathbb{N} : m \le M,\; 1 \le k,\; m + k \le K\}`
for the discrete Fourier–Bessel filter bank. -/
def pyramidalFilterIndices (M K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (M + 1)) ×ˢ (Finset.Icc 1 K)).filter (fun p ↦ p.1 + p.2 ≤ K)

/-- Unfolding identity for `pyramidalFilterIndices`. -/
theorem pyramidalFilterIndices_def (M K : ℕ) :
    pyramidalFilterIndices M K =
      ((Finset.range (M + 1)) ×ˢ (Finset.Icc 1 K)).filter (fun p ↦ p.1 + p.2 ≤ K) := rfl

/-- Membership characterization for `pyramidalFilterIndices`. -/
@[simp, grind =]
theorem mem_pyramidalFilterIndices {M K m k : ℕ} :
    (m, k) ∈ pyramidalFilterIndices M K ↔ m ≤ M ∧ 1 ≤ k ∧ m + k ≤ K := by
  simp only [pyramidalFilterIndices_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc]
  omega

/-- Pyramidal filter count formula `\lvert \mathrm{pyramidalFilterIndices}\; M\; K \rvert =
\sum_{m=0}^M (K - m)` for all `M K : ℕ`. -/
theorem card_pyramidalFilterIndices (M K : ℕ) :
    (pyramidalFilterIndices M K).card = ∑ m ∈ Finset.range (M + 1), (K - m) := by
  have hbi : pyramidalFilterIndices M K =
      (Finset.range (M + 1)).biUnion (fun m ↦ (Finset.Icc 1 (K - m)).image (fun k ↦ (m, k))) := by
    ext ⟨m, k⟩
    simp only [mem_pyramidalFilterIndices, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, hk, hmk⟩
      exact ⟨m, by omega, k, ⟨hk, by omega⟩, rfl, rfl⟩
    · rintro ⟨m', hm', k', ⟨hk1, hk2⟩, rfl, rfl⟩
      exact ⟨by omega, hk1, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ (Prod.mk.inj h).2), Nat.card_Icc]
    omega
  · intro m₁ _ m₂ _ hne s hs₁ hs₂ p hp
    rcases Finset.mem_image.mp (hs₁ hp) with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp (hs₂ hp) with ⟨k₂, _, h2⟩
    exact absurd (Prod.mk.inj h2).1.symm hne

/-- Closed-form pyramidal filter count
`\lvert \mathrm{pyramidalFilterIndices}\; M\; K \rvert = (M + 1) K - M (M + 1) / 2`
for `M \le K`. -/
theorem card_pyramidalFilterIndices_eq {M K : ℕ} (hMK : M ≤ K) :
    (pyramidalFilterIndices M K).card = (M + 1) * K - M * (M + 1) / 2 := by
  rw [card_pyramidalFilterIndices]
  induction M with
  | zero => simp
  | succ M ih =>
    have hMK' : M ≤ K := Nat.le_of_succ_le hMK
    rw [Finset.sum_range_succ, ih hMK']
    have heven1 : Even (M * (M + 1)) := Nat.even_mul_succ_self M
    have heven2 : Even ((M + 1) * (M + 1 + 1)) := Nat.even_mul_succ_self (M + 1)
    rcases heven1 with ⟨a, ha⟩
    rcases heven2 with ⟨b, hb⟩
    have ha' : M * (M + 1) / 2 = a := by omega
    have hb' : (M + 1) * (M + 1 + 1) / 2 = b := by omega
    have ha2 : a * 2 = M * (M + 1) := by omega
    have hb2 : b * 2 = (M + 1) * (M + 1 + 1) := by omega
    rw [ha', hb']
    zify [hMK, show a ≤ (M + 1) * K by nlinarith,
      show b ≤ (M + 1 + 1) * K by nlinarith]
    have haZ : (a : ℤ) * 2 = (M : ℤ) * ((M : ℤ) + 1) := by exact_mod_cast ha2
    have hbZ : (b : ℤ) * 2 = ((M : ℤ) + 1) * ((M : ℤ) + 2) := by exact_mod_cast hb2
    linarith

/-- Benchmark pyramidal filter count for `(M, K) = (3, 8)`: `26` wavelet filters. -/
theorem card_pyramidalFilterIndices_benchmark :
    (pyramidalFilterIndices 3 8).card = 26 := by
  rw [card_pyramidalFilterIndices_eq (by norm_num)]

/-- Complex-valued Gaussian low-pass filter on `EuclideanSpace ℝ (Fin 2)` for scale `\sigma`. -/
def fbLowPassFilter (σ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  fun x ↦ (lowPassSpatial σ x : ℂ)

/-- Unfolding identity for `fbLowPassFilter`. -/
theorem fbLowPassFilter_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fbLowPassFilter σ x = (lowPassSpatial σ x : ℂ) := rfl

/-- Zero-mean Fourier–Bessel wavelet filter indexed by `(m, k) : ℕ × ℕ` with scale `\sigma` and
normalisation rule `normFn : ℤ → ℕ → ℝ → ℝ`. -/
def fbWaveletFilter (σ : ℝ) (normFn : ℤ → ℕ → ℝ → ℝ) (p : ℕ × ℕ) :
    EuclideanSpace ℝ (Fin 2) → ℂ :=
  spatialWavelet (p.1 : ℤ) p.2 σ (zeroMeanConst (p.1 : ℤ) p.2 σ) (normFn (p.1 : ℤ) p.2 σ)

/-- Unfolding identity for `fbWaveletFilter`. -/
theorem fbWaveletFilter_def (σ : ℝ) (normFn : ℤ → ℕ → ℝ → ℝ) (p : ℕ × ℕ) :
    fbWaveletFilter σ normFn p =
      spatialWavelet (p.1 : ℤ) p.2 σ (zeroMeanConst (p.1 : ℤ) p.2 σ) (normFn (p.1 : ℤ) p.2 σ) := rfl

/-- `L²`-normalised Fourier–Bessel wavelet filter bank. -/
def fbL2WaveletFilter (σ : ℝ) : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) → ℂ :=
  fbWaveletFilter σ l2NormConst

/-- Peak-normalised Fourier–Bessel wavelet filter bank. -/
def fbPeakWaveletFilter (σ : ℝ) : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) → ℂ :=
  fbWaveletFilter σ peakNormConst

/-- Integrability (`L¹`) of `fbLowPassFilter σ` for `0 < σ`. -/
theorem integrable_fbLowPassFilter {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fbLowPassFilter σ) volume :=
  Complex.ofRealCLM.integrable_comp (integrable_lowPassSpatial hσ)

/-- Integrability (`L¹`) of `fbWaveletFilter σ normFn p` for `0 < σ`. -/
theorem integrable_fbWaveletFilter {σ : ℝ} (hσ : 0 < σ) (normFn : ℤ → ℕ → ℝ → ℝ) (p : ℕ × ℕ) :
    Integrable (fbWaveletFilter σ normFn p) volume :=
  integrable_spatialWavelet (p.1 : ℤ) p.2 hσ _ _

/-- Square-integrability (`L²`) of `fbWaveletFilter σ normFn p` for `0 < σ`. -/
theorem memLp_two_fbWaveletFilter {σ : ℝ} (hσ : 0 < σ) (normFn : ℤ → ℕ → ℝ → ℝ) (p : ℕ × ℕ) :
    MemLp (fbWaveletFilter σ normFn p) 2 volume :=
  memLp_two_spatialWavelet (p.1 : ℤ) p.2 hσ _ _

private lemma norm_sq_fourierTransform2D_fbLowPassFilter {σ : ℝ} (hσ : 0 < σ)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    ‖fourierTransform2D (fbLowPassFilter σ) ω‖ ^ 2 = lowPassFourier σ ‖ω‖ ^ 2 := by
  have hF : fourierTransform2D (fbLowPassFilter σ) ω = (lowPassFourier σ ‖ω‖ : ℂ) := by
    rw [fourierTransform2D_def, fourierTransformD_def]
    exact fourier_lowPassSpatial_eq hσ ω
  rw [hF, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fourierTransform2D_fbWaveletFilter_polar {σ : ℝ} (hσ : 0 < σ)
    (normFn : ℤ → ℕ → ℝ → ℝ) (p : ℕ × ℕ) {q : ℝ} (hq : 0 ≤ q) (ϕ : ℝ) :
    ‖fourierTransform2D (fbWaveletFilter σ normFn p) (MeasureTheory.polarVec2D q ϕ)‖ ^ 2 =
      (normFn (p.1 : ℤ) p.2 σ * radialFourierResponse (p.1 : ℤ) p.2 σ q) ^ 2 := by
  rw [fbWaveletFilter_def, fourierWavelet_zeroMean_eq (p.1 : ℤ) p.2 hσ _ hq ϕ]
  have hradR :
      2 * π *
        (σ ^ 2 * Real.exp (-σ ^ 2 / 2 * (neumannEigenvalue (p.1 : ℤ) p.2 ^ 2 + q ^ 2)) *
          Real.besselI (p.1 : ℤ) (σ ^ 2 * neumannEigenvalue (p.1 : ℤ) p.2 * q) -
          zeroMeanConst (p.1 : ℤ) p.2 σ * σ ^ 2 * Real.exp (-σ ^ 2 * q ^ 2 / 2)) =
        radialFourierResponse (p.1 : ℤ) p.2 σ q := by
    have hexp_arg : -σ ^ 2 / 2 * (neumannEigenvalue (p.1 : ℤ) p.2 ^ 2 + q ^ 2) =
        -σ ^ 2 * (neumannEigenvalue (p.1 : ℤ) p.2 ^ 2 + q ^ 2) / 2 := by ring
    rw [hexp_arg]
    by_cases hm : (p.1 : ℤ) = 0
    · simp only [hm, zeroMeanConst_zero, radialFourierResponse_zero, Int.cast_zero]
      have hlam : Real.besselJDerivNatZero 0 (p.2 - 1) = neumannEigenvalue 0 p.2 := rfl
      have hexp : Real.exp (-neumannEigenvalue 0 p.2 ^ 2 * σ ^ 2 / 2) * σ ^ 2 *
            Real.exp (-σ ^ 2 * q ^ 2 / 2) =
          σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue 0 p.2 ^ 2 + q ^ 2) / 2) := by
        rw [mul_comm (Real.exp (-neumannEigenvalue 0 p.2 ^ 2 * σ ^ 2 / 2)) (σ ^ 2), mul_assoc,
          ← Real.exp_add]
        congr 2
        ring
      rw [hlam, hexp]
      ring
    · rw [zeroMeanConst_of_ne_zero hm, radialFourierResponse_of_ne_zero hm]
      ring
  have hrad : (2 * (π : ℂ) *
      ((σ ^ 2 : ℂ) *
        Complex.exp (-(σ ^ 2 : ℂ) / 2 *
          ((neumannEigenvalue (p.1 : ℤ) p.2 : ℂ) ^ 2 + (q : ℂ) ^ 2)) *
        (Real.besselI (p.1 : ℤ) (σ ^ 2 * neumannEigenvalue (p.1 : ℤ) p.2 * q) : ℂ) -
        (zeroMeanConst (p.1 : ℤ) p.2 σ : ℂ) * (σ ^ 2 : ℂ) *
          Complex.exp (-(σ ^ 2 : ℂ) * (q : ℂ) ^ 2 / 2))) =
      (radialFourierResponse (p.1 : ℤ) p.2 σ q : ℂ) := by
    have hexp1 : Complex.exp (-(σ ^ 2 : ℂ) / 2 *
          ((neumannEigenvalue (p.1 : ℤ) p.2 : ℂ) ^ 2 + (q : ℂ) ^ 2)) =
        (Real.exp (-σ ^ 2 / 2 * (neumannEigenvalue (p.1 : ℤ) p.2 ^ 2 + q ^ 2)) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hexp2 : Complex.exp (-(σ ^ 2 : ℂ) * (q : ℂ) ^ 2 / 2) =
        (Real.exp (-σ ^ 2 * q ^ 2 / 2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hexp1, hexp2]
    exact_mod_cast hradR
  rw [hrad]
  have hexp : Complex.exp (Complex.I * ((p.1 : ℤ) : ℂ) * (ϕ : ℂ)) =
      Complex.exp (((((p.1 : ℤ) : ℝ) * ϕ : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, Complex.norm_I, one_zpow, one_mul,
    hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, sq_abs]

/-- Radial polar evaluation of the finite Fourier–Bessel filter-bank coverage energy, proving exact
rotational invariance in the frequency angle `\phi`. -/
theorem finiteFilterBankEnergy_fbWaveletFilter_polar {σ : ℝ} (hσ : 0 < σ)
    (S : Finset (ℕ × ℕ)) (normFn : ℤ → ℕ → ℝ → ℝ) {q : ℝ} (hq : 0 ≤ q) (ϕ : ℝ) :
    finiteFilterBankEnergy (fbLowPassFilter σ) S (fbWaveletFilter σ normFn)
        (MeasureTheory.polarVec2D q ϕ) =
      lowPassFourier σ q ^ 2 +
        ∑ p ∈ S, (normFn (p.1 : ℤ) p.2 σ * radialFourierResponse (p.1 : ℤ) p.2 σ q) ^ 2 := by
  rw [finiteFilterBankEnergy_def, norm_sq_fourierTransform2D_fbLowPassFilter hσ,
    MeasureTheory.norm_polarVec2D_of_nonneg hq ϕ]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact norm_sq_fourierTransform2D_fbWaveletFilter_polar hσ normFn p hq ϕ

/-- Exact angular invariance of `finiteFilterBankEnergy` for the Fourier–Bessel filter bank. -/
theorem finiteFilterBankEnergy_fbWaveletFilter_angle_indep {σ : ℝ} (hσ : 0 < σ)
    (S : Finset (ℕ × ℕ)) (normFn : ℤ → ℕ → ℝ → ℝ) {q : ℝ} (hq : 0 ≤ q) (ϕ₁ ϕ₂ : ℝ) :
    finiteFilterBankEnergy (fbLowPassFilter σ) S (fbWaveletFilter σ normFn)
        (MeasureTheory.polarVec2D q ϕ₁) =
      finiteFilterBankEnergy (fbLowPassFilter σ) S (fbWaveletFilter σ normFn)
        (MeasureTheory.polarVec2D q ϕ₂) := by
  rw [finiteFilterBankEnergy_fbWaveletFilter_polar hσ S normFn hq ϕ₁,
    finiteFilterBankEnergy_fbWaveletFilter_polar hσ S normFn hq ϕ₂]

/-- Every finite Fourier–Bessel filter bank with `0 < \sigma` forms a valid passband frame
`IsPassbandFilterBankFrame` on any closed frequency disk `\overline{B}(0, R)` (`0 \le R`). -/
theorem isPassbandFilterBankFrame_fbWaveletFilter {σ : ℝ} (hσ : 0 < σ)
    (S : Finset (ℕ × ℕ)) (normFn : ℤ → ℕ → ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IsPassbandFilterBankFrame (fbLowPassFilter σ) S (fbWaveletFilter σ normFn)
      (Metric.closedBall 0 R) := by
  let E : EuclideanSpace ℝ (Fin 2) → ℝ :=
    finiteFilterBankEnergy (fbLowPassFilter σ) S (fbWaveletFilter σ normFn)
  have hE_cont : Continuous E := by
    have hlow : Continuous (fun ω : EuclideanSpace ℝ (Fin 2) ↦
        ‖fourierTransform2D (fbLowPassFilter σ) ω‖ ^ 2) :=
      (continuous_fourierTransform2D (integrable_fbLowPassFilter hσ)).norm.pow 2
    have hsum : Continuous (fun ω : EuclideanSpace ℝ (Fin 2) ↦
        ∑ p ∈ S, ‖fourierTransform2D (fbWaveletFilter σ normFn p) ω‖ ^ 2) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_fourierTransform2D
          (integrable_fbWaveletFilter hσ normFn a)).norm.pow 2).add ih
    exact (hlow.add hsum).congr fun ω ↦ (finiteFilterBankEnergy_def _ _ _ ω).symm
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR⟩
  obtain ⟨ω_min, hω_min, hmin⟩ := hcomp.exists_isMinOn hne hE_cont.continuousOn
  obtain ⟨ω_max, hω_max, hmax⟩ := hcomp.exists_isMaxOn hne hE_cont.continuousOn
  have hA_pos : 0 < E ω_min := by
    have hlow_pos : 0 < ‖fourierTransform2D (fbLowPassFilter σ) ω_min‖ ^ 2 := by
      rw [norm_sq_fourierTransform2D_fbLowPassFilter hσ ω_min, lowPassFourier_def]
      positivity
    have hle : ‖fourierTransform2D (fbLowPassFilter σ) ω_min‖ ^ 2 ≤ E ω_min := by
      dsimp only [E]
      rw [finiteFilterBankEnergy_def]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact lt_of_lt_of_le hlow_pos hle
  exact ⟨E ω_min, E ω_max, hA_pos, hmax hω_min, fun ω hω ↦ ⟨hmin hω, hmax hω⟩⟩

/-- Concrete benchmark passband frame theorem for the peak-normalised pyramidal Fourier–Bessel
filter bank with parameters `(M, K, \sigma) = (3, 8, 1)` on the passband disk `‖ω‖ ≤ 0.75 π`. -/
theorem isPassbandFilterBankFrame_pyramidal_benchmark :
    IsPassbandFilterBankFrame (fbLowPassFilter 1) (pyramidalFilterIndices 3 8)
      (fbPeakWaveletFilter 1) (Metric.closedBall 0 ((3 / 4 : ℝ) * π)) :=
  isPassbandFilterBankFrame_fbWaveletFilter zero_lt_one (pyramidalFilterIndices 3 8)
    peakNormConst (mul_nonneg (by norm_num) Real.pi_pos.le)

private lemma eq_polarVec2D_norm_arg (ω : EuclideanSpace ℝ (Fin 2)) :
    ω = MeasureTheory.polarVec2D ‖ω‖ (Complex.arg ((ω 0 : ℂ) + Complex.I * (ω 1 : ℂ))) := by
  set z : ℂ := (ω 0 : ℂ) + Complex.I * (ω 1 : ℂ)
  have hnorm : ‖z‖ = ‖ω‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, one_mul]
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring_nf
  have hre : ‖ω‖ * Real.cos (Complex.arg z) = ω 0 := by
    have hc := Complex.norm_mul_cos_arg z
    rw [hnorm] at hc
    simpa [z] using hc
  have him : ‖ω‖ * Real.sin (Complex.arg z) = ω 1 := by
    have hs := Complex.norm_mul_sin_arg z
    rw [hnorm] at hs
    simpa [z] using hs
  ext i
  fin_cases i
  · simp [MeasureTheory.polarVec2D_apply_zero, hre]
  · simp [MeasureTheory.polarVec2D_apply_one, him]

/-- High-frequency decay `finiteFilterBankEnergy ... ω → 0` along
`cocompact (EuclideanSpace ℝ (Fin 2))` for any finite Fourier–Bessel filter bank. -/
theorem tendsto_finiteFilterBankEnergy_fbWaveletFilter_atTop {σ : ℝ} (hσ : 0 < σ)
    (S : Finset (ℕ × ℕ)) (normFn : ℤ → ℕ → ℝ → ℝ) :
    Tendsto (finiteFilterBankEnergy (fbLowPassFilter σ) S (fbWaveletFilter σ normFn))
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  have hnorm_top : Tendsto (norm : EuclideanSpace ℝ (Fin 2) → ℝ)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    tendsto_norm_cocompact_atTop
  have hlow : Tendsto (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierTransform2D (fbLowPassFilter σ) ω‖ ^ 2)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    have hq : Tendsto (fun q : ℝ ↦ lowPassFourier σ q ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun q : ℝ ↦ σ ^ 2 * q ^ 2 / 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (sq_pos_of_pos hσ)).atTop_div_const
          zero_lt_two
      have hexp : Tendsto (fun q : ℝ ↦ lowPassFourier σ q) atTop (𝓝 0) := by
        refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).congr
          fun q ↦ ?_
        rw [lowPassFourier_def]
        simp [neg_div]
      simpa using hexp.pow 2
    refine (hq.comp hnorm_top).congr fun ω ↦ ?_
    exact (norm_sq_fourierTransform2D_fbLowPassFilter hσ ω).symm
  have hterm : ∀ p : ℕ × ℕ, Tendsto (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierTransform2D (fbWaveletFilter σ normFn p) ω‖ ^ 2)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := fun p ↦ by
    have hq : Tendsto (fun q : ℝ ↦
        (normFn (p.1 : ℤ) p.2 σ * radialFourierResponse (p.1 : ℤ) p.2 σ q) ^ 2)
        atTop (𝓝 0) := by
      have hmul := (tendsto_radialFourierResponse_atTop (p.1 : ℤ) p.2 σ).const_mul
        (normFn (p.1 : ℤ) p.2 σ)
      rw [mul_zero] at hmul
      simpa using hmul.pow 2
    refine (hq.comp hnorm_top).congr fun ω ↦ ?_
    dsimp only [Function.comp_apply]
    conv_rhs => rw [eq_polarVec2D_norm_arg ω]
    exact (norm_sq_fourierTransform2D_fbWaveletFilter_polar hσ normFn p (norm_nonneg ω) _).symm
  have hsum : Tendsto (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      ∑ p ∈ S, ‖fourierTransform2D (fbWaveletFilter σ normFn p) ω‖ ^ 2)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hterm a).add ih
  have htot := hlow.add hsum
  rw [add_zero] at htot
  exact htot

/-- No finite Fourier–Bessel filter bank forms a global frame on all of `ℝ²`, demonstrating why
a finite discrete filter bank requires a passband cutoff (such as `‖ω‖ ≤ 0.75 π`). -/
theorem not_isFiniteFilterBankFrame_fbWaveletFilter {σ : ℝ} (hσ : 0 < σ)
    (S : Finset (ℕ × ℕ)) (normFn : ℤ → ℕ → ℝ → ℝ) :
    ¬ IsFiniteFilterBankFrame (fbLowPassFilter σ) S (fbWaveletFilter σ normFn) := by
  rintro ⟨A, B, hA, _, hbd⟩
  have htend := tendsto_finiteFilterBankEnergy_fbWaveletFilter_atTop hσ S normFn
  obtain ⟨ω, hω⟩ := (htend.eventually (gt_mem_nhds hA)).exists
  exact hω.not_ge (hbd ω).1

end Papers.arxiv_2609_26537

end

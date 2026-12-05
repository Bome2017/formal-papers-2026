module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "VLSF Decoding with Reliability Guarantees over Correlated
   Noncoherent Fading Channels", arXiv:2604.16062 (v1), https://arxiv.org/abs/2604.16062.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_16062.RenyiPenalty

import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Asymptotic Szegő Limit of the Rényi Penalty and Equation (20) Erratum

This module formalizes Part 3 of Lemma 1 (`\label{lemma:renyi_penalty}`, Equations (20)–(21))
from Section 3.2 of `arXiv:2604.16062v1`:

1. **Power spectral density (`\label{eq:S_H_omega_def}`, Eq. (21))**:
   $S_H(\omega) = \frac{1 - \rho^2}{1 + \rho^2 - 2\rho \cos \omega}$ and its strict positivity for
   $\rho \in [0, 1)$.
2. **Exact tridiagonal continuant determinant**:
   exact determinant of $(1 - \rho^2) M_n$ via `Matrix.det_tridiagonalMatrix_eq_of_threeTerm` and
   its spectral factorization parameters $\alpha > 0$, $\beta \in [0, 1)$.
3. **Repaired asymptotic Szegő limit (`\label{eq:szego_limit}`, Eq. (20))**:
   for $r > 1$, $\rho \in [0, 1)$, and $\sigma_h^2 > \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$,
   $$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{Q_{H^n}}\left[L(H^n)^r\right] =
     \frac{1}{2} \int_{-\pi}^{\pi}
       \log \frac{(\sigma_h^2)^r S_H(\omega)^{1 - r}}{r \sigma_h^2 - (r - 1) S_H(\omega)}
       \frac{\mathrm{d}\omega}{2\pi},$$
   proved both for `gaussianFadingLikelihoodRatio` and for `fadingRNLikelihoodRatio` from Eq. (11).
4. **Formalized counterexamples to the printed Equation (20) numerator**:
   direct disproofs showing that the sequence $\frac{1}{n} \log \mathbb{E}_{Q_{H^n}}[L(H^n)^r]$
   does not converge to the printed integral `renyiSzegoLimitIntegralPaper` at $(r, \rho, \sigma_h)
   = (2, 0, 1)$ and at the correlated parameter point $(r, \rho, \sigma_h) = (2, \frac{1}{3},
   \sqrt{2})$.

## Main declarations

* `Papers.«arxiv-2604.16062».fadingSpectralDensity`,
  `Papers.«arxiv-2604.16062».renyiSzegoLimitIntegral`,
  `Papers.«arxiv-2604.16062».renyiSzegoLimitIntegralPaper`.
* `Papers.«arxiv-2604.16062».det_renyiFadingMatrix_of_two_le`,
  `Papers.«arxiv-2604.16062».renyiSzegoLimitIntegral_eq`,
  `Papers.«arxiv-2604.16062».tendsto_inv_nat_mul_log_gaussianRenyiMoment`,
  `Papers.«arxiv-2604.16062».tendsto_inv_nat_mul_log_fadingRNLikelihoodRatio_rpow`.
* `Papers.«arxiv-2604.16062».renyiSzegoLimitIntegral_two_zero_one`,
  `Papers.«arxiv-2604.16062».renyiSzegoLimitIntegralPaper_ne_correlated`,
  `Papers.«arxiv-2604.16062».not_tendsto_inv_nat_mul_log_gaussianRenyiMoment_paper_uncorrelated`,
  `Papers.«arxiv-2604.16062».not_tendsto_inv_nat_mul_log_gaussianRenyiMoment_paper_correlated`.

## Source correspondence

* `\label{lemma:renyi_penalty}`, `\label{eq:szego_limit}`, and `\label{eq:S_H_omega_def}` in
  `3_Main_Results.tex` (see `README.md#formalization-notes`
  Item 1).
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory Metric ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_16062

/-! ### 1. Power spectral density and Szegő limit integral definitions -/

section SzegoDefinitions

/-- Power spectral density $S_H(\omega) = \frac{1 - \rho^2}{1 + \rho^2 - 2\rho \cos \omega}$ of
the first-order Gauss–Markov fading process (`\label{eq:S_H_omega_def}`). -/
def fadingSpectralDensity (ρ ω : ℝ) : ℝ :=
  (1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos ω)

/-- For $b \in [0, 1)$ and $\omega \in \mathbb{R}$,
$(1 - b)^2 \le 1 + b^2 - 2 b \cos \omega$. -/
theorem sq_one_sub_le_one_add_sq_sub_two_mul_cos {b : ℝ} (hb₀ : 0 ≤ b) (ω : ℝ) :
    (1 - b) ^ 2 ≤ 1 + b ^ 2 - 2 * b * Real.cos ω := by
  have hcos : Real.cos ω ≤ 1 := Real.cos_le_one ω
  nlinarith

/-- For $b \in [0, 1)$ and $\omega \in \mathbb{R}$, $0 < 1 + b^2 - 2 b \cos \omega$. -/
theorem one_add_sq_sub_two_mul_cos_pos {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1) (ω : ℝ) :
    0 < 1 + b ^ 2 - 2 * b * Real.cos ω :=
  lt_of_lt_of_le (sq_pos_of_pos (by linarith))
    (sq_one_sub_le_one_add_sq_sub_two_mul_cos hb₀ ω)

/-- Strict positivity of `fadingSpectralDensity ρ ω` for $\rho \in [0, 1)$. -/
theorem fadingSpectralDensity_pos {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (ω : ℝ) :
    0 < fadingSpectralDensity ρ ω :=
  div_pos (by nlinarith) (one_add_sq_sub_two_mul_cos_pos hρ₀ hρ₁ ω)

/-- Repaired Szegő asymptotic limit integral for
$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{Q_{H^n}}[L(H^n)^r]$
(`\label{eq:szego_limit}`). -/
def renyiSzegoLimitIntegral (r ρ σ_h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
    Real.log (((σ_h ^ 2) ^ r * fadingSpectralDensity ρ ω ^ (1 - r)) /
      (r * σ_h ^ 2 - (r - 1) * fadingSpectralDensity ρ ω)))

/-- Printed Equation (20) integral in `arXiv:2604.16062v1` (`\label{eq:szego_limit}`). -/
def renyiSzegoLimitIntegralPaper (r ρ σ_h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
    Real.log ((r * σ_h ^ 2 * fadingSpectralDensity ρ ω) /
      (r * σ_h ^ 2 - (r - 1) * fadingSpectralDensity ρ ω)))

/-- Interior diagonal entry $A = r \sigma_h^2 (1 + \rho^2) - (r - 1)(1 - \rho^2)$ of
$(1 - \rho^2) M_n$. -/
def renyiTridiagDiag (r ρ σ_h : ℝ) : ℝ :=
  r * σ_h ^ 2 * (1 + ρ ^ 2) - (r - 1) * (1 - ρ ^ 2)

/-- Off-diagonal coupling parameter $B = r \sigma_h^2 \rho$ of $(1 - \rho^2) M_n$. -/
def renyiTridiagOffDiag (r ρ σ_h : ℝ) : ℝ :=
  r * σ_h ^ 2 * ρ

/-- Spectral factorization scale parameter $\alpha = (A + \sqrt{A^2 - 4 B^2}) / 2$. -/
def renyiSpectralAlpha (r ρ σ_h : ℝ) : ℝ :=
  (renyiTridiagDiag r ρ σ_h +
    Real.sqrt (renyiTridiagDiag r ρ σ_h ^ 2 - 4 * renyiTridiagOffDiag r ρ σ_h ^ 2)) / 2

/-- Spectral factorization root parameter $\beta = B / \alpha \in [0, 1)$. -/
def renyiSpectralBeta (r ρ σ_h : ℝ) : ℝ :=
  renyiTridiagOffDiag r ρ σ_h / renyiSpectralAlpha r ρ σ_h

/-- Nonnegativity of `renyiTridiagOffDiag` for $r > 1$ and $\rho \ge 0$. -/
theorem renyiTridiagOffDiag_nonneg {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) :
    0 ≤ renyiTridiagOffDiag r ρ σ_h := by
  rw [renyiTridiagOffDiag]
  have : 0 ≤ r := by linarith
  positivity

/-- Strict diagonal dominance $2 B < A$ under the feasibility condition Eq. (19). -/
theorem two_mul_renyiTridiagOffDiag_lt_diag {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₁ : ρ < 1)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    2 * renyiTridiagOffDiag r ρ σ_h < renyiTridiagDiag r ρ σ_h := by
  have ⟨hr0, h1ρ⟩ : 0 < r ∧ 0 < 1 - ρ := ⟨by linarith, by linarith⟩
  have h1 : ((r - 1) * (1 + ρ)) / (r * (1 - ρ)) < σ_h ^ 2 := by
    simpa [div_mul_div_comm] using hfeas
  have h2 : (r - 1) * (1 + ρ) < σ_h ^ 2 * (r * (1 - ρ)) := (div_lt_iff₀ (mul_pos hr0 h1ρ)).mp h1
  have h3 : 0 < (1 - ρ) * (r * σ_h ^ 2 * (1 - ρ) - (r - 1) * (1 + ρ)) :=
    mul_pos h1ρ (by linarith)
  rw [renyiTridiagOffDiag, renyiTridiagDiag]
  linarith

/-- Strict positivity of the spectral factorization scale $\alpha > 0$. -/
theorem renyiSpectralAlpha_pos {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    0 < renyiSpectralAlpha r ρ σ_h := by
  have hB := renyiTridiagOffDiag_nonneg hr hρ₀ (σ_h := σ_h)
  have hAB := two_mul_renyiTridiagOffDiag_lt_diag hr hρ₁ hfeas
  have hsqrt := Real.sqrt_nonneg
    (renyiTridiagDiag r ρ σ_h ^ 2 - 4 * renyiTridiagOffDiag r ρ σ_h ^ 2)
  rw [renyiSpectralAlpha]
  linarith

/-- Nonnegativity of the spectral factorization root $\beta \ge 0$. -/
theorem renyiSpectralBeta_nonneg {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    0 ≤ renyiSpectralBeta r ρ σ_h :=
  div_nonneg (renyiTridiagOffDiag_nonneg hr hρ₀) (renyiSpectralAlpha_pos hr hρ₀ hρ₁ hfeas).le

/-- Strict sub-unit bound $\beta < 1$ under the feasibility condition Eq. (19). -/
theorem renyiSpectralBeta_lt_one {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    renyiSpectralBeta r ρ σ_h < 1 := by
  have hB := renyiTridiagOffDiag_nonneg hr hρ₀ (σ_h := σ_h)
  have hAB := two_mul_renyiTridiagOffDiag_lt_diag hr hρ₁ hfeas
  have hα := renyiSpectralAlpha_pos hr hρ₀ hρ₁ hfeas
  have hsqrt : 0 < Real.sqrt (renyiTridiagDiag r ρ σ_h ^ 2 -
      4 * renyiTridiagOffDiag r ρ σ_h ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  rw [renyiSpectralBeta, div_lt_one hα, renyiSpectralAlpha]
  linarith

/-- Product identity $\alpha \beta = B$. -/
theorem renyiSpectralAlpha_mul_beta {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    renyiSpectralAlpha r ρ σ_h * renyiSpectralBeta r ρ σ_h = renyiTridiagOffDiag r ρ σ_h :=
  mul_div_cancel₀ _ (renyiSpectralAlpha_pos hr hρ₀ hρ₁ hfeas).ne'

/-- Quadratic spectral factorization identity $\alpha (1 + \beta^2) = A$. -/
theorem renyiSpectralAlpha_mul_one_add_sq_beta {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    renyiSpectralAlpha r ρ σ_h * (1 + renyiSpectralBeta r ρ σ_h ^ 2) =
      renyiTridiagDiag r ρ σ_h := by
  set A := renyiTridiagDiag r ρ σ_h
  set B := renyiTridiagOffDiag r ρ σ_h
  set α := renyiSpectralAlpha r ρ σ_h
  set β := renyiSpectralBeta r ρ σ_h
  have hB := renyiTridiagOffDiag_nonneg hr hρ₀ (σ_h := σ_h)
  have hAB := two_mul_renyiTridiagOffDiag_lt_diag hr hρ₁ hfeas
  have hα : 0 < α := renyiSpectralAlpha_pos hr hρ₀ hρ₁ hfeas
  have hsq : Real.sqrt (A ^ 2 - 4 * B ^ 2) ^ 2 = A ^ 2 - 4 * B ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hquad : α ^ 2 + B ^ 2 = α * A := by
    dsimp [α, renyiSpectralAlpha]
    nlinarith
  have hαβ : α * β = B := renyiSpectralAlpha_mul_beta hr hρ₀ hρ₁ hfeas
  have hmul : α * (α * (1 + β ^ 2)) = α * A := by
    calc α * (α * (1 + β ^ 2)) = α ^ 2 + (α * β) ^ 2 := by ring
      _ = α * A := by rw [hαβ, hquad]
  exact mul_left_cancel₀ hα.ne' hmul

end SzegoDefinitions

/-! ### 2. Exact tridiagonal continuant determinant and Szegő limit -/

section SzegoLimitProof

private lemma one_sub_sq_smul_fadingPrecisionMatrix_apply {n : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (i j : Fin n) :
    ((1 - ρ ^ 2) • fadingPrecisionMatrix n ρ) i j =
      (if (i : ℕ) = 0 then 1 - ρ ^ 2 else 1) * fadingUnitLower n ρ i j +
        if h : (i : ℕ) + 1 < n then (-ρ) * fadingUnitLower n ρ ⟨(i : ℕ) + 1, h⟩ j else 0 := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  rw [Matrix.smul_apply, smul_eq_mul, fadingPrecisionMatrix, Matrix.mul_apply, Finset.mul_sum]
  let g : Fin n → ℝ := fun k ↦
    fadingUnitLower n ρ k i * (if (k : ℕ) = 0 then 1 - ρ ^ 2 else 1) * fadingUnitLower n ρ k j
  have hterm : ∀ k : Fin n,
      (1 - ρ ^ 2) * (((fadingUnitLower n ρ)ᵀ * fadingInnovDiagInv n ρ) i k *
        fadingUnitLower n ρ k j) = g k := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [Matrix.transpose_apply, fadingInnovDiagInv, Matrix.diagonal_apply_eq, g]
      split_ifs
      · ring
      · have hcancel : (1 - ρ ^ 2) * (1 - ρ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ h1ρ
        linear_combination (fadingUnitLower n ρ k i * fadingUnitLower n ρ k j) * hcancel
    · intro l _ hlk
      simp [fadingInnovDiagInv, Matrix.diagonal_apply_ne _ hlk]
    · simp
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hii : fadingUnitLower n ρ i i = 1 := by simp
  have hgi : g i = (if (i : ℕ) = 0 then 1 - ρ ^ 2 else 1) * fadingUnitLower n ρ i j := by
    dsimp only [g]
    rw [hii, one_mul]
  rw [hgi]
  congr 1
  by_cases h : (i : ℕ) + 1 < n
  · simp only [h, ↓reduceDIte]
    let iSucc : Fin n := ⟨(i : ℕ) + 1, h⟩
    have hiSucc_ne : iSucc ≠ i := fun heq ↦ by
      have := congrArg Fin.val heq
      dsimp [iSucc] at this
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hiSucc_ne, Finset.mem_univ iSucc⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase iSucc, g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hk2 : k ≠ iSucc := (Finset.mem_erase.mp hk).1
      have hval : (k : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hk2 (Fin.ext hv)
      have hki0 : fadingUnitLower n ρ k i = 0 := by simp [fadingUnitLower_apply, hk1, hval]
      dsimp only [g]
      rw [hki0, zero_mul, zero_mul]
    rw [hzero, add_zero]
    have hiSucc_i : fadingUnitLower n ρ iSucc i = -ρ := by
      simp [fadingUnitLower_apply, hiSucc_ne, iSucc]
    dsimp only [g]
    rw [hiSucc_i]
    simp [iSucc]
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ i := (Finset.mem_erase.mp hk).1
    have hval : (k : ℕ) ≠ (i : ℕ) + 1 := by have := k.isLt; omega
    have hki0 : fadingUnitLower n ρ k i = 0 := by simp [fadingUnitLower_apply, hk1, hval]
    dsimp only [g]
    rw [hki0, zero_mul, zero_mul]

private lemma one_sub_sq_smul_renyiFadingMatrix_eq_tridiagonalMatrix {n : ℕ} (hn : 2 ≤ n)
    {r ρ σ_h : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_h ≠ 0) :
    (1 - ρ ^ 2) • renyiFadingMatrix n r ρ σ_h =
      Matrix.tridiagonalMatrix
        (fun _ ↦ -renyiTridiagOffDiag r ρ σ_h)
        (fun i ↦ if i = 0 ∨ i + 1 = n
          then renyiTridiagDiag r ρ σ_h - renyiTridiagOffDiag r ρ σ_h * ρ
          else renyiTridiagDiag r ρ σ_h)
        (fun _ ↦ -renyiTridiagOffDiag r ρ σ_h) n := by
  rw [renyiFadingMatrix_eq_add_smul r ρ hσ, inv_fadingCovMatrix n hρ₀ hρ₁, smul_add, smul_smul,
    smul_comm (1 - ρ ^ 2) (r * σ_h ^ 2)]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply,
    one_sub_sq_smul_fadingPrecisionMatrix_apply hρ₀ hρ₁ i j, Matrix.tridiagonalMatrix_apply]
  by_cases his : (i : ℕ) + 1 < n <;>
    simp only [his, ↓reduceDIte, smul_eq_mul, fadingUnitLower_apply, Fin.ext_iff, renyiTridiagDiag,
      renyiTridiagOffDiag]
  all_goals
    have := i.isLt
    have := j.isLt
    split_ifs <;> first | omega | ring

/-- Exact tridiagonal continuant determinant formula for $(1 - \rho^2) M_n$ when $n \ge 2$. -/
theorem det_one_sub_sq_smul_renyiFadingMatrix {n : ℕ} (hn : 2 ≤ n) {r ρ σ_h : ℝ} (hr : 1 < r)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    ((1 - ρ ^ 2) • renyiFadingMatrix n r ρ σ_h).det =
      renyiSpectralAlpha r ρ σ_h ^ n *
        ((1 - 2 * renyiSpectralBeta r ρ σ_h * ρ + renyiSpectralBeta r ρ σ_h ^ 2) +
          renyiSpectralBeta r ρ σ_h ^ 2 * (renyiSpectralBeta r ρ σ_h - ρ) ^ 2 *
            ∑ j ∈ Finset.range (n - 1), (renyiSpectralBeta r ρ σ_h ^ 2) ^ j) := by
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσ : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  set A := renyiTridiagDiag r ρ σ_h
  set B := renyiTridiagOffDiag r ρ σ_h
  set α := renyiSpectralAlpha r ρ σ_h
  set β := renyiSpectralBeta r ρ σ_h
  have hA : A = α * (1 + β ^ 2) := (renyiSpectralAlpha_mul_one_add_sq_beta hr hρ₀ hρ₁ hfeas).symm
  have hB : B = α * β := (renyiSpectralAlpha_mul_beta hr hρ₀ hρ₁ hfeas).symm
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, (β ^ 2) ^ j
  have hS_succ : ∀ k : ℕ, S (k + 1) = 1 + β ^ 2 * S k := fun k ↦ by
    dsimp [S]
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ', ← Finset.mul_sum]
    ring
  have hS_rec : ∀ k : ℕ, S (k + 2) = (1 + β ^ 2) * S (k + 1) - β ^ 2 * S k := fun k ↦ by
    rw [hS_succ (k + 1), hS_succ k]
    ring
  let v : ℕ → ℝ := fun k ↦ α ^ k * (S (k + 1) - β * ρ * S k)
  have hv_rec : ∀ k : ℕ, v (k + 2) = A * v (k + 1) - B ^ 2 * v k := fun k ↦ by
    dsimp [v]
    rw [hS_rec (k + 1), hS_rec k, hA, hB, pow_succ, pow_succ]
    ring
  let u : ℕ → ℝ := fun k ↦ if k < n then v k else v k - B * ρ * v (k - 1)
  rw [one_sub_sq_smul_renyiFadingMatrix_eq_tridiagonalMatrix hn hρ₀ hρ₁ hσ]
  have hdet := Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (a := fun _ ↦ -B)
    (b := fun i ↦ if i = 0 ∨ i + 1 = n then A - B * ρ else A)
    (c := fun _ ↦ -B) (u := u) (n := n)
    (by
      have h0 : 0 < n := by omega
      simp [u, h0, v, S])
    (fun _ ↦ by
      have h1 : 1 < n := by omega
      simp only [u, h1, ↓reduceIte, v, S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, pow_one, true_or, hA, hB]
      ring)
    (fun k hk ↦ by
      have hk0 : k < n := by omega
      have hk1 : k + 1 < n := by omega
      by_cases hk2 : k + 2 < n
      · have hnot : ¬ (k + 1 = 0 ∨ (k + 1) + 1 = n) := by omega
        dsimp only [u]
        simp only [hk2, hk1, hk0, hnot, ↓reduceIte]
        rw [hv_rec k]
        ring
      · have hor : k + 1 = 0 ∨ (k + 1) + 1 = n := Or.inr (by omega)
        dsimp only [u]
        simp only [hk2, hk1, hk0, hor, ↓reduceIte]
        rw [show k + 2 - 1 = k + 1 from rfl, hv_rec k]
        ring)
  rw [hdet]
  dsimp only [u]
  simp only [lt_irrefl, ↓reduceIte]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  dsimp [v]
  have hS1 : S (m + 1) = 1 + β ^ 2 * S m := hS_succ m
  have hS2 : S (m + 2) = 1 + β ^ 2 + β ^ 4 * S m := by
    rw [hS_succ (m + 1), hS1]
    ring
  rw [hS2, hS1, hB, pow_succ]
  ring

/-- Exact determinant formula for `renyiFadingMatrix n r ρ σ_h` when $n \ge 2$. -/
theorem det_renyiFadingMatrix_of_two_le {n : ℕ} (hn : 2 ≤ n) {r ρ σ_h : ℝ} (hr : 1 < r)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    (renyiFadingMatrix n r ρ σ_h).det =
      (renyiSpectralAlpha r ρ σ_h / (1 - ρ ^ 2)) ^ n *
        ((1 - 2 * renyiSpectralBeta r ρ σ_h * ρ + renyiSpectralBeta r ρ σ_h ^ 2) +
          renyiSpectralBeta r ρ σ_h ^ 2 * (renyiSpectralBeta r ρ σ_h - ρ) ^ 2 *
            ∑ j ∈ Finset.range (n - 1), (renyiSpectralBeta r ρ σ_h ^ 2) ^ j) := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have h1ρn : (1 - ρ ^ 2) ^ n ≠ 0 := pow_ne_zero n h1ρ
  have hdet := det_one_sub_sq_smul_renyiFadingMatrix hn hr hρ₀ hρ₁ hfeas
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff h1ρn, ← hdet, mul_comm]

/-- Asymptotic limit of
$\frac{1}{n} \log \mathrm{gaussianRenyiMomentClosedForm}(n, r, \rho, \sigma_h)$ as $n \to \infty$
in terms of $\alpha$. -/
theorem tendsto_inv_nat_mul_log_gaussianRenyiMomentClosedForm {r ρ σ_h : ℝ} (hr : 1 < r)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (gaussianRenyiMomentClosedForm n r ρ σ_h))
      Filter.atTop
      (nhds ((1 / 2 : ℝ) * (r * Real.log (σ_h ^ 2) - (r - 1) * Real.log (1 - ρ ^ 2) -
        Real.log (renyiSpectralAlpha r ρ σ_h)))) := by
  set α := renyiSpectralAlpha r ρ σ_h
  set β := renyiSpectralBeta r ρ σ_h
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hα : 0 < α := renyiSpectralAlpha_pos hr hρ₀ hρ₁ hfeas
  have hβ₀ : 0 ≤ β := renyiSpectralBeta_nonneg hr hρ₀ hρ₁ hfeas
  have hβ₁ : β < 1 := renyiSpectralBeta_lt_one hr hρ₀ hρ₁ hfeas
  let c : ℕ → ℝ := fun n ↦
    (1 - 2 * β * ρ + β ^ 2) + β ^ 2 * (β - ρ) ^ 2 * ∑ j ∈ Finset.range (n - 1), (β ^ 2) ^ j
  have hc_low : ∀ n : ℕ, (1 - β) ^ 2 ≤ c n := fun n ↦ by
    dsimp [c]
    have h1 : (1 - β) ^ 2 ≤ 1 - 2 * β * ρ + β ^ 2 := by nlinarith
    have h2 : 0 ≤ β ^ 2 * (β - ρ) ^ 2 * ∑ j ∈ Finset.range (n - 1), (β ^ 2) ^ j :=
      mul_nonneg (mul_nonneg (sq_nonneg β) (sq_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ pow_nonneg (sq_nonneg β) j)
    linarith
  have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
  let C_max : ℝ := (1 - 2 * β * ρ + β ^ 2) + β ^ 2 * (β - ρ) ^ 2 * (1 - β ^ 2)⁻¹
  have hc_high : ∀ n : ℕ, c n ≤ C_max := fun n ↦ by
    dsimp [c, C_max]
    have hgeom : ∑ j ∈ Finset.range (n - 1), (β ^ 2) ^ j ≤ (1 - β ^ 2)⁻¹ := by
      have hm := mul_neg_geom_sum (β ^ 2) (n - 1)
      have hpow : 0 ≤ (β ^ 2) ^ (n - 1) := pow_nonneg (sq_nonneg β) _
      have hle1 : (1 - β ^ 2) * ∑ j ∈ Finset.range (n - 1), (β ^ 2) ^ j ≤ 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1β2.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h1β2.ne', one_mul, mul_one] at hmul
    have hcoef : 0 ≤ β ^ 2 * (β - ρ) ^ 2 := mul_nonneg (sq_nonneg β) (sq_nonneg _)
    nlinarith
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦
    lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (hc_low n)
  have hinv_tendsto : Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ (one_div (n : ℝ)).symm
  have hlog_c_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (c n)) Filter.atTop (nhds 0) := by
    have hlow_t := hinv_tendsto.mul_const (Real.log ((1 - β) ^ 2))
    rw [zero_mul] at hlow_t
    have hhigh_t := hinv_tendsto.mul_const (Real.log C_max)
    rw [zero_mul] at hhigh_t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hhigh_t
      (Filter.Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_log (sq_pos_of_pos (by linarith)) (hc_low n)) (by positivity))
      (Filter.Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_log (hc_pos n) (hc_high n)) (by positivity))
  set L := (1 / 2 : ℝ) * (r * Real.log (σ_h ^ 2) - (r - 1) * Real.log (1 - ρ ^ 2) - Real.log α)
  have hev : (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (gaussianRenyiMomentClosedForm n r ρ σ_h))
      =ᶠ[Filter.atTop] fun n : ℕ ↦ L + (1 / (n : ℝ)) * (r / 2 * Real.log (1 - ρ ^ 2)) -
        (1 / 2 : ℝ) * ((1 / (n : ℝ)) * Real.log (c n)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : 0 < n := by omega
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hσn := pow_pos hσ2 n
    have h1ρ_pow := pow_pos h1ρ (n - 1)
    have hα_pow := pow_pos (div_pos hα h1ρ) n
    have hdet_M := det_renyiFadingMatrix_of_two_le hn hr hρ₀ hρ₁ hfeas
    have hdet_M_pos : 0 < (renyiFadingMatrix n r ρ σ_h).det := by
      rw [hdet_M]
      exact mul_pos hα_pow (hc_pos n)
    rw [gaussianRenyiMomentClosedForm, det_fadingCovMatrix hn_pos,
      Real.log_mul (Real.rpow_pos_of_pos (div_pos hσn h1ρ_pow) _).ne'
        (Real.rpow_pos_of_pos hdet_M_pos _).ne',
      Real.log_rpow (div_pos hσn h1ρ_pow), Real.log_rpow hdet_M_pos,
      Real.log_div hσn.ne' h1ρ_pow.ne', hdet_M, Real.log_mul hα_pow.ne' (hc_pos n).ne',
      Real.log_pow (σ_h ^ 2) n, Real.log_pow (1 - ρ ^ 2) (n - 1),
      Real.log_pow (α / (1 - ρ ^ 2)) n, Real.log_div hα.ne' h1ρ.ne',
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp only [L, c]
    field_simp [hn_ne]
    ring
  refine Filter.Tendsto.congr' hev.symm ?_
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ L + (1 / (n : ℝ)) * (r / 2 * Real.log (1 - ρ ^ 2)))
      Filter.atTop (nhds L) := by
    simpa using tendsto_const_nhds.add (hinv_tendsto.mul_const (r / 2 * Real.log (1 - ρ ^ 2)))
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 / (n : ℝ)) * Real.log (c n)))
      Filter.atTop (nhds 0) := by
    simpa using hlog_c_tendsto.const_mul (1 / 2 : ℝ)
  simpa using ht1.sub ht2

/-- For $b \in [0, 1)$,
$\int_{-\pi}^{\pi} \log(1 + b^2 - 2 b \cos \omega)\,\mathrm{d}\omega = 0$. -/
theorem intervalIntegral_log_one_add_sq_sub_two_mul_cos {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    ∫ ω in (-Real.pi)..Real.pi, Real.log (1 + b ^ 2 - 2 * b * Real.cos ω) = 0 := by
  have hnorm : ‖(b : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hb₀]
    exact hb₁
  have hca := circleAverage_log_norm_sub_const₀ hnorm
  rw [Real.circleAverage_def, smul_eq_mul,
    mul_eq_zero_iff_left (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))] at hca
  have hpt : ∀ ω : ℝ, Real.log (1 + b ^ 2 - 2 * b * Real.cos ω) =
      2 * Real.log ‖circleMap 0 1 ω - (b : ℂ)‖ := fun ω ↦ by
    have hnsq : Complex.normSq (circleMap 0 1 ω - (b : ℂ)) =
        1 + b ^ 2 - 2 * b * Real.cos ω := by
      calc Complex.normSq (circleMap 0 1 ω - (b : ℂ))
          = (Real.cos ω - b) * (Real.cos ω - b) + Real.sin ω * Real.sin ω := by
            simp [circleMap, Complex.normSq_apply]
        _ = (Real.sin ω ^ 2 + Real.cos ω ^ 2) + b ^ 2 - 2 * b * Real.cos ω := by ring
        _ = 1 + b ^ 2 - 2 * b * Real.cos ω := by rw [Real.sin_sq_add_cos_sq]
    rw [Complex.norm_def, hnsq, Real.log_sqrt (one_add_sq_sub_two_mul_cos_pos hb₀ hb₁ ω).le]
    ring
  have h0_2pi : ∫ ω in (0 : ℝ)..(2 * Real.pi), Real.log (1 + b ^ 2 - 2 * b * Real.cos ω) = 0 := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, hca, mul_zero]
  have hper : Function.Periodic (fun ω : ℝ ↦ Real.log (1 + b ^ 2 - 2 * b * Real.cos ω))
      (2 * Real.pi) := fun ω ↦ by
    simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [h1, h2] at hshift
  exact hshift.trans h0_2pi

private lemma renyiSpectralDenominator_eq {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) (ω : ℝ) :
    r * σ_h ^ 2 - (r - 1) * fadingSpectralDensity ρ ω =
      (renyiSpectralAlpha r ρ σ_h *
        (1 + renyiSpectralBeta r ρ σ_h ^ 2 - 2 * renyiSpectralBeta r ρ σ_h * Real.cos ω)) /
        (1 + ρ ^ 2 - 2 * ρ * Real.cos ω) := by
  have hDρ := (one_add_sq_sub_two_mul_cos_pos hρ₀ hρ₁ ω).ne'
  have hA := renyiSpectralAlpha_mul_one_add_sq_beta hr hρ₀ hρ₁ hfeas
  have hB := renyiSpectralAlpha_mul_beta hr hρ₀ hρ₁ hfeas
  rw [fadingSpectralDensity, eq_div_iff hDρ, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hDρ]
  calc r * σ_h ^ 2 * (1 + ρ ^ 2 - 2 * ρ * Real.cos ω) - (r - 1) * (1 - ρ ^ 2)
      = renyiTridiagDiag r ρ σ_h - 2 * renyiTridiagOffDiag r ρ σ_h * Real.cos ω := by
        dsimp [renyiTridiagDiag, renyiTridiagOffDiag]
        ring
    _ = renyiSpectralAlpha r ρ σ_h *
          (1 + renyiSpectralBeta r ρ σ_h ^ 2 - 2 * renyiSpectralBeta r ρ σ_h * Real.cos ω) := by
        rw [← hA, ← hB]
        ring

/-- Closed-form evaluation of `renyiSzegoLimitIntegral`. -/
theorem renyiSzegoLimitIntegral_eq {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    renyiSzegoLimitIntegral r ρ σ_h =
      (1 / 2 : ℝ) * (r * Real.log (σ_h ^ 2) - (r - 1) * Real.log (1 - ρ ^ 2) -
        Real.log (renyiSpectralAlpha r ρ σ_h)) := by
  set α := renyiSpectralAlpha r ρ σ_h
  set β := renyiSpectralBeta r ρ σ_h
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hα := renyiSpectralAlpha_pos hr hρ₀ hρ₁ hfeas
  have hβ₀ := renyiSpectralBeta_nonneg hr hρ₀ hρ₁ hfeas
  have hβ₁ := renyiSpectralBeta_lt_one hr hρ₀ hρ₁ hfeas
  set C := r * Real.log (σ_h ^ 2) - (r - 1) * Real.log (1 - ρ ^ 2) - Real.log α
  have hpt : ∀ ω : ℝ, Real.log (((σ_h ^ 2) ^ r * fadingSpectralDensity ρ ω ^ (1 - r)) /
        (r * σ_h ^ 2 - (r - 1) * fadingSpectralDensity ρ ω)) =
      (C + r * Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos ω)) -
        Real.log (1 + β ^ 2 - 2 * β * Real.cos ω) := fun ω ↦ by
    have hDρ := one_add_sq_sub_two_mul_cos_pos hρ₀ hρ₁ ω
    have hDβ := one_add_sq_sub_two_mul_cos_pos hβ₀ hβ₁ ω
    have hSH := fadingSpectralDensity_pos hρ₀ hρ₁ ω
    have hden_eq := renyiSpectralDenominator_eq hr hρ₀ hρ₁ hfeas ω
    have hden_pos : 0 < r * σ_h ^ 2 - (r - 1) * fadingSpectralDensity ρ ω := by
      rw [hden_eq]
      exact div_pos (mul_pos hα hDβ) hDρ
    rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hσ2 _) (Real.rpow_pos_of_pos hSH _)).ne'
      hden_pos.ne', Real.log_mul (Real.rpow_pos_of_pos hσ2 _).ne' (Real.rpow_pos_of_pos hSH _).ne',
      Real.log_rpow hσ2, Real.log_rpow hSH, hden_eq, Real.log_div (mul_pos hα hDβ).ne' hDρ.ne',
      Real.log_mul hα.ne' hDβ.ne', fadingSpectralDensity, Real.log_div h1ρ.ne' hDρ.ne']
    dsimp [C]
    ring
  have hcont_ρ : Continuous fun ω : ℝ ↦ Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos ω) :=
    Continuous.log (by fun_prop) fun ω ↦ (one_add_sq_sub_two_mul_cos_pos hρ₀ hρ₁ ω).ne'
  have hcont_β : Continuous fun ω : ℝ ↦ Real.log (1 + β ^ 2 - 2 * β * Real.cos ω) :=
    Continuous.log (by fun_prop) fun ω ↦ (one_add_sq_sub_two_mul_cos_pos hβ₀ hβ₁ ω).ne'
  have hint_ρ := (hcont_ρ.intervalIntegrable (μ := volume) (-Real.pi) Real.pi).const_mul r
  have hint_β := hcont_β.intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  rw [renyiSzegoLimitIntegral]
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hint_ρ) hint_β,
    intervalIntegral.integral_add intervalIntegrable_const hint_ρ,
    intervalIntegral.integral_const_mul, intervalIntegral_log_one_add_sq_sub_two_mul_cos hρ₀ hρ₁,
    intervalIntegral_log_one_add_sq_sub_two_mul_cos hβ₀ hβ₁, mul_zero, add_zero, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hpi, ← mul_assoc (2 * Real.pi)⁻¹, inv_mul_cancel₀ (by positivity)]
  ring

/-- **Lemma 1 Part 3 (repaired Equation (20), `\label{eq:szego_limit}`)**:
under $\sigma_h^2 > \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$ (`\label{eq:feasibility}`),
$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{Q_{H^n}}[L(H^n)^r] =
\mathrm{renyiSzegoLimitIntegral}(r, \rho, \sigma_h)$. -/
theorem tendsto_inv_nat_mul_log_gaussianRenyiMoment {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
        (∫ h, gaussianFadingLikelihoodRatio ρ σ_h h ^ r ∂(refFadingMeasure n σ_h)))
      Filter.atTop (nhds (renyiSzegoLimitIntegral r ρ σ_h)) := by
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσ : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  have heq : (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
      (∫ h, gaussianFadingLikelihoodRatio ρ σ_h h ^ r ∂(refFadingMeasure n σ_h))) =
      fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (gaussianRenyiMomentClosedForm n r ρ σ_h) := by
    ext n
    rw [integral_gaussianFadingLikelihoodRatio_rpow hρ₀ hρ₁ hσ
      (posDef_renyiFadingMatrix_of_lt n hr hρ₀ hρ₁ hfeas)]
  rw [heq, renyiSzegoLimitIntegral_eq hr hρ₀ hρ₁ hfeas]
  exact tendsto_inv_nat_mul_log_gaussianRenyiMomentClosedForm hr hρ₀ hρ₁ hfeas

/-- **Lemma 1 Part 3 (repaired Equation (20)) directly on the Eq. (11) Radon–Nikodym likelihood
ratio `fadingRNLikelihoodRatio`**. -/
theorem tendsto_inv_nat_mul_log_fadingRNLikelihoodRatio_rpow {r ρ σ_h : ℝ} (hr : 1 < r)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
        (∫ h, fadingRNLikelihoodRatio ρ (refFadingMeasure n σ_h) h ^ r ∂(refFadingMeasure n σ_h)))
      Filter.atTop (nhds (renyiSzegoLimitIntegral r ρ σ_h)) := by
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσ : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  have heq : (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
      (∫ h, fadingRNLikelihoodRatio ρ (refFadingMeasure n σ_h) h ^ r ∂(refFadingMeasure n σ_h))) =
      fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
        (∫ h, gaussianFadingLikelihoodRatio ρ σ_h h ^ r ∂(refFadingMeasure n σ_h)) := by
    ext n
    have hM := posDef_renyiFadingMatrix_of_lt n hr hρ₀ hρ₁ hfeas
    rw [integral_fadingRNLikelihoodRatio_refFadingMeasure_rpow hρ₀ hρ₁ hσ hM,
      integral_gaussianFadingLikelihoodRatio_rpow hρ₀ hρ₁ hσ hM]
  rw [heq]
  exact tendsto_inv_nat_mul_log_gaussianRenyiMoment hr hρ₀ hρ₁ hfeas

end SzegoLimitProof

/-! ### 3. Erratum analysis and disproofs of printed Equation (20) -/

section Equation20Erratum

/-- Closed-form evaluation of the printed Equation (20) integral
`renyiSzegoLimitIntegralPaper`. -/
theorem renyiSzegoLimitIntegralPaper_eq {r ρ σ_h : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    renyiSzegoLimitIntegralPaper r ρ σ_h =
      (1 / 2 : ℝ) * (Real.log (r * σ_h ^ 2) + Real.log (1 - ρ ^ 2) -
        Real.log (renyiSpectralAlpha r ρ σ_h)) := by
  set α := renyiSpectralAlpha r ρ σ_h
  set β := renyiSpectralBeta r ρ σ_h
  have hr0 : 0 < r := by linarith
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hα := renyiSpectralAlpha_pos hr hρ₀ hρ₁ hfeas
  have hβ₀ := renyiSpectralBeta_nonneg hr hρ₀ hρ₁ hfeas
  have hβ₁ := renyiSpectralBeta_lt_one hr hρ₀ hρ₁ hfeas
  set C := Real.log (r * σ_h ^ 2) + Real.log (1 - ρ ^ 2) - Real.log α
  have hpt : ∀ ω : ℝ, Real.log ((r * σ_h ^ 2 * fadingSpectralDensity ρ ω) /
        (r * σ_h ^ 2 - (r - 1) * fadingSpectralDensity ρ ω)) =
      C - Real.log (1 + β ^ 2 - 2 * β * Real.cos ω) := fun ω ↦ by
    have hDρ := one_add_sq_sub_two_mul_cos_pos hρ₀ hρ₁ ω
    have hDβ := one_add_sq_sub_two_mul_cos_pos hβ₀ hβ₁ ω
    have hSH := fadingSpectralDensity_pos hρ₀ hρ₁ ω
    have hden_eq := renyiSpectralDenominator_eq hr hρ₀ hρ₁ hfeas ω
    have hden_pos : 0 < r * σ_h ^ 2 - (r - 1) * fadingSpectralDensity ρ ω := by
      rw [hden_eq]
      exact div_pos (mul_pos hα hDβ) hDρ
    rw [Real.log_div (mul_pos (mul_pos hr0 hσ2) hSH).ne' hden_pos.ne',
      Real.log_mul (mul_pos hr0 hσ2).ne' hSH.ne', hden_eq,
      Real.log_div (mul_pos hα hDβ).ne' hDρ.ne', Real.log_mul hα.ne' hDβ.ne',
      fadingSpectralDensity, Real.log_div h1ρ.ne' hDρ.ne']
    dsimp [C]
    ring
  have hcont_β : Continuous fun ω : ℝ ↦ Real.log (1 + β ^ 2 - 2 * β * Real.cos ω) :=
    Continuous.log (by fun_prop) fun ω ↦ (one_add_sq_sub_two_mul_cos_pos hβ₀ hβ₁ ω).ne'
  rw [renyiSzegoLimitIntegralPaper]
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_β.intervalIntegrable _ _),
    intervalIntegral_log_one_add_sq_sub_two_mul_cos hβ₀ hβ₁, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hpi, ← mul_assoc (2 * Real.pi)⁻¹, inv_mul_cancel₀ (by positivity)]
  ring

/-- Exact difference between `renyiSzegoLimitIntegralPaper` and `renyiSzegoLimitIntegral`. -/
theorem renyiSzegoLimitIntegralPaper_sub_renyiSzegoLimitIntegral {r ρ σ_h : ℝ} (hr : 1 < r)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) :
    renyiSzegoLimitIntegralPaper r ρ σ_h - renyiSzegoLimitIntegral r ρ σ_h =
      (1 / 2 : ℝ) * (Real.log r - (r - 1) * Real.log (σ_h ^ 2) + r * Real.log (1 - ρ ^ 2)) := by
  have hr0 : 0 < r := by linarith
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  rw [renyiSzegoLimitIntegralPaper_eq hr hρ₀ hρ₁ hfeas,
    renyiSzegoLimitIntegral_eq hr hρ₀ hρ₁ hfeas, Real.log_mul hr0.ne' hσ2.ne']
  ring

/-- **Counterexample 1 to printed Equation (20) (`\label{eq:szego_limit}`)**:
at $(r, \rho, \sigma_h) = (2, 0, 1)$, `renyiSzegoLimitIntegral 2 0 1 = 0` whereas
`renyiSzegoLimitIntegralPaper 2 0 1 = (1 / 2) * Real.log 2 ≠ 0`. -/
theorem renyiSzegoLimitIntegral_two_zero_one :
    renyiSzegoLimitIntegral 2 0 1 = 0 ∧
      renyiSzegoLimitIntegralPaper 2 0 1 = (1 / 2 : ℝ) * Real.log 2 ∧
      renyiSzegoLimitIntegralPaper 2 0 1 ≠ renyiSzegoLimitIntegral 2 0 1 := by
  have hα : renyiSpectralAlpha 2 0 1 = 1 := by
    rw [renyiSpectralAlpha, renyiTridiagDiag, renyiTridiagOffDiag]
    norm_num
  have hrep : renyiSzegoLimitIntegral 2 0 1 = 0 := by
    rw [renyiSzegoLimitIntegral_eq (by norm_num) le_rfl (by norm_num) (by norm_num), hα]
    norm_num
  have hpap : renyiSzegoLimitIntegralPaper 2 0 1 = (1 / 2 : ℝ) * Real.log 2 := by
    rw [renyiSzegoLimitIntegralPaper_eq (by norm_num) le_rfl (by norm_num) (by norm_num), hα]
    norm_num
  refine ⟨hrep, hpap, ?_⟩
  rw [hpap, hrep]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- **Counterexample 2 to printed Equation (20) (`\label{eq:szego_limit}`)**:
at $(r, \rho, \sigma_h) = (2, \frac{1}{3}, \sqrt{2})$ with $0 < \rho < 1$,
`renyiSzegoLimitIntegralPaper 2 (1 / 3) (Real.sqrt 2) ≠
renyiSzegoLimitIntegral 2 (1 / 3) (Real.sqrt 2)`. -/
theorem renyiSzegoLimitIntegralPaper_ne_correlated :
    renyiSzegoLimitIntegralPaper 2 (1 / 3) (Real.sqrt 2) ≠
      renyiSzegoLimitIntegral 2 (1 / 3) (Real.sqrt 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfeas : (((2 : ℝ) - 1) / 2) * ((1 + 1 / 3) / (1 - 1 / 3)) < Real.sqrt 2 ^ 2 := by
    rw [hsq]
    norm_num
  have hdiff := renyiSzegoLimitIntegralPaper_sub_renyiSzegoLimitIntegral
    (by norm_num) (by norm_num) (by norm_num) hfeas
  rw [hsq] at hdiff
  intro heq
  rw [heq, sub_self, show (1 : ℝ) - (1 / 3 : ℝ) ^ 2 = 8 / 9 by norm_num] at hdiff
  have hlog_neg : Real.log (8 / 9 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- **Direct Disproof of Printed Equation (20) at $(r, \rho, \sigma_h) = (2, 0, 1)$**:
the limit $\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{Q_{H^n}}[L(H^n)^2]$ does not equal
the printed integral `renyiSzegoLimitIntegralPaper 2 0 1`. -/
theorem not_tendsto_inv_nat_mul_log_gaussianRenyiMoment_paper_uncorrelated :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
        (∫ h, fadingRNLikelihoodRatio 0 (refFadingMeasure n 1) h ^ (2 : ℝ)
          ∂(refFadingMeasure n 1)))
      Filter.atTop (nhds (renyiSzegoLimitIntegralPaper 2 0 1)) := by
  intro hpaper
  have htrue := tendsto_inv_nat_mul_log_fadingRNLikelihoodRatio_rpow
    (r := 2) (ρ := 0) (σ_h := 1) (by norm_num) le_rfl (by norm_num) (by norm_num)
  exact renyiSzegoLimitIntegral_two_zero_one.2.2 (tendsto_nhds_unique hpaper htrue)

/-- **Direct Disproof of Printed Equation (20) at Correlated Parameters
$(r, \rho, \sigma_h) = (2, \frac{1}{3}, \sqrt{2})$**:
with $0 < \rho < 1$ and strict feasibility $\sigma_h^2 = 2 > 1 = \frac{r - 1}{r}\frac{1 + \rho}
{1 - \rho}$, the limit $\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{Q_{H^n}}[L(H^n)^2]$ does
not equal the printed integral `renyiSzegoLimitIntegralPaper 2 (1 / 3) (Real.sqrt 2)`. -/
theorem not_tendsto_inv_nat_mul_log_gaussianRenyiMoment_paper_correlated :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log
        (∫ h, fadingRNLikelihoodRatio (1 / 3) (refFadingMeasure n (Real.sqrt 2)) h ^ (2 : ℝ)
          ∂(refFadingMeasure n (Real.sqrt 2))))
      Filter.atTop (nhds (renyiSzegoLimitIntegralPaper 2 (1 / 3) (Real.sqrt 2))) := by
  intro hpaper
  have hfeas : (((2 : ℝ) - 1) / 2) * ((1 + 1 / 3) / (1 - 1 / 3)) < Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have htrue := tendsto_inv_nat_mul_log_fadingRNLikelihoodRatio_rpow
    (r := 2) (ρ := 1 / 3) (σ_h := Real.sqrt 2) (by norm_num) (by norm_num) (by norm_num) hfeas
  exact renyiSzegoLimitIntegralPaper_ne_correlated (tendsto_nhds_unique hpaper htrue)

end Equation20Erratum

end Papers.arxiv_2604_16062

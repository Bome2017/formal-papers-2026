module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucija Nora Farkaš, Sebastian Morel Balbi,
   Hrvoje Štefančić, István Zoltán Kiss, Vinko Zlatić, "Variance of the $SIS$ Epidemic on
   Networks: A Diffusion Approximation", arXiv:2607.03300 (v1),
   https://arxiv.org/abs/2607.03300v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2607_03300.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# Susceptible-Centered Wedge Sensitivity and $k$-Regular Specialization

This module formalizes Section 3.2 (`sec:nabla-kappa`) and the analytical results of Section 3.3
(`sec:numerical`) of Farkaš, Morel Balbi, Štefančić, Kiss, and Zlatić, *Variance of the SIS
Epidemic on Networks: A Diffusion Approximation* (`arXiv:2607.03300v1`):

1. **PGF representation for pure $SI$ ($\gamma = 0$) dynamics**: exact susceptible degree
   distribution `siSusDegDist`, macroscopic susceptible fraction `siMacroS`, formal `r`-th PGF
   derivative `degreePGFDeriv`, termwise differentiation `hasDerivAt_degreePGFDeriv`, and
   identification `starFactor_si_pgf` of `κ_S^{(r)}` in terms of `degreePGF` and
   `degreePGFDeriv`.
2. **Exact $SI$ sensitivity $\partial \kappa_S^{(2)} / \partial \phi(S)$** (`eq:SecondApprox`):
   chain-rule derivative `hasDerivAt_κ2SI_chain`, inverse-function derivative
   `hasDerivAt_κ2SI_comp`, and vanishing derivatives with respect to $\phi([SI])$ and $\phi([SS])$.
3. **$k$-regular network specialization**: exact general evaluations `starFactor_kRegular_two`
   ($\kappa_S^{(2)} = 1 - k_0^{-1}$) and `starFactor_kRegular_three`
   ($\kappa_S^{(3)} = (1 - k_0^{-1})(1 - 2k_0^{-1})$) valid for arbitrary processes including
   $SIS$ and $SI$, `hasPartialDerivAt_starFactor2_kRegular`, and `starFactor_kRegular_deriv_zero`
   showing $\kappa_S^{(2)}(1 - 2\kappa_S^{(2)}) + \kappa_S^{(3)} = 0$, so
   $\partial \kappa_S^{(2)} / \partial \phi(S) = 0$ identically on $k$-regular graphs.
4. **Degree-resolved partial derivative $\partial \kappa_S^{(2)} / \partial \phi(S, k)$**:
   exact sensitivity formula `hasPartialDerivAt_starFactor2` valid for both $SI$ and $SIS$.
5. **Section 3.3 threshold scaling, empirical initial covariance properties, and non-vacuity**:
   relative threshold identity `hmfThreshold_kRegular`, centered fluctuations
   `centeredFluctuation`, symmetry and positive semidefiniteness (`sampleCov_isSymm`,
   `sampleCov_diag_nonneg`, `sampleCov_quadraticForm_nonneg`) of the sample fluctuation covariance,
   and `intended_domain_nonvacuity` on a 3-regular graph (`K_4`) and a heterogeneous degree
   distribution (`Bhet.det > 0`).

## Main declarations

- `Papers.arxiv_2607_03300.siSusDegDist`, `Papers.arxiv_2607_03300.siMacroS`,
  `Papers.arxiv_2607_03300.degreePGFDeriv`, `Papers.arxiv_2607_03300.hasDerivAt_degreePGFDeriv`,
  `Papers.arxiv_2607_03300.starFactor_si_pgf`.
- `Papers.arxiv_2607_03300.κ2SI`, `Papers.arxiv_2607_03300.κ3SI`,
  `Papers.arxiv_2607_03300.hasDerivAt_κ2SI_chain`,
  `Papers.arxiv_2607_03300.hasDerivAt_κ2SI_comp`.
- `Papers.arxiv_2607_03300.starFactor_kRegular_two`,
  `Papers.arxiv_2607_03300.starFactor_kRegular_three`,
  `Papers.arxiv_2607_03300.hasPartialDerivAt_starFactor2_kRegular`,
  `Papers.arxiv_2607_03300.starFactor_kRegular_deriv_zero`,
  `Papers.arxiv_2607_03300.hasDerivAt_κ2SI_kRegular`.
- `Papers.arxiv_2607_03300.hasPartialDerivAt_starFactor2`.
- `Papers.arxiv_2607_03300.hmfThreshold_kRegular`, `Papers.arxiv_2607_03300.sampleCov`,
  `Papers.arxiv_2607_03300.centeredFluctuation`,
  `Papers.arxiv_2607_03300.sampleCov_isSymm`, `Papers.arxiv_2607_03300.sampleCov_diag_nonneg`,
  `Papers.arxiv_2607_03300.intended_domain_nonvacuity`.

## Source correspondence

- `MainForSubmission.tex` (`arXiv:2607.03300v1`): Section 3.2
  (`sec:nabla-kappa`, lines 833–897, including Eq. `eq:SecondApprox`) and Section 3.3
  (`sec:numerical`, lines 919–970).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03300

open scoped Matrix

/-! ### Section 3.2: PGF Representation for the Pure $SI$ ($\gamma = 0$) Susceptible Distribution -/

/-- Conditional susceptible degree distribution `P(k | S) = P(k) ϑ^k / ψ(ϑ)` in the pure $SI$
(`γ = 0`) process parameterized by the non-transmission probability `ϑ`. -/
noncomputable def siSusDegDist (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) (k : ℕ) : ℝ :=
  P k * ϑ ^ k / degreePGF kMin kMax P ϑ

theorem siSusDegDist_def (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) (k : ℕ) :
    siSusDegDist kMin kMax P ϑ k = P k * ϑ ^ k / degreePGF kMin kMax P ϑ :=
  by simp only [siSusDegDist]

/-- When `ψ(ϑ) ≠ 0`, the conditional susceptible degree distribution `P(k | S)` sums to `1`
over `[kMin, kMax]`. -/
theorem sum_siSusDegDist {kMin kMax : ℕ} {P : ℕ → ℝ} {ϑ : ℝ}
    (hψ : degreePGF kMin kMax P ϑ ≠ 0) :
    ∑ k ∈ Finset.Icc kMin kMax, siSusDegDist kMin kMax P ϑ k = 1 := by
  simp only [siSusDegDist_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← degreePGF_def, mul_inv_cancel₀ hψ]

/-- Deterministic susceptible fraction `ϕ(S)(t) = ϕ(S)(0) ψ(ϑ(t))` in the pure $SI$ process. -/
def siMacroS (ϕS0 : ℝ) (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) : ℝ :=
  ϕS0 * degreePGF kMin kMax P ϑ

theorem siMacroS_def (ϕS0 : ℝ) (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) :
    siMacroS ϕS0 kMin kMax P ϑ = ϕS0 * degreePGF kMin kMax P ϑ :=
  by simp only [siMacroS]

/-- Formal `r`-th derivative `ψ^{(r)}(ϑ) = ∑_{k = kMin}^{kMax} P(k) (k)_r ϑ^{k - r}` of the
degree probability generating function `degreePGF`. -/
def degreePGFDeriv (r kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc kMin kMax, P k * (k.descFactorial r : ℝ) * ϑ ^ (k - r)

theorem degreePGFDeriv_def (r kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) :
    degreePGFDeriv r kMin kMax P ϑ =
      ∑ k ∈ Finset.Icc kMin kMax, P k * (k.descFactorial r : ℝ) * ϑ ^ (k - r) :=
  by simp only [degreePGFDeriv]

/-- The `0`-th derivative `degreePGFDeriv 0` coincides with `degreePGF`. -/
theorem degreePGFDeriv_zero (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) :
    degreePGFDeriv 0 kMin kMax P ϑ = degreePGF kMin kMax P ϑ := by
  rw [degreePGFDeriv_def, degreePGF_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private theorem hasDerivAt_degreePGFDeriv_term (r k : ℕ) (c ϑ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * (k.descFactorial r : ℝ) * x ^ (k - r))
      (c * (k.descFactorial (r + 1) : ℝ) * ϑ ^ (k - (r + 1))) ϑ := by
  by_cases hkr : k ≤ r
  · have hk0 : k - r = 0 := by omega
    have hklt : k < r + 1 := by omega
    simp only [hk0, pow_zero, mul_one, Nat.descFactorial_eq_zero_iff_lt.mpr hklt,
      Nat.cast_zero, mul_zero, zero_mul]
    exact hasDerivAt_const ϑ (c * (k.descFactorial r : ℝ))
  · push Not at hkr
    have hsub : k - r - 1 = k - (r + 1) := by omega
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (k - r))
        (((k - r : ℕ) : ℝ) * ϑ ^ (k - (r + 1))) ϑ := by
      simpa [hsub] using hasDerivAt_pow (k - r) ϑ
    refine (hpow.const_mul (c * (k.descFactorial r : ℝ))).congr_deriv ?_
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    ring

/-- The `(r + 1)`-st formal PGF derivative `degreePGFDeriv (r + 1)` is the exact real derivative
of `degreePGFDeriv r` at every `ϑ : ℝ`. -/
theorem hasDerivAt_degreePGFDeriv (r kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) :
    HasDerivAt (degreePGFDeriv r kMin kMax P) (degreePGFDeriv (r + 1) kMin kMax P ϑ) ϑ := by
  have hd := HasDerivAt.sum (u := Finset.Icc kMin kMax)
    (fun k _ ↦ hasDerivAt_degreePGFDeriv_term r k (P k) ϑ)
  rw [degreePGFDeriv_def (r + 1)]
  convert hd using 1
  ext x
  rw [degreePGFDeriv_def]
  simp

/-- In the pure $SI$ process with joint susceptible degree measure `ϕ(S, k) = ϕ_{S,0} P(k) ϑ^k`,
the `r`-star motif factor (`r ≥ 1`) simplifies to `ψ(ϑ)^{r - 1} ψ^{(r)}(ϑ) / (ψ'(ϑ))^r`. -/
theorem starFactor_si_pgf {ϕS0 ϑ : ℝ} {kMin kMax r : ℕ} {P : ℕ → ℝ}
    (hϕ : ϕS0 ≠ 0) (hϑ : ϑ ≠ 0) (hψ1 : degreePGFDeriv 1 kMin kMax P ϑ ≠ 0) (hr : 1 ≤ r) :
    starFactor kMin kMax (fun k ↦ ϕS0 * P k * ϑ ^ k) r =
      (degreePGF kMin kMax P ϑ) ^ (r - 1) * degreePGFDeriv r kMin kMax P ϑ /
        (degreePGFDeriv 1 kMin kMax P ϑ) ^ r := by
  rw [starFactor_def]
  have hsum0 : ∑ k ∈ Finset.Icc kMin kMax, ϕS0 * P k * ϑ ^ k =
      ϕS0 * degreePGF kMin kMax P ϑ := by
    rw [degreePGF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum1 : ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * (ϕS0 * P k * ϑ ^ k) =
      (ϕS0 * ϑ) * degreePGFDeriv 1 kMin kMax P ϑ := by
    rw [degreePGFDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hkpow : ϑ ^ k = ϑ * ϑ ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
        rw [pow_succ']
      rw [Nat.descFactorial_one, hkpow]
      ring
  have hsumr : ∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial r : ℝ) * (ϕS0 * P k * ϑ ^ k) =
      (ϕS0 * ϑ ^ r) * degreePGFDeriv r kMin kMax P ϑ := by
    rw [degreePGFDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hrk : r ≤ k
    · have hkpow : ϑ ^ k = ϑ ^ r * ϑ ^ (k - r) := by
        conv_lhs => rw [← Nat.sub_add_cancel hrk]
        rw [pow_add, mul_comm]
      rw [hkpow]
      ring
    · push Not at hrk
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hrk]
  rw [hsum0, hsum1, hsumr, ← mul_div_assoc]
  have hr_split : ϕS0 ^ (r - 1) * ϕS0 = ϕS0 ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr]
    rw [pow_succ]
  have hden : ((ϕS0 * ϑ) * degreePGFDeriv 1 kMin kMax P ϑ) ^ r ≠ 0 :=
    pow_ne_zero r (mul_ne_zero (mul_ne_zero hϕ hϑ) hψ1)
  have hden2 : (degreePGFDeriv 1 kMin kMax P ϑ) ^ r ≠ 0 := pow_ne_zero r hψ1
  rw [div_eq_div_iff hden hden2]
  calc
    (ϕS0 * degreePGF kMin kMax P ϑ) ^ (r - 1) *
          ((ϕS0 * ϑ ^ r) * degreePGFDeriv r kMin kMax P ϑ) *
          (degreePGFDeriv 1 kMin kMax P ϑ) ^ r
        = (ϕS0 ^ (r - 1) * ϕS0) * ϑ ^ r * (degreePGF kMin kMax P ϑ) ^ (r - 1) *
            degreePGFDeriv r kMin kMax P ϑ * (degreePGFDeriv 1 kMin kMax P ϑ) ^ r := by
      rw [mul_pow]
      ring
    _ = ϕS0 ^ r * ϑ ^ r * (degreePGF kMin kMax P ϑ) ^ (r - 1) *
          degreePGFDeriv r kMin kMax P ϑ * (degreePGFDeriv 1 kMin kMax P ϑ) ^ r := by
      rw [hr_split]
    _ = (degreePGF kMin kMax P ϑ) ^ (r - 1) * degreePGFDeriv r kMin kMax P ϑ *
          ((ϕS0 * ϑ) * degreePGFDeriv 1 kMin kMax P ϑ) ^ r := by
      rw [mul_pow, mul_pow]
      ring

/-! ### Section 3.2: Exact $SI$ Derivative $\partial \kappa_S^{(2)} / \partial \phi(S)$ -/

/-- PGF expression `κ_S^{(2)}(ϑ) = ψ(ϑ) ψ''(ϑ) / (ψ'(ϑ))^2` for the susceptible two-star factor
in the pure $SI$ model. -/
noncomputable def κ2SI (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) : ℝ :=
  degreePGF kMin kMax P ϑ * degreePGFDeriv 2 kMin kMax P ϑ /
    (degreePGFDeriv 1 kMin kMax P ϑ) ^ 2

theorem κ2SI_def (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) :
    κ2SI kMin kMax P ϑ =
      degreePGF kMin kMax P ϑ * degreePGFDeriv 2 kMin kMax P ϑ /
        (degreePGFDeriv 1 kMin kMax P ϑ) ^ 2 :=
  by simp only [κ2SI]

/-- Agreement of `starFactor ... 2` with `κ2SI` in the pure $SI$ model. -/
theorem starFactor_si_pgf_two {ϕS0 ϑ : ℝ} {kMin kMax : ℕ} {P : ℕ → ℝ}
    (hϕ : ϕS0 ≠ 0) (hϑ : ϑ ≠ 0) (hψ1 : degreePGFDeriv 1 kMin kMax P ϑ ≠ 0) :
    starFactor kMin kMax (fun k ↦ ϕS0 * P k * ϑ ^ k) 2 = κ2SI kMin kMax P ϑ := by
  rw [starFactor_si_pgf hϕ hϑ hψ1 (by omega), κ2SI_def]
  simp

/-- PGF expression `κ_S^{(3)}(ϑ) = ψ(ϑ)^2 ψ'''(ϑ) / (ψ'(ϑ))^3` for the susceptible three-star
factor in the pure $SI$ model. -/
noncomputable def κ3SI (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) : ℝ :=
  (degreePGF kMin kMax P ϑ) ^ 2 * degreePGFDeriv 3 kMin kMax P ϑ /
    (degreePGFDeriv 1 kMin kMax P ϑ) ^ 3

theorem κ3SI_def (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) :
    κ3SI kMin kMax P ϑ =
      (degreePGF kMin kMax P ϑ) ^ 2 * degreePGFDeriv 3 kMin kMax P ϑ /
        (degreePGFDeriv 1 kMin kMax P ϑ) ^ 3 :=
  by simp only [κ3SI]

/-- Agreement of `starFactor ... 3` with `κ3SI` in the pure $SI$ model. -/
theorem starFactor_si_pgf_three {ϕS0 ϑ : ℝ} {kMin kMax : ℕ} {P : ℕ → ℝ}
    (hϕ : ϕS0 ≠ 0) (hϑ : ϑ ≠ 0) (hψ1 : degreePGFDeriv 1 kMin kMax P ϑ ≠ 0) :
    starFactor kMin kMax (fun k ↦ ϕS0 * P k * ϑ ^ k) 3 = κ3SI kMin kMax P ϑ := by
  rw [starFactor_si_pgf hϕ hϑ hψ1 (by omega), κ3SI_def]

/-- Derivative of `κ2SI` with respect to `ϑ`, factored as `(dϕ(S)/dϑ) * (∂κ_S^{(2)} / ∂ϕ(S))`
(Eq. `eq:SecondApprox` of `arXiv:2607.03300v1`). -/
theorem hasDerivAt_κ2SI_chain {ϕS0 ϑ : ℝ} {kMin kMax : ℕ} {P : ℕ → ℝ}
    (hϕ : ϕS0 ≠ 0) (hψ : degreePGF kMin kMax P ϑ ≠ 0)
    (hψ1 : degreePGFDeriv 1 kMin kMax P ϑ ≠ 0) :
    HasDerivAt (κ2SI kMin kMax P)
      ((ϕS0 * degreePGFDeriv 1 kMin kMax P ϑ) *
        ((1 / siMacroS ϕS0 kMin kMax P ϑ) *
          (κ2SI kMin kMax P ϑ * (1 - 2 * κ2SI kMin kMax P ϑ) + κ3SI kMin kMax P ϑ))) ϑ := by
  rw [siMacroS_def, κ2SI_def, κ3SI_def]
  have hfun : (fun x ↦ degreePGF kMin kMax P x * degreePGFDeriv 2 kMin kMax P x /
      (degreePGFDeriv 1 kMin kMax P x) ^ 2) = κ2SI kMin kMax P := by
    ext x
    exact (κ2SI_def kMin kMax P x).symm
  rw [← hfun]
  have hd0 : HasDerivAt (degreePGF kMin kMax P) (degreePGFDeriv 1 kMin kMax P ϑ) ϑ := by
    have h0 : degreePGF kMin kMax P = degreePGFDeriv 0 kMin kMax P := by
      ext x
      exact (degreePGFDeriv_zero kMin kMax P x).symm
    rw [h0]
    exact hasDerivAt_degreePGFDeriv 0 kMin kMax P ϑ
  have hd1 := hasDerivAt_degreePGFDeriv 1 kMin kMax P ϑ
  have hd2 := hasDerivAt_degreePGFDeriv 2 kMin kMax P ϑ
  refine ((hd0.mul hd2).div (hd1.pow 2) (pow_ne_zero 2 hψ1)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.reduceAdd, Nat.cast_ofNat]
  norm_num
  field_simp [hϕ, hψ, hψ1]
  ring

/-- Inverse-function form of Eq. `eq:SecondApprox`: if `g` locally inverts `ϑ ↦ siMacroS ϕS0 ... ϑ`
at `ϕS = siMacroS ϕS0 kMin kMax P ϑ`, then
`(κ2SI ∘ g)'(ϕS) = (1 / ϕS) * (κ_S^{(2)} * (1 - 2 κ_S^{(2)}) + κ_S^{(3)})`. -/
theorem hasDerivAt_κ2SI_comp {ϕS0 ϑ : ℝ} {kMin kMax : ℕ} {P : ℕ → ℝ} {g : ℝ → ℝ}
    (hϕ : ϕS0 ≠ 0) (hψ : degreePGF kMin kMax P ϑ ≠ 0)
    (hψ1 : degreePGFDeriv 1 kMin kMax P ϑ ≠ 0)
    (hg : HasDerivAt g ((ϕS0 * degreePGFDeriv 1 kMin kMax P ϑ)⁻¹) (siMacroS ϕS0 kMin kMax P ϑ))
    (hg_eq : g (siMacroS ϕS0 kMin kMax P ϑ) = ϑ) :
    HasDerivAt (κ2SI kMin kMax P ∘ g)
      ((1 / siMacroS ϕS0 kMin kMax P ϑ) *
        (κ2SI kMin kMax P ϑ * (1 - 2 * κ2SI kMin kMax P ϑ) + κ3SI kMin kMax P ϑ))
      (siMacroS ϕS0 kMin kMax P ϑ) := by
  have hκ := hasDerivAt_κ2SI_chain (ϕS0 := ϕS0) hϕ hψ hψ1
  rw [← hg_eq] at hκ
  refine (hκ.comp (siMacroS ϕS0 kMin kMax P ϑ) hg).congr_deriv ?_
  rw [hg_eq]
  have hne : ϕS0 * degreePGFDeriv 1 kMin kMax P ϑ ≠ 0 := mul_ne_zero hϕ hψ1
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- In the pure $SI$ parametrization, `κ_S^{(2)}` depends only on `ϕ(S)` and has zero partial
derivatives with respect to `ϕ([SI])` and `ϕ([SS])`
(`∂κ_S^{(2)} / ∂ϕ([SI]) = ∂κ_S^{(2)} / ∂ϕ([SS]) = 0`). -/
theorem hasDerivAt_κ2SI_const_halfEdge (kMin kMax : ℕ) (P : ℕ → ℝ) (g : ℝ → ℝ)
    (x : Fin 3 → ℝ) (b : Fin 3) (hb : b = 1 ∨ b = 2) :
    HasDerivAt (fun t : ℝ ↦ κ2SI kMin kMax P (g (Function.update x b t 0))) 0 (x b) := by
  have hfun : (fun t : ℝ ↦ κ2SI kMin kMax P (g (Function.update x b t 0))) =
      fun _ ↦ κ2SI kMin kMax P (g (x 0)) := by
    ext t
    rcases hb with rfl | rfl <;> simp [Function.update_of_ne]
  rw [hfun]
  exact hasDerivAt_const (x b) _

/-! ### Section 3.2 & 3.3: Exact $k$-Regular Graph Specialization -/

/-- For a degree distribution `P` supported at a single degree `k₀ ∈ [kMin, kMax]`,
`degreePGF kMin kMax P ϑ = P k₀ * ϑ ^ k₀`. -/
theorem degreePGF_single {kMin kMax k₀ : ℕ} {P : ℕ → ℝ} (hk₀ : k₀ ∈ Finset.Icc kMin kMax)
    (hP : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → P k = 0) (ϑ : ℝ) :
    degreePGF kMin kMax P ϑ = P k₀ * ϑ ^ k₀ := by
  rw [degreePGF_def]
  refine Finset.sum_eq_single k₀ ?_ ?_
  · intro k hk hne
    rw [hP k hk hne, zero_mul]
  · intro hnot
    exact False.elim (hnot hk₀)

/-- For a degree distribution `P` supported at a single degree `k₀ ∈ [kMin, kMax]`,
`degreePGFDeriv r kMin kMax P ϑ = P k₀ * (k₀)_r * ϑ ^ (k₀ - r)`. -/
theorem degreePGFDeriv_single {r kMin kMax k₀ : ℕ} {P : ℕ → ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hP : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → P k = 0)
    (ϑ : ℝ) :
    degreePGFDeriv r kMin kMax P ϑ = P k₀ * (k₀.descFactorial r : ℝ) * ϑ ^ (k₀ - r) := by
  rw [degreePGFDeriv_def]
  refine Finset.sum_eq_single k₀ ?_ ?_
  · intro k hk hne
    rw [hP k hk hne, zero_mul, zero_mul]
  · intro hnot
    exact False.elim (hnot hk₀)

private lemma sum_single {kMin kMax k₀ : ℕ} {ϕJoint : ℕ → ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hϕ : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → ϕJoint k = 0) :
    ∑ k ∈ Finset.Icc kMin kMax, ϕJoint k = ϕJoint k₀ :=
  Finset.sum_eq_single k₀ (fun k hk hne ↦ hϕ k hk hne) (fun h ↦ False.elim (h hk₀))

private lemma sum_weighted_single {kMin kMax k₀ : ℕ} {ϕJoint : ℕ → ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hϕ : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → ϕJoint k = 0)
    (w : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc kMin kMax, w k * ϕJoint k = w k₀ * ϕJoint k₀ :=
  Finset.sum_eq_single k₀ (fun k hk hne ↦ by rw [hϕ k hk hne, mul_zero])
    (fun h ↦ False.elim (h hk₀))

/-- General $k₀$-regular specialization of `starFactor kMin kMax ϕJoint 2`: for any joint
degree measure `ϕJoint` supported at a single degree `k₀ ∈ [kMin, kMax]` with `1 ≤ k₀` and
`ϕJoint k₀ ≠ 0` (valid for all processes including $SIS$ and $SI$),
`κ_S^{(2)} = 1 - k₀⁻¹`. -/
theorem starFactor_kRegular_two {kMin kMax k₀ : ℕ} {ϕJoint : ℕ → ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hϕ : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → ϕJoint k = 0)
    (hk1 : 1 ≤ k₀) (hϕk₀ : ϕJoint k₀ ≠ 0) :
    starFactor kMin kMax ϕJoint 2 = 1 - (k₀ : ℝ)⁻¹ := by
  have hs0 := sum_single hk₀ hϕ
  have hs1 := sum_weighted_single hk₀ hϕ (fun k ↦ (k : ℝ))
  have hs2 := sum_weighted_single hk₀ hϕ (fun k ↦ (k.descFactorial 2 : ℝ))
  have hk_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc2 : (k₀.descFactorial 2 : ℝ) = (k₀ : ℝ) * ((k₀ : ℝ) - 1) := by
    rcases eq_or_ne k₀ 1 with rfl | hk2
    · simp
    · have h1 : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k₀), Nat.cast_one]
      simp [Nat.descFactorial_succ, Nat.mul_comm, h1]
  rw [starFactor_def, hs0, hs1, hs2, hdesc2]
  norm_num
  field_simp [hϕk₀, hk_ne]

/-- General $k₀$-regular specialization of `starFactor kMin kMax ϕJoint 3` (valid for both $SIS$
and $SI$): `κ_S^{(3)} = (1 - k₀⁻¹) * (1 - 2 * k₀⁻¹)`. -/
theorem starFactor_kRegular_three {kMin kMax k₀ : ℕ} {ϕJoint : ℕ → ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hϕ : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → ϕJoint k = 0)
    (hk1 : 1 ≤ k₀) (hϕk₀ : ϕJoint k₀ ≠ 0) :
    starFactor kMin kMax ϕJoint 3 = (1 - (k₀ : ℝ)⁻¹) * (1 - 2 * (k₀ : ℝ)⁻¹) := by
  have hs0 := sum_single hk₀ hϕ
  have hs1 := sum_weighted_single hk₀ hϕ (fun k ↦ (k : ℝ))
  have hs3 := sum_weighted_single hk₀ hϕ (fun k ↦ (k.descFactorial 3 : ℝ))
  have hk_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc3 : (k₀.descFactorial 3 : ℝ) = (k₀ : ℝ) * ((k₀ : ℝ) - 1) * ((k₀ : ℝ) - 2) := by
    rcases eq_or_ne k₀ 1 with rfl | hk2
    · simp
    · rcases eq_or_ne k₀ 2 with rfl | hk3
      · norm_num [Nat.descFactorial_succ]
      · have h1 : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k₀), Nat.cast_one]
        have h2 : ((k₀ - 2 : ℕ) : ℝ) = (k₀ : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ k₀), Nat.cast_ofNat]
        have hnat : k₀.descFactorial 3 = k₀ * (k₀ - 1) * (k₀ - 2) := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
          ring
        rw [hnat, Nat.cast_mul, Nat.cast_mul, h1, h2]
  rw [starFactor_def, hs0, hs1, hs3, hdesc3]
  norm_num
  field_simp [hϕk₀, hk_ne]

/-- On a $k₀$-regular network (`1 ≤ k₀`), `κ2SI` equals `1 - k₀⁻¹`. -/
theorem κ2SI_kRegular {kMin kMax k₀ : ℕ} {P : ℕ → ℝ} {ϑ : ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hP : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → P k = 0)
    (hk1 : 1 ≤ k₀) (hPk₀ : P k₀ ≠ 0) (hϑ : ϑ ≠ 0) :
    κ2SI kMin kMax P ϑ = 1 - (k₀ : ℝ)⁻¹ := by
  have hψ1 : degreePGFDeriv 1 kMin kMax P ϑ ≠ 0 := by
    rw [degreePGFDeriv_single (r := 1) hk₀ hP, Nat.descFactorial_one]
    exact mul_ne_zero (mul_ne_zero hPk₀ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hϑ)
  rw [← starFactor_si_pgf_two (ϕS0 := 1) one_ne_zero hϑ hψ1]
  refine starFactor_kRegular_two hk₀
    (fun k hk hne ↦ by rw [hP k hk hne, mul_zero, zero_mul]) hk1 ?_
  simpa using mul_ne_zero hPk₀ (pow_ne_zero _ hϑ)

/-- Pure-$SI$ specialization of `starFactor_kRegular_two` for `ϕJoint k = ϕS0 * P k * ϑ ^ k`. -/
theorem starFactor_si_kRegular_two {ϕS0 ϑ : ℝ} {kMin kMax k₀ : ℕ} {P : ℕ → ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hP : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → P k = 0)
    (hk1 : 1 ≤ k₀) (hPk₀ : 0 < P k₀) (hϕ : ϕS0 ≠ 0) (hϑ : ϑ ≠ 0) :
    starFactor kMin kMax (fun k ↦ ϕS0 * P k * ϑ ^ k) 2 = 1 - (k₀ : ℝ)⁻¹ :=
  starFactor_kRegular_two hk₀ (fun k hk hne ↦ by rw [hP k hk hne, mul_zero, zero_mul]) hk1
    (mul_ne_zero (mul_ne_zero hϕ hPk₀.ne') (pow_ne_zero _ hϑ))

/-- On a $k₀$-regular network (`1 ≤ k₀`), `κ3SI` equals `(1 - k₀⁻¹) * (1 - 2 * k₀⁻¹)`. -/
theorem κ3SI_kRegular {kMin kMax k₀ : ℕ} {P : ℕ → ℝ} {ϑ : ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hP : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → P k = 0)
    (hk1 : 1 ≤ k₀) (hPk₀ : P k₀ ≠ 0) (hϑ : ϑ ≠ 0) :
    κ3SI kMin kMax P ϑ = (1 - (k₀ : ℝ)⁻¹) * (1 - 2 * (k₀ : ℝ)⁻¹) := by
  have hψ1 : degreePGFDeriv 1 kMin kMax P ϑ ≠ 0 := by
    rw [degreePGFDeriv_single (r := 1) hk₀ hP, Nat.descFactorial_one]
    exact mul_ne_zero (mul_ne_zero hPk₀ (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hϑ)
  rw [← starFactor_si_pgf_three (ϕS0 := 1) one_ne_zero hϑ hψ1]
  refine starFactor_kRegular_three hk₀
    (fun k hk hne ↦ by rw [hP k hk hne, mul_zero, zero_mul]) hk1 ?_
  simpa using mul_ne_zero hPk₀ (pow_ne_zero _ hϑ)

/-- On a $k₀$-regular network, the nonlinear combination `κ_S^{(2)} (1 - 2 κ_S^{(2)}) + κ_S^{(3)}`
vanishes identically, so the $\partial \kappa_S^{(2)} / \partial \phi(S)$ correction is zero. -/
theorem starFactor_kRegular_deriv_zero {kMin kMax k₀ : ℕ} {P : ℕ → ℝ} {ϑ : ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hP : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → P k = 0)
    (hk1 : 1 ≤ k₀) (hPk₀ : 0 < P k₀) (hϑ : ϑ ≠ 0) :
    κ2SI kMin kMax P ϑ * (1 - 2 * κ2SI kMin kMax P ϑ) + κ3SI kMin kMax P ϑ = 0 := by
  rw [κ2SI_kRegular hk₀ hP hk1 hPk₀.ne' hϑ, κ3SI_kRegular hk₀ hP hk1 hPk₀.ne' hϑ]
  ring

/-- Consequently, `HasDerivAt (κ2SI kMin kMax P) 0 ϑ` on any $k₀$-regular network. -/
theorem hasDerivAt_κ2SI_kRegular {kMin kMax k₀ : ℕ} {P : ℕ → ℝ} {ϑ : ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hP : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → P k = 0)
    (hk1 : 1 ≤ k₀) (hPk₀ : 0 < P k₀) (hϑ : ϑ ≠ 0) :
    HasDerivAt (κ2SI kMin kMax P) 0 ϑ := by
  have hk_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hψ : degreePGF kMin kMax P ϑ ≠ 0 := by
    rw [degreePGF_single hk₀ hP]
    exact mul_ne_zero hPk₀.ne' (pow_ne_zero _ hϑ)
  have hψ1 : degreePGFDeriv 1 kMin kMax P ϑ ≠ 0 := by
    rw [degreePGFDeriv_single (r := 1) hk₀ hP, Nat.descFactorial_one]
    exact mul_ne_zero (mul_ne_zero hPk₀.ne' hk_ne) (pow_ne_zero _ hϑ)
  refine (hasDerivAt_κ2SI_chain (ϕS0 := 1) one_ne_zero hψ hψ1).congr_deriv ?_
  rw [starFactor_kRegular_deriv_zero hk₀ hP hk1 hPk₀ hϑ, mul_zero, mul_zero]

/-! ### Section 3.2: Degree-Resolved Partial Derivative of `κ_S^{(2)}` -/

private theorem sum_mul_update_of_mem {α : Type*} [DecidableEq α] (s : Finset α)
    (w f : α → ℝ) {k : α} (hk : k ∈ s) (h : ℝ) :
    ∑ j ∈ s, w j * Function.update f k (f k + h) j = (∑ j ∈ s, w j * f j) + w k * h := by
  have h1 := Finset.add_sum_erase s (fun j ↦ w j * Function.update f k (f k + h) j) hk
  have h2 := Finset.add_sum_erase s (fun j ↦ w j * f j) hk
  have herase : ∑ j ∈ s.erase k, w j * Function.update f k (f k + h) j =
      ∑ j ∈ s.erase k, w j * f j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hne]
  rw [← h1, ← h2, herase, Function.update_self]
  ring

/-- Degree-resolved partial derivative of `κ_S^{(2)}` with respect to `ϕ(S, k)` (valid for both
$SI$ and $SIS$, Section 3.2 of `arXiv:2607.03300v1`):
`∂κ_S^{(2)} / ∂ϕ(S, k) = (κ_S^{(2)} / ϕ(S)) * (1 + k(k - 1) / ⟨k(k - 1) | S⟩ - 2k / ⟨k | S⟩)`. -/
theorem hasPartialDerivAt_starFactor2 {kMin kMax k : ℕ} {ϕJoint : ℕ → ℝ}
    (hk : k ∈ Finset.Icc kMin kMax)
    (hϕ : ∑ j ∈ Finset.Icc kMin kMax, ϕJoint j ≠ 0)
    (hdeg1 : (∑ j ∈ Finset.Icc kMin kMax, (j : ℝ) * ϕJoint j) /
      (∑ j ∈ Finset.Icc kMin kMax, ϕJoint j) ≠ 0)
    (hdeg2 : (∑ j ∈ Finset.Icc kMin kMax, (j.descFactorial 2 : ℝ) * ϕJoint j) /
      (∑ j ∈ Finset.Icc kMin kMax, ϕJoint j) ≠ 0) :
    let ϕS_total := ∑ j ∈ Finset.Icc kMin kMax, ϕJoint j
    let condDeg1 := (∑ j ∈ Finset.Icc kMin kMax, (j : ℝ) * ϕJoint j) / ϕS_total
    let condDeg2 :=
      (∑ j ∈ Finset.Icc kMin kMax, (j.descFactorial 2 : ℝ) * ϕJoint j) / ϕS_total
    HasDerivAt (fun h ↦ starFactor kMin kMax (Function.update ϕJoint k (ϕJoint k + h)) 2)
      ((starFactor kMin kMax ϕJoint 2 / ϕS_total) *
        (1 + (k.descFactorial 2 : ℝ) / condDeg2 - 2 * (k : ℝ) / condDeg1)) 0 := by
  dsimp only
  set A0 := ∑ j ∈ Finset.Icc kMin kMax, ϕJoint j
  set A1 := ∑ j ∈ Finset.Icc kMin kMax, (j : ℝ) * ϕJoint j
  set A2 := ∑ j ∈ Finset.Icc kMin kMax, (j.descFactorial 2 : ℝ) * ϕJoint j
  have hA1 : A1 ≠ 0 := fun h ↦ hdeg1 (by simp [A1, h])
  have hA2 : A2 ≠ 0 := fun h ↦ hdeg2 (by simp [A2, h])
  have hfun : (fun h ↦ starFactor kMin kMax (Function.update ϕJoint k (ϕJoint k + h)) 2) =
      fun h ↦ ((A0 + h) * (A2 + (k.descFactorial 2 : ℝ) * h)) / (A1 + (k : ℝ) * h) ^ 2 := by
    ext h
    rw [starFactor_def]
    have hs0 :
        ∑ j ∈ Finset.Icc kMin kMax, Function.update ϕJoint k (ϕJoint k + h) j = A0 + h := by
      simpa [A0] using
        sum_mul_update_of_mem (Finset.Icc kMin kMax) (fun _ ↦ (1 : ℝ)) ϕJoint hk h
    have hs1 : ∑ j ∈ Finset.Icc kMin kMax,
        (j : ℝ) * Function.update ϕJoint k (ϕJoint k + h) j = A1 + (k : ℝ) * h :=
      sum_mul_update_of_mem (Finset.Icc kMin kMax) (fun j ↦ (j : ℝ)) ϕJoint hk h
    have hs2 : ∑ j ∈ Finset.Icc kMin kMax,
        (j.descFactorial 2 : ℝ) * Function.update ϕJoint k (ϕJoint k + h) j =
          A2 + (k.descFactorial 2 : ℝ) * h :=
      sum_mul_update_of_mem (Finset.Icc kMin kMax) (fun j ↦ (j.descFactorial 2 : ℝ)) ϕJoint hk h
    rw [hs0, hs1, hs2]
    simp [mul_div_assoc]
  rw [hfun]
  have hd_A0 : HasDerivAt (fun h : ℝ ↦ A0 + h) 1 0 := (hasDerivAt_id 0).const_add A0
  have hd_A2 : HasDerivAt (fun h : ℝ ↦ A2 + (k.descFactorial 2 : ℝ) * h)
      (k.descFactorial 2 : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (k.descFactorial 2 : ℝ)).const_add A2
  have hd_A1 : HasDerivAt (fun h : ℝ ↦ A1 + (k : ℝ) * h) (k : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (k : ℝ)).const_add A1
  have hden0 : (A1 + (k : ℝ) * 0) ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 hA1
  refine ((hd_A0.mul hd_A2).div (hd_A1.pow 2) hden0).congr_deriv ?_
  rw [starFactor_def]
  change ((1 * (A2 + (k.descFactorial 2 : ℝ) * 0) + (A0 + 0) * (k.descFactorial 2 : ℝ)) *
        ((fun h ↦ A1 + (k : ℝ) * h) ^ 2) 0 -
      ((fun h ↦ A0 + h) * (fun h ↦ A2 + (k.descFactorial 2 : ℝ) * h)) 0 *
        (((2 : ℕ) : ℝ) * (A1 + (k : ℝ) * 0) ^ (2 - 1) * (k : ℝ))) /
      (((fun h ↦ A1 + (k : ℝ) * h) ^ 2) 0) ^ 2 =
    (A0 ^ (2 - 1) * (A2 / A1 ^ 2) / A0) *
      (1 + (k.descFactorial 2 : ℝ) / (A2 / A0) - 2 * (k : ℝ) / (A1 / A0))
  simp only [Pi.pow_apply, Pi.mul_apply, mul_zero, add_zero, Nat.cast_ofNat]
  norm_num
  field_simp [hϕ, hA1, hA2]

/-- On a $k₀$-regular network (`2 ≤ k₀`), the degree-resolved partial derivative
`∂κ_S^{(2)} / ∂ϕ(S, k₀)` vanishes unconditionally for both $SI$ and $SIS$. -/
theorem hasPartialDerivAt_starFactor2_kRegular {kMin kMax k₀ : ℕ} {ϕJoint : ℕ → ℝ}
    (hk₀ : k₀ ∈ Finset.Icc kMin kMax) (hϕ : ∀ k ∈ Finset.Icc kMin kMax, k ≠ k₀ → ϕJoint k = 0)
    (hk2 : 2 ≤ k₀) (hϕk₀ : ϕJoint k₀ ≠ 0) :
    HasDerivAt (fun h ↦ starFactor kMin kMax (Function.update ϕJoint k₀ (ϕJoint k₀ + h)) 2)
      0 0 := by
  have hs0 := sum_single hk₀ hϕ
  have hs1 := sum_weighted_single hk₀ hϕ (fun k ↦ (k : ℝ))
  have hs2 := sum_weighted_single hk₀ hϕ (fun k ↦ (k.descFactorial 2 : ℝ))
  have hk_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc2_ne : (k₀.descFactorial 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk2).ne'
  have hdeg1 : (∑ j ∈ Finset.Icc kMin kMax, (j : ℝ) * ϕJoint j) /
      (∑ j ∈ Finset.Icc kMin kMax, ϕJoint j) ≠ 0 := by
    rw [hs0, hs1, mul_div_cancel_right₀ _ hϕk₀]; exact hk_ne
  have hdeg2 : (∑ j ∈ Finset.Icc kMin kMax, (j.descFactorial 2 : ℝ) * ϕJoint j) /
      (∑ j ∈ Finset.Icc kMin kMax, ϕJoint j) ≠ 0 := by
    rw [hs0, hs2, mul_div_cancel_right₀ _ hϕk₀]; exact hdesc2_ne
  refine (hasPartialDerivAt_starFactor2 hk₀ (hs0 ▸ hϕk₀) hdeg1 hdeg2).congr_deriv ?_
  rw [hs0, hs1, hs2, mul_div_cancel_right₀ _ hϕk₀, mul_div_cancel_right₀ _ hϕk₀,
    div_self hdesc2_ne, mul_div_assoc, div_self hk_ne]
  ring

/-! ### Section 3.3: Threshold Scaling, Sample Covariance, and Intended-Domain Non-Vacuity -/

/-- Homogeneous mean-field relative distance from the epidemic threshold: on a $k$-regular network
with threshold $\beta_c = \gamma / k$, choosing $\beta k = 2 \gamma$ places the dynamics at
$\beta / \beta_c = 2$ (Section 3.3 of `arXiv:2607.03300v1`). -/
theorem hmfThreshold_kRegular {β βc γ : ℝ} {k : ℕ} (hγ : 0 < γ) (hk : 0 < (k : ℝ))
    (hβc : βc = γ / (k : ℝ)) (hβ : β * (k : ℝ) = 2 * γ) :
    β / βc = 2 := by
  have hβ_eq : β = 2 * γ / (k : ℝ) := eq_div_of_mul_eq hk.ne' hβ
  rw [hβ_eq, hβc, div_div_div_cancel_right₀ hk.ne', mul_div_cancel_right₀ 2 hγ.ne']

/-- Empirical sample covariance matrix `C(0) = (1 / N_r) ∑_r ξ_r ⊗ ξ_r` of initial fluctuation
vectors `ξ_r = √N (x_r(0) - x̄(0))` across `N_r = Fintype.card ι` stochastic realizations
(Section 3.3 of `arXiv:2607.03300v1`). -/
noncomputable def sampleCov {ι α : Type*} [Fintype ι] (ξ : ι → α → ℝ) : Matrix α α ℝ :=
  (1 / (Fintype.card ι : ℝ)) • ∑ r : ι, Matrix.vecMulVec (ξ r) (ξ r)

theorem sampleCov_def {ι α : Type*} [Fintype ι] (ξ : ι → α → ℝ) :
    sampleCov ξ = (1 / (Fintype.card ι : ℝ)) • ∑ r : ι, Matrix.vecMulVec (ξ r) (ξ r) :=
  by simp only [sampleCov]

/-- Centered initial fluctuation vector `ξ_r = √N • (x_r - (1 / N_r) ∑_q x_q)`. -/
noncomputable def centeredFluctuation {ι α : Type*} [Fintype ι] (N : ℝ) (x : ι → α → ℝ)
    (r : ι) (a : α) : ℝ :=
  Real.sqrt N * (x r a - (1 / (Fintype.card ι : ℝ)) * ∑ q : ι, x q a)

theorem centeredFluctuation_def {ι α : Type*} [Fintype ι] (N : ℝ) (x : ι → α → ℝ)
    (r : ι) (a : α) :
    centeredFluctuation N x r a =
      Real.sqrt N * (x r a - (1 / (Fintype.card ι : ℝ)) * ∑ q : ι, x q a) :=
  by simp only [centeredFluctuation]

/-- The sample fluctuation covariance matrix `sampleCov ξ` is symmetric. -/
theorem sampleCov_isSymm {ι α : Type*} [Fintype ι] (ξ : ι → α → ℝ) :
    (sampleCov ξ).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, sampleCov_def, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Every diagonal entry of `sampleCov ξ` is non-negative. -/
theorem sampleCov_diag_nonneg {ι α : Type*} [Fintype ι] (ξ : ι → α → ℝ) (a : α) :
    0 ≤ sampleCov ξ a a := by
  simp only [sampleCov_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (ξ r a)

/-- The sample covariance matrix `sampleCov ξ` is positive semidefinite:
`∑ a, ∑ b, v a * sampleCov ξ a b * v b ≥ 0` for every test vector `v`. -/
theorem sampleCov_quadraticForm_nonneg {ι α : Type*} [Fintype ι] [Fintype α]
    (ξ : ι → α → ℝ) (v : α → ℝ) :
    0 ≤ ∑ a : α, ∑ b : α, v a * sampleCov ξ a b * v b := by
  have hrewrite : ∑ a : α, ∑ b : α, v a * sampleCov ξ a b * v b =
      (1 / (Fintype.card ι : ℝ)) * ∑ r : ι, (∑ a : α, v a * ξ r a) ^ 2 := by
    simp only [sampleCov_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul, sq]
    conv_rhs =>
      rw [Finset.sum_comm]
      enter [2, a]
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hrewrite]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _

/-- Intended-domain non-vacuity witness on two canonical networks:
1. On the 3-regular complete graph `K_4 = ⊤` over `Fin 4` with non-absorbing `χ₀` (2 infected,
   2 susceptible) and `β = 1/2`, `γ = 1`: verifies 3-regularity (`k ≥ 3`), strictly positive
   `SI`/`SS`/`II` half-edge counts, `starFactor = 2/3 > 0`, a symmetric non-zero
   `totalDiffusionMatrix` with strictly positive diagonal variances and strictly positive `2 × 2`
   leading principal minor, and a non-zero positive-semidefinite `sampleCov` of centered
   fluctuations across two genuine `K_4` realizations (`x 1 + x 2 = 3 * x 0`) with strictly
   positive diagonal entries.
2. On an explicit heterogeneous degree distribution `Phet` over `[2, 4]` (`Phet(2) = Phet(4) = 1/2`)
   with `ϕShet = ϕIhet = (1/2) Phet`, `xHet = ![1/2, 1/2, 1]`, `kAvg = meanDegree 2 4 Phet = 3`,
   `κ2S = starFactor 2 4 ϕShet 2 = 7/9`, `κ3S = starFactor 2 4 ϕShet 3 = 4/9`, and
   `κ2I = starFactor 2 4 ϕIhet 2 = 7/9`: verifies normalization, moment consistency, strictly
   positive `totalDiffusionMatrix` diagonal entries, symmetry, and strictly positive determinant
   `0 < Bhet.det`. -/
theorem intended_domain_nonvacuity :
    let G : SimpleGraph (Fin 4) := ⊤
    let χ₀ : SisConfig (Fin 4) := fun i ↦ decide (i.val < 2)
    let P : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 0
    let β : ℝ := 1 / 2
    let γ : ℝ := 1
    let x₀ : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]
    let B := totalDiffusionMatrix β γ 3 (2 / 3) (2 / 9) (2 / 3) x₀
    let xSamples : Fin 2 → Fin 3 → ℝ := fun r ↦
      if r = 0 then ![1 / 2, 1, 1 / 2] else ![1 / 4, 3 / 4, 0]
    let C₀ := sampleCov (centeredFluctuation 4 xSamples)
    let Phet : ℕ → ℝ := fun k ↦ if k = 2 ∨ k = 4 then 1 / 2 else 0
    let ϕShet : ℕ → ℝ := fun k ↦ (1 / 2) * Phet k
    let ϕIhet : ℕ → ℝ := fun k ↦ (1 / 2) * Phet k
    let kAvgHet := meanDegree 2 4 Phet
    let κ2Shet := starFactor 2 4 ϕShet 2
    let κ3Shet := starFactor 2 4 ϕShet 3
    let κ2Ihet := starFactor 2 4 ϕIhet 2
    let xHet : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]
    let Bhet := totalDiffusionMatrix 1 1 kAvgHet κ2Shet κ3Shet κ2Ihet xHet
    G.IsRegularOfDegree 3 ∧
      0 < halfEdgeSI G χ₀ ∧
      0 < halfEdgeSS G χ₀ ∧
      0 < halfEdgeII G χ₀ ∧
      starFactor 3 3 (fun k ↦ (1 / 2) * P k * (1 : ℝ) ^ k) 2 = 2 / 3 ∧
      0 < starFactor 3 3 (fun k ↦ (1 / 2) * P k * (1 : ℝ) ^ k) 2 ∧
      B.IsSymm ∧
      0 < B 0 0 ∧
      0 < B 1 1 ∧
      0 < B 2 2 ∧
      0 < B 0 0 * B 1 1 - B 0 1 * B 1 0 ∧
      B ≠ 0 ∧
      C₀.IsSymm ∧
      0 < C₀ 0 0 ∧
      0 < C₀ 1 1 ∧
      0 < C₀ 2 2 ∧
      ∑ k ∈ Finset.Icc 2 4, Phet k = 1 ∧
      ∑ k ∈ Finset.Icc 2 4, ϕShet k = xHet 0 ∧
      ∑ k ∈ Finset.Icc (2 : ℕ) 4, (k : ℝ) * ϕShet k = xHet 1 + xHet 2 ∧
      0 < κ2Shet ∧
      0 < κ3Shet ∧
      0 < κ2Ihet ∧
      Bhet.IsSymm ∧
      0 < Bhet 0 0 ∧
      0 < Bhet 1 1 ∧
      0 < Bhet 2 2 ∧
      0 < Bhet.det := by
  dsimp only
  have hdeg_comp : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph (Fin 4)).neighborFinset v = Finset.univ.erase v := by
      ext x
      simp [ne_comm]
    rw [hnb]
    fin_cases v <;> decide
  have hinf_comp : ∀ i : Fin 4,
      infNeighbors (⊤ : SimpleGraph (Fin 4)) (fun j ↦ decide (j.val < 2)) i =
        (Finset.univ.filter (fun j : Fin 4 ↦
          j ≠ i ∧ decide (j.val < 2) = true)).card := by
    intro i
    rw [infNeighbors_def]
    congr 1
    ext j
    simp [ne_comm]
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := hdeg_comp
  have hSI : 0 < halfEdgeSI (⊤ : SimpleGraph (Fin 4)) (fun i ↦ decide (i.val < 2)) := by
    rw [halfEdgeSI_def]
    simp only [hinf_comp]
    decide
  have hSS : 0 < halfEdgeSS (⊤ : SimpleGraph (Fin 4)) (fun i ↦ decide (i.val < 2)) := by
    rw [halfEdgeSS_def]
    simp only [susNeighbors_def, hdeg_comp, hinf_comp]
    decide
  have hII : 0 < halfEdgeII (⊤ : SimpleGraph (Fin 4)) (fun i ↦ decide (i.val < 2)) := by
    rw [halfEdgeII_def]
    simp only [hinf_comp]
    decide
  have hκ : starFactor 3 3 (fun k ↦ (1 / 2) * (if k = 3 then (1 : ℝ) else 0) * (1 : ℝ) ^ k) 2 =
      2 / 3 := by
    have hspec := starFactor_si_kRegular_two (ϕS0 := 1 / 2) (ϑ := 1) (kMin := 3) (kMax := 3)
      (k₀ := 3) (P := fun k ↦ if k = 3 then 1 else 0)
      (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      (fun k _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (by omega) (by simp) (by norm_num) one_ne_zero
    rw [hspec]
    norm_num
  set B := totalDiffusionMatrix (1 / 2) 1 3 (2 / 3) (2 / 9) (2 / 3) ![1 / 2, 1, 1 / 2]
  have hB : ∀ a b : Fin 3, B a b = match a, b with
      | 0, 0 => 1 | 0, 1 => 1 / 3 | 0, 2 => 8 / 3
      | 1, 0 => 1 / 3 | 1, 1 => 37 / 9 | 1, 2 => -28 / 9
      | 2, 0 => 8 / 3 | 2, 1 => -28 / 9 | 2, 2 => 100 / 9 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [B, totalDiffusionMatrix_def, infectionDiffusionMatrix_apply,
        recoveryDiffusionMatrix_apply, ameMacroI_def, ameMacroII_def, Matrix.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hsymm : B.IsSymm := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hB]
  have hne : B ≠ 0 := by
    intro h0
    have h00 : B 0 0 = 0 := congr_fun (congr_fun h0 0) 0
    have h1 : B 0 0 = 1 := hB 0 0
    linarith
  set xSamples : Fin 2 → Fin 3 → ℝ := fun r ↦
    if r = 0 then ![1 / 2, 1, 1 / 2] else ![1 / 4, 3 / 4, 0]
  set C₀ := sampleCov (centeredFluctuation 4 xSamples)
  have hC₀_symm : C₀.IsSymm := sampleCov_isSymm _
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hC₀_diag : C₀ 0 0 = 1 / 16 ∧ C₀ 1 1 = 1 / 16 ∧ C₀ 2 2 = 1 / 4 := by
    dsimp only [C₀]
    rw [sampleCov_def]
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.vecMulVec_apply, centeredFluctuation_def, Fintype.card_fin, h4, xSamples]
    norm_num
  set Phet : ℕ → ℝ := fun k ↦ if k = 2 ∨ k = 4 then 1 / 2 else 0
  set ϕShet : ℕ → ℝ := fun k ↦ (1 / 2) * Phet k
  set ϕIhet : ℕ → ℝ := fun k ↦ (1 / 2) * Phet k
  have hIcc24 : (Finset.Icc 2 4 : Finset ℕ) = {2, 3, 4} := by decide
  have hPhet_sum : ∑ k ∈ Finset.Icc 2 4, Phet k = 1 := by
    rw [hIcc24]
    norm_num [Phet]
  have hϕShet_sum : ∑ k ∈ Finset.Icc 2 4, ϕShet k = (![1 / 2, 1 / 2, 1] : Fin 3 → ℝ) 0 := by
    rw [hIcc24]
    norm_num [ϕShet, Phet]
  have hϕShet_edge : ∑ k ∈ Finset.Icc (2 : ℕ) 4, (k : ℝ) * ϕShet k =
      (![1 / 2, 1 / 2, 1] : Fin 3 → ℝ) 1 + (![1 / 2, 1 / 2, 1] : Fin 3 → ℝ) 2 := by
    rw [hIcc24]
    norm_num [ϕShet, Phet]
  have hkAvgHet : meanDegree 2 4 Phet = 3 := by
    rw [meanDegree_def, hIcc24]
    norm_num [Phet]
  have hκ2Shet : starFactor 2 4 ϕShet 2 = 7 / 9 := by
    rw [starFactor_def, hIcc24]
    norm_num [ϕShet, Phet, Nat.descFactorial_succ]
  have hκ3Shet : starFactor 2 4 ϕShet 3 = 4 / 9 := by
    rw [starFactor_def, hIcc24]
    norm_num [ϕShet, Phet, Nat.descFactorial_succ]
  have hκ2Ihet : starFactor 2 4 ϕIhet 2 = 7 / 9 := by
    rw [starFactor_def, hIcc24]
    norm_num [ϕIhet, Phet, Nat.descFactorial_succ]
  set Bhet := totalDiffusionMatrix 1 1 (meanDegree 2 4 Phet) (starFactor 2 4 ϕShet 2)
    (starFactor 2 4 ϕShet 3) (starFactor 2 4 ϕIhet 2) ![1 / 2, 1 / 2, 1]
  have hBhet : ∀ a b : Fin 3, Bhet a b = match a, b with
      | 0, 0 => 1 | 0, 1 => 11 / 18 | 0, 2 => 23 / 9
      | 1, 0 => 11 / 18 | 1, 1 => 3 | 1, 2 => -10 / 9
      | 2, 0 => 23 / 9 | 2, 1 => -10 / 9 | 2, 2 => 92 / 9 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Bhet, hkAvgHet, hκ2Shet, hκ3Shet, hκ2Ihet, totalDiffusionMatrix_def,
        infectionDiffusionMatrix_apply, recoveryDiffusionMatrix_apply, ameMacroI_def,
        ameMacroII_def, Matrix.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] <;> norm_num
  have hBhet_symm : Bhet.IsSymm := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hBhet]
  have hBhet_det : 0 < Bhet.det := by
    rw [Matrix.det_fin_three]
    simp only [hBhet]
    norm_num
  refine ⟨hreg, ?_, ?_, ?_, hκ, ?_, hsymm, ?_, ?_, ?_, ?_, hne, hC₀_symm, ?_, ?_, ?_,
    hPhet_sum, hϕShet_sum, hϕShet_edge, ?_, ?_, ?_, hBhet_symm, ?_, ?_, ?_, hBhet_det⟩
  · convert hSI
  · convert hSS
  · convert hII
  · linarith
  · have := hB 0 0; linarith
  · have := hB 1 1; linarith
  · have := hB 2 2; linarith
  · have h00 : B 0 0 = 1 := hB 0 0
    have h11 : B 1 1 = 37 / 9 := hB 1 1
    have h01 : B 0 1 = 1 / 3 := hB 0 1
    have h10 : B 1 0 = 1 / 3 := hB 1 0
    rw [h00, h11, h01, h10]
    norm_num
  · linarith [hC₀_diag.1]
  · linarith [hC₀_diag.2.1]
  · linarith [hC₀_diag.2.2]
  · linarith
  · linarith
  · linarith
  · have := hBhet 0 0; linarith
  · have := hBhet 1 1; linarith
  · have := hBhet 2 2; linarith

end Papers.arxiv_2607_03300

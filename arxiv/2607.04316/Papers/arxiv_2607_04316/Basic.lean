module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Gaussian-Perron
   Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function",
   arXiv:2607.04316, https://arxiv.org/abs/2607.04316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv

/-!
# Section 1: The Completed $\xi$-Function, Logarithmic Decomposition, and Horizontal Force

This module formalizes Section 1 (`sec:Introduction` and `sec:Basic_Notation`, lines 71–284 of
`nRHD_8.tex`):

1. **Completed $\xi$-function factorization and archimedean term**:
   `xiArchimedeanTerm` ($A(s) = \frac{1}{s} + \frac{1}{s - 1} - \frac{1}{2}\log\pi +
   \frac{1}{2}\psi(s/2)$) and `riemannXi_eq_half_mul_Gamma_mul_riemannZeta`.
2. **Logarithmic derivative decompositions**:
   `logDeriv_riemannXi_eq_add_logDeriv_riemannZeta` (and the positive-real-part specialization
   `logDeriv_riemannXi_eq_add_logDeriv_riemannZeta_of_re_pos`), together with absolute convergence
   and the von Mangoldt Dirichlet series for $\zeta'/\zeta$ on $\mathrm{Re}(s) > 1$
   (`summable_vonMangoldt_div_cpow`, `logDeriv_riemannZeta_eq_neg_tsum`, and
   `logDeriv_riemannXi_eq_sub_tsum_of_one_lt_re`).
3. **Horizontal $\xi$-force and horizontal derivative of $\log|\xi|$**:
   `horizontalXiForce` ($B(s) = (\mathrm{Re}(s) - \frac{1}{2})\,\mathrm{Re}(\xi'/\xi)(s)$),
   `hasDerivAt_log_norm_riemannXi`, `deriv_log_norm_riemannXi`, and
   `horizontalXiForce_eq_mul_deriv_log_norm`.
4. **Reflection symmetries across the critical line**:
   `logDeriv_riemannXi_one_sub`, `logDeriv_riemannXi_conj`,
   `re_logDeriv_riemannXi_one_half_sub`, `horizontalXiForce_one_half_sub`,
   `horizontalXiForce_one_sub`, `horizontalXiForce_conj`, and `horizontalXiForce_critical_line`.

## Main declarations

- `Papers.arxiv_2607_04316.xiArchimedeanTerm`,
  `Papers.arxiv_2607_04316.xiArchimedeanTerm_def`
- `Papers.arxiv_2607_04316.riemannXi_eq_half_mul_Gamma_mul_riemannZeta`
- `Papers.arxiv_2607_04316.logDeriv_riemannXi_eq_add_logDeriv_riemannZeta`,
  `Papers.arxiv_2607_04316.logDeriv_riemannXi_eq_add_logDeriv_riemannZeta_of_re_pos`
- `Papers.arxiv_2607_04316.summable_vonMangoldt_div_cpow`,
  `Papers.arxiv_2607_04316.logDeriv_riemannZeta_eq_neg_tsum`,
  `Papers.arxiv_2607_04316.logDeriv_riemannXi_eq_sub_tsum_of_one_lt_re`
- `Papers.arxiv_2607_04316.horizontalXiForce`,
  `Papers.arxiv_2607_04316.horizontalXiForce_def`,
  `Papers.arxiv_2607_04316.hasDerivAt_log_norm_riemannXi`,
  `Papers.arxiv_2607_04316.deriv_log_norm_riemannXi`,
  `Papers.arxiv_2607_04316.horizontalXiForce_eq_mul_deriv_log_norm`
- `Papers.arxiv_2607_04316.logDeriv_riemannXi_one_sub`,
  `Papers.arxiv_2607_04316.logDeriv_riemannXi_conj`,
  `Papers.arxiv_2607_04316.re_logDeriv_riemannXi_one_half_sub`,
  `Papers.arxiv_2607_04316.horizontalXiForce_one_half_sub`

## Source correspondence

- `nRHD_8.tex`, Section 1 (`\label{sec:Introduction}` and
  `\label{sec:Basic_Notation}`):
  - Eq. (1): `riemannXi_eq_half_mul_Gamma_mul_riemannZeta`
  - Eq. (2) and Remark after Definition (Horizontal $\xi$-force):
    `hasDerivAt_log_norm_riemannXi`, `deriv_log_norm_riemannXi`,
    `horizontalXiForce_eq_mul_deriv_log_norm`
  - Eq. (3) and Eq. (7): `xiArchimedeanTerm`,
    `logDeriv_riemannXi_eq_add_logDeriv_riemannZeta`
  - Eq. (4): `summable_vonMangoldt_div_cpow`, `logDeriv_riemannZeta_eq_neg_tsum`
  - Definition (Horizontal $\xi$-force): `horizontalXiForce`
  - Remark: `logDeriv_riemannXi_one_sub`, `logDeriv_riemannXi_conj`,
    `re_logDeriv_riemannXi_one_half_sub`, `horizontalXiForce_one_half_sub`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_04316

open Complex Real Filter Topology
open scoped ArithmeticFunction ComplexConjugate

/-! ### 1. Completed $\xi$-function factorization and logarithmic derivative decomposition -/

/-- The archimedean contribution
$A(s) = \frac{1}{s} + \frac{1}{s - 1} - \frac{1}{2}\log\pi + \frac{1}{2}\psi(s/2)$
in the logarithmic derivative of the completed Riemann $\xi$-function. -/
noncomputable def xiArchimedeanTerm (s : ℂ) : ℂ :=
  1 / s + 1 / (s - 1) - 1 / 2 * (Real.log Real.pi : ℂ) + 1 / 2 * Complex.digamma (s / 2)

/-- Definitional unfolding of `xiArchimedeanTerm`. -/
theorem xiArchimedeanTerm_def (s : ℂ) :
    xiArchimedeanTerm s =
      1 / s + 1 / (s - 1) - 1 / 2 * (Real.log Real.pi : ℂ) + 1 / 2 * Complex.digamma (s / 2) :=
  rfl

/-- Explicit Gamma-zeta factorization
$\xi(s) = \frac{1}{2} s(s - 1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$
away from $s = 0$, $s = 1$, and the nonpositive even integers $s = -2n$. -/
theorem riemannXi_eq_half_mul_Gamma_mul_riemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsneg : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    riemannXi s =
      (1 / 2 : ℂ) * s * (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
        riemannZeta s := by
  rw [riemannXi_eq_mul_Gamma_mul_riemannZeta hs0 hs1 hsneg]
  have hgam : Complex.Gamma (1 + s / 2) = (s / 2) * Complex.Gamma (s / 2) := by
    rw [add_comm, Complex.Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)]
  rw [hgam]
  ring

/-- Logarithmic derivative decomposition $\frac{\xi'}{\xi}(s) = A(s) + \frac{\zeta'}{\zeta}(s)$
away from $s = 0$, $s = 1$, the poles $s = -2n$ ($n \in \mathbb{N}$) of $\Gamma(s/2)$, and
zeros of $\zeta$. -/
theorem logDeriv_riemannXi_eq_add_logDeriv_riemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hsneg : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannXi s = xiArchimedeanTerm s + logDeriv riemannZeta s := by
  have hG_ne : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero hsneg)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    exact Complex.exp_ne_zero _
  have hnhds : ∀ᶠ z in 𝓝 s, z ≠ 0 ∧ z ≠ 1 ∧ Complex.Gammaℝ z ≠ 0 := by
    have h0 : ∀ᶠ z in 𝓝 s, z ≠ 0 := isOpen_ne.mem_nhds hs0
    have h1 : ∀ᶠ z in 𝓝 s, z ≠ 1 := isOpen_ne.mem_nhds hs1
    have hG : ∀ᶠ z in 𝓝 s, (Complex.Gammaℝ z)⁻¹ ≠ 0 :=
      (isOpen_ne.preimage Complex.differentiable_Gammaℝ_inv.continuous).mem_nhds
        (inv_ne_zero hG_ne)
    filter_upwards [h0, h1, hG] with z hz0 hz1 hzG
    exact ⟨hz0, hz1, fun h ↦ hzG (by simp [h])⟩
  have heq : riemannXi =ᶠ[𝓝 s]
      fun z : ℂ ↦ ((1 / 2 : ℂ) * z * (z - 1)) * (Complex.Gammaℝ z * riemannZeta z) := by
    filter_upwards [hnhds] with z ⟨hz0, hz1, hzG⟩
    rw [riemannXi_eq_mul_completedRiemannZeta hz0 hz1]
    have hcomp : completedRiemannZeta z = Complex.Gammaℝ z * riemannZeta z := by
      rw [riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hzG]
    rw [hcomp]
  have hG_diff : DifferentiableAt ℂ Complex.Gammaℝ s := by
    have h := (Complex.differentiable_Gammaℝ_inv.differentiableAt (x := s)).inv (inv_ne_zero hG_ne)
    rwa [show (fun z ↦ (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ from
      funext fun z ↦ inv_inv _] at h
  have hζ_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hpoly_ne : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)
  have hGζ_ne : Complex.Gammaℝ s * riemannZeta s ≠ 0 := mul_ne_zero hG_ne hζ
  have hld_eq : logDeriv riemannXi s =
      logDeriv (fun z : ℂ ↦ ((1 / 2 : ℂ) * z * (z - 1)) * (Complex.Gammaℝ z * riemannZeta z)) s :=
    (logDeriv_congr_nhds heq).self_of_nhds
  have hpoly_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) * z * (z - 1)) s := by fun_prop
  have hld_poly : logDeriv (fun z : ℂ ↦ (1 / 2 : ℂ) * z * (z - 1)) s = 1 / s + 1 / (s - 1) := by
    have hd : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * z * (z - 1))
        ((1 / 2 : ℂ) * 1 * (s - 1) + (1 / 2 : ℂ) * s * 1) s :=
      (((hasDerivAt_id s).const_mul (1 / 2 : ℂ)).mul ((hasDerivAt_id s).sub_const 1))
    rw [logDeriv_apply, hd.deriv]
    field_simp [hs0, sub_ne_zero.mpr hs1]
  have hs2n : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := fun n h ↦ by
    apply hsneg n
    linear_combination h / 2
  change logDeriv riemannXi s = _
  rw [hld_eq]
  have hmul1 : logDeriv
      ((fun z : ℂ ↦ (1 / 2 : ℂ) * z * (z - 1)) *
        (fun z : ℂ ↦ Complex.Gammaℝ z * riemannZeta z)) s =
      logDeriv (fun z : ℂ ↦ (1 / 2 : ℂ) * z * (z - 1)) s +
        logDeriv (fun z : ℂ ↦ Complex.Gammaℝ z * riemannZeta z) s :=
    logDeriv_mul s hpoly_ne hGζ_ne hpoly_diff (hG_diff.mul hζ_diff)
  have hmul2 : logDeriv (Complex.Gammaℝ * riemannZeta) s =
      logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s :=
    logDeriv_mul s hG_ne hζ hG_diff hζ_diff
  change logDeriv ((fun z : ℂ ↦ (1 / 2 : ℂ) * z * (z - 1)) *
      (fun z : ℂ ↦ Complex.Gammaℝ z * riemannZeta z)) s = _
  rw [hmul1, hld_poly]
  change _ + logDeriv (Complex.Gammaℝ * riemannZeta) s = _
  rw [hmul2, Complex.logDeriv_Gammaℝ hs2n, xiArchimedeanTerm_def]
  ring

/-- Logarithmic derivative decomposition $\frac{\xi'}{\xi}(s) = A(s) + \frac{\zeta'}{\zeta}(s)$
on the open right half-plane $\mathrm{Re}(s) > 0$, away from $s = 1$ and zeros of $\zeta$. -/
theorem logDeriv_riemannXi_eq_add_logDeriv_riemannZeta_of_re_pos {s : ℂ} (hsre : 0 < s.re)
    (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannXi s = xiArchimedeanTerm s + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsre
  have hsneg : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact logDeriv_riemannXi_eq_add_logDeriv_riemannZeta hs0 hs1 hsneg hζ

/-! ### 2. Dirichlet series for $\zeta'/\zeta$ on $\mathrm{Re}(s) > 1$ -/

/-- Absolute summability of the von Mangoldt Dirichlet series
$\sum_{n=1}^\infty \Lambda(n) n^{-s}$ on the half-plane $\mathrm{Re}(s) > 1$. -/
theorem summable_vonMangoldt_div_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ (Λ n : ℂ) / (n : ℂ) ^ s := by
  refine (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · simp [LSeries.term_of_ne_zero hn]

/-- Dirichlet series representation $\frac{\zeta'}{\zeta}(s) = -\sum_{n=1}^\infty
\frac{\Lambda(n)}{n^s}$ for $\mathrm{Re}(s) > 1$. -/
theorem logDeriv_riemannZeta_eq_neg_tsum {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = -∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s := by
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hL : LSeries (fun n ↦ (Λ n : ℂ)) s = ∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s := by
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp [LSeries.term_of_ne_zero hn]
  rw [hL] at h
  rw [logDeriv_apply, h, neg_div, neg_neg]

/-- Combined decomposition $\frac{\xi'}{\xi}(s) = A(s) - \sum_{n=1}^\infty
\frac{\Lambda(n)}{n^s}$ for $\mathrm{Re}(s) > 1$. -/
theorem logDeriv_riemannXi_eq_sub_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannXi s = xiArchimedeanTerm s - ∑' n : ℕ, (Λ n : ℂ) / (n : ℂ) ^ s := by
  have hsre : 0 < s.re := zero_lt_one.trans hs
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  rw [logDeriv_riemannXi_eq_add_logDeriv_riemannZeta_of_re_pos hsre hs1 hζ,
    logDeriv_riemannZeta_eq_neg_tsum hs, sub_eq_add_neg]

/-! ### 3. Horizontal $\xi$-force and $\partial_\sigma \log|\xi(\sigma + it)|$ -/

/-- The horizontal $\xi$-force
$B(s) = \left(\mathrm{Re}(s) - \frac{1}{2}\right)\mathrm{Re}\frac{\xi'}{\xi}(s)$. -/
noncomputable def horizontalXiForce (s : ℂ) : ℝ :=
  (s.re - 1 / 2) * (logDeriv riemannXi s).re

/-- Definitional unfolding of `horizontalXiForce`. -/
theorem horizontalXiForce_def (s : ℂ) :
    horizontalXiForce s = (s.re - 1 / 2) * (logDeriv riemannXi s).re :=
  rfl

/-- Horizontal logarithmic-derivative identity
$\partial_\sigma \log|\xi(\sigma + it)| = \mathrm{Re}\frac{\xi'}{\xi}(\sigma + it)$
at every point where $\xi(\sigma + it) \ne 0$. -/
theorem hasDerivAt_log_norm_riemannXi {σ t : ℝ}
    (hξ : riemannXi ((σ : ℂ) + (t : ℂ) * I) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖riemannXi ((x : ℂ) + (t : ℂ) * I)‖)
      ((logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * I)).re) σ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set F : ℝ → ℂ := fun x ↦ riemannXi ((x : ℂ) + (t : ℂ) * I)
  set F' : ℂ := deriv riemannXi s
  have hξ_deriv : HasDerivAt (fun z : ℂ ↦ riemannXi (z + (t : ℂ) * I)) F' (σ : ℂ) := by
    have h1 := (differentiable_riemannXi.differentiableAt (x := s)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ ↦ z + (t : ℂ) * I) 1 (σ : ℂ) :=
      (hasDerivAt_id (σ : ℂ)).add_const ((t : ℂ) * I)
    have h := h1.comp (σ : ℂ) h2
    rw [mul_one] at h
    exact h
  have hF : HasDerivAt F F' σ := hξ_deriv.comp_ofReal
  have hre : HasDerivAt (fun x : ℝ ↦ (F x).re) F'.re σ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hF
  have him : HasDerivAt (fun x : ℝ ↦ (F x).im) F'.im σ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ hF
  have hnsq_eq : (fun x : ℝ ↦ Complex.normSq (F x)) =
      fun x : ℝ ↦ (F x).re * (F x).re + (F x).im * (F x).im := by
    ext x
    exact Complex.normSq_apply (F x)
  have hnsq : HasDerivAt (fun x : ℝ ↦ Complex.normSq (F x))
      (2 * ((F σ).re * F'.re + (F σ).im * F'.im)) σ := by
    rw [hnsq_eq]
    convert (hre.mul hre).add (him.mul him) using 1
    ring
  have hnsq_ne : Complex.normSq (F σ) ≠ 0 := (Complex.normSq_pos.mpr hξ).ne'
  have hlog_nsq : HasDerivAt (fun x : ℝ ↦ Real.log (Complex.normSq (F x)) / 2)
      ((logDeriv riemannXi s).re) σ := by
    have h1 := (hnsq.log hnsq_ne).div_const 2
    convert h1 using 1
    rw [logDeriv_apply, Complex.div_re]
    change (F'.re * (F σ).re / Complex.normSq (F σ) +
        F'.im * (F σ).im / Complex.normSq (F σ)) =
      (2 * ((F σ).re * F'.re + (F σ).im * F'.im) / Complex.normSq (F σ)) / 2
    ring
  have hfun_eq : (fun x : ℝ ↦ Real.log (Complex.normSq (F x)) / 2) =
      fun x : ℝ ↦ Real.log ‖riemannXi ((x : ℂ) + (t : ℂ) * I)‖ := by
    ext x
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  rwa [← hfun_eq]

/-- Derivative form of $\partial_\sigma \log|\xi(\sigma + it)| =
\mathrm{Re}\frac{\xi'}{\xi}(\sigma + it)$ wherever $\xi(\sigma + it) \ne 0$. -/
theorem deriv_log_norm_riemannXi {σ t : ℝ}
    (hξ : riemannXi ((σ : ℂ) + (t : ℂ) * I) ≠ 0) :
    deriv (fun x : ℝ ↦ Real.log ‖riemannXi ((x : ℂ) + (t : ℂ) * I)‖) σ =
      (logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * I)).re :=
  (hasDerivAt_log_norm_riemannXi hξ).deriv

/-- Force identity $B(\sigma + it) = (\sigma - \frac{1}{2})
\partial_\sigma \log|\xi(\sigma + it)|$ wherever $\xi(\sigma + it) \ne 0$. -/
theorem horizontalXiForce_eq_mul_deriv_log_norm {σ t : ℝ}
    (hξ : riemannXi ((σ : ℂ) + (t : ℂ) * I) ≠ 0) :
    horizontalXiForce ((σ : ℂ) + (t : ℂ) * I) =
      (σ - 1 / 2) * deriv (fun x : ℝ ↦ Real.log ‖riemannXi ((x : ℂ) + (t : ℂ) * I)‖) σ := by
  rw [horizontalXiForce_def, deriv_log_norm_riemannXi hξ]
  simp

/-! ### 4. Symmetry across the critical line -/

/-- Functional-equation symmetry $\frac{\xi'}{\xi}(1 - s) = -\frac{\xi'}{\xi}(s)$. -/
theorem logDeriv_riemannXi_one_sub (s : ℂ) :
    logDeriv riemannXi (1 - s) = -logDeriv riemannXi s := by
  have hfun : (fun z : ℂ ↦ riemannXi (1 - z)) = riemannXi := funext riemannXi_one_sub
  have hd : HasDerivAt (fun z : ℂ ↦ riemannXi (1 - z)) (deriv riemannXi (1 - s) * (-1)) s :=
    (differentiable_riemannXi.differentiableAt (x := 1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_sub 1)
  have hder : deriv riemannXi (1 - s) = -deriv riemannXi s := by
    have h3 := hd.deriv
    rw [hfun] at h3
    linear_combination h3
  rw [logDeriv_apply, logDeriv_apply, hder, riemannXi_one_sub, neg_div]

/-- Schwarz reflection symmetry
$\frac{\xi'}{\xi}(\overline{s}) = \overline{\frac{\xi'}{\xi}(s)}$. -/
theorem logDeriv_riemannXi_conj (s : ℂ) :
    logDeriv riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv riemannXi s) := by
  have hfun : (starRingEnd ℂ ∘ riemannXi ∘ starRingEnd ℂ) = riemannXi := by
    ext z
    simp [Function.comp_apply, riemannXi_conj]
  have hder : deriv riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannXi s) := by
    have h1 := congrFun (deriv_conj_conj (f := riemannXi)) (starRingEnd ℂ s)
    rw [hfun] at h1
    simpa [Function.comp_apply] using h1
  simp only [logDeriv_apply, hder, riemannXi_conj, map_div₀]

/-- Odd reflection symmetry across the critical line:
$\mathrm{Re}\frac{\xi'}{\xi}(\frac{1}{2} - x + it) =
-\mathrm{Re}\frac{\xi'}{\xi}(\frac{1}{2} + x + it)$. -/
theorem re_logDeriv_riemannXi_one_half_sub (x t : ℝ) :
    (logDeriv riemannXi (((1 / 2 - x : ℝ) : ℂ) + (t : ℂ) * I)).re =
      -(logDeriv riemannXi (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I)).re := by
  have hs : ((1 / 2 - x : ℝ) : ℂ) + (t : ℂ) * I =
      1 - starRingEnd ℂ (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hs, logDeriv_riemannXi_one_sub, logDeriv_riemannXi_conj]
  simp

/-- Even reflection symmetry of the horizontal $\xi$-force across the critical line:
$B(\frac{1}{2} - x + it) = B(\frac{1}{2} + x + it)$. -/
theorem horizontalXiForce_one_half_sub (x t : ℝ) :
    horizontalXiForce (((1 / 2 - x : ℝ) : ℂ) + (t : ℂ) * I) =
      horizontalXiForce (((1 / 2 + x : ℝ) : ℂ) + (t : ℂ) * I) := by
  rw [horizontalXiForce_def, horizontalXiForce_def, re_logDeriv_riemannXi_one_half_sub]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  ring

/-- Functional-equation invariance of the horizontal $\xi$-force: $B(1 - s) = B(s)$. -/
theorem horizontalXiForce_one_sub (s : ℂ) :
    horizontalXiForce (1 - s) = horizontalXiForce s := by
  rw [horizontalXiForce_def, horizontalXiForce_def, logDeriv_riemannXi_one_sub]
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re]
  ring

/-- Conjugation invariance of the horizontal $\xi$-force:
$B(\overline{s}) = B(s)$. -/
theorem horizontalXiForce_conj (s : ℂ) :
    horizontalXiForce (starRingEnd ℂ s) = horizontalXiForce s := by
  rw [horizontalXiForce_def, horizontalXiForce_def, logDeriv_riemannXi_conj]
  simp

/-- Vanishing of the horizontal $\xi$-force on the critical line:
$B(\frac{1}{2} + it) = 0$. -/
theorem horizontalXiForce_critical_line (t : ℝ) :
    horizontalXiForce ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
  rw [horizontalXiForce_def]
  simp [Complex.add_re, Complex.mul_re]

end Papers.arxiv_2607_04316

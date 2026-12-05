module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Juan Zhang, "Data-driven
   accelerated multigrid method for Riesz space fractional diffusion equations",
   arXiv:2610.27017v1, https://arxiv.org/abs/2610.27017. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BTTBSymbol.Spectral
public import Papers.arxiv_2610_27017.FractionalDiscretization

import Mathlib.Analysis.Analytic.Binomial

/-!
# Generating Symbols and Spectral Enclosures for Shifted Grünwald BTTB Matrices

Formalizes the univariate generating symbol $f_\gamma(\theta)$ of the shifted Grünwald matrices
$T_N^\gamma$, the bivariate symbols $f_{\gamma_1,\gamma_2}(\theta_1,\theta_2)$ and
$\widetilde{f}_{\gamma_1,\gamma_2}(\theta_1,\theta_2) = f_{\gamma_1}(\theta_2) +
\frac{\eta_2}{\eta_1} f_{\gamma_2}(\theta_1)$ associated with the zero-diffusion BTTB system
matrices $A_N$, evenness, continuity, $C^1([-\pi,\pi]^2)$ regularity, exact symbol range
$[0, 2^{\gamma_1+1} + \frac{\eta_2}{\eta_1} 2^{\gamma_2+1}]$, and extreme eigenvalue enclosures
from `Fde_arxiv.tex` (`arXiv:2610.27017v1`, Section 2), under
standard Lean axioms.

## Main declarations

1. **Univariate Generating Symbol**: `grunwaldSymbol`, `grunwaldSymbol_neg`,
   `grunwaldSymbol_nonneg`, `grunwaldSymbol_le`, `grunwaldSymbol_pi`, `contDiff_grunwaldSymbol`,
   and `realToeplitzSymbol_grunwaldSymbol` (`Matrix.realToeplitzSymbol N (grunwaldSymbol γ) =
   grunwaldMatrix N γ` via Abel–Poisson regularization and dominated convergence).
2. **Bivariate Symbols, Kronecker-Index Repair, and Spectral Enclosures**:
   - `zeroDiffusionSymbol`, `realBTTBSymbol_zeroDiffusionSymbol`,
     `realBTTBSymbol_zeroDiffusionSymbol_eq_reindex`: literal symbol
     $f_{\gamma_1}(\theta_1) + \eta_{\mathrm{ratio}} f_{\gamma_2}(\theta_2)$, its BTTB matrix
     $T_N^{\gamma_1} \otimes I_N + \eta_{\mathrm{ratio}} (I_N \otimes T_N^{\gamma_2})$, and
     `Equiv.prodComm` permutation similarity to `zeroDiffusionMatrix`.
   - `zeroDiffusionGeneratingSymbol`, `realBTTBSymbol_zeroDiffusionGeneratingSymbol`:
     coordinate-swapped symbol $f_{\gamma_1}(\theta_2) + \eta_{\mathrm{ratio}}
     f_{\gamma_2}(\theta_1)$ generating `zeroDiffusionMatrix` directly.
   - `realBTTBSymbol_zeroDiffusionSymbol_ne_zeroDiffusionMatrix`,
     `zeroDiffusionMatrix_ne_realBTTBSymbol_counterexample`: concrete intended-domain
     counterexample on $(0, 1)^2 \times (0, 1)$ at $N = 3$, $\gamma_1 = 5/4$, $\gamma_2 = 7/4$.
   - `bttbSymbol_eq_realBTTBSymbol_of_abs_even`, `bttbSymbol_eigenvalues_mem_Icc`,
     `realBTTBSymbol_zeroDiffusionSymbol_diag_eq`, `posDef_realBTTBSymbol_zeroDiffusionSymbol`,
     `realBTTBSymbol_zeroDiffusionSymbol_eigenvalues_mem_Icc`,
     `zeroDiffusionMatrix_eigenvalues_mem_Icc`.

## Source correspondence

- `Fde_arxiv.tex` (`arXiv:2610.27017v1`, Section 2):
  - Definitions 2.1–2.2: imported from
    `PaperLib.Analysis.Matrix.ToeplitzSymbol` and `PaperLib.Analysis.Matrix.BTTBSymbol.Basic`.
  - Lemma 2.2: `grunwaldSymbol`, `grunwaldSymbol_neg`,
    `realToeplitzSymbol_grunwaldSymbol`.
  - Theorem 2.1: `zeroDiffusionSymbol`, `realBTTBSymbol_zeroDiffusionSymbol`,
    `realBTTBSymbol_zeroDiffusionSymbol_eq_reindex`, `zeroDiffusionGeneratingSymbol`,
    `realBTTBSymbol_zeroDiffusionGeneratingSymbol`,
    `zeroDiffusionMatrix_ne_realBTTBSymbol_counterexample`.
  - Remark 2.1: `zeroDiffusionSymbol_abs`, `continuous_zeroDiffusionSymbol`,
    `zeroDiffusionGeneratingSymbol_abs`, `continuous_zeroDiffusionGeneratingSymbol`,
    `bttbSymbol_eq_realBTTBSymbol_of_abs_even`.
  - Lemma 2.3: `bttbSymbol_eigenvalues_mem_Icc`,
    `zeroDiffusionMatrix_eigenvalues_mem_Icc`,
    `realBTTBSymbol_zeroDiffusionSymbol_eigenvalues_mem_Icc`.

## Formalization Notes

- Statement discrepancy note on Theorem 2.1 (`\label{thm3.1}`, `Fde_arxiv.tex` lines 497–540):
  under Definition 2.2 (`\label{bttbdy}`, lines 397–410),
  $T_n^{(2)}(f) = \sum_{k_1,k_2} f_{[k_1,k_2]} J_{n_1}^{[k_1]} \otimes J_{n_2}^{[k_2]}$ maps
  $\theta_1$ to the left Kronecker factor and $\theta_2$ to the right Kronecker factor. Thus
  $f_{\gamma_1,\gamma_2}(\theta_1,\theta_2) = f_{\gamma_1}(\theta_1) + \frac{\eta_2}{\eta_1}
  f_{\gamma_2}(\theta_2)$ generates $T_N^{\gamma_1} \otimes I_N + \frac{\eta_2}{\eta_1} I_N
  \otimes T_N^{\gamma_2}$ (`realBTTBSymbol_zeroDiffusionSymbol`), whereas eq. (2.5) defines
  $A_N = I_N \otimes T_N^{\gamma_1} + \frac{\eta_2}{\eta_1} T_N^{\gamma_2} \otimes I_N$, whose
  generating symbol under Definition 2.2 is $f_{\gamma_1}(\theta_2) + \frac{\eta_2}{\eta_1}
  f_{\gamma_2}(\theta_1)$ (`realBTTBSymbol_zeroDiffusionGeneratingSymbol`). For $\gamma_1 \neq
  \gamma_2$ and $N \ge 3$ the two matrices are distinct
  (`zeroDiffusionMatrix_ne_realBTTBSymbol_counterexample`), while related by `Equiv.prodComm`
  coordinate-swap similarity (`realBTTBSymbol_zeroDiffusionSymbol_eq_reindex`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped BigOperators Kronecker Matrix Real Topology

namespace Papers.arxiv_2610_27017

/-! ### 1. Generating Symbol $f_\gamma(\theta)$ of Shifted Grünwald Matrices -/

section GrunwaldSymbol

/-- Univariate generating symbol
$f_\gamma(\theta) = -2^{\gamma+1} (\sin \frac{|\theta|}{2})^\gamma
\cos(|\theta|(1 - \frac{\gamma}{2}) + \frac{\gamma\pi}{2})$
of the shifted Grünwald matrix sequence $\{T_N^\gamma\}_{N \in \mathbb{N}}$. -/
noncomputable def grunwaldSymbol (γ θ : ℝ) : ℝ :=
  -2 ^ (γ + 1) * (Real.sin (|θ| / 2)) ^ γ *
    Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2)

/-- Definitional unfolding of `grunwaldSymbol`. -/
theorem grunwaldSymbol_def (γ θ : ℝ) :
    grunwaldSymbol γ θ =
      -2 ^ (γ + 1) * (Real.sin (|θ| / 2)) ^ γ *
        Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2) := by rfl

@[simp, grind =]
theorem grunwaldSymbol_apply (γ θ : ℝ) :
    grunwaldSymbol γ θ =
      -2 ^ (γ + 1) * (Real.sin (|θ| / 2)) ^ γ *
        Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2) := by rfl

/-- Evenness of `grunwaldSymbol`: $f_\gamma(-\theta) = f_\gamma(\theta)$. -/
theorem grunwaldSymbol_neg (γ θ : ℝ) :
    grunwaldSymbol γ (-θ) = grunwaldSymbol γ θ := by
  simp [abs_neg]

/-- `grunwaldSymbol` depends only on $|\theta|$. -/
theorem grunwaldSymbol_abs (γ θ : ℝ) :
    grunwaldSymbol γ |θ| = grunwaldSymbol γ θ := by
  simp [abs_abs]

/-- Value at $\theta = 0$: $f_\gamma(0) = 0$ for $\gamma \neq 0$. -/
theorem grunwaldSymbol_zero {γ : ℝ} (hγ : γ ≠ 0) :
    grunwaldSymbol γ 0 = 0 := by
  simp [Real.zero_rpow hγ]

/-- Value at $\theta = \pi$: $f_\gamma(\pi) = 2^{\gamma + 1}$. -/
theorem grunwaldSymbol_pi (γ : ℝ) :
    grunwaldSymbol γ Real.pi = 2 ^ (γ + 1) := by
  rw [grunwaldSymbol_def, abs_of_pos Real.pi_pos]
  have hangle : Real.pi * (1 - γ / 2) + γ * Real.pi / 2 = Real.pi := by ring
  rw [Real.sin_pi_div_two, Real.one_rpow, mul_one, hangle, Real.cos_pi]
  ring

/-- Global continuity of `grunwaldSymbol γ` for $\gamma > 0$. -/
theorem continuous_grunwaldSymbol {γ : ℝ} (hγ : 0 < γ) :
    Continuous (grunwaldSymbol γ) := by
  unfold grunwaldSymbol
  have hsin_pow : Continuous (fun θ : ℝ ↦ (Real.sin (|θ| / 2)) ^ γ) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (|θ| / 2)).rpow_const fun _ ↦ Or.inr hγ.le
  fun_prop

private noncomputable def grunwaldSymbolRight (γ θ : ℝ) : ℝ :=
  -2 ^ (γ + 1) * (Real.sin (θ / 2)) ^ γ * Real.cos (θ * (1 - γ / 2) + γ * Real.pi / 2)

private lemma contDiff_grunwaldSymbolRight {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    ContDiff ℝ 1 (grunwaldSymbolRight γ) := by
  have hγ1 : (1 : ℝ) ≤ γ := hγ.1.le
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ.1
  have hrpow : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ γ) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨Real.differentiable_rpow_const hγ1, ?_⟩
    have hderiv_eq : deriv (fun x : ℝ ↦ x ^ γ) = fun x : ℝ ↦ γ * x ^ (γ - 1) :=
      funext fun x ↦ Real.deriv_rpow_const x γ
    rw [hderiv_eq]
    exact continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hγ_sub.le)
  have h1 : ContDiff ℝ 1 (fun θ : ℝ ↦ (Real.sin (θ / 2)) ^ γ) :=
    hrpow.comp (Real.contDiff_sin.comp (contDiff_id.div_const 2))
  have h2 : ContDiff ℝ 1 (fun θ : ℝ ↦ Real.cos (θ * (1 - γ / 2) + γ * Real.pi / 2)) :=
    Real.contDiff_cos.comp
      ((contDiff_id.mul (contDiff_const : ContDiff ℝ 1 fun _ ↦ 1 - γ / 2)).add contDiff_const)
  exact (contDiff_const.mul h1).mul h2

private lemma deriv_grunwaldSymbolRight_zero {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    deriv (grunwaldSymbolRight γ) 0 = 0 := by
  have hγ1 : (1 : ℝ) ≤ γ := hγ.1.le
  have hγ_ne : γ ≠ 0 := by linarith [hγ.1]
  have hγ_sub_ne : γ - 1 ≠ 0 := by linarith [hγ.1]
  let u : ℝ → ℝ := fun θ ↦ (Real.sin (θ / 2)) ^ γ
  let v : ℝ → ℝ := fun θ ↦ Real.cos (θ * (1 - γ / 2) + γ * Real.pi / 2)
  have hu_diff : DifferentiableAt ℝ u 0 :=
    ((Real.differentiable_rpow_const hγ1).comp
      (Real.differentiable_sin.comp (differentiable_id.div_const 2))).differentiableAt
  have hv_diff : DifferentiableAt ℝ v 0 := by fun_prop
  have hu0 : u 0 = 0 := by simp [u, Real.zero_rpow hγ_ne]
  have hdu0 : deriv u 0 = 0 := by
    have hcomp : u = (fun x : ℝ ↦ x ^ γ) ∘ (fun θ : ℝ ↦ Real.sin (θ / 2)) := rfl
    rw [hcomp, deriv_comp 0 (Real.differentiable_rpow_const hγ1).differentiableAt
      (by fun_prop : DifferentiableAt ℝ (fun θ : ℝ ↦ Real.sin (θ / 2)) 0)]
    simp [Real.deriv_rpow_const, Real.zero_rpow hγ_sub_ne]
  have hfn : grunwaldSymbolRight γ = fun θ ↦ (-2 ^ (γ + 1)) * (u * v) θ := by
    ext θ
    simp [grunwaldSymbolRight, u, v, mul_assoc]
  rw [hfn, deriv_const_mul _ (hu_diff.mul hv_diff), deriv_mul hu_diff hv_diff, hdu0, hu0]
  ring

/-- Global $C^1$ regularity of `grunwaldSymbol γ` for $\gamma \in (1, 2)$. -/
theorem contDiff_grunwaldSymbol {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    ContDiff ℝ 1 (grunwaldSymbol γ) := by
  let fR := grunwaldSymbolRight γ
  let fL : ℝ → ℝ := fun θ ↦ fR (-θ)
  have hfR_c1 : ContDiff ℝ 1 fR := contDiff_grunwaldSymbolRight hγ
  have hfL_c1 : ContDiff ℝ 1 fL := hfR_c1.comp contDiff_neg
  have hfR_diff : Differentiable ℝ fR := hfR_c1.differentiable (by decide)
  have hfL_diff : Differentiable ℝ fL := hfL_c1.differentiable (by decide)
  have hfR_deriv_cont : Continuous (deriv fR) := (contDiff_one_iff_deriv.mp hfR_c1).2
  have hfL_deriv_cont : Continuous (deriv fL) := (contDiff_one_iff_deriv.mp hfL_c1).2
  have hdR0 : deriv fR 0 = 0 := deriv_grunwaldSymbolRight_zero hγ
  have hdL0 : deriv fL 0 = 0 := by
    have hcomp : fL = fR ∘ Neg.neg := rfl
    rw [hcomp, deriv_comp 0 (by simpa using hfR_diff.differentiableAt)
      differentiable_neg.differentiableAt, deriv_neg']
    simp [hdR0]
  have hval_nonneg : ∀ θ : ℝ, 0 ≤ θ → grunwaldSymbol γ θ = fR θ := fun θ hθ ↦ by
    simp [grunwaldSymbol, fR, grunwaldSymbolRight, abs_of_nonneg hθ]
  have hval_nonpos : ∀ θ : ℝ, θ ≤ 0 → grunwaldSymbol γ θ = fL θ := fun θ hθ ↦ by
    simp [grunwaldSymbol, fL, fR, grunwaldSymbolRight, abs_of_nonpos hθ]
  let d : ℝ → ℝ := fun θ ↦ if 0 ≤ θ then deriv fR θ else deriv fL θ
  have hd_cont : Continuous d := by
    refine continuous_if_le continuous_const continuous_id hfR_deriv_cont.continuousOn
      hfL_deriv_cont.continuousOn fun θ hθ ↦ ?_
    rw [← hθ, hdR0, hdL0]
  have hhasDeriv : ∀ θ : ℝ, HasDerivAt (grunwaldSymbol γ) (d θ) θ := by
    intro θ
    rcases lt_trichotomy 0 θ with hpos | rfl | hneg
    · have hEv : grunwaldSymbol γ =ᶠ[𝓝 θ] fR := by
        filter_upwards [eventually_ge_nhds hpos] with x hx
        exact hval_nonneg x hx
      have hd_eq : d θ = deriv fR θ := ite_eq_left hpos.le
      rw [hd_eq]
      exact (hfR_diff θ).hasDerivAt.congr_of_eventuallyEq hEv
    · have hd_eq : d 0 = 0 := by simp [d, hdR0]
      rw [hd_eq]
      have hR_within : HasDerivWithinAt (grunwaldSymbol γ) 0 (Set.Ici 0) 0 := by
        have h0 : HasDerivWithinAt fR 0 (Set.Ici 0) 0 := by
          simpa [hdR0] using (hfR_diff 0).hasDerivAt.hasDerivWithinAt
        exact h0.congr (fun x hx ↦ hval_nonneg x hx) (hval_nonneg 0 le_rfl)
      have hL_within : HasDerivWithinAt (grunwaldSymbol γ) 0 (Set.Iic 0) 0 := by
        have h0 : HasDerivWithinAt fL 0 (Set.Iic 0) 0 := by
          simpa [hdL0] using (hfL_diff 0).hasDerivAt.hasDerivWithinAt
        exact h0.congr (fun x hx ↦ hval_nonpos x hx) (hval_nonpos 0 le_rfl)
      have hunion : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := Set.Ici_union_Iic
      simpa [hunion, hasDerivWithinAt_univ] using hR_within.union hL_within
    · have hEv : grunwaldSymbol γ =ᶠ[𝓝 θ] fL := by
        filter_upwards [eventually_le_nhds hneg] with x hx
        exact hval_nonpos x hx
      have hd_eq : d θ = deriv fL θ := ite_eq_right (not_le.mpr hneg)
      rw [hd_eq]
      exact (hfL_diff θ).hasDerivAt.congr_of_eventuallyEq hEv
  rw [contDiff_one_iff_deriv]
  have hdiff : Differentiable ℝ (grunwaldSymbol γ) := fun θ ↦ (hhasDeriv θ).differentiableAt
  have hderiv_eq : deriv (grunwaldSymbol γ) = d := funext fun θ ↦ (hhasDeriv θ).deriv
  exact ⟨hdiff, hderiv_eq ▸ hd_cont⟩

/-- Nonnegativity of `grunwaldSymbol γ θ` on $[-\pi, \pi]$ for $\gamma \in (1, 2)$. -/
theorem grunwaldSymbol_nonneg {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    0 ≤ grunwaldSymbol γ θ := by
  rw [grunwaldSymbol_def]
  have habs : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ, abs_le.mpr hθ⟩
  have hsin_nonneg : 0 ≤ Real.sin (|θ| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [habs.1]) (by linarith [habs.2, Real.pi_pos])
  have hpow_nonneg : 0 ≤ (Real.sin (|θ| / 2)) ^ γ := Real.rpow_nonneg hsin_nonneg γ
  have h2_nonneg : 0 ≤ (2 : ℝ) ^ (γ + 1) := by positivity
  have hphi_lo : Real.pi / 2 ≤ |θ| * (1 - γ / 2) + γ * Real.pi / 2 := by
    have h1 : 0 ≤ |θ| * (1 - γ / 2) := mul_nonneg habs.1 (by linarith [hγ.2])
    nlinarith [hγ.1, Real.pi_pos]
  have hphi_hi : |θ| * (1 - γ / 2) + γ * Real.pi / 2 ≤ Real.pi := by
    have h1 : |θ| * (1 - γ / 2) ≤ Real.pi * (1 - γ / 2) :=
      mul_le_mul_of_nonneg_right habs.2 (by linarith [hγ.2])
    linarith
  have hcos_nonpos : Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hphi_lo (by linarith [Real.pi_pos])
  have hneg_cos : 0 ≤ -Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2) :=
    neg_nonneg.mpr hcos_nonpos
  have hmul : 0 ≤ 2 ^ (γ + 1) * (Real.sin (|θ| / 2)) ^ γ *
      (-Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2)) :=
    mul_nonneg (mul_nonneg h2_nonneg hpow_nonneg) hneg_cos
  linarith

/-- Sharp upper bound $f_\gamma(\theta) \le 2^{\gamma + 1}$ on $[-\pi, \pi]$ for
$\gamma \in (1, 2)$. -/
theorem grunwaldSymbol_le {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    grunwaldSymbol γ θ ≤ 2 ^ (γ + 1) := by
  rw [grunwaldSymbol_def]
  have habs : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ, abs_le.mpr hθ⟩
  have hsin_nonneg : 0 ≤ Real.sin (|θ| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [habs.1]) (by linarith [habs.2, Real.pi_pos])
  have hsin_le_one : Real.sin (|θ| / 2) ≤ 1 := Real.sin_le_one _
  have hpow_le_one : (Real.sin (|θ| / 2)) ^ γ ≤ 1 :=
    Real.rpow_le_one hsin_nonneg hsin_le_one (by linarith [hγ.1])
  have hpow_nonneg : 0 ≤ (Real.sin (|θ| / 2)) ^ γ := Real.rpow_nonneg hsin_nonneg γ
  have hneg_cos_le_one : -Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2) ≤ 1 :=
    neg_le.mpr (Real.neg_one_le_cos _)
  have h2_pos : 0 < (2 : ℝ) ^ (γ + 1) := by positivity
  calc
    -2 ^ (γ + 1) * (Real.sin (|θ| / 2)) ^ γ * Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2)
      = 2 ^ (γ + 1) * ((Real.sin (|θ| / 2)) ^ γ *
          (-Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2))) := by ring
    _ ≤ 2 ^ (γ + 1) * ((Real.sin (|θ| / 2)) ^ γ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hneg_cos_le_one hpow_nonneg) h2_pos.le
    _ = 2 ^ (γ + 1) * (Real.sin (|θ| / 2)) ^ γ := by ring
    _ ≤ 2 ^ (γ + 1) * 1 := mul_le_mul_of_nonneg_left hpow_le_one h2_pos.le
    _ = 2 ^ (γ + 1) := mul_one _

/-! ### 2. Fourier Representation of $T_N^\gamma$ -/

section FourierProof

private lemma ring_choose_succ_right_real (γ : ℝ) (k : ℕ) :
    Ring.choose γ (k + 1) = Ring.choose γ k * ((γ - k) / (k + 1)) := by
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose γ (k + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose γ k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    ← Polynomial.C_eq_natCast, Polynomial.smeval_C, pow_zero, pow_one, zsmul_eq_mul,
    Int.cast_natCast, mul_one, h0, nsmul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ] at h1
  field_simp [hne, hk]
  apply mul_left_cancel₀ hk
  linear_combination -h1

private lemma ring_choose_mul_neg_one_pow (γ : ℝ) (k : ℕ) :
    Ring.choose γ k * (-1 : ℝ) ^ k = grunwaldCoeff γ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ring_choose_succ_right_real, grunwaldCoeff_succ]
    have hpow : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ k * (-1) := pow_succ (-1 : ℝ) k
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hrew : Ring.choose γ k * ((γ - (k : ℝ)) / ((k : ℝ) + 1)) * (-1 : ℝ) ^ (k + 1) =
        (Ring.choose γ k * (-1 : ℝ) ^ k) * (1 - (γ + 1) / ((k + 1 : ℕ) : ℝ)) := by
      rw [hpow]
      push_cast
      field_simp [hne]
      ring
    rw [hrew, ih, mul_comm (grunwaldCoeff γ k)]

private lemma hasSum_grunwaldCoeff_cpow {γ : ℝ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    HasSum (fun k : ℕ ↦ (grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k * ζ ^ k)
      ((1 - (r : ℂ) * ζ) ^ (γ : ℂ)) := by
  let x : ℂ := -((r : ℂ) * ζ)
  have hx_norm : ‖x‖ < 1 := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ, mul_one]
    exact hr1
  have hx_ball : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    exact hx_norm
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (γ : ℂ))).hasSum hx_ball
  simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] at hs
  have h1x : 1 + x = 1 - (r : ℂ) * ζ := by simp [x, sub_eq_add_neg]
  have hs' : HasSum (fun n : ℕ ↦ Ring.choose (γ : ℂ) n * x ^ n)
      ((1 - (r : ℂ) * ζ) ^ (γ : ℂ)) := h1x ▸ hs
  refine hs'.congr_fun fun k ↦ ?_
  have hpow : x ^ k = (-1 : ℂ) ^ k * (r : ℂ) ^ k * ζ ^ k := by
    simp only [x]
    ring
  have hch : Ring.choose (γ : ℂ) k * x ^ k =
      ((Ring.choose γ k * (-1 : ℝ) ^ k : ℝ) : ℂ) * (r : ℂ) ^ k * ζ ^ k := by
    rw [hpow, ← Complex.ofReal_choose γ k]
    push_cast
    ring
  rw [hch, ring_choose_mul_neg_one_pow]

private lemma intervalIntegral_exp_int_sub_neg_pi_pi (a b : ℤ) :
    ∫ θ in -Real.pi..Real.pi,
        Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ)) * θ) =
      if a = b then (2 * Real.pi : ℂ) else 0 := by
  have hrew : (fun θ : ℝ ↦ Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ)) * θ)) =
      fun θ : ℝ ↦ Complex.exp (((a - b : ℤ) : ℂ) * Complex.I * θ) := by
    ext θ
    push_cast
    ring_nf
  rw [hrew]
  by_cases hab : a = b
  · subst hab
    simp [two_mul]
  · have hc : ((a - b : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hab)) Complex.I_ne_zero
    have h := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    simp_rw [mul_assoc] at h ⊢
    rw [h, ite_eq_right (fun h_eq ↦ absurd h_eq hab)]
    have hpos : Complex.exp (((a - b : ℤ) : ℂ) * (Complex.I * Real.pi)) = (-1 : ℂ) ^ (a - b) := by
      rw [show ((a - b : ℤ) : ℂ) * (Complex.I * Real.pi) =
          ((a - b : ℤ) : ℂ) * (Real.pi * Complex.I) by ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hneg : Complex.exp (((a - b : ℤ) : ℂ) * (Complex.I * (-Real.pi : ℝ))) =
        (Complex.exp (((a - b : ℤ) : ℂ) * (Complex.I * Real.pi)))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    have hsq : (-1 : ℂ) ^ (a - b) * (-1 : ℂ) ^ (a - b) = 1 := by
      rw [← mul_zpow]
      norm_num
    rw [hneg, hpos, ← eq_inv_of_mul_eq_one_left hsq, sub_self, zero_div]

private lemma intervalIntegral_radial_symbol_eq {γ : ℝ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (m : ℕ) :
    ∫ θ in -Real.pi..Real.pi,
        (-Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
          Complex.exp (Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * θ) =
      (2 * Real.pi : ℂ) *
        (if m = 0 then (-2 * grunwaldCoeff γ 1 * r : ℂ)
         else if m = 1 then (-(grunwaldCoeff γ 0 + grunwaldCoeff γ 2 * r ^ 2) : ℂ)
         else (-grunwaldCoeff γ (m + 1) * r ^ (m + 1) : ℂ)) := by
  let F : ℝ → ℂ := fun θ ↦
    (-Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
      Complex.exp (Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * θ)
  let term : ℕ → ℝ → ℂ := fun k θ ↦
    -(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k *
      (Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ) +
        Complex.exp (Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ))
  let S : ℕ → ℝ → ℂ := fun K θ ↦ ∑ k ∈ Finset.range K, term k θ
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpoint : ∀ θ : ℝ, Tendsto (fun K ↦ S K θ) atTop (𝓝 (F θ)) := by
    intro θ
    have hnorm1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hnorm2 : ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
      rw [show -Complex.I * θ = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hs1 := (hasSum_grunwaldCoeff_cpow (γ := γ) r hr0.le hr1
      (Complex.exp (Complex.I * θ)) hnorm1).mul_left
      (-Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ))
    have hs2 := (hasSum_grunwaldCoeff_cpow (γ := γ) r hr0.le hr1
      (Complex.exp (-Complex.I * θ)) hnorm2).mul_left
      (-Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ))
    have hsum := hs1.add hs2
    have hval : (-Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ)) *
          (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) +
        (-Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ)) *
          (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ) = F θ := by
      simp only [F]; ring
    have hterm_eq : ∀ k : ℕ,
        (-Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ)) *
            ((grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k * Complex.exp (Complex.I * θ) ^ k) +
          (-Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ)) *
            ((grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k * Complex.exp (-Complex.I * θ) ^ k) =
          term k θ := fun k ↦ by
      have hp1 : Complex.exp (Complex.I * θ) ^ k = Complex.exp (Complex.I * (k : ℂ) * θ) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have hp2 : Complex.exp (-Complex.I * θ) ^ k = Complex.exp (-Complex.I * (k : ℂ) * θ) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have he1 : Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ) *
          Complex.exp (Complex.I * (k : ℂ) * θ) =
          Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ) *
          Complex.exp (-Complex.I * (k : ℂ) * θ) =
          Complex.exp (Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [hp1, hp2]; simp only [term]
      calc (-Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ)) *
            ((grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k * Complex.exp (Complex.I * (k : ℂ) * θ)) +
          (-Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ)) *
            ((grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k * Complex.exp (-Complex.I * (k : ℂ) * θ))
          = -(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k *
              (Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ) *
                Complex.exp (Complex.I * (k : ℂ) * θ) +
              Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ) *
                Complex.exp (-Complex.I * (k : ℂ) * θ)) := by ring
        _ = _ := by rw [he1, he2]
    have htend : Tendsto (fun K ↦ ∑ k ∈ Finset.range K,
        ((-Complex.exp (-Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ)) *
            ((grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k * Complex.exp (Complex.I * θ) ^ k) +
          (-Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (m : ℂ) * θ)) *
            ((grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k * Complex.exp (-Complex.I * θ) ^ k)))
        atTop (𝓝 (F θ)) := hval ▸ hsum.tendsto_sum_nat
    exact htend.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ hterm_eq k
  have hC_summ : Summable (fun k : ℕ ↦ 2 * ‖grunwaldCoeff γ k‖ * r ^ k) := by
    have hs := (hasSum_grunwaldCoeff_cpow (γ := γ) r hr0.le hr1 1 norm_one).summable.norm
    have hconst : Summable (fun k : ℕ ↦ (2 : ℝ) * ‖(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k *
        (1 : ℂ) ^ k‖) := by simpa [smul_eq_mul] using hs.const_smul (2 : ℝ)
    refine hconst.congr fun k ↦ ?_
    simp only [one_pow, mul_one, norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg hr0.le]
    ring
  let B : ℝ := ∑' k : ℕ, 2 * ‖grunwaldCoeff γ k‖ * r ^ k
  have hbound : ∀ K : ℕ, ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, ‖S K θ‖ ≤ B := fun K θ _ ↦ by
    have hnorm_term : ∀ k : ℕ, ‖term k θ‖ ≤ 2 * ‖grunwaldCoeff γ k‖ * r ^ k := fun k ↦ by
      have hn1 : ‖Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ)‖ = 1 := by
        rw [show Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ =
            ((((k + m : ℕ) : ℝ) - 1) * θ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hn2 : ‖Complex.exp (Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ)‖ = 1 := by
        rw [show Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ =
            (((m : ℝ) + 1 - (k : ℝ)) * θ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hsum_le : ‖Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ) +
          Complex.exp (Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ)‖ ≤ 2 := by
        have h := norm_add_le (Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ))
          (Complex.exp (Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ))
        rw [hn1, hn2] at h; linarith
      have hgr : ‖-(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k‖ = ‖grunwaldCoeff γ k‖ * r ^ k := by
        simp [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rw [show term k θ = (-(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k) *
          (Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ) +
            Complex.exp (Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ)) from rfl, norm_mul, hgr]
      nlinarith [mul_nonneg (norm_nonneg (grunwaldCoeff γ k)) (pow_nonneg hr0.le k)]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hnorm_term k).trans
      (hC_summ.sum_le_tsum (Finset.range K) fun k _ ↦
        mul_nonneg (mul_nonneg two_pos.le (norm_nonneg _)) (pow_nonneg hr0.le k)))
  have htend_int :
      Tendsto (fun K : ℕ ↦ ∫ θ in -Real.pi..Real.pi, S K θ) atTop
        (𝓝 (∫ θ in -Real.pi..Real.pi, F θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B) ?_ ?_ intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ hpoint θ)
    · exact Eventually.of_forall fun K ↦ (by fun_prop : Continuous (S K)).aestronglyMeasurable
    · exact Eventually.of_forall fun K ↦ Eventually.of_forall fun θ hθ ↦
        hbound K θ (by rwa [Set.uIoc_of_le hpi_le] at hθ)
  have hterm_int : ∀ k : ℕ,
      ∫ θ in -Real.pi..Real.pi, term k θ =
        (2 * Real.pi : ℂ) * (-(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k *
          ((if ((k + m : ℕ) : ℤ) = 1 then (1 : ℂ) else 0) +
           (if ((m + 1 : ℕ) : ℤ) = (k : ℤ) then (1 : ℂ) else 0))) := fun k ↦ by
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ))
        volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (((k + m : ℕ) : ℂ) - 1) * θ)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ))
        volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * ((m + 1 : ℂ) - (k : ℂ)) * θ)).intervalIntegrable _ _
    have hint1 := intervalIntegral_exp_int_sub_neg_pi_pi ((k + m : ℕ) : ℤ) (1 : ℤ)
    have hint2 := intervalIntegral_exp_int_sub_neg_pi_pi ((m + 1 : ℕ) : ℤ) (k : ℤ)
    simp only [Int.cast_natCast, Int.cast_one] at hint1
    simp only [Int.cast_natCast] at hint2
    rw [Nat.cast_add (R := ℂ), Nat.cast_one] at hint2
    simp only [term]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, hint1, hint2]
    split_ifs <;> ring
  have hS_int : ∀ K : ℕ, m + 1 < K →
      ∫ θ in -Real.pi..Real.pi, S K θ =
        (2 * Real.pi : ℂ) *
          (if m = 0 then (-2 * grunwaldCoeff γ 1 * r : ℂ)
           else if m = 1 then (-(grunwaldCoeff γ 0 + grunwaldCoeff γ 2 * r ^ 2) : ℂ)
           else (-grunwaldCoeff γ (m + 1) * r ^ (m + 1) : ℂ)) := fun K hK ↦ by
    have hint_sum : ∫ θ in -Real.pi..Real.pi, S K θ =
        ∑ k ∈ Finset.range K, ∫ θ in -Real.pi..Real.pi, term k θ :=
      intervalIntegral.integral_finsetSum fun k _ ↦
        (by fun_prop : Continuous (term k)).intervalIntegrable _ _
    rw [hint_sum]; simp_rw [hterm_int, ← Finset.mul_sum]; congr 1
    have hsplit : (∑ k ∈ Finset.range K, -(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k *
          ((if ((k + m : ℕ) : ℤ) = 1 then (1 : ℂ) else 0) +
           (if ((m + 1 : ℕ) : ℤ) = (k : ℤ) then (1 : ℂ) else 0))) =
        (∑ k ∈ Finset.range K, if ((k + m : ℕ) : ℤ) = 1 then
            -(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k else 0) +
        (∑ k ∈ Finset.range K, if ((m + 1 : ℕ) : ℤ) = (k : ℤ) then
            -(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hsum_second : (∑ k ∈ Finset.range K, if ((m + 1 : ℕ) : ℤ) = (k : ℤ) then
          -(grunwaldCoeff γ k : ℂ) * (r : ℂ) ^ k else 0) =
        -(grunwaldCoeff γ (m + 1) : ℂ) * (r : ℂ) ^ (m + 1) := by
      rw [Finset.sum_eq_single_of_mem (m + 1) (Finset.mem_range.mpr hK)]
      · simp
      · exact fun k _ hkne ↦ ite_eq_right fun h ↦ hkne (by omega)
    rw [hsplit, hsum_second]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))
        (fun k _ hkne ↦ ite_eq_right fun _ ↦ hkne (by omega))]; simp; ring
    · rcases eq_or_ne m 1 with rfl | hm1
      · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
          (fun k _ hkne ↦ ite_eq_right fun _ ↦ hkne (by omega))]; simp [hm0]; ring
      · rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun _ ↦ by omega]; simp [hm0, hm1]
  refine tendsto_nhds_unique htend_int (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (m + 1)] with K hK using (hS_int K hK).symm

private lemma radial_symbol_tendsto_of_pos (γ : ℝ) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    Tendsto (fun r : ℝ ↦
        -Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
          Complex.exp (Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ))
      (𝓝[<] 1) (𝓝 (grunwaldSymbol γ θ : ℂ)) := by
  have hcos_lt : Real.cos θ < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi⟩ hθ0
  have h1_re : 0 < (1 - Complex.exp (Complex.I * θ)).re := by
    have hre : (1 - Complex.exp (Complex.I * θ)).re = 1 - Real.cos θ := by
      simp [Complex.sub_re, Complex.exp_re]
    linarith
  have h2_re : 0 < (1 - Complex.exp (-Complex.I * θ)).re := by
    have hre : (1 - Complex.exp (-Complex.I * θ)).re = 1 - Real.cos θ := by
      simp [Complex.sub_re, Complex.exp_re]
    linarith
  have htend1 : Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ))
      (𝓝 1) (𝓝 ((1 - (1 : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ))) :=
    (ContinuousAt.cpow
      (by fun_prop : ContinuousAt (fun r : ℝ ↦ 1 - (r : ℂ) * Complex.exp (Complex.I * θ)) 1)
      continuousAt_const (by
        rw [Complex.ofReal_one, one_mul]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl h1_re))).tendsto
  have htend2 : Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ))
      (𝓝 1) (𝓝 ((1 - (1 : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ))) :=
    (ContinuousAt.cpow
      (by fun_prop : ContinuousAt (fun r : ℝ ↦ 1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) 1)
      continuousAt_const (by
        rw [Complex.ofReal_one, one_mul]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl h2_re))).tendsto
  have htend_full :
      Tendsto (fun r : ℝ ↦
          -Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
            Complex.exp (Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ))
        (𝓝 1)
        (𝓝 (-Complex.exp (-Complex.I * θ) * (1 - Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
          Complex.exp (Complex.I * θ) * (1 - Complex.exp (-Complex.I * θ)) ^ (γ : ℂ))) := by
    simpa [one_mul] using
      (tendsto_const_nhds (x := -Complex.exp (-Complex.I * θ)).mul htend1).sub
        (tendsto_const_nhds (x := Complex.exp (Complex.I * θ)).mul htend2)
  have hsin_pos : 0 < 2 * Real.sin (θ / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  let α : ℝ := θ * (1 - γ / 2) + γ * Real.pi / 2
  let β : ℝ := θ / 2 - Real.pi / 2
  have h1_sub_cos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) * Real.sin (θ / 2) := by
    have hsq := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hsq; nlinarith
  have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_add (θ / 2) (θ / 2)
    rw [show θ / 2 + θ / 2 = θ by ring] at h; linarith
  have hlog1 :
      Complex.log (1 - Complex.exp (Complex.I * θ)) =
        (Real.log (2 * Real.sin (θ / 2)) : ℂ) + (β : ℂ) * Complex.I := by
    have hfac : 1 - Complex.exp (Complex.I * θ) =
        Complex.exp ((Real.log (2 * Real.sin (θ / 2)) : ℂ) + (β : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsin_pos,
        Complex.exp_mul_I, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, β,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
      have h1_eq : (1 : ℂ) - (Real.cos θ : ℂ) = (((1 : ℝ) - Real.cos θ : ℝ) : ℂ) := by
        simp [Complex.ofReal_sub]
      rw [sub_add_eq_sub_sub, h1_eq, h1_sub_cos, hsin_double]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
    have him : ((Real.log (2 * Real.sin (θ / 2)) : ℂ) + (β : ℂ) * Complex.I).im = β := by simp
    rw [hfac, Complex.log_exp (by simp only [him, β]; linarith [Real.pi_pos])
      (by simp only [him, β]; linarith [Real.pi_pos])]
  have hlog2 :
      Complex.log (1 - Complex.exp (-Complex.I * θ)) =
        (Real.log (2 * Real.sin (θ / 2)) : ℂ) - (β : ℂ) * Complex.I := by
    have hfac : 1 - Complex.exp (-Complex.I * θ) =
        Complex.exp ((Real.log (2 * Real.sin (θ / 2)) : ℂ) - (β : ℂ) * Complex.I) := by
      rw [show (Real.log (2 * Real.sin (θ / 2)) : ℂ) - (β : ℂ) * Complex.I =
          (Real.log (2 * Real.sin (θ / 2)) : ℂ) + ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsin_pos,
        Complex.exp_mul_I, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, β,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
      have h1_eq : (1 : ℂ) - (Real.cos θ : ℂ) = (((1 : ℝ) - Real.cos θ : ℝ) : ℂ) := by
        simp [Complex.ofReal_sub]
      rw [show (1 : ℂ) - ((Real.cos θ : ℂ) + (-Real.sin θ : ℝ) * Complex.I) =
          ((1 : ℂ) - (Real.cos θ : ℂ)) + (Real.sin θ : ℂ) * Complex.I by push_cast; ring,
        h1_eq, h1_sub_cos, hsin_double]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
    have him : ((Real.log (2 * Real.sin (θ / 2)) : ℂ) - (β : ℂ) * Complex.I).im = -β := by simp
    rw [hfac, Complex.log_exp (by simp only [him, β]; linarith [Real.pi_pos])
      (by simp only [him, β]; linarith [Real.pi_pos])]
  have h1_ne : 1 - Complex.exp (Complex.I * θ) ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ) (by rwa [h, Complex.zero_re] at h1_re)
  have h2_ne : 1 - Complex.exp (-Complex.I * θ) ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ) (by rwa [h, Complex.zero_re] at h2_re)
  have hexp_log : Complex.exp ((Real.log (2 * Real.sin (θ / 2)) : ℂ) * (γ : ℂ)) =
      (((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hsin_pos]
  have hterm1 :
      -Complex.exp (-Complex.I * θ) * (1 - Complex.exp (Complex.I * θ)) ^ (γ : ℂ) =
        -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * Complex.exp (-Complex.I * α) := by
    rw [Complex.cpow_def_of_ne_zero h1_ne, hlog1, add_mul, Complex.exp_add, hexp_log]
    calc -Complex.exp (-Complex.I * θ) *
          ((((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I * (γ : ℂ)))
        = -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * θ) * Complex.exp ((β : ℂ) * Complex.I * (γ : ℂ))) := by ring
      _ = -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * Complex.exp (-Complex.I * α) := by
          rw [← Complex.exp_add]; congr 2; simp only [α, β]; push_cast; ring
  have hterm2 :
      -(Complex.exp (Complex.I * θ) * (1 - Complex.exp (-Complex.I * θ)) ^ (γ : ℂ)) =
        -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * Complex.exp (Complex.I * α) := by
    rw [Complex.cpow_def_of_ne_zero h2_ne, hlog2,
      show ((Real.log (2 * Real.sin (θ / 2)) : ℂ) - (β : ℂ) * Complex.I) * (γ : ℂ) =
        (Real.log (2 * Real.sin (θ / 2)) : ℂ) * (γ : ℂ) + -((β : ℂ) * (γ : ℂ) * Complex.I) by ring,
      Complex.exp_add, hexp_log]
    calc -(Complex.exp (Complex.I * θ) *
          ((((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * Complex.exp (-((β : ℂ) * (γ : ℂ) * Complex.I))))
        = -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * θ) * Complex.exp (-((β : ℂ) * (γ : ℂ) * Complex.I))) := by
            ring
      _ = -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * Complex.exp (Complex.I * α) := by
          rw [← Complex.exp_add]; congr 2; simp only [α, β]; push_cast; ring
  have hlim_eq :
      -Complex.exp (-Complex.I * θ) * (1 - Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
        Complex.exp (Complex.I * θ) * (1 - Complex.exp (-Complex.I * θ)) ^ (γ : ℂ) =
        (grunwaldSymbol γ θ : ℂ) := by
    rw [sub_eq_add_neg, hterm1, hterm2]
    have hcos : Complex.exp (-Complex.I * α) + Complex.exp (Complex.I * α) =
        2 * (Real.cos α : ℂ) := by
      rw [show -Complex.I * (α : ℂ) = (-(α : ℂ)) * Complex.I by ring,
        show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    have hpow2 : ((2 * Real.sin (θ / 2)) ^ γ : ℝ) = 2 ^ γ * (Real.sin (θ / 2)) ^ γ :=
      Real.mul_rpow two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    calc -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * Complex.exp (-Complex.I * α) +
          -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * Complex.exp (Complex.I * α)
        = -(((2 * Real.sin (θ / 2)) ^ γ : ℝ) : ℂ) * (2 * (Real.cos α : ℂ)) := by rw [← hcos]; ring
      _ = ((-2 ^ (γ + 1) * (Real.sin (|θ| / 2)) ^ γ * Real.cos α : ℝ) : ℂ) := by
          rw [hpow2, abs_of_pos hθ0, Real.rpow_add two_pos, Real.rpow_one]
          simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
      _ = (grunwaldSymbol γ θ : ℂ) := by simp only [grunwaldSymbol_def, α, abs_of_pos hθ0]
  rw [hlim_eq] at htend_full
  exact htend_full.mono_left nhdsWithin_le_nhds

private lemma radial_symbol_tendsto_on_Icc {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Tendsto (fun r : ℝ ↦
        -Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
          Complex.exp (Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ))
      (𝓝[<] 1) (𝓝 (grunwaldSymbol γ θ : ℂ)) := by
  rcases lt_trichotomy 0 θ with hpos | rfl | hneg
  · exact radial_symbol_tendsto_of_pos γ hpos hθ.2
  · have hfn : (fun r : ℝ ↦
        -Complex.exp (-Complex.I * (0 : ℝ)) *
            (1 - (r : ℂ) * Complex.exp (Complex.I * (0 : ℝ))) ^ (γ : ℂ) -
          Complex.exp (Complex.I * (0 : ℝ)) *
            (1 - (r : ℂ) * Complex.exp (-Complex.I * (0 : ℝ))) ^ (γ : ℂ)) =
        fun r : ℝ ↦ -2 * ((1 - r : ℝ) : ℂ) ^ (γ : ℂ) := by ext r; simp; ring
    rw [hfn, grunwaldSymbol_zero (by linarith [hγ.1]), Complex.ofReal_zero]
    have hcont : Continuous (fun r : ℝ ↦ -2 * ((1 - r : ℝ) : ℂ) ^ (γ : ℂ)) :=
      continuous_const.mul ((Complex.continuous_ofReal_cpow_const (y := (γ : ℂ))
        (by simpa using (by linarith [hγ.1] : (0 : ℝ) < γ))).comp
        (continuous_const.sub continuous_id))
    have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hγ.1])
    have hval : (-2 : ℂ) * (((1 - (1 : ℝ) : ℝ) : ℂ)) ^ (γ : ℂ) = 0 := by
      rw [sub_self, Complex.ofReal_zero, Complex.zero_cpow hγ0, mul_zero]
    exact (hval ▸ hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  · have hswap : (fun r : ℝ ↦
        -Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
          Complex.exp (Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ)) =
        fun r : ℝ ↦
          -Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ)) *
              (1 - (r : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) ^ (γ : ℂ) -
            Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) *
              (1 - (r : ℂ) * Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ))) ^ (γ : ℂ) := by
      ext r; simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]; ring
    rw [hswap, ← grunwaldSymbol_neg γ θ]
    exact radial_symbol_tendsto_of_pos γ (neg_pos.mpr hneg) (by linarith [hθ.1])

private lemma radial_factor_re_pos_and_norm_le {γ : ℝ} (hγ : 0 ≤ γ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : ℝ) :
    0 < (1 - (r : ℂ) * Complex.exp (Complex.I * φ)).re ∧
      ‖(1 - (r : ℂ) * Complex.exp (Complex.I * φ)) ^ (γ : ℂ)‖ ≤ 2 ^ γ := by
  have hw_re : 0 < (1 - (r : ℂ) * Complex.exp (Complex.I * φ)).re := by
    have hre : (1 - (r : ℂ) * Complex.exp (Complex.I * φ)).re = 1 - r * Real.cos φ := by
      simp [Complex.sub_re, Complex.exp_re]
    rw [hre]; nlinarith [Real.cos_le_one φ]
  refine ⟨hw_re, ?_⟩
  have hw0 : 1 - (r : ℂ) * Complex.exp (Complex.I * φ) ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ) (by rwa [h, Complex.zero_re] at hw_re)
  rw [Complex.norm_cpow_of_ne_zero hw0, show (1 - (r : ℂ) * Complex.exp (Complex.I * φ)).arg *
    (γ : ℂ).im = 0 by simp, Real.exp_zero, div_one, Complex.ofReal_re]
  have hw_le : ‖1 - (r : ℂ) * Complex.exp (Complex.I * φ)‖ ≤ 2 := by
    have hexp1 : ‖Complex.exp (Complex.I * φ)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hsub := norm_sub_le (1 : ℂ) ((r : ℂ) * Complex.exp (Complex.I * φ))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hexp1, mul_one] at hsub
    linarith
  exact Real.rpow_le_rpow (norm_nonneg _) hw_le hγ

/-- For $\gamma \in (1, 2)$, the univariate symbol `grunwaldSymbol γ` generates the shifted
Grünwald matrix $T_N^\gamma$, i.e., `Matrix.realToeplitzSymbol N (grunwaldSymbol γ) =
grunwaldMatrix N γ` for all $N \in \mathbb{N}$. -/
theorem realToeplitzSymbol_grunwaldSymbol (N : ℕ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    Matrix.realToeplitzSymbol N (grunwaldSymbol γ) = grunwaldMatrix N γ := by
  ext i j
  let m : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
  have hcos_eq : ∀ θ : ℝ, Real.cos (((i : ℝ) - (j : ℝ)) * θ) = Real.cos ((m : ℝ) * θ) := fun θ ↦ by
    have hcast : (i : ℝ) - (j : ℝ) = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rcases Int.natAbs_eq ((i : ℤ) - (j : ℤ)) with h | h <;> rw [hcast, h] <;> simp [m, neg_mul]
  have hre_int :
      (∫ θ in -Real.pi..Real.pi,
          (grunwaldSymbol γ θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * θ)).re =
        ∫ θ in -Real.pi..Real.pi, grunwaldSymbol γ θ * Real.cos ((m : ℝ) * θ) := by
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ (grunwaldSymbol γ θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * θ))
        volume (-Real.pi) Real.pi :=
      ((Complex.continuous_ofReal.comp (continuous_grunwaldSymbol (by linarith [hγ.1]))).mul
        (by fun_prop)).intervalIntegrable _ _
    have hcomm : (∫ θ in -Real.pi..Real.pi,
          (grunwaldSymbol γ θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * θ)).re =
        ∫ θ in -Real.pi..Real.pi,
          ((grunwaldSymbol γ θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * θ)).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hcomm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp (Complex.I * (m : ℂ) * θ) =
        (Real.cos ((m : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
      rw [show Complex.I * (m : ℂ) * θ = ((m : ℝ) * θ : ℝ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hradial_tend :
      Tendsto (fun r : ℝ ↦ ∫ θ in -Real.pi..Real.pi,
          (-Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
            Complex.exp (Complex.I * θ) *
              (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ)) *
            Complex.exp (Complex.I * (m : ℂ) * θ))
        (𝓝[<] 1)
        (𝓝 (∫ θ in -Real.pi..Real.pi,
          (grunwaldSymbol γ θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * θ))) := by
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hγ0 : 0 ≤ γ := by linarith [hγ.1]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (2 ^ (γ + 1) : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hc1 : Continuous (fun θ : ℝ ↦
          (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ)) := by
        have hbase : Continuous fun θ : ℝ ↦ 1 - (r : ℂ) * Complex.exp (Complex.I * θ) := by
          fun_prop
        exact continuousOn_univ.mp (hbase.continuousOn.cpow_const fun θ _ ↦
          Or.inl (radial_factor_re_pos_and_norm_le hγ0 hr0.le hr1 θ).1)
      have hc2 : Continuous (fun θ : ℝ ↦
          (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ)) := by
        have hbase : Continuous fun θ : ℝ ↦ 1 - (r : ℂ) * Complex.exp (-Complex.I * θ) := by
          fun_prop
        refine continuousOn_univ.mp (hbase.continuousOn.cpow_const fun θ _ ↦ Or.inl ?_)
        simpa [mul_neg] using (radial_factor_re_pos_and_norm_le hγ0 hr0.le hr1 (-θ)).1
      exact ((((by fun_prop : Continuous fun θ : ℝ ↦ -Complex.exp (-Complex.I * θ)).mul hc1).sub
        ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * θ)).mul hc2)).mul
        (by fun_prop)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      filter_upwards with θ _
      have hnorm1 := (radial_factor_re_pos_and_norm_le hγ0 hr0.le hr1 θ).2
      have hnorm2 : ‖(1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ)‖ ≤ 2 ^ γ := by
        simpa [mul_neg] using (radial_factor_re_pos_and_norm_le hγ0 hr0.le hr1 (-θ)).2
      have he_m : ‖Complex.exp (Complex.I * (m : ℂ) * θ)‖ = 1 := by
        rw [show Complex.I * (m : ℂ) * θ = ((m : ℝ) * θ : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have he_p : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have he_n : ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
        rw [show -Complex.I * θ = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he_m, mul_one]
      have hsub := norm_sub_le
        (-Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ))
        (Complex.exp (Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ))
      rw [norm_mul, norm_neg, he_n, one_mul, norm_mul, he_p, one_mul] at hsub
      have h2pow : (2 : ℝ) ^ γ + 2 ^ γ = 2 ^ (γ + 1) := by
        rw [Real.rpow_add two_pos, Real.rpow_one]; ring
      linarith
    · filter_upwards with θ hθ
      rw [Set.uIoc_of_le hpi_le] at hθ
      exact (radial_symbol_tendsto_on_Icc hγ ⟨hθ.1.le, hθ.2⟩).mul tendsto_const_nhds
  have hpoly_tend :
      Tendsto (fun r : ℝ ↦ (2 * Real.pi : ℂ) *
          (if m = 0 then (-2 * grunwaldCoeff γ 1 * r : ℂ)
           else if m = 1 then (-(grunwaldCoeff γ 0 + grunwaldCoeff γ 2 * r ^ 2) : ℂ)
           else (-grunwaldCoeff γ (m + 1) * r ^ (m + 1) : ℂ)))
        (𝓝[<] 1)
        (𝓝 ((2 * Real.pi : ℂ) * ((grunwaldMatrix N γ i j : ℝ) : ℂ))) := by
    have hmat_eq : (grunwaldMatrix N γ i j : ℝ) =
        if m = 0 then -2 * grunwaldCoeff γ 1
        else if m = 1 then -(grunwaldCoeff γ 0 + grunwaldCoeff γ 2)
        else -grunwaldCoeff γ (m + 1) := by
      rw [grunwaldMatrix_apply]
      have hm0 : i = j ↔ m = 0 := by
        simp only [m, Fin.ext_iff, Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj]
      have hm1 : (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔ m = 1 := by simp only [m]; omega
      by_cases h0 : i = j
      · rw [ite_eq_left h0, ite_eq_left (hm0.mp h0)]
      · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 (hm0.mpr h))]
        by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        · rw [ite_eq_left h1, ite_eq_left (hm1.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hm1.mpr h))]
          by_cases hlt : i.1 < j.1
          · rw [ite_eq_left hlt, show j.1 - i.1 + 1 = m + 1 by simp only [m]; omega]
          · rw [ite_eq_right hlt, show i.1 - j.1 + 1 = m + 1 by simp only [m]; omega]
    have hcont_poly : Continuous (fun r : ℝ ↦ (2 * Real.pi : ℂ) *
        (if m = 0 then (-2 * grunwaldCoeff γ 1 * r : ℂ)
         else if m = 1 then (-(grunwaldCoeff γ 0 + grunwaldCoeff γ 2 * r ^ 2) : ℂ)
         else (-grunwaldCoeff γ (m + 1) * r ^ (m + 1) : ℂ))) := by split_ifs <;> fun_prop
    have hlim1 := hcont_poly.tendsto 1
    have hval1 : (2 * Real.pi : ℂ) *
        (if m = 0 then (-2 * grunwaldCoeff γ 1 * ((1 : ℝ) : ℂ) : ℂ)
         else if m = 1 then (-(grunwaldCoeff γ 0 + grunwaldCoeff γ 2 * ((1 : ℝ) : ℂ) ^ 2) : ℂ)
         else (-grunwaldCoeff γ (m + 1) * ((1 : ℝ) : ℂ) ^ (m + 1) : ℂ)) =
        (2 * Real.pi : ℂ) * ((grunwaldMatrix N γ i j : ℝ) : ℂ) := by
      rw [hmat_eq]; split_ifs <;> simp
    exact (hval1 ▸ hlim1).mono_left nhdsWithin_le_nhds
  have hradial_eq :
      (fun r : ℝ ↦ ∫ θ in -Real.pi..Real.pi,
          (-Complex.exp (-Complex.I * θ) * (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (γ : ℂ) -
            Complex.exp (Complex.I * θ) *
              (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) ^ (γ : ℂ)) *
            Complex.exp (Complex.I * (m : ℂ) * θ))
        =ᶠ[𝓝[<] 1]
      (fun r : ℝ ↦ (2 * Real.pi : ℂ) *
          (if m = 0 then (-2 * grunwaldCoeff γ 1 * r : ℂ)
           else if m = 1 then (-(grunwaldCoeff γ 0 + grunwaldCoeff γ 2 * r ^ 2) : ℂ)
           else (-grunwaldCoeff γ (m + 1) * r ^ (m + 1) : ℂ))) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    exact intervalIntegral_radial_symbol_eq r hr0 hr1 m
  have hint_eq := tendsto_nhds_unique (hradial_tend.congr' hradial_eq) hpoly_tend
  have hre_eq : ∫ θ in -Real.pi..Real.pi, grunwaldSymbol γ θ * Real.cos ((m : ℝ) * θ) =
      2 * Real.pi * grunwaldMatrix N γ i j := by
    have hre := congrArg Complex.re hint_eq
    rw [hre_int] at hre; simpa [Complex.mul_re] using hre
  rw [Matrix.realToeplitzSymbol_apply]; simp_rw [hcos_eq]; rw [hre_eq]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [h2pi]

end FourierProof

end GrunwaldSymbol

/-! ### 3. Bivariate Generating Symbols, Kronecker-Index Repair, and Spectral Enclosures -/

section ZeroDiffusionSymbol

/-- Literal bivariate symbol
$f_{\gamma_1,\gamma_2}(\theta_1,\theta_2) = f_{\gamma_1}(\theta_1) +
\eta_{\mathrm{ratio}} f_{\gamma_2}(\theta_2)$. -/
noncomputable def zeroDiffusionSymbol (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) : ℝ :=
  grunwaldSymbol γ₁ θ₁ + η_ratio * grunwaldSymbol γ₂ θ₂

/-- Definitional unfolding of `zeroDiffusionSymbol`. -/
theorem zeroDiffusionSymbol_def (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ =
      grunwaldSymbol γ₁ θ₁ + η_ratio * grunwaldSymbol γ₂ θ₂ := by rfl

@[simp, grind =]
theorem zeroDiffusionSymbol_apply (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ =
      grunwaldSymbol γ₁ θ₁ + η_ratio * grunwaldSymbol γ₂ θ₂ := by rfl

/-- Separate evenness in the first coordinate:
$f_{\gamma_1,\gamma_2}(-\theta_1, \theta_2) = f_{\gamma_1,\gamma_2}(\theta_1, \theta_2)$. -/
theorem zeroDiffusionSymbol_neg_fst (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionSymbol γ₁ γ₂ η_ratio (-θ₁) θ₂ =
      zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ := by
  simp

/-- Separate evenness in the second coordinate:
$f_{\gamma_1,\gamma_2}(\theta_1, -\theta_2) = f_{\gamma_1,\gamma_2}(\theta_1, \theta_2)$. -/
theorem zeroDiffusionSymbol_neg_snd (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ (-θ₂) =
      zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ := by
  simp

/-- Joint absolute-value evenness:
$f_{\gamma_1,\gamma_2}(|\theta_1|, |\theta_2|) = f_{\gamma_1,\gamma_2}(\theta_1, \theta_2)$. -/
theorem zeroDiffusionSymbol_abs (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionSymbol γ₁ γ₂ η_ratio |θ₁| |θ₂| =
      zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ := by
  simp

/-- Value at the origin: $f_{\gamma_1,\gamma_2}(0, 0) = 0$ for $\gamma_1, \gamma_2 \neq 0$. -/
theorem zeroDiffusionSymbol_zero_zero {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (η_ratio : ℝ) :
    zeroDiffusionSymbol γ₁ γ₂ η_ratio 0 0 = 0 := by
  simp [hγ₁, hγ₂]

/-- Value at $(\pi, \pi)$:
$f_{\gamma_1,\gamma_2}(\pi, \pi) = 2^{\gamma_1+1} + \eta_{\mathrm{ratio}} 2^{\gamma_2+1}$. -/
theorem zeroDiffusionSymbol_pi_pi (γ₁ γ₂ η_ratio : ℝ) :
    zeroDiffusionSymbol γ₁ γ₂ η_ratio Real.pi Real.pi =
      2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1) := by
  rw [zeroDiffusionSymbol_def, grunwaldSymbol_pi, grunwaldSymbol_pi]

/-- Joint continuity of `Function.uncurry (zeroDiffusionSymbol γ₁ γ₂ η_ratio)` for
$\gamma_1, \gamma_2 > 0$. -/
theorem continuous_zeroDiffusionSymbol {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (η_ratio : ℝ) :
    Continuous (Function.uncurry (zeroDiffusionSymbol γ₁ γ₂ η_ratio)) := by
  have huncurry : Function.uncurry (zeroDiffusionSymbol γ₁ γ₂ η_ratio) =
      fun p : ℝ × ℝ ↦ grunwaldSymbol γ₁ p.1 + η_ratio * grunwaldSymbol γ₂ p.2 := rfl
  rw [huncurry]
  exact ((continuous_grunwaldSymbol hγ₁).comp continuous_fst).add
    (continuous_const.mul ((continuous_grunwaldSymbol hγ₂).comp continuous_snd))

/-- Joint $C^1$ regularity of `Function.uncurry (zeroDiffusionSymbol γ₁ γ₂ η_ratio)` on
$\mathbb{R}^2$ (and hence on $[-\pi, \pi]^2$) for $\gamma_1, \gamma_2 \in (1, 2)$. -/
theorem contDiff_zeroDiffusionSymbol {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (η_ratio : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (zeroDiffusionSymbol γ₁ γ₂ η_ratio)) := by
  have huncurry : Function.uncurry (zeroDiffusionSymbol γ₁ γ₂ η_ratio) =
      fun p : ℝ × ℝ ↦ grunwaldSymbol γ₁ p.1 + η_ratio * grunwaldSymbol γ₂ p.2 := rfl
  rw [huncurry]
  exact ((contDiff_grunwaldSymbol hγ₁).comp contDiff_fst).add
    (contDiff_const.mul ((contDiff_grunwaldSymbol hγ₂).comp contDiff_snd))

/-- Nonnegativity of `zeroDiffusionSymbol γ₁ γ₂ η_ratio` on $[-\pi, \pi]^2$ for
$\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} \ge 0$. -/
theorem zeroDiffusionSymbol_nonneg {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 ≤ η_ratio)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (-Real.pi) Real.pi)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-Real.pi) Real.pi) :
    0 ≤ zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ := by
  rw [zeroDiffusionSymbol_def]
  exact add_nonneg (grunwaldSymbol_nonneg hγ₁ hθ₁)
    (mul_nonneg hη (grunwaldSymbol_nonneg hγ₂ hθ₂))

/-- Upper bound
$f_{\gamma_1,\gamma_2}(\theta_1,\theta_2) \le 2^{\gamma_1+1} + \eta_{\mathrm{ratio}} 2^{\gamma_2+1}$
on $[-\pi, \pi]^2$ when $\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} \ge 0$. -/
theorem zeroDiffusionSymbol_le {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 ≤ η_ratio)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (-Real.pi) Real.pi)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-Real.pi) Real.pi) :
    zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ ≤ 2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1) := by
  rw [zeroDiffusionSymbol_def]
  exact add_le_add (grunwaldSymbol_le hγ₁ hθ₁)
    (mul_le_mul_of_nonneg_left (grunwaldSymbol_le hγ₂ hθ₂) hη)

/-- Exact BTTB matrix generated by `zeroDiffusionSymbol`: for $\gamma_1, \gamma_2 \in (1, 2)$,
`Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)` equals
$T_N^{\gamma_1} \otimes I_N + \eta_{\mathrm{ratio}} (I_N \otimes T_N^{\gamma_2})$. -/
theorem realBTTBSymbol_zeroDiffusionSymbol (N : ℕ) {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (η_ratio : ℝ) :
    Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio) =
      grunwaldMatrix N γ₁ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
        η_ratio • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₂) := by
  have h1 : Continuous (Function.uncurry (fun θ₁ _ : ℝ ↦ grunwaldSymbol γ₁ θ₁)) :=
    (continuous_grunwaldSymbol (by linarith [hγ₁.1])).comp continuous_fst
  have h2 : Continuous (Function.uncurry (fun _ θ₂ : ℝ ↦ η_ratio * grunwaldSymbol γ₂ θ₂)) :=
    continuous_const.mul ((continuous_grunwaldSymbol (by linarith [hγ₂.1])).comp continuous_snd)
  have hfn : zeroDiffusionSymbol γ₁ γ₂ η_ratio =
      (fun θ₁ _ : ℝ ↦ grunwaldSymbol γ₁ θ₁) +
        (fun _ θ₂ : ℝ ↦ η_ratio * grunwaldSymbol γ₂ θ₂) := by
    ext θ₁ θ₂
    simp
  have hfst : Matrix.realBTTBSymbol N N (fun θ₁ _ : ℝ ↦ grunwaldSymbol γ₁ θ₁) =
      grunwaldMatrix N γ₁ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [Matrix.realBTTBSymbol_fst_eq_kronecker_one, realToeplitzSymbol_grunwaldSymbol N hγ₁]
  have hsnd : Matrix.realBTTBSymbol N N (fun _ θ₂ : ℝ ↦ η_ratio * grunwaldSymbol γ₂ θ₂) =
      η_ratio • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₂) := by
    have hsm : (fun _ θ₂ : ℝ ↦ η_ratio * grunwaldSymbol γ₂ θ₂) =
        η_ratio • (fun _ θ₂ : ℝ ↦ grunwaldSymbol γ₂ θ₂) := rfl
    rw [hsm, Matrix.realBTTBSymbol_smul,
      Matrix.realBTTBSymbol_snd_eq_one_kronecker_of_continuous N N
        (continuous_grunwaldSymbol (by linarith [hγ₂.1])),
      realToeplitzSymbol_grunwaldSymbol N hγ₂]
  rw [hfn, Matrix.realBTTBSymbol_add_of_continuous N N h1 h2, hfst, hsnd]

/-- Coordinate-swap permutation similarity between
`Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)` and
`zeroDiffusionMatrix N γ₁ γ₂ η_ratio` via `Equiv.prodComm`. -/
theorem realBTTBSymbol_zeroDiffusionSymbol_eq_reindex (N : ℕ) {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (η_ratio : ℝ) :
    Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio) =
      (zeroDiffusionMatrix N γ₁ γ₂ η_ratio).reindex
        (Equiv.prodComm (Fin N) (Fin N)) (Equiv.prodComm (Fin N) (Fin N)) := by
  rw [realBTTBSymbol_zeroDiffusionSymbol N hγ₁ hγ₂ η_ratio]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    zeroDiffusionMatrix_apply, smul_eq_mul]
  ring

/-- Coordinate-swapped bivariate generating symbol
$\widetilde{f}_{\gamma_1,\gamma_2}(\theta_1,\theta_2) = f_{\gamma_1}(\theta_2) +
\eta_{\mathrm{ratio}} f_{\gamma_2}(\theta_1)$ of $\{A_N\}_{N \in \mathbb{N}}$. -/
noncomputable def zeroDiffusionGeneratingSymbol (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) : ℝ :=
  grunwaldSymbol γ₁ θ₂ + η_ratio * grunwaldSymbol γ₂ θ₁

/-- Definitional unfolding of `zeroDiffusionGeneratingSymbol`. -/
theorem zeroDiffusionGeneratingSymbol_def (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ θ₂ =
      grunwaldSymbol γ₁ θ₂ + η_ratio * grunwaldSymbol γ₂ θ₁ := by rfl

@[simp, grind =]
theorem zeroDiffusionGeneratingSymbol_apply (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ θ₂ =
      grunwaldSymbol γ₁ θ₂ + η_ratio * grunwaldSymbol γ₂ θ₁ := by rfl

/-- `zeroDiffusionGeneratingSymbol` equals `zeroDiffusionSymbol` with swapped angular arguments
$(\theta_2, \theta_1)$. -/
theorem zeroDiffusionGeneratingSymbol_eq_swap (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ θ₂ =
      zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₂ θ₁ := by
  simp

/-- Separate evenness of `zeroDiffusionGeneratingSymbol` in the first coordinate. -/
theorem zeroDiffusionGeneratingSymbol_neg_fst (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio (-θ₁) θ₂ =
      zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ θ₂ := by
  simp

/-- Separate evenness of `zeroDiffusionGeneratingSymbol` in the second coordinate. -/
theorem zeroDiffusionGeneratingSymbol_neg_snd (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ (-θ₂) =
      zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ θ₂ := by
  simp

/-- Joint absolute-value evenness of `zeroDiffusionGeneratingSymbol`. -/
theorem zeroDiffusionGeneratingSymbol_abs (γ₁ γ₂ η_ratio θ₁ θ₂ : ℝ) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio |θ₁| |θ₂| =
      zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ θ₂ := by
  simp

/-- Value of `zeroDiffusionGeneratingSymbol` at $(0, 0)$ for $\gamma_1, \gamma_2 \neq 0$. -/
theorem zeroDiffusionGeneratingSymbol_zero_zero {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (η_ratio : ℝ) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio 0 0 = 0 := by
  simp [hγ₁, hγ₂]

/-- Attainment of the upper bound $2^{\gamma_1+1} + \eta_{\mathrm{ratio}} 2^{\gamma_2+1}$ by
`zeroDiffusionGeneratingSymbol` at $(\pi, \pi)$. -/
theorem zeroDiffusionGeneratingSymbol_pi_pi (γ₁ γ₂ η_ratio : ℝ) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio Real.pi Real.pi =
      2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1) := by
  rw [zeroDiffusionGeneratingSymbol_def, grunwaldSymbol_pi, grunwaldSymbol_pi]

/-- Joint continuity of `Function.uncurry (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio)` for
$\gamma_1, \gamma_2 > 0$. -/
theorem continuous_zeroDiffusionGeneratingSymbol {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (η_ratio : ℝ) :
    Continuous (Function.uncurry (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio)) := by
  have huncurry : Function.uncurry (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio) =
      fun p : ℝ × ℝ ↦ grunwaldSymbol γ₁ p.2 + η_ratio * grunwaldSymbol γ₂ p.1 := rfl
  rw [huncurry]
  exact ((continuous_grunwaldSymbol hγ₁).comp continuous_snd).add
    (continuous_const.mul ((continuous_grunwaldSymbol hγ₂).comp continuous_fst))

/-- Joint $C^1$ regularity of `Function.uncurry (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio)` on
$\mathbb{R}^2$ for $\gamma_1, \gamma_2 \in (1, 2)$. -/
theorem contDiff_zeroDiffusionGeneratingSymbol {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (η_ratio : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio)) := by
  have huncurry : Function.uncurry (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio) =
      fun p : ℝ × ℝ ↦ grunwaldSymbol γ₁ p.2 + η_ratio * grunwaldSymbol γ₂ p.1 := rfl
  rw [huncurry]
  exact ((contDiff_grunwaldSymbol hγ₁).comp contDiff_snd).add
    (contDiff_const.mul ((contDiff_grunwaldSymbol hγ₂).comp contDiff_fst))

/-- Nonnegativity of `zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio` on $[-\pi, \pi]^2$ for
$\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} \ge 0$. -/
theorem zeroDiffusionGeneratingSymbol_nonneg {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 ≤ η_ratio)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (-Real.pi) Real.pi)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-Real.pi) Real.pi) :
    0 ≤ zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ θ₂ := by
  rw [zeroDiffusionGeneratingSymbol_eq_swap]
  exact zeroDiffusionSymbol_nonneg hγ₁ hγ₂ hη hθ₂ hθ₁

/-- Upper bound $2^{\gamma_1+1} + \eta_{\mathrm{ratio}} 2^{\gamma_2+1}$ on
`zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio` over $[-\pi, \pi]^2$ for
$\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} \ge 0$. -/
theorem zeroDiffusionGeneratingSymbol_le {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 ≤ η_ratio)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (-Real.pi) Real.pi)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-Real.pi) Real.pi) :
    zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio θ₁ θ₂ ≤
      2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1) := by
  rw [zeroDiffusionGeneratingSymbol_eq_swap]
  exact zeroDiffusionSymbol_le hγ₁ hγ₂ hη hθ₂ hθ₁

/-- Exact BTTB generating-symbol representation of `zeroDiffusionMatrix`: for
$\gamma_1, \gamma_2 \in (1, 2)$, `Matrix.realBTTBSymbol N N
(zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio)` equals `zeroDiffusionMatrix N γ₁ γ₂ η_ratio`. -/
theorem realBTTBSymbol_zeroDiffusionGeneratingSymbol (N : ℕ) {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (η_ratio : ℝ) :
    Matrix.realBTTBSymbol N N (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio) =
      zeroDiffusionMatrix N γ₁ γ₂ η_ratio := by
  have h1 : Continuous (Function.uncurry (fun _ θ₂ : ℝ ↦ grunwaldSymbol γ₁ θ₂)) :=
    (continuous_grunwaldSymbol (by linarith [hγ₁.1])).comp continuous_snd
  have h2 : Continuous (Function.uncurry (fun θ₁ _ : ℝ ↦ η_ratio * grunwaldSymbol γ₂ θ₁)) :=
    continuous_const.mul ((continuous_grunwaldSymbol (by linarith [hγ₂.1])).comp continuous_fst)
  have hfn : zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio =
      (fun _ θ₂ : ℝ ↦ grunwaldSymbol γ₁ θ₂) +
        (fun θ₁ _ : ℝ ↦ η_ratio * grunwaldSymbol γ₂ θ₁) := by
    ext θ₁ θ₂
    simp
  have hfst : Matrix.realBTTBSymbol N N (fun θ₁ _ : ℝ ↦ η_ratio * grunwaldSymbol γ₂ θ₁) =
      η_ratio • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    have hsm : (fun θ₁ _ : ℝ ↦ η_ratio * grunwaldSymbol γ₂ θ₁) =
        η_ratio • (fun θ₁ _ : ℝ ↦ grunwaldSymbol γ₂ θ₁) := rfl
    rw [hsm, Matrix.realBTTBSymbol_smul, Matrix.realBTTBSymbol_fst_eq_kronecker_one,
      realToeplitzSymbol_grunwaldSymbol N hγ₂]
  have hsnd : Matrix.realBTTBSymbol N N (fun _ θ₂ : ℝ ↦ grunwaldSymbol γ₁ θ₂) =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁ := by
    rw [Matrix.realBTTBSymbol_snd_eq_one_kronecker_of_continuous N N
      (continuous_grunwaldSymbol (by linarith [hγ₁.1])),
      realToeplitzSymbol_grunwaldSymbol N hγ₁]
  rw [hfn, Matrix.realBTTBSymbol_add_of_continuous N N h1 h2, hsnd, hfst,
    zeroDiffusionMatrix_def]

/-- For $N = 3$, $\gamma_1 = 5/4$, $\gamma_2 = 7/4$, and every scalar $\eta \in \mathbb{R}$, the
literal BTTB matrix `Matrix.realBTTBSymbol 3 3 (zeroDiffusionSymbol (5 / 4) (7 / 4) η)` differs
from `zeroDiffusionMatrix 3 (5 / 4) (7 / 4) η`. -/
theorem realBTTBSymbol_zeroDiffusionSymbol_ne_zeroDiffusionMatrix (η : ℝ) :
    Matrix.realBTTBSymbol 3 3 (zeroDiffusionSymbol (5 / 4) (7 / 4) η) ≠
      zeroDiffusionMatrix 3 (5 / 4) (7 / 4) η := by
  intro heq
  have hγ₁ : (5 / 4 : ℝ) ∈ Set.Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  have hγ₂ : (7 / 4 : ℝ) ∈ Set.Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  rw [realBTTBSymbol_zeroDiffusionSymbol 3 hγ₁ hγ₂ η] at heq
  have h01 := congr_fun (congr_fun heq (0, 1)) (0, 0)
  have h02 := congr_fun (congr_fun heq (0, 2)) (0, 0)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    zeroDiffusionMatrix_apply, grunwaldMatrix_apply, grunwaldCoeff_zero, grunwaldCoeff_succ,
    smul_eq_mul, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at h01 h02
  norm_num at h01 h02
  linarith

/-- Concrete intended-domain counterexample on $(0, 1)^2 \times (0, 1)$ with $N = 3$, $M = 1$,
$\gamma_1 = 5/4 \in (1, 2)$, $\gamma_2 = 7/4 \in (1, 2)$, and zero diffusion $d = 0$, showing that
all mesh-diffusion parameters $\eta_1, \eta_2, \eta_2 / \eta_1$ are strictly positive while
`Matrix.realBTTBSymbol 3 3 (zeroDiffusionSymbol (5 / 4) (7 / 4) η)` does not equal
`zeroDiffusionMatrix 3 (5 / 4) (7 / 4) η`. -/
theorem zeroDiffusionMatrix_ne_realBTTBSymbol_counterexample :
    let P : RieszDiffusionPDE :=
      { xL := 0, xR := 1, yL := 0, yR := 1, T := 1
        γ₁ := 5 / 4, γ₂ := 7 / 4
        hx := by norm_num, hy := by norm_num, hT := by norm_num
        hγ₁ := ⟨by norm_num, by norm_num⟩
        hγ₂ := ⟨by norm_num, by norm_num⟩
        d := 0, f := 0, u₀ := 0 }
    let η := etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ 3
    0 < etaX P.xL P.xR P.T P.γ₁ 3 1 ∧
      0 < etaY P.yL P.yR P.T P.γ₂ 3 1 ∧
      etaY P.yL P.yR P.T P.γ₂ 3 1 / etaX P.xL P.xR P.T P.γ₁ 3 1 = η ∧
      0 < η ∧
      (∀ r : ℝ, Matrix.realBTTBSymbol 3 3 (zeroDiffusionSymbol P.γ₁ P.γ₂ r) ≠
        zeroDiffusionMatrix 3 P.γ₁ P.γ₂ r) ∧
      Matrix.realBTTBSymbol 3 3 (zeroDiffusionSymbol P.γ₁ P.γ₂ η) ≠
        zeroDiffusionMatrix 3 P.γ₁ P.γ₂ η := by
  dsimp only
  have hγ₁ : (5 / 4 : ℝ) ∈ Set.Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  have hγ₂ : (7 / 4 : ℝ) ∈ Set.Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  refine ⟨etaX_pos zero_lt_one zero_lt_one hγ₁ 3 Nat.one_pos,
    etaY_pos zero_lt_one zero_lt_one hγ₂ 3 Nat.one_pos,
    etaY_div_etaX_eq zero_lt_one zero_lt_one zero_lt_one hγ₁ hγ₂ 3 Nat.one_pos,
    etaRatio_pos zero_lt_one zero_lt_one hγ₁ hγ₂ 3,
    realBTTBSymbol_zeroDiffusionSymbol_ne_zeroDiffusionMatrix,
    realBTTBSymbol_zeroDiffusionSymbol_ne_zeroDiffusionMatrix _⟩

/-- For any continuous real-valued symbol $f$ on $[-\pi, \pi]^2$ satisfying
$f(|\theta_1|, |\theta_2|) = f(\theta_1, \theta_2)$, the complex Fourier BTTB matrix
`Matrix.bttbSymbol N N (fun θ₁ θ₂ ↦ (f θ₁ θ₂ : ℂ))` coincides with the entrywise real coercion of
`Matrix.realBTTBSymbol N N f`, which is real symmetric. -/
theorem bttbSymbol_eq_realBTTBSymbol_of_abs_even (N : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (heven : ∀ θ₁ θ₂, f |θ₁| |θ₂| = f θ₁ θ₂) :
    Matrix.bttbSymbol N N (fun θ₁ θ₂ ↦ (f θ₁ θ₂ : ℂ)) =
        (Matrix.realBTTBSymbol N N f).map Complex.ofReal ∧
      (Matrix.realBTTBSymbol N N f).IsSymm := by
  refine ⟨Matrix.bttbSymbol_ofReal_eq_map_realBTTBSymbol (fun θ₁ θ₂ ↦ ?_) hf,
    Matrix.isSymm_realBTTBSymbol N N f⟩
  rw [← heven (-θ₁) (-θ₂), abs_neg, abs_neg, heven θ₁ θ₂]

private lemma isHermitian_minEigenvalue_le_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.minEigenvalue ≤ hA.maxEigenvalue := by
  let i₀ : n := Classical.arbitrary n
  let v : n → ℝ := Pi.single i₀ 1
  have hv : v ⬝ᵥ v = 1 := by simp [v]
  have hlo := hA.minEigenvalue_mul_dotProduct_le v
  have hhi := hA.dotProduct_le_maxEigenvalue_mul v
  rw [hv, mul_one] at hlo hhi
  exact hlo.trans hhi

private lemma isHermitian_minEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.minEigenvalue = hB.minEigenvalue := by subst h; rfl

private lemma isHermitian_maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.maxEigenvalue = hB.maxEigenvalue := by subst h; rfl

/-- For any $C^1([-\pi, \pi]^2)$ real-valued symbol $f$ satisfying
$f(|\theta_1|, |\theta_2|) = f(\theta_1, \theta_2)$ and bounded between $f_{\min}$ and $f_{\max}$
on $[-\pi, \pi]^2$, the complex Fourier BTTB matrix coincides with the real symmetric matrix
`Matrix.realBTTBSymbol N N f`, and its extreme eigenvalues satisfy
$f_{\min} \le \lambda_{\min} \le \lambda_{\max} \le f_{\max}$. -/
theorem bttbSymbol_eigenvalues_mem_Icc (N : ℕ) [NeZero N] {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (heven : ∀ θ₁ θ₂, f |θ₁| |θ₂| = f θ₁ θ₂)
    {f_min f_max : ℝ}
    (h_min : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      f_min ≤ f θ₁ θ₂)
    (h_max : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      f θ₁ θ₂ ≤ f_max) :
    Matrix.bttbSymbol N N (fun θ₁ θ₂ ↦ (f θ₁ θ₂ : ℂ)) =
        (Matrix.realBTTBSymbol N N f).map Complex.ofReal ∧
      (Matrix.realBTTBSymbol N N f).IsSymm ∧
      f_min ≤ (Matrix.isHermitian_realBTTBSymbol N N f).minEigenvalue ∧
      (Matrix.isHermitian_realBTTBSymbol N N f).minEigenvalue ≤
        (Matrix.isHermitian_realBTTBSymbol N N f).maxEigenvalue ∧
      (Matrix.isHermitian_realBTTBSymbol N N f).maxEigenvalue ≤ f_max := by
  have hcont : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := hf.continuousOn
  obtain ⟨hreal, hsymm⟩ := bttbSymbol_eq_realBTTBSymbol_of_abs_even N hcont heven
  exact ⟨hreal, hsymm,
    Matrix.le_minEigenvalue_realBTTBSymbol hcont h_min,
    isHermitian_minEigenvalue_le_maxEigenvalue (Matrix.isHermitian_realBTTBSymbol N N f),
    Matrix.maxEigenvalue_realBTTBSymbol_le hcont h_max⟩

/-- Every diagonal entry of `Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)` equals
$2\gamma_1 + \eta_{\mathrm{ratio}} (2\gamma_2)$ for $\gamma_1, \gamma_2 \in (1, 2)$. -/
theorem realBTTBSymbol_zeroDiffusionSymbol_diag_eq (N : ℕ) {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (η_ratio : ℝ)
    (p : Fin N × Fin N) :
    Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio) p p =
      2 * γ₁ + η_ratio * (2 * γ₂) := by
  rcases p with ⟨i, j⟩
  rw [realBTTBSymbol_zeroDiffusionSymbol N hγ₁ hγ₂ η_ratio]
  simp

/-- For $\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} > 0$, the BTTB matrix
`Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)` is symmetric positive definite. -/
theorem posDef_realBTTBSymbol_zeroDiffusionSymbol (N : ℕ) {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    (Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)).PosDef := by
  refine Matrix.posDef_realBTTBSymbol_of_nonneg_of_continuous_pos'
    (continuous_zeroDiffusionSymbol (by linarith [hγ₁.1]) (by linarith [hγ₂.1]) η_ratio)
    (fun θ₁ hθ₁ θ₂ hθ₂ ↦ zeroDiffusionSymbol_nonneg hγ₁ hγ₂ hη.le hθ₁ hθ₂) ?_
  refine ⟨Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩,
    Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
  rw [zeroDiffusionSymbol_pi_pi]
  positivity

/-- Spectral enclosure for `Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)`: for
$\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} \ge 0$,
$0 \le \lambda_{\min} \le \lambda_{\max} \le 2^{\gamma_1 + 1} + \eta_{\mathrm{ratio}}
2^{\gamma_2 + 1}$. -/
theorem realBTTBSymbol_zeroDiffusionSymbol_eigenvalues_mem_Icc (N : ℕ) [NeZero N]
    {γ₁ γ₂ η_ratio : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2)
    (hη : 0 ≤ η_ratio) :
    0 ≤ (Matrix.isHermitian_realBTTBSymbol N N
        (zeroDiffusionSymbol γ₁ γ₂ η_ratio)).minEigenvalue ∧
      (Matrix.isHermitian_realBTTBSymbol N N
        (zeroDiffusionSymbol γ₁ γ₂ η_ratio)).minEigenvalue ≤
        (Matrix.isHermitian_realBTTBSymbol N N
          (zeroDiffusionSymbol γ₁ γ₂ η_ratio)).maxEigenvalue ∧
      (Matrix.isHermitian_realBTTBSymbol N N
        (zeroDiffusionSymbol γ₁ γ₂ η_ratio)).maxEigenvalue ≤
        2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1) := by
  obtain ⟨_, _, hmin, hmid, hmax⟩ :=
    bttbSymbol_eigenvalues_mem_Icc N
      (contDiff_zeroDiffusionSymbol hγ₁ hγ₂ η_ratio).contDiffOn
      (zeroDiffusionSymbol_abs γ₁ γ₂ η_ratio)
      (fun θ₁ hθ₁ θ₂ hθ₂ ↦ zeroDiffusionSymbol_nonneg hγ₁ hγ₂ hη hθ₁ hθ₂)
      (fun θ₁ hθ₁ θ₂ hθ₂ ↦ zeroDiffusionSymbol_le hγ₁ hγ₂ hη hθ₁ hθ₂)
  exact ⟨hmin, hmid, hmax⟩

/-- Spectral enclosure for the zero-diffusion BTTB matrix $A_N$: for
$\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} \ge 0$,
$0 \le \lambda_{\min}(A_N) \le \lambda_{\max}(A_N) \le
2^{\gamma_1 + 1} + \eta_{\mathrm{ratio}} 2^{\gamma_2 + 1}$. -/
theorem zeroDiffusionMatrix_eigenvalues_mem_Icc (N : ℕ) [NeZero N] {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 ≤ η_ratio) :
    0 ≤ (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_zeroDiffusionMatrix N γ₁ γ₂ η_ratio)).minEigenvalue ∧
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_zeroDiffusionMatrix N γ₁ γ₂ η_ratio)).minEigenvalue ≤
        (Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_zeroDiffusionMatrix N γ₁ γ₂ η_ratio)).maxEigenvalue ∧
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_zeroDiffusionMatrix N γ₁ γ₂ η_ratio)).maxEigenvalue ≤
        2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1) := by
  obtain ⟨_, _, hmin, hmid, hmax⟩ :=
    bttbSymbol_eigenvalues_mem_Icc N
      (contDiff_zeroDiffusionGeneratingSymbol hγ₁ hγ₂ η_ratio).contDiffOn
      (zeroDiffusionGeneratingSymbol_abs γ₁ γ₂ η_ratio)
      (fun θ₁ hθ₁ θ₂ hθ₂ ↦ zeroDiffusionGeneratingSymbol_nonneg hγ₁ hγ₂ hη hθ₁ hθ₂)
      (fun θ₁ hθ₁ θ₂ hθ₂ ↦ zeroDiffusionGeneratingSymbol_le hγ₁ hγ₂ hη hθ₁ hθ₂)
  have hgen := realBTTBSymbol_zeroDiffusionGeneratingSymbol N hγ₁ hγ₂ η_ratio
  have hcongr_min := isHermitian_minEigenvalue_congr
    (Matrix.isHermitian_realBTTBSymbol N N (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio))
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_zeroDiffusionMatrix N γ₁ γ₂ η_ratio)) hgen
  have hcongr_max := isHermitian_maxEigenvalue_congr
    (Matrix.isHermitian_realBTTBSymbol N N (zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio))
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_zeroDiffusionMatrix N γ₁ γ₂ η_ratio)) hgen
  rw [hcongr_min] at hmin hmid
  rw [hcongr_max] at hmid hmax
  exact ⟨hmin, hmid, hmax⟩

end ZeroDiffusionSymbol

end Papers.arxiv_2610_27017

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anis Bel Hadj Hassin and Matthias Ehrhardt, "Transparent Boundary Conditions for the
Time-Fractional Heat Equation on Metric Graphs", arXiv:2610.06631 (2026-10-05),
https://arxiv.org/abs/2610.06631. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2610.06631/README.md. -/

public import Papers.arxiv_2610_06631.LineTBC
public import Papers.arxiv_2610_06631.StarMetricGraph

import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.AbsolutelyContinuous

/-!
# Fractional Star-Graph Vertex TBC, β-Invariance, and Coupled Uniqueness

Formalizes Section 4 (`\label{sec:graph}`) of Anis Bel Hadj Hassin and Matthias Ehrhardt,
"Transparent Boundary Conditions for the Time-Fractional Heat Equation on Metric Graphs"
(`arXiv:2610.06631`, 2026-10-05):

1. **Metric-graph carrier bridge** (`Papers.«arxiv-2610.06631».starThreeGraph`,
   `Papers.«arxiv-2610.06631».starNBondGraph`, `Papers.«arxiv-2610.06631».starThreeAssembly`):
   imported from `Papers.«arxiv-2610.06631».StarMetricGraph`.
2. **Fractional vertex transparent boundary conditions (`\label{thm:vertex}`)**:
   - `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_caputo` and
     `Papers.«arxiv-2610.06631».starGraph_vertex_tbc`: homogeneous ($u_1(0, 0) = 0$) three-bond
     vertex TBC in Caputo and Abel convolution forms.
   - `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_impulsive_caputo` and
     `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_impulsive`: general non-quiescent vertex
     trace identity ($u_1(0, 0) \neq 0$ permitted) with the explicit singular impulsive term
     `((κ₂ + κ₃) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) * u₁ 0 0 * t ^ (-(β / 2))`.
3. **$\beta$-invariance of the diffusivity sum rule (`\label{prop:invariance}`)**:
   - `Papers.«arxiv-2610.06631».starGraph_sumRule_prefactor_iff` and
     `Papers.«arxiv-2610.06631».starGraph_sumRule_beta_invariant_iff`: operator-level equivalence
     across all $\beta \in (0, 1]$ and admissible $C^1$ boundary traces, iff
     $\kappa_1 = \kappa_2 + \kappa_3$.
4. **$n$-bond star graph generalization (`\label{thm:nbond}`)**:
   - `Papers.«arxiv-2610.06631».nBondStarGraph_vertex_tbc_impulsive_caputo`,
     `Papers.«arxiv-2610.06631».nBondStarGraph_vertex_tbc_caputo`,
     `Papers.«arxiv-2610.06631».nBondStarGraph_vertex_tbc`, and
     `Papers.«arxiv-2610.06631».nBondStarGraph_sumRule_beta_invariant_iff`.
5. **Uniqueness and Green's-function resolution (`\label{prop:wellposed}`)**:
   - `Papers.«arxiv-2610.06631».starGraph_coupled_wp_coeff_ne_zero`: algebraic simplification and
     nonvanishing of the Robin coefficient
     $\lambda(s) + (\kappa_2 + \kappa_3)/\kappa_1^2 \, s^{\beta / 2}$.
   - `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular`,
     `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular_norm_le`, and
     `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular_ode`: inhomogeneous Green's integral
     particular solution on $(-\infty, 0]$ for $L^1(-\infty, 0)$ continuous data, boundedness as
     $x \to -\infty$, and the pointwise ODE $y_{\mathrm{part}}'' - \lambda^2 y_{\mathrm{part}} = h$.
   - `Papers.«arxiv-2610.06631».starGraph_coupled_unique`: uniqueness of $(u_1, u_2, u_3)$ for
     the coupled three-bond star-graph problem without assuming $f_1^I(0) = 0$.

Joint intended-domain non-vacuity witnesses linking these theorems to `classicalHeatLineSol` and
`fractionalHeatLineSol` are proved in `Papers.«arxiv-2610.06631».NonVacuity`.

## Main declarations

- `Papers.«arxiv-2610.06631».nBondStarGraph_vertex_tbc_impulsive_caputo`,
  `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_caputo`,
  `Papers.«arxiv-2610.06631».starGraph_vertex_tbc`,
  `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_impulsive_caputo`,
  `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_impulsive`.
- `Papers.«arxiv-2610.06631».starGraph_sumRule_prefactor_iff`,
  `Papers.«arxiv-2610.06631».starGraph_sumRule_beta_invariant_iff`.
- `Papers.«arxiv-2610.06631».nBondStarGraph_vertex_tbc_caputo`,
  `Papers.«arxiv-2610.06631».nBondStarGraph_vertex_tbc`,
  `Papers.«arxiv-2610.06631».nBondStarGraph_sumRule_beta_invariant_iff`.
- `Papers.«arxiv-2610.06631».starGraph_coupled_wp_coeff_ne_zero`,
  `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular`,
  `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular_def`,
  `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular_norm_le`,
  `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular_ode`,
  `Papers.«arxiv-2610.06631».starGraph_coupled_unique`.

## Source correspondence

* `paper-6.tex`, Section 4 (`\label{sec:graph}`):
  - `\eqref{eq:fracheatgraph}`--`\eqref{eq:vertexconds}`:
    `Papers.«arxiv-2610.06631».starThreeGraph`, `Papers.«arxiv-2610.06631».starNBondGraph`,
    `Papers.«arxiv-2610.06631».starThreeAssembly`.
  - `\label{thm:vertex}` (`\eqref{eq:vertexTBC}`, `\eqref{eq:branchflux}`, `\eqref{eq:vertexLT}`,
    and the impulsive term for $f_1^I(0) \neq 0$ at lines 481--482):
    `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_caputo`,
    `Papers.«arxiv-2610.06631».starGraph_vertex_tbc`,
    `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_impulsive_caputo`,
    `Papers.«arxiv-2610.06631».starGraph_vertex_tbc_impulsive`.
  - `\label{prop:invariance}` (`\eqref{eq:sumrule2}`, `\eqref{eq:TBCext1}`):
    `Papers.«arxiv-2610.06631».starGraph_sumRule_prefactor_iff`,
    `Papers.«arxiv-2610.06631».starGraph_sumRule_beta_invariant_iff`.
  - `\label{thm:nbond}` (`\eqref{eq:nbondTBC}`, `\eqref{eq:nbond-prefactor}`):
    `Papers.«arxiv-2610.06631».nBondStarGraph_vertex_tbc_caputo`,
    `Papers.«arxiv-2610.06631».nBondStarGraph_vertex_tbc`,
    `Papers.«arxiv-2610.06631».nBondStarGraph_sumRule_beta_invariant_iff`.
  - `\label{prop:wellposed}` (`\eqref{eq:wp-ode}`--`\eqref{eq:wp-coeff}`):
    `Papers.«arxiv-2610.06631».starGraph_coupled_wp_coeff_ne_zero`,
    `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular`,
    `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular_norm_le`,
    `Papers.«arxiv-2610.06631».leftHalfLineGreenParticular_ode`,
    `Papers.«arxiv-2610.06631».starGraph_coupled_unique`.
-/

@[expose] public section

open Filter MeasureTheory MetricGraph Set
open scoped Topology

namespace Papers.arxiv_2610_06631

/-! ### Theorem 7 (`\label{thm:vertex}`): Fractional Vertex TBC and Impulsive Variant -/

section VertexTBC

private lemma integrableOn_and_setIntegral_finset_sum_Ioi {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ j ∈ s, IntegrableOn (f j) (Ioi 0)) :
    IntegrableOn (fun t ↦ ∑ j ∈ s, f j t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ∑ j ∈ s, f j t) = ∑ j ∈ s, ∫ t in Ioi (0 : ℝ), f j t := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun i r hir ih hf ↦ ?_
  have hi : IntegrableOn (f i) (Ioi 0) := hf i (Finset.mem_insert_self i r)
  obtain ⟨hr_sum, hr_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  simp_rw [Finset.sum_insert hir]
  exact ⟨hi.add hr_sum, by rw [integral_add hi hr_sum, hr_eq]⟩

private lemma oneSidedLaplace_vertex_kirchhoff_nBond
    {ι : Type*} (s : Finset ι) {β κ₁ : ℝ} {κ : ι → ℝ}
    {u₁ : ℝ → ℝ → ℝ} {u : ι → ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hκ : ∀ j ∈ s, 0 < κ j)
    (hsol : ∀ j ∈ s, IsFractionalHeatSolOn (Ioi 0) β (κ j) (u j))
    (hu0 : ∀ j ∈ s, ∀ x > 0, u j x 0 = 0)
    (hreg : ∀ j ∈ s, IsRightHalfLineLaplaceRegular (u j))
    (hcont : ∀ j ∈ s, ∀ t > 0, u j 0 t = u₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      ∑ j ∈ s, (κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0)
    {z : ℂ} (hz : 0 < z.re) :
    (κ₁ : ℂ) ^ 2 *
        PaleyWiener.oneSidedLaplace
          (fun t : ℝ ↦ ((derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 : ℝ) : ℂ)) z =
      -((∑ j ∈ s, κ j : ℝ) : ℂ) * z ^ ((β / 2 : ℝ) : ℂ) *
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u₁ 0 t : ℂ)) z := by
  have hcongr_eq :
      (κ₁ : ℂ) ^ 2 *
          PaleyWiener.oneSidedLaplace
            (fun t : ℝ ↦ ((derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 : ℝ) : ℂ)) z =
        ∑ j ∈ s, ((κ j : ℂ) ^ 2 *
          PaleyWiener.oneSidedLaplace
            (fun t : ℝ ↦ ((derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ)) z) := by
    have h1 :
        (κ₁ : ℂ) ^ 2 *
            PaleyWiener.oneSidedLaplace
              (fun t : ℝ ↦ ((derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 : ℝ) : ℂ)) z =
          ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
            (((κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 : ℝ)) : ℂ) := by
      rw [PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      push_cast; ring
    have h2 :
        ∑ j ∈ s, ((κ j : ℂ) ^ 2 *
            PaleyWiener.oneSidedLaplace
              (fun t : ℝ ↦ ((derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ)) z) =
          ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
            ((∑ j ∈ s, (κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ) := by
      have hterm_int : ∀ j ∈ s, IntegrableOn
          (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
            (((κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ)) (Ioi 0) := by
        intro j hj
        have hi := ((hreg j hj).integrableOn_laplace_spatialDerivWithin le_rfl hz).const_mul
          ((κ j : ℂ) ^ 2)
        refine IntegrableOn.congr_fun hi (fun t _ ↦ ?_) measurableSet_Ioi
        push_cast; ring
      have hsum_int :
          ∑ j ∈ s, ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
              (((κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ) =
            ∫ t in Ioi (0 : ℝ), ∑ j ∈ s, Complex.exp (-z * (t : ℂ)) *
              (((κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ) :=
        (integrableOn_and_setIntegral_finset_sum_Ioi s _ hterm_int).2.symm
      calc ∑ j ∈ s, ((κ j : ℂ) ^ 2 *
              PaleyWiener.oneSidedLaplace
                (fun t : ℝ ↦ ((derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ)) z)
          = ∑ j ∈ s, ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
              (((κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            push_cast; ring
        _ = ∫ t in Ioi (0 : ℝ), ∑ j ∈ s, Complex.exp (-z * (t : ℂ)) *
              (((κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ) := hsum_int
        _ = ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
              ((∑ j ∈ s, (κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1; push_cast; rfl
    rw [h1, h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [hkirch t ht]
  rw [hcongr_eq]
  have hbranch : ∀ j ∈ s,
      (κ j : ℂ) ^ 2 *
          PaleyWiener.oneSidedLaplace
            (fun t : ℝ ↦ ((derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ)) z =
        -(κ j : ℂ) * z ^ ((β / 2 : ℝ) : ℂ) *
          PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u₁ 0 t : ℂ)) z := by
    intro j hj
    have hκj_ne : (κ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hκ j hj).ne'
    have hflux := oneSidedLaplace_exterior_flux_eq hβ0 hβ1 (hκ j hj)
      (hsol j hj) (hu0 j hj) (hreg j hj) hz
    have htrace :
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u j 0 t : ℂ)) z =
          PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u₁ 0 t : ℂ)) z := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [hcont j hj t ht]
    rw [hflux, htrace]
    field_simp [hκj_ne]
  rw [Finset.sum_congr rfl hbranch, ← Finset.sum_mul, ← Finset.sum_mul]
  congr 1; congr 1
  simp only [← Finset.sum_neg_distrib, Complex.ofReal_sum]

private lemma integrableOn_flux_of_kirchhoff_nBond
    {ι : Type*} (s : Finset ι) {κ₁ : ℝ} {κ : ι → ℝ}
    {u₁ : ℝ → ℝ → ℝ} {u : ι → ℝ → ℝ → ℝ}
    (hκ₁ : 0 < κ₁)
    (hreg : ∀ j ∈ s, IsRightHalfLineLaplaceRegular (u j))
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      ∑ j ∈ s, (κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ((derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 : ℝ) : ℂ)) (Ioi 0) := by
  have hsum_int : IntegrableOn
      (fun t : ℝ ↦ ∑ j ∈ s, Complex.exp (-z * (t : ℂ)) *
        (((κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ)) (Ioi 0) := by
    refine (integrableOn_and_setIntegral_finset_sum_Ioi s _ fun j hj ↦ ?_).1
    have hi0 := ((hreg j hj).integrableOn_laplace_spatialDerivWithin le_rfl hz).const_mul
      ((κ j : ℂ) ^ 2)
    exact IntegrableOn.congr_fun hi0 (fun t _ ↦ by push_cast; ring) measurableSet_Ioi
  have hmul := hsum_int.const_mul (((κ₁ : ℂ) ^ 2)⁻¹)
  have hκ₁_ne : κ₁ ^ 2 ≠ 0 := pow_ne_zero 2 hκ₁.ne'
  have hκ₁_c : (κ₁ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hκ₁.ne')
  refine IntegrableOn.congr_fun hmul (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have hk_eq : derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      (κ₁ ^ 2)⁻¹ * ∑ j ∈ s, (κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 := by
    rw [← hkirch t ht, inv_mul_cancel_left₀ hκ₁_ne]
  change ((κ₁ : ℂ) ^ 2)⁻¹ * (∑ j ∈ s, Complex.exp (-z * (t : ℂ)) *
      (((κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0 : ℝ) : ℂ)) =
    Complex.exp (-z * (t : ℂ)) * ((derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 : ℝ) : ℂ)
  rw [hk_eq, ← Finset.mul_sum]
  push_cast
  field_simp [hκ₁_c]

/-- General inhomogeneous Laplace-domain-to-time-domain vertex TBC on an `n`-bond star graph:
without assuming $u_1(0, 0) = 0$, the outgoing fluxes produce both the Caputo term and the
impulsive boundary-jump term
$$\frac{\sum_{j} \kappa_j}{\kappa_1^2\,\Gamma(1 - \beta/2)}\,u_1(0, 0)\,t^{-\beta/2}.$$ -/
theorem nBondStarGraph_vertex_tbc_impulsive_caputo
    {ι : Type*} (s : Finset ι) {β κ₁ : ℝ} {κ : ι → ℝ}
    {u₁ : ℝ → ℝ → ℝ} {u : ι → ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁) (hκ : ∀ j ∈ s, 0 < κ j)
    (hsol : ∀ j ∈ s, IsFractionalHeatSolOn (Ioi 0) β (κ j) (u j))
    (hu0 : ∀ j ∈ s, ∀ x > 0, u j x 0 = 0)
    (hreg : ∀ j ∈ s, IsRightHalfLineLaplaceRegular (u j))
    (hcont : ∀ j ∈ s, ∀ t > 0, u j 0 t = u₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      ∑ j ∈ s, (κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0)
    (hu₁_cd : ∀ T > 0, ContDiffOn ℝ 1 (u₁ 0) (Icc 0 T))
    (hu₁_lap : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (u₁ 0 t : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * ((deriv (u₁ 0) t : ℝ) : ℂ))
        (Ioi 0))
    (hu₁_flux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u₁ x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      -((∑ j ∈ s, κ j) / κ₁ ^ 2) * caputoTimeDeriv (β / 2) (u₁ 0) t -
        ((∑ j ∈ s, κ j) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) * u₁ 0 0 * t ^ (-(β / 2)) := by
  have hu₁_ac : ∀ T > 0, AbsolutelyContinuousOnInterval (u₁ 0) 0 T := fun T hT ↦ by
    have hc : ContDiffOn ℝ 1 (u₁ 0) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact hu₁_cd T hT
    exact hc.absolutelyContinuousOnInterval
  have hu₁_flux_int : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
        ((derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 : ℝ) : ℂ)) (Ioi 0) :=
    fun _ hz ↦ integrableOn_flux_of_kirchhoff_nBond s hκ₁ hreg hkirch hz
  let c₀ : ℝ := (∑ j ∈ s, κ j) / κ₁ ^ 2
  let f₀ : ℝ → ℝ := fun τ ↦ derivWithin (fun x ↦ u₁ x τ) (Iic 0) 0
  let g₀ : ℝ → ℝ := fun τ ↦ -c₀ * caputoTimeDeriv (β / 2) (u₁ 0) τ -
    (c₀ / Real.Gamma (1 - β / 2)) * u₁ 0 0 * τ ^ (-(β / 2))
  have hGamma_pos : 0 < Real.Gamma (1 - β / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg₀_cont : ContinuousOn g₀ (Ioi 0) := by
    have hc1 : ContinuousOn (caputoTimeDeriv (β / 2) (u₁ 0)) (Ioi 0) := by
      intro τ (hτ : 0 < τ)
      have hc := continuousOn_caputoTimeDeriv_of_lt_one (α := β / 2) (b := τ + 1)
        (by linarith) (by linarith) (hu₁_cd (τ + 1) (by linarith))
      exact (hc.continuousAt (Icc_mem_nhds hτ (by linarith))).continuousWithinAt
    have hc2 : ContinuousOn (fun τ : ℝ ↦ τ ^ (-(β / 2))) (Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun τ hτ ↦ Or.inl (ne_of_gt hτ)
    exact (continuousOn_const.mul hc1).sub
      ((continuousOn_const.mul continuousOn_const).mul hc2)
  have hrpow_int_fn : ∀ z : ℂ, 0 < z.re → IntegrableOn
      (fun τ : ℝ ↦ Complex.exp (-z * (τ : ℂ)) * ((τ ^ (-(β / 2)) : ℝ) : ℂ)) (Ioi 0) := by
    intro z hz
    have hbase := Complex.integrableOn_cexp_neg_mul_cpow_Ioi (μ := ((1 - β / 2 : ℝ) : ℂ))
      (by simpa using (by linarith : 0 < 1 - β / 2)) hz
    refine IntegrableOn.congr_fun hbase (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
    rw [Complex.ofReal_cpow hτ.le]
    congr 2
    push_cast; ring
  have hg₀_int : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-z * (τ : ℂ)) * (g₀ τ : ℂ)) (Ioi 0) := by
    intro z hz
    have hcap_int := integrableOn_cexp_neg_mul_ofReal_caputoTimeDeriv (α := β / 2)
      (by linarith) hz (hu₁_lap z hz).2
    have h1 := hcap_int.const_mul (-(c₀ : ℂ))
    have h2 := (hrpow_int_fn z hz).const_mul
      ((((c₀ / Real.Gamma (1 - β / 2)) * u₁ 0 0 : ℝ) : ℂ))
    refine IntegrableOn.congr_fun (h1.sub h2) (fun τ _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₀, Pi.sub_apply]
    push_cast; ring
  have hlap : ∀ z : ℂ, 0 < z.re →
      PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (f₀ τ : ℂ)) z =
        PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (g₀ τ : ℂ)) z := by
    intro z hz
    have hL1 := oneSidedLaplace_vertex_kirchhoff_nBond s hβ0 hβ1 hκ hsol hu0 hreg hcont hkirch hz
    have hκ₁_ne : (κ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₁.ne'
    have hL1' : PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (f₀ τ : ℂ)) z =
        -(c₀ : ℂ) * z ^ ((β / 2 : ℝ) : ℂ) *
          PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (u₁ 0 τ : ℂ)) z := by
      have hdiv := congrArg (fun w : ℂ ↦ ((κ₁ : ℂ) ^ 2)⁻¹ * w) hL1
      dsimp only [f₀, c₀]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hκ₁_ne), one_mul] at hdiv
      rw [hdiv]
      push_cast; ring
    have hLcap := oneSidedLaplace_ofReal_caputoTimeDeriv (α := β / 2) (by linarith) hz
      hu₁_ac (hu₁_lap z hz).1 (hu₁_lap z hz).2
    have hLrpow := MeasureTheory.oneSidedLaplace_rpow_sub_one (α := 1 - β / 2) (z := z)
      (by linarith) hz
    have hcap_int := integrableOn_cexp_neg_mul_ofReal_caputoTimeDeriv (α := β / 2)
      (by linarith) hz (hu₁_lap z hz).2
    have hg_lap : PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ (g₀ τ : ℂ)) z =
        -(c₀ : ℂ) * PaleyWiener.oneSidedLaplace
          (fun τ : ℝ ↦ ((caputoTimeDeriv (β / 2) (u₁ 0) τ : ℝ) : ℂ)) z -
        (((c₀ / Real.Gamma (1 - β / 2)) * u₁ 0 0 : ℝ) : ℂ) *
          PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ ((τ ^ (-(β / 2)) : ℝ) : ℂ)) z := by
      have hsplit : (fun τ : ℝ ↦ Complex.exp (-z * (τ : ℂ)) * (g₀ τ : ℂ)) =
          fun τ : ℝ ↦
            (-(c₀ : ℂ) *
              (Complex.exp (-z * (τ : ℂ)) * ((caputoTimeDeriv (β / 2) (u₁ 0) τ : ℝ) : ℂ))) -
            ((((c₀ / Real.Gamma (1 - β / 2)) * u₁ 0 0 : ℝ) : ℂ) *
              (Complex.exp (-z * (τ : ℂ)) * ((τ ^ (-(β / 2)) : ℝ) : ℂ))) := by
        ext τ; dsimp only [g₀]; push_cast; ring
      rw [PaleyWiener.oneSidedLaplace_def, hsplit,
        integral_sub (hcap_int.const_mul _) ((hrpow_int_fn z hz).const_mul _),
        integral_const_mul, integral_const_mul,
        ← PaleyWiener.oneSidedLaplace_def, ← PaleyWiener.oneSidedLaplace_def]
    rw [hL1', hg_lap, hLcap]
    have hrpow_eq : PaleyWiener.oneSidedLaplace (fun τ : ℝ ↦ ((τ ^ (-(β / 2)) : ℝ) : ℂ)) z =
        (Real.Gamma (1 - β / 2) : ℂ) * z ^ ((β / 2 - 1 : ℝ) : ℂ) := by
      have h1 : (fun τ : ℝ ↦ ((τ ^ (-(β / 2)) : ℝ) : ℂ)) =
          fun τ : ℝ ↦ ((τ ^ (1 - β / 2 - 1) : ℝ) : ℂ) := by
        ext τ; congr 2; ring
      rw [h1, hLrpow]
      congr 2; push_cast; ring
    rw [hrpow_eq]
    have hGamma_c : (Real.Gamma (1 - β / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGamma_pos.ne'
    have hcancel : (((c₀ / Real.Gamma (1 - β / 2)) * u₁ 0 0 : ℝ) : ℂ) *
        ((Real.Gamma (1 - β / 2) : ℂ) * z ^ ((β / 2 - 1 : ℝ) : ℂ)) =
        (c₀ : ℂ) * (z ^ ((β / 2 - 1 : ℝ) : ℂ) * (u₁ 0 0 : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_div]
      calc ((c₀ : ℂ) / (Real.Gamma (1 - β / 2) : ℂ) * (u₁ 0 0 : ℂ)) *
            ((Real.Gamma (1 - β / 2) : ℂ) * z ^ ((β / 2 - 1 : ℝ) : ℂ))
          = ((c₀ : ℂ) / (Real.Gamma (1 - β / 2) : ℂ) * (Real.Gamma (1 - β / 2) : ℂ)) *
              (z ^ ((β / 2 - 1 : ℝ) : ℂ) * (u₁ 0 0 : ℂ)) := by ring
        _ = (c₀ : ℂ) * (z ^ ((β / 2 - 1 : ℝ) : ℂ) * (u₁ 0 0 : ℂ)) := by
              rw [div_mul_cancel₀ _ hGamma_c]
    rw [hcancel]
    ring
  have hres := eqOn_Ioi_of_oneSidedLaplace_eq_of_re_pos hu₁_flux_cont hg₀_cont hu₁_flux_int
    hg₀_int hlap ht
  dsimp only [f₀, g₀, c₀] at hres
  rw [hres]
  ring

/-- General three-bond vertex TBC in Caputo form when $u_1(0, 0)$ is not assumed to vanish:
$$\frac{\partial u_1}{\partial x}(0, t) =
  -\frac{\kappa_2 + \kappa_3}{\kappa_1^2}\, D_t^{\beta / 2} u_1(0, t) -
  \frac{\kappa_2 + \kappa_3}{\kappa_1^2\,\Gamma(1 - \beta/2)}\, u_1(0, 0)\, t^{-\beta / 2}.$$ -/
theorem starGraph_vertex_tbc_impulsive_caputo {β κ₁ κ₂ κ₃ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hsol₂ : IsFractionalHeatSolOn (Ioi 0) β κ₂ u₂)
    (hsol₃ : IsFractionalHeatSolOn (Ioi 0) β κ₃ u₃)
    (hu₂0 : ∀ x > 0, u₂ x 0 = 0)
    (hu₃0 : ∀ x > 0, u₃ x 0 = 0)
    (hreg₂ : IsRightHalfLineLaplaceRegular u₂)
    (hreg₃ : IsRightHalfLineLaplaceRegular u₃)
    (hcont₂ : ∀ t > 0, u₂ 0 t = u₁ 0 t)
    (hcont₃ : ∀ t > 0, u₃ 0 t = u₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      κ₂ ^ 2 * derivWithin (fun x ↦ u₂ x t) (Ici 0) 0 +
      κ₃ ^ 2 * derivWithin (fun x ↦ u₃ x t) (Ici 0) 0)
    (hu₁_cd : ∀ T > 0, ContDiffOn ℝ 1 (u₁ 0) (Icc 0 T))
    (hu₁_lap : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u₁ 0 t : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u₁ 0) t : ℝ) : ℂ))
        (Ioi 0))
    (hu₁_flux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u₁ x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      -((κ₂ + κ₃) / κ₁ ^ 2) * caputoTimeDeriv (β / 2) (u₁ 0) t -
        ((κ₂ + κ₃) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) * u₁ 0 0 * t ^ (-(β / 2)) := by
  let κ : Bool → ℝ := fun b ↦ bif b then κ₃ else κ₂
  let u : Bool → ℝ → ℝ → ℝ := fun b ↦ bif b then u₃ else u₂
  have himp := nBondStarGraph_vertex_tbc_impulsive_caputo (Finset.univ : Finset Bool)
    (κ := κ) (u := u) hβ0 hβ1 hκ₁
    (fun b _ ↦ by cases b <;> assumption)
    (fun b _ ↦ by cases b <;> assumption)
    (fun b _ ↦ by cases b <;> assumption)
    (fun b _ ↦ by cases b <;> assumption)
    (fun b _ ↦ by cases b <;> assumption)
    (fun τ hτ ↦ by
      rw [Fintype.sum_bool]
      simpa [κ, u, add_comm] using hkirch τ hτ)
    hu₁_cd hu₁_lap hu₁_flux_cont ht
  have hsum_k : (∑ b : Bool, κ b) = κ₂ + κ₃ := by
    rw [Fintype.sum_bool]
    dsimp [κ]
    exact add_comm κ₃ κ₂
  rwa [hsum_k] at himp

/-- **Fractional vertex transparent boundary condition** (Caputo form, three-bond star graph
under $u_1(0, 0) = 0$):
$$\frac{\partial u_1}{\partial x}(0, t) =
  -\frac{\kappa_2 + \kappa_3}{\kappa_1^2}\, D_t^{\beta / 2} u_1(0, t).$$ -/
theorem starGraph_vertex_tbc_caputo {β κ₁ κ₂ κ₃ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hsol₂ : IsFractionalHeatSolOn (Ioi 0) β κ₂ u₂)
    (hsol₃ : IsFractionalHeatSolOn (Ioi 0) β κ₃ u₃)
    (hu₂0 : ∀ x > 0, u₂ x 0 = 0)
    (hu₃0 : ∀ x > 0, u₃ x 0 = 0)
    (hreg₂ : IsRightHalfLineLaplaceRegular u₂)
    (hreg₃ : IsRightHalfLineLaplaceRegular u₃)
    (hcont₂ : ∀ t > 0, u₂ 0 t = u₁ 0 t)
    (hcont₃ : ∀ t > 0, u₃ 0 t = u₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      κ₂ ^ 2 * derivWithin (fun x ↦ u₂ x t) (Ici 0) 0 +
      κ₃ ^ 2 * derivWithin (fun x ↦ u₃ x t) (Ici 0) 0)
    (hu₁00 : u₁ 0 0 = 0)
    (hu₁_cd : ∀ T > 0, ContDiffOn ℝ 1 (u₁ 0) (Icc 0 T))
    (hu₁_lap : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u₁ 0 t : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u₁ 0) t : ℝ) : ℂ))
        (Ioi 0))
    (hu₁_flux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u₁ x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      -((κ₂ + κ₃) / κ₁ ^ 2) * caputoTimeDeriv (β / 2) (u₁ 0) t := by
  have himp := starGraph_vertex_tbc_impulsive_caputo hβ0 hβ1 hκ₁ hκ₂ hκ₃ hsol₂ hsol₃ hu₂0 hu₃0
    hreg₂ hreg₃ hcont₂ hcont₃ hkirch hu₁_cd hu₁_lap hu₁_flux_cont ht
  simpa [hu₁00] using himp

/-- **Fractional vertex transparent boundary condition** (Abel convolution form, three-bond star
graph under $u_1(0, 0) = 0$):
$$\frac{\partial u_1}{\partial x}(0, t) =
  -\frac{\kappa_2 + \kappa_3}{\kappa_1^2\,\Gamma(1 - \beta/2)}
  \int_0^t (t - \tau)^{-\beta / 2}\,\frac{\partial u_1(0, \tau)}{\partial \tau}\,
  \mathrm{d}\tau.$$ -/
theorem starGraph_vertex_tbc {β κ₁ κ₂ κ₃ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hsol₂ : IsFractionalHeatSolOn (Ioi 0) β κ₂ u₂)
    (hsol₃ : IsFractionalHeatSolOn (Ioi 0) β κ₃ u₃)
    (hu₂0 : ∀ x > 0, u₂ x 0 = 0)
    (hu₃0 : ∀ x > 0, u₃ x 0 = 0)
    (hreg₂ : IsRightHalfLineLaplaceRegular u₂)
    (hreg₃ : IsRightHalfLineLaplaceRegular u₃)
    (hcont₂ : ∀ t > 0, u₂ 0 t = u₁ 0 t)
    (hcont₃ : ∀ t > 0, u₃ 0 t = u₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      κ₂ ^ 2 * derivWithin (fun x ↦ u₂ x t) (Ici 0) 0 +
      κ₃ ^ 2 * derivWithin (fun x ↦ u₃ x t) (Ici 0) 0)
    (hu₁00 : u₁ 0 0 = 0)
    (hu₁_cd : ∀ T > 0, ContDiffOn ℝ 1 (u₁ 0) (Icc 0 T))
    (hu₁_lap : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u₁ 0 t : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u₁ 0) t : ℝ) : ℂ))
        (Ioi 0))
    (hu₁_flux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u₁ x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      -((κ₂ + κ₃) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) *
        ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv (u₁ 0) τ := by
  rw [starGraph_vertex_tbc_caputo hβ0 hβ1 hκ₁ hκ₂ hκ₃ hsol₂ hsol₃ hu₂0 hu₃0 hreg₂ hreg₃
      hcont₂ hcont₃ hkirch hu₁00 hu₁_cd hu₁_lap hu₁_flux_cont ht,
    caputoTimeDeriv_eq_integral (by linarith) ht.le (u₁ 0)]
  simp only [smul_eq_mul]
  ring

/-- General three-bond vertex TBC when $u_1(0, 0)$ is not assumed to vanish (Abel form plus
the explicit impulsive term
$-(\kappa_2 + \kappa_3)/(\kappa_1^2 \Gamma(1 - \beta/2)) u_1(0, 0) t^{-\beta/2}$). -/
theorem starGraph_vertex_tbc_impulsive {β κ₁ κ₂ κ₃ : ℝ} {u₁ u₂ u₃ : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hsol₂ : IsFractionalHeatSolOn (Ioi 0) β κ₂ u₂)
    (hsol₃ : IsFractionalHeatSolOn (Ioi 0) β κ₃ u₃)
    (hu₂0 : ∀ x > 0, u₂ x 0 = 0)
    (hu₃0 : ∀ x > 0, u₃ x 0 = 0)
    (hreg₂ : IsRightHalfLineLaplaceRegular u₂)
    (hreg₃ : IsRightHalfLineLaplaceRegular u₃)
    (hcont₂ : ∀ t > 0, u₂ 0 t = u₁ 0 t)
    (hcont₃ : ∀ t > 0, u₃ 0 t = u₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      κ₂ ^ 2 * derivWithin (fun x ↦ u₂ x t) (Ici 0) 0 +
      κ₃ ^ 2 * derivWithin (fun x ↦ u₃ x t) (Ici 0) 0)
    (hu₁_cd : ∀ T > 0, ContDiffOn ℝ 1 (u₁ 0) (Icc 0 T))
    (hu₁_lap : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (u₁ 0 t : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((deriv (u₁ 0) t : ℝ) : ℂ))
        (Ioi 0))
    (hu₁_flux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u₁ x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      -((κ₂ + κ₃) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) *
          (∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv (u₁ 0) τ) -
        ((κ₂ + κ₃) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) * u₁ 0 0 * t ^ (-(β / 2)) := by
  rw [starGraph_vertex_tbc_impulsive_caputo hβ0 hβ1 hκ₁ hκ₂ hκ₃ hsol₂ hsol₃ hu₂0 hu₃0 hreg₂ hreg₃
      hcont₂ hcont₃ hkirch hu₁_cd hu₁_lap hu₁_flux_cont ht,
    caputoTimeDeriv_eq_integral (by linarith) ht.le (u₁ 0)]
  simp only [smul_eq_mul]
  ring

end VertexTBC

/-! ### Proposition 8 (`\label{prop:invariance}`): $\beta$-Invariance of the Sum Rule -/

section SumRuleInvariance

/-- Scalar prefactor characterization of the three-bond transparency condition:
$-(\kappa_2 + \kappa_3) / \kappa_1^2 = -1 / \kappa_1 \iff \kappa_1 = \kappa_2 + \kappa_3$ for
$\kappa_1 \neq 0$. -/
theorem starGraph_sumRule_prefactor_iff {κ₁ : ℝ} (hκ₁ : κ₁ ≠ 0) (κ₂ κ₃ : ℝ) :
    -((κ₂ + κ₃) / κ₁ ^ 2) = -(1 / κ₁) ↔ κ₁ = κ₂ + κ₃ := by
  have hsq : κ₁ ^ 2 ≠ 0 := pow_ne_zero 2 hκ₁
  constructor <;> intro h
  · have hmul := congrArg (fun r ↦ -(κ₁ ^ 2) * r) h
    field_simp [hsq, hκ₁] at hmul
    linarith
  · rw [← h]
    field_simp [hκ₁]

/-- **$\beta$-invariance of the diffusivity sum rule**: for $\kappa_1 > 0$, the fractional vertex
TBC operator on $(0, \infty)$ agrees with the single-bond exterior TBC operator of diffusivity
$\kappa_1$ for every $\beta \in (0, 1]$ and every $C^1$ boundary trace vanishing at $t = 0$ if and
only if $\kappa_1 = \kappa_2 + \kappa_3$. -/
theorem starGraph_sumRule_beta_invariant_iff {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (κ₂ κ₃ : ℝ) :
    (∀ β ∈ Ioc (0 : ℝ) 1, ∀ g : ℝ → ℝ, g 0 = 0 → (∀ T > 0, ContDiffOn ℝ 1 g (Icc 0 T)) →
      ∀ t > 0,
        -((κ₂ + κ₃) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv g τ =
          -(1 / (κ₁ * Real.Gamma (1 - β / 2))) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv g τ) ↔
      κ₁ = κ₂ + κ₃ := by
  constructor
  · intro h
    have h1 := h 1 ⟨zero_lt_one, le_rfl⟩ (fun τ ↦ τ) rfl
      (fun _ _ ↦ contDiff_id.contDiffOn) 1 one_pos
    have hG_pos : 0 < Real.Gamma (1 - (1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hint : ∫ τ in (0 : ℝ)..(1 : ℝ), (1 - τ) ^ (-((1 : ℝ) / 2)) * deriv (fun s : ℝ ↦ s) τ =
        2 := by
      have hsub : (∫ τ in (0 : ℝ)..(1 : ℝ), (1 - τ) ^ (-((1 : ℝ) / 2)) *
            deriv (fun s : ℝ ↦ s) τ) =
          ∫ τ in (0 : ℝ)..(1 : ℝ), (1 - τ) ^ (-((1 : ℝ) / 2)) := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp
      rw [hsub, integral_sub_rpow_half_order (β := 1) le_rfl 1]
      norm_num
    rw [hint] at h1
    have hmul : -((κ₂ + κ₃) / κ₁ ^ 2) = -(1 / κ₁) := by
      have hG_ne : Real.Gamma (1 - (1 : ℝ) / 2) ≠ 0 := hG_pos.ne'
      have hκ_ne : κ₁ ≠ 0 := hκ₁.ne'
      have h2 := congrArg (fun r ↦ (Real.Gamma (1 - (1 : ℝ) / 2) / 2) * r) h1
      calc -((κ₂ + κ₃) / κ₁ ^ 2)
          = (Real.Gamma (1 - (1 : ℝ) / 2) / 2) *
              (-((κ₂ + κ₃) / (κ₁ ^ 2 * Real.Gamma (1 - (1 : ℝ) / 2))) * 2) := by
            field_simp [hG_ne, hκ_ne]
        _ = (Real.Gamma (1 - (1 : ℝ) / 2) / 2) *
              (-(1 / (κ₁ * Real.Gamma (1 - (1 : ℝ) / 2))) * 2) := h2
        _ = -(1 / κ₁) := by field_simp [hG_ne, hκ_ne]
    exact (starGraph_sumRule_prefactor_iff hκ₁.ne' κ₂ κ₃).mp hmul
  · intro hsum β _ g _ _ t _
    rw [← hsum]
    have hκ₁_ne : κ₁ ≠ 0 := hκ₁.ne'
    have hpow : κ₁ / κ₁ ^ 2 = 1 / κ₁ := by field_simp [hκ₁_ne]
    calc -(κ₁ / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) *
          ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv g τ
        = (-(κ₁ / κ₁ ^ 2) / Real.Gamma (1 - β / 2)) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv g τ := by ring
      _ = (-(1 / κ₁) / Real.Gamma (1 - β / 2)) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv g τ := by rw [hpow]
      _ = -(1 / (κ₁ * Real.Gamma (1 - β / 2))) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv g τ := by ring

end SumRuleInvariance

/-! ### Corollary 9 (`\label{thm:nbond}`): $n$-Bond Star Graph -/

section NBondStarGraph

/-- **$n$-bond star graph fractional vertex TBC** (Caputo form, $u_1(0, 0) = 0$):
for $1$ incoming bond $b_1$ and $n - 1$ outgoing bonds $b_j$ ($j \in s$) satisfying the $n$-bond
Kirchhoff balance,
$$\frac{\partial u_1}{\partial x}(0, t) =
  -\frac{\sum_{j \in s} \kappa_j}{\kappa_1^2}\, D_t^{\beta / 2} u_1(0, t).$$ -/
theorem nBondStarGraph_vertex_tbc_caputo
    {ι : Type*} (s : Finset ι) {β κ₁ : ℝ} {κ : ι → ℝ}
    {u₁ : ℝ → ℝ → ℝ} {u : ι → ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁) (hκ : ∀ j ∈ s, 0 < κ j)
    (hsol : ∀ j ∈ s, IsFractionalHeatSolOn (Ioi 0) β (κ j) (u j))
    (hu0 : ∀ j ∈ s, ∀ x > 0, u j x 0 = 0)
    (hreg : ∀ j ∈ s, IsRightHalfLineLaplaceRegular (u j))
    (hcont : ∀ j ∈ s, ∀ t > 0, u j 0 t = u₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      ∑ j ∈ s, (κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0)
    (hu₁00 : u₁ 0 0 = 0)
    (hu₁_cd : ∀ T > 0, ContDiffOn ℝ 1 (u₁ 0) (Icc 0 T))
    (hu₁_lap : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (u₁ 0 t : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * ((deriv (u₁ 0) t : ℝ) : ℂ))
        (Ioi 0))
    (hu₁_flux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u₁ x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      -((∑ j ∈ s, κ j) / κ₁ ^ 2) * caputoTimeDeriv (β / 2) (u₁ 0) t := by
  have himp := nBondStarGraph_vertex_tbc_impulsive_caputo s hβ0 hβ1 hκ₁ hκ hsol hu0 hreg
    hcont hkirch hu₁_cd hu₁_lap hu₁_flux_cont ht
  simpa [hu₁00] using himp

/-- **$n$-bond star graph fractional vertex TBC** (Abel convolution form, $u_1(0, 0) = 0$):
$$\frac{\partial u_1}{\partial x}(0, t) =
  -\frac{\sum_{j \in s} \kappa_j}{\kappa_1^2\,\Gamma(1 - \beta/2)}
  \int_0^t (t - \tau)^{-\beta/2}\,\frac{\partial u_1(0, \tau)}{\partial \tau}\,\mathrm{d}\tau.$$ -/
theorem nBondStarGraph_vertex_tbc
    {ι : Type*} (s : Finset ι) {β κ₁ : ℝ} {κ : ι → ℝ}
    {u₁ : ℝ → ℝ → ℝ} {u : ι → ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁) (hκ : ∀ j ∈ s, 0 < κ j)
    (hsol : ∀ j ∈ s, IsFractionalHeatSolOn (Ioi 0) β (κ j) (u j))
    (hu0 : ∀ j ∈ s, ∀ x > 0, u j x 0 = 0)
    (hreg : ∀ j ∈ s, IsRightHalfLineLaplaceRegular (u j))
    (hcont : ∀ j ∈ s, ∀ t > 0, u j 0 t = u₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      ∑ j ∈ s, (κ j) ^ 2 * derivWithin (fun x ↦ u j x t) (Ici 0) 0)
    (hu₁00 : u₁ 0 0 = 0)
    (hu₁_cd : ∀ T > 0, ContDiffOn ℝ 1 (u₁ 0) (Icc 0 T))
    (hu₁_lap : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (u₁ 0 t : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * ((deriv (u₁ 0) t : ℝ) : ℂ))
        (Ioi 0))
    (hu₁_flux_cont : ContinuousOn (fun t ↦ derivWithin (fun x ↦ u₁ x t) (Iic 0) 0) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      -((∑ j ∈ s, κ j) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) *
        ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv (u₁ 0) τ := by
  rw [nBondStarGraph_vertex_tbc_caputo s hβ0 hβ1 hκ₁ hκ hsol hu0 hreg hcont hkirch hu₁00
      hu₁_cd hu₁_lap hu₁_flux_cont ht,
    caputoTimeDeriv_eq_integral (by linarith) ht.le (u₁ 0)]
  simp only [smul_eq_mul]
  ring

/-- **$\beta$-invariance of the $n$-bond sum rule**: for $\kappa_1 > 0$, the $n$-bond vertex
operator agrees with the single-bond exterior operator of diffusivity $\kappa_1$ for every
$\beta \in (0, 1]$ and every $C^1$ vertex trace vanishing at $t = 0$ if and only if
$\kappa_1 = \sum_{j \in s} \kappa_j$. -/
theorem nBondStarGraph_sumRule_beta_invariant_iff
    {ι : Type*} (s : Finset ι) {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (κ : ι → ℝ) :
    (∀ β ∈ Ioc (0 : ℝ) 1, ∀ g : ℝ → ℝ, g 0 = 0 → (∀ T > 0, ContDiffOn ℝ 1 g (Icc 0 T)) →
      ∀ t > 0,
        -((∑ j ∈ s, κ j) / (κ₁ ^ 2 * Real.Gamma (1 - β / 2))) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv g τ =
          -(1 / (κ₁ * Real.Gamma (1 - β / 2))) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (-(β / 2)) * deriv g τ) ↔
      κ₁ = ∑ j ∈ s, κ j := by
  simpa using starGraph_sumRule_beta_invariant_iff hκ₁ (∑ j ∈ s, κ j) 0

end NBondStarGraph

/-! ### Proposition 10 (`\label{prop:wellposed}`): Uniqueness for the Coupled Vertex Problem -/

section CoupledUniqueness

/-- Simplification and nonvanishing of the Robin boundary-value coefficient:
$\lambda(s) + \frac{\kappa_2 + \kappa_3}{\kappa_1^2}\, s^{\beta / 2} =
  \frac{s^{\beta / 2}(\kappa_1 + \kappa_2 + \kappa_3)}{\kappa_1^2} \neq 0$
for all $\kappa_1, \kappa_2, \kappa_3 > 0$ and $\mathrm{Re}(s) > 0$. -/
theorem starGraph_coupled_wp_coeff_ne_zero {β κ₁ κ₂ κ₃ : ℝ} {s : ℂ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃) (hs : 0 < s.re) :
    s ^ ((β / 2 : ℝ) : ℂ) / (κ₁ : ℂ) +
        (((κ₂ + κ₃) / κ₁ ^ 2 : ℝ) : ℂ) * s ^ ((β / 2 : ℝ) : ℂ) =
      s ^ ((β / 2 : ℝ) : ℂ) * ((κ₁ + κ₂ + κ₃ : ℝ) : ℂ) / (κ₁ : ℂ) ^ 2 ∧
    s ^ ((β / 2 : ℝ) : ℂ) / (κ₁ : ℂ) +
        (((κ₂ + κ₃) / κ₁ ^ 2 : ℝ) : ℂ) * s ^ ((β / 2 : ℝ) : ℂ) ≠ 0 := by
  have hκ₁_c : (κ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₁.ne'
  have hsum_c : ((κ₁ + κ₂ + κ₃ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  have hs_pow : s ^ ((β / 2 : ℝ) : ℂ) ≠ 0 := cpow_ne_zero_of_re_pos hs _
  have heq : s ^ ((β / 2 : ℝ) : ℂ) / (κ₁ : ℂ) +
        (((κ₂ + κ₃) / κ₁ ^ 2 : ℝ) : ℂ) * s ^ ((β / 2 : ℝ) : ℂ) =
      s ^ ((β / 2 : ℝ) : ℂ) * ((κ₁ + κ₂ + κ₃ : ℝ) : ℂ) / (κ₁ : ℂ) ^ 2 := by
    push_cast
    field_simp [hκ₁_c]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_ne_zero (mul_ne_zero hs_pow hsum_c) (pow_ne_zero 2 hκ₁_c)

/-- Green's-function particular integral on $(-\infty, 0]$ for $y'' - \lambda^2 y = h$:
$$y_{\mathrm{part}}(x) = -\frac{1}{2\lambda} \int_{(-\infty, 0]} \mathrm{e}^{-\lambda |x - \xi|}
h(\xi)\,\mathrm{d}\xi.$$ -/
noncomputable def leftHalfLineGreenParticular (lam : ℂ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / (2 * lam)) * ∫ ξ in Iic (0 : ℝ), Complex.exp (-lam * ((|x - ξ| : ℝ) : ℂ)) * h ξ

/-- Definitional unfolding of `FractionalHeatGraph.leftHalfLineGreenParticular`. -/
lemma leftHalfLineGreenParticular_def (lam : ℂ) (h : ℝ → ℂ) (x : ℝ) :
    leftHalfLineGreenParticular lam h x =
      -(1 / (2 * lam)) * ∫ ξ in Iic (0 : ℝ), Complex.exp (-lam * ((|x - ξ| : ℝ) : ℂ)) * h ξ := rfl

private lemma integrableOn_cexp_neg_mul_abs_mul_Iic {lam : ℂ} (hlam : 0 < lam.re)
    {h : ℝ → ℂ} (hh_int : IntegrableOn h (Iic 0)) (x : ℝ) :
    IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-lam * ((|x - ξ| : ℝ) : ℂ)) * h ξ) (Iic 0) := by
  have hcont_k : Continuous (fun ξ : ℝ ↦ Complex.exp (-lam * ((|x - ξ| : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).abs)))
  refine hh_int.norm.mono' (hcont_k.aestronglyMeasurable.mul hh_int.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ _
  rw [norm_mul, Complex.norm_exp]
  have hre : (-lam * ((|x - ξ| : ℝ) : ℂ)).re = -lam.re * |x - ξ| := by
    rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero]
  rw [hre]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
      (abs_nonneg (x - ξ))))

/-- Uniform $L^\infty$ bound for `leftHalfLineGreenParticular`: when $\mathrm{Re}(\lambda) > 0$
and $h \in L^1(-\infty, 0]$,
$\|y_{\mathrm{part}}(x)\| \le \frac{1}{2\|\lambda\|} \int_{(-\infty, 0]} \|h(\xi)\|\,\mathrm{d}\xi$
for all $x \in \mathbb{R}$ (in particular $y_{\mathrm{part}}$ is bounded as $x \to -\infty$). -/
theorem leftHalfLineGreenParticular_norm_le {lam : ℂ} {h : ℝ → ℂ} (hlam : 0 < lam.re)
    (hh_int : IntegrableOn h (Iic 0)) (x : ℝ) :
    ‖leftHalfLineGreenParticular lam h x‖ ≤
      (1 / (2 * ‖lam‖)) * ∫ ξ in Iic (0 : ℝ), ‖h ξ‖ := by
  rw [leftHalfLineGreenParticular_def, norm_mul, norm_neg, norm_div, norm_one, norm_mul,
    Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  refine integral_mono_ae (integrableOn_cexp_neg_mul_abs_mul_Iic hlam hh_int x).norm hh_int.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ _
  rw [norm_mul, Complex.norm_exp]
  have hre : (-lam * ((|x - ξ| : ℝ) : ℂ)).re = -lam.re * |x - ξ| := by
    rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero]
  rw [hre]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
      (abs_nonneg (x - ξ))))

private lemma hasDerivWithinAt_integral_Iic_exp {lam : ℂ} {h : ℝ → ℂ} (hlam : 0 < lam.re)
    (hh_cont : ContinuousOn h (Iic 0)) (hh_int : IntegrableOn h (Iic 0))
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    HasDerivWithinAt
      (fun x : ℝ ↦ ∫ ξ in Iic x, Complex.exp (lam * (ξ : ℂ)) * h ξ)
      (Complex.exp (lam * (x₀ : ℂ)) * h x₀) (Iic 0) x₀ := by
  let g : ℝ → ℂ := fun ξ ↦ Complex.exp (lam * (ξ : ℂ)) * h ξ
  change HasDerivWithinAt (fun x : ℝ ↦ ∫ ξ in Iic x, g ξ) (g x₀) (Iic 0) x₀
  have hg_cont : Continuous fun ξ : ℝ ↦ Complex.exp (lam * (ξ : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hg_int : ∀ x ≤ 0, IntegrableOn g (Iic x) := by
    intro x hx
    refine (hh_int.mono_set (Iic_subset_Iic.mpr hx)).norm.mono'
      (hg_cont.aestronglyMeasurable.mul
        (hh_int.1.mono_measure (Measure.restrict_mono (Iic_subset_Iic.mpr hx) le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ (hξ : ξ ≤ x)
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp]
    have hre : (lam * (ξ : ℂ)).re = lam.re * ξ := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le (hξ.trans hx)))
  have hsplit : ∀ x ∈ Iic (0 : ℝ),
      (∫ ξ in Iic x, g ξ) = (∫ ξ in Iic (x₀ - 1), g ξ) + ∫ ξ in (x₀ - 1)..x, g ξ := by
    intro x (hx : x ≤ 0)
    by_cases hx1 : x₀ - 1 ≤ x
    · rw [intervalIntegral.integral_of_le hx1]
      have hunion : Iic (x₀ - 1) ∪ Ioc (x₀ - 1) x = Iic x := Iic_union_Ioc_eq_Iic hx1
      rw [← hunion]
      exact setIntegral_union (disjoint_left.mpr fun z (hz1 : z ≤ x₀ - 1) (hz2 : z ∈ Ioc _ _) ↦
          hz2.1.not_ge hz1)
        measurableSet_Ioc (hg_int (x₀ - 1) (by linarith))
        ((hg_int x hx).mono_set Ioc_subset_Iic_self)
    · have hle : x ≤ x₀ - 1 := le_of_not_ge hx1
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle]
      have hunion : Iic x ∪ Ioc x (x₀ - 1) = Iic (x₀ - 1) := Iic_union_Ioc_eq_Iic hle
      have hU := setIntegral_union (s := Iic x) (t := Ioc x (x₀ - 1))
        (disjoint_left.mpr fun z (hz1 : z ≤ x) (hz2 : z ∈ Ioc _ _) ↦ hz2.1.not_ge hz1)
        measurableSet_Ioc (hg_int x hx)
        ((hg_int (x₀ - 1) (by linarith)).mono_set Ioc_subset_Iic_self)
      rw [hunion] at hU
      linear_combination -hU
  have hi_int : IntervalIntegrable g volume (x₀ - 1) x₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x₀ - 1 ≤ x₀)).mpr
      ((hg_int x₀ hx₀).mono_set Ioc_subset_Iic_self)
  have hg_aem : AEStronglyMeasurable g (volume.restrict (Iic (0 : ℝ))) :=
    hg_cont.aestronglyMeasurable.mul (hh_cont.aestronglyMeasurable measurableSet_Iic)
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Iic 0] x₀) volume :=
    ⟨Iic 0, self_mem_nhdsWithin, hg_aem⟩
  have hcont : ContinuousWithinAt g (Iic 0) x₀ :=
    hg_cont.continuousWithinAt.mul (hh_cont x₀ hx₀)
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_lt
  · have hd := (intervalIntegral.integral_hasDerivWithinAt_right hi_int (s := Iic 0) (t := Iic 0)
      hmeas hcont).const_add (∫ ξ in Iic ((0 : ℝ) - 1), g ξ)
    exact hd.congr (fun x hx ↦ hsplit x hx) (hsplit 0 (mem_Iic.mpr le_rfl))
  · have hnhds : Iic (0 : ℝ) ∈ 𝓝 x₀ := Iic_mem_nhds hx₀_lt
    have hmeas' : StronglyMeasurableAtFilter g (𝓝 x₀) volume := ⟨Iic 0, hnhds, hg_aem⟩
    have hcont' : ContinuousAt g x₀ := hcont.continuousAt hnhds
    have hd := ((intervalIntegral.integral_hasDerivAt_right hi_int
      hmeas' hcont').const_add (∫ ξ in Iic (x₀ - 1), g ξ)).hasDerivWithinAt (s := Iic 0)
    exact hd.congr (fun x hx ↦ hsplit x hx) (hsplit x₀ hx₀)

private lemma hasDerivWithinAt_integral_Icc_exp {lam : ℂ} {h : ℝ → ℂ} (hlam : 0 < lam.re)
    (hh_cont : ContinuousOn h (Iic 0)) (hh_int : IntegrableOn h (Iic 0))
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    HasDerivWithinAt
      (fun x : ℝ ↦ ∫ ξ in Icc x 0, Complex.exp (-lam * (ξ : ℂ)) * h ξ)
      (-(Complex.exp (-lam * (x₀ : ℂ)) * h x₀)) (Iic 0) x₀ := by
  let g : ℝ → ℂ := fun ξ ↦ Complex.exp (-lam * (ξ : ℂ)) * h ξ
  change HasDerivWithinAt (fun x : ℝ ↦ ∫ ξ in Icc x 0, g ξ) (-g x₀) (Iic 0) x₀
  have hg_cont : Continuous fun ξ : ℝ ↦ Complex.exp (-lam * (ξ : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcongr : ∀ x ∈ Iic (0 : ℝ), (∫ ξ in Icc x 0, g ξ) = ∫ ξ in x..0, g ξ := fun x hx ↦ by
    rw [intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]
  have hg_int : IntervalIntegrable g volume x₀ 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀]
    refine ((hh_int.mono_set Ioc_subset_Iic_self).norm.const_mul (Real.exp (-lam.re * x₀))).mono'
      (hg_cont.aestronglyMeasurable.mul
        (hh_int.1.mono_measure (Measure.restrict_mono Ioc_subset_Iic_self le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ (hξ : ξ ∈ Ioc x₀ 0)
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-lam * (ξ : ℂ)).re = -lam.re * ξ := by
      rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        mul_zero, sub_zero]
    rw [hre]
    have hce : Real.exp (-lam.re * ξ) ≤ Real.exp (-lam.re * x₀) :=
      Real.exp_le_exp.mpr (by nlinarith [hlam, hξ.1])
    exact mul_le_mul_of_nonneg_right hce (norm_nonneg _)
  have hg_aem : AEStronglyMeasurable g (volume.restrict (Iic (0 : ℝ))) :=
    hg_cont.aestronglyMeasurable.mul (hh_cont.aestronglyMeasurable measurableSet_Iic)
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Iic 0] x₀) volume :=
    ⟨Iic 0, self_mem_nhdsWithin, hg_aem⟩
  have hcont : ContinuousWithinAt g (Iic 0) x₀ :=
    hg_cont.continuousWithinAt.mul (hh_cont x₀ hx₀)
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_lt
  · have hd := intervalIntegral.integral_hasDerivWithinAt_left hg_int (s := Iic 0) (t := Iic 0)
      hmeas hcont
    exact hd.congr (fun x hx ↦ hcongr x hx) (hcongr 0 (mem_Iic.mpr le_rfl))
  · have hnhds : Iic (0 : ℝ) ∈ 𝓝 x₀ := Iic_mem_nhds hx₀_lt
    have hmeas' : StronglyMeasurableAtFilter g (𝓝 x₀) volume := ⟨Iic 0, hnhds, hg_aem⟩
    have hcont' : ContinuousAt g x₀ := hcont.continuousAt hnhds
    have hd := (intervalIntegral.integral_hasDerivAt_left hg_int hmeas' hcont').hasDerivWithinAt
      (s := Iic 0)
    exact hd.congr (fun x hx ↦ hcongr x hx) (hcongr x₀ hx₀)

private lemma green_split_abs {lam : ℂ} {h : ℝ → ℂ} (hlam : 0 < lam.re)
    (hh_int : IntegrableOn h (Iic 0)) {y : ℝ} (hy : y ≤ 0) :
    (∫ ξ in Iic (0 : ℝ), Complex.exp (-lam * ((|y - ξ| : ℝ) : ℂ)) * h ξ) =
      Complex.exp (-lam * (y : ℂ)) * (∫ ξ in Iic y, Complex.exp (lam * (ξ : ℂ)) * h ξ) +
      Complex.exp (lam * (y : ℂ)) * (∫ ξ in Icc y 0, Complex.exp (-lam * (ξ : ℂ)) * h ξ) := by
  let f : ℝ → ℂ := fun ξ ↦ Complex.exp (-lam * ((|y - ξ| : ℝ) : ℂ)) * h ξ
  have hint_abs : IntegrableOn f (Iic 0) := integrableOn_cexp_neg_mul_abs_mul_Iic hlam hh_int y
  have hi1 : IntegrableOn f (Iio y) :=
    hint_abs.mono_set (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hy))
  have hi2 : IntegrableOn f (Icc y 0) := hint_abs.mono_set Icc_subset_Iic_self
  have hunion : Iio y ∪ Icc y 0 = Iic (0 : ℝ) := by
    ext ξ
    exact ⟨fun h0 ↦ h0.elim (fun h1 ↦ h1.le.trans hy) And.right,
      fun h0 ↦ (lt_or_ge ξ y).imp id fun hge ↦ ⟨hge, h0⟩⟩
  have hdisj : Disjoint (Iio y) (Icc y 0) :=
    disjoint_left.mpr fun z (hz1 : z < y) (hz2 : z ∈ Icc y 0) ↦ hz1.not_ge hz2.1
  have hu : (∫ ξ in Iic (0 : ℝ), f ξ) = (∫ ξ in Iic y, f ξ) + (∫ ξ in Icc y 0, f ξ) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Icc hi1 hi2, integral_Iic_eq_integral_Iio]
  change (∫ ξ in Iic (0 : ℝ), f ξ) = _
  rw [hu]
  congr 1
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun ξ (hξ : ξ ≤ y) ↦ ?_
    dsimp only [f]
    rw [abs_of_nonneg (sub_nonneg.mpr hξ), ← mul_assoc, ← Complex.exp_add]
    congr 2; rw [Complex.ofReal_sub]; ring
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ (hξ : ξ ∈ Icc y 0) ↦ ?_
    dsimp only [f]
    rw [abs_of_nonpos (sub_nonpos.mpr hξ.1), neg_sub, ← mul_assoc, ← Complex.exp_add]
    congr 2; rw [Complex.ofReal_sub]; ring

/-- Inhomogeneous second-order ODE identity for `leftHalfLineGreenParticular` on $(-\infty, 0]$
when $h$ is continuous and integrable on $(-\infty, 0]$ and $\mathrm{Re}(\lambda) > 0$:
$y_{\mathrm{part}}'(x) = \frac{1}{2}\big(\int_{-\infty}^x \mathrm{e}^{-\lambda(x - \xi)} h(\xi)\,
\mathrm{d}\xi - \int_x^0 \mathrm{e}^{-\lambda(\xi - x)} h(\xi)\,\mathrm{d}\xi\big)$ on
$(-\infty, 0]$ and $y_{\mathrm{part}}''(x) = \lambda^2 y_{\mathrm{part}}(x) + h(x)$ on
$(-\infty, 0)$. -/
theorem leftHalfLineGreenParticular_ode {lam : ℂ} {h : ℝ → ℂ} (hlam : 0 < lam.re)
    (hh_cont : ContinuousOn h (Iic 0)) (hh_int : IntegrableOn h (Iic 0)) :
    (∀ x ≤ (0 : ℝ),
      HasDerivWithinAt (leftHalfLineGreenParticular lam h)
        ((1 / 2 : ℂ) * ((∫ ξ in Iic x, Complex.exp (-lam * ((x - ξ : ℝ) : ℂ)) * h ξ) -
          ∫ ξ in Icc x 0, Complex.exp (-lam * ((ξ - x : ℝ) : ℂ)) * h ξ)) (Iic 0) x) ∧
    (∀ x < (0 : ℝ),
      HasDerivWithinAt
        (fun y : ℝ ↦ (1 / 2 : ℂ) * ((∫ ξ in Iic y, Complex.exp (-lam * ((y - ξ : ℝ) : ℂ)) * h ξ) -
          ∫ ξ in Icc y 0, Complex.exp (-lam * ((ξ - y : ℝ) : ℂ)) * h ξ))
        (lam ^ 2 * leftHalfLineGreenParticular lam h x + h x) (Iio 0) x) := by
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam
  let A : ℝ → ℂ := fun y ↦
    Complex.exp (-lam * (y : ℂ)) * ∫ ξ in Iic y, Complex.exp (lam * (ξ : ℂ)) * h ξ
  let B : ℝ → ℂ := fun y ↦
    Complex.exp (lam * (y : ℂ)) * ∫ ξ in Icc y 0, Complex.exp (-lam * (ξ : ℂ)) * h ξ
  have hsplit_left : ∀ y : ℝ,
      (∫ ξ in Iic y, Complex.exp (-lam * ((y - ξ : ℝ) : ℂ)) * h ξ) = A y := fun y ↦ by
    dsimp only [A]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun ξ _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; rw [Complex.ofReal_sub]; ring
  have hsplit_right : ∀ y : ℝ,
      (∫ ξ in Icc y 0, Complex.exp (-lam * ((ξ - y : ℝ) : ℂ)) * h ξ) = B y := fun y ↦ by
    dsimp only [B]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; rw [Complex.ofReal_sub]; ring
  have hA_deriv : ∀ x ≤ (0 : ℝ), HasDerivWithinAt A (-lam * A x + h x) (Iic 0) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun y : ℝ ↦ Complex.exp (-lam * (y : ℂ)))
        (-lam * Complex.exp (-lam * (x : ℂ))) (Iic 0) x := by
      simpa [mul_comm] using
        (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-lam)).cexp).hasDerivWithinAt
    refine (h1.mul (hasDerivWithinAt_integral_Iic_exp hlam hh_cont hh_int hx)).congr_deriv ?_
    calc (-lam * Complex.exp (-lam * (x : ℂ))) *
            (∫ ξ in Iic x, Complex.exp (lam * (ξ : ℂ)) * h ξ) +
          Complex.exp (-lam * (x : ℂ)) * (Complex.exp (lam * (x : ℂ)) * h x)
        = -lam * A x + (Complex.exp (-lam * (x : ℂ)) * Complex.exp (lam * (x : ℂ))) * h x := by
          dsimp only [A]; ring
      _ = -lam * A x + h x := by
          rw [← Complex.exp_add, show -lam * (x : ℂ) + lam * (x : ℂ) = 0 by ring,
            Complex.exp_zero, one_mul]
  have hB_deriv : ∀ x ≤ (0 : ℝ), HasDerivWithinAt B (lam * B x - h x) (Iic 0) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun y : ℝ ↦ Complex.exp (lam * (y : ℂ)))
        (lam * Complex.exp (lam * (x : ℂ))) (Iic 0) x := by
      simpa [mul_comm] using
        (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam).cexp).hasDerivWithinAt
    refine (h1.mul (hasDerivWithinAt_integral_Icc_exp hlam hh_cont hh_int hx)).congr_deriv ?_
    calc (lam * Complex.exp (lam * (x : ℂ))) *
            (∫ ξ in Icc x 0, Complex.exp (-lam * (ξ : ℂ)) * h ξ) +
          Complex.exp (lam * (x : ℂ)) * (-(Complex.exp (-lam * (x : ℂ)) * h x))
        = lam * B x - (Complex.exp (lam * (x : ℂ)) * Complex.exp (-lam * (x : ℂ))) * h x := by
          dsimp only [B]; ring
      _ = lam * B x - h x := by
          rw [← Complex.exp_add, show lam * (x : ℂ) + -lam * (x : ℂ) = 0 by ring,
            Complex.exp_zero, one_mul]
  constructor
  · intro x hx
    have hd : HasDerivWithinAt (fun y ↦ -(1 / (2 * lam)) * (A y + B y))
        ((1 / 2 : ℂ) * (A x - B x)) (Iic 0) x := by
      refine (((hA_deriv x hx).add (hB_deriv x hx)).const_mul (-(1 / (2 * lam)))).congr_deriv ?_
      field_simp [hlam_ne]; ring
    have heq : ∀ y ∈ Iic (0 : ℝ),
        leftHalfLineGreenParticular lam h y = -(1 / (2 * lam)) * (A y + B y) := fun y hy ↦ by
      rw [leftHalfLineGreenParticular_def, green_split_abs hlam hh_int hy]
    have hd' := hd.congr heq (heq x hx)
    rwa [← hsplit_left x, ← hsplit_right x] at hd'
  · intro x hx
    have hd : HasDerivWithinAt (fun y ↦ (1 / 2 : ℂ) * (A y - B y))
        (lam ^ 2 * (-(1 / (2 * lam)) * (A x + B x)) + h x) (Iio 0) x := by
      refine ((((hA_deriv x hx.le).sub (hB_deriv x hx.le)).const_mul (1 / 2 : ℂ)).mono
        Iio_subset_Iic_self).congr_deriv ?_
      field_simp [hlam_ne]; ring
    have heq : ∀ y ∈ Iio (0 : ℝ),
        (1 / 2 : ℂ) * ((∫ ξ in Iic y, Complex.exp (-lam * ((y - ξ : ℝ) : ℂ)) * h ξ) -
          ∫ ξ in Icc y 0, Complex.exp (-lam * ((ξ - y : ℝ) : ℂ)) * h ξ) =
        (1 / 2 : ℂ) * (A y - B y) := fun y _ ↦ by
      rw [hsplit_left y, hsplit_right y]
    have hval : -(1 / (2 * lam)) * (A x + B x) = leftHalfLineGreenParticular lam h x := by
      rw [leftHalfLineGreenParticular_def, green_split_abs hlam hh_int hx.le]
    rw [hval] at hd
    exact hd.congr heq (heq x hx)

private lemma oneSidedLaplace_inhomogeneous_left_second_deriv
    {β κ₁ : ℝ} {f₁ : ℝ → ℝ} {u₁ : ℝ → ℝ → ℝ}
    (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁)
    (hsol₁ : IsFractionalHeatSolOn (Iio 0) β κ₁ u₁)
    (hu₁0 : ∀ x < 0, u₁ x 0 = f₁ x)
    (hreg₁ : IsLeftHalfLineLaplaceRegular u₁)
    {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : x < 0) :
    PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((iteratedDeriv 2 (fun w ↦ u₁ w t) x : ℝ) : ℂ)) s =
      (s ^ ((β / 2 : ℝ) : ℂ) / (κ₁ : ℂ)) ^ 2 *
        PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u₁ x t : ℂ)) s -
      (s ^ ((β - 1 : ℝ) : ℂ) / (κ₁ : ℂ) ^ 2) * (f₁ x : ℂ) := by
  have hκ_ne : (κ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₁.ne'
  have hcongr :
      PaleyWiener.oneSidedLaplace
          (fun t : ℝ ↦ ((iteratedDeriv 2 (fun w ↦ u₁ w t) x : ℝ) : ℂ)) s =
        ((κ₁ : ℂ) ^ 2)⁻¹ *
          PaleyWiener.oneSidedLaplace
            (fun t : ℝ ↦ ((caputoTimeDeriv β (u₁ x) t : ℝ) : ℂ)) s := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hpde_c : ((caputoTimeDeriv β (u₁ x) t : ℝ) : ℂ) =
        (κ₁ : ℂ) ^ 2 * ((iteratedDeriv 2 (fun w ↦ u₁ w t) x : ℝ) : ℂ) := by
      exact_mod_cast hsol₁ x hx t ht
    rw [hpde_c]
    field_simp [hκ_ne]
  rw [hcongr,
    oneSidedLaplace_ofReal_caputoTimeDeriv hβ1 hs
      (fun T hT ↦ hreg₁.absolutelyContinuousOnInterval hx.le hT)
      (hreg₁.integrableOn_laplace hx.le hs)
      (hreg₁.integrableOn_laplace_deriv hx.le hs),
    hu₁0 x hx, div_pow, cpow_half_sq_of_re_pos hs]
  field_simp [hκ_ne]

/-- **Uniqueness for the coupled three-bond star-graph problem**:
if $(u_1, u_2, u_3)$ and $(v_1, v_2, v_3)$ both solve the coupled time-fractional heat system on
$(-\infty, 0)$ and $(0, \infty)$ with initial data $f_1$ on $b_1$ (no $f_1(0) = 0$ restriction
required) and quiescent data on $b_2, b_3$, satisfying vertex continuity and Kirchhoff balance
together with `IsLeftHalfLineLaplaceRegular` on $b_1$ and `IsRightHalfLineLaplaceRegular` on
$b_{2,3}$, then $u_j \equiv v_j$ on their respective closed half-lines for $j = 1, 2, 3$. -/
theorem starGraph_coupled_unique {β κ₁ κ₂ κ₃ : ℝ} {f₁ : ℝ → ℝ}
    {u₁ u₂ u₃ v₁ v₂ v₃ : ℝ → ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hsol₁ : IsFractionalHeatSolOn (Iio 0) β κ₁ u₁)
    (hsol₂ : IsFractionalHeatSolOn (Ioi 0) β κ₂ u₂)
    (hsol₃ : IsFractionalHeatSolOn (Ioi 0) β κ₃ u₃)
    (hsol₁' : IsFractionalHeatSolOn (Iio 0) β κ₁ v₁)
    (hsol₂' : IsFractionalHeatSolOn (Ioi 0) β κ₂ v₂)
    (hsol₃' : IsFractionalHeatSolOn (Ioi 0) β κ₃ v₃)
    (hu₁0 : ∀ x < 0, u₁ x 0 = f₁ x)
    (hu₂0 : ∀ x > 0, u₂ x 0 = 0)
    (hu₃0 : ∀ x > 0, u₃ x 0 = 0)
    (hv₁0 : ∀ x < 0, v₁ x 0 = f₁ x)
    (hv₂0 : ∀ x > 0, v₂ x 0 = 0)
    (hv₃0 : ∀ x > 0, v₃ x 0 = 0)
    (hreg₁ : IsLeftHalfLineLaplaceRegular u₁)
    (hreg₂ : IsRightHalfLineLaplaceRegular u₂)
    (hreg₃ : IsRightHalfLineLaplaceRegular u₃)
    (hreg₁' : IsLeftHalfLineLaplaceRegular v₁)
    (hreg₂' : IsRightHalfLineLaplaceRegular v₂)
    (hreg₃' : IsRightHalfLineLaplaceRegular v₃)
    (hcont₂ : ∀ t > 0, u₂ 0 t = u₁ 0 t)
    (hcont₃ : ∀ t > 0, u₃ 0 t = u₁ 0 t)
    (hcont₂' : ∀ t > 0, v₂ 0 t = v₁ 0 t)
    (hcont₃' : ∀ t > 0, v₃ 0 t = v₁ 0 t)
    (hkirch : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ u₁ x t) (Iic 0) 0 =
      κ₂ ^ 2 * derivWithin (fun x ↦ u₂ x t) (Ici 0) 0 +
      κ₃ ^ 2 * derivWithin (fun x ↦ u₃ x t) (Ici 0) 0)
    (hkirch' : ∀ t > 0, κ₁ ^ 2 * derivWithin (fun x ↦ v₁ x t) (Iic 0) 0 =
      κ₂ ^ 2 * derivWithin (fun x ↦ v₂ x t) (Ici 0) 0 +
      κ₃ ^ 2 * derivWithin (fun x ↦ v₃ x t) (Ici 0) 0) :
    (∀ x ≤ 0, ∀ t ≥ 0, u₁ x t = v₁ x t) ∧
    (∀ x ≥ 0, ∀ t ≥ 0, u₂ x t = v₂ x t) ∧
    (∀ x ≥ 0, ∀ t ≥ 0, u₃ x t = v₃ x t) := by
  let w₁ : ℝ → ℝ → ℝ := u₁ - v₁
  have hreg_w₁ : IsLeftHalfLineLaplaceRegular w₁ := hreg₁.sub hreg₁'
  have hw₁_lap0 : ∀ {s : ℂ}, 0 < s.re → ∀ {x : ℝ}, x ≤ 0 →
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (w₁ x t : ℂ)) s = 0 := by
    intro s hs x hx
    let lam : ℂ := s ^ ((β / 2 : ℝ) : ℂ) / (κ₁ : ℂ)
    have hlam_re : 0 < lam.re := by
      have hre : 0 < (s ^ ((β / 2 : ℝ) : ℂ)).re :=
        cpow_re_pos_of_re_pos (half_pos hβ0) (by linarith) hs
      simpa [lam, Complex.div_ofReal_re] using div_pos hre hκ₁
    let y : ℝ → ℂ := fun z ↦
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (u₁ z t : ℂ)) s -
      PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (v₁ z t : ℂ)) s
    let y' : ℝ → ℂ := fun z ↦
      PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun w ↦ u₁ w t) (Iic 0) z : ℝ) : ℂ)) s -
      PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ ((derivWithin (fun w ↦ v₁ w t) (Iic 0) z : ℝ) : ℂ)) s
    have hy_eq_w₁ : ∀ z ≤ 0, y z = PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (w₁ z t : ℂ)) s := by
      intro z hz
      dsimp only [y, w₁, Pi.sub_apply]
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
        PaleyWiener.oneSidedLaplace_def,
        ← integral_sub (hreg₁.integrableOn_laplace hz hs) (hreg₁'.integrableOn_laplace hz hs)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      push_cast; ring
    have hy0 : HasDerivWithinAt y (y' 0) (Iic 0) 0 :=
      (hreg₁.hasDerivWithinAt_oneSidedLaplace_Iic hs le_rfl).sub
        (hreg₁'.hasDerivWithinAt_oneSidedLaplace_Iic hs le_rfl)
    have hy_Iio : ∀ z ∈ Iio (0 : ℝ), HasDerivWithinAt y (y' z) (Iio 0) z := fun z hz ↦
      ((hreg₁.hasDerivWithinAt_oneSidedLaplace_Iic hs hz.le).sub
        (hreg₁'.hasDerivWithinAt_oneSidedLaplace_Iic hs hz.le)).mono Iio_subset_Iic_self
    have hy'_Iio : ∀ z ∈ Iio (0 : ℝ), HasDerivWithinAt y' (lam ^ 2 * y z) (Iio 0) z := by
      intro z hz
      have hd := (hreg₁.hasDerivWithinAt_oneSidedLaplace_deriv_Iio hs hz).sub
        (hreg₁'.hasDerivWithinAt_oneSidedLaplace_deriv_Iio hs hz)
      have hode₁ := oneSidedLaplace_inhomogeneous_left_second_deriv hβ1 hκ₁ hsol₁ hu₁0 hreg₁ hs hz
      have hode₂ := oneSidedLaplace_inhomogeneous_left_second_deriv hβ1 hκ₁ hsol₁' hv₁0 hreg₁' hs hz
      refine hd.congr_deriv ?_
      rw [hode₁, hode₂]
      dsimp only [lam, y]
      ring
    have hbdd_y : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot (fun z ↦ ‖y z‖) := by
      obtain ⟨M, hM⟩ := hreg_w₁.isBoundedUnder_atBot hs
      rw [Filter.eventually_map, Filter.eventually_atBot] at hM
      obtain ⟨a, ha⟩ := hM
      refine ⟨M, Filter.eventually_map.mpr
        (Filter.eventually_atBot.mpr ⟨min a 0, fun z hz ↦ ?_⟩)⟩
      dsimp only
      rw [hy_eq_w₁ z (hz.trans (min_le_right a 0))]
      exact ha z (hz.trans (min_le_left a 0))
    have hy_sol : ∀ z ≤ 0, y z = y 0 * Complex.exp (lam * (z : ℂ)) :=
      eq_mul_exp_of_Iio_of_bounded_atBot hlam_re hy0.continuousWithinAt hy_Iio hy'_Iio hbdd_y
    have hy'_zero : y' 0 = lam * y 0 := by
      have hexp : HasDerivWithinAt (fun z : ℝ ↦ y 0 * Complex.exp (lam * (z : ℂ)))
          (lam * y 0) (Iic 0) 0 := by
        have hd : HasDerivAt (fun z : ℝ ↦ y 0 * Complex.exp (lam * (z : ℂ)))
            (y 0 * (lam * Complex.exp (lam * (0 : ℂ)))) 0 := by
          have hlin : HasDerivAt (fun z : ℝ ↦ lam * (z : ℂ)) lam 0 := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul lam
          simpa [mul_comm] using hlin.cexp.const_mul (y 0)
        have hsimp : y 0 * (lam * Complex.exp (lam * (0 : ℂ))) = lam * y 0 := by simp [mul_comm]
        exact hsimp ▸ hd.hasDerivWithinAt
      have hd1 := hy0.derivWithin (uniqueDiffOn_Iic 0 0 self_mem_Iic)
      have hd2 := (hexp.congr hy_sol (hy_sol 0 le_rfl)).derivWithin
        (uniqueDiffOn_Iic 0 0 self_mem_Iic)
      exact hd1.symm.trans hd2
    let κb : Bool → ℝ := fun b ↦ bif b then κ₃ else κ₂
    have hu_kirch := oneSidedLaplace_vertex_kirchhoff_nBond (Finset.univ : Finset Bool)
      (κ := κb) (u := fun b ↦ bif b then u₃ else u₂) (u₁ := u₁) (κ₁ := κ₁) hβ0 hβ1
      (fun b _ ↦ by cases b <;> assumption)
      (fun b _ ↦ by cases b <;> assumption)
      (fun b _ ↦ by cases b <;> assumption)
      (fun b _ ↦ by cases b <;> assumption)
      (fun b _ ↦ by cases b <;> assumption)
      (fun τ hτ ↦ by rw [Fintype.sum_bool]; simpa [κb, add_comm] using hkirch τ hτ) hs
    have hv_kirch := oneSidedLaplace_vertex_kirchhoff_nBond (Finset.univ : Finset Bool)
      (κ := κb) (u := fun b ↦ bif b then v₃ else v₂) (u₁ := v₁) (κ₁ := κ₁) hβ0 hβ1
      (fun b _ ↦ by cases b <;> assumption)
      (fun b _ ↦ by cases b <;> assumption)
      (fun b _ ↦ by cases b <;> assumption)
      (fun b _ ↦ by cases b <;> assumption)
      (fun b _ ↦ by cases b <;> assumption)
      (fun τ hτ ↦ by rw [Fintype.sum_bool]; simpa [κb, add_comm] using hkirch' τ hτ) hs
    have hsum_k : (∑ b : Bool, κb b) = κ₂ + κ₃ := by
      rw [Fintype.sum_bool]; dsimp [κb]; exact add_comm κ₃ κ₂
    rw [hsum_k] at hu_kirch hv_kirch
    have hy'_robin : (κ₁ : ℂ) ^ 2 * y' 0 =
        -((κ₂ + κ₃ : ℝ) : ℂ) * s ^ ((β / 2 : ℝ) : ℂ) * y 0 := by
      dsimp only [y', y]
      linear_combination hu_kirch - hv_kirch
    rw [hy'_zero] at hy'_robin
    have hκ₁_c : (κ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₁.ne'
    have hzero : ((κ₁ : ℂ) ^ 2 * lam + ((κ₂ + κ₃ : ℝ) : ℂ) * s ^ ((β / 2 : ℝ) : ℂ)) * y 0 = 0 := by
      linear_combination hy'_robin
    have hcoeff_ne :
        (κ₁ : ℂ) ^ 2 * lam + ((κ₂ + κ₃ : ℝ) : ℂ) * s ^ ((β / 2 : ℝ) : ℂ) ≠ 0 := by
      have heq : (κ₁ : ℂ) ^ 2 * lam + ((κ₂ + κ₃ : ℝ) : ℂ) * s ^ ((β / 2 : ℝ) : ℂ) =
          (κ₁ : ℂ) ^ 2 * (s ^ ((β / 2 : ℝ) : ℂ) / (κ₁ : ℂ) +
            (((κ₂ + κ₃) / κ₁ ^ 2 : ℝ) : ℂ) * s ^ ((β / 2 : ℝ) : ℂ)) := by
        dsimp only [lam]; push_cast; field_simp [hκ₁_c]
      rw [heq]
      exact mul_ne_zero (pow_ne_zero 2 hκ₁_c)
        (starGraph_coupled_wp_coeff_ne_zero hκ₁ hκ₂ hκ₃ hs (β := β)).2
    have hy0_zero : y 0 = 0 := (mul_eq_zero.mp hzero).resolve_left hcoeff_ne
    rw [← hy_eq_w₁ x hx, hy_sol x hx, hy0_zero, zero_mul]
  have hw₁_zero : ∀ x ≤ 0, ∀ t ≥ 0, w₁ x t = 0 := fun x hx t ht ↦
    eqOn_Ici_of_oneSidedLaplace_eq_of_re_pos (hreg_w₁.continuousOn_time hx) continuousOn_const
      (fun s hs ↦ hreg_w₁.integrableOn_laplace hx hs)
      (fun s _ ↦ by simp)
      (fun s hs ↦ by
        rw [hw₁_lap0 hs hx]
        exact (PaleyWiener.oneSidedLaplace_zero_left s).symm) ht
  have hu₁_eq : ∀ x ≤ 0, ∀ t ≥ 0, u₁ x t = v₁ x t :=
    fun x hx t ht ↦ sub_eq_zero.mp (hw₁_zero x hx t ht)
  have htrace_eq : ∀ (u v : ℝ → ℝ → ℝ),
      IsRightHalfLineLaplaceRegular u → IsRightHalfLineLaplaceRegular v →
      (∀ t > 0, u 0 t = u₁ 0 t) → (∀ t > 0, v 0 t = v₁ 0 t) →
      ∀ τ ≥ 0, u 0 τ = v 0 τ := by
    intro u v hru hrv hcu hcv τ hτ
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · have hlu : Tendsto (u 0) (𝓝[>] 0) (𝓝 (u 0 0)) :=
        ((hru.continuousOn_time le_rfl) 0 self_mem_Ici).mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hlv : Tendsto (v 0) (𝓝[>] 0) (𝓝 (v 0 0)) :=
        ((hrv.continuousOn_time le_rfl) 0 self_mem_Ici).mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      refine tendsto_nhds_unique hlu (hlv.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [hcv r hr, ← hu₁_eq 0 le_rfl r hr.le, ← hcu r hr]
    · rw [hcu τ hτ_pos, hcv τ hτ_pos, hu₁_eq 0 le_rfl τ hτ_pos.le]
  have hu₂_eq : ∀ x ≥ 0, ∀ t ≥ 0, u₂ x t = v₂ x t :=
    exterior_fractional_heat_unique (g := v₂ 0) hβ0 hβ1 hκ₂ hsol₂ hsol₂' hu₂0 hv₂0
      (htrace_eq u₂ v₂ hreg₂ hreg₂' hcont₂ hcont₂') (fun _ _ ↦ rfl) hreg₂ hreg₂'
  have hu₃_eq : ∀ x ≥ 0, ∀ t ≥ 0, u₃ x t = v₃ x t :=
    exterior_fractional_heat_unique (g := v₃ 0) hβ0 hβ1 hκ₃ hsol₃ hsol₃' hu₃0 hv₃0
      (htrace_eq u₃ v₃ hreg₃ hreg₃' hcont₃ hcont₃') (fun _ _ ↦ rfl) hreg₃ hreg₃'
  exact ⟨hu₁_eq, hu₂_eq, hu₃_eq⟩

end CoupledUniqueness

end Papers.arxiv_2610_06631

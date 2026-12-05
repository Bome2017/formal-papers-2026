module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.FluctuationFormulas.GreenKuboAndGirsanov
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Centered Likelihood Ratio / Martingale Product Method (§5.4)

This module formalizes the martingale-product (centered likelihood ratio, CLR) method of
Section 5.4 (`\label{sec:alternative_fluctuation}`, `\label{eq:CLR}`, lines 1577–1600) of
`arXiv:2605.10507` (`noneq_review.tex`) under standard Lean axioms:

* Likelihood-ratio martingale $Z_t = \int_0^t u(x_s)^\top\,\mathrm{d}W_s$ (`clrMartingale`) and
  centered likelihood ratio estimator $\bigl(\frac{1}{t}\int_0^t R(x_s)\,\mathrm{d}s\bigr) Z_t$
  (`clrEstimator`, L1584–1586).
* Exact finite-horizon expectation decomposition `clr_expectation_eq` via Poisson–Itô calculus and
  cross-orthogonal Itô polarization, and $t \to +\infty$ linear-response consistency
  `clr_tendsto_alpha` (L1584).
* Uniform-in-time variance bound `clrEstimator_variance_le` ($\exists C > 0,\;\forall t > 0,\;
  \mathrm{Var}(\mathrm{clrEstimator}_t) \le C$, L1592–1593) proved unconditionally via the
  $p = 4$ Burkholder–Davis–Gundy inequality (`integral_pow_four_indepMultiIto_sub_le`).

## Main declarations

* `Papers.«arxiv-2605.10507».clrMartingale`, `Papers.«arxiv-2605.10507».clrEstimator`,
  `Papers.«arxiv-2605.10507».clr_expectation_eq`, `Papers.«arxiv-2605.10507».clr_tendsto_alpha`,
  `Papers.«arxiv-2605.10507».clrEstimator_variance_le`.

## Source correspondence

* `noneq_review.tex` §5.4 Martingale product (`\label{sec:alternative_fluctuation}`,
  `\label{eq:CLR}`, L1577–1600): `clrMartingale`, `clrEstimator`, `clr_expectation_eq`,
  `clr_tendsto_alpha`, `clrEstimator_variance_le`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

section CenteredLikelihoodRatio

/-- Likelihood-ratio martingale $Z_t = \sum_{j=1}^m \int_0^t u_j(X_s)\,\mathrm{d}W_s^j$ associated
with a control vector field $u : (\mathrm{Fin}\,d \to \mathbb{R}) \to \mathrm{Fin}\,m \to
\mathbb{R}$ satisfying $\sigma u = F$. -/
noncomputable def clrMartingale {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j : Fin m, IsFilteredPreBrownianReal ℱ (W j) P)
    (u : (Fin d → ℝ) → Fin m → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin m, (hW j).itoIntegral (fun s ω' ↦ u (X s ω') j) t.toNNReal ω

lemma clrMartingale_def {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j : Fin m, IsFilteredPreBrownianReal ℱ (W j) P)
    (u : (Fin d → ℝ) → Fin m → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) :
    clrMartingale hW u X = fun t ω ↦
      ∑ j : Fin m, (hW j).itoIntegral (fun s ω' ↦ u (X s ω') j) t.toNNReal ω := by
  ext t ω; rw [clrMartingale]

@[simp, grind =]
lemma clrMartingale_apply {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j : Fin m, IsFilteredPreBrownianReal ℱ (W j) P)
    (u : (Fin d → ℝ) → Fin m → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ) (ω : Ω) :
    clrMartingale hW u X t ω =
      ∑ j : Fin m, (hW j).itoIntegral (fun s ω' ↦ u (X s ω') j) t.toNNReal ω := by
  rw [clrMartingale]

/-- Centered likelihood ratio (martingale-product) estimator
$\bigl(\frac{1}{t}\int_0^t R(x_s)\,\mathrm{d}s\bigr) Z_t$. -/
noncomputable def clrEstimator {E : Type*} (R : E → ℝ) (t : ℝ) (x : ℝ → E) (Z_t : ℝ) : ℝ :=
  (t⁻¹ * ∫ s in (0 : ℝ)..t, R (x s)) * Z_t

lemma clrEstimator_def {E : Type*} (R : E → ℝ) (t : ℝ) :
    clrEstimator R t = fun x Z_t ↦ (t⁻¹ * ∫ s in (0 : ℝ)..t, R (x s)) * Z_t := by
  ext x Z_t; rw [clrEstimator]

@[simp, grind =]
lemma clrEstimator_apply {E : Type*} (R : E → ℝ) (t : ℝ) (x : ℝ → E) (Z_t : ℝ) :
    clrEstimator R t x Z_t = (t⁻¹ * ∫ s in (0 : ℝ)..t, R (x s)) * Z_t := by
  rw [clrEstimator]

private lemma integral_sum_itoIntegral_mul {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {g u : ι → ℝ≥0 → Ω → ℝ} (hg : ∀ j, BrownianIntegrable ℱ P (g j))
    (hu : ∀ j, BrownianIntegrable ℱ P (u j)) (t : ℝ≥0) :
    ∫ ω, (∑ j : ι, (hW j).itoIntegral (g j) t ω) *
        (∑ j : ι, (hW j).itoIntegral (u j) t ω) ∂P =
      ∫ p, (∑ j : ι, g j p.1 p.2 * u j p.1 p.2) ∂((timeMeasure t).prod P) := by
  let M_g (ω : Ω) : ℝ := ∑ j : ι, (hW j).itoIntegral (g j) t ω
  let M_u (ω : Ω) : ℝ := ∑ j : ι, (hW j).itoIntegral (u j) t ω
  have hMg_lp : MemLp M_g 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hW j).memLp_itoIntegral (hW_cont j) (hg j) t
  have hMu_lp : MemLp M_u 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hW j).memLp_itoIntegral (hW_cont j) (hu j) t
  have hadd_bi (j : ι) : BrownianIntegrable ℱ P (fun s ω ↦ g j s ω + u j s ω) :=
    (hg j).add (hu j)
  have hsub_bi (j : ι) : BrownianIntegrable ℱ P (fun s ω ↦ g j s ω - u j s ω) :=
    (hg j).sub (hu j)
  have hadd_ae (j : ι) : (hW j).itoIntegral (fun s ω ↦ g j s ω + u j s ω) t =ᵐ[P]
      fun ω ↦ (hW j).itoIntegral (g j) t ω + (hW j).itoIntegral (u j) t ω :=
    ((hW j).itoIntegral_add_indist (hW_cont j) (hg j) (hu j)).ae_eq_eval t
  have hsub_ae (j : ι) : (hW j).itoIntegral (fun s ω ↦ g j s ω - u j s ω) t =ᵐ[P]
      fun ω ↦ (hW j).itoIntegral (g j) t ω - (hW j).itoIntegral (u j) t ω :=
    ((hW j).itoIntegral_sub_indist (hW_cont j) (hg j) (hu j)).ae_eq_eval t
  have hsq_add : ∫ ω, (M_g ω + M_u ω) ^ 2 ∂P =
      ∫ p, (∑ j : ι, (g j p.1 p.2 + u j p.1 p.2) ^ 2) ∂((timeMeasure t).prod P) := by
    rw [← integral_sum_itoIntegral_sq hW_cont hW_orth hadd_bi t]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hadd_ae] with ω hω
    dsimp only [M_g, M_u]
    rw [← Finset.sum_add_distrib]
    congr 1
    exact (Finset.sum_congr rfl fun j _ ↦ hω j).symm
  have hsq_sub : ∫ ω, (M_g ω - M_u ω) ^ 2 ∂P =
      ∫ p, (∑ j : ι, (g j p.1 p.2 - u j p.1 p.2) ^ 2) ∂((timeMeasure t).prod P) := by
    rw [← integral_sum_itoIntegral_sq hW_cont hW_orth hsub_bi t]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hsub_ae] with ω hω
    dsimp only [M_g, M_u]
    rw [← Finset.sum_sub_distrib]
    congr 1
    exact (Finset.sum_congr rfl fun j _ ↦ hω j).symm
  have hpol_P : ∫ ω, M_g ω * M_u ω ∂P =
      (1 / 4 : ℝ) * ((∫ ω, (M_g ω + M_u ω) ^ 2 ∂P) - ∫ ω, (M_g ω - M_u ω) ^ 2 ∂P) := by
    have hi_add : Integrable (fun ω ↦ (M_g ω + M_u ω) ^ 2) P := (hMg_lp.add hMu_lp).integrable_sq
    have hi_sub : Integrable (fun ω ↦ (M_g ω - M_u ω) ^ 2) P := (hMg_lp.sub hMu_lp).integrable_sq
    rw [← integral_sub hi_add hi_sub, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
  have hi_p_add : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : ι, (g j p.1 p.2 + u j p.1 p.2) ^ 2)
      ((timeMeasure t).prod P) :=
    integrable_finsetSum Finset.univ fun j _ ↦ ((hadd_bi j).memLp_timeMeasure t).integrable_sq
  have hi_p_sub : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : ι, (g j p.1 p.2 - u j p.1 p.2) ^ 2)
      ((timeMeasure t).prod P) :=
    integrable_finsetSum Finset.univ fun j _ ↦ ((hsub_bi j).memLp_timeMeasure t).integrable_sq
  rw [hpol_P, hsq_add, hsq_sub, ← integral_sub hi_p_add hi_p_sub, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma cs_integral_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hcs := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm {v : α → ℝ} (hv : MemLp v 2 μ) : ‖hv.toLp v‖ = Real.sqrt (∫ x, (v x) ^ 2 ∂μ) := by
    have hsq : ‖hv.toLp v‖ ^ 2 = ∫ x, (v x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rwa [hinner, hnorm hf, hnorm hg] at hcs

/-- Exact finite-horizon expectation identity for the centered likelihood ratio estimator:
if $-\mathcal{L}_0 \mathcal{R} = R$, $\sigma(x) u(x) = F(x)$, and $X_s \sim \pi$, then for every
$t > 0$,
$$\mathbb{E}\!\left[\left(\frac{1}{t}\int_0^t R(X_s)\,\mathrm{d}s\right) Z_t\right]
= \int F(x) \cdot \nabla \mathcal{R}(x)\,\mathrm{d}\pi(x) +
\frac{1}{t}\,\mathbb{E}\bigl[(\mathcal{R}(X_0) - \mathcal{R}(X_t)) Z_t\bigr].$$ -/
theorem clr_expectation_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin m, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)}
    (hlaw : ∀ s : ℝ≥0, HasLaw (X s) π P)
    {b F : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {u : (Fin d → ℝ) → Fin m → ℝ}
    {R ℛ : (Fin d → ℝ) → ℝ}
    (hσu : ∀ x, (σ x).mulVec (u x) = F x)
    (hu_bi : ∀ j : Fin m, BrownianIntegrable ℱ P (fun s ω ↦ u (X s ω) j))
    (hF_grad_int : Integrable (fun x ↦ dotProduct (F x) (nemdGrad ℛ x)) π)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun j s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) j))
    {t : ℝ} (ht : 0 < t) :
    ∫ ω, clrEstimator R t (fun s ↦ X s.toNNReal ω) (clrMartingale hW u X t ω) ∂P =
      (∫ x, dotProduct (F x) (nemdGrad ℛ x) ∂π) +
        t⁻¹ * ∫ ω, (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) * clrMartingale hW u X t ω ∂P := by
  let g (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) j
  let u_p (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := u (X s ω) j
  let B_t (ω : Ω) : ℝ := t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω))
  let M_t (ω : Ω) : ℝ := t⁻¹ * ∑ j : Fin m, (hW j).itoIntegral (g j) t.toNNReal ω
  let Z_t (ω : Ω) : ℝ := clrMartingale hW u X t ω
  have hB_lp : MemLp B_t 2 P :=
    ((hℛ_ito.memLp_X 0).sub (hℛ_ito.memLp_X t.toNNReal)).const_mul t⁻¹
  have hM_lp : MemLp M_t 2 P :=
    (memLp_finsetSum Finset.univ fun j _ ↦
      (hW j).memLp_itoIntegral (hW_cont j) (hℛ_ito.brownianIntegrable_diff j) t.toNNReal)
      |>.const_mul t⁻¹
  have hZ_lp : MemLp Z_t 2 P := by
    dsimp only [Z_t]; simp_rw [clrMartingale_apply]
    exact memLp_finsetSum Finset.univ fun j _ ↦
      (hW j).memLp_itoIntegral (hW_cont j) (hu_bi j) t.toNNReal
  have hae_ito := gk_poisson_ito_ae_eq (S := fun _ ↦ (1 : ℝ)) ht hpoisson hℛ_ito
  have hae_clr : (fun ω ↦ clrEstimator R t (fun s ↦ X s.toNNReal ω) (Z_t ω)) =ᵐ[P]
      fun ω ↦ B_t ω * Z_t ω + M_t ω * Z_t ω := by
    filter_upwards [hae_ito] with ω hω
    simp only [mul_one, one_div] at hω
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hmul := congrArg (fun z : ℝ ↦ (Real.sqrt t)⁻¹ * z) hω
    have hsq_inv : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt ht.le]
    rw [← mul_assoc, hsq_inv, mul_add, ← mul_assoc, hsq_inv, ← mul_assoc, hsq_inv] at hmul
    rw [clrEstimator_apply, hmul]
    dsimp only [B_t, M_t]
    ring
  have hMZ_eq : ∫ ω, M_t ω * Z_t ω ∂P = ∫ x, dotProduct (F x) (nemdGrad ℛ x) ∂π := by
    have hrew : (fun ω ↦ M_t ω * Z_t ω) = fun ω ↦
        t⁻¹ * ((∑ j : Fin m, (hW j).itoIntegral (g j) t.toNNReal ω) *
          (∑ j : Fin m, (hW j).itoIntegral (u_p j) t.toNNReal ω)) := by
      ext ω; dsimp only [M_t, Z_t, u_p]; rw [clrMartingale_apply]; ring
    rw [hrew, integral_const_mul,
      integral_sum_itoIntegral_mul hW_cont hW_orth hℛ_ito.brownianIntegrable_diff hu_bi t.toNNReal]
    have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin m, g j p.1 p.2 * u_p j p.1 p.2)
        ((timeMeasure t.toNNReal).prod P) :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hℛ_ito.brownianIntegrable_diff j).memLp_timeMeasure t.toNNReal).integrable_mul
          ((hu_bi j).memLp_timeMeasure t.toNNReal)
    rw [integral_prod _ hprod_int, timeMeasure_eq_nnvolume_restrict,
      integral_Ioc_nnvolume_eq_intervalIntegral ht.le, intervalIntegral.integral_of_le ht.le]
    have hpt_dot (s : ℝ≥0) (ω : Ω) :
        (∑ j : Fin m, g j s ω * u_p j s ω) = dotProduct (F (X s ω)) (nemdGrad ℛ (X s ω)) := by
      dsimp only [g, u_p, dotProduct]
      simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : (∑ i : Fin d, ∑ j : Fin m, σ (X s ω) i j * nemdGrad ℛ (X s ω) i * u (X s ω) j) =
          ∑ i : Fin d, ((σ (X s ω)).mulVec (u (X s ω))) i * nemdGrad ℛ (X s ω) i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, hσu (X s ω)]
    have hsec : ∀ s ∈ Set.Ioc 0 t,
        ∫ ω, (∑ j : Fin m, g j s.toNNReal ω * u_p j s.toNNReal ω) ∂P =
          ∫ x, dotProduct (F x) (nemdGrad ℛ x) ∂π := fun s _ ↦ by
      simp_rw [hpt_dot]
      exact (hlaw s.toNNReal).integral_comp hF_grad_int.aestronglyMeasurable
    rw [setIntegral_congr_fun measurableSet_Ioc hsec, setIntegral_const,
      Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ ht.ne']
  have hBZ_eq : ∫ ω, B_t ω * Z_t ω ∂P =
      t⁻¹ * ∫ ω, (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) * Z_t ω ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only [B_t]; ring)
  have hadd_int := integral_add (f := fun ω ↦ B_t ω * Z_t ω) (g := fun ω ↦ M_t ω * Z_t ω)
    (hB_lp.integrable_mul hZ_lp) (hM_lp.integrable_mul hZ_lp)
  rw [integral_congr_ae hae_clr, hadd_int, hMZ_eq, hBZ_eq, add_comm]

/-- Consistency of the centered likelihood ratio estimator as $t \to +\infty$:
under $-\mathcal{L}_0 \mathcal{R} = R$, $\sigma u = F$, and integration by parts
$\int F \cdot \nabla \mathcal{R}\,\mathrm{d}\pi = \int \mathcal{R} S\,\mathrm{d}\pi$,
$$\lim_{t \to +\infty} \mathbb{E}\!\left[\left(\frac{1}{t}\int_0^t R(X_s)\,\mathrm{d}s\right)
Z_t\right] = \int \mathcal{R} S\,\mathrm{d}\pi.$$ -/
theorem clr_tendsto_alpha {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin m, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hlaw : ∀ s : ℝ≥0, HasLaw (X s) π P)
    {b F : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {u : (Fin d → ℝ) → Fin m → ℝ}
    {R S ℛ : (Fin d → ℝ) → ℝ}
    (hσu : ∀ x, (σ x).mulVec (u x) = F x)
    (hu_lp : MemLp (fun x ↦ nemdSqNorm (u x)) 1 π)
    (hℛ_lp : MemLp ℛ 2 π)
    (hu_bi : ∀ j : Fin m, BrownianIntegrable ℱ P (fun s ω ↦ u (X s ω) j))
    (hF_grad_int : Integrable (fun x ↦ dotProduct (F x) (nemdGrad ℛ x)) π)
    (hibp_S : ∫ x, dotProduct (F x) (nemdGrad ℛ x) ∂π = ∫ x, ℛ x * S x ∂π)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun j s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) j)) :
    Tendsto (fun t : ℝ ↦
        ∫ ω, clrEstimator R t (fun s ↦ X s.toNNReal ω) (clrMartingale hW u X t ω) ∂P)
      atTop (𝓝 (∫ x, ℛ x * S x ∂π)) := by
  let C_rem : ℝ :=
    Real.sqrt (4 * ∫ x, (ℛ x) ^ 2 ∂π) * Real.sqrt (∫ x, nemdSqNorm (u x) ∂π)
  have hrem_zero : Tendsto (fun t : ℝ ↦
      t⁻¹ * ∫ ω, (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) * clrMartingale hW u X t ω ∂P)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ C_rem * (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
      have hsq_top : Tendsto Real.sqrt atTop atTop :=
        Filter.tendsto_atTop.mpr fun b ↦ by
          filter_upwards [eventually_ge_atTop (max b 0 ^ 2)] with t ht
          calc b ≤ max b 0 := le_max_left b 0
            _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
            _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
      simpa [mul_zero] using (tendsto_inv_atTop_zero.comp hsq_top).const_mul C_rem
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    let D_t (ω : Ω) : ℝ := ℛ (X 0 ω) - ℛ (X t.toNNReal ω)
    let Z_t (ω : Ω) : ℝ := clrMartingale hW u X t ω
    have hD_lp : MemLp D_t 2 P := (hℛ_ito.memLp_X 0).sub (hℛ_ito.memLp_X t.toNNReal)
    have hZ_lp : MemLp Z_t 2 P := by
      dsimp only [Z_t]; simp_rw [clrMartingale_apply]
      exact memLp_finsetSum Finset.univ fun j _ ↦
        (hW j).memLp_itoIntegral (hW_cont j) (hu_bi j) t.toNNReal
    have hD_sq_le : ∫ ω, (D_t ω) ^ 2 ∂P ≤ 4 * ∫ x, (ℛ x) ^ 2 ∂π := by
      have hpt (ω : Ω) : (D_t ω) ^ 2 ≤ 2 * (ℛ (X 0 ω)) ^ 2 + 2 * (ℛ (X t.toNNReal ω)) ^ 2 := by
        dsimp only [D_t]; nlinarith [sq_nonneg (ℛ (X 0 ω) + ℛ (X t.toNNReal ω))]
      have hi0 : Integrable (fun ω ↦ (ℛ (X 0 ω)) ^ 2) P :=
        ((hlaw 0).memLp_comp hℛ_lp).integrable_sq
      have hit : Integrable (fun ω ↦ (ℛ (X t.toNNReal ω)) ^ 2) P :=
        ((hlaw t.toNNReal).memLp_comp hℛ_lp).integrable_sq
      have hm := integral_mono hD_lp.integrable_sq ((hi0.const_mul 2).add (hit.const_mul 2)) hpt
      have he0 : ∫ ω, (ℛ (X 0 ω)) ^ 2 ∂P = ∫ x, (ℛ x) ^ 2 ∂π :=
        (hlaw 0).integral_comp (f := fun x ↦ (ℛ x) ^ 2) (hℛ_lp.aestronglyMeasurable.pow 2)
      have het : ∫ ω, (ℛ (X t.toNNReal ω)) ^ 2 ∂P = ∫ x, (ℛ x) ^ 2 ∂π :=
        (hlaw t.toNNReal).integral_comp (f := fun x ↦ (ℛ x) ^ 2) (hℛ_lp.aestronglyMeasurable.pow 2)
      have hadd := integral_add (f := fun ω ↦ 2 * (ℛ (X 0 ω)) ^ 2)
        (g := fun ω ↦ 2 * (ℛ (X t.toNNReal ω)) ^ 2) (hi0.const_mul 2) (hit.const_mul 2)
      dsimp only [Pi.add_apply] at hm hadd
      rw [hadd, integral_const_mul, integral_const_mul, he0, het] at hm
      linarith
    have hZ_sq_eq : ∫ ω, (Z_t ω) ^ 2 ∂P = t * ∫ x, nemdSqNorm (u x) ∂π := by
      dsimp only [Z_t]; simp_rw [clrMartingale_apply]
      rw [integral_sum_itoIntegral_sq hW_cont hW_orth hu_bi t.toNNReal]
      have hprod : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin m, (u (X p.1 p.2) j) ^ 2)
          ((timeMeasure t.toNNReal).prod P) :=
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hu_bi j).memLp_timeMeasure t.toNNReal).integrable_sq
      rw [integral_prod _ hprod, timeMeasure_eq_nnvolume_restrict,
        integral_Ioc_nnvolume_eq_intervalIntegral ht.le, intervalIntegral.integral_of_le ht.le]
      have hsec : ∀ s ∈ Set.Ioc 0 t,
          ∫ ω, (∑ j : Fin m, (u (X s.toNNReal ω) j) ^ 2) ∂P = ∫ x, nemdSqNorm (u x) ∂π :=
        fun s _ ↦ by
          simp_rw [← nemdSqNorm_apply]
          exact (hlaw s.toNNReal).integral_comp (hu_lp.integrable le_rfl).aestronglyMeasurable
      rw [setIntegral_congr_fun measurableSet_Ioc hsec, setIntegral_const,
        Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul]
    have hcs := cs_integral_abs_le hD_lp hZ_lp
    rw [hZ_sq_eq, Real.sqrt_mul ht.le] at hcs
    have hcs2 : |∫ ω, D_t ω * Z_t ω ∂P| ≤ C_rem * Real.sqrt t := by
      calc |∫ ω, D_t ω * Z_t ω ∂P|
          ≤ Real.sqrt (∫ ω, (D_t ω) ^ 2 ∂P) *
              (Real.sqrt t * Real.sqrt (∫ x, nemdSqNorm (u x) ∂π)) := hcs
        _ ≤ Real.sqrt (4 * ∫ x, (ℛ x) ^ 2 ∂π) *
              (Real.sqrt t * Real.sqrt (∫ x, nemdSqNorm (u x) ∂π)) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hD_sq_le) (by positivity)
        _ = C_rem * Real.sqrt t := by dsimp only [C_rem]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    calc t⁻¹ * |∫ ω, D_t ω * Z_t ω ∂P|
        ≤ t⁻¹ * (C_rem * Real.sqrt t) := mul_le_mul_of_nonneg_left hcs2 (inv_nonneg.mpr ht.le)
      _ = C_rem * (Real.sqrt t)⁻¹ := by
          have hsq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
          have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
          conv_lhs => rw [hsq]
          field_simp [hsq_ne]
          rw [Real.sqrt_sq (Real.sqrt_nonneg t), mul_comm]
  have hsum := (tendsto_const_nhds (x := ∫ x, ℛ x * S x ∂π)).add hrem_zero
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [clr_expectation_eq hW_cont hW_orth hlaw hσu hu_bi hF_grad_int hpoisson hℛ_ito ht, hibp_S]

private lemma memLp_sq_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun x ↦ (f x) ^ 2) 2 μ := by
  have hsm : AEStronglyMeasurable (fun x ↦ (f x) ^ 2) μ := hf.aestronglyMeasurable.pow 2
  rw [memLp_two_iff_integrable_sq hsm]
  have hr := hf.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have h4 : Integrable (fun x ↦ ‖f x‖ ^ 4) μ := by
    simpa only [ENNReal.toReal_ofNat, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      using hr
  exact h4.congr (.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_eq_abs, ← sq_abs (f x)]; ring)

/-- Uniform-in-time variance bound for the centered likelihood ratio estimator across all $t > 0$:
for an `IsFilteredIndepPreBrownian` driving Brownian motion $W$, stationary $X_s \sim \pi$ with
$R, \mathcal{R} \in L^4(\pi)$, bounded control $|u_j| \le M_u$, and bounded Poisson gradient
$|(\sigma^\top \nabla \mathcal{R})_j| \le M_g$, there exists $C > 0$ such that
$$\forall t > 0,\qquad \mathrm{Var}\!\left[\left(\frac{1}{t}\int_0^t R(X_s)\,\mathrm{d}s\right)
Z_t\right] \le C.$$ -/
theorem clrEstimator_variance_le {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X : ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)}
    (hlaw : ∀ s : ℝ≥0, HasLaw (X s) π P)
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {u : (Fin d → ℝ) → Fin m → ℝ} {R ℛ : (Fin d → ℝ) → ℝ}
    {M_R M_u M_g : ℝ} (hMR : 0 ≤ M_R) (hMu : 0 ≤ M_u) (hMg : 0 ≤ M_g)
    (hR_bdd : ∀ x, |R x| ≤ M_R)
    (hu_bdd : ∀ x j, |u x j| ≤ M_u)
    (hg_bdd : ∀ x j, |((σ x)ᵀ.mulVec (nemdGrad ℛ x)) j| ≤ M_g)
    (hℛ_lp4 : MemLp ℛ 4 π)
    (hu_bi : ∀ j : Fin m, BrownianIntegrable ℱ P (fun s ω ↦ u (X s ω) j))
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ x = R x)
    (hℛ_ito : IsMultiItoProcess ℱ W P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (fun s ω ↦ ℛ (X s ω)) (fun ω ↦ ℛ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ (X s ω))
      (fun j s ω ↦ ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      variance (fun ω ↦ clrEstimator R t (fun s ↦ X s.toNNReal ω)
        (clrMartingale (fun j ↦ hB.coord_isFilteredPreBrownianReal j) u X t ω)) P ≤ C := by
  let hW (j : Fin m) := hB.coord_isFilteredPreBrownianReal j
  let u_p (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := u (X s ω) j
  let g_p (j : Fin m) (s : ℝ≥0) (ω : Ω) : ℝ := ((σ (X s ω))ᵀ.mulVec (nemdGrad ℛ (X s ω))) j
  have hbdg4 {H : Fin m → ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
      (hH_bi : ∀ j, BrownianIntegrable ℱ P (H j))
      (hH_bdd : ∀ j s ω, |H j s ω| ≤ K) (τ : ℝ≥0) :
      MemLp (indepMultiIto hB H τ) 4 P ∧
        ∫ ω, (indepMultiIto hB H τ ω) ^ 4 ∂P ≤
          36 * ((m : ℝ) * K ^ 2) ^ 2 * (τ : ℝ) ^ 2 := by
    have hIoc_fin : nnvolume (Set.Ioc 0 τ) < ⊤ := by simp [TauCeti.nnvolume_Ioc]
    have hqv_le (ω : Ω) : multiItoQuadVar H τ ω ≤ ((m : ℝ) * K ^ 2) * (τ : ℝ) := by
      rw [multiItoQuadVar_apply]
      have hj (j : Fin m) : itoQuadVar (H j) τ ω ≤ K ^ 2 * (τ : ℝ) := by
        rw [itoQuadVar_apply]
        by_cases hhi : IntegrableOn (fun s ↦ (H j s ω) ^ 2) (Set.Ioc 0 τ) nnvolume
        · calc ∫ s in Set.Ioc 0 τ, (H j s ω) ^ 2 ∂nnvolume
              ≤ ∫ _ in Set.Ioc 0 τ, K ^ 2 ∂nnvolume := by
                refine setIntegral_mono_on hhi (integrableOn_const (hs := hIoc_fin.ne))
                  measurableSet_Ioc fun s _ ↦ ?_
                rw [← sq_abs (H j s ω)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd j s ω) 2
            _ = K ^ 2 * (τ : ℝ) := by
                rw [setIntegral_const, Measure.real, TauCeti.nnvolume_Ioc, tsub_zero,
                  ENNReal.coe_toReal, smul_eq_mul, mul_comm]
        · rw [integral_undef hhi]; positivity
      calc ∑ j : Fin m, itoQuadVar (H j) τ ω
          ≤ ∑ _ : Fin m, K ^ 2 * (τ : ℝ) := Finset.sum_le_sum fun j _ ↦ hj j
        _ = ((m : ℝ) * K ^ 2) * (τ : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hqv_nn (ω : Ω) : 0 ≤ multiItoQuadVar H τ ω := multiItoQuadVar_nonneg H τ ω
    have hqv2_le (ω : Ω) : (multiItoQuadVar H τ ω - multiItoQuadVar H 0 ω) ^ 2 ≤
        (((m : ℝ) * K ^ 2) * (τ : ℝ)) ^ 2 := by
      rw [multiItoQuadVar_zero_time, sub_zero]
      exact pow_le_pow_left₀ (hqv_nn ω) (hqv_le ω) 2
    have hpred_qv := isStronglyPredictable_multiItoQuadVar
      (fun j ↦ (hH_bi j).isStronglyPredictable)
    have hQ_sm : StronglyMeasurable
        (fun ω ↦ (multiItoQuadVar H τ ω - multiItoQuadVar H 0 ω) ^ 2) :=
      (((hpred_qv.stronglyAdapted τ).mono (ℱ.le τ)).sub
        ((hpred_qv.stronglyAdapted 0).mono (ℱ.le 0))).pow 2
    have hQ2_int : Integrable (fun ω ↦ (multiItoQuadVar H τ ω - multiItoQuadVar H 0 ω) ^ 2) P :=
      (integrable_const ((((m : ℝ) * K ^ 2) * (τ : ℝ)) ^ 2)).mono' hQ_sm.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hqv2_le ω)
    have h0_ae := hB.indepMultiIto_zero_time_ae_eq hW_cont hH_bi
    have hsub_ae : (fun ω ↦ indepMultiIto hB H τ ω - indepMultiIto hB H 0 ω) =ᵐ[P]
        indepMultiIto hB H τ := by
      filter_upwards [h0_ae] with ω h0
      have h0' : indepMultiIto hB H 0 ω = 0 := h0
      rw [h0', sub_zero]
    have hmem4 : MemLp (indepMultiIto hB H τ) 4 P :=
      (hB.memLp_four_indepMultiIto_sub hW_cont hH_bi zero_le hQ2_int).ae_eq hsub_ae
    have h4_le := hB.integral_pow_four_indepMultiIto_sub_le hW_cont hH_bi zero_le hQ2_int
    have h4_eq : ∫ ω, (indepMultiIto hB H τ ω - indepMultiIto hB H 0 ω) ^ 4 ∂P =
        ∫ ω, (indepMultiIto hB H τ ω) ^ 4 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with ω hω; rw [hω]
    rw [h4_eq] at h4_le
    refine ⟨hmem4, ?_⟩
    calc ∫ ω, (indepMultiIto hB H τ ω) ^ 4 ∂P
        ≤ 36 * ∫ ω, (multiItoQuadVar H τ ω - multiItoQuadVar H 0 ω) ^ 2 ∂P := h4_le
      _ ≤ 36 * ∫ _, (((m : ℝ) * K ^ 2) * (τ : ℝ)) ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left
            (integral_mono hQ2_int (integrable_const _) hqv2_le) (by norm_num)
      _ = 36 * ((m : ℝ) * K ^ 2) ^ 2 * (τ : ℝ) ^ 2 := by
          rw [integral_const, probReal_univ, one_smul]; ring
  let C_Z : ℝ := 36 * ((m : ℝ) * M_u ^ 2) ^ 2
  let C_M : ℝ := 36 * ((m : ℝ) * M_g ^ 2) ^ 2
  let I_ℛ4 : ℝ := ∫ x, (ℛ x) ^ 4 ∂π
  have hCZ_nn : 0 ≤ C_Z := by positivity
  have hCM_nn : 0 ≤ C_M := by positivity
  have hIℛ4_nn : 0 ≤ I_ℛ4 := integral_nonneg fun _ ↦ by positivity
  let C_small : ℝ := M_R ^ 2 * Real.sqrt C_Z
  let C_large : ℝ := 2 * Real.sqrt (16 * I_ℛ4) * Real.sqrt C_Z + 2 * Real.sqrt C_M * Real.sqrt C_Z
  let C_tot : ℝ := max C_small C_large + 1
  refine ⟨C_tot, by positivity, fun t ht ↦ ?_⟩
  let Est (ω : Ω) : ℝ := clrEstimator R t (fun s ↦ X s.toNNReal ω) (clrMartingale hW u X t ω)
  have hZ_eq_indep (ω : Ω) : clrMartingale hW u X t ω = indepMultiIto hB u_p t.toNNReal ω := by
    rw [clrMartingale_apply, indepMultiIto_apply]
  have hZ4 := hbdg4 hMu hu_bi (fun j s ω ↦ hu_bdd (X s ω) j) t.toNNReal
  have hM4 := hbdg4 hMg hℛ_ito.brownianIntegrable_diff (fun j s ω ↦ hg_bdd (X s ω) j) t.toNNReal
  have hZ2_lp : MemLp (fun ω ↦ (indepMultiIto hB u_p t.toNNReal ω) ^ 2) 2 P :=
    memLp_sq_of_memLp_four hZ4.1
  have hM2_lp : MemLp (fun ω ↦ (indepMultiIto hB g_p t.toNNReal ω) ^ 2) 2 P :=
    memLp_sq_of_memLp_four hM4.1
  have hℛ2_lp (s : ℝ≥0) : MemLp (fun ω ↦ (ℛ (X s ω)) ^ 2) 2 P :=
    (hlaw s).memLp_comp (memLp_sq_of_memLp_four hℛ_lp4)
  have hae_est : Est =ᵐ[P] fun ω ↦
      (t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) +
        t⁻¹ * indepMultiIto hB g_p t.toNNReal ω) * indepMultiIto hB u_p t.toNNReal ω := by
    filter_upwards [gk_poisson_ito_ae_eq (S := fun _ ↦ (1 : ℝ)) ht hpoisson hℛ_ito] with ω hω
    simp only [mul_one, one_div] at hω
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hmul := congrArg (fun z : ℝ ↦ (Real.sqrt t)⁻¹ * z) hω
    have hsq_inv : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt ht.le]
    rw [← mul_assoc, hsq_inv, mul_add, ← mul_assoc, hsq_inv, ← mul_assoc, hsq_inv] at hmul
    dsimp only [Est]
    rw [clrEstimator_apply, hZ_eq_indep ω, hmul, indepMultiIto_apply hB g_p]
  have hD2_lp : MemLp (fun ω ↦ (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2) 2 P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2) P :=
      (((hℛ_ito.memLp_X 0).sub (hℛ_ito.memLp_X t.toNNReal)).aestronglyMeasurable).pow 2
    rw [memLp_two_iff_integrable_sq hsm]
    have h04 : Integrable (fun ω ↦ (ℛ (X 0 ω)) ^ 4) P := by
      simpa [← pow_mul] using (hℛ2_lp 0).integrable_sq
    have ht4 : Integrable (fun ω ↦ (ℛ (X t.toNNReal ω)) ^ 4) P := by
      simpa [← pow_mul] using (hℛ2_lp t.toNNReal).integrable_sq
    have hdom_d : Integrable
        (fun ω ↦ 8 * (ℛ (X 0 ω)) ^ 4 + 8 * (ℛ (X t.toNNReal ω)) ^ 4) P :=
      (h04.const_mul 8).add (ht4.const_mul 8)
    refine hdom_d.mono' (hsm.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2 ≤
        2 * (ℛ (X 0 ω)) ^ 2 + 2 * (ℛ (X t.toNNReal ω)) ^ 2 := by
      nlinarith [sq_nonneg (ℛ (X 0 ω) + ℛ (X t.toNNReal ω))]
    have h2 : ((ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2) ^ 2 ≤
        (2 * (ℛ (X 0 ω)) ^ 2 + 2 * (ℛ (X t.toNNReal ω)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [sq_nonneg ((ℛ (X 0 ω)) ^ 2 - (ℛ (X t.toNNReal ω)) ^ 2)]
  have hEst_lp : MemLp Est 2 P := by
    let rhs (ω : Ω) : ℝ :=
      (t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) +
        t⁻¹ * indepMultiIto hB g_p t.toNNReal ω) * indepMultiIto hB u_p t.toNNReal ω
    have hrhs_sm : AEStronglyMeasurable rhs P :=
      (((((hℛ_ito.memLp_X 0).sub
        (hℛ_ito.memLp_X t.toNNReal)).aestronglyMeasurable.const_mul t⁻¹).add
        (hM4.1.aestronglyMeasurable.const_mul t⁻¹)).mul hZ4.1.aestronglyMeasurable)
    have hrhs_sq_int : Integrable (fun ω ↦ (rhs ω) ^ 2) P := by
      have hdom : Integrable (fun ω ↦
          2 * t⁻¹ ^ 2 * ((ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2 *
            (indepMultiIto hB u_p t.toNNReal ω) ^ 2) +
          2 * t⁻¹ ^ 2 * ((indepMultiIto hB g_p t.toNNReal ω) ^ 2 *
            (indepMultiIto hB u_p t.toNNReal ω) ^ 2)) P :=
        ((hD2_lp.integrable_mul hZ2_lp).const_mul (2 * t⁻¹ ^ 2)).add
          ((hM2_lp.integrable_mul hZ2_lp).const_mul (2 * t⁻¹ ^ 2))
      refine hdom.mono' (hrhs_sm.pow 2) (.of_forall fun ω ↦ ?_)
      dsimp only [rhs]
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      have h1 : (t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) +
            t⁻¹ * indepMultiIto hB g_p t.toNNReal ω) ^ 2 ≤
          2 * (t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω))) ^ 2 +
            2 * (t⁻¹ * indepMultiIto hB g_p t.toNNReal ω) ^ 2 := by
        nlinarith [sq_nonneg (t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) -
          t⁻¹ * indepMultiIto hB g_p t.toNNReal ω)]
      have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg (indepMultiIto hB u_p t.toNNReal ω))
      linarith
    exact ((memLp_two_iff_integrable_sq hrhs_sm).mpr hrhs_sq_int).ae_eq hae_est.symm
  have hvar_le_sq : variance Est P ≤ ∫ ω, (Est ω) ^ 2 ∂P := by
    rw [variance_eq_sub hEst_lp]
    dsimp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ ω, Est ω ∂P)]
  have hcoe_t : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  by_cases ht1 : t ≤ 1
  · have havg_le (ω : Ω) : |t⁻¹ * ∫ s in (0 : ℝ)..t, R (X s.toNNReal ω)| ≤ M_R := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht), intervalIntegral.integral_of_le ht.le]
      by_cases hRi : IntegrableOn (fun s ↦ R (X s.toNNReal ω)) (Set.Ioc 0 t) volume
      · have habs : |∫ s in Set.Ioc 0 t, R (X s.toNNReal ω)| ≤ M_R * t := by
          calc |∫ s in Set.Ioc 0 t, R (X s.toNNReal ω)|
              ≤ ∫ s in Set.Ioc 0 t, |R (X s.toNNReal ω)| := abs_integral_le_integral_abs
            _ ≤ ∫ _ in Set.Ioc 0 t, M_R :=
                setIntegral_mono_on hRi.abs (integrableOn_const (hs := by simp))
                  measurableSet_Ioc fun s _ ↦ hR_bdd (X s.toNNReal ω)
            _ = M_R * t := by
                rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul,
                  mul_comm]
        calc t⁻¹ * |∫ s in Set.Ioc 0 t, R (X s.toNNReal ω)|
            ≤ t⁻¹ * (M_R * t) := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr ht.le)
          _ = M_R := by field_simp [ht.ne']
      · rw [integral_undef hRi, abs_zero, mul_zero]; exact hMR
    have hpt_sq (ω : Ω) : (Est ω) ^ 2 ≤ M_R ^ 2 * (indepMultiIto hB u_p t.toNNReal ω) ^ 2 := by
      dsimp only [Est]
      rw [clrEstimator_apply, hZ_eq_indep ω, mul_pow, ← sq_abs (t⁻¹ * _)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (havg_le ω) 2) (sq_nonneg _)
    have hZ2_int_le : ∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P ≤ Real.sqrt C_Z := by
      have hcs := cs_integral_abs_le (memLp_const (1 : ℝ)) hZ2_lp
      have hlhs : ∫ ω, (1 : ℝ) * (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P =
          ∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P := by simp
      have h1_sq : ∫ _ : Ω, (1 : ℝ) ^ 2 ∂P = 1 := by simp [probReal_univ]
      have hZ4_eq : ∫ ω, ((indepMultiIto hB u_p t.toNNReal ω) ^ 2) ^ 2 ∂P =
          ∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [hlhs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), h1_sq, Real.sqrt_one,
        one_mul, hZ4_eq] at hcs
      have ht2_le : (t.toNNReal : ℝ) ^ 2 ≤ 1 := by
        rw [hcoe_t]
        simpa using pow_le_pow_left₀ ht.le ht1 2
      have hZ4_le1 : ∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P ≤ C_Z := by
        calc ∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P
            ≤ C_Z * (t.toNNReal : ℝ) ^ 2 := hZ4.2
          _ ≤ C_Z * 1 := mul_le_mul_of_nonneg_left ht2_le hCZ_nn
          _ = C_Z := mul_one C_Z
      exact hcs.trans (Real.sqrt_le_sqrt hZ4_le1)
    calc variance Est P
        ≤ ∫ ω, (Est ω) ^ 2 ∂P := hvar_le_sq
      _ ≤ ∫ ω, M_R ^ 2 * (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P :=
          integral_mono hEst_lp.integrable_sq
            ((hZ2_lp.integrable one_le_two).const_mul _) hpt_sq
      _ = M_R ^ 2 * ∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ M_R ^ 2 * Real.sqrt C_Z := mul_le_mul_of_nonneg_left hZ2_int_le (sq_nonneg M_R)
      _ ≤ max C_small C_large := le_max_left _ _
      _ ≤ C_tot := by dsimp only [C_tot]; linarith
  · have ht1_le : 1 ≤ t := le_of_not_ge ht1
    have hD4_le : ∫ ω, ((ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2) ^ 2 ∂P ≤ 16 * I_ℛ4 := by
      have hpt (ω : Ω) : ((ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2) ^ 2 ≤
          8 * (ℛ (X 0 ω)) ^ 4 + 8 * (ℛ (X t.toNNReal ω)) ^ 4 := by
        have h1 : (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2 ≤
            2 * (ℛ (X 0 ω)) ^ 2 + 2 * (ℛ (X t.toNNReal ω)) ^ 2 := by
          nlinarith [sq_nonneg (ℛ (X 0 ω) + ℛ (X t.toNNReal ω))]
        have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        nlinarith [sq_nonneg ((ℛ (X 0 ω)) ^ 2 - (ℛ (X t.toNNReal ω)) ^ 2)]
      have h04 : Integrable (fun ω ↦ (ℛ (X 0 ω)) ^ 4) P := by
        simpa [← pow_mul] using (hℛ2_lp 0).integrable_sq
      have ht4 : Integrable (fun ω ↦ (ℛ (X t.toNNReal ω)) ^ 4) P := by
        simpa [← pow_mul] using (hℛ2_lp t.toNNReal).integrable_sq
      have he0 : ∫ ω, (ℛ (X 0 ω)) ^ 4 ∂P = I_ℛ4 :=
        (hlaw 0).integral_comp (f := fun x ↦ (ℛ x) ^ 4) (hℛ_lp4.aestronglyMeasurable.pow 4)
      have het : ∫ ω, (ℛ (X t.toNNReal ω)) ^ 4 ∂P = I_ℛ4 :=
        (hlaw t.toNNReal).integral_comp (f := fun x ↦ (ℛ x) ^ 4)
          (hℛ_lp4.aestronglyMeasurable.pow 4)
      have hm := integral_mono hD2_lp.integrable_sq ((h04.const_mul 8).add (ht4.const_mul 8)) hpt
      have hadd := integral_add (f := fun ω ↦ 8 * (ℛ (X 0 ω)) ^ 4)
        (g := fun ω ↦ 8 * (ℛ (X t.toNNReal ω)) ^ 4) (h04.const_mul 8) (ht4.const_mul 8)
      dsimp only [Pi.add_apply] at hm hadd
      rw [hadd, integral_const_mul, integral_const_mul, he0, het] at hm
      linarith
    have hDZ_le : ∫ ω, (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2 *
        (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P ≤
        Real.sqrt (16 * I_ℛ4) * (Real.sqrt C_Z * t) := by
      have hcs := cs_integral_abs_le hD2_lp hZ2_lp
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hcs
      have hZ4_eq : ∫ ω, ((indepMultiIto hB u_p t.toNNReal ω) ^ 2) ^ 2 ∂P =
          ∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [hZ4_eq] at hcs
      have hZ_sqrt : Real.sqrt (∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P) ≤
          Real.sqrt C_Z * t := by
        calc Real.sqrt (∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P)
            ≤ Real.sqrt (C_Z * (t.toNNReal : ℝ) ^ 2) := Real.sqrt_le_sqrt hZ4.2
          _ = Real.sqrt C_Z * t := by rw [hcoe_t, Real.sqrt_mul hCZ_nn, Real.sqrt_sq ht.le]
      exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hD4_le) hZ_sqrt
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hMZ_le : ∫ ω, (indepMultiIto hB g_p t.toNNReal ω) ^ 2 *
        (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P ≤
        Real.sqrt C_M * Real.sqrt C_Z * t ^ 2 := by
      have hcs := cs_integral_abs_le hM2_lp hZ2_lp
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hcs
      have hM4_eq : ∫ ω, ((indepMultiIto hB g_p t.toNNReal ω) ^ 2) ^ 2 ∂P =
          ∫ ω, (indepMultiIto hB g_p t.toNNReal ω) ^ 4 ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ by ring)
      have hZ4_eq : ∫ ω, ((indepMultiIto hB u_p t.toNNReal ω) ^ 2) ^ 2 ∂P =
          ∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [hM4_eq, hZ4_eq] at hcs
      have hM_sqrt : Real.sqrt (∫ ω, (indepMultiIto hB g_p t.toNNReal ω) ^ 4 ∂P) ≤
          Real.sqrt C_M * t := by
        calc Real.sqrt (∫ ω, (indepMultiIto hB g_p t.toNNReal ω) ^ 4 ∂P)
            ≤ Real.sqrt (C_M * (t.toNNReal : ℝ) ^ 2) := Real.sqrt_le_sqrt hM4.2
          _ = Real.sqrt C_M * t := by rw [hcoe_t, Real.sqrt_mul hCM_nn, Real.sqrt_sq ht.le]
      have hZ_sqrt : Real.sqrt (∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P) ≤
          Real.sqrt C_Z * t := by
        calc Real.sqrt (∫ ω, (indepMultiIto hB u_p t.toNNReal ω) ^ 4 ∂P)
            ≤ Real.sqrt (C_Z * (t.toNNReal : ℝ) ^ 2) := Real.sqrt_le_sqrt hZ4.2
          _ = Real.sqrt C_Z * t := by rw [hcoe_t, Real.sqrt_mul hCZ_nn, Real.sqrt_sq ht.le]
      calc ∫ ω, (indepMultiIto hB g_p t.toNNReal ω) ^ 2 *
              (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P
          ≤ (Real.sqrt C_M * t) * (Real.sqrt C_Z * t) :=
            hcs.trans (mul_le_mul hM_sqrt hZ_sqrt (Real.sqrt_nonneg _) (by positivity))
        _ = Real.sqrt C_M * Real.sqrt C_Z * t ^ 2 := by ring
    have hae_sq_le : ∀ᵐ ω ∂P, (Est ω) ^ 2 ≤
        2 * t⁻¹ ^ 2 * ((ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2 *
          (indepMultiIto hB u_p t.toNNReal ω) ^ 2) +
        2 * t⁻¹ ^ 2 * ((indepMultiIto hB g_p t.toNNReal ω) ^ 2 *
          (indepMultiIto hB u_p t.toNNReal ω) ^ 2) := by
      filter_upwards [hae_est] with ω hω
      rw [hω, mul_pow]
      have h1 : (t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) +
            t⁻¹ * indepMultiIto hB g_p t.toNNReal ω) ^ 2 ≤
          2 * (t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω))) ^ 2 +
            2 * (t⁻¹ * indepMultiIto hB g_p t.toNNReal ω) ^ 2 := by
        nlinarith [sq_nonneg (t⁻¹ * (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) -
          t⁻¹ * indepMultiIto hB g_p t.toNNReal ω)]
      have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg (indepMultiIto hB u_p t.toNNReal ω))
      linarith
    have hi1 : Integrable (fun ω ↦ 2 * t⁻¹ ^ 2 *
        ((ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2 * (indepMultiIto hB u_p t.toNNReal ω) ^ 2)) P :=
      (hD2_lp.integrable_mul hZ2_lp).const_mul (2 * t⁻¹ ^ 2)
    have hi2 : Integrable (fun ω ↦ 2 * t⁻¹ ^ 2 *
        ((indepMultiIto hB g_p t.toNNReal ω) ^ 2 * (indepMultiIto hB u_p t.toNNReal ω) ^ 2)) P :=
      (hM2_lp.integrable_mul hZ2_lp).const_mul (2 * t⁻¹ ^ 2)
    have ht_inv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1_le
    calc variance Est P
        ≤ ∫ ω, (Est ω) ^ 2 ∂P := hvar_le_sq
      _ ≤ ∫ ω, (2 * t⁻¹ ^ 2 * ((ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2 *
            (indepMultiIto hB u_p t.toNNReal ω) ^ 2) +
          2 * t⁻¹ ^ 2 * ((indepMultiIto hB g_p t.toNNReal ω) ^ 2 *
            (indepMultiIto hB u_p t.toNNReal ω) ^ 2)) ∂P :=
          integral_mono_ae hEst_lp.integrable_sq (hi1.add hi2) hae_sq_le
      _ = 2 * t⁻¹ ^ 2 * (∫ ω, (ℛ (X 0 ω) - ℛ (X t.toNNReal ω)) ^ 2 *
            (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P) +
          2 * t⁻¹ ^ 2 * (∫ ω, (indepMultiIto hB g_p t.toNNReal ω) ^ 2 *
            (indepMultiIto hB u_p t.toNNReal ω) ^ 2 ∂P) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * t⁻¹ ^ 2 * (Real.sqrt (16 * I_ℛ4) * (Real.sqrt C_Z * t)) +
          2 * t⁻¹ ^ 2 * (Real.sqrt C_M * Real.sqrt C_Z * t ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hDZ_le (by positivity))
            (mul_le_mul_of_nonneg_left hMZ_le (by positivity))
      _ = (2 * Real.sqrt (16 * I_ℛ4) * Real.sqrt C_Z) * t⁻¹ +
          2 * Real.sqrt C_M * Real.sqrt C_Z := by
          field_simp [ht.ne']
      _ ≤ (2 * Real.sqrt (16 * I_ℛ4) * Real.sqrt C_Z) * 1 +
          2 * Real.sqrt C_M * Real.sqrt C_Z :=
          add_le_add_left (mul_le_mul_of_nonneg_left ht_inv_le (by positivity)) _
      _ = C_large := by dsimp only [C_large]; ring
      _ ≤ max C_small C_large := le_max_right _ _
      _ ≤ C_tot := by dsimp only [C_tot]; linarith

end CenteredLikelihoodRatio

end Papers.arxiv_2605_10507

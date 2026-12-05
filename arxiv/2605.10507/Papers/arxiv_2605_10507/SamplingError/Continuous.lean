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

public import Papers.arxiv_2605_10507.EquilibriumSampling
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.Martingale.AdaptiveStrongLaw
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Process.StochasticInterval

/-!
# Continuous-Time Equilibrium Sampling Error Estimates (§2.4.1)

This module formalizes Section 2.4.1 (`\label{eq:sampling_error_continuous}`, lines 286 and
382–416) of `arXiv:2605.10507` under standard Lean axioms:

1. Continuous-time ergodic average estimator `timeAverageEst`, Itô–Poisson martingale decomposition
   (`timeAverageEst_ito_poisson_ae_eq`), finite-horizon bias identities and `O(1/T)` bounds
   (`timeAverageEst_bias_eq`, `timeAverageEst_bias_le`, `timeAverageEst_bias_isBigO`).
2. Pathwise almost-sure ergodicity along integer and continuous horizons via the martingale strong
   law (`ae_tendsto_timeAverageEst_of_poisson`, `ae_tendsto_timeAverageEst_real_of_poisson`).
3. Asymptotic variance `continuousAsymptoticVar` and its equivalent diffusion, Dirichlet-form,
   resolvent, and time-integrated autocorrelation representations
   (`continuousAsymptoticVar_eq_two_mul_integral_neg_generator`,
   `overdamped_asymptoticVar_eq_two_mul_dirichlet`,
   `underdamped_asymptoticVar_eq_two_mul_dirichlet`,
   `integral_poisson_eq_resolvent_and_autocorr`).
4. Asymptotic variance scaling limit `tendsto_mul_variance_timeAverageEst`
   ($\lim_{T\to\infty} T\,\mathrm{Var}(\widehat{\varphi}_T) = v_\varphi$) and continuous-time
   martingale central limit theorem `tendstoInDistribution_sqrt_timeAverageEst`.

## Source correspondence

* `noneq_review.tex` §2.3 (`\label{eq:ergodic_theorem}`, L286):
  `ae_tendsto_timeAverageEst_of_poisson`, `ae_tendsto_timeAverageEst_real_of_poisson`.
* `noneq_review.tex` §2.4.1 (`\label{eq:sampling_error_continuous}`, L382–416):
  `timeAverageEst`, `timeAverageEst_ito_poisson_ae_eq`, `timeAverageEst_bias_eq`,
  `timeAverageEst_bias_le`, `timeAverageEst_bias_isBigO`, `continuousAsymptoticVar`,
  `continuousAsymptoticVar_eq_two_mul_integral_neg_generator`,
  `overdamped_asymptoticVar_eq_two_mul_dirichlet`,
  `underdamped_asymptoticVar_eq_two_mul_dirichlet`,
  `integral_poisson_eq_resolvent_and_autocorr`, `tendsto_mul_variance_timeAverageEst`,
  `tendstoInDistribution_sqrt_timeAverageEst`.

## Formalization notes

* Equation at L407 writes `Var(\widehat{\varphi}_T) = v_\varphi / T` as an exact equality at finite
  `T`, omitting boundary and cross terms of order `O(T^{-3/2})` and `O(T^{-2})`. The sharp true
  statement is the asymptotic scaling limit `lim_{T → ∞} T * Var(\widehat{\varphi}_T) = v_\varphi`
  proved in `tendsto_mul_variance_timeAverageEst`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

section ContinuousTimeError

/-- Continuous-time ergodic average estimator
$\widehat{\varphi}_T = T^{-1}\int_0^T \varphi(x_s)\,\mathrm{d}s$. -/
noncomputable def timeAverageEst {E : Type*} (φ : E → ℝ) (T : ℝ) (x : ℝ → E) : ℝ :=
  T⁻¹ * ∫ s in (0 : ℝ)..T, φ (x s)

/-- Function-level definitional equation for `timeAverageEst`. -/
theorem timeAverageEst_def {E : Type*} (φ : E → ℝ) (T : ℝ) :
    timeAverageEst φ T = fun x ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, φ (x s) := by
  rfl

/-- Pointwise evaluation of `timeAverageEst`. -/
@[simp, grind =]
theorem timeAverageEst_apply {E : Type*} (φ : E → ℝ) (T : ℝ) (x : ℝ → E) :
    timeAverageEst φ T x = T⁻¹ * ∫ s in (0 : ℝ)..T, φ (x s) := by
  rfl

private lemma map_coe_timeMeasure_eq' {t : ℝ} (ht : 0 ≤ t) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure t.toNNReal) = volume.restrict (Set.Ioc 0 t) := by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc, Real.coe_toNNReal t ht]
  have emb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [emb.map_comap, Measure.restrict_restrict emb.measurableSet_range, Set.inter_eq_right.mpr]
  rintro x ⟨hx, _⟩
  exact ⟨⟨x, hx.le⟩, rfl⟩

private lemma integral_Ioc_nnvolume_eq_intervalIntegral' {f : ℝ≥0 → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Set.Ioc 0 t.toNNReal, f s ∂nnvolume) = ∫ s in (0 : ℝ)..t, f s.toNNReal := by
  rw [intervalIntegral.integral_of_le ht, ← map_coe_timeMeasure_eq' ht,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe, timeMeasure_eq_nnvolume_restrict]

private lemma integral_sum_itoIntegral_sq' {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {b : ι → ℝ≥0 → Ω → ℝ} (hb : ∀ j, BrownianIntegrable ℱ P (b j)) (t : ℝ≥0) :
    ∫ ω, (∑ j : ι, (hW j).itoIntegral (b j) t ω) ^ 2 ∂P =
      ∫ p, (∑ j : ι, (b j p.1 p.2) ^ 2) ∂((timeMeasure t).prod P) := by
  have hsum : (fun ω ↦ (∑ j : ι, (hW j).itoIntegral (b j) t ω) ^ 2) =
      fun ω ↦ ∑ p : ι × ι, (hW p.1).itoIntegral (b p.1) t ω *
        (hW p.2).itoIntegral (b p.2) t ω := by
    ext ω; rw [sq, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hp_int (p : ι × ι) : Integrable (fun ω ↦
      (hW p.1).itoIntegral (b p.1) t ω * (hW p.2).itoIntegral (b p.2) t ω) P :=
    ((hW p.1).memLp_itoIntegral (hW_cont p.1) (hb p.1) t).integrable_mul
      ((hW p.2).memLp_itoIntegral (hW_cont p.2) (hb p.2) t)
  rw [hsum, integral_finsetSum Finset.univ fun p _ ↦ hp_int p, Fintype.sum_prod_type]
  have hdiag (j : ι) : ∑ k : ι,
      ∫ ω, (hW j).itoIntegral (b j) t ω * (hW k).itoIntegral (b k) t ω ∂P =
      ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
    rw [Finset.sum_eq_single j]
    · simp_rw [← sq]
      exact (hW j).integral_sq_itoIntegral (hW_cont j) (hb j) t
    · intro k _ hkj
      exact (isCrossOrthogonalBrownian_iff.mp hW_orth) j k hkj.symm (b j) (b k) (hb j) (hb k) t
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hdiag]
  exact (integral_finsetSum Finset.univ
    (f := fun (j : ι) (p : ℝ≥0 × Ω) ↦ (b j p.1 p.2) ^ 2) fun j _ ↦
    ((hb j).memLp_timeMeasure t).integrable_sq).symm

/-- **Itô–Poisson time-average decomposition**: for a solution `Φ` of `-L₀ Φ = Π_π φ` and `Φ ∘ X`
satisfying the Itô integral equation with drift `L₀ Φ(X_s)` and diffusion vector
`k ↦ ∑ i, σ(X_s)_{ik} ∂_i Φ(X_s)`,
`φ̂_T - ∫ φ dπ = (Φ(X₀) - Φ(X_T)) / T + T⁻¹ ∑_k ∫₀^T (σ(X_s)ᵀ ∇Φ(X_s))_k dW_s^{(k)}` a.s. -/
theorem timeAverageEst_ito_poisson_ae_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {φ Φ : (Fin d → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        centeringProj π φ x)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      (fun k s ω ↦ ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω))) :
    ∀ᵐ ω ∂P,
      timeAverageEst φ T (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π =
        (Φ (X 0 ω) - Φ (X T.toNNReal ω)) / T +
          T⁻¹ * ∑ k : Fin m,
            (hW k).itoIntegral
              (fun s ω' ↦ ∑ i : Fin d, σ (X s ω') i k * coordPartial i Φ (X s ω'))
              T.toNNReal ω := by
  have ht_nn : 0 ≤ T := hT.le
  have ha_prod : Integrable (Function.uncurry fun s ω ↦
      multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      ((timeMeasure T.toNNReal).prod P) :=
    (hΦ_ito.brownianIntegrable_drift.memLp_timeMeasure T.toNNReal).integrable one_le_two
  filter_upwards [hΦ_ito.ae_eq T.toNNReal, ha_prod.prod_left_ae] with ω hω h_int
  have hL_ii : IntervalIntegrable (fun s : ℝ ↦
      multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s.toNNReal ω))
      volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nn, IntegrableOn,
      ← map_coe_timeMeasure_eq' ht_nn]
    refine NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr ?_
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      (show Integrable (fun s : ℝ≥0 ↦
        multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
        (timeMeasure T.toNNReal) from h_int)
  have hφ_ii : IntervalIntegrable (fun s : ℝ ↦ φ (X s.toNNReal ω)) volume 0 T := by
    have hrew : (fun s : ℝ ↦ φ (X s.toNNReal ω)) =
        fun s ↦ (∫ y, φ y ∂π) -
          multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s.toNNReal ω) := by
      ext s; linarith [hpoisson (X s.toNNReal ω), centeringProj_apply π φ (X s.toNNReal ω)]
    rw [hrew]; exact intervalIntegrable_const.sub hL_ii
  have hdrift : ∫ s in Set.Ioc 0 T.toNNReal,
      multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω) ∂nnvolume =
      T * (∫ y, φ y ∂π) - ∫ s in (0 : ℝ)..T, φ (X s.toNNReal ω) := by
    have heq : (fun s : ℝ≥0 ↦
        multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω)) =
        fun s ↦ (∫ y, φ y ∂π) - φ (X s ω) := by
      ext s; linarith [hpoisson (X s ω), centeringProj_apply π φ (X s ω)]
    rw [heq, integral_Ioc_nnvolume_eq_intervalIntegral' ht_nn,
      intervalIntegral.integral_sub intervalIntegrable_const hφ_ii,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hω' : Φ (X T.toNNReal ω) = Φ (X 0 ω) +
      (T * (∫ y, φ y ∂π) - ∫ s in (0 : ℝ)..T, φ (X s.toNNReal ω)) +
      ∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ ∑ i : Fin d, σ (X s ω') i k * coordPartial i Φ (X s ω')) T.toNNReal ω := by
    simpa only [hdrift] using hω
  have hdiff_φ : ∫ s in (0 : ℝ)..T, φ (X s.toNNReal ω) =
      T * (∫ y, φ y ∂π) + (Φ (X 0 ω) - Φ (X T.toNNReal ω)) +
      ∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ ∑ i : Fin d, σ (X s ω') i k * coordPartial i Φ (X s ω')) T.toNNReal ω := by
    linarith
  rw [timeAverageEst_apply, hdiff_φ]
  field_simp [hT.ne']
  ring

/-- **Exact finite-horizon bias identity**:
`E[φ̂_T] - ∫ φ dπ = (E[Φ(X₀)] - E[Φ(X_T)]) / T`. -/
theorem timeAverageEst_bias_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {φ Φ : (Fin d → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        centeringProj π φ x)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      (fun k s ω ↦ ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω))) :
    Integrable (fun ω ↦ timeAverageEst φ T (fun s ↦ X s.toNNReal ω)) P ∧
      (∫ ω, timeAverageEst φ T (fun s ↦ X s.toNNReal ω) ∂P) - ∫ y, φ y ∂π =
        ((∫ ω, Φ (X 0 ω) ∂P) - ∫ ω, Φ (X T.toNNReal ω) ∂P) / T := by
  have hae := timeAverageEst_ito_poisson_ae_eq hT hpoisson hΦ_ito
  let M : Ω → ℝ := fun ω ↦ ∑ k : Fin m,
    (hW k).itoIntegral
      (fun s ω' ↦ ∑ i : Fin d, σ (X s ω') i k * coordPartial i Φ (X s ω')) T.toNNReal ω
  have hΦ0_int : Integrable (fun ω ↦ Φ (X 0 ω)) P := (hΦ_ito.memLp_X 0).integrable one_le_two
  have hΦT_int : Integrable (fun ω ↦ Φ (X T.toNNReal ω)) P :=
    (hΦ_ito.memLp_X T.toNNReal).integrable one_le_two
  have hM_int : Integrable M P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)
        T.toNNReal).integrable one_le_two
  have hM_zero : ∫ ω, M ω ∂P = 0 := by
    simp only [M]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)
        T.toNNReal).integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ ↦
      (hW k).integral_itoIntegral_eq_zero (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)
        T.toNNReal
  have hrhs_int : Integrable (fun ω ↦ (Φ (X 0 ω) - Φ (X T.toNNReal ω)) / T + T⁻¹ * M ω) P :=
    ((hΦ0_int.sub hΦT_int).div_const T).add (hM_int.const_mul T⁻¹)
  have hest_eq : (fun ω ↦ timeAverageEst φ T (fun s ↦ X s.toNNReal ω)) =ᵐ[P]
      fun ω ↦ (∫ y, φ y ∂π) + ((Φ (X 0 ω) - Φ (X T.toNNReal ω)) / T + T⁻¹ * M ω) :=
    hae.mono fun ω hω ↦ by linarith
  have hest_int : Integrable (fun ω ↦ timeAverageEst φ T (fun s ↦ X s.toNNReal ω)) P :=
    ((integrable_const _).add hrhs_int).congr hest_eq.symm
  refine ⟨hest_int, ?_⟩
  have h1 : ∫ ω, (timeAverageEst φ T (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π) ∂P =
      ∫ ω, ((Φ (X 0 ω) - Φ (X T.toNNReal ω)) / T + T⁻¹ * M ω) ∂P :=
    integral_congr_ae hae
  rw [integral_sub hest_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_add (f := fun ω ↦ (Φ (X 0 ω) - Φ (X T.toNNReal ω)) / T) (g := fun ω ↦ T⁻¹ * M ω)
      ((hΦ0_int.sub hΦT_int).div_const T) (hM_int.const_mul T⁻¹),
    integral_const_mul, hM_zero, mul_zero, add_zero] at h1
  rw [h1, integral_div, integral_sub (f := fun ω ↦ Φ (X 0 ω)) (g := fun ω ↦ Φ (X T.toNNReal ω))
    hΦ0_int hΦT_int]

/-- **Finite-horizon $O(1/T)$ bias bound**:
`|E[φ̂_T] - ∫ φ dπ| ≤ (E|Φ(X₀)| + E|Φ(X_T)|) / T`. -/
theorem timeAverageEst_bias_le {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {φ Φ : (Fin d → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        centeringProj π φ x)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      (fun k s ω ↦ ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω))) :
    |(∫ ω, timeAverageEst φ T (fun s ↦ X s.toNNReal ω) ∂P) - ∫ y, φ y ∂π| ≤
      ((∫ ω, |Φ (X 0 ω)| ∂P) + ∫ ω, |Φ (X T.toNNReal ω)| ∂P) / T := by
  rw [(timeAverageEst_bias_eq hW_cont hT hpoisson hΦ_ito).2, abs_div, abs_of_pos hT]
  refine div_le_div_of_nonneg_right ?_ hT.le
  calc |(∫ ω, Φ (X 0 ω) ∂P) - ∫ ω, Φ (X T.toNNReal ω) ∂P|
      ≤ |∫ ω, Φ (X 0 ω) ∂P| + |∫ ω, Φ (X T.toNNReal ω) ∂P| := abs_sub _ _
    _ ≤ (∫ ω, |Φ (X 0 ω)| ∂P) + ∫ ω, |Φ (X T.toNNReal ω)| ∂P := by
        gcongr
        · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ Φ (X 0 ω))
        · simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ Φ (X T.toNNReal ω))

/-- Asymptotic `O(T⁻¹)` bias bound when `∫ |Φ(X_T)| dP ≤ M` uniformly for `T ≥ 0`. -/
theorem timeAverageEst_bias_isBigO {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {φ Φ : (Fin d → ℝ) → ℝ} {M : ℝ}
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        centeringProj π φ x)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      (fun k s ω ↦ ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω)))
    (hΦ_bd : ∀ t : ℝ≥0, ∫ ω, |Φ (X t ω)| ∂P ≤ M) :
    (fun T : ℝ ↦ (∫ ω, timeAverageEst φ T (fun s ↦ X s.toNNReal ω) ∂P) - ∫ y, φ y ∂π) =O[atTop]
      fun T : ℝ ↦ T⁻¹ := by
  refine Asymptotics.isBigO_iff.mpr ⟨2 * max M 0, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hle := timeAverageEst_bias_le hW_cont hT hpoisson hΦ_ito
  have h1 : (∫ ω, |Φ (X 0 ω)| ∂P) + ∫ ω, |Φ (X T.toNNReal ω)| ∂P ≤ 2 * max M 0 := by
    linarith [hΦ_bd 0, hΦ_bd T.toNNReal, le_max_left M 0]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  exact hle.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hT).le)

/-- Pulling out an $\mathcal{F}_s$-measurable event indicator across a Brownian Itô increment on
$(s, t]$ (`s ≤ t`), together with `BrownianIntegrable` of the rectangular indicator integrand. -/
private lemma indicator_itoIntegral_sub_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    BrownianIntegrable ℱ P (fun u ω ↦ A.indicator (fun ω' ↦ (Set.Ioc s t).indicator (H · ω') u) ω) ∧
      (A.indicator (fun ω ↦ hW.itoIntegral H t ω - hW.itoIntegral H s ω) =ᵐ[P]
        hW.itoIntegral
          (fun u ω ↦ A.indicator (fun ω' ↦ (Set.Ioc s t).indicator (H · ω') u) ω) t) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ if ω ∈ A then (t : WithTop ℝ≥0) else (s : WithTop ℝ≥0)
  have hτ : IsStoppingTime ℱ τ := fun r ↦ by
    by_cases hrs : r < s
    · have hempty : {ω | τ ω ≤ (r : WithTop ℝ≥0)} = ∅ := by
        ext ω; simp only [τ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs
        · exact not_le_of_gt (WithTop.coe_lt_coe.mpr (hrs.trans_le hst))
        · exact not_le_of_gt (WithTop.coe_lt_coe.mpr hrs)
      rw [hempty]; exact @MeasurableSet.empty _ (ℱ r)
    · have hsr : s ≤ r := le_of_not_gt hrs
      by_cases hrt : r < t
      · have hcompl : {ω | τ ω ≤ (r : WithTop ℝ≥0)} = Aᶜ := by
          ext ω; simp only [τ, Set.mem_ofPred_eq, Set.mem_compl_iff]
          by_cases hω : ω ∈ A
          · simp only [hω, ↓reduceIte, WithTop.coe_le_coe, not_true_eq_false, iff_false]
            exact hrt.not_ge
          · simp only [hω, ↓reduceIte, WithTop.coe_le_coe, not_false_eq_true, iff_true]
            exact hsr
        rw [hcompl]; exact (ℱ.mono hsr A hA).compl
      · have huniv : {ω | τ ω ≤ (r : WithTop ℝ≥0)} = Set.univ := by
          ext ω; simp only [τ, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          split_ifs
          · exact WithTop.coe_le_coe.mpr (le_of_not_gt hrt)
          · exact WithTop.coe_le_coe.mpr hsr
        rw [huniv]; exact @MeasurableSet.univ _ (ℱ r)
  have hstopτ := (hW.stoppedProcess_itoIntegral_indist hc hH hτ).ae_eq_eval t
  have hstop_s := (hW.itoIntegral_indicator_Iic_indist hc hH s).ae_eq_eval t
  let Hτ : ℝ≥0 → Ω → ℝ := fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τ ω then H u ω else 0
  let Hs : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ s then H u ω else 0
  have hHτ : BrownianIntegrable ℱ P Hτ := hH.ite_le hτ
  have hHs : BrownianIntegrable ℱ P Hs := hH.ite_le_const s
  have hsub := (hW.itoIntegral_sub_indist hc hHτ hHs).ae_eq_eval t
  have hdiff_eq : Hτ - Hs =
      fun u ω ↦ A.indicator (fun ω' ↦ (Set.Ioc s t).indicator (H · ω') u) ω := by
    ext u ω; dsimp only [Pi.sub_apply, Hτ, Hs]
    by_cases hus : u ≤ s
    · have huτ : (u : WithTop ℝ≥0) ≤ τ ω := by
        dsimp only [τ]; split_ifs
        · exact WithTop.coe_le_coe.mpr (hus.trans hst)
        · exact WithTop.coe_le_coe.mpr hus
      have hnot : u ∉ Set.Ioc s t := fun h ↦ h.1.not_ge hus
      simp only [huτ, hus, ↓reduceIte, sub_self, Set.indicator_of_notMem hnot,
        Set.indicator_zero]
    · have hsu : s < u := lt_of_not_ge hus
      by_cases hω : ω ∈ A
      · have hτ_eq : τ ω = (t : WithTop ℝ≥0) := by dsimp only [τ]; simp only [hω, ↓reduceIte]
        by_cases hut : u ≤ t
        · have huτ : (u : WithTop ℝ≥0) ≤ τ ω := hτ_eq ▸ WithTop.coe_le_coe.mpr hut
          have hmem : u ∈ Set.Ioc s t := ⟨hsu, hut⟩
          simp only [huτ, hus, ↓reduceIte, sub_zero, Set.indicator_of_mem hω,
            Set.indicator_of_mem hmem]
        · have huτ : ¬(u : WithTop ℝ≥0) ≤ τ ω := by rw [hτ_eq, WithTop.coe_le_coe]; exact hut
          have hnot : u ∉ Set.Ioc s t := fun h ↦ hut h.2
          simp only [huτ, hus, ↓reduceIte, sub_self, Set.indicator_of_mem hω,
            Set.indicator_of_notMem hnot]
      · have hτ_eq : τ ω = (s : WithTop ℝ≥0) := by dsimp only [τ]; simp only [hω, ↓reduceIte]
        have huτ : ¬(u : WithTop ℝ≥0) ≤ τ ω := by rw [hτ_eq, WithTop.coe_le_coe]; exact hus
        simp only [huτ, hus, ↓reduceIte, sub_self, Set.indicator_of_notMem hω]
  have hBI : BrownianIntegrable ℱ P
      (fun u ω ↦ A.indicator (fun ω' ↦ (Set.Ioc s t).indicator (H · ω') u) ω) := by
    rw [← hdiff_eq]; exact hHτ.sub hHs
  refine ⟨hBI, ?_⟩
  have hcongr := (hW.itoIntegral_congr_indist hc (hHτ.sub hHs) hBI.isStronglyPredictable
    (fun _ ↦ .of_forall fun p ↦ congrFun (congrFun hdiff_eq p.1) p.2)).ae_eq_eval t
  filter_upwards [hstopτ, hstop_s, hsub, hcongr] with ω h1 h2 h3 h4
  have hLHS : A.indicator (fun ω' ↦ hW.itoIntegral H t ω' - hW.itoIntegral H s ω') ω =
      stoppedProcess (hW.itoIntegral H) τ t ω - hW.itoIntegral H (min t s) ω := by
    by_cases hω : ω ∈ A
    · have hτt : (t : WithTop ℝ≥0) ≤ τ ω := by
        dsimp only [τ]; simp only [hω, ↓reduceIte, le_refl]
      rw [Set.indicator_of_mem hω, stoppedProcess_eq_of_le hτt, min_eq_right hst]
    · have hτ_eq : τ ω = (s : WithTop ℝ≥0) := by dsimp only [τ]; simp only [hω, ↓reduceIte]
      have hτs : τ ω ≤ (t : WithTop ℝ≥0) := hτ_eq ▸ WithTop.coe_le_coe.mpr hst
      rw [Set.indicator_of_notMem hω, stoppedProcess_eq_of_ge hτs, min_eq_right hst, hτ_eq]
      exact (sub_self _).symm
  rw [hLHS, h1, ← h2]
  exact h3.symm.trans h4

/-- Conditional quadratic-variation identity for a multi-Brownian Itô increment on `(s, t]`. -/
private lemma condExp_sq_sum_itoIntegral_sub
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {b : ι → ℝ≥0 → Ω → ℝ} (hb : ∀ j, BrownianIntegrable ℱ P (b j))
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ (∑ j : ι, ((hW j).itoIntegral (b j) t ω -
        (hW j).itoIntegral (b j) s ω)) ^ 2 | ℱ s] =ᵐ[P]
      P[fun ω ↦ ∑ j : ι, ∫ u in Set.Ioc s t, (b j u ω) ^ 2 ∂nnvolume | ℱ s] := by
  classical
  let D : Ω → ℝ := fun ω ↦ ∑ j : ι,
    ((hW j).itoIntegral (b j) t ω - (hW j).itoIntegral (b j) s ω)
  let Q : Ω → ℝ := fun ω ↦ ∑ j : ι, ∫ u in Set.Ioc s t, (b j u ω) ^ 2 ∂nnvolume
  have hD_mem : MemLp D 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦
      ((hW j).memLp_itoIntegral (hW_cont j) (hb j) t).sub
        ((hW j).memLp_itoIntegral (hW_cont j) (hb j) s)
  have hQ_int_j (j : ι) : Integrable (fun ω ↦ ∫ u in Set.Ioc s t, (b j u ω) ^ 2 ∂nnvolume) P := by
    have hprod_t : Integrable (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
      ((hb j).memLp_timeMeasure t).integrable_sq
    have hprod_ind : Integrable (fun p : ℝ≥0 × Ω ↦
        (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator (fun p' : ℝ≥0 × Ω ↦ (b j p'.1 p'.2) ^ 2) p)
        ((timeMeasure t).prod P) :=
      hprod_t.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    refine hprod_ind.integral_prod_right.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    have hslice : (fun u : ℝ≥0 ↦
        (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
          (fun p' : ℝ≥0 × Ω ↦ (b j p'.1 p'.2) ^ 2) (u, ω)) =
        (Set.Ioc s t).indicator (fun u ↦ (b j u ω) ^ 2) := by
      ext u; by_cases hu : u ∈ Set.Ioc s t <;> simp [hu]
    rw [hslice, timeMeasure_eq_nnvolume_restrict, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left zero_le)]
  have hQ_int : Integrable Q P := integrable_finsetSum Finset.univ fun j _ ↦ hQ_int_j j
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hD_mem.integrable_sq
    (fun A _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (ℱ.le s) hQ_int hA]
  let bA : ι → ℝ≥0 → Ω → ℝ := fun j u ω ↦
    A.indicator (fun ω' ↦ (Set.Ioc s t).indicator (b j · ω') u) ω
  have hpair := fun j : ι ↦ indicator_itoIntegral_sub_ae_eq (hW j) (hW_cont j) (hb j) hst hA
  have hbA (j : ι) : BrownianIntegrable ℱ P (bA j) := (hpair j).1
  have hD_ind : A.indicator (fun ω ↦ D ω ^ 2) =ᵐ[P]
      fun ω ↦ (∑ j : ι, (hW j).itoIntegral (bA j) t ω) ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hpair j).2] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simpa [hωA] using hω j
    · rw [Set.indicator_of_notMem hωA]
      have hzero : ∑ j : ι, (hW j).itoIntegral (bA j) t ω = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simpa [hωA] using (hω j).symm
      rw [hzero, zero_pow two_ne_zero]
  have hLHS : ∫ ω in A, D ω ^ 2 ∂P =
      ∫ p, (∑ j : ι, (bA j p.1 p.2) ^ 2) ∂((timeMeasure t).prod P) := by
    rw [← integral_indicator (ℱ.le s A hA), integral_congr_ae hD_ind,
      integral_sum_itoIntegral_sq' hW_cont hW_orth hbA t]
  rw [hLHS, integral_finsetSum Finset.univ
    (f := fun (j : ι) (p : ℝ≥0 × Ω) ↦ (bA j p.1 p.2) ^ 2)
    fun j _ ↦ ((hbA j).memLp_timeMeasure t).integrable_sq]
  rw [← integral_indicator (ℱ.le s A hA),
    show A.indicator Q = fun ω ↦ ∑ j : ι, A.indicator
      (fun ω' ↦ ∫ u in Set.Ioc s t, (b j u ω') ^ 2 ∂nnvolume) ω by
      ext ω; by_cases hω : ω ∈ A <;> simp [Q, hω],
    integral_finsetSum Finset.univ fun j _ ↦ (hQ_int_j j).indicator (ℱ.le s A hA)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_prod_symm (fun p : ℝ≥0 × Ω ↦ (bA j p.1 p.2) ^ 2)
    ((hbA j).memLp_timeMeasure t).integrable_sq]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA]
    have hslice : (fun u : ℝ≥0 ↦ (bA j u ω) ^ 2) =
        (Set.Ioc s t).indicator (fun u ↦ (b j u ω) ^ 2) := by
      ext u; dsimp only [bA]
      rw [Set.indicator_of_mem hωA]
      by_cases hu : u ∈ Set.Ioc s t
      · simp only [Set.indicator_of_mem hu]
      · simp only [Set.indicator_of_notMem hu, zero_pow two_ne_zero]
    rw [hslice, timeMeasure_eq_nnvolume_restrict, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left zero_le)]
  · rw [Set.indicator_of_notMem hωA]
    have hzero : ∀ u : ℝ≥0, (bA j u ω) ^ 2 = 0 := fun u ↦ by
      dsimp only [bA]; rw [Set.indicator_of_notMem hωA, zero_pow two_ne_zero]
    simp only [hzero, integral_zero]

/-- **Continuous-time pathwise almost-sure ergodicity (integer horizons)**: if `Φ` solves the
Poisson equation `-L₀ Φ = Π_π φ`, `Φ(X_s)` is a multi-Brownian Itô process whose boundary term
`(Φ(X₀) - Φ(X_n)) / n → 0` a.s., and the unit-interval conditional quadratic variation of the
martingale term is almost surely bounded across `k : ℕ`, then `φ̂_n → ∫ φ dπ` almost surely. -/
theorem ae_tendsto_timeAverageEst_of_poisson {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {φ Φ : (Fin d → ℝ) → ℝ}
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        centeringProj π φ x)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      (fun k s ω ↦ ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω)))
    (hbdry : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) / (n : ℝ)) atTop (𝓝 0))
    (hquad_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ,
      P[fun ω' ↦ ∑ j : Fin m, ∫ u in Set.Ioc (k : ℝ≥0) ((k : ℝ≥0) + 1),
          (∑ i : Fin d, σ (X u ω') i j * coordPartial i Φ (X u ω')) ^ 2 ∂nnvolume |
        ℱ (k : ℝ≥0)] ω ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω))
      atTop (𝓝 (∫ y, φ y ∂π)) := by
  let g : Fin m → ℝ≥0 → Ω → ℝ := fun j s ω ↦
    ∑ i : Fin d, σ (X s ω) i j * coordPartial i Φ (X s ω)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ j : Fin m, (hW j).itoIntegral (g j) t ω
  let ℱ_nat : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (k : ℝ≥0), fun _ _ h ↦ ℱ.mono (Nat.cast_le.mpr h), fun k ↦ ℱ.le (k : ℝ≥0)⟩
  let e : ℕ → Ω → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => M ((k : ℝ≥0) + 1) ω - M (k : ℝ≥0) ω
  have hM_mart : Martingale M ℱ P := by
    refine ⟨fun t ↦ Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((hW j).martingale_itoIntegral (hW_cont j)
        (hΦ_ito.brownianIntegrable_diff j)).stronglyAdapted t,
      fun s t hst ↦ ?_⟩
    rw [show M t = ∑ j : Fin m, (hW j).itoIntegral (g j) t by ext ω; simp [M]]
    filter_upwards [condExp_finsetSum (m := ℱ s) (s := Finset.univ) fun j _ ↦
        ((hW j).memLp_itoIntegral (hW_cont j) (hΦ_ito.brownianIntegrable_diff j) t).integrable
          one_le_two,
      ae_all_iff.mpr fun j : Fin m ↦
        ((hW j).martingale_itoIntegral (hW_cont j)
          (hΦ_ito.brownianIntegrable_diff j)).condExp_ae_eq hst] with ω h1 h2
    rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have he_meas (k : ℕ) : StronglyMeasurable[ℱ_nat (k + 1)] (e (k + 1)) := by
    change StronglyMeasurable[ℱ ((k + 1 : ℕ) : ℝ≥0)] (fun ω ↦ M ((k : ℝ≥0) + 1) ω - M (k : ℝ≥0) ω)
    rw [Nat.cast_succ]
    exact (hM_mart.stronglyAdapted _).sub
      ((hM_mart.stronglyAdapted (k : ℝ≥0)).mono (ℱ.mono le_self_add))
  have he_L2 (k : ℕ) : MemLp (e (k + 1)) 2 P :=
    (memLp_finsetSum Finset.univ fun j _ ↦
      (hW j).memLp_itoIntegral (hW_cont j) (hΦ_ito.brownianIntegrable_diff j) _).sub
      (memLp_finsetSum Finset.univ fun j _ ↦
        (hW j).memLp_itoIntegral (hW_cont j) (hΦ_ito.brownianIntegrable_diff j) _)
  have hM_int (t : ℝ≥0) : Integrable (M t) P :=
    integrable_finsetSum Finset.univ fun j _ ↦
      ((hW j).memLp_itoIntegral (hW_cont j) (hΦ_ito.brownianIntegrable_diff j) t).integrable
        one_le_two
  have he_cond (k : ℕ) : P[e (k + 1) | ℱ_nat k] =ᵐ[P] 0 := by
    change P[M ((k : ℝ≥0) + 1) - M (k : ℝ≥0) | ℱ (k : ℝ≥0)] =ᵐ[P] 0
    filter_upwards [condExp_sub (hM_int ((k : ℝ≥0) + 1)) (hM_int (k : ℝ≥0)) (ℱ (k : ℝ≥0)),
      hM_mart.condExp_ae_eq (le_self_add : (k : ℝ≥0) ≤ (k : ℝ≥0) + 1)] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le _) (hM_mart.stronglyAdapted _) (hM_int _)] at h1
    change P[M ((k : ℝ≥0) + 1) - M (k : ℝ≥0) | ℱ (k : ℝ≥0)] ω = 0
    rw [h1, Pi.sub_apply, h2, sub_self]
  have he_sq_ae (k : ℕ) : P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ_nat k] =ᵐ[P]
      P[fun ω' ↦ ∑ j : Fin m, ∫ u in Set.Ioc (k : ℝ≥0) ((k : ℝ≥0) + 1),
        (g j u ω') ^ 2 ∂nnvolume | ℱ (k : ℝ≥0)] := by
    have he_eq : (fun ω' ↦ (e (k + 1) ω') ^ 2) = fun ω' ↦
        (∑ j : Fin m, ((hW j).itoIntegral (g j) ((k : ℝ≥0) + 1) ω' -
          (hW j).itoIntegral (g j) (k : ℝ≥0) ω')) ^ 2 := by
      ext ω'; dsimp only [e, M]; rw [Finset.sum_sub_distrib]
    rw [he_eq]
    exact condExp_sq_sum_itoIntegral_sub hW_cont hW_orth hΦ_ito.brownianIntegrable_diff le_self_add
  have he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ_nat k] ω ≤ C := by
    filter_upwards [hquad_bdd, ae_all_iff.mpr he_sq_ae] with ω ⟨C, hC⟩ heq
    exact ⟨C, fun k ↦ (heq k).le.trans (hC k)⟩
  have hslln := ae_tendsto_inv_mul_sum_Icc_mul_zero (ℱ := ℱ_nat) (P := P) (e := e)
    he_meas he_L2 he_cond he_bdd (Z := fun _ _ ↦ (1 : ℝ))
    (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ ↦ ⟨1, fun _ ↦ by norm_num⟩)
  have hM0 : M 0 =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr fun j : Fin m ↦
      (hW j).itoIntegral_zero_ae_eq (hW_cont j) (hΦ_ito.brownianIntegrable_diff j)] with ω hω
    exact Finset.sum_eq_zero fun j _ ↦ hω j
  have hae_n : ∀ n : ℕ, 0 < n → ∀ᵐ ω ∂P,
      timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π =
        (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) / (n : ℝ) + (n : ℝ)⁻¹ * M (n : ℝ≥0) ω := fun n hn ↦ by
    filter_upwards [timeAverageEst_ito_poisson_ae_eq (Nat.cast_pos.mpr hn) hpoisson hΦ_ito]
      with ω hω
    simpa [Real.toNNReal_natCast, M, g] using hω
  have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n →
      timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π =
        (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) / (n : ℝ) + (n : ℝ)⁻¹ * M (n : ℝ≥0) ω := by
    rw [ae_all_iff]; intro n
    by_cases hn : 0 < n
    · exact (hae_n n hn).mono fun _ hω _ ↦ hω
    · exact .of_forall fun _ h ↦ (hn h).elim
  filter_upwards [hbdry, hslln, hM0, hae_all] with ω hbd hs h0 hall
  have hsum_eq (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) * e i ω = M (n : ℝ≥0) ω := by
    simp only [one_mul]
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
      change M (k : ℝ≥0) ω + (M ((k : ℝ≥0) + 1) ω - M (k : ℝ≥0) ω) = M ((k + 1 : ℕ) : ℝ≥0) ω
      rw [Nat.cast_succ]; ring
  have hM_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * M (n : ℝ≥0) ω) atTop (𝓝 0) :=
    hs.congr fun n ↦ by rw [hsum_eq n]
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) / (n : ℝ) + (n : ℝ)⁻¹ * M (n : ℝ≥0) ω) atTop (𝓝 0) := by
    simpa only [add_zero] using hbd.add hM_lim
  have hsub_lim : Tendsto (fun n : ℕ ↦
      timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π) atTop (𝓝 0) := by
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hall n hn).symm
  simpa only [sub_add_cancel, zero_add] using hsub_lim.add_const (∫ y, φ y ∂π)

/-- **Continuous-time pathwise almost-sure ergodicity (real horizons `T → +∞`)**: upgrading
`ae_tendsto_timeAverageEst_of_poisson` from integer horizons `n : ℕ` to arbitrary real `T → +∞`
when `|φ| ≤ M_φ`. -/
theorem ae_tendsto_timeAverageEst_real_of_poisson {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {φ Φ : (Fin d → ℝ) → ℝ} {Mφ : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_int : ∀ T : ℝ, 0 ≤ T → ∀ᵐ ω ∂P,
      IntervalIntegrable (fun s : ℝ ↦ φ (X s.toNNReal ω)) volume 0 T)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        centeringProj π φ x)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      (fun k s ω ↦ ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω)))
    (hbdry : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) / (n : ℝ)) atTop (𝓝 0))
    (hquad_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ,
      P[fun ω' ↦ ∑ j : Fin m, ∫ u in Set.Ioc (k : ℝ≥0) ((k : ℝ≥0) + 1),
          (∑ i : Fin d, σ (X u ω') i j * coordPartial i Φ (X u ω')) ^ 2 ∂nnvolume |
        ℱ (k : ℝ≥0)] ω ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ timeAverageEst φ T (fun s ↦ X s.toNNReal ω))
      atTop (𝓝 (∫ y, φ y ∂π)) := by
  have hMφ : 0 ≤ Mφ := (abs_nonneg (φ 0)).trans (hφ_bdd 0)
  have hint_nat : ∀ᵐ ω ∂P, ∀ n : ℕ,
      IntervalIntegrable (fun s : ℝ ↦ φ (X s.toNNReal ω)) volume 0 (n : ℝ) :=
    ae_all_iff.mpr fun n ↦ hφ_int (n : ℝ) (Nat.cast_nonneg n)
  filter_upwards [ae_tendsto_timeAverageEst_of_poisson hW_cont hW_orth hpoisson hΦ_ito hbdry
      hquad_bdd, hint_nat] with ω hnat hii
  let μ : ℝ := ∫ y, φ y ∂π
  have hfloor_lim : Tendsto (fun T : ℝ ↦
      timeAverageEst φ (⌊T⌋₊ : ℝ) (fun s ↦ X s.toNNReal ω)) atTop (𝓝 μ) :=
    hnat.comp tendsto_nat_floor_atTop
  have hratio : Tendsto (fun T : ℝ ↦ (⌊T⌋₊ : ℝ) / T) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (?_ : ∀ᶠ T : ℝ in atTop,
        ‖(⌊T⌋₊ : ℝ) / T - 1‖ ≤ 1 / T) (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, show (⌊T⌋₊ : ℝ) / T - 1 = ((⌊T⌋₊ : ℝ) - T) / T by field_simp [hT.ne'],
      abs_div, abs_of_pos hT]
    refine div_le_div_of_nonneg_right ?_ hT.le
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hT.le))]
    linarith [Nat.lt_floor_add_one T]
  have hmain : Tendsto (fun T : ℝ ↦ ((⌊T⌋₊ : ℝ) / T) *
      timeAverageEst φ (⌊T⌋₊ : ℝ) (fun s ↦ X s.toNNReal ω)) atTop (𝓝 μ) := by
    simpa only [one_mul] using hratio.mul hfloor_lim
  have hrem_lim : Tendsto (fun T : ℝ ↦
      timeAverageEst φ T (fun s ↦ X s.toNNReal ω) -
        ((⌊T⌋₊ : ℝ) / T) * timeAverageEst φ (⌊T⌋₊ : ℝ) (fun s ↦ X s.toNNReal ω))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ ↦ Mφ / T) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := zero_lt_one.trans_le hT
    have hfl_pos : (0 : ℝ) < (⌊T⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hT)
    have hfl_le : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT_pos.le
    have hfl_lt : T < (⌊T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one T
    have h2 : IntervalIntegrable (fun s : ℝ ↦ φ (X s.toNNReal ω)) volume (⌊T⌋₊ : ℝ) T :=
      (hii (⌊T⌋₊ + 1)).mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by positivity)]; exact ⟨Nat.cast_nonneg _, by push_cast; linarith⟩)
        (by rw [Set.uIcc_of_le (by positivity)]; exact ⟨hT_pos.le, by push_cast; exact hfl_lt.le⟩))
    have hsplit : (∫ s in (0 : ℝ)..T, φ (X s.toNNReal ω)) =
        (∫ s in (0 : ℝ)..(⌊T⌋₊ : ℝ), φ (X s.toNNReal ω)) +
          ∫ s in (⌊T⌋₊ : ℝ)..T, φ (X s.toNNReal ω) :=
      (intervalIntegral.integral_add_adjacent_intervals (hii ⌊T⌋₊) h2).symm
    have hdiff : timeAverageEst φ T (fun s ↦ X s.toNNReal ω) -
        ((⌊T⌋₊ : ℝ) / T) * timeAverageEst φ (⌊T⌋₊ : ℝ) (fun s ↦ X s.toNNReal ω) =
        T⁻¹ * ∫ s in (⌊T⌋₊ : ℝ)..T, φ (X s.toNNReal ω) := by
      rw [timeAverageEst_apply, timeAverageEst_apply, hsplit]
      field_simp [hT_pos.ne', hfl_pos.ne']
      ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT_pos), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hT_pos).le
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ ↦ φ (X s.toNNReal ω)) (a := (⌊T⌋₊ : ℝ)) (b := T) (C := Mφ) fun s _ ↦ by
      rw [Real.norm_eq_abs]; exact hφ_bdd (X s.toNNReal ω)
    rw [Real.norm_eq_abs] at hbd
    calc |∫ s in (⌊T⌋₊ : ℝ)..T, φ (X s.toNNReal ω)|
        ≤ Mφ * |T - (⌊T⌋₊ : ℝ)| := hbd
      _ ≤ Mφ * 1 :=
          mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hfl_le)]; linarith) hMφ
      _ = Mφ := mul_one _
  simpa only [zero_add, sub_add_cancel] using hrem_lim.add hmain

/-- Continuous-time asymptotic variance
$v_\varphi = \int \nabla \Phi^\top \sigma\sigma^\top \nabla \Phi\,\mathrm{d}\pi$. -/
noncomputable def continuousAsymptoticVar {d m : ℕ} (π : Measure (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (Φ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2 ∂π

/-- Function-level definitional equation for `continuousAsymptoticVar`. -/
theorem continuousAsymptoticVar_def {d m : ℕ} (π : Measure (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (Φ : (Fin d → ℝ) → ℝ) :
    continuousAsymptoticVar π σ Φ =
      ∫ x, ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2 ∂π := by
  rfl

/-- Pointwise evaluation of `continuousAsymptoticVar`. -/
@[simp, grind =]
theorem continuousAsymptoticVar_apply {d m : ℕ} (π : Measure (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (Φ : (Fin d → ℝ) → ℝ) :
    continuousAsymptoticVar π σ Φ =
      ∫ x, ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2 ∂π := by
  rfl

/-- Nonnegativity of `continuousAsymptoticVar`. -/
theorem continuousAsymptoticVar_nonneg {d m : ℕ} (π : Measure (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (Φ : (Fin d → ℝ) → ℝ) :
    0 ≤ continuousAsymptoticVar π σ Φ :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Diffusion-to-Poisson equivalence**:
`v_φ = 2 ∫ Φ (-L₀ Φ) dπ` whenever `∫ L₀(Φ²) dπ = 0`. -/
theorem continuousAsymptoticVar_eq_two_mul_integral_neg_generator {d m : ℕ}
    {π : Measure (Fin d → ℝ)} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {Φ : (Fin d → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ)
    (hinv_sq : ∫ x, multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) (Φ ^ 2) x ∂π = 0)
    (hint1 : Integrable (fun x ↦ Φ x *
      (-multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x)) π)
    (hint2 : Integrable (fun x ↦
      ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2) π) :
    continuousAsymptoticVar π σ Φ =
      2 * ∫ x, Φ x * (-multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x) ∂π := by
  let L := multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ)
  have hcdc : ∀ x, bilinearCarreDuChamp L Φ Φ x =
      (1 / 2 : ℝ) * ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2 := fun x ↦ by
    rw [bilinearCarreDuChamp_multivariateDiffusionGenerator_self b (fun y ↦ σ y * (σ y)ᵀ) hΦ x]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : ∀ i j : Fin d, (∑ k : Fin m, σ x i k * σ x j k) *
        coordPartial i Φ x * coordPartial j Φ x =
        ∑ k : Fin m, (σ x i k * coordPartial i Φ x) * (σ x j k * coordPartial j Φ x) := by
      intro i j; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc ∑ i : Fin d, ∑ j : Fin d,
          (∑ k : Fin m, σ x i k * σ x j k) * coordPartial i Φ x * coordPartial j Φ x
        = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin m,
            (σ x i k * coordPartial i Φ x) * (σ x j k * coordPartial j Φ x) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j
      _ = ∑ i : Fin d, ∑ k : Fin m, ∑ j : Fin d,
            (σ x i k * coordPartial i Φ x) * (σ x j k * coordPartial j Φ x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d,
            (σ x i k * coordPartial i Φ x) * (σ x j k * coordPartial j Φ x) := Finset.sum_comm
      _ = ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul_sum, sq]
  have hfun : (fun x ↦ L (Φ ^ 2) x) =
      fun x ↦ -2 * (Φ x * (-L Φ x)) +
        ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2 := by
    ext x
    have h1 := bilinearCarreDuChamp_self_eq L Φ x
    have h2 := hcdc x
    dsimp only [L] at h1 h2 ⊢
    linarith
  rw [show (fun x ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) (Φ ^ 2) x) =
      fun x ↦ L (Φ ^ 2) x from rfl, hfun,
    integral_add (hint1.const_mul (-2)) hint2, integral_const_mul] at hinv_sq
  rw [continuousAsymptoticVar_apply]
  linarith

/-- **Overdamped Langevin asymptotic variance equivalence**:
$\int_{\mathbb{R}^d} (2\beta^{-1}|\nabla\Phi|^2)\,\mathrm{d}\nu =
2\int_{\mathbb{R}^d} \Phi(-\mathcal{L}_0\Phi)\,\mathrm{d}\nu$. -/
theorem overdamped_asymptoticVar_eq_two_mul_dirichlet {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {V Φ : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V) (hΦ : ContDiff ℝ 2 Φ)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    (hdΦ_Φ : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i Φ q * Φ q)
      (canonicalPositionMeasure β V volume))
    (hdΦ_dΦ : ∀ i : Fin d, Integrable (fun q ↦ coordPartial i Φ q * coordPartial i Φ q)
      (canonicalPositionMeasure β V volume))
    (hpos : ∀ i : Fin d, Integrable (fun q ↦ posGibbsAdjoint β V i (coordPartial i Φ) q * Φ q)
      (canonicalPositionMeasure β V volume)) :
    ∫ q, (2 * β⁻¹) * ∑ i : Fin d, (coordPartial i Φ q) ^ 2
        ∂(canonicalPositionMeasure β V volume) =
      2 * ∫ q, Φ q * (-overdampedGenerator β V Φ q)
        ∂(canonicalPositionMeasure β V volume) := by
  have h := integral_overdampedGenerator_mul_eq hβ.ne' hV hΦ (hΦ.differentiable (by norm_num))
    hZ_int hdΦ_Φ hdΦ_dΦ hpos
  have hL : (fun q ↦ Φ q * (-overdampedGenerator β V Φ q)) =
      fun q ↦ -(overdampedGenerator β V Φ q * Φ q) := funext fun q ↦ by ring
  rw [hL, integral_neg, h, integral_const_mul]
  simp_rw [sq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hdΦ_dΦ i]
  ring

/-- **Underdamped Langevin asymptotic variance equivalence**:
$\int_{\mathbb{R}^{2d}} \frac{2\gamma}{\beta}|\nabla_p\Phi|^2\,\mathrm{d}\mu =
2\int_{\mathbb{R}^{2d}} \Phi(-\mathcal{L}_0\Phi)\,\mathrm{d}\mu$. -/
theorem underdamped_asymptoticVar_eq_two_mul_dirichlet {d : ℕ} {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ} (hV : Differentiable ℝ V)
    (hZ_int : Integrable (canonicalPositionDensity β V) volume)
    {Φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (h_p_Φ2 : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * (Φ x * Φ x))
      (canonicalPhaseMeasure β m V volume))
    (h_dV_Φ2 : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * (Φ x * Φ x))
      (canonicalPhaseMeasure β m V volume))
    (h_pdV_Φ2 : ∀ i : Fin d, Integrable
      (fun x ↦ (x.2 i / m i) * coordPartial i V x.1 * (Φ x * Φ x))
      (canonicalPhaseMeasure β m V volume))
    (h_pQ : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * phasePartialQ i Φ x.1 x.2 * Φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_pP : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * phasePartialP i Φ x.1 x.2 *
      Φ x) (canonicalPhaseMeasure β m V volume))
    (h_QΦ : ∀ i : Fin d, Integrable (fun x ↦ (x.2 i / m i) * Φ x * phasePartialQ i Φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_PΦ : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i V x.1 * Φ x *
      phasePartialP i Φ x.1 x.2) (canonicalPhaseMeasure β m V volume))
    (h_dP : ∀ i : Fin d, Integrable (fun x ↦ phasePartialP i Φ x.1 x.2 * Φ x)
      (canonicalPhaseMeasure β m V volume))
    (h_dP2 : ∀ i : Fin d, Integrable (fun x ↦ phasePartialP i Φ x.1 x.2 * phasePartialP i Φ x.1 x.2)
      (canonicalPhaseMeasure β m V volume))
    (h_mom : ∀ i : Fin d, Integrable
      (fun x ↦ phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i Φ y.1 y.2) x.1 x.2 * Φ x)
      (canonicalPhaseMeasure β m V volume)) :
    ∫ x, (2 * γ / β) * ∑ i : Fin d, (phasePartialP i Φ x.1 x.2) ^ 2
        ∂(canonicalPhaseMeasure β m V volume) =
      2 * ∫ x, Φ x * (-underdampedGenerator β γ m V Φ x)
        ∂(canonicalPhaseMeasure β m V volume) := by
  let μ := canonicalPhaseMeasure β m V volume
  have hham0 : ∫ x, hamiltonianGenerator m V Φ x * Φ x ∂μ = 0 := by
    have hanti := integral_hamiltonianGenerator_mul_eq_neg hβ hm hV hZ_int
      (hΦ.differentiable (by norm_num)) (hΦ.differentiable (by norm_num))
      h_p_Φ2 h_dV_Φ2 h_pdV_Φ2 h_pQ h_pP h_QΦ h_PΦ
    have hcomm : (fun x ↦ Φ x * hamiltonianGenerator m V Φ x) =
        fun x ↦ hamiltonianGenerator m V Φ x * Φ x := funext fun x ↦ mul_comm _ _
    rw [hcomm] at hanti
    linarith
  have hou := integral_ouMomentumGenerator_mul_eq hβ hm hZ_int hΦ (hΦ.differentiable (by norm_num))
    h_dP h_dP2 h_mom
  have hham_int : Integrable (fun x ↦ hamiltonianGenerator m V Φ x * Φ x) μ := by
    have heq : (fun x ↦ hamiltonianGenerator m V Φ x * Φ x) = fun x ↦
        (∑ i : Fin d, (x.2 i / m i) * phasePartialQ i Φ x.1 x.2 * Φ x) -
          ∑ i : Fin d, coordPartial i V x.1 * phasePartialP i Φ x.1 x.2 * Φ x := by
      ext ⟨q, p⟩; rw [hamiltonianGenerator_apply, sub_mul, Finset.sum_mul, Finset.sum_mul]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h_pQ i).sub
      (integrable_finsetSum Finset.univ fun i _ ↦ h_pP i)
  have hou_int : Integrable (fun x ↦ ouMomentumGenerator β m Φ x * Φ x) μ := by
    have heq : (fun x ↦ ouMomentumGenerator β m Φ x * Φ x) = fun x ↦ -β⁻¹ * ∑ i : Fin d,
        phaseMomGibbsAdjoint β m i (fun y ↦ phasePartialP i Φ y.1 y.2) x.1 x.2 * Φ x := by
      ext ⟨q, p⟩; rw [ouMomentumGenerator_eq_neg_weighted_adjoint hβ.ne', mul_assoc, Finset.sum_mul,
        Finset.mul_sum]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ h_mom i).const_mul (-β⁻¹)
  have hsum : ∫ x, Φ x * (-underdampedGenerator β γ m V Φ x) ∂μ =
      -(∫ x, hamiltonianGenerator m V Φ x * Φ x ∂μ +
        γ * ∫ x, ouMomentumGenerator β m Φ x * Φ x ∂μ) := by
    have hrew : (fun x ↦ Φ x * (-underdampedGenerator β γ m V Φ x)) =
        fun x ↦ -(hamiltonianGenerator m V Φ x * Φ x +
          γ * (ouMomentumGenerator β m Φ x * Φ x)) := by
      ext x; rw [underdampedGenerator_apply]; ring
    rw [hrew, integral_neg, integral_add hham_int (hou_int.const_mul γ), integral_const_mul]
  rw [hsum, hham0, hou, integral_const_mul]
  simp_rw [sq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ h_dP2 i]
  ring

/-- **Resolvent and time-integrated autocorrelation identities for `continuousAsymptoticVar`**:
when `Φ` matches `(-L₀⁻¹)(Π φ)` on `L²₀(π)`,
`2 ∫ Φ (Π φ) dπ = 2 ⟪φ_Lp, -L₀⁻¹(Π φ)⟫ = 2 ∫₀^∞ ⟪Π φ, e^{t L₀}(Π φ)⟫ dt`. -/
theorem integral_poisson_eq_resolvent_and_autocorr {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsProbabilityMeasure π]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (MeasureTheory.zeroMeanL2 π))
    {C κ : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    {φ Φ : E → ℝ} (hφ_mem : MemLp φ 2 π)
    (hΦ_ae : Φ =ᵐ[π]
      ((-generatorInverse T₀ hκ hb
          ((MeasureTheory.zeroMeanL2 π).orthogonalProjectionOnto (hφ_mem.toLp φ)) :
        MeasureTheory.zeroMeanL2 π) : Lp ℝ 2 π)) :
    let φ_lp := hφ_mem.toLp φ
    let πφ_lp := (MeasureTheory.zeroMeanL2 π).orthogonalProjectionOnto φ_lp
    (2 * ∫ x, Φ x * centeringProj π φ x ∂π =
        2 * ⟪φ_lp, ((-generatorInverse T₀ hκ hb πφ_lp : MeasureTheory.zeroMeanL2 π) :
          Lp ℝ 2 π)⟫_ℝ) ∧
      (2 * ∫ x, Φ x * centeringProj π φ x ∂π =
        2 * ∫ t in Set.Ioi (0 : ℝ),
          ⟪(πφ_lp : Lp ℝ 2 π), ((T₀.realOperator t πφ_lp : MeasureTheory.zeroMeanL2 π) :
            Lp ℝ 2 π)⟫_ℝ) := by
  intro φ_lp πφ_lp
  let oneLp : Lp ℝ 2 π :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top π Set.univ) (1 : ℝ)
  have hmean : ∫ x, (φ_lp : E → ℝ) x ∂π = ∫ x, φ x ∂π :=
    integral_congr_ae hφ_mem.coeFn_toLp
  have hcoe : ((πφ_lp : MeasureTheory.zeroMeanL2 π) : Lp ℝ 2 π) =
      φ_lp - (∫ x, (φ_lp : E → ℝ) x ∂π) • oneLp := by
    change (((MeasureTheory.zeroMeanL2 π).orthogonalProjectionOnto φ_lp :
      MeasureTheory.zeroMeanL2 π) : Lp ℝ 2 π) = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      MeasureTheory.starProjection_zeroMeanL2_apply π φ_lp]
  have hπφ_ae : ((πφ_lp : MeasureTheory.zeroMeanL2 π) : Lp ℝ 2 π) =ᵐ[π] centeringProj π φ := by
    have h1 : (oneLp : E → ℝ) =ᵐ[π] Set.indicator Set.univ (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_sub φ_lp ((∫ x, (φ_lp : E → ℝ) x ∂π) • oneLp),
      Lp.coeFn_smul (∫ x, (φ_lp : E → ℝ) x ∂π) oneLp, hφ_mem.coeFn_toLp, h1] with x hx hsm hφx h1x
    have hx' : ((((πφ_lp : MeasureTheory.zeroMeanL2 π) : Lp ℝ 2 π) : E → ℝ) x) =
        (φ_lp : E → ℝ) x - (((∫ x, (φ_lp : E → ℝ) x ∂π) • oneLp : Lp ℝ 2 π) : E → ℝ) x := by
      simpa [hcoe] using hx
    rw [hx', hsm, hφx, Pi.smul_apply, smul_eq_mul, h1x, Set.indicator_univ, mul_one, hmean,
      centeringProj_apply]
  let sol : MeasureTheory.zeroMeanL2 π := -generatorInverse T₀ hκ hb πφ_lp
  have hsol_int0 : ∫ x, ((sol : MeasureTheory.zeroMeanL2 π) : Lp ℝ 2 π) x ∂π = 0 :=
    MeasureTheory.mem_zeroMeanL2_iff.mp sol.property
  have hinner_sol :
      ⟪(πφ_lp : Lp ℝ 2 π), (sol : Lp ℝ 2 π)⟫_ℝ = ⟪φ_lp, (sol : Lp ℝ 2 π)⟫_ℝ := by
    rw [hcoe, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    have hone_sol : ⟪oneLp, (sol : Lp ℝ 2 π)⟫_ℝ = 0 := by
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
      simpa using hsol_int0
    rw [hone_sol, mul_zero, sub_zero]
  have hL2_eq : ∫ x, Φ x * centeringProj π φ x ∂π = ⟪φ_lp, (sol : Lp ℝ 2 π)⟫_ℝ := by
    rw [← hinner_sol, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ_ae, hπφ_ae] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
  refine ⟨by rw [hL2_eq], ?_⟩
  rw [hL2_eq, ← hinner_sol]
  congr 1
  have h0 : -κ < (0 : ℝ) := neg_lt_zero.mpr hκ
  have hsol_int_eq : sol = ∫ t in Set.Ioi (0 : ℝ), T₀.realOperator t πφ_lp := by
    dsimp only [sol]
    rw [generatorInverse_apply_eq_neg_integral, neg_neg]
  have hint_vec : IntegrableOn (fun t : ℝ ↦ T₀.realOperator t πφ_lp) (Set.Ioi 0) :=
    (T₀.integrableOn_resolvent_integrand hb 0 h0 πφ_lp).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  let clm : MeasureTheory.zeroMeanL2 π →L[ℝ] ℝ :=
    (innerSL ℝ (πφ_lp : Lp ℝ 2 π)).comp (MeasureTheory.zeroMeanL2 π).subtypeL
  have hcomm : ∫ t in Set.Ioi (0 : ℝ), clm (T₀.realOperator t πφ_lp) =
      clm (∫ t in Set.Ioi (0 : ℝ), T₀.realOperator t πφ_lp) :=
    clm.integral_comp_comm hint_vec.integrable
  rw [hsol_int_eq]
  exact hcomm.symm

/-- **Asymptotic variance scaling limit**: under stationarity `∀ s, HasLaw (X s) π P` and the
Poisson equation `-L₀ Φ = Π_π φ`, `lim_{T → ∞} T * Var(φ̂_T) = v_φ`. -/
theorem tendsto_mul_variance_timeAverageEst {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {φ Φ : (Fin d → ℝ) → ℝ}
    (hX_stat : ∀ s : ℝ≥0, HasLaw (X s) π P)
    (hΦ_mem : MemLp Φ 2 π)
    (hσΦ_meas : AEStronglyMeasurable
      (fun x ↦ ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i Φ x) ^ 2) π)
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        centeringProj π φ x)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      (fun k s ω ↦ ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω))) :
    Tendsto (fun T : ℝ ↦
        T * variance (fun ω ↦ timeAverageEst φ T (fun s ↦ X s.toNNReal ω)) P)
      atTop (𝓝 (continuousAsymptoticVar π σ Φ)) := by
  let g : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦
    ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω)
  let M (T : ℝ) (ω : Ω) : ℝ := ∑ k : Fin m, (hW k).itoIntegral (g k) T.toNNReal ω
  let B (T : ℝ) (ω : Ω) : ℝ := Φ (X 0 ω) - Φ (X T.toNNReal ω)
  let vφ : ℝ := continuousAsymptoticVar π σ Φ
  have hvφ_nn : 0 ≤ vφ := continuousAsymptoticVar_nonneg π σ Φ
  have hM_mem (T : ℝ) : MemLp (M T) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k) T.toNNReal
  have hM_sq (T : ℝ) (hT : 0 ≤ T) : ∫ ω, M T ω ^ 2 ∂P = T * vφ := by
    rw [integral_sum_itoIntegral_sq' hW_cont hW_orth hΦ_ito.brownianIntegrable_diff T.toNNReal]
    have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ k : Fin m, (g k p.1 p.2) ^ 2)
        ((timeMeasure T.toNNReal).prod P) :=
      integrable_finsetSum Finset.univ fun k _ ↦
        ((hΦ_ito.brownianIntegrable_diff k).memLp_timeMeasure T.toNNReal).integrable_sq
    rw [integral_prod _ hprod_int]
    have hslice (s : ℝ≥0) :
        ∫ ω, ∑ k : Fin m, (g k s ω) ^ 2 ∂P = vφ := by
      have hcomp := (integral_map (hX_stat s).aemeasurable
        (by rw [(hX_stat s).map_eq]; exact hσΦ_meas)).symm
      rw [(hX_stat s).map_eq] at hcomp
      simpa only [vφ, continuousAsymptoticVar_apply, g, Function.comp_def] using hcomp
    simp_rw [hslice]
    rw [integral_const, timeMeasure_eq_nnvolume_restrict, Measure.real_def,
      Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
      Real.coe_toNNReal T hT, smul_eq_mul]
  let B₀ (T : ℝ) (ω : Ω) : ℝ := B T ω - ∫ ω', B T ω' ∂P
  have hB_mem (T : ℝ) : MemLp (B T) 2 P := (hΦ_ito.memLp_X 0).sub (hΦ_ito.memLp_X T.toNNReal)
  have hB₀_mem (T : ℝ) : MemLp (B₀ T) 2 P := (hB_mem T).sub (memLp_const _)
  have hB₀_L2 (T : ℝ) : ∫ ω, B₀ T ω ^ 2 ∂P ≤ 4 * ∫ x, Φ x ^ 2 ∂π := by
    have hvarB : ∫ ω, B₀ T ω ^ 2 ∂P = variance (B T) P :=
      (variance_eq_integral (hB_mem T).aemeasurable).symm
    have hle_B2 : variance (B T) P ≤ ∫ ω, B T ω ^ 2 ∂P := by
      rw [variance_eq_sub (hB_mem T)]
      dsimp only [Pi.pow_apply]
      linarith [sq_nonneg (∫ ω, B T ω ∂P)]
    have hX_sq (s : ℝ≥0) : ∫ ω, Φ (X s ω) ^ 2 ∂P = ∫ x, Φ x ^ 2 ∂π := by
      have hsq_meas : AEStronglyMeasurable (fun x ↦ Φ x ^ 2) π :=
        hΦ_mem.aestronglyMeasurable.pow 2
      have hcomp := (integral_map (hX_stat s).aemeasurable
        (by rw [(hX_stat s).map_eq]; exact hsq_meas)).symm
      rwa [(hX_stat s).map_eq] at hcomp
    have h2 : ∫ ω, B T ω ^ 2 ∂P ≤
        2 * (∫ ω, Φ (X 0 ω) ^ 2 ∂P) + 2 * ∫ ω, Φ (X T.toNNReal ω) ^ 2 ∂P := by
      have h1 : Integrable (fun ω ↦ 2 * Φ (X 0 ω) ^ 2 + 2 * Φ (X T.toNNReal ω) ^ 2) P :=
        ((hΦ_ito.memLp_X 0).integrable_sq.const_mul 2).add
          ((hΦ_ito.memLp_X T.toNNReal).integrable_sq.const_mul 2)
      calc ∫ ω, B T ω ^ 2 ∂P
          ≤ ∫ ω, (2 * Φ (X 0 ω) ^ 2 + 2 * Φ (X T.toNNReal ω) ^ 2) ∂P :=
            integral_mono (hB_mem T).integrable_sq h1 fun ω ↦ by
              dsimp only [B]; nlinarith [sq_nonneg (Φ (X 0 ω) + Φ (X T.toNNReal ω))]
        _ = 2 * (∫ ω, Φ (X 0 ω) ^ 2 ∂P) + 2 * ∫ ω, Φ (X T.toNNReal ω) ^ 2 ∂P := by
            rw [integral_add ((hΦ_ito.memLp_X 0).integrable_sq.const_mul 2)
              ((hΦ_ito.memLp_X T.toNNReal).integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
    rw [hvarB]; linarith [hX_sq 0, hX_sq T.toNNReal]
  let C₂ : ℝ := 4 * ∫ x, Φ x ^ 2 ∂π
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hdiff_eq : ∀ T : ℝ, 0 < T →
      |T * variance (fun ω ↦ timeAverageEst φ T (fun s ↦ X s.toNNReal ω)) P - vφ| ≤
        2 * Real.sqrt (vφ * C₂ / T) + C₂ / T := fun T hT ↦ by
    let Y (ω : Ω) : ℝ := timeAverageEst φ T (fun s ↦ X s.toNNReal ω)
    have hbias := timeAverageEst_bias_eq hW_cont hT hpoisson hΦ_ito
    have hae := timeAverageEst_ito_poisson_ae_eq hT hpoisson hΦ_ito
    have hY_mem : MemLp Y 2 P := by
      have hrhs : MemLp (fun ω ↦ (∫ y, φ y ∂π) + T⁻¹ * (B T ω + M T ω)) 2 P :=
        (memLp_const _).add (((hB_mem T).add (hM_mem T)).const_mul T⁻¹)
      refine hrhs.ae_eq (hae.mono fun ω hω ↦ ?_)
      have hω' : Y ω - ∫ y, φ y ∂π = B T ω / T + T⁻¹ * M T ω := hω
      rw [div_eq_inv_mul] at hω'
      linarith
    have hY_sub_ae : (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) =ᵐ[P] fun ω ↦ T⁻¹ * (M T ω + B₀ T ω) := by
      filter_upwards [hae] with ω hω
      have hE : ∫ ω', Y ω' ∂P = (∫ y, φ y ∂π) + (∫ ω', B T ω' ∂P) / T := by
        have hsub := hbias.2
        have hBint : ∫ ω', B T ω' ∂P =
            (∫ ω', Φ (X 0 ω') ∂P) - ∫ ω', Φ (X T.toNNReal ω') ∂P :=
          integral_sub ((hΦ_ito.memLp_X 0).integrable one_le_two)
            ((hΦ_ito.memLp_X T.toNNReal).integrable one_le_two)
        dsimp only [Y] at hsub ⊢; rw [hBint]; linarith [hsub]
      have hω' : Y ω - ∫ y, φ y ∂π = B T ω / T + T⁻¹ * M T ω := hω
      rw [div_eq_inv_mul] at hω' hE
      dsimp only [B₀] at hE ⊢; rw [hE]; linarith
    have hMB_int : Integrable (fun ω ↦ M T ω * B₀ T ω) P :=
      (hM_mem T).integrable_mul (hB₀_mem T)
    have hMB_abs : |∫ ω, M T ω * B₀ T ω ∂P| ≤ Real.sqrt (T * vφ * C₂) := by
      have hcs : |⟪(hM_mem T).toLp (M T), (hB₀_mem T).toLp (B₀ T)⟫_ℝ| ≤
          ‖(hM_mem T).toLp (M T)‖ * ‖(hB₀_mem T).toLp (B₀ T)‖ :=
        abs_real_inner_le_norm _ _
      have hinner_eq : ⟪(hM_mem T).toLp (M T), (hB₀_mem T).toLp (B₀ T)⟫_ℝ =
          ∫ ω, M T ω * B₀ T ω ∂P := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hM_mem T).coeFn_toLp, (hB₀_mem T).coeFn_toLp] with ω h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hM_norm : ‖(hM_mem T).toLp (M T)‖ = Real.sqrt (T * vφ) := by
        have hsq : ‖(hM_mem T).toLp (M T)‖ ^ 2 = T * vφ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hM_sq T hT.le]
          refine integral_congr_ae ?_
          filter_upwards [(hM_mem T).coeFn_toLp] with ω hω
          rw [hω, RCLike.inner_apply, conj_trivial, sq]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hB₀_norm : ‖(hB₀_mem T).toLp (B₀ T)‖ ≤ Real.sqrt C₂ := by
        have hsq : ‖(hB₀_mem T).toLp (B₀ T)‖ ^ 2 ≤ C₂ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ ω, inner ℝ (((hB₀_mem T).toLp (B₀ T) : Ω → ℝ) ω)
              (((hB₀_mem T).toLp (B₀ T) : Ω → ℝ) ω) ∂P = ∫ ω, B₀ T ω ^ 2 ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [(hB₀_mem T).coeFn_toLp] with ω hω
            rw [hω, RCLike.inner_apply, conj_trivial, sq]
          rw [heq]; exact hB₀_L2 T
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      rw [hinner_eq, hM_norm] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left hB₀_norm (Real.sqrt_nonneg _)).trans_eq
        (Real.sqrt_mul (mul_nonneg hT.le hvφ_nn) C₂).symm)
    have hvar_exp : variance Y P =
        T⁻¹ ^ 2 * (∫ ω, M T ω ^ 2 ∂P + 2 * ∫ ω, M T ω * B₀ T ω ∂P + ∫ ω, B₀ T ω ^ 2 ∂P) := by
      rw [variance_eq_integral hY_mem.aemeasurable]
      have hsq_ae : (fun ω ↦ (Y ω - ∫ ω', Y ω' ∂P) ^ 2) =ᵐ[P]
          fun ω ↦ T⁻¹ ^ 2 * (M T ω ^ 2 + 2 * (M T ω * B₀ T ω) + B₀ T ω ^ 2) :=
        hY_sub_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring
      rw [integral_congr_ae hsq_ae, integral_const_mul]
      congr 1
      have h12 : Integrable (fun ω ↦ M T ω ^ 2 + 2 * (M T ω * B₀ T ω)) P :=
        (hM_mem T).integrable_sq.add (hMB_int.const_mul 2)
      rw [integral_add (f := fun ω ↦ M T ω ^ 2 + 2 * (M T ω * B₀ T ω))
          (g := fun ω ↦ B₀ T ω ^ 2) h12 (hB₀_mem T).integrable_sq,
        integral_add (f := fun ω ↦ M T ω ^ 2) (g := fun ω ↦ 2 * (M T ω * B₀ T ω))
          (hM_mem T).integrable_sq (hMB_int.const_mul 2), integral_const_mul]
    have hTne : T ≠ 0 := hT.ne'
    have hTV : T * variance Y P - vφ =
        2 * T⁻¹ * ∫ ω, M T ω * B₀ T ω ∂P + T⁻¹ * ∫ ω, B₀ T ω ^ 2 ∂P := by
      rw [hvar_exp, hM_sq T hT.le]; field_simp; ring
    rw [hTV]
    have hB₀_sq_nn : 0 ≤ ∫ ω, B₀ T ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    calc |2 * T⁻¹ * ∫ ω, M T ω * B₀ T ω ∂P + T⁻¹ * ∫ ω, B₀ T ω ^ 2 ∂P|
        ≤ |2 * T⁻¹ * ∫ ω, M T ω * B₀ T ω ∂P| + |T⁻¹ * ∫ ω, B₀ T ω ^ 2 ∂P| := abs_add_le _ _
      _ = 2 * T⁻¹ * |∫ ω, M T ω * B₀ T ω ∂P| + T⁻¹ * ∫ ω, B₀ T ω ^ 2 ∂P := by
          rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos (inv_pos.mpr hT),
            abs_mul, abs_of_pos (inv_pos.mpr hT), abs_of_nonneg hB₀_sq_nn]
      _ ≤ 2 * T⁻¹ * Real.sqrt (T * vφ * C₂) + T⁻¹ * C₂ := by
          gcongr; exact hB₀_L2 T
      _ = 2 * Real.sqrt (vφ * C₂ / T) + C₂ / T := by
          congr 1
          · rw [← Real.sqrt_sq (inv_pos.mpr hT).le, mul_assoc,
              ← Real.sqrt_mul (sq_nonneg T⁻¹)]
            congr 2; field_simp
          · rw [div_eq_inv_mul]
  have hlim_zero : Tendsto (fun T : ℝ ↦ 2 * Real.sqrt (vφ * C₂ / T) + C₂ / T) atTop (𝓝 0) := by
    have hdiv1 : Tendsto (fun T : ℝ ↦ vφ * C₂ / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hdiv2 : Tendsto (fun T : ℝ ↦ C₂ / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsqrt : Tendsto (fun T : ℝ ↦ 2 * Real.sqrt (vφ * C₂ / T)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hdiv1).const_mul 2
    simpa only [add_zero] using hsqrt.add hdiv2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simpa only [Real.norm_eq_abs] using hdiff_eq T hT

/-- **Continuous-time martingale central limit theorem for `timeAverageEst`**: under a Poisson
equation Itô decomposition with cross-orthogonal Brownian motions, uniform $L^2$ bound on
$\Phi(X_t)$, uniform unit-interval $L^4$ quadratic-variation bound on `diff`, and convergence in
probability of the predictable quadratic variation `n⁻¹ ∑_{j < n} P[∫_j^{j+1} ∑_i diff_i² | ℱ_j]`
to `v_φ`, the normalized error `√n (φ̂_n - ∫ φ dπ)` converges in distribution to `𝓝(0, v_φ)`. -/
theorem tendstoInDistribution_sqrt_timeAverageEst
    {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin m, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π : Measure (Fin d → ℝ)} {φ Φ : (Fin d → ℝ) → ℝ}
    (hpoisson : ∀ x,
      -multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ x =
        centeringProj π φ x)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y)ᵀ) Φ (X s ω))
      (fun k s ω ↦ ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω)))
    {C K : ℝ} (hC : ∀ t : ℝ≥0, ∫ ω, (Φ (X t ω)) ^ 2 ∂P ≤ C)
    (hQ_int : ∀ (k : Fin m) (j : ℕ),
      Integrable (fun ω ↦
        (itoQuadVar (fun s ω' ↦ ∑ i : Fin d, σ (X s ω') i k * coordPartial i Φ (X s ω'))
            ((j : ℝ≥0) + 1) ω -
          itoQuadVar (fun s ω' ↦ ∑ i : Fin d, σ (X s ω') i k * coordPartial i Φ (X s ω'))
            (j : ℝ≥0) ω) ^ 2) P)
    (hK : ∀ (k : Fin m) (j : ℕ),
      ∫ ω,
        (itoQuadVar (fun s ω' ↦ ∑ i : Fin d, σ (X s ω') i k * coordPartial i Φ (X s ω'))
            ((j : ℝ≥0) + 1) ω -
          itoQuadVar (fun s ω' ↦ ∑ i : Fin d, σ (X s ω') i k * coordPartial i Φ (X s ω'))
            (j : ℝ≥0) ω) ^ 2 ∂P ≤ K)
    {vφ : ℝ} (hv_nn : 0 ≤ vφ)
    (hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        P[fun ω' ↦ ∑ k : Fin m, ∫ u in Set.Ioc (j : ℝ≥0) ((j : ℝ≥0) + 1),
            (∑ i : Fin d, σ (X u ω') i k * coordPartial i Φ (X u ω')) ^ 2 ∂nnvolume |
          ℱ (j : ℝ≥0)] ω - vφ|}) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨vφ, hv_nn⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦
        Real.sqrt (n : ℝ) * (timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π))
      atTop Z (fun _ ↦ P) P' := by
  let g : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦
    ∑ i : Fin d, σ (X s ω) i k * coordPartial i Φ (X s ω)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ k : Fin m, (hW k).itoIntegral (g k) t ω
  let ℱ_nat : Filtration ℕ mΩ :=
    ⟨fun j ↦ ℱ (j : ℝ≥0), fun _ _ h ↦ ℱ.mono (Nat.cast_le.mpr h), fun j ↦ ℱ.le (j : ℝ≥0)⟩
  let D : ℕ → Ω → ℝ := fun j ω ↦ M ((j : ℝ≥0) + 1) ω - M (j : ℝ≥0) ω
  let ξ : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ (Real.sqrt (n : ℝ))⁻¹ * D j ω
  have hM_mart : Martingale M ℱ P := by
    refine ⟨fun t ↦ Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      ((hW k).martingale_itoIntegral (hW_cont k)
        (hΦ_ito.brownianIntegrable_diff k)).stronglyAdapted t,
      fun s t hst ↦ ?_⟩
    rw [show M t = ∑ k : Fin m, (hW k).itoIntegral (g k) t by ext ω; simp [M]]
    filter_upwards [condExp_finsetSum (m := ℱ s) (s := Finset.univ) fun k _ ↦
        ((hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k) t).integrable
          one_le_two,
      ae_all_iff.mpr fun k : Fin m ↦ ((hW k).martingale_itoIntegral (hW_cont k)
        (hΦ_ito.brownianIntegrable_diff k)).condExp_ae_eq hst] with ω h1 h2
    rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ h2 k
  have hD_sm (j : ℕ) : StronglyMeasurable[ℱ_nat (j + 1)] (D j) := by
    change StronglyMeasurable[ℱ ((j + 1 : ℕ) : ℝ≥0)] (fun ω ↦ M ((j : ℝ≥0) + 1) ω - M (j : ℝ≥0) ω)
    rw [Nat.cast_succ]
    exact (hM_mart.stronglyAdapted _).sub
      ((hM_mart.stronglyAdapted (j : ℝ≥0)).mono (ℱ.mono le_self_add))
  have hD_mem (j : ℕ) : MemLp (D j) 2 P :=
    (memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k) _).sub
      (memLp_finsetSum Finset.univ fun k _ ↦
        (hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k) _)
  have hM_int (t : ℝ≥0) : Integrable (M t) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k) t).integrable
        one_le_two
  have hD_cond (j : ℕ) : P[D j | ℱ_nat j] =ᵐ[P] 0 := by
    change P[M ((j : ℝ≥0) + 1) - M (j : ℝ≥0) | ℱ (j : ℝ≥0)] =ᵐ[P] 0
    filter_upwards [condExp_sub (hM_int ((j : ℝ≥0) + 1)) (hM_int (j : ℝ≥0)) (ℱ (j : ℝ≥0)),
      hM_mart.condExp_ae_eq (le_self_add : (j : ℝ≥0) ≤ (j : ℝ≥0) + 1)] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le _) (hM_mart.stronglyAdapted _) (hM_int _)] at h1
    change P[M ((j : ℝ≥0) + 1) - M (j : ℝ≥0) | ℱ (j : ℝ≥0)] ω = 0
    rw [h1, Pi.sub_apply, h2, sub_self]
  have hξ_mda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ_nat) id (fun _ ↦ P) := by
    refine isMartingaleDiffArray_iff.mpr fun n j _ ↦ ⟨(hD_sm j).const_mul _,
      (hD_mem j).const_mul _, ((hD_mem j).integrable one_le_two).const_mul _, ?_⟩
    refine (condExp_smul (Real.sqrt (n : ℝ))⁻¹ (D j) (ℱ_nat j)).trans ?_
    filter_upwards [hD_cond j] with ω hω; simp [hω]
  have hV_ξ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |rowPredictableQuadVar ξ (fun _ ↦ ℱ_nat) id (fun _ ↦ P) n ω - (⟨vφ, hv_nn⟩ : ℝ≥0)|})
      atTop (𝓝 0) := fun ε hε ↦ by
    refine (hV_prob ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hall : ∀ j : Fin n, P[fun ω' ↦ ξ n j.1 ω' ^ 2 | ℱ_nat j.1] =ᵐ[P]
        fun ω ↦ (n : ℝ)⁻¹ * P[fun ω' ↦ ∑ k : Fin m,
          ∫ u in Set.Ioc (j.1 : ℝ≥0) ((j.1 : ℝ≥0) + 1),
            (g k u ω') ^ 2 ∂nnvolume | ℱ (j.1 : ℝ≥0)] ω := fun j ↦ by
      have hsq : (fun ω' ↦ ξ n j.1 ω' ^ 2) = fun ω' ↦ (n : ℝ)⁻¹ * D j.1 ω' ^ 2 := by
        ext ω'; dsimp only [ξ]; rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hD_sq_eq : (fun ω' ↦ D j.1 ω' ^ 2) = fun ω' ↦
          (∑ k : Fin m, ((hW k).itoIntegral (g k) ((j.1 : ℝ≥0) + 1) ω' -
            (hW k).itoIntegral (g k) (j.1 : ℝ≥0) ω')) ^ 2 := by
        ext ω'; dsimp only [D, M]; rw [Finset.sum_sub_distrib]
      rw [hsq]
      refine (condExp_smul (n : ℝ)⁻¹ (fun ω' ↦ D j.1 ω' ^ 2) (ℱ_nat j.1)).trans ?_
      filter_upwards [hD_sq_eq ▸ condExp_sq_sum_itoIntegral_sub hW_cont hW_orth
          hΦ_ito.brownianIntegrable_diff (le_self_add : (j.1 : ℝ≥0) ≤ (j.1 : ℝ≥0) + 1)] with ω hω
      simpa only [Pi.smul_apply, smul_eq_mul] using congrArg ((n : ℝ)⁻¹ * ·) hω
    have hV_ae : rowPredictableQuadVar ξ (fun _ ↦ ℱ_nat) id (fun _ ↦ P) n =ᵐ[P]
        fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          P[fun ω' ↦ ∑ k : Fin m, ∫ u in Set.Ioc (j : ℝ≥0) ((j : ℝ≥0) + 1),
            (g k u ω') ^ 2 ∂nnvolume | ℱ (j : ℝ≥0)] ω := by
      filter_upwards [ae_all_iff.mpr hall] with ω hω
      rw [rowPredictableQuadVar_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    have hset : ({ω | ε ≤ |rowPredictableQuadVar ξ (fun _ ↦ ℱ_nat) id (fun _ ↦ P) n ω - vφ|} :
        Set Ω) =ᵐ[P]
        {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
          P[fun ω' ↦ ∑ k : Fin m, ∫ u in Set.Ioc (j : ℝ≥0) ((j : ℝ≥0) + 1),
            (∑ i : Fin d, σ (X u ω') i k * coordPartial i Φ (X u ω')) ^ 2 ∂nnvolume |
              ℱ (j : ℝ≥0)] ω - vφ|} :=
      hV_ae.mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, hω]; rfl
    exact congrArg ENNReal.toReal (measure_congr hset).symm
  let dI : Fin m → ℕ → Ω → ℝ := fun k j ω ↦
    (hW k).itoIntegral (g k) ((j : ℝ≥0) + 1) ω - (hW k).itoIntegral (g k) (j : ℝ≥0) ω
  have hD_pow4 (j : ℕ) : Integrable (fun ω ↦ D j ω ^ 4) P ∧
      ∫ ω, D j ω ^ 4 ∂P ≤ (m : ℝ) ^ 3 * (36 * (m : ℝ) * max K 0) := by
    have hcomp_int (k : Fin m) : Integrable (fun ω ↦ dI k j ω ^ 4) P :=
      (hW k).integrable_pow_four_itoIntegral_sub (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)
        le_self_add (hQ_int k j)
    have hcomp_le (k : Fin m) : ∫ ω, dI k j ω ^ 4 ∂P ≤ 36 * max K 0 :=
      ((hW k).integral_pow_four_itoIntegral_sub_le (hW_cont k)
        (hΦ_ito.brownianIntegrable_diff k) le_self_add (hQ_int k j)).trans
        (mul_le_mul_of_nonneg_left ((hK k j).trans (le_max_left K 0)) (by norm_num))
    have hpt (ω : Ω) : D j ω ^ 4 ≤ (m : ℝ) ^ 3 * ∑ k : Fin m, dI k j ω ^ 4 := by
      have hD_sum : D j ω = ∑ k : Fin m, dI k j ω := by
        dsimp only [D, M, dI]; rw [Finset.sum_sub_distrib]
      rw [hD_sum]
      rcases eq_or_ne m 0 with rfl | _
      · simp
      · have hcs1 : (∑ k : Fin m, dI k j ω) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, dI k j ω ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
            (fun k ↦ dI k j ω)
        have hcs2 : (∑ k : Fin m, dI k j ω ^ 2) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, dI k j ω ^ 4 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
            (fun k ↦ dI k j ω ^ 2)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at h
          exact h.trans_eq (by congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring)
        calc (∑ k : Fin m, dI k j ω) ^ 4 = ((∑ k : Fin m, dI k j ω) ^ 2) ^ 2 := by ring
          _ ≤ (m : ℝ) ^ 2 * (∑ k : Fin m, dI k j ω ^ 2) ^ 2 := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) * ∑ k : Fin m, dI k j ω ^ 4) :=
              mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
          _ = (m : ℝ) ^ 3 * ∑ k : Fin m, dI k j ω ^ 4 := by ring
    have hrhs_int : Integrable (fun ω ↦ (m : ℝ) ^ 3 * ∑ k : Fin m, dI k j ω ^ 4) P :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hcomp_int k).const_mul _
    have hD4_int : Integrable (fun ω ↦ D j ω ^ 4) P :=
      hrhs_int.mono' (((hD_mem j).aestronglyMeasurable).pow 4) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
    refine ⟨hD4_int, ?_⟩
    calc ∫ ω, D j ω ^ 4 ∂P ≤ ∫ ω, (m : ℝ) ^ 3 * ∑ k : Fin m, dI k j ω ^ 4 ∂P :=
          integral_mono hD4_int hrhs_int hpt
      _ = (m : ℝ) ^ 3 * ∑ k : Fin m, ∫ ω, dI k j ω ^ 4 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hcomp_int k]
      _ ≤ (m : ℝ) ^ 3 * ∑ _k : Fin m, (36 * max K 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hcomp_le k) (by positivity)
      _ = (m : ℝ) ^ 3 * (36 * (m : ℝ) * max K 0) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let C₄ : ℝ := (m : ℝ) ^ 3 * (36 * (m : ℝ) * max K 0)
  have hL_uncond : IsUncondLindebergArray ξ id (fun _ ↦ P) := by
    rw [isUncondLindebergArray_iff]; intro ε hε
    refine squeeze_zero'
      (.of_forall fun n ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (?_ : ∀ᶠ n : ℕ in atTop,
        ∑ j ∈ Finset.range n, ∫ ω in {ω | ε < |ξ n j ω|}, (ξ n j ω) ^ 2 ∂P ≤
          (ε ^ 2)⁻¹ * C₄ / (n : ℝ))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hterm (j : ℕ) (hj : j < n) :
        ∫ ω in {ω | ε < |ξ n j ω|}, (ξ n j ω) ^ 2 ∂P ≤ (ε ^ 2)⁻¹ * (C₄ / (n : ℝ) ^ 2) := by
      have hξ4_eq : (fun ω ↦ ξ n j ω ^ 4) = fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * D j ω ^ 4 := by
        ext ω; dsimp only [ξ]
        rw [mul_pow, inv_pow, show Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg n)]
      have hξ4_int : Integrable (fun ω ↦ ξ n j ω ^ 4) P := by
        rw [hξ4_eq]; exact (hD_pow4 j).1.const_mul _
      have hle_ind : ∫ ω in {ω | ε < |ξ n j ω|}, (ξ n j ω) ^ 2 ∂P ≤
          (ε ^ 2)⁻¹ * ∫ ω, ξ n j ω ^ 4 ∂P := by
        calc ∫ ω in {ω | ε < |ξ n j ω|}, (ξ n j ω) ^ 2 ∂P
            ≤ ∫ ω in {ω | ε < |ξ n j ω|}, (ε ^ 2)⁻¹ * ξ n j ω ^ 4 ∂P := by
              refine setIntegral_mono_on (hξ_mda.integrable_sq n hj).integrableOn
                (hξ4_int.const_mul _).integrableOn
                (measurableSet_lt measurable_const
                  (((hD_sm j).const_mul _).mono (ℱ_nat.le _)).norm.measurable) fun ω hω ↦ ?_
              have hε_lt : ε < |ξ n j ω| := hω
              have hsq_le : ε ^ 2 ≤ ξ n j ω ^ 2 := by
                rw [← sq_abs (ξ n j ω)]; exact pow_le_pow_left₀ hε.le hε_lt.le 2
              exact (le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr
                (by nlinarith [sq_nonneg (ξ n j ω)])
          _ ≤ ∫ ω, (ε ^ 2)⁻¹ * ξ n j ω ^ 4 ∂P :=
              setIntegral_le_integral (hξ4_int.const_mul _) (.of_forall fun _ ↦ by positivity)
          _ = (ε ^ 2)⁻¹ * ∫ ω, ξ n j ω ^ 4 ∂P := integral_const_mul _ _
      have hξ4_le : ∫ ω, ξ n j ω ^ 4 ∂P ≤ C₄ / (n : ℝ) ^ 2 := by
        rw [hξ4_eq, integral_const_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hD_pow4 j).2 (inv_nonneg.mpr (sq_nonneg _))
      exact hle_ind.trans (mul_le_mul_of_nonneg_left hξ4_le (inv_nonneg.mpr (sq_nonneg _)))
    calc ∑ j ∈ Finset.range n, ∫ ω in {ω | ε < |ξ n j ω|}, (ξ n j ω) ^ 2 ∂P
        ≤ ∑ _j ∈ Finset.range n, (ε ^ 2)⁻¹ * (C₄ / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_range.mp hj)
      _ = (n : ℝ) * ((ε ^ 2)⁻¹ * (C₄ / (n : ℝ) ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (ε ^ 2)⁻¹ * C₄ / (n : ℝ) := by field_simp [hn_pos.ne']
  have hclt_mart := hξ_mda.tendstoInDistribution_sum_of_uncondLindeberg hV_ξ hL_uncond hZ
  let B_err : ℕ → Ω → ℝ := fun n ω ↦ (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) / Real.sqrt (n : ℝ)
  have hB_mem (n : ℕ) : MemLp (B_err n) 2 P := by
    rw [show B_err n = fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) by
      ext ω; dsimp only [B_err]; rw [div_eq_inv_mul]]
    exact ((hΦ_ito.memLp_X 0).sub (hΦ_ito.memLp_X (n : ℝ≥0))).const_mul _
  have hB_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖B_err n ω‖}) atTop (𝓝 0) := fun ε hε ↦ by
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
      (?_ : ∀ᶠ n : ℕ in atTop, P.real {ω | ε ≤ ‖B_err n ω‖} ≤ (4 * C / ε ^ 2) / (n : ℝ))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (.of_forall fun ω ↦ sq_nonneg (B_err n ω)) (hB_mem n).integrable_sq (ε ^ 2)
    have hset_eq : {ω | ε ≤ ‖B_err n ω‖} = {ω | ε ^ 2 ≤ B_err n ω ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, ← sq_abs (B_err n ω)]
      exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2, fun h ↦
        (abs_of_nonneg hε.le ▸ (sq_le_sq.mp h).trans_eq (abs_abs _))⟩
    have hB_sq_le : ∫ ω, B_err n ω ^ 2 ∂P ≤ 4 * C / (n : ℝ) := by
      rw [show (fun ω ↦ B_err n ω ^ 2) =
          fun ω ↦ (n : ℝ)⁻¹ * (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) ^ 2 by
        ext ω; dsimp only [B_err]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_eq_inv_mul],
        integral_const_mul, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      have h2 : Integrable (fun ω ↦ 2 * Φ (X 0 ω) ^ 2 + 2 * Φ (X (n : ℝ≥0) ω) ^ 2) P :=
        ((hΦ_ito.memLp_X 0).integrable_sq.const_mul 2).add
          ((hΦ_ito.memLp_X (n : ℝ≥0)).integrable_sq.const_mul 2)
      calc ∫ ω, (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) ^ 2 ∂P
          ≤ ∫ ω, (2 * Φ (X 0 ω) ^ 2 + 2 * Φ (X (n : ℝ≥0) ω) ^ 2) ∂P :=
            integral_mono ((hΦ_ito.memLp_X 0).sub (hΦ_ito.memLp_X _)).integrable_sq h2 fun ω ↦ by
              nlinarith [sq_nonneg (Φ (X 0 ω) + Φ (X (n : ℝ≥0) ω))]
        _ = 2 * (∫ ω, Φ (X 0 ω) ^ 2 ∂P) + 2 * ∫ ω, Φ (X (n : ℝ≥0) ω) ^ 2 ∂P := by
            rw [integral_add ((hΦ_ito.memLp_X 0).integrable_sq.const_mul 2)
              ((hΦ_ito.memLp_X (n : ℝ≥0)).integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 4 * C := by linarith [hC 0, hC (n : ℝ≥0)]
    rw [hset_eq]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    calc P.real {ω | ε ^ 2 ≤ B_err n ω ^ 2}
        ≤ (∫ ω, B_err n ω ^ 2 ∂P) / ε ^ 2 := (le_div_iff₀' hε2).mpr hmarkov
      _ ≤ (4 * C / (n : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hB_sq_le hε2.le
      _ = (4 * C / ε ^ 2) / (n : ℝ) := by ring
  have hclt_sum := hclt_mart.add_of_tendstoInMeasure_zero (fun n ↦ (hB_mem n).aemeasurable) hB_prob
  have hM0 : M 0 =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr fun k : Fin m ↦
      (hW k).itoIntegral_zero_ae_eq (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)] with ω hω
    exact Finset.sum_eq_zero fun k _ ↦ hω k
  have hae_eq : ∀ᶠ n : ℕ in atTop,
      (fun ω ↦ (∑ j ∈ Finset.range n, ξ n j ω) + B_err n ω) =ᵐ[P]
        fun ω ↦ Real.sqrt (n : ℝ) *
          (timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    filter_upwards [timeAverageEst_ito_poisson_ae_eq hn_pos hpoisson hΦ_ito, hM0] with ω hω h0
    have h0' : M 0 ω = 0 := h0
    have htele : ∑ j ∈ Finset.range n, D j ω = M (n : ℝ≥0) ω := by
      have h1 := Finset.sum_range_sub (fun j : ℕ ↦ M (j : ℝ≥0) ω) n
      have h2 : ∑ j ∈ Finset.range n, D j ω =
          ∑ j ∈ Finset.range n, (M ((j + 1 : ℕ) : ℝ≥0) ω - M (j : ℝ≥0) ω) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [D]; rw [Nat.cast_succ]
      rw [h2, h1, Nat.cast_zero, h0', sub_zero]
    have hsum_ξ : ∑ j ∈ Finset.range n, ξ n j ω = (Real.sqrt (n : ℝ))⁻¹ * M (n : ℝ≥0) ω := by
      dsimp only [ξ]; rw [← Finset.mul_sum, htele]
    have hω' : timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π =
        (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) / (n : ℝ) + (n : ℝ)⁻¹ * M (n : ℝ≥0) ω := by
      simpa [Real.toNNReal_natCast, M, g] using hω
    rw [hsum_ξ, hω']; dsimp only [B_err]
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']; rw [hsq]; ring
  have hY_meas (n : ℕ) : AEMeasurable (fun ω ↦
      Real.sqrt (n : ℝ) *
        (timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π)) P := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]; exact aemeasurable_const
    · have hae1 := timeAverageEst_ito_poisson_ae_eq
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hpoisson hΦ_ito
      have hmeas_rhs : AEMeasurable (fun ω ↦ Real.sqrt (n : ℝ) *
          ((n : ℝ)⁻¹ * (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) + (n : ℝ)⁻¹ * M (n : ℝ≥0) ω)) P :=
        (((((hΦ_ito.memLp_X 0).sub (hΦ_ito.memLp_X (n : ℝ≥0))).const_mul (n : ℝ)⁻¹).add
          ((memLp_finsetSum Finset.univ fun k _ ↦
            (hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)
              (n : ℝ≥0)).const_mul (n : ℝ)⁻¹)).const_mul (Real.sqrt (n : ℝ))).aemeasurable
      exact hmeas_rhs.congr (hae1.mono fun ω hω ↦ by
        have hω' : timeAverageEst φ (n : ℝ) (fun s ↦ X s.toNNReal ω) - ∫ y, φ y ∂π =
            (Φ (X 0 ω) - Φ (X (n : ℝ≥0) ω)) / (n : ℝ) + (n : ℝ)⁻¹ * M (n : ℝ≥0) ω := by
          simpa [Real.toNNReal_natCast, M, g] using hω
        dsimp only; rw [hω', div_eq_inv_mul])
  exact hclt_sum.congr' hY_meas hae_eq .rfl

end ContinuousTimeError

end Papers.arxiv_2605_10507

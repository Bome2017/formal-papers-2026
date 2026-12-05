module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Tang, Yanyuan Ma, Bing Li,
   "Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise
   Models", arXiv:2606.01011, https://arxiv.org/abs/2606.01011. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2606_01011.AsymptoticInference

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.Variance

/-!
# Additional Source Discrepancies and End-to-End Nonlinear Model 3 Non-Vacuity Witness

This module completes the formalization of Tang, Ma, and Li (`arXiv:2606.01011`) with three
verified mathematical errata from the manuscript and an end-to-end joint non-vacuity witness on the
nonlinear Model 3 Gaussian additive noise process:

1. `erratum_logLikelihood_const_sign`: disproof of the `+\log(2\pi)` sign error in the displayed
   log-likelihood (`semi-ci-test.tex:395`), where the normalized density yields `-\log(2\pi)`.
2. `erratum_prop3_nuisance_subspace_step`: disproof of the intermediate step in Proposition 3
   (`semi-ci-test.tex:1179`) claiming `prop3ResidualFormula` belongs to $\Lambda_5$; it instead
   lies in $\Lambda_1 + \Lambda_2 \subseteq \Lambda$ and is strictly orthogonal to $\Lambda_5$ with
   positive squared $L^2$ norm $(1 - \rho^2)^{-2}$.
3. `erratum_remark_reg_bias_constant`: disproof of all four $\mathrm{var}/\mathrm{cov}$ limit
   formulas in Remark 1 (`rem:reg-bias`, `semi-ci-test.tex:579-586`) when
   $E[\delta_x(\mathbf{Z})] \neq 0$ or $E[\delta_y(\mathbf{Z})] \neq 0$, via constant estimators on
   a genuine `GANMModel` (`remark1GANMModel`).
4. `model3_endToEnd_witness` and `model3_endToEnd_null_witness`: joint instantiation of
   `thm_rho2_if_parametric_rate`, `thm_rho2_if`, `thm_asymp_dist`, `waldTest_asymptotic_level`, and
   `waldConfInterval_asymptotic_coverage` on an i.i.d. process of `nonlinearGANMWitness` (Model 3)
   with genuinely sample-dependent fold estimators `foldResidualMean1` and `foldResidualMean2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2606_01011

section LogLikelihoodConstSignErratum

/-- Disproof of the `+\log(2\pi)` sign in the displayed log-likelihood (`semi-ci-test.tex:395`):
for all $\sigma_x, \sigma_y > 0$, $\rho \in (-1, 1)$, and $f_{\mathbf{Z}}(\mathbf{z}) > 0$,
$\log f(x, y, \mathbf{z})$ has $-\log(2\pi)$ (`ganmLogLikelihood_eq_log_ganmDensity`) and cannot
equal the expression with $+\log(2\pi)$. -/
theorem erratum_logLikelihood_const_sign {𝒵 : Type*} {ρ σx σy : ℝ} {mx my fZ : 𝒵 → ℝ}
    {x y : ℝ} {z : 𝒵} (hσx : 0 < σx) (hσy : 0 < σy) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hfZ : 0 < fZ z) :
    Real.log (ganmDensity ρ σx σy mx my fZ x y z) ≠
      Real.log (2 * Real.pi) - Real.log σx - Real.log σy -
        (2 : ℝ)⁻¹ * Real.log (1 - ρ ^ 2) -
        (2 * (1 - ρ ^ 2))⁻¹ *
          ((x - mx z) ^ 2 / σx ^ 2 - 2 * ρ * ((x - mx z) * (y - my z)) / (σx * σy) +
            (y - my z) ^ 2 / σy ^ 2) +
        Real.log (fZ z) := by
  have hdef : ganmLogLikelihood ρ σx σy mx my fZ x y z =
      -Real.log (2 * Real.pi) - Real.log σx - Real.log σy -
        (2 : ℝ)⁻¹ * Real.log (1 - ρ ^ 2) -
        (2 * (1 - ρ ^ 2))⁻¹ *
          ((x - mx z) ^ 2 / σx ^ 2 - 2 * ρ * ((x - mx z) * (y - my z)) / (σx * σy) +
            (y - my z) ^ 2 / σy ^ 2) +
        Real.log (fZ z) := rfl
  rw [ganmLogLikelihood_eq_log_ganmDensity hσx hσy hρ hfZ, hdef]
  have hpi : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by linarith [Real.two_le_pi])
  intro h
  linarith

/-- Concrete witness instantiation of `erratum_logLikelihood_const_sign` on
`nonlinearGANMWitness` (`Model 3`). -/
theorem erratum_logLikelihood_const_sign_witness :
    let M := nonlinearGANMWitness zero_lt_one zero_lt_one
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
    Real.log (ganmDensity M.ρ M.σx M.σy M.mx M.my (fun _ ↦ 1) 1 0 (0, 0)) ≠
      Real.log (2 * Real.pi) - Real.log M.σx - Real.log M.σy -
        (2 : ℝ)⁻¹ * Real.log (1 - M.ρ ^ 2) -
        (2 * (1 - M.ρ ^ 2))⁻¹ *
          ((1 - M.mx (0, 0)) ^ 2 / M.σx ^ 2 -
            2 * M.ρ * ((1 - M.mx (0, 0)) * (0 - M.my (0, 0))) / (M.σx * M.σy) +
            (0 - M.my (0, 0)) ^ 2 / M.σy ^ 2) +
        Real.log 1 := by
  intro M
  exact erratum_logLikelihood_const_sign M.σx_pos M.σy_pos M.ρ_mem_Ioo zero_lt_one

end LogLikelihoodConstSignErratum

section Prop3NuisanceSubspaceErratum

/-- Residual polynomial
$(\tilde\epsilon_x^2 - 2\rho\tilde\epsilon_x\tilde\epsilon_y + \tilde\epsilon_y^2 -
2(1 - \rho^2)) / (2(1 - \rho^2)^2)$ appearing in the proof of Proposition 3
(`semi-ci-test.tex:1179`). -/
@[expose] noncomputable def prop3ResidualFormula {𝒵 : Type*} (ρ σx σy : ℝ)
    (mx my : 𝒵 → ℝ) (x y : ℝ) (z : 𝒵) : ℝ :=
  (((x - mx z) / σx) ^ 2 - 2 * ρ * ((x - mx z) / σx) * ((y - my z) / σy) +
      ((y - my z) / σy) ^ 2 - 2 * (1 - ρ ^ 2)) /
    (2 * (1 - ρ ^ 2) ^ 2)

@[simp] theorem prop3ResidualFormula_apply {𝒵 : Type*} (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) :
    prop3ResidualFormula ρ σx σy mx my x y z =
      (((x - mx z) / σx) ^ 2 - 2 * ρ * ((x - mx z) / σx) * ((y - my z) / σy) +
          ((y - my z) / σy) ^ 2 - 2 * (1 - ρ ^ 2)) /
        (2 * (1 - ρ ^ 2) ^ 2) := rfl

private lemma prop3ResidualFormula_eq_linear_scores {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    (ω : Ω) :
    prop3ResidualFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      (M.σx / (2 * (1 - M.ρ ^ 2))) *
          scoreSigmaX M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) +
        (M.σy / (2 * (1 - M.ρ ^ 2))) *
          scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) := by
  have hsx : scoreSigmaX M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      -M.σx⁻¹ + (1 - M.ρ ^ 2)⁻¹ * ((M.X ω - M.mx (M.Z ω)) ^ 2 / M.σx ^ 3) -
        M.ρ / (1 - M.ρ ^ 2) *
          ((M.X ω - M.mx (M.Z ω)) * (M.Y ω - M.my (M.Z ω)) / (M.σx ^ 2 * M.σy)) := rfl
  have hsy : scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
      -M.σy⁻¹ + (1 - M.ρ ^ 2)⁻¹ * ((M.Y ω - M.my (M.Z ω)) ^ 2 / M.σy ^ 3) -
        M.ρ / (1 - M.ρ ^ 2) *
          ((M.X ω - M.mx (M.Z ω)) * (M.Y ω - M.my (M.Z ω)) / (M.σx * M.σy ^ 2)) := rfl
  rw [prop3ResidualFormula_apply, hsx, hsy]
  field_simp [M.σx_ne_zero, M.σy_ne_zero, M.one_sub_ρ_sq_ne_zero]
  ring

/-- Square-integrability of `prop3ResidualFormula` under `GANMModel`. -/
theorem memLp_prop3ResidualFormula {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    MemLp (fun ω ↦ prop3ResidualFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω))
      2 P := by
  simp_rw [prop3ResidualFormula_eq_linear_scores M]
  exact ((memLp_scoreSigmaX M).const_mul _).add ((memLp_scoreSigmaY M).const_mul _)

/-- $L^2(P)$ element corresponding to `prop3ResidualFormula`. -/
noncomputable def prop3ResidualLp {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) : Lp ℝ 2 P :=
  (memLp_prop3ResidualFormula M).toLp _

lemma prop3ResidualLp_ae_eq {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    (prop3ResidualLp M : Ω → ℝ) =ᵐ[P]
      fun ω ↦ prop3ResidualFormula M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) :=
  (memLp_prop3ResidualFormula M).coeFn_toLp

/-- Exact decomposition of `prop3ResidualLp M` as a linear combination of `scoreSigmaXLp M` and
`scoreSigmaYLp M`. -/
theorem prop3ResidualLp_eq_add {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    prop3ResidualLp M =
      (M.σx / (2 * (1 - M.ρ ^ 2))) • scoreSigmaXLp M +
        (M.σy / (2 * (1 - M.ρ ^ 2))) • scoreSigmaYLp M := by
  refine Lp.ext ?_
  let ax := M.σx / (2 * (1 - M.ρ ^ 2))
  let ay := M.σy / (2 * (1 - M.ρ ^ 2))
  filter_upwards [prop3ResidualLp_ae_eq M,
    Lp.coeFn_add (ax • scoreSigmaXLp M) (ay • scoreSigmaYLp M),
    Lp.coeFn_smul ax (scoreSigmaXLp M), Lp.coeFn_smul ay (scoreSigmaYLp M),
    scoreSigmaXLp_ae_eq M, scoreSigmaYLp_ae_eq M] with ω h0 hadd hs1 hs2 hx hy
  rw [h0, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hx, hy, prop3ResidualFormula_eq_linear_scores M]

/-- `prop3ResidualLp M` belongs to $\Lambda_1 + \Lambda_2$ (`nuisanceTangentSigmaX M ⊔
nuisanceTangentSigmaY M`), repairing `semi-ci-test.tex:1179`. -/
theorem prop3ResidualLp_mem_nuisanceTangentSigmaXY {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    prop3ResidualLp M ∈ nuisanceTangentSigmaX M ⊔ nuisanceTangentSigmaY M := by
  rw [prop3ResidualLp_eq_add M]
  have h1 : scoreSigmaXLp M ∈ nuisanceTangentSigmaX M := by
    rw [nuisanceTangentSigmaX_eq_span]; exact Submodule.subset_span rfl
  have h2 : scoreSigmaYLp M ∈ nuisanceTangentSigmaY M := by
    rw [nuisanceTangentSigmaY_eq_span]; exact Submodule.subset_span rfl
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ h1))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ h2))

/-- `prop3ResidualLp M` lies in the full nuisance tangent space $\Lambda$
(`nuisanceTangentSpace M`), so Proposition 3's final efficient score formula remains valid. -/
theorem prop3ResidualLp_mem_nuisanceTangentSpace {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    prop3ResidualLp M ∈ nuisanceTangentSpace M := by
  have h1 : scoreSigmaXLp M ∈ nuisanceTangentSigmaX M := by
    rw [nuisanceTangentSigmaX_eq_span]; exact Submodule.subset_span rfl
  have h2 : scoreSigmaYLp M ∈ nuisanceTangentSigmaY M := by
    rw [nuisanceTangentSigmaY_eq_span]; exact Submodule.subset_span rfl
  exact (mem_nuisanceTangentSpace_iff M).mpr
    ⟨_, Submodule.smul_mem _ _ h1, _, Submodule.smul_mem _ _ h2,
      0, (nuisanceTangentMx M).zero_mem, 0, (nuisanceTangentMy M).zero_mem,
      0, (nuisanceTangentFZ M).zero_mem, by
        rw [prop3ResidualLp_eq_add M, add_zero, add_zero, add_zero]⟩

/-- `prop3ResidualLp M` is orthogonal to the covariate-density nuisance tangent subspace
$\Lambda_5$ (`nuisanceTangentFZ M`). -/
theorem prop3ResidualLp_mem_orthogonal_FZ {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    prop3ResidualLp M ∈ (nuisanceTangentFZ M)ᗮ := by
  refine (Submodule.mem_orthogonal (nuisanceTangentFZ M) (prop3ResidualLp M)).mpr fun u hu ↦ ?_
  obtain ⟨a, ham, haL2, _, rfl⟩ := (mem_nuisanceTangentFZ_iff M).mp hu
  rw [real_inner_comm, prop3ResidualLp_eq_add M, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_scoreSigmaXLp_scoreFZLp M ham haL2,
    inner_scoreSigmaYLp_scoreFZLp M ham haL2, mul_zero, mul_zero, add_zero]

private lemma integrable_bivMonomial_prop3 {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (a b : ℕ)
    (hab : a + b ≤ 4) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b) (bivariateStdGaussian ρ) := by
  have hx : MemLp (fun p : ℝ × ℝ ↦ p.1) 4 (bivariateStdGaussian ρ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (by rw [map_fst_bivariateStdGaussian]; exact memLp_id_gaussianReal 4)
  have hy : MemLp (fun p : ℝ × ℝ ↦ p.2) 4 (bivariateStdGaussian ρ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by rw [map_snd_bivariateStdGaussian hρ]; exact memLp_id_gaussianReal 4)
  have h41 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 4) (bivariateStdGaussian ρ) :=
    (hx.integrable_norm_rpow (by norm_num) (by norm_num)).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by simp [Real.norm_eq_abs])
  have h42 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 4) (bivariateStdGaussian ρ) :=
    (hy.integrable_norm_rpow (by norm_num) (by norm_num)).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ by simp [Real.norm_eq_abs])
  refine (((integrable_const (1 : ℝ)).add h41).add h42).mono' (by fun_prop)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  set m := max |p.1| |p.2|
  have hm0 : 0 ≤ m := le_trans (abs_nonneg p.1) (le_max_left _ _)
  have hmul : |p.1| ^ a * |p.2| ^ b ≤ m ^ (a + b) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) a)
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) b) (by positivity) (by positivity)
  have hm1 : m ^ (a + b) ≤ 1 + m ^ 4 := by
    rcases le_total m 1 with h | h
    · exact (pow_le_one₀ hm0 h).trans (by linarith [pow_nonneg hm0 4])
    · exact (pow_le_pow_right₀ h hab).trans (by linarith)
  have hm4 : m ^ 4 ≤ p.1 ^ 4 + p.2 ^ 4 := by
    have hpow (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rcases le_total |p.1| |p.2| with h | h
    · rw [show m = |p.2| from max_eq_right h, hpow]; linarith [show 0 ≤ p.1 ^ 4 by positivity]
    · rw [show m = |p.1| from max_eq_left h, hpow]; linarith [show 0 ≤ p.2 ^ 4 by positivity]
  change |p.1| ^ a * |p.2| ^ b ≤ (1 : ℝ) + p.1 ^ 4 + p.2 ^ 4; linarith

private lemma inner_scoreSigmaYLp_self {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    ⟪scoreSigmaYLp M, scoreSigmaYLp M⟫_ℝ = (2 - M.ρ ^ 2) / (M.σy ^ 2 * (1 - M.ρ ^ 2)) := by
  let a0 := -M.σy⁻¹
  let a2 := M.σy⁻¹ * (1 - M.ρ ^ 2)⁻¹
  let a11 := -M.σy⁻¹ * (M.ρ / (1 - M.ρ ^ 2))
  let g : ℝ × ℝ → ℝ := fun p ↦ (a0 + a2 * p.2 ^ 2 + a11 * (p.1 * p.2)) ^ 2
  have hg_m : Measurable g := by dsimp only [g]; fun_prop
  have hcongr : (fun ω ↦ (scoreSigmaYLp M) ω * (scoreSigmaYLp M) ω) =ᵐ[P]
      fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω) := by
    filter_upwards [scoreSigmaYLp_ae_eq M] with ω hω
    have hsy : scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
        a0 + a2 * M.stdEpsY ω ^ 2 + a11 * (M.stdEpsX ω * M.stdEpsY ω) := by
      have hdef : scoreSigmaY M.ρ M.σx M.σy M.mx M.my (M.X ω) (M.Y ω) (M.Z ω) =
          -M.σy⁻¹ + (1 - M.ρ ^ 2)⁻¹ * ((M.Y ω - M.my (M.Z ω)) ^ 2 / M.σy ^ 3) -
            M.ρ / (1 - M.ρ ^ 2) *
              ((M.X ω - M.mx (M.Z ω)) * (M.Y ω - M.my (M.Z ω)) / (M.σx * M.σy ^ 2)) := rfl
      rw [hdef, ← M.epsX_apply ω, ← M.epsY_apply ω, ← M.σx_mul_stdEpsX ω, ← M.σy_mul_stdEpsY ω]
      dsimp only [a0, a2, a11]; field_simp [M.σx_ne_zero, M.σy_ne_zero]; ring
    rw [hω, hsy]; dsimp only [g]; ring
  rw [L2.inner_def]
  have hinner : (∫ ω, ⟪scoreSigmaYLp M ω, scoreSigmaYLp M ω⟫_ℝ ∂P) =
      ∫ ω, g (M.stdEpsX ω, M.stdEpsY ω) ∂P := by
    refine integral_congr_ae (hcongr.mono fun ω hω ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real]; exact hω
  rw [hinner]
  change ∫ ω, (g ∘ fun ω' ↦
      ((M.X ω' - M.mx (M.Z ω')) / M.σx, (M.Y ω' - M.my (M.Z ω')) / M.σy)) ω ∂P = _
  rw [M.hasLaw_stdErr.integral_comp hg_m.aestronglyMeasurable]
  have hexp : g = fun p : ℝ × ℝ ↦
      a0 ^ 2 * (p.1 ^ 0 * p.2 ^ 0) + (2 * a0 * a2) * (p.1 ^ 0 * p.2 ^ 2) +
        (2 * a0 * a11) * (p.1 ^ 1 * p.2 ^ 1) + a2 ^ 2 * (p.1 ^ 0 * p.2 ^ 4) +
        (2 * a2 * a11) * (p.1 ^ 1 * p.2 ^ 3) + a11 ^ 2 * (p.1 ^ 2 * p.2 ^ 2) := by
    ext p; dsimp only [g]; ring
  have i1 := (integrable_bivMonomial_prop3 M.ρ_mem_Icc 0 0 (by omega)).const_mul (a0 ^ 2)
  have i2 := (integrable_bivMonomial_prop3 M.ρ_mem_Icc 0 2 (by omega)).const_mul (2 * a0 * a2)
  have i3 := (integrable_bivMonomial_prop3 M.ρ_mem_Icc 1 1 (by omega)).const_mul (2 * a0 * a11)
  have i4 := (integrable_bivMonomial_prop3 M.ρ_mem_Icc 0 4 (by omega)).const_mul (a2 ^ 2)
  have i5 := (integrable_bivMonomial_prop3 M.ρ_mem_Icc 1 3 (by omega)).const_mul (2 * a2 * a11)
  have i6 := (integrable_bivMonomial_prop3 M.ρ_mem_Icc 2 2 (by omega)).const_mul (a11 ^ 2)
  have i12 : Integrable (fun p : ℝ × ℝ ↦
      a0 ^ 2 * (p.1 ^ 0 * p.2 ^ 0) + (2 * a0 * a2) * (p.1 ^ 0 * p.2 ^ 2))
      (bivariateStdGaussian M.ρ) := i1.add i2
  have i123 : Integrable (fun p : ℝ × ℝ ↦
      a0 ^ 2 * (p.1 ^ 0 * p.2 ^ 0) + (2 * a0 * a2) * (p.1 ^ 0 * p.2 ^ 2) +
        (2 * a0 * a11) * (p.1 ^ 1 * p.2 ^ 1)) (bivariateStdGaussian M.ρ) := i12.add i3
  have i1234 : Integrable (fun p : ℝ × ℝ ↦
      a0 ^ 2 * (p.1 ^ 0 * p.2 ^ 0) + (2 * a0 * a2) * (p.1 ^ 0 * p.2 ^ 2) +
        (2 * a0 * a11) * (p.1 ^ 1 * p.2 ^ 1) + a2 ^ 2 * (p.1 ^ 0 * p.2 ^ 4))
      (bivariateStdGaussian M.ρ) := i123.add i4
  have i12345 : Integrable (fun p : ℝ × ℝ ↦
      a0 ^ 2 * (p.1 ^ 0 * p.2 ^ 0) + (2 * a0 * a2) * (p.1 ^ 0 * p.2 ^ 2) +
        (2 * a0 * a11) * (p.1 ^ 1 * p.2 ^ 1) + a2 ^ 2 * (p.1 ^ 0 * p.2 ^ 4) +
        (2 * a2 * a11) * (p.1 ^ 1 * p.2 ^ 3)) (bivariateStdGaussian M.ρ) := i1234.add i5
  rw [hexp]
  dsimp only
  rw [integral_add i12345 i6, integral_add i1234 i5, integral_add i123 i4, integral_add i12 i3,
    integral_add i1 i2]
  simp only [pow_zero, pow_one, mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul,
    integral_const_mul, integral_snd_sq_bivariateStdGaussian M.ρ_mem_Icc,
    integral_fst_mul_snd_bivariateStdGaussian,
    integral_snd_pow_four_bivariateStdGaussian M.ρ_mem_Icc,
    integral_fst_mul_snd_cube_bivariateStdGaussian M.ρ_mem_Icc,
    integral_fst_sq_mul_snd_sq_bivariateStdGaussian M.ρ_mem_Icc]
  dsimp only [a0, a2, a11]
  field_simp [M.one_sub_ρ_sq_ne_zero, M.σy_ne_zero]; ring

/-- Squared $L^2(P)$ norm of `prop3ResidualLp M`:
$E[\mathrm{prop3Residual}^2] = (1 - \rho^2)^{-2} > 0$. -/
theorem inner_prop3ResidualLp_self {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    ⟪prop3ResidualLp M, prop3ResidualLp M⟫_ℝ = (1 - M.ρ ^ 2)⁻¹ ^ 2 := by
  have hxy : ⟪scoreSigmaXLp M, scoreSigmaYLp M⟫_ℝ = -M.ρ ^ 2 / (M.σx * M.σy * (1 - M.ρ ^ 2)) :=
    (real_inner_comm _ _).trans (inner_scoreSigmaYLp_scoreSigmaXLp M)
  have hyx := inner_scoreSigmaYLp_scoreSigmaXLp M
  rw [prop3ResidualLp_eq_add M, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_scoreSigmaXLp_self M, inner_scoreSigmaYLp_self M, hxy, hyx]
  field_simp [M.σx_ne_zero, M.σy_ne_zero, M.one_sub_ρ_sq_ne_zero]; ring

/-- Disproof of the intermediate step in Proposition 3 (`semi-ci-test.tex:1179`):
for every `GANMModel M`, `prop3ResidualLp M` does NOT lie in $\Lambda_5$ (`nuisanceTangentFZ M`). -/
theorem erratum_prop3_nuisance_subspace_step {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) :
    prop3ResidualLp M ∉ nuisanceTangentFZ M := by
  intro hmem
  have hzero : ⟪prop3ResidualLp M, prop3ResidualLp M⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal (nuisanceTangentFZ M) (prop3ResidualLp M)).mp
      (prop3ResidualLp_mem_orthogonal_FZ M) (prop3ResidualLp M) hmem
  rw [inner_prop3ResidualLp_self M] at hzero
  exact pow_ne_zero 2 (inv_ne_zero M.one_sub_ρ_sq_ne_zero) hzero

/-- Concrete witness instantiation of `erratum_prop3_nuisance_subspace_step` on
`nonlinearGANMWitness` (`Model 3`). -/
theorem erratum_prop3_nuisance_subspace_step_witness :
    prop3ResidualLp (nonlinearGANMWitness zero_lt_one zero_lt_one
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)) ∉
      nuisanceTangentFZ (nonlinearGANMWitness zero_lt_one zero_lt_one
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)) :=
  erratum_prop3_nuisance_subspace_step _

end Prop3NuisanceSubspaceErratum

section Remark1BiasErratum

private lemma unique_limit_in_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {L₁ L₂ : ℝ}
    (h1 : ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |f m ω - L₁|}) atTop (𝓝 0))
    (h2 : ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |f m ω - L₂|}) atTop (𝓝 0)) :
    L₁ = L₂ := by
  by_contra hne
  let ε : ℝ := |L₁ - L₂| / 2
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) zero_lt_two
  have hsum : Tendsto (fun m : ℕ ↦
      P.real {ω | ε ≤ |f m ω - L₁|} + P.real {ω | ε ≤ |f m ω - L₂|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (h1 ε hε).add (h2 ε hε)
  have hge (m : ℕ) : 1 ≤ P.real {ω | ε ≤ |f m ω - L₁|} + P.real {ω | ε ≤ |f m ω - L₂|} := by
    have hsub : (Set.univ : Set Ω) ⊆ {ω | ε ≤ |f m ω - L₁|} ∪ {ω | ε ≤ |f m ω - L₂|} := by
      intro ω _
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have htri := abs_sub_le L₁ (f m ω) L₂
      rw [abs_sub_comm L₁ (f m ω)] at htri
      linarith [show |L₁ - L₂| = 2 * ε by dsimp only [ε]; ring]
    have hmono := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
    rwa [probReal_univ] at hmono
  have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum (Eventually.of_forall hge)
  linarith

/-- Infinite i.i.d. product measure on $\mathbb{N} \to (\mathbb{R} \times \mathbb{R}) \times
\mathbb{R}$ with bivariate standard Gaussian errors ($\rho = 1/2$) and $Z_i \sim N(0, 1)$ for
`erratum_remark_reg_bias_constant`. -/
noncomputable def remark1Measure : Measure (ℕ → (ℝ × ℝ) × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1))

instance instIsProbabilityMeasure_remark1Measure : IsProbabilityMeasure remark1Measure := by
  unfold remark1Measure; infer_instance

/-- Coordinate-0 `GANMModel` for `erratum_remark_reg_bias_constant` ($\sigma_x = \sigma_y = 1$,
$\rho = 1/2$, $m_x = m_y = 0$). -/
noncomputable def remark1GANMModel :
    GANMModel (ℕ → (ℝ × ℝ) × ℝ) ℝ remark1Measure where
  X ω := (ω 0).1.1
  Y ω := (ω 0).1.2
  Z ω := (ω 0).2
  mx _ := 0
  my _ := 0
  σx := 1
  σy := 1
  ρ := 1 / 2
  measurable_X := (measurable_fst.comp measurable_fst).comp (measurable_pi_apply 0)
  measurable_Y := (measurable_snd.comp measurable_fst).comp (measurable_pi_apply 0)
  measurable_Z := measurable_snd.comp (measurable_pi_apply 0)
  measurable_mx := measurable_const
  measurable_my := measurable_const
  σx_pos := zero_lt_one
  σy_pos := zero_lt_one
  ρ_mem_Ioo := by norm_num
  indep_err_Z := by
    have hmp : MeasurePreserving (Function.eval 0) remark1Measure
        ((bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) :=
      measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) 0
    have heq : (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ ((ω 0).1.1 - 0, (ω 0).1.2 - 0)) =
        ((Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ∘ Function.eval 0) := by
      ext ω <;> simp
    rw [heq]
    change IndepFun ((Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ∘ Function.eval 0)
      ((Prod.snd : (ℝ × ℝ) × ℝ → ℝ) ∘ Function.eval 0) remark1Measure
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      (measurable_snd.comp (measurable_pi_apply 0)).aemeasurable]
    have h1 : remark1Measure.map (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦
        (((Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ∘ Function.eval 0) ω,
          ((Prod.snd : (ℝ × ℝ) × ℝ → ℝ) ∘ Function.eval 0) ω)) =
        (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1) := hmp.map_eq
    have h2 : remark1Measure.map ((Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ∘ Function.eval 0) =
        bivariateStdGaussian (1 / 2) := by
      rw [← Measure.map_map measurable_fst (measurable_pi_apply 0), hmp.map_eq]
      simp [Measure.map_fst_prod]
    have h3 : remark1Measure.map ((Prod.snd : (ℝ × ℝ) × ℝ → ℝ) ∘ Function.eval 0) =
        gaussianReal 0 1 := by
      rw [← Measure.map_map measurable_snd (measurable_pi_apply 0), hmp.map_eq]
      simp [Measure.map_snd_prod]
    rw [h1, h2, h3]
  hasLaw_stdErr := by
    have hmp : MeasurePreserving (Function.eval 0) remark1Measure
        ((bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) :=
      measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) 0
    have heq : (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (((ω 0).1.1 - 0) / 1, ((ω 0).1.2 - 0) / 1)) =
        ((Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ∘ Function.eval 0) := by
      ext ω <;> simp
    rw [heq]
    refine ⟨(measurable_fst.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_fst (measurable_pi_apply 0), hmp.map_eq]
    simp [Measure.map_fst_prod]

/-- Disproof of all four $\mathrm{var}/\mathrm{cov}$ limit claims in Remark 1 (`rem:reg-bias`,
`semi-ci-test.tex:579-586`) when $E[\delta_x(\mathbf{Z})] \neq 0$ or
$E[\delta_y(\mathbf{Z})] \neq 0$: on `remark1GANMModel` ($\sigma_x = \sigma_y = 1$,
$\rho = 1/2$, $m_x = m_y = 0$) with constant estimators $\hat m_{x1} = \hat m_{y1} = 1$, we have
$\mathrm{var}(\delta_x) = \mathrm{var}(\delta_y) = \mathrm{cov}(\delta_x, \delta_y) = 0$, whereas
the four statistics converge in probability to $2, 2, 3/2, 3/4$ (`remark_reg_bias`) rather than
$1, 1, 1/2, 1/2$. -/
theorem erratum_remark_reg_bias_constant :
    let M := remark1GANMModel
    let X : ℕ → (ℕ → (ℝ × ℝ) × ℝ) → ℝ := fun i ω ↦ (ω i).1.1
    let Y : ℕ → (ℕ → (ℝ × ℝ) × ℝ) → ℝ := fun i ω ↦ (ω i).1.2
    let Z : ℕ → (ℕ → (ℝ × ℝ) × ℝ) → ℝ := fun i ω ↦ (ω i).2
    let P := remark1Measure
    let gx1 : ℕ → Unit → ℝ → ℝ := fun _ _ _ ↦ 1
    let gy1 : ℕ → Unit → ℝ → ℝ := fun _ _ _ ↦ 1
    let T1 : ℕ → (ℕ → (ℝ × ℝ) × ℝ) → Unit := fun _ _ ↦ ()
    let δx : ℝ → ℝ := fun z ↦ 1 - M.mx z
    let δy : ℝ → ℝ := fun z ↦ 1 - M.my z
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatX2Sq m m X Z (fun ω ↦ gx1 m (T1 m ω)) ω - 2|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatY2Sq m m Y Z (fun ω ↦ gy1 m (T1 m ω)) ω - 2|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatXY2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω - 3 / 2|})
      atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |rhoHat2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω - 3 / 4|})
      atTop (𝓝 0)) ∧
    ¬ (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatX2Sq m m X Z (fun ω ↦ gx1 m (T1 m ω)) ω -
        (M.σx ^ 2 + Var[fun ω ↦ δx (M.Z ω); P])|}) atTop (𝓝 0)) ∧
    ¬ (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatY2Sq m m Y Z (fun ω ↦ gy1 m (T1 m ω)) ω -
        (M.σy ^ 2 + Var[fun ω ↦ δy (M.Z ω); P])|}) atTop (𝓝 0)) ∧
    ¬ (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatXY2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω -
        (M.ρ * M.σx * M.σy + cov[fun ω ↦ δx (M.Z ω), fun ω ↦ δy (M.Z ω); P])|})
      atTop (𝓝 0)) ∧
    ¬ (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |rhoHat2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω -
        (M.ρ * M.σx * M.σy + cov[fun ω ↦ δx (M.Z ω), fun ω ↦ δy (M.Z ω); P]) /
          (Real.sqrt (M.σx ^ 2 + Var[fun ω ↦ δx (M.Z ω); P]) *
            Real.sqrt (M.σy ^ 2 + Var[fun ω ↦ δy (M.Z ω); P]))|}) atTop (𝓝 0)) := by
  intro M X Y Z P gx1 gy1 T1 δx δy
  have hX : ∀ i, Measurable (X i) := fun i ↦
    (measurable_fst.comp measurable_fst).comp (measurable_pi_apply i)
  have hY : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_snd.comp measurable_fst).comp (measurable_pi_apply i)
  have hZ : ∀ i, Measurable (Z i) := fun i ↦
    measurable_snd.comp (measurable_pi_apply i)
  let f : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1.1, p.1.2, p.2)
  have hf : Measurable f := by fun_prop
  have hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P := by
    intro i
    have hmpi : MeasurePreserving (Function.eval i) P
        ((bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) :=
      measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) i
    have hmp0 : MeasurePreserving (Function.eval 0) P
        ((bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) :=
      measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) 0
    refine ⟨((hX i).prodMk ((hY i).prodMk (hZ i))).aemeasurable,
      (M.measurable_X.prodMk (M.measurable_Y.prodMk M.measurable_Z)).aemeasurable, ?_⟩
    have h1 : (fun ω ↦ (X i ω, Y i ω, Z i ω)) = f ∘ Function.eval i := rfl
    have h2 : (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) = f ∘ Function.eval 0 := by
      ext ω <;> rfl
    rw [h1, h2, ← Measure.map_map hf (measurable_pi_apply i),
      ← Measure.map_map hf (measurable_pi_apply 0), hmpi.map_eq, hmp0.map_eq]
  have hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P :=
    iIndepFun_infinitePi (fun _ : ℕ ↦ hf)
  have hMσx : M.σx = 1 := rfl
  have hMσy : M.σy = 1 := rfl
  have hMρ : M.ρ = 1 / 2 := rfl
  have hmx0 : ∀ z, M.mx z = 0 := fun _ ↦ rfl
  have hmy0 : ∀ z, M.my z = 0 := fun _ ↦ rfl
  have hrb := remark_reg_bias M hX hY hZ hid hiid (T1 := T1) (fun _ ↦ measurable_const)
    (gx1 := gx1) (gy1 := gy1) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (mxStar := fun _ ↦ (1 : ℝ)) (myStar := fun _ ↦ (1 : ℝ))
    measurable_const measurable_const
    (fun _ _ ↦ by dsimp only [gx1]; simp only [sub_self]; exact integrable_const _)
    (fun _ _ ↦ by dsimp only [gy1]; simp only [sub_self]; exact integrable_const _)
    (fun _ ↦ indepFun_const_left () _)
    (by simpa only [hmx0, sub_zero] using memLp_const (1 : ℝ))
    (by simpa only [hmy0, sub_zero] using memLp_const (1 : ℝ))
    (fun δ hδ ↦ by
      have hemp (m : ℕ) : {ω : ℕ → (ℝ × ℝ) × ℝ |
          δ ≤ Real.sqrt (∫ z, (gx1 m (T1 m ω) z - 1) ^ 2 ∂(remark1Measure.map M.Z))} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, gx1,
          sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
          Real.sqrt_zero]
        exact hδ
      have hfn : (fun m : ℕ ↦ remark1Measure.real {ω |
          δ ≤ Real.sqrt (∫ z, (gx1 m (T1 m ω) z - 1) ^ 2 ∂(remark1Measure.map M.Z))}) =
          fun _ ↦ 0 := funext fun m ↦ by rw [hemp m, measureReal_empty]
      rw [hfn]
      exact tendsto_const_nhds)
    (fun δ hδ ↦ by
      have hemp (m : ℕ) : {ω : ℕ → (ℝ × ℝ) × ℝ |
          δ ≤ Real.sqrt (∫ z, (gy1 m (T1 m ω) z - 1) ^ 2 ∂(remark1Measure.map M.Z))} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, gy1,
          sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
          Real.sqrt_zero]
        exact hδ
      have hfn : (fun m : ℕ ↦ remark1Measure.real {ω |
          δ ≤ Real.sqrt (∫ z, (gy1 m (T1 m ω) z - 1) ^ 2 ∂(remark1Measure.map M.Z))}) =
          fun _ ↦ 0 := funext fun m ↦ by rw [hemp m, measureReal_empty]
      rw [hfn]
      exact tendsto_const_nhds)
  have hδx_eq : (fun ω ↦ δx (M.Z ω)) = fun _ ↦ (1 : ℝ) := by
    ext ω; dsimp only [δx]; rw [hmx0]; norm_num
  have hδy_eq : (fun ω ↦ δy (M.Z ω)) = fun _ ↦ (1 : ℝ) := by
    ext ω; dsimp only [δy]; rw [hmy0]; norm_num
  have hvar_x : Var[fun ω ↦ δx (M.Z ω); P] = 0 := by
    rw [hδx_eq, variance_eq_sub (memLp_const 1)]; norm_num
  have hvar_y : Var[fun ω ↦ δy (M.Z ω); P] = 0 := by
    rw [hδy_eq, variance_eq_sub (memLp_const 1)]; norm_num
  have hcov_xy : cov[fun ω ↦ δx (M.Z ω), fun ω ↦ δy (M.Z ω); P] = 0 := by
    rw [hδx_eq]; exact covariance_const_left _
  have hLx_val : M.σx ^ 2 + ∫ ω, (1 - M.mx (M.Z ω)) ^ 2 ∂remark1Measure = 2 := by
    simp only [hMσx, hmx0, sub_zero, one_pow, integral_const, probReal_univ, smul_eq_mul,
      mul_one]; norm_num
  have hLy_val : M.σy ^ 2 + ∫ ω, (1 - M.my (M.Z ω)) ^ 2 ∂remark1Measure = 2 := by
    simp only [hMσy, hmy0, sub_zero, one_pow, integral_const, probReal_univ, smul_eq_mul,
      mul_one]; norm_num
  have hLxy_val :
      M.ρ * M.σx * M.σy + ∫ ω, (1 - M.mx (M.Z ω)) * (1 - M.my (M.Z ω)) ∂remark1Measure =
      3 / 2 := by
    simp only [hMρ, hMσx, hMσy, hmx0, hmy0, sub_zero, mul_one, integral_const, probReal_univ,
      smul_eq_mul]; norm_num
  have hLratio_val : (3 / 2 : ℝ) / (Real.sqrt 2 * Real.sqrt 2) = 3 / 4 := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hl1 : ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatX2Sq m m X Z (fun ω ↦ gx1 m (T1 m ω)) ω - 2|}) atTop (𝓝 0) := by
    simpa only [P, hLx_val] using hrb.1
  have hl2 : ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatY2Sq m m Y Z (fun ω ↦ gy1 m (T1 m ω)) ω - 2|}) atTop (𝓝 0) := by
    simpa only [P, hLy_val] using hrb.2.1
  have hl3 : ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatXY2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω - 3 / 2|})
      atTop (𝓝 0) := by
    simpa only [P, hLxy_val] using hrb.2.2.1
  have hl4 : ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |rhoHat2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω - 3 / 4|})
      atTop (𝓝 0) := by
    simpa only [P, hLx_val, hLy_val, hLxy_val, hLratio_val] using hrb.2.2.2.1
  refine ⟨hl1, hl2, hl3, hl4, ?_, ?_, ?_, ?_⟩
  · intro hbad
    have heq := unique_limit_in_prob hl1 hbad
    rw [hvar_x, hMσx] at heq; norm_num at heq
  · intro hbad
    have heq := unique_limit_in_prob hl2 hbad
    rw [hvar_y, hMσy] at heq; norm_num at heq
  · intro hbad
    have heq := unique_limit_in_prob hl3 hbad
    rw [hcov_xy, hMρ, hMσx, hMσy] at heq; norm_num at heq
  · intro hbad
    have heq := unique_limit_in_prob hl4 hbad
    rw [hvar_x, hvar_y, hcov_xy, hMρ, hMσx, hMσy] at heq; norm_num at heq

end Remark1BiasErratum

section EndToEndModel3Witness

/-- Single-observation joint law of the nonlinear Model 3 witness with $\sigma_x = \sigma_y = 1$
and error correlation $\rho$. -/
noncomputable def model3CoordMeasure (ρ : ℝ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (bivariateStdGaussian ρ).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

instance instIsProbabilityMeasure_model3CoordMeasure (ρ : ℝ) :
    IsProbabilityMeasure (model3CoordMeasure ρ) := by
  unfold model3CoordMeasure; infer_instance

/-- Infinite i.i.d. product measure on $\mathbb{N} \to (\mathbb{R} \times \mathbb{R}) \times
(\mathbb{R} \times \mathbb{R})$ for the nonlinear Model 3 witness. -/
noncomputable def model3ProcessMeasure (ρ : ℝ) : Measure (ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :=
  Measure.infinitePi (fun _ : ℕ ↦ model3CoordMeasure ρ)

instance instIsProbabilityMeasure_model3ProcessMeasure (ρ : ℝ) :
    IsProbabilityMeasure (model3ProcessMeasure ρ) := by
  unfold model3ProcessMeasure; infer_instance

/-- $i$-th response observation $X_i(\omega) = m_x(\mathbf{Z}_i) + \epsilon_{xi}$ of the Model 3
i.i.d. process. -/
@[expose] noncomputable def model3ProcX (i : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  model3Mx (ω i).2 + (ω i).1.1

/-- $i$-th response observation $Y_i(\omega) = m_y(\mathbf{Z}_i) + \epsilon_{yi}$ of the Model 3
i.i.d. process. -/
@[expose] noncomputable def model3ProcY (i : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  model3My (ω i).2 + (ω i).1.2

/-- $i$-th covariate vector $\mathbf{Z}_i(\omega)$ of the Model 3 i.i.d. process. -/
@[expose] def model3ProcZ (i : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ := (ω i).2

@[simp] theorem model3ProcX_apply (i : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    model3ProcX i ω = model3Mx (ω i).2 + (ω i).1.1 := rfl

@[simp] theorem model3ProcY_apply (i : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    model3ProcY i ω = model3My (ω i).2 + (ω i).1.2 := rfl

@[simp] theorem model3ProcZ_apply (i : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    model3ProcZ i ω = (ω i).2 := rfl

private lemma measurable_model3ProcX (i : ℕ) : Measurable (model3ProcX i) := by
  have heq : model3ProcX i = fun ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ) ↦
      (Real.sin (2 * Real.pi * (ω i).2.1) + 4 * ((ω i).2.2 - 1 / 2) ^ 2) + (ω i).1.1 := rfl
  rw [heq]; fun_prop

private lemma measurable_model3ProcY (i : ℕ) : Measurable (model3ProcY i) := by
  have heq : model3ProcY i = fun ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ) ↦
      (Real.cos (4 * Real.pi * (ω i).2.1) + 4 * ((ω i).2.2 - 1 / 2) ^ 2) + (ω i).1.2 := rfl
  rw [heq]; fun_prop

private lemma measurable_model3ProcZ (i : ℕ) : Measurable (model3ProcZ i) :=
  measurable_snd.comp (measurable_pi_apply i)

/-- Coordinate-0 `GANMModel` for the i.i.d. nonlinear Model 3 process (`sec:simulation`) with
$\sigma_x = \sigma_y = 1$ and $\rho \in (-1, 1)$. -/
noncomputable def model3ProcessGANM {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    GANMModel (ℕ → (ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ) (model3ProcessMeasure ρ) where
  X := model3ProcX 0
  Y := model3ProcY 0
  Z := model3ProcZ 0
  mx := model3Mx
  my := model3My
  σx := 1
  σy := 1
  ρ := ρ
  measurable_X := measurable_model3ProcX 0
  measurable_Y := measurable_model3ProcY 0
  measurable_Z := measurable_model3ProcZ 0
  measurable_mx := (nonlinearGANMWitness zero_lt_one zero_lt_one hρ).measurable_mx
  measurable_my := (nonlinearGANMWitness zero_lt_one zero_lt_one hρ).measurable_my
  σx_pos := zero_lt_one
  σy_pos := zero_lt_one
  ρ_mem_Ioo := hρ
  indep_err_Z := by
    have hmp : MeasurePreserving (Function.eval 0) (model3ProcessMeasure ρ)
        (model3CoordMeasure ρ) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ model3CoordMeasure ρ) 0
    have heq : (fun ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ) ↦
        (model3ProcX 0 ω - model3Mx (model3ProcZ 0 ω),
          model3ProcY 0 ω - model3My (model3ProcZ 0 ω))) =
        ((Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ Function.eval 0) := by
      ext ω <;> simp
    rw [heq]
    change IndepFun ((Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ Function.eval 0)
      ((Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ Function.eval 0) (model3ProcessMeasure ρ)
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      (measurable_snd.comp (measurable_pi_apply 0)).aemeasurable]
    have h1 : (model3ProcessMeasure ρ).map (fun ω ↦
        (((Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ Function.eval 0) ω,
          ((Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ Function.eval 0) ω)) =
        model3CoordMeasure ρ := hmp.map_eq
    have h2 : (model3ProcessMeasure ρ).map
        ((Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ Function.eval 0) =
        bivariateStdGaussian ρ := by
      rw [← Measure.map_map measurable_fst (measurable_pi_apply 0), hmp.map_eq]
      simp [model3CoordMeasure, Measure.map_fst_prod]
    have h3 : (model3ProcessMeasure ρ).map
        ((Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ Function.eval 0) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [← Measure.map_map measurable_snd (measurable_pi_apply 0), hmp.map_eq]
      simp [model3CoordMeasure, Measure.map_snd_prod]
    rw [h1, h2, h3]; rfl
  hasLaw_stdErr := by
    have hmp : MeasurePreserving (Function.eval 0) (model3ProcessMeasure ρ)
        (model3CoordMeasure ρ) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ model3CoordMeasure ρ) 0
    have heq : (fun ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((model3ProcX 0 ω - model3Mx (model3ProcZ 0 ω)) / 1,
          (model3ProcY 0 ω - model3My (model3ProcZ 0 ω)) / 1)) =
        ((Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) ∘ Function.eval 0) := by
      ext ω <;> simp
    rw [heq]
    refine ⟨(measurable_fst.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_fst (measurable_pi_apply 0), hmp.map_eq]
    simp [model3CoordMeasure, Measure.map_fst_prod]

@[simp] theorem model3ProcessGANM_mx {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (model3ProcessGANM hρ).mx = model3Mx := by rw [model3ProcessGANM]

@[simp] theorem model3ProcessGANM_my {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (model3ProcessGANM hρ).my = model3My := by rw [model3ProcessGANM]

@[simp] theorem model3ProcessGANM_ρ {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (model3ProcessGANM hρ).ρ = ρ := by rw [model3ProcessGANM]

@[simp] theorem model3ProcessGANM_X {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (model3ProcessGANM hρ).X = model3ProcX 0 := by rw [model3ProcessGANM]

@[simp] theorem model3ProcessGANM_Y {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (model3ProcessGANM hρ).Y = model3ProcY 0 := by rw [model3ProcessGANM]

@[simp] theorem model3ProcessGANM_Z {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (model3ProcessGANM hρ).Z = model3ProcZ 0 := by rw [model3ProcessGANM]

/-- Sample-dependent first-fold residual mean nuisance estimator $(T_1)_m(\omega) \in
\mathbb{R} \times \mathbb{R}$ computed from fold 1 ($\{0, \dots, m - 1\}$). -/
@[expose] noncomputable def foldResidualMean1 (m : ℕ)
    (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (model3ProcX i ω - model3Mx (model3ProcZ i ω)),
    (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (model3ProcY i ω - model3My (model3ProcZ i ω)))

/-- Sample-dependent second-fold residual mean nuisance estimator $(T_2)_m(\omega) \in
\mathbb{R} \times \mathbb{R}$ computed from fold 2 ($\{m, \dots, 2m - 1\}$). -/
@[expose] noncomputable def foldResidualMean2 (m : ℕ)
    (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  ((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (model3ProcX i ω - model3Mx (model3ProcZ i ω)),
    (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (model3ProcY i ω - model3My (model3ProcZ i ω)))

@[simp] theorem foldResidualMean1_apply (m : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    foldResidualMean1 m ω =
      ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (ω i).1.1,
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (ω i).1.2) := by
  simp [foldResidualMean1]

@[simp] theorem foldResidualMean2_apply (m : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    foldResidualMean2 m ω =
      ((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (ω i).1.1,
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (ω i).1.2) := by
  simp [foldResidualMean2]

/-- Cross-fitted regression estimator for $m_x$ using fold residual mean shift $t_1$. -/
@[expose] noncomputable def model3EstGx (_ : ℕ) (t : ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  model3Mx z + t.1

/-- Cross-fitted regression estimator for $m_y$ using fold residual mean shift $t_2$. -/
@[expose] noncomputable def model3EstGy (_ : ℕ) (t : ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  model3My z + t.2

@[simp] theorem model3EstGx_apply (m : ℕ) (t z : ℝ × ℝ) :
    model3EstGx m t z = model3Mx z + t.1 := rfl

@[simp] theorem model3EstGy_apply (m : ℕ) (t z : ℝ × ℝ) :
    model3EstGy m t z = model3My z + t.2 := rfl

private lemma integrable_finset_sum_w {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_w {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_w s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma fold_avg_chebyshev {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (fstComp : Bool)
    {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 < c) :
    (model3ProcessMeasure ρ).real {ω | c ≤ |(s.card : ℝ)⁻¹ *
      ∑ i ∈ s, if fstComp then (ω i).1.1 else (ω i).1.2|} ≤ 1 / ((s.card : ℝ) * c ^ 2) := by
  let proj : (ℝ × ℝ) → ℝ := if fstComp then Prod.fst else Prod.snd
  have hproj : Measurable proj := by cases fstComp <;> dsimp only [proj] <;> fun_prop
  let ξ : ℕ → (ℕ → (ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun i ω ↦ proj (ω i).1
  have hind : iIndepFun ξ (model3ProcessMeasure ρ) :=
    iIndepFun_infinitePi (fun _ : ℕ ↦ hproj.comp measurable_fst)
  have hlaw (i : ℕ) : HasLaw (ξ i) (gaussianReal 0 1) (model3ProcessMeasure ρ) := by
    have hmp : MeasurePreserving (Function.eval i) (model3ProcessMeasure ρ)
        (model3CoordMeasure ρ) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ model3CoordMeasure ρ) i
    refine ⟨(hproj.comp (measurable_fst.comp (measurable_pi_apply i))).aemeasurable, ?_⟩
    have heq : ξ i = (proj ∘ Prod.fst) ∘ Function.eval i := rfl
    rw [heq, ← Measure.map_map (hproj.comp measurable_fst) (measurable_pi_apply i), hmp.map_eq,
      ← Measure.map_map hproj measurable_fst]
    simp only [model3CoordMeasure, Measure.map_fst_prod, measure_univ, one_smul]
    cases fstComp
    · exact map_snd_bivariateStdGaussian (Set.Ioo_subset_Icc_self hρ)
    · exact map_fst_bivariateStdGaussian ρ
  have hLp (i : ℕ) : MemLp (ξ i) 2 (model3ProcessMeasure ρ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hlaw i).aemeasurable).mp
      (by rw [(hlaw i).map_eq]; exact memLp_id_gaussianReal 2)
  have hmean (i : ℕ) : ∫ ω, ξ i ω ∂(model3ProcessMeasure ρ) = 0 := by
    change ∫ ω, (id ∘ ξ i) ω ∂(model3ProcessMeasure ρ) = 0
    rw [(hlaw i).integral_comp aestronglyMeasurable_id]
    exact integral_id_gaussianReal
  have hvar (i : ℕ) : Var[ξ i; model3ProcessMeasure ρ] = 1 := by
    change Var[id ∘ ξ i; model3ProcessMeasure ρ] = 1
    rw [← variance_map aemeasurable_id (hlaw i).aemeasurable, (hlaw i).map_eq,
      variance_id_gaussianReal]
    norm_num
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let A : (ℕ → (ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ξ i ω
  have hA_Lp : MemLp A 2 (model3ProcessMeasure ρ) := by
    have hsum_Lp : ∀ t : Finset ℕ, MemLp (fun ω ↦ ∑ i ∈ t, ξ i ω) 2 (model3ProcessMeasure ρ) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hLp a).add ih
    exact (hsum_Lp s).const_mul (s.card : ℝ)⁻¹
  have hA_mean : ∫ ω, A ω ∂(model3ProcessMeasure ρ) = 0 := by
    change ∫ ω, (s.card : ℝ)⁻¹ * ∑ i ∈ s, ξ i ω ∂(model3ProcessMeasure ρ) = 0
    rw [integral_const_mul, integral_finset_sum_w s fun i _ ↦ (hLp i).integrable one_le_two]
    simp [hmean]
  have hsum_var : Var[fun ω ↦ ∑ i ∈ s, ξ i ω; model3ProcessMeasure ρ] = (s.card : ℝ) := by
    rw [variance_fun_sum' fun i _ ↦ hLp i]
    have hterm : ∀ i ∈ s, ∑ j ∈ s, cov[ξ i, ξ j; model3ProcessMeasure ρ] = 1 := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hLp i).aemeasurable]; exact hvar i
      · intro j _ hji; exact (hind.indepFun hji.symm).covariance_eq_zero (hLp i) (hLp j)
      · intro hi'; exact absurd hi hi'
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hA_var : Var[A; model3ProcessMeasure ρ] = ((s.card : ℝ))⁻¹ := by
    change Var[fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ξ i ω; model3ProcessMeasure ρ] = _
    rw [variance_const_mul, hsum_var]
    field_simp [hcard_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hA_Lp hc
  rw [hA_mean, hA_var] at hcheb
  simp_rw [sub_zero] at hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hreal
  have hset_eq : {ω | c ≤ |A ω|} = {ω | c ≤ |(s.card : ℝ)⁻¹ *
      ∑ i ∈ s, if fstComp then (ω i).1.1 else (ω i).1.2|} := by
    ext ω; dsimp only [A, ξ, proj]; cases fstComp <;> rfl
  rw [hset_eq] at hreal
  refine hreal.trans_eq ?_
  field_simp [hcard_pos.ne']

private lemma model3_op_quarter_rate {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (fstComp : Bool)
    {s : ℕ → Finset ℕ} (hs_card : ∀ m, (s m).card = m) :
    ∀ δ > 0, Tendsto (fun m : ℕ ↦ (model3ProcessMeasure ρ).real {ω | δ ≤
      (m : ℝ) ^ ((1 : ℝ) / 4) * |(m : ℝ)⁻¹ * ∑ i ∈ s m,
        if fstComp then (ω i).1.1 else (ω i).1.2|}) atTop (𝓝 0) := by
  intro δ hδ
  have hlim : Tendsto (fun m : ℕ ↦ (δ ^ 2 * Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hδ) hsqrt)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hs_ne : (s m).Nonempty := Finset.card_pos.mp (by rw [hs_card m]; exact hm)
  have hrpow_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hm_pos _
  have hc_pos : 0 < δ / (m : ℝ) ^ ((1 : ℝ) / 4) := div_pos hδ hrpow_pos
  have hcheb := fold_avg_chebyshev hρ fstComp hs_ne hc_pos
  rw [hs_card m] at hcheb
  have hset : {ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ) | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      |(m : ℝ)⁻¹ * ∑ i ∈ s m, if fstComp then (ω i).1.1 else (ω i).1.2|} =
      {ω | δ / (m : ℝ) ^ ((1 : ℝ) / 4) ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ s m, if fstComp then (ω i).1.1 else (ω i).1.2|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ((div_le_iff₀ hrpow_pos).trans (by rw [mul_comm])).symm
  rw [hset]
  refine hcheb.trans_eq ?_
  have hsq : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 4)),
      ← Real.rpow_mul hm_pos.le]
    norm_num
  field_simp [hm_ne, hrpow_pos.ne', hδ.ne']
  rw [hsq, Real.mul_self_sqrt hm_pos.le]

private lemma model3_op_sqrt_rate {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (fstComp : Bool)
    {s : ℕ → Finset ℕ} (hs_card : ∀ m, (s m).card = m) :
    ∀ ε > 0, ∃ K > 0, ∀ᶠ m : ℕ in atTop,
      (model3ProcessMeasure ρ).real {ω | K < Real.sqrt (m : ℝ) *
        |(m : ℝ)⁻¹ * ∑ i ∈ s m, if fstComp then (ω i).1.1 else (ω i).1.2|} ≤ ε := by
  intro ε hε
  let K : ℝ := Real.sqrt (1 / ε) + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hs_ne : (s m).Nonempty := Finset.card_pos.mp (by rw [hs_card m]; exact hm)
  have hmono : (model3ProcessMeasure ρ).real {ω | K < Real.sqrt (m : ℝ) *
        |(m : ℝ)⁻¹ * ∑ i ∈ s m, if fstComp then (ω i).1.1 else (ω i).1.2|} ≤
      (model3ProcessMeasure ρ).real {ω | K / Real.sqrt (m : ℝ) ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ s m, if fstComp then (ω i).1.1 else (ω i).1.2|} := by
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (div_le_iff₀ hsqrt_pos).mpr (by linarith)
  have hcheb := fold_avg_chebyshev hρ fstComp hs_ne (div_pos hK_pos hsqrt_pos)
  rw [hs_card m] at hcheb
  have heq : 1 / ((m : ℝ) * (K / Real.sqrt (m : ℝ)) ^ 2) = 1 / K ^ 2 := by
    rw [div_pow, Real.sq_sqrt hm_pos.le]
    field_simp [hm_ne, hK_pos.ne']
  have hK2 : 1 / K ^ 2 ≤ ε := by
    have hlt : 1 / ε < K ^ 2 := by
      have h1 : Real.sqrt (1 / ε) < K := by dsimp only [K]; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h2
    exact (div_le_iff₀ (sq_pos_of_pos hK_pos)).mpr (by
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp [hε.ne']
        _ ≤ ε * K ^ 2 := mul_le_mul_of_nonneg_left hlt.le hε.le)
  exact hmono.trans ((hcheb.trans_eq heq).trans hK2)

private lemma model3Proc_identDistrib {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (i : ℕ) :
    IdentDistrib (fun ω ↦ (model3ProcX i ω, model3ProcY i ω, model3ProcZ i ω))
      (fun ω ↦ ((model3ProcessGANM hρ).X ω, (model3ProcessGANM hρ).Y ω,
        (model3ProcessGANM hρ).Z ω))
      (model3ProcessMeasure ρ) (model3ProcessMeasure ρ) := by
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ × (ℝ × ℝ) :=
    fun p ↦ (model3Mx p.2 + p.1.1, model3My p.2 + p.1.2, p.2)
  have hf : Measurable f := by
    have hfeq : f = fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((Real.sin (2 * Real.pi * p.2.1) + 4 * (p.2.2 - 1 / 2) ^ 2) + p.1.1,
         (Real.cos (4 * Real.pi * p.2.1) + 4 * (p.2.2 - 1 / 2) ^ 2) + p.1.2, p.2) := rfl
    rw [hfeq]; fun_prop
  have hmpi : MeasurePreserving (Function.eval i) (model3ProcessMeasure ρ)
      (model3CoordMeasure ρ) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ model3CoordMeasure ρ) i
  have hmp0 : MeasurePreserving (Function.eval 0) (model3ProcessMeasure ρ)
      (model3CoordMeasure ρ) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ model3CoordMeasure ρ) 0
  refine ⟨((measurable_model3ProcX i).prodMk
      ((measurable_model3ProcY i).prodMk (measurable_model3ProcZ i))).aemeasurable,
    ((model3ProcessGANM hρ).measurable_X.prodMk
      ((model3ProcessGANM hρ).measurable_Y.prodMk
        (model3ProcessGANM hρ).measurable_Z)).aemeasurable, ?_⟩
  have h1 : (fun ω ↦ (model3ProcX i ω, model3ProcY i ω, model3ProcZ i ω)) =
      f ∘ Function.eval i := rfl
  have h2 : (fun ω ↦ ((model3ProcessGANM hρ).X ω, (model3ProcessGANM hρ).Y ω,
      (model3ProcessGANM hρ).Z ω)) = f ∘ Function.eval 0 := rfl
  rw [h1, h2, ← Measure.map_map hf (measurable_pi_apply i),
    ← Measure.map_map hf (measurable_pi_apply 0), hmpi.map_eq, hmp0.map_eq]

private lemma model3Proc_iIndepFun (ρ : ℝ) :
    iIndepFun (fun i ω ↦ (model3ProcX i ω, model3ProcY i ω, model3ProcZ i ω))
      (model3ProcessMeasure ρ) := by
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ × (ℝ × ℝ) :=
    fun p ↦ (model3Mx p.2 + p.1.1, model3My p.2 + p.1.2, p.2)
  have hf : Measurable f := by
    have hfeq : f = fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((Real.sin (2 * Real.pi * p.2.1) + 4 * (p.2.2 - 1 / 2) ^ 2) + p.1.1,
         (Real.cos (4 * Real.pi * p.2.1) + 4 * (p.2.2 - 1 / 2) ^ 2) + p.1.2, p.2) := rfl
    rw [hfeq]; fun_prop
  exact iIndepFun_infinitePi (fun _ : ℕ ↦ hf)

private lemma measurable_foldResidualMean1 (m : ℕ) : Measurable (foldResidualMean1 m) := by
  have heq : foldResidualMean1 m = fun ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (ω i).1.1,
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (ω i).1.2) := by
    ext ω <;> simp [foldResidualMean1_apply]
  rw [heq]
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i)))).prodMk
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i))))

private lemma measurable_foldResidualMean2 (m : ℕ) : Measurable (foldResidualMean2 m) := by
  have heq : foldResidualMean2 m = fun ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (ω i).1.1,
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (ω i).1.2) := by
    ext ω <;> simp [foldResidualMean2_apply]
  rw [heq]
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i)))).prodMk
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i))))

private lemma measurable_model3EstGx (m : ℕ) : Measurable (Function.uncurry (model3EstGx m)) := by
  have heq : Function.uncurry (model3EstGx m) = fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (Real.sin (2 * Real.pi * q.2.1) + 4 * (q.2.2 - 1 / 2) ^ 2) + q.1.1 := rfl
  rw [heq]; fun_prop

private lemma measurable_model3EstGy (m : ℕ) : Measurable (Function.uncurry (model3EstGy m)) := by
  have heq : Function.uncurry (model3EstGy m) = fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (Real.cos (4 * Real.pi * q.2.1) + 4 * (q.2.2 - 1 / 2) ^ 2) + q.1.2 := rfl
  rw [heq]; fun_prop

private lemma indepFun_foldResidualMean1 (ρ : ℝ) (m : ℕ) :
    IndepFun (foldResidualMean1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦
        (model3ProcX k ω, model3ProcY k ω, model3ProcZ k ω))
      (model3ProcessMeasure ρ) := by
  have hind_coord : iIndepFun (fun (i : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) ↦ ω i)
      (model3ProcessMeasure ρ) :=
    iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m (m + m)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hi := hind_coord.indepFun_finset (Finset.range m) (Finset.Ico m (m + m))
    hdisj measurable_pi_apply
  let φ₁ : (↥(Finset.range m) → (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ := fun u ↦
    ((m : ℝ)⁻¹ * ∑ i : Finset.range m, (u i).1.1,
      (m : ℝ)⁻¹ * ∑ i : Finset.range m, (u i).1.2)
  let φ₂ : (↥(Finset.Ico m (m + m)) → (ℝ × ℝ) × (ℝ × ℝ)) →
      (↥(Finset.Ico m (m + m)) → ℝ × ℝ × (ℝ × ℝ)) := fun u k ↦
    (model3Mx (u k).2 + (u k).1.1, model3My (u k).2 + (u k).1.2, (u k).2)
  have hφ₁ : Measurable φ₁ :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i)))).prodMk
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i))))
  have hφ₂ : Measurable φ₂ := Measurable.of_eval fun k ↦ by
    have hkeq : (fun u : ↥(Finset.Ico m (m + m)) → (ℝ × ℝ) × (ℝ × ℝ) ↦ φ₂ u k) = fun u ↦
        ((Real.sin (2 * Real.pi * (u k).2.1) + 4 * ((u k).2.2 - 1 / 2) ^ 2) + (u k).1.1,
         (Real.cos (4 * Real.pi * (u k).2.1) + 4 * ((u k).2.2 - 1 / 2) ^ 2) + (u k).1.2,
         (u k).2) := rfl
    rw [hkeq]; fun_prop
  have h1eq : foldResidualMean1 m = φ₁ ∘ fun ω (i : Finset.range m) ↦ ω ↑i := by
    ext ω <;>
    · simp only [Function.comp_apply, foldResidualMean1_apply, φ₁]
      rw [← Finset.sum_coe_sort (Finset.range m)]
  have h2eq : (fun ω (k : Finset.Ico m (m + m)) ↦
      (model3ProcX k ω, model3ProcY k ω, model3ProcZ k ω)) =
      φ₂ ∘ fun ω (k : Finset.Ico m (m + m)) ↦ ω ↑k := rfl
  rw [h1eq, h2eq]
  exact hi.comp hφ₁ hφ₂

private lemma indepFun_foldResidualMean2 (ρ : ℝ) (m : ℕ) :
    IndepFun (foldResidualMean2 m)
      (fun ω (k : Finset.range m) ↦
        (model3ProcX k ω, model3ProcY k ω, model3ProcZ k ω))
      (model3ProcessMeasure ρ) := by
  have hind_coord : iIndepFun (fun (i : ℕ) (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) ↦ ω i)
      (model3ProcessMeasure ρ) :=
    iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)
  have hdisj : Disjoint (Finset.Ico m (m + m)) (Finset.range m) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_range] at h1 h2; omega
  have hi := hind_coord.indepFun_finset (Finset.Ico m (m + m)) (Finset.range m)
    hdisj measurable_pi_apply
  let φ₁ : (↥(Finset.Ico m (m + m)) → (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ := fun u ↦
    ((m : ℝ)⁻¹ * ∑ i : Finset.Ico m (m + m), (u i).1.1,
      (m : ℝ)⁻¹ * ∑ i : Finset.Ico m (m + m), (u i).1.2)
  let φ₂ : (↥(Finset.range m) → (ℝ × ℝ) × (ℝ × ℝ)) →
      (↥(Finset.range m) → ℝ × ℝ × (ℝ × ℝ)) := fun u k ↦
    (model3Mx (u k).2 + (u k).1.1, model3My (u k).2 + (u k).1.2, (u k).2)
  have hφ₁ : Measurable φ₁ :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i)))).prodMk
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i))))
  have hφ₂ : Measurable φ₂ := Measurable.of_eval fun k ↦ by
    have hkeq : (fun u : ↥(Finset.range m) → (ℝ × ℝ) × (ℝ × ℝ) ↦ φ₂ u k) = fun u ↦
        ((Real.sin (2 * Real.pi * (u k).2.1) + 4 * ((u k).2.2 - 1 / 2) ^ 2) + (u k).1.1,
         (Real.cos (4 * Real.pi * (u k).2.1) + 4 * ((u k).2.2 - 1 / 2) ^ 2) + (u k).1.2,
         (u k).2) := rfl
    rw [hkeq]; fun_prop
  have h1eq : foldResidualMean2 m = φ₁ ∘ fun ω (i : Finset.Ico m (m + m)) ↦ ω ↑i := by
    ext ω <;>
    · simp only [Function.comp_apply, foldResidualMean2_apply, φ₁]
      rw [← Finset.sum_coe_sort (Finset.Ico m (m + m))]
  have h2eq : (fun ω (k : Finset.range m) ↦
      (model3ProcX k ω, model3ProcY k ω, model3ProcZ k ω)) =
      φ₂ ∘ fun ω (k : Finset.range m) ↦ ω ↑k := rfl
  rw [h1eq, h2eq]
  exact hi.comp hφ₁ hφ₂

private lemma norm_est_fold1_x {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (m : ℕ)
    (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    Real.sqrt (∫ z, (model3EstGx m (foldResidualMean1 m ω) z - (model3ProcessGANM hρ).mx z) ^ 2
        ∂((model3ProcessMeasure ρ).map (model3ProcessGANM hρ).Z)) =
      |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (ω i).1.1| := by
  have heq : (fun z ↦ (model3EstGx m (foldResidualMean1 m ω) z -
      (model3ProcessGANM hρ).mx z) ^ 2) = fun _ ↦ (foldResidualMean1 m ω).1 ^ 2 := by
    ext z; simp
  rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq_eq_abs]
  simp

private lemma norm_est_fold1_y {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (m : ℕ)
    (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    Real.sqrt (∫ z, (model3EstGy m (foldResidualMean1 m ω) z - (model3ProcessGANM hρ).my z) ^ 2
        ∂((model3ProcessMeasure ρ).map (model3ProcessGANM hρ).Z)) =
      |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (ω i).1.2| := by
  have heq : (fun z ↦ (model3EstGy m (foldResidualMean1 m ω) z -
      (model3ProcessGANM hρ).my z) ^ 2) = fun _ ↦ (foldResidualMean1 m ω).2 ^ 2 := by
    ext z; simp
  rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq_eq_abs]
  simp

private lemma norm_est_fold2_x {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (m : ℕ)
    (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    Real.sqrt (∫ z, (model3EstGx m (foldResidualMean2 m ω) z - (model3ProcessGANM hρ).mx z) ^ 2
        ∂((model3ProcessMeasure ρ).map (model3ProcessGANM hρ).Z)) =
      |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (ω i).1.1| := by
  have heq : (fun z ↦ (model3EstGx m (foldResidualMean2 m ω) z -
      (model3ProcessGANM hρ).mx z) ^ 2) = fun _ ↦ (foldResidualMean2 m ω).1 ^ 2 := by
    ext z; simp
  rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq_eq_abs]
  simp

private lemma norm_est_fold2_y {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (m : ℕ)
    (ω : ℕ → (ℝ × ℝ) × (ℝ × ℝ)) :
    Real.sqrt (∫ z, (model3EstGy m (foldResidualMean2 m ω) z - (model3ProcessGANM hρ).my z) ^ 2
        ∂((model3ProcessMeasure ρ).map (model3ProcessGANM hρ).Z)) =
      |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (ω i).1.2| := by
  have heq : (fun z ↦ (model3EstGy m (foldResidualMean2 m ω) z -
      (model3ProcessGANM hρ).my z) ^ 2) = fun _ ↦ (foldResidualMean2 m ω).2 ^ 2 := by
    ext z; simp
  rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq_eq_abs]
  simp

/-- Joint end-to-end non-vacuity witness on the nonlinear Model 3 i.i.d. process (`sec:simulation`)
with genuinely sample-dependent fold estimators `foldResidualMean1` and `foldResidualMean2`:
jointly satisfies `model3Mx_nonlinear`, nontrivial sample estimators, `thm_rho2_if_parametric_rate`,
`thm_rho2_if`, `thm_asymp_dist`, and `waldConfInterval_asymptotic_coverage` for every
$\rho \in (-1, 1)$ and $\alpha \in (0, 1)$. -/
theorem model3_endToEnd_witness {ρ α : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let M := model3ProcessGANM hρ
    let P := model3ProcessMeasure ρ
    let X := model3ProcX
    let Y := model3ProcY
    let Z := model3ProcZ
    let T1 := foldResidualMean1
    let T2 := foldResidualMean2
    let gx1 := model3EstGx
    let gy1 := model3EstGy
    let gx2 := model3EstGx
    let gy2 := model3EstGy
    (M.mx (0, 0) ≠ M.mx (1 / 4, 0)) ∧
    (∃ ω, T1 1 ω ≠ (0, 0)) ∧
    (∃ ω, T2 1 ω ≠ (0, 0)) ∧
    (∀ ε > 0, ∃ C > 0, ∀ᶠ (m : ℕ) in atTop, P.real {ω | C < Real.sqrt ((2 * m : ℕ) : ℝ) *
      |Real.sqrt ((2 * m : ℕ) : ℝ) * (rhoHatCrossFit m m X Y Z
          (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ) -
        (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (2 * m),
          efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)|} ≤ ε) ∧
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |Real.sqrt ((2 * m : ℕ) : ℝ) *
      (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ) -
      (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (2 * m),
        efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)|})
      atTop (𝓝 0)) ∧
    TendstoInDistribution (fun m ω ↦ Real.sqrt ((2 * m : ℕ) : ℝ) *
        (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk ((1 - M.ρ ^ 2) ^ 2) (sq_nonneg _))) ∧
    Tendsto (fun m : ℕ ↦ P.real {ω | M.ρ ∈ waldConfInterval (2 * m) α
      (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω))) ω}) atTop (𝓝 (1 - α)) := by
  intro M P X Y Z T1 T2 gx1 gy1 gx2 gy2
  have hgx_int (m : ℕ) (t : ℝ × ℝ) :
      Integrable (fun z ↦ (model3EstGx m t z - M.mx z) ^ 2) (P.map M.Z) := by
    have heq : (fun z ↦ (model3EstGx m t z - M.mx z) ^ 2) = fun _ ↦ t.1 ^ 2 := by
      ext z; simp [M]
    rw [heq]; exact integrable_const _
  have hgy_int (m : ℕ) (t : ℝ × ℝ) :
      Integrable (fun z ↦ (model3EstGy m t z - M.my z) ^ 2) (P.map M.Z) := by
    have heq : (fun z ↦ (model3EstGy m t z - M.my z) ^ 2) = fun _ ↦ t.2 ^ 2 := by
      ext z; simp [M]
    rw [heq]; exact integrable_const _
  have hico_card (m : ℕ) : (Finset.Ico m (m + m)).card = m := by rw [Nat.card_Ico]; omega
  have hs_x1 := model3_op_sqrt_rate hρ true Finset.card_range
  have hs_y1 := model3_op_sqrt_rate hρ false Finset.card_range
  have hs_x2 := model3_op_sqrt_rate hρ true hico_card
  have hs_y2 := model3_op_sqrt_rate hρ false hico_card
  have hq0_x1 := model3_op_quarter_rate hρ true Finset.card_range
  have hq0_y1 := model3_op_quarter_rate hρ false Finset.card_range
  have hq0_x2 := model3_op_quarter_rate hρ true hico_card
  have hq0_y2 := model3_op_quarter_rate hρ false hico_card
  simp only [↓reduceIte, Bool.false_eq_true] at hs_x1 hs_y1 hs_x2 hs_y2
  simp only [↓reduceIte, Bool.false_eq_true] at hq0_x1 hq0_y1 hq0_x2 hq0_y2
  have hsqrt_x1 : ∀ ε > 0, ∃ K > 0, ∀ᶠ m : ℕ in atTop, P.real {ω | K < Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))} ≤ ε := by
    dsimp only [M, P, T1, gx1]
    simpa only [norm_est_fold1_x hρ] using hs_x1
  have hsqrt_y1 : ∀ ε > 0, ∃ K > 0, ∀ᶠ m : ℕ in atTop, P.real {ω | K < Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))} ≤ ε := by
    dsimp only [M, P, T1, gy1]
    simpa only [norm_est_fold1_y hρ] using hs_y1
  have hsqrt_x2 : ∀ ε > 0, ∃ K > 0, ∀ᶠ m : ℕ in atTop, P.real {ω | K < Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))} ≤ ε := by
    dsimp only [M, P, T2, gx2]
    simpa only [norm_est_fold2_x hρ] using hs_x2
  have hsqrt_y2 : ∀ ε > 0, ∃ K > 0, ∀ᶠ m : ℕ in atTop, P.real {ω | K < Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))} ≤ ε := by
    dsimp only [M, P, T2, gy2]
    simpa only [norm_est_fold2_y hρ] using hs_y2
  have hq_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    dsimp only [M, P, T1, gx1]
    simpa only [norm_est_fold1_x hρ] using hq0_x1
  have hq_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    dsimp only [M, P, T1, gy1]
    simpa only [norm_est_fold1_y hρ] using hq0_y1
  have hq_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    dsimp only [M, P, T2, gx2]
    simpa only [norm_est_fold2_x hρ] using hq0_x2
  have hq_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    dsimp only [M, P, T2, gy2]
    simpa only [norm_est_fold2_y hρ] using hq0_y2
  refine ⟨model3Mx_nonlinear, ⟨fun _ ↦ ((1, 0), (0, 0)), by simp [T1]⟩,
    ⟨fun _ ↦ ((1, 0), (0, 0)), by simp [T2]⟩, ?_, ?_, ?_, ?_⟩
  · exact thm_rho2_if_parametric_rate M measurable_model3ProcX measurable_model3ProcY
      measurable_model3ProcZ (model3Proc_identDistrib hρ) (model3Proc_iIndepFun ρ)
      measurable_foldResidualMean1 measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
      (indepFun_foldResidualMean1 ρ) hsqrt_x1 hsqrt_y1 measurable_foldResidualMean2
      measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
      (indepFun_foldResidualMean2 ρ) hsqrt_x2 hsqrt_y2
  · exact thm_rho2_if M measurable_model3ProcX measurable_model3ProcY measurable_model3ProcZ
      (model3Proc_identDistrib hρ) (model3Proc_iIndepFun ρ)
      measurable_foldResidualMean1 measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
      (indepFun_foldResidualMean1 ρ) hq_x1 hq_y1 measurable_foldResidualMean2
      measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
      (indepFun_foldResidualMean2 ρ) hq_x2 hq_y2
  · let v : ℝ≥0 := NNReal.mk ((1 - M.ρ ^ 2) ^ 2) (sq_nonneg _)
    have hZ'_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) := HasLaw.id
    exact thm_asymp_dist M measurable_model3ProcX measurable_model3ProcY measurable_model3ProcZ
      (model3Proc_identDistrib hρ) (model3Proc_iIndepFun ρ)
      measurable_foldResidualMean1 measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
      (indepFun_foldResidualMean1 ρ) hq_x1 hq_y1 measurable_foldResidualMean2
      measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
      (indepFun_foldResidualMean2 ρ) hq_x2 hq_y2 hZ'_law
  · exact waldConfInterval_asymptotic_coverage M measurable_model3ProcX measurable_model3ProcY
      measurable_model3ProcZ (model3Proc_identDistrib hρ) (model3Proc_iIndepFun ρ)
      measurable_foldResidualMean1 measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
      (indepFun_foldResidualMean1 ρ) hq_x1 hq_y1 measurable_foldResidualMean2
      measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
      (indepFun_foldResidualMean2 ρ) hq_x2 hq_y2 hα

/-- Null-hypothesis instantiation ($\rho = 0$) of the end-to-end nonlinear Model 3 witness,
additionally verifying asymptotic Type I error control `waldTest_asymptotic_level`. -/
theorem model3_endToEnd_null_witness {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num) :
    let M := model3ProcessGANM h0
    let P := model3ProcessMeasure 0
    let X := model3ProcX
    let Y := model3ProcY
    let Z := model3ProcZ
    let T1 := foldResidualMean1
    let T2 := foldResidualMean2
    let gx1 := model3EstGx
    let gy1 := model3EstGy
    let gx2 := model3EstGx
    let gy2 := model3EstGy
    (M.mx (0, 0) ≠ M.mx (1 / 4, 0)) ∧
    CondIndepFun (MeasurableSpace.comap M.Z inferInstance) M.measurable_Z.comap_le M.X M.Y P ∧
    Tendsto (fun m : ℕ ↦ P.real {ω | waldReject (2 * m) α
      (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω))) ω}) atTop (𝓝 α) := by
  intro M P X Y Z T1 T2 gx1 gy1 gx2 gy2
  have hgx_int (m : ℕ) (t : ℝ × ℝ) :
      Integrable (fun z ↦ (model3EstGx m t z - M.mx z) ^ 2) (P.map M.Z) := by
    have heq : (fun z ↦ (model3EstGx m t z - M.mx z) ^ 2) = fun _ ↦ t.1 ^ 2 := by
      ext z; simp [M]
    rw [heq]; exact integrable_const _
  have hgy_int (m : ℕ) (t : ℝ × ℝ) :
      Integrable (fun z ↦ (model3EstGy m t z - M.my z) ^ 2) (P.map M.Z) := by
    have heq : (fun z ↦ (model3EstGy m t z - M.my z) ^ 2) = fun _ ↦ t.2 ^ 2 := by
      ext z; simp [M]
    rw [heq]; exact integrable_const _
  have hico_card (m : ℕ) : (Finset.Ico m (m + m)).card = m := by rw [Nat.card_Ico]; omega
  have hq0_x1 := model3_op_quarter_rate h0 true Finset.card_range
  have hq0_y1 := model3_op_quarter_rate h0 false Finset.card_range
  have hq0_x2 := model3_op_quarter_rate h0 true hico_card
  have hq0_y2 := model3_op_quarter_rate h0 false hico_card
  simp only [↓reduceIte, Bool.false_eq_true] at hq0_x1 hq0_y1 hq0_x2 hq0_y2
  have hq_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    dsimp only [M, P, T1, gx1]
    simpa only [norm_est_fold1_x h0] using hq0_x1
  have hq_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    dsimp only [M, P, T1, gy1]
    simpa only [norm_est_fold1_y h0] using hq0_y1
  have hq_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    dsimp only [M, P, T2, gx2]
    simpa only [norm_est_fold2_x h0] using hq0_x2
  have hq_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0) := by
    dsimp only [M, P, T2, gy2]
    simpa only [norm_est_fold2_y h0] using hq0_y2
  refine ⟨model3Mx_nonlinear, M.condIndep_iff_corr_eq_zero.mpr rfl, ?_⟩
  exact waldTest_asymptotic_level M rfl measurable_model3ProcX measurable_model3ProcY
    measurable_model3ProcZ (model3Proc_identDistrib h0) (model3Proc_iIndepFun 0)
    measurable_foldResidualMean1 measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
    (indepFun_foldResidualMean1 0) hq_x1 hq_y1 measurable_foldResidualMean2
    measurable_model3EstGx measurable_model3EstGy hgx_int hgy_int
    (indepFun_foldResidualMean2 0) hq_x2 hq_y2 hα

end EndToEndModel3Witness

end Papers.arxiv_2606_01011

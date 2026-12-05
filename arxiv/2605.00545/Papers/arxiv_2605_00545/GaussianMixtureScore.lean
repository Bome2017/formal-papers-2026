module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00545.ConditionalScoreMatching

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bimodal Unbalanced Gaussian Mixture Score-Matching Instantiation

Constructs a concrete two-component unbalanced conditional Gaussian measure path (CGMP) on
`EuclideanSpace ℝ (Fin 1)` conditioned on `Bool` with parameter space `EuclideanSpace ℝ (Fin 3)`,
verifying joint satisfiability of all integrability and marginalization hypotheses of Theorem 4.3
(`usmLoss_eq_cusmLoss_add_const` and `gradient_usmLoss_eq_gradient_cusmLoss`) together with strict
nonvanishing of the marginal objective gradient at `θ = 0` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.bimodalCgmpMass`,
  `Papers.arxiv_2605_00545.bimodalCgmpCenter`,
  `Papers.arxiv_2605_00545.bimodalCgmpStd`,
  `Papers.arxiv_2605_00545.bimodalVelNet`,
  `Papers.arxiv_2605_00545.bimodalGrowthNet`,
  `Papers.arxiv_2605_00545.bimodalScoreNet`: two-component unbalanced Gaussian mixture (one
  stationary balanced mode $m_t(\mathrm{false}) = 1$, $\eta_t(\mathrm{false}) = 0$ and one
  proliferating translating mode $m_t(\mathrm{true}) = e^t$, $\eta_t(\mathrm{true}) = t\,\bm{e}_0$)
  and linear three-parameter neural network family on `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2605_00545.bimodalCondDens`,
  `Papers.arxiv_2605_00545.bimodalCondDrift`,
  `Papers.arxiv_2605_00545.bimodalCondScore`,
  `Papers.arxiv_2605_00545.bimodalMargDens`,
  `Papers.arxiv_2605_00545.bimodalMargDrift`,
  `Papers.arxiv_2605_00545.bimodalMargGrowth`,
  `Papers.arxiv_2605_00545.bimodalMargScore`: conditional and marginal density, probability-flow
  drift, growth rate, and score fields of the bimodal unbalanced CGMP.
- `Papers.arxiv_2605_00545.bimodalCgmp_usmLoss_eq_cusmLoss_add_const`,
  `Papers.arxiv_2605_00545.bimodalCgmp_gradient_usmLoss_eq_gradient_cusmLoss`,
  `Papers.arxiv_2605_00545.bimodalCgmp_gradient_usmLoss_ne_zero`: concrete instantiation of
  $\mathcal{L}_{\mathrm{USM}}(\theta) = \mathcal{L}_{\mathrm{CUSM}}(\theta) + C$,
  $\nabla_\theta \mathcal{L}_{\mathrm{USM}}(0) = \nabla_\theta \mathcal{L}_{\mathrm{CUSM}}(0)$, and
  $\nabla_\theta \mathcal{L}_{\mathrm{USM}}(0) \neq 0$.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 4.2 Proposition 4.2 `\label{prop:CGMP}` (lines 439–458) and Section 4.3 Theorem 4.3
  `\label{thm:equal gradient}` (lines 475–481, Appendix A.3 lines 882–936): intended-domain
  joint-satisfiability and non-triviality check on a proliferating + stationary Gaussian mixture.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

section BimodalGaussianScore

private def euclidOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { (EuclideanSpace.proj (0 : Fin 1)).toLinearMap with
    invFun := fun r ↦ EuclideanSpace.single 0 r
    left_inv := fun x ↦ by ext i; fin_cases i; simp
    right_inv := fun _ ↦ by simp
    norm_map' := fun x ↦ by
      change |x.ofLp 0| = ‖x‖
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg x), sq_abs, EuclideanSpace.norm_sq_eq]; simp }

/-- Mass trajectory $m_t(z) = \exp(\mathbf{1}_{z = \mathrm{true}} t)$ of a two-component unbalanced
CGMP on `Bool`. -/
def bimodalCgmpMass (t : ℝ) (z : Bool) : ℝ := Real.exp (if z then t else 0)

/-- Definitional unfolding of `bimodalCgmpMass`. -/
theorem bimodalCgmpMass_def (t : ℝ) (z : Bool) :
    bimodalCgmpMass t z = Real.exp (if z then t else 0) := by rfl

/-- Conditional Gaussian center $\eta_t(z) = \mathbf{1}_{z = \mathrm{true}} t\,\bm{e}_0$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def bimodalCgmpCenter (t : ℝ) (z : Bool) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (if z then t else 0)

/-- Definitional unfolding of `bimodalCgmpCenter`. -/
theorem bimodalCgmpCenter_def (t : ℝ) (z : Bool) :
    bimodalCgmpCenter t z = EuclideanSpace.single 0 (if z then t else 0) := by rfl

/-- Unit conditional Gaussian standard deviation $\sigma_t(z) = 1$. -/
def bimodalCgmpStd (_t : ℝ) (_z : Bool) : ℝ := 1

/-- Definitional unfolding of `bimodalCgmpStd`. -/
theorem bimodalCgmpStd_def (t : ℝ) (z : Bool) : bimodalCgmpStd t z = 1 := by rfl

/-- Linear velocity network $\bm{v}_\theta(t, \bm{x}) = \theta_0 \bm{e}_0$ on
`Θ = EuclideanSpace ℝ (Fin 3)`. -/
def bimodalVelNet (θ : EuclideanSpace ℝ (Fin 3))
    (_t : ℝ) (_x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (θ 0)

/-- Definitional unfolding of `bimodalVelNet`. -/
theorem bimodalVelNet_def (θ : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalVelNet θ t x = EuclideanSpace.single 0 (θ 0) := by rfl

/-- Constant-in-space growth network $g_\theta(t, \bm{x}) = \theta_1$ on
`Θ = EuclideanSpace ℝ (Fin 3)`. -/
def bimodalGrowthNet (θ : EuclideanSpace ℝ (Fin 3))
    (_t : ℝ) (_x : EuclideanSpace ℝ (Fin 1)) : ℝ := θ 1

/-- Definitional unfolding of `bimodalGrowthNet`. -/
theorem bimodalGrowthNet_def (θ : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalGrowthNet θ t x = θ 1 := by rfl

/-- Linear score network $\bm{s}_\theta(t, \bm{x}) = \theta_2 \bm{e}_0$ on
`Θ = EuclideanSpace ℝ (Fin 3)`. -/
def bimodalScoreNet (θ : EuclideanSpace ℝ (Fin 3))
    (_t : ℝ) (_x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (θ 2)

/-- Definitional unfolding of `bimodalScoreNet`. -/
theorem bimodalScoreNet_def (θ : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalScoreNet θ t x = EuclideanSpace.single 0 (θ 2) := by rfl

private lemma bimodalCgmpMass_pos (t : ℝ) (z : Bool) : 0 < bimodalCgmpMass t z := by
  rw [bimodalCgmpMass_def]; exact Real.exp_pos _

private lemma bimodalCgmpMass_le_exp_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : Bool) :
    bimodalCgmpMass t z ≤ Real.exp 1 := by
  rw [bimodalCgmpMass_def]; split_ifs
  · exact Real.exp_le_exp.mpr ht.2
  · exact Real.exp_le_exp.mpr zero_le_one

private def stdGauss1D (u : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)

private lemma stdGauss1D_nonneg (u : ℝ) : 0 ≤ stdGauss1D u := by
  dsimp only [stdGauss1D]; positivity

private lemma euclidOneEquiv_single (r : ℝ) :
    euclidOneEquiv (EuclideanSpace.single (0 : Fin 1) r) = r := by simp [euclidOneEquiv]

private lemma norm_euclidOne_sq (y : EuclideanSpace ℝ (Fin 1)) :
    ‖y‖ ^ 2 = (euclidOneEquiv y) ^ 2 := by
  rw [← euclidOneEquiv.norm_map, Real.norm_eq_abs, sq_abs]

private lemma bimodalCgmpStd_pos (t : ℝ) (z : Bool) : 0 < bimodalCgmpStd t z := zero_lt_one

private lemma bimodalCgmpDensity_eq (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x =
      stdGauss1D (euclidOneEquiv (x - bimodalCgmpCenter t z)) := by
  rw [cgmpDensity_eq (bimodalCgmpStd_pos t z), norm_euclidOne_sq]
  simp only [Nat.cast_one, bimodalCgmpStd_def, Real.one_rpow, mul_one, one_pow, stdGauss1D]
  congr 1; ring_nf

private lemma bimodalCgmp_cgmpProbFlowDrift (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    cgmpProbFlowDrift bimodalCgmpCenter bimodalCgmpStd t z x =
      EuclideanSpace.single 0 (if z then (1 : ℝ) else 0) := by
  rw [cgmpProbFlowDrift_def]
  have hdσ : deriv (fun s ↦ bimodalCgmpStd s z) t = 0 := deriv_const t 1
  have hdη : deriv (fun s ↦ bimodalCgmpCenter s z) t =
      EuclideanSpace.single 0 (if z then (1 : ℝ) else 0) := by
    cases z
    · ext i; simp [bimodalCgmpCenter_def]
    · have hlin : HasDerivAt (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) s)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t := by
        simpa [euclidOneEquiv] using euclidOneEquiv.symm.toContinuousLinearMap.hasDerivAt (x := t)
      simpa [bimodalCgmpCenter_def] using hlin.deriv
  rw [hdσ, zero_div, zero_smul, zero_add, hdη]

private lemma bimodalCgmp_cgmpGrowthRate (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    cgmpGrowthRate bimodalCgmpMass t z x = if z then 1 else 0 := by
  rw [cgmpGrowthRate_def]
  have hlog : (fun s ↦ Real.log (bimodalCgmpMass s z)) = fun s ↦ if z then s else 0 := by
    funext s; simp [bimodalCgmpMass_def]
  rw [hlog]; cases z <;> simp

private lemma integrable_affine_gaussian (A B : ℝ) (c : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (A + B * ‖x - c‖ ^ 2) * stdGauss1D (euclidOneEquiv (x - c))) volume := by
  have h0 : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
    simpa [Real.rpow_two] using
      (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (-1 : ℝ) < 2))
  have hreal : Integrable (fun u : ℝ ↦ (A + B * u ^ 2) * stdGauss1D u) volume := by
    have heq : (fun u : ℝ ↦ (A + B * u ^ 2) * stdGauss1D u) =
        fun u ↦ (A * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) +
          (B * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
      funext u; dsimp only [stdGauss1D]; ring
    rw [heq]; exact (h0.const_mul _).add (h2.const_mul _)
  have hcomp : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (A + B * ‖x‖ ^ 2) * stdGauss1D (euclidOneEquiv x)) volume := by
    refine (euclidOneEquiv.measurePreserving.integrable_comp_of_integrable hreal).congr
      (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]; rw [norm_euclidOne_sq]
  exact hcomp.comp_sub_right c

private lemma integral_affine_gaussian_eq (A B : ℝ) (c : EuclideanSpace ℝ (Fin 1)) :
    (∫ x : EuclideanSpace ℝ (Fin 1),
      (A + B * ‖x - c‖ ^ 2) * stdGauss1D (euclidOneEquiv (x - c))) =
      ∫ x : EuclideanSpace ℝ (Fin 1), (A + B * ‖x‖ ^ 2) * stdGauss1D (euclidOneEquiv x) :=
  integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin 1) ↦
    (A + B * ‖x‖ ^ 2) * stdGauss1D (euclidOneEquiv x)) c

private lemma integral_bool_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    (∫ z, f z ∂Measure.count) = f true + f false := by
  rw [integral_fintype (.of_finite : Integrable f Measure.count),
    show (Finset.univ : Finset Bool) = {true, false} by decide,
    Finset.sum_pair (by decide)]
  simp [Measure.real, Measure.count_singleton']

/-- Unnormalized conditional density $m_t(z)\,\tilde{\rho}_t(\bm{x}\mid z)$ of the bimodal CGMP. -/
def bimodalCondDens : ℝ → Bool → EuclideanSpace ℝ (Fin 1) → ℝ :=
  condDensity bimodalCgmpMass (cgmpDensity bimodalCgmpCenter bimodalCgmpStd)

/-- Definitional unfolding of `bimodalCondDens`. -/
theorem bimodalCondDens_def :
    bimodalCondDens =
      condDensity bimodalCgmpMass (cgmpDensity bimodalCgmpCenter bimodalCgmpStd) := by rfl

/-- Conditional probability-flow drift $\bm{u}^{\circ}_t(\bm{x}\mid z)$ of the bimodal CGMP. -/
def bimodalCondDrift (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  probFlowDrift 1 (fun τ y ↦ bimodalCondDens τ z y)
    (fun τ y ↦ cgmpDrift 1 bimodalCgmpCenter bimodalCgmpStd τ z y) t x

/-- Definitional unfolding of `bimodalCondDrift`. -/
theorem bimodalCondDrift_def (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalCondDrift t z x =
      probFlowDrift 1 (fun τ y ↦ bimodalCondDens τ z y)
        (fun τ y ↦ cgmpDrift 1 bimodalCgmpCenter bimodalCgmpStd τ z y) t x := by rfl

/-- Conditional score $\bm{s}_t(\bm{x}\mid z)$ of the bimodal CGMP. -/
def bimodalCondScore (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  scoreFunc (fun τ y ↦ bimodalCondDens τ z y) t x

/-- Definitional unfolding of `bimodalCondScore`. -/
theorem bimodalCondScore_def (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalCondScore t z x = scoreFunc (fun τ y ↦ bimodalCondDens τ z y) t x := by rfl

/-- Marginal density $\rho_t(\bm{x})$ of the bimodal unbalanced CGMP on `Bool`. -/
def bimodalMargDens : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
  marginalDensity Measure.count bimodalCondDens

/-- Definitional unfolding of `bimodalMargDens`. -/
theorem bimodalMargDens_def :
    bimodalMargDens = marginalDensity Measure.count bimodalCondDens := by rfl

/-- Marginal probability-flow ODE drift $\bm{u}^{\circ}_t(\bm{x})$ of the bimodal CGMP. -/
def bimodalMargDrift : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  probFlowDrift 1 bimodalMargDens
    (marginalDrift Measure.count bimodalCondDens (cgmpDrift 1 bimodalCgmpCenter bimodalCgmpStd))

/-- Definitional unfolding of `bimodalMargDrift`. -/
theorem bimodalMargDrift_def :
    bimodalMargDrift =
      probFlowDrift 1 bimodalMargDens
        (marginalDrift Measure.count bimodalCondDens
          (cgmpDrift 1 bimodalCgmpCenter bimodalCgmpStd)) := by rfl

/-- Marginal growth rate $g_t(\bm{x})$ of the bimodal CGMP. -/
def bimodalMargGrowth : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
  marginalGrowth Measure.count bimodalCondDens (cgmpGrowthRate bimodalCgmpMass)

/-- Definitional unfolding of `bimodalMargGrowth`. -/
theorem bimodalMargGrowth_def :
    bimodalMargGrowth =
      marginalGrowth Measure.count bimodalCondDens (cgmpGrowthRate bimodalCgmpMass) := by rfl

/-- Marginal score $\bm{s}_t(\bm{x}) = \nabla_{\bm{x}} \ln \rho_t(\bm{x})$ of the bimodal CGMP. -/
def bimodalMargScore : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  scoreFunc bimodalMargDens

/-- Definitional unfolding of `bimodalMargScore`. -/
theorem bimodalMargScore_def : bimodalMargScore = scoreFunc bimodalMargDens := by rfl

private def bimodalCondIntegrand (θ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (z : Bool)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  usmPointwiseLoss 1 (bimodalVelNet θ t x) (bimodalGrowthNet θ t x)
    (bimodalScoreNet θ t x) (bimodalCondDrift t z x)
    (cgmpGrowthRate bimodalCgmpMass t z x) (bimodalCondScore t z x) *
    cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x

private def bimodalMargIntegrand (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (‖bimodalMargDrift t x‖ ^ 2 + (bimodalMargGrowth t x) ^ 2 +
    1 ^ 2 * ‖bimodalMargScore t x‖ ^ 2) * bimodalMargDens t x

private lemma bimodalCondDens_eq_cgmpMeasureDensity (τ : ℝ) (z : Bool)
    (y : EuclideanSpace ℝ (Fin 1)) :
    bimodalCondDens τ z y =
      cgmpMeasureDensity bimodalCgmpMass bimodalCgmpCenter bimodalCgmpStd τ z y := by
  rw [bimodalCondDens_def, condDensity_def, cgmpMeasureDensity_def]

private lemma bimodalCondIntegrand_eq (θ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (z : Bool)
    (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalCondIntegrand θ t z x =
      (‖EuclideanSpace.single (0 : Fin 1) (θ 0) -
          EuclideanSpace.single 0 (if z then (1 : ℝ) else 0)‖ ^ 2 +
        (θ 1 - (if z then (1 : ℝ) else 0)) ^ 2 +
        1 ^ 2 * ‖EuclideanSpace.single (0 : Fin 1) (θ 2) + (x - bimodalCgmpCenter t z)‖ ^ 2) *
        stdGauss1D (euclidOneEquiv (x - bimodalCgmpCenter t z)) := by
  dsimp only [bimodalCondIntegrand]
  rw [bimodalCondDrift_def, bimodalCondScore_def]
  simp_rw [bimodalCondDens_eq_cgmpMeasureDensity]
  rw [usmPointwiseLoss_def,
    probFlowDrift_cgmpMeasureDensity (bimodalCgmpMass_pos t z) (bimodalCgmpStd_pos t z),
    scoreFunc_cgmpMeasureDensity (bimodalCgmpMass_pos t z) (bimodalCgmpStd_pos t z),
    bimodalCgmp_cgmpProbFlowDrift, bimodalCgmp_cgmpGrowthRate, cgmpScore_def,
    bimodalCgmpDensity_eq, bimodalVelNet_def, bimodalGrowthNet_def, bimodalScoreNet_def,
    bimodalCgmpStd_def]
  simp only [one_pow, inv_one, neg_smul, one_smul, sub_neg_eq_add]

private lemma bimodalCondIntegrand_zero_eq (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalCondIntegrand 0 t z x =
      (‖bimodalCondDrift t z x‖ ^ 2 + (cgmpGrowthRate bimodalCgmpMass t z x) ^ 2 +
        1 ^ 2 * ‖bimodalCondScore t z x‖ ^ 2) *
        cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x := by
  have h00 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
  have h01 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
  have h02 : (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  have hs0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
  dsimp only [bimodalCondIntegrand]
  rw [usmPointwiseLoss_def, bimodalVelNet_def, bimodalGrowthNet_def, bimodalScoreNet_def]
  simp only [h00, h01, h02, hs0, zero_sub, norm_neg, neg_sq]

private lemma bimodalCondIntegrand_bound (θ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (z : Bool)
    (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ bimodalCondIntegrand θ t z x ∧
      bimodalCondIntegrand θ t z x ≤
        (((‖bimodalVelNet θ 0 0‖ + 1) ^ 2 + (|θ 1| + 1) ^ 2 +
            2 * ‖bimodalScoreNet θ 0 0‖ ^ 2) + 2 * ‖x - bimodalCgmpCenter t z‖ ^ 2) *
          stdGauss1D (euclidOneEquiv (x - bimodalCgmpCenter t z)) := by
  refine ⟨mul_nonneg (usmPointwiseLoss_nonneg _ _ _ _ _ _ _)
    (cgmpDensity_pos (bimodalCgmpStd_pos t z) x).le, ?_⟩
  rw [bimodalCondIntegrand_eq]
  have hsingle : ‖EuclideanSpace.single (0 : Fin 1) (if z then (1 : ℝ) else 0)‖ ≤ 1 := by
    rw [← euclidOneEquiv.norm_map, euclidOneEquiv_single, Real.norm_eq_abs]; split_ifs <;> norm_num
  have h01 : |(if z then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  have hv_le : ‖EuclideanSpace.single (0 : Fin 1) (θ 0) -
      EuclideanSpace.single 0 (if z then (1 : ℝ) else 0)‖ ^ 2 ≤
      (‖bimodalVelNet θ 0 0‖ + 1) ^ 2 := by
    have h1 : ‖EuclideanSpace.single (0 : Fin 1) (θ 0) -
        EuclideanSpace.single 0 (if z then (1 : ℝ) else 0)‖ ≤ ‖bimodalVelNet θ 0 0‖ + 1 := by
      rw [bimodalVelNet_def]; exact (norm_sub_le _ _).trans (add_le_add_right hsingle _)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hg_le : (θ 1 - (if z then (1 : ℝ) else 0)) ^ 2 ≤ (|θ 1| + 1) ^ 2 := by
    rw [← sq_abs (θ 1 - (if z then (1 : ℝ) else 0))]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_right h01 _)) 2
  have hs_le : ‖EuclideanSpace.single (0 : Fin 1) (θ 2) + (x - bimodalCgmpCenter t z)‖ ^ 2 ≤
      2 * ‖bimodalScoreNet θ 0 0‖ ^ 2 + 2 * ‖x - bimodalCgmpCenter t z‖ ^ 2 := by
    have h1 : ‖EuclideanSpace.single (0 : Fin 1) (θ 2) + (x - bimodalCgmpCenter t z)‖ ≤
        ‖bimodalScoreNet θ 0 0‖ + ‖x - bimodalCgmpCenter t z‖ := by
      rw [bimodalScoreNet_def]; exact norm_add_le _ _
    have h2 : (‖bimodalScoreNet θ 0 0‖ + ‖x - bimodalCgmpCenter t z‖) ^ 2 ≤
        2 * ‖bimodalScoreNet θ 0 0‖ ^ 2 + 2 * ‖x - bimodalCgmpCenter t z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖bimodalScoreNet θ 0 0‖ - ‖x - bimodalCgmpCenter t z‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  refine mul_le_mul_of_nonneg_right ?_ (stdGauss1D_nonneg _)
  nlinarith

private lemma bimodalCgmp_condLoss_integrable (θ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Integrable (Function.uncurry fun z x ↦ bimodalCgmpMass t z * bimodalCondIntegrand θ t z x)
      ((Measure.count : Measure Bool).prod volume) := by
  have hcont : ∀ z : Bool,
      Continuous (fun x ↦ bimodalCgmpMass t z * bimodalCondIntegrand θ t z x) := by
    intro z
    have hfun : (fun x ↦ bimodalCgmpMass t z * bimodalCondIntegrand θ t z x) =
        fun x ↦ bimodalCgmpMass t z *
          ((‖EuclideanSpace.single (0 : Fin 1) (θ 0) -
              EuclideanSpace.single 0 (if z then (1 : ℝ) else 0)‖ ^ 2 +
            (θ 1 - (if z then (1 : ℝ) else 0)) ^ 2 +
            1 ^ 2 * ‖EuclideanSpace.single (0 : Fin 1) (θ 2) + (x - bimodalCgmpCenter t z)‖ ^ 2) *
            stdGauss1D (euclidOneEquiv (x - bimodalCgmpCenter t z))) := funext fun x ↦ by
      rw [bimodalCondIntegrand_eq]
    rw [hfun]; dsimp only [stdGauss1D]; fun_prop
  have hslice : ∀ z : Bool,
      Integrable (fun x ↦ bimodalCgmpMass t z * bimodalCondIntegrand θ t z x) volume := by
    intro z
    set A : ℝ := bimodalCgmpMass t z *
      ((‖bimodalVelNet θ 0 0‖ + 1) ^ 2 + (|θ 1| + 1) ^ 2 +
        2 * ‖bimodalScoreNet θ 0 0‖ ^ 2)
    refine (integrable_affine_gaussian A (bimodalCgmpMass t z * 2) (bimodalCgmpCenter t z)).mono'
      (hcont z).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    obtain ⟨hnn, hle⟩ := bimodalCondIntegrand_bound θ t z x
    rw [Real.norm_of_nonneg (mul_nonneg (bimodalCgmpMass_pos t z).le hnn)]
    dsimp only [A]; nlinarith [bimodalCgmpMass_pos t z]
  exact (integrable_prod_iff (continuous_prod_of_discrete_left.mpr hcont).aestronglyMeasurable).mpr
    ⟨.of_forall hslice, Integrable.of_finite⟩

private lemma bimodal_slice_integrable (θ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (z : Bool) :
    Integrable (fun x ↦ bimodalCondIntegrand θ t z x) volume := by
  have hprod := bimodalCgmp_condLoss_integrable θ t
  have hslice : Integrable (fun x ↦ bimodalCgmpMass t z * bimodalCondIntegrand θ t z x) volume := by
    by_contra hnot
    have h0 := MeasureTheory.ae_iff.mp ((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).1
    have hzero : Measure.count ({z} : Set Bool) = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hnot) h0
    simp at hzero
  exact (hslice.const_mul (bimodalCgmpMass t z)⁻¹).congr (.of_forall fun x ↦ by
    dsimp only [Function.comp_apply]; field_simp [(bimodalCgmpMass_pos t z).ne'])

private lemma bimodalCgmp_condLoss_integrable_t (θ : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn
      (fun t ↦ ∫ z, bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand θ t z x) ∂Measure.count)
      (Icc (0 : ℝ) 1) volume := by
  have he0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      EuclideanSpace.single (0 : Fin 1) p.1) :=
    euclidOneEquiv.symm.continuous.comp continuous_fst
  have hcontG : ∀ z : Bool, Continuous (Function.uncurry fun t x ↦
      bimodalCgmpMass t z * bimodalCondIntegrand θ t z x) := by
    intro z
    have hfun : (Function.uncurry fun t x ↦ bimodalCgmpMass t z * bimodalCondIntegrand θ t z x) =
        fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ bimodalCgmpMass p.1 z *
          ((‖EuclideanSpace.single (0 : Fin 1) (θ 0) -
              EuclideanSpace.single 0 (if z then (1 : ℝ) else 0)‖ ^ 2 +
            (θ 1 - (if z then (1 : ℝ) else 0)) ^ 2 +
            1 ^ 2 * ‖EuclideanSpace.single (0 : Fin 1) (θ 2) +
              (p.2 - bimodalCgmpCenter p.1 z)‖ ^ 2) *
            stdGauss1D (euclidOneEquiv (p.2 - bimodalCgmpCenter p.1 z))) := by
      ext ⟨t, x⟩; dsimp only [Function.uncurry]; rw [bimodalCondIntegrand_eq]
    rw [hfun]; simp_rw [bimodalCgmpMass_def, bimodalCgmpCenter_def]; dsimp only [stdGauss1D]
    cases z <;> simp only [↓reduceIte, Bool.false_eq_true] <;> fun_prop
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ∫ z, bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand θ t z x) ∂Measure.count)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have heq :
        (fun t ↦ ∫ z, bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand θ t z x) ∂Measure.count) =
        fun t ↦ (∫ x, bimodalCgmpMass t true * bimodalCondIntegrand θ t true x) +
          (∫ x, bimodalCgmpMass t false * bimodalCondIntegrand θ t false x) := by
      funext t; rw [integral_bool_count, integral_const_mul, integral_const_mul]
    rw [heq]
    exact ((hcontG true).stronglyMeasurable.integral_prod_right.add
      (hcontG false).stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  set A₀ : ℝ := (‖bimodalVelNet θ 0 0‖ + 1) ^ 2 + (|θ 1| + 1) ^ 2 +
    2 * ‖bimodalScoreNet θ 0 0‖ ^ 2
  set M₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1), (A₀ + 2 * ‖x‖ ^ 2) * stdGauss1D (euclidOneEquiv x)
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 2 * (Real.exp 1 * M₀))).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hterm : ∀ z : Bool, 0 ≤ bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand θ t z x) ∧
      bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand θ t z x) ≤ Real.exp 1 * M₀ := by
    intro z
    have h_int_nn : 0 ≤ ∫ x, bimodalCondIntegrand θ t z x :=
      integral_nonneg fun x ↦ (bimodalCondIntegrand_bound θ t z x).1
    refine ⟨mul_nonneg (bimodalCgmpMass_pos t z).le h_int_nn, ?_⟩
    have h_int_le : (∫ x, bimodalCondIntegrand θ t z x) ≤ M₀ := by
      dsimp only [M₀]; rw [← integral_affine_gaussian_eq A₀ 2 (bimodalCgmpCenter t z)]
      exact integral_mono (bimodal_slice_integrable θ t z)
        (integrable_affine_gaussian A₀ 2 (bimodalCgmpCenter t z))
        fun x ↦ (bimodalCondIntegrand_bound θ t z x).2
    exact mul_le_mul (bimodalCgmpMass_le_exp_one ht z) h_int_le h_int_nn (Real.exp_pos 1).le
  rw [integral_bool_count, Real.norm_of_nonneg (add_nonneg (hterm true).1 (hterm false).1)]
  linarith [(hterm true).2, (hterm false).2]

private lemma bimodalCgmp_marg_pos (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 < bimodalMargDens t x := by
  rw [bimodalMargDens_def, marginalDensity_def, integral_bool_count, bimodalCondDens_def,
    condDensity_def, condDensity_def]
  exact add_pos
    (mul_pos (bimodalCgmpMass_pos t true) (cgmpDensity_pos (bimodalCgmpStd_pos t true) x))
    (mul_pos (bimodalCgmpMass_pos t false) (cgmpDensity_pos (bimodalCgmpStd_pos t false) x))

private lemma bimodalCgmp_diff_condDens (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (fun y ↦ bimodalCondDens t z y) x := by
  simp_rw [bimodalCondDens_def, condDensity_def]
  exact ((contDiff_cgmpDensity (bimodalCgmpStd_pos t z)).differentiable (by simp) x).const_mul _

private lemma bimodalCgmp_ne_condDens (t : ℝ) (z : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalCondDens t z x ≠ 0 := by
  rw [bimodalCondDens_def, condDensity_def]
  exact mul_ne_zero (bimodalCgmpMass_pos t z).ne' (cgmpDensity_pos (bimodalCgmpStd_pos t z) x).ne'

private lemma bimodalCgmp_margDrift_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalMargDrift t x = marginalDrift Measure.count bimodalCondDens bimodalCondDrift t x := by
  rw [bimodalMargDrift_def, bimodalMargDens_def]
  exact probFlowDrift_marginalDensity_of_finite Measure.count
    (fun z ↦ bimodalCgmp_diff_condDens t z x)
    (fun z ↦ bimodalCgmp_ne_condDens t z x) (bimodalCgmp_marg_pos t x).ne'

private lemma bimodalCgmp_margScore_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalMargScore t x = marginalDrift Measure.count bimodalCondDens bimodalCondScore t x := by
  rw [bimodalMargScore_def, bimodalMargDens_def, marginalDrift_eq_integral_div]
  exact scoreFunc_marginalDensity_of_finite Measure.count
    (fun z ↦ bimodalCgmp_diff_condDens t z x)
    (fun z ↦ bimodalCgmp_ne_condDens t z x) (bimodalCgmp_marg_pos t x).ne'

private lemma bimodalCgmp_margTarget_continuous :
    Continuous (Function.uncurry bimodalMargIntegrand) := by
  have he0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      EuclideanSpace.single (0 : Fin 1) p.1) :=
    euclidOneEquiv.symm.continuous.comp continuous_fst
  have hcd : ∀ z : Bool, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      cgmpDensity bimodalCgmpCenter bimodalCgmpStd p.1 z p.2) := by
    intro z
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        cgmpDensity bimodalCgmpCenter bimodalCgmpStd p.1 z p.2) =
        fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          stdGauss1D (euclidOneEquiv (p.2 - bimodalCgmpCenter p.1 z)) := by
      ext ⟨t, x⟩; exact bimodalCgmpDensity_eq t z x
    rw [hfun]; simp_rw [bimodalCgmpCenter_def]; dsimp only [stdGauss1D]
    cases z <;> simp only [↓reduceIte, Bool.false_eq_true] <;> fun_prop
  have hrew : Function.uncurry bimodalMargIntegrand =
      fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        let d₁ := Real.exp p.1 * cgmpDensity bimodalCgmpCenter bimodalCgmpStd p.1 true p.2
        let d₀ := cgmpDensity bimodalCgmpCenter bimodalCgmpStd p.1 false p.2
        let denom := d₁ + d₀
        (‖denom⁻¹ • (d₁ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ ^ 2 +
          (d₁ / denom) ^ 2 +
          1 ^ 2 * ‖denom⁻¹ • (d₁ • (-(p.2 - EuclideanSpace.single (0 : Fin 1) p.1)) +
            d₀ • (-p.2))‖ ^ 2) * denom := by
    ext ⟨t, x⟩
    dsimp only [Function.uncurry, bimodalMargIntegrand]
    have hne : marginalDensity Measure.count bimodalCondDens t x ≠ 0 := by
      rw [← bimodalMargDens_def]; exact (bimodalCgmp_marg_pos t x).ne'
    have hd_eq : bimodalMargDrift t x =
        (marginalDensity Measure.count bimodalCondDens t x)⁻¹ •
          ∫ z, bimodalCondDens t z x • bimodalCondDrift t z x ∂Measure.count := by
      rw [bimodalCgmp_margDrift_eq, ← smul_marginalDrift_eq_integral hne, inv_smul_smul₀ hne]
    have hg_eq : bimodalMargGrowth t x =
        (∫ z, cgmpGrowthRate bimodalCgmpMass t z x * bimodalCondDens t z x ∂Measure.count) /
          marginalDensity Measure.count bimodalCondDens t x := by
      rw [bimodalMargGrowth_def, ← marginalGrowth_mul_eq_integral hne, mul_div_cancel_right₀ _ hne]
    have hs_eq : bimodalMargScore t x =
        (marginalDensity Measure.count bimodalCondDens t x)⁻¹ •
          ∫ z, bimodalCondDens t z x • bimodalCondScore t z x ∂Measure.count := by
      rw [bimodalCgmp_margScore_eq, ← smul_marginalDrift_eq_integral hne, inv_smul_smul₀ hne]
    have hdens : marginalDensity Measure.count bimodalCondDens t x =
        Real.exp t * cgmpDensity bimodalCgmpCenter bimodalCgmpStd t true x +
          cgmpDensity bimodalCgmpCenter bimodalCgmpStd t false x := by
      rw [marginalDensity_def, integral_bool_count, bimodalCondDens_def,
        condDensity_def, condDensity_def, bimodalCgmpMass_def, bimodalCgmpMass_def]
      simp
    have hdrift : (∫ z, bimodalCondDens t z x • bimodalCondDrift t z x ∂Measure.count) =
        (Real.exp t * cgmpDensity bimodalCgmpCenter bimodalCgmpStd t true x) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [integral_bool_count, bimodalCondDrift_def, bimodalCondDrift_def]
      simp_rw [bimodalCondDens_eq_cgmpMeasureDensity]
      rw [probFlowDrift_cgmpMeasureDensity (bimodalCgmpMass_pos t true) (bimodalCgmpStd_pos t true),
        probFlowDrift_cgmpMeasureDensity (bimodalCgmpMass_pos t false) (bimodalCgmpStd_pos t false),
        bimodalCgmp_cgmpProbFlowDrift, bimodalCgmp_cgmpProbFlowDrift,
        cgmpMeasureDensity_def, cgmpMeasureDensity_def, bimodalCgmpMass_def]
      simp
    have hgrowth :
        (∫ z, cgmpGrowthRate bimodalCgmpMass t z x * bimodalCondDens t z x ∂Measure.count) =
        Real.exp t * cgmpDensity bimodalCgmpCenter bimodalCgmpStd t true x := by
      rw [integral_bool_count, bimodalCgmp_cgmpGrowthRate, bimodalCgmp_cgmpGrowthRate,
        bimodalCondDens_def, condDensity_def, bimodalCgmpMass_def]
      simp
    have hs0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
    have hscore : (∫ z, bimodalCondDens t z x • bimodalCondScore t z x ∂Measure.count) =
        (Real.exp t * cgmpDensity bimodalCgmpCenter bimodalCgmpStd t true x) •
          (-(x - EuclideanSpace.single (0 : Fin 1) t)) +
        (cgmpDensity bimodalCgmpCenter bimodalCgmpStd t false x) • (-x) := by
      rw [integral_bool_count, bimodalCondScore_def, bimodalCondScore_def]
      simp_rw [bimodalCondDens_eq_cgmpMeasureDensity]
      rw [scoreFunc_cgmpMeasureDensity (bimodalCgmpMass_pos t true) (bimodalCgmpStd_pos t true),
        scoreFunc_cgmpMeasureDensity (bimodalCgmpMass_pos t false) (bimodalCgmpStd_pos t false),
        cgmpScore_def, cgmpScore_def, cgmpMeasureDensity_def, cgmpMeasureDensity_def,
        bimodalCgmpMass_def, bimodalCgmpMass_def, bimodalCgmpStd_def, bimodalCgmpStd_def,
        bimodalCgmpCenter_def, bimodalCgmpCenter_def]
      simp [hs0]
    rw [hd_eq, hg_eq, hs_eq, bimodalMargDens_def, hdens, hdrift, hgrowth, hscore]
  rw [hrew]
  have hd₁ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      Real.exp p.1 * cgmpDensity bimodalCgmpCenter bimodalCgmpStd p.1 true p.2) :=
    (Real.continuous_exp.comp continuous_fst).mul (hcd true)
  have hd₀ := hcd false
  have hdenom := hd₁.add hd₀
  have hdenom_ne : ∀ p : ℝ × EuclideanSpace ℝ (Fin 1),
      Real.exp p.1 * cgmpDensity bimodalCgmpCenter bimodalCgmpStd p.1 true p.2 +
        cgmpDensity bimodalCgmpCenter bimodalCgmpStd p.1 false p.2 ≠ 0 := by
    intro p; have hp := (bimodalCgmp_marg_pos p.1 p.2).ne'
    rw [bimodalMargDens_def, marginalDensity_def, integral_bool_count, bimodalCondDens_def,
      condDensity_def, condDensity_def, bimodalCgmpMass_def, bimodalCgmpMass_def] at hp
    simpa using hp
  refine Continuous.mul (Continuous.add (Continuous.add ?_ ?_) ?_) hdenom
  · exact ((hdenom.inv₀ hdenom_ne).smul (hd₁.smul continuous_const)).norm.pow 2
  · exact (hd₁.div hdenom hdenom_ne).pow 2
  · exact continuous_const.mul (((hdenom.inv₀ hdenom_ne).smul
      ((hd₁.smul (continuous_snd.sub he0).neg).add (hd₀.smul continuous_snd.neg))).norm.pow 2)

private lemma bimodalMargIntegrand_nonneg (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ bimodalMargIntegrand t x :=
  mul_nonneg (by positivity) (bimodalCgmp_marg_pos t x).le

private lemma bimodalMargIntegrand_le_cond (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    bimodalMargIntegrand t x ≤
      ∫ z, bimodalCgmpMass t z * bimodalCondIntegrand 0 t z x ∂Measure.count := by
  have hle := marginalTargetSq_le_integral_cond (lam := fun _ ↦ 1)
    (ρ := bimodalMargDens) (u₀ := bimodalMargDrift)
    (g := bimodalMargGrowth) (s := bimodalMargScore)
    (m := bimodalCgmpMass) (ρTilde := cgmpDensity bimodalCgmpCenter bimodalCgmpStd)
    (u₀Cond := bimodalCondDrift) (gCond := cgmpGrowthRate bimodalCgmpMass)
    (sCond := bimodalCondScore)
    (.of_forall fun z ↦ by
      rw [condDensity_def]
      exact mul_nonneg (bimodalCgmpMass_pos t z).le
        (cgmpDensity_pos (bimodalCgmpStd_pos t z) x).le)
    rfl (bimodalCgmp_marg_pos t x).ne'
    (bimodalCgmp_margDrift_eq t x) rfl (bimodalCgmp_margScore_eq t x)
    Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
    Integrable.of_finite
  dsimp only [bimodalMargIntegrand]
  refine hle.trans_eq (integral_congr_ae (.of_forall fun z ↦ ?_))
  dsimp only
  rw [condDensity_def, bimodalCondIntegrand_zero_eq]
  ring

private lemma bimodalCgmp_margTarget_integrable (t : ℝ) :
    Integrable (bimodalMargIntegrand t) volume := by
  have hmeas : AEStronglyMeasurable (bimodalMargIntegrand t) volume :=
    (bimodalCgmp_margTarget_continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable
  refine (bimodalCgmp_condLoss_integrable 0 t).integral_prod_right.mono' hmeas
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (bimodalMargIntegrand_nonneg t x)]; exact bimodalMargIntegrand_le_cond t x

private lemma bimodalCgmp_margTarget_integrable_t :
    IntegrableOn (fun t ↦ ∫ x, bimodalMargIntegrand t x) (Icc (0 : ℝ) 1) volume := by
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have hmeas : AEStronglyMeasurable (fun t ↦ ∫ x, bimodalMargIntegrand t x)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    bimodalCgmp_margTarget_continuous.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  set M₁ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1), (2 + 2 * ‖x‖ ^ 2) * stdGauss1D (euclidOneEquiv x)
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 2 * (Real.exp 1 * M₁))).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hcond_t := bimodalCgmp_condLoss_integrable 0 t
  have h00 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
  have h01 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
  have h02 : (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  have hs0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
  rw [Real.norm_of_nonneg (integral_nonneg (bimodalMargIntegrand_nonneg t))]
  have hz : ∀ z : Bool,
      bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand 0 t z x) ≤ Real.exp 1 * M₁ := by
    intro z
    have h_int_nn : 0 ≤ ∫ x, bimodalCondIntegrand 0 t z x :=
      integral_nonneg fun x ↦ (bimodalCondIntegrand_bound 0 t z x).1
    have h_int_le : (∫ x, bimodalCondIntegrand 0 t z x) ≤ M₁ := by
      dsimp only [M₁]; rw [← integral_affine_gaussian_eq 2 2 (bimodalCgmpCenter t z)]
      refine integral_mono (bimodal_slice_integrable 0 t z)
        (integrable_affine_gaussian 2 2 (bimodalCgmpCenter t z)) fun x ↦ ?_
      have hb := (bimodalCondIntegrand_bound 0 t z x).2
      simp only [bimodalVelNet_def, bimodalScoreNet_def, h00, h01, h02, hs0, norm_zero,
        zero_add, abs_zero, one_pow] at hb
      linarith [hb, stdGauss1D_nonneg (euclidOneEquiv (x - bimodalCgmpCenter t z))]
    exact mul_le_mul (bimodalCgmpMass_le_exp_one ht z) h_int_le h_int_nn (Real.exp_pos 1).le
  calc
    (∫ x, bimodalMargIntegrand t x)
      ≤ ∫ x, (∫ z : Bool, bimodalCgmpMass t z * bimodalCondIntegrand 0 t z x ∂Measure.count) :=
        integral_mono (bimodalCgmp_margTarget_integrable t) hcond_t.integral_prod_right
          (bimodalMargIntegrand_le_cond t)
    _ = ∫ z : Bool, (∫ x, bimodalCgmpMass t z * bimodalCondIntegrand 0 t z x) ∂Measure.count :=
        (MeasureTheory.integral_integral_swap hcond_t).symm
    _ = bimodalCgmpMass t true * (∫ x, bimodalCondIntegrand 0 t true x) +
          bimodalCgmpMass t false * (∫ x, bimodalCondIntegrand 0 t false x) := by
        rw [integral_bool_count, integral_const_mul, integral_const_mul]
    _ ≤ 2 * (Real.exp 1 * M₁) := by linarith [hz true, hz false]

/-- **Bimodal Unbalanced CGMP Constant-Difference Instantiation**: on the two-component unbalanced
CGMP (`Z = Bool`, `d = 1`, `Θ = EuclideanSpace ℝ (Fin 3)`, `ν = 1`, `lam = 1`), `usmLoss` targeting
the true marginal probability-flow drift, growth rate, and score equals `cusmLoss` plus
`usmCusmDiff` for every parameter vector `θ : EuclideanSpace ℝ (Fin 3)`. -/
theorem bimodalCgmp_usmLoss_eq_cusmLoss_add_const (θ : EuclideanSpace ℝ (Fin 3)) :
    usmLoss (fun _ ↦ 1) bimodalVelNet bimodalGrowthNet bimodalScoreNet
      bimodalMargDens bimodalMargDrift bimodalMargGrowth bimodalMargScore θ =
      cusmLoss Measure.count (fun _ ↦ 1) bimodalVelNet bimodalGrowthNet
        bimodalScoreNet bimodalCgmpMass (cgmpDensity bimodalCgmpCenter bimodalCgmpStd)
        bimodalCondDrift (cgmpGrowthRate bimodalCgmpMass) bimodalCondScore θ +
      usmCusmDiff Measure.count (fun _ ↦ 1) bimodalMargDens bimodalMargDrift
        bimodalMargScore bimodalMargGrowth bimodalCgmpMass
        (cgmpDensity bimodalCgmpCenter bimodalCgmpStd)
        bimodalCondDrift bimodalCondScore (cgmpGrowthRate bimodalCgmpMass) := by
  have hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖bimodalCondDrift t z x‖ ^ 2 + (cgmpGrowthRate bimodalCgmpMass t z x) ^ 2 +
        1 ^ 2 * ‖bimodalCondScore t z x‖ ^ 2) *
        condDensity bimodalCgmpMass (cgmpDensity bimodalCgmpCenter bimodalCgmpStd) t z x)
      ((Measure.count : Measure Bool).prod volume) := by
    intro t _
    refine (bimodalCgmp_condLoss_integrable 0 t).congr (.of_forall fun ⟨z, x⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    rw [condDensity_def, bimodalCondIntegrand_zero_eq]; ring
  have hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, bimodalCgmpMass t z *
      (∫ x, (‖bimodalCondDrift t z x‖ ^ 2 + (cgmpGrowthRate bimodalCgmpMass t z x) ^ 2 +
        1 ^ 2 * ‖bimodalCondScore t z x‖ ^ 2) *
        cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x) ∂Measure.count)
      (Icc (0 : ℝ) 1) volume := by
    simpa [bimodalCondIntegrand_zero_eq] using bimodalCgmp_condLoss_integrable_t 0
  have hcond_loss : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss 1 (bimodalVelNet θ t x) (bimodalGrowthNet θ t x) (bimodalScoreNet θ t x)
        (bimodalCondDrift t z x) (cgmpGrowthRate bimodalCgmpMass t z x) (bimodalCondScore t z x) *
        condDensity bimodalCgmpMass (cgmpDensity bimodalCgmpCenter bimodalCgmpStd) t z x)
      ((Measure.count : Measure Bool).prod volume) := by
    intro t _
    refine (bimodalCgmp_condLoss_integrable θ t).congr (.of_forall fun ⟨z, x⟩ ↦ ?_)
    dsimp only [Function.uncurry, bimodalCondIntegrand]
    rw [condDensity_def]; ring
  exact usmLoss_eq_cusmLoss_add_const θ
    (fun _ _ _ ↦ rfl) (fun t _ x ↦ bimodalCgmp_marg_pos t x)
    (fun t _ x ↦ bimodalCgmp_margDrift_eq t x) (fun _ _ _ ↦ rfl)
    (fun t _ x ↦ bimodalCgmp_margScore_eq t x)
    (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite)
    (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite)
    hcond_targ (fun t _ ↦ bimodalCgmp_margTarget_integrable t)
    hcond_targ_t bimodalCgmp_margTarget_integrable_t
    hcond_loss (bimodalCgmp_condLoss_integrable_t θ)

/-- **Gradient Equality on the Bimodal Unbalanced CGMP**: at `θ₀ = 0`, the Hilbert gradient of
`usmLoss` equals the Hilbert gradient of `cusmLoss`. -/
theorem bimodalCgmp_gradient_usmLoss_eq_gradient_cusmLoss :
    gradient (fun θ ↦ usmLoss (fun _ ↦ 1) bimodalVelNet bimodalGrowthNet
      bimodalScoreNet bimodalMargDens bimodalMargDrift bimodalMargGrowth bimodalMargScore θ) 0 =
    gradient (fun θ ↦ cusmLoss Measure.count (fun _ ↦ 1) bimodalVelNet
      bimodalGrowthNet bimodalScoreNet bimodalCgmpMass
      (cgmpDensity bimodalCgmpCenter bimodalCgmpStd)
      bimodalCondDrift (cgmpGrowthRate bimodalCgmpMass) bimodalCondScore θ) 0 := by
  have hfun : (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      usmLoss (fun _ ↦ 1) bimodalVelNet bimodalGrowthNet
        bimodalScoreNet bimodalMargDens bimodalMargDrift bimodalMargGrowth bimodalMargScore θ) =
      fun θ ↦ cusmLoss Measure.count (fun _ ↦ 1) bimodalVelNet bimodalGrowthNet
        bimodalScoreNet bimodalCgmpMass (cgmpDensity bimodalCgmpCenter bimodalCgmpStd)
        bimodalCondDrift (cgmpGrowthRate bimodalCgmpMass) bimodalCondScore θ +
        usmCusmDiff Measure.count (fun _ ↦ 1) bimodalMargDens bimodalMargDrift
          bimodalMargScore bimodalMargGrowth bimodalCgmpMass
          (cgmpDensity bimodalCgmpCenter bimodalCgmpStd)
          bimodalCondDrift bimodalCondScore (cgmpGrowthRate bimodalCgmpMass) :=
    funext bimodalCgmp_usmLoss_eq_cusmLoss_add_const
  simp only [gradient, hfun, fderiv_add_const]

/-- **Non-Triviality of the Bimodal CGMP Gradient**: at `θ₀ = 0`, the marginal objective gradient
$\nabla_{\bm{\theta}}\mathcal{L}_{\mathrm{USM}}(0)$ on the bimodal unbalanced CGMP is nonzero
(its `θ₁`-directional derivative equals $-2(e - 1) \ne 0$). -/
theorem bimodalCgmp_gradient_usmLoss_ne_zero :
    gradient (fun θ ↦ usmLoss (fun _ ↦ 1) bimodalVelNet bimodalGrowthNet
      bimodalScoreNet bimodalMargDens bimodalMargDrift bimodalMargGrowth bimodalMargScore θ) 0 ≠
      0 := by
  rw [bimodalCgmp_gradient_usmLoss_eq_gradient_cusmLoss]
  let Lcusm : EuclideanSpace ℝ (Fin 3) → ℝ := fun θ ↦
    cusmLoss Measure.count (fun _ ↦ 1) bimodalVelNet bimodalGrowthNet
      bimodalScoreNet bimodalCgmpMass (cgmpDensity bimodalCgmpCenter bimodalCgmpStd)
      bimodalCondDrift (cgmpGrowthRate bimodalCgmpMass) bimodalCondScore θ
  let K₂ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1),
    (2 * euclidOneEquiv x) * stdGauss1D (euclidOneEquiv x)
  have hK₂_eq : ∀ t z, (∫ x : EuclideanSpace ℝ (Fin 1),
      (2 * euclidOneEquiv (x - bimodalCgmpCenter t z)) *
        cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x) = K₂ := by
    intro t z; simp only [bimodalCgmpDensity_eq]
    exact integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (2 * euclidOneEquiv x) * stdGauss1D (euclidOneEquiv x)) (bimodalCgmpCenter t z)
  have hK₂_int : ∀ t z, Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (2 * euclidOneEquiv (x - bimodalCgmpCenter t z)) *
        cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x) volume := by
    intro t z
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (2 * euclidOneEquiv (x - bimodalCgmpCenter t z)) *
          cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x) := by
      simp only [bimodalCgmpDensity_eq, stdGauss1D]; fun_prop
    refine (integrable_affine_gaussian 1 1 (bimodalCgmpCenter t z)).mono'
      hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [bimodalCgmpDensity_eq, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (stdGauss1D_nonneg _), Nat.abs_ofNat, norm_euclidOne_sq]
    have hsq : 2 * |euclidOneEquiv (x - bimodalCgmpCenter t z)| ≤
        1 + 1 * (euclidOneEquiv (x - bimodalCgmpCenter t z)) ^ 2 := by
      nlinarith [sq_nonneg (1 - |euclidOneEquiv (x - bimodalCgmpCenter t z)|),
        sq_abs (euclidOneEquiv (x - bimodalCgmpCenter t z))]
    exact mul_le_mul_of_nonneg_right hsq (stdGauss1D_nonneg _)
  have hquad_all : ∀ θ : EuclideanSpace ℝ (Fin 3), Lcusm θ =
      (∫ t in Icc (0 : ℝ) 1, (1 + Real.exp t)) * ((θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2) -
        (2 * ∫ t in Icc (0 : ℝ) 1, Real.exp t) * (θ 0) -
        (2 * ∫ t in Icc (0 : ℝ) 1, Real.exp t) * (θ 1) +
        (∫ t in Icc (0 : ℝ) 1, (1 + Real.exp t) * K₂) * (θ 2) + Lcusm 0 := by
    intro θ
    dsimp only [Lcusm]
    rw [cusmLoss_def, cusmLoss_def]
    have hcongr : EqOn
        (fun t ↦ ∫ z, bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand θ t z x) ∂Measure.count)
        (fun t ↦ (1 + Real.exp t) * ((θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2) -
          2 * Real.exp t * (θ 0) - 2 * Real.exp t * (θ 1) +
          ((1 + Real.exp t) * K₂) * (θ 2) +
          ∫ z, bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand 0 t z x) ∂Measure.count)
        (Icc (0 : ℝ) 1) := by
      intro t _
      have hz_eq : ∀ z : Bool, (∫ x, bimodalCondIntegrand θ t z x) =
          (((θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2) -
            2 * (if z then (1 : ℝ) else 0) * (θ 0) -
            2 * (if z then (1 : ℝ) else 0) * (θ 1)) + K₂ * (θ 2) +
            ∫ x, bimodalCondIntegrand 0 t z x := by
        intro z
        set C₀ : ℝ := ((θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2) -
          2 * (if z then (1 : ℝ) else 0) * (θ 0) - 2 * (if z then (1 : ℝ) else 0) * (θ 1)
        let g1 : EuclideanSpace ℝ (Fin 1) → ℝ :=
          fun x ↦ C₀ * cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x
        let g2 : EuclideanSpace ℝ (Fin 1) → ℝ :=
          fun x ↦ ((2 * euclidOneEquiv (x - bimodalCgmpCenter t z)) *
            cgmpDensity bimodalCgmpCenter bimodalCgmpStd t z x) * (θ 2)
        let g3 : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ bimodalCondIntegrand 0 t z x
        have hg1 : Integrable g1 volume :=
          (integrable_cgmpDensity (η := bimodalCgmpCenter) (bimodalCgmpStd_pos t z)).const_mul C₀
        have hg2 : Integrable g2 volume := (hK₂_int t z).mul_const (θ 2)
        have hg3 : Integrable g3 volume := bimodal_slice_integrable 0 t z
        have h12 : Integrable (fun x ↦ g1 x + g2 x) volume := hg1.add hg2
        have h00 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
        have h01 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
        have h02 : (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
        have hpt : (fun x ↦ bimodalCondIntegrand θ t z x) = fun x ↦ (g1 x + g2 x) + g3 x := by
          funext x; dsimp only [g1, g2, g3]
          rw [bimodalCondIntegrand_eq, bimodalCondIntegrand_eq, bimodalCgmpDensity_eq,
            h00, h01, h02]
          have hv1 : ‖EuclideanSpace.single (0 : Fin 1) (θ 0) -
              EuclideanSpace.single 0 (if z then (1 : ℝ) else 0)‖ ^ 2 =
              (θ 0 - (if z then (1 : ℝ) else 0)) ^ 2 := by
            rw [norm_euclidOne_sq, map_sub, euclidOneEquiv_single, euclidOneEquiv_single]
          have hv0 : ‖EuclideanSpace.single (0 : Fin 1) (0 : ℝ) -
              EuclideanSpace.single 0 (if z then (1 : ℝ) else 0)‖ ^ 2 =
              (0 - (if z then (1 : ℝ) else 0)) ^ 2 := by
            rw [norm_euclidOne_sq, map_sub, euclidOneEquiv_single, euclidOneEquiv_single]
          have hs1 : ‖EuclideanSpace.single (0 : Fin 1) (θ 2) +
              (x - bimodalCgmpCenter t z)‖ ^ 2 =
              (θ 2 + euclidOneEquiv (x - bimodalCgmpCenter t z)) ^ 2 := by
            rw [norm_euclidOne_sq, map_add, euclidOneEquiv_single]
          have hs0 : ‖EuclideanSpace.single (0 : Fin 1) (0 : ℝ) +
              (x - bimodalCgmpCenter t z)‖ ^ 2 =
              (euclidOneEquiv (x - bimodalCgmpCenter t z)) ^ 2 := by
            rw [norm_euclidOne_sq, map_add, euclidOneEquiv_single]; ring
          rw [hv1, hv0, hs1, hs0]; simp only [C₀]; ring
        rw [hpt, integral_add h12 hg3, integral_add hg1 hg2]
        dsimp only [g1, g2, g3]
        rw [integral_const_mul, integral_mul_const,
          integral_cgmpDensity (bimodalCgmpStd_pos t z), mul_one, hK₂_eq t z]
      simp only [integral_bool_count, hz_eq, bimodalCgmpMass_def, ↓reduceIte, Bool.false_eq_true,
        Real.exp_zero]
      ring
    let f1 : ℝ → ℝ := fun t ↦ (1 + Real.exp t) * ((θ 0) ^ 2 + (θ 1) ^ 2 + (θ 2) ^ 2)
    let f2 : ℝ → ℝ := fun t ↦ 2 * Real.exp t * (θ 0)
    let f3 : ℝ → ℝ := fun t ↦ 2 * Real.exp t * (θ 1)
    let f4 : ℝ → ℝ := fun t ↦ ((1 + Real.exp t) * K₂) * (θ 2)
    let f5 : ℝ → ℝ :=
      fun t ↦ ∫ z, bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand 0 t z x) ∂Measure.count
    have h1 : IntegrableOn f1 (Icc (0 : ℝ) 1) volume :=
      ((continuous_const.add Real.continuous_exp).mul continuous_const).integrableOn_Icc
    have h2 : IntegrableOn f2 (Icc (0 : ℝ) 1) volume :=
      ((continuous_const.mul Real.continuous_exp).mul continuous_const).integrableOn_Icc
    have h3 : IntegrableOn f3 (Icc (0 : ℝ) 1) volume :=
      ((continuous_const.mul Real.continuous_exp).mul continuous_const).integrableOn_Icc
    have h4 : IntegrableOn f4 (Icc (0 : ℝ) 1) volume :=
      (Continuous.mul (Continuous.mul (continuous_const.add Real.continuous_exp) continuous_const)
        continuous_const).integrableOn_Icc
    have h5 : IntegrableOn f5 (Icc (0 : ℝ) 1) volume := bimodalCgmp_condLoss_integrable_t 0
    have h12 : IntegrableOn (fun t ↦ f1 t - f2 t) (Icc (0 : ℝ) 1) volume := h1.sub h2
    have h123 : IntegrableOn (fun t ↦ (f1 t - f2 t) - f3 t) (Icc (0 : ℝ) 1) volume := h12.sub h3
    have h1234 : IntegrableOn (fun t ↦ ((f1 t - f2 t) - f3 t) + f4 t) (Icc (0 : ℝ) 1) volume :=
      h123.add h4
    change (∫ t in Icc (0 : ℝ) 1,
        ∫ z, bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand θ t z x) ∂Measure.count) =
      _ + ∫ t in Icc (0 : ℝ) 1,
        ∫ z, bimodalCgmpMass t z * (∫ x, bimodalCondIntegrand 0 t z x) ∂Measure.count
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    change (∫ t in Icc (0 : ℝ) 1, (((f1 t - f2 t) - f3 t) + f4 t) + f5 t) = _
    rw [integral_add h1234 h5, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2]
    dsimp only [f1, f2, f3, f4, f5]
    rw [integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
      integral_const_mul (2 : ℝ) Real.exp]
  have hdiff : DifferentiableAt ℝ Lcusm 0 := by
    rw [funext hquad_all]
    have hp : ∀ i : Fin 3, DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ i) 0 :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    exact (((((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).const_mul _).sub
      ((hp 0).const_mul _)).sub ((hp 1).const_mul _)).add ((hp 2).const_mul _) |>.add_const _
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ s • EuclideanSpace.single 1 1
  have hquad_γ : Lcusm ∘ γ = fun s : ℝ ↦
      (∫ t in Icc (0 : ℝ) 1, (1 + Real.exp t)) * s ^ 2 -
        (2 * ∫ t in Icc (0 : ℝ) 1, Real.exp t) * s + Lcusm 0 := by
    funext s; dsimp only [Function.comp_apply, γ]; rw [hquad_all]
    have hs0 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = 0 := by simp
    have hs1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = 1 := by simp
    have hs2 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
    simp only [PiLp.smul_apply, hs0, hs1, hs2, smul_eq_mul, mul_zero, mul_one]; ring
  have hderiv_γ : HasDerivAt (Lcusm ∘ γ) (-(2 * ∫ t in Icc (0 : ℝ) 1, Real.exp t)) 0 := by
    rw [hquad_γ]
    simpa using
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (∫ t in Icc (0 : ℝ) 1, (1 + Real.exp t))).sub
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ∫ t in Icc (0 : ℝ) 1, Real.exp t))).add_const
        (Lcusm 0)
  intro hgrad
  have hfderiv : fderiv ℝ Lcusm 0 = 0 :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.injective (hgrad.trans (map_zero _).symm)
  have hγ0 : HasDerivAt γ (EuclideanSpace.single 1 1) 0 := by
    simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 3) 1)
  have hγ_eq : γ 0 = 0 := by simp [γ]
  have hchain : HasDerivAt (Lcusm ∘ γ) 0 0 := by
    have hcomp := hdiff.hasFDerivAt; rw [hfderiv] at hcomp
    simpa using (hγ_eq ▸ hcomp).comp_hasDerivAt 0 hγ0
  have hzero : -(2 * ∫ t in Icc (0 : ℝ) 1, Real.exp t) = 0 := hderiv_γ.unique hchain
  have hexp_int : (∫ t in Icc (0 : ℝ) 1, Real.exp t) = Real.exp 1 - 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_exp, Real.exp_zero]
  have hexp_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

end BimodalGaussianScore

end Papers.arxiv_2605_00545

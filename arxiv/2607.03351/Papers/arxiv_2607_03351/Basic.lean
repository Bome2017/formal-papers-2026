module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Setup and Automatic Debiased Machine Learning Basics

This module formalizes Section 2 and Section 2.1
of *Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`).

## Main declarations

- `Papers.arxiv_2607_03351.l2OutcomeModel`, `Papers.arxiv_2607_03351.marginalX`,
  `Papers.arxiv_2607_03351.marginalY`, `Papers.arxiv_2607_03351.regressionFn`: statistical
  model of covariate-outcome probability laws with finite second outcome moment, marginal laws, and
  canonical $L^2$-version regression function $\gamma_P(x) = \mathbb{E}_P[Y \mid X = x]$.
- `Papers.arxiv_2607_03351.IsAutoDMLOperator`, `Papers.arxiv_2607_03351.autoDMLLp`,
  `Papers.arxiv_2607_03351.autoDMLFunctional`: AutoDML operators, induced bounded linear
  operators on $L^2(P_X)$, and AutoDML functionals $\psi(P) = \mathbb{E}_P[m(X, \gamma_P)]$.
- `Papers.arxiv_2607_03351.rieszRep`,
  `Papers.arxiv_2607_03351.prop_existence_of_riesz_rep`: unique Riesz representer
  $\alpha_P \in L^2(P_X)$ and inner-product representation.
- `Papers.arxiv_2607_03351.estimatingFn`, `Papers.arxiv_2607_03351.doubleRobustness`,
  `Papers.arxiv_2607_03351.asymptoticVar`,
  `Papers.arxiv_2607_03351.asymptoticVar_eq_variance_add`,
  `Papers.arxiv_2607_03351.rieszPopLoss`,
  `Papers.arxiv_2607_03351.rieszPopLoss_eq_sq_error_sub`,
  `Papers.arxiv_2607_03351.rieszRep_minimizes_rieszPopLoss`,
  `Papers.arxiv_2607_03351.crossFitPsiHat`, `Papers.arxiv_2607_03351.crossFitVHat`:
  doubly robust estimating function, asymptotic variance decomposition, population Riesz loss
  characterization, and cross-fitted AutoDML estimators.

## Source correspondence

- `\label{sec:setup}`: `l2OutcomeModel`, `marginalX`, `marginalY`, `regressionFn`.
- `\label{dfn-autoDML}`, `\label{cond:msq}`: `IsAutoDMLOperator`,
  `autoDMLLp`, `autoDMLFunctional`.
- `\label{prop:existence-of-riesz-rep}`: `rieszRep`, `prop_existence_of_riesz_rep`.
- `\label{seq-autodml}`: `estimatingFn`, `doubleRobustness`, `asymptoticVar`,
  `asymptoticVar_eq_variance_add`, `rieszPopLoss`, `rieszPopLoss_eq_sq_error_sub`,
  `rieszRep_minimizes_rieszPopLoss`, `crossFitPsiHat`, `crossFitVHat`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2607_03351

section OutcomeModel

/-- All probability measures on `𝒳 × ℝ` with square-integrable outcome `Prod.snd`, corresponding
to the standing assumption $\mathbb{E}_P[Y^2] < \infty$ in Section 2. -/
@[expose] def l2OutcomeModel (𝒳 : Type*) [MeasurableSpace 𝒳] : Set (Measure (𝒳 × ℝ)) :=
  {P | IsProbabilityMeasure P ∧ MemLp Prod.snd 2 P}

theorem l2OutcomeModel_def (𝒳 : Type*) [MeasurableSpace 𝒳] :
    l2OutcomeModel 𝒳 = {P | IsProbabilityMeasure P ∧ MemLp Prod.snd 2 P} := rfl

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

@[simp]
theorem mem_l2OutcomeModel_iff {P : Measure (𝒳 × ℝ)} :
    P ∈ l2OutcomeModel 𝒳 ↔ IsProbabilityMeasure P ∧ MemLp Prod.snd 2 P := Iff.rfl

/-- Marginal distribution $P_X$ of the covariates on `𝒳` induced by `P : Measure (𝒳 × ℝ)`. -/
@[expose] def marginalX (P : Measure (𝒳 × ℝ)) : Measure 𝒳 :=
  P.map Prod.fst

theorem marginalX_def (P : Measure (𝒳 × ℝ)) : marginalX P = P.map Prod.fst := rfl

/-- Marginal distribution $P_Y$ of the outcome on `ℝ` induced by `P : Measure (𝒳 × ℝ)`. -/
@[expose] def marginalY (P : Measure (𝒳 × ℝ)) : Measure ℝ :=
  P.map Prod.snd

theorem marginalY_def (P : Measure (𝒳 × ℝ)) : marginalY P = P.map Prod.snd := rfl

instance instIsProbabilityMeasureMarginalX (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (marginalX P) := by
  rw [marginalX_def]; infer_instance

instance instIsProbabilityMeasureMarginalY (P : Measure (𝒳 × ℝ)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (marginalY P) := by
  rw [marginalY_def]; infer_instance

/-- Measurable version of the outcome regression function
$\gamma_P(x) = \mathbb{E}_P[Y \mid X = x]$ defined via the regular conditional distribution
`ProbabilityTheory.condDistrib Prod.snd Prod.fst P`. -/
@[expose] def regressionFn (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (x : 𝒳) : ℝ :=
  ∫ y : ℝ, y ∂(condDistrib Prod.snd Prod.fst P x)

theorem regressionFn_def (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (x : 𝒳) :
    regressionFn P x = ∫ y : ℝ, y ∂(condDistrib Prod.snd Prod.fst P x) := rfl

/-- Measurability of the canonical version `regressionFn P`. -/
@[fun_prop]
theorem measurable_regressionFn (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] :
    Measurable (regressionFn P) := by
  change Measurable (fun x ↦ ∫ y : ℝ, (fun p : 𝒳 × ℝ ↦ p.2) (x, y)
    ∂(condDistrib Prod.snd Prod.fst P x))
  exact (measurable_snd.stronglyMeasurable.integral_condDistrib).measurable

/-- `regressionFn P ∘ Prod.fst` is almost everywhere equal to `P[Prod.snd | σ(Prod.fst)]`. -/
theorem condExp_snd_ae_eq_regressionFn (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P]
    (hY : Integrable Prod.snd P) :
    P[Prod.snd | ‹MeasurableSpace 𝒳›.comap Prod.fst] =ᵐ[P]
      fun p : 𝒳 × ℝ ↦ regressionFn P p.1 :=
  condExp_ae_eq_integral_condDistrib' measurable_fst hY

/-- `regressionFn P` belongs to $L^2(P_X)$ whenever `Y ∈ L^2(P)`. -/
theorem memLp_regressionFn {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P]
    (hY : MemLp Prod.snd 2 P) : MemLp (regressionFn P) 2 (marginalX P) := by
  have hcond_ae := condExp_snd_ae_eq_regressionFn P (hY.integrable one_le_two)
  have hcomp_mem : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) 2 P :=
    (hY.condExp one_le_two).ae_eq hcond_ae
  rw [marginalX_def]
  exact (memLp_map_measure_iff (measurable_regressionFn P).aestronglyMeasurable
    measurable_fst.aemeasurable).mpr hcomp_mem

/-- Canonical $L^2(P_X)$ element of the outcome regression function `regressionFn P`. -/
def regressionLp (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (hY : MemLp Prod.snd 2 P) :
    Lp ℝ 2 (marginalX P) :=
  (memLp_regressionFn hY).toLp (regressionFn P)

theorem regressionLp_ae_eq (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (hY : MemLp Prod.snd 2 P) :
    (regressionLp P hY : 𝒳 → ℝ) =ᵐ[marginalX P] regressionFn P :=
  (memLp_regressionFn hY).coeFn_toLp

theorem regressionLp_comp_fst_ae_eq (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P]
    (hY : MemLp Prod.snd 2 P) :
    (fun p : 𝒳 × ℝ ↦ (regressionLp P hY : 𝒳 → ℝ) p.1) =ᵐ[P] fun p ↦ regressionFn P p.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (regressionLp_ae_eq P hY)

end OutcomeModel

section AutoDMLOperator

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- An **AutoDML operator** relative to a model `calP ⊆ l2OutcomeModel 𝒳` is a map
`M : (𝒳 → ℝ) → (𝒳 → ℝ)` sending measurable maps to measurable maps that is $P_X$-a.s. linear
and mean-square continuous on $L^2(P_X)$ for every `P ∈ calP` (Definition 1). -/
class IsAutoDMLOperator (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ)) : Prop where
  measurable_map : ∀ ν : 𝒳 → ℝ, Measurable ν → Measurable (M ν)
  add_ae : ∀ P ∈ calP, ∀ ν₁ ν₂ : 𝒳 → ℝ, Measurable ν₁ → MemLp ν₁ 2 (marginalX P) →
    Measurable ν₂ → MemLp ν₂ 2 (marginalX P) →
    M (ν₁ + ν₂) =ᵐ[marginalX P] M ν₁ + M ν₂
  smul_ae : ∀ P ∈ calP, ∀ (a : ℝ) (ν : 𝒳 → ℝ), Measurable ν → MemLp ν 2 (marginalX P) →
    M (a • ν) =ᵐ[marginalX P] a • M ν
  exists_msq_bound : ∀ P ∈ calP, ∃ κ ≥ (0 : ℝ), ∀ ν : 𝒳 → ℝ,
    Measurable ν → MemLp ν 2 (marginalX P) →
    MemLp (M ν) 2 (marginalX P) ∧
      ∫ x, (M ν x) ^ 2 ∂(marginalX P) ≤ κ * ∫ x, (ν x) ^ 2 ∂(marginalX P)

/-- Convenience linear combination congruence for AutoDML operators (`cond:lin`). -/
theorem IsAutoDMLOperator.linear_ae {calP : Set (Measure (𝒳 × ℝ))} {M : (𝒳 → ℝ) → (𝒳 → ℝ)}
    (hM : IsAutoDMLOperator calP M) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) {ν₁ ν₂ : 𝒳 → ℝ}
    (h₁m : Measurable ν₁) (h₁ : MemLp ν₁ 2 (marginalX P))
    (h₂m : Measurable ν₂) (h₂ : MemLp ν₂ 2 (marginalX P)) (a b : ℝ) :
    M (a • ν₁ + b • ν₂) =ᵐ[marginalX P] a • M ν₁ + b • M ν₂ := by
  have hsm₁ := hM.smul_ae P hP a ν₁ h₁m h₁
  have hsm₂ := hM.smul_ae P hP b ν₂ h₂m h₂
  have hadd := hM.add_ae P hP (a • ν₁) (b • ν₂)
    (h₁m.const_smul a) (h₁.const_smul a) (h₂m.const_smul b) (h₂.const_smul b)
  filter_upwards [hadd, hsm₁, hsm₂] with x hx ha hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ha hb ⊢
  rw [hx, ha, hb]

/-- Measurable canonical representative of `ν : Lp ℝ 2 μ` via `AEStronglyMeasurable.mk`. -/
def measurableRep {μ : Measure 𝒳} (ν : Lp ℝ 2 μ) : 𝒳 → ℝ :=
  (Lp.aestronglyMeasurable ν).mk (ν : 𝒳 → ℝ)

@[fun_prop]
theorem measurable_measurableRep {μ : Measure 𝒳} (ν : Lp ℝ 2 μ) :
    Measurable (measurableRep ν) :=
  (Lp.aestronglyMeasurable ν).stronglyMeasurable_mk.measurable

theorem measurableRep_ae_eq {μ : Measure 𝒳} (ν : Lp ℝ 2 μ) :
    (measurableRep ν) =ᵐ[μ] (ν : 𝒳 → ℝ) :=
  (Lp.aestronglyMeasurable ν).ae_eq_mk.symm

theorem memLp_measurableRep {μ : Measure 𝒳} (ν : Lp ℝ 2 μ) :
    MemLp (measurableRep ν) 2 μ :=
  (Lp.memLp ν).ae_eq (measurableRep_ae_eq ν).symm

/-- Mean-square continuity of `M` preserves `L^2(P_X)` membership. -/
theorem IsAutoDMLOperator.memLp_apply {calP : Set (Measure (𝒳 × ℝ))} {M : (𝒳 → ℝ) → (𝒳 → ℝ)}
    (hM : IsAutoDMLOperator calP M) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) {ν : 𝒳 → ℝ}
    (hνm : Measurable ν) (hν : MemLp ν 2 (marginalX P)) :
    MemLp (M ν) 2 (marginalX P) :=
  let ⟨_, _, hκ⟩ := hM.exists_msq_bound P hP
  (hκ ν hνm hν).1

/-- Construct an `IsAutoDMLOperator` from an extended `lintegral` mean-square bound, which
automatically prevents non-$L^2$ totalized Bochner `= 0` loopholes. -/
theorem IsAutoDMLOperator.of_lintegral_bound {calP : Set (Measure (𝒳 × ℝ))}
    {M : (𝒳 → ℝ) → (𝒳 → ℝ)}
    (hmeas : ∀ ν : 𝒳 → ℝ, Measurable ν → Measurable (M ν))
    (hadd : ∀ P ∈ calP, ∀ ν₁ ν₂ : 𝒳 → ℝ, Measurable ν₁ → MemLp ν₁ 2 (marginalX P) →
      Measurable ν₂ → MemLp ν₂ 2 (marginalX P) →
      M (ν₁ + ν₂) =ᵐ[marginalX P] M ν₁ + M ν₂)
    (hsmul : ∀ P ∈ calP, ∀ (a : ℝ) (ν : 𝒳 → ℝ), Measurable ν → MemLp ν 2 (marginalX P) →
      M (a • ν) =ᵐ[marginalX P] a • M ν)
    (hlin : ∀ P ∈ calP, ∃ κ ≥ (0 : ℝ), ∀ ν : 𝒳 → ℝ,
      Measurable ν → MemLp ν 2 (marginalX P) →
      ∫⁻ x, ENNReal.ofReal ((M ν x) ^ 2) ∂(marginalX P) ≤
        ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal ((ν x) ^ 2) ∂(marginalX P)) :
    IsAutoDMLOperator calP M where
  measurable_map := hmeas
  add_ae := hadd
  smul_ae := hsmul
  exists_msq_bound P hP := by
    obtain ⟨κ, hκ0, hκ⟩ := hlin P hP
    refine ⟨κ, hκ0, fun ν hνm hν ↦ ?_⟩
    have hMm : Measurable (M ν) := hmeas ν hνm
    have hν2_int : Integrable (fun x ↦ (ν x) ^ 2) (marginalX P) := hν.integrable_sq
    have hν_lin_ne_top : ∫⁻ x, ENNReal.ofReal ((ν x) ^ 2) ∂(marginalX P) ≠ ⊤ := by
      have hh := (integrableOn_univ.mp hν2_int.integrableOn).2
      have h_eq : (fun x ↦ ENNReal.ofReal ((ν x) ^ 2)) = fun x ↦ ‖(ν x) ^ 2‖ₑ := by
        ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (ν x))]
      rw [h_eq]; exact hh.ne
    have hM_lin_ne_top : ∫⁻ x, ENNReal.ofReal ((M ν x) ^ 2) ∂(marginalX P) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν_lin_ne_top) (hκ ν hνm hν)
    have hM2_int : Integrable (fun x ↦ (M ν x) ^ 2) (marginalX P) := by
      refine ⟨(hMm.pow_const 2).aestronglyMeasurable, ?_⟩
      change ∫⁻ x, ‖(M ν x) ^ 2‖ₑ ∂(marginalX P) < ⊤
      have h_eq : (fun x ↦ ‖(M ν x) ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal ((M ν x) ^ 2) := by
        ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (M ν x))]
      rw [h_eq]; exact lt_top_iff_ne_top.mpr hM_lin_ne_top
    have hM_mem : MemLp (M ν) 2 (marginalX P) :=
      (memLp_two_iff_integrable_sq hMm.aestronglyMeasurable).mpr hM2_int
    refine ⟨hM_mem, ?_⟩
    have h_lhs := ofReal_integral_eq_lintegral_ofReal hM2_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h_rhs := ofReal_integral_eq_lintegral_ofReal hν2_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h_le : ENNReal.ofReal (∫ x, (M ν x) ^ 2 ∂(marginalX P)) ≤
        ENNReal.ofReal (κ * ∫ x, (ν x) ^ 2 ∂(marginalX P)) := by
      rw [h_lhs, ENNReal.ofReal_mul hκ0, h_rhs]; exact hκ ν hνm hν
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hκ0 (integral_nonneg fun _ ↦ sq_nonneg _))).mp h_le

/-- If `ν₁ =ᵐ[P_X] ν₂` for measurable `L^2(P_X)` functions, then `M ν₁ =ᵐ[P_X] M ν₂`. -/
theorem IsAutoDMLOperator.ae_eq_congr {calP : Set (Measure (𝒳 × ℝ))}
    {M : (𝒳 → ℝ) → (𝒳 → ℝ)} (hM : IsAutoDMLOperator calP M) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) {ν₁ ν₂ : 𝒳 → ℝ} (h₁m : Measurable ν₁) (h₁ : MemLp ν₁ 2 (marginalX P))
    (h₂m : Measurable ν₂) (h₂ : MemLp ν₂ 2 (marginalX P)) (heq : ν₁ =ᵐ[marginalX P] ν₂) :
    M ν₁ =ᵐ[marginalX P] M ν₂ := by
  obtain ⟨κ, _, hκ⟩ := hM.exists_msq_bound P hP
  have hdiff_m : Measurable (ν₁ - ν₂) := h₁m.sub h₂m
  have hdiff_lp : MemLp (ν₁ - ν₂) 2 (marginalX P) := h₁.sub h₂
  have hdiff_zero : (fun x ↦ ((ν₁ - ν₂) x) ^ 2) =ᵐ[marginalX P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [heq] with x hx; simp [hx]
  have hint0 : ∫ x, ((ν₁ - ν₂) x) ^ 2 ∂(marginalX P) = 0 := by
    rw [integral_congr_ae hdiff_zero, integral_zero]
  have hMdiff_lp : MemLp (M (ν₁ - ν₂)) 2 (marginalX P) := (hκ (ν₁ - ν₂) hdiff_m hdiff_lp).1
  have hMdiff_le : ∫ x, (M (ν₁ - ν₂) x) ^ 2 ∂(marginalX P) ≤ 0 := by
    have h2 := (hκ (ν₁ - ν₂) hdiff_m hdiff_lp).2
    have h0' : ∫ x, (ν₁ - ν₂) x ^ 2 ∂(marginalX P) = 0 := hint0
    rw [h0', mul_zero] at h2
    exact h2
  have hMdiff_eq0 : ∫ x, (M (ν₁ - ν₂) x) ^ 2 ∂(marginalX P) = 0 :=
    le_antisymm hMdiff_le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hMdiff_ae0 : (fun x ↦ (M (ν₁ - ν₂) x) ^ 2) =ᵐ[marginalX P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hMdiff_lp.integrable_sq).mp hMdiff_eq0
  have hlin := hM.linear_ae hP h₁m h₁ h₂m h₂ 1 (-1)
  have hsub : (1 : ℝ) • ν₁ + (-1 : ℝ) • ν₂ = ν₁ - ν₂ := by
    ext x; simp [sub_eq_add_neg]
  rw [hsub] at hlin
  filter_upwards [hMdiff_ae0, hlin] with x hx hl
  have hM0 : M (ν₁ - ν₂) x = 0 := sq_eq_zero_iff.mp (by simpa using hx)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul] at hl
  linarith

/-- Mean-square bound on the norm-squared in `Lp ℝ 2 (marginalX P)`. -/
lemma IsAutoDMLOperator.integral_sq_measurableRep_le {calP : Set (Measure (𝒳 × ℝ))}
    {M : (𝒳 → ℝ) → (𝒳 → ℝ)} (hM : IsAutoDMLOperator calP M) {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) :
    ∃ κ ≥ (0 : ℝ), ∀ ν : Lp ℝ 2 (marginalX P),
      ∫ x, (M (measurableRep ν) x) ^ 2 ∂(marginalX P) ≤ κ * ‖ν‖ ^ 2 := by
  obtain ⟨κ, hκ0, hκ⟩ := hM.exists_msq_bound P hP
  refine ⟨κ, hκ0, fun ν ↦ ?_⟩
  have hle := (hκ (measurableRep ν) (measurable_measurableRep ν) (memLp_measurableRep ν)).2
  have heq : ∫ x, (measurableRep ν x) ^ 2 ∂(marginalX P) = ‖ν‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [measurableRep_ae_eq ν] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rwa [heq] at hle

/-- Bounded linear operator on `Lp ℝ 2 (marginalX P)` induced by an AutoDML operator `M`
(Section 2). -/
def autoDMLLp {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) :
    Lp ℝ 2 (marginalX P) →L[ℝ] Lp ℝ 2 (marginalX P) :=
  let f : Lp ℝ 2 (marginalX P) →ₗ[ℝ] Lp ℝ 2 (marginalX P) :=
    { toFun := fun ν ↦
        (hM.memLp_apply hP (measurable_measurableRep ν) (memLp_measurableRep ν)).toLp
          (M (measurableRep ν))
      map_add' := fun ν₁ ν₂ ↦ by
        apply Lp.ext
        have hae₁ := (hM.memLp_apply hP (measurable_measurableRep (ν₁ + ν₂))
          (memLp_measurableRep (ν₁ + ν₂))).coeFn_toLp
        have hae₂ := (hM.memLp_apply hP (measurable_measurableRep ν₁)
          (memLp_measurableRep ν₁)).coeFn_toLp
        have hae₃ := (hM.memLp_apply hP (measurable_measurableRep ν₂)
          (memLp_measurableRep ν₂)).coeFn_toLp
        have hcon := hM.ae_eq_congr hP (measurable_measurableRep (ν₁ + ν₂))
          (memLp_measurableRep (ν₁ + ν₂))
          ((measurable_measurableRep ν₁).add (measurable_measurableRep ν₂))
          ((memLp_measurableRep ν₁).add (memLp_measurableRep ν₂)) (by
            filter_upwards [measurableRep_ae_eq (ν₁ + ν₂), measurableRep_ae_eq ν₁,
              measurableRep_ae_eq ν₂, Lp.coeFn_add ν₁ ν₂] with x hx h1 h2 hadd
            simp only [Pi.add_apply] at hadd ⊢
            rw [hx, hadd, h1, h2])
        have haddM := IsAutoDMLOperator.add_ae (calP := calP) (M := M) P hP
          (measurableRep ν₁) (measurableRep ν₂) (measurable_measurableRep ν₁)
          (memLp_measurableRep ν₁) (measurable_measurableRep ν₂) (memLp_measurableRep ν₂)
        filter_upwards [hae₁, hae₂, hae₃, hcon, haddM,
          Lp.coeFn_add
            ((hM.memLp_apply hP (measurable_measurableRep ν₁) (memLp_measurableRep ν₁)).toLp
              (M (measurableRep ν₁)))
            ((hM.memLp_apply hP (measurable_measurableRep ν₂) (memLp_measurableRep ν₂)).toLp
              (M (measurableRep ν₂)))] with x e₁ e₂ e₃ hc ha eadd
        simp only [Pi.add_apply] at eadd ha ⊢
        rw [e₁, hc, ha, eadd, e₂, e₃]
      map_smul' := fun c ν ↦ by
        apply Lp.ext
        have hae₁ := (hM.memLp_apply hP (measurable_measurableRep (c • ν))
          (memLp_measurableRep (c • ν))).coeFn_toLp
        have hae₂ := (hM.memLp_apply hP (measurable_measurableRep ν)
          (memLp_measurableRep ν)).coeFn_toLp
        have hcon := hM.ae_eq_congr hP (measurable_measurableRep (c • ν))
          (memLp_measurableRep (c • ν)) ((measurable_measurableRep ν).const_smul c)
          ((memLp_measurableRep ν).const_smul c) (by
            filter_upwards [measurableRep_ae_eq (c • ν), measurableRep_ae_eq ν,
              Lp.coeFn_smul c ν] with x hx h1 hsm
            simp only [Pi.smul_apply] at hsm ⊢
            rw [hx, hsm, h1])
        have hsmM := IsAutoDMLOperator.smul_ae (calP := calP) (M := M) P hP c
          (measurableRep ν) (measurable_measurableRep ν) (memLp_measurableRep ν)
        filter_upwards [hae₁, hae₂, hcon, hsmM,
          Lp.coeFn_smul c
            ((hM.memLp_apply hP (measurable_measurableRep ν) (memLp_measurableRep ν)).toLp
              (M (measurableRep ν)))] with x e₁ e₂ hc hs esm
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at esm hs ⊢
        rw [e₁, hc, hs, esm, e₂] }
  let κ := (hM.integral_sq_measurableRep_le hP).choose
  let hκspec := (hM.integral_sq_measurableRep_le hP).choose_spec
  f.mkContinuous (Real.sqrt κ) fun ν ↦ by
    have hnorm_sq : ‖f ν‖ ^ 2 ≤ (Real.sqrt κ * ‖ν‖) ^ 2 := by
      have h1 : ‖f ν‖ ^ 2 = ∫ x, (M (measurableRep ν) x) ^ 2 ∂(marginalX P) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        have hae := (hM.memLp_apply hP (measurable_measurableRep ν)
          (memLp_measurableRep ν)).coeFn_toLp
        filter_upwards [hae] with x hx
        change ⟪(f ν : 𝒳 → ℝ) x, (f ν : 𝒳 → ℝ) x⟫_ℝ = _
        have hval : (f ν : 𝒳 → ℝ) x = M (measurableRep ν) x := hx
        rw [hval, RCLike.inner_apply, conj_trivial, sq]
      rw [h1, mul_pow, Real.sq_sqrt hκspec.1]
      exact hκspec.2 ν
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hnorm_sq

theorem autoDMLLp_ae_eq {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    {ν : 𝒳 → ℝ} (hνm : Measurable ν) (hν : MemLp ν 2 (marginalX P)) :
    (autoDMLLp M hP (hν.toLp ν) : 𝒳 → ℝ) =ᵐ[marginalX P] M ν := by
  have h1 := (hM.memLp_apply hP (measurable_measurableRep (hν.toLp ν))
    (memLp_measurableRep (hν.toLp ν))).coeFn_toLp
  have h2 := hM.ae_eq_congr hP (measurable_measurableRep (hν.toLp ν))
    (memLp_measurableRep (hν.toLp ν)) hνm hν
    ((measurableRep_ae_eq (hν.toLp ν)).trans hν.coeFn_toLp)
  filter_upwards [h1, h2] with x hx₁ hx₂
  exact hx₁.trans hx₂

theorem integral_autoDMLLp_eq {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    {ν : 𝒳 → ℝ} (hνm : Measurable ν) (hν : MemLp ν 2 (marginalX P)) :
    ∫ x, (autoDMLLp M hP (hν.toLp ν) : 𝒳 → ℝ) x ∂(marginalX P) =
      ∫ x, M ν x ∂(marginalX P) :=
  integral_congr_ae (autoDMLLp_ae_eq M hP hνm hν)

theorem autoDMLLp_regressionLp_ae_eq {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    [IsProbabilityMeasure P] (hY : MemLp Prod.snd 2 P) :
    (autoDMLLp M hP (regressionLp P hY) : 𝒳 → ℝ) =ᵐ[marginalX P]
      M (regressionFn P) :=
  autoDMLLp_ae_eq M hP (measurable_regressionFn P) (memLp_regressionFn hY)

/-- The **AutoDML functional** $\psi(P) = \mathbb{E}_P[m(X, \gamma_P)]$ (Definition 2).
Here `m x ν := M ν x`. -/
@[expose] def autoDMLFunctional (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (P : Measure (𝒳 × ℝ))
    [IsFiniteMeasure P] : ℝ :=
  ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P

theorem autoDMLFunctional_def (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (P : Measure (𝒳 × ℝ))
    [IsFiniteMeasure P] :
    autoDMLFunctional M P = ∫ p : 𝒳 × ℝ, M (regressionFn P) p.1 ∂P := rfl

theorem autoDMLFunctional_eq_integral_marginalX {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    [IsFiniteMeasure P] :
    autoDMLFunctional M P = ∫ x, M (regressionFn P) x ∂(marginalX P) := by
  rw [autoDMLFunctional_def, marginalX_def,
    integral_map measurable_fst.aemeasurable
      (hM.measurable_map (regressionFn P) (measurable_regressionFn P)).aestronglyMeasurable]

end AutoDMLOperator

section RieszRepresentation

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private def expContinuousLinear (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    [IsProbabilityMeasure P] :
    StrongDual ℝ (Lp ℝ 2 (marginalX P)) :=
  { toFun := fun ν ↦ ∫ x, (autoDMLLp M hP ν : 𝒳 → ℝ) x ∂(marginalX P)
    map_add' := fun ν₁ ν₂ ↦ by
      have h1 : Integrable (autoDMLLp M hP ν₁ : 𝒳 → ℝ) (marginalX P) :=
        (Lp.memLp _).integrable one_le_two
      have h2 : Integrable (autoDMLLp M hP ν₂ : 𝒳 → ℝ) (marginalX P) :=
        (Lp.memLp _).integrable one_le_two
      have h_eq : ∫ x, (autoDMLLp M hP (ν₁ + ν₂) : 𝒳 → ℝ) x ∂(marginalX P) =
          ∫ x, ((autoDMLLp M hP ν₁ : 𝒳 → ℝ) x +
            (autoDMLLp M hP ν₂ : 𝒳 → ℝ) x) ∂(marginalX P) := by
        rw [(autoDMLLp M hP).map_add ν₁ ν₂]
        exact integral_congr_ae (Lp.coeFn_add (autoDMLLp M hP ν₁) (autoDMLLp M hP ν₂))
      rw [h_eq, integral_add h1 h2]
    map_smul' := fun c ν ↦ by
      have h_eq : ∫ x, (autoDMLLp M hP (c • ν) : 𝒳 → ℝ) x ∂(marginalX P) =
          ∫ x, c * (autoDMLLp M hP ν : 𝒳 → ℝ) x ∂(marginalX P) := by
        rw [(autoDMLLp M hP).map_smul c ν]
        exact integral_congr_ae (Lp.coeFn_smul c (autoDMLLp M hP ν))
      rw [h_eq, integral_const_mul c _]
      rfl
    cont := by
      let u1 : Lp ℝ 2 (marginalX P) :=
        indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (marginalX P) Set.univ) (1 : ℝ)
      have h_eq : (fun ν : Lp ℝ 2 (marginalX P) ↦
          ∫ x, (autoDMLLp M hP ν : 𝒳 → ℝ) x ∂(marginalX P)) =
          fun ν ↦ ⟪u1, autoDMLLp M hP ν⟫_ℝ := by
        ext ν
        rw [L2.inner_indicatorConstLp_one, setIntegral_univ]
      rw [h_eq]
      exact (continuous_const.inner (autoDMLLp M hP).continuous) }

/-- Canonical $L^2(P_X)$ Riesz representer `α_P ∈ Lp ℝ 2 (marginalX P)` for an AutoDML operator
`M` via `InnerProductSpace.toDual` (Proposition 1 / `\label{prop:existence-of-riesz-rep}`). -/
def rieszRepLp {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) :
    Lp ℝ 2 (marginalX P) :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (marginalX P))).symm (expContinuousLinear calP M hP)

/-- Measurable canonical version $\alpha_P : \mathcal{X} \to \mathbb{R}$ of the Riesz representer
`rieszRepLp M hP hprob`. -/
def rieszRep {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) : 𝒳 → ℝ :=
  measurableRep (rieszRepLp M hP hprob)

@[fun_prop]
theorem measurable_rieszRep {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) : Measurable (rieszRep M hP hprob) :=
  measurable_measurableRep _

theorem rieszRep_ae_eq_rieszRepLp {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) :
    rieszRep M hP hprob =ᵐ[marginalX P] (rieszRepLp M hP hprob : 𝒳 → ℝ) :=
  measurableRep_ae_eq _

theorem memLp_rieszRep {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) : MemLp (rieszRep M hP hprob) 2 (marginalX P) :=
  memLp_measurableRep _

private lemma rieszRepLp_inner_eq {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) (ν_lp : Lp ℝ 2 (marginalX P)) :
    ∫ x, (autoDMLLp M hP ν_lp : 𝒳 → ℝ) x ∂(marginalX P) =
      ∫ x, (rieszRepLp M hP hprob : 𝒳 → ℝ) x * (ν_lp : 𝒳 → ℝ) x ∂(marginalX P) := by
  have h_eq := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Lp ℝ 2 (marginalX P))
    (x := rieszRepLp M hP hprob) (y := ν_lp)
  have hr : (InnerProductSpace.toDual ℝ (Lp ℝ 2 (marginalX P))) (rieszRepLp M hP hprob) =
      expContinuousLinear calP M hP :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (marginalX P))).apply_symm_apply
      (expContinuousLinear calP M hP)
  rw [hr] at h_eq
  change (∫ x, (autoDMLLp M hP ν_lp : 𝒳 → ℝ) x ∂(marginalX P)) =
    ⟪rieszRepLp M hP hprob, ν_lp⟫_ℝ at h_eq
  rw [L2.inner_def] at h_eq
  rw [h_eq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Riesz representer inner-product identity in `𝒳 → ℝ` form using `rieszRep`. -/
theorem rieszRep_spec {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) {ν : 𝒳 → ℝ} (hνm : Measurable ν)
    (hν : MemLp ν 2 (marginalX P)) :
    ∫ p : 𝒳 × ℝ, M ν p.1 ∂P = ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * ν p.1 ∂P := by
  have hL : ∫ p : 𝒳 × ℝ, M ν p.1 ∂P =
      ∫ x, (autoDMLLp M hP (hν.toLp ν) : 𝒳 → ℝ) x ∂(marginalX P) := by
    have hmap : ∫ p : 𝒳 × ℝ, M ν p.1 ∂P = ∫ x, M ν x ∂(marginalX P) :=
      (integral_map measurable_fst.aemeasurable
        (hM.measurable_map ν hνm).aestronglyMeasurable).symm
    exact hmap.trans (integral_autoDMLLp_eq M hP hνm hν).symm
  have hR : ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * ν p.1 ∂P =
      ∫ x, (rieszRepLp M hP hprob : 𝒳 → ℝ) x * (hν.toLp ν : 𝒳 → ℝ) x ∂(marginalX P) := by
    have hm1 : AEStronglyMeasurable (fun x ↦ rieszRep M hP hprob x * ν x) (marginalX P) :=
      ((measurable_rieszRep M hP hprob).mul hνm).aestronglyMeasurable
    have hmap : ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * ν p.1 ∂P =
        ∫ x, rieszRep M hP hprob x * ν x ∂(marginalX P) :=
      (integral_map measurable_fst.aemeasurable hm1).symm
    rw [hmap]
    refine integral_congr_ae ?_
    filter_upwards [rieszRep_ae_eq_rieszRepLp M hP hprob, hν.coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂]
  rw [hL, hR, rieszRepLp_inner_eq M hP hprob (hν.toLp ν)]

/-- **Existence and uniqueness of the Riesz representer**:
for every `P ∈ calP`, there exists a unique $\alpha_P \in L^2(P_X)$ such that
$\mathbb{E}_P[M(\nu)(X)] = \mathbb{E}_P[\alpha_P(X)\nu(X)]$ for all $\nu \in L^2(P_X)$, and in
particular $\psi(P) = \mathbb{E}_P[m(X, \gamma_P)] = \mathbb{E}_P[\alpha_P(X)\gamma_P(X)]$. -/
theorem prop_existence_of_riesz_rep {calP : Set (Measure (𝒳 × ℝ))}
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)}
    (hP : P ∈ calP) (hprob : IsProbabilityMeasure P) (hY : MemLp Prod.snd 2 P) :
    (∃! α : Lp ℝ 2 (marginalX P), ∀ (ν : 𝒳 → ℝ), Measurable ν → MemLp ν 2 (marginalX P) →
      ∫ p : 𝒳 × ℝ, M ν p.1 ∂P = ∫ p : 𝒳 × ℝ, (α : 𝒳 → ℝ) p.1 * ν p.1 ∂P) ∧
    autoDMLFunctional M P =
      ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * regressionFn P p.1 ∂P := by
  have hrep_fn : ∀ (ν : 𝒳 → ℝ), Measurable ν → MemLp ν 2 (marginalX P) →
      ∫ p : 𝒳 × ℝ, M ν p.1 ∂P =
        ∫ p : 𝒳 × ℝ, (rieszRepLp M hP hprob : 𝒳 → ℝ) p.1 * ν p.1 ∂P := by
    intro ν hνm hν
    rw [rieszRep_spec M hP hprob hνm hν]
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (rieszRep_ae_eq_rieszRepLp M hP hprob)] with p hp
    rw [hp]
  refine ⟨⟨rieszRepLp M hP hprob, hrep_fn, fun α hα ↦ ?_⟩, ?_⟩
  · apply Lp.ext
    have hdiff_m : Measurable (measurableRep (α - rieszRepLp M hP hprob)) :=
      measurable_measurableRep _
    have hdiff_lp : MemLp (measurableRep (α - rieszRepLp M hP hprob)) 2 (marginalX P) :=
      memLp_measurableRep _
    have h1 := hα _ hdiff_m hdiff_lp
    have h2 := hrep_fn _ hdiff_m hdiff_lp
    have hm_prod : Integrable (fun p : 𝒳 × ℝ ↦ (α : 𝒳 → ℝ) p.1 *
        measurableRep (α - rieszRepLp M hP hprob) p.1) P := by
      have h_int_x : Integrable (fun x ↦ (α : 𝒳 → ℝ) x *
          measurableRep (α - rieszRepLp M hP hprob) x) (marginalX P) :=
        (Lp.memLp α).integrable_mul hdiff_lp
      have hasm : AEStronglyMeasurable (fun x ↦ (α : 𝒳 → ℝ) x *
          measurableRep (α - rieszRepLp M hP hprob) x) (marginalX P) :=
        (Lp.aestronglyMeasurable α).mul hdiff_m.aestronglyMeasurable
      exact (integrable_map_measure hasm measurable_fst.aemeasurable).mp
        (by simpa [marginalX_def] using h_int_x)
    have hm_prod2 : Integrable (fun p : 𝒳 × ℝ ↦ (rieszRepLp M hP hprob : 𝒳 → ℝ) p.1 *
        measurableRep (α - rieszRepLp M hP hprob) p.1) P := by
      have h_int_x : Integrable (fun x ↦ (rieszRepLp M hP hprob : 𝒳 → ℝ) x *
          measurableRep (α - rieszRepLp M hP hprob) x) (marginalX P) :=
        (Lp.memLp _).integrable_mul hdiff_lp
      have hasm : AEStronglyMeasurable (fun x ↦ (rieszRepLp M hP hprob : 𝒳 → ℝ) x *
          measurableRep (α - rieszRepLp M hP hprob) x) (marginalX P) :=
        (Lp.aestronglyMeasurable _).mul hdiff_m.aestronglyMeasurable
      exact (integrable_map_measure hasm measurable_fst.aemeasurable).mp
        (by simpa [marginalX_def] using h_int_x)
    have hsub_zero : ∫ p : 𝒳 × ℝ,
        ((α : 𝒳 → ℝ) p.1 - (rieszRepLp M hP hprob : 𝒳 → ℝ) p.1) *
          measurableRep (α - rieszRepLp M hP hprob) p.1 ∂P = 0 := by
      have hrew : (fun p : 𝒳 × ℝ ↦ ((α : 𝒳 → ℝ) p.1 - (rieszRepLp M hP hprob : 𝒳 → ℝ) p.1) *
            measurableRep (α - rieszRepLp M hP hprob) p.1) =
          fun p ↦ (α : 𝒳 → ℝ) p.1 * measurableRep (α - rieszRepLp M hP hprob) p.1 -
            (rieszRepLp M hP hprob : 𝒳 → ℝ) p.1 *
              measurableRep (α - rieszRepLp M hP hprob) p.1 := by
        ext p; ring
      rw [hrew, integral_sub hm_prod hm_prod2, ← h1, ← h2, sub_self]
    have hsq_eq : ∫ x, ((α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) x) ^ 2
        ∂(marginalX P) = 0 := by
      have hasm : AEStronglyMeasurable
          (fun x ↦ ((α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) x) ^ 2)
          (marginalX P) :=
        (Lp.aestronglyMeasurable (α - rieszRepLp M hP hprob)).pow 2
      have hmap_eq : ∫ x, ((α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) x) ^ 2
            ∂(marginalX P) =
          ∫ p : 𝒳 × ℝ, ((α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) p.1) ^ 2 ∂P :=
        integral_map measurable_fst.aemeasurable hasm
      rw [hmap_eq, ← hsub_zero]
      refine integral_congr_ae ?_
      have hae1 : (fun p : 𝒳 × ℝ ↦
            ((α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) p.1)) =ᵐ[P]
          fun p ↦ (α : 𝒳 → ℝ) p.1 - (rieszRepLp M hP hprob : 𝒳 → ℝ) p.1 :=
        ae_of_ae_map measurable_fst.aemeasurable (Lp.coeFn_sub α (rieszRepLp M hP hprob))
      have hae2 : (fun p : 𝒳 × ℝ ↦ measurableRep (α - rieszRepLp M hP hprob) p.1) =ᵐ[P]
          fun p ↦ ((α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) p.1) :=
        ae_of_ae_map measurable_fst.aemeasurable (measurableRep_ae_eq _)
      filter_upwards [hae1, hae2] with p hp1 hp2
      rw [hp2, hp1, sq]
    have hae_sq0 : (fun x ↦ ((α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) x) ^ 2)
        =ᵐ[marginalX P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Lp.memLp (α - rieszRepLp M hP hprob)).integrable_sq).mp hsq_eq
    filter_upwards [hae_sq0, Lp.coeFn_sub α (rieszRepLp M hP hprob)] with x hx hsub
    have h0 : (α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) x = 0 :=
      sq_eq_zero_iff.mp (by simpa using hx)
    have h1 : (α - rieszRepLp M hP hprob : Lp ℝ 2 (marginalX P)) x =
        (α : 𝒳 → ℝ) x - (rieszRepLp M hP hprob : 𝒳 → ℝ) x := hsub
    linarith
  · rw [autoDMLFunctional_def]
    exact rieszRep_spec M hP hprob (measurable_regressionFn P) (memLp_regressionFn hY)

/-- Any measurable $L^2(P_X)$ function satisfying the Riesz inner product identity agrees
$P_X$-a.e. with `rieszRep M hP hprob`. -/
theorem rieszRep_ae_eq_of_spec {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hY : P ∈ l2OutcomeModel 𝒳) {α : 𝒳 → ℝ} (hαm : Measurable α)
    (hα : MemLp α 2 (marginalX P))
    (hspec : ∀ ν : 𝒳 → ℝ, Measurable ν → MemLp ν 2 (marginalX P) →
      ∫ p : 𝒳 × ℝ, M ν p.1 ∂P = ∫ p : 𝒳 × ℝ, α p.1 * ν p.1 ∂P) :
    α =ᵐ[marginalX P] rieszRep M hP hY.1 := by
  have hprob : IsProbabilityMeasure P := hY.1
  have hu := (prop_existence_of_riesz_rep M hP hprob hY.2).1.choose_spec.2
  have h1 : rieszRepLp M hP hprob = (prop_existence_of_riesz_rep M hP hprob hY.2).1.choose := by
    refine hu (rieszRepLp M hP hprob) fun ν hνm hν ↦ ?_
    rw [rieszRep_spec M hP hprob hνm hν]
    have hm1 : AEStronglyMeasurable (fun x ↦ rieszRep M hP hprob x * ν x) (marginalX P) :=
      ((measurable_rieszRep M hP hprob).mul hνm).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x ↦ (rieszRepLp M hP hprob : 𝒳 → ℝ) x * ν x)
        (marginalX P) := (Lp.aestronglyMeasurable _).mul hνm.aestronglyMeasurable
    have hae1 : ∫ p : 𝒳 × ℝ, rieszRep M hP hprob p.1 * ν p.1 ∂P =
        ∫ x, rieszRep M hP hprob x * ν x ∂(marginalX P) :=
      (integral_map measurable_fst.aemeasurable hm1).symm
    have hae2 : ∫ p : 𝒳 × ℝ, (rieszRepLp M hP hprob : 𝒳 → ℝ) p.1 * ν p.1 ∂P =
        ∫ x, (rieszRepLp M hP hprob : 𝒳 → ℝ) x * ν x ∂(marginalX P) :=
      (integral_map measurable_fst.aemeasurable hm2).symm
    rw [hae1, hae2]
    refine integral_congr_ae ?_
    filter_upwards [rieszRep_ae_eq_rieszRepLp M hP hprob] with x hx; rw [hx]
  have h2 : hα.toLp α = (prop_existence_of_riesz_rep M hP hprob hY.2).1.choose := by
    refine hu (hα.toLp α) fun ν hνm hν ↦ ?_
    rw [hspec ν hνm hν]
    have hm1 : AEStronglyMeasurable (fun x ↦ α x * ν x) (marginalX P) :=
      (hαm.mul hνm).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x ↦ (hα.toLp α : 𝒳 → ℝ) x * ν x) (marginalX P) :=
      (Lp.aestronglyMeasurable _).mul hνm.aestronglyMeasurable
    have hae1 : ∫ p : 𝒳 × ℝ, α p.1 * ν p.1 ∂P = ∫ x, α x * ν x ∂(marginalX P) :=
      (integral_map measurable_fst.aemeasurable hm1).symm
    have hae2 : ∫ p : 𝒳 × ℝ, (hα.toLp α : 𝒳 → ℝ) p.1 * ν p.1 ∂P =
        ∫ x, (hα.toLp α : 𝒳 → ℝ) x * ν x ∂(marginalX P) :=
      (integral_map measurable_fst.aemeasurable hm2).symm
    rw [hae1, hae2]
    refine integral_congr_ae ?_
    filter_upwards [hα.coeFn_toLp] with x hx; rw [hx]
  have hlp : hα.toLp α = rieszRepLp M hP hprob := h2.trans h1.symm
  filter_upwards [hα.coeFn_toLp, rieszRep_ae_eq_rieszRepLp M hP hprob] with x hx₁ hx₂
  rw [← hx₁, hlp, ← hx₂]

end RieszRepresentation

section AutoDMLEstimator

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Doubly robust estimating function for an AutoDML operator `M` (Section 2.1):
$\varphi(x, y, \gamma, \alpha, \psi) = M(\gamma)(x) + \alpha(x)(y - \gamma(x)) - \psi$. -/
@[expose] def estimatingFn (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (γ α : 𝒳 → ℝ) (ψ : ℝ) (p : 𝒳 × ℝ) : ℝ :=
  M γ p.1 + α p.1 * (p.2 - γ p.1) - ψ

omit [MeasurableSpace 𝒳] in
theorem estimatingFn_def (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (γ α : 𝒳 → ℝ) (ψ : ℝ) :
    estimatingFn M γ α ψ = fun p : 𝒳 × ℝ ↦ M γ p.1 + α p.1 * (p.2 - γ p.1) - ψ := rfl

omit [MeasurableSpace 𝒳] in
@[simp, grind =]
theorem estimatingFn_apply (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (γ α : 𝒳 → ℝ) (ψ : ℝ) (x : 𝒳) (y : ℝ) :
    estimatingFn M γ α ψ (x, y) = M γ x + α x * (y - γ x) - ψ := rfl

/-- Integrability of `p ↦ α p.1 * (p.2 - regressionFn P p.1)` when `α ∈ L^2(P_X)` and
`Y ∈ L^2(P)`. -/
lemma integrable_mul_sub_regressionFn {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    (hY : MemLp Prod.snd 2 P) {α : 𝒳 → ℝ} (hαm : Measurable α)
    (hα : MemLp α 2 (marginalX P)) :
    Integrable (fun p : 𝒳 × ℝ ↦ α p.1 * (p.2 - regressionFn P p.1)) P := by
  have hα_comp : MemLp (fun p : 𝒳 × ℝ ↦ α p.1) 2 P :=
    (memLp_map_measure_iff hαm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rwa [← marginalX_def])
  have hγ_comp : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) 2 P :=
    (memLp_map_measure_iff (measurable_regressionFn P).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← marginalX_def]; exact memLp_regressionFn hY)
  exact hα_comp.integrable_mul (hY.sub hγ_comp)

/-- Conditioning on `σ(Prod.fst)` eliminates `f(X) * (Y - γ_P(X))` in expectation whenever
`f(X) * (Y - γ_P(X))` is integrable and `Y ∈ L^2(P)`. -/
theorem integral_mul_sub_regressionFn_eq_zero_of_integrable {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hY : MemLp Prod.snd 2 P) {f : 𝒳 → ℝ} (hfm : Measurable f)
    (hf_int : Integrable (fun p : 𝒳 × ℝ ↦ f p.1 * (p.2 - regressionFn P p.1)) P) :
    ∫ p : 𝒳 × ℝ, f p.1 * (p.2 - regressionFn P p.1) ∂P = 0 := by
  let mX : MeasurableSpace (𝒳 × ℝ) := ‹MeasurableSpace 𝒳›.comap Prod.fst
  have hmX : mX ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have hf_meas : StronglyMeasurable[mX] (fun p : 𝒳 × ℝ ↦ f p.1) :=
    hfm.stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
  have hγ_comp : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) 2 P :=
    (memLp_map_measure_iff (measurable_regressionFn P).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← marginalX_def]; exact memLp_regressionFn hY)
  have hres_int : Integrable (fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1) P :=
    (hY.sub hγ_comp).integrable one_le_two
  have hγ_meas : StronglyMeasurable[mX] (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) :=
    (measurable_regressionFn P).stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
  have hcond_res : P[fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1 | mX] =ᵐ[P] 0 := by
    have hsub_fn : (fun p : 𝒳 × ℝ ↦ p.2 - regressionFn P p.1) =
        Prod.snd - fun p ↦ regressionFn P p.1 := rfl
    filter_upwards [condExp_sub (hY.integrable one_le_two) (hγ_comp.integrable one_le_two) mX,
      condExp_snd_ae_eq_regressionFn P (hY.integrable one_le_two)] with p hsub hce
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
    rw [hsub_fn, hsub, hce, condExp_of_stronglyMeasurable hmX hγ_meas
      (hγ_comp.integrable one_le_two), sub_self]
  rw [← integral_condExp hmX]
  refine integral_eq_zero_of_ae ?_
  have hmul_fn : (fun p : 𝒳 × ℝ ↦ f p.1 * (p.2 - regressionFn P p.1)) =
      (fun p ↦ f p.1) * fun p ↦ p.2 - regressionFn P p.1 := rfl
  have hf_int' : Integrable ((fun p : 𝒳 × ℝ ↦ f p.1) * fun p ↦ p.2 - regressionFn P p.1) P :=
    hf_int
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_meas hf_int' hres_int, hcond_res]
    with p hp1 hp2
  simp only [Pi.mul_apply, Pi.zero_apply] at hp1 hp2 ⊢
  rw [hmul_fn, hp1, hp2, mul_zero]

/-- Conditioning on `σ(Prod.fst)` eliminates `f(X) * (Y - γ_P(X))` in expectation whenever
`f ∈ L^2(P_X)` and `Y ∈ L^2(P)`. -/
theorem integral_mul_sub_regressionFn_eq_zero {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hY : MemLp Prod.snd 2 P)
    {f : 𝒳 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (marginalX P)) :
    ∫ p : 𝒳 × ℝ, f p.1 * (p.2 - regressionFn P p.1) ∂P = 0 :=
  integral_mul_sub_regressionFn_eq_zero_of_integrable hY hfm
    (integrable_mul_sub_regressionFn hY hfm hf)

/-- **Double robustness** of `estimatingFn` (Section 2.1): if `γ =ᵐ[P_X] γ_P` or
`α =ᵐ[P_X] α_P`, then `∫ φ(X, Y, γ, α, ψ(P)) dP = 0`. -/
theorem doubleRobustness {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    [IsProbabilityMeasure P] (hY : MemLp Prod.snd 2 P) {γ α : 𝒳 → ℝ} (hγm : Measurable γ)
    (hγ : MemLp γ 2 (marginalX P)) (hαm : Measurable α) (hα : MemLp α 2 (marginalX P))
    (hrob : γ =ᵐ[marginalX P] regressionFn P ∨ α =ᵐ[marginalX P] rieszRep M hP inferInstance) :
    ∫ p : 𝒳 × ℝ, estimatingFn M γ α (autoDMLFunctional M P) p ∂P = 0 := by
  have hMγ_int : Integrable (fun p : 𝒳 × ℝ ↦ M γ p.1) P := by
    have hasm : AEStronglyMeasurable (M γ) (marginalX P) :=
      (hM.measurable_map γ hγm).aestronglyMeasurable
    exact (integrable_map_measure hasm measurable_fst.aemeasurable).mp
      (by simpa [marginalX_def] using (hM.memLp_apply hP hγm hγ).integrable one_le_two)
  have hα_comp : MemLp (fun p : 𝒳 × ℝ ↦ α p.1) 2 P :=
    (memLp_map_measure_iff hαm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rwa [← marginalX_def])
  have hγ_comp : MemLp (fun p : 𝒳 × ℝ ↦ γ p.1) 2 P :=
    (memLp_map_measure_iff hγm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rwa [← marginalX_def])
  have hprod_int : Integrable (fun p : 𝒳 × ℝ ↦ α p.1 * (p.2 - γ p.1)) P :=
    hα_comp.integrable_mul (hY.sub hγ_comp)
  have hsub_int : ∫ p : 𝒳 × ℝ, estimatingFn M γ α (autoDMLFunctional M P) p ∂P =
      ∫ p : 𝒳 × ℝ, M γ p.1 + α p.1 * (p.2 - γ p.1) ∂P -
        ∫ _ : 𝒳 × ℝ, autoDMLFunctional M P ∂P :=
    integral_sub (f := fun p : 𝒳 × ℝ ↦ M γ p.1 + α p.1 * (p.2 - γ p.1))
      (g := fun _ : 𝒳 × ℝ ↦ autoDMLFunctional M P) (hMγ_int.add hprod_int) (integrable_const _)
  have hadd_int : ∫ p : 𝒳 × ℝ, M γ p.1 + α p.1 * (p.2 - γ p.1) ∂P =
      ∫ p : 𝒳 × ℝ, M γ p.1 ∂P + ∫ p : 𝒳 × ℝ, α p.1 * (p.2 - γ p.1) ∂P :=
    integral_add hMγ_int hprod_int
  rw [hsub_int, hadd_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rcases hrob with hγeq | hαeq
  · have hMeq : M γ =ᵐ[marginalX P] M (regressionFn P) :=
      hM.ae_eq_congr hP hγm hγ (measurable_regressionFn P) (memLp_regressionFn hY) hγeq
    have hM_int : ∫ p : 𝒳 × ℝ, M γ p.1 ∂P = autoDMLFunctional M P := by
      rw [autoDMLFunctional_def]
      exact integral_congr_ae (ae_of_ae_map measurable_fst.aemeasurable hMeq)
    have hres_eq : (fun p : 𝒳 × ℝ ↦ α p.1 * (p.2 - γ p.1)) =ᵐ[P]
        fun p ↦ α p.1 * (p.2 - regressionFn P p.1) := by
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hγeq] with p hp
      rw [hp]
    rw [hM_int, integral_congr_ae hres_eq, integral_mul_sub_regressionFn_eq_zero hY hαm hα]
    ring
  · have hM_riesz : ∫ p : 𝒳 × ℝ, M γ p.1 ∂P =
        ∫ p : 𝒳 × ℝ, α p.1 * γ p.1 ∂P := by
      rw [rieszRep_spec M hP inferInstance hγm hγ]
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hαeq] with p hp
      rw [hp]
    have h1 : Integrable (fun p : 𝒳 × ℝ ↦ α p.1 * (p.2 - regressionFn P p.1)) P :=
      integrable_mul_sub_regressionFn hY hαm hα
    have hγP_comp : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) 2 P :=
      (memLp_map_measure_iff (measurable_regressionFn P).aestronglyMeasurable
        measurable_fst.aemeasurable).mp (by rw [← marginalX_def]; exact memLp_regressionFn hY)
    have hsplit : (fun p : 𝒳 × ℝ ↦ α p.1 * (p.2 - γ p.1)) =
        fun p ↦ α p.1 * (p.2 - regressionFn P p.1) +
          (α p.1 * regressionFn P p.1 - α p.1 * γ p.1) := by
      ext p; ring
    have ha1 : Integrable (fun p : 𝒳 × ℝ ↦ α p.1 * regressionFn P p.1) P :=
      hα_comp.integrable_mul hγP_comp
    have ha2 : Integrable (fun p : 𝒳 × ℝ ↦ α p.1 * γ p.1) P :=
      hα_comp.integrable_mul hγ_comp
    have hψ_eq : autoDMLFunctional M P = ∫ p : 𝒳 × ℝ, α p.1 * regressionFn P p.1 ∂P := by
      rw [(prop_existence_of_riesz_rep M hP inferInstance hY).2]
      refine integral_congr_ae ?_
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hαeq] with p hp
      rw [hp]
    have hadd_s : ∫ p : 𝒳 × ℝ, α p.1 * (p.2 - regressionFn P p.1) +
        (α p.1 * regressionFn P p.1 - α p.1 * γ p.1) ∂P =
        ∫ p : 𝒳 × ℝ, α p.1 * (p.2 - regressionFn P p.1) ∂P +
          ∫ p : 𝒳 × ℝ, α p.1 * regressionFn P p.1 - α p.1 * γ p.1 ∂P :=
      integral_add h1 (ha1.sub ha2)
    have hsub_s : ∫ p : 𝒳 × ℝ, α p.1 * regressionFn P p.1 - α p.1 * γ p.1 ∂P =
        ∫ p : 𝒳 × ℝ, α p.1 * regressionFn P p.1 ∂P -
          ∫ p : 𝒳 × ℝ, α p.1 * γ p.1 ∂P :=
      integral_sub ha1 ha2
    rw [hsplit, hadd_s, integral_mul_sub_regressionFn_eq_zero hY hαm hα,
      hsub_s, hM_riesz, hψ_eq]
    ring

/-- Asymptotic variance $V_P = \mathbb{E}_P[\varphi(X, Y, \gamma_P, \alpha_P, \psi(P))^2]$
(Section 2.1). -/
@[expose] def asymptoticVar {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) : ℝ :=
  ∫ p : 𝒳 × ℝ,
    (estimatingFn M (regressionFn P) (rieszRep M hP hprob) (autoDMLFunctional M P) p) ^ 2 ∂P

theorem asymptoticVar_def {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) :
    asymptoticVar M hP hprob = ∫ p : 𝒳 × ℝ,
      (estimatingFn M (regressionFn P) (rieszRep M hP hprob) (autoDMLFunctional M P) p) ^ 2 ∂P :=
  rfl

theorem asymptoticVar_nonneg {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) : 0 ≤ asymptoticVar M hP hprob :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Asymptotic variance decomposition (Section 2.1):
$V_P = \mathrm{Var}_P(m(X, \gamma_P)) + \mathbb{E}_P[\alpha_P(X)^2 (Y - \gamma_P(X))^2]$
and also equals
$\mathrm{Var}_P(m(X, \gamma_P)) + \mathbb{E}_P[\alpha_P(X)^2 \mathrm{Var}_P(Y \mid X)]$. -/
theorem asymptoticVar_eq_variance_add {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    [IsProbabilityMeasure P] (hY : MemLp Prod.snd 2 P)
    (hprod : MemLp (fun p : 𝒳 × ℝ ↦
      rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1)) 2 P) :
    asymptoticVar M hP inferInstance =
      Var[fun p : 𝒳 × ℝ ↦ M (regressionFn P) p.1; P] +
        ∫ p : 𝒳 × ℝ, rieszRep M hP inferInstance p.1 ^ 2 *
          (p.2 - regressionFn P p.1) ^ 2 ∂P ∧
    asymptoticVar M hP inferInstance =
      Var[fun p : 𝒳 × ℝ ↦ M (regressionFn P) p.1; P] +
        ∫ p : 𝒳 × ℝ, rieszRep M hP inferInstance p.1 ^ 2 *
          Var[Prod.snd; P | ‹MeasurableSpace 𝒳›.comap Prod.fst] p ∂P := by
  let mX : MeasurableSpace (𝒳 × ℝ) := ‹MeasurableSpace 𝒳›.comap Prod.fst
  have hmX : mX ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have hMγ_lp : MemLp (fun p : 𝒳 × ℝ ↦ M (regressionFn P) p.1) 2 P :=
    (memLp_map_measure_iff (hM.measurable_map _ (measurable_regressionFn P)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp
      (by rw [← marginalX_def]
          exact hM.memLp_apply hP (measurable_regressionFn P) (memLp_regressionFn hY))
  have h_center_lp : MemLp (fun p : 𝒳 × ℝ ↦ M (regressionFn P) p.1 - autoDMLFunctional M P) 2 P :=
    hMγ_lp.sub (memLp_const _)
  have hvar_eq : Var[fun p : 𝒳 × ℝ ↦ M (regressionFn P) p.1; P] =
      ∫ p : 𝒳 × ℝ, (M (regressionFn P) p.1 - autoDMLFunctional M P) ^ 2 ∂P := by
    rw [variance_eq_integral hMγ_lp.aemeasurable]
    rfl
  have hcross : ∫ p : 𝒳 × ℝ, (M (regressionFn P) p.1 - autoDMLFunctional M P) *
      (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1)) ∂P = 0 := by
    have hm1 : Measurable (fun x : 𝒳 ↦
        (M (regressionFn P) x - autoDMLFunctional M P) * rieszRep M hP inferInstance x) :=
      ((hM.measurable_map _ (measurable_regressionFn P)).sub measurable_const).mul
        (measurable_rieszRep M hP inferInstance)
    have h_int : Integrable (fun p : 𝒳 × ℝ ↦
        ((M (regressionFn P) p.1 - autoDMLFunctional M P) * rieszRep M hP inferInstance p.1) *
          (p.2 - regressionFn P p.1)) P := by
      have h_eq : (fun p : 𝒳 × ℝ ↦
          ((M (regressionFn P) p.1 - autoDMLFunctional M P) * rieszRep M hP inferInstance p.1) *
            (p.2 - regressionFn P p.1)) =
          fun p ↦ (M (regressionFn P) p.1 - autoDMLFunctional M P) *
            (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1)) := by
        ext p; ring
      rw [h_eq]
      exact h_center_lp.integrable_mul hprod
    have h_zero := integral_mul_sub_regressionFn_eq_zero_of_integrable hY hm1 h_int
    simpa [mul_assoc] using h_zero
  have h_split : asymptoticVar M hP inferInstance =
      Var[fun p : 𝒳 × ℝ ↦ M (regressionFn P) p.1; P] +
        ∫ p : 𝒳 × ℝ, rieszRep M hP inferInstance p.1 ^ 2 *
          (p.2 - regressionFn P p.1) ^ 2 ∂P := by
    rw [asymptoticVar_def, hvar_eq]
    have hrew : (fun p : 𝒳 × ℝ ↦
        (estimatingFn M (regressionFn P) (rieszRep M hP inferInstance)
          (autoDMLFunctional M P) p) ^ 2) =
        fun p ↦ (M (regressionFn P) p.1 - autoDMLFunctional M P) ^ 2 +
          (2 * ((M (regressionFn P) p.1 - autoDMLFunctional M P) *
            (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1))) +
            rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2) := by
      ext p; simp only [estimatingFn]; ring
    have h_i1 : Integrable (fun p : 𝒳 × ℝ ↦
        (M (regressionFn P) p.1 - autoDMLFunctional M P) ^ 2) P := h_center_lp.integrable_sq
    have h_i2 : Integrable (fun p : 𝒳 × ℝ ↦
        2 * ((M (regressionFn P) p.1 - autoDMLFunctional M P) *
          (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1)))) P :=
      (h_center_lp.integrable_mul hprod).const_mul 2
    have h_i3 : Integrable (fun p : 𝒳 × ℝ ↦
        rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2) P := by
      have hsq : (fun p : 𝒳 × ℝ ↦
          rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2) =
          fun p ↦ (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1)) ^ 2 := by
        ext p; ring
      rw [hsq]
      exact hprod.integrable_sq
    have hadd1 : ∫ p : 𝒳 × ℝ,
        (M (regressionFn P) p.1 - autoDMLFunctional M P) ^ 2 +
          (2 * ((M (regressionFn P) p.1 - autoDMLFunctional M P) *
            (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1))) +
            rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2) ∂P =
        ∫ p : 𝒳 × ℝ, (M (regressionFn P) p.1 - autoDMLFunctional M P) ^ 2 ∂P +
          ∫ p : 𝒳 × ℝ,
            (2 * ((M (regressionFn P) p.1 - autoDMLFunctional M P) *
              (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1))) +
              rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2) ∂P :=
      integral_add h_i1 (h_i2.add h_i3)
    have hadd2 : ∫ p : 𝒳 × ℝ,
        2 * ((M (regressionFn P) p.1 - autoDMLFunctional M P) *
          (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1))) +
          rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2 ∂P =
        ∫ p : 𝒳 × ℝ, 2 * ((M (regressionFn P) p.1 - autoDMLFunctional M P) *
          (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1))) ∂P +
          ∫ p : 𝒳 × ℝ, rieszRep M hP inferInstance p.1 ^ 2 *
            (p.2 - regressionFn P p.1) ^ 2 ∂P :=
      integral_add h_i2 h_i3
    rw [hrew, hadd1, hadd2, integral_const_mul, hcross, mul_zero, zero_add]
  refine ⟨h_split, ?_⟩
  rw [h_split]
  congr 1
  have hprod_int : Integrable (fun p : 𝒳 × ℝ ↦
      rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2) P := by
    have hsq : (fun p : 𝒳 × ℝ ↦
        rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2) =
        fun p ↦ (rieszRep M hP inferInstance p.1 * (p.2 - regressionFn P p.1)) ^ 2 := by
      ext p; ring
    rw [hsq]
    exact hprod.integrable_sq
  have hα_sm : StronglyMeasurable[mX] (fun p : 𝒳 × ℝ ↦ rieszRep M hP inferInstance p.1 ^ 2) :=
    ((measurable_rieszRep M hP inferInstance).pow_const 2).stronglyMeasurable.comp_measurable
      (comap_measurable Prod.fst)
  have hγ_comp : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) 2 P :=
    (memLp_map_measure_iff (measurable_regressionFn P).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rw [← marginalX_def]; exact memLp_regressionFn hY)
  have hres_sq_int : Integrable (fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) ^ 2) P :=
    (hY.sub hγ_comp).integrable_sq
  have hvar_eq_cond : Var[Prod.snd; P | mX] =ᵐ[P]
      P[fun p : 𝒳 × ℝ ↦ (p.2 - regressionFn P p.1) ^ 2 | mX] := by
    rw [condVar]
    refine condExp_congr_ae ?_
    filter_upwards [condExp_snd_ae_eq_regressionFn P (hY.integrable one_le_two)] with p hp
    simp only [Pi.pow_apply, Pi.sub_apply] at hp ⊢
    rw [hp]
  have hmul_fn : (fun p : 𝒳 × ℝ ↦ rieszRep M hP inferInstance p.1 ^ 2 *
      (p.2 - regressionFn P p.1) ^ 2) =
      (fun p ↦ rieszRep M hP inferInstance p.1 ^ 2) *
        fun p ↦ (p.2 - regressionFn P p.1) ^ 2 := rfl
  have hprod_int' : Integrable ((fun p : 𝒳 × ℝ ↦ rieszRep M hP inferInstance p.1 ^ 2) *
      fun p ↦ (p.2 - regressionFn P p.1) ^ 2) P := hprod_int
  have h_pull := condExp_mul_of_stronglyMeasurable_left hα_sm hprod_int' hres_sq_int
  rw [← integral_condExp hmX (f := fun p : 𝒳 × ℝ ↦
        rieszRep M hP inferInstance p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2)]
  refine integral_congr_ae ?_
  filter_upwards [h_pull, hvar_eq_cond] with p hp hv
  simp only [Pi.mul_apply] at hp
  rw [hmul_fn, hp, hv]

/-- Population Riesz loss $\mathbb{E}_P[\alpha(X)^2 - 2 M(\alpha)(X)]$ (Section 2.1). -/
@[expose] def rieszPopLoss (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (P : Measure (𝒳 × ℝ)) (α : 𝒳 → ℝ) : ℝ :=
  ∫ p : 𝒳 × ℝ, α p.1 ^ 2 - 2 * M α p.1 ∂P

theorem rieszPopLoss_def (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (P : Measure (𝒳 × ℝ)) (α : 𝒳 → ℝ) :
    rieszPopLoss M P α = ∫ p : 𝒳 × ℝ, α p.1 ^ 2 - 2 * M α p.1 ∂P := rfl

/-- Exact population Riesz loss identity (Section 2.1):
$\mathbb{E}_P[\alpha(X)^2 - 2 M(\alpha)(X)] =
\mathbb{E}_P[(\alpha(X) - \alpha_P(X))^2] - \mathbb{E}_P[\alpha_P(X)^2]$. -/
theorem rieszPopLoss_eq_sq_error_sub {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    [IsProbabilityMeasure P] {α : 𝒳 → ℝ} (hαm : Measurable α)
    (hα : MemLp α 2 (marginalX P)) :
    rieszPopLoss M P α =
      ∫ p : 𝒳 × ℝ, (α p.1 - rieszRep M hP inferInstance p.1) ^ 2 ∂P -
        ∫ p : 𝒳 × ℝ, rieszRep M hP inferInstance p.1 ^ 2 ∂P := by
  have hα_comp : MemLp (fun p : 𝒳 × ℝ ↦ α p.1) 2 P :=
    (memLp_map_measure_iff hαm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rwa [← marginalX_def])
  have hαP_comp : MemLp (fun p : 𝒳 × ℝ ↦ rieszRep M hP inferInstance p.1) 2 P :=
    (memLp_map_measure_iff (measurable_rieszRep M hP inferInstance).aestronglyMeasurable
      measurable_fst.aemeasurable).mp
      (by rw [← marginalX_def]; exact memLp_rieszRep M hP inferInstance)
  have hMα_int : Integrable (fun p : 𝒳 × ℝ ↦ M α p.1) P := by
    have hasm : AEStronglyMeasurable (M α) (marginalX P) :=
      (hM.measurable_map α hαm).aestronglyMeasurable
    exact (integrable_map_measure hasm measurable_fst.aemeasurable).mp
      (by simpa [marginalX_def] using (hM.memLp_apply hP hαm hα).integrable one_le_two)
  have h1 : Integrable (fun p : 𝒳 × ℝ ↦ α p.1 ^ 2) P := hα_comp.integrable_sq
  have h2 : Integrable (fun p : 𝒳 × ℝ ↦ 2 * M α p.1) P := hMα_int.const_mul 2
  have h3 : Integrable (fun p : 𝒳 × ℝ ↦ 2 * (rieszRep M hP inferInstance p.1 * α p.1)) P :=
    (hαP_comp.integrable_mul hα_comp).const_mul 2
  have h4 : Integrable (fun p : 𝒳 × ℝ ↦ rieszRep M hP inferInstance p.1 ^ 2) P :=
    hαP_comp.integrable_sq
  have hsub_int : ∫ p : 𝒳 × ℝ, (α p.1 - rieszRep M hP inferInstance p.1) ^ 2 ∂P =
      (∫ p : 𝒳 × ℝ, α p.1 ^ 2 ∂P -
        ∫ p : 𝒳 × ℝ, 2 * (rieszRep M hP inferInstance p.1 * α p.1) ∂P) +
        ∫ p : 𝒳 × ℝ, rieszRep M hP inferInstance p.1 ^ 2 ∂P := by
    have hsub_rew : (fun p : 𝒳 × ℝ ↦ (α p.1 - rieszRep M hP inferInstance p.1) ^ 2) =
        fun p ↦ (α p.1 ^ 2 - 2 * (rieszRep M hP inferInstance p.1 * α p.1)) +
          rieszRep M hP inferInstance p.1 ^ 2 := by
      ext p; ring
    have hadd_i : ∫ p : 𝒳 × ℝ, (α p.1 ^ 2 - 2 * (rieszRep M hP inferInstance p.1 * α p.1)) +
        rieszRep M hP inferInstance p.1 ^ 2 ∂P =
        ∫ p : 𝒳 × ℝ, α p.1 ^ 2 - 2 * (rieszRep M hP inferInstance p.1 * α p.1) ∂P +
          ∫ p : 𝒳 × ℝ, rieszRep M hP inferInstance p.1 ^ 2 ∂P :=
      integral_add (h1.sub h3) h4
    have hsub_i : ∫ p : 𝒳 × ℝ, α p.1 ^ 2 - 2 * (rieszRep M hP inferInstance p.1 * α p.1) ∂P =
        ∫ p : 𝒳 × ℝ, α p.1 ^ 2 ∂P -
          ∫ p : 𝒳 × ℝ, 2 * (rieszRep M hP inferInstance p.1 * α p.1) ∂P :=
      integral_sub h1 h3
    rw [hsub_rew, hadd_i, hsub_i]
  have hloss_sub : ∫ p : 𝒳 × ℝ, α p.1 ^ 2 - 2 * M α p.1 ∂P =
      ∫ p : 𝒳 × ℝ, α p.1 ^ 2 ∂P - ∫ p : 𝒳 × ℝ, 2 * M α p.1 ∂P :=
    integral_sub h1 h2
  rw [rieszPopLoss_def, hloss_sub, integral_const_mul,
    rieszRep_spec M hP inferInstance hαm hα, ← integral_const_mul, hsub_int]
  ring

/-- The true Riesz representer minimizes the population Riesz loss over measurable $L^2(P_X)$
functions (Section 2.1). -/
theorem rieszRep_minimizes_rieszPopLoss {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [hM : IsAutoDMLOperator calP M] {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    [IsProbabilityMeasure P] {α : 𝒳 → ℝ} (hαm : Measurable α)
    (hα : MemLp α 2 (marginalX P)) :
    rieszPopLoss M P (rieszRep M hP inferInstance) ≤ rieszPopLoss M P α := by
  rw [rieszPopLoss_eq_sq_error_sub M hP (measurable_rieszRep M hP inferInstance)
      (memLp_rieszRep M hP inferInstance),
    rieszPopLoss_eq_sq_error_sub M hP hαm hα]
  simp only [sub_self, zero_pow two_ne_zero, integral_zero]
  linarith [integral_nonneg (μ := P) fun p ↦ sq_nonneg (α p.1 - rieszRep M hP inferInstance p.1)]

/-- Cross-fitted point estimator $\hat\psi$ from Section 2.1 on a partition `I : Fin K → Finset ι`
of a sample `(X, Y) : ι → 𝒳 × ℝ` with `n = #S`. -/
@[expose] def crossFitPsiHat {ι : Type*} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (n : ℕ) {K : ℕ}
    (I : Fin K → Finset ι) (γHat αHat : Fin K → 𝒳 → ℝ) (sample : ι → 𝒳 × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I k,
    (M (γHat k) (sample i).1 + αHat k (sample i).1 * ((sample i).2 - γHat k (sample i).1))

/-- Cross-fitted asymptotic variance estimator $\hat V$ from Section 2.1. -/
@[expose] def crossFitVHat {ι : Type*} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (n : ℕ) {K : ℕ}
    (I : Fin K → Finset ι) (γHat αHat : Fin K → 𝒳 → ℝ) (sample : ι → 𝒳 × ℝ) : ℝ :=
  let psiHat := crossFitPsiHat M n I γHat αHat sample
  (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I k,
    (M (γHat k) (sample i).1 + αHat k (sample i).1 * ((sample i).2 - γHat k (sample i).1) -
      psiHat) ^ 2

omit [MeasurableSpace 𝒳] in
theorem crossFitPsiHat_def {ι : Type*} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (n : ℕ) {K : ℕ}
    (I : Fin K → Finset ι) (γHat αHat : Fin K → 𝒳 → ℝ) (sample : ι → 𝒳 × ℝ) :
    crossFitPsiHat M n I γHat αHat sample =
      (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I k,
        (M (γHat k) (sample i).1 +
          αHat k (sample i).1 * ((sample i).2 - γHat k (sample i).1)) := rfl

omit [MeasurableSpace 𝒳] in
theorem crossFitVHat_def {ι : Type*} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (n : ℕ) {K : ℕ}
    (I : Fin K → Finset ι) (γHat αHat : Fin K → 𝒳 → ℝ) (sample : ι → 𝒳 × ℝ) :
    crossFitVHat M n I γHat αHat sample =
      (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I k,
        (estimatingFn M (γHat k) (αHat k)
          (crossFitPsiHat M n I γHat αHat sample) (sample i)) ^ 2 := rfl

end AutoDMLEstimator

end Papers.arxiv_2607_03351

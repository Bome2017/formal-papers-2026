module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritam Basu, "The Information Content of
   Krylov Observables: A Machine Learning Approach", arXiv:2607.17346 (v2),
   https://arxiv.org/abs/2607.17346, DOI: https://doi.org/10.1103/hqts-lp2n. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17346.IntegrableCFT
public import Papers.arxiv_2607_17346.KrylovWigner
public import Papers.arxiv_2607_17346.PopulationScore
public import Papers.arxiv_2607_17346.SpeckleConcentration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Asymmetry Bound for Normalized Wigner Negativity

Formalization of Section 6.4 (`sec:mechbound`: `def:decomp`, `eq:decomp`, `thm:gap`, `eq:bound`,
`eq:gap`, `cor:endpoints`, `eq:Fformula`) and Remark `rem:modelfree` of `arXiv:2607.17346v2`
("The Information Content of Krylov Observables: A Machine Learning Approach", Ritam Basu).

## Main declarations

- `Papers.«arxiv-2607.17346».speckleShare`,
  `Papers.«arxiv-2607.17346».specklePredictableFraction`,
  `Papers.«arxiv-2607.17346».specklePredictableFraction_eq_populationR2`: the speckle variance share
  `F = Var(B) / Var(Y)` and `C`-predictable fraction `ρ² = Var(E[B | C]) / Var(B)`.
- `Papers.«arxiv-2607.17346».log_normalizedNegativity_eq`: exact decomposition
  `log χ = log N - log ‖S‖`.
- `Papers.«arxiv-2607.17346».variance_add_eq_of_cov_eq_zero`: orthogonal variance addition
  `Var[A + B] = Var[A] + Var[B]` under `(D1)`.
- `Papers.«arxiv-2607.17346».forward_populationR2_le_of_decomp`,
  `Papers.«arxiv-2607.17346».forward_populationR2_le_of_measurable_envelope`,
  `Papers.«arxiv-2607.17346».forward_populationR2_eq_of_measurable_envelope`: forward upper bound
  on `R²_⋆(C → Y)` under `(D1)`–`(D2)`.
- `Papers.«arxiv-2607.17346».movingAvgFilter`,
  `Papers.«arxiv-2607.17346».variance_uniformAvg_le_of_cov_bound`,
  `Papers.«arxiv-2607.17346».reverse_populationR2_ge_of_movingAvg`: reverse lower bound
  `R²_⋆(Y → C) ≥ 1 - η` via linear moving-average filtering.
- `Papers.«arxiv-2607.17346».asymmetry_gap_bound`: combined population and trained directional
  asymmetry lower bound (`thm:gap`, `eq:gap`).
- `Papers.«arxiv-2607.17346».speckleShare_zero_of_ae_zero`,
  `Papers.«arxiv-2607.17346».variance_half_neg_log_eq_pi_sq_div_twentyfour`,
  `Papers.«arxiv-2607.17346».gridAvgSpeckleShare_eq`: integrable and chaotic endpoints
  (`cor:endpoints`, `eq:Fformula`).
- `Papers.«arxiv-2607.17346».populationR2_eq_of_joint_map_eq`: distribution-only / model-free
  invariance of `populationR2` (`rem:modelfree`).
- `Papers.«arxiv-2607.17346».chaoticSpeckleModelMeasure`,
  `Papers.«arxiv-2607.17346».chaoticSpeckleModel_gap_gt`: domain-authentic Gaussian-envelope plus
  `Exp(1)` log-speckle witness proving joint non-vacuity and strict positive gap `> 1 / 10`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_17346

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Speckle Decomposition, Ratios, and Forward Upper Bound (`def:decomp`, `thm:gap`) -/

section SpeckleDecomposition

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]

/-- Exact logarithmic identity `log χ = log N - log ‖S‖` (`eq:decomp`). -/
theorem log_normalizedNegativity_eq {N : ℝ} (hN : 0 < N) {S : ℂ} (hS : S ≠ 0) :
    Real.log (normalizedNegativity N S) = Real.log N - Real.log ‖S‖ := by
  rw [normalizedNegativity_def, Real.log_div hN.ne' (norm_ne_zero_iff.mpr hS)]

/-- Speckle variance share `F = Var[B; P] / Var[Y; P]` (`def:decomp`). -/
noncomputable def speckleShare (B Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  Var[B; P] / Var[Y; P]

/-- Definitional unfolding of `speckleShare`. -/
theorem speckleShare_def (B Y : Ω → ℝ) (P : Measure Ω) :
    speckleShare B Y P = Var[B; P] / Var[Y; P] := by rfl

/-- `speckleShare` is always nonnegative. -/
theorem speckleShare_nonneg (B Y : Ω → ℝ) (P : Measure Ω) : 0 ≤ speckleShare B Y P :=
  div_nonneg (variance_nonneg B P) (variance_nonneg Y P)

/-- `C`-predictable speckle fraction `ρ² = Var[E[B | C]; P] / Var[B; P]` (`def:decomp`). -/
noncomputable def specklePredictableFraction (C : Ω → α) (B : Ω → ℝ) (P : Measure Ω) : ℝ :=
  Var[ProbabilityTheory.condExpGiven C B P; P] / Var[B; P]

/-- Definitional unfolding of `specklePredictableFraction`. -/
theorem specklePredictableFraction_def (C : Ω → α) (B : Ω → ℝ) (P : Measure Ω) :
    specklePredictableFraction C B P =
      Var[ProbabilityTheory.condExpGiven C B P; P] / Var[B; P] := by rfl

/-- `specklePredictableFraction` is always nonnegative. -/
theorem specklePredictableFraction_nonneg (C : Ω → α) (B : Ω → ℝ) (P : Measure Ω) :
    0 ≤ specklePredictableFraction C B P :=
  div_nonneg (variance_nonneg _ P) (variance_nonneg B P)

/-- When `0 < Var[B; P]`, `specklePredictableFraction C B P` coincides with `populationR2 C B P`. -/
theorem specklePredictableFraction_eq_populationR2 {C : Ω → α} {B : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hC : Measurable C) (hB : MemLp B 2 P) (hVarB : 0 < Var[B; P]) :
    specklePredictableFraction C B P = populationR2 C B P :=
  (populationR2_eq_variance_condExpGiven_div hC hB hVarB).symm

/-- `specklePredictableFraction C B P` is bounded above by `1`. -/
theorem specklePredictableFraction_le_one {C : Ω → α} {B : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hC : Measurable C) (hB : MemLp B 2 P) :
    specklePredictableFraction C B P ≤ 1 := by
  rw [specklePredictableFraction_def]
  rcases (variance_nonneg B P).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [← specklePredictableFraction_def, specklePredictableFraction_eq_populationR2 hC hB hpos]
    exact populationR2_le_one C B P

/-- Exact law-of-total-variance numerator identity
`∫ condVarGiven C B P = (1 - ρ²) * Var[B; P]`. -/
theorem integral_condVarGiven_eq_one_sub_specklePredictableFraction_mul
    {C : Ω → α} {B : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hC : Measurable C)
    (hB : MemLp B 2 P) (hVarB : 0 < Var[B; P]) :
    ∫ ω, ProbabilityTheory.condVarGiven C B P ω ∂P =
      (1 - specklePredictableFraction C B P) * Var[B; P] := by
  rw [specklePredictableFraction_eq_populationR2 hC hB hVarB,
    ProbabilityTheory.integral_condVarGiven hC B,
    integral_sub_condExpGiven_sq_eq hC hB]

/-- Orthogonal variance addition `Var[A + B] = Var[A] + Var[B]` when `cov[A, B; P] = 0`
(`def:decomp` hypothesis `(D1)`). -/
theorem variance_add_eq_of_cov_eq_zero {A B : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hcov : cov[A, B; P] = 0) :
    Var[fun ω ↦ A ω + B ω; P] = Var[A; P] + Var[B; P] := by
  rw [variance_fun_add hA hB, hcov, mul_zero, add_zero]

private lemma condVarGiven_comp_add_ae {C : Ω → α} {g : α → ℝ} {ξ : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hC : Measurable C) (hg : Measurable g) (hgC : MemLp (g ∘ C) 2 P)
    (hξ : MemLp ξ 2 P) :
    ProbabilityTheory.condVarGiven C (fun ω ↦ g (C ω) + ξ ω) P =ᵐ[P]
      ProbabilityTheory.condVarGiven C ξ P := by
  have hm : MeasurableSpace.comap C ‹_› ≤ mΩ := hC.comap_le
  have hadd := ProbabilityTheory.condVar_add_ae (m := MeasurableSpace.comap C ‹_›) hgC hξ
  have hgC_sm : StronglyMeasurable[MeasurableSpace.comap C ‹_›] (g ∘ C) :=
    (hg.comp (comap_measurable C)).stronglyMeasurable
  have hgC_int : Integrable (g ∘ C) P := hgC.integrable one_le_two
  have hv0 : Var[g ∘ C; P | MeasurableSpace.comap C ‹_›] = 0 :=
    ProbabilityTheory.condVar_of_stronglyMeasurable_eq_zero (hm := hm) hgC_sm hgC_int
  have hcov0 : cov[g ∘ C, ξ; P | MeasurableSpace.comap C ‹_›] = 0 :=
    ProbabilityTheory.condCov_of_stronglyMeasurable_left (hm := hm) hgC_sm hgC_int
  filter_upwards [hadd] with ω h1
  rw [ProbabilityTheory.condVarGiven_def,
    show (fun ω' ↦ g (C ω') + ξ ω') = (g ∘ C) + ξ from rfl, h1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0, hcov0, Pi.zero_apply, mul_zero,
    zero_add, ProbabilityTheory.condVarGiven_def]

/-- Conditional variance of a sum `R + B` satisfies the `L²` reverse triangle bound
`E[Var(B | C)] - 2 * √(E[Var(R | C)] * E[Var(B | C)]) ≤ E[Var(Y | C)]` when `Y =ᵐ[P] R + B`. -/
theorem integral_condVarGiven_sub_le_integral_condVarGiven {C : Ω → α} {R B Y : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hC : Measurable C) (hR : MemLp R 2 P)
    (hB : MemLp B 2 P) (hYeq : Y =ᵐ[P] fun ω ↦ R ω + B ω) :
    ∫ ω, ProbabilityTheory.condVarGiven C B P ω ∂P -
        2 * Real.sqrt ((∫ ω, ProbabilityTheory.condVarGiven C R P ω ∂P) *
          (∫ ω, ProbabilityTheory.condVarGiven C B P ω ∂P)) ≤
      ∫ ω, ProbabilityTheory.condVarGiven C Y P ω ∂P := by
  let Z_R : Ω → ℝ := fun ω ↦ R ω - ProbabilityTheory.condExpGiven C R P ω
  let Z_B : Ω → ℝ := fun ω ↦ B ω - ProbabilityTheory.condExpGiven C B P ω
  let Z_Y : Ω → ℝ := fun ω ↦ Y ω - ProbabilityTheory.condExpGiven C Y P ω
  have hZR : MemLp Z_R 2 P := by
    rw [show Z_R = R - ProbabilityTheory.condExpGiven C R P from rfl,
      ProbabilityTheory.condExpGiven_def]
    exact hR.sub (hR.condExp one_le_two)
  have hZB : MemLp Z_B 2 P := by
    rw [show Z_B = B - ProbabilityTheory.condExpGiven C B P from rfl,
      ProbabilityTheory.condExpGiven_def]
    exact hB.sub (hB.condExp one_le_two)
  have hce_sum :
      ProbabilityTheory.condExpGiven C Y P =ᵐ[P]
        fun ω ↦ ProbabilityTheory.condExpGiven C R P ω +
          ProbabilityTheory.condExpGiven C B P ω := by
    rw [ProbabilityTheory.condExpGiven_def, ProbabilityTheory.condExpGiven_def,
      ProbabilityTheory.condExpGiven_def]
    refine (condExp_congr_ae hYeq).trans ?_
    exact condExp_add (hR.integrable one_le_two) (hB.integrable one_le_two) _
  have hZY_eq : Z_Y =ᵐ[P] fun ω ↦ Z_R ω + Z_B ω := by
    filter_upwards [hYeq, hce_sum] with ω h1 h2
    dsimp only [Z_Y, Z_R, Z_B]
    rw [h1, h2]
    ring
  have hsq_eq : (fun ω ↦ Z_Y ω ^ 2) =ᵐ[P]
      fun ω ↦ Z_R ω ^ 2 + 2 * (Z_R ω * Z_B ω) + Z_B ω ^ 2 := by
    filter_upwards [hZY_eq] with ω hω
    rw [hω]; ring
  have hZR_sq : Integrable (fun ω ↦ Z_R ω ^ 2) P := hZR.integrable_sq
  have hZB_sq : Integrable (fun ω ↦ Z_B ω ^ 2) P := hZB.integrable_sq
  have hZRB : Integrable (fun ω ↦ Z_R ω * Z_B ω) P := hZR.integrable_mul hZB
  have hint_Y : ∫ ω, Z_Y ω ^ 2 ∂P = ∫ ω, ProbabilityTheory.condVarGiven C Y P ω ∂P :=
    (ProbabilityTheory.integral_condVarGiven hC Y).symm
  have hint_R : ∫ ω, Z_R ω ^ 2 ∂P = ∫ ω, ProbabilityTheory.condVarGiven C R P ω ∂P :=
    (ProbabilityTheory.integral_condVarGiven hC R).symm
  have hint_B : ∫ ω, Z_B ω ^ 2 ∂P = ∫ ω, ProbabilityTheory.condVarGiven C B P ω ∂P :=
    (ProbabilityTheory.integral_condVarGiven hC B).symm
  have hcs :
      |∫ ω, Z_R ω * Z_B ω ∂P| ≤
        Real.sqrt ((∫ ω, Z_R ω ^ 2 ∂P) * (∫ ω, Z_B ω ^ 2 ∂P)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hZR hZB)
  have h12 : Integrable (fun ω ↦ Z_R ω ^ 2 + 2 * (Z_R ω * Z_B ω)) P :=
    hZR_sq.add (hZRB.const_mul 2)
  have hexp :
      ∫ ω, Z_Y ω ^ 2 ∂P =
        ∫ ω, Z_R ω ^ 2 ∂P + 2 * ∫ ω, Z_R ω * Z_B ω ∂P + ∫ ω, Z_B ω ^ 2 ∂P := by
    rw [integral_congr_ae hsq_eq, integral_add h12 hZB_sq,
      integral_add hZR_sq (hZRB.const_mul 2), integral_const_mul]
  rw [← hint_Y, ← hint_R, ← hint_B, hexp]
  have hRnn : 0 ≤ ∫ ω, Z_R ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hneg := neg_le_of_abs_le hcs
  linarith

/-- **Forward asymmetry bound (`thm:gap`, `eq:bound`)**: if `Y =ᵐ[P] A + B + ξ`, then
$$R^2_\star(C \to Y) \le 1 - (1 - \rho^2) F + 2\sqrt{(1 - \rho^2) F \cdot
  \frac{\mathbb E[\mathrm{Var}(A + \xi \mid C)]}{\mathrm{Var}(Y)}}.$$ -/
theorem forward_populationR2_le_of_decomp {C : Ω → α} {A B ξ Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hC : Measurable C) (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hξ : MemLp ξ 2 P) (hYeq : Y =ᵐ[P] fun ω ↦ A ω + B ω + ξ ω)
    (hVarY : 0 < Var[Y; P]) (hVarB : 0 < Var[B; P]) :
    let errC := ∫ ω, ProbabilityTheory.condVarGiven C (fun ω ↦ A ω + ξ ω) P ω ∂P
    let ρ2 := specklePredictableFraction C B P
    let F := speckleShare B Y P
    populationR2 C Y P ≤
      1 - (1 - ρ2) * F + 2 * Real.sqrt ((1 - ρ2) * F * (errC / Var[Y; P])) := by
  intro errC ρ2 F
  have hR : MemLp (fun ω ↦ A ω + ξ ω) 2 P := hA.add hξ
  have hYeq' : Y =ᵐ[P] fun ω ↦ (A ω + ξ ω) + B ω :=
    hYeq.mono fun ω hω ↦ by dsimp only; linarith
  have hlb := integral_condVarGiven_sub_le_integral_condVarGiven hC hR hB hYeq'
  have hB_eq : ∫ ω, ProbabilityTheory.condVarGiven C B P ω ∂P = (1 - ρ2) * Var[B; P] :=
    integral_condVarGiven_eq_one_sub_specklePredictableFraction_mul hC hB hVarB
  rw [hB_eq] at hlb
  change (1 - ρ2) * Var[B; P] - 2 * Real.sqrt (errC * ((1 - ρ2) * Var[B; P])) ≤
    ∫ ω, ProbabilityTheory.condVarGiven C Y P ω ∂P at hlb
  have hlb' := div_le_div_of_nonneg_right hlb hVarY.le
  rw [sub_div] at hlb'
  have hF_eq : (1 - ρ2) * Var[B; P] / Var[Y; P] = (1 - ρ2) * F := by
    dsimp only [F]; rw [speckleShare_def]; ring
  have herr_eq :
      2 * Real.sqrt (errC * ((1 - ρ2) * Var[B; P])) / Var[Y; P] =
        2 * Real.sqrt ((1 - ρ2) * F * (errC / Var[Y; P])) := by
    have hVsq : Var[Y; P] = Real.sqrt (Var[Y; P] ^ 2) := (Real.sqrt_sq hVarY.le).symm
    have hnn : 0 ≤ errC * ((1 - ρ2) * Var[B; P]) := by
      have h1 : 0 ≤ errC :=
        integral_nonneg_of_ae (ProbabilityTheory.condVarGiven_nonneg C (fun ω ↦ A ω + ξ ω) P)
      have h2 : 0 ≤ 1 - ρ2 := sub_nonneg.mpr (specklePredictableFraction_le_one hC hB)
      exact mul_nonneg h1 (mul_nonneg h2 hVarB.le)
    rw [mul_div_assoc]
    conv_lhs => enter [2]; rw [hVsq, ← Real.sqrt_div hnn]
    congr 2
    dsimp only [F]
    rw [speckleShare_def]
    field_simp [hVarY.ne']
  rw [hF_eq, herr_eq] at hlb'
  rw [populationR2_def]
  linarith

/-- **Forward bound under a measurable envelope `A = g ∘ C` and noise `ξ`**: when `A = g ∘ C` is
`C`-measurable and `∫ ξ^2 ∂P ≤ ε_sq`, `E[Var(A + ξ | C)] ≤ ε_sq`, yielding the clean noise-rate
error `2 * √((1 - ρ²) * F * (ε_sq / Var[Y]))` (zero error when `ξ = 0`). -/
theorem forward_populationR2_le_of_measurable_envelope {C : Ω → α} {g : α → ℝ} {B ξ Y : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hC : Measurable C) (hg : Measurable g)
    (hgC : MemLp (g ∘ C) 2 P) (hB : MemLp B 2 P) (hξ : MemLp ξ 2 P)
    (hYeq : Y =ᵐ[P] fun ω ↦ g (C ω) + B ω + ξ ω) (hVarY : 0 < Var[Y; P]) (hVarB : 0 < Var[B; P])
    {ε_sq : ℝ} (hξ_bound : ∫ ω, ξ ω ^ 2 ∂P ≤ ε_sq) :
    let ρ2 := specklePredictableFraction C B P
    let F := speckleShare B Y P
    populationR2 C Y P ≤
      1 - (1 - ρ2) * F + 2 * Real.sqrt ((1 - ρ2) * F * (ε_sq / Var[Y; P])) := by
  intro ρ2 F
  have hmain := forward_populationR2_le_of_decomp hC hgC hB hξ hYeq hVarY hVarB
  dsimp only at hmain
  simp only [Function.comp_apply] at hmain
  have herr_le :
      ∫ ω, ProbabilityTheory.condVarGiven C (fun ω ↦ g (C ω) + ξ ω) P ω ∂P ≤ ε_sq := by
    rw [integral_congr_ae (condVarGiven_comp_add_ae hC hg hgC hξ)]
    have hle1 : ∫ ω, ProbabilityTheory.condVarGiven C ξ P ω ∂P ≤ Var[ξ; P] := by
      have htot := ProbabilityTheory.integral_condVarGiven_add_variance hC hξ
      have hv_nn : 0 ≤ Var[ProbabilityTheory.condExpGiven C ξ P; P] := variance_nonneg _ P
      change P[ProbabilityTheory.condVarGiven C ξ P] ≤ Var[ξ; P]
      linarith
    have hle2 : Var[ξ; P] ≤ ∫ ω, ξ ω ^ 2 ∂P :=
      variance_le_expectation_sq hξ.aestronglyMeasurable
    exact hle1.trans (hle2.trans hξ_bound)
  have h1sub_nn : 0 ≤ (1 - ρ2) * F :=
    mul_nonneg (sub_nonneg.mpr (specklePredictableFraction_le_one hC hB))
      (speckleShare_nonneg B Y P)
  have hmono :
      Real.sqrt ((1 - ρ2) * F *
        ((∫ ω, ProbabilityTheory.condVarGiven C (fun ω ↦ g (C ω) + ξ ω) P ω ∂P) / Var[Y; P])) ≤
        Real.sqrt ((1 - ρ2) * F * (ε_sq / Var[Y; P])) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right herr_le hVarY.le) h1sub_nn)
  linarith

/-- **Exact forward identity (`ξ = 0`, `A = g ∘ C`)**: when `Y =ᵐ[P] g ∘ C + B`,
`R²_⋆(C → Y) = 1 - (1 - ρ²) F`. -/
theorem forward_populationR2_eq_of_measurable_envelope {C : Ω → α} {g : α → ℝ} {B Y : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hC : Measurable C) (hg : Measurable g)
    (hgC : MemLp (g ∘ C) 2 P) (hB : MemLp B 2 P) (hYeq : Y =ᵐ[P] fun ω ↦ g (C ω) + B ω)
    (hVarB : 0 < Var[B; P]) :
    populationR2 C Y P = 1 - (1 - specklePredictableFraction C B P) * speckleShare B Y P := by
  have h1 : ProbabilityTheory.condVarGiven C Y P =ᵐ[P] ProbabilityTheory.condVarGiven C B P := by
    have hc1 := ProbabilityTheory.condVar_congr_ae (m := MeasurableSpace.comap C ‹_›) hYeq
    have hc2 := condVarGiven_comp_add_ae hC hg hgC hB
    filter_upwards [hc1, hc2] with ω h1 h2
    rw [ProbabilityTheory.condVarGiven_def, h1]
    simpa only [ProbabilityTheory.condVarGiven_def] using h2
  rw [populationR2_def, integral_congr_ae h1,
    integral_condVarGiven_eq_one_sub_specklePredictableFraction_mul hC hB hVarB,
    mul_div_assoc, speckleShare_def]

end SpeckleDecomposition

/-! ### 2. Linear Moving-Average Filtering and Reverse Lower Bound (`thm:gap`) -/

section ReverseMovingAverage

/-- Linear moving-average filter `P_w y = ∑ j, w j * y j` on a finite time grid `Fin K`. -/
def movingAvgFilter {K : ℕ} (w : Fin K → ℝ) (y : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, w j * y j

/-- Definitional unfolding of `movingAvgFilter`. -/
theorem movingAvgFilter_def {K : ℕ} (w y : Fin K → ℝ) :
    movingAvgFilter w y = ∑ j : Fin K, w j * y j := by rfl

/-- Linearity (additivity) of `movingAvgFilter`. -/
@[simp]
theorem movingAvgFilter_add {K : ℕ} (w y₁ y₂ : Fin K → ℝ) :
    movingAvgFilter w (fun j ↦ y₁ j + y₂ j) = movingAvgFilter w y₁ + movingAvgFilter w y₂ := by
  simp only [movingAvgFilter_def, mul_add, Finset.sum_add_distrib]

/-- Measurability of `movingAvgFilter w : (Fin K → ℝ) → ℝ`. -/
theorem measurable_movingAvgFilter {K : ℕ} (w : Fin K → ℝ) :
    Measurable (movingAvgFilter w) := by
  rw [show movingAvgFilter w = fun y ↦ ∑ j : Fin K, w j * y j from funext (movingAvgFilter_def w)]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- Exact second moment of the uniform moving average `K⁻¹ ∑ j, B j` under pairwise covariance
bounds: if `E[B j] = 0` and each row covariance sum satisfies `∑ i, |cov[B j, B i; P]| ≤ M_corr`,
then `∫ (K⁻¹ ∑ j, B j)^2 ∂P ≤ M_corr / K`. -/
theorem integral_uniformAvg_sq_le_of_cov_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {B : Ω → Fin K → ℝ}
    (hB : ∀ j : Fin K, MemLp (fun ω ↦ B ω j) 2 P)
    (hmean : ∀ j : Fin K, ∫ ω, B ω j ∂P = 0)
    {M_corr : ℝ}
    (hcorr : ∀ j : Fin K, ∑ i : Fin K, |cov[fun ω ↦ B ω j, fun ω ↦ B ω i; P]| ≤ M_corr) :
    ∫ ω, movingAvgFilter (fun _ : Fin K ↦ (K : ℝ)⁻¹) (B ω) ^ 2 ∂P ≤ M_corr / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let w : Fin K → ℝ := fun _ ↦ (K : ℝ)⁻¹
  let avg : Ω → ℝ := fun ω ↦ movingAvgFilter w (B ω)
  have havg_eq : avg = fun ω ↦ (K : ℝ)⁻¹ * ∑ j : Fin K, B ω j := by
    ext ω; simp [avg, movingAvgFilter_def, w, Finset.mul_sum]
  have havg_mem : MemLp avg 2 P := by
    have hsum_eq : (fun ω ↦ ∑ j : Fin K, B ω j) = ∑ j : Fin K, fun ω ↦ B ω j := by
      ext ω; simp [Finset.sum_apply]
    have hsum : MemLp (fun ω ↦ ∑ j : Fin K, B ω j) 2 P :=
      hsum_eq ▸ memLp_finsetSum' Finset.univ fun j _ ↦ hB j
    simpa only [havg_eq] using hsum.const_mul (K : ℝ)⁻¹
  have havg_mean : ∫ ω, avg ω ∂P = 0 := by
    rw [havg_eq, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (hB j).integrable one_le_two]
    simp [hmean]
  have hvar_eq : Var[avg; P] = ∫ ω, avg ω ^ 2 ∂P := by
    rw [variance_eq_sub havg_mem, havg_mean, zero_pow two_ne_zero, sub_zero]
    rfl
  rw [← hvar_eq, havg_eq, variance_const_mul, variance_fun_sum (fun j ↦ hB j)]
  calc ((K : ℝ)⁻¹) ^ 2 * ∑ j : Fin K, ∑ i : Fin K, cov[fun ω ↦ B ω j, fun ω ↦ B ω i; P]
      ≤ ((K : ℝ)⁻¹) ^ 2 * ∑ j : Fin K, ∑ i : Fin K, |cov[fun ω ↦ B ω j, fun ω ↦ B ω i; P]| := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ ≤ ((K : ℝ)⁻¹) ^ 2 * ∑ _j : Fin K, M_corr := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Finset.sum_le_sum fun j _ ↦ hcorr j
    _ = M_corr / (K : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKpos.ne']

/-- Uniform moving-average suppression when `Var[B j] ≤ σ_sq` and off-diagonal serial covariances
satisfy `|cov[B j, B i]| ≤ ρ_off` (`thm:gap`, Reverse proof). -/
theorem variance_uniformAvg_le_of_cov_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {B : Ω → Fin K → ℝ}
    (hB : ∀ j : Fin K, MemLp (fun ω ↦ B ω j) 2 P)
    (hmean : ∀ j : Fin K, ∫ ω, B ω j ∂P = 0)
    {σ_sq ρ_off : ℝ} (hdiag : ∀ j : Fin K, Var[fun ω ↦ B ω j; P] ≤ σ_sq)
    (hoff : ∀ j i : Fin K, j ≠ i → |cov[fun ω ↦ B ω j, fun ω ↦ B ω i; P]| ≤ ρ_off) :
    ∫ ω, movingAvgFilter (fun _ : Fin K ↦ (K : ℝ)⁻¹) (B ω) ^ 2 ∂P ≤
      (σ_sq + ((K : ℝ) - 1) * ρ_off) / (K : ℝ) := by
  refine integral_uniformAvg_sq_le_of_cov_sum hK hB hmean fun j ↦ ?_
  calc ∑ i : Fin K, |cov[fun ω ↦ B ω j, fun ω ↦ B ω i; P]|
      = |cov[fun ω ↦ B ω j, fun ω ↦ B ω j; P]| +
          ∑ i ∈ Finset.univ.erase j, |cov[fun ω ↦ B ω j, fun ω ↦ B ω i; P]| :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
    _ ≤ σ_sq + ∑ _i ∈ Finset.univ.erase j, ρ_off := by
        refine add_le_add ?_ (Finset.sum_le_sum fun i hi ↦
          hoff j i (Finset.ne_of_mem_erase hi).symm)
        rw [covariance_self (hB j).aestronglyMeasurable.aemeasurable,
          abs_of_nonneg (variance_nonneg _ P)]
        exact hdiag j
    _ = σ_sq + ((K : ℝ) - 1) * ρ_off := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hK, Nat.cast_one]

private lemma memLp_movingAvgFilter {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {K : ℕ} (w : Fin K → ℝ) {f : Ω → Fin K → ℝ}
    (hf : ∀ j : Fin K, MemLp (fun ω ↦ f ω j) 2 P) :
    MemLp (fun ω ↦ movingAvgFilter w (f ω)) 2 P := by
  rw [show (fun ω ↦ movingAvgFilter w (f ω)) = ∑ j : Fin K, fun ω ↦ w j * f ω j by
    ext ω; rw [movingAvgFilter_def, Finset.sum_apply]]
  exact memLp_finsetSum' Finset.univ fun j _ ↦ (hf j).const_mul (w j)

private lemma memLp_lipschitz_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {dec : ℝ → ℝ} (hdec : Measurable dec)
    {L : ℝ} (hlip : ∀ x y : ℝ, |dec x - dec y| ≤ L * |x - y|) :
    MemLp (fun ω ↦ dec (X ω)) 2 P := by
  have hbound : MemLp (fun ω ↦ L * ‖X ω‖ + |dec 0|) 2 P :=
    (hX.norm.const_mul L).add (memLp_const |dec 0|)
  refine hbound.mono ((hdec.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have h0 := hlip (X ω) 0
  rw [sub_zero] at h0
  have htri : |dec (X ω)| ≤ L * |X ω| + |dec 0| := by
    calc |dec (X ω)|
        = |(dec (X ω) - dec 0) + dec 0| := by ring_nf
      _ ≤ |dec (X ω) - dec 0| + |dec 0| := abs_add_le _ _
      _ ≤ L * |X ω| + |dec 0| := add_le_add h0 le_rfl
  calc ‖dec (X ω)‖
      = |dec (X ω)| := Real.norm_eq_abs _
    _ ≤ L * ‖X ω‖ + |dec 0| := by simpa only [Real.norm_eq_abs] using htri
    _ ≤ ‖L * ‖X ω‖ + |dec 0|‖ := le_abs_self _

/-- **Reverse population lower bound (`thm:gap`, `eq:bound`)**: filtering `Y_curve = A_curve +
B_curve + ξ_curve` by a linear moving average `movingAvgFilter w` and applying an `L`-Lipschitz
measurable envelope decoder `dec` gives `1 - η ≤ populationR2 Y_curve C_target P`. -/
theorem reverse_populationR2_ge_of_movingAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (w : Fin K → ℝ)
    {Y_curve A_curve B_curve ξ_curve : Ω → Fin K → ℝ} {C_target A_ref : Ω → ℝ}
    (hY_meas : Measurable Y_curve) (hC_mem : MemLp C_target 2 P)
    (hA_mem : ∀ j : Fin K, MemLp (fun ω ↦ A_curve ω j) 2 P)
    (hB_mem : ∀ j : Fin K, MemLp (fun ω ↦ B_curve ω j) 2 P)
    (hξ_mem : ∀ j : Fin K, MemLp (fun ω ↦ ξ_curve ω j) 2 P)
    (hAref_mem : MemLp A_ref 2 P)
    (hdecomp : ∀ ω j, Y_curve ω j = A_curve ω j + B_curve ω j + ξ_curve ω j)
    {dec : ℝ → ℝ} (hdec_meas : Measurable dec) {L : ℝ} (hL_nn : 0 ≤ L)
    (hdec_lip : ∀ x y : ℝ, |dec x - dec y| ≤ L * |x - y|)
    (hVarC : 0 < Var[C_target; P]) :
    let errC := ∫ ω, (C_target ω - dec (A_ref ω)) ^ 2 ∂P
    let errA := ∫ ω, (movingAvgFilter w (A_curve ω) - A_ref ω) ^ 2 ∂P
    let errB := ∫ ω, movingAvgFilter w (B_curve ω) ^ 2 ∂P
    let errξ := ∫ ω, movingAvgFilter w (ξ_curve ω) ^ 2 ∂P
    let η := 4 * (errC + L ^ 2 * (errA + errB + errξ)) / Var[C_target; P]
    1 - η ≤ populationR2 Y_curve C_target P := by
  intro errC errA errB errξ η
  have hP_meas : Measurable fun ω ↦ movingAvgFilter w (Y_curve ω) :=
    (measurable_movingAvgFilter w).comp hY_meas
  have hPY_eq : (fun ω ↦ movingAvgFilter w (Y_curve ω)) =
      fun ω ↦ movingAvgFilter w (A_curve ω) + movingAvgFilter w (B_curve ω) +
        movingAvgFilter w (ξ_curve ω) := by
    ext ω
    have hpt : Y_curve ω = fun j ↦ (A_curve ω j + B_curve ω j) + ξ_curve ω j := by
      ext j; exact hdecomp ω j
    rw [hpt, movingAvgFilter_add, movingAvgFilter_add]
  have hPA_mem : MemLp (fun ω ↦ movingAvgFilter w (A_curve ω)) 2 P :=
    memLp_movingAvgFilter w hA_mem
  have hPB_mem : MemLp (fun ω ↦ movingAvgFilter w (B_curve ω)) 2 P :=
    memLp_movingAvgFilter w hB_mem
  have hPξ_mem : MemLp (fun ω ↦ movingAvgFilter w (ξ_curve ω)) 2 P :=
    memLp_movingAvgFilter w hξ_mem
  have hPY_mem : MemLp (fun ω ↦ movingAvgFilter w (Y_curve ω)) 2 P := by
    rw [hPY_eq]; exact (hPA_mem.add hPB_mem).add hPξ_mem
  have hdec_mem : MemLp (fun ω ↦ dec (movingAvgFilter w (Y_curve ω))) 2 P :=
    memLp_lipschitz_comp hPY_mem hdec_meas hdec_lip
  have hdec_Aref_mem : MemLp (fun ω ↦ dec (A_ref ω)) 2 P :=
    memLp_lipschitz_comp hAref_mem hdec_meas hdec_lip
  have hpred : 1 - (∫ ω, (C_target ω - dec (movingAvgFilter w (Y_curve ω))) ^ 2 ∂P) /
      Var[C_target; P] ≤ populationR2 (fun ω ↦ movingAvgFilter w (Y_curve ω)) C_target P :=
    predictorR2_le_populationR2 hP_meas hC_mem hdec_meas hdec_mem
  have hdp : populationR2 (fun ω ↦ movingAvgFilter w (Y_curve ω)) C_target P ≤
      populationR2 Y_curve C_target P :=
    populationR2_comp_le hY_meas hC_mem (measurable_movingAvgFilter w)
  have hpt_bound : ∀ ω : Ω,
      (C_target ω - dec (movingAvgFilter w (Y_curve ω))) ^ 2 ≤
        4 * ((C_target ω - dec (A_ref ω)) ^ 2 +
          L ^ 2 * ((movingAvgFilter w (A_curve ω) - A_ref ω) ^ 2 +
            movingAvgFilter w (B_curve ω) ^ 2 + movingAvgFilter w (ξ_curve ω) ^ 2)) := by
    intro ω
    let d₀ : ℝ := |C_target ω - dec (A_ref ω)|
    let d₁ : ℝ := L * |movingAvgFilter w (A_curve ω) - A_ref ω|
    let d₂ : ℝ := L * |movingAvgFilter w (B_curve ω)|
    let d₃ : ℝ := L * |movingAvgFilter w (ξ_curve ω)|
    have htri : |C_target ω - dec (movingAvgFilter w (Y_curve ω))| ≤ d₀ + d₁ + d₂ + d₃ := by
      have h1 : |C_target ω - dec (movingAvgFilter w (Y_curve ω))| ≤
          |C_target ω - dec (A_ref ω)| +
            |dec (A_ref ω) - dec (movingAvgFilter w (Y_curve ω))| := by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_sub_le (C_target ω) (dec (A_ref ω)) (dec (movingAvgFilter w (Y_curve ω)))
      have h2 := hdec_lip (A_ref ω) (movingAvgFilter w (Y_curve ω))
      have hdiff : |A_ref ω - movingAvgFilter w (Y_curve ω)| ≤
          |movingAvgFilter w (A_curve ω) - A_ref ω| + |movingAvgFilter w (B_curve ω)| +
            |movingAvgFilter w (ξ_curve ω)| := by
        have hY := congrFun hPY_eq ω
        rw [hY, abs_sub_comm]
        have ha : movingAvgFilter w (A_curve ω) + movingAvgFilter w (B_curve ω) +
            movingAvgFilter w (ξ_curve ω) - A_ref ω =
            (movingAvgFilter w (A_curve ω) - A_ref ω) + movingAvgFilter w (B_curve ω) +
              movingAvgFilter w (ξ_curve ω) := by ring
        rw [ha]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h2' : |dec (A_ref ω) - dec (movingAvgFilter w (Y_curve ω))| ≤ d₁ + d₂ + d₃ := by
        refine h2.trans ((mul_le_mul_of_nonneg_left hdiff hL_nn).trans_eq ?_)
        dsimp only [d₁, d₂, d₃]; ring
      linarith
    have h4 : (d₀ + d₁ + d₂ + d₃) ^ 2 ≤ 4 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) := by
      nlinarith [sq_nonneg (d₀ - d₁), sq_nonneg (d₀ - d₂), sq_nonneg (d₀ - d₃),
        sq_nonneg (d₁ - d₂), sq_nonneg (d₁ - d₃), sq_nonneg (d₂ - d₃)]
    have hsq_le : (C_target ω - dec (movingAvgFilter w (Y_curve ω))) ^ 2 ≤
        (d₀ + d₁ + d₂ + d₃) ^ 2 := by
      rw [← sq_abs (C_target ω - dec (movingAvgFilter w (Y_curve ω)))]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    refine hsq_le.trans (h4.trans_eq ?_)
    dsimp only [d₀, d₁, d₂, d₃]
    simp only [mul_pow, sq_abs]
    ring
  have hL_int : Integrable (fun ω ↦ (C_target ω - dec (movingAvgFilter w (Y_curve ω))) ^ 2) P :=
    (hC_mem.sub hdec_mem).integrable_sq
  have herrC_int : Integrable (fun ω ↦ (C_target ω - dec (A_ref ω)) ^ 2) P :=
    (hC_mem.sub hdec_Aref_mem).integrable_sq
  have herrA_int : Integrable (fun ω ↦ (movingAvgFilter w (A_curve ω) - A_ref ω) ^ 2) P :=
    (hPA_mem.sub hAref_mem).integrable_sq
  have herrB_int : Integrable (fun ω ↦ movingAvgFilter w (B_curve ω) ^ 2) P := hPB_mem.integrable_sq
  have herrξ_int : Integrable (fun ω ↦ movingAvgFilter w (ξ_curve ω) ^ 2) P := hPξ_mem.integrable_sq
  have hAB_int : Integrable (fun ω ↦ (movingAvgFilter w (A_curve ω) - A_ref ω) ^ 2 +
      movingAvgFilter w (B_curve ω) ^ 2) P := herrA_int.add herrB_int
  have hABξ_int : Integrable (fun ω ↦ (movingAvgFilter w (A_curve ω) - A_ref ω) ^ 2 +
      movingAvgFilter w (B_curve ω) ^ 2 + movingAvgFilter w (ξ_curve ω) ^ 2) P :=
    hAB_int.add herrξ_int
  have hL2_int : Integrable (fun ω ↦ L ^ 2 * ((movingAvgFilter w (A_curve ω) - A_ref ω) ^ 2 +
      movingAvgFilter w (B_curve ω) ^ 2 + movingAvgFilter w (ξ_curve ω) ^ 2)) P :=
    hABξ_int.const_mul (L ^ 2)
  have hR_int : Integrable (fun ω ↦ 4 * ((C_target ω - dec (A_ref ω)) ^ 2 +
      L ^ 2 * ((movingAvgFilter w (A_curve ω) - A_ref ω) ^ 2 +
        movingAvgFilter w (B_curve ω) ^ 2 + movingAvgFilter w (ξ_curve ω) ^ 2))) P :=
    (herrC_int.add hL2_int).const_mul 4
  have hmse_le :
      ∫ ω, (C_target ω - dec (movingAvgFilter w (Y_curve ω))) ^ 2 ∂P ≤
        4 * (errC + L ^ 2 * (errA + errB + errξ)) := by
    refine (integral_mono hL_int hR_int hpt_bound).trans_eq ?_
    rw [integral_const_mul, integral_add herrC_int hL2_int, integral_const_mul,
      integral_add hAB_int herrξ_int, integral_add herrA_int herrB_int]
  have hdiv : (∫ ω, (C_target ω - dec (movingAvgFilter w (Y_curve ω))) ^ 2 ∂P) / Var[C_target; P] ≤
      η := div_le_div_of_nonneg_right hmse_le hVarC.le
  linarith

/-- **Asymmetry bound (`thm:gap`, `eq:gap`)**: combining the forward upper bound under `(D1)`–`(D2)`
(`specklePredictableFraction C_in B_scalar P ≤ ρ_bound`), the reverse moving-average lower bound,
and `trainedGapDecomp`, any measured directional gap satisfies
`r2TestYX - r2TestXY ≥ (1 - ρ_bound) * F - err_fwd - η - |δ|`. -/
theorem asymmetry_gap_bound {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (w : Fin K → ℝ)
    {C_in : Ω → α} {A_scalar B_scalar ξ_scalar Y_scalar : Ω → ℝ}
    {Y_curve A_curve B_curve ξ_curve : Ω → Fin K → ℝ} {C_target A_ref : Ω → ℝ}
    (hCin : Measurable C_in) (hAs : MemLp A_scalar 2 P) (hBs : MemLp B_scalar 2 P)
    (hξs : MemLp ξ_scalar 2 P)
    (hYseq : Y_scalar =ᵐ[P] fun ω ↦ A_scalar ω + B_scalar ω + ξ_scalar ω)
    (hVarYs : 0 < Var[Y_scalar; P]) (hVarBs : 0 < Var[B_scalar; P])
    {ρ_bound : ℝ} (hD2 : specklePredictableFraction C_in B_scalar P ≤ ρ_bound)
    (hYc : Measurable Y_curve) (hC_mem : MemLp C_target 2 P)
    (hA_mem : ∀ j : Fin K, MemLp (fun ω ↦ A_curve ω j) 2 P)
    (hB_mem : ∀ j : Fin K, MemLp (fun ω ↦ B_curve ω j) 2 P)
    (hξ_mem : ∀ j : Fin K, MemLp (fun ω ↦ ξ_curve ω j) 2 P)
    (hAref_mem : MemLp A_ref 2 P)
    (hYceq : ∀ ω j, Y_curve ω j = A_curve ω j + B_curve ω j + ξ_curve ω j)
    {dec : ℝ → ℝ} (hdec_meas : Measurable dec) {L : ℝ} (hL_nn : 0 ≤ L)
    (hdec_lip : ∀ x y : ℝ, |dec x - dec y| ≤ L * |x - y|)
    (hVarC : 0 < Var[C_target; P]) (r2TestYX r2TestXY : ℝ) :
    let errFwd := 2 * Real.sqrt ((1 - specklePredictableFraction C_in B_scalar P) *
      speckleShare B_scalar Y_scalar P *
      ((∫ ω, ProbabilityTheory.condVarGiven C_in (fun ω ↦ A_scalar ω + ξ_scalar ω) P ω ∂P) /
        Var[Y_scalar; P]))
    let η := 4 * ((∫ ω, (C_target ω - dec (A_ref ω)) ^ 2 ∂P) + L ^ 2 *
      ((∫ ω, (movingAvgFilter w (A_curve ω) - A_ref ω) ^ 2 ∂P) +
        (∫ ω, movingAvgFilter w (B_curve ω) ^ 2 ∂P) +
        (∫ ω, movingAvgFilter w (ξ_curve ω) ^ 2 ∂P))) / Var[C_target; P]
    let δ := trainedGapDecomp r2TestYX r2TestXY
      (populationR2 Y_curve C_target P) (populationR2 C_in Y_scalar P)
    (1 - ρ_bound) * speckleShare B_scalar Y_scalar P - errFwd - η ≤
        populationR2 Y_curve C_target P - populationR2 C_in Y_scalar P ∧
      (1 - ρ_bound) * speckleShare B_scalar Y_scalar P - errFwd - η - |δ| ≤
        r2TestYX - r2TestXY := by
  intro errFwd η δ
  have hfwd := forward_populationR2_le_of_decomp hCin hAs hBs hξs hYseq hVarYs hVarBs
  have hrev := reverse_populationR2_ge_of_movingAvg w hYc hC_mem hA_mem hB_mem hξ_mem hAref_mem
    hYceq hdec_meas hL_nn hdec_lip hVarC
  have hmono : (1 - ρ_bound) * speckleShare B_scalar Y_scalar P ≤
      (1 - specklePredictableFraction C_in B_scalar P) * speckleShare B_scalar Y_scalar P :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hD2 1) (speckleShare_nonneg B_scalar Y_scalar P)
  have hpop : (1 - ρ_bound) * speckleShare B_scalar Y_scalar P - errFwd - η ≤
      populationR2 Y_curve C_target P - populationR2 C_in Y_scalar P := by
    change populationR2 C_in Y_scalar P ≤
      1 - (1 - specklePredictableFraction C_in B_scalar P) * speckleShare B_scalar Y_scalar P +
        errFwd at hfwd
    change 1 - η ≤ populationR2 Y_curve C_target P at hrev
    linarith
  refine ⟨hpop, ?_⟩
  rw [trained_gap_eq_pop_gap_add_delta r2TestYX r2TestXY
    (populationR2 Y_curve C_target P) (populationR2 C_in Y_scalar P)]
  change (1 - ρ_bound) * speckleShare B_scalar Y_scalar P - errFwd - η - |δ| ≤
    (populationR2 Y_curve C_target P - populationR2 C_in Y_scalar P) + δ
  linarith [neg_le_abs δ, abs_nonneg δ]

end ReverseMovingAverage

/-! ### 3. Endpoints (`cor:endpoints`), Model-Free Invariance (`rem:modelfree`), and Witness -/

section EndpointsAndModelFree

/-- Integrable endpoint (`cor:endpoints`): at `ε = 0` (`prop:slave`), `B =ᵐ[P] 0` implies
`speckleShare B Y P = 0`, collapsing the asymmetry bound. -/
theorem speckleShare_zero_of_ae_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B Y : Ω → ℝ} (hB0 : B =ᵐ[P] 0) : speckleShare B Y P = 0 := by
  rw [speckleShare_def, variance_congr hB0, variance_zero, zero_div]

/-- Exact per-late-time-point speckle variance of `B = -½ δ(ln |S|²)` under `I ~ Exp(1)`:
`Var[fun ω ↦ -(1/2) * (log (I ω) - E[log I])] = ψ_1(1) / 4 = π² / 24` (`cor:endpoints`). -/
theorem variance_half_neg_log_eq_pi_sq_div_twentyfour {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Ω → ℝ} (hI : HasLaw I (expMeasure 1) P) :
    Var[fun ω ↦ -(2 : ℝ)⁻¹ * (Real.log (I ω) - ∫ ω', Real.log (I ω') ∂P); P] =
      Real.pi ^ 2 / 24 := by
  have hlog_mem : MemLp Real.log 2 (expMeasure 1) :=
    TauCeti.Probability.memLp_log_expMeasure one_pos 2
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.log (I ω)) P :=
    (Real.measurable_log.comp_aemeasurable hI.aemeasurable).aestronglyMeasurable
  rw [variance_const_mul, variance_sub_const hmeas]
  have hvar : Var[fun ω ↦ Real.log (I ω); P] = Var[Real.log; expMeasure 1] := by
    rw [← hI.map_eq, variance_map Real.measurable_log.aestronglyMeasurable.aemeasurable
      hI.aemeasurable]
    rfl
  rw [hvar, variance_log_expMeasure_one]
  ring

/-- Time-grid speckle share formula `eq:Fformula` (`cor:endpoints`): if a subset `s ⊆ Fin K`
of post-dip grid points (`f_post = s.card / K`) carries late-time speckle variance `π² / 24` and
pre-dip points have variance `0`, then
`F_grid = f_post * (π² / 24) / (K⁻¹ ∑ t, Var[Y t; P])`. -/
theorem gridAvgSpeckleShare_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    (hK : 0 < K) (B Y : Fin K → Ω → ℝ) (s : Finset (Fin K))
    (hpost : ∀ t ∈ s, Var[B t; P] = Real.pi ^ 2 / 24)
    (hpre : ∀ t ∉ s, Var[B t; P] = 0) :
    ((K : ℝ)⁻¹ * ∑ t : Fin K, Var[B t; P]) / ((K : ℝ)⁻¹ * ∑ t : Fin K, Var[Y t; P]) =
      ((s.card : ℝ) / (K : ℝ) * (Real.pi ^ 2 / 24)) /
        ((K : ℝ)⁻¹ * ∑ t : Fin K, Var[Y t; P]) := by
  congr 1
  have hsum : ∑ t : Fin K, Var[B t; P] = (s.card : ℝ) * (Real.pi ^ 2 / 24) := by
    rw [← Finset.sum_filter_add_sum_filter_not (p := (· ∈ s)) Finset.univ (fun t ↦ Var[B t; P])]
    have h1 : Finset.filter (· ∈ s) Finset.univ = s := by
      ext t; simp
    have h2 : ∑ t ∈ Finset.filter (· ∉ s) Finset.univ, Var[B t; P] = 0 :=
      Finset.sum_eq_zero fun t ht ↦ hpre t (Finset.mem_filter.mp ht).2
    rw [h1, h2, add_zero, Finset.sum_congr rfl hpost, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  ring

private lemma integral_condVarGiven_le_of_joint_map_eq {Ωₐ Ω_b α : Type*}
    {mₐ : MeasurableSpace Ωₐ} {m_b : MeasurableSpace Ω_b} [MeasurableSpace α]
    {Pₐ : Measure Ωₐ} {P_b : Measure Ω_b} [IsProbabilityMeasure Pₐ] [IsProbabilityMeasure P_b]
    {Xₐ : Ωₐ → α} {Yₐ : Ωₐ → ℝ} {X_b : Ω_b → α} {Y_b : Ω_b → ℝ}
    (hXₐ : Measurable Xₐ) (hYₐ : MemLp Yₐ 2 Pₐ) (hX_b : Measurable X_b) (hY_b : MemLp Y_b 2 P_b)
    (hj : Pₐ.map (fun ω ↦ (Xₐ ω, Yₐ ω)) = P_b.map (fun ω ↦ (X_b ω, Y_b ω))) :
    ∫ ω, ProbabilityTheory.condVarGiven Xₐ Yₐ Pₐ ω ∂Pₐ ≤
      ∫ ω, ProbabilityTheory.condVarGiven X_b Y_b P_b ω ∂P_b := by
  have hXYₐ : AEMeasurable (fun ω ↦ (Xₐ ω, Yₐ ω)) Pₐ := hXₐ.aemeasurable.prodMk hYₐ.aemeasurable
  have hXY_b : AEMeasurable (fun ω ↦ (X_b ω, Y_b ω)) P_b :=
    hX_b.aemeasurable.prodMk hY_b.aemeasurable
  obtain ⟨g, hg, hgce⟩ := ProbabilityTheory.exists_measurable_condExpGiven X_b Y_b P_b
  have hgX_b_mem : MemLp (g ∘ X_b) 2 P_b := by
    rw [← hgce, ProbabilityTheory.condExpGiven_def]
    exact hY_b.condExp one_le_two
  have hg_prod_mem : MemLp (fun p : α × ℝ ↦ g p.1) 2 (P_b.map (fun ω ↦ (X_b ω, Y_b ω))) :=
    (memLp_map_measure_iff (hg.comp measurable_fst).aestronglyMeasurable hXY_b).mpr hgX_b_mem
  have hgXₐ_mem : MemLp (g ∘ Xₐ) 2 Pₐ := by
    rw [← hj] at hg_prod_mem
    exact (memLp_map_measure_iff (hg.comp measurable_fst).aestronglyMeasurable hXYₐ).mp
      hg_prod_mem
  have hmseₐ := condExpGiven_minimizes_mse hXₐ hYₐ hg hgXₐ_mem
  rw [← ProbabilityTheory.integral_condVarGiven hXₐ Yₐ] at hmseₐ
  have hsq_eq : ∫ ω, (Yₐ ω - g (Xₐ ω)) ^ 2 ∂Pₐ = ∫ ω, (Y_b ω - g (X_b ω)) ^ 2 ∂P_b := by
    let φ : α × ℝ → ℝ := fun p ↦ (p.2 - g p.1) ^ 2
    have hφ : AEStronglyMeasurable φ (P_b.map (fun ω ↦ (X_b ω, Y_b ω))) :=
      ((measurable_snd.sub (hg.comp measurable_fst)).pow_const 2).aestronglyMeasurable
    have hi_b : ∫ ω, φ (X_b ω, Y_b ω) ∂P_b = ∫ p, φ p ∂(P_b.map (fun ω ↦ (X_b ω, Y_b ω))) :=
      (integral_map hXY_b hφ).symm
    have hiₐ : ∫ ω, φ (Xₐ ω, Yₐ ω) ∂Pₐ = ∫ p, φ p ∂(Pₐ.map (fun ω ↦ (Xₐ ω, Yₐ ω))) :=
      (integral_map hXYₐ (hj ▸ hφ)).symm
    simpa only [φ] using hiₐ.trans (by rw [hj]; exact hi_b.symm)
  have hmse_b : ∫ ω, (Y_b ω - g (X_b ω)) ^ 2 ∂P_b =
      ∫ ω, ProbabilityTheory.condVarGiven X_b Y_b P_b ω ∂P_b := by
    rw [show (fun ω ↦ (Y_b ω - g (X_b ω)) ^ 2) = fun ω ↦ (Y_b ω - (g ∘ X_b) ω) ^ 2 from rfl,
      ← hgce, ← ProbabilityTheory.integral_condVarGiven hX_b Y_b]
  linarith

/-- **Model-independence (`rem:modelfree`)**: `populationR2` depends solely on the joint pushforward
distribution `P.map (fun ω ↦ (X ω, Y ω))`, so any two models/spaces sharing the same joint law
have identical population score ceiling (which upper-bounds every consistent measurable predictor
via `predictorR2_le_populationR2`). -/
theorem populationR2_eq_of_joint_map_eq {Ω₁ Ω₂ α : Type*} {mΩ₁ : MeasurableSpace Ω₁}
    {mΩ₂ : MeasurableSpace Ω₂} [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {X₁ : Ω₁ → α} {Y₁ : Ω₁ → ℝ}
    {X₂ : Ω₂ → α} {Y₂ : Ω₂ → ℝ} (hX₁ : Measurable X₁) (hY₁ : MemLp Y₁ 2 P₁)
    (hX₂ : Measurable X₂) (hY₂ : MemLp Y₂ 2 P₂)
    (hjoint : P₁.map (fun ω ↦ (X₁ ω, Y₁ ω)) = P₂.map (fun ω ↦ (X₂ ω, Y₂ ω))) :
    populationR2 X₁ Y₁ P₁ = populationR2 X₂ Y₂ P₂ := by
  have hXY₁ : AEMeasurable (fun ω ↦ (X₁ ω, Y₁ ω)) P₁ := hX₁.aemeasurable.prodMk hY₁.aemeasurable
  have hXY₂ : AEMeasurable (fun ω ↦ (X₂ ω, Y₂ ω)) P₂ := hX₂.aemeasurable.prodMk hY₂.aemeasurable
  have hmapY : P₁.map Y₁ = P₂.map Y₂ := by
    have hs1 : (P₁.map (fun ω ↦ (X₁ ω, Y₁ ω))).map Prod.snd = P₁.map Y₁ := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY₁]; rfl
    have hs2 : (P₂.map (fun ω ↦ (X₂ ω, Y₂ ω))).map Prod.snd = P₂.map Y₂ := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY₂]; rfl
    rw [← hs1, hjoint, hs2]
  have hVar : Var[Y₁; P₁] = Var[Y₂; P₂] := by
    rw [← variance_id_map hY₁.aemeasurable, hmapY, variance_id_map hY₂.aemeasurable]
  have hcv_eq :
      ∫ ω, ProbabilityTheory.condVarGiven X₁ Y₁ P₁ ω ∂P₁ =
        ∫ ω, ProbabilityTheory.condVarGiven X₂ Y₂ P₂ ω ∂P₂ :=
    le_antisymm
      (integral_condVarGiven_le_of_joint_map_eq hX₁ hY₁ hX₂ hY₂ hjoint)
      (integral_condVarGiven_le_of_joint_map_eq hX₂ hY₂ hX₁ hY₁ hjoint.symm)
  rw [populationR2_def, populationR2_def, hcv_eq, hVar]

/-! ### 4. Domain-Authentic Chaotic Speckle Witness (`rem:modelfree`, `thm:gap`) -/

/-- Synthetic chaotic speckle product measure `(gaussianReal 0 1) × (expMeasure 1)^⊗25`
modeling `C = Z ~ N(0, 1)` and `Y_j = Z - ½ (log I_j + γ)` with `I_j ~ Exp(1)` i.i.d.
(`rem:modelfree`). -/
noncomputable def chaoticSpeckleModelMeasure : Measure (ℝ × (Fin 25 → ℝ)) :=
  (gaussianReal 0 1).prod (Measure.pi fun _ : Fin 25 ↦ expMeasure 1)

/-- Definitional unfolding of `chaoticSpeckleModelMeasure`. -/
theorem chaoticSpeckleModelMeasure_def :
    chaoticSpeckleModelMeasure =
      (gaussianReal 0 1).prod (Measure.pi fun _ : Fin 25 ↦ expMeasure 1) := by rfl

instance instIsProbabilityMeasureChaoticSpeckleModelMeasure :
    IsProbabilityMeasure chaoticSpeckleModelMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [chaoticSpeckleModelMeasure_def]
  infer_instance

private lemma hasLaw_fst_chaoticSpeckleModel :
    HasLaw (Prod.fst : ℝ × (Fin 25 → ℝ) → ℝ) (gaussianReal 0 1) chaoticSpeckleModelMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨measurable_fst.aemeasurable, by
    rw [chaoticSpeckleModelMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩

private lemma hasLaw_eval_snd_chaoticSpeckleModel (j : Fin 25) :
    HasLaw (fun ω : ℝ × (Fin 25 → ℝ) ↦ ω.2 j) (expMeasure 1) chaoticSpeckleModelMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨((measurable_pi_apply j).comp measurable_snd).aemeasurable, ?_⟩
  rw [chaoticSpeckleModelMeasure_def,
    show (fun ω : ℝ × (Fin 25 → ℝ) ↦ ω.2 j) = (fun f : Fin 25 → ℝ ↦ f j) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod, measure_univ,
    one_smul]
  exact (measurePreserving_eval (fun _ : Fin 25 ↦ expMeasure 1) j).map_eq

/-- Joint intended-domain non-vacuity witness: on `chaoticSpeckleModelMeasure`, the asymmetric
speckle-envelope system (`C = Z`, `Y_j = Z + B_j`, `B_j = -½ (log I_j + γ)`) simultaneously
satisfies `ρ² = 0`, `F = π² / (24 + π²)`, `Var[B_j] = π² / 24`, and a strictly positive
population asymmetry gap `populationR2 Y C - populationR2 C Y₀ > 1 / 10`. -/
theorem chaoticSpeckleModel_gap_gt :
    let C : ℝ × (Fin 25 → ℝ) → ℝ := Prod.fst
    let B : ℝ × (Fin 25 → ℝ) → Fin 25 → ℝ :=
      fun ω j ↦ -(2 : ℝ)⁻¹ * (Real.log (ω.2 j) + Real.eulerMascheroniConstant)
    let Y : ℝ × (Fin 25 → ℝ) → Fin 25 → ℝ := fun ω j ↦ C ω + B ω j
    let Y₀ : ℝ × (Fin 25 → ℝ) → ℝ := fun ω ↦ Y ω 0
    specklePredictableFraction C (fun ω ↦ B ω 0) chaoticSpeckleModelMeasure = 0 ∧
      speckleShare (fun ω ↦ B ω 0) Y₀ chaoticSpeckleModelMeasure =
        Real.pi ^ 2 / (24 + Real.pi ^ 2) ∧
      (1 : ℝ) / 10 <
        populationR2 Y C chaoticSpeckleModelMeasure -
          populationR2 C Y₀ chaoticSpeckleModelMeasure := by
  intro C B Y Y₀
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hC_meas : Measurable C := measurable_fst
  have hB_meas : ∀ j : Fin 25, Measurable (fun ω ↦ B ω j) := fun j ↦
    ((Real.measurable_log.comp ((measurable_pi_apply j).comp measurable_snd)).add
      measurable_const).const_mul _
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun j ↦ hC_meas.add (hB_meas j)
  have hC_mem : MemLp C 2 chaoticSpeckleModelMeasure :=
    (memLp_map_measure_iff aestronglyMeasurable_id hC_meas.aemeasurable).mp
      (hasLaw_fst_chaoticSpeckleModel.map_eq ▸ memLp_id_gaussianReal 2)
  have hB_mem : ∀ j : Fin 25, MemLp (fun ω ↦ B ω j) 2 chaoticSpeckleModelMeasure := fun j ↦ by
    have hlog_mem : MemLp (fun ω : ℝ × (Fin 25 → ℝ) ↦ Real.log (ω.2 j)) 2
        chaoticSpeckleModelMeasure :=
      (memLp_map_measure_iff Real.measurable_log.aestronglyMeasurable
        (hasLaw_eval_snd_chaoticSpeckleModel j).aemeasurable).mp
        ((hasLaw_eval_snd_chaoticSpeckleModel j).map_eq ▸
          TauCeti.Probability.memLp_log_expMeasure one_pos 2)
    exact (hlog_mem.add (memLp_const _)).const_mul _
  have hVarC : Var[C; chaoticSpeckleModelMeasure] = 1 := by
    rw [← variance_id_map hC_meas.aemeasurable, hasLaw_fst_chaoticSpeckleModel.map_eq,
      variance_id_gaussianReal]
    norm_num
  have hmeanB : ∀ j : Fin 25, ∫ ω, B ω j ∂chaoticSpeckleModelMeasure = 0 := fun j ↦ by
    have hlog_int : ∫ ω : ℝ × (Fin 25 → ℝ), Real.log (ω.2 j) ∂chaoticSpeckleModelMeasure =
        -Real.eulerMascheroniConstant := by
      have hm := integral_map (hasLaw_eval_snd_chaoticSpeckleModel j).aemeasurable
        Real.measurable_log.aestronglyMeasurable
      rw [(hasLaw_eval_snd_chaoticSpeckleModel j).map_eq, integral_log_expMeasure_one] at hm
      exact hm.symm
    have hconst_int : ∫ ω : ℝ × (Fin 25 → ℝ),
        (Real.log (ω.2 j) + Real.eulerMascheroniConstant) ∂chaoticSpeckleModelMeasure = 0 := by
      have hi1 : Integrable (fun ω : ℝ × (Fin 25 → ℝ) ↦ Real.log (ω.2 j))
          chaoticSpeckleModelMeasure := by
        rw [show (fun ω : ℝ × (Fin 25 → ℝ) ↦ Real.log (ω.2 j)) =
            Real.log ∘ fun ω ↦ ω.2 j from rfl,
          ← integrable_map_measure Real.measurable_log.aestronglyMeasurable
            (hasLaw_eval_snd_chaoticSpeckleModel j).aemeasurable,
          (hasLaw_eval_snd_chaoticSpeckleModel j).map_eq]
        exact TauCeti.Probability.integrable_log_expMeasure one_pos
      rw [integral_add hi1 (integrable_const _), hlog_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, neg_add_cancel]
    change ∫ ω, -(2 : ℝ)⁻¹ * (Real.log (ω.2 j) + Real.eulerMascheroniConstant)
      ∂chaoticSpeckleModelMeasure = 0
    rw [integral_const_mul, hconst_int, mul_zero]
  have hVarB : ∀ j : Fin 25, Var[fun ω ↦ B ω j; chaoticSpeckleModelMeasure] = Real.pi ^ 2 / 24 :=
    fun j ↦ by
      have heq : (fun ω : ℝ × (Fin 25 → ℝ) ↦ B ω j) = fun ω ↦
          -(2 : ℝ)⁻¹ * (Real.log (ω.2 j) -
            ∫ ω', Real.log (ω'.2 j) ∂chaoticSpeckleModelMeasure) := by
        ext ω
        have hlog_int : ∫ ω' : ℝ × (Fin 25 → ℝ), Real.log (ω'.2 j) ∂chaoticSpeckleModelMeasure =
            -Real.eulerMascheroniConstant := by
          have hm := integral_map (hasLaw_eval_snd_chaoticSpeckleModel j).aemeasurable
            Real.measurable_log.aestronglyMeasurable
          rw [(hasLaw_eval_snd_chaoticSpeckleModel j).map_eq, integral_log_expMeasure_one] at hm
          exact hm.symm
        rw [hlog_int, sub_neg_eq_add]
      rw [heq]
      exact variance_half_neg_log_eq_pi_sq_div_twentyfour (hasLaw_eval_snd_chaoticSpeckleModel j)
  have hindCB : C ⟂ᵢ[chaoticSpeckleModelMeasure] (fun ω ↦ B ω 0) := by
    have hprod : (Prod.fst : ℝ × (Fin 25 → ℝ) → ℝ) ⟂ᵢ[chaoticSpeckleModelMeasure] Prod.snd :=
      indepFun_prod measurable_id measurable_id
    exact hprod.comp measurable_id
      (((Real.measurable_log.comp (measurable_pi_apply (0 : Fin 25))).add
        measurable_const).const_mul _)
  have hVarB0_pos : 0 < Var[fun ω ↦ B ω 0; chaoticSpeckleModelMeasure] := by
    rw [hVarB 0]; positivity
  have hρ0 : specklePredictableFraction C (fun ω ↦ B ω 0) chaoticSpeckleModelMeasure = 0 := by
    rw [specklePredictableFraction_eq_populationR2 hC_meas (hB_mem 0) hVarB0_pos]
    exact populationR2_eq_zero_of_indepFun hC_meas (hB_mem 0) hindCB hVarB0_pos
  have hVarY0 : Var[Y₀; chaoticSpeckleModelMeasure] = 1 + Real.pi ^ 2 / 24 := by
    rw [show Y₀ = fun ω ↦ C ω + B ω 0 from rfl,
      IndepFun.variance_fun_add hC_mem (hB_mem 0) hindCB, hVarC, hVarB 0]
  have hF : speckleShare (fun ω ↦ B ω 0) Y₀ chaoticSpeckleModelMeasure =
      Real.pi ^ 2 / (24 + Real.pi ^ 2) := by
    rw [speckleShare_def, hVarB 0, hVarY0]
    field_simp
  have hfwd : populationR2 C Y₀ chaoticSpeckleModelMeasure =
      1 - Real.pi ^ 2 / (24 + Real.pi ^ 2) := by
    have hY0_eq : Y₀ =ᵐ[chaoticSpeckleModelMeasure] fun ω ↦ id (C ω) + B ω 0 :=
      EventuallyEq.of_eq rfl
    rw [forward_populationR2_eq_of_measurable_envelope hC_meas measurable_id hC_mem (hB_mem 0)
      hY0_eq hVarB0_pos, hρ0, sub_zero, one_mul, hF]
  have hB_ind : iIndepFun (fun j ω ↦ B ω j) chaoticSpeckleModelMeasure := by
    let φ : Fin 25 → (Fin 25 → ℝ) → ℝ := fun j f ↦
      -(2 : ℝ)⁻¹ * (Real.log (f j) + Real.eulerMascheroniConstant)
    have hpi : iIndepFun (fun (j : Fin 25) (f : Fin 25 → ℝ) ↦ f j)
        (Measure.pi fun _ : Fin 25 ↦ expMeasure 1) :=
      iIndepFun_pi fun j ↦ aemeasurable_id
    have hcomp_pi : iIndepFun φ (Measure.pi fun _ : Fin 25 ↦ expMeasure 1) :=
      hpi.comp (fun _ x ↦ -(2 : ℝ)⁻¹ * (Real.log x + Real.eulerMascheroniConstant))
        fun _ ↦ ((Real.measurable_log.add measurable_const).const_mul _)
    have hmp : MeasurePreserving (Prod.snd : ℝ × (Fin 25 → ℝ) → (Fin 25 → ℝ))
        chaoticSpeckleModelMeasure (Measure.pi fun _ : Fin 25 ↦ expMeasure 1) := by
      rw [chaoticSpeckleModelMeasure_def]
      exact measurePreserving_snd
    have hφ_meas : ∀ j : Fin 25, Measurable (φ j) := fun j ↦
      ((Real.measurable_log.comp (measurable_pi_apply j)).add measurable_const).const_mul _
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hinter : (⋂ j ∈ S, (fun ω : ℝ × (Fin 25 → ℝ) ↦ B ω j) ⁻¹' sets j) =
        Prod.snd ⁻¹' (⋂ j ∈ S, φ j ⁻¹' sets j) := by
      ext ω; simp [B, φ]
    let T : Set (Fin 25 → ℝ) := ⋂ j ∈ S, φ j ⁻¹' sets j
    have hT : MeasurableSet T :=
      Finset.measurableSet_biInter S fun j hj ↦ hφ_meas j (hsets j hj)
    have hpre_i : ∀ j ∈ S, (fun ω : ℝ × (Fin 25 → ℝ) ↦ B ω j) ⁻¹' sets j =
        Prod.snd ⁻¹' (φ j ⁻¹' sets j) := fun j _ ↦ rfl
    calc chaoticSpeckleModelMeasure (⋂ j ∈ S, (fun ω ↦ B ω j) ⁻¹' sets j)
        = chaoticSpeckleModelMeasure (Prod.snd ⁻¹' T) := by rw [hinter]
      _ = (chaoticSpeckleModelMeasure.map Prod.snd) T :=
          (Measure.map_apply measurable_snd hT).symm
      _ = (Measure.pi fun _ : Fin 25 ↦ expMeasure 1) T := by rw [hmp.map_eq]
      _ = ∏ j ∈ S, (Measure.pi fun _ : Fin 25 ↦ expMeasure 1) (φ j ⁻¹' sets j) :=
          hcomp_pi.measure_inter_preimage_eq_mul S hsets
      _ = ∏ j ∈ S, chaoticSpeckleModelMeasure ((fun ω ↦ B ω j) ⁻¹' sets j) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [hpre_i j hj, ← Measure.map_apply measurable_snd (hφ_meas j (hsets j hj)), hmp.map_eq]
  have hcovB_off : ∀ j i : Fin 25, j ≠ i →
      |cov[fun ω ↦ B ω j, fun ω ↦ B ω i; chaoticSpeckleModelMeasure]| ≤ 0 := fun j i hij ↦ by
    have hind : (fun ω ↦ B ω j) ⟂ᵢ[chaoticSpeckleModelMeasure] (fun ω ↦ B ω i) :=
      hB_ind.indepFun hij
    rw [hind.covariance_eq_zero (hB_mem j) (hB_mem i), abs_zero]
  have havgB_le :
      ∫ ω, movingAvgFilter (fun _ : Fin 25 ↦ (25 : ℝ)⁻¹) (B ω) ^ 2
        ∂chaoticSpeckleModelMeasure ≤ (Real.pi ^ 2 / 24 + ((25 : ℝ) - 1) * 0) / 25 :=
    variance_uniformAvg_le_of_cov_bound (by norm_num : 0 < 25) hB_mem hmeanB
      (fun j ↦ (hVarB j).le) hcovB_off
  have hrev := reverse_populationR2_ge_of_movingAvg (fun _ : Fin 25 ↦ (25 : ℝ)⁻¹)
    hY_meas hC_mem (fun _ ↦ hC_mem) hB_mem (fun _ ↦ memLp_const 0) hC_mem
    (fun ω j ↦ (add_zero _).symm) measurable_id zero_le_one (fun x y ↦ by simp)
    (by rw [hVarC]; exact zero_lt_one)
  have herrC0 : ∫ ω, (C ω - id (C ω)) ^ 2 ∂chaoticSpeckleModelMeasure = 0 := by simp
  have herrA0 : ∫ ω, (movingAvgFilter (fun _ : Fin 25 ↦ (25 : ℝ)⁻¹) (fun _ ↦ C ω) - C ω) ^ 2
      ∂chaoticSpeckleModelMeasure = 0 := by
    have hpt : ∀ ω, movingAvgFilter (fun _ : Fin 25 ↦ (25 : ℝ)⁻¹) (fun _ ↦ C ω) - C ω = 0 := by
      intro ω; simp [movingAvgFilter_def]
    simp [hpt]
  have herrξ0 : ∫ ω, movingAvgFilter (fun _ : Fin 25 ↦ (25 : ℝ)⁻¹) (fun _ ↦ 0) ^ 2
      ∂chaoticSpeckleModelMeasure = 0 := by simp [movingAvgFilter_def]
  change 1 - 4 * ((∫ ω, (C ω - id (C ω)) ^ 2 ∂chaoticSpeckleModelMeasure) +
      1 ^ 2 * ((∫ ω, (movingAvgFilter (fun _ : Fin 25 ↦ (25 : ℝ)⁻¹) (fun _ ↦ C ω) - C ω) ^ 2
          ∂chaoticSpeckleModelMeasure) +
        (∫ ω, movingAvgFilter (fun _ : Fin 25 ↦ (25 : ℝ)⁻¹) (B ω) ^ 2
          ∂chaoticSpeckleModelMeasure) +
        (∫ ω, movingAvgFilter (fun _ : Fin 25 ↦ (25 : ℝ)⁻¹) (fun _ ↦ 0) ^ 2
          ∂chaoticSpeckleModelMeasure))) / Var[C; chaoticSpeckleModelMeasure] ≤
    populationR2 Y C chaoticSpeckleModelMeasure at hrev
  rw [herrC0, herrA0, herrξ0, hVarC] at hrev
  have hrev' : 1 - Real.pi ^ 2 / 150 ≤ populationR2 Y C chaoticSpeckleModelMeasure := by
    linarith
  have hpi_lo : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi_hi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  have hF_gt : (9 : ℝ) / 40 < Real.pi ^ 2 / (24 + Real.pi ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨hρ0, hF, ?_⟩
  linarith

end EndpointsAndModelFree

end Papers.arxiv_2607_17346

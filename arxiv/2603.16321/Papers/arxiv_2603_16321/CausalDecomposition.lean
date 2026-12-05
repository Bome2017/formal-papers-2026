module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Yetuyetu Kesiku, Begonya
   Garcia-Zapirain, "How Quantum Circuits Actually Learn: A Causal Identification of Genuine
   Quantum Contributions", arXiv:2603.16321 (v1), https://arxiv.org/abs/2603.16321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.Mediation
public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterfactual Causal Mediation Framework and Decomposition Theorem

This module formalizes the counterfactual causal mediation framework, linear structural equation
model, causal identification assumptions, design-satisfaction results, and Theorem 1
(Counterfactual Causal Decomposition of Architectural Effects) from Kesiku and Garcia-Zapirain
(`arXiv:2603.16321v1`).

## Main declarations

- **Paired experimental design & potential outcomes**: `sampleTotalEffect`, `empiricalATE`,
  `potentialSampleNDE`, `potentialSampleNIE`, `empiricalNDE`, `empiricalNIE`,
  `populationNDE`, `populationNIE`, `populationATE`, `empiricalSampleMeasure`.
- **Linear structural causal model & error structure**: `LinearCausalEquations`,
  `LinearCausalEquations.mediatorFun`, `LinearCausalEquations.outcomeFun`,
  `LinearCausalEquations.HasZeroMeanErrors`, `HasSemidefErrorStructure`, `HasErrorStructure`,
  `LinearCausalEquations.integral_nested`.
- **Identifying assumptions & design-satisfaction propositions**: `SequentialIgnorability`,
  `NoTreatmentMediatorInteraction`, `HasCausalConsistency`, `NoInterference`,
  `SingleTreatmentVersion`, `ConsistencyAndSUTVA`, `linearCausalEquations_noInteraction`,
  `pairedSimulation_sequentialIgnorability`, `fixedSample_sequentialIgnorability`,
  `pairedSimulation_consistencyAndSUTVA`.
- **Causal decomposition & pure-state identifiability**: `counterfactual_causal_decomposition`,
  `empirical_counterfactual_causal_decomposition`, `pureState_indirectEffect_reparameterization`.
- **Non-trivial concrete witnesses**: `exists_nontrivial_causal_decomposition`,
  `exists_joint_identifiable_causal_decomposition`, `exists_multiSample_hasErrorStructure`.

## Source correspondence

Source: `arXiv:2603.16321v1`:

- Section 2.1 (`eq:indivTE`, `eq:popTE`, `eq:Meq`, `eq:Yeq`) and Appendix A.3--A.4:
  `sampleTotalEffect`, `empiricalATE`, `potentialSampleNDE`, `potentialSampleNIE`,
  `empiricalNDE`, `empiricalNIE`, `populationNDE`, `populationNIE`, `populationATE`.
- Appendix B.1--B.2 (`eq:sem_mediator`, `eq:sem_outcome`, `eq:errorM`, `errorY`, Definition
  *Error Structure*, and Remark *Paired Design Correlation*):
  `LinearCausalEquations`, `LinearCausalEquations.mediatorFun`,
  `LinearCausalEquations.outcomeFun`, `LinearCausalEquations.HasZeroMeanErrors`,
  `HasSemidefErrorStructure`, `HasErrorStructure`, `exists_multiSample_hasErrorStructure`.
- Section 2.2 and Appendix C (`ass:SI` / `assum:sequential_ignorability`,
  `ass:nointeraction` / `assum:no_interaction`, `ass:consistency` / `assum:consistency`,
  Remarks "Satisfaction by Design" and "Satisfaction by Construction"):
  `SequentialIgnorability`, `NoTreatmentMediatorInteraction`, `ConsistencyAndSUTVA`,
  `linearCausalEquations_noInteraction`, `pairedSimulation_sequentialIgnorability`,
  `pairedSimulation_consistencyAndSUTVA`.
- Theorem 1 (`thm:decomp`, `eq:decomposition`, Appendix D.1) and Proposition
  (`prop:identifiable_indirect`, Appendix D.2):
  `counterfactual_causal_decomposition`, `empirical_counterfactual_causal_decomposition`,
  `pureState_indirectEffect_reparameterization`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16321

open ProbabilityTheory MeasureTheory Filter
open scoped BigOperators ENNReal

/-! ### 1. Paired Experimental Design and Potential Outcomes -/

section PairedExperimentalDesign

/-- Sample-level total causal effect $\Delta Y_s = Y_{s,1} - Y_{s,0}$ contrasting the baseline
(`false`) and enhanced (`true`) circuit architectures on a paired test sample. -/
@[expose] def sampleTotalEffect (Y₀ Y₁ : ℝ) : ℝ := Y₁ - Y₀

/-- Definitional equality for `sampleTotalEffect`. -/
theorem sampleTotalEffect_def (Y₀ Y₁ : ℝ) : sampleTotalEffect Y₀ Y₁ = Y₁ - Y₀ := by rfl

/-- Pointwise evaluation of `sampleTotalEffect`. -/
@[simp, grind =] theorem sampleTotalEffect_apply (Y₀ Y₁ : ℝ) :
    sampleTotalEffect Y₀ Y₁ = Y₁ - Y₀ := by rfl

/-- Bridge identifying `sampleTotalEffect` with `ProbabilityTheory.individualEffect`. -/
theorem sampleTotalEffect_eq_individualEffect {N : ℕ} (Y : Fin N → Bool → ℝ) (s : Fin N) :
    sampleTotalEffect (Y s false) (Y s true) =
      ProbabilityTheory.individualEffect (fun t s' ↦ Y s' t) s := by rfl

/-- Empirical average total effect
$\mathrm{ATE} = N^{-1} \sum_{s=1}^N (Y_{s,1} - Y_{s,0})$ across $N$ paired test samples. -/
@[expose] noncomputable def empiricalATE {N : ℕ} (Y : Fin N → Bool → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ s : Fin N, (Y s true - Y s false)

/-- Definitional equality for `empiricalATE`. -/
theorem empiricalATE_def {N : ℕ} (Y : Fin N → Bool → ℝ) :
    empiricalATE Y = (N : ℝ)⁻¹ * ∑ s : Fin N, (Y s true - Y s false) := by rfl

/-- Evaluation formula for `empiricalATE`. -/
@[simp, grind =] theorem empiricalATE_apply {N : ℕ} (Y : Fin N → Bool → ℝ) :
    empiricalATE Y = (N : ℝ)⁻¹ * ∑ s : Fin N, (Y s true - Y s false) := by rfl

/-- `empiricalATE` is the empirical mean of `sampleTotalEffect` across the $N$ paired units. -/
theorem empiricalATE_eq_avg_sampleTotalEffect {N : ℕ} (Y : Fin N → Bool → ℝ) :
    empiricalATE Y = (N : ℝ)⁻¹ * ∑ s : Fin N, sampleTotalEffect (Y s false) (Y s true) := by rfl

/-- Sample-level natural direct effect
$\mathrm{NDE}_s = Y_s(1, M_s(0)) - Y_s(0, M_s(0))$ holding mediators at baseline $M_s(0)$. -/
def potentialSampleNDE {K : ℕ} (Y_pot : Bool → (Fin K → ℝ) → ℝ) (M_pot : Bool → Fin K → ℝ) : ℝ :=
  Y_pot true (M_pot false) - Y_pot false (M_pot false)

/-- Definitional equality for `potentialSampleNDE`. -/
theorem potentialSampleNDE_def {K : ℕ} (Y_pot : Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Bool → Fin K → ℝ) :
    potentialSampleNDE Y_pot M_pot = Y_pot true (M_pot false) - Y_pot false (M_pot false) := by rfl

/-- Pointwise evaluation of `potentialSampleNDE`. -/
@[simp, grind =] theorem potentialSampleNDE_apply {K : ℕ} (Y_pot : Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Bool → Fin K → ℝ) :
    potentialSampleNDE Y_pot M_pot = Y_pot true (M_pot false) - Y_pot false (M_pot false) := by rfl

/-- Sample-level natural indirect effect
$\mathrm{NIE}_s = Y_s(1, M_s(1)) - Y_s(1, M_s(0))$ holding architecture at $t = 1$. -/
def potentialSampleNIE {K : ℕ} (Y_pot : Bool → (Fin K → ℝ) → ℝ) (M_pot : Bool → Fin K → ℝ) : ℝ :=
  Y_pot true (M_pot true) - Y_pot true (M_pot false)

/-- Definitional equality for `potentialSampleNIE`. -/
theorem potentialSampleNIE_def {K : ℕ} (Y_pot : Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Bool → Fin K → ℝ) :
    potentialSampleNIE Y_pot M_pot = Y_pot true (M_pot true) - Y_pot true (M_pot false) := by rfl

/-- Pointwise evaluation of `potentialSampleNIE`. -/
@[simp, grind =] theorem potentialSampleNIE_apply {K : ℕ} (Y_pot : Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Bool → Fin K → ℝ) :
    potentialSampleNIE Y_pot M_pot = Y_pot true (M_pot true) - Y_pot true (M_pot false) := by rfl

/-- Sample-level additive decomposition $\Delta Y_s = \mathrm{NDE}_s + \mathrm{NIE}_s$ under
consistency $Y_{s,t} = Y_s(t, M_s(t))$. -/
theorem potentialSample_totalEffect_eq_add {K : ℕ} (Y_obs : Bool → ℝ)
    (Y_pot : Bool → (Fin K → ℝ) → ℝ) (M_pot : Bool → Fin K → ℝ)
    (hCons : ∀ t : Bool, Y_obs t = Y_pot t (M_pot t)) :
    sampleTotalEffect (Y_obs false) (Y_obs true) =
      potentialSampleNDE Y_pot M_pot + potentialSampleNIE Y_pot M_pot := by
  simp only [sampleTotalEffect_apply, potentialSampleNDE_apply, potentialSampleNIE_apply, hCons]
  ring

/-- Empirical average natural direct effect
$\mathrm{NDE} = N^{-1} \sum_{s=1}^N \mathrm{NDE}_s$. -/
noncomputable def empiricalNDE {N K : ℕ} (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Fin N → Bool → Fin K → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ s : Fin N, potentialSampleNDE (Y_pot s) (M_pot s)

/-- Definitional equality for `empiricalNDE`. -/
theorem empiricalNDE_def {N K : ℕ} (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Fin N → Bool → Fin K → ℝ) :
    empiricalNDE Y_pot M_pot =
      (N : ℝ)⁻¹ * ∑ s : Fin N, potentialSampleNDE (Y_pot s) (M_pot s) := by rfl

/-- Evaluation formula for `empiricalNDE`. -/
@[simp, grind =] theorem empiricalNDE_apply {N K : ℕ} (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Fin N → Bool → Fin K → ℝ) :
    empiricalNDE Y_pot M_pot =
      (N : ℝ)⁻¹ * ∑ s : Fin N, potentialSampleNDE (Y_pot s) (M_pot s) := by rfl

/-- Empirical average natural indirect effect
$\mathrm{NIE} = N^{-1} \sum_{s=1}^N \mathrm{NIE}_s$. -/
noncomputable def empiricalNIE {N K : ℕ} (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Fin N → Bool → Fin K → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ s : Fin N, potentialSampleNIE (Y_pot s) (M_pot s)

/-- Definitional equality for `empiricalNIE`. -/
theorem empiricalNIE_def {N K : ℕ} (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Fin N → Bool → Fin K → ℝ) :
    empiricalNIE Y_pot M_pot =
      (N : ℝ)⁻¹ * ∑ s : Fin N, potentialSampleNIE (Y_pot s) (M_pot s) := by rfl

/-- Evaluation formula for `empiricalNIE`. -/
@[simp, grind =] theorem empiricalNIE_apply {N K : ℕ} (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ)
    (M_pot : Fin N → Bool → Fin K → ℝ) :
    empiricalNIE Y_pot M_pot =
      (N : ℝ)⁻¹ * ∑ s : Fin N, potentialSampleNIE (Y_pot s) (M_pot s) := by rfl

/-- Finite-sample nonparametric decomposition $\mathrm{ATE} = \mathrm{NDE} + \mathrm{NIE}$ under
consistency $Y_{s,t} = Y_s(t, M_s(t))$. -/
theorem empiricalATE_eq_empiricalNDE_add_empiricalNIE {N K : ℕ} (Y_obs : Fin N → Bool → ℝ)
    (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ) (M_pot : Fin N → Bool → Fin K → ℝ)
    (hCons : ∀ s : Fin N, ∀ t : Bool, Y_obs s t = Y_pot s t (M_pot s t)) :
    empiricalATE Y_obs = empiricalNDE Y_pot M_pot + empiricalNIE Y_pot M_pot := by
  rw [empiricalATE_eq_avg_sampleTotalEffect, empiricalNDE_def, empiricalNIE_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact potentialSample_totalEffect_eq_add (Y_obs s) (Y_pot s) (M_pot s) (hCons s)

/-- Population average natural direct effect on `(Ω, P)` evaluated at baseline mediators. -/
noncomputable def populationNDE {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (M : Bool → Ω → Fin K → ℝ) (P : Measure Ω) : ℝ :=
  ProbabilityTheory.avgNaturalDirectEffect Y M false P

/-- Definitional equality for `populationNDE`. -/
theorem populationNDE_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (M : Bool → Ω → Fin K → ℝ) (P : Measure Ω) :
    populationNDE Y M P = ProbabilityTheory.avgNaturalDirectEffect Y M false P := by rfl

/-- Population average natural indirect effect on `(Ω, P)` evaluated at enhanced architecture. -/
noncomputable def populationNIE {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (M : Bool → Ω → Fin K → ℝ) (P : Measure Ω) : ℝ :=
  ProbabilityTheory.avgNaturalIndirectEffect Y M true P

/-- Definitional equality for `populationNIE`. -/
theorem populationNIE_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (M : Bool → Ω → Fin K → ℝ) (P : Measure Ω) :
    populationNIE Y M P = ProbabilityTheory.avgNaturalIndirectEffect Y M true P := by rfl

/-- Population average total mediation effect on `(Ω, P)`. -/
noncomputable def populationATE {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (M : Bool → Ω → Fin K → ℝ) (P : Measure Ω) : ℝ :=
  ProbabilityTheory.avgTotalMediationEffect Y M P

/-- Definitional equality for `populationATE`. -/
theorem populationATE_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (M : Bool → Ω → Fin K → ℝ) (P : Measure Ω) :
    populationATE Y M P = ProbabilityTheory.avgTotalMediationEffect Y M P := by rfl

/-- Bridge identifying `populationATE` with `ProbabilityTheory.avgTreatmentEffect` of the
composed potential outcome schedule. -/
theorem populationATE_eq_avgTreatmentEffect {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (M : Bool → Ω → Fin K → ℝ) (P : Measure Ω) :
    populationATE Y M P = ProbabilityTheory.avgTreatmentEffect (fun t ω ↦ Y t (M t ω) ω) P :=
  ProbabilityTheory.avgTotalMediationEffect_eq_avgTreatmentEffect Y M P

/-- Nonparametric population mediation decomposition
$\mathrm{ATE} = \mathrm{NDE} + \mathrm{NIE}$ on `(Ω, P)`. -/
theorem populationATE_eq_add {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {Y : Bool → (Fin K → ℝ) → Ω → ℝ} {M : Bool → Ω → Fin K → ℝ} {P : Measure Ω}
    (hNDE : Integrable (ProbabilityTheory.naturalDirectEffect Y M false) P)
    (hNIE : Integrable (ProbabilityTheory.naturalIndirectEffect Y M true) P) :
    populationATE Y M P = populationNDE Y M P + populationNIE Y M P :=
  ProbabilityTheory.avgTotalMediationEffect_eq_add hNDE hNIE

/-- Uniform empirical probability measure $N^{-1} \sum_{s=1}^N \delta_s$ on `Fin N` ($N > 0$). -/
noncomputable def empiricalSampleMeasure (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional equality for `empiricalSampleMeasure`. -/
theorem empiricalSampleMeasure_def (N : ℕ) :
    empiricalSampleMeasure N = (N : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- For `0 < N`, `empiricalSampleMeasure N` is a probability measure on `Fin N`. -/
theorem isProbabilityMeasure_empiricalSampleMeasure {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (empiricalSampleMeasure N) := by
  constructor
  have huniv : (Set.univ : Set (Fin N)).encard = N := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [empiricalSampleMeasure_def, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

private theorem integral_empiricalSampleMeasure {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    ∫ s, f s ∂(empiricalSampleMeasure N) = (N : ℝ)⁻¹ * ∑ s : Fin N, f s := by
  have : IsProbabilityMeasure (empiricalSampleMeasure N) :=
    isProbabilityMeasure_empiricalSampleMeasure hN
  rw [integral_fintype (f := f) Integrable.of_finite]
  simp only [empiricalSampleMeasure_def, measureReal_def, smul_apply, Measure.count_singleton,
    smul_eq_mul, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum]

/-- Bridge identifying `empiricalATE` on $N > 0$ samples with `ProbabilityTheory.avgTreatmentEffect`
under the uniform empirical probability measure on `Fin N`. -/
theorem empiricalATE_eq_avgTreatmentEffect {N : ℕ} (hN : 0 < N) (Y : Fin N → Bool → ℝ) :
    empiricalATE Y =
      ProbabilityTheory.avgTreatmentEffect (fun t s ↦ Y s t) (empiricalSampleMeasure N) := by
  rw [empiricalATE_def, ProbabilityTheory.avgTreatmentEffect_def,
    integral_empiricalSampleMeasure hN]

/-- Bridge identifying `empiricalNDE` on $N > 0$ samples with `populationNDE` under the uniform
empirical probability measure on `Fin N`. -/
theorem empiricalNDE_eq_populationNDE {N K : ℕ} (hN : 0 < N)
    (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ) (M_pot : Fin N → Bool → Fin K → ℝ) :
    empiricalNDE Y_pot M_pot =
      populationNDE (fun t m s ↦ Y_pot s t m) (fun t s ↦ M_pot s t) (empiricalSampleMeasure N) := by
  rw [empiricalNDE_def, populationNDE_def, ProbabilityTheory.avgNaturalDirectEffect_def,
    integral_empiricalSampleMeasure hN]
  rfl

/-- Bridge identifying `empiricalNIE` on $N > 0$ samples with `populationNIE` under the uniform
empirical probability measure on `Fin N`. -/
theorem empiricalNIE_eq_populationNIE {N K : ℕ} (hN : 0 < N)
    (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ) (M_pot : Fin N → Bool → Fin K → ℝ) :
    empiricalNIE Y_pot M_pot =
      populationNIE (fun t m s ↦ Y_pot s t m) (fun t s ↦ M_pot s t) (empiricalSampleMeasure N) := by
  rw [empiricalNIE_def, populationNIE_def, ProbabilityTheory.avgNaturalIndirectEffect_def,
    integral_empiricalSampleMeasure hN]
  rfl

end PairedExperimentalDesign

/-! ### 2. Linear Structural Causal Model -/

section LinearStructuralCausalModel

/-- Linear structural equation model for paired counterfactual mediation with $K$ mediators:
$$\bm{M}_s(t) = \bm{\alpha}_0 + \bm{\alpha} t + \bm{\epsilon}_s^{(M)}, \qquad
Y_s(t, \bm{m}) = \tau_0 + \tau t + \bm{\beta}^\top \bm{m} + \epsilon_s^{(Y)}.$$
Notice that $\bm{\epsilon}^{(M)}(\omega)$ and $\epsilon^{(Y)}(\omega)$ are defined on the same
sample space `Ω` and may be arbitrarily correlated within each unit $\omega$. -/
@[ext] structure LinearCausalEquations (Ω : Type*) (K : ℕ) where
  /-- Baseline mediator values under control architecture (`t = false`). -/
  α₀ : Fin K → ℝ
  /-- Architectural effect on each of the $K$ mediators. -/
  α : Fin K → ℝ
  /-- Baseline outcome under control architecture (`t = false`) with zero mediators. -/
  τ₀ : ℝ
  /-- Direct architectural effect on outcome not mediated by $M$. -/
  τ : ℝ
  /-- Mediator effect on outcome conditional on architecture. -/
  β : Fin K → ℝ
  /-- Unit-level mediator disturbance $\bm{\epsilon}^{(M)}(\omega)$. -/
  εM : Ω → Fin K → ℝ
  /-- Unit-level outcome disturbance $\epsilon^{(Y)}(\omega)$. -/
  εY : Ω → ℝ

/-- Potential mediator schedule $\bm{M}(t, \omega) = \bm{\alpha}_0 + \bm{\alpha} t +
\bm{\epsilon}^{(M)}(\omega)$ induced by `eqs`. -/
def LinearCausalEquations.mediatorFun {Ω : Type*} {K : ℕ} (eqs : LinearCausalEquations Ω K)
    (t : Bool) (ω : Ω) (k : Fin K) : ℝ :=
  eqs.α₀ k + (if t then eqs.α k else 0) + eqs.εM ω k

/-- Definitional equality for `LinearCausalEquations.mediatorFun`. -/
theorem LinearCausalEquations.mediatorFun_def {Ω : Type*} {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (t : Bool) :
    eqs.mediatorFun t = fun ω k ↦ eqs.α₀ k + (if t then eqs.α k else 0) + eqs.εM ω k := by rfl

/-- Pointwise evaluation of `LinearCausalEquations.mediatorFun`. -/
@[simp, grind =] theorem LinearCausalEquations.mediatorFun_apply {Ω : Type*} {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (t : Bool) (ω : Ω) (k : Fin K) :
    eqs.mediatorFun t ω k = eqs.α₀ k + (if t then eqs.α k else 0) + eqs.εM ω k := by rfl

/-- Potential outcome schedule $Y(t, \bm{m}, \omega) = \tau_0 + \tau t + \bm{\beta}^\top \bm{m} +
\epsilon^{(Y)}(\omega)$ induced by `eqs`. -/
def LinearCausalEquations.outcomeFun {Ω : Type*} {K : ℕ} (eqs : LinearCausalEquations Ω K)
    (t : Bool) (m : Fin K → ℝ) (ω : Ω) : ℝ :=
  eqs.τ₀ + (if t then eqs.τ else 0) + (∑ k : Fin K, eqs.β k * m k) + eqs.εY ω

/-- Definitional equality for `LinearCausalEquations.outcomeFun`. -/
theorem LinearCausalEquations.outcomeFun_def {Ω : Type*} {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (t : Bool) (m : Fin K → ℝ) :
    eqs.outcomeFun t m =
      fun ω ↦ eqs.τ₀ + (if t then eqs.τ else 0) +
        (∑ k : Fin K, eqs.β k * m k) + eqs.εY ω := by rfl

/-- Pointwise evaluation of `LinearCausalEquations.outcomeFun`. -/
@[simp, grind =] theorem LinearCausalEquations.outcomeFun_apply {Ω : Type*} {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (t : Bool) (m : Fin K → ℝ) (ω : Ω) :
    eqs.outcomeFun t m ω =
      eqs.τ₀ + (if t then eqs.τ else 0) + (∑ k : Fin K, eqs.β k * m k) + eqs.εY ω := by rfl

/-- Linear functional $\bm{m} \mapsto \sum_{k=1}^K \beta_k m_k$ on `(Fin K → ℝ)`. -/
def mediatorLinearFunctional {K : ℕ} (β : Fin K → ℝ) : (Fin K → ℝ) →ₗ[ℝ] ℝ where
  toFun m := ∑ k : Fin K, β k * m k
  map_add' m₁ m₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c m := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Pointwise evaluation of `mediatorLinearFunctional`. -/
@[simp, grind =] theorem mediatorLinearFunctional_apply {K : ℕ} (β m : Fin K → ℝ) :
    mediatorLinearFunctional β m = ∑ k : Fin K, β k * m k := by rfl

/-- Zero-mean and integrability regularity condition on the structural disturbances
$(\bm{\epsilon}^{(M)}, \epsilon^{(Y)})$ with respect to `P : Measure Ω`. -/
def LinearCausalEquations.HasZeroMeanErrors {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (P : Measure Ω) : Prop :=
  (∀ k, Integrable (fun ω ↦ eqs.εM ω k) P) ∧
    Integrable eqs.εY P ∧
    (∀ k, ∫ ω, eqs.εM ω k ∂P = 0) ∧
    (∫ ω, eqs.εY ω ∂P = 0)

/-- Definitional equality for `LinearCausalEquations.HasZeroMeanErrors`. -/
theorem LinearCausalEquations.hasZeroMeanErrors_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (P : Measure Ω) :
    eqs.HasZeroMeanErrors P =
      ((∀ k, Integrable (fun ω ↦ eqs.εM ω k) P) ∧
        Integrable eqs.εY P ∧
        (∀ k, ∫ ω, eqs.εM ω k ∂P = 0) ∧
        (∫ ω, eqs.εY ω ∂P = 0)) := by rfl

/-- Characterization of `LinearCausalEquations.HasZeroMeanErrors`. -/
@[simp, grind =] theorem LinearCausalEquations.hasZeroMeanErrors_iff {Ω : Type*}
    [MeasurableSpace Ω] {K : ℕ} {eqs : LinearCausalEquations Ω K} {P : Measure Ω} :
    eqs.HasZeroMeanErrors P ↔
      (∀ k, Integrable (fun ω ↦ eqs.εM ω k) P) ∧
        Integrable eqs.εY P ∧
        (∀ k, ∫ ω, eqs.εM ω k ∂P = 0) ∧
        (∫ ω, eqs.εY ω ∂P = 0) := by rfl

/-- Multi-sample second-moment error structure allowing positive semidefinite mediator covariance
$\bm{\Sigma}_M \succeq 0$ (as occurs on all four pure-state quantum mediators simultaneously where
$\gamma_A + L_A = 1$ and $I(A{:}B) = 2 S_A$ constrain $\bm{\epsilon}_s^{(M)}$ to rank at most $2$)
and positive outcome variance $\sigma_Y^2 > 0$, with zero cross-sample correlation across distinct
units $s \ne s'$ and arbitrary within-sample correlation between $\bm{\epsilon}_s^{(M)}$ and
$\epsilon_s^{(Y)}$. -/
def HasSemidefErrorStructure {S Ω : Type*} [DecidableEq S] [MeasurableSpace Ω] {K : ℕ}
    (eqs : S → LinearCausalEquations Ω K) (covM : Matrix (Fin K) (Fin K) ℝ) (σY_sq : ℝ)
    (P : Measure Ω) : Prop :=
  (∀ s, (eqs s).HasZeroMeanErrors P) ∧
    (∀ s s' j k, Integrable (fun ω ↦ (eqs s).εM ω j * (eqs s').εM ω k) P) ∧
    (∀ s s', Integrable (fun ω ↦ (eqs s).εY ω * (eqs s').εY ω) P) ∧
    (∀ s s' j k,
      ∫ ω, (eqs s).εM ω j * (eqs s').εM ω k ∂P = if s = s' then covM j k else 0) ∧
    (∀ s s', ∫ ω, (eqs s).εY ω * (eqs s').εY ω ∂P = if s = s' then σY_sq else 0) ∧
    covM.PosSemidef ∧
    0 < σY_sq

/-- Definitional equality for `HasSemidefErrorStructure`. -/
theorem hasSemidefErrorStructure_def {S Ω : Type*} [DecidableEq S] [MeasurableSpace Ω] {K : ℕ}
    (eqs : S → LinearCausalEquations Ω K) (covM : Matrix (Fin K) (Fin K) ℝ) (σY_sq : ℝ)
    (P : Measure Ω) :
    HasSemidefErrorStructure eqs covM σY_sq P =
      ((∀ s, (eqs s).HasZeroMeanErrors P) ∧
        (∀ s s' j k, Integrable (fun ω ↦ (eqs s).εM ω j * (eqs s').εM ω k) P) ∧
        (∀ s s', Integrable (fun ω ↦ (eqs s).εY ω * (eqs s').εY ω) P) ∧
        (∀ s s' j k,
          ∫ ω, (eqs s).εM ω j * (eqs s').εM ω k ∂P = if s = s' then covM j k else 0) ∧
        (∀ s s', ∫ ω, (eqs s).εY ω * (eqs s').εY ω ∂P = if s = s' then σY_sq else 0) ∧
        covM.PosSemidef ∧
        0 < σY_sq) := by rfl

/-- Characterization of `HasSemidefErrorStructure`. -/
@[simp, grind =] theorem hasSemidefErrorStructure_iff {S Ω : Type*} [DecidableEq S]
    [MeasurableSpace Ω] {K : ℕ} {eqs : S → LinearCausalEquations Ω K}
    {covM : Matrix (Fin K) (Fin K) ℝ} {σY_sq : ℝ} {P : Measure Ω} :
    HasSemidefErrorStructure eqs covM σY_sq P ↔
      (∀ s, (eqs s).HasZeroMeanErrors P) ∧
        (∀ s s' j k, Integrable (fun ω ↦ (eqs s).εM ω j * (eqs s').εM ω k) P) ∧
        (∀ s s', Integrable (fun ω ↦ (eqs s).εY ω * (eqs s').εY ω) P) ∧
        (∀ s s' j k,
          ∫ ω, (eqs s).εM ω j * (eqs s').εM ω k ∂P = if s = s' then covM j k else 0) ∧
        (∀ s s', ∫ ω, (eqs s).εY ω * (eqs s').εY ω ∂P = if s = s' then σY_sq else 0) ∧
        covM.PosSemidef ∧
        0 < σY_sq := by rfl

/-- Projection from `HasSemidefErrorStructure` to unit-wise `HasZeroMeanErrors`. -/
theorem HasSemidefErrorStructure.hasZeroMeanErrors {S Ω : Type*} [DecidableEq S]
    [MeasurableSpace Ω] {K : ℕ} {eqs : S → LinearCausalEquations Ω K}
    {covM : Matrix (Fin K) (Fin K) ℝ} {σY_sq : ℝ} {P : Measure Ω}
    (h : HasSemidefErrorStructure eqs covM σY_sq P) (s : S) :
    (eqs s).HasZeroMeanErrors P :=
  h.1 s

/-- Full-rank multi-sample error structure:
$\mathbb{E}[\bm{\epsilon}_s^{(M)}] = \bm{0}$, $\mathbb{E}[\epsilon_s^{(Y)}] = 0$,
$\mathbb{E}[\bm{\epsilon}_s^{(M)} \bm{\epsilon}_{s'}^{(M)\top}] = \bm{\Sigma}_M \mathbf{1}_{s=s'}$,
and $\mathbb{E}[\epsilon_s^{(Y)} \epsilon_{s'}^{(Y)}] = \sigma_Y^2 \mathbf{1}_{s=s'}$ with
$\bm{\Sigma}_M \succ 0$ (`covM.PosDef`) and $\sigma_Y^2 > 0$, while permitting within-sample
correlation between $\bm{\epsilon}_s^{(M)}$ and $\epsilon_s^{(Y)}$. -/
def HasErrorStructure {S Ω : Type*} [DecidableEq S] [MeasurableSpace Ω] {K : ℕ}
    (eqs : S → LinearCausalEquations Ω K) (covM : Matrix (Fin K) (Fin K) ℝ) (σY_sq : ℝ)
    (P : Measure Ω) : Prop :=
  (∀ s, (eqs s).HasZeroMeanErrors P) ∧
    (∀ s s' j k, Integrable (fun ω ↦ (eqs s).εM ω j * (eqs s').εM ω k) P) ∧
    (∀ s s', Integrable (fun ω ↦ (eqs s).εY ω * (eqs s').εY ω) P) ∧
    (∀ s s' j k,
      ∫ ω, (eqs s).εM ω j * (eqs s').εM ω k ∂P = if s = s' then covM j k else 0) ∧
    (∀ s s', ∫ ω, (eqs s).εY ω * (eqs s').εY ω ∂P = if s = s' then σY_sq else 0) ∧
    covM.PosDef ∧
    0 < σY_sq

/-- Definitional equality for `HasErrorStructure`. -/
theorem hasErrorStructure_def {S Ω : Type*} [DecidableEq S] [MeasurableSpace Ω] {K : ℕ}
    (eqs : S → LinearCausalEquations Ω K) (covM : Matrix (Fin K) (Fin K) ℝ) (σY_sq : ℝ)
    (P : Measure Ω) :
    HasErrorStructure eqs covM σY_sq P =
      ((∀ s, (eqs s).HasZeroMeanErrors P) ∧
        (∀ s s' j k, Integrable (fun ω ↦ (eqs s).εM ω j * (eqs s').εM ω k) P) ∧
        (∀ s s', Integrable (fun ω ↦ (eqs s).εY ω * (eqs s').εY ω) P) ∧
        (∀ s s' j k,
          ∫ ω, (eqs s).εM ω j * (eqs s').εM ω k ∂P = if s = s' then covM j k else 0) ∧
        (∀ s s', ∫ ω, (eqs s).εY ω * (eqs s').εY ω ∂P = if s = s' then σY_sq else 0) ∧
        covM.PosDef ∧
        0 < σY_sq) := by rfl

/-- Characterization of `HasErrorStructure`. -/
@[simp, grind =] theorem hasErrorStructure_iff {S Ω : Type*} [DecidableEq S] [MeasurableSpace Ω]
    {K : ℕ} {eqs : S → LinearCausalEquations Ω K} {covM : Matrix (Fin K) (Fin K) ℝ} {σY_sq : ℝ}
    {P : Measure Ω} :
    HasErrorStructure eqs covM σY_sq P ↔
      (∀ s, (eqs s).HasZeroMeanErrors P) ∧
        (∀ s s' j k, Integrable (fun ω ↦ (eqs s).εM ω j * (eqs s').εM ω k) P) ∧
        (∀ s s', Integrable (fun ω ↦ (eqs s).εY ω * (eqs s').εY ω) P) ∧
        (∀ s s' j k,
          ∫ ω, (eqs s).εM ω j * (eqs s').εM ω k ∂P = if s = s' then covM j k else 0) ∧
        (∀ s s', ∫ ω, (eqs s).εY ω * (eqs s').εY ω ∂P = if s = s' then σY_sq else 0) ∧
        covM.PosDef ∧
        0 < σY_sq := by rfl

/-- Every `HasErrorStructure` instance (`covM.PosDef`) satisfies `HasSemidefErrorStructure`
(`covM.PosSemidef`). -/
theorem HasErrorStructure.hasSemidefErrorStructure {S Ω : Type*} [DecidableEq S]
    [MeasurableSpace Ω] {K : ℕ} {eqs : S → LinearCausalEquations Ω K}
    {covM : Matrix (Fin K) (Fin K) ℝ} {σY_sq : ℝ} {P : Measure Ω}
    (h : HasErrorStructure eqs covM σY_sq P) :
    HasSemidefErrorStructure eqs covM σY_sq P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.posSemidef, h.2.2.2.2.2.2⟩

/-- Projection from `HasErrorStructure` to unit-wise `HasZeroMeanErrors` (the sole moment condition
needed for the causal decomposition theorem). -/
theorem HasErrorStructure.hasZeroMeanErrors {S Ω : Type*} [DecidableEq S]
    [MeasurableSpace Ω] {K : ℕ} {eqs : S → LinearCausalEquations Ω K}
    {covM : Matrix (Fin K) (Fin K) ℝ} {σY_sq : ℝ} {P : Measure Ω}
    (h : HasErrorStructure eqs covM σY_sq P) (s : S) :
    (eqs s).HasZeroMeanErrors P :=
  h.1 s

/-- Integrability of each potential mediator coordinate `fun ω ↦ eqs.mediatorFun t ω k` under
`HasZeroMeanErrors` on a probability space. -/
theorem LinearCausalEquations.integrable_mediatorFun {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {eqs : LinearCausalEquations Ω K} {P : Measure Ω} [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) (t : Bool) (k : Fin K) :
    Integrable (fun ω ↦ eqs.mediatorFun t ω k) P := by
  simp only [mediatorFun_def]
  exact (integrable_const _).add (hErr.1 k)

/-- Expectation of each potential mediator coordinate:
$\mathbb{E}[M_k(t)] = \alpha_{0,k} + \mathbf{1}_{t=1}\alpha_k$. -/
theorem LinearCausalEquations.integral_mediatorFun {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {eqs : LinearCausalEquations Ω K} {P : Measure Ω} [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) (t : Bool) (k : Fin K) :
    ∫ ω, eqs.mediatorFun t ω k ∂P = eqs.α₀ k + (if t then eqs.α k else 0) := by
  simp only [mediatorFun_def]
  rw [integral_add (integrable_const _) (hErr.1 k), hErr.2.2.1 k, add_zero, integral_const,
    probReal_univ, one_smul]

/-- Integrability of the potential outcome `fun ω ↦ eqs.outcomeFun t m ω` under
`HasZeroMeanErrors` on a probability space. -/
theorem LinearCausalEquations.integrable_outcomeFun {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {eqs : LinearCausalEquations Ω K} {P : Measure Ω} [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) (t : Bool) (m : Fin K → ℝ) :
    Integrable (fun ω ↦ eqs.outcomeFun t m ω) P := by
  simp only [outcomeFun_def]
  exact (integrable_const _).add hErr.2.1

/-- Expectation of the potential outcome at fixed mediator vector $\bm{m}$:
$\mathbb{E}[Y(t, \bm{m})] = \tau_0 + \mathbf{1}_{t=1}\tau + \bm{\beta}^\top \bm{m}$. -/
theorem LinearCausalEquations.integral_outcomeFun {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {eqs : LinearCausalEquations Ω K} {P : Measure Ω} [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) (t : Bool) (m : Fin K → ℝ) :
    ∫ ω, eqs.outcomeFun t m ω ∂P =
      eqs.τ₀ + (if t then eqs.τ else 0) + ∑ k : Fin K, eqs.β k * m k := by
  simp only [outcomeFun_def]
  rw [integral_add (integrable_const _) hErr.2.1, hErr.2.2.2, add_zero, integral_const,
    probReal_univ, one_smul]

/-- Integrability of the nested counterfactual outcome
`fun ω ↦ eqs.outcomeFun t (eqs.mediatorFun t' ω) ω` under `HasZeroMeanErrors`. -/
theorem LinearCausalEquations.integrable_nested {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {eqs : LinearCausalEquations Ω K} {P : Measure Ω} [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) (t t' : Bool) :
    Integrable (fun ω ↦ eqs.outcomeFun t (eqs.mediatorFun t' ω) ω) P := by
  have hrew : (fun ω ↦ eqs.outcomeFun t (eqs.mediatorFun t' ω) ω) =
      fun ω ↦ (eqs.τ₀ + (if t then eqs.τ else 0)) +
        ((∑ k : Fin K, eqs.β k * eqs.mediatorFun t' ω k) + eqs.εY ω) := by
    ext ω
    simp only [outcomeFun_apply]
    ring
  rw [hrew]
  refine (integrable_const _).add ((integrable_finsetSum Finset.univ fun k _ ↦ ?_).add hErr.2.1)
  exact (eqs.integrable_mediatorFun hErr t' k).const_mul (eqs.β k)

/-- Expected nested counterfactual under the linear SEM:
$\mathbb{E}[Y(t, \bm{M}(t'))] = \tau_0 + \mathbf{1}_{t=1}\tau + \bm{\beta}^\top \bm{\alpha}_0 +
\mathbf{1}_{t'=1}\bm{\beta}^\top \bm{\alpha}$. -/
theorem LinearCausalEquations.integral_nested {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {eqs : LinearCausalEquations Ω K} {P : Measure Ω} [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) (t t' : Bool) :
    ∫ ω, eqs.outcomeFun t (eqs.mediatorFun t' ω) ω ∂P =
      eqs.τ₀ + (if t then eqs.τ else 0) + (∑ k : Fin K, eqs.β k * eqs.α₀ k) +
        (if t' then ∑ k : Fin K, eqs.α k * eqs.β k else 0) := by
  have hint_med : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun ω ↦ eqs.β k * eqs.mediatorFun t' ω k) P :=
    fun k _ ↦ (eqs.integrable_mediatorFun hErr t' k).const_mul (eqs.β k)
  have hint_sum : Integrable (fun ω ↦ ∑ k : Fin K, eqs.β k * eqs.mediatorFun t' ω k) P :=
    integrable_finsetSum Finset.univ hint_med
  have hrew : (fun ω ↦ eqs.outcomeFun t (eqs.mediatorFun t' ω) ω) =
      fun ω ↦ (eqs.τ₀ + (if t then eqs.τ else 0)) +
        ((∑ k : Fin K, eqs.β k * eqs.mediatorFun t' ω k) + eqs.εY ω) := by
    ext ω
    simp only [outcomeFun_apply]
    ring
  have hint_rhs : Integrable
      (fun ω ↦ (∑ k : Fin K, eqs.β k * eqs.mediatorFun t' ω k) + eqs.εY ω) P :=
    hint_sum.add hErr.2.1
  rw [show (∫ ω, eqs.outcomeFun t (eqs.mediatorFun t' ω) ω ∂P) =
      ∫ ω, ((eqs.τ₀ + (if t then eqs.τ else 0)) +
        ((∑ k : Fin K, eqs.β k * eqs.mediatorFun t' ω k) + eqs.εY ω)) ∂P by
      exact congrArg (fun f ↦ ∫ ω, f ω ∂P) hrew,
    integral_add (integrable_const _) hint_rhs,
    integral_add hint_sum hErr.2.1, hErr.2.2.2, add_zero, integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ hint_med]
  have hsum : (∑ k : Fin K, ∫ ω, eqs.β k * eqs.mediatorFun t' ω k ∂P) =
      (∑ k : Fin K, eqs.β k * eqs.α₀ k) + (if t' then ∑ k : Fin K, eqs.α k * eqs.β k else 0) := by
    have hterm : ∀ k : Fin K, (∫ ω, eqs.β k * eqs.mediatorFun t' ω k ∂P) =
        eqs.β k * eqs.α₀ k + (if t' then eqs.α k * eqs.β k else 0) := by
      intro k
      rw [integral_const_mul, eqs.integral_mediatorFun hErr t' k]
      cases t' <;> simp
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    cases t' <;> simp
  rw [hsum]
  ring

end LinearStructuralCausalModel

/-! ### 3. Identifying Assumptions and Design-Satisfaction Propositions -/

section IdentifyingAssumptions

/-- **Sequential Ignorability for Paired Design:**
(1) treatment `T` is jointly independent of `(Y t' m, M t)`, and
(2) conditional on `T`, `Y t' m` and `M t` are independent for all `t, t' : Bool` and `m`. -/
def SequentialIgnorability {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {K : ℕ}
    (T : Ω → Bool) (M : Bool → Ω → Fin K → ℝ) (Y : Bool → (Fin K → ℝ) → Ω → ℝ)
    (hT : Measurable T) (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ProbabilityTheory.IsSequentialIgnorable T M Y hT P

/-- Definitional equality for `SequentialIgnorability`. -/
theorem sequentialIgnorability_def {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {K : ℕ}
    (T : Ω → Bool) (M : Bool → Ω → Fin K → ℝ) (Y : Bool → (Fin K → ℝ) → Ω → ℝ)
    (hT : Measurable T) (P : Measure Ω) [IsFiniteMeasure P] :
    SequentialIgnorability T M Y hT P = ProbabilityTheory.IsSequentialIgnorable T M Y hT P := by
  rfl

/-- Characterization of `SequentialIgnorability`. -/
@[simp, grind =] theorem sequentialIgnorability_iff {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {K : ℕ} {T : Ω → Bool} {M : Bool → Ω → Fin K → ℝ}
    {Y : Bool → (Fin K → ℝ) → Ω → ℝ} {hT : Measurable T} {P : Measure Ω} [IsFiniteMeasure P] :
    SequentialIgnorability T M Y hT P ↔
      ProbabilityTheory.IsSequentialIgnorable T M Y hT P := by rfl

/-- **No Treatment-Mediator Interaction:**
$\mathbb{E}[Y(t, \bm{m}) - Y(t, \bm{m}')] = \bm{\beta}^\top (\bm{m} - \bm{m}')$ for all
$t \in \{0,1\}$ and $\bm{m}, \bm{m}' \in \mathbb{R}^K$. -/
def NoTreatmentMediatorInteraction {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (β : Fin K → ℝ) (P : Measure Ω) : Prop :=
  ProbabilityTheory.HasNoMediatorInteraction Y (mediatorLinearFunctional β) P

/-- Definitional equality for `NoTreatmentMediatorInteraction`. -/
theorem noTreatmentMediatorInteraction_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) (β : Fin K → ℝ) (P : Measure Ω) :
    NoTreatmentMediatorInteraction Y β P =
      ProbabilityTheory.HasNoMediatorInteraction Y (mediatorLinearFunctional β) P := by rfl

/-- Characterization of `NoTreatmentMediatorInteraction` in coordinates. -/
@[simp, grind =] theorem noTreatmentMediatorInteraction_iff {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} {Y : Bool → (Fin K → ℝ) → Ω → ℝ} {β : Fin K → ℝ} {P : Measure Ω} :
    NoTreatmentMediatorInteraction Y β P ↔
      ∀ t : Bool, ∀ m m' : Fin K → ℝ,
        (∫ ω, (Y t m ω - Y t m' ω) ∂P) = ∑ k : Fin K, β k * (m k - m' k) := by
  rfl

/-- **Causal Consistency:** observed mediators and outcomes coincide with the
potential mediators and outcomes under each treatment regime `t : Bool`. -/
def HasCausalConsistency {S : Type*} {K : ℕ} (M : Bool → S → Fin K → ℝ)
    (Y : Bool → (Fin K → ℝ) → S → ℝ) (M_obs : Bool → S → Fin K → ℝ)
    (Y_obs : Bool → S → ℝ) : Prop :=
  (∀ t : Bool, ∀ s : S, M_obs t s = M t s) ∧
    (∀ t : Bool, ∀ s : S, Y_obs t s = Y t (M t s) s)

/-- Characterization of `HasCausalConsistency`. -/
@[simp, grind =] theorem hasCausalConsistency_iff {S : Type*} {K : ℕ}
    {M : Bool → S → Fin K → ℝ} {Y : Bool → (Fin K → ℝ) → S → ℝ}
    {M_obs : Bool → S → Fin K → ℝ} {Y_obs : Bool → S → ℝ} :
    HasCausalConsistency M Y M_obs Y_obs ↔
      (∀ t : Bool, ∀ s : S, M_obs t s = M t s) ∧
        (∀ t : Bool, ∀ s : S, Y_obs t s = Y t (M t s) s) := by rfl

/-- Under `HasCausalConsistency`, realized outcomes along any assignment `T : S → Bool` coincide
with `ProbabilityTheory.realizedOutcome`. -/
theorem HasCausalConsistency.realizedOutcome_eq {S : Type*} {K : ℕ}
    {M : Bool → S → Fin K → ℝ} {Y : Bool → (Fin K → ℝ) → S → ℝ}
    {M_obs : Bool → S → Fin K → ℝ} {Y_obs : Bool → S → ℝ}
    (hCons : HasCausalConsistency M Y M_obs Y_obs) (T : S → Bool) (s : S) :
    ProbabilityTheory.realizedOutcome T M_obs s = ProbabilityTheory.realizedOutcome T M s ∧
      ProbabilityTheory.realizedOutcome T Y_obs s =
        ProbabilityTheory.realizedOutcome T (fun t s' ↦ Y t (M t s') s') s := by
  simp only [ProbabilityTheory.realizedOutcome_apply, hCons.1, hCons.2, and_self]

/-- **No Interference:** unit `s`'s potential mediators and outcomes depend
only on unit `s`'s own assigned treatment `a s`, not on treatments assigned to `s' ≠ s`. -/
def NoInterference {S : Type*} {K : ℕ} (M_alloc : (S → Bool) → S → Fin K → ℝ)
    (Y_alloc : (S → Bool) → (Fin K → ℝ) → S → ℝ) : Prop :=
  ∀ (a a' : S → Bool) (s : S), a s = a' s →
    M_alloc a s = M_alloc a' s ∧ ∀ m : Fin K → ℝ, Y_alloc a m s = Y_alloc a' m s

/-- Characterization of `NoInterference`. -/
@[simp, grind =] theorem noInterference_iff {S : Type*} {K : ℕ}
    {M_alloc : (S → Bool) → S → Fin K → ℝ} {Y_alloc : (S → Bool) → (Fin K → ℝ) → S → ℝ} :
    NoInterference M_alloc Y_alloc ↔
      ∀ (a a' : S → Bool) (s : S), a s = a' s →
        M_alloc a s = M_alloc a' s ∧ ∀ m : Fin K → ℝ, Y_alloc a m s = Y_alloc a' m s := by
  rfl

/-- **No Hidden Versions / Single Treatment Version:** each treatment level
`t : Bool` corresponds to a single well-defined mapping across any implementation versions `V`. -/
def SingleTreatmentVersion {S V : Type*} {K : ℕ} (M_ver : Bool → V → S → Fin K → ℝ)
    (Y_ver : Bool → V → (Fin K → ℝ) → S → ℝ) : Prop :=
  ∀ (t : Bool) (v v' : V),
    (∀ s : S, M_ver t v s = M_ver t v' s) ∧
      (∀ (m : Fin K → ℝ) (s : S), Y_ver t v m s = Y_ver t v' m s)

/-- Characterization of `SingleTreatmentVersion`. -/
@[simp, grind =] theorem singleTreatmentVersion_iff {S V : Type*} {K : ℕ}
    {M_ver : Bool → V → S → Fin K → ℝ} {Y_ver : Bool → V → (Fin K → ℝ) → S → ℝ} :
    SingleTreatmentVersion M_ver Y_ver ↔
      ∀ (t : Bool) (v v' : V),
        (∀ s : S, M_ver t v s = M_ver t v' s) ∧
          (∀ (m : Fin K → ℝ) (s : S), Y_ver t v m s = Y_ver t v' m s) := by
  rfl

/-- **Consistency and SUTVA:** combines `HasCausalConsistency`,
`NoInterference`, `SingleTreatmentVersion`, and single-unit factorization of multi-unit
allocation/version schedules `(M_full, Y_full)` through `(M, Y)`. -/
def ConsistencyAndSUTVA {S V : Type*} {K : ℕ}
    (M_full : (S → Bool) → V → S → Fin K → ℝ)
    (Y_full : (S → Bool) → V → (Fin K → ℝ) → S → ℝ)
    (M : Bool → S → Fin K → ℝ) (Y : Bool → (Fin K → ℝ) → S → ℝ)
    (M_obs : Bool → S → Fin K → ℝ) (Y_obs : Bool → S → ℝ) : Prop :=
  HasCausalConsistency M Y M_obs Y_obs ∧
    (∀ v : V, NoInterference (fun a s ↦ M_full a v s) (fun a m s ↦ Y_full a v m s)) ∧
    SingleTreatmentVersion (fun t v s ↦ M_full (fun _ ↦ t) v s)
      (fun t v m s ↦ Y_full (fun _ ↦ t) v m s) ∧
    (∀ (a : S → Bool) (v : V) (s : S),
      M_full a v s = M (a s) s ∧ ∀ m : Fin K → ℝ, Y_full a v m s = Y (a s) m s)

/-- Characterization of `ConsistencyAndSUTVA`. -/
@[simp, grind =] theorem consistencyAndSUTVA_iff {S V : Type*} {K : ℕ}
    {M_full : (S → Bool) → V → S → Fin K → ℝ}
    {Y_full : (S → Bool) → V → (Fin K → ℝ) → S → ℝ}
    {M : Bool → S → Fin K → ℝ} {Y : Bool → (Fin K → ℝ) → S → ℝ}
    {M_obs : Bool → S → Fin K → ℝ} {Y_obs : Bool → S → ℝ} :
    ConsistencyAndSUTVA M_full Y_full M Y M_obs Y_obs ↔
      HasCausalConsistency M Y M_obs Y_obs ∧
        (∀ v : V, NoInterference (fun a s ↦ M_full a v s) (fun a m s ↦ Y_full a v m s)) ∧
        SingleTreatmentVersion (fun t v s ↦ M_full (fun _ ↦ t) v s)
          (fun t v m s ↦ Y_full (fun _ ↦ t) v m s) ∧
        (∀ (a : S → Bool) (v : V) (s : S),
          M_full a v s = M (a s) s ∧ ∀ m : Fin K → ℝ, Y_full a v m s = Y (a s) m s) := by
  rfl

/-- **SUTVA factorization theorem:** any multi-unit schedule `(M_full, Y_full)` satisfying
no-interference, single-treatment-version across a nonempty version space `V`, and consistency
factors through single-unit potential schedules `(M, Y)` satisfying
`ConsistencyAndSUTVA`. -/
theorem sutva_factorization {S V : Type*} [Nonempty V] {K : ℕ}
    (M_full : (S → Bool) → V → S → Fin K → ℝ)
    (Y_full : (S → Bool) → V → (Fin K → ℝ) → S → ℝ)
    (M_obs : Bool → S → Fin K → ℝ) (Y_obs : Bool → S → ℝ)
    (hNoInt : ∀ v : V, NoInterference (fun a s ↦ M_full a v s) (fun a m s ↦ Y_full a v m s))
    (hSingle : SingleTreatmentVersion (fun t v s ↦ M_full (fun _ ↦ t) v s)
      (fun t v m s ↦ Y_full (fun _ ↦ t) v m s))
    (hObsM : ∀ t : Bool, ∀ v : V, ∀ s : S, M_obs t s = M_full (fun _ ↦ t) v s)
    (hObsY : ∀ t : Bool, ∀ v : V, ∀ s : S,
      Y_obs t s = Y_full (fun _ ↦ t) v (M_obs t s) s) :
    ∃ (M : Bool → S → Fin K → ℝ) (Y : Bool → (Fin K → ℝ) → S → ℝ),
      ConsistencyAndSUTVA M_full Y_full M Y M_obs Y_obs := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun t s ↦ M_full (fun _ ↦ t) v₀ s, fun t m s ↦ Y_full (fun _ ↦ t) v₀ m s,
    ⟨⟨fun t s ↦ hObsM t v₀ s, fun t s ↦ ?_⟩, hNoInt, hSingle, fun a v s ↦ ?_⟩⟩
  · rw [hObsY t v₀ s, hObsM t v₀ s]
  · refine ⟨((hNoInt v) a (fun _ ↦ a s) s rfl).1.trans ((hSingle (a s) v v₀).1 s), fun m ↦ ?_⟩
    exact ((hNoInt v) a (fun _ ↦ a s) s rfl).2 m |>.trans ((hSingle (a s) v v₀).2 m s)

/-- **Design-satisfaction proposition (No Treatment-Mediator Interaction by linearity):** on a
probability space, `eqs.outcomeFun` satisfies `NoTreatmentMediatorInteraction` under
`eqs.HasZeroMeanErrors P`. -/
theorem linearCausalEquations_noInteraction {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (P : Measure Ω) [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) :
    NoTreatmentMediatorInteraction eqs.outcomeFun eqs.β P := by
  rw [noTreatmentMediatorInteraction_iff]
  intro t m m'
  rw [integral_sub (eqs.integrable_outcomeFun hErr t m) (eqs.integrable_outcomeFun hErr t m'),
    eqs.integral_outcomeFun hErr t m, eqs.integral_outcomeFun hErr t m']
  have hdiff : (eqs.τ₀ + (if t then eqs.τ else 0) + ∑ k : Fin K, eqs.β k * m k) -
      (eqs.τ₀ + (if t then eqs.τ else 0) + ∑ k : Fin K, eqs.β k * m' k) =
      (∑ k : Fin K, eqs.β k * m k) - ∑ k : Fin K, eqs.β k * m' k := by ring
  rw [hdiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ (mul_sub (eqs.β k) (m k) (m' k)).symm

/-- **Design-satisfaction proposition (Sequential Ignorability by paired simulation design):**
when architecture assignment `T` is independent of `(X, εY)`, input `X` is independent of
outcome disturbance `εY`, mediators `M t ω = postHocMediator t (X ω)` are deterministic
measurable functions of `X ω`, and potential outcomes `Y t' m ω = outcomeEval t' m (εY ω)`
are measurable functions of `(t', m, εY ω)`, `SequentialIgnorability T M Y hT P` holds. -/
theorem pairedSimulation_sequentialIgnorability
    {Ω 𝒳 𝒱 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒱] {K : ℕ}
    {T : Ω → Bool} (hT : Measurable T)
    {X : Ω → 𝒳} (hX : Measurable X)
    {εY : Ω → 𝒱} (hεY : Measurable εY)
    {postHocMediator : Bool → 𝒳 → Fin K → ℝ}
    (hM : ∀ t, Measurable (postHocMediator t))
    {outcomeEval : Bool → (Fin K → ℝ) → 𝒱 → ℝ}
    (hY : ∀ t' m, Measurable (outcomeEval t' m))
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hIndT : IndepFun T (fun ω ↦ (X ω, εY ω)) P)
    (hIndXε : IndepFun X εY P) :
    SequentialIgnorability T (fun t ω ↦ postHocMediator t (X ω))
      (fun t' m ω ↦ outcomeEval t' m (εY ω)) hT P := by
  rw [sequentialIgnorability_iff]
  exact ProbabilityTheory.isSequentialIgnorable_of_indep_noise hT
    (fun _ ↦ hX) (fun _ ↦ hεY) hM hY
    (fun _ _ ↦ hIndT.comp measurable_id measurable_swap)
    (fun _ _ ↦ hIndXε.symm)

/-- **Design-satisfaction proposition (Sequential Ignorability for fixed test sample):**
when conditioning on a fixed input $x_s$ so post-hoc mediators `M t ω = m₀ t` are deterministic
for each architecture `t : Bool` and `T` is independent of `Y t' m` (in particular whenever
`T` is deterministically assigned), `SequentialIgnorability` holds without extra measurability
hypotheses on `Y`. -/
theorem fixedSample_sequentialIgnorability
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {K : ℕ}
    {T : Ω → Bool} (hT : Measurable T) (m₀ : Bool → Fin K → ℝ)
    (Y : Bool → (Fin K → ℝ) → Ω → ℝ) {P : Measure Ω} [IsFiniteMeasure P]
    (hIndT : ∀ t' : Bool, ∀ m : Fin K → ℝ, IndepFun T (fun ω ↦ Y t' m ω) P) :
    SequentialIgnorability T (fun t _ ↦ m₀ t) Y hT P :=
  ProbabilityTheory.isSequentialIgnorable_of_deterministic_assignment hT m₀ Y hIndT

/-- **Design-satisfaction proposition (Consistency and SUTVA by simulation construction):**
an independent per-unit paired evaluation pipeline satisfies `ConsistencyAndSUTVA` by
construction. -/
theorem pairedSimulation_consistencyAndSUTVA {S V 𝒳 : Type*} {K : ℕ}
    (x : S → 𝒳) (unitMediator : Bool → 𝒳 → Fin K → ℝ)
    (unitOutcome : Bool → (Fin K → ℝ) → 𝒳 → ℝ) :
    ConsistencyAndSUTVA
      (fun a (_ : V) s ↦ unitMediator (a s) (x s))
      (fun a (_ : V) m s ↦ unitOutcome (a s) m (x s))
      (fun t s ↦ unitMediator t (x s))
      (fun t m s ↦ unitOutcome t m (x s))
      (fun t s ↦ unitMediator t (x s))
      (fun t s ↦ unitOutcome t (unitMediator t (x s)) (x s)) := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ a a' s ha ↦ ?_,
    fun _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  dsimp only
  rw [ha]
  exact ⟨rfl, fun _ ↦ rfl⟩

end IdentifyingAssumptions

/-! ### 4. Counterfactual Causal Decomposition of Architectural Effects -/

section CausalDecompositionTheorem

/-- **Counterfactual Causal Decomposition of Architectural Effects (Population Form):**
under the linear structural causal model `eqs` with zero-mean integrable errors
`eqs.HasZeroMeanErrors P` and consistency `Y_obs t ω = eqs.outcomeFun t (eqs.mediatorFun t ω) ω`:
1. $\mathrm{NDE}_{t_0} = \tau$ for both baseline ($t_0 = \mathrm{false}$) and enhanced
   ($t_0 = \mathrm{true}$) mediator arms;
2. $\mathrm{NIE}_{t_1} = \sum_{k=1}^K \alpha_k \beta_k$ for both $t_1 = \mathrm{true}$ and
   $t_1 = \mathrm{false}$;
3. $\mathrm{ATE} = \tau + \sum_{k=1}^K \alpha_k \beta_k$ for both the counterfactual mediation
   estimand and the observed treatment contrast;
4. the additive decomposition $\mathrm{ATE} = \mathrm{DE} + \mathrm{IE}$ holds uniquely for
   $\mathrm{DE} = \mathrm{NDE}$ and $\mathrm{IE} = \mathrm{NIE}$. -/
theorem counterfactual_causal_decomposition {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (P : Measure Ω) [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) (Y_obs : Bool → Ω → ℝ)
    (hCons : ∀ t : Bool, ∀ ω : Ω, Y_obs t ω = eqs.outcomeFun t (eqs.mediatorFun t ω) ω) :
    (∀ t₀ : Bool,
      ProbabilityTheory.avgNaturalDirectEffect eqs.outcomeFun eqs.mediatorFun t₀ P = eqs.τ) ∧
    (∀ t₁ : Bool,
      ProbabilityTheory.avgNaturalIndirectEffect eqs.outcomeFun eqs.mediatorFun t₁ P =
        ∑ k : Fin K, eqs.α k * eqs.β k) ∧
    ProbabilityTheory.avgTotalMediationEffect eqs.outcomeFun eqs.mediatorFun P =
      eqs.τ + ∑ k : Fin K, eqs.α k * eqs.β k ∧
    ProbabilityTheory.avgTreatmentEffect Y_obs P =
      eqs.τ + ∑ k : Fin K, eqs.α k * eqs.β k ∧
    (∀ de ie : ℝ,
      de = ProbabilityTheory.avgNaturalDirectEffect eqs.outcomeFun eqs.mediatorFun false P →
      ie = ProbabilityTheory.avgNaturalIndirectEffect eqs.outcomeFun eqs.mediatorFun true P →
      ProbabilityTheory.avgTreatmentEffect Y_obs P = de + ie) := by
  have hNDE : ∀ t₀ : Bool,
      ProbabilityTheory.avgNaturalDirectEffect eqs.outcomeFun eqs.mediatorFun t₀ P = eqs.τ := by
    intro t₀
    exact ProbabilityTheory.linearSem_avgNaturalDirectEffect (μ := P)
      (Y := eqs.outcomeFun) (M := eqs.mediatorFun) (τ₀ := eqs.τ₀) (τ := eqs.τ)
      (β := mediatorLinearFunctional eqs.β) (εY := eqs.εY)
      (fun t m ω ↦ by simp only [LinearCausalEquations.outcomeFun_apply,
        mediatorLinearFunctional_apply]) t₀
  have hNIE : ∀ t₁ : Bool,
      ProbabilityTheory.avgNaturalIndirectEffect eqs.outcomeFun eqs.mediatorFun t₁ P =
        ∑ k : Fin K, eqs.α k * eqs.β k := by
    intro t₁
    have h := ProbabilityTheory.linearSem_avgNaturalIndirectEffect (μ := P)
      (Y := eqs.outcomeFun) (M := eqs.mediatorFun) (τ₀ := eqs.τ₀) (τ := eqs.τ)
      (β := mediatorLinearFunctional eqs.β) (εY := eqs.εY) (α₀ := eqs.α₀) (α := eqs.α)
      (εM := eqs.εM)
      (fun t m ω ↦ by simp only [LinearCausalEquations.outcomeFun_apply,
        mediatorLinearFunctional_apply])
      (fun t ω ↦ by ext k; simp only [LinearCausalEquations.mediatorFun_apply, Pi.add_apply,
        ite_apply, Pi.zero_apply]) t₁
    rw [h, mediatorLinearFunctional_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm (eqs.β k) (eqs.α k)
  have hObsEq : Y_obs = fun t ω ↦ eqs.outcomeFun t (eqs.mediatorFun t ω) ω := by
    ext t ω
    exact hCons t ω
  have hATE_obs : ProbabilityTheory.avgTreatmentEffect Y_obs P =
      eqs.τ + ∑ k : Fin K, eqs.α k * eqs.β k := by
    rw [hObsEq, ProbabilityTheory.avgTreatmentEffect_eq_sub
      (eqs.integrable_nested hErr false false) (eqs.integrable_nested hErr true true),
      eqs.integral_nested hErr true true, eqs.integral_nested hErr false false]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have hATE_med : ProbabilityTheory.avgTotalMediationEffect eqs.outcomeFun eqs.mediatorFun P =
      eqs.τ + ∑ k : Fin K, eqs.α k * eqs.β k := by
    rw [ProbabilityTheory.avgTotalMediationEffect_eq_avgTreatmentEffect, ← hObsEq, hATE_obs]
  refine ⟨hNDE, hNIE, hATE_med, hATE_obs, fun de ie hde hie ↦ ?_⟩
  rw [hde, hie, hNDE false, hNIE true, hATE_obs]

/-- Uniqueness characterization of the direct and indirect components in the counterfactual
causal decomposition: under the linear structural model `eqs`, `(de, ie)` equals `(NDE, NIE)` if
and only if `de = eqs.τ` and `ie = ∑ k : Fin K, eqs.α k * eqs.β k` (which sum to `ATE`). -/
theorem counterfactual_causal_decomposition_unique {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (P : Measure Ω) [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P) (Y_obs : Bool → Ω → ℝ)
    (hCons : ∀ t : Bool, ∀ ω : Ω, Y_obs t ω = eqs.outcomeFun t (eqs.mediatorFun t ω) ω)
    (de ie : ℝ) :
    (de = ProbabilityTheory.avgNaturalDirectEffect eqs.outcomeFun eqs.mediatorFun false P ∧
      ie = ProbabilityTheory.avgNaturalIndirectEffect eqs.outcomeFun eqs.mediatorFun true P) ↔
      (de = eqs.τ ∧ ie = ∑ k : Fin K, eqs.α k * eqs.β k ∧
        ProbabilityTheory.avgTreatmentEffect Y_obs P = de + ie) := by
  obtain ⟨hNDE, hNIE, _, hATE, _⟩ :=
    counterfactual_causal_decomposition eqs P hErr Y_obs hCons
  rw [hNDE false, hNIE true, hATE]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩

/-- **Counterfactual Causal Decomposition of Architectural Effects (Finite-Sample Paired Design
Form):** for $N > 0$ paired observations generated by structural parameters
$(\bm{\alpha}_0, \bm{\alpha}, \tau_0, \tau, \bm{\beta})$ and unit-level disturbances
$(\bm{\epsilon}_s^{(M)}, \epsilon_s^{(Y)})$, the empirical estimators satisfy
$\mathrm{NDE} = \tau$, $\mathrm{NIE} = \sum_{k=1}^K \alpha_k \beta_k$, and
$\mathrm{ATE} = \tau + \sum_{k=1}^K \alpha_k \beta_k$. -/
theorem empirical_counterfactual_causal_decomposition {N K : ℕ} (hN : 0 < N)
    (α₀ α : Fin K → ℝ) (τ₀ τ : ℝ) (β : Fin K → ℝ)
    (εM : Fin N → Fin K → ℝ) (εY : Fin N → ℝ)
    (M_pot : Fin N → Bool → Fin K → ℝ)
    (Y_pot : Fin N → Bool → (Fin K → ℝ) → ℝ)
    (Y_obs : Fin N → Bool → ℝ)
    (hM : ∀ s : Fin N, ∀ t : Bool, ∀ k : Fin K,
      M_pot s t k = α₀ k + (if t then α k else 0) + εM s k)
    (hY : ∀ s : Fin N, ∀ t : Bool, ∀ m : Fin K → ℝ,
      Y_pot s t m = τ₀ + (if t then τ else 0) + (∑ k : Fin K, β k * m k) + εY s)
    (hObs : ∀ s : Fin N, ∀ t : Bool, Y_obs s t = Y_pot s t (M_pot s t)) :
    empiricalNDE Y_pot M_pot = τ ∧
    empiricalNIE Y_pot M_pot = ∑ k : Fin K, α k * β k ∧
    empiricalATE Y_obs = τ + ∑ k : Fin K, α k * β k ∧
    (∀ de ie : ℝ,
      de = empiricalNDE Y_pot M_pot →
      ie = empiricalNIE Y_pot M_pot →
      empiricalATE Y_obs = de + ie) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNDE_s : ∀ s : Fin N, potentialSampleNDE (Y_pot s) (M_pot s) = τ := by
    intro s
    simp only [potentialSampleNDE_apply, hY, ↓reduceIte, Bool.false_eq_true]
    ring
  have hNIE_s : ∀ s : Fin N,
      potentialSampleNIE (Y_pot s) (M_pot s) = ∑ k : Fin K, α k * β k := by
    intro s
    simp only [potentialSampleNIE_apply, hY, hM, ↓reduceIte, Bool.false_eq_true]
    have hsub : (τ₀ + τ + (∑ k : Fin K, β k * (α₀ k + α k + εM s k)) + εY s) -
        (τ₀ + τ + (∑ k : Fin K, β k * (α₀ k + 0 + εM s k)) + εY s) =
        ∑ k : Fin K, (β k * (α₀ k + α k + εM s k) - β k * (α₀ k + 0 + εM s k)) := by
      have h1 : (τ₀ + τ + (∑ k : Fin K, β k * (α₀ k + α k + εM s k)) + εY s) -
          (τ₀ + τ + (∑ k : Fin K, β k * (α₀ k + 0 + εM s k)) + εY s) =
          (∑ k : Fin K, β k * (α₀ k + α k + εM s k)) -
            ∑ k : Fin K, β k * (α₀ k + 0 + εM s k) := by ring
      rw [h1, ← Finset.sum_sub_distrib]
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hNDE : empiricalNDE Y_pot M_pot = τ := by
    rw [empiricalNDE_def]
    simp_rw [hNDE_s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN0]
  have hNIE : empiricalNIE Y_pot M_pot = ∑ k : Fin K, α k * β k := by
    rw [empiricalNIE_def]
    simp_rw [hNIE_s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN0]
  have hATE : empiricalATE Y_obs = τ + ∑ k : Fin K, α k * β k := by
    rw [empiricalATE_eq_empiricalNDE_add_empiricalNIE Y_obs Y_pot M_pot hObs, hNDE, hNIE]
  refine ⟨hNDE, hNIE, hATE, fun de ie hde hie ↦ ?_⟩
  rw [hde, hie, hNDE, hNIE, hATE]

/-- **Proposition (Basis-Invariant Identifiability of Total Indirect Effect under Pure States):**
for pure bipartite quantum states, the four mediators $(S_A, \gamma_A, L_A, I(A{:}B))$ satisfy
$I(A{:}B) = 2 S_A$ and $L_A = 1 - \gamma_A$, inducing linear constraints $\alpha_3 = 2\alpha_0$
and $\alpha_2 = -\alpha_1$. Despite rank deficiency of the 4-mediator matrix, the total indirect
effect $\mathrm{NIE} = \sum_{k=0}^3 \alpha_k \beta_k$ is uniquely identified and invariant to
re-parameterization in terms of the two independent mediators $(S_A, \gamma_A)$:
$$\sum_{k=0}^3 \alpha_k \beta_k = \alpha_0(\beta_0 + 2\beta_3) + \alpha_1(\beta_1 - \beta_2).$$ -/
theorem pureState_indirectEffect_reparameterization (α β : Fin 4 → ℝ)
    (hMutual : α 3 = 2 * α 0) (hLinear : α 2 = -α 1) :
    (∑ k : Fin 4, α k * β k) = α 0 * (β 0 + 2 * β 3) + α 1 * (β 1 - β 2) := by
  rw [Fin.sum_univ_four, hMutual, hLinear]
  ring

/-- **Nonparametric-to-Parametric Identification under Sequential Ignorability and Consistency:**
when `SequentialIgnorability`, `HasCausalConsistency`, and `LinearCausalEquations.HasZeroMeanErrors`
hold with non-degenerate treatment arms $P(T = 0) > 0$ and $P(T = 1) > 0$, the observed group
contrasts identify the mediator pathway coefficients $\alpha_k$ and the total causal effect
$\tau + \sum_{k=1}^K \alpha_k \beta_k$. -/
theorem sequentialIgnorability_identifies_linearCausalEquations
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {K : ℕ}
    (eqs : LinearCausalEquations Ω K) (P : Measure Ω) [IsProbabilityMeasure P]
    (hErr : eqs.HasZeroMeanErrors P)
    {T : Ω → Bool} (hT : Measurable T)
    (hSI : SequentialIgnorability T eqs.mediatorFun eqs.outcomeFun hT P)
    (M_obs : Bool → Ω → Fin K → ℝ) (Y_obs : Bool → Ω → ℝ)
    (hCons : HasCausalConsistency eqs.mediatorFun eqs.outcomeFun M_obs Y_obs)
    (hPos₀ : P {ω | T ω = false} ≠ 0) (hPos₁ : P {ω | T ω = true} ≠ 0) :
    (∀ k : Fin K,
      (⨍ ω in {ω | T ω = true}, ProbabilityTheory.realizedOutcome T M_obs ω k ∂P) -
        (⨍ ω in {ω | T ω = false}, ProbabilityTheory.realizedOutcome T M_obs ω k ∂P) =
        eqs.α k) ∧
    ((⨍ ω in {ω | T ω = true}, ProbabilityTheory.realizedOutcome T Y_obs ω ∂P) -
      (⨍ ω in {ω | T ω = false}, ProbabilityTheory.realizedOutcome T Y_obs ω ∂P) =
      eqs.τ + ∑ k : Fin K, eqs.α k * eqs.β k) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hM_eq : (fun ω ↦ ProbabilityTheory.realizedOutcome T M_obs ω k) =
        ProbabilityTheory.realizedOutcome T (fun t ω ↦ eqs.mediatorFun t ω k) :=
      funext fun ω ↦ by simp only [ProbabilityTheory.realizedOutcome_apply, hCons.1]
    have hIndM : ∀ t : Bool, IndepFun T (fun ω ↦ eqs.mediatorFun t ω k) P := fun t ↦
      (hSI.indepFun t t 0).comp measurable_id ((measurable_pi_apply k).comp measurable_snd)
    rw [hM_eq, ProbabilityTheory.setAverage_realizedOutcome_sub_eq_ate_of_indepFun hT hPos₁ hPos₀
      (eqs.integrable_mediatorFun hErr false k) (eqs.integrable_mediatorFun hErr true k)
      (hIndM false) (hIndM true),
      ProbabilityTheory.avgTreatmentEffect_eq_sub (eqs.integrable_mediatorFun hErr false k)
        (eqs.integrable_mediatorFun hErr true k),
      eqs.integral_mediatorFun hErr true k, eqs.integral_mediatorFun hErr false k]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, add_sub_cancel_left]
  · have hY_eq : ProbabilityTheory.realizedOutcome T Y_obs =
        ProbabilityTheory.realizedOutcome T
          (fun t ω ↦ eqs.outcomeFun t (eqs.mediatorFun t ω) ω) :=
      funext fun ω ↦ by simp only [ProbabilityTheory.realizedOutcome_apply, hCons.2]
    have hφ : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ p.1 + ∑ k : Fin K, eqs.β k * p.2 k) :=
      measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul ((measurable_pi_apply k).comp measurable_snd))
    have hIndY : ∀ t : Bool, IndepFun T (fun ω ↦ eqs.outcomeFun t (eqs.mediatorFun t ω) ω) P :=
      fun t ↦ by
        rw [show (fun ω ↦ eqs.outcomeFun t (eqs.mediatorFun t ω) ω) =
            (fun p : ℝ × (Fin K → ℝ) ↦ p.1 + ∑ k : Fin K, eqs.β k * p.2 k) ∘
              fun ω ↦ (eqs.outcomeFun t 0 ω, eqs.mediatorFun t ω) by
          ext ω; simp [LinearCausalEquations.outcomeFun_apply]; ring]
        exact (hSI.indepFun t t 0).comp measurable_id hφ
    rw [hY_eq, ProbabilityTheory.setAverage_realizedOutcome_sub_eq_ate_of_indepFun hT hPos₁ hPos₀
      (eqs.integrable_nested hErr false false) (eqs.integrable_nested hErr true true)
      (hIndY false) (hIndY true)]
    exact (counterfactual_causal_decomposition eqs P hErr _ (fun _ _ ↦ rfl)).2.2.2.1

end CausalDecompositionTheorem

/-! ### 5. Non-Trivial Concrete Witnesses -/

section ConcreteWitnesses

private noncomputable def uniformBoolMeasure : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureUniformBool :
    IsProbabilityMeasure uniformBoolMeasure := by
  constructor
  have huniv : (Set.univ : Set Bool).encard = 2 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]; rfl
  rw [uniformBoolMeasure, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [uniformBoolMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private theorem integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (f false + f true) / 2 := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_bool]
  simp only [measureReal_def, uniformBoolMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **Non-trivial 4-mediator concrete witness on `Bool`:**
instantiates `LinearCausalEquations Bool 4` (representing the four quantum information-theoretic
mediators $S_A, \gamma_A, L_A, I(A{:}B)$) with non-constant within-sample correlated disturbances
$(\bm{\epsilon}^{(M)}, \epsilon^{(Y)})$ satisfying `HasZeroMeanErrors`, nonzero direct effect
$\tau = 3$, nonzero indirect effect $\sum_{k=0}^3 \alpha_k \beta_k = 5/4$, and total effect
$\mathrm{ATE} = 17/4$. -/
theorem exists_nontrivial_causal_decomposition :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (eqs : LinearCausalEquations Bool 4) (Y_obs : Bool → Bool → ℝ),
      eqs.HasZeroMeanErrors P ∧
      NoTreatmentMediatorInteraction eqs.outcomeFun eqs.β P ∧
      (∀ t ω, Y_obs t ω = eqs.outcomeFun t (eqs.mediatorFun t ω) ω) ∧
      eqs.τ = 3 ∧ eqs.τ ≠ 0 ∧
      (∑ k : Fin 4, eqs.α k * eqs.β k) = 5 / 4 ∧
      (∑ k : Fin 4, eqs.α k * eqs.β k) ≠ 0 ∧
      (∀ t₀, ProbabilityTheory.avgNaturalDirectEffect eqs.outcomeFun eqs.mediatorFun t₀ P = 3) ∧
      (∀ t₁, ProbabilityTheory.avgNaturalIndirectEffect eqs.outcomeFun eqs.mediatorFun t₁ P =
        5 / 4) ∧
      ProbabilityTheory.avgTotalMediationEffect eqs.outcomeFun eqs.mediatorFun P = 17 / 4 ∧
      ProbabilityTheory.avgTreatmentEffect Y_obs P = 17 / 4 := by
  let α₀ : Fin 4 → ℝ := ![1 / 2, 3 / 4, 1 / 4, 1]
  let α : Fin 4 → ℝ := ![1 / 4, -1 / 8, 1 / 8, 1 / 2]
  let β : Fin 4 → ℝ := ![4, 4, -2, 2]
  let εM : Bool → Fin 4 → ℝ := fun b ↦
    if b then ![1 / 8, -1 / 16, 1 / 16, 1 / 4] else ![-1 / 8, 1 / 16, -1 / 16, -1 / 4]
  let εY : Bool → ℝ := fun b ↦ if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let eqs : LinearCausalEquations Bool 4 := ⟨α₀, α, 1 / 2, 3, β, εM, εY⟩
  let Y_obs : Bool → Bool → ℝ := fun t ω ↦ eqs.outcomeFun t (eqs.mediatorFun t ω) ω
  have hErr : eqs.HasZeroMeanErrors uniformBoolMeasure := by
    refine ⟨fun _ ↦ Integrable.of_finite, Integrable.of_finite, fun k ↦ ?_, ?_⟩
    · rw [integral_uniformBoolMeasure]
      fin_cases k <;> simp [eqs, εM] <;> norm_num
    · rw [integral_uniformBoolMeasure]
      simp [eqs, εY]
  have hNoInt := linearCausalEquations_noInteraction eqs uniformBoolMeasure hErr
  obtain ⟨hNDE, hNIE, hATE_med, hATE_obs, _⟩ :=
    counterfactual_causal_decomposition eqs uniformBoolMeasure hErr Y_obs (fun _ _ ↦ rfl)
  have hsum : (∑ k : Fin 4, eqs.α k * eqs.β k) = 5 / 4 := by
    rw [Fin.sum_univ_four]
    simp [eqs, α, β]
    norm_num
  refine ⟨uniformBoolMeasure, instIsProbabilityMeasureUniformBool, eqs, Y_obs, hErr, hNoInt,
    fun _ _ ↦ rfl, rfl, by norm_num, hsum, by rw [hsum]; norm_num, ?_, ?_, ?_, ?_⟩
  · intro t₀; exact hNDE t₀
  · intro t₁; rw [hNIE t₁, hsum]
  · rw [hATE_med, hsum]; norm_num
  · rw [hATE_obs, hsum]; norm_num

private noncomputable def uniformBoolProdMeasure : Measure (Bool × Bool) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsProbabilityMeasureUniformBoolProd :
    IsProbabilityMeasure uniformBoolProdMeasure := by
  constructor
  have huniv : (Set.univ : Set (Bool × Bool)).encard = 4 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool]; rfl
  rw [uniformBoolProdMeasure, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem uniformBoolProdMeasure_singleton (p : Bool × Bool) :
    uniformBoolProdMeasure {p} = (4 : ℝ≥0∞)⁻¹ := by
  rw [uniformBoolProdMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

private theorem integral_uniformBoolProdMeasure (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂uniformBoolProdMeasure =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, measureReal_def, uniformBoolProdMeasure_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private noncomputable def uniformBoolTripleMeasure : Measure (Bool × Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolProdMeasure

private instance instIsProbabilityMeasureUniformBoolTriple :
    IsProbabilityMeasure uniformBoolTripleMeasure := by
  rw [uniformBoolTripleMeasure]
  infer_instance

private theorem indepFun_fst_snd_uniformBoolProd :
    IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd uniformBoolProdMeasure := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have hreal : uniformBoolProdMeasure.real (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t) =
      uniformBoolProdMeasure.real (Prod.fst ⁻¹' s) *
        uniformBoolProdMeasure.real (Prod.snd ⁻¹' t) := by
    have hset : ∀ A : Set (Bool × Bool), uniformBoolProdMeasure.real A =
        (A.indicator (fun _ ↦ (1 : ℝ)) (false, false) +
          A.indicator (fun _ ↦ (1 : ℝ)) (false, true) +
          A.indicator (fun _ ↦ (1 : ℝ)) (true, false) +
          A.indicator (fun _ ↦ (1 : ℝ)) (true, true)) / 4 := by
      intro A
      have h := integral_indicator_const (μ := uniformBoolProdMeasure) (s := A) (1 : ℝ)
        (MeasurableSet.of_discrete (s := A))
      rw [integral_uniformBoolProdMeasure, smul_eq_mul, mul_one] at h
      exact h.symm
    rw [hset, hset, hset]
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage]
    by_cases hsf : false ∈ s <;> by_cases hst : true ∈ s <;>
      by_cases htf : false ∈ t <;> by_cases htt : true ∈ t <;>
      simp [hsf, hst, htf, htt] <;> norm_num
  rw [← ofReal_measureReal (s := Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t), hreal,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]

private theorem indepFun_fst_snd_prod_measure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  have hpair : (fun z : α × β ↦ (z.1, z.2)) = id := rfl
  rw [hpair, Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod,
    measure_univ, measure_univ, one_smul, one_smul]

private theorem indepFun_snd_comp_prod_measure {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : β → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g ν) :
    IndepFun (fun p : α × β ↦ f p.2) (fun p : α × β ↦ g p.2) (μ.prod ν) := by
  have hfst : AEMeasurable (fun p : α × β ↦ f p.2) (μ.prod ν) :=
    (hf.comp measurable_snd).aemeasurable
  have hsnd : AEMeasurable (fun p : α × β ↦ g p.2) (μ.prod ν) :=
    (hg.comp measurable_snd).aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hfst hsnd]
  have h0 : (fun p : α × β ↦ (f p.2, g p.2)) = (fun q : β ↦ (f q, g q)) ∘ Prod.snd := rfl
  have h1 : (fun p : α × β ↦ f p.2) = f ∘ Prod.snd := rfl
  have h2 : (fun p : α × β ↦ g p.2) = g ∘ Prod.snd := rfl
  rw [h0, h1, h2, ← Measure.map_map (hf.prodMk hg) measurable_snd,
    ← Measure.map_map hf measurable_snd, ← Measure.map_map hg measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul,
    ← indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  exact hind

private theorem integral_fst_prod_finite {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Finite α] [Finite β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsProbabilityMeasure ν] (f : α → ℝ) :
    ∫ p : α × β, f p.1 ∂(μ.prod ν) = ∫ x, f x ∂μ := by
  rw [integral_prod _ Integrable.of_finite]
  simp

private theorem integral_snd_prod_finite {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Finite α] [Finite β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (f : β → ℝ) :
    ∫ p : α × β, f p.2 ∂(μ.prod ν) = ∫ y, f y ∂ν := by
  rw [integral_prod _ Integrable.of_finite]
  simp

private theorem integral_prod_mul_finite {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Finite α] [Finite β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (g : β → ℝ) :
    ∫ p : α × β, f p.1 * g p.2 ∂(μ.prod ν) = (∫ x, f x ∂μ) * ∫ y, g y ∂ν := by
  rw [integral_prod _ Integrable.of_finite]
  simp_rw [integral_const_mul]
  exact integral_mul_const _ _

/-- **Joint identifiability witness:** exhibits a concrete paired simulation on
`(Bool × Bool × Bool)` with non-constant treatment `T = Prod.fst`, non-trivial implementation
version space `V = Bool`, and $K = 4$ quantum mediators where `SequentialIgnorability`,
`NoTreatmentMediatorInteraction`, `ConsistencyAndSUTVA`,
`LinearCausalEquations.HasZeroMeanErrors`, and the counterfactual causal decomposition all hold
simultaneously with nonzero direct (`3`) and indirect (`5 / 4`) effects. -/
theorem exists_joint_identifiable_causal_decomposition :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P)
      (T : Bool × Bool × Bool → Bool) (hT : Measurable T)
      (eqs : LinearCausalEquations (Bool × Bool × Bool) 4)
      (Y_obs : Bool → Bool × Bool × Bool → ℝ),
      SequentialIgnorability T eqs.mediatorFun eqs.outcomeFun hT P ∧
      (∃ ω₀ ω₁, T ω₀ = false ∧ T ω₁ = true) ∧
      NoTreatmentMediatorInteraction eqs.outcomeFun eqs.β P ∧
      ConsistencyAndSUTVA
        (fun a (_ : Bool) p ↦ eqs.mediatorFun (a p) p)
        (fun a (_ : Bool) m p ↦ eqs.outcomeFun (a p) m p)
        eqs.mediatorFun eqs.outcomeFun eqs.mediatorFun Y_obs ∧
      eqs.HasZeroMeanErrors P ∧
      ProbabilityTheory.avgNaturalDirectEffect eqs.outcomeFun eqs.mediatorFun false P = 3 ∧
      ProbabilityTheory.avgNaturalIndirectEffect eqs.outcomeFun eqs.mediatorFun true P = 5 / 4 ∧
      ProbabilityTheory.avgTreatmentEffect Y_obs P = 17 / 4 := by
  let α₀ : Fin 4 → ℝ := ![1 / 2, 3 / 4, 1 / 4, 1]
  let α : Fin 4 → ℝ := ![1 / 4, -1 / 8, 1 / 8, 1 / 2]
  let β : Fin 4 → ℝ := ![4, 4, -2, 2]
  let εM : Bool × Bool × Bool → Fin 4 → ℝ := fun p ↦
    if p.2.1 then ![1 / 8, -1 / 16, 1 / 16, 1 / 4] else ![-1 / 8, 1 / 16, -1 / 16, -1 / 4]
  let εY : Bool × Bool × Bool → ℝ := fun p ↦ if p.2.2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let eqs : LinearCausalEquations (Bool × Bool × Bool) 4 := ⟨α₀, α, 1 / 2, 3, β, εM, εY⟩
  let T : Bool × Bool × Bool → Bool := Prod.fst
  let Y_obs : Bool → Bool × Bool × Bool → ℝ := fun t p ↦ eqs.outcomeFun t (eqs.mediatorFun t p) p
  let postHocMed : Bool → Bool → Fin 4 → ℝ := fun t b k ↦
    α₀ k + (if t then α k else 0) +
      (if b then ![1 / 8, -1 / 16, 1 / 16, 1 / 4] else ![-1 / 8, 1 / 16, -1 / 16, -1 / 4]) k
  let outcomeFn : Bool → (Fin 4 → ℝ) → Bool → ℝ := fun t m b ↦
    1 / 2 + (if t then 3 else 0) + (∑ k : Fin 4, β k * m k) +
      (if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
  have hIndT : IndepFun T (fun p : Bool × Bool × Bool ↦ (p.2.1, p.2.2))
      uniformBoolTripleMeasure :=
    indepFun_fst_snd_prod_measure uniformBoolMeasure uniformBoolProdMeasure
  have hIndXε : IndepFun (fun p : Bool × Bool × Bool ↦ p.2.1)
      (fun p : Bool × Bool × Bool ↦ p.2.2) uniformBoolTripleMeasure :=
    indepFun_snd_comp_prod_measure uniformBoolMeasure uniformBoolProdMeasure
      measurable_fst measurable_snd indepFun_fst_snd_uniformBoolProd
  have hSI : SequentialIgnorability T eqs.mediatorFun eqs.outcomeFun measurable_fst
      uniformBoolTripleMeasure :=
    pairedSimulation_sequentialIgnorability (postHocMediator := postHocMed)
      (outcomeEval := outcomeFn) measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)
      (fun _ ↦ Measurable.of_discrete) (fun _ _ ↦ Measurable.of_discrete)
      hIndT hIndXε
  have hErr : eqs.HasZeroMeanErrors uniformBoolTripleMeasure := by
    refine ⟨fun _ ↦ Integrable.of_finite, Integrable.of_finite, fun k ↦ ?_, ?_⟩
    · have hrew : (fun p : Bool × Bool × Bool ↦ eqs.εM p k) =
          fun p : Bool × Bool × Bool ↦
            (if p.2.1 then ![1 / 8, -1 / 16, 1 / 16, 1 / 4]
              else ![-1 / 8, 1 / 16, -1 / 16, -1 / 4]) k := rfl
      rw [hrew, uniformBoolTripleMeasure, integral_snd_prod_finite uniformBoolMeasure
        uniformBoolProdMeasure (fun q : Bool × Bool ↦
          (if q.1 then ![1 / 8, -1 / 16, 1 / 16, 1 / 4]
            else ![-1 / 8, 1 / 16, -1 / 16, -1 / 4]) k),
        integral_uniformBoolProdMeasure]
      fin_cases k <;> (simp; norm_num)
    · have hrew : eqs.εY =
          fun p : Bool × Bool × Bool ↦ if p.2.2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := rfl
      rw [hrew, uniformBoolTripleMeasure, integral_snd_prod_finite uniformBoolMeasure
        uniformBoolProdMeasure (fun q : Bool × Bool ↦ if q.2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)),
        integral_uniformBoolProdMeasure]
      simp
  have hNoInt := linearCausalEquations_noInteraction eqs uniformBoolTripleMeasure hErr
  have hSUTVA : ConsistencyAndSUTVA
      (fun a (_ : Bool) p ↦ eqs.mediatorFun (a p) p)
      (fun a (_ : Bool) m p ↦ eqs.outcomeFun (a p) m p)
      eqs.mediatorFun eqs.outcomeFun eqs.mediatorFun Y_obs :=
    pairedSimulation_consistencyAndSUTVA id
      (fun t p k ↦ α₀ k + (if t then α k else 0) + εM p k)
      (fun t m p ↦ 1 / 2 + (if t then 3 else 0) + (∑ k : Fin 4, β k * m k) + εY p)
  obtain ⟨hNDE, hNIE, _, hATE, _⟩ :=
    counterfactual_causal_decomposition eqs uniformBoolTripleMeasure hErr Y_obs (fun _ _ ↦ rfl)
  have hsum : (∑ k : Fin 4, eqs.α k * eqs.β k) = 5 / 4 := by
    rw [Fin.sum_univ_four]
    simp [eqs, α, β]
    norm_num
  refine ⟨uniformBoolTripleMeasure, inferInstance, T, measurable_fst,
    eqs, Y_obs, hSI, ⟨(false, false, false), (true, false, false), rfl, rfl⟩,
    hNoInt, hSUTVA, hErr, hNDE false, ?_, ?_⟩
  · rw [hNIE true, hsum]
  · rw [hATE, hsum]; norm_num

private def boolCoordSign (k : Fin 2) (q : Bool × Bool) : ℝ :=
  if (if k = 0 then q.1 else q.2) then (1 : ℝ) else -(1 : ℝ)

private theorem integral_boolCoordSign (k : Fin 2) :
    ∫ q, boolCoordSign k q ∂uniformBoolProdMeasure = 0 := by
  fin_cases k <;> rw [integral_uniformBoolProdMeasure] <;> simp [boolCoordSign]

private theorem integral_boolCoordSign_mul (j k : Fin 2) :
    ∫ q, boolCoordSign j q * boolCoordSign k q ∂uniformBoolProdMeasure =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) j k := by
  fin_cases j <;> fin_cases k <;> rw [integral_uniformBoolProdMeasure] <;>
    simp [boolCoordSign] <;> norm_num

private theorem integral_boolCoordSign_sum :
    ∫ q, (boolCoordSign 0 q + boolCoordSign 1 q) ∂uniformBoolProdMeasure = 0 := by
  rw [integral_uniformBoolProdMeasure]
  simp [boolCoordSign]

private theorem integral_boolCoordSign_sum_sq :
    ∫ q, (boolCoordSign 0 q + boolCoordSign 1 q) *
      (boolCoordSign 0 q + boolCoordSign 1 q) ∂uniformBoolProdMeasure = 2 := by
  rw [integral_uniformBoolProdMeasure]
  simp [boolCoordSign]
  norm_num

private theorem integral_boolCoordSign_mul_sum (k : Fin 2) :
    ∫ q, boolCoordSign k q * (boolCoordSign 0 q + boolCoordSign 1 q) ∂uniformBoolProdMeasure =
      1 := by
  fin_cases k <;> rw [integral_uniformBoolProdMeasure] <;> simp [boolCoordSign] <;> norm_num

/-- **Multi-sample error-structure and within-sample correlation witness:** exhibits two distinct
samples `s ∈ Bool` on `(Bool × Bool) × (Bool × Bool)` with $K = 2$ mediators satisfying
`HasErrorStructure` with positive definite $\bm{\Sigma}_M = 1 \succ 0$ and $\sigma_Y^2 = 2 > 0$,
zero cross-sample covariance across $s \ne s'$, and strictly positive within-sample
mediator-outcome covariance $\mathbb{E}[\epsilon_{s,k}^{(M)} \epsilon_s^{(Y)}] = 1 \ne 0$. -/
theorem exists_multiSample_hasErrorStructure :
    ∃ (P : Measure ((Bool × Bool) × (Bool × Bool))) (_ : IsProbabilityMeasure P)
      (eqs : Bool → LinearCausalEquations ((Bool × Bool) × (Bool × Bool)) 2)
      (covM : Matrix (Fin 2) (Fin 2) ℝ) (σY_sq : ℝ),
      HasErrorStructure eqs covM σY_sq P ∧
      (∀ (s : Bool) (k : Fin 2), ∫ p, (eqs s).εM p k * (eqs s).εY p ∂P = 1) := by
  let r : Bool → Fin 2 → (Bool × Bool) × (Bool × Bool) → ℝ := fun s k p ↦
    if (if k = 0 then (if s then p.2.1 else p.1.1) else (if s then p.2.2 else p.1.2))
    then (1 : ℝ) else -(1 : ℝ)
  let eqs : Bool → LinearCausalEquations ((Bool × Bool) × (Bool × Bool)) 2 := fun s ↦
    ⟨![1 / 2, 1 / 2], ![1, 1], 0, 2, ![3, 3], fun p ↦ ![r s 0 p, r s 1 p],
      fun p ↦ r s 0 p + r s 1 p⟩
  have hr_false : ∀ (p : (Bool × Bool) × (Bool × Bool)) (k : Fin 2),
      (eqs false).εM p k = boolCoordSign k p.1 := by
    intro p k; fin_cases k <;> rfl
  have hr_true : ∀ (p : (Bool × Bool) × (Bool × Bool)) (k : Fin 2),
      (eqs true).εM p k = boolCoordSign k p.2 := by
    intro p k; fin_cases k <;> rfl
  have hy_false : ∀ p : (Bool × Bool) × (Bool × Bool),
      (eqs false).εY p = boolCoordSign 0 p.1 + boolCoordSign 1 p.1 := fun _ ↦ rfl
  have hy_true : ∀ p : (Bool × Bool) × (Bool × Bool),
      (eqs true).εY p = boolCoordSign 0 p.2 + boolCoordSign 1 p.2 := fun _ ↦ rfl
  refine ⟨uniformBoolProdMeasure.prod uniformBoolProdMeasure, inferInstance, eqs, 1, 2, ?_, ?_⟩
  · refine ⟨fun s ↦ ⟨fun _ ↦ Integrable.of_finite, Integrable.of_finite, fun k ↦ ?_, ?_⟩,
      fun _ _ _ _ ↦ Integrable.of_finite, fun _ _ ↦ Integrable.of_finite,
      fun s s' j k ↦ ?_, fun s s' ↦ ?_, Matrix.PosDef.one, by norm_num⟩
    · cases s
      · simp only [hr_false]
        exact (integral_fst_prod_finite _ _ _).trans (integral_boolCoordSign k)
      · simp only [hr_true]
        exact (integral_snd_prod_finite _ _ _).trans (integral_boolCoordSign k)
    · cases s
      · simp only [hy_false]
        exact (integral_fst_prod_finite _ _ _).trans integral_boolCoordSign_sum
      · simp only [hy_true]
        exact (integral_snd_prod_finite _ _ _).trans integral_boolCoordSign_sum
    · cases s <;> cases s'
      · simp only [hr_false, ↓reduceIte]
        exact (integral_fst_prod_finite _ _ _).trans (integral_boolCoordSign_mul j k)
      · simp only [hr_false, hr_true, Bool.false_eq_true, ↓reduceIte]
        rw [integral_prod_mul_finite, integral_boolCoordSign, integral_boolCoordSign, mul_zero]
      · simp only [hr_true, hr_false, Bool.true_eq_false, ↓reduceIte]
        have hcomm : (fun p : (Bool × Bool) × (Bool × Bool) ↦
            boolCoordSign j p.2 * boolCoordSign k p.1) =
            fun p ↦ boolCoordSign k p.1 * boolCoordSign j p.2 := by
          ext p; exact mul_comm _ _
        rw [hcomm, integral_prod_mul_finite, integral_boolCoordSign, integral_boolCoordSign,
          mul_zero]
      · simp only [hr_true, ↓reduceIte]
        exact (integral_snd_prod_finite _ _ _).trans (integral_boolCoordSign_mul j k)
    · cases s <;> cases s'
      · simp only [hy_false, ↓reduceIte]
        exact (integral_fst_prod_finite _ _ _).trans integral_boolCoordSign_sum_sq
      · simp only [hy_false, hy_true, Bool.false_eq_true, ↓reduceIte]
        rw [integral_prod_mul_finite uniformBoolProdMeasure uniformBoolProdMeasure
          (fun q ↦ boolCoordSign 0 q + boolCoordSign 1 q)
          (fun q ↦ boolCoordSign 0 q + boolCoordSign 1 q),
          integral_boolCoordSign_sum, mul_zero]
      · simp only [hy_true, hy_false, Bool.true_eq_false, ↓reduceIte]
        have hcomm : (fun p : (Bool × Bool) × (Bool × Bool) ↦
            (boolCoordSign 0 p.2 + boolCoordSign 1 p.2) *
              (boolCoordSign 0 p.1 + boolCoordSign 1 p.1)) =
            fun p ↦ (boolCoordSign 0 p.1 + boolCoordSign 1 p.1) *
              (boolCoordSign 0 p.2 + boolCoordSign 1 p.2) := by
          ext p; exact mul_comm _ _
        rw [hcomm, integral_prod_mul_finite uniformBoolProdMeasure uniformBoolProdMeasure
          (fun q ↦ boolCoordSign 0 q + boolCoordSign 1 q)
          (fun q ↦ boolCoordSign 0 q + boolCoordSign 1 q),
          integral_boolCoordSign_sum, mul_zero]
      · simp only [hy_true, ↓reduceIte]
        exact (integral_snd_prod_finite _ _ _).trans integral_boolCoordSign_sum_sq
  · intro s k
    cases s
    · simp only [hr_false, hy_false]
      exact (integral_fst_prod_finite _ _ _).trans (integral_boolCoordSign_mul_sum k)
    · simp only [hr_true, hy_true]
      exact (integral_snd_prod_finite _ _ _).trans (integral_boolCoordSign_mul_sum k)

end ConcreteWitnesses

end Papers.arxiv_2603_16321

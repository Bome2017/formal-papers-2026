module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_04123.MomentRegularity
public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Compact

/-!
# Bilevel Cutting Set (BiCS) Framework, Cut Ordering, and Master Problem Reformulations

Lean 4 formalization of Sections 3.3.1–3.3.3 and 3.4.1 (`\label{BiCSalgorithm}`,
`\label{convergence-BiCS}`, `\label{rem:exact-BiCS}`, `\label{cor:discrete-X}`,
`\label{prop:multi-vs-single}`, `\label{prop:BiCS-vs-fixed}`, `\label{ex:strict-fixed-cut}`,
`\label{BiCS Master Problem}`) and Appendices A.4–A.5 (`\label{appendix:master}`,
`\label{appendix:scenario_reduction}`) of Yiqi Tian and Bo Zeng, *A Primal Perspective on
Distributionally Robust Optimization: An Investigation on Modeling and Solution Strategies*,
`arXiv:2608.04123`.

## Main declarations

In namespace `Papers.«arxiv-2608.04123»`:
- Restricted ambiguity sets, master problem, and $\epsilon$-optimality:
  `restrictedAmbiguitySet`, `restrictedAmbiguitySet_momentAmbiguitySet_eq_image`, `worstCaseExp`,
  `restrictedWorstCase`, `mpDroFeasible`, `droFeasible_subset_mpDroFeasible`,
  `dro_infeasible_of_mpDro_infeasible`, `IsEpsFeasible`, `IsEpsOptimal`.
- BiCS algorithm and convergence theory:
  `IsBiCSRun`, `BiCSTerminatesAt`, `bics_eps_optimal_of_terminates`,
  `bics_exact_optimal_of_terminates`, `bics_finite_termination`, `convergence_BiCS`,
  `cor_discrete_X`.
- Cutting-set comparison and distribution-cut hierarchy:
  `prop_multi_vs_single`, `fixedCutVal`, `blockwiseCutVal`, `pooledCutVal`,
  `fixedCutFeasible`, `blockwiseCutFeasible`, `pooledCutFeasible`, `singleRowDroFeasible`,
  `prop_BiCS_vs_fixed`, `ex_strict_fixed_cut`.
- Master problem LP/KKT reformulations and scenario reduction:
  `restrictedWorstCase_eq_simplexLPOptVal`, `restrictedWorstCase_eq_simplexLPDualOptVal`,
  `master_inner_dual_reform_iff`, `IsMasterInnerKKT`, `master_inner_kkt_iff`,
  `master_inner_kkt_reform_iff`, `IsScenarioReductionFeasible`, `retainedScenarioFinset`,
  `scenarioReduction_preserves_value_and_feasibility`.
- Non-vacuity witness: `exists_isBiCSRun_convergence_witness`.

## Source correspondence

- `\label{MasterProblem}`, `\label{inner_max_constraint}`, `\label{SubProblem}`:
  `restrictedAmbiguitySet`, `worstCaseExp`, `restrictedWorstCase`, `mpDroFeasible`,
  `droFeasible_subset_mpDroFeasible`, `dro_infeasible_of_mpDro_infeasible`,
  `IsEpsFeasible`, `IsEpsOptimal`.
- `\label{BiCSalgorithm}`, `\label{convergence-BiCS}`:
  `IsBiCSRun`, `BiCSTerminatesAt`, `bics_eps_optimal_of_terminates`, `bics_finite_termination`,
  `convergence_BiCS`.
- `\label{rem:exact-BiCS}`: `bics_exact_optimal_of_terminates`.
- `\label{cor:discrete-X}`: `cor_discrete_X`.
- `\label{prop:multi-vs-single}`: `prop_multi_vs_single`.
- `\label{prop:BiCS-vs-fixed}`: `fixedCutVal`, `blockwiseCutVal`, `pooledCutVal`,
  `prop_BiCS_vs_fixed`.
- `\label{ex:strict-fixed-cut}`: `ex_strict_fixed_cut`.
- `\label{BiCS Master Problem}`, `\label{appendix:master}`, `\label{primal-discrete}`,
  `\label{dual-discrete}`, `\label{complementary-slackness}`:
  `restrictedWorstCase_eq_simplexLPOptVal`, `restrictedWorstCase_eq_simplexLPDualOptVal`,
  `master_inner_dual_reform_iff`, `IsMasterInnerKKT`, `master_inner_kkt_iff`,
  `master_inner_kkt_reform_iff`.
- `\label{appendix:scenario_reduction}`: `IsScenarioReductionFeasible`,
  `retainedScenarioFinset`, `scenarioReduction_preserves_value_and_feasibility`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2608_04123

/-! ### 1. Restricted Ambiguity Sets, Master Problem, and ε-Optimality -/

section RestrictedAmbiguity

variable {X Ξ : Type*} [MeasurableSpace Ξ]

/-- Restricted ambiguity set `𝒫(Ahat) = {μ ∈ P | μ (Ahatᶜ) = 0}` supported on a finite scenario
pool `Ahat` (`\label{MasterProblem}`). -/
def restrictedAmbiguitySet (P : Set (Measure Ξ)) (Ahat : Finset Ξ) : Set (Measure Ξ) :=
  {μ ∈ P | μ (Ahat : Set Ξ)ᶜ = 0}

lemma restrictedAmbiguitySet_def (P : Set (Measure Ξ)) (Ahat : Finset Ξ) :
    restrictedAmbiguitySet P Ahat = {μ ∈ P | μ (Ahat : Set Ξ)ᶜ = 0} := rfl

@[simp, grind =] lemma mem_restrictedAmbiguitySet_iff {P : Set (Measure Ξ)} {Ahat : Finset Ξ}
    {μ : Measure Ξ} :
    μ ∈ restrictedAmbiguitySet P Ahat ↔ μ ∈ P ∧ μ (Ahat : Set Ξ)ᶜ = 0 := .rfl

/-- Every restricted ambiguity set is contained in the ambient ambiguity set. -/
theorem restrictedAmbiguitySet_subset (P : Set (Measure Ξ)) (Ahat : Finset Ξ) :
    restrictedAmbiguitySet P Ahat ⊆ P := fun _ hμ ↦ hμ.1

/-- Enlarging the finite scenario pool enlarges the restricted ambiguity set. -/
theorem restrictedAmbiguitySet_mono {P : Set (Measure Ξ)} {A₁ A₂ : Finset Ξ} (h : A₁ ⊆ A₂) :
    restrictedAmbiguitySet P A₁ ⊆ restrictedAmbiguitySet P A₂ :=
  fun _ ⟨hP, hsupp⟩ ↦
    ⟨hP, measure_mono_null (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h)) hsupp⟩

/-- Finite-weight characterization of a moment ambiguity set restricted to a finite scenario pool
`Ahat ⊆ 𝒜` enumerated injectively by `a : κ → Ξ`. -/
theorem restrictedAmbiguitySet_momentAmbiguitySet_eq_image {ι κ : Type*}
    [MeasurableSingletonClass Ξ] [Fintype κ] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {Ahat : Finset Ξ} (hA : (Ahat : Set Ξ) ⊆ 𝒜) {a : κ → Ξ} (hinj : Function.Injective a)
    (hrange : Set.range a = (Ahat : Set Ξ)) :
    restrictedAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) Ahat =
      MeasureTheory.finiteProbMeasure a ''
        {w : κ → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ t, ∑ k, w k * g t (a k) ≤ γ t} := by
  classical
  have ha_mem : ∀ k, a k ∈ Ahat := fun k ↦ by
    rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self k
  have himg : Finset.univ.image a = Ahat := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
  ext μ
  simp only [mem_restrictedAmbiguitySet_iff, Optimization.mem_momentAmbiguitySet_iff, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hprob, _, _, hle⟩, hsupp⟩
    have hae : ∀ᵐ ξ ∂μ, ξ ∈ Ahat := ae_iff.mpr hsupp
    have hμ_dirac : μ = ∑ ξ ∈ Ahat, μ {ξ} • Measure.dirac ξ := Measure.ae_mem_finset_iff.mp hae
    let w : κ → ℝ := fun k ↦ μ.real {a k}
    have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ measureReal_nonneg
    have hμ_eq : μ = MeasureTheory.finiteProbMeasure a w := by
      rw [MeasureTheory.finiteProbMeasure_def, hμ_dirac, ← himg,
        Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ofReal_measureReal]
    have hw_sum : ∑ k, w k = 1 := by
      have huniv : μ Set.univ = 1 := hprob.measure_univ
      rw [hμ_eq, MeasureTheory.finiteProbMeasure_apply a w MeasurableSet.univ] at huniv
      simp only [Set.indicator_univ, Pi.one_apply, mul_one] at huniv
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nn k), ← ENNReal.ofReal_one] at huniv
      exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun k _ ↦ hw_nn k) zero_le_one).mp
        huniv
    refine ⟨w, ⟨⟨hw_nn, hw_sum⟩, fun t ↦ ?_⟩, hμ_eq.symm⟩
    have ht := hle t
    rw [hμ_eq, MeasureTheory.integral_finiteProbMeasure a hw_nn (g t)] at ht
    simpa [smul_eq_mul] using ht
  · rintro ⟨w, ⟨hw, hmom⟩, rfl⟩
    have hprob : IsProbabilityMeasure (MeasureTheory.finiteProbMeasure a w) :=
      MeasureTheory.isProbabilityMeasure_finiteProbMeasure a hw
    have hsupp_Ahat : MeasureTheory.finiteProbMeasure a w (Ahat : Set Ξ)ᶜ = 0 := by
      rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (ha_mem k)), mul_zero]
    refine ⟨⟨hprob, measure_mono_null (Set.compl_subset_compl.mpr hA) hsupp_Ahat,
      fun t ↦ MeasureTheory.integrable_finiteProbMeasure a w (g t), fun t ↦ ?_⟩, hsupp_Ahat⟩
    rw [MeasureTheory.integral_finiteProbMeasure a hw.nonneg (g t)]
    simpa [smul_eq_mul] using hmom t

/-- Worst-case expected value `Ω*(x) = sup_{μ ∈ P} ∫ f(a, x) dμ` (`\label{SubProblem}`). -/
noncomputable def worstCaseExp (P : Set (Measure Ξ)) (f : Ξ → X → ℝ) (x : X) : ℝ :=
  sSup ((fun μ ↦ ∫ a, f a x ∂μ) '' P)

lemma worstCaseExp_def (P : Set (Measure Ξ)) (f : Ξ → X → ℝ) (x : X) :
    worstCaseExp P f x = sSup ((fun μ ↦ ∫ a, f a x ∂μ) '' P) := rfl

/-- Pointwise expectation is bounded above by `worstCaseExp` whenever the image is bounded
above. -/
theorem integral_le_worstCaseExp {P : Set (Measure Ξ)} {f : Ξ → X → ℝ} {x : X}
    (hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' P)) {μ : Measure Ξ} (hμ : μ ∈ P) :
    ∫ a, f a x ∂μ ≤ worstCaseExp P f x := le_csSup hbdd ⟨μ, hμ, rfl⟩

/-- Expectations over a restricted ambiguity set of probability measures are automatically bounded
above by the sum of absolute values on the finite support `Ahat`. -/
theorem bddAbove_image_integral_restrictedAmbiguitySet {P : Set (Measure Ξ)}
    (hprob : ∀ μ ∈ P, IsProbabilityMeasure μ) (f : Ξ → X → ℝ) (x : X) (Ahat : Finset Ξ) :
    BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' restrictedAmbiguitySet P Ahat) := by
  refine ⟨∑ a ∈ Ahat, |f a x|, ?_⟩
  rintro _ ⟨μ, ⟨hμP, hsupp⟩, rfl⟩
  dsimp only
  have hM_nn : 0 ≤ ∑ a ∈ Ahat, |f a x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hint : Integrable (fun a ↦ f a x) μ
  · have hμ_prob := hprob μ hμP
    have hle : ∫ a, f a x ∂μ ≤ ∫ _ : Ξ, (∑ b ∈ Ahat, |f b x|) ∂μ :=
      integral_mono_ae hint (integrable_const _) ((ae_iff.mpr hsupp).mono fun a ha ↦
        (le_abs_self (f a x)).trans (Finset.single_le_sum (fun b _ ↦ abs_nonneg (f b x)) ha))
    simpa [integral_const, probReal_univ] using hle
  · rw [integral_undef hint]; exact hM_nn

/-- Restricted worst-case expected value `φ(x, Ahat) = sup_{μ ∈ P(Ahat)} ∫ f(a, x) dμ`
(`\label{inner_max_constraint}`). -/
noncomputable def restrictedWorstCase (P : Set (Measure Ξ)) (f : Ξ → X → ℝ) (x : X)
    (Ahat : Finset Ξ) : ℝ := worstCaseExp (restrictedAmbiguitySet P Ahat) f x

lemma restrictedWorstCase_def (P : Set (Measure Ξ)) (f : Ξ → X → ℝ) (x : X) (Ahat : Finset Ξ) :
    restrictedWorstCase P f x Ahat = worstCaseExp (restrictedAmbiguitySet P Ahat) f x := rfl

/-- The restricted worst-case expectation does not exceed the full worst-case expectation. -/
theorem restrictedWorstCase_le_worstCaseExp {P : Set (Measure Ξ)} {f : Ξ → X → ℝ} {x : X}
    {Ahat : Finset Ξ} (hne : (restrictedAmbiguitySet P Ahat).Nonempty)
    (hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' P)) :
    restrictedWorstCase P f x Ahat ≤ worstCaseExp P f x :=
  csSup_le_csSup hbdd (hne.image _) (Set.image_mono (restrictedAmbiguitySet_subset P Ahat))

/-- Enlarging the finite scenario pool increases the restricted worst-case expectation. -/
theorem restrictedWorstCase_mono {P : Set (Measure Ξ)} {f : Ξ → X → ℝ} {x : X} {A₁ A₂ : Finset Ξ}
    (h : A₁ ⊆ A₂) (hne : (restrictedAmbiguitySet P A₁).Nonempty)
    (hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' restrictedAmbiguitySet P A₂)) :
    restrictedWorstCase P f x A₁ ≤ restrictedWorstCase P f x A₂ :=
  csSup_le_csSup hbdd (hne.image _) (Set.image_mono (restrictedAmbiguitySet_mono h))

end RestrictedAmbiguity

section MasterAndEps

variable {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ]

/-- Feasible set of the BiCS master problem MP-DRO (`\label{MasterProblem}`,
`\label{inner_max_constraint}`). -/
def mpDroFeasible (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (Ahat : 𝔪 → Finset Ξ)
    (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) : Set X :=
  droFeasible 𝒳 (fun m ↦ restrictedAmbiguitySet (P m) (Ahat m)) f b

lemma mpDroFeasible_def (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (Ahat : 𝔪 → Finset Ξ)
    (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    mpDroFeasible 𝒳 P Ahat f b =
      droFeasible 𝒳 (fun m ↦ restrictedAmbiguitySet (P m) (Ahat m)) f b := rfl

@[simp, grind =] lemma mem_mpDroFeasible_iff {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {Ahat : 𝔪 → Finset Ξ} {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ mpDroFeasible 𝒳 P Ahat f b ↔ x ∈ 𝒳 ∧
      ∀ m, ∀ μ ∈ restrictedAmbiguitySet (P m) (Ahat m),
        Integrable (fun a ↦ f m a x) μ ∧ ∫ a, f m a x ∂μ ≤ b m := .rfl

/-- Supremum characterization of `mpDroFeasible` when every restricted ambiguity set is
nonempty (`\label{inner_max_constraint}`). -/
theorem mem_mpDroFeasible_iff_restrictedWorstCase_le {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {Ahat : 𝔪 → Finset Ξ} (hP : ∀ m, (restrictedAmbiguitySet (P m) (Ahat m)).Nonempty)
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ mpDroFeasible 𝒳 P Ahat f b ↔ x ∈ 𝒳 ∧
      ∀ m, (∀ μ ∈ restrictedAmbiguitySet (P m) (Ahat m), Integrable (fun a ↦ f m a x) μ) ∧
        BddAbove ((fun μ ↦ ∫ a, f m a x ∂μ) '' restrictedAmbiguitySet (P m) (Ahat m)) ∧
        restrictedWorstCase (P m) (f m) x (Ahat m) ≤ b m :=
  mem_droFeasible_iff_bddAbove_and_sSup_le hP

/-- MP-DRO is a relaxation of the full DRO problem (`\label{MasterProblem}`). -/
theorem droFeasible_subset_mpDroFeasible (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ))
    (Ahat : 𝔪 → Finset Ξ) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    droFeasible 𝒳 P f b ⊆ mpDroFeasible 𝒳 P Ahat f b :=
  fun _ ⟨hx, h⟩ ↦ ⟨hx, fun m μ hμ ↦ h m μ (restrictedAmbiguitySet_subset _ _ hμ)⟩

/-- Expanding the scenario pools tightens the MP-DRO feasible set. -/
theorem mpDroFeasible_anti (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) {A₁ A₂ : 𝔪 → Finset Ξ}
    (h : ∀ m, A₁ m ⊆ A₂ m) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    mpDroFeasible 𝒳 P A₂ f b ⊆ mpDroFeasible 𝒳 P A₁ f b :=
  fun _ ⟨hx, hfeas⟩ ↦ ⟨hx, fun m μ hμ ↦ hfeas m μ (restrictedAmbiguitySet_mono (h m) hμ)⟩

/-- Infeasibility detection: if MP-DRO is infeasible, then the full DRO problem is infeasible. -/
theorem dro_infeasible_of_mpDro_infeasible {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {Ahat : 𝔪 → Finset Ξ} {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ}
    (h : mpDroFeasible 𝒳 P Ahat f b = ∅) : droFeasible 𝒳 P f b = ∅ :=
  Set.eq_empty_of_subset (droFeasible_subset_mpDroFeasible 𝒳 P Ahat f b) h

/-- A decision `x ∈ 𝒳` is `ε`-feasible for the DRO problem if every `μ ∈ P m` integrates
`f m · x`, the image of expectations is bounded above, and `Ω*_m(x) ≤ b m + ε`. -/
def IsEpsFeasible (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ)
    (ε : ℝ) (x : X) : Prop :=
  x ∈ 𝒳 ∧ ∀ m, (∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ) ∧
    BddAbove ((fun μ ↦ ∫ a, f m a x ∂μ) '' P m) ∧ worstCaseExp (P m) (f m) x ≤ b m + ε

lemma isEpsFeasible_def (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ)
    (ε : ℝ) (x : X) :
    IsEpsFeasible 𝒳 P f b ε x =
      (x ∈ 𝒳 ∧ ∀ m, (∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ) ∧
        BddAbove ((fun μ ↦ ∫ a, f m a x ∂μ) '' P m) ∧ worstCaseExp (P m) (f m) x ≤ b m + ε) := rfl

@[simp, grind =] lemma isEpsFeasible_iff {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {ε : ℝ} {x : X} :
    IsEpsFeasible 𝒳 P f b ε x ↔
      x ∈ 𝒳 ∧ ∀ m, (∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ) ∧
        BddAbove ((fun μ ↦ ∫ a, f m a x ∂μ) '' P m) ∧ worstCaseExp (P m) (f m) x ≤ b m + ε := .rfl

/-- At tolerance `ε = 0` with nonempty ambiguity sets, `0`-feasibility coincides with DRO
feasibility. -/
theorem isEpsFeasible_zero_iff_mem_droFeasible {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    (hP : ∀ m, (P m).Nonempty) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    IsEpsFeasible 𝒳 P f b 0 x ↔ x ∈ droFeasible 𝒳 P f b := by
  rw [isEpsFeasible_iff, mem_droFeasible_iff_bddAbove_and_sSup_le hP]
  simp only [add_zero, worstCaseExp_def]

/-- A decision `x` is `ε`-optimal for the DRO problem with objective `obj` if it is `ε`-feasible
and its objective value does not exceed that of any DRO-feasible solution. -/
def IsEpsOptimal (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ)
    (obj : X → ℝ) (ε : ℝ) (x : X) : Prop :=
  IsEpsFeasible 𝒳 P f b ε x ∧ ∀ y ∈ droFeasible 𝒳 P f b, obj x ≤ obj y

lemma isEpsOptimal_def (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ)
    (obj : X → ℝ) (ε : ℝ) (x : X) :
    IsEpsOptimal 𝒳 P f b obj ε x =
      (IsEpsFeasible 𝒳 P f b ε x ∧ ∀ y ∈ droFeasible 𝒳 P f b, obj x ≤ obj y) := rfl

@[simp, grind =] lemma isEpsOptimal_iff {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ} {ε : ℝ} {x : X} :
    IsEpsOptimal 𝒳 P f b obj ε x ↔
      IsEpsFeasible 𝒳 P f b ε x ∧ ∀ y ∈ droFeasible 𝒳 P f b, obj x ≤ obj y := .rfl

/-- At tolerance `ε = 0` with nonempty ambiguity sets, `0`-optimality is exact DRO optimality. -/
theorem isEpsOptimal_zero_iff {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)} (hP : ∀ m, (P m).Nonempty)
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ} {x : X} :
    IsEpsOptimal 𝒳 P f b obj 0 x ↔
      x ∈ droFeasible 𝒳 P f b ∧ IsMinOn obj (droFeasible 𝒳 P f b) x := by
  rw [isEpsOptimal_iff, isEpsFeasible_zero_iff_mem_droFeasible hP]; rfl

end MasterAndEps

/-! ### 2. BiCS Algorithm, Convergence, Exact Variant, and Discrete Decisions -/

section BiCSConvergence

variable {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ]

/-- Execution trace predicate for the Bilevel Cutting Set (BiCS) algorithm
(`\label{BiCSalgorithm}`): scenario pools `A k m ⊆ 𝒜 m`, master-problem optima `x k`, finite-support
`(ε / 2)`-oracle probability distributions `Pstar k m ∈ P m` supported on `tildeA k m ⊆ 𝒜 m`, and
monotone pool enrichment whenever a row exceeds `b m + ε / 2`. -/
def IsBiCSRun (𝒳 : Set X) (𝒜 : 𝔪 → Set Ξ) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ)
    (b : 𝔪 → ℝ) (obj : X → ℝ) (ε : ℝ) (A : ℕ → 𝔪 → Finset Ξ) (x : ℕ → X)
    (Pstar : ℕ → 𝔪 → Measure Ξ) (tildeA : ℕ → 𝔪 → Finset Ξ) : Prop :=
  (∀ k m, (A k m : Set Ξ) ⊆ 𝒜 m) ∧
    (∀ k, x k ∈ mpDroFeasible 𝒳 P (A k) f b ∧ IsMinOn obj (mpDroFeasible 𝒳 P (A k) f b) (x k)) ∧
    (∀ k m, IsProbabilityMeasure (Pstar k m) ∧ Pstar k m ∈ P m ∧
      (tildeA k m : Set Ξ) ⊆ 𝒜 m ∧ (Pstar k m) (tildeA k m : Set Ξ)ᶜ = 0) ∧
    (∀ k m, (∀ μ ∈ P m, Integrable (fun a ↦ f m a (x k)) μ) ∧
      BddAbove ((fun μ ↦ ∫ a, f m a (x k) ∂μ) '' P m)) ∧
    (∀ k m, worstCaseExp (P m) (f m) (x k) - ε / 2 ≤ ∫ a, f m a (x k) ∂(Pstar k m) ∧
      ∫ a, f m a (x k) ∂(Pstar k m) ≤ worstCaseExp (P m) (f m) (x k)) ∧
    (∀ k m, A k m ⊆ A (k + 1) m ∧
      (b m + ε / 2 < ∫ a, f m a (x k) ∂(Pstar k m) → tildeA k m ⊆ A (k + 1) m))

lemma isBiCSRun_def (𝒳 : Set X) (𝒜 : 𝔪 → Set Ξ) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → X → ℝ)
    (b : 𝔪 → ℝ) (obj : X → ℝ) (ε : ℝ) (A : ℕ → 𝔪 → Finset Ξ) (x : ℕ → X)
    (Pstar : ℕ → 𝔪 → Measure Ξ) (tildeA : ℕ → 𝔪 → Finset Ξ) :
    IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA =
      ((∀ k m, (A k m : Set Ξ) ⊆ 𝒜 m) ∧
        (∀ k, x k ∈ mpDroFeasible 𝒳 P (A k) f b ∧
          IsMinOn obj (mpDroFeasible 𝒳 P (A k) f b) (x k)) ∧
        (∀ k m, IsProbabilityMeasure (Pstar k m) ∧ Pstar k m ∈ P m ∧
          (tildeA k m : Set Ξ) ⊆ 𝒜 m ∧ (Pstar k m) (tildeA k m : Set Ξ)ᶜ = 0) ∧
        (∀ k m, (∀ μ ∈ P m, Integrable (fun a ↦ f m a (x k)) μ) ∧
          BddAbove ((fun μ ↦ ∫ a, f m a (x k) ∂μ) '' P m)) ∧
        (∀ k m, worstCaseExp (P m) (f m) (x k) - ε / 2 ≤ ∫ a, f m a (x k) ∂(Pstar k m) ∧
          ∫ a, f m a (x k) ∂(Pstar k m) ≤ worstCaseExp (P m) (f m) (x k)) ∧
        (∀ k m, A k m ⊆ A (k + 1) m ∧
          (b m + ε / 2 < ∫ a, f m a (x k) ∂(Pstar k m) → tildeA k m ⊆ A (k + 1) m))) := rfl

@[simp, grind =] lemma isBiCSRun_iff {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ} {ε : ℝ} {A : ℕ → 𝔪 → Finset Ξ} {x : ℕ → X}
    {Pstar : ℕ → 𝔪 → Measure Ξ} {tildeA : ℕ → 𝔪 → Finset Ξ} :
    IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA ↔
      (∀ k m, (A k m : Set Ξ) ⊆ 𝒜 m) ∧
        (∀ k, x k ∈ mpDroFeasible 𝒳 P (A k) f b ∧
          IsMinOn obj (mpDroFeasible 𝒳 P (A k) f b) (x k)) ∧
        (∀ k m, IsProbabilityMeasure (Pstar k m) ∧ Pstar k m ∈ P m ∧
          (tildeA k m : Set Ξ) ⊆ 𝒜 m ∧ (Pstar k m) (tildeA k m : Set Ξ)ᶜ = 0) ∧
        (∀ k m, (∀ μ ∈ P m, Integrable (fun a ↦ f m a (x k)) μ) ∧
          BddAbove ((fun μ ↦ ∫ a, f m a (x k) ∂μ) '' P m)) ∧
        (∀ k m, worstCaseExp (P m) (f m) (x k) - ε / 2 ≤ ∫ a, f m a (x k) ∂(Pstar k m) ∧
          ∫ a, f m a (x k) ∂(Pstar k m) ≤ worstCaseExp (P m) (f m) (x k)) ∧
        (∀ k m, A k m ⊆ A (k + 1) m ∧
          (b m + ε / 2 < ∫ a, f m a (x k) ∂(Pstar k m) → tildeA k m ⊆ A (k + 1) m)) := .rfl

/-- Stopping criterion of the BiCS algorithm at iteration `k` (`\label{BiCSalgorithm}` Step 4):
every row's oracle value satisfies `∫ f_m(a, x_k) dP*_k ≤ b_m + ε / 2`. -/
def BiCSTerminatesAt (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) (ε : ℝ) (x : ℕ → X)
    (Pstar : ℕ → 𝔪 → Measure Ξ) (k : ℕ) : Prop :=
  ∀ m, ∫ a, f m a (x k) ∂(Pstar k m) ≤ b m + ε / 2

lemma bicsTerminatesAt_def (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) (ε : ℝ) (x : ℕ → X)
    (Pstar : ℕ → 𝔪 → Measure Ξ) (k : ℕ) :
    BiCSTerminatesAt f b ε x Pstar k = (∀ m, ∫ a, f m a (x k) ∂(Pstar k m) ≤ b m + ε / 2) := rfl

@[simp, grind =] lemma bicsTerminatesAt_iff {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {ε : ℝ} {x : ℕ → X}
    {Pstar : ℕ → 𝔪 → Measure Ξ} {k : ℕ} :
    BiCSTerminatesAt f b ε x Pstar k ↔ ∀ m, ∫ a, f m a (x k) ∂(Pstar k m) ≤ b m + ε / 2 := .rfl

omit [MeasurableSpace Ξ] in
private lemma pool_subset_of_le {A : ℕ → 𝔪 → Finset Ξ} (hmono : ∀ k m, A k m ⊆ A (k + 1) m)
    {k l : ℕ} (hkl : k ≤ l) (m : 𝔪) : A k m ⊆ A l m := by
  induction hkl with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (hmono _ m)

private lemma pstar_mem_later_restricted {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ} {ε : ℝ} {A : ℕ → 𝔪 → Finset Ξ} {x : ℕ → X}
    {Pstar : ℕ → 𝔪 → Measure Ξ} {tildeA : ℕ → 𝔪 → Finset Ξ}
    (hrun : IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA) {k l : ℕ} (hkl : k < l) {m : 𝔪}
    (hviol : b m + ε / 2 < ∫ a, f m a (x k) ∂(Pstar k m)) :
    Pstar k m ∈ restrictedAmbiguitySet (P m) (A l m) := by
  obtain ⟨_, _, hP, _, _, hupd⟩ := hrun
  have hsub : tildeA k m ⊆ A l m :=
    ((hupd k m).2 hviol).trans (pool_subset_of_le (fun t r ↦ (hupd t r).1) hkl m)
  exact ⟨(hP k m).2.1,
    measure_mono_null (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hsub)) (hP k m).2.2.2⟩

/-- Correctness upon termination of the BiCS algorithm (`\label{convergence-BiCS}`, Part (i)):
if the stopping criterion holds at iteration `k`, then `x k` is `ε`-optimal for the full DRO
problem. -/
theorem bics_eps_optimal_of_terminates {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ} {ε : ℝ} {A : ℕ → 𝔪 → Finset Ξ} {x : ℕ → X}
    {Pstar : ℕ → 𝔪 → Measure Ξ} {tildeA : ℕ → 𝔪 → Finset Ξ}
    (hrun : IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA) {k : ℕ}
    (hterm : BiCSTerminatesAt f b ε x Pstar k) : IsEpsOptimal 𝒳 P f b obj ε (x k) := by
  obtain ⟨_, hmp, _, hwell, horacle, _⟩ := hrun
  refine ⟨⟨(hmp k).1.1, fun m ↦ ⟨(hwell k m).1, (hwell k m).2, ?_⟩⟩, fun y hy ↦ ?_⟩
  · linarith [(horacle k m).1, hterm m]
  · exact (hmp k).2 (droFeasible_subset_mpDroFeasible 𝒳 P (A k) f b hy)

/-- Zero-tolerance exact convergence (`\label{rem:exact-BiCS}`): at `ε = 0` with an exact SP-DRO
oracle, termination at iteration `k` yields an exact optimal solution to the full DRO problem. -/
theorem bics_exact_optimal_of_terminates {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ} {A : ℕ → 𝔪 → Finset Ξ} {x : ℕ → X}
    {Pstar : ℕ → 𝔪 → Measure Ξ} {tildeA : ℕ → 𝔪 → Finset Ξ}
    (hrun : IsBiCSRun 𝒳 𝒜 P f b obj 0 A x Pstar tildeA) {k : ℕ}
    (hterm : BiCSTerminatesAt f b 0 x Pstar k) :
    x k ∈ droFeasible 𝒳 P f b ∧ IsMinOn obj (droFeasible 𝒳 P f b) (x k) := by
  have hP_ne : ∀ m, (P m).Nonempty := fun m ↦ ⟨Pstar k m, (hrun.2.2.1 k m).2.1⟩
  exact (isEpsOptimal_zero_iff hP_ne).mp (bics_eps_optimal_of_terminates hrun hterm)

/-- Finite termination of the BiCS algorithm (`\label{convergence-BiCS}`, Part (ii)): for `ε > 0`,
finitely many constraints, compact decision set `𝒳`, jointly continuous constraint functions `f m`,
and oracle supports uniformly contained in compact subsets `C m ⊆ 𝒜 m`, the algorithm terminates in
finitely many iterations. -/
theorem bics_finite_termination [MetricSpace X] [MetricSpace Ξ] [Finite 𝔪] {𝒳 : Set X}
    {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)} {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ}
    {ε : ℝ} {A : ℕ → 𝔪 → Finset Ξ} {x : ℕ → X} {Pstar : ℕ → 𝔪 → Measure Ξ}
    {tildeA : ℕ → 𝔪 → Finset Ξ} (hε : 0 < ε) (hrun : IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA)
    (hX : IsCompact 𝒳) (hf : ∀ m, ContinuousOn (fun p : Ξ × X ↦ f m p.1 p.2) (𝒜 m ×ˢ 𝒳))
    {C : 𝔪 → Set Ξ} (hC_comp : ∀ m, IsCompact (C m)) (hC_sub : ∀ m, C m ⊆ 𝒜 m)
    (htilde_sub : ∀ k m, (tildeA k m : Set Ξ) ⊆ C m) :
    ∃ k, BiCSTerminatesAt f b ε x Pstar k := by
  by_contra hnot
  push Not at hnot
  have hviol_ex : ∀ k, ∃ m, b m + ε / 2 < ∫ a, f m a (x k) ∂(Pstar k m) := fun k ↦ by
    have hk := hnot k; rw [bicsTerminatesAt_iff] at hk; push Not at hk; exact hk
  choose viol hviol using hviol_ex
  obtain ⟨mstar, hmstar_inf⟩ := Finite.exists_infinite_fiber viol
  have hmstar_set : {k : ℕ | viol k = mstar}.Infinite := Set.infinite_coe_iff.mp hmstar_inf
  let ψ : ℕ → ℕ := Nat.nth (fun k ↦ viol k = mstar)
  have hψ_mono : StrictMono ψ := Nat.nth_strictMono hmstar_set
  have hψ_mem : ∀ n, viol (ψ n) = mstar := fun n ↦ Nat.nth_mem_of_infinite hmstar_set n
  obtain ⟨xstar, _, ρ, hρ_mono, htend⟩ := hX.tendsto_subseq (fun n ↦ (hrun.2.1 (ψ n)).1.1)
  let φ : ℕ → ℕ := ψ ∘ ρ
  have hφ_mono : StrictMono φ := hψ_mono.comp hρ_mono
  have hφ_viol : ∀ j, b mstar + ε / 2 < ∫ a, f mstar a (x (φ j)) ∂(Pstar (φ j) mstar) := fun j ↦ by
    simpa only [φ, Function.comp_apply, hψ_mem (ρ j)] using hviol (φ j)
  have huc : UniformContinuousOn (fun p : Ξ × X ↦ f mstar p.1 p.2) (C mstar ×ˢ 𝒳) :=
    ((hC_comp mstar).prod hX).uniformContinuousOn_of_continuous
      ((hf mstar).mono (Set.prod_mono (hC_sub mstar) Subset.rfl))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by linarith)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq δ hδ_pos
  have hdist : dist (x (φ N)) (x (φ (N + 1))) < δ := hN N le_rfl (N + 1) (Nat.le_succ N)
  set k : ℕ := φ N
  set k' : ℕ := φ (N + 1)
  have hkk' : k < k' := hφ_mono (Nat.lt_succ_self N)
  set μ : Measure Ξ := Pstar k mstar
  have hμ_prob : IsProbabilityMeasure μ := (hrun.2.2.1 k mstar).1
  have hxk'_feas := (hrun.2.1 k').1.2 mstar μ (pstar_mem_later_restricted hrun hkk' (hφ_viol N))
  have hμ_C : μ (C mstar)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (htilde_sub k mstar)) (hrun.2.2.1 k mstar).2.2.2
  have hae_bound : ∀ᵐ a ∂μ, f mstar a (x k) ≤ f mstar a (x k') + ε / 4 := by
    refine (ae_iff.mpr hμ_C).mono fun a ha ↦ ?_
    have hprod_dist : dist (a, x k) (a, x k') < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist
    have hclose := hδ (a, x k) ⟨ha, (hrun.2.1 k).1.1⟩ (a, x k') ⟨ha, (hrun.2.1 k').1.1⟩ hprod_dist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]
  have hint_k : Integrable (fun a ↦ f mstar a (x k)) μ :=
    (hrun.2.2.2.1 k mstar).1 μ (hrun.2.2.1 k mstar).2.1
  have hbound : ∫ a, f mstar a (x k) ∂μ ≤ b mstar + ε / 4 := by
    calc ∫ a, f mstar a (x k) ∂μ
        ≤ ∫ a, (f mstar a (x k') + ε / 4) ∂μ :=
          integral_mono_ae hint_k (hxk'_feas.1.add (integrable_const (ε / 4))) hae_bound
      _ = (∫ a, f mstar a (x k') ∂μ) + ε / 4 := by
          rw [integral_add hxk'_feas.1 (integrable_const (ε / 4)), integral_const, smul_eq_mul,
            probReal_univ, one_mul]
      _ ≤ b mstar + ε / 4 := add_le_add hxk'_feas.2 le_rfl
  linarith [hφ_viol N]

/-- Convergence of the BiCS algorithm (`\label{convergence-BiCS}`): under compactness of `𝒳`,
joint continuity of `f m`, and uniform compact containment of oracle supports, the algorithm
terminates in finitely many iterations and returns an `ε`-optimal solution to the DRO problem. -/
theorem convergence_BiCS [MetricSpace X] [MetricSpace Ξ] [Finite 𝔪] {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ}
    {P : 𝔪 → Set (Measure Ξ)} {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ} {ε : ℝ}
    {A : ℕ → 𝔪 → Finset Ξ} {x : ℕ → X} {Pstar : ℕ → 𝔪 → Measure Ξ} {tildeA : ℕ → 𝔪 → Finset Ξ}
    (hε : 0 < ε) (hrun : IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA) (hX : IsCompact 𝒳)
    (hf : ∀ m, ContinuousOn (fun p : Ξ × X ↦ f m p.1 p.2) (𝒜 m ×ˢ 𝒳)) {C : 𝔪 → Set Ξ}
    (hC_comp : ∀ m, IsCompact (C m)) (hC_sub : ∀ m, C m ⊆ 𝒜 m)
    (htilde_sub : ∀ k m, (tildeA k m : Set Ξ) ⊆ C m) :
    (∀ k, BiCSTerminatesAt f b ε x Pstar k → IsEpsOptimal 𝒳 P f b obj ε (x k)) ∧
      ∃ k, BiCSTerminatesAt f b ε x Pstar k ∧ IsEpsOptimal 𝒳 P f b obj ε (x k) := by
  obtain ⟨k, hk⟩ := bics_finite_termination hε hrun hX hf hC_comp hC_sub htilde_sub
  exact ⟨fun _ ht ↦ bics_eps_optimal_of_terminates hrun ht,
    ⟨k, hk, bics_eps_optimal_of_terminates hrun hk⟩⟩

/-- Finite termination and `ε`-optimality for compact discrete decision sets `𝒳`
(`\label{cor:discrete-X}`), established directly by pigeonhole repetition on finite `𝒳`. -/
theorem cor_discrete_X [TopologicalSpace X] {𝒳 : Set X} [DiscreteTopology ↥𝒳] (hX : IsCompact 𝒳)
    {𝒜 : 𝔪 → Set Ξ} {P : 𝔪 → Set (Measure Ξ)} {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {obj : X → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) {A : ℕ → 𝔪 → Finset Ξ} {x : ℕ → X} {Pstar : ℕ → 𝔪 → Measure Ξ}
    {tildeA : ℕ → 𝔪 → Finset Ξ} (hrun : IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA) :
    ∃ k, BiCSTerminatesAt f b ε x Pstar k ∧ IsEpsOptimal 𝒳 P f b obj ε (x k) := by
  have hfin : Finite ↥𝒳 :=
    Set.finite_univ_iff.mp (isCompact_iff_isCompact_univ.mp hX).finite_of_discrete
  have hterm : ∃ k, BiCSTerminatesAt f b ε x Pstar k := by
    by_contra hnot
    push Not at hnot
    obtain ⟨k₁, k₂, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ (⟨x k, (hrun.2.1 k).1.1⟩ : ↥𝒳)
    have hxeq : x k₁ = x k₂ := congrArg Subtype.val heq
    have hlt_eq : ∃ k l, k < l ∧ x k = x l := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨k₁, k₂, h, hxeq⟩
      · exact ⟨k₂, k₁, h, hxeq.symm⟩
    obtain ⟨k, l, hkl, hxkl⟩ := hlt_eq
    have hk := hnot k; rw [bicsTerminatesAt_iff] at hk; push Not at hk
    obtain ⟨m, hm⟩ := hk
    have hle : ∫ a, f m a (x l) ∂(Pstar k m) ≤ b m :=
      ((hrun.2.1 l).1.2 m _ (pstar_mem_later_restricted hrun hkl hm)).2
    rw [← hxkl] at hle; linarith
  obtain ⟨k, hk⟩ := hterm
  exact ⟨k, hk, bics_eps_optimal_of_terminates hrun hk⟩

end BiCSConvergence

/-! ### 3. Cutting-Set Mechanism, Distribution-Cut Ordering, and Strict Inclusion Example -/

section CuttingSetAndOrdering

/-- Cutting-set vs. single-scenario update (`\label{prop:multi-vs-single}`): appending the entire
finite support `tildeA` of an exact optimal distribution `Pstar` reproduces `Ω*_m(x)` exactly,
dominates any single-scenario update `Ahat ∪ {a₀}` (`a₀ ∈ tildeA`), and preserves relaxation of the
DRO feasible region. -/
theorem prop_multi_vs_single {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ] [DecidableEq Ξ]
    {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)} {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ}
    {Ahat tildeA : 𝔪 → Finset Ξ} {x : X} (m : 𝔪) {Pstar : Measure Ξ}
    (hPstar_mem : Pstar ∈ P m) (hPstar_supp : Pstar (tildeA m : Set Ξ)ᶜ = 0)
    (hPstar_opt : ∫ a, f m a x ∂Pstar = worstCaseExp (P m) (f m) x)
    (hAhat_ne : (restrictedAmbiguitySet (P m) (Ahat m)).Nonempty)
    (hbdd : BddAbove ((fun μ ↦ ∫ a, f m a x ∂μ) '' P m))
    {a₀ : Ξ} (ha₀ : a₀ ∈ tildeA m) :
    (restrictedWorstCase (P m) (f m) x (Ahat m ∪ {a₀}) ≤ worstCaseExp (P m) (f m) x ∧
        worstCaseExp (P m) (f m) x = restrictedWorstCase (P m) (f m) x (Ahat m ∪ tildeA m)) ∧
      droFeasible 𝒳 P f b ⊆ mpDroFeasible 𝒳 P (fun r ↦ Ahat r ∪ tildeA r) f b := by
  have hPstar_M : Pstar ∈ restrictedAmbiguitySet (P m) (Ahat m ∪ tildeA m) :=
    ⟨hPstar_mem, measure_mono_null
      (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_right)) hPstar_supp⟩
  have hbdd_M : BddAbove ((fun μ ↦ ∫ a, f m a x ∂μ) ''
      restrictedAmbiguitySet (P m) (Ahat m ∪ tildeA m)) :=
    hbdd.mono (Set.image_mono (restrictedAmbiguitySet_subset _ _))
  have heq : worstCaseExp (P m) (f m) x =
      restrictedWorstCase (P m) (f m) x (Ahat m ∪ tildeA m) := by
    refine le_antisymm ?_ (restrictedWorstCase_le_worstCaseExp ⟨Pstar, hPstar_M⟩ hbdd)
    rw [← hPstar_opt]; exact integral_le_worstCaseExp hbdd_M hPstar_M
  have hS_ne : (restrictedAmbiguitySet (P m) (Ahat m ∪ {a₀})).Nonempty :=
    hAhat_ne.mono (restrictedAmbiguitySet_mono Finset.subset_union_left)
  have hS_le : restrictedWorstCase (P m) (f m) x (Ahat m ∪ {a₀}) ≤ worstCaseExp (P m) (f m) x :=
    heq ▸ restrictedWorstCase_mono
      (Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr ha₀)) hS_ne hbdd_M
  exact ⟨⟨hS_le, heq⟩, droFeasible_subset_mpDroFeasible 𝒳 P (fun r ↦ Ahat r ∪ tildeA r) f b⟩

section CutHierarchy

variable {X Ξ ρ : Type*} [MeasurableSpace Ξ] [Fintype ρ]

/-- Pooled parametric distribution-cut surrogate `φ^pool(x) = φ(x, ⋃_r A^r)`
(`\label{prop:BiCS-vs-fixed}`). -/
noncomputable def pooledCutVal [DecidableEq Ξ] (P : Set (Measure Ξ)) (f : Ξ → X → ℝ)
    (A_blk : ρ → Finset Ξ) (x : X) : ℝ :=
  restrictedWorstCase P f x (Finset.univ.biUnion A_blk)

lemma pooledCutVal_def [DecidableEq Ξ] (P : Set (Measure Ξ)) (f : Ξ → X → ℝ)
    (A_blk : ρ → Finset Ξ) (x : X) :
    pooledCutVal P f A_blk x = restrictedWorstCase P f x (Finset.univ.biUnion A_blk) := rfl

/-- Feasible set under pooled parametric distribution cuts (`\label{prop:BiCS-vs-fixed}`). -/
def pooledCutFeasible [DecidableEq Ξ] (𝒳 : Set X) (P : Set (Measure Ξ)) (f : Ξ → X → ℝ)
    (A_blk : ρ → Finset Ξ) (b : ℝ) : Set X :=
  {x ∈ 𝒳 | pooledCutVal P f A_blk x ≤ b}

@[simp, grind =] lemma mem_pooledCutFeasible_iff [DecidableEq Ξ] {𝒳 : Set X} {P : Set (Measure Ξ)}
    {f : Ξ → X → ℝ} {A_blk : ρ → Finset Ξ} {b : ℝ} {x : X} :
    x ∈ pooledCutFeasible 𝒳 P f A_blk b ↔ x ∈ 𝒳 ∧ pooledCutVal P f A_blk x ≤ b := .rfl

/-- Single-row DRO feasible set `𝒳* = {x ∈ 𝒳 | Ω*(x) ≤ b}` (`\label{prop:BiCS-vs-fixed}`). -/
def singleRowDroFeasible (𝒳 : Set X) (P : Set (Measure Ξ)) (f : Ξ → X → ℝ) (b : ℝ) : Set X :=
  {x ∈ 𝒳 | worstCaseExp P f x ≤ b}

@[simp, grind =] lemma mem_singleRowDroFeasible_iff {𝒳 : Set X} {P : Set (Measure Ξ)}
    {f : Ξ → X → ℝ} {b : ℝ} {x : X} :
    x ∈ singleRowDroFeasible 𝒳 P f b ↔ x ∈ 𝒳 ∧ worstCaseExp P f x ≤ b := .rfl

variable [Nonempty ρ]

/-- Fixed distribution-cut worst-case surrogate `φ^fix(x) = max_r ∫ f(a, x) dP̄^r`
(`\label{prop:BiCS-vs-fixed}`). -/
noncomputable def fixedCutVal (f : Ξ → X → ℝ) (P_bar : ρ → Measure Ξ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∫ a, f a x ∂(P_bar r)

lemma fixedCutVal_def (f : Ξ → X → ℝ) (P_bar : ρ → Measure Ξ) (x : X) :
    fixedCutVal f P_bar x = Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∫ a, f a x ∂(P_bar r) :=
  rfl

/-- Blockwise parametric distribution-cut surrogate `φ^blk(x) = max_r φ(x, A^r)`
(`\label{prop:BiCS-vs-fixed}`). -/
noncomputable def blockwiseCutVal (P : Set (Measure Ξ)) (f : Ξ → X → ℝ) (A_blk : ρ → Finset Ξ)
    (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun r ↦ restrictedWorstCase P f x (A_blk r)

lemma blockwiseCutVal_def (P : Set (Measure Ξ)) (f : Ξ → X → ℝ) (A_blk : ρ → Finset Ξ) (x : X) :
    blockwiseCutVal P f A_blk x =
      Finset.univ.sup' Finset.univ_nonempty fun r ↦ restrictedWorstCase P f x (A_blk r) := rfl

/-- Feasible set under fixed distribution cuts (`\label{prop:BiCS-vs-fixed}`). -/
def fixedCutFeasible (𝒳 : Set X) (f : Ξ → X → ℝ) (P_bar : ρ → Measure Ξ) (b : ℝ) : Set X :=
  {x ∈ 𝒳 | fixedCutVal f P_bar x ≤ b}

@[simp, grind =] lemma mem_fixedCutFeasible_iff {𝒳 : Set X} {f : Ξ → X → ℝ}
    {P_bar : ρ → Measure Ξ} {b : ℝ} {x : X} :
    x ∈ fixedCutFeasible 𝒳 f P_bar b ↔ x ∈ 𝒳 ∧ fixedCutVal f P_bar x ≤ b := .rfl

/-- Feasible set under blockwise parametric distribution cuts (`\label{prop:BiCS-vs-fixed}`). -/
def blockwiseCutFeasible (𝒳 : Set X) (P : Set (Measure Ξ)) (f : Ξ → X → ℝ)
    (A_blk : ρ → Finset Ξ) (b : ℝ) : Set X :=
  {x ∈ 𝒳 | blockwiseCutVal P f A_blk x ≤ b}

@[simp, grind =] lemma mem_blockwiseCutFeasible_iff {𝒳 : Set X} {P : Set (Measure Ξ)}
    {f : Ξ → X → ℝ} {A_blk : ρ → Finset Ξ} {b : ℝ} {x : X} :
    x ∈ blockwiseCutFeasible 𝒳 P f A_blk b ↔ x ∈ 𝒳 ∧ blockwiseCutVal P f A_blk x ≤ b := .rfl

/-- Ordering of distribution cuts (`\label{prop:BiCS-vs-fixed}`): fixed, blockwise parametric,
pooled parametric, and full worst-case expectations satisfy `φ^fix ≤ φ^blk ≤ φ^pool ≤ Ω*`,
reversing the feasible-region inclusions `𝒳* ⊆ 𝒳^pool ⊆ 𝒳^blk ⊆ 𝒳^fix`. -/
theorem prop_BiCS_vs_fixed [DecidableEq Ξ] (𝒳 : Set X) (P : Set (Measure Ξ)) (f : Ξ → X → ℝ)
    (A_blk : ρ → Finset Ξ) (P_bar : ρ → Measure Ξ) (b : ℝ)
    (hP_bar : ∀ r, P_bar r ∈ restrictedAmbiguitySet P (A_blk r))
    (hbdd : ∀ x ∈ 𝒳, BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' P)) :
    (∀ x ∈ 𝒳, fixedCutVal f P_bar x ≤ blockwiseCutVal P f A_blk x ∧
        blockwiseCutVal P f A_blk x ≤ pooledCutVal P f A_blk x ∧
        pooledCutVal P f A_blk x ≤ worstCaseExp P f x) ∧
      (singleRowDroFeasible 𝒳 P f b ⊆ pooledCutFeasible 𝒳 P f A_blk b ∧
        pooledCutFeasible 𝒳 P f A_blk b ⊆ blockwiseCutFeasible 𝒳 P f A_blk b ∧
        blockwiseCutFeasible 𝒳 P f A_blk b ⊆ fixedCutFeasible 𝒳 f P_bar b) := by
  have hval : ∀ x ∈ 𝒳, fixedCutVal f P_bar x ≤ blockwiseCutVal P f A_blk x ∧
      blockwiseCutVal P f A_blk x ≤ pooledCutVal P f A_blk x ∧
      pooledCutVal P f A_blk x ≤ worstCaseExp P f x := by
    intro x hx
    have hbdd_pool : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) ''
        restrictedAmbiguitySet P (Finset.univ.biUnion A_blk)) :=
      (hbdd x hx).mono (Set.image_mono (restrictedAmbiguitySet_subset _ _))
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.sup'_le _ _ fun r _ ↦ ?_
      have hbdd_r : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' restrictedAmbiguitySet P (A_blk r)) :=
        (hbdd x hx).mono (Set.image_mono (restrictedAmbiguitySet_subset _ _))
      exact (integral_le_worstCaseExp hbdd_r (hP_bar r)).trans
        (Finset.le_sup' (fun s ↦ restrictedWorstCase P f x (A_blk s)) (Finset.mem_univ r))
    · exact Finset.sup'_le _ _ fun r _ ↦ restrictedWorstCase_mono
        (Finset.subset_biUnion_of_mem A_blk (Finset.mem_univ r)) ⟨P_bar r, hP_bar r⟩ hbdd_pool
    · obtain ⟨r₀⟩ := ‹Nonempty ρ›
      exact restrictedWorstCase_le_worstCaseExp ⟨P_bar r₀, restrictedAmbiguitySet_mono
        (Finset.subset_biUnion_of_mem A_blk (Finset.mem_univ r₀)) (hP_bar r₀)⟩ (hbdd x hx)
  exact ⟨hval, fun x ⟨hx, h⟩ ↦ ⟨hx, (hval x hx).2.2.trans h⟩,
    fun x ⟨hx, h⟩ ↦ ⟨hx, (hval x hx).2.1.trans h⟩,
    fun x ⟨hx, h⟩ ↦ ⟨hx, (hval x hx).1.trans h⟩⟩

end CutHierarchy

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma restrictedWorstCase_eq_of_weights {κ : Type*} [Fintype κ] {𝒜 : Set ℝ}
    {g : Unit → ℝ → ℝ} {γ : Unit → ℝ} {f : ℝ → ℝ → ℝ} {x v : ℝ} {Ahat : Finset ℝ}
    (hA : (Ahat : Set ℝ) ⊆ 𝒜) {a : κ → ℝ} (hinj : Function.Injective a)
    (hrange : Set.range a = (Ahat : Set ℝ)) (w₀ : κ → ℝ) (hw₀_vec : MeasureTheory.IsWeightVec w₀)
    (hw₀_mom : ∑ k, w₀ k * g () (a k) ≤ γ ()) (hw₀_val : ∑ k, w₀ k * f (a k) x = v)
    (hub : ∀ w : κ → ℝ, MeasureTheory.IsWeightVec w → ∑ k, w k * g () (a k) ≤ γ () →
      ∑ k, w k * f (a k) x ≤ v) :
    restrictedWorstCase (Optimization.momentAmbiguitySet 𝒜 g γ) f x Ahat = v := by
  rw [restrictedWorstCase_def, worstCaseExp_def,
    restrictedAmbiguitySet_momentAmbiguitySet_eq_image hA hinj hrange]
  have hmem : w₀ ∈ {w : κ → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ t, ∑ k, w k * g t (a k) ≤ γ t} :=
    ⟨hw₀_vec, fun _ ↦ hw₀_mom⟩
  have hbound : ∀ y ∈ (fun μ ↦ ∫ z, f z x ∂μ) '' (MeasureTheory.finiteProbMeasure a ''
      {w : κ → ℝ | MeasureTheory.IsWeightVec w ∧ ∀ t, ∑ k, w k * g t (a k) ≤ γ t}), y ≤ v := by
    rintro _ ⟨_, ⟨w, ⟨hw, hmom⟩, rfl⟩, rfl⟩
    dsimp only
    rw [MeasureTheory.integral_finiteProbMeasure a hw.nonneg]
    simpa [smul_eq_mul] using hub w hw (hmom ())
  refine le_antisymm (csSup_le ⟨_, ⟨_, ⟨w₀, hmem, rfl⟩, rfl⟩⟩ hbound)
    (le_csSup ⟨v, hbound⟩ ⟨_, ⟨w₀, hmem, rfl⟩, ?_⟩)
  dsimp only
  rw [MeasureTheory.integral_finiteProbMeasure a hw₀_vec.nonneg]
  simpa [smul_eq_mul] using hw₀_val

/-- Strict feasible-region inclusions (`\label{ex:strict-fixed-cut}`): on `𝒜 = {0, 1, 2}`,
`𝒳 = [0, ∞)`, `f(a, x) = a^2 x`, `𝔼[a] ≤ 3/2`, `b = 1`, with blocks `A¹ = {0, 1}`, `A² = {1, 2}`
and `P̄¹ = (1/2)δ₀ + (1/2)δ₁`, `P̄² = (2/3)δ₁ + (1/3)δ₂`, the surrogates equal `2x`, `(5/2)x`, `3x`
and yield strict inclusions `[0, 1/3] ⊂ [0, 2/5] ⊂ [0, 1/2]`. -/
theorem ex_strict_fixed_cut :
    let 𝒜 : Set ℝ := {0, 1, 2}
    let 𝒳 : Set ℝ := Set.Ici 0
    let f : ℝ → ℝ → ℝ := fun a x ↦ a ^ 2 * x
    let g : Unit → ℝ → ℝ := fun _ a ↦ a
    let γ : Unit → ℝ := fun _ ↦ 3 / 2
    let P : Set (Measure ℝ) := Optimization.momentAmbiguitySet 𝒜 g γ
    let A_blk : Fin 2 → Finset ℝ := ![({0, 1} : Finset ℝ), ({1, 2} : Finset ℝ)]
    let P_bar : Fin 2 → Measure ℝ :=
      ![MeasureTheory.finiteProbMeasure ![(0 : ℝ), 1] ![1 / 2, 1 / 2],
        MeasureTheory.finiteProbMeasure ![(1 : ℝ), 2] ![2 / 3, 1 / 3]]
    (∀ r, P_bar r ∈ restrictedAmbiguitySet P (A_blk r)) ∧
      (∀ x ∈ 𝒳, fixedCutVal f P_bar x = 2 * x ∧
        blockwiseCutVal P f A_blk x = (5 / 2) * x ∧
        pooledCutVal P f A_blk x = 3 * x) ∧
      pooledCutFeasible 𝒳 P f A_blk 1 = Set.Icc 0 (1 / 3) ∧
      blockwiseCutFeasible 𝒳 P f A_blk 1 = Set.Icc 0 (2 / 5) ∧
      fixedCutFeasible 𝒳 f P_bar 1 = Set.Icc 0 (1 / 2) ∧
      pooledCutFeasible 𝒳 P f A_blk 1 ⊂ blockwiseCutFeasible 𝒳 P f A_blk 1 ∧
      blockwiseCutFeasible 𝒳 P f A_blk 1 ⊂ fixedCutFeasible 𝒳 f P_bar 1 := by
  intro 𝒜 𝒳 f g γ P A_blk P_bar
  have ha01_inj : Function.Injective (![(0 : ℝ), 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have ha01_rng : Set.range (![(0 : ℝ), 1] : Fin 2 → ℝ) = (({0, 1} : Finset ℝ) : Set ℝ) := by
    ext y; simp; tauto
  have ha12_inj : Function.Injective (![(1 : ℝ), 2] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have ha12_rng : Set.range (![(1 : ℝ), 2] : Fin 2 → ℝ) = (({1, 2} : Finset ℝ) : Set ℝ) := by
    ext y; simp; tauto
  have ha012_inj : Function.Injective (![(0 : ℝ), 1, 2] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have ha012_rng : Set.range (![(0 : ℝ), 1, 2] : Fin 3 → ℝ) = (({0, 1, 2} : Finset ℝ) : Set ℝ) := by
    ext y; simp; tauto
  have hsub01 : (({0, 1} : Finset ℝ) : Set ℝ) ⊆ 𝒜 := by
    intro y hy; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy; rcases hy with rfl | rfl <;> simp [𝒜]
  have hsub12 : (({1, 2} : Finset ℝ) : Set ℝ) ⊆ 𝒜 := by
    intro y hy; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy; rcases hy with rfl | rfl <;> simp [𝒜]
  have hsub012 : (({0, 1, 2} : Finset ℝ) : Set ℝ) ⊆ 𝒜 := fun _ hy ↦ by simpa [𝒜] using hy
  have hPbar_mem : ∀ r, P_bar r ∈ restrictedAmbiguitySet P (A_blk r) := fun r ↦ by
    rcases fin2_cases r with rfl | rfl
    · rw [show A_blk 0 = {0, 1} from rfl,
        restrictedAmbiguitySet_momentAmbiguitySet_eq_image hsub01 ha01_inj ha01_rng]
      exact ⟨![1 / 2, 1 / 2], ⟨⟨fun i ↦ by fin_cases i <;> norm_num,
        by simp [Fin.sum_univ_two]; norm_num⟩,
        fun _ ↦ by simp [g, γ, Fin.sum_univ_two]; norm_num⟩, rfl⟩
    · rw [show A_blk 1 = {1, 2} from rfl,
        restrictedAmbiguitySet_momentAmbiguitySet_eq_image hsub12 ha12_inj ha12_rng]
      exact ⟨![2 / 3, 1 / 3], ⟨⟨fun i ↦ by fin_cases i <;> norm_num,
        by simp [Fin.sum_univ_two]; norm_num⟩,
        fun _ ↦ by simp [g, γ, Fin.sum_univ_two]; norm_num⟩, rfl⟩
  have hbiUnion : Finset.univ.biUnion A_blk = ({0, 1, 2} : Finset ℝ) := by
    ext y; simp [A_blk, Fin.exists_fin_two]; tauto
  have hvals : ∀ x ∈ 𝒳, fixedCutVal f P_bar x = 2 * x ∧
      blockwiseCutVal P f A_blk x = (5 / 2) * x ∧ pooledCutVal P f A_blk x = 3 * x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hfix : fixedCutVal f P_bar x = 2 * x := by
      have h0 : ∫ a, f a x ∂(P_bar 0) = (1 / 2) * x := by
        dsimp [P_bar]
        rw [MeasureTheory.integral_finiteProbMeasure _ (fun i ↦ by fin_cases i <;> norm_num)]
        simp [f, Fin.sum_univ_two]
      have h1 : ∫ a, f a x ∂(P_bar 1) = 2 * x := by
        dsimp [P_bar]
        rw [MeasureTheory.integral_finiteProbMeasure _ (fun i ↦ by fin_cases i <;> norm_num)]
        simp [f, Fin.sum_univ_two]; ring
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ by
        rcases fin2_cases r with rfl | rfl
        · rw [h0]; linarith
        · rw [h1]) ?_
      rw [← h1]
      exact Finset.le_sup' (fun r ↦ ∫ a, f a x ∂(P_bar r)) (Finset.mem_univ 1)
    have hphi01 : restrictedWorstCase P f x {0, 1} = x :=
      restrictedWorstCase_eq_of_weights hsub01 ha01_inj ha01_rng ![(0 : ℝ), 1]
        ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
        (by simp [g, γ, Fin.sum_univ_two]; norm_num) (by simp [f, Fin.sum_univ_two])
        fun w hw _ ↦ by
          have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.sum_eq_one
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, f]
          nlinarith [hw.nonneg 0, hw.nonneg 1]
    have hphi12 : restrictedWorstCase P f x {1, 2} = (5 / 2) * x :=
      restrictedWorstCase_eq_of_weights hsub12 ha12_inj ha12_rng ![(1 / 2 : ℝ), 1 / 2]
        ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
        (by simp [g, γ, Fin.sum_univ_two]; norm_num) (by simp [f, Fin.sum_univ_two]; ring)
        fun w hw hmom ↦ by
          have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.sum_eq_one
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, g, γ, f] at hmom ⊢
          nlinarith [hw.nonneg 0, hw.nonneg 1]
    have hblk : blockwiseCutVal P f A_blk x = (5 / 2) * x := by
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ by
        rcases fin2_cases r with rfl | rfl
        · change restrictedWorstCase P f x {0, 1} ≤ (5 / 2) * x; rw [hphi01]; linarith
        · change restrictedWorstCase P f x {1, 2} ≤ (5 / 2) * x; rw [hphi12]) ?_
      rw [← hphi12]
      exact Finset.le_sup' (fun r ↦ restrictedWorstCase P f x (A_blk r)) (Finset.mem_univ 1)
    have hpool : pooledCutVal P f A_blk x = 3 * x := by
      rw [pooledCutVal_def, hbiUnion]
      exact restrictedWorstCase_eq_of_weights hsub012 ha012_inj ha012_rng ![(1 / 4 : ℝ), 0, 3 / 4]
        ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
        (by simp [g, γ, Fin.sum_univ_three]; norm_num) (by simp [f, Fin.sum_univ_three]; ring)
        fun w hw hmom ↦ by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, g, γ, f] at hmom ⊢
          nlinarith [hw.nonneg 0, hw.nonneg 1, hw.nonneg 2]
    exact ⟨hfix, hblk, hpool⟩
  have hXpool : pooledCutFeasible 𝒳 P f A_blk 1 = Set.Icc 0 (1 / 3) := by
    ext x; simp only [mem_pooledCutFeasible_iff, Set.mem_Icc, 𝒳, Set.mem_Ici]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by linarith [(hvals x hx).2.2]⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, by linarith [(hvals x hx).2.2]⟩⟩
  have hXblk : blockwiseCutFeasible 𝒳 P f A_blk 1 = Set.Icc 0 (2 / 5) := by
    ext x; simp only [mem_blockwiseCutFeasible_iff, Set.mem_Icc, 𝒳, Set.mem_Ici]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by linarith [(hvals x hx).2.1]⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, by linarith [(hvals x hx).2.1]⟩⟩
  have hXfix : fixedCutFeasible 𝒳 f P_bar 1 = Set.Icc 0 (1 / 2) := by
    ext x; simp only [mem_fixedCutFeasible_iff, Set.mem_Icc, 𝒳, Set.mem_Ici]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by linarith [(hvals x hx).1]⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, by linarith [(hvals x hx).1]⟩⟩
  refine ⟨hPbar_mem, hvals, hXpool, hXblk, hXfix, ?_, ?_⟩
  · rw [hXpool, hXblk]
    refine ⟨Set.Icc_subset_Icc_right (by norm_num), fun hsub ↦ ?_⟩
    have hmem : (2 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := hsub ⟨by norm_num, le_rfl⟩
    norm_num at hmem
  · rw [hXblk, hXfix]
    refine ⟨Set.Icc_subset_Icc_right (by norm_num), fun hsub ↦ ?_⟩
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (2 / 5) := hsub ⟨by norm_num, le_rfl⟩
    norm_num at hmem

end CuttingSetAndOrdering

/-! ### 4. Master Problem LP Duality, KKT Reformulations, and Scenario Reduction -/

section MasterReformulations

private lemma simplexLP_dual_attainment_iff {T N : ℕ} {c : Fin N → ℝ} {A : Fin T → Fin N → ℝ}
    {γ : Fin T → ℝ} (hne : (Optimization.simplexLPFeasible A γ).Nonempty) (b : ℝ) :
    Optimization.simplexLPOptVal c A γ ≤ b ↔
      ∃ p ∈ Optimization.simplexLPDualFeasible c A, p.1 + ∑ t, p.2 t * γ t ≤ b := by
  constructor
  · intro hle
    let M : Matrix (Unit ⊕ Unit ⊕ Fin T ⊕ Fin N) (Fin N) ℝ :=
      Matrix.of fun r k ↦ match r with
        | Sum.inl () => 1
        | Sum.inr (Sum.inl ()) => -1
        | Sum.inr (Sum.inr (Sum.inl t)) => A t k
        | Sum.inr (Sum.inr (Sum.inr j)) => if j = k then -1 else 0
    let rhs : (Unit ⊕ Unit ⊕ Fin T ⊕ Fin N) → ℝ := fun r ↦ match r with
      | Sum.inl () => 1
      | Sum.inr (Sum.inl ()) => -1
      | Sum.inr (Sum.inr (Sum.inl t)) => γ t
      | Sum.inr (Sum.inr (Sum.inr _)) => 0
    have hM_iff : ∀ w : Fin N → ℝ, M *ᵥ w ≤ rhs ↔ w ∈ Optimization.simplexLPFeasible A γ := by
      intro w; constructor
      · intro hMw
        have h1 : ∑ k, w k ≤ 1 := by
          simpa [M, rhs, Matrix.mulVec, dotProduct] using hMw (Sum.inl ())
        have h2 : -(∑ k, w k) ≤ -1 := by
          simpa [M, rhs, Matrix.mulVec, dotProduct] using hMw (Sum.inr (Sum.inl ()))
        have hnn : ∀ k, 0 ≤ w k := fun k ↦ by
          have hk := hMw (Sum.inr (Sum.inr (Sum.inr k)))
          simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
          linarith
        refine ⟨⟨hnn, by linarith⟩, fun t ↦ ?_⟩
        simpa [M, rhs, Matrix.mulVec, dotProduct] using hMw (Sum.inr (Sum.inr (Sum.inl t)))
      · rintro ⟨⟨hnn, hsum⟩, hA⟩ r
        rcases r with ⟨⟩ | ⟨⟨⟩ | ⟨t | j⟩⟩
        · simpa [M, rhs, Matrix.mulVec, dotProduct] using hsum.le
        · simpa [M, rhs, Matrix.mulVec, dotProduct] using (neg_le_neg hsum.ge)
        · simpa [M, rhs, Matrix.mulVec, dotProduct] using hA t
        · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          linarith [hnn j]
    obtain ⟨w₀, hw₀⟩ := hne
    have hvalid : ∀ w : Fin N → ℝ, M *ᵥ w ≤ rhs → c ⬝ᵥ w ≤ b := fun w hw ↦ by
      have hcomm : c ⬝ᵥ w = ∑ k, w k * c k := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm]
      exact (le_csSup (Optimization.bddAbove_image_simplexLPFeasible c A γ)
        ⟨w, (hM_iff w).mp hw, rfl⟩).trans hle
    obtain ⟨u, hu_nn, hu_eq, hu_dot⟩ :=
      (Matrix.farkas_affine ⟨w₀, (hM_iff w₀).mpr hw₀⟩ c b).mp hvalid
    let α : ℝ := u (Sum.inl ()) - u (Sum.inr (Sum.inl ()))
    let β : Fin T → ℝ := fun t ↦ u (Sum.inr (Sum.inr (Sum.inl t)))
    refine ⟨(α, β), ⟨fun t ↦ hu_nn (Sum.inr (Sum.inr (Sum.inl t))), fun k ↦ ?_⟩, ?_⟩
    · have hk := congrFun hu_eq k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, one_mul, neg_mul,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
      have hsk : 0 ≤ u (Sum.inr (Sum.inr (Sum.inr k))) := hu_nn (Sum.inr (Sum.inr (Sum.inr k)))
      have hcomm : (∑ t, A t k * β t) = ∑ t, β t * A t k :=
        Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
      dsimp only [α, β] at hcomm ⊢
      linarith
    · simp only [dotProduct, rhs, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
        mul_one, mul_neg, mul_zero, Finset.sum_const_zero, add_zero] at hu_dot
      dsimp only [α, β]
      linarith
  · rintro ⟨p, hp, hpb⟩
    rw [Optimization.simplexLPOptVal_def]
    exact csSup_le (hne.image _) fun _ ⟨w, hw, hwv⟩ ↦
      hwv ▸ (Optimization.simplexLP_weak_duality hw hp).trans hpb

private lemma simplexLPFeasible_nonempty_of_restricted {Ξ : Type*} {T N : ℕ} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {𝒜 : Set Ξ} {g : Fin T → Ξ → ℝ} {γ : Fin T → ℝ} {Ahat : Finset Ξ}
    (hA : (Ahat : Set Ξ) ⊆ 𝒜) {a : Fin N → Ξ} (hinj : Function.Injective a)
    (hrange : Set.range a = (Ahat : Set Ξ))
    (hne : (restrictedAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) Ahat).Nonempty) :
    (Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ).Nonempty := by
  rw [restrictedAmbiguitySet_momentAmbiguitySet_eq_image hA hinj hrange] at hne
  rcases hne with ⟨_, w, ⟨hw, hmom⟩, rfl⟩
  refine ⟨w, ⟨hw.nonneg, hw.sum_eq_one⟩, fun t ↦ ?_⟩
  simpa only [mul_comm (g t (a _))] using hmom t

variable {X Ξ : Type*} {T N : ℕ}

/-- The restricted worst-case expectation over a finite scenario set `Ahat ⊆ 𝒜` equals the
primal simplex LP optimal value (`\label{primal-discrete}`). -/
theorem restrictedWorstCase_eq_simplexLPOptVal [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒜 : Set Ξ} {g : Fin T → Ξ → ℝ} {γ : Fin T → ℝ} {f : Ξ → X → ℝ} {x : X} {Ahat : Finset Ξ}
    (hA : (Ahat : Set Ξ) ⊆ 𝒜) {a : Fin N → Ξ} (hinj : Function.Injective a)
    (hrange : Set.range a = (Ahat : Set Ξ)) :
    restrictedWorstCase (Optimization.momentAmbiguitySet 𝒜 g γ) f x Ahat =
      Optimization.simplexLPOptVal (fun k ↦ f (a k) x) (fun t k ↦ g t (a k)) γ := by
  rw [restrictedWorstCase_def, worstCaseExp_def, Optimization.simplexLPOptVal_def,
    restrictedAmbiguitySet_momentAmbiguitySet_eq_image hA hinj hrange]
  congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Optimization.mem_simplexLPFeasible_iff,
    Optimization.mem_probSimplex_iff, MeasureTheory.isWeightVec_iff]
  constructor
  · rintro ⟨_, ⟨w, ⟨⟨hw_nn, hw_sum⟩, hmom⟩, rfl⟩, rfl⟩
    refine ⟨w, ⟨⟨hw_nn, hw_sum⟩, fun t ↦ ?_⟩, ?_⟩
    · simpa only [mul_comm (g t (a _))] using hmom t
    · rw [MeasureTheory.integral_finiteProbMeasure a hw_nn (fun ξ ↦ f ξ x)]; simp [smul_eq_mul]
  · rintro ⟨w, ⟨⟨hw_nn, hw_sum⟩, hmom⟩, rfl⟩
    refine ⟨MeasureTheory.finiteProbMeasure a w, ⟨w, ⟨⟨hw_nn, hw_sum⟩, fun t ↦ ?_⟩, rfl⟩, ?_⟩
    · simpa only [mul_comm (w _)] using hmom t
    · rw [MeasureTheory.integral_finiteProbMeasure a hw_nn (fun ξ ↦ f ξ x)]; simp [smul_eq_mul]

/-- Strong LP duality for the inner maximization of MP-DRO (`\label{primal-discrete}`,
`\label{dual-discrete}`): when the restricted ambiguity set is nonempty, its worst-case expectation
equals `Optimization.simplexLPDualOptVal`. -/
theorem restrictedWorstCase_eq_simplexLPDualOptVal [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒜 : Set Ξ} {g : Fin T → Ξ → ℝ} {γ : Fin T → ℝ} {f : Ξ → X → ℝ} {x : X} {Ahat : Finset Ξ}
    (hA : (Ahat : Set Ξ) ⊆ 𝒜) {a : Fin N → Ξ} (hinj : Function.Injective a)
    (hrange : Set.range a = (Ahat : Set Ξ))
    (hne : (restrictedAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) Ahat).Nonempty) :
    restrictedWorstCase (Optimization.momentAmbiguitySet 𝒜 g γ) f x Ahat =
      Optimization.simplexLPDualOptVal (fun k ↦ f (a k) x) (fun t k ↦ g t (a k)) γ := by
  rw [restrictedWorstCase_eq_simplexLPOptVal hA hinj hrange]
  exact Optimization.simplexLPOptVal_eq_simplexLPDualOptVal _ _ _
    (simplexLPFeasible_nonempty_of_restricted hA hinj hrange hne)

/-- Exact single-level dual reformulation of the master inner maximization
(`\label{appendix:master}`, `\label{dual-discrete}`): when `𝒫(Ahat)` is nonempty, the inner
maximization is `≤ b` if and only if there exist dual multipliers `α ∈ ℝ` and `β ≥ 0` satisfying
the dual constraints and `α + ∑ t, β t * γ t ≤ b`. -/
theorem master_inner_dual_reform_iff [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒜 : Set Ξ} {g : Fin T → Ξ → ℝ} {γ : Fin T → ℝ} {f : Ξ → X → ℝ} {x : X} {Ahat : Finset Ξ}
    (hA : (Ahat : Set Ξ) ⊆ 𝒜) {a : Fin N → Ξ} (hinj : Function.Injective a)
    (hrange : Set.range a = (Ahat : Set Ξ))
    (hne : (restrictedAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) Ahat).Nonempty)
    (b : ℝ) :
    restrictedWorstCase (Optimization.momentAmbiguitySet 𝒜 g γ) f x Ahat ≤ b ↔
      ∃ (α : ℝ) (β : Fin T → ℝ),
        (∀ t, 0 ≤ β t) ∧ (∀ k, f (a k) x ≤ α + ∑ t, β t * g t (a k)) ∧
          α + ∑ t, β t * γ t ≤ b := by
  rw [restrictedWorstCase_eq_simplexLPOptVal hA hinj hrange,
    simplexLP_dual_attainment_iff (simplexLPFeasible_nonempty_of_restricted hA hinj hrange hne)]
  exact ⟨fun ⟨⟨α, β⟩, ⟨hβ, hdual⟩, hle⟩ ↦ ⟨α, β, hβ, hdual, hle⟩,
    fun ⟨α, β, hβ, hdual, hle⟩ ↦ ⟨(α, β), ⟨hβ, hdual⟩, hle⟩⟩

/-- KKT optimality system for the master inner maximization (`\label{complementary-slackness}`):
primal feasibility, dual feasibility, and both complementary slackness conditions. -/
def IsMasterInnerKKT (g : Fin T → Ξ → ℝ) (γ : Fin T → ℝ) (f : Ξ → X → ℝ) (a : Fin N → Ξ)
    (x : X) (w : Fin N → ℝ) (α : ℝ) (β : Fin T → ℝ) : Prop :=
  w ∈ Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ ∧
    (α, β) ∈ Optimization.simplexLPDualFeasible (fun k ↦ f (a k) x) (fun t k ↦ g t (a k)) ∧
    (∀ k, w k * (α + (∑ t, β t * g t (a k)) - f (a k) x) = 0) ∧
    (∀ t, β t * ((∑ k, w k * g t (a k)) - γ t) = 0)

lemma isMasterInnerKKT_def (g : Fin T → Ξ → ℝ) (γ : Fin T → ℝ) (f : Ξ → X → ℝ) (a : Fin N → Ξ)
    (x : X) (w : Fin N → ℝ) (α : ℝ) (β : Fin T → ℝ) :
    IsMasterInnerKKT g γ f a x w α β =
      (w ∈ Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ ∧
        (α, β) ∈ Optimization.simplexLPDualFeasible (fun k ↦ f (a k) x) (fun t k ↦ g t (a k)) ∧
        (∀ k, w k * (α + (∑ t, β t * g t (a k)) - f (a k) x) = 0) ∧
        (∀ t, β t * ((∑ k, w k * g t (a k)) - γ t) = 0)) := rfl

@[simp, grind =] lemma isMasterInnerKKT_iff {g : Fin T → Ξ → ℝ} {γ : Fin T → ℝ} {f : Ξ → X → ℝ}
    {a : Fin N → Ξ} {x : X} {w : Fin N → ℝ} {α : ℝ} {β : Fin T → ℝ} :
    IsMasterInnerKKT g γ f a x w α β ↔
      w ∈ Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ ∧
        (α, β) ∈ Optimization.simplexLPDualFeasible (fun k ↦ f (a k) x) (fun t k ↦ g t (a k)) ∧
        (∀ k, w k * (α + (∑ t, β t * g t (a k)) - f (a k) x) = 0) ∧
        (∀ t, β t * ((∑ k, w k * g t (a k)) - γ t) = 0) := .rfl

/-- KKT necessity and sufficiency for the master inner linear program (`\label{appendix:master}`,
`\label{complementary-slackness}`): `(w, α, β)` satisfies the KKT system if and only if `w` is
primal-optimal and `(α, β)` is dual-optimal. -/
theorem master_inner_kkt_iff (g : Fin T → Ξ → ℝ) (γ : Fin T → ℝ) (f : Ξ → X → ℝ) (a : Fin N → Ξ)
    (x : X) (w : Fin N → ℝ) (α : ℝ) (β : Fin T → ℝ) :
    IsMasterInnerKKT g γ f a x w α β ↔
      (w ∈ Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ ∧
        IsMaxOn (fun v ↦ ∑ k, v k * f (a k) x)
          (Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ) w) ∧
      ((α, β) ∈ Optimization.simplexLPDualFeasible (fun k ↦ f (a k) x) (fun t k ↦ g t (a k)) ∧
        IsMinOn (fun p : ℝ × (Fin T → ℝ) ↦ p.1 + ∑ t, p.2 t * γ t)
          (Optimization.simplexLPDualFeasible (fun k ↦ f (a k) x) (fun t k ↦ g t (a k)))
          (α, β)) := by
  let c : Fin N → ℝ := fun k ↦ f (a k) x
  let A : Fin T → Fin N → ℝ := fun t k ↦ g t (a k)
  rw [isMasterInnerKKT_iff]
  constructor
  · rintro ⟨hw, hdual, hcs1, hcs2⟩
    have heq : ∑ k, w k * c k = α + ∑ t, β t * γ t := by
      refine (Optimization.simplexLP_complementary_slackness_iff hw hdual).mpr ⟨fun k hk ↦ ?_,
        fun t ht ↦ ?_⟩
      · have h0 := (mul_eq_zero.mp (hcs1 k)).resolve_left hk; linarith
      · have h0 := (mul_eq_zero.mp (hcs2 t)).resolve_left ht
        have hcomm : (∑ k, A t k * w k) = ∑ k, w k * g t (a k) :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        linarith
    exact ⟨⟨hw, fun v hv ↦ (Optimization.simplexLP_weak_duality hv hdual).trans_eq heq.symm⟩,
      ⟨hdual, fun p hp ↦ heq.symm.trans_le (Optimization.simplexLP_weak_duality hw hp)⟩⟩
  · rintro ⟨⟨hw, hmax⟩, ⟨hdual, hmin⟩⟩
    have hdual_eq : Optimization.simplexLPDualOptVal c A γ = α + ∑ t, β t * γ t := by
      rw [Optimization.simplexLPDualOptVal_def]
      exact le_antisymm (csInf_le (Optimization.bddBelow_image_simplexLPDualFeasible c A γ ⟨w, hw⟩)
          ⟨(α, β), hdual, rfl⟩)
        (le_csInf ((Optimization.simplexLPDualFeasible_nonempty c A).image _)
          fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hmin hp)
    have heq : ∑ k, w k * c k = α + ∑ t, β t * γ t := by
      rw [← Optimization.IsMaxOn.simplexLPOptVal_eq hw hmax,
        Optimization.simplexLPOptVal_eq_simplexLPDualOptVal c A γ ⟨w, hw⟩, hdual_eq]
    obtain ⟨h1, h2⟩ := (Optimization.simplexLP_complementary_slackness_iff hw hdual).mp heq
    refine ⟨hw, hdual, fun k ↦ ?_, fun t ↦ ?_⟩
    · by_cases hk : w k = 0
      · simp [hk]
      · have := h1 k hk; exact mul_eq_zero_of_right _ (by linarith)
    · by_cases ht : β t = 0
      · simp [ht]
      · have hcomm : (∑ k, w k * g t (a k)) = ∑ k, A t k * w k :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        have := h2 t ht; exact mul_eq_zero_of_right _ (by linarith)

/-- Exact single-level KKT reformulation of the master inner maximization
(`\label{appendix:master}`): when `𝒫(Ahat)` is nonempty, `φ(x, Ahat) ≤ b` if and only if there
exists a KKT triple `(w, α, β)` with objective value `∑ k, w k * f (a k) x ≤ b`. -/
theorem master_inner_kkt_reform_iff [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] {𝒜 : Set Ξ}
    {g : Fin T → Ξ → ℝ} {γ : Fin T → ℝ} {f : Ξ → X → ℝ} {x : X} {Ahat : Finset Ξ}
    (hA : (Ahat : Set Ξ) ⊆ 𝒜) {a : Fin N → Ξ} (hinj : Function.Injective a)
    (hrange : Set.range a = (Ahat : Set Ξ))
    (hne : (restrictedAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) Ahat).Nonempty)
    (b : ℝ) :
    restrictedWorstCase (Optimization.momentAmbiguitySet 𝒜 g γ) f x Ahat ≤ b ↔
      ∃ (w : Fin N → ℝ) (α : ℝ) (β : Fin T → ℝ),
        IsMasterInnerKKT g γ f a x w α β ∧ ∑ k, w k * f (a k) x ≤ b := by
  have hfeas := simplexLPFeasible_nonempty_of_restricted hA hinj hrange hne
  rw [restrictedWorstCase_eq_simplexLPOptVal hA hinj hrange]
  constructor
  · intro hle
    obtain ⟨w, hw, hmax⟩ := Optimization.exists_isMaxOn_simplexLP _ _ _ hfeas
    obtain ⟨⟨α, β⟩, hdual, hdual_le⟩ := (simplexLP_dual_attainment_iff hfeas
      (Optimization.simplexLPOptVal (fun k ↦ f (a k) x) (fun t k ↦ g t (a k)) γ)).mp le_rfl
    have hmin : IsMinOn (fun p : ℝ × (Fin T → ℝ) ↦ p.1 + ∑ t, p.2 t * γ t)
        (Optimization.simplexLPDualFeasible (fun k ↦ f (a k) x) (fun t k ↦ g t (a k))) (α, β) :=
      fun p hp ↦ hdual_le.trans ((Optimization.IsMaxOn.simplexLPOptVal_eq hw hmax).trans_le
        (Optimization.simplexLP_weak_duality hw hp))
    refine ⟨w, α, β, (master_inner_kkt_iff g γ f a x w α β).mpr ⟨⟨hw, hmax⟩, ⟨hdual, hmin⟩⟩, ?_⟩
    rwa [← Optimization.IsMaxOn.simplexLPOptVal_eq hw hmax]
  · rintro ⟨w, α, β, hkkt, hle⟩
    obtain ⟨⟨hw, hmax⟩, _⟩ := (master_inner_kkt_iff g γ f a x w α β).mp hkkt
    rwa [Optimization.IsMaxOn.simplexLPOptVal_eq hw hmax]

/-- Feasibility predicate for the scenario-reduction mixed-integer model
(`\label{appendix:scenario_reduction}`): probability weights `w` satisfying the moment constraints
and value equality `∑ w_k f(a_k, x) = Ωhat`, linked by binary indicators `y_k ∈ {0, 1}` with
`w_k ≤ y_k` on newly generated scenario indices `k ∈ Inew`. -/
def IsScenarioReductionFeasible (g : Fin T → Ξ → ℝ) (γ : Fin T → ℝ) (f : Ξ → X → ℝ)
    (a : Fin N → Ξ) (x : X) (Inew : Finset (Fin N)) (Ωhat : ℝ) (w y : Fin N → ℝ) : Prop :=
  w ∈ Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ ∧
    (∑ k, w k * f (a k) x = Ωhat) ∧ ∀ k ∈ Inew, (y k = 0 ∨ y k = 1) ∧ w k ≤ y k

lemma isScenarioReductionFeasible_def (g : Fin T → Ξ → ℝ) (γ : Fin T → ℝ) (f : Ξ → X → ℝ)
    (a : Fin N → Ξ) (x : X) (Inew : Finset (Fin N)) (Ωhat : ℝ) (w y : Fin N → ℝ) :
    IsScenarioReductionFeasible g γ f a x Inew Ωhat w y =
      (w ∈ Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ ∧
        (∑ k, w k * f (a k) x = Ωhat) ∧ ∀ k ∈ Inew, (y k = 0 ∨ y k = 1) ∧ w k ≤ y k) := rfl

@[simp, grind =] lemma isScenarioReductionFeasible_iff {g : Fin T → Ξ → ℝ} {γ : Fin T → ℝ}
    {f : Ξ → X → ℝ} {a : Fin N → Ξ} {x : X} {Inew : Finset (Fin N)} {Ωhat : ℝ} {w y : Fin N → ℝ} :
    IsScenarioReductionFeasible g γ f a x Inew Ωhat w y ↔
      w ∈ Optimization.simplexLPFeasible (fun t k ↦ g t (a k)) γ ∧
        (∑ k, w k * f (a k) x = Ωhat) ∧ ∀ k ∈ Inew, (y k = 0 ∨ y k = 1) ∧ w k ≤ y k := .rfl

/-- Retained scenario set after scenario reduction (`\label{appendix:scenario_reduction}`): all
existing scenarios (`k ∉ Inew`) together with the newly retained scenarios (`y k = 1`). -/
noncomputable def retainedScenarioFinset (a : Fin N → Ξ) (Inew : Finset (Fin N)) (y : Fin N → ℝ) :
    Finset Ξ := by
  classical exact (Finset.univ.filter fun k ↦ k ∉ Inew ∨ y k = 1).image a

lemma retainedScenarioFinset_def [DecidableEq Ξ] (a : Fin N → Ξ) (Inew : Finset (Fin N))
    (y : Fin N → ℝ) [DecidablePred fun k : Fin N ↦ k ∉ Inew ∨ y k = 1] :
    retainedScenarioFinset a Inew y =
      (Finset.univ.filter fun k ↦ k ∉ Inew ∨ y k = 1).image a := by
  classical ext ξ; simp [retainedScenarioFinset]

/-- Validity of the scenario-reduction model (`\label{appendix:scenario_reduction}`): any feasible
pair `(w, y)` yields a probability measure `μ = finiteProbMeasure a w` lying in the restricted
moment ambiguity set over `retainedScenarioFinset a Inew y` whose expectation equals `Ωhat` (hence
the restricted worst-case value over the reduced pool is at least `Ωhat`). -/
theorem scenarioReduction_preserves_value_and_feasibility [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {𝒜 : Set Ξ} {g : Fin T → Ξ → ℝ} {γ : Fin T → ℝ} {f : Ξ → X → ℝ}
    {a : Fin N → Ξ} (ha : ∀ k, a k ∈ 𝒜) {x : X} {Inew : Finset (Fin N)} {Ωhat : ℝ}
    {w y : Fin N → ℝ} (hfeas : IsScenarioReductionFeasible g γ f a x Inew Ωhat w y) :
    let μ := MeasureTheory.finiteProbMeasure a w
    let Ared := retainedScenarioFinset a Inew y
    μ ∈ restrictedAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) Ared ∧
      ∫ ξ, f ξ x ∂μ = Ωhat ∧
      Ωhat ≤ restrictedWorstCase (Optimization.momentAmbiguitySet 𝒜 g γ) f x Ared := by
  classical
  obtain ⟨⟨⟨hw_nn, hw_sum⟩, hmom⟩, hval, hlink⟩ := hfeas
  have hw : MeasureTheory.IsWeightVec w := ⟨hw_nn, hw_sum⟩
  let μ : Measure Ξ := MeasureTheory.finiteProbMeasure a w
  let Ared : Finset Ξ := retainedScenarioFinset a Inew y
  have hprob : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure a hw
  have hsupp_A : μ 𝒜ᶜ = 0 := by
    rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (ha k)), mul_zero]
  have hsupp_red : μ (Ared : Set Ξ)ᶜ = 0 := by
    rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∉ Inew ∨ y k = 1
    · have hmem : a k ∈ Ared :=
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
    · push Not at hk
      obtain ⟨hy01, hwy⟩ := hlink k hk.1
      have hw0 : w k = 0 := le_antisymm (hwy.trans_eq (hy01.resolve_right hk.2)) (hw_nn k)
      rw [hw0, ENNReal.ofReal_zero, zero_mul]
  have hμ_mem : μ ∈ restrictedAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) Ared := by
    refine ⟨⟨hprob, hsupp_A, fun t ↦ MeasureTheory.integrable_finiteProbMeasure a w (g t),
      fun t ↦ ?_⟩, hsupp_red⟩
    rw [MeasureTheory.integral_finiteProbMeasure a hw_nn (g t)]
    have hcomm : (∑ k, w k • g t (a k)) = ∑ k, g t (a k) * w k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [hcomm]; exact hmom t
  have hint_eq : ∫ ξ, f ξ x ∂μ = Ωhat := by
    rw [MeasureTheory.integral_finiteProbMeasure a hw_nn (fun ξ ↦ f ξ x)]
    simpa only [smul_eq_mul] using hval
  have hbdd : BddAbove ((fun ν ↦ ∫ ξ, f ξ x ∂ν) ''
      restrictedAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) Ared) :=
    bddAbove_image_integral_restrictedAmbiguitySet
      (fun _ hν ↦ (Optimization.mem_momentAmbiguitySet_iff.mp hν).1) f x Ared
  exact ⟨hμ_mem, hint_eq, hint_eq ▸ integral_le_worstCaseExp hbdd hμ_mem⟩

end MasterReformulations

/-! ### 5. Joint Non-Vacuity Witness for the BiCS Convergence Theorem -/

section NonVacuityWitness

/-- Joint non-vacuity witness for `IsBiCSRun` and `convergence_BiCS`: a two-constraint compact
moment-DRO problem on `𝒳 = [0, 2]`, `𝒜 = [0, 2]` with `f_m(a, x) = a * x`, `𝔼[a] ≤ 1`,
`b = ![1, 2]`, `obj(x) = -x`, and `ε = 1 / 2`, where iteration `0` violates row `0` (expanding
`{0} ↦ {0, 1}` while leaving row `1` at `{0}`) and iteration `1` terminates at the exact optimum
`x = 1`. -/
theorem exists_isBiCSRun_convergence_witness :
    let 𝒳 : Set ℝ := Set.Icc 0 2
    let 𝒜 : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 2
    let P : Fin 2 → Set (Measure ℝ) :=
      fun _ ↦ Optimization.momentAmbiguitySet (Set.Icc 0 2) (fun _ : Unit ↦ id) (fun _ ↦ 1)
    let f : Fin 2 → ℝ → ℝ → ℝ := fun _ a x ↦ a * x
    let b : Fin 2 → ℝ := ![1, 2]
    let obj : ℝ → ℝ := fun x ↦ -x
    let ε : ℝ := 1 / 2
    ∃ (A : ℕ → Fin 2 → Finset ℝ) (x : ℕ → ℝ) (Pstar : ℕ → Fin 2 → Measure ℝ)
      (tildeA : ℕ → Fin 2 → Finset ℝ) (C : Fin 2 → Set ℝ),
      0 < ε ∧ IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA ∧ IsCompact 𝒳 ∧
      (∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ f m p.1 p.2) (𝒜 m ×ˢ 𝒳)) ∧
      (∀ m, IsCompact (C m)) ∧ (∀ m, C m ⊆ 𝒜 m) ∧ (∀ k m, (tildeA k m : Set ℝ) ⊆ C m) ∧
      ¬ BiCSTerminatesAt f b ε x Pstar 0 ∧ BiCSTerminatesAt f b ε x Pstar 1 ∧
      IsEpsOptimal 𝒳 P f b obj ε (x 1) := by
  intro 𝒳 𝒜 P f b obj ε
  let A : ℕ → Fin 2 → Finset ℝ :=
    fun k m ↦ if k = 0 then {0} else if m = 0 then {0, 1} else {0}
  let x : ℕ → ℝ := fun k ↦ if k = 0 then 2 else 1
  let Pstar : ℕ → Fin 2 → Measure ℝ := fun _ _ ↦ Measure.dirac 1
  let tildeA : ℕ → Fin 2 → Finset ℝ := fun _ _ ↦ {1}
  let C : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 2
  have hdirac1 : ∀ m, Measure.dirac (1 : ℝ) ∈ P m := fun _ ↦
    Optimization.dirac_mem_momentAmbiguitySet_iff.mpr
      ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl⟩
  have hint_all : ∀ (m : Fin 2) (y : ℝ), ∀ μ ∈ P m, Integrable (fun a ↦ f m a y) μ := by
    intro _ y μ hμ
    have hmul : (fun a : ℝ ↦ a * y) = fun a ↦ y * id a := funext fun a ↦ mul_comm a y
    change Integrable (fun a : ℝ ↦ a * y) μ
    rw [hmul]; exact (hμ.2.2.1 ()).const_mul y
  have hle_y : ∀ (m : Fin 2) {y : ℝ} (hy : 0 ≤ y), ∀ μ ∈ P m, ∫ a, f m a y ∂μ ≤ y := by
    intro _ y hy μ hμ
    have hmul : (fun a : ℝ ↦ a * y) = fun a ↦ y * id a := funext fun a ↦ mul_comm a y
    change ∫ a, a * y ∂μ ≤ y
    rw [hmul, integral_const_mul]; nlinarith [hμ.2.2.2 ()]
  have hwc : ∀ (m : Fin 2) {y : ℝ} (hy : 0 ≤ y),
      BddAbove ((fun μ ↦ ∫ a, f m a y ∂μ) '' P m) ∧ worstCaseExp (P m) (f m) y = y := by
    intro m y hy
    have hbdd : BddAbove ((fun μ ↦ ∫ a, f m a y ∂μ) '' P m) :=
      ⟨y, by rintro _ ⟨μ, hμ, rfl⟩; exact hle_y m hy μ hμ⟩
    refine ⟨hbdd, le_antisymm (csSup_le ⟨_, ⟨_, hdirac1 m, rfl⟩⟩
      fun _ ⟨μ, hμ, hμv⟩ ↦ hμv ▸ hle_y m hy μ hμ) ?_⟩
    have hd : ∫ a, f m a y ∂Measure.dirac 1 = y := by simp [f]
    exact le_trans (le_of_eq hd.symm) (integral_le_worstCaseExp hbdd (hdirac1 m))
  have hmp0 : mpDroFeasible 𝒳 P (A 0) f b = Set.Icc 0 2 := by
    ext y; simp only [mem_mpDroFeasible_iff, 𝒳, A, ↓reduceIte]
    refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun m μ ⟨hμP, hsupp⟩ ↦ ⟨hint_all m y μ hμP, ?_⟩⟩⟩
    have hae : ∀ᵐ a ∂μ, f m a y = 0 := (ae_iff.mpr hsupp).mono fun a ha ↦ by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha; simp [f, ha]
    rw [integral_eq_zero_of_ae hae]
    rcases fin2_cases m with rfl | rfl <;> norm_num [b]
  have hmp_pos : ∀ k, k ≠ 0 → mpDroFeasible 𝒳 P (A k) f b = Set.Icc 0 1 := by
    intro k hk; ext y
    simp only [mem_mpDroFeasible_iff, 𝒳, A, hk, ↓reduceIte, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hy0, _⟩, hfeas⟩
      have h1mem : Measure.dirac (1 : ℝ) ∈ restrictedAmbiguitySet (P 0) {0, 1} :=
        ⟨hdirac1 0, by rw [Measure.dirac_apply, Set.indicator_of_notMem]; simp⟩
      have hle1 := (hfeas 0 (Measure.dirac 1) (by simpa using h1mem)).2
      simp only [f, integral_dirac, one_mul, b, Matrix.cons_val_zero] at hle1
      exact ⟨hy0, hle1⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨⟨hy0, by linarith⟩, fun m μ ⟨hμP, _⟩ ↦ ⟨hint_all m y μ hμP, ?_⟩⟩
      have hμ_le := hle_y m hy0 μ hμP
      rcases fin2_cases m with rfl | rfl <;>
        [simp only [b, Matrix.cons_val_zero];
          simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero]] <;> linarith
  have hrun : IsBiCSRun 𝒳 𝒜 P f b obj ε A x Pstar tildeA := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k m z hz; dsimp only [A] at hz
      split_ifs at hz <;> simp only [Finset.mem_coe, Finset.mem_singleton, Finset.mem_insert] at hz
      · subst hz; exact ⟨le_rfl, by norm_num⟩
      · rcases hz with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
      · subst hz; exact ⟨le_rfl, by norm_num⟩
    · intro k
      by_cases hk : k = 0
      · subst hk; rw [hmp0]
        refine ⟨⟨by simp [x], by simp [x]⟩, fun y hy ↦ ?_⟩
        change obj (x 0) ≤ obj y; simp only [x, obj, ↓reduceIte]; linarith [hy.2]
      · rw [hmp_pos k hk]
        refine ⟨⟨by simp [x, hk], by simp [x, hk]⟩, fun y hy ↦ ?_⟩
        change obj (x k) ≤ obj y; simp only [x, obj, hk, ↓reduceIte]; linarith [hy.2]
    · intro k m
      refine ⟨inferInstance, hdirac1 m, ?_, ?_⟩
      · intro z hz; simp only [tildeA, Finset.coe_singleton, Set.mem_singleton_iff] at hz
        subst hz; exact ⟨by norm_num, by norm_num⟩
      · dsimp [Pstar, tildeA]; rw [Measure.dirac_apply, Set.indicator_of_notMem]; simp
    · intro k m
      exact ⟨hint_all m (x k), (hwc m (by dsimp [x]; split_ifs <;> norm_num)).1⟩
    · intro k m
      rw [(hwc m (by dsimp [x]; split_ifs <;> norm_num)).2]
      simp only [Pstar, f, integral_dirac, one_mul, ε]
      constructor <;> linarith
    · intro k m; constructor
      · intro z hz; dsimp only [A] at hz ⊢
        by_cases hk : k = 0
        · subst hk; simp only [↓reduceIte, Nat.succ_ne_zero] at hz ⊢; split_ifs <;> simp_all
        · simp only [hk, Nat.succ_ne_zero, ↓reduceIte] at hz ⊢; exact hz
      · intro hviol
        simp only [Pstar, f, integral_dirac, one_mul, x, ε] at hviol
        by_cases hk : k = 0
        · subst hk
          rcases fin2_cases m with rfl | rfl
          · intro z hz; simp only [tildeA, Finset.mem_singleton] at hz; subst hz; simp [A]
          · simp only [↓reduceIte, b, Matrix.cons_val_one, Matrix.cons_val_zero] at hviol
            linarith
        · simp only [hk, ↓reduceIte] at hviol
          rcases fin2_cases m with rfl | rfl <;>
            [simp only [b, Matrix.cons_val_zero] at hviol;
              simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero] at hviol] <;> linarith
  have hnot0 : ¬ BiCSTerminatesAt f b ε x Pstar 0 := by
    rw [bicsTerminatesAt_iff]; push Not
    exact ⟨0, by simp [Pstar, f, x, b, ε]; norm_num⟩
  have hterm1 : BiCSTerminatesAt f b ε x Pstar 1 := fun m ↦ by
    rcases fin2_cases m with rfl | rfl <;> simp [Pstar, f, x, b, ε] <;> norm_num
  refine ⟨A, x, Pstar, tildeA, C, by norm_num [ε], hrun, isCompact_Icc,
    fun _ ↦ (continuous_fst.mul continuous_snd).continuousOn,
    fun _ ↦ isCompact_Icc, fun _ ↦ Subset.rfl, fun _ _ z hz ↦ ?_,
    hnot0, hterm1, bics_eps_optimal_of_terminates hrun hterm1⟩
  simp only [tildeA, Finset.coe_singleton, Set.mem_singleton_iff] at hz
  subst hz; exact ⟨by norm_num, by norm_num⟩

end NonVacuityWitness

end Papers.arxiv_2608_04123

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import PaperLib.Optimization.MomentDuality.RichterRogosinski
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_2608_04123.MomentRegularity

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences

/-!
# Subproblem Oracles: Light-Tail SP-O1 Reduction, PMP Farkas Ray, and SPCG Convergence

Lean 4 formalization of Section 3.4.2 ("Solving Subproblem", `\label{BiCS SP}`) and Section 3.4.3
("Computational Enhancements", `\label{sec:Enhancement}`) of Yiqi Tian and Bo Zeng, *A Primal
Perspective on Distributionally Robust Optimization: An Investigation on Modeling and Solution
Strategies*, `arXiv:2608.04123`.

## Main declarations

In namespace `Papers.«arxiv-2608.04123»`:
- **Light-tail domination (Assumption 2)**: `IsLightTailDominated`, `IsLightTailDominatedAt`,
  `isLightTailDominated_iff_exists_at`, `IsLightTailDominatedAt.isCompact_sublevel`.
- **Oracle 1 (SP-O1, `\label{prop:SP-O1}` & `\label{cor:SP-O1-oracle}`)**: `spO1Feasible`,
  `spO1Obj`, `spO1OptVal`, `finiteProbMeasure_mem_momentAmbiguitySet_of_spO1Feasible`,
  `prop_SP_O1`, `cor_SP_O1_oracle`, `cor_SP_O1_oracle_of_controlled_growth`,
  `cor_SP_O1_oracle_of_isMomentRegular`.
- **Oracle 2 PMP infeasibility (`\label{prop:PMP-infeasible}`)**: `pmpFeasible`, `pmpObj`,
  `pmpDualFeasible`, `pmpDualObj`, `pmp_weak_duality`, `IsPmpFarkasRay`, `farkasRayObj`,
  `exists_pmpFarkasRay_of_infeasible`, `not_pmpFeasible_iff_exists_pmpFarkasRay`,
  `pmp_infeasible_sup_pos`, `pmp_infeasible_augment_invalidates_ray`, `prop_PMP_infeasible`.
- **Oracle 2 bound identity, SPCG convergence (`\label{ConvergeProofSPCG}`), and exactness**:
  `spcgReducedCost`, `spcg_primal_dual_bounds`, `IsSpcgRun`, `spcg_eps_optimal_of_terminates`,
  `spcg_exact_of_zero_reducedCost`, `uniform_equicontinuous_on_isCompact`,
  `spcg_finite_termination`, `convergence_SPCG`.
- **Enhanced SPCG (Algorithm 3)**: `enhancedSpcgStop`, `enhancedSpcg_soundness`,
  `enhancedSpcg_stops_no_later`, `enhancedSpcg_firstStop_le`.
- **Intended-domain non-vacuity witnesses on `[0, ∞)`**: `sqrt_nonneg_lightTail_spO1_witness`,
  `sqrt_nonneg_spcg_and_farkas_witness`.

## Source correspondence

- `\label{assumption:light-tail}`: `IsLightTailDominated`, `IsLightTailDominatedAt`.
- `\label{SP-bilinear}`, `\label{prop:SP-O1}`: `spO1Feasible`, `spO1Obj`, `spO1OptVal`,
  `prop_SP_O1`.
- `\label{cor:SP-O1-oracle}`: `cor_SP_O1_oracle`, `cor_SP_O1_oracle_of_controlled_growth`,
  `cor_SP_O1_oracle_of_isMomentRegular`.
- `\label{SPCG}`, `\label{PricingMasterProblem}`, `\label{PricingMasterProblem-infeasible}`,
  `\label{prop:PMP-infeasible}`: `pmpFeasible`, `pmpDualFeasible`, `IsPmpFarkasRay`,
  `farkasRayObj`, `exists_pmpFarkasRay_of_infeasible`, `pmp_infeasible_sup_pos`,
  `pmp_infeasible_augment_invalidates_ray`, `prop_PMP_infeasible`.
- `\label{PricingSubProblem}`, `\label{ConvergeProofSPCG}`, Remark (Exactness):
  `spcgReducedCost`, `spcg_primal_dual_bounds`, `IsSpcgRun`, `spcg_eps_optimal_of_terminates`,
  `spcg_exact_of_zero_reducedCost`, `spcg_finite_termination`, `convergence_SPCG`.
- `\label{sec:Enhancement}`, `\label{EnhancedSPCG}`: `enhancedSpcgStop`,
  `enhancedSpcg_soundness`, `enhancedSpcg_stops_no_later`, `enhancedSpcg_firstStop_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2608_04123

/-! ### 1. Assumption 2: Light-Tail Domination -/

section LightTailDomination

/-- **Assumption 2 (Light-tail domination, `\label{assumption:light-tail}`)**: every moment
function `g t` is continuous on `𝒜`, and some nonnegative coercive moment `g t₀` strictly
dominates the tails of `|f · x|` (`x ∈ 𝒳`) and `|g t|` (`t ≠ t₀`). -/
def IsLightTailDominated {X E ι : Type*} [TopologicalSpace E]
    (𝒳 : Set X) (𝒜 : Set E) (g : ι → E → ℝ) (f : E → X → ℝ) : Prop :=
  (∀ t, ContinuousOn (g t) 𝒜) ∧ ∃ t₀ : ι, (∀ a ∈ 𝒜, 0 ≤ g t₀ a) ∧
    Tendsto (𝒜.domRestrict (g t₀)) (cocompact ↥𝒜) atTop ∧
    (∀ x ∈ 𝒳, Tendsto (fun a : ↥𝒜 ↦ |f a x| / g t₀ a) (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)) ∧
    ∀ t, t ≠ t₀ → Tendsto (fun a : ↥𝒜 ↦ |g t a| / g t₀ a) (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)

/-- Definitional equality for `Papers.«arxiv-2608.04123».IsLightTailDominated`. -/
lemma isLightTailDominated_def {X E ι : Type*} [TopologicalSpace E]
    (𝒳 : Set X) (𝒜 : Set E) (g : ι → E → ℝ) (f : E → X → ℝ) :
    IsLightTailDominated 𝒳 𝒜 g f = ((∀ t, ContinuousOn (g t) 𝒜) ∧ ∃ t₀ : ι, (∀ a ∈ 𝒜, 0 ≤ g t₀ a) ∧
      Tendsto (𝒜.domRestrict (g t₀)) (cocompact ↥𝒜) atTop ∧
      (∀ x ∈ 𝒳, Tendsto (fun a : ↥𝒜 ↦ |f a x| / g t₀ a) (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)) ∧
      ∀ t, t ≠ t₀ → Tendsto (fun a : ↥𝒜 ↦ |g t a| / g t₀ a)
        (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».IsLightTailDominated`. -/
@[simp, grind =] lemma isLightTailDominated_iff {X E ι : Type*} [TopologicalSpace E]
    {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {f : E → X → ℝ} :
    IsLightTailDominated 𝒳 𝒜 g f ↔ (∀ t, ContinuousOn (g t) 𝒜) ∧ ∃ t₀ : ι, (∀ a ∈ 𝒜, 0 ≤ g t₀ a) ∧
      Tendsto (𝒜.domRestrict (g t₀)) (cocompact ↥𝒜) atTop ∧
      (∀ x ∈ 𝒳, Tendsto (fun a : ↥𝒜 ↦ |f a x| / g t₀ a) (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)) ∧
      ∀ t, t ≠ t₀ → Tendsto (fun a : ↥𝒜 ↦ |g t a| / g t₀ a)
        (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0) := .rfl

/-- Light-tail domination witnessed by a named coercive moment index `t₀ : ι`
(`\label{assumption:light-tail}`). -/
def IsLightTailDominatedAt {X E ι : Type*} [TopologicalSpace E]
    (𝒳 : Set X) (𝒜 : Set E) (g : ι → E → ℝ) (f : E → X → ℝ) (t₀ : ι) : Prop :=
  (∀ t, ContinuousOn (g t) 𝒜) ∧ (∀ a ∈ 𝒜, 0 ≤ g t₀ a) ∧
    Tendsto (𝒜.domRestrict (g t₀)) (cocompact ↥𝒜) atTop ∧
    (∀ x ∈ 𝒳, Tendsto (fun a : ↥𝒜 ↦ |f a x| / g t₀ a) (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)) ∧
    ∀ t, t ≠ t₀ → Tendsto (fun a : ↥𝒜 ↦ |g t a| / g t₀ a) (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)

/-- Definitional equality for `Papers.«arxiv-2608.04123».IsLightTailDominatedAt`. -/
lemma isLightTailDominatedAt_def {X E ι : Type*} [TopologicalSpace E]
    (𝒳 : Set X) (𝒜 : Set E) (g : ι → E → ℝ) (f : E → X → ℝ) (t₀ : ι) :
    IsLightTailDominatedAt 𝒳 𝒜 g f t₀ = ((∀ t, ContinuousOn (g t) 𝒜) ∧ (∀ a ∈ 𝒜, 0 ≤ g t₀ a) ∧
      Tendsto (𝒜.domRestrict (g t₀)) (cocompact ↥𝒜) atTop ∧
      (∀ x ∈ 𝒳, Tendsto (fun a : ↥𝒜 ↦ |f a x| / g t₀ a) (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)) ∧
      ∀ t, t ≠ t₀ → Tendsto (fun a : ↥𝒜 ↦ |g t a| / g t₀ a)
        (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».IsLightTailDominatedAt`. -/
@[simp, grind =] lemma isLightTailDominatedAt_iff {X E ι : Type*} [TopologicalSpace E]
    {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {f : E → X → ℝ} {t₀ : ι} :
    IsLightTailDominatedAt 𝒳 𝒜 g f t₀ ↔ (∀ t, ContinuousOn (g t) 𝒜) ∧ (∀ a ∈ 𝒜, 0 ≤ g t₀ a) ∧
      Tendsto (𝒜.domRestrict (g t₀)) (cocompact ↥𝒜) atTop ∧
      (∀ x ∈ 𝒳, Tendsto (fun a : ↥𝒜 ↦ |f a x| / g t₀ a) (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0)) ∧
      ∀ t, t ≠ t₀ → Tendsto (fun a : ↥𝒜 ↦ |g t a| / g t₀ a)
        (comap (fun a : ↥𝒜 ↦ g t₀ a) atTop) (𝓝 0) := .rfl

/-- `IsLightTailDominatedAt` implies `IsLightTailDominated`. -/
lemma IsLightTailDominatedAt.isLightTailDominated {X E ι : Type*} [TopologicalSpace E]
    {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {f : E → X → ℝ} {t₀ : ι}
    (h : IsLightTailDominatedAt 𝒳 𝒜 g f t₀) : IsLightTailDominated 𝒳 𝒜 g f := ⟨h.1, t₀, h.2⟩

/-- `IsLightTailDominated` holds if and only if `IsLightTailDominatedAt` holds for some `t₀`. -/
theorem isLightTailDominated_iff_exists_at {X E ι : Type*} [TopologicalSpace E]
    {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {f : E → X → ℝ} :
    IsLightTailDominated 𝒳 𝒜 g f ↔ ∃ t₀, IsLightTailDominatedAt 𝒳 𝒜 g f t₀ :=
  ⟨fun ⟨hcont, t₀, h⟩ ↦ ⟨t₀, hcont, h⟩, fun ⟨_, h⟩ ↦ h.isLightTailDominated⟩

/-- Under `IsLightTailDominatedAt 𝒳 𝒜 g f t₀`, every sublevel `{a ∈ 𝒜 | g t₀ a ≤ R}` is compact. -/
theorem IsLightTailDominatedAt.isCompact_sublevel {X E ι : Type*} [TopologicalSpace E]
    {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {f : E → X → ℝ} {t₀ : ι}
    (h : IsLightTailDominatedAt 𝒳 𝒜 g f t₀) (R : ℝ) : IsCompact {a ∈ 𝒜 | g t₀ a ≤ R} :=
  Optimization.isCompact_sublevel_on_of_tendsto_cocompact (h.1 t₀).lowerSemicontinuousOn h.2.2.1 R

end LightTailDomination

/-! ### 2. Oracle 1 (SP-O1): Proposition 8 and Corollary 9 -/

section OracleOneSPO1

/-- Feasibility predicate for SP-O1 (`\eqref{SP-bilinear}`): `Fintype.card ι + 1` scenario slots in
`𝒜` and probability weights `P` satisfying all moment bounds. -/
def spO1Feasible {Ξ ι : Type*} [Fintype ι] (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (a : Fin (Fintype.card ι + 1) → Ξ) (P : Fin (Fintype.card ι + 1) → ℝ) : Prop :=
  (∀ i, a i ∈ 𝒜) ∧ (∀ i, 0 ≤ P i) ∧ (∑ i, P i = 1) ∧ ∀ t, ∑ i, P i * g t (a i) ≤ γ t

/-- Definitional equality for `Papers.«arxiv-2608.04123».spO1Feasible`. -/
lemma spO1Feasible_def {Ξ ι : Type*} [Fintype ι] (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (a : Fin (Fintype.card ι + 1) → Ξ) (P : Fin (Fintype.card ι + 1) → ℝ) :
    spO1Feasible 𝒜 g γ a P =
      ((∀ i, a i ∈ 𝒜) ∧ (∀ i, 0 ≤ P i) ∧ (∑ i, P i = 1) ∧ ∀ t, ∑ i, P i * g t (a i) ≤ γ t) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».spO1Feasible`. -/
@[simp, grind =] lemma spO1Feasible_iff {Ξ ι : Type*} [Fintype ι] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ}
    {γ : ι → ℝ} {a : Fin (Fintype.card ι + 1) → Ξ} {P : Fin (Fintype.card ι + 1) → ℝ} :
    spO1Feasible 𝒜 g γ a P ↔
      (∀ i, a i ∈ 𝒜) ∧ (∀ i, 0 ≤ P i) ∧ (∑ i, P i = 1) ∧ ∀ t, ∑ i, P i * g t (a i) ≤ γ t := .rfl

/-- The weights of a feasible SP-O1 tuple form a `MeasureTheory.IsWeightVec`. -/
lemma spO1Feasible.isWeightVec {Ξ ι : Type*} [Fintype ι] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {a : Fin (Fintype.card ι + 1) → Ξ} {P : Fin (Fintype.card ι + 1) → ℝ}
    (h : spO1Feasible 𝒜 g γ a P) : MeasureTheory.IsWeightVec P :=
  (MeasureTheory.isWeightVec_iff P).mpr ⟨h.2.1, h.2.2.1⟩

/-- Every feasible SP-O1 tuple induces a measure in `Optimization.momentAmbiguitySet 𝒜 g γ`. -/
theorem finiteProbMeasure_mem_momentAmbiguitySet_of_spO1Feasible {Ξ ι : Type*}
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] [Fintype ι]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {a : Fin (Fintype.card ι + 1) → Ξ} {P : Fin (Fintype.card ι + 1) → ℝ}
    (h : spO1Feasible 𝒜 g γ a P) :
    MeasureTheory.finiteProbMeasure a P ∈ Optimization.momentAmbiguitySet 𝒜 g γ :=
  (Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff h.1 h.isWeightVec).mpr h.2.2.2

/-- Objective value of SP-O1 (`\eqref{SP-bilinear}`) at `(a, P)` for decision `x`. -/
def spO1Obj {Ξ X ι : Type*} [Fintype ι] (f : Ξ → X → ℝ) (x : X)
    (a : Fin (Fintype.card ι + 1) → Ξ) (P : Fin (Fintype.card ι + 1) → ℝ) : ℝ :=
  ∑ i, P i * f (a i) x

/-- Definitional equality for `Papers.«arxiv-2608.04123».spO1Obj`. -/
lemma spO1Obj_def {Ξ X ι : Type*} [Fintype ι] (f : Ξ → X → ℝ) (x : X)
    (a : Fin (Fintype.card ι + 1) → Ξ) (P : Fin (Fintype.card ι + 1) → ℝ) :
    spO1Obj f x a P = ∑ i, P i * f (a i) x := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».spO1Obj`. -/
@[simp, grind =] lemma spO1Obj_apply {Ξ X ι : Type*} [Fintype ι] (f : Ξ → X → ℝ) (x : X)
    (a : Fin (Fintype.card ι + 1) → Ξ) (P : Fin (Fintype.card ι + 1) → ℝ) :
    spO1Obj f x a P = ∑ i, P i * f (a i) x := rfl

/-- The expectation of `f · x` under `finiteProbMeasure a P` equals `spO1Obj f x a P`. -/
theorem integral_finiteProbMeasure_eq_spO1Obj {Ξ X ι : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [Fintype ι] (f : Ξ → X → ℝ) (x : X)
    {a : Fin (Fintype.card ι + 1) → Ξ} {P : Fin (Fintype.card ι + 1) → ℝ} (hP : ∀ i, 0 ≤ P i) :
    ∫ ξ, f ξ x ∂MeasureTheory.finiteProbMeasure a P = spO1Obj f x a P := by
  rw [MeasureTheory.integral_finiteProbMeasure a hP (fun ξ ↦ f ξ x)]; simp [spO1Obj, smul_eq_mul]

/-- Optimal objective value `Ω^{O1}(x)` of SP-O1 (`\eqref{SP-bilinear}`). -/
noncomputable def spO1OptVal {Ξ X ι : Type*} [Fintype ι]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) (f : Ξ → X → ℝ) (x : X) : ℝ :=
  sSup ((fun p : (Fin (Fintype.card ι + 1) → Ξ) × (Fin (Fintype.card ι + 1) → ℝ) ↦
    spO1Obj f x p.1 p.2) '' {p | spO1Feasible 𝒜 g γ p.1 p.2})

/-- Definitional formula for `Papers.«arxiv-2608.04123».spO1OptVal`. -/
lemma spO1OptVal_def {Ξ X ι : Type*} [Fintype ι]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) (f : Ξ → X → ℝ) (x : X) :
    spO1OptVal 𝒜 g γ f x = sSup ((fun p : (Fin (Fintype.card ι + 1) → Ξ) ×
      (Fin (Fintype.card ι + 1) → ℝ) ↦ spO1Obj f x p.1 p.2) ''
        {p | spO1Feasible 𝒜 g γ p.1 p.2}) := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».spO1OptVal`. -/
@[simp, grind =] lemma spO1OptVal_apply {Ξ X ι : Type*} [Fintype ι]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) (f : Ξ → X → ℝ) (x : X) :
    spO1OptVal 𝒜 g γ f x = sSup ((fun p : (Fin (Fintype.card ι + 1) → Ξ) ×
      (Fin (Fintype.card ι + 1) → ℝ) ↦ spO1Obj f x p.1 p.2) ''
        {p | spO1Feasible 𝒜 g γ p.1 p.2}) := rfl

/-- **Exact SP-O1 finite-support reduction (`\label{prop:SP-O1}`)**: under Assumptions 1
(`IsMomentRegular`) and 2 (`IsLightTailDominated`), for any `x ∈ 𝒳` both the worst-case
expectation over
`Optimization.momentAmbiguitySet 𝒜 g γ` and SP-O1 are attained by a common feasible
`(Fintype.card ι + 1)`-atom tuple `(a*, P*)`, and `spO1OptVal 𝒜 g γ f x` equals the full
subproblem supremum. -/
theorem prop_SP_O1 {X E ι : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {γ : ι → ℝ} {f : E → X → ℝ}
    (hreg : IsMomentRegular 𝒳 𝒜 g γ f) (hlight : IsLightTailDominated 𝒳 𝒜 g f)
    {x : X} (hx : x ∈ 𝒳) :
    (∃ (a : Fin (Fintype.card ι + 1) → E) (P : Fin (Fintype.card ι + 1) → ℝ),
      spO1Feasible 𝒜 g γ a P ∧
      (∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, ∫ ξ, f ξ x ∂μ ≤ spO1Obj f x a P) ∧
      (∀ a' P', spO1Feasible 𝒜 g γ a' P' → spO1Obj f x a' P' ≤ spO1Obj f x a P) ∧
      spO1Obj f x a P =
        sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ)) ∧
    spO1OptVal 𝒜 g γ f x =
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) := by
  obtain ⟨hne, _, hclosed, husc, _, hgrowth⟩ := isMomentRegular_iff.mp hreg
  obtain ⟨β₀, β, _, hbound⟩ := hgrowth x hx
  obtain ⟨hg_cont, t₀, hg₀_nn, hg₀_coerc, hf_tend, hg_tend⟩ := isLightTailDominated_iff.mp hlight
  have hcomp : ∀ R : ℝ, IsCompact {a ∈ 𝒜 | g t₀ a ≤ R} :=
    Optimization.isCompact_sublevel_on_of_tendsto_cocompact
      (hg_cont t₀).lowerSemicontinuousOn hg₀_coerc
  have htail_g : ∀ t, t ≠ t₀ → ∀ η > 0, ∃ R : ℝ, ∀ a ∈ 𝒜, R < g t₀ a → |g t a| ≤ η * g t₀ a := by
    intro t ht η hη
    obtain ⟨R, hR⟩ := Optimization.forall_lt_imp_abs_le_mul_of_tendsto_div
      (h := fun a ↦ |g t a|) (hg_tend t ht) η hη
    exact ⟨R, fun a ha hgt ↦ by simpa [abs_abs] using hR a ha hgt⟩
  have htail_f : ∀ η > 0, ∃ R : ℝ, ∀ a ∈ 𝒜, R < g t₀ a → max (f a x) 0 ≤ η * g t₀ a := by
    intro η hη
    obtain ⟨R, hR⟩ := Optimization.forall_lt_imp_abs_le_mul_of_tendsto_div
      (h := fun a ↦ |f a x|) (hf_tend x hx) η hη
    exact ⟨R, fun a ha hgt ↦ max_le ((le_abs_self _).trans (by simpa [abs_abs] using hR a ha hgt))
      (mul_nonneg hη.le (hg₀_nn a ha))⟩
  obtain ⟨μStar, hμStar, hmax⟩ := Optimization.exists_isMaxOn_integral_momentAmbiguitySet_of_bound
    hclosed t₀ hg_cont hg₀_nn hcomp htail_g hne (husc x hx) hbound htail_f
  obtain ⟨a, P, ha, hP, hmem, hle⟩ :=
    Optimization.exists_finiteSupport_momentAmbiguitySet_le hμStar (hreg.integrable hx hμStar)
  have hfeas : spO1Feasible 𝒜 g γ a P :=
    ⟨ha, hP.nonneg, hP.sum_eq_one,
      (Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha hP).mp hmem⟩
  have hdom : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, ∫ ξ, f ξ x ∂μ ≤ spO1Obj f x a P :=
    fun μ hμ ↦ (hmax μ hμ).trans hle
  have hdom_o1 : ∀ a' P', spO1Feasible 𝒜 g γ a' P' → spO1Obj f x a' P' ≤ spO1Obj f x a P :=
    fun a' P' h' ↦ by
      rw [← integral_finiteProbMeasure_eq_spO1Obj f x h'.2.1]
      exact hdom _ (finiteProbMeasure_mem_momentAmbiguitySet_of_spO1Feasible h')
  have hbdd : BddAbove ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) :=
    ⟨spO1Obj f x a P, forall_mem_image.mpr hdom⟩
  have hsSup_eq : spO1Obj f x a P =
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) :=
    le_antisymm (by
        rw [← integral_finiteProbMeasure_eq_spO1Obj f x hfeas.2.1]
        exact le_csSup hbdd ⟨MeasureTheory.finiteProbMeasure a P, hmem, rfl⟩)
      (csSup_le (hne.image _) (forall_mem_image.mpr hdom))
  have hspO1_eq : spO1OptVal 𝒜 g γ f x = spO1Obj f x a P := by
    rw [spO1OptVal_apply]
    have hbdd_o1 : BddAbove ((fun p : (Fin (Fintype.card ι + 1) → E) ×
        (Fin (Fintype.card ι + 1) → ℝ) ↦ spO1Obj f x p.1 p.2) ''
        {p | spO1Feasible 𝒜 g γ p.1 p.2}) :=
      ⟨spO1Obj f x a P, by rintro _ ⟨⟨a', P'⟩, h', rfl⟩; exact hdom_o1 a' P' h'⟩
    exact le_antisymm (csSup_le ⟨_, ⟨(a, P), hfeas, rfl⟩⟩ (by
      rintro _ ⟨⟨a', P'⟩, h', rfl⟩; exact hdom_o1 a' P' h')) (le_csSup hbdd_o1 ⟨(a, P), hfeas, rfl⟩)
  exact ⟨⟨a, P, hfeas, hdom, hdom_o1, hsSup_eq⟩, hspO1_eq.trans hsSup_eq⟩

/-- **SP-O1 as an `ε / 2`-optimal oracle (`\label{cor:SP-O1-oracle}`)**: whenever
`Optimization.momentAmbiguitySet 𝒜 g γ` is nonempty, `f · x` is integrable against every
feasible measure, and the worst-case expectation
`Ω*` is finite (`BddAbove`), for every `ε > 0` SP-O1 admits a feasible `(Fintype.card ι + 1)`-atom
solution within `ε / 2` of `Ω*`. -/
theorem cor_SP_O1_oracle {Ξ X ι : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    [Fintype ι] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {f : Ξ → X → ℝ} {x : X}
    (hne : (Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty)
    (hf_int : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun a ↦ f a x) μ)
    (hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Fin (Fintype.card ι + 1) → Ξ) (P : Fin (Fintype.card ι + 1) → ℝ),
      spO1Feasible 𝒜 g γ a P ∧
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) - ε / 2 ≤
        spO1Obj f x a P ∧
      spO1Obj f x a P ≤
        sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) := by
  set Ω := sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ)
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hμ_gt⟩ :=
    exists_lt_of_lt_csSup (hne.image _) (sub_lt_self Ω (half_pos hε))
  obtain ⟨a, P, ha, hP, hmem, hle⟩ :=
    Optimization.exists_finiteSupport_momentAmbiguitySet_le hμ (hf_int μ hμ)
  have hfeas : spO1Feasible 𝒜 g γ a P :=
    ⟨ha, hP.nonneg, hP.sum_eq_one,
      (Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha hP).mp hmem⟩
  refine ⟨a, P, hfeas, hμ_gt.le.trans hle, ?_⟩
  rw [← integral_finiteProbMeasure_eq_spO1Obj f x hfeas.2.1]
  exact le_csSup hbdd ⟨MeasureTheory.finiteProbMeasure a P, hmem, rfl⟩

/-- SP-O1 `ε / 2`-optimal oracle (`\label{cor:SP-O1-oracle}`) under Assumption 1(ii) controlled
growth on closed
`𝒜` with upper semicontinuous `f · x`. -/
theorem cor_SP_O1_oracle_of_controlled_growth {E X ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass E] [Fintype ι]
    {𝒜 : Set E} {g : ι → E → ℝ} {γ : ι → ℝ} {f : E → X → ℝ} {x : X}
    (hne : (Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty) (hclosed : IsClosed 𝒜)
    (husc : UpperSemicontinuousOn (fun a ↦ f a x) 𝒜)
    (hgrowth : ∃ (β₀ : ℝ) (β : ι → ℝ), (∀ t, 0 ≤ β t) ∧ ∀ a ∈ 𝒜, |f a x| ≤ β₀ + ∑ t, β t * |g t a|)
    (hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Fin (Fintype.card ι + 1) → E) (P : Fin (Fintype.card ι + 1) → ℝ),
      spO1Feasible 𝒜 g γ a P ∧
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) - ε / 2 ≤
        spO1Obj f x a P ∧
      spO1Obj f x a P ≤
        sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) :=
  let ⟨_, _, _, hbound⟩ := hgrowth
  cor_SP_O1_oracle hne (fun _ hμ ↦ Optimization.integrable_of_abs_le_add_sum hclosed husc hbound hμ)
    hbdd hε

/-- SP-O1 `ε / 2`-optimal oracle (`\label{cor:SP-O1-oracle}`) directly under `IsMomentRegular`. -/
theorem cor_SP_O1_oracle_of_isMomentRegular {E X ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass E] [Fintype ι]
    {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {γ : ι → ℝ} {f : E → X → ℝ}
    (hreg : IsMomentRegular 𝒳 𝒜 g γ f) {x : X} (hx : x ∈ 𝒳)
    (hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Fin (Fintype.card ι + 1) → E) (P : Fin (Fintype.card ι + 1) → ℝ),
      spO1Feasible 𝒜 g γ a P ∧
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) - ε / 2 ≤
        spO1Obj f x a P ∧
      spO1Obj f x a P ≤
        sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) :=
  cor_SP_O1_oracle hreg.1 (fun _ hμ ↦ hreg.integrable hx hμ) hbdd hε

end OracleOneSPO1

/-! ### 3. Oracle 2 (SPCG): Finite PMP, Dual Farkas Ray, and Proposition 10 -/

section OracleTwoPMPInfeasible

/-- Feasibility predicate for the Pricing Master Problem (PMP, `\eqref{PricingMasterProblem}`)
over a finite scenario pool `a : κ → Ξ`. -/
def pmpFeasible {Ξ ι κ : Type*} [Fintype κ] (a : κ → Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (P : κ → ℝ) : Prop :=
  (∀ k, 0 ≤ P k) ∧ (∑ k, P k = 1) ∧ ∀ t, ∑ k, P k * g t (a k) ≤ γ t

/-- Definitional equality for `Papers.«arxiv-2608.04123».pmpFeasible`. -/
lemma pmpFeasible_def {Ξ ι κ : Type*} [Fintype κ] (a : κ → Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (P : κ → ℝ) :
    pmpFeasible a g γ P = ((∀ k, 0 ≤ P k) ∧ (∑ k, P k = 1) ∧ ∀ t, ∑ k, P k * g t (a k) ≤ γ t) :=
  rfl

/-- Characterization of `Papers.«arxiv-2608.04123».pmpFeasible`. -/
@[simp, grind =] lemma pmpFeasible_iff {Ξ ι κ : Type*} [Fintype κ] {a : κ → Ξ} {g : ι → Ξ → ℝ}
    {γ : ι → ℝ} {P : κ → ℝ} :
    pmpFeasible a g γ P ↔ (∀ k, 0 ≤ P k) ∧ (∑ k, P k = 1) ∧ ∀ t, ∑ k, P k * g t (a k) ≤ γ t := .rfl

/-- Feasible PMP weights form a `MeasureTheory.IsWeightVec`. -/
lemma pmpFeasible.isWeightVec {Ξ ι κ : Type*} [Fintype κ] {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {P : κ → ℝ} (h : pmpFeasible a g γ P) : MeasureTheory.IsWeightVec P :=
  (MeasureTheory.isWeightVec_iff P).mpr ⟨h.1, h.2.1⟩

/-- Every feasible PMP solution on a pool `a : κ → Ξ` inside `𝒜` induces a probability measure in
`Optimization.momentAmbiguitySet 𝒜 g γ`. -/
theorem finiteProbMeasure_mem_momentAmbiguitySet_of_pmpFeasible {Ξ ι κ : Type*}
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] [Fintype κ] {𝒜 : Set Ξ} {a : κ → Ξ}
    {g : ι → Ξ → ℝ} {γ : ι → ℝ} {P : κ → ℝ} (ha : ∀ k, a k ∈ 𝒜) (hP : pmpFeasible a g γ P) :
    MeasureTheory.finiteProbMeasure a P ∈ Optimization.momentAmbiguitySet 𝒜 g γ :=
  (Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha hP.isWeightVec).mpr hP.2.2

/-- Primal objective of the Pricing Master Problem (`\eqref{PMP-objective}`). -/
def pmpObj {Ξ X κ : Type*} [Fintype κ] (a : κ → Ξ) (f : Ξ → X → ℝ) (x : X) (P : κ → ℝ) : ℝ :=
  ∑ k, P k * f (a k) x

/-- Definitional equality for `Papers.«arxiv-2608.04123».pmpObj`. -/
lemma pmpObj_def {Ξ X κ : Type*} [Fintype κ] (a : κ → Ξ) (f : Ξ → X → ℝ) (x : X) (P : κ → ℝ) :
    pmpObj a f x P = ∑ k, P k * f (a k) x := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».pmpObj`. -/
@[simp, grind =] lemma pmpObj_apply {Ξ X κ : Type*} [Fintype κ] (a : κ → Ξ) (f : Ξ → X → ℝ)
    (x : X) (P : κ → ℝ) : pmpObj a f x P = ∑ k, P k * f (a k) x := rfl

/-- Expectation of `f · x` under `finiteProbMeasure a P` equals `pmpObj a f x P`. -/
theorem integral_finiteProbMeasure_eq_pmpObj {Ξ X κ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [Fintype κ] (a : κ → Ξ) (f : Ξ → X → ℝ) (x : X)
    {P : κ → ℝ} (hP : ∀ k, 0 ≤ P k) :
    ∫ ξ, f ξ x ∂MeasureTheory.finiteProbMeasure a P = pmpObj a f x P := by
  rw [MeasureTheory.integral_finiteProbMeasure a hP (fun ξ ↦ f ξ x)]; simp [pmpObj, smul_eq_mul]

/-- Dual feasibility for the restricted PMP (`\eqref{PricingMasterProblem}`): `β ≥ 0` and
`f (a k) x ≤ α + ∑ t, β t * g t (a k)` for every column `k`. -/
def pmpDualFeasible {Ξ X ι κ : Type*} [Fintype ι] (a : κ → Ξ) (g : ι → Ξ → ℝ)
    (f : Ξ → X → ℝ) (x : X) (α : ℝ) (β : ι → ℝ) : Prop :=
  (∀ t, 0 ≤ β t) ∧ ∀ k, f (a k) x ≤ α + ∑ t, β t * g t (a k)

/-- Definitional equality for `Papers.«arxiv-2608.04123».pmpDualFeasible`. -/
lemma pmpDualFeasible_def {Ξ X ι κ : Type*} [Fintype ι] (a : κ → Ξ) (g : ι → Ξ → ℝ)
    (f : Ξ → X → ℝ) (x : X) (α : ℝ) (β : ι → ℝ) :
    pmpDualFeasible a g f x α β = ((∀ t, 0 ≤ β t) ∧ ∀ k, f (a k) x ≤ α + ∑ t, β t * g t (a k)) :=
  rfl

/-- Characterization of `Papers.«arxiv-2608.04123».pmpDualFeasible`. -/
@[simp, grind =] lemma pmpDualFeasible_iff {Ξ X ι κ : Type*} [Fintype ι] {a : κ → Ξ}
    {g : ι → Ξ → ℝ} {f : Ξ → X → ℝ} {x : X} {α : ℝ} {β : ι → ℝ} :
    pmpDualFeasible a g f x α β ↔ (∀ t, 0 ≤ β t) ∧ ∀ k, f (a k) x ≤ α + ∑ t, β t * g t (a k) :=
  .rfl

/-- Dual objective of the restricted PMP (`α + ∑ t, β t * γ t`). -/
def pmpDualObj {ι : Type*} [Fintype ι] (α : ℝ) (β : ι → ℝ) (γ : ι → ℝ) : ℝ :=
  α + ∑ t, β t * γ t

/-- Definitional equality for `Papers.«arxiv-2608.04123».pmpDualObj`. -/
lemma pmpDualObj_def {ι : Type*} [Fintype ι] (α : ℝ) (β : ι → ℝ) (γ : ι → ℝ) :
    pmpDualObj α β γ = α + ∑ t, β t * γ t := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».pmpDualObj`. -/
@[simp, grind =] lemma pmpDualObj_apply {ι : Type*} [Fintype ι] (α : ℝ) (β : ι → ℝ) (γ : ι → ℝ) :
    pmpDualObj α β γ = α + ∑ t, β t * γ t := rfl

/-- Weak duality for the finite Pricing Master Problem. -/
theorem pmp_weak_duality {Ξ X ι κ : Type*} [Fintype ι] [Fintype κ] {a : κ → Ξ}
    {g : ι → Ξ → ℝ} {γ : ι → ℝ} {f : Ξ → X → ℝ} {x : X} {P : κ → ℝ} {α : ℝ} {β : ι → ℝ}
    (hP : pmpFeasible a g γ P) (hdual : pmpDualFeasible a g f x α β) :
    pmpObj a f x P ≤ pmpDualObj α β γ := by
  calc pmpObj a f x P
      ≤ ∑ k, P k * (α + ∑ t, β t * g t (a k)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdual.2 k) (hP.1 k)
    _ = (∑ k, P k) * α + ∑ t, β t * (∑ k, P k * g t (a k)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ α + ∑ t, β t * γ t := by
        rw [hP.2.1, one_mul]
        exact add_le_add_right
          (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hP.2.2 t) (hdual.1 t)) α

/-- Dual Farkas ray certifying infeasibility of the restricted PMP (`\eqref{eq:ray_cols}`,
`\eqref{eq:ray_rhs}`). -/
def IsPmpFarkasRay {Ξ ι κ : Type*} [Fintype ι] (a : κ → Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (α : ℝ) (β : ι → ℝ) : Prop :=
  (∀ t, 0 ≤ β t) ∧ (∀ k, 0 ≤ α + ∑ t, β t * g t (a k)) ∧ α + ∑ t, β t * γ t < 0

/-- Definitional equality for `Papers.«arxiv-2608.04123».IsPmpFarkasRay`. -/
lemma isPmpFarkasRay_def {Ξ ι κ : Type*} [Fintype ι] (a : κ → Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (α : ℝ) (β : ι → ℝ) :
    IsPmpFarkasRay a g γ α β =
      ((∀ t, 0 ≤ β t) ∧ (∀ k, 0 ≤ α + ∑ t, β t * g t (a k)) ∧ α + ∑ t, β t * γ t < 0) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».IsPmpFarkasRay`. -/
@[simp, grind =] lemma isPmpFarkasRay_iff {Ξ ι κ : Type*} [Fintype ι] {a : κ → Ξ}
    {g : ι → Ξ → ℝ} {γ : ι → ℝ} {α : ℝ} {β : ι → ℝ} :
    IsPmpFarkasRay a g γ α β ↔
      (∀ t, 0 ≤ β t) ∧ (∀ k, 0 ≤ α + ∑ t, β t * g t (a k)) ∧ α + ∑ t, β t * γ t < 0 := .rfl

/-- Every PMP Farkas ray is nonzero (`(α, β) ≠ (0, 0)`). -/
lemma IsPmpFarkasRay.ne_zero {Ξ ι κ : Type*} [Fintype ι] {a : κ → Ξ} {g : ι → Ξ → ℝ}
    {γ : ι → ℝ} {α : ℝ} {β : ι → ℝ} (h : IsPmpFarkasRay a g γ α β) : (α, β) ≠ (0, 0) := by
  intro h0; rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; have hlt := h.2.2; simp at hlt

/-- Ray pricing objective in `\eqref{PricingMasterProblem-infeasible}`:
`a' ↦ -α - ∑ t, β t * g t a'`. -/
def farkasRayObj {Ξ ι : Type*} [Fintype ι] (α : ℝ) (β : ι → ℝ) (g : ι → Ξ → ℝ) (a' : Ξ) : ℝ :=
  -α - ∑ t, β t * g t a'

/-- Definitional equality for `Papers.«arxiv-2608.04123».farkasRayObj`. -/
lemma farkasRayObj_def {Ξ ι : Type*} [Fintype ι] (α : ℝ) (β : ι → ℝ) (g : ι → Ξ → ℝ) (a' : Ξ) :
    farkasRayObj α β g a' = -α - ∑ t, β t * g t a' := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».farkasRayObj`. -/
@[simp, grind =] lemma farkasRayObj_apply {Ξ ι : Type*} [Fintype ι] (α : ℝ) (β : ι → ℝ)
    (g : ι → Ξ → ℝ) (a' : Ξ) : farkasRayObj α β g a' = -α - ∑ t, β t * g t a' := rfl

/-- **Farkas certificate for an infeasible restricted PMP** (`\label{prop:PMP-infeasible}`): if the
restricted PMP over `a : κ → Ξ` has no feasible weight vector, then there exists a dual Farkas ray
`(α, β)` satisfying `\eqref{eq:ray_cols}`–`\eqref{eq:ray_rhs}`. -/
theorem exists_pmpFarkasRay_of_infeasible {Ξ ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} (hinfeas : ¬ ∃ P, pmpFeasible a g γ P) :
    ∃ α β, IsPmpFarkasRay a g γ α β := by
  classical
  let D : Matrix (κ ⊕ Unit ⊕ Unit ⊕ ι) κ ℝ := Matrix.of fun row j ↦ match row with
    | Sum.inl k => if j = k then -1 else 0
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => -1
    | Sum.inr (Sum.inr (Sum.inr t)) => g t (a j)
  let d : (κ ⊕ Unit ⊕ Unit ⊕ ι) → ℝ := fun row ↦ match row with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr (Sum.inl ())) => -1
    | Sum.inr (Sum.inr (Sum.inr t)) => γ t
  have hno : ¬ ∃ P : κ → ℝ, D *ᵥ P ≤ d := by
    rintro ⟨P, hP⟩; apply hinfeas; refine ⟨P, fun k ↦ ?_, ?_, fun t ↦ ?_⟩
    · simpa [D, d, Matrix.mulVec, dotProduct, ite_mul] using hP (Sum.inl k)
    · have h1 := hP (Sum.inr (Sum.inl ()))
      have h2 := hP (Sum.inr (Sum.inr (Sum.inl ())))
      simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, neg_mul,
        Finset.sum_neg_distrib, neg_le_neg_iff] at h1 h2
      exact le_antisymm h1 h2
    · simpa [D, d, Matrix.mulVec, dotProduct, mul_comm] using hP (Sum.inr (Sum.inr (Sum.inr t)))
  have hex : ∃ w : (κ ⊕ Unit ⊕ Unit ⊕ ι) → ℝ, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0 := by
    by_contra hnone; exact hno ((D.exists_mulVec_le_iff_not_exists_dual d).mpr hnone)
  obtain ⟨w, hw, hDw, hwd⟩ := hex
  let u : κ → ℝ := fun k ↦ w (Sum.inl k)
  let s₁ : ℝ := w (Sum.inr (Sum.inl ()))
  let s₂ : ℝ := w (Sum.inr (Sum.inr (Sum.inl ())))
  let β : ι → ℝ := fun t ↦ w (Sum.inr (Sum.inr (Sum.inr t)))
  refine ⟨s₁ - s₂, β, fun t ↦ hw (Sum.inr (Sum.inr (Sum.inr t))), fun k ↦ ?_, ?_⟩
  · have hk := congrFun hDw k
    simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Pi.zero_apply] at hk
    have hsum_k : (∑ x : κ, (if k = x then (-1 : ℝ) else 0) * w (Sum.inl x)) = -u k := by
      simp [u, ite_mul, Finset.sum_ite_eq]
    rw [hsum_k] at hk
    have hcomm : (∑ t : ι, g t (a k) * β t) = ∑ t : ι, β t * g t (a k) :=
      Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    have huk : 0 ≤ u k := hw (Sum.inl k)
    change -u k + (1 * s₁ + (-1 * s₂ + ∑ t : ι, g t (a k) * β t)) = 0 at hk
    linarith
  · simp only [d, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, mul_zero,
      Finset.sum_const_zero, zero_add, mul_one, mul_neg] at hwd
    change s₁ + (-s₂ + ∑ t : ι, β t * γ t) < 0 at hwd
    linarith

/-- Full Farkas alternative for restricted PMP feasibility. -/
theorem not_pmpFeasible_iff_exists_pmpFarkasRay {Ξ ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) :
    (¬ ∃ P, pmpFeasible a g γ P) ↔ ∃ α β, IsPmpFarkasRay a g γ α β := by
  refine ⟨exists_pmpFarkasRay_of_infeasible, ?_⟩
  rintro ⟨α, β, hβ, hcol, hrhs⟩ ⟨P, hP_nn, hP_sum, hP_mom⟩
  have h1 : 0 ≤ ∑ k, P k * (α + ∑ t, β t * g t (a k)) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP_nn k) (hcol k)
  have h2 : ∑ k, P k * (α + ∑ t, β t * g t (a k)) = α + ∑ t, β t * (∑ k, P k * g t (a k)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum, one_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : ∑ t, β t * (∑ k, P k * g t (a k)) ≤ ∑ t, β t * γ t :=
    Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hP_mom t) (hβ t)
  linarith

/-- If `Optimization.momentAmbiguitySet 𝒜 g γ` is nonempty and `(α, β)` is a PMP Farkas ray, then
some scenario `a' ∈ 𝒜` has strictly positive ray objective `0 < farkasRayObj α β g a'`. -/
theorem pmp_infeasible_exists_pos {Ξ ι κ : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {𝒜 : Set Ξ} {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {α : ℝ} {β : ι → ℝ}
    (hne : (Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty)
    (hray : IsPmpFarkasRay a g γ α β) : ∃ a' ∈ 𝒜, 0 < farkasRayObj α β g a' := by
  by_contra hno; push Not at hno
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨hprob, hsupp, hg_int, hg_le⟩ := Optimization.mem_momentAmbiguitySet_iff.mp hμ
  have hint_sum : Integrable (fun ξ ↦ ∑ t, β t * g t ξ) μ :=
    integrable_finsetSum _ fun t _ ↦ (hg_int t).const_mul (β t)
  have hae : ∀ᵐ ξ ∂μ, 0 ≤ α + ∑ t, β t * g t ξ := (ae_iff.mpr hsupp).mono fun ξ hξ ↦ by
    have hle := hno ξ hξ; rw [farkasRayObj_apply] at hle; linarith
  have h0_le : 0 ≤ ∫ ξ, (α + ∑ t, β t * g t ξ) ∂μ := integral_nonneg_of_ae hae
  have hval : ∫ ξ, (α + ∑ t, β t * g t ξ) ∂μ = α + ∑ t, β t * ∫ ξ, g t ξ ∂μ := by
    rw [integral_add (integrable_const α) hint_sum, integral_const, smul_eq_mul, probReal_univ,
      one_mul, integral_finsetSum _ fun t _ ↦ (hg_int t).const_mul (β t)]
    simp_rw [integral_const_mul]
  have hle_rhs : ∑ t, β t * ∫ ξ, g t ξ ∂μ ≤ ∑ t, β t * γ t :=
    Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hg_le t) (hray.1 t)
  linarith [hray.2.2]

/-- Strictly positive extended-real supremum `v_m^* > 0` in
`\eqref{PricingMasterProblem-infeasible}` (handling both finite and `+∞` suprema). -/
theorem pmp_infeasible_sup_pos {Ξ ι κ : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {𝒜 : Set Ξ} {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {α : ℝ} {β : ι → ℝ}
    (hne : (Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty) (hray : IsPmpFarkasRay a g γ α β) :
    (0 : EReal) < sSup ((fun ξ ↦ (farkasRayObj α β g ξ : EReal)) '' 𝒜) :=
  let ⟨a', ha', hpos⟩ := pmp_infeasible_exists_pos hne hray
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hpos) (le_sSup ⟨a', ha', rfl⟩)

/-- Real `sSup` variant of `pmp_infeasible_sup_pos` when `farkasRayObj α β g '' 𝒜` is bounded
above. -/
theorem pmp_infeasible_real_sSup_pos {Ξ ι κ : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {𝒜 : Set Ξ} {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {α : ℝ} {β : ι → ℝ}
    (hne : (Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty) (hray : IsPmpFarkasRay a g γ α β)
    (hbdd : BddAbove (farkasRayObj α β g '' 𝒜)) : 0 < sSup (farkasRayObj α β g '' 𝒜) :=
  let ⟨a', ha', hpos⟩ := pmp_infeasible_exists_pos hne hray
  lt_of_lt_of_le hpos (le_csSup hbdd ⟨a', ha', rfl⟩)

/-- Augmenting the restricted PMP pool with any scenario `a'` satisfying
`0 < farkasRayObj α β g a'` invalidates the dual Farkas ray `(α, β)`. -/
theorem pmp_infeasible_augment_invalidates_ray {Ξ ι κ' : Type*} [Fintype ι]
    {aExt : κ' → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {α : ℝ} {β : ι → ℝ} {a' : Ξ}
    (hpos : 0 < farkasRayObj α β g a') (hmem : ∃ k', aExt k' = a') :
    ¬ IsPmpFarkasRay aExt g γ α β := by
  intro hray; obtain ⟨k', hk'⟩ := hmem
  have hcol := hray.2.1 k'; rw [hk'] at hcol; rw [farkasRayObj_apply] at hpos; linarith

/-- **PMP Infeasibility (`\label{prop:PMP-infeasible}`)**: when the ambiguity set
is nonempty and the restricted PMP on `a` is infeasible, there exists a dual Farkas ray `(α, β)`
whose pricing supremum is strictly positive, and adding any strictly positive scenario `a' ∈ 𝒜`
invalidates `(α, β)` on the augmented pool `Option.elim' a' a`. -/
theorem prop_PMP_infeasible {Ξ ι κ : Type*} [MeasurableSpace Ξ] [Fintype ι] [Fintype κ]
    {𝒜 : Set Ξ} {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    (hne : (Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty)
    (hinfeas : ¬ ∃ P, pmpFeasible a g γ P) :
    ∃ α β, IsPmpFarkasRay a g γ α β ∧
      (0 : EReal) < sSup ((fun ξ ↦ (farkasRayObj α β g ξ : EReal)) '' 𝒜) ∧
      (∃ a' ∈ 𝒜, 0 < farkasRayObj α β g a') ∧
      ∀ a' ∈ 𝒜, 0 < farkasRayObj α β g a' → ¬ IsPmpFarkasRay (Option.elim' a' a) g γ α β := by
  obtain ⟨α, β, hray⟩ := exists_pmpFarkasRay_of_infeasible hinfeas
  exact ⟨α, β, hray, pmp_infeasible_sup_pos hne hray, pmp_infeasible_exists_pos hne hray,
    fun _ _ hpos ↦ pmp_infeasible_augment_invalidates_ray hpos ⟨none, rfl⟩⟩

end OracleTwoPMPInfeasible

/-! ### 4. Oracle 2 (SPCG): Bound Identity, Theorem 11, and Exactness -/

section OracleTwoSPCGConvergence

/-- Reduced cost function `ρ(a) = f(a, x) - α - ∑ t, β t * g t a` in Algorithm 2 (`SPCG`) and
the SPCG convergence theorem (`\label{ConvergeProofSPCG}`). -/
def spcgReducedCost {Ξ X ι : Type*} [Fintype ι] (f : Ξ → X → ℝ) (x : X) (g : ι → Ξ → ℝ)
    (α : ℝ) (β : ι → ℝ) (a : Ξ) : ℝ := f a x - α - ∑ t, β t * g t a

/-- Definitional equality for `Papers.«arxiv-2608.04123».spcgReducedCost`. -/
lemma spcgReducedCost_def {Ξ X ι : Type*} [Fintype ι] (f : Ξ → X → ℝ) (x : X) (g : ι → Ξ → ℝ)
    (α : ℝ) (β : ι → ℝ) (a : Ξ) :
    spcgReducedCost f x g α β a = f a x - α - ∑ t, β t * g t a := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».spcgReducedCost`. -/
@[simp, grind =] lemma spcgReducedCost_apply {Ξ X ι : Type*} [Fintype ι] (f : Ξ → X → ℝ) (x : X)
    (g : ι → Ξ → ℝ) (α : ℝ) (β : ι → ℝ) (a : Ξ) :
    spcgReducedCost f x g α β a = f a x - α - ∑ t, β t * g t a := rfl

/-- **SPCG primal–dual bound identity** (`main.tex`, lines 1004–1013): given a primal–dual optimal
PMP pair `(P, α, β)` on finite pool `a : κ → Ξ` in `𝒜` and an upper bound `π` on the reduced cost
over `𝒜`, the worst-case expectation `Ω*` is finite (`BddAbove`) and satisfies
`ω* ≤ Ω* ≤ α + π + ∑ t, β t * γ t = ω* + π`. -/
theorem spcg_primal_dual_bounds {Ξ X ι κ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    [Fintype ι] [Fintype κ] {𝒜 : Set Ξ} {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {f : Ξ → X → ℝ}
    {x : X} {P : κ → ℝ} {α : ℝ} {β : ι → ℝ} {π : ℝ} (ha : ∀ k, a k ∈ 𝒜) (hP : pmpFeasible a g γ P)
    (hdual : pmpDualFeasible a g f x α β) (hstrong : pmpObj a f x P = pmpDualObj α β γ)
    (hπ : ∀ ξ ∈ 𝒜, spcgReducedCost f x g α β ξ ≤ π)
    (hf_int : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun ξ ↦ f ξ x) μ) :
    BddAbove ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) ∧
    pmpObj a f x P ≤
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) ∧
    sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) ≤
      α + π + ∑ t, β t * γ t ∧
    α + π + ∑ t, β t * γ t = pmpObj a f x P + π := by
  have hμP := finiteProbMeasure_mem_momentAmbiguitySet_of_pmpFeasible ha hP
  have hupper : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ,
      ∫ ξ, f ξ x ∂μ ≤ α + π + ∑ t, β t * γ t := by
    intro μ hμ
    obtain ⟨hprob, hsupp, hg_int, hg_le⟩ := Optimization.mem_momentAmbiguitySet_iff.mp hμ
    have hint_sum : Integrable (fun ξ ↦ ∑ t, β t * g t ξ) μ :=
      integrable_finsetSum _ fun t _ ↦ (hg_int t).const_mul (β t)
    have hae : ∀ᵐ ξ ∂μ, f ξ x ≤ (α + π) + ∑ t, β t * g t ξ := (ae_iff.mpr hsupp).mono fun ξ hξ ↦ by
      have hle := hπ ξ hξ; rw [spcgReducedCost_apply] at hle; linarith
    calc ∫ ξ, f ξ x ∂μ
        ≤ ∫ ξ, ((α + π) + ∑ t, β t * g t ξ) ∂μ :=
          integral_mono_ae (hf_int μ hμ) ((integrable_const (α + π)).add hint_sum) hae
      _ = α + π + ∑ t, β t * ∫ ξ, g t ξ ∂μ := by
          rw [integral_add (integrable_const (α + π)) hint_sum, integral_const, smul_eq_mul,
            probReal_univ, one_mul, integral_finsetSum _ fun t _ ↦ (hg_int t).const_mul (β t)]
          simp_rw [integral_const_mul]
      _ ≤ α + π + ∑ t, β t * γ t := add_le_add_right
          (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hg_le t) (hdual.1 t)) (α + π)
  have hbdd : BddAbove ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) :=
    ⟨α + π + ∑ t, β t * γ t, forall_mem_image.mpr hupper⟩
  refine ⟨hbdd, ?_, csSup_le ⟨_, ⟨MeasureTheory.finiteProbMeasure a P, hμP, rfl⟩⟩
    (forall_mem_image.mpr hupper), by rw [hstrong, pmpDualObj_apply]; ring⟩
  rw [← integral_finiteProbMeasure_eq_pmpObj a f x hP.1]
  exact le_csSup hbdd ⟨MeasureTheory.finiteProbMeasure a P, hμP, rfl⟩

/-- Trace predicate for Algorithm 2 (`\label{SPCG}`) from feasible iteration `l₀` onward: finite
pools `A l ⊆ 𝒜`, globally solved primal–dual PMP pairs `(P l, α l, β l)` with zero duality gap,
exact PSP suprema `π l`, retained columns `A l ⊆ A (l + 1)`, and continuation choosing
`aNew l ∈ 𝒜` with reduced cost `> ε / 2` into `A (l + 1)` whenever `π l > ε / 2`. -/
def IsSpcgRun {Ξ X ι : Type*} [Fintype ι] (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (f : Ξ → X → ℝ) (x : X) (ε : ℝ) (l₀ : ℕ) (A : ℕ → Finset Ξ) (P : ∀ l, ↥(A l) → ℝ)
    (α : ℕ → ℝ) (β : ℕ → ι → ℝ) (π : ℕ → ℝ) (aNew : ℕ → Ξ) : Prop :=
  ∀ l, l₀ ≤ l → (∀ a ∈ A l, a ∈ 𝒜) ∧ pmpFeasible (Subtype.val : ↥(A l) → Ξ) g γ (P l) ∧
    pmpDualFeasible (Subtype.val : ↥(A l) → Ξ) g f x (α l) (β l) ∧
    pmpObj (Subtype.val : ↥(A l) → Ξ) f x (P l) = pmpDualObj (α l) (β l) γ ∧
    IsLUB (spcgReducedCost f x g (α l) (β l) '' 𝒜) (π l) ∧ A l ⊆ A (l + 1) ∧
    (ε / 2 < π l → aNew l ∈ 𝒜 ∧ ε / 2 < spcgReducedCost f x g (α l) (β l) (aNew l) ∧
      aNew l ∈ A (l + 1))

/-- Definitional equality for `Papers.«arxiv-2608.04123».IsSpcgRun`. -/
lemma isSpcgRun_def {Ξ X ι : Type*} [Fintype ι] (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (f : Ξ → X → ℝ) (x : X) (ε : ℝ) (l₀ : ℕ) (A : ℕ → Finset Ξ) (P : ∀ l, ↥(A l) → ℝ)
    (α : ℕ → ℝ) (β : ℕ → ι → ℝ) (π : ℕ → ℝ) (aNew : ℕ → Ξ) :
    IsSpcgRun 𝒜 g γ f x ε l₀ A P α β π aNew =
      (∀ l, l₀ ≤ l → (∀ a ∈ A l, a ∈ 𝒜) ∧ pmpFeasible (Subtype.val : ↥(A l) → Ξ) g γ (P l) ∧
        pmpDualFeasible (Subtype.val : ↥(A l) → Ξ) g f x (α l) (β l) ∧
        pmpObj (Subtype.val : ↥(A l) → Ξ) f x (P l) = pmpDualObj (α l) (β l) γ ∧
        IsLUB (spcgReducedCost f x g (α l) (β l) '' 𝒜) (π l) ∧ A l ⊆ A (l + 1) ∧
        (ε / 2 < π l → aNew l ∈ 𝒜 ∧ ε / 2 < spcgReducedCost f x g (α l) (β l) (aNew l) ∧
          aNew l ∈ A (l + 1))) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».IsSpcgRun`. -/
@[simp, grind =] lemma isSpcgRun_iff {Ξ X ι : Type*} [Fintype ι] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ}
    {γ : ι → ℝ} {f : Ξ → X → ℝ} {x : X} {ε : ℝ} {l₀ : ℕ} {A : ℕ → Finset Ξ}
    {P : ∀ l, ↥(A l) → ℝ} {α : ℕ → ℝ} {β : ℕ → ι → ℝ} {π : ℕ → ℝ} {aNew : ℕ → Ξ} :
    IsSpcgRun 𝒜 g γ f x ε l₀ A P α β π aNew ↔
      ∀ l, l₀ ≤ l → (∀ a ∈ A l, a ∈ 𝒜) ∧ pmpFeasible (Subtype.val : ↥(A l) → Ξ) g γ (P l) ∧
        pmpDualFeasible (Subtype.val : ↥(A l) → Ξ) g f x (α l) (β l) ∧
        pmpObj (Subtype.val : ↥(A l) → Ξ) f x (P l) = pmpDualObj (α l) (β l) γ ∧
        IsLUB (spcgReducedCost f x g (α l) (β l) '' 𝒜) (π l) ∧ A l ⊆ A (l + 1) ∧
        (ε / 2 < π l → aNew l ∈ 𝒜 ∧ ε / 2 < spcgReducedCost f x g (α l) (β l) (aNew l) ∧
          aNew l ∈ A (l + 1)) := .rfl

/-- **SPCG convergence, Part (i) (`\label{ConvergeProofSPCG}`)**: whenever Algorithm 2 (`SPCG`)
stops at iteration `l ≥ l₀` with `π l ≤ ε / 2`, the returned PMP measure lies in
`Optimization.momentAmbiguitySet 𝒜 g γ` and satisfies `Ω* - ε / 2 ≤ ω l ≤ Ω*`. -/
theorem spcg_eps_optimal_of_terminates {Ξ X ι : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [Fintype ι] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {f : Ξ → X → ℝ} {x : X} {ε : ℝ} {l₀ : ℕ} {A : ℕ → Finset Ξ} {P : ∀ l, ↥(A l) → ℝ}
    {α : ℕ → ℝ} {β : ℕ → ι → ℝ} {π : ℕ → ℝ} {aNew : ℕ → Ξ}
    (hrun : IsSpcgRun 𝒜 g γ f x ε l₀ A P α β π aNew)
    (hf_int : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun ξ ↦ f ξ x) μ)
    {l : ℕ} (hl : l₀ ≤ l) (hstop : π l ≤ ε / 2) :
    MeasureTheory.finiteProbMeasure (Subtype.val : ↥(A l) → Ξ) (P l) ∈
      Optimization.momentAmbiguitySet 𝒜 g γ ∧
    sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) - ε / 2 ≤
      pmpObj (Subtype.val : ↥(A l) → Ξ) f x (P l) ∧
    pmpObj (Subtype.val : ↥(A l) → Ξ) f x (P l) =
      ∫ ξ, f ξ x ∂MeasureTheory.finiteProbMeasure (Subtype.val : ↥(A l) → Ξ) (P l) ∧
    pmpObj (Subtype.val : ↥(A l) → Ξ) f x (P l) ≤
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) := by
  obtain ⟨hA, hP, hdual, hstrong, hπ_lub, _, _⟩ := hrun l hl
  obtain ⟨_, hlo, hhi, heq⟩ := spcg_primal_dual_bounds (fun k : ↥(A l) ↦ hA k.1 k.2) hP hdual
    hstrong (fun ξ hξ ↦ hπ_lub.1 ⟨ξ, hξ, rfl⟩) hf_int
  exact ⟨finiteProbMeasure_mem_momentAmbiguitySet_of_pmpFeasible (fun k : ↥(A l) ↦ hA k.1 k.2) hP,
    by linarith, (integral_finiteProbMeasure_eq_pmpObj _ f x hP.1).symm, hlo⟩

/-- **Remark (Exactness, `main.tex` line 1055)**: for the zero-tolerance variant, if
`ρ l a ≤ 0` for all `a ∈ 𝒜`, then `ω l = Ω*` exactly. -/
theorem spcg_exact_of_zero_reducedCost {Ξ X ι κ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [Fintype ι] [Fintype κ] {𝒜 : Set Ξ} {a : κ → Ξ} {g : ι → Ξ → ℝ}
    {γ : ι → ℝ} {f : Ξ → X → ℝ} {x : X} {P : κ → ℝ} {α : ℝ} {β : ι → ℝ}
    (ha : ∀ k, a k ∈ 𝒜) (hP : pmpFeasible a g γ P) (hdual : pmpDualFeasible a g f x α β)
    (hstrong : pmpObj a f x P = pmpDualObj α β γ)
    (hzero : ∀ ξ ∈ 𝒜, spcgReducedCost f x g α β ξ ≤ 0)
    (hf_int : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun ξ ↦ f ξ x) μ) :
    pmpObj a f x P = sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) := by
  obtain ⟨_, hlo, hhi, heq⟩ := spcg_primal_dual_bounds ha hP hdual hstrong hzero hf_int
  linarith

/-- **Uniform equicontinuity on compact metric subsets**: any equicontinuous family of real-valued
functions on a compact subset `K` of a pseudo-metric space admits a uniform modulus of continuity
on `K`. -/
theorem uniform_equicontinuous_on_isCompact {E ι : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : IsCompact K) {F : ι → E → ℝ}
    (hequi : Equicontinuous fun i ↦ fun a : ↥K ↦ F i a) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ i (a b : ↥K), dist a b < δ → |F i a - F i b| < η := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  choose r hr_pos hr_bound using fun z : ↥K ↦
    (Metric.equicontinuousAt_iff.mp (hequi z)) (η / 2) (half_pos hη)
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : ↥K ↦ Metric.ball z (r z / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos (hr_pos z))⟩)
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact ⟨1, zero_lt_one, fun _ a _ _ ↦ by have h := hs_cov (Set.mem_univ a); simp at h⟩
  · let δ : ℝ := s.inf' hs_ne fun z ↦ r z / 2
    refine ⟨δ, (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ half_pos (hr_pos z), fun i a b hab ↦ ?_⟩
    obtain ⟨z, hz_mem, haz⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ a))
    have haz_lt : dist a z < r z := lt_trans haz (half_lt_self (hr_pos z))
    have hbz_lt : dist b z < r z := calc
      dist b z ≤ dist b a + dist a z := dist_triangle b a z
      _ = dist a b + dist a z := by rw [dist_comm]
      _ < δ + r z / 2 := add_lt_add hab haz
      _ ≤ r z / 2 + r z / 2 := add_le_add_left (Finset.inf'_le (fun w ↦ r w / 2) hz_mem) _
      _ = r z := add_halves (r z)
    have hdist : dist (F i a) (F i b) < η := calc
      dist (F i a) (F i b) ≤ dist (F i a) (F i z) + dist (F i z) (F i b) := dist_triangle _ _ _
      _ = dist (F i z) (F i a) + dist (F i z) (F i b) := by rw [dist_comm (F i a)]
      _ < η / 2 + η / 2 := add_lt_add (hr_bound z a haz_lt i) (hr_bound z b hbz_lt i)
      _ = η := add_halves η
    simpa [Real.dist_eq] using hdist

private lemma finset_subset_of_step {Ξ : Type*} {A : ℕ → Finset Ξ} {l₀ : ℕ}
    (hstep : ∀ l, l₀ ≤ l → A l ⊆ A (l + 1)) {l l' : ℕ} (hl : l₀ ≤ l) (hle : l ≤ l') :
    A l ⊆ A l' := by
  induction hle with
  | refl => exact Finset.Subset.refl _
  | @step m hlm ih => exact ih.trans (hstep m (hl.trans hlm))

/-- **SPCG convergence, Part (ii) (`\label{ConvergeProofSPCG}`)**: under light-tail domination
at `t₀`, uniform tail bound `ρ l a ≤ ε / 2` on `{a ∈ 𝒜 | R < g t₀ a}`, and equicontinuity of
`ρ l` on the compact
sublevel `K_R := {a ∈ 𝒜 | g t₀ a ≤ R}`, Algorithm 2 (`SPCG`) terminates at some finite iteration
`l ≥ l₀` with `π l ≤ ε / 2`. -/
theorem spcg_finite_termination {X E ι : Type*} [MetricSpace E] [Fintype ι]
    {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {γ : ι → ℝ} {f : E → X → ℝ} {x : X}
    {ε : ℝ} (hε : 0 < ε) {l₀ : ℕ} {A : ℕ → Finset E} {P : ∀ l, ↥(A l) → ℝ}
    {α : ℕ → ℝ} {β : ℕ → ι → ℝ} {π : ℕ → ℝ} {aNew : ℕ → E}
    (hrun : IsSpcgRun 𝒜 g γ f x ε l₀ A P α β π aNew)
    {t₀ : ι} (hlight : IsLightTailDominatedAt 𝒳 𝒜 g f t₀) {R : ℝ}
    (htail : ∀ l, l₀ ≤ l → ∀ a ∈ 𝒜, R < g t₀ a → spcgReducedCost f x g (α l) (β l) a ≤ ε / 2)
    (hequi : Equicontinuous fun (l : {n : ℕ // l₀ ≤ n}) ↦
      fun a : ↥{a ∈ 𝒜 | g t₀ a ≤ R} ↦ spcgReducedCost f x g (α l.1) (β l.1) a.1) :
    ∃ l, l₀ ≤ l ∧ π l ≤ ε / 2 := by
  by_contra hno; push Not at hno
  let K : Set E := {a ∈ 𝒜 | g t₀ a ≤ R}
  have hK_compact : IsCompact K := hlight.isCompact_sublevel R
  obtain ⟨δ, hδ_pos, hδ⟩ := uniform_equicontinuous_on_isCompact hK_compact hequi (half_pos hε)
  have hmem_K : ∀ n : ℕ, aNew (l₀ + n) ∈ K := fun n ↦ by
    have hge : l₀ ≤ l₀ + n := Nat.le_add_right l₀ n
    obtain ⟨ha_mem, hρ_gt, _⟩ := (hrun (l₀ + n) hge).2.2.2.2.2.2 (hno (l₀ + n) hge)
    refine ⟨ha_mem, ?_⟩
    by_contra hgt
    exact not_le_of_gt hρ_gt (htail (l₀ + n) hge _ ha_mem (not_le.mp hgt))
  have hstep : ∀ l, l₀ ≤ l → A l ⊆ A (l + 1) := fun l hl ↦ (hrun l hl).2.2.2.2.2.1
  have hsep : ∀ n m : ℕ, n < m → δ ≤ dist (aNew (l₀ + n)) (aNew (l₀ + m)) := fun n m hnm ↦ by
    have hn_ge : l₀ ≤ l₀ + n := Nat.le_add_right l₀ n
    have hm_ge : l₀ ≤ l₀ + m := Nat.le_add_right l₀ m
    have hnew_n := (hrun (l₀ + n) hn_ge).2.2.2.2.2.2 (hno (l₀ + n) hn_ge)
    have hnew_m := (hrun (l₀ + m) hm_ge).2.2.2.2.2.2 (hno (l₀ + m) hm_ge)
    have hmem_Am : aNew (l₀ + n) ∈ A (l₀ + m) :=
      finset_subset_of_step hstep (Nat.le_trans hn_ge (Nat.le_succ _)) (by omega) hnew_n.2.2
    have hdual_m := (hrun (l₀ + m) hm_ge).2.2.1.2 ⟨aNew (l₀ + n), hmem_Am⟩
    have hρ_le0 : spcgReducedCost f x g (α (l₀ + m)) (β (l₀ + m)) (aNew (l₀ + n)) ≤ 0 := by
      rw [spcgReducedCost_apply]; linarith
    have hdiff_gt : ε / 2 < |spcgReducedCost f x g (α (l₀ + m)) (β (l₀ + m)) (aNew (l₀ + m)) -
        spcgReducedCost f x g (α (l₀ + m)) (β (l₀ + m)) (aNew (l₀ + n))| :=
      (by linarith [hnew_m.2.1] : ε / 2 < _).trans_le (le_abs_self _)
    by_contra hlt_dist
    exact not_lt_of_ge (hδ ⟨l₀ + m, hm_ge⟩ ⟨aNew (l₀ + m), hmem_K m⟩ ⟨aNew (l₀ + n), hmem_K n⟩
      (by simpa [Subtype.dist_eq, dist_comm] using not_le.mp hlt_dist)).le hdiff_gt
  obtain ⟨z, _, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hmem_K
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_tend) (δ / 2) (half_pos hδ_pos)
  have hdist_lt : dist (aNew (l₀ + φ N)) (aNew (l₀ + φ (N + 1))) < δ := calc
    dist (aNew (l₀ + φ N)) (aNew (l₀ + φ (N + 1)))
        ≤ dist (aNew (l₀ + φ N)) z + dist z (aNew (l₀ + φ (N + 1))) := dist_triangle _ _ _
    _ = dist (aNew (l₀ + φ N)) z + dist (aNew (l₀ + φ (N + 1))) z := by rw [dist_comm z]
    _ < δ / 2 + δ / 2 := add_lt_add (hN N le_rfl) (hN (N + 1) (Nat.le_succ N))
    _ = δ := add_halves δ
  exact not_lt_of_ge (hsep (φ N) (φ (N + 1)) (hφ_mono (Nat.lt_succ_self N))) hdist_lt

/-- **Convergence of Algorithm 2 / SPCG (`\label{ConvergeProofSPCG}`)**: under
Assumptions 1 (`IsMomentRegular`) and 2 (`IsLightTailDominatedAt`), uniform tail boundedness on
`{a ∈ 𝒜 | R < g t₀ a}`, and equicontinuity on `K_R := {a ∈ 𝒜 | g t₀ a ≤ R}`, Algorithm 2
terminates finitely and returns an `ε / 2`-optimal feasible measure in
`Optimization.momentAmbiguitySet 𝒜 g γ`. -/
theorem convergence_SPCG {X E ι : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {γ : ι → ℝ} {f : E → X → ℝ}
    (hreg : IsMomentRegular 𝒳 𝒜 g γ f) {t₀ : ι} (hlight : IsLightTailDominatedAt 𝒳 𝒜 g f t₀)
    {x : X} (hx : x ∈ 𝒳) {ε : ℝ} (hε : 0 < ε) {l₀ : ℕ} {A : ℕ → Finset E}
    {P : ∀ l, ↥(A l) → ℝ} {α : ℕ → ℝ} {β : ℕ → ι → ℝ} {π : ℕ → ℝ} {aNew : ℕ → E}
    (hrun : IsSpcgRun 𝒜 g γ f x ε l₀ A P α β π aNew) {R : ℝ}
    (htail : ∀ l, l₀ ≤ l → ∀ a ∈ 𝒜, R < g t₀ a → spcgReducedCost f x g (α l) (β l) a ≤ ε / 2)
    (hequi : Equicontinuous fun (l : {n : ℕ // l₀ ≤ n}) ↦
      fun a : ↥{a ∈ 𝒜 | g t₀ a ≤ R} ↦ spcgReducedCost f x g (α l.1) (β l.1) a.1) :
    ∃ l, l₀ ≤ l ∧ π l ≤ ε / 2 ∧
      MeasureTheory.finiteProbMeasure (Subtype.val : ↥(A l) → E) (P l) ∈
        Optimization.momentAmbiguitySet 𝒜 g γ ∧
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) - ε / 2 ≤
        pmpObj (Subtype.val : ↥(A l) → E) f x (P l) ∧
      pmpObj (Subtype.val : ↥(A l) → E) f x (P l) =
        ∫ ξ, f ξ x ∂MeasureTheory.finiteProbMeasure (Subtype.val : ↥(A l) → E) (P l) ∧
      pmpObj (Subtype.val : ↥(A l) → E) f x (P l) ≤
        sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) := by
  obtain ⟨l, hl, hstop⟩ := spcg_finite_termination hε hrun hlight htail hequi
  exact ⟨l, hl, hstop,
    spcg_eps_optimal_of_terminates hrun (fun _ hμ ↦ hreg.integrable hx hμ) hl hstop⟩

end OracleTwoSPCGConvergence

/-! ### 5. Algorithm 3: Bound-Based Early Stopping for Enhanced SPCG -/

section EnhancedSPCG

/-- Bound-based early stopping predicate for Algorithm 3 (`\label{EnhancedSPCG}`): halt as soon as
`ω > b + ε / 2` (support-update branch), `π ≤ ε / 2` (`ε / 2`-accurate branch), or
`ω + π ≤ b + ε / 2` (upper-bound certificate branch). -/
def enhancedSpcgStop (b ε ω π : ℝ) : Prop :=
  b + ε / 2 < ω ∨ π ≤ ε / 2 ∨ ω + π ≤ b + ε / 2

/-- Definitional equality for `Papers.«arxiv-2608.04123».enhancedSpcgStop`. -/
lemma enhancedSpcgStop_def (b ε ω π : ℝ) :
    enhancedSpcgStop b ε ω π = (b + ε / 2 < ω ∨ π ≤ ε / 2 ∨ ω + π ≤ b + ε / 2) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».enhancedSpcgStop`. -/
@[simp, grind =] lemma enhancedSpcgStop_iff {b ε ω π : ℝ} :
    enhancedSpcgStop b ε ω π ↔ b + ε / 2 < ω ∨ π ≤ ε / 2 ∨ ω + π ≤ b + ε / 2 := .rfl

/-- **Soundness of Algorithm 3 (`\label{EnhancedSPCG}` and Remark, `main.tex` lines 1079–1095)**:
at any feasible globally solved PMP iteration `(P, α, β)` with exact PSP supremum `π`, each of the
three stopping branches certifies a valid BiCS Step-3 outcome, and whenever none applies, a
strictly violating scenario `a' ∈ 𝒜` exists. -/
theorem enhancedSpcg_soundness {Ξ X ι κ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    [Fintype ι] [Fintype κ] {𝒜 : Set Ξ} {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {f : Ξ → X → ℝ}
    {x : X} {P : κ → ℝ} {α : ℝ} {β : ι → ℝ} {π b ε : ℝ} (ha : ∀ k, a k ∈ 𝒜)
    (hP : pmpFeasible a g γ P) (hdual : pmpDualFeasible a g f x α β)
    (hstrong : pmpObj a f x P = pmpDualObj α β γ)
    (hπ_lub : IsLUB (spcgReducedCost f x g α β '' 𝒜) π)
    (hf_int : ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ, Integrable (fun ξ ↦ f ξ x) μ) :
    let ω := pmpObj a f x P
    let U := α + π + ∑ t, β t * γ t
    let μ := MeasureTheory.finiteProbMeasure a P
    let Ω := sSup ((fun ν ↦ ∫ ξ, f ξ x ∂ν) '' Optimization.momentAmbiguitySet 𝒜 g γ)
    U = ω + π ∧
    (b + ε / 2 < ω → μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ ∧ ∫ ξ, f ξ x ∂μ = ω ∧
      b + ε / 2 < ω ∧ ω ≤ Ω) ∧
    (π ≤ ε / 2 → μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ ∧ ∫ ξ, f ξ x ∂μ = ω ∧
      Ω - ε / 2 ≤ ω ∧ ω ≤ Ω) ∧
    (U ≤ b + ε / 2 → Ω ≤ U ∧ U ≤ b + ε / 2) ∧
    (¬ enhancedSpcgStop b ε ω π → ∃ a' ∈ 𝒜, ε / 2 < spcgReducedCost f x g α β a') := by
  obtain ⟨_, hlo, hhi, heq⟩ := spcg_primal_dual_bounds ha hP hdual hstrong
    (fun ξ hξ ↦ hπ_lub.1 ⟨ξ, hξ, rfl⟩) hf_int
  have hμ := finiteProbMeasure_mem_momentAmbiguitySet_of_pmpFeasible ha hP
  have hint := integral_finiteProbMeasure_eq_pmpObj a f x hP.1
  refine ⟨heq, fun h1 ↦ ⟨hμ, hint, h1, hlo⟩, fun h2 ↦ ⟨hμ, hint, by linarith, hlo⟩,
    fun h3 ↦ ⟨hhi, h3⟩, fun hnot ↦ ?_⟩
  rw [enhancedSpcgStop_iff] at hnot; push Not at hnot
  by_contra hnone; push Not at hnone
  exact not_le_of_gt hnot.2.1 (hπ_lub.2 (by rintro _ ⟨ξ, hξ, rfl⟩; exact hnone ξ hξ))

/-- Whenever standard SPCG stops (`π ≤ ε / 2`), the enhanced bound-based stopping rule holds. -/
theorem enhancedSpcg_stops_no_later {b ε ω π : ℝ} (hstd : π ≤ ε / 2) :
    enhancedSpcgStop b ε ω π := Or.inr (Or.inl hstd)

/-- The earliest stopping iteration of Algorithm 3 is no later than any stopping iteration `l ≥ l₀`
of Algorithm 2 (`main.tex` line 1094). -/
theorem enhancedSpcg_firstStop_le {b ε : ℝ} {l₀ l : ℕ} {ω π : ℕ → ℝ}
    (hl : l₀ ≤ l) (hstd : π l ≤ ε / 2) :
    sInf {k : ℕ | l₀ ≤ k ∧ enhancedSpcgStop b ε (ω k) (π k)} ≤ l :=
  Nat.sInf_le ⟨hl, enhancedSpcg_stops_no_later hstd⟩

end EnhancedSPCG

/-! ### 6. Intended-Domain Non-Vacuity Witnesses on `[0, ∞)` -/

section IntendedDomainWitnesses

private lemma tendsto_cocompact_domRestrict_id_Ici :
    Tendsto ((Set.Ici (0 : ℝ)).domRestrict id) (cocompact ↥(Set.Ici (0 : ℝ))) atTop := by
  refine tendsto_atTop.mpr fun R ↦ ?_
  have hcomp : IsCompact {a : ↥(Set.Ici (0 : ℝ)) | (a : ℝ) ≤ R} := by
    rw [Subtype.isCompact_iff, show ((↑) : ↥(Set.Ici (0 : ℝ)) → ℝ) ''
      {a : ↥(Set.Ici (0 : ℝ)) | (a : ℝ) ≤ R} = Set.Icc 0 R by ext y; simp [Set.mem_Icc, and_comm]]
    exact isCompact_Icc
  exact mem_cocompact.mpr ⟨_, hcomp, fun _ ha ↦ le_of_lt (not_le.mp ha)⟩

private lemma tendsto_abs_mul_sqrt_div_id_Ici (x : ℝ) :
    Tendsto (fun a : ↥(Set.Ici (0 : ℝ)) ↦ |x * Real.sqrt a| / (a : ℝ))
      (comap (fun a : ↥(Set.Ici (0 : ℝ)) ↦ (a : ℝ)) atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  let C : ℝ := (|x| + 1) / η
  have hC_pos : 0 < C := div_pos (by positivity) hη
  refine mem_comap.mpr ⟨Set.Ioi (C ^ 2), Ioi_mem_atTop (C ^ 2), fun a ha ↦ ?_⟩
  have ha_gt : C ^ 2 < (a : ℝ) := ha
  have ha_pos : 0 < (a : ℝ) := lt_of_le_of_lt (sq_nonneg C) ha_gt
  have hC_lt : C < Real.sqrt (a : ℝ) := by
    rw [← Real.sqrt_sq hC_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg C) ha_gt
  have hdiv : |x * Real.sqrt (a : ℝ)| / (a : ℝ) = |x| / Real.sqrt (a : ℝ) := calc
    |x * Real.sqrt (a : ℝ)| / (a : ℝ)
        = (|x| * Real.sqrt (a : ℝ)) / (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt ha_pos.le]
    _ = |x| / Real.sqrt (a : ℝ) := mul_div_mul_right _ _ (Real.sqrt_pos.mpr ha_pos).ne'
  change dist (|x * Real.sqrt (a : ℝ)| / (a : ℝ)) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) ha_pos.le), hdiv,
    div_lt_iff₀ (Real.sqrt_pos.mpr ha_pos)]
  calc |x| < |x| + 1 := lt_add_one _
    _ = η * C := by dsimp [C]; field_simp
    _ < η * Real.sqrt (a : ℝ) := mul_lt_mul_of_pos_left hC_lt hη

/-- Concrete intended-domain witness on unbounded `[0, ∞)`: with `𝒳 = 𝒜 = [0, ∞)`, `g () a = a`,
`γ () = 1`, and `f a x = x * Real.sqrt a`, `IsMomentRegular`, `IsLightTailDominatedAt`,
`IsLightTailDominated`, and `prop_SP_O1` (`\label{prop:SP-O1}`) hold jointly with
`spO1OptVal = 1`. -/
theorem sqrt_nonneg_lightTail_spO1_witness :
    let 𝒳 : Set ℝ := Set.Ici (0 : ℝ); let 𝒜 : Set ℝ := Set.Ici (0 : ℝ)
    let g : Unit → ℝ → ℝ := fun _ a ↦ a; let γ : Unit → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ → ℝ := fun a x ↦ x * Real.sqrt a
    IsMomentRegular 𝒳 𝒜 g γ f ∧ IsLightTailDominatedAt 𝒳 𝒜 g f () ∧
    IsLightTailDominated 𝒳 𝒜 g f ∧ spO1OptVal 𝒜 g γ f 1 = 1 ∧
    sSup ((fun μ ↦ ∫ a, f a 1 ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) = 1 := by
  intro 𝒳 𝒜 g γ f
  have hw := Optimization.attainment_witness_sqrt_nonneg
  have hreg : IsMomentRegular 𝒳 𝒜 g γ f := by
    refine ⟨⟨Measure.dirac 1, hw.2.2.1⟩, ⟨0, le_rfl⟩, isClosed_Ici,
      fun x _ ↦ (continuous_const.mul Real.continuous_sqrt).continuousOn.upperSemicontinuousOn,
      fun _ ↦ continuous_id.continuousOn.lowerSemicontinuousOn, fun x _ ↦ ⟨|x|, fun _ ↦ |x|,
        fun _ ↦ abs_nonneg x, fun a ha ↦ ?_⟩⟩
    rw [Fintype.sum_unique, abs_mul, abs_of_nonneg (Real.sqrt_nonneg a), abs_of_nonneg ha]
    have hsq : Real.sqrt a ≤ 1 + a := by nlinarith [Real.sqrt_nonneg a, Real.sq_sqrt ha]
    linarith [mul_le_mul_of_nonneg_left hsq (abs_nonneg x)]
  have hlightAt : IsLightTailDominatedAt 𝒳 𝒜 g f () :=
    ⟨fun _ ↦ continuous_id.continuousOn, fun _ ha ↦ ha, tendsto_cocompact_domRestrict_id_Ici,
      fun x _ ↦ tendsto_abs_mul_sqrt_div_id_Ici x, fun t ht ↦ absurd (Subsingleton.elim t ()) ht⟩
  have hsp := (prop_SP_O1 hreg hlightAt.isLightTailDominated (x := (1 : ℝ)) zero_le_one).2
  have hsSup : sSup ((fun μ ↦ ∫ a, f a 1 ∂μ) '' Optimization.momentAmbiguitySet 𝒜 g γ) = 1 := by
    simpa [f, one_mul] using hw.2.2.2.2
  exact ⟨hreg, hlightAt, hlightAt.isLightTailDominated, hsp.trans hsSup, hsSup⟩

/-- Concrete intended-domain witness for Algorithm 2 (`SPCG`), `convergence_SPCG`
(`\label{ConvergeProofSPCG}`), and `prop_PMP_infeasible` (`\label{prop:PMP-infeasible}`) on
unbounded `[0, ∞)` with `g () a = a`, `γ () = 1`,
`f a 1 = Real.sqrt a`: a 2-step SPCG run (`A 0 = {0, 4}`, `aNew 0 = 1`, `A 1 = {0, 1, 4}`) with
`π 0 = 1 / 2 > ε / 2` and `π 1 = 0`, plus a dual Farkas ray on infeasible `{2}` invalidated by
`0 ∈ [0, ∞)`. -/
theorem sqrt_nonneg_spcg_and_farkas_witness :
    let 𝒜 : Set ℝ := Set.Ici (0 : ℝ); let g : Unit → ℝ → ℝ := fun _ a ↦ a
    let γ : Unit → ℝ := fun _ ↦ 1; let f : ℝ → ℝ → ℝ := fun a x ↦ x * Real.sqrt a
    (∃ (A : ℕ → Finset ℝ) (P : ∀ l, ↥(A l) → ℝ) (α : ℕ → ℝ) (β : ℕ → Unit → ℝ)
      (π : ℕ → ℝ) (aNew : ℕ → ℝ), IsSpcgRun 𝒜 g γ f 1 (1 / 2) 0 A P α β π aNew ∧
      (1 / 2) / 2 < π 0 ∧ π 1 = 0 ∧
      (∀ l, 0 ≤ l → ∀ a ∈ 𝒜, (4 : ℝ) < g () a →
        spcgReducedCost f 1 g (α l) (β l) a ≤ (1 / 2) / 2) ∧
      Equicontinuous fun (l : {n : ℕ // 0 ≤ n}) ↦
        fun a : ↥{a ∈ 𝒜 | g () a ≤ 4} ↦ spcgReducedCost f 1 g (α l.1) (β l.1) a.1) ∧
    (¬ ∃ P : Unit → ℝ, pmpFeasible (fun _ : Unit ↦ (2 : ℝ)) g γ P) ∧
    IsPmpFarkasRay (fun _ : Unit ↦ (2 : ℝ)) g γ (-2) (fun _ ↦ 1) ∧
    0 < farkasRayObj (-2) (fun _ ↦ 1) g 0 ∧
    ¬ IsPmpFarkasRay (Option.elim' (0 : ℝ) (fun _ : Unit ↦ (2 : ℝ))) g γ (-2) (fun _ ↦ 1) := by
  intro 𝒜 g γ f
  let A : ℕ → Finset ℝ := fun l ↦ if l = 0 then ({0, 4} : Finset ℝ) else ({0, 1, 4} : Finset ℝ)
  let P : ∀ l, ↥(A l) → ℝ := fun l k ↦
    if l = 0 then (if k.1 = 0 then 3 / 4 else 1 / 4) else (if k.1 = 1 then 1 else 0)
  let α : ℕ → ℝ := fun l ↦ if l = 0 then 0 else 1 / 2
  let β : ℕ → Unit → ℝ := fun _ _ ↦ 1 / 2
  let π : ℕ → ℝ := fun l ↦ if l = 0 then 1 / 2 else 0
  let aNew : ℕ → ℝ := fun _ ↦ 1
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h04 : (0 : ℝ) ≠ 4 := by norm_num
  have hρ0_le : ∀ a ∈ 𝒜, spcgReducedCost f 1 g 0 (fun _ ↦ 1 / 2) a ≤ 1 / 2 := fun a ha ↦ by
    simp only [spcgReducedCost_apply, f, g, one_mul, Fintype.sum_unique]
    nlinarith [sq_nonneg (Real.sqrt a - 1), Real.sq_sqrt ha]
  have hρ1_le : ∀ a ∈ 𝒜, spcgReducedCost f 1 g (1 / 2) (fun _ ↦ 1 / 2) a ≤ 0 := fun a ha ↦ by
    simp only [spcgReducedCost_apply, f, g, one_mul, Fintype.sum_unique]
    nlinarith [sq_nonneg (Real.sqrt a - 1), Real.sq_sqrt ha]
  have hrun : IsSpcgRun 𝒜 g γ f 1 (1 / 2) 0 A P α β π aNew := by
    intro l _
    cases l with
    | zero =>
      have hA0 : ∀ a ∈ A 0, a ∈ 𝒜 := fun a ha ↦ by
        simp only [A, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> norm_num [𝒜]
      have hsum_P0 : ∑ k : ↥(A 0), P 0 k = 1 := by
        simp only [P, ↓reduceIte]
        rw [Finset.sum_coe_sort (A 0) (fun x ↦ if x = 0 then (3 / 4 : ℝ) else 1 / 4)]
        simp [A, Finset.sum_pair h04]; norm_num
      have hmom_P0 : ∑ k : ↥(A 0), P 0 k * g () k.1 ≤ γ () := by
        simp only [P, g, ↓reduceIte]
        rw [Finset.sum_coe_sort (A 0) (fun x ↦ (if x = 0 then (3 / 4 : ℝ) else 1 / 4) * x)]
        simp [A, γ, Finset.sum_pair h04]
      have hobj_P0 : pmpObj (Subtype.val : ↥(A 0) → ℝ) f 1 (P 0) = pmpDualObj (α 0) (β 0) γ := by
        simp only [pmpObj_apply, pmpDualObj_apply, P, f, α, β, γ, ↓reduceIte, one_mul,
          Fintype.sum_unique (f := fun _ : Unit ↦ (1 / 2 : ℝ) * 1)]
        rw [Finset.sum_coe_sort (A 0)
          (fun x ↦ (if x = 0 then (3 / 4 : ℝ) else 1 / 4) * Real.sqrt x)]
        simp [A, Finset.sum_pair h04, hsqrt4]; norm_num
      refine ⟨hA0, ⟨fun k ↦ by dsimp [P]; split_ifs <;> norm_num, hsum_P0, fun _ ↦ hmom_P0⟩,
        ⟨fun _ ↦ by norm_num [β], fun k ↦ ?_⟩, hobj_P0, ⟨?_, ?_⟩, ?_, fun _ ↦ ?_⟩
      · have hk := k.2
        simp only [A, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h0 | h4
        · simp [f, g, α, β, h0]
        · simp [f, g, α, β, h4, hsqrt4]; norm_num
      · rintro _ ⟨a, ha, rfl⟩; exact hρ0_le a ha
      · intro b hb
        have hle_b := hb ⟨1, zero_le_one, rfl⟩
        have hval : spcgReducedCost f 1 g (α 0) (β 0) 1 = 1 / 2 := by
          simp [spcgReducedCost_apply, f, g, α, β]; norm_num
        rw [hval] at hle_b; simpa [π] using hle_b
      · intro x hx
        simp only [A, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      · refine ⟨zero_le_one, ?_, by simp [A, aNew]⟩
        simp [spcgReducedCost_apply, f, g, α, β, aNew]; norm_num
    | succ m =>
      have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hA1 : ∀ a ∈ A (m + 1), a ∈ 𝒜 := fun a ha ↦ by
        simp only [A, hm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> norm_num [𝒜]
      have hsum_P1 : ∑ k : ↥(A (m + 1)), P (m + 1) k = 1 := by
        simp only [P, hm, ↓reduceIte]
        rw [Finset.sum_coe_sort (A (m + 1)) (fun x ↦ if x = 1 then (1 : ℝ) else 0)]
        simp [A]
      have hmom_P1 : ∑ k : ↥(A (m + 1)), P (m + 1) k * g () k.1 ≤ γ () := by
        simp only [P, g, hm, ↓reduceIte]
        rw [Finset.sum_coe_sort (A (m + 1)) (fun x ↦ (if x = 1 then (1 : ℝ) else 0) * x)]
        simp [A, γ]
      have hobj_P1 :
          pmpObj (Subtype.val : ↥(A (m + 1)) → ℝ) f 1 (P (m + 1)) =
            pmpDualObj (α (m + 1)) (β (m + 1)) γ := by
        simp only [pmpObj_apply, pmpDualObj_apply, P, f, α, β, γ, hm, ↓reduceIte, one_mul,
          Fintype.sum_unique (f := fun _ : Unit ↦ (1 / 2 : ℝ) * 1)]
        rw [Finset.sum_coe_sort (A (m + 1))
          (fun x ↦ (if x = 1 then (1 : ℝ) else 0) * Real.sqrt x)]
        simp [A]; norm_num
      refine ⟨hA1, ⟨fun k ↦ by dsimp [P]; split_ifs <;> norm_num, hsum_P1, fun _ ↦ hmom_P1⟩,
        ⟨fun _ ↦ by norm_num [β], fun k ↦ ?_⟩, hobj_P1, ⟨?_, ?_⟩, ?_, fun hlt ↦ ?_⟩
      · have hk := k.2
        simp only [A, hm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h0 | h1 | h4
        · simp [f, g, α, β, h0]
        · simp [f, g, α, β, h1]; norm_num
        · simp [f, g, α, β, h4, hsqrt4]; norm_num
      · rintro _ ⟨a, ha, rfl⟩; simpa [α, β, hm, π] using hρ1_le a ha
      · intro b hb
        have hle_b := hb ⟨1, zero_le_one, rfl⟩
        have hval : spcgReducedCost f 1 g (α (m + 1)) (β (m + 1)) 1 = 0 := by
          simp [spcgReducedCost_apply, f, g, α, β]; norm_num
        rw [hval] at hle_b; simpa [π] using hle_b
      · simp [A]
      · exfalso; simp [π] at hlt; linarith
  have htail : ∀ l, 0 ≤ l → ∀ a ∈ 𝒜, (4 : ℝ) < g () a →
      spcgReducedCost f 1 g (α l) (β l) a ≤ (1 / 2) / 2 := fun l _ a ha hgt ↦ by
    have hsqrt_gt : 2 < Real.sqrt a := by rw [← hsqrt4]; exact Real.sqrt_lt_sqrt (by norm_num) hgt
    have hbase : Real.sqrt a - 1 / 2 * a ≤ 0 := by nlinarith [Real.sq_sqrt ha]
    cases l with
    | zero =>
      simp only [spcgReducedCost_apply, f, g, α, β, ↓reduceIte, one_mul, Fintype.sum_unique]
      linarith
    | succ m =>
      simp only [spcgReducedCost_apply, f, g, α, β, Nat.succ_ne_zero, ↓reduceIte, one_mul,
        Fintype.sum_unique]; linarith
  have hequi : Equicontinuous fun (l : {n : ℕ // 0 ≤ n}) ↦
      fun a : ↥{a ∈ 𝒜 | g () a ≤ 4} ↦ spcgReducedCost f 1 g (α l.1) (β l.1) a.1 := by
    have hcont : Continuous fun a : ↥{a ∈ 𝒜 | g () a ≤ 4} ↦ Real.sqrt a.1 - (1 / 2 : ℝ) * a.1 :=
      (Real.continuous_sqrt.comp continuous_subtype_val).sub
        (continuous_const.mul continuous_subtype_val)
    intro a₀; rw [Metric.equicontinuousAt_iff]; intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη
    refine ⟨δ, hδ_pos, fun a ha l ↦ ?_⟩
    have hdiff : dist (spcgReducedCost f 1 g (α l.1) (β l.1) a₀.1)
        (spcgReducedCost f 1 g (α l.1) (β l.1) a.1) =
        dist (Real.sqrt a₀.1 - (1 / 2 : ℝ) * a₀.1) (Real.sqrt a.1 - (1 / 2 : ℝ) * a.1) := by
      simp only [spcgReducedCost_apply, f, g, β, one_mul, Fintype.sum_unique, Real.dist_eq]
      congr 1; ring
    rw [hdiff, dist_comm]; exact hδ ha
  have hray : IsPmpFarkasRay (fun _ : Unit ↦ (2 : ℝ)) g γ (-2) (fun _ ↦ 1) := by
    simp [IsPmpFarkasRay, g, γ]
  have hpos_ray : 0 < farkasRayObj (-2) (fun _ ↦ 1) g 0 := by simp [farkasRayObj, g]
  exact ⟨⟨A, P, α, β, π, aNew, hrun, by norm_num [π], rfl, htail, hequi⟩,
    (not_pmpFeasible_iff_exists_pmpFarkasRay _ g γ).mpr ⟨-2, fun _ ↦ 1, hray⟩, hray, hpos_ray,
    pmp_infeasible_augment_invalidates_ray hpos_ray ⟨none, rfl⟩⟩

end IntendedDomainWitnesses

end Papers.arxiv_2608_04123

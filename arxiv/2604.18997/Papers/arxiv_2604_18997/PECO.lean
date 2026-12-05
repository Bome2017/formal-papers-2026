module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Li, "A Data-embedded Solution
   Paradigm for Nonconvex Probable Event Constrained Optimization", arXiv:2604.18997,
   https://arxiv.org/abs/2604.18997. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.18997/README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Probable Event Constrained Optimization (PECO)

Formalization of Section 2 of Qifeng Li, *A Data-embedded Solution Paradigm for Nonconvex
Probable Event Constrained Optimization* (`arXiv:2604.18997`).

## Main declarations

- `Papers.«arxiv-2604.18997».IsProbableEvent`: Definition 1 (`\label{def:pe}`), characterizing
  events `E` whose probability satisfies `α ≤ P.real E`.
- `Papers.«arxiv-2604.18997».probableRealizations`: the threshold set `Ξ_α = {ξ | α ≤ p ξ}` of
  realizations whose probability/density meets threshold `α` (`\label{PEC}`).
- `Papers.«arxiv-2604.18997».IsGeneralPECOFeasible`: general event-based PECO feasibility
  (`\label{con_PECO}`).
- `Papers.«arxiv-2604.18997».IsPECOFeasible`, `Papers.«arxiv-2604.18997».pecoFeasibleSet`:
  realization-based PECO feasibility (`\label{PEC}`, `\label{feasisetpccsp}`).
- `Papers.«arxiv-2604.18997».roFeasibleSet`: classic Robust Optimization (RO) feasible set
  (`\label{RO}`) and its subset relation to `pecoFeasibleSet`.
- `Papers.«arxiv-2604.18997».pecoFeasibleSet_anti`: Proposition 1 (`\label{pro:feasisetpccsp}`),
  antitonicity of `pecoFeasibleSet` in the threshold `α`.
- `Papers.«arxiv-2604.18997».pecoFeasibleSet_subset_measureJCCFeasible`: Proposition 2, Part 1
  (`\label{pro:CD}`), proving `pecoFeasibleSet p g α ⊆ {x | IsMeasureJCCFeasible P g β x}`
  whenever `1 - β ≤ P.real (probableRealizations p α)`.
- `Papers.«arxiv-2604.18997».mem_pecoFeasibleSet_iff_isMeasureJCCFeasible`: Proposition 2, Part 2
  (`\label{pro:CD}`), establishing equality of the PECO and CCO feasible sets under the level-set
  separation condition when non-empty measurable subsets of `probableRealizations p α` have
  strictly positive probability (and unconditionally for discrete distributions with `0 < α`).

## Source correspondence

- `\label{def:pe}` (`sn-article.tex:189-191`): `IsProbableEvent`, `probableEventSet`.
- `\label{PECO1}` / `\label{con_PECO}` (`sn-article.tex:193-199`): `IsGeneralPECOFeasible`,
  `generalPecoFeasibleSet`.
- `\label{PECO2}` / `\label{PEC}` / `\label{feasisetpccsp}` (`sn-article.tex:204-213`):
  `IsProbableRealization`, `probableRealizations`, `IsPECOFeasible`, `pecoFeasibleSet`.
- `\label{pro:feasisetpccsp}` (`sn-article.tex:215-228`): `probableRealizations_anti`,
  `pecoFeasibleSet_anti`.
- `\label{RO}` (`sn-article.tex:235-237`): `roFeasibleSet`,
  `roFeasibleSet_subset_pecoFeasibleSet`.
- `\label{feasisetcccsp1}` / `\label{pro:CD}` (`sn-article.tex:269-297`):
  `pecoFeasibleSet_subset_measureJCCFeasible`,
  `pecoFeasibleSet_subset_measureJCCFeasible_of_density`,
  `mem_pecoFeasibleSet_iff_isMeasureJCCFeasible`,
  `mem_pecoFeasibleSet_iff_isMeasureJCCFeasible_of_pos_alpha`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2604_18997

/-! ### Probable events and general PECO formulation (Definition 1, Eq. 1) -/

section GeneralPECO

variable {Ω X Ξ : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- Definition 1 (`\label{def:pe}`): an event `E : Set Ω` is probable at threshold `α` under
measure `P` if `α ≤ P.real E`. -/
def IsProbableEvent (P : Measure Ω) (α : ℝ) (E : Set Ω) : Prop :=
  α ≤ P.real E

theorem isProbableEvent_def (P : Measure Ω) (α : ℝ) (E : Set Ω) :
    IsProbableEvent P α E ↔ α ≤ P.real E := Iff.rfl

@[simp, grind =] theorem isProbableEvent_iff {P : Measure Ω} {α : ℝ} {E : Set Ω} :
    IsProbableEvent P α E ↔ α ≤ P.real E := Iff.rfl

/-- Antitonicity of `IsProbableEvent` in the threshold `α`. -/
theorem IsProbableEvent.mono_threshold {P : Measure Ω} {α₁ α₂ : ℝ} {E : Set Ω}
    (h : IsProbableEvent P α₂ E) (hα : α₁ ≤ α₂) : IsProbableEvent P α₁ E :=
  hα.trans h

/-- Monotonicity of `IsProbableEvent` in the event `E` when `P` is a finite measure. -/
theorem IsProbableEvent.mono_event {P : Measure Ω} [IsFiniteMeasure P] {α : ℝ} {E₁ E₂ : Set Ω}
    (h : IsProbableEvent P α E₁) (hsub : E₁ ⊆ E₂) : IsProbableEvent P α E₂ :=
  h.trans (measureReal_mono hsub)

/-- The collection `ℰ_α = {E | α ≤ P.real E}` of all probable events (`\label{con_PECO}`). -/
def probableEventSet (P : Measure Ω) (α : ℝ) : Set (Set Ω) :=
  {E | IsProbableEvent P α E}

theorem probableEventSet_def (P : Measure Ω) (α : ℝ) :
    probableEventSet P α = {E | IsProbableEvent P α E} := rfl

@[simp, grind =] theorem mem_probableEventSet_iff {P : Measure Ω} {α : ℝ} {E : Set Ω} :
    E ∈ probableEventSet P α ↔ IsProbableEvent P α E := Iff.rfl

/-- General Probable Event Constraint (`\label{con_PECO}`): `x : X` satisfies `g j x (y ω) ≤ 0`
for every realization `ω ∈ E` of every probable event `E ∈ probableEventSet P α`. -/
def IsGeneralPECOFeasible (P : Measure Ω) (y : Ω → Ξ) (g : Fin m → X → Ξ → ℝ)
    (α : ℝ) (x : X) : Prop :=
  ∀ E ∈ probableEventSet P α, ∀ ω ∈ E, ChanceConstrained.JointSatisfied g x (y ω)

theorem isGeneralPECOFeasible_def (P : Measure Ω) (y : Ω → Ξ) (g : Fin m → X → Ξ → ℝ)
    (α : ℝ) (x : X) :
    IsGeneralPECOFeasible P y g α x ↔
      ∀ E ∈ probableEventSet P α, ∀ ω ∈ E, ChanceConstrained.JointSatisfied g x (y ω) :=
  Iff.rfl

@[simp, grind =] theorem isGeneralPECOFeasible_iff {P : Measure Ω} {y : Ω → Ξ}
    {g : Fin m → X → Ξ → ℝ} {α : ℝ} {x : X} :
    IsGeneralPECOFeasible P y g α x ↔
      ∀ E ∈ probableEventSet P α, ∀ ω ∈ E, ChanceConstrained.JointSatisfied g x (y ω) :=
  Iff.rfl

/-- Feasible set of the general PECO problem (`\label{PECO1}`). -/
def generalPecoFeasibleSet (P : Measure Ω) (y : Ω → Ξ) (g : Fin m → X → Ξ → ℝ)
    (α : ℝ) : Set X :=
  {x | IsGeneralPECOFeasible P y g α x}

theorem generalPecoFeasibleSet_def (P : Measure Ω) (y : Ω → Ξ) (g : Fin m → X → Ξ → ℝ)
    (α : ℝ) : generalPecoFeasibleSet P y g α = {x | IsGeneralPECOFeasible P y g α x} := rfl

@[simp, grind =] theorem mem_generalPecoFeasibleSet_iff {P : Measure Ω} {y : Ω → Ξ}
    {g : Fin m → X → Ξ → ℝ} {α : ℝ} {x : X} :
    x ∈ generalPecoFeasibleSet P y g α ↔ IsGeneralPECOFeasible P y g α x := Iff.rfl

/-- Antitonicity of `generalPecoFeasibleSet` in `α`: larger `α` yields a larger feasible set. -/
theorem generalPecoFeasibleSet_anti (P : Measure Ω) (y : Ω → Ξ) (g : Fin m → X → Ξ → ℝ)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    generalPecoFeasibleSet P y g α₁ ⊆ generalPecoFeasibleSet P y g α₂ :=
  fun _ hx E hE ω hω ↦ hx E (hE.mono_threshold hα) ω hω

end GeneralPECO

/-! ### Realization-based PECO, Proposition 1, and Robust Optimization (`\label{PECO2}`) -/

section RealizationPECO

variable {X Ξ : Type*} {m : ℕ}

/-- A realization `ξ : Ξ` is probable at threshold `α` under probability/density weight
`p : Ξ → ℝ` if `α ≤ p ξ` (`\label{PEC}`). -/
def IsProbableRealization (p : Ξ → ℝ) (α : ℝ) (ξ : Ξ) : Prop :=
  α ≤ p ξ

theorem isProbableRealization_def (p : Ξ → ℝ) (α : ℝ) (ξ : Ξ) :
    IsProbableRealization p α ξ ↔ α ≤ p ξ := Iff.rfl

@[simp, grind =] theorem isProbableRealization_iff {p : Ξ → ℝ} {α : ℝ} {ξ : Ξ} :
    IsProbableRealization p α ξ ↔ α ≤ p ξ := Iff.rfl

/-- The set `Ξ_α = {ξ : Ξ | α ≤ p ξ}` of probable realizations (`\label{PEC}`). -/
def probableRealizations (p : Ξ → ℝ) (α : ℝ) : Set Ξ :=
  {ξ | IsProbableRealization p α ξ}

theorem probableRealizations_def (p : Ξ → ℝ) (α : ℝ) :
    probableRealizations p α = {ξ | IsProbableRealization p α ξ} := rfl

@[simp, grind =] theorem mem_probableRealizations_iff {p : Ξ → ℝ} {α : ℝ} {ξ : Ξ} :
    ξ ∈ probableRealizations p α ↔ α ≤ p ξ := Iff.rfl

/-- Antitonicity of `probableRealizations`: `α₁ ≤ α₂ → Ξ_{α₂} ⊆ Ξ_{α₁}`. -/
theorem probableRealizations_anti (p : Ξ → ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    probableRealizations p α₂ ⊆ probableRealizations p α₁ :=
  fun _ hξ ↦ hα.trans hξ

/-- Probable Event Constraint feasibility (`\label{PEC}`): `x : X` satisfies all constraints
`g j x ξ ≤ 0` for every probable realization `ξ ∈ probableRealizations p α`. -/
def IsPECOFeasible (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ) (x : X) : Prop :=
  ∀ ξ ∈ probableRealizations p α, ChanceConstrained.JointSatisfied g x ξ

theorem isPECOFeasible_def (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ) (x : X) :
    IsPECOFeasible p g α x ↔
      ∀ ξ ∈ probableRealizations p α, ChanceConstrained.JointSatisfied g x ξ := Iff.rfl

@[simp, grind =] theorem isPECOFeasible_iff {p : Ξ → ℝ} {g : Fin m → X → Ξ → ℝ}
    {α : ℝ} {x : X} :
    IsPECOFeasible p g α x ↔
      ∀ ξ ∈ probableRealizations p α, ChanceConstrained.JointSatisfied g x ξ := Iff.rfl

/-- Equivalent characterization of `IsPECOFeasible` via `ChanceConstrained.jointSatisfiedEvent`. -/
theorem isPECOFeasible_iff_subset_jointSatisfiedEvent (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ)
    (α : ℝ) (x : X) :
    IsPECOFeasible p g α x ↔
      probableRealizations p α ⊆ ChanceConstrained.jointSatisfiedEvent g x := Iff.rfl

/-- The feasible set `𝒳_P(α) = {x : X | ∀ ξ ∈ Ξ_α, g(x, ξ) ≤ 0}` of PECO
(`\label{feasisetpccsp}`). -/
def pecoFeasibleSet (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ) : Set X :=
  {x | IsPECOFeasible p g α x}

theorem pecoFeasibleSet_def (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ) :
    pecoFeasibleSet p g α = {x | IsPECOFeasible p g α x} := rfl

@[simp, grind =] theorem mem_pecoFeasibleSet_iff {p : Ξ → ℝ} {g : Fin m → X → Ξ → ℝ}
    {α : ℝ} {x : X} :
    x ∈ pecoFeasibleSet p g α ↔ IsPECOFeasible p g α x := Iff.rfl

/-- Proposition 1 (`\label{pro:feasisetpccsp}`): if `α₁ ≤ α₂`, then
`pecoFeasibleSet p g α₁ ⊆ pecoFeasibleSet p g α₂` (i.e., `𝒳_P(α₂) ⊇ 𝒳_P(α₁)`). -/
theorem pecoFeasibleSet_anti (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    pecoFeasibleSet p g α₁ ⊆ pecoFeasibleSet p g α₂ :=
  fun _ hx ξ hξ ↦ hx ξ (probableRealizations_anti p hα hξ)

/-- Classic Robust Optimization (RO) feasible set (`\label{RO}`) over uncertainty set `Ξ₀`. -/
def roFeasibleSet (Ξ₀ : Set Ξ) (g : Fin m → X → Ξ → ℝ) : Set X :=
  {x | ∀ ξ ∈ Ξ₀, ChanceConstrained.JointSatisfied g x ξ}

theorem roFeasibleSet_def (Ξ₀ : Set Ξ) (g : Fin m → X → Ξ → ℝ) :
    roFeasibleSet Ξ₀ g = {x | ∀ ξ ∈ Ξ₀, ChanceConstrained.JointSatisfied g x ξ} := rfl

@[simp, grind =] theorem mem_roFeasibleSet_iff {Ξ₀ : Set Ξ} {g : Fin m → X → Ξ → ℝ} {x : X} :
    x ∈ roFeasibleSet Ξ₀ g ↔ ∀ ξ ∈ Ξ₀, ChanceConstrained.JointSatisfied g x ξ := Iff.rfl

/-- Whenever all probable realizations lie inside the deterministic uncertainty set `Ξ₀`,
every RO-feasible solution is PECO-feasible (`\label{RO}`). -/
theorem roFeasibleSet_subset_pecoFeasibleSet (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ)
    (Ξ₀ : Set Ξ) (hsub : probableRealizations p α ⊆ Ξ₀) :
    roFeasibleSet Ξ₀ g ⊆ pecoFeasibleSet p g α :=
  fun _ hx ξ hξ ↦ hx ξ (hsub hξ)

/-- Bridge between `IsGeneralPECOFeasible` on singleton events `{ξ}` and `IsPECOFeasible`
for `p ξ = P.real {ξ}` (`\label{PECO2}`). -/
theorem isGeneralPECOFeasible_singleton_imp_isPECOFeasible [MeasurableSpace Ξ] (P : Measure Ξ)
    (g : Fin m → X → Ξ → ℝ) (α : ℝ) (x : X)
    (h : IsGeneralPECOFeasible P id g α x) :
    IsPECOFeasible (fun ξ ↦ P.real {ξ}) g α x :=
  fun ξ hξ ↦ h {ξ} hξ ξ rfl

end RealizationPECO

/-! ### Comparison with Chance-Constrained Optimization (Proposition 2, `\label{pro:CD}`) -/

section ComparisonCCO

variable {X Ξ : Type*} [MeasurableSpace Ξ] {m : ℕ}

/-- Proposition 2, Part 1 (`\label{pro:CD}`): if the probable realization set `Ξ_α` has probability
at least `1 - β` (in particular, equal to `1 - β` as in Eq. 8), then every PECO-feasible point `x`
is chance-constraint feasible (`IsMeasureJCCFeasible P g β x`). -/
theorem pecoFeasibleSet_subset_measureJCCFeasible {P : Measure Ξ} [IsFiniteMeasure P]
    {p : Ξ → ℝ} {g : Fin m → X → Ξ → ℝ} {α β : ℝ}
    (hcal : 1 - β ≤ P.real (probableRealizations p α))
    {x : X} (hx : x ∈ pecoFeasibleSet p g α) :
    ChanceConstrained.IsMeasureJCCFeasible P g β x :=
  hcal.trans (measureReal_mono hx)

/-- Density-integral specialization of Proposition 2, Part 1 (`\label{pro:CD}`, Eq. 8):
when `P` has density `p` with respect to a reference measure `μ` and
`∫ ξ in probableRealizations p α, p ξ ∂μ = 1 - β`, every PECO-feasible `x` belongs to the CCO
feasible set `𝒳_C`. -/
theorem pecoFeasibleSet_subset_measureJCCFeasible_of_density {P μ : Measure Ξ} [IsFiniteMeasure P]
    {p : Ξ → ℝ} (hdens : ∀ S : Set Ξ, MeasurableSet S → P.real S = ∫ ξ in S, p ξ ∂μ)
    {g : Fin m → X → Ξ → ℝ} {α β : ℝ}
    (hmα : MeasurableSet (probableRealizations p α))
    (hcal : ∫ ξ in probableRealizations p α, p ξ ∂μ = 1 - β)
    {x : X} (hx : x ∈ pecoFeasibleSet p g α) :
    ChanceConstrained.IsMeasureJCCFeasible P g β x :=
  pecoFeasibleSet_subset_measureJCCFeasible (by rw [hdens _ hmα, hcal]) hx

/-- Proposition 2, Part 2 (`\label{pro:CD}`): under calibration
`P.real (probableRealizations p α) = 1 - β`, level-set separation (`p ξ₂ ≤ p ξ₁` for all
`ξ₁ ∈ ℳ(x)` and `ξ₂ ∈ ℳ(x)ᶜ`), and positivity of `P` on non-empty measurable subsets of
`probableRealizations p α`, membership in the PECO feasible set `𝒳_P(α)` is equivalent to
membership in the CCO feasible set `𝒳_C`. -/
theorem mem_pecoFeasibleSet_iff_isMeasureJCCFeasible {P : Measure Ξ} [IsFiniteMeasure P]
    {p : Ξ → ℝ} {g : Fin m → X → Ξ → ℝ} {α β : ℝ}
    (hcal : P.real (probableRealizations p α) = 1 - β)
    (hmα : MeasurableSet (probableRealizations p α))
    (hpos : ∀ S : Set Ξ, S ⊆ probableRealizations p α → S.Nonempty → MeasurableSet S → 0 < P.real S)
    {x : X} (hm : MeasurableSet (ChanceConstrained.jointSatisfiedEvent g x))
    (hsep : ∀ ξ₁ ∈ ChanceConstrained.jointSatisfiedEvent g x,
      ∀ ξ₂ ∈ (ChanceConstrained.jointSatisfiedEvent g x)ᶜ, p ξ₂ ≤ p ξ₁) :
    x ∈ pecoFeasibleSet p g α ↔ ChanceConstrained.IsMeasureJCCFeasible P g β x := by
  refine ⟨pecoFeasibleSet_subset_measureJCCFeasible hcal.ge, fun hcco ↦ ?_⟩
  by_contra hnot
  rw [mem_pecoFeasibleSet_iff, isPECOFeasible_iff_subset_jointSatisfiedEvent, not_subset] at hnot
  rcases hnot with ⟨ξ₂, hξ₂α, hξ₂not⟩
  have hsub : ChanceConstrained.jointSatisfiedEvent g x ⊆ probableRealizations p α := fun ξ₁ hξ₁ ↦
    le_trans hξ₂α (hsep ξ₁ hξ₁ ξ₂ hξ₂not)
  have hdiff_ne : (probableRealizations p α \ ChanceConstrained.jointSatisfiedEvent g x).Nonempty :=
    ⟨ξ₂, hξ₂α, hξ₂not⟩
  have hdiff_pos :
      0 < P.real (probableRealizations p α \ ChanceConstrained.jointSatisfiedEvent g x) :=
    hpos _ sdiff_subset hdiff_ne (hmα.diff hm)
  have hsplit : P.real (probableRealizations p α) =
      P.real (ChanceConstrained.jointSatisfiedEvent g x) +
        P.real (probableRealizations p α \ ChanceConstrained.jointSatisfiedEvent g x) := by
    have hunion : ChanceConstrained.jointSatisfiedEvent g x ∪
        (probableRealizations p α \ ChanceConstrained.jointSatisfiedEvent g x) =
        probableRealizations p α := union_sdiff_cancel hsub
    conv_lhs => rw [← hunion]
    exact measureReal_union disjoint_sdiff_self_right (hmα.diff hm)
  rw [ChanceConstrained.isMeasureJCCFeasible_iff] at hcco
  linarith

/-- Discrete-distribution specialization of Proposition 2, Part 2 (`\label{pro:CD}`): when
`0 < α`, `p ξ = P.real {ξ}`, and `P` is atomic on `probableRealizations p α`, the null-set
exclusion hypothesis holds automatically from `0 < α`. -/
theorem mem_pecoFeasibleSet_iff_isMeasureJCCFeasible_of_pos_alpha {P : Measure Ξ}
    [IsFiniteMeasure P] {p : Ξ → ℝ} (hp : ∀ ξ, P.real {ξ} = p ξ)
    {g : Fin m → X → Ξ → ℝ} {α β : ℝ} (hα : 0 < α)
    (hcal : P.real (probableRealizations p α) = 1 - β)
    (hmα : MeasurableSet (probableRealizations p α))
    {x : X} (hm : MeasurableSet (ChanceConstrained.jointSatisfiedEvent g x))
    (hsep : ∀ ξ₁ ∈ ChanceConstrained.jointSatisfiedEvent g x,
      ∀ ξ₂ ∈ (ChanceConstrained.jointSatisfiedEvent g x)ᶜ, p ξ₂ ≤ p ξ₁) :
    x ∈ pecoFeasibleSet p g α ↔ ChanceConstrained.IsMeasureJCCFeasible P g β x := by
  refine mem_pecoFeasibleSet_iff_isMeasureJCCFeasible hcal hmα ?_ hm hsep
  rintro S hS ⟨ξ, hξS⟩ _
  have hξpos : 0 < P.real {ξ} := by
    rw [hp]
    exact lt_of_lt_of_le hα (hS hξS)
  exact lt_of_lt_of_le hξpos (measureReal_mono (singleton_subset_iff.mpr hξS))

end ComparisonCCO

end Papers.arxiv_2604_18997

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.MomentDuality.Compactness
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Generalized Moment Ambiguity Sets, Regularity, and Wasserstein Lifting

Lean 4 formalization of Section 3 (Definition 1, Remark 1, Assumption 1, and RO/DRO problem
formulations) and Section 6 ambiguity-set definitions (`\eqref{p_m_ambiguity}`,
`\label{p_w_ambiguity}`) of Yiqi Tian and Bo Zeng, *A Primal Perspective on Distributionally
Robust Optimization: An Investigation on Modeling and Solution Strategies*, `arXiv:2608.04123`.

## Main declarations

In namespace `Papers.«arxiv-2608.04123»`:
- `genMomentAmbiguitySet`, `mem_genMomentAmbiguitySet_of_measurable_iff`,
  `genMomentAmbiguitySet_eq_momentAmbiguitySet`.
- `roFeasible`, `mem_roFeasible_iff_ereal_sSup`, `mem_roFeasible_iff_bddAbove_and_sSup_le`,
  `roOptVal`.
- `droFeasible`, `mem_droFeasible_iff_bddAbove_and_sSup_le`, `droOptVal`.
- `IsMomentRegular`, `IsMomentRegular.integrable`, `IsMomentRegular.exists_integral_abs_le`,
  `mem_droFeasible_of_isMomentRegular_iff`.
- `liftedWassersteinMomentFn`, `liftedWassersteinMomentRhs`,
  `wassersteinEDist_fst_le_of_mem_liftedMomentAmbiguitySet`,
  `image_fst_liftedMomentAmbiguitySet_eq_wassersteinBall`.
- `momentIntervalAmbiguitySet`, `momentIntervalAmbiguitySet_eq_genMomentAmbiguitySet`,
  `wassersteinBallAmbiguitySet`.

## Source correspondence

- `\label{eq_DRO}`, `\label{DRO_constraint}`: `droFeasible`, `droOptVal`,
  `mem_droFeasible_iff_bddAbove_and_sSup_le`.
- `\label{ambiguity_set_define}`, `\label{p_gm_ambiguity}`: `genMomentAmbiguitySet`,
  `mem_genMomentAmbiguitySet_of_measurable_iff`, `genMomentAmbiguitySet_eq_momentAmbiguitySet`.
- `\label{rem:regularity-unification}`: `liftedWassersteinMomentFn`, `liftedWassersteinMomentRhs`,
  `wassersteinEDist_fst_le_of_mem_liftedMomentAmbiguitySet`,
  `image_fst_liftedMomentAmbiguitySet_eq_wassersteinBall`.
- `\label{assumption:regularity}`: `IsMomentRegular`, `IsMomentRegular.integrable`,
  `IsMomentRegular.exists_integral_abs_le`, `mem_droFeasible_of_isMomentRegular_iff`.
- `\label{eq_RO}`, `\label{RO_constraint}`: `roFeasible`, `roOptVal`,
  `mem_roFeasible_iff_ereal_sSup`, `mem_roFeasible_iff_bddAbove_and_sSup_le`.
- `\label{p_m_ambiguity}`, `\label{p_w_ambiguity}`: `momentIntervalAmbiguitySet`,
  `momentIntervalAmbiguitySet_eq_genMomentAmbiguitySet`, `wassersteinBallAmbiguitySet`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2608_04123

/-! ### 1. Generalized Moment Ambiguity Sets, RO/DRO Formulations, and Regularity -/

section GeneralizedMomentAndRegularity

/-- Generalized moment ambiguity set (`\label{ambiguity_set_define}`, `\eqref{p_gm_ambiguity}`):
probability measures `μ` on `𝒜` with `μ`-integrable negative part `g_t⁻`, finite positive-part
Lebesgue integral `∫⁻ g_t⁺ dμ ≠ ⊤`, and `∫ a, g t a ∂μ ≤ γ t`. -/
def genMomentAmbiguitySet {Ξ ι : Type*} [MeasurableSpace Ξ]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) : Set (Measure Ξ) :=
  {μ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧ (∀ t, AEStronglyMeasurable (g t) μ) ∧
    (∀ t, Integrable (fun a ↦ max (-g t a) 0) μ) ∧
    ∀ t, ∫⁻ a, ENNReal.ofReal (max (g t a) 0) ∂μ ≠ ⊤ ∧ ∫ a, g t a ∂μ ≤ γ t}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».genMomentAmbiguitySet`. -/
lemma genMomentAmbiguitySet_def {Ξ ι : Type*} [MeasurableSpace Ξ]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) :
    genMomentAmbiguitySet 𝒜 g γ =
      {μ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧ (∀ t, AEStronglyMeasurable (g t) μ) ∧
        (∀ t, Integrable (fun a ↦ max (-g t a) 0) μ) ∧
        ∀ t, ∫⁻ a, ENNReal.ofReal (max (g t a) 0) ∂μ ≠ ⊤ ∧ ∫ a, g t a ∂μ ≤ γ t} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».genMomentAmbiguitySet`. -/
@[simp, grind =] lemma mem_genMomentAmbiguitySet_iff {Ξ ι : Type*} [MeasurableSpace Ξ]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {μ : Measure Ξ} :
    μ ∈ genMomentAmbiguitySet 𝒜 g γ ↔
      IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧ (∀ t, AEStronglyMeasurable (g t) μ) ∧
        (∀ t, Integrable (fun a ↦ max (-g t a) 0) μ) ∧
        ∀ t, ∫⁻ a, ENNReal.ofReal (max (g t a) 0) ∂μ ≠ ⊤ ∧ ∫ a, g t a ∂μ ≤ γ t := .rfl

/-- For measurable `g t`, `AEStronglyMeasurable (g t) μ` is automatic in `genMomentAmbiguitySet`. -/
theorem mem_genMomentAmbiguitySet_of_measurable_iff {Ξ ι : Type*} [MeasurableSpace Ξ]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} (hg : ∀ t, Measurable (g t)) {μ : Measure Ξ} :
    μ ∈ genMomentAmbiguitySet 𝒜 g γ ↔
      IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧ (∀ t, Integrable (fun a ↦ max (-g t a) 0) μ) ∧
        ∀ t, ∫⁻ a, ENNReal.ofReal (max (g t a) 0) ∂μ ≠ ⊤ ∧ ∫ a, g t a ∂μ ≤ γ t := by
  rw [mem_genMomentAmbiguitySet_iff]
  exact ⟨fun ⟨hp, hs, _, hn, hle⟩ ↦ ⟨hp, hs, hn, hle⟩,
    fun ⟨hp, hs, hn, hle⟩ ↦ ⟨hp, hs, fun t ↦ (hg t).aestronglyMeasurable, hn, hle⟩⟩

private lemma max_pos_sub_max_neg_eq_self (y : ℝ) : max y 0 - max (-y) 0 = y := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
  · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]

/-- Equivalence of Definition 1 (`\eqref{p_gm_ambiguity}`) and `Optimization.momentAmbiguitySet`. -/
theorem genMomentAmbiguitySet_eq_momentAmbiguitySet {Ξ ι : Type*} [MeasurableSpace Ξ]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) :
    genMomentAmbiguitySet 𝒜 g γ = Optimization.momentAmbiguitySet 𝒜 g γ := by
  ext μ; rw [mem_genMomentAmbiguitySet_iff, Optimization.mem_momentAmbiguitySet_iff]
  refine ⟨fun ⟨hprob, hsupp, hmeas, hneg, hpos_le⟩ ↦ ⟨hprob, hsupp, ?_, fun t ↦ (hpos_le t).2⟩,
    fun ⟨hprob, hsupp, hint, hle⟩ ↦ ⟨hprob, hsupp, fun t ↦ (hint t).aestronglyMeasurable,
      fun t ↦ (hint t).neg.sup (integrable_const 0), ?_⟩⟩
  · intro t
    have hpos_int : Integrable (fun a ↦ max (g t a) 0) μ := by
      refine ⟨(hmeas t).sup aestronglyMeasurable_const, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun a ↦ (‖max (g t a) 0‖ₑ : ℝ≥0∞)) = fun a ↦ ENNReal.ofReal (max (g t a) 0) :=
        funext fun a ↦ Real.eNorm_of_nonneg (le_max_right _ _)
      rw [heq]; exact (hpos_le t).1.lt_top
    have hfn : ((fun a ↦ max (g t a) 0) - fun a ↦ max (-g t a) 0) = g t :=
      funext fun a ↦ max_pos_sub_max_neg_eq_self (g t a)
    exact hfn ▸ hpos_int.sub (hneg t)
  · intro t
    have hpos_int : Integrable (fun a ↦ max (g t a) 0) μ := (hint t).sup (integrable_const 0)
    refine ⟨?_, hle t⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hpos_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_ne_top

/-- Robust optimization feasible set (`\label{eq_RO}`, `\eqref{RO_constraint}`). -/
def roFeasible {X Ξ 𝔪 : Type*} (𝒳 : Set X) (𝒜 : 𝔪 → Set Ξ) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    Set X := {x ∈ 𝒳 | ∀ m, ∀ a ∈ 𝒜 m, f m a x ≤ b m}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».roFeasible`. -/
lemma roFeasible_def {X Ξ 𝔪 : Type*} (𝒳 : Set X) (𝒜 : 𝔪 → Set Ξ) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    roFeasible 𝒳 𝒜 f b = {x ∈ 𝒳 | ∀ m, ∀ a ∈ 𝒜 m, f m a x ≤ b m} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».roFeasible`. -/
@[simp, grind =] lemma mem_roFeasible_iff {X Ξ 𝔪 : Type*} {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ roFeasible 𝒳 𝒜 f b ↔ x ∈ 𝒳 ∧ ∀ m, ∀ a ∈ 𝒜 m, f m a x ≤ b m := .rfl

/-- `EReal` supremum characterization of `roFeasible` (`\eqref{RO_constraint}`). -/
theorem mem_roFeasible_iff_ereal_sSup {X Ξ 𝔪 : Type*} {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ}
    {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ roFeasible 𝒳 𝒜 f b ↔
      x ∈ 𝒳 ∧ ∀ m, sSup ((fun a ↦ (f m a x : EReal)) '' 𝒜 m) ≤ (b m : EReal) := by
  rw [mem_roFeasible_iff]; refine and_congr_right' (forall_congr' fun m ↦ ?_)
  rw [sSup_le_iff, Set.forall_mem_image]; exact forall₂_congr fun _ _ ↦ EReal.coe_le_coe_iff.symm

/-- Real `sSup` characterization of `roFeasible` when each `𝒜 m` is nonempty. -/
theorem mem_roFeasible_iff_bddAbove_and_sSup_le {X Ξ 𝔪 : Type*} {𝒳 : Set X} {𝒜 : 𝔪 → Set Ξ}
    (h𝒜 : ∀ m, (𝒜 m).Nonempty) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ roFeasible 𝒳 𝒜 f b ↔ x ∈ 𝒳 ∧
      ∀ m, BddAbove ((fun a ↦ f m a x) '' 𝒜 m) ∧ sSup ((fun a ↦ f m a x) '' 𝒜 m) ≤ b m := by
  rw [mem_roFeasible_iff]
  refine and_congr_right' (forall_congr' fun m ↦ ⟨fun h ↦ ?_, fun ⟨hbdd, hle⟩ a ha ↦ ?_⟩)
  · exact ⟨⟨b m, forall_mem_image.mpr h⟩, csSup_le ((h𝒜 m).image _) (forall_mem_image.mpr h)⟩
  · exact (le_csSup hbdd ⟨a, ha, rfl⟩).trans hle

/-- Optimal objective value of the general RO problem (`\label{eq_RO}`) in `EReal`. -/
noncomputable def roOptVal {E Ξ 𝔪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (𝒳 : Set E) (𝒜 : 𝔪 → Set Ξ) (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ) (c : E) : EReal :=
  sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' roFeasible 𝒳 𝒜 f b)

/-- Definitional `sInf` formula for `Papers.«arxiv-2608.04123».roOptVal`. -/
lemma roOptVal_def {E Ξ 𝔪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (𝒳 : Set E) (𝒜 : 𝔪 → Set Ξ) (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ) (c : E) :
    roOptVal 𝒳 𝒜 f b c = sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' roFeasible 𝒳 𝒜 f b) := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».roOptVal`. -/
@[simp, grind =] lemma roOptVal_apply {E Ξ 𝔪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (𝒳 : Set E) (𝒜 : 𝔪 → Set Ξ) (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ) (c : E) :
    roOptVal 𝒳 𝒜 f b c = sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' roFeasible 𝒳 𝒜 f b) := rfl

/-- Standard DRO feasible set (`\label{eq_DRO}`, `\eqref{DRO_constraint}`). -/
def droFeasible {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ] (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ))
    (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) : Set X :=
  {x ∈ 𝒳 | ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ ∧ ∫ a, f m a x ∂μ ≤ b m}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».droFeasible`. -/
lemma droFeasible_def {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ] (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ))
    (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    droFeasible 𝒳 P f b =
      {x ∈ 𝒳 | ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ ∧ ∫ a, f m a x ∂μ ≤ b m} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».droFeasible`. -/
@[simp, grind =] lemma mem_droFeasible_iff {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ] {𝒳 : Set X}
    {P : 𝔪 → Set (Measure Ξ)} {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ droFeasible 𝒳 P f b ↔
      x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ ∧ ∫ a, f m a x ∂μ ≤ b m := .rfl

/-- Real `sSup` characterization of `droFeasible` when each ambiguity set `P m` is nonempty. -/
theorem mem_droFeasible_iff_bddAbove_and_sSup_le {X Ξ 𝔪 : Type*} [MeasurableSpace Ξ] {𝒳 : Set X}
    {P : 𝔪 → Set (Measure Ξ)} (hP : ∀ m, (P m).Nonempty) {f : 𝔪 → Ξ → X → ℝ} {b : 𝔪 → ℝ} {x : X} :
    x ∈ droFeasible 𝒳 P f b ↔ x ∈ 𝒳 ∧ ∀ m, (∀ μ ∈ P m, Integrable (fun a ↦ f m a x) μ) ∧
      BddAbove ((fun μ ↦ ∫ a, f m a x ∂μ) '' P m) ∧
      sSup ((fun μ ↦ ∫ a, f m a x ∂μ) '' P m) ≤ b m := by
  rw [mem_droFeasible_iff]; refine and_congr_right' (forall_congr' fun m ↦
    ⟨fun h ↦ ?_, fun ⟨hi, hb, hle⟩ μ hμ ↦ ⟨hi μ hμ, (le_csSup hb ⟨μ, hμ, rfl⟩).trans hle⟩⟩)
  exact ⟨fun μ hμ ↦ (h μ hμ).1, ⟨b m, forall_mem_image.mpr fun μ hμ ↦ (h μ hμ).2⟩,
    csSup_le ((hP m).image _) (forall_mem_image.mpr fun μ hμ ↦ (h μ hμ).2)⟩

/-- Optimal objective value of the standard DRO problem (`\label{eq_DRO}`) in `EReal`. -/
noncomputable def droOptVal {E Ξ 𝔪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ξ] (𝒳 : Set E) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ)
    (c : E) : EReal := sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' droFeasible 𝒳 P f b)

/-- Definitional `sInf` formula for `Papers.«arxiv-2608.04123».droOptVal`. -/
lemma droOptVal_def {E Ξ 𝔪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ξ] (𝒳 : Set E) (P : 𝔪 → Set (Measure Ξ)) (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ)
    (c : E) :
    droOptVal 𝒳 P f b c = sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' droFeasible 𝒳 P f b) := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».droOptVal`. -/
@[simp, grind =] lemma droOptVal_apply {E Ξ 𝔪 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (𝒳 : Set E) (P : 𝔪 → Set (Measure Ξ))
    (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ) (c : E) :
    droOptVal 𝒳 P f b c = sInf ((fun x : E ↦ (inner ℝ c x : EReal)) '' droFeasible 𝒳 P f b) := rfl

/-- Standing Assumption 1 (`\label{assumption:regularity}`): nonempty ambiguity set, closed nonempty
sample space, upper/lower semicontinuity, and controlled growth of `|f a x|` by `|g t a|`. -/
def IsMomentRegular {X E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [Fintype ι]
    (𝒳 : Set X) (𝒜 : Set E) (g : ι → E → ℝ) (γ : ι → ℝ) (f : E → X → ℝ) : Prop :=
  (Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty ∧ 𝒜.Nonempty ∧ IsClosed 𝒜 ∧
    (∀ x ∈ 𝒳, UpperSemicontinuousOn (fun a ↦ f a x) 𝒜) ∧
    (∀ t, LowerSemicontinuousOn (g t) 𝒜) ∧
    ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : ι → ℝ), (∀ t, 0 ≤ β t) ∧ ∀ a ∈ 𝒜, |f a x| ≤ β₀ + ∑ t, β t * |g t a|

/-- Definitional equality for `Papers.«arxiv-2608.04123».IsMomentRegular`. -/
lemma isMomentRegular_def {X E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [Fintype ι]
    (𝒳 : Set X) (𝒜 : Set E) (g : ι → E → ℝ) (γ : ι → ℝ) (f : E → X → ℝ) :
    IsMomentRegular 𝒳 𝒜 g γ f =
      ((Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty ∧ 𝒜.Nonempty ∧ IsClosed 𝒜 ∧
        (∀ x ∈ 𝒳, UpperSemicontinuousOn (fun a ↦ f a x) 𝒜) ∧
        (∀ t, LowerSemicontinuousOn (g t) 𝒜) ∧ ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : ι → ℝ),
          (∀ t, 0 ≤ β t) ∧ ∀ a ∈ 𝒜, |f a x| ≤ β₀ + ∑ t, β t * |g t a|) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».IsMomentRegular`. -/
@[simp, grind =] lemma isMomentRegular_iff {X E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [Fintype ι] {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {γ : ι → ℝ} {f : E → X → ℝ} :
    IsMomentRegular 𝒳 𝒜 g γ f ↔
      (Optimization.momentAmbiguitySet 𝒜 g γ).Nonempty ∧ 𝒜.Nonempty ∧ IsClosed 𝒜 ∧
        (∀ x ∈ 𝒳, UpperSemicontinuousOn (fun a ↦ f a x) 𝒜) ∧
        (∀ t, LowerSemicontinuousOn (g t) 𝒜) ∧ ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : ι → ℝ),
          (∀ t, 0 ≤ β t) ∧ ∀ a ∈ 𝒜, |f a x| ≤ β₀ + ∑ t, β t * |g t a| := .rfl

/-- Under `IsMomentRegular`, `a ↦ f a x` is `μ`-integrable for all `x ∈ 𝒳` and `μ` in the set. -/
theorem IsMomentRegular.integrable {X E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Fintype ι] {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ} {γ : ι → ℝ}
    {f : E → X → ℝ} (hreg : IsMomentRegular 𝒳 𝒜 g γ f) {x : X} (hx : x ∈ 𝒳) {μ : Measure E}
    (hμ : μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ) : Integrable (fun a ↦ f a x) μ := by
  obtain ⟨_, _, hclosed, husc, _, hgrowth⟩ := isMomentRegular_iff.mp hreg
  obtain ⟨β₀, β, _, hbound⟩ := hgrowth x hx
  exact Optimization.integrable_of_abs_le_add_sum hclosed (husc x hx) hbound hμ

/-- Integral domination under Assumption 1 (`\label{assumption:regularity}`). -/
theorem IsMomentRegular.exists_integral_abs_le {X E ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] {𝒳 : Set X} {𝒜 : Set E} {g : ι → E → ℝ}
    {γ : ι → ℝ} {f : E → X → ℝ} (hreg : IsMomentRegular 𝒳 𝒜 g γ f) {x : X} (hx : x ∈ 𝒳) :
    ∃ (β₀ : ℝ) (β : ι → ℝ), (∀ t, 0 ≤ β t) ∧ ∀ μ ∈ Optimization.momentAmbiguitySet 𝒜 g γ,
      ∫ a, |f a x| ∂μ ≤ β₀ + ∑ t, β t * ∫ a, |g t a| ∂μ := by
  obtain ⟨β₀, β, hβ, hbound⟩ := (isMomentRegular_iff.mp hreg).2.2.2.2.2 x hx
  refine ⟨β₀, β, hβ, fun μ hμ ↦ ?_⟩
  have hf_int : Integrable (fun a ↦ f a x) μ := hreg.integrable hx hμ
  obtain ⟨hprob, hsupp, hg_int, _⟩ := Optimization.mem_momentAmbiguitySet_iff.mp hμ
  have hsum_int : Integrable (fun a ↦ ∑ t, β t * |g t a|) μ :=
    integrable_finsetSum _ fun t _ ↦ (hg_int t).abs.const_mul (β t)
  calc ∫ a, |f a x| ∂μ
      ≤ ∫ a, (β₀ + ∑ t, β t * |g t a|) ∂μ :=
        integral_mono_ae hf_int.abs ((integrable_const β₀).add hsum_int)
          ((ae_iff.mpr hsupp).mono fun a ha ↦ hbound a ha)
    _ = β₀ + ∑ t, β t * ∫ a, |g t a| ∂μ := by
        rw [integral_add (integrable_const β₀) hsum_int, integral_const, smul_eq_mul,
          probReal_univ, one_mul, integral_finsetSum _ fun t _ ↦ (hg_int t).abs.const_mul (β t)]
        simp_rw [integral_const_mul]

/-- Under Assumption 1 (`IsMomentRegular`), `Integrable` in `droFeasible` holds automatically. -/
theorem mem_droFeasible_of_isMomentRegular_iff {X E 𝔪 : Type*} {ι : 𝔪 → Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [∀ m, Fintype (ι m)]
    {𝒳 : Set X} {𝒜 : 𝔪 → Set E} {g : ∀ m, ι m → E → ℝ} {γ : ∀ m, ι m → ℝ}
    {f : 𝔪 → E → X → ℝ} (hreg : ∀ m, IsMomentRegular 𝒳 (𝒜 m) (g m) (γ m) (f m))
    {b : 𝔪 → ℝ} {x : X} :
    x ∈ droFeasible 𝒳 (fun m ↦ Optimization.momentAmbiguitySet (𝒜 m) (g m) (γ m)) f b ↔
      x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ Optimization.momentAmbiguitySet (𝒜 m) (g m) (γ m),
        ∫ a, f m a x ∂μ ≤ b m := by
  rw [mem_droFeasible_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun m μ hμ ↦ (h m μ hμ).2⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun m μ hμ ↦ ⟨(hreg m).integrable hx hμ, h m μ hμ⟩⟩⟩
end GeneralizedMomentAndRegularity

/-! ### 2. Remark 1: Lifting Finite-Nominal Wasserstein Balls into Moment Ambiguity Sets -/

section WassersteinLifting

/-- Moment test functions on `Ξ × Ξ` lifting a $p$-Wasserstein ball around a finite nominal
distribution with support `atoms : κ → Ξ` (`\label{rem:regularity-unification}`). -/
noncomputable def liftedWassersteinMomentFn {Ξ κ : Type*} [Dist Ξ]
    (atoms : κ → Ξ) (p : ℝ) : (Unit ⊕ κ ⊕ κ) → Ξ × Ξ → ℝ
  | Sum.inl () => fun z ↦ dist z.1 z.2 ^ p
  | Sum.inr (Sum.inl k) => fun z ↦ ({atoms k} : Set Ξ).indicator 1 z.2
  | Sum.inr (Sum.inr k) => fun z ↦ -({atoms k} : Set Ξ).indicator 1 z.2

/-- Definitional formula for `Papers.«arxiv-2608.04123».liftedWassersteinMomentFn`. -/
lemma liftedWassersteinMomentFn_def {Ξ κ : Type*} [Dist Ξ]
    (atoms : κ → Ξ) (p : ℝ) (idx : Unit ⊕ κ ⊕ κ) (z : Ξ × Ξ) :
    liftedWassersteinMomentFn atoms p idx z = match idx with
      | Sum.inl () => dist z.1 z.2 ^ p
      | Sum.inr (Sum.inl k) => ({atoms k} : Set Ξ).indicator 1 z.2
      | Sum.inr (Sum.inr k) => -({atoms k} : Set Ξ).indicator 1 z.2 := by
  rcases idx with ⟨⟩ | (k | k) <;> rfl

/-- Transport-cost branch of `Papers.«arxiv-2608.04123».liftedWassersteinMomentFn`. -/
@[simp, grind =] lemma liftedWassersteinMomentFn_inl {Ξ κ : Type*} [Dist Ξ]
    (atoms : κ → Ξ) (p : ℝ) (z : Ξ × Ξ) :
    liftedWassersteinMomentFn atoms p (Sum.inl ()) z = dist z.1 z.2 ^ p := rfl

/-- Upper-marginal branch of `Papers.«arxiv-2608.04123».liftedWassersteinMomentFn`. -/
@[simp, grind =] lemma liftedWassersteinMomentFn_inr_inl {Ξ κ : Type*} [Dist Ξ]
    (atoms : κ → Ξ) (p : ℝ) (k : κ) (z : Ξ × Ξ) :
    liftedWassersteinMomentFn atoms p (Sum.inr (Sum.inl k)) z =
      ({atoms k} : Set Ξ).indicator 1 z.2 := rfl

/-- Lower-marginal branch of `Papers.«arxiv-2608.04123».liftedWassersteinMomentFn`. -/
@[simp, grind =] lemma liftedWassersteinMomentFn_inr_inr {Ξ κ : Type*} [Dist Ξ]
    (atoms : κ → Ξ) (p : ℝ) (k : κ) (z : Ξ × Ξ) :
    liftedWassersteinMomentFn atoms p (Sum.inr (Sum.inr k)) z =
      -({atoms k} : Set Ξ).indicator 1 z.2 := rfl

/-- Moment bounds for `liftedWassersteinMomentFn` (`\label{rem:regularity-unification}`). -/
noncomputable def liftedWassersteinMomentRhs {κ : Type*} (w : κ → ℝ) (p θ : ℝ) :
    (Unit ⊕ κ ⊕ κ) → ℝ
  | Sum.inl () => θ ^ p
  | Sum.inr (Sum.inl k) => w k
  | Sum.inr (Sum.inr k) => -w k

/-- Definitional formula for `Papers.«arxiv-2608.04123».liftedWassersteinMomentRhs`. -/
lemma liftedWassersteinMomentRhs_def {κ : Type*} (w : κ → ℝ) (p θ : ℝ) (idx : Unit ⊕ κ ⊕ κ) :
    liftedWassersteinMomentRhs w p θ idx = match idx with
      | Sum.inl () => θ ^ p
      | Sum.inr (Sum.inl k) => w k
      | Sum.inr (Sum.inr k) => -w k := by rcases idx with ⟨⟩ | (k | k) <;> rfl

/-- Transport-cost bound branch of `Papers.«arxiv-2608.04123».liftedWassersteinMomentRhs`. -/
@[simp, grind =] lemma liftedWassersteinMomentRhs_inl {κ : Type*} (w : κ → ℝ) (p θ : ℝ) :
    liftedWassersteinMomentRhs w p θ (Sum.inl ()) = θ ^ p := rfl

/-- Upper-marginal bound branch of `Papers.«arxiv-2608.04123».liftedWassersteinMomentRhs`. -/
@[simp, grind =] lemma liftedWassersteinMomentRhs_inr_inl {κ : Type*} (w : κ → ℝ) (p θ : ℝ)
    (k : κ) : liftedWassersteinMomentRhs w p θ (Sum.inr (Sum.inl k)) = w k := rfl

/-- Lower-marginal bound branch of `Papers.«arxiv-2608.04123».liftedWassersteinMomentRhs`. -/
@[simp, grind =] lemma liftedWassersteinMomentRhs_inr_inr {κ : Type*} (w : κ → ℝ) (p θ : ℝ)
    (k : κ) : liftedWassersteinMomentRhs w p θ (Sum.inr (Sum.inr k)) = -w k := rfl

private lemma snd_eq_finiteProbMeasure_of_indicator_integrals {Ξ κ : Type*} [MetricSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] [Fintype κ]
    {atoms : κ → Ξ} (hinj : Function.Injective atoms) {w : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) {π : Measure (Ξ × Ξ)} [IsProbabilityMeasure π]
    (hupper : ∀ k, ∫ z, ({atoms k} : Set Ξ).indicator 1 z.2 ∂π ≤ w k)
    (hlower : ∀ k, ∫ z, -({atoms k} : Set Ξ).indicator 1 z.2 ∂π ≤ -w k) :
    π.snd = MeasureTheory.finiteProbMeasure atoms w := by
  classical
  obtain ⟨hw_nn, hw_sum⟩ := MeasureTheory.isWeightVec_iff w |>.mp hw
  have hsnd_prob : IsProbabilityMeasure π.snd :=
    ⟨by rw [Measure.snd_apply MeasurableSet.univ]; exact IsProbabilityMeasure.measure_univ⟩
  have hsnd_sing (k : κ) : π.snd {atoms k} = ENNReal.ofReal (w k) := by
    have hind_eq : (fun z : Ξ × Ξ ↦ ({atoms k} : Set Ξ).indicator (1 : Ξ → ℝ) z.2) =
        (Set.univ ×ˢ ({atoms k} : Set Ξ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z; by_cases hz : z.2 = atoms k <;> simp [hz]
    have hmeas : MeasurableSet (Set.univ ×ˢ ({atoms k} : Set Ξ) : Set (Ξ × Ξ)) :=
      MeasurableSet.univ.prod (measurableSet_singleton (atoms k))
    have hint_val : ∫ z, ({atoms k} : Set Ξ).indicator (1 : Ξ → ℝ) z.2 ∂π =
        π.real (Set.univ ×ˢ ({atoms k} : Set Ξ)) := by
      rw [hind_eq, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
    have hle2 : w k ≤ π.real (Set.univ ×ˢ ({atoms k} : Set Ξ)) := by
      have hn := hlower k; rw [integral_neg, hint_val, neg_le_neg_iff] at hn; exact hn
    have hreal_eq : π.real (Set.univ ×ˢ ({atoms k} : Set Ξ)) = w k :=
      le_antisymm (hint_val ▸ hupper k) hle2
    have hmap : π.snd {atoms k} = π (Set.univ ×ˢ ({atoms k} : Set Ξ)) := by
      rw [Measure.snd_apply (measurableSet_singleton (atoms k)), Set.preimage,
        show {z : Ξ × Ξ | z.2 ∈ ({atoms k} : Set Ξ)} = Set.univ ×ˢ {atoms k} by ext z; simp]
    rw [hmap, ← hreal_eq, ofReal_measureReal]
  let img : Finset Ξ := Finset.univ.image atoms
  have himg_meas : MeasurableSet (img : Set Ξ) := img.measurableSet
  have hsnd_img : π.snd (img : Set Ξ) = 1 := by
    have hunion : (img : Set Ξ) = ⋃ a ∈ img, ({a} : Set Ξ) := by ext y; simp
    have hdisj : PairwiseDisjoint (img : Set Ξ) (fun a ↦ ({a} : Set Ξ)) :=
      fun _ _ _ _ hne ↦ Disjoint.mono_left le_rfl (Set.disjoint_singleton.mpr hne)
    rw [hunion, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    simp_rw [hsnd_sing]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nn k), hw_sum, ENNReal.ofReal_one]
  have hsnd_compl : π.snd (img : Set Ξ)ᶜ = 0 := by
    have htot : 1 + π.snd (img : Set Ξ)ᶜ = 1 + 0 := by
      calc 1 + π.snd (img : Set Ξ)ᶜ = π.snd (img : Set Ξ) + π.snd (img : Set Ξ)ᶜ := by
            rw [hsnd_img]
        _ = 1 + 0 := by rw [measure_add_measure_compl himg_meas, hsnd_prob.measure_univ, add_zero]
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp htot
  ext S hS; rw [MeasureTheory.finiteProbMeasure_apply atoms w hS]
  have hdiff : π.snd (S \ (img : Set Ξ)) = 0 := measure_mono_null (fun _ hy ↦ hy.2) hsnd_compl
  have hS_eq : π.snd S = π.snd (S ∩ (img : Set Ξ)) := by
    rw [← measure_inter_add_sdiff S himg_meas, hdiff, add_zero]
  have hunion_S : S ∩ (img : Set Ξ) = ⋃ a ∈ img, S ∩ ({a} : Set Ξ) := by ext y; simp
  have hdisj_S : PairwiseDisjoint (img : Set Ξ) (fun a ↦ S ∩ ({a} : Set Ξ)) :=
    fun _ _ _ _ hne ↦ Disjoint.mono inf_le_right inf_le_right (Set.disjoint_singleton.mpr hne)
  rw [hS_eq, hunion_S,
    measure_biUnion_finset hdisj_S (fun a _ ↦ hS.inter (measurableSet_singleton a)),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : atoms k ∈ S
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hk), hsnd_sing k,
      Set.indicator_of_mem hk, Pi.one_apply, mul_one]
  · rw [Set.eq_empty_iff_forall_notMem.mpr fun y (hy : y ∈ S ∩ {atoms k}) ↦ hk (hy.2 ▸ hy.1),
      measure_empty, Set.indicator_of_notMem hk, mul_zero]

/-- **Remark 1 (forward Wasserstein lifting, `\label{rem:regularity-unification}`)**: every `π` in
the lifted moment ambiguity set on `𝒜 ×ˢ 𝒜` projects to the $p$-Wasserstein ball around
`finiteProbMeasure atoms w`. -/
theorem wassersteinEDist_fst_le_of_mem_liftedMomentAmbiguitySet {Ξ κ : Type*} [MetricSpace Ξ]
    [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] [Fintype κ]
    {𝒜 : Set Ξ} (h𝒜 : MeasurableSet 𝒜) {atoms : κ → Ξ} (hinj : Function.Injective atoms)
    {w : κ → ℝ} (hw : MeasureTheory.IsWeightVec w) {p : ℝ≥0} (hp : 0 < p) {θ : ℝ} (hθ : 0 ≤ θ)
    {π : Measure (Ξ × Ξ)}
    (hπ : π ∈ Optimization.momentAmbiguitySet (𝒜 ×ˢ 𝒜)
      (liftedWassersteinMomentFn atoms (p : ℝ)) (liftedWassersteinMomentRhs w (p : ℝ) θ)) :
    IsProbabilityMeasure π.fst ∧ π.fst 𝒜ᶜ = 0 ∧
      π.snd = MeasureTheory.finiteProbMeasure atoms w ∧
      TauCeti.wassersteinEDist (p : ℝ≥0∞) π.fst (MeasureTheory.finiteProbMeasure atoms w) ≤
        ENNReal.ofReal θ := by
  obtain ⟨hprob, hsupp, hint, hle⟩ := Optimization.mem_momentAmbiguitySet_iff.mp hπ
  have hfst_prob : IsProbabilityMeasure π.fst :=
    ⟨by rw [Measure.fst_apply MeasurableSet.univ]; exact hprob.measure_univ⟩
  have hfst_supp : π.fst 𝒜ᶜ = 0 := by
    rw [Measure.fst_apply h𝒜.compl]
    exact measure_mono_null (t := (𝒜 ×ˢ 𝒜)ᶜ) (fun _ hz hmem ↦ hz hmem.1) hsupp
  have hsnd_eq : π.snd = MeasureTheory.finiteProbMeasure atoms w :=
    snd_eq_finiteProbMeasure_of_indicator_integrals hinj hw
      (fun k ↦ hle (Sum.inr (Sum.inl k))) (fun k ↦ hle (Sum.inr (Sum.inr k)))
  have hcoup : TauCeti.IsCoupling π π.fst (MeasureTheory.finiteProbMeasure atoms w) :=
    ⟨rfl, hsnd_eq⟩
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hp.ne'
  have hp_pos : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr hp
  have hcost_int : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2 ^ (p : ℝ)) π := hint (Sum.inl ())
  have hrpow_le : TauCeti.wassersteinEDist (p : ℝ≥0∞) π.fst
      (MeasureTheory.finiteProbMeasure atoms w) ^ (p : ℝ) ≤ ENNReal.ofReal θ ^ (p : ℝ) := by
    have h1 := TauCeti.wassersteinEDist_rpow_le_lintegral (p := (p : ℝ≥0∞)) measurable_edist
      hp0 ENNReal.coe_ne_top hcoup
    rw [ENNReal.coe_toReal] at h1
    have hlin_eq : (∫⁻ z, edist z.1 z.2 ^ (p : ℝ) ∂π) =
        ENNReal.ofReal (∫ z, dist z.1 z.2 ^ (p : ℝ) ∂π) := by
      rw [ofReal_integral_eq_lintegral_ofReal hcost_int
        (ae_of_all _ fun z ↦ Real.rpow_nonneg dist_nonneg _)]
      exact lintegral_congr fun z ↦ by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]
    exact (h1.trans_eq hlin_eq).trans ((ENNReal.ofReal_le_ofReal (hle (Sum.inl ()))).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg hθ hp_pos.le).symm)
  have hinv := ENNReal.rpow_le_rpow hrpow_le (inv_nonneg.mpr hp_pos.le)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hinv
  exact ⟨hfst_prob, hfst_supp, hsnd_eq, hinv⟩

/-- **Remark 1 (exact Wasserstein ball representation on Polish spaces,
`\label{rem:regularity-unification}`)**: the first-marginal projection of the lifted moment
ambiguity set equals the $p$-Wasserstein ball of radius `θ` around `finiteProbMeasure atoms w`. -/
theorem image_fst_liftedMomentAmbiguitySet_eq_wassersteinBall {Ξ κ : Type*} [MetricSpace Ξ]
    [CompleteSpace Ξ] [SecondCountableTopology Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] [Fintype κ]
    {𝒜 : Set Ξ} (h𝒜 : MeasurableSet 𝒜) {atoms : κ → Ξ} (hinj : Function.Injective atoms)
    (hatoms : ∀ k, atoms k ∈ 𝒜) {w : κ → ℝ} (hw : MeasureTheory.IsWeightVec w)
    {p : ℝ≥0} (hp : 0 < p) {θ : ℝ} (hθ : 0 ≤ θ) :
    Measure.fst '' Optimization.momentAmbiguitySet (𝒜 ×ˢ 𝒜)
        (liftedWassersteinMomentFn atoms (p : ℝ)) (liftedWassersteinMomentRhs w (p : ℝ) θ) =
      {μ : Measure Ξ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧
        TauCeti.wassersteinEDist (p : ℝ≥0∞) μ (MeasureTheory.finiteProbMeasure atoms w) ≤
          ENNReal.ofReal θ} := by
  ext μ; simp only [Set.mem_image]
  refine ⟨fun ⟨π, hπ, hfst⟩ ↦ ?_, fun ⟨hμ_prob, hμ_supp, hw_le⟩ ↦ ?_⟩
  · subst hfst
    obtain ⟨hp1, hs1, _, hw1⟩ :=
      wassersteinEDist_fst_le_of_mem_liftedMomentAmbiguitySet h𝒜 hinj hw hp hθ hπ
    exact ⟨hp1, hs1, hw1⟩
  · set ν : Measure Ξ := MeasureTheory.finiteProbMeasure atoms w
    have hν_prob : IsProbabilityMeasure ν :=
      MeasureTheory.isProbabilityMeasure_finiteProbMeasure atoms hw
    obtain ⟨hw_nn, _⟩ := MeasureTheory.isWeightVec_iff w |>.mp hw
    have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hp.ne'
    have hp_pos : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr hp
    obtain ⟨π, hπ_coup, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      (p := (p : ℝ≥0∞)) hp0 ENNReal.coe_ne_top μ ν ⟨μ.prod ν, Measure.fst_prod, Measure.snd_prod⟩
    have hπ_prob : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
    have hν_supp : ν 𝒜ᶜ = 0 := by
      rw [MeasureTheory.finiteProbMeasure_apply atoms w h𝒜.compl]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hatoms k)), mul_zero]
    have hπ_supp : π (𝒜 ×ˢ 𝒜)ᶜ = 0 := by
      have hsub : (𝒜 ×ˢ 𝒜)ᶜ ⊆ (𝒜ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ 𝒜ᶜ) := fun ⟨a, b⟩ hab ↦ by
        simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hab
        exact hab.imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ⟨trivial, hb⟩)
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
      rw [hπ_coup.measure_prod_univ h𝒜.compl, hπ_coup.measure_univ_prod h𝒜.compl,
        hμ_supp, hν_supp, add_zero]
    have hlin_le : (∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ (p : ℝ)) ∂π) ≤
        ENNReal.ofReal (θ ^ (p : ℝ)) := by
      have heq_lin : (∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ (p : ℝ)) ∂π) =
          eLpNorm (fun z : Ξ × Ξ ↦ edist z.1 z.2) (p : ℝ≥0∞) π ^ (p : ℝ) := by
        rw [← ENNReal.coe_toReal (r := p), TauCeti.eLpNorm_rpow_eq_lintegral hp0 ENNReal.coe_ne_top
          measurable_edist.aemeasurable, ENNReal.coe_toReal]
        exact lintegral_congr fun z ↦ by
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le]
      rw [heq_lin, hπ_opt, ← ENNReal.ofReal_rpow_of_nonneg hθ hp_pos.le]
      exact ENNReal.rpow_le_rpow hw_le hp_pos.le
    have hcost_int : Integrable (fun z : Ξ × Ξ ↦ dist z.1 z.2 ^ (p : ℝ)) π := by
      refine ⟨(continuous_dist.measurable.pow_const (p : ℝ)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have henorm : (fun z : Ξ × Ξ ↦ (‖dist z.1 z.2 ^ (p : ℝ)‖ₑ : ℝ≥0∞)) =
          fun z ↦ ENNReal.ofReal (dist z.1 z.2 ^ (p : ℝ)) :=
        funext fun z ↦ Real.eNorm_of_nonneg (Real.rpow_nonneg dist_nonneg _)
      rw [henorm]; exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
    have hcost_le : ∫ z, dist z.1 z.2 ^ (p : ℝ) ∂π ≤ θ ^ (p : ℝ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hcost_int
        (ae_of_all _ fun z ↦ Real.rpow_nonneg dist_nonneg _)] at hlin_le
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hθ _)).mp hlin_le
    have hind_int (k : κ) :
        Integrable (fun z : Ξ × Ξ ↦ ({atoms k} : Set Ξ).indicator (1 : Ξ → ℝ) z.2) π :=
      Integrable.mono (integrable_const (1 : ℝ))
        (((measurable_one.indicator (measurableSet_singleton (atoms k))).comp
          measurable_snd).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by by_cases hz : z.2 = atoms k <;> simp [hz])
    have hind_val (k : κ) :
        ∫ z, ({atoms k} : Set Ξ).indicator (1 : Ξ → ℝ) z.2 ∂π = w k := by
      have hind_eq : (fun z : Ξ × Ξ ↦ ({atoms k} : Set Ξ).indicator (1 : Ξ → ℝ) z.2) =
          (Set.univ ×ˢ ({atoms k} : Set Ξ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext z; by_cases hz : z.2 = atoms k <;> simp [hz]
      rw [hind_eq, integral_indicator (MeasurableSet.univ.prod (measurableSet_singleton (atoms k))),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        hπ_coup.measure_univ_prod (measurableSet_singleton (atoms k)),
        MeasureTheory.finiteProbMeasure_apply atoms w (measurableSet_singleton (atoms k))]
      have hsum : (∑ j : κ, ENNReal.ofReal (w j) * ({atoms k} : Set Ξ).indicator 1 (atoms j)) =
          ENNReal.ofReal (w k) := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
          rw [Set.indicator_of_notMem (by simpa using hinj.ne hjk), mul_zero])
          (fun hk_abs ↦ absurd (Finset.mem_univ k) hk_abs)]
        simp
      rw [hsum, ENNReal.toReal_ofReal (hw_nn k)]
    refine ⟨π, Optimization.mem_momentAmbiguitySet_iff.mpr ⟨hπ_prob, hπ_supp, ?_, ?_⟩,
      hπ_coup.fst_eq⟩
    · rintro (⟨⟩ | (k | k)); exacts [hcost_int, hind_int k, (hind_int k).neg]
    · rintro (⟨⟩ | (k | k))
      · exact hcost_le
      · exact (hind_val k).le
      · change ∫ z, -({atoms k} : Set Ξ).indicator (1 : Ξ → ℝ) z.2 ∂π ≤ -w k
        rw [integral_neg, hind_val k]
end WassersteinLifting

/-! ### 3. Section 6 Ambiguity Set Specializations (Moment-Interval and Wasserstein Ball) -/

section Section6AmbiguitySets

/-- Moment-inequality ambiguity set with two-sided interval bounds `l t ≤ ∫ g t dμ ≤ u t`
(`\eqref{p_m_ambiguity}`). -/
def momentIntervalAmbiguitySet {Ξ ι : Type*} [MeasurableSpace Ξ]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (l u : ι → ℝ) : Set (Measure Ξ) :=
  {μ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧ (∀ t, Integrable (g t) μ) ∧
    ∀ t, l t ≤ ∫ a, g t a ∂μ ∧ ∫ a, g t a ∂μ ≤ u t}

/-- Definitional set equality for `momentIntervalAmbiguitySet`. -/
lemma momentIntervalAmbiguitySet_def {Ξ ι : Type*} [MeasurableSpace Ξ]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (l u : ι → ℝ) :
    momentIntervalAmbiguitySet 𝒜 g l u =
      {μ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧ (∀ t, Integrable (g t) μ) ∧
        ∀ t, l t ≤ ∫ a, g t a ∂μ ∧ ∫ a, g t a ∂μ ≤ u t} := rfl

/-- Membership characterization for `momentIntervalAmbiguitySet`. -/
@[simp, grind =] lemma mem_momentIntervalAmbiguitySet_iff {Ξ ι : Type*} [MeasurableSpace Ξ]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {l u : ι → ℝ} {μ : Measure Ξ} :
    μ ∈ momentIntervalAmbiguitySet 𝒜 g l u ↔
      IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧ (∀ t, Integrable (g t) μ) ∧
        ∀ t, l t ≤ ∫ a, g t a ∂μ ∧ ∫ a, g t a ∂μ ≤ u t := .rfl

/-- Every two-sided moment-interval ambiguity set (`\eqref{p_m_ambiguity}`) is a special case of
the generalized moment ambiguity set (`\eqref{p_gm_ambiguity}`) over `ι ⊕ ι`. -/
theorem momentIntervalAmbiguitySet_eq_genMomentAmbiguitySet {Ξ ι : Type*} [MeasurableSpace Ξ]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (l u : ι → ℝ) :
    momentIntervalAmbiguitySet 𝒜 g l u =
      genMomentAmbiguitySet 𝒜 (Sum.elim g (fun t a ↦ -g t a)) (Sum.elim u (fun t ↦ -l t)) := by
  rw [genMomentAmbiguitySet_eq_momentAmbiguitySet]
  ext μ
  rw [mem_momentIntervalAmbiguitySet_iff, Optimization.mem_momentAmbiguitySet_iff]
  refine ⟨fun ⟨hprob, hsupp, hint, hlu⟩ ↦ ⟨hprob, hsupp, ?_, ?_⟩,
    fun ⟨hprob, hsupp, hint, hle⟩ ↦ ⟨hprob, hsupp, fun t ↦ hint (Sum.inl t), fun t ↦ ⟨?_, ?_⟩⟩⟩
  · rintro (t | t)
    · exact hint t
    · exact (hint t).neg
  · rintro (t | t)
    · exact (hlu t).2
    · change ∫ a, -g t a ∂μ ≤ -l t
      rw [integral_neg]
      linarith [(hlu t).1]
  · have h := hle (Sum.inr t)
    change ∫ a, -g t a ∂μ ≤ -l t at h
    rw [integral_neg] at h
    linarith
  · exact hle (Sum.inl t)

/-- Closed `1`-Wasserstein ball ambiguity set of radius `θ` around a nominal probability measure
`P₀` supported on `𝒜` (`\label{p_w_ambiguity}`). -/
def wassersteinBallAmbiguitySet {Ξ : Type*} [MeasurableSpace Ξ] [PseudoEMetricSpace Ξ]
    (𝒜 : Set Ξ) (P₀ : Measure Ξ) (θ : ℝ) : Set (Measure Ξ) :=
  {μ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧ TauCeti.wassersteinEDist 1 μ P₀ ≤ ENNReal.ofReal θ}

/-- Definitional set equality for `wassersteinBallAmbiguitySet`. -/
lemma wassersteinBallAmbiguitySet_def {Ξ : Type*} [MeasurableSpace Ξ] [PseudoEMetricSpace Ξ]
    (𝒜 : Set Ξ) (P₀ : Measure Ξ) (θ : ℝ) :
    wassersteinBallAmbiguitySet 𝒜 P₀ θ =
      {μ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 μ P₀ ≤ ENNReal.ofReal θ} := rfl

/-- Membership characterization for `wassersteinBallAmbiguitySet`. -/
@[simp, grind =] lemma mem_wassersteinBallAmbiguitySet_iff {Ξ : Type*} [MeasurableSpace Ξ]
    [PseudoEMetricSpace Ξ] {𝒜 : Set Ξ} {P₀ : Measure Ξ} {θ : ℝ} {μ : Measure Ξ} :
    μ ∈ wassersteinBallAmbiguitySet 𝒜 P₀ θ ↔
      IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 μ P₀ ≤ ENNReal.ofReal θ := .rfl

end Section6AmbiguitySets

end Papers.arxiv_2608_04123

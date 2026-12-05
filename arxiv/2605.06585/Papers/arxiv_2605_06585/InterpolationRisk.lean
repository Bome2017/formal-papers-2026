module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v1), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06585.ConicDuality
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Distributionally-Robust Learning to Optimize and Risk Interpolation

This module formalizes Section 4, Section 5.2, Appendix B.2, and Appendix B.3 of Ranjan, Park,
and Stellato (*Learning Distributionally Robust First-Order Methods for Convex Optimization*,
`arXiv:2605.06585v1`): learning problems `(OPT-PEP)`, `(L2O)`, and `(DR-L2O)`; `1`-Wasserstein
Lipschitz regularization and risk ordering; `(DR-L2O)` interpolation as `ε → 0⁺` and `ε → ∞`; and
deterministic and out-of-sample risk comparison bounds.

## Main declarations

* `optPepObj`, `optPepVal`, `IsOptPepOptimal`, `l2oVal`, `IsL2OOptimal`, `drL2OVal`,
  `IsDrL2OOptimal`, `droRisk_eq_drL2OVal_of_isDrL2OOptimal`: learning problems `(OPT-PEP)`, `(L2O)`,
  and `(DR-L2O)`.
* `integrable_and_trueRisk_le_of_mem_droBall`, `prop_dro_regularization`,
  `prop_dro_regularization_emp`, `lem_compare_risk`, `lem_compare_risk_of_lipschitz`,
  `lem_compare_risk_of_isCompact`: Wasserstein regularization and risk comparison.
* `prop_interpolate_mono`, `prop_interpolate_tendsto_zero`, `droRisk_tendsto_atTop`,
  `tendsto_sSup_optPepObj_sub_droRisk_atTop`, `prop_interpolate_tendsto_atTop_of_lsc`,
  `prop_interpolate_tendsto_atTop_of_continuous`, `droRisk_eq_optPepObj_of_subset_closedBall`,
  `prop_interpolate_tendsto_atTop_of_bounded`, `prop_interpolate`,
  `drL2O_droRisk_le_l2o_add_and_optPep`, `trueRisk_le_l2o_add_and_optPep_of_mem_droBall`:
  `(DR-L2O)` interpolation limits and performance bounds.

## Source correspondence

* Section 4 (`\label{sec:dr-l2o}`, `\label{prob:opt-pep}`, `\label{prob:l2o}`,
  `\label{prob:dr-l2o}`): `optPepObj`, `optPepVal`, `IsOptPepOptimal`, `l2oVal`, `IsL2OOptimal`,
  `drL2OVal`, `IsDrL2OOptimal`, `droRisk_eq_drL2OVal_of_isDrL2OOptimal`.
* Appendix B.2 (`\label{appendix:interpolate}`, Proposition 3 `\label{prop:dro_regularization}`,
  Lemma 6 `\label{lem:compare_risk}`) and Section 5.2 (`\label{subsec:interpolate}`,
  Proposition 2 `\label{prop:interpolate}`): `prop_dro_regularization`,
  `prop_dro_regularization_emp`, `lem_compare_risk`, `lem_compare_risk_of_lipschitz`,
  `lem_compare_risk_of_isCompact`, `prop_interpolate_mono`, `prop_interpolate_tendsto_zero`,
  `droRisk_tendsto_atTop`, `tendsto_sSup_optPepObj_sub_droRisk_atTop`,
  `prop_interpolate_tendsto_atTop_of_lsc`, `prop_interpolate_tendsto_atTop_of_continuous`,
  `prop_interpolate_tendsto_atTop_of_bounded`, `prop_interpolate`.
* Section 5.2 and Appendix B.3 (`\label{thm:compare_risk}`, `\label{appendix:compare_risk}`):
  `drL2O_droRisk_le_l2o_add_and_optPep`, `trueRisk_le_l2o_add_and_optPep_of_mem_droBall`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2605_06585

/-! ### 1. Learning problems `(OPT-PEP)`, `(L2O)`, and `(DR-L2O)` -/

section LearningProblems

private lemma eq_csInf_image_of_min {α : Type*} {Θ : Set α} {g : α → ℝ} {θ_star : α}
    (hmem : θ_star ∈ Θ) (hmin : ∀ θ ∈ Θ, g θ_star ≤ g θ) : g θ_star = sInf (g '' Θ) :=
  le_antisymm (le_csInf ⟨_, θ_star, hmem, rfl⟩ fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hmin θ hθ)
    (csInf_le ⟨g θ_star, fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hmin θ hθ⟩ ⟨θ_star, hmem, rfl⟩)

/-- Worst-case loss `sup_{ξ ∈ Ξ} ℓ(ξ)` over a feasible set `Ξ`. -/
noncomputable def optPepObj {E : Type*} (Ξ : Set E) (ℓ : E → ℝ) : ℝ := sSup (ℓ '' Ξ)
lemma optPepObj_def {E : Type*} (Ξ : Set E) (ℓ : E → ℝ) : optPepObj Ξ ℓ = sSup (ℓ '' Ξ) := by rfl

/-- Worst-case loss over an image `algo '' Z` equals `sup_{z ∈ Z} ℓ(algo z)`. -/
theorem optPepObj_image {Ω E : Type*} (Z : Set Ω) (algo : Ω → E) (ℓ : E → ℝ) :
    optPepObj (algo '' Z) ℓ = sSup ((fun z ↦ ℓ (algo z)) '' Z) := by
  rw [optPepObj_def, Set.image_image]

/-- Optimal value `inf_{θ ∈ Θ} wcLoss(θ)` of the worst-case learning problem `(OPT-PEP)`. -/
noncomputable def optPepVal {α : Type*} (Θ : Set α) (wcLoss : α → ℝ) : ℝ := sInf (wcLoss '' Θ)
lemma optPepVal_def {α : Type*} (Θ : Set α) (wcLoss : α → ℝ) :
    optPepVal Θ wcLoss = sInf (wcLoss '' Θ) := by rfl

/-- Optimality predicate for `(OPT-PEP)`: `θ_star ∈ Θ` minimizes `wcLoss` over `Θ`. -/
def IsOptPepOptimal {α : Type*} (Θ : Set α) (wcLoss : α → ℝ) (θ_star : α) : Prop :=
  θ_star ∈ Θ ∧ ∀ θ ∈ Θ, wcLoss θ_star ≤ wcLoss θ
lemma isOptPepOptimal_def {α : Type*} (Θ : Set α) (wcLoss : α → ℝ) (θ_star : α) :
    IsOptPepOptimal Θ wcLoss θ_star = (θ_star ∈ Θ ∧ ∀ θ ∈ Θ, wcLoss θ_star ≤ wcLoss θ) := by rfl
@[simp, grind =] lemma isOptPepOptimal_iff {α : Type*} {Θ : Set α} {wcLoss : α → ℝ} {θ_star : α} :
    IsOptPepOptimal Θ wcLoss θ_star ↔ θ_star ∈ Θ ∧ ∀ θ ∈ Θ, wcLoss θ_star ≤ wcLoss θ := by rfl

/-- Any `(OPT-PEP)` optimizer attains the optimal value `optPepVal Θ wcLoss`. -/
theorem wcLoss_eq_optPepVal_of_isOptPepOptimal {α : Type*} {Θ : Set α} {wcLoss : α → ℝ}
    {θ_star : α} (h : IsOptPepOptimal Θ wcLoss θ_star) :
    wcLoss θ_star = optPepVal Θ wcLoss := by
  rw [optPepVal_def]; exact eq_csInf_image_of_min h.1 h.2

/-- Optimal value `inf_{θ ∈ Θ} empLoss(θ)` of the empirical learning problem `(L2O)`. -/
noncomputable def l2oVal {α : Type*} (Θ : Set α) (empLoss : α → ℝ) : ℝ := sInf (empLoss '' Θ)
lemma l2oVal_def {α : Type*} (Θ : Set α) (empLoss : α → ℝ) :
    l2oVal Θ empLoss = sInf (empLoss '' Θ) := by rfl

/-- Optimality predicate for `(L2O)`: `θ_star ∈ Θ` minimizes `empLoss` over `Θ`. -/
def IsL2OOptimal {α : Type*} (Θ : Set α) (empLoss : α → ℝ) (θ_star : α) : Prop :=
  θ_star ∈ Θ ∧ ∀ θ ∈ Θ, empLoss θ_star ≤ empLoss θ
lemma isL2OOptimal_def {α : Type*} (Θ : Set α) (empLoss : α → ℝ) (θ_star : α) :
    IsL2OOptimal Θ empLoss θ_star = (θ_star ∈ Θ ∧ ∀ θ ∈ Θ, empLoss θ_star ≤ empLoss θ) := by rfl
@[simp, grind =] lemma isL2OOptimal_iff {α : Type*} {Θ : Set α} {empLoss : α → ℝ} {θ_star : α} :
    IsL2OOptimal Θ empLoss θ_star ↔ θ_star ∈ Θ ∧ ∀ θ ∈ Θ, empLoss θ_star ≤ empLoss θ := by rfl

/-- Any `(L2O)` optimizer attains the optimal value `l2oVal Θ empLoss`. -/
theorem empLoss_eq_l2oVal_of_isL2OOptimal {α : Type*} {Θ : Set α} {empLoss : α → ℝ}
    {θ_star : α} (h : IsL2OOptimal Θ empLoss θ_star) :
    empLoss θ_star = l2oVal Θ empLoss := by
  rw [l2oVal_def]; exact eq_csInf_image_of_min h.1 h.2

/-- Optimal value `inf_{θ ∈ Θ} droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)` of
distributionally-robust learning to optimize `(DR-L2O)`. -/
noncomputable def drL2OVal {α ι E : Type*} [Fintype ι] [PseudoMetricSpace E] [MeasurableSpace E]
    (Θ : Set α) (Ξ : α → Set E) (ξHat : α → ι → E) (ε : ℝ) (ℓ : α → E → ℝ) : ℝ :=
  sInf ((fun θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) '' Θ)
lemma drL2OVal_def {α ι E : Type*} [Fintype ι] [PseudoMetricSpace E] [MeasurableSpace E]
    (Θ : Set α) (Ξ : α → Set E) (ξHat : α → ι → E) (ε : ℝ) (ℓ : α → E → ℝ) :
    drL2OVal Θ Ξ ξHat ε ℓ =
      sInf ((fun θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) '' Θ) := by rfl

/-- Optimality predicate for `(DR-L2O)`: `θ_star ∈ Θ` minimizes the empirical Wasserstein DRO risk
`θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)` over `Θ`. -/
def IsDrL2OOptimal {α ι E : Type*} [Fintype ι] [PseudoMetricSpace E] [MeasurableSpace E]
    (Θ : Set α) (Ξ : α → Set E) (ξHat : α → ι → E) (ε : ℝ) (ℓ : α → E → ℝ) (θ_star : α) : Prop :=
  θ_star ∈ Θ ∧ ∀ θ ∈ Θ,
    droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) ≤
      droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)
lemma isDrL2OOptimal_def {α ι E : Type*} [Fintype ι] [PseudoMetricSpace E] [MeasurableSpace E]
    (Θ : Set α) (Ξ : α → Set E) (ξHat : α → ι → E) (ε : ℝ) (ℓ : α → E → ℝ) (θ_star : α) :
    IsDrL2OOptimal Θ Ξ ξHat ε ℓ θ_star = (θ_star ∈ Θ ∧ ∀ θ ∈ Θ,
      droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) ≤
        droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) := by rfl
@[simp, grind =] lemma isDrL2OOptimal_iff {α ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
    [MeasurableSpace E] {Θ : Set α} {Ξ : α → Set E} {ξHat : α → ι → E} {ε : ℝ} {ℓ : α → E → ℝ}
    {θ_star : α} :
    IsDrL2OOptimal Θ Ξ ξHat ε ℓ θ_star ↔ θ_star ∈ Θ ∧ ∀ θ ∈ Θ,
      droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) ≤
        droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ) := by rfl

/-- Any `(DR-L2O)` optimizer attains the optimal value `drL2OVal Θ Ξ ξHat ε ℓ`. -/
theorem droRisk_eq_drL2OVal_of_isDrL2OOptimal {α ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
    [MeasurableSpace E] {Θ : Set α} {Ξ : α → Set E} {ξHat : α → ι → E} {ε : ℝ}
    {ℓ : α → E → ℝ} {θ_star : α} (h : IsDrL2OOptimal Θ Ξ ξHat ε ℓ θ_star) :
    droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) =
      drL2OVal Θ Ξ ξHat ε ℓ := by
  rw [drL2OVal_def]
  exact eq_csInf_image_of_min
    (g := fun θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) h.1 h.2

end LearningProblems

/-! ### 2. Lipschitz `1`-Wasserstein regularization and risk comparison -/

section RiskComparison

private lemma integrable_liftedEmpMeasure {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] (ℓ : E → ℝ) (ξHat : ι → E) :
    Integrable ℓ (liftedEmpMeasure ξHat) := by
  rw [liftedEmpMeasure_def, MeasureTheory.uniformProbMeasure_def]
  exact MeasureTheory.integrable_finiteProbMeasure _ _ _

/-- Every measure `Q` in a `1`-Wasserstein ambiguity ball `droBall Ξ P0 ε` (`0 ≤ ε`) around a
reference measure `P0` on which an `L`-Lipschitz loss `ℓ` is integrable satisfies `Integrable ℓ Q`
and `trueRisk ℓ Q ≤ trueRisk ℓ P0 + ε * L`. -/
theorem integrable_and_trueRisk_le_of_mem_droBall {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ξ : Set E} {P0 : Measure E} {ε : ℝ} (hε : 0 ≤ ε) {L : ℝ≥0} {ℓ : E → ℝ}
    (hℓ : LipschitzWith L ℓ) (hint : Integrable ℓ P0) {Q : Measure E}
    (hQ : Q ∈ droBall Ξ P0 ε) :
    Integrable ℓ Q ∧ trueRisk ℓ Q ≤ trueRisk ℓ P0 + ε * (L : ℝ) := by
  rcases hQ with ⟨_, -, hW⟩
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist] at hW
  have hex_coupling : ∀ δ > (0 : ℝ), ∃ π : Measure (E × E),
      TauCeti.IsCoupling π Q P0 ∧ ∫⁻ z, edist z.1 z.2 ∂π < ENNReal.ofReal (ε + δ) := fun δ hδ ↦ by
    have hlt : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2) Q P0 <
        ENNReal.ofReal (ε + δ) :=
      hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    rw [TauCeti.transportCost_def] at hlt
    obtain ⟨π, hπ_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hπ, hcost⟩ := iInf_lt_iff.mp hπ_lt
    exact ⟨π, hπ, hcost⟩
  have hint_of_coupling : ∀ {π : Measure (E × E)} (hπ : TauCeti.IsCoupling π Q P0),
      ∫⁻ z, edist z.1 z.2 ∂π < ⊤ → Integrable ℓ Q ∧ Integrable (fun z : E × E ↦ ℓ z.1) π ∧
        Integrable (fun z : E × E ↦ ℓ z.2) π ∧ Integrable (fun z : E × E ↦ dist z.1 z.2) π := by
    intro π hπ hfin
    have hint_dist : Integrable (fun z : E × E ↦ dist z.1 z.2) π := by
      refine ⟨(continuous_fst.dist continuous_snd).aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖dist z.1 z.2‖ₑ ∂π < ⊤
      have heq : (fun z : E × E ↦ ‖dist z.1 z.2‖ₑ) = fun z ↦ edist z.1 z.2 := by
        ext z; rw [Real.eNorm_eq_ofReal dist_nonneg, edist_dist]
      rwa [heq]
    have hint_snd : Integrable (fun z : E × E ↦ ℓ z.2) π :=
      (integrable_map_measure hℓ.continuous.aestronglyMeasurable
        measurable_snd.aemeasurable).mp (hπ.measurePreserving_snd.map_eq.symm ▸ hint)
    have hint_fst : Integrable (fun z : E × E ↦ ℓ z.1) π := by
      refine Integrable.mono' ((hint_dist.const_mul (L : ℝ)).add hint_snd.norm)
        (hℓ.continuous.comp continuous_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      have hlip : |ℓ z.1 - ℓ z.2| ≤ (L : ℝ) * dist z.1 z.2 := by
        simpa [Real.dist_eq] using hℓ.dist_le_mul z.1 z.2
      simp only [Pi.add_apply, Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (ℓ z.1) (ℓ z.2)]
    exact ⟨hπ.measurePreserving_fst.map_eq ▸
      (integrable_map_measure hℓ.continuous.aestronglyMeasurable
        measurable_fst.aemeasurable).mpr hint_fst, hint_fst, hint_snd, hint_dist⟩
  obtain ⟨π₁, hπ₁, hcost₁⟩ := hex_coupling 1 zero_lt_one
  refine ⟨(hint_of_coupling hπ₁ (hcost₁.trans_le le_top)).1, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
  let δ : ℝ := η / ((L : ℝ) + 1)
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  obtain ⟨π, hπ, hcost⟩ := hex_coupling δ (div_pos hη hL1_pos)
  obtain ⟨-, hint_fst, hint_snd, hint_dist⟩ := hint_of_coupling hπ (hcost.trans_le le_top)
  have hQ_eq : ∫ x, ℓ x ∂Q = ∫ z, ℓ z.1 ∂π := by
    conv_lhs => rw [← hπ.measurePreserving_fst.map_eq]
    exact integral_map measurable_fst.aemeasurable hℓ.continuous.aestronglyMeasurable
  have hP0_eq : ∫ y, ℓ y ∂P0 = ∫ z, ℓ z.2 ∂π := by
    conv_lhs => rw [← hπ.measurePreserving_snd.map_eq]
    exact integral_map measurable_snd.aemeasurable hℓ.continuous.aestronglyMeasurable
  have hdiff_le : ∫ z, (ℓ z.1 - ℓ z.2) ∂π ≤ (L : ℝ) * ∫ z, dist z.1 z.2 ∂π := by
    rw [← integral_const_mul]
    refine integral_mono (hint_fst.sub hint_snd) (hint_dist.const_mul _) fun z ↦ ?_
    exact (le_abs_self _).trans (by simpa [Real.dist_eq] using hℓ.dist_le_mul z.1 z.2)
  have hdist_le : ∫ z, dist z.1 z.2 ∂π ≤ ε + δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
      (continuous_fst.dist continuous_snd).aestronglyMeasurable]
    have heq : (fun z : E × E ↦ ENNReal.ofReal (dist z.1 z.2)) = fun z ↦ edist z.1 z.2 := by
      ext z; exact (edist_dist z.1 z.2).symm
    have hδ_nn : 0 ≤ δ := le_of_lt (div_pos hη hL1_pos)
    rw [heq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost.le).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  have hsub : trueRisk ℓ Q - trueRisk ℓ P0 ≤ (L : ℝ) * (ε + δ) := by
    rw [trueRisk_def, trueRisk_def, hQ_eq, hP0_eq, ← integral_sub hint_fst hint_snd]
    exact hdiff_le.trans (mul_le_mul_of_nonneg_left hdist_le L.coe_nonneg)
  have hδL : (L : ℝ) * δ ≤ η := by
    dsimp only [δ]; rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ hL1_pos.le hη.le (by nlinarith [L.coe_nonneg])
  linarith

/-- Regularization upper bound for `1`-Wasserstein DRO risk: for any probability measure `P0`
concentrated on `Ξ`, radius `0 ≤ ε`, and `L`-Lipschitz loss `ℓ` integrable under `P0`,
`droRisk Ξ P0 ε ℓ ≤ trueRisk ℓ P0 + ε * L`. -/
theorem prop_dro_regularization {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ξ : Set E} {P0 : Measure E}
    [IsProbabilityMeasure P0] (hP0 : P0 Ξᶜ = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {L : ℝ≥0} {ℓ : E → ℝ} (hℓ : LipschitzWith L ℓ) (hint : Integrable ℓ P0) :
    droRisk Ξ P0 ε ℓ ≤ trueRisk ℓ P0 + ε * (L : ℝ) := by
  rw [droRisk_def]
  refine csSup_le (Set.Nonempty.image _ ⟨P0, self_mem_droBall Ξ P0 hP0 ε⟩) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact (integrable_and_trueRisk_le_of_mem_droBall hε hℓ hint hQ).2

/-- Empirical specialization of `1`-Wasserstein DRO regularization: when all samples `ξHat i` lie
in `Ξ`, `0 ≤ ε`, and `ℓ` is `L`-Lipschitz,
`droRisk Ξ (liftedEmpMeasure ξHat) ε ℓ ≤ empRisk ℓ ξHat + ε * L`. -/
theorem prop_dro_regularization_emp {ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Ξ : Set E} {ξHat : ι → E}
    (hξ : ∀ i, ξHat i ∈ Ξ) {ε : ℝ} (hε : 0 ≤ ε) {L : ℝ≥0} {ℓ : E → ℝ}
    (hℓ : LipschitzWith L ℓ) :
    droRisk Ξ (liftedEmpMeasure ξHat) ε ℓ ≤ empRisk ℓ ξHat + ε * (L : ℝ) := by
  let _ := isProbabilityMeasure_liftedEmpMeasure ξHat
  rw [empRisk_eq_trueRisk_liftedEmpMeasure]
  exact prop_dro_regularization (liftedEmpMeasure_compl_eq_zero hξ) hε hℓ
    (integrable_liftedEmpMeasure ℓ ξHat)

/-- Risk comparison inequalities for `1`-Wasserstein DRO: for any probability measure `Q0`
concentrated on `Ξ`, radii `ε₁ ≤ ε₂`, and loss `ℓ` bounded above on `Ξ` and integrable against
every `Q ∈ droBall Ξ Q0 ε₂`,
`trueRisk ℓ Q0 ≤ droRisk Ξ Q0 ε₁ ℓ ≤ droRisk Ξ Q0 ε₂ ℓ ≤ sSup (ℓ '' Ξ)`. -/
theorem lem_compare_risk {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ξ : Set E} {Q0 : Measure E}
    [IsProbabilityMeasure Q0] (hQ0 : Q0 Ξᶜ = 0) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {ℓ : E → ℝ}
    (hbdd : BddAbove (ℓ '' Ξ)) (hint : ∀ Q ∈ droBall Ξ Q0 ε₂, Integrable ℓ Q) :
    trueRisk ℓ Q0 ≤ droRisk Ξ Q0 ε₁ ℓ ∧
      droRisk Ξ Q0 ε₁ ℓ ≤ droRisk Ξ Q0 ε₂ ℓ ∧
      droRisk Ξ Q0 ε₂ ℓ ≤ sSup (ℓ '' Ξ) := by
  have hQ0_mem₁ : Q0 ∈ droBall Ξ Q0 ε₁ := self_mem_droBall Ξ Q0 hQ0 ε₁
  have hpt_le : ∀ Q ∈ droBall Ξ Q0 ε₂, trueRisk ℓ Q ≤ sSup (ℓ '' Ξ) := fun Q hQ ↦ by
    let _ : IsProbabilityMeasure Q := hQ.1
    have hae : ∀ᵐ x ∂Q, ℓ x ≤ sSup (ℓ '' Ξ) :=
      (ae_iff.mpr hQ.2.1).mono fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
    exact (integral_mono_ae (hint Q hQ) (integrable_const _) hae).trans_eq (by simp)
  have hbdd₂ : BddAbove ((fun Q ↦ trueRisk ℓ Q) '' droBall Ξ Q0 ε₂) :=
    ⟨sSup (ℓ '' Ξ), Set.forall_mem_image.mpr hpt_le⟩
  have hbdd₁ : BddAbove ((fun Q ↦ trueRisk ℓ Q) '' droBall Ξ Q0 ε₁) :=
    hbdd₂.mono (Set.image_mono (droBall_mono_radius Ξ Q0 hε))
  exact ⟨le_csSup hbdd₁ ⟨Q0, hQ0_mem₁, rfl⟩, droRisk_mono_radius hQ0 hε hbdd₂,
    csSup_le (Set.Nonempty.image _ ⟨Q0, droBall_mono_radius Ξ Q0 hε hQ0_mem₁⟩)
      (Set.forall_mem_image.mpr hpt_le)⟩

/-- Lipschitz specialization of `lem_compare_risk`: when `0 ≤ ε₁ ≤ ε₂` and `ℓ` is `L`-Lipschitz,
bounded above on `Ξ`, and integrable under `Q0`, integrability over `droBall Ξ Q0 ε₂` is
automatic. -/
theorem lem_compare_risk_of_lipschitz {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ξ : Set E} {Q0 : Measure E} [IsProbabilityMeasure Q0] (hQ0 : Q0 Ξᶜ = 0)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) {L : ℝ≥0} {ℓ : E → ℝ}
    (hℓ : LipschitzWith L ℓ) (hint : Integrable ℓ Q0) (hbdd : BddAbove (ℓ '' Ξ)) :
    trueRisk ℓ Q0 ≤ droRisk Ξ Q0 ε₁ ℓ ∧
      droRisk Ξ Q0 ε₁ ℓ ≤ droRisk Ξ Q0 ε₂ ℓ ∧
      droRisk Ξ Q0 ε₂ ℓ ≤ sSup (ℓ '' Ξ) :=
  lem_compare_risk hQ0 hε hbdd fun _ hQ ↦
    (integrable_and_trueRisk_le_of_mem_droBall (hε₁.trans hε) hℓ hint hQ).1

/-- Compact-support specialization of `lem_compare_risk`: when `Ξ` is compact in a metric space and
`ℓ` is continuous on `Ξ`, both `BddAbove (ℓ '' Ξ)` and integrability over `droBall Ξ Q0 ε₂` hold
automatically. -/
theorem lem_compare_risk_of_isCompact {E : Type*} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ξ : Set E} (hΞ : IsCompact Ξ) {Q0 : Measure E} [IsProbabilityMeasure Q0]
    (hQ0 : Q0 Ξᶜ = 0) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {ℓ : E → ℝ} (hℓ : ContinuousOn ℓ Ξ) :
    trueRisk ℓ Q0 ≤ droRisk Ξ Q0 ε₁ ℓ ∧
      droRisk Ξ Q0 ε₁ ℓ ≤ droRisk Ξ Q0 ε₂ ℓ ∧
      droRisk Ξ Q0 ε₂ ℓ ≤ sSup (ℓ '' Ξ) := by
  obtain ⟨C, hC⟩ := (hΞ.image_of_continuousOn hℓ.norm).bddAbove
  refine lem_compare_risk hQ0 hε (hΞ.image_of_continuousOn hℓ).bddAbove fun Q hQ ↦ ?_
  let _ : IsProbabilityMeasure Q := hQ.1
  have hae_mem : ∀ᵐ x ∂Q, x ∈ Ξ := ae_iff.mpr hQ.2.1
  have haesm : AEStronglyMeasurable ℓ Q :=
    Measure.restrict_eq_self_of_ae_mem hae_mem ▸
      hℓ.aestronglyMeasurable hΞ.isClosed.measurableSet
  exact Integrable.mono' (integrable_const C) haesm (hae_mem.mono fun x hx ↦ hC ⟨x, hx, rfl⟩)

end RiskComparison

/-! ### 3. Interpolating behavior of `(DR-L2O)` and deterministic performance bounds -/

section Interpolation

private lemma emp_droRisk_cmp {ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Ξ : Set E} {ξHat : ι → E}
    (hξ : ∀ i, ξHat i ∈ Ξ) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) {L : ℝ≥0} {ℓ : E → ℝ}
    (hℓ : LipschitzWith L ℓ) (hbdd : BddAbove (ℓ '' Ξ)) :
    empRisk ℓ ξHat ≤ droRisk Ξ (liftedEmpMeasure ξHat) ε₁ ℓ ∧
      droRisk Ξ (liftedEmpMeasure ξHat) ε₁ ℓ ≤ droRisk Ξ (liftedEmpMeasure ξHat) ε₂ ℓ ∧
      droRisk Ξ (liftedEmpMeasure ξHat) ε₂ ℓ ≤ optPepObj Ξ ℓ := by
  let _ := isProbabilityMeasure_liftedEmpMeasure ξHat
  rw [empRisk_eq_trueRisk_liftedEmpMeasure, optPepObj_def]
  exact lem_compare_risk_of_lipschitz (liftedEmpMeasure_compl_eq_zero hξ) hε₁ hε hℓ
    (integrable_liftedEmpMeasure ℓ ξHat) hbdd

private lemma bddAbove_droBall_liftedEmpMeasure {ι E : Type*} [Fintype ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Ξ : Set E} {ξHat : ι → E} {ε : ℝ}
    (hε : 0 ≤ ε) {L : ℝ≥0} {ℓ : E → ℝ} (hℓ : LipschitzWith L ℓ) :
    BddAbove ((fun Q ↦ trueRisk ℓ Q) '' droBall Ξ (liftedEmpMeasure ξHat) ε) :=
  ⟨trueRisk ℓ (liftedEmpMeasure ξHat) + ε * (L : ℝ), fun _ ⟨_, hQ, hEq⟩ ↦ hEq ▸
    (integrable_and_trueRisk_le_of_mem_droBall hε hℓ (integrable_liftedEmpMeasure ℓ ξHat) hQ).2⟩

private lemma empRisk_bddBelow_of_isDrL2OOptimal {α ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Θ : Set α} {Ξ : α → Set E}
    {ξHat : α → ι → E} (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {ε : ℝ} (hε : 0 ≤ ε)
    {L : ℝ≥0} {ℓ : α → E → ℝ} (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ)) {θ_star : α}
    (hopt : IsDrL2OOptimal Θ Ξ ξHat ε ℓ θ_star) :
    BddBelow ((fun θ ↦ empRisk (ℓ θ) (ξHat θ)) '' Θ) := by
  refine ⟨droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) - ε * (L : ℝ), ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  linarith [hopt.2 θ hθ, prop_dro_regularization_emp (hξ θ hθ) hε (hℓ θ hθ)]

private lemma dirac_mem_droBall_liftedEmpMeasure {ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Ξ : Set E} {ξHat : ι → E}
    {ξ : E} (hξ_mem : ξ ∈ Ξ) {ε : ℝ}
    (hdist : (Fintype.card ι : ℝ)⁻¹ * ∑ i, dist ξ (ξHat i) ≤ ε) :
    Measure.dirac ξ ∈ droBall Ξ (liftedEmpMeasure ξHat) ε := by
  let _ := isProbabilityMeasure_liftedEmpMeasure ξHat
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ_mem)]
  · rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
    let π : Measure (E × E) := (liftedEmpMeasure ξHat).map fun y ↦ (ξ, y)
    have hπ : TauCeti.IsCoupling π (Measure.dirac ξ) (liftedEmpMeasure ξHat) :=
      ⟨(Measure.fst_map_prodMk measurable_const measurable_id').trans
          (by rw [Measure.map_const, measure_univ, one_smul]),
        (Measure.snd_map_prodMk measurable_const measurable_id').trans Measure.map_id⟩
    refine (TauCeti.transportCost_le_lintegral hπ _).trans ?_
    rw [lintegral_map measurable_edist (measurable_const.prodMk measurable_id'),
      liftedEmpMeasure_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.lintegral_finiteProbMeasure]
    have hc_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
    have hsum : ∑ i : ι, ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹ * edist ξ (ξHat i) =
        ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist ξ (ξHat i)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg hc_nn dist_nonneg]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [edist_dist, ENNReal.ofReal_mul hc_nn]
    exact hsum ▸ ENNReal.ofReal_le_ofReal hdist

/-- Monotonicity and baseline sandwiching for `(DR-L2O)` optimizers: for `0 ≤ ε₁ ≤ ε₂`, any
`(DR-L2O)` optimizers `θ₁` at radius `ε₁` and `θ₂` at radius `ε₂` satisfy
`l2oVal ≤ droRisk ... ε₁ ... θ₁ ≤ droRisk ... ε₂ ... θ₂ ≤ optPepVal`. -/
theorem prop_interpolate_mono {α ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Θ : Set α} {Ξ : α → Set E}
    {ξHat : α → ι → E} (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {L : ℝ≥0} {ℓ : α → E → ℝ}
    (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ)) (hbdd : ∀ θ ∈ Θ, BddAbove (ℓ θ '' Ξ θ))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) {θ₁ θ₂ : α}
    (hθ₁ : IsDrL2OOptimal Θ Ξ ξHat ε₁ ℓ θ₁) (hθ₂ : IsDrL2OOptimal Θ Ξ ξHat ε₂ ℓ θ₂) :
    l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)) ≤
        droRisk (Ξ θ₁) (liftedEmpMeasure (ξHat θ₁)) ε₁ (ℓ θ₁) ∧
      droRisk (Ξ θ₁) (liftedEmpMeasure (ξHat θ₁)) ε₁ (ℓ θ₁) ≤
        droRisk (Ξ θ₂) (liftedEmpMeasure (ξHat θ₂)) ε₂ (ℓ θ₂) ∧
      droRisk (Ξ θ₂) (liftedEmpMeasure (ξHat θ₂)) ε₂ (ℓ θ₂) ≤
        optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)) := by
  have hcmp : ∀ θ ∈ Θ, _ := fun θ hθ ↦
    emp_droRisk_cmp (hξ θ hθ) hε₁ hε (hℓ θ hθ) (hbdd θ hθ)
  have hbdd_emp := empRisk_bddBelow_of_isDrL2OOptimal hξ hε₁ hℓ hθ₁
  refine ⟨?_, (hθ₁.2 θ₂ hθ₂.1).trans (hcmp θ₂ hθ₂.1).2.1, ?_⟩
  · rw [l2oVal_def]; exact (csInf_le hbdd_emp ⟨θ₁, hθ₁.1, rfl⟩).trans (hcmp θ₁ hθ₁.1).1
  · rw [optPepVal_def]
    exact le_csInf ⟨_, θ₂, hθ₂.1, rfl⟩ fun _ ⟨θ, hθ, hEq⟩ ↦
      hEq ▸ (hθ₂.2 θ hθ).trans (hcmp θ hθ).2.2

/-- Zero-radius interpolation limit: as `ε → 0⁺`, the optimal `(DR-L2O)` risk converges to the
optimal empirical `(L2O)` value `l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ))`. -/
theorem prop_interpolate_tendsto_zero {α ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Θ : Set α} {Ξ : α → Set E}
    {ξHat : α → ι → E} (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {L : ℝ≥0} {ℓ : α → E → ℝ}
    (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ)) {θ_star : ℝ → α}
    (hopt : ∀ ε > 0, IsDrL2OOptimal Θ Ξ ξHat ε ℓ (θ_star ε)) :
    Tendsto (fun ε ↦ droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)))
      (𝓝[>] 0) (𝓝 (l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)))) := by
  have hbdd_emp := empRisk_bddBelow_of_isDrL2OOptimal hξ zero_le_one hℓ (hopt 1 zero_lt_one)
  have hΘ_ne : Θ.Nonempty := ⟨θ_star 1, (hopt 1 zero_lt_one).1⟩
  have hlow : ∀ᶠ ε in 𝓝[>] (0 : ℝ), l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)) ≤
      droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hθ := (hopt ε hε).1
    let _ := isProbabilityMeasure_liftedEmpMeasure (ξHat (θ_star ε))
    have hP0_mem := self_mem_droBall (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε)))
      (liftedEmpMeasure_compl_eq_zero (hξ _ hθ)) ε
    rw [l2oVal_def]
    refine (csInf_le hbdd_emp ⟨θ_star ε, hθ, rfl⟩).trans ?_
    dsimp only; rw [empRisk_eq_trueRisk_liftedEmpMeasure, droRisk_def]
    exact le_csSup (bddAbove_droBall_liftedEmpMeasure hε.le (hℓ _ hθ)) ⟨_, hP0_mem, rfl⟩
  have hhigh : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)) ≤
        l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)) + ε * (L : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [l2oVal_def]
    suffices droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)) -
        ε * (L : ℝ) ≤ sInf ((fun θ ↦ empRisk (ℓ θ) (ξHat θ)) '' Θ) by linarith
    refine le_csInf (hΘ_ne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    linarith [(hopt ε hε).2 θ hθ, prop_dro_regularization_emp (hξ θ hθ) hε.le (hℓ θ hθ)]
  have htend_up : Tendsto (fun ε : ℝ ↦ l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)) + ε * (L : ℝ))
      (𝓝[>] 0) (𝓝 (l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)))) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))
      (tendsto_const_nhds (x := l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ))).add
        (tendsto_id.mul (tendsto_const_nhds (x := (L : ℝ)))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_up hlow hhigh

/-- Pointwise infinite-radius limit: for a fixed feasible set `Ξ`, samples `ξHat i ∈ Ξ`, and an
`L`-Lipschitz loss `ℓ` bounded above on `Ξ`, `droRisk Ξ (liftedEmpMeasure ξHat) ε ℓ` converges to
`sSup (ℓ '' Ξ)` as `ε → ∞`. -/
theorem droRisk_tendsto_atTop {ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Ξ : Set E} {ξHat : ι → E}
    (hξ : ∀ i, ξHat i ∈ Ξ) {L : ℝ≥0} {ℓ : E → ℝ} (hℓ : LipschitzWith L ℓ)
    (hbdd : BddAbove (ℓ '' Ξ)) :
    Tendsto (fun ε ↦ droRisk Ξ (liftedEmpMeasure ξHat) ε ℓ) atTop (𝓝 (sSup (ℓ '' Ξ))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨ξ, hξ_mem, rfl⟩, ha_lt⟩ :=
      (lt_csSup_iff hbdd ⟨ℓ (ξHat i₀), ξHat i₀, hξ i₀, rfl⟩).mp ha
    refine Filter.eventually_atTop.mpr
      ⟨max 0 ((Fintype.card ι : ℝ)⁻¹ * ∑ i, dist ξ (ξHat i)), fun ε hε ↦ ha_lt.trans_le ?_⟩
    have hdir := dirac_mem_droBall_liftedEmpMeasure hξ_mem ((le_max_right _ _).trans hε)
    have hdir_val : trueRisk ℓ (Measure.dirac ξ) = ℓ ξ := by rw [trueRisk_def, integral_dirac]
    rw [← hdir_val, droRisk_def]
    exact le_csSup (bddAbove_droBall_liftedEmpMeasure ((le_max_left _ _).trans hε) hℓ)
      ⟨Measure.dirac ξ, hdir, rfl⟩
  · exact Filter.eventually_atTop.mpr ⟨0, fun ε hε ↦
      (optPepObj_def Ξ ℓ ▸ (emp_droRisk_cmp hξ hε le_rfl hℓ hbdd).2.2).trans_lt hb⟩

/-- Dini uniform convergence of the worst-case gap over compact `Θ`: when `θ ↦ optPepObj (Ξ θ)
(ℓ θ)` is upper semicontinuous on `Θ` and `θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)`
is lower semicontinuous on `Θ` for every `ε > 0`,
`sSup ((fun θ ↦ optPepObj (Ξ θ) (ℓ θ) - droRisk ... ε ... θ) '' Θ) → 0` as `ε → ∞`. -/
theorem tendsto_sSup_optPepObj_sub_droRisk_atTop {α ι E : Type*} [TopologicalSpace α]
    [Fintype ι] [Nonempty ι] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    {Θ : Set α} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) {Ξ : α → Set E}
    {ξHat : α → ι → E} (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {L : ℝ≥0} {ℓ : α → E → ℝ}
    (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ)) (hbdd : ∀ θ ∈ Θ, BddAbove (ℓ θ '' Ξ θ))
    (husc_wc : UpperSemicontinuousOn (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)) Θ)
    (hlsc : ∀ ε > 0, LowerSemicontinuousOn
      (fun θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) Θ) :
    Tendsto (fun ε ↦ sSup ((fun θ ↦ optPepObj (Ξ θ) (ℓ θ) -
      droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) '' Θ)) atTop (𝓝 0) := by
  let gap : ℝ → α → ℝ := fun ε θ ↦
    optPepObj (Ξ θ) (ℓ θ) - droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)
  have hgap_nonneg : ∀ {ε : ℝ}, 0 ≤ ε → ∀ θ ∈ Θ, 0 ≤ gap ε θ := fun hε θ hθ ↦ by
    have hle := (emp_droRisk_cmp (hξ θ hθ) hε le_rfl (hℓ θ hθ) (hbdd θ hθ)).2.2
    dsimp only [gap]; linarith
  have husc_gap : ∀ {ε : ℝ}, 0 < ε → UpperSemicontinuousOn (gap ε) Θ := fun {ε} hε θ₀ hθ₀ c hc ↦ by
    let η : ℝ := (c - gap ε θ₀) / 2
    filter_upwards [husc_wc θ₀ hθ₀ (optPepObj (Ξ θ₀) (ℓ θ₀) + η) (by dsimp only [η]; linarith),
      hlsc ε hε θ₀ hθ₀ (droRisk (Ξ θ₀) (liftedEmpMeasure (ξHat θ₀)) ε (ℓ θ₀) - η)
        (by dsimp only [η]; linarith)] with θ hθ₁ hθ₂
    dsimp only [gap, η] at hθ₁ hθ₂ ⊢; linarith
  have hbdd_gap : ∀ {ε : ℝ}, 0 < ε → BddAbove (gap ε '' Θ) := fun {ε} hε ↦ by
    have hlsc_neg : LowerSemicontinuousOn (fun θ ↦ -gap ε θ) Θ := fun θ₀ hθ₀ c hc ↦ by
      filter_upwards [husc_gap hε θ₀ hθ₀ (-c) (by linarith)] with θ hθ; linarith
    obtain ⟨θ_min, -, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hΘ_ne hΘ_compact hlsc_neg
    refine ⟨gap ε θ_min, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    have hle : -gap ε θ_min ≤ -gap ε θ := hmin hθ
    linarith
  obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine Filter.eventually_atTop.mpr ⟨1, fun ε hε ↦ ha.trans_le ?_⟩
    have hε_pos : 0 < ε := zero_lt_one.trans_le hε
    exact (hgap_nonneg hε_pos.le θ₀ hθ₀).trans (le_csSup (hbdd_gap hε_pos) ⟨θ₀, hθ₀, rfl⟩)
  · choose U hU_open hU_eq using fun n : ℕ ↦
      upperSemicontinuousOn_iff_preimage_Iio.mp (husc_gap (ε := n + 1) (by positivity)) (b / 2)
    have hcov : Θ ⊆ ⋃ n : ℕ, U n := fun θ hθ ↦ by
      have htend := droRisk_tendsto_atTop (hξ θ hθ) (hℓ θ hθ) (hbdd θ hθ)
      have hlt : optPepObj (Ξ θ) (ℓ θ) - b / 2 < sSup (ℓ θ '' Ξ θ) := by
        rw [← optPepObj_def]; linarith
      obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).1 _ hlt)
      obtain ⟨N₁, hN₁_gt⟩ := exists_nat_gt r₁
      have hmem : θ ∈ Θ ∩ (gap (N₁ + 1 : ℝ)) ⁻¹' Set.Iio (b / 2) := by
        refine ⟨hθ, ?_⟩
        have hstep := hr₁ ((N₁ : ℝ) + 1) (by linarith)
        simp only [Set.mem_preimage, Set.mem_Iio, gap]; linarith
      rw [hU_eq N₁] at hmem
      exact Set.mem_iUnion.mpr ⟨N₁, hmem.2⟩
    obtain ⟨t, ht⟩ := hΘ_compact.elim_finite_subcover U hU_open hcov
    let R₀ : ℝ := 1 + ∑ n ∈ t, ((n : ℝ) + 1)
    refine Filter.eventually_atTop.mpr ⟨R₀, fun ε hε ↦ ?_⟩
    have hle_half : sSup (gap ε '' Θ) ≤ b / 2 := by
      refine csSup_le ⟨gap ε θ₀, θ₀, hθ₀, rfl⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨n, hn_mem, hn_U⟩ := by simpa [Set.mem_iUnion, exists_prop] using ht hθ
      have hmem_pre : θ ∈ Θ ∩ (gap (n + 1 : ℝ)) ⁻¹' Set.Iio (b / 2) := (hU_eq n).symm ▸ ⟨hθ, hn_U⟩
      have hn_le_ε : ((n : ℝ) + 1) ≤ ε := by
        have hsingle := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) + 1)
          (fun k _ ↦ by positivity) hn_mem
        dsimp only [R₀] at hsingle hε; linarith
      have hmono := (emp_droRisk_cmp (hξ θ hθ) (by positivity) hn_le_ε (hℓ θ hθ) (hbdd θ hθ)).2.1
      have hgap_lt : gap (n + 1 : ℝ) θ < b / 2 := hmem_pre.2
      dsimp only [gap] at hgap_lt ⊢; linarith
    linarith

/-- Infinite-radius `(DR-L2O)` limit under lower semicontinuity on compact `Θ`: when `θ ↦ droRisk
(Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)` is lower semicontinuous on compact `Θ` for every
`ε > 0`, `droRisk ... ε ... (θ_star ε) → optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ))` as `ε → ∞`
for any `(DR-L2O)` optimizer selection `θ_star`. -/
theorem prop_interpolate_tendsto_atTop_of_lsc {α ι E : Type*} [TopologicalSpace α]
    [Fintype ι] [Nonempty ι] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    {Θ : Set α} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) {Ξ : α → Set E}
    {ξHat : α → ι → E} (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {L : ℝ≥0} {ℓ : α → E → ℝ}
    (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ)) (hbdd : ∀ θ ∈ Θ, BddAbove (ℓ θ '' Ξ θ))
    (hlsc : ∀ ε > 0, LowerSemicontinuousOn
      (fun θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) Θ)
    {θ_star : ℝ → α} (hopt : ∀ ε > 0, IsDrL2OOptimal Θ Ξ ξHat ε ℓ (θ_star ε)) :
    Tendsto (fun ε ↦ droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)))
      atTop (𝓝 (optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)))) := by
  let f : ℝ → α → ℝ := fun ε θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)
  have hcmp : ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → ε₁ ≤ ε₂ → ∀ θ ∈ Θ,
      f ε₁ θ ≤ f ε₂ θ ∧ f ε₂ θ ≤ optPepObj (Ξ θ) (ℓ θ) := fun hε₁ hε θ hθ ↦
    (emp_droRisk_cmp (hξ θ hθ) hε₁ hε (hℓ θ hθ) (hbdd θ hθ)).2
  have hbdd_wc : BddBelow ((fun θ ↦ optPepObj (Ξ θ) (ℓ θ)) '' Θ) :=
    ⟨f 1 (θ_star 1), fun _ ⟨θ, hθ, hEq⟩ ↦
      hEq ▸ ((hopt 1 zero_lt_one).2 θ hθ).trans (hcmp zero_le_one le_rfl θ hθ).2⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let c : ℝ := (a + optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ))) / 2
    have hac : a < c := by dsimp only [c]; linarith
    have hcv : c < optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)) := by dsimp only [c]; linarith
    choose U hU_open hU_eq using fun n : ℕ ↦
      lowerSemicontinuousOn_iff_preimage_Ioi.mp (hlsc (n + 1 : ℝ) (by positivity)) c
    have hcov : Θ ⊆ ⋃ n : ℕ, U n := fun θ hθ ↦ by
      have hc_lt : c < sSup (ℓ θ '' Ξ θ) := by
        rw [← optPepObj_def]; exact hcv.trans_le (optPepVal_def _ _ ▸ csInf_le hbdd_wc ⟨θ, hθ, rfl⟩)
      have htend := droRisk_tendsto_atTop (hξ θ hθ) (hℓ θ hθ) (hbdd θ hθ)
      obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).1 c hc_lt)
      obtain ⟨N₁, hN₁_gt⟩ := exists_nat_gt r₁
      have hmem : θ ∈ Θ ∩ (f (N₁ + 1 : ℝ)) ⁻¹' Set.Ioi c :=
        ⟨hθ, hr₁ ((N₁ : ℝ) + 1) (by linarith)⟩
      rw [hU_eq N₁] at hmem
      exact Set.mem_iUnion.mpr ⟨N₁, hmem.2⟩
    obtain ⟨t, ht⟩ := hΘ_compact.elim_finite_subcover U hU_open hcov
    let R₀ : ℝ := 1 + ∑ n ∈ t, ((n : ℝ) + 1)
    have hR₀_pos : 0 < R₀ := by
      have hnn : (0 : ℝ) ≤ ∑ n ∈ t, ((n : ℝ) + 1) := Finset.sum_nonneg fun n _ ↦ by positivity
      dsimp only [R₀]; linarith
    refine Filter.eventually_atTop.mpr ⟨R₀, fun ε hε ↦ hac.trans_le ?_⟩
    have hε_pos : 0 < ε := hR₀_pos.trans_le hε
    have hθ_mem := (hopt ε hε_pos).1
    obtain ⟨n, hn_mem, hn_U⟩ := by simpa [Set.mem_iUnion, exists_prop] using ht hθ_mem
    have hmem_pre : θ_star ε ∈ Θ ∩ (f (n + 1 : ℝ)) ⁻¹' Set.Ioi c :=
      (hU_eq n).symm ▸ ⟨hθ_mem, hn_U⟩
    have hn_le_ε : ((n : ℝ) + 1) ≤ ε := by
      have hsingle := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) + 1)
        (fun k _ ↦ by positivity) hn_mem
      dsimp only [R₀] at hsingle hε; linarith
    exact le_of_lt (hmem_pre.2.trans_le
      ((hcmp (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hn_le_ε _ hθ_mem).1))
  · rw [optPepVal_def] at hb
    obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hlt_b⟩ := (csInf_lt_iff hbdd_wc (hΘ_ne.image _)).mp hb
    refine Filter.eventually_atTop.mpr ⟨1, fun ε hε ↦ ?_⟩
    have hε_pos : 0 < ε := zero_lt_one.trans_le hε
    exact (((hopt ε hε_pos).2 θ₀ hθ₀).trans (hcmp hε_pos.le le_rfl θ₀ hθ₀).2).trans_lt hlt_b

/-- Continuous specialization of `prop_interpolate_tendsto_atTop_of_lsc`. -/
theorem prop_interpolate_tendsto_atTop_of_continuous {α ι E : Type*} [TopologicalSpace α]
    [Fintype ι] [Nonempty ι] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    {Θ : Set α} (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) {Ξ : α → Set E}
    {ξHat : α → ι → E} (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {L : ℝ≥0} {ℓ : α → E → ℝ}
    (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ)) (hbdd : ∀ θ ∈ Θ, BddAbove (ℓ θ '' Ξ θ))
    (hcont : ∀ ε > 0, ContinuousOn
      (fun θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) Θ)
    {θ_star : ℝ → α} (hopt : ∀ ε > 0, IsDrL2OOptimal Θ Ξ ξHat ε ℓ (θ_star ε)) :
    Tendsto (fun ε ↦ droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)))
      atTop (𝓝 (optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)))) :=
  prop_interpolate_tendsto_atTop_of_lsc hΘ_compact hΘ_ne hξ hℓ hbdd
    (fun ε hε ↦ (hcont ε hε).lowerSemicontinuousOn) hopt

/-- Exact finite-radius collapse under bounded support: when `Ξ ⊆ Metric.closedBall 0 R`, all
samples `ξHat i` lie in `Ξ`, `ℓ` is `L`-Lipschitz, and `2 * R ≤ ε`,
`droRisk Ξ (liftedEmpMeasure ξHat) ε ℓ = optPepObj Ξ ℓ`. -/
theorem droRisk_eq_optPepObj_of_subset_closedBall {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ξ : Set E} {R : ℝ} (hΞ_sub : Ξ ⊆ Metric.closedBall 0 R) {ξHat : ι → E}
    (hξ : ∀ i, ξHat i ∈ Ξ) {L : ℝ≥0} {ℓ : E → ℝ} (hℓ : LipschitzWith L ℓ)
    {ε : ℝ} (hε : 2 * R ≤ ε) :
    droRisk Ξ (liftedEmpMeasure ξHat) ε ℓ = optPepObj Ξ ℓ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnorm_le : ∀ {x : E}, x ∈ Ξ → ‖x‖ ≤ R := fun hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hΞ_sub hx
  have hε0 : 0 ≤ ε := (mul_nonneg zero_le_two ((norm_nonneg _).trans (hnorm_le (hξ i₀)))).trans hε
  have hbdd : BddAbove (ℓ '' Ξ) := by
    refine ⟨|ℓ 0| + (L : ℝ) * R, ?_⟩
    rintro _ ⟨ξ, hξ_mem, rfl⟩
    have hlip : |ℓ ξ - ℓ 0| ≤ (L : ℝ) * ‖ξ‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hℓ.dist_le_mul ξ 0
    have h1 : ℓ ξ ≤ |ℓ 0| + (L : ℝ) * ‖ξ‖ := by
      linarith [le_abs_self (ℓ ξ), abs_sub_abs_le_abs_sub (ℓ ξ) (ℓ 0)]
    exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hnorm_le hξ_mem) L.coe_nonneg) _)
  have hle_sup := (emp_droRisk_cmp hξ hε0 le_rfl hℓ hbdd).2.2
  rw [optPepObj_def] at hle_sup ⊢
  refine le_antisymm hle_sup (csSup_le ⟨ℓ (ξHat i₀), ξHat i₀, hξ i₀, rfl⟩ ?_)
  rintro _ ⟨ξ, hξ_mem, rfl⟩
  have hdist : (Fintype.card ι : ℝ)⁻¹ * ∑ i, dist ξ (ξHat i) ≤ ε := by
    have hpt : ∀ i, dist ξ (ξHat i) ≤ 2 * R := fun i ↦ by
      rw [dist_eq_norm]
      linarith [norm_sub_le ξ (ξHat i), hnorm_le hξ_mem, hnorm_le (hξ i)]
    calc
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, dist ξ (ξHat i)
          ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (2 * R) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
      _ = 2 * R := by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      _ ≤ ε := hε
  have hdir := dirac_mem_droBall_liftedEmpMeasure hξ_mem hdist
  have hdir_val : trueRisk ℓ (Measure.dirac ξ) = ℓ ξ := by rw [trueRisk_def, integral_dirac]
  rw [← hdir_val, droRisk_def]
  exact le_csSup (bddAbove_droBall_liftedEmpMeasure hε0 hℓ) ⟨Measure.dirac ξ, hdir, rfl⟩

/-- Infinite-radius `(DR-L2O)` limit under uniform support boundedness (`Ξ θ ⊆ closedBall 0 R`),
requiring no topological or continuity assumptions on `Θ`. -/
theorem prop_interpolate_tendsto_atTop_of_bounded {α ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Θ : Set α} {Ξ : α → Set E} {R : ℝ}
    (hΞ_sub : ∀ θ ∈ Θ, Ξ θ ⊆ Metric.closedBall 0 R) {ξHat : α → ι → E}
    (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {L : ℝ≥0} {ℓ : α → E → ℝ}
    (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ)) {θ_star : ℝ → α}
    (hopt : ∀ ε > 0, IsDrL2OOptimal Θ Ξ ξHat ε ℓ (θ_star ε)) :
    Tendsto (fun ε ↦ droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)))
      atTop (𝓝 (optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * R))] with ε hε
  have hε_pos : 0 < ε := zero_lt_one.trans_le ((le_max_left _ _).trans hε)
  have hε_2R : 2 * R ≤ ε := (le_max_right _ _).trans hε
  rw [droRisk_eq_drL2OVal_of_isDrL2OOptimal (hopt ε hε_pos), drL2OVal_def, optPepVal_def]
  exact congrArg sInf (Set.image_congr fun θ hθ ↦
    (droRisk_eq_optPepObj_of_subset_closedBall (hΞ_sub θ hθ) (hξ θ hθ) (hℓ θ hθ) hε_2R).symm)

/-- Combined interpolation theorem for `(DR-L2O)`: as `ε > 0` increases, the learned `(DR-L2O)`
DRO risk is monotonically nondecreasing between `(L2O)` and `(OPT-PEP)`, converges to `(L2O)` as
`ε → 0⁺`, and converges to `(OPT-PEP)` as `ε → ∞`. -/
theorem prop_interpolate {α ι E : Type*} [TopologicalSpace α] [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Θ : Set α} (hΘ_compact : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) {Ξ : α → Set E} {ξHat : α → ι → E}
    (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {L : ℝ≥0} {ℓ : α → E → ℝ}
    (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ)) (hbdd : ∀ θ ∈ Θ, BddAbove (ℓ θ '' Ξ θ))
    (hlsc : ∀ ε > 0, LowerSemicontinuousOn
      (fun θ ↦ droRisk (Ξ θ) (liftedEmpMeasure (ξHat θ)) ε (ℓ θ)) Θ)
    {θ_star : ℝ → α} (hopt : ∀ ε > 0, IsDrL2OOptimal Θ Ξ ξHat ε ℓ (θ_star ε)) :
    (∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ →
      l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)) ≤
          droRisk (Ξ (θ_star ε₁)) (liftedEmpMeasure (ξHat (θ_star ε₁))) ε₁ (ℓ (θ_star ε₁)) ∧
        droRisk (Ξ (θ_star ε₁)) (liftedEmpMeasure (ξHat (θ_star ε₁))) ε₁ (ℓ (θ_star ε₁)) ≤
          droRisk (Ξ (θ_star ε₂)) (liftedEmpMeasure (ξHat (θ_star ε₂))) ε₂ (ℓ (θ_star ε₂)) ∧
        droRisk (Ξ (θ_star ε₂)) (liftedEmpMeasure (ξHat (θ_star ε₂))) ε₂ (ℓ (θ_star ε₂)) ≤
          optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ))) ∧
      Tendsto
        (fun ε ↦ droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)))
        (𝓝[>] 0) (𝓝 (l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)))) ∧
      Tendsto
        (fun ε ↦ droRisk (Ξ (θ_star ε)) (liftedEmpMeasure (ξHat (θ_star ε))) ε (ℓ (θ_star ε)))
        atTop (𝓝 (optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)))) :=
  ⟨fun _ _ hε₁ hε ↦ prop_interpolate_mono hξ hℓ hbdd hε₁.le hε (hopt _ hε₁)
      (hopt _ (hε₁.trans_le hε)),
    prop_interpolate_tendsto_zero hξ hℓ hopt,
    prop_interpolate_tendsto_atTop_of_lsc hΘ_compact hΘ_ne hξ hℓ hbdd hlsc hopt⟩

/-- Deterministic `(DR-L2O)` performance bounds: for any `0 ≤ ε` and any `(DR-L2O)` optimizer
`θ_star`, its empirical Wasserstein DRO risk is simultaneously bounded above by
`l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)) + ε * L` and by
`optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ))`. -/
theorem drL2O_droRisk_le_l2o_add_and_optPep {α ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Θ : Set α} {Ξ : α → Set E}
    {ξHat : α → ι → E} (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {ε : ℝ} (hε : 0 ≤ ε)
    {L : ℝ≥0} {ℓ : α → E → ℝ} (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ))
    (hbdd : ∀ θ ∈ Θ, BddAbove (ℓ θ '' Ξ θ)) {θ_star : α}
    (hopt : IsDrL2OOptimal Θ Ξ ξHat ε ℓ θ_star) :
    droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) ≤
        l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)) + ε * (L : ℝ) ∧
      droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) ≤
        optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)) := by
  have hΘ_ne : Θ.Nonempty := ⟨θ_star, hopt.1⟩
  refine ⟨?_, (prop_interpolate_mono hξ hℓ hbdd hε le_rfl hopt hopt).2.2⟩
  rw [l2oVal_def]
  suffices droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) - ε * (L : ℝ) ≤
      sInf ((fun θ ↦ empRisk (ℓ θ) (ξHat θ)) '' Θ) by linarith
  refine le_csInf (hΘ_ne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  linarith [hopt.2 θ hθ, prop_dro_regularization_emp (hξ θ hθ) hε (hℓ θ hθ)]

/-- Out-of-sample transfer of `drL2O_droRisk_le_l2o_add_and_optPep`: whenever `P` lies in the
`1`-Wasserstein ambiguity ball `droBall (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε` at a
`(DR-L2O)` optimizer `θ_star`, `trueRisk (ℓ θ_star) P` satisfies both the `(L2O) + ε * L` bound
and the `(OPT-PEP)` bound. -/
theorem trueRisk_le_l2o_add_and_optPep_of_mem_droBall {α ι E : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSingletonClass E] {Θ : Set α} {Ξ : α → Set E}
    {ξHat : α → ι → E} (hξ : ∀ θ ∈ Θ, ∀ i, ξHat θ i ∈ Ξ θ) {ε : ℝ} (hε : 0 ≤ ε)
    {L : ℝ≥0} {ℓ : α → E → ℝ} (hℓ : ∀ θ ∈ Θ, LipschitzWith L (ℓ θ))
    (hbdd : ∀ θ ∈ Θ, BddAbove (ℓ θ '' Ξ θ)) {θ_star : α}
    (hopt : IsDrL2OOptimal Θ Ξ ξHat ε ℓ θ_star) {P : Measure E}
    (hP : P ∈ droBall (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε) :
    trueRisk (ℓ θ_star) P ≤ l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (ξHat θ)) + ε * (L : ℝ) ∧
      trueRisk (ℓ θ_star) P ≤ optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ)) := by
  have hle : trueRisk (ℓ θ_star) P ≤
      droRisk (Ξ θ_star) (liftedEmpMeasure (ξHat θ_star)) ε (ℓ θ_star) := by
    rw [droRisk_def]
    exact le_csSup (bddAbove_droBall_liftedEmpMeasure hε (hℓ _ hopt.1)) ⟨P, hP, rfl⟩
  obtain ⟨h1, h2⟩ := drL2O_droRisk_le_l2o_add_and_optPep hξ hε hℓ hbdd hopt
  exact ⟨hle.trans h1, hle.trans h2⟩

end Interpolation

end Papers.arxiv_2605_06585

end

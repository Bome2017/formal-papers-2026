module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.ModelA
public import Papers.arxiv_2604_21770.ModelB
public import Papers.arxiv_2604_21770.ModelC
public import Papers.arxiv_2604_21770.ModelD
public import Papers.arxiv_2604_21770.ModelE
public import Papers.arxiv_2604_21770.ModelF

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Unified Model Comparison, Section 4 Discrepancies, and 2D FLRW Witness

Formalizes Sections 4 and 5 (`\label{sec-comparison}`, Fig. 7) of
Halder et al. (`arXiv:2604.21770v2`), together with the joint 2D FLRW non-vacuity witness:

* **Unified Section 4 / Fig. 7 classification** (`IsAcceleratingScalingAttractor`, exact `iff`
  characterizations across Models A–F, non-existence for `α ≤ 0` and non-interacting `Q = 0`,
  and `fig7_accelerating_scaling_classification`).
* **Section 4 prose discrepancy disproofs** (`sec4_not_only_models_A_B_disproof`,
  `sec4_three_conditions_not_sufficient_disproof`).
* **2D FLRW joint non-vacuity witness** (`flrw_nonvacuity_2d`).

## Main declarations

* `IsAcceleratingScalingAttractor`, `isPositivelyInvariant_vfA_iff`, `isPositivelyInvariant_vfB_iff`
* `acceleratingScalingAttractor_vfA_iff_eq_ptA4`, `exists_acceleratingScalingAttractor_vfA_iff`
* `acceleratingScalingAttractor_vfB_iff_eq_ptB4`, `exists_acceleratingScalingAttractor_vfB_iff`
* `not_isAcceleratingScalingAttractor_vfC`, `not_isAcceleratingScalingAttractor_vfD`
* `acceleratingScalingAttractor_vfE_iff_eq_ptE5`, `exists_acceleratingScalingAttractor_vfE_iff`
* `not_isAcceleratingScalingAttractor_vfF`, `no_accelerating_scaling_of_alpha_nonpos`,
  `no_accelerating_scaling_of_noninteracting`, `fig7_accelerating_scaling_classification`
* `sec4_not_only_models_A_B_disproof`, `sec4_three_conditions_not_sufficient_disproof`,
  `flrw_nonvacuity_2d`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Fig. 7 (`summary-plot.pdf`, lines 973–981), Sec. 4 (`\label{sec-comparison}`, lines 935–1199),
  and Sec. 5 (`\label{sec-summary}`, lines 1202–1235).

## Formalization notes

- Sec. 4 (lines 988–991): claims accelerating scaling solutions occur *only* for
  `Q = μ H ρ_dm` or `Q = Γ ρ_dm`, contradicting Model E (`L1017–1027` and Fig. 7); disproved
  in `sec4_not_only_models_A_B_disproof`.
- Sec. 4 (lines 1036–1044): states an *if and only if* equivalence between accelerating scaling
  attractors and the three listed qualitative requirements (`Q` involves `ρ_dm` or global mixed
  density, `Q > 0`, `α > 0`), which fails at the boundary thresholds `α = β` (Model B) and
  `δ = 3 (1 + w)` (Model E); disproved in `sec4_three_conditions_not_sufficient_disproof`.
-/

public section

open Set

namespace Papers.arxiv_2604_21770

/-- A point `p : ℝ × ℝ` is a genuine **accelerating scaling attractor** for vector field `f`
(Section 4, lines 960–964; Fig. 7) if `0 < Ω_dm < 1` (`0 < p.1 < 1`), `0 < p.2 < 1` (so
`H > 0, H₀ > 0` are finite and `q` is non-singular), `p` is locally asymptotically stable, and
`decelerationParam w α p.1 p.2 < 0`. -/
def IsAcceleratingScalingAttractor (f : ℝ × ℝ → ℝ × ℝ) (w α : ℝ) (p : ℝ × ℝ) : Prop :=
  p ∈ Ioo 0 1 ×ˢ Ioo 0 1 ∧ ODE.IsLocallyAsymptoticallyStable f p ∧
    decelerationParam w α p.1 p.2 < 0

theorem isAcceleratingScalingAttractor_def (f : ℝ × ℝ → ℝ × ℝ) (w α : ℝ) (p : ℝ × ℝ) :
    IsAcceleratingScalingAttractor f w α p =
      (p ∈ Ioo 0 1 ×ˢ Ioo 0 1 ∧ ODE.IsLocallyAsymptoticallyStable f p ∧
        decelerationParam w α p.1 p.2 < 0) := by rfl

@[simp, grind =] theorem isAcceleratingScalingAttractor_iff
    {f : ℝ × ℝ → ℝ × ℝ} {w α : ℝ} {p : ℝ × ℝ} :
    IsAcceleratingScalingAttractor f w α p ↔
      p ∈ Ioo 0 1 ×ˢ Ioo 0 1 ∧ ODE.IsLocallyAsymptoticallyStable f p ∧
        decelerationParam w α p.1 p.2 < 0 := by rfl

/-- Exact characterization of positive invariance of `physicalDomain` under Model A (`vfA`). -/
theorem isPositivelyInvariant_vfA_iff {w α μ : ℝ} (hw : 0 ≤ w) :
    ODE.IsPositivelyInvariant (vfA w α μ) physicalDomain ↔ 0 ≤ μ := by
  refine ⟨fun hinv ↦ ?_, fun hμ ↦ (isGlobalForwardODESol_vfA hμ).1⟩
  by_contra hlt
  exact not_isPositivelyInvariant_vfA_of_neg hw (lt_of_not_ge hlt) hinv

/-- Exact uniqueness and existence characterization of accelerating scaling attractors for
Model A (`vfA`). -/
theorem acceleratingScalingAttractor_vfA_iff_eq_ptA4 {w α μ : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (p : ℝ × ℝ) :
    IsAcceleratingScalingAttractor (vfA w α μ) w α p ↔ 0 < μ ∧ p = ptA4 w α μ := by
  constructor
  · rintro ⟨hp, hstab, _⟩
    have hμ : 0 < μ := by
      by_contra hle
      exact no_scaling_equilibrium_vfA_of_nonpos hw (le_of_not_gt hle) hp hstab.apply_eq_zero
    refine ⟨hμ, ?_⟩
    have hmem : p ∈ physicalDomain :=
      mem_physicalDomain_iff.mpr ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    rcases (vfA_eq_zero_iff_mem_physicalDomain hα hw hμ hmem).mp hstab.apply_eq_zero with
      rfl | rfl | rfl | ⟨_, _, rfl⟩ | rfl
    · exact False.elim (lt_irrefl 0 hp.1.1)
    · exact False.elim (lt_irrefl 0 hp.1.1)
    · exact False.elim (lt_irrefl 1 hp.1.2)
    · exact False.elim (lt_irrefl 0 (by simpa [ptA3_apply] using hp.2.1))
    · rfl
  · rintro ⟨hμ, rfl⟩
    refine ⟨ptA4_mem_interior hα hw hμ, isLocallyAsymptoticallyStable_vfA_ptA4 hα hw hμ, ?_⟩
    rw [decelerationParam_ptA4 hα hw hμ]
    norm_num

/-- Model A admits an accelerating scaling attractor if and only if `0 < μ` (given `0 < α`,
`0 ≤ w`). -/
theorem exists_acceleratingScalingAttractor_vfA_iff {w α μ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    (∃ p, IsAcceleratingScalingAttractor (vfA w α μ) w α p) ↔ 0 < μ := by
  simp only [acceleratingScalingAttractor_vfA_iff_eq_ptA4 hα hw]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨ptA4 w α μ, h, rfl⟩⟩

/-- Exact characterization of positive invariance of `physicalDomain` under Model B (`vfB`). -/
theorem isPositivelyInvariant_vfB_iff {w α β : ℝ} (hα : 0 < α) :
    ODE.IsPositivelyInvariant (vfB w α β) physicalDomain ↔ 0 ≤ β := by
  refine ⟨fun hinv ↦ ?_, fun hβ ↦ (isGlobalForwardODESol_vfB hβ).1⟩
  by_contra hlt
  exact not_isPositivelyInvariant_vfB_of_neg hα (lt_of_not_ge hlt) hinv

/-- Exact uniqueness and existence characterization of accelerating scaling attractors for
Model B (`vfB`). -/
theorem acceleratingScalingAttractor_vfB_iff_eq_ptB4 {w α β : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (p : ℝ × ℝ) :
    IsAcceleratingScalingAttractor (vfB w α β) w α p ↔ 0 < β ∧ β < α ∧ p = ptB4 w α β := by
  constructor
  · rintro ⟨hp, hstab, _⟩
    have hcond : 0 < β ∧ β < α := by
      by_contra hnot
      have hbad : β ≤ 0 ∨ α ≤ β := by
        rcases le_or_gt β 0 with h | h
        · exact Or.inl h
        · exact Or.inr (le_of_not_gt fun h2 ↦ hnot ⟨h, h2⟩)
      exact no_scaling_equilibrium_vfB_of_nonpos_or_alpha_le_beta hw hbad p hp
        hstab.apply_eq_zero
    refine ⟨hcond.1, hcond.2, ?_⟩
    have hmem : p ∈ physicalDomain :=
      mem_physicalDomain_iff.mpr ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    rcases (vfB_eq_zero_iff_mem_physicalDomain hα hcond.1 hw hmem).mp hstab.apply_eq_zero with
      rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hp2⟩
    · exact False.elim (lt_irrefl 0 (by simpa [ptB0_apply] using hp.1.1))
    · exact False.elim (lt_irrefl 0 (by simpa [ptB1_apply] using hp.1.1))
    · exact False.elim (lt_irrefl 1 (by simpa [ptB2_apply] using hp.1.2))
    · exact False.elim (lt_irrefl 1 (by simpa [ptB3_apply] using hp.2.2))
    · rfl
    · exact False.elim (lt_irrefl 0 (hp2 ▸ hp.2.1))
  · rintro ⟨hβ, hβα, rfl⟩
    refine ⟨ptB4_mem_interior hβ hβα hw, isLocallyAsymptoticallyStable_vfB_ptB4 hβ hβα hw, ?_⟩
    rw [decelerationParam_ptB4 hβ hβα hw]
    norm_num

/-- Model B admits an accelerating scaling attractor if and only if `0 < β ∧ β < α` (given
`0 < α`, `0 ≤ w`). -/
theorem exists_acceleratingScalingAttractor_vfB_iff {w α β : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    (∃ p, IsAcceleratingScalingAttractor (vfB w α β) w α p) ↔ 0 < β ∧ β < α := by
  simp only [acceleratingScalingAttractor_vfB_iff_eq_ptB4 hα hw]
  exact ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨ptB4 w α β, h1, h2, rfl⟩⟩

/-- Model C never admits an accelerating scaling attractor for any `ξ : ℝ`. -/
theorem not_isAcceleratingScalingAttractor_vfC {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (ξ : ℝ) (p : ℝ × ℝ) :
    ¬ IsAcceleratingScalingAttractor (vfC w α ξ) w α p := by
  rintro ⟨hp, hstab, _⟩
  exact no_scaling_attractor_vfC hα hw ξ hp hstab

/-- Model D never admits an accelerating scaling attractor for any `γ : ℝ`. -/
theorem not_isAcceleratingScalingAttractor_vfD {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (γ : ℝ) (p : ℝ × ℝ) :
    ¬ IsAcceleratingScalingAttractor (vfD w α γ) w α p := by
  rintro ⟨hp, hstab, _⟩
  exact not_isLocallyAsymptoticallyStable_vfD_of_mem_interior hα hw γ hp hstab

/-- Exact uniqueness and existence characterization of accelerating scaling attractors for
Model E (`vfE`). -/
theorem acceleratingScalingAttractor_vfE_iff_eq_ptE5 {w α δ : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w) (p : ℝ × ℝ) :
    IsAcceleratingScalingAttractor (vfE w α δ) w α p ↔
      3 * (1 + w) < δ ∧ p = ptE5 w α δ := by
  constructor
  · rintro ⟨hp, hstab, _⟩
    have hδ : 3 * (1 + w) < δ := by
      by_contra hle
      exact no_scaling_equilibrium_vfE_of_le hα hw (le_of_not_gt hle) p hp hstab.apply_eq_zero
    refine ⟨hδ, ?_⟩
    have hmem : p ∈ physicalDomain :=
      mem_physicalDomain_iff.mpr ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    rcases (vfE_eq_zero_iff_mem_physicalDomain hα hw hmem).mp hstab.apply_eq_zero with
      rfl | rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, hp2⟩
    · exact False.elim (lt_irrefl 0 (by simpa [ptE0_apply] using hp.1.1))
    · exact False.elim (lt_irrefl 1 (by simpa [ptE1_apply] using hp.1.2))
    · exact False.elim (lt_irrefl 0 (by simpa [ptE2_apply] using hp.1.1))
    · exact False.elim (lt_irrefl 1 (by simpa [ptE3_apply] using hp.1.2))
    · exact False.elim (lt_irrefl 1 (by simpa [ptE4_apply] using hp.1.2))
    · rfl
    · exact False.elim (lt_irrefl 0 (hp2 ▸ hp.2.1))
  · rintro ⟨hδ, rfl⟩
    refine ⟨ptE5_mem_interior hα hw hδ, isLocallyAsymptoticallyStable_vfE_ptE5 hα hw hδ, ?_⟩
    rw [decelerationParam_ptE5 hα hw hδ]
    norm_num

/-- Model E admits an accelerating scaling attractor if and only if `3 * (1 + w) < δ` (given
`0 < α`, `0 ≤ w`). -/
theorem exists_acceleratingScalingAttractor_vfE_iff {w α δ : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    (∃ p, IsAcceleratingScalingAttractor (vfE w α δ) w α p) ↔ 3 * (1 + w) < δ := by
  simp only [acceleratingScalingAttractor_vfE_iff_eq_ptE5 hα hw]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨ptE5 w α δ, h, rfl⟩⟩

/-- Model F never admits an accelerating scaling attractor for any `ν : ℝ`. -/
theorem not_isAcceleratingScalingAttractor_vfF {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (ν : ℝ) (p : ℝ × ℝ) :
    ¬ IsAcceleratingScalingAttractor (vfF w α ν) w α p := by
  rintro ⟨hp, hstab, _⟩
  exact no_scaling_attractor_vfF hα hw ν hp hstab

/-- **Necessity of positive matter creation** (`α > 0`, Section 4 lines 1042–1046): whenever
`α ≤ 0` and `0 ≤ w`, every point `p ∈ (0, 1) × (0, 1)` satisfies `regZ w α p > 0` and
`1 / 2 ≤ decelerationParam w α p.1 p.2`, so no vector field with second component `regZ w α`
(and hence none of Models A–F) has an interior equilibrium or accelerating scaling attractor. -/
theorem no_accelerating_scaling_of_alpha_nonpos {w α : ℝ} (hw : 0 ≤ w) (hα : α ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    0 < regZ w α p ∧ 1 / 2 ≤ decelerationParam w α p.1 p.2 ∧
      (∀ μ, vfA w α μ p ≠ 0) ∧ (∀ β, vfB w α β p ≠ 0) ∧
      (∀ ξ, vfC w α ξ p ≠ 0) ∧ (∀ γ, vfD w α γ p ≠ 0) ∧
      (∀ δ, vfE w α δ p ≠ 0) ∧ (∀ ν, vfF w α ν p ≠ 0) := by
  have hz_pos : 0 < p.2 := hp.2.1
  have h1z_pos : 0 < 1 - p.2 := sub_pos.mpr hp.2.2
  have h1x_pos : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
  have hneg_α : 0 ≤ -α * p.1 * p.2 :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hα) hp.1.1.le) hz_pos.le
  have hbr : 0 < (1 + w * (1 - p.1)) * (1 - p.2) - α * p.1 * p.2 / 3 := by
    nlinarith [mul_pos (by nlinarith : 0 < 1 + w * (1 - p.1)) h1z_pos]
  have hreg : 0 < regZ w α p := by
    rw [regZ_apply]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hz_pos) h1z_pos) hbr
  have hq : 1 / 2 ≤ decelerationParam w α p.1 p.2 := by
    rw [decelerationParam_apply]
    have hnum : 0 ≤ 3 * w * (1 - p.1) - α * p.1 * p.2 / (1 - p.2) := by
      have hw1 : 0 ≤ 3 * w * (1 - p.1) := by positivity
      have hw2 : 0 ≤ (-α * p.1 * p.2) / (1 - p.2) := div_nonneg hneg_α h1z_pos.le
      have : -α * p.1 * p.2 / (1 - p.2) = -(α * p.1 * p.2 / (1 - p.2)) := by ring
      linarith
    linarith
  have hneq : ∀ f : ℝ × ℝ → ℝ × ℝ, (f p).2 = regZ w α p → f p ≠ 0 := fun f hf h0 ↦ by
    have : (f p).2 = 0 := congrArg Prod.snd h0
    linarith [hf]
  exact ⟨hreg, hq,
    fun μ ↦ hneq _ (by rw [vfA_def]),
    fun β ↦ hneq _ (by rw [vfB_def]),
    fun ξ ↦ hneq _ (by rw [vfC_def]),
    fun γ ↦ hneq _ (by rw [vfD_def]),
    fun δ ↦ hneq _ (by rw [vfE_def]),
    fun ν ↦ hneq _ (by rw [vfF_def])⟩

/-- **Non-interacting limit** (Section 4 line 1049): when the interaction parameter vanishes,
all six models reduce to the same vector field and admit no accelerating scaling attractors. -/
theorem no_accelerating_scaling_of_noninteracting {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    vfA w α 0 = vfB w α 0 ∧ vfB w α 0 = vfC w α 0 ∧ vfC w α 0 = vfD w α 0 ∧
      vfD w α 0 = vfE w α 0 ∧ vfE w α 0 = vfF w α 0 ∧
      ∀ p, ¬ IsAcceleratingScalingAttractor (vfA w α 0) w α p := by
  have hAB : vfA w α 0 = vfB w α 0 := by ext p <;> simp [vfA_apply, vfB_apply]
  have hBC : vfB w α 0 = vfC w α 0 := by
    ext p
    · simp [vfB_apply, vfC_apply]; ring
    · simp [vfB_apply, vfC_apply]
  have hCD : vfC w α 0 = vfD w α 0 := by
    ext p
    · simp [vfC_apply, vfD_apply]; ring
    · simp [vfC_apply, vfD_apply]
  have hDE : vfD w α 0 = vfE w α 0 := by ext p <;> simp [vfD_apply, vfE_apply]
  have hEF : vfE w α 0 = vfF w α 0 := by ext p <;> simp [vfE_apply, vfF_apply]
  refine ⟨hAB, hBC, hCD, hDE, hEF, fun p hp ↦ ?_⟩
  rcases (acceleratingScalingAttractor_vfA_iff_eq_ptA4 hα hw p).mp hp with ⟨hlt, _⟩
  exact lt_irrefl 0 hlt

/-- **Unified Fig. 7 and Section 4/5 Classification Theorem**: summarizes the exact parameter
criteria across all six global/local DM, second-fluid, and mixed interaction classes for
`0 < α`, `0 ≤ w`. -/
theorem fig7_accelerating_scaling_classification {w α : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    (∀ μ, (∃ p, IsAcceleratingScalingAttractor (vfA w α μ) w α p) ↔ 0 < μ) ∧
    (∀ β, (∃ p, IsAcceleratingScalingAttractor (vfB w α β) w α p) ↔ 0 < β ∧ β < α) ∧
    (∀ ξ p, ¬ IsAcceleratingScalingAttractor (vfC w α ξ) w α p) ∧
    (∀ γ p, ¬ IsAcceleratingScalingAttractor (vfD w α γ) w α p) ∧
    (∀ δ, (∃ p, IsAcceleratingScalingAttractor (vfE w α δ) w α p) ↔ 3 * (1 + w) < δ) ∧
    (∀ ν p, ¬ IsAcceleratingScalingAttractor (vfF w α ν) w α p) :=
  ⟨fun _ ↦ exists_acceleratingScalingAttractor_vfA_iff hα hw,
   fun _ ↦ exists_acceleratingScalingAttractor_vfB_iff hα hw,
   fun ξ p ↦ not_isAcceleratingScalingAttractor_vfC hα hw ξ p,
   fun γ p ↦ not_isAcceleratingScalingAttractor_vfD hα hw γ p,
   fun _ ↦ exists_acceleratingScalingAttractor_vfE_iff hα hw,
   fun ν p ↦ not_isAcceleratingScalingAttractor_vfF hα hw ν p⟩

/-- **Section 4 Erratum Disproof 1** (`L988–991`): refutes the claim that accelerating scaling
solutions occur *only* for `Q = μ H ρ_dm` (`interactionA`) or `Q = Γ ρ_dm` (`interactionB`).
Model E (`w = 0, α = 1, δ = 4`) has the accelerating scaling attractor `(3/4, 4/5)`, yet
`interactionE 4` does not coincide with `interactionA μ` or `interactionB Γ` on positive
`(H, ρ_dm, ρ_f)`. -/
theorem sec4_not_only_models_A_B_disproof :
    IsAcceleratingScalingAttractor (vfE 0 1 4) 0 1 (3 / 4, 4 / 5) ∧
    (∀ μ : ℝ, ∃ H > (0 : ℝ), ∃ ρdm > (0 : ℝ), ∃ ρf > (0 : ℝ),
      interactionE 4 H ρdm ρf ≠ interactionA μ H ρdm) ∧
    (∀ Γ : ℝ, ∃ H > (0 : ℝ), ∃ ρdm > (0 : ℝ), ∃ ρf > (0 : ℝ),
      interactionE 4 H ρdm ρf ≠ interactionB Γ ρdm) := by
  refine ⟨?_, ?_, ?_⟩
  · have hE : ptE5 (0 : ℝ) 1 4 = (3 / 4, 4 / 5) := by simp [ptE5_apply]; norm_num
    rw [← hE]
    exact (acceleratingScalingAttractor_vfE_iff_eq_ptE5 zero_lt_one le_rfl
      (ptE5 0 1 4)).mpr ⟨by norm_num, rfl⟩
  · intro μ
    by_cases hμ : μ = 2
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, 2, by norm_num, ?_⟩
      simp [interactionE_apply, interactionA_apply, hμ]; norm_num
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
      simp only [interactionE_apply, interactionA_apply, mul_one]
      norm_num; exact Ne.symm hμ
  · intro Γ
    by_cases hΓ : Γ = 2
    · refine ⟨2, by norm_num, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
      simp [interactionE_apply, interactionB_apply, hΓ]; norm_num
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
      simp only [interactionE_apply, interactionB_apply, mul_one]
      norm_num; exact Ne.symm hΓ

/-- **Section 4 Erratum Disproof 2** (`L1036–1044`): refutes the sufficiency half of the stated
"if and only if three requirements" characterization (`Q` involves `ρ_dm` or global mixed density,
`Q > 0`, and `α > 0`): at `w = 0, α = 1`, both Model B (`β = 1`, i.e., `α = β > 0`) and
Model E (`δ = 3`, i.e., `δ = 3 (1 + w) > 0`) satisfy all three conditions yet admit no
accelerating scaling attractor. -/
theorem sec4_three_conditions_not_sufficient_disproof :
    (∀ H > (0 : ℝ), ∀ ρdm > (0 : ℝ), 0 < interactionB 1 ρdm) ∧
    (∀ p, ¬ IsAcceleratingScalingAttractor (vfB 0 1 1) 0 1 p) ∧
    (∀ H > (0 : ℝ), ∀ ρdm > (0 : ℝ), ∀ ρf > (0 : ℝ), 0 < interactionE 3 H ρdm ρf) ∧
    (∀ p, ¬ IsAcceleratingScalingAttractor (vfE 0 1 3) 0 1 p) := by
  refine ⟨fun _ _ ρdm hρ ↦ ?_, fun p hp ↦ ?_, fun H hH ρdm hdm ρf hf ↦ ?_, fun p hp ↦ ?_⟩
  · simp [interactionB_apply, hρ]
  · rcases (exists_acceleratingScalingAttractor_vfB_iff zero_lt_one le_rfl).mp ⟨p, hp⟩ with ⟨_, hlt⟩
    exact lt_irrefl 1 hlt
  · simp only [interactionE_apply]
    exact mul_pos (mul_pos (by norm_num) hH) (div_pos (mul_pos hdm hf) (add_pos hdm hf))
  · have hgt := (exists_acceleratingScalingAttractor_vfE_iff zero_lt_one le_rfl).mp ⟨p, hp⟩
    linarith

/-- **2D FLRW joint non-vacuity witness**: constructs positive `(κ, H₀, w, α)` and smooth
functions `(H, ρ_dm, ρ_f, Q)` satisfying `H > 0`, `H₀ > 0`, `ρ_dm > 0`, `ρ_f > 0`, both Friedmann
equations, both coupled conservation laws, negative creation pressure, `Ω_dm + Ω_f = 1`, and the
exact `HasDerivAt` autonomous system `hasDerivAt_xz_of_flrw` at `t = 0`. -/
theorem flrw_nonvacuity_2d :
    ∃ (κ H₀ w α Hdot ρdmdot ρfdot : ℝ) (H ρdm ρf Q : ℝ → ℝ),
      0 < κ ∧ 0 < H₀ ∧ 0 ≤ w ∧ 0 < α ∧
      0 < H 0 ∧ 0 < ρdm 0 ∧ 0 < ρf 0 ∧
      HasDerivAt H Hdot 0 ∧ HasDerivAt ρdm ρdmdot 0 ∧ HasDerivAt ρf ρfdot 0 ∧
      (H 0) ^ 2 = (κ ^ 2 / 3) * (ρdm 0 + ρf 0) ∧
      2 * Hdot + 3 * (H 0) ^ 2 = -κ ^ 2 * (creationPressure (α * H₀) (H 0) (ρdm 0) + w * ρf 0) ∧
      ρdmdot + 3 * H 0 * (1 - α * H₀ / (3 * H 0)) * ρdm 0 = -Q 0 ∧
      ρfdot + 3 * H 0 * (1 + w) * ρf 0 = Q 0 ∧
      creationPressure (α * H₀) (H 0) (ρdm 0) < 0 ∧
      HasDerivAt (fun s ↦ (κ ^ 2 * ρdm s / (3 * (H s) ^ 2), H₀ / (H₀ + H s)))
        (H 0 • generalSystem w α (κ ^ 2 * Q 0 / (3 * (H 0) ^ 3))
          (κ ^ 2 * ρdm 0 / (3 * (H 0) ^ 2), H₀ / (H₀ + H 0))) 0 := by
  let H : ℝ → ℝ := fun s ↦ 1 - (3 / 2) * s
  let ρdm : ℝ → ℝ := fun s ↦ 1 - s
  let ρf : ℝ → ℝ := fun s ↦ 2 - 8 * s
  let Q : ℝ → ℝ := fun _ ↦ 1
  have hH_d : HasDerivAt H (-3 / 2) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' 0).const_mul (3 / 2 : ℝ))
    exact hd.congr_deriv (by norm_num)
  have hdm_d : HasDerivAt ρdm (-1) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0)
    exact hd.congr_deriv (by norm_num)
  have hf_d : HasDerivAt ρf (-8) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub ((hasDerivAt_id' 0).const_mul (8 : ℝ))
    exact hd.congr_deriv (by norm_num)
  have hF1 : (H 0) ^ 2 = ((1 : ℝ) ^ 2 / 3) * (ρdm 0 + ρf 0) := by dsimp [H, ρdm, ρf]; norm_num
  have hF2 : 2 * (-3 / 2 : ℝ) + 3 * (H 0) ^ 2 =
      -(1 : ℝ) ^ 2 * (creationPressure (3 * 1) (H 0) (ρdm 0) + (1 / 2) * ρf 0) := by
    dsimp [H, ρdm, ρf]; simp [creationPressure_apply]; norm_num
  have hcdm : (-1 : ℝ) + 3 * H 0 * (1 - 3 * 1 / (3 * H 0)) * ρdm 0 = -Q 0 := by
    dsimp [H, ρdm, Q]; norm_num
  have hcf : (-8 : ℝ) + 3 * H 0 * (1 + (1 / 2 : ℝ)) * ρf 0 = Q 0 := by
    dsimp [H, ρf, Q]; norm_num
  exact ⟨1, 1, 1 / 2, 3, -3 / 2, -1, -8, H, ρdm, ρf, Q,
    zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    by dsimp [H]; norm_num, by dsimp [ρdm]; norm_num, by dsimp [ρf]; norm_num,
    hH_d, hdm_d, hf_d, hF1, hF2, hcdm, hcf,
    creationPressure_neg (by norm_num) (by dsimp [H]; norm_num) (by dsimp [ρdm]; norm_num),
    hasDerivAt_xz_of_flrw one_ne_zero (by dsimp [H]; norm_num) (by dsimp [H]; norm_num)
      hH_d hdm_d hF1 hF2 hcdm⟩

end Papers.arxiv_2604_21770

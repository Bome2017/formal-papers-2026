module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2607_00421.Model
public import Papers.arxiv_2607_00421.DynamicProgram

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Comparison Principle for the Saddle-Node Fold

This module formalizes Section 5 (`\ref{sec:general}`: Eqs. `\eqref{eq:branchstate}`,
`\eqref{eq:balance}`, `\eqref{eq:Rcurve}`, `\eqref{eq:foldmin}`, `\eqref{eq:Mge1}`, Lemmas
`\ref{lem:branch}` and `\ref{lem:m1pos}`, Theorem `\ref{thm:general}`, Remark
`\ref{rem:nounimodal}`, and Corollary `\ref{cor:dichotomy}`) of Fabio Sanchez, *"When
Self-Protection Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction
Model with Nonlinear Relapse"* (`arXiv:2607.00421v1`):

1. **Slow-manifold branch parameterization (`\eqref{eq:branchstate}`)**: `reformedBranch`
   ($\tilde{s}^*(a)$), `susceptibleBranch` ($s^*(a)$), `maxAddictedPrevalence`
   ($\bar{a} \in (0, 1)$), positivity characterization `susceptibleBranch_pos_iff`, simplex
   membership `branchState_mem_simplex3`, and derivatives at zero.
2. **Branch decomposition and saddle-node fold (Lemma `\ref{lem:branch}`, `\eqref{eq:Rcurve}`,
   `\eqref{eq:foldmin}`)**: `classicalBranchCurve` ($R_{\mathrm{cl}}(a)$), positivity, continuity,
   boundary asymptotics at $0^+$ and $\bar{a}^-$, endemic balance equivalence
   `endemicBalance_iff`, and fold thresholds `foldThreshold` ($\mathcal{R}_c^b(M)$) and
   `classicalFoldThreshold` ($\mathcal{R}_c^{\mathrm{cl}}$).
3. **Comparison principle, minimizer existence, and non-unimodality (Theorem `\ref{thm:general}`,
   Remark `\ref{rem:nounimodal}`)**: `foldThreshold_le_of_le`, `foldThreshold_le_classical`,
   `classicalFoldThreshold_le`, strict inequalities `foldThreshold_lt_classical` and
   `classicalFoldThreshold_lt`, classical minimizer existence
   `exists_isMinOn_classicalBranchCurve`, and an explicit smooth non-unimodal modifier witness
   `nonunimodal_comparison_witness`.
4. **Critical contact threshold, sufficient condition, and mixing-form dichotomy
   (`\eqref{eq:Mge1}`, Lemma `\ref{lem:m1pos}`, Corollary `\ref{cor:dichotomy}`)**:
   `criticalSusceptibleContact` ($C^s_{\mathrm{crit}}$), `one_le_mixingFactor_iff`,
   `criticalSusceptibleContact_lt_static`, `mixingFactor_ge_one_of_sufficient`,
   `mixingFactor_gt_one_of_sufficient`, `adaptiveBranchContact`, `adaptiveBranchModifier`,
   `frequencyBranchModifier`, and `mixing_form_dichotomy`.

## Main declarations

- `Papers.arxiv_2607_00421.reformedBranch`, `Papers.arxiv_2607_00421.susceptibleBranch`,
  `Papers.arxiv_2607_00421.maxAddictedPrevalence`
- `Papers.arxiv_2607_00421.classicalBranchCurve`, `Papers.arxiv_2607_00421.endemicBalance_iff`,
  `Papers.arxiv_2607_00421.foldThreshold`, `Papers.arxiv_2607_00421.classicalFoldThreshold`
- `Papers.arxiv_2607_00421.foldThreshold_le_of_le`,
  `Papers.arxiv_2607_00421.foldThreshold_le_classical`,
  `Papers.arxiv_2607_00421.classicalFoldThreshold_le`,
  `Papers.arxiv_2607_00421.foldThreshold_lt_classical`,
  `Papers.arxiv_2607_00421.classicalFoldThreshold_lt`,
  `Papers.arxiv_2607_00421.exists_isMinOn_classicalBranchCurve`,
  `Papers.arxiv_2607_00421.nonunimodal_comparison_witness`
- `Papers.arxiv_2607_00421.criticalSusceptibleContact`,
  `Papers.arxiv_2607_00421.one_le_mixingFactor_iff`,
  `Papers.arxiv_2607_00421.criticalSusceptibleContact_lt_static`,
  `Papers.arxiv_2607_00421.mixingFactor_ge_one_of_sufficient`,
  `Papers.arxiv_2607_00421.mixingFactor_gt_one_of_sufficient`,
  `Papers.arxiv_2607_00421.adaptiveBranchContact`,
  `Papers.arxiv_2607_00421.adaptiveBranchModifier`,
  `Papers.arxiv_2607_00421.frequencyBranchModifier`,
  `Papers.arxiv_2607_00421.mixing_form_dichotomy`

## Source correspondence

- `adaptive_sar_model.tex` (Section `\label{sec:general}`):
  - Eq. `\label{eq:branchstate}`: `reformedBranch`, `susceptibleBranch`, `maxAddictedPrevalence`,
    `susceptibleBranch_pos_iff`, `branchState_mem_simplex3`.
  - Lemma `\label{lem:branch}`, Eq. `\label{eq:balance}`, `\label{eq:foldmin}`:
    `classicalBranchCurve`, `endemicBalance_iff`, `foldThreshold`, `classicalFoldThreshold`.
  - Theorem `\label{thm:general}`, Remark `\label{rem:nounimodal}`: `foldThreshold_le_of_le`,
    `foldThreshold_le_classical`, `classicalFoldThreshold_le`, `foldThreshold_lt_classical`,
    `classicalFoldThreshold_lt`, `exists_isMinOn_classicalBranchCurve`,
    `nonunimodal_comparison_witness`.
  - Eq. `\label{eq:Mge1}`, Lemma `\label{lem:m1pos}`, Corollary `\label{cor:dichotomy}`:
    `criticalSusceptibleContact`, `one_le_mixingFactor_iff`, `criticalSusceptibleContact_lt_static`,
    `mixingFactor_ge_one_of_sufficient`, `mixingFactor_gt_one_of_sufficient`,
    `adaptiveBranchContact`, `adaptiveBranchModifier`, `frequencyBranchModifier`,
    `mixing_form_dichotomy`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-! ### Slow-manifold branch parameterization -/

/-- Slow-manifold reformed fraction `s̃*(a) = γ a / (φ a + μ)` along the endemic branch. -/
def reformedBranch (p : EpidemiologicalParams) (a : ℝ) : ℝ :=
  p.γ * a / (p.φ * a + p.μ)

/-- Definitional expansion of `reformedBranch`. -/
lemma reformedBranch_def (p : EpidemiologicalParams) (a : ℝ) :
    reformedBranch p a = p.γ * a / (p.φ * a + p.μ) :=
  rfl

@[simp, grind =]
lemma reformedBranch_zero (p : EpidemiologicalParams) : reformedBranch p 0 = 0 := by
  simp [reformedBranch]

lemma reformedBranch_nonneg {p : EpidemiologicalParams} (hp : p.IsAdmissible) {a : ℝ}
    (ha : 0 ≤ a) : 0 ≤ reformedBranch p a := by
  rw [reformedBranch_def]
  exact div_nonneg (mul_nonneg hp.gamma_pos.le ha)
    (add_nonneg (mul_nonneg hp.phi_pos.le ha) hp.mu_pos.le)

lemma reformedBranch_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible) {a : ℝ}
    (ha : 0 < a) : 0 < reformedBranch p a := by
  rw [reformedBranch_def]
  exact div_pos (mul_pos hp.gamma_pos ha)
    (add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha.le) hp.mu_pos)

/-- Slow-manifold susceptible fraction `s*(a) = 1 - a - s̃*(a)` along the endemic branch. -/
def susceptibleBranch (p : EpidemiologicalParams) (a : ℝ) : ℝ :=
  1 - a - reformedBranch p a

/-- Definitional expansion of `susceptibleBranch`. -/
lemma susceptibleBranch_def (p : EpidemiologicalParams) (a : ℝ) :
    susceptibleBranch p a = 1 - a - reformedBranch p a :=
  rfl

@[simp, grind =]
lemma susceptibleBranch_zero (p : EpidemiologicalParams) : susceptibleBranch p 0 = 1 := by
  simp [susceptibleBranch]

/-- Maximum feasible addicted prevalence `ā` along the slow-manifold branch, given by the unique
positive root of `s*(a) = 0`. -/
def maxAddictedPrevalence (p : EpidemiologicalParams) : ℝ :=
  ((p.φ - p.μ - p.γ) + Real.sqrt ((p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ)) / (2 * p.φ)

/-- Definitional expansion of `maxAddictedPrevalence`. -/
lemma maxAddictedPrevalence_def (p : EpidemiologicalParams) :
    maxAddictedPrevalence p =
      ((p.φ - p.μ - p.γ) + Real.sqrt ((p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ)) / (2 * p.φ) :=
  rfl

private lemma disc_gt_sq {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    (p.φ - p.μ - p.γ) ^ 2 < (p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ := by
  have h4 : 0 < 4 * p.φ * p.μ := mul_pos (mul_pos (by norm_num) hp.phi_pos) hp.mu_pos
  linarith

private lemma abs_lt_sqrt_disc {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    |p.φ - p.μ - p.γ| < Real.sqrt ((p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (disc_gt_sq hp)

/-- Strict positivity of the maximum addicted prevalence `ā > 0`. -/
theorem maxAddictedPrevalence_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    0 < maxAddictedPrevalence p := by
  rw [maxAddictedPrevalence_def]
  have habs := abs_lt_sqrt_disc hp
  have hneg : -(p.φ - p.μ - p.γ) ≤ |p.φ - p.μ - p.γ| := neg_le_abs _
  exact div_pos (by linarith) (mul_pos two_pos hp.phi_pos)

/-- Upper bound `ā < 1` on the maximum addicted prevalence. -/
theorem maxAddictedPrevalence_lt_one {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    maxAddictedPrevalence p < 1 := by
  rw [maxAddictedPrevalence_def, div_lt_one (mul_pos two_pos hp.phi_pos)]
  set B := p.φ - p.μ - p.γ
  set D := B ^ 2 + 4 * p.φ * p.μ
  have hsum_pos : 0 < p.φ + p.μ + p.γ := add_pos (add_pos hp.phi_pos hp.mu_pos) hp.gamma_pos
  have hD_nonneg : 0 ≤ D :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hp.phi_pos.le) hp.mu_pos.le)
  have hD_lt : D < (p.φ + p.μ + p.γ) ^ 2 := by
    have h4 : 0 < 4 * p.φ * p.γ := mul_pos (mul_pos (by norm_num) hp.phi_pos) hp.gamma_pos
    change (p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ < (p.φ + p.μ + p.γ) ^ 2
    linarith
  have hsqrt : Real.sqrt D < p.φ + p.μ + p.γ := by
    rw [← Real.sqrt_sq hsum_pos.le]
    exact Real.sqrt_lt_sqrt hD_nonneg hD_lt
  change B + Real.sqrt D < 2 * p.φ
  linarith

private lemma susceptibleBranch_eq_factor {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : 0 ≤ a) :
    susceptibleBranch p a =
      p.φ * (maxAddictedPrevalence p - a) *
        (a - ((p.φ - p.μ - p.γ) - Real.sqrt ((p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ)) /
          (2 * p.φ)) /
        (p.φ * a + p.μ) := by
  set B := p.φ - p.μ - p.γ
  set D := B ^ 2 + 4 * p.φ * p.μ
  set rPos := maxAddictedPrevalence p
  set rNeg := (B - Real.sqrt D) / (2 * p.φ)
  have hD_nonneg : 0 ≤ D :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hp.phi_pos.le) hp.mu_pos.le)
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nonneg
  have hden : p.φ * a + p.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha) hp.mu_pos).ne'
  have hphi : p.φ ≠ 0 := hp.phi_pos.ne'
  have hsum_roots : rPos + rNeg = B / p.φ := by
    dsimp [rPos, rNeg]
    rw [maxAddictedPrevalence_def]
    change (B + Real.sqrt D) / (2 * p.φ) + (B - Real.sqrt D) / (2 * p.φ) = B / p.φ
    field_simp [hphi]
    ring
  have hprod_roots : rPos * rNeg = -p.μ / p.φ := by
    dsimp [rPos, rNeg]
    rw [maxAddictedPrevalence_def]
    change (B + Real.sqrt D) / (2 * p.φ) * ((B - Real.sqrt D) / (2 * p.φ)) = -p.μ / p.φ
    field_simp [hphi]
    calc
      (B + Real.sqrt D) * (B - Real.sqrt D) = B ^ 2 - Real.sqrt D ^ 2 := by ring
      _ = B ^ 2 - D := by rw [hsqrt_sq]
      _ = -(2 ^ 2 * p.φ * p.μ) := by dsimp [D]; ring
  have hpoly : (1 - a) * (p.φ * a + p.μ) - p.γ * a = p.φ * (rPos - a) * (a - rNeg) := by
    calc
      (1 - a) * (p.φ * a + p.μ) - p.γ * a = p.μ + B * a - p.φ * a ^ 2 := by dsimp [B]; ring
      _ = p.φ * ((B / p.φ) * a - a ^ 2 - (-p.μ / p.φ)) := by field_simp [hphi]; ring
      _ = p.φ * ((rPos + rNeg) * a - a ^ 2 - rPos * rNeg) := by rw [hsum_roots, hprod_roots]
      _ = p.φ * (rPos - a) * (a - rNeg) := by ring
  rw [susceptibleBranch_def, reformedBranch_def, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  exact hpoly

private lemma negRoot_neg {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    ((p.φ - p.μ - p.γ) - Real.sqrt ((p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ)) / (2 * p.φ) < 0 := by
  have habs := abs_lt_sqrt_disc hp
  have hle : p.φ - p.μ - p.γ ≤ |p.φ - p.μ - p.γ| := le_abs_self _
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos two_pos hp.phi_pos)

/-- Positivity characterization along the slow manifold: for `a ≥ 0`, `s*(a) > 0` if and only
if `a < ā`. -/
theorem susceptibleBranch_pos_iff {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : 0 ≤ a) :
    0 < susceptibleBranch p a ↔ a < maxAddictedPrevalence p := by
  rw [susceptibleBranch_eq_factor hp ha]
  set rNeg := ((p.φ - p.μ - p.γ) - Real.sqrt ((p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ)) /
    (2 * p.φ)
  have hr_pos : 0 < a - rNeg := sub_pos.mpr ((negRoot_neg hp).trans_le ha)
  have hden_pos : 0 < p.φ * a + p.μ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha) hp.mu_pos
  rw [div_pos_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨hnum, hden⟩)
    · have h1 : 0 < p.φ * (maxAddictedPrevalence p - a) :=
        pos_of_mul_pos_left hnum hr_pos.le
      exact sub_pos.mp (pos_of_mul_pos_right h1 hp.phi_pos.le)
    · linarith
  · intro ha_lt
    exact Or.inl ⟨mul_pos (mul_pos hp.phi_pos (sub_pos.mpr ha_lt)) hr_pos, hden_pos⟩

/-- Nonnegativity characterization along the slow manifold: for `a ≥ 0`, `0 ≤ s*(a)` if and
only if `a ≤ ā`. -/
theorem susceptibleBranch_nonneg_iff {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ susceptibleBranch p a ↔ a ≤ maxAddictedPrevalence p := by
  rw [susceptibleBranch_eq_factor hp ha]
  set rNeg := ((p.φ - p.μ - p.γ) - Real.sqrt ((p.φ - p.μ - p.γ) ^ 2 + 4 * p.φ * p.μ)) /
    (2 * p.φ)
  have hr_pos : 0 < a - rNeg := sub_pos.mpr ((negRoot_neg hp).trans_le ha)
  have hden_pos : 0 < p.φ * a + p.μ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha) hp.mu_pos
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨hnum, hden⟩)
    · have h1 : 0 ≤ p.φ * (maxAddictedPrevalence p - a) :=
        nonneg_of_mul_nonneg_left hnum hr_pos
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 hp.phi_pos)
    · linarith
  · intro ha_le
    exact Or.inl ⟨mul_nonneg (mul_nonneg hp.phi_pos.le (sub_nonneg.mpr ha_le)) hr_pos.le,
      hden_pos.le⟩

/-- At `a = ā`, the slow-manifold susceptible fraction vanishes: `s*(ā) = 0`. -/
theorem susceptibleBranch_eq_zero_aBar {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    susceptibleBranch p (maxAddictedPrevalence p) = 0 := by
  rw [susceptibleBranch_eq_factor hp (maxAddictedPrevalence_pos hp).le, sub_self, mul_zero,
    zero_mul, zero_div]

/-- Every slow-manifold branch point `(s*(a), a, s̃*(a))` with `a ∈ [0, ā]` lies in the state
simplex `simplex3`. -/
theorem branchState_mem_simplex3 {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : a ∈ Set.Icc 0 (maxAddictedPrevalence p)) :
    !₂[susceptibleBranch p a, a, reformedBranch p a] ∈ simplex3 := by
  rw [mem_simplex3_iff]
  refine ⟨(susceptibleBranch_nonneg_iff hp ha.1).mpr ha.2, ha.1, reformedBranch_nonneg hp ha.1, ?_⟩
  simp [susceptibleBranch_def]
  ring

/-- Derivative of `a ↦ s̃*(a)` at `a = 0` equals `γ / μ`. -/
theorem hasDerivAt_reformedBranch_zero {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    HasDerivAt (reformedBranch p) (p.γ / p.μ) 0 := by
  have hnum : HasDerivAt (fun a : ℝ ↦ p.γ * a) p.γ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul p.γ
  have hden : HasDerivAt (fun a : ℝ ↦ p.φ * a + p.μ) p.φ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul p.φ).add_const p.μ
  have hdiv := hnum.div hden (by simpa using hp.mu_pos.ne')
  have hfun : reformedBranch p = fun a : ℝ ↦ (p.γ * a) / (p.φ * a + p.μ) := rfl
  rw [hfun]
  refine hdiv.congr_deriv ?_
  have hμ : p.μ ≠ 0 := hp.mu_pos.ne'
  field_simp [hμ]
  ring

/-- Derivative of `a ↦ s*(a)` at `a = 0` equals `-(1 + γ / μ)`. -/
theorem hasDerivAt_susceptibleBranch_zero {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    HasDerivAt (susceptibleBranch p) (-(1 + p.γ / p.μ)) 0 := by
  have hlin : HasDerivAt (fun a : ℝ ↦ 1 - a) (-1) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    have hfun : (fun a : ℝ ↦ 1 - a) = (fun _ : ℝ ↦ (1 : ℝ)) - id := by
      ext a
      simp
    rw [hfun]
    exact h.congr_deriv (by ring)
  have hsub := hlin.sub (hasDerivAt_reformedBranch_zero hp)
  have hfun : susceptibleBranch p = fun a : ℝ ↦ (1 - a) - reformedBranch p a := rfl
  rw [hfun]
  exact hsub.congr_deriv (by ring)

/-! ### Branch decomposition and saddle-node fold -/

/-- Classical SAR bifurcation curve `R_cl(a)` along the slow manifold `a ∈ (0, ā)`. -/
def classicalBranchCurve (p : EpidemiologicalParams) (a : ℝ) : ℝ :=
  (1 + p.ν * reformedBranch p a) * ((p.μ + p.γ) - p.φ * reformedBranch p a) /
    ((p.μ + p.γ) * susceptibleBranch p a)

/-- Definitional expansion of `classicalBranchCurve`. -/
lemma classicalBranchCurve_def (p : EpidemiologicalParams) (a : ℝ) :
    classicalBranchCurve p a =
      (1 + p.ν * reformedBranch p a) * ((p.μ + p.γ) - p.φ * reformedBranch p a) /
        ((p.μ + p.γ) * susceptibleBranch p a) :=
  rfl

lemma add_sub_phi_mul_reformedBranch {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : 0 ≤ a) :
    (p.μ + p.γ) - p.φ * reformedBranch p a = p.μ + p.γ * p.μ / (p.φ * a + p.μ) := by
  have hden : p.φ * a + p.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha) hp.mu_pos).ne'
  rw [reformedBranch_def]
  field_simp [hden]
  ring

lemma add_sub_phi_mul_reformedBranch_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : 0 ≤ a) :
    0 < (p.μ + p.γ) - p.φ * reformedBranch p a := by
  rw [add_sub_phi_mul_reformedBranch hp ha]
  have hden : 0 < p.φ * a + p.μ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha) hp.mu_pos
  exact add_pos_of_pos_of_nonneg hp.mu_pos
    (div_nonneg (mul_nonneg hp.gamma_pos.le hp.mu_pos.le) hden.le)

/-- Strict positivity of the classical branch curve `R_cl(a) > 0` on `(0, ā)`. -/
theorem classicalBranchCurve_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxAddictedPrevalence p)) :
    0 < classicalBranchCurve p a := by
  have h1 : 0 < 1 + p.ν * reformedBranch p a := by
    linarith [mul_nonneg hp.nu_nonneg (reformedBranch_nonneg hp ha.1.le)]
  have h2 : 0 < (p.μ + p.γ) - p.φ * reformedBranch p a :=
    add_sub_phi_mul_reformedBranch_pos hp ha.1.le
  have h3 : 0 < (p.μ + p.γ) * susceptibleBranch p a :=
    mul_pos (add_pos hp.mu_pos hp.gamma_pos) ((susceptibleBranch_pos_iff hp ha.1.le).mpr ha.2)
  rw [classicalBranchCurve_def]
  exact div_pos (mul_pos h1 h2) h3

private lemma continuousOn_reformedBranch_Ioi {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    ContinuousOn (reformedBranch p) (Set.Ioi (-p.μ / p.φ)) := by
  refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn fun a ha ↦ ?_
  have ha' : -p.μ / p.φ < a := ha
  have hpos : 0 < p.φ * a + p.μ := by
    have hmul : -p.μ < p.φ * a := by
      have h1 := mul_lt_mul_of_pos_left ha' hp.phi_pos
      have hphi : p.φ ≠ 0 := hp.phi_pos.ne'
      have heq : p.φ * (-p.μ / p.φ) = -p.μ := by field_simp [hphi]
      linarith
    linarith
  exact hpos.ne'

private lemma continuousOn_susceptibleBranch_Ioi {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) :
    ContinuousOn (susceptibleBranch p) (Set.Ioi (-p.μ / p.φ)) :=
  ((continuous_const.sub continuous_id).continuousOn).sub (continuousOn_reformedBranch_Ioi hp)

private lemma continuousAt_reformedBranch_of_nonneg {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousAt (reformedBranch p) a := by
  have hmem : a ∈ Set.Ioi (-p.μ / p.φ) := by
    have hneg : -p.μ / p.φ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp.mu_pos) hp.phi_pos
    exact hneg.trans_le ha
  exact (continuousOn_reformedBranch_Ioi hp).continuousAt (isOpen_Ioi.mem_nhds hmem)

private lemma continuousAt_susceptibleBranch_of_nonneg {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousAt (susceptibleBranch p) a := by
  have hmem : a ∈ Set.Ioi (-p.μ / p.φ) := by
    have hneg : -p.μ / p.φ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp.mu_pos) hp.phi_pos
    exact hneg.trans_le ha
  exact (continuousOn_susceptibleBranch_Ioi hp).continuousAt (isOpen_Ioi.mem_nhds hmem)

/-- Continuity of `R_cl` on the open slow-manifold interval `(0, ā)`. -/
theorem continuousOn_classicalBranchCurve {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    ContinuousOn (classicalBranchCurve p) (Set.Ioo 0 (maxAddictedPrevalence p)) := by
  intro a ha
  have hr : ContinuousAt (reformedBranch p) a :=
    continuousAt_reformedBranch_of_nonneg hp ha.1.le
  have hs : ContinuousAt (susceptibleBranch p) a :=
    continuousAt_susceptibleBranch_of_nonneg hp ha.1.le
  have hnum : ContinuousAt
      (fun x ↦ (1 + p.ν * reformedBranch p x) * ((p.μ + p.γ) - p.φ * reformedBranch p x)) a :=
    (continuousAt_const.add (continuousAt_const.mul hr)).mul
      (continuousAt_const.sub (continuousAt_const.mul hr))
  have hden : ContinuousAt (fun x ↦ (p.μ + p.γ) * susceptibleBranch p x) a :=
    continuousAt_const.mul hs
  have hden_ne : (p.μ + p.γ) * susceptibleBranch p a ≠ 0 :=
    (mul_pos (add_pos hp.mu_pos hp.gamma_pos)
      ((susceptibleBranch_pos_iff hp ha.1.le).mpr ha.2)).ne'
  exact (hnum.div hden hden_ne).continuousWithinAt

/-- Right-hand limit at the addiction-free boundary: `lim_{a → 0⁺} R_cl(a) = 1`. -/
theorem tendsto_classicalBranchCurve_zero {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    Tendsto (classicalBranchCurve p) (𝓝[>] 0) (𝓝 1) := by
  have hr : ContinuousAt (reformedBranch p) 0 :=
    continuousAt_reformedBranch_of_nonneg hp le_rfl
  have hs : ContinuousAt (susceptibleBranch p) 0 :=
    continuousAt_susceptibleBranch_of_nonneg hp le_rfl
  have hnum : ContinuousAt
      (fun x ↦ (1 + p.ν * reformedBranch p x) * ((p.μ + p.γ) - p.φ * reformedBranch p x)) 0 :=
    (continuousAt_const.add (continuousAt_const.mul hr)).mul
      (continuousAt_const.sub (continuousAt_const.mul hr))
  have hden : ContinuousAt (fun x ↦ (p.μ + p.γ) * susceptibleBranch p x) 0 :=
    continuousAt_const.mul hs
  have hden_ne : (p.μ + p.γ) * susceptibleBranch p 0 ≠ 0 := by
    rw [susceptibleBranch_zero, mul_one]
    exact (add_pos hp.mu_pos hp.gamma_pos).ne'
  have hcont : ContinuousAt (classicalBranchCurve p) 0 := hnum.div hden hden_ne
  have hval : classicalBranchCurve p 0 = 1 := by
    rw [classicalBranchCurve_def, reformedBranch_zero, susceptibleBranch_zero]
    have hmg : p.μ + p.γ ≠ 0 := (add_pos hp.mu_pos hp.gamma_pos).ne'
    field_simp [hmg]
    ring
  rw [← hval]
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-- Left-hand blow-up at the upper branch boundary: `lim_{a → ā⁻} R_cl(a) = +∞`. -/
theorem tendsto_classicalBranchCurve_aBar {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    Tendsto (classicalBranchCurve p) (𝓝[<] (maxAddictedPrevalence p)) atTop := by
  set aBar := maxAddictedPrevalence p
  have haBar_pos : 0 < aBar := maxAddictedPrevalence_pos hp
  have hr : ContinuousAt (reformedBranch p) aBar :=
    continuousAt_reformedBranch_of_nonneg hp haBar_pos.le
  have hs : ContinuousAt (susceptibleBranch p) aBar :=
    continuousAt_susceptibleBranch_of_nonneg hp haBar_pos.le
  set N : ℝ → ℝ := fun x ↦
    (1 + p.ν * reformedBranch p x) * ((p.μ + p.γ) - p.φ * reformedBranch p x)
  set D : ℝ → ℝ := fun x ↦ (p.μ + p.γ) * susceptibleBranch p x
  have hN_tend : Tendsto N (𝓝[<] aBar) (𝓝 (N aBar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((continuousAt_const.add (continuousAt_const.mul hr)).mul
        (continuousAt_const.sub (continuousAt_const.mul hr))).tendsto)
  have hN_pos : 0 < N aBar := by
    have h1 : 0 < 1 + p.ν * reformedBranch p aBar := by
      linarith [mul_nonneg hp.nu_nonneg (reformedBranch_nonneg hp haBar_pos.le)]
    have h2 : 0 < (p.μ + p.γ) - p.φ * reformedBranch p aBar :=
      add_sub_phi_mul_reformedBranch_pos hp haBar_pos.le
    exact mul_pos h1 h2
  have hD_zero : D aBar = 0 := by
    dsimp [D]
    rw [susceptibleBranch_eq_zero_aBar hp, mul_zero]
  have hD_tend : Tendsto D (𝓝[<] aBar) (𝓝 0) := by
    rw [← hD_zero]
    exact tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_const.mul hs).tendsto
  have hD_pos : ∀ᶠ x in 𝓝[<] aBar, 0 < D x := by
    have hIoi : ∀ᶠ x in 𝓝[<] aBar, x ∈ Set.Ioi (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds haBar_pos)
    filter_upwards [hIoi, self_mem_nhdsWithin] with x hx0 hxBar
    exact mul_pos (add_pos hp.mu_pos hp.gamma_pos)
      ((susceptibleBranch_pos_iff hp (Set.mem_Ioi.mp hx0).le).mpr hxBar)
  have hD_gt : Tendsto D (𝓝[<] aBar) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD_tend hD_pos
  have hcurve : classicalBranchCurve p = fun x ↦ N x * (D x)⁻¹ := by
    ext x
    rw [classicalBranchCurve_def, div_eq_mul_inv]
  rw [hcurve]
  exact hN_tend.pos_mul_atTop hN_pos (tendsto_inv_nhdsGT_zero.comp hD_gt)

/-- **Branch decomposition**: for `a ∈ (0, ā)` and `M ≠ 0`, the endemic balance equation
`β g(s̃*(a)) M s*(a) + φ s̃*(a) = μ + γ` holds if and only if `R₀ = R_cl(a) / M`. -/
theorem endemicBalance_iff {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxAddictedPrevalence p)) {M : ℝ} (hM : M ≠ 0) :
    p.β * reducingFn p (reformedBranch p a) * M * susceptibleBranch p a +
        p.φ * reformedBranch p a = p.μ + p.γ ↔
      basicReprodNum p = classicalBranchCurve p a / M := by
  set st := reformedBranch p a
  set s := susceptibleBranch p a
  have hst_nonneg : 0 ≤ st := reformedBranch_nonneg hp ha.1.le
  have h1nu : 1 + p.ν * st ≠ 0 := by
    linarith [mul_nonneg hp.nu_nonneg hst_nonneg]
  have hs_ne : s ≠ 0 := ((susceptibleBranch_pos_iff hp ha.1.le).mpr ha.2).ne'
  have hmg : p.μ + p.γ ≠ 0 := (add_pos hp.mu_pos hp.gamma_pos).ne'
  rw [reducingFn_def, basicReprodNum_def, classicalBranchCurve_def]
  change p.β * (p.κ / (1 + p.ν * st)) * M * s + p.φ * st = p.μ + p.γ ↔
    p.β * p.κ / (p.μ + p.γ) =
      ((1 + p.ν * st) * ((p.μ + p.γ) - p.φ * st) / ((p.μ + p.γ) * s)) / M
  constructor
  · intro h
    have hpoly : p.β * p.κ * M * s = (1 + p.ν * st) * ((p.μ + p.γ) - p.φ * st) := by
      have hsub : p.β * (p.κ / (1 + p.ν * st)) * M * s = (p.μ + p.γ) - p.φ * st := by linarith
      calc
        p.β * p.κ * M * s = (1 + p.ν * st) * (p.β * (p.κ / (1 + p.ν * st)) * M * s) := by
            field_simp [h1nu]
        _ = (1 + p.ν * st) * ((p.μ + p.γ) - p.φ * st) := by rw [hsub]
    field_simp [hmg, hs_ne, hM]
    linear_combination hpoly
  · intro h
    have hpoly : p.β * p.κ * M * s = (1 + p.ν * st) * ((p.μ + p.γ) - p.φ * st) := by
      have h' : p.β * p.κ / (p.μ + p.γ) =
          (1 + p.ν * st) * ((p.μ + p.γ) - p.φ * st) / ((p.μ + p.γ) * s * M) := by
        rw [h, div_div]
      rw [div_eq_div_iff hmg (mul_ne_zero (mul_ne_zero hmg hs_ne) hM)] at h'
      have hcancel : (p.μ + p.γ) * (p.β * p.κ * M * s) =
          (p.μ + p.γ) * ((1 + p.ν * st) * ((p.μ + p.γ) - p.φ * st)) := by
        linear_combination h'
      exact mul_left_cancel₀ hmg hcancel
    have hsub : p.β * (p.κ / (1 + p.ν * st)) * M * s = (p.μ + p.γ) - p.φ * st := by
      field_simp [h1nu]
      linear_combination hpoly
    linarith

/-- Saddle-node fold threshold `R_c^b(M) = inf_{a ∈ (0, ā)} R_cl(a) / M(a)` for a behavioral
modifier `M`. -/
def foldThreshold (p : EpidemiologicalParams) (M : ℝ → ℝ) : ℝ :=
  sInf ((fun a ↦ classicalBranchCurve p a / M a) '' Set.Ioo 0 (maxAddictedPrevalence p))

/-- Definitional expansion of `foldThreshold`. -/
lemma foldThreshold_def (p : EpidemiologicalParams) (M : ℝ → ℝ) :
    foldThreshold p M =
      sInf ((fun a ↦ classicalBranchCurve p a / M a) '' Set.Ioo 0 (maxAddictedPrevalence p)) :=
  rfl

/-- Classical saddle-node fold threshold `R_c^cl = inf_{a ∈ (0, ā)} R_cl(a)`. -/
def classicalFoldThreshold (p : EpidemiologicalParams) : ℝ :=
  foldThreshold p (fun _ ↦ 1)

/-- Definitional expansion of `classicalFoldThreshold`. -/
lemma classicalFoldThreshold_def (p : EpidemiologicalParams) :
    classicalFoldThreshold p = foldThreshold p (fun _ ↦ 1) :=
  rfl

lemma classicalFoldThreshold_eq_sInf (p : EpidemiologicalParams) :
    classicalFoldThreshold p =
      sInf (classicalBranchCurve p '' Set.Ioo 0 (maxAddictedPrevalence p)) := by
  simp [classicalFoldThreshold_def, foldThreshold_def]

private lemma branchInterval_nonempty {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    (Set.Ioo 0 (maxAddictedPrevalence p)).Nonempty := by
  have haBar : 0 < maxAddictedPrevalence p := maxAddictedPrevalence_pos hp
  exact ⟨maxAddictedPrevalence p / 2, half_pos haBar, half_lt_self haBar⟩

/-- Lower boundedness of the branch image `R_cl / M` on `(0, ā)` whenever `M > 0`. -/
lemma foldThreshold_bddBelow {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {M : ℝ → ℝ} (hM : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 0 < M a) :
    BddBelow ((fun a ↦ classicalBranchCurve p a / M a) '' Set.Ioo 0 (maxAddictedPrevalence p)) := by
  refine ⟨0, ?_⟩
  rintro y ⟨a, ha, rfl⟩
  exact div_nonneg (classicalBranchCurve_pos hp ha).le (hM a ha).le

/-- Nonnegativity of the saddle-node fold threshold `R_c^b(M) ≥ 0` whenever `M > 0` on `(0, ā)`. -/
theorem foldThreshold_nonneg {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {M : ℝ → ℝ} (hM : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 0 < M a) :
    0 ≤ foldThreshold p M := by
  rw [foldThreshold_def]
  refine le_csInf ((branchInterval_nonempty hp).image _) ?_
  rintro y ⟨a, ha, rfl⟩
  exact div_nonneg (classicalBranchCurve_pos hp ha).le (hM a ha).le

/-! ### Comparison principle, minimizer existence, and non-unimodality -/

/-- **General comparison principle**: if `0 < M₂(a) ≤ M₁(a)` for all `a ∈ (0, ā)`, then
`R_c^b(M₁) ≤ R_c^b(M₂)`. -/
theorem foldThreshold_le_of_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {M₁ M₂ : ℝ → ℝ}
    (hM : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 0 < M₂ a ∧ M₂ a ≤ M₁ a) :
    foldThreshold p M₁ ≤ foldThreshold p M₂ := by
  rw [foldThreshold_def, foldThreshold_def]
  have hbdd : BddBelow
      ((fun a ↦ classicalBranchCurve p a / M₁ a) '' Set.Ioo 0 (maxAddictedPrevalence p)) :=
    foldThreshold_bddBelow hp fun a ha ↦ (hM a ha).1.trans_le (hM a ha).2
  refine le_csInf ((branchInterval_nonempty hp).image _) ?_
  rintro y ⟨a, ha, rfl⟩
  have h1 : classicalBranchCurve p a / M₁ a ≤ classicalBranchCurve p a / M₂ a :=
    div_le_div_of_nonneg_left (classicalBranchCurve_pos hp ha).le (hM a ha).1 (hM a ha).2
  have h2 : sInf ((fun x ↦ classicalBranchCurve p x / M₁ x) ''
      Set.Ioo 0 (maxAddictedPrevalence p)) ≤ classicalBranchCurve p a / M₁ a :=
    csInf_le hbdd ⟨a, ha, rfl⟩
  exact h2.trans h1

/-- Basin-enlargement comparison: `M(a) ≥ 1` on `(0, ā)` implies `R_c^b(M) ≤ R_c^cl`. -/
theorem foldThreshold_le_classical {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {M : ℝ → ℝ} (hM : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 1 ≤ M a) :
    foldThreshold p M ≤ classicalFoldThreshold p :=
  foldThreshold_le_of_le hp fun a ha ↦ ⟨zero_lt_one, hM a ha⟩

/-- Basin-shrinking comparison: `0 < M(a) ≤ 1` on `(0, ā)` implies `R_c^cl ≤ R_c^b(M)`. -/
theorem classicalFoldThreshold_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {M : ℝ → ℝ} (hM : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 0 < M a ∧ M a ≤ 1) :
    classicalFoldThreshold p ≤ foldThreshold p M :=
  foldThreshold_le_of_le hp hM

/-- Strict basin-enlargement comparison: if `M ≥ 1` on `(0, ā)` and `M > 1` on a neighborhood of
a classical minimizer `a⋆ ∈ (0, ā)`, then `R_c^b(M) < R_c^cl`. -/
theorem foldThreshold_lt_classical {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {M : ℝ → ℝ} (hM : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 1 ≤ M a)
    {aStar : ℝ} (haStar : aStar ∈ Set.Ioo 0 (maxAddictedPrevalence p))
    (hmin : IsMinOn (classicalBranchCurve p) (Set.Ioo 0 (maxAddictedPrevalence p)) aStar)
    (hU : ∃ U ∈ 𝓝 aStar, ∀ a ∈ U, 1 < M a) :
    foldThreshold p M < classicalFoldThreshold p := by
  obtain ⟨U, hU_nhds, hU_gt⟩ := hU
  have haStar_gt : 1 < M aStar := hU_gt aStar (mem_of_mem_nhds hU_nhds)
  have hR_pos : 0 < classicalBranchCurve p aStar := classicalBranchCurve_pos hp haStar
  have hstrict : classicalBranchCurve p aStar / M aStar < classicalBranchCurve p aStar := by
    rw [div_lt_iff₀ (zero_lt_one.trans haStar_gt)]
    nlinarith
  have hbdd : BddBelow
      ((fun a ↦ classicalBranchCurve p a / M a) '' Set.Ioo 0 (maxAddictedPrevalence p)) :=
    foldThreshold_bddBelow hp fun a ha ↦ zero_lt_one.trans_le (hM a ha)
  have hle1 : foldThreshold p M ≤ classicalBranchCurve p aStar / M aStar := by
    rw [foldThreshold_def]
    exact csInf_le hbdd ⟨aStar, haStar, rfl⟩
  have hle2 : classicalBranchCurve p aStar ≤ classicalFoldThreshold p := by
    rw [classicalFoldThreshold_eq_sInf]
    refine le_csInf ⟨classicalBranchCurve p aStar, ⟨aStar, haStar, rfl⟩⟩ ?_
    rintro y ⟨a, ha, rfl⟩
    exact hmin ha
  exact hle1.trans_lt (hstrict.trans_le hle2)

/-- Strict basin-shrinking comparison: if `0 < M ≤ 1` on `(0, ā)` and `M < 1` on a neighborhood
of a minimizer `a⋆ ∈ (0, ā)` of `R_cl / M`, then `R_c^cl < R_c^b(M)`. -/
theorem classicalFoldThreshold_lt {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {M : ℝ → ℝ} (hM : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 0 < M a ∧ M a ≤ 1)
    {aStar : ℝ} (haStar : aStar ∈ Set.Ioo 0 (maxAddictedPrevalence p))
    (hmin : IsMinOn (fun a ↦ classicalBranchCurve p a / M a)
      (Set.Ioo 0 (maxAddictedPrevalence p)) aStar)
    (hU : ∃ U ∈ 𝓝 aStar, ∀ a ∈ U, M a < 1) :
    classicalFoldThreshold p < foldThreshold p M := by
  obtain ⟨U, hU_nhds, hU_lt⟩ := hU
  have haStar_lt : M aStar < 1 := hU_lt aStar (mem_of_mem_nhds hU_nhds)
  have haStar_pos : 0 < M aStar := (hM aStar haStar).1
  have hR_pos : 0 < classicalBranchCurve p aStar := classicalBranchCurve_pos hp haStar
  have hstrict : classicalBranchCurve p aStar < classicalBranchCurve p aStar / M aStar := by
    rw [lt_div_iff₀ haStar_pos]
    nlinarith
  have hbdd : BddBelow (classicalBranchCurve p '' Set.Ioo 0 (maxAddictedPrevalence p)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨a, ha, rfl⟩
    exact (classicalBranchCurve_pos hp ha).le
  have hle1 : classicalFoldThreshold p ≤ classicalBranchCurve p aStar := by
    rw [classicalFoldThreshold_eq_sInf]
    exact csInf_le hbdd ⟨aStar, haStar, rfl⟩
  have hle2 : classicalBranchCurve p aStar / M aStar ≤ foldThreshold p M := by
    rw [foldThreshold_def]
    refine le_csInf ⟨classicalBranchCurve p aStar / M aStar, ⟨aStar, haStar, rfl⟩⟩ ?_
    rintro y ⟨a, ha, rfl⟩
    exact hmin ha
  exact hle1.trans_lt (hstrict.trans_le hle2)

/-- Existence of a global minimizer `a⋆ ∈ (0, ā)` for the classical branch curve `R_cl` whenever
`R_cl(a₀) < 1` at some interior point `a₀ ∈ (0, ā)`. -/
theorem exists_isMinOn_classicalBranchCurve {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    (hex : ∃ a₀ ∈ Set.Ioo 0 (maxAddictedPrevalence p), classicalBranchCurve p a₀ < 1) :
    ∃ aStar ∈ Set.Ioo 0 (maxAddictedPrevalence p),
      IsMinOn (classicalBranchCurve p) (Set.Ioo 0 (maxAddictedPrevalence p)) aStar ∧
        classicalFoldThreshold p = classicalBranchCurve p aStar ∧
        classicalBranchCurve p aStar < 1 := by
  obtain ⟨a₀, ha₀, ha₀_lt⟩ := hex
  set aBar := maxAddictedPrevalence p
  have htend0 := tendsto_classicalBranchCurve_zero hp
  have htendBar := tendsto_classicalBranchCurve_aBar hp
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    Metric.mem_nhdsWithin_iff.mp (htend0 (Ioi_mem_nhds ha₀_lt))
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
    Metric.mem_nhdsWithin_iff.mp (htendBar (Ioi_mem_atTop (classicalBranchCurve p a₀)))
  set δ₁ := min a₀ (ε₁ / 2)
  set δ₂ := max a₀ (aBar - ε₂ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min ha₀.1 (half_pos hε₁_pos)
  have hδ₁_le : δ₁ ≤ a₀ := min_le_left _ _
  have hδ₂_ge : a₀ ≤ δ₂ := le_max_left _ _
  have hδ₂_lt : δ₂ < aBar := max_lt ha₀.2 (by linarith)
  have hsub : Set.Icc δ₁ δ₂ ⊆ Set.Ioo 0 aBar := fun x hx ↦
    ⟨hδ₁_pos.trans_le hx.1, hx.2.trans_lt hδ₂_lt⟩
  have hne : (Set.Icc δ₁ δ₂).Nonempty := ⟨a₀, hδ₁_le, hδ₂_ge⟩
  have hcont : ContinuousOn (classicalBranchCurve p) (Set.Icc δ₁ δ₂) :=
    (continuousOn_classicalBranchCurve hp).mono hsub
  obtain ⟨aStar, haStar_K, haStar_minK⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have haStar_Ioo : aStar ∈ Set.Ioo 0 aBar := hsub haStar_K
  have haStar_le_a₀ : classicalBranchCurve p aStar ≤ classicalBranchCurve p a₀ :=
    haStar_minK ⟨hδ₁_le, hδ₂_ge⟩
  have haStar_min : IsMinOn (classicalBranchCurve p) (Set.Ioo 0 aBar) aStar := by
    intro a ha
    rcases lt_trichotomy a δ₁ with hlt1 | rfl | hgt1
    · have hdist : dist a 0 < ε₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]
        linarith [min_le_right a₀ (ε₁ / 2)]
      have hgt : classicalBranchCurve p a₀ < classicalBranchCurve p a :=
        hε₁ ⟨Metric.mem_ball.mpr hdist, ha.1⟩
      exact haStar_le_a₀.trans hgt.le
    · exact haStar_minK ⟨le_rfl, hδ₁_le.trans hδ₂_ge⟩
    · rcases le_or_gt a δ₂ with hle2 | hgt2
      · exact haStar_minK ⟨hgt1.le, hle2⟩
      · have hdist : dist a aBar < ε₂ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha.2)]
          linarith [le_max_right a₀ (aBar - ε₂ / 2)]
        have hgt : classicalBranchCurve p a₀ < classicalBranchCurve p a :=
          hε₂ ⟨Metric.mem_ball.mpr hdist, ha.2⟩
        exact haStar_le_a₀.trans hgt.le
  have hfold_eq : classicalFoldThreshold p = classicalBranchCurve p aStar := by
    rw [classicalFoldThreshold_eq_sInf]
    refine IsLeast.csInf_eq ⟨⟨aStar, haStar_Ioo, rfl⟩, ?_⟩
    rintro y ⟨a, ha, rfl⟩
    exact haStar_min ha
  exact ⟨aStar, haStar_Ioo, haStar_min, hfold_eq, haStar_le_a₀.trans_lt ha₀_lt⟩

private lemma div_add_gamma_lt_classicalBranchCurve {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxAddictedPrevalence p)) :
    p.μ / (p.μ + p.γ) < classicalBranchCurve p a := by
  have hs_lt : susceptibleBranch p a < 1 := by
    rw [susceptibleBranch_def]
    linarith [ha.1, reformedBranch_pos hp ha.1]
  have hs_pos : 0 < susceptibleBranch p a := (susceptibleBranch_pos_iff hp ha.1.le).mpr ha.2
  have h1nu : 1 ≤ 1 + p.ν * reformedBranch p a := by
    linarith [mul_nonneg hp.nu_nonneg (reformedBranch_nonneg hp ha.1.le)]
  have hnum_gt : p.μ < (p.μ + p.γ) - p.φ * reformedBranch p a := by
    rw [add_sub_phi_mul_reformedBranch hp ha.1.le]
    have hden : 0 < p.φ * a + p.μ :=
      add_pos_of_nonneg_of_pos (mul_nonneg hp.phi_pos.le ha.1.le) hp.mu_pos
    linarith [div_pos (mul_pos hp.gamma_pos hp.mu_pos) hden]
  have hnum : p.μ < (1 + p.ν * reformedBranch p a) * ((p.μ + p.γ) - p.φ * reformedBranch p a) := by
    nlinarith [hp.mu_pos]
  have hmg : 0 < p.μ + p.γ := add_pos hp.mu_pos hp.gamma_pos
  have hden : (p.μ + p.γ) * susceptibleBranch p a < p.μ + p.γ := by nlinarith
  have hden_pos : 0 < (p.μ + p.γ) * susceptibleBranch p a := mul_pos hmg hs_pos
  rw [classicalBranchCurve_def, div_lt_div_iff₀ hmg hden_pos]
  nlinarith [hp.mu_pos]

private lemma div_add_gamma_le_classicalFoldThreshold {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) :
    p.μ / (p.μ + p.γ) ≤ classicalFoldThreshold p := by
  rw [classicalFoldThreshold_eq_sInf]
  refine le_csInf ((branchInterval_nonempty hp).image _) ?_
  rintro y ⟨a, ha, rfl⟩
  exact (div_add_gamma_lt_classicalBranchCurve hp ha).le

private lemma localMin_of_interior_isMinOn_Icc {g : ℝ → ℝ} {l r m : ℝ}
    (hcont : ContinuousOn g (Set.Icc l r)) (hlm : l < m) (hmr : m < r)
    (hml : g m < g l) (hmr_lt : g m < g r) :
    ∃ x ∈ Set.Ioo l r, IsLocalMin g x := by
  have hne : (Set.Icc l r).Nonempty := ⟨m, hlm.le, hmr.le⟩
  obtain ⟨x, hx_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hx_m : g x ≤ g m := hx_min ⟨hlm.le, hmr.le⟩
  have hxl : l < x := lt_of_le_of_ne hx_mem.1 (by rintro rfl; linarith)
  have hxr : x < r := lt_of_le_of_ne hx_mem.2 (by rintro rfl; linarith)
  exact ⟨x, ⟨hxl, hxr⟩, hx_min.isLocalMin (Icc_mem_nhds hxl hxr)⟩

/-- Explicit smooth non-unimodal modifier witness: constructs a smooth function `M ≥ 1` whose
modified branch curve `R_cl / M` has two distinct local minima on `(0, ā)` while still lowering
the fold threshold strictly below `R_c^cl`. -/
theorem nonunimodal_comparison_witness {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    ∃ M : ℝ → ℝ, ContDiff ℝ ⊤ M ∧
      (∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 1 ≤ M a) ∧
      ∃ a₁ ∈ Set.Ioo 0 (maxAddictedPrevalence p),
        ∃ a₂ ∈ Set.Ioo 0 (maxAddictedPrevalence p),
          a₁ ≠ a₂ ∧
            IsLocalMin (fun a ↦ classicalBranchCurve p a / M a) a₁ ∧
            IsLocalMin (fun a ↦ classicalBranchCurve p a / M a) a₂ ∧
            foldThreshold p M < classicalFoldThreshold p := by
  set aBar := maxAddictedPrevalence p
  have haBar_pos : 0 < aBar := maxAddictedPrevalence_pos hp
  have haBar_ne : aBar ≠ 0 := haBar_pos.ne'
  set l₁ := aBar / 8
  set m₁ := aBar / 4
  set r₁ := 3 * aBar / 8
  set l₂ := 5 * aBar / 8
  set m₂ := 3 * aBar / 4
  set r₂ := 7 * aBar / 8
  have hl₁_mem : l₁ ∈ Set.Ioo 0 aBar := by dsimp [l₁]; exact ⟨by linarith, by linarith⟩
  have hm₁_mem : m₁ ∈ Set.Ioo 0 aBar := by dsimp [m₁]; exact ⟨by linarith, by linarith⟩
  have hr₁_mem : r₁ ∈ Set.Ioo 0 aBar := by dsimp [r₁]; exact ⟨by linarith, by linarith⟩
  have hl₂_mem : l₂ ∈ Set.Ioo 0 aBar := by dsimp [l₂]; exact ⟨by linarith, by linarith⟩
  have hm₂_mem : m₂ ∈ Set.Ioo 0 aBar := by dsimp [m₂]; exact ⟨by linarith, by linarith⟩
  have hr₂_mem : r₂ ∈ Set.Ioo 0 aBar := by dsimp [r₂]; exact ⟨by linarith, by linarith⟩
  set R := classicalBranchCurve p
  have hRl₁ : 0 < R l₁ := classicalBranchCurve_pos hp hl₁_mem
  have hRm₁ : 0 < R m₁ := classicalBranchCurve_pos hp hm₁_mem
  have hRr₁ : 0 < R r₁ := classicalBranchCurve_pos hp hr₁_mem
  have hRl₂ : 0 < R l₂ := classicalBranchCurve_pos hp hl₂_mem
  have hRm₂ : 0 < R m₂ := classicalBranchCurve_pos hp hm₂_mem
  have hRr₂ : 0 < R r₂ := classicalBranchCurve_pos hp hr₂_mem
  set C : ℝ := max
    (max (2 * R m₁ / R l₁) (2 * R m₁ / R r₁))
    (max (max (2 * R m₂ / R l₂) (2 * R m₂ / R r₂))
      (R m₁ * (p.μ + p.γ) / p.μ)) + 1
  have hC1 : 2 * R m₁ / R l₁ < C :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_add_one _)
  have hC2 : 2 * R m₁ / R r₁ < C :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_add_one _)
  have hC3 : 2 * R m₂ / R l₂ < C :=
    lt_of_le_of_lt
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
      (lt_add_one _)
  have hC4 : 2 * R m₂ / R r₂ < C :=
    lt_of_le_of_lt
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      (lt_add_one _)
  have hC5 : R m₁ * (p.μ + p.γ) / p.μ < C :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_add_one _)
  have hC_pos : 0 < C := by
    have h0 : 0 < 2 * R m₁ / R l₁ := div_pos (mul_pos two_pos hRm₁) hRl₁
    linarith
  let M : ℝ → ℝ := fun a ↦ 2 + C * (Real.cos (4 * Real.pi * a / aBar)) ^ 2
  have hM_smooth : ContDiff ℝ ⊤ M := by
    have harg : ContDiff ℝ ⊤ (fun a : ℝ ↦ 4 * Real.pi * a / aBar) :=
      ((contDiff_const.mul contDiff_id).div_const aBar)
    exact contDiff_const.add (contDiff_const.mul ((Real.contDiff_cos.comp harg).pow 2))
  have hM_ge_two : ∀ a : ℝ, 2 ≤ M a := fun a ↦ by
    have hmul : 0 ≤ C * (Real.cos (4 * Real.pi * a / aBar)) ^ 2 :=
      mul_nonneg hC_pos.le (sq_nonneg _)
    dsimp [M]
    linarith
  have hM_ge_one : ∀ a ∈ Set.Ioo 0 aBar, 1 ≤ M a := fun a _ ↦ by linarith [hM_ge_two a]
  have hMl₁ : M l₁ = 2 := by
    dsimp [M, l₁]
    have harg : 4 * Real.pi * (aBar / 8) / aBar = Real.pi / 2 := by
      field_simp [haBar_ne]
      ring
    rw [harg, Real.cos_pi_div_two]
    ring
  have hHr₁ : M r₁ = 2 := by
    dsimp [M, r₁]
    have harg : 4 * Real.pi * (3 * aBar / 8) / aBar = Real.pi / 2 + Real.pi := by
      field_simp [haBar_ne]
      ring
    rw [harg, Real.cos_add_pi, Real.cos_pi_div_two]
    ring
  have hMl₂ : M l₂ = 2 := by
    dsimp [M, l₂]
    have harg : 4 * Real.pi * (5 * aBar / 8) / aBar = Real.pi / 2 + 2 * Real.pi := by
      field_simp [haBar_ne]
      ring
    rw [harg, Real.cos_add_two_pi, Real.cos_pi_div_two]
    ring
  have hMr₂ : M r₂ = 2 := by
    dsimp [M, r₂]
    have harg : 4 * Real.pi * (7 * aBar / 8) / aBar = (Real.pi / 2 + Real.pi) + 2 * Real.pi := by
      field_simp [haBar_ne]
      ring
    rw [harg, Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_pi_div_two]
    ring
  have hMm₁ : M m₁ = 2 + C := by
    dsimp [M, m₁]
    have harg : 4 * Real.pi * (aBar / 4) / aBar = Real.pi := by
      field_simp [haBar_ne]
    rw [harg, Real.cos_pi]
    ring
  have hMm₂ : M m₂ = 2 + C := by
    dsimp [M, m₂]
    have harg : 4 * Real.pi * (3 * aBar / 4) / aBar = Real.pi + 2 * Real.pi := by
      field_simp [haBar_ne]
      ring
    rw [harg, Real.cos_add_two_pi, Real.cos_pi]
    ring
  set g : ℝ → ℝ := fun a ↦ R a / M a
  have hg_cont : ContinuousOn g (Set.Ioo 0 aBar) :=
    (continuousOn_classicalBranchCurve hp).div hM_smooth.continuous.continuousOn
      fun a _ ↦ (by linarith [hM_ge_two a])
  have hsub1 : Set.Icc l₁ r₁ ⊆ Set.Ioo 0 aBar := fun x hx ↦
    ⟨hl₁_mem.1.trans_le hx.1, hx.2.trans_lt hr₁_mem.2⟩
  have hsub2 : Set.Icc l₂ r₂ ⊆ Set.Ioo 0 aBar := fun x hx ↦
    ⟨hl₂_mem.1.trans_le hx.1, hx.2.trans_lt hr₂_mem.2⟩
  have hgm₁_l₁ : g m₁ < g l₁ := by
    dsimp [g]
    rw [hMm₁, hMl₁, div_lt_div_iff₀ (by linarith) two_pos]
    rw [div_lt_iff₀ hRl₁] at hC1
    nlinarith
  have hgm₁_r₁ : g m₁ < g r₁ := by
    dsimp [g]
    rw [hMm₁, hHr₁, div_lt_div_iff₀ (by linarith) two_pos]
    rw [div_lt_iff₀ hRr₁] at hC2
    nlinarith
  have hgm₂_l₂ : g m₂ < g l₂ := by
    dsimp [g]
    rw [hMm₂, hMl₂, div_lt_div_iff₀ (by linarith) two_pos]
    rw [div_lt_iff₀ hRl₂] at hC3
    nlinarith
  have hgm₂_r₂ : g m₂ < g r₂ := by
    dsimp [g]
    rw [hMm₂, hMr₂, div_lt_div_iff₀ (by linarith) two_pos]
    rw [div_lt_iff₀ hRr₂] at hC4
    nlinarith
  obtain ⟨a₁, ha₁_Ioo1, ha₁_min⟩ := localMin_of_interior_isMinOn_Icc (hg_cont.mono hsub1)
    (by dsimp [l₁, m₁]; linarith) (by dsimp [m₁, r₁]; linarith) hgm₁_l₁ hgm₁_r₁
  obtain ⟨a₂, ha₂_Ioo2, ha₂_min⟩ := localMin_of_interior_isMinOn_Icc (hg_cont.mono hsub2)
    (by dsimp [l₂, m₂]; linarith) (by dsimp [m₂, r₂]; linarith) hgm₂_l₂ hgm₂_r₂
  have ha₁_mem : a₁ ∈ Set.Ioo 0 aBar := hsub1 (Ioo_subset_Icc_self ha₁_Ioo1)
  have ha₂_mem : a₂ ∈ Set.Ioo 0 aBar := hsub2 (Ioo_subset_Icc_self ha₂_Ioo2)
  have ha₁_ne_a₂ : a₁ ≠ a₂ := by
    have hr₁_lt_l₂ : r₁ < l₂ := by dsimp [r₁, l₂]; linarith
    linarith [ha₁_Ioo1.2, ha₂_Ioo2.1]
  have hfold_lt : foldThreshold p M < classicalFoldThreshold p := by
    have hbdd : BddBelow (g '' Set.Ioo 0 aBar) :=
      foldThreshold_bddBelow hp fun a ha ↦ zero_lt_one.trans_le (hM_ge_one a ha)
    have hle1 : foldThreshold p M ≤ g m₁ := by
      rw [foldThreshold_def]
      exact csInf_le hbdd ⟨m₁, hm₁_mem, rfl⟩
    have hlt2 : g m₁ < p.μ / (p.μ + p.γ) := by
      dsimp [g]
      rw [hMm₁, div_lt_div_iff₀ (by linarith) (add_pos hp.mu_pos hp.gamma_pos)]
      rw [div_lt_iff₀ hp.mu_pos] at hC5
      nlinarith [hp.mu_pos]
    exact hle1.trans_lt (hlt2.trans_le (div_add_gamma_le_classicalFoldThreshold hp))
  exact ⟨M, hM_smooth, hM_ge_one, a₁, ha₁_mem, a₂, ha₂_mem, ha₁_ne_a₂, ha₁_min, ha₂_min,
    hfold_lt⟩

/-! ### Critical contact threshold, sufficient condition, and mixing-form dichotomy -/

/-- Critical susceptible contact threshold `C^s_crit = c₀ (a ρ + s̃) / (a + s̃)` above which
the conditional proportional mixing factor satisfies `M ≥ 1`. -/
def criticalSusceptibleContact (q : BehavioralParams) (a st : ℝ) : ℝ :=
  staticSusceptibleContact q * (a * activityRatio q + st) / (a + st)

/-- Definitional expansion of `criticalSusceptibleContact`. -/
lemma criticalSusceptibleContact_def (q : BehavioralParams) (a st : ℝ) :
    criticalSusceptibleContact q a st =
      staticSusceptibleContact q * (a * activityRatio q + st) / (a + st) :=
  rfl

private lemma staticAddictedContact_eq_activityRatio_mul {q : BehavioralParams}
    (hq : q.IsAdmissible) :
    staticAddictedContact q = activityRatio q * staticSusceptibleContact q := by
  rw [staticAddictedContact_def, activityRatio_def, staticSusceptibleContact_def]
  have hbs : q.bs ≠ 0 := hq.bs_pos.ne'
  field_simp [hbs]

private lemma meanContact_eq_branch {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st Cs : ℝ} (hsum : s + a + st = 1) :
    meanContact q s a st Cs =
      (1 - (a + st)) * Cs + staticSusceptibleContact q * (a * activityRatio q + st) := by
  rw [meanContact_def, staticReformedContact_eq hq, staticAddictedContact_eq_activityRatio_mul hq]
  have hs_eq : s = 1 - (a + st) := by linarith
  rw [hs_eq]
  ring

private lemma sub_meanContact_eq {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st Cs : ℝ} (hsum : s + a + st = 1) (hast : a + st ≠ 0) :
    Cs - meanContact q s a st Cs = (a + st) * (Cs - criticalSusceptibleContact q a st) := by
  rw [meanContact_eq_branch hq hsum, criticalSusceptibleContact_def]
  field_simp [hast]
  ring

private lemma meanContact_pos_of_add_pos {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st Cs : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hast : 0 < a + st)
    (hCs : 0 ≤ Cs) :
    0 < meanContact q s a st Cs := by
  rw [meanContact_def]
  have hCa : 0 < staticAddictedContact q := staticAddictedContact_pos hq
  have hCr : 0 < staticReformedContact q := by
    rw [staticReformedContact_eq hq]
    exact staticSusceptibleContact_pos hq
  have h1 : 0 ≤ s * Cs := mul_nonneg hs hCs
  have h2 : 0 ≤ a * staticAddictedContact q := mul_nonneg ha hCa.le
  have h3 : 0 ≤ st * staticReformedContact q := mul_nonneg hst hCr.le
  by_cases ha0 : 0 < a
  · have h2' : 0 < a * staticAddictedContact q := mul_pos ha0 hCa
    linarith
  · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
    have hst0 : 0 < st := by linarith
    have h3' : 0 < st * staticReformedContact q := mul_pos hst0 hCr
    linarith

/-- Equivalence `M ≥ 1 ↔ C^s ≥ C^s_crit` on the simplex when `a + s̃ > 0`. -/
theorem one_le_mixingFactor_iff {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st Cs : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (hast : 0 < a + st) (hCs : 0 ≤ Cs) :
    1 ≤ mixingFactor q Cs s a st ↔ criticalSusceptibleContact q a st ≤ Cs := by
  have hmean_pos : 0 < meanContact q s a st Cs :=
    meanContact_pos_of_add_pos hq hs ha hst hast hCs
  rw [mixingFactor_def, one_le_div hmean_pos, ← sub_nonneg, sub_meanContact_eq hq hsum hast.ne']
  rw [mul_nonneg_iff_of_pos_left hast, sub_nonneg]

/-- Strict equivalence `M > 1 ↔ C^s > C^s_crit` on the simplex when `a + s̃ > 0`. -/
theorem one_lt_mixingFactor_iff {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st Cs : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (hast : 0 < a + st) (hCs : 0 ≤ Cs) :
    1 < mixingFactor q Cs s a st ↔ criticalSusceptibleContact q a st < Cs := by
  have hmean_pos : 0 < meanContact q s a st Cs :=
    meanContact_pos_of_add_pos hq hs ha hst hast hCs
  rw [mixingFactor_def, one_lt_div hmean_pos, ← sub_pos, sub_meanContact_eq hq hsum hast.ne']
  rw [mul_pos_iff_of_pos_left hast, sub_pos]

/-- Exact gap `c₀ - C^s_crit = c₀ a (1 - ρ) / (a + s̃)` between the static optimum and critical
contact threshold. -/
lemma staticSusceptibleContact_sub_critical (q : BehavioralParams) {a st : ℝ}
    (hast : a + st ≠ 0) :
    staticSusceptibleContact q - criticalSusceptibleContact q a st =
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) := by
  rw [criticalSusceptibleContact_def]
  field_simp [hast]
  ring

/-- Whenever addicted prevalence is positive (`a > 0`) and addicted individuals are less active
(`b^a < b^s`), the critical contact threshold is strictly below the static optimum:
`C^s_crit < c₀`. -/
theorem criticalSusceptibleContact_lt_static {q : BehavioralParams} (hq : q.IsAdmissible)
    (hba : q.ba < q.bs) {a st : ℝ} (ha : 0 < a) (hst : 0 ≤ st) :
    criticalSusceptibleContact q a st < staticSusceptibleContact q := by
  have hast : 0 < a + st := add_pos_of_pos_of_nonneg ha hst
  have hgap := staticSusceptibleContact_sub_critical q hast.ne'
  have hpos : 0 < staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) :=
    div_pos
      (mul_pos (mul_pos (staticSusceptibleContact_pos hq) ha)
        (sub_pos.mpr ((activityRatio_lt_one_iff hq).mpr hba)))
      hast
  linarith

/-- Sufficient condition for `M ≥ 1`: if the rigorous contact-reduction upper bound
`2 K_max L_p / κ_u` does not exceed `c₀ a (1 - ρ) / (a + s̃)`, then `M ≥ 1`. -/
theorem mixingFactor_ge_one_of_sufficient {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    {k τ : ℕ} (hk : k ≤ τ) {Cs : ℝ}
    (hCs_mem : Cs ∈ Set.Icc 0 (staticSusceptibleContact q))
    (hCs_max : IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k)
      (addictedValue p q k)) (Set.Icc 0 (staticSusceptibleContact q)) Cs)
    {Lp : ℝ} (hLp_nonneg : 0 ≤ Lp)
    (hLp : addictionProb p q (staticSusceptibleContact q) s a st -
      addictionProb p q Cs s a st ≤ Lp * (staticSusceptibleContact q - Cs))
    (hast : 0 < a + st)
    (hsuff : 2 * valueDiffUpperBound p q τ * Lp / flowUtilityStrongConcavity q ≤
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st)) :
    1 ≤ mixingFactor q Cs s a st := by
  have hred := contactReduction_le hp hq hs ha hst hsum hk hCs_mem hCs_max hLp_nonneg hLp
  have hgap := staticSusceptibleContact_sub_critical q hast.ne'
  have hcrit : criticalSusceptibleContact q a st ≤ Cs := by linarith
  exact (one_le_mixingFactor_iff hq hs ha hst hsum hast hCs_mem.1).mpr hcrit

/-- Strict sufficient condition for `M > 1`: when `a > 0` and `b^a < b^s`, the same bound with
interval Lipschitz constant `L_p` yields strict amplification `M > 1`. -/
theorem mixingFactor_gt_one_of_sufficient {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (hba : q.ba < q.bs) {s a st : ℝ}
    (hs : 0 ≤ s) (ha : 0 < a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    {k τ : ℕ} (hk : k ≤ τ) {Cs : ℝ}
    (hCs_mem : Cs ∈ Set.Icc 0 (staticSusceptibleContact q))
    (hCs_max : IsMaxOn (bellmanObj p q s a st (susceptibleValue p q s a st k)
      (addictedValue p q k)) (Set.Icc 0 (staticSusceptibleContact q)) Cs)
    {Lp : ℝ} (hLp : addictionProbIntervalLipschitz p q Cs s a st ≤ Lp)
    (hsuff : 2 * valueDiffUpperBound p q τ * Lp / flowUtilityStrongConcavity q ≤
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st)) :
    1 < mixingFactor q Cs s a st := by
  have hast : 0 < a + st := add_pos_of_pos_of_nonneg ha hst
  have hcrit : criticalSusceptibleContact q a st < Cs := by
    rcases eq_or_lt_of_le hCs_mem.2 with hCs_eq | hCs_lt
    · rw [hCs_eq]
      exact criticalSusceptibleContact_lt_static hq hba ha hst
    · have hred := contactReduction_lt hp hq hs ha hst hsum hk hCs_mem hCs_max hCs_lt hLp
      have hgap := staticSusceptibleContact_sub_critical q hast.ne'
      linarith
  exact (one_lt_mixingFactor_iff hq hs ha.le hst hsum hast hCs_mem.1).mpr hcrit

/-- Adaptive optimal susceptible contact evaluated along the slow-manifold branch
`(s*(a), a, s̃*(a))` at planning horizon `τ`. -/
def adaptiveBranchContact (p : EpidemiologicalParams) (q : BehavioralParams) (a : ℝ) : ℝ :=
  optimalContact p q (susceptibleBranch p a) a (reformedBranch p a) q.τ

/-- Definitional expansion of `adaptiveBranchContact`. -/
lemma adaptiveBranchContact_def (p : EpidemiologicalParams) (q : BehavioralParams) (a : ℝ) :
    adaptiveBranchContact p q a =
      optimalContact p q (susceptibleBranch p a) a (reformedBranch p a) q.τ :=
  rfl

/-- Conditional proportional mixing modifier `M(a)` along the slow-manifold branch under the
adaptive contact policy `C^{s*}(s*(a), a, s̃*(a); τ)`. -/
def adaptiveBranchModifier (p : EpidemiologicalParams) (q : BehavioralParams) (a : ℝ) : ℝ :=
  mixingFactor q (adaptiveBranchContact p q a) (susceptibleBranch p a) a (reformedBranch p a)

/-- Definitional expansion of `adaptiveBranchModifier`. -/
lemma adaptiveBranchModifier_def (p : EpidemiologicalParams) (q : BehavioralParams) (a : ℝ) :
    adaptiveBranchModifier p q a =
      mixingFactor q (adaptiveBranchContact p q a)
        (susceptibleBranch p a) a (reformedBranch p a) :=
  rfl

/-- Frequency-dependent mixing modifier `M_freq(a) = C^s(a) / c₀` along the branch. -/
def frequencyBranchModifier (q : BehavioralParams) (Cs : ℝ → ℝ) (a : ℝ) : ℝ :=
  Cs a / staticSusceptibleContact q

/-- Definitional expansion of `frequencyBranchModifier`. -/
lemma frequencyBranchModifier_def (q : BehavioralParams) (Cs : ℝ → ℝ) (a : ℝ) :
    frequencyBranchModifier q Cs a = Cs a / staticSusceptibleContact q :=
  rfl

/-- For any positive contact policy `0 < C^s(a) ≤ c₀`, the frequency-dependent modifier lies in
`(0, 1]`. -/
theorem frequencyBranchModifier_le_one {q : BehavioralParams} (hq : q.IsAdmissible)
    {Cs : ℝ → ℝ} {a : ℝ} (hCs_pos : 0 < Cs a)
    (hCs_le : Cs a ≤ staticSusceptibleContact q) :
    0 < frequencyBranchModifier q Cs a ∧ frequencyBranchModifier q Cs a ≤ 1 :=
  ⟨div_pos hCs_pos (staticSusceptibleContact_pos hq),
    (div_le_one (staticSusceptibleContact_pos hq)).mpr hCs_le⟩

/-- **Mixing-form dichotomy**: conditional proportional mixing with `M_prop ≥ 1` on `(0, ā)` and
`M_prop > 1` near a classical minimizer `a⋆` strictly lowers the fold threshold
(`R_c^b(M_prop) < R_c^cl`), whereas frequency-dependent coupling with `0 < C^s ≤ c₀` weakly raises
it (`R_c^cl ≤ R_c^b(C^s / c₀)`). -/
theorem mixing_form_dichotomy {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {M_prop Cs : ℝ → ℝ}
    (hM_ge : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 1 ≤ M_prop a)
    {aStar : ℝ} (haStar : aStar ∈ Set.Ioo 0 (maxAddictedPrevalence p))
    (hmin_cl : IsMinOn (classicalBranchCurve p) (Set.Ioo 0 (maxAddictedPrevalence p)) aStar)
    (hU_prop : ∃ U ∈ 𝓝 aStar, ∀ a ∈ U, 1 < M_prop a)
    (hCs_bounds : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p),
      0 < Cs a ∧ Cs a ≤ staticSusceptibleContact q) :
    foldThreshold p M_prop < classicalFoldThreshold p ∧
      classicalFoldThreshold p ≤ foldThreshold p (frequencyBranchModifier q Cs) :=
  ⟨foldThreshold_lt_classical hp hM_ge haStar hmin_cl hU_prop,
    classicalFoldThreshold_le hp fun a ha ↦
      frequencyBranchModifier_le_one hq (hCs_bounds a ha).1 (hCs_bounds a ha).2⟩

/-- Strict mixing-form dichotomy: when `C^s < c₀` on a neighborhood of a minimizer `a_freq` of
the frequency-dependent branch curve, the two fold thresholds strictly bracket `R_c^cl`:
`R_c^b(M_prop) < R_c^cl < R_c^b(C^s / c₀)`. -/
theorem mixing_form_dichotomy_strict {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {M_prop Cs : ℝ → ℝ}
    (hM_ge : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p), 1 ≤ M_prop a)
    {aStar : ℝ} (haStar : aStar ∈ Set.Ioo 0 (maxAddictedPrevalence p))
    (hmin_cl : IsMinOn (classicalBranchCurve p) (Set.Ioo 0 (maxAddictedPrevalence p)) aStar)
    (hU_prop : ∃ U ∈ 𝓝 aStar, ∀ a ∈ U, 1 < M_prop a)
    (hCs_bounds : ∀ a ∈ Set.Ioo 0 (maxAddictedPrevalence p),
      0 < Cs a ∧ Cs a ≤ staticSusceptibleContact q)
    {aFreq : ℝ} (haFreq : aFreq ∈ Set.Ioo 0 (maxAddictedPrevalence p))
    (hmin_freq : IsMinOn (fun a ↦ classicalBranchCurve p a / frequencyBranchModifier q Cs a)
      (Set.Ioo 0 (maxAddictedPrevalence p)) aFreq)
    (hU_freq : ∃ U ∈ 𝓝 aFreq, ∀ a ∈ U, Cs a < staticSusceptibleContact q) :
    foldThreshold p M_prop < classicalFoldThreshold p ∧
      classicalFoldThreshold p < foldThreshold p (frequencyBranchModifier q Cs) := by
  refine ⟨foldThreshold_lt_classical hp hM_ge haStar hmin_cl hU_prop, ?_⟩
  refine classicalFoldThreshold_lt hp
    (fun a ha ↦ frequencyBranchModifier_le_one hq (hCs_bounds a ha).1 (hCs_bounds a ha).2)
    haFreq hmin_freq ?_
  obtain ⟨U, hU_nhds, hU_lt⟩ := hU_freq
  exact ⟨U, hU_nhds, fun a ha ↦
    (div_lt_one (staticSusceptibleContact_pos hq)).mpr (hU_lt a ha)⟩

/-- Along the slow-manifold branch, `adaptiveBranchModifier p q a ≥ 1` whenever the global
Lipschitz reduction bound does not exceed `c₀ a (1 - ρ) / (a + s̃*(a))`. -/
theorem one_le_adaptiveBranchModifier_of_sufficient {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxAddictedPrevalence p))
    (hsuff : 2 * valueDiffUpperBound p q q.τ *
      addictionProbLipschitzBound p q a (reformedBranch p a) /
      flowUtilityStrongConcavity q ≤
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + reformedBranch p a)) :
    1 ≤ adaptiveBranchModifier p q a := by
  set s := susceptibleBranch p a
  set st := reformedBranch p a
  have hs : 0 ≤ s := (susceptibleBranch_nonneg_iff hp ha.1.le).mpr ha.2.le
  have ha0 : 0 ≤ a := ha.1.le
  have hst : 0 ≤ st := reformedBranch_nonneg hp ha.1.le
  have hsum : s + a + st = 1 := by
    dsimp [s, st]
    rw [susceptibleBranch_def]
    ring
  have hast : 0 < a + st := add_pos_of_pos_of_nonneg ha.1 hst
  rw [adaptiveBranchModifier_def, adaptiveBranchContact_def]
  cases hτ : q.τ with
  | zero =>
    rw [optimalContact_zero]
    have hgap := staticSusceptibleContact_sub_critical q hast.ne'
    have hnonneg : 0 ≤ staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) :=
      div_nonneg
        (mul_nonneg (mul_nonneg (staticSusceptibleContact_pos hq).le ha0)
          (sub_nonneg.mpr (activityRatio_le_one hq)))
        hast.le
    have hcrit : criticalSusceptibleContact q a st ≤ staticSusceptibleContact q := by linarith
    exact (one_le_mixingFactor_iff hq hs ha0 hst hsum hast
      (staticSusceptibleContact_pos hq).le).mpr hcrit
  | succ k =>
    set Cs := optimalContact p q s a st (k + 1)
    have hCs_mem := optimalContact_mem_Icc p hq hs ha0 hst hsum (k + 1)
    have hCs_max := isMaxOn_optimalContact p hq hs ha0 hst hsum k
    have hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
      have h1 : 0 < a * staticAddictedContact q := mul_pos ha.1 (staticAddictedContact_pos hq)
      have h2 : 0 ≤ st * staticReformedContact q := by
        rw [staticReformedContact_eq hq]
        exact mul_nonneg hst (staticSusceptibleContact_pos hq).le
      linarith
    set Lp := addictionProbLipschitzBound p q a st
    have hLp_nonneg : 0 ≤ Lp := by
      dsimp [Lp]
      rw [addictionProbLipschitzBound_def]
      exact div_nonneg
        (mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha0) hA0.le
    have hLip_le : addictionProbIntervalLipschitz p q Cs s a st ≤ Lp :=
      addictionProbIntervalLipschitz_le_bound hp hq hCs_mem.1 hs ha0 hst hA0
    have hpa_sub : addictionProb p q (staticSusceptibleContact q) s a st -
        addictionProb p q Cs s a st ≤ Lp * (staticSusceptibleContact q - Cs) := by
      have h1 := addictionProb_sub_le hp hq hs ha0 hst hA0 hCs_mem.1 hCs_mem.2
      have h2 : addictionProbIntervalLipschitz p q Cs s a st *
          (staticSusceptibleContact q - Cs) ≤ Lp * (staticSusceptibleContact q - Cs) :=
        mul_le_mul_of_nonneg_right hLip_le (sub_nonneg.mpr hCs_mem.2)
      exact h1.trans h2
    have hsuff' : 2 * valueDiffUpperBound p q (k + 1) * Lp / flowUtilityStrongConcavity q ≤
        staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) := by
      simpa [hτ, Lp, st] using hsuff
    exact mixingFactor_ge_one_of_sufficient hp hq hs ha0 hst hsum (Nat.le_succ k) hCs_mem
      hCs_max hLp_nonneg hpa_sub hast hsuff'

/-- Strict branch amplification: when `b^a < b^s`, the same global Lipschitz condition yields
`adaptiveBranchModifier p q a > 1` for every `a ∈ (0, ā)`. -/
theorem one_lt_adaptiveBranchModifier_of_sufficient {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) (hba : q.ba < q.bs)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxAddictedPrevalence p))
    (hsuff : 2 * valueDiffUpperBound p q q.τ *
      addictionProbLipschitzBound p q a (reformedBranch p a) /
      flowUtilityStrongConcavity q ≤
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + reformedBranch p a)) :
    1 < adaptiveBranchModifier p q a := by
  set s := susceptibleBranch p a
  set st := reformedBranch p a
  have hs : 0 ≤ s := (susceptibleBranch_nonneg_iff hp ha.1.le).mpr ha.2.le
  have ha0 : 0 ≤ a := ha.1.le
  have hst : 0 ≤ st := reformedBranch_nonneg hp ha.1.le
  have hsum : s + a + st = 1 := by
    dsimp [s, st]
    rw [susceptibleBranch_def]
    ring
  have hast : 0 < a + st := add_pos_of_pos_of_nonneg ha.1 hst
  rw [adaptiveBranchModifier_def, adaptiveBranchContact_def]
  cases hτ : q.τ with
  | zero =>
    rw [optimalContact_zero]
    exact (one_lt_mixingFactor_iff hq hs ha0 hst hsum hast
      (staticSusceptibleContact_pos hq).le).mpr
      (criticalSusceptibleContact_lt_static hq hba ha.1 hst)
  | succ k =>
    set Cs := optimalContact p q s a st (k + 1)
    have hCs_mem := optimalContact_mem_Icc p hq hs ha0 hst hsum (k + 1)
    have hCs_max := isMaxOn_optimalContact p hq hs ha0 hst hsum k
    have hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q := by
      have h1 : 0 < a * staticAddictedContact q := mul_pos ha.1 (staticAddictedContact_pos hq)
      have h2 : 0 ≤ st * staticReformedContact q := by
        rw [staticReformedContact_eq hq]
        exact mul_nonneg hst (staticSusceptibleContact_pos hq).le
      linarith
    set Lp := addictionProbLipschitzBound p q a st
    have hLip_le : addictionProbIntervalLipschitz p q Cs s a st ≤ Lp :=
      addictionProbIntervalLipschitz_le_bound hp hq hCs_mem.1 hs ha0 hst hA0
    have hsuff' : 2 * valueDiffUpperBound p q (k + 1) * Lp / flowUtilityStrongConcavity q ≤
        staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) := by
      simpa [hτ, Lp, st] using hsuff
    exact mixingFactor_gt_one_of_sufficient hp hq hba hs ha.1 hst hsum (Nat.le_succ k) hCs_mem
      hCs_max hLip_le hsuff'

end Papers.arxiv_2607_00421

end

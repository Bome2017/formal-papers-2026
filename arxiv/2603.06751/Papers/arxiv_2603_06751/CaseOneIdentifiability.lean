module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby E. Nixson, Helen M. Byrne, Joe M.
   Pitt-Francis, Philip K. Maini, "Parameter Identifiability Under Limited Experimental Data in
   Age-Structured Models of the Cell Cycle", arXiv:2603.06751 (v1),
   https://arxiv.org/abs/2603.06751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06751.DelayedGamma

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Case 1 Identifiability Optimization and Delay Upper Bounds

Formalizes the Case 1 identifiability analysis from Supplementary Information Section A.1.1
(only balanced exponential growth proportions available) and the analytical delay upper bounds
`T₁*, T₂*, T₃*` of Section 4.3.2, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `groupingValue`, `delayOfGrouping`, `meanOfGrouping`, `varOfGrouping`, `caseOneFeasible`,
  `delayUpperBound`: identifiable grouping map `(β / (β + L)) ^ α * exp (-L * T)`, solved delay,
  mean `m(α, β)`, variance `α / β ^ 2`, Case 1 open feasible set, and analytical delay bound.
* `groupingValue_eq_iff_delay`, `meanOfGrouping_eq`, `mem_caseOneFeasible_iff`,
  `caseOneFeasible_nonempty`: algebraic equivalence and feasibility characterization.
* `hasDerivAt_meanOfGrouping_alpha`, `strictMono_meanOfGrouping_alpha`,
  `hasDerivAt_meanOfGrouping_beta`, `strictAntiOn_meanOfGrouping_beta`: partial derivatives and
  strict monotonicity in `α` and `β`.
* `meanOfGrouping_bounds`, `sInf_meanOfGrouping_eq`, `sSup_meanOfGrouping_eq`,
  `varOfGrouping_bounds`, `sInf_varOfGrouping_eq`, `sSup_varOfGrouping_eq`: sharp open-domain
  bounds and exact infima/suprema of the mean and variance across `caseOneFeasible L η`.
* `delay_lt_delayUpperBound`, `sSup_delay_eq_delayUpperBound`, `phaseOneDelayUpperBound`,
  `phaseTwoDelayUpperBound`, `phaseThreeDelayUpperBound`, `phaseTwoDelayUpperBound_reduced`:
  analytical delay upper bounds for all three cell cycle phases and the merged 2-phase limit.
* `growthRateOfDoublingTime`, `exp_mul_eq_two_iff_growthRate`, `meanRelDiff`,
  `meanRelDiff_eq_sSup_sub_sInf_div`, `strictMonoOn_meanRelDiff`: population doubling rate and
  strict monotonicity of the normalized Case 1 mean range (Figure 3).

## Source correspondence

* `si.tex` (`arXiv:2603.06751v1`):
  - Section A.1.1, eqs. `\eqref{eta_1_SI}`–`\eqref{eta_3_SI}`, `\eqref{T1_def}`–`\eqref{beta_UB}`,
    and lines 44–52 (partial derivatives, monotonicity, and infimum/supremum values).
* `article_text.tex` (`arXiv:2603.06751v1`):
  - Section 4.1, eq. `\eqref{mean_and_var}` and lines 347–364.
  - Section 4.3.2, eqs. `\eqref{T1_ub}`–`\eqref{T2_T3_ub}` and reduced model limit (line 526).

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2603_06751

/-! ### Identifiable parameter groupings and feasible parameter space -/

/-- Identifiable parameter grouping `(β / (β + L)) ^ α * exp (-L * T)` arising in BEG
phase-proportion equations (unifying `η₁, η₂, η₃`). -/
def groupingValue (L α β T : ℝ) : ℝ :=
  (β / (β + L)) ^ α * Real.exp (-L * T)

/-- Definitional unfolding of `groupingValue`. -/
theorem groupingValue_def (L α β T : ℝ) :
    groupingValue L α β T = (β / (β + L)) ^ α * Real.exp (-L * T) := by
  unfold groupingValue; rfl

/-- Connection between `groupingValue` and the Laplace/MGF functional of
`delayedGammaMeasure α β T`. -/
theorem groupingValue_eq_mgf_delayedGammaMeasure {α β T L : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hL : -β < L) :
    groupingValue L α β T = mgf id (delayedGammaMeasure α β T) (-L) := by
  rw [groupingValue_def, mgf_delayedGammaMeasure_neg hα hβ hL, mul_comm]

/-- Minimum phase length `T` solved from `groupingValue L α β T = η`. -/
def delayOfGrouping (L η α β : ℝ) : ℝ :=
  (α * Real.log (β / (β + L)) - Real.log η) / L

/-- Definitional unfolding of `delayOfGrouping`. -/
theorem delayOfGrouping_def (L η α β : ℝ) :
    delayOfGrouping L η α β = (α * Real.log (β / (β + L)) - Real.log η) / L := by
  unfold delayOfGrouping; rfl

/-- Mean phase length `m(α, β) = α * (1 / β + log (β / (β + L)) / L) - log η / L`
along the constant-grouping constraint `groupingValue L α β T = η`. -/
def meanOfGrouping (L η α β : ℝ) : ℝ :=
  α * (1 / β + Real.log (β / (β + L)) / L) - Real.log η / L

/-- Definitional unfolding of `meanOfGrouping`. -/
theorem meanOfGrouping_def (L η α β : ℝ) :
    meanOfGrouping L η α β = α * (1 / β + Real.log (β / (β + L)) / L) - Real.log η / L := by
  unfold meanOfGrouping; rfl

/-- Variance `α / β ^ 2` of the delayed gamma phase length distribution. -/
def varOfGrouping (α β : ℝ) : ℝ :=
  α / β ^ 2

/-- Definitional unfolding of `varOfGrouping`. -/
theorem varOfGrouping_def (α β : ℝ) :
    varOfGrouping α β = α / β ^ 2 := by
  unfold varOfGrouping; rfl

/-- Open Case 1 feasible parameter region `{ (α, β) | 1 < α ∧ 0 < β ∧ 0 < T(α, β) }`. -/
def caseOneFeasible (L η : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 < p.1 ∧ 0 < p.2 ∧ 0 < delayOfGrouping L η p.1 p.2}

/-- Definitional unfolding of `caseOneFeasible`. -/
theorem caseOneFeasible_def (L η : ℝ) :
    caseOneFeasible L η = {p | 1 < p.1 ∧ 0 < p.2 ∧ 0 < delayOfGrouping L η p.1 p.2} := by
  unfold caseOneFeasible; rfl

/-- Membership characterization of `caseOneFeasible`. -/
@[simp]
theorem mem_caseOneFeasible (L η : ℝ) (p : ℝ × ℝ) :
    p ∈ caseOneFeasible L η ↔ 1 < p.1 ∧ 0 < p.2 ∧ 0 < delayOfGrouping L η p.1 p.2 := by
  unfold caseOneFeasible; rfl

/-- Analytical upper bound `-log η / L` on the delay parameter `T`. -/
def delayUpperBound (L η : ℝ) : ℝ :=
  -(Real.log η) / L

/-- Definitional unfolding of `delayUpperBound`. -/
theorem delayUpperBound_def (L η : ℝ) :
    delayUpperBound L η = -(Real.log η) / L := by
  unfold delayUpperBound; rfl

/-- Equivalence between `groupingValue L α β T = η` and `T = delayOfGrouping L η α β`
for `0 < L`, `0 < η`, and `0 < β`. -/
theorem groupingValue_eq_iff_delay {L η α β T : ℝ} (hL : 0 < L) (hη : 0 < η) (hβ : 0 < β) :
    groupingValue L α β T = η ↔ T = delayOfGrouping L η α β := by
  have hq : 0 < β / (β + L) := div_pos hβ (add_pos hβ hL)
  have hval : 0 < groupingValue L α β T := by
    rw [groupingValue_def]
    exact mul_pos (Real.rpow_pos_of_pos hq α) (Real.exp_pos _)
  rw [← Real.log_injOn_pos.eq_iff hval hη, groupingValue_def,
    Real.log_mul (Real.rpow_pos_of_pos hq α).ne' (Real.exp_pos _).ne',
    Real.log_rpow hq, Real.log_exp, delayOfGrouping_def]
  constructor <;> intro h
  · field_simp [hL.ne']
    linarith
  · rw [h]
    field_simp [hL.ne']
    ring

/-- Mean formula `α / β + T = meanOfGrouping L η α β` when `T = delayOfGrouping L η α β`. -/
theorem meanOfGrouping_eq {L η α β T : ℝ} (hT : T = delayOfGrouping L η α β) :
    α / β + T = meanOfGrouping L η α β := by
  rw [hT, delayOfGrouping_def, meanOfGrouping_def]
  ring

/-- Along `T = delayOfGrouping L η α β`, the mean of `delayedGammaMeasure α β T` equals
`meanOfGrouping L η α β`. -/
theorem integral_id_delayedGammaMeasure_eq_meanOfGrouping {L η α β T : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hT : T = delayOfGrouping L η α β) :
    ∫ x, x ∂delayedGammaMeasure α β T = meanOfGrouping L η α β := by
  rw [integral_id_delayedGammaMeasure hα hβ T, meanOfGrouping_eq hT]

/-- The variance of `delayedGammaMeasure α β T` equals `varOfGrouping α β`. -/
theorem variance_id_delayedGammaMeasure_eq_varOfGrouping {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (T : ℝ) :
    Var[id; delayedGammaMeasure α β T] = varOfGrouping α β := by
  rw [variance_id_delayedGammaMeasure hα hβ T, varOfGrouping_def]

private lemma log_div_add_eq_neg_log_one_add {L β : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    Real.log (β / (β + L)) = -Real.log (1 + L / β) := by
  rw [show β / (β + L) = (1 + L / β)⁻¹ by field_simp [hβ.ne', (add_pos hβ hL).ne'], Real.log_inv]

private lemma log_div_add_neg {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    Real.log (β / (β + L)) < 0 := by
  rw [Real.log_neg_iff (div_pos hβ (add_pos hβ hL)), div_lt_one (add_pos hβ hL)]
  linarith

private lemma log_one_add_lt {u : ℝ} (hu : 0 < u) : Real.log (1 + u) < u := by
  have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + u) (by linarith : 1 + u ≠ 1)
  linarith

private lemma exp_neg_log_sub_one_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    0 < Real.exp (-Real.log η) - 1 := by
  linarith [Real.one_lt_exp_iff.2 (neg_pos.2 ((Real.log_neg_iff hη0).2 hη1))]

/-- Exact inequality description of `caseOneFeasible L η` for `0 < L` and `0 < η < 1`. -/
theorem mem_caseOneFeasible_iff {L η α β : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1) :
    (α, β) ∈ caseOneFeasible L η ↔
      L / (Real.exp (-Real.log η) - 1) < β ∧ 1 < α ∧
        α < Real.log η / Real.log (β / (β + L)) := by
  have hU_pos := exp_neg_log_sub_one_pos hη0 hη1
  rw [mem_caseOneFeasible]
  dsimp only
  constructor
  · rintro ⟨hα, hβ, hT⟩
    have hlogq := log_div_add_neg hL hβ
    rw [delayOfGrouping_def, div_pos_iff_of_pos_right hL, sub_pos] at hT
    have hα_ub : α < Real.log η / Real.log (β / (β + L)) := (lt_div_iff_of_neg hlogq).2 hT
    have hlog_lt : Real.log η < Real.log (β / (β + L)) := by
      simpa only [one_mul] using (lt_div_iff_of_neg hlogq).1 (hα.trans hα_ub)
    rw [log_div_add_eq_neg_log_one_add hβ hL] at hlog_lt
    have h1u : 1 + L / β < Real.exp (-Real.log η) := by
      rw [← Real.exp_log (by positivity : 0 < 1 + L / β)]
      exact Real.exp_lt_exp.2 (by linarith)
    exact ⟨(div_lt_comm₀ hβ hU_pos).1 (by linarith), hα, hα_ub⟩
  · rintro ⟨hβ_lb, hα, hα_ub⟩
    have hβ : 0 < β := lt_trans (div_pos hL hU_pos) hβ_lb
    refine ⟨hα, hβ, ?_⟩
    rw [delayOfGrouping_def, div_pos_iff_of_pos_right hL, sub_pos]
    exact (lt_div_iff_of_neg (log_div_add_neg hL hβ)).1 hα_ub

private lemma two_mem_caseOneFeasible_of_gt {L η β : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hβ_gt : 2 * L / (-Real.log η) < β) :
    (2, β) ∈ caseOneFeasible L η := by
  have hneg : 0 < -Real.log η := neg_pos.2 ((Real.log_neg_iff hη0).2 hη1)
  have hβ : 0 < β := lt_trans (div_pos (mul_pos zero_lt_two hL) hneg) hβ_gt
  have hLu : L / β < (-Real.log η) / 2 := by
    rw [div_lt_iff₀ hβ]
    linarith [(div_lt_iff₀ hneg).1 hβ_gt]
  have hlog_lt := log_one_add_lt (div_pos hL hβ)
  rw [mem_caseOneFeasible]
  refine ⟨by norm_num, hβ, ?_⟩
  rw [delayOfGrouping_def, log_div_add_eq_neg_log_one_add hβ hL, div_pos_iff_of_pos_right hL]
  linarith

/-- For `0 < L` and `0 < η < 1`, the Case 1 feasible parameter region is nonempty. -/
theorem caseOneFeasible_nonempty {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1) :
    (caseOneFeasible L η).Nonempty :=
  ⟨(2, 2 * L / (-Real.log η) + 1), two_mem_caseOneFeasible_of_gt hL hη0 hη1 (by linarith)⟩

/-! ### Partial derivatives, monotonicity, and Case 1 extrema -/

/-- Partial derivative of `meanOfGrouping L η · β` with respect to the shape parameter `α`. -/
theorem hasDerivAt_meanOfGrouping_alpha (L η α β : ℝ) :
    HasDerivAt (fun x ↦ meanOfGrouping L η x β) (1 / β + Real.log (β / (β + L)) / L) α := by
  have hfun : (fun x ↦ meanOfGrouping L η x β) =
      fun x ↦ x * (1 / β + Real.log (β / (β + L)) / L) - Real.log η / L := by
    ext x; exact meanOfGrouping_def L η x β
  rw [hfun]
  simpa only [one_mul] using ((hasDerivAt_id' α).mul_const _).sub_const _

/-- For `0 < L` and `0 < β`, the `α`-derivative `1 / β + log (β / (β + L)) / L` is positive. -/
theorem meanOfGrouping_alphaSlope_pos {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    0 < 1 / β + Real.log (β / (β + L)) / L := by
  rw [log_div_add_eq_neg_log_one_add hβ hL,
    show 1 / β + (-Real.log (1 + L / β)) / L = (L / β - Real.log (1 + L / β)) / L by
      field_simp [hL.ne', hβ.ne']; ring]
  exact div_pos (sub_pos.2 (log_one_add_lt (div_pos hL hβ))) hL

/-- `meanOfGrouping L η · β` is strictly increasing in `α` for `0 < L` and `0 < β`. -/
theorem strictMono_meanOfGrouping_alpha {L η β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    StrictMono (fun α ↦ meanOfGrouping L η α β) := fun _ _ hab ↦ by
  simp only [meanOfGrouping_def]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_right hab (meanOfGrouping_alphaSlope_pos hL hβ)) _

/-- Partial derivative of `meanOfGrouping L η α ·` with respect to the rate parameter `β`. -/
theorem hasDerivAt_meanOfGrouping_beta {L η α β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    HasDerivAt (meanOfGrouping L η α) (-(α * L / (β ^ 2 * (β + L)))) β := by
  have hsum : 0 < β + L := add_pos hβ hL
  have hev : meanOfGrouping L η α =ᶠ[𝓝 β]
      fun x ↦ α * (x⁻¹ + (Real.log x - Real.log (x + L)) / L) - Real.log η / L := by
    filter_upwards [Ioi_mem_nhds hβ] with x hx
    rw [meanOfGrouping_def, one_div, Real.log_div hx.ne' (add_pos hx hL).ne']
  have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (x + L)) (1 / (β + L)) β := by
    simpa only [one_div] using ((hasDerivAt_id' β).add_const L).log hsum.ne'
  have hd := ((((hasDerivAt_inv hβ.ne').add
    (((Real.hasDerivAt_log hβ.ne').sub hd3).div_const L)).const_mul α).sub_const
      (Real.log η / L)).congr_of_eventuallyEq hev
  convert hd using 1
  field_simp [hβ.ne', hL.ne', hsum.ne']
  ring

/-- `meanOfGrouping L η α` is strictly decreasing on `(0, ∞)` for `0 < L` and `0 < α`. -/
theorem strictAntiOn_meanOfGrouping_beta {L η α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    StrictAntiOn (meanOfGrouping L η α) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun β hβ ↦ (hasDerivAt_meanOfGrouping_beta (η := η) hL hβ).continuousAt.continuousWithinAt)
    fun β hβ ↦ ?_
  rw [interior_Ioi] at hβ
  rw [(hasDerivAt_meanOfGrouping_beta (η := η) (α := α) hL hβ).deriv]
  have hpos : 0 < α * L / (β ^ 2 * (β + L)) :=
    div_pos (mul_pos hα hL) (mul_pos (sq_pos_of_pos hβ) (add_pos hβ hL))
  linarith

private lemma strictMonoOn_div_log_one_add :
    StrictMonoOn (fun u : ℝ ↦ u / Real.log (1 + u)) (Ioi 0) := by
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x / Real.log (1 + x))
      ((1 * Real.log (1 + u) - u * (1 / (1 + u))) / (Real.log (1 + u)) ^ 2) u := fun u hu ↦ by
    have hu0 : 0 < u := hu
    have h1u : 0 < 1 + u := by linarith
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa only [one_div] using ((hasDerivAt_id' u).const_add 1).log h1u.ne'
    exact (hasDerivAt_id' u).div hd_log (Real.log_pos (by linarith)).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  rw [(hd u hu).deriv]
  have hu0 : 0 < u := hu
  have h1u : 0 < 1 + u := by linarith
  have hinv_lt : Real.log (1 + u)⁻¹ < (1 + u)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.2 h1u) (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))
  rw [Real.log_inv] at hinv_lt
  have hsub : u * (1 / (1 + u)) = 1 - (1 + u)⁻¹ := by field_simp [h1u.ne']; ring
  exact div_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith)))

private lemma div_log_one_add_lt {L η β : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hβ_lb : L / (Real.exp (-Real.log η) - 1) < β) :
    (L / β) / Real.log (1 + L / β) < (Real.exp (-Real.log η) - 1) / (-Real.log η) := by
  have hU_pos := exp_neg_log_sub_one_pos hη0 hη1
  have hβ : 0 < β := lt_trans (div_pos hL hU_pos) hβ_lb
  have hmono := strictMonoOn_div_log_one_add (div_pos hL hβ) hU_pos
    ((div_lt_comm₀ hβ hU_pos).2 hβ_lb)
  simpa only [add_sub_cancel, Real.log_exp] using hmono

/-- Sharp open-domain bounds for `meanOfGrouping L η α β` on `caseOneFeasible L η`. -/
theorem meanOfGrouping_bounds {L η α β : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hp : (α, β) ∈ caseOneFeasible L η) :
    -(Real.log η) / L < meanOfGrouping L η α β ∧
      meanOfGrouping L η α β < (Real.exp (-Real.log η) - 1) / L := by
  rcases (mem_caseOneFeasible_iff hL hη0 hη1).1 hp with ⟨hβ_lb, hα, hα_ub⟩
  have hlogη : Real.log η < 0 := (Real.log_neg_iff hη0).2 hη1
  have hβ : 0 < β := lt_trans (div_pos hL (exp_neg_log_sub_one_pos hη0 hη1)) hβ_lb
  have hslope := meanOfGrouping_alphaSlope_pos hL hβ
  constructor
  · rw [meanOfGrouping_def, neg_div]
    linarith [mul_pos (zero_lt_one.trans hα) hslope]
  · have h1 : meanOfGrouping L η α β <
        (Real.log η / Real.log (β / (β + L))) * (1 / β + Real.log (β / (β + L)) / L) -
          Real.log η / L := by
      rw [meanOfGrouping_def]
      exact sub_lt_sub_right (mul_lt_mul_of_pos_right hα_ub hslope) _
    have h2 : (Real.log η / Real.log (β / (β + L))) * (1 / β + Real.log (β / (β + L)) / L) -
          Real.log η / L =
        ((-Real.log η) / L) * ((L / β) / Real.log (1 + L / β)) := by
      rw [log_div_add_eq_neg_log_one_add hβ hL]
      set l := Real.log (1 + L / β)
      have hl : l ≠ 0 := (Real.log_pos (by linarith [div_pos hL hβ])).ne'
      field_simp [hl, hL.ne', hβ.ne']
      ring
    have hmul := mul_lt_mul_of_pos_left (div_log_one_add_lt hL hη0 hη1 hβ_lb)
      (div_pos (neg_pos.2 hlogη) hL)
    have h3 : ((-Real.log η) / L) * ((Real.exp (-Real.log η) - 1) / (-Real.log η)) =
        (Real.exp (-Real.log η) - 1) / L := by
      field_simp [hL.ne', hlogη.ne]
    linarith

private lemma exists_caseOneFeasible_of_continuousAt_boundary {L η w : ℝ} (hL : 0 < L)
    (hη0 : 0 < η) (hη1 : η < 1) {f : ℝ → ℝ}
    (hf : ContinuousAt f (L / (Real.exp (-Real.log η) - 1)))
    (hw : w < f (L / (Real.exp (-Real.log η) - 1))) :
    ∃ α β, (α, β) ∈ caseOneFeasible L η ∧ w < f β := by
  let U : ℝ := Real.exp (-Real.log η) - 1
  let β₀ : ℝ := L / U
  have hU_pos : 0 < U := exp_neg_log_sub_one_pos hη0 hη1
  have hβ₀_pos : 0 < β₀ := div_pos hL hU_pos
  have : (𝓝[>] β₀).NeBot := nhdsGT_neBot_of_exists_gt ⟨β₀ + 1, by linarith⟩
  have hev : ∀ᶠ β in 𝓝[>] β₀, w < f β ∧ β₀ < β :=
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds hw)).and
      self_mem_nhdsWithin
  rcases hev.exists with ⟨β, hwf, hβ_gt⟩
  have hβ : 0 < β := hβ₀_pos.trans hβ_gt
  have h1u : 1 + L / β < Real.exp (-Real.log η) := by
    have := (div_lt_comm₀ hU_pos hβ).1 hβ_gt
    dsimp [U] at this; linarith
  have hlog1u : Real.log (1 + L / β) < -Real.log η := by
    rw [← Real.log_exp (-Real.log η)]
    exact Real.log_lt_log (by positivity) h1u
  have h1_lt : 1 < Real.log η / Real.log (β / (β + L)) := by
    rw [lt_div_iff_of_neg (log_div_add_neg hL hβ), one_mul, log_div_add_eq_neg_log_one_add hβ hL]
    linarith
  let α : ℝ := (1 + Real.log η / Real.log (β / (β + L))) / 2
  exact ⟨α, β, (mem_caseOneFeasible_iff hL hη0 hη1).2
    ⟨hβ_gt, by dsimp [α]; linarith, by dsimp [α]; linarith⟩, hwf⟩

/-- Infimum of `meanOfGrouping` over `caseOneFeasible L η` equals `-log η / L`. -/
theorem sInf_meanOfGrouping_eq {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1) :
    sInf ((fun p : ℝ × ℝ ↦ meanOfGrouping L η p.1 p.2) '' caseOneFeasible L η) =
      -(Real.log η) / L := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ((caseOneFeasible_nonempty hL hη0 hη1).image _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (meanOfGrouping_bounds hL hη0 hη1 hp).1.le) ?_
  intro w hw
  let ε : ℝ := w - -(Real.log η) / L
  have hε : 0 < ε := sub_pos.2 hw
  let β : ℝ := max (2 / ε + 1) (2 * L / (-Real.log η) + 1)
  have hβ1 : 2 / ε < β := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hβ2 : 2 * L / (-Real.log η) < β := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hβ : 0 < β := lt_trans (by positivity) hβ1
  have hp := two_mem_caseOneFeasible_of_gt hL hη0 hη1 hβ2
  have h2β : 2 / β < ε := (div_lt_iff₀ hβ).2 (by have := (div_lt_iff₀ hε).1 hβ1; linarith)
  have hm : meanOfGrouping L η 2 β < w := by
    rw [meanOfGrouping_def]
    have h1 : 1 / β + Real.log (β / (β + L)) / L < 1 / β := by
      linarith [div_neg_of_neg_of_pos (log_div_add_neg hL hβ) hL]
    have : 2 * (1 / β) = 2 / β := by ring
    have hε_eq : ε = w + Real.log η / L := by dsimp [ε]; ring
    linarith
  exact ⟨meanOfGrouping L η 2 β, ⟨(2, β), hp, rfl⟩, hm⟩

/-- Supremum of `meanOfGrouping` over `caseOneFeasible L η` equals `(exp (-log η) - 1) / L`. -/
theorem sSup_meanOfGrouping_eq {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1) :
    sSup ((fun p : ℝ × ℝ ↦ meanOfGrouping L η p.1 p.2) '' caseOneFeasible L η) =
      (Real.exp (-Real.log η) - 1) / L := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ((caseOneFeasible_nonempty hL hη0 hη1).image _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (meanOfGrouping_bounds hL hη0 hη1 hp).2.le) ?_
  intro w hw
  let U : ℝ := Real.exp (-Real.log η) - 1
  let β₀ : ℝ := L / U
  have hU_pos : 0 < U := exp_neg_log_sub_one_pos hη0 hη1
  have hβ₀_pos : 0 < β₀ := div_pos hL hU_pos
  have hval : meanOfGrouping L η 1 β₀ = U / L := by
    rw [meanOfGrouping_def, one_mul, log_div_add_eq_neg_log_one_add hβ₀_pos hL,
      show 1 + L / β₀ = Real.exp (-Real.log η) by
        dsimp [β₀, U]; field_simp [hL.ne', hU_pos.ne']; ring, Real.log_exp]
    dsimp [β₀]; field_simp [hL.ne', hU_pos.ne']; ring
  rcases exists_caseOneFeasible_of_continuousAt_boundary hL hη0 hη1
    (hasDerivAt_meanOfGrouping_beta (η := η) (α := 1) hL hβ₀_pos).continuousAt
    (by dsimp [β₀, U] at hval; rwa [hval]) with ⟨α, β, hp, hwf⟩
  have hp' := (mem_caseOneFeasible L η (α, β)).1 hp
  exact ⟨meanOfGrouping L η α β, ⟨(α, β), hp, rfl⟩,
    hwf.trans (strictMono_meanOfGrouping_alpha hL hp'.2.1 hp'.1)⟩

/-- Sharp open-domain bounds for `varOfGrouping α β` on `caseOneFeasible L η`. -/
theorem varOfGrouping_bounds {L η α β : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hp : (α, β) ∈ caseOneFeasible L η) :
    0 < varOfGrouping α β ∧
      varOfGrouping α β < ((Real.exp (-Real.log η) - 1) / L) ^ 2 := by
  rcases (mem_caseOneFeasible_iff hL hη0 hη1).1 hp with ⟨hβ_lb, hα, hα_ub⟩
  have hlogη : Real.log η < 0 := (Real.log_neg_iff hη0).2 hη1
  have hU_pos : 0 < Real.exp (-Real.log η) - 1 := exp_neg_log_sub_one_pos hη0 hη1
  have hβ : 0 < β := lt_trans (div_pos hL hU_pos) hβ_lb
  constructor
  · rw [varOfGrouping_def]
    exact div_pos (zero_lt_one.trans hα) (sq_pos_of_pos hβ)
  · let U : ℝ := Real.exp (-Real.log η) - 1
    have hlog1u : 0 < Real.log (1 + L / β) := Real.log_pos (by linarith [div_pos hL hβ])
    have h1 : varOfGrouping α β < (Real.log η / Real.log (β / (β + L))) / β ^ 2 := by
      rw [varOfGrouping_def]
      exact div_lt_div_of_pos_right hα_ub (sq_pos_of_pos hβ)
    have h2 : (Real.log η / Real.log (β / (β + L))) / β ^ 2 =
        ((-Real.log η) / L ^ 2) * ((L / β) * ((L / β) / Real.log (1 + L / β))) := by
      rw [log_div_add_eq_neg_log_one_add hβ hL]
      field_simp [hlog1u.ne', hL.ne', hβ.ne']
    have hprod := mul_lt_mul'' ((div_lt_comm₀ hβ hU_pos).2 hβ_lb)
      (div_log_one_add_lt hL hη0 hη1 hβ_lb)
      (div_pos hL hβ).le (div_pos (div_pos hL hβ) hlog1u).le
    have hmul := mul_lt_mul_of_pos_left hprod (div_pos (neg_pos.2 hlogη) (sq_pos_of_pos hL))
    have h3 : ((-Real.log η) / L ^ 2) * (U * (U / (-Real.log η))) = (U / L) ^ 2 := by
      field_simp [hL.ne', hlogη.ne]
    linarith

/-- Infimum of `varOfGrouping` over `caseOneFeasible L η` equals `0`. -/
theorem sInf_varOfGrouping_eq {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1) :
    sInf ((fun p : ℝ × ℝ ↦ varOfGrouping p.1 p.2) '' caseOneFeasible L η) = 0 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ((caseOneFeasible_nonempty hL hη0 hη1).image _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (varOfGrouping_bounds hL hη0 hη1 hp).1.le) ?_
  intro w hw
  let β : ℝ := max (Real.sqrt (2 / w) + 1) (2 * L / (-Real.log η) + 1)
  have hβ1 : Real.sqrt (2 / w) < β := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hβ2 : 2 * L / (-Real.log η) < β := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hβ : 0 < β := lt_of_le_of_lt (Real.sqrt_nonneg _) hβ1
  have hp := two_mem_caseOneFeasible_of_gt hL hη0 hη1 hβ2
  have hsq : 2 / w < β ^ 2 := by
    have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / w)]) hβ1
    rwa [Real.sq_sqrt (div_pos zero_lt_two hw).le] at h1
  have hvar : varOfGrouping 2 β < w := by
    rw [varOfGrouping_def, div_lt_iff₀ (sq_pos_of_pos hβ)]
    linarith [(div_lt_iff₀ hw).1 hsq]
  exact ⟨varOfGrouping 2 β, ⟨(2, β), hp, rfl⟩, hvar⟩

/-- Supremum of `varOfGrouping` over `caseOneFeasible L η` equals
`((exp (-log η) - 1) / L) ^ 2`. -/
theorem sSup_varOfGrouping_eq {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1) :
    sSup ((fun p : ℝ × ℝ ↦ varOfGrouping p.1 p.2) '' caseOneFeasible L η) =
      ((Real.exp (-Real.log η) - 1) / L) ^ 2 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ((caseOneFeasible_nonempty hL hη0 hη1).image _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (varOfGrouping_bounds hL hη0 hη1 hp).2.le) ?_
  intro w hw
  let U : ℝ := Real.exp (-Real.log η) - 1
  let β₀ : ℝ := L / U
  have hU_pos : 0 < U := exp_neg_log_sub_one_pos hη0 hη1
  have hβ₀_pos : 0 < β₀ := div_pos hL hU_pos
  have hcont : ContinuousAt (fun x : ℝ ↦ 1 / x ^ 2) β₀ :=
    continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hβ₀_pos).ne'
  have hval : (1 : ℝ) / β₀ ^ 2 = (U / L) ^ 2 := by dsimp [β₀]; field_simp [hL.ne', hU_pos.ne']
  rcases exists_caseOneFeasible_of_continuousAt_boundary hL hη0 hη1 hcont
    (by dsimp [β₀, U] at hval; rwa [hval]) with ⟨α, β, hp, hwf⟩
  have hp' := (mem_caseOneFeasible L η (α, β)).1 hp
  have hlt : 1 / β ^ 2 < varOfGrouping α β := by
    rw [varOfGrouping_def]
    exact div_lt_div_of_pos_right hp'.1 (sq_pos_of_pos hp'.2.1)
  exact ⟨varOfGrouping α β, ⟨(α, β), hp, rfl⟩, hwf.trans hlt⟩

/-! ### Analytical delay upper bounds (Case 3) and reduced two-phase limit -/

/-- Analytical delay upper bound: if `0 < L`, `0 < α`, `0 < β`, `0 < η`, and
`groupingValue L α β T = η`, then `T < delayUpperBound L η`. -/
theorem delay_lt_delayUpperBound {L α β T η : ℝ} (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β)
    (hη0 : 0 < η) (hgrp : groupingValue L α β T = η) :
    T < delayUpperBound L η := by
  rw [(groupingValue_eq_iff_delay hL hη0 hβ).1 hgrp, delayOfGrouping_def, delayUpperBound_def]
  have hmul : α * Real.log (β / (β + L)) < 0 := mul_neg_of_pos_of_neg hα (log_div_add_neg hL hβ)
  exact div_lt_div_of_pos_right (by linarith) hL

/-- Supremum of achievable delays `T` with `1 < α`, `0 < β`, and `groupingValue L α β T = η`
equals `delayUpperBound L η`. -/
theorem sSup_delay_eq_delayUpperBound {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1) :
    sSup {T : ℝ | ∃ α β : ℝ, 1 < α ∧ 0 < β ∧ groupingValue L α β T = η} =
      delayUpperBound L η := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_
    (by rintro T ⟨α, β, hα, hβ, hgrp⟩
        exact (delay_lt_delayUpperBound hL (zero_lt_one.trans hα) hβ hη0 hgrp).le) ?_
  · rcases caseOneFeasible_nonempty hL hη0 hη1 with ⟨⟨α, β⟩, hp⟩
    rcases (mem_caseOneFeasible L η (α, β)).1 hp with ⟨hα, hβ, _⟩
    exact ⟨delayOfGrouping L η α β, α, β, hα, hβ, (groupingValue_eq_iff_delay hL hη0 hβ).2 rfl⟩
  · intro w hw
    let δ : ℝ := (delayUpperBound L η - w) * L
    have hδ : 0 < δ := mul_pos (sub_pos.2 hw) hL
    let β : ℝ := 2 * L / δ + 1
    have hβ : 0 < β := by positivity
    have hLu : L / β < δ / 2 := by
      rw [div_lt_iff₀ hβ]
      linarith [(div_lt_iff₀ hδ).1 (by dsimp [β]; linarith : 2 * L / δ < β)]
    have hlog1u := log_one_add_lt (div_pos hL hβ)
    let T : ℝ := delayOfGrouping L η 2 β
    have hT : w < T := by
      dsimp [T]
      rw [delayOfGrouping_def, log_div_add_eq_neg_log_one_add hβ hL,
        show w = (-δ - Real.log η) / L by
          dsimp [δ]; rw [delayUpperBound_def]; field_simp [hL.ne']; ring]
      exact div_lt_div_of_pos_right (by linarith) hL
    exact ⟨T, ⟨2, β, by norm_num, hβ, (groupingValue_eq_iff_delay hL hη0 hβ).2 rfl⟩, hT⟩

/-- Analytical upper bound `T₁*` for `G₁` phase minimum length (eq. (32)). -/
def phaseOneDelayUpperBound (lam fLam Gbar1 Qbar : ℝ) : ℝ :=
  -(1 / (lam + fLam)) * Real.log ((2 - Gbar1 - Qbar) / 2)

/-- Definitional unfolding of `phaseOneDelayUpperBound`. -/
theorem phaseOneDelayUpperBound_def (lam fLam Gbar1 Qbar : ℝ) :
    phaseOneDelayUpperBound lam fLam Gbar1 Qbar =
      -(1 / (lam + fLam)) * Real.log ((2 - Gbar1 - Qbar) / 2) := by
  unfold phaseOneDelayUpperBound; rfl

/-- Analytical upper bound `T₂*` for `S` phase minimum length (eq. (33)). -/
def phaseTwoDelayUpperBound (lam Gbar1 Sbar Qbar : ℝ) : ℝ :=
  -(1 / lam) * Real.log ((2 - Gbar1 - Qbar - Sbar) / (2 - Gbar1 - Qbar))

/-- Definitional unfolding of `phaseTwoDelayUpperBound`. -/
theorem phaseTwoDelayUpperBound_def (lam Gbar1 Sbar Qbar : ℝ) :
    phaseTwoDelayUpperBound lam Gbar1 Sbar Qbar =
      -(1 / lam) * Real.log ((2 - Gbar1 - Qbar - Sbar) / (2 - Gbar1 - Qbar)) := by
  unfold phaseTwoDelayUpperBound; rfl

/-- Analytical upper bound `T₃*` for `G₂` phase minimum length (eq. (33)). -/
def phaseThreeDelayUpperBound (lam Gbar2 : ℝ) : ℝ :=
  (1 / lam) * Real.log (1 + Gbar2)

/-- Definitional unfolding of `phaseThreeDelayUpperBound`. -/
theorem phaseThreeDelayUpperBound_def (lam Gbar2 : ℝ) :
    phaseThreeDelayUpperBound lam Gbar2 = (1 / lam) * Real.log (1 + Gbar2) := by
  unfold phaseThreeDelayUpperBound; rfl

/-- Equivalence between `phaseOneDelayUpperBound` and `delayUpperBound`. -/
theorem phaseOneDelayUpperBound_eq_delayUpperBound (lam fLam Gbar1 Qbar : ℝ) :
    phaseOneDelayUpperBound lam fLam Gbar1 Qbar =
      delayUpperBound (lam + fLam) (1 - (Qbar + Gbar1) / 2) := by
  rw [phaseOneDelayUpperBound_def, delayUpperBound_def]
  have heq : 1 - (Qbar + Gbar1) / 2 = (2 - Gbar1 - Qbar) / 2 := by ring
  rw [heq]
  ring

/-- Rewriting `phaseOneDelayUpperBound` using `f(λ) = (Q̄ / Ḡ₁) λ` (eq. (21)). -/
theorem phaseOneDelayUpperBound_eq_of_fLam {lam fLam Gbar1 Qbar : ℝ} (hG1 : Gbar1 ≠ 0)
    (hf : fLam = (Qbar / Gbar1) * lam) :
    phaseOneDelayUpperBound lam fLam Gbar1 Qbar =
      delayUpperBound (lam * (1 + Qbar / Gbar1)) (1 - (Qbar + Gbar1) / 2) := by
  rw [phaseOneDelayUpperBound_eq_delayUpperBound]
  have hL : lam + fLam = lam * (1 + Qbar / Gbar1) := by
    rw [hf]
    field_simp [hG1]
  rw [hL]

/-- Equivalence between `phaseTwoDelayUpperBound` and `delayUpperBound` under BEG normalization
`Ḡ₁ + S̄ + Ḡ₂ + Q̄ = 1`. -/
theorem phaseTwoDelayUpperBound_eq_delayUpperBound {lam Gbar1 Sbar Gbar2 Qbar : ℝ}
    (hsum : Gbar1 + Sbar + Gbar2 + Qbar = 1) :
    phaseTwoDelayUpperBound lam Gbar1 Sbar Qbar =
      delayUpperBound lam ((1 + Gbar2) / (2 - Qbar - Gbar1)) := by
  rw [phaseTwoDelayUpperBound_def, delayUpperBound_def]
  have hnum : 2 - Gbar1 - Qbar - Sbar = 1 + Gbar2 := by linarith
  have hden : 2 - Gbar1 - Qbar = 2 - Qbar - Gbar1 := by ring
  rw [hnum, hden]
  ring

/-- Equivalence between `phaseThreeDelayUpperBound` and `delayUpperBound`. -/
theorem phaseThreeDelayUpperBound_eq_delayUpperBound (lam Gbar2 : ℝ) :
    phaseThreeDelayUpperBound lam Gbar2 = delayUpperBound lam (1 / (1 + Gbar2)) := by
  rw [phaseThreeDelayUpperBound_def, delayUpperBound_def, one_div (1 + Gbar2), Real.log_inv]
  ring

/-- Upper bound `T₁ < T₁*` and positivity `0 < T₁*` for the `G₁` phase under the BEG grouping
identity. -/
theorem phaseOneDelay_lt_upperBound {lam fLam Gbar1 Qbar α₁ β₁ T₁ : ℝ}
    (hlam : 0 < lam) (hf : 0 ≤ fLam) (hα : 0 < α₁) (hβ : 0 < β₁)
    (hpos : 0 < Qbar + Gbar1) (hlt2 : Qbar + Gbar1 < 2)
    (hgrp : groupingValue (lam + fLam) α₁ β₁ T₁ = 1 - (Qbar + Gbar1) / 2) :
    T₁ < phaseOneDelayUpperBound lam fLam Gbar1 Qbar ∧
      0 < phaseOneDelayUpperBound lam fLam Gbar1 Qbar := by
  rw [phaseOneDelayUpperBound_eq_delayUpperBound]
  refine ⟨delay_lt_delayUpperBound (by linarith) hα hβ (by linarith) hgrp, ?_⟩
  rw [delayUpperBound_def]
  exact div_pos (neg_pos.2 (Real.log_neg (by linarith) (by linarith))) (by linarith)

/-- Upper bound `T₂ < T₂*` and positivity `0 < T₂*` for the `S` phase under the BEG grouping
identity and `Ḡ₁ + S̄ + Ḡ₂ + Q̄ = 1`. -/
theorem phaseTwoDelay_lt_upperBound {lam Gbar1 Sbar Gbar2 Qbar α₂ β₂ T₂ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α₂) (hβ : 0 < β₂) (hS : 0 < Sbar) (hG2 : -1 < Gbar2)
    (hsum : Gbar1 + Sbar + Gbar2 + Qbar = 1)
    (hgrp : groupingValue lam α₂ β₂ T₂ = (1 + Gbar2) / (2 - Qbar - Gbar1)) :
    T₂ < phaseTwoDelayUpperBound lam Gbar1 Sbar Qbar ∧
      0 < phaseTwoDelayUpperBound lam Gbar1 Sbar Qbar := by
  rw [phaseTwoDelayUpperBound_eq_delayUpperBound hsum]
  have h1G2 : 0 < 1 + Gbar2 := by linarith
  have hden : 0 < 2 - Qbar - Gbar1 := by linarith
  have hη0 : 0 < (1 + Gbar2) / (2 - Qbar - Gbar1) := div_pos h1G2 hden
  have hη1 : (1 + Gbar2) / (2 - Qbar - Gbar1) < 1 := (div_lt_one hden).2 (by linarith)
  refine ⟨delay_lt_delayUpperBound hlam hα hβ hη0 hgrp, ?_⟩
  rw [delayUpperBound_def]
  exact div_pos (neg_pos.2 (Real.log_neg hη0 hη1)) hlam

/-- Upper bound `T₃ < T₃*` and positivity `0 < T₃*` for the `G₂` phase under the BEG grouping
identity. -/
theorem phaseThreeDelay_lt_upperBound {lam Gbar2 α₃ β₃ T₃ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α₃) (hβ : 0 < β₃) (hG2 : 0 < Gbar2)
    (hgrp : groupingValue lam α₃ β₃ T₃ = 1 / (1 + Gbar2)) :
    T₃ < phaseThreeDelayUpperBound lam Gbar2 ∧
      0 < phaseThreeDelayUpperBound lam Gbar2 := by
  rw [phaseThreeDelayUpperBound_eq_delayUpperBound]
  have h1G2 : 0 < 1 + Gbar2 := by linarith
  have hη0 : 0 < (1 : ℝ) / (1 + Gbar2) := one_div_pos.2 h1G2
  have hη1 : (1 : ℝ) / (1 + Gbar2) < 1 := (div_lt_one h1G2).2 (by linarith)
  refine ⟨delay_lt_delayUpperBound hlam hα hβ hη0 hgrp, ?_⟩
  rw [delayUpperBound_def]
  exact div_pos (neg_pos.2 (Real.log_neg hη0 hη1)) hlam

/-- Reduced two-phase formula (`Ḡ₂ = 0`, `Ḡ₁ + S̄ + Q̄ = 1`):
`T₂* = (1 / λ) log (2 - Ḡ₁ - Q̄)`. -/
theorem phaseTwoDelayUpperBound_reduced {lam Gbar1 Sbar Qbar : ℝ}
    (hsum : Gbar1 + Sbar + Qbar = 1) :
    phaseTwoDelayUpperBound lam Gbar1 Sbar Qbar = (1 / lam) * Real.log (2 - Gbar1 - Qbar) := by
  rw [phaseTwoDelayUpperBound_def]
  have hnum : 2 - Gbar1 - Qbar - Sbar = 1 := by linarith
  rw [hnum, one_div (2 - Gbar1 - Qbar), Real.log_inv]
  ring

/-! ### Doubling time and relative mean range (Section 4.1, Figure 3) -/

/-- Exponential growth rate `λ = log 2 / T_D` associated with population doubling time `T_D`
(`article_text.tex` Section 4.1). -/
def growthRateOfDoublingTime (TD : ℝ) : ℝ :=
  Real.log 2 / TD

/-- Definitional unfolding of `growthRateOfDoublingTime`. -/
theorem growthRateOfDoublingTime_def (TD : ℝ) :
    growthRateOfDoublingTime TD = Real.log 2 / TD := by
  unfold growthRateOfDoublingTime; rfl

/-- Doubling relation: for `T_D ≠ 0`, `exp (λ * T_D) = 2 ↔ λ = growthRateOfDoublingTime T_D`. -/
theorem exp_mul_eq_two_iff_growthRate {lam TD : ℝ} (hTD : TD ≠ 0) :
    Real.exp (lam * TD) = 2 ↔ lam = growthRateOfDoublingTime TD := by
  rw [growthRateOfDoublingTime_def, ← Real.log_injOn_pos.eq_iff (Real.exp_pos _) zero_lt_two,
    Real.log_exp]
  constructor <;> intro h
  · field_simp [hTD]; linarith
  · rw [h]; field_simp [hTD]

/-- Relative range `(max mean - min mean) / min mean` of feasible Case 1 `G₁` phase lengths as
a function of `p = Ḡ₁ + Q̄ ∈ (0, 2)` (`article_text.tex` Figure 3). -/
def meanRelDiff (p : ℝ) : ℝ :=
  (1 / (1 - p / 2) - 1 + Real.log (1 - p / 2)) / (-Real.log (1 - p / 2))

/-- Definitional unfolding of `meanRelDiff`. -/
theorem meanRelDiff_def (p : ℝ) :
    meanRelDiff p = (1 / (1 - p / 2) - 1 + Real.log (1 - p / 2)) / (-Real.log (1 - p / 2)) := by
  unfold meanRelDiff; rfl

/-- For any `0 < L` and `0 < p < 2` with `η = 1 - p / 2`, the normalized Case 1 mean range
`(sSup mean - sInf mean) / sInf mean` equals `meanRelDiff p` (independent of `L`). -/
theorem meanRelDiff_eq_sSup_sub_sInf_div {L p : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp2 : p < 2) :
    let M := (fun q : ℝ × ℝ ↦ meanOfGrouping L (1 - p / 2) q.1 q.2) '' caseOneFeasible L (1 - p / 2)
    (sSup M - sInf M) / sInf M = meanRelDiff p := by
  intro M
  have hη0 : 0 < 1 - p / 2 := by linarith
  have hη1 : 1 - p / 2 < 1 := by linarith
  have hlog : Real.log (1 - p / 2) < 0 := Real.log_neg hη0 hη1
  dsimp only [M]
  rw [sSup_meanOfGrouping_eq hL hη0 hη1, sInf_meanOfGrouping_eq hL hη0 hη1,
    Real.exp_neg, Real.exp_log hη0, inv_eq_one_div, meanRelDiff_def]
  field_simp [hL.ne', hlog.ne]
  ring

private lemma strictMonoOn_exp_sub_one_sub_div :
    StrictMonoOn (fun u : ℝ ↦ (Real.exp u - 1 - u) / u) (Ioi 0) := by
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ (Real.exp x - 1 - x) / x)
      (((Real.exp u - 1) * u - (Real.exp u - 1 - u) * 1) / u ^ 2) u := fun u hu ↦
    (((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id' u)).div (hasDerivAt_id' u)
      (ne_of_gt hu)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  rw [(hderiv u hu).deriv]
  have hmul : (u - 1) * Real.exp u + 1 > 0 := by
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hlt := Real.add_one_lt_exp (neg_ne_zero.2 (ne_of_gt hu))
    have heq : 1 - u < (Real.exp u)⁻¹ := by simpa only [Real.exp_neg, neg_add_eq_sub] using hlt
    have h1 := mul_lt_mul_of_pos_right heq hexp_pos
    rw [inv_mul_cancel₀ hexp_pos.ne'] at h1
    linarith
  have hnum : (Real.exp u - 1) * u - (Real.exp u - 1 - u) * 1 = (u - 1) * Real.exp u + 1 := by
    ring
  rw [hnum]
  exact div_pos hmul (sq_pos_of_pos hu)

/-- `meanRelDiff` is strictly increasing on `(0, 2)` (and hence on feasible `(Ḡ₁ + Q̄) ∈ (0, 1)`),
confirming Figure 3 (`article_text.tex:380-387`): smaller `Ḡ₁ + Q̄` yields a tighter relative
range for the `G₁` mean phase length. -/
theorem strictMonoOn_meanRelDiff : StrictMonoOn meanRelDiff (Ioo 0 2) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have h10 : 0 < 1 - p₁ / 2 := by linarith [hp₁.2]
  have h11 : 1 - p₁ / 2 < 1 := by linarith [hp₁.1]
  have h20 : 0 < 1 - p₂ / 2 := by linarith [hp₂.2]
  have h21 : 1 - p₂ / 2 < 1 := by linarith [hp₂.1]
  let u₁ : ℝ := -Real.log (1 - p₁ / 2)
  let u₂ : ℝ := -Real.log (1 - p₂ / 2)
  have hu₁ : 0 < u₁ := neg_pos.2 (Real.log_neg h10 h11)
  have hu₂ : 0 < u₂ := neg_pos.2 (Real.log_neg h20 h21)
  have hu_lt : u₁ < u₂ := neg_lt_neg (Real.log_lt_log h20 (by linarith))
  have hrew : ∀ p : ℝ, 0 < 1 - p / 2 →
      meanRelDiff p = (Real.exp (-Real.log (1 - p / 2)) - 1 - (-Real.log (1 - p / 2))) /
        (-Real.log (1 - p / 2)) := fun p hp ↦ by
    rw [meanRelDiff_def, Real.exp_neg, Real.exp_log hp, inv_eq_one_div]
    ring
  rw [hrew p₁ h10, hrew p₂ h20]
  exact strictMonoOn_exp_sub_one_sub_div hu₁ hu₂ hu_lt

end Papers.arxiv_2603_06751

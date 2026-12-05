module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Wang, Leonardo Cianfanelli, Giacomo
   Como, Wenjun Mei, "A Minimal Dynamical Model for Incubation-Outbreak Transitions in Social
   Norm Diffusion", arXiv:2607.25586 (v1), https://arxiv.org/abs/2607.25586v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2607_25586.Asymptotics
public import Papers.arxiv_2607_25586.LevelSets
public import Papers.arxiv_2607_25586.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Incubation-Outbreak Social Norm Diffusion Model: Transient Dynamics and Incubation Duration

Formalization of the transient behavior and incubation-period analysis above the critical
threshold (`0 < γ < β`) for the normalized social norm diffusion model (`arXiv:2607.25586v1`),
proved under standard Lean axioms:

1. **Incubation duration divergence**: unique crossing times `incubationLowerTime` and
   `incubationUpperTime` through $\hat{x}_\varepsilon - \sqrt{\varepsilon}$ and
   $\hat{x}_\varepsilon + \sqrt{\varepsilon}$, the lower bound
   $t_\varepsilon^+ - t_\varepsilon^- \ge G_\varepsilon / \sqrt{\varepsilon}$, non-vacuity of the
   initial condition on $y = g_\varepsilon(x)$, and divergence to $+\infty$ as
   $\varepsilon \to 0^+$.
2. **Phase-space partition and positive invariance**: partition of the supercritical state space
   into `basinAs`, `regionAPlus`, `regionAMinus`, and `regionABar`, together with forward invariance
   of `regionAPlus` and `regionAMinus`.
3. **Monotonicity and unimodality of public advocacy**: strict increase of $y(t)$ in
   `regionAPlus`, monotone decrease in `regionAMinus ∪ basinAs` (strict away from
   $(1, 1 - \gamma/\beta)$ and $y_0 = 0$), U-shaped unimodality on `regionABar` when $x_0 < 1$
   (decreasing to a unique minimum at $(\hat{x}_\varepsilon, \hat{y}_\varepsilon)$ and strictly
   increasing thereafter), and boundary decay on $x_0 = 1$ when $\beta \ge 1$.
4. **Global forward ODE formulations**: transfer of the incubation-duration lower bound and
   advocacy monotonicity/unimodality results to arbitrary `ODE.IsGlobalForwardODESol` solutions.
   Concrete non-vacuity benchmark witnesses and counterexamples to the source discrepancies are
   provided in `Papers/arxiv_2607_25586/Transient/Witnesses.lean`.

## Source correspondence

* Source: `draft_R2.tex` (`arXiv:2607.25586v1`).
* Section 5.2:
  - Incubation duration divergence: `incubationCoeff`,
    `incubationLowerTime`, `incubationUpperTime`, `existsUnique_incubation_times`,
    `incubation_duration_lower_bound`, `exists_incubation_initial_condition`,
    `incubation_divergence`, `tendsto_incubation_duration_atTop`.
  - Phase-space partition and advocacy monotonicity: `regionAPlus`,
    `regionAMinus`, `regionABar`, `sol_mem_regionAPlus`, `sol_mem_regionAMinus`,
    `strictMonoOn_snd_of_mem_regionAPlus`, `antitoneOn_snd_of_mem_regionAMinus_union_basinAs`,
    `strictAntiOn_snd_of_mem_regionAMinus_union_basinAs_ne`, `levelCurve_gt_sub_left`,
    `levelCurve_lt_sub_right`, `unimodal_snd_of_mem_regionABar_lt_one`,
    `snd_right_boundary_of_one_le`.

## Formalization Notes

* In `draft_R2.tex` (`arXiv:2607.25586v1`), Section 5.2, Proposition 5.4(iii)
  (`\label{prop:y_der}`(iii)) asserts that every trajectory starting in $\bar{A}$ decreases to a
  minimum and then increases. When $\beta \ge 1$, the right boundary segment
  $\{(1, y_0) : 1 - \gamma/\beta \le y_0 \le 1\}$ lies in $\bar{A}$ since $A_- = \emptyset$, and
  for $y_0 > 1 - \gamma/\beta$ the advocacy level $y(t)$ is strictly decreasing for all $t \ge 0$
  and converges to $1 - \gamma/\beta$ without attaining a finite-time minimum (see
  `snd_right_boundary_of_one_le` and `Papers/arxiv_2607_25586/Transient/Witnesses.lean`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2607_25586

private lemma hasDerivAt_fst_comp {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt p v t) : HasDerivAt (fun s ↦ (p s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd

private lemma hasDerivAt_snd_comp {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt p v t) : HasDerivAt (fun s ↦ (p s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd

private lemma normField_snd_eq (β γ x y : ℝ) :
    (normField β γ (x, y)).2 = (β * (x - y) - γ) * y := by
  simp only [normField_apply]
  ring

private lemma sol_snd_pos {β γ : ℝ} (hγ : 0 < γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ stateSet) (hy₀ : 0 < p₀.2) {t : ℝ} (ht : 0 ≤ t) :
    0 < (sol β γ p₀ t).2 :=
  snd_pos_of_pos hy₀
    (((isGlobalForwardODESol_sol hγ hp₀).mono_domain (subset_univ _)).restrict_Icc ht)
    t ⟨ht, le_rfl⟩

private lemma sol_fst_lt_one {β γ : ℝ} (hγ : 0 < γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 < 1) {t : ℝ} (ht : 0 ≤ t) :
    (sol β γ p₀ t).1 < 1 :=
  fst_lt_one_of_lt hx₀
    (((isGlobalForwardODESol_sol hγ hp₀).mono_domain (subset_univ _)).restrict_Icc ht)
    t ⟨ht, le_rfl⟩

private lemma sol_fst_eq_one {β γ : ℝ} (hγ : 0 < γ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ stateSet) (hx₀ : p₀.1 = 1) {t : ℝ} (ht : 0 ≤ t) :
    (sol β γ p₀ t).1 = 1 := by
  have hloc := ((isGlobalForwardODESol_sol (β := β) hγ hp₀).mono_domain
    (subset_univ _)).restrict_Icc ht
  have h := one_sub_fst_eq_mul_exp_of_localSol hloc t ⟨ht, le_rfl⟩
  rw [hx₀, sub_self, zero_mul] at h
  linarith

private lemma sol_eq_of_snd_eq_zero {β γ : ℝ} (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet) (hy₀ : p₀.2 = 0) :
    ∀ t ≥ 0, sol β γ p₀ t = (p₀.1, 0) := by
  have hp₀_eq : p₀ = (p₀.1, 0) := Prod.ext rfl hy₀
  have hconst : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ (fun _ ↦ (p₀.1, 0)) := by
    refine ⟨hp₀_eq.symm, fun _ _ ↦ hp₀_eq ▸ hp₀, fun t _ ↦ ?_⟩
    rw [show normField β γ (p₀.1, 0) = 0 by ext <;> simp [normField_apply]]
    exact hasDerivWithinAt_const t (Ici 0) (p₀.1, 0)
  intro t ht
  exact (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀ hconst ht).symm

private lemma isConvexRegime_of_strict {β γ ε : ℝ} (h : IsStrictConvexRegime β γ ε) :
    IsConvexRegime β γ ε :=
  ⟨h.1, h.2.imp id le_of_lt⟩

/-! ## 1. Incubation Period and Divergence Estimate -/

section Incubation

/-- Asymptotic coefficient `G_ε = 2 / ((1 - γ / β) ^ β + K_ε)` in the incubation lower
bound. -/
noncomputable def incubationCoeff (β γ ε : ℝ) : ℝ :=
  2 / ((1 - γ / β) ^ β + quadBoundConst β γ ε)

/-- Defining equality for `incubationCoeff`. -/
theorem incubationCoeff_def (β γ ε : ℝ) :
    incubationCoeff β γ ε = 2 / ((1 - γ / β) ^ β + quadBoundConst β γ ε) := rfl

/-- Entry time `t⁻_ε ≥ 0` at which a trajectory on `y = levelCurve β γ ε x` reaches
`critX β γ ε - √ε`. -/
noncomputable def incubationLowerTime (β γ ε x₀ : ℝ) : ℝ :=
  Classical.epsilon (fun t ↦
    0 ≤ t ∧ (sol β γ (x₀, levelCurve β γ ε x₀) t).1 = critX β γ ε - Real.sqrt ε)

/-- Defining equality for `incubationLowerTime`. -/
theorem incubationLowerTime_def (β γ ε x₀ : ℝ) :
    incubationLowerTime β γ ε x₀ =
      Classical.epsilon (fun t ↦
        0 ≤ t ∧ (sol β γ (x₀, levelCurve β γ ε x₀) t).1 = critX β γ ε - Real.sqrt ε) := rfl

/-- Exit time `t⁺_ε ≥ 0` at which a trajectory on `y = levelCurve β γ ε x` reaches
`critX β γ ε + √ε`. -/
noncomputable def incubationUpperTime (β γ ε x₀ : ℝ) : ℝ :=
  Classical.epsilon (fun t ↦
    0 ≤ t ∧ (sol β γ (x₀, levelCurve β γ ε x₀) t).1 = critX β γ ε + Real.sqrt ε)

/-- Defining equality for `incubationUpperTime`. -/
theorem incubationUpperTime_def (β γ ε x₀ : ℝ) :
    incubationUpperTime β γ ε x₀ =
      Classical.epsilon (fun t ↦
        0 ≤ t ∧ (sol β γ (x₀, levelCurve β γ ε x₀) t).1 = critX β γ ε + Real.sqrt ε) := rfl

private lemma beta_mul_sub_div {β γ z : ℝ} (hβ : β ≠ 0) :
    β * (z - γ / β) = β * z - γ := by
  rw [mul_sub, mul_div_cancel₀ γ hβ]

private lemma levelCurve_pos_of_pos_eps {β γ ε x₀ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hε : 0 < ε) (hreg : IsStrictConvexRegime β γ ε)
    (hp₀ : (x₀, levelCurve β γ ε x₀) ∈ stateSet) :
    0 < levelCurve β γ ε x₀ := by
  have hx₀_icc : x₀ ∈ Icc 0 1 := ⟨hp₀.1.trans hp₀.2.1, hp₀.2.2⟩
  have hmin : critY β γ ε ≤ levelCurve β γ ε x₀ := by
    rw [← levelCurve_critX hγ hγβ (isConvexRegime_of_strict hreg)]
    exact isMinOn_levelCurve_critX hγ hγβ hreg hx₀_icc
  have hcrit_gt : γ / β < critX β γ ε := critX_gt_of_pos hγ hγβ hreg hε
  have hcritY_pos : 0 < critY β γ ε := by rw [critY_def]; linarith
  exact hcritY_pos.trans_le hmin

private lemma mem_compl_basinAs_of_levelCurve {β γ ε x₀ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hε : 0 < ε) (hreg : IsStrictConvexRegime β γ ε)
    (hp₀ : (x₀, levelCurve β γ ε x₀) ∈ stateSet) (hx₀_lt : x₀ < 1) :
    (x₀, levelCurve β γ ε x₀) ∈ stateSet \ basinAs β γ := by
  have hβ : 0 < β := hγ.trans hγβ
  have hy₀_pos : 0 < levelCurve β γ ε x₀ := levelCurve_pos_of_pos_eps hγ hγβ hε hreg hp₀
  refine ⟨hp₀, fun hmem ↦ ?_⟩
  rcases hmem.2 with ⟨_, hle⟩ | hy0
  · have hH : invariantH β γ x₀ (levelCurve β γ ε x₀) ≤
        invariantH β γ x₀ (levelCurve β γ 0 x₀) :=
      (strictMono_invariantH_snd hβ hx₀_lt).monotone hle
    rw [invariantH_levelCurve hγ hγβ ε hx₀_lt, invariantH_levelCurve hγ hγβ 0 hx₀_lt, add_zero]
      at hH
    linarith
  · exact absurd hy0 hy₀_pos.ne'

/-- Existence and uniqueness of the incubation entry time `incubationLowerTime` and exit time
`incubationUpperTime` on `Ici 0`, together with `incubationLowerTime < incubationUpperTime`. -/
theorem existsUnique_incubation_times {β γ ε x₀ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hε : 0 < ε) (hreg : IsStrictConvexRegime β γ ε)
    (hhi : critX β γ ε + Real.sqrt ε < 1)
    (hp₀ : (x₀, levelCurve β γ ε x₀) ∈ stateSet)
    (hx₀_le : x₀ ≤ critX β γ ε - Real.sqrt ε) :
    0 ≤ incubationLowerTime β γ ε x₀ ∧
    (sol β γ (x₀, levelCurve β γ ε x₀) (incubationLowerTime β γ ε x₀)).1 =
      critX β γ ε - Real.sqrt ε ∧
    (∀ t ≥ 0, (sol β γ (x₀, levelCurve β γ ε x₀) t).1 = critX β γ ε - Real.sqrt ε →
      t = incubationLowerTime β γ ε x₀) ∧
    0 ≤ incubationUpperTime β γ ε x₀ ∧
    (sol β γ (x₀, levelCurve β γ ε x₀) (incubationUpperTime β γ ε x₀)).1 =
      critX β γ ε + Real.sqrt ε ∧
    (∀ t ≥ 0, (sol β γ (x₀, levelCurve β γ ε x₀) t).1 = critX β γ ε + Real.sqrt ε →
      t = incubationUpperTime β γ ε x₀) ∧
    incubationLowerTime β γ ε x₀ < incubationUpperTime β γ ε x₀ := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hx₀_lt1 : x₀ < 1 := by linarith
  have hy₀_pos : 0 < levelCurve β γ ε x₀ := levelCurve_pos_of_pos_eps hγ hγβ hε hreg hp₀
  have hp₀_compl := mem_compl_basinAs_of_levelCurve hγ hγβ hε hreg hp₀ hx₀_lt1
  have hlim : Tendsto (fun t ↦ (sol β γ (x₀, levelCurve β γ ε x₀) t).1) atTop (𝓝 1) :=
    (continuous_fst.tendsto _).comp (tendsto_above_threshold_compl_basinAs hγ hγβ hp₀_compl)
  obtain ⟨T, hT0, hT_gt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hlim (Ioi_mem_nhds hhi))).exists
  have hT_gt' : critX β γ ε + Real.sqrt ε < (sol β γ (x₀, levelCurve β γ ε x₀) T).1 := hT_gt
  have hcont : ContinuousOn (fun t ↦ (sol β γ (x₀, levelCurve β γ ε x₀) t).1) (Icc 0 T) :=
    (contDiff_sol β γ (x₀, levelCurve β γ ε x₀)).continuous.fst.continuousOn
  have hex_lo : ∃ t ≥ (0 : ℝ),
      (sol β γ (x₀, levelCurve β γ ε x₀) t).1 = critX β γ ε - Real.sqrt ε := by
    have hivt : critX β γ ε - Real.sqrt ε ∈
        Icc (sol β γ (x₀, levelCurve β γ ε x₀) 0).1
          (sol β γ (x₀, levelCurve β γ ε x₀) T).1 := by
      rw [sol_zero]
      exact ⟨hx₀_le, by linarith⟩
    obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc hT0 hcont hivt
    exact ⟨t, ht.1, hxt⟩
  have hex_hi : ∃ t ≥ (0 : ℝ),
      (sol β γ (x₀, levelCurve β γ ε x₀) t).1 = critX β γ ε + Real.sqrt ε := by
    have hivt : critX β γ ε + Real.sqrt ε ∈
        Icc (sol β γ (x₀, levelCurve β γ ε x₀) 0).1
          (sol β γ (x₀, levelCurve β γ ε x₀) T).1 := by
      rw [sol_zero]
      exact ⟨by linarith, hT_gt.le⟩
    obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc hT0 hcont hivt
    exact ⟨t, ht.1, hxt⟩
  have ht_lo := Classical.epsilon_spec hex_lo
  have ht_hi := Classical.epsilon_spec hex_hi
  change 0 ≤ incubationLowerTime β γ ε x₀ ∧
    (sol β γ (x₀, levelCurve β γ ε x₀) (incubationLowerTime β γ ε x₀)).1 =
      critX β γ ε - Real.sqrt ε at ht_lo
  change 0 ≤ incubationUpperTime β γ ε x₀ ∧
    (sol β γ (x₀, levelCurve β γ ε x₀) (incubationUpperTime β γ ε x₀)).1 =
      critX β γ ε + Real.sqrt ε at ht_hi
  have hsmono : StrictMonoOn (fun t ↦ (sol β γ (x₀, levelCurve β γ ε x₀) t).1) (Ici 0) :=
    strictMonoOn_fst_of_pos hγ hp₀ hx₀_lt1 hy₀_pos
  have hlt_times : incubationLowerTime β γ ε x₀ < incubationUpperTime β γ ε x₀ := by
    by_contra hle
    have hge : incubationUpperTime β γ ε x₀ ≤ incubationLowerTime β γ ε x₀ := not_lt.mp hle
    have hmono_x := hsmono.monotoneOn ht_hi.1 ht_lo.1 hge
    linarith [ht_lo.2, ht_hi.2]
  exact ⟨ht_lo.1, ht_lo.2, fun t ht hxt ↦ hsmono.injOn ht ht_lo.1 (hxt.trans ht_lo.2.symm),
    ht_hi.1, ht_hi.2, fun t ht hxt ↦ hsmono.injOn ht ht_hi.1 (hxt.trans ht_hi.2.symm), hlt_times⟩

/-- Quantitative incubation-duration lower bound: when `0 < γ < β`, `0 < ε` in the strictly
convex regime, `critX β γ ε + √ε < 1`, `0 < quadBoundConst β γ ε`, and
`levelCurve β γ ε` satisfies the quadratic upper bound on `[critX β γ ε - √ε, critX β γ ε + √ε]`,
any trajectory starting at `(x₀, levelCurve β γ ε x₀) ∈ stateSet` with
`x₀ ≤ critX β γ ε - √ε` satisfies
`incubationCoeff β γ ε / √ε ≤ incubationUpperTime β γ ε x₀ - incubationLowerTime β γ ε x₀`. -/
theorem incubation_duration_lower_bound {β γ ε x₀ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hε : 0 < ε) (hreg : IsStrictConvexRegime β γ ε)
    (hhi : critX β γ ε + Real.sqrt ε < 1)
    (hK : 0 < quadBoundConst β γ ε)
    (hquad : ∀ x ∈ Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε),
      levelCurve β γ ε x ≤
        levelCurve β γ ε (critX β γ ε) + quadBoundConst β γ ε * (x - critX β γ ε) ^ 2)
    (hp₀ : (x₀, levelCurve β γ ε x₀) ∈ stateSet)
    (hx₀_le : x₀ ≤ critX β γ ε - Real.sqrt ε) :
    incubationCoeff β γ ε / Real.sqrt ε ≤
      incubationUpperTime β γ ε x₀ - incubationLowerTime β γ ε x₀ := by
  have hβ : 0 < β := hγ.trans hγβ
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hx₀_lt1 : x₀ < 1 := by linarith
  obtain ⟨ht_lo0, hxt_lo, _, ht_hi0, hxt_hi, _, hlt_times⟩ :=
    existsUnique_incubation_times hγ hγβ hε hreg hhi hp₀ hx₀_le
  set p₀ : ℝ × ℝ := (x₀, levelCurve β γ ε x₀)
  set t₁ : ℝ := incubationLowerTime β γ ε x₀
  set t₂ : ℝ := incubationUpperTime β γ ε x₀
  have hderiv : ∀ t ∈ uIcc t₁ t₂,
      HasDerivAt (fun s ↦ (sol β γ p₀ s).1)
        ((1 - (sol β γ p₀ t).1) * (sol β γ p₀ t).2) t := by
    intro t ht
    rw [uIcc_of_le hlt_times.le] at ht
    have hd := hasDerivAt_sol_of_mem_stateSet (β := β) hγ hp₀ (ht_lo0.trans ht.1)
    simpa [normField_apply] using hasDerivAt_fst_comp hd
  have hint_deriv : IntervalIntegrable
      (fun t ↦ (1 - (sol β γ p₀ t).1) * (sol β γ p₀ t).2) volume t₁ t₂ :=
    ((continuousOn_const.sub (contDiff_sol β γ p₀).continuous.fst.continuousOn).mul
      (contDiff_sol β γ p₀).continuous.snd.continuousOn).intervalIntegrable_of_Icc hlt_times.le
  have hftc : (∫ t in t₁..t₂, (1 - (sol β γ p₀ t).1) * (sol β γ p₀ t).2) =
      (sol β γ p₀ t₂).1 - (sol β γ p₀ t₁).1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv
  set C : ℝ := (1 - γ / β) ^ β + quadBoundConst β γ ε
  have h1gb_pos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ).mpr hγβ)
  have hC_pos : 0 < C := add_pos (Real.rpow_pos_of_pos h1gb_pos β) hK
  have hpoint : ∀ t ∈ Icc t₁ t₂,
      (1 - (sol β γ p₀ t).1) * (sol β γ p₀ t).2 ≤ C * ε := by
    intro t ht
    have ht0 : 0 ≤ t := ht_lo0.trans ht.1
    have hmem := sol_mem_stateSet (β := β) hγ hp₀ ht0
    have hxt_lt1 : (sol β γ p₀ t).1 < 1 := sol_fst_lt_one hγ hp₀ hx₀_lt1 ht0
    have hmono := monotoneOn_fst_of_mem_stateSet (β := β) hγ hp₀
    have hxt_icc : (sol β γ p₀ t).1 ∈
        Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε) := by
      refine ⟨?_, ?_⟩
      · rw [← hxt_lo]
        exact hmono ht_lo0 ht0 ht.1
      · rw [← hxt_hi]
        exact hmono ht0 ht_hi0 ht.2
    have hy_eq : (sol β γ p₀ t).2 = levelCurve β γ ε (sol β γ p₀ t).1 := by
      rw [← invariantH_eq_iff_eq_levelCurve_of_lt hγ hγβ hxt_lt1,
        invariantH_sol_eq hβ hγ hp₀ hx₀_lt1 t ht0, invariantH_levelCurve hγ hγβ ε hx₀_lt1]
    have hsq_le : ((sol β γ p₀ t).1 - critX β γ ε) ^ 2 ≤ ε := by
      have habs : |(sol β γ p₀ t).1 - critX β γ ε| ≤ Real.sqrt ε :=
        abs_sub_le_iff.mpr ⟨by linarith [hxt_icc.2], by linarith [hxt_icc.1]⟩
      calc ((sol β γ p₀ t).1 - critX β γ ε) ^ 2
          = |(sol β γ p₀ t).1 - critX β γ ε| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt ε) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg ((sol β γ p₀ t).1 - critX β γ ε)]) habs
        _ = ε := Real.sq_sqrt hε.le
    have hconv := isConvexRegime_of_strict hreg
    have hy_le : (sol β γ p₀ t).2 ≤ C * ε := by
      rw [hy_eq]
      calc levelCurve β γ ε (sol β γ p₀ t).1
          ≤ levelCurve β γ ε (critX β γ ε) +
              quadBoundConst β γ ε * ((sol β γ p₀ t).1 - critX β γ ε) ^ 2 :=
            hquad (sol β γ p₀ t).1 hxt_icc
        _ = critY β γ ε + quadBoundConst β γ ε * ((sol β γ p₀ t).1 - critX β γ ε) ^ 2 := by
            rw [levelCurve_critX hγ hγβ hconv]
        _ ≤ (1 - γ / β) ^ β * ε + quadBoundConst β γ ε * ε :=
            add_le_add (critY_le_pow_mul hγ hγβ hconv)
              (mul_le_mul_of_nonneg_left hsq_le hK.le)
        _ = C * ε := by dsimp [C]; ring
    have hfac_le : 1 - (sol β γ p₀ t).1 ≤ 1 := by linarith [hmem.1.trans hmem.2.1]
    calc (1 - (sol β γ p₀ t).1) * (sol β γ p₀ t).2
        ≤ 1 * (sol β γ p₀ t).2 := mul_le_mul_of_nonneg_right hfac_le hmem.1
      _ = (sol β γ p₀ t).2 := one_mul _
      _ ≤ C * ε := hy_le
  have hint_mono := intervalIntegral.integral_mono_on hlt_times.le hint_deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ C * ε) volume t₁ t₂) hpoint
  rw [hftc, hxt_hi, hxt_lo, intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  have hsub_eq : (critX β γ ε + Real.sqrt ε) - (critX β γ ε - Real.sqrt ε) =
      2 * Real.sqrt ε := by ring
  rw [hsub_eq] at hint_mono
  have hden_pos : 0 < C * Real.sqrt ε := mul_pos hC_pos hsqrt_pos
  rw [incubationCoeff_def, div_div, div_le_iff₀ hden_pos]
  calc 2 ≤ (t₂ - t₁) * C * Real.sqrt ε := by
        have hmul : (t₂ - t₁) * (C * ε) = ((t₂ - t₁) * C * Real.sqrt ε) * Real.sqrt ε := by
          calc (t₂ - t₁) * (C * ε)
              = (t₂ - t₁) * (C * (Real.sqrt ε * Real.sqrt ε)) := by rw [Real.mul_self_sqrt hε.le]
            _ = ((t₂ - t₁) * C * Real.sqrt ε) * Real.sqrt ε := by ring
        rw [hmul] at hint_mono
        exact le_of_mul_le_mul_right hint_mono hsqrt_pos
    _ = (t₂ - t₁) * (C * Real.sqrt ε) := by ring

/-- Non-vacuity of the incubation initial condition: for `0 < γ < β`, there exists `ε₀ > 0`
such that for all `ε ∈ (0, ε₀]`, the point `(critX β γ ε - √ε, levelCurve β γ ε (critX β γ ε - √ε))`
lies in `stateSet` and `[critX β γ ε - √ε, critX β γ ε + √ε] ⊆ (0, 1)`. -/
theorem exists_incubation_initial_condition {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      IsStrictConvexRegime β γ ε ∧
      0 < critX β γ ε - Real.sqrt ε ∧
      critX β γ ε + Real.sqrt ε < 1 ∧
      (critX β γ ε - Real.sqrt ε, levelCurve β γ ε (critX β γ ε - Real.sqrt ε)) ∈ stateSet := by
  have hβ : 0 < β := hγ.trans hγβ
  obtain ⟨ε₁, hε₁_pos, K_max, hK_max_pos, hquad_all⟩ := levelCurve_quadratic_bound hγ hγβ
  have ha_pos : 0 < γ / β := div_pos hγ hβ
  have h1gb_pos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ).mpr hγβ)
  let C : ℝ := (1 - γ / β) ^ β + K_max
  have hC_pos : 0 < C := add_pos (Real.rpow_pos_of_pos h1gb_pos β) hK_max_pos
  let ε₀ : ℝ := min ε₁ (min ((γ / β / 2) ^ 2) ((γ / β / 2) / C))
  have hε₀_pos : 0 < ε₀ :=
    lt_min hε₁_pos (lt_min (sq_pos_of_pos (half_pos ha_pos)) (div_pos (half_pos ha_pos) hC_pos))
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_icc : ε ∈ Icc 0 ε₁ := ⟨hε.1.le, hε.2.trans (min_le_left _ _)⟩
  obtain ⟨hreg, hsub_ioo, _, hK_le, hquad⟩ := hquad_all ε hε_icc
  have hlo_mem : critX β γ ε - Real.sqrt ε ∈ Ioo 0 1 :=
    hsub_ioo ⟨by linarith [Real.sqrt_nonneg ε], by linarith [Real.sqrt_nonneg ε]⟩
  have hhi_mem : critX β γ ε + Real.sqrt ε ∈ Ioo 0 1 :=
    hsub_ioo ⟨by linarith [Real.sqrt_nonneg ε], by linarith [Real.sqrt_nonneg ε]⟩
  have hsqrt_le : Real.sqrt ε ≤ γ / β / 2 := by
    calc Real.sqrt ε
        ≤ Real.sqrt ((γ / β / 2) ^ 2) :=
          Real.sqrt_le_sqrt (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
      _ = γ / β / 2 := Real.sqrt_sq (half_pos ha_pos).le
  have hcrit_ge : γ / β ≤ critX β γ ε := (critX_mem_Ico hγ hγβ hreg).1
  have hconv := isConvexRegime_of_strict hreg
  have hy_nonneg : 0 ≤ levelCurve β γ ε (critX β γ ε - Real.sqrt ε) := by
    have hcrit_gt : γ / β < critX β γ ε := critX_gt_of_pos hγ hγβ hreg hε.1
    have hmin : critY β γ ε ≤ levelCurve β γ ε (critX β γ ε - Real.sqrt ε) := by
      rw [← levelCurve_critX hγ hγβ hconv]
      exact isMinOn_levelCurve_critX hγ hγβ hreg (Ioo_subset_Icc_self hlo_mem)
    rw [critY_def] at hmin
    linarith
  have hy_le_x : levelCurve β γ ε (critX β γ ε - Real.sqrt ε) ≤ critX β γ ε - Real.sqrt ε := by
    have hq := hquad (critX β γ ε - Real.sqrt ε)
      ⟨le_rfl, by linarith [Real.sqrt_nonneg ε]⟩
    have hsq : ((critX β γ ε - Real.sqrt ε) - critX β γ ε) ^ 2 = ε := by
      calc ((critX β γ ε - Real.sqrt ε) - critX β γ ε) ^ 2
          = (-Real.sqrt ε) ^ 2 := by ring_nf
        _ = (Real.sqrt ε) ^ 2 := neg_sq _
        _ = ε := Real.sq_sqrt hε.1.le
    rw [hsq, levelCurve_critX hγ hγβ hconv] at hq
    have hC_eps : C * ε ≤ γ / β / 2 := by
      have hle_div : ε ≤ (γ / β / 2) / C :=
        hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc C * ε ≤ C * ((γ / β / 2) / C) := mul_le_mul_of_nonneg_left hle_div hC_pos.le
        _ = γ / β / 2 := mul_div_cancel₀ _ hC_pos.ne'
    calc levelCurve β γ ε (critX β γ ε - Real.sqrt ε)
        ≤ critY β γ ε + quadBoundConst β γ ε * ε := hq
      _ ≤ (1 - γ / β) ^ β * ε + K_max * ε :=
          add_le_add (critY_le_pow_mul hγ hγβ hconv) (mul_le_mul_of_nonneg_right hK_le hε.1.le)
      _ = C * ε := by dsimp [C]; ring
      _ ≤ γ / β / 2 := hC_eps
      _ ≤ critX β γ ε - Real.sqrt ε := by linarith
  exact ⟨hreg, hlo_mem.1, hhi_mem.2, ⟨hy_nonneg, hy_le_x, hlo_mem.2.le⟩⟩

/-- Main incubation divergence theorem: for `0 < γ < β`, there exist `ε₀ > 0` and `c > 0` such
that for every `ε ∈ (0, ε₀]`, `c ≤ incubationCoeff β γ ε`, the canonical initial condition on
`y = levelCurve β γ ε x` belongs to `stateSet`, and for every `x₀` with
`(x₀, levelCurve β γ ε x₀) ∈ stateSet` and `x₀ ≤ critX β γ ε - √ε`,
`c / √ε ≤ incubationUpperTime β γ ε x₀ - incubationLowerTime β γ ε x₀` and
`incubationCoeff β γ ε / √ε ≤ incubationUpperTime β γ ε x₀ - incubationLowerTime β γ ε x₀`. -/
theorem incubation_divergence {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β) :
    ∃ ε₀ > 0, ∃ c > 0, ∀ ε ∈ Ioc 0 ε₀,
      c ≤ incubationCoeff β γ ε ∧
      (critX β γ ε - Real.sqrt ε, levelCurve β γ ε (critX β γ ε - Real.sqrt ε)) ∈ stateSet ∧
      ∀ x₀, (x₀, levelCurve β γ ε x₀) ∈ stateSet → x₀ ≤ critX β γ ε - Real.sqrt ε →
        c / Real.sqrt ε ≤ incubationUpperTime β γ ε x₀ - incubationLowerTime β γ ε x₀ ∧
        incubationCoeff β γ ε / Real.sqrt ε ≤
          incubationUpperTime β γ ε x₀ - incubationLowerTime β γ ε x₀ := by
  have hβ : 0 < β := hγ.trans hγβ
  obtain ⟨ε₁, hε₁_pos, K_max, hK_max_pos, hquad_all⟩ := levelCurve_quadratic_bound hγ hγβ
  obtain ⟨ε₂, hε₂_pos, hinit_all⟩ := exists_incubation_initial_condition hγ hγβ
  have h1gb_pos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ).mpr hγβ)
  let C : ℝ := (1 - γ / β) ^ β + K_max
  have hC_pos : 0 < C := add_pos (Real.rpow_pos_of_pos h1gb_pos β) hK_max_pos
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos hε₂_pos
  refine ⟨ε₀, hε₀_pos, 2 / C, div_pos zero_lt_two hC_pos, fun ε hε ↦ ?_⟩
  have hε₁ : ε ∈ Icc 0 ε₁ := ⟨hε.1.le, hε.2.trans (min_le_left _ _)⟩
  have hε₂ : ε ∈ Ioc 0 ε₂ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  obtain ⟨hreg, _, hK_pos, hK_le, hquad⟩ := hquad_all ε hε₁
  obtain ⟨_, _, hhi, hinit⟩ := hinit_all ε hε₂
  have hden_pos : 0 < (1 - γ / β) ^ β + quadBoundConst β γ ε :=
    add_pos (Real.rpow_pos_of_pos h1gb_pos β) hK_pos
  have hc_le : 2 / C ≤ incubationCoeff β γ ε := by
    rw [incubationCoeff_def]
    exact div_le_div_of_nonneg_left zero_le_two hden_pos (by dsimp [C]; linarith)
  refine ⟨hc_le, hinit, fun x₀ hp₀ hx₀_le ↦ ?_⟩
  have hlb := incubation_duration_lower_bound hγ hγβ hε.1 hreg hhi hK_pos hquad hp₀ hx₀_le
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
  exact ⟨(div_le_div_of_nonneg_right hc_le hsqrt_pos.le).trans hlb, hlb⟩

/-- Divergence of `c / √ε` to `+∞` as `ε → 0⁺` for any `c > 0`. -/
theorem tendsto_incubation_duration_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c / Real.sqrt ε) (𝓝[>] 0) atTop := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
      rw [Real.sqrt_zero] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.sqrt_pos.mpr hε
  have hinv := (tendsto_inv_nhdsGT_zero.comp hsqrt).const_mul_atTop hc
  simpa only [Function.comp_def, div_eq_mul_inv] using hinv

end Incubation

/-! ## 2. Phase-Space Partition and Positive Invariance -/

section PhasePartition

/-- Increasing-advocacy region `A_+ = {(x, y) ∈ stateSet : 0 < y ∧ y < x - γ / β}`. -/
def regionAPlus (β γ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ stateSet | 0 < p.2 ∧ p.2 < p.1 - γ / β}

/-- Defining equality for `regionAPlus`. -/
theorem regionAPlus_def (β γ : ℝ) :
    regionAPlus β γ = {p ∈ stateSet | 0 < p.2 ∧ p.2 < p.1 - γ / β} := rfl

@[simp, grind =]
theorem mem_regionAPlus_iff {β γ : ℝ} {p : ℝ × ℝ} :
    p ∈ regionAPlus β γ ↔ p ∈ stateSet ∧ 0 < p.2 ∧ p.2 < p.1 - γ / β := Iff.rfl

/-- `regionAPlus β γ` is a subset of `stateSet`. -/
theorem regionAPlus_subset_stateSet (β γ : ℝ) : regionAPlus β γ ⊆ stateSet :=
  fun _ hp ↦ hp.1

/-- Monotone-decreasing-advocacy region `A_-` above threshold:
`{(x, y) ∈ stateSet : levelCurve β γ (thresholdEps β γ) x ≤ y}` when `β < 1`, and `∅` when
`1 ≤ β`. -/
noncomputable def regionAMinus (β γ : ℝ) : Set (ℝ × ℝ) :=
  if β < 1 then {p ∈ stateSet | levelCurve β γ (thresholdEps β γ) p.1 ≤ p.2} else ∅

/-- Defining equality for `regionAMinus`. -/
theorem regionAMinus_def (β γ : ℝ) :
    regionAMinus β γ =
      if β < 1 then {p ∈ stateSet | levelCurve β γ (thresholdEps β γ) p.1 ≤ p.2} else ∅ := rfl

@[simp, grind =]
theorem mem_regionAMinus_iff {β γ : ℝ} {p : ℝ × ℝ} :
    p ∈ regionAMinus β γ ↔
      β < 1 ∧ p ∈ stateSet ∧ levelCurve β γ (thresholdEps β γ) p.1 ≤ p.2 := by
  by_cases hβ : β < 1
  · simp [regionAMinus, hβ]
  · simp [regionAMinus, hβ]

/-- `regionAMinus β γ` is a subset of `stateSet`. -/
theorem regionAMinus_subset_stateSet (β γ : ℝ) : regionAMinus β γ ⊆ stateSet :=
  fun _ hp ↦ (mem_regionAMinus_iff.mp hp).2.1

/-- Transient U-shaped advocacy region
`Ā = stateSet \ (basinAs β γ ∪ regionAPlus β γ ∪ regionAMinus β γ)`. -/
noncomputable def regionABar (β γ : ℝ) : Set (ℝ × ℝ) :=
  stateSet \ (basinAs β γ ∪ regionAPlus β γ ∪ regionAMinus β γ)

/-- Defining equality for `regionABar`. -/
theorem regionABar_def (β γ : ℝ) :
    regionABar β γ = stateSet \ (basinAs β γ ∪ regionAPlus β γ ∪ regionAMinus β γ) := rfl

@[simp, grind =]
theorem mem_regionABar_iff {β γ : ℝ} {p : ℝ × ℝ} :
    p ∈ regionABar β γ ↔
      p ∈ stateSet ∧ p ∉ basinAs β γ ∧ p ∉ regionAPlus β γ ∧ p ∉ regionAMinus β γ := by
  simp only [regionABar, Set.mem_sdiff, mem_union, not_or, and_assoc]

/-- `regionABar β γ` is a subset of `stateSet`. -/
theorem regionABar_subset_stateSet (β γ : ℝ) : regionABar β γ ⊆ stateSet :=
  fun _ hp ↦ hp.1

/-- Above the threshold (`0 < γ < β`), `regionAPlus β γ` is positively invariant under `sol β γ`. -/
theorem sol_mem_regionAPlus {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionAPlus β γ) :
    ∀ t ≥ 0, sol β γ p₀ t ∈ regionAPlus β γ := by
  have hβ : 0 < β := hγ.trans hγβ
  intro t ht
  refine ⟨sol_mem_stateSet hγ hp₀.1 ht, sol_snd_pos hγ hp₀.1 hp₀.2.1 ht, ?_⟩
  let w : ℝ → ℝ := fun s ↦ (sol β γ p₀ s).1 - γ / β - (sol β γ p₀ s).2
  let w' : ℝ → ℝ := fun s ↦
    (1 - (sol β γ p₀ s).1) * (sol β γ p₀ s).2 -
      (β * ((sol β γ p₀ s).1 - (sol β γ p₀ s).2) * (sol β γ p₀ s).2 - γ * (sol β γ p₀ s).2)
  let q : ℝ → ℝ := fun s ↦ β * (sol β γ p₀ s).2
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    (((contDiff_sol β γ p₀).continuous.fst.sub continuous_const).sub
      (contDiff_sol β γ p₀).continuous.snd).continuousOn
  have hq_cont : ContinuousOn q (Icc 0 t) :=
    continuousOn_const.mul (contDiff_sol β γ p₀).continuous.snd.continuousOn
  have hw_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt w (w' s) s := by
    intro s hs
    have hd := hasDerivAt_sol_of_mem_stateSet (β := β) hγ hp₀.1 hs.1.le
    convert ((hasDerivAt_fst_comp hd).sub_const (γ / β)).sub (hasDerivAt_snd_comp hd) using 1
    simp [w', normField_apply]
  have hineq : ∀ s ∈ Ioo 0 t, 0 ≤ w' s + q s * w s := by
    intro s hs
    have hmem := sol_mem_stateSet (β := β) hγ hp₀.1 hs.1.le
    have halg : w' s + q s * w s = (1 - (sol β γ p₀ s).1) * (sol β γ p₀ s).2 := by
      dsimp [w, w', q]
      have hdiv : β * ((sol β γ p₀ s).1 - γ / β - (sol β γ p₀ s).2) =
          β * ((sol β γ p₀ s).1 - (sol β γ p₀ s).2) - γ := by
        rw [sub_right_comm, beta_mul_sub_div hβ.ne']
      linear_combination (sol β γ p₀ s).2 * hdiv
    rw [halg]
    exact mul_nonneg (sub_nonneg.mpr hmem.2.2) hmem.1
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hw_cont
    (hq_cont.mono Ioo_subset_Icc_self) (hq_cont.intervalIntegrable_of_Icc ht) hw_deriv hineq
  have hw0 : 0 < w 0 := by
    dsimp [w]
    rw [sol_zero]
    linarith [hp₀.2.2]
  have hpos : 0 < w 0 * Real.exp (-(∫ s in 0..t, q s)) :=
    mul_pos hw0 (Real.exp_pos _)
  dsimp [w] at hcmp
  linarith

private lemma affine_gap_eq_mul_exp {β γ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSet)
    (hc : ∀ s ≥ 0, (1 - (sol β γ p₀ s).1) * (c * (1 - β) - β) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (sol β γ p₀ t).2 - (1 - γ / β + c * (1 - (sol β γ p₀ t).1)) =
      (p₀.2 - (1 - γ / β + c * (1 - p₀.1))) *
        Real.exp (-(∫ s in 0..t, β * (sol β γ p₀ s).2)) := by
  let w : ℝ → ℝ := fun s ↦ (sol β γ p₀ s).2 - (1 - γ / β + c * (1 - (sol β γ p₀ s).1))
  let q : ℝ → ℝ := fun s ↦ -(β * (sol β γ p₀ s).2)
  let q' : ℝ → ℝ := fun s ↦ β * (sol β γ p₀ s).2
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    ((contDiff_sol β γ p₀).continuous.snd.sub
      (continuous_const.add (continuous_const.mul
        (continuous_const.sub (contDiff_sol β γ p₀).continuous.fst)))).continuousOn
  have hq_cont : ContinuousOn q (Icc 0 t) :=
    (continuousOn_const.mul (contDiff_sol β γ p₀).continuous.snd.continuousOn).neg
  have hq'_cont : ContinuousOn q' (Icc 0 t) :=
    continuousOn_const.mul (contDiff_sol β γ p₀).continuous.snd.continuousOn
  have hw_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt w (q s * w s) s := by
    intro s hs
    have hd := hasDerivAt_sol_of_mem_stateSet (β := β) hγ hp₀ hs.1.le
    have hraw := (hasDerivAt_snd_comp hd).sub
      (((hasDerivAt_fst_comp hd).const_sub 1).const_mul c |>.const_add (1 - γ / β))
    refine hraw.congr_deriv ?_
    simp only [normField_apply, w, q]
    have hdiv : β * (γ / β) = γ := mul_div_cancel₀ γ hβ.ne'
    have hzero := hc s hs.1.le
    linear_combination (sol β γ p₀ s).2 * hdiv + (sol β γ p₀ s).2 * hzero
  have hup := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hw_cont
    (hq_cont.mono Ioo_subset_Icc_self) (hq_cont.intervalIntegrable_of_Icc ht) hw_deriv
    (fun _ _ ↦ le_rfl)
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hw_cont
    (hq'_cont.mono Ioo_subset_Icc_self) (hq'_cont.intervalIntegrable_of_Icc ht) hw_deriv
    (fun s _ ↦ by dsimp [q, q']; ring_nf; exact le_rfl)
  have hint_neg : (∫ s in 0..t, q s) = -(∫ s in 0..t, q' s) :=
    intervalIntegral.integral_neg
  rw [hint_neg] at hup
  have hw0 : w 0 = p₀.2 - (1 - γ / β + c * (1 - p₀.1)) := by
    dsimp [w]
    rw [sol_zero]
  rw [hw0] at hup hlow
  exact le_antisymm hup hlow

/-- Above the threshold (`0 < γ < β`), `regionAMinus β γ` is positively invariant under
`sol β γ`. -/
theorem sol_mem_regionAMinus {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionAMinus β γ) :
    ∀ t ≥ 0, sol β γ p₀ t ∈ regionAMinus β γ := by
  have hβ : 0 < β := hγ.trans hγβ
  obtain ⟨hβ1, hp₀_state, hp₀_ge⟩ := mem_regionAMinus_iff.mp hp₀
  have h1b : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  intro t ht
  refine mem_regionAMinus_iff.mpr ⟨hβ1, sol_mem_stateSet hγ hp₀_state ht, ?_⟩
  have hid := affine_gap_eq_mul_exp (c := β / (1 - β)) hβ hγ hp₀_state
    (fun s _ ↦ by
      have hcb : (β / (1 - β)) * (1 - β) - β = 0 := by field_simp [h1b]; ring
      rw [hcb, mul_zero]) ht
  rw [levelCurve_at_threshold hβ1] at hp₀_ge ⊢
  have hnonneg : 0 ≤ (p₀.2 - (1 - γ / β + (β / (1 - β)) * (1 - p₀.1))) *
      Real.exp (-(∫ s in 0..t, β * (sol β γ p₀ s).2)) :=
    mul_nonneg (sub_nonneg.mpr hp₀_ge) (Real.exp_pos _).le
  linarith

end PhasePartition

/-! ## 3. Monotonicity and Unimodality of Public Advocacy -/

section AdvocacyMonotonicity

/-- When `0 < γ < β` and `p₀ ∈ regionAPlus β γ`, the public advocacy component `y(t)` is
strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_snd_of_mem_regionAPlus {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionAPlus β γ) :
    StrictMonoOn (fun t ↦ (sol β γ p₀ t).2) (Ici 0) := by
  have hβ : 0 < β := hγ.trans hγβ
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (contDiff_sol β γ p₀).continuous.snd.continuousOn
    (f' := fun t ↦ (normField β γ (sol β γ p₀ t)).2) ?_ ?_
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    exact (hasDerivAt_snd_comp
      (hasDerivAt_sol_of_mem_stateSet hγ hp₀.1 ht0)).hasDerivWithinAt.mono interior_subset
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    have hmem := sol_mem_regionAPlus hγ hγβ hp₀ t ht0
    have hrate : 0 < β * ((sol β γ p₀ t).1 - (sol β γ p₀ t).2) - γ := by
      have hmul := mul_pos hβ (sub_pos.mpr hmem.2.2)
      rwa [sub_right_comm, beta_mul_sub_div hβ.ne'] at hmul
    rw [normField_snd_eq]
    exact mul_pos hrate hmem.2.1

/-- When `0 < γ < β` and `p₀ ∈ regionAMinus β γ ∪ basinAs β γ` with `0 < p₀.2` and
`p₀ ≠ (1, 1 - γ / β)`, the public advocacy component `y(t)` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_snd_of_mem_regionAMinus_union_basinAs_ne {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionAMinus β γ ∪ basinAs β γ) (hy₀ : 0 < p₀.2)
    (hne : p₀ ≠ (1, 1 - γ / β)) :
    StrictAntiOn (fun t ↦ (sol β γ p₀ t).2) (Ici 0) := by
  have hβ : 0 < β := hγ.trans hγβ
  have hp₀_state : p₀ ∈ stateSet := by
    rcases hp₀ with h | h
    · exact regionAMinus_subset_stateSet β γ h
    · exact basinAs_subset_stateSet β γ h
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (contDiff_sol β γ p₀).continuous.snd.continuousOn
    (f' := fun t ↦ (normField β γ (sol β γ p₀ t)).2) ?_ ?_
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    exact (hasDerivAt_snd_comp
      (hasDerivAt_sol_of_mem_stateSet hγ hp₀_state ht0)).hasDerivWithinAt.mono interior_subset
  · intro t ht
    have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
    have hyt_pos : 0 < (sol β γ p₀ t).2 := sol_snd_pos hγ hp₀_state hy₀ ht0
    rw [normField_snd_eq]
    refine mul_neg_of_neg_of_pos ?_ hyt_pos
    rcases hp₀ with hminus | hbasin
    · obtain ⟨hβ1, _, hp₀_ge⟩ := mem_regionAMinus_iff.mp hminus
      have hmem_t := mem_regionAMinus_iff.mp (sol_mem_regionAMinus hγ hγβ hminus t ht0)
      have hxt_le1 : (sol β γ p₀ t).1 ≤ 1 := hmem_t.2.1.2.2
      have hyt_ge : levelCurve β γ (thresholdEps β γ) (sol β γ p₀ t).1 ≤ (sol β γ p₀ t).2 :=
        hmem_t.2.2
      rw [levelCurve_at_threshold hβ1] at hyt_ge hp₀_ge
      have hlt_sub : (sol β γ p₀ t).1 - γ / β < (sol β γ p₀ t).2 := by
        rcases eq_or_lt_of_le hp₀_state.2.2 with hx1 | hx_lt1
        · have hy_gt : 1 - γ / β < p₀.2 := by
            rw [hx1, sub_self, mul_zero, add_zero] at hp₀_ge
            exact lt_of_le_of_ne hp₀_ge fun heq ↦ hne (Prod.ext hx1 heq.symm)
          have hxt1 : (sol β γ p₀ t).1 = 1 := sol_fst_eq_one hγ hp₀_state hx1 ht0
          have hid := affine_gap_eq_mul_exp (c := 0) hβ hγ hp₀_state
            (fun s hs ↦ by rw [sol_fst_eq_one hγ hp₀_state hx1 hs, sub_self, zero_mul]) ht0
          rw [hx1, sub_self, mul_zero, add_zero] at hid
          rw [hxt1, sub_self, mul_zero, add_zero] at hid
          have hpos_gap : 0 < (sol β γ p₀ t).2 - (1 - γ / β) := by
            rw [hid]
            exact mul_pos (sub_pos.mpr hy_gt) (Real.exp_pos _)
          rw [hxt1]
          linarith
        · have hxt_lt1 : (sol β γ p₀ t).1 < 1 := sol_fst_lt_one hγ hp₀_state hx_lt1 ht0
          have hgap : 0 < (1 - (sol β γ p₀ t).1) / (1 - β) :=
            div_pos (sub_pos.mpr hxt_lt1) (sub_pos.mpr hβ1)
          have heq_diff : 1 - γ / β + (β / (1 - β)) * (1 - (sol β γ p₀ t).1) -
              ((sol β γ p₀ t).1 - γ / β) = (1 - (sol β γ p₀ t).1) / (1 - β) := by
            field_simp [(sub_pos.mpr hβ1).ne']
            ring
          linarith
      have hmul := mul_neg_of_pos_of_neg hβ (sub_neg.mpr hlt_sub)
      rwa [sub_right_comm, beta_mul_sub_div hβ.ne'] at hmul
    · have hmem_t := sol_mem_basinAs hγ hγβ hbasin t ht0
      rcases hmem_t.2 with ⟨hxt_div, _⟩ | hyt0
      · have hlt_div : (sol β γ p₀ t).1 - (sol β γ p₀ t).2 < γ / β := by linarith
        have hmul := mul_neg_of_pos_of_neg hβ (sub_neg.mpr hlt_div)
        rwa [mul_sub, mul_div_cancel₀ γ hβ.ne'] at hmul
      · exact absurd hyt0 hyt_pos.ne'

/-- When `0 < γ < β` and `p₀ ∈ regionAMinus β γ ∪ basinAs β γ`, the public advocacy component
`y(t)` is monotonically non-increasing on `[0, ∞)`. -/
theorem antitoneOn_snd_of_mem_regionAMinus_union_basinAs {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionAMinus β γ ∪ basinAs β γ) :
    AntitoneOn (fun t ↦ (sol β γ p₀ t).2) (Ici 0) := by
  have hβ : 0 < β := hγ.trans hγβ
  have hp₀_state : p₀ ∈ stateSet := by
    rcases hp₀ with h | h
    · exact regionAMinus_subset_stateSet β γ h
    · exact basinAs_subset_stateSet β γ h
  rcases eq_or_lt_of_le hp₀_state.1 with hy0 | hy0
  · intro a ha b hb _
    change (sol β γ p₀ b).2 ≤ (sol β γ p₀ a).2
    rw [sol_eq_of_snd_eq_zero hγ hp₀_state hy0.symm b hb,
      sol_eq_of_snd_eq_zero hγ hp₀_state hy0.symm a ha]
  · by_cases heq : p₀ = (1, 1 - γ / β)
    · subst heq
      have hconst : ∀ t ≥ 0, (sol β γ (1, 1 - γ / β) t).2 = 1 - γ / β := by
        intro t ht
        have hid := affine_gap_eq_mul_exp (c := 0) hβ hγ hp₀_state
          (fun s hs ↦ by rw [sol_fst_eq_one hγ hp₀_state rfl hs, sub_self, zero_mul]) ht
        simp only [sub_self, mul_zero, add_zero, zero_mul] at hid
        linarith
      intro a ha b hb _
      change (sol β γ (1, 1 - γ / β) b).2 ≤ (sol β γ (1, 1 - γ / β) a).2
      rw [hconst b hb, hconst a ha]
    · exact (strictAntiOn_snd_of_mem_regionAMinus_union_basinAs_ne hγ hγβ hp₀ hy0 heq).antitoneOn

/-- In the strictly convex regime (`0 < γ < β`), `x - γ / β < levelCurve β γ ε x` for all
`x ∈ [0, critX β γ ε)`. -/
theorem levelCurve_gt_sub_left {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    ∀ x ∈ Ico 0 (critX β γ ε), x - γ / β < levelCurve β γ ε x := by
  have hβ : 0 < β := hγ.trans hγβ
  have hconv := isConvexRegime_of_strict hreg
  have hcrit_lt1 : critX β γ ε < 1 := (critX_mem_Ico hγ hγβ hreg).2
  intro x hx
  have hx_icc : x ∈ Icc 0 1 := ⟨hx.1, (hx.2.trans hcrit_lt1).le⟩
  have hx_ne : x ≠ critX β γ ε := hx.2.ne
  have hmin := isStrictMinOn_levelCurve_critX hγ hγβ hreg x hx_icc hx_ne
  rw [levelCurve_critX hγ hγβ hconv, critY_def] at hmin
  linarith [hx.2]

/-- In the strictly convex regime (`0 < γ < β`), `levelCurve β γ ε x < x - γ / β` for all
`x ∈ (critX β γ ε, 1)`. -/
theorem levelCurve_lt_sub_right {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hreg : IsStrictConvexRegime β γ ε) :
    ∀ x ∈ Ioo (critX β γ ε) 1, levelCurve β γ ε x < x - γ / β := by
  have hβ : 0 < β := hγ.trans hγβ
  have hconv := strictConvexOn_levelCurve hγ hγβ hreg
  have hcrit_ico := critX_mem_Ico hγ hγβ hreg
  have hcrit_icc : critX β γ ε ∈ Icc 0 1 := ⟨(div_pos hγ hβ).le.trans hcrit_ico.1, hcrit_ico.2.le⟩
  have hden : 0 < 1 - critX β γ ε := sub_pos.mpr hcrit_ico.2
  intro x hx
  have hsum : (1 - x) / (1 - critX β γ ε) + (x - critX β γ ε) / (1 - critX β γ ε) = 1 := by
    field_simp [hden.ne']
    ring
  have hx_comb : ((1 - x) / (1 - critX β γ ε)) • critX β γ ε +
      ((x - critX β γ ε) / (1 - critX β γ ε)) • (1 : ℝ) = x := by
    simp only [smul_eq_mul]
    field_simp [hden.ne']
    ring
  have hlt := hconv.2 hcrit_icc ⟨zero_le_one, le_rfl⟩ hcrit_ico.2.ne
    (div_pos (sub_pos.mpr hx.2) hden) (div_pos (sub_pos.mpr hx.1) hden) hsum
  rw [hx_comb, levelCurve_critX hγ hγβ (isConvexRegime_of_strict hreg), critY_def,
    levelCurve_at_one hβ ε] at hlt
  have hrhs : ((1 - x) / (1 - critX β γ ε)) • (critX β γ ε - γ / β) +
      ((x - critX β γ ε) / (1 - critX β γ ε)) • (1 - γ / β) = x - γ / β := by
    simp only [smul_eq_mul]
    field_simp [hden.ne']
    ring
  linarith

private lemma strictMonoOn_snd_at_crit {β γ ε : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hε : 0 < ε) (hreg : IsStrictConvexRegime β γ ε) :
    StrictMonoOn (fun t ↦ (sol β γ (critX β γ ε, critY β γ ε) t).2) (Ici 0) := by
  have hβ : 0 < β := hγ.trans hγβ
  set q : ℝ × ℝ := (critX β γ ε, critY β γ ε)
  have hq_state : q ∈ stateSet := crit_mem_stateSet hγ hγβ (isConvexRegime_of_strict hreg)
  have hcrit_lt1 : critX β γ ε < 1 := (critX_mem_Ico hγ hγβ hreg).2
  have hcritY_pos : 0 < critY β γ ε := by
    rw [critY_def]
    exact sub_pos.mpr (critX_gt_of_pos hγ hγβ hreg hε)
  let w : ℝ → ℝ := fun t ↦ (sol β γ q t).1 - γ / β - (sol β γ q t).2
  have hw0 : w 0 = 0 := by
    dsimp [w]
    rw [sol_zero]
    simp [q, critY_def]
  have hd_sol0 := hasDerivAt_sol_of_mem_stateSet (β := β) hγ hq_state le_rfl
  have hw_deriv0 : HasDerivAt w ((1 - critX β γ ε) * critY β γ ε) 0 := by
    convert ((hasDerivAt_fst_comp hd_sol0).sub_const (γ / β)).sub
      (hasDerivAt_snd_comp hd_sol0) using 1
    simp only [sol_zero, normField_apply, q]
    rw [critY_def]
    have hdiv : β * (critX β γ ε - (critX β γ ε - γ / β)) = γ := by
      have : critX β γ ε - (critX β γ ε - γ / β) = γ / β := by ring
      rw [this, mul_div_cancel₀ γ hβ.ne']
    linear_combination (critX β γ ε - γ / β) * hdiv
  have hd_pos : 0 < (1 - critX β γ ε) * critY β γ ε :=
    mul_pos (sub_pos.mpr hcrit_lt1) hcritY_pos
  have hslope : Tendsto (slope w 0) (𝓝[>] 0) (𝓝 ((1 - critX β γ ε) * critY β γ ε)) :=
    (hasDerivAt_iff_tendsto_slope.mp hw_deriv0).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope
    ((1 - critX β γ ε) * critY β γ ε) hd_pos
  have hmem_plus : ∀ t > (0 : ℝ), sol β γ q t ∈ regionAPlus β γ := by
    intro t ht
    let δ : ℝ := min (t / 2) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos ht) (half_pos hδ₀_pos)
    have hδ_lt : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
    have hδ_le_t : δ ≤ t := (min_le_left _ _).trans (half_lt_self ht).le
    have hdist_slope : dist (slope w 0 δ) ((1 - critX β γ ε) * critY β γ ε) <
        (1 - critX β γ ε) * critY β γ ε :=
      hδ₀_ball hδ_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist_slope
    have hslope_pos : 0 < slope w 0 δ := by linarith
    rw [slope_def_field, sub_zero, hw0, sub_zero, div_pos_iff_of_pos_right hδ_pos] at hslope_pos
    have hq_delta : sol β γ q δ ∈ regionAPlus β γ :=
      ⟨sol_mem_stateSet hγ hq_state hδ_pos.le,
        sol_snd_pos hγ hq_state hcritY_pos hδ_pos.le, by dsimp [w] at hslope_pos; linarith⟩
    have hsub_nonneg : 0 ≤ t - δ := sub_nonneg.mpr hδ_le_t
    have heq_t : sol β γ q t = sol β γ (sol β γ q δ) (t - δ) := by
      rw [← sol_add, add_sub_cancel]
    rw [heq_t]
    exact sol_mem_regionAPlus hγ hγβ hq_delta (t - δ) hsub_nonneg
  have hsmono_pos : ∀ a b, 0 < a → a < b → (sol β γ q a).2 < (sol β γ q b).2 := by
    intro a b ha hab
    have heq_b : sol β γ q b = sol β γ (sol β γ q a) (b - a) := by
      rw [← sol_add, add_sub_cancel]
    have hmem_a := hmem_plus a ha
    have hsmono_a := strictMonoOn_snd_of_mem_regionAPlus hγ hγβ hmem_a
    have hlt := hsmono_a le_rfl (sub_pos.mpr hab).le (sub_pos.mpr hab)
    simpa [← heq_b] using hlt
  intro a ha b hb hab
  change (sol β γ q a).2 < (sol β γ q b).2
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · let m : ℝ := b / 2
    have hm_pos : 0 < m := half_pos hab
    have hm_lt : m < b := half_lt_self hab
    have hmb : (sol β γ q m).2 < (sol β γ q b).2 := hsmono_pos m b hm_pos hm_lt
    have hcont : ContinuousWithinAt (fun t ↦ (sol β γ q t).2) (Ioo 0 m) 0 :=
      (contDiff_sol β γ q).continuous.snd.continuousAt.continuousWithinAt
    have hle_ev : ∀ᶠ t in 𝓝[Ioo 0 m] 0, (sol β γ q t).2 ≤ (sol β γ q m).2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hsmono_pos t m ht.1 ht.2).le
    have hne_bot : (𝓝[Ioo (0 : ℝ) m] (0 : ℝ)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hm_pos]
      infer_instance
    exact (le_of_tendsto hcont hle_ev).trans_lt hmb
  · exact hsmono_pos a b ha_pos hab

/-- When `0 < γ < β` and `p₀ ∈ regionABar β γ` with `p₀.1 < 1`, the trajectory `sol β γ p₀`
has positive invariant excess `ε = invariantH β γ p₀.1 p₀.2 - invariantH β γ (γ / β) 0`,
satisfies `IsStrictConvexRegime β γ ε` and `p₀.1 ≤ critX β γ ε`, and admits a unique time
`tStar ≥ 0` at which `(sol β γ p₀ tStar).1 = critX β γ ε` and
`(sol β γ p₀ tStar).2 = critY β γ ε`, such that `y(t)` is strictly decreasing on `[0, tStar]`,
attains its global minimum on `[0, ∞)` uniquely at `tStar`, and is strictly increasing on
`[tStar, ∞)`. -/
theorem unimodal_snd_of_mem_regionABar_lt_one {β γ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionABar β γ) (hx₀ : p₀.1 < 1) :
    let ε := invariantH β γ p₀.1 p₀.2 - invariantH β γ (γ / β) 0
    0 < ε ∧ IsStrictConvexRegime β γ ε ∧ p₀.1 ≤ critX β γ ε ∧
      ∃ tStar ≥ 0,
        (sol β γ p₀ tStar).1 = critX β γ ε ∧
        (sol β γ p₀ tStar).2 = critY β γ ε ∧
        (p₀.1 - γ / β < p₀.2 → 0 < tStar) ∧
        (p₀.2 = p₀.1 - γ / β → tStar = 0) ∧
        (∀ t ≥ 0, (sol β γ p₀ t).1 = critX β γ ε → t = tStar) ∧
        (∀ t ≥ 0, IsMinOn (fun s ↦ (sol β γ p₀ s).2) (Ici 0) t → t = tStar) ∧
        StrictAntiOn (fun t ↦ (sol β γ p₀ t).2) (Icc 0 tStar) ∧
        IsMinOn (fun t ↦ (sol β γ p₀ t).2) (Ici 0) tStar ∧
        StrictMonoOn (fun t ↦ (sol β γ p₀ t).2) (Ici tStar) := by
  have hβ : 0 < β := hγ.trans hγβ
  obtain ⟨hp₀_state, hp₀_not_basin, hp₀_not_plus, hp₀_not_minus⟩ :=
    mem_regionABar_iff.mp hp₀
  have hy₀_pos : 0 < p₀.2 :=
    lt_of_le_of_ne hp₀_state.1 fun h ↦ hp₀_not_basin ⟨hp₀_state, Or.inr h.symm⟩
  have hy₀_ge_sub : p₀.1 - γ / β ≤ p₀.2 := by
    by_contra hlt
    exact hp₀_not_plus ⟨hp₀_state, hy₀_pos, not_le.mp hlt⟩
  have hy₀_gt_zero_lc : levelCurve β γ 0 p₀.1 < p₀.2 := by
    rcases le_or_gt p₀.1 (γ / β) with hle | hgt
    · by_contra hle_lc
      exact hp₀_not_basin ⟨hp₀_state, Or.inl ⟨hle, not_lt.mp hle_lc⟩⟩
    · exact (levelCurve_zero_lt_sub hγ hγβ p₀.1 ⟨hgt, hx₀⟩).trans_le hy₀_ge_sub
  set ε : ℝ := invariantH β γ p₀.1 p₀.2 - invariantH β γ (γ / β) 0
  have hε_pos : 0 < ε := by
    have hH := strictMono_invariantH_snd (γ := γ) hβ hx₀ hy₀_gt_zero_lc
    dsimp only at hH
    rw [invariantH_levelCurve hγ hγβ 0 hx₀, add_zero] at hH
    exact sub_pos.mpr hH
  have hreg : IsStrictConvexRegime β γ ε := by
    refine ⟨hε_pos.le, ?_⟩
    by_cases hβ1 : 1 ≤ β
    · exact Or.inl hβ1
    · have hβlt : β < 1 := not_le.mp hβ1
      refine Or.inr ?_
      have hy₀_lt_thr : p₀.2 < levelCurve β γ (thresholdEps β γ) p₀.1 := by
        by_contra hge
        exact hp₀_not_minus (mem_regionAMinus_iff.mpr ⟨hβlt, hp₀_state, not_lt.mp hge⟩)
      have hH := strictMono_invariantH_snd (γ := γ) hβ hx₀ hy₀_lt_thr
      dsimp only at hH
      rw [invariantH_levelCurve hγ hγβ (thresholdEps β γ) hx₀] at hH
      have hH0 : invariantH β γ p₀.1 p₀.2 = invariantH β γ (γ / β) 0 + ε := by
        dsimp [ε]; ring
      linarith
  have hp₀_lc : p₀.2 = levelCurve β γ ε p₀.1 := by
    rw [← invariantH_eq_iff_eq_levelCurve_of_lt hγ hγβ hx₀]
    dsimp [ε]
    ring
  have hx₀_le_crit : p₀.1 ≤ critX β γ ε := by
    by_contra hgt
    have hlt := levelCurve_lt_sub_right hγ hγβ hreg p₀.1 ⟨not_le.mp hgt, hx₀⟩
    linarith
  have hcrit_lt1 : critX β γ ε < 1 := (critX_mem_Ico hγ hγβ hreg).2
  have hcritY_pos : 0 < critY β γ ε := by
    rw [critY_def]
    exact sub_pos.mpr (critX_gt_of_pos hγ hγβ hreg hε_pos)
  have hlim : Tendsto (fun t ↦ (sol β γ p₀ t).1) atTop (𝓝 1) :=
    (continuous_fst.tendsto _).comp
      (tendsto_above_threshold_compl_basinAs hγ hγβ ⟨hp₀_state, hp₀_not_basin⟩)
  obtain ⟨T, hT0, hT_gt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hlim (Ioi_mem_nhds hcrit_lt1))).exists
  have hivt : critX β γ ε ∈ Icc (sol β γ p₀ 0).1 (sol β γ p₀ T).1 := by
    rw [sol_zero]
    exact ⟨hx₀_le_crit, hT_gt.le⟩
  obtain ⟨tStar, htStar_icc, hxtStar⟩ := intermediate_value_Icc hT0
    (contDiff_sol β γ p₀).continuous.fst.continuousOn hivt
  dsimp only at hxtStar
  have htStar0 : 0 ≤ tStar := htStar_icc.1
  have hytStar : (sol β γ p₀ tStar).2 = critY β γ ε := by
    have hxtStar_lt1 : (sol β γ p₀ tStar).1 < 1 := hxtStar.symm ▸ hcrit_lt1
    have hlc : (sol β γ p₀ tStar).2 = levelCurve β γ ε (sol β γ p₀ tStar).1 := by
      rw [← invariantH_eq_iff_eq_levelCurve_of_lt hγ hγβ hxtStar_lt1,
        invariantH_sol_eq hβ hγ hp₀_state hx₀ tStar htStar0]
      dsimp [ε]
      ring
    rw [hlc, hxtStar, levelCurve_critX hγ hγβ (isConvexRegime_of_strict hreg)]
  have hsmono_x : StrictMonoOn (fun t ↦ (sol β γ p₀ t).1) (Ici 0) :=
    strictMonoOn_fst_of_pos hγ hp₀_state hx₀ hy₀_pos
  have huniq_t : ∀ t ≥ 0, (sol β γ p₀ t).1 = critX β γ ε → t = tStar :=
    fun t ht hxt ↦ hsmono_x.injOn ht htStar0 (hxt.trans hxtStar.symm)
  have hlt_imp : p₀.1 - γ / β < p₀.2 → 0 < tStar := by
    intro hgt
    refine lt_of_le_of_ne htStar0 fun h0 ↦ ?_
    have hx_eq : p₀.1 = critX β γ ε := by
      have h1 := hxtStar
      rw [← h0, sol_zero] at h1
      exact h1
    rw [hx_eq, levelCurve_critX hγ hγβ (isConvexRegime_of_strict hreg), critY_def] at hp₀_lc
    linarith
  have heq_imp : p₀.2 = p₀.1 - γ / β → tStar = 0 := by
    intro heq
    have hx_eq : p₀.1 = critX β γ ε := by
      rcases eq_or_lt_of_le hx₀_le_crit with h | hlt
      · exact h
      · have hgt := levelCurve_gt_sub_left hγ hγβ hreg p₀.1
          ⟨hp₀_state.1.trans hp₀_state.2.1, hlt⟩
        linarith
    exact (huniq_t 0 le_rfl (by rw [sol_zero, hx_eq])).symm
  have hanti_left : StrictAntiOn (fun t ↦ (sol β γ p₀ t).2) (Icc 0 tStar) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 tStar)
      (contDiff_sol β γ p₀).continuous.snd.continuousOn
      (f' := fun t ↦ (normField β γ (sol β γ p₀ t)).2) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_snd_comp
        (hasDerivAt_sol_of_mem_stateSet hγ hp₀_state ht.1.le)).hasDerivWithinAt.mono
        interior_subset
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have hmem := sol_mem_stateSet (β := β) hγ hp₀_state ht0
      have hyt_pos : 0 < (sol β γ p₀ t).2 := sol_snd_pos hγ hp₀_state hy₀_pos ht0
      have hxt_lt_crit : (sol β γ p₀ t).1 < critX β γ ε := by
        rw [← hxtStar]
        exact hsmono_x ht0 htStar0 ht.2
      have hxt_lt1 : (sol β γ p₀ t).1 < 1 := hxt_lt_crit.trans hcrit_lt1
      have hyt_eq : (sol β γ p₀ t).2 = levelCurve β γ ε (sol β γ p₀ t).1 := by
        rw [← invariantH_eq_iff_eq_levelCurve_of_lt hγ hγβ hxt_lt1,
          invariantH_sol_eq hβ hγ hp₀_state hx₀ t ht0]
        dsimp [ε]
        ring
      have hsub_lt : (sol β γ p₀ t).1 - γ / β < (sol β γ p₀ t).2 := by
        rw [hyt_eq]
        exact levelCurve_gt_sub_left hγ hγβ hreg (sol β γ p₀ t).1
          ⟨hmem.1.trans hmem.2.1, hxt_lt_crit⟩
      have hmul := mul_neg_of_pos_of_neg hβ (sub_neg.mpr hsub_lt)
      rw [sub_right_comm, beta_mul_sub_div hβ.ne'] at hmul
      rw [normField_snd_eq]
      exact mul_neg_of_neg_of_pos hmul hyt_pos
  have hmono_right : StrictMonoOn (fun t ↦ (sol β γ p₀ t).2) (Ici tStar) := by
    have hsol_star : sol β γ p₀ tStar = (critX β γ ε, critY β γ ε) :=
      Prod.ext hxtStar hytStar
    have hcrit_mono := strictMonoOn_snd_at_crit hγ hγβ hε_pos hreg
    intro a ha b hb hab
    change (sol β γ p₀ a).2 < (sol β γ p₀ b).2
    have ha_eq : sol β γ p₀ a = sol β γ (critX β γ ε, critY β γ ε) (a - tStar) := by
      rw [← hsol_star, ← sol_add, add_sub_cancel]
    have hb_eq : sol β γ p₀ b = sol β γ (critX β γ ε, critY β γ ε) (b - tStar) := by
      rw [← hsol_star, ← sol_add, add_sub_cancel]
    rw [ha_eq, hb_eq]
    exact hcrit_mono (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) (sub_lt_sub_right hab tStar)
  have hmin_star : IsMinOn (fun t ↦ (sol β γ p₀ t).2) (Ici 0) tStar := by
    intro t ht
    rcases le_or_gt t tStar with hle | hgt
    · exact hanti_left.antitoneOn ⟨ht, hle⟩ ⟨htStar0, le_rfl⟩ hle
    · exact hmono_right.monotoneOn le_rfl hgt.le hgt.le
  have huniq_min : ∀ t ≥ 0, IsMinOn (fun s ↦ (sol β γ p₀ s).2) (Ici 0) t → t = tStar := by
    intro t ht hmin
    rcases lt_trichotomy t tStar with hlt | rfl | hgt
    · have hlt_y := hanti_left ⟨ht, hlt.le⟩ ⟨htStar0, le_rfl⟩ hlt
      exact absurd (hmin htStar0) (not_le_of_gt hlt_y)
    · rfl
    · have hlt_y := hmono_right le_rfl hgt.le hgt
      exact absurd (hmin htStar0) (not_le_of_gt hlt_y)
  exact ⟨hε_pos, hreg, hx₀_le_crit, tStar, htStar0, hxtStar, hytStar, hlt_imp, heq_imp,
    huniq_t, huniq_min, hanti_left, hmin_star, hmono_right⟩

/-- Right-boundary behavior on `regionABar β γ` when `0 < γ < β` and `1 ≤ β`: for every `y₀`
with `1 - γ / β ≤ y₀ ≤ 1`, `(1, y₀) ∈ regionABar β γ`; if `y₀ = 1 - γ / β`, `y(t)` stays
constant at `1 - γ / β`; if `1 - γ / β < y₀`, `y(t)` is strictly decreasing on `[0, ∞)` and
converges to `1 - γ / β` as `t → +∞`. -/
theorem snd_right_boundary_of_one_le {β γ y₀ : ℝ} (hγ : 0 < γ) (hγβ : γ < β)
    (hβ1 : 1 ≤ β) (hy₀_ge : 1 - γ / β ≤ y₀) (hy₀_le : y₀ ≤ 1) :
    (1, y₀) ∈ regionABar β γ ∧
    (y₀ = 1 - γ / β → ∀ t ≥ 0, (sol β γ (1, y₀) t).2 = 1 - γ / β) ∧
    (1 - γ / β < y₀ →
      StrictAntiOn (fun t ↦ (sol β γ (1, y₀) t).2) (Ici 0) ∧
      Tendsto (fun t ↦ (sol β γ (1, y₀) t).2) atTop (𝓝 (1 - γ / β))) := by
  have hβ : 0 < β := hγ.trans hγβ
  have hyStar_pos : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ).mpr hγβ)
  have hy₀_pos : 0 < y₀ := hyStar_pos.trans_le hy₀_ge
  have hp₀_state : ((1 : ℝ), y₀) ∈ stateSet := ⟨hy₀_pos.le, hy₀_le, le_rfl⟩
  have hmem_bar : ((1 : ℝ), y₀) ∈ regionABar β γ := by
    refine mem_regionABar_iff.mpr ⟨hp₀_state, ?_, ?_, ?_⟩
    · rintro ⟨_, ⟨h1le, _⟩ | hy0⟩
      · exact absurd h1le (not_le_of_gt ((div_lt_one hβ).mpr hγβ))
      · exact absurd hy0 hy₀_pos.ne'
    · rintro ⟨_, _, hlt⟩
      linarith
    · intro hminus
      exact absurd (mem_regionAMinus_iff.mp hminus).1 (not_lt_of_ge hβ1)
  have hid : ∀ t ≥ 0, (sol β γ (1, y₀) t).2 - (1 - γ / β) =
      (y₀ - (1 - γ / β)) * Real.exp (-(∫ s in 0..t, β * (sol β γ (1, y₀) s).2)) := by
    intro t ht
    have h := affine_gap_eq_mul_exp (c := 0) hβ hγ hp₀_state
      (fun s hs ↦ by rw [sol_fst_eq_one hγ hp₀_state rfl hs, sub_self, zero_mul]) ht
    rw [sub_self, mul_zero, zero_mul, add_zero] at h
    exact h
  refine ⟨hmem_bar, fun heq t ht ↦ ?_, fun hgt ↦ ?_⟩
  · have h := hid t ht
    have h0 : (y₀ - (1 - γ / β)) *
        Real.exp (-(∫ s in 0..t, β * (sol β γ (1, y₀) s).2)) = 0 := by
      rw [heq, sub_self, zero_mul]
    exact sub_eq_zero.mp (h.trans h0)
  · have hy_gt : ∀ t ≥ 0, 1 - γ / β < (sol β γ (1, y₀) t).2 := by
      intro t ht
      have hpos : 0 < (y₀ - (1 - γ / β)) * Real.exp (-(∫ s in 0..t, β * (sol β γ (1, y₀) s).2)) :=
        mul_pos (sub_pos.mpr hgt) (Real.exp_pos _)
      linarith [hid t ht]
    have hanti : StrictAntiOn (fun t ↦ (sol β γ (1, y₀) t).2) (Ici 0) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
        (contDiff_sol β γ (1, y₀)).continuous.snd.continuousOn
        (f' := fun t ↦ (normField β γ (sol β γ (1, y₀) t)).2) ?_ ?_
      · intro t ht
        have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
        exact (hasDerivAt_snd_comp
          (hasDerivAt_sol_of_mem_stateSet hγ hp₀_state ht0)).hasDerivWithinAt.mono
          interior_subset
      · intro t ht
        have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
        have hxt1 := sol_fst_eq_one (β := β) hγ hp₀_state rfl ht0
        have hyt_gt := hy_gt t ht0
        have hyt_pos : 0 < (sol β γ (1, y₀) t).2 := hyStar_pos.trans hyt_gt
        have hmul := mul_neg_of_pos_of_neg hβ (sub_neg.mpr hyt_gt)
        rw [sub_right_comm, beta_mul_sub_div hβ.ne'] at hmul
        rw [normField_snd_eq, hxt1]
        exact mul_neg_of_neg_of_pos hmul hyt_pos
    have hlim : Tendsto (fun t ↦ (sol β γ (1, y₀) t).2) atTop (𝓝 (1 - γ / β)) := by
      have hμ : 0 < β - γ := sub_pos.mpr hγβ
      have hbound : ∀ t ≥ 0,
          |(sol β γ (1, y₀) t).2 - (1 - γ / β)| ≤ (y₀ - (1 - γ / β)) * Real.exp (-(β - γ) * t) := by
        intro t ht
        have hgap_pos : 0 < (sol β γ (1, y₀) t).2 - (1 - γ / β) := sub_pos.mpr (hy_gt t ht)
        rw [abs_of_pos hgap_pos, hid t ht]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sub_pos.mpr hgt).le
        have hcont : ContinuousOn (fun s ↦ β * (sol β γ (1, y₀) s).2) (Icc 0 t) :=
          continuousOn_const.mul (contDiff_sol β γ (1, y₀)).continuous.snd.continuousOn
        have hint := intervalIntegral.integral_mono_on ht
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ β - γ) volume 0 t)
          (hcont.intervalIntegrable_of_Icc ht) fun s hs ↦ by
            have hmul := mul_le_mul_of_nonneg_left (hy_gt s hs.1).le hβ.le
            rw [mul_sub, mul_one, mul_div_cancel₀ γ hβ.ne'] at hmul
            exact hmul
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
        linarith
      have hexp : Tendsto (fun t : ℝ ↦ (y₀ - (1 - γ / β)) * Real.exp (-(β - γ) * t))
          atTop (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ ↦ -((β - γ) * t)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hμ)
        have hlin : Tendsto (fun t : ℝ ↦ -(β - γ) * t) atTop atBot :=
          hneg.congr fun t ↦ by ring
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (y₀ - (1 - γ / β))
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_ge_atTop (0 : ℝ)).mono hbound) hexp)
    exact ⟨hanti, hlim⟩

end AdvocacyMonotonicity

/-! ## 4. Global Forward ODE Solution Formulations -/

section GlobalODESolutions

private lemma strictMonoOn_of_eqOn_Ici {f g : ℝ → ℝ}
    (heq : EqOn f g (Ici 0)) (hg : StrictMonoOn g (Ici 0)) :
    StrictMonoOn f (Ici 0) := by
  intro a ha b hb hab
  rw [heq ha, heq hb]
  exact hg ha hb hab

private lemma strictAntiOn_of_eqOn_Ici {f g : ℝ → ℝ}
    (heq : EqOn f g (Ici 0)) (hg : StrictAntiOn g (Ici 0)) :
    StrictAntiOn f (Ici 0) := by
  intro a ha b hb hab
  rw [heq ha, heq hb]
  exact hg ha hb hab

private lemma antitoneOn_of_eqOn_Ici {f g : ℝ → ℝ}
    (heq : EqOn f g (Ici 0)) (hg : AntitoneOn g (Ici 0)) :
    AntitoneOn f (Ici 0) := by
  intro a ha b hb hab
  rw [heq ha, heq hb]
  exact hg ha hb hab

private lemma tendsto_of_eqOn_Ici {α : Type*} {p q : ℝ → α} {L : Filter α}
    (heq : EqOn p q (Ici 0)) (hq : Tendsto q atTop L) :
    Tendsto p atTop L :=
  hq.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (heq ht).symm)

/-- Global forward ODE formulation of the incubation lower bound for any global forward solution
in `stateSet` starting at `(x₀, levelCurve β γ ε x₀)`. -/
theorem isGlobalForwardODESol_incubation_duration_lower_bound {β γ ε x₀ : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) (hε : 0 < ε) (hreg : IsStrictConvexRegime β γ ε)
    (hhi : critX β γ ε + Real.sqrt ε < 1)
    (hK : 0 < quadBoundConst β γ ε)
    (hquad : ∀ x ∈ Icc (critX β γ ε - Real.sqrt ε) (critX β γ ε + Real.sqrt ε),
      levelCurve β γ ε x ≤
        levelCurve β γ ε (critX β γ ε) + quadBoundConst β γ ε * (x - critX β γ ε) ^ 2)
    {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet (x₀, levelCurve β γ ε x₀) p)
    (hx₀_le : x₀ ≤ critX β γ ε - Real.sqrt ε) :
    ∃ t₁ ≥ 0, ∃ t₂ ≥ 0,
      (p t₁).1 = critX β γ ε - Real.sqrt ε ∧
      (p t₂).1 = critX β γ ε + Real.sqrt ε ∧
      (∀ t ≥ 0, (p t).1 = critX β γ ε - Real.sqrt ε → t = t₁) ∧
      (∀ t ≥ 0, (p t).1 = critX β γ ε + Real.sqrt ε → t = t₂) ∧
      t₁ < t₂ ∧
      incubationCoeff β γ ε / Real.sqrt ε ≤ t₂ - t₁ := by
  have hp₀ : (x₀, levelCurve β γ ε x₀) ∈ stateSet := hp.apply_zero ▸ hp.mem_domain le_rfl
  have heq := eq_sol_of_isGlobalForwardODESol_stateSet (β := β) hγ hp₀ hp
  obtain ⟨ht₁, hxt₁, huniq₁, ht₂, hxt₂, huniq₂, hlt⟩ :=
    existsUnique_incubation_times hγ hγβ hε hreg hhi hp₀ hx₀_le
  have hlb := incubation_duration_lower_bound hγ hγβ hε hreg hhi hK hquad hp₀ hx₀_le
  refine ⟨incubationLowerTime β γ ε x₀, ht₁, incubationUpperTime β γ ε x₀, ht₂,
    ?_, ?_, fun t ht hpt ↦ huniq₁ t ht ?_, fun t ht hpt ↦ huniq₂ t ht ?_, hlt, hlb⟩
  · rw [heq ht₁, hxt₁]
  · rw [heq ht₂, hxt₂]
  · rwa [← heq ht]
  · rwa [← heq ht]

/-- Global forward ODE formulation of strict advocacy increase in `regionAPlus β γ`. -/
theorem isGlobalForwardODESol_strictMonoOn_snd_of_mem_regionAPlus {β γ : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p)
    (hp₀ : p₀ ∈ regionAPlus β γ) :
    StrictMonoOn (fun t ↦ (p t).2) (Ici 0) :=
  strictMonoOn_of_eqOn_Ici
    (fun _ ht ↦ congrArg Prod.snd
      (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀.1 hp ht))
    (strictMonoOn_snd_of_mem_regionAPlus hγ hγβ hp₀)

/-- Global forward ODE formulation of strict advocacy decrease in
`regionAMinus β γ ∪ basinAs β γ` away from `(1, 1 - γ / β)` when `0 < p₀.2`. -/
theorem isGlobalForwardODESol_strictAntiOn_snd_of_mem_regionAMinus_union_basinAs_ne {β γ : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p)
    (hp₀ : p₀ ∈ regionAMinus β γ ∪ basinAs β γ) (hy₀ : 0 < p₀.2)
    (hne : p₀ ≠ (1, 1 - γ / β)) :
    StrictAntiOn (fun t ↦ (p t).2) (Ici 0) := by
  have hp₀_state : p₀ ∈ stateSet := hp.apply_zero ▸ hp.mem_domain le_rfl
  exact strictAntiOn_of_eqOn_Ici
    (fun _ ht ↦ congrArg Prod.snd
      (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀_state hp ht))
    (strictAntiOn_snd_of_mem_regionAMinus_union_basinAs_ne hγ hγβ hp₀ hy₀ hne)

/-- Global forward ODE formulation of advocacy monotonicity in `regionAMinus β γ ∪ basinAs β γ`. -/
theorem isGlobalForwardODESol_antitoneOn_snd_of_mem_regionAMinus_union_basinAs {β γ : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p)
    (hp₀ : p₀ ∈ regionAMinus β γ ∪ basinAs β γ) :
    AntitoneOn (fun t ↦ (p t).2) (Ici 0) := by
  have hp₀_state : p₀ ∈ stateSet := hp.apply_zero ▸ hp.mem_domain le_rfl
  exact antitoneOn_of_eqOn_Ici
    (fun _ ht ↦ congrArg Prod.snd
      (eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀_state hp ht))
    (antitoneOn_snd_of_mem_regionAMinus_union_basinAs hγ hγβ hp₀)

/-- Global forward ODE formulation of U-shaped unimodality on `regionABar β γ` with `p₀.1 < 1`. -/
theorem isGlobalForwardODESol_unimodal_snd_of_mem_regionABar_lt_one {β γ : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet p₀ p)
    (hp₀ : p₀ ∈ regionABar β γ) (hx₀ : p₀.1 < 1) :
    let ε := invariantH β γ p₀.1 p₀.2 - invariantH β γ (γ / β) 0
    0 < ε ∧ IsStrictConvexRegime β γ ε ∧ p₀.1 ≤ critX β γ ε ∧
      ∃ tStar ≥ 0,
        (p tStar).1 = critX β γ ε ∧
        (p tStar).2 = critY β γ ε ∧
        StrictAntiOn (fun t ↦ (p t).2) (Icc 0 tStar) ∧
        IsMinOn (fun t ↦ (p t).2) (Ici 0) tStar ∧
        StrictMonoOn (fun t ↦ (p t).2) (Ici tStar) := by
  have heq := eq_sol_of_isGlobalForwardODESol_stateSet (β := β) hγ hp₀.1 hp
  obtain ⟨hε, hreg, hx_le, tStar, htStar, hxt, hyt, _, _, _, _, hanti, hmin, hmono⟩ :=
    unimodal_snd_of_mem_regionABar_lt_one hγ hγβ hp₀ hx₀
  refine ⟨hε, hreg, hx_le, tStar, htStar, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq htStar, hxt]
  · rw [heq htStar, hyt]
  · intro a ha b hb hab
    change (p b).2 < (p a).2
    rw [heq ha.1, heq hb.1]
    exact hanti ha hb hab
  · intro t ht
    change (p tStar).2 ≤ (p t).2
    rw [heq htStar, heq ht]
    exact hmin ht
  · intro a ha b hb hab
    change (p a).2 < (p b).2
    rw [heq (htStar.trans ha), heq (htStar.trans hb)]
    exact hmono ha hb hab

/-- Global forward ODE formulation of right-boundary behavior on `regionABar β γ` when `1 ≤ β`. -/
theorem isGlobalForwardODESol_snd_right_boundary_of_one_le {β γ y₀ : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ1 : 1 ≤ β) (hy₀_ge : 1 - γ / β ≤ y₀) (hy₀_le : y₀ ≤ 1)
    {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (normField β γ) stateSet (1, y₀) p) :
    (y₀ = 1 - γ / β → ∀ t ≥ 0, (p t).2 = 1 - γ / β) ∧
    (1 - γ / β < y₀ →
      StrictAntiOn (fun t ↦ (p t).2) (Ici 0) ∧
      Tendsto (fun t ↦ (p t).2) atTop (𝓝 (1 - γ / β))) := by
  obtain ⟨hmem, hconst, hrest⟩ := snd_right_boundary_of_one_le hγ hγβ hβ1 hy₀_ge hy₀_le
  have heq := eq_sol_of_isGlobalForwardODESol_stateSet (β := β) hγ hmem.1 hp
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ?_⟩
  · rw [heq ht]
    exact hconst h t ht
  · exact ⟨strictAntiOn_of_eqOn_Ici (fun _ ht ↦ congrArg Prod.snd (heq ht)) (hrest h).1,
      tendsto_of_eqOn_Ici (fun _ ht ↦ congrArg Prod.snd (heq ht)) (hrest h).2⟩

end GlobalODESolutions

end Papers.arxiv_2607_25586

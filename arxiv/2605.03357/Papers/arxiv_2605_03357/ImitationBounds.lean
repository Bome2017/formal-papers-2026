module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht, Mathieu Laurière,
   "Population-Aware Imitation Learning in Mean-field Games with Common Noise", arXiv:2605.03357
   (v2), https://arxiv.org/abs/2605.03357v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03357.Inequalities

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imitation Learning Bounds, Relative Metrics, and Fictitious Play Aggregate Mean Field

Formalizes Section 3 (`\label{sec:il-results}`, Theorems `\label{theorem:BC_LPge0}` through
`\label{theorem:ADV_LPge0_reward}` and Remarks), Appendix A.2 theorem proofs, and Subsections
4.3–4.4 of Grégoire
Lambrecht and Mathieu Laurière, *Population-Aware Imitation Learning in Mean-field Games with
Common Noise* (`arXiv:2605.03357v2`), verified under standard Lean axioms:

- **Exploitability bounds (Section 3, Question 1)**: `theorem_BC_exploitability` (with `0 < LP +
  LE`), `theorem_ADV_exploitability`, `isEpsNashEquilibrium_of_bcDivergence`,
  `isEpsNashEquilibrium_of_advDivergence`, the population-independent `LE = 0` specializations
  `exploitability_bc_populationIndependent` and `exploitability_adv_populationIndependent`, and
  the `LP = 0, LE = 0` specializations `exploitability_bc_zero_lipschitz` and
  `exploitability_adv_zero_lipschitz`.
- **Performance-gap bounds (Section 3, Question 2)**: `theorem_BC_value_gap` (requiring no
  Lipschitz assumptions) and `theorem_ADV_value_gap` (requiring kernel Lipschitzness `LP`, without
  reward Lipschitzness).
- **Relative evaluation metrics (Subsection 4.3)**: `relRewardGap`, `relExploitability`, and their
  BC and ADV upper bounds `abs_relRewardGap_le_bc`, `abs_relRewardGap_le_adv`,
  `relExploitability_le_bc`, and `relExploitability_le_adv` under `value M πE πE ≠ 0`.
- **Population-unaware (vanilla) policies and Fictitious Play aggregate mean field (Subsection
  4.4)**: `IsPopulationUnawarePolicy`, `mkVanillaPolicy`, `isPointwiseLipschitz_zero_of_unaware`,
  `aggregateMeanField`, `aggregateAgentMeanField`, `aggregateStateActionLaw`, `aggregateValue`,
  and `aggregateBestResponses`.

## Main declarations

- `theorem_BC_exploitability`, `isEpsNashEquilibrium_of_bcDivergence`,
  `theorem_ADV_exploitability`, `isEpsNashEquilibrium_of_advDivergence`.
- `exploitability_bc_populationIndependent`, `exploitability_adv_populationIndependent`,
  `exploitability_bc_zero_lipschitz`, `exploitability_adv_zero_lipschitz`.
- `theorem_BC_value_gap`, `theorem_ADV_value_gap`.
- `relRewardGap`, `relExploitability`, `abs_relRewardGap_le_bc`, `abs_relRewardGap_le_adv`,
  `relExploitability_le_bc`, `relExploitability_le_adv`.
- `IsPopulationUnawarePolicy`, `mkVanillaPolicy`, `isPointwiseLipschitz_zero_of_unaware`.
- `aggregateMeanField`, `aggregateAgentMeanField`, `aggregateStateActionLaw`, `aggregateValue`,
  `aggregateValue_zero`, `aggregateBestResponses`.

## Source correspondence

Corresponds to `Arxiv_v2.tex` (`arXiv:2605.03357v2`):
- Section 3 `\label{sec:il-results}` (lines 356–433): Theorems `\label{theorem:BC_LPge0}`
  (362–372), `\label{theorem:ADV_LPge0}` (374–385), Remarks (387–393), Theorems
  `\label{theorem:BC_LPge0_reward}` (396–404) and `\label{theorem:ADV_LPge0_reward}` (406–417),
  and Remark (420–422), plus Appendix A.2 theorem proofs (lines 1247–1279).
- Section 4.3 (lines 481–482): `relRewardGap`, `relExploitability`.
- Section 4.4 `\label{subsection:nash_equilibrium_cn}` (lines 489–559)
  and vanilla policies (lines 444, 1400–1408).

## Formalization Notes

None for the results formalized in this file (note `0 < LP + LE` in `theorem_BC_exploitability`
excludes the zero-denominator regime `LP = 0, LE = 0`, handled separately by
`exploitability_bc_zero_lipschitz`).
-/

public section

namespace Papers.arxiv_2605_03357

open Convexity MeasureTheory

private lemma measurable_weights_apply {S : Type*} (s : S) :
    Measurable fun p : StdSimplex ℝ S ↦ p.weights s :=
  (measurable_pi_apply s).comp StdSimplex.measurable_toFun_comp_weights

private lemma measurable_stdSimplex_iff {S Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → StdSimplex ℝ S} :
    Measurable f ↔ ∀ s : S, Measurable fun ω ↦ (f ω).weights s := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights, measurable_pi_iff]

section Section3Bounds

variable {X A E0 : Type*} [Fintype X] [Fintype A]
  [TopologicalSpace E0] [PolishSpace E0] [MeasurableSpace E0] [BorelSpace E0]

private lemma integrable_pop_dist (M : CommonNoiseMFG X A E0)
    (π₁ π₂ : Policy X A M.H) (n : Fin M.H) :
    Integrable (fun ω ↦ simplexL1Dist (popMeanField M π₁ n ω) (popMeanField M π₂ n ω))
      (noiseMeasure M) :=
  integrable_of_bounded_noiseMeasure M
    (measurable_simplexL1Dist (measurable_popMeanField M π₁ n) (measurable_popMeanField M π₂ n))
    (C := 2) fun _ ↦
      (abs_of_nonneg (simplexL1Dist_nonneg _ _)).trans_le (simplexL1Dist_le_two _ _)

/-! ### Section 3: Exploitability Bounds (Theorems 3.1–3.2 and Remarks 3.3–3.4) -/

private lemma exploitability_le_of_integral_bounds (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H}
    {Lr LE rmax Bpop Bmu Bag : ℝ}
    (hLr : IsRewardLipschitz M Lr) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols LE π)
    (hpop : ∫ ω, ∑ n : Fin M.H,
      simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω) ∂noiseMeasure M ≤ Bpop)
    (hmu : ∫ ω, ∑ n : Fin M.H,
      simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE πA n ω)
        ∂noiseMeasure M ≤ Bmu)
    (hag : ∀ π1 ∈ pols, ∫ ω, ∑ n : Fin M.H,
      simplexL1Dist (agentMeanField M πA π1 n ω) (agentMeanField M πE π1 n ω)
        ∂noiseMeasure M ≤ Bag) :
    exploitability M pols πA ≤
      2 * (Lr + LE * rmax) * Bpop + rmax * (Bmu + Bag + Bag) := by
  refine exploitability_le_of_forall_le M ⟨πA, hπA⟩ fun π1 hπ1 ↦ ?_
  have hLip1 := hpols π1 hπ1
  have hLipA := hpols πA hπA
  have hLr0 : 0 ≤ Lr := ((isRewardLipschitz_iff M).mp hLr).1
  have hLE0 : 0 ≤ LE := ((isMeanFieldLipschitzPolicy_def M pols LE πA).mp hLipA).1
  have hrmax0 : 0 ≤ rmax := ((isRewardBounded_def M pols rmax).mp hrmax).1.le
  have hA3 := lemma_A3_lipschitz M hLr hrmax hNE hπ1 hπA hLip1 hLipA
  have h1 := mul_le_mul_of_nonneg_left hpop (by positivity : 0 ≤ 2 * (Lr + LE * rmax))
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hmu (hag π1 hπ1)) (hag πA hπA)) hrmax0
  exact hA3.trans (add_le_add h1 h2)

/-- Behavioral Cloning exploitability bound for a candidate policy `πA ∈ pols` relative to a Nash
equilibrium expert `πE`, under `0 < LP + LE`, `IsMeanFieldLipschitzMFG M Lr LP`,
`IsRewardBounded M pols rmax`, and uniform `LE`-Lipschitzness on `pols`. -/
theorem theorem_BC_exploitability (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr LP LE rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr LP) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols LE π) (hpos : 0 < LP + LE) :
    exploitability M pols πA ≤
      bcDivergence M πE πA *
        (rmax * (M.H : ℝ) ^ 2 +
          2 * ((1 + LP + LE) ^ M.H / (LP + LE) ^ 2) * (Lr + rmax * (LE + 1))) := by
  have ⟨hLr, hLP⟩ := (isMeanFieldLipschitzMFG_iff M).mp hMFG
  have hπE : πE ∈ pols := ((isNashEquilibrium_iff M pols).mp hNE).1
  have hpop := lemma_A4_bc M hLP hπE hπA (hpols πA hπA) (by linarith : 0 < LE + LP)
  rw [add_right_comm 1 LE LP, add_comm LE LP] at hpop
  have h := exploitability_le_of_integral_bounds M hLr hrmax hNE hπA hpols hpop
    (lemma_A2_mu M πE πA)
    fun π1 hπ1 ↦ lemma_A5_bc M hLP hπE hπA hπ1 (hpols π1 hπ1) (hpols πA hπA) hpos
  refine h.trans_eq ?_
  rw [add_right_comm 1 LE LP]
  ring

/-- Every policy `πA ∈ pols` is an `ε`-Nash equilibrium with `ε` given by the Behavioral Cloning
exploitability bound (`theorem_BC_exploitability`). -/
theorem isEpsNashEquilibrium_of_bcDivergence (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr LP LE rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr LP) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols LE π) (hpos : 0 < LP + LE) :
    IsEpsNashEquilibrium M pols
      (bcDivergence M πE πA *
        (rmax * (M.H : ℝ) ^ 2 +
          2 * ((1 + LP + LE) ^ M.H / (LP + LE) ^ 2) * (Lr + rmax * (LE + 1))))
      πA :=
  (isEpsNashEquilibrium_iff M pols).mpr
    ⟨hπA, theorem_BC_exploitability M hMFG hrmax hNE hπA hpols hpos⟩

/-- Adversarial imitation exploitability bound for a candidate policy `πA ∈ pols` relative to a
Nash equilibrium expert `πE` under `IsMeanFieldLipschitzMFG M Lr LP`,
`IsRewardBounded M pols rmax`, and uniform `LE`-Lipschitzness on `pols`, polynomial in `M.H`. -/
theorem theorem_ADV_exploitability (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr LP LE rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr LP) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols LE π) :
    exploitability M pols πA ≤
      advDivergence M πE πA *
        ((M.H : ℝ) * (2 * Lr + 3 * LE * rmax + rmax) +
          3 * rmax * (M.H : ℝ) ^ 2 * (LE + LP)) := by
  have ⟨hLr, hLP⟩ := (isMeanFieldLipschitzMFG_iff M).mp hMFG
  have hπE : πE ∈ pols := ((isNashEquilibrium_iff M pols).mp hNE).1
  have hpop :
      ∫ ω, ∑ n : Fin M.H, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω)
          ∂noiseMeasure M ≤
        (M.H : ℝ) * advDivergence M πE πA := by
    rw [integral_finsetSum Finset.univ fun n _ ↦ integrable_pop_dist M πA πE n]
    calc ∑ n : Fin M.H,
          ∫ ω, simplexL1Dist (popMeanField M πA n ω) (popMeanField M πE n ω) ∂noiseMeasure M
        ≤ ∑ _n : Fin M.H, advDivergence M πE πA :=
          Finset.sum_le_sum fun n _ ↦ lemma_A4_adv M πE πA n
      _ = (M.H : ℝ) * advDivergence M πE πA := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmu :
      ∫ ω, ∑ n : Fin M.H,
          simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE πA n ω)
          ∂noiseMeasure M ≤
        advDivergence M πE πA * ((M.H : ℝ) * (LE + 1) + (M.H : ℝ) ^ 2 * (LP + LE)) := by
    simpa only [simplexL1Dist_comm (popStateActionLaw M πE _ _)] using
      lemma_A6_full M hLP hπE hπA (hpols πA hπA)
  have h := exploitability_le_of_integral_bounds M hLr hrmax hNE hπA hpols hpop hmu
    fun π1 hπ1 ↦ lemma_A5_adv M hLP hπE hπA hπ1 (hpols π1 hπ1)
  exact h.trans_eq (by ring)

/-- Every policy `πA ∈ pols` is an `ε`-Nash equilibrium with `ε` given by the Adversarial
exploitability bound (`theorem_ADV_exploitability`). -/
theorem isEpsNashEquilibrium_of_advDivergence (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr LP LE rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr LP) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols LE π) :
    IsEpsNashEquilibrium M pols
      (advDivergence M πE πA *
        ((M.H : ℝ) * (2 * Lr + 3 * LE * rmax + rmax) +
          3 * rmax * (M.H : ℝ) ^ 2 * (LE + LP)))
      πA :=
  (isEpsNashEquilibrium_iff M pols).mpr
    ⟨hπA, theorem_ADV_exploitability M hMFG hrmax hNE hπA hpols⟩

/-- Behavioral Cloning exploitability bound specialized to population-independent policies
(`LE = 0`) when `0 < LP` under `IsRewardBounded M pols rmax`. -/
theorem exploitability_bc_populationIndependent (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr LP rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr LP) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols 0 π) (hLP : 0 < LP) :
    exploitability M pols πA ≤
      bcDivergence M πE πA *
        (rmax * (M.H : ℝ) ^ 2 + 2 * ((1 + LP) ^ M.H / LP ^ 2) * (Lr + rmax)) := by
  have h := theorem_BC_exploitability M hMFG hrmax hNE hπA hpols (by linarith : 0 < LP + 0)
  simpa using h

/-- Adversarial imitation exploitability bound specialized to population-independent policies
(`LE = 0`) under `IsRewardBounded M pols rmax`. -/
theorem exploitability_adv_populationIndependent (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr LP rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr LP) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols 0 π) :
    exploitability M pols πA ≤
      advDivergence M πE πA *
        ((M.H : ℝ) * (2 * Lr + rmax) + 3 * rmax * (M.H : ℝ) ^ 2 * LP) := by
  have h := theorem_ADV_exploitability M hMFG hrmax hNE hπA hpols
  simpa using h

/-- Quadratic Behavioral Cloning exploitability bound when both the transition kernel and policies
are population-independent (`LP = 0` and `LE = 0`) under `IsRewardBounded M pols rmax`. -/
theorem exploitability_bc_zero_lipschitz (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr 0) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols 0 π) :
    exploitability M pols πA ≤
      bcDivergence M πE πA * ((M.H : ℝ) ^ 2 * (2 * Lr + rmax)) := by
  have ⟨hLr, hLP⟩ := (isMeanFieldLipschitzMFG_iff M).mp hMFG
  have hπE : πE ∈ pols := ((isNashEquilibrium_iff M pols).mp hNE).1
  have h := exploitability_le_of_integral_bounds M hLr hrmax hNE hπA hpols
    (lemma_A4_bc_zero M hLP hπE hπA (hpols πA hπA))
    (lemma_A2_mu M πE πA)
    fun π1 hπ1 ↦ (lemma_A5_bc_zero M hLP hπE hπA hπ1 (hpols π1 hπ1)).le
  exact h.trans_eq (by ring)

/-- Linear Adversarial imitation exploitability bound when both the transition kernel and policies
are population-independent (`LP = 0` and `LE = 0`) under `IsRewardBounded M pols rmax`. -/
theorem exploitability_adv_zero_lipschitz (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr 0) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols 0 π) :
    exploitability M pols πA ≤
      advDivergence M πE πA * ((M.H : ℝ) * (2 * Lr + rmax)) := by
  have h := theorem_ADV_exploitability M hMFG hrmax hNE hπA hpols
  simpa using h

/-! ### Section 3: Performance-Gap Bounds (Theorems 3.5–3.6 and Remark 3.7) -/

/-- Behavioral Cloning value-gap bound against the expert population under
`IsRewardBounded M pols rmax` alone (with `πE ∈ pols`), requiring no Lipschitz assumptions on `r`,
`P`, or policies. -/
theorem theorem_BC_value_gap (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {rmax : ℝ}
    (hrmax : IsRewardBounded M pols rmax) (hπE : πE ∈ pols) :
    |value M πE πE - value M πA πE| ≤ (M.H : ℝ) ^ 2 * bcDivergence M πE πA * rmax := by
  have hrmax0 : 0 ≤ rmax := ((isRewardBounded_def M pols rmax).mp hrmax).1.le
  have hval := abs_value_sub_expert_le_stateActionLaw M hrmax hπE πA
  have hmu := mul_le_mul_of_nonneg_left (lemma_A2_mu M πE πA) hrmax0
  exact (hval.trans hmu).trans_eq (by ring)

/-- Adversarial value-gap bound against the expert population under `IsRewardBounded M pols rmax`
and `πE ∈ pols`, requiring kernel Lipschitzness `LP` and policy Lipschitzness `LE` without reward
Lipschitzness. -/
theorem theorem_ADV_value_gap (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {LP LE rmax : ℝ}
    (hLP : IsKernelLipschitz M LP) (hrmax : IsRewardBounded M pols rmax)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) :
    |value M πE πE - value M πA πE| ≤
      rmax * advDivergence M πE πA * ((M.H : ℝ) * (LE + 1) + (M.H : ℝ) ^ 2 * (LP + LE)) := by
  have hrmax0 : 0 ≤ rmax := ((isRewardBounded_def M pols rmax).mp hrmax).1.le
  have hval := abs_value_sub_expert_le_stateActionLaw M hrmax hπE πA
  have hmu :
      ∫ ω, ∑ n : Fin M.H,
          simplexL1Dist (popStateActionLaw M πE n ω) (stateActionLaw M πE πA n ω)
          ∂noiseMeasure M ≤
        advDivergence M πE πA * ((M.H : ℝ) * (LE + 1) + (M.H : ℝ) ^ 2 * (LP + LE)) := by
    simpa only [simplexL1Dist_comm (popStateActionLaw M πE _ _)] using
      lemma_A6_full M hLP hπE hπA hLipA
  exact (hval.trans (mul_le_mul_of_nonneg_left hmu hrmax0)).trans_eq (by ring)

/-! ### Section 4.3: Relative Reward Gap and Relative Exploitability -/

/-- Normalized reward gap relative to expert self-value:
$\mathcal{V}(\pi^A, \pi^E) = (V(\pi^A, \pi^E) - V(\pi^E, \pi^E)) / |V(\pi^E, \pi^E)|$. -/
noncomputable def relRewardGap (M : CommonNoiseMFG X A E0) (πA πE : Policy X A M.H) : ℝ :=
  (value M πA πE - value M πE πE) / |value M πE πE|

lemma relRewardGap_def (M : CommonNoiseMFG X A E0) (πA πE : Policy X A M.H) :
    relRewardGap M πA πE = (value M πA πE - value M πE πE) / |value M πE πE| := by rfl

/-- Normalized exploitability relative to expert self-value:
$\mathcal{E}(\pi^A, \pi^E) = \mathcal{E}(\pi^A) / |V(\pi^E, \pi^E)|$. -/
noncomputable def relExploitability (M : CommonNoiseMFG X A E0)
    (pols : Set (Policy X A M.H)) (πA πE : Policy X A M.H) : ℝ :=
  exploitability M pols πA / |value M πE πE|

lemma relExploitability_def (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (πA πE : Policy X A M.H) :
    relExploitability M pols πA πE = exploitability M pols πA / |value M πE πE| := by rfl

/-- Relative reward-gap bound in terms of Behavioral Cloning divergence when
`IsRewardBounded M pols rmax`, `πE ∈ pols`, and `value M πE πE ≠ 0`. -/
theorem abs_relRewardGap_le_bc (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {rmax : ℝ}
    (hrmax : IsRewardBounded M pols rmax) (hπE : πE ∈ pols) (hV : value M πE πE ≠ 0) :
    |relRewardGap M πA πE| ≤
      ((M.H : ℝ) ^ 2 * bcDivergence M πE πA * rmax) / |value M πE πE| := by
  have hVpos : 0 < |value M πE πE| := abs_pos.mpr hV
  rw [relRewardGap_def, abs_div, abs_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (theorem_BC_value_gap M hrmax hπE) hVpos.le

/-- Relative reward-gap bound in terms of Adversarial divergence when
`IsRewardBounded M pols rmax`, `πE, πA ∈ pols`, and `value M πE πE ≠ 0`. -/
theorem abs_relRewardGap_le_adv (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {LP LE rmax : ℝ}
    (hLP : IsKernelLipschitz M LP) (hrmax : IsRewardBounded M pols rmax)
    (hπE : πE ∈ pols) (hπA : πA ∈ pols)
    (hLipA : IsMeanFieldLipschitzPolicy M pols LE πA) (hV : value M πE πE ≠ 0) :
    |relRewardGap M πA πE| ≤
      (rmax * advDivergence M πE πA * ((M.H : ℝ) * (LE + 1) + (M.H : ℝ) ^ 2 * (LP + LE))) /
        |value M πE πE| := by
  have hVpos : 0 < |value M πE πE| := abs_pos.mpr hV
  rw [relRewardGap_def, abs_div, abs_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (theorem_ADV_value_gap M hLP hrmax hπE hπA hLipA) hVpos.le

/-- Relative exploitability bound in terms of Behavioral Cloning divergence when `0 < LP + LE`,
`IsRewardBounded M pols rmax`, and `value M πE πE ≠ 0`. -/
theorem relExploitability_le_bc (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr LP LE rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr LP) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols LE π)
    (hpos : 0 < LP + LE) (hV : value M πE πE ≠ 0) :
    relExploitability M pols πA πE ≤
      (bcDivergence M πE πA *
        (rmax * (M.H : ℝ) ^ 2 +
          2 * ((1 + LP + LE) ^ M.H / (LP + LE) ^ 2) * (Lr + rmax * (LE + 1)))) /
        |value M πE πE| := by
  have hVpos : 0 < |value M πE πE| := abs_pos.mpr hV
  rw [relExploitability_def]
  exact div_le_div_of_nonneg_right
    (theorem_BC_exploitability M hMFG hrmax hNE hπA hpols hpos) hVpos.le

/-- Relative exploitability bound in terms of Adversarial divergence under
`IsRewardBounded M pols rmax` when `value M πE πE ≠ 0`. -/
theorem relExploitability_le_adv (M : CommonNoiseMFG X A E0)
    {pols : Set (Policy X A M.H)} {πE πA : Policy X A M.H} {Lr LP LE rmax : ℝ}
    (hMFG : IsMeanFieldLipschitzMFG M Lr LP) (hrmax : IsRewardBounded M pols rmax)
    (hNE : IsNashEquilibrium M pols πE) (hπA : πA ∈ pols)
    (hpols : ∀ π ∈ pols, IsMeanFieldLipschitzPolicy M pols LE π) (hV : value M πE πE ≠ 0) :
    relExploitability M pols πA πE ≤
      (advDivergence M πE πA *
        ((M.H : ℝ) * (2 * Lr + 3 * LE * rmax + rmax) +
          3 * rmax * (M.H : ℝ) ^ 2 * (LE + LP))) /
        |value M πE πE| := by
  have hVpos : 0 < |value M πE πE| := abs_pos.mpr hV
  rw [relExploitability_def]
  exact div_le_div_of_nonneg_right
    (theorem_ADV_exploitability M hMFG hrmax hNE hπA hpols) hVpos.le

end Section3Bounds

/-! ### Section 4.4: Population-Unaware (Vanilla) Policies -/

section VanillaPolicies

variable {X A : Type*} [Fintype X] [Fintype A]

/-- A policy is population-unaware (vanilla) if its action distribution
$\pi_n(\cdot \mid x, \rho)$ does not depend on the mean-field distribution $\rho$. -/
def IsPopulationUnawarePolicy {H : ℕ} (π : Policy X A H) : Prop :=
  ∀ (n : Fin H) (x : X) (ρ₁ ρ₂ : StdSimplex ℝ X), π n x ρ₁ = π n x ρ₂

lemma isPopulationUnawarePolicy_def {H : ℕ} (π : Policy X A H) :
    IsPopulationUnawarePolicy π =
      (∀ (n : Fin H) (x : X) (ρ₁ ρ₂ : StdSimplex ℝ X), π n x ρ₁ = π n x ρ₂) := by rfl

@[simp, grind =]
theorem isPopulationUnawarePolicy_iff {H : ℕ} {π : Policy X A H} :
    IsPopulationUnawarePolicy π ↔
      ∀ (n : Fin H) (x : X) (ρ₁ ρ₂ : StdSimplex ℝ X), π n x ρ₁ = π n x ρ₂ := by rfl

/-- Embed a state-only (population-unaware) policy `πv : Fin H → X → StdSimplex ℝ A` into the
population-aware policy space `Policy X A H`. -/
def mkVanillaPolicy {H : ℕ} (πv : Fin H → X → StdSimplex ℝ A) : Policy X A H :=
  fun n ↦ ⟨fun x _ ↦ πv n x, fun _ ↦ measurable_const⟩

lemma mkVanillaPolicy_def {H : ℕ} (πv : Fin H → X → StdSimplex ℝ A) :
    mkVanillaPolicy πv = fun n ↦ ⟨fun x _ ↦ πv n x, fun _ ↦ measurable_const⟩ := by rfl

@[simp, grind =]
theorem mkVanillaPolicy_apply {H : ℕ} (πv : Fin H → X → StdSimplex ℝ A)
    (n : Fin H) (x : X) (ρ : StdSimplex ℝ X) :
    mkVanillaPolicy πv n x ρ = πv n x := by rfl

/-- Every policy constructed via `mkVanillaPolicy` is population-unaware. -/
theorem isPopulationUnaware_mkVanillaPolicy {H : ℕ} (πv : Fin H → X → StdSimplex ℝ A) :
    IsPopulationUnawarePolicy (mkVanillaPolicy πv) := by
  rw [isPopulationUnawarePolicy_iff]
  intro n x ρ₁ ρ₂
  simp

/-- Every population-unaware policy is pointwise `0`-Lipschitz in the mean field. -/
theorem isPointwiseLipschitz_zero_of_unaware {H : ℕ} {π : Policy X A H}
    (hπ : IsPopulationUnawarePolicy π) :
    IsPointwiseLipschitzPolicy 0 π := by
  rw [isPopulationUnawarePolicy_iff] at hπ
  rw [isPointwiseLipschitzPolicy_def]
  refine ⟨le_rfl, fun n x ρ₁ ρ₂ ↦ ?_⟩
  rw [hπ n x ρ₁ ρ₂, simplexL1Dist_self, zero_mul]

/-- Every population-unaware policy is mean-field `0`-Lipschitz over any policy set `pols`. -/
theorem isMeanFieldLipschitz_zero_of_unaware {E0 : Type*}
    [TopologicalSpace E0] [PolishSpace E0] [MeasurableSpace E0] [BorelSpace E0]
    {M : CommonNoiseMFG X A E0} {pols : Set (Policy X A M.H)} {π : Policy X A M.H}
    (hπ : IsPopulationUnawarePolicy π) :
    IsMeanFieldLipschitzPolicy M pols 0 π :=
  (isPointwiseLipschitz_zero_of_unaware hπ).isMeanFieldLipschitzPolicy

end VanillaPolicies

/-! ### Section 4.4: Generalized Fictitious Play Aggregate Mean Field -/

section FictitiousPlay

variable {X A E0 : Type*} [Fintype X] [Fintype A]
  [TopologicalSpace E0] [PolishSpace E0] [MeasurableSpace E0] [BorelSpace E0]

private lemma aggregateMeanField_weights_nonneg (M : CommonNoiseMFG X A E0) {k : ℕ}
    (πs : Fin (k + 1) → Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) (x : X) :
    0 ≤ ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (popMeanField M (πs i) n ω).weights x :=
  mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun i _ ↦ (popMeanField M (πs i) n ω).weights_nonneg x)

private lemma aggregateMeanField_weights_sum (M : CommonNoiseMFG X A E0) {k : ℕ}
    (πs : Fin (k + 1) → Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) :
    (∑ x : X, ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (popMeanField M (πs i) n ω).weights x) =
      1 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [StdSimplex.total_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact inv_mul_cancel₀ (by positivity)

/-- Generalized Fictitious Play aggregate mean-field distribution
$\bar{\rho}^k_n(\varepsilon^0_{1:n}) = \frac{1}{k+1} \sum_{i=0}^k
\rho^{\pi^i}_n(\varepsilon^0_{1:n})$. -/
noncomputable def aggregateMeanField (M : CommonNoiseMFG X A E0) {k : ℕ}
    (πs : Fin (k + 1) → Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) :
    StdSimplex ℝ X :=
  mkStdSimplex
    (fun x ↦ ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (popMeanField M (πs i) n ω).weights x)
    (aggregateMeanField_weights_nonneg M πs n ω)
    (aggregateMeanField_weights_sum M πs n ω)

@[simp, grind =]
theorem weights_aggregateMeanField (M : CommonNoiseMFG X A E0) {k : ℕ}
    (πs : Fin (k + 1) → Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) (x : X) :
    (aggregateMeanField M πs n ω).weights x =
      ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (popMeanField M (πs i) n ω).weights x :=
  weights_mkStdSimplex _ _ _ x

/-- Measurability of `aggregateMeanField M πs n` with respect to common-noise trajectories. -/
theorem measurable_aggregateMeanField (M : CommonNoiseMFG X A E0) {k : ℕ}
    (πs : Fin (k + 1) → Policy X A M.H) (n : Fin M.H) :
    Measurable (aggregateMeanField M πs n) := by
  rw [measurable_stdSimplex_iff]
  intro x
  simp only [weights_aggregateMeanField]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_weights_apply x).comp (measurable_popMeanField M (πs i) n)).const_mul _

/-- At initial time `n = 0`, the aggregate mean field equals `M.ρ0`. -/
@[simp, grind =]
theorem aggregateMeanField_zero (M : CommonNoiseMFG X A E0) {k : ℕ}
    (πs : Fin (k + 1) → Policy X A M.H) (ω : NoiseTrajectory M) :
    aggregateMeanField M πs ⟨0, M.hH⟩ ω = M.ρ0 := by
  refine StdSimplex.ext (Finsupp.ext fun x ↦ ?_)
  rw [weights_aggregateMeanField]
  simp only [popMeanField_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- For a single policy `![π₀]`, the aggregate mean field agrees with `popMeanField M π₀`. -/
theorem aggregateMeanField_singleton (M : CommonNoiseMFG X A E0)
    (π₀ : Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) :
    aggregateMeanField M ![π₀] n ω = popMeanField M π₀ n ω := by
  refine StdSimplex.ext (Finsupp.ext fun x ↦ ?_)
  simp [weights_aggregateMeanField]

private noncomputable def aggregateAgentMeanFieldAux (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H) (ω : NoiseTrajectory M) :
    (n : ℕ) → n < M.H → StdSimplex ℝ X
  | 0, _ => M.ρ0
  | n + 1, hn =>
    meanFieldStep M ⟨n, Nat.lt_of_succ_lt hn⟩
      (aggregateAgentMeanFieldAux M π πs ω n (Nat.lt_of_succ_lt hn)) π
      (aggregateMeanField M πs ⟨n, Nat.lt_of_succ_lt hn⟩ ω)
      (ω ⟨n, Nat.lt_sub_of_add_lt hn⟩)

/-- Single-agent state distribution at step `n` for policy `π` responding to the aggregate
mean-field sequence `aggregateMeanField M πs`. -/
noncomputable def aggregateAgentMeanField (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) : StdSimplex ℝ X :=
  aggregateAgentMeanFieldAux M π πs ω n.1 n.2

@[simp, grind =]
theorem aggregateAgentMeanField_zero (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H) (ω : NoiseTrajectory M) :
    aggregateAgentMeanField M π πs ⟨0, M.hH⟩ ω = M.ρ0 := by rfl

@[simp, grind =]
theorem aggregateAgentMeanField_succ (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H)
    (n : ℕ) (hn : n + 1 < M.H) (ω : NoiseTrajectory M) :
    aggregateAgentMeanField M π πs ⟨n + 1, hn⟩ ω =
      meanFieldStep M ⟨n, Nat.lt_of_succ_lt hn⟩
        (aggregateAgentMeanField M π πs ⟨n, Nat.lt_of_succ_lt hn⟩ ω) π
        (aggregateMeanField M πs ⟨n, Nat.lt_of_succ_lt hn⟩ ω)
        (ω ⟨n, Nat.lt_sub_of_add_lt hn⟩) := by rfl

/-- Measurability of `aggregateAgentMeanField M π πs n` in common-noise trajectories. -/
theorem measurable_aggregateAgentMeanField (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H) (n : Fin M.H) :
    Measurable (aggregateAgentMeanField M π πs n) := by
  rcases n with ⟨m, hm⟩
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact measurable_meanFieldStep M ⟨m, Nat.lt_of_succ_lt hm⟩ π
      (ih (Nat.lt_of_succ_lt hm))
      (measurable_aggregateMeanField M πs ⟨m, Nat.lt_of_succ_lt hm⟩)
      (measurable_pi_apply (⟨m, Nat.lt_sub_of_add_lt hm⟩ : Fin (M.H - 1)))

/-- For a single policy `![π₀]`, `aggregateAgentMeanField M π ![π₀]` reduces to
`agentMeanField M π₀ π`. -/
theorem aggregateAgentMeanField_singleton (M : CommonNoiseMFG X A E0)
    (π π₀ : Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) :
    aggregateAgentMeanField M π ![π₀] n ω = agentMeanField M π₀ π n ω := by
  rcases n with ⟨m, hm⟩
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [aggregateAgentMeanField_succ, agentMeanField_succ,
      ih (Nat.lt_of_succ_lt hm), aggregateMeanField_singleton]

private lemma aggregateStateActionLaw_weights_nonneg (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) (p : X × A) :
    0 ≤ (aggregateAgentMeanField M π πs n ω).weights p.1 *
      (π n p.1 (aggregateMeanField M πs n ω)).weights p.2 :=
  mul_nonneg ((aggregateAgentMeanField M π πs n ω).weights_nonneg p.1)
    ((π n p.1 (aggregateMeanField M πs n ω)).weights_nonneg p.2)

private lemma aggregateStateActionLaw_weights_sum (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) :
    (∑ p : X × A, (aggregateAgentMeanField M π πs n ω).weights p.1 *
      (π n p.1 (aggregateMeanField M πs n ω)).weights p.2) = 1 := by
  rw [Fintype.sum_prod_type]
  calc ∑ x : X, ∑ a : A, (aggregateAgentMeanField M π πs n ω).weights x *
        (π n x (aggregateMeanField M πs n ω)).weights a
      = ∑ x : X, (aggregateAgentMeanField M π πs n ω).weights x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, (π n x (aggregateMeanField M πs n ω)).total_of_fintype, mul_one]
    _ = 1 := (aggregateAgentMeanField M π πs n ω).total_of_fintype

/-- Conditional joint state-action distribution of a policy `π` responding to the aggregate
mean-field sequence `aggregateMeanField M πs`. -/
noncomputable def aggregateStateActionLaw (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) : StdSimplex ℝ (X × A) :=
  mkStdSimplex
    (fun p : X × A ↦ (aggregateAgentMeanField M π πs n ω).weights p.1 *
      (π n p.1 (aggregateMeanField M πs n ω)).weights p.2)
    (aggregateStateActionLaw_weights_nonneg M π πs n ω)
    (aggregateStateActionLaw_weights_sum M π πs n ω)

@[simp, grind =]
theorem weights_aggregateStateActionLaw (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) (p : X × A) :
    (aggregateStateActionLaw M π πs n ω).weights p =
      (aggregateAgentMeanField M π πs n ω).weights p.1 *
        (π n p.1 (aggregateMeanField M πs n ω)).weights p.2 :=
  weights_mkStdSimplex _ _ _ p

/-- Measurability of `aggregateStateActionLaw M π πs n` with respect to common-noise
trajectories. -/
theorem measurable_aggregateStateActionLaw (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H) (n : Fin M.H) :
    Measurable (aggregateStateActionLaw M π πs n) := by
  rw [measurable_stdSimplex_iff]
  rintro ⟨x, a⟩
  simp only [weights_aggregateStateActionLaw]
  exact ((measurable_weights_apply x).comp (measurable_aggregateAgentMeanField M π πs n)).mul
    ((measurable_weights_apply a).comp
      ((π n).measurable_comp x (measurable_aggregateMeanField M πs n)))

/-- For a single policy `![π₀]`, `aggregateStateActionLaw M π ![π₀]` reduces to
`stateActionLaw M π₀ π`. -/
theorem aggregateStateActionLaw_singleton (M : CommonNoiseMFG X A E0)
    (π π₀ : Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) :
    aggregateStateActionLaw M π ![π₀] n ω = stateActionLaw M π₀ π n ω := by
  refine StdSimplex.ext (Finsupp.ext fun p ↦ ?_)
  simp [weights_aggregateStateActionLaw, aggregateAgentMeanField_singleton,
    aggregateMeanField_singleton]

/-- Expected cumulative reward of policy `π` responding to the Fictitious Play aggregate
mean-field sequence `aggregateMeanField M πs`. -/
noncomputable def aggregateValue (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H) : ℝ :=
  ∫ ω, (∑ n : Fin M.H, ∑ x : X, ∑ a : A,
    (aggregateStateActionLaw M π πs n ω).weights (x, a) *
      M.r x a (aggregateMeanField M πs n ω)) ∂noiseMeasure M

lemma aggregateValue_def (M : CommonNoiseMFG X A E0) {k : ℕ}
    (π : Policy X A M.H) (πs : Fin (k + 1) → Policy X A M.H) :
    aggregateValue M π πs =
      ∫ ω, (∑ n : Fin M.H, ∑ x : X, ∑ a : A,
        (aggregateStateActionLaw M π πs n ω).weights (x, a) *
          M.r x a (aggregateMeanField M πs n ω)) ∂noiseMeasure M := by rfl

/-- At initialization `k = 0`, maximizing `aggregateValue M · ![π₀]` coincides with maximizing the
standard best-response objective `value M · π₀`. -/
theorem aggregateValue_zero (M : CommonNoiseMFG X A E0) (π π₀ : Policy X A M.H) :
    aggregateValue M π ![π₀] = value M π π₀ := by
  rw [aggregateValue_def, value_def]
  simp only [aggregateStateActionLaw_singleton, aggregateMeanField_singleton]

/-- Set of Fictitious Play best-response policies in `pols` maximizing `aggregateValue M · πs`
against the historical policy sequence `πs`. -/
def aggregateBestResponses (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    {k : ℕ} (πs : Fin (k + 1) → Policy X A M.H) : Set (Policy X A M.H) :=
  {π ∈ pols | ∀ π' ∈ pols, aggregateValue M π' πs ≤ aggregateValue M π πs}

lemma aggregateBestResponses_def (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    {k : ℕ} (πs : Fin (k + 1) → Policy X A M.H) :
    aggregateBestResponses M pols πs =
      {π ∈ pols | ∀ π' ∈ pols, aggregateValue M π' πs ≤ aggregateValue M π πs} := by rfl

@[simp, grind =]
theorem mem_aggregateBestResponses_iff (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    {k : ℕ} {πs : Fin (k + 1) → Policy X A M.H} {π : Policy X A M.H} :
    π ∈ aggregateBestResponses M pols πs ↔
      π ∈ pols ∧ ∀ π' ∈ pols, aggregateValue M π' πs ≤ aggregateValue M π πs := by rfl

/-- At iteration `k = 0`, `aggregateBestResponses M pols ![π₀]` coincides with
`bestResponses M pols π₀`. -/
theorem aggregateBestResponses_zero (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (π₀ : Policy X A M.H) :
    aggregateBestResponses M pols ![π₀] = bestResponses M pols π₀ := by
  ext π
  simp [aggregateValue_zero]

end FictitiousPlay

end Papers.arxiv_2605_03357

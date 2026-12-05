module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "Learning-Based Stochastic Optimal Control with Infinite-Horizon Probabilistic
   Constraints", arXiv:2608.01151v1, https://arxiv.org/abs/2608.01151v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_01151.DPContinuity
public import «Papers».arxiv_2608_01151.DualAscent

import Mathlib.Probability.ConditionalProbability

/-!
# Finite-Horizon Bounds, Structure, and Approximate Dynamic Programming for $J$

Formalization of Section 5 (`\label{sec:learning}`) of Cordiano, He, and De Schutter
(`arXiv:2608.01151`):

- **Section 5.1 (Finite-horizon objective & tail gap)**: finite-horizon objective
  $J_h^\pi(s, \lambda)$, finite-horizon risk, DP lower bound $J_h \le J_h^\pi$, and uniform tail
  gap $\tau_h = \sup_{s \in \bar{\mathcal{S}}, \lambda \in [0, \lambda_{\max}]}
  |J(s, \lambda) - J_h(s, \lambda)|$ (`\eqref{eq:uniform_condition2}`).
- **Section 5.2 (Structure of $J$)**: reachable binary state transitions
  `\eqref{eq:bin_trans1}`–`\eqref{eq:bin_trans2}`, unconstrained performance value function
  $W^\star(x, \phi)$ (`\eqref{eq:W}`) and its Bellman equation, and the piecewise decomposition
  `\eqref{eq:J_explicit}` of $J(s, \lambda)$.
- **Section 5.3 (Learning algorithms and online control)**: conditional-expectation splitting,
  Algorithm 1 (`\label{alg:learn_W}`), Algorithm 2 (`\label{alg:learn_J}`), approximated value
  function $\widetilde{J}(s, \lambda)$, approximate Bellman equations
  (`\eqref{eq:approx_bellman_J}`–`\eqref{eq:approx_bellman_W}`), dual extraction
  (`\eqref{eq:lambda_opt}`), and one-step-ahead online control objective.

## Main declarations

- `finiteHorizonObj`, `finiteHorizonRisk`, `dpIter_le_finiteHorizonObj`, `uniformTailBound`:
  Section 5.1 finite-horizon objective and uniform tail gap `\eqref{eq:uniform_condition2}`.
- `IsValidBinaryState`, `augStep_valid_transitions`, `perfValue`, `perfValue_eq_sInf_augCost`,
  `perfValue_bellman_eq`, `dpValue_eq_perfValue_add_mul`, `dpValue_explicit_structure`:
  Section 5.2 binary transition structure and piecewise decomposition `\eqref{eq:J_explicit}`.
- `dpValue_condExp_split`, `learnWTarget`, `LearnWIterates`, `learnJTarget`, `LearnJIterates`,
  `approxAugmentedValue`, `approxAugmentedValue_exact`, `SatisfiesApproxBellmanW`,
  `SatisfiesApproxBellmanJ`, `dualApproxObj`, `onlineOneStepObj`,
  `exactValue_satisfiesApproxBellman`: Section 5.3 learning targets and approximate DP equations.

## Source correspondence

`root.tex`: `\label{sec:learning}`, `\label{prop:cont_value}`,
`\eqref{eq:uniform_condition}`, `\eqref{eq:uniform_condition2}`, `\label{sec:value_structure}`,
`\eqref{eq:bin_trans1}`, `\eqref{eq:bin_trans2}`, `\eqref{eq:W}`, `\eqref{eq:J_explicit}`,
`\label{sec:practical_implementation}`, `\label{alg:learn_W}`, `\label{alg:learn_J}`,
`\eqref{eq:approx_bellman_J}`, `\eqref{eq:approx_bellman_W}`, `\eqref{eq:lambda_opt}`.

## Source notes

Proposition 5 (`\label{prop:cont_value}`, `root.tex:532–534`) and the uniform convergence claim
`\eqref{eq:uniform_condition}` (`\tau_h \to 0`, `root.tex:539`) are false in general under
Assumptions 1–3 (`prop5_disproof` and `prop5_counterexample_nonuniform_tail` in `Refutations.lean`).
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

/-! ### 1. Section 5.1: Uniform Convergence and Continuity of the Value Function (Proposition 5) -/

section Proposition5Continuity

variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- Finite-horizon objective $J_h^\pi(s, \lambda) := \mathbb{E}_d^\pi[\sum_{t=0}^{h-1}
(\phi_t \ell(x_t, u_t) + \lambda \psi_t) \mid s_0 = s]$ (`root.tex:545`). -/
noncomputable def finiteHorizonObj (h : ℕ) (s : AugState n)
    (π : AugPolicy n m ocp.inputSet) (lam : ℝ) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.range h, augStageVal ocp (ω t) lam)
    ∂(augTrajLaw ocp s π).toMeasure

lemma finiteHorizonObj_def (h : ℕ) (s : AugState n)
    (π : AugPolicy n m ocp.inputSet) (lam : ℝ) :
    finiteHorizonObj ocp h s π lam =
      ∫ ω, (∑ t ∈ Finset.range h, augStageVal ocp (ω t) lam)
        ∂(augTrajLaw ocp s π).toMeasure := by
  unfold finiteHorizonObj; rfl

@[simp, grind =] lemma finiteHorizonObj_zero (s : AugState n)
    (π : AugPolicy n m ocp.inputSet) (lam : ℝ) :
    finiteHorizonObj ocp 0 s π lam = 0 := by
  simp [finiteHorizonObj_def]

/-- Cumulative $h$-step risk $\mathbb{E}_d^\pi[\sum_{t=0}^{h-1} \psi_t \mid s_0 = s]$. -/
noncomputable def finiteHorizonRisk (h : ℕ) (s : AugState n)
    (π : AugPolicy n m ocp.inputSet) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.range h, if (ω t).1.psi then (1 : ℝ) else 0)
    ∂(augTrajLaw ocp s π).toMeasure

lemma finiteHorizonRisk_def (h : ℕ) (s : AugState n) (π : AugPolicy n m ocp.inputSet) :
    finiteHorizonRisk ocp h s π =
      ∫ ω, (∑ t ∈ Finset.range h, if (ω t).1.psi then (1 : ℝ) else 0)
        ∂(augTrajLaw ocp s π).toMeasure := by
  unfold finiteHorizonRisk; rfl

/-- Finite-horizon DP lower bound $J_h(s, \lambda) \le J_h^\pi(s, \lambda)$ for every policy
$\pi \in \Gamma$ and $\lambda \ge 0$. -/
theorem dpIter_le_finiteHorizonObj [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    (h : ℕ) (s : AugState n) (π : AugPolicy n m ocp.inputSet) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp h s lam ≤ finiteHorizonObj ocp h s π lam :=
  dpIter_le_finiteHorizon ocp h s π hlam

/-- Uniform tail approximation gap $\tau_h = \sup_{s \in \bar{\mathcal{S}}, \lambda \in [0,
\lambda_{\max}]} |J(s, \lambda) - J_h(s, \lambda)|$ (`\eqref{eq:uniform_condition2}`). -/
noncomputable def uniformTailBound (barX : Set (EuclideanSpace ℝ (Fin n))) (lamMax : ℝ)
    (h : ℕ) : ℝ :=
  sSup ((fun p : AugState n × ℝ ↦ |dpValue ocp p.1 p.2 - dpIter ocp h p.1 p.2|) ''
    (barAugStateSet barX ×ˢ Set.Icc (0 : ℝ) lamMax))

end Proposition5Continuity

/-! ### 2. Section 5.2: Binary Transition Structure and Piecewise Value Decomposition -/

section ValueStructure

variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- Valid binary states $(\xi, \psi) \in \{(1, 0), (0, 1), (0, 0)\}$ (excluding `(true, true)`,
`root.tex:583`). -/
def IsValidBinaryState (s : AugState n) : Prop :=
  ¬(s.xi = true ∧ s.psi = true)

lemma isValidBinaryState_iff (s : AugState n) :
    IsValidBinaryState s ↔ ¬(s.xi = true ∧ s.psi = true) :=
  Iff.rfl

omit [IsDiscountedRiskOCP ocp] in
lemma initAugState_isValidBinaryState (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsValidBinaryState (initAugState ocp x₀) := by
  by_cases hx₀ : x₀ ∈ ocp.safeSet
  · rw [initAugState_of_mem_safeSet ocp hx₀, isValidBinaryState_iff]; simp
  · rw [initAugState_of_notMem_safeSet ocp hx₀, isValidBinaryState_iff]; simp

/-- Complete classification of the 4 reachable binary state transitions
$(\xi_t, \psi_t) \to (\xi_{t+1}, \psi_{t+1})$ (`\eqref{eq:bin_trans1}`–`\eqref{eq:bin_trans2}`). -/
theorem augStep_valid_transitions (s : AugState n) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin q)) :
    IsValidBinaryState (augStep ocp s u d) ∧
    (s.xi = true → s.psi = false →
      (ocp.dynamics s.x u d ∈ ocp.safeSet →
        (augStep ocp s u d).xi = true ∧ (augStep ocp s u d).psi = false) ∧
      (ocp.dynamics s.x u d ∉ ocp.safeSet →
        (augStep ocp s u d).xi = false ∧ (augStep ocp s u d).psi = true)) ∧
    (s.xi = false →
      (augStep ocp s u d).xi = false ∧ (augStep ocp s u d).psi = false) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isValidBinaryState_iff, augStep_xi, augStep_psi]
    cases s.xi <;>
      cases @decide (ocp.dynamics s.x u d ∈ ocp.safeSet) (Classical.propDecidable _) <;>
      simp
  · intro hxi _
    refine ⟨fun hmem ↦ ?_, fun hnmem ↦ ?_⟩
    · simp [augStep_xi, augStep_psi, hxi, hmem]
    · simp [augStep_xi, augStep_psi, hxi, hnmem]
  · intro hxi
    simp [augStep_xi, augStep_psi, hxi]

/-- Unconstrained performance-only value function $W^\star(x, \phi)$ (`\eqref{eq:W}`):
$W^\star(x, \phi) = \min_{\pi \in \Gamma}
\mathbb{E}_x^\pi[\sum_{t=0}^\infty \phi_t \ell(x_t, u_t)]$. -/
noncomputable def perfValue (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) : ℝ :=
  dpValue ocp ⟨x, false, false, φ⟩ 0

lemma perfValue_def (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) :
    perfValue ocp x φ = dpValue ocp ⟨x, false, false, φ⟩ 0 := by
  unfold perfValue; rfl

/-- Characterization $W^\star(x, \phi) = \inf_{\pi \in \Gamma} V^\pi_{\mathrm{cost}}
(\langle x, \mathrm{false}, \mathrm{false}, \phi \rangle)$ (`\eqref{eq:W}`). -/
theorem perfValue_eq_sInf_augCost [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) :
    perfValue ocp x φ =
      sInf ((fun π ↦ augCost ocp ⟨x, false, false, φ⟩ π) '' Set.univ) := by
  rw [perfValue_def, dpValue_def]
  have hterm : ∀ π : AugPolicy n m ocp.inputSet,
      augCostₑ ocp ⟨x, false, false, φ⟩ π +
        (((0 : ℝ) * augRisk ocp ⟨x, false, false, φ⟩ π : ℝ) : EReal) =
        ((augCost ocp ⟨x, false, false, φ⟩ π : ℝ) : EReal) := fun π ↦ by
    simp only [zero_mul, EReal.coe_zero, add_zero, augCost_def]
    exact (EReal.coe_toReal (augCostₑ_lt_top ocp _ π).ne
      (by rw [augCostₑ_def]; exact EReal.coe_ennreal_ne_bot _)).symm
  simp_rw [hterm]
  have hbdd : BddBelow ((fun π ↦ augCost ocp ⟨x, false, false, φ⟩ π) '' Set.univ) :=
    ⟨0, by rintro _ ⟨π, _, rfl⟩; exact augCost_nonneg ocp _ π⟩
  have hne : ((fun π ↦ augCost ocp ⟨x, false, false, φ⟩ π) '' Set.univ).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := IsContinuousOCP.nonempty_inputSet (ocp := ocp)
    exact ⟨_, ⟨AugPolicy.ofStationaryMarkov (n := n) (fun _ ↦ u₀) measurable_const (fun _ ↦ hu₀),
      Set.mem_univ _, rfl⟩⟩
  have hinf_eq : (⨅ π : AugPolicy n m ocp.inputSet,
      ((augCost ocp ⟨x, false, false, φ⟩ π : ℝ) : EReal)) =
      ((sInf ((fun π ↦ augCost ocp ⟨x, false, false, φ⟩ π) '' Set.univ) : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
      have hr_lt : sInf ((fun π ↦ augCost ocp ⟨x, false, false, φ⟩ π) '' Set.univ) < r :=
        EReal.coe_lt_coe_iff.mp hr1
      have hle_r : r ≤ sInf ((fun π ↦ augCost ocp ⟨x, false, false, φ⟩ π) '' Set.univ) := by
        refine le_csInf hne ?_
        rintro _ ⟨π, _, rfl⟩
        exact (EReal.coe_lt_coe_iff.mp (hr2.trans_le (iInf_le _ π))).le
      linarith
    · refine le_iInf fun π ↦ ?_
      exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨π, Set.mem_univ _, rfl⟩)
  rw [hinf_eq, EReal.toReal_coe]

/-- Bellman optimality equation for $W^\star(x, \phi)$ (`root.tex:640–645`):
$W^\star(x, \phi) = \min_{u \in \mathcal{U}} \{ \phi \ell(x, u) +
\mathbb{E}_d[W^\star(f(x, u, d), \gamma \phi)] \}$. -/
theorem perfValue_bellman_eq [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) :
    perfValue ocp x φ = sInf ((fun u ↦ φ.1 * ocp.stageCost x u +
      ∫ d, perfValue ocp (ocp.dynamics x u d) (gammaPhi ocp φ)
        ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) := by
  rw [perfValue_def, dpValue_bellman_eq ocp ⟨x, false, false, φ⟩ le_rfl]
  congr 1; ext y; simp only [mem_image]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have hstep : ∀ d, augStep ocp ⟨x, false, false, φ⟩ u d =
      ⟨ocp.dynamics x u d, false, false, gammaPhi ocp φ⟩ := fun d ↦ by
    ext <;> simp [augStep_x, augStep_xi, augStep_psi, augStep_phi]
  simp_rw [hstep, perfValue_def]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]

/-- Post-violation value decomposition (`root.tex:633–635`): for any $s \in \mathcal{S}$ with
$s.\xi = \mathrm{false}$ and $\lambda \ge 0$,
$J(s, \lambda) = W^\star(s.x, s.\phi) + \lambda \psi$. -/
theorem dpValue_eq_perfValue_add_mul [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    {s : AugState n} (hxi : s.xi = false) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpValue ocp s lam = perfValue ocp s.x s.phi + lam * (if s.psi then 1 else 0) := by
  have h1 := (tendsto_dpIter_dpValue ocp s hlam).comp (tendsto_add_atTop_nat 1)
  dsimp only [Function.comp_def] at h1
  have h2 : Tendsto (fun h ↦ dpIter ocp (h + 1) ⟨s.x, false, false, s.phi⟩ 0 +
      lam * (if s.psi then 1 else 0)) atTop
      (nhds (perfValue ocp s.x s.phi + lam * (if s.psi then 1 else 0))) :=
    ((tendsto_dpIter_dpValue ocp ⟨s.x, false, false, s.phi⟩ le_rfl).comp
      (tendsto_add_atTop_nat 1)).add tendsto_const_nhds
  have heq : (fun h ↦ dpIter ocp (h + 1) s lam) =
      fun h ↦ dpIter ocp (h + 1) ⟨s.x, false, false, s.phi⟩ 0 +
        lam * (if s.psi then 1 else 0) :=
    funext fun h ↦ dpIter_of_xi_false ocp h hxi lam
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Explicit structural decomposition of $J(s, \lambda)$ (`\eqref{eq:J_explicit}`)**:
for every valid augmented state $s \in \mathcal{S}$ ($\neg(s.\xi \land s.\psi)$) and
$\lambda \ge 0$,
- when $(s.\xi, s.\psi) = (\mathrm{true}, \mathrm{false})$,
  $J(s, \lambda) = \min_{u \in \mathcal{U}} \{ \phi \ell(x, u) +
  \mathbb{E}_d[J(F(s, u, d), \lambda)] \}$;
- when $s.\xi = \mathrm{false}$, $J(s, \lambda) = W^\star(x, \phi) + \lambda \psi$. -/
theorem dpValue_explicit_structure [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    {s : AugState n} (hs : IsValidBinaryState s) {lam : ℝ} (hlam : 0 ≤ lam) :
    (s.xi = true ∧ s.psi = false ∧
      dpValue ocp s lam = sInf ((fun u ↦ s.phi.1 * ocp.stageCost s.x u +
        ∫ d, dpValue ocp (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)) '' ocp.inputSet)) ∨
    (s.xi = false ∧
      dpValue ocp s lam = perfValue ocp s.x s.phi + lam * (if s.psi then 1 else 0)) := by
  cases hxi : s.xi
  · exact Or.inr ⟨rfl, dpValue_eq_perfValue_add_mul ocp hxi hlam⟩
  · have hpsi : s.psi = false := by
      cases hp : s.psi
      · rfl
      · exact False.elim (hs ⟨hxi, hp⟩)
    refine Or.inl ⟨rfl, hpsi, ?_⟩
    rw [dpValue_bellman_eq ocp s hlam]
    simp [hpsi]

end ValueStructure

/-! ### 3. Section 5.3: Conditional-Expectation Splitting and Learning Algorithms -/

section LearningAlgorithms

variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- **Conditional-expectation splitting (`\eqref{eq:approx_bellman_J}`, Algorithm 2 Step 3)**:
when $(s.\xi, s.\psi) = (\mathrm{true}, \mathrm{false})$ and $\lambda \ge 0$,
$\mathbb{E}_d[J(F(s, u, d), \lambda)] =
\mathbb{E}_d[J(f(x, u, d), 1, 0, \gamma\phi, \lambda) \mid f(x, u, d) \in \mathcal{X}]
\cdot \mathbb{P}(f(x, u, d) \in \mathcal{X}) +
(\mathbb{E}_d[W^\star(f(x, u, d), \gamma\phi) \mid f(x, u, d) \notin \mathcal{X}] + \lambda)
\cdot \mathbb{P}(f(x, u, d) \notin \mathcal{X})$. -/
theorem dpValue_condExp_split [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    {s : AugState n} (hxi : s.xi = true) (u : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∫ d, dpValue ocp (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)) =
      (∫ d, dpValue ocp ⟨ocp.dynamics s.x u d, true, false, gammaPhi ocp s.phi⟩ lam
        ∂((ocp.distLaw : Measure _)[|{d | ocp.dynamics s.x u d ∈ ocp.safeSet}])) *
        (ocp.distLaw : Measure _).real {d | ocp.dynamics s.x u d ∈ ocp.safeSet} +
      ((∫ d, perfValue ocp (ocp.dynamics s.x u d) (gammaPhi ocp s.phi)
        ∂((ocp.distLaw : Measure _)[|{d | ocp.dynamics s.x u d ∉ ocp.safeSet}])) + lam) *
        (ocp.distLaw : Measure _).real {d | ocp.dynamics s.x u d ∉ ocp.safeSet} := by
  let μ : Measure (EuclideanSpace ℝ (Fin q)) := ocp.distLaw
  let A : Set (EuclideanSpace ℝ (Fin q)) := {d | ocp.dynamics s.x u d ∈ ocp.safeSet}
  have hA_meas : MeasurableSet A :=
    (IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp)).preimage
      (IsDiscountedRiskOCP.measurable_dynamics_comp ocp
        measurable_const measurable_const measurable_id)
  have hint_total : Integrable (fun d ↦ dpValue ocp (augStep ocp s u d) lam) μ := by
    refine Integrable.of_bound
      ((lowerSemicontinuous_dpValue ocp).measurable.comp
        (((measurable_augStep ocp).comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).prodMk
          (measurable_const
            (a := (⟨lam, Set.mem_Ici.mpr hlam⟩ : Set.Ici (0 : ℝ)))))).aestronglyMeasurable
      (stageCostBound ocp / (1 - ocp.gamma) + 2 * lam) (ae_of_all _ fun d ↦ ?_)
    have hnonneg : 0 ≤ dpValue ocp (augStep ocp s u d) lam :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_dpIter_dpValue ocp (augStep ocp s u d) hlam)
        (Eventually.of_forall fun h ↦ dpIter_nonneg ocp h _ hlam)
    have hle : dpValue ocp (augStep ocp s u d) lam ≤
        stageCostBound ocp / (1 - ocp.gamma) + 2 * lam :=
      le_of_tendsto_of_tendsto (tendsto_dpIter_dpValue ocp (augStep ocp s u d) hlam)
        tendsto_const_nhds (Eventually.of_forall fun h ↦ dpIter_le_two_lam ocp h _ hlam)
    rw [Real.norm_of_nonneg hnonneg]; exact hle
  have hsplit := integral_add_compl hA_meas hint_total
  have h1 : (∫ d in A, dpValue ocp (augStep ocp s u d) lam ∂μ) =
      (∫ d in A, dpValue ocp ⟨ocp.dynamics s.x u d, true, false, gammaPhi ocp s.phi⟩ lam ∂μ) := by
    refine setIntegral_congr_fun hA_meas fun d hd ↦ ?_
    have hd' : ocp.dynamics s.x u d ∈ ocp.safeSet := hd
    have hstep : augStep ocp s u d = ⟨ocp.dynamics s.x u d, true, false, gammaPhi ocp s.phi⟩ := by
      ext <;> simp [augStep_x, augStep_xi, augStep_psi, augStep_phi, hxi, hd']
    rw [hstep]
  have h2 : (∫ d in Aᶜ, dpValue ocp (augStep ocp s u d) lam ∂μ) =
      (∫ d in Aᶜ, perfValue ocp (ocp.dynamics s.x u d) (gammaPhi ocp s.phi) ∂μ) +
        lam * μ.real Aᶜ := by
    have heq_fn : Set.EqOn (fun d ↦ dpValue ocp (augStep ocp s u d) lam)
        (fun d ↦ perfValue ocp (ocp.dynamics s.x u d) (gammaPhi ocp s.phi) + lam) Aᶜ := by
      intro d hd
      dsimp only
      have hd' : ocp.dynamics s.x u d ∉ ocp.safeSet := hd
      have hxi' : (augStep ocp s u d).xi = false := by simp [augStep_xi, hxi, hd']
      have hpsi' : (augStep ocp s u d).psi = true := by simp [augStep_psi, hxi, hd']
      rw [dpValue_eq_perfValue_add_mul ocp hxi' hlam, augStep_x, augStep_phi, hpsi']
      simp
    rw [setIntegral_congr_fun hA_meas.compl heq_fn]
    have hint_W : Integrable (fun d ↦
        perfValue ocp (ocp.dynamics s.x u d) (gammaPhi ocp s.phi)) (μ.restrict Aᶜ) := by
      refine Integrable.of_bound
        ((lowerSemicontinuous_dpValue ocp).measurable.comp
          ((measurable_augState_mk
            (IsDiscountedRiskOCP.measurable_dynamics_comp ocp
              measurable_const measurable_const measurable_id)
            measurable_const measurable_const measurable_const).prodMk
            (measurable_const (a := (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)))))).aestronglyMeasurable
        (stageCostBound ocp / (1 - ocp.gamma)) (ae_of_all _ fun d ↦ ?_)
      rw [perfValue_def]
      have hnonneg : 0 ≤ dpValue ocp ⟨ocp.dynamics s.x u d, false, false, gammaPhi ocp s.phi⟩ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds
          (tendsto_dpIter_dpValue ocp
            ⟨ocp.dynamics s.x u d, false, false, gammaPhi ocp s.phi⟩ le_rfl)
          (Eventually.of_forall fun h ↦ dpIter_nonneg ocp h _ le_rfl)
      have hle : dpValue ocp ⟨ocp.dynamics s.x u d, false, false, gammaPhi ocp s.phi⟩ 0 ≤
          stageCostBound ocp / (1 - ocp.gamma) := by
        have := le_of_tendsto_of_tendsto
          (tendsto_dpIter_dpValue ocp
            ⟨ocp.dynamics s.x u d, false, false, gammaPhi ocp s.phi⟩ le_rfl)
          tendsto_const_nhds (Eventually.of_forall fun h ↦ dpIter_le_two_lam ocp h _ le_rfl)
        linarith
      rw [Real.norm_of_nonneg hnonneg]; exact hle
    rw [integral_add hint_W (integrable_const lam), integral_const]
    simp [Measure.real, smul_eq_mul, mul_comm]
  have hcond1 : (∫ d, dpValue ocp ⟨ocp.dynamics s.x u d, true, false, gammaPhi ocp s.phi⟩ lam
      ∂(μ[|A])) * μ.real A =
      ∫ d in A, dpValue ocp ⟨ocp.dynamics s.x u d, true, false, gammaPhi ocp s.phi⟩ lam ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← Measure.real_def]
    by_cases hA0 : μ.real A = 0
    · have hA_top : μ A = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hA0
        exact hA0.resolve_right (measure_ne_top μ A)
      simp [hA0, Measure.restrict_eq_zero.mpr hA_top]
    · rw [mul_comm _ (μ.real A), ← mul_assoc, mul_inv_cancel₀ hA0, one_mul]
  have hcond2 : (∫ d, perfValue ocp (ocp.dynamics s.x u d) (gammaPhi ocp s.phi)
      ∂(μ[|Aᶜ])) * μ.real Aᶜ =
      ∫ d in Aᶜ, perfValue ocp (ocp.dynamics s.x u d) (gammaPhi ocp s.phi) ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← Measure.real_def]
    by_cases hAc0 : μ.real Aᶜ = 0
    · have hAc_top : μ Aᶜ = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hAc0
        exact hAc0.resolve_right (measure_ne_top μ Aᶜ)
      simp [hAc0, Measure.restrict_eq_zero.mpr hAc_top]
    · rw [mul_comm _ (μ.real Aᶜ), ← mul_assoc, mul_inv_cancel₀ hAc0, one_mul]
  have hAc_eq : Aᶜ = {d | ocp.dynamics s.x u d ∉ ocp.safeSet} := rfl
  rw [← hsplit, h1, h2, ← hcond1, ← hcond2, hAc_eq]
  ring

/-- One-step Bellman target $T_j(x, \phi)$ in Algorithm 1 (`\label{alg:learn_W}`). -/
noncomputable def learnWTarget (What : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) : ℝ :=
  sInf ((fun u ↦ φ.1 * ocp.stageCost x u +
    ∫ d, What (ocp.dynamics x u d) (gammaPhi ocp φ) ∂(ocp.distLaw : Measure _)) '' ocp.inputSet)

/-- Iterates $\{\widehat{W}_j\}_{j=0}^{N_{\mathrm{iter}}}$ of Algorithm 1 (`\label{alg:learn_W}`)
initialized at $\widehat{W}_0 \equiv 0$ with regression operator `fitW`. -/
noncomputable def LearnWIterates
    (fitW : (EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ) →
      EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ
  | 0 => fun _ _ ↦ 0
  | j + 1 => fitW (learnWTarget ocp (LearnWIterates fitW j))

/-- Stage objective $g_j(x, \phi, \lambda, u)$ in Step 3 of Algorithm 2 (`\label{alg:learn_J}`). -/
noncomputable def learnJStageObj
    (Jhat : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ)
    (What : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  φ.1 * ocp.stageCost x u +
    (∫ d, Jhat (ocp.dynamics x u d) (gammaPhi ocp φ) lam
      ∂((ocp.distLaw : Measure _)[|{d | ocp.dynamics x u d ∈ ocp.safeSet}])) *
      (ocp.distLaw : Measure _).real {d | ocp.dynamics x u d ∈ ocp.safeSet} +
    ((∫ d, What (ocp.dynamics x u d) (gammaPhi ocp φ)
      ∂((ocp.distLaw : Measure _)[|{d | ocp.dynamics x u d ∉ ocp.safeSet}])) + lam) *
      (ocp.distLaw : Measure _).real {d | ocp.dynamics x u d ∉ ocp.safeSet}

/-- One-step Bellman target $T_j(x, \phi, \lambda) = \inf_{u \in \mathcal{U}}
g_j(x, \phi, \lambda, u)$ in Algorithm 2 (`\label{alg:learn_J}`). -/
noncomputable def learnJTarget
    (Jhat : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ)
    (What : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) (lam : ℝ) : ℝ :=
  sInf ((fun u ↦ learnJStageObj ocp Jhat What x φ lam u) '' ocp.inputSet)

/-- Iterates $\{\widehat{J}_j\}_{j=0}^{N_{\mathrm{iter}}}$ of Algorithm 2 (`\label{alg:learn_J}`)
initialized at $\widehat{J}_0 \equiv 0$ with regression operator `fitJ`. -/
noncomputable def LearnJIterates
    (WhatSeq : ℕ → EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ)
    (fitJ : (EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ
  | 0 => fun _ _ _ ↦ 0
  | j + 1 => fitJ (learnJTarget ocp (LearnJIterates WhatSeq fitJ j) (WhatSeq j))

/-- Reconstructed approximate augmented value function $\widetilde{J}(s, \lambda)$
(`root.tex:727–737`). -/
def approxAugmentedValue
    (Jhat : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ)
    (What : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ)
    (s : AugState n) (lam : ℝ) : ℝ :=
  if s.xi = true ∧ s.psi = false then Jhat s.x s.phi lam
  else What s.x s.phi + lam * (if s.psi then 1 else 0)

/-- Approximate Bellman equation predicate for $\widehat{W}$ (`\eqref{eq:approx_bellman_W}`). -/
def SatisfiesApproxBellmanW
    (What : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ)
    (Xsup : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ Xsup, ∀ φ : Set.Icc (0 : ℝ) 1, What x φ = learnWTarget ocp What x φ

/-- Approximate Bellman equation predicate for $\widehat{J}$ (`\eqref{eq:approx_bellman_J}`). -/
def SatisfiesApproxBellmanJ
    (Jhat : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ)
    (What : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ)
    (lamMax : ℝ) : Prop :=
  ∀ x ∈ ocp.safeSet, ∀ φ : Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) lamMax,
    Jhat x φ lam = learnJTarget ocp Jhat What x φ lam

/-- Approximate dual objective $\widehat{J}(x_0, 1, \lambda) - \lambda \varepsilon$ maximized over
$[0, \lambda_{\max}]$ in `\eqref{eq:lambda_opt}`. -/
def dualApproxObj
    (Jhat : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  Jhat x₀ ⟨1, zero_le_one, le_rfl⟩ lam - lam * ocp.eps

/-- One-step-ahead online control objective (`root.tex:758–759`): uses `\eqref{eq:approx_bellman_J}`
when $(\xi_t, \psi_t) = (1, 0)$ and `\eqref{eq:approx_bellman_W}` when $\xi_t = 0$. -/
noncomputable def onlineOneStepObj
    (Jhat : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ → ℝ)
    (What : EuclideanSpace ℝ (Fin n) → Set.Icc (0 : ℝ) 1 → ℝ)
    (s : AugState n) (lamStar : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if s.xi = true ∧ s.psi = false then
    learnJStageObj ocp Jhat What s.x s.phi lamStar u
  else
    s.phi.1 * ocp.stageCost s.x u +
      ∫ d, What (ocp.dynamics s.x u d) (gammaPhi ocp s.phi) ∂(ocp.distLaw : Measure _)

/-- Exact-approximation consistency: the exact value functions $J$ and $W^\star$ satisfy
`\eqref{eq:approx_bellman_W}` and `\eqref{eq:approx_bellman_J}` everywhere. -/
theorem exactValue_satisfiesApproxBellman [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    (lamMax : ℝ) :
    SatisfiesApproxBellmanW ocp (perfValue ocp) Set.univ ∧
      SatisfiesApproxBellmanJ ocp
        (fun x φ lam ↦ dpValue ocp ⟨x, true, false, φ⟩ lam) (perfValue ocp) lamMax := by
  refine ⟨fun x _ φ ↦ perfValue_bellman_eq ocp x φ, fun x _ φ lam hlam ↦ ?_⟩
  dsimp only
  rw [dpValue_bellman_eq ocp ⟨x, true, false, φ⟩ hlam.1, learnJTarget]
  congr 1; ext y; simp only [mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    have hsplit := dpValue_condExp_split ocp (s := ⟨x, true, false, φ⟩) rfl u hlam.1
    dsimp only [learnJStageObj]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hsplit ⊢
    linarith
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    have hsplit := dpValue_condExp_split ocp (s := ⟨x, true, false, φ⟩) rfl u hlam.1
    dsimp only [learnJStageObj]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hsplit ⊢
    linarith

/-- Exact consistency of the reconstructed piecewise approximation $\widetilde{J}(s, \lambda)$
(`root.tex:727–737`) on valid augmented states when $\widehat{J}$ and $\widehat{W}$ match the
exact DP value functions. -/
theorem approxAugmentedValue_exact [IsContinuousOCP ocp] [IsBoundedStageCost ocp]
    {s : AugState n} (hs : IsValidBinaryState s) {lam : ℝ} (hlam : 0 ≤ lam) :
    approxAugmentedValue (fun x φ l ↦ dpValue ocp ⟨x, true, false, φ⟩ l) (perfValue ocp) s lam =
      dpValue ocp s lam := by
  rcases s with ⟨x, xi, psi, phi⟩
  cases xi <;> cases psi
  · exact (dpValue_eq_perfValue_add_mul ocp rfl hlam).symm
  · exact (dpValue_eq_perfValue_add_mul ocp rfl hlam).symm
  · rfl
  · exact False.elim (hs ⟨rfl, rfl⟩)

end LearningAlgorithms

end Papers.arxiv_2608_01151

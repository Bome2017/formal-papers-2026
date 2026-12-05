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

public import «Papers».arxiv_2608_01151.AugDefs
import PaperLib.MeasureTheory.Constructions.BergeMaximum
import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynamic Programming Iterations, Inner Value Function, and Finite-Horizon Bounds

Dynamic programming value-iteration sequence $J_h(s, \lambda)$ (`\eqref{eq:dp1}`–`\eqref{eq:dp2}`),
unconstrained inner optimal value function $J(s, \lambda)$ (`\eqref{eq:primal_problem}`), global
lower semicontinuity of $J_h$, one-step infimum attainment, monotonicity, and finite-horizon lower
bounds $J_h(s, \lambda) \le J(s, \lambda)$.

## Main declarations

- **DP definitions & bounds**: `dpIter`, `dpStageObj`, `dpValue`, `dpIter_nonneg`,
  `dpIter_le_phi_bound`, `dpIter_le_two_lam`, `dpIter_le_one_lam`, `dpValue_eq_dualFn_add`.
- **Lower semicontinuity & monotonicity**: `dpIter_true_false_le_false_true`,
  `lowerSemicontinuous_dpIter`, `lowerSemicontinuous_dpStageObj`, `exists_isMinOn_dpStageObj`,
  `dpIter_mono`, `shiftAugPolicy`, `dpIter_le_dpValue`.

## Source correspondence

`root.tex`: `\label{sec:inner_prob}`, `\label{eq:primal_problem}`,
`\label{eq:dp1}`, `\label{eq:dp2}`, `\label{eq:G}`, `\label{prop:primal_convergence}`.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

/-! ### 1. Dynamic Programming Iterations, Inner Value Function, and Bounds -/

section DPDefs
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- Dynamic programming value-iteration sequence $J_h(s, \lambda)$
(`\eqref{eq:dp1}`–`\eqref{eq:dp2}`). -/
noncomputable def dpIter : ℕ → AugState n → ℝ → ℝ
  | 0, _, _ => 0
  | h + 1, s, lam =>
    sInf ((fun u ↦ s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
      ∫ d, dpIter h (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)) '' ocp.inputSet)

@[simp, grind =] lemma dpIter_zero (s : AugState n) (lam : ℝ) : dpIter ocp 0 s lam = 0 := by
  unfold dpIter; rfl

lemma dpIter_succ (h : ℕ) (s : AugState n) (lam : ℝ) :
    dpIter ocp (h + 1) s lam =
      sInf ((fun u ↦ s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
        ∫ d, dpIter ocp h (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) := by
  simp [dpIter]

/-- One-step Bellman stage objective $G_h(s, u, \lambda)$ (`\eqref{eq:G}`). -/
noncomputable def dpStageObj (h : ℕ) (s : AugState n) (u : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) : ℝ :=
  s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
    ∫ d, dpIter ocp h (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)

lemma dpStageObj_def (h : ℕ) (s : AugState n) (u : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    dpStageObj ocp h s u lam =
      s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
        ∫ d, dpIter ocp h (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _) := by
  unfold dpStageObj; rfl

@[simp, grind =] lemma dpStageObj_apply (h : ℕ) (s : AugState n) (u : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) : dpStageObj ocp h s u lam =
      s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
        ∫ d, dpIter ocp h (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _) := by
  unfold dpStageObj; rfl

lemma dpIter_succ_eq_sInf_dpStageObj (h : ℕ) (s : AugState n) (lam : ℝ) :
    dpIter ocp (h + 1) s lam = sInf ((fun u ↦ dpStageObj ocp h s u lam) '' ocp.inputSet) :=
  dpIter_succ ocp h s lam

/-- Unconstrained inner optimal value function $J(s, \lambda)$ (`\eqref{eq:primal_problem}`). -/
noncomputable def dpValue (s : AugState n) (lam : ℝ) : ℝ :=
  (⨅ π : AugPolicy n m ocp.inputSet,
    augCostₑ ocp s π + ((lam * augRisk ocp s π : ℝ) : EReal)).toReal

lemma dpValue_def (s : AugState n) (lam : ℝ) :
    dpValue ocp s lam = (⨅ π : AugPolicy n m ocp.inputSet,
      augCostₑ ocp s π + ((lam * augRisk ocp s π : ℝ) : EReal)).toReal := by
  unfold dpValue; rfl

private lemma augCostₑ_ne_bot (s : AugState n) (π : AugPolicy n m ocp.inputSet) :
    augCostₑ ocp s π ≠ ⊥ := by
  rw [augCostₑ_def]; exact EReal.coe_ennreal_ne_bot _

lemma dpValue_le_augCost_add_mul_augRisk [IsBoundedStageCost ocp] (s : AugState n) {lam : ℝ}
    (hlam : 0 ≤ lam) (π : AugPolicy n m ocp.inputSet) :
    dpValue ocp s lam ≤ augCost ocp s π + lam * augRisk ocp s π := by
  rw [dpValue_def]
  have hfin : augCostₑ ocp s π + ((lam * augRisk ocp s π : ℝ) : EReal) =
      ((augCost ocp s π + lam * augRisk ocp s π : ℝ) : EReal) := by
    rw [← EReal.coe_toReal (augCostₑ_lt_top ocp s π).ne (augCostₑ_ne_bot ocp s π),
      ← EReal.coe_add, augCost_def]
  have hne : (⨅ π' : AugPolicy n m ocp.inputSet,
      augCostₑ ocp s π' + ((lam * augRisk ocp s π' : ℝ) : EReal)) ≠ ⊥ := by
    rw [ne_eq, iInf_eq_bot]; push Not
    refine ⟨((-1 : ℝ) : EReal), EReal.bot_lt_coe _, fun π' ↦ ?_⟩
    have h0 : (0 : EReal) ≤ augCostₑ ocp s π' + ((lam * augRisk ocp s π' : ℝ) : EReal) :=
      add_nonneg (augCostₑ_nonneg ocp s π')
        (EReal.coe_nonneg.mpr (mul_nonneg hlam (augRisk_nonneg ocp s π')))
    exact (EReal.coe_le_coe_iff.mpr (by norm_num)).trans h0
  have hle : (⨅ π' : AugPolicy n m ocp.inputSet,
      augCostₑ ocp s π' + ((lam * augRisk ocp s π' : ℝ) : EReal)) ≤
      ((augCost ocp s π + lam * augRisk ocp s π : ℝ) : EReal) :=
    hfin ▸ iInf_le _ π
  exact (EReal.toReal_le_toReal hle hne (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)

lemma dpValue_eq_dualFn_add [IsContinuousOCP ocp] [IsBoundedStageCost ocp] (s : AugState n)
    {lam : ℝ} (hlam : 0 ≤ lam) : dpValue ocp s lam = dualFn ocp s lam + lam * ocp.eps := by
  have hterm : ∀ π : AugPolicy n m ocp.inputSet,
      augCostₑ ocp s π + ((lam * augRisk ocp s π : ℝ) : EReal) =
        lagrangianₑ ocp s π lam + ((lam * ocp.eps : ℝ) : EReal) := fun π ↦ by
    rw [lagrangianₑ_eq_coe ocp (augCostₑ_lt_top ocp s π),
      ← EReal.coe_toReal (augCostₑ_lt_top ocp s π).ne (augCostₑ_ne_bot ocp s π),
      ← EReal.coe_add, ← EReal.coe_add, augCost_def]
    congr 1; ring
  have hne : dualFnₑ ocp s lam ≠ ⊥ := by
    rw [ne_eq, dualFnₑ_def, iInf_eq_bot]; push Not
    refine ⟨((- (lam * ocp.eps + 1) : ℝ) : EReal), EReal.bot_lt_coe _, fun π' ↦ ?_⟩
    rw [lagrangianₑ_eq_coe ocp (augCostₑ_lt_top ocp s π'), EReal.coe_le_coe_iff]
    have := augCost_nonneg ocp s π'
    have := mul_nonneg hlam (augRisk_nonneg ocp s π')
    nlinarith
  have htop : dualFnₑ ocp s lam ≠ ⊤ := by
    obtain ⟨u₀, hu₀⟩ := IsContinuousOCP.nonempty_inputSet (ocp := ocp)
    let π₀ : AugPolicy n m ocp.inputSet :=
      AugPolicy.ofStationaryMarkov (fun _ ↦ u₀) measurable_const (fun _ ↦ hu₀)
    have hle : dualFnₑ ocp s lam ≤ lagrangianₑ ocp s π₀ lam := by
      rw [dualFnₑ_def]; exact iInf_le _ π₀
    have hfin0 : lagrangianₑ ocp s π₀ lam < ⊤ := by
      rw [lagrangianₑ_eq_coe ocp (augCostₑ_lt_top ocp s π₀)]
      exact EReal.coe_lt_top (augCost ocp s π₀ + lam * (augRisk ocp s π₀ - ocp.eps))
    exact (hle.trans_lt hfin0).ne
  have hinf : (⨅ π : AugPolicy n m ocp.inputSet,
      augCostₑ ocp s π + ((lam * augRisk ocp s π : ℝ) : EReal)) =
      dualFnₑ ocp s lam + ((lam * ocp.eps : ℝ) : EReal) := by
    simp_rw [hterm]
    refine le_antisymm ?_ ?_
    · rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
        dualFnₑ_def]
      refine le_iInf fun π ↦
        (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
          (Or.inl (EReal.coe_ne_top _))).mpr (iInf_le _ π)
    · refine le_iInf fun π ↦ ?_
      have hle : dualFnₑ ocp s lam ≤ lagrangianₑ ocp s π lam := by
        rw [dualFnₑ_def]; exact iInf_le _ π
      exact add_le_add hle le_rfl
  rw [dpValue_def, hinf, dualFn_def, ← EReal.coe_toReal htop hne, ← EReal.coe_add,
    EReal.toReal_coe, EReal.toReal_coe]

end DPDefs

section DPBounds
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

private lemma augStep_psi_add_xi (s : AugState n) (u : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin q)) :
    ((if (augStep ocp s u d).psi then (1 : ℝ) else 0) +
      (if (augStep ocp s u d).xi then 1 else 0)) = if s.xi then 1 else 0 := by
  simp only [augStep_psi, augStep_xi]
  cases hxi : s.xi <;> cases hdec : @decide (ocp.dynamics s.x u d ∈ ocp.safeSet)
    (Classical.propDecidable _) <;> simp

/-- Nonnegativity $0 \le J_h(s, \lambda)$ for all $\lambda \ge 0$. -/
theorem dpIter_nonneg [IsContinuousOCP ocp] (h : ℕ) (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ dpIter ocp h s lam := by
  induction h generalizing s with
  | zero => simp
  | succ k ih =>
    rw [dpIter_succ]
    obtain ⟨u₀, hu₀⟩ := IsContinuousOCP.nonempty_inputSet (ocp := ocp)
    refine le_csInf ⟨_, u₀, hu₀, rfl⟩ ?_
    rintro _ ⟨u, _, rfl⟩
    exact add_nonneg (add_nonneg (mul_nonneg s.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg _ _))
      (mul_nonneg hlam (by split_ifs <;> norm_num))) (integral_nonneg fun d ↦ ih _)

/-- Inductive upper bound $J_h(s, \lambda) \le \phi \frac{\bar{\ell}}{1-\gamma} +
\lambda(\psi + \xi)$. -/
theorem dpIter_le_phi_bound [IsContinuousOCP ocp] [IsBoundedStageCost ocp] (h : ℕ) (s : AugState n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp h s lam ≤ s.phi.1 * (stageCostBound ocp / (1 - ocp.gamma)) +
      lam * ((if s.psi then 1 else 0) + (if s.xi then 1 else 0)) := by
  induction h generalizing s with
  | zero =>
    simp only [dpIter_zero]
    exact add_nonneg (mul_nonneg s.phi.2.1 (div_nonneg (stageCostBound_nonneg ocp)
      (IsDiscountedRiskOCP.one_sub_gamma_pos ocp).le))
      (mul_nonneg hlam (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))
  | succ k ih =>
    rw [dpIter_succ]
    obtain ⟨u₀, hu₀⟩ := IsContinuousOCP.nonempty_inputSet (ocp := ocp)
    refine (csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hu₀)).trans ?_
    · rintro _ ⟨u, _, rfl⟩
      exact add_nonneg (add_nonneg (mul_nonneg s.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg _ _))
        (mul_nonneg hlam (by split_ifs <;> norm_num)))
        (integral_nonneg fun d ↦ dpIter_nonneg ocp k _ hlam)
    · have hint : ∫ d, dpIter ocp k (augStep ocp s u₀ d) lam ∂(ocp.distLaw : Measure _) ≤
          (gammaPhi ocp s.phi).1 * (stageCostBound ocp / (1 - ocp.gamma)) +
            lam * (if s.xi then 1 else 0) := by
        refine (integral_mono_of_nonneg (ae_of_all _ fun d ↦ dpIter_nonneg ocp k _ hlam)
          (integrable_const _) (ae_of_all _ fun d ↦ ?_)).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
        simpa only [augStep_phi, augStep_psi_add_xi] using ih (augStep ocp s u₀ d)
      have hphi0 : 0 ≤ s.phi.1 := s.phi.2.1
      have hcost : s.phi.1 * ocp.stageCost s.x u₀ +
          (gammaPhi ocp s.phi).1 * (stageCostBound ocp / (1 - ocp.gamma)) ≤
          s.phi.1 * (stageCostBound ocp / (1 - ocp.gamma)) := by
        rw [gammaPhi_coe]
        have h1 : ocp.stageCost s.x u₀ ≤ stageCostBound ocp :=
          stageCost_le_stageCostBound ocp s.x u₀
        have h2 : stageCostBound ocp + ocp.gamma * (stageCostBound ocp / (1 - ocp.gamma)) =
            stageCostBound ocp / (1 - ocp.gamma) := by
          have hg := IsDiscountedRiskOCP.one_sub_gamma_ne_zero ocp; field_simp; ring
        calc s.phi.1 * ocp.stageCost s.x u₀ +
              ocp.gamma * s.phi.1 * (stageCostBound ocp / (1 - ocp.gamma))
          _ ≤ s.phi.1 * stageCostBound ocp +
              ocp.gamma * s.phi.1 * (stageCostBound ocp / (1 - ocp.gamma)) := by gcongr
          _ = s.phi.1 * (stageCostBound ocp +
              ocp.gamma * (stageCostBound ocp / (1 - ocp.gamma))) := by ring
          _ = s.phi.1 * (stageCostBound ocp / (1 - ocp.gamma)) := by rw [h2]
      linarith

/-- Uniform upper bound $J_h(s, \lambda) \le \frac{\bar{\ell}}{1 - \gamma} + 2\lambda$. -/
theorem dpIter_le_two_lam [IsContinuousOCP ocp] [IsBoundedStageCost ocp] (h : ℕ) (s : AugState n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp h s lam ≤ stageCostBound ocp / (1 - ocp.gamma) + 2 * lam := by
  refine (dpIter_le_phi_bound ocp h s hlam).trans ?_
  have h1 : s.phi.1 * (stageCostBound ocp / (1 - ocp.gamma)) ≤
      stageCostBound ocp / (1 - ocp.gamma) :=
    mul_le_of_le_one_left (div_nonneg (stageCostBound_nonneg ocp)
      (IsDiscountedRiskOCP.one_sub_gamma_pos ocp).le) s.phi.2.2
  have h2 : (if s.psi then (1 : ℝ) else 0) + (if s.xi then 1 else 0) ≤ 2 := by
    split_ifs <;> norm_num
  nlinarith

/-- Tight upper bound $J_h(s, \lambda) \le \frac{\bar{\ell}}{1 - \gamma} + \lambda$ when
$\neg(s.\xi \land s.\psi)$. -/
theorem dpIter_le_one_lam [IsContinuousOCP ocp] [IsBoundedStageCost ocp] (h : ℕ)
    {s : AugState n} (hs : ¬(s.xi = true ∧ s.psi = true)) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp h s lam ≤ stageCostBound ocp / (1 - ocp.gamma) + lam := by
  refine (dpIter_le_phi_bound ocp h s hlam).trans ?_
  have h1 : s.phi.1 * (stageCostBound ocp / (1 - ocp.gamma)) ≤
      stageCostBound ocp / (1 - ocp.gamma) :=
    mul_le_of_le_one_left (div_nonneg (stageCostBound_nonneg ocp)
      (IsDiscountedRiskOCP.one_sub_gamma_pos ocp).le) s.phi.2.2
  have h2 : (if s.psi then (1 : ℝ) else 0) + (if s.xi then 1 else 0) ≤ 1 := by
    cases hxi : s.xi <;> cases hpsi : s.psi <;> simp_all
  nlinarith

end DPBounds

/-! ### 2. Binary-State Monotonicity and Global Lower Semicontinuity -/

section DPLowerSemicontinuous
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
  [IsContinuousOCP ocp] [IsBoundedStageCost ocp]

private lemma dpIter_binary_order_step {k : ℕ}
    (hm_k : ∀ {lam : ℝ}, 0 ≤ lam → Measurable (fun s : AugState n ↦ dpIter ocp k s lam))
    (ih : ∀ (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) {lam : ℝ}, 0 ≤ lam →
      dpIter ocp k ⟨x, false, true, φ⟩ lam ≤ dpIter ocp k ⟨x, false, false, φ⟩ lam + lam ∧
      dpIter ocp k ⟨x, true, false, φ⟩ lam ≤ dpIter ocp k ⟨x, false, false, φ⟩ lam + lam ∧
      dpIter ocp k ⟨x, true, false, φ⟩ lam ≤ dpIter ocp k ⟨x, false, true, φ⟩ lam)
    (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp (k + 1) ⟨x, false, true, φ⟩ lam ≤
      dpIter ocp (k + 1) ⟨x, false, false, φ⟩ lam + lam ∧
    dpIter ocp (k + 1) ⟨x, true, false, φ⟩ lam ≤
      dpIter ocp (k + 1) ⟨x, false, false, φ⟩ lam + lam ∧
    dpIter ocp (k + 1) ⟨x, true, false, φ⟩ lam ≤
      dpIter ocp (k + 1) ⟨x, false, true, φ⟩ lam := by
  have h1 : dpIter ocp (k + 1) ⟨x, false, true, φ⟩ lam ≤
      dpIter ocp (k + 1) ⟨x, false, false, φ⟩ lam + lam := by
    obtain ⟨u₀, hu₀⟩ := IsContinuousOCP.nonempty_inputSet (ocp := ocp)
    have hne : ((fun u ↦ (⟨x, false, false, φ⟩ : AugState n).phi.1 * ocp.stageCost x u +
        lam * (if (⟨x, false, false, φ⟩ : AugState n).psi then 1 else 0) +
        ∫ d, dpIter ocp k (augStep ocp ⟨x, false, false, φ⟩ u d) lam
          ∂(ocp.distLaw : Measure _)) '' ocp.inputSet).Nonempty := ⟨_, u₀, hu₀, rfl⟩
    have hbdd_lb : ∀ y ∈ ((fun u' ↦ (⟨x, false, true, φ⟩ : AugState n).phi.1 *
        ocp.stageCost x u' + lam * (if (⟨x, false, true, φ⟩ : AugState n).psi then 1 else 0) +
        ∫ d, dpIter ocp k (augStep ocp ⟨x, false, true, φ⟩ u' d) lam
          ∂(ocp.distLaw : Measure _)) '' ocp.inputSet), (0 : ℝ) ≤ y := by
      rintro _ ⟨u', _, rfl⟩
      exact add_nonneg (add_nonneg (mul_nonneg φ.2.1
        (IsDiscountedRiskOCP.stageCost_nonneg (ocp := ocp) x u')) (mul_nonneg hlam zero_le_one))
        (integral_nonneg fun d ↦ dpIter_nonneg ocp k _ hlam)
    have hbdd : BddBelow ((fun u' ↦ (⟨x, false, true, φ⟩ : AugState n).phi.1 *
        ocp.stageCost x u' + lam * (if (⟨x, false, true, φ⟩ : AugState n).psi then 1 else 0) +
        ∫ d, dpIter ocp k (augStep ocp ⟨x, false, true, φ⟩ u' d) lam
          ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) := ⟨0, hbdd_lb⟩
    have hsub : dpIter ocp (k + 1) ⟨x, false, true, φ⟩ lam - lam ≤
        dpIter ocp (k + 1) ⟨x, false, false, φ⟩ lam := by
      rw [dpIter_succ, dpIter_succ]
      refine le_csInf hne ?_
      rintro _ ⟨u, hu, rfl⟩
      have hstep : ∀ d, augStep ocp ⟨x, false, true, φ⟩ u d =
          augStep ocp ⟨x, false, false, φ⟩ u d := fun d ↦ by
        simp [augStep_def]
      have hle := csInf_le hbdd (mem_image_of_mem _ hu)
      simp only [hstep] at hle
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero] at hle ⊢
      linarith
    linarith
  have h3 : dpIter ocp (k + 1) ⟨x, true, false, φ⟩ lam ≤
      dpIter ocp (k + 1) ⟨x, false, true, φ⟩ lam := by
    rw [dpIter_succ, dpIter_succ]
    obtain ⟨u₀, hu₀⟩ := IsContinuousOCP.nonempty_inputSet (ocp := ocp)
    have hne : ((fun u ↦ (⟨x, false, true, φ⟩ : AugState n).phi.1 * ocp.stageCost x u +
        lam * (if (⟨x, false, true, φ⟩ : AugState n).psi then 1 else 0) +
        ∫ d, dpIter ocp k (augStep ocp ⟨x, false, true, φ⟩ u d) lam
          ∂(ocp.distLaw : Measure _)) '' ocp.inputSet).Nonempty := ⟨_, u₀, hu₀, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨u, hu, rfl⟩
    have hbdd_lb : ∀ y ∈ ((fun u' ↦ (⟨x, true, false, φ⟩ : AugState n).phi.1 *
        ocp.stageCost x u' + lam * (if (⟨x, true, false, φ⟩ : AugState n).psi then 1 else 0) +
        ∫ d, dpIter ocp k (augStep ocp ⟨x, true, false, φ⟩ u' d) lam
          ∂(ocp.distLaw : Measure _)) '' ocp.inputSet), (0 : ℝ) ≤ y := by
      rintro _ ⟨u', _, rfl⟩
      exact add_nonneg (add_nonneg (mul_nonneg φ.2.1
        (IsDiscountedRiskOCP.stageCost_nonneg (ocp := ocp) x u')) (by simp))
        (integral_nonneg fun d ↦ dpIter_nonneg ocp k _ hlam)
    have hbdd : BddBelow ((fun u' ↦ (⟨x, true, false, φ⟩ : AugState n).phi.1 *
        ocp.stageCost x u' + lam * (if (⟨x, true, false, φ⟩ : AugState n).psi then 1 else 0) +
        ∫ d, dpIter ocp k (augStep ocp ⟨x, true, false, φ⟩ u' d) lam
          ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) := ⟨0, hbdd_lb⟩
    refine (csInf_le hbdd (mem_image_of_mem _ hu)).trans ?_
    have hm_dp : Measurable (fun d ↦ dpIter ocp k (augStep ocp ⟨x, false, true, φ⟩ u d) lam) :=
      (hm_k hlam).comp ((measurable_augStep ocp).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    have hint : ∫ d, dpIter ocp k (augStep ocp ⟨x, true, false, φ⟩ u d) lam
          ∂(ocp.distLaw : Measure _) ≤
        ∫ d, (dpIter ocp k (augStep ocp ⟨x, false, true, φ⟩ u d) lam + lam)
          ∂(ocp.distLaw : Measure _) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun d ↦ dpIter_nonneg ocp k _ hlam)
        ((integrable_const (stageCostBound ocp / (1 - ocp.gamma) + 3 * lam)).mono'
          (hm_dp.add measurable_const).aestronglyMeasurable (ae_of_all _ fun d ↦ ?_))
        (ae_of_all _ fun d ↦ ?_)
      · rw [Real.norm_of_nonneg (add_nonneg (dpIter_nonneg ocp k _ hlam) hlam)]
        linarith [dpIter_le_two_lam ocp k (augStep ocp ⟨x, false, true, φ⟩ u d) hlam]
      · dsimp only
        have hstep0 : augStep ocp ⟨x, false, true, φ⟩ u d =
            ⟨ocp.dynamics x u d, false, false, gammaPhi ocp φ⟩ := by simp [augStep_def]
        rw [hstep0]
        by_cases hx : ocp.dynamics x u d ∈ ocp.safeSet
        · have hstep1 : augStep ocp ⟨x, true, false, φ⟩ u d =
              ⟨ocp.dynamics x u d, true, false, gammaPhi ocp φ⟩ := by simp [augStep_def, hx]
          rw [hstep1]; exact (ih (ocp.dynamics x u d) (gammaPhi ocp φ) hlam).2.1
        · have hstep1 : augStep ocp ⟨x, true, false, φ⟩ u d =
              ⟨ocp.dynamics x u d, false, true, gammaPhi ocp φ⟩ := by simp [augStep_def, hx]
          rw [hstep1]; exact (ih (ocp.dynamics x u d) (gammaPhi ocp φ) hlam).1
    rw [integral_add (Integrable.of_bound hm_dp.aestronglyMeasurable
        (stageCostBound ocp / (1 - ocp.gamma) + 2 * lam) (ae_of_all _ fun d ↦ by
          rw [Real.norm_of_nonneg (dpIter_nonneg ocp k _ hlam)]
          exact dpIter_le_two_lam ocp k _ hlam)) (integrable_const lam),
      integral_const, probReal_univ, one_smul] at hint
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero] at hint ⊢
    linarith
  exact ⟨h1, h3.trans h1, h3⟩

lemma lowerSemicontinuous_integral_of_lsc {α β : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    {F : α → β → ℝ} (hF_meas : ∀ a, Measurable (F a)) (hF_nonneg : ∀ a b, 0 ≤ F a b)
    (hF_bdd : ∀ a, ∃ C : ℝ, ∀ b, F a b ≤ C)
    (hF_lsc : ∀ b, LowerSemicontinuous (fun a ↦ F a b)) :
    LowerSemicontinuous (fun a ↦ ∫ b, F a b ∂μ) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun r ↦
    isSeqClosed_iff_isClosed.mp fun u a hu_mem hu_lim ↦ ?_
  change ∫ b, F a b ∂μ ≤ r
  by_cases hr : r < 0
  · exfalso
    have h0 : (0 : ℝ) ≤ ∫ b, F (u 0) b ∂μ := integral_nonneg fun b ↦ hF_nonneg (u 0) b
    have hm0 : ∫ b, F (u 0) b ∂μ ≤ r := hu_mem 0
    linarith
  · push Not at hr
    have hint_eq : ∀ x : α, ENNReal.ofReal (∫ b, F x b ∂μ) = ∫⁻ b, ENNReal.ofReal (F x b) ∂μ :=
      fun x ↦ by
        obtain ⟨C, hC⟩ := hF_bdd x
        refine ofReal_integral_eq_lintegral_ofReal
          (Integrable.of_bound (hF_meas x).aestronglyMeasurable (max C 0)
            (ae_of_all _ fun b ↦ ?_)) (ae_of_all _ (hF_nonneg x))
        rw [Real.norm_of_nonneg (hF_nonneg x b)]
        exact (hC b).trans (le_max_left C 0)
    have hliminf_le : liminf (fun k ↦ ∫⁻ b, ENNReal.ofReal (F (u k) b) ∂μ) atTop ≤
        ENNReal.ofReal r := by
      refine liminf_le_of_le (by isBoundedDefault) fun c hc ↦ ?_
      rw [eventually_atTop] at hc
      obtain ⟨N, hN⟩ := hc
      calc c ≤ ∫⁻ b, ENNReal.ofReal (F (u N) b) ∂μ := hN N le_rfl
        _ = ENNReal.ofReal (∫ b, F (u N) b ∂μ) := (hint_eq (u N)).symm
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (hu_mem N)
    have hpt : ∀ b : β, ENNReal.ofReal (F a b) ≤
        liminf (fun k ↦ ENNReal.ofReal (F (u k) b)) atTop := fun b ↦ by
      refine le_of_forall_lt fun c hc ↦ ?_
      obtain ⟨c', hcc', hc'a⟩ := exists_between hc
      have hopen : IsOpen {x : α | c' < ENNReal.ofReal (F x b)} := by
        rw [← isClosed_compl_iff]
        have hcompl : {x : α | c' < ENNReal.ofReal (F x b)}ᶜ =
            {x : α | ENNReal.ofReal (F x b) ≤ c'} := by ext x; simp
        rw [hcompl]
        cases c' with
        | top => simp
        | coe y =>
          have heq : {x : α | ENNReal.ofReal (F x b) ≤ (y : ℝ≥0∞)} = {x : α | F x b ≤ y} := by
            ext x; simp [ENNReal.ofReal_le_iff_le_toReal]
          rw [heq]; exact lowerSemicontinuous_iff_isClosed_preimage.mp (hF_lsc b) y
      have hev : ∀ᶠ k in atTop, c' < ENNReal.ofReal (F (u k) b) :=
        hu_lim.eventually (hopen.mem_nhds hc'a)
      exact hcc'.trans_le (le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ hk ↦ hk.le))
    have hfatou : ∫⁻ b, ENNReal.ofReal (F a b) ∂μ ≤ ENNReal.ofReal r :=
      (lintegral_mono hpt).trans ((lintegral_liminf_le fun k ↦
        (hF_meas (u k)).ennreal_ofReal).trans hliminf_le)
    rw [← hint_eq a] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp hfatou

private lemma lowerSemicontinuous_sInf_image_const {X A : Type*} [TopologicalSpace X]
    [TopologicalSpace A] {U : Set A} (hcomp : IsCompact U)
    {G : X → A → ℝ} (hG : LowerSemicontinuous (Function.uncurry G)) :
    LowerSemicontinuous (fun x ↦ sInf (G x '' U)) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp [continuous_const.lowerSemicontinuous]
  have hneg : UpperSemicontinuous (Function.uncurry fun x a ↦ - G x a) := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro r
    have heq : (Function.uncurry fun x a ↦ - G x a) ⁻¹' Ici r =
        Function.uncurry G ⁻¹' Iic (- r) := by
      ext ⟨x, a⟩
      simp only [mem_preimage, mem_Ici, mem_Iic, Function.uncurry]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [heq]; exact lowerSemicontinuous_iff_isClosed_preimage.mp hG (- r)
  have huhc : UpperHemicontinuous (fun _ : X ↦ U) :=
    fun {_} {_} hs ↦ Filter.Eventually.of_forall fun _ ↦ hs
  have husc := MeasureTheory.upperSemicontinuous_correspondenceSup
    (fun _ ↦ hne) (fun _ ↦ hcomp) huhc hneg
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  have heq : (fun x ↦ sInf (G x '' U)) ⁻¹' Iic r =
      MeasureTheory.correspondenceSup (fun _ : X ↦ U) (fun y a ↦ - G y a) ⁻¹' Ici (- r) := by
    ext x
    have hinf : sInf (G x '' U) = - sSup ((fun a ↦ - G x a) '' U) := by
      have hlsc_x : LowerSemicontinuous (G x) :=
        hG.comp ((continuous_const (y := x)).prodMk continuous_id)
      obtain ⟨a₀, ha₀, hmin⟩ := (hlsc_x.lowerSemicontinuousOn U).exists_isMinOn hne hcomp
      have hbdd_below : BddBelow (G x '' U) :=
        ⟨G x a₀, by rintro _ ⟨a, ha, rfl⟩; exact hmin ha⟩
      have hbdd_above : BddAbove ((fun a ↦ - G x a) '' U) :=
        ⟨- G x a₀, by rintro _ ⟨a, ha, rfl⟩; have hxa : G x a₀ ≤ G x a := hmin ha; linarith⟩
      refine le_antisymm ?_ ?_
      · rw [le_neg, csSup_le_iff hbdd_above (hne.image (fun a ↦ - G x a))]
        rintro _ ⟨a, ha, rfl⟩
        linarith [csInf_le hbdd_below (mem_image_of_mem _ ha)]
      · have hle : - sSup ((fun a ↦ - G x a) '' U) ≤ sInf (G x '' U) := by
          refine le_csInf (hne.image (G x)) ?_
          rintro _ ⟨a, ha, rfl⟩
          have hle1 : - G x a ≤ sSup ((fun a ↦ - G x a) '' U) :=
            le_csSup hbdd_above (mem_image_of_mem (fun a ↦ - G x a) ha)
          linarith
        linarith
    simp only [mem_preimage, mem_Iic, mem_Ici, MeasureTheory.correspondenceSup_apply, hinf]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq]; exact upperSemicontinuous_iff_isClosed_preimage.mp husc (- r)

omit [IsBoundedStageCost ocp] in
private lemma lsc_dpIter_step_of_lsc {h : ℕ}
    (hl : LowerSemicontinuous (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp h p.1 p.2.1))
    (hbin : ∀ (x' : EuclideanSpace ℝ (Fin n)) (φ' : Set.Icc (0 : ℝ) 1) {lam : ℝ}, 0 ≤ lam →
      dpIter ocp h ⟨x', true, false, φ'⟩ lam ≤ dpIter ocp h ⟨x', false, true, φ'⟩ lam)
    (d : EuclideanSpace ℝ (Fin q)) :
    LowerSemicontinuous (fun q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
      dpIter ocp h (augStep ocp q.1.1 q.2 d) q.1.2.1) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  have hsplit : (fun q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
      dpIter ocp h (augStep ocp q.1.1 q.2 d) q.1.2.1) ⁻¹' Ioi r =
      ({q | q.1.1.xi = false} ∩ {q | r < dpIter ocp h
        ⟨ocp.dynamics q.1.1.x q.2 d, false, false, gammaPhi ocp q.1.1.phi⟩ q.1.2.1}) ∪
      ({q | q.1.1.xi = true} ∩ ({q | r < dpIter ocp h
        ⟨ocp.dynamics q.1.1.x q.2 d, true, false, gammaPhi ocp q.1.1.phi⟩ q.1.2.1} ∪
        ({q | ocp.dynamics q.1.1.x q.2 d ∉ ocp.safeSet} ∩ {q | r < dpIter ocp h
          ⟨ocp.dynamics q.1.1.x q.2 d, false, true, gammaPhi ocp q.1.1.phi⟩ q.1.2.1}))) := by
    ext q; simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, mem_union, mem_inter_iff]
    cases hxi : q.1.1.xi
    · have hst : augStep ocp q.1.1 q.2 d =
          ⟨ocp.dynamics q.1.1.x q.2 d, false, false, gammaPhi ocp q.1.1.phi⟩ := by
        simp [augStep_def, hxi]
      simp [hst]
    · by_cases hsafe : ocp.dynamics q.1.1.x q.2 d ∈ ocp.safeSet
      · have hst : augStep ocp q.1.1 q.2 d =
            ⟨ocp.dynamics q.1.1.x q.2 d, true, false, gammaPhi ocp q.1.1.phi⟩ := by
          simp [augStep_def, hxi, hsafe]
        simp [hst, hsafe]
      · have hst : augStep ocp q.1.1 q.2 d =
            ⟨ocp.dynamics q.1.1.x q.2 d, false, true, gammaPhi ocp q.1.1.phi⟩ := by
          simp [augStep_def, hxi, hsafe]
        have hle := hbin (ocp.dynamics q.1.1.x q.2 d) (gammaPhi ocp q.1.1.phi) q.1.2.2
        simp only [hst, hsafe, not_false_eq_true, true_and, Bool.true_eq_false, false_and, false_or]
        exact ⟨fun h' ↦ Or.inr h', fun h' ↦ h'.elim (fun h1 ↦ lt_of_lt_of_le h1 hle) id⟩
  rw [hsplit]
  have hcont_dyn : Continuous (fun q : (AugState n × Set.Ici (0 : ℝ)) ×
      EuclideanSpace ℝ (Fin m) ↦ ocp.dynamics q.1.1.x q.2 d) :=
    (IsContinuousOCP.continuous_dynamics (ocp := ocp)).comp
      (((continuous_augState_x n).comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.prodMk continuous_const))
  have hcont_phi : Continuous (fun q : (AugState n × Set.Ici (0 : ℝ)) ×
      EuclideanSpace ℝ (Fin m) ↦ gammaPhi ocp q.1.1.phi) :=
    (continuous_gammaPhi ocp).comp ((continuous_augState_phi n).comp
      (continuous_fst.comp continuous_fst))
  have hcont_lam : Continuous (fun q : (AugState n × Set.Ici (0 : ℝ)) ×
      EuclideanSpace ℝ (Fin m) ↦ q.1.2) := continuous_snd.comp continuous_fst
  have hopen_xi : ∀ b : Bool, IsOpen {q : (AugState n × Set.Ici (0 : ℝ)) ×
      EuclideanSpace ℝ (Fin m) | q.1.1.xi = b} := fun b ↦
    (isOpen_discrete {b}).preimage ((continuous_augState_xi n).comp
      (continuous_fst.comp continuous_fst))
  have hopen_mk : ∀ b1 b2 : Bool, IsOpen {q : (AugState n × Set.Ici (0 : ℝ)) ×
      EuclideanSpace ℝ (Fin m) | r < dpIter ocp h
        ⟨ocp.dynamics q.1.1.x q.2 d, b1, b2, gammaPhi ocp q.1.1.phi⟩ q.1.2.1} := fun b1 b2 ↦
    (lowerSemicontinuous_iff_isOpen_preimage.mp hl r).preimage
      ((continuous_augState_mk hcont_dyn continuous_const continuous_const hcont_phi).prodMk
        hcont_lam)
  exact ((hopen_xi false).inter (hopen_mk false false)).union
    ((hopen_xi true).inter ((hopen_mk true false).union
      (((IsContinuousOCP.isClosed_safeSet (ocp := ocp)).isOpen_compl.preimage hcont_dyn).inter
        (hopen_mk false true))))

omit [IsDiscountedRiskOCP ocp] [IsBoundedStageCost ocp] in
lemma continuous_dpStageObj_base :
    Continuous (fun q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
      q.1.1.phi.1 * ocp.stageCost q.1.1.x q.2 +
        q.1.2.1 * (if q.1.1.psi then 1 else 0)) :=
  (((continuous_subtype_val.comp ((continuous_augState_phi n).comp
    (continuous_fst.comp continuous_fst))).mul
    ((IsContinuousOCP.continuous_stageCost (ocp := ocp)).comp
      (((continuous_augState_x n).comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd))).add
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
      ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        ((continuous_augState_psi n).comp (continuous_fst.comp continuous_fst)))))

private lemma lowerSemicontinuous_dpIter_and_stageObj_and_bin (h : ℕ) :
    LowerSemicontinuous (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp h p.1 p.2.1) ∧
    LowerSemicontinuous (fun q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
      dpStageObj ocp h q.1.1 q.2 q.1.2.1) ∧
    (∀ (x : EuclideanSpace ℝ (Fin n)) (φ : Set.Icc (0 : ℝ) 1) {lam : ℝ}, 0 ≤ lam →
      dpIter ocp h ⟨x, false, true, φ⟩ lam ≤ dpIter ocp h ⟨x, false, false, φ⟩ lam + lam ∧
      dpIter ocp h ⟨x, true, false, φ⟩ lam ≤ dpIter ocp h ⟨x, false, false, φ⟩ lam + lam ∧
      dpIter ocp h ⟨x, true, false, φ⟩ lam ≤ dpIter ocp h ⟨x, false, true, φ⟩ lam) := by
  induction h with
  | zero =>
    have hl0 : LowerSemicontinuous
        (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp 0 p.1 p.2.1) := by
      simpa using continuous_const.lowerSemicontinuous
    have hc_stage : Continuous (fun q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
        dpStageObj ocp 0 q.1.1 q.2 q.1.2.1) := by
      have heq : (fun q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
          dpStageObj ocp 0 q.1.1 q.2 q.1.2.1) = fun q ↦
          q.1.1.phi.1 * ocp.stageCost q.1.1.x q.2 +
            q.1.2.1 * (if q.1.1.psi then 1 else 0) := by ext q; simp [dpStageObj_apply]
      rw [heq]; exact continuous_dpStageObj_base ocp
    exact ⟨hl0, hc_stage.lowerSemicontinuous, fun _ _ _ hlam ↦ by simp [hlam]⟩
  | succ k ih =>
    have hm_k : ∀ {lam : ℝ}, 0 ≤ lam → Measurable (fun s : AugState n ↦ dpIter ocp k s lam) :=
      fun {lam} hlam ↦
        (ih.1.comp (continuous_id.prodMk
          (continuous_const (y := (⟨lam, hlam⟩ : Set.Ici (0 : ℝ)))))).measurable
    have hbin_succ := dpIter_binary_order_step ocp hm_k ih.2.2
    have hl_succ : LowerSemicontinuous
        (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp (k + 1) p.1 p.2.1) := by
      have heq : (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp (k + 1) p.1 p.2.1) =
          fun p ↦ sInf ((fun u ↦ dpStageObj ocp k p.1 u p.2.1) '' ocp.inputSet) := by
        ext p; exact dpIter_succ_eq_sInf_dpStageObj ocp k p.1 p.2.1
      rw [heq]
      exact lowerSemicontinuous_sInf_image_const
        (IsContinuousOCP.isCompact_inputSet (ocp := ocp)) ih.2.1
    have hmeas_d : ∀ q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m),
        Measurable (fun d ↦ dpIter ocp (k + 1) (augStep ocp q.1.1 q.2 d) q.1.2.1) := fun q ↦ by
      have hm1 : Measurable (fun d ↦ augStep ocp q.1.1 q.2 d) :=
        (measurable_augStep ocp).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact hl_succ.measurable.comp (hm1.prodMk measurable_const)
    have hint_lsc : LowerSemicontinuous
        (fun q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
          ∫ d, dpIter ocp (k + 1) (augStep ocp q.1.1 q.2 d) q.1.2.1
            ∂(ocp.distLaw : Measure _)) :=
      lowerSemicontinuous_integral_of_lsc (ocp.distLaw : Measure _) hmeas_d
        (fun q _ ↦ dpIter_nonneg ocp (k + 1) _ q.1.2.2)
        (fun q ↦ ⟨stageCostBound ocp / (1 - ocp.gamma) + 2 * q.1.2.1,
          fun _ ↦ dpIter_le_two_lam ocp (k + 1) _ q.1.2.2⟩)
        (lsc_dpIter_step_of_lsc ocp hl_succ (fun x' φ' {lam} hlam ↦ (hbin_succ x' φ' hlam).2.2))
    have hstage : LowerSemicontinuous (fun q : (AugState n × Set.Ici (0 : ℝ)) ×
        EuclideanSpace ℝ (Fin m) ↦ dpStageObj ocp (k + 1) q.1.1 q.2 q.1.2.1) := by
      simpa only [dpStageObj_apply] using
        (continuous_dpStageObj_base ocp).lowerSemicontinuous.add hint_lsc
    exact ⟨hl_succ, hstage, hbin_succ⟩

/-- Key binary-state inequality $J_h(x, 1, 0, \phi, \lambda) \le J_h(x, 0, 1, \phi, \lambda)$
for $\lambda \ge 0$, guaranteeing global lower semicontinuity across $\partial\mathcal{X}$. -/
theorem dpIter_true_false_le_false_true (h : ℕ) (x' : EuclideanSpace ℝ (Fin n))
    (φ' : Set.Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp h ⟨x', true, false, φ'⟩ lam ≤ dpIter ocp h ⟨x', false, true, φ'⟩ lam :=
  ((lowerSemicontinuous_dpIter_and_stageObj_and_bin ocp h).2.2 x' φ' hlam).2.2

/-- Global lower semicontinuity of $(s, \lambda) \mapsto J_h(s, \lambda)$ on
$\mathcal{S} \times \mathbb{R}_{\ge 0}$. -/
theorem lowerSemicontinuous_dpIter (h : ℕ) :
    LowerSemicontinuous (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp h p.1 p.2.1) :=
  (lowerSemicontinuous_dpIter_and_stageObj_and_bin ocp h).1

/-- Joint lower semicontinuity of $(s, \lambda, u) \mapsto G_h(s, u, \lambda)$ on
$(\mathcal{S} \times \mathbb{R}_{\ge 0}) \times \mathbb{R}^m$. -/
theorem lowerSemicontinuous_dpStageObj (h : ℕ) :
    LowerSemicontinuous (fun q : (AugState n × Set.Ici (0 : ℝ)) × EuclideanSpace ℝ (Fin m) ↦
      dpStageObj ocp h q.1.1 q.2 q.1.2.1) :=
  (lowerSemicontinuous_dpIter_and_stageObj_and_bin ocp h).2.1

/-- Attainment of the infimum over compact $\mathcal{U}$ in (`\eqref{eq:dp2}`) at every
$(s, \lambda) \in \mathcal{S} \times \mathbb{R}_{\ge 0}$. -/
theorem exists_isMinOn_dpStageObj (h : ℕ) (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ u ∈ ocp.inputSet, IsMinOn (fun u' ↦ dpStageObj ocp h s u' lam) ocp.inputSet u ∧
      dpStageObj ocp h s u lam = dpIter ocp (h + 1) s lam := by
  have hlsc : LowerSemicontinuous (fun u' ↦ dpStageObj ocp h s u' lam) :=
    (lowerSemicontinuous_dpStageObj ocp h).comp
      ((continuous_const (y := (s, Subtype.mk lam hlam))).prodMk continuous_id)
  obtain ⟨u, hu, hmin⟩ := (hlsc.lowerSemicontinuousOn ocp.inputSet).exists_isMinOn
    (IsContinuousOCP.nonempty_inputSet (ocp := ocp))
    (IsContinuousOCP.isCompact_inputSet (ocp := ocp))
  have hbdd_lb : ∀ y ∈ ((fun u' ↦ dpStageObj ocp h s u' lam) '' ocp.inputSet), (0 : ℝ) ≤ y := by
    rintro _ ⟨u', _, rfl⟩
    exact add_nonneg (add_nonneg
      (mul_nonneg s.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg (ocp := ocp) s.x u'))
      (mul_nonneg hlam (by cases s.psi <;> norm_num)))
      (integral_nonneg fun d ↦ dpIter_nonneg ocp h _ hlam)
  have hbdd : BddBelow ((fun u' ↦ dpStageObj ocp h s u' lam) '' ocp.inputSet) := ⟨0, hbdd_lb⟩
  refine ⟨u, hu, hmin, le_antisymm ?_ ?_⟩
  · exact le_csInf ((IsContinuousOCP.nonempty_inputSet (ocp := ocp)).image _)
      (forall_mem_image.mpr hmin)
  · exact csInf_le hbdd (mem_image_of_mem _ hu)

end DPLowerSemicontinuous

/-! ### 3. Monotone Convergence, Bellman Equation, and Optimal Stationary Markov Policy -/

section DPConvergence
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
  [IsContinuousOCP ocp] [IsBoundedStageCost ocp]

/-- One-step monotonicity $J_h(s, \lambda) \le J_{h+1}(s, \lambda)$ for $\lambda \ge 0$. -/
theorem dpIter_mono_step (h : ℕ) (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp h s lam ≤ dpIter ocp (h + 1) s lam := by
  induction h generalizing s with
  | zero => simp [dpIter_nonneg ocp 1 s hlam]
  | succ k ih =>
    rw [dpIter_succ_eq_sInf_dpStageObj, dpIter_succ_eq_sInf_dpStageObj]
    refine le_csInf ((IsContinuousOCP.nonempty_inputSet (ocp := ocp)).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hbdd_lb : ∀ y ∈ ((fun u' ↦ dpStageObj ocp k s u' lam) '' ocp.inputSet), (0 : ℝ) ≤ y := by
      rintro _ ⟨u', _, rfl⟩
      exact add_nonneg (add_nonneg (mul_nonneg s.phi.2.1
        (IsDiscountedRiskOCP.stageCost_nonneg (ocp := ocp) s.x u'))
        (mul_nonneg hlam (by cases s.psi <;> norm_num)))
        (integral_nonneg fun d ↦ dpIter_nonneg ocp k _ hlam)
    have hbdd : BddBelow ((fun u' ↦ dpStageObj ocp k s u' lam) '' ocp.inputSet) := ⟨0, hbdd_lb⟩
    refine (csInf_le hbdd (mem_image_of_mem _ hu)).trans ?_
    simp only [dpStageObj_apply]
    have hm_step : Measurable (fun d ↦ augStep ocp s u d) :=
      (measurable_augStep ocp).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hm_dp : Measurable (fun d ↦ dpIter ocp k (augStep ocp s u d) lam) :=
      (lowerSemicontinuous_dpIter ocp k).measurable.comp
        (hm_step.prodMk (measurable_const (a := (⟨lam, Set.mem_Ici.mpr hlam⟩ : Set.Ici (0 : ℝ)))))
    have hm_dp1 : Measurable (fun d ↦ dpIter ocp (k + 1) (augStep ocp s u d) lam) :=
      (lowerSemicontinuous_dpIter ocp (k + 1)).measurable.comp
        (hm_step.prodMk (measurable_const (a := (⟨lam, Set.mem_Ici.mpr hlam⟩ : Set.Ici (0 : ℝ)))))
    gcongr
    · exact Integrable.of_bound hm_dp.aestronglyMeasurable
        (stageCostBound ocp / (1 - ocp.gamma) + 2 * lam) (ae_of_all _ fun d ↦ by
          rw [Real.norm_of_nonneg (dpIter_nonneg ocp k _ hlam)]
          exact dpIter_le_two_lam ocp k _ hlam)
    · exact Integrable.of_bound hm_dp1.aestronglyMeasurable
        (stageCostBound ocp / (1 - ocp.gamma) + 2 * lam) (ae_of_all _ fun d ↦ by
          rw [Real.norm_of_nonneg (dpIter_nonneg ocp (k + 1) _ hlam)]
          exact dpIter_le_two_lam ocp (k + 1) _ hlam)
    · exact fun d ↦ ih _

/-- Monotonicity of $h \mapsto J_h(s, \lambda)$ for $\lambda \ge 0$. -/
theorem dpIter_mono (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    Monotone (fun h ↦ dpIter ocp h s lam) :=
  monotone_nat_of_le_succ fun h ↦ dpIter_mono_step ocp h s hlam

/-- One-step policy shift $\pi_{(s_0, u_0)}(h_t) = \pi((s_0, u_0) :: h_t)$ for rollout induction. -/
noncomputable def shiftAugPolicy {U : Set (EuclideanSpace ℝ (Fin m))}
    (π : AugPolicy n m U) (s₀ : AugState n) (u₀ : EuclideanSpace ℝ (Fin m)) :
    AugPolicy n m U where
  kernel t := (π.kernel (t + 1)).comap
    (fun h : AugHist n m t ↦ (Fin.cons (s₀, u₀) h.1, h.2))
    ((Measurable.of_eval fun i ↦ Fin.cases measurable_const
      (fun j ↦ (measurable_pi_apply j).comp measurable_fst) i).prodMk measurable_snd)
  isMarkovKernel _ := Kernel.IsMarkovKernel.comap _ _
  supported_on_inputSet t h := by
    rw [Kernel.comap_apply]; exact π.supported_on_inputSet (t + 1) _

lemma shiftAugPolicy_def {U : Set (EuclideanSpace ℝ (Fin m))}
    (π : AugPolicy n m U) (s₀ : AugState n) (u₀ : EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    (shiftAugPolicy π s₀ u₀).kernel t = (π.kernel (t + 1)).comap
      (fun h : AugHist n m t ↦ (Fin.cons (s₀, u₀) h.1, h.2))
      ((Measurable.of_eval fun i ↦ Fin.cases measurable_const
        (fun j ↦ (measurable_pi_apply j).comp measurable_fst) i).prodMk measurable_snd) := by
  unfold shiftAugPolicy; rfl

private lemma shiftAugPolicy_kernel_apply {U : Set (EuclideanSpace ℝ (Fin m))}
    (π : AugPolicy n m U) (s₀ : AugState n) (u₀ : EuclideanSpace ℝ (Fin m))
    (t : ℕ) (h : AugHist n m t) :
    (shiftAugPolicy π s₀ u₀).kernel t h = π.kernel (t + 1) (Fin.cons (s₀, u₀) h.1, h.2) := by
  rw [shiftAugPolicy_def, Kernel.comap_apply]

lemma shiftAugPolicy_ofStationaryMarkov {U : Set (EuclideanSpace ℝ (Fin m))}
    (μ : AugState n → EuclideanSpace ℝ (Fin m)) (hμ : Measurable μ) (hU : ∀ s, μ s ∈ U)
    (s₀ : AugState n) (u₀ : EuclideanSpace ℝ (Fin m)) :
    shiftAugPolicy (AugPolicy.ofStationaryMarkov μ hμ hU) s₀ u₀ =
      AugPolicy.ofStationaryMarkov μ hμ hU := by
  ext t h; simp [shiftAugPolicy_def, Kernel.comap_apply]

omit [IsContinuousOCP ocp] [IsBoundedStageCost ocp] in
private lemma augTrajLaw_integral_cons (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet)
    (k : ℕ) {F : (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hF_meas : Measurable F) {C : ℝ} (hF_bdd : ∀ w, ‖F w‖ ≤ C) :
    ∫ ω, F (fun i ↦ ω i.1) ∂(augTrajLaw ocp s₀ π).toMeasure =
      ∫ u₀, ∫ d₀, ∫ ω', F (Fin.cons (s₀, u₀) (fun i ↦ ω' i.1))
        ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
        ∂(ocp.distLaw : Measure _) ∂(π.kernel 0 (Fin.elim0, s₀)) := by
  induction k generalizing s₀ π with
  | zero =>
    have hmap0 : ((augTrajLaw ocp s₀ π).toMeasure).map (fun ω ↦ ω 0) =
        (Measure.dirac s₀).prod (π.kernel 0 (Fin.elim0, s₀)) := by
      rw [augTrajLaw_map_zero, augInitMeasure_def]
    have hlhs : ∫ ω, F (fun i : Fin 1 ↦ ω i.1) ∂(augTrajLaw ocp s₀ π).toMeasure =
        ∫ u₀, F (fun _ ↦ (s₀, u₀)) ∂(π.kernel 0 (Fin.elim0, s₀)) := by
      let Φ : AugState n × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ F (fun _ ↦ p)
      have hΦ_meas : Measurable Φ := hF_meas.comp (Measurable.of_eval fun _ ↦ measurable_id)
      have heq : (fun ω : AugTraj n m ↦ F (fun i : Fin 1 ↦ ω i.1)) = fun ω ↦ Φ (ω 0) := by
        funext ω; dsimp only [Φ]; congr 1; funext i; fin_cases i; rfl
      rw [heq, ← integral_map (measurable_pi_apply 0).aemeasurable hΦ_meas.aestronglyMeasurable,
        hmap0, MeasureTheory.integral_prod _ (Integrable.of_bound hΦ_meas.aestronglyMeasurable C
          (ae_of_all _ fun _ ↦ hF_bdd _)), integral_dirac]
    rw [hlhs]
    refine integral_congr_ae (ae_of_all _ fun u₀ ↦ ?_)
    have hrhs1 : ∀ d₀, ∫ ω', F (Fin.cons (s₀, u₀) (fun i : Fin 0 ↦ ω' i.1))
        ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure =
        F (fun _ ↦ (s₀, u₀)) := fun d₀ ↦ by
      have hcon : (fun ω' : AugTraj n m ↦ F (Fin.cons (s₀, u₀) (fun i : Fin 0 ↦ ω' i.1))) =
          fun _ ↦ F (fun _ ↦ (s₀, u₀)) := by
        funext ω'; congr 1; funext i; fin_cases i; simp only [Fin.zero_eta, Fin.cons_zero]
      rw [hcon, integral_const, probReal_univ, one_smul]
    simp_rw [hrhs1, integral_const, probReal_univ, one_smul]
  | succ k ih =>
    let g : (Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m)) →
        AugState n × EuclideanSpace ℝ (Fin m) → ℝ := fun ωPre su' ↦
      F (Fin.snoc (fun i : Fin (k + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩) su')
    have hg_sm : StronglyMeasurable (Function.uncurry g) := by
      have hm_arg : Measurable (fun c : (Π _ : Finset.Iic k,
          AugState n × EuclideanSpace ℝ (Fin m)) × (AugState n × EuclideanSpace ℝ (Fin m)) ↦
          Fin.snoc (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m))
            (fun i : Fin (k + 1) ↦ c.1 ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩) c.2) := by
        refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last] using measurable_snd
        · intro j
          simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply (⟨j.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ j.2)⟩ :
            Finset.Iic k)).comp measurable_fst
      exact (hF_meas.comp hm_arg).stronglyMeasurable
    have hae_g : AEStronglyMeasurable (fun ω : AugTraj n m ↦ g (frestrictLe k ω) (ω (k + 1)))
        (augTrajLaw ocp s₀ π).toMeasure :=
      (hg_sm.measurable.comp
        ((measurable_frestrictLe (X := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) k).prodMk
          (measurable_pi_apply (k + 1)))).aestronglyMeasurable
    have hlhs := augTrajLaw_integral_step (ocp := ocp) (s₀ := s₀) (π := π) k hg_sm
      (Integrable.of_bound hae_g C (ae_of_all _ fun _ ↦ hF_bdd _))
    have hstep_eq : ∀ ω : AugTraj n m, F (fun i : Fin (k + 2) ↦ ω i.1) =
        g (frestrictLe k ω) (ω (k + 1)) := fun ω ↦ by
      dsimp only [g]; congr 1; funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j; simp [Fin.snoc_castSucc, frestrictLe_apply]
    simp_rw [hstep_eq] at hlhs ⊢
    rw [hlhs]
    let G₁ : (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m)) → ℝ := fun w ↦
      ∫ d₁, ∫ u₁, F (Fin.snoc w (augStep ocp (w (Fin.last k)).1
          (w (Fin.last k)).2 d₁, u₁))
        ∂(π.kernel (k + 1) (w, augStep ocp (w (Fin.last k)).1
          (w (Fin.last k)).2 d₁))
        ∂(ocp.distLaw : Measure _)
    have hG₁_meas : Measurable G₁ := by
      have hm_step : Measurable (fun p : (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin q) ↦ augStep ocp (p.1 (Fin.last k)).1
            (p.1 (Fin.last k)).2 p.2) :=
        (measurable_augStep ocp).comp ((measurable_fst.comp ((measurable_pi_apply _).comp
          measurable_fst)).prodMk ((measurable_snd.comp ((measurable_pi_apply _).comp
          measurable_fst)).prodMk measurable_snd))
      have hsnoc_meas : Measurable (fun p : (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m)) ×
          (AugState n × EuclideanSpace ℝ (Fin m)) ↦
          Fin.snoc (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) p.1 p.2) := by
        refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last] using measurable_snd
        · intro j; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
      have hm_eval : StronglyMeasurable (Function.uncurry fun
          (p : (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q))
          u₁ ↦ F (Fin.snoc p.1 (augStep ocp (p.1 (Fin.last k)).1
            (p.1 (Fin.last k)).2 p.2, u₁))) :=
        (hF_meas.comp (hsnoc_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          ((hm_step.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
      have hinner_sm : StronglyMeasurable (Function.uncurry fun
          (w : Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m))
          (d₁ : EuclideanSpace ℝ (Fin q)) ↦
          ∫ u₁, F (Fin.snoc w (augStep ocp (w (Fin.last k)).1
            (w (Fin.last k)).2 d₁, u₁))
            ∂((π.kernel (k + 1)).comap
              (fun p : (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m)) ×
                EuclideanSpace ℝ (Fin q) ↦ (p.1, augStep ocp (p.1 (Fin.last k)).1
                  (p.1 (Fin.last k)).2 p.2)) (measurable_fst.prodMk hm_step) (w, d₁))) :=
        StronglyMeasurable.integral_kernel_prod_right' hm_eval
      have hG₁_eq : G₁ = fun w ↦ ∫ d₁, ∫ u₁, F (Fin.snoc w (augStep ocp (w (Fin.last k)).1
          (w (Fin.last k)).2 d₁, u₁))
          ∂((π.kernel (k + 1)).comap
            (fun p : (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m)) ×
              EuclideanSpace ℝ (Fin q) ↦ (p.1, augStep ocp (p.1 (Fin.last k)).1
                (p.1 (Fin.last k)).2 p.2)) (measurable_fst.prodMk hm_step) (w, d₁))
          ∂(Kernel.const (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m))
            (ocp.distLaw : Measure _) w) := by
        ext w; simp only [G₁, Kernel.comap_apply, Kernel.const_apply]
      rw [hG₁_eq]
      exact (StronglyMeasurable.integral_kernel_prod_right' hinner_sm).measurable
    have hG₁_bdd : ∀ w, ‖G₁ w‖ ≤ C := fun w ↦ by
      refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun d₁ ↦ ?_)).trans_eq
        (by simp [probReal_univ])
      exact (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun u₁ ↦ hF_bdd _)).trans_eq
        (by simp [probReal_univ])
    have hinner1 : ∀ ωPre : Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m),
        ∫ su', g ωPre su' ∂(augStepKernel ocp π k ωPre) =
          G₁ (fun i : Fin (k + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩) :=
      fun ωPre ↦ by
        rw [integral_augStepKernel ocp π k ωPre (f := g ωPre) (Integrable.of_bound
          (hg_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          C (ae_of_all _ fun _ ↦ hF_bdd _))]
        dsimp only [G₁, g]
        refine integral_congr_ae (ae_of_all _ fun d₁ ↦ ?_)
        simp only [Fin.val_last, augHistOfPrefix_def]
    simp_rw [hinner1]
    have hm_proj_k : Measurable (fun ωPre : Π _ : Finset.Iic k,
        AugState n × EuclideanSpace ℝ (Fin m) ↦
        fun i : Fin (k + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply _
    rw [integral_map (measurable_frestrictLe k).aemeasurable
      (hG₁_meas.comp hm_proj_k).aestronglyMeasurable]
    have hfrestr : ∀ ω : AugTraj n m,
        (fun i : Fin (k + 1) ↦ frestrictLe k ω ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩) =
        fun i : Fin (k + 1) ↦ ω i.1 := fun ω ↦ by
      funext i; exact frestrictLe_apply k ω _
    simp_rw [hfrestr]
    rw [ih s₀ π hG₁_meas hG₁_bdd]
    refine integral_congr_ae (ae_of_all _ fun u₀ ↦ ?_)
    cases k with
    | zero =>
      dsimp only
      have hcon0 : (fun ω' : AugTraj n m ↦ G₁ (Fin.cons (s₀, u₀) (fun i : Fin 0 ↦ ω' i.1))) =
          fun _ ↦ G₁ (Fin.cons (s₀, u₀) Fin.elim0) := by
        funext ω'; congr 1; funext i; refine Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      simp_rw [hcon0, integral_const, probReal_univ, one_smul]
      rw [integral_const, probReal_univ, one_smul]
      dsimp only [G₁]
      refine integral_congr_ae (ae_of_all _ fun d₀ ↦ ?_)
      let s₁ := augStep ocp s₀ u₀ d₀
      let π₁ := shiftAugPolicy π s₀ u₀
      have hmap0 : ((augTrajLaw ocp s₁ π₁).toMeasure).map (fun ω' ↦ ω' 0) =
          (Measure.dirac s₁).prod (π₁.kernel 0 (Fin.elim0, s₁)) := by
        rw [augTrajLaw_map_zero, augInitMeasure_def]
      let Φ : AugState n × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
        F (Fin.cons (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) (s₀, u₀) (fun _ ↦ p))
      have hΦ_meas : Measurable Φ := hF_meas.comp (Measurable.of_eval fun i ↦
        Fin.cases measurable_const (fun _ ↦ measurable_id) i)
      have heq0 : (fun ω' : AugTraj n m ↦ F (Fin.cons (s₀, u₀) (fun i : Fin 1 ↦ ω' i.1))) =
          fun ω' ↦ Φ (ω' 0) := by
        funext ω'; dsimp only [Φ]; congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i
        fin_cases j; rfl
      simp_rw [heq0]
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hΦ_meas.aestronglyMeasurable,
        hmap0, MeasureTheory.integral_prod _ (Integrable.of_bound hΦ_meas.aestronglyMeasurable C
          (ae_of_all _ fun _ ↦ hF_bdd _)), integral_dirac]
      dsimp only [Φ, s₁, π₁]
      rw [shiftAugPolicy_kernel_apply]
      simp only [Fin.last]
      refine integral_congr_ae (ae_of_all _ fun u₁ ↦ ?_)
      dsimp only
      congr 1; funext i; fin_cases i
      · rfl
      · exact Fin.snoc_last _ _
    | succ m' =>
      refine integral_congr_ae (ae_of_all _ fun d₀ ↦ ?_)
      let s₁ := augStep ocp s₀ u₀ d₀
      let π₁ := shiftAugPolicy π s₀ u₀
      let g' : (Π _ : Finset.Iic m', AugState n × EuclideanSpace ℝ (Fin m)) →
          AugState n × EuclideanSpace ℝ (Fin m) → ℝ := fun ωPre su' ↦
        F (Fin.cons (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) (s₀, u₀)
          (Fin.snoc (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m))
            (fun i : Fin (m' + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩) su'))
      have hg'_sm : StronglyMeasurable (Function.uncurry g') := by
        have hm_arg' : Measurable (fun c : (Π _ : Finset.Iic m',
            AugState n × EuclideanSpace ℝ (Fin m)) × (AugState n × EuclideanSpace ℝ (Fin m)) ↦
            Fin.cons (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) (s₀, u₀)
              (Fin.snoc (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m))
                (fun i : Fin (m' + 1) ↦ c.1 ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩)
                c.2)) := by
          refine Measurable.of_eval fun i ↦ Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ ?_ j) i
          · simp only [Fin.cons_zero]; exact measurable_const
          · simp only [Fin.cons_succ, Fin.snoc_last]; exact measurable_snd
          · intro l; simp only [Fin.cons_succ, Fin.snoc_castSucc]
            exact (measurable_pi_apply _).comp measurable_fst
        exact (hF_meas.comp hm_arg').stronglyMeasurable
      have hae_g' : AEStronglyMeasurable
          (fun ω : AugTraj n m ↦ g' (frestrictLe m' ω) (ω (m' + 1)))
          (augTrajLaw ocp s₁ π₁).toMeasure :=
        (hg'_sm.measurable.comp
          ((measurable_frestrictLe (X := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) m').prodMk
            (measurable_pi_apply (m' + 1)))).aestronglyMeasurable
      have hrhs_step := augTrajLaw_integral_step (ocp := ocp) (s₀ := s₁) (π := π₁) m' hg'_sm
        (Integrable.of_bound hae_g' C (ae_of_all _ fun _ ↦ hF_bdd _))
      have hstep'_eq : ∀ ω' : AugTraj n m,
          F (Fin.cons (s₀, u₀) (fun i : Fin (m' + 2) ↦ ω' i.1)) =
          g' (frestrictLe m' ω') (ω' (m' + 1)) := fun ω' ↦ by
        dsimp only [g']; congr 1; funext i
        refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ ?_ j) i <;> simp [frestrictLe]
      simp_rw [hstep'_eq] at hrhs_step ⊢
      rw [hrhs_step]
      have hinner2 : ∀ ωPre : Π _ : Finset.Iic m', AugState n × EuclideanSpace ℝ (Fin m),
          ∫ su', g' ωPre su' ∂(augStepKernel ocp π₁ m' ωPre) =
            G₁ (Fin.cons (s₀, u₀) (fun i : Fin (m' + 1) ↦
              ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩)) := fun ωPre ↦ by
        rw [integral_augStepKernel ocp π₁ m' ωPre (f := g' ωPre) (Integrable.of_bound
          (hg'_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          C (ae_of_all _ fun _ ↦ hF_bdd _))]
        dsimp only [G₁, g', π₁]
        simp_rw [shiftAugPolicy_kernel_apply]
        have hcons_last :
            Fin.cons (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) (s₀, u₀)
              (fun i : Fin (m' + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩)
              (Fin.last (m' + 1)) = ωPre ⟨m', Finset.mem_Iic.2 le_rfl⟩ := rfl
        rw [hcons_last]
        refine integral_congr_ae (ae_of_all _ fun d₁ ↦ ?_)
        dsimp only
        congr 1
        · congr 1
          refine Prod.ext ?_ (by simp [augHistOfPrefix_def])
          funext i; refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ ?_ j) i <;>
            simp [augHistOfPrefix_def, Fin.cons_succ]
        · funext u₁
          congr 1; funext i; refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ ?_ j) i
          · simp
          · simp
          · intro l
            rw [Fin.cons_succ, Fin.snoc_castSucc,
              Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
      simp_rw [hinner2]
      have hm_cons_m' : Measurable (fun ωPre : Π _ : Finset.Iic m',
          AugState n × EuclideanSpace ℝ (Fin m) ↦
          Fin.cons (α := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m)) (s₀, u₀)
            (fun i : Fin (m' + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩)) := by
        refine Measurable.of_eval fun i ↦ Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]; exact measurable_const
        · intro j; simp only [Fin.cons_succ]; exact measurable_pi_apply _
      rw [integral_map (measurable_frestrictLe m').aemeasurable
        (hG₁_meas.comp hm_cons_m').aestronglyMeasurable]
      rfl

omit [IsContinuousOCP ocp] [IsBoundedStageCost ocp] in
/-- Stage Lagrangian value $\phi \ell(x, u) + \lambda \psi$. -/
def augStageVal (su : AugState n × EuclideanSpace ℝ (Fin m)) (lam : ℝ) : ℝ :=
  su.1.phi.1 * ocp.stageCost su.1.x su.2 + lam * (if su.1.psi then 1 else 0)

omit [IsDiscountedRiskOCP ocp] [IsContinuousOCP ocp] [IsBoundedStageCost ocp] in
lemma augStageVal_def (su : AugState n × EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    augStageVal ocp su lam =
      su.1.phi.1 * ocp.stageCost su.1.x su.2 + lam * (if su.1.psi then 1 else 0) := by
  unfold augStageVal; rfl

omit [IsDiscountedRiskOCP ocp] [IsContinuousOCP ocp] [IsBoundedStageCost ocp] in
@[simp, grind =] lemma augStageVal_apply (su : AugState n × EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    augStageVal ocp su lam =
      su.1.phi.1 * ocp.stageCost su.1.x su.2 + lam * (if su.1.psi then 1 else 0) := by
  unfold augStageVal; rfl

omit [IsContinuousOCP ocp] [IsBoundedStageCost ocp] in
lemma augStageVal_nonneg (su : AugState n × EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : 0 ≤ lam) : 0 ≤ augStageVal ocp su lam :=
  add_nonneg (mul_nonneg su.1.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg _ _))
    (mul_nonneg hlam (by split_ifs <;> norm_num))

omit [IsContinuousOCP ocp] in
lemma augStageVal_le (su : AugState n × EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : 0 ≤ lam) : augStageVal ocp su lam ≤ stageCostBound ocp + lam := by
  dsimp only [augStageVal]
  have h1 : su.1.phi.1 * ocp.stageCost su.1.x su.2 ≤ stageCostBound ocp :=
    (mul_le_of_le_one_left (IsDiscountedRiskOCP.stageCost_nonneg _ _) su.1.phi.2.2).trans
      (stageCost_le_stageCostBound ocp _ _)
  have h2 : lam * (if su.1.psi then 1 else 0) ≤ lam := by split_ifs <;> linarith
  linarith

omit [IsContinuousOCP ocp] [IsBoundedStageCost ocp] in
lemma measurable_augStageVal (lam : ℝ) :
    Measurable (fun su : AugState n × EuclideanSpace ℝ (Fin m) ↦ augStageVal ocp su lam) := by
  dsimp only [augStageVal]
  have hm_cost : Measurable (fun su : AugState n × EuclideanSpace ℝ (Fin m) ↦
      ocp.stageCost su.1.x su.2) :=
    (IsDiscountedRiskOCP.measurable_stageCost (ocp := ocp)).comp
      ((measurable_augState_x n).comp measurable_fst |>.prodMk measurable_snd)
  have hm_psi : Measurable (fun su : AugState n × EuclideanSpace ℝ (Fin m) ↦
      if su.1.psi then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      ((measurable_augState_psi n).comp measurable_fst)
  have hm_phi : Measurable (fun su : AugState n × EuclideanSpace ℝ (Fin m) ↦ su.1.phi.1) :=
    (continuous_subtype_val.comp ((continuous_augState_phi n).comp continuous_fst)).measurable
  exact (hm_phi.mul hm_cost).add (measurable_const.mul hm_psi)

omit [IsContinuousOCP ocp] in
lemma integrable_finset_range_augStageVal (μ : Measure (AugTraj n m)) [IsProbabilityMeasure μ]
    (H : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω : AugTraj n m ↦ ∑ t ∈ Finset.range H, augStageVal ocp (ω t) lam) μ :=
  Integrable.of_bound (Finset.measurable_sum (Finset.range H) fun t _ ↦
    (measurable_augStageVal ocp lam).comp (measurable_pi_apply t)).aestronglyMeasurable
    (H * (stageCostBound ocp + lam)) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω t) hlam)]
      exact (Finset.sum_le_sum fun t _ ↦ augStageVal_le ocp (ω t) hlam).trans_eq (by simp; ring))

omit [IsContinuousOCP ocp] [IsBoundedStageCost ocp] in
private lemma measurable_integral_fin_augTrajLaw {α : Type*} [MeasurableSpace α]
    (s : α → AugState n) (π : α → AugPolicy n m ocp.inputSet) (k : ℕ)
    {F : α → (Fin k → AugState n × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hf_meas : Measurable (Function.uncurry F)) {C : ℝ} (hf_bdd : ∀ a w, ‖F a w‖ ≤ C)
    (hs : Measurable s)
    (hker : ∀ t : ℕ, Measurable (fun p : α × AugHist n m t ↦ (π p.1).kernel t p.2)) :
    Measurable (fun a ↦ ∫ ω', F a (fun i : Fin k ↦ ω' i.1)
      ∂(augTrajLaw ocp (s a) (π a)).toMeasure) := by
  induction k generalizing α s π with
  | zero =>
    have heq0 : ∀ a, ∫ ω', F a (fun i : Fin 0 ↦ ω' i.1)
        ∂(augTrajLaw ocp (s a) (π a)).toMeasure = F a Fin.elim0 := fun a ↦ by
      have hcon : (fun ω' : AugTraj n m ↦ F a (fun i : Fin 0 ↦ ω' i.1)) =
          fun _ ↦ F a Fin.elim0 := by
        funext ω'; congr 1; funext i; exact Fin.elim0 i
      rw [hcon, integral_const, probReal_univ, one_smul]
    simp_rw [heq0]
    exact hf_meas.comp (measurable_id.prodMk measurable_const)
  | succ k ih =>
    have heq_succ : ∀ a, ∫ ω', F a (fun i : Fin (k + 1) ↦ ω' i.1)
        ∂(augTrajLaw ocp (s a) (π a)).toMeasure =
        ∫ u₀, ∫ d₀, ∫ ω', F a (Fin.cons (s a, u₀) (fun i : Fin k ↦ ω' i.1))
          ∂(augTrajLaw ocp (augStep ocp (s a) u₀ d₀) (shiftAugPolicy (π a) (s a) u₀)).toMeasure
          ∂(ocp.distLaw : Measure _) ∂((π a).kernel 0 (Fin.elim0, s a)) := fun a ↦
      augTrajLaw_integral_cons ocp (s a) (π a) k
        (hf_meas.comp (measurable_const.prodMk measurable_id)) (hf_bdd a)
    simp_rw [heq_succ]
    let β := (α × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q)
    let s' : β → AugState n := fun q ↦ augStep ocp (s q.1.1) q.1.2 q.2
    let π' : β → AugPolicy n m ocp.inputSet := fun q ↦ shiftAugPolicy (π q.1.1) (s q.1.1) q.1.2
    let F' : β → (Fin k → AugState n × EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun q w ↦ F q.1.1 (Fin.cons (s q.1.1, q.1.2) w)
    have hsu_meas : Measurable (fun q : β ↦ (s q.1.1, q.1.2)) :=
      (hs.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)
    have hf'_meas : Measurable (Function.uncurry F') :=
      hf_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (Measurable.of_eval fun i ↦ Fin.cases (hsu_meas.comp measurable_fst)
          (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i))
    have hs'_meas : Measurable s' :=
      (measurable_augStep ocp).comp ((hs.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hker' : ∀ t : ℕ, Measurable (fun p : β × AugHist n m t ↦ (π' p.1).kernel t p.2) := by
      intro t
      have hcomp : (fun p : β × AugHist n m t ↦ (π' p.1).kernel t p.2) =
          (fun r : α × AugHist n m (t + 1) ↦ (π r.1).kernel (t + 1) r.2) ∘
            fun p : β × AugHist n m t ↦
              (p.1.1.1, (Fin.cons (s p.1.1.1, p.1.1.2) p.2.1, p.2.2)) := by
        funext p; dsimp only [Function.comp_def, π']; rw [shiftAugPolicy_def, Kernel.comap_apply]
      rw [hcomp]
      exact (hker (t + 1)).comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((Measurable.of_eval fun i ↦ Fin.cases (hsu_meas.comp measurable_fst)
          (fun j ↦ (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) i).prodMk
          (measurable_snd.comp measurable_snd)))
    have hm_d : Measurable (fun p : α × EuclideanSpace ℝ (Fin m) ↦
        ∫ d₀, ∫ ω', F' (p, d₀) (fun i : Fin k ↦ ω' i.1)
          ∂(augTrajLaw ocp (s' (p, d₀)) (π' (p, d₀))).toMeasure ∂(ocp.distLaw : Measure _)) := by
      have hrew : (fun p : α × EuclideanSpace ℝ (Fin m) ↦
          ∫ d₀, ∫ ω', F' (p, d₀) (fun i : Fin k ↦ ω' i.1)
            ∂(augTrajLaw ocp (s' (p, d₀)) (π' (p, d₀))).toMeasure ∂(ocp.distLaw : Measure _)) =
          fun p ↦ ∫ d₀, ∫ ω', F' (p, d₀) (fun i : Fin k ↦ ω' i.1)
            ∂(augTrajLaw ocp (s' (p, d₀)) (π' (p, d₀))).toMeasure
            ∂(Kernel.const (α × EuclideanSpace ℝ (Fin m)) (ocp.distLaw : Measure _) p) := by
        ext p; simp only [Kernel.const_apply]
      rw [hrew]
      exact (StronglyMeasurable.integral_kernel_prod_right'
        (κ := Kernel.const (α × EuclideanSpace ℝ (Fin m)) (ocp.distLaw : Measure _))
        (ih s' π' hf'_meas (fun q _ ↦ hf_bdd q.1.1 _) hs'_meas hker').stronglyMeasurable).measurable
    let K0 : Kernel α (EuclideanSpace ℝ (Fin m)) :=
      { toFun := fun a ↦ (π a).kernel 0 (Fin.elim0, s a)
        measurable' := (hker 0).comp (measurable_id.prodMk (measurable_const.prodMk hs)) }
    let _ : IsMarkovKernel K0 := ⟨fun a ↦ by
      change IsProbabilityMeasure ((π a).kernel 0 (Fin.elim0, s a)); infer_instance⟩
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := K0)
      hm_d.stronglyMeasurable).measurable

omit [IsContinuousOCP ocp] in
lemma measurable_integral_finset_range_augTrajLaw {α : Type*} [MeasurableSpace α]
    (s : α → AugState n) (π : α → AugPolicy n m ocp.inputSet) (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hs : Measurable s)
    (hker : ∀ t : ℕ, Measurable (fun p : α × AugHist n m t ↦ (π p.1).kernel t p.2)) :
    Measurable (fun a ↦ ∫ ω', (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
      ∂(augTrajLaw ocp (s a) (π a)).toMeasure) := by
  let F : α → (Fin k → AugState n × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun _ w ↦ ∑ i : Fin k, augStageVal ocp (w i) lam
  have heq : (fun a ↦ ∫ ω', (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
      ∂(augTrajLaw ocp (s a) (π a)).toMeasure) =
      fun a ↦ ∫ ω', F a (fun i : Fin k ↦ ω' i.1)
        ∂(augTrajLaw ocp (s a) (π a)).toMeasure := by
    ext a; congr 1; ext ω'; exact (Fin.sum_univ_eq_sum_range _ k).symm
  rw [heq]
  refine measurable_integral_fin_augTrajLaw ocp s π k
    (C := k * (stageCostBound ocp + lam)) ?_ ?_ hs hker
  · exact Finset.measurable_sum _ fun i _ ↦
      (measurable_augStageVal ocp lam).comp ((measurable_pi_apply i).comp measurable_snd)
  · intro _ w
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ augStageVal_nonneg ocp (w i) hlam)]
    exact (Finset.sum_le_sum fun i _ ↦ augStageVal_le ocp (w i) hlam).trans_eq (by simp; ring)

omit [IsContinuousOCP ocp] in
lemma augTrajLaw_integral_cons_sum (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet)
    (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (∑ t ∈ Finset.range (k + 1), augStageVal ocp (ω t) lam)
        ∂(augTrajLaw ocp s₀ π).toMeasure =
      ∫ u₀, (augStageVal ocp (s₀, u₀) lam + ∫ d₀, ∫ ω',
        (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
        ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
        ∂(ocp.distLaw : Measure _)) ∂(π.kernel 0 (Fin.elim0, s₀)) := by
  let F : (Fin (k + 1) → AugState n × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun w ↦ ∑ i : Fin (k + 1), augStageVal ocp (w i) lam
  have hF_meas : Measurable F :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_augStageVal ocp lam).comp (measurable_pi_apply i)
  have hF_bdd : ∀ w, ‖F w‖ ≤ (k + 1 : ℕ) * (stageCostBound ocp + lam) := fun w ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ augStageVal_nonneg ocp (w i) hlam)]
    exact (Finset.sum_le_sum fun i _ ↦ augStageVal_le ocp (w i) hlam).trans_eq (by simp; ring)
  have hsplit : (fun ω : AugTraj n m ↦ ∑ t ∈ Finset.range (k + 1), augStageVal ocp (ω t) lam) =
      fun ω ↦ F (fun i : Fin (k + 1) ↦ ω i.1) := by
    ext ω; exact (Fin.sum_univ_eq_sum_range _ (k + 1)).symm
  rw [hsplit, augTrajLaw_integral_cons ocp s₀ π k hF_meas hF_bdd]
  refine integral_congr_ae (ae_of_all _ fun u₀ ↦ ?_)
  dsimp only
  have hterm : ∀ ω' : AugTraj n m,
      F (Fin.cons (s₀, u₀) (fun j : Fin k ↦ ω' j.1)) =
        augStageVal ocp (s₀, u₀) lam + ∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam :=
    fun ω' ↦ by
      dsimp only [F]; rw [Fin.sum_univ_succ, Fin.cons_zero]
      exact congrArg (augStageVal ocp (s₀, u₀) lam + ·)
        (Fin.sum_univ_eq_sum_range (fun t ↦ augStageVal ocp (ω' t) lam) k)
  simp_rw [hterm]
  have hint_w : ∀ d₀, ∫ ω', (augStageVal ocp (s₀, u₀) lam +
      ∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
      ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure =
      augStageVal ocp (s₀, u₀) lam + ∫ ω',
        (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
        ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure := fun d₀ ↦ by
    rw [integral_add (integrable_const _) (integrable_finset_range_augStageVal ocp _ k hlam),
      integral_const, probReal_univ, one_smul]
  simp_rw [hint_w]
  have hm_step : Measurable (fun d₀ ↦ augStep ocp s₀ u₀ d₀) :=
    (measurable_augStep ocp).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hm_d := measurable_integral_finset_range_augTrajLaw ocp
    (fun d₀ ↦ augStep ocp s₀ u₀ d₀) (fun _ ↦ shiftAugPolicy π s₀ u₀) k hlam hm_step
    (fun t ↦ ((shiftAugPolicy π s₀ u₀).kernel t).measurable.comp (measurable_snd))
  rw [integral_add (integrable_const _) (Integrable.of_bound hm_d.aestronglyMeasurable
    (k * (stageCostBound ocp + lam)) (ae_of_all _ fun d₀ ↦ by
      refine (norm_integral_le_of_norm_le_const (C := k * (stageCostBound ocp + lam))
        (ae_of_all _ fun ω' ↦ ?_)).trans_eq (by simp [probReal_univ])
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω' t) hlam)]
      exact (Finset.sum_le_sum fun t _ ↦ augStageVal_le ocp (ω' t) hlam).trans_eq (by simp; ring))),
    integral_const, probReal_univ, one_smul]

lemma dpIter_le_finiteHorizon (h : ℕ) (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp h s₀ lam ≤
      ∫ ω, (∑ t ∈ Finset.range h, augStageVal ocp (ω t) lam)
        ∂(augTrajLaw ocp s₀ π).toMeasure := by
  induction h generalizing s₀ π with
  | zero => simp
  | succ k ih =>
    rw [augTrajLaw_integral_cons_sum ocp s₀ π k hlam]
    have hm_step : ∀ u₀, Measurable (fun d₀ ↦ augStep ocp s₀ u₀ d₀) := fun u₀ ↦
      (measurable_augStep ocp).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hinner : ∀ u₀, dpStageObj ocp k s₀ u₀ lam ≤ augStageVal ocp (s₀, u₀) lam +
        ∫ d₀, ∫ ω', (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
          ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
          ∂(ocp.distLaw : Measure _) := fun u₀ ↦ by
      rw [dpStageObj_apply]
      have hm_d := measurable_integral_finset_range_augTrajLaw ocp
        (fun d₀ ↦ augStep ocp s₀ u₀ d₀) (fun _ ↦ shiftAugPolicy π s₀ u₀) k hlam (hm_step u₀)
        (fun t ↦ ((shiftAugPolicy π s₀ u₀).kernel t).measurable.comp measurable_snd)
      have hint_dp : Integrable (fun d₀ ↦ dpIter ocp k (augStep ocp s₀ u₀ d₀) lam)
          (ocp.distLaw : Measure _) :=
        Integrable.of_bound (((lowerSemicontinuous_dpIter ocp k).measurable.comp
          ((hm_step u₀).prodMk (measurable_const (a := (⟨lam, Set.mem_Ici.mpr hlam⟩ :
            Set.Ici (0 : ℝ)))))).aestronglyMeasurable)
          (stageCostBound ocp / (1 - ocp.gamma) + 2 * lam) (ae_of_all _ fun d₀ ↦ by
            rw [Real.norm_of_nonneg (dpIter_nonneg ocp k _ hlam)]
            exact dpIter_le_two_lam ocp k _ hlam)
      exact add_le_add le_rfl (integral_mono hint_dp
        (Integrable.of_bound hm_d.aestronglyMeasurable (k * (stageCostBound ocp + lam))
          (ae_of_all _ fun d₀ ↦ by
            refine (norm_integral_le_of_norm_le_const (C := k * (stageCostBound ocp + lam))
              (ae_of_all _ fun ω' ↦ ?_)).trans_eq (by simp [probReal_univ])
            rw [Real.norm_of_nonneg
              (Finset.sum_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω' t) hlam)]
            exact (Finset.sum_le_sum fun t _ ↦ augStageVal_le ocp (ω' t) hlam).trans_eq
              (by simp; ring)))
        fun d₀ ↦ ih _ _)
    have hbdd : BddBelow ((fun u' ↦ dpStageObj ocp k s₀ u' lam) '' ocp.inputSet) :=
      ⟨0, by rintro _ ⟨u', _, rfl⟩
             exact add_nonneg (add_nonneg (mul_nonneg s₀.phi.2.1
               (IsDiscountedRiskOCP.stageCost_nonneg _ _))
               (mul_nonneg hlam (by cases s₀.psi <;> norm_num)))
               (integral_nonneg fun d ↦ dpIter_nonneg ocp k _ hlam)⟩
    have hae_u : ∀ᵐ u₀ ∂(π.kernel 0 (Fin.elim0, s₀)), dpIter ocp (k + 1) s₀ lam ≤
        augStageVal ocp (s₀, u₀) lam + ∫ d₀, ∫ ω',
          (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
          ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
          ∂(ocp.distLaw : Measure _) := by
      filter_upwards [π.ae_mem_inputSet 0 (Fin.elim0, s₀)] with u₀ hu₀
      rw [dpIter_succ_eq_sInf_dpStageObj]
      exact (csInf_le hbdd (mem_image_of_mem _ hu₀)).trans (hinner u₀)
    have hint_u : Integrable (fun u₀ ↦ augStageVal ocp (s₀, u₀) lam + ∫ d₀, ∫ ω',
        (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
        ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
        ∂(ocp.distLaw : Measure _)) (π.kernel 0 (Fin.elim0, s₀)) := by
      have hm_st : Measurable (fun p : EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin q) ↦ augStep ocp s₀ p.1 p.2) :=
        (measurable_augStep ocp).comp (measurable_const.prodMk
          (measurable_fst.prodMk measurable_snd))
      have hm_ker : ∀ t : ℕ, Measurable (fun p : (EuclideanSpace ℝ (Fin m) ×
          EuclideanSpace ℝ (Fin q)) × AugHist n m t ↦
            (shiftAugPolicy π s₀ p.1.1).kernel t p.2) := by
        intro t
        have hcomp : (fun p : (EuclideanSpace ℝ (Fin m) ×
            EuclideanSpace ℝ (Fin q)) × AugHist n m t ↦
              (shiftAugPolicy π s₀ p.1.1).kernel t p.2) =
            (π.kernel (t + 1)) ∘ fun p : (EuclideanSpace ℝ (Fin m) ×
              EuclideanSpace ℝ (Fin q)) × AugHist n m t ↦
                (Fin.cons (s₀, p.1.1) p.2.1, p.2.2) := by
          funext p; dsimp only [Function.comp_def]; rw [shiftAugPolicy_def, Kernel.comap_apply]
        rw [hcomp]
        exact (π.kernel (t + 1)).measurable.comp ((Measurable.of_eval fun i ↦ Fin.cases
          (measurable_const.prodMk (measurable_fst.comp measurable_fst))
          (fun j ↦ (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) i).prodMk
          (measurable_snd.comp measurable_snd))
      have hm_in := measurable_integral_finset_range_augTrajLaw ocp
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦ augStep ocp s₀ p.1 p.2)
        (fun p ↦ shiftAugPolicy π s₀ p.1) k hlam hm_st hm_ker
      have hm_u : Measurable (fun u₀ ↦ augStageVal ocp (s₀, u₀) lam + ∫ d₀, ∫ ω',
          (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
          ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
          ∂(ocp.distLaw : Measure _)) := by
        have hrew : (fun u₀ ↦ ∫ d₀, ∫ ω', (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
            ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
            ∂(ocp.distLaw : Measure _)) =
            fun u₀ ↦ ∫ d₀, ∫ ω', (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
              ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
              ∂(Kernel.const (EuclideanSpace ℝ (Fin m)) (ocp.distLaw : Measure _) u₀) := by
          ext u₀; simp only [Kernel.const_apply]
        have hker_meas : Measurable (fun u₀ ↦ ∫ d₀, ∫ ω',
            (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
            ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
            ∂(ocp.distLaw : Measure _)) := by
          simp_rw [congrFun hrew]
          exact (StronglyMeasurable.integral_kernel_prod_right'
            (κ := Kernel.const (EuclideanSpace ℝ (Fin m)) (ocp.distLaw : Measure _))
            hm_in.stronglyMeasurable).measurable
        exact ((measurable_augStageVal ocp lam).comp (measurable_const.prodMk measurable_id)).add
          hker_meas
      exact Integrable.of_bound hm_u.aestronglyMeasurable ((k + 1 : ℕ) * (stageCostBound ocp + lam))
        (ae_of_all _ fun u₀ ↦ by
          rw [Real.norm_of_nonneg (add_nonneg (augStageVal_nonneg ocp (s₀, u₀) hlam)
            (integral_nonneg fun d₀ ↦ integral_nonneg fun ω' ↦ Finset.sum_nonneg fun t _ ↦
              augStageVal_nonneg ocp (ω' t) hlam))]
          have h1 := augStageVal_le ocp (s₀, u₀) hlam
          have h2 : ∫ d₀, ∫ ω', (∑ t ∈ Finset.range k, augStageVal ocp (ω' t) lam)
              ∂(augTrajLaw ocp (augStep ocp s₀ u₀ d₀) (shiftAugPolicy π s₀ u₀)).toMeasure
              ∂(ocp.distLaw : Measure _) ≤ k * (stageCostBound ocp + lam) := by
            refine (integral_mono_of_nonneg (ae_of_all _ fun d₀ ↦ integral_nonneg fun ω' ↦
              Finset.sum_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω' t) hlam)
              (integrable_const _) (ae_of_all _ fun d₀ ↦ ?_)).trans_eq
              (by rw [integral_const, probReal_univ, one_smul])
            refine (integral_mono_of_nonneg (ae_of_all _ fun ω' ↦
              Finset.sum_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω' t) hlam)
              (integrable_const _) (ae_of_all _ fun ω' ↦ ?_)).trans_eq
              (by rw [integral_const, probReal_univ, one_smul])
            exact (Finset.sum_le_sum fun t _ ↦ augStageVal_le ocp (ω' t) hlam).trans_eq
              (by simp; ring)
          push_cast; linarith)
    exact (integral_mono_ae (integrable_const _) hint_u hae_u).trans_eq'
      (by rw [integral_const, probReal_univ, one_smul])

omit [IsContinuousOCP ocp] in
private lemma finiteHorizon_le_augCost_add_mul_augRisk (h : ℕ) (s₀ : AugState n)
    (π : AugPolicy n m ocp.inputSet) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (∑ t ∈ Finset.range h, augStageVal ocp (ω t) lam)
        ∂(augTrajLaw ocp s₀ π).toMeasure ≤
      augCost ocp s₀ π + lam * augRisk ocp s₀ π := by
  have hint_fh := integrable_finset_range_augStageVal ocp (augTrajLaw ocp s₀ π).toMeasure h hlam
  have hof : ENNReal.ofReal (∫ ω, (∑ t ∈ Finset.range h, augStageVal ocp (ω t) lam)
      ∂(augTrajLaw ocp s₀ π).toMeasure) =
      ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range h, augStageVal ocp (ω t) lam)
        ∂(augTrajLaw ocp s₀ π).toMeasure :=
    ofReal_integral_eq_lintegral_ofReal hint_fh
      (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω t) hlam)
  have hpt : ∀ ω : AugTraj n m,
      ENNReal.ofReal (∑ t ∈ Finset.range h, augStageVal ocp (ω t) lam) ≤
        (∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) +
          ENNReal.ofReal lam * (∑' t : ℕ, if (ω t).1.psi then (1 : ℝ≥0∞) else 0) := fun ω ↦ by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω t) hlam]
    have hsplit : ∑ t ∈ Finset.range h, ENNReal.ofReal (augStageVal ocp (ω t) lam) =
        (∑ t ∈ Finset.range h, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) +
          ENNReal.ofReal lam * (∑ t ∈ Finset.range h, if (ω t).1.psi then (1 : ℝ≥0∞) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [augStageVal]
      rw [ENNReal.ofReal_add (mul_nonneg (ω t).1.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg _ _))
        (mul_nonneg hlam (by cases (ω t).1.psi <;> norm_num))]
      congr 1; cases (ω t).1.psi <;> simp
    rw [hsplit]
    exact add_le_add (sum_le_tsum _)
      (mul_le_mul_of_nonneg_left (sum_le_tsum _) (bot_le (a := ENNReal.ofReal lam)))
  have hm_c : ∀ t : ℕ, Measurable (fun ω : AugTraj n m ↦
      ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) := fun t ↦
    ENNReal.measurable_ofReal.comp (((continuous_subtype_val.comp ((continuous_augState_phi n).comp
      continuous_fst)).measurable.mul ((IsDiscountedRiskOCP.measurable_stageCost
      (ocp := ocp)).comp ((measurable_augState_x n).comp measurable_fst |>.prodMk
      measurable_snd))).comp (measurable_pi_apply t))
  have hm_r : ∀ t : ℕ, Measurable (fun ω : AugTraj n m ↦
      if (ω t).1.psi then (1 : ℝ≥0∞) else 0) := fun t ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ≥0∞) else 0)).comp
      ((measurable_augState_psi n).comp (measurable_fst.comp (measurable_pi_apply t)))
  have hlin : ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range h, augStageVal ocp (ω t) lam)
      ∂(augTrajLaw ocp s₀ π).toMeasure ≤
      (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)
        ∂(augTrajLaw ocp s₀ π).toMeasure) +
        ENNReal.ofReal lam * augRiskENN ocp s₀ π := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (Measurable.tsum hm_c),
      lintegral_const_mul _ (Measurable.tsum hm_r), augRiskENN_def]
  have hcost_fin : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)
      ∂(augTrajLaw ocp s₀ π).toMeasure) ≠ ⊤ := by
    have hlt := augCostₑ_lt_top ocp s₀ π
    rw [augCostₑ_def] at hlt
    exact fun htop ↦ by simp [htop] at hlt
  have htot_fin : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)
      ∂(augTrajLaw ocp s₀ π).toMeasure) +
      ENNReal.ofReal lam * augRiskENN ocp s₀ π ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hcost_fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (augRiskENN_ne_top ocp s₀ π)⟩
  rw [← hof] at hlin
  have hreal := ENNReal.toReal_mono htot_fin hlin
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Finset.sum_nonneg fun t _ ↦
      augStageVal_nonneg ocp (ω t) hlam),
    ENNReal.toReal_add hcost_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (augRiskENN_ne_top ocp s₀ π)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam] at hreal
  rw [augCost_def, augCostₑ_def, EReal.toReal_coe_ennreal, augRisk_def]
  exact hreal

/-- Finite-horizon bound $J_h(s, \lambda) \le J(s, \lambda)$ for all $h \in \mathbb{N}$ and
$\lambda \ge 0$. -/
theorem dpIter_le_dpValue (h : ℕ) (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpIter ocp h s lam ≤ dpValue ocp s lam := by
  rw [dpValue_def]
  have hle_coe : ((dpIter ocp h s lam : ℝ) : EReal) ≤
      ⨅ π : AugPolicy n m ocp.inputSet,
        augCostₑ ocp s π + ((lam * augRisk ocp s π : ℝ) : EReal) := by
    refine le_iInf fun π ↦ ?_
    have hfin : augCostₑ ocp s π + ((lam * augRisk ocp s π : ℝ) : EReal) =
        ((augCost ocp s π + lam * augRisk ocp s π : ℝ) : EReal) := by
      rw [← EReal.coe_toReal (augCostₑ_lt_top ocp s π).ne (augCostₑ_ne_bot ocp s π),
        ← EReal.coe_add, augCost_def]
    rw [hfin, EReal.coe_le_coe_iff]
    exact (dpIter_le_finiteHorizon ocp h s π hlam).trans
      (finiteHorizon_le_augCost_add_mul_augRisk ocp h s π hlam)
  have htop : (⨅ π : AugPolicy n m ocp.inputSet,
      augCostₑ ocp s π + ((lam * augRisk ocp s π : ℝ) : EReal)) ≠ ⊤ := by
    obtain ⟨u₀, hu₀⟩ := IsContinuousOCP.nonempty_inputSet (ocp := ocp)
    let π₀ : AugPolicy n m ocp.inputSet :=
      AugPolicy.ofStationaryMarkov (fun _ ↦ u₀) measurable_const (fun _ ↦ hu₀)
    have hfin0 : augCostₑ ocp s π₀ + ((lam * augRisk ocp s π₀ : ℝ) : EReal) < ⊤ :=
      EReal.add_lt_top (augCostₑ_lt_top ocp s π₀).ne (EReal.coe_ne_top _)
    exact ((iInf_le _ π₀).trans_lt hfin0).ne
  have htr := EReal.toReal_le_toReal hle_coe (EReal.coe_ne_bot _) htop
  simpa using htr

end DPConvergence

end Papers.arxiv_2608_01151

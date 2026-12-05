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

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Augmented MDP Equivalence and Infinite-Horizon Feasibility Criteria

Pathwise invariants of the binary memory variables $(\xi_t, \psi_t)$, exact equivalence between
the original chance-constrained problem and the augmented constrained MDP, Section 3.2 feasibility
criteria including mean-square stability under unbounded disturbance support, and a formal
counterexample to the $(\xi_0, \psi_0) = (1, 0)$ initialization when $x_0 \notin \mathcal{X}$.

## Main declarations

- **Pathwise augmented invariants**: `augTrajLaw_ae_xi_eq_decide_all`,
  `augTrajLaw_ae_psi_eq_first_violation`, `augTrajLaw_tsum_psi_eq_indicator`,
  `augRisk_eq_prob_exists_notMem_safeSet`.
- **Policy correspondence & equivalence**: `origHistOfAugHist`, `augPolicyOfOrig`,
  `augHistOfOrigHist`, `origPolicyOfAug`, `augTrajLaw_map_projTraj_augPolicyOfOrig`,
  `augTrajLaw_map_projTraj_origPolicyOfAug`, `origValₑ_eq_augValₑ`, `origVal_eq_augVal`.
- **Feasibility & unbounded-support witness**: `tendsto_firstViolationProb`,
  `meanSquareStable_origRisk_le`, `multiplicativeGaussianOCP`, `unboundedSupport_feasible_witness`.
- **Initialization witness**: `resetUnitOCP`, `initAugState_false_init_counterexample`.

## Source correspondence

`root.tex`: `\label{sec:state_augmentation}`,
`\eqref{eq:aug_dynamics}`, `\eqref{eq:psi_interpret}`, `\eqref{eq:psi_constraint}`,
`\eqref{eq:cc_psi}`, `\eqref{eq:feasibility_condition}`, `\eqref{cc_ocp_aug}`.

## Source notes

See `initAugState_false_init_counterexample`: initializing $s_0' = [x_0^\top, 1, 0, 1]^\top$
when $x_0 \notin \mathcal{X}$ (`root.tex:186, 244`) yields $V^\pi_\mathrm{risk}(s_0') = 0 \ne 1 =
\mathbb{P}_d^\pi(\exists t, x_t \notin \mathcal{X})$ whenever $x_t \in \mathcal{X}$ for all
$t \ge 1$; initializing $s_0 = [x_0^\top, \mathbf{1}_{x_0 \in \mathcal{X}},
\mathbf{1}_{x_0 \notin \mathcal{X}}, 1]^\top$ (`root.tex:170`, `initAugState`) restores exact
equivalence for all $x_0 \in \mathbb{R}^n$.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

/-! ### 1. Pathwise Augmented Invariants -/

section PathwiseInvariants
variable {n m q : ℕ} {ocp : ChanceConstrainedOCP n m q} [IsDiscountedRiskOCP ocp]
  {x₀ : EuclideanSpace ℝ (Fin n)} {π : AugPolicy n m ocp.inputSet}

/-- Almost surely under `augTrajLaw` started at `initAugState ocp x₀`, $\xi_t = 1$ holds if and
only if the trajectory remains inside $\mathcal{X}$ at all steps $0, \dots, t$. -/
theorem augTrajLaw_ae_xi_eq_decide_all :
    ∀ᵐ ω ∂(augTrajLaw ocp (initAugState ocp x₀) π).toMeasure, ∀ t : ℕ,
      ((ω t).1.xi = true ↔ ∀ k ≤ t, (ω k).1.x ∈ ocp.safeSet) := by
  classical
  filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff] with ω h0 hstep t
  induction t with
  | zero =>
    have hxi0 : (ω 0).1.xi = @decide (x₀ ∈ ocp.safeSet) (Classical.propDecidable _) := by
      rw [h0]; exact initAugState_xi ocp x₀
    have hx0 : (ω 0).1.x = x₀ := by rw [h0]; exact initAugState_x ocp x₀
    rw [hxi0, decide_eq_true_iff]
    exact ⟨fun h k hk ↦ by rw [Nat.le_zero.mp hk, hx0]; exact h, fun h ↦ hx0 ▸ h 0 le_rfl⟩
  | succ k ih =>
    rw [(hstep k).1, ih]
    exact ⟨fun ⟨hk, hsucc⟩ j hj ↦ by
        rcases Nat.of_le_succ hj with hle | rfl
        · exact hk j hle
        · exact hsucc,
      fun h ↦ ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h (k + 1) le_rfl⟩⟩

/-- Almost surely under `augTrajLaw` started at `initAugState ocp x₀`, $\psi_t = 1$ holds if and
only if $x_t$ is the first state violating $\mathcal{X}$ (`\eqref{eq:psi_interpret}`). -/
theorem augTrajLaw_ae_psi_eq_first_violation :
    ∀ᵐ ω ∂(augTrajLaw ocp (initAugState ocp x₀) π).toMeasure,
      ((ω 0).1.psi = true ↔ x₀ ∉ ocp.safeSet) ∧
      ∀ t : ℕ, ((ω (t + 1)).1.psi = true ↔
        (ω (t + 1)).1.x ∉ ocp.safeSet ∧ ∀ k ≤ t, (ω k).1.x ∈ ocp.safeSet) := by
  filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff,
    augTrajLaw_ae_xi_eq_decide_all] with ω h0 hstep hxi
  refine ⟨?_, fun t ↦ ?_⟩
  · have hpsi0 : (ω 0).1.psi = !(@decide (x₀ ∈ ocp.safeSet) (Classical.propDecidable _)) := by
      rw [h0]; exact initAugState_psi ocp x₀
    rw [hpsi0, Bool.not_eq_true', decide_eq_false_iff_not]
  · rw [(hstep t).2.1, hxi t, and_comm]

/-- Almost surely under `augTrajLaw` started at `initAugState ocp x₀`, the series
$\sum_{t=0}^\infty \psi_t$ equals the indicator of $\{\exists t, x_t \notin \mathcal{X}\}$. -/
theorem augTrajLaw_tsum_psi_eq_indicator :
    ∀ᵐ ω ∂(augTrajLaw ocp (initAugState ocp x₀) π).toMeasure,
      (∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) =
        @ite _ (∃ t : ℕ, (ω t).1.x ∉ ocp.safeSet) (Classical.propDecidable _) 1 0 := by
  classical
  filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_psi_eq_first_violation] with ω h0 hpsi
  by_cases hex : ∃ t : ℕ, (ω t).1.x ∉ ocp.safeSet
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]
    let t₀ : ℕ := Nat.find hex
    have ht₀_not : (ω t₀).1.x ∉ ocp.safeSet := Nat.find_spec hex
    have ht₀_min : ∀ k < t₀, (ω k).1.x ∈ ocp.safeSet := fun k hk ↦
      Classical.not_not.mp (Nat.find_min hex hk)
    have ht₀_psi : (ω t₀).1.psi = true := by
      cases ht₀_eq : t₀ with
      | zero =>
        rw [hpsi.1]; have hx0 : (ω 0).1.x = x₀ := by rw [h0]; exact initAugState_x ocp x₀
        rw [← hx0, ← ht₀_eq]; exact ht₀_not
      | succ k =>
        rw [hpsi.2 k, ← ht₀_eq]
        exact ⟨ht₀_not, fun j hj ↦ ht₀_min j (ht₀_eq ▸ Nat.lt_succ_of_le hj)⟩
    have hsingle : ∀ t ≠ t₀, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0) = 0 := by
      intro t hne
      have hfalse : (ω t).1.psi = false := by
        rw [Bool.eq_false_iff]; intro htrue
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · cases ht_eq : t with
          | zero =>
            have hx0 : (ω 0).1.x = x₀ := by rw [h0]; exact initAugState_x ocp x₀
            exact ((hpsi.1.mp (ht_eq ▸ htrue)) (hx0 ▸ (ht_eq ▸ ht₀_min t hlt)))
          | succ k => exact ((hpsi.2 k).mp (ht_eq ▸ htrue)).1 (ht_eq ▸ ht₀_min t hlt)
        · cases ht_eq : t with
          | zero => omega
          | succ k =>
            have hle : t₀ ≤ k := by omega
            exact ht₀_not (((hpsi.2 k).mp (ht_eq ▸ htrue)).2 t₀ hle)
      simp [hfalse]
    rw [tsum_eq_single t₀ hsingle, ite_eq_left_iff.mpr (fun h ↦ absurd ht₀_psi h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)]
    have hall : ∀ t : ℕ, (ω t).1.x ∈ ocp.safeSet := fun t ↦
      Classical.not_not.mp fun hnot ↦ hex ⟨t, hnot⟩
    have hzero : ∀ t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0) = 0 := fun t ↦ by
      have hfalse : (ω t).1.psi = false := by
        rw [Bool.eq_false_iff]; intro htrue
        cases t with
        | zero =>
          have hx0 : (ω 0).1.x = x₀ := by rw [h0]; exact initAugState_x ocp x₀
          exact (hpsi.1.mp htrue) (hx0 ▸ hall 0)
        | succ k => exact ((hpsi.2 k).mp htrue).1 (hall (k + 1))
      simp [hfalse]
    simp [hzero]

/-- Extended nonnegative additive risk at `initAugState ocp x₀` equals the trajectory probability
of eventually leaving $\mathcal{X}$. -/
theorem augRiskENN_eq_measure_exists_notMem_safeSet :
    augRiskENN ocp (initAugState ocp x₀) π =
      (augTrajLaw ocp (initAugState ocp x₀) π).toMeasure {ω | ∃ t, (ω t).1.x ∉ ocp.safeSet} := by
  classical
  have hm : MeasurableSet {ω : AugTraj n m | ∃ t, (ω t).1.x ∉ ocp.safeSet} := by
    have heq : {ω : AugTraj n m | ∃ t, (ω t).1.x ∉ ocp.safeSet} =
        ⋃ t : ℕ, (fun ω : AugTraj n m ↦ (ω t).1.x) ⁻¹' ocp.safeSetᶜ := by ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion fun t ↦
      (IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp)).compl.preimage
        ((measurable_augState_x n).comp (measurable_fst.comp (measurable_pi_apply t)))
  rw [augRiskENN_def, lintegral_congr_ae augTrajLaw_tsum_psi_eq_indicator]
  have hind : (fun ω : AugTraj n m ↦
      @ite ℝ≥0∞ (∃ t, (ω t).1.x ∉ ocp.safeSet) (Classical.propDecidable _) 1 0) =
      {ω : AugTraj n m | ∃ t, (ω t).1.x ∉ ocp.safeSet}.indicator 1 := by
    ext ω; by_cases h : ∃ t, (ω t).1.x ∉ ocp.safeSet <;> simp [h]
  rw [hind, lintegral_indicator_one hm]

/-- Real-valued additive risk at `initAugState ocp x₀` equals the infinite-horizon constraint
violation probability (`\eqref{eq:psi_constraint}`). -/
theorem augRisk_eq_prob_exists_notMem_safeSet :
    augRisk ocp (initAugState ocp x₀) π =
      ((augTrajLaw ocp (initAugState ocp x₀) π).toMeasure
        {ω | ∃ t, (ω t).1.x ∉ ocp.safeSet}).toReal := by
  rw [augRisk_def, augRiskENN_eq_measure_exists_notMem_safeSet]

end PathwiseInvariants

/-! ### 2. Policy Correspondence and Exact Problem Equivalence -/

section PolicyCorrespondence
variable {n m q : ℕ}

/-- Project an augmented history to the underlying physical state-action history. -/
def origHistOfAugHist {t : ℕ} (h : AugHist n m t) : OrigHist n m t :=
  (fun i ↦ ((h.1 i).1.x, (h.1 i).2), h.2.x)

lemma origHistOfAugHist_def {t : ℕ} (h : AugHist n m t) :
    origHistOfAugHist h = (fun i ↦ ((h.1 i).1.x, (h.1 i).2), h.2.x) := by
  unfold origHistOfAugHist; rfl

@[fun_prop] lemma measurable_origHistOfAugHist (t : ℕ) :
    Measurable (origHistOfAugHist (n := n) (m := m) (t := t)) :=
  (Measurable.of_eval fun i : Fin t ↦
    ((measurable_augState_x n).comp (measurable_fst.comp
      ((measurable_pi_apply i).comp measurable_fst))).prodMk
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    ((measurable_augState_x n).comp measurable_snd)

/-- Lift an original policy $\pi$ to an augmented policy ignoring $(\xi, \psi, \phi)$. -/
noncomputable def augPolicyOfOrig (ocp : ChanceConstrainedOCP n m q)
    (π : OrigPolicy n m ocp.inputSet) : AugPolicy n m ocp.inputSet where
  kernel t := (π.kernel t).comap origHistOfAugHist (measurable_origHistOfAugHist t)
  isMarkovKernel t := Kernel.IsMarkovKernel.comap _ (measurable_origHistOfAugHist t)
  supported_on_inputSet t h := by
    rw [Kernel.comap_apply]; exact π.supported_on_inputSet t (origHistOfAugHist h)

lemma augPolicyOfOrig_def (ocp : ChanceConstrainedOCP n m q)
    (π : OrigPolicy n m ocp.inputSet) (t : ℕ) :
    (augPolicyOfOrig ocp π).kernel t =
      (π.kernel t).comap origHistOfAugHist (measurable_origHistOfAugHist t) := by
  unfold augPolicyOfOrig; rfl

@[simp, grind =] lemma augPolicyOfOrig_kernel_apply (ocp : ChanceConstrainedOCP n m q)
    (π : OrigPolicy n m ocp.inputSet) (t : ℕ) (h : AugHist n m t) :
    (augPolicyOfOrig ocp π).kernel t h = π.kernel t (origHistOfAugHist h) := by
  rw [augPolicyOfOrig_def, Kernel.comap_apply]

/-- Deterministic one-step update of the augmented state given the next physical state $x'$. -/
noncomputable def augStepState (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
    (xNext : EuclideanSpace ℝ (Fin n)) (s : AugState n) : AugState n := by
  classical
  exact ⟨xNext, s.xi && decide (xNext ∈ ocp.safeSet),
    s.xi && !(decide (xNext ∈ ocp.safeSet)), gammaPhi ocp s.phi⟩

lemma augStepState_def (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
    (xNext : EuclideanSpace ℝ (Fin n)) (s : AugState n) :
    augStepState ocp xNext s = ⟨xNext,
      s.xi && @decide (xNext ∈ ocp.safeSet) (Classical.propDecidable _),
      s.xi && !(@decide (xNext ∈ ocp.safeSet) (Classical.propDecidable _)),
      gammaPhi ocp s.phi⟩ := by
  unfold augStepState; rfl

private lemma augStep_eq_augStepState (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
    (s : AugState n) (u : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin q)) :
    augStep ocp s u d = augStepState ocp (ocp.dynamics s.x u d) s := by
  rw [augStep_def, augStepState_def]

@[fun_prop] private lemma measurable_augStepState (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] :
    Measurable (Function.uncurry (augStepState ocp)) := by
  classical
  have hdec : Measurable (fun p : EuclideanSpace ℝ (Fin n) × AugState n ↦
      @decide (p.1 ∈ ocp.safeSet) (Classical.propDecidable _)) := by
    have hite : (fun p : EuclideanSpace ℝ (Fin n) × AugState n ↦
        @decide (p.1 ∈ ocp.safeSet) (Classical.propDecidable _)) =
        fun p ↦ if p.1 ∈ ocp.safeSet then true else false := by
      funext p; by_cases hp : p.1 ∈ ocp.safeSet <;> simp [hp]
    rw [hite]
    exact Measurable.ite ((IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp)).preimage
      measurable_fst) measurable_const measurable_const
  have hxi : Measurable (fun p : EuclideanSpace ℝ (Fin n) × AugState n ↦ p.2.xi) := by fun_prop
  refine measurable_augState_mk measurable_fst ?_ ?_ ((measurable_gammaPhi ocp).comp (by fun_prop))
  · exact (measurable_of_countable (fun q : Bool × Bool ↦ q.1 && q.2)).comp (hxi.prodMk hdec)
  · exact (measurable_of_countable (fun q : Bool × Bool ↦ q.1 && !q.2)).comp (hxi.prodMk hdec)

/-- Reconstruct the deterministic augmented history along an original history starting from
`initAugState ocp x₀`. -/
noncomputable def augHistOfOrigHist (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
    (x₀ : EuclideanSpace ℝ (Fin n)) : ∀ {t : ℕ}, OrigHist n m t → AugHist n m t
  | 0, _ => (Fin.elim0, initAugState ocp x₀)
  | k + 1, h =>
    let ahPre := augHistOfOrigHist ocp x₀ (Fin.init h.1, (h.1 (Fin.last k)).1)
    (Fin.snoc (α := fun _ : Fin (k + 1) ↦ AugState n × EuclideanSpace ℝ (Fin m))
      ahPre.1 (ahPre.2, (h.1 (Fin.last k)).2), augStepState ocp h.2 ahPre.2)

@[fun_prop] lemma measurable_augHistOfOrigHist (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Measurable (augHistOfOrigHist ocp x₀ (t := t)) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    have hpre : Measurable (fun h : OrigHist n m (k + 1) ↦
        augHistOfOrigHist ocp x₀ (Fin.init h.1, (h.1 (Fin.last k)).1)) :=
      ih.comp ((Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)))
    have hsnoc : Measurable (fun h : OrigHist n m (k + 1) ↦
        Fin.snoc (α := fun _ : Fin (k + 1) ↦ AugState n × EuclideanSpace ℝ (Fin m))
          (augHistOfOrigHist ocp x₀ (Fin.init h.1, (h.1 (Fin.last k)).1)).1
          ((augHistOfOrigHist ocp x₀ (Fin.init h.1, (h.1 (Fin.last k)).1)).2,
            (h.1 (Fin.last k)).2)) := by
      refine Measurable.of_eval fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact (measurable_snd.comp hpre).prodMk
          (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst))
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp (measurable_fst.comp hpre)
    exact hsnoc.prodMk ((measurable_augStepState ocp).comp
      (measurable_snd.prodMk (measurable_snd.comp hpre)))

/-- Project an augmented policy $\pi$ starting at $x_0$ to an original history-dependent policy. -/
noncomputable def origPolicyOfAug (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
    (x₀ : EuclideanSpace ℝ (Fin n)) (π : AugPolicy n m ocp.inputSet) :
    OrigPolicy n m ocp.inputSet where
  kernel t := (π.kernel t).comap (augHistOfOrigHist ocp x₀)
    (measurable_augHistOfOrigHist ocp x₀ t)
  isMarkovKernel t := Kernel.IsMarkovKernel.comap _ (measurable_augHistOfOrigHist ocp x₀ t)
  supported_on_inputSet t h := by
    rw [Kernel.comap_apply]; exact π.supported_on_inputSet t (augHistOfOrigHist ocp x₀ h)

lemma origPolicyOfAug_def (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
    (x₀ : EuclideanSpace ℝ (Fin n)) (π : AugPolicy n m ocp.inputSet) (t : ℕ) :
    (origPolicyOfAug ocp x₀ π).kernel t =
      (π.kernel t).comap (augHistOfOrigHist ocp x₀) (measurable_augHistOfOrigHist ocp x₀ t) := by
  unfold origPolicyOfAug; rfl

@[simp, grind =] lemma origPolicyOfAug_kernel_apply (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (x₀ : EuclideanSpace ℝ (Fin n))
    (π : AugPolicy n m ocp.inputSet) (t : ℕ) (h : OrigHist n m t) :
    (origPolicyOfAug ocp x₀ π).kernel t h = π.kernel t (augHistOfOrigHist ocp x₀ h) := by
  rw [origPolicyOfAug_def, Kernel.comap_apply]

private def projTraj (ω : AugTraj n m) : OrigTraj n m := fun t ↦ ((ω t).1.x, (ω t).2)

@[fun_prop] private lemma measurable_projTraj : Measurable (projTraj (n := n) (m := m)) :=
  Measurable.of_eval fun t ↦
    ((measurable_augState_x n).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
      (measurable_snd.comp (measurable_pi_apply t))

private def projPrefix (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m)) :
    Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  fun i ↦ ((ωPre i).1.x, (ωPre i).2)

@[fun_prop] private lemma measurable_projPrefix (t : ℕ) :
    Measurable (projPrefix (n := n) (m := m) t) :=
  Measurable.of_eval fun i ↦
    ((measurable_augState_x n).comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
      (measurable_snd.comp (measurable_pi_apply i))

private lemma origHistOfAugHist_augHistOfPrefix (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m)) (sNext : AugState n) :
    origHistOfAugHist (augHistOfPrefix t ωPre sNext) =
      origHistOfPrefix t (projPrefix t ωPre) sNext.x := by
  rw [origHistOfAugHist_def, augHistOfPrefix_def, origHistOfPrefix_def]; rfl

private def augHistAt (ω : AugTraj n m) (t : ℕ) : AugHist n m t :=
  (fun i : Fin t ↦ ω i.1, (ω t).1)

private lemma augHistAt_succ_eq_augHistOfPrefix (ω : AugTraj n m) (t : ℕ) (sNext : AugState n) :
    augHistOfPrefix t (frestrictLe t ω) sNext =
      (Fin.snoc (α := fun _ : Fin (t + 1) ↦ AugState n × EuclideanSpace ℝ (Fin m))
        (augHistAt ω t).1 ((augHistAt ω t).2, (ω t).2), sNext) := by
  refine Prod.ext (funext fun i ↦ ?_) (by simp [augHistOfPrefix_def])
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [augHistOfPrefix_def, augHistAt]

private lemma origHistOfAugHist_augHistAt_succ (ω : AugTraj n m) (t : ℕ)
    (xNext : EuclideanSpace ℝ (Fin n)) :
    origHistOfPrefix t (projPrefix t (frestrictLe t ω)) xNext =
      (Fin.snoc (α := fun _ : Fin (t + 1) ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
        (origHistOfAugHist (augHistAt ω t)).1
        ((origHistOfAugHist (augHistAt ω t)).2, (ω t).2), xNext) := by
  refine Prod.ext (funext fun i ↦ ?_) (by simp [origHistOfPrefix_def])
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp [origHistOfPrefix_def, projPrefix, origHistOfAugHist_def, augHistAt]

private lemma augHistOfOrigHist_origHistOfAugHist_augHistAt (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] {x₀ : EuclideanSpace ℝ (Fin n)} {ω : AugTraj n m}
    (h0 : (ω 0).1 = initAugState ocp x₀)
    (hstep : ∀ t, (ω (t + 1)).1 = augStepState ocp ((ω (t + 1)).1.x) (ω t).1) (t : ℕ) :
    augHistOfOrigHist ocp x₀ (origHistOfAugHist (augHistAt ω t)) = augHistAt ω t := by
  induction t with
  | zero =>
    refine Prod.ext (Subsingleton.elim _ _) ?_
    simp [augHistOfOrigHist, augHistAt, h0]
  | succ k ih =>
    have hinit : (Fin.init (origHistOfAugHist (augHistAt ω (k + 1))).1,
        ((origHistOfAugHist (augHistAt ω (k + 1))).1 (Fin.last k)).1) =
        origHistOfAugHist (augHistAt ω k) := by
      refine Prod.ext (funext fun i ↦ ?_) (by simp [origHistOfAugHist_def, augHistAt])
      simp [origHistOfAugHist_def, augHistAt, Fin.init_def]
    simp only [augHistOfOrigHist, hinit, ih]
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [origHistOfAugHist_def, augHistAt]
    · simp only [origHistOfAugHist_def, augHistAt]; exact (hstep k).symm

private lemma augHistOfOrigHist_origHistOfPrefix (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] {x₀ : EuclideanSpace ℝ (Fin n)} {ω : AugTraj n m}
    (h0 : (ω 0).1 = initAugState ocp x₀)
    (hstep : ∀ t, (ω (t + 1)).1 = augStepState ocp ((ω (t + 1)).1.x) (ω t).1)
    (t : ℕ) (d : EuclideanSpace ℝ (Fin q)) :
    augHistOfOrigHist ocp x₀
      (origHistOfPrefix t (projPrefix t (frestrictLe t ω))
        (ocp.dynamics (ω t).1.x (ω t).2 d)) =
      augHistOfPrefix t (frestrictLe t ω) (augStep ocp (ω t).1 (ω t).2 d) := by
  rw [origHistOfAugHist_augHistAt_succ, augHistAt_succ_eq_augHistOfPrefix]
  let hs : Fin (t + 1) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    Fin.snoc (α := fun _ : Fin (t + 1) ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (origHistOfAugHist (augHistAt ω t)).1
      ((origHistOfAugHist (augHistAt ω t)).2, (ω t).2)
  have hinit : (Fin.init hs, (hs (Fin.last t)).1) = origHistOfAugHist (augHistAt ω t) := by
    refine Prod.ext (funext fun i ↦ ?_) (by simp [hs, origHistOfAugHist_def, augHistAt])
    simp [hs, origHistOfAugHist_def, augHistAt]
  change (Fin.snoc (α := fun _ : Fin (t + 1) ↦ AugState n × EuclideanSpace ℝ (Fin m))
    (augHistOfOrigHist ocp x₀ (Fin.init hs, (hs (Fin.last t)).1)).1
    ((augHistOfOrigHist ocp x₀ (Fin.init hs, (hs (Fin.last t)).1)).2, (hs (Fin.last t)).2),
      augStepState ocp (ocp.dynamics (ω t).1.x (ω t).2 d)
        (augHistOfOrigHist ocp x₀ (Fin.init hs, (hs (Fin.last t)).1)).2) = _
  rw [hinit, augHistOfOrigHist_origHistOfAugHist_augHistAt ocp h0 hstep t]
  have hlast : (hs (Fin.last t)).2 = (ω t).2 := by simp [hs]
  rw [hlast, augStep_eq_augStepState]; rfl

private lemma trajMeasure_eq_of_map_frestrictLe_eq {Y : Type*} [MeasurableSpace Y]
    {ν μ : Measure (ℕ → Y)} [IsProbabilityMeasure μ]
    (h : ∀ t : ℕ, ν.map (frestrictLe t) = μ.map (frestrictLe t)) : ν = μ := by
  let P : ∀ I : Finset ℕ, Measure (Π j : I, Y) := fun I ↦ μ.map I.restrict
  have hP : IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ Y) P := fun I J hJI ↦ by
    dsimp only [P]
    have hres : (Finset.restrict₂ (π := fun _ : ℕ ↦ Y) hJI) ∘ (I.restrict : (ℕ → Y) → Π i : I, Y) =
        (J.restrict : (ℕ → Y) → Π j : J, Y) := by
      ext ω j; rfl
    have hm_res : Measurable (Finset.restrict₂ (π := fun _ : ℕ ↦ Y) hJI) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j, hJI j.2⟩ : I)
    rw [Measure.map_map hm_res (by fun_prop), hres]
  have hμ : IsProjectiveLimit μ P := fun _ ↦ rfl
  have hν : IsProjectiveLimit ν P := (isProjectiveLimit_nat_iff hP ν).mpr fun t ↦ h t
  exact IsProjectiveLimit.unique hν hμ

private def snocPrefix {Y : Type*} (t : ℕ) (p : (Π _ : Finset.Iic t, Y) × Y) :
    Π _ : Finset.Iic (t + 1), Y :=
  fun i ↦ if h : i.1 ≤ t then p.1 ⟨i.1, Finset.mem_Iic.2 h⟩ else p.2

@[fun_prop] private lemma measurable_snocPrefix {Y : Type*} [MeasurableSpace Y] (t : ℕ) :
    Measurable (snocPrefix (Y := Y) t) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases h : i.1 ≤ t
  · simp only [snocPrefix, dite_eq_left h]; exact (measurable_pi_apply _).comp measurable_fst
  · simp only [snocPrefix, dite_eq_right h]; exact measurable_snd

private lemma snocPrefix_frestrictLe {Y : Type*} (t : ℕ) (ω : ℕ → Y) :
    snocPrefix t (frestrictLe t ω, ω (t + 1)) = frestrictLe (t + 1) ω := by
  ext i; simp only [snocPrefix, frestrictLe_apply]
  split_ifs with h
  · rfl
  · have hi : i.1 = t + 1 := by have := Finset.mem_Iic.1 i.2; omega
    cases i with | mk val prop => subst hi; rfl

private lemma map_projTraj_eq_origTrajLaw (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (x₀ : EuclideanSpace ℝ (Fin n))
    (πAug : AugPolicy n m ocp.inputSet) (πOrig : OrigPolicy n m ocp.inputSet)
    (hinit : πAug.kernel 0 (Fin.elim0, initAugState ocp x₀) = πOrig.kernel 0 (Fin.elim0, x₀))
    (hstep : ∀ t : ℕ, ∀ᵐ ω ∂(augTrajLaw ocp (initAugState ocp x₀) πAug).toMeasure,
      ∀ d : EuclideanSpace ℝ (Fin q),
        πAug.kernel (t + 1) (augHistOfPrefix t (frestrictLe t ω)
          (augStep ocp (ω t).1 (ω t).2 d)) =
        πOrig.kernel (t + 1) (origHistOfPrefix t (projPrefix t (frestrictLe t ω))
          (ocp.dynamics (ω t).1.x (ω t).2 d))) :
    ((augTrajLaw ocp (initAugState ocp x₀) πAug).toMeasure).map projTraj =
      (origTrajLaw ocp x₀ πOrig).toMeasure := by
  let μAug := (augTrajLaw ocp (initAugState ocp x₀) πAug).toMeasure
  have h0 : (μAug.map projTraj).map (fun ω ↦ ω 0) = origInitMeasure ocp x₀ πOrig := by
    have hcomp : (fun ω : OrigTraj n m ↦ ω 0) ∘ projTraj =
        (Prod.map (fun s : AugState n ↦ s.x) id) ∘ (fun ω : AugTraj n m ↦ ω 0) := rfl
    have hm0 : Measurable (Prod.map (fun s : AugState n ↦ s.x)
        (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))) :=
      (measurable_augState_x n).prodMap measurable_id
    rw [Measure.map_map (measurable_pi_apply 0) measurable_projTraj, hcomp,
      ← Measure.map_map hm0 (measurable_pi_apply 0),
      augTrajLaw_map_zero, augInitMeasure_def, origInitMeasure_def,
      ← Measure.map_prod_map (Measure.dirac (initAugState ocp x₀))
        (πAug.kernel 0 (Fin.elim0, initAugState ocp x₀))
        (measurable_augState_x n) measurable_id,
      Measure.map_dirac, Measure.map_id, initAugState_x, hinit]
  refine trajMeasure_eq_of_map_frestrictLe_eq fun t ↦ ?_
  induction t with
  | zero =>
    let e0 := (MeasurableEquiv.piUnique
      fun _ : Finset.Iic 0 ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)).symm
    have hf0 : (frestrictLe 0 : OrigTraj n m → Π _ : Finset.Iic 0,
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) = e0 ∘ (fun ω ↦ ω 0) := by
      ext ω i : 2
      have hi : i = ⟨0, Finset.mem_Iic.2 le_rfl⟩ := Subsingleton.elim _ _; subst hi; rfl
    rw [hf0, ← Measure.map_map e0.measurable (measurable_pi_apply 0), h0,
      ← origTrajLaw_map_zero, Measure.map_map e0.measurable (measurable_pi_apply 0)]
  | succ k ih =>
    have hpair : (μAug.map projTraj).map (fun ω ↦ (frestrictLe k ω, ω (k + 1))) =
        ((μAug.map projTraj).map (frestrictLe k)) ⊗ₘ origStepKernel ocp πOrig k := by
      let mapPair : (Π _ : Finset.Iic k, AugState n × EuclideanSpace ℝ (Fin m)) ×
          (AugState n × EuclideanSpace ℝ (Fin m)) →
          (Π _ : Finset.Iic k, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
        fun p ↦ (projPrefix k p.1, (p.2.1.x, p.2.2))
      have hmPair : Measurable mapPair := (measurable_projPrefix k).comp measurable_fst |>.prodMk
        (((measurable_augState_x n).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
      have hcomp : (fun ω : OrigTraj n m ↦ (frestrictLe k ω, ω (k + 1))) ∘ projTraj =
          mapPair ∘ (fun ω : AugTraj n m ↦ (frestrictLe k ω, ω (k + 1))) := rfl
      dsimp only [μAug]
      rw [Measure.map_map ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1)))
          measurable_projTraj,
        hcomp, ← Measure.map_map hmPair
          ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))),
        augTrajLaw_map_frestrictLe_succ k, Measure.map_map (measurable_frestrictLe k)
          measurable_projTraj]
      have hpre : frestrictLe k ∘ (projTraj (n := n) (m := m)) =
          projPrefix k ∘ frestrictLe k := rfl
      rw [hpre]
      refine Measure.ext fun S hS ↦ ?_
      have hmS1 : MeasurableSet (mapPair ⁻¹' S) := hS.preimage hmPair
      rw [Measure.map_apply hmPair hS, Measure.compProd_apply hmS1, Measure.compProd_apply hS,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hmS1) (measurable_frestrictLe k),
        lintegral_map (Kernel.measurable_kernel_prodMk_left hS)
          ((measurable_projPrefix k).comp (measurable_frestrictLe k))]
      refine lintegral_congr_ae ?_
      filter_upwards [hstep k] with ω hω
      rw [← lintegral_indicator_one (measurable_prodMk_left hmS1),
        ← lintegral_indicator_one (measurable_prodMk_left hS),
        Function.comp_apply,
        lintegral_augStepKernel ocp πAug k (frestrictLe k ω)
          (measurable_one.indicator (measurable_prodMk_left hmS1)),
        lintegral_origStepKernel ocp πOrig k (projPrefix k (frestrictLe k ω))
          (measurable_one.indicator (measurable_prodMk_left hS))]
      refine lintegral_congr fun d ↦ ?_
      change ∫⁻ u', _ ∂(πAug.kernel (k + 1)
          (augHistOfPrefix k (frestrictLe k ω) (augStep ocp (ω k).1 (ω k).2 d))) = _
      rw [hω d, augStep_def]; rfl
    have hsnoc : (frestrictLe (k + 1) : OrigTraj n m → _) =
        snocPrefix k ∘ (fun ω ↦ (frestrictLe k ω, ω (k + 1))) :=
      funext fun ω ↦ (snocPrefix_frestrictLe k ω).symm
    rw [hsnoc, ← Measure.map_map (measurable_snocPrefix k)
        ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))),
      hpair, ih, ← origTrajLaw_map_frestrictLe_succ k,
      Measure.map_map (measurable_snocPrefix k)
        ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1)))]

/-- Pushing `augTrajLaw` under `augPolicyOfOrig ocp π` onto physical state-action trajectories
recovers `origTrajLaw ocp x₀ π`. -/
theorem augTrajLaw_map_projTraj_augPolicyOfOrig (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (x₀ : EuclideanSpace ℝ (Fin n)) (π : OrigPolicy n m ocp.inputSet) :
    ((augTrajLaw ocp (initAugState ocp x₀) (augPolicyOfOrig ocp π)).toMeasure).map
      (fun ω t ↦ ((ω t).1.x, (ω t).2)) = (origTrajLaw ocp x₀ π).toMeasure := by
  refine map_projTraj_eq_origTrajLaw ocp x₀ (augPolicyOfOrig ocp π) π ?_ fun t ↦
    ae_of_all _ fun ω d ↦ ?_
  · rw [augPolicyOfOrig_kernel_apply]
    congr 1; exact Prod.ext (funext fun i ↦ Fin.elim0 i) (by simp [origHistOfAugHist_def])
  · simp [augPolicyOfOrig_kernel_apply, origHistOfAugHist_augHistOfPrefix]

/-- Pushing `augTrajLaw` under `π` onto physical state-action trajectories recovers
`origTrajLaw ocp x₀ (origPolicyOfAug ocp x₀ π)`. -/
theorem augTrajLaw_map_projTraj_origPolicyOfAug (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (x₀ : EuclideanSpace ℝ (Fin n)) (π : AugPolicy n m ocp.inputSet) :
    ((augTrajLaw ocp (initAugState ocp x₀) π).toMeasure).map
      (fun ω t ↦ ((ω t).1.x, (ω t).2)) =
      (origTrajLaw ocp x₀ (origPolicyOfAug ocp x₀ π)).toMeasure := by
  refine map_projTraj_eq_origTrajLaw ocp x₀ π (origPolicyOfAug ocp x₀ π) ?_ fun t ↦ ?_
  · rw [origPolicyOfAug_kernel_apply]; simp [augHistOfOrigHist]
  · filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step] with ω h0 hstep d
    have hstep' : ∀ k, (ω (k + 1)).1 = augStepState ocp ((ω (k + 1)).1.x) (ω k).1 := fun k ↦ by
      obtain ⟨hxi, hpsi, hphi⟩ := hstep k
      rw [augStepState_def]
      exact AugState.ext rfl hxi hpsi hphi
    rw [origPolicyOfAug_kernel_apply, augHistOfOrigHist_origHistOfPrefix ocp h0 hstep' t d]

section EquivalenceCorollaries
variable (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
  (x₀ : EuclideanSpace ℝ (Fin n))

private lemma measurable_origDiscountedCost :
    Measurable (fun ω : OrigTraj n m ↦
      ∑' t : ℕ, ENNReal.ofReal (ocp.gamma ^ t * ocp.stageCost (ω t).1 (ω t).2)) := by
  refine Measurable.tsum fun t ↦ ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((IsDiscountedRiskOCP.measurable_stageCost (ocp := ocp)).comp
      ((measurable_fst.comp (measurable_pi_apply t)).prodMk
        (measurable_snd.comp (measurable_pi_apply t)))))

/-- Exact extended-real cost preservation under `origPolicyOfAug`. -/
theorem augCostₑ_origPolicyOfAug (π : AugPolicy n m ocp.inputSet) :
    augCostₑ ocp (initAugState ocp x₀) π = origCostₑ ocp x₀ (origPolicyOfAug ocp x₀ π) := by
  rw [augCostₑ_def, origCostₑ_def]; congr 1
  have hae : (fun ω : AugTraj n m ↦
      ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) =ᵐ[
      (augTrajLaw ocp (initAugState ocp x₀) π).toMeasure] fun ω ↦
      ∑' t : ℕ, ENNReal.ofReal (ocp.gamma ^ t * ocp.stageCost (ω t).1.x (ω t).2) := by
    filter_upwards [augTrajLaw_ae_phi] with ω hphi
    refine tsum_congr fun t ↦ ?_
    rw [hphi t, initAugState_phi, mul_one]
  have hmap : ((augTrajLaw ocp (initAugState ocp x₀) π).toMeasure).map projTraj =
      (origTrajLaw ocp x₀ (origPolicyOfAug ocp x₀ π)).toMeasure :=
    augTrajLaw_map_projTraj_origPolicyOfAug ocp x₀ π
  rw [lintegral_congr_ae hae, ← hmap,
    lintegral_map (measurable_origDiscountedCost ocp) measurable_projTraj]
  rfl

/-- Exact real-valued cost preservation under `origPolicyOfAug`. -/
theorem augCost_origPolicyOfAug (π : AugPolicy n m ocp.inputSet) :
    augCost ocp (initAugState ocp x₀) π = origCost ocp x₀ (origPolicyOfAug ocp x₀ π) := by
  rw [augCost_def, origCost_def, augCostₑ_origPolicyOfAug]

/-- Exact risk preservation under `origPolicyOfAug`. -/
theorem augRisk_origPolicyOfAug (π : AugPolicy n m ocp.inputSet) :
    augRisk ocp (initAugState ocp x₀) π = origRisk ocp x₀ (origPolicyOfAug ocp x₀ π) := by
  have hmap : ((augTrajLaw ocp (initAugState ocp x₀) π).toMeasure).map projTraj =
      (origTrajLaw ocp x₀ (origPolicyOfAug ocp x₀ π)).toMeasure :=
    augTrajLaw_map_projTraj_origPolicyOfAug ocp x₀ π
  rw [augRisk_eq_prob_exists_notMem_safeSet, origRisk_def, ← hmap,
    Measure.map_apply measurable_projTraj]
  · rfl
  · have heq : {ω : OrigTraj n m | ∃ t, (ω t).1 ∉ ocp.safeSet} =
        ⋃ t : ℕ, (fun ω : OrigTraj n m ↦ (ω t).1) ⁻¹' ocp.safeSetᶜ := by ext ω; simp
    rw [heq]; exact MeasurableSet.iUnion fun t ↦
      (IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp)).compl.preimage
        (measurable_fst.comp (measurable_pi_apply t))

/-- Exact extended-real cost preservation under `augPolicyOfOrig`. -/
theorem augCostₑ_augPolicyOfOrig (π : OrigPolicy n m ocp.inputSet) :
    augCostₑ ocp (initAugState ocp x₀) (augPolicyOfOrig ocp π) = origCostₑ ocp x₀ π := by
  rw [augCostₑ_origPolicyOfAug, origCostₑ_def, origCostₑ_def]
  have hlaw : (origTrajLaw ocp x₀ (origPolicyOfAug ocp x₀ (augPolicyOfOrig ocp π))).toMeasure =
      (origTrajLaw ocp x₀ π).toMeasure := by
    rw [← augTrajLaw_map_projTraj_origPolicyOfAug, augTrajLaw_map_projTraj_augPolicyOfOrig]
  rw [hlaw]

/-- Exact real-valued cost preservation under `augPolicyOfOrig`. -/
theorem augCost_augPolicyOfOrig (π : OrigPolicy n m ocp.inputSet) :
    augCost ocp (initAugState ocp x₀) (augPolicyOfOrig ocp π) = origCost ocp x₀ π := by
  rw [augCost_def, origCost_def, augCostₑ_augPolicyOfOrig]

/-- Exact risk preservation under `augPolicyOfOrig`. -/
theorem augRisk_augPolicyOfOrig (π : OrigPolicy n m ocp.inputSet) :
    augRisk ocp (initAugState ocp x₀) (augPolicyOfOrig ocp π) = origRisk ocp x₀ π := by
  rw [augRisk_origPolicyOfAug, origRisk_def, origRisk_def]
  have hlaw : (origTrajLaw ocp x₀ (origPolicyOfAug ocp x₀ (augPolicyOfOrig ocp π))).toMeasure =
      (origTrajLaw ocp x₀ π).toMeasure := by
    rw [← augTrajLaw_map_projTraj_origPolicyOfAug, augTrajLaw_map_projTraj_augPolicyOfOrig]
  rw [hlaw]

/-- Equivalence of policy feasibility under `origPolicyOfAug` (`\eqref{eq:cc_psi}`). -/
theorem origPolicyOfAug_mem_origFeasiblePolicies_iff (π : AugPolicy n m ocp.inputSet) :
    origPolicyOfAug ocp x₀ π ∈ origFeasiblePolicies ocp x₀ ↔
      π ∈ augFeasiblePolicies ocp (initAugState ocp x₀) := by
  rw [mem_origFeasiblePolicies_iff, mem_augFeasiblePolicies_iff, augRisk_origPolicyOfAug]

/-- Equivalence of policy feasibility under `augPolicyOfOrig` (`\eqref{eq:cc_psi}`). -/
theorem augPolicyOfOrig_mem_augFeasiblePolicies_iff (π : OrigPolicy n m ocp.inputSet) :
    augPolicyOfOrig ocp π ∈ augFeasiblePolicies ocp (initAugState ocp x₀) ↔
      π ∈ origFeasiblePolicies ocp x₀ := by
  rw [mem_augFeasiblePolicies_iff, mem_origFeasiblePolicies_iff, augRisk_augPolicyOfOrig]

/-- Exact equivalence between original and augmented feasible initial-state sets. -/
theorem mem_origFeasibleSet_iff_initAugState :
    x₀ ∈ origFeasibleSet ocp ↔ initAugState ocp x₀ ∈ augFeasibleSet ocp := by
  rw [mem_origFeasibleSet_iff, mem_augFeasibleSet_iff]
  refine ⟨fun ⟨_, π, hπ⟩ ↦ ⟨augPolicyOfOrig ocp π,
      (augPolicyOfOrig_mem_augFeasiblePolicies_iff ocp x₀ π).mpr hπ⟩,
    fun ⟨π, hπ⟩ ↦ ?_⟩
  have hπ' : origPolicyOfAug ocp x₀ π ∈ origFeasiblePolicies ocp x₀ :=
    (origPolicyOfAug_mem_origFeasiblePolicies_iff ocp x₀ π).mpr hπ
  refine ⟨?_, origPolicyOfAug ocp x₀ π, hπ'⟩
  by_contra hx₀
  have h1 := origRisk_eq_one_of_notMem_safeSet (ocp := ocp) hx₀ (origPolicyOfAug ocp x₀ π)
  rw [mem_origFeasiblePolicies_iff, h1] at hπ'
  linarith [IsDiscountedRiskOCP.eps_lt_one (ocp := ocp)]

/-- Exact equality of extended-real optimal values (`\eqref{cc_ocp}` ↔ `\eqref{cc_ocp_aug}`). -/
theorem origValₑ_eq_augValₑ : origValₑ ocp x₀ = augValₑ ocp (initAugState ocp x₀) := by
  rw [origValₑ_def, augValₑ_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun π hπ ↦ ?_
    have hπ' : origRisk ocp x₀ (origPolicyOfAug ocp x₀ π) ≤ ocp.eps := by
      rwa [← augRisk_origPolicyOfAug]
    exact (iInf₂_le (origPolicyOfAug ocp x₀ π) hπ').trans_eq
      (augCostₑ_origPolicyOfAug ocp x₀ π).symm
  · refine le_iInf₂ fun π hπ ↦ ?_
    have hπ' : augRisk ocp (initAugState ocp x₀) (augPolicyOfOrig ocp π) ≤ ocp.eps := by
      rwa [augRisk_augPolicyOfOrig]
    exact (iInf₂_le (augPolicyOfOrig ocp π) hπ').trans_eq (augCostₑ_augPolicyOfOrig ocp x₀ π)

/-- Exact equality of real-valued optimal values (`\eqref{cc_ocp}` ↔ `\eqref{cc_ocp_aug}`). -/
theorem origVal_eq_augVal : origVal ocp x₀ = augVal ocp (initAugState ocp x₀) := by
  rw [origVal_def, augVal_def, origValₑ_eq_augValₑ]

end EquivalenceCorollaries
end PolicyCorrespondence

/-! ### 3. Section 3.2 Feasibility Criteria and Unbounded-Support Witness -/

section FeasibilityCriteria
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

/-- Under any policy, the probability that $x_{t+1}$ is the first state violating $\mathcal{X}$
tends to $0$ as $t \to \infty$ (`\eqref{eq:feasibility_condition}`). -/
theorem tendsto_firstViolationProb {x₀ : EuclideanSpace ℝ (Fin n)}
    (π : OrigPolicy n m ocp.inputSet) :
    Tendsto (fun t : ℕ ↦ ((origTrajLaw ocp x₀ π).toMeasure
      {ω | (ω (t + 1)).1 ∉ ocp.safeSet ∧ ∀ k ≤ t, (ω k).1 ∈ ocp.safeSet}).toReal)
      atTop (nhds 0) := by
  let E : ℕ → Set (OrigTraj n m) := fun t ↦
    {ω | (ω (t + 1)).1 ∉ ocp.safeSet ∧ ∀ k ≤ t, (ω k).1 ∈ ocp.safeSet}
  have hmeas : ∀ t, MeasurableSet (E t) := fun t ↦ by
    have heq : E t = ((fun ω : OrigTraj n m ↦ (ω (t + 1)).1) ⁻¹' ocp.safeSetᶜ) ∩
        ⋂ k ∈ Set.Iic t, (fun ω : OrigTraj n m ↦ (ω k).1) ⁻¹' ocp.safeSet := by ext ω; simp [E]
    rw [heq]
    exact ((IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp)).compl.preimage
      (measurable_fst.comp (measurable_pi_apply (t + 1)))).inter
      (MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
        (IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp)).preimage
          (measurable_fst.comp (measurable_pi_apply k)))
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij; dsimp [Function.onFun]; rw [Set.disjoint_left]; intro ω hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hi.1 (hj.2 (i + 1) (Nat.succ_le_of_lt hlt))
    · exact hj.1 (hi.2 (j + 1) (Nat.succ_le_of_lt hgt))
  have hsum_le : ∑' t : ℕ, (origTrajLaw ocp x₀ π).toMeasure (E t) ≤ 1 := by
    rw [← measure_iUnion hdisj hmeas]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hne_top : ∑' t : ℕ, (origTrajLaw ocp x₀ π).toMeasure (E t) ≠ ⊤ :=
    (hsum_le.trans_lt ENNReal.one_lt_top).ne
  exact (ENNReal.summable_toReal hne_top).tendsto_atTop_zero

/-- Mean-square stability implies an explicit geometric upper bound on `origRisk`
(`\eqref{eq:feasibility_condition}` sufficient condition). -/
theorem meanSquareStable_origRisk_le {x₀ : EuclideanSpace ℝ (Fin n)}
    {π : OrigPolicy n m ocp.inputSet} {c ρ a : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (ha : 0 < a)
    (hint : ∀ t : ℕ, Integrable (fun ω ↦ ‖(ω t).1‖ ^ 2) (origTrajLaw ocp x₀ π).toMeasure)
    (hmss : ∀ t : ℕ,
      ∫ ω, ‖(ω t).1‖ ^ 2 ∂(origTrajLaw ocp x₀ π).toMeasure ≤ c * ρ ^ t * ‖x₀‖ ^ 2)
    (hsep : ∀ x ∉ ocp.safeSet, a ≤ ‖x‖ ^ 2) :
    origRisk ocp x₀ π ≤ c / (a * (1 - ρ)) * ‖x₀‖ ^ 2 := by
  rcases hρ with ⟨hρ0, hρ1⟩
  let μ := (origTrajLaw ocp x₀ π).toMeasure
  have hterm : ∀ t : ℕ, (μ {ω | (ω t).1 ∉ ocp.safeSet}).toReal ≤ c * ρ ^ t * ‖x₀‖ ^ 2 / a := by
    intro t
    have hsub : {ω : OrigTraj n m | (ω t).1 ∉ ocp.safeSet} ⊆ {ω | a ≤ ‖(ω t).1‖ ^ 2} :=
      fun ω hω ↦ hsep (ω t).1 hω
    have h1 : (μ {ω | (ω t).1 ∉ ocp.safeSet}).toReal ≤ μ.real {ω | a ≤ ‖(ω t).1‖ ^ 2} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hmarkov : a * μ.real {ω | a ≤ ‖(ω t).1‖ ^ 2} ≤ ∫ ω, ‖(ω t).1‖ ^ 2 ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hint t) a
    exact h1.trans ((le_div_iff₀' ha).mpr (hmarkov.trans (hmss t)))
  have hgeom : Summable (fun t : ℕ ↦ c * ρ ^ t * ‖x₀‖ ^ 2 / a) := by
    have h1 : (fun t : ℕ ↦ c * ρ ^ t * ‖x₀‖ ^ 2 / a) =
        fun t : ℕ ↦ (c * ‖x₀‖ ^ 2 / a) * ρ ^ t := by ext t; ring
    rw [h1]; exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hsumm : Summable (fun t : ℕ ↦ (μ {ω | (ω t).1 ∉ ocp.safeSet}).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hterm hgeom
  have hunion : μ {ω | ∃ t, (ω t).1 ∉ ocp.safeSet} ≤
      ENNReal.ofReal (∑' t : ℕ, (μ {ω | (ω t).1 ∉ ocp.safeSet}).toReal) := by
    have heq : {ω : OrigTraj n m | ∃ t, (ω t).1 ∉ ocp.safeSet} =
        ⋃ t : ℕ, {ω | (ω t).1 ∉ ocp.safeSet} := by ext ω; simp
    rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun t ↦ by
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have ha_ne : a ≠ 0 := ha.ne'
  have hρ_ne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have htsum_eq : ∑' t : ℕ, c * ρ ^ t * ‖x₀‖ ^ 2 / a = c / (a * (1 - ρ)) * ‖x₀‖ ^ 2 := by
    have h1 : (fun t : ℕ ↦ c * ρ ^ t * ‖x₀‖ ^ 2 / a) =
        fun t : ℕ ↦ (c * ‖x₀‖ ^ 2 / a) * ρ ^ t := by ext t; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    field_simp
  rw [origRisk_def]
  exact (ENNReal.toReal_le_of_le_ofReal
    (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg) hunion).trans
    ((Summable.tsum_le_tsum hterm hsumm hgeom).trans_eq htsum_eq)

end FeasibilityCriteria

/-! #### Concrete Unbounded-Support Mean-Square Stable Witness -/

section UnboundedSupportWitness

private noncomputable def embedReal1 : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun r ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r

@[fun_prop] private lemma measurable_embedReal1 : Measurable embedReal1 := by
  unfold embedReal1; fun_prop

@[simp] private lemma embedReal1_apply (r : ℝ) (i : Fin 1) : embedReal1 r i = r := rfl

private lemma norm_sq_euclidean1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- Scalar multiplicative-Gaussian linear system $x_{t+1} = \frac{1}{2} x_t d_t + u_t$ with
$d_t \sim \mathcal{N}(0, 1)$ supported on $\Delta = \mathbb{R}$. -/
noncomputable def multiplicativeGaussianOCP : ChanceConstrainedOCP 1 1 1 where
  dynamics x u d := embedReal1 ((1 / 2 : ℝ) * x 0 * d 0 + u 0)
  stageCost _ _ := 0
  distLaw := ⟨(ProbabilityTheory.gaussianReal 0 1).map embedReal1, inferInstance⟩
  distDomain := Set.univ
  safeSet := Metric.closedBall 0 1
  inputSet := Metric.closedBall 0 1
  gamma := 1 / 2
  eps := 1 / 2

instance : IsDiscountedRiskOCP multiplicativeGaussianOCP where
  gamma_pos := by norm_num [multiplicativeGaussianOCP]
  gamma_lt_one := by norm_num [multiplicativeGaussianOCP]
  eps_nonneg := by norm_num [multiplicativeGaussianOCP]
  eps_lt_one := by norm_num [multiplicativeGaussianOCP]
  stageCost_nonneg _ _ := le_rfl
  measurable_dynamics := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        multiplicativeGaussianOCP.dynamics p.1 p.2.1 p.2.2) := by
      unfold multiplicativeGaussianOCP embedReal1; fun_prop
    exact hcont.measurable
  measurable_stageCost := measurable_const
  measurableSet_safeSet := measurableSet_closedBall
  measurableSet_inputSet := measurableSet_closedBall
  measurableSet_distDomain := MeasurableSet.univ
  distLaw_compl_distDomain := by simp [multiplicativeGaussianOCP]

/-- The disturbance support $\Delta = \mathbb{R}$ is unbounded. -/
theorem not_isBounded_multiplicativeGaussianOCP_distDomain :
    ¬ Bornology.IsBounded multiplicativeGaussianOCP.distDomain := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have hle := hC (embedReal1 (max C 0 + 1)) (Set.mem_univ _)
  have hnorm : ‖embedReal1 (max C 0 + 1)‖ = max C 0 + 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq (by positivity : 0 ≤ max C 0 + 1)]
  linarith [le_max_left C 0]

private noncomputable def zeroInputPolicy {U : Set (EuclideanSpace ℝ (Fin 1))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U) : OrigPolicy 1 1 U :=
  OrigPolicy.deterministic (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ h0)

private lemma origTrajLaw_ae_zero_of_zeroInputPolicy {q : ℕ}
    (ocp : ChanceConstrainedOCP 1 1 q) [IsDiscountedRiskOCP ocp]
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ocp.inputSet) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ∀ᵐ ω ∂(origTrajLaw ocp x₀ (zeroInputPolicy h0)).toMeasure, ∀ t : ℕ, (ω t).2 = 0 := by
  rw [ae_all_iff]; intro t; cases t with
  | zero =>
    refine ae_iff.mpr ?_
    have hm0 : Measurable (fun ω : OrigTraj 1 1 ↦ (ω 0).2) :=
      measurable_snd.comp (measurable_pi_apply 0)
    change (origTrajLaw ocp x₀ (zeroInputPolicy h0)).toMeasure ((fun ω ↦ (ω 0).2) ⁻¹' {0}ᶜ) = 0
    have hcomp : (fun ω : OrigTraj 1 1 ↦ (ω 0).2) = Prod.snd ∘ (fun ω ↦ ω 0) := rfl
    rw [← Measure.map_apply hm0 (measurableSet_singleton 0).compl, hcomp,
      ← Measure.map_map measurable_snd (measurable_pi_apply 0), origTrajLaw_map_zero,
      origInitMeasure_def, ← Measure.snd, Measure.snd_prod, zeroInputPolicy,
      OrigPolicy.deterministic_kernel_apply, Measure.dirac_apply]
    simp
  | succ k =>
    refine ae_iff.mpr ?_
    have hm : Measurable (fun ω : OrigTraj 1 1 ↦ (frestrictLe k ω, ω (k + 1))) :=
      (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
    let T : Set ((Π _ : Finset.Iic k, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
      Set.univ ×ˢ (Set.univ ×ˢ {0}ᶜ)
    have hs : MeasurableSet T :=
      MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton 0).compl)
    have hpre : {ω : OrigTraj 1 1 | (ω (k + 1)).2 ≠ 0} =
        (fun ω ↦ (frestrictLe k ω, ω (k + 1))) ⁻¹' T := by ext; simp [T]
    change (origTrajLaw ocp x₀ (zeroInputPolicy h0)).toMeasure
      {ω : OrigTraj 1 1 | (ω (k + 1)).2 ≠ 0} = 0
    rw [hpre, ← Measure.map_apply hm hs, origTrajLaw_map_frestrictLe_succ k,
      Measure.compProd_apply hs]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)).mpr ?_
    filter_upwards with ωPre
    rw [← lintegral_indicator_one (measurable_prodMk_left hs),
      lintegral_origStepKernel ocp (zeroInputPolicy h0) k ωPre
        (measurable_one.indicator (measurable_prodMk_left hs))]
    have hinner : ∀ d, ∫⁻ u', (Prod.mk ωPre ⁻¹' T).indicator
        (1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
        (ocp.dynamics (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
        ∂((zeroInputPolicy h0).kernel (k + 1)
          (origHistOfPrefix k ωPre
            (ocp.dynamics (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
              (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d))) = 0 := by
      intro d
      have hmeas_u : Measurable (fun u' : EuclideanSpace ℝ (Fin 1) ↦
          (Prod.mk ωPre ⁻¹' T).indicator
            (1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
            (ocp.dynamics (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1
              (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 d, u')) :=
        (measurable_one.indicator (measurable_prodMk_left hs)).comp measurable_prodMk_left
      rw [zeroInputPolicy, OrigPolicy.deterministic_kernel_apply,
        lintegral_dirac' (0 : EuclideanSpace ℝ (Fin 1)) hmeas_u]
      exact Set.indicator_of_notMem (by simp [T]) 1
    simp_rw [hinner, lintegral_zero]; rfl

private lemma integrable_sq_gaussianReal_std :
    Integrable (fun r : ℝ ↦ r ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
  simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_norm_rpow
    two_ne_zero ENNReal.ofNat_ne_top

private lemma integral_sq_gaussianReal_std :
    ∫ r : ℝ, r ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num

private lemma origStepKernel_map_fst {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    [IsDiscountedRiskOCP ocp] (π : OrigPolicy n m ocp.inputSet) (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (origStepKernel ocp π t ωPre).map Prod.fst =
      (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))).map
        (fun d ↦ ocp.dynamics (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d) := by
  have hdyn : Measurable (fun d : EuclideanSpace ℝ (Fin q) ↦
      ocp.dynamics (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d) :=
    IsDiscountedRiskOCP.measurable_dynamics_comp (ocp := ocp)
      measurable_const measurable_const measurable_id
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply measurable_fst hS, Measure.map_apply hdyn hS,
    ← lintegral_indicator_one (hS.preimage measurable_fst),
    ← lintegral_indicator_one (hS.preimage hdyn),
    lintegral_origStepKernel ocp π t ωPre (measurable_one.indicator (hS.preimage measurable_fst))]
  refine lintegral_congr fun d ↦ ?_
  have hconst : ∀ u' : EuclideanSpace ℝ (Fin m),
      (Prod.fst ⁻¹' S).indicator (1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ≥0∞)
        (ocp.dynamics (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u') =
      ((fun d' ↦ ocp.dynamics (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d') ⁻¹' S).indicator 1 d := fun _ ↦ rfl
  simp_rw [hconst, lintegral_const, measure_univ, mul_one]

private lemma multiplicativeGaussianOCP_step_moment (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (hu : (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 = 0) :
    Integrable (fun xu' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ‖xu'.1‖ ^ 2)
      (origStepKernel multiplicativeGaussianOCP
        (zeroInputPolicy (Metric.mem_closedBall_self zero_le_one)) t ωPre) ∧
    ∫ xu', ‖xu'.1‖ ^ 2 ∂(origStepKernel multiplicativeGaussianOCP
        (zeroInputPolicy (Metric.mem_closedBall_self zero_le_one)) t ωPre) =
      (1 / 4 : ℝ) * ‖(ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1‖ ^ 2 := by
  let x := (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
  let u := (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2
  let π0 := zeroInputPolicy (U := multiplicativeGaussianOCP.inputSet)
    (Metric.mem_closedBall_self zero_le_one)
  have hstep_norm : ∀ d : EuclideanSpace ℝ (Fin 1),
      ‖multiplicativeGaussianOCP.dynamics x u d‖ ^ 2 = (1 / 4 : ℝ) * ‖x‖ ^ 2 * (d 0) ^ 2 := by
    intro d
    rw [norm_sq_euclidean1, norm_sq_euclidean1]
    simp only [multiplicativeGaussianOCP, embedReal1_apply, u, hu, PiLp.zero_apply, add_zero]
    ring
  have hdyn : Measurable (fun d : EuclideanSpace ℝ (Fin 1) ↦
      multiplicativeGaussianOCP.dynamics x u d) :=
    IsDiscountedRiskOCP.measurable_dynamics_comp (ocp := multiplicativeGaussianOCP)
      measurable_const measurable_const measurable_id
  have hint_d : Integrable (fun d : EuclideanSpace ℝ (Fin 1) ↦
      ‖multiplicativeGaussianOCP.dynamics x u d‖ ^ 2)
      (multiplicativeGaussianOCP.distLaw : Measure (EuclideanSpace ℝ (Fin 1))) := by
    simp_rw [hstep_norm]
    refine (Integrable.const_mul ?_ ((1 / 4 : ℝ) * ‖x‖ ^ 2))
    change Integrable (fun d : EuclideanSpace ℝ (Fin 1) ↦ (d 0) ^ 2)
      ((ProbabilityTheory.gaussianReal 0 1).map embedReal1)
    rw [integrable_map_measure (by fun_prop) measurable_embedReal1.aemeasurable]
    exact integrable_sq_gaussianReal_std
  have hint_fst : Integrable (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ‖x'‖ ^ 2)
      ((origStepKernel multiplicativeGaussianOCP π0 t ωPre).map Prod.fst) := by
    rw [origStepKernel_map_fst]
    exact (integrable_map_measure (by fun_prop) hdyn.aemeasurable).mpr hint_d
  refine ⟨(integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hint_fst, ?_⟩
  have hmeas_sq : AEStronglyMeasurable (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ‖x'‖ ^ 2)
      ((origStepKernel multiplicativeGaussianOCP π0 t ωPre).map Prod.fst) := by fun_prop
  rw [← integral_map measurable_fst.aemeasurable hmeas_sq, origStepKernel_map_fst,
    integral_map hdyn.aemeasurable (by fun_prop)]
  simp_rw [hstep_norm, integral_const_mul]
  have hd_int : ∫ d : EuclideanSpace ℝ (Fin 1), (d 0) ^ 2
      ∂(multiplicativeGaussianOCP.distLaw : Measure (EuclideanSpace ℝ (Fin 1))) = 1 := by
    change ∫ d : EuclideanSpace ℝ (Fin 1), (d 0) ^ 2
      ∂((ProbabilityTheory.gaussianReal 0 1).map embedReal1) = 1
    rw [integral_map measurable_embedReal1.aemeasurable (by fun_prop)]
    exact integral_sq_gaussianReal_std
  rw [hd_int, mul_one]

private lemma multiplicativeGaussianOCP_moment_bound (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    Integrable (fun ω : OrigTraj 1 1 ↦ ‖(ω t).1‖ ^ 2)
      (origTrajLaw multiplicativeGaussianOCP x₀
        (zeroInputPolicy (Metric.mem_closedBall_self zero_le_one))).toMeasure ∧
    ∫ ω, ‖(ω t).1‖ ^ 2 ∂(origTrajLaw multiplicativeGaussianOCP x₀
        (zeroInputPolicy (Metric.mem_closedBall_self zero_le_one))).toMeasure =
      (1 / 4 : ℝ) ^ t * ‖x₀‖ ^ 2 := by
  let π0 := zeroInputPolicy (U := multiplicativeGaussianOCP.inputSet)
    (Metric.mem_closedBall_self zero_le_one)
  let μ := (origTrajLaw multiplicativeGaussianOCP x₀ π0).toMeasure
  induction t with
  | zero =>
    have hm0 : Measurable (fun ω : OrigTraj 1 1 ↦ (ω 0).1) :=
      measurable_fst.comp (measurable_pi_apply 0)
    have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
        (μ.map (fun ω : OrigTraj 1 1 ↦ (ω 0).1)) := by
      rw [origTrajLaw_map_zero_fst]; exact integrable_dirac (by norm_num)
    refine ⟨(integrable_map_measure (by fun_prop) hm0.aemeasurable).mp hint0, ?_⟩
    have hmeas0 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
        (μ.map (fun ω : OrigTraj 1 1 ↦ (ω 0).1)) := by fun_prop
    rw [← integral_map hm0.aemeasurable hmeas0, origTrajLaw_map_zero_fst, integral_dirac]; simp
  | succ k ih =>
    let g : (Π _ : Finset.Iic k, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ xu' ↦ ‖xu'.1‖ ^ 2
    have hae_u : ∀ᵐ ωPre ∂(μ.map (frestrictLe k)),
        (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 = 0 := by
      have hp : MeasurableSet {ωPre : Π _ : Finset.Iic k,
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
          (ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 = 0} :=
        (measurableSet_singleton 0).preimage (by fun_prop)
      refine (ae_map_iff (measurable_frestrictLe k).aemeasurable hp).mpr ?_
      filter_upwards [origTrajLaw_ae_zero_of_zeroInputPolicy multiplicativeGaussianOCP
        (Metric.mem_closedBall_self zero_le_one) x₀] with ω hω
      exact hω k
    have hint_outer : Integrable (fun ωPre ↦ ∫ xu', g ωPre xu'
        ∂(origStepKernel multiplicativeGaussianOCP π0 k ωPre)) (μ.map (frestrictLe k)) := by
      have hae_eq : (fun ωPre ↦ ∫ xu', g ωPre xu'
          ∂(origStepKernel multiplicativeGaussianOCP π0 k ωPre)) =ᵐ[μ.map (frestrictLe k)]
          fun ωPre ↦ (1 / 4 : ℝ) * ‖(ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1‖ ^ 2 := by
        filter_upwards [hae_u] with ωPre hu
        exact (multiplicativeGaussianOCP_step_moment k ωPre hu).2
      have hm_lhs : Measurable (fun ωPre : Π _ : Finset.Iic k,
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ‖(ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1‖ ^ 2) := by fun_prop
      have hpull : Integrable (fun ωPre : Π _ : Finset.Iic k,
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ‖(ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1‖ ^ 2) (μ.map (frestrictLe k)) :=
        (integrable_map_measure hm_lhs.aestronglyMeasurable
          (measurable_frestrictLe k).aemeasurable).mpr ih.1
      have hm_rhs : Measurable (fun ωPre : Π _ : Finset.Iic k,
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (1 / 4 : ℝ) * ‖(ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1‖ ^ 2) := by fun_prop
      have hsm_outer : AEStronglyMeasurable (fun ωPre ↦ ∫ xu', g ωPre xu'
          ∂(origStepKernel multiplicativeGaussianOCP π0 k ωPre)) (μ.map (frestrictLe k)) :=
        hm_rhs.aestronglyMeasurable.congr hae_eq.symm
      exact ⟨hsm_outer, (hasFiniteIntegral_congr hae_eq).mpr
        (hpull.const_mul (1 / 4 : ℝ)).hasFiniteIntegral⟩
    have hint_cp : Integrable (Function.uncurry g)
        ((μ.map (frestrictLe k)) ⊗ₘ origStepKernel multiplicativeGaussianOCP π0 k) := by
      have hsm : AEStronglyMeasurable (Function.uncurry g)
          ((μ.map (frestrictLe k)) ⊗ₘ origStepKernel multiplicativeGaussianOCP π0 k) :=
        Measurable.aestronglyMeasurable
          ((measurable_norm.pow_const 2).comp (measurable_fst.comp measurable_snd))
      rw [Measure.integrable_compProd_iff hsm]
      refine ⟨ae_of_all _ fun ωPre ↦ ?_, ?_⟩
      · let idx : Finset.Iic k := ⟨k, Finset.mem_Iic.2 le_rfl⟩
        have hdyn : Measurable (fun d : EuclideanSpace ℝ (Fin 1) ↦
            multiplicativeGaussianOCP.dynamics (ωPre idx).1 (ωPre idx).2 d) :=
          IsDiscountedRiskOCP.measurable_dynamics_comp (ocp := multiplicativeGaussianOCP)
            measurable_const measurable_const measurable_id
        have hint_d : Integrable (fun d : EuclideanSpace ℝ (Fin 1) ↦
            ‖multiplicativeGaussianOCP.dynamics (ωPre idx).1 (ωPre idx).2 d‖ ^ 2)
            (multiplicativeGaussianOCP.distLaw : Measure (EuclideanSpace ℝ (Fin 1))) := by
          have hbound : ∀ d : EuclideanSpace ℝ (Fin 1),
              ‖multiplicativeGaussianOCP.dynamics (ωPre idx).1 (ωPre idx).2 d‖ ^ 2 ≤
              2 * ((1 / 4 : ℝ) * ‖(ωPre idx).1‖ ^ 2 * (d 0) ^ 2 + ‖(ωPre idx).2‖ ^ 2) := by
            intro d; rw [norm_sq_euclidean1, norm_sq_euclidean1, norm_sq_euclidean1]
            simp only [multiplicativeGaussianOCP, embedReal1_apply]
            have hsq : ((1 / 2 : ℝ) * (ωPre idx).1 0 * d 0 + (ωPre idx).2 0) ^ 2 ≤
                2 * (((1 / 2 : ℝ) * (ωPre idx).1 0 * d 0) ^ 2 + ((ωPre idx).2 0) ^ 2) :=
              add_sq_le
            linarith [show ((1 / 2 : ℝ) * (ωPre idx).1 0 * d 0) ^ 2 =
              1 / 4 * (ωPre idx).1 0 ^ 2 * d 0 ^ 2 by ring]
          refine Integrable.mono' (g := fun d : EuclideanSpace ℝ (Fin 1) ↦
              2 * ((1 / 4 : ℝ) * ‖(ωPre idx).1‖ ^ 2 * (d 0) ^ 2 + ‖(ωPre idx).2‖ ^ 2))
            ?_ (by fun_prop) (ae_of_all _ fun d ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound d)
          refine ((Integrable.const_mul ?_ ((1 / 4 : ℝ) * ‖(ωPre idx).1‖ ^ 2)).add
            (integrable_const _)).const_mul 2
          change Integrable (fun d : EuclideanSpace ℝ (Fin 1) ↦ (d 0) ^ 2)
            ((ProbabilityTheory.gaussianReal 0 1).map embedReal1)
          rw [integrable_map_measure (by fun_prop) measurable_embedReal1.aemeasurable]
          exact integrable_sq_gaussianReal_std
        have hint_fst : Integrable (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ‖x'‖ ^ 2)
            ((origStepKernel multiplicativeGaussianOCP π0 k ωPre).map Prod.fst) := by
          rw [origStepKernel_map_fst]
          exact (integrable_map_measure (by fun_prop) hdyn.aemeasurable).mpr hint_d
        exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hint_fst
      · simpa only [Function.uncurry_apply_pair, g, Real.norm_of_nonneg (sq_nonneg _)]
          using hint_outer
    have hint_succ : Integrable (fun ω : OrigTraj 1 1 ↦ ‖(ω (k + 1)).1‖ ^ 2) μ := by
      have hm : Measurable (fun ω : OrigTraj 1 1 ↦ (frestrictLe k ω, ω (k + 1))) :=
        (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      rw [← origTrajLaw_map_frestrictLe_succ k] at hint_cp
      exact (integrable_map_measure (by fun_prop) hm.aemeasurable).mp hint_cp
    refine ⟨hint_succ, ?_⟩
    change ∫ ω, g (frestrictLe k ω) (ω (k + 1)) ∂μ = _
    rw [origTrajLaw_integral_step k (by fun_prop) hint_succ]
    have hae_step : (fun ωPre ↦ ∫ xu', g ωPre xu'
        ∂(origStepKernel multiplicativeGaussianOCP π0 k ωPre)) =ᵐ[μ.map (frestrictLe k)]
        fun ωPre ↦ (1 / 4 : ℝ) * ‖(ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1‖ ^ 2 := by
      filter_upwards [hae_u] with ωPre hu
      exact (multiplicativeGaussianOCP_step_moment k ωPre hu).2
    have hsm_rhs : AEStronglyMeasurable (fun ωPre : Π _ : Finset.Iic k,
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 4 : ℝ) * ‖(ωPre ⟨k, Finset.mem_Iic.2 le_rfl⟩).1‖ ^ 2)
        (μ.map (frestrictLe k)) :=
      Measurable.aestronglyMeasurable (by fun_prop)
    rw [integral_congr_ae hae_step, integral_map (measurable_frestrictLe k).aemeasurable hsm_rhs]
    change ∫ ω, (1 / 4 : ℝ) * ‖(ω k).1‖ ^ 2 ∂μ = _
    rw [integral_const_mul, ih.2, pow_succ']; ring

instance : IsContinuousOCP multiplicativeGaussianOCP where
  continuous_dynamics := by unfold multiplicativeGaussianOCP embedReal1; fun_prop
  continuous_stageCost := continuous_const
  isCompact_safeSet := isCompact_closedBall 0 1
  isCompact_inputSet := isCompact_closedBall 0 1
  nonempty_origFeasibleSet := by
    refine ⟨0, ?_⟩
    rw [mem_origFeasibleSet_iff]
    refine ⟨Metric.mem_closedBall_self zero_le_one,
      zeroInputPolicy (Metric.mem_closedBall_self zero_le_one), ?_⟩
    rw [mem_origFeasiblePolicies_iff]
    have hrisk := meanSquareStable_origRisk_le multiplicativeGaussianOCP
      (c := 1) (ρ := 1 / 4) (a := 1) ⟨by norm_num, by norm_num⟩ zero_lt_one
      (fun t ↦ (multiplicativeGaussianOCP_moment_bound 0 t).1)
      (fun t ↦ by rw [(multiplicativeGaussianOCP_moment_bound 0 t).2]; simp)
      (fun x hx ↦ by
        simp only [multiplicativeGaussianOCP, Metric.mem_closedBall, dist_zero_right, not_le] at hx
        nlinarith)
    calc origRisk multiplicativeGaussianOCP 0
          (zeroInputPolicy (Metric.mem_closedBall_self zero_le_one))
        ≤ 1 / (1 * (1 - (1 / 4 : ℝ))) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 := hrisk
      _ = 0 := by simp
      _ ≤ multiplicativeGaussianOCP.eps := by norm_num [multiplicativeGaussianOCP]

/-- Concrete witness showing that `IsDiscountedRiskOCP`, `IsContinuousOCP`, and
`(origFeasibleSet ocp).Nonempty` can hold simultaneously when `ocp.distDomain` is unbounded. -/
theorem unboundedSupport_feasible_witness :
    ∃ (ocp : ChanceConstrainedOCP 1 1 1) (_ : IsDiscountedRiskOCP ocp),
      IsContinuousOCP ocp ∧ ¬ Bornology.IsBounded ocp.distDomain ∧
      (origFeasibleSet ocp).Nonempty :=
  ⟨multiplicativeGaussianOCP, inferInstance, inferInstance,
    not_isBounded_multiplicativeGaussianOCP_distDomain,
    IsContinuousOCP.nonempty_origFeasibleSet (ocp := multiplicativeGaussianOCP)⟩

example :
    origRisk multiplicativeGaussianOCP (embedReal1 (1 / 4))
      (zeroInputPolicy (Metric.mem_closedBall_self zero_le_one)) ≤ 1 / 12 := by
  have hrisk := meanSquareStable_origRisk_le multiplicativeGaussianOCP
    (c := 1) (ρ := 1 / 4) (a := 1) ⟨by norm_num, by norm_num⟩ zero_lt_one
    (fun t ↦ (multiplicativeGaussianOCP_moment_bound (embedReal1 (1 / 4)) t).1)
    (fun t ↦ by rw [(multiplicativeGaussianOCP_moment_bound (embedReal1 (1 / 4)) t).2, one_mul])
    (fun x hx ↦ by
      simp only [multiplicativeGaussianOCP, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      nlinarith)
  have hnorm : ‖embedReal1 (1 / 4)‖ ^ 2 = 1 / 16 := by
    rw [norm_sq_euclidean1, embedReal1_apply]; norm_num
  rw [hnorm] at hrisk
  linarith

end UnboundedSupportWitness

/-! ### 4. Initialization Witness: `(ξ₀, ψ₀) = (1, 0)` at `x₀ ∉ X` -/

section InitCounterexample

/-- One-dimensional deterministic-reset OCP with $\mathcal{X} = \mathcal{U} = [-1, 1]$,
$\varepsilon = 1/2$, and $x_{t+1} = 0 \in \mathcal{X}$. -/
noncomputable def resetUnitOCP : ChanceConstrainedOCP 1 1 1 where
  dynamics _ _ _ := 0
  stageCost _ _ := 0
  distLaw := ⟨Measure.dirac 0, inferInstance⟩
  distDomain := Set.univ
  safeSet := Metric.closedBall 0 1
  inputSet := Metric.closedBall 0 1
  gamma := 1 / 2
  eps := 1 / 2

instance : IsDiscountedRiskOCP resetUnitOCP where
  gamma_pos := by norm_num [resetUnitOCP]
  gamma_lt_one := by norm_num [resetUnitOCP]
  eps_nonneg := by norm_num [resetUnitOCP]
  eps_lt_one := by norm_num [resetUnitOCP]
  stageCost_nonneg _ _ := le_rfl
  measurable_dynamics := measurable_const
  measurable_stageCost := measurable_const
  measurableSet_safeSet := measurableSet_closedBall
  measurableSet_inputSet := measurableSet_closedBall
  measurableSet_distDomain := MeasurableSet.univ
  distLaw_compl_distDomain := by simp [resetUnitOCP]

private lemma resetUnitOCP_augTrajLaw_ae_succ_x_eq_zero (s₀ : AugState 1)
    (πAug : AugPolicy 1 1 resetUnitOCP.inputSet) :
    ∀ᵐ ω ∂(augTrajLaw resetUnitOCP s₀ πAug).toMeasure, ∀ t : ℕ, (ω (t + 1)).1.x = 0 := by
  rw [ae_all_iff]; intro t
  refine ae_iff.mpr ?_
  have hm : Measurable (fun ω : AugTraj 1 1 ↦ (frestrictLe t ω, ω (t + 1))) :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  let T : Set ((Π _ : Finset.Iic t, AugState 1 × EuclideanSpace ℝ (Fin 1)) ×
      (AugState 1 × EuclideanSpace ℝ (Fin 1))) :=
    Set.univ ×ˢ (({s : AugState 1 | s.x ≠ 0}) ×ˢ Set.univ)
  have hs : MeasurableSet T :=
    MeasurableSet.univ.prod
      (((measurableSet_singleton 0).compl.preimage (measurable_augState_x 1)).prod
        MeasurableSet.univ)
  have hpre : {ω : AugTraj 1 1 | (ω (t + 1)).1.x ≠ 0} =
      (fun ω ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' T := by ext; simp [T]
  change (augTrajLaw resetUnitOCP s₀ πAug).toMeasure {ω : AugTraj 1 1 | (ω (t + 1)).1.x ≠ 0} = 0
  rw [hpre, ← Measure.map_apply hm hs, augTrajLaw_map_frestrictLe_succ t,
    Measure.compProd_apply hs]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)).mpr ?_
  filter_upwards with ωPre
  rw [← lintegral_indicator_one (measurable_prodMk_left hs),
    lintegral_augStepKernel resetUnitOCP πAug t ωPre
      (measurable_one.indicator (measurable_prodMk_left hs))]
  have hzero : ∀ d u', (Prod.mk ωPre ⁻¹' T).indicator
      (1 : AugState 1 × EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (augStep resetUnitOCP (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u') = 0 := fun d u' ↦
    Set.indicator_of_notMem (by simp [T, resetUnitOCP]) 1
  simp_rw [hzero, lintegral_zero]; rfl

instance : IsContinuousOCP resetUnitOCP where
  continuous_dynamics := continuous_const
  continuous_stageCost := continuous_const
  isCompact_safeSet := isCompact_closedBall 0 1
  isCompact_inputSet := isCompact_closedBall 0 1
  nonempty_origFeasibleSet := by
    refine ⟨0, ?_⟩
    rw [mem_origFeasibleSet_iff]
    refine ⟨Metric.mem_closedBall_self zero_le_one,
      zeroInputPolicy (Metric.mem_closedBall_self zero_le_one), ?_⟩
    rw [mem_origFeasiblePolicies_iff]
    have h0 : origRisk resetUnitOCP 0
        (zeroInputPolicy (Metric.mem_closedBall_self zero_le_one)) = 0 := by
      rw [← augRisk_augPolicyOfOrig, augRisk_def, augRiskENN_def]
      have hae : (fun ω : AugTraj 1 1 ↦
          ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) =ᵐ[
          (augTrajLaw resetUnitOCP (initAugState resetUnitOCP 0)
            (augPolicyOfOrig resetUnitOCP
              (zeroInputPolicy (Metric.mem_closedBall_self zero_le_one)))).toMeasure]
          fun _ ↦ 0 := by
        filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff,
          resetUnitOCP_augTrajLaw_ae_succ_x_eq_zero _ _] with ω h0 hstep hx
        have hpsi : ∀ t : ℕ, (ω t).1.psi = false := fun t ↦ by
          cases t with
          | zero =>
            rw [h0, initAugState_psi]
            have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ resetUnitOCP.safeSet :=
              Metric.mem_closedBall_self zero_le_one
            simp [hmem]
          | succ k =>
            rw [Bool.eq_false_iff]; intro ht
            have hmem : (ω (k + 1)).1.x ∈ resetUnitOCP.safeSet := by
              rw [hx k]; exact Metric.mem_closedBall_self zero_le_one
            exact (((hstep k).2.1).mp ht).2 hmem
        simp [hpsi]
      rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.toReal_zero]
    rw [h0]; norm_num [resetUnitOCP]

/-- Formal counterexample to the $(\xi_0, \psi_0) = (1, 0)$ initialization stated at
`root.tex:186, 244`: when $x_0 = 2 \notin [-1, 1] = \mathcal{X}$ and $x_t = 0 \in \mathcal{X}$ for
all $t \ge 1$, the original violation risk is $1 > \varepsilon$ and `initAugState` (`root.tex:170`)
gives $V^\pi_\mathrm{risk}(s_0) = 1$, whereas $s_0' = [x_0^\top, 1, 0, 1]^\top$ gives
$V^\pi_\mathrm{risk}(s_0') = 0 \ne 1$. -/
theorem initAugState_false_init_counterexample (πOrig : OrigPolicy 1 1 resetUnitOCP.inputSet)
    (πAug : AugPolicy 1 1 resetUnitOCP.inputSet) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)
    let s₀Bad : AugState 1 := ⟨x₀, true, false, ⟨1, zero_le_one, le_rfl⟩⟩
    x₀ ∉ resetUnitOCP.safeSet ∧
    origRisk resetUnitOCP x₀ πOrig = 1 ∧
    resetUnitOCP.eps < origRisk resetUnitOCP x₀ πOrig ∧
    augRisk resetUnitOCP (initAugState resetUnitOCP x₀) πAug = 1 ∧
    augRisk resetUnitOCP s₀Bad πAug = 0 ∧
    augRisk resetUnitOCP s₀Bad πAug ≠ origRisk resetUnitOCP x₀ πOrig := by
  intro x₀ s₀Bad
  have hx₀ : x₀ ∉ resetUnitOCP.safeSet := by
    simp only [resetUnitOCP, x₀, Metric.mem_closedBall, dist_zero_right, not_le]
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have horig1 : origRisk resetUnitOCP x₀ πOrig = 1 :=
    origRisk_eq_one_of_notMem_safeSet (ocp := resetUnitOCP) hx₀ πOrig
  have hgood1 : augRisk resetUnitOCP (initAugState resetUnitOCP x₀) πAug = 1 := by
    rw [initAugState_of_notMem_safeSet resetUnitOCP hx₀]
    exact augRisk_eq_one_of_psi_of_not_xi resetUnitOCP πAug rfl rfl
  have hbad0 : augRisk resetUnitOCP s₀Bad πAug = 0 := by
    rw [augRisk_def, augRiskENN_def]
    have hae : (fun ω : AugTraj 1 1 ↦
        ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) =ᵐ[
        (augTrajLaw resetUnitOCP s₀Bad πAug).toMeasure] fun _ ↦ 0 := by
      filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff,
        resetUnitOCP_augTrajLaw_ae_succ_x_eq_zero s₀Bad πAug] with ω h0 hstep hx
      have hpsi : ∀ t : ℕ, (ω t).1.psi = false := fun t ↦ by
        cases t with
        | zero => rw [h0]
        | succ k =>
          rw [Bool.eq_false_iff]; intro ht
          have hmem : (ω (k + 1)).1.x ∈ resetUnitOCP.safeSet := by
            rw [hx k]; exact Metric.mem_closedBall_self zero_le_one
          exact (((hstep k).2.1).mp ht).2 hmem
      simp [hpsi]
    rw [lintegral_congr_ae hae, lintegral_zero, ENNReal.toReal_zero]
  refine ⟨hx₀, horig1, ?_, hgood1, hbad0, ?_⟩
  · rw [horig1]; norm_num [resetUnitOCP]
  · rw [hbad0, horig1]; norm_num

end InitCounterexample

end Papers.arxiv_2608_01151

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Piecewise-Smooth MDPs, Joint Regularity Counterexample, and Inventory Control

Bidirectional policy and rollout equivalence between a piecewise-smooth MDP (PS-MDP) and its
canonical hybrid MDP augmentation `HybridMDP.ofPSMDP`, the joint-regularity counterexample for
action-wise PS-MDPs (ERRATA Item 1), repaired Proposition 1 under `HasJointRegionRegularity`,
and the 2-period lead-time inventory control example (`example:inv-control`).

## Main declarations

- `Papers.«arxiv-2605.14297».psmdpRegionIndex`, `ExogenousMDP.IsFeasiblePolicy`,
  `psmdpToHybridPolicy`, `hybridToPSMDPPolicy`: unique region index, policy feasibility, and
  bidirectional trajectory/objective-preserving maps.
- `Papers.«arxiv-2605.14297».counterexamplePSMDP`,
  `not_hasSmoothContinuousDynamics_ofPSMDP_counterexample`: ERRATA Item 1 counterexample for
  action-wise `IsPSMDP`.
- `Papers.«arxiv-2605.14297».hasSmoothContinuousDynamics_ofPSMDP_of_joint`,
  `psmdp_hybrid_equivalence`: repaired Proposition 1 under `HasJointRegionRegularity`.
- `Papers.«arxiv-2605.14297».invExogenousMDP`, `isPSMDP_invExogenousMDP`,
  `hasJointRegionRegularity_invExogenousMDP`, `ofPSMDP_inv_cost_eq`, `ofPSMDP_inv_step_eq_le7`,
  `ofPSMDP_inv_step_eq_gt7`: inventory control example (`example:inv-control`).

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{appendix:ps-mdps}`, `\label{def:ps-mdp}`, `\label{prop:ps-mdp-factorization}`
(lines 673--727), and `\label{appendix:reformulation-inv-control}`, `\label{example:inv-control}`
(lines 729--807).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Papers.arxiv_2605_14297

/-! ### 1. Unique Region Index & Policy Feasibility (`prop:ps-mdp-factorization`) -/

/-- Feasibility of a deterministic Markov policy $\pi : \mathbb{N} \to S \to A$ on `M`. -/
def ExogenousMDP.IsFeasiblePolicy {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (π : ℕ → S → A) : Prop :=
  ∀ ⦃s⦄, s ∈ M.stateSet → ∀ t : ℕ, π t s ∈ M.actionSet s

lemma ExogenousMDP.isFeasiblePolicy_def {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ) (π : ℕ → S → A) :
    M.IsFeasiblePolicy π = (∀ ⦃s⦄, s ∈ M.stateSet → ∀ t : ℕ, π t s ∈ M.actionSet s) := by rfl

@[simp] lemma ExogenousMDP.isFeasiblePolicy_iff {S A Ξ : Type*} [MeasurableSpace Ξ]
    {M : ExogenousMDP S A Ξ} {π : ℕ → S → A} :
    M.IsFeasiblePolicy π ↔ ∀ ⦃s⦄, s ∈ M.stateSet → ∀ t : ℕ, π t s ∈ M.actionSet s := by rfl

/-- Forward invariance of `M.stateSet` along rollouts of a feasible policy. -/
lemma ExogenousMDP.rolloutState_mem_stateSet {S A Ξ : Type*} [MeasurableSpace Ξ]
    (M : ExogenousMDP S A Ξ)
    (hInv : ∀ ⦃s⦄, s ∈ M.stateSet → ∀ ⦃a⦄, a ∈ M.actionSet s → ∀ ξ, M.step s a ξ ∈ M.stateSet)
    {π : ℕ → S → A} (hFeas : M.IsFeasiblePolicy π) {s₀ : S} (hs₀ : s₀ ∈ M.stateSet)
    (ξ : ℕ → Ξ) : ∀ t : ℕ, M.rolloutState π s₀ ξ t ∈ M.stateSet
  | 0 => by simp [hs₀]
  | t + 1 => by
    have ih := M.rolloutState_mem_stateSet hInv hFeas hs₀ ξ t
    simp [hInv ih (hFeas ih t) (ξ t)]

/-- Forward invariance of `M.stateSet` along rollouts on `M.toExogenousMDP`. -/
lemma HybridMDP.toExogenousMDP_rolloutState_mem_stateSet {dS p : ℕ} {X Ξ : Type*}
    [MeasurableSpace Ξ] (M : HybridMDP dS p X Ξ)
    {π : ℕ → EuclideanSpace ℝ (Fin dS) → X × EuclideanSpace ℝ (Fin p)}
    (hFeas : M.toExogenousMDP.IsFeasiblePolicy π) {s₀ : EuclideanSpace ℝ (Fin dS)}
    (hs₀ : s₀ ∈ M.stateSet) (ξ : ℕ → Ξ) (t : ℕ) :
    M.toExogenousMDP.rolloutState π s₀ ξ t ∈ M.stateSet := by
  have hmem := M.toExogenousMDP.rolloutState_mem_stateSet
    (fun s hs a ha ξ' ↦ by
      simp only [HybridMDP.toExogenousMDP_stateSet, HybridMDP.toExogenousMDP_actionSet,
        HybridMDP.toExogenousMDP_step, mem_ofPred_eq] at hs ha ⊢
      exact M.step_mem_stateSet hs a.1 ha ξ')
    hFeas (by simpa [HybridMDP.toExogenousMDP_stateSet] using hs₀) ξ t
  simpa [HybridMDP.toExogenousMDP_stateSet] using hmem

/-- Reverse projection $(x_t(s), b_t(s)) \mapsto b_t(s)$ from hybrid to PS-MDP policies. -/
def hybridToPSMDPPolicy {dS p J : ℕ}
    (πH : ℕ → EuclideanSpace ℝ (Fin dS) → Fin J × EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p) := fun t s ↦ (πH t s).2

lemma hybridToPSMDPPolicy_def {dS p J : ℕ}
    (πH : ℕ → EuclideanSpace ℝ (Fin dS) → Fin J × EuclideanSpace ℝ (Fin p)) :
    hybridToPSMDPPolicy πH = fun t s ↦ (πH t s).2 := by rfl

@[simp] lemma hybridToPSMDPPolicy_apply {dS p J : ℕ}
    (πH : ℕ → EuclideanSpace ℝ (Fin dS) → Fin J × EuclideanSpace ℝ (Fin p))
    (t : ℕ) (s : EuclideanSpace ℝ (Fin dS)) : hybridToPSMDPPolicy πH t s = (πH t s).2 := by rfl

section PS

variable {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ}
  {A : Set (EuclideanSpace ℝ (Fin p))} {B : Fin J → Set (EuclideanSpace ℝ (Fin p))}

/-- Every feasible action $a \in \mathcal{A}$ belongs to a unique partition region $\mathcal{B}^j$.
-/
lemma IsPSMDP.existsUnique_region_of_mem (hPS : IsPSMDP M A B)
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ∈ A) : ∃! j : Fin J, a ∈ B j := by
  have haU : a ∈ ⋃ j : Fin J, B j := by rwa [hPS.iUnion_eq]
  rcases mem_iUnion.mp haU with ⟨j, hj⟩
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  by_contra hkj; exact (hPS.pairwiseDisjoint hkj).le_bot ⟨hk, hj⟩

/-- Totalized unique region index $j \in \mathrm{Fin}\,J$ such that $a \in \mathcal{B}^j$ when
$a \in \mathcal{A}$, defaulting to $0$ outside $\mathcal{A}$. -/
def psmdpRegionIndex [NeZero J] (hPS : IsPSMDP M A B) (a : EuclideanSpace ℝ (Fin p)) : Fin J :=
  @dite _ (a ∈ A) (Classical.propDecidable _)
    (fun h ↦ (hPS.existsUnique_region_of_mem h).choose) (fun _ ↦ 0)

lemma psmdpRegionIndex_def [NeZero J] (hPS : IsPSMDP M A B) (a : EuclideanSpace ℝ (Fin p)) :
    psmdpRegionIndex hPS a = @dite _ (a ∈ A) (Classical.propDecidable _)
      (fun h ↦ (hPS.existsUnique_region_of_mem h).choose) (fun _ ↦ 0) := by rfl

@[simp] lemma psmdpRegionIndex_apply [NeZero J] (hPS : IsPSMDP M A B)
    (a : EuclideanSpace ℝ (Fin p)) :
    psmdpRegionIndex hPS a = @dite _ (a ∈ A) (Classical.propDecidable _)
      (fun h ↦ (hPS.existsUnique_region_of_mem h).choose) (fun _ ↦ 0) := by rfl

/-- Any feasible action $a \in \mathcal{A}$ lies in `B (psmdpRegionIndex hPS a)`. -/
lemma psmdpRegionIndex_mem [NeZero J] (hPS : IsPSMDP M A B)
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ∈ A) : a ∈ B (psmdpRegionIndex hPS a) := by
  classical
  simp only [psmdpRegionIndex_def, ha, ↓reduceDIte]
  exact (hPS.existsUnique_region_of_mem ha).choose_spec.1

/-- If $a \in \mathcal{B}^j$, then `psmdpRegionIndex hPS a = j`. -/
lemma psmdpRegionIndex_unique [NeZero J] (hPS : IsPSMDP M A B)
    {a : EuclideanSpace ℝ (Fin p)} {j : Fin J} (hj : a ∈ B j) :
    psmdpRegionIndex hPS a = j := by
  classical
  have ha : a ∈ A := by rw [← hPS.iUnion_eq]; exact mem_iUnion.mpr ⟨j, hj⟩
  simp only [psmdpRegionIndex_def, ha, ↓reduceDIte]
  exact ((hPS.existsUnique_region_of_mem ha).choose_spec.2 j hj).symm

/-- For $a \in \mathcal{A}$, `psmdpRegionIndex hPS a = j` iff $a \in \mathcal{B}^j$. -/
lemma psmdpRegionIndex_eq_iff [NeZero J] (hPS : IsPSMDP M A B)
    {a : EuclideanSpace ℝ (Fin p)} (ha : a ∈ A) (j : Fin J) :
    psmdpRegionIndex hPS a = j ↔ a ∈ B j :=
  ⟨fun h ↦ h ▸ psmdpRegionIndex_mem hPS ha, psmdpRegionIndex_unique hPS⟩

/-- Forward invariance of `M.stateSet` along rollouts of a feasible PS-MDP policy. -/
lemma IsPSMDP.rolloutState_mem_stateSet (hPS : IsPSMDP M A B)
    {π : ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p)} (hFeas : M.IsFeasiblePolicy π)
    {s₀ : EuclideanSpace ℝ (Fin dS)} (hs₀ : s₀ ∈ M.stateSet) (ξ : ℕ → Ξ) (t : ℕ) :
    M.rolloutState π s₀ ξ t ∈ M.stateSet := by
  refine M.rolloutState_mem_stateSet (fun s hs a ha ξ' ↦ ?_) hFeas hs₀ ξ t
  rw [hPS.actionSet_eq s hs] at ha; exact hPS.step_mem_stateSet hs ha ξ'

/-! ### 2. Bidirectional Rollout & Objective Equivalence (`prop:ps-mdp-factorization`) -/

/-- Forward lift $\pi_t(s) \mapsto (j(s, t), \pi_t(s))$ from PS-MDP policies to hybrid policies. -/
def psmdpToHybridPolicy [NeZero J] (hPS : IsPSMDP M A B)
    (π : ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin dS) → Fin J × EuclideanSpace ℝ (Fin p) :=
  fun t s ↦ (psmdpRegionIndex hPS (π t s), π t s)

lemma psmdpToHybridPolicy_def [NeZero J] (hPS : IsPSMDP M A B)
    (π : ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p)) :
    psmdpToHybridPolicy hPS π = fun t s ↦ (psmdpRegionIndex hPS (π t s), π t s) := by rfl

@[simp] lemma psmdpToHybridPolicy_apply [NeZero J] (hPS : IsPSMDP M A B)
    (π : ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (s : EuclideanSpace ℝ (Fin dS)) :
    psmdpToHybridPolicy hPS π t s = (psmdpRegionIndex hPS (π t s), π t s) := by rfl

/-- `psmdpToHybridPolicy hPS π` is feasible for `(HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP`
whenever $\pi$ is feasible for $M$. -/
lemma isFeasiblePolicy_psmdpToHybridPolicy [NeZero J] (hPS : IsPSMDP M A B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    {π : ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p)} (hFeas : M.IsFeasiblePolicy π) :
    (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.IsFeasiblePolicy
      (psmdpToHybridPolicy hPS π) := by
  intro s hs t
  simp only [HybridMDP.toExogenousMDP_stateSet, HybridMDP.ofPSMDP_stateSet] at hs
  have hmem : π t s ∈ A := by rw [← hPS.actionSet_eq s hs]; exact hFeas hs t
  simpa [HybridMDP.toExogenousMDP_actionSet, HybridMDP.ofPSMDP_contActionSet] using
    psmdpRegionIndex_mem hPS hmem

/-- Exact state-trajectory agreement under the forward lift $\pi \mapsto \tilde{\pi}$. -/
lemma rolloutState_psmdpToHybridPolicy [NeZero J] (hPS : IsPSMDP M A B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (π : ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p))
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ξ : ℕ → Ξ) : ∀ t : ℕ,
    (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.rolloutState
      (psmdpToHybridPolicy hPS π) s₀ ξ t = M.rolloutState π s₀ ξ t
  | 0 => by simp
  | t + 1 => by simp [rolloutState_psmdpToHybridPolicy hPS noiseLaw π s₀ ξ t]

/-- Exact per-period cost agreement under the forward lift $\pi \mapsto \tilde{\pi}$. -/
lemma rolloutCost_psmdpToHybridPolicy [NeZero J] (hPS : IsPSMDP M A B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (π : ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p))
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ξ : ℕ → Ξ) (t : ℕ) :
    (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.rolloutCost
      (psmdpToHybridPolicy hPS π) s₀ ξ t = M.rolloutCost π s₀ ξ t := by
  simp [rolloutState_psmdpToHybridPolicy]

/-- Finite-horizon objective agreement under the forward lift $\pi \mapsto \tilde{\pi}$. -/
theorem finiteHorizonObjective_psmdpToHybridPolicy [NeZero J] (hPS : IsPSMDP M A B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (hScenario : M.scenarioLaw = (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.scenarioLaw)
    (π : ℕ → EuclideanSpace ℝ (Fin dS) → EuclideanSpace ℝ (Fin p))
    (T : ℕ) (γ : ℝ) (s₀ : EuclideanSpace ℝ (Fin dS)) :
    (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.finiteHorizonObjective T γ s₀
      (psmdpToHybridPolicy hPS π) = M.finiteHorizonObjective T γ s₀ π := by
  simp only [ExogenousMDP.finiteHorizonObjective_def, rolloutCost_psmdpToHybridPolicy, hScenario]

/-- `hybridToPSMDPPolicy πH` is feasible for $M$ whenever $\tilde{\pi}$ is feasible for
`(HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP`. -/
lemma isFeasiblePolicy_hybridToPSMDPPolicy (hPS : IsPSMDP M A B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    {πH : ℕ → EuclideanSpace ℝ (Fin dS) → Fin J × EuclideanSpace ℝ (Fin p)}
    (hFeas : (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.IsFeasiblePolicy πH) :
    M.IsFeasiblePolicy (hybridToPSMDPPolicy πH) := by
  intro s hs t
  have hb : (πH t s).2 ∈ B (πH t s).1 := by
    simpa [HybridMDP.toExogenousMDP_stateSet, HybridMDP.toExogenousMDP_actionSet,
      HybridMDP.ofPSMDP_stateSet, HybridMDP.ofPSMDP_contActionSet] using
      hFeas (by simpa [HybridMDP.toExogenousMDP_stateSet, HybridMDP.ofPSMDP_stateSet] using hs) t
  rw [hPS.actionSet_eq s hs, ← hPS.iUnion_eq]; exact mem_iUnion.mpr ⟨(πH t s).1, hb⟩

/-- Exact state-trajectory agreement under the reverse projection $\tilde{\pi} \mapsto \pi$. -/
lemma rolloutState_hybridToPSMDPPolicy (hPS : IsPSMDP M A B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (πH : ℕ → EuclideanSpace ℝ (Fin dS) → Fin J × EuclideanSpace ℝ (Fin p))
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ξ : ℕ → Ξ) : ∀ t : ℕ,
    M.rolloutState (hybridToPSMDPPolicy πH) s₀ ξ t =
      (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.rolloutState πH s₀ ξ t
  | 0 => by simp
  | t + 1 => by simp [rolloutState_hybridToPSMDPPolicy hPS noiseLaw πH s₀ ξ t]

/-- Exact per-period cost agreement under the reverse projection $\tilde{\pi} \mapsto \pi$. -/
lemma rolloutCost_hybridToPSMDPPolicy (hPS : IsPSMDP M A B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (πH : ℕ → EuclideanSpace ℝ (Fin dS) → Fin J × EuclideanSpace ℝ (Fin p))
    (s₀ : EuclideanSpace ℝ (Fin dS)) (ξ : ℕ → Ξ) (t : ℕ) :
    M.rolloutCost (hybridToPSMDPPolicy πH) s₀ ξ t =
      (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.rolloutCost πH s₀ ξ t := by
  simp [rolloutState_hybridToPSMDPPolicy hPS noiseLaw]

/-- Finite-horizon objective agreement under the reverse projection $\tilde{\pi} \mapsto \pi$. -/
theorem finiteHorizonObjective_hybridToPSMDPPolicy (hPS : IsPSMDP M A B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (hScenario : M.scenarioLaw = (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.scenarioLaw)
    (πH : ℕ → EuclideanSpace ℝ (Fin dS) → Fin J × EuclideanSpace ℝ (Fin p))
    (T : ℕ) (γ : ℝ) (s₀ : EuclideanSpace ℝ (Fin dS)) :
    M.finiteHorizonObjective T γ s₀ (hybridToPSMDPPolicy πH) =
      (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.finiteHorizonObjective T γ s₀ πH := by
  simp only [ExogenousMDP.finiteHorizonObjective_def,
    rolloutCost_hybridToPSMDPPolicy hPS noiseLaw, hScenario]

end PS

/-! ### 3. ERRATA Item 1 Counterexample & Repaired Proposition 1 -/

/-- Explicit 1-dimensional counterexample `ExogenousMDP` with $d_{\mathcal{S}} = 1$, $p = 1$,
$J = 1$, $\mathcal{S} = \mathcal{A} = \mathcal{B}^0 = \mathbb{R}$, $f = 0$, and
$c(s, a, \xi) = \mathbf{1}\{s_0 > 0\}$. -/
def counterexamplePSMDP :
    ExogenousMDP (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) Unit where
  stateSet := Set.univ
  actionSet _ := Set.univ
  cost s _ _ := if 0 < s 0 then 1 else 0
  step _ _ _ := 0
  scenarioLaw := Measure.dirac (fun _ ↦ ())
  isProb_scenarioLaw := inferInstance

lemma counterexamplePSMDP_def : counterexamplePSMDP =
    { stateSet := Set.univ, actionSet := fun _ ↦ Set.univ,
      cost := fun s _ _ ↦ if 0 < s 0 then 1 else 0, step := fun _ _ _ ↦ 0,
      scenarioLaw := Measure.dirac (fun _ ↦ ()), isProb_scenarioLaw := inferInstance } := by rfl

@[simp] lemma counterexamplePSMDP_stateSet : counterexamplePSMDP.stateSet = Set.univ := by rfl
@[simp] lemma counterexamplePSMDP_cost (s a : EuclideanSpace ℝ (Fin 1)) (ξ : Unit) :
    counterexamplePSMDP.cost s a ξ = if 0 < s 0 then 1 else 0 := by rfl
@[simp] lemma counterexamplePSMDP_step (s a : EuclideanSpace ℝ (Fin 1)) (ξ : Unit) :
    counterexamplePSMDP.step s a ξ = 0 := by rfl

/-- `counterexamplePSMDP` satisfies all conditions of `IsPSMDP` (`def:ps-mdp`). -/
theorem isPSMDP_counterexamplePSMDP :
    IsPSMDP counterexamplePSMDP Set.univ (fun _ : Fin 1 ↦ Set.univ) where
  actionSet_eq _ _ := rfl
  step_mem_stateSet _ _ _ _ _ := mem_univ _
  measurable_cost := Measurable.ite
    (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_fst.comp continuous_fst)).measurable measurableSet_Ioi)
    measurable_const measurable_const
  measurable_step := measurable_const
  iUnion_eq := iUnion_const _
  pairwiseDisjoint _ _ h := False.elim (h (Subsingleton.elim _ _))
  isConnected_region _ := isConnected_univ
  continuousOn_cost_action _ _ _ _ := continuousOn_const
  continuousOn_step_action _ _ _ _ := continuousOn_const
  ae_differentiableWithinAt_cost_action _ _ _ _ :=
    Filter.Eventually.of_forall fun _ ↦ differentiableWithinAt_const _
  ae_differentiableWithinAt_step_action _ _ _ _ :=
    Filter.Eventually.of_forall fun _ ↦ differentiableWithinAt_const _

/-- ERRATA Item 1 counterexample: action-wise `IsPSMDP` alone does NOT imply joint
`HybridMDP.HasSmoothContinuousDynamics` for `HybridMDP.ofPSMDP`. -/
theorem not_hasSmoothContinuousDynamics_ofPSMDP_counterexample :
    ¬ (HybridMDP.ofPSMDP isPSMDP_counterexamplePSMDP
      (Measure.dirac ())).HasSmoothContinuousDynamics := by
  intro hSmooth
  have hContOn := hSmooth.continuousOn_cost 0 ()
  simp only [HybridMDP.ofPSMDP_stateSet, HybridMDP.ofPSMDP_contActionSet,
    HybridMDP.ofPSMDP_cost, counterexamplePSMDP_stateSet, univ_prod_univ,
    continuousOn_univ, counterexamplePSMDP_cost] at hContOn
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (WithLp.toLp 2 (fun _ ↦ t), 0)
  have hγ : Continuous γ := ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)).prodMk continuous_const
  have hComp : Continuous (fun t : ℝ ↦ if 0 < (γ t).1 0 then (1 : ℝ) else 0) := hContOn.comp hγ
  have hEv : (fun t : ℝ ↦ if 0 < (γ t).1 0 then (1 : ℝ) else 0) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht; simp [γ, ht']
  have hLim1 : Tendsto (fun t : ℝ ↦ if 0 < (γ t).1 0 then (1 : ℝ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr' hEv.symm
  have hLim0 : Tendsto (fun t : ℝ ↦ if 0 < (γ t).1 0 then (1 : ℝ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h0 : (if 0 < (γ 0).1 0 then (1 : ℝ) else 0) = 0 := by simp [γ]
    simpa [h0] using (hComp.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  have hEq : (1 : ℝ) = 0 := tendsto_nhds_unique hLim1 hLim0; norm_num at hEq

/-- Repaired Proposition 1 (smoothness half): under `IsPSMDP` and `HasJointRegionRegularity`,
`HybridMDP.ofPSMDP` satisfies `HasSmoothContinuousDynamics`. -/
theorem hasSmoothContinuousDynamics_ofPSMDP_of_joint
    {dS p J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ}
    {A : Set (EuclideanSpace ℝ (Fin p))} {B : Fin J → Set (EuclideanSpace ℝ (Fin p))}
    (hPS : IsPSMDP M A B) (hJoint : HasJointRegionRegularity M B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw] :
    (HybridMDP.ofPSMDP hPS noiseLaw).HasSmoothContinuousDynamics where
  continuousOn_step x ξ := by simpa using hJoint.continuousOn_step x ξ
  continuousOn_cost x ξ := by simpa using hJoint.continuousOn_cost x ξ
  ae_differentiableWithinAt_step x ξ := by simpa using hJoint.ae_differentiableWithinAt_step x ξ
  ae_differentiableWithinAt_cost x ξ := by simpa using hJoint.ae_differentiableWithinAt_cost x ξ

/-- Repaired Proposition 1 (`\label{prop:ps-mdp-factorization}`): under `IsPSMDP` and
`HasJointRegionRegularity`, `HybridMDP.ofPSMDP hPS noiseLaw` satisfies
`HasSmoothContinuousDynamics` and admits exact bidirectional feasible-policy, trajectory, cost,
and finite-horizon objective equivalence. -/
theorem psmdp_hybrid_equivalence
    {dS p J : ℕ} [NeZero J] {Ξ : Type*} [MeasurableSpace Ξ]
    {M : ExogenousMDP (EuclideanSpace ℝ (Fin dS)) (EuclideanSpace ℝ (Fin p)) Ξ}
    {A : Set (EuclideanSpace ℝ (Fin p))} {B : Fin J → Set (EuclideanSpace ℝ (Fin p))}
    (hPS : IsPSMDP M A B) (hJoint : HasJointRegionRegularity M B)
    (noiseLaw : Measure Ξ) [IsProbabilityMeasure noiseLaw]
    (hScenario : M.scenarioLaw = (HybridMDP.ofPSMDP hPS noiseLaw).toExogenousMDP.scenarioLaw) :
    let Mtilde := HybridMDP.ofPSMDP hPS noiseLaw
    Mtilde.HasSmoothContinuousDynamics ∧
      (∀ π, M.IsFeasiblePolicy π →
        ∃ πH, Mtilde.toExogenousMDP.IsFeasiblePolicy πH ∧
          (∀ s₀ ∈ M.stateSet, ∀ ξ t,
            Mtilde.toExogenousMDP.rolloutState πH s₀ ξ t = M.rolloutState π s₀ ξ t ∧
            Mtilde.toExogenousMDP.rolloutCost πH s₀ ξ t = M.rolloutCost π s₀ ξ t) ∧
          (∀ T γ, ∀ s₀ ∈ M.stateSet,
            Mtilde.toExogenousMDP.finiteHorizonObjective T γ s₀ πH =
              M.finiteHorizonObjective T γ s₀ π)) ∧
      (∀ πH, Mtilde.toExogenousMDP.IsFeasiblePolicy πH →
        ∃ π, M.IsFeasiblePolicy π ∧
          (∀ s₀ ∈ M.stateSet, ∀ ξ t,
            M.rolloutState π s₀ ξ t = Mtilde.toExogenousMDP.rolloutState πH s₀ ξ t ∧
            M.rolloutCost π s₀ ξ t = Mtilde.toExogenousMDP.rolloutCost πH s₀ ξ t) ∧
          (∀ T γ, ∀ s₀ ∈ M.stateSet,
            M.finiteHorizonObjective T γ s₀ π =
              Mtilde.toExogenousMDP.finiteHorizonObjective T γ s₀ πH)) := by
  refine ⟨hasSmoothContinuousDynamics_ofPSMDP_of_joint hPS hJoint noiseLaw, ?_, ?_⟩
  · intro π hFeas
    refine ⟨psmdpToHybridPolicy hPS π,
      isFeasiblePolicy_psmdpToHybridPolicy hPS noiseLaw hFeas, ?_, ?_⟩
    · intro s₀ _ ξ t
      exact ⟨rolloutState_psmdpToHybridPolicy hPS noiseLaw π s₀ ξ t,
        rolloutCost_psmdpToHybridPolicy hPS noiseLaw π s₀ ξ t⟩
    · intro T γ s₀ _
      exact finiteHorizonObjective_psmdpToHybridPolicy hPS noiseLaw hScenario π T γ s₀
  · intro πH hFeas
    refine ⟨hybridToPSMDPPolicy πH,
      isFeasiblePolicy_hybridToPSMDPPolicy hPS noiseLaw hFeas, ?_, ?_⟩
    · intro s₀ _ ξ t
      exact ⟨rolloutState_hybridToPSMDPPolicy hPS noiseLaw πH s₀ ξ t,
        rolloutCost_hybridToPSMDPPolicy hPS noiseLaw πH s₀ ξ t⟩
    · intro T γ s₀ _
      exact finiteHorizonObjective_hybridToPSMDPPolicy hPS noiseLaw hScenario πH T γ s₀

/-! ### 4. Example 3: Inventory Control with Fixed Costs and Varying Lead Times -/

/-- Valid states for Example 3: on-hand inventory $I \in \mathbb{R}$, $Q_1, Q_2 \ge 0$. -/
def invStateSet : Set (EuclideanSpace ℝ (Fin 3)) := {s | 0 ≤ s 1 ∧ 0 ≤ s 2}
lemma invStateSet_def :
    invStateSet = {s : EuclideanSpace ℝ (Fin 3) | 0 ≤ s 1 ∧ 0 ≤ s 2} := by rfl
@[simp] lemma mem_invStateSet {s : EuclideanSpace ℝ (Fin 3)} :
    s ∈ invStateSet ↔ 0 ≤ s 1 ∧ 0 ≤ s 2 := by rfl

/-- Feasible order quantities $a \in [0, 20]$ for Example 3. -/
def invActionSet : Set (EuclideanSpace ℝ (Fin 1)) := {a | a 0 ∈ Set.Icc (0 : ℝ) 20}
lemma invActionSet_def :
    invActionSet = {a : EuclideanSpace ℝ (Fin 1) | a 0 ∈ Set.Icc (0 : ℝ) 20} := by rfl
@[simp] lemma mem_invActionSet {a : EuclideanSpace ℝ (Fin 1)} :
    a ∈ invActionSet ↔ a 0 ∈ Set.Icc (0 : ℝ) 20 := by rfl

/-- Four smooth action regions partitioning $[0, 20]$: $[0, 5]$, $(5, 7]$, $(7, 10]$, $(10, 20]$. -/
def invRegion : Fin 4 → Set (EuclideanSpace ℝ (Fin 1))
  | 0 => {a | a 0 ∈ Set.Icc (0 : ℝ) 5}
  | 1 => {a | a 0 ∈ Set.Ioc (5 : ℝ) 7}
  | 2 => {a | a 0 ∈ Set.Ioc (7 : ℝ) 10}
  | 3 => {a | a 0 ∈ Set.Ioc (10 : ℝ) 20}
lemma invRegion_def (j : Fin 4) : invRegion j = match j with
    | 0 => {a : EuclideanSpace ℝ (Fin 1) | a 0 ∈ Set.Icc (0 : ℝ) 5}
    | 1 => {a : EuclideanSpace ℝ (Fin 1) | a 0 ∈ Set.Ioc (5 : ℝ) 7}
    | 2 => {a : EuclideanSpace ℝ (Fin 1) | a 0 ∈ Set.Ioc (7 : ℝ) 10}
    | 3 => {a : EuclideanSpace ℝ (Fin 1) | a 0 ∈ Set.Ioc (10 : ℝ) 20} := by rfl
@[simp] lemma mem_invRegion_zero {a : EuclideanSpace ℝ (Fin 1)} :
    a ∈ invRegion 0 ↔ a 0 ∈ Set.Icc (0 : ℝ) 5 := by rfl
@[simp] lemma mem_invRegion_one {a : EuclideanSpace ℝ (Fin 1)} :
    a ∈ invRegion 1 ↔ a 0 ∈ Set.Ioc (5 : ℝ) 7 := by rfl
@[simp] lemma mem_invRegion_two {a : EuclideanSpace ℝ (Fin 1)} :
    a ∈ invRegion 2 ↔ a 0 ∈ Set.Ioc (7 : ℝ) 10 := by rfl
@[simp] lemma mem_invRegion_three {a : EuclideanSpace ℝ (Fin 1)} :
    a ∈ invRegion 3 ↔ a 0 ∈ Set.Ioc (10 : ℝ) 20 := by rfl

/-- Supplier fixed ordering cost $\mathrm{FixedCost}(a)$ with brackets at $5$ and $10$. -/
def invFixedCost (a : ℝ) : ℝ := if a ≤ 5 then 0 else if a ≤ 10 then 10 else 20
lemma invFixedCost_def (a : ℝ) :
    invFixedCost a = if a ≤ 5 then 0 else if a ≤ 10 then 10 else 20 := by rfl
@[simp] lemma invFixedCost_apply (a : ℝ) :
    invFixedCost a = if a ≤ 5 then 0 else if a ≤ 10 then 10 else 20 := by rfl

/-- Mode-wise fixed cost constants $(K_1, K_2, K_3, K_4) = (0, 10, 10, 20)$. -/
def invModeFixedCost : Fin 4 → ℝ := ![0, 10, 10, 20]
lemma invModeFixedCost_def : invModeFixedCost = ![0, 10, 10, 20] := by rfl
@[simp] lemma invModeFixedCost_zero : invModeFixedCost 0 = 0 := by rfl
@[simp] lemma invModeFixedCost_one : invModeFixedCost 1 = 10 := by rfl
@[simp] lemma invModeFixedCost_two : invModeFixedCost 2 = 10 := by rfl
@[simp] lemma invModeFixedCost_three : invModeFixedCost 3 = 20 := by rfl

/-- Per-period stage cost $u(\xi - I)^+ + h(I - \xi)^+ + \mathrm{FixedCost}(a)$ for Example 3. -/
def invCost (u h : ℝ) (s : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : ℝ := u * max (ξ - s 0) 0 + h * max (s 0 - ξ) 0 + invFixedCost (a 0)
lemma invCost_def (u h : ℝ) (s : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : invCost u h s a ξ =
      u * max (ξ - s 0) 0 + h * max (s 0 - ξ) 0 + invFixedCost (a 0) := by rfl
@[simp] lemma invCost_apply (u h : ℝ) (s : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) : invCost u h s a ξ =
      u * max (ξ - s 0) 0 + h * max (s 0 - ξ) 0 + invFixedCost (a 0) := by rfl

/-- State transition $f(s, a, \xi)$ for Example 3 (lead time $2$ if $a \le 7$, $3$ if $a > 7$). -/
def invStep (s : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
  ![max (s 0 - ξ) 0 + s 1, if a 0 ≤ 7 then s 2 + a 0 else s 2, if a 0 ≤ 7 then 0 else a 0]
lemma invStep_def (s : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ) :
    invStep s a ξ = WithLp.toLp 2 ![max (s 0 - ξ) 0 + s 1,
      if a 0 ≤ 7 then s 2 + a 0 else s 2, if a 0 ≤ 7 then 0 else a 0] := by rfl
@[simp] lemma invStep_apply (s : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : invStep s a ξ = WithLp.toLp 2 ![max (s 0 - ξ) 0 + s 1,
      if a 0 ≤ 7 then s 2 + a 0 else s 2, if a 0 ≤ 7 then 0 else a 0] := by rfl

/-- Exogenous MDP formulation of the inventory control problem (`example:inv-control`). -/
def invExogenousMDP (u h : ℝ) (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw] :
    ExogenousMDP (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1)) ℝ where
  stateSet := invStateSet
  actionSet _ := invActionSet
  cost := invCost u h
  step := invStep
  scenarioLaw := Measure.infinitePi (fun _ : ℕ ↦ noiseLaw)
  isProb_scenarioLaw := inferInstance
lemma invExogenousMDP_def (u h : ℝ) (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw] :
    invExogenousMDP u h noiseLaw =
      { stateSet := invStateSet, actionSet := fun _ ↦ invActionSet, cost := invCost u h,
        step := invStep, scenarioLaw := Measure.infinitePi (fun _ : ℕ ↦ noiseLaw),
        isProb_scenarioLaw := inferInstance } := by rfl
@[simp] lemma invExogenousMDP_stateSet (u h : ℝ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] :
    (invExogenousMDP u h noiseLaw).stateSet = invStateSet := by rfl
@[simp] lemma invExogenousMDP_actionSet (u h : ℝ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] (s : EuclideanSpace ℝ (Fin 3)) :
    (invExogenousMDP u h noiseLaw).actionSet s = invActionSet := by rfl
@[simp] lemma invExogenousMDP_cost (u h : ℝ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] : (invExogenousMDP u h noiseLaw).cost = invCost u h := by rfl
@[simp] lemma invExogenousMDP_step (u h : ℝ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] : (invExogenousMDP u h noiseLaw).step = invStep := by rfl

private abbrev InvSB := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)
private abbrev InvSAΞ := InvSB × ℝ

private lemma invRegion_iUnion : (⋃ j : Fin 4, invRegion j) = invActionSet := by
  ext a; simp only [mem_iUnion, mem_invActionSet, Set.mem_Icc]; constructor
  · rintro ⟨j, hj⟩; fin_cases j <;> simp only [invRegion, mem_ofPred_eq, Set.mem_Icc,
      Set.mem_Ioc] at hj <;> constructor <;> linarith
  · rintro ⟨h0, h20⟩
    by_cases h5 : a 0 ≤ 5; · exact ⟨0, by simp [h0, h5]⟩
    by_cases h7 : a 0 ≤ 7; · exact ⟨1, by simp [lt_of_not_ge h5, h7]⟩
    by_cases h10 : a 0 ≤ 10; · exact ⟨2, by simp [lt_of_not_ge h7, h10]⟩
    exact ⟨3, by simp [lt_of_not_ge h10, h20]⟩

private lemma invRegion_pairwiseDisjoint :
    Pairwise (fun i j : Fin 4 ↦ Disjoint (invRegion i) (invRegion j)) := by
  intro i j hij; rw [Set.disjoint_left]; intro a hai haj
  fin_cases i <;> fin_cases j <;> simp only [invRegion, mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc,
    ne_eq, not_true_eq_false] at hij hai haj <;> linarith

private lemma convex_coord1_preimage {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ {a : EuclideanSpace ℝ (Fin 1) | a 0 ∈ S} := by
  rw [convex_iff_forall_pos]; intro x hx y hy a b ha hb hab
  exact hS hx hy ha.le hb.le hab

private lemma invRegion_isConnected (j : Fin 4) : IsConnected (invRegion j) := by
  fin_cases j
  · exact (convex_coord1_preimage (convex_Icc (0 : ℝ) 5)).isConnected
      ⟨WithLp.toLp 2 (fun _ ↦ 0), by simp⟩
  · exact (convex_coord1_preimage (convex_Ioc (5 : ℝ) 7)).isConnected
      ⟨WithLp.toLp 2 (fun _ ↦ 6), by simp; norm_num⟩
  · exact (convex_coord1_preimage (convex_Ioc (7 : ℝ) 10)).isConnected
      ⟨WithLp.toLp 2 (fun _ ↦ 8), by simp; norm_num⟩
  · exact (convex_coord1_preimage (convex_Ioc (10 : ℝ) 20)).isConnected
      ⟨WithLp.toLp 2 (fun _ ↦ 15), by simp; norm_num⟩

private lemma invFixedCost_eq_on_region (j : Fin 4) {a : EuclideanSpace ℝ (Fin 1)}
    (ha : a ∈ invRegion j) : invFixedCost (a 0) = invModeFixedCost j := by
  fin_cases j <;> simp only [invRegion, mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc] at ha
  · simp [invFixedCost, ha.2]
  · simp [invFixedCost, not_le.mpr ha.1, show a 0 ≤ 10 from le_trans ha.2 (by norm_num)]
  · simp [invFixedCost, not_le.mpr (lt_trans (by norm_num) ha.1 : (5 : ℝ) < a 0), ha.2]
  · simp [invFixedCost, not_le.mpr (lt_trans (by norm_num) ha.1 : (5 : ℝ) < a 0), not_le.mpr ha.1]

private lemma invStep_eq_on_region (j : Fin 4) (s : EuclideanSpace ℝ (Fin 3))
    {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ invRegion j) (ξ : ℝ) :
    invStep s a ξ = if j.1 < 2 then WithLp.toLp 2 ![max (s 0 - ξ) 0 + s 1, s 2 + a 0, 0]
      else WithLp.toLp 2 ![max (s 0 - ξ) 0 + s 1, s 2, a 0] := by
  fin_cases j <;> simp only [invRegion, mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc] at ha
  · simp [invStep, show a 0 ≤ 7 from le_trans ha.2 (by norm_num)]
  · simp [invStep, ha.2]
  · simp [invStep, not_le.mpr ha.1]
  · simp [invStep, not_le.mpr (lt_trans (by norm_num) ha.1 : (7 : ℝ) < a 0)]

private noncomputable def invRegionCost (j : Fin 4) (u h ξ : ℝ) : InvSB → ℝ :=
  fun sb ↦ u * max (ξ - sb.1 0) 0 + h * max (sb.1 0 - ξ) 0 + invModeFixedCost j

private noncomputable def invRegionStep (j : Fin 4) (ξ : ℝ) : InvSB → EuclideanSpace ℝ (Fin 3) :=
  if j.1 < 2 then fun sb ↦ WithLp.toLp 2 ![max (sb.1 0 - ξ) 0 + sb.1 1, sb.1 2 + sb.2 0, 0]
  else fun sb ↦ WithLp.toLp 2 ![max (sb.1 0 - ξ) 0 + sb.1 1, sb.1 2, sb.2 0]

private lemma invCost_eqOn_region (j : Fin 4) (u h ξ : ℝ) :
    EqOn (fun sb : InvSB ↦ invCost u h sb.1 sb.2 ξ) (invRegionCost j u h ξ)
      (invStateSet ×ˢ invRegion j) := fun _ hsb ↦ by
  simp only [invCost_apply, invRegionCost, invFixedCost_eq_on_region j hsb.2]

private lemma invStep_eqOn_region (j : Fin 4) (ξ : ℝ) :
    EqOn (fun sb : InvSB ↦ invStep sb.1 sb.2 ξ) (invRegionStep j ξ)
      (invStateSet ×ˢ invRegion j) := fun sb hsb ↦ by
  unfold invRegionStep; split_ifs with hj <;> simpa [hj] using invStep_eq_on_region j sb.1 hsb.2 ξ

private lemma measurable_euclCoord (d : ℕ) (i : Fin d) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private lemma measurableSet_invStateSet : MeasurableSet invStateSet :=
  ((measurable_euclCoord 3 1) measurableSet_Ici).inter
    ((measurable_euclCoord 3 2) measurableSet_Ici)

private lemma measurableSet_invRegion (j : Fin 4) : MeasurableSet (invRegion j) := by
  fin_cases j <;> simp only [invRegion]
  · exact (measurable_euclCoord 1 0) measurableSet_Icc
  all_goals exact (measurable_euclCoord 1 0) measurableSet_Ioc

private lemma continuous_invRegionCost (j : Fin 4) (u h ξ : ℝ) :
    Continuous (invRegionCost j u h ξ) := by
  have hs0 : Continuous (fun sb : InvSB ↦ sb.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst
  exact ((continuous_const.mul ((continuous_const.sub hs0).max continuous_const)).add
    (continuous_const.mul ((hs0.sub continuous_const).max continuous_const))).add continuous_const

private lemma continuous_invRegionStep (j : Fin 4) (ξ : ℝ) : Continuous (invRegionStep j ξ) := by
  have hs (i : Fin 3) : Continuous (fun sb : InvSB ↦ sb.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_fst
  have hb0 : Continuous (fun sb : InvSB ↦ sb.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
  have h0 : Continuous (fun sb : InvSB ↦ max (sb.1 0 - ξ) 0 + sb.1 1) :=
    ((hs 0 |>.sub continuous_const).max continuous_const).add (hs 1)
  unfold invRegionStep; split_ifs
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> [exact h0; exact (hs 2).add hb0; exact continuous_const]
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> [exact h0; exact hs 2; exact hb0]

private lemma differentiableAt_max_zero {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : ℝ ↦ max y 0) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy; exact max_eq_right hy.le)
  · exact differentiableAt_id.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy; exact max_eq_left hy.le)

private lemma ae_inv_hyperplane_ne (ξ : ℝ) : ∀ᵐ sb ∂(volume : Measure InvSB), sb.1 0 ≠ ξ := by
  have _ := isAddHaarMeasure_volume_pi (Fin 3)
  let H : AffineSubspace ℝ (Fin 3 → ℝ) :=
    AffineSubspace.mk' (fun _ ↦ ξ) (LinearMap.ker (LinearMap.proj (0 : Fin 3)))
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hm : Function.update (fun _ : Fin 3 ↦ ξ) 0 (ξ + 1) ∈ H := by rw [htop]; trivial
    simp [H, AffineSubspace.mem_mk', vsub_eq_sub] at hm
  have hzero_pi : volume {v : Fin 3 → ℝ | v 0 = ξ} = 0 := by
    have hset : {v : Fin 3 → ℝ | v 0 = ξ} = (H : Set (Fin 3 → ℝ)) := by
      ext v; simp [H, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]
    exact hset ▸ Measure.addHaar_affineSubspace volume H hH_ne
  have hm_pi : MeasurableSet {v : Fin 3 → ℝ | v 0 = ξ} :=
    ((continuous_apply (0 : Fin 3)).measurable : Measurable (fun v : Fin 3 → ℝ ↦ v 0))
      (measurableSet_singleton ξ)
  have hzero_eucl : volume {s : EuclideanSpace ℝ (Fin 3) | s 0 = ξ} = 0 := by
    rw [show {s : EuclideanSpace ℝ (Fin 3) | s 0 = ξ} =
      WithLp.ofLp ⁻¹' {v : Fin 3 → ℝ | v 0 = ξ} from rfl,
      (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage hm_pi.nullMeasurableSet, hzero_pi]
  have hzero_set : volume {sb : InvSB | sb.1 0 = ξ} = 0 := by
    rw [show {sb : InvSB | sb.1 0 = ξ} = {s : EuclideanSpace ℝ (Fin 3) | s 0 = ξ} ×ˢ univ from by
        ext ⟨s, b⟩; simp, Measure.volume_eq_prod, Measure.prod_prod, hzero_eucl, zero_mul]
  exact ae_iff.mpr (by simpa [not_ne_iff] using hzero_set)

private lemma differentiableAt_euclCoord (d : ℕ) (i : Fin d) (x₀ : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) x₀ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
  exact (show (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) = ⇑L from by
    ext x; simp [L, PiLp.coe_continuousLinearEquiv]) ▸ L.differentiableAt

private lemma differentiableAt_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) {f : E → Fin d → ℝ} {x₀ : E}
    (hf : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ f y i) x₀) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (f y)) x₀ := by
  let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
  exact (show (fun y ↦ WithLp.toLp 2 (f y)) = ⇑L ∘ f from by
    ext y i; simp [L, PiLp.coe_symm_continuousLinearEquiv]) ▸
    L.differentiableAt.comp x₀ (differentiableAt_pi.mpr hf)

private lemma differentiableAt_invRegionCost (j : Fin 4) (u h ξ : ℝ) {sb : InvSB}
    (hsb : sb.1 0 ≠ ξ) : DifferentiableAt ℝ (invRegionCost j u h ξ) sb := by
  have hs0 : DifferentiableAt ℝ (fun x : InvSB ↦ x.1 0) sb :=
    DifferentiableAt.comp sb (differentiableAt_euclCoord 3 0 sb.1) differentiableAt_fst
  have hd1 := DifferentiableAt.comp sb (differentiableAt_max_zero (sub_ne_zero.mpr hsb.symm))
    ((differentiableAt_const ξ).fun_sub hs0)
  have hd2 := DifferentiableAt.comp sb (differentiableAt_max_zero (sub_ne_zero.mpr hsb))
    (hs0.fun_sub (differentiableAt_const ξ))
  exact (((differentiableAt_const u).fun_mul hd1).fun_add
    ((differentiableAt_const h).fun_mul hd2)).fun_add (differentiableAt_const (invModeFixedCost j))

private lemma differentiableAt_invRegionStep (j : Fin 4) (ξ : ℝ) {sb : InvSB}
    (hsb : sb.1 0 ≠ ξ) : DifferentiableAt ℝ (invRegionStep j ξ) sb := by
  have hs (i : Fin 3) : DifferentiableAt ℝ (fun x : InvSB ↦ x.1 i) sb :=
    DifferentiableAt.comp sb (differentiableAt_euclCoord 3 i sb.1) differentiableAt_fst
  have hb0 : DifferentiableAt ℝ (fun x : InvSB ↦ x.2 0) sb :=
    DifferentiableAt.comp sb (differentiableAt_euclCoord 1 0 sb.2) differentiableAt_snd
  have hd0 := (DifferentiableAt.comp sb (differentiableAt_max_zero (sub_ne_zero.mpr hsb))
    ((hs 0).fun_sub (differentiableAt_const ξ))).fun_add (hs 1)
  unfold invRegionStep; split_ifs <;> refine differentiableAt_toLp 3 fun i ↦ ?_
  · fin_cases i <;> [exact hd0; exact (hs 2).fun_add hb0; exact differentiableAt_const 0]
  · fin_cases i <;> [exact hd0; exact hs 2; exact hb0]

/-- `invExogenousMDP` satisfies `HasJointRegionRegularity` on $\mathcal{S} \times \mathcal{B}^j$
for every region $j \in \mathrm{Fin}\,4$. -/
theorem hasJointRegionRegularity_invExogenousMDP (u h : ℝ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] :
    HasJointRegionRegularity (invExogenousMDP u h noiseLaw) invRegion where
  continuousOn_step j ξ :=
    (continuous_invRegionStep j ξ).continuousOn.congr (invStep_eqOn_region j ξ)
  continuousOn_cost j ξ :=
    (continuous_invRegionCost j u h ξ).continuousOn.congr (invCost_eqOn_region j u h ξ)
  ae_differentiableWithinAt_step j ξ := by
    filter_upwards [ae_restrict_mem (measurableSet_invStateSet.prod (measurableSet_invRegion j)),
      ae_restrict_of_ae (ae_inv_hyperplane_ne ξ)] with sb hmem hne
    exact (differentiableAt_invRegionStep j ξ hne).differentiableWithinAt.congr
      (invStep_eqOn_region j ξ) (invStep_eqOn_region j ξ hmem)
  ae_differentiableWithinAt_cost j ξ := by
    filter_upwards [ae_restrict_mem (measurableSet_invStateSet.prod (measurableSet_invRegion j)),
      ae_restrict_of_ae (ae_inv_hyperplane_ne ξ)] with sb hmem hne
    exact (differentiableAt_invRegionCost j u h ξ hne).differentiableWithinAt.congr
      (invCost_eqOn_region j u h ξ) (invCost_eqOn_region j u h ξ hmem)

/-- `invExogenousMDP` satisfies `IsPSMDP` (`\label{example:inv-control}`). -/
theorem isPSMDP_invExogenousMDP (u h : ℝ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] :
    IsPSMDP (invExogenousMDP u h noiseLaw) invActionSet invRegion where
  actionSet_eq _ _ := rfl
  step_mem_stateSet {s} hs {a} ha ξ := by
    simp only [invExogenousMDP_stateSet, mem_invStateSet, mem_invActionSet, Set.mem_Icc] at hs ha ⊢
    by_cases h7 : a 0 ≤ 7 <;> simp only [invExogenousMDP_step, invStep_apply, PiLp.toLp_apply,
      h7, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_two]
    exacts [⟨add_nonneg hs.2 ha.1, le_rfl⟩, ⟨hs.2, ha.1⟩]
  measurable_cost := by
    have hs0 : Measurable (fun x : InvSAΞ ↦ x.1.1 0) :=
      (measurable_euclCoord 3 0).comp (measurable_fst.comp measurable_fst)
    have ha0 : Measurable (fun x : InvSAΞ ↦ x.1.2 0) :=
      (measurable_euclCoord 1 0).comp (measurable_snd.comp measurable_fst)
    have hfix : Measurable invFixedCost := Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    exact ((measurable_const.mul ((measurable_snd.sub hs0).max measurable_const)).add
      (measurable_const.mul ((hs0.sub measurable_snd).max measurable_const))).add (hfix.comp ha0)
  measurable_step := by
    have hs (i : Fin 3) : Measurable (fun x : InvSAΞ ↦ x.1.1 i) :=
      (measurable_euclCoord 3 i).comp (measurable_fst.comp measurable_fst)
    have ha0 : Measurable (fun x : InvSAΞ ↦ x.1.2 0) :=
      (measurable_euclCoord 1 0).comp (measurable_snd.comp measurable_fst)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp (Measurable.of_eval ?_)
    intro i; fin_cases i
    · exact ((hs 0 |>.sub measurable_snd).max measurable_const).add (hs 1)
    · exact Measurable.ite (ha0 measurableSet_Iic) ((hs 2).add ha0) (hs 2)
    · exact Measurable.ite (ha0 measurableSet_Iic) measurable_const ha0
  iUnion_eq := invRegion_iUnion
  pairwiseDisjoint := invRegion_pairwiseDisjoint
  isConnected_region := invRegion_isConnected
  continuousOn_cost_action j s hs ξ :=
    ((hasJointRegionRegularity_invExogenousMDP u h noiseLaw).continuousOn_cost j ξ).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ha ↦ ⟨hs, ha⟩)
  continuousOn_step_action j s hs ξ :=
    ((hasJointRegionRegularity_invExogenousMDP u h noiseLaw).continuousOn_step j ξ).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ha ↦ ⟨hs, ha⟩)
  ae_differentiableWithinAt_cost_action j s _ ξ := by
    filter_upwards [ae_restrict_mem (measurableSet_invRegion j)] with a ha
    have hEq : EqOn (fun a' ↦ invCost u h s a' ξ) (fun _ ↦ u * max (ξ - s 0) 0 +
        h * max (s 0 - ξ) 0 + invModeFixedCost j) (invRegion j) := fun _ ha' ↦ by
      simp only [invCost_apply, invFixedCost_eq_on_region j ha']
    exact (differentiableWithinAt_const _).congr hEq (hEq ha)
  ae_differentiableWithinAt_step_action j s _ ξ := by
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
      if j.1 < 2 then fun a ↦ WithLp.toLp 2 ![max (s 0 - ξ) 0 + s 1, s 2 + a 0, 0]
      else fun a ↦ WithLp.toLp 2 ![max (s 0 - ξ) 0 + s 1, s 2, a 0]
    have hg : ∀ a, DifferentiableAt ℝ g a := fun a ↦ by
      unfold g; split_ifs <;> refine differentiableAt_toLp 3 fun i ↦ ?_
      · fin_cases i <;> [exact differentiableAt_const _;
          exact (differentiableAt_const _).fun_add (differentiableAt_euclCoord 1 0 a);
          exact differentiableAt_const _]
      · fin_cases i <;> [exact differentiableAt_const _; exact differentiableAt_const _;
          exact differentiableAt_euclCoord 1 0 a]
    filter_upwards [ae_restrict_mem (measurableSet_invRegion j)] with a ha
    have hEq : EqOn (fun a' ↦ invStep s a' ξ) g (invRegion j) := fun _ ha' ↦ by
      unfold g; split_ifs with hj <;> simpa [hj] using invStep_eq_on_region j s ha' ξ
    exact (hg a).differentiableWithinAt.congr hEq (hEq ha)

/-- Mode-wise cost agreement of `HybridMDP.ofPSMDP (isPSMDP_invExogenousMDP u h noiseLaw)` with
$u(\xi - I)^+ + h(I - \xi)^+ + K_j$ (`example:inv-control`). -/
theorem ofPSMDP_inv_cost_eq (u h : ℝ) (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    (j : Fin 4) (s : EuclideanSpace ℝ (Fin 3)) {b : EuclideanSpace ℝ (Fin 1)}
    (hb : b ∈ invRegion j) (ξ : ℝ) :
    (HybridMDP.ofPSMDP (isPSMDP_invExogenousMDP u h noiseLaw) noiseLaw).cost s (j, b) ξ =
      u * max (ξ - s 0) 0 + h * max (s 0 - ξ) 0 + invModeFixedCost j := by
  simp only [HybridMDP.ofPSMDP_cost, invExogenousMDP_cost, invCost_apply,
    invFixedCost_eq_on_region j hb]

/-- Mode-wise transition agreement for modes $j \in \{0, 1\}$ ($a \in [0, 7]$, lead time 2) of
`HybridMDP.ofPSMDP (isPSMDP_invExogenousMDP u h noiseLaw)`. -/
theorem ofPSMDP_inv_step_eq_le7 (u h : ℝ) (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    {j : Fin 4} (hj : j.1 < 2) (s : EuclideanSpace ℝ (Fin 3)) {b : EuclideanSpace ℝ (Fin 1)}
    (hb : b ∈ invRegion j) (ξ : ℝ) :
    (HybridMDP.ofPSMDP (isPSMDP_invExogenousMDP u h noiseLaw) noiseLaw).step s (j, b) ξ =
      WithLp.toLp 2 ![max (s 0 - ξ) 0 + s 1, s 2 + b 0, 0] := by
  simp only [HybridMDP.ofPSMDP_step, invExogenousMDP_step, invStep_eq_on_region j s hb ξ, hj,
    ↓reduceIte]

/-- Mode-wise transition agreement for modes $j \in \{2, 3\}$ ($a \in (7, 20]$, lead time 3) of
`HybridMDP.ofPSMDP (isPSMDP_invExogenousMDP u h noiseLaw)`. -/
theorem ofPSMDP_inv_step_eq_gt7 (u h : ℝ) (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    {j : Fin 4} (hj : 2 ≤ j.1) (s : EuclideanSpace ℝ (Fin 3)) {b : EuclideanSpace ℝ (Fin 1)}
    (hb : b ∈ invRegion j) (ξ : ℝ) :
    (HybridMDP.ofPSMDP (isPSMDP_invExogenousMDP u h noiseLaw) noiseLaw).step s (j, b) ξ =
      WithLp.toLp 2 ![max (s 0 - ξ) 0 + s 1, s 2, b 0] := by
  have hj' : ¬ j.1 < 2 := not_lt.mpr hj
  simp only [HybridMDP.ofPSMDP_step, invExogenousMDP_step, invStep_eq_on_region j s hb ξ, hj',
    ↓reduceIte]

end Papers.arxiv_2605_14297

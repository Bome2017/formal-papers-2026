module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo,
   "Bayesian learning for the stochastic shortest path problem", arXiv:2606.04845 (v1),
   https://arxiv.org/abs/2606.04845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Markov Decision Processes, Bellman Operators, and Policy Equivalence Classes

Core Markov decision process carrier `(S, A, p^S, p^R, ρ)` with state-dependent admissible actions,
stationary and deterministic policies, Markov chain trajectory laws via
`TauCeti.Probability.markovChainLaw`, discounted and undiscounted Bellman operators, finite-horizon
returns, and trajectory equivalence classes `\mathcal{E}^μ` for `arXiv:2606.04845v1`.

## Main declarations

- `Papers.«arxiv-2606.04845».finsetMax`, `Papers.«arxiv-2606.04845».finsetArgmax`: finite nonempty
  maximization and argmax sets.
- `Papers.«arxiv-2606.04845».FiniteMDP`: finite MDP `(S, A, p^S, p^R, ρ)` with state-dependent
  admissible actions `admissible : S → Finset A`.
- `Papers.«arxiv-2606.04845».detPolicy`: embedding deterministic policies `μ : S → A` as
  `S → PMF A`.
- `Papers.«arxiv-2606.04845».FiniteMDP.stateKernel`,
  `Papers.«arxiv-2606.04845».FiniteMDP.pathLaw`,
  `Papers.«arxiv-2606.04845».FiniteMDP.finitePathProb`: induced Markov kernel and path law.
- `Papers.«arxiv-2606.04845».FiniteMDP.bellmanQVal`,
  `Papers.«arxiv-2606.04845».FiniteMDP.policyBellmanVOp`,
  `Papers.«arxiv-2606.04845».FiniteMDP.detPolicyBellmanVOp`,
  `Papers.«arxiv-2606.04845».FiniteMDP.bellmanVOp`,
  `Papers.«arxiv-2606.04845».FiniteMDP.bellmanQOp`: policy and optimal Bellman operators.
- `Papers.«arxiv-2606.04845».FiniteMDP.finiteHorizonReturn`,
  `Papers.«arxiv-2606.04845».FiniteMDP.iterate_policyBellmanVOp_eq`: finite-horizon expected
  return and Bellman operator iteration identity.
- `Papers.«arxiv-2606.04845».FiniteMDP.discountedQValue`,
  `Papers.«arxiv-2606.04845».FiniteMDP.discountedVValue`: discounted action-value and value
  functions.
- `Papers.«arxiv-2606.04845».FiniteMDP.policyTrajEquivClass`: trajectory equivalence classes
  `\mathcal{E}^μ`.

## Source correspondence

- `sections/prelim.tex:8-30`: `FiniteMDP`, `IsAdmissiblePolicy`, `IsAdmissibleDetPolicy`,
  `stateKernel`, `pathLaw`, `finitePathProb`, `sum_finitePathProb_eq_pathLaw`, `discountedQValue`,
  `discountedVValue`, `bellmanQOp`, `bellmanVOp`.
- `sections/appendix.tex:583-584`: `policyTrajEquivClass`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_04845

section AuxiliaryOrder

/-- Maximum of `f` over a nonempty finite set `s : Finset α`, guarded by nonemptiness. -/
def finsetMax {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) : ℝ :=
  s.sup' hs f

lemma finsetMax_def {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    finsetMax s hs f = s.sup' hs f := rfl

@[simp]
lemma le_finsetMax_iff {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ} {a : α}
    (ha : a ∈ s) : f a ≤ finsetMax s hs f :=
  Finset.le_sup' f ha

lemma finsetMax_le_iff {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ} {c : ℝ} :
    finsetMax s hs f ≤ c ↔ ∀ a ∈ s, f a ≤ c :=
  ⟨fun h _ ha ↦ (le_finsetMax_iff hs ha).trans h, fun h ↦ Finset.sup'_le hs f h⟩

lemma exists_mem_eq_finsetMax {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    ∃ a ∈ s, f a = finsetMax s hs f := by
  simpa [finsetMax_def, eq_comm] using Finset.exists_mem_eq_sup' hs f

/-- The set of maximizers (`argmax`) of `f` over `s`. -/
def finsetArgmax {α : Type*} (s : Finset α) (f : α → ℝ) : Set α :=
  {a | a ∈ s ∧ ∀ b ∈ s, f b ≤ f a}

lemma finsetArgmax_def {α : Type*} (s : Finset α) (f : α → ℝ) :
    finsetArgmax s f = {a | a ∈ s ∧ ∀ b ∈ s, f b ≤ f a} := rfl

@[simp, grind =]
lemma mem_finsetArgmax_iff {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} :
    a ∈ finsetArgmax s f ↔ a ∈ s ∧ ∀ b ∈ s, f b ≤ f a := Iff.rfl

lemma mem_finsetArgmax_iff_eq_finsetMax {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ} {a : α} :
    a ∈ finsetArgmax s f ↔ a ∈ s ∧ f a = finsetMax s hs f := by
  refine ⟨fun ⟨ha, hmax⟩ ↦ ⟨ha, le_antisymm (le_finsetMax_iff hs ha)
    ((finsetMax_le_iff hs).2 hmax)⟩, fun ⟨ha, heq⟩ ↦ ⟨ha, fun b hb ↦ ?_⟩⟩
  rw [heq]; exact le_finsetMax_iff hs hb

lemma finsetArgmax_nonempty {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    (finsetArgmax s f).Nonempty := by
  obtain ⟨a, ha, hfa⟩ := exists_mem_eq_finsetMax s hs f
  exact ⟨a, (mem_finsetArgmax_iff_eq_finsetMax hs).2 ⟨ha, hfa⟩⟩

end AuxiliaryOrder

/-- Finite discrete-time Markov decision process `M = (S, A, p^S, p^R, ρ)` with state-dependent
nonempty admissible action sets `admissible s ⊆ A`. -/
@[ext]
structure FiniteMDP (S : Type*) (A : Type*) [Fintype S] [Fintype A] where
  /-- Admissible actions available at each state `s`. -/
  admissible : S → Finset A
  /-- Every state has at least one admissible action. -/
  nonempty_admissible : ∀ s, (admissible s).Nonempty
  /-- Transition distribution `p^S(· | s, a) ∈ 𝒫(S)`. -/
  trans : S → A → PMF S
  /-- Reward distribution `p^R(· | s, a) ∈ 𝒫(ℝ)`. -/
  reward : S → A → Measure ℝ
  /-- Each reward distribution is a probability measure. -/
  reward_isProb : ∀ s a, IsProbabilityMeasure (reward s a)
  /-- Each reward distribution has finite first moment. -/
  reward_integrable : ∀ s a, Integrable id (reward s a)
  /-- Initial state distribution `ρ ∈ 𝒫(S)`. -/
  init : PMF S

attribute [instance] FiniteMDP.reward_isProb

/-- Embed a deterministic decision rule `μ : S → A` as a degenerate randomized rule `PMF.pure`. -/
def detPolicy {S : Type*} {A : Type*} (μ : S → A) : S → PMF A :=
  fun s ↦ PMF.pure (μ s)

lemma detPolicy_def {S : Type*} {A : Type*} (μ : S → A) :
    detPolicy μ = fun s ↦ PMF.pure (μ s) := rfl

@[simp, grind =]
lemma detPolicy_apply {S : Type*} {A : Type*} (μ : S → A) (s : S) :
    detPolicy μ s = PMF.pure (μ s) := rfl

namespace FiniteMDP

section BasicDefs

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Admissible state-action pairs `S ⊗ A := ⋃ s, {s} × A_s`. -/
abbrev AdmissiblePair : Type _ := {p : S × A // p.2 ∈ M.admissible p.1}

/-- Expected immediate reward `\bar{r}(s, a) := E[R_t | S_t = s, A_t = a]`. -/
def meanReward (s : S) (a : A) : ℝ :=
  ∫ r, r ∂M.reward s a

lemma meanReward_def (s : S) (a : A) : M.meanReward s a = ∫ r, r ∂M.reward s a := rfl

/-- Stationary Markovian decision rules `Π = {π : S → 𝒫(A) | supp(π(· | s)) ⊆ A_s ∀ s}`. -/
def IsAdmissiblePolicy (π : S → PMF A) : Prop :=
  ∀ s, (π s).support ⊆ (M.admissible s : Set A)

lemma isAdmissiblePolicy_def (π : S → PMF A) :
    M.IsAdmissiblePolicy π = ∀ s, (π s).support ⊆ (M.admissible s : Set A) := rfl

@[simp, grind =]
lemma isAdmissiblePolicy_iff (π : S → PMF A) :
    M.IsAdmissiblePolicy π ↔ ∀ s a, π s a ≠ 0 → a ∈ M.admissible s := by
  simp [IsAdmissiblePolicy, Set.subset_def, PMF.mem_support_iff]

/-- Deterministic stationary policies `μ : S → A` taking values in `admissible s`. -/
def IsAdmissibleDetPolicy (μ : S → A) : Prop :=
  ∀ s, μ s ∈ M.admissible s

lemma isAdmissibleDetPolicy_def (μ : S → A) :
    M.IsAdmissibleDetPolicy μ = ∀ s, μ s ∈ M.admissible s := rfl

@[simp, grind =]
lemma isAdmissibleDetPolicy_iff (μ : S → A) :
    M.IsAdmissibleDetPolicy μ ↔ ∀ s, μ s ∈ M.admissible s := Iff.rfl

lemma isAdmissiblePolicy_detPolicy_iff (μ : S → A) :
    M.IsAdmissiblePolicy (detPolicy μ) ↔ M.IsAdmissibleDetPolicy μ := by
  classical
  simp [isAdmissiblePolicy_iff, isAdmissibleDetPolicy_iff, detPolicy, PMF.pure_apply]

/-- Single-step state transition PMF induced by a stationary policy `π`. -/
def statePMF (π : S → PMF A) (s : S) : PMF S :=
  (π s).bind (fun a ↦ M.trans s a)

lemma statePMF_def (π : S → PMF A) (s : S) :
    M.statePMF π s = (π s).bind (fun a ↦ M.trans s a) := rfl

@[simp, grind =]
lemma statePMF_apply (π : S → PMF A) (s s' : S) :
    M.statePMF π s s' = ∑ a : A, π s a * M.trans s a s' := by
  simp [statePMF, PMF.bind_apply, tsum_fintype]

lemma statePMF_toReal (π : S → PMF A) (s s' : S) :
    (M.statePMF π s s').toReal = ∑ a : A, (π s a).toReal * (M.trans s a s').toReal := by
  rw [statePMF_apply, ENNReal.toReal_sum
    (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

@[simp]
lemma statePMF_detPolicy (μ : S → A) (s : S) :
    M.statePMF (detPolicy μ) s = M.trans s (μ s) := by
  simp [statePMF]

section MarkovChainLaw

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Markov transition kernel `S → Kernel S S` induced by stationary policy `π`. -/
def stateKernel (π : S → PMF A) : Kernel S S :=
  Kernel.ofPMF (M.statePMF π)

instance instIsMarkovKernelStateKernel (π : S → PMF A) : IsMarkovKernel (M.stateKernel π) := by
  rw [stateKernel]; infer_instance

lemma stateKernel_apply_singleton (π : S → PMF A) (s s' : S) :
    M.stateKernel π s {s'} = M.statePMF π s s' :=
  Kernel.ofPMF_apply_singleton (M.statePMF π) s s'

lemma stateKernel_detPolicy_apply_singleton (μ : S → A) (s s' : S) :
    M.stateKernel (detPolicy μ) s {s'} = M.trans s (μ s) s' := by
  simp [stateKernel_apply_singleton]

/-- Path law of the state trajectory `(S_t)_{t ≥ 0}` under stationary policy `π` and initial
distribution `M.init`, realized via `TauCeti.Probability.markovChainLaw`. -/
def pathLaw (π : S → PMF A) : Measure (ℕ → S) :=
  markovChainLaw M.init.toMeasure (M.stateKernel π)

instance instIsProbabilityMeasurePathLaw (π : S → PMF A) : IsProbabilityMeasure (M.pathLaw π) := by
  rw [pathLaw]; infer_instance

/-- Path law started deterministically at `s₀ : S`. -/
def pathLawFrom (π : S → PMF A) (s₀ : S) : Measure (ℕ → S) :=
  markovChainLaw (Measure.dirac s₀) (M.stateKernel π)

instance instIsProbabilityMeasurePathLawFrom (π : S → PMF A) (s₀ : S) :
    IsProbabilityMeasure (M.pathLawFrom π s₀) := by
  rw [pathLawFrom]; infer_instance

/-- Policy trajectory equivalence class `\mathcal{E}^μ` (`appendix.tex:583`), consisting of
admissible deterministic stationary policies inducing the same trajectory distribution `p^μ`. -/
def policyTrajEquivClass (μ : S → A) : Set (S → A) :=
  {μ' | M.IsAdmissibleDetPolicy μ' ∧ M.pathLaw (detPolicy μ') = M.pathLaw (detPolicy μ)}

lemma policyTrajEquivClass_def (μ : S → A) :
    M.policyTrajEquivClass μ =
      {μ' | M.IsAdmissibleDetPolicy μ' ∧ M.pathLaw (detPolicy μ') = M.pathLaw (detPolicy μ)} := rfl

lemma mem_policyTrajEquivClass_self {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ) :
    μ ∈ M.policyTrajEquivClass μ :=
  ⟨hμ, rfl⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Finite-horizon state-action trajectory weight
`p^π(s_{0:τ}, a_{0:τ-1}) = ρ(s_0) ∏_{t=0}^{τ-1} π(a_t | s_t) p^S(s_{t+1} | s_t, a_t)`. -/
def finitePathProb (π : S → PMF A) (τ : ℕ) (s : Fin (τ + 1) → S) (a : Fin τ → A) : ℝ≥0∞ :=
  M.init (s 0) * ∏ t : Fin τ, π (s t.castSucc) (a t) * M.trans (s t.castSucc) (a t) (s t.succ)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
lemma finitePathProb_def (π : S → PMF A) (τ : ℕ) (s : Fin (τ + 1) → S) (a : Fin τ → A) :
    M.finitePathProb π τ s a =
      M.init (s 0) *
        ∏ t : Fin τ, π (s t.castSucc) (a t) * M.trans (s t.castSucc) (a t) (s t.succ) := rfl

/-- Summing `finitePathProb` over action sequences recovers the Markov chain prefix probability. -/
theorem sum_finitePathProb_eq_pathLaw (π : S → PMF A) (τ : ℕ) (s : Fin (τ + 1) → S) :
    (∑ a : Fin τ → A, M.finitePathProb π τ s a) =
      M.pathLaw π {ω : ℕ → S | ∀ i : Fin (τ + 1), ω i = s i} := by
  classical
  have hprod :
      (∑ a : Fin τ → A,
        ∏ t : Fin τ, π (s t.castSucc) (a t) * M.trans (s t.castSucc) (a t) (s t.succ)) =
      ∏ t : Fin τ, M.statePMF π (s t.castSucc) (s t.succ) := by
    simp only [statePMF_apply]
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (t : Fin τ) (a : A) ↦
        π (s t.castSucc) a * M.trans (s t.castSucc) a (s t.succ))).symm
  simp only [finitePathProb_def, ← Finset.mul_sum, hprod]
  have hlaw := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
    M.init.toMeasure (M.stateKernel π) τ s
  have hset : (fun (w : ℕ → S) (i : Fin (τ + 1)) ↦ w i) ⁻¹' {s} =
      {ω : ℕ → S | ∀ i : Fin (τ + 1), ω i = s i} := by
    ext ω; simp [funext_iff]
  rw [Measure.map_apply (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
    (measurableSet_singleton s), hset] at hlaw
  rw [pathLaw, hlaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  exact (M.stateKernel_apply_singleton π (s t.castSucc) (s t.succ)).symm

end MarkovChainLaw

section BellmanAndValues

/-- State-action Bellman evaluation `r̄(s, a) + γ ∑_{s'} p^S(s' | s, a) V(s')`. -/
def bellmanQVal (γ : ℝ) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  M.meanReward s a + γ * ∑ s' : S, (M.trans s a s').toReal * V s'

lemma bellmanQVal_def (γ : ℝ) (V : S → ℝ) (s : S) (a : A) :
    M.bellmanQVal γ V s a = M.meanReward s a + γ * ∑ s' : S, (M.trans s a s').toReal * V s' := rfl

lemma bellmanQVal_mono {γ : ℝ} (hγ : 0 ≤ γ) {V W : S → ℝ} (hVW : V ≤ W) (s : S) (a : A) :
    M.bellmanQVal γ V s a ≤ M.bellmanQVal γ W s a := by
  rw [bellmanQVal_def, bellmanQVal_def]
  gcongr with s'
  exact hVW s'

/-- Policy Bellman operator `T_π V(s) = ∑_{a ∈ A} π(a | s) bellmanQVal γ V s a`. -/
def policyBellmanVOp (γ : ℝ) (π : S → PMF A) (V : S → ℝ) : S → ℝ :=
  fun s ↦ ∑ a : A, (π s a).toReal * M.bellmanQVal γ V s a

lemma policyBellmanVOp_def (γ : ℝ) (π : S → PMF A) (V : S → ℝ) :
    M.policyBellmanVOp γ π V = fun s ↦ ∑ a : A, (π s a).toReal * M.bellmanQVal γ V s a := rfl

@[simp, grind =]
lemma policyBellmanVOp_apply (γ : ℝ) (π : S → PMF A) (V : S → ℝ) (s : S) :
    M.policyBellmanVOp γ π V s = ∑ a : A, (π s a).toReal * M.bellmanQVal γ V s a := rfl

/-- Deterministic policy Bellman operator `T_μ V(s) = bellmanQVal γ V s (μ s)`. -/
def detPolicyBellmanVOp (γ : ℝ) (μ : S → A) (V : S → ℝ) : S → ℝ :=
  fun s ↦ M.bellmanQVal γ V s (μ s)

lemma detPolicyBellmanVOp_def (γ : ℝ) (μ : S → A) (V : S → ℝ) :
    M.detPolicyBellmanVOp γ μ V = fun s ↦ M.bellmanQVal γ V s (μ s) := rfl

@[simp, grind =]
lemma detPolicyBellmanVOp_apply (γ : ℝ) (μ : S → A) (V : S → ℝ) (s : S) :
    M.detPolicyBellmanVOp γ μ V s = M.bellmanQVal γ V s (μ s) := rfl

@[simp]
lemma policyBellmanVOp_detPolicy (γ : ℝ) (μ : S → A) (V : S → ℝ) :
    M.policyBellmanVOp γ (detPolicy μ) V = M.detPolicyBellmanVOp γ μ V := by
  classical
  ext s
  simp [policyBellmanVOp, detPolicyBellmanVOp, PMF.pure_apply, apply_ite ENNReal.toReal]

lemma policyBellmanVOp_mono {γ : ℝ} (hγ : 0 ≤ γ) (π : S → PMF A) :
    Monotone (M.policyBellmanVOp γ π) := fun _ _ hVW s ↦
  Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (M.bellmanQVal_mono hγ hVW s a) ENNReal.toReal_nonneg

lemma detPolicyBellmanVOp_mono {γ : ℝ} (hγ : 0 ≤ γ) (μ : S → A) :
    Monotone (M.detPolicyBellmanVOp γ μ) := fun _ _ hVW s ↦
  M.bellmanQVal_mono hγ hVW s (μ s)

/-- Optimal value Bellman operator `\mathcal{B}_v^*(V)(s) := max_{a ∈ A_s} (r̄(s,a) +
γ ∑_{s'} p^S(s'|s,a) V(s'))`. -/
def bellmanVOp (γ : ℝ) (V : S → ℝ) : S → ℝ :=
  fun s ↦ finsetMax (M.admissible s) (M.nonempty_admissible s) (M.bellmanQVal γ V s)

lemma bellmanVOp_def (γ : ℝ) (V : S → ℝ) :
    M.bellmanVOp γ V =
      fun s ↦ finsetMax (M.admissible s) (M.nonempty_admissible s) (M.bellmanQVal γ V s) := rfl

@[simp, grind =]
lemma bellmanVOp_apply (γ : ℝ) (V : S → ℝ) (s : S) :
    M.bellmanVOp γ V s =
      finsetMax (M.admissible s) (M.nonempty_admissible s) (M.bellmanQVal γ V s) := rfl

lemma bellmanQVal_le_bellmanVOp (γ : ℝ) (V : S → ℝ) {s : S} {a : A}
    (ha : a ∈ M.admissible s) :
    M.bellmanQVal γ V s a ≤ M.bellmanVOp γ V s :=
  le_finsetMax_iff (M.nonempty_admissible s) ha

lemma bellmanVOp_mono {γ : ℝ} (hγ : 0 ≤ γ) : Monotone (M.bellmanVOp γ) := by
  intro V W hVW s
  refine (finsetMax_le_iff (M.nonempty_admissible s)).2 fun a ha ↦ ?_
  exact (M.bellmanQVal_mono hγ hVW s a).trans (M.bellmanQVal_le_bellmanVOp γ W ha)

lemma policyBellmanVOp_le_bellmanVOp (γ : ℝ) {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    (V : S → ℝ) : M.policyBellmanVOp γ π V ≤ M.bellmanVOp γ V := by
  intro s
  calc ∑ a : A, (π s a).toReal * M.bellmanQVal γ V s a
      ≤ ∑ a : A, (π s a).toReal * M.bellmanVOp γ V s := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        by_cases ha : π s a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left
            (M.bellmanQVal_le_bellmanVOp γ V ((M.isAdmissiblePolicy_iff π).1 hπ s a ha))
            ENNReal.toReal_nonneg
    _ = M.bellmanVOp γ V s := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

lemma detPolicyBellmanVOp_le_bellmanVOp (γ : ℝ) {μ : S → A} (hμ : M.IsAdmissibleDetPolicy μ)
    (V : S → ℝ) : M.detPolicyBellmanVOp γ μ V ≤ M.bellmanVOp γ V :=
  fun s ↦ M.bellmanQVal_le_bellmanVOp γ V (hμ s)

/-- Optimal action-value Bellman operator `\mathcal{B}_q^*(Q)(s, a) :=
r̄(s, a) + γ ∑_{s'} p^S(s' | s, a) max_{a' ∈ A_{s'}} Q(s', a')` (`eqn:bellmanoptim`). -/
def bellmanQOp (γ : ℝ) (Q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  M.meanReward s a +
    γ * ∑ s' : S, (M.trans s a s').toReal * finsetMax (M.admissible s')
      (M.nonempty_admissible s') (Q s')

lemma bellmanQOp_def (γ : ℝ) (Q : S → A → ℝ) (s : S) (a : A) :
    M.bellmanQOp γ Q s a = M.meanReward s a +
      γ * ∑ s' : S, (M.trans s a s').toReal * finsetMax (M.admissible s')
        (M.nonempty_admissible s') (Q s') := rfl

/-- Finite-horizon expected cumulative return under stationary policy `π` with discount `γ`,
starting at `s`, using `stateKernel` powers from `TauCeti`. -/
def finiteHorizonReturn [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (T : ℕ) (s : S) : ℝ :=
  ∑ t ∈ Finset.range T, γ ^ t *
    ∑ s' : S, ((M.stateKernel π ^ t) s {s'}).toReal * ∑ a : A, (π s' a).toReal * M.meanReward s' a

lemma finiteHorizonReturn_def [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (T : ℕ) (s : S) :
    M.finiteHorizonReturn γ π T s = ∑ t ∈ Finset.range T, γ ^ t *
      ∑ s' : S, ((M.stateKernel π ^ t) s {s'}).toReal *
        ∑ a : A, (π s' a).toReal * M.meanReward s' a := rfl

lemma finiteHorizonReturn_zero [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (s : S) :
    M.finiteHorizonReturn γ π 0 s = 0 := by
  simp [finiteHorizonReturn]

lemma sum_stateKernel_pow_zero [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : S → PMF A) (s : S) (f : S → ℝ) :
    ∑ s' : S, ((M.stateKernel π ^ 0) s {s'}).toReal * f s' = f s := by
  rw [pow_zero, Kernel.one_def]
  refine (Finset.sum_eq_single s (fun s' _ hs' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ s) h)).trans
    ?_
  · rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton s'),
      Set.indicator_of_notMem (by simpa [eq_comm] using hs')]
    simp
  · rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton s),
      Set.indicator_of_mem (Set.mem_singleton s)]
    simp

lemma stateKernel_pow_succ_apply [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : S → PMF A) (t : ℕ) (s s'' : S) :
    ((M.stateKernel π ^ (t + 1)) s {s''}).toReal =
      ∑ s' : S, (M.statePMF π s s').toReal * ((M.stateKernel π ^ t) s' {s''}).toReal := by
  rw [add_comm t 1, Kernel.pow_add_apply_singleton, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [pow_one, M.stateKernel_apply_singleton, ENNReal.toReal_mul]

private lemma sum_statePMF_mul_stateKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (t : ℕ) (s : S) (f : S → ℝ) :
    ∑ s' : S, γ * ((M.statePMF π s s').toReal *
      (γ ^ t * ∑ s'' : S, ((M.stateKernel π ^ t) s' {s''}).toReal * f s'')) =
      γ ^ (t + 1) * ∑ s'' : S, ((M.stateKernel π ^ (t + 1)) s {s''}).toReal * f s'' := by
  trans ∑ s' : S, ∑ s'' : S,
      γ ^ (t + 1) * ((M.statePMF π s s').toReal * ((M.stateKernel π ^ t) s' {s''}).toReal * f s'')
  · refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s'' _ ↦ ?_
    rw [pow_succ']; ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s'' _ ↦ ?_
    rw [stateKernel_pow_succ_apply, Finset.sum_mul, Finset.mul_sum]

private lemma sum_policy_mul_trans_mul
    (π : S → PMF A) (s : S) (f : S → ℝ) :
    ∑ a : A, (π s a).toReal * ∑ s' : S, (M.trans s a s').toReal * f s' =
      ∑ s' : S, (M.statePMF π s s').toReal * f s' := by
  trans ∑ a : A, ∑ s' : S, (π s a).toReal * (M.trans s a s').toReal * f s'
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [statePMF_toReal, Finset.sum_mul]

lemma finiteHorizonReturn_succ [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (T : ℕ) (s : S) :
    M.finiteHorizonReturn γ π (T + 1) s =
      (∑ a : A, (π s a).toReal * M.meanReward s a) +
        γ * ∑ s' : S, (M.statePMF π s s').toReal * M.finiteHorizonReturn γ π T s' := by
  rw [finiteHorizonReturn_def, Finset.sum_range_succ']
  have hbase : γ ^ 0 * ∑ s' : S, ((M.stateKernel π ^ 0) s {s'}).toReal *
      ∑ a : A, (π s' a).toReal * M.meanReward s' a =
      ∑ a : A, (π s a).toReal * M.meanReward s a := by
    rw [pow_zero, one_mul, sum_stateKernel_pow_zero]
  rw [hbase, add_comm]
  congr 1
  symm
  calc γ * ∑ s' : S, (M.statePMF π s s').toReal * M.finiteHorizonReturn γ π T s'
      = ∑ s' : S, ∑ t ∈ Finset.range T, γ * ((M.statePMF π s s').toReal *
          (γ ^ t * ∑ s'' : S, ((M.stateKernel π ^ t) s' {s''}).toReal *
            ∑ a : A, (π s'' a).toReal * M.meanReward s'' a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [finiteHorizonReturn_def, Finset.mul_sum, Finset.mul_sum]
    _ = ∑ t ∈ Finset.range T, ∑ s' : S, γ * ((M.statePMF π s s').toReal *
          (γ ^ t * ∑ s'' : S, ((M.stateKernel π ^ t) s' {s''}).toReal *
            ∑ a : A, (π s'' a).toReal * M.meanReward s'' a)) := Finset.sum_comm
    _ = ∑ t ∈ Finset.range T, γ ^ (t + 1) * ∑ s'' : S,
          ((M.stateKernel π ^ (t + 1)) s {s''}).toReal *
            ∑ a : A, (π s'' a).toReal * M.meanReward s'' a := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        exact M.sum_statePMF_mul_stateKernel γ π t s
          (fun s'' ↦ ∑ a : A, (π s'' a).toReal * M.meanReward s'' a)

/-- Exact formula for iterating `policyBellmanVOp γ π` `T` times on `V`. -/
theorem iterate_policyBellmanVOp_eq [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (V : S → ℝ) (T : ℕ) (s : S) :
    (M.policyBellmanVOp γ π)^[T] V s = M.finiteHorizonReturn γ π T s +
      γ ^ T * ∑ s' : S, ((M.stateKernel π ^ T) s {s'}).toReal * V s' := by
  induction T generalizing s with
  | zero =>
    rw [Function.iterate_zero_apply, finiteHorizonReturn_zero, zero_add, pow_zero, one_mul,
      sum_stateKernel_pow_zero]
  | succ T ih =>
    rw [Function.iterate_succ_apply', M.finiteHorizonReturn_succ γ π T s, policyBellmanVOp_apply]
    have hsplit : ∀ a : A, M.bellmanQVal γ ((M.policyBellmanVOp γ π)^[T] V) s a =
        M.meanReward s a + γ * ∑ s' : S, (M.trans s a s').toReal *
          (M.finiteHorizonReturn γ π T s' +
            γ ^ T * ∑ s'' : S, ((M.stateKernel π ^ T) s' {s''}).toReal * V s'') := by
      intro a
      rw [bellmanQVal_def]
      congr 2
      refine Finset.sum_congr rfl fun s' _ ↦ by rw [ih s']
    have hstep1 : ∑ a : A, (π s a).toReal * M.bellmanQVal γ ((M.policyBellmanVOp γ π)^[T] V) s a =
        (∑ a : A, (π s a).toReal * (M.meanReward s a +
          γ * ∑ s' : S, (M.trans s a s').toReal * M.finiteHorizonReturn γ π T s')) +
        (∑ a : A, (π s a).toReal * (γ * ∑ s' : S, (M.trans s a s').toReal *
          (γ ^ T * ∑ s'' : S, ((M.stateKernel π ^ T) s' {s''}).toReal * V s''))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hsplit a]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    have hsum1 : ∑ a : A, (π s a).toReal * (M.meanReward s a +
        γ * ∑ s' : S, (M.trans s a s').toReal * M.finiteHorizonReturn γ π T s') =
        (∑ a : A, (π s a).toReal * M.meanReward s a) +
          γ * ∑ s' : S, (M.statePMF π s s').toReal * M.finiteHorizonReturn γ π T s' := by
      simp_rw [_root_.mul_add, Finset.sum_add_distrib]
      congr 1
      calc ∑ a : A, (π s a).toReal * (γ * ∑ s' : S, (M.trans s a s').toReal *
              M.finiteHorizonReturn γ π T s')
          = γ * ∑ a : A, (π s a).toReal * ∑ s' : S, (M.trans s a s').toReal *
              M.finiteHorizonReturn γ π T s' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = γ * ∑ s' : S, (M.statePMF π s s').toReal * M.finiteHorizonReturn γ π T s' := by
            rw [M.sum_policy_mul_trans_mul]
    have hsum2 : ∑ a : A, (π s a).toReal * (γ * ∑ s' : S, (M.trans s a s').toReal *
        (γ ^ T * ∑ s'' : S, ((M.stateKernel π ^ T) s' {s''}).toReal * V s'')) =
        γ ^ (T + 1) * ∑ s'' : S, ((M.stateKernel π ^ (T + 1)) s {s''}).toReal * V s'' := by
      let X : S → ℝ := fun s' ↦
        γ ^ T * ∑ s'' : S, ((M.stateKernel π ^ T) s' {s''}).toReal * V s''
      calc ∑ a : A, (π s a).toReal * (γ * ∑ s' : S, (M.trans s a s').toReal * X s')
          = γ * ∑ a : A, (π s a).toReal * ∑ s' : S, (M.trans s a s').toReal * X s' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = γ * ∑ s' : S, (M.statePMF π s s').toReal * X s' := by
            rw [M.sum_policy_mul_trans_mul]
        _ = ∑ s' : S, γ * ((M.statePMF π s s').toReal * X s') := Finset.mul_sum _ _ _
        _ = γ ^ (T + 1) * ∑ s'' : S, ((M.stateKernel π ^ (T + 1)) s {s''}).toReal * V s'' :=
            M.sum_statePMF_mul_stateKernel γ π T s V
    rw [hstep1, hsum1, hsum2, add_assoc]

/-- Decomposition of `(T + m)`-step finite-horizon return via Chapman–Kolmogorov at time `T`. -/
lemma finiteHorizonReturn_add [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (T m : ℕ) (s : S) :
    M.finiteHorizonReturn γ π (T + m) s = M.finiteHorizonReturn γ π T s +
      γ ^ T * ∑ s' : S, ((M.stateKernel π ^ T) s {s'}).toReal *
        M.finiteHorizonReturn γ π m s' := by
  have h1 := M.iterate_policyBellmanVOp_eq γ π ((M.policyBellmanVOp γ π)^[m] 0) T s
  have hm : (M.policyBellmanVOp γ π)^[m] 0 = M.finiteHorizonReturn γ π m := by
    ext s'; simpa using M.iterate_policyBellmanVOp_eq γ π 0 m s'
  have h3 := M.iterate_policyBellmanVOp_eq γ π 0 (T + m) s
  rw [← Function.iterate_add_apply] at h1
  rw [hm] at h1
  simpa [h3] using h1

/-- Discounted expected cumulative action-value `Q^π_γ(s, a)` for `0 ≤ γ < 1` (`sec:mdp`). -/
def discountedQValue [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  M.meanReward s a +
    γ * ∑' t : ℕ, γ ^ t * ∑ s' : S, (M.trans s a s').toReal *
      ∑ s'' : S, ((M.stateKernel π ^ t) s' {s''}).toReal *
        ∑ a'' : A, (π s'' a'').toReal * M.meanReward s'' a''

/-- Discounted expected cumulative value `V^π_γ(s) := E^π[Q^π_γ(S_0, A_0) | S_0 = s]`. -/
def discountedVValue [MeasurableSpace S] [MeasurableSingletonClass S]
    (γ : ℝ) (π : S → PMF A) (s : S) : ℝ :=
  ∑ a : A, (π s a).toReal * M.discountedQValue γ π s a

end BellmanAndValues

end BasicDefs

end FiniteMDP

end Papers.arxiv_2606_04845

end
end

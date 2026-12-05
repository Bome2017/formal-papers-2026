module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2601_00151.POMDPDefs
public import Papers.arxiv_2601_00151.PolicyEvaluationMDP
public import TauCeti.Probability.Kernel.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Finite-Memory Belief-MDP Reduction for POMDPs (Section 4.2)

Formalizes the finite-memory belief state space `BelState`, initial and history-dependent policies
`InitPolicy` and `HistPolicy`, Bayesian filter and predictor maps (`filterBelief`,
`predictorUpdateMap`), finite-memory belief-MDP cost and transition kernel (`finMemBelCost`,
`finMemBelKernel`), initial belief law `initBelLaw`, history-dependent MDP trajectory law
`mdpHistLaw` and values (`belPolicyValue`, `belOptValue`), and the augmented finite-memory Markov
kernel `augFinMemKernel` from Section 4.2 of `arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.2
  (`\label{finite_memory}`, `\label{finite_belief_state}`, `\label{hat_cost}`).

## Formalization notes

None in this module; see `Papers/arxiv_2601_00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section Helpers

private lemma int_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

private lemma measurable_fin_init {β : Type*} [MeasurableSpace β] {n : ℕ} :
    Measurable (Fin.init (n := n) (α := fun _ ↦ β)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc

end Helpers

/-! ### Section 4.2: Finite-Memory Belief-MDP Reduction -/

section BeliefMDPDefs

/-- Belief-MDP state $\mathcal{Z} = \mathcal{P}(\mathds{X}) \times \mathds{Y}^{N+1} \times
\mathds{U}^N$. -/
abbrev BelState (X Y U : Type*) [MeasurableSpace X] (N : ℕ) : Type _ :=
  ProbabilityMeasure X × FinMemHistory Y U N

/-- Initial $N$-step policy acting on times $0, \dots, N-1$ to form $h_0$. -/
structure InitPolicy (Y U : Type*) [MeasurableSpace Y] [MeasurableSpace U] (N : ℕ) where
  /-- Decision kernel at initial step `k < N` given prefix history `I_k`. -/
  step : (k : ℕ) → k < N → Kernel (FinMemHistory Y U k) U
  isMarkov : ∀ k (hk : k < N), IsMarkovKernel (step k hk) := by infer_instance

instance instIsMarkovKernel_initPolicy {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    {N : ℕ} (γ : InitPolicy Y U N) (k : ℕ) (hk : k < N) : IsMarkovKernel (γ.step k hk) :=
  γ.isMarkov k hk

/-- History-dependent policy on an MDP state space `S` and action `U`. -/
structure HistPolicy (S U : Type*) [MeasurableSpace S] [MeasurableSpace U] where
  /-- Decision kernel at time `t` given history `(s_[0,t], u_[0,t-1])`. -/
  step : (t : ℕ) → Kernel ((Fin (t + 1) → S) × (Fin t → U)) U
  isMarkov : ∀ t : ℕ, IsMarkovKernel (step t) := by infer_instance

instance instIsMarkovKernel_histPolicy {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (γ : HistPolicy S U) (t : ℕ) : IsMarkovKernel (γ.step t) := γ.isMarkov t

/-- Lift a stationary Markov policy `γ : Kernel S U` to `HistPolicy S U`. -/
noncomputable def HistPolicy.ofStationary {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (γ : Kernel S U) [IsMarkovKernel γ] : HistPolicy S U where
  step t := γ.comap (fun p ↦ p.1 (Fin.last t)) (by fun_prop)

section BeliefKernelDefs
variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- One-step joint state-observation kernel `(x, u) ↦ T(dx'|x,u) ⊗ O(dy'|x')`. -/
noncomputable def stateObsStepKernel (P : POMDP X Y U) : Kernel (X × U) (X × Y) :=
  (Kernel.id ×ₖ P.O) ∘ₖ P.T

instance instIsMarkovKernel_stateObsStepKernel (P : POMDP X Y U) :
    IsMarkovKernel (stateObsStepKernel P) := by rw [stateObsStepKernel]; infer_instance

theorem stateObsStepKernel_def (P : POMDP X Y U) :
    stateObsStepKernel P = (Kernel.id ×ₖ P.O) ∘ₖ P.T := by rfl

/-- Joint law of $(X_{[0, n]}, Y_{[0, n]})$ given prior $\mu$ and open-loop actions $u \in U^n$. -/
noncomputable def openLoopStateObsKernel (P : POMDP X Y U) :
    (n : ℕ) → Kernel (ProbabilityMeasure X × (Fin n → U))
      ((Fin (n + 1) → X) × (Fin (n + 1) → Y))
  | 0 => (((Kernel.id ×ₖ P.O) ∘ₖ (TauCeti.Probability.samplingKernel X).comap Prod.fst
      measurable_fst)).map fun p ↦ (fun _ : Fin 1 ↦ p.1, fun _ : Fin 1 ↦ p.2)
  | n + 1 =>
      let prev := (openLoopStateObsKernel P n).comap (fun p ↦ (p.1, Fin.init p.2))
        (measurable_fst.prodMk (measurable_fin_init.comp measurable_snd))
      let step := (stateObsStepKernel P).comap
        (fun q : (ProbabilityMeasure X × (Fin (n + 1) → U)) ×
          ((Fin (n + 1) → X) × (Fin (n + 1) → Y)) ↦ (q.2.1 (Fin.last n), q.1.2 (Fin.last n)))
        (by fun_prop)
      (prev ⊗ₖ step).map fun q ↦
        (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2)

theorem openLoopStateObsKernel_zero (P : POMDP X Y U) :
    openLoopStateObsKernel P 0 =
      (((Kernel.id ×ₖ P.O) ∘ₖ (TauCeti.Probability.samplingKernel X).comap Prod.fst
        measurable_fst)).map fun p ↦ (fun _ : Fin 1 ↦ p.1, fun _ : Fin 1 ↦ p.2) := by rfl

theorem openLoopStateObsKernel_succ (P : POMDP X Y U) (n : ℕ) :
    openLoopStateObsKernel P (n + 1) =
      let prev := (openLoopStateObsKernel P n).comap (fun p ↦ (p.1, Fin.init p.2))
        (measurable_fst.prodMk
          ((measurable_pi_iff.mpr fun i : Fin n ↦
            measurable_pi_apply i.castSucc).comp measurable_snd))
      let step := (stateObsStepKernel P).comap
        (fun q : (ProbabilityMeasure X × (Fin (n + 1) → U)) ×
          ((Fin (n + 1) → X) × (Fin (n + 1) → Y)) ↦ (q.2.1 (Fin.last n), q.1.2 (Fin.last n)))
        (by fun_prop)
      (prev ⊗ₖ step).map fun q ↦
        (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2) := by
  rfl

instance instIsMarkovKernel_openLoopStateObsKernel (P : POMDP X Y U) (n : ℕ) :
    IsMarkovKernel (openLoopStateObsKernel P n) := by
  induction n with
  | zero => rw [openLoopStateObsKernel]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  | succ n _ =>
    rw [openLoopStateObsKernel]
    exact Kernel.IsMarkovKernel.map _ ((measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
      (measurable_fin_snoc (by fun_prop) (by fun_prop)))

/-- Marginal joint kernel of $(Y_{[0, N]}, X_N)$ parameterized by $(\mu, u)$. -/
noncomputable def openLoopLastKernel (P : POMDP X Y U) (N : ℕ) :
    Kernel (ProbabilityMeasure X × (Fin N → U)) ((Fin (N + 1) → Y) × X) :=
  (openLoopStateObsKernel P N).map fun p ↦ (p.2, p.1 (Fin.last N))

theorem openLoopLastKernel_def (P : POMDP X Y U) (N : ℕ) :
    openLoopLastKernel P N =
      (openLoopStateObsKernel P N).map fun p ↦ (p.2, p.1 (Fin.last N)) := by rfl

instance instIsMarkovKernel_openLoopLastKernel (P : POMDP X Y U) (N : ℕ) :
    IsMarkovKernel (openLoopLastKernel P N) := by
  rw [openLoopLastKernel]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

section StandardBorelFilter
variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]

/-- Conditional distribution kernel $P^\mu(X_N \in \cdot \mid y_{[0,N]}, u_{[0,N-1]})$. -/
noncomputable def filterKernel (P : POMDP X Y U) (N : ℕ) :
    Kernel ((ProbabilityMeasure X × (Fin N → U)) × (Fin (N + 1) → Y)) X :=
  (openLoopLastKernel P N).condKernel

theorem filterKernel_def (P : POMDP X Y U) (N : ℕ) :
    filterKernel P N = (openLoopLastKernel P N).condKernel := by rfl

instance instIsMarkovKernel_filterKernel (P : POMDP X Y U) (N : ℕ) :
    IsMarkovKernel (filterKernel P N) := by rw [filterKernel]; infer_instance

/-- Filtered posterior belief $P^\mu(X_N \in \cdot \mid h) \in \mathcal{P}(X)$. -/
noncomputable def filterBelief (P : POMDP X Y U) (N : ℕ) (μ : ProbabilityMeasure X)
    (h : FinMemHistory Y U N) : ProbabilityMeasure X :=
  (filterKernel P N).probabilityMeasure ((μ, h.2), h.1)

theorem filterBelief_toMeasure (P : POMDP X Y U) (N : ℕ) (μ : ProbabilityMeasure X)
    (h : FinMemHistory Y U N) :
    (filterBelief P N μ h : Measure X) = filterKernel P N ((μ, h.2), h.1) := by simp [filterBelief]

theorem measurable_filterBelief (P : POMDP X Y U) (N : ℕ) :
    Measurable (fun z : BelState X Y U N ↦ filterBelief P N z.1 z.2) :=
  (Kernel.measurable_probabilityMeasure (filterKernel P N)).comp (by fun_prop)

/-- One-step predictor update kernel $G(\mu, y, u)$ computing $P^\mu(X_1 \in \cdot \mid y, u)$. -/
noncomputable def predictorUpdateKernel (P : POMDP X Y U) :
    Kernel ((ProbabilityMeasure X × U) × Y) X :=
  let initXU := (TauCeti.Probability.samplingKernel X).comap Prod.fst measurable_fst ×ₖ
    Kernel.deterministic Prod.snd measurable_snd
  ((P.O.comap Prod.fst measurable_fst ×ₖ P.T) ∘ₖ initXU).condKernel

theorem predictorUpdateKernel_def (P : POMDP X Y U) :
    predictorUpdateKernel P =
      let initXU := (TauCeti.Probability.samplingKernel X).comap Prod.fst measurable_fst ×ₖ
        Kernel.deterministic Prod.snd measurable_snd
      ((P.O.comap Prod.fst measurable_fst ×ₖ P.T) ∘ₖ initXU).condKernel := by rfl

instance instIsMarkovKernel_predictorUpdateKernel (P : POMDP X Y U) :
    IsMarkovKernel (predictorUpdateKernel P) := by rw [predictorUpdateKernel]; infer_instance

/-- Measurable Bayesian predictor map $G(\mu, y, u) \in \mathcal{P}(X)$. -/
noncomputable def predictorUpdateMap (P : POMDP X Y U) (μ : ProbabilityMeasure X) (y : Y) (u : U) :
    ProbabilityMeasure X :=
  (predictorUpdateKernel P).probabilityMeasure ((μ, u), y)

theorem predictorUpdateMap_def (P : POMDP X Y U) (μ : ProbabilityMeasure X) (y : Y) (u : U) :
    predictorUpdateMap P μ y u =
      (predictorUpdateKernel P).probabilityMeasure ((μ, u), y) := by rfl

theorem predictorUpdateMap_toMeasure (P : POMDP X Y U) (μ : ProbabilityMeasure X) (y : Y)
    (u : U) : (predictorUpdateMap P μ y u : Measure X) = predictorUpdateKernel P ((μ, u), y) := by
  simp [predictorUpdateMap]

theorem measurable_predictorUpdateMap (P : POMDP X Y U) :
    Measurable (fun q : ProbabilityMeasure X × Y × U ↦ predictorUpdateMap P q.1 q.2.1 q.2.2) :=
  (Kernel.measurable_probabilityMeasure (predictorUpdateKernel P)).comp (by fun_prop)

/-- Finite-memory belief-MDP cost $\hat{c}((\mu, h), u) := \int c(x, u)\,P^\mu(dx \mid h)$. -/
noncomputable def finMemBelCost (P : POMDP X Y U) (N : ℕ) (z : BelState X Y U N) (u : U) : ℝ :=
  ∫ x, P.c x u ∂(filterBelief P N z.1 z.2 : Measure X)

theorem finMemBelCost_apply (P : POMDP X Y U) (N : ℕ) (z : BelState X Y U N) (u : U) :
    finMemBelCost P N z u = ∫ x, P.c x u ∂(filterBelief P N z.1 z.2 : Measure X) := by rfl

theorem measurable_finMemBelCost (P : POMDP X Y U) (N : ℕ) {M : ℝ}
    (hM : ∀ x u, |P.c x u| ≤ M) : Measurable (Function.uncurry (finMemBelCost P N)) := by
  let κ : Kernel (BelState X Y U N × U) (X × U) :=
    (filterKernel P N).comap (fun p ↦ ((p.1.1, p.1.2.2), p.1.2.1)) (by fun_prop) ×ₖ
      Kernel.deterministic Prod.snd measurable_snd
  have heq : Function.uncurry (finMemBelCost P N) =
      fun p : BelState X Y U N × U ↦ ∫ q : X × U, Function.uncurry P.c q ∂(κ p) := by
    ext ⟨z, u⟩
    have hκp : κ (z, u) = (filterBelief P N z.1 z.2 : Measure X).prod (Measure.dirac u) := by
      simp [κ, Kernel.prod_apply, Kernel.comap_apply, filterBelief_toMeasure,
        Kernel.deterministic_apply]
    rw [Function.uncurry_apply_pair, finMemBelCost_apply, hκp,
      integral_prod _ (int_abs P.measurable_c fun q ↦ hM q.1 q.2)]
    exact integral_congr_ae (.of_forall fun x ↦ (integral_dirac' (P.c x) u
      (P.measurable_c.comp measurable_prodMk_left).stronglyMeasurable).symm)
  rw [heq]; exact P.measurable_c.stronglyMeasurable.integral_kernel.measurable

theorem abs_finMemBelCost_le (P : POMDP X Y U) (N : ℕ) {M : ℝ} (hM : ∀ x u, |P.c x u| ≤ M)
    (z : BelState X Y U N) (u : U) : |finMemBelCost P N z u| ≤ M :=
  abs_integral_le_of_ae_le (ae_of_all _ fun x ↦ hM x u)

/-- Next-observation predictive kernel $P^\mu(Y_{N+1} \in \cdot \mid h, u)$ given `(z, u)`. -/
noncomputable def nextObsKernel (P : POMDP X Y U) (N : ℕ) : Kernel (BelState X Y U N × U) Y :=
  (P.O ∘ₖ P.T) ∘ₖ ((filterKernel P N).comap (fun p : BelState X Y U N × U ↦
    ((p.1.1, p.1.2.2), p.1.2.1)) (by fun_prop) ×ₖ Kernel.deterministic Prod.snd measurable_snd)

instance instIsMarkovKernel_nextObsKernel (P : POMDP X Y U) (N : ℕ) :
    IsMarkovKernel (nextObsKernel P N) := by rw [nextObsKernel]; infer_instance

theorem nextObsKernel_def (P : POMDP X Y U) (N : ℕ) :
    nextObsKernel P N = (P.O ∘ₖ P.T) ∘ₖ ((filterKernel P N).comap
      (fun p : BelState X Y U N × U ↦ ((p.1.1, p.1.2.2), p.1.2.1)) (by fun_prop) ×ₖ
      Kernel.deterministic Prod.snd measurable_snd) := by rfl

/-- Deterministic state update $z_{t+1} = (G(\mu_{t-N}, y_{t-N}, u_{t-N}), h_{t+1})$. -/
noncomputable def nextBelState (P : POMDP X Y U) (N : ℕ) (z : BelState X Y U N) (u : U)
    (y' : Y) : BelState X Y U N :=
  (predictorUpdateMap P z.1 (z.2.1 0) ((Fin.snoc (α := fun _ ↦ U) z.2.2 u) 0),
    shiftHistory z.2 u y')

theorem nextBelState_def (P : POMDP X Y U) (N : ℕ) (z : BelState X Y U N) (u : U) (y' : Y) :
    nextBelState P N z u y' =
      (predictorUpdateMap P z.1 (z.2.1 0) ((Fin.snoc (α := fun _ ↦ U) z.2.2 u) 0),
        shiftHistory z.2 u y') := by rfl

theorem measurable_nextBelState (P : POMDP X Y U) (N : ℕ) :
    Measurable (fun q : (BelState X Y U N × U) × Y ↦ nextBelState P N q.1.1 q.1.2 q.2) := by
  have hm3 : Measurable fun q : (BelState X Y U N × U) × Y ↦
      (Fin.snoc (α := fun _ ↦ U) q.1.1.2.2 q.1.2) 0 :=
    (measurable_pi_apply 0).comp (measurable_fin_snoc (by fun_prop) (by fun_prop))
  exact ((measurable_predictorUpdateMap P).comp ((by fun_prop : Measurable fun q :
    (BelState X Y U N × U) × Y ↦ q.1.1.1).prodMk ((by fun_prop : Measurable fun q :
    (BelState X Y U N × U) × Y ↦ q.1.1.2.1 0).prodMk hm3))).prodMk
    (measurable_shiftHistory.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- Finite-memory belief-MDP transition kernel $\eta(dz_{t+1} \mid z_t, u_t)$. -/
noncomputable def finMemBelKernel (P : POMDP X Y U) (N : ℕ) :
    Kernel (BelState X Y U N × U) (BelState X Y U N) :=
  (Kernel.id ×ₖ nextObsKernel P N).map fun q ↦ nextBelState P N q.1.1 q.1.2 q.2

theorem finMemBelKernel_def (P : POMDP X Y U) (N : ℕ) :
    finMemBelKernel P N =
      (Kernel.id ×ₖ nextObsKernel P N).map fun q ↦ nextBelState P N q.1.1 q.1.2 q.2 := by rfl

instance instIsMarkovKernel_finMemBelKernel (P : POMDP X Y U) (N : ℕ) :
    IsMarkovKernel (finMemBelKernel P N) := by
  rw [finMemBelKernel]; exact Kernel.IsMarkovKernel.map _ (measurable_nextBelState P N)

theorem finMemBelKernel_map_snd (P : POMDP X Y U) (N : ℕ) (z : BelState X Y U N) (u : U) :
    (finMemBelKernel P N (z, u)).map Prod.snd =
      (nextObsKernel P N (z, u)).map (shiftHistory z.2 u) := by
  have hm := measurable_nextBelState P N
  have hprod : (Kernel.id ×ₖ nextObsKernel P N) (z, u) =
      (nextObsKernel P N (z, u)).map (Prod.mk (z, u)) := by
    ext B hB; rw [Kernel.id_prod_apply' (nextObsKernel P N) (z, u) hB,
      Measure.map_apply measurable_prodMk_left hB]
  rw [finMemBelKernel, Kernel.map_apply _ hm, hprod, Measure.map_map measurable_snd hm,
    Measure.map_map (measurable_snd.comp hm) measurable_prodMk_left]; rfl

end StandardBorelFilter

/-- Joint law of initial prefix $(X_{[0, k]}, H_k)$ for $k \le N$ under $(\mu_0, \hat{\gamma})$. -/
noncomputable def initPrefixLaw (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) :
    (k : ℕ) → k ≤ N → Measure ((Fin (k + 1) → X) × FinMemHistory Y U k)
  | 0, _ => ((μ₀ : Measure X) ⊗ₘ P.O).map fun p ↦
      (fun _ : Fin 1 ↦ p.1, (fun _ : Fin 1 ↦ p.2, Fin.elim0))
  | k + 1, hk =>
      let withU := initPrefixLaw P N μ₀ γInit k (Nat.le_of_succ_le hk) ⊗ₘ
        ((γInit.step k hk).comap Prod.snd measurable_snd)
      let stepXY := (stateObsStepKernel P).comap
        (fun p : ((Fin (k + 1) → X) × FinMemHistory Y U k) × U ↦ (p.1.1 (Fin.last k), p.2))
        (by fun_prop)
      (withU ⊗ₘ stepXY).map fun q ↦ (Fin.snoc (α := fun _ ↦ X) q.1.1.1 q.2.1,
        (Fin.snoc (α := fun _ ↦ Y) q.1.1.2.1 q.2.2, Fin.snoc (α := fun _ ↦ U) q.1.1.2.2 q.1.2))

theorem initPrefixLaw_zero (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (h0 : 0 ≤ N) :
    initPrefixLaw P N μ₀ γInit 0 h0 =
      ((μ₀ : Measure X) ⊗ₘ P.O).map fun p ↦
        (fun _ : Fin 1 ↦ p.1, (fun _ : Fin 1 ↦ p.2, Fin.elim0)) := by rfl

theorem initPrefixLaw_succ (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (k : ℕ) (hk : k + 1 ≤ N) :
    initPrefixLaw P N μ₀ γInit (k + 1) hk =
      let withU := initPrefixLaw P N μ₀ γInit k (Nat.le_of_succ_le hk) ⊗ₘ
        ((γInit.step k hk).comap Prod.snd measurable_snd)
      let stepXY := (stateObsStepKernel P).comap
        (fun p : ((Fin (k + 1) → X) × FinMemHistory Y U k) × U ↦ (p.1.1 (Fin.last k), p.2))
        (by fun_prop)
      (withU ⊗ₘ stepXY).map fun q ↦ (Fin.snoc (α := fun _ ↦ X) q.1.1.1 q.2.1,
        (Fin.snoc (α := fun _ ↦ Y) q.1.1.2.1 q.2.2,
          Fin.snoc (α := fun _ ↦ U) q.1.1.2.2 q.1.2)) := by
  rfl

instance instIsProbabilityMeasure_initPrefixLaw (P : POMDP X Y U) (N : ℕ)
    (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) (k : ℕ) (hk : k ≤ N) :
    IsProbabilityMeasure (initPrefixLaw P N μ₀ γInit k hk) := by
  induction k with
  | zero =>
    rw [initPrefixLaw]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
      inferInstance
  | succ k ih =>
    rw [initPrefixLaw]; have := ih (Nat.le_of_succ_le hk)
    exact (Measure.isProbabilityMeasure_map_iff ((measurable_fin_snoc (by fun_prop)
      (by fun_prop)).prodMk ((measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
        (measurable_fin_snoc (by fun_prop) (by fun_prop)))).aemeasurable).mpr inferInstance

/-- Distribution of initial window $H_0 = (Y_{[0, N]}, U_{[0, N-1]})$ under $(\mu_0, \hat{\gamma})$.
-/
noncomputable def initObsLaw (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) : Measure (FinMemHistory Y U N) :=
  (initPrefixLaw P N μ₀ γInit N le_rfl).map Prod.snd

theorem initObsLaw_def (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) :
    initObsLaw P N μ₀ γInit = (initPrefixLaw P N μ₀ γInit N le_rfl).map Prod.snd := by rfl

theorem initObsLaw_zero (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U 0) :
    initObsLaw P 0 μ₀ γInit =
      ((μ₀ : Measure X) ⊗ₘ P.O).map fun p ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0) := by
  rw [initObsLaw, initPrefixLaw, Measure.map_map measurable_snd (by fun_prop)]; rfl

instance instIsProbabilityMeasure_initObsLaw (P : POMDP X Y U) (N : ℕ)
    (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) :
    IsProbabilityMeasure (initObsLaw P N μ₀ γInit) := by
  rw [initObsLaw]; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr
    inferInstance

/-- Distribution of initial belief-MDP state $Z_0 = (\mu_0, H_0)$. -/
noncomputable def initBelLaw (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) : Measure (BelState X Y U N) :=
  (initObsLaw P N μ₀ γInit).map (Prod.mk μ₀)

theorem initBelLaw_def (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) :
    initBelLaw P N μ₀ γInit = (initObsLaw P N μ₀ γInit).map (Prod.mk μ₀) := by rfl

instance instIsProbabilityMeasure_initBelLaw (P : POMDP X Y U) (N : ℕ)
    (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) :
    IsProbabilityMeasure (initBelLaw P N μ₀ γInit) := by
  rw [initBelLaw]; exact (Measure.isProbabilityMeasure_map_iff
    measurable_prodMk_left.aemeasurable).mpr inferInstance

/-- One-step MDP trajectory kernel generating $(S_{n+1}, U_{n+1})$ from history. -/
noncomputable def mdpHistStepKernel {S : Type*} [MeasurableSpace S]
    (η : Kernel (S × U) S) (γ : HistPolicy S U) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, S × U) (S × U) :=
  let nextS := η.comap (fun w : Π _ : Finset.Iic n, S × U ↦
    w ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)
  let histFn : (Π _ : Finset.Iic n, S × U) × S → (Fin (n + 2) → S) × (Fin (n + 1) → U) :=
    fun q ↦ (Fin.snoc (α := fun _ ↦ S) (fun i : Fin (n + 1) ↦
      (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).1) q.2,
      fun i : Fin (n + 1) ↦ (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2)
  nextS ⊗ₖ ((γ.step (n + 1)).comap histFn ((measurable_fin_snoc
    (measurable_pi_iff.mpr fun _ ↦ by fun_prop) measurable_snd).prodMk
    (measurable_pi_iff.mpr fun _ ↦ by fun_prop)))

theorem mdpHistStepKernel_def {S : Type*} [MeasurableSpace S]
    (η : Kernel (S × U) S) (γ : HistPolicy S U) (n : ℕ) :
    mdpHistStepKernel η γ n =
      let nextS := η.comap (fun w : Π _ : Finset.Iic n, S × U ↦
        w ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)
      let histFn : (Π _ : Finset.Iic n, S × U) × S → (Fin (n + 2) → S) × (Fin (n + 1) → U) :=
        fun q ↦ (Fin.snoc (α := fun _ ↦ S) (fun i : Fin (n + 1) ↦
          (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).1) q.2,
          fun i : Fin (n + 1) ↦ (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2)
      nextS ⊗ₖ ((γ.step (n + 1)).comap histFn ((measurable_fin_snoc
        (measurable_pi_iff.mpr fun _ ↦ by fun_prop) measurable_snd).prodMk
        (measurable_pi_iff.mpr fun _ ↦ by fun_prop))) := by rfl

instance instIsMarkovKernel_mdpHistStepKernel {S : Type*} [MeasurableSpace S]
    (η : Kernel (S × U) S) [IsMarkovKernel η] (γ : HistPolicy S U) (n : ℕ) :
    IsMarkovKernel (mdpHistStepKernel η γ n) := by rw [mdpHistStepKernel]; infer_instance

/-- Trajectory probability law on `ℕ → S × U` for `(η, ν₀, γ)`. -/
noncomputable def mdpHistLaw {S : Type*} [MeasurableSpace S] (η : Kernel (S × U) S)
    [IsMarkovKernel η] (ν₀ : Measure S) (γ : HistPolicy S U) :
    Measure (ℕ → S × U) :=
  Kernel.trajMeasure (ν₀ ⊗ₘ ((γ.step 0).comap (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0))
    (by fun_prop))) (mdpHistStepKernel η γ)

theorem mdpHistLaw_def {S : Type*} [MeasurableSpace S] (η : Kernel (S × U) S)
    [IsMarkovKernel η] (ν₀ : Measure S) (γ : HistPolicy S U) :
    mdpHistLaw η ν₀ γ =
      Kernel.trajMeasure (ν₀ ⊗ₘ ((γ.step 0).comap (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0))
        (by fun_prop))) (mdpHistStepKernel η γ) := by rfl

instance instIsProbabilityMeasure_mdpHistLaw {S : Type*} [MeasurableSpace S]
    (η : Kernel (S × U) S) [IsMarkovKernel η] (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    (γ : HistPolicy S U) : IsProbabilityMeasure (mdpHistLaw η ν₀ γ) := by
  rw [mdpHistLaw]; infer_instance

/-- Infinite-horizon discounted MDP value under history-dependent policy `γ`. -/
noncomputable def mdpHistValue {S : Type*} [MeasurableSpace S] (c : S → U → ℝ)
    (η : Kernel (S × U) S) [IsMarkovKernel η] (γ : HistPolicy S U) (β : ℝ) (s₀ : S) : ℝ :=
  ∑' t : ℕ, β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ)

theorem mdpHistValue_apply {S : Type*} [MeasurableSpace S] (c : S → U → ℝ)
    (η : Kernel (S × U) S) [IsMarkovKernel η] (γ : HistPolicy S U) (β : ℝ) (s₀ : S) :
    mdpHistValue c η γ β s₀ =
      ∑' t : ℕ, β ^ t * ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) γ) := by rfl

/-- Policy value $J_\beta(z_0, \gamma)$ of stationary policy $\gamma$ on the belief-MDP. -/
noncomputable def belPolicyValue [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    (P : POMDP X Y U) (N : ℕ) (γ : Kernel (BelState X Y U N) U) (z₀ : BelState X Y U N) : ℝ :=
  mdpPolicyValue (finMemBelCost P N) (finMemBelKernel P N) γ P.β z₀

theorem belPolicyValue_def [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    (P : POMDP X Y U) (N : ℕ) (γ : Kernel (BelState X Y U N) U) (z₀ : BelState X Y U N) :
    belPolicyValue P N γ z₀ =
      mdpPolicyValue (finMemBelCost P N) (finMemBelKernel P N) γ P.β z₀ := by rfl

/-- Optimal value $J_\beta^*(z_0) := \inf_{\gamma} J_\beta(z_0, \gamma)$ on the belief-MDP. -/
noncomputable def belOptValue [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    (P : POMDP X Y U) (N : ℕ) (z₀ : BelState X Y U N) : ℝ :=
  ⨅ γ : HistPolicy (BelState X Y U N) U,
    mdpHistValue (finMemBelCost P N) (finMemBelKernel P N) γ P.β z₀

theorem belOptValue_def [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    (P : POMDP X Y U) (N : ℕ) (z₀ : BelState X Y U N) :
    belOptValue P N z₀ =
      ⨅ γ : HistPolicy (BelState X Y U N) U,
        mdpHistValue (finMemBelCost P N) (finMemBelKernel P N) γ P.β z₀ := by rfl

/-- Homogeneous Markov kernel of the augmented process $(H_t, X_t, U_t)$ under policy $\gamma$. -/
noncomputable def augFinMemKernel (P : POMDP X Y U) (N : ℕ) (γ : Kernel (FinMemHistory Y U N) U) :
    Kernel (FinMemHistory Y U N × X × U) (FinMemHistory Y U N × X × U) :=
  let nextHXY := ((Kernel.id ×ₖ (stateObsStepKernel P).comap
      (fun p : FinMemHistory Y U N × X × U ↦ (p.2.1, p.2.2)) (by fun_prop)).map
      fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1))
  let nextU := γ.comap (fun q : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X) ↦ q.2.1)
    (measurable_fst.comp measurable_snd)
  (nextHXY ⊗ₖ nextU).map fun q ↦ (q.1.1, (q.1.2, q.2))

theorem augFinMemKernel_def (P : POMDP X Y U) (N : ℕ) (γ : Kernel (FinMemHistory Y U N) U) :
    augFinMemKernel P N γ =
      let nextHXY := ((Kernel.id ×ₖ (stateObsStepKernel P).comap
        (fun p : FinMemHistory Y U N × X × U ↦ (p.2.1, p.2.2)) (by fun_prop)).map
        fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1))
      let nextU := γ.comap
        (fun q : (FinMemHistory Y U N × X × U) × (FinMemHistory Y U N × X) ↦ q.2.1)
        (measurable_fst.comp measurable_snd)
      (nextHXY ⊗ₖ nextU).map fun q ↦ (q.1.1, (q.1.2, q.2)) := by rfl

instance instIsMarkovKernel_augFinMemKernel (P : POMDP X Y U) (N : ℕ)
    (γ : Kernel (FinMemHistory Y U N) U) [IsMarkovKernel γ] :
    IsMarkovKernel (augFinMemKernel P N γ) := by
  rw [augFinMemKernel]
  have hm1 : Measurable fun q : (FinMemHistory Y U N × X × U) × (X × Y) ↦
      (q.1.1, (q.1.2.2, q.2.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have : IsMarkovKernel (((Kernel.id ×ₖ (stateObsStepKernel P).comap
      (fun p : FinMemHistory Y U N × X × U ↦ (p.2.1, p.2.2)) (by fun_prop)).map
      fun q ↦ (shiftHistory q.1.1 q.1.2.2 q.2.2, q.2.1))) :=
    Kernel.IsMarkovKernel.map _ ((measurable_shiftHistory.comp hm1).prodMk
      (measurable_fst.comp measurable_snd))
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem mdpHistLaw_map_zero {S : Type*} [MeasurableSpace S] (η : Kernel (S × U) S)
    [IsMarkovKernel η] (ν₀ : Measure S) (γ : HistPolicy S U) :
    (mdpHistLaw η ν₀ γ).map (fun ω ↦ ω 0) =
      ν₀ ⊗ₘ ((γ.step 0).comap (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)) := by
  rw [mdpHistLaw, show (fun ω : ℕ → S × U ↦ ω 0) =
    (fun w : Π _ : Finset.Iic 0, S × U ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      Preorder.frestrictLe (π := fun _ ↦ S × U) 0 from rfl,
    ← Measure.map_map (measurable_pi_apply _)
      (Preorder.measurable_frestrictLe (X := fun _ ↦ S × U) 0), Kernel.trajMeasure,
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe (X := fun _ ↦ S × U) 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Measure.map_comp _ _ (measurable_pi_apply _), Kernel.id_map (measurable_pi_apply _),
    Measure.deterministic_comp_eq_map (measurable_pi_apply _),
    Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _)]
  exact Measure.map_id

theorem mdpHistLaw_map_eval_zero {S : Type*} [MeasurableSpace S] (η : Kernel (S × U) S)
    [IsMarkovKernel η] (ν₀ : Measure S) [IsProbabilityMeasure ν₀] (γ : HistPolicy S U) :
    (mdpHistLaw η ν₀ γ).map (fun ω ↦ (ω 0).1) = ν₀ := by
  rw [show (fun ω : ℕ → S × U ↦ (ω 0).1) = Prod.fst ∘ (fun ω ↦ ω 0) from rfl,
    ← Measure.map_map measurable_fst (measurable_pi_apply 0), mdpHistLaw_map_zero]
  exact Measure.fst_compProd _ _

theorem mdpHistLaw_map_pair_succ {S : Type*} [MeasurableSpace S] (η : Kernel (S × U) S)
    [IsMarkovKernel η] (ν₀ : Measure S) [IsProbabilityMeasure ν₀] (γ : HistPolicy S U)
    (t : ℕ) : (mdpHistLaw η ν₀ γ).map (fun ω ↦ (ω t, (ω (t + 1)).1)) =
      ((mdpHistLaw η ν₀ γ).map (fun ω ↦ ω t)) ⊗ₘ η := by
  let e : (Π _ : Finset.Iic t, S × U) → S × U := fun w ↦ w ⟨t, Finset.mem_Iic.mpr le_rfl⟩
  have he : Measurable e := measurable_pi_apply _
  have hmap := congrArg (Measure.map (Prod.map e Prod.fst))
    (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := t)
      (X := fun _ : ℕ ↦ S × U)
      (μ₀ := ν₀ ⊗ₘ ((γ.step 0).comap (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)))
      (κ := mdpHistStepKernel η γ))
  rw [← mdpHistLaw, Measure.map_map (he.prodMap measurable_fst) (by fun_prop)] at hmap
  rw [show (fun ω : ℕ → S × U ↦ (ω t, (ω (t + 1)).1)) =
    Prod.map e Prod.fst ∘ fun a ↦ (Preorder.frestrictLe t a, a (t + 1)) from rfl, ← hmap]
  ext A hA
  rw [Measure.map_apply (he.prodMap measurable_fst) hA,
    Measure.compProd_apply ((he.prodMap measurable_fst) hA), Measure.compProd_apply hA,
    show (fun ω : ℕ → S × U ↦ ω t) = e ∘ Preorder.frestrictLe t from rfl,
    ← Measure.map_map he (Preorder.measurable_frestrictLe (X := fun _ ↦ S × U) t),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) he]
  refine lintegral_congr_ae (.of_forall fun w ↦ ?_); dsimp only
  have hpre : Prod.mk w ⁻¹' (Prod.map e (Prod.fst : S × U → S) ⁻¹' A) =
      (Prod.fst : S × U → S) ⁻¹' (Prod.mk (e w) ⁻¹' A) := rfl
  rw [hpre, ← Measure.map_apply measurable_fst (measurable_prodMk_left hA), ← Kernel.fst_apply]
  have hk : (mdpHistStepKernel η γ t).fst = η.comap e he := by
    rw [mdpHistStepKernel]; exact Kernel.fst_compProd _ _
  rw [hk, Kernel.comap_apply]

theorem mdpHistLaw_map_succ_fst {S : Type*} [MeasurableSpace S] (η : Kernel (S × U) S)
    [IsMarkovKernel η] (ν₀ : Measure S) [IsProbabilityMeasure ν₀] (γ : HistPolicy S U)
    (t : ℕ) : (mdpHistLaw η ν₀ γ).map (fun ω ↦ (ω (t + 1)).1) =
      η ∘ₘ ((mdpHistLaw η ν₀ γ).map (fun ω ↦ ω t)) := by
  have hp := congrArg Measure.snd (mdpHistLaw_map_pair_succ η ν₀ γ t)
  rw [Measure.snd_compProd] at hp; change Measure.map Prod.snd _ = _ at hp
  rw [Measure.map_map measurable_snd (by fun_prop)] at hp; exact hp

theorem mdpHistLaw_ofStationary_map_eval {S : Type*} [MeasurableSpace S]
    (η : Kernel (S × U) S) [IsMarkovKernel η] (ν₀ : Measure S) [IsProbabilityMeasure ν₀]
    (γ : Kernel S U) [IsMarkovKernel γ] (t : ℕ) :
    (mdpHistLaw η ν₀ (HistPolicy.ofStationary γ)).map (fun ω ↦ ω t) =
      (⇑((coupledStateKernel η γ : Kernel S S) ^ t) ∘ₘ ν₀) ⊗ₘ γ := by
  let P := mdpHistLaw η ν₀ (HistPolicy.ofStationary γ)
  induction t with
  | zero =>
    have h0 : P.map (fun ω ↦ ω 0) = ν₀ ⊗ₘ γ := by
      have h := mdpHistLaw_map_zero η ν₀ (HistPolicy.ofStationary γ)
      change P.map (fun ω ↦ ω 0) = ν₀ ⊗ₘ (((HistPolicy.ofStationary γ).step 0).comap
        (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)) at h
      have hk : (((HistPolicy.ofStationary γ).step 0).comap
          (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)) = γ := by ext s A _; rfl
      rwa [hk] at h
    change P.map (fun ω ↦ ω 0) = _; rw [h0, pow_zero]
    change ν₀ ⊗ₘ γ = ((Kernel.id : Kernel S S) ∘ₘ ν₀) ⊗ₘ γ; rw [Measure.id_comp]
  | succ t ih =>
    have hsnd := congrArg Measure.snd
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := t)
        (X := fun _ : ℕ ↦ S × U) (μ₀ := ν₀ ⊗ₘ (((HistPolicy.ofStationary γ).step 0).comap
          (fun s ↦ (fun _ : Fin 1 ↦ s, Fin.elim0)) (by fun_prop)))
        (κ := mdpHistStepKernel η (HistPolicy.ofStationary γ)))
    rw [Measure.snd_compProd] at hsnd; change _ = Measure.map Prod.snd _ at hsnd
    rw [Measure.map_map measurable_snd (by fun_prop), ← mdpHistLaw] at hsnd
    have hker : mdpHistStepKernel η (HistPolicy.ofStationary γ) t =
        ((Kernel.id ×ₖ γ) ∘ₖ η).comap (fun w : Π _ : Finset.Iic t, S × U ↦
          w ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _) := by
      ext w A hA
      rw [mdpHistStepKernel, Kernel.compProd_apply hA, Kernel.comap_apply, Kernel.comap_apply,
        Kernel.comp_apply' _ _ _ hA]
      refine lintegral_congr_ae (.of_forall fun b ↦ ?_); dsimp only
      rw [Kernel.comap_apply]; dsimp only [HistPolicy.ofStationary]; rw [Kernel.comap_apply]
      dsimp only; rw [Fin.snoc_last, Kernel.id_prod_apply' γ b hA]
    have := isMarkovKernel_coupledStateKernel_pow η γ t
    have := isMarkovKernel_coupledStateKernel_pow η γ (t + 1)
    change P.map (fun ω ↦ ω (t + 1)) = _
    rw [show P.map (fun ω ↦ ω (t + 1)) = Measure.map (Prod.snd ∘ fun a ↦
      (Preorder.frestrictLe t a, a (t + 1))) (mdpHistLaw η ν₀ (HistPolicy.ofStationary γ))
      from rfl, ← hsnd, hker]
    have hbind : ((Kernel.id ×ₖ γ ∘ₖ η).comap (fun w : Π _ : Finset.Iic t, S × U ↦
        w ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)) ∘ₘ
        (P.map (Preorder.frestrictLe t)) =
        (Kernel.id ×ₖ γ ∘ₖ η) ∘ₘ (P.map (fun ω ↦ ω t)) := by
      ext A hA
      rw [Measure.bind_apply hA (Kernel.aemeasurable _),
        Measure.bind_apply hA (Kernel.aemeasurable _),
        show P.map (fun ω ↦ ω t) = (P.map (Preorder.frestrictLe t)).map
          (fun w : Π _ : Finset.Iic t, S × U ↦ w ⟨t, Finset.mem_Iic.mpr le_rfl⟩) from
          (Measure.map_map (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t))
            (Preorder.measurable_frestrictLe t)).symm,
        lintegral_map (Kernel.measurable_coe _ hA) (measurable_pi_apply _)]; rfl
    rw [hbind, ih]; simp only [Measure.compProd_eq_comp_prod, Measure.comp_assoc]
    have hassoc : η ∘ₖ ((Kernel.id ×ₖ γ) ∘ₖ (coupledStateKernel η γ ^ t)) =
        coupledStateKernel η γ ∘ₖ (coupledStateKernel η γ ^ t) := by
      rw [← Kernel.comp_assoc, coupledStateKernel_def]
    rw [Kernel.comp_assoc (Kernel.id ×ₖ γ) η _, hassoc]
    exact congrArg (fun k ↦ ⇑(Kernel.id ×ₖ γ ∘ₖ k) ∘ₘ ν₀)
      (pow_succ' (coupledStateKernel η γ) t).symm

theorem mdpHistValue_ofStationary_eq {S : Type*} [MeasurableSpace S]
    {c : S → U → ℝ} (hc : Measurable (Function.uncurry c)) {M : ℝ} (hM : ∀ s u, |c s u| ≤ M)
    (η : Kernel (S × U) S) [IsMarkovKernel η] (γ : Kernel S U) [IsMarkovKernel γ]
    (β : ℝ) (s₀ : S) :
    mdpHistValue c η (HistPolicy.ofStationary γ) β s₀ = mdpPolicyValue c η γ β s₀ := by
  rw [mdpHistValue, mdpPolicyValue_apply]; refine tsum_congr fun t ↦ congrArg (β ^ t * ·) ?_
  have := isMarkovKernel_coupledStateKernel_pow η γ t
  rw [show ∫ ω, c (ω t).1 (ω t).2 ∂(mdpHistLaw η (Measure.dirac s₀) (HistPolicy.ofStationary γ)) =
      ∫ ω, Function.uncurry c (ω t) ∂(mdpHistLaw η (Measure.dirac s₀) (HistPolicy.ofStationary γ))
      from rfl, ← integral_map (measurable_pi_apply t).aemeasurable hc.aestronglyMeasurable,
    mdpHistLaw_ofStationary_map_eval η (Measure.dirac s₀) γ t,
    Measure.integral_compProd (int_abs hc fun p ↦ hM p.1 p.2), Measure.dirac_bind
      (Kernel.measurable _)]; rfl

end BeliefKernelDefs
end BeliefMDPDefs

end Papers.arxiv_2601_00151

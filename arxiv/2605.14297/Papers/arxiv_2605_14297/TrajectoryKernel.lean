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

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2605_14297.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Ionescu-Tulcea Trajectory Kernels and Lebesgue Finite-Prefix Laws

Single-step and infinite-horizon Ionescu-Tulcea trajectory kernels and probability laws for
stationary hybrid discrete-continuous policies, together with the exact Lebesgue finite-prefix
integral formula over finite action-disturbance histories.

## Main declarations

- `Papers.«arxiv-2605.14297».stepActionNoiseKernel`: single-period transition kernel on
  $X \times \Xi$.
- `Papers.«arxiv-2605.14297».hybridTrajKernel`, `Papers.«arxiv-2605.14297».hybridTrajMeasure`,
  `Papers.«arxiv-2605.14297».hybridJointMeasure`: infinite-horizon Ionescu-Tulcea trajectory kernel
  and induced probability measures $\mathcal{D}_\theta$.
- `Papers.«arxiv-2605.14297».lintegral_hybridTrajMeasure_prefix`: exact Lebesgue finite-prefix
  integral expansion against $\mu_\xi^{\otimes t}$.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{sec:policy-and-gradient}` (lines 366--384) and
`\label{appendix:notation-and-assumptions}` (lines 960--972).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

/-! ### 1. Single-Step and Ionescu-Tulcea Trajectory Kernels & Measures -/

/-- Single-period transition kernel mapping a current state $s \in \mathbb{R}^{d_{\mathcal{S}}}$ to
the joint law of $(x_t, \xi_t) \in X \times \Xi$, where $x_t \sim \pi^{\mathcal{X}}(\cdot \mid s)$
and $\xi_t \sim \mu_\xi$ independently. -/
def stepActionNoiseKernel {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) :
    Kernel (EuclideanSpace ℝ (Fin dS)) (X × Ξ) where
  toFun s := ∑ x : X, ENNReal.ofReal (πX.prob s x) • (M.noiseLaw.map (Prod.mk x))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have h_eq : (fun s ↦
        (∑ x : X, ENNReal.ofReal (πX.prob s x) • (M.noiseLaw.map (Prod.mk x))) S) =
        fun s ↦ ∑ x : X, ENNReal.ofReal (πX.prob s x) * (M.noiseLaw.map (Prod.mk x) S) := by
      ext1 s
      simp
    rw [h_eq]
    exact Finset.measurable_sum Finset.univ fun x _ ↦
      ((πX.measurable_prob x).ennreal_ofReal).mul_const _

/-- Lebesgue integral against `stepActionNoiseKernel`. -/
lemma lintegral_stepActionNoiseKernel {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X)
    (s : EuclideanSpace ℝ (Fin dS)) {f : X × Ξ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(stepActionNoiseKernel M πX s) =
      ∑ x : X, ENNReal.ofReal (πX.prob s x) * ∫⁻ ξ, f (x, ξ) ∂M.noiseLaw := by
  change ∫⁻ z, f z ∂(∑ x : X, ENNReal.ofReal (πX.prob s x) • (M.noiseLaw.map (Prod.mk x))) = _
  rw [MeasureTheory.lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf measurable_prodMk_left]

instance instIsMarkovKernelStepActionNoiseKernel {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) :
    IsMarkovKernel (stepActionNoiseKernel M πX) where
  isProbabilityMeasure s := by
    constructor
    rw [← lintegral_one, lintegral_stepActionNoiseKernel M πX s measurable_const]
    simp only [lintegral_one, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ πX.prob_nonneg s x), πX.prob_sum_one s,
      ENNReal.ofReal_one]

/-- Ionescu-Tulcea coordinate family lifted to a common universe: index $0$ stores initial state
$s_0$, and index $n + 1$ stores $(x_n, \xi_n) \in X \times \Xi$. -/
abbrev trajCoord.{u, v} (dS : ℕ) (X : Type u) (Ξ : Type v) : ℕ → Type (max u v)
  | 0 => ULift.{max u v, 0} (EuclideanSpace ℝ (Fin dS))
  | _ + 1 => X × Ξ

instance instMeasurableSpaceTrajCoord.{u, v} (dS : ℕ) (X : Type u) (Ξ : Type v)
    [MeasurableSpace X] [MeasurableSpace Ξ] (n : ℕ) :
    MeasurableSpace (trajCoord dS X Ξ n) :=
  match n with
  | 0 => inferInstanceAs (MeasurableSpace (ULift.{max u v, 0} (EuclideanSpace ℝ (Fin dS))))
  | _ + 1 => inferInstanceAs (MeasurableSpace (X × Ξ))

/-- Initial state $s_0$ extracted from coordinate $0$ of an Ionescu-Tulcea prefix $u$. -/
def trajHistInitState.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v} {n : ℕ}
    (u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1) : EuclideanSpace ℝ (Fin dS) :=
  (u ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩).down

@[simp]
lemma trajHistInitState_apply.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v} {n : ℕ}
    (u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1) :
    trajHistInitState u = (u ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩).down := by rfl

/-- Finite discrete-action history $x_{0:n-1}$ extracted from an Ionescu-Tulcea prefix $u$. -/
def trajHistDiscActions.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v} {n : ℕ}
    (u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1) : Fin n → X :=
  fun k ↦ (u ⟨k.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt k.2)⟩).1

@[simp]
lemma trajHistDiscActions_apply.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v} {n : ℕ}
    (u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1) (k : Fin n) :
    trajHistDiscActions u k = (u ⟨k.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt k.2)⟩).1 := by rfl

/-- Finite exogenous-noise history $\xi_{0:n-1}$ extracted from an Ionescu-Tulcea prefix $u$. -/
def trajHistNoises.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v} {n : ℕ}
    (u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1) : Fin n → Ξ :=
  fun k ↦ (u ⟨k.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt k.2)⟩).2

@[simp]
lemma trajHistNoises_apply.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v} {n : ℕ}
    (u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1) (k : Fin n) :
    trajHistNoises u k = (u ⟨k.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt k.2)⟩).2 := by rfl

lemma measurable_trajHistInitState.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v}
    [MeasurableSpace X] [MeasurableSpace Ξ] (n : ℕ) :
    Measurable (trajHistInitState (dS := dS) (X := X) (Ξ := Ξ) (n := n)) := by
  let idx : Finset.Iic n := ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩
  exact MeasurableEquiv.ulift.measurable.comp (measurable_pi_apply idx)

lemma measurable_trajHistDiscActions.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v}
    [MeasurableSpace X] [MeasurableSpace Ξ] (n : ℕ) :
    Measurable (trajHistDiscActions (dS := dS) (X := X) (Ξ := Ξ) (n := n)) :=
  Measurable.of_eval fun k ↦
    let idx : Finset.Iic n := ⟨k.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt k.2)⟩
    measurable_fst.comp (measurable_pi_apply idx)

lemma measurable_trajHistNoises.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v}
    [MeasurableSpace X] [MeasurableSpace Ξ] (n : ℕ) :
    Measurable (trajHistNoises (dS := dS) (X := X) (Ξ := Ξ) (n := n)) :=
  Measurable.of_eval fun k ↦
    let idx : Finset.Iic n := ⟨k.1 + 1, Finset.mem_Iic.2 (Nat.succ_le_of_lt k.2)⟩
    measurable_snd.comp (measurable_pi_apply idx)

/-- Realized state $s_n$ determined by an Ionescu-Tulcea prefix $u$ of length $n$. -/
def trajHistTerminalState.{u, v} {dS p : ℕ} {X : Type u} {Ξ : Type v} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X) {n : ℕ}
    (u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1) : EuclideanSpace ℝ (Fin dS) :=
  prefixState M πB (trajHistInitState u) (trajHistDiscActions u) (trajHistNoises u) n le_rfl

lemma trajHistTerminalState_def.{u, v} {dS p : ℕ} {X : Type u} {Ξ : Type v} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X) {n : ℕ}
    (u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1) :
    trajHistTerminalState M πB u =
      prefixState M πB (trajHistInitState u) (trajHistDiscActions u) (trajHistNoises u) n
        le_rfl := by rfl

lemma measurable_trajHistTerminalState.{u, v} {dS p : ℕ} {X : Type u} {Ξ : Type v}
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X) (n : ℕ) :
    Measurable (trajHistTerminalState M πB (n := n)) := by
  classical
  cases nonempty_fintype X
  have h_eq : (trajHistTerminalState M πB (n := n)) =
      fun u ↦ ∑ x : Fin n → X, (if trajHistDiscActions u = x then (1 : ℝ) else 0) •
        prefixState M πB (trajHistInitState u) x (trajHistNoises u) n le_rfl := by
    ext1 u
    simp [trajHistTerminalState_def, Finset.mem_univ]
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
  have hind : Measurable (fun u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1 ↦
      if trajHistDiscActions u = x then (1 : ℝ) else 0) :=
    Measurable.ite ((measurable_trajHistDiscActions n) (measurableSet_singleton x))
      measurable_const measurable_const
  have hpref : Measurable (fun u : Π i : Finset.Iic n, trajCoord dS X Ξ i.1 ↦
      prefixState M πB (trajHistInitState u) x (trajHistNoises u) n le_rfl) :=
    (measurable_prefixState M πB x n le_rfl).comp
      ((measurable_trajHistInitState n).prodMk (measurable_trajHistNoises n))
  exact hind.smul hpref

/-- Family of history-dependent Markov transition kernels supplied to `Kernel.traj`. -/
def trajHistStepKernels.{u, v} {dS p : ℕ} {X : Type u} {Ξ : Type v}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    (n : ℕ) → Kernel (Π i : Finset.Iic n, trajCoord dS X Ξ i.1) (trajCoord dS X Ξ (n + 1)) :=
  fun n ↦ (stepActionNoiseKernel M πX).comap (trajHistTerminalState M πB (n := n))
    (measurable_trajHistTerminalState M πB n)

instance instIsMarkovKernelTrajHistStepKernels.{u, v} {dS p : ℕ} {X : Type u} {Ξ : Type v}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) (n : ℕ) :
    IsMarkovKernel (trajHistStepKernels M πX πB n) := by
  unfold trajHistStepKernels
  infer_instance

/-- Embedding of an initial state $s_0$ as a length-$0$ Ionescu-Tulcea prefix. -/
def trajInitCoord.{u, v} (dS : ℕ) (X : Type u) (Ξ : Type v)
    (s₀ : EuclideanSpace ℝ (Fin dS)) : Π i : Finset.Iic 0, trajCoord dS X Ξ i.1
  | ⟨0, _⟩ => ULift.up s₀
  | ⟨k + 1, hk⟩ => absurd (Finset.mem_Iic.1 hk) (Nat.not_succ_le_zero k)

@[simp]
lemma trajInitCoord_zero.{u, v} (dS : ℕ) (X : Type u) (Ξ : Type v)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (h0 : 0 ∈ Finset.Iic 0) :
    trajInitCoord dS X Ξ s₀ ⟨0, h0⟩ = ULift.up s₀ := by rfl

lemma measurable_trajInitCoord.{u, v} (dS : ℕ) (X : Type u) (Ξ : Type v)
    [MeasurableSpace X] [MeasurableSpace Ξ] :
    Measurable (trajInitCoord dS X Ξ) :=
  Measurable.of_eval fun ⟨i, hi⟩ ↦
    match i, hi with
    | 0, _ => MeasurableEquiv.ulift.symm.measurable
    | k + 1, hk => absurd (Finset.mem_Iic.1 hk) (Nat.not_succ_le_zero k)

/-- Projection discarding coordinate $0$ of an Ionescu-Tulcea sample path to yield
$\omega : \mathbb{N} \to X \times \Xi$. -/
def trajTailProj.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v} :
    (Π n : ℕ, trajCoord dS X Ξ n) → (ℕ → X × Ξ) :=
  fun y t ↦ y (t + 1)

@[simp]
lemma trajTailProj_apply.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v}
    (y : Π n : ℕ, trajCoord dS X Ξ n) (t : ℕ) :
    trajTailProj y t = y (t + 1) := by rfl

lemma measurable_trajTailProj.{u, v} {dS : ℕ} {X : Type u} {Ξ : Type v}
    [MeasurableSpace X] [MeasurableSpace Ξ] :
    Measurable (trajTailProj (dS := dS) (X := X) (Ξ := Ξ)) :=
  Measurable.of_eval fun t ↦ measurable_pi_apply (t + 1)

/-- Infinite-horizon Markov trajectory kernel mapping each initial state $s_0$ to the induced
probability distribution over sequences $\omega = ((x_0, \xi_0), (x_1, \xi_1), \ldots) \in
\mathbb{N} \to X \times \Xi$ under stationary hybrid policy $(\pi^{\mathcal{X}},
\pi^{\mathcal{B}})$. -/
def hybridTrajKernel {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    Kernel (EuclideanSpace ℝ (Fin dS)) (ℕ → X × Ξ) :=
  ((Kernel.traj (trajHistStepKernels M πX πB) 0).comap
    (trajInitCoord dS X Ξ) (measurable_trajInitCoord dS X Ξ)).map trajTailProj

lemma hybridTrajKernel_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    hybridTrajKernel M πX πB =
      ((Kernel.traj (trajHistStepKernels M πX πB) 0).comap
        (trajInitCoord dS X Ξ) (measurable_trajInitCoord dS X Ξ)).map trajTailProj := by rfl

instance instIsMarkovKernelHybridTrajKernel {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    IsMarkovKernel (hybridTrajKernel M πX πB) := by
  unfold hybridTrajKernel
  exact Kernel.IsMarkovKernel.map _ measurable_trajTailProj

/-- Infinite-horizon trajectory law $\mathcal{D}_\theta(\cdot \mid s_0)$ over
$\mathbb{N} \to X \times \Xi$ starting from initial state $s_0$. -/
def hybridTrajMeasure {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) : Measure (ℕ → X × Ξ) :=
  hybridTrajKernel M πX πB s₀

lemma hybridTrajMeasure_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    hybridTrajMeasure M πX πB s₀ = hybridTrajKernel M πX πB s₀ := by rfl

instance instIsProbabilityMeasureHybridTrajMeasure {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) :
    IsProbabilityMeasure (hybridTrajMeasure M πX πB s₀) := by
  rw [hybridTrajMeasure_def]
  infer_instance

/-- Joint initial-state and infinite-horizon trajectory law on
$\mathbb{R}^{d_{\mathcal{S}}} \times (\mathbb{N} \to X \times \Xi)$ induced by an initial state
distribution $\rho$ and stationary hybrid policy $(\pi^{\mathcal{X}}, \pi^{\mathcal{B}})$. -/
def hybridJointMeasure {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (ρ : Measure (EuclideanSpace ℝ (Fin dS)))
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    Measure (EuclideanSpace ℝ (Fin dS) × (ℕ → X × Ξ)) :=
  ρ ⊗ₘ hybridTrajKernel M πX πB

lemma hybridJointMeasure_def {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (ρ : Measure (EuclideanSpace ℝ (Fin dS)))
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    hybridJointMeasure M ρ πX πB = ρ ⊗ₘ hybridTrajKernel M πX πB := by rfl

instance instIsProbabilityMeasureHybridJointMeasure {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (ρ : Measure (EuclideanSpace ℝ (Fin dS)))
    [IsProbabilityMeasure ρ] (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    IsProbabilityMeasure (hybridJointMeasure M ρ πX πB) := by
  rw [hybridJointMeasure_def]
  infer_instance

/-- First marginal of `hybridJointMeasure` recovers the initial state law $\rho$. -/
@[simp]
lemma hybridJointMeasure_fst {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (ρ : Measure (EuclideanSpace ℝ (Fin dS))) [SFinite ρ]
    (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X) :
    (hybridJointMeasure M ρ πX πB).fst = ρ := by
  rw [hybridJointMeasure_def, Measure.fst_compProd]

/-! ### 2. Lebesgue Finite-Prefix Integral Formula -/

/-- Uncurrying a measurable family indexed by a finite discrete measurable space is measurable. -/
lemma measurable_uncurry_of_discrete {X α β : Type*}
    [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace α] [MeasurableSpace β] {f : X → α → β}
    (hf : ∀ x, Measurable (f x)) :
    Measurable (Function.uncurry f) := by
  intro S hS
  have hpre : Function.uncurry f ⁻¹' S = ⋃ x : X, {x} ×ˢ (f x ⁻¹' S) := by
    ext ⟨x, a⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton x).prod (hf x hS)

private lemma trajHistTerminalState_step_eq {dS p : ℕ} {X Ξ : Type*} [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πB : ContPolicy dS p X) {b : ℕ}
    (u₀ : Π i : Finset.Iic b, trajCoord dS X Ξ i.1) :
    ∀ {m : ℕ} (y : Π n : ℕ, trajCoord dS X Ξ n),
      frestrictLe b y = u₀ →
      ∀ (u : ℕ) (hu : u ≤ m),
        prefixState M πB (trajHistInitState (frestrictLe (b + m) y))
          (trajHistDiscActions (frestrictLe (b + m) y)) (trajHistNoises (frestrictLe (b + m) y))
          (b + u) (Nat.add_le_add_left hu b) =
        prefixState M πB (trajHistTerminalState M πB u₀)
          (fun k : Fin m ↦ (y (b + k.1 + 1)).1) (fun k : Fin m ↦ (y (b + k.1 + 1)).2) u hu
  | m, y, hy, 0, _ => by
    have hinit : trajHistInitState (frestrictLe (b + m) y) = trajHistInitState u₀ := by
      rw [← hy]; rfl
    have h_ind : ∀ (k : ℕ) (hk : k ≤ b),
        prefixState M πB (trajHistInitState (frestrictLe (b + m) y))
          (trajHistDiscActions (frestrictLe (b + m) y)) (trajHistNoises (frestrictLe (b + m) y))
          k (hk.trans (Nat.le_add_right b m)) =
        prefixState M πB (trajHistInitState u₀) (trajHistDiscActions u₀) (trajHistNoises u₀) k
          hk := by
      intro k hk
      induction k with
      | zero => simp only [prefixState_zero, hinit]
      | succ j ih =>
        have hj : j < b := hk
        have hx : trajHistDiscActions (frestrictLe (b + m) y) ⟨j, Nat.lt_add_right m hj⟩ =
            trajHistDiscActions u₀ ⟨j, hj⟩ := by
          rw [← hy]; rfl
        have hξ : trajHistNoises (frestrictLe (b + m) y) ⟨j, Nat.lt_add_right m hj⟩ =
            trajHistNoises u₀ ⟨j, hj⟩ := by
          rw [← hy]; rfl
        simp only [prefixState_succ, ih (Nat.le_of_lt hj), hx, hξ]
    simpa [trajHistTerminalState] using h_ind b le_rfl
  | m, y, hy, u + 1, hu => by
    have ih := trajHistTerminalState_step_eq M πB u₀ y hy u (Nat.le_of_succ_le hu)
    have hadd : b + (u + 1) = (b + u) + 1 := by omega
    have hlt : b + u < b + m := by omega
    have h_lhs : prefixState M πB (trajHistInitState (frestrictLe (b + m) y))
        (trajHistDiscActions (frestrictLe (b + m) y)) (trajHistNoises (frestrictLe (b + m) y))
        (b + (u + 1)) (Nat.add_le_add_left hu b) =
        prefixState M πB (trajHistInitState (frestrictLe (b + m) y))
          (trajHistDiscActions (frestrictLe (b + m) y)) (trajHistNoises (frestrictLe (b + m) y))
          ((b + u) + 1) hlt := by
      cases hadd; rfl
    rw [h_lhs, prefixState_succ, prefixState_succ, ih]
    rfl

private lemma measurable_snoc_noise {Ξ β : Type*} [MeasurableSpace Ξ] [MeasurableSpace β]
    {m : ℕ} {g : (Fin (m + 1) → Ξ) → β} (hg : Measurable g) :
    Measurable (fun p : (Fin m → Ξ) × Ξ ↦ g (Fin.snoc (α := fun _ ↦ Ξ) p.1 p.2)) := by
  refine hg.comp (Measurable.of_eval fun k ↦ ?_)
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simpa [Fin.snoc] using measurable_snd
  · simpa [Fin.snoc, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst

/-- Lebesgue finite-prefix integral formula for the shifted tail of `Kernel.traj` starting from any
epoch-$b$ history $u_0$. -/
lemma lintegral_traj_tail_prefix {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (b : ℕ) (u₀ : Π i : Finset.Iic b, trajCoord dS X Ξ i.1) :
    ∀ (m : ℕ) {f : (Fin m → X) → (Fin m → Ξ) → ℝ≥0∞},
      (∀ x, Measurable (f x)) →
      ∫⁻ y, f (fun k : Fin m ↦ (y (b + k.1 + 1)).1) (fun k : Fin m ↦ (y (b + k.1 + 1)).2)
          ∂(Kernel.traj (trajHistStepKernels M πX πB) b u₀) =
        ∑ x : Fin m → X, ∫⁻ ξ : Fin m → Ξ,
          ENNReal.ofReal (∏ u : Fin m,
            πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ u.1
              (Nat.le_of_lt u.2)) (x u)) * f x ξ
          ∂(Measure.pi (fun _ : Fin m ↦ M.noiseLaw))
  | 0, f, _ => by
    have hconstL : (fun y : Π n : ℕ, trajCoord dS X Ξ n ↦
        f (fun k : Fin 0 ↦ (y (b + k.1 + 1)).1) (fun k : Fin 0 ↦ (y (b + k.1 + 1)).2)) =
        fun _ ↦ f default default := by
      ext1 y
      congr 1 <;> exact Subsingleton.elim _ _
    rw [hconstL, lintegral_const, measure_univ, mul_one, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul]
    have hconstR : (fun ξ : Fin 0 → Ξ ↦ f default ξ) = fun _ ↦ f default default := by
      ext1 ξ
      exact congrArg (f default) (Subsingleton.elim ξ default)
    rw [hconstR, lintegral_const, measure_univ, mul_one]
  | m + 1, f, hf => by
    let κ := trajHistStepKernels M πX πB
    have hsnoc : ∀ y : Π n : ℕ, trajCoord dS X Ξ n,
        f (fun k : Fin (m + 1) ↦ (y (b + k.1 + 1)).1)
          (fun k : Fin (m + 1) ↦ (y (b + k.1 + 1)).2) =
        f (Fin.snoc (fun k : Fin m ↦ (y (b + k.1 + 1)).1) (y (b + m + 1)).1)
          (Fin.snoc (fun k : Fin m ↦ (y (b + k.1 + 1)).2) (y (b + m + 1)).2) := by
      intro y
      congr 1
      · ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [Fin.snoc]
      · ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [Fin.snoc]
    simp_rw [hsnoc]
    let projX : (Π i : Finset.Iic (b + m), trajCoord dS X Ξ i.1) → (Fin m → X) :=
      fun u k ↦ (u ⟨b + k.1 + 1, Finset.mem_Iic.2 (by omega)⟩).1
    let projΞ : (Π i : Finset.Iic (b + m), trajCoord dS X Ξ i.1) → (Fin m → Ξ) :=
      fun u k ↦ (u ⟨b + k.1 + 1, Finset.mem_Iic.2 (by omega)⟩).2
    have hprojX_meas : Measurable projX :=
      Measurable.of_eval fun k ↦
        let idx : Finset.Iic (b + m) := ⟨b + k.1 + 1, Finset.mem_Iic.2 (by omega)⟩
        measurable_fst.comp (measurable_pi_apply idx)
    have hprojΞ_meas : Measurable projΞ :=
      Measurable.of_eval fun k ↦
        let idx : Finset.Iic (b + m) := ⟨b + k.1 + 1, Finset.mem_Iic.2 (by omega)⟩
        measurable_snd.comp (measurable_pi_apply idx)
    have hpair_meas : Measurable
        (fun p : (Π i : Finset.Iic (b + m), trajCoord dS X Ξ i.1) × (X × Ξ) ↦
          f (Fin.snoc (projX p.1) p.2.1) (Fin.snoc (projΞ p.1) p.2.2)) := by
      have huncurry := measurable_uncurry_of_discrete hf
      have harg : Measurable
          (fun p : (Π i : Finset.Iic (b + m), trajCoord dS X Ξ i.1) × (X × Ξ) ↦
            (Fin.snoc (α := fun _ ↦ X) (projX p.1) p.2.1,
              Fin.snoc (α := fun _ ↦ Ξ) (projΞ p.1) p.2.2)) := by
        refine (Measurable.of_eval fun k ↦ ?_).prodMk (Measurable.of_eval fun k ↦ ?_)
        · refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · simpa [Fin.snoc, Function.comp_def] using measurable_fst.comp measurable_snd
          · simpa [Fin.snoc, Function.comp_def] using
              (measurable_pi_apply i).comp (hprojX_meas.comp measurable_fst)
        · refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · simpa [Fin.snoc, Function.comp_def] using measurable_snd.comp measurable_snd
          · simpa [Fin.snoc, Function.comp_def] using
              (measurable_pi_apply i).comp (hprojΞ_meas.comp measurable_fst)
      exact huncurry.comp harg
    have hmap_eq := Kernel.partialTraj_compProd_eq_map_traj (κ := κ)
      (Nat.le_add_right b m) (x₀ := u₀)
    have hstep1 :
        ∫⁻ y, f (Fin.snoc (fun k : Fin m ↦ (y (b + k.1 + 1)).1) (y (b + m + 1)).1)
            (Fin.snoc (fun k : Fin m ↦ (y (b + k.1 + 1)).2) (y (b + m + 1)).2)
          ∂(Kernel.traj κ b u₀) =
        ∫⁻ p, f (Fin.snoc (projX p.1) p.2.1) (Fin.snoc (projΞ p.1) p.2.2)
          ∂((Kernel.partialTraj κ b (b + m) u₀) ⊗ₘ (κ (b + m))) := by
      rw [hmap_eq, lintegral_map hpair_meas]
      · rfl
      · exact (measurable_frestrictLe (b + m)).prodMk (measurable_pi_apply (b + m + 1))
    rw [hstep1, Measure.lintegral_compProd hpair_meas]
    have hinner : ∀ u : Π i : Finset.Iic (b + m), trajCoord dS X Ξ i.1,
        ∫⁻ z, f (Fin.snoc (projX u) z.1) (Fin.snoc (projΞ u) z.2) ∂(κ (b + m) u) =
          ∑ xLast : X, ENNReal.ofReal (πX.prob (trajHistTerminalState M πB u) xLast) *
            ∫⁻ ξLast, f (Fin.snoc (projX u) xLast) (Fin.snoc (projΞ u) ξLast) ∂M.noiseLaw := by
      intro u
      have hf_u : Measurable (fun z : X × Ξ ↦
          f (Fin.snoc (projX u) z.1) (Fin.snoc (projΞ u) z.2)) :=
        hpair_meas.comp (measurable_const.prodMk measurable_id)
      simpa [κ, trajHistStepKernels, Kernel.comap_apply] using
        lintegral_stepActionNoiseKernel M πX (trajHistTerminalState M πB u) hf_u
    simp_rw [hinner]
    rw [← Kernel.traj_map_frestrictLe_apply b (b + m) u₀]
    have hg_meas : ∀ x : Fin m → X, Measurable (fun ξ : Fin m → Ξ ↦
        ∑ xLast : X, ENNReal.ofReal
          (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ m le_rfl) xLast) *
          ∫⁻ ξLast, f (Fin.snoc x xLast) (Fin.snoc ξ ξLast) ∂M.noiseLaw) := by
      intro x
      refine Finset.measurable_sum Finset.univ fun xLast _ ↦ ?_
      have hp : Measurable (fun ξ : Fin m → Ξ ↦
          ENNReal.ofReal
            (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ m le_rfl) xLast)) :=
        ((πX.measurable_prob xLast).comp
          ((measurable_prefixState M πB x m le_rfl).comp
            (measurable_const.prodMk measurable_id))).ennreal_ofReal
      exact hp.mul (measurable_snoc_noise (hf (Fin.snoc x xLast))).lintegral_prod_right'
    have hmap_back :
        ∫⁻ u, (∑ xLast : X, ENNReal.ofReal (πX.prob (trajHistTerminalState M πB u) xLast) *
            ∫⁻ ξLast, f (Fin.snoc (projX u) xLast) (Fin.snoc (projΞ u) ξLast) ∂M.noiseLaw)
          ∂((Kernel.traj κ b u₀).map (frestrictLe (b + m))) =
        ∫⁻ y, (∑ xLast : X, ENNReal.ofReal
            (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀)
              (fun k : Fin m ↦ (y (b + k.1 + 1)).1)
              (fun k : Fin m ↦ (y (b + k.1 + 1)).2) m le_rfl) xLast) *
            ∫⁻ ξLast, f (Fin.snoc (fun k : Fin m ↦ (y (b + k.1 + 1)).1) xLast)
              (Fin.snoc (fun k : Fin m ↦ (y (b + k.1 + 1)).2) ξLast) ∂M.noiseLaw)
          ∂(Kernel.traj κ b u₀) := by
      have hu_meas : Measurable (fun u : Π i : Finset.Iic (b + m), trajCoord dS X Ξ i.1 ↦
          ∑ xLast : X, ENNReal.ofReal (πX.prob (trajHistTerminalState M πB u) xLast) *
            ∫⁻ ξLast, f (Fin.snoc (projX u) xLast) (Fin.snoc (projΞ u) ξLast) ∂M.noiseLaw) := by
        refine Finset.measurable_sum Finset.univ fun xLast _ ↦ ?_
        have hp : Measurable (fun u ↦
            ENNReal.ofReal (πX.prob (trajHistTerminalState M πB u) xLast)) :=
          ((πX.measurable_prob xLast).comp
            (measurable_trajHistTerminalState M πB (b + m))).ennreal_ofReal
        have hup_meas : Measurable
            (fun p : (Π i : Finset.Iic (b + m), trajCoord dS X Ξ i.1) × Ξ ↦
              f (Fin.snoc (projX p.1) xLast) (Fin.snoc (projΞ p.1) p.2)) :=
          hpair_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        exact hp.mul hup_meas.lintegral_prod_right'
      have hcomp1 : Measurable (fun a : Π i : ℕ, trajCoord dS X Ξ i ↦
          ∑ xLast : X,
            ENNReal.ofReal (πX.prob (trajHistTerminalState M πB (frestrictLe (b + m) a)) xLast) *
            ∫⁻ ξLast, f (Fin.snoc (projX (frestrictLe (b + m) a)) xLast)
              (Fin.snoc (projΞ (frestrictLe (b + m) a)) ξLast) ∂M.noiseLaw) :=
        hu_meas.comp (measurable_frestrictLe (b + m))
      have hcomp2 : Measurable (fun y : Π i : ℕ, trajCoord dS X Ξ i ↦
          ∑ xLast : X, ENNReal.ofReal
            (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀)
              (fun k : Fin m ↦ (y (b + k.1 + 1)).1)
              (fun k : Fin m ↦ (y (b + k.1 + 1)).2) m le_rfl) xLast) *
            ∫⁻ ξLast, f (Fin.snoc (fun k : Fin m ↦ (y (b + k.1 + 1)).1) xLast)
              (Fin.snoc (fun k : Fin m ↦ (y (b + k.1 + 1)).2) ξLast) ∂M.noiseLaw) :=
        (measurable_uncurry_of_discrete hg_meas).comp
          ((Measurable.of_eval fun k ↦
            measurable_fst.comp (measurable_pi_apply (b + k.1 + 1))).prodMk
            (Measurable.of_eval fun k ↦
              measurable_snd.comp (measurable_pi_apply (b + k.1 + 1))))
      rw [lintegral_map hu_meas (measurable_frestrictLe (b + m)),
        Kernel.lintegral_traj u₀ hcomp1, Kernel.lintegral_traj u₀ hcomp2]
      refine lintegral_congr fun y ↦ ?_
      let y' := updateFinset y (Finset.Iic b) u₀
      have hy' : frestrictLe b y' = u₀ := by
        ext ⟨i, hi⟩
        simp [y', frestrictLe_apply, updateFinset, hi]
      have hstate : trajHistTerminalState M πB (frestrictLe (b + m) y') =
          prefixState M πB (trajHistTerminalState M πB u₀)
            (fun k : Fin m ↦ (y' (b + k.1 + 1)).1)
            (fun k : Fin m ↦ (y' (b + k.1 + 1)).2) m le_rfl :=
        trajHistTerminalState_step_eq M πB u₀ y' hy' m le_rfl
      simp only [y', hstate, projX, projΞ, frestrictLe_apply]
    rw [hmap_back, lintegral_traj_tail_prefix M πX πB b u₀ m hg_meas]
    have hterm : ∀ (x : Fin m → X) (xLast : X),
        ∫⁻ ξ : Fin m → Ξ,
          ENNReal.ofReal (∏ u : Fin m,
            πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ u.1
              (Nat.le_of_lt u.2)) (x u)) *
          (ENNReal.ofReal
            (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ m le_rfl) xLast) *
            ∫⁻ ξLast, f (Fin.snoc x xLast) (Fin.snoc ξ ξLast) ∂M.noiseLaw)
          ∂(Measure.pi (fun _ : Fin m ↦ M.noiseLaw)) =
        ∫⁻ ξ' : Fin (m + 1) → Ξ,
          ENNReal.ofReal (∏ u : Fin (m + 1),
            πX.prob (prefixState M πB (trajHistTerminalState M πB u₀)
              (Fin.snoc (α := fun _ ↦ X) x xLast) ξ' u.1 (Nat.le_of_lt u.2))
              (Fin.snoc (α := fun _ ↦ X) x xLast u)) *
          f (Fin.snoc (α := fun _ ↦ X) x xLast) ξ'
          ∂(Measure.pi (fun _ : Fin (m + 1) ↦ M.noiseLaw)) := by
      intro x xLast
      let x' : Fin (m + 1) → X := Fin.snoc x xLast
      let w' : (Fin (m + 1) → Ξ) → ℝ≥0∞ := fun ξ' ↦
        ENNReal.ofReal (∏ u : Fin (m + 1),
          πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x' ξ' u.1
            (Nat.le_of_lt u.2)) (x' u)) * f x' ξ'
      have hw'_meas : Measurable w' := by
        refine (Measurable.ennreal_ofReal ?_).mul (hf x')
        refine Finset.measurable_prod Finset.univ fun u _ ↦ ?_
        exact (πX.measurable_prob (x' u)).comp
          ((measurable_prefixState M πB x' u.1 (Nat.le_of_lt u.2)).comp
            (measurable_const.prodMk measurable_id))
      have hprod_eq : ∀ (ξ : Fin m → Ξ) (ξLast : Ξ),
          ENNReal.ofReal (∏ u : Fin m,
            πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ u.1
              (Nat.le_of_lt u.2)) (x u)) *
          ENNReal.ofReal
            (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ m le_rfl) xLast) =
          ENNReal.ofReal (∏ u : Fin (m + 1),
            πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x' (Fin.snoc ξ ξLast) u.1
              (Nat.le_of_lt u.2)) (x' u)) := by
        intro ξ ξLast
        rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun u _ ↦ πX.prob_nonneg _ _)]
        congr 1
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun u _ ↦ ?_
          have hps := prefixState_snoc_le M πB (trajHistTerminalState M πB u₀) x xLast ξ ξLast u.1
            (Nat.le_of_lt u.2)
          have hx_u : x' u.castSucc = x u := by simp [x']
          simp only [Fin.val_castSucc, x'] at hps hx_u ⊢
          rw [hps, hx_u]
        · have hps := prefixState_snoc_le M πB (trajHistTerminalState M πB u₀) x xLast ξ ξLast m
            le_rfl
          have hx_last : x' (Fin.last m) = xLast := by simp [x']
          simp only [Fin.val_last, x'] at hps hx_last ⊢
          rw [hps, hx_last]
      have hpull : ∀ ξ : Fin m → Ξ,
          ENNReal.ofReal (∏ u : Fin m,
            πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ u.1
              (Nat.le_of_lt u.2)) (x u)) *
          (ENNReal.ofReal
            (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ m le_rfl) xLast) *
            ∫⁻ ξLast, f (Fin.snoc x xLast) (Fin.snoc ξ ξLast) ∂M.noiseLaw) =
          ∫⁻ ξLast, w' (Fin.snoc ξ ξLast) ∂M.noiseLaw := by
        intro ξ
        have hf_last_meas :
            Measurable (fun ξLast : Ξ ↦ f x' (Fin.snoc (α := fun _ ↦ Ξ) ξ ξLast)) :=
          (measurable_snoc_noise (hf x')).comp (measurable_const.prodMk measurable_id)
        change _ * (_ * ∫⁻ ξLast, f x' (Fin.snoc (α := fun _ ↦ Ξ) ξ ξLast) ∂M.noiseLaw) = _
        rw [← mul_assoc, ← lintegral_const_mul _ hf_last_meas]
        refine lintegral_congr fun ξLast ↦ ?_
        dsimp only [w']
        rw [hprod_eq ξ ξLast]
      simp_rw [hpull]
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ξ) (Fin.last m)).symm
      have hmp : MeasurePreserving e
          (M.noiseLaw.prod (Measure.pi (fun _ : Fin m ↦ M.noiseLaw)))
          (Measure.pi (fun _ : Fin (m + 1) ↦ M.noiseLaw)) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ M.noiseLaw) (Fin.last m)).symm
      have he_eq : ∀ (ξ : Fin m → Ξ) (ξLast : Ξ), e (ξLast, ξ) = Fin.snoc ξ ξLast := by
        intro ξ ξLast
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [e, MeasurableEquiv.piFinSuccAbove]
        · simp [e, MeasurableEquiv.piFinSuccAbove]
      simp_rw [← he_eq]
      change (∫⁻ ξ : Fin m → Ξ, ∫⁻ ξLast : Ξ, (w' ∘ e) (ξLast, ξ) ∂M.noiseLaw
          ∂Measure.pi (fun _ : Fin m ↦ M.noiseLaw)) = _
      rw [← MeasureTheory.lintegral_prod_symm (w' ∘ e) (hw'_meas.comp e.measurable).aemeasurable,
        ← hmp.lintegral_comp_emb e.measurableEmbedding w']
      rfl
    calc
      ∑ x : Fin m → X, ∫⁻ ξ : Fin m → Ξ,
          ENNReal.ofReal (∏ u : Fin m,
            πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ u.1
              (Nat.le_of_lt u.2)) (x u)) *
          (∑ xLast : X, ENNReal.ofReal
            (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ m le_rfl) xLast) *
            ∫⁻ ξLast, f (Fin.snoc x xLast) (Fin.snoc ξ ξLast) ∂M.noiseLaw)
          ∂(Measure.pi (fun _ : Fin m ↦ M.noiseLaw))
      _ = ∑ x : Fin m → X, ∑ xLast : X,
          ∫⁻ ξ' : Fin (m + 1) → Ξ,
            ENNReal.ofReal (∏ u : Fin (m + 1),
              πX.prob (prefixState M πB (trajHistTerminalState M πB u₀)
                (Fin.snoc (α := fun _ ↦ X) x xLast) ξ' u.1 (Nat.le_of_lt u.2))
                (Fin.snoc (α := fun _ ↦ X) x xLast u)) *
            f (Fin.snoc (α := fun _ ↦ X) x xLast) ξ'
            ∂(Measure.pi (fun _ : Fin (m + 1) ↦ M.noiseLaw)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [Finset.mul_sum]
        have hsum_meas : ∀ xLast : X, Measurable (fun ξ : Fin m → Ξ ↦
            ENNReal.ofReal (∏ u : Fin m,
              πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ u.1
                (Nat.le_of_lt u.2)) (x u)) *
            (ENNReal.ofReal
              (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ m le_rfl) xLast) *
              ∫⁻ ξLast, f (Fin.snoc x xLast) (Fin.snoc ξ ξLast) ∂M.noiseLaw)) := by
          intro xLast
          have hw : Measurable (fun ξ : Fin m → Ξ ↦
              ENNReal.ofReal (∏ u : Fin m,
                πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ u.1
                  (Nat.le_of_lt u.2)) (x u))) :=
            (Finset.measurable_prod Finset.univ fun u _ ↦
              (πX.measurable_prob (x u)).comp
                ((measurable_prefixState M πB x u.1 (Nat.le_of_lt u.2)).comp
                  (measurable_const.prodMk measurable_id))).ennreal_ofReal
          have hp : Measurable (fun ξ : Fin m → Ξ ↦
              ENNReal.ofReal
                (πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x ξ m le_rfl) xLast)) :=
            ((πX.measurable_prob xLast).comp
              ((measurable_prefixState M πB x m le_rfl).comp
                (measurable_const.prodMk measurable_id))).ennreal_ofReal
          exact hw.mul
            (hp.mul (measurable_snoc_noise (hf (Fin.snoc x xLast))).lintegral_prod_right')
        rw [MeasureTheory.lintegral_finsetSum _ fun xLast _ ↦ hsum_meas xLast]
        exact Finset.sum_congr rfl fun xLast _ ↦ hterm x xLast
      _ = _ := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type']
        exact Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ X))
          (fun x' : Fin (m + 1) → X ↦ ∫⁻ ξ' : Fin (m + 1) → Ξ,
            ENNReal.ofReal (∏ u : Fin (m + 1),
              πX.prob (prefixState M πB (trajHistTerminalState M πB u₀) x' ξ' u.1
                (Nat.le_of_lt u.2)) (x' u)) * f x' ξ'
            ∂(Measure.pi (fun _ : Fin (m + 1) ↦ M.noiseLaw)))

/-- Lebesgue finite-prefix integral formula for `hybridTrajMeasure`: any nonnegative measurable
observable of $(x_{0:t-1}, \xi_{0:t-1})$ integrates against the product noise law weighted by the
trajectory discrete likelihood $\prod_{u=0}^{t-1} \pi^{\mathcal{X}}(x_u \mid s_u)$. -/
theorem lintegral_hybridTrajMeasure_prefix {dS p : ℕ} {X Ξ : Type*}
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (πX : DiscretePolicy dS X) (πB : ContPolicy dS p X)
    (s₀ : EuclideanSpace ℝ (Fin dS)) (t : ℕ)
    {f : (Fin t → X) → (Fin t → Ξ) → ℝ≥0∞} (hf : ∀ x, Measurable (f x)) :
    ∫⁻ ω, f (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2)
        ∂(hybridTrajMeasure M πX πB s₀) =
      ∑ x : Fin t → X, ∫⁻ ξ : Fin t → Ξ,
        ENNReal.ofReal (∏ u : Fin t,
          πX.prob (prefixState M πB s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) * f x ξ
        ∂(Measure.pi (fun _ : Fin t ↦ M.noiseLaw)) := by
  let u₀ := trajInitCoord dS X Ξ s₀
  have hu₀ : trajHistTerminalState M πB u₀ = s₀ := by
    simp [trajHistTerminalState, u₀]
  have hmeas : Measurable (fun ω : ℕ → X × Ξ ↦
      f (fun k : Fin t ↦ (ω k.1).1) (fun k : Fin t ↦ (ω k.1).2)) := by
    have harg : Measurable (fun ω : ℕ → X × Ξ ↦
        (fun k : Fin t ↦ (ω k.1).1, fun k : Fin t ↦ (ω k.1).2)) :=
      (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k.1)).prodMk
        (Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k.1))
    exact (measurable_uncurry_of_discrete hf).comp harg
  rw [hybridTrajMeasure_def, hybridTrajKernel, Kernel.map_apply _ measurable_trajTailProj,
    Kernel.comap_apply, lintegral_map hmeas measurable_trajTailProj]
  have h_eq : ∀ a : Π n : ℕ, trajCoord dS X Ξ n,
      f (fun k : Fin t ↦ (trajTailProj a k.1).1) (fun k : Fin t ↦ (trajTailProj a k.1).2) =
        f (fun k : Fin t ↦ (a (0 + k.1 + 1)).1) (fun k : Fin t ↦ (a (0 + k.1 + 1)).2) := by
    intro a
    have hstep : ∀ m : ℕ, trajTailProj a m = a (0 + m + 1) :=
      fun m ↦ congrArg (trajTailProj a) (Nat.zero_add m).symm
    simp_rw [hstep]
  simp_rw [h_eq]
  simpa only [hu₀] using lintegral_traj_tail_prefix M πX πB 0 u₀ t hf

end Papers.arxiv_2605_14297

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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Foundations for Infinite-Horizon Joint Chance-Constrained Stochastic Optimal Control

Core problem data, standing assumptions, controlled Ionescu–Tulcea trajectory laws, admissible
history-dependent policies, and objective/risk/feasibility functionals for discounted
infinite-horizon stochastic optimal control problems with joint chance constraints.

## Main declarations

- **Problem & assumptions**: `ChanceConstrainedOCP`, `IsDiscountedRiskOCP`, `IsContinuousOCP`,
  `IsBoundedStageCost`, `stageCostBound`, `BoundaryZeroMeasure`.
- **Controlled trajectory kernels**: `controlledHist`, `controlledStepKernel`.
- **Original problem**: `OrigHist`, `OrigPolicy`, `OrigPolicy.deterministic`,
  `OrigPolicy.IsDeterministic`, `OrigPolicy.IsMarkov`, `OrigTraj`, `origStepKernel`,
  `origInitMeasure`, `origTrajLaw`, `origCostₑ`, `origCost`, `origRisk`, `origSafeProb`,
  `origFeasiblePolicies`, `origFeasibleSet`, `origValₑ`, `origVal`.

## Source correspondence

`root.tex`: `\label{sec:problem_formulation}`,
`\label{subsec:preliminaries}`, `\label{eq:sys}`, `\label{subsec:statement}`, `\label{cc_ocp}`,
`\label{ass:cont}`, `\label{sec:inner_prob}`, `\label{ass:bounded_cost}`, `\label{ass:0_measure}`.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

/-! ### 1. Optimal Control Problem Specification and Basic Properties -/

/-- Discrete-time stochastic optimal control problem on $\mathbb{R}^n$ with inputs in
$\mathbb{R}^m$ and disturbances in $\mathbb{R}^q$. -/
@[ext] structure ChanceConstrainedOCP (n m q : ℕ) where
  /-- State transition map $f : \mathbb{R}^n \times \mathbb{R}^m \times \mathbb{R}^q \to
  \mathbb{R}^n$. -/
  dynamics : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin n)
  /-- Stage cost $\ell : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$. -/
  stageCost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Time-invariant probability law of the exogenous disturbance $d_t$. -/
  distLaw : ProbabilityMeasure (EuclideanSpace ℝ (Fin q))
  /-- Disturbance domain $\Delta \subseteq \mathbb{R}^q$. -/
  distDomain : Set (EuclideanSpace ℝ (Fin q))
  /-- Safe state constraint set $\mathcal{X} \subseteq \mathbb{R}^n$. -/
  safeSet : Set (EuclideanSpace ℝ (Fin n))
  /-- Admissible control input set $\mathcal{U} \subseteq \mathbb{R}^m$. -/
  inputSet : Set (EuclideanSpace ℝ (Fin m))
  /-- Discount factor $\gamma$. -/
  gamma : ℝ
  /-- Joint chance-constraint risk tolerance $\varepsilon$. -/
  eps : ℝ

/-- Basic measurability, nonnegativity, and parameter ranges for `ChanceConstrainedOCP`. -/
class IsDiscountedRiskOCP {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) : Prop where
  /-- Strict positivity $0 < \gamma$. -/
  gamma_pos : 0 < ocp.gamma
  /-- Strict sub-unit discount $\gamma < 1$. -/
  gamma_lt_one : ocp.gamma < 1
  /-- Nonnegativity $0 \le \varepsilon$. -/
  eps_nonneg : 0 ≤ ocp.eps
  /-- Strict sub-unit risk $\varepsilon < 1$. -/
  eps_lt_one : ocp.eps < 1
  /-- Nonnegativity of stage cost $\ell \ge 0$. -/
  stageCost_nonneg : ∀ x u, 0 ≤ ocp.stageCost x u
  /-- Joint Borel measurability of `dynamics`. -/
  measurable_dynamics : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦ ocp.dynamics p.1 p.2.1 p.2.2)
  /-- Joint Borel measurability of `stageCost`. -/
  measurable_stageCost : Measurable (Function.uncurry ocp.stageCost)
  /-- Borel measurability of `safeSet`. -/
  measurableSet_safeSet : MeasurableSet ocp.safeSet
  /-- Borel measurability of `inputSet`. -/
  measurableSet_inputSet : MeasurableSet ocp.inputSet
  /-- Borel measurability of `distDomain`. -/
  measurableSet_distDomain : MeasurableSet ocp.distDomain
  /-- Disturbance law is supported on `distDomain`. -/
  distLaw_compl_distDomain :
    (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))) ocp.distDomainᶜ = 0

section DiscountedRiskLemmas
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

lemma IsDiscountedRiskOCP.gamma_nonneg : 0 ≤ ocp.gamma :=
  (IsDiscountedRiskOCP.gamma_pos (ocp := ocp)).le

lemma IsDiscountedRiskOCP.gamma_le_one : ocp.gamma ≤ 1 :=
  (IsDiscountedRiskOCP.gamma_lt_one (ocp := ocp)).le

lemma IsDiscountedRiskOCP.one_sub_gamma_pos : 0 < 1 - ocp.gamma :=
  sub_pos.mpr (IsDiscountedRiskOCP.gamma_lt_one (ocp := ocp))

lemma IsDiscountedRiskOCP.one_sub_gamma_ne_zero : 1 - ocp.gamma ≠ 0 :=
  (IsDiscountedRiskOCP.one_sub_gamma_pos ocp).ne'

lemma IsDiscountedRiskOCP.one_sub_eps_pos : 0 < 1 - ocp.eps :=
  sub_pos.mpr (IsDiscountedRiskOCP.eps_lt_one (ocp := ocp))

lemma IsDiscountedRiskOCP.ae_mem_distDomain :
    ∀ᵐ d ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))), d ∈ ocp.distDomain :=
  ae_iff.mpr (IsDiscountedRiskOCP.distLaw_compl_distDomain (ocp := ocp))

@[fun_prop] lemma IsDiscountedRiskOCP.measurable_dynamics_comp {α : Type*} [MeasurableSpace α]
    {fx : α → EuclideanSpace ℝ (Fin n)} {fu : α → EuclideanSpace ℝ (Fin m)}
    {fd : α → EuclideanSpace ℝ (Fin q)} (hfx : Measurable fx) (hfu : Measurable fu)
    (hfd : Measurable fd) : Measurable (fun a ↦ ocp.dynamics (fx a) (fu a) (fd a)) :=
  (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)).comp (hfx.prodMk (hfu.prodMk hfd))

end DiscountedRiskLemmas

/-! ### 2. Shared Controlled Ionescu–Tulcea Trajectory Infrastructure -/

section SharedControlledTraj
variable {S : Type*} [MeasurableSpace S] {m q : ℕ}

/-- Pack a trajectory prefix on `Finset.Iic t` and next state into `(Fin (t + 1) → ...) × S`. -/
def controlledHist (t : ℕ) (ωPre : Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m))
    (sNext : S) : (Fin (t + 1) → S × EuclideanSpace ℝ (Fin m)) × S :=
  (fun i : Fin (t + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩, sNext)

omit [MeasurableSpace S] in
lemma controlledHist_def (t : ℕ) (ωPre : Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m))
    (sNext : S) : controlledHist t ωPre sNext =
      (fun i : Fin (t + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩, sNext) := by
  unfold controlledHist; rfl

@[fun_prop] lemma measurable_controlledHist (t : ℕ) :
    Measurable (Function.uncurry (controlledHist (S := S) (m := m) t)) :=
  Measurable.prodMk (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst)
    measurable_snd

/-- One-step controlled transition kernel from prefix `Finset.Iic t` to `S × ℝ^m`. -/
noncomputable def controlledStepKernel
    (step : S → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin q) → S)
    (distLaw : ProbabilityMeasure (EuclideanSpace ℝ (Fin q)))
    (κ : ∀ t : ℕ, Kernel ((Fin t → S × EuclideanSpace ℝ (Fin m)) × S) (EuclideanSpace ℝ (Fin m)))
    (t : ℕ) :
    Kernel (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m)) (S × EuclideanSpace ℝ (Fin m)) :=
  ((Kernel.id ×ₖ Kernel.const _ (distLaw : Measure (EuclideanSpace ℝ (Fin q)))).map
    (fun p ↦ step (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
      (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.2)) ⊗ₖ
    ((κ (t + 1)).comap (Function.uncurry (controlledHist t)) (measurable_controlledHist t))

lemma controlledStepKernel_def
    (step : S → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin q) → S)
    (distLaw : ProbabilityMeasure (EuclideanSpace ℝ (Fin q)))
    (κ : ∀ t : ℕ, Kernel ((Fin t → S × EuclideanSpace ℝ (Fin m)) × S) (EuclideanSpace ℝ (Fin m)))
    (t : ℕ) : controlledStepKernel step distLaw κ t =
      ((Kernel.id ×ₖ Kernel.const _ (distLaw : Measure (EuclideanSpace ℝ (Fin q)))).map
        (fun p ↦ step (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.2)) ⊗ₖ
        ((κ (t + 1)).comap (Function.uncurry (controlledHist t))
          (measurable_controlledHist t)) := by
  unfold controlledStepKernel; rfl

section StepKernelHelpers
variable {step : S → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin q) → S}
  {distLaw : ProbabilityMeasure (EuclideanSpace ℝ (Fin q))}
  {κ : ∀ t : ℕ, Kernel ((Fin t → S × EuclideanSpace ℝ (Fin m)) × S) (EuclideanSpace ℝ (Fin m))}

private lemma measurable_stepPrefix
    (hstep : Measurable (fun p : S × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      step p.1 p.2.1 p.2.2)) (t : ℕ) :
    Measurable (fun p : (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin q) ↦
      step (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1 (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.2) :=
  hstep.comp ((measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
    ((measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk measurable_snd))

private lemma isMarkovKernel_map_step
    (hstep : Measurable (fun p : S × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      step p.1 p.2.1 p.2.2)) (t : ℕ) :
    IsMarkovKernel ((Kernel.id ×ₖ Kernel.const _ (distLaw : Measure _)).map
      (fun p : (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin q) ↦
        step (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1 (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.2)) :=
  Kernel.IsMarkovKernel.map _ (measurable_stepPrefix hstep t)

lemma isMarkovKernel_controlledStepKernel
    (hstep : Measurable (fun p : S × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      step p.1 p.2.1 p.2.2)) [∀ t, IsMarkovKernel (κ t)] (t : ℕ) :
    IsMarkovKernel (controlledStepKernel step distLaw κ t) := by
  have := isMarkovKernel_map_step (distLaw := distLaw) hstep t
  rw [controlledStepKernel_def]; infer_instance

lemma lintegral_controlledStepKernel
    (hstep : Measurable (fun p : S × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      step p.1 p.2.1 p.2.2)) [∀ t, IsMarkovKernel (κ t)] (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m))
    {f : S × EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(controlledStepKernel step distLaw κ t ωPre) =
      ∫⁻ d, ∫⁻ u', f (step (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
        ∂(κ (t + 1) (controlledHist t ωPre (step (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d)))
        ∂(distLaw : Measure (EuclideanSpace ℝ (Fin q))) := by
  have hm2 := measurable_stepPrefix hstep t
  have := isMarkovKernel_map_step (distLaw := distLaw) hstep t
  have hm1 : Measurable (fun s' : S ↦ ∫⁻ u', f (s', u') ∂((κ (t + 1)).comap
      (Function.uncurry (controlledHist t)) (measurable_controlledHist t) (ωPre, s'))) :=
    (Measurable.lintegral_kernel_prod_right'
      (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).comp
      measurable_prodMk_left
  rw [controlledStepKernel_def, Kernel.lintegral_compProd _ _ _ hf,
    Kernel.lintegral_map _ hm2 _ hm1,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  simpa only [Kernel.comap_apply, Function.uncurry_apply_pair, Function.comp_apply] using
    lintegral_map (hm1.comp hm2) measurable_prodMk_left

lemma integral_controlledStepKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hstep : Measurable (fun p : S × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      step p.1 p.2.1 p.2.2)) [∀ t, IsMarkovKernel (κ t)] (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m)) {f : S × EuclideanSpace ℝ (Fin m) → E}
    (hf : Integrable f (controlledStepKernel step distLaw κ t ωPre)) :
    ∫ p, f p ∂(controlledStepKernel step distLaw κ t ωPre) =
      ∫ d, ∫ u', f (step (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
        ∂(κ (t + 1) (controlledHist t ωPre (step (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d)))
        ∂(distLaw : Measure (EuclideanSpace ℝ (Fin q))) := by
  have hm2 := measurable_stepPrefix hstep t
  have := isMarkovKernel_map_step (distLaw := distLaw) hstep t
  rw [controlledStepKernel_def] at hf ⊢
  have hcomp := ProbabilityTheory.integral_compProd hf
  simp only [Kernel.comap_apply, Function.uncurry_apply_pair] at hcomp
  have hm1 : AEStronglyMeasurable (fun s' ↦
      ∫ u', f (s', u') ∂(κ (t + 1) (controlledHist t ωPre s')))
      (((Kernel.id ×ₖ Kernel.const _ (distLaw : Measure _)).map
        (fun p ↦ step (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.2)) ωPre) := by
    simpa [Kernel.comap_apply, Function.uncurry_apply_pair] using
      hf.aestronglyMeasurable.integral_kernel_compProd
  rw [Kernel.map_apply _ hm2] at hm1
  have hmeq : (Kernel.id ×ₖ Kernel.const (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m))
      (distLaw : Measure (EuclideanSpace ℝ (Fin q)))) ωPre =
      (distLaw : Measure (EuclideanSpace ℝ (Fin q))).map (Prod.mk ωPre) := by
    rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [hcomp, Kernel.map_apply _ hm2, integral_map hm2.aemeasurable hm1, hmeq]
  exact integral_map measurable_prodMk_left.aemeasurable (hmeq ▸ hm1.comp_measurable hm2)

end StepKernelHelpers

lemma trajMeasure_map_zero (μ₀ : Measure S)
    (stepκ : (t : ℕ) → Kernel (Π _ : Finset.Iic t, S) S) [∀ t, IsMarkovKernel (stepκ t)] :
    (Kernel.trajMeasure (X := fun _ ↦ S) μ₀ stepκ).map (fun ω ↦ ω 0) = μ₀ := by
  have hz : (Kernel.trajMeasure (X := fun _ ↦ S) μ₀ stepκ).map (frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S)).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
      Measure.comp_eq_comp_const_apply, Kernel.id_comp, Kernel.const_apply]
  have hm : Measurable (fun x : (i : Finset.Iic 0) → S ↦ x ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
    measurable_pi_apply _
  change (Kernel.trajMeasure (X := fun _ ↦ S) μ₀ stepκ).map
    ((fun x : (i : Finset.Iic 0) → S ↦ x ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘ frestrictLe 0) = μ₀
  rw [← Measure.map_map hm (measurable_frestrictLe 0), hz, Measure.map_map hm (by fun_prop)]
  convert Measure.map_id; ext p; rfl

lemma trajMeasure_map_zero_fst (s₀ : S) (μ₁ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure μ₁] (stepκ : (t : ℕ) →
      Kernel (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m)) (S × EuclideanSpace ℝ (Fin m)))
    [∀ t, IsMarkovKernel (stepκ t)] :
    (Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m))
        ((Measure.dirac s₀).prod μ₁) stepκ).map (fun ω ↦ (ω 0).1) = Measure.dirac s₀ := by
  change (Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m))
    ((Measure.dirac s₀).prod μ₁) stepκ).map (Prod.fst ∘ (fun ω ↦ ω 0)) = Measure.dirac s₀
  rw [← Measure.map_map measurable_fst (measurable_pi_apply 0), trajMeasure_map_zero,
    ← Measure.fst, Measure.fst_prod]

lemma trajMeasure_ae_first_state [MeasurableSingletonClass S] (s₀ : S)
    (μ₁ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ₁]
    (stepκ : (t : ℕ) → Kernel (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m))
      (S × EuclideanSpace ℝ (Fin m))) [∀ t, IsMarkovKernel (stepκ t)] :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m))
      ((Measure.dirac s₀).prod μ₁) stepκ), (ω 0).1 = s₀ := by
  have hm0 : Measurable (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦ (ω 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  refine ae_iff.mpr ?_
  change (Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m))
    ((Measure.dirac s₀).prod μ₁) stepκ) ((fun ω ↦ (ω 0).1) ⁻¹' {s₀}ᶜ) = 0
  rw [← Measure.map_apply hm0 (measurableSet_singleton s₀).compl, trajMeasure_map_zero_fst,
    Measure.dirac_apply]; simp

lemma trajMeasure_ae_inputSet (s₀ : S)
    {step : S → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin q) → S}
    (distLaw : ProbabilityMeasure (EuclideanSpace ℝ (Fin q)))
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : MeasurableSet U)
    (κ : ∀ t : ℕ, Kernel ((Fin t → S × EuclideanSpace ℝ (Fin m)) × S) (EuclideanSpace ℝ (Fin m)))
    [∀ t, IsMarkovKernel (κ t)] (hκU : ∀ t h, (κ t h) Uᶜ = 0)
    (hmk : ∀ t, IsMarkovKernel (controlledStepKernel step distLaw κ t)) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m))
        ((Measure.dirac s₀).prod (κ 0 (Fin.elim0, s₀)))
        (controlledStepKernel step distLaw κ)), ∀ t, (ω t).2 ∈ U := by
  rw [ae_all_iff]; intro t; cases t with
  | zero =>
    have hm0 : Measurable (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦ (ω 0).2) :=
      measurable_snd.comp (measurable_pi_apply 0)
    refine ae_iff.mpr ?_
    change (Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m))
      ((Measure.dirac s₀).prod (κ 0 (Fin.elim0, s₀)))
      (controlledStepKernel step distLaw κ)) ((fun ω ↦ (ω 0).2) ⁻¹' Uᶜ) = 0
    have hcomp : (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦ (ω 0).2) =
        Prod.snd ∘ (fun ω ↦ ω 0) := rfl
    rw [← Measure.map_apply hm0 hU.compl, hcomp,
      ← Measure.map_map measurable_snd (measurable_pi_apply 0), trajMeasure_map_zero,
      ← Measure.snd, Measure.snd_prod, hκU 0 (Fin.elim0, s₀)]
  | succ k =>
    have hs : MeasurableSet (Set.univ ×ˢ (Set.univ ×ˢ Uᶜ) :
        Set ((Π _ : Finset.Iic k, S × EuclideanSpace ℝ (Fin m)) ×
          (S × EuclideanSpace ℝ (Fin m)))) :=
      MeasurableSet.univ.prod (MeasurableSet.univ.prod hU.compl)
    have hpre : {ω : ℕ → S × EuclideanSpace ℝ (Fin m) | (ω (k + 1)).2 ∉ U} =
        (fun ω ↦ (frestrictLe k ω, ω (k + 1))) ⁻¹' (Set.univ ×ˢ (Set.univ ×ˢ Uᶜ)) := by
      ext ω; simp
    refine ae_iff.mpr ?_
    rw [hpre, ← Measure.map_apply ((measurable_frestrictLe k).prodMk (measurable_pi_apply _)) hs,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod MeasurableSet.univ (MeasurableSet.univ.prod hU.compl),
      setLIntegral_univ]
    refine (lintegral_eq_zero_iff (Kernel.measurable_coe _
      (MeasurableSet.univ.prod hU.compl))).mpr ?_
    filter_upwards with ωPre
    rw [controlledStepKernel_def, Kernel.compProd_apply_prod MeasurableSet.univ hU.compl,
      setLIntegral_univ]
    refine (lintegral_eq_zero_iff
      ((Kernel.measurable_coe _ hU.compl).comp measurable_prodMk_left)).mpr ?_
    filter_upwards with s'; simp [Kernel.comap_apply, hκU]

lemma trajMeasure_integral_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₀ : Measure (S × EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ₀]
    (stepκ : (t : ℕ) → Kernel (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m))
      (S × EuclideanSpace ℝ (Fin m))) [∀ t, IsMarkovKernel (stepκ t)] (t : ℕ)
    {g : (Π _ : Finset.Iic t, S × EuclideanSpace ℝ (Fin m)) → S × EuclideanSpace ℝ (Fin m) → E}
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hg : Integrable (fun ω ↦ g (frestrictLe t ω) (ω (t + 1)))
      (Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m)) μ₀ stepκ)) :
    ∫ ω, g (frestrictLe t ω) (ω (t + 1))
        ∂(Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m)) μ₀ stepκ) =
      ∫ ωPre, ∫ p, g ωPre p ∂(stepκ t ωPre)
        ∂((Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m)) μ₀ stepκ).map
          (frestrictLe t)) := by
  have hm : Measurable (fun ω : ℕ → S × EuclideanSpace ℝ (Fin m) ↦ (frestrictLe t ω, ω (t + 1))) :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have hint := (integrable_map_measure hg_sm.aestronglyMeasurable hm.aemeasurable).mpr hg
  have h1 : ∫ ω, g (frestrictLe t ω) (ω (t + 1))
        ∂(Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m)) μ₀ stepκ) =
      ∫ p, Function.uncurry g p
        ∂((Kernel.trajMeasure (X := fun _ ↦ S × EuclideanSpace ℝ (Fin m)) μ₀ stepκ).map
          (fun ω ↦ (frestrictLe t ω, ω (t + 1)))) :=
    (integral_map hm.aemeasurable hg_sm.aestronglyMeasurable).symm
  rw [h1, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at *
  exact Measure.integral_compProd hint

end SharedControlledTraj

/-! ### 3. Original Histories, Policies, and Trajectory Law -/

/-- History up to time step $t$ in the original state-input space. -/
abbrev OrigHist (n m t : ℕ) : Type :=
  (Fin t → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n)

/-- Admissible history-dependent stochastic policy $\pi = \{\mu_t\}_{t=0}^\infty$ on $U$. -/
@[ext]
structure OrigPolicy (n m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) where
  /-- Stochastic control kernel $\mu_t(\cdot \mid h_t)$ at time step $t$. -/
  kernel : ∀ t : ℕ, Kernel (OrigHist n m t) (EuclideanSpace ℝ (Fin m))
  /-- Each policy kernel is a Markov kernel. -/
  isMarkovKernel : ∀ t, IsMarkovKernel (kernel t)
  /-- Each policy kernel is supported on $U$ (assigns measure zero to $U^c$). -/
  supported_on_inputSet : ∀ t h, (kernel t h) Uᶜ = 0

namespace OrigPolicy
variable {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}

instance (π : OrigPolicy n m U) (t : ℕ) : IsMarkovKernel (π.kernel t) := π.isMarkovKernel t

lemma ae_mem_inputSet (π : OrigPolicy n m U) (t : ℕ) (h : OrigHist n m t) :
    ∀ᵐ u ∂(π.kernel t h), u ∈ U := ae_iff.mpr (π.supported_on_inputSet t h)

lemma inputSet_nonempty (π : OrigPolicy n m U) : U.Nonempty := by
  by_contra hU; rw [Set.not_nonempty_iff_eq_empty] at hU; subst hU
  have h1 : (π.kernel 0 (Fin.elim0, 0)) Set.univ = 1 := measure_univ
  have h0 : (π.kernel 0 (Fin.elim0, 0)) (∅ : Set (EuclideanSpace ℝ (Fin m)))ᶜ = 0 :=
    π.supported_on_inputSet 0 (Fin.elim0, 0)
  rw [Set.compl_empty, h1] at h0; exact one_ne_zero h0

/-- Predicate stating that an `OrigPolicy` is deterministic. -/
def IsDeterministic (π : OrigPolicy n m U) : Prop :=
  ∀ t (h : OrigHist n m t), ∃ u ∈ U, π.kernel t h = Measure.dirac u

@[simp, grind =] lemma isDeterministic_iff (π : OrigPolicy n m U) :
    π.IsDeterministic ↔ ∀ t (h : OrigHist n m t), ∃ u ∈ U, π.kernel t h = Measure.dirac u := Iff.rfl

/-- Predicate stating that an `OrigPolicy` is Markovian. -/
def IsMarkov (π : OrigPolicy n m U) : Prop :=
  ∀ t (h₁ h₂ : OrigHist n m t), h₁.2 = h₂.2 → π.kernel t h₁ = π.kernel t h₂

@[simp, grind =] lemma isMarkov_iff (π : OrigPolicy n m U) :
    π.IsMarkov ↔ ∀ t (h₁ h₂ : OrigHist n m t), h₁.2 = h₂.2 → π.kernel t h₁ = π.kernel t h₂ :=
  Iff.rfl

section Det
variable (μ : ∀ t, OrigHist n m t → EuclideanSpace ℝ (Fin m))
  (hμ : ∀ t, Measurable (μ t)) (hU : ∀ t h, μ t h ∈ U)

/-- Deterministic policy generated by measurable maps $\mu_t : \mathcal{H}_t \to U$. -/
noncomputable def deterministic : OrigPolicy n m U where
  kernel t := Kernel.deterministic (μ t) (hμ t)
  isMarkovKernel _ := inferInstance
  supported_on_inputSet t h := by
    rw [Kernel.deterministic_apply, Measure.dirac_apply]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hU t h)) 1

@[simp, grind =] lemma deterministic_kernel_apply (t : ℕ) (h : OrigHist n m t) :
    (deterministic μ hμ hU).kernel t h = Measure.dirac (μ t h) := by
  unfold deterministic; rfl

lemma isDeterministic_deterministic :
    (deterministic μ hμ hU).IsDeterministic := fun t h ↦ ⟨μ t h, hU t h, rfl⟩

end Det
end OrigPolicy

/-- Infinite state-action trajectory $\omega : \mathbb{N} \to \mathbb{R}^n \times \mathbb{R}^m$. -/
abbrev OrigTraj (n m : ℕ) : Type := ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)

/-- Pack a prefix trajectory on `Finset.Iic t` and next state $x_{t+1}$ into `OrigHist`. -/
def origHistOfPrefix {n m : ℕ} (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) : OrigHist n m (t + 1) := controlledHist t ωPre xNext

lemma origHistOfPrefix_def {n m : ℕ} (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) : origHistOfPrefix t ωPre xNext =
      (fun i : Fin (t + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩, xNext) := by
  unfold origHistOfPrefix; exact controlledHist_def t ωPre xNext

@[fun_prop] lemma measurable_origHistOfPrefix {n m : ℕ} (t : ℕ) :
    Measurable (Function.uncurry (origHistOfPrefix (n := n) (m := m) t)) :=
  measurable_controlledHist t

section OrigTrajDefs
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)

section Step
variable (π : OrigPolicy n m ocp.inputSet) (t : ℕ)

/-- One-step transition kernel from prefix `Finset.Iic t` to $(x_{t+1}, u_{t+1})$. -/
noncomputable def origStepKernel :
    Kernel (Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  controlledStepKernel ocp.dynamics ocp.distLaw π.kernel t

lemma origStepKernel_def : origStepKernel ocp π t =
    ((Kernel.id ×ₖ Kernel.const _ (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))).map
      (fun p ↦ ocp.dynamics (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.2)) ⊗ₖ
      ((π.kernel (t + 1)).comap (Function.uncurry (origHistOfPrefix t))
        (measurable_origHistOfPrefix t)) := by
  unfold origStepKernel; exact controlledStepKernel_def _ _ _ _

instance [IsDiscountedRiskOCP ocp] : IsMarkovKernel (origStepKernel ocp π t) :=
  isMarkovKernel_controlledStepKernel (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)) t

section
variable [IsDiscountedRiskOCP ocp]

lemma lintegral_origStepKernel
    (ωPre : Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ xu', f xu' ∂(origStepKernel ocp π t ωPre) =
      ∫⁻ d, ∫⁻ u', f (ocp.dynamics (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
        ∂(π.kernel (t + 1) (origHistOfPrefix t ωPre
          (ocp.dynamics (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
            (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d)))
        ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))) :=
  lintegral_controlledStepKernel (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)) t ωPre hf

lemma integral_origStepKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ωPre : Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → E}
    (hf : Integrable f (origStepKernel ocp π t ωPre)) :
    ∫ xu', f xu' ∂(origStepKernel ocp π t ωPre) =
      ∫ d, ∫ u', f (ocp.dynamics (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
        ∂(π.kernel (t + 1) (origHistOfPrefix t ωPre
          (ocp.dynamics (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
            (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d)))
        ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))) :=
  integral_controlledStepKernel (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)) t ωPre hf

end
end Step

section
variable (x₀ : EuclideanSpace ℝ (Fin n)) (π : OrigPolicy n m ocp.inputSet)

/-- Initial state-control distribution on $\mathbb{R}^n \times \mathbb{R}^m$ at $t = 0$. -/
noncomputable def origInitMeasure : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (Measure.dirac x₀).prod (π.kernel 0 (Fin.elim0, x₀))

lemma origInitMeasure_def :
    origInitMeasure ocp x₀ π = (Measure.dirac x₀).prod (π.kernel 0 (Fin.elim0, x₀)) := by
  unfold origInitMeasure; rfl

instance : IsProbabilityMeasure (origInitMeasure ocp x₀ π) := by
  rw [origInitMeasure_def]; infer_instance

end

/-- Probability distribution on `OrigTraj n m` induced by $x_0$ and $\pi$. -/
noncomputable def origTrajLaw [IsDiscountedRiskOCP ocp] (x₀ : EuclideanSpace ℝ (Fin n))
    (π : OrigPolicy n m ocp.inputSet) : ProbabilityMeasure (OrigTraj n m) :=
  ⟨Kernel.trajMeasure (X := fun _ ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (origInitMeasure ocp x₀ π) (origStepKernel ocp π), inferInstance⟩

lemma origTrajLaw_def [IsDiscountedRiskOCP ocp]
    (x₀ : EuclideanSpace ℝ (Fin n)) (π : OrigPolicy n m ocp.inputSet) :
    (origTrajLaw ocp x₀ π).toMeasure =
      Kernel.trajMeasure (X := fun _ ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
        (origInitMeasure ocp x₀ π) (origStepKernel ocp π) := by
  unfold origTrajLaw; rfl

end OrigTrajDefs

section OrigTrajLawAPI
variable {n m q : ℕ} {ocp : ChanceConstrainedOCP n m q} [IsDiscountedRiskOCP ocp]
  {x₀ : EuclideanSpace ℝ (Fin n)} {π : OrigPolicy n m ocp.inputSet}

lemma origTrajLaw_map_zero :
    ((origTrajLaw ocp x₀ π).toMeasure).map (fun ω ↦ ω 0) = origInitMeasure ocp x₀ π := by
  rw [origTrajLaw_def, origInitMeasure_def]; exact trajMeasure_map_zero _ _

/-- Pushforward of `origTrajLaw` along the initial state $x_0$ is $\delta_{x_0}$. -/
theorem origTrajLaw_map_zero_fst :
    ((origTrajLaw ocp x₀ π).toMeasure).map (fun ω ↦ (ω 0).1) = Measure.dirac x₀ := by
  rw [origTrajLaw_def, origInitMeasure_def]
  exact trajMeasure_map_zero_fst x₀ (π.kernel 0 (Fin.elim0, x₀)) (origStepKernel ocp π)

lemma origTrajLaw_ae_first_state : ∀ᵐ ω ∂(origTrajLaw ocp x₀ π).toMeasure, (ω 0).1 = x₀ := by
  rw [origTrajLaw_def, origInitMeasure_def]
  exact trajMeasure_ae_first_state x₀ (π.kernel 0 (Fin.elim0, x₀)) (origStepKernel ocp π)

/-- Joint law of prefix up to $t$ and state-action pair at $t + 1$ under `origTrajLaw`. -/
theorem origTrajLaw_map_frestrictLe_succ (t : ℕ) :
    ((origTrajLaw ocp x₀ π).toMeasure).map (fun ω ↦ (frestrictLe t ω, ω (t + 1))) =
      (((origTrajLaw ocp x₀ π).toMeasure).map (frestrictLe t)) ⊗ₘ origStepKernel ocp π t := by
  rw [origTrajLaw_def]; exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure).symm

/-- Under `origTrajLaw`, all control inputs $u_t$ lie in `ocp.inputSet` almost surely. -/
theorem origTrajLaw_ae_inputSet :
    ∀ᵐ ω ∂(origTrajLaw ocp x₀ π).toMeasure, ∀ t, (ω t).2 ∈ ocp.inputSet := by
  rw [origTrajLaw_def, origInitMeasure_def]
  exact trajMeasure_ae_inputSet x₀ ocp.distLaw ocp.inputSet
    (IsDiscountedRiskOCP.measurableSet_inputSet (ocp := ocp)) π.kernel π.supported_on_inputSet
    (isMarkovKernel_controlledStepKernel (IsDiscountedRiskOCP.measurable_dynamics (ocp := ocp)))

/-- Lebesgue integral of a prefix-dependent measurable function under `origTrajLaw`. -/
theorem origTrajLaw_lintegral_prefix (t : ℕ)
    {g : (Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g (frestrictLe t ω) ∂(origTrajLaw ocp x₀ π).toMeasure =
      ∫⁻ ωPre, g ωPre ∂(((origTrajLaw ocp x₀ π).toMeasure).map (frestrictLe t)) :=
  (lintegral_map hg (measurable_frestrictLe t)).symm

/-- One-step Markov disintegration of a Bochner integral under `origTrajLaw`. -/
theorem origTrajLaw_integral_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ)
    {g : (Π _ : Finset.Iic t, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → E}
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hg : Integrable (fun ω ↦ g (frestrictLe t ω) (ω (t + 1))) (origTrajLaw ocp x₀ π).toMeasure) :
    ∫ ω, g (frestrictLe t ω) (ω (t + 1)) ∂(origTrajLaw ocp x₀ π).toMeasure =
      ∫ ωPre, ∫ xu', g ωPre xu' ∂(origStepKernel ocp π t ωPre)
        ∂(((origTrajLaw ocp x₀ π).toMeasure).map (frestrictLe t)) := by
  rw [origTrajLaw_def]
  exact trajMeasure_integral_step (origInitMeasure ocp x₀ π) (origStepKernel ocp π) t hg_sm hg

end OrigTrajLawAPI

/-! ### 4. Original Objective, Risk, Feasibility, and Standing Assumptions -/

section OrigObjectives
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

private lemma measurableSet_origSafeEvent :
    MeasurableSet {ω : OrigTraj n m | ∀ t, (ω t).1 ∈ ocp.safeSet} := by
  have heq : {ω : OrigTraj n m | ∀ t, (ω t).1 ∈ ocp.safeSet} =
      ⋂ t : ℕ, (fun ω : OrigTraj n m ↦ (ω t).1) ⁻¹' ocp.safeSet := by ext ω; simp
  rw [heq]; exact MeasurableSet.iInter fun t ↦
    (IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp)).preimage
      (measurable_fst.comp (measurable_pi_apply t))

section
variable (x₀ : EuclideanSpace ℝ (Fin n)) (π : OrigPolicy n m ocp.inputSet)

/-- Extended-real expected discounted infinite-horizon cost of $\pi$ starting from $x_0$. -/
noncomputable def origCostₑ : EReal :=
  ((∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (ocp.gamma ^ t * ocp.stageCost (ω t).1 (ω t).2)
    ∂(origTrajLaw ocp x₀ π).toMeasure : ℝ≥0∞) : EReal)

lemma origCostₑ_def : origCostₑ ocp x₀ π =
    ((∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (ocp.gamma ^ t * ocp.stageCost (ω t).1 (ω t).2)
      ∂(origTrajLaw ocp x₀ π).toMeasure : ℝ≥0∞) : EReal) := by
  unfold origCostₑ; rfl

/-- Real-valued discounted infinite-horizon cost of $\pi$ starting from $x_0$. -/
noncomputable def origCost : ℝ := (origCostₑ ocp x₀ π).toReal

lemma origCost_def : origCost ocp x₀ π = (origCostₑ ocp x₀ π).toReal := by
  unfold origCost; rfl

lemma origCostₑ_nonneg : 0 ≤ origCostₑ ocp x₀ π := EReal.coe_ennreal_nonneg _
lemma origCost_nonneg : 0 ≤ origCost ocp x₀ π := EReal.toReal_nonneg (origCostₑ_nonneg ocp x₀ π)

/-- Infinite-horizon violation probability $\mathbb{P}_d^\pi(\exists t, x_t \notin \mathcal{X})$. -/
noncomputable def origRisk : ℝ :=
  ((origTrajLaw ocp x₀ π).toMeasure {ω | ∃ t, (ω t).1 ∉ ocp.safeSet}).toReal

lemma origRisk_def : origRisk ocp x₀ π =
    ((origTrajLaw ocp x₀ π).toMeasure {ω | ∃ t, (ω t).1 ∉ ocp.safeSet}).toReal := by
  unfold origRisk; rfl

/-- Infinite-horizon safety probability $\mathbb{P}_d^\pi(\forall t, x_t \in \mathcal{X})$. -/
noncomputable def origSafeProb : ℝ :=
  ((origTrajLaw ocp x₀ π).toMeasure {ω | ∀ t, (ω t).1 ∈ ocp.safeSet}).toReal

lemma origSafeProb_def : origSafeProb ocp x₀ π =
    ((origTrajLaw ocp x₀ π).toMeasure {ω | ∀ t, (ω t).1 ∈ ocp.safeSet}).toReal := by
  unfold origSafeProb; rfl

lemma origRisk_nonneg : 0 ≤ origRisk ocp x₀ π := ENNReal.toReal_nonneg

lemma origRisk_le_one : origRisk ocp x₀ π ≤ 1 := by
  rw [origRisk_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans_eq
    measure_univ)

/-- Complementarity between infinite-horizon violation risk and safety probability. -/
theorem origRisk_add_origSafeProb : origRisk ocp x₀ π + origSafeProb ocp x₀ π = 1 := by
  let S : Set (OrigTraj n m) := {ω | ∀ t, (ω t).1 ∈ ocp.safeSet}
  have hcompl : Sᶜ = {ω | ∃ t, (ω t).1 ∉ ocp.safeSet} := by ext ω; simp [S]
  have hsum : (origTrajLaw ocp x₀ π).toMeasure Sᶜ + (origTrajLaw ocp x₀ π).toMeasure S = 1 := by
    rw [add_comm, measure_add_measure_compl (measurableSet_origSafeEvent ocp), measure_univ]
  rw [origRisk_def, origSafeProb_def, ← hcompl,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum, ENNReal.toReal_one]

end

/-- Starting outside $\mathcal{X}$ yields unit violation probability. -/
theorem origRisk_eq_one_of_notMem_safeSet {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∉ ocp.safeSet) (π : OrigPolicy n m ocp.inputSet) : origRisk ocp x₀ π = 1 := by
  rw [origRisk_def]
  have hae : ∀ᵐ ω ∂(origTrajLaw ocp x₀ π).toMeasure, ∃ t, (ω t).1 ∉ ocp.safeSet := by
    filter_upwards [origTrajLaw_ae_first_state] with ω hω; exact ⟨0, hω ▸ hx₀⟩
  have hm : MeasurableSet {ω : OrigTraj n m | ∃ t, (ω t).1 ∉ ocp.safeSet} := by
    simpa only [Set.compl_ofPred, not_forall, not_not] using (measurableSet_origSafeEvent ocp).compl
  have hsum : (origTrajLaw ocp x₀ π).toMeasure {ω | ∃ t, (ω t).1 ∉ ocp.safeSet} +
      (origTrajLaw ocp x₀ π).toMeasure {ω | ∃ t, (ω t).1 ∉ ocp.safeSet}ᶜ = 1 := by
    rw [measure_add_measure_compl hm, measure_univ]
  have hcompl0 : (origTrajLaw ocp x₀ π).toMeasure {ω | ∃ t, (ω t).1 ∉ ocp.safeSet}ᶜ = 0 :=
    ae_iff.mp hae
  rw [hcompl0, add_zero] at hsum; rw [hsum, ENNReal.toReal_one]

section
variable (x₀ : EuclideanSpace ℝ (Fin n))

/-- Set of feasible original policies at $x_0$. -/
def origFeasiblePolicies : Set (OrigPolicy n m ocp.inputSet) := {π | origRisk ocp x₀ π ≤ ocp.eps}

lemma origFeasiblePolicies_def :
    origFeasiblePolicies ocp x₀ = {π | origRisk ocp x₀ π ≤ ocp.eps} := by
  unfold origFeasiblePolicies; rfl

@[simp, grind =] lemma mem_origFeasiblePolicies_iff (π : OrigPolicy n m ocp.inputSet) :
    π ∈ origFeasiblePolicies ocp x₀ ↔ origRisk ocp x₀ π ≤ ocp.eps := by
  unfold origFeasiblePolicies; exact Iff.rfl

/-- Membership in `origFeasiblePolicies` via the safety probability bound $1 - \varepsilon \le
\mathbb{P}$. -/
theorem mem_origFeasiblePolicies_iff_safeProb (π : OrigPolicy n m ocp.inputSet) :
    π ∈ origFeasiblePolicies ocp x₀ ↔ 1 - ocp.eps ≤ origSafeProb ocp x₀ π := by
  have hsum := origRisk_add_origSafeProb ocp x₀ π
  rw [mem_origFeasiblePolicies_iff]; constructor <;> intro h <;> linarith

/-- Set of initial states $\mathcal{X}_\text{feas} \subseteq \mathcal{X}$ where the problem is
feasible. -/
def origFeasibleSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {x₀ ∈ ocp.safeSet | (origFeasiblePolicies ocp x₀).Nonempty}

lemma origFeasibleSet_def :
    origFeasibleSet ocp = {x₀ ∈ ocp.safeSet | (origFeasiblePolicies ocp x₀).Nonempty} := by
  unfold origFeasibleSet; rfl

@[simp, grind =] lemma mem_origFeasibleSet_iff :
    x₀ ∈ origFeasibleSet ocp ↔ x₀ ∈ ocp.safeSet ∧ (origFeasiblePolicies ocp x₀).Nonempty := by
  unfold origFeasibleSet; exact Iff.rfl

/-- Extended-real optimal value of the original chance-constrained problem starting at $x_0$. -/
noncomputable def origValₑ : EReal :=
  ⨅ (π : OrigPolicy n m ocp.inputSet) (_ : origRisk ocp x₀ π ≤ ocp.eps), origCostₑ ocp x₀ π

lemma origValₑ_def : origValₑ ocp x₀ =
    ⨅ (π : OrigPolicy n m ocp.inputSet) (_ : origRisk ocp x₀ π ≤ ocp.eps), origCostₑ ocp x₀ π := by
  unfold origValₑ; rfl

/-- Real-valued optimal value of the original chance-constrained problem starting at $x_0$. -/
noncomputable def origVal : ℝ := (origValₑ ocp x₀).toReal

lemma origVal_def : origVal ocp x₀ = (origValₑ ocp x₀).toReal := by
  unfold origVal; rfl

end
end OrigObjectives

/-- Continuity and compactness standing assumption (`ass:cont`). -/
class IsContinuousOCP {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) : Prop where
  /-- Joint continuity of `dynamics`. -/
  continuous_dynamics : Continuous (fun p : EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦ ocp.dynamics p.1 p.2.1 p.2.2)
  /-- Joint continuity of `stageCost`. -/
  continuous_stageCost : Continuous (Function.uncurry ocp.stageCost)
  /-- Compactness of `safeSet`. -/
  isCompact_safeSet : IsCompact ocp.safeSet
  /-- Compactness of `inputSet`. -/
  isCompact_inputSet : IsCompact ocp.inputSet
  /-- Nonemptiness of `origFeasibleSet`. -/
  nonempty_origFeasibleSet : ∀ [IsDiscountedRiskOCP ocp], (origFeasibleSet ocp).Nonempty

section AssumptionLemmas
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)

lemma IsContinuousOCP.nonempty_safeSet [IsDiscountedRiskOCP ocp] [IsContinuousOCP ocp] :
    ocp.safeSet.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := IsContinuousOCP.nonempty_origFeasibleSet (ocp := ocp)
  exact ⟨x₀, ((mem_origFeasibleSet_iff ocp x₀).mp hx₀).1⟩

lemma IsContinuousOCP.nonempty_inputSet [IsDiscountedRiskOCP ocp] [IsContinuousOCP ocp] :
    ocp.inputSet.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := IsContinuousOCP.nonempty_origFeasibleSet (ocp := ocp)
  obtain ⟨π, _⟩ := ((mem_origFeasibleSet_iff ocp x₀).mp hx₀).2; exact π.inputSet_nonempty

lemma IsContinuousOCP.isClosed_safeSet [IsContinuousOCP ocp] : IsClosed ocp.safeSet :=
  (IsContinuousOCP.isCompact_safeSet (ocp := ocp)).isClosed

lemma IsContinuousOCP.isClosed_inputSet [IsContinuousOCP ocp] : IsClosed ocp.inputSet :=
  (IsContinuousOCP.isCompact_inputSet (ocp := ocp)).isClosed

end AssumptionLemmas

/-- Uniform boundedness standing assumption on the stage cost (`ass:bounded_cost`). -/
class IsBoundedStageCost {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) : Prop where
  /-- Existence of a uniform nonnegative upper bound $\bar{\ell}$ on $\ell$. -/
  exists_bound : ∃ lBound : ℝ, 0 ≤ lBound ∧ ∀ x u, ocp.stageCost x u ≤ lBound

section BoundedStageCostLemmas
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsBoundedStageCost ocp]

/-- Chosen uniform nonnegative upper bound $\bar{\ell}$ on `stageCost`. -/
noncomputable def stageCostBound : ℝ :=
  Classical.choose (IsBoundedStageCost.exists_bound (ocp := ocp))

lemma stageCostBound_def :
    stageCostBound ocp = Classical.choose (IsBoundedStageCost.exists_bound (ocp := ocp)) := by
  unfold stageCostBound; rfl

lemma stageCostBound_nonneg : 0 ≤ stageCostBound ocp :=
  (Classical.choose_spec (IsBoundedStageCost.exists_bound (ocp := ocp))).1

lemma stageCost_le_stageCostBound (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ocp.stageCost x u ≤ stageCostBound ocp :=
  (Classical.choose_spec (IsBoundedStageCost.exists_bound (ocp := ocp))).2 x u

lemma ennreal_tsum_gamma_bound [IsDiscountedRiskOCP ocp] :
    ∑' t : ℕ, ENNReal.ofReal (ocp.gamma ^ t * stageCostBound ocp) =
      ENNReal.ofReal (stageCostBound ocp / (1 - ocp.gamma)) := by
  have hgeom : Summable (fun t : ℕ ↦ ocp.gamma ^ t * stageCostBound ocp) :=
    (summable_geometric_of_lt_one (IsDiscountedRiskOCP.gamma_nonneg ocp)
      (IsDiscountedRiskOCP.gamma_lt_one)).mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg
      (pow_nonneg (IsDiscountedRiskOCP.gamma_nonneg ocp) t) (stageCostBound_nonneg ocp)) hgeom,
    tsum_mul_right, tsum_geometric_of_lt_one (IsDiscountedRiskOCP.gamma_nonneg ocp)
      (IsDiscountedRiskOCP.gamma_lt_one), inv_mul_eq_div]

lemma discountedCostₑ_le_of_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ≥0∞}
    (hg : ∀ᵐ ω ∂μ, g ω ≤ ENNReal.ofReal (stageCostBound ocp / (1 - ocp.gamma))) :
    ((∫⁻ ω, g ω ∂μ : ℝ≥0∞) : EReal) ≤
      ((ENNReal.ofReal (stageCostBound ocp / (1 - ocp.gamma)) : ℝ≥0∞) : EReal) := by
  norm_cast; exact (lintegral_mono_ae hg).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

lemma toReal_cost_le_of_costₑ_le [IsDiscountedRiskOCP ocp] {c : EReal} (hc0 : c ≠ ⊥)
    (hc : c ≤ ((ENNReal.ofReal (stageCostBound ocp / (1 - ocp.gamma)) : ℝ≥0∞) : EReal)) :
    c.toReal ≤ stageCostBound ocp / (1 - ocp.gamma) := by
  have hne : ((ENNReal.ofReal (stageCostBound ocp / (1 - ocp.gamma)) : ℝ≥0∞) : EReal) ≠ ⊤ :=
    ((EReal.coe_ennreal_lt_coe_ennreal_iff).mpr ENNReal.ofReal_lt_top).ne
  have hnn : 0 ≤ stageCostBound ocp / (1 - ocp.gamma) :=
    div_nonneg (stageCostBound_nonneg ocp) (IsDiscountedRiskOCP.one_sub_gamma_pos ocp).le
  exact (EReal.toReal_le_toReal hc hc0 hne).trans_eq
    (by rw [EReal.toReal_coe_ennreal, ENNReal.toReal_ofReal hnn])

section
variable [IsDiscountedRiskOCP ocp] (x₀ : EuclideanSpace ℝ (Fin n)) (π : OrigPolicy n m ocp.inputSet)

/-- Extended-real geometric-series upper bound on `origCostₑ`. -/
theorem origCostₑ_le : origCostₑ ocp x₀ π ≤
    ((ENNReal.ofReal (stageCostBound ocp / (1 - ocp.gamma)) : ℝ≥0∞) : EReal) := by
  rw [origCostₑ_def]
  refine discountedCostₑ_le_of_ae ocp (origTrajLaw ocp x₀ π).toMeasure (ae_of_all _ fun ω ↦ ?_)
  rw [← ennreal_tsum_gamma_bound ocp]
  exact tsum_le_tsum fun t ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (stageCost_le_stageCostBound ocp _ _) (pow_nonneg (IsDiscountedRiskOCP.gamma_nonneg ocp) t))

/-- Finiteness of `origCostₑ` under `IsBoundedStageCost`. -/
theorem origCostₑ_lt_top : origCostₑ ocp x₀ π < ⊤ :=
  (origCostₑ_le ocp x₀ π).trans_lt
    ((EReal.coe_ennreal_lt_coe_ennreal_iff).mpr ENNReal.ofReal_lt_top)

/-- Discounted geometric-series bound on `origCost`. -/
theorem origCost_le : origCost ocp x₀ π ≤ stageCostBound ocp / (1 - ocp.gamma) := by
  rw [origCost_def]
  exact toReal_cost_le_of_costₑ_le ocp (by rw [origCostₑ_def]; exact EReal.coe_ennreal_ne_bot _)
    (origCostₑ_le ocp x₀ π)

end
end BoundedStageCostLemmas

/-- Zero-measure boundary standing assumption (`ass:0_measure`) on
$\bar{\mathcal{X}} \subseteq \mathcal{X}$. -/
class BoundaryZeroMeasure {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)
    (barX : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  /-- Containment $\bar{\mathcal{X}} \subseteq \mathcal{X}$. -/
  subset_safeSet : barX ⊆ ocp.safeSet
  /-- Zero probability of landing on $\partial\mathcal{X}$ from $\bar{\mathcal{X}}$. -/
  boundary_zero : ∀ x ∈ barX, ∀ u ∈ ocp.inputSet,
    (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))
      {d | ocp.dynamics x u d ∈ frontier ocp.safeSet} = 0

end Papers.arxiv_2608_01151

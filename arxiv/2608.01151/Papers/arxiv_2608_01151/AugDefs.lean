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

public import «Papers».arxiv_2608_01151.Defs

/-!
# Augmented State Space, Policies, Trajectory Laws, and Lagrange Duality Definitions

Augmented state space $\mathcal{S} = \mathbb{R}^n \times \{0, 1\}^2 \times [0, 1]$, Polish/Borel
instances, augmented dynamics $F$, augmented trajectory laws, additive risk bounds, Lagrangian,
dual function, and perturbation function.

## Main declarations

- **Augmented state & dynamics**: `AugState`, `augStateEquivProd`, `augStateHomeomorphProd`,
  `barAugStateSet`, `gammaPhi`, `augStep`, `initAugState`.
- **Augmented policies & trajectories**: `AugHist`, `AugPolicy`,
  `AugPolicy.ofStationaryMarkov`, `AugTraj`, `augHistOfPrefix`, `augStepKernel`, `augInitMeasure`,
  `augTrajLaw`.
- **Objectives & duality**: `augCostₑ`, `augCost`, `augRiskENN`, `augRisk`,
  `augFeasiblePolicies`, `augFeasibleSet`, `augValₑ`, `augVal`, `lagrangianₑ`, `lagrangian`,
  `dualFnₑ`, `dualFn`, `dualValₑ`, `perturbFnₑ`.

## Source correspondence

`root.tex`: `\label{sec:tractable}`,
`\label{sec:state_augmentation}`, `\label{eq:aug_dynamics}`, `\label{sec:duality}`,
`\label{cc_ocp_aug}`, `\label{eq:lagrangian}`, `\label{dual}`, `\label{perturbed}`,
`\label{sec:dual_ascent}`, `\label{eq:lagrangian_2a}`, `\label{eq:lagrangian_2b}`.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_01151

/-! ### 1. Augmented State Space and Topological/Borel Instances -/

/-- Augmented state $s = (x, \xi, \psi, \phi) \in \mathbb{R}^n \times \{0, 1\}^2 \times [0, 1]$. -/
@[ext]
structure AugState (n : ℕ) where
  /-- Physical state $x \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Safety indicator $\xi \in \{\mathrm{false}, \mathrm{true}\}$. -/
  xi : Bool
  /-- First-violation indicator $\psi \in \{\mathrm{false}, \mathrm{true}\}$. -/
  psi : Bool
  /-- Accumulated discount factor $\phi \in [0, 1]$. -/
  phi : Set.Icc (0 : ℝ) 1

section AugStateInstances
variable (n : ℕ)

/-- Equivalence between `AugState n` and
$\mathbb{R}^n \times \mathrm{Bool} \times \mathrm{Bool} \times [0, 1]$. -/
def augStateEquivProd :
    AugState n ≃ EuclideanSpace ℝ (Fin n) × Bool × Bool × Set.Icc (0 : ℝ) 1 where
  toFun s := (s.x, s.xi, s.psi, s.phi)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma augStateEquivProd_def (s : AugState n) :
    augStateEquivProd n s = (s.x, s.xi, s.psi, s.phi) := by
  unfold augStateEquivProd; rfl

@[simp, grind =] lemma augStateEquivProd_apply (s : AugState n) :
    augStateEquivProd n s = (s.x, s.xi, s.psi, s.phi) := by
  unfold augStateEquivProd; rfl

@[simp, grind =] lemma augStateEquivProd_symm_apply
    (p : EuclideanSpace ℝ (Fin n) × Bool × Bool × Set.Icc (0 : ℝ) 1) :
    (augStateEquivProd n).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by
  unfold augStateEquivProd; rfl

/-- Product metric on `AugState n` induced from
$\mathbb{R}^n \times \mathbb{R} \times \mathbb{R} \times [0, 1]$. -/
noncomputable instance : MetricSpace (AugState n) :=
  MetricSpace.induced
    (fun s : AugState n ↦ (s.x, if s.xi then (1 : ℝ) else 0, if s.psi then (1 : ℝ) else 0, s.phi))
    (fun s₁ s₂ h ↦ by
      simp only [Prod.mk.injEq] at h
      have hxi : s₁.xi = s₂.xi := by cases h1 : s₁.xi <;> cases h2 : s₂.xi <;> simp_all
      have hpsi : s₁.psi = s₂.psi := by cases h1 : s₁.psi <;> cases h2 : s₂.psi <;> simp_all
      exact AugState.ext h.1 hxi hpsi h.2.2.2)
    inferInstance

/-- Borel measurable space on `AugState n`. -/
noncomputable instance : MeasurableSpace (AugState n) := borel (AugState n)

/-- `AugState n` carries its Borel $\sigma$-algebra. -/
instance : BorelSpace (AugState n) := ⟨rfl⟩

private lemma isometry_augStateEmbed :
    Isometry (fun s : AugState n ↦
      (s.x, if s.xi then (1 : ℝ) else 0, if s.psi then (1 : ℝ) else 0, s.phi)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

@[continuity, fun_prop] lemma continuous_augState_x : Continuous (fun s : AugState n ↦ s.x) :=
  continuous_fst.comp (isometry_augStateEmbed n).continuous

@[continuity, fun_prop] lemma continuous_augState_phi : Continuous (fun s : AugState n ↦ s.phi) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (isometry_augStateEmbed n).continuous))

private lemma continuous_bool_of_ite {n : ℕ} {f : AugState n → Bool}
    (hf : Continuous (fun s ↦ if f s then (1 : ℝ) else 0)) : Continuous f := by
  refine continuous_discrete_rng.mpr fun b ↦ ?_; cases b
  · have h : f ⁻¹' {false} = (fun s ↦ if f s then (1 : ℝ) else 0) ⁻¹' Set.Iio (1 / 2 : ℝ) := by
      ext s; cases hb : f s <;> simp [hb]; norm_num
    rw [h]; exact isOpen_Iio.preimage hf
  · have h : f ⁻¹' {true} = (fun s ↦ if f s then (1 : ℝ) else 0) ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
      ext s; cases hb : f s <;> simp [hb]; norm_num
    rw [h]; exact isOpen_Ioi.preimage hf

@[continuity, fun_prop] lemma continuous_augState_xi : Continuous (fun s : AugState n ↦ s.xi) :=
  continuous_bool_of_ite
    (continuous_fst.comp (continuous_snd.comp (isometry_augStateEmbed n).continuous))

@[continuity, fun_prop] lemma continuous_augState_psi : Continuous (fun s : AugState n ↦ s.psi) :=
  continuous_bool_of_ite (continuous_fst.comp
    (continuous_snd.comp (continuous_snd.comp (isometry_augStateEmbed n).continuous)))

@[continuity, fun_prop] lemma continuous_augState_mk {α : Type*} [TopologicalSpace α] {n : ℕ}
    {fx : α → EuclideanSpace ℝ (Fin n)} {fxi fpsi : α → Bool} {fphi : α → Set.Icc (0 : ℝ) 1}
    (hfx : Continuous fx) (hfxi : Continuous fxi) (hfpsi : Continuous fpsi)
    (hfphi : Continuous fphi) :
    Continuous (fun a ↦ AugState.mk (fx a) (fxi a) (fpsi a) (fphi a)) := by
  rw [(isometry_augStateEmbed n).isEmbedding.isInducing.continuous_iff]
  exact hfx.prodMk (((continuous_of_discreteTopology (f := fun b : Bool ↦
    if b then (1 : ℝ) else 0)).comp hfxi).prodMk (((continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp hfpsi).prodMk hfphi))

/-- Homeomorphism between `AugState n` and
$\mathbb{R}^n \times \mathrm{Bool} \times \mathrm{Bool} \times [0, 1]$. -/
def augStateHomeomorphProd :
    AugState n ≃ₜ EuclideanSpace ℝ (Fin n) × Bool × Bool × Set.Icc (0 : ℝ) 1 where
  toEquiv := augStateEquivProd n
  continuous_toFun := (continuous_augState_x n).prodMk ((continuous_augState_xi n).prodMk
    ((continuous_augState_psi n).prodMk (continuous_augState_phi n)))
  continuous_invFun := continuous_augState_mk continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_snd.comp (continuous_snd.comp continuous_snd))

@[simp, grind =] lemma augStateHomeomorphProd_apply (s : AugState n) :
    augStateHomeomorphProd n s = (s.x, s.xi, s.psi, s.phi) := by
  unfold augStateHomeomorphProd; rfl

@[simp, grind =] lemma augStateHomeomorphProd_symm_apply
    (p : EuclideanSpace ℝ (Fin n) × Bool × Bool × Set.Icc (0 : ℝ) 1) :
    (augStateHomeomorphProd n).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by
  unfold augStateHomeomorphProd; rfl

instance : SecondCountableTopology (AugState n) :=
  (augStateHomeomorphProd n).isEmbedding.secondCountableTopology

instance : PolishSpace (AugState n) :=
  (augStateHomeomorphProd n).isClosedEmbedding.polishSpace

instance : Nonempty (AugState n) := ⟨⟨0, false, false, ⟨0, le_rfl, zero_le_one⟩⟩⟩

@[fun_prop] lemma measurable_augState_x : Measurable (fun s : AugState n ↦ s.x) :=
  (continuous_augState_x n).measurable

@[fun_prop] lemma measurable_augState_xi : Measurable (fun s : AugState n ↦ s.xi) :=
  (continuous_augState_xi n).measurable

@[fun_prop] lemma measurable_augState_psi : Measurable (fun s : AugState n ↦ s.psi) :=
  (continuous_augState_psi n).measurable

@[fun_prop] lemma measurable_augState_phi : Measurable (fun s : AugState n ↦ s.phi) :=
  (continuous_augState_phi n).measurable

@[fun_prop] lemma measurable_augState_mk {α : Type*} [MeasurableSpace α] {n : ℕ}
    {fx : α → EuclideanSpace ℝ (Fin n)} {fxi fpsi : α → Bool} {fphi : α → Set.Icc (0 : ℝ) 1}
    (hfx : Measurable fx) (hfxi : Measurable fxi) (hfpsi : Measurable fpsi)
    (hfphi : Measurable fphi) :
    Measurable (fun a ↦ AugState.mk (fx a) (fxi a) (fpsi a) (fphi a)) :=
  (augStateHomeomorphProd n).symm.continuous.measurable.comp
    (hfx.prodMk (hfxi.prodMk (hfpsi.prodMk hfphi)))

end AugStateInstances

section
variable {n : ℕ} (barX : Set (EuclideanSpace ℝ (Fin n)))

/-- Augmented subset $\bar{\mathcal{S}} = \bar{\mathcal{X}} \times \{0, 1\}^2 \times [0, 1]$. -/
def barAugStateSet : Set (AugState n) := {s | s.x ∈ barX}

lemma barAugStateSet_def : barAugStateSet barX = {s : AugState n | s.x ∈ barX} := by
  unfold barAugStateSet; rfl

@[simp, grind =] lemma mem_barAugStateSet_iff (s : AugState n) :
    s ∈ barAugStateSet barX ↔ s.x ∈ barX := by
  unfold barAugStateSet; exact Iff.rfl

lemma measurableSet_barAugStateSet {barX : Set (EuclideanSpace ℝ (Fin n))}
    (hbarX : MeasurableSet barX) : MeasurableSet (barAugStateSet barX) :=
  hbarX.preimage (measurable_augState_x n)

end

/-! ### 2. Augmented Dynamics -/

section AugDynamics
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)

section
variable (x₀ : EuclideanSpace ℝ (Fin n))

/-- Initial augmented state $s_0 = [x_0^\top, \mathbf{1}_{x_0 \in \mathcal{X}},
\mathbf{1}_{x_0 \notin \mathcal{X}}, 1]^\top$. -/
noncomputable def initAugState : AugState n := by
  classical
  exact ⟨x₀, decide (x₀ ∈ ocp.safeSet), !(decide (x₀ ∈ ocp.safeSet)), ⟨1, zero_le_one, le_rfl⟩⟩

lemma initAugState_def : initAugState ocp x₀ =
    ⟨x₀, @decide (x₀ ∈ ocp.safeSet) (Classical.propDecidable _),
      !(@decide (x₀ ∈ ocp.safeSet) (Classical.propDecidable _)), ⟨1, zero_le_one, le_rfl⟩⟩ := by
  unfold initAugState; rfl

@[simp, grind =] lemma initAugState_x : (initAugState ocp x₀).x = x₀ := by
  unfold initAugState; rfl

@[simp, grind =] lemma initAugState_xi :
    (initAugState ocp x₀).xi = @decide (x₀ ∈ ocp.safeSet) (Classical.propDecidable _) := by
  unfold initAugState; rfl

@[simp, grind =] lemma initAugState_psi :
    (initAugState ocp x₀).psi = !(@decide (x₀ ∈ ocp.safeSet) (Classical.propDecidable _)) := by
  unfold initAugState; rfl

@[simp, grind =] lemma initAugState_phi :
    (initAugState ocp x₀).phi = ⟨1, zero_le_one, le_rfl⟩ := by
  unfold initAugState; rfl

end

lemma initAugState_of_mem_safeSet {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ocp.safeSet) :
    initAugState ocp x₀ = ⟨x₀, true, false, ⟨1, zero_le_one, le_rfl⟩⟩ := by
  simp [initAugState_def, hx₀]

lemma initAugState_of_notMem_safeSet {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∉ ocp.safeSet) :
    initAugState ocp x₀ = ⟨x₀, false, true, ⟨1, zero_le_one, le_rfl⟩⟩ := by
  simp [initAugState_def, hx₀]

section
variable [IsDiscountedRiskOCP ocp]

/-- Discount-factor update $\phi \mapsto \gamma\phi$ preserving $[0, 1]$. -/
def gammaPhi (φ : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨ocp.gamma * φ.1, mul_nonneg (IsDiscountedRiskOCP.gamma_nonneg ocp) φ.2.1,
    (mul_le_of_le_one_left φ.2.1 (IsDiscountedRiskOCP.gamma_le_one ocp)).trans φ.2.2⟩

lemma gammaPhi_def (φ : Set.Icc (0 : ℝ) 1) : (gammaPhi ocp φ : ℝ) = ocp.gamma * φ.1 := by
  unfold gammaPhi; rfl

@[simp, grind =] lemma gammaPhi_coe (φ : Set.Icc (0 : ℝ) 1) :
    (gammaPhi ocp φ : ℝ) = ocp.gamma * φ.1 := by
  unfold gammaPhi; rfl

@[continuity, fun_prop] lemma continuous_gammaPhi : Continuous (gammaPhi ocp) :=
  Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _

@[fun_prop] lemma measurable_gammaPhi : Measurable (gammaPhi ocp) :=
  (continuous_gammaPhi ocp).measurable

private lemma measurable_safeSet_decide :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      @decide (x ∈ ocp.safeSet) (Classical.propDecidable _)) := by
  classical
  have hite : (fun x : EuclideanSpace ℝ (Fin n) ↦
      @decide (x ∈ ocp.safeSet) (Classical.propDecidable _)) =
      fun x ↦ if x ∈ ocp.safeSet then true else false := by
    funext x; by_cases hx : x ∈ ocp.safeSet <;> simp [hx]
  rw [hite]; exact Measurable.ite (IsDiscountedRiskOCP.measurableSet_safeSet (ocp := ocp))
    measurable_const measurable_const

section
variable (s : AugState n) (u : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin q))

/-- Augmented dynamics step $F(s, u, d)$. -/
noncomputable def augStep : AugState n := by
  classical
  let x' := ocp.dynamics s.x u d
  exact ⟨x', s.xi && decide (x' ∈ ocp.safeSet), s.xi && !(decide (x' ∈ ocp.safeSet)),
    gammaPhi ocp s.phi⟩

lemma augStep_def : augStep ocp s u d = let x' := ocp.dynamics s.x u d
      ⟨x', s.xi && @decide (x' ∈ ocp.safeSet) (Classical.propDecidable _),
        s.xi && !(@decide (x' ∈ ocp.safeSet) (Classical.propDecidable _)),
        gammaPhi ocp s.phi⟩ := by
  unfold augStep; rfl

@[simp, grind =] lemma augStep_x : (augStep ocp s u d).x = ocp.dynamics s.x u d := by
  unfold augStep; rfl

@[simp, grind =] lemma augStep_xi : (augStep ocp s u d).xi =
    (s.xi && @decide (ocp.dynamics s.x u d ∈ ocp.safeSet) (Classical.propDecidable _)) := by
  unfold augStep; rfl

@[simp, grind =] lemma augStep_psi : (augStep ocp s u d).psi =
    (s.xi && !(@decide (ocp.dynamics s.x u d ∈ ocp.safeSet) (Classical.propDecidable _))) := by
  unfold augStep; rfl

@[simp, grind =] lemma augStep_phi : (augStep ocp s u d).phi = gammaPhi ocp s.phi := by
  unfold augStep; rfl

end

/-- Joint Borel measurability of `augStep`. -/
@[fun_prop] theorem measurable_augStep :
    Measurable (fun p : AugState n × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      augStep ocp p.1 p.2.1 p.2.2) := by
  have hd : Measurable (fun p : AugState n × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin q) ↦
      ocp.dynamics p.1.x p.2.1 p.2.2) := by fun_prop
  have hdec' := (measurable_safeSet_decide ocp).comp hd
  refine measurable_augState_mk hd ?_ ?_ ((measurable_gammaPhi ocp).comp (by fun_prop))
  · exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp
      ((measurable_augState_xi n).comp measurable_fst |>.prodMk hdec')
  · exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && !p.2)).comp
      ((measurable_augState_xi n).comp measurable_fst |>.prodMk hdec')

end
end AugDynamics

/-! ### 3. Augmented Histories, Policies, and Trajectory Law -/

/-- History up to time step $t$ in the augmented state-input space. -/
abbrev AugHist (n m t : ℕ) : Type :=
  (Fin t → AugState n × EuclideanSpace ℝ (Fin m)) × AugState n

/-- Admissible history-dependent stochastic policy over `AugState n`, supported on $U$. -/
@[ext]
structure AugPolicy (n m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) where
  /-- Stochastic control kernel $\mu_t(\cdot \mid h_t)$ at time step $t$. -/
  kernel : ∀ t : ℕ, Kernel (AugHist n m t) (EuclideanSpace ℝ (Fin m))
  /-- Each policy kernel is a Markov kernel. -/
  isMarkovKernel : ∀ t, IsMarkovKernel (kernel t)
  /-- Each policy kernel is supported on $U$ (assigns measure zero to $U^c$). -/
  supported_on_inputSet : ∀ t h, (kernel t h) Uᶜ = 0

namespace AugPolicy
variable {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}

instance (π : AugPolicy n m U) (t : ℕ) : IsMarkovKernel (π.kernel t) := π.isMarkovKernel t

lemma ae_mem_inputSet (π : AugPolicy n m U) (t : ℕ) (h : AugHist n m t) :
    ∀ᵐ u ∂(π.kernel t h), u ∈ U := ae_iff.mpr (π.supported_on_inputSet t h)

section Det
variable (μ : ∀ t, AugHist n m t → EuclideanSpace ℝ (Fin m))
  (hμ : ∀ t, Measurable (μ t)) (hU : ∀ t h, μ t h ∈ U)

/-- Deterministic history-dependent policy on `AugState n`. -/
noncomputable def deterministic : AugPolicy n m U where
  kernel t := Kernel.deterministic (μ t) (hμ t)
  isMarkovKernel _ := inferInstance
  supported_on_inputSet t h := by
    rw [Kernel.deterministic_apply, Measure.dirac_apply]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hU t h)) 1

@[simp, grind =] lemma deterministic_kernel_apply (t : ℕ) (h : AugHist n m t) :
    (deterministic μ hμ hU).kernel t h = Measure.dirac (μ t h) := by
  unfold deterministic; rfl

end Det

/-- Predicate stating that an `AugPolicy` is deterministic. -/
def IsDeterministic (π : AugPolicy n m U) : Prop :=
  ∀ t (h : AugHist n m t), ∃ u ∈ U, π.kernel t h = Measure.dirac u

@[simp, grind =] lemma isDeterministic_iff (π : AugPolicy n m U) :
    π.IsDeterministic ↔ ∀ t (h : AugHist n m t), ∃ u ∈ U, π.kernel t h = Measure.dirac u := Iff.rfl

/-- Predicate stating that an `AugPolicy` is Markovian. -/
def IsMarkov (π : AugPolicy n m U) : Prop :=
  ∀ t (h₁ h₂ : AugHist n m t), h₁.2 = h₂.2 → π.kernel t h₁ = π.kernel t h₂

@[simp, grind =] lemma isMarkov_iff (π : AugPolicy n m U) :
    π.IsMarkov ↔ ∀ t (h₁ h₂ : AugHist n m t), h₁.2 = h₂.2 → π.kernel t h₁ = π.kernel t h₂ :=
  Iff.rfl

/-- Predicate stating that an `AugPolicy` is stationary Markovian. -/
def IsStationaryMarkov (π : AugPolicy n m U) : Prop :=
  ∀ t (h₁ : AugHist n m t) (h₂ : AugHist n m 0), h₁.2 = h₂.2 → π.kernel t h₁ = π.kernel 0 h₂

@[simp, grind =] lemma isStationaryMarkov_iff (π : AugPolicy n m U) :
    π.IsStationaryMarkov ↔
      ∀ t (h₁ : AugHist n m t) (h₂ : AugHist n m 0), h₁.2 = h₂.2 → π.kernel t h₁ = π.kernel 0 h₂ :=
  Iff.rfl

section Stat
variable (μ : AugState n → EuclideanSpace ℝ (Fin m)) (hμ : Measurable μ) (hU : ∀ s, μ s ∈ U)

/-- Stationary deterministic Markov policy on `AugState n` induced by a measurable map. -/
noncomputable def ofStationaryMarkov : AugPolicy n m U where
  kernel t := Kernel.deterministic (fun h : AugHist n m t ↦ μ h.2) (hμ.comp measurable_snd)
  isMarkovKernel _ := inferInstance
  supported_on_inputSet _ h := by
    rw [Kernel.deterministic_apply, Measure.dirac_apply]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hU h.2)) 1

lemma ofStationaryMarkov_def (t : ℕ) :
    (ofStationaryMarkov μ hμ hU).kernel t =
      Kernel.deterministic (fun h : AugHist n m t ↦ μ h.2) (hμ.comp measurable_snd) := by
  unfold ofStationaryMarkov; rfl

@[simp, grind =] lemma ofStationaryMarkov_kernel_apply (t : ℕ) (h : AugHist n m t) :
    (ofStationaryMarkov μ hμ hU).kernel t h = Measure.dirac (μ h.2) := by
  unfold ofStationaryMarkov; rfl

lemma isDeterministic_ofStationaryMarkov :
    (ofStationaryMarkov μ hμ hU).IsDeterministic := fun _ h ↦ ⟨μ h.2, hU h.2, rfl⟩

lemma isMarkov_ofStationaryMarkov :
    (ofStationaryMarkov μ hμ hU).IsMarkov := by intro _ h₁ h₂ heq; simp [heq]

lemma isStationaryMarkov_ofStationaryMarkov :
    (ofStationaryMarkov μ hμ hU).IsStationaryMarkov := by intro _ h₁ h₂ heq; simp [heq]

end Stat
end AugPolicy

/-- Infinite augmented state-action trajectory $\omega : \mathbb{N} \to \mathcal{S} \times
\mathbb{R}^m$. -/
abbrev AugTraj (n m : ℕ) : Type := ℕ → AugState n × EuclideanSpace ℝ (Fin m)

/-- Pack a prefix augmented trajectory on `Finset.Iic t` and next state $s_{t+1}$. -/
def augHistOfPrefix {n m : ℕ} (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m))
    (sNext : AugState n) : AugHist n m (t + 1) := controlledHist t ωPre sNext

lemma augHistOfPrefix_def {n m : ℕ} (t : ℕ)
    (ωPre : Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m))
    (sNext : AugState n) : augHistOfPrefix t ωPre sNext =
      (fun i : Fin (t + 1) ↦ ωPre ⟨i.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩, sNext) := by
  unfold augHistOfPrefix; exact controlledHist_def t ωPre sNext

@[fun_prop] lemma measurable_augHistOfPrefix {n m : ℕ} (t : ℕ) :
    Measurable (Function.uncurry (augHistOfPrefix (n := n) (m := m) t)) :=
  measurable_controlledHist t

section AugTrajDefs
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q)

section Step
variable [IsDiscountedRiskOCP ocp] (π : AugPolicy n m ocp.inputSet) (t : ℕ)

/-- One-step augmented transition kernel from prefix `Finset.Iic t` to $(s_{t+1}, u_{t+1})$. -/
noncomputable def augStepKernel :
    Kernel (Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m))
      (AugState n × EuclideanSpace ℝ (Fin m)) :=
  controlledStepKernel (augStep ocp) ocp.distLaw π.kernel t

lemma augStepKernel_def : augStepKernel ocp π t =
    ((Kernel.id ×ₖ Kernel.const _ (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))).map
      (fun p ↦ augStep ocp (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.2)) ⊗ₖ
      ((π.kernel (t + 1)).comap (Function.uncurry (augHistOfPrefix t))
        (measurable_augHistOfPrefix t)) := by
  unfold augStepKernel; exact controlledStepKernel_def _ _ _ _

instance : IsMarkovKernel (augStepKernel ocp π t) :=
  isMarkovKernel_controlledStepKernel (measurable_augStep ocp) t

lemma lintegral_augStepKernel
    (ωPre : Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m))
    {f : AugState n × EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ su', f su' ∂(augStepKernel ocp π t ωPre) =
      ∫⁻ d, ∫⁻ u', f (augStep ocp (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
        ∂(π.kernel (t + 1) (augHistOfPrefix t ωPre
          (augStep ocp (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
            (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d)))
        ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))) :=
  lintegral_controlledStepKernel (measurable_augStep ocp) t ωPre hf

lemma integral_augStepKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ωPre : Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m))
    {f : AugState n × EuclideanSpace ℝ (Fin m) → E}
    (hf : Integrable f (augStepKernel ocp π t ωPre)) :
    ∫ su', f su' ∂(augStepKernel ocp π t ωPre) =
      ∫ d, ∫ u', f (augStep ocp (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u')
        ∂(π.kernel (t + 1) (augHistOfPrefix t ωPre
          (augStep ocp (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
            (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d)))
        ∂(ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q))) :=
  integral_controlledStepKernel (measurable_augStep ocp) t ωPre hf

end Step

section
variable (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet)

/-- Initial augmented state-control distribution at $t = 0$. -/
noncomputable def augInitMeasure : Measure (AugState n × EuclideanSpace ℝ (Fin m)) :=
  (Measure.dirac s₀).prod (π.kernel 0 (Fin.elim0, s₀))

lemma augInitMeasure_def :
    augInitMeasure ocp s₀ π = (Measure.dirac s₀).prod (π.kernel 0 (Fin.elim0, s₀)) := by
  unfold augInitMeasure; rfl

instance : IsProbabilityMeasure (augInitMeasure ocp s₀ π) := by
  rw [augInitMeasure_def]; infer_instance

end

/-- Probability distribution on `AugTraj n m` induced by $s_0$ and $\pi$. -/
noncomputable def augTrajLaw [IsDiscountedRiskOCP ocp] (s₀ : AugState n)
    (π : AugPolicy n m ocp.inputSet) : ProbabilityMeasure (AugTraj n m) :=
  ⟨Kernel.trajMeasure (X := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m))
    (augInitMeasure ocp s₀ π) (augStepKernel ocp π), inferInstance⟩

lemma augTrajLaw_def [IsDiscountedRiskOCP ocp]
    (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet) :
    (augTrajLaw ocp s₀ π).toMeasure =
      Kernel.trajMeasure (X := fun _ ↦ AugState n × EuclideanSpace ℝ (Fin m))
        (augInitMeasure ocp s₀ π) (augStepKernel ocp π) := by
  unfold augTrajLaw; rfl

end AugTrajDefs

section AugTrajLawAPI
variable {n m q : ℕ} {ocp : ChanceConstrainedOCP n m q} [IsDiscountedRiskOCP ocp]
  {s₀ : AugState n} {π : AugPolicy n m ocp.inputSet}

lemma augTrajLaw_map_zero :
    ((augTrajLaw ocp s₀ π).toMeasure).map (fun ω ↦ ω 0) = augInitMeasure ocp s₀ π := by
  rw [augTrajLaw_def, augInitMeasure_def]; exact trajMeasure_map_zero _ _

/-- Pushforward of `augTrajLaw` along the initial augmented state projection equals
$\delta_{s_0}$. -/
theorem augTrajLaw_map_zero_fst :
    ((augTrajLaw ocp s₀ π).toMeasure).map (fun ω ↦ (ω 0).1) = Measure.dirac s₀ := by
  rw [augTrajLaw_def, augInitMeasure_def]
  exact trajMeasure_map_zero_fst s₀ (π.kernel 0 (Fin.elim0, s₀)) (augStepKernel ocp π)

/-- Under `augTrajLaw`, the initial augmented state equals $s_0$ almost surely. -/
theorem augTrajLaw_ae_first_state : ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, (ω 0).1 = s₀ := by
  rw [augTrajLaw_def, augInitMeasure_def]
  exact trajMeasure_ae_first_state s₀ (π.kernel 0 (Fin.elim0, s₀)) (augStepKernel ocp π)

/-- Joint law of prefix up to $t$ and state-action pair at $t + 1$ under `augTrajLaw`. -/
theorem augTrajLaw_map_frestrictLe_succ (t : ℕ) :
    ((augTrajLaw ocp s₀ π).toMeasure).map (fun ω ↦ (frestrictLe t ω, ω (t + 1))) =
      (((augTrajLaw ocp s₀ π).toMeasure).map (frestrictLe t)) ⊗ₘ augStepKernel ocp π t := by
  rw [augTrajLaw_def]; exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure).symm

/-- Under `augTrajLaw`, all control inputs $u_t$ lie in `ocp.inputSet` almost surely. -/
theorem augTrajLaw_ae_inputSet :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t, (ω t).2 ∈ ocp.inputSet := by
  rw [augTrajLaw_def, augInitMeasure_def]
  exact trajMeasure_ae_inputSet s₀ ocp.distLaw ocp.inputSet
    (IsDiscountedRiskOCP.measurableSet_inputSet (ocp := ocp)) π.kernel π.supported_on_inputSet
    (isMarkovKernel_controlledStepKernel (measurable_augStep ocp))

/-- Under `augTrajLaw`, the auxiliary components $(\xi_{t+1}, \psi_{t+1}, \phi_{t+1})$ follow
the augmented transition rules almost surely at all time steps $t$. -/
theorem augTrajLaw_ae_step :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t,
      (ω (t + 1)).1.xi =
        ((ω t).1.xi && @decide ((ω (t + 1)).1.x ∈ ocp.safeSet) (Classical.propDecidable _)) ∧
      (ω (t + 1)).1.psi =
        ((ω t).1.xi && !(@decide ((ω (t + 1)).1.x ∈ ocp.safeSet) (Classical.propDecidable _))) ∧
      (ω (t + 1)).1.phi = gammaPhi ocp (ω t).1.phi := by
  rw [ae_all_iff]; intro t
  let P : (Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m)) ×
      (AugState n × EuclideanSpace ℝ (Fin m)) → Prop := fun p ↦
    p.2.1.xi = ((p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.xi &&
      @decide (p.2.1.x ∈ ocp.safeSet) (Classical.propDecidable _)) ∧
    p.2.1.psi = ((p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.xi &&
      !(@decide (p.2.1.x ∈ ocp.safeSet) (Classical.propDecidable _))) ∧
    p.2.1.phi = gammaPhi ocp (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.phi
  have hP : MeasurableSet {p | P p} := by
    have m_dec := (measurable_safeSet_decide ocp).comp
      (by fun_prop : Measurable (fun p : (Π _ : Finset.Iic t,
        AugState n × EuclideanSpace ℝ (Fin m)) × (AugState n × EuclideanSpace ℝ (Fin m)) ↦ p.2.1.x))
    have m_xi0 : Measurable (fun p : (Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m)) ×
        (AugState n × EuclideanSpace ℝ (Fin m)) ↦ (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.xi) := by
      fun_prop
    exact (measurableSet_eq_fun (by fun_prop) ((measurable_of_countable
        (fun q : Bool × Bool ↦ q.1 && q.2)).comp (m_xi0.prodMk m_dec))).inter
      ((measurableSet_eq_fun (by fun_prop) ((measurable_of_countable
        (fun q : Bool × Bool ↦ q.1 && !q.2)).comp (m_xi0.prodMk m_dec))).inter
      (measurableSet_eq_fun (by fun_prop) ((measurable_gammaPhi ocp).comp (by fun_prop))))
  have hm : Measurable (fun ω : AugTraj n m ↦ (frestrictLe t ω, ω (t + 1))) :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  refine ae_iff.mpr ?_
  change (augTrajLaw ocp s₀ π).toMeasure ((fun ω ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' {p | P p}ᶜ) = 0
  rw [← Measure.map_apply hm hP.compl, augTrajLaw_map_frestrictLe_succ t,
    Measure.compProd_apply hP.compl]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hP.compl)).mpr ?_
  filter_upwards with ωPre
  rw [← lintegral_indicator_one (measurable_prodMk_left hP.compl),
    lintegral_augStepKernel ocp π t ωPre
      (measurable_one.indicator (measurable_prodMk_left hP.compl))]
  have hzero : ∀ d u', (Prod.mk ωPre ⁻¹' {p | P p}ᶜ).indicator (1 : AugState n × _ → ℝ≥0∞)
      (augStep ocp (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (ωPre ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 d, u') = 0 := fun d u' ↦
    Set.indicator_of_notMem (fun h ↦ (h : ¬ P (ωPre, (augStep ocp _ _ d, u'))) ⟨rfl, rfl, rfl⟩) 1
  simp_rw [hzero, lintegral_zero]; rfl

/-- Propositional characterization of the almost-sure step updates under `augTrajLaw`. -/
lemma augTrajLaw_ae_step_iff :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t,
      ((ω (t + 1)).1.xi = true ↔ (ω t).1.xi = true ∧ (ω (t + 1)).1.x ∈ ocp.safeSet) ∧
      ((ω (t + 1)).1.psi = true ↔ (ω t).1.xi = true ∧ (ω (t + 1)).1.x ∉ ocp.safeSet) ∧
      (ω (t + 1)).1.phi = gammaPhi ocp (ω t).1.phi := by
  filter_upwards [augTrajLaw_ae_step] with ω hω t
  obtain ⟨hxi, hpsi, hphi⟩ := hω t; refine ⟨?_, ?_, hphi⟩
  · rw [hxi, Bool.and_eq_true]; by_cases hx : (ω (t + 1)).1.x ∈ ocp.safeSet <;> simp [hx]
  · rw [hpsi, Bool.and_eq_true, Bool.not_eq_true']
    by_cases hx : (ω (t + 1)).1.x ∈ ocp.safeSet <;> simp [hx]

/-- Almost-sure geometric formula $\phi_t = \gamma^t \phi_0$ under `augTrajLaw`. -/
lemma augTrajLaw_ae_phi :
    ∀ᵐ ω ∂(augTrajLaw ocp s₀ π).toMeasure, ∀ t, ((ω t).1.phi : ℝ) = ocp.gamma ^ t * s₀.phi.1 := by
  filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step] with ω h0 hstep t
  induction t with
  | zero => simp [h0]
  | succ k ih => rw [(hstep k).2.2, gammaPhi_coe, ih, pow_succ', mul_assoc]

lemma augTrajLaw_lintegral_prefix (t : ℕ)
    {g : (Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m)) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (frestrictLe t ω) ∂(augTrajLaw ocp s₀ π).toMeasure =
      ∫⁻ ωPre, g ωPre ∂(((augTrajLaw ocp s₀ π).toMeasure).map (frestrictLe t)) :=
  (lintegral_map hg (measurable_frestrictLe t)).symm

/-- One-step Markov disintegration of a Bochner integral under `augTrajLaw`. -/
theorem augTrajLaw_integral_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ)
    {g : (Π _ : Finset.Iic t, AugState n × EuclideanSpace ℝ (Fin m)) →
      AugState n × EuclideanSpace ℝ (Fin m) → E}
    (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hg : Integrable (fun ω ↦ g (frestrictLe t ω) (ω (t + 1))) (augTrajLaw ocp s₀ π).toMeasure) :
    ∫ ω, g (frestrictLe t ω) (ω (t + 1)) ∂(augTrajLaw ocp s₀ π).toMeasure =
      ∫ ωPre, ∫ su', g ωPre su' ∂(augStepKernel ocp π t ωPre)
        ∂(((augTrajLaw ocp s₀ π).toMeasure).map (frestrictLe t)) := by
  rw [augTrajLaw_def]
  exact trajMeasure_integral_step (augInitMeasure ocp s₀ π) (augStepKernel ocp π) t hg_sm hg

end AugTrajLawAPI

/-! ### 4. Augmented Cost, Risk, Feasibility, Lagrangian, Dual, and Perturbation -/

section AugObjectives
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]

section
variable (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet)

/-- Extended-real augmented performance cost $V^\pi_\text{cost}(s_0)$. -/
noncomputable def augCostₑ : EReal :=
  ((∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)
    ∂(augTrajLaw ocp s₀ π).toMeasure : ℝ≥0∞) : EReal)

lemma augCostₑ_def : augCostₑ ocp s₀ π =
    ((∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)
      ∂(augTrajLaw ocp s₀ π).toMeasure : ℝ≥0∞) : EReal) := by
  unfold augCostₑ; rfl

/-- Real-valued augmented performance cost $V^\pi_\text{cost}(s_0)$. -/
noncomputable def augCost : ℝ := (augCostₑ ocp s₀ π).toReal

lemma augCost_def : augCost ocp s₀ π = (augCostₑ ocp s₀ π).toReal := by
  unfold augCost; rfl

lemma augCostₑ_nonneg : 0 ≤ augCostₑ ocp s₀ π := EReal.coe_ennreal_nonneg _
lemma augCost_nonneg : 0 ≤ augCost ocp s₀ π := EReal.toReal_nonneg (augCostₑ_nonneg ocp s₀ π)

/-- Extended nonnegative additive risk $V^\pi_\text{risk}(s_0) =
\mathbb{E}_d^\pi[\sum_{t=0}^\infty \psi_t]$. -/
noncomputable def augRiskENN : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0) ∂(augTrajLaw ocp s₀ π).toMeasure

lemma augRiskENN_def : augRiskENN ocp s₀ π =
    ∫⁻ ω, ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)
      ∂(augTrajLaw ocp s₀ π).toMeasure := by
  unfold augRiskENN; rfl

/-- Real-valued additive risk $V^\pi_\text{risk}(s_0)$. -/
noncomputable def augRisk : ℝ := (augRiskENN ocp s₀ π).toReal

lemma augRisk_def : augRisk ocp s₀ π = (augRiskENN ocp s₀ π).toReal := by
  unfold augRisk; rfl

end

private lemma augTraj_psi_succ_eq_false_of_xi_false {ω : AugTraj n m}
    (hstep : ∀ t,
      ((ω (t + 1)).1.xi = true ↔ (ω t).1.xi = true ∧ (ω (t + 1)).1.x ∈ ocp.safeSet) ∧
      ((ω (t + 1)).1.psi = true ↔ (ω t).1.xi = true ∧ (ω (t + 1)).1.x ∉ ocp.safeSet) ∧
      (ω (t + 1)).1.phi = gammaPhi ocp (ω t).1.phi)
    {k : ℕ} (hxi : (ω k).1.xi = false) :
    ∀ j : ℕ, (ω (k + j)).1.xi = false ∧ (ω (k + j + 1)).1.psi = false := by
  intro j; induction j with
  | zero => exact ⟨hxi, Bool.eq_false_iff.mpr fun h ↦ by
      have := ((hstep k).2.1).mp h; rw [hxi] at this; exact Bool.false_ne_true this.1⟩
  | succ m ih =>
    have hm : (ω (k + m + 1)).1.xi = false := Bool.eq_false_iff.mpr fun h ↦ by
      have := ((hstep (k + m)).1).mp h; rw [ih.1] at this; exact Bool.false_ne_true this.1
    exact ⟨hm, Bool.eq_false_iff.mpr fun h ↦ by
      have := ((hstep (k + m + 1)).2.1).mp h; rw [hm] at this; exact Bool.false_ne_true this.1⟩

private lemma augTraj_tsum_psi_le {s₀ : AugState n} {ω : AugTraj n m} (h0 : (ω 0).1 = s₀)
    (hstep : ∀ t,
      ((ω (t + 1)).1.xi = true ↔ (ω t).1.xi = true ∧ (ω (t + 1)).1.x ∈ ocp.safeSet) ∧
      ((ω (t + 1)).1.psi = true ↔ (ω t).1.xi = true ∧ (ω (t + 1)).1.x ∉ ocp.safeSet) ∧
      (ω (t + 1)).1.phi = gammaPhi ocp (ω t).1.phi) :
    (∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) ≤
      (if s₀.psi then (1 : ℝ≥0∞) else 0) + (if s₀.xi then (1 : ℝ≥0∞) else 0) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]; refine add_le_add (by simp [h0]) ?_
  have huniq : ∀ {a b : ℕ}, a < b → (ω (a + 1)).1.psi = true → (ω (b + 1)).1.psi = false := by
    intro a b hab ha; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have haXi : (ω (a + 1)).1.xi = false := Bool.eq_false_iff.mpr fun hxiT ↦
      (((hstep a).2.1).mp ha).2 (((hstep a).1).mp hxiT).2
    have hinv := (augTraj_psi_succ_eq_false_of_xi_false ocp hstep haXi d).2
    have heq : a + 1 + d + 1 = a + d + 1 + 1 := by omega
    rwa [← heq]
  by_cases hxi0 : s₀.xi = true
  · by_cases hex : ∃ k : ℕ, (ω (k + 1)).1.psi = true
    · obtain ⟨k, hk⟩ := hex
      have hsub : ∀ j ≠ k, (if (ω (j + 1)).1.psi then (1 : ℝ≥0∞) else 0) = 0 := fun j hjk ↦ by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · simp [Bool.eq_false_iff.mpr fun hjT ↦ by
            have := huniq hlt hjT; rw [this] at hk; exact Bool.false_ne_true hk]
        · simp [huniq hgt hk]
      rw [tsum_eq_single k hsub]; simp [hk, hxi0]
    · push Not at hex
      have hzero : ∀ k : ℕ, (if (ω (k + 1)).1.psi then (1 : ℝ≥0∞) else 0) = 0 :=
        fun k ↦ by simp [Bool.eq_false_iff.mpr (hex k)]
      simp [hzero]
  · have hxiFalse : (ω 0).1.xi = false := h0 ▸ Bool.eq_false_iff.mpr hxi0
    have hzero : ∀ k : ℕ, (if (ω (k + 1)).1.psi then (1 : ℝ≥0∞) else 0) = 0 := fun k ↦ by
      have hk := (augTraj_psi_succ_eq_false_of_xi_false ocp hstep hxiFalse k).2
      rw [zero_add] at hk; simp [hk]
    simp [hzero]

private lemma augRiskENN_le_psi_add_xi (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet) :
    augRiskENN ocp s₀ π ≤
      (if s₀.psi then (1 : ℝ≥0∞) else 0) + (if s₀.xi then (1 : ℝ≥0∞) else 0) := by
  rw [augRiskENN_def]
  refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff] with ω h0 hstep
  exact augTraj_tsum_psi_le ocp h0 hstep

private lemma augRiskENN_eq_const_of_xi_false {s₀ : AugState n} (hxi : s₀.xi = false)
    (π : AugPolicy n m ocp.inputSet) : augRiskENN ocp s₀ π = if s₀.psi then 1 else 0 := by
  rw [augRiskENN_def]
  have hae : (fun ω : AugTraj n m ↦ ∑' t : ℕ, (if (ω t).1.psi then (1 : ℝ≥0∞) else 0)) =ᵐ[
      (augTrajLaw ocp s₀ π).toMeasure] fun _ ↦ (if s₀.psi then 1 else 0) := by
    filter_upwards [augTrajLaw_ae_first_state, augTrajLaw_ae_step_iff] with ω h0 hstep
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have hzero : ∀ k : ℕ, (if (ω (k + 1)).1.psi then (1 : ℝ≥0∞) else 0) = 0 := fun k ↦ by
      have hk := (augTraj_psi_succ_eq_false_of_xi_false ocp hstep (h0 ▸ hxi) k).2
      rw [zero_add] at hk; simp [hk]
    simp [h0, hzero]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

section
variable (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet)

/-- Universal upper bound `augRiskENN ≤ 2` on all augmented states. -/
theorem augRiskENN_le_two : augRiskENN ocp s₀ π ≤ 2 :=
  (augRiskENN_le_psi_add_xi ocp s₀ π).trans <|
    (add_le_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)).trans_eq one_add_one_eq_two

lemma augRiskENN_ne_top : augRiskENN ocp s₀ π ≠ ⊤ :=
  ((augRiskENN_le_two ocp s₀ π).trans_lt (by norm_num)).ne

lemma augRisk_nonneg : 0 ≤ augRisk ocp s₀ π := ENNReal.toReal_nonneg

/-- Universal bound `augRisk ≤ 2` on all augmented states. -/
theorem augRisk_le_two : augRisk ocp s₀ π ≤ 2 := by
  rw [augRisk_def]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using augRiskENN_le_two ocp s₀ π)

end

section
variable {s₀ : AugState n} (π : AugPolicy n m ocp.inputSet)

/-- Unit upper bound `augRiskENN ≤ 1` when $\neg(s_0.\xi \land s_0.\psi)$. -/
theorem augRiskENN_le_one_of_not_both (hs₀ : ¬(s₀.xi = true ∧ s₀.psi = true)) :
    augRiskENN ocp s₀ π ≤ 1 :=
  (augRiskENN_le_psi_add_xi ocp s₀ π).trans (by cases h1 : s₀.xi <;> cases h2 : s₀.psi <;> simp_all)

/-- Unit upper bound `augRisk ≤ 1` whenever $\neg(s_0.\xi \land s_0.\psi)$. -/
theorem augRisk_le_one_of_not_both (hs₀ : ¬(s₀.xi = true ∧ s₀.psi = true)) :
    augRisk ocp s₀ π ≤ 1 := by
  rw [augRisk_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using augRiskENN_le_one_of_not_both ocp π hs₀)

/-- If $\xi_0 = \mathrm{false}$ and $\psi_0 = \mathrm{true}$, then `augRisk` equals $1$. -/
theorem augRisk_eq_one_of_psi_of_not_xi (hxi : s₀.xi = false) (hpsi : s₀.psi = true) :
    augRisk ocp s₀ π = 1 := by
  rw [augRisk_def, augRiskENN_eq_const_of_xi_false ocp hxi π, hpsi]; simp

/-- If $\xi_0 = \mathrm{false}$ and $\psi_0 = \mathrm{false}$, then `augRisk` equals $0$. -/
theorem augRisk_eq_zero_of_not_xi_of_not_psi (hxi : s₀.xi = false) (hpsi : s₀.psi = false) :
    augRisk ocp s₀ π = 0 := by
  rw [augRisk_def, augRiskENN_eq_const_of_xi_false ocp hxi π, hpsi]; simp

end

section
variable [IsBoundedStageCost ocp] (s₀ : AugState n) (π : AugPolicy n m ocp.inputSet)

/-- Extended-real geometric-series upper bound on `augCostₑ`. -/
theorem augCostₑ_le : augCostₑ ocp s₀ π ≤
    ((ENNReal.ofReal (stageCostBound ocp / (1 - ocp.gamma)) : ℝ≥0∞) : EReal) := by
  rw [augCostₑ_def]; refine discountedCostₑ_le_of_ae ocp (augTrajLaw ocp s₀ π).toMeasure ?_
  filter_upwards [augTrajLaw_ae_phi] with ω hphi
  rw [← ennreal_tsum_gamma_bound ocp]
  refine tsum_le_tsum fun t ↦ ENNReal.ofReal_le_ofReal ?_
  rw [hphi t]
  have hphiLe : ocp.gamma ^ t * s₀.phi.1 ≤ ocp.gamma ^ t :=
    mul_le_of_le_one_right (pow_nonneg (IsDiscountedRiskOCP.gamma_nonneg ocp) t) s₀.phi.2.2
  exact (mul_le_mul_of_nonneg_right hphiLe (IsDiscountedRiskOCP.stageCost_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left (stageCost_le_stageCostBound ocp _ _)
      (pow_nonneg (IsDiscountedRiskOCP.gamma_nonneg ocp) t))

/-- Finiteness of `augCostₑ` under `IsBoundedStageCost`. -/
theorem augCostₑ_lt_top : augCostₑ ocp s₀ π < ⊤ :=
  (augCostₑ_le ocp s₀ π).trans_lt
    ((EReal.coe_ennreal_lt_coe_ennreal_iff).mpr ENNReal.ofReal_lt_top)

/-- Discounted geometric-series bound on `augCost`. -/
theorem augCost_le : augCost ocp s₀ π ≤ stageCostBound ocp / (1 - ocp.gamma) := by
  rw [augCost_def]
  exact toReal_cost_le_of_costₑ_le ocp (by rw [augCostₑ_def]; exact EReal.coe_ennreal_ne_bot _)
    (augCostₑ_le ocp s₀ π)

end

section
variable (s₀ : AugState n)

/-- Set of augmented policies satisfying $V^\pi_\text{risk}(s_0) \le \varepsilon$. -/
def augFeasiblePolicies : Set (AugPolicy n m ocp.inputSet) := {π | augRisk ocp s₀ π ≤ ocp.eps}

lemma augFeasiblePolicies_def :
    augFeasiblePolicies ocp s₀ = {π | augRisk ocp s₀ π ≤ ocp.eps} := by
  unfold augFeasiblePolicies; rfl

@[simp, grind =] lemma mem_augFeasiblePolicies_iff (π : AugPolicy n m ocp.inputSet) :
    π ∈ augFeasiblePolicies ocp s₀ ↔ augRisk ocp s₀ π ≤ ocp.eps := by
  unfold augFeasiblePolicies; exact Iff.rfl

/-- Set of augmented initial states $s_0 \in \mathcal{S}$ at which the constrained MDP is
feasible. -/
def augFeasibleSet : Set (AugState n) := {s₀ | (augFeasiblePolicies ocp s₀).Nonempty}

lemma augFeasibleSet_def :
    augFeasibleSet ocp = {s₀ | (augFeasiblePolicies ocp s₀).Nonempty} := by
  unfold augFeasibleSet; rfl

@[simp, grind =] lemma mem_augFeasibleSet_iff :
    s₀ ∈ augFeasibleSet ocp ↔ (augFeasiblePolicies ocp s₀).Nonempty := by
  unfold augFeasibleSet; exact Iff.rfl

/-- Extended-real optimal value $V^\star(s_0)$ of the constrained augmented MDP. -/
noncomputable def augValₑ : EReal :=
  ⨅ (π : AugPolicy n m ocp.inputSet) (_ : augRisk ocp s₀ π ≤ ocp.eps), augCostₑ ocp s₀ π

lemma augValₑ_def : augValₑ ocp s₀ =
    ⨅ (π : AugPolicy n m ocp.inputSet) (_ : augRisk ocp s₀ π ≤ ocp.eps), augCostₑ ocp s₀ π := by
  unfold augValₑ; rfl

/-- Real-valued optimal value $V^\star(s_0)$ of the constrained augmented MDP. -/
noncomputable def augVal : ℝ := (augValₑ ocp s₀).toReal

lemma augVal_def : augVal ocp s₀ = (augValₑ ocp s₀).toReal := by
  unfold augVal; rfl

section
variable (π : AugPolicy n m ocp.inputSet) (lam : ℝ)

/-- Extended-real Lagrangian $L(s_0, \pi, \lambda)$. -/
noncomputable def lagrangianₑ : EReal :=
  augCostₑ ocp s₀ π + ((lam * (augRisk ocp s₀ π - ocp.eps) : ℝ) : EReal)

lemma lagrangianₑ_def : lagrangianₑ ocp s₀ π lam =
    augCostₑ ocp s₀ π + ((lam * (augRisk ocp s₀ π - ocp.eps) : ℝ) : EReal) := by
  unfold lagrangianₑ; rfl

@[simp, grind =] lemma lagrangianₑ_apply : lagrangianₑ ocp s₀ π lam =
    augCostₑ ocp s₀ π + ((lam * (augRisk ocp s₀ π - ocp.eps) : ℝ) : EReal) := by
  unfold lagrangianₑ; rfl

/-- Real-valued Lagrangian $L(s_0, \pi, \lambda)$. -/
noncomputable def lagrangian : ℝ := (lagrangianₑ ocp s₀ π lam).toReal

lemma lagrangian_def : lagrangian ocp s₀ π lam = (lagrangianₑ ocp s₀ π lam).toReal := by
  unfold lagrangian; rfl

@[simp, grind =] lemma lagrangian_apply :
    lagrangian ocp s₀ π lam = (lagrangianₑ ocp s₀ π lam).toReal := by
  unfold lagrangian; rfl

end

section
variable (lam : ℝ)

/-- Extended-real dual function $\lambda \mapsto \inf_{\pi \in \Gamma} L(s_0, \pi, \lambda)$. -/
noncomputable def dualFnₑ : EReal :=
  ⨅ π : AugPolicy n m ocp.inputSet, lagrangianₑ ocp s₀ π lam

lemma dualFnₑ_def :
    dualFnₑ ocp s₀ lam = ⨅ π : AugPolicy n m ocp.inputSet, lagrangianₑ ocp s₀ π lam := by
  unfold dualFnₑ; rfl

@[simp, grind =] lemma dualFnₑ_apply :
    dualFnₑ ocp s₀ lam = ⨅ π : AugPolicy n m ocp.inputSet, lagrangianₑ ocp s₀ π lam := by
  unfold dualFnₑ; rfl

/-- Real-valued Lagrange dual function. -/
noncomputable def dualFn : ℝ := (dualFnₑ ocp s₀ lam).toReal

lemma dualFn_def : dualFn ocp s₀ lam = (dualFnₑ ocp s₀ lam).toReal := by
  unfold dualFn; rfl

@[simp, grind =] lemma dualFn_apply : dualFn ocp s₀ lam = (dualFnₑ ocp s₀ lam).toReal := by
  unfold dualFn; rfl

end

/-- Extended-real dual value $D^\star(s_0) = \sup_{\lambda \ge 0} \inf_\pi L(s_0, \pi, \lambda)$. -/
noncomputable def dualValₑ : EReal := ⨆ (lam : ℝ) (_ : 0 ≤ lam), dualFnₑ ocp s₀ lam

lemma dualValₑ_def : dualValₑ ocp s₀ = ⨆ (lam : ℝ) (_ : 0 ≤ lam), dualFnₑ ocp s₀ lam := by
  unfold dualValₑ; rfl

@[simp, grind =] lemma dualValₑ_apply :
    dualValₑ ocp s₀ = ⨆ (lam : ℝ) (_ : 0 ≤ lam), dualFnₑ ocp s₀ lam := by
  unfold dualValₑ; rfl

/-- Extended-real perturbation function $P_{s_0}(\eta)$. -/
noncomputable def perturbFnₑ (eta : ℝ) : EReal :=
  ⨅ (π : AugPolicy n m ocp.inputSet) (_ : augRisk ocp s₀ π ≤ ocp.eps + eta), augCostₑ ocp s₀ π

lemma perturbFnₑ_def (eta : ℝ) : perturbFnₑ ocp s₀ eta = ⨅ (π : AugPolicy n m ocp.inputSet)
    (_ : augRisk ocp s₀ π ≤ ocp.eps + eta), augCostₑ ocp s₀ π := by
  unfold perturbFnₑ; rfl

@[simp, grind =] lemma perturbFnₑ_apply (eta : ℝ) :
    perturbFnₑ ocp s₀ eta =
      ⨅ (π : AugPolicy n m ocp.inputSet) (_ : augRisk ocp s₀ π ≤ ocp.eps + eta),
        augCostₑ ocp s₀ π := by
  unfold perturbFnₑ; rfl

lemma perturbFnₑ_zero : perturbFnₑ ocp s₀ 0 = augValₑ ocp s₀ := by simp [augValₑ_def]

end

lemma lagrangianₑ_eq_coe {s₀ : AugState n} {π : AugPolicy n m ocp.inputSet}
    (hfin : augCostₑ ocp s₀ π < ⊤) (lam : ℝ) :
    lagrangianₑ ocp s₀ π lam =
      ((augCost ocp s₀ π + lam * (augRisk ocp s₀ π - ocp.eps) : ℝ) : EReal) := by
  rw [lagrangianₑ_apply, ← EReal.coe_toReal hfin.ne (EReal.coe_ennreal_ne_bot _), ← EReal.coe_add]
  rfl

lemma lagrangian_eq_add {s₀ : AugState n} {π : AugPolicy n m ocp.inputSet}
    (hfin : augCostₑ ocp s₀ π < ⊤) (lam : ℝ) :
    lagrangian ocp s₀ π lam = augCost ocp s₀ π + lam * (augRisk ocp s₀ π - ocp.eps) := by
  rw [lagrangian_apply, lagrangianₑ_eq_coe ocp hfin lam, EReal.toReal_coe]

end AugObjectives
end Papers.arxiv_2608_01151

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v1), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.ProductMeasure

import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Controlled Observation Model and Relaxed Sensor Mixture Kernels

This module formalizes the controlled dynamical system and sensor observation model, together with
the cemetery observation space extension, randomized sensor-activation mixture kernels, likelihood
density factorizations, and multi-stage trajectory and prefix observation kernels
(`arXiv:2603.26431v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.26431».controlledStateTraj`: unique forward Carathéodory state trajectory
  $x(t; u, \theta)$ of the controlled ODE $\dot{x}(t) = f(x(t), u(t), \theta, t)$ on $[0, T]$.
* `Papers.«arxiv-2603.26431».SensorObs`, `Papers.«arxiv-2603.26431».isSensorActive`,
  `Papers.«arxiv-2603.26431».obsConfig`, `Papers.«arxiv-2603.26431».configWeight`: extended
  single-sensor observation space $Y \cup \{c\}$, active-sensor indicator, stage configuration
  recovery $\eta(y_i)$, and Bernoulli product configuration weights $\pi_\eta(w)$.
* `Papers.«arxiv-2603.26431».kernelPi`, `Papers.«arxiv-2603.26431».additiveNoiseKernel`,
  `Papers.«arxiv-2603.26431».controlledObsKernel`, `Papers.«arxiv-2603.26431».configStageKernel`,
  `Papers.«arxiv-2603.26431».sensorMixtureKernel`, `Papers.«arxiv-2603.26431».stageObsKernel`,
  `Papers.«arxiv-2603.26431».trajObsKernel`, `Papers.«arxiv-2603.26431».prefixObsKernel`: finite
  product Markov kernels, additive-noise and ODE-coupled observation channels, fixed-configuration
  and relaxed stage observation kernels, and multi-stage trajectory and prefix kernels.

## Source correspondence

* Section 2.1 (`sections/general_settings.tex`, eqs. (1)–(5)) and Section 5.1
  (`sections/in_practice.tex`, eqs. (14)–(15)): controlled state trajectories, additive-noise
  sensor observations along controlled trajectories, cemetery observation space, configuration
  recovery and weights, fixed-configuration and relaxed sensor mixture kernels, and stage
  likelihood density factorization.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_26431

/-! ### Section 1: Controlled ODE state trajectories -/

section ControlledODE
variable {ι_x ι_u ι_θ : Type*} [Fintype ι_x]
  {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_u → EuclideanSpace ℝ ι_θ → ℝ →
    EuclideanSpace ℝ ι_x}
  {u : ℝ → EuclideanSpace ℝ ι_u} {θ : EuclideanSpace ℝ ι_θ} {T : ℝ} {k : ℝ → ℝ}

/-- The unique global Carathéodory state trajectory $x(\cdot; u, \theta)$ on $[0, T]$ solving the
controlled ODE $\dot{x}(t) = f(x(t), u(t), \theta, t)$ with initial state $x(0) = x_0$. -/
noncomputable def controlledStateTraj
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T k)
    (x₀ : EuclideanSpace ℝ ι_x) : ℝ → EuclideanSpace ℝ ι_x :=
  hf.forwardSol x₀

/-- Definitional unfolding of `controlledStateTraj` as `ODE.IsCaratheodoryLipschitzOn.forwardSol`.
-/
theorem controlledStateTraj_def
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T k)
    (x₀ : EuclideanSpace ℝ ι_x) :
    controlledStateTraj hf x₀ = hf.forwardSol x₀ := by rfl

@[simp, grind =]
theorem controlledStateTraj_zero
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T k)
    (x₀ : EuclideanSpace ℝ ι_x) :
    controlledStateTraj hf x₀ 0 = x₀ := hf.forwardSol_initial x₀

theorem continuousOn_controlledStateTraj
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T k)
    (x₀ : EuclideanSpace ℝ ι_x) :
    ContinuousOn (controlledStateTraj hf x₀) (Icc 0 T) := hf.continuousOn_forwardSol x₀

theorem absolutelyContinuousOnInterval_controlledStateTraj
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T k)
    (x₀ : EuclideanSpace ℝ ι_x) :
    AbsolutelyContinuousOnInterval (controlledStateTraj hf x₀) 0 T :=
  hf.absolutelyContinuousOnInterval_forwardSol x₀

theorem controlledStateTraj_eq_add_intervalIntegral
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T k)
    (x₀ : EuclideanSpace ℝ ι_x) :
    ∀ t ∈ Icc 0 T, controlledStateTraj hf x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t, f (controlledStateTraj hf x₀ s) (u s) θ s :=
  hf.forwardSol_eq_add_intervalIntegral x₀

theorem ae_hasDerivAt_controlledStateTraj
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T k)
    (x₀ : EuclideanSpace ℝ ι_x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (controlledStateTraj hf x₀) (f (controlledStateTraj hf x₀ t) (u t) θ t) t :=
  hf.ae_hasDerivAt_forwardSol x₀

theorem eqOn_controlledStateTraj_of_eq_add_intervalIntegral
    {x : ℝ → EuclideanSpace ℝ ι_x} {x₀ : EuclideanSpace ℝ ι_x}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T k)
    (hx : ContinuousOn x (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, f (x s) (u s) θ s) :
    EqOn x (controlledStateTraj hf x₀) (Icc 0 T) :=
  hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx hsol

end ControlledODE

/-! ### Section 2: Cemetery observation space, active configurations, and configuration weights -/

section CemeterySpace

/-- Extended single-sensor observation space $Y \cup \{c\}$, modeled as `Y ⊕ Unit`. -/
abbrev SensorObs (Y : Type*) : Type _ := Y ⊕ Unit

/-- The cemetery observation $c \in Y \cup \{c\}$ representing an inactive sensor channel. -/
def cemeteryObs {Y : Type*} : SensorObs Y := Sum.inr ()

@[simp, grind =]
theorem cemeteryObs_def {Y : Type*} : (cemeteryObs : SensorObs Y) = Sum.inr () := by rfl

private lemma borelSpace_sum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β] :
    BorelSpace (α ⊕ β) := ⟨by
  refine le_antisymm (fun s hs ↦ ?_) (MeasurableSpace.generateFrom_le fun U hU ↦ ?_)
  · rw [measurableSet_sum_iff] at hs
    let _ : MeasurableSpace (α ⊕ β) := borel (α ⊕ β)
    have _ : BorelSpace (α ⊕ β) := ⟨rfl⟩
    have h1 : @MeasurableSet (α ⊕ β) (borel (α ⊕ β)) (Sum.inl '' (Sum.inl ⁻¹' s)) :=
      (Topology.IsOpenEmbedding.inl (X := α) (Y := β)).measurableEmbedding.measurableSet_image.mpr
        hs.1
    have h2 : @MeasurableSet (α ⊕ β) (borel (α ⊕ β)) (Sum.inr '' (Sum.inr ⁻¹' s)) :=
      (Topology.IsOpenEmbedding.inr (X := α) (Y := β)).measurableEmbedding.measurableSet_image.mpr
        hs.2
    have heq : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext x; cases x <;> simp
    exact heq ▸ @MeasurableSet.union _ (borel (α ⊕ β)) _ _ h1 h2
  · rw [Set.mem_ofPred_eq, isOpen_sum_iff] at hU
    exact measurableSet_sum_iff.mpr ⟨hU.1.measurableSet, hU.2.measurableSet⟩⟩

scoped instance instBorelSpaceSum {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β] :
    BorelSpace (α ⊕ β) := borelSpace_sum

scoped instance instStandardBorelSpaceSum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] : StandardBorelSpace (α ⊕ β) := by
  let _ := upgradeStandardBorel α
  let _ := upgradeStandardBorel β
  have hb : @BorelSpace (α ⊕ β) _ Sum.instMeasurableSpace := borelSpace_sum
  exact @standardBorel_of_polish (α ⊕ β) Sum.instMeasurableSpace _ hb inferInstance

private lemma generateFrom_image_sum {α σ : Type*} {b : Set (Set α)} {G : Set (Set σ)}
    (f : α → σ) (hG_basic : ∀ w ∈ b, f '' w ∈ G) (hG_range : range f ∈ G)
    (hinj : Function.Injective f) {u : Set α}
    (hu : MeasurableSet[MeasurableSpace.generateFrom b] u) :
    MeasurableSet[MeasurableSpace.generateFrom G] (f '' u) := by
  induction hu with
  | basic w hw => exact MeasurableSpace.measurableSet_generateFrom (hG_basic w hw)
  | empty => simp
  | compl w _ ih =>
    have heq : (f '' wᶜ : Set σ) = range f \ f '' w := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, fun ⟨x', hx', hfeq⟩ ↦ hx (hinj hfeq ▸ hx')⟩
      · rintro ⟨⟨x, rfl⟩, hnot⟩; exact ⟨x, fun hx ↦ hnot ⟨x, hx, rfl⟩, rfl⟩
    exact heq ▸ (MeasurableSpace.measurableSet_generateFrom hG_range).diff ih
  | iUnion g _ ih => rw [image_iUnion]; exact MeasurableSet.iUnion ih

scoped instance instCountablyGeneratedSum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated α] [MeasurableSpace.CountablyGenerated β] :
    MeasurableSpace.CountablyGenerated (α ⊕ β) := by
  obtain ⟨bα, hbαc, hbα⟩ := ‹MeasurableSpace.CountablyGenerated α›
  obtain ⟨bβ, hbβc, hbβ⟩ := ‹MeasurableSpace.CountablyGenerated β›
  let G : Set (Set (α ⊕ β)) :=
    (fun s ↦ Sum.inl '' s) '' insert univ bα ∪ (fun t ↦ Sum.inr '' t) '' insert univ bβ
  refine ⟨G, ((hbαc.insert univ).image _).union ((hbβc.insert univ).image _), le_antisymm ?_ ?_⟩
  · intro s hs; rw [measurableSet_sum_iff] at hs
    have h1 := generateFrom_image_sum (G := G) (Sum.inl : α → α ⊕ β)
      (fun w hw ↦ Or.inl ⟨w, Or.inr hw, rfl⟩)
      (by rw [← image_univ]; exact Or.inl ⟨univ, Or.inl rfl, rfl⟩) Sum.inl_injective (hbα ▸ hs.1)
    have h2 := generateFrom_image_sum (G := G) (Sum.inr : β → α ⊕ β)
      (fun w hw ↦ Or.inr ⟨w, Or.inr hw, rfl⟩)
      (by rw [← image_univ]; exact Or.inr ⟨univ, Or.inl rfl, rfl⟩) Sum.inr_injective (hbβ ▸ hs.2)
    have heq : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      ext z; cases z <;> simp
    exact heq ▸ h1.union h2
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rcases hs with ⟨u, rfl | hu, rfl⟩ | ⟨v, rfl | hv, rfl⟩
    · exact MeasurableSet.inl_image .univ
    · exact MeasurableSet.inl_image (hbα ▸ MeasurableSpace.measurableSet_generateFrom hu)
    · exact MeasurableSet.inr_image .univ
    · exact MeasurableSet.inr_image (hbβ ▸ MeasurableSpace.measurableSet_generateFrom hv)

scoped instance instCountablyGeneratedPi {ι : Type*} [Countable ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace.CountablyGenerated (α i)] :
    MeasurableSpace.CountablyGenerated (∀ i, α i) := by
  choose b hbc hb using fun i ↦ (inferInstance : MeasurableSpace.CountablyGenerated (α i)).1
  let f (i : ι) : Set (Set (∀ j, α j)) := (preimage fun x ↦ x i) '' b i
  refine ⟨⋃ i, f i, countable_iUnion fun i ↦ (hbc i).image _, ?_⟩
  simp only [MeasurableSpace.pi, hb, MeasurableSpace.comap_generateFrom, f]
  refine le_antisymm
    (iSup_le fun i ↦ MeasurableSpace.generateFrom_mono
      (subset_iUnion (fun j ↦ (preimage fun x : ∀ k, α k ↦ x j) '' b j) i))
    (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
  rcases mem_iUnion.mp hs with ⟨i, hi⟩
  exact le_iSup
    (fun j ↦ MeasurableSpace.generateFrom ((preimage fun x : ∀ k, α k ↦ x j) '' b j)) i _
    (MeasurableSpace.measurableSet_generateFrom hi)

/-- Single-sensor activation indicator $\mathbf{1}_{\{y \neq c\}}$. -/
def isSensorActive {Y : Type*} : SensorObs Y → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

theorem isSensorActive_def {Y : Type*} (z : SensorObs Y) :
    isSensorActive z = Sum.elim (fun _ ↦ true) (fun _ ↦ false) z := by cases z <;> rfl
@[simp, grind =] theorem isSensorActive_inl {Y : Type*} (y : Y) :
    isSensorActive (Sum.inl y : SensorObs Y) = true := by rfl
@[simp, grind =] theorem isSensorActive_inr {Y : Type*} (u : Unit) :
    isSensorActive (Sum.inr u : SensorObs Y) = false := by rfl
@[grind =] theorem isSensorActive_cemeteryObs {Y : Type*} :
    isSensorActive (cemeteryObs : SensorObs Y) = false := by rfl
theorem isSensorActive_eq_false_iff {Y : Type*} {z : SensorObs Y} :
    isSensorActive z = false ↔ z = Sum.inr () := by cases z <;> simp
theorem isSensorActive_eq_true_iff {Y : Type*} {z : SensorObs Y} :
    isSensorActive z = true ↔ ∃ y : Y, z = Sum.inl y := by cases z <;> simp
@[fun_prop] theorem measurable_isSensorActive {Y : Type*} [MeasurableSpace Y] :
    Measurable (isSensorActive (Y := Y)) := measurable_fun_sum measurable_const measurable_const

/-- Stage sensor configuration $\eta(y_i) \in \{0, 1\}^d$ recovered from $y_i \in (Y \cup \{c\})^d$.
-/
def obsConfig {d Y : Type*} (y : d → SensorObs Y) : d → Bool := fun j ↦ isSensorActive (y j)
theorem obsConfig_def {d Y : Type*} (y : d → SensorObs Y) :
    obsConfig y = fun j ↦ isSensorActive (y j) := by rfl
@[simp, grind =] theorem obsConfig_apply {d Y : Type*} (y : d → SensorObs Y) (j : d) :
    obsConfig y j = isSensorActive (y j) := by rfl
theorem obsConfig_inl_comp {d Y : Type*} (y : d → Y) :
    obsConfig (fun j ↦ (Sum.inl (y j) : SensorObs Y)) = fun _ ↦ true := by ext j; simp
@[simp, grind =] theorem obsConfig_const_inr {d Y : Type*} :
    obsConfig (fun _ : d ↦ (Sum.inr () : SensorObs Y)) = fun _ ↦ false := by ext j; simp
@[grind =] theorem obsConfig_const_cemeteryObs {d Y : Type*} :
    obsConfig (fun _ : d ↦ (cemeteryObs : SensorObs Y)) = fun _ ↦ false := by ext j; simp
@[fun_prop] theorem measurable_obsConfig {d Y : Type*} [MeasurableSpace Y] :
    Measurable (obsConfig (d := d) (Y := Y)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_isSensorActive.comp (measurable_pi_apply j)

/-- Configuration weight $\pi_\eta(w) = \prod_{j} w_j^{\eta_j} (1 - w_j)^{1 - \eta_j}$. -/
def configWeight {d : Type*} [Fintype d] (w : d → ℝ) (η : d → Bool) : ℝ :=
  ∏ j : d, if η j then w j else 1 - w j
theorem configWeight_def {d : Type*} [Fintype d] (w : d → ℝ) (η : d → Bool) :
    configWeight w η = ∏ j : d, if η j then w j else 1 - w j := by rfl
theorem configWeight_nonneg {d : Type*} [Fintype d] {w : d → ℝ}
    (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) (η : d → Bool) : 0 ≤ configWeight w η :=
  Finset.prod_nonneg fun j _ ↦ by rcases hw j with ⟨h0, h1⟩; cases η j <;> simp <;> linarith

/-- Exact algebraic partition of unity $\sum_{\eta \in \{0,1\}^d} \pi_\eta(w) = 1$. -/
@[simp, grind =]
theorem sum_configWeight_eq_one {d : Type*} [Fintype d] [DecidableEq d] (w : d → ℝ) :
    ∑ η : d → Bool, configWeight w η = 1 := by
  calc ∑ η : d → Bool, ∏ j : d, (if η j = true then w j else 1 - w j)
    _ = ∏ j : d, ∑ b : Bool, (if b = true then w j else 1 - w j) :=
        (Fintype.prod_sum fun j (b : Bool) ↦ if b = true then w j else 1 - w j).symm
    _ = ∏ _ : d, (1 : ℝ) := Finset.prod_congr rfl fun j _ ↦ by simp
    _ = 1 := Finset.prod_const_one

theorem configWeight_le_one {d : Type*} [Fintype d] {w : d → ℝ}
    (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) (η : d → Bool) : configWeight w η ≤ 1 := by
  classical
  exact sum_configWeight_eq_one w ▸
    Finset.single_le_sum (fun η' _ ↦ configWeight_nonneg hw η') (Finset.mem_univ η)

theorem configWeight_boolIndicator {d : Type*} [Fintype d] (b η : d → Bool) [Decidable (η = b)] :
    configWeight (fun j ↦ if b j then (1 : ℝ) else 0) η = if η = b then 1 else 0 := by
  split_ifs with h
  · subst h; exact Finset.prod_eq_one fun j _ ↦ by cases hη : η j <;> simp [hη]
  · have hex : ∃ j, η j ≠ b j := by by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀)
      (by cases hb : b j₀ <;> cases hη : η j₀ <;> simp_all)

theorem configWeight_of_binary {d : Type*} [Fintype d] {w : d → ℝ}
    (hw : ∀ j, w j = 0 ∨ w j = 1) (η : d → Bool)
    [Decidable (η = fun j ↦ decide (w j = 1))] :
    configWeight w η = if η = (fun j ↦ decide (w j = 1)) then 1 else 0 := by
  have hw_eq : w = fun j ↦ if decide (w j = 1) then (1 : ℝ) else 0 := by
    ext j; rcases hw j with h0 | h1 <;> simp [‹_›]
  conv_lhs => rw [hw_eq]
  exact configWeight_boolIndicator (fun j ↦ decide (w j = 1)) η

@[simp, grind =] theorem configWeight_zero {d : Type*} [Fintype d] (η : d → Bool)
    [Decidable (η = fun _ ↦ false)] :
    configWeight (0 : d → ℝ) η = if η = (fun _ ↦ false) then 1 else 0 := by
  have h0 : (0 : d → ℝ) = fun _ ↦ if false then (1 : ℝ) else 0 := by ext; simp
  exact h0 ▸ configWeight_boolIndicator (fun _ : d ↦ false) η

@[simp, grind =] theorem configWeight_one {d : Type*} [Fintype d] (η : d → Bool)
    [Decidable (η = fun _ ↦ true)] :
    configWeight (fun _ : d ↦ (1 : ℝ)) η = if η = (fun _ ↦ true) then 1 else 0 := by
  simpa using configWeight_boolIndicator (fun _ : d ↦ true) η

end CemeterySpace

/-! ### Section 3: Stage observation kernels and multi-stage trajectory kernels -/

section StageAndTrajectoryKernels

section KernelPi
variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- Finite indexed product of Markov kernels
$\kappa : \forall i, \mathrm{Kernel}\,\Theta\,(\alpha_i)$ modeling conditionally independent
channels given $\theta \in \Theta$. -/
noncomputable def kernelPi (κ : ∀ i, Kernel Θ (α i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel Θ (∀ i, α i) where
  toFun θ := Measure.pi fun i ↦ κ i θ
  measurable' := by
    have hprob (i : ι) : Measurable fun θ ↦
        (⟨κ i θ, IsMarkovKernel.isProbabilityMeasure θ⟩ : ProbabilityMeasure (α i)) :=
      (κ i).measurable.subtype_mk
    exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure _ hprob

@[simp, grind =] theorem kernelPi_apply (κ : ∀ i, Kernel Θ (α i)) [∀ i, IsMarkovKernel (κ i)]
    (θ : Θ) : kernelPi κ θ = Measure.pi fun i ↦ κ i θ := by rfl
instance isMarkovKernel_kernelPi (κ : ∀ i, Kernel Θ (α i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (kernelPi κ) := ⟨fun θ ↦ by rw [kernelPi_apply]; infer_instance⟩
@[grind =] theorem kernelPi_pi (κ : ∀ i, Kernel Θ (α i)) [∀ i, IsMarkovKernel (κ i)]
    (θ : Θ) (s : ∀ i, Set (α i)) : kernelPi κ θ (univ.pi s) = ∏ i, κ i θ (s i) := by
  rw [kernelPi_apply, Measure.pi_pi]

theorem kernelPi_map_eval (κ : ∀ i, Kernel Θ (α i)) [∀ i, IsMarkovKernel (κ i)] (i : ι) :
    (kernelPi κ).map (fun x ↦ x i) = κ i := by
  ext θ; rw [Kernel.map_apply _ (measurable_pi_apply i), kernelPi_apply,
    (measurePreserving_eval (fun j ↦ κ j θ) i).map_eq]

theorem kernelPi_map_comp_embedding {ι' : Type*} [Fintype ι'] (κ : ∀ i, Kernel Θ (α i))
    [∀ i, IsMarkovKernel (κ i)] (e : ι' ↪ ι) :
    (kernelPi κ).map (fun x j ↦ x (e j)) = kernelPi (fun j ↦ κ (e j)) := by
  ext θ
  have hm : Measurable (fun (x : ∀ i, α i) (j : ι') ↦ x (e j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)
  rw [Kernel.map_apply _ hm, kernelPi_apply, kernelPi_apply,
    (TauCeti.measurePreserving_pi_comp_embedding (fun i ↦ κ i θ) e).map_eq]

theorem kernelPi_const (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] :
    kernelPi (fun i ↦ Kernel.const Θ (μ i)) = Kernel.const Θ (Measure.pi μ) := by
  ext θ; simp [kernelPi_apply]

end KernelPi

/-- Scalar multiplication of a kernel by a constant nonnegative extended-real weight. -/
noncomputable def scaleKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (κ : Kernel α β) : Kernel α β where
  toFun a := c • κ a
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [smul_apply, smul_eq_mul]; exact measurable_const.mul (κ.measurable_coe hs)
@[simp, grind =] theorem scaleKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (κ : Kernel α β) (a : α) : scaleKernel c κ a = c • κ a := by rfl
@[simp, grind =] theorem scaleKernel_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : scaleKernel 0 κ = 0 := by ext a; simp [scaleKernel_apply]
@[simp, grind =] theorem scaleKernel_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : scaleKernel 1 κ = κ := by ext a; simp [scaleKernel_apply]

/-- Additive-noise single-sensor active observation kernel on a measurable additive group $Y$. -/
noncomputable def additiveNoiseKernel {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    [Add Y] [MeasurableAdd₂ Y] {g : Θ → Y} (hg : Measurable g) (ν : Measure Y) [SFinite ν] :
    Kernel Θ Y where
  toFun θ := ν.map (fun ε ↦ g θ + ε)
  measurable' := TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
    ((hg.comp measurable_fst).add measurable_snd)

@[simp, grind =]
theorem additiveNoiseKernel_apply {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    [Add Y] [MeasurableAdd₂ Y] {g : Θ → Y} (hg : Measurable g) (ν : Measure Y) [SFinite ν]
    (θ : Θ) : additiveNoiseKernel hg ν θ = ν.map (fun ε ↦ g θ + ε) := by rfl

instance isMarkovKernel_additiveNoiseKernel {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    [Add Y] [MeasurableAdd₂ Y] {g : Θ → Y} (hg : Measurable g) (ν : Measure Y)
    [IsProbabilityMeasure ν] : IsMarkovKernel (additiveNoiseKernel hg ν) :=
  ⟨fun θ ↦ by rw [additiveNoiseKernel_apply]; infer_instance⟩

/-- Density representation of `additiveNoiseKernel` with respect to a left-invariant reference
measure $\mu_{\mathrm{ref}}$. -/
theorem additiveNoiseKernel_withDensity_eq {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    [AddCommGroup Y] [MeasurableAdd₂ Y] {g : Θ → Y} (hg : Measurable g)
    (μ_ref : Measure Y) [μ_ref.IsAddLeftInvariant]
    {p_ε : Y → ℝ≥0∞} [SFinite (μ_ref.withDensity p_ε)] (θ : Θ) :
    additiveNoiseKernel hg (μ_ref.withDensity p_ε) θ =
      μ_ref.withDensity (fun y ↦ p_ε (y - g θ)) := by
  rw [additiveNoiseKernel_apply]
  simpa only [MeasurableEquiv.coe_addLeft, MeasurableEquiv.symm_addLeft, map_add_left_eq_self,
    neg_add_eq_sub] using MeasurableEquiv.map_withDensity (MeasurableEquiv.addLeft (g θ)) μ_ref p_ε

section ControlledObsKernel
variable {ι_x ι_u ι_θ ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
  {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_u → EuclideanSpace ℝ ι_θ → ℝ →
    EuclideanSpace ℝ ι_x}
  {u : ℝ → EuclideanSpace ℝ ι_u} {T : ℝ} {k : EuclideanSpace ℝ ι_θ → ℝ → ℝ}

/-- Active single-sensor additive-noise observation kernel at sampling time $t_i$ along the
controlled ODE trajectory $x(\cdot; u, \theta)$, modeling
$y_{i, d} = h_d(x(t_i; u, \theta)) + \varepsilon_{i, d}$. -/
noncomputable def controlledObsKernel
    (hf : ∀ θ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T (k θ))
    (x₀ : EuclideanSpace ℝ ι_x) (t_i : ℝ)
    {h_d : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y} (hh : Measurable h_d)
    (hx : Measurable fun θ ↦ controlledStateTraj (hf θ) x₀ t_i)
    (ν : Measure (EuclideanSpace ℝ ι_y)) [SFinite ν] :
    Kernel (EuclideanSpace ℝ ι_θ) (EuclideanSpace ℝ ι_y) :=
  additiveNoiseKernel (hh.comp hx) ν

theorem controlledObsKernel_def
    (hf : ∀ θ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T (k θ))
    (x₀ : EuclideanSpace ℝ ι_x) (t_i : ℝ)
    {h_d : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y} (hh : Measurable h_d)
    (hx : Measurable fun θ ↦ controlledStateTraj (hf θ) x₀ t_i)
    (ν : Measure (EuclideanSpace ℝ ι_y)) [SFinite ν] :
    controlledObsKernel hf x₀ t_i hh hx ν = additiveNoiseKernel (hh.comp hx) ν := by rfl

@[simp, grind =]
theorem controlledObsKernel_apply
    (hf : ∀ θ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T (k θ))
    (x₀ : EuclideanSpace ℝ ι_x) (t_i : ℝ)
    {h_d : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y} (hh : Measurable h_d)
    (hx : Measurable fun θ ↦ controlledStateTraj (hf θ) x₀ t_i)
    (ν : Measure (EuclideanSpace ℝ ι_y)) [SFinite ν] (θ : EuclideanSpace ℝ ι_θ) :
    controlledObsKernel hf x₀ t_i hh hx ν θ =
      ν.map (fun ε ↦ h_d (controlledStateTraj (hf θ) x₀ t_i) + ε) := by rfl

instance isMarkovKernel_controlledObsKernel
    (hf : ∀ θ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T (k θ))
    (x₀ : EuclideanSpace ℝ ι_x) (t_i : ℝ)
    {h_d : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y} (hh : Measurable h_d)
    (hx : Measurable fun θ ↦ controlledStateTraj (hf θ) x₀ t_i)
    (ν : Measure (EuclideanSpace ℝ ι_y)) [IsProbabilityMeasure ν] :
    IsMarkovKernel (controlledObsKernel hf x₀ t_i hh hx ν) := by
  rw [controlledObsKernel_def]; infer_instance

/-- Density representation of `controlledObsKernel` with respect to a left-invariant reference
measure $\mu_{\mathrm{ref}}$, giving shifted noise density
$y \mapsto p_\varepsilon(y - h_d(x(t_i; u, \theta)))$. -/
theorem controlledObsKernel_withDensity_eq
    (hf : ∀ θ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 T (k θ))
    (x₀ : EuclideanSpace ℝ ι_x) (t_i : ℝ)
    {h_d : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y} (hh : Measurable h_d)
    (hx : Measurable fun θ ↦ controlledStateTraj (hf θ) x₀ t_i)
    (μ_ref : Measure (EuclideanSpace ℝ ι_y)) [μ_ref.IsAddLeftInvariant]
    {p_ε : EuclideanSpace ℝ ι_y → ℝ≥0∞} [SFinite (μ_ref.withDensity p_ε)]
    (θ : EuclideanSpace ℝ ι_θ) :
    controlledObsKernel hf x₀ t_i hh hx (μ_ref.withDensity p_ε) θ =
      μ_ref.withDensity (fun y ↦ p_ε (y - h_d (controlledStateTraj (hf θ) x₀ t_i))) :=
  additiveNoiseKernel_withDensity_eq (hh.comp hx) μ_ref θ

end ControlledObsKernel

section SingleSensorKernels
variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]

/-- Single-sensor observation kernel under a fixed binary activation flag $b \in \mathrm{Bool}$. -/
noncomputable def sensorActivationKernel (κ : Kernel Θ Y) (b : Bool) : Kernel Θ (SensorObs Y) :=
  if b then κ.map Sum.inl else Kernel.const Θ (Measure.dirac (Sum.inr ()))

theorem sensorActivationKernel_def (κ : Kernel Θ Y) (b : Bool) :
    sensorActivationKernel κ b =
      if b then κ.map Sum.inl else Kernel.const Θ (Measure.dirac (Sum.inr ())) := by rfl

@[simp, grind =]
theorem sensorActivationKernel_true (κ : Kernel Θ Y) :
    sensorActivationKernel κ true = κ.map Sum.inl := by rfl

@[simp, grind =]
theorem sensorActivationKernel_false (κ : Kernel Θ Y) :
    sensorActivationKernel κ false = Kernel.const Θ (Measure.dirac (Sum.inr ())) := by rfl

instance isMarkovKernel_sensorActivationKernel (κ : Kernel Θ Y) [IsMarkovKernel κ] (b : Bool) :
    IsMarkovKernel (sensorActivationKernel κ b) := by
  cases b
  · rw [sensorActivationKernel_false]; infer_instance
  · rw [sensorActivationKernel_true]; exact Kernel.IsMarkovKernel.map κ measurable_inl

theorem sensorActivationKernel_apply (κ : Kernel Θ Y) (b : Bool) (θ : Θ) :
    sensorActivationKernel κ b θ =
      if b then (κ θ).map Sum.inl else Measure.dirac (Sum.inr ()) := by
  cases b <;> simp [sensorActivationKernel_false, sensorActivationKernel_true,
    Kernel.map_apply _ measurable_inl]

@[simp, grind =]
theorem sensorActivationKernel_isSensorActive_ne (κ : Kernel Θ Y) (b : Bool) (θ : Θ) :
    sensorActivationKernel κ b θ {z | isSensorActive z ≠ b} = 0 := by
  have hm : MeasurableSet {z : SensorObs Y | isSensorActive z ≠ b} :=
    measurable_isSensorActive (measurableSet_singleton b).compl
  cases b
  · rw [sensorActivationKernel_false, Kernel.const_apply, Measure.dirac_apply' _ hm]; simp
  · rw [sensorActivationKernel_true, Kernel.map_apply' _ measurable_inl θ hm]
    have hpre : Sum.inl ⁻¹' {z : SensorObs Y | isSensorActive z ≠ true} = (∅ : Set Y) := by
      ext y; simp
    rw [hpre, measure_empty]

end SingleSensorKernels

section StageKernels
variable {Θ d Y : Type*} [MeasurableSpace Θ] [Fintype d] [MeasurableSpace Y]

/-- Stage observation kernel under a fixed deterministic sensor configuration $\eta : d \to
\mathrm{Bool}$. -/
noncomputable def configStageKernel (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (η : d → Bool) : Kernel Θ (d → SensorObs Y) :=
  kernelPi fun j ↦ sensorActivationKernel (κ_act j) (η j)

theorem configStageKernel_def (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (η : d → Bool) :
    configStageKernel κ_act η = kernelPi fun j ↦ sensorActivationKernel (κ_act j) (η j) := by rfl

@[simp, grind =]
theorem configStageKernel_apply (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (η : d → Bool) (θ : Θ) :
    configStageKernel κ_act η θ =
      Measure.pi fun j ↦ sensorActivationKernel (κ_act j) (η j) θ := by
  rw [configStageKernel_def, kernelPi_apply]

instance isMarkovKernel_configStageKernel (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (η : d → Bool) : IsMarkovKernel (configStageKernel κ_act η) := by
  rw [configStageKernel_def]; infer_instance

@[grind =]
theorem configStageKernel_obsConfig_ne (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (η : d → Bool) (θ : Θ) :
    configStageKernel κ_act η θ {y | obsConfig y ≠ η} = 0 := by
  have hsub : {y : d → SensorObs Y | obsConfig y ≠ η} ⊆
      ⋃ j : d, eval j ⁻¹' {z : SensorObs Y | isSensorActive z ≠ η j} := fun y hy ↦ by
    rw [Set.mem_ofPred_eq] at hy
    have hex : ∃ j, obsConfig y j ≠ η j := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    rcases hex with ⟨j, hj⟩; exact mem_iUnion.mpr ⟨j, hj⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
  rw [configStageKernel_apply]
  exact Measure.pi_eval_preimage_null _ (sensorActivationKernel_isSensorActive_ne (κ_act j) (η j) θ)

theorem configStageKernel_obsConfig_eq (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (η η' : d → Bool) [Decidable (η' = η)] (θ : Θ) :
    configStageKernel κ_act η θ {y | obsConfig y = η'} = if η' = η then 1 else 0 := by
  have hm : MeasurableSet {y : d → SensorObs Y | obsConfig y = η'} :=
    measurable_obsConfig (measurableSet_singleton η')
  split_ifs with h
  · subst h
    have hcompl : ({y : d → SensorObs Y | obsConfig y = η'})ᶜ = {y | obsConfig y ≠ η'} := rfl
    exact (prob_compl_eq_zero_iff hm).mp (hcompl ▸ configStageKernel_obsConfig_ne ..)
  · refine measure_mono_null (fun y hy ↦ ?_) (configStageKernel_obsConfig_ne κ_act η θ)
    rw [Set.mem_ofPred_eq] at hy ⊢; exact hy ▸ h

@[simp, grind =]
theorem configStageKernel_map_obsConfig (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (η : d → Bool) :
    (configStageKernel κ_act η).map obsConfig = Kernel.const Θ (Measure.dirac η) := by
  classical
  ext θ s hs
  rw [Kernel.map_apply' _ measurable_obsConfig θ hs, Kernel.const_apply, Measure.dirac_apply' η hs]
  by_cases hη : η ∈ s
  · have hsub : ({y : d → SensorObs Y | obsConfig y = η} : Set (d → SensorObs Y)) ⊆
        obsConfig ⁻¹' s := fun y hy ↦ by
      rw [Set.mem_ofPred_eq] at hy; simpa only [mem_preimage, hy] using hη
    have heq : configStageKernel κ_act η θ {y | obsConfig y = η} = 1 := by
      simpa using configStageKernel_obsConfig_eq κ_act η η θ
    have h1 : (1 : ℝ≥0∞) ≤ configStageKernel κ_act η θ (obsConfig ⁻¹' s) := by
      rw [← heq]; exact measure_mono hsub
    simp only [indicator_of_mem hη, Pi.one_apply]
    exact le_antisymm prob_le_one h1
  · simp only [indicator_of_notMem hη]
    refine measure_mono_null (fun y hy ↦ ?_) (configStageKernel_obsConfig_ne κ_act η θ)
    rw [mem_preimage] at hy; rw [Set.mem_ofPred_eq]; intro heq; exact hη (heq ▸ hy)

@[simp, grind =]
theorem configStageKernel_const_false (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)] :
    configStageKernel κ_act (fun _ ↦ false) =
      Kernel.const Θ (Measure.dirac (fun _ ↦ (Sum.inr () : SensorObs Y))) := by
  have hpi : Measure.pi (fun _ : d ↦ (Measure.dirac (Sum.inr ()) : Measure (SensorObs Y))) =
      Measure.dirac (fun _ ↦ (Sum.inr () : SensorObs Y)) := by
    refine Measure.pi_eq fun s hs ↦ ?_; classical
    by_cases hall : ∀ j : d, (Sum.inr () : SensorObs Y) ∈ s j
    · have hmem : (fun _ : d ↦ (Sum.inr () : SensorObs Y)) ∈ univ.pi s := fun j _ ↦ hall j
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), indicator_of_mem hmem, Pi.one_apply]
      exact (Finset.prod_eq_one fun j _ ↦ by
        rw [Measure.dirac_apply' _ (hs j), indicator_of_mem (hall j), Pi.one_apply]).symm
    · push Not at hall; rcases hall with ⟨j₀, hj₀⟩
      have hnot : (fun _ : d ↦ (Sum.inr () : SensorObs Y)) ∉ univ.pi s := fun h ↦
        hj₀ (h j₀ (mem_univ j₀))
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), indicator_of_notMem hnot]
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rw [Measure.dirac_apply' _ (hs j₀), indicator_of_notMem hj₀])).symm
  rw [configStageKernel_def]; simp only [sensorActivationKernel_false, kernelPi_const, hpi]

end StageKernels

section MixtureKernels
variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]

/-- Single-sensor Bernoulli-relaxed observation kernel for weight $w \in [0, 1]$. -/
noncomputable def sensorMixtureKernel
    (κ : Kernel Θ Y) (w : ℝ) (_hw : w ∈ Icc (0 : ℝ) 1) : Kernel Θ (SensorObs Y) :=
  scaleKernel (ENNReal.ofReal w) (κ.map Sum.inl) +
    scaleKernel (ENNReal.ofReal (1 - w)) (Kernel.const Θ (Measure.dirac (Sum.inr ())))

theorem sensorMixtureKernel_def (κ : Kernel Θ Y) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    sensorMixtureKernel κ w hw =
      scaleKernel (ENNReal.ofReal w) (κ.map Sum.inl) +
        scaleKernel (ENNReal.ofReal (1 - w)) (Kernel.const Θ (Measure.dirac (Sum.inr ()))) := by
  rfl

@[simp, grind =]
theorem sensorMixtureKernel_apply (κ : Kernel Θ Y) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (θ : Θ) :
    sensorMixtureKernel κ w hw θ =
      ENNReal.ofReal w • (κ θ).map Sum.inl +
        ENNReal.ofReal (1 - w) • Measure.dirac (Sum.inr ()) := by
  rw [sensorMixtureKernel_def, add_apply, scaleKernel_apply, scaleKernel_apply,
    Kernel.map_apply _ measurable_inl, Kernel.const_apply]

theorem sensorMixtureKernel_eq_sum_bool (κ : Kernel Θ Y) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (θ : Θ) :
    sensorMixtureKernel κ w hw θ =
      ∑ b : Bool, ENNReal.ofReal (if b then w else 1 - w) • sensorActivationKernel κ b θ := by
  rw [Fintype.sum_bool, sensorMixtureKernel_apply, sensorActivationKernel_true,
    Kernel.map_apply _ measurable_inl, sensorActivationKernel_false, Kernel.const_apply]; simp

instance isMarkovKernel_sensorMixtureKernel
    (κ : Kernel Θ Y) [IsMarkovKernel κ] (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    IsMarkovKernel (sensorMixtureKernel κ w hw) := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  rw [sensorMixtureKernel_apply, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hw.1 (sub_nonneg.mpr hw.2), add_sub_cancel, ENNReal.ofReal_one]

@[simp, grind =]
theorem sensorMixtureKernel_zero
    (κ : Kernel Θ Y) (hw : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩) :
    sensorMixtureKernel κ 0 hw = Kernel.const Θ (Measure.dirac (Sum.inr ())) := by
  rw [sensorMixtureKernel_def]; simp

@[simp, grind =]
theorem sensorMixtureKernel_one
    (κ : Kernel Θ Y) (hw : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩) :
    sensorMixtureKernel κ 1 hw = κ.map Sum.inl := by
  rw [sensorMixtureKernel_def]; simp

end MixtureKernels

section RelaxedStageKernels
variable {Θ d Y : Type*} [MeasurableSpace Θ] [Fintype d] [DecidableEq d] [MeasurableSpace Y]

/-- Relaxed stage observation kernel
$\kappa_w = \sum_{\eta \in \{0, 1\}^d} \pi_\eta(w)\,\kappa_\eta$. -/
noncomputable def stageObsKernel (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (w : d → ℝ) (_hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) : Kernel Θ (d → SensorObs Y) :=
  ∑ η : d → Bool, scaleKernel (ENNReal.ofReal (configWeight w η)) (configStageKernel κ_act η)

theorem stageObsKernel_def (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (w : d → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) :
    stageObsKernel κ_act w hw =
      ∑ η : d → Bool,
        scaleKernel (ENNReal.ofReal (configWeight w η)) (configStageKernel κ_act η) := by rfl

@[simp, grind =]
theorem stageObsKernel_apply (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (w : d → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) (θ : Θ) :
    stageObsKernel κ_act w hw θ =
      ∑ η : d → Bool, ENNReal.ofReal (configWeight w η) • configStageKernel κ_act η θ := by
  rw [stageObsKernel_def, sum_apply]; simp only [scaleKernel_apply]

instance isMarkovKernel_stageObsKernel (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (w : d → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) :
    IsMarkovKernel (stageObsKernel κ_act w hw) := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  rw [stageObsKernel_apply, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun η _ ↦ configWeight_nonneg hw η),
    sum_configWeight_eq_one, ENNReal.ofReal_one]

/-- **Independent-sensor product characterization of `stageObsKernel`**. -/
theorem stageObsKernel_eq_kernelPi_sensorMixtureKernel (κ_act : d → Kernel Θ Y)
    [∀ j, IsMarkovKernel (κ_act j)] (w : d → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) :
    stageObsKernel κ_act w hw =
      kernelPi (fun j ↦ sensorMixtureKernel (κ_act j) (w j) (hw j)) := by
  refine Kernel.ext fun θ ↦ ?_; symm; rw [kernelPi_apply, stageObsKernel_apply]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [sum_apply]; simp only [smul_apply, configStageKernel_apply, Measure.pi_pi, smul_eq_mul]
  have hprod_weight : ∀ η : d → Bool,
      ENNReal.ofReal (configWeight w η) *
          ∏ j : d, sensorActivationKernel (κ_act j) (η j) θ (s j) =
        ∏ j : d, (ENNReal.ofReal (if η j then w j else 1 - w j) *
          sensorActivationKernel (κ_act j) (η j) θ (s j)) := fun η ↦ by
    rw [configWeight_def, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by
      rcases hw j with ⟨h0, h1⟩; cases η j <;> simp <;> linarith), ← Finset.prod_mul_distrib]
  simp_rw [hprod_weight]
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦
    ENNReal.ofReal (if b = true then w j else 1 - w j) *
      sensorActivationKernel (κ_act j) b θ (s j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sensorMixtureKernel_eq_sum_bool, sum_apply]; simp only [smul_apply, smul_eq_mul]

/-- Binary weight consistency: when $w_j = \mathbf{1}_{b_j}$, `stageObsKernel` equals
`configStageKernel κ_act b`. -/
theorem stageObsKernel_boolIndicator (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (b : d → Bool)
    (hb : ∀ j, (if b j then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun j ↦ by cases b j <;> simp) :
    stageObsKernel κ_act (fun j ↦ if b j then (1 : ℝ) else 0) hb = configStageKernel κ_act b := by
  refine Kernel.ext fun θ ↦ ?_; rw [stageObsKernel_apply, Finset.sum_eq_single b]
  · simp [configWeight_boolIndicator]
  · intro η _ hη; simp [configWeight_boolIndicator, hη]
  · intro hnot; exact absurd (Finset.mem_univ b) hnot

@[simp, grind =]
theorem stageObsKernel_zero (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (hw : ∀ j : d, (0 : d → ℝ) j ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩) :
    stageObsKernel κ_act 0 hw =
      Kernel.const Θ (Measure.dirac (fun _ ↦ (Sum.inr () : SensorObs Y))) := by
  refine Kernel.ext fun θ ↦ ?_; rw [stageObsKernel_apply, Finset.sum_eq_single (fun _ : d ↦ false)]
  · simp [configWeight_zero]
  · intro η _ hη; simp [configWeight_zero, hη]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem stageObsKernel_map_obsConfig (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (w : d → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) :
    (stageObsKernel κ_act w hw).map obsConfig =
      Kernel.const Θ (∑ η : d → Bool, ENNReal.ofReal (configWeight w η) • Measure.dirac η) := by
  ext θ s hs
  rw [Kernel.map_apply' _ measurable_obsConfig θ hs, stageObsKernel_apply,
    sum_apply, Kernel.const_apply, sum_apply]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hmap := DFunLike.congr_fun (configStageKernel_map_obsConfig κ_act η) θ
  rw [Kernel.map_apply _ measurable_obsConfig, Kernel.const_apply] at hmap
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← Measure.map_apply measurable_obsConfig hs, hmap]

end RelaxedStageKernels

/-- Single-sensor natural reference measure $\mu_Y \oplus \delta_c$ on `SensorObs Y`. -/
noncomputable def sensorRefMeasure {Y : Type*} [MeasurableSpace Y] (μ_ref : Measure Y) :
    Measure (SensorObs Y) := μ_ref.map Sum.inl + Measure.dirac (Sum.inr ())
theorem sensorRefMeasure_def {Y : Type*} [MeasurableSpace Y] (μ_ref : Measure Y) :
    sensorRefMeasure μ_ref = μ_ref.map Sum.inl + Measure.dirac (Sum.inr ()) := by rfl
instance sigmaFinite_sensorRefMeasure {Y : Type*} [MeasurableSpace Y] (μ_ref : Measure Y)
    [SigmaFinite μ_ref] : SigmaFinite (sensorRefMeasure μ_ref) := by
  rw [sensorRefMeasure_def]
  have h1 : SigmaFinite (μ_ref.map (Sum.inl : Y → SensorObs Y)) := by
    let T := μ_ref.toFiniteSpanningSetsIn
    let B (n : ℕ) : Set (SensorObs Y) :=
      (Sum.inl : Y → SensorObs Y) '' T.set n ∪ range (Sum.inr : Unit → SensorObs Y)
    refine Measure.FiniteSpanningSetsIn.sigmaFinite
      (C := univ) ⟨B, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩
    · rw [Measure.map_apply measurable_inl
        ((MeasurableSet.inl_image (T.set_mem n)).union measurableSet_range_inr)]
      have hpre : (Sum.inl : Y → SensorObs Y) ⁻¹' B n = T.set n := by ext y; simp [B]
      rw [hpre]; exact T.finite n
    · ext z; simp only [mem_iUnion, mem_univ, iff_true, B]
      cases z with
      | inl y =>
        rcases mem_iUnion.mp (T.spanning ▸ mem_univ y) with ⟨n, hn⟩; exact ⟨n, Or.inl ⟨y, hn, rfl⟩⟩
      | inr u => exact ⟨0, Or.inr ⟨u, rfl⟩⟩
  infer_instance

theorem sensorMixtureKernel_eq_withDensity {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {κ : Kernel Θ Y} (μ_ref : Measure Y) {p : Θ → Y → ℝ≥0∞}
    (hp : ∀ θ, Measurable (p θ)) (hκ : ∀ θ, κ θ = μ_ref.withDensity (p θ))
    (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (θ : Θ) :
    sensorMixtureKernel κ w hw θ =
      (sensorRefMeasure μ_ref).withDensity
        (Sum.elim (fun y ↦ ENNReal.ofReal w * p θ y) (fun _ ↦ ENNReal.ofReal (1 - w))) := by
  ext s hs
  have hd_meas : Measurable (Sum.elim (fun y ↦ ENNReal.ofReal w * p θ y)
      (fun _ : Unit ↦ ENNReal.ofReal (1 - w))) :=
    (measurable_const.mul (hp θ)).sumElim measurable_const
  rw [withDensity_apply _ hs, sensorRefMeasure_def, Measure.restrict_add, lintegral_add_measure,
    ← lintegral_indicator hs, ← lintegral_indicator hs,
    lintegral_map (hd_meas.indicator hs) measurable_inl,
    lintegral_dirac' _ (hd_meas.indicator hs), sensorMixtureKernel_apply, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply measurable_inl hs, hκ θ, withDensity_apply _ (measurable_inl hs),
    ← lintegral_indicator (measurable_inl hs), Measure.dirac_apply' _ hs]
  congr 1
  · rw [← lintegral_const_mul _ (hp θ |>.indicator (measurable_inl hs))]
    exact lintegral_congr fun y ↦ by by_cases hy : (Sum.inl y : SensorObs Y) ∈ s <;> simp [hy]
  · by_cases hr : (Sum.inr () : SensorObs Y) ∈ s <;> simp [hr]

/-- **Relaxed stage likelihood density compatibility** with respect to the product cemetery
reference measure $\bigotimes_{j} (\mu_{\mathrm{ref}} \oplus \delta_c)$. -/
theorem stageObsKernel_eq_withDensity_likelihood {Θ d Y : Type*} [MeasurableSpace Θ]
    [Fintype d] [DecidableEq d] [MeasurableSpace Y]
    (κ_act : d → Kernel Θ Y) [∀ j, IsMarkovKernel (κ_act j)]
    (μ_ref : Measure Y) [SigmaFinite μ_ref]
    {p : d → Θ → Y → ℝ≥0∞} (hp : ∀ j θ, Measurable (p j θ))
    (hκ : ∀ j θ, κ_act j θ = μ_ref.withDensity (p j θ))
    (w : d → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) (θ : Θ) :
    stageObsKernel κ_act w hw θ =
      (Measure.pi fun _ : d ↦ sensorRefMeasure μ_ref).withDensity
        (fun y ↦ ENNReal.ofReal (configWeight w (obsConfig y)) *
          ∏ j : d, Sum.elim (p j θ) (fun _ ↦ 1) (y j)) := by
  rw [stageObsKernel_eq_kernelPi_sensorMixtureKernel, kernelPi_apply]
  let f (j : d) : SensorObs Y → ℝ≥0∞ :=
    Sum.elim (fun y ↦ ENNReal.ofReal (w j) * p j θ y) (fun _ ↦ ENNReal.ofReal (1 - w j))
  have hf_meas (j : d) : Measurable (f j) :=
    (measurable_const.mul (hp j θ)).sumElim measurable_const
  have h_each (j : d) :
      sensorMixtureKernel (κ_act j) (w j) (hw j) θ = (sensorRefMeasure μ_ref).withDensity (f j) :=
    sensorMixtureKernel_eq_withDensity μ_ref (hp j) (hκ j) (w j) (hw j) θ
  have hfin (j : d) : SigmaFinite ((sensorRefMeasure μ_ref).withDensity (f j)) := by
    rw [← h_each j]; infer_instance
  simp_rw [h_each]
  rw [TauCeti.pi_withDensity (fun _ : d ↦ sensorRefMeasure μ_ref) hf_meas]
  congr 1; ext y
  rw [configWeight_def, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by
    rcases hw j with ⟨h0, h1⟩; cases obsConfig y j <;> simp <;> linarith),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by cases hyj : y j <;> simp [f, hyj]

section TrajectoryKernels
variable {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]

/-- Multi-stage trajectory observation kernel on $M$ sampling times. -/
noncomputable def trajObsKernel (M : ℕ) (κ : Fin M → Kernel Θ Ω_obs) [∀ i, IsMarkovKernel (κ i)] :
    Kernel Θ (Fin M → Ω_obs) := kernelPi κ
theorem trajObsKernel_def (M : ℕ) (κ : Fin M → Kernel Θ Ω_obs) [∀ i, IsMarkovKernel (κ i)] :
    trajObsKernel M κ = kernelPi κ := by rfl
@[simp, grind =]
theorem trajObsKernel_apply (M : ℕ) (κ : Fin M → Kernel Θ Ω_obs) [∀ i, IsMarkovKernel (κ i)]
    (θ : Θ) : trajObsKernel M κ θ = Measure.pi fun i ↦ κ i θ := by
  rw [trajObsKernel_def, kernelPi_apply]
instance isMarkovKernel_trajObsKernel (M : ℕ) (κ : Fin M → Kernel Θ Ω_obs)
    [∀ i, IsMarkovKernel (κ i)] : IsMarkovKernel (trajObsKernel M κ) := by
  rw [trajObsKernel_def]; infer_instance

/-- Prefix observation kernel up to stage $k \le M$, collecting $y_{1:k}$ as `Fin k → Ω_obs`. -/
noncomputable def prefixObsKernel {M : ℕ} (κ : Fin M → Kernel Θ Ω_obs) [∀ i, IsMarkovKernel (κ i)]
    (k : ℕ) (hk : k ≤ M) : Kernel Θ (Fin k → Ω_obs) :=
  trajObsKernel k (fun j ↦ κ (Fin.castLE hk j))
theorem prefixObsKernel_def {M : ℕ} (κ : Fin M → Kernel Θ Ω_obs) [∀ i, IsMarkovKernel (κ i)]
    (k : ℕ) (hk : k ≤ M) :
    prefixObsKernel κ k hk = trajObsKernel k (fun j ↦ κ (Fin.castLE hk j)) := by rfl
instance isMarkovKernel_prefixObsKernel {M : ℕ} (κ : Fin M → Kernel Θ Ω_obs)
    [∀ i, IsMarkovKernel (κ i)] (k : ℕ) (hk : k ≤ M) :
    IsMarkovKernel (prefixObsKernel κ k hk) := by rw [prefixObsKernel_def]; infer_instance
@[simp, grind =]
theorem prefixObsKernel_self {M : ℕ} (κ : Fin M → Kernel Θ Ω_obs) [∀ i, IsMarkovKernel (κ i)] :
    prefixObsKernel κ M le_rfl = trajObsKernel M κ := by rfl

theorem trajObsKernel_map_prefix {M : ℕ} (κ : Fin M → Kernel Θ Ω_obs) [∀ i, IsMarkovKernel (κ i)]
    (k : ℕ) (hk : k ≤ M) :
    (trajObsKernel M κ).map (fun y (j : Fin k) ↦ y (Fin.castLE hk j)) =
      prefixObsKernel κ k hk :=
  kernelPi_map_comp_embedding κ (Fin.castLEEmb hk)

theorem trajObsKernel_map_eval {M : ℕ} (κ : Fin M → Kernel Θ Ω_obs) [∀ i, IsMarkovKernel (κ i)]
    (i : Fin M) : (trajObsKernel M κ).map (fun y ↦ y i) = κ i := kernelPi_map_eval κ i

/-- Inductive step splitting `prefixObsKernel κ (k + 1) hk` via `Fin.snoc`. -/
theorem prefixObsKernel_succ_eq_map_snoc {M : ℕ} (κ : Fin M → Kernel Θ Ω_obs)
    [∀ i, IsMarkovKernel (κ i)] (k : ℕ) (hk : k + 1 ≤ M) :
    prefixObsKernel κ (k + 1) hk =
      (prefixObsKernel κ k (Nat.le_of_succ_le hk) ×ₖ κ ⟨k, hk⟩).map
        (fun p : (Fin k → Ω_obs) × Ω_obs ↦ Fin.snoc (α := fun _ ↦ Ω_obs) p.1 p.2) := by
  let e : (Fin (k + 1) → Ω_obs) ≃ᵐ Ω_obs × (Fin k → Ω_obs) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Ω_obs) (Fin.last k)
  have hsnoc_eq : (fun p : (Fin k → Ω_obs) × Ω_obs ↦ Fin.snoc (α := fun _ ↦ Ω_obs) p.1 p.2) =
      e.symm ∘ Prod.swap := by ext ⟨y_past, y_curr⟩ j; simp [e]
  have hsnoc_meas :
      Measurable (fun p : (Fin k → Ω_obs) × Ω_obs ↦ Fin.snoc (α := fun _ ↦ Ω_obs) p.1 p.2) :=
    hsnoc_eq ▸ e.symm.measurable.comp measurable_swap
  refine Kernel.ext fun θ ↦ ?_
  rw [Kernel.map_apply _ hsnoc_meas, Kernel.prod_apply, prefixObsKernel_def, trajObsKernel_apply,
    prefixObsKernel_def, trajObsKernel_apply, hsnoc_eq,
    ← Measure.map_map e.symm.measurable measurable_swap, Measure.prod_swap]
  have hmp := (measurePreserving_piFinSuccAbove
    (fun j : Fin (k + 1) ↦ κ (Fin.castLE hk j) θ) (Fin.last k)).symm e
  have heq_last : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := by ext; simp
  have heq_succ : (fun j : Fin k ↦ κ (Fin.castLE hk ((Fin.last k).succAbove j)) θ) =
      fun j : Fin k ↦ κ (Fin.castLE (Nat.le_of_succ_le hk) j) θ := by
    ext j; congr 2; ext; simp [Fin.succAbove_last]
  have hmap := hmp.map_eq; rw [heq_last, heq_succ] at hmap; exact hmap.symm

/-- Joint projection of `trajObsKernel M κ` onto past prefix $y_{1:i-1}$ and current stage $y_i$
equals `prefixObsKernel κ i.1 i.isLt.le ×ₖ κ i`. -/
theorem trajObsKernel_map_prefix_prod_eval {M : ℕ} (κ : Fin M → Kernel Θ Ω_obs)
    [∀ i, IsMarkovKernel (κ i)] (i : Fin M) :
    (trajObsKernel M κ).map (fun y ↦ (fun j : Fin i.1 ↦ y (Fin.castLE i.isLt.le j), y i)) =
      prefixObsKernel κ i.1 i.isLt.le ×ₖ κ i := by
  let f : (Fin M → Ω_obs) → (Fin (i.1 + 1) → Ω_obs) := fun y j ↦ y (Fin.castLE i.isLt j)
  let g : (Fin (i.1 + 1) → Ω_obs) → (Fin i.1 → Ω_obs) × Ω_obs :=
    fun z ↦ (Fin.init z, z (Fin.last i.1))
  let s : (Fin i.1 → Ω_obs) × Ω_obs → (Fin (i.1 + 1) → Ω_obs) :=
    fun p ↦ Fin.snoc (α := fun _ ↦ Ω_obs) p.1 p.2
  have hf : Measurable f := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hg : Measurable g :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hs : Measurable s := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i.1 + 1) ↦ Ω_obs) (Fin.last i.1)
    have hse : s = e.symm ∘ Prod.swap := by ext ⟨y_past, y_curr⟩ j; simp [s, e]
    exact hse ▸ e.symm.measurable.comp measurable_swap
  have hgf : g ∘ f = fun y ↦ (fun j : Fin i.1 ↦ y (Fin.castLE i.isLt.le j), y i) := by
    ext y : 1; exact Prod.ext (funext fun _ ↦ rfl) rfl
  have hgs : g ∘ s = id := by ext ⟨y_past, y_curr⟩ : 1; simp [g, s]
  rw [← hgf, Kernel.map_comp_right _ hf hg, trajObsKernel_map_prefix κ (i.1 + 1) i.isLt,
    prefixObsKernel_succ_eq_map_snoc κ i.1 i.isLt, ← Kernel.map_comp_right _ hs hg, hgs,
    Kernel.map_id]

end TrajectoryKernels
end StageAndTrajectoryKernels

/-! ### Section 4: Domain-authentic controlled ODE and observation channel witnesses -/

section NonVacuity

/-- **Controlled ODE non-vacuity witness**: $\dot{x}(t) = -x(t) + u(t)$ on
`EuclideanSpace ℝ (Fin 1)` satisfies `ODE.IsCaratheodoryLipschitzOn` on $[0, 1]$. -/
theorem exists_controlledStateTraj_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)) (θ x₀ : EuclideanSpace ℝ (Fin 1))
      (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 1 (fun _ ↦ 1)),
      controlledStateTraj hf x₀ 0 = x₀ ∧
        ContinuousOn (controlledStateTraj hf x₀) (Icc 0 1) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun x u _ _ ↦ -x + u
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  have hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) 0 t) 0 1 (fun _ ↦ 1) := by
    refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall (fun _ : ℝ ↦ (zero_le_one : (0 : ℝ) ≤ 1)),
      fun x ↦ ?_, ?_, Eventually.of_forall fun t x y ↦ ?_⟩
    · change AEStronglyMeasurable (fun _ : ℝ ↦ -x + EuclideanSpace.single 0 1) _
      exact aestronglyMeasurable_const
    · simp only [f, u, neg_zero, zero_add]; exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    · simp only [f, add_sub_add_right_eq_sub, neg_sub_neg, norm_sub_rev, one_mul, le_rfl]
  exact ⟨f, u, 0, 0, hf, controlledStateTraj_zero hf 0, continuousOn_controlledStateTraj hf 0⟩

/-- **Parameter-dependent ODE observation kernel witness**: $\dot{x}(t) = \theta + u(t)$ on
`EuclideanSpace ℝ (Fin 1)` induces a non-degenerate Markov `controlledObsKernel` at $t_1 = 1$. -/
theorem exists_controlledObsKernel_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (hf : ∀ θ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 1 (fun _ ↦ 0))
      (hx : Measurable fun θ ↦ controlledStateTraj (hf θ) 0 1),
      ∀ θ : EuclideanSpace ℝ (Fin 1),
        controlledObsKernel hf 0 1 measurable_id hx (Measure.dirac 0) θ =
          Measure.dirac (θ + EuclideanSpace.single 0 1) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ u θ _ ↦ θ + u
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
  have hf : ∀ θ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t) θ t) 0 1 (fun _ ↦ 0) :=
    fun θ ↦ ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall (fun _ : ℝ ↦ le_rfl),
      fun _ ↦ by
        change AEStronglyMeasurable (fun _ : ℝ ↦ θ + EuclideanSpace.single 0 1) _
        exact aestronglyMeasurable_const,
      by simp only [f, u]; exact integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ _ _ ↦ by simp [f]⟩
  have htraj : ∀ θ : EuclideanSpace ℝ (Fin 1),
      controlledStateTraj (hf θ) 0 1 = θ + EuclideanSpace.single 0 1 := fun θ ↦ by
    simpa [f, u] using controlledStateTraj_eq_add_intervalIntegral (hf θ) 0 1 ⟨zero_le_one, le_rfl⟩
  have hx : Measurable fun θ ↦ controlledStateTraj (hf θ) 0 1 := by
    simp_rw [htraj]; exact (continuous_id.add continuous_const).measurable
  refine ⟨f, u, hf, hx, fun θ ↦ ?_⟩
  rw [controlledObsKernel_apply, htraj θ, Measure.map_dirac' (by fun_prop), id_eq, add_zero]

end NonVacuity

end Papers.arxiv_2603_26431

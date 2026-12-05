module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, Aaron
   Mutchler, "Universality of Neural Network Field Theory", arXiv:2601.14453 (v1),
   https://arxiv.org/abs/2601.14453. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Definitions for Universality of Neural Network Field Theory

This module provides the core path-space, correlator, neural-network representation, and
generalized quantum system (GQS) definitions for `arXiv:2601.14453v1` (*Universality of Neural
Network Field Theory* by Christian Ferko, James Halverson, and Aaron Mutchler), using canonical
`Mathlib` carriers for measurable spaces, product path spaces, Bochner integration, standard Borel
spaces, `Real.sigmoid`, and the uniform probability measure on `[0, 1]`.

## Main declarations

- Path space and stochastic processes: `evalAt`, `finiteMarginalMap`, `IsStochasticProcess`,
  `jointMarginalLaw`, together with measurability, evaluation, and marginal pushforward APIs.
- Correlators and single-hidden-layer architectures: `outputCorrelator`, `paramCorrelator`,
  `sigmoid`, `singleHiddenLayerNet`, and correlator-preservation identities under exact,
  almost-everywhere, and distributional factorizations.
- Neural network representations: `NNRepresentation`, `NNRepresentation.parameterMeasure`,
  `HasNNRepresentation`, `HasAENNRepresentation`, `HasFiniteParamNNRep`,
  `HasCountableParamNNRep`, `HasUnitIntervalNNRep`, `HasBijectiveNNRep`,
  `HasBijectiveMeasurableNNRep`, and `HasUniformUnitNNRep`.
- Generalized quantum systems: `IsExactGQS`, `IsAlmostSureGQS`, and non-vacuity witnesses on
  `ℝ`, `ℕ → ℝ`, and `[0, 1]`.

## Source correspondence

Source file: `letter.tex` (`arXiv:2601.14453v1`).

- Section : `jointMarginalLaw`,
  `outputCorrelator`, `paramCorrelator`, `sigmoid`, `singleHiddenLayerNet`.
- Section : `evalAt`, `finiteMarginalMap`,
  `IsStochasticProcess`, `NNRepresentation`, `NNRepresentation.parameterMeasure`,
  `HasNNRepresentation`, `HasAENNRepresentation`, `HasFiniteParamNNRep`,
  `HasCountableParamNNRep`, `HasUnitIntervalNNRep`, `HasBijectiveNNRep`,
  `HasBijectiveMeasurableNNRep`, `HasUniformUnitNNRep`, `IsExactGQS`, `IsAlmostSureGQS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_14453

open MeasureTheory Set Filter Function

section PathSpace

variable {Ω T E : Type*}

/-- Evaluation map $\pi_t : E^T \to E$ taking a path $f : T \to E$ to $f(t)$. -/
def evalAt (t : T) (f : T → E) : E :=
  f t

/-- Definitional expansion of `evalAt`. -/
theorem evalAt_def : (evalAt (T := T) (E := E)) = fun t f ↦ f t := (rfl)

@[simp, grind =]
theorem evalAt_apply (t : T) (f : T → E) : evalAt t f = f t := (rfl)

/-- The evaluation map `evalAt t : (T → E) → E` is measurable for the product $\sigma$-algebra. -/
theorem measurable_evalAt [MeasurableSpace E] (t : T) :
    Measurable (evalAt t : (T → E) → E) :=
  measurable_pi_apply t

/-- Finite-dimensional projection $(f(t_1), \dots, f(t_n)) \in E^n$ of a path $f : T \to E$
along an $n$-tuple of indices $t : \mathrm{Fin}\,n \to T$. -/
def finiteMarginalMap {n : ℕ} (t : Fin n → T) (f : T → E) : Fin n → E :=
  fun i ↦ f (t i)

/-- Definitional expansion of `finiteMarginalMap`. -/
theorem finiteMarginalMap_def {n : ℕ} :
    (finiteMarginalMap (T := T) (E := E) (n := n)) = fun t f i ↦ f (t i) := (rfl)

/-- Application of `finiteMarginalMap` as a function `Fin n → E`. -/
theorem finiteMarginalMap_eq {n : ℕ} (t : Fin n → T) (f : T → E) :
    finiteMarginalMap t f = fun i ↦ f (t i) := (rfl)

@[simp, grind =]
theorem finiteMarginalMap_apply {n : ℕ} (t : Fin n → T) (f : T → E) (i : Fin n) :
    finiteMarginalMap t f i = f (t i) := (rfl)

/-- The finite marginal projection `finiteMarginalMap t : (T → E) → (Fin n → E)` is measurable
with respect to the product $\sigma$-algebras. -/
theorem measurable_finiteMarginalMap [MeasurableSpace E] {n : ℕ} (t : Fin n → T) :
    Measurable (finiteMarginalMap t : (T → E) → (Fin n → E)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (t i)

/-- A stochastic process with index set $T$ and state space $(E, \mathcal{E})$ is a measurable
map $\mathbf{x} : \Omega \to E^T$ into path space with the product $\sigma$-algebra. -/
def IsStochasticProcess [MeasurableSpace Ω] [MeasurableSpace E] (x : Ω → (T → E)) : Prop :=
  Measurable x

/-- Definitional expansion of `IsStochasticProcess`. -/
theorem isStochasticProcess_def [MeasurableSpace Ω] [MeasurableSpace E] :
    (IsStochasticProcess (Ω := Ω) (T := T) (E := E)) = Measurable := (rfl)

@[simp, grind =]
theorem isStochasticProcess_iff [MeasurableSpace Ω] [MeasurableSpace E] (x : Ω → (T → E)) :
    IsStochasticProcess x ↔ Measurable x :=
  Iff.rfl

/-- Path-space measurability $\mathbf{x} : \Omega \to E^T$ is equivalent to coordinatewise
measurability of $x_t = \pi_t \circ \mathbf{x}$ for every $t \in T$. -/
theorem isStochasticProcess_iff_eval_measurable [MeasurableSpace Ω] [MeasurableSpace E]
    (x : Ω → (T → E)) :
    IsStochasticProcess x ↔ ∀ t : T, Measurable (fun ω ↦ x ω t) :=
  measurable_pi_iff

/-- Extract `Measurable x` from `IsStochasticProcess x`. -/
theorem IsStochasticProcess.measurable [MeasurableSpace Ω] [MeasurableSpace E]
    {x : Ω → (T → E)} (hx : IsStochasticProcess x) : Measurable x :=
  hx

/-- Every coordinate random variable $\pi_t \circ \mathbf{x}$ of a stochastic process is
measurable. -/
theorem measurable_eval_of_isStochasticProcess [MeasurableSpace Ω] [MeasurableSpace E]
    {x : Ω → (T → E)} (hx : IsStochasticProcess x) (t : T) :
    Measurable (evalAt t ∘ x) :=
  (measurable_evalAt t).comp hx

/-- Every finite marginal $(x_{t_1}, \dots, x_{t_n}) : \Omega \to E^n$ of a stochastic process is
measurable. -/
theorem measurable_finiteMarginal_of_isStochasticProcess [MeasurableSpace Ω] [MeasurableSpace E]
    {x : Ω → (T → E)} (hx : IsStochasticProcess x) {n : ℕ} (t : Fin n → T) :
    Measurable (finiteMarginalMap t ∘ x) :=
  (measurable_finiteMarginalMap t).comp hx

/-- The joint marginal law of a stochastic process $\mathbf{x}$ at times $t_1, \dots, t_n \in T$,
defined as the pushforward measure of $P$ under $(x_{t_1}, \dots, x_{t_n})$. -/
noncomputable def jointMarginalLaw [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (x : Ω → (T → E)) {n : ℕ} (t : Fin n → T) : Measure (Fin n → E) :=
  Measure.map (finiteMarginalMap t ∘ x) P

/-- Definitional expansion of `jointMarginalLaw`. -/
theorem jointMarginalLaw_def [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (x : Ω → (T → E)) {n : ℕ} (t : Fin n → T) :
    jointMarginalLaw P x t = Measure.map (finiteMarginalMap t ∘ x) P := (rfl)

/-- Coordinatewise form of `jointMarginalLaw`. -/
theorem jointMarginalLaw_eq [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (x : Ω → (T → E)) {n : ℕ} (t : Fin n → T) :
    jointMarginalLaw P x t = Measure.map (fun ω i ↦ x ω (t i)) P := (rfl)

/-- The joint marginal law equals the pushforward of the path-space law `Measure.map x P` along
the projection `finiteMarginalMap t`. -/
theorem jointMarginalLaw_eq_map_law [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) {x : Ω → (T → E)} (hx : IsStochasticProcess x) {n : ℕ} (t : Fin n → T) :
    jointMarginalLaw P x t = Measure.map (finiteMarginalMap t) (Measure.map x P) := by
  rw [jointMarginalLaw_def, Measure.map_map (measurable_finiteMarginalMap t) hx]

@[simp, grind =]
theorem jointMarginalLaw_apply [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) {x : Ω → (T → E)} (hx : Measurable x) {n : ℕ} (t : Fin n → T)
    {s : Set (Fin n → E)} (hs : MeasurableSet s) :
    jointMarginalLaw P x t s = P ((fun ω i ↦ x ω (t i)) ⁻¹' s) := by
  rw [jointMarginalLaw_def,
    Measure.map_apply ((measurable_finiteMarginalMap t).comp hx) hs]
  rfl

/-- The joint marginal law of a stochastic process under a probability measure is a probability
measure. -/
theorem isProbabilityMeasure_jointMarginalLaw [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {x : Ω → (T → E)} (_hx : IsStochasticProcess x)
    {n : ℕ} (t : Fin n → T) :
    IsProbabilityMeasure (jointMarginalLaw P x t) := by
  rw [jointMarginalLaw_def]
  infer_instance

end PathSpace

section CorrelatorsAndArchitectures

variable {Ω Υ T : Type*}

/-- Output-space $n$-point correlation function $\langle x(t_1) \cdots x(t_n) \rangle$ of a
real-valued process $\mathbf{x} : \Omega \to \mathbb{R}^T$ under measure $P$. -/
noncomputable def outputCorrelator [MeasurableSpace Ω]
    (P : Measure Ω) (x : Ω → (T → ℝ)) {n : ℕ} (t : Fin n → T) : ℝ :=
  ∫ ω, ∏ i : Fin n, x ω (t i) ∂P

/-- Definitional expansion of `outputCorrelator`. -/
theorem outputCorrelator_def [MeasurableSpace Ω]
    (P : Measure Ω) (x : Ω → (T → ℝ)) {n : ℕ} :
    outputCorrelator P x (n := n) = fun t ↦ ∫ ω, ∏ i : Fin n, x ω (t i) ∂P := (rfl)

@[simp, grind =]
theorem outputCorrelator_apply [MeasurableSpace Ω]
    (P : Measure Ω) (x : Ω → (T → ℝ)) {n : ℕ} (t : Fin n → T) :
    outputCorrelator P x t = ∫ ω, ∏ i : Fin n, x ω (t i) ∂P := (rfl)

private theorem stronglyMeasurable_finProd (n : ℕ) :
    StronglyMeasurable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) := by
  have hcont : Continuous (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i) := by fun_prop
  exact hcont.measurable.stronglyMeasurable

/-- The output-space correlator equals the integral of the monomial $\prod_i y_i$ against the
joint marginal law, assuming the finite marginal map is `AEMeasurable`. -/
theorem outputCorrelator_eq_integral_jointMarginalLaw_of_aemeasurable [MeasurableSpace Ω]
    (P : Measure Ω) {x : Ω → (T → ℝ)} {n : ℕ} (t : Fin n → T)
    (hx : AEMeasurable (finiteMarginalMap t ∘ x) P) :
    outputCorrelator P x t = ∫ y, (∏ i : Fin n, y i) ∂(jointMarginalLaw P x t) := by
  rw [outputCorrelator_apply, jointMarginalLaw_def,
    MeasureTheory.integral_map hx (stronglyMeasurable_finProd n).aestronglyMeasurable]
  rfl

/-- The output-space correlator of a stochastic process equals the integral of the monomial
$\prod_i y_i$ against the joint marginal law `jointMarginalLaw P x t`. -/
theorem outputCorrelator_eq_integral_jointMarginalLaw [MeasurableSpace Ω]
    (P : Measure Ω) {x : Ω → (T → ℝ)} (hx : IsStochasticProcess x) {n : ℕ} (t : Fin n → T) :
    outputCorrelator P x t = ∫ y, (∏ i : Fin n, y i) ∂(jointMarginalLaw P x t) :=
  outputCorrelator_eq_integral_jointMarginalLaw_of_aemeasurable P t
    (measurable_finiteMarginal_of_isStochasticProcess hx t).aemeasurable

/-- Parameter-space $n$-point correlation function $\langle \phi_\theta(t_1) \cdots
\phi_\theta(t_n) \rangle$ for an architecture $\phi : \Upsilon \to \mathbb{R}^T$ and parameter
measure $Q$ on $\Upsilon$. -/
noncomputable def paramCorrelator [MeasurableSpace Υ]
    (Q : Measure Υ) (φ : Υ → (T → ℝ)) {n : ℕ} (t : Fin n → T) : ℝ :=
  ∫ θ, ∏ i : Fin n, φ θ (t i) ∂Q

/-- Definitional expansion of `paramCorrelator`. -/
theorem paramCorrelator_def [MeasurableSpace Υ]
    (Q : Measure Υ) (φ : Υ → (T → ℝ)) {n : ℕ} :
    paramCorrelator Q φ (n := n) = fun t ↦ ∫ θ, ∏ i : Fin n, φ θ (t i) ∂Q := (rfl)

@[simp, grind =]
theorem paramCorrelator_apply [MeasurableSpace Υ]
    (Q : Measure Υ) (φ : Υ → (T → ℝ)) {n : ℕ} (t : Fin n → T) :
    paramCorrelator Q φ t = ∫ θ, ∏ i : Fin n, φ θ (t i) ∂Q := (rfl)

/-- Parameter-space and output-space correlators agree whenever $\mathbf{x} = \phi \circ \theta$
almost everywhere under $P$, with $\theta$ and $\phi$ measurable. -/
theorem paramCorrelator_eq_outputCorrelator_of_ae_factorizes
    [MeasurableSpace Ω] [MeasurableSpace Υ]
    (P : Measure Ω) (x : Ω → (T → ℝ)) (θ : Ω → Υ) (φ : Υ → (T → ℝ))
    (hθ : Measurable θ) (hφ : Measurable φ) (hae : (fun ω ↦ φ (θ ω)) =ᵐ[P] x)
    {n : ℕ} (t : Fin n → T) :
    paramCorrelator (Measure.map θ P) φ t = outputCorrelator P x t := by
  have hprod_meas : StronglyMeasurable (fun u : Υ ↦ ∏ i : Fin n, φ u (t i)) :=
    ((stronglyMeasurable_finProd n).measurable.comp
      ((measurable_finiteMarginalMap t).comp hφ)).stronglyMeasurable
  rw [paramCorrelator_apply, outputCorrelator_apply,
    MeasureTheory.integral_map_of_stronglyMeasurable hθ hprod_meas]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  simp only [hω]

/-- Parameter-space and output-space correlators agree whenever $\phi \circ \theta = \mathbf{x}$
everywhere, with $\theta$ and $\phi$ measurable. -/
theorem paramCorrelator_eq_outputCorrelator_of_factorizes
    [MeasurableSpace Ω] [MeasurableSpace Υ]
    (P : Measure Ω) (x : Ω → (T → ℝ)) (θ : Ω → Υ) (φ : Υ → (T → ℝ))
    (hθ : Measurable θ) (hφ : Measurable φ) (hfac : φ ∘ θ = x)
    {n : ℕ} (t : Fin n → T) :
    paramCorrelator (Measure.map θ P) φ t = outputCorrelator P x t :=
  paramCorrelator_eq_outputCorrelator_of_ae_factorizes P x θ φ hθ hφ
    (Eventually.of_forall fun ω ↦ congrFun hfac ω) t

/-- Parameter-space and output-space correlators agree whenever the pushforward law of
$\phi$ under $Q$ coincides with the path-space law of $\mathbf{x}$ under $P$. -/
theorem paramCorrelator_eq_outputCorrelator_of_map_eq
    [MeasurableSpace Ω] [MeasurableSpace Υ]
    (P : Measure Ω) (Q : Measure Υ) (x : Ω → (T → ℝ)) (φ : Υ → (T → ℝ))
    (hx : Measurable x) (hφ : Measurable φ) (hlaw : Measure.map φ Q = Measure.map x P)
    {n : ℕ} (t : Fin n → T) :
    paramCorrelator Q φ t = outputCorrelator P x t := by
  change outputCorrelator Q φ t = outputCorrelator P x t
  rw [outputCorrelator_eq_integral_jointMarginalLaw Q hφ t,
    outputCorrelator_eq_integral_jointMarginalLaw P hx t,
    jointMarginalLaw_eq_map_law Q hφ t, jointMarginalLaw_eq_map_law P hx t, hlaw]

/-- The logistic sigmoid activation function $\sigma(y) = (1 + e^{-y})^{-1}$, defined via
`Real.sigmoid`. -/
noncomputable def sigmoid (y : ℝ) : ℝ :=
  Real.sigmoid y

/-- Identification of `sigmoid` with `Real.sigmoid`. -/
theorem sigmoid_eq_real_sigmoid : sigmoid = Real.sigmoid := (rfl)

/-- Definitional expansion of `sigmoid`. -/
theorem sigmoid_def : sigmoid = fun y ↦ (1 + Real.exp (-y))⁻¹ :=
  funext Real.sigmoid_def

/-- Pointwise formula for `sigmoid`. -/
theorem sigmoid_apply (y : ℝ) : sigmoid y = (1 + Real.exp (-y))⁻¹ :=
  Real.sigmoid_def y

/-- The sigmoid activation is strictly positive everywhere. -/
theorem sigmoid_pos (y : ℝ) : 0 < sigmoid y :=
  Real.sigmoid_pos y

/-- The sigmoid activation is strictly less than `1` everywhere. -/
theorem sigmoid_lt_one (y : ℝ) : sigmoid y < 1 :=
  Real.sigmoid_lt_one y

/-- The sigmoid activation is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_sigmoid : Continuous sigmoid :=
  _root_.continuous_sigmoid

/-- The sigmoid activation is Borel measurable on `ℝ`. -/
theorem measurable_sigmoid : Measurable sigmoid :=
  continuous_sigmoid.measurable

/-- Single-hidden-layer neural network architecture
$\phi_\theta(t) = \sum_{i=1}^N w_i^{(1)} \sigma(w_i^{(0)} t + b_i^{(0)}) + b^{(1)}$ with
width $N$ and logistic sigmoid activation. -/
noncomputable def singleHiddenLayerNet {N : ℕ} (w₁ w₀ b₀ : Fin N → ℝ) (b₁ : ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin N, w₁ i * sigmoid (w₀ i * t + b₀ i)) + b₁

/-- Definitional expansion of `singleHiddenLayerNet`. -/
theorem singleHiddenLayerNet_def {N : ℕ} (w₁ w₀ b₀ : Fin N → ℝ) (b₁ : ℝ) :
    singleHiddenLayerNet w₁ w₀ b₀ b₁ =
      fun t ↦ (∑ i : Fin N, w₁ i * sigmoid (w₀ i * t + b₀ i)) + b₁ := (rfl)

@[simp, grind =]
theorem singleHiddenLayerNet_apply {N : ℕ} (w₁ w₀ b₀ : Fin N → ℝ) (b₁ : ℝ) (t : ℝ) :
    singleHiddenLayerNet w₁ w₀ b₀ b₁ t =
      (∑ i : Fin N, w₁ i * sigmoid (w₀ i * t + b₀ i)) + b₁ := (rfl)

/-- A single-hidden-layer neural network is a continuous function of its input `t : ℝ`. -/
theorem continuous_singleHiddenLayerNet {N : ℕ} (w₁ w₀ b₀ : Fin N → ℝ) (b₁ : ℝ) :
    Continuous (singleHiddenLayerNet w₁ w₀ b₀ b₁) := by
  rw [singleHiddenLayerNet_def]
  fun_prop

/-- A single-hidden-layer neural network is Borel measurable in its input `t : ℝ`. -/
theorem measurable_singleHiddenLayerNet {N : ℕ} (w₁ w₀ b₀ : Fin N → ℝ) (b₁ : ℝ) :
    Measurable (singleHiddenLayerNet w₁ w₀ b₀ b₁) :=
  (continuous_singleHiddenLayerNet w₁ w₀ b₀ b₁).measurable

end CorrelatorsAndArchitectures

section NeuralNetworkRepresentations

/-- A neural network representation of a measurable random element $\mathbf{x} : \Omega \to X$
with parameter space $(\Upsilon, \mathcal{G})$ consists of measurable maps $\Theta : \Omega \to
\Upsilon$ and $\phi_\theta : \Upsilon \to X$ factoring $\mathbf{x} = \phi_\theta \circ \Theta$.
Working on an arbitrary measurable space `X` uniformly covers path spaces `T → E`, subspaces of
path space, and spaces of tempered distributions. -/
@[ext]
structure NNRepresentation {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] where
  /-- The measurable parameter map $\Theta : \Omega \to \Upsilon$. -/
  theta : Ω → Υ
  /-- The measurable architecture map $\phi_\theta : \Upsilon \to X$. -/
  phi : Υ → X
  /-- Measurability of the parameter map. -/
  measurable_theta : Measurable theta
  /-- Measurability of the architecture map. -/
  measurable_phi : Measurable phi
  /-- Exact factorization $\phi_\theta \circ \Theta = \mathbf{x}$. -/
  factorizes : phi ∘ theta = x

namespace NNRepresentation

variable {Ω X Υ Υ' : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Υ] [MeasurableSpace Υ']

@[simp, grind =]
theorem factorizes_apply {x : Ω → X} (rep : NNRepresentation x Υ) (ω : Ω) :
    rep.phi (rep.theta ω) = x ω :=
  congrFun rep.factorizes ω

/-- Any map admitting a neural network representation is measurable. -/
theorem measurable {x : Ω → X} (rep : NNRepresentation x Υ) : Measurable x := by
  rw [← rep.factorizes]
  exact rep.measurable_phi.comp rep.measurable_theta

/-- Any path-valued map admitting a neural network representation is a stochastic process. -/
theorem isStochasticProcess {T E : Type*} [MeasurableSpace E] {x : Ω → (T → E)}
    (rep : NNRepresentation x Υ) : IsStochasticProcess x :=
  rep.measurable

/-- The parameter measure $\Theta_* P$ on $\Upsilon$ induced by a neural network representation
and an ambient measure $P$ on $\Omega$. -/
noncomputable def parameterMeasure {x : Ω → X} (P : Measure Ω) (rep : NNRepresentation x Υ) :
    Measure Υ :=
  Measure.map rep.theta P

/-- Definitional expansion of `NNRepresentation.parameterMeasure`. -/
theorem parameterMeasure_def {x : Ω → X} (P : Measure Ω) (rep : NNRepresentation x Υ) :
    rep.parameterMeasure P = Measure.map rep.theta P := (rfl)

@[simp, grind =]
theorem parameterMeasure_apply {x : Ω → X} (P : Measure Ω) (rep : NNRepresentation x Υ)
    {s : Set Υ} (hs : MeasurableSet s) :
    rep.parameterMeasure P s = P (rep.theta ⁻¹' s) :=
  Measure.map_apply rep.measurable_theta hs

/-- The parameter measure induced from a probability measure is a probability measure. -/
instance instIsProbabilityMeasureParameterMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {x : Ω → X} (rep : NNRepresentation x Υ) :
    IsProbabilityMeasure (rep.parameterMeasure P) := by
  rw [parameterMeasure_def]
  infer_instance

/-- The parameter measure induced from a probability measure is a probability measure. -/
theorem isProbabilityMeasure_parameterMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {x : Ω → X} (rep : NNRepresentation x Υ) :
    IsProbabilityMeasure (rep.parameterMeasure P) :=
  inferInstance

/-- Pushing forward the parameter measure $\Theta_* P$ along the architecture $\phi_\theta$
recovers the output law $\mathbf{x}_* P$. -/
theorem map_phi_parameterMeasure (P : Measure Ω) {x : Ω → X} (rep : NNRepresentation x Υ) :
    Measure.map rep.phi (rep.parameterMeasure P) = Measure.map x P := by
  rw [parameterMeasure_def, Measure.map_map rep.measurable_phi rep.measurable_theta, rep.factorizes]

/-- For any neural network representation of a real-valued stochastic process, the parameter-space
correlators under `rep.parameterMeasure P` equal the output-space correlators under `P`. -/
theorem paramCorrelator_parameterMeasure_eq_outputCorrelator {T : Type*}
    (P : Measure Ω) {x : Ω → (T → ℝ)} (rep : NNRepresentation x Υ) {n : ℕ} (t : Fin n → T) :
    paramCorrelator (rep.parameterMeasure P) rep.phi t = outputCorrelator P x t :=
  paramCorrelator_eq_outputCorrelator_of_factorizes P x rep.theta rep.phi
    rep.measurable_theta rep.measurable_phi rep.factorizes t

/-- The trivial neural network representation of a measurable map `x : Ω → X` through `X` itself
via `θ = x` and `φ = id`. -/
def trivial {x : Ω → X} (hx : Measurable x) : NNRepresentation x X where
  theta := x
  phi := id
  measurable_theta := hx
  measurable_phi := measurable_id
  factorizes := rfl

@[simp, grind =]
theorem trivial_theta {x : Ω → X} (hx : Measurable x) : (trivial hx).theta = x := (rfl)

@[simp, grind =]
theorem trivial_phi {x : Ω → X} (hx : Measurable x) : (trivial hx).phi = id := (rfl)

/-- Construct a neural network representation of `x : Ω → X` in parameter space `Υ` from a
measurable equivalence `e : X ≃ᵐ Υ`. -/
def ofMeasurableEquiv {x : Ω → X} (hx : Measurable x) (e : X ≃ᵐ Υ) :
    NNRepresentation x Υ where
  theta := e ∘ x
  phi := e.symm
  measurable_theta := e.measurable.comp hx
  measurable_phi := e.symm.measurable
  factorizes := funext fun ω ↦ e.symm_apply_apply (x ω)

/-- Parameter map of `NNRepresentation.ofMeasurableEquiv`. -/
theorem ofMeasurableEquiv_theta {x : Ω → X} (hx : Measurable x) (e : X ≃ᵐ Υ) :
    (ofMeasurableEquiv hx e).theta = e ∘ x := (rfl)

/-- Architecture map of `NNRepresentation.ofMeasurableEquiv`. -/
theorem ofMeasurableEquiv_phi {x : Ω → X} (hx : Measurable x) (e : X ≃ᵐ Υ) :
    (ofMeasurableEquiv hx e).phi = e.symm := (rfl)

@[simp, grind =]
theorem ofMeasurableEquiv_theta_apply {x : Ω → X} (hx : Measurable x) (e : X ≃ᵐ Υ) (ω : Ω) :
    (ofMeasurableEquiv hx e).theta ω = e (x ω) := (rfl)

@[simp, grind =]
theorem ofMeasurableEquiv_phi_apply {x : Ω → X} (hx : Measurable x) (e : X ≃ᵐ Υ) (u : Υ) :
    (ofMeasurableEquiv hx e).phi u = e.symm u := (rfl)

/-- Transport a neural network representation along a measurable equivalence `e : Υ ≃ᵐ Υ'`. -/
def compMeasurableEquiv {x : Ω → X} (rep : NNRepresentation x Υ) (e : Υ ≃ᵐ Υ') :
    NNRepresentation x Υ' where
  theta := e ∘ rep.theta
  phi := rep.phi ∘ e.symm
  measurable_theta := e.measurable.comp rep.measurable_theta
  measurable_phi := rep.measurable_phi.comp e.symm.measurable
  factorizes := funext fun ω ↦ by simp only [comp_apply, e.symm_apply_apply, rep.factorizes_apply]

/-- Parameter map of `NNRepresentation.compMeasurableEquiv`. -/
theorem compMeasurableEquiv_theta {x : Ω → X} (rep : NNRepresentation x Υ) (e : Υ ≃ᵐ Υ') :
    (rep.compMeasurableEquiv e).theta = e ∘ rep.theta := (rfl)

/-- Architecture map of `NNRepresentation.compMeasurableEquiv`. -/
theorem compMeasurableEquiv_phi {x : Ω → X} (rep : NNRepresentation x Υ) (e : Υ ≃ᵐ Υ') :
    (rep.compMeasurableEquiv e).phi = rep.phi ∘ e.symm := (rfl)

@[simp, grind =]
theorem compMeasurableEquiv_theta_apply {x : Ω → X} (rep : NNRepresentation x Υ) (e : Υ ≃ᵐ Υ')
    (ω : Ω) :
    (rep.compMeasurableEquiv e).theta ω = e (rep.theta ω) := (rfl)

@[simp, grind =]
theorem compMeasurableEquiv_phi_apply {x : Ω → X} (rep : NNRepresentation x Υ) (e : Υ ≃ᵐ Υ')
    (u : Υ') :
    (rep.compMeasurableEquiv e).phi u = rep.phi (e.symm u) := (rfl)

end NNRepresentation

section RepPredicates

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Predicate asserting that `x : Ω → X` admits a neural network representation with parameter
space `Υ`. -/
def HasNNRepresentation (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] : Prop :=
  Nonempty (NNRepresentation x Υ)

/-- Definitional expansion of `HasNNRepresentation`. -/
theorem hasNNRepresentation_def (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasNNRepresentation x Υ ↔ Nonempty (NNRepresentation x Υ) :=
  Iff.rfl

@[simp, grind =]
theorem hasNNRepresentation_iff (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasNNRepresentation x Υ ↔ Nonempty (NNRepresentation x Υ) :=
  Iff.rfl

/-- Existential characterization of `HasNNRepresentation` in terms of `θ` and `φ`. -/
theorem hasNNRepresentation_iff_exists (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasNNRepresentation x Υ ↔
      ∃ (θ : Ω → Υ) (φ : Υ → X), Measurable θ ∧ Measurable φ ∧ φ ∘ θ = x := by
  constructor
  · rintro ⟨rep⟩
    exact ⟨rep.theta, rep.phi, rep.measurable_theta, rep.measurable_phi, rep.factorizes⟩
  · rintro ⟨θ, φ, hθ, hφ, hfac⟩
    exact ⟨⟨θ, φ, hθ, hφ, hfac⟩⟩

/-- Predicate asserting that `x : Ω → X` admits an almost-everywhere neural network representation
under `P : Measure Ω` with parameter space `Υ`. -/
def HasAENNRepresentation (P : Measure Ω) (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] : Prop :=
  ∃ (Θ : Ω → Υ) (φ : Υ → X), Measurable Θ ∧ Measurable φ ∧ (fun ω ↦ φ (Θ ω)) =ᵐ[P] x

/-- Definitional expansion of `HasAENNRepresentation`. -/
theorem hasAENNRepresentation_def (P : Measure Ω) (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasAENNRepresentation P x Υ ↔
      ∃ (Θ : Ω → Υ) (φ : Υ → X), Measurable Θ ∧ Measurable φ ∧ (fun ω ↦ φ (Θ ω)) =ᵐ[P] x :=
  Iff.rfl

@[simp, grind =]
theorem hasAENNRepresentation_iff (P : Measure Ω) (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasAENNRepresentation P x Υ ↔
      ∃ (Θ : Ω → Υ) (φ : Υ → X), Measurable Θ ∧ Measurable φ ∧ (fun ω ↦ φ (Θ ω)) =ᵐ[P] x :=
  Iff.rfl

/-- Every exact neural network representation induces an almost-everywhere neural network
representation with respect to any measure `P`. -/
theorem hasAENNRepresentation_of_hasNNRepresentation (P : Measure Ω) {x : Ω → X}
    {Υ : Type*} [MeasurableSpace Υ] (h : HasNNRepresentation x Υ) :
    HasAENNRepresentation P x Υ := by
  obtain ⟨rep⟩ := h
  exact ⟨rep.theta, rep.phi, rep.measurable_theta, rep.measurable_phi,
    Eventually.of_forall fun ω ↦ rep.factorizes_apply ω⟩

/-- Predicate asserting that `x : Ω → X` admits a neural network representation with finitely many
real parameters `Fin n → ℝ`. -/
def HasFiniteParamNNRep (x : Ω → X) : Prop :=
  ∃ n : ℕ, HasNNRepresentation x (Fin n → ℝ)

/-- Definitional expansion of `HasFiniteParamNNRep`. -/
theorem hasFiniteParamNNRep_def (x : Ω → X) :
    HasFiniteParamNNRep x ↔ ∃ n : ℕ, HasNNRepresentation x (Fin n → ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem hasFiniteParamNNRep_iff (x : Ω → X) :
    HasFiniteParamNNRep x ↔ ∃ n : ℕ, Nonempty (NNRepresentation x (Fin n → ℝ)) :=
  Iff.rfl

/-- Predicate asserting that `x : Ω → X` admits a neural network representation with countably
many real parameters `ℕ → ℝ`. -/
def HasCountableParamNNRep (x : Ω → X) : Prop :=
  HasNNRepresentation x (ℕ → ℝ)

/-- Definitional expansion of `HasCountableParamNNRep`. -/
theorem hasCountableParamNNRep_def (x : Ω → X) :
    HasCountableParamNNRep x ↔ HasNNRepresentation x (ℕ → ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem hasCountableParamNNRep_iff (x : Ω → X) :
    HasCountableParamNNRep x ↔ Nonempty (NNRepresentation x (ℕ → ℝ)) :=
  Iff.rfl

/-- Predicate asserting that `x : Ω → X` admits a neural network representation with a single
parameter valued in `[0, 1]`. -/
def HasUnitIntervalNNRep (x : Ω → X) : Prop :=
  HasNNRepresentation x (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `HasUnitIntervalNNRep`. -/
theorem hasUnitIntervalNNRep_def (x : Ω → X) :
    HasUnitIntervalNNRep x ↔ HasNNRepresentation x (Set.Icc (0 : ℝ) 1) :=
  Iff.rfl

@[simp, grind =]
theorem hasUnitIntervalNNRep_iff (x : Ω → X) :
    HasUnitIntervalNNRep x ↔ Nonempty (NNRepresentation x (Set.Icc (0 : ℝ) 1)) :=
  Iff.rfl

/-- Predicate asserting that `x : Ω → X` admits a neural network representation in `Υ` whose
architecture map `φ : Υ → X` is bijective. -/
def HasBijectiveNNRep (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] : Prop :=
  ∃ rep : NNRepresentation x Υ, Bijective rep.phi

/-- Definitional expansion of `HasBijectiveNNRep`. -/
theorem hasBijectiveNNRep_def (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasBijectiveNNRep x Υ ↔ ∃ rep : NNRepresentation x Υ, Bijective rep.phi :=
  Iff.rfl

@[simp, grind =]
theorem hasBijectiveNNRep_iff (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasBijectiveNNRep x Υ ↔ ∃ rep : NNRepresentation x Υ, Bijective rep.phi :=
  Iff.rfl

/-- Predicate asserting that `x : Ω → X` admits a neural network representation in `Υ` whose
architecture map is realized by a Borel isomorphism `e : Υ ≃ᵐ X`. -/
def HasBijectiveMeasurableNNRep (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] : Prop :=
  ∃ (rep : NNRepresentation x Υ) (e : Υ ≃ᵐ X), ∀ u : Υ, e u = rep.phi u

/-- Definitional expansion of `HasBijectiveMeasurableNNRep`. -/
theorem hasBijectiveMeasurableNNRep_def (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasBijectiveMeasurableNNRep x Υ ↔
      ∃ (rep : NNRepresentation x Υ) (e : Υ ≃ᵐ X), ∀ u : Υ, e u = rep.phi u :=
  Iff.rfl

@[simp, grind =]
theorem hasBijectiveMeasurableNNRep_iff (x : Ω → X) (Υ : Type*) [MeasurableSpace Υ] :
    HasBijectiveMeasurableNNRep x Υ ↔
      ∃ (rep : NNRepresentation x Υ) (e : Υ ≃ᵐ X), ∀ u : Υ, e u = rep.phi u :=
  Iff.rfl

/-- Every Borel-invertible neural network representation is bijective. -/
theorem hasBijectiveNNRep_of_hasBijectiveMeasurableNNRep {x : Ω → X}
    {Υ : Type*} [MeasurableSpace Υ] (h : HasBijectiveMeasurableNNRep x Υ) :
    HasBijectiveNNRep x Υ := by
  obtain ⟨rep, e, he⟩ := h
  refine ⟨rep, ?_⟩
  have hfe : rep.phi = e := funext fun u ↦ (he u).symm
  rw [hfe]
  exact e.bijective

/-- Every bijective neural network representation gives a neural network representation. -/
theorem hasNNRepresentation_of_hasBijectiveNNRep {x : Ω → X}
    {Υ : Type*} [MeasurableSpace Υ] (h : HasBijectiveNNRep x Υ) :
    HasNNRepresentation x Υ :=
  ⟨h.choose⟩

/-- A measurable map `x : Ω → X` and a Borel isomorphism `e : X ≃ᵐ Υ` yield a Borel-invertible
neural network representation in `Υ`. -/
theorem hasBijectiveMeasurableNNRep_of_measurableEquiv {x : Ω → X} (hx : Measurable x)
    {Υ : Type*} [MeasurableSpace Υ] (e : X ≃ᵐ Υ) :
    HasBijectiveMeasurableNNRep x Υ :=
  ⟨NNRepresentation.ofMeasurableEquiv hx e, e.symm, fun _ ↦ rfl⟩

/-- Predicate asserting that the law `Measure.map x P` of `x : Ω → X` under `P` equals the
pushforward of the uniform Lebesgue probability measure on `[0, 1]` along a measurable
architecture `φ : Set.Icc (0 : ℝ) 1 → X`. -/
def HasUniformUnitNNRep (P : Measure Ω) (x : Ω → X) : Prop :=
  ∃ φ : Set.Icc (0 : ℝ) 1 → X,
    Measurable φ ∧ Measure.map φ (volume : Measure (Set.Icc (0 : ℝ) 1)) = Measure.map x P

/-- Definitional expansion of `HasUniformUnitNNRep`. -/
theorem hasUniformUnitNNRep_def (P : Measure Ω) (x : Ω → X) :
    HasUniformUnitNNRep P x ↔
      ∃ φ : Set.Icc (0 : ℝ) 1 → X,
        Measurable φ ∧ Measure.map φ (volume : Measure (Set.Icc (0 : ℝ) 1)) = Measure.map x P :=
  Iff.rfl

@[simp, grind =]
theorem hasUniformUnitNNRep_iff (P : Measure Ω) (x : Ω → X) :
    HasUniformUnitNNRep P x ↔
      ∃ φ : Set.Icc (0 : ℝ) 1 → X,
        Measurable φ ∧ Measure.map φ (volume : Measure (Set.Icc (0 : ℝ) 1)) = Measure.map x P :=
  Iff.rfl

end RepPredicates

end NeuralNetworkRepresentations

section GeneralizedQuantumSystems

variable {Ω X S : Type*}

/-- An exact generalized quantum system (GQS): a measurable random element `x : Ω → X` taking
values everywhere in an uncountable standard Borel space `X`. -/
def IsExactGQS [MeasurableSpace Ω] [MeasurableSpace X] (x : Ω → X) : Prop :=
  Measurable x ∧ StandardBorelSpace X ∧ Uncountable X

/-- Definitional expansion of `IsExactGQS`. -/
theorem isExactGQS_def [MeasurableSpace Ω] [MeasurableSpace X] (x : Ω → X) :
    IsExactGQS x ↔ Measurable x ∧ StandardBorelSpace X ∧ Uncountable X :=
  Iff.rfl

@[simp, grind =]
theorem isExactGQS_iff [MeasurableSpace Ω] [MeasurableSpace X] (x : Ω → X) :
    IsExactGQS x ↔ Measurable x ∧ StandardBorelSpace X ∧ Uncountable X :=
  Iff.rfl

namespace IsExactGQS

variable [MeasurableSpace Ω] [MeasurableSpace X] {x : Ω → X}

/-- Extract measurability from `IsExactGQS`. -/
theorem measurable (hx : IsExactGQS x) : Measurable x := hx.1

/-- Extract the `StandardBorelSpace` instance from `IsExactGQS`. -/
theorem standardBorelSpace (hx : IsExactGQS x) : StandardBorelSpace X := hx.2.1

/-- Extract the `Uncountable` instance from `IsExactGQS`. -/
theorem uncountable (hx : IsExactGQS x) : Uncountable X := hx.2.2

/-- An exact GQS has a nonempty state space. -/
theorem nonempty (hx : IsExactGQS x) : Nonempty X := by
  have : Uncountable X := hx.uncountable
  infer_instance

/-- Every path-valued exact GQS is a stochastic process. -/
theorem isStochasticProcess {T E : Type*} [MeasurableSpace E] {y : Ω → (T → E)}
    (hy : IsExactGQS y) : IsStochasticProcess y :=
  hy.measurable

end IsExactGQS

/-- An almost-sure generalized quantum system (GQS): a measurable map `x : Ω → S` taking values
almost surely (with respect to `P`) in a measurable subset `X : Set S` that is an uncountable
standard Borel space in the subspace measurable structure. -/
def IsAlmostSureGQS [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (x : Ω → S) (X : Set S) : Prop :=
  Measurable x ∧ MeasurableSet X ∧ StandardBorelSpace X ∧ Uncountable X ∧ ∀ᵐ ω ∂P, x ω ∈ X

/-- Definitional expansion of `IsAlmostSureGQS`. -/
theorem isAlmostSureGQS_def [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (x : Ω → S) (X : Set S) :
    IsAlmostSureGQS P x X ↔
      Measurable x ∧ MeasurableSet X ∧ StandardBorelSpace X ∧ Uncountable X ∧ ∀ᵐ ω ∂P, x ω ∈ X :=
  Iff.rfl

@[simp, grind =]
theorem isAlmostSureGQS_iff [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (x : Ω → S) (X : Set S) :
    IsAlmostSureGQS P x X ↔
      Measurable x ∧ MeasurableSet X ∧ StandardBorelSpace X ∧ Uncountable X ∧ ∀ᵐ ω ∂P, x ω ∈ X :=
  Iff.rfl

namespace IsAlmostSureGQS

variable [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {x : Ω → S} {X : Set S}

/-- Extract measurability of `x` from `IsAlmostSureGQS`. -/
theorem measurable (hx : IsAlmostSureGQS P x X) : Measurable x := hx.1

/-- Extract measurability of the support set `X` from `IsAlmostSureGQS`. -/
theorem measurableSet (hx : IsAlmostSureGQS P x X) : MeasurableSet X := hx.2.1

/-- Extract the `StandardBorelSpace` instance on `X` from `IsAlmostSureGQS`. -/
theorem standardBorelSpace (hx : IsAlmostSureGQS P x X) : StandardBorelSpace X := hx.2.2.1

/-- Extract the `Uncountable` instance on `X` from `IsAlmostSureGQS`. -/
theorem uncountable (hx : IsAlmostSureGQS P x X) : Uncountable X := hx.2.2.2.1

/-- Extract the almost-everywhere membership `∀ᵐ ω ∂P, x ω ∈ X` from `IsAlmostSureGQS`. -/
theorem ae_mem (hx : IsAlmostSureGQS P x X) : ∀ᵐ ω ∂P, x ω ∈ X := hx.2.2.2.2

/-- The target subspace `X` of an almost-sure GQS is nonempty. -/
theorem nonempty (hx : IsAlmostSureGQS P x X) : Nonempty X := by
  have : Uncountable X := hx.uncountable
  infer_instance

/-- Every exact GQS `x : Ω → S` is an almost-sure GQS on `Set.univ` for any measure `P`. -/
theorem of_isExactGQS (P : Measure Ω) {y : Ω → S} (hy : IsExactGQS y) :
    IsAlmostSureGQS P y Set.univ := by
  have : StandardBorelSpace S := hy.standardBorelSpace
  have : Uncountable S := hy.uncountable
  refine ⟨hy.measurable, MeasurableSet.univ, MeasurableSet.univ.standardBorel, ?_,
    Eventually.of_forall fun _ ↦ Set.mem_univ _⟩
  exact (Equiv.Set.univ S).uncountable_iff.mpr inferInstance

/-- Any measurable map taking values almost surely in a measurable uncountable subset `X` of a
standard Borel space `S` forms an almost-sure GQS. -/
theorem of_standardBorelSpace [StandardBorelSpace S] (hx : Measurable x)
    (hX : MeasurableSet X) (hUnc : Uncountable X) (hae : ∀ᵐ ω ∂P, x ω ∈ X) :
    IsAlmostSureGQS P x X :=
  ⟨hx, hX, hX.standardBorel, hUnc, hae⟩

end IsAlmostSureGQS

end GeneralizedQuantumSystems

section NonVacuity

/-- Non-vacuity witness: the identity map on `ℝ` is a non-degenerate exact GQS. -/
theorem nonVacuity_isExactGQS_real :
    Nontrivial ℝ ∧ IsExactGQS (id : ℝ → ℝ) :=
  ⟨inferInstance, measurable_id, inferInstance, inferInstance⟩

/-- Non-vacuity witness: the identity stochastic process on `ℕ → ℝ` is an exact GQS admitting a
Borel-invertible countable-parameter neural network representation. -/
theorem nonVacuity_isExactGQS_piReal :
    IsExactGQS (id : (ℕ → ℝ) → (ℕ → ℝ)) ∧
      IsStochasticProcess (id : (ℕ → ℝ) → (ℕ → ℝ)) ∧
      HasCountableParamNNRep (id : (ℕ → ℝ) → (ℕ → ℝ)) ∧
      HasBijectiveMeasurableNNRep (id : (ℕ → ℝ) → (ℕ → ℝ)) (ℕ → ℝ) := by
  have hUnc : Uncountable (ℕ → ℝ) :=
    Function.Injective.uncountable (f := fun r : ℝ ↦ fun _ : ℕ ↦ r)
      fun _ _ h ↦ congrFun h 0
  have hid : IsExactGQS (id : (ℕ → ℝ) → (ℕ → ℝ)) :=
    ⟨measurable_id, inferInstance, hUnc⟩
  refine ⟨hid, hid.isStochasticProcess, ⟨NNRepresentation.trivial measurable_id⟩,
    ⟨NNRepresentation.trivial measurable_id, MeasurableEquiv.refl _, fun u ↦ by simp⟩⟩

/-- Non-vacuity witness: the uniform probability measure on `[0, 1]` and its inclusion into `ℝ`
form an almost-sure GQS with a uniform unit-interval neural network representation. -/
theorem nonVacuity_isAlmostSureGQS_unitInterval :
    IsProbabilityMeasure (volume : Measure (Set.Icc (0 : ℝ) 1)) ∧
      IsAlmostSureGQS (volume : Measure (Set.Icc (0 : ℝ) 1))
        (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) (Set.Icc (0 : ℝ) 1) ∧
      HasUniformUnitNNRep (volume : Measure (Set.Icc (0 : ℝ) 1))
        (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := by
  have hUnc : Uncountable (Set.Icc (0 : ℝ) 1) := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_Icc_real zero_lt_one]
    exact Cardinal.aleph0_lt_continuum
  have hGQS : IsAlmostSureGQS (volume : Measure (Set.Icc (0 : ℝ) 1))
      (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) (Set.Icc (0 : ℝ) 1) :=
    IsAlmostSureGQS.of_standardBorelSpace measurable_subtype_coe measurableSet_Icc hUnc
      (Eventually.of_forall fun u ↦ u.property)
  refine ⟨inferInstance, hGQS, ⟨Subtype.val, measurable_subtype_coe, rfl⟩⟩

/-- Non-vacuity witness: a width-1 single-hidden-layer sigmoid network is non-constant on `ℝ`. -/
theorem nonVacuity_singleHiddenLayerNet_nontrivial :
    singleHiddenLayerNet (N := 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 0 ≠
      singleHiddenLayerNet (N := 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 0 1 := by
  rw [singleHiddenLayerNet_apply, singleHiddenLayerNet_apply]
  simp only [Fin.sum_univ_one, one_mul, mul_zero, mul_one, add_zero]
  rw [sigmoid_eq_real_sigmoid]
  exact ne_of_lt (Real.sigmoid_lt zero_lt_one)

end NonVacuity

end Papers.arxiv_2601_14453

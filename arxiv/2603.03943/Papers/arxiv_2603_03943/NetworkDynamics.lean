module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramachandran Anantharaman, Renato Vizuete,
   Julien M. Hendrickx and Alexandre Mauroy, "Identification of Nonlinear Acyclic Networks in
   Continuous Time from Nonzero Initial Conditions and Full Excitations", arXiv:2603.03943,
   https://arxiv.org/abs/2603.03943. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2603_03943.AcyclicDigraphOps
public import Papers.arxiv_2603_03943.AnalyticClasses

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Continuous-Time Nonlinear Network Dynamics and Identifiability Framework

This module formalizes the continuous-time nonlinear acyclic network ODE system, its global
trajectory operator, analyticity and smoothness regularity, ancestor localization, parametric
differentiation under the integral sign, measurement output model, and network identifiability
predicates from `main.tex`:

1. **ODE system and global trajectory operator** (`\eqref{eq:model}`, `\eqref{eq:ideal_Fi_0}`,
   `\eqref{eq:ideal_Fi}`): `IsNetworkSolution` characterizing solutions to
   $\dot{x}_i = \sum_{j \in \mathcal{N}_i} f_{i,j}(x_j) + u_i$, well-founded construction of the
   canonical global trajectory `networkTrajectory`, existence
   (`isNetworkSolution_networkTrajectory`), uniqueness
   (`eq_networkTrajectory_of_isNetworkSolution`), and the edge-integral decomposition
   `edgeIntegralPart`.
2. **Analyticity, smoothness, ancestor localization, and Leibniz rules**: entire real-analyticity
   in time for constant inputs (`analyticOnNhd_networkTrajectory`,
   `analyticOnNhd_edgeIntegralPart`), joint smoothness in initial conditions, constant inputs, and
   time (`contDiff_networkTrajectory_constInput`, `contDiff_edgeIntegralPart_constInput`), ancestor
   localization and subgraph removal (`networkTrajectory_eqOn_of_ancestors`,
   `edgeIntegralPart_eq_of_strictAncestors`, `networkTrajectory_removeVertex_eq`,
   `edgeIntegralPart_removeVertex_eq`), and parametric differentiation under the integral sign
   (`hasDerivAt_edgeIntegralPart_constInput_update_input`,
   `hasDerivAt_edgeIntegralPart_constInput_update_init`).
3. **Measurement model and identifiability definitions**: row-selector measurement matrices
`IsMeasurementMatrix`,
   measured node sets `measuredNodesOfMatrix`, linear output `measuredOutput` with equivalence
   `measuredOutput_eq_iff`, the partially ordered set `MeasuredFunctions`, valid edge families
   `IsValidEdgeFamily`, general / zero-IC constant-input / multi-IC zero-input agreement and
   identifiability predicates, implication lemmas, and the unmeasured-sink necessity theorem
   `not_isNetworkIdentifiable_of_unmeasured_sink`.

## Main declarations

- `Papers.arxiv_2603_03943.IsNetworkSolution`, `Papers.arxiv_2603_03943.networkTrajectory`,
  `Papers.arxiv_2603_03943.networkTrajectory_eq`,
  `Papers.arxiv_2603_03943.isNetworkSolution_networkTrajectory`,
  `Papers.arxiv_2603_03943.eq_networkTrajectory_of_isNetworkSolution`,
  `Papers.arxiv_2603_03943.edgeIntegralPart`
- `Papers.arxiv_2603_03943.analyticOnNhd_networkTrajectory`,
  `Papers.arxiv_2603_03943.analyticOnNhd_edgeIntegralPart`,
  `Papers.arxiv_2603_03943.contDiff_networkTrajectory_constInput`,
  `Papers.arxiv_2603_03943.contDiff_edgeIntegralPart_constInput`
- `Papers.arxiv_2603_03943.networkTrajectory_eqOn_of_ancestors`,
  `Papers.arxiv_2603_03943.edgeIntegralPart_eq_of_strictAncestors`,
  `Papers.arxiv_2603_03943.networkTrajectory_eq_zero_of_ancestors`,
  `Papers.arxiv_2603_03943.networkTrajectory_eq_constInput_of_strictAncestors_zero`,
  `Papers.arxiv_2603_03943.networkTrajectory_removeVertex_eq`,
  `Papers.arxiv_2603_03943.edgeIntegralPart_removeVertex_eq`
- `Papers.arxiv_2603_03943.hasDerivAt_edgeIntegralPart_constInput_update_input`,
  `Papers.arxiv_2603_03943.hasDerivAt_edgeIntegralPart_constInput_update_init`
- `Papers.arxiv_2603_03943.IsMeasurementMatrix`,
  `Papers.arxiv_2603_03943.measuredNodesOfMatrix`,
  `Papers.arxiv_2603_03943.measuredOutput`, `Papers.arxiv_2603_03943.measuredOutput_eq_iff`,
  `Papers.arxiv_2603_03943.MeasuredFunctions`, `Papers.arxiv_2603_03943.IsValidEdgeFamily`
- `Papers.arxiv_2603_03943.MeasuredTrajectoriesEq`,
  `Papers.arxiv_2603_03943.MeasuredZeroICConstInputEq`,
  `Papers.arxiv_2603_03943.MeasuredMultiICZeroInputEq`,
  `Papers.arxiv_2603_03943.IsEdgeIdentifiable`, `Papers.arxiv_2603_03943.IsNetworkIdentifiable`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_of_zeroICConstInput`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_of_multiICZeroInput`,
  `Papers.arxiv_2603_03943.not_isNetworkIdentifiable_of_unmeasured_sink`

## Source correspondence

- `main.tex`:
  - Section `\label{sec:problem}` (ll. 211–289): `\eqref{eq:model}`, `\eqref{eq:ideal_Fi_0}`,
    `\eqref{eq:ideal_Fi}`, `IsMeasurementMatrix`, `measuredNodesOfMatrix`, `measuredOutput`,
    `\label{def:set_measured_functions}` (`MeasuredFunctions`),
    `\label{def:math_identifiability}` (`IsEdgeIdentifiable`, `IsNetworkIdentifiable`).
  - Section `\label{sec:trees}` (ll. 330–342, 405–406) & Section `\label{sec:DAG}`
    (ll. 461–517, 918–945): analyticity, smoothness, ancestor localization, vertex removal,
    Leibniz differentiation under the integral sign, and unmeasured-sink non-identifiability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03943

open MeasureTheory Set Filter Topology Matrix
open scoped ContDiff Interval

section OdeAndTrajectory
variable {V : Type*}

/-- A trajectory family `x : V → ℝ → ℝ` solves the continuous-time nonlinear network ODE system
`\eqref{eq:model}` with initial state `x₀` and excitation `u` when `x i 0 = x₀ i` and
$\dot{x}_i(t) = \sum_{j \in \mathcal{N}_i} f_{i,j}(x_j(t)) + u_i(t)$ for all `i` and `t`. -/
def IsNetworkSolution (D : Digraph V) [Fintype V] (f : V → V → ℝ → ℝ) (x₀ : V → ℝ)
    (u : ℝ → V → ℝ) (x : V → ℝ → ℝ) : Prop :=
  (∀ i : V, x i 0 = x₀ i) ∧
    ∀ i : V, ∀ t : ℝ, HasDerivAt (x i) (∑ j ∈ inNeighborFinset D i, f i j (x j t) + u t i) t

/-- Definitional unfolding of `IsNetworkSolution`. -/
lemma isNetworkSolution_def (D : Digraph V) [Fintype V] (f : V → V → ℝ → ℝ) (x₀ : V → ℝ)
    (u : ℝ → V → ℝ) (x : V → ℝ → ℝ) :
    IsNetworkSolution D f x₀ u x =
      ((∀ i : V, x i 0 = x₀ i) ∧
        ∀ i : V, ∀ t : ℝ,
          HasDerivAt (x i) (∑ j ∈ inNeighborFinset D i, f i j (x j t) + u t i) t) := rfl

/-- Characterization of `IsNetworkSolution`. -/
@[simp, grind =]
theorem isNetworkSolution_iff {D : Digraph V} [Fintype V] {f : V → V → ℝ → ℝ} {x₀ : V → ℝ}
    {u : ℝ → V → ℝ} {x : V → ℝ → ℝ} :
    IsNetworkSolution D f x₀ u x ↔
      (∀ i : V, x i 0 = x₀ i) ∧
        ∀ i : V, ∀ t : ℝ,
          HasDerivAt (x i) (∑ j ∈ inNeighborFinset D i, f i j (x j t) + u t i) t := .rfl

/-- The canonical global trajectory operator $x_i(t) = F_i(x^0, u, t)$ on a finite acyclic
network, constructed by well-founded recursion along `Relation.TransGen D.Adj`. -/
noncomputable def networkTrajectory (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) : V → ℝ → ℝ :=
  (wellFounded_transGen_adj hD).fix (C := fun _ ↦ ℝ → ℝ) fun i rec t ↦
    x₀ i + ∫ τ in (0 : ℝ)..t,
      (∑ j ∈ (inNeighborFinset D i).attach,
        f i j.1 (rec j.1 (.single (mem_inNeighborFinset_iff.mp j.2)) τ)) + u τ i

/-- Definitional unfolding of `networkTrajectory`. -/
lemma networkTrajectory_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) :
    networkTrajectory D hD f x₀ u =
      (wellFounded_transGen_adj hD).fix (C := fun _ ↦ ℝ → ℝ) fun i rec t ↦
        x₀ i + ∫ τ in (0 : ℝ)..t,
          (∑ j ∈ (inNeighborFinset D i).attach,
            f i j.1 (rec j.1 (.single (mem_inNeighborFinset_iff.mp j.2)) τ)) + u τ i := rfl

/-- Integral recurrence satisfied by `networkTrajectory` at each vertex `i` and time `t`. -/
theorem networkTrajectory_eq (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) (i : V) (t : ℝ) :
    networkTrajectory D hD f x₀ u i t =
      x₀ i + ∫ τ in (0 : ℝ)..t,
        (∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ)) + u τ i := by
  rw [networkTrajectory_def, WellFounded.fix_eq]
  congr 2 with τ
  congr 1
  exact Finset.sum_attach (inNeighborFinset D i)
    (fun j ↦ f i j (networkTrajectory D hD f x₀ u j τ))

/-- At time `t = 0`, `networkTrajectory` equals the initial state `x₀`. -/
@[simp]
theorem networkTrajectory_zero (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) (i : V) :
    networkTrajectory D hD f x₀ u i 0 = x₀ i := by
  rw [networkTrajectory_eq, intervalIntegral.integral_same, add_zero]

private theorem continuous_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    (hF : ∀ j ∈ s, Continuous (F j)) : Continuous fun t ↦ ∑ j ∈ s, F j t := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private theorem continuous_network_integrand [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ : V → ℝ) {u : ℝ → V → ℝ} (hu : Continuous u) :
    ∀ i : V, Continuous (networkTrajectory D hD f x₀ u i) := by
  intro i
  induction i using (wellFounded_transGen_adj hD).induction with
  | h i ih =>
    have hint_cont : Continuous fun τ : ℝ ↦
        (∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ)) + u τ i := by
      refine Continuous.add ?_ ((continuous_apply i).comp hu)
      refine continuous_finset_sum _ fun j hj ↦ ?_
      have hji : D.Adj j i := mem_inNeighborFinset_iff.mp hj
      exact (hf i j hji).comp (ih j (.single hji))
    have hEq : networkTrajectory D hD f x₀ u i = fun t ↦
        x₀ i + ∫ τ in (0 : ℝ)..t,
          (∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ)) + u τ i :=
      funext (networkTrajectory_eq D hD f x₀ u i)
    rw [hEq]
    refine continuous_const.add (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    exact (intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
      (hint_cont.aestronglyMeasurable.stronglyMeasurableAtFilter)
      hint_cont.continuousAt).continuousAt

/-- Under continuous edge functions and continuous input `u`, every node trajectory
`networkTrajectory D hD f x₀ u i` is continuous in time. -/
theorem continuous_networkTrajectory [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ : V → ℝ) {u : ℝ → V → ℝ} (hu : Continuous u) (i : V) :
    Continuous (networkTrajectory D hD f x₀ u i) :=
  continuous_network_integrand hD hf x₀ hu i

private theorem continuous_edgeSum [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ : V → ℝ) {u : ℝ → V → ℝ} (hu : Continuous u) (i : V) :
    Continuous fun τ : ℝ ↦
      ∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ) :=
  continuous_finset_sum _ fun j hj ↦
    (hf i j (mem_inNeighborFinset_iff.mp hj)).comp
      (continuous_networkTrajectory hD hf x₀ hu j)

/-- Under continuous edge functions and continuous input `u`, `networkTrajectory` is differentiable
at every time `t` with the network ODE derivative. -/
theorem hasDerivAt_networkTrajectory [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ : V → ℝ) {u : ℝ → V → ℝ} (hu : Continuous u) (i : V) (t : ℝ) :
    HasDerivAt (networkTrajectory D hD f x₀ u i)
      (∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j t) + u t i) t := by
  have hint_cont : Continuous fun τ : ℝ ↦
      (∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ)) + u τ i :=
    (continuous_edgeSum hD hf x₀ hu i).add ((continuous_apply i).comp hu)
  have hderiv := (hasDerivAt_const t (x₀ i)).add
    (intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
      hint_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hint_cont.continuousAt)
  rw [zero_add] at hderiv
  convert hderiv using 1
  exact funext (networkTrajectory_eq D hD f x₀ u i)

/-- Under continuous edge functions and continuous input `u`, `networkTrajectory` solves the
network ODE system. -/
theorem isNetworkSolution_networkTrajectory [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ : V → ℝ) {u : ℝ → V → ℝ} (hu : Continuous u) :
    IsNetworkSolution D f x₀ u (networkTrajectory D hD f x₀ u) :=
  ⟨fun i ↦ networkTrajectory_zero D hD f x₀ u i,
    fun i t ↦ hasDerivAt_networkTrajectory hD hf x₀ hu i t⟩

/-- **Uniqueness of solutions on a DAG**: any solution `x` to `IsNetworkSolution D f x₀ u x` agrees
with `networkTrajectory D hD f x₀ u` everywhere. -/
theorem eq_networkTrajectory_of_isNetworkSolution [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    {x₀ : V → ℝ} {u : ℝ → V → ℝ} (hu : Continuous u) {x : V → ℝ → ℝ}
    (hx : IsNetworkSolution D f x₀ u x) :
    x = networkTrajectory D hD f x₀ u := by
  funext i t
  induction i using (wellFounded_transGen_adj hD).induction generalizing t with
  | h i ih =>
    have hdiff : ∀ τ : ℝ, HasDerivAt (fun s ↦ x i s - networkTrajectory D hD f x₀ u i s) 0 τ := by
      intro τ
      have h1 := hx.2 i τ
      have h2 := hasDerivAt_networkTrajectory hD hf x₀ hu i τ
      have hsum :
          ∑ j ∈ inNeighborFinset D i, f i j (x j τ) =
            ∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (.single (mem_inNeighborFinset_iff.mp hj)) τ]
      rw [hsum] at h1
      have hsub := h1.sub h2
      rw [sub_self] at hsub
      exact hsub
    have hconst : x i t - networkTrajectory D hD f x₀ u i t =
        x i 0 - networkTrajectory D hD f x₀ u i 0 :=
      is_const_of_deriv_eq_zero (fun τ ↦ (hdiff τ).differentiableAt)
        (fun τ ↦ (hdiff τ).deriv) t 0
    rw [hx.1 i, networkTrajectory_zero, sub_self, sub_eq_zero] at hconst
    exact hconst

/-- The edge-integral contribution $g_i(x^0, u, t) = \int_0^t \sum_{j \in \mathcal{N}_i}
f_{i,j}(x_j(\tau))\, d\tau$ at vertex `i` and time `t`. -/
noncomputable def edgeIntegralPart (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) (i : V) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, ∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ)

/-- Definitional unfolding of `edgeIntegralPart`. -/
lemma edgeIntegralPart_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) (i : V) (t : ℝ) :
    edgeIntegralPart D hD f x₀ u i t =
      ∫ τ in (0 : ℝ)..t,
        ∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ) := rfl

/-- At `t = 0`, `edgeIntegralPart` vanishes. -/
@[simp]
theorem edgeIntegralPart_zero (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) (i : V) :
    edgeIntegralPart D hD f x₀ u i 0 = 0 := by
  rw [edgeIntegralPart_def, intervalIntegral.integral_same]

/-- Under continuous edge functions and continuous input `u`, `edgeIntegralPart` is continuous in
time. -/
theorem continuous_edgeIntegralPart [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ : V → ℝ) {u : ℝ → V → ℝ} (hu : Continuous u) (i : V) :
    Continuous (edgeIntegralPart D hD f x₀ u i) := by
  have hcont := continuous_edgeSum hD hf x₀ hu i
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  simpa only [funext (edgeIntegralPart_def D hD f x₀ u i)] using
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).continuousAt

/-- Decomposition of `networkTrajectory` into `edgeIntegralPart`, integrated input, and initial
condition. -/
theorem networkTrajectory_eq_edgeIntegralPart_add [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ : V → ℝ) {u : ℝ → V → ℝ} (hu : Continuous u) (i : V) (t : ℝ) :
    networkTrajectory D hD f x₀ u i t =
      edgeIntegralPart D hD f x₀ u i t + (∫ τ in (0 : ℝ)..t, u τ i) + x₀ i := by
  rw [networkTrajectory_eq, edgeIntegralPart_def]
  have h1 : IntervalIntegrable
      (fun τ ↦ ∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ u j τ))
      volume 0 t :=
    (continuous_edgeSum hD hf x₀ hu i).intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun τ ↦ u τ i) volume 0 t :=
    ((continuous_apply i).comp hu).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add h1 h2]
  ring

/-- Constant-input formula $x_i(t) = g_i(x^0, u_c, t) + (u_c)_i t + x_i^0$. -/
theorem networkTrajectory_constInput_eq [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ u_c : V → ℝ) (i : V) (t : ℝ) :
    networkTrajectory D hD f x₀ (fun _ ↦ u_c) i t =
      edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) i t + u_c i * t + x₀ i := by
  rw [networkTrajectory_eq_edgeIntegralPart_add hD hf x₀ continuous_const i t,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t (u_c i)]

/-- Expressing `edgeIntegralPart` as `networkTrajectory` minus the direct input and initial state
terms for constant inputs. -/
theorem edgeIntegralPart_eq_sub_constInput [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → Continuous (f i j))
    (x₀ u_c : V → ℝ) (i : V) (t : ℝ) :
    edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) i t =
      networkTrajectory D hD f x₀ (fun _ ↦ u_c) i t - u_c i * t - x₀ i := by
  linarith [networkTrajectory_constInput_eq hD hf x₀ u_c i t]

end OdeAndTrajectory

section AnalyticAndSmooth
variable {V : Type*}

private theorem continuous_of_analyticOnNhd {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) :
    Continuous g :=
  continuous_iff_continuousAt.mpr fun x ↦ (hg x (Set.mem_univ x)).continuousAt

private theorem analyticOnNhd_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    (hF : ∀ j ∈ s, AnalyticOnNhd ℝ (F j) Set.univ) :
    AnalyticOnNhd ℝ (fun t ↦ ∑ j ∈ s, F j t) Set.univ := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact analyticOnNhd_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- For entire real-analytic edge functions and constant inputs, every node trajectory is entire
real-analytic in time `t`. -/
theorem analyticOnNhd_networkTrajectory [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → AnalyticOnNhd ℝ (f i j) Set.univ)
    (x₀ u_c : V → ℝ) (i : V) :
    AnalyticOnNhd ℝ (fun t ↦ networkTrajectory D hD f x₀ (fun _ ↦ u_c) i t) Set.univ := by
  have hfc : ∀ i j, D.Adj j i → Continuous (f i j) :=
    fun a b hab ↦ continuous_of_analyticOnNhd (hf a b hab)
  induction i using (wellFounded_transGen_adj hD).induction with
  | h i ih =>
    have hsum : AnalyticOnNhd ℝ (fun τ ↦
        ∑ j ∈ inNeighborFinset D i, f i j (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j τ))
        Set.univ := by
      refine analyticOnNhd_finset_sum _ fun j hj ↦ ?_
      have hji : D.Adj j i := mem_inNeighborFinset_iff.mp hj
      exact (hf i j hji).comp (ih j (.single hji)) (Set.mapsTo_univ _ _)
    have hint : AnalyticOnNhd ℝ (fun t ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) i t) Set.univ :=
      analyticOnNhd_primitive_zero hsum
    have hEq : (fun t ↦ networkTrajectory D hD f x₀ (fun _ ↦ u_c) i t) =
        fun t ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) i t + u_c i * t + x₀ i :=
      funext (networkTrajectory_constInput_eq hD hfc x₀ u_c i)
    rw [hEq]
    exact (hint.add (analyticOnNhd_const.mul analyticOnNhd_id)).add analyticOnNhd_const

/-- For entire real-analytic edge functions and constant inputs, `edgeIntegralPart` is entire
real-analytic in time `t`. -/
theorem analyticOnNhd_edgeIntegralPart [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → AnalyticOnNhd ℝ (f i j) Set.univ)
    (x₀ u_c : V → ℝ) (i : V) :
    AnalyticOnNhd ℝ (fun t ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) i t) Set.univ := by
  refine analyticOnNhd_primitive_zero (analyticOnNhd_finset_sum _ fun j hj ↦ ?_)
  have hji : D.Adj j i := mem_inNeighborFinset_iff.mp hj
  exact (hf i j hji).comp (analyticOnNhd_networkTrajectory hD hf x₀ u_c j) (Set.mapsTo_univ _ _)

private theorem contDiff_intervalIntegral_zero_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ∞} {H : E × ℝ → ℝ} (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun p : E × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, H (p.1, τ)) := by
  let α := Set.Icc (0 : ℝ) 1
  have : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure α := Measure.comap Subtype.val volume
  have hg : Integrable (fun _ : α ↦ (1 : ℝ)) μ :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  let F : (E × ℝ) × ℝ → ℝ := fun q ↦ H (q.1.1, q.1.2 * q.2)
  have hF : ContDiffOn ℝ n F Set.univ :=
    (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))).contDiffOn
  have hint_cd : ContDiffOn ℝ n
      (fun p : E × ℝ ↦ ∫ y : α, (1 : ℝ) • F (p, y.1) ∂μ) Set.univ :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hg continuous_subtype_val isOpen_univ hF
      (fun _ _ _ ↦ Set.mem_univ _)
  have hint_eq : ∀ p : E × ℝ,
      p.2 * (∫ y : α, (1 : ℝ) • F (p, y.1) ∂μ) = ∫ τ in (0 : ℝ)..p.2, H (p.1, τ) := by
    intro p
    simp only [one_smul, F]
    have hsub : ∫ y : α, H (p.1, p.2 * y.1) ∂μ = ∫ s in Set.Icc (0 : ℝ) 1, H (p.1, p.2 * s) :=
      integral_subtype measurableSet_Icc (fun s ↦ H (p.1, p.2 * s))
    rw [hsub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left (fun τ ↦ H (p.1, τ)),
      mul_zero, mul_one]
  convert (contDiff_snd.mul (contDiffOn_univ.mp hint_cd)) using 1
  funext p
  exact (hint_eq p).symm

/-- Joint `C^n` smoothness (including `n = ⊤ : ℕ∞`, i.e., `C^∞`) of `networkTrajectory` in
`(x₀, u_c, t)` for `C^n` edge functions and constant inputs. -/
theorem contDiff_networkTrajectory_constInput [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {n : ℕ∞} {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → ContDiff ℝ n (f i j)) (i : V) :
    ContDiff ℝ n (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦
      networkTrajectory D hD f p.1 (fun _ ↦ p.2.1) i p.2.2) := by
  induction i using (wellFounded_transGen_adj hD).induction with
  | h i ih =>
    let H : ((V → ℝ) × (V → ℝ)) × ℝ → ℝ := fun q ↦
      (∑ j ∈ inNeighborFinset D i,
        f i j (networkTrajectory D hD f q.1.1 (fun _ ↦ q.1.2) j q.2)) + q.1.2 i
    have hH : ContDiff ℝ n H := by
      refine ContDiff.add (ContDiff.sum fun j hj ↦ ?_) ?_
      · have hji : D.Adj j i := mem_inNeighborFinset_iff.mp hj
        have hcomp : ContDiff ℝ n (fun q : ((V → ℝ) × (V → ℝ)) × ℝ ↦
            networkTrajectory D hD f q.1.1 (fun _ ↦ q.1.2) j q.2) :=
          (ih j (.single hji)).comp
            ((contDiff_fst.comp contDiff_fst).prodMk
              ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
        exact (hf i j hji).comp hcomp
      · exact (ContinuousLinearMap.proj (R := ℝ) (ι := V) (φ := fun _ ↦ ℝ) i).contDiff.comp
          (contDiff_snd.comp contDiff_fst)
    have hint : ContDiff ℝ n (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦
        ∫ τ in (0 : ℝ)..p.2.2, H ((p.1, p.2.1), τ)) :=
      (contDiff_intervalIntegral_zero_param hH).comp
        ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_snd.comp contDiff_snd))
    have hx₀ : ContDiff ℝ n (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ p.1 i) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := V) (φ := fun _ ↦ ℝ) i).contDiff.comp contDiff_fst
    convert (hx₀.add hint) using 1
    funext p
    exact networkTrajectory_eq D hD f p.1 (fun _ ↦ p.2.1) i p.2.2

/-- Joint `C^n` smoothness (including `n = ⊤ : ℕ∞`, i.e., `C^∞`) of `edgeIntegralPart` in
`(x₀, u_c, t)` for `C^n` edge functions and constant inputs. -/
theorem contDiff_edgeIntegralPart_constInput [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {n : ℕ∞} {f : V → V → ℝ → ℝ} (hf : ∀ i j, D.Adj j i → ContDiff ℝ n (f i j)) (i : V) :
    ContDiff ℝ n (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦
      edgeIntegralPart D hD f p.1 (fun _ ↦ p.2.1) i p.2.2) := by
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) :=
    fun a b hab ↦ (hf a b hab).continuous
  have htraj := contDiff_networkTrajectory_constInput hD hf i
  have hu : ContDiff ℝ n (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ p.2.1 i * p.2.2) :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := V) (φ := fun _ ↦ ℝ) i).contDiff.comp
      (contDiff_fst.comp contDiff_snd)).mul (contDiff_snd.comp contDiff_snd)
  have hx₀ : ContDiff ℝ n (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ p.1 i) :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := V) (φ := fun _ ↦ ℝ) i).contDiff.comp contDiff_fst
  convert ((htraj.sub hu).sub hx₀) using 1
  funext p
  exact edgeIntegralPart_eq_sub_constInput hD hfc p.1 p.2.1 i p.2.2

end AnalyticAndSmooth

section AncestorLocalization
variable {V : Type*}

/-- **Ancestor localization for `networkTrajectory`**: the trajectory at vertex `i` depends only
on initial conditions `x₀ w`, inputs `u · w`, and edge functions `f b a` at ancestors `w` and `b`
reaching `i` (`Relation.ReflTransGen D.Adj · i`). -/
theorem networkTrajectory_eqOn_of_ancestors [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f f' : V → V → ℝ → ℝ} {x₀ x₀' : V → ℝ} {u u' : ℝ → V → ℝ} {i : V}
    (hx₀ : ∀ w, Relation.ReflTransGen D.Adj w i → x₀ w = x₀' w)
    (hu : ∀ w, Relation.ReflTransGen D.Adj w i → ∀ τ, u τ w = u' τ w)
    (hf : ∀ a b, D.Adj a b → Relation.ReflTransGen D.Adj b i → ∀ z, f b a z = f' b a z) :
    ∀ t : ℝ, networkTrajectory D hD f x₀ u i t = networkTrajectory D hD f' x₀' u' i t := by
  have hgen : ∀ w, Relation.ReflTransGen D.Adj w i →
      ∀ t : ℝ, networkTrajectory D hD f x₀ u w t = networkTrajectory D hD f' x₀' u' w t := by
    intro w
    induction w using (wellFounded_transGen_adj hD).induction with
    | h w ih =>
      intro hwi t
      rw [networkTrajectory_eq, networkTrajectory_eq, hx₀ w hwi]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hu w hwi τ]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have haw : D.Adj a w := mem_inNeighborFinset_iff.mp ha
      rw [hf a w haw hwi, ih a (.single haw) (.head haw hwi) τ]
  exact hgen i .refl

/-- **Strict-ancestor localization for `edgeIntegralPart`**: `edgeIntegralPart` at vertex `i`
depends only on initial conditions and inputs at strict ancestors `Relation.TransGen D.Adj w i`,
and on edge functions `f b a` with `D.Adj a b` and `Relation.ReflTransGen D.Adj b i`. -/
theorem edgeIntegralPart_eq_of_strictAncestors [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f f' : V → V → ℝ → ℝ} {x₀ x₀' : V → ℝ} {u u' : ℝ → V → ℝ} {i : V}
    (hx₀ : ∀ w, Relation.TransGen D.Adj w i → x₀ w = x₀' w)
    (hu : ∀ w, Relation.TransGen D.Adj w i → ∀ τ, u τ w = u' τ w)
    (hf : ∀ a b, D.Adj a b → Relation.ReflTransGen D.Adj b i → ∀ z, f b a z = f' b a z)
    (t : ℝ) :
    edgeIntegralPart D hD f x₀ u i t = edgeIntegralPart D hD f' x₀' u' i t := by
  rw [edgeIntegralPart_def, edgeIntegralPart_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : D.Adj j i := mem_inNeighborFinset_iff.mp hj
  rw [hf j i hji .refl]
  congr 1
  exact networkTrajectory_eqOn_of_ancestors hD
    (fun w hwj ↦ hx₀ w (Relation.TransGen.tail' hwj hji))
    (fun w hwj ↦ hu w (Relation.TransGen.tail' hwj hji))
    (fun a b hab hbj ↦ hf a b hab (hbj.tail hji)) τ

/-- `edgeIntegralPart` at `i` is independent of the initial condition `x₀ i`. -/
@[simp]
theorem edgeIntegralPart_update_init_self [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (r : ℝ) (u : ℝ → V → ℝ)
    (i : V) (t : ℝ) :
    edgeIntegralPart D hD f (Function.update x₀ i r) u i t =
      edgeIntegralPart D hD f x₀ u i t := by
  refine edgeIntegralPart_eq_of_strictAncestors hD (fun w hw ↦ ?_) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) t
  exact Function.update_of_ne (hD.ne_of_transGen hw) r x₀

/-- `edgeIntegralPart` at `i` is independent of the input `u · i` at `i` itself. -/
@[simp]
theorem edgeIntegralPart_update_input_self [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u_c : V → ℝ) (r : ℝ)
    (i : V) (t : ℝ) :
    edgeIntegralPart D hD f x₀ (fun _ ↦ Function.update u_c i r) i t =
      edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) i t := by
  refine edgeIntegralPart_eq_of_strictAncestors hD (fun _ _ ↦ rfl) (fun w hw _ ↦ ?_)
    (fun _ _ _ _ _ ↦ rfl) t
  exact Function.update_of_ne (hD.ne_of_transGen hw) r u_c

/-- Under `HasUniquePath D ℓ i`, for any other in-neighbor `j ∈ inNeighborFinset D i` with `j ≠ ℓ`,
`networkTrajectory` at `j` is independent of `x₀ ℓ`. -/
theorem networkTrajectory_update_init_ne_of_hasUniquePath [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {ℓ i j : V} (huniq : HasUniquePath D ℓ i)
    (hji : j ∈ inNeighborFinset D i) (hjℓ : j ≠ ℓ) (f : V → V → ℝ → ℝ) (x₀ : V → ℝ)
    (r : ℝ) (u : ℝ → V → ℝ) (t : ℝ) :
    networkTrajectory D hD f (Function.update x₀ ℓ r) u j t =
      networkTrajectory D hD f x₀ u j t := by
  refine networkTrajectory_eqOn_of_ancestors hD (fun w hwj ↦ ?_) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) t
  have hne : w ≠ ℓ :=
    (huniq.not_reflTransGen_of_adj_inNeighbor (mem_inNeighborFinset_iff.mp hji) hjℓ hwj).1
  exact Function.update_of_ne hne r x₀

/-- Under `HasUniquePath D ℓ i`, for any other in-neighbor `j ∈ inNeighborFinset D i` with `j ≠ ℓ`,
`networkTrajectory` at `j` is independent of the constant input `u_c ℓ`. -/
theorem networkTrajectory_update_input_ne_of_hasUniquePath [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {ℓ i j : V} (huniq : HasUniquePath D ℓ i)
    (hji : j ∈ inNeighborFinset D i) (hjℓ : j ≠ ℓ) (f : V → V → ℝ → ℝ) (x₀ u_c : V → ℝ)
    (r t : ℝ) :
    networkTrajectory D hD f x₀ (fun _ ↦ Function.update u_c ℓ r) j t =
      networkTrajectory D hD f x₀ (fun _ ↦ u_c) j t := by
  refine networkTrajectory_eqOn_of_ancestors hD (fun _ _ ↦ rfl) (fun w hwj _ ↦ ?_)
    (fun _ _ _ _ _ ↦ rfl) t
  have hne : w ≠ ℓ :=
    (huniq.not_reflTransGen_of_adj_inNeighbor (mem_inNeighborFinset_iff.mp hji) hjℓ hwj).1
  exact Function.update_of_ne hne r u_c

/-- If all edge functions vanish at `0` and all ancestors of `i` have zero initial state and zero
input, then `networkTrajectory` at `i` is identically `0`. -/
theorem networkTrajectory_eq_zero_of_ancestors [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf0 : ∀ a b, D.Adj a b → f b a 0 = 0) {x₀ : V → ℝ}
    {u : ℝ → V → ℝ} {i : V} (hx₀ : ∀ w, Relation.ReflTransGen D.Adj w i → x₀ w = 0)
    (hu : ∀ w, Relation.ReflTransGen D.Adj w i → ∀ τ, u τ w = 0) (t : ℝ) :
    networkTrajectory D hD f x₀ u i t = 0 := by
  have hgen : ∀ w, Relation.ReflTransGen D.Adj w i →
      ∀ τ : ℝ, networkTrajectory D hD f x₀ u w τ = 0 := by
    intro w
    induction w using (wellFounded_transGen_adj hD).induction with
    | h w ih =>
      intro hwi τ
      rw [networkTrajectory_eq, hx₀ w hwi, zero_add]
      have hzero : ∀ s : ℝ,
          (∑ j ∈ inNeighborFinset D w, f w j (networkTrajectory D hD f x₀ u j s)) + u s w = 0 := by
        intro s
        rw [hu w hwi s, add_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjw : D.Adj j w := mem_inNeighborFinset_iff.mp hj
        rw [ih j (.single hjw) (.head hjw hwi) s, hf0 j w hjw]
      simp_rw [hzero, intervalIntegral.integral_zero]
  exact hgen i .refl t

/-- If all edge functions vanish at `0` and all strict ancestors of `ℓ` have zero initial state
and zero constant input, then `edgeIntegralPart` at `ℓ` vanishes identically. -/
theorem edgeIntegralPart_eq_zero_of_strictAncestors_zero [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ} (hf0 : ∀ a b, D.Adj a b → f b a 0 = 0)
    {x₀ u_c : V → ℝ} {ℓ : V} (hx₀ : ∀ w, Relation.TransGen D.Adj w ℓ → x₀ w = 0)
    (hu : ∀ w, Relation.TransGen D.Adj w ℓ → u_c w = 0) (t : ℝ) :
    edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ t = 0 := by
  rw [edgeIntegralPart_def]
  have hzero : ∀ τ : ℝ,
      ∑ j ∈ inNeighborFinset D ℓ,
        f ℓ j (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j τ) = 0 := by
    intro τ
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjℓ : D.Adj j ℓ := mem_inNeighborFinset_iff.mp hj
    have htraj : networkTrajectory D hD f x₀ (fun _ ↦ u_c) j τ = 0 :=
      networkTrajectory_eq_zero_of_ancestors hD hf0
        (fun w hwj ↦ hx₀ w (Relation.TransGen.tail' hwj hjℓ))
        (fun w hwj _ ↦ hu w (Relation.TransGen.tail' hwj hjℓ)) τ
    rw [htraj, hf0 j ℓ hjℓ]
  simp_rw [hzero, intervalIntegral.integral_zero]

/-- If all edge functions vanish at `0` and all strict ancestors of `ℓ` have zero initial state
and zero constant input, then `networkTrajectory` at `ℓ` reduces to `u_c ℓ * t + x₀ ℓ`. -/
theorem networkTrajectory_eq_constInput_of_strictAncestors_zero [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ} (hf0 : ∀ a b, D.Adj a b → f b a 0 = 0)
    {x₀ u_c : V → ℝ} {ℓ : V} (hx₀ : ∀ w, Relation.TransGen D.Adj w ℓ → x₀ w = 0)
    (hu : ∀ w, Relation.TransGen D.Adj w ℓ → u_c w = 0) (t : ℝ) :
    networkTrajectory D hD f x₀ (fun _ ↦ u_c) ℓ t = u_c ℓ * t + x₀ ℓ := by
  rw [networkTrajectory_eq]
  have hsum : ∀ τ : ℝ,
      (∑ j ∈ inNeighborFinset D ℓ,
        f ℓ j (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j τ)) + u_c ℓ = u_c ℓ := by
    intro τ
    have h0 : ∑ j ∈ inNeighborFinset D ℓ,
        f ℓ j (networkTrajectory D hD f x₀ (fun _ ↦ u_c) j τ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjℓ : D.Adj j ℓ := mem_inNeighborFinset_iff.mp hj
      have htraj : networkTrajectory D hD f x₀ (fun _ ↦ u_c) j τ = 0 :=
        networkTrajectory_eq_zero_of_ancestors hD hf0
          (fun w hwj ↦ hx₀ w (Relation.TransGen.tail' hwj hjℓ))
          (fun w hwj _ ↦ hu w (Relation.TransGen.tail' hwj hjℓ)) τ
      rw [htraj, hf0 j ℓ hjℓ]
    rw [h0, zero_add]
  simp_rw [hsum, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private theorem sum_inNeighbor_removeVertex [Fintype V] [DecidableEq V] (D : Digraph V) (j : V)
    {v : {w : V // w ≠ j}} (hv : ¬ Relation.ReflTransGen D.Adj j v.1) (φ : V → ℝ) :
    ∑ a ∈ inNeighborFinset (removeVertex D j) v, φ a.1 =
      ∑ a ∈ inNeighborFinset D v.1, φ a := by
  have hmap : (inNeighborFinset (removeVertex D j) v).map ⟨Subtype.val, Subtype.val_injective⟩ =
      inNeighborFinset D v.1 := by
    ext b
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_inNeighborFinset_iff,
      removeVertex_adj]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hbv
      have hbj : b ≠ j := by
        intro h
        subst h
        exact hv (.single hbv)
      exact ⟨⟨b, hbj⟩, hbv, rfl⟩
  rw [← hmap, Finset.sum_map]
  rfl

private theorem networkTrajectory_removeVertex_eq_of_not_reflTransGen [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ)
    (j : V) (v : {w : V // w ≠ j}) (hv : ¬ Relation.ReflTransGen D.Adj j v.1) (t : ℝ) :
    networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
        (fun a b ↦ f a.1 b.1) (fun a ↦ x₀ a.1) (fun τ a ↦ u τ a.1) v t =
      networkTrajectory D hD f x₀ u v.1 t := by
  induction v using (wellFounded_transGen_adj (isAcyclic_removeVertex hD j)).induction
    generalizing t with
  | h v ih =>
    rw [networkTrajectory_eq, networkTrajectory_eq]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    congr 1
    have hsum :
        ∑ a ∈ inNeighborFinset (removeVertex D j) v,
          f v.1 a.1 (networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
            (fun a b ↦ f a.1 b.1) (fun a ↦ x₀ a.1) (fun τ a ↦ u τ a.1) a τ) =
          ∑ a ∈ inNeighborFinset (removeVertex D j) v,
            f v.1 a.1 (networkTrajectory D hD f x₀ u a.1 τ) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hav : (removeVertex D j).Adj a v := mem_inNeighborFinset_iff.mp ha
      have ha_not : ¬ Relation.ReflTransGen D.Adj j a.1 :=
        fun hja ↦ hv (hja.tail ((removeVertex_adj D j a v).mp hav))
      rw [ih a (.single hav) ha_not τ]
    rw [hsum]
    exact sum_inNeighbor_removeVertex D j hv (fun a ↦ f v.1 a (networkTrajectory D hD f x₀ u a τ))

/-- Under `HasUniquePath D j i`, for any other in-neighbor `ℓ ∈ inNeighborFinset D i` with
`ℓ ≠ j`, the trajectory at `ℓ` in `removeVertex D j` agrees with the trajectory at `ℓ` in `D`. -/
theorem networkTrajectory_removeVertex_eq [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {j i ℓ : V} (huniq : HasUniquePath D j i) (hℓi : ℓ ∈ inNeighborFinset D i)
    (hℓj : ℓ ≠ j) (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) (t : ℝ) :
    networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
        (fun a b ↦ f a.1 b.1) (fun a ↦ x₀ a.1) (fun τ a ↦ u τ a.1) ⟨ℓ, hℓj⟩ t =
      networkTrajectory D hD f x₀ u ℓ t := by
  have hnot : ¬ Relation.ReflTransGen D.Adj j ℓ :=
    (huniq.not_reflTransGen_of_adj_inNeighbor (mem_inNeighborFinset_iff.mp hℓi) hℓj .refl).2
  exact networkTrajectory_removeVertex_eq_of_not_reflTransGen hD f x₀ u j ⟨ℓ, hℓj⟩ hnot t

/-- Under `HasUniquePath D j i`, for any other in-neighbor `ℓ ∈ inNeighborFinset D i` with
`ℓ ≠ j`, `edgeIntegralPart` at `ℓ` in `removeVertex D j` agrees with `edgeIntegralPart` at `ℓ`
in `D`. -/
theorem edgeIntegralPart_removeVertex_eq [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {j i ℓ : V} (huniq : HasUniquePath D j i) (hℓi : ℓ ∈ inNeighborFinset D i)
    (hℓj : ℓ ≠ j) (f : V → V → ℝ → ℝ) (x₀ : V → ℝ) (u : ℝ → V → ℝ) (t : ℝ) :
    edgeIntegralPart (removeVertex D j) (isAcyclic_removeVertex hD j)
        (fun a b ↦ f a.1 b.1) (fun a ↦ x₀ a.1) (fun τ a ↦ u τ a.1) ⟨ℓ, hℓj⟩ t =
      edgeIntegralPart D hD f x₀ u ℓ t := by
  have hnot : ¬ Relation.ReflTransGen D.Adj j ℓ :=
    (huniq.not_reflTransGen_of_adj_inNeighbor (mem_inNeighborFinset_iff.mp hℓi) hℓj .refl).2
  rw [edgeIntegralPart_def, edgeIntegralPart_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hsum :
      ∑ a ∈ inNeighborFinset (removeVertex D j) ⟨ℓ, hℓj⟩,
        f ℓ a.1 (networkTrajectory (removeVertex D j) (isAcyclic_removeVertex hD j)
          (fun a b ↦ f a.1 b.1) (fun a ↦ x₀ a.1) (fun τ a ↦ u τ a.1) a τ) =
        ∑ a ∈ inNeighborFinset (removeVertex D j) ⟨ℓ, hℓj⟩,
          f ℓ a.1 (networkTrajectory D hD f x₀ u a.1 τ) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haℓ : D.Adj a.1 ℓ := (removeVertex_adj D j a ⟨ℓ, hℓj⟩).mp (mem_inNeighborFinset_iff.mp ha)
    have ha_not : ¬ Relation.ReflTransGen D.Adj j a.1 := fun hja ↦ hnot (hja.tail haℓ)
    rw [networkTrajectory_removeVertex_eq_of_not_reflTransGen hD f x₀ u j a ha_not τ]
  rw [hsum]
  exact sum_inNeighbor_removeVertex D j hnot (fun a ↦ f ℓ a (networkTrajectory D hD f x₀ u a τ))

end AncestorLocalization

section LeibnizDifferentiation
variable {V : Type*}

private theorem fderiv_apply_one_zero_eq_deriv {G : ℝ × ℝ → ℝ} {x₀ τ : ℝ}
    (hG : DifferentiableAt ℝ G (x₀, τ)) :
    fderiv ℝ G (x₀, τ) (1, 0) = deriv (fun r ↦ G (r, τ)) x₀ := by
  have hprod : HasDerivAt (fun r ↦ (r, τ)) (1, 0) x₀ :=
    HasDerivAt.prodMk (hasDerivAt_id x₀) (hasDerivAt_const x₀ τ)
  exact (hG.hasFDerivAt.comp_hasDerivAt x₀ hprod).deriv.symm

private theorem hasDerivAt_edgeIntegralPart_update_aux [Fintype V] {D : Digraph V}
    (f : V → V → ℝ → ℝ) {ℓ i : V} (hℓi : ℓ ∈ inNeighborFinset D i)
    (F_int : ℝ → ℝ) (F_traj : ℝ → V → ℝ → ℝ) (G : ℝ × ℝ → ℝ) (g_deriv : ℝ → ℝ)
    (r₀ t : ℝ)
    (hsum_eq : ∀ r : ℝ, F_int r =
      ∑ j ∈ inNeighborFinset D i, ∫ τ in (0 : ℝ)..t, f i j (F_traj r j τ))
    (hconst_ne : ∀ j ∈ inNeighborFinset D i, j ≠ ℓ → ∀ r τ, F_traj r j τ = F_traj r₀ j τ)
    (hG_eq : ∀ r τ, f i ℓ (F_traj r ℓ τ) = G (r, τ))
    (hG_cd : ContDiff ℝ 1 G)
    (hG_deriv : ∀ τ, fderiv ℝ G (r₀, τ) (1, 0) = g_deriv τ) :
    HasDerivAt F_int (∫ τ in (0 : ℝ)..t, g_deriv τ) r₀ := by
  classical
  have hG_leibniz : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..t, G (r, τ))
      (∫ τ in (0 : ℝ)..t, fderiv ℝ G (r₀, τ) (1, 0)) r₀ :=
    (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (G := G) isOpen_univ
      hG_cd.contDiffOn (x₀ := r₀) (a := 0) (b := t) (Set.subset_univ _)).2
  have hterm : ∀ j ∈ inNeighborFinset D i, HasDerivAt
      (fun r ↦ ∫ τ in (0 : ℝ)..t, f i j (F_traj r j τ))
      (if j = ℓ then ∫ τ in (0 : ℝ)..t, g_deriv τ else 0) r₀ := by
    intro j hj
    by_cases hjℓ : j = ℓ
    · subst hjℓ
      simp only [↓reduceIte]
      simp_rw [hG_eq]
      exact hG_leibniz.congr_deriv (intervalIntegral.integral_congr fun τ _ ↦ hG_deriv τ)
    · simp only [hjℓ, ↓reduceIte]
      have hconst : (fun r ↦ ∫ τ in (0 : ℝ)..t, f i j (F_traj r j τ)) =
          fun _ ↦ ∫ τ in (0 : ℝ)..t, f i j (F_traj r₀ j τ) := by
        ext r
        exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hconst_ne j hj hjℓ r τ]
      rw [hconst]
      exact hasDerivAt_const _ _
  have hsum := HasDerivAt.fun_sum hterm
  rw [show F_int = fun r ↦ ∑ j ∈ inNeighborFinset D i,
      ∫ τ in (0 : ℝ)..t, f i j (F_traj r j τ) from funext hsum_eq]
  simpa [Finset.sum_ite_eq', hℓi] using hsum

/-- **Parametric derivative of `edgeIntegralPart` with respect to constant input at `ℓ`**:
under `HasUniquePath D ℓ i` and `C^∞` edge functions, differentiating
`r ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ Function.update u_c ℓ r) i t` at `u_c ℓ` yields
`∫ τ in (0 : ℝ)..t, deriv (f i ℓ) (networkTrajectory D hD f x₀ (fun _ ↦ u_c) ℓ τ) * τ`. -/
theorem hasDerivAt_edgeIntegralPart_constInput_update_input [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ ⊤ (f a b)) {ℓ i : V} (huniq : HasUniquePath D ℓ i)
    (x₀ u_c : V → ℝ) (t : ℝ) :
    HasDerivAt
      (fun r ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ Function.update u_c ℓ r) i t)
      (∫ τ in (0 : ℝ)..t,
        deriv (f i ℓ) (networkTrajectory D hD f x₀ (fun _ ↦ u_c) ℓ τ) * τ)
      (u_c ℓ) := by
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) := fun a b hab ↦ (hf a b hab).continuous
  have hℓi_adj : D.Adj ℓ i := (hasUniquePath_iff.mp huniq).1
  have hℓi : ℓ ∈ inNeighborFinset D i := mem_inNeighborFinset_iff.mpr hℓi_adj
  let G : ℝ × ℝ → ℝ := fun p ↦
    f i ℓ (edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ p.2 + p.1 * p.2 + x₀ ℓ)
  have hed : ContDiff ℝ (1 : ℕ∞)
      (fun p : ℝ × ℝ ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ p.2) :=
    (contDiff_edgeIntegralPart_constInput hD
      (fun a b hab ↦ (hf a b hab).of_le le_top) ℓ).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))
  have hG_cd : ContDiff ℝ 1 G :=
    ((hf i ℓ hℓi_adj).of_le le_top).comp
      ((hed.add (contDiff_fst.mul contDiff_snd)).add contDiff_const)
  refine hasDerivAt_edgeIntegralPart_update_aux f hℓi
    (fun r ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ Function.update u_c ℓ r) i t)
    (fun r j τ ↦ networkTrajectory D hD f x₀ (fun _ ↦ Function.update u_c ℓ r) j τ)
    G (fun τ ↦ deriv (f i ℓ) (networkTrajectory D hD f x₀ (fun _ ↦ u_c) ℓ τ) * τ)
    (u_c ℓ) t ?_ ?_ ?_ hG_cd ?_
  · intro r
    rw [edgeIntegralPart_def, intervalIntegral.integral_finsetSum]
    intro j hj
    exact ((hfc i j (mem_inNeighborFinset_iff.mp hj)).comp
      (continuous_networkTrajectory hD hfc x₀ continuous_const j)).intervalIntegrable 0 t
  · intro j hj hjℓ r τ
    rw [networkTrajectory_update_input_ne_of_hasUniquePath hD huniq hj hjℓ, Function.update_eq_self]
  · intro r τ
    rw [networkTrajectory_constInput_eq hD hfc, edgeIntegralPart_update_input_self,
      Function.update_self]
  · intro τ
    rw [fderiv_apply_one_zero_eq_deriv ((hG_cd.differentiable one_ne_zero) _)]
    have hinner : HasDerivAt
        (fun r ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ τ + r * τ + x₀ ℓ) τ (u_c ℓ) := by
      have h1 := ((hasDerivAt_id (u_c ℓ)).mul_const τ).const_add
        (edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ τ)
      simpa using h1.add_const (x₀ ℓ)
    have houter : HasDerivAt (f i ℓ)
        (deriv (f i ℓ) (edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ τ + u_c ℓ * τ + x₀ ℓ))
        (edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ τ + u_c ℓ * τ + x₀ ℓ) :=
      ((hf i ℓ hℓi_adj).differentiable (by simp) _).hasDerivAt
    have hcomp := houter.comp (u_c ℓ) hinner
    rw [← networkTrajectory_constInput_eq hD hfc x₀ u_c ℓ τ] at hcomp
    exact hcomp.deriv

/-- **Parametric derivative of `edgeIntegralPart` with respect to initial condition at `ℓ`**:
under `HasUniquePath D ℓ i` and `C^∞` edge functions, differentiating
`r ↦ edgeIntegralPart D hD f (Function.update x₀ ℓ r) (fun _ ↦ u_c) i t` at `x₀ ℓ` yields
`∫ τ in (0 : ℝ)..t, deriv (f i ℓ) (networkTrajectory D hD f x₀ (fun _ ↦ u_c) ℓ τ)`. -/
theorem hasDerivAt_edgeIntegralPart_constInput_update_init [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ ⊤ (f a b)) {ℓ i : V} (huniq : HasUniquePath D ℓ i)
    (x₀ u_c : V → ℝ) (t : ℝ) :
    HasDerivAt
      (fun r ↦ edgeIntegralPart D hD f (Function.update x₀ ℓ r) (fun _ ↦ u_c) i t)
      (∫ τ in (0 : ℝ)..t, deriv (f i ℓ) (networkTrajectory D hD f x₀ (fun _ ↦ u_c) ℓ τ))
      (x₀ ℓ) := by
  have hfc : ∀ a b, D.Adj b a → Continuous (f a b) := fun a b hab ↦ (hf a b hab).continuous
  have hℓi_adj : D.Adj ℓ i := (hasUniquePath_iff.mp huniq).1
  have hℓi : ℓ ∈ inNeighborFinset D i := mem_inNeighborFinset_iff.mpr hℓi_adj
  let G : ℝ × ℝ → ℝ := fun p ↦
    f i ℓ (edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ p.2 + u_c ℓ * p.2 + p.1)
  have hed : ContDiff ℝ (1 : ℕ∞)
      (fun p : ℝ × ℝ ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ p.2) :=
    (contDiff_edgeIntegralPart_constInput hD
      (fun a b hab ↦ (hf a b hab).of_le le_top) ℓ).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))
  have hG_cd : ContDiff ℝ 1 G :=
    ((hf i ℓ hℓi_adj).of_le le_top).comp
      ((hed.add (contDiff_const.mul contDiff_snd)).add contDiff_fst)
  refine hasDerivAt_edgeIntegralPart_update_aux f hℓi
    (fun r ↦ edgeIntegralPart D hD f (Function.update x₀ ℓ r) (fun _ ↦ u_c) i t)
    (fun r j τ ↦ networkTrajectory D hD f (Function.update x₀ ℓ r) (fun _ ↦ u_c) j τ)
    G (fun τ ↦ deriv (f i ℓ) (networkTrajectory D hD f x₀ (fun _ ↦ u_c) ℓ τ))
    (x₀ ℓ) t ?_ ?_ ?_ hG_cd ?_
  · intro r
    rw [edgeIntegralPart_def, intervalIntegral.integral_finsetSum]
    intro j hj
    exact ((hfc i j (mem_inNeighborFinset_iff.mp hj)).comp
      (continuous_networkTrajectory hD hfc _ continuous_const j)).intervalIntegrable 0 t
  · intro j hj hjℓ r τ
    rw [networkTrajectory_update_init_ne_of_hasUniquePath hD huniq hj hjℓ, Function.update_eq_self]
  · intro r τ
    rw [networkTrajectory_constInput_eq hD hfc, edgeIntegralPart_update_init_self,
      Function.update_self]
  · intro τ
    rw [fderiv_apply_one_zero_eq_deriv ((hG_cd.differentiable one_ne_zero) _)]
    have hinner : HasDerivAt
        (fun r ↦ edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ τ + u_c ℓ * τ + r) 1 (x₀ ℓ) :=
      (hasDerivAt_id (x₀ ℓ)).const_add (edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ τ + u_c ℓ * τ)
    have houter : HasDerivAt (f i ℓ)
        (deriv (f i ℓ) (edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ τ + u_c ℓ * τ + x₀ ℓ))
        (edgeIntegralPart D hD f x₀ (fun _ ↦ u_c) ℓ τ + u_c ℓ * τ + x₀ ℓ) :=
      ((hf i ℓ hℓi_adj).differentiable (by simp) _).hasDerivAt
    have hcomp := houter.comp (x₀ ℓ) hinner
    rw [← networkTrajectory_constInput_eq hD hfc x₀ u_c ℓ τ, mul_one] at hcomp
    exact hcomp.deriv

/-- Specialization of `hasDerivAt_edgeIntegralPart_constInput_update_init` to zero excitation
`u = 0`. -/
theorem hasDerivAt_edgeIntegralPart_zeroInput_update_init [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : ∀ a b, D.Adj b a → ContDiff ℝ ⊤ (f a b)) {ℓ i : V} (huniq : HasUniquePath D ℓ i)
    (x₀ : V → ℝ) (t : ℝ) :
    HasDerivAt
      (fun r ↦ edgeIntegralPart D hD f (Function.update x₀ ℓ r) 0 i t)
      (∫ τ in (0 : ℝ)..t, deriv (f i ℓ) (networkTrajectory D hD f x₀ 0 ℓ τ))
      (x₀ ℓ) :=
  hasDerivAt_edgeIntegralPart_constInput_update_init hD hf huniq x₀ 0 t

end LeibnizDifferentiation

section MeasurementAndIdentifiability
variable {V : Type*}

/-- A `p × V` real matrix `C` is a node-measurement matrix if each row has a single `1` and `0`
in every other column. -/
def IsMeasurementMatrix {p : ℕ} (C : Matrix (Fin p) V ℝ) : Prop :=
  ∀ k : Fin p, ∃ v : V, C k v = 1 ∧ ∀ w : V, w ≠ v → C k w = 0

/-- Definitional unfolding of `IsMeasurementMatrix`. -/
lemma isMeasurementMatrix_def {p : ℕ} (C : Matrix (Fin p) V ℝ) :
    IsMeasurementMatrix C =
      (∀ k : Fin p, ∃ v : V, C k v = 1 ∧ ∀ w : V, w ≠ v → C k w = 0) := rfl

/-- Characterization of `IsMeasurementMatrix`. -/
@[simp, grind =]
theorem isMeasurementMatrix_iff {p : ℕ} {C : Matrix (Fin p) V ℝ} :
    IsMeasurementMatrix C ↔ ∀ k : Fin p, ∃ v : V, C k v = 1 ∧ ∀ w : V, w ≠ v → C k w = 0 := .rfl

/-- Each row of a measurement matrix `C` selects a unique measured vertex. -/
theorem IsMeasurementMatrix.existsUnique {p : ℕ} {C : Matrix (Fin p) V ℝ}
    (hC : IsMeasurementMatrix C) (k : Fin p) :
    ∃! v : V, C k v = 1 ∧ ∀ w : V, w ≠ v → C k w = 0 := by
  obtain ⟨v, hv1, hv0⟩ := hC k
  refine ⟨v, ⟨hv1, hv0⟩, fun w ⟨hw1, _⟩ ↦ ?_⟩
  by_contra hne
  have h0 := hv0 w hne
  linarith

/-- The set of measured nodes determined by the nonzero entries of `C`. -/
def measuredNodesOfMatrix {p : ℕ} (C : Matrix (Fin p) V ℝ) : Set V :=
  {v : V | ∃ k : Fin p, C k v ≠ 0}

/-- Definitional unfolding of `measuredNodesOfMatrix`. -/
lemma measuredNodesOfMatrix_def {p : ℕ} (C : Matrix (Fin p) V ℝ) :
    measuredNodesOfMatrix C = {v : V | ∃ k : Fin p, C k v ≠ 0} := rfl

/-- Membership characterization for `measuredNodesOfMatrix`. -/
@[simp, grind =]
theorem mem_measuredNodesOfMatrix_iff {p : ℕ} {C : Matrix (Fin p) V ℝ} {v : V} :
    v ∈ measuredNodesOfMatrix C ↔ ∃ k : Fin p, C k v ≠ 0 := .rfl

/-- For a measurement matrix `C`, `v ∈ measuredNodesOfMatrix C` if and only if some row of `C`
has entry `1` in column `v`. -/
theorem mem_measuredNodesOfMatrix_iff_of_isMeasurementMatrix {p : ℕ} {C : Matrix (Fin p) V ℝ}
    (hC : IsMeasurementMatrix C) {v : V} :
    v ∈ measuredNodesOfMatrix C ↔ ∃ k : Fin p, C k v = 1 := by
  refine ⟨fun ⟨k, hne⟩ ↦ ⟨k, ?_⟩, fun ⟨k, h1⟩ ↦ ⟨k, by linarith⟩⟩
  obtain ⟨w, hw1, hw0⟩ := hC k
  by_cases hvw : v = w
  · exact hvw ▸ hw1
  · exact (hne (hw0 v hvw)).elim

/-- The linear measurement output $y(t) = C x(t)$ at time `t`. -/
def measuredOutput {p : ℕ} [Fintype V] (C : Matrix (Fin p) V ℝ)
    (x : V → ℝ → ℝ) (t : ℝ) : Fin p → ℝ :=
  C *ᵥ (fun i ↦ x i t)

/-- Definitional unfolding of `measuredOutput`. -/
lemma measuredOutput_def {p : ℕ} [Fintype V] (C : Matrix (Fin p) V ℝ)
    (x : V → ℝ → ℝ) (t : ℝ) :
    measuredOutput C x t = C *ᵥ (fun i ↦ x i t) := rfl

/-- Componentwise evaluation of `measuredOutput`. -/
@[simp]
theorem measuredOutput_apply {p : ℕ} [Fintype V] (C : Matrix (Fin p) V ℝ)
    (x : V → ℝ → ℝ) (t : ℝ) (k : Fin p) :
    measuredOutput C x t k = ∑ i : V, C k i * x i t := by
  simp [measuredOutput_def, Matrix.mulVec, dotProduct]

/-- For a measurement matrix `C`, two state trajectories `x` and `x'` produce identical output
`C *ᵥ x(t) = C *ᵥ x'(t)` if and only if they agree on `measuredNodesOfMatrix C`. -/
theorem measuredOutput_eq_iff {p : ℕ} [Fintype V] {C : Matrix (Fin p) V ℝ}
    (hC : IsMeasurementMatrix C) {x x' : V → ℝ → ℝ} {t : ℝ} :
    measuredOutput C x t = measuredOutput C x' t ↔
      ∀ i ∈ measuredNodesOfMatrix C, x i t = x' i t := by
  classical
  constructor
  · intro heq i ⟨k, hki⟩
    obtain ⟨v, hv1, hv0⟩ := hC k
    have hiv : i = v := by
      by_contra hne
      exact hki (hv0 i hne)
    subst hiv
    have hrow := congrFun heq k
    simp only [measuredOutput_apply] at hrow
    have hsum : ∀ y : V → ℝ → ℝ, ∑ w : V, C k w * y w t = y i t := fun y ↦ by
      rw [Finset.sum_eq_single i (fun w _ hwi ↦ by simp [hv0 w hwi])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim), hv1, one_mul]
    rwa [hsum x, hsum x'] at hrow
  · intro heq
    ext k
    obtain ⟨v, hv1, hv0⟩ := hC k
    have hvm : v ∈ measuredNodesOfMatrix C := ⟨k, by linarith⟩
    simp only [measuredOutput_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwv : w = v
    · rw [hwv, heq v hvm]
    · simp [hv0 w hwv]

/-- Timewise equivalence between measurement outputs and agreement on `measuredNodesOfMatrix C`. -/
theorem forall_measuredOutput_eq_iff {p : ℕ} [Fintype V] {C : Matrix (Fin p) V ℝ}
    (hC : IsMeasurementMatrix C) {x x' : V → ℝ → ℝ} :
    (∀ t : ℝ, measuredOutput C x t = measuredOutput C x' t) ↔
      ∀ i ∈ measuredNodesOfMatrix C, ∀ t : ℝ, x i t = x' i t := by
  simp_rw [measuredOutput_eq_iff hC]
  exact ⟨fun h i hi t ↦ h t i hi, fun h t i hi ↦ h i hi t⟩

/-- Elements of the partially ordered set of measured functions
$F(\mathcal{N}^m) = \{F_i \mid i \in \mathcal{N}^m\}$,
ordered by the vertex ordering `i ≤ j`. -/
@[ext]
structure MeasuredFunctions (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (f : V → V → ℝ → ℝ) (measured : Set V) where
  /-- The measured vertex `node ∈ measured`. -/
  node : V
  /-- Witness that `node` belongs to the measured set `measured`. -/
  mem : node ∈ measured

/-- Evaluation of a measured function element $F_i \in F(\mathcal{N}^m)$ on initial state `x₀`,
excitation `u`, and time `t`. -/
noncomputable def MeasuredFunctions.eval {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {f : V → V → ℝ → ℝ} {measured : Set V} (m : MeasuredFunctions D hD f measured)
    (x₀ : V → ℝ) (u : ℝ → V → ℝ) (t : ℝ) : ℝ :=
  networkTrajectory D hD f x₀ u m.node t

/-- Definitional unfolding of `MeasuredFunctions.eval`. -/
lemma MeasuredFunctions.eval_def {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {f : V → V → ℝ → ℝ} {measured : Set V} (m : MeasuredFunctions D hD f measured)
    (x₀ : V → ℝ) (u : ℝ → V → ℝ) (t : ℝ) :
    m.eval x₀ u t = networkTrajectory D hD f x₀ u m.node t := rfl

@[simp]
theorem MeasuredFunctions.eval_eq {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {f : V → V → ℝ → ℝ} {measured : Set V} (m : MeasuredFunctions D hD f measured)
    (x₀ : V → ℝ) (u : ℝ → V → ℝ) (t : ℝ) :
    m.eval x₀ u t = networkTrajectory D hD f x₀ u m.node t := rfl

instance instPartialOrderMeasuredFunctions [LinearOrder V] (D : Digraph V) [Fintype V]
    (hD : D.IsAcyclic) (f : V → V → ℝ → ℝ) (measured : Set V) :
    PartialOrder (MeasuredFunctions D hD f measured) where
  le a b := a.node ≤ b.node
  lt a b := a.node < b.node
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hab hba := MeasuredFunctions.ext (le_antisymm hab hba)

/-- Ordering on `MeasuredFunctions` coincides with the vertex ordering. -/
@[simp]
theorem measuredFunctions_le_iff [LinearOrder V] {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {f : V → V → ℝ → ℝ} {measured : Set V} (a b : MeasuredFunctions D hD f measured) :
    a ≤ b ↔ a.node ≤ b.node := .rfl

/-- An edge-function family `f` is valid for `(D, FClass)` if
for every directed arc `D.Adj j i`, `f i j` lies in `FClass` and is not identically zero. -/
def IsValidEdgeFamily (D : Digraph V) (FClass : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) : Prop :=
  ∀ i j : V, D.Adj j i → FClass (f i j) ∧ f i j ≠ 0

/-- Definitional unfolding of `IsValidEdgeFamily`. -/
lemma isValidEdgeFamily_def (D : Digraph V) (FClass : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) :
    IsValidEdgeFamily D FClass f =
      (∀ i j : V, D.Adj j i → FClass (f i j) ∧ f i j ≠ 0) := rfl

/-- Characterization of `IsValidEdgeFamily`. -/
@[simp, grind =]
theorem isValidEdgeFamily_iff {D : Digraph V} {FClass : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} :
    IsValidEdgeFamily D FClass f ↔ ∀ i j : V, D.Adj j i → FClass (f i j) ∧ f i j ≠ 0 := .rfl

/-- Every edge function of a valid edge family belongs to `FClass`. -/
theorem IsValidEdgeFamily.mem_class {D : Digraph V} {FClass : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D FClass f) {i j : V} (hji : D.Adj j i) :
    FClass (f i j) :=
  (hf i j hji).1

/-- Every edge function of a valid edge family is nonzero. -/
theorem IsValidEdgeFamily.ne_zero {D : Digraph V} {FClass : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D FClass f) {i j : V} (hji : D.Adj j i) :
    f i j ≠ 0 :=
  (hf i j hji).2

/-- Agreement of the measured trajectory operators $F(\mathcal{N}^m) = \tilde{F}(\mathcal{N}^m)$
across all initial conditions `x₀` and continuous excitations `u`. -/
def MeasuredTrajectoriesEq (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (measured : Set V) (f f' : V → V → ℝ → ℝ) : Prop :=
  ∀ (x₀ : V → ℝ) (u : ℝ → V → ℝ), Continuous u →
    ∀ i ∈ measured, ∀ t : ℝ,
      networkTrajectory D hD f x₀ u i t = networkTrajectory D hD f' x₀ u i t

/-- Definitional unfolding of `MeasuredTrajectoriesEq`. -/
lemma measuredTrajectoriesEq_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (measured : Set V) (f f' : V → V → ℝ → ℝ) :
    MeasuredTrajectoriesEq D hD measured f f' =
      (∀ (x₀ : V → ℝ) (u : ℝ → V → ℝ), Continuous u →
        ∀ i ∈ measured, ∀ t : ℝ,
          networkTrajectory D hD f x₀ u i t = networkTrajectory D hD f' x₀ u i t) := rfl

/-- Characterization of `MeasuredTrajectoriesEq`. -/
@[simp, grind =]
theorem measuredTrajectoriesEq_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} :
    MeasuredTrajectoriesEq D hD measured f f' ↔
      ∀ (x₀ : V → ℝ) (u : ℝ → V → ℝ), Continuous u →
        ∀ i ∈ measured, ∀ t : ℝ,
          networkTrajectory D hD f x₀ u i t = networkTrajectory D hD f' x₀ u i t := .rfl

/-- Agreement of the measured trajectory operators under zero initial conditions `x₀ = 0` and
constant inputs `fun _ ↦ u_c`. -/
def MeasuredZeroICConstInputEq (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (measured : Set V) (f f' : V → V → ℝ → ℝ) : Prop :=
  ∀ (u_c : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
    networkTrajectory D hD f 0 (fun _ ↦ u_c) i t =
      networkTrajectory D hD f' 0 (fun _ ↦ u_c) i t

/-- Definitional unfolding of `MeasuredZeroICConstInputEq`. -/
lemma measuredZeroICConstInputEq_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (measured : Set V) (f f' : V → V → ℝ → ℝ) :
    MeasuredZeroICConstInputEq D hD measured f f' =
      (∀ (u_c : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
        networkTrajectory D hD f 0 (fun _ ↦ u_c) i t =
          networkTrajectory D hD f' 0 (fun _ ↦ u_c) i t) := rfl

/-- Characterization of `MeasuredZeroICConstInputEq`. -/
@[simp, grind =]
theorem measuredZeroICConstInputEq_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} :
    MeasuredZeroICConstInputEq D hD measured f f' ↔
      ∀ (u_c : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
        networkTrajectory D hD f 0 (fun _ ↦ u_c) i t =
          networkTrajectory D hD f' 0 (fun _ ↦ u_c) i t := .rfl

/-- Agreement of the measured trajectory operators under arbitrary initial conditions `x₀` and zero
excitation `u = 0`. -/
def MeasuredMultiICZeroInputEq (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (measured : Set V) (f f' : V → V → ℝ → ℝ) : Prop :=
  ∀ (x₀ : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
    networkTrajectory D hD f x₀ 0 i t = networkTrajectory D hD f' x₀ 0 i t

/-- Definitional unfolding of `MeasuredMultiICZeroInputEq`. -/
lemma measuredMultiICZeroInputEq_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (measured : Set V) (f f' : V → V → ℝ → ℝ) :
    MeasuredMultiICZeroInputEq D hD measured f f' =
      (∀ (x₀ : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
        networkTrajectory D hD f x₀ 0 i t = networkTrajectory D hD f' x₀ 0 i t) := rfl

/-- Characterization of `MeasuredMultiICZeroInputEq`. -/
@[simp, grind =]
theorem measuredMultiICZeroInputEq_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} :
    MeasuredMultiICZeroInputEq D hD measured f f' ↔
      ∀ (x₀ : V → ℝ), ∀ i ∈ measured, ∀ t : ℝ,
        networkTrajectory D hD f x₀ 0 i t = networkTrajectory D hD f' x₀ 0 i t := .rfl

/-- Full measured trajectory agreement implies zero-IC constant-input agreement. -/
theorem MeasuredTrajectoriesEq.zeroICConstInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} (h : MeasuredTrajectoriesEq D hD measured f f') :
    MeasuredZeroICConstInputEq D hD measured f f' :=
  fun u_c i hi t ↦ h 0 (fun _ ↦ u_c) continuous_const i hi t

/-- Full measured trajectory agreement implies multi-IC zero-input agreement. -/
theorem MeasuredTrajectoriesEq.multiICZeroInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {measured : Set V} {f f' : V → V → ℝ → ℝ} (h : MeasuredTrajectoriesEq D hD measured f f') :
    MeasuredMultiICZeroInputEq D hD measured f f' :=
  fun x₀ i hi t ↦ h x₀ 0 continuous_const i hi t

/-- Single-edge identifiability: edge `(j, i)` is
identifiable in `FClass` from measuring `measured` if full measured trajectory agreement between
valid edge families forces `f i j = f' i j`. -/
def IsEdgeIdentifiable (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (i j : V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredTrajectoriesEq D hD measured f f' → f i j = f' i j

/-- Definitional unfolding of `IsEdgeIdentifiable`. -/
lemma isEdgeIdentifiable_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (i j : V) :
    IsEdgeIdentifiable D hD FClass measured i j =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredTrajectoriesEq D hD measured f f' → f i j = f' i j) := rfl

/-- Characterization of `IsEdgeIdentifiable`. -/
@[simp, grind =]
theorem isEdgeIdentifiable_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {i j : V} :
    IsEdgeIdentifiable D hD FClass measured i j ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredTrajectoriesEq D hD measured f f' → f i j = f' i j := .rfl

/-- Single-edge identifiability from zero initial conditions and constant excitations. -/
def IsEdgeIdentifiableZeroICConstInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (i j : V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredZeroICConstInputEq D hD measured f f' → f i j = f' i j

/-- Definitional unfolding of `IsEdgeIdentifiableZeroICConstInput`. -/
lemma isEdgeIdentifiableZeroICConstInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (i j : V) :
    IsEdgeIdentifiableZeroICConstInput D hD FClass measured i j =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredZeroICConstInputEq D hD measured f f' → f i j = f' i j) := rfl

/-- Characterization of `IsEdgeIdentifiableZeroICConstInput`. -/
@[simp, grind =]
theorem isEdgeIdentifiableZeroICConstInput_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {i j : V} :
    IsEdgeIdentifiableZeroICConstInput D hD FClass measured i j ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredZeroICConstInputEq D hD measured f f' → f i j = f' i j := .rfl

/-- Single-edge identifiability from multiple initial conditions and zero excitations. -/
def IsEdgeIdentifiableMultiICZeroInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (i j : V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredMultiICZeroInputEq D hD measured f f' → f i j = f' i j

/-- Definitional unfolding of `IsEdgeIdentifiableMultiICZeroInput`. -/
lemma isEdgeIdentifiableMultiICZeroInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) (i j : V) :
    IsEdgeIdentifiableMultiICZeroInput D hD FClass measured i j =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredMultiICZeroInputEq D hD measured f f' → f i j = f' i j) := rfl

/-- Characterization of `IsEdgeIdentifiableMultiICZeroInput`. -/
@[simp, grind =]
theorem isEdgeIdentifiableMultiICZeroInput_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {i j : V} :
    IsEdgeIdentifiableMultiICZeroInput D hD FClass measured i j ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredMultiICZeroInputEq D hD measured f f' → f i j = f' i j := .rfl

/-- Full network identifiability: every directed arc `(j, i)`
of `D` is uniquely determined in `FClass` by the measured trajectories on `measured`. -/
def IsNetworkIdentifiable (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredTrajectoriesEq D hD measured f f' → ∀ i j : V, D.Adj j i → f i j = f' i j

/-- Definitional unfolding of `IsNetworkIdentifiable`. -/
lemma isNetworkIdentifiable_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) :
    IsNetworkIdentifiable D hD FClass measured =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredTrajectoriesEq D hD measured f f' → ∀ i j : V, D.Adj j i → f i j = f' i j) := rfl

/-- Characterization of `IsNetworkIdentifiable`. -/
@[simp, grind =]
theorem isNetworkIdentifiable_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} :
    IsNetworkIdentifiable D hD FClass measured ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredTrajectoriesEq D hD measured f f' → ∀ i j : V, D.Adj j i → f i j = f' i j := .rfl

/-- Full network identifiability from zero initial conditions and constant excitations. -/
def IsNetworkIdentifiableZeroICConstInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredZeroICConstInputEq D hD measured f f' → ∀ i j : V, D.Adj j i → f i j = f' i j

/-- Definitional unfolding of `IsNetworkIdentifiableZeroICConstInput`. -/
lemma isNetworkIdentifiableZeroICConstInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) :
    IsNetworkIdentifiableZeroICConstInput D hD FClass measured =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredZeroICConstInputEq D hD measured f f' →
          ∀ i j : V, D.Adj j i → f i j = f' i j) := rfl

/-- Characterization of `IsNetworkIdentifiableZeroICConstInput`. -/
@[simp, grind =]
theorem isNetworkIdentifiableZeroICConstInput_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} :
    IsNetworkIdentifiableZeroICConstInput D hD FClass measured ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredZeroICConstInputEq D hD measured f f' →
          ∀ i j : V, D.Adj j i → f i j = f' i j := .rfl

/-- Full network identifiability from multiple initial conditions and zero excitations. -/
def IsNetworkIdentifiableMultiICZeroInput (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) : Prop :=
  ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
    MeasuredMultiICZeroInputEq D hD measured f f' → ∀ i j : V, D.Adj j i → f i j = f' i j

/-- Definitional unfolding of `IsNetworkIdentifiableMultiICZeroInput`. -/
lemma isNetworkIdentifiableMultiICZeroInput_def (D : Digraph V) [Fintype V] (hD : D.IsAcyclic)
    (FClass : (ℝ → ℝ) → Prop) (measured : Set V) :
    IsNetworkIdentifiableMultiICZeroInput D hD FClass measured =
      (∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredMultiICZeroInputEq D hD measured f f' →
          ∀ i j : V, D.Adj j i → f i j = f' i j) := rfl

/-- Characterization of `IsNetworkIdentifiableMultiICZeroInput`. -/
@[simp, grind =]
theorem isNetworkIdentifiableMultiICZeroInput_iff {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} :
    IsNetworkIdentifiableMultiICZeroInput D hD FClass measured ↔
      ∀ f f' : V → V → ℝ → ℝ, IsValidEdgeFamily D FClass f → IsValidEdgeFamily D FClass f' →
        MeasuredMultiICZeroInputEq D hD measured f f' →
          ∀ i j : V, D.Adj j i → f i j = f' i j := .rfl

/-- Zero-IC constant-input edge identifiability implies full edge identifiability. -/
theorem isEdgeIdentifiable_of_zeroICConstInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {i j : V}
    (h : IsEdgeIdentifiableZeroICConstInput D hD FClass measured i j) :
    IsEdgeIdentifiable D hD FClass measured i j :=
  fun f f' hf hf' hEq ↦ h f f' hf hf' hEq.zeroICConstInput

/-- Multi-IC zero-input edge identifiability implies full edge identifiability. -/
theorem isEdgeIdentifiable_of_multiICZeroInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V} {i j : V}
    (h : IsEdgeIdentifiableMultiICZeroInput D hD FClass measured i j) :
    IsEdgeIdentifiable D hD FClass measured i j :=
  fun f f' hf hf' hEq ↦ h f f' hf hf' hEq.multiICZeroInput

/-- Zero-IC constant-input network identifiability implies full network identifiability. -/
theorem isNetworkIdentifiable_of_zeroICConstInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V}
    (h : IsNetworkIdentifiableZeroICConstInput D hD FClass measured) :
    IsNetworkIdentifiable D hD FClass measured :=
  fun f f' hf hf' hEq ↦ h f f' hf hf' hEq.zeroICConstInput

/-- Multi-IC zero-input network identifiability implies full network identifiability. -/
theorem isNetworkIdentifiable_of_multiICZeroInput {D : Digraph V} [Fintype V] {hD : D.IsAcyclic}
    {FClass : (ℝ → ℝ) → Prop} {measured : Set V}
    (h : IsNetworkIdentifiableMultiICZeroInput D hD FClass measured) :
    IsNetworkIdentifiable D hD FClass measured :=
  fun f f' hf hf' hEq ↦ h f f' hf hf' hEq.multiICZeroInput

/-- A network is identifiable if and only if every directed arc `(j, i)` is edge-identifiable. -/
theorem isNetworkIdentifiable_iff_forall_isEdgeIdentifiable {D : Digraph V} [Fintype V]
    {hD : D.IsAcyclic} {FClass : (ℝ → ℝ) → Prop} {measured : Set V} :
    IsNetworkIdentifiable D hD FClass measured ↔
      ∀ i j : V, D.Adj j i → IsEdgeIdentifiable D hD FClass measured i j :=
  ⟨fun h i j hji f f' hf hf' hEq ↦ h f f' hf hf' hEq i j hji,
    fun h f f' hf hf' hEq i j hji ↦ h i j hji f f' hf hf' hEq⟩

/-- **General necessity of measuring all sinks**: in a nontrivial weakly connected acyclic network,
if a sink `s` is not measured, `f` is a valid edge family in `FClass`, and `FClass` is closed under
scaling by `2`, then doubling `f s j` for an in-neighbor `j` of `s` preserves all measured
trajectories for every `(x₀, u, i ∈ measured, t)` while changing edge `(j, s)`, so the network is
not identifiable. -/
theorem not_isNetworkIdentifiable_of_unmeasured_sink [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsAcyclic) (hconn : D.toSimpleGraphInclusive.Connected)
    {FClass : (ℝ → ℝ) → Prop} (hscale : ∀ g, FClass g → FClass (fun x ↦ 2 * g x))
    {measured : Set V} {s : V} (hs : D.IsSink s) (hsm : s ∉ measured)
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D FClass f) :
    ¬ IsNetworkIdentifiable D hD FClass measured := by
  classical
  obtain ⟨j, hjs⟩ := exists_inNeighbor_of_isSink_of_connected hconn hs
  let f' : V → V → ℝ → ℝ := fun a b x ↦ if a = s ∧ b = j then 2 * f s j x else f a b x
  have hf'_valid : IsValidEdgeFamily D FClass f' := by
    intro a b hba
    by_cases hab : a = s ∧ b = j
    · obtain ⟨ha, hb⟩ := hab
      have hf'_eq : f' a b = fun x ↦ 2 * f s j x := funext fun x ↦ by simp [f', ha, hb]
      rw [hf'_eq]
      refine ⟨hscale _ (hf.mem_class hjs), fun h0 ↦ hf.ne_zero hjs (funext fun x ↦ ?_)⟩
      have hx := congrFun h0 x
      linarith [show (0 : ℝ → ℝ) x = 0 from rfl]
    · have hf'_eq : f' a b = f a b := funext fun x ↦ by simp [f', hab]
      rw [hf'_eq]
      exact hf a b hba
  have hmeas_eq : MeasuredTrajectoriesEq D hD measured f f' := by
    intro x₀ u _ i hi t
    refine networkTrajectory_eqOn_of_ancestors hD (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun a b _ hbi z ↦ ?_) t
    have hbs : b ≠ s := by
      rintro rfl
      exact hsm ((Digraph.IsSink.eq_of_reflTransGen hs hbi) ▸ hi)
    simp [f', hbs]
  intro hid
  have heq := hid f f' hf hf'_valid hmeas_eq s j hjs
  refine hf.ne_zero hjs (funext fun x ↦ ?_)
  have hx := congrFun heq x
  simp only [f', and_self, ↓reduceIte] at hx
  linarith [show (0 : ℝ → ℝ) x = 0 from rfl]

/-- Unmeasured-sink non-identifiability under zero initial conditions and constant excitations. -/
theorem not_isNetworkIdentifiableZeroICConstInput_of_unmeasured_sink [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsAcyclic) (hconn : D.toSimpleGraphInclusive.Connected)
    {FClass : (ℝ → ℝ) → Prop} (hscale : ∀ g, FClass g → FClass (fun x ↦ 2 * g x))
    {measured : Set V} {s : V} (hs : D.IsSink s) (hsm : s ∉ measured)
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D FClass f) :
    ¬ IsNetworkIdentifiableZeroICConstInput D hD FClass measured :=
  mt isNetworkIdentifiable_of_zeroICConstInput
    (not_isNetworkIdentifiable_of_unmeasured_sink hD hconn hscale hs hsm hf)

/-- Unmeasured-sink non-identifiability under multiple initial conditions and zero excitations. -/
theorem not_isNetworkIdentifiableMultiICZeroInput_of_unmeasured_sink [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsAcyclic) (hconn : D.toSimpleGraphInclusive.Connected)
    {FClass : (ℝ → ℝ) → Prop} (hscale : ∀ g, FClass g → FClass (fun x ↦ 2 * g x))
    {measured : Set V} {s : V} (hs : D.IsSink s) (hsm : s ∉ measured)
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D FClass f) :
    ¬ IsNetworkIdentifiableMultiICZeroInput D hD FClass measured :=
  mt isNetworkIdentifiable_of_multiICZeroInput
    (not_isNetworkIdentifiable_of_unmeasured_sink hD hconn hscale hs hsm hf)

end MeasurementAndIdentifiability

end Papers.arxiv_2603_03943

module

public import PaperLib.Optimization.AugmentedLagrangian.BarrierSchurKKT
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Optimization.Control.StateRollout

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Box-Constrained Optimal Control and Componentwise Logarithmic Barriers

Formalization of Section 2 and the logarithmic-barrier calculus of Section 3 of
Abhijeet, Tarun Hejmadi, and Suman Chakravorty, *An Efficient iLQR Algorithm for Optimal Control
with Bounded States and Inputs: Application to Spacecraft Maneuvers* (`arXiv:2609.32075`):

1. **Box constraint sets and continuous/discrete OCPs**: Componentwise box sets
   $\mathcal{X} = \{\mathbf{x} \mid \underline{\mathbf{x}} \le \mathbf{x} \le
   \overline{\mathbf{x}}\}$ and
   $\mathcal{U} = \{\mathbf{u} \mid \underline{\mathbf{u}} \le \mathbf{u} \le
   \overline{\mathbf{u}}\}$, their strict interiors, convexity/compactness, continuous-time
   Bolza optimal control via `Dynamics.bolzaCost`, and discrete-time transcription via
   `Dynamics.stateRollout`.
2. **Intersample feasibility (Remark 1)**: Sufficiency of componentwise monotonicity over
   $[t_k, t_{k+1}]$ for intersample state constraint satisfaction, together with a counterexample
   showing discrete node feasibility does not in general imply intersample feasibility.
3. **Componentwise logarithmic barriers and exact derivatives**: Indexed two-sided logarithmic
   barriers $\boldsymbol{\omega}(\mathbf{x}, \mathbf{u})$ and $\boldsymbol{\Omega}(\mathbf{x}_T)$,
   the barrier-augmented Lagrangian $\mathcal{J}_{\boldsymbol{\mu},\boldsymbol{\sigma}}$,
   bridge to `AugmentedLagrangian.boxLogBarrier`, exact Fréchet first derivatives, second-order
   directional derivatives, diagonal positive-semidefinite/positive-definite Hessians, and
   convexity on the strict box interior.

## Main declarations

- `Papers.arxiv_2609_32075.boxSet`, `Papers.arxiv_2609_32075.strictBoxSet`,
  `Papers.arxiv_2609_32075.convex_boxSet`, `Papers.arxiv_2609_32075.isCompact_boxSet`,
  `Papers.arxiv_2609_32075.convex_strictBoxSet`,
  `Papers.arxiv_2609_32075.isOpen_strictBoxSet`: componentwise box sets and interiors.
- `Papers.arxiv_2609_32075.IsContinuousBoxAdmissible`,
  `Papers.arxiv_2609_32075.continuousOCPObjective`,
  `Papers.arxiv_2609_32075.discreteTrajectory`,
  `Papers.arxiv_2609_32075.IsDiscreteBoxAdmissible`,
  `Papers.arxiv_2609_32075.discreteOCPObjective`: continuous and discrete box-constrained OCPs.
- `Papers.arxiv_2609_32075.intersample_box_feasible_of_monotoneOn`,
  `Papers.arxiv_2609_32075.intersample_box_feasible_of_antitoneOn`,
  `Papers.arxiv_2609_32075.exists_node_feasible_not_intersample_feasible`: Remark 1 intersample
  feasibility and sharpness counterexample.
- `Papers.arxiv_2609_32075.indexedBoxLogBarrier`,
  `Papers.arxiv_2609_32075.runningBarrier`, `Papers.arxiv_2609_32075.terminalBarrier`,
  `Papers.arxiv_2609_32075.augmentedBarrierLagrangian`,
  `Papers.arxiv_2609_32075.hasFDerivAt_indexedBoxLogBarrier`,
  `Papers.arxiv_2609_32075.hasDerivAt_indexedBoxLogBarrier_directional_grad`,
  `Papers.arxiv_2609_32075.posSemidef_runningBarrierHessXX`,
  `Papers.arxiv_2609_32075.posSemidef_runningBarrierHessUU`,
  `Papers.arxiv_2609_32075.convexOn_indexedBoxLogBarrier`: logarithmic-barrier definitions,
  derivatives, Hessian curvature, and convexity.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.32075`):
- `\eqref{eq:ocp}`, `\eqref{eq:ocp_dyn}`, `\eqref{eq:ocp_x_bounds}`, `\eqref{eq:ocp_u_bounds}`:
  `boxSet`, `IsContinuousBoxAdmissible`, `continuousOCPObjective`.
- `\eqref{eq:ocp_dis}`, `\eqref{eq:ocp_dyn_dis}`, `\eqref{eq:ocp_x_bounds_dis}`,
  `\eqref{eq:ocp_u_bounds_dis}`: `discreteTrajectory`, `IsDiscreteBoxAdmissible`,
  `discreteOCPObjective`.
- `\eqref{eq:augmented_cost}`: `augmentedBarrierLagrangian`,
  `augmentedBarrierLagrangian_eq_of_dynamics`.
- Remark 1 (lines 264–268): `intersample_box_feasible_of_monotoneOn`,
  `intersample_box_feasible_of_antitoneOn`, `intersample_box_feasible_of_componentwise_monotone`,
  `exists_node_feasible_not_intersample_feasible`.
- `\eqref{eq:running_barrier}`, `\eqref{eq:log_derivatives}`, and terminal barrier (line 290):
  `indexedBoxLogBarrier`, `indexedBoxLogBarrier_univ_const`, `runningBarrier`, `terminalBarrier`,
  `logBarrierGradEntry`, `logBarrierHessEntry`, `runningBarrierGradX`, `runningBarrierGradU`,
  `runningBarrierHessXX`, `runningBarrierHessUU`, `runningBarrierHessUX`,
  `terminalBarrierGradX`, `terminalBarrierHessXX`, `hasFDerivAt_indexedBoxLogBarrier`,
  `hasDerivAt_indexedBoxLogBarrier_directional_grad`, `posSemidef_runningBarrierHessXX`,
  `posSemidef_runningBarrierHessUU`, `posDef_runningBarrierHessXX_of_univ`,
  `posDef_runningBarrierHessUU_of_univ`, `convexOn_indexedBoxLogBarrier`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2609_32075

/-! ### 1. Componentwise Box Constraint Sets and Strict Interiors -/

section BoxSets

variable {ι : Type*}

/-- Componentwise closed box constraint set
$\{v \in \mathbb{R}^\iota \mid \forall i,\, l_i \le v_i \le u_i\}$. -/
def boxSet (l u : ι → ℝ) : Set (ι → ℝ) :=
  {v | ∀ i, l i ≤ v i ∧ v i ≤ u i}

theorem boxSet_def (l u : ι → ℝ) :
    boxSet l u = {v | ∀ i, l i ≤ v i ∧ v i ≤ u i} := rfl

@[simp, grind =]
theorem mem_boxSet_iff {l u v : ι → ℝ} :
    v ∈ boxSet l u ↔ ∀ i, l i ≤ v i ∧ v i ≤ u i := Iff.rfl

/-- `boxSet l u` coincides with the dependent product of closed intervals `Set.Icc (l i) (u i)`. -/
theorem boxSet_eq_pi_Icc (l u : ι → ℝ) :
    boxSet l u = Set.univ.pi fun i ↦ Set.Icc (l i) (u i) := by
  ext v
  simp only [mem_boxSet_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- Componentwise boxes are convex in `ι → ℝ`. -/
theorem convex_boxSet (l u : ι → ℝ) : Convex ℝ (boxSet l u) := by
  rw [boxSet_eq_pi_Icc]
  exact convex_pi fun i _ ↦ convex_Icc (l i) (u i)

/-- Componentwise boxes are closed in the product topology on `ι → ℝ`. -/
theorem isClosed_boxSet (l u : ι → ℝ) : IsClosed (boxSet l u) := by
  rw [boxSet_eq_pi_Icc]
  exact isClosed_set_pi fun i _ ↦ isClosed_Icc

/-- Componentwise boxes are compact in the product topology by Tychonoff's theorem. -/
theorem isCompact_boxSet (l u : ι → ℝ) : IsCompact (boxSet l u) := by
  rw [boxSet_eq_pi_Icc]
  exact isCompact_univ_pi fun i ↦ isCompact_Icc

/-- A componentwise box `boxSet l u` is nonempty if and only if `l i ≤ u i` for every `i`. -/
theorem boxSet_nonempty_iff (l u : ι → ℝ) :
    (boxSet l u).Nonempty ↔ ∀ i, l i ≤ u i := by
  refine ⟨fun ⟨v, hv⟩ i ↦ (hv i).1.trans (hv i).2, fun hlu ↦ ⟨l, fun i ↦ ⟨le_rfl, hlu i⟩⟩⟩

/-- Strict interior of the componentwise box constraint set:
$\{v \in \mathbb{R}^\iota \mid \forall i,\, l_i < v_i < u_i\}$. -/
def strictBoxSet (l u : ι → ℝ) : Set (ι → ℝ) :=
  {v | ∀ i, l i < v i ∧ v i < u i}

theorem strictBoxSet_def (l u : ι → ℝ) :
    strictBoxSet l u = {v | ∀ i, l i < v i ∧ v i < u i} := rfl

@[simp, grind =]
theorem mem_strictBoxSet_iff {l u v : ι → ℝ} :
    v ∈ strictBoxSet l u ↔ ∀ i, l i < v i ∧ v i < u i := Iff.rfl

/-- Every strictly interior point belongs to the closed box `boxSet l u`. -/
theorem strictBoxSet_subset_boxSet (l u : ι → ℝ) :
    strictBoxSet l u ⊆ boxSet l u :=
  fun _ hv i ↦ ⟨(hv i).1.le, (hv i).2.le⟩

/-- `strictBoxSet l u` coincides with the dependent product of open intervals `Set.Ioo (l i) (u i)`.
-/
theorem strictBoxSet_eq_pi_Ioo (l u : ι → ℝ) :
    strictBoxSet l u = Set.univ.pi fun i ↦ Set.Ioo (l i) (u i) := by
  ext v; simp [strictBoxSet, Set.mem_pi]

/-- Strict box interiors are convex in `ι → ℝ`. -/
theorem convex_strictBoxSet (l u : ι → ℝ) : Convex ℝ (strictBoxSet l u) := by
  rw [strictBoxSet_eq_pi_Ioo]
  exact convex_pi fun i _ ↦ convex_Ioo (l i) (u i)

/-- Strict box interiors in finite dimension are open in `ι → ℝ`. -/
theorem isOpen_strictBoxSet [Finite ι] (l u : ι → ℝ) : IsOpen (strictBoxSet l u) := by
  rw [strictBoxSet_eq_pi_Ioo]
  exact isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo

/-- A strict box `strictBoxSet l u` is nonempty iff `l i < u i` for every `i`. -/
theorem strictBoxSet_nonempty_iff (l u : ι → ℝ) :
    (strictBoxSet l u).Nonempty ↔ ∀ i, l i < u i := by
  refine ⟨fun ⟨v, hv⟩ i ↦ (hv i).1.trans (hv i).2, fun hlu ↦ ?_⟩
  refine ⟨fun i ↦ (l i + u i) / 2, fun i ↦ ⟨by linarith [hlu i], by linarith [hlu i]⟩⟩

end BoxSets

/-! ### 2. Continuous-Time and Discrete-Time Box-Constrained Optimal Control -/

section OptimalControlProblems

/-- Admissibility of a continuous-time trajectory `(x, u)` on `[0, tf]` for the box-constrained
nonlinear dynamical system $\dot{\mathbf{x}}(t) = \mathbf{f}(\mathbf{x}(t), \mathbf{u}(t); t)$
with initial condition $\mathbf{x}(0) = \mathbf{x}_0$ and path constraints
$\mathbf{x}(t) \in \mathcal{X}$, $\mathbf{u}(t) \in \mathcal{U}$ (`\eqref{eq:ocp_dyn}`,
`\eqref{eq:ocp_x_bounds}`, `\eqref{eq:ocp_u_bounds}`). -/
def IsContinuousBoxAdmissible {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (xMin xMax : Fin n → ℝ) (uMin uMax : Fin m → ℝ)
    (tf : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) tf, HasDerivAt x (f (x t) (u t) t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) tf, x t ∈ boxSet xMin xMax ∧ u t ∈ boxSet uMin uMax)

theorem isContinuousBoxAdmissible_def {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (xMin xMax : Fin n → ℝ) (uMin uMax : Fin m → ℝ)
    (tf : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    IsContinuousBoxAdmissible f x₀ xMin xMax uMin uMax tf x u ↔
      x 0 = x₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) tf, HasDerivAt x (f (x t) (u t) t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) tf, x t ∈ boxSet xMin xMax ∧ u t ∈ boxSet uMin uMax) := Iff.rfl

/-- Every continuous-time box-admissible trajectory with integrable dynamics and running cost
induces a `Dynamics.IsPiecewiseAdmissibleProcess` in `EuclideanSpace ℝ (Fin n)` on `[0, tf]`
with empty corner breakpoint set. -/
theorem IsContinuousBoxAdmissible.to_isPiecewiseAdmissibleProcess {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin n → ℝ)}
    {c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {x₀ : Fin n → ℝ} {xMin xMax : Fin n → ℝ} {uMin uMax : Fin m → ℝ}
    {tf : ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hadm : IsContinuousBoxAdmissible f x₀ xMin xMax uMin uMax tf x u)
    (hf_int : IntervalIntegrable
      (fun t ↦ WithLp.toLp 2 (f (x t) (u t) t)) MeasureTheory.volume 0 tf)
    (hc_int : IntervalIntegrable (fun t ↦ c (x t) (u t)) MeasureTheory.volume 0 tf) :
    Dynamics.IsPiecewiseAdmissibleProcess
      (fun t (xk : EuclideanSpace ℝ (Fin n)) uk ↦ WithLp.toLp 2 (f (WithLp.ofLp xk) uk t))
      (fun _ (xk : EuclideanSpace ℝ (Fin n)) uk ↦ c (WithLp.ofLp xk) uk)
      (boxSet uMin uMax) 0 tf (WithLp.toLp 2 x₀) (fun t ↦ WithLp.toLp 2 (x t)) u := by
  have hcont : ContinuousOn (fun t ↦ WithLp.toLp 2 (x t)) (Set.Icc 0 tf) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
      fun t ht ↦ (hadm.2.1 t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ ((∅ : Finset ℝ) : Set ℝ),
      HasDerivAt (fun s ↦ WithLp.toLp 2 (x s))
        (WithLp.toLp 2 (f (WithLp.ofLp (WithLp.toLp 2 (x t))) (u t) t)) t := by
    intro t ht
    let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
    exact e.hasFDerivAt.comp_hasDerivAt t (hadm.2.1 t (Set.Ioo_subset_Icc_self ht.1))
  exact ⟨congrArg (WithLp.toLp 2) hadm.1, hcont, fun t ht ↦ (hadm.2.2 t ht).2,
    hf_int, hc_int, ∅, hderiv⟩

/-- Continuous-time Bolza objective functional
$\mathcal{J} = \phi(\mathbf{x}(t_f)) + \int_0^{t_f} c(\mathbf{x}(t), \mathbf{u}(t))\,dt$
(`\eqref{eq:ocp}`), realized via `Dynamics.bolzaCost`. -/
def continuousOCPObjective {n m : ℕ}
    (ϕ : (Fin n → ℝ) → ℝ) (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (tf : ℝ) : ℝ :=
  Dynamics.bolzaCost (fun _ xk uk ↦ c xk uk) ϕ 0 tf x u

theorem continuousOCPObjective_def {n m : ℕ}
    (ϕ : (Fin n → ℝ) → ℝ) (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (tf : ℝ) :
    continuousOCPObjective ϕ c x u tf =
      ϕ (x tf) + ∫ t in (0 : ℝ)..tf, c (x t) (u t) := by
  unfold continuousOCPObjective
  rw [Dynamics.bolzaCost_apply, add_comm]

@[simp, grind =]
theorem continuousOCPObjective_apply {n m : ℕ}
    (ϕ : (Fin n → ℝ) → ℝ) (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (tf : ℝ) :
    continuousOCPObjective ϕ c x u tf =
      ϕ (x tf) + ∫ t in (0 : ℝ)..tf, c (x t) (u t) :=
  continuousOCPObjective_def ϕ c x u tf

/-- Discrete-time state rollout $\mathbf{x}_{t+1} = \mathbf{F}(\mathbf{x}_t, \mathbf{u}_t; t)$
from $\mathbf{x}_0$ (`\eqref{eq:ocp_dyn_dis}`), realized via `Dynamics.stateRollout`. -/
def discreteTrajectory {n m : ℕ}
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ :=
  PaperLib.Dynamics.stateRollout F x₀ u

@[simp, grind =]
theorem discreteTrajectory_zero {n m : ℕ}
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    discreteTrajectory F x₀ u 0 = x₀ := rfl

@[simp, grind =]
theorem discreteTrajectory_succ {n m : ℕ}
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    discreteTrajectory F x₀ u (t + 1) =
      F t (discreteTrajectory F x₀ u t) (u t) := rfl

/-- Discrete-time box-constrained trajectory admissibility over horizon `T`
(`\eqref{eq:ocp_dyn_dis}`, `\eqref{eq:ocp_x_bounds_dis}`, `\eqref{eq:ocp_u_bounds_dis}`). -/
def IsDiscreteBoxAdmissible {n m : ℕ}
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (xMin xMax : Fin n → ℝ) (uMin uMax : Fin m → ℝ)
    (T : ℕ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧
    (∀ t < T, x (t + 1) = F t (x t) (u t)) ∧
    (∀ t ≤ T, x t ∈ boxSet xMin xMax) ∧
    (∀ t < T, u t ∈ boxSet uMin uMax)

theorem isDiscreteBoxAdmissible_def {n m : ℕ}
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (xMin xMax : Fin n → ℝ) (uMin uMax : Fin m → ℝ)
    (T : ℕ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    IsDiscreteBoxAdmissible F x₀ xMin xMax uMin uMax T x u ↔
      x 0 = x₀ ∧
        (∀ t < T, x (t + 1) = F t (x t) (u t)) ∧
        (∀ t ≤ T, x t ∈ boxSet xMin xMax) ∧
        (∀ t < T, u t ∈ boxSet uMin uMax) := Iff.rfl

/-- Any discrete trajectory satisfying the recurrence agrees with `discreteTrajectory F x₀ u` up
to horizon `T`. -/
theorem eq_discreteTrajectory_of_isDiscreteBoxAdmissible {n m : ℕ}
    {F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {xMin xMax : Fin n → ℝ} {uMin uMax : Fin m → ℝ}
    {T : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (hadm : IsDiscreteBoxAdmissible F x₀ xMin xMax uMin uMax T x u) {t : ℕ} (ht : t ≤ T) :
    x t = discreteTrajectory F x₀ u t := by
  induction t with
  | zero => exact hadm.1
  | succ k ih =>
    have hk : k < T := Nat.lt_of_succ_le ht
    rw [hadm.2.1 k hk, discreteTrajectory_succ, ih hk.le]

/-- Discrete-time Bolza objective
$\mathcal{J} = \Phi(\mathbf{x}_T) + \sum_{t=0}^{T-1} C(\mathbf{x}_t, \mathbf{u}_t)$
(`\eqref{eq:ocp_dis}`). -/
def discreteOCPObjective {n m : ℕ}
    (Φ : (Fin n → ℝ) → ℝ) (C : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T : ℕ) : ℝ :=
  Φ (x T) + ∑ t ∈ Finset.range T, C (x t) (u t)

theorem discreteOCPObjective_def {n m : ℕ}
    (Φ : (Fin n → ℝ) → ℝ) (C : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T : ℕ) :
    discreteOCPObjective Φ C x u T =
      Φ (x T) + ∑ t ∈ Finset.range T, C (x t) (u t) := rfl

@[simp, grind =]
theorem discreteOCPObjective_apply {n m : ℕ}
    (Φ : (Fin n → ℝ) → ℝ) (C : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T : ℕ) :
    discreteOCPObjective Φ C x u T =
      Φ (x T) + ∑ t ∈ Finset.range T, C (x t) (u t) := rfl

end OptimalControlProblems

/-! ### 3. Remark 1: Intersample Constraint Satisfaction via Monotonicity -/

section Remark1Intersample

/-- **Remark 1 (monotone increasing case).** If state component `x · i` is monotone increasing on
`[tk, tk1]` and satisfies the box bounds at the endpoints `tk` and `tk1`, then it satisfies the
box bounds at every intersample time `t ∈ [tk, tk1]`. -/
theorem intersample_box_feasible_of_monotoneOn {ι : Type*}
    {x : ℝ → ι → ℝ} {xMin xMax : ι → ℝ} {tk tk1 : ℝ} (i : ι)
    (hmono : MonotoneOn (fun t ↦ x t i) (Set.Icc tk tk1))
    (hk_low : xMin i ≤ x tk i) (hk1_high : x tk1 i ≤ xMax i)
    {t : ℝ} (ht : t ∈ Set.Icc tk tk1) :
    xMin i ≤ x t i ∧ x t i ≤ xMax i := by
  have htk : tk ∈ Set.Icc tk tk1 := ⟨le_rfl, ht.1.trans ht.2⟩
  have htk1 : tk1 ∈ Set.Icc tk tk1 := ⟨ht.1.trans ht.2, le_rfl⟩
  exact ⟨hk_low.trans (hmono htk ht ht.1), (hmono ht htk1 ht.2).trans hk1_high⟩

/-- **Remark 1 (monotone decreasing case).** If state component `x · i` is antitone on
`[tk, tk1]` and satisfies the box bounds at the endpoints `tk` and `tk1`, then it satisfies the
box bounds at every intersample time `t ∈ [tk, tk1]`. -/
theorem intersample_box_feasible_of_antitoneOn {ι : Type*}
    {x : ℝ → ι → ℝ} {xMin xMax : ι → ℝ} {tk tk1 : ℝ} (i : ι)
    (hanti : AntitoneOn (fun t ↦ x t i) (Set.Icc tk tk1))
    (hk_high : x tk i ≤ xMax i) (hk1_low : xMin i ≤ x tk1 i)
    {t : ℝ} (ht : t ∈ Set.Icc tk tk1) :
    xMin i ≤ x t i ∧ x t i ≤ xMax i := by
  have htk : tk ∈ Set.Icc tk tk1 := ⟨le_rfl, ht.1.trans ht.2⟩
  have htk1 : tk1 ∈ Set.Icc tk tk1 := ⟨ht.1.trans ht.2, le_rfl⟩
  exact ⟨hk1_low.trans (hanti ht htk1 ht.2), (hanti htk ht ht.1).trans hk_high⟩

/-- **Remark 1 (vector state form).** If every constrained state component `i ∈ idx` is either
monotone or antitone on `[tk, tk1]` and satisfies its bounds at `tk` and `tk1`, then all
constrained components remain within `[xMin i, xMax i]` throughout `[tk, tk1]`. -/
theorem intersample_box_feasible_of_componentwise_monotone {ι : Type*}
    {x : ℝ → ι → ℝ} {xMin xMax : ι → ℝ} {tk tk1 : ℝ} (idx : Set ι)
    (hmono : ∀ i ∈ idx,
      MonotoneOn (fun t ↦ x t i) (Set.Icc tk tk1) ∨
        AntitoneOn (fun t ↦ x t i) (Set.Icc tk tk1))
    (h_end : ∀ i ∈ idx,
      (xMin i ≤ x tk i ∧ x tk i ≤ xMax i) ∧ (xMin i ≤ x tk1 i ∧ x tk1 i ≤ xMax i))
    {t : ℝ} (ht : t ∈ Set.Icc tk tk1) (i : ι) (hi : i ∈ idx) :
    xMin i ≤ x t i ∧ x t i ≤ xMax i := by
  rcases hmono i hi with hm | ha
  · exact intersample_box_feasible_of_monotoneOn i hm (h_end i hi).1.1 (h_end i hi).2.2 ht
  · exact intersample_box_feasible_of_antitoneOn i ha (h_end i hi).1.2 (h_end i hi).2.1 ht

/-- **Sharpness of Remark 1.** Feasibility at the discrete grid nodes `t = 0` and `t = 1` does not
in general guarantee intersample feasibility on `[0, 1]`: for `x(t) = sin(π t)` with box bounds
`[0, 1/2]`, `x(0) = x(1) = 0 ∈ [0, 1/2]`, whereas `x(1/2) = 1 > 1/2`. -/
theorem exists_node_feasible_not_intersample_feasible :
    ∃ (x : ℝ → Fin 1 → ℝ) (xMin xMax : Fin 1 → ℝ),
      x 0 ∈ boxSet xMin xMax ∧ x 1 ∈ boxSet xMin xMax ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, x t ∉ boxSet xMin xMax := by
  refine ⟨fun t _ ↦ Real.sin (Real.pi * t), fun _ ↦ 0, fun _ ↦ 1 / 2, ?_, ?_,
    1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro i
    simp [Real.sin_zero]
  · intro i
    simp [Real.sin_pi]
  · intro hmem
    have h12 := (hmem 0).2
    have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
      have : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]
    linarith

end Remark1Intersample

/-! ### 4. Componentwise Logarithmic Barriers, Augmented Lagrangian, and Derivatives -/

section LogarithmicBarriers

/-- Componentwise two-sided logarithmic barrier over an index subset `idx : Finset ι`:
$$B_{\boldsymbol{\mu}}(v) =
-\sum_{i \in \mathrm{idx}} \mu_i \left(\log(v_i - l_i) + \log(u_i - v_i)\right).$$ -/
def indexedBoxLogBarrier {ι : Type*} (idx : Finset ι) (l u μ v : ι → ℝ) : ℝ :=
  -∑ i ∈ idx, μ i * (Real.log (v i - l i) + Real.log (u i - v i))

theorem indexedBoxLogBarrier_def {ι : Type*} (idx : Finset ι) (l u μ v : ι → ℝ) :
    indexedBoxLogBarrier idx l u μ v =
      -∑ i ∈ idx, μ i * (Real.log (v i - l i) + Real.log (u i - v i)) := rfl

@[simp, grind =]
theorem indexedBoxLogBarrier_apply {ι : Type*} (idx : Finset ι) (l u μ v : ι → ℝ) :
    indexedBoxLogBarrier idx l u μ v =
      -∑ i ∈ idx, μ i * (Real.log (v i - l i) + Real.log (u i - v i)) := rfl

/-- When `idx = Finset.univ` and the barrier weights are uniform (`μ i = μ₀`),
`indexedBoxLogBarrier` reduces identically to `AugmentedLagrangian.boxLogBarrier`. -/
theorem indexedBoxLogBarrier_univ_const {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) (μ₀ : ℝ) (v : ι → ℝ) :
    indexedBoxLogBarrier Finset.univ l u (fun _ ↦ μ₀) v =
      AugmentedLagrangian.boxLogBarrier l u μ₀ v := by
  simp only [indexedBoxLogBarrier_apply, AugmentedLagrangian.boxLogBarrier_apply,
    ← Finset.mul_sum, neg_mul]

/-- Running logarithmic barrier term $\boldsymbol{\omega}(\mathbf{x}_t, \mathbf{u}_t)$
(`\eqref{eq:running_barrier}`). -/
def runningBarrier {n m : ℕ} (idxX : Finset (Fin n)) (idxU : Finset (Fin m))
    (xMin xMax : Fin n → ℝ) (uMin uMax : Fin m → ℝ)
    (μ : Fin n → ℝ) (σ : Fin m → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  indexedBoxLogBarrier idxX xMin xMax μ x + indexedBoxLogBarrier idxU uMin uMax σ u

theorem runningBarrier_def {n m : ℕ} (idxX : Finset (Fin n)) (idxU : Finset (Fin m))
    (xMin xMax : Fin n → ℝ) (uMin uMax : Fin m → ℝ)
    (μ : Fin n → ℝ) (σ : Fin m → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    runningBarrier idxX idxU xMin xMax uMin uMax μ σ x u =
      indexedBoxLogBarrier idxX xMin xMax μ x +
        indexedBoxLogBarrier idxU uMin uMax σ u := rfl

/-- Terminal logarithmic barrier term $\boldsymbol{\Omega}(\mathbf{x}_T)$ (line 290). -/
def terminalBarrier {n : ℕ} (idxX : Finset (Fin n))
    (xMin xMax μ xT : Fin n → ℝ) : ℝ :=
  indexedBoxLogBarrier idxX xMin xMax μ xT

theorem terminalBarrier_def {n : ℕ} (idxX : Finset (Fin n))
    (xMin xMax μ xT : Fin n → ℝ) :
    terminalBarrier idxX xMin xMax μ xT = indexedBoxLogBarrier idxX xMin xMax μ xT := rfl

/-- Barrier-augmented discrete Lagrangian $\mathcal{J}_{\boldsymbol{\mu},\boldsymbol{\sigma}}$
(`\eqref{eq:augmented_cost}`). -/
def augmentedBarrierLagrangian {n m : ℕ}
    (Φ : (Fin n → ℝ) → ℝ) (C : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (idxX : Finset (Fin n)) (idxU : Finset (Fin m))
    (xMin xMax : Fin n → ℝ) (uMin uMax : Fin m → ℝ)
    (μ : Fin n → ℝ) (σ : Fin m → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (lam : ℕ → Fin n → ℝ) (T : ℕ) : ℝ :=
  Φ (x T) + terminalBarrier idxX xMin xMax μ (x T) +
    ∑ t ∈ Finset.range T,
      (C (x t) (u t) +
        runningBarrier idxX idxU xMin xMax uMin uMax μ σ (x t) (u t) +
        dotProduct (lam (t + 1)) (F t (x t) (u t) - x (t + 1)))

/-- Along any trajectory satisfying the discrete dynamics `x (t + 1) = F t (x t) (u t)`, the
Lagrange-multiplier terms in `augmentedBarrierLagrangian` vanish identically. -/
theorem augmentedBarrierLagrangian_eq_of_dynamics {n m : ℕ}
    (Φ : (Fin n → ℝ) → ℝ) (C : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (F : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (idxX : Finset (Fin n)) (idxU : Finset (Fin m))
    (xMin xMax : Fin n → ℝ) (uMin uMax : Fin m → ℝ)
    (μ : Fin n → ℝ) (σ : Fin m → ℝ)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (lam : ℕ → Fin n → ℝ) {T : ℕ}
    (hdyn : ∀ t < T, x (t + 1) = F t (x t) (u t)) :
    augmentedBarrierLagrangian Φ C F idxX idxU xMin xMax uMin uMax μ σ x u lam T =
      Φ (x T) + terminalBarrier idxX xMin xMax μ (x T) +
        ∑ t ∈ Finset.range T,
          (C (x t) (u t) +
            runningBarrier idxX idxU xMin xMax uMin uMax μ σ (x t) (u t)) := by
  unfold augmentedBarrierLagrangian
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hdyn t (Finset.mem_range.mp ht), sub_self, dotProduct_zero, add_zero]

/-- Scalar first derivative $-\mu_i \left(\frac{1}{x_i - l_i} - \frac{1}{u_i - x_i}\right)$
of the two-sided logarithmic barrier (`\eqref{eq:log_derivatives}`). -/
def logBarrierGradEntry (l u μ_i x_i : ℝ) : ℝ :=
  -μ_i * ((x_i - l)⁻¹ - (u - x_i)⁻¹)

theorem logBarrierGradEntry_def (l u μ_i x_i : ℝ) :
    logBarrierGradEntry l u μ_i x_i = -μ_i * ((x_i - l)⁻¹ - (u - x_i)⁻¹) := rfl

/-- Scalar second derivative $\mu_i \left(\frac{1}{(x_i - l_i)^2} + \frac{1}{(u_i - x_i)^2}\right)$
of the two-sided logarithmic barrier (`\eqref{eq:log_derivatives}`). -/
def logBarrierHessEntry (l u μ_i x_i : ℝ) : ℝ :=
  μ_i * ((x_i - l)⁻¹ ^ 2 + (u - x_i)⁻¹ ^ 2)

theorem logBarrierHessEntry_def (l u μ_i x_i : ℝ) :
    logBarrierHessEntry l u μ_i x_i = μ_i * ((x_i - l)⁻¹ ^ 2 + (u - x_i)⁻¹ ^ 2) := rfl

/-- Diagonal second-derivative entry of the logarithmic barrier is strictly positive for
`0 < μ_i` at every strictly interior point `l < x_i < u`. -/
theorem logBarrierHessEntry_pos {l u μ_i x_i : ℝ}
    (hμ : 0 < μ_i) (hl : l < x_i) (hu : x_i < u) :
    0 < logBarrierHessEntry l u μ_i x_i := by
  unfold logBarrierHessEntry
  exact mul_pos hμ (add_pos (sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hl)))
    (sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hu))))

/-- State gradient $\boldsymbol{\omega}_{\mathbf{x}}$ of the running barrier
(`\eqref{eq:log_derivatives}`). -/
def runningBarrierGradX {n : ℕ} [DecidableEq (Fin n)] (idxX : Finset (Fin n))
    (xMin xMax μ x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ idxX then logBarrierGradEntry (xMin i) (xMax i) (μ i) (x i) else 0

/-- Control gradient $\boldsymbol{\omega}_{\mathbf{u}}$ of the running barrier
(`\eqref{eq:log_derivatives}`). -/
def runningBarrierGradU {m : ℕ} [DecidableEq (Fin m)] (idxU : Finset (Fin m))
    (uMin uMax σ u : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ if j ∈ idxU then logBarrierGradEntry (uMin j) (uMax j) (σ j) (u j) else 0

/-- Diagonal state Hessian $\boldsymbol{\omega}_{\mathbf{xx}}$ of the running barrier
(`\eqref{eq:log_derivatives}`). -/
def runningBarrierHessXX {n : ℕ} [DecidableEq (Fin n)] (idxX : Finset (Fin n))
    (xMin xMax μ x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ idxX then logBarrierHessEntry (xMin i) (xMax i) (μ i) (x i) else 0

/-- Diagonal control Hessian $\boldsymbol{\omega}_{\mathbf{uu}}$ of the running barrier
(`\eqref{eq:log_derivatives}`). -/
def runningBarrierHessUU {m : ℕ} [DecidableEq (Fin m)] (idxU : Finset (Fin m))
    (uMin uMax σ u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j ↦ if j ∈ idxU then logBarrierHessEntry (uMin j) (uMax j) (σ j) (u j) else 0

/-- Cross-term Hessian $\boldsymbol{\omega}_{\mathbf{ux}} = \mathbf{0}$ of the running barrier
(line 290). -/
def runningBarrierHessUX (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ := 0

/-- Terminal barrier gradient $\boldsymbol{\Omega}_{\mathbf{x}}$ (line 295). -/
def terminalBarrierGradX {n : ℕ} [DecidableEq (Fin n)] (idxX : Finset (Fin n))
    (xMin xMax μ xT : Fin n → ℝ) : Fin n → ℝ :=
  runningBarrierGradX idxX xMin xMax μ xT

/-- Terminal barrier Hessian $\boldsymbol{\Omega}_{\mathbf{xx}}$ (line 295). -/
def terminalBarrierHessXX {n : ℕ} [DecidableEq (Fin n)] (idxX : Finset (Fin n))
    (xMin xMax μ xT : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  runningBarrierHessXX idxX xMin xMax μ xT

/-- Symmetry of the diagonal barrier state Hessian $\boldsymbol{\omega}_{\mathbf{xx}}$. -/
theorem isSymm_runningBarrierHessXX {n : ℕ} [DecidableEq (Fin n)] (idxX : Finset (Fin n))
    (xMin xMax μ x : Fin n → ℝ) :
    (runningBarrierHessXX idxX xMin xMax μ x).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Symmetry of the diagonal barrier control Hessian $\boldsymbol{\omega}_{\mathbf{uu}}$. -/
theorem isSymm_runningBarrierHessUU {m : ℕ} [DecidableEq (Fin m)] (idxU : Finset (Fin m))
    (uMin uMax σ u : Fin m → ℝ) :
    (runningBarrierHessUU idxU uMin uMax σ u).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Positive semidefiniteness of $\boldsymbol{\omega}_{\mathbf{xx}}$ on the strict box interior
when $\mu_i \ge 0$ for all $i \in \mathcal{I}_x$. -/
theorem posSemidef_runningBarrierHessXX {n : ℕ} [DecidableEq (Fin n)] (idxX : Finset (Fin n))
    {xMin xMax μ x : Fin n → ℝ}
    (hμ : ∀ i ∈ idxX, 0 ≤ μ i) :
    (runningBarrierHessXX idxX xMin xMax μ x).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  split_ifs with hi
  · exact mul_nonneg (hμ i hi) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl

/-- Positive semidefiniteness of $\boldsymbol{\omega}_{\mathbf{uu}}$ on the strict box interior
when $\sigma_j \ge 0$ for all $j \in \mathcal{I}_u$. -/
theorem posSemidef_runningBarrierHessUU {m : ℕ} [DecidableEq (Fin m)] (idxU : Finset (Fin m))
    {uMin uMax σ u : Fin m → ℝ}
    (hσ : ∀ j ∈ idxU, 0 ≤ σ j) :
    (runningBarrierHessUU idxU uMin uMax σ u).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun j ↦ ?_
  split_ifs with hj
  · exact mul_nonneg (hσ j hj) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl

/-- Strict positive definiteness of $\boldsymbol{\omega}_{\mathbf{xx}}$ when all state
coordinates are constrained (`idxX = Finset.univ`) and $\mu_i > 0$. -/
theorem posDef_runningBarrierHessXX_of_univ {n : ℕ} [DecidableEq (Fin n)]
    {xMin xMax μ x : Fin n → ℝ}
    (hμ : ∀ i, 0 < μ i) (hx : x ∈ strictBoxSet xMin xMax) :
    (runningBarrierHessXX Finset.univ xMin xMax μ x).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  simp only [Finset.mem_univ, ↓reduceIte]
  exact logBarrierHessEntry_pos (hμ i) (hx i).1 (hx i).2

/-- Strict positive definiteness of $\boldsymbol{\omega}_{\mathbf{uu}}$ when all control
coordinates are constrained (`idxU = Finset.univ`) and $\sigma_j > 0$. -/
theorem posDef_runningBarrierHessUU_of_univ {m : ℕ} [DecidableEq (Fin m)]
    {uMin uMax σ u : Fin m → ℝ}
    (hσ : ∀ j, 0 < σ j) (hu : u ∈ strictBoxSet uMin uMax) :
    (runningBarrierHessUU Finset.univ uMin uMax σ u).PosDef := by
  refine Matrix.PosDef.diagonal fun j ↦ ?_
  simp only [Finset.mem_univ, ↓reduceIte]
  exact logBarrierHessEntry_pos (hσ j) (hu j).1 (hu j).2

/-- Exact Fréchet derivative of `indexedBoxLogBarrier idx l u μ` on `Fin n → ℝ` at any point
strictly interior on `idx` (`\eqref{eq:log_derivatives}`). -/
theorem hasFDerivAt_indexedBoxLogBarrier {n : ℕ}
    (idx : Finset (Fin n)) (l u μ : Fin n → ℝ) {v : Fin n → ℝ}
    (hv : ∀ i ∈ idx, l i < v i ∧ v i < u i) :
    HasFDerivAt (indexedBoxLogBarrier idx l u μ)
      (∑ i ∈ idx, logBarrierGradEntry (l i) (u i) (μ i) (v i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
      v := by
  let projI (i : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hterm : ∀ i ∈ idx, HasFDerivAt
      (fun w : Fin n → ℝ ↦ -(μ i * (Real.log (w i - l i) + Real.log (u i - w i))))
      (logBarrierGradEntry (l i) (u i) (μ i) (v i) • projI i) v := fun i hi ↦ by
    have hvi : HasFDerivAt (fun w : Fin n → ℝ ↦ w i) (projI i) v := (projI i).hasFDerivAt
    have hlow := (Real.hasDerivAt_log (sub_pos.mpr (hv i hi).1).ne').comp_hasFDerivAt v
      (hvi.sub_const (l i))
    have hup := (Real.hasDerivAt_log (sub_pos.mpr (hv i hi).2).ne').comp_hasFDerivAt v
      (hvi.const_sub (u i))
    rw [smul_neg, ← neg_smul] at hup
    have hadd : (v i - l i)⁻¹ • projI i + (-(u i - v i)⁻¹) • projI i =
        ((v i - l i)⁻¹ - (u i - v i)⁻¹) • projI i := by rw [← add_smul, ← sub_eq_add_neg]
    have hsum : HasFDerivAt
        (fun w : Fin n → ℝ ↦ Real.log (w i - l i) + Real.log (u i - w i))
        (((v i - l i)⁻¹ - (u i - v i)⁻¹) • projI i) v := hadd ▸ hlow.add hup
    have hmul := hsum.const_smul (-μ i)
    rw [smul_smul] at hmul
    convert hmul using 1
    · ext w
      simp [smul_eq_mul, neg_mul]
    · rfl
  have hsum_all : HasFDerivAt
      (fun w : Fin n → ℝ ↦ ∑ i ∈ idx, -(μ i * (Real.log (w i - l i) + Real.log (u i - w i))))
      (∑ i ∈ idx, logBarrierGradEntry (l i) (u i) (μ i) (v i) • projI i) v :=
    HasFDerivAt.fun_sum hterm
  have hfn_all :
      (fun w : Fin n → ℝ ↦ ∑ i ∈ idx, -(μ i * (Real.log (w i - l i) + Real.log (u i - w i)))) =
      indexedBoxLogBarrier idx l u μ := by
    ext w
    simp [indexedBoxLogBarrier_apply, Finset.sum_neg_distrib]
  rwa [hfn_all] at hsum_all

/-- Exact second-order directional derivative of `indexedBoxLogBarrier idx l u μ` along `h` at
any point strictly interior on `idx`, yielding the diagonal Hessian quadratic form
$\sum_{i \in \mathrm{idx}} (\boldsymbol{\omega}_{\mathbf{xx}})_{ii} h_i^2$
(`\eqref{eq:log_derivatives}`). -/
theorem hasDerivAt_indexedBoxLogBarrier_directional_grad {ι : Type*}
    (idx : Finset ι) (l u μ v h : ι → ℝ)
    (hv : ∀ i ∈ idx, l i < v i ∧ v i < u i) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ i ∈ idx, logBarrierGradEntry (l i) (u i) (μ i) ((v + t • h) i) * h i)
      (∑ i ∈ idx, logBarrierHessEntry (l i) (u i) (μ i) (v i) * h i ^ 2)
      0 := by
  have hcomp : ∀ i ∈ idx, HasDerivAt
      (fun t : ℝ ↦ logBarrierGradEntry (l i) (u i) (μ i) ((v + t • h) i) * h i)
      (logBarrierHessEntry (l i) (u i) (μ i) (v i) * h i ^ 2) 0 := fun i hi ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ v i + t * h i) (h i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (v i)
    have hlow_ne : v i + 0 * h i - l i ≠ 0 := by
      simp [(sub_pos.mpr (hv i hi).1).ne']
    have hup_ne : u i - (v i + 0 * h i) ≠ 0 := by
      simp [(sub_pos.mpr (hv i hi).2).ne']
    have hd1 := (hlin.sub_const (l i)).inv hlow_ne
    have hd2 := (hlin.const_sub (u i)).inv hup_ne
    have hprod := ((hd1.sub hd2).const_mul (-μ i)).mul_const (h i)
    convert hprod using 1
    · ext t
      simp [logBarrierGradEntry, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · unfold logBarrierHessEntry
      field_simp [(sub_pos.mpr (hv i hi).1).ne', (sub_pos.mpr (hv i hi).2).ne']
      ring
  exact HasDerivAt.fun_sum hcomp

/-- Convexity of the componentwise two-sided logarithmic barrier on `strictBoxSet l u` whenever
`0 ≤ μ i` for all `i ∈ idx`. -/
theorem convexOn_indexedBoxLogBarrier {ι : Type*}
    (idx : Finset ι) (l u μ : ι → ℝ) (hμ : ∀ i ∈ idx, 0 ≤ μ i) :
    ConvexOn ℝ (strictBoxSet l u) (indexedBoxLogBarrier idx l u μ) := by
  refine ⟨convex_strictBoxSet l u, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [indexedBoxLogBarrier_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 : a * Real.log (x i - l i) + b * Real.log (y i - l i) ≤
      Real.log (a * x i + b * y i - l i) := by
    have heq : a * x i + b * y i - l i = a * (x i - l i) + b * (y i - l i) := by
      calc a * x i + b * y i - l i = a * x i + b * y i - (a + b) * l i := by rw [hab, one_mul]
        _ = a * (x i - l i) + b * (y i - l i) := by ring
    rw [heq]
    exact strictConcaveOn_log_Ioi.concaveOn.2
      (sub_pos.mpr (hx i).1) (sub_pos.mpr (hy i).1) ha hb hab
  have h2 : a * Real.log (u i - x i) + b * Real.log (u i - y i) ≤
      Real.log (u i - (a * x i + b * y i)) := by
    have heq : u i - (a * x i + b * y i) = a * (u i - x i) + b * (u i - y i) := by
      calc u i - (a * x i + b * y i) = (a + b) * u i - (a * x i + b * y i) := by rw [hab, one_mul]
        _ = a * (u i - x i) + b * (u i - y i) := by ring
    rw [heq]
    exact strictConcaveOn_log_Ioi.concaveOn.2
      (sub_pos.mpr (hx i).2) (sub_pos.mpr (hy i).2) ha hb hab
  have hsum : a * (Real.log (x i - l i) + Real.log (u i - x i)) +
      b * (Real.log (y i - l i) + Real.log (u i - y i)) ≤
      Real.log (a * x i + b * y i - l i) + Real.log (u i - (a * x i + b * y i)) := by
    calc a * (Real.log (x i - l i) + Real.log (u i - x i)) +
          b * (Real.log (y i - l i) + Real.log (u i - y i)) =
        (a * Real.log (x i - l i) + b * Real.log (y i - l i)) +
          (a * Real.log (u i - x i) + b * Real.log (u i - y i)) := by ring
      _ ≤ Real.log (a * x i + b * y i - l i) + Real.log (u i - (a * x i + b * y i)) :=
        add_le_add h1 h2
  have hmul : μ i * (a * (Real.log (x i - l i) + Real.log (u i - x i)) +
      b * (Real.log (y i - l i) + Real.log (u i - y i))) ≤
      μ i * (Real.log (a * x i + b * y i - l i) + Real.log (u i - (a * x i + b * y i))) :=
    mul_le_mul_of_nonneg_left hsum (hμ i hi)
  linarith [hmul]

end LogarithmicBarriers

end Papers.arxiv_2609_32075

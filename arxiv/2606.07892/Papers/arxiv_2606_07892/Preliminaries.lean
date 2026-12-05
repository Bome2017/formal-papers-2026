module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanrui Jiang and Andrew Clark, "Verification Framework for the Union of Control Barrier
Functions", arXiv:2606.07892, https://arxiv.org/abs/2606.07892. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Preliminaries: Control-Affine CBF-QP Controllers, Farkas Duality, and SOS Emptiness Certificates

This module formalizes Section II and the standing vector/matrix and
Lie-derivative conventions from Section I of Jiang and Clark,
*"Verification Framework for the Union of Control Barrier Functions"* (`arXiv:2606.07892v1`):

1. **Control-affine dynamics, polyhedral input sets, and Lie derivatives**:
   polyhedral admissible control sets `Papers.arxiv_2606_07892.polyhedralControlSet`,
   control-affine vector
   fields `Papers.arxiv_2606_07892.controlAffineRHS`, drift and control Lie derivatives
   `Papers.arxiv_2606_07892.lieDerivDrift` and `Papers.arxiv_2606_07892.lieDerivControl`,
   directional-derivative
   decomposition `Papers.arxiv_2606_07892.lieDeriv_controlAffineRHS`, zero-superlevel sets
   `Papers.arxiv_2606_07892.cbfSuperlevelSet`, and extended class-$\mathcal{K}$ comparison
   functions
   `Papers.arxiv_2606_07892.IsExtendedClassK`.
2. **Control barrier functions and linear (minimal) CBFs**:
   `Papers.arxiv_2606_07892.IsCBF`, bounded-input sufficiency
   `Papers.arxiv_2606_07892.isCBF_of_exists_ge`, linear CBF
   specialization `Papers.arxiv_2606_07892.IsLinearCBF`, and compact-input bridge
   `Papers.arxiv_2606_07892.IsLinearCBF.isCBF`.
3. **CBF-QP feedback controller, Slater continuity, and forward invariance**:
   augmented linear inequality data `Papers.arxiv_2606_07892.cbfQPAugMatrix` and
   `Papers.arxiv_2606_07892.cbfQPAugRhs`,
   pointwise feasibility `Papers.arxiv_2606_07892.IsCBFQPFeasible`, primal optimality
   `Papers.arxiv_2606_07892.IsCBFQPSol`, existence and uniqueness
   `Papers.arxiv_2606_07892.existsUnique_isCBFQPSol`,
   feedback selection `Papers.arxiv_2606_07892.cbfQPController`, continuity under Slater's
   condition
   `Papers.arxiv_2606_07892.continuousAt_cbfQPController_of_slater`, endpoint and interval
   exponential barrier
   comparisons `Papers.arxiv_2606_07892.mul_exp_neg_le_of_cbf_constraint` and
   `Papers.arxiv_2606_07892.mul_exp_neg_le_on_Icc_of_cbf_constraint`, endpoint and interval
   superlevel
   invariance `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_right_of_cbf_constraint` and
   `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_on_Icc_of_cbf_constraint`, and global forward
   invariance
   `Papers.arxiv_2606_07892.isForwardInvariantOn_cbfSuperlevelSet_of_cbf_constraint` and
   `Papers.arxiv_2606_07892.isForwardInvariant_cbfSuperlevelSet_of_cbfQP`.
4. **Farkas' Lemma and squared-variable alternative**:
   `Papers.arxiv_2606_07892.farkas_le_iff_empty` and
   `Papers.arxiv_2606_07892.farkas_le_iff_sq_empty`.
5. **Sum-of-squares semialgebraic emptiness certificates and two-dimensional witnesses**:
   repaired SOS emptiness certificate `Papers.arxiv_2606_07892.empty_of_sos_certificate` (and
   general finite
   index version `Papers.arxiv_2606_07892.empty_of_sos_certificate_general`), counterexample
   `Papers.arxiv_2606_07892.lemma_empty_verif_swapped_counterexample` to the swapped multiplier
   constraint in
   the literal statement of `\label{lemma:empty_verif}`, and a non-degenerate planar polynomial
   unit-disk CBF-QP Slater witness
   `Papers.arxiv_2606_07892.exists_planar_unitDisk_cbfQP_slater_witness`.

## Main declarations

* `Papers.arxiv_2606_07892.polyhedralControlSet`,
  `Papers.arxiv_2606_07892.strict_mem_interior_polyhedralControlSet`
* `Papers.arxiv_2606_07892.controlAffineRHS`, `Papers.arxiv_2606_07892.lieDerivDrift`,
  `Papers.arxiv_2606_07892.lieDerivControl`,
  `Papers.arxiv_2606_07892.lieDeriv_controlAffineRHS`
* `Papers.arxiv_2606_07892.cbfSuperlevelSet`, `Papers.arxiv_2606_07892.IsExtendedClassK`,
  `Papers.arxiv_2606_07892.isExtendedClassK_linear`
* `Papers.arxiv_2606_07892.IsCBF`, `Papers.arxiv_2606_07892.isCBF_of_exists_ge`,
  `Papers.arxiv_2606_07892.IsLinearCBF`,
  `Papers.arxiv_2606_07892.IsLinearCBF.isCBF`
* `Papers.arxiv_2606_07892.cbfQPAugMatrix`, `Papers.arxiv_2606_07892.cbfQPAugRhs`,
  `Papers.arxiv_2606_07892.IsCBFQPFeasible`,
  `Papers.arxiv_2606_07892.IsCBFQPSol`, `Papers.arxiv_2606_07892.existsUnique_isCBFQPSol`,
  `Papers.arxiv_2606_07892.cbfQPController`,
  `Papers.arxiv_2606_07892.continuousAt_cbfQPController_of_slater`
* `Papers.arxiv_2606_07892.mul_exp_neg_le_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.mul_exp_neg_le_on_Icc_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_right_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_on_Icc_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.isForwardInvariantOn_cbfSuperlevelSet_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.isForwardInvariant_cbfSuperlevelSet_of_cbfQP`
* `Papers.arxiv_2606_07892.farkas_le_iff_empty`,
  `Papers.arxiv_2606_07892.farkas_le_iff_sq_empty`
* `Papers.arxiv_2606_07892.empty_of_sos_certificate`,
  `Papers.arxiv_2606_07892.empty_of_sos_certificate_general`,
  `Papers.arxiv_2606_07892.lemma_empty_verif_swapped_counterexample`

## Source correspondence

* `\label{sec:intro}` (Notations) and `\label{eq:sys_dyn_control_aff}`:
  `Papers.arxiv_2606_07892.polyhedralControlSet`,
  `Papers.arxiv_2606_07892.strict_mem_interior_polyhedralControlSet`,
  `Papers.arxiv_2606_07892.controlAffineRHS`, `Papers.arxiv_2606_07892.lieDerivDrift`,
  `Papers.arxiv_2606_07892.lieDerivControl`,
  `Papers.arxiv_2606_07892.lieDeriv_controlAffineRHS`,
  `Papers.arxiv_2606_07892.cbfSuperlevelSet`,
  `Papers.arxiv_2606_07892.IsExtendedClassK`, `Papers.arxiv_2606_07892.isExtendedClassK_linear`.
* `\label{def:cbf}`:
  `Papers.arxiv_2606_07892.IsCBF`, `Papers.arxiv_2606_07892.isCBF_of_exists_ge`,
  `Papers.arxiv_2606_07892.IsLinearCBF`,
  `Papers.arxiv_2606_07892.IsLinearCBF.isCBF`.
* `\label{eq:CBF-QP}`, Slater's condition, and
  `\label{thm:minimal_CBF+forward_inv}`:
  `Papers.arxiv_2606_07892.cbfQPAugMatrix`, `Papers.arxiv_2606_07892.cbfQPAugRhs`,
  `Papers.arxiv_2606_07892.IsCBFQPFeasible`,
  `Papers.arxiv_2606_07892.IsCBFQPSol`, `Papers.arxiv_2606_07892.existsUnique_isCBFQPSol`,
  `Papers.arxiv_2606_07892.cbfQPController`,
  `Papers.arxiv_2606_07892.continuousAt_cbfQPController_of_slater`,
  `Papers.arxiv_2606_07892.mul_exp_neg_le_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_right_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.mem_cbfSuperlevelSet_on_Icc_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.isForwardInvariantOn_cbfSuperlevelSet_of_cbf_constraint`,
  `Papers.arxiv_2606_07892.isForwardInvariant_cbfSuperlevelSet_of_cbfQP`.
* `\label{lemma:farkas}` and squared-variable equivalence (`Preliminaries.tex`, lines 45–50):
  `Papers.arxiv_2606_07892.farkas_le_iff_empty`,
  `Papers.arxiv_2606_07892.farkas_le_iff_sq_empty`.
* `\label{lemma:empty_verif}` (`Preliminaries.tex`, lines 53–75):
  `Papers.arxiv_2606_07892.empty_of_sos_certificate`,
  `Papers.arxiv_2606_07892.lemma_empty_verif_swapped_counterexample`.

## Formalization Notes

* In `arXiv:2606.07892v1`, Section II-C, `\label{lemma:empty_verif}` (`Preliminaries.tex`,
  lines 53–75), for $\mathcal{S} = \{x \in \mathbb{R}^n \mid \phi_i(x) = 0 \; (i = 1, \dots, N),\;
  \psi_j(x) \ge 0 \; (j = 1, \dots, M)\}$, the displayed SOS feasibility condition requires the
  equality multipliers $s_1, \dots, s_N$ to be SOS while leaving the inequality multipliers
  $q_1, \dots, q_M$ as unconstrained polynomials (note that later SOS programs in Section IV place
  the SOS constraint on the inequality multipliers).
  `Papers.arxiv_2606_07892.empty_of_sos_certificate`
  formalizes the intended Positivstellensatz certificate with unconstrained polynomial multipliers
  on equalities and SOS multipliers on inequalities, while
  `Papers.arxiv_2606_07892.lemma_empty_verif_swapped_counterexample` exhibits a concrete `n = 2, N
  = 1, M = 1`
  counterexample to the literal swapped statement.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped Topology BigOperators intervalIntegral

namespace Papers.arxiv_2606_07892

/-! ## 1. System Model, Polyhedral Control Sets, and Lie Derivatives -/

section SystemModel

/-- Polyhedral admissible control set $\mathcal{U} = \{u \in \mathbb{R}^{n_u} \mid A u \le c\}$. -/
def polyhedralControlSet {m n_u : ℕ} (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ) :
    Set (Fin n_u → ℝ) :=
  {u | A *ᵥ u ≤ c}

theorem polyhedralControlSet_def {m n_u : ℕ} (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ) :
    polyhedralControlSet A c = {u | A *ᵥ u ≤ c} := rfl

@[simp, grind =]
theorem mem_polyhedralControlSet_iff {m n_u : ℕ} {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {u : Fin n_u → ℝ} : u ∈ polyhedralControlSet A c ↔ A *ᵥ u ≤ c := Iff.rfl

/-- `Papers.arxiv_2606_07892.polyhedralControlSet` coincides with `Optimization.qpFeasibleSet`. -/
theorem polyhedralControlSet_eq_qpFeasibleSet {m n_u : ℕ} (A : Matrix (Fin m) (Fin n_u) ℝ)
    (c : Fin m → ℝ) : polyhedralControlSet A c = Optimization.qpFeasibleSet A c := by
  ext u; simp [Pi.le_def]

/-- Every polyhedral admissible control set `polyhedralControlSet A c` is closed. -/
theorem isClosed_polyhedralControlSet {m n_u : ℕ} (A : Matrix (Fin m) (Fin n_u) ℝ)
    (c : Fin m → ℝ) : IsClosed (polyhedralControlSet A c) := by
  rw [polyhedralControlSet_eq_qpFeasibleSet]
  exact Optimization.isClosed_qpFeasibleSet A c

/-- Every polyhedral admissible control set `polyhedralControlSet A c` is convex. -/
theorem convex_polyhedralControlSet {m n_u : ℕ} (A : Matrix (Fin m) (Fin n_u) ℝ)
    (c : Fin m → ℝ) : Convex ℝ (polyhedralControlSet A c) := by
  rw [polyhedralControlSet_eq_qpFeasibleSet]
  exact Optimization.convex_qpFeasibleSet A c

/-- Any control input satisfying strict rowwise inequalities `∀ i, (A *ᵥ u) i < c i` lies in the
interior `interior (polyhedralControlSet A c)`. -/
theorem strict_mem_interior_polyhedralControlSet {m n_u : ℕ} {A : Matrix (Fin m) (Fin n_u) ℝ}
    {c : Fin m → ℝ} {u : Fin n_u → ℝ} (h : ∀ i, (A *ᵥ u) i < c i) :
    u ∈ interior (polyhedralControlSet A c) := by
  refine mem_interior.mpr ⟨⋂ i : Fin m, {v : Fin n_u → ℝ | (A *ᵥ v) i < c i}, ?_, ?_, ?_⟩
  · intro v hv
    rw [mem_polyhedralControlSet_iff, Pi.le_def]
    exact fun i ↦ (mem_iInter.mp hv i).le
  · refine isOpen_iInter_of_finite fun i ↦
      isOpen_lt (f := fun v : Fin n_u → ℝ ↦ (A *ᵥ v) i) ?_ continuous_const
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply (A := fun _ : Fin n_u ↦ ℝ) j)
  · exact mem_iInter.mpr h

/-- Right-hand side `f x + G x *ᵥ u` of the control-affine ODE $\dot{x} = f(x) + G(x) u$. -/
def controlAffineRHS {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    Fin n_x → ℝ :=
  f x + G x *ᵥ u

theorem controlAffineRHS_def {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    controlAffineRHS f G x u = f x + G x *ᵥ u := rfl

@[simp, grind =]
theorem controlAffineRHS_apply {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ)
    (i : Fin n_x) : controlAffineRHS f G x u i = f x i + (G x *ᵥ u) i := rfl

/-- Drift Lie derivative $L_f h(x) = \mathrm{D}h(x)(f(x))$ of a scalar function `h` along `f`. -/
noncomputable def lieDerivDrift {n_x : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) : ℝ :=
  fderiv ℝ h x (f x)

theorem lieDerivDrift_def {n_x : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (h : (Fin n_x → ℝ) → ℝ) : lieDerivDrift f h = fun x ↦ fderiv ℝ h x (f x) := rfl

@[simp, grind =]
theorem lieDerivDrift_apply {n_x : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) : lieDerivDrift f h x = fderiv ℝ h x (f x) := rfl

/-- Control Lie derivative vector $L_G h(x) \in \mathbb{R}^{n_u}$ whose `j`-th entry is the
directional derivative of `h` at `x` along the `j`-th column of `G x`. -/
noncomputable def lieDerivControl {n_x n_u : ℕ}
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (h : (Fin n_x → ℝ) → ℝ)
    (x : Fin n_x → ℝ) : Fin n_u → ℝ :=
  fun j ↦ fderiv ℝ h x (fun i ↦ G x i j)

theorem lieDerivControl_def {n_x n_u : ℕ} (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) :
    lieDerivControl G h x = fun j ↦ fderiv ℝ h x (fun i ↦ G x i j) := rfl

@[simp, grind =]
theorem lieDerivControl_apply {n_x n_u : ℕ} (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) (j : Fin n_u) :
    lieDerivControl G h x j = fderiv ℝ h x (fun i ↦ G x i j) := rfl

/-- Decomposition of the Fréchet derivative of `h` along `controlAffineRHS f G x u` into drift and
control Lie derivatives: `fderiv ℝ h x (f x + G x *ᵥ u) = L_f h(x) + L_G h(x) ⬝ᵥ u`. -/
theorem lieDeriv_controlAffineRHS {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (h : (Fin n_x → ℝ) → ℝ)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    fderiv ℝ h x (controlAffineRHS f G x u) =
      lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u := by
  have hGu : G x *ᵥ u = ∑ j : Fin n_u, u j • (fun i ↦ G x i j) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [controlAffineRHS_def, hGu, map_add, map_sum]
  simp only [lieDerivDrift_apply, lieDerivControl_apply, dotProduct, map_smul, smul_eq_mul,
    mul_comm]

/-- Continuity of `lieDerivDrift f h` at `x₀` when `f` is continuous at `x₀` and `h` is `C^1`. -/
theorem continuousAt_lieDerivDrift {n_x : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {h : (Fin n_x → ℝ) → ℝ} {x₀ : Fin n_x → ℝ} (hf : ContinuousAt f x₀) (hh : ContDiff ℝ 1 h) :
    ContinuousAt (lieDerivDrift f h) x₀ :=
  (hh.continuous_fderiv one_ne_zero).continuousAt.clm_apply hf

/-- Continuity of `lieDerivControl G h` at `x₀` when `G` is continuous at `x₀` and `h` is `C^1`. -/
theorem continuousAt_lieDerivControl {n_x n_u : ℕ}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ} {h : (Fin n_x → ℝ) → ℝ}
    {x₀ : Fin n_x → ℝ} (hG : ContinuousAt G x₀) (hh : ContDiff ℝ 1 h) :
    ContinuousAt (lieDerivControl G h) x₀ := by
  rw [continuousAt_pi]
  intro j
  refine (hh.continuous_fderiv one_ne_zero).continuousAt.clm_apply ?_
  rw [continuousAt_pi]
  intro i
  have hGi : ContinuousAt (fun x ↦ G x i) x₀ := (continuous_apply i).continuousAt.comp hG
  exact (continuous_apply j).continuousAt.comp hGi

/-- Zero-superlevel safe set $\mathcal{C} = \{x \in \mathbb{R}^{n_x} \mid h(x) \ge 0\}$ of a
barrier candidate `h`. -/
def cbfSuperlevelSet {n_x : ℕ} (h : (Fin n_x → ℝ) → ℝ) : Set (Fin n_x → ℝ) :=
  {x | 0 ≤ h x}

theorem cbfSuperlevelSet_def {n_x : ℕ} (h : (Fin n_x → ℝ) → ℝ) :
    cbfSuperlevelSet h = {x | 0 ≤ h x} := rfl

@[simp, grind =]
theorem mem_cbfSuperlevelSet_iff {n_x : ℕ} {h : (Fin n_x → ℝ) → ℝ} {x : Fin n_x → ℝ} :
    x ∈ cbfSuperlevelSet h ↔ 0 ≤ h x := Iff.rfl

/-- The zero-superlevel set `cbfSuperlevelSet h` of a continuous function `h` is closed. -/
theorem isClosed_cbfSuperlevelSet {n_x : ℕ} {h : (Fin n_x → ℝ) → ℝ} (hh : Continuous h) :
    IsClosed (cbfSuperlevelSet h) :=
  isClosed_le continuous_const hh

/-- Extended class-$\mathcal{K}$ comparison function on `ℝ`: continuous on `ℝ`, strictly
increasing on `ℝ`, and vanishing at `0`. -/
def IsExtendedClassK (κ : ℝ → ℝ) : Prop :=
  Continuous κ ∧ StrictMono κ ∧ κ 0 = 0

theorem isExtendedClassK_def (κ : ℝ → ℝ) :
    IsExtendedClassK κ = (Continuous κ ∧ StrictMono κ ∧ κ 0 = 0) := rfl

@[simp, grind =]
theorem isExtendedClassK_iff {κ : ℝ → ℝ} :
    IsExtendedClassK κ ↔ Continuous κ ∧ StrictMono κ ∧ κ 0 = 0 := Iff.rfl

/-- Every extended class-$\mathcal{K}$ function restricts to a class-$\mathcal{K}$ function on
`[0, ∞)`. -/
theorem IsExtendedClassK.isClassK {κ : ℝ → ℝ} (hκ : IsExtendedClassK κ) : ODE.IsClassK κ :=
  ⟨hκ.1.continuousOn, hκ.2.2, hκ.2.1.strictMonoOn (Ici 0)⟩

/-- Positive linear gains `r ↦ κ * r` (`0 < κ`) are extended class-$\mathcal{K}$ functions. -/
theorem isExtendedClassK_linear {κ : ℝ} (hκ : 0 < κ) : IsExtendedClassK (fun r ↦ κ * r) :=
  ⟨continuous_const.mul continuous_id, fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hκ, mul_zero κ⟩

end SystemModel

/-! ## 2. Control Barrier Functions and Linear CBFs -/

section CBFDefs

/-- Control Barrier Function (CBF) for $\dot{x} = f(x) + G(x) u$ with admissible control set `U`:
`h` is continuously differentiable (`C^1`) and admits an extended class-$\mathcal{K}$ function `κ`
such that $\sup_{u \in U} (L_f h(x) + L_G h(x) u + \kappa(h(x))) \ge 0$ for all
`x ∈ cbfSuperlevelSet h`. -/
def IsCBF {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (U : Set (Fin n_u → ℝ))
    (h : (Fin n_x → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ κ : ℝ → ℝ, IsExtendedClassK κ ∧
    ∀ x ∈ cbfSuperlevelSet h,
      0 ≤ sSup ((fun u ↦ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u + κ (h x)) '' U)

theorem isCBF_def {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (U : Set (Fin n_u → ℝ))
    (h : (Fin n_x → ℝ) → ℝ) :
    IsCBF f G U h = (ContDiff ℝ 1 h ∧ ∃ κ : ℝ → ℝ, IsExtendedClassK κ ∧
      ∀ x ∈ cbfSuperlevelSet h,
        0 ≤ sSup ((fun u ↦ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u + κ (h x)) '' U)) :=
  rfl

@[simp, grind =]
theorem isCBF_iff {n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ} {U : Set (Fin n_u → ℝ)}
    {h : (Fin n_x → ℝ) → ℝ} :
    IsCBF f G U h ↔ ContDiff ℝ 1 h ∧ ∃ κ : ℝ → ℝ, IsExtendedClassK κ ∧
      ∀ x ∈ cbfSuperlevelSet h,
        0 ≤ sSup ((fun u ↦ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u + κ (h x)) '' U) :=
  Iff.rfl

/-- Pointwise input existence on a bounded control set `U` implies `Papers.arxiv_2606_07892.IsCBF`
(guarding
`sSup` via boundedness above of continuous affine images of bounded sets in `Fin n_u → ℝ`). -/
theorem isCBF_of_exists_ge {n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ} {U : Set (Fin n_u → ℝ)}
    {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ → ℝ}
    (hU : Bornology.IsBounded U) (hh : ContDiff ℝ 1 h) (hκ : IsExtendedClassK κ)
    (hex : ∀ x ∈ cbfSuperlevelSet h,
      ∃ u ∈ U, 0 ≤ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u + κ (h x)) :
    IsCBF f G U h := by
  refine ⟨hh, κ, hκ, fun x hx ↦ ?_⟩
  obtain ⟨u, hu, hineq⟩ := hex x hx
  obtain ⟨R, hsub⟩ := hU.subset_closedBall (0 : Fin n_u → ℝ)
  let φ : (Fin n_u → ℝ) → ℝ :=
    fun v ↦ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ v + κ (h x)
  have hφ_cont : Continuous φ :=
    (continuous_const.add
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))).add
      continuous_const
  have hbdd : BddAbove (φ '' U) :=
    ((isCompact_closedBall (0 : Fin n_u → ℝ) R).bddAbove_image hφ_cont.continuousOn).mono
      (image_mono hsub)
  exact hineq.trans (le_csSup hbdd (mem_image_of_mem φ hu))

/-- Linear (minimal) CBF predicate with positive constant gain `0 < κ`: `h` is `C^1` and for every
`x ∈ cbfSuperlevelSet h` there exists an admissible input `u ∈ U` satisfying
`-κ * h x ≤ L_f h(x) + L_G h(x) ⬝ᵥ u`. -/
def IsLinearCBF {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (U : Set (Fin n_u → ℝ))
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ ContDiff ℝ 1 h ∧
    ∀ x ∈ cbfSuperlevelSet h,
      ∃ u ∈ U, -κ * h x ≤ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u

theorem isLinearCBF_def {n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (U : Set (Fin n_u → ℝ))
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) :
    IsLinearCBF f G U h κ = (0 < κ ∧ ContDiff ℝ 1 h ∧
      ∀ x ∈ cbfSuperlevelSet h,
        ∃ u ∈ U, -κ * h x ≤ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u) :=
  rfl

@[simp, grind =]
theorem isLinearCBF_iff {n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ} {U : Set (Fin n_u → ℝ)}
    {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ} :
    IsLinearCBF f G U h κ ↔ 0 < κ ∧ ContDiff ℝ 1 h ∧
      ∀ x ∈ cbfSuperlevelSet h,
        ∃ u ∈ U, -κ * h x ≤ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u :=
  Iff.rfl

/-- Every `IsLinearCBF` on a compact admissible input set `U` is a CBF (`IsCBF`). -/
theorem IsLinearCBF.isCBF {n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ} {U : Set (Fin n_u → ℝ)}
    {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ} (hlin : IsLinearCBF f G U h κ) (hU : IsCompact U) :
    IsCBF f G U h := by
  refine isCBF_of_exists_ge hU.isBounded hlin.2.1 (isExtendedClassK_linear hlin.1) fun x hx ↦ ?_
  obtain ⟨u, hu, hineq⟩ := hlin.2.2 x hx
  exact ⟨u, hu, by linarith⟩

end CBFDefs

/-! ## 3. CBF-QP Controller, Continuity under Slater's Condition, and Forward Invariance -/

section CBFQP

/-- Augmented inequality matrix $\begin{bmatrix} -L_G h(x) \\ A \end{bmatrix}$ of the CBF-QP
indexed by `Option (Fin m)`, where `none` encodes the CBF safety row and `some i` encodes the
`i`-th polyhedral input row of `A`. -/
noncomputable def cbfQPAugMatrix {m n_x n_u : ℕ}
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (A : Matrix (Fin m) (Fin n_u) ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) : Matrix (Option (Fin m)) (Fin n_u) ℝ :=
  Matrix.of fun k j ↦
    match k with
    | none => -lieDerivControl G h x j
    | some i => A i j

theorem cbfQPAugMatrix_def {m n_x n_u : ℕ} (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) :
    cbfQPAugMatrix G A h x = Matrix.of fun k j ↦
      match k with
      | none => -lieDerivControl G h x j
      | some i => A i j := rfl

@[simp, grind =]
theorem cbfQPAugMatrix_none {m n_x n_u : ℕ} (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) (j : Fin n_u) :
    cbfQPAugMatrix G A h x none j = -lieDerivControl G h x j := rfl

@[simp, grind =]
theorem cbfQPAugMatrix_some {m n_x n_u : ℕ} (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (A : Matrix (Fin m) (Fin n_u) ℝ) (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ)
    (i : Fin m) (j : Fin n_u) : cbfQPAugMatrix G A h x (some i) j = A i j := rfl

@[simp, grind =]
theorem mulVec_cbfQPAugMatrix_none {m n_x n_u : ℕ}
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (A : Matrix (Fin m) (Fin n_u) ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    (cbfQPAugMatrix G A h x *ᵥ u) none = -(lieDerivControl G h x ⬝ᵥ u) := by
  simp [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]

@[simp, grind =]
theorem mulVec_cbfQPAugMatrix_some {m n_x n_u : ℕ}
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (A : Matrix (Fin m) (Fin n_u) ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (i : Fin m) :
    (cbfQPAugMatrix G A h x *ᵥ u) (some i) = (A *ᵥ u) i := by
  simp [Matrix.mulVec, dotProduct]

/-- Augmented right-hand side vector $\begin{bmatrix} L_f h(x) + \kappa h(x) \\ c \end{bmatrix}$
of the CBF-QP indexed by `Option (Fin m)`. -/
noncomputable def cbfQPAugRhs {m n_x : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (c : Fin m → ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) : Option (Fin m) → ℝ
  | none => lieDerivDrift f h x + κ * h x
  | some i => c i

theorem cbfQPAugRhs_def {m n_x : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (c : Fin m → ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) :
    cbfQPAugRhs f c h κ x = fun k ↦
      match k with
      | none => lieDerivDrift f h x + κ * h x
      | some i => c i := rfl

@[simp, grind =]
theorem cbfQPAugRhs_none {m n_x : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (c : Fin m → ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) :
    cbfQPAugRhs f c h κ x none = lieDerivDrift f h x + κ * h x := rfl

@[simp, grind =]
theorem cbfQPAugRhs_some {m n_x : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ)) (c : Fin m → ℝ)
    (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) (i : Fin m) :
    cbfQPAugRhs f c h κ x (some i) = c i := rfl

/-- Pointwise feasibility predicate for the CBF-QP at state `x`, defined via
`Optimization.IsQPFeasible` on the augmented linear system. -/
def IsCBFQPFeasible {m n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (A : Matrix (Fin m) (Fin n_u) ℝ)
    (c : Fin m → ℝ) (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : Prop :=
  Optimization.IsQPFeasible (cbfQPAugMatrix G A h x) (cbfQPAugRhs f c h κ x) u

theorem isCBFQPFeasible_def {m n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ) (A : Matrix (Fin m) (Fin n_u) ℝ)
    (c : Fin m → ℝ) (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    IsCBFQPFeasible f G A c h κ x u =
      Optimization.IsQPFeasible (cbfQPAugMatrix G A h x) (cbfQPAugRhs f c h κ x) u := rfl

@[simp, grind =]
theorem isCBFQPFeasible_iff {m n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ} {A : Matrix (Fin m) (Fin n_u) ℝ}
    {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ} {x : Fin n_x → ℝ} {u : Fin n_u → ℝ} :
    IsCBFQPFeasible f G A c h κ x u ↔
      u ∈ polyhedralControlSet A c ∧
        -κ * h x ≤ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u := by
  rw [isCBFQPFeasible_def, Optimization.isQPFeasible_iff, Option.forall,
    mulVec_cbfQPAugMatrix_none, cbfQPAugRhs_none, mem_polyhedralControlSet_iff, Pi.le_def]
  simp only [mulVec_cbfQPAugMatrix_some, cbfQPAugRhs_some]
  exact ⟨fun ⟨hcbf, hA⟩ ↦ ⟨hA, by linarith⟩, fun ⟨hA, hcbf⟩ ↦ ⟨by linarith, hA⟩⟩

/-- Global primal optimality predicate for the CBF-QP at state `x` with quadratic weight `H x` and
linear cost `cObj x`, defined via `Optimization.IsQPPrimalOpt`. -/
def IsCBFQPSol {m n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ) (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : Prop :=
  Optimization.IsQPPrimalOpt (H x) (cObj x) (cbfQPAugMatrix G A h x) (cbfQPAugRhs f c h κ x) u

theorem isCBFQPSol_def {m n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ) (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    IsCBFQPSol f G H cObj A c h κ x u =
      Optimization.IsQPPrimalOpt (H x) (cObj x)
        (cbfQPAugMatrix G A h x) (cbfQPAugRhs f c h κ x) u := rfl

@[simp, grind =]
theorem isCBFQPSol_iff {m n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x : Fin n_x → ℝ} {u : Fin n_u → ℝ} :
    IsCBFQPSol f G H cObj A c h κ x u ↔
      IsCBFQPFeasible f G A c h κ x u ∧
        ∀ v, IsCBFQPFeasible f G A c h κ x v →
          Optimization.qpObj (H x) (cObj x) u ≤ Optimization.qpObj (H x) (cObj x) v :=
  Optimization.isQPPrimalOpt_iff

/-- Feasibility projection from `Papers.arxiv_2606_07892.IsCBFQPSol`. -/
theorem IsCBFQPSol.feasible {m n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x : Fin n_x → ℝ} {u : Fin n_u → ℝ} (hu : IsCBFQPSol f G H cObj A c h κ x u) :
    IsCBFQPFeasible f G A c h κ x u := hu.1

/-- Objective optimality projection from `Papers.arxiv_2606_07892.IsCBFQPSol`. -/
theorem IsCBFQPSol.le_of_feasible {m n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x : Fin n_x → ℝ} {u v : Fin n_u → ℝ} (hu : IsCBFQPSol f G H cObj A c h κ x u)
    (hv : IsCBFQPFeasible f G A c h κ x v) :
    Optimization.qpObj (H x) (cObj x) u ≤ Optimization.qpObj (H x) (cObj x) v := hu.2 v hv

/-- Existence and uniqueness of the CBF-QP minimizer at `x` when `H x` is positive definite and the
CBF-QP is feasible at `x`. -/
theorem existsUnique_isCBFQPSol {m n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x : Fin n_x → ℝ} (hH : (H x).PosDef) (hfeas : ∃ u₀, IsCBFQPFeasible f G A c h κ x u₀) :
    ∃! u : Fin n_u → ℝ, IsCBFQPSol f G H cObj A c h κ x u :=
  Optimization.existsUnique_isQPPrimalOpt_of_posDef hH (cObj x)
    (cbfQPAugMatrix G A h x) (cbfQPAugRhs f c h κ x) hfeas

/-- Feedback controller `k(x)` selecting the CBF-QP primal minimizer at state `x`. -/
noncomputable def cbfQPController {m n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ) (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ)
    (x : Fin n_x → ℝ) : Fin n_u → ℝ :=
  Classical.epsilon fun u ↦ IsCBFQPSol f G H cObj A c h κ x u

theorem cbfQPController_def {m n_x n_u : ℕ} (f : (Fin n_x → ℝ) → (Fin n_x → ℝ))
    (G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ)
    (H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ) (cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ) (h : (Fin n_x → ℝ) → ℝ) (κ : ℝ)
    (x : Fin n_x → ℝ) :
    cbfQPController f G H cObj A c h κ x =
      Classical.epsilon fun u ↦ IsCBFQPSol f G H cObj A c h κ x u := rfl

/-- Optimality specification for `Papers.arxiv_2606_07892.cbfQPController` whenever `H x` is
positive definite
and a feasible control input exists at `x`. -/
theorem cbfQPController_spec {m n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x : Fin n_x → ℝ} (hH : (H x).PosDef) (hfeas : ∃ u₀, IsCBFQPFeasible f G A c h κ x u₀) :
    IsCBFQPSol f G H cObj A c h κ x (cbfQPController f G H cObj A c h κ x) :=
  Classical.epsilon_spec (existsUnique_isCBFQPSol (H := H) (cObj := cObj) hH hfeas).exists

/-- Uniqueness characterization: under `(H x).PosDef`, any CBF-QP minimizer `u` at `x` equals
`cbfQPController f G H cObj A c h κ x`. -/
theorem eq_cbfQPController_of_isCBFQPSol {m n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x : Fin n_x → ℝ} {u : Fin n_u → ℝ} (hH : (H x).PosDef)
    (hu : IsCBFQPSol f G H cObj A c h κ x u) :
    u = cbfQPController f G H cObj A c h κ x :=
  Optimization.eq_of_isQPPrimalOpt_of_posDef hH hu (Classical.epsilon_spec ⟨u, hu⟩)

private lemma tendsto_qpObj_seq {n_x n_u : ℕ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {x₀ : Fin n_x → ℝ} {ubar : Fin n_u → ℝ} {xn : ℕ → Fin n_x → ℝ} {un : ℕ → Fin n_u → ℝ}
    (hH : ContinuousAt H x₀) (hcObj : ContinuousAt cObj x₀)
    (hxn : Tendsto xn atTop (𝓝 x₀)) (hun : Tendsto un atTop (𝓝 ubar)) :
    Tendsto (fun n ↦ Optimization.qpObj (H (xn n)) (cObj (xn n)) (un n)) atTop
      (𝓝 (Optimization.qpObj (H x₀) (cObj x₀) ubar)) := by
  simp only [Optimization.qpObj_def, Matrix.mulVec, dotProduct]
  refine Tendsto.add ?_ (tendsto_const_nhds.mul ?_)
  · refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((continuous_apply j).continuousAt.comp hcObj).tendsto.comp hxn).mul
      (((continuous_apply j).continuousAt.tendsto).comp hun)
  · refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    refine (((continuous_apply i).continuousAt.tendsto).comp hun).mul ?_
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hHi : ContinuousAt (fun x ↦ H x i) x₀ := (continuous_apply i).continuousAt.comp hH
    exact (((continuous_apply j).continuousAt.comp hHi).tendsto.comp hxn).mul
      (((continuous_apply j).continuousAt.tendsto).comp hun)

private lemma continuousAt_cbfSlack {n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x₀ : Fin n_x → ℝ} (hf : ContinuousAt f x₀) (hG : ContinuousAt G x₀) (hh : ContDiff ℝ 1 h)
    (u : Fin n_u → ℝ) :
    ContinuousAt (fun x ↦ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u + κ * h x) x₀ := by
  refine ((continuousAt_lieDerivDrift hf hh).add ?_).add
    (continuousAt_const.mul hh.continuous.continuousAt)
  simp only [dotProduct]
  exact tendsto_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).continuousAt.comp (continuousAt_lieDerivControl hG hh)).mul
      continuousAt_const

private lemma tendsto_cbfSlack_seq {n_x n_u : ℕ} {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)}
    {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x₀ : Fin n_x → ℝ} {ubar : Fin n_u → ℝ} {xn : ℕ → Fin n_x → ℝ} {un : ℕ → Fin n_u → ℝ}
    (hf : ContinuousAt f x₀) (hG : ContinuousAt G x₀) (hh : ContDiff ℝ 1 h)
    (hxn : Tendsto xn atTop (𝓝 x₀)) (hun : Tendsto un atTop (𝓝 ubar)) :
    Tendsto
      (fun n ↦ lieDerivDrift f h (xn n) + lieDerivControl G h (xn n) ⬝ᵥ un n + κ * h (xn n))
      atTop (𝓝 (lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ ubar + κ * h x₀)) := by
  refine (((continuousAt_lieDerivDrift hf hh).tendsto.comp hxn).add ?_).add
    (tendsto_const_nhds.mul (hh.continuous.continuousAt.tendsto.comp hxn))
  simp only [dotProduct]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  exact (((continuous_apply j).continuousAt.comp
    (continuousAt_lieDerivControl hG hh)).tendsto.comp hxn).mul
    (((continuous_apply j).continuousAt.tendsto).comp hun)

/-- **Continuity of the CBF-QP controller under Slater's condition.** If the polyhedral control set
`polyhedralControlSet A c` is compact, `f`, `G`, `H`, and `cObj` are continuous at `x₀`, `(H x)` is
positive definite on a neighborhood of `x₀`, `h` is `C^1`, and Slater's strict feasibility
condition holds at `x₀`, then `cbfQPController f G H cObj A c h κ` is continuous at `x₀`. -/
theorem continuousAt_cbfQPController_of_slater {m n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    {x₀ : Fin n_x → ℝ} (hU : IsCompact (polyhedralControlSet A c))
    (hf : ContinuousAt f x₀) (hG : ContinuousAt G x₀)
    (hH : ContinuousAt H x₀) (hH_pos : ∀ᶠ x in 𝓝 x₀, (H x).PosDef)
    (hcObj : ContinuousAt cObj x₀) (hh : ContDiff ℝ 1 h)
    (hslater : ∃ u_s : Fin n_u → ℝ, (∀ i, (A *ᵥ u_s) i < c i) ∧
      -κ * h x₀ < lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ u_s) :
    ContinuousAt (cbfQPController f G H cObj A c h κ) x₀ := by
  let k := cbfQPController f G H cObj A c h κ
  let u₀ := k x₀
  obtain ⟨u_s, hu_s_A, hu_s_cbf⟩ := hslater
  have hu_s_U : u_s ∈ polyhedralControlSet A c := fun i ↦ (hu_s_A i).le
  have hH₀ : (H x₀).PosDef := hH_pos.self_of_nhds
  have hu_s_slack : 0 < lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ u_s + κ * h x₀ := by
    linarith
  have hfeas_near : ∀ᶠ x in 𝓝 x₀, (H x).PosDef ∧ IsCBFQPFeasible f G A c h κ x u_s := by
    refine hH_pos.and ?_
    filter_upwards [(continuousAt_cbfSlack hf hG hh u_s).eventually (Ioi_mem_nhds hu_s_slack)]
      with x hx_pos
    exact isCBFQPFeasible_iff.mpr ⟨hu_s_U, by linarith [mem_Ioi.mp hx_pos]⟩
  have hu₀_sol : IsCBFQPSol f G H cObj A c h κ x₀ u₀ :=
    cbfQPController_spec hH₀ ⟨u_s, isCBFQPFeasible_iff.mpr ⟨hu_s_U, hu_s_cbf.le⟩⟩
  obtain ⟨hu₀_U, hu₀_cbf⟩ := isCBFQPFeasible_iff.mp hu₀_sol.feasible
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro xn hxn
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose φ₁ hφ₁_ge hφ₁_dist using hbad
  have hφ₁_top : Tendsto φ₁ atTop atTop := tendsto_atTop_mono hφ₁_ge tendsto_id
  let yn : ℕ → Fin n_x → ℝ := xn ∘ φ₁
  have hyn : Tendsto yn atTop (𝓝 x₀) := hxn.comp hφ₁_top
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hyn.eventually hfeas_near)
  let zn : ℕ → Fin n_x → ℝ := fun n ↦ yn (n + N₀)
  have hzn : Tendsto zn atTop (𝓝 x₀) := hyn.comp (tendsto_add_atTop_nat N₀)
  have hzn_sol : ∀ n, IsCBFQPSol f G H cObj A c h κ (zn n) (k (zn n)) := fun n ↦ by
    obtain ⟨hHn, hfeas_n⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    exact cbfQPController_spec hHn ⟨u_s, hfeas_n⟩
  have hzn_U : ∀ n, k (zn n) ∈ polyhedralControlSet A c :=
    fun n ↦ (isCBFQPFeasible_iff.mp (hzn_sol n).feasible).1
  obtain ⟨ubar, hubar_U, ψ_idx, hψ_mono, hvn⟩ := hU.tendsto_subseq hzn_U
  let wn : ℕ → Fin n_x → ℝ := zn ∘ ψ_idx
  let vn : ℕ → Fin n_u → ℝ := fun n ↦ k (wn n)
  have hwn : Tendsto wn atTop (𝓝 x₀) := hzn.comp hψ_mono.tendsto_atTop
  have hvn_conv : Tendsto vn atTop (𝓝 ubar) := hvn
  have hubar_dist : ε ≤ dist ubar u₀ :=
    ge_of_tendsto' (hvn_conv.dist tendsto_const_nhds) fun n ↦ hφ₁_dist (ψ_idx n + N₀)
  have hubar_ne : u₀ ≠ ubar := fun heq ↦ by
    rw [heq, dist_self] at hubar_dist
    linarith
  have hubar_slack : 0 ≤ lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ ubar + κ * h x₀ := by
    refine ge_of_tendsto' (tendsto_cbfSlack_seq hf hG hh hwn hvn_conv) fun n ↦ ?_
    dsimp only [wn, vn, Function.comp_apply]
    linarith [(isCBFQPFeasible_iff.mp (hzn_sol (ψ_idx n)).feasible).2]
  have hubar_feas : IsCBFQPFeasible f G A c h κ x₀ ubar :=
    isCBFQPFeasible_iff.mpr ⟨hubar_U, by linarith⟩
  have hle_combo : ∀ θ ∈ Ioc (0 : ℝ) 1,
      Optimization.qpObj (H x₀) (cObj x₀) ubar ≤
        Optimization.qpObj (H x₀) (cObj x₀) ((1 - θ) • u₀ + θ • u_s) := by
    intro θ ⟨hθ_pos, hθ_le⟩
    let wθ : Fin n_u → ℝ := (1 - θ) • u₀ + θ • u_s
    have hwθ_U : wθ ∈ polyhedralControlSet A c :=
      convex_polyhedralControlSet A c hu₀_U hu_s_U
        (sub_nonneg.mpr hθ_le) hθ_pos.le (sub_add_cancel 1 θ)
    have hwθ_slack : 0 < lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ wθ + κ * h x₀ := by
      have hdot : lieDerivControl G h x₀ ⬝ᵥ wθ =
          (1 - θ) * (lieDerivControl G h x₀ ⬝ᵥ u₀) +
            θ * (lieDerivControl G h x₀ ⬝ᵥ u_s) := by
        simp only [wθ, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hu₀_nn : 0 ≤ lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ u₀ + κ * h x₀ := by
        linarith
      have hcomb : lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ wθ + κ * h x₀ =
          (1 - θ) * (lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ u₀ + κ * h x₀) +
            θ * (lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ u_s + κ * h x₀) := by
        rw [hdot]; ring
      rw [hcomb]
      have h1 : 0 ≤ (1 - θ) * (lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ u₀ + κ * h x₀) :=
        mul_nonneg (sub_nonneg.mpr hθ_le) hu₀_nn
      have h2 : 0 < θ * (lieDerivDrift f h x₀ + lieDerivControl G h x₀ ⬝ᵥ u_s + κ * h x₀) :=
        mul_pos hθ_pos hu_s_slack
      linarith
    have hwθ_ev : ∀ᶠ n in atTop,
        Optimization.qpObj (H (wn n)) (cObj (wn n)) (vn n) ≤
          Optimization.qpObj (H (wn n)) (cObj (wn n)) wθ := by
      filter_upwards [hwn.eventually
        ((continuousAt_cbfSlack hf hG hh wθ).eventually (Ioi_mem_nhds hwθ_slack))] with n hn_pos
      have hn_slack : 0 < lieDerivDrift f h (zn (ψ_idx n)) +
          lieDerivControl G h (zn (ψ_idx n)) ⬝ᵥ wθ + κ * h (zn (ψ_idx n)) := mem_Ioi.mp hn_pos
      exact (hzn_sol (ψ_idx n)).le_of_feasible
        (isCBFQPFeasible_iff.mpr ⟨hwθ_U, by linarith⟩)
    exact le_of_tendsto_of_tendsto
      (tendsto_qpObj_seq hH hcObj hwn hvn_conv)
      (tendsto_qpObj_seq hH hcObj hwn tendsto_const_nhds) hwθ_ev
  let θn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hθn_mem : ∀ n, θn n ∈ Ioc (0 : ℝ) 1 := fun n ↦ by
    have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by positivity, div_le_one_of_le₀ hden (by positivity)⟩
  have hθn_zero : Tendsto θn atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_def, θn]
      push_cast
      ring
  have hwθn_conv : Tendsto (fun n ↦ (1 - θn n) • u₀ + θn n • u_s) atTop (𝓝 u₀) := by
    have hlim : Tendsto (fun n ↦ (1 - θn n) • u₀ + θn n • u_s) atTop
        (𝓝 (((1 : ℝ) - 0) • u₀ + (0 : ℝ) • u_s)) :=
      ((tendsto_const_nhds.sub hθn_zero).smul tendsto_const_nhds).add
        (hθn_zero.smul tendsto_const_nhds)
    simpa using hlim
  have hubar_le_u₀ :
      Optimization.qpObj (H x₀) (cObj x₀) ubar ≤ Optimization.qpObj (H x₀) (cObj x₀) u₀ :=
    ge_of_tendsto'
      ((Optimization.continuous_qpObj (H x₀) (cObj x₀)).continuousAt.tendsto.comp hwθn_conv)
      fun n ↦ hle_combo (θn n) (hθn_mem n)
  linarith [Optimization.qpObj_lt_of_isQPPrimalOpt_of_posDef hH₀ hu₀_sol hubar_feas hubar_ne]

/-- **Right-endpoint exponential barrier lower bound on `[a, b]`.** For `a ≤ b`, a `C^1` function
`h`, and a curve `x` continuous on `[a, b]` satisfying $\dot{x}(t) = f(x(t)) + G(x(t)) u(t)$ and
$-\kappa h(x(t)) \le L_f h(x(t)) + L_G h(x(t)) \cdot u(t)$ on `(a, b)`, we have
`h (x a) * exp (-κ * (b - a)) ≤ h (x b)` (without any sign restriction on `κ : ℝ`). -/
theorem mul_exp_neg_le_of_cbf_constraint {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {h : (Fin n_x → ℝ) → ℝ} {κ a b : ℝ} {x : ℝ → Fin n_x → ℝ} {u : ℝ → Fin n_u → ℝ}
    (hab : a ≤ b) (hh : ContDiff ℝ 1 h) (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (controlAffineRHS f G (x t) (u t)) t)
    (hcbf : ∀ t ∈ Ioo a b,
      -κ * h (x t) ≤ lieDerivDrift f h (x t) + lieDerivControl G h (x t) ⬝ᵥ u t) :
    h (x a) * Real.exp (-κ * (b - a)) ≤ h (x b) := by
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab
    (f := fun s ↦ h (x s))
    (f' := fun s ↦ lieDerivDrift f h (x s) + lieDerivControl G h (x s) ⬝ᵥ u s)
    (q := fun _ ↦ κ)
    (hh.continuous.comp_continuousOn hx_cont) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ by
      have hd := ((hh.differentiable one_ne_zero (x s)).hasFDerivAt).comp_hasDerivAt s
        (hx_deriv s hs)
      rwa [lieDeriv_controlAffineRHS] at hd)
    (fun s hs ↦ by linarith [hcbf s hs])
  have hint : -(∫ _s in a..b, κ) = -κ * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rwa [hint] at hcomp

/-- **Interval exponential barrier lower bound across `[a, b]`.** Along any curve `x` continuous on
`[a, b]` and satisfying $\dot{x}(t) = f(x(t)) + G(x(t)) u(t)$ and
$-\kappa h(x(t)) \le L_f h(x(t)) + L_G h(x(t)) \cdot u(t)$ on `(a, b)`, a `C^1` function `h`
satisfies `h (x a) * exp (-κ * (t - a)) ≤ h (x t)` for all `t ∈ [a, b]`. -/
theorem mul_exp_neg_le_on_Icc_of_cbf_constraint {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {h : (Fin n_x → ℝ) → ℝ} {κ a b : ℝ} {x : ℝ → Fin n_x → ℝ} {u : ℝ → Fin n_u → ℝ}
    (hh : ContDiff ℝ 1 h) (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (controlAffineRHS f G (x t) (u t)) t)
    (hcbf : ∀ t ∈ Ioo a b,
      -κ * h (x t) ≤ lieDerivDrift f h (x t) + lieDerivControl G h (x t) ⬝ᵥ u t) :
    ∀ t ∈ Icc a b, h (x a) * Real.exp (-κ * (t - a)) ≤ h (x t) := by
  intro t ht
  exact mul_exp_neg_le_of_cbf_constraint ht.1 hh (hx_cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (fun s hs ↦ hcbf s ⟨hs.1, hs.2.trans_le ht.2⟩)

/-- **Right-endpoint zero-superlevel invariance on `[a, b]`.** If `a ≤ b`, `h` is `C^1`, `x` is
continuous on `[a, b]` with $\dot{x}(t) = f(x(t)) + G(x(t)) u(t)$ and
$-\kappa h(x(t)) \le L_f h(x(t)) + L_G h(x(t)) \cdot u(t)$ on `(a, b)`, and `0 ≤ h (x a)`, then
`x b ∈ cbfSuperlevelSet h`. -/
theorem mem_cbfSuperlevelSet_right_of_cbf_constraint {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {h : (Fin n_x → ℝ) → ℝ} {κ a b : ℝ} {x : ℝ → Fin n_x → ℝ} {u : ℝ → Fin n_u → ℝ}
    (hab : a ≤ b) (hh : ContDiff ℝ 1 h) (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (controlAffineRHS f G (x t) (u t)) t)
    (h0 : 0 ≤ h (x a))
    (hcbf : ∀ t ∈ Ioo a b,
      -κ * h (x t) ≤ lieDerivDrift f h (x t) + lieDerivControl G h (x t) ⬝ᵥ u t) :
    x b ∈ cbfSuperlevelSet h :=
  mem_cbfSuperlevelSet_iff.mpr <| (mul_nonneg h0 (Real.exp_pos _).le).trans
    (mul_exp_neg_le_of_cbf_constraint hab hh hx_cont hx_deriv hcbf)

/-- **Interval zero-superlevel invariance under the linear CBF inequality.** If `h` is `C^1`, `x`
is continuous on `[a, b]` with $\dot{x}(t) = f(x(t)) + G(x(t)) u(t)$ and
$-\kappa h(x(t)) \le L_f h(x(t)) + L_G h(x(t)) \cdot u(t)$ on `(a, b)`, and `0 ≤ h (x a)`, then
`x t ∈ cbfSuperlevelSet h` for all `t ∈ [a, b]`. -/
theorem mem_cbfSuperlevelSet_on_Icc_of_cbf_constraint {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {h : (Fin n_x → ℝ) → ℝ} {κ a b : ℝ} {x : ℝ → Fin n_x → ℝ} {u : ℝ → Fin n_u → ℝ}
    (hh : ContDiff ℝ 1 h) (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (controlAffineRHS f G (x t) (u t)) t)
    (h0 : 0 ≤ h (x a))
    (hcbf : ∀ t ∈ Ioo a b,
      -κ * h (x t) ≤ lieDerivDrift f h (x t) + lieDerivControl G h (x t) ⬝ᵥ u t) :
    ∀ t ∈ Icc a b, x t ∈ cbfSuperlevelSet h := fun t ht ↦
  mem_cbfSuperlevelSet_iff.mpr <| (mul_nonneg h0 (Real.exp_pos _).le).trans
    (mul_exp_neg_le_on_Icc_of_cbf_constraint hh hx_cont hx_deriv hcbf t ht)

/-- **Global forward invariance of `cbfSuperlevelSet h` on `X`** for any feedback controller `k`
satisfying the linear CBF constraint across `X`. -/
theorem isForwardInvariantOn_cbfSuperlevelSet_of_cbf_constraint {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {k : (Fin n_x → ℝ) → (Fin n_u → ℝ)} {X : Set (Fin n_x → ℝ)} {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ}
    (hh : ContDiff ℝ 1 h)
    (hcbf : ∀ x ∈ X, -κ * h x ≤ lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ k x) :
    ODE.IsForwardInvariantOn (fun x ↦ controlAffineRHS f G x (k x)) X (cbfSuperlevelSet h) := by
  rw [ODE.isForwardInvariantOn_iff]
  intro x₀ hx₀ x hx t ht
  exact mem_cbfSuperlevelSet_right_of_cbf_constraint (u := fun s ↦ k (x s)) ht hh
    (hx.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx.hasDerivAt hs.1)
    (hx.apply_zero ▸ mem_cbfSuperlevelSet_iff.mp hx₀)
    (fun s hs ↦ hcbf (x s) (hx.mem_domain hs.1.le))

/-- **Global forward invariance of `cbfSuperlevelSet h` under `cbfQPController`** whenever `H` is
positive definite and the CBF-QP is feasible across `X`. -/
theorem isForwardInvariant_cbfSuperlevelSet_of_cbfQP {m n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_x → ℝ)} {G : (Fin n_x → ℝ) → Matrix (Fin n_x) (Fin n_u) ℝ}
    {H : (Fin n_x → ℝ) → Matrix (Fin n_u) (Fin n_u) ℝ} {cObj : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {X : Set (Fin n_x → ℝ)}
    {h : (Fin n_x → ℝ) → ℝ} {κ : ℝ} (hh : ContDiff ℝ 1 h) (hH : ∀ x ∈ X, (H x).PosDef)
    (hfeas : ∀ x ∈ X, ∃ u, IsCBFQPFeasible f G A c h κ x u) :
    ODE.IsForwardInvariantOn
      (fun x ↦ controlAffineRHS f G x (cbfQPController f G H cObj A c h κ x))
      X (cbfSuperlevelSet h) :=
  isForwardInvariantOn_cbfSuperlevelSet_of_cbf_constraint hh fun x hx ↦
    (isCBFQPFeasible_iff.mp
      (cbfQPController_spec (H := H) (cObj := cObj) (hH x hx) (hfeas x hx)).feasible).2

end CBFQP

/-! ## 4. Farkas' Lemma and Squared-Variable Alternative -/

section Farkas

/-- **Farkas' Lemma (empty-set certificate form).** A real linear inequality system `Λ *ᵥ x ≤ ξ`
is feasible if and only if `{z : Fin m → ℝ | 0 ≤ z ∧ Λᵀ *ᵥ z = 0 ∧ ξ ⬝ᵥ z = -1}` is empty. -/
theorem farkas_le_iff_empty {m n : ℕ} (Λ : Matrix (Fin m) (Fin n) ℝ) (ξ : Fin m → ℝ) :
    (∃ x : Fin n → ℝ, Λ *ᵥ x ≤ ξ) ↔
      {z : Fin m → ℝ | 0 ≤ z ∧ Λᵀ *ᵥ z = 0 ∧ ξ ⬝ᵥ z = -1} = ∅ := by
  rw [Λ.exists_mulVec_le_iff_not_exists_dual ξ, eq_empty_iff_forall_notMem]
  constructor
  · intro hno z ⟨hz0, hΛz, hξz⟩
    refine hno ⟨z, hz0, hΛz, ?_⟩
    rw [dotProduct_comm, hξz]
    norm_num
  · rintro hno ⟨w, hw0, hΛw, hwξ⟩
    let t : ℝ := -(w ⬝ᵥ ξ)
    have ht_pos : 0 < t := neg_pos.mpr hwξ
    refine hno (t⁻¹ • w) ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hw0 i), ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hΛw, smul_zero]
    · rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      have hval : w ⬝ᵥ ξ = -t := by simp [t]
      rw [hval, mul_neg, inv_mul_cancel₀ ht_pos.ne']

/-- **Squared-variable Farkas' Lemma.** A real linear inequality system `Λ *ᵥ x ≤ ξ` is feasible
if and only if `{y : Fin m → ℝ | Λᵀ *ᵥ (fun i ↦ (y i) ^ 2) = 0 ∧ ξ ⬝ᵥ (fun i ↦ (y i) ^ 2) = -1}`
is empty. -/
theorem farkas_le_iff_sq_empty {m n : ℕ} (Λ : Matrix (Fin m) (Fin n) ℝ) (ξ : Fin m → ℝ) :
    (∃ x : Fin n → ℝ, Λ *ᵥ x ≤ ξ) ↔
      {y : Fin m → ℝ | Λᵀ *ᵥ (fun i ↦ (y i) ^ 2) = 0 ∧ ξ ⬝ᵥ (fun i ↦ (y i) ^ 2) = -1} = ∅ := by
  rw [farkas_le_iff_empty Λ ξ, eq_empty_iff_forall_notMem, eq_empty_iff_forall_notMem]
  constructor
  · intro hno y ⟨hΛy, hξy⟩
    exact hno (fun i ↦ (y i) ^ 2) ⟨fun i ↦ sq_nonneg (y i), hΛy, hξy⟩
  · intro hno z ⟨hz0, hΛz, hξz⟩
    have hsq : (fun i ↦ (Real.sqrt (z i)) ^ 2) = z := funext fun i ↦ Real.sq_sqrt (hz0 i)
    refine hno (fun i ↦ Real.sqrt (z i)) ?_
    change Λᵀ *ᵥ (fun i ↦ (Real.sqrt (z i)) ^ 2) = 0 ∧
      ξ ⬝ᵥ (fun i ↦ (Real.sqrt (z i)) ^ 2) = -1
    rw [hsq]
    exact ⟨hΛz, hξz⟩

end Farkas

/-! ## 5. Sum-of-Squares Emptiness Certificates, Erratum Counterexample, and Planar Witness -/

section SOSEmptiness

private lemma eval_nonneg_of_isSumSq {σ : Type*} (x : σ → ℝ) {p : MvPolynomial σ ℝ}
    (hp : IsSumSq p) : 0 ≤ MvPolynomial.eval x p := by
  induction hp with
  | zero => simp
  | sq_add a _ ih =>
    simp only [map_add, map_mul]
    nlinarith [sq_nonneg (MvPolynomial.eval x a)]

/-- **Sum-of-squares semialgebraic emptiness certificate (general finite index types).** Given
equality polynomials `φ : ιEq → MvPolynomial σ ℝ`, inequality polynomials
`ψ : ιIneq → MvPolynomial σ ℝ`, unconstrained polynomial multipliers `q : ιEq → MvPolynomial σ ℝ`,
and sum-of-squares multipliers `s : ιIneq → MvPolynomial σ ℝ`, if
`-1 - ∑ i, q i * φ i - ∑ j, s j * ψ j` is a sum of squares, then
`{x : σ → ℝ | (∀ i, eval x (φ i) = 0) ∧ (∀ j, 0 ≤ eval x (ψ j))} = ∅`. -/
theorem empty_of_sos_certificate_general {σ ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    {φ : ιEq → MvPolynomial σ ℝ} {ψ : ιIneq → MvPolynomial σ ℝ}
    {q : ιEq → MvPolynomial σ ℝ} {s : ιIneq → MvPolynomial σ ℝ}
    (hs : ∀ j, IsSumSq (s j))
    (hsos : IsSumSq (-1 - ∑ i, q i * φ i - ∑ j, s j * ψ j)) :
    {x : σ → ℝ | (∀ i, MvPolynomial.eval x (φ i) = 0) ∧
      (∀ j, 0 ≤ MvPolynomial.eval x (ψ j))} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hφ, hψ⟩
  have hcert : 0 ≤ MvPolynomial.eval x (-1 - ∑ i, q i * φ i - ∑ j, s j * ψ j) :=
    eval_nonneg_of_isSumSq x hsos
  simp only [map_sub, map_neg, map_one, map_sum, map_mul] at hcert
  have hsum_eq : ∑ i, MvPolynomial.eval x (q i) * MvPolynomial.eval x (φ i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hφ i, mul_zero]
  have hsum_ineq : 0 ≤ ∑ j, MvPolynomial.eval x (s j) * MvPolynomial.eval x (ψ j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (eval_nonneg_of_isSumSq x (hs j)) (hψ j)
  linarith

/-- **Sum-of-squares semialgebraic emptiness certificate on `Fin n → ℝ`.** With unconstrained
polynomial multipliers `q : Fin N → MvPolynomial (Fin n) ℝ` on equalities `φ i = 0` and
sum-of-squares multipliers `s : Fin M → MvPolynomial (Fin n) ℝ` on inequalities `0 ≤ ψ j`, if
`-1 - ∑ i, q i * φ i - ∑ j, s j * ψ j` is a sum of squares in `MvPolynomial (Fin n) ℝ`, then
`{x : Fin n → ℝ | (∀ i, eval x (φ i) = 0) ∧ (∀ j, 0 ≤ eval x (ψ j))} = ∅`. -/
theorem empty_of_sos_certificate {n N M : ℕ}
    {φ : Fin N → MvPolynomial (Fin n) ℝ} {ψ : Fin M → MvPolynomial (Fin n) ℝ}
    {q : Fin N → MvPolynomial (Fin n) ℝ} {s : Fin M → MvPolynomial (Fin n) ℝ}
    (hs : ∀ j, IsSumSq (s j))
    (hsos : IsSumSq (-1 - ∑ i, q i * φ i - ∑ j, s j * ψ j)) :
    {x : Fin n → ℝ | (∀ i, MvPolynomial.eval x (φ i) = 0) ∧
      (∀ j, 0 ≤ MvPolynomial.eval x (ψ j))} = ∅ :=
  empty_of_sos_certificate_general hs hsos

/-- **Counterexample to the swapped SOS multiplier condition.** For `n = 2`, `N = 1`, `M = 1`,
choosing `φ 0 = X 0`, `ψ 0 = 1 + X 1 ^ 2`, `s 0 = 0` (which is a sum of squares), and `q 0 = -1`
(an unconstrained polynomial) makes `-1 - ∑ i, s i * φ i - ∑ j, q j * ψ j = X 1 ^ 2` a sum of
squares in `MvPolynomial (Fin 2) ℝ`, yet `(0, 1)` belongs to
`{x : Fin 2 → ℝ | (∀ i, eval x (φ i) = 0) ∧ (∀ j, 0 ≤ eval x (ψ j))}`, so the set is nonempty. -/
theorem lemma_empty_verif_swapped_counterexample :
    ∃ (φ : Fin 1 → MvPolynomial (Fin 2) ℝ) (ψ : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (s : Fin 1 → MvPolynomial (Fin 2) ℝ) (q : Fin 1 → MvPolynomial (Fin 2) ℝ),
      (∀ i, IsSumSq (s i)) ∧
      IsSumSq (-1 - ∑ i, s i * φ i - ∑ j, q j * ψ j) ∧
      {x : Fin 2 → ℝ | (∀ i, MvPolynomial.eval x (φ i) = 0) ∧
        (∀ j, 0 ≤ MvPolynomial.eval x (ψ j))} ≠ ∅ := by
  refine ⟨fun _ ↦ MvPolynomial.X 0, fun _ ↦ 1 + MvPolynomial.X 1 ^ 2,
    fun _ ↦ 0, fun _ ↦ -1, fun _ ↦ IsSumSq.zero, ?_, ?_⟩
  · have hpoly :
        (-1 - ∑ i : Fin 1, (0 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0 -
          ∑ j : Fin 1, (-1 : MvPolynomial (Fin 2) ℝ) * (1 + MvPolynomial.X 1 ^ 2)) =
          MvPolynomial.X 1 * MvPolynomial.X 1 := by
      simp only [Fin.sum_univ_one]
      ring
    rw [hpoly]
    exact IsSumSq.mul_self (MvPolynomial.X 1)
  · refine Nonempty.ne_empty ⟨fun k ↦ if k = 0 then 0 else 1, ?_, ?_⟩
    · intro i; simp
    · intro j; simp

/-- Non-degenerate two-dimensional polynomial CBF-QP sanity witness (`n_x = 2`, `n_u = 2`,
`m = 4`): for planar single-integrator dynamics on the compact box `[-1, 1]^2` and open state
domain `X = {x | x_0^2 + x_1^2 < 2}` containing the closed unit disk `h(x) = 1 - x_0^2 - x_1^2 ≥ 0`,
`h` is both a linear CBF and a CBF, Slater's condition holds at every `x ∈ X`, and
`cbfQPController` is continuous on `X` and renders `cbfSuperlevelSet h` forward invariant on `X`. -/
theorem exists_planar_unitDisk_cbfQP_slater_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (c : Fin 4 → ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (X : Set (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → ℝ),
      IsCompact (polyhedralControlSet A c) ∧
      IsOpen X ∧ (cbfSuperlevelSet h).Nonempty ∧ cbfSuperlevelSet h ⊆ X ∧
      IsLinearCBF f G (polyhedralControlSet A c) h 1 ∧
      IsCBF f G (polyhedralControlSet A c) h ∧
      (∀ x₀ ∈ X, ContinuousAt (cbfQPController f G H cObj A c h 1) x₀) ∧
      ODE.IsForwardInvariantOn
        (fun x ↦ controlAffineRHS f G x (cbfQPController f G H cObj A c h 1 x))
        X (cbfSuperlevelSet h) := by
  let A : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 0 then -1
      else if i = 2 ∧ j = 1 then 1
      else if i = 3 ∧ j = 1 then -1
      else 0
  let c : Fin 4 → ℝ := fun _ ↦ 1
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let cObj : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
  let X : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 < 2}
  let h : (Fin 2 → ℝ) → ℝ := fun x ↦ 1 - x 0 ^ 2 - x 1 ^ 2
  have hbox : polyhedralControlSet A c = Icc (-1 : Fin 2 → ℝ) 1 := by
    ext u
    rw [mem_polyhedralControlSet_iff, mem_Icc]
    simp_rw [Pi.le_def]
    simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, c, Matrix.of_apply, Pi.neg_apply,
      Pi.one_apply]
    norm_num
    refine ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hU_compact : IsCompact (polyhedralControlSet A c) := hbox ▸ isCompact_Icc
  have hX_open : IsOpen X :=
    isOpen_lt (((continuous_apply (0 : Fin 2)).pow 2).add ((continuous_apply (1 : Fin 2)).pow 2))
      continuous_const
  have hsub_X : cbfSuperlevelSet h ⊆ X := fun x hx ↦ by
    have hx0 : 0 ≤ 1 - x 0 ^ 2 - x 1 ^ 2 := mem_cbfSuperlevelSet_iff.mp hx
    change x 0 ^ 2 + x 1 ^ 2 < 2
    linarith
  have hh_diff : ContDiff ℝ 1 h := by
    change ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ (1 - x 0 ^ 2) - x 1 ^ 2)
    exact (contDiff_const.sub ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2)).sub
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)
  have hfderiv_h : ∀ (x v : Fin 2 → ℝ),
      fderiv ℝ h x v = -(2 * x 0 * v 0) - 2 * x 1 * v 1 := by
    intro x v
    have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
      simpa [sq] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        (x := x)).pow 2
    have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
        ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
      simpa [sq] using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
        (x := x)).pow 2
    have hd : HasFDerivAt h
        (((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) -
          (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) -
          (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub hd0).sub hd1
    rw [hd.fderiv]
    simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hslater_X : ∀ x ∈ X, ∃ u_s : Fin 2 → ℝ,
      (∀ i, (A *ᵥ u_s) i < c i) ∧
        -(1 : ℝ) * h x < lieDerivDrift f h x + lieDerivControl G h x ⬝ᵥ u_s := by
    intro x hxX
    have hx_lt : x 0 ^ 2 + x 1 ^ 2 < 2 := hxX
    let u_s : Fin 2 → ℝ := -(1 / 2 : ℝ) • x
    refine ⟨u_s, ?_, ?_⟩
    · have hx0_lt : x 0 < 2 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
      have hx0_gt : -2 < x 0 := by nlinarith [sq_nonneg (x 0 + 2), sq_nonneg (x 1)]
      have hx1_lt : x 1 < 2 := by nlinarith [sq_nonneg (x 1 - 2), sq_nonneg (x 0)]
      have hx1_gt : -2 < x 1 := by nlinarith [sq_nonneg (x 1 + 2), sq_nonneg (x 0)]
      simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, c, Matrix.of_apply, u_s,
        Pi.smul_apply, smul_eq_mul]
      norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hdrift : lieDerivDrift f h x = 0 := by simp [lieDerivDrift_apply, f]
      have hctrl0 : lieDerivControl G h x 0 = -(2 * x 0) := by
        rw [lieDerivControl_apply, hfderiv_h]; simp [G]
      have hctrl1 : lieDerivControl G h x 1 = -(2 * x 1) := by
        rw [lieDerivControl_apply, hfderiv_h]; simp [G]
      rw [hdrift]
      simp only [dotProduct, Fin.sum_univ_two, hctrl0, hctrl1, u_s, Pi.smul_apply,
        smul_eq_mul, h]
      linarith
  have hlin : IsLinearCBF f G (polyhedralControlSet A c) h 1 := by
    refine ⟨one_pos, hh_diff, fun x hx ↦ ?_⟩
    obtain ⟨u_s, huA, hucbf⟩ := hslater_X x (hsub_X hx)
    exact ⟨u_s, fun i ↦ (huA i).le, hucbf.le⟩
  have hH_pd : Matrix.PosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun v hv ↦ ?_
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg (v 1))
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (v 0)) (mul_self_pos.mpr h1)
  refine ⟨A, c, f, G, H, cObj, X, h, hU_compact, hX_open, ⟨0, by simp [h]⟩, hsub_X, hlin,
    hlin.isCBF hU_compact,
    fun x₀ hx₀ ↦ continuousAt_cbfQPController_of_slater hU_compact continuousAt_const
      continuousAt_const continuousAt_const (Eventually.of_forall fun _ ↦ hH_pd)
      continuousAt_const hh_diff (hslater_X x₀ hx₀),
    isForwardInvariant_cbfSuperlevelSet_of_cbfQP hh_diff (fun _ _ ↦ hH_pd) fun x hx ↦ ?_⟩
  obtain ⟨u_s, huA, hucbf⟩ := hslater_X x hx
  exact ⟨u_s, isCBFQPFeasible_iff.mpr ⟨fun i ↦ (huA i).le, hucbf.le⟩⟩

end SOSEmptiness

end Papers.arxiv_2606_07892

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_17477.CayleyAndSpectral

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Continuous Landau–Lifshitz–Gilbert Equations and Box Dirichlet Energy Laws

This module formalizes the continuous Landau–Lifshitz–Gilbert (LLG) equation in arbitrary finite
spatial dimension (`arXiv:2603.17477v1`), its pointwise length-preservation and orthogonality laws,
Green's first identity and Dirichlet energy conservation/dissipation on rectangular boxes in
dimension `n + 1`, and the unforced non-constant 1D periodic spin-wave solution, all proved under
standard Lean axioms. The damped spin-wave solution and Section 4 forced exact benchmarks and
initial magnetization profiles live in `Papers.arxiv_2603_17477.ExactBenchmarks`.

## Main declarations

* `Papers.arxiv_2603_17477.llgRHS`, `Papers.arxiv_2603_17477.IsLLGSolutionOn`,
  `Papers.arxiv_2603_17477.IsUndampedLLGSolutionOn`,
  `Papers.arxiv_2603_17477.IsForcedLLGSolutionOn`:
  continuous LLG right-hand side and solution predicates on finite-dimensional real inner product
  domains, pointwise orthogonality (`inner_llgRHS_self`, `inner_undamped_deriv_laplacian_eq_zero`,
  `inner_llgRHS_laplacian`), and exact Euclidean norm conservation (`norm_eq_of_isLLGSolutionOn`).
* `Papers.arxiv_2603_17477.gradFrobeniusInner`,
  `Papers.arxiv_2603_17477.dirichletEnergyBox`,
  `Papers.arxiv_2603_17477.SatisfiesHomogeneousNeumannBox`,
  `Papers.arxiv_2603_17477.SatisfiesPeriodicFluxBox`,
  `Papers.arxiv_2603_17477.integral_inner_laplacian_box`:
  Frobenius gradient inner product, Dirichlet exchange energy on rectangular boxes, homogeneous
  Neumann and periodic flux boundary conditions, Green's first identity via the Bochner divergence
  theorem, Dirichlet energy conservation for undamped flows
  (`dirichletEnergyBox_conserved_of_neumann`, `dirichletEnergyBox_conserved_of_periodic`), and
  monotone energy dissipation for nonnegative Gilbert damping
  (`antitone_dirichletEnergyBox_llg_neumann`, `antitone_dirichletEnergyBox_llg_periodic`).
* `Papers.arxiv_2603_17477.unitIntervalBox1D`, `Papers.arxiv_2603_17477.unitCubeBox3D`,
  `Papers.arxiv_2603_17477.spinWaveMag1D`, `Papers.arxiv_2603_17477.spinWaveMagBox1D`,
  `Papers.arxiv_2603_17477.isUndampedLLGSolutionOn_spinWaveMag1D`,
  `Papers.arxiv_2603_17477.isLLGSolutionOn_spinWaveMag1D`,
  `Papers.arxiv_2603_17477.dirichletEnergyBox_conserved_spinWaveMagBox1D`:
  canonical 1D and 3D unit boxes and the non-constant smooth 1D periodic spin-wave solution
  witnessing joint consistency of undamped LLG dynamics and Dirichlet energy conservation.

## Source correspondence

* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`):
  * Section 2 (`\label{eq-5}`, lines 166–180): continuous damped LLG
    equation and homogeneous Neumann boundary condition on bounded spatial domains.
  * Section 2 (`\label{eq-alpha-0}`, lines 241–268): undamped LLG equation,
    pointwise norm preservation, orthogonality of time derivative to the Laplacian, and Dirichlet
    energy conservation via integration by parts.
  * Section 4: unforced 1D periodic spin-wave exact solution (`spinWaveMag1D`,
    `spinWaveMagBox1D`); the damped spin-wave solution, forced exact benchmarks, and initial
    magnetization profiles are placed in `Papers.arxiv_2603_17477.ExactBenchmarks`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17477

open scoped InnerProductSpace ContDiff

/-! ### Part 1: Continuous LLG Governing Equations & Pointwise Structure Preservation -/

section ContinuousLLG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Right-hand side `-m(x) × Δm(x) - α m(x) × (m(x) × Δm(x))` of the continuous
Landau–Lifshitz–Gilbert equation with Gilbert damping parameter `α`. -/
noncomputable def llgRHS (α : ℝ) (u : E → MagVec) (x : E) : MagVec :=
  -magCross (u x) ((Laplacian.laplacian u) x) -
    α • magCross (u x) (magCross (u x) ((Laplacian.laplacian u) x))

/-- Unfolds `llgRHS` to its gyromagnetic precession and Gilbert damping terms. -/
theorem llgRHS_def (α : ℝ) (u : E → MagVec) (x : E) :
    llgRHS α u x = -magCross (u x) ((Laplacian.laplacian u) x) -
      α • magCross (u x) (magCross (u x) ((Laplacian.laplacian u) x)) := rfl

/-- At zero damping `α = 0`, `llgRHS` reduces to the pure gyromagnetic precession term. -/
@[simp, grind =] theorem llgRHS_zero_alpha (u : E → MagVec) (x : E) :
    llgRHS 0 u x = -magCross (u x) ((Laplacian.laplacian u) x) := by simp [llgRHS]

/-- Pointwise classical solution predicate for the continuous LLG equation with damping `α` on a
spatial domain `Ω`. -/
def IsLLGSolutionOn (α : ℝ) (Ω : Set E) (m : E → ℝ → MagVec) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, HasDerivAt (fun s ↦ m x s) (llgRHS α (fun y ↦ m y t) x) t

/-- Unfolds `IsLLGSolutionOn`. -/
theorem isLLGSolutionOn_def (α : ℝ) (Ω : Set E) (m : E → ℝ → MagVec) : IsLLGSolutionOn α Ω m ↔
    ∀ x ∈ Ω, ∀ t : ℝ, HasDerivAt (fun s ↦ m x s) (llgRHS α (fun y ↦ m y t) x) t := Iff.rfl

/-- Pointwise classical solution predicate for the undamped LLG equation `m_t = -m × Δm` on a
spatial domain `Ω`. -/
def IsUndampedLLGSolutionOn (Ω : Set E) (m : E → ℝ → MagVec) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ,
    HasDerivAt (fun s ↦ m x s) (-magCross (m x t) ((Laplacian.laplacian (fun y ↦ m y t)) x)) t

/-- Unfolds `IsUndampedLLGSolutionOn`. -/
theorem isUndampedLLGSolutionOn_def (Ω : Set E) (m : E → ℝ → MagVec) :
    IsUndampedLLGSolutionOn Ω m ↔ ∀ x ∈ Ω, ∀ t : ℝ, HasDerivAt (fun s ↦ m x s)
      (-magCross (m x t) ((Laplacian.laplacian (fun y ↦ m y t)) x)) t := Iff.rfl

/-- Pointwise classical solution predicate for the forced continuous LLG equation
`m_t = llgRHS α m + f` on a spatial domain `Ω`. -/
def IsForcedLLGSolutionOn (α : ℝ) (Ω : Set E) (f : E → ℝ → MagVec) (m : E → ℝ → MagVec) : Prop :=
  ∀ x ∈ Ω, ∀ t : ℝ, HasDerivAt (fun s ↦ m x s) (llgRHS α (fun y ↦ m y t) x + f x t) t

/-- Unfolds `IsForcedLLGSolutionOn`. -/
theorem isForcedLLGSolutionOn_def (α : ℝ) (Ω : Set E) (f : E → ℝ → MagVec) (m : E → ℝ → MagVec) :
    IsForcedLLGSolutionOn α Ω f m ↔ ∀ x ∈ Ω, ∀ t : ℝ,
      HasDerivAt (fun s ↦ m x s) (llgRHS α (fun y ↦ m y t) x + f x t) t := Iff.rfl

/-- With zero forcing, `IsForcedLLGSolutionOn` reduces to `IsLLGSolutionOn`. -/
theorem isForcedLLGSolutionOn_zero_iff (α : ℝ) (Ω : Set E) (m : E → ℝ → MagVec) :
    IsForcedLLGSolutionOn α Ω 0 m ↔ IsLLGSolutionOn α Ω m := by
  simp [IsForcedLLGSolutionOn, IsLLGSolutionOn]

/-- Zero damping (`α = 0`) in `IsLLGSolutionOn` is equivalent to `IsUndampedLLGSolutionOn`. -/
theorem isLLGSolutionOn_zero_iff_undamped (Ω : Set E) (m : E → ℝ → MagVec) :
    IsLLGSolutionOn 0 Ω m ↔ IsUndampedLLGSolutionOn Ω m := by
  simp [IsLLGSolutionOn, IsUndampedLLGSolutionOn]

/-- Pointwise orthogonality of the LLG right-hand side to the magnetization `u x`. -/
theorem inner_llgRHS_self (α : ℝ) (u : E → MagVec) (x : E) : ⟪llgRHS α u x, u x⟫_ℝ = 0 := by
  simp [llgRHS, inner_sub_left, inner_neg_left, real_inner_smul_left]

/-- Pointwise orthogonality of `u x` to the LLG right-hand side. -/
theorem inner_self_llgRHS (α : ℝ) (u : E → MagVec) (x : E) : ⟪u x, llgRHS α u x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_llgRHS_self]

/-- Along any LLG solution on `Ω`, the time derivative of `‖m x s‖ ^ 2` vanishes identically. -/
theorem hasDerivAt_norm_sq_of_isLLGSolutionOn {α : ℝ} {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsLLGSolutionOn α Ω m) {x : E} (hx : x ∈ Ω) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖m x s‖ ^ 2) 0 t := by
  have hns := (hm x hx t).norm_sq
  rw [inner_self_llgRHS α (fun y ↦ m y t) x, mul_zero] at hns
  exact hns

/-- Pointwise squared Euclidean norm conservation along any LLG solution on `Ω`. -/
theorem norm_sq_eq_of_isLLGSolutionOn {α : ℝ} {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsLLGSolutionOn α Ω m) {x : E} (hx : x ∈ Ω) (t : ℝ) : ‖m x t‖ ^ 2 = ‖m x 0‖ ^ 2 :=
  have hd : ∀ s, HasDerivAt (fun s ↦ ‖m x s‖ ^ 2) 0 s :=
    hasDerivAt_norm_sq_of_isLLGSolutionOn hm hx
  is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Pointwise Euclidean norm conservation along any LLG solution on `Ω`. -/
theorem norm_eq_of_isLLGSolutionOn {α : ℝ} {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsLLGSolutionOn α Ω m) : ∀ x ∈ Ω, ∀ t : ℝ, ‖m x t‖ = ‖m x 0‖ := fun _ hx t ↦
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_eq_of_isLLGSolutionOn hm hx t)

/-- Unit-sphere invariance for LLG solutions on `Ω`. -/
theorem norm_eq_one_of_isLLGSolutionOn {α : ℝ} {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsLLGSolutionOn α Ω m) (h0 : ∀ x ∈ Ω, ‖m x 0‖ = 1) :
    ∀ x ∈ Ω, ∀ t : ℝ, ‖m x t‖ = 1 := fun x hx t ↦ by
  rw [norm_eq_of_isLLGSolutionOn hm x hx t, h0 x hx]

/-- Along any undamped LLG solution on `Ω`, the time derivative of `‖m x s‖ ^ 2` vanishes. -/
theorem hasDerivAt_norm_sq_of_isUndampedLLGSolutionOn {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsUndampedLLGSolutionOn Ω m) {x : E} (hx : x ∈ Ω) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖m x s‖ ^ 2) 0 t :=
  hasDerivAt_norm_sq_of_isLLGSolutionOn ((isLLGSolutionOn_zero_iff_undamped Ω m).2 hm) hx t

/-- Pointwise squared Euclidean norm conservation along any undamped LLG solution on `Ω`. -/
theorem norm_sq_eq_of_isUndampedLLGSolutionOn {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsUndampedLLGSolutionOn Ω m) {x : E} (hx : x ∈ Ω) (t : ℝ) :
    ‖m x t‖ ^ 2 = ‖m x 0‖ ^ 2 :=
  norm_sq_eq_of_isLLGSolutionOn ((isLLGSolutionOn_zero_iff_undamped Ω m).2 hm) hx t

/-- Pointwise Euclidean norm conservation along any undamped LLG solution on `Ω`. -/
theorem norm_eq_of_isUndampedLLGSolutionOn {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsUndampedLLGSolutionOn Ω m) : ∀ x ∈ Ω, ∀ t : ℝ, ‖m x t‖ = ‖m x 0‖ :=
  norm_eq_of_isLLGSolutionOn ((isLLGSolutionOn_zero_iff_undamped Ω m).2 hm)

/-- Unit-sphere invariance for undamped LLG solutions on `Ω`. -/
theorem norm_eq_one_of_isUndampedLLGSolutionOn {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsUndampedLLGSolutionOn Ω m) (h0 : ∀ x ∈ Ω, ‖m x 0‖ = 1) :
    ∀ x ∈ Ω, ∀ t : ℝ, ‖m x t‖ = 1 :=
  norm_eq_one_of_isLLGSolutionOn ((isLLGSolutionOn_zero_iff_undamped Ω m).2 hm) h0

/-- Pointwise orthogonality of the time derivative `∂_t m` and `Δ m` for an undamped LLG
solution. -/
theorem inner_undamped_deriv_laplacian_eq_zero {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsUndampedLLGSolutionOn Ω m) :
    ∀ x ∈ Ω, ∀ t : ℝ,
      ⟪deriv (fun s ↦ m x s) t, (Laplacian.laplacian (fun y ↦ m y t)) x⟫_ℝ = 0 := by
  intro x hx t
  rw [(hm x hx t).deriv, inner_neg_left, inner_magCross_self_right, neg_zero]

/-- Exact inner product of `llgRHS α u x` with `Δ u x`. -/
theorem inner_llgRHS_laplacian (α : ℝ) (u : E → MagVec) (x : E) :
    ⟪llgRHS α u x, (Laplacian.laplacian u) x⟫_ℝ =
      α * ‖magCross (u x) ((Laplacian.laplacian u) x)‖ ^ 2 := by
  rw [llgRHS, inner_sub_left, inner_neg_left, inner_magCross_self_right, neg_zero, zero_sub,
    real_inner_smul_left, magCross_magCross, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sq_magCross]
  ring

/-- Simplified form of `inner_llgRHS_laplacian` at points of unit length `‖u x‖ = 1`. -/
theorem inner_llgRHS_laplacian_of_norm_one {α : ℝ} {u : E → MagVec} {x : E}
    (hunit : ‖u x‖ = 1) :
    ⟪llgRHS α u x, (Laplacian.laplacian u) x⟫_ℝ =
      α * (‖(Laplacian.laplacian u) x‖ ^ 2 - ⟪u x, (Laplacian.laplacian u) x⟫_ℝ ^ 2) := by
  rw [inner_llgRHS_laplacian, norm_sq_magCross, hunit, one_pow, one_mul]

/-- Pointwise inner product identity `⟪∂_t m, Δ m⟫ = α ‖m × Δ m‖²` along any LLG solution. -/
theorem inner_llg_deriv_laplacian_eq {α : ℝ} {Ω : Set E} {m : E → ℝ → MagVec}
    (hm : IsLLGSolutionOn α Ω m) :
    ∀ x ∈ Ω, ∀ t : ℝ,
      ⟪deriv (fun s ↦ m x s) t, (Laplacian.laplacian (fun y ↦ m y t)) x⟫_ℝ =
        α * ‖magCross (m x t) ((Laplacian.laplacian (fun y ↦ m y t)) x)‖ ^ 2 := by
  intro x hx t
  rw [(hm x hx t).deriv, inner_llgRHS_laplacian]

end ContinuousLLG

/-! ### Part 2: Boundary Conditions, Green's First Identity & Dirichlet Energy Conservation -/

section BoxEnergy

/-- Frobenius inner product `∇u(x) : ∇v(x) = ∑ i, ⟪∂_i u(x), ∂_i v(x)⟫` of spatial Jacobian
matrices for maps `u v : EuclideanSpace ℝ (Fin (n + 1)) → MagVec`. -/
noncomputable def gradFrobeniusInner {n : ℕ} (u v : EuclideanSpace ℝ (Fin (n + 1)) → MagVec)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin (n + 1),
    ⟪fderiv ℝ u x (EuclideanSpace.single i 1), fderiv ℝ v x (EuclideanSpace.single i 1)⟫_ℝ

/-- Unfolds `gradFrobeniusInner`. -/
theorem gradFrobeniusInner_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin (n + 1)) → MagVec)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    gradFrobeniusInner u v x = ∑ i : Fin (n + 1),
      ⟪fderiv ℝ u x (EuclideanSpace.single i 1), fderiv ℝ v x (EuclideanSpace.single i 1)⟫_ℝ := rfl

/-- Symmetry of the Frobenius gradient inner product. -/
theorem gradFrobeniusInner_symm {n : ℕ} (u v : EuclideanSpace ℝ (Fin (n + 1)) → MagVec)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : gradFrobeniusInner u v x = gradFrobeniusInner v u x :=
  Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

/-- Nonnegativity of `gradFrobeniusInner u u x`. -/
theorem gradFrobeniusInner_self_nonneg {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ gradFrobeniusInner u u x :=
  Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

/-- Squared norm expression for `gradFrobeniusInner u u x`. -/
theorem gradFrobeniusInner_self_eq_sum_norm_sq {n : ℕ}
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    gradFrobeniusInner u u x =
      ∑ i : Fin (n + 1), ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 := by
  simp only [gradFrobeniusInner, real_inner_self_eq_norm_sq]

/-- Dirichlet exchange energy `∫_{I} |∇u|² dx` of a vector field `u` over a closed rectangular
box `BoxIntegral.Box.Icc I`. -/
noncomputable def dirichletEnergyBox {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) : ℝ :=
  ∫ x in BoxIntegral.Box.Icc I, gradFrobeniusInner u u (WithLp.toLp 2 x)

/-- Unfolds `dirichletEnergyBox`. -/
theorem dirichletEnergyBox_def {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) :
    dirichletEnergyBox I u =
      ∫ x in BoxIntegral.Box.Icc I, gradFrobeniusInner u u (WithLp.toLp 2 x) := rfl

/-- Nonnegativity of the Dirichlet exchange energy on a rectangular box. -/
theorem dirichletEnergyBox_nonneg {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) : 0 ≤ dirichletEnergyBox I u :=
  MeasureTheory.setIntegral_nonneg (BoxIntegral.Box.isCompact_Icc I).measurableSet
    fun x _ ↦ gradFrobeniusInner_self_nonneg u (WithLp.toLp 2 x)

/-- Homogeneous Neumann boundary condition `∂u/∂ν = 0` on every face of the closed rectangular
box `BoxIntegral.Box.Icc I`. -/
def SatisfiesHomogeneousNeumannBox {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) : Prop :=
  ∀ (i : Fin (n + 1)) (y : Fin n → ℝ), y ∈ BoxIntegral.Box.Icc (I.face i) →
    fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.upper i) y)) (EuclideanSpace.single i 1) = 0 ∧
      fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.lower i) y)) (EuclideanSpace.single i 1) = 0

/-- Unfolds `SatisfiesHomogeneousNeumannBox`. -/
theorem satisfiesHomogeneousNeumannBox_def {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) : SatisfiesHomogeneousNeumannBox I u ↔
      ∀ (i : Fin (n + 1)) (y : Fin n → ℝ), y ∈ BoxIntegral.Box.Icc (I.face i) →
        fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.upper i) y)) (EuclideanSpace.single i 1) = 0 ∧
          fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.lower i) y)) (EuclideanSpace.single i 1) = 0 :=
  Iff.rfl

/-- Periodic value and normal-derivative flux boundary condition across opposite faces of the
closed rectangular box `BoxIntegral.Box.Icc I`. -/
def SatisfiesPeriodicFluxBox {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) : Prop :=
  ∀ (i : Fin (n + 1)) (y : Fin n → ℝ), y ∈ BoxIntegral.Box.Icc (I.face i) →
    u (WithLp.toLp 2 (i.insertNth (I.upper i) y)) =
        u (WithLp.toLp 2 (i.insertNth (I.lower i) y)) ∧
      fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.upper i) y)) (EuclideanSpace.single i 1) =
        fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.lower i) y)) (EuclideanSpace.single i 1)

/-- Unfolds `SatisfiesPeriodicFluxBox`. -/
theorem satisfiesPeriodicFluxBox_def {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) :
    SatisfiesPeriodicFluxBox I u ↔
      ∀ (i : Fin (n + 1)) (y : Fin n → ℝ), y ∈ BoxIntegral.Box.Icc (I.face i) →
        u (WithLp.toLp 2 (i.insertNth (I.upper i) y)) =
            u (WithLp.toLp 2 (i.insertNth (I.lower i) y)) ∧
          fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.upper i) y)) (EuclideanSpace.single i 1) =
            fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.lower i) y)) (EuclideanSpace.single i 1) :=
  Iff.rfl

private lemma laplacian_euclideanSpace_eq_sum {n : ℕ}
    (u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Laplacian.laplacian u x = ∑ i : Fin (n + 1),
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have h1 := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) x
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma toLp_piSingle {n : ℕ} (i : Fin (n + 1)) :
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm (Pi.single i 1) =
      EuclideanSpace.single i 1 := by
  ext j; simp [PiLp.single_apply]

private lemma continuous_laplacian_euclideanSpace {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec} (hu : ContDiff ℝ 2 u) :
    Continuous (Laplacian.laplacian u) := by
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
  rw [show Laplacian.laplacian u = fun x ↦ ∑ i : Fin (n + 1),
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) from
    funext (laplacian_euclideanSpace_eq_sum u)]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    ((ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single i 1)).continuous.comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous).comp h2

private lemma continuous_gradFrobeniusInner {n : ℕ}
    {v u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u) :
    Continuous (fun x ↦ gradFrobeniusInner v u x) := by
  have hfv : Continuous (fderiv ℝ v) := (hv.fderiv_right (m := 0) le_rfl).continuous
  have hfu : Continuous (fderiv ℝ u) := (hu.fderiv_right (m := 0) le_rfl).continuous
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact ((ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single i 1)).continuous.comp hfv).inner
    ((ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single i 1)).continuous.comp hfu)

/-- **Green's First Identity** on a closed rectangular box `BoxIntegral.Box.Icc I` in
`Fin (n + 1) → ℝ`: the volume integral of `⟪v, Δ u⟫` equals the outward boundary normal flux
integral minus the Dirichlet Frobenius integral `∫_{I} ∇v : ∇u`. -/
theorem integral_inner_laplacian_box {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    {v u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 2 u) :
    (∫ x in BoxIntegral.Box.Icc I,
        ⟪v (WithLp.toLp 2 x), Laplacian.laplacian u (WithLp.toLp 2 x)⟫_ℝ) =
      (∑ i : Fin (n + 1),
        ((∫ y in BoxIntegral.Box.Icc (I.face i),
            ⟪v (WithLp.toLp 2 (i.insertNth (I.upper i) y)),
              fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.upper i) y))
                (EuclideanSpace.single i 1)⟫_ℝ) -
          ∫ y in BoxIntegral.Box.Icc (I.face i),
            ⟪v (WithLp.toLp 2 (i.insertNth (I.lower i) y)),
              fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.lower i) y))
                (EuclideanSpace.single i 1)⟫_ℝ)) -
        ∫ x in BoxIntegral.Box.Icc I, gradFrobeniusInner v u (WithLp.toLp 2 x) := by
  let L : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.toContinuousLinearMap
  have hL_deriv : ∀ x, HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ WithLp.toLp 2 y) L x :=
    PiLp.hasFDerivAt_toLp 2
  have hv_diff : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hfu_cd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hfu_diff : Differentiable ℝ (fderiv ℝ u) := hfu_cd.differentiable one_ne_zero
  let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i x ↦
    ⟪v (WithLp.toLp 2 x), fderiv ℝ u (WithLp.toLp 2 x) (EuclideanSpace.single i 1)⟫_ℝ
  let F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun i x ↦
    (fderivInnerCLM ℝ
      (v (WithLp.toLp 2 x), fderiv ℝ u (WithLp.toLp 2 x) (EuclideanSpace.single i 1))).comp
      (((fderiv ℝ v (WithLp.toLp 2 x)).comp L).prod
        (((ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single i 1)).comp
          (fderiv ℝ (fderiv ℝ u) (WithLp.toLp 2 x))).comp L))
  have hF_cont : ∀ i, Continuous (F i) := fun i ↦ (hv.continuous.comp L.continuous).inner
    (((ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single i 1)).continuous.comp
      hfu_cd.continuous).comp L.continuous)
  have hF_deriv : ∀ x i, HasFDerivAt (F i) (F' i x) x := fun x i ↦ by
    have hvx : HasFDerivAt (fun y ↦ v (WithLp.toLp 2 y))
        ((fderiv ℝ v (WithLp.toLp 2 x)).comp L) x := by
      convert (hv_diff (WithLp.toLp 2 x)).hasFDerivAt.comp x (hL_deriv x); rfl
    have hfu_comp : HasFDerivAt (fun y ↦ fderiv ℝ u (WithLp.toLp 2 y))
        ((fderiv ℝ (fderiv ℝ u) (WithLp.toLp 2 x)).comp L) x := by
      convert (hfu_diff (WithLp.toLp 2 x)).hasFDerivAt.comp x (hL_deriv x); rfl
    have hux : HasFDerivAt (fun y ↦ fderiv ℝ u (WithLp.toLp 2 y) (EuclideanSpace.single i 1))
        (((ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single i 1)).comp
          (fderiv ℝ (fderiv ℝ u) (WithLp.toLp 2 x))).comp L) x := by
      convert hfu_comp.clm_apply (hasFDerivAt_const (EuclideanSpace.single i 1) x)
      ext h; simp
    exact hvx.inner ℝ hux
  have hdiv : ∀ x, (∑ i : Fin (n + 1), F' i x (Pi.single i 1)) =
      gradFrobeniusInner v u (WithLp.toLp 2 x) +
        ⟪v (WithLp.toLp 2 x), Laplacian.laplacian u (WithLp.toLp 2 x)⟫_ℝ := fun x ↦ by
    have hterm : ∀ i : Fin (n + 1), F' i x (Pi.single i 1) =
        ⟪fderiv ℝ v (WithLp.toLp 2 x) (EuclideanSpace.single i 1),
            fderiv ℝ u (WithLp.toLp 2 x) (EuclideanSpace.single i 1)⟫_ℝ +
          ⟪v (WithLp.toLp 2 x), fderiv ℝ (fderiv ℝ u) (WithLp.toLp 2 x)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)⟫_ℝ := fun i ↦ by
      have hLi : L (Pi.single i 1) = EuclideanSpace.single i 1 := toLp_piSingle i
      change fderivInnerCLM ℝ
          (v (WithLp.toLp 2 x), fderiv ℝ u (WithLp.toLp 2 x) (EuclideanSpace.single i 1))
          (fderiv ℝ v (WithLp.toLp 2 x) (L (Pi.single i 1)), fderiv ℝ (fderiv ℝ u)
            (WithLp.toLp 2 x) (L (Pi.single i 1)) (EuclideanSpace.single i 1)) = _
      rw [hLi, fderivInnerCLM_apply, add_comm]
    simp_rw [hterm, Finset.sum_add_distrib, ← inner_sum, ← laplacian_euclideanSpace_eq_sum]; rfl
  have hg_int : MeasureTheory.IntegrableOn
      (fun x ↦ gradFrobeniusInner v u (WithLp.toLp 2 x)) (BoxIntegral.Box.Icc I) :=
    ((continuous_gradFrobeniusInner hv (hu.of_le (by norm_num))).comp
      L.continuous).continuousOn.integrableOn_Icc
  have hl_int : MeasureTheory.IntegrableOn (fun x ↦
      ⟪v (WithLp.toLp 2 x), Laplacian.laplacian u (WithLp.toLp 2 x)⟫_ℝ) (BoxIntegral.Box.Icc I) :=
    ((hv.continuous.comp L.continuous).inner ((continuous_laplacian_euclideanSpace hu).comp
      L.continuous)).continuousOn.integrableOn_Icc
  have hdiv_thm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    I.lower I.upper I.lower_le_upper F F' ∅ Set.countable_empty
    (fun i ↦ (hF_cont i).continuousOn) (fun x _ i ↦ hF_deriv x i) (by
      simpa only [BoxIntegral.Box.Icc_def] using
        (by simp_rw [hdiv]; exact hg_int.add hl_int : MeasureTheory.IntegrableOn
          (fun x ↦ ∑ i : Fin (n + 1), F' i x (Pi.single i 1)) (BoxIntegral.Box.Icc I)))
  simp only [← BoxIntegral.Box.Icc_def] at hdiv_thm
  have hface : ∀ i : Fin (n + 1),
      Set.Icc (I.lower ∘ Fin.succAbove i) (I.upper ∘ Fin.succAbove i) =
        BoxIntegral.Box.Icc (I.face i) := fun _ ↦ rfl
  simp_rw [hface, hdiv] at hdiv_thm
  rw [MeasureTheory.integral_add hg_int hl_int] at hdiv_thm; linarith

private lemma integral_inner_laplacian_box_of_bdry_zero {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1))) {v u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 2 u)
    (hbd : ∀ i : Fin (n + 1),
      (∫ y in BoxIntegral.Box.Icc (I.face i),
          ⟪v (WithLp.toLp 2 (i.insertNth (I.upper i) y)),
            fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.upper i) y))
              (EuclideanSpace.single i 1)⟫_ℝ) -
        ∫ y in BoxIntegral.Box.Icc (I.face i),
          ⟪v (WithLp.toLp 2 (i.insertNth (I.lower i) y)),
            fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.lower i) y))
              (EuclideanSpace.single i 1)⟫_ℝ = 0) :
    (∫ x in BoxIntegral.Box.Icc I,
        ⟪v (WithLp.toLp 2 x), Laplacian.laplacian u (WithLp.toLp 2 x)⟫_ℝ) =
      -∫ x in BoxIntegral.Box.Icc I, gradFrobeniusInner v u (WithLp.toLp 2 x) := by
  rw [integral_inner_laplacian_box I hv hu, Finset.sum_eq_zero fun i _ ↦ hbd i, zero_sub]

/-- Green's first identity under homogeneous Neumann boundary conditions on `I`. -/
theorem integral_inner_laplacian_box_neumann {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    {v u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 2 u)
    (hN : SatisfiesHomogeneousNeumannBox I u) :
    (∫ x in BoxIntegral.Box.Icc I,
        ⟪v (WithLp.toLp 2 x), Laplacian.laplacian u (WithLp.toLp 2 x)⟫_ℝ) =
      -∫ x in BoxIntegral.Box.Icc I, gradFrobeniusInner v u (WithLp.toLp 2 x) :=
  integral_inner_laplacian_box_of_bdry_zero I hv hu fun i ↦ by
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [(hN i y hy).1, inner_zero_right],
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [(hN i y hy).2, inner_zero_right], sub_zero]

/-- Green's first identity under periodic boundary conditions on `I`. -/
theorem integral_inner_laplacian_box_periodic {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    {v u : EuclideanSpace ℝ (Fin (n + 1)) → MagVec}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 2 u)
    (hv_per : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ), y ∈ BoxIntegral.Box.Icc (I.face i) →
      v (WithLp.toLp 2 (i.insertNth (I.upper i) y)) =
        v (WithLp.toLp 2 (i.insertNth (I.lower i) y)))
    (hu_per : SatisfiesPeriodicFluxBox I u) :
    (∫ x in BoxIntegral.Box.Icc I,
        ⟪v (WithLp.toLp 2 x), Laplacian.laplacian u (WithLp.toLp 2 x)⟫_ℝ) =
      -∫ x in BoxIntegral.Box.Icc I, gradFrobeniusInner v u (WithLp.toLp 2 x) :=
  integral_inner_laplacian_box_of_bdry_zero I hv hu fun i ↦ by
    have heq : (∫ y in BoxIntegral.Box.Icc (I.face i),
        ⟪v (WithLp.toLp 2 (i.insertNth (I.upper i) y)),
          fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.upper i) y))
            (EuclideanSpace.single i 1)⟫_ℝ) =
      ∫ y in BoxIntegral.Box.Icc (I.face i),
        ⟪v (WithLp.toLp 2 (i.insertNth (I.lower i) y)),
          fderiv ℝ u (WithLp.toLp 2 (i.insertNth (I.lower i) y))
            (EuclideanSpace.single i 1)⟫_ℝ :=
      MeasureTheory.setIntegral_congr_fun (BoxIntegral.Box.isCompact_Icc (I.face i)).measurableSet
        fun y hy ↦ by dsimp only; rw [hv_per i y hy, (hu_per i y hy).2]
    rw [heq, sub_self]

private lemma fderiv_prod_left {n : ℕ}
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec}
    (hm : Differentiable ℝ m) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fun z ↦ m (z, t)) x v = fderiv ℝ m (x, t) (v, 0) := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h2 : HasFDerivAt (fun z ↦ m (z, t))
      ((fderiv ℝ m (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ))
      x := by
    simpa [Function.comp_def] using (hm (x, t)).hasFDerivAt.comp x h1
  rw [h2.fderiv]; rfl

private lemma deriv_prod_right {n : ℕ}
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec}
    (hm : Differentiable ℝ m) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    deriv (fun s ↦ m (x, s)) t = fderiv ℝ m (x, t) (0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s ↦ m (x, s)) (fderiv ℝ m (x, t) (0, 1)) t := by
    simpa [Function.comp_def] using (hm (x, t)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.deriv

private lemma hasDerivAt_fderiv_prod_left {n : ℕ}
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec}
    (hm : ContDiff ℝ 2 m) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun z ↦ m (z, s)) x v)
      (fderiv ℝ (fun z ↦ deriv (fun s ↦ m (z, s)) t) x v) t := by
  have hm_diff : Differentiable ℝ m := hm.differentiable (by norm_num)
  have hfm_diff : Differentiable ℝ (fderiv ℝ m) :=
    (hm.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [show (fun s ↦ fderiv ℝ (fun z ↦ m (z, s)) x v) = fun s ↦ fderiv ℝ m (x, s) (v, 0) from
    funext fun s ↦ fderiv_prod_left hm_diff x s v]
  have hs_pair : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hs_fm : HasDerivAt (fun s ↦ fderiv ℝ m (x, s)) (fderiv ℝ (fderiv ℝ m) (x, t) (0, 1)) t := by
    simpa [Function.comp_def] using (hfm_diff (x, t)).hasFDerivAt.comp_hasDerivAt t hs_pair
  have hs_fderiv : HasDerivAt (fun s ↦ fderiv ℝ m (x, s) (v, 0))
      (fderiv ℝ (fderiv ℝ m) (x, t) (0, 1) (v, 0)) t := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ MagVec (v, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t hs_fm
  have hsymm : fderiv ℝ (fderiv ℝ m) (x, t) (0, 1) (v, 0) =
      fderiv ℝ (fderiv ℝ m) (x, t) (v, 0) (0, 1) :=
    (hm.contDiffAt.isSymmSndFDerivAt (by norm_num)) (0, 1) (v, 0)
  rw [show (fun z ↦ deriv (fun s ↦ m (z, s)) t) = fun z ↦ fderiv ℝ m (z, t) (0, 1) from
    funext fun z ↦ deriv_prod_right hm_diff z t]
  have hz_pair : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (z, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hz_fm : HasFDerivAt (fun z ↦ fderiv ℝ m (z, t)) ((fderiv ℝ (fderiv ℝ m) (x, t)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ)) x := by
    simpa [Function.comp_def] using (hfm_diff (x, t)).hasFDerivAt.comp x hz_pair
  have hz_fderiv : HasFDerivAt (fun z ↦ fderiv ℝ m (z, t) (0, 1))
      ((ContinuousLinearMap.apply ℝ MagVec ((0 : EuclideanSpace ℝ (Fin (n + 1))), 1)).comp
        ((fderiv ℝ (fderiv ℝ m) (x, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ))) x := by
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ MagVec
      ((0 : EuclideanSpace ℝ (Fin (n + 1))), 1)).hasFDerivAt.comp x hz_fm
  have hval : fderiv ℝ (fun z ↦ fderiv ℝ m (z, t) (0, 1)) x v =
      fderiv ℝ (fderiv ℝ m) (x, t) (v, 0) (0, 1) := by rw [hz_fderiv.fderiv]; rfl
  rwa [hsymm, ← hval] at hs_fderiv

/-- Time derivative of the Dirichlet energy on a rectangular box `I` for any `C³` spacetime field
`m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec`. -/
theorem hasDerivAt_dirichletEnergyBox {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1)))
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletEnergyBox I (fun x ↦ m (x, s)))
      (2 * ∫ x in BoxIntegral.Box.Icc I,
        gradFrobeniusInner (fun y ↦ deriv (fun s ↦ m (y, s)) t) (fun y ↦ m (y, t))
          (WithLp.toLp 2 x)) t := by
  have hm2 : ContDiff ℝ 2 m := hm.of_le (by norm_num)
  have hm_diff : Differentiable ℝ m := hm2.differentiable (by norm_num)
  let F : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun s x ↦
    gradFrobeniusInner (fun y ↦ m (y, s)) (fun y ↦ m (y, s)) (WithLp.toLp 2 x)
  have hF_eq : Function.uncurry F = fun p : ℝ × (Fin (n + 1) → ℝ) ↦ ∑ i : Fin (n + 1),
      ⟪fderiv ℝ m (WithLp.toLp 2 p.2, p.1) (EuclideanSpace.single i 1, 0),
        fderiv ℝ m (WithLp.toLp 2 p.2, p.1) (EuclideanSpace.single i 1, 0)⟫_ℝ := by
    ext p; simp only [F, gradFrobeniusInner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_prod_left hm_diff]
  have hF_cd : ContDiff ℝ 1 (Function.uncurry F) := by
    rw [hF_eq]
    have hfm : ContDiff ℝ 1 (fderiv ℝ m) := hm2.fderiv_right (m := 1) (by norm_num)
    have hmap : ContDiff ℝ 1 (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ (WithLp.toLp 2 p.2, p.1)) :=
      ((PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp contDiff_snd).prodMk contDiff_fst
    refine ContDiff.sum fun i _ ↦ ?_
    have hcomp : ContDiff ℝ 1 (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        fderiv ℝ m (WithLp.toLp 2 p.2, p.1) (EuclideanSpace.single i 1, 0)) :=
      (hfm.comp hmap).clm_apply contDiff_const
    exact ContDiff.inner ℝ hcomp hcomp
  have hk : IsCompact (BoxIntegral.Box.Icc I) := BoxIntegral.Box.isCompact_Icc I
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := F) (x₀ := t) Filter.univ_mem hk hk.measure_lt_top.ne Set.Subset.rfl hF_cd.contDiffOn
  have hderiv_pt : ∀ x : Fin (n + 1) → ℝ, HasDerivAt (fun s ↦ F s x)
      (2 * gradFrobeniusInner (fun y ↦ deriv (fun s ↦ m (y, s)) t) (fun y ↦ m (y, t))
        (WithLp.toLp 2 x)) t := fun x ↦ by
    have hsum := HasDerivAt.sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_fderiv_prod_left hm2 (WithLp.toLp 2 x) t (EuclideanSpace.single i 1)).inner ℝ
        (hasDerivAt_fderiv_prod_left hm2 (WithLp.toLp 2 x) t (EuclideanSpace.single i 1))
    convert hsum using 1
    · ext s; simp [F, gradFrobeniusInner]
    · simp only [gradFrobeniusInner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_comm (fderiv ℝ (fun y ↦ m (y, t)) _ _), two_mul]
  have hfd_int : MeasureTheory.IntegrableOn
      (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) (BoxIntegral.Box.Icc I) := by
    have hv1 : ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ m (y, s)) t) := by
      rw [show (fun y ↦ deriv (fun s ↦ m (y, s)) t) = fun y ↦ fderiv ℝ m (y, t) (0, 1) from
        funext fun y ↦ deriv_prod_right hm_diff y t]
      exact ((hm2.fderiv_right (m := 1) (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
    have hu1 : ContDiff ℝ 1 (fun y ↦ m (y, t)) :=
      (hm2.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    have hL : Continuous (fun x : Fin (n + 1) → ℝ ↦ WithLp.toLp 2 x) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.continuous
    have hsub : Continuous fun x : Fin (n + 1) → ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (2 * gradFrobeniusInner (fun y ↦ deriv (fun s ↦ m (y, s)) t) (fun y ↦ m (y, t))
          (WithLp.toLp 2 x)) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp
        (continuous_const.mul ((continuous_gradFrobeniusInner hv1 hu1).comp hL))
    exact (hsub.congr fun x ↦ by
      rw [(hderiv_pt x).hasFDerivAt.fderiv]; ext; simp).continuousOn.integrableOn_Icc
  have hd := hfd.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hfd_int 1] at hd
  have h1 : (fun x ↦ (fderiv ℝ (fun s ↦ F s x) t) 1) = fun x ↦
      2 * gradFrobeniusInner (fun y ↦ deriv (fun s ↦ m (y, s)) t)
        (fun y ↦ m (y, t)) (WithLp.toLp 2 x) := by
    ext x; rw [(hderiv_pt x).hasFDerivAt.fderiv]; simp
  rw [h1, MeasureTheory.integral_const_mul] at hd; exact hd

private lemma contDiff_spatial_slice {n : ℕ}
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m) (t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ m (y, t)) :=
  (hm.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_time_deriv_slice {n : ℕ}
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m) (t : ℝ) :
    ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ m (y, s)) t) := by
  have hm_diff : Differentiable ℝ m := hm.differentiable (by norm_num)
  have hz : (fun y ↦ deriv (fun s ↦ m (y, s)) t) = fun y ↦ fderiv ℝ m (y, t) (0, 1) :=
    funext fun y ↦ deriv_prod_right hm_diff y t
  rw [hz]
  exact ((hm.fderiv_right (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

private lemma hasDerivAt_dirichletEnergyBox_llg_of_green {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1))) {α : ℝ}
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsLLGSolutionOn α (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (t : ℝ)
    (hgreen : (∫ x in BoxIntegral.Box.Icc I,
        ⟪deriv (fun s ↦ m (WithLp.toLp 2 x, s)) t,
          Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x)⟫_ℝ) =
      -∫ x in BoxIntegral.Box.Icc I, gradFrobeniusInner (fun y ↦ deriv (fun s ↦ m (y, s)) t)
        (fun y ↦ m (y, t)) (WithLp.toLp 2 x)) :
    HasDerivAt (fun s ↦ dirichletEnergyBox I (fun x ↦ m (x, s)))
      (-2 * α * ∫ x in BoxIntegral.Box.Icc I, ‖magCross (m (WithLp.toLp 2 x, t))
        (Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x))‖ ^ 2) t := by
  have hd := hasDerivAt_dirichletEnergyBox I hm t
  have hcongr : (∫ x in BoxIntegral.Box.Icc I,
      ⟪deriv (fun s ↦ m (WithLp.toLp 2 x, s)) t,
        Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x)⟫_ℝ) =
      α * ∫ x in BoxIntegral.Box.Icc I, ‖magCross (m (WithLp.toLp 2 x, t))
        (Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x))‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun (BoxIntegral.Box.isCompact_Icc I).measurableSet
      fun x hx ↦ inner_llg_deriv_laplacian_eq hsol (WithLp.toLp 2 x) ⟨x, hx, rfl⟩ t
  have hrate : 2 * ∫ x in BoxIntegral.Box.Icc I, gradFrobeniusInner
      (fun y ↦ deriv (fun s ↦ m (y, s)) t) (fun y ↦ m (y, t)) (WithLp.toLp 2 x) =
      -2 * α * ∫ x in BoxIntegral.Box.Icc I, ‖magCross (m (WithLp.toLp 2 x, t))
        (Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x))‖ ^ 2 := by linarith
  rwa [hrate] at hd

/-- Exact Dirichlet energy dissipation rate `dE/dt = -2α ∫ |m × Δm|²` along a damped LLG
solution with homogeneous Neumann boundary conditions on `I`. -/
theorem hasDerivAt_dirichletEnergyBox_llg_neumann {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1))) {α : ℝ}
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsLLGSolutionOn α (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (hbc : ∀ t, SatisfiesHomogeneousNeumannBox I (fun x ↦ m (x, t))) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletEnergyBox I (fun x ↦ m (x, s)))
      (-2 * α * ∫ x in BoxIntegral.Box.Icc I, ‖magCross (m (WithLp.toLp 2 x, t))
        (Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x))‖ ^ 2) t :=
  hasDerivAt_dirichletEnergyBox_llg_of_green I hm hsol t
    (integral_inner_laplacian_box_neumann I (contDiff_time_deriv_slice hm t)
      (contDiff_spatial_slice hm t) (hbc t))

/-- Exact Dirichlet energy dissipation rate `dE/dt = -2α ∫ |m × Δm|²` along a damped LLG
solution with periodic flux boundary conditions on `I`. -/
theorem hasDerivAt_dirichletEnergyBox_llg_periodic {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1))) {α : ℝ}
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsLLGSolutionOn α (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (hbc : ∀ t, SatisfiesPeriodicFluxBox I (fun x ↦ m (x, t))) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletEnergyBox I (fun x ↦ m (x, s)))
      (-2 * α * ∫ x in BoxIntegral.Box.Icc I, ‖magCross (m (WithLp.toLp 2 x, t))
        (Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x))‖ ^ 2) t :=
  hasDerivAt_dirichletEnergyBox_llg_of_green I hm hsol t
    (integral_inner_laplacian_box_periodic I (contDiff_time_deriv_slice hm t)
      (contDiff_spatial_slice hm t) (fun i y hy ↦ by
        rw [show (fun s ↦ m (WithLp.toLp 2 (i.insertNth (I.upper i) y), s)) =
          fun s ↦ m (WithLp.toLp 2 (i.insertNth (I.lower i) y), s) from
          funext fun s ↦ (hbc s i y hy).1]) (hbc t))

/-- Time derivative of the Dirichlet energy vanishes along an undamped LLG solution with
homogeneous Neumann boundary conditions on `I`. -/
theorem hasDerivAt_dirichletEnergyBox_undamped_neumann {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1)))
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsUndampedLLGSolutionOn (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (hbc : ∀ t, SatisfiesHomogeneousNeumannBox I (fun x ↦ m (x, t))) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletEnergyBox I (fun x ↦ m (x, s))) 0 t := by
  simpa using hasDerivAt_dirichletEnergyBox_llg_neumann I hm
    ((isLLGSolutionOn_zero_iff_undamped _ _).2 hsol) hbc t

/-- Conservation of Dirichlet exchange energy along an undamped LLG solution with homogeneous
Neumann boundary conditions on `I`. -/
theorem dirichletEnergyBox_conserved_of_neumann {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1)))
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsUndampedLLGSolutionOn (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (hbc : ∀ t, SatisfiesHomogeneousNeumannBox I (fun x ↦ m (x, t))) (t : ℝ) :
    dirichletEnergyBox I (fun x ↦ m (x, t)) = dirichletEnergyBox I (fun x ↦ m (x, 0)) :=
  have hd := hasDerivAt_dirichletEnergyBox_undamped_neumann I hm hsol hbc
  is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Time derivative of the Dirichlet energy vanishes along an undamped LLG solution with
periodic flux boundary conditions on `I`. -/
theorem hasDerivAt_dirichletEnergyBox_undamped_periodic {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1)))
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsUndampedLLGSolutionOn (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (hbc : ∀ t, SatisfiesPeriodicFluxBox I (fun x ↦ m (x, t))) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletEnergyBox I (fun x ↦ m (x, s))) 0 t := by
  simpa using hasDerivAt_dirichletEnergyBox_llg_periodic I hm
    ((isLLGSolutionOn_zero_iff_undamped _ _).2 hsol) hbc t

/-- Conservation of Dirichlet exchange energy along an undamped LLG solution with periodic flux
boundary conditions on `I`. -/
theorem dirichletEnergyBox_conserved_of_periodic {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1)))
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsUndampedLLGSolutionOn (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (hbc : ∀ t, SatisfiesPeriodicFluxBox I (fun x ↦ m (x, t))) (t : ℝ) :
    dirichletEnergyBox I (fun x ↦ m (x, t)) = dirichletEnergyBox I (fun x ↦ m (x, 0)) :=
  have hd := hasDerivAt_dirichletEnergyBox_undamped_periodic I hm hsol hbc
  is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

private lemma antitone_of_llg_rate {n : ℕ} (I : BoxIntegral.Box (Fin (n + 1))) {α : ℝ}
    (hα : 0 ≤ α) {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec}
    (hd : ∀ t, HasDerivAt (fun s ↦ dirichletEnergyBox I (fun x ↦ m (x, s)))
      (-2 * α * ∫ x in BoxIntegral.Box.Icc I, ‖magCross (m (WithLp.toLp 2 x, t))
        (Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x))‖ ^ 2) t) :
    Antitone (fun t ↦ dirichletEnergyBox I (fun x ↦ m (x, t))) := by
  refine antitone_of_deriv_nonpos (fun s ↦ (hd s).differentiableAt) fun t ↦ ?_
  rw [(hd t).deriv]
  have hint_nn : 0 ≤ ∫ x in BoxIntegral.Box.Icc I, ‖magCross (m (WithLp.toLp 2 x, t))
      (Laplacian.laplacian (fun y ↦ m (y, t)) (WithLp.toLp 2 x))‖ ^ 2 :=
    MeasureTheory.setIntegral_nonneg (BoxIntegral.Box.isCompact_Icc I).measurableSet
      fun _ _ ↦ sq_nonneg _
  nlinarith

/-- Monotone dissipation of Dirichlet energy for `α ≥ 0` under homogeneous Neumann boundary
conditions on `I`. -/
theorem antitone_dirichletEnergyBox_llg_neumann {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1))) {α : ℝ} (hα : 0 ≤ α)
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsLLGSolutionOn α (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (hbc : ∀ t, SatisfiesHomogeneousNeumannBox I (fun x ↦ m (x, t))) :
    Antitone (fun t ↦ dirichletEnergyBox I (fun x ↦ m (x, t))) :=
  antitone_of_llg_rate I hα (hasDerivAt_dirichletEnergyBox_llg_neumann I hm hsol hbc)

/-- Monotone dissipation of Dirichlet energy for `α ≥ 0` under periodic flux boundary conditions
on `I`. -/
theorem antitone_dirichletEnergyBox_llg_periodic {n : ℕ}
    (I : BoxIntegral.Box (Fin (n + 1))) {α : ℝ} (hα : 0 ≤ α)
    {m : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → MagVec} (hm : ContDiff ℝ 3 m)
    (hsol : IsLLGSolutionOn α (WithLp.toLp 2 '' BoxIntegral.Box.Icc I) (fun x t ↦ m (x, t)))
    (hbc : ∀ t, SatisfiesPeriodicFluxBox I (fun x ↦ m (x, t))) :
    Antitone (fun t ↦ dirichletEnergyBox I (fun x ↦ m (x, t))) :=
  antitone_of_llg_rate I hα (hasDerivAt_dirichletEnergyBox_llg_periodic I hm hsol hbc)

end BoxEnergy

/-! ### Part 3: Box Domains, Differentiation Helpers & Unforced 1D Spin-Wave Solution -/

section ExactSolutions

/-- The unit interval `[0, 1]` as a `BoxIntegral.Box (Fin 1)`. -/
def unitIntervalBox1D : BoxIntegral.Box (Fin 1) := ⟨0, 1, fun _ ↦ zero_lt_one⟩

/-- Unfolds `unitIntervalBox1D`. -/
theorem unitIntervalBox1D_def : unitIntervalBox1D = ⟨0, 1, fun _ ↦ zero_lt_one⟩ := rfl

/-- The unit cube `[0, 1]³` as a `BoxIntegral.Box (Fin 3)`. -/
def unitCubeBox3D : BoxIntegral.Box (Fin 3) := ⟨0, 1, fun _ ↦ zero_lt_one⟩

/-- Unfolds `unitCubeBox3D`. -/
theorem unitCubeBox3D_def : unitCubeBox3D = ⟨0, 1, fun _ ↦ zero_lt_one⟩ := rfl

/-- Pointwise unit Euclidean norm for spherical parametrization
`(cos θ sin φ, sin θ sin φ, cos φ)`. -/
theorem norm_magVecOf_spherical (θ φ : ℝ) :
    ‖magVecOf (Real.cos θ * Real.sin φ) (Real.sin θ * Real.sin φ) (Real.cos φ)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_magVecOf]
  calc (Real.cos θ * Real.sin φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos φ ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
    _ = 1 * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [one_mul, Real.sin_sq_add_cos_sq]

/-- Componentwise time derivative rule for `magVecOf`. -/
theorem hasDerivAt_magVecOf {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ t : ℝ}
    (hf₁ : HasDerivAt f₁ d₁ t) (hf₂ : HasDerivAt f₂ d₂ t) (hf₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ magVecOf (f₁ s) (f₂ s) (f₃ s)) (magVecOf d₁ d₂ d₃) t := by
  have hpi : HasDerivAt (fun s ↦ ![f₁ s, f₂ s, f₃ s]) ![d₁, d₂, d₃] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
  convert (PiLp.hasFDerivAt_toLp 2 ![f₁ t, f₂ t, f₃ t]).comp_hasDerivAt t hpi
  all_goals rfl

/-- Componentwise `ContDiff` regularity for `magVecOf`. -/
theorem contDiff_magVecOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f₁ f₂ f₃ : E → ℝ}
    (hf₁ : ContDiff ℝ k f₁) (hf₂ : ContDiff ℝ k f₂) (hf₃ : ContDiff ℝ k f₃) :
    ContDiff ℝ k (fun x ↦ magVecOf (f₁ x) (f₂ x) (f₃ x)) := by
  simp only [magVecOf_def]
  refine contDiff_piLp' 2 fun i ↦ ?_; fin_cases i <;> simpa using ‹_›

/-- Smoothness (`C^∞`) of the azimuthally parametrized spherical profile at polar angle `c`. -/
theorem contDiff_spherical_angle (c : ℝ) :
    ContDiff ℝ ⊤ (fun θ : ℝ ↦ magVecOf (Real.cos θ * Real.sin c)
      (Real.sin θ * Real.sin c) (Real.cos c)) :=
  contDiff_magVecOf (Real.contDiff_cos.mul contDiff_const)
    (Real.contDiff_sin.mul contDiff_const) contDiff_const

/-- Chain-rule vanishing of `deriv (g ∘ θ) x` when `deriv θ x = 0`. -/
theorem deriv_comp_real_eq_zero {θ : ℝ → ℝ} {g : ℝ → MagVec} {x : ℝ}
    (hθ : DifferentiableAt ℝ θ x) (hg : DifferentiableAt ℝ g (θ x)) (hθ0 : deriv θ x = 0) :
    deriv (fun y ↦ g (θ y)) x = 0 := by
  have hcomp : HasDerivAt (fun y ↦ g (θ y)) ((fderiv ℝ g (θ x)) (deriv θ x)) x := by
    simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt x hθ.hasDerivAt
  rw [hcomp.deriv, hθ0, map_zero]

/-- Directional derivative vanishing of `z ↦ g (θ z)` when the directional derivative of `θ`
vanishes. -/
theorem fderiv_comp_euclid_eq_zero {n : ℕ}
    {θ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {g : ℝ → MagVec}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {i : Fin (n + 1)}
    (hθ : DifferentiableAt ℝ θ x) (hg : DifferentiableAt ℝ g (θ x))
    (hθ0 : fderiv ℝ θ x (EuclideanSpace.single i 1) = 0) :
    fderiv ℝ (fun z ↦ g (θ z)) x (EuclideanSpace.single i 1) = 0 := by
  have hcomp : HasFDerivAt (fun z ↦ g (θ z)) ((fderiv ℝ g (θ x)).comp (fderiv ℝ θ x)) x := by
    simpa [Function.comp_def] using hg.hasFDerivAt.comp x hθ.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hθ0, map_zero]

/-- Directional derivative along the standard basis vector of `z ↦ g (z 0)` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem fderiv_euclid1_coord0 {g : ℝ → MagVec} (hg : Differentiable ℝ g)
    (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) z (EuclideanSpace.single 0 1) =
      deriv g (z 0) := by
  have hz : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g (z 0))).comp
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0)) z := by
    simpa [Function.comp_def] using
      (hg (z 0)).hasDerivAt.hasFDerivAt.comp z (PiLp.hasFDerivAt_apply 2 z 0)
  rw [hz.fderiv]
  simp

/-- Exact smooth non-constant unit-norm 1D periodic spin-wave solution of the undamped LLG
equation `m_t = -m × m_{xx}` on `ℝ`. -/
noncomputable def spinWaveMag1D (x t : ℝ) : MagVec :=
  magVecOf ((3 / 5 : ℝ) * Real.cos (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t))
    ((3 / 5 : ℝ) * Real.sin (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t)) (4 / 5)

/-- Unfolds `spinWaveMag1D`. -/
theorem spinWaveMag1D_def (x t : ℝ) :
    spinWaveMag1D x t = magVecOf
      ((3 / 5 : ℝ) * Real.cos (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t))
      ((3 / 5 : ℝ) * Real.sin (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t)) (4 / 5) := rfl

/-- Lift of `spinWaveMag1D` to `EuclideanSpace ℝ (Fin 1) × ℝ` for box energy conservation. -/
noncomputable def spinWaveMagBox1D (p : EuclideanSpace ℝ (Fin 1) × ℝ) : MagVec :=
  spinWaveMag1D (p.1 0) p.2

/-- Unfolds `spinWaveMagBox1D`. -/
theorem spinWaveMagBox1D_def (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    spinWaveMagBox1D p = spinWaveMag1D (p.1 0) p.2 := rfl

/-- The 1D spin-wave solution lies on the unit sphere `‖m‖ = 1` everywhere. -/
theorem norm_spinWaveMag1D (x t : ℝ) : ‖spinWaveMag1D x t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, spinWaveMag1D, norm_sq_magVecOf]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t)
  nlinarith

/-- Spatial `1`-periodicity of `spinWaveMag1D`. -/
theorem spinWaveMag1D_periodic (x t : ℝ) : spinWaveMag1D (x + 1) t = spinWaveMag1D x t := by
  have hθ : 2 * Real.pi * (x + 1) + (16 * Real.pi ^ 2 / 5) * t =
      (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t) + 2 * Real.pi := by ring
  simp only [spinWaveMag1D, hθ, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma spinWaveMag1D_second_deriv (x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ spinWaveMag1D y t) x = magVecOf
      (-(12 * Real.pi ^ 2 / 5) * Real.cos (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t))
      (-(12 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t)) 0 := by
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z ↦ spinWaveMag1D z t)
      (magVecOf (-(6 * Real.pi / 5) * Real.sin (2 * Real.pi * y + (16 * Real.pi ^ 2 / 5) * t))
        ((6 * Real.pi / 5) * Real.cos (2 * Real.pi * y + (16 * Real.pi ^ 2 / 5) * t)) 0) y :=
    fun y ↦ by
      have hθ : HasDerivAt (fun z ↦ 2 * Real.pi * z + (16 * Real.pi ^ 2 / 5) * t)
          (2 * Real.pi) y := by
        simpa using ((hasDerivAt_id y).const_mul (2 * Real.pi)).add_const
          ((16 * Real.pi ^ 2 / 5) * t)
      refine (hasDerivAt_magVecOf ((hθ.cos).const_mul (3 / 5 : ℝ))
        ((hθ.sin).const_mul (3 / 5 : ℝ)) (hasDerivAt_const y (4 / 5 : ℝ))).congr_deriv ?_
      ext i; fin_cases i <;> simp <;> ring
  have hderiv1 : deriv (fun z ↦ spinWaveMag1D z t) = fun y ↦
      magVecOf (-(6 * Real.pi / 5) * Real.sin (2 * Real.pi * y + (16 * Real.pi ^ 2 / 5) * t))
        ((6 * Real.pi / 5) * Real.cos (2 * Real.pi * y + (16 * Real.pi ^ 2 / 5) * t)) 0 :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (deriv (fun z ↦ spinWaveMag1D z t))
      (magVecOf
        (-(12 * Real.pi ^ 2 / 5) * Real.cos (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t))
        (-(12 * Real.pi ^ 2 / 5) * Real.sin (2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * t))
        0) x := by
    rw [hderiv1]
    have hθ : HasDerivAt (fun z ↦ 2 * Real.pi * z + (16 * Real.pi ^ 2 / 5) * t)
        (2 * Real.pi) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).add_const
        ((16 * Real.pi ^ 2 / 5) * t)
    refine (hasDerivAt_magVecOf ((hθ.sin).const_mul (-(6 * Real.pi / 5 : ℝ)))
      ((hθ.cos).const_mul (6 * Real.pi / 5 : ℝ)) (hasDerivAt_const x (0 : ℝ))).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
  exact hd2.deriv

/-- `spinWaveMag1D` satisfies `∂_t m = -m × ∂_x² m` pointwise everywhere. -/
theorem hasDerivAt_spinWaveMag1D (x t : ℝ) :
    HasDerivAt (fun s ↦ spinWaveMag1D x s)
      (-magCross (spinWaveMag1D x t) (iteratedDeriv 2 (fun y ↦ spinWaveMag1D y t) x)) t := by
  have hθ : HasDerivAt (fun s ↦ 2 * Real.pi * x + (16 * Real.pi ^ 2 / 5) * s)
      (16 * Real.pi ^ 2 / 5) t := by
    simpa using ((hasDerivAt_id t).const_mul (16 * Real.pi ^ 2 / 5)).const_add (2 * Real.pi * x)
  refine (hasDerivAt_magVecOf ((hθ.cos).const_mul (3 / 5 : ℝ)) ((hθ.sin).const_mul (3 / 5 : ℝ))
    (hasDerivAt_const t (4 / 5 : ℝ))).congr_deriv ?_
  rw [spinWaveMag1D_second_deriv]
  ext i; fin_cases i <;> simp [spinWaveMag1D] <;> ring

/-- `spinWaveMag1D` is a global classical solution of the undamped LLG equation on `ℝ`. -/
theorem isUndampedLLGSolutionOn_spinWaveMag1D :
    IsUndampedLLGSolutionOn Set.univ spinWaveMag1D := fun x _ t ↦ by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  exact hasDerivAt_spinWaveMag1D x t

/-- `spinWaveMag1D` is a global classical solution of the zero-damping LLG equation on `ℝ`. -/
theorem isLLGSolutionOn_spinWaveMag1D : IsLLGSolutionOn 0 Set.univ spinWaveMag1D :=
  (isLLGSolutionOn_zero_iff_undamped Set.univ spinWaveMag1D).2
    isUndampedLLGSolutionOn_spinWaveMag1D

/-- `spinWaveMag1D` is spatially non-constant at `t = 0`. -/
theorem spinWaveMag1D_nonconstant : spinWaveMag1D 0 0 ≠ spinWaveMag1D (1 / 2) 0 := by
  intro h
  have h0 := congrArg (fun v : MagVec ↦ v 0) h
  have hlhs : spinWaveMag1D 0 0 0 = (3 / 5 : ℝ) := by
    rw [spinWaveMag1D_def, magVecOf_apply_zero]; norm_num
  have hrhs : spinWaveMag1D (1 / 2) 0 0 = -(3 / 5 : ℝ) := by
    rw [spinWaveMag1D_def, magVecOf_apply_zero,
      show 2 * Real.pi * (1 / 2 : ℝ) + (16 * Real.pi ^ 2 / 5) * 0 = Real.pi by ring, Real.cos_pi]
    ring
  rw [hlhs, hrhs] at h0
  norm_num at h0

/-- Smoothness (`C³`) of `spinWaveMagBox1D`. -/
theorem contDiff_spinWaveMagBox1D : ContDiff ℝ 3 spinWaveMagBox1D := by
  have hproj : ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0) :=
    (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_fst
  have hθ : ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      2 * Real.pi * p.1 0 + (16 * Real.pi ^ 2 / 5) * p.2) :=
    (contDiff_const.mul hproj).add (contDiff_const.mul contDiff_snd)
  exact contDiff_magVecOf (contDiff_const.mul hθ.cos) (contDiff_const.mul hθ.sin) contDiff_const

private lemma laplacian_euclid1_comp {g : ℝ → MagVec} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Laplacian.laplacian (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) x =
      iteratedDeriv 2 g (x 0) := by
  rw [laplacian_euclideanSpace_eq_sum, Fin.sum_univ_one]
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero
  have hcoord : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    contDiff_piLp_apply 2
  have hfd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) z)
      (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))) x) x :=
    (((hg.comp hcoord).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero x).hasFDerivAt
  have heval : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) z (EuclideanSpace.single 0 1))
      ((ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single 0 1)).comp
        (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))) x)) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ MagVec (EuclideanSpace.single 0 1)).hasFDerivAt.comp x hfd2
  have hderiv2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ deriv g (z 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv g) (x 0))).comp
        (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0)) x := by
    simpa [Function.comp_def] using
      (hg2 (x 0)).hasDerivAt.hasFDerivAt.comp x (PiLp.hasFDerivAt_apply 2 x 0)
  have heq_fn : (fun z : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) z (EuclideanSpace.single 0 1)) =
      fun z ↦ deriv g (z 0) := funext (fderiv_euclid1_coord0 hg1)
  rw [heq_fn] at heval
  have h0 := DFunLike.congr_fun (heval.unique hderiv2) (EuclideanSpace.single 0 1)
  simpa [iteratedDeriv_eq_iterate, PiLp.single_apply,
    ContinuousLinearMap.toSpanSingleton_apply_map_one] using h0

/-- `spinWaveMagBox1D` solves the undamped LLG equation globally on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isUndampedLLGSolutionOn_spinWaveMagBox1D :
    IsUndampedLLGSolutionOn Set.univ (fun x t ↦ spinWaveMagBox1D (x, t)) := fun x _ t ↦ by
  have hg : ContDiff ℝ 2 (fun y ↦ spinWaveMag1D y t) := by
    have hθ : ContDiff ℝ 2 (fun y : ℝ ↦ 2 * Real.pi * y + (16 * Real.pi ^ 2 / 5) * t) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    exact contDiff_magVecOf (contDiff_const.mul hθ.cos) (contDiff_const.mul hθ.sin) contDiff_const
  change HasDerivAt (fun s ↦ spinWaveMag1D (x 0) s)
    (-magCross (spinWaveMag1D (x 0) t)
      (Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 1) ↦ spinWaveMag1D (y 0) t) x)) t
  rw [laplacian_euclid1_comp hg x]
  exact hasDerivAt_spinWaveMag1D (x 0) t

/-- `spinWaveMagBox1D` solves the zero-damping LLG equation globally on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isLLGSolutionOn_spinWaveMagBox1D :
    IsLLGSolutionOn 0 Set.univ (fun x t ↦ spinWaveMagBox1D (x, t)) :=
  (isLLGSolutionOn_zero_iff_undamped Set.univ _).2 isUndampedLLGSolutionOn_spinWaveMagBox1D

/-- `spinWaveMagBox1D` satisfies periodic value and flux boundary conditions on `[0, 1]`. -/
theorem satisfiesPeriodicFluxBox_spinWaveMagBox1D (t : ℝ) :
    SatisfiesPeriodicFluxBox unitIntervalBox1D (fun x ↦ spinWaveMagBox1D (x, t)) := by
  intro i y _
  obtain rfl : i = 0 := Fin.eq_zero i
  have hup_val : (WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
      (unitIntervalBox1D.upper 0) y)) 0 = 1 := by simp [unitIntervalBox1D]
  have hlo_val : (WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
      (unitIntervalBox1D.lower 0) y)) 0 = 0 := by simp [unitIntervalBox1D]
  have hval : spinWaveMagBox1D
      (WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
        (unitIntervalBox1D.upper 0) y), t) =
      spinWaveMagBox1D
      (WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
        (unitIntervalBox1D.lower 0) y), t) := by
    change spinWaveMag1D ((WithLp.toLp 2 ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ)
      (unitIntervalBox1D.upper 0) y)) 0) t = spinWaveMag1D ((WithLp.toLp 2
      ((0 : Fin 1).insertNth (α := fun _ ↦ ℝ) (unitIntervalBox1D.lower 0) y)) 0) t
    rw [hup_val, hlo_val]
    simpa using spinWaveMag1D_periodic 0 t
  refine ⟨hval, ?_⟩
  have hg : Differentiable ℝ (fun r ↦ spinWaveMag1D r t) := by
    have hθ : ContDiff ℝ 1 (fun r : ℝ ↦ 2 * Real.pi * r + (16 * Real.pi ^ 2 / 5) * t) :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    exact (contDiff_magVecOf (contDiff_const.mul hθ.cos) (contDiff_const.mul hθ.sin)
      contDiff_const).differentiable one_ne_zero
  change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ spinWaveMag1D (w 0) t) _ _ =
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ spinWaveMag1D (w 0) t) _ _
  rw [fderiv_euclid1_coord0 hg, fderiv_euclid1_coord0 hg, hup_val, hlo_val]
  have hshift : (fun r ↦ spinWaveMag1D (r + 1) t) = fun r ↦ spinWaveMag1D r t :=
    funext fun r ↦ spinWaveMag1D_periodic r t
  have h0 : deriv (fun r ↦ spinWaveMag1D (r + 1) t) 0 = deriv (fun r ↦ spinWaveMag1D r t) 0 := by
    rw [hshift]
  rw [deriv_comp_add_const (fun r ↦ spinWaveMag1D r t) 1 0, zero_add] at h0
  exact h0

/-- Conservation of Dirichlet energy along the non-constant 1D periodic spin-wave solution. -/
theorem dirichletEnergyBox_conserved_spinWaveMagBox1D (t : ℝ) :
    dirichletEnergyBox unitIntervalBox1D (fun x ↦ spinWaveMagBox1D (x, t)) =
      dirichletEnergyBox unitIntervalBox1D (fun x ↦ spinWaveMagBox1D (x, 0)) :=
  dirichletEnergyBox_conserved_of_periodic unitIntervalBox1D contDiff_spinWaveMagBox1D
    (fun x _ s ↦ isUndampedLLGSolutionOn_spinWaveMagBox1D x trivial s)
    satisfiesPeriodicFluxBox_spinWaveMagBox1D t

end ExactSolutions

end Papers.arxiv_2603_17477

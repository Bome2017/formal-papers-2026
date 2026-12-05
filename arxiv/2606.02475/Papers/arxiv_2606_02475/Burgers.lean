module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Kasumba, Ronald Katende,
   "Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers",
   arXiv:2606.02475, https://arxiv.org/abs/2606.02475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ViscousBurgers
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Papers.arxiv_2606_02475.Framework
public import Papers.arxiv_2606_02475.Refinement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Viscous Burgers Full-Solver Experiment

Formalization under standard Lean axioms of §2.7 (One-Dimensional Burgers Full-Solver
Experiment) of Henry Kasumba and Ronald Katende, *"Physics-Informed Residuals for Adaptive Mesh
Refinement in Finite-Difference PDE Solvers"* (`arXiv:2606.02475`).

1. **Continuous viscous Burgers problem setup**: spatial domain `(0, 1) ⊂ ℝ¹`, time horizon
   `T = 1`, viscosity `ν_B = 0.01 / π`, initial condition `u₀(x) = -sin(π x)`, pointwise residual
   `burgersResidual`, space-time operator `burgersOp`, and cellwise squared indicator
   `burgersIndicatorSq` bridged directly to `TauCeti.PDE.viscousBurgersResidual`,
   `pointwiseResidual`, and `cellIndicatorSq`.
2. **Exact solution and non-solution witnesses**: `TauCeti.PDE.woodBurgersSol 2 burgersViscosity`
   satisfies the exact viscous Burgers PDE and homogeneous Dirichlet boundary conditions on
   `[0, 1] × [0, ∞)` with zero `burgersResidual` and zero `burgersIndicatorSq`, whereas the
   nonzero initial profile `x ↦ -sin(π x)` has strictly nonzero residual at `x = 1 / 2` and
   strictly positive `burgersIndicatorSq` on `(0, 1)`. (The paper's initial condition
   `-sin(π x)` evolves via a Cole–Hopf integral solved numerically; Wood's closed-form solution
   solves the identical PDE and homogeneous Dirichlet boundary conditions at `ν = ν_B`.)
3. **Nonuniform 1D finite-volume / finite-difference semi-discretisation**: genuine nonuniform
   partition carrier `NonuniformGrid1D N` (`0 < N`, strictly monotone edges from `0` to `1`),
   cell widths summing to `1`, embedding into `AxisBox 1` meshes with `HasDisjointInteriors`
   and total volume `1`, quadratic flux `u^2 / 2` with Lipschitz bound, Rusanov interface flux
   with consistency and monotonicity under local wave-speed bounds, conservative convective
   operator with exact boundary-flux telescoping, symmetric nonuniform face-gradient diffusion
   with exact discrete integration-by-parts energy dissipation and uniform 3-point stencil
   specialization, and benchmark parameters (`48`, `900`, `120`, `1e-6`, `1e-8`, `192`).

## Main declarations

- **Continuous setup**: `burgersViscosity`, `burgersViscosity_pos`, `burgersDomain`,
  `burgersTimeHorizon`, `isPdeDomain_burgers`, `burgersInit`, `burgersResidual`,
  `burgersResidual_eq_viscousBurgersResidual`, `burgersOp`, `pointwiseResidual_burgersOp`,
  `burgersIndicatorSq`, `burgersIndicator`, `burgersIndicatorSq_eq_cellIndicatorSq`.
- **PDE witnesses**: `isDirichletViscousBurgersOn_woodBurgersSol_burgers`,
  `burgersResidual_woodBurgersSol_eq_zero`, `burgersIndicatorSq_woodBurgersSol_eq_zero`,
  `burgersResidual_burgersInit_half`, `burgersIndicatorSq_burgersInit_pos`,
  `exists_burgers_pinn_residual_witness`.
- **Nonuniform 1D mesh**: `NonuniformGrid1D`, `NonuniformGrid1D.cellWidth`,
  `NonuniformGrid1D.cellWidth_pos`, `NonuniformGrid1D.sum_cellWidth_eq_one`,
  `NonuniformGrid1D.cellCenter`, `NonuniformGrid1D.strictMono_cellCenter`,
  `NonuniformGrid1D.faceSpacing`, `NonuniformGrid1D.faceSpacing_pos`,
  `NonuniformGrid1D.toAxisBox`, `NonuniformGrid1D.toMesh`,
  `NonuniformGrid1D.hasDisjointInteriors_toMesh`, `NonuniformGrid1D.meshTotalVolume_toMesh`,
  `NonuniformGrid1D.uniform`.
- **Fluxes & semi-discretisation**: `burgersConvFlux`, `abs_burgersConvFlux_sub_le`,
  `burgersRusanovFlux`, `burgersRusanovFlux_diag`, `burgersRusanovFlux_mono_left`,
  `burgersRusanovFlux_anti_right`, `burgersFaceFlux`, `burgersFVConvective`,
  `sum_cellWidth_mul_burgersFVConvective`, `burgersFVDiffusive`,
  `sum_cellWidth_mul_u_mul_burgersFVDiffusive_eq`,
  `sum_cellWidth_mul_u_mul_burgersFVDiffusive_nonpos`,
  `sum_cellWidth_mul_u_mul_burgersFVDiffusive_eq_zero_iff`,
  `burgersFVDiffusive_uniform_interior`, `burgersFVSemiDiscreteRHS`.
- **Benchmark parameters & witnesses**: `burgersInitCells`, `burgersRefCells`, `burgersTimeSteps`,
  `burgersBdfRtol`, `burgersBdfAtol`, `burgersInitGrid`, `burgersRefGrid`,
  `burgersInitGrid_toMesh_eq_uniformGrid`, `card_refineMesh_burgersInitGrid_two`,
  `exists_nonuniformGrid1D_dissipation_witness`.

## Source correspondence

From `arxiv_final_copy.tex` (§2.7, lines 479–531):

- `\eqref{eq:exp_burgers_pde}`–`\eqref{eq:exp_burgers_viscosity}`: `burgersDomain`,
  `burgersTimeHorizon`, `burgersInit`, `burgersViscosity`, `burgersResidual`.
- `\eqref{eq:exp_burgers_residual}`–`\eqref{eq:exp_burgers_indicator}`: `burgersOp`,
  `burgersIndicatorSq`, `burgersIndicator`, `burgersIndicatorSq_eq_cellIndicatorSq`.
- Nonuniform Rusanov finite-volume / finite-difference solver (lines 528–530):
  `NonuniformGrid1D`, `burgersConvFlux`, `burgersRusanovFlux`, `burgersFVConvective`,
  `burgersFVDiffusive`, `burgersFVSemiDiscreteRHS`, `burgersInitCells`, `burgersRefCells`,
  `burgersTimeSteps`, `burgersBdfRtol`, `burgersBdfAtol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02475

/-! ### 1. Continuous Viscous Burgers Problem Setup and Residual Indicator -/

section ContinuousBurgers

/-- Prescribed viscosity `ν_B = 0.01 / π` for the 1D Burgers experiment. -/
noncomputable def burgersViscosity : ℝ := 0.01 / Real.pi

/-- Definitional expansion of `burgersViscosity`. -/
lemma burgersViscosity_def : burgersViscosity = 0.01 / Real.pi := rfl

/-- The prescribed Burgers viscosity `0.01 / π` is strictly positive. -/
theorem burgersViscosity_pos : 0 < burgersViscosity := by
  rw [burgersViscosity_def]
  exact div_pos (by norm_num) Real.pi_pos

/-- Spatial domain `Ω_B = (0, 1) ⊂ ℝ¹` for the 1D Burgers experiment. -/
def burgersDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 < x 0 ∧ x 0 < 1}

/-- Definitional expansion of `burgersDomain`. -/
lemma burgersDomain_def :
    burgersDomain = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} := rfl

/-- Membership characterization for `burgersDomain`. -/
@[simp, grind =]
lemma mem_burgersDomain_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ burgersDomain ↔ 0 < x 0 ∧ x 0 < 1 := Iff.rfl

/-- Final time horizon `T_B = 1` for the 1D Burgers experiment. -/
def burgersTimeHorizon : ℝ := 1

/-- Definitional expansion of `burgersTimeHorizon`. -/
lemma burgersTimeHorizon_def : burgersTimeHorizon = 1 := rfl

/-- The Burgers time horizon `T_B = 1` is strictly positive. -/
theorem burgersTimeHorizon_pos : 0 < burgersTimeHorizon := by
  rw [burgersTimeHorizon_def]; norm_num

/-- `burgersDomain` and `burgersTimeHorizon` satisfy the general PDE domain conditions
`IsPdeDomain 1 burgersDomain burgersTimeHorizon`. -/
theorem isPdeDomain_burgers : IsPdeDomain 1 burgersDomain burgersTimeHorizon := by
  rw [isPdeDomain_iff]
  refine ⟨le_rfl, by norm_num, ?_, burgersTimeHorizon_pos⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [mem_burgersDomain_iff] at hx
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

/-- Initial data `u₀(x) = -sin(π x)` for the 1D Burgers experiment. -/
noncomputable def burgersInit (x : ℝ) : ℝ := -Real.sin (Real.pi * x)

/-- Definitional expansion of `burgersInit`. -/
lemma burgersInit_def : burgersInit = fun x ↦ -Real.sin (Real.pi * x) := rfl

/-- Pointwise evaluation of `burgersInit`. -/
@[simp, grind =]
lemma burgersInit_apply (x : ℝ) : burgersInit x = -Real.sin (Real.pi * x) := rfl

/-- Left Dirichlet compatibility of the Burgers initial data: `u₀(0) = 0`. -/
theorem burgersInit_zero : burgersInit 0 = 0 := by
  rw [burgersInit_apply]; simp

/-- Right Dirichlet compatibility of the Burgers initial data: `u₀(1) = 0`. -/
theorem burgersInit_one : burgersInit 1 = 0 := by
  rw [burgersInit_apply]; simp

/-- Midpoint value `u₀(1 / 2) = -1` of the Burgers initial data. -/
theorem burgersInit_half : burgersInit (1 / 2) = -1 := by
  rw [burgersInit_apply, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]

/-- Non-triviality witness: `burgersInit (1 / 2) ≠ 0`. -/
theorem burgersInit_half_ne_zero : burgersInit (1 / 2) ≠ 0 := by
  rw [burgersInit_half]; norm_num

/-- Pointwise viscous Burgers PDE residual `∂_t u + u ∂_x u - ν ∂_{xx} u`. -/
noncomputable def burgersResidual (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x -
    ν * deriv (deriv (fun y ↦ u y t)) x

/-- Definitional expansion of `burgersResidual`. -/
lemma burgersResidual_def (ν : ℝ) (u : ℝ → ℝ → ℝ) :
    burgersResidual ν u = fun x t ↦
      deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x -
        ν * deriv (deriv (fun y ↦ u y t)) x := rfl

/-- Pointwise evaluation of `burgersResidual`. -/
@[simp, grind =]
lemma burgersResidual_apply (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersResidual ν u x t =
      deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x -
        ν * deriv (deriv (fun y ↦ u y t)) x := rfl

/-- Exact algebraic equivalence between `burgersResidual` and `TauCeti.PDE.viscousBurgersResidual`.
-/
theorem burgersResidual_eq_viscousBurgersResidual (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersResidual ν u x t = TauCeti.PDE.viscousBurgersResidual ν u x t := by
  rw [burgersResidual_apply, TauCeti.PDE.viscousBurgersResidual_apply]
  ring

/-- Vanishing of `burgersResidual` is equivalent to `∂_t u = ν ∂_{xx} u - u ∂_x u`. -/
@[grind =]
theorem burgersResidual_eq_zero_iff (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    burgersResidual ν u x t = 0 ↔
      deriv (fun s ↦ u x s) t = TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ u y t) x := by
  rw [burgersResidual_eq_viscousBurgersResidual]
  exact TauCeti.PDE.viscousBurgersResidual_eq_zero_iff ν u x t

/-- Space-time `EuclideanSpace ℝ (Fin 1)` differential operator implementing `burgersResidual`
in the framework of `Framework.pointwiseResidual`. -/
noncomputable def burgersOp (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1))
    (xt : EuclideanSpace ℝ (Fin 1) × ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦
    burgersResidual ν (fun y s ↦ u (WithLp.toLp 2 fun _ : Fin 1 ↦ y, s) 0) (xt.1 0) xt.2

/-- Definitional expansion of `burgersOp`. -/
lemma burgersOp_def (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1))
    (xt : EuclideanSpace ℝ (Fin 1) × ℝ) :
    burgersOp ν u xt =
      WithLp.toLp 2 fun _ : Fin 1 ↦
        burgersResidual ν (fun y s ↦ u (WithLp.toLp 2 fun _ : Fin 1 ↦ y, s) 0) (xt.1 0) xt.2 :=
  rfl

/-- Coordinate evaluation of `burgersOp`. -/
@[simp, grind =]
lemma burgersOp_apply (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1))
    (xt : EuclideanSpace ℝ (Fin 1) × ℝ) (i : Fin 1) :
    burgersOp ν u xt i =
      burgersResidual ν (fun y s ↦ u (WithLp.toLp 2 fun _ : Fin 1 ↦ y, s) 0) (xt.1 0) xt.2 :=
  rfl

/-- Pointwise evaluation of `pointwiseResidual (burgersOp ν) 0` on the space-time lift of a
scalar field `u : ℝ → ℝ → ℝ` equals `burgersResidual ν u (x 0) t`. -/
theorem pointwiseResidual_burgersOp (ν : ℝ) (u : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    pointwiseResidual (burgersOp ν) 0
        (fun xt ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u (xt.1 0) xt.2) (x, t) 0 =
      burgersResidual ν u (x 0) t := by
  rw [pointwiseResidual_apply, Pi.zero_apply, sub_zero, burgersOp_apply]

/-- Squared cellwise PINN residual indicator `(η_K^B)^2 = |K| ∑_m ω_m |r^B(x_m, t_m)|^2` on a
1D interval cell `K : AxisBox 1`. -/
noncomputable def burgersIndicatorSq {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : ι → ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  K.volume * ∑ m : ι, ω m * (burgersResidual ν u ((pts m).1 0) (pts m).2) ^ 2

/-- Definitional expansion of `burgersIndicatorSq`. -/
lemma burgersIndicatorSq_def {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : ι → ℝ) (u : ℝ → ℝ → ℝ) :
    burgersIndicatorSq ν K pts ω u =
      K.volume * ∑ m : ι, ω m * (burgersResidual ν u ((pts m).1 0) (pts m).2) ^ 2 := rfl

/-- Cellwise PINN residual indicator `η_K^B = √((η_K^B)^2)` on `K : AxisBox 1`. -/
noncomputable def burgersIndicator {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : ι → ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (burgersIndicatorSq ν K pts ω u)

/-- Definitional expansion of `burgersIndicator`. -/
lemma burgersIndicator_def {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : ι → ℝ) (u : ℝ → ℝ → ℝ) :
    burgersIndicator ν K pts ω u = Real.sqrt (burgersIndicatorSq ν K pts ω u) := rfl

/-- Direct bridge equating `burgersIndicatorSq` with `cellIndicatorSq` of `pointwiseResidual
(burgersOp ν) 0` on `K.toOpens`. -/
theorem burgersIndicatorSq_eq_cellIndicatorSq {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : ι → ℝ) (u : ℝ → ℝ → ℝ) :
    burgersIndicatorSq ν K pts ω u =
      cellIndicatorSq K.toOpens pts ω
        (pointwiseResidual (burgersOp ν) 0
          (fun xt ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u (xt.1 0) xt.2)) := by
  rw [burgersIndicatorSq_def, cellIndicatorSq_def, K.volume_eq_measureReal]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  congr 1
  rw [← pointwiseResidual_burgersOp ν u (pts m).1 (pts m).2]

/-- Direct bridge equating `burgersIndicator` with `cellIndicator`. -/
theorem burgersIndicator_eq_cellIndicator {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : ι → ℝ) (u : ℝ → ℝ → ℝ) :
    burgersIndicator ν K pts ω u =
      cellIndicator K.toOpens pts ω
        (pointwiseResidual (burgersOp ν) 0
          (fun xt ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u (xt.1 0) xt.2)) := by
  rw [burgersIndicator_def, cellIndicator_def, burgersIndicatorSq_eq_cellIndicatorSq]

/-- Nonnegativity of `burgersIndicatorSq` under nonnegative quadrature weights. -/
theorem burgersIndicatorSq_nonneg {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) {ω : ι → ℝ} (hω : ∀ m, 0 ≤ ω m)
    (u : ℝ → ℝ → ℝ) : 0 ≤ burgersIndicatorSq ν K pts ω u := by
  rw [burgersIndicatorSq_eq_cellIndicatorSq]
  exact cellIndicatorSq_nonneg K.toOpens pts hω _

/-- Vanishing of `burgersResidual` at every probe point makes `burgersIndicatorSq` vanish. -/
theorem burgersIndicatorSq_eq_zero_of_residual_zero {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : ι → ℝ) {u : ℝ → ℝ → ℝ}
    (hr : ∀ m, burgersResidual ν u ((pts m).1 0) (pts m).2 = 0) :
    burgersIndicatorSq ν K pts ω u = 0 := by
  rw [burgersIndicatorSq_def]
  have hzero : ∑ m : ι, ω m * (burgersResidual ν u ((pts m).1 0) (pts m).2) ^ 2 = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      have hm : burgersResidual ν u ((pts m).1 0) (pts m).2 = 0 := hr m
      change ω m * (burgersResidual ν u ((pts m).1 0) (pts m).2) ^ 2 = 0
      rw [hm]
      ring
  rw [hzero, mul_zero]

/-- Exact-zero equivalence for `burgersIndicatorSq` with strictly positive weights. -/
theorem burgersIndicatorSq_eq_zero_iff {ι : Type*} [Fintype ι] (ν : ℝ) (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) {ω : ι → ℝ} (hω : ∀ m, 0 < ω m)
    (u : ℝ → ℝ → ℝ) :
    burgersIndicatorSq ν K pts ω u = 0 ↔
      ∀ m, burgersResidual ν u ((pts m).1 0) (pts m).2 = 0 := by
  rw [burgersIndicatorSq_def, mul_eq_zero, or_iff_right K.volume_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ mul_nonneg (hω m).le (sq_nonneg _)]
  refine ⟨fun h m ↦ ?_, fun h m _ ↦ ?_⟩
  · have hm := h m (Finset.mem_univ m)
    rw [mul_eq_zero, or_iff_right (hω m).ne', sq_eq_zero_iff] at hm
    exact hm
  · have hm : burgersResidual ν u ((pts m).1 0) (pts m).2 = 0 := h m
    change ω m * (burgersResidual ν u ((pts m).1 0) (pts m).2) ^ 2 = 0
    rw [hm]
    ring

end ContinuousBurgers

/-! ### 2. Exact Solution and Positive/Negative Residual Witnesses -/

section BurgersWitnesses

/-- Wood's smooth solution with `α = 2` and `ν = burgersViscosity` satisfies the viscous Burgers
PDE and homogeneous Dirichlet boundary conditions on `[0, 1] × [0, ∞)`. -/
theorem isDirichletViscousBurgersOn_woodBurgersSol_burgers :
    TauCeti.PDE.IsDirichletViscousBurgersOn burgersViscosity
      (TauCeti.PDE.woodBurgersSol 2 burgersViscosity) (Set.Ici 0) :=
  TauCeti.PDE.isDirichletViscousBurgersOn_woodBurgersSol one_lt_two burgersViscosity_pos
    Set.Subset.rfl

/-- `TauCeti.PDE.woodBurgersSol 2 burgersViscosity` has identically zero `burgersResidual`
throughout `(0, 1) × [0, ∞)`. -/
theorem burgersResidual_woodBurgersSol_eq_zero {x t : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 ≤ t) :
    burgersResidual burgersViscosity (TauCeti.PDE.woodBurgersSol 2 burgersViscosity) x t = 0 := by
  rw [burgersResidual_eq_viscousBurgersResidual]
  have hsol := (TauCeti.PDE.isDirichletViscousBurgersOn_iff.mp
    isDirichletViscousBurgersOn_woodBurgersSol_burgers).1
  exact ((TauCeti.PDE.isClassicalViscousBurgersOn_iff.mp hsol).2 x hx t ht).2.2.2

/-- For any cell `K : AxisBox 1`, any probe points in `(0, 1) × [0, ∞)`, and any weights `ω`,
Wood's exact solution has vanishing `burgersIndicatorSq`. -/
theorem burgersIndicatorSq_woodBurgersSol_eq_zero {ι : Type*} [Fintype ι] (K : AxisBox 1)
    (pts : ι → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : ι → ℝ)
    (hpts : ∀ m, (pts m).1 ∈ burgersDomain ∧ 0 ≤ (pts m).2) :
    burgersIndicatorSq burgersViscosity K pts ω
      (TauCeti.PDE.woodBurgersSol 2 burgersViscosity) = 0 := by
  refine burgersIndicatorSq_eq_zero_of_residual_zero burgersViscosity K pts ω fun m ↦ ?_
  have hm := hpts m
  rw [mem_burgersDomain_iff] at hm
  exact burgersResidual_woodBurgersSol_eq_zero hm.1 hm.2

private lemma hasDerivAt_burgersInit (x : ℝ) :
    HasDerivAt burgersInit (-Real.pi * Real.cos (Real.pi * x)) x := by
  have hfn : burgersInit = fun y ↦ -Real.sin (Real.pi * y) := rfl
  rw [hfn]
  have hinner : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  exact ((Real.hasDerivAt_sin (Real.pi * x)).comp x hinner).neg.congr_deriv (by ring)

private lemma hasDerivAt_deriv_burgersInit (x : ℝ) :
    HasDerivAt (deriv burgersInit) (Real.pi ^ 2 * Real.sin (Real.pi * x)) x := by
  have heq : deriv burgersInit = fun y ↦ -Real.pi * Real.cos (Real.pi * y) :=
    funext fun y ↦ (hasDerivAt_burgersInit y).deriv
  rw [heq]
  have hinner : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  exact (((Real.hasDerivAt_cos (Real.pi * x)).comp x hinner).const_mul (-Real.pi)).congr_deriv
    (by ring)

/-- Exact evaluation of `burgersResidual` for the static initial profile `(x, t) ↦ burgersInit x`
at `(1 / 2, t)`: the residual equals `-0.01 * π ≠ 0`. -/
theorem burgersResidual_burgersInit_half (t : ℝ) :
    burgersResidual burgersViscosity (fun x _ ↦ burgersInit x) (1 / 2) t = -(0.01 * Real.pi) := by
  rw [burgersResidual_apply]
  have ht0 : deriv (fun _ : ℝ ↦ burgersInit (1 / 2)) t = 0 := deriv_const _ _
  have hx1 : deriv burgersInit (1 / 2) = 0 := by
    rw [(hasDerivAt_burgersInit (1 / 2)).deriv,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
  have hx2 : deriv (deriv burgersInit) (1 / 2) = Real.pi ^ 2 := by
    rw [(hasDerivAt_deriv_burgersInit (1 / 2)).deriv,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  rw [ht0, hx1, hx2, burgersViscosity_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- On the unit cell `AxisBox.unit 1` with midpoint probe `(1 / 2, 1 / 2)` and unit weight `1`,
the static profile `burgersInit` yields strictly positive `burgersIndicatorSq`. -/
theorem burgersIndicatorSq_burgersInit_pos :
    let K : AxisBox 1 := AxisBox.unit 1
    let pts : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ :=
      fun _ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / 2, 1 / 2)
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    burgersIndicatorSq burgersViscosity K pts ω (fun x _ ↦ burgersInit x) =
        (0.01 * Real.pi) ^ 2 ∧
      0 < burgersIndicatorSq burgersViscosity K pts ω (fun x _ ↦ burgersInit x) := by
  intro K pts ω
  have hvol : K.volume = 1 := by
    rw [AxisBox.volume_def, Fin.prod_univ_one]
    change (1 : ℝ) - 0 = 1
    ring
  have hval : burgersIndicatorSq burgersViscosity K pts ω (fun x _ ↦ burgersInit x) =
      (0.01 * Real.pi) ^ 2 := by
    rw [burgersIndicatorSq_def, hvol, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hpt : (pts 0).1 0 = 1 / 2 := rfl
    have htm : (pts 0).2 = 1 / 2 := rfl
    have hw : ω 0 = 1 := rfl
    rw [hpt, htm, hw, burgersResidual_burgersInit_half]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Combined non-vacuity and separation witness for the continuous Burgers residual indicator:
on `K = AxisBox.unit 1`, Wood's exact Dirichlet solution has zero residual everywhere on `(0, 1)`
and zero `burgersIndicatorSq`, whereas `u(x, t) = -sin(π x)` has strictly positive
`burgersIndicatorSq`. -/
theorem exists_burgers_pinn_residual_witness :
    ∃ (K : AxisBox 1) (pts : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ) (ω : Fin 1 → ℝ)
      (u_exact u_bad : ℝ → ℝ → ℝ),
      (∀ m, (pts m).1 ∈ burgersDomain ∧ 0 ≤ (pts m).2) ∧
      (∀ m, 0 < ω m) ∧ (∑ m : Fin 1, ω m = 1) ∧
      TauCeti.PDE.IsDirichletViscousBurgersOn burgersViscosity u_exact (Set.Ici 0) ∧
      u_exact (1 / 2) 0 ≠ 0 ∧
      burgersIndicatorSq burgersViscosity K pts ω u_exact = 0 ∧
      0 < burgersIndicatorSq burgersViscosity K pts ω u_bad := by
  let K : AxisBox 1 := AxisBox.unit 1
  let pts : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ :=
    fun _ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / 2, 1 / 2)
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨K, pts, ω, TauCeti.PDE.woodBurgersSol 2 burgersViscosity, fun x _ ↦ burgersInit x,
    fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, fun _ ↦ by norm_num, by simp [ω],
    isDirichletViscousBurgersOn_woodBurgersSol_burgers,
    TauCeti.PDE.woodBurgersSol_half_zero_ne_zero one_lt_two burgersViscosity_pos, ?_,
    burgersIndicatorSq_burgersInit_pos.2⟩
  exact burgersIndicatorSq_woodBurgersSol_eq_zero K pts ω
    fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

end BurgersWitnesses

/-! ### 3. Nonuniform 1D Grid Carrier and Disjoint `AxisBox 1` Embedding -/

section NonuniformGrid1DSection

/-- Genuine nonuniform 1D mesh carrier on `[0, 1]` with `N > 0` cells and strictly increasing
interface coordinates `0 = x₀ < x₁ < ⋯ < x_N = 1`. -/
@[ext]
structure NonuniformGrid1D (N : ℕ) where
  /-- Strictly positive cell count `N > 0`. -/
  pos_cells : 0 < N
  /-- Interface coordinates `x₀, …, x_N`. -/
  edges : Fin (N + 1) → ℝ
  /-- Left boundary endpoint `x₀ = 0`. -/
  edges_zero : edges 0 = 0
  /-- Right boundary endpoint `x_N = 1`. -/
  edges_last : edges (Fin.last N) = 1
  /-- Strict monotonicity of the interface coordinates. -/
  strictMono_edges : StrictMono edges

/-- Width `h_j = x_{j+1} - x_j` of cell `j : Fin N` in a 1D nonuniform grid `g`. -/
def NonuniformGrid1D.cellWidth {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) : ℝ :=
  g.edges j.succ - g.edges j.castSucc

/-- Definitional expansion of `NonuniformGrid1D.cellWidth`. -/
lemma NonuniformGrid1D.cellWidth_def {N : ℕ} (g : NonuniformGrid1D N) :
    g.cellWidth = fun j ↦ g.edges j.succ - g.edges j.castSucc := rfl

/-- Pointwise evaluation of `NonuniformGrid1D.cellWidth`. -/
@[simp, grind =]
lemma NonuniformGrid1D.cellWidth_apply {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) :
    g.cellWidth j = g.edges j.succ - g.edges j.castSucc := rfl

/-- Every cell width `h_j` of a `NonuniformGrid1D` is strictly positive. -/
theorem NonuniformGrid1D.cellWidth_pos {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) :
    0 < g.cellWidth j :=
  sub_pos.mpr (g.strictMono_edges Fin.castSucc_lt_succ)

private lemma fin_sum_sub_succ : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
    ∑ j : Fin N, (f j.succ - f j.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_succ n (fun k ↦ f k.castSucc)
    have hsucc : ∀ j : Fin n, j.succ.castSucc = j.castSucc.succ := fun j ↦ by ext; rfl
    simp only [hsucc] at ih
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [ih, hlast, h0]
    ring

/-- The cell widths of any `NonuniformGrid1D N` partition `[0, 1]` and sum to `1`. -/
theorem NonuniformGrid1D.sum_cellWidth_eq_one {N : ℕ} (g : NonuniformGrid1D N) :
    ∑ j : Fin N, g.cellWidth j = 1 := by
  simp_rw [NonuniformGrid1D.cellWidth_apply]
  rw [fin_sum_sub_succ, g.edges_last, g.edges_zero, sub_zero]

/-- Midpoint cell center `x_{j + 1/2} = (x_j + x_{j+1}) / 2` of cell `j : Fin N`. -/
noncomputable def NonuniformGrid1D.cellCenter {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) : ℝ :=
  (g.edges j.castSucc + g.edges j.succ) / 2

/-- Definitional expansion of `NonuniformGrid1D.cellCenter`. -/
lemma NonuniformGrid1D.cellCenter_def {N : ℕ} (g : NonuniformGrid1D N) :
    g.cellCenter = fun j ↦ (g.edges j.castSucc + g.edges j.succ) / 2 := rfl

/-- Pointwise evaluation of `NonuniformGrid1D.cellCenter`. -/
@[simp, grind =]
lemma NonuniformGrid1D.cellCenter_apply {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) :
    g.cellCenter j = (g.edges j.castSucc + g.edges j.succ) / 2 := rfl

/-- Every cell center lies strictly between its left and right cell edges. -/
theorem NonuniformGrid1D.edges_lt_cellCenter_lt {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) :
    g.edges j.castSucc < g.cellCenter j ∧ g.cellCenter j < g.edges j.succ := by
  have h : g.edges j.castSucc < g.edges j.succ := g.strictMono_edges Fin.castSucc_lt_succ
  rw [NonuniformGrid1D.cellCenter_apply]
  exact ⟨by linarith, by linarith⟩

/-- Every cell center lies strictly inside `(0, 1)`. -/
theorem NonuniformGrid1D.cellCenter_mem_Ioo {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) :
    0 < g.cellCenter j ∧ g.cellCenter j < 1 := by
  have hj := g.edges_lt_cellCenter_lt j
  have h0 : g.edges 0 ≤ g.edges j.castSucc :=
    g.strictMono_edges.monotone (Fin.zero_le j.castSucc)
  have h1 : g.edges j.succ ≤ g.edges (Fin.last N) :=
    g.strictMono_edges.monotone (Fin.le_last j.succ)
  rw [g.edges_zero] at h0
  rw [g.edges_last] at h1
  exact ⟨lt_of_le_of_lt h0 hj.1, lt_of_lt_of_le hj.2 h1⟩

/-- Cell centers of a `NonuniformGrid1D` are strictly increasing with index `j`. -/
theorem NonuniformGrid1D.strictMono_cellCenter {N : ℕ} (g : NonuniformGrid1D N) :
    StrictMono g.cellCenter := by
  intro j₁ j₂ hlt
  have h1 := (g.edges_lt_cellCenter_lt j₁).2
  have h2 := (g.edges_lt_cellCenter_lt j₂).1
  have hle : j₁.succ ≤ j₂.castSucc := by
    change (j₁ : ℕ) + 1 ≤ (j₂ : ℕ)
    exact Fin.lt_def.mp hlt
  exact lt_trans h1 ((g.strictMono_edges.monotone hle).trans_lt h2)

/-- Symmetric face-center distance `δ_k` at interface `k : Fin (N + 1)`: distance from `0` to
the first cell center at `k = 0`, distance between adjacent cell centers `c_k - c_{k-1}` at
interior faces `0 < k < N`, and distance from the last cell center to `1` at `k = N`. -/
noncomputable def NonuniformGrid1D.faceSpacing {N : ℕ} (g : NonuniformGrid1D N)
    (k : Fin (N + 1)) : ℝ :=
  if h0 : (k : ℕ) = 0 then g.cellCenter ⟨0, g.pos_cells⟩
  else if hk : (k : ℕ) < N then
    g.cellCenter ⟨k, hk⟩ - g.cellCenter ⟨(k : ℕ) - 1, by omega⟩
  else 1 - g.cellCenter ⟨N - 1, Nat.sub_lt g.pos_cells zero_lt_one⟩

/-- Definitional expansion of `NonuniformGrid1D.faceSpacing`. -/
lemma NonuniformGrid1D.faceSpacing_def {N : ℕ} (g : NonuniformGrid1D N) (k : Fin (N + 1)) :
    g.faceSpacing k =
      if h0 : (k : ℕ) = 0 then g.cellCenter ⟨0, g.pos_cells⟩
      else if hk : (k : ℕ) < N then
        g.cellCenter ⟨k, hk⟩ - g.cellCenter ⟨(k : ℕ) - 1, by omega⟩
      else 1 - g.cellCenter ⟨N - 1, Nat.sub_lt g.pos_cells zero_lt_one⟩ := rfl

/-- Every face-center spacing `g.faceSpacing k` is strictly positive. -/
theorem NonuniformGrid1D.faceSpacing_pos {N : ℕ} (g : NonuniformGrid1D N) (k : Fin (N + 1)) :
    0 < g.faceSpacing k := by
  rw [NonuniformGrid1D.faceSpacing_def]
  split_ifs with h0 hk
  · exact (g.cellCenter_mem_Ioo ⟨0, g.pos_cells⟩).1
  · exact sub_pos.mpr (g.strictMono_cellCenter (by change (k : ℕ) - 1 < (k : ℕ); omega))
  · exact sub_pos.mpr (g.cellCenter_mem_Ioo ⟨N - 1, Nat.sub_lt g.pos_cells zero_lt_one⟩).2

/-- At every interior interface `0 < k < N`, the symmetric face-center spacing equals the
average of the two adjacent cell widths `(h_{k-1} + h_k) / 2`. -/
theorem NonuniformGrid1D.faceSpacing_interior_eq {N : ℕ} (g : NonuniformGrid1D N)
    {k : Fin (N + 1)} (hk0 : 0 < (k : ℕ)) (hkN : (k : ℕ) < N) :
    g.faceSpacing k =
      (g.cellWidth ⟨(k : ℕ) - 1, by omega⟩ + g.cellWidth ⟨k, hkN⟩) / 2 := by
  rw [NonuniformGrid1D.faceSpacing_def, dite_eq_right (Nat.ne_of_gt hk0), dite_eq_left hkN,
    NonuniformGrid1D.cellCenter_apply, NonuniformGrid1D.cellCenter_apply,
    NonuniformGrid1D.cellWidth_apply, NonuniformGrid1D.cellWidth_apply]
  have hmid : (⟨k, hkN⟩ : Fin N).castSucc = (⟨(k : ℕ) - 1, by omega⟩ : Fin N).succ := by
    ext; simp; omega
  rw [hmid]
  ring

/-- View cell `j : Fin N` of `g : NonuniformGrid1D N` as a 1D hyperrectangular cell `AxisBox 1`.
-/
def NonuniformGrid1D.toAxisBox {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) : AxisBox 1 where
  lower _ := g.edges j.castSucc
  upper _ := g.edges j.succ
  lower_lt_upper _ := g.strictMono_edges Fin.castSucc_lt_succ

/-- Lower endpoint of `(g.toAxisBox j)`. -/
@[simp, grind =]
lemma NonuniformGrid1D.toAxisBox_lower {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) (i : Fin 1) :
    (g.toAxisBox j).lower i = g.edges j.castSucc := rfl

/-- Upper endpoint of `(g.toAxisBox j)`. -/
@[simp, grind =]
lemma NonuniformGrid1D.toAxisBox_upper {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) (i : Fin 1) :
    (g.toAxisBox j).upper i = g.edges j.succ := rfl

/-- Volume of `g.toAxisBox j` equals `g.cellWidth j`. -/
theorem NonuniformGrid1D.toAxisBox_volume {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) :
    (g.toAxisBox j).volume = g.cellWidth j := by
  rw [AxisBox.volume_def, Fin.prod_univ_one, NonuniformGrid1D.cellWidth_apply]
  rfl

/-- Distinct cell indices yield distinct `AxisBox 1` cells. -/
theorem NonuniformGrid1D.toAxisBox_injective {N : ℕ} (g : NonuniformGrid1D N) :
    Function.Injective g.toAxisBox := by
  intro j₁ j₂ heq
  have hlow : (g.toAxisBox j₁).lower 0 = (g.toAxisBox j₂).lower 0 := by rw [heq]
  simp only [NonuniformGrid1D.toAxisBox_lower] at hlow
  exact Fin.castSucc_injective N (g.strictMono_edges.injective hlow)

/-- Finite mesh `Finset (AxisBox 1)` induced by a `NonuniformGrid1D N`. -/
noncomputable def NonuniformGrid1D.toMesh {N : ℕ} (g : NonuniformGrid1D N) :
    Finset (AxisBox 1) :=
  Finset.univ.image g.toAxisBox

/-- Definitional expansion of `NonuniformGrid1D.toMesh`. -/
lemma NonuniformGrid1D.toMesh_def {N : ℕ} (g : NonuniformGrid1D N) :
    g.toMesh = Finset.univ.image g.toAxisBox := rfl

/-- Membership characterization for `NonuniformGrid1D.toMesh`. -/
@[simp, grind =]
lemma NonuniformGrid1D.mem_toMesh_iff {N : ℕ} {g : NonuniformGrid1D N} {K : AxisBox 1} :
    K ∈ g.toMesh ↔ ∃ j : Fin N, g.toAxisBox j = K := by
  simp [NonuniformGrid1D.toMesh_def]

/-- `g.toMesh` has cardinality `N`. -/
@[simp]
theorem NonuniformGrid1D.card_toMesh {N : ℕ} (g : NonuniformGrid1D N) : g.toMesh.card = N := by
  rw [NonuniformGrid1D.toMesh_def, Finset.card_image_of_injective _ g.toAxisBox_injective,
    Finset.card_univ, Fintype.card_fin]

/-- Cells of `g.toMesh` have pairwise disjoint open interiors. -/
theorem NonuniformGrid1D.hasDisjointInteriors_toMesh {N : ℕ} (g : NonuniformGrid1D N) :
    HasDisjointInteriors g.toMesh := by
  rw [hasDisjointInteriors_iff]
  intro K₁ h₁ K₂ h₂ hne
  obtain ⟨j₁, rfl⟩ := NonuniformGrid1D.mem_toMesh_iff.mp h₁
  obtain ⟨j₂, rfl⟩ := NonuniformGrid1D.mem_toMesh_iff.mp h₂
  have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg g.toAxisBox h)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁0 := (AxisBox.mem_toOpens_iff.mp hx₁) 0
  have h₂0 := (AxisBox.mem_toOpens_iff.mp hx₂) 0
  simp only [NonuniformGrid1D.toAxisBox_lower, NonuniformGrid1D.toAxisBox_upper] at h₁0 h₂0
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
  · have hle : j₁.succ ≤ j₂.castSucc := by change (j₁ : ℕ) + 1 ≤ (j₂ : ℕ); exact hlt
    have hed := g.strictMono_edges.monotone hle
    linarith
  · have hle : j₂.succ ≤ j₁.castSucc := by change (j₂ : ℕ) + 1 ≤ (j₁ : ℕ); exact hgt
    have hed := g.strictMono_edges.monotone hle
    linarith

/-- Total volume covered by `g.toMesh` equals `1`. -/
theorem NonuniformGrid1D.meshTotalVolume_toMesh {N : ℕ} (g : NonuniformGrid1D N) :
    meshTotalVolume g.toMesh = 1 := by
  rw [meshTotalVolume_def, NonuniformGrid1D.toMesh_def,
    Finset.sum_image fun j₁ _ j₂ _ h ↦ g.toAxisBox_injective h]
  simp_rw [NonuniformGrid1D.toAxisBox_volume]
  exact g.sum_cellWidth_eq_one

/-- Canonical uniform `N`-cell grid on `[0, 1]` as a `NonuniformGrid1D N`. -/
noncomputable def NonuniformGrid1D.uniform (N : ℕ) (hN : 0 < N) : NonuniformGrid1D N where
  pos_cells := hN
  edges k := (k : ℝ) / N
  edges_zero := by simp
  edges_last := by
    have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    simp [hN0]
  strictMono_edges k₁ k₂ hlt := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hlt)) hNpos

@[simp, grind =]
lemma NonuniformGrid1D.uniform_edges {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    (NonuniformGrid1D.uniform N hN).edges k = (k : ℝ) / N := rfl

/-- Cell width on `NonuniformGrid1D.uniform N hN` equals `1 / N`. -/
theorem NonuniformGrid1D.uniform_cellWidth {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (NonuniformGrid1D.uniform N hN).cellWidth j = 1 / (N : ℝ) := by
  rw [NonuniformGrid1D.cellWidth_apply]
  change (((j.succ : ℕ) : ℝ) / N) - (((j.castSucc : ℕ) : ℝ) / N) = 1 / (N : ℝ)
  simp [Fin.val_succ, Fin.val_castSucc]
  ring

/-- Interior face-center spacing on `NonuniformGrid1D.uniform N hN` equals `1 / N`. -/
theorem NonuniformGrid1D.uniform_faceSpacing_interior {N : ℕ} (hN : 0 < N)
    {k : Fin (N + 1)} (hk0 : 0 < (k : ℕ)) (hkN : (k : ℕ) < N) :
    (NonuniformGrid1D.uniform N hN).faceSpacing k = 1 / (N : ℝ) := by
  rw [NonuniformGrid1D.faceSpacing_def, dite_eq_right (Nat.ne_of_gt hk0), dite_eq_left hkN]
  simp only [NonuniformGrid1D.cellCenter_apply, NonuniformGrid1D.uniform, Fin.val_succ,
    Fin.val_castSucc]
  have hk_sub : ((k : ℕ) - 1 : ℕ) + 1 = (k : ℕ) := by omega
  push_cast
  have hk1 : (((k : ℕ) - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk0, Nat.cast_one]
  rw [hk1]
  ring

end NonuniformGrid1DSection

/-! ### 4. Rusanov Convective Operator and Nonuniform Diffusive Operator -/

section FiniteVolumeDiscretisation

/-- Quadratic Burgers convective flux `f_B(u) = u^2 / 2`. -/
noncomputable def burgersConvFlux (u : ℝ) : ℝ := u ^ 2 / 2

/-- Definitional expansion of `burgersConvFlux`. -/
lemma burgersConvFlux_def : burgersConvFlux = fun u ↦ u ^ 2 / 2 := rfl

/-- Pointwise evaluation of `burgersConvFlux`. -/
@[simp, grind =]
lemma burgersConvFlux_apply (u : ℝ) : burgersConvFlux u = u ^ 2 / 2 := rfl

/-- Derivative of `burgersConvFlux` at `u` equals `u`. -/
theorem hasDerivAt_burgersConvFlux (u : ℝ) : HasDerivAt burgersConvFlux u u := by
  have hfn : burgersConvFlux = fun y ↦ y * y / 2 := by
    ext y; rw [burgersConvFlux_apply]; ring
  rw [hfn]
  exact (((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const (2 : ℝ)).congr_deriv
    (by simp only [id_eq]; ring)

/-- Local Lipschitz bound for `burgersConvFlux`: `|u^2/2 - v^2/2| ≤ M * |u - v|` whenever
`|u| ≤ M` and `|v| ≤ M`. -/
theorem abs_burgersConvFlux_sub_le {M u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |burgersConvFlux u - burgersConvFlux v| ≤ M * |u - v| := by
  rw [burgersConvFlux_apply, burgersConvFlux_apply,
    show u ^ 2 / 2 - v ^ 2 / 2 = ((u + v) / 2) * (u - v) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have htri : |u + v| ≤ |u| + |v| := abs_add_le u v
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Rusanov (local Lax–Friedrichs) numerical flux for Burgers:
`F(α, u_L, u_R) = (u_L^2/2 + u_R^2/2) / 2 - (α / 2) * (u_R - u_L)`. -/
noncomputable def burgersRusanovFlux (α uL uR : ℝ) : ℝ :=
  _root_.rusanovFlux burgersConvFlux α uL uR

/-- Definitional expansion of `burgersRusanovFlux`. -/
lemma burgersRusanovFlux_def (α uL uR : ℝ) :
    burgersRusanovFlux α uL uR = _root_.rusanovFlux burgersConvFlux α uL uR := rfl

/-- Closed-form algebraic evaluation of `burgersRusanovFlux`. -/
@[simp, grind =]
lemma burgersRusanovFlux_apply (α uL uR : ℝ) :
    burgersRusanovFlux α uL uR = (1 / 2 : ℝ) * (uL ^ 2 / 2 + uR ^ 2 / 2) - (α / 2) * (uR - uL) := by
  rw [burgersRusanovFlux_def, _root_.rusanovFlux_def, burgersConvFlux_apply, burgersConvFlux_apply]

/-- Consistency of `burgersRusanovFlux` along the diagonal `u_L = u_R = w`. -/
theorem burgersRusanovFlux_diag (α w : ℝ) : burgersRusanovFlux α w w = burgersConvFlux w := by
  rw [burgersRusanovFlux_def, _root_.rusanovFlux_diag]

/-- Local Rusanov wave-speed bound `α_loc(u_L, u_R) = max |u_L| |u_R|`. -/
def burgersWaveSpeed (uL uR : ℝ) : ℝ := max |uL| |uR|

/-- Definitional expansion of `burgersWaveSpeed`. -/
lemma burgersWaveSpeed_def (uL uR : ℝ) : burgersWaveSpeed uL uR = max |uL| |uR| := rfl

/-- Nonnegativity of `burgersWaveSpeed`. -/
theorem burgersWaveSpeed_nonneg (uL uR : ℝ) : 0 ≤ burgersWaveSpeed uL uR :=
  le_max_of_le_left (abs_nonneg uL)

/-- Under the local wave-speed condition `|u_L|, |u_R| ≤ α`, `burgersWaveSpeed` bounds the jump
ratio of `burgersConvFlux`. -/
theorem abs_burgersConvFlux_sub_le_waveSpeed (uL uR : ℝ) :
    |burgersConvFlux uL - burgersConvFlux uR| ≤ burgersWaveSpeed uL uR * |uL - uR| :=
  abs_burgersConvFlux_sub_le (le_max_left _ _) (le_max_right _ _)

/-- Monotonicity of `burgersRusanovFlux α` in its first (left) argument `u_L` whenever
`max |u_L₁| |u_L₂| ≤ α`. -/
theorem burgersRusanovFlux_mono_left {α uL₁ uL₂ uR : ℝ}
    (hα : burgersWaveSpeed uL₁ uL₂ ≤ α) (hle : uL₁ ≤ uL₂) :
    burgersRusanovFlux α uL₁ uR ≤ burgersRusanovFlux α uL₂ uR := by
  have h1 : |uL₁| ≤ α := (le_max_left _ _).trans hα
  have h2 : |uL₂| ≤ α := (le_max_right _ _).trans hα
  have hb1 : -α ≤ uL₁ := (abs_le.mp h1).1
  have hb2 : -α ≤ uL₂ := (abs_le.mp h2).1
  rw [burgersRusanovFlux_apply, burgersRusanovFlux_apply, ← sub_nonneg]
  have hid : (1 / 2 : ℝ) * (uL₂ ^ 2 / 2 + uR ^ 2 / 2) - α / 2 * (uR - uL₂) -
      ((1 / 2 : ℝ) * (uL₁ ^ 2 / 2 + uR ^ 2 / 2) - α / 2 * (uR - uL₁)) =
      (uL₂ - uL₁) * ((uL₁ + α) / 4 + (uL₂ + α) / 4) := by ring
  rw [hid]
  exact mul_nonneg (sub_nonneg.mpr hle) (by linarith)

/-- Antitonicity (nonincreasing property) of `burgersRusanovFlux α` in its second (right) argument
`u_R` whenever `max |u_R₁| |u_R₂| ≤ α`. -/
theorem burgersRusanovFlux_anti_right {α uL uR₁ uR₂ : ℝ}
    (hα : burgersWaveSpeed uR₁ uR₂ ≤ α) (hle : uR₁ ≤ uR₂) :
    burgersRusanovFlux α uL uR₂ ≤ burgersRusanovFlux α uL uR₁ := by
  have h1 : |uR₁| ≤ α := (le_max_left _ _).trans hα
  have h2 : |uR₂| ≤ α := (le_max_right _ _).trans hα
  have hb1 : uR₁ ≤ α := (abs_le.mp h1).2
  have hb2 : uR₂ ≤ α := (abs_le.mp h2).2
  rw [burgersRusanovFlux_apply, burgersRusanovFlux_apply, ← sub_nonneg]
  have hid : (1 / 2 : ℝ) * (uL ^ 2 / 2 + uR₁ ^ 2 / 2) - α / 2 * (uR₁ - uL) -
      ((1 / 2 : ℝ) * (uL ^ 2 / 2 + uR₂ ^ 2 / 2) - α / 2 * (uR₂ - uL)) =
      (uR₂ - uR₁) * ((α - uR₁) / 4 + (α - uR₂) / 4) := by ring
  rw [hid]
  exact mul_nonneg (sub_nonneg.mpr hle) (by linarith)

/-- Left state at cell interface `k : Fin (N + 1)` with homogeneous Dirichlet ghost value `0` at
`k = 0`. -/
def burgersLeftState {N : ℕ} (u : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  if h0 : (k : ℕ) = 0 then 0 else u ⟨(k : ℕ) - 1, by omega⟩

/-- Definitional expansion of `burgersLeftState`. -/
lemma burgersLeftState_def {N : ℕ} (u : Fin N → ℝ) (k : Fin (N + 1)) :
    burgersLeftState u k = if h0 : (k : ℕ) = 0 then 0 else u ⟨(k : ℕ) - 1, by omega⟩ := rfl

@[simp, grind =]
lemma burgersLeftState_zero {N : ℕ} (u : Fin N → ℝ) : burgersLeftState u 0 = 0 := by
  rw [burgersLeftState_def]; simp

@[simp, grind =]
lemma burgersLeftState_succ {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    burgersLeftState u j.succ = u j := by
  rw [burgersLeftState_def, dite_eq_right (by simp)]
  exact congrArg u (Fin.ext (by simp))

/-- Right state at cell interface `k : Fin (N + 1)` with homogeneous Dirichlet ghost value `0` at
`k = Fin.last N`. -/
def burgersRightState {N : ℕ} (u : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  if hk : (k : ℕ) < N then u ⟨k, hk⟩ else 0

/-- Definitional expansion of `burgersRightState`. -/
lemma burgersRightState_def {N : ℕ} (u : Fin N → ℝ) (k : Fin (N + 1)) :
    burgersRightState u k = if hk : (k : ℕ) < N then u ⟨k, hk⟩ else 0 := rfl

@[simp, grind =]
lemma burgersRightState_last {N : ℕ} (u : Fin N → ℝ) :
    burgersRightState u (Fin.last N) = 0 := by
  rw [burgersRightState_def]
  simp

@[simp, grind =]
lemma burgersRightState_castSucc {N : ℕ} (u : Fin N → ℝ) (j : Fin N) :
    burgersRightState u j.castSucc = u j := by
  have hlt : (j.castSucc : ℕ) < N := j.isLt
  rw [burgersRightState_def, dite_eq_left hlt]
  rfl

/-- Local Rusanov convective flux evaluated at cell interface `k : Fin (N + 1)` using local wave
speed `max |u_L| |u_R|` and homogeneous Dirichlet ghost values `0` at `x = 0` and `x = 1`. -/
noncomputable def burgersFaceFlux {N : ℕ} (u : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  let uL := burgersLeftState u k
  let uR := burgersRightState u k
  burgersRusanovFlux (burgersWaveSpeed uL uR) uL uR

/-- Definitional expansion of `burgersFaceFlux`. -/
lemma burgersFaceFlux_def {N : ℕ} (u : Fin N → ℝ) (k : Fin (N + 1)) :
    burgersFaceFlux u k =
      burgersRusanovFlux (burgersWaveSpeed (burgersLeftState u k) (burgersRightState u k))
        (burgersLeftState u k) (burgersRightState u k) := rfl

/-- Left boundary interface flux at `x = 0` (`k = 0`) uses ghost state `0`. -/
theorem burgersFaceFlux_zero {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    burgersFaceFlux u 0 =
      burgersRusanovFlux |u ⟨0, hN⟩| 0 (u ⟨0, hN⟩) := by
  rw [burgersFaceFlux_def, burgersLeftState_zero]
  have hR : burgersRightState u 0 = u ⟨0, hN⟩ := by
    have h0 : (0 : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := rfl
    rw [h0, burgersRightState_castSucc]
  rw [hR, burgersWaveSpeed_def, abs_zero, max_eq_right (abs_nonneg _)]

/-- Right boundary interface flux at `x = 1` (`k = Fin.last N`) uses ghost state `0`. -/
theorem burgersFaceFlux_last {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    burgersFaceFlux u (Fin.last N) =
      burgersRusanovFlux |u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩|
        (u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) 0 := by
  rw [burgersFaceFlux_def, burgersRightState_last]
  have hL : burgersLeftState u (Fin.last N) = u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
    have hlast : Fin.last N = (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ := by
      ext; simp; omega
    rw [hlast, burgersLeftState_succ]
  rw [hL, burgersWaveSpeed_def, abs_zero, max_eq_left (abs_nonneg _)]

/-- Nonuniform conservative finite-volume convective operator
`((F_{j+1/2} - F_{j-1/2}) / h_j)` approximating `∂_x (u^2 / 2)` on `g : NonuniformGrid1D N`. -/
noncomputable def burgersFVConvective {N : ℕ} (g : NonuniformGrid1D N) (u : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  (burgersFaceFlux u j.succ - burgersFaceFlux u j.castSucc) / g.cellWidth j

/-- Definitional expansion of `burgersFVConvective`. -/
lemma burgersFVConvective_def {N : ℕ} (g : NonuniformGrid1D N) (u : Fin N → ℝ) :
    burgersFVConvective g u =
      fun j ↦ (burgersFaceFlux u j.succ - burgersFaceFlux u j.castSucc) / g.cellWidth j := rfl

/-- Pointwise evaluation of `burgersFVConvective`. -/
@[simp, grind =]
lemma burgersFVConvective_apply {N : ℕ} (g : NonuniformGrid1D N) (u : Fin N → ℝ) (j : Fin N) :
    burgersFVConvective g u j =
      (burgersFaceFlux u j.succ - burgersFaceFlux u j.castSucc) / g.cellWidth j := rfl

/-- Exact discrete conservation / mass-balance telescoping theorem: summing `h_j` times the
nonuniform conservative convective operator over all cells cancels every interior flux and reduces
strictly to the two boundary fluxes `F_N - F_0`. -/
theorem sum_cellWidth_mul_burgersFVConvective {N : ℕ} (g : NonuniformGrid1D N) (u : Fin N → ℝ) :
    ∑ j : Fin N, g.cellWidth j * burgersFVConvective g u j =
      burgersFaceFlux u (Fin.last N) - burgersFaceFlux u 0 := by
  have hterm : ∀ j : Fin N,
      g.cellWidth j * burgersFVConvective g u j =
        burgersFaceFlux u j.succ - burgersFaceFlux u j.castSucc := fun j ↦ by
    rw [burgersFVConvective_apply, mul_div_cancel₀ _ (g.cellWidth_pos j).ne']
  simp_rw [hterm]
  exact fin_sum_sub_succ N (burgersFaceFlux u)

/-- Zero state has zero convective flux and zero convective divergence. -/
theorem burgersFVConvective_zero {N : ℕ} (g : NonuniformGrid1D N) (j : Fin N) :
    burgersFVConvective g 0 j = 0 := by
  have hf : ∀ k : Fin (N + 1), burgersFaceFlux 0 k = 0 := fun k ↦ by
    rw [burgersFaceFlux_def]
    have hL : burgersLeftState (0 : Fin N → ℝ) k = 0 := by
      rw [burgersLeftState_def]; split_ifs <;> rfl
    have hR : burgersRightState (0 : Fin N → ℝ) k = 0 := by
      rw [burgersRightState_def]; split_ifs <;> rfl
    rw [hL, hR, burgersRusanovFlux_apply]; ring
  rw [burgersFVConvective_apply, hf, hf, sub_zero, zero_div]

/-- Diffusive face flux `ν * (u_R - u_L) / δ_k` at interface `k : Fin (N + 1)` with homogeneous
Dirichlet ghost values `0` at `x = 0` and `x = 1`. -/
noncomputable def burgersDiffFaceFlux {N : ℕ} (δ : Fin (N + 1) → ℝ) (ν : ℝ) (u : Fin N → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  ν * (burgersRightState u k - burgersLeftState u k) / δ k

/-- Definitional expansion of `burgersDiffFaceFlux`. -/
lemma burgersDiffFaceFlux_def {N : ℕ} (δ : Fin (N + 1) → ℝ) (ν : ℝ) (u : Fin N → ℝ)
    (k : Fin (N + 1)) :
    burgersDiffFaceFlux δ ν u k = ν * (burgersRightState u k - burgersLeftState u k) / δ k := rfl

/-- Nonuniform diffusive face-gradient operator `((F^d_{j+1/2} - F^d_{j-1/2}) / h_j)`
approximating `ν ∂_{xx} u` on `g : NonuniformGrid1D N` with face spacings `δ` and homogeneous
Dirichlet boundary ghost values `0`. -/
noncomputable def burgersFVDiffusive {N : ℕ} (g : NonuniformGrid1D N) (δ : Fin (N + 1) → ℝ)
    (ν : ℝ) (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  (burgersDiffFaceFlux δ ν u j.succ - burgersDiffFaceFlux δ ν u j.castSucc) / g.cellWidth j

/-- Definitional expansion of `burgersFVDiffusive`. -/
lemma burgersFVDiffusive_def {N : ℕ} (g : NonuniformGrid1D N) (δ : Fin (N + 1) → ℝ) (ν : ℝ)
    (u : Fin N → ℝ) :
    burgersFVDiffusive g δ ν u = fun j ↦
      (burgersDiffFaceFlux δ ν u j.succ - burgersDiffFaceFlux δ ν u j.castSucc) /
        g.cellWidth j := rfl

/-- Pointwise evaluation of `burgersFVDiffusive`. -/
@[simp, grind =]
lemma burgersFVDiffusive_apply {N : ℕ} (g : NonuniformGrid1D N) (δ : Fin (N + 1) → ℝ) (ν : ℝ)
    (u : Fin N → ℝ) (j : Fin N) :
    burgersFVDiffusive g δ ν u j =
      (burgersDiffFaceFlux δ ν u j.succ - burgersDiffFaceFlux δ ν u j.castSucc) /
        g.cellWidth j := rfl

private lemma sum_leftState_mul_eq_sum_succ {N : ℕ} (u : Fin N → ℝ) (F : Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), burgersLeftState u k * F k = ∑ j : Fin N, u j * F j.succ := by
  rw [Fin.sum_univ_succ]
  have h0 : burgersLeftState u 0 * F 0 = 0 := by rw [burgersLeftState_zero, zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [burgersLeftState_succ]

private lemma sum_rightState_mul_eq_sum_castSucc {N : ℕ} (u : Fin N → ℝ) (F : Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), burgersRightState u k * F k = ∑ j : Fin N, u j * F j.castSucc := by
  rw [Fin.sum_univ_castSucc]
  have hlast : burgersRightState u (Fin.last N) * F (Fin.last N) = 0 := by
    rw [burgersRightState_last, zero_mul]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [burgersRightState_castSucc]

/-- Exact discrete integration-by-parts identity for the nonuniform diffusive operator with
homogeneous Dirichlet ghost values:
`∑_j h_j u_j (L_ν u)_j = -ν ∑_k (u_{R,k} - u_{L,k})^2 / δ_k`. -/
theorem sum_cellWidth_mul_u_mul_burgersFVDiffusive_eq {N : ℕ} (g : NonuniformGrid1D N)
    (δ : Fin (N + 1) → ℝ) (ν : ℝ) (u : Fin N → ℝ) :
    ∑ j : Fin N, g.cellWidth j * u j * burgersFVDiffusive g δ ν u j =
      -ν * ∑ k : Fin (N + 1), (burgersRightState u k - burgersLeftState u k) ^ 2 / δ k := by
  have hterm : ∀ j : Fin N,
      g.cellWidth j * u j * burgersFVDiffusive g δ ν u j =
        u j * burgersDiffFaceFlux δ ν u j.succ -
          u j * burgersDiffFaceFlux δ ν u j.castSucc := fun j ↦ by
    rw [burgersFVDiffusive_apply, mul_assoc, mul_comm (u j), ← mul_assoc,
      mul_div_cancel₀ _ (g.cellWidth_pos j).ne']
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← sum_leftState_mul_eq_sum_succ,
    ← sum_rightState_mul_eq_sum_castSucc, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [burgersDiffFaceFlux_def]
  ring

/-- Discrete energy dissipation: whenever `0 ≤ ν` and `0 < δ k` for every interface `k`,
`∑_j h_j u_j (L_ν u)_j ≤ 0`. -/
theorem sum_cellWidth_mul_u_mul_burgersFVDiffusive_nonpos {N : ℕ} (g : NonuniformGrid1D N)
    {δ : Fin (N + 1) → ℝ} (hδ : ∀ k, 0 < δ k) {ν : ℝ} (hν : 0 ≤ ν) (u : Fin N → ℝ) :
    ∑ j : Fin N, g.cellWidth j * u j * burgersFVDiffusive g δ ν u j ≤ 0 := by
  rw [sum_cellWidth_mul_u_mul_burgersFVDiffusive_eq]
  have hsum : 0 ≤ ∑ k : Fin (N + 1), (burgersRightState u k - burgersLeftState u k) ^ 2 / δ k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hδ k).le
  nlinarith

private lemma eq_zero_of_all_face_jumps_zero {N : ℕ} {u : Fin N → ℝ}
    (h : ∀ k : Fin (N + 1), burgersRightState u k = burgersLeftState u k) : u = 0 := by
  have hnat : ∀ k : ℕ, (hk : k < N) → u ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := h 0
      rw [burgersLeftState_zero] at h0
      have h0lt : ((0 : Fin (N + 1)) : ℕ) < N := by simp [hk]
      have hR : burgersRightState u 0 = u ⟨0, hk⟩ := by
        rw [burgersRightState_def, dite_eq_left h0lt]
        rfl
      exact hR ▸ h0
    | succ k ih =>
      intro hk
      have hstep := h ⟨k + 1, by omega⟩
      have hR : burgersRightState u ⟨k + 1, by omega⟩ = u ⟨k + 1, hk⟩ := by
        rw [burgersRightState_def, dite_eq_left hk]
      have hL : burgersLeftState u ⟨k + 1, by omega⟩ = u ⟨k, by omega⟩ := by
        rw [burgersLeftState_def, dite_eq_right (by simp)]
        rfl
      rw [hR, hL] at hstep
      exact hstep.trans (ih (by omega))
  funext j
  exact hnat j.1 j.isLt

/-- Strict energy dissipation / definiteness: when `0 < ν` and `0 < δ k` for all `k`, the
discrete diffusive quadratic form vanishes if and only if `u = 0`. -/
theorem sum_cellWidth_mul_u_mul_burgersFVDiffusive_eq_zero_iff {N : ℕ} (g : NonuniformGrid1D N)
    {δ : Fin (N + 1) → ℝ} (hδ : ∀ k, 0 < δ k) {ν : ℝ} (hν : 0 < ν) (u : Fin N → ℝ) :
    ∑ j : Fin N, g.cellWidth j * u j * burgersFVDiffusive g δ ν u j = 0 ↔ u = 0 := by
  rw [sum_cellWidth_mul_u_mul_burgersFVDiffusive_eq, neg_mul, neg_eq_zero, mul_eq_zero,
    or_iff_right hν.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hδ k).le]
  refine ⟨fun h ↦ eq_zero_of_all_face_jumps_zero fun k ↦ ?_, fun hu k _ ↦ ?_⟩
  · have hk := h k (Finset.mem_univ k)
    rw [div_eq_zero_iff, or_iff_left (hδ k).ne', sq_eq_zero_iff, sub_eq_zero] at hk
    exact hk
  · subst hu
    have hL : burgersLeftState (0 : Fin N → ℝ) k = 0 := by
      rw [burgersLeftState_def]; split_ifs <;> rfl
    have hR : burgersRightState (0 : Fin N → ℝ) k = 0 := by
      rw [burgersRightState_def]; split_ifs <;> rfl
    simp [hL, hR]

/-- Specialization of `burgersFVDiffusive` to a uniform grid `h = 1 / N` with canonical
cell-center face spacings `faceSpacing`: at every interior cell `0 < j` and `j + 1 < N`, it
recovers the classical 3-point stencil `ν * (u_{j+1} - 2 u_j + u_{j-1}) / h^2`. -/
theorem burgersFVDiffusive_uniform_interior {N : ℕ} (hN : 0 < N) (ν : ℝ) (u : Fin N → ℝ)
    {j : Fin N} (hj0 : 0 < (j : ℕ)) (hjN : (j : ℕ) + 1 < N) :
    let g := NonuniformGrid1D.uniform N hN
    let h : ℝ := 1 / (N : ℝ)
    burgersFVDiffusive g g.faceSpacing ν u j =
      ν * (u ⟨(j : ℕ) + 1, hjN⟩ - 2 * u j + u ⟨(j : ℕ) - 1, by omega⟩) / h ^ 2 := by
  intro g h
  have hwid : g.cellWidth j = h := NonuniformGrid1D.uniform_cellWidth hN j
  have hδ_succ : g.faceSpacing j.succ = h :=
    NonuniformGrid1D.uniform_faceSpacing_interior hN (by simp) hjN
  have hδ_cast : g.faceSpacing j.castSucc = h :=
    NonuniformGrid1D.uniform_faceSpacing_interior hN hj0 j.isLt
  have hL_cast : burgersLeftState u j.castSucc = u ⟨(j : ℕ) - 1, by omega⟩ := by
    rw [burgersLeftState_def, dite_eq_right (by simp; omega)]
    rfl
  have hR_succ : burgersRightState u j.succ = u ⟨(j : ℕ) + 1, hjN⟩ := by
    have hlt : (j.succ : ℕ) < N := by simp [hjN]
    rw [burgersRightState_def, dite_eq_left hlt]
    rfl
  rw [burgersFVDiffusive_apply, burgersDiffFaceFlux_def, burgersDiffFaceFlux_def,
    burgersLeftState_succ, burgersRightState_castSucc, hL_cast, hR_succ, hδ_succ, hδ_cast, hwid]
  have hh : h ≠ 0 := by
    dsimp only [h]
    positivity
  field_simp
  ring

/-- Complete semi-discrete finite-volume / finite-difference ODE right-hand side
`du_j/dt = -burgersFVConvective g u j + burgersFVDiffusive g δ ν u j`. -/
noncomputable def burgersFVSemiDiscreteRHS {N : ℕ} (g : NonuniformGrid1D N) (δ : Fin (N + 1) → ℝ)
    (ν : ℝ) (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  -burgersFVConvective g u j + burgersFVDiffusive g δ ν u j

/-- Definitional expansion of `burgersFVSemiDiscreteRHS`. -/
lemma burgersFVSemiDiscreteRHS_def {N : ℕ} (g : NonuniformGrid1D N) (δ : Fin (N + 1) → ℝ)
    (ν : ℝ) (u : Fin N → ℝ) :
    burgersFVSemiDiscreteRHS g δ ν u =
      fun j ↦ -burgersFVConvective g u j + burgersFVDiffusive g δ ν u j := rfl

/-- Pointwise evaluation of `burgersFVSemiDiscreteRHS`. -/
@[simp, grind =]
lemma burgersFVSemiDiscreteRHS_apply {N : ℕ} (g : NonuniformGrid1D N) (δ : Fin (N + 1) → ℝ)
    (ν : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    burgersFVSemiDiscreteRHS g δ ν u j =
      -burgersFVConvective g u j + burgersFVDiffusive g δ ν u j := rfl

end FiniteVolumeDiscretisation

/-! ### 5. Experimental Discretization Parameters and Nonuniform/Uniform Witnesses -/

section BenchmarkParametersAndWitnesses

/-- Initial uniform Burgers mesh cell count `48`. -/
def burgersInitCells : ℕ := 48
/-- Definitional value of `burgersInitCells`. -/
lemma burgersInitCells_def : burgersInitCells = 48 := rfl

/-- High-resolution uniform Burgers reference mesh cell count `900`. -/
def burgersRefCells : ℕ := 900
/-- Definitional value of `burgersRefCells`. -/
lemma burgersRefCells_def : burgersRefCells = 900 := rfl

/-- Number of stored temporal snapshots `120` on `[0, 1]` for the reference solve. -/
def burgersTimeSteps : ℕ := 120
/-- Definitional value of `burgersTimeSteps`. -/
lemma burgersTimeSteps_def : burgersTimeSteps = 120 := rfl

/-- Relative tolerance `10^{-6}` of the BDF time integrator. -/
def burgersBdfRtol : ℝ := 1e-6
/-- Definitional value of `burgersBdfRtol`. -/
lemma burgersBdfRtol_def : burgersBdfRtol = 1e-6 := rfl

/-- Absolute tolerance `10^{-8}` of the BDF time integrator. -/
def burgersBdfAtol : ℝ := 1e-8
/-- Definitional value of `burgersBdfAtol`. -/
lemma burgersBdfAtol_def : burgersBdfAtol = 1e-8 := rfl

/-- Initial `48`-cell uniform `NonuniformGrid1D` for the Burgers experiment. -/
noncomputable def burgersInitGrid : NonuniformGrid1D burgersInitCells :=
  NonuniformGrid1D.uniform burgersInitCells (by norm_num [burgersInitCells_def])

/-- Definitional expansion of `burgersInitGrid`. -/
lemma burgersInitGrid_def :
    burgersInitGrid =
      NonuniformGrid1D.uniform burgersInitCells (by norm_num [burgersInitCells_def]) := rfl

/-- Reference `900`-cell uniform `NonuniformGrid1D` for the Burgers experiment. -/
noncomputable def burgersRefGrid : NonuniformGrid1D burgersRefCells :=
  NonuniformGrid1D.uniform burgersRefCells (by norm_num [burgersRefCells_def])

/-- Definitional expansion of `burgersRefGrid`. -/
lemma burgersRefGrid_def :
    burgersRefGrid =
      NonuniformGrid1D.uniform burgersRefCells (by norm_num [burgersRefCells_def]) := rfl

/-- Bridge showing that `NonuniformGrid1D.uniform N hN`'s embedded mesh `toMesh` coincides
exactly with `Refinement.uniformGrid` on `(0, 1)`. -/
theorem NonuniformGrid1D.uniform_toMesh_eq_uniformGrid {N : ℕ} (hN : 0 < N) :
    (NonuniformGrid1D.uniform N hN).toMesh =
      uniformGrid (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) N hN := by
  have hcell : ∀ j : Fin N,
      (NonuniformGrid1D.uniform N hN).toAxisBox j =
        uniformGridCell (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
          (fun _ ↦ zero_lt_one) N hN (fun _ ↦ j) := fun j ↦ by
    ext i
    · fin_cases i
      simp only [NonuniformGrid1D.toAxisBox_lower, uniformGridCell_lower, NonuniformGrid1D.uniform,
        Fin.val_castSucc]
      ring
    · fin_cases i
      simp only [NonuniformGrid1D.toAxisBox_upper, uniformGridCell_upper, NonuniformGrid1D.uniform,
        Fin.val_succ]
      push_cast
      ring
  ext K
  rw [NonuniformGrid1D.mem_toMesh_iff, mem_uniformGrid_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨fun _ ↦ j, (hcell j).symm.trans hj⟩, fun ⟨idx, hidx⟩ ↦ ⟨idx 0, ?_⟩⟩
  rw [hcell (idx 0)]
  have hidx_eq : (fun _ : Fin 1 ↦ idx 0) = idx := by funext i; fin_cases i; rfl
  rw [hidx_eq]
  exact hidx

/-- Exact correspondence between `burgersInitGrid.toMesh` and `uniformGrid` with `48` cells. -/
theorem burgersInitGrid_toMesh_eq_uniformGrid :
    burgersInitGrid.toMesh =
      uniformGrid (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) 48 (by norm_num) := by
  change (NonuniformGrid1D.uniform 48 (by norm_num)).toMesh = _
  exact NonuniformGrid1D.uniform_toMesh_eq_uniformGrid (by norm_num)

/-- Cardinality of `burgersInitGrid.toMesh` equals `48`. -/
theorem card_burgersInitGrid_toMesh : burgersInitGrid.toMesh.card = 48 := by
  rw [burgersInitGrid_def, NonuniformGrid1D.card_toMesh, burgersInitCells_def]

/-- `burgersInitGrid.toMesh` has pairwise disjoint open cell interiors. -/
theorem hasDisjointInteriors_burgersInitGrid_toMesh :
    HasDisjointInteriors burgersInitGrid.toMesh :=
  burgersInitGrid.hasDisjointInteriors_toMesh

/-- `burgersInitGrid.toMesh` covers total volume `1`. -/
theorem meshTotalVolume_burgersInitGrid_toMesh :
    meshTotalVolume burgersInitGrid.toMesh = 1 :=
  burgersInitGrid.meshTotalVolume_toMesh

/-- Uniform bisection twice from `burgersInitGrid.toMesh` (`48` cells) yields the `192`-cell
uniform Burgers baseline mesh. -/
theorem card_refineMesh_burgersInitGrid_two :
    ((fun T ↦ refineMesh T T)^[2] burgersInitGrid.toMesh).card = 192 := by
  rw [burgersInitGrid_toMesh_eq_uniformGrid, card_refineMesh_uniform_iterate]
  norm_num

/-- Cardinality of `burgersRefGrid.toMesh` equals `900`. -/
theorem card_burgersRefGrid_toMesh : burgersRefGrid.toMesh.card = 900 := by
  rw [burgersRefGrid_def, NonuniformGrid1D.card_toMesh, burgersRefCells_def]

/-- Genuine nonuniform 4-cell mesh witness (`edges = [0, 1/8, 1/4, 1/2, 1]`) with unequal cell
widths, disjoint open interiors, unit total volume `1`, exact convective boundary-flux balance, and
strictly negative diffusive energy dissipation. -/
theorem exists_nonuniformGrid1D_dissipation_witness :
    ∃ (g : NonuniformGrid1D 4) (u : Fin 4 → ℝ),
      g.cellWidth 0 ≠ g.cellWidth 3 ∧
      HasDisjointInteriors g.toMesh ∧
      meshTotalVolume g.toMesh = 1 ∧
      ∑ j : Fin 4, g.cellWidth j * burgersFVConvective g u j =
        burgersFaceFlux u (Fin.last 4) - burgersFaceFlux u 0 ∧
      ∑ j : Fin 4, g.cellWidth j * u j * burgersFVDiffusive g g.faceSpacing burgersViscosity u j <
        0 := by
  let e : Fin 5 → ℝ := ![0, 1 / 8, 1 / 4, 1 / 2, 1]
  have he_mono : StrictMono e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e] <;> norm_num at *
  let g : NonuniformGrid1D 4 :=
    { pos_cells := by norm_num
      edges := e
      edges_zero := by simp [e]
      edges_last := by simp [e, Fin.last]
      strictMono_edges := he_mono }
  let u : Fin 4 → ℝ := ![-1, 0, 1, 0]
  have hwne : g.cellWidth 0 ≠ g.cellWidth 3 := by
    rw [NonuniformGrid1D.cellWidth_apply, NonuniformGrid1D.cellWidth_apply]
    norm_num [g, e]
  have hdisj : HasDisjointInteriors g.toMesh := g.hasDisjointInteriors_toMesh
  have hvol : meshTotalVolume g.toMesh = 1 := g.meshTotalVolume_toMesh
  have hconv : ∑ j : Fin 4, g.cellWidth j * burgersFVConvective g u j =
      burgersFaceFlux u (Fin.last 4) - burgersFaceFlux u 0 :=
    sum_cellWidth_mul_burgersFVConvective g u
  have hle : ∑ j : Fin 4, g.cellWidth j * u j *
      burgersFVDiffusive g g.faceSpacing burgersViscosity u j ≤ 0 :=
    sum_cellWidth_mul_u_mul_burgersFVDiffusive_nonpos g g.faceSpacing_pos
      burgersViscosity_pos.le u
  have hne0 : ∑ j : Fin 4, g.cellWidth j * u j *
      burgersFVDiffusive g g.faceSpacing burgersViscosity u j ≠ 0 := by
    rw [ne_eq, sum_cellWidth_mul_u_mul_burgersFVDiffusive_eq_zero_iff g g.faceSpacing_pos
      burgersViscosity_pos]
    intro hu0
    have h0 := congrFun hu0 0
    simp [u] at h0
  exact ⟨g, u, hwne, hdisj, hvol, hconv, lt_of_le_of_ne hle hne0⟩

end BenchmarkParametersAndWitnesses

end Papers.arxiv_2606_02475

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Statistics.Estimation.IntervalRegression.BandLoss
public import Papers.arxiv_2608_00960.StaggeredGrid

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staggered Discrete Operator Identities, Conservation Laws, and Error Metrics

Discrete operator identities, mass and enthalpy conservation laws, iterative convergence and
sample-RMSE error bounds, second-order centered finite-difference consistency, and the
verification benchmark grid on a uniform 2D periodic staggered Cartesian grid, formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.sum_discreteDiv_eq_zero`, `gridInner_discreteDiv_eq_neg_grad`
- `Papers.arxiv_2608_00960.discreteDiffusion_eq_discreteDiv_grad`,
  `sum_discreteDiffusion_eq_zero`, `gridInner_neg_discreteDiffusion_eq`,
  `gridInner_discreteDiffusion_symm`, `gridInner_neg_discreteDiffusion_nonneg`
- `Papers.arxiv_2608_00960.gridInner_neg_discreteViscous_bilinear`,
  `gridInner_discreteViscous_symm`, `gridInner_neg_discreteViscous_eq`,
  `gridInner_neg_discreteViscous_nonneg`, `discreteViscousX_const`, `discreteViscousY_const`,
  `discreteViscousX_zero_mu`, `discreteViscousY_zero_mu`
- `Papers.arxiv_2608_00960.discreteMass_conservation`, `discreteEnthalpy_conservation`,
  `relL2Change`, `relL2Change_nonneg`, `relL2Change_eq_zero_iff`, `relL2Change_self`
- `Papers.arxiv_2608_00960.sampleRMSE_sub_self`, `sampleRMSE_sub_eq_zero_iff`,
  `sampleRMSE_le_of_abs_le`, `centeredHalfDiff_num_isBigO`, `centeredHalfDiff_sub_deriv_isBigO`,
  `paperBenchmarkGrid`, `paperBenchmarkGrid_dx_eq_dy`, `paperBenchmarkGrid_domain_extent`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`):
- `\label{eqn_discrete_divergence}`, `\label{eqn_discrete_gradient}`: `sum_discreteDiv_eq_zero`,
  `gridInner_discreteDiv_eq_neg_grad`, `centeredHalfDiff_num_isBigO`,
  `centeredHalfDiff_sub_deriv_isBigO`.
- `\label{eqn_discrete_diffusion}`: `discreteDiffusion_eq_discreteDiv_grad`,
  `sum_discreteDiffusion_eq_zero`, `gridInner_neg_discreteDiffusion_eq`,
  `gridInner_discreteDiffusion_symm`, `gridInner_neg_discreteDiffusion_nonneg`.
- `\label{eq_viscx_fd}`, `\label{eq_viscy_fd}`: `gridInner_neg_discreteViscous_bilinear`,
  `gridInner_discreteViscous_symm`, `gridInner_neg_discreteViscous_eq`,
  `gridInner_neg_discreteViscous_nonneg`, `discreteViscousX_const`, `discreteViscousY_const`,
  `discreteViscousX_zero_mu`, `discreteViscousY_zero_mu`.
- `\label{sec_time_stepping}`,
  `\label{eqn_discrete_enthalpy}`: `discreteMass_conservation`, `discreteEnthalpy_conservation`,
  `relL2Change`, `relL2Change_nonneg`, `relL2Change_eq_zero_iff`, `relL2Change_self`.
- `\label{subsec_compare_EM_with_MushyStefan}`, `\label{subsec_convergence_tests}`:
  `sampleRMSE_sub_self`, `sampleRMSE_sub_eq_zero_iff`, `sampleRMSE_le_of_abs_le`,
  `paperBenchmarkGrid`, `paperBenchmarkGrid_dx_eq_dy`, `paperBenchmarkGrid_domain_extent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter Set
open scoped Asymptotics Topology

/-! ### 1. Discrete Divergence–Gradient Duality and Diffusion Energy Identities -/

section DiscreteDivergenceAndDiffusion

/-- Periodic discrete divergence theorem: the sum of `discreteDiv` over all cells vanishes. -/
theorem sum_discreteDiv_eq_zero (g : StaggeredGrid2D)
    (u v : ZMod g.Nx × ZMod g.Ny → ℝ) :
    ∑ c : ZMod g.Nx × ZMod g.Ny, discreteDiv g u v c = 0 := by
  simp_rw [discreteDiv_def, Finset.sum_add_distrib, ← Finset.sum_div,
    ← shiftXEquiv_apply g, ← shiftYEquiv_apply g, sum_diff_equiv, zero_div, add_zero]

/-- Negative-adjoint duality between discrete divergence and discrete gradient on a periodic 2D
staggered grid: $\langle p, \nabla_h \cdot \mathbf{u} \rangle_h = -(\langle (\nabla_h p)^x, u
\rangle_h + \langle (\nabla_h p)^y, v \rangle_h)$. -/
theorem gridInner_discreteDiv_eq_neg_grad (g : StaggeredGrid2D)
    (p u v : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g p (discreteDiv g u v) =
      -(gridInner g (discreteGradX g p) u + gridInner g (discreteGradY g p) v) := by
  rw [gridInner_def, gridInner_def, gridInner_def]
  simp_rw [discreteDiv_def, discreteGradX_def, discreteGradY_def, mul_add,
    Finset.sum_add_distrib, ← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_mul_fwd_x, sum_mul_fwd_y]; ring

/-- Conservative divergence–gradient factorization of `discreteDiffusion`. -/
theorem discreteDiffusion_eq_discreteDiv_grad (g : StaggeredGrid2D)
    (κx κy T : ZMod g.Nx × ZMod g.Ny → ℝ) :
    discreteDiffusion g κx κy T =
      discreteDiv g (fun c ↦ κx c * discreteGradX g T c)
        (fun c ↦ κy c * discreteGradY g T c) := by
  ext c
  rw [discreteDiffusion_def, discreteDiv_def, discreteGradX_def, discreteGradX_def,
    discreteGradY_def, discreteGradY_def]
  simp only [add_sub_cancel_right, mul_div_assoc]

/-- Conservation of discrete diffusive flux: the cell sum of `discreteDiffusion` vanishes. -/
theorem sum_discreteDiffusion_eq_zero (g : StaggeredGrid2D)
    (κx κy T : ZMod g.Nx × ZMod g.Ny → ℝ) :
    ∑ c : ZMod g.Nx × ZMod g.Ny, discreteDiffusion g κx κy T c = 0 := by
  rw [discreteDiffusion_eq_discreteDiv_grad]; exact sum_discreteDiv_eq_zero g _ _

/-- Bilinear Dirichlet energy identity for the discrete diffusion operator. -/
theorem gridInner_neg_discreteDiffusion_eq (g : StaggeredGrid2D)
    (κx κy S T : ZMod g.Nx × ZMod g.Ny → ℝ) :
    -gridInner g S (discreteDiffusion g κx κy T) =
      (∑ c : ZMod g.Nx × ZMod g.Ny,
        (κx c * discreteGradX g S c * discreteGradX g T c +
          κy c * discreteGradY g S c * discreteGradY g T c)) * g.Δx * g.Δy := by
  rw [discreteDiffusion_eq_discreteDiv_grad, gridInner_discreteDiv_eq_neg_grad, neg_neg,
    gridInner_def, gridInner_def]
  have hsum : ∑ c : ZMod g.Nx × ZMod g.Ny,
        discreteGradX g S c * (κx c * discreteGradX g T c) +
      ∑ c : ZMod g.Nx × ZMod g.Ny,
        discreteGradY g S c * (κy c * discreteGradY g T c) =
      ∑ c : ZMod g.Nx × ZMod g.Ny,
        (κx c * discreteGradX g S c * discreteGradX g T c +
          κy c * discreteGradY g S c * discreteGradY g T c) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (∑ c, discreteGradX g S c * (κx c * discreteGradX g T c)) * g.Δx * g.Δy +
        (∑ c, discreteGradY g S c * (κy c * discreteGradY g T c)) * g.Δx * g.Δy
      = (∑ c, discreteGradX g S c * (κx c * discreteGradX g T c) +
          ∑ c, discreteGradY g S c * (κy c * discreteGradY g T c)) * g.Δx * g.Δy := by ring
    _ = _ := by rw [hsum]

/-- Symmetry (self-adjointness) of the discrete diffusion operator with respect to `gridInner`. -/
theorem gridInner_discreteDiffusion_symm (g : StaggeredGrid2D)
    (κx κy S T : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g S (discreteDiffusion g κx κy T) =
      gridInner g T (discreteDiffusion g κx κy S) := by
  apply neg_inj.mp
  rw [gridInner_neg_discreteDiffusion_eq, gridInner_neg_discreteDiffusion_eq]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of the negated discrete diffusion operator for nonnegative face
conductivities. -/
theorem gridInner_neg_discreteDiffusion_nonneg (g : StaggeredGrid2D)
    (κx κy T : ZMod g.Nx × ZMod g.Ny → ℝ)
    (hκx : ∀ c, 0 ≤ κx c) (hκy : ∀ c, 0 ≤ κy c) :
    0 ≤ -gridInner g T (discreteDiffusion g κx κy T) := by
  rw [gridInner_neg_discreteDiffusion_eq]
  have hsum : 0 ≤ ∑ c : ZMod g.Nx × ZMod g.Ny,
      (κx c * discreteGradX g T c * discreteGradX g T c +
        κy c * discreteGradY g T c * discreteGradY g T c) := by
    refine Finset.sum_nonneg fun c _ ↦ add_nonneg ?_ ?_
    · rw [mul_assoc]; exact mul_nonneg (hκx c) (mul_self_nonneg _)
    · rw [mul_assoc]; exact mul_nonneg (hκy c) (mul_self_nonneg _)
  exact mul_nonneg (mul_nonneg hsum g.hΔx.le) g.hΔy.le

end DiscreteDivergenceAndDiffusion

/-! ### 2. Discrete Viscous Strain-Rate Symmetry and Dissipation -/

section DiscreteViscousProperties

/-- Symmetric bilinear strain-rate pairing identity for the staggered discrete viscous operator
$\mathbf{L}_\mu$. -/
theorem gridInner_neg_discreteViscous_bilinear (g : StaggeredGrid2D)
    (μc μn w z u v : ZMod g.Nx × ZMod g.Ny → ℝ) :
    -(gridInner g w (discreteViscousX g μc μn u v) +
        gridInner g z (discreteViscousY g μc μn u v)) =
      (∑ c : ZMod g.Nx × ZMod g.Ny,
        (2 * μc c * ((w (c.1 + 1, c.2) - w c) / g.Δx) *
            ((u (c.1 + 1, c.2) - u c) / g.Δx) +
          2 * μc c * ((z (c.1, c.2 + 1) - z c) / g.Δy) *
            ((v (c.1, c.2 + 1) - v c) / g.Δy) +
          μn c * ((w c - w (c.1, c.2 - 1)) / g.Δy + (z c - z (c.1 - 1, c.2)) / g.Δx) *
            ((u c - u (c.1, c.2 - 1)) / g.Δy + (v c - v (c.1 - 1, c.2)) / g.Δx))) *
        g.Δx * g.Δy := by
  set sx : ZMod g.Nx × ZMod g.Ny → ℝ := fun c ↦ μc c * (u (c.1 + 1, c.2) - u c) / g.Δx
  set sy : ZMod g.Nx × ZMod g.Ny → ℝ := fun c ↦ μc c * (v (c.1, c.2 + 1) - v c) / g.Δy
  set sxy : ZMod g.Nx × ZMod g.Ny → ℝ := fun c ↦
    μn c * ((u c - u (c.1, c.2 - 1)) / g.Δy + (v c - v (c.1 - 1, c.2)) / g.Δx)
  have hX : ∑ c : ZMod g.Nx × ZMod g.Ny, w c * discreteViscousX g μc μn u v c =
      (2 / g.Δx) * ∑ c : ZMod g.Nx × ZMod g.Ny, w c * (sx c - sx (c.1 - 1, c.2)) +
      (1 / g.Δy) * ∑ c : ZMod g.Nx × ZMod g.Ny, w c * (sxy (c.1, c.2 + 1) - sxy c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [discreteViscousX_def]; simp only [sx, sxy, sub_add_cancel, add_sub_cancel_right]; ring
  have hY : ∑ c : ZMod g.Nx × ZMod g.Ny, z c * discreteViscousY g μc μn u v c =
      (2 / g.Δy) * ∑ c : ZMod g.Nx × ZMod g.Ny, z c * (sy c - sy (c.1, c.2 - 1)) +
      (1 / g.Δx) * ∑ c : ZMod g.Nx × ZMod g.Ny, z c * (sxy (c.1 + 1, c.2) - sxy c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [discreteViscousY_def]; simp only [sy, sxy, sub_add_cancel, add_sub_cancel_right]; ring
  rw [gridInner_def, gridInner_def, hX, hY, sum_mul_bwd_x, sum_mul_fwd_y, sum_mul_bwd_y,
    sum_mul_fwd_x]
  have hcomb :
      -((2 / g.Δx) * -∑ c, (w (c.1 + 1, c.2) - w c) * sx c +
          (1 / g.Δy) * -∑ c, (w c - w (c.1, c.2 - 1)) * sxy c +
        ((2 / g.Δy) * -∑ c, (z (c.1, c.2 + 1) - z c) * sy c +
          (1 / g.Δx) * -∑ c, (z c - z (c.1 - 1, c.2)) * sxy c)) =
      ∑ c : ZMod g.Nx × ZMod g.Ny,
        (2 * μc c * ((w (c.1 + 1, c.2) - w c) / g.Δx) *
            ((u (c.1 + 1, c.2) - u c) / g.Δx) +
          2 * μc c * ((z (c.1, c.2 + 1) - z c) / g.Δy) *
            ((v (c.1, c.2 + 1) - v c) / g.Δy) +
          μn c * ((w c - w (c.1, c.2 - 1)) / g.Δy + (z c - z (c.1 - 1, c.2)) / g.Δx) *
            ((u c - u (c.1, c.2 - 1)) / g.Δy + (v c - v (c.1 - 1, c.2)) / g.Δx)) := by
    have hmul :
        -((2 / g.Δx) * -∑ c, (w (c.1 + 1, c.2) - w c) * sx c +
            (1 / g.Δy) * -∑ c, (w c - w (c.1, c.2 - 1)) * sxy c +
          ((2 / g.Δy) * -∑ c, (z (c.1, c.2 + 1) - z c) * sy c +
            (1 / g.Δx) * -∑ c, (z c - z (c.1 - 1, c.2)) * sxy c)) =
        (2 / g.Δx) * ∑ c, (w (c.1 + 1, c.2) - w c) * sx c +
          (2 / g.Δy) * ∑ c, (z (c.1, c.2 + 1) - z c) * sy c +
          (1 / g.Δy) * ∑ c, (w c - w (c.1, c.2 - 1)) * sxy c +
          (1 / g.Δx) * ∑ c, (z c - z (c.1 - 1, c.2)) * sxy c := by ring
    rw [hmul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by simp only [sx, sy, sxy]; ring
  calc -(((2 / g.Δx) * -∑ c, (w (c.1 + 1, c.2) - w c) * sx c +
            (1 / g.Δy) * -∑ c, (w c - w (c.1, c.2 - 1)) * sxy c) * g.Δx * g.Δy +
          ((2 / g.Δy) * -∑ c, (z (c.1, c.2 + 1) - z c) * sy c +
            (1 / g.Δx) * -∑ c, (z c - z (c.1 - 1, c.2)) * sxy c) * g.Δx * g.Δy)
      = -((2 / g.Δx) * -∑ c, (w (c.1 + 1, c.2) - w c) * sx c +
            (1 / g.Δy) * -∑ c, (w c - w (c.1, c.2 - 1)) * sxy c +
          ((2 / g.Δy) * -∑ c, (z (c.1, c.2 + 1) - z c) * sy c +
            (1 / g.Δx) * -∑ c, (z c - z (c.1 - 1, c.2)) * sxy c)) * g.Δx * g.Δy := by ring
    _ = _ := by rw [hcomb]

/-- Symmetry (self-adjointness) of the staggered discrete viscous operator with respect to the
product grid inner product. -/
theorem gridInner_discreteViscous_symm (g : StaggeredGrid2D)
    (μc μn w z u v : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g w (discreteViscousX g μc μn u v) +
      gridInner g z (discreteViscousY g μc μn u v) =
    gridInner g u (discreteViscousX g μc μn w z) +
      gridInner g v (discreteViscousY g μc μn w z) := by
  apply neg_inj.mp
  rw [gridInner_neg_discreteViscous_bilinear, gridInner_neg_discreteViscous_bilinear]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact discrete viscous dissipation identity:
$-(\langle u, (\mathbf{L}_\mu \mathbf{u})^x \rangle_h +
\langle v, (\mathbf{L}_\mu \mathbf{u})^y \rangle_h)$ equals the area-weighted sum of squared
normal and shear strain rates weighted by cell-center and node viscosities. -/
theorem gridInner_neg_discreteViscous_eq (g : StaggeredGrid2D)
    (μc μn u v : ZMod g.Nx × ZMod g.Ny → ℝ) :
    -(gridInner g u (discreteViscousX g μc μn u v) +
        gridInner g v (discreteViscousY g μc μn u v)) =
      (∑ c : ZMod g.Nx × ZMod g.Ny,
        (2 * μc c * ((u (c.1 + 1, c.2) - u c) / g.Δx) ^ 2 +
          2 * μc c * ((v (c.1, c.2 + 1) - v c) / g.Δy) ^ 2 +
          μn c * ((u c - u (c.1, c.2 - 1)) / g.Δy +
            (v c - v (c.1 - 1, c.2)) / g.Δx) ^ 2)) * g.Δx * g.Δy := by
  rw [gridInner_neg_discreteViscous_bilinear]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of discrete viscous dissipation when cell and node viscosities are
nonnegative. -/
theorem gridInner_neg_discreteViscous_nonneg (g : StaggeredGrid2D)
    (μc μn u v : ZMod g.Nx × ZMod g.Ny → ℝ)
    (hμc : ∀ c, 0 ≤ μc c) (hμn : ∀ c, 0 ≤ μn c) :
    0 ≤ -(gridInner g u (discreteViscousX g μc μn u v) +
      gridInner g v (discreteViscousY g μc μn u v)) := by
  rw [gridInner_neg_discreteViscous_eq]
  have hsum : 0 ≤ ∑ c : ZMod g.Nx × ZMod g.Ny,
      (2 * μc c * ((u (c.1 + 1, c.2) - u c) / g.Δx) ^ 2 +
        2 * μc c * ((v (c.1, c.2 + 1) - v c) / g.Δy) ^ 2 +
        μn c * ((u c - u (c.1, c.2 - 1)) / g.Δy + (v c - v (c.1 - 1, c.2)) / g.Δx) ^ 2) :=
    Finset.sum_nonneg fun c _ ↦ by have h1 := hμc c; have h2 := hμn c; positivity
  exact mul_nonneg (mul_nonneg hsum g.hΔx.le) g.hΔy.le

/-- The discrete $x$-viscous operator vanishes on spatially uniform velocity fields. -/
@[simp]
theorem discreteViscousX_const (g : StaggeredGrid2D)
    (μc μn : ZMod g.Nx × ZMod g.Ny → ℝ) (u₀ v₀ : ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteViscousX g μc μn (fun _ ↦ u₀) (fun _ ↦ v₀) c = 0 := by
  rw [discreteViscousX_def]; ring

/-- The discrete $y$-viscous operator vanishes on spatially uniform velocity fields. -/
@[simp]
theorem discreteViscousY_const (g : StaggeredGrid2D)
    (μc μn : ZMod g.Nx × ZMod g.Ny → ℝ) (u₀ v₀ : ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteViscousY g μc μn (fun _ ↦ u₀) (fun _ ↦ v₀) c = 0 := by
  rw [discreteViscousY_def]; ring

/-- The discrete $x$-viscous operator vanishes when cell and node viscosities vanish. -/
theorem discreteViscousX_zero_mu (g : StaggeredGrid2D)
    (μc μn u v : ZMod g.Nx × ZMod g.Ny → ℝ)
    (hμc : ∀ c, μc c = 0) (hμn : ∀ c, μn c = 0) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteViscousX g μc μn u v c = 0 := by
  rw [discreteViscousX_def, hμc, hμc, hμn, hμn]; ring

/-- The discrete $y$-viscous operator vanishes when cell and node viscosities vanish. -/
theorem discreteViscousY_zero_mu (g : StaggeredGrid2D)
    (μc μn u v : ZMod g.Nx × ZMod g.Ny → ℝ)
    (hμc : ∀ c, μc c = 0) (hμn : ∀ c, μn c = 0) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteViscousY g μc μn u v c = 0 := by
  rw [discreteViscousY_def, hμc, hμc, hμn, hμn]; ring

end DiscreteViscousProperties

/-! ### 3. Discrete Conservation Laws, Error Metrics, Consistency, and Benchmark Grid -/

section ConservationMetricsAndConsistency

/-- Discrete total mass conservation: any density update satisfying the discrete continuity
equation with nonzero timestep $\Delta t \ne 0$ preserves total grid mass on a periodic staggered
grid. -/
theorem discreteMass_conservation (g : StaggeredGrid2D) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (ρ_old ρ_new mx my : ZMod g.Nx × ZMod g.Ny → ℝ)
    (hmass : ∀ c, (ρ_new c - ρ_old c) / Δt + discreteDiv g mx my c = 0) :
    ∑ c : ZMod g.Nx × ZMod g.Ny, ρ_new c = ∑ c : ZMod g.Nx × ZMod g.Ny, ρ_old c := by
  have hdiff : ∀ c, ρ_new c - ρ_old c = -Δt * discreteDiv g mx my c := fun c ↦ by
    have h1 := eq_neg_of_add_eq_zero_left (hmass c)
    calc ρ_new c - ρ_old c = ((ρ_new c - ρ_old c) / Δt) * Δt := (div_mul_cancel₀ _ hΔt).symm
      _ = -Δt * discreteDiv g mx my c := by rw [h1]; ring
  have hsum : ∑ c : ZMod g.Nx × ZMod g.Ny, ρ_new c -
      ∑ c : ZMod g.Nx × ZMod g.Ny, ρ_old c = 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun c _ ↦ hdiff c, ← Finset.mul_sum,
      sum_discreteDiv_eq_zero, mul_zero]
  linarith

/-- Discrete total enthalpy conservation: any enthalpy update satisfying the conservative discrete
enthalpy equation with nonzero timestep $\Delta t \ne 0$ preserves total grid enthalpy on a
periodic staggered grid. -/
theorem discreteEnthalpy_conservation (g : StaggeredGrid2D) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (ρ_old ρ_new h_old h_new fx fy κx κy T : ZMod g.Nx × ZMod g.Ny → ℝ)
    (henth : ∀ c, (ρ_new c * h_new c - ρ_old c * h_old c) / Δt + discreteDiv g fx fy c =
      discreteDiffusion g κx κy T c) :
    ∑ c : ZMod g.Nx × ZMod g.Ny, ρ_new c * h_new c =
      ∑ c : ZMod g.Nx × ZMod g.Ny, ρ_old c * h_old c := by
  have hdiff : ∀ c, ρ_new c * h_new c - ρ_old c * h_old c =
      Δt * (discreteDiffusion g κx κy T c - discreteDiv g fx fy c) := fun c ↦ by
    have h1 := eq_sub_of_add_eq (henth c)
    calc ρ_new c * h_new c - ρ_old c * h_old c
        = ((ρ_new c * h_new c - ρ_old c * h_old c) / Δt) * Δt := (div_mul_cancel₀ _ hΔt).symm
      _ = Δt * (discreteDiffusion g κx κy T c - discreteDiv g fx fy c) := by rw [h1]; ring
  have hsum : ∑ c : ZMod g.Nx × ZMod g.Ny, ρ_new c * h_new c -
      ∑ c : ZMod g.Nx × ZMod g.Ny, ρ_old c * h_old c = 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun c _ ↦ hdiff c, ← Finset.mul_sum,
      Finset.sum_sub_distrib, sum_discreteDiffusion_eq_zero, sum_discreteDiv_eq_zero, sub_self,
      mul_zero]
  linarith

private lemma sqrt_sum_sq_sub_eq_zero_iff {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Real.sqrt (∑ i : ι, (a i - b i) ^ 2) = 0 ↔ a = b := by
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by rw [h, sub_self, zero_pow two_ne_zero]⟩

/-- Relative $\ell^2$ liquid-fraction stopping criterion
$\Delta_\varphi = \|\varphi_{\mathrm{new}} - \varphi_{\mathrm{old}}\|_2 /
(1 + \|\varphi_{\mathrm{old}}\|_2)$ for the Newton iteration. -/
noncomputable def relL2Change {ι : Type*} [Fintype ι] (φ_old φ_new : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (φ_new i - φ_old i) ^ 2) / (1 + Real.sqrt (∑ i : ι, φ_old i ^ 2))

/-- Unfolding identity for `relL2Change`. -/
theorem relL2Change_def {ι : Type*} [Fintype ι] (φ_old φ_new : ι → ℝ) :
    relL2Change φ_old φ_new =
      Real.sqrt (∑ i : ι, (φ_new i - φ_old i) ^ 2) /
        (1 + Real.sqrt (∑ i : ι, φ_old i ^ 2)) := by rfl

/-- Nonnegativity of `relL2Change`. -/
theorem relL2Change_nonneg {ι : Type*} [Fintype ι] (φ_old φ_new : ι → ℝ) :
    0 ≤ relL2Change φ_old φ_new := by
  rw [relL2Change_def]; positivity

/-- Vanishing characterization: `relL2Change φ_old φ_new = 0 ↔ φ_new = φ_old`. -/
theorem relL2Change_eq_zero_iff {ι : Type*} [Fintype ι] (φ_old φ_new : ι → ℝ) :
    relL2Change φ_old φ_new = 0 ↔ φ_new = φ_old := by
  rw [relL2Change_def]
  have hden : 0 < 1 + Real.sqrt (∑ i : ι, φ_old i ^ 2) := by positivity
  rw [div_eq_zero_iff, or_iff_left hden.ne', sqrt_sum_sq_sub_eq_zero_iff]

/-- Identical iterates produce zero relative $\ell^2$ change. -/
@[simp, grind =]
theorem relL2Change_self {ι : Type*} [Fintype ι] (φ : ι → ℝ) : relL2Change φ φ = 0 :=
  (relL2Change_eq_zero_iff φ φ).mpr rfl

/-- Exact agreement between a reference field and a numerical field gives zero
`PaperLib.Statistics.sampleRMSE`. -/
theorem sampleRMSE_sub_self {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    PaperLib.Statistics.sampleRMSE s (fun i ↦ f i - f i) = 0 := by
  rw [PaperLib.Statistics.sampleRMSE_def]; simp

/-- On a nonempty finite index type, the sample RMSE of `ref - num` vanishes if and only if
`ref = num`. -/
theorem sampleRMSE_sub_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (ref num : ι → ℝ) :
    PaperLib.Statistics.sampleRMSE Finset.univ (fun i ↦ ref i - num i) = 0 ↔ ref = num := by
  rw [PaperLib.Statistics.sampleRMSE_zero_iff Finset.univ_nonempty]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by rw [h, sub_self]⟩

/-- Pointwise $\ell^\infty$-to-RMSE bound on a nonempty finite index type: if
$|{\mathrm{ref}}_i - {\mathrm{num}}_i| \le M$ for all $i$ with $M \ge 0$, then
`PaperLib.Statistics.sampleRMSE Finset.univ (fun i ↦ ref i - num i) ≤ M`. -/
theorem sampleRMSE_le_of_abs_le {ι : Type*} [Fintype ι] [Nonempty ι] (ref num : ι → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, |ref i - num i| ≤ M) :
    PaperLib.Statistics.sampleRMSE Finset.univ (fun i ↦ ref i - num i) ≤ M := by
  have hnn :=
    PaperLib.Statistics.sampleRMSE_nonneg (Finset.univ : Finset ι) (fun i ↦ ref i - num i)
  have hsq :=
    PaperLib.Statistics.sampleRMSE_sq (Finset.univ : Finset ι) (fun i ↦ ref i - num i)
  have hcard : (0 : ℝ) < ((Finset.univ : Finset ι).card : ℝ) :=
    Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
  have hsum : ∑ i ∈ (Finset.univ : Finset ι), (ref i - num i) ^ 2 ≤
      ((Finset.univ : Finset ι).card : ℝ) * M ^ 2 := by
    calc ∑ i ∈ (Finset.univ : Finset ι), (ref i - num i) ^ 2
        ≤ ∑ _i ∈ (Finset.univ : Finset ι), M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = ((Finset.univ : Finset ι).card : ℝ) * M ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsq_le :
      (PaperLib.Statistics.sampleRMSE Finset.univ (fun i ↦ ref i - num i)) ^ 2 ≤ M ^ 2 := by
    rw [hsq, div_le_iff₀ hcard]; linarith
  nlinarith

private lemma taylor_order2_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) -
      (f x + deriv f x * (c * h) + (1 / 2 : ℝ) * iteratedDeriv 2 f x * (c * h) ^ 2))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
  have htay_O : (fun y : ℝ ↦ f y - taylorWithinEval f 2 univ x y) =O[𝓝 x]
      (fun y : ℝ ↦ (y - x) ^ 3) := by
    refine ((taylor_isLittleO_univ hf).isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (((3 : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv 3 f x))).congr_left fun y ↦ ?_
    rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul]; ring
  have htend : Tendsto (fun h : ℝ ↦ x + c * h) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun h : ℝ ↦ x + c * h) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have hpow : (fun h : ℝ ↦ (x + c * h - x) ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
    rw [show (fun h : ℝ ↦ (x + c * h - x) ^ 3) = fun h ↦ c ^ 3 * h ^ 3 by
      ext h; rw [add_sub_cancel_left, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun h ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_one,
    add_sub_cancel_left, smul_eq_mul, Nat.factorial]
  norm_num; ring

/-- Second-order numerator consistency for the staggered half-step centered difference:
$f(x + h/2) - f(x - h/2) - f'(x) h = O(h^3)$ as $h \to 0$ for any $C^3$ function $f$. -/
theorem centeredHalfDiff_num_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun h : ℝ ↦ f (x + h / 2) - f (x - h / 2) - deriv f x * h) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) := by
  refine ((taylor_order2_isBigO hf x (1 / 2)).sub
    (taylor_order2_isBigO hf x (-(1 / 2)))).congr_left fun h ↦ ?_
  have h1 : x + 1 / 2 * h = x + h / 2 := by ring
  have h2 : x + -(1 / 2) * h = x - h / 2 := by ring
  rw [h1, h2]; ring

/-- Second-order consistency of the staggered half-step centered finite-difference quotient:
$(f(x + h/2) - f(x - h/2)) / h - f'(x) = O(h^2)$ as $h \to 0$, $h \ne 0$, for any $C^3$
function $f$. -/
theorem centeredHalfDiff_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    (fun h : ℝ ↦ (f (x + h / 2) - f (x - h / 2)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0)).mul
    ((centeredHalfDiff_num_isBigO hf x).mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); field_simp [hh]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); field_simp [hh]

/-- Concrete $1280 \times 64$ benchmark staggered grid on the computational domain
$[0, 1] \times [0, 0.05]$ used for the matched- and low-density-ratio verification cases. -/
noncomputable def paperBenchmarkGrid : StaggeredGrid2D where
  Nx := 1280
  Ny := 64
  hNx := by norm_num
  hNy := by norm_num
  Δx := 1 / 1280
  Δy := (5 / 100 : ℝ) / 64
  hΔx := by norm_num
  hΔy := by norm_num

lemma paperBenchmarkGrid_def : paperBenchmarkGrid =
    { Nx := 1280, Ny := 64, hNx := by norm_num, hNy := by norm_num,
      Δx := 1 / 1280, Δy := (5 / 100 : ℝ) / 64,
      hΔx := by norm_num, hΔy := by norm_num } := by rfl
@[simp] lemma paperBenchmarkGrid_Nx : paperBenchmarkGrid.Nx = 1280 := by rfl
@[simp] lemma paperBenchmarkGrid_Ny : paperBenchmarkGrid.Ny = 64 := by rfl
@[simp] lemma paperBenchmarkGrid_Δx : paperBenchmarkGrid.Δx = 1 / 1280 := by rfl
@[simp] lemma paperBenchmarkGrid_Δy : paperBenchmarkGrid.Δy = (5 / 100 : ℝ) / 64 := by rfl

/-- The $1280 \times 64$ benchmark grid on $[0, 1] \times [0, 0.05]$ has isotropic square cells
$\Delta x = \Delta y = 1 / 1280$. -/
theorem paperBenchmarkGrid_dx_eq_dy : paperBenchmarkGrid.Δx = paperBenchmarkGrid.Δy := by
  rw [paperBenchmarkGrid_Δx, paperBenchmarkGrid_Δy]; norm_num

/-- Domain extent of `paperBenchmarkGrid`: $N_x \Delta x = 1$ and $N_y \Delta y = 0.05$. -/
theorem paperBenchmarkGrid_domain_extent :
    (paperBenchmarkGrid.Nx : ℝ) * paperBenchmarkGrid.Δx = 1 ∧
      (paperBenchmarkGrid.Ny : ℝ) * paperBenchmarkGrid.Δy = 5 / 100 := by
  rw [paperBenchmarkGrid_Nx, paperBenchmarkGrid_Ny, paperBenchmarkGrid_Δx, paperBenchmarkGrid_Δy]
  norm_num

end ConservationMetricsAndConsistency

end Papers.arxiv_2608_00960

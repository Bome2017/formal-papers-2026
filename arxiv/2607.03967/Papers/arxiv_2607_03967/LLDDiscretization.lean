module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: India J. Allan, Dmitriy Y. Anistratov,
   "Second-Moment Method for Transport Problems with Anisotropic Scattering", arXiv:2607.03967,
   https://arxiv.org/abs/2607.03967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2607_03967.SphericalScattering

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lumped Linear-Discontinuous (LLD) Spatial and Discrete-Ordinates Discretization

Formalizes Section 3 of `arXiv:2607.03967v2` (*"Second-Moment Method for Transport Problems with
Anisotropic Scattering"* by India J. Allan and Dmitriy Y. Anistratov):

- **1D spatial mesh and linear-discontinuous (LD) basis functions**: spatial grid
  $\{\omega_i\}_{i=0}^{n_x - 1}$ with $\omega_i = [x_i, x_{i+1}]$, $x_0 = 0$, $x_{n_x} = X$, cell
  widths $\Delta x_i = x_{i+1} - x_i > 0$, linear Lagrange basis $b_{L,i}(x)$ and $b_{R,i}(x)$,
  Kronecker-delta endpoint values, partition of unity, exact $L^2$ mass matrix entries
  ($\Delta x_i / 3$ and $\Delta x_i / 6$), row-sum mass lumping to $\Delta x_i / 2$, and variational
  integration-by-parts identities explaining why the streaming term carries no $\Delta x_i$.
- **LLD cell matrices and Hadamard operations**: boundary flux matrix $\mathbb{L}^b$, interior
  gradient matrix $\mathbb{L}$, lumped mass matrix $\mathbb{M}$, entrywise Hadamard product
  $\odot$, skew-symmetry of $\mathbb{L}$ up to boundary terms, quadratic positivity of $\mathbb{M}$,
  and conservation row-sum identity for $\mathbb{L}^b \boldsymbol{u}^b + \mathbb{L} \boldsymbol{u}$.
- **Symmetric positive angular quadrature and discrete moments**: quadrature set
  $\{\mu_m, w_m\}_{m=0}^{n_\mu - 1}$ matching moments up to degree $3$, discrete cell moments
  ($\boldsymbol{\phi}_i$, $\boldsymbol{J}_i$, $\boldsymbol{P}_i$, $B_{i,0}$, $B_{i,1}$), upwind
  cell interface traces $\boldsymbol{\psi}_{m,i}^b$, discrete Eddington factor
  $\boldsymbol{E}_i$, discrete phase-residual factor $\boldsymbol{F}_{s,m,i}^*$, and quadrature
  orthogonality to the truncated $P_2$ scattering residual.
- **Discrete high-order, BTE, and LOSM LLD equations**: algebraic consistency between the
  $0$-th and $1$-st angular moments of the discrete high-order transport equation and the discrete
  LOSM system, equivalence of prolonged and direct scattering operators when discrete moments match,
  and telescoping global discrete particle conservation across all mesh cells.

## Main declarations

- Mesh & LD basis: `SpatialMesh`, `cellWidth`, `domainLength`, `sum_cellWidth_eq`, `ldBasisLeft`,
  `ldBasisRight`, `ldBasisLeft_add_ldBasisRight`, `integral_ldBasisLeft_sq`,
  `integral_ldBasisRight_sq`, `integral_ldBasisLeft_mul_ldBasisRight`, `ldMassLumping_rowSum_left`,
  `ldMassLumping_rowSum_right`, `integral_neg_deriv_ldBasisLeft_mul_expand`,
  `integral_neg_deriv_ldBasisRight_mul_expand`.
- LLD cell matrices & identities: `lldBoundaryMatrix`, `lldInteriorMatrix`, `lldMassMatrix`,
  `hadamardVec`, `variational_streaming_eq_lld`, `dotProduct_lldInteriorMatrix_symm`,
  `dotProduct_lldMassMatrix_self`, `lldBoundaryMatrix_add_lldInteriorMatrix_sum`.
- Quadrature & discrete moments: `AngularQuadrature`, `discreteCellScalarFlux`,
  `discreteCellCurrent`, `discreteCellSecondMoment`, `two_pi_sum_weight_mul_mu_sq_mul_psi`,
  `discreteCellBoundaryB0`, `discreteCellBoundaryB1`, `discreteInflowCurrentPos`,
  `discreteInflowCurrentNeg`, `upwindCellTrace`, `upwindCellTrace_interior_eq`,
  `discreteEddingtonFactor`, `discreteResidualFactor`, `QuadratureVanishesResidual`.
- Discrete LLD equations & conservation: `discreteProlongedRHS`, `discreteBTERHS`,
  `discreteProlongedRHS_eq_discreteBTERHS`, `HoldsDiscreteHighOrderLLD`, `HoldsDiscreteBTELLD`,
  `losmFaceCurrentLO`, `losmFaceCurrentClosure`, `losmFaceCurrent`, `losmFaceCurrent_interior_eq`,
  `losmFaceScalarFluxLO`, `losmFaceSecondMomentClosure`, `HoldsDiscreteLOSMLLD`,
  `discreteHighOrderLLD_moment_equations`, `discreteHighOrderLLD_moments_eq_discreteLOSMLLD`,
  `discreteLOSM_global_conservation`, `s2Quadrature`, `twoCellMesh`,
  `benchmark_holdsDiscreteBTELLD`.

## Source correspondence

- `arXiv:2607.03967v2`, Section 3, Eqs. (18)–(26).

## Formalization Notes

1. In Eq. (18), the compiled preprint has an extraneous $\Delta x_i$
   multiplying the streaming term $\mu_m(\mathbb{L}^b \boldsymbol{\psi}_{m,i}^b +
   \mathbb{L}\boldsymbol{\psi}_{m,i})$ (and an unmatched closing parenthesis after $\sigma_{t,i}$).
   Integration by parts of $\int_{x_i}^{x_{i+1}} b_{\alpha,i}(x)\mu_m \frac{\partial
   \psi_{m,i}}{\partial x}\,dx$ gives boundary trace $\mu_m \mathbb{L}^b
   \boldsymbol{\psi}_{m,i}^b$ and interior term $-\int_{x_i}^{x_{i+1}} \frac{d b_{\alpha,i}}{dx}
   \psi_{m,i}\,dx = \mathbb{L} \boldsymbol{\psi}_{m,i}$ (canceling $1/\Delta x_i$ against
   $\Delta x_i$, as required for dimensional consistency and telescoping global conservation on
   non-uniform meshes).
2. Consistent with Section 2 (`SphericalScattering` and `ContinuousNSM`), the discrete prolonged
   scattering operator carries the $1/(4\pi)$ factor (written $1/2$ in Eq. (18) of the preprint)
   matching the $2\pi$ normalization of the discrete scalar flux and current moments.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Real

namespace Papers.arxiv_2607_03967

section SpatialMeshAndBasis

/-- 1D slab spatial mesh partitioning $[0, X]$ into `nx > 0` cells $[x_i, x_{i+1}]$. -/
structure SpatialMesh where
  /-- Number of spatial mesh cells $n_x > 0$. -/
  nx : ℕ
  /-- Positivity of the cell count $n_x$. -/
  nx_pos : 0 < nx
  /-- Strictly increasing cell-interface coordinates $0 = x_0 < x_1 < \dots < x_{n_x} = X$. -/
  edges : Fin (nx + 1) → ℝ
  /-- Left domain boundary $x_0 = 0$. -/
  edges_zero : edges 0 = 0
  /-- Strict monotonicity of mesh interface coordinates. -/
  strictMono_edges : StrictMono edges

/-- Width $\Delta x_i = x_{i+1} - x_i$ of cell `i`. -/
def cellWidth (mesh : SpatialMesh) (i : Fin mesh.nx) : ℝ :=
  mesh.edges i.succ - mesh.edges i.castSucc

/-- Definitional unfolding of `cellWidth`. -/
theorem cellWidth_def (mesh : SpatialMesh) (i : Fin mesh.nx) :
    cellWidth mesh i = mesh.edges i.succ - mesh.edges i.castSucc := rfl

/-- Strict positivity $\Delta x_i > 0$ of every spatial cell width. -/
theorem cellWidth_pos (mesh : SpatialMesh) (i : Fin mesh.nx) : 0 < cellWidth mesh i :=
  sub_pos.mpr (mesh.strictMono_edges (Fin.castSucc_lt_succ (i := i)))

/-- Nonvanishing $\Delta x_i \ne 0$ of every spatial cell width. -/
theorem cellWidth_ne_zero (mesh : SpatialMesh) (i : Fin mesh.nx) : cellWidth mesh i ≠ 0 :=
  (cellWidth_pos mesh i).ne'

/-- Total slab domain length $X = x_{n_x}$ of `mesh`. -/
def domainLength (mesh : SpatialMesh) : ℝ := mesh.edges (Fin.last mesh.nx)

/-- Definitional unfolding of `domainLength`. -/
theorem domainLength_def (mesh : SpatialMesh) : domainLength mesh = mesh.edges (Fin.last mesh.nx) :=
  rfl

/-- Strict positivity $X > 0$ of the slab domain length. -/
theorem domainLength_pos (mesh : SpatialMesh) : 0 < domainLength mesh := by
  rw [domainLength_def, ← mesh.edges_zero]
  exact mesh.strictMono_edges (Fin.mk_lt_mk.mpr mesh.nx_pos)

private theorem sum_fin_succ_sub {m : ℕ} (f g : Fin (m + 1) → ℝ)
    (h : ∀ i : Fin m, g i.succ = f i.castSucc) :
    ∑ i : Fin (m + 1), (f i - g i) = f (Fin.last m) - g 0 := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc f, Fin.sum_univ_succ g,
    Finset.sum_congr rfl fun i _ ↦ h i]; ring

/-- The sum of all cell widths equals the total domain length $\sum_i \Delta x_i = X$. -/
theorem sum_cellWidth_eq (mesh : SpatialMesh) :
    ∑ i : Fin mesh.nx, cellWidth mesh i = domainLength mesh := by
  rcases mesh with ⟨nx, hnx, edges, edges0, hmono⟩
  cases nx with
  | zero => exact absurd hnx (by omega)
  | succ m =>
    simp only [cellWidth_def, domainLength_def]
    rw [sum_fin_succ_sub (fun i : Fin (m + 1) ↦ edges i.succ)
      (fun i : Fin (m + 1) ↦ edges i.castSucc) (fun _ ↦ rfl)]
    simp only [Fin.succ_last, Fin.castSucc_zero, edges0, sub_zero]

/-- Left linear-discontinuous (LD) Lagrange basis function $b_{L,i}(x) = (x_{i+1} - x)/\Delta x_i$
on cell `i`. -/
def ldBasisLeft (mesh : SpatialMesh) (i : Fin mesh.nx) (x : ℝ) : ℝ :=
  (mesh.edges i.succ - x) / cellWidth mesh i

/-- Definitional unfolding of `ldBasisLeft`. -/
theorem ldBasisLeft_def (mesh : SpatialMesh) (i : Fin mesh.nx) (x : ℝ) :
    ldBasisLeft mesh i x = (mesh.edges i.succ - x) / cellWidth mesh i := rfl

/-- Right linear-discontinuous (LD) Lagrange basis function $b_{R,i}(x) = (x - x_i)/\Delta x_i$
on cell `i`. -/
def ldBasisRight (mesh : SpatialMesh) (i : Fin mesh.nx) (x : ℝ) : ℝ :=
  (x - mesh.edges i.castSucc) / cellWidth mesh i

/-- Definitional unfolding of `ldBasisRight`. -/
theorem ldBasisRight_def (mesh : SpatialMesh) (i : Fin mesh.nx) (x : ℝ) :
    ldBasisRight mesh i x = (x - mesh.edges i.castSucc) / cellWidth mesh i := rfl

/-- Cell-local LD linear expansion $u_i(x) = u_{i,L} b_{L,i}(x) + u_{i,R} b_{R,i}(x)$. -/
def ldCellExpand (mesh : SpatialMesh) (i : Fin mesh.nx) (u : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  u 0 * ldBasisLeft mesh i x + u 1 * ldBasisRight mesh i x

/-- Definitional unfolding of `ldCellExpand`. -/
theorem ldCellExpand_def (mesh : SpatialMesh) (i : Fin mesh.nx) (u : Fin 2 → ℝ) (x : ℝ) :
    ldCellExpand mesh i u x = u 0 * ldBasisLeft mesh i x + u 1 * ldBasisRight mesh i x := rfl

/-- Kronecker-delta value $b_{L,i}(x_i) = 1$ at the left edge of cell `i`. -/
@[simp] theorem ldBasisLeft_at_left (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ldBasisLeft mesh i (mesh.edges i.castSucc) = 1 := by
  rw [ldBasisLeft_def, ← cellWidth_def, div_self (cellWidth_ne_zero mesh i)]

/-- Kronecker-delta value $b_{L,i}(x_{i+1}) = 0$ at the right edge of cell `i`. -/
@[simp] theorem ldBasisLeft_at_right (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ldBasisLeft mesh i (mesh.edges i.succ) = 0 := by rw [ldBasisLeft_def, sub_self, zero_div]

/-- Kronecker-delta value $b_{R,i}(x_i) = 0$ at the left edge of cell `i`. -/
@[simp] theorem ldBasisRight_at_left (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ldBasisRight mesh i (mesh.edges i.castSucc) = 0 := by rw [ldBasisRight_def, sub_self, zero_div]

/-- Kronecker-delta value $b_{R,i}(x_{i+1}) = 1$ at the right edge of cell `i`. -/
@[simp] theorem ldBasisRight_at_right (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ldBasisRight mesh i (mesh.edges i.succ) = 1 := by
  rw [ldBasisRight_def, ← cellWidth_def, div_self (cellWidth_ne_zero mesh i)]

/-- Evaluation of `ldCellExpand` at the left cell edge recovers `u 0`. -/
@[simp] theorem ldCellExpand_at_left (mesh : SpatialMesh) (i : Fin mesh.nx) (u : Fin 2 → ℝ) :
    ldCellExpand mesh i u (mesh.edges i.castSucc) = u 0 := by simp [ldCellExpand_def]

/-- Evaluation of `ldCellExpand` at the right cell edge recovers `u 1`. -/
@[simp] theorem ldCellExpand_at_right (mesh : SpatialMesh) (i : Fin mesh.nx) (u : Fin 2 → ℝ) :
    ldCellExpand mesh i u (mesh.edges i.succ) = u 1 := by simp [ldCellExpand_def]

/-- Partition of unity $b_{L,i}(x) + b_{R,i}(x) = 1$ on cell `i`. -/
theorem ldBasisLeft_add_ldBasisRight (mesh : SpatialMesh) (i : Fin mesh.nx) (x : ℝ) :
    ldBasisLeft mesh i x + ldBasisRight mesh i x = 1 := by
  rw [ldBasisLeft_def, ldBasisRight_def, ← add_div, show mesh.edges i.succ - x +
    (x - mesh.edges i.castSucc) = cellWidth mesh i from by rw [cellWidth_def]; ring,
    div_self (cellWidth_ne_zero mesh i)]

private theorem continuous_ldBasisLeft (mesh : SpatialMesh) (i : Fin mesh.nx) :
    Continuous (ldBasisLeft mesh i) :=
  (continuous_const.sub continuous_id).div_const (cellWidth mesh i)

private theorem continuous_ldBasisRight (mesh : SpatialMesh) (i : Fin mesh.nx) :
    Continuous (ldBasisRight mesh i) :=
  (continuous_id.sub continuous_const).div_const (cellWidth mesh i)

private theorem integral_const_sub_pow_div (a b c : ℝ) (hc : c ≠ 0) (k : ℕ) :
    ∫ x in a..b, (b - x) ^ k / c = (b - a) ^ (k + 1) / ((k + 1 : ℕ) * c) := by
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
      (((hasDerivAt_pow (k + 1) (b - x)).comp x ((hasDerivAt_id x).const_sub b)).neg.div_const
        ((k + 1 : ℕ) * c)).congr_deriv (by simp only [Nat.add_sub_cancel]; field_simp [hc, hk1]))
      (Continuous.intervalIntegrable (by fun_prop) a b)]; simp; ring

private theorem integral_sub_const_pow_div (a b c : ℝ) (hc : c ≠ 0) (k : ℕ) :
    ∫ x in a..b, (x - a) ^ k / c = (b - a) ^ (k + 1) / ((k + 1 : ℕ) * c) := by
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
      (((hasDerivAt_pow (k + 1) (x - a)).comp x ((hasDerivAt_id x).sub_const a)).div_const
        ((k + 1 : ℕ) * c)).congr_deriv (by simp only [Nat.add_sub_cancel]; field_simp [hc, hk1]))
      (Continuous.intervalIntegrable (by fun_prop) a b)]; simp

/-- Cell integral $\int_{x_i}^{x_{i+1}} b_{L,i}(x)\,dx = \Delta x_i / 2$. -/
theorem integral_ldBasisLeft_eq (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ), ldBasisLeft mesh i x =
      cellWidth mesh i / 2 := by
  have hdx := cellWidth_ne_zero mesh i
  rw [show ldBasisLeft mesh i = fun x ↦ (mesh.edges i.succ - x) ^ 1 / cellWidth mesh i from
    funext fun x ↦ by rw [ldBasisLeft_def, pow_one], integral_const_sub_pow_div _ _ _ hdx 1,
    ← cellWidth_def]; norm_num; field_simp [hdx]

/-- Cell integral $\int_{x_i}^{x_{i+1}} b_{R,i}(x)\,dx = \Delta x_i / 2$. -/
theorem integral_ldBasisRight_eq (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ), ldBasisRight mesh i x =
      cellWidth mesh i / 2 := by
  have hdx := cellWidth_ne_zero mesh i
  rw [show ldBasisRight mesh i = fun x ↦ (x - mesh.edges i.castSucc) ^ 1 / cellWidth mesh i from
    funext fun x ↦ by rw [ldBasisRight_def, pow_one], integral_sub_const_pow_div _ _ _ hdx 1,
    ← cellWidth_def]; norm_num; field_simp [hdx]

/-- Diagonal $L^2$ mass matrix entry $\int_{x_i}^{x_{i+1}} b_{L,i}(x)^2\,dx = \Delta x_i / 3$. -/
theorem integral_ldBasisLeft_sq (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ), ldBasisLeft mesh i x ^ 2 =
      cellWidth mesh i / 3 := by
  have hdx := cellWidth_ne_zero mesh i
  rw [show (fun x ↦ ldBasisLeft mesh i x ^ 2) = fun x ↦
      (mesh.edges i.succ - x) ^ 2 / cellWidth mesh i ^ 2 from funext fun x ↦ by
      rw [ldBasisLeft_def, div_pow],
    integral_const_sub_pow_div _ _ _ (pow_ne_zero 2 hdx) 2, ← cellWidth_def]
  norm_num; field_simp [hdx]

/-- Diagonal $L^2$ mass matrix entry $\int_{x_i}^{x_{i+1}} b_{R,i}(x)^2\,dx = \Delta x_i / 3$. -/
theorem integral_ldBasisRight_sq (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ), ldBasisRight mesh i x ^ 2 =
      cellWidth mesh i / 3 := by
  have hdx := cellWidth_ne_zero mesh i
  rw [show (fun x ↦ ldBasisRight mesh i x ^ 2) = fun x ↦
      (x - mesh.edges i.castSucc) ^ 2 / cellWidth mesh i ^ 2 from funext fun x ↦ by
      rw [ldBasisRight_def, div_pow],
    integral_sub_const_pow_div _ _ _ (pow_ne_zero 2 hdx) 2, ← cellWidth_def]
  norm_num; field_simp [hdx]

/-- Off-diagonal $L^2$ mass matrix entry
$\int_{x_i}^{x_{i+1}} b_{L,i}(x) b_{R,i}(x)\,dx = \Delta x_i / 6$. -/
theorem integral_ldBasisLeft_mul_ldBasisRight (mesh : SpatialMesh) (i : Fin mesh.nx) :
    ∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ),
        ldBasisLeft mesh i x * ldBasisRight mesh i x = cellWidth mesh i / 6 := by
  set a := mesh.edges i.castSucc; set b := mesh.edges i.succ; set dx := cellWidth mesh i
  have hdx := cellWidth_ne_zero mesh i
  have hba : b - a = dx := (cellWidth_def mesh i).symm
  rw [show (fun x ↦ ldBasisLeft mesh i x * ldBasisRight mesh i x) =
      fun x ↦ (x - a) ^ 1 / dx - (x - a) ^ 2 / dx ^ 2 from funext fun x ↦ by
      rw [ldBasisLeft_def, ldBasisRight_def]
      change ((b - x) / dx) * ((x - a) / dx) = (x - a) ^ 1 / dx - (x - a) ^ 2 / dx ^ 2
      rw [show b - x = dx - (x - a) from by linear_combination hba]; field_simp [hdx],
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    integral_sub_const_pow_div _ _ _ hdx 1,
    integral_sub_const_pow_div _ _ _ (pow_ne_zero 2 hdx) 2, hba]
  norm_num; field_simp [hdx]; ring

/-- Row-sum mass lumping for row $L$: $\Delta x_i / 3 + \Delta x_i / 6 = \Delta x_i / 2$. -/
theorem ldMassLumping_rowSum_left (mesh : SpatialMesh) (i : Fin mesh.nx) :
    (∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ), ldBasisLeft mesh i x ^ 2) +
      (∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ),
        ldBasisLeft mesh i x * ldBasisRight mesh i x) = cellWidth mesh i / 2 := by
  rw [integral_ldBasisLeft_sq, integral_ldBasisLeft_mul_ldBasisRight]; ring

/-- Row-sum mass lumping for row $R$: $\Delta x_i / 6 + \Delta x_i / 3 = \Delta x_i / 2$. -/
theorem ldMassLumping_rowSum_right (mesh : SpatialMesh) (i : Fin mesh.nx) :
    (∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ),
        ldBasisLeft mesh i x * ldBasisRight mesh i x) +
      (∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ), ldBasisRight mesh i x ^ 2) =
      cellWidth mesh i / 2 := by
  rw [integral_ldBasisLeft_mul_ldBasisRight, integral_ldBasisRight_sq]; ring

/-- Derivative of the left LD basis function: $\frac{db_{L,i}}{dx}(x) = -1/\Delta x_i$. -/
theorem deriv_ldBasisLeft (mesh : SpatialMesh) (i : Fin mesh.nx) (x : ℝ) :
    deriv (ldBasisLeft mesh i) x = -(1 / cellWidth mesh i) := by
  rw [show ldBasisLeft mesh i = fun t : ℝ ↦ (mesh.edges i.succ - t) / cellWidth mesh i from
    funext (ldBasisLeft_def mesh i)]
  exact (((hasDerivAt_id x).const_sub (mesh.edges i.succ)).div_const (cellWidth mesh i)).congr_deriv
    (by ring) |>.deriv

/-- Derivative of the right LD basis function: $\frac{db_{R,i}}{dx}(x) = 1/\Delta x_i$. -/
theorem deriv_ldBasisRight (mesh : SpatialMesh) (i : Fin mesh.nx) (x : ℝ) :
    deriv (ldBasisRight mesh i) x = 1 / cellWidth mesh i := by
  rw [show ldBasisRight mesh i = fun t : ℝ ↦ (t - mesh.edges i.castSucc) / cellWidth mesh i from
    funext (ldBasisRight_def mesh i)]
  exact (((hasDerivAt_id x).sub_const (mesh.edges i.castSucc)).div_const (cellWidth mesh i)).deriv

private theorem integral_neg_const_deriv_mul_expand (mesh : SpatialMesh) (i : Fin mesh.nx)
    (u : Fin 2 → ℝ) (g : ℝ → ℝ) (c : ℝ) (hg : ∀ x, g x = c) :
    -(∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ), g x * ldCellExpand mesh i u x) =
      -(c * cellWidth mesh i) * ((1 / 2 : ℝ) * (u 0 + u 1)) := by
  set a := mesh.edges i.castSucc; set b := mesh.edges i.succ
  rw [intervalIntegral.integral_congr (fun x _ ↦ by rw [hg x, ldCellExpand_def]),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((continuous_ldBasisLeft mesh i).const_mul (u 0) |>.intervalIntegrable a b)
      ((continuous_ldBasisRight mesh i).const_mul (u 1) |>.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_ldBasisLeft_eq, integral_ldBasisRight_eq]; ring

/-- Variational integration-by-parts interior volume integral for row $L$:
$-\int_{x_i}^{x_{i+1}} \frac{db_{L,i}}{dx}(x) u_i(x)\,dx = \frac{1}{2}(u_0 + u_1)$, showing why
the $1/\Delta x_i$ derivative factor cancels $\Delta x_i$ in the streaming term. -/
theorem integral_neg_deriv_ldBasisLeft_mul_expand (mesh : SpatialMesh) (i : Fin mesh.nx)
    (u : Fin 2 → ℝ) :
    -(∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ),
        deriv (ldBasisLeft mesh i) x * ldCellExpand mesh i u x) = (1 / 2 : ℝ) * (u 0 + u 1) := by
  rw [integral_neg_const_deriv_mul_expand mesh i u _ _ (deriv_ldBasisLeft mesh i)]
  field_simp [cellWidth_ne_zero mesh i]

/-- Variational integration-by-parts interior volume integral for row $R$:
$-\int_{x_i}^{x_{i+1}} \frac{db_{R,i}}{dx}(x) u_i(x)\,dx = -\frac{1}{2}(u_0 + u_1)$, showing why
the $1/\Delta x_i$ derivative factor cancels $\Delta x_i$ in the streaming term. -/
theorem integral_neg_deriv_ldBasisRight_mul_expand (mesh : SpatialMesh) (i : Fin mesh.nx)
    (u : Fin 2 → ℝ) :
    -(∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ),
        deriv (ldBasisRight mesh i) x * ldCellExpand mesh i u x) =
      -(1 / 2 : ℝ) * (u 0 + u 1) := by
  rw [integral_neg_const_deriv_mul_expand mesh i u _ _ (deriv_ldBasisRight mesh i)]
  field_simp [cellWidth_ne_zero mesh i]

end SpatialMeshAndBasis

section LLDMatrices

/-- LLD boundary trace matrix $\mathbb{L}^b = \mathrm{diag}(-1, 1)$. -/
def lldBoundaryMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then -1 else if r = 1 ∧ c = 1 then 1 else 0

/-- Definitional unfolding of `lldBoundaryMatrix`. -/
theorem lldBoundaryMatrix_def :
    lldBoundaryMatrix =
      Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then -1 else if r = 1 ∧ c = 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `lldBoundaryMatrix`. -/
@[simp] theorem lldBoundaryMatrix_apply (r c : Fin 2) :
    lldBoundaryMatrix r c = if r = 0 ∧ c = 0 then -1 else if r = 1 ∧ c = 1 then 1 else 0 := rfl

/-- Left-row evaluation `(lldBoundaryMatrix *ᵥ u) 0 = -(u 0)`. -/
@[simp] theorem lldBoundaryMatrix_mulVec_zero (u : Fin 2 → ℝ) :
    (lldBoundaryMatrix *ᵥ u) 0 = -(u 0) := by simp [Matrix.mulVec, dotProduct]

/-- Right-row evaluation `(lldBoundaryMatrix *ᵥ u) 1 = u 1`. -/
@[simp] theorem lldBoundaryMatrix_mulVec_one (u : Fin 2 → ℝ) :
    (lldBoundaryMatrix *ᵥ u) 1 = u 1 := by simp [Matrix.mulVec, dotProduct]

/-- Vector evaluation `lldBoundaryMatrix *ᵥ u = ![-(u 0), u 1]`. -/
theorem lldBoundaryMatrix_mulVec (u : Fin 2 → ℝ) :
    lldBoundaryMatrix *ᵥ u = ![-(u 0), u 1] := by ext r; fin_cases r <;> simp

/-- LLD interior gradient matrix $\mathbb{L} = \frac{1}{2}\begin{bmatrix} 1 & 1 \\ -1 & -1
\end{bmatrix}$. -/
def lldInteriorMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r _ ↦ if r = 0 then 1 / 2 else -(1 / 2)

/-- Definitional unfolding of `lldInteriorMatrix`. -/
theorem lldInteriorMatrix_def :
    lldInteriorMatrix = Matrix.of fun r _ ↦ if r = 0 then 1 / 2 else -(1 / 2) := rfl

/-- Entrywise evaluation of `lldInteriorMatrix`. -/
@[simp] theorem lldInteriorMatrix_apply (r c : Fin 2) :
    lldInteriorMatrix r c = if r = 0 then 1 / 2 else -(1 / 2) := rfl

/-- Left-row evaluation `(lldInteriorMatrix *ᵥ u) 0 = (1 / 2) * (u 0 + u 1)`. -/
@[simp] theorem lldInteriorMatrix_mulVec_zero (u : Fin 2 → ℝ) :
    (lldInteriorMatrix *ᵥ u) 0 = (1 / 2) * (u 0 + u 1) := by simp [Matrix.mulVec, dotProduct]; ring

/-- Right-row evaluation `(lldInteriorMatrix *ᵥ u) 1 = -(1 / 2) * (u 0 + u 1)`. -/
@[simp] theorem lldInteriorMatrix_mulVec_one (u : Fin 2 → ℝ) :
    (lldInteriorMatrix *ᵥ u) 1 = -(1 / 2) * (u 0 + u 1) := by
  simp [Matrix.mulVec, dotProduct]; ring

/-- Vector evaluation `lldInteriorMatrix *ᵥ u = ![(1/2)*(u 0 + u 1), -(1/2)*(u 0 + u 1)]`. -/
theorem lldInteriorMatrix_mulVec (u : Fin 2 → ℝ) :
    lldInteriorMatrix *ᵥ u = ![(1 / 2) * (u 0 + u 1), -(1 / 2) * (u 0 + u 1)] := by
  ext r; fin_cases r <;> simp

/-- LLD lumped mass matrix $\mathbb{M} = \frac{1}{2}\mathrm{diag}(1, 1)$. -/
def lldMassMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦ if r = c then 1 / 2 else 0

/-- Definitional unfolding of `lldMassMatrix`. -/
theorem lldMassMatrix_def : lldMassMatrix = Matrix.of fun r c ↦ if r = c then 1 / 2 else 0 := rfl

/-- Entrywise evaluation of `lldMassMatrix`. -/
@[simp] theorem lldMassMatrix_apply (r c : Fin 2) :
    lldMassMatrix r c = if r = c then 1 / 2 else 0 := rfl

/-- Left-row evaluation `(lldMassMatrix *ᵥ u) 0 = (1 / 2) * u 0`. -/
@[simp] theorem lldMassMatrix_mulVec_zero (u : Fin 2 → ℝ) :
    (lldMassMatrix *ᵥ u) 0 = (1 / 2) * u 0 := by simp [Matrix.mulVec, dotProduct]

/-- Right-row evaluation `(lldMassMatrix *ᵥ u) 1 = (1 / 2) * u 1`. -/
@[simp] theorem lldMassMatrix_mulVec_one (u : Fin 2 → ℝ) :
    (lldMassMatrix *ᵥ u) 1 = (1 / 2) * u 1 := by simp [Matrix.mulVec, dotProduct]

/-- Vector evaluation `lldMassMatrix *ᵥ u = ![(1/2) * u 0, (1/2) * u 1]`. -/
theorem lldMassMatrix_mulVec (u : Fin 2 → ℝ) :
    lldMassMatrix *ᵥ u = ![(1 / 2) * u 0, (1 / 2) * u 1] := by ext r; fin_cases r <;> simp

/-- Entrywise Hadamard product `(u ⊙ v) α = u α * v α` on 2-component cell vectors. -/
def hadamardVec (u v : Fin 2 → ℝ) : Fin 2 → ℝ := fun α ↦ u α * v α

/-- Definitional unfolding of `hadamardVec`. -/
theorem hadamardVec_def (u v : Fin 2 → ℝ) : hadamardVec u v = fun α ↦ u α * v α := rfl

/-- Componentwise evaluation of `hadamardVec`. -/
@[simp] theorem hadamardVec_apply (u v : Fin 2 → ℝ) (α : Fin 2) :
    hadamardVec u v α = u α * v α := rfl

/-- Variational integration-by-parts identity connecting the cell-edge and volume integrals of
$\frac{du_i}{dx}$ directly to $\mathbb{L}^b \boldsymbol{u}^b + \mathbb{L} \boldsymbol{u}$. -/
theorem variational_streaming_eq_lld (mesh : SpatialMesh) (i : Fin mesh.nx) (ub u : Fin 2 → ℝ) :
    (ldBasisLeft mesh i (mesh.edges i.succ) * ub 1 -
        ldBasisLeft mesh i (mesh.edges i.castSucc) * ub 0 -
        ∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ),
          deriv (ldBasisLeft mesh i) x * ldCellExpand mesh i u x =
        (lldBoundaryMatrix *ᵥ ub + lldInteriorMatrix *ᵥ u) 0) ∧
      (ldBasisRight mesh i (mesh.edges i.succ) * ub 1 -
        ldBasisRight mesh i (mesh.edges i.castSucc) * ub 0 -
        ∫ x in (mesh.edges i.castSucc)..(mesh.edges i.succ),
          deriv (ldBasisRight mesh i) x * ldCellExpand mesh i u x =
        (lldBoundaryMatrix *ᵥ ub + lldInteriorMatrix *ᵥ u) 1) := by
  refine ⟨?_, ?_⟩
  · rw [ldBasisLeft_at_right, ldBasisLeft_at_left, zero_mul, one_mul, zero_sub,
      sub_eq_add_neg, integral_neg_deriv_ldBasisLeft_mul_expand]; simp
  · rw [ldBasisRight_at_right, ldBasisRight_at_left, one_mul, zero_mul, sub_zero,
      sub_eq_add_neg, integral_neg_deriv_ldBasisRight_mul_expand]; simp

/-- Skew-symmetry identity for $\mathbb{L}$ up to cell-endpoint differences:
`u ⬝ᵥ (lldInteriorMatrix *ᵥ v) + v ⬝ᵥ (lldInteriorMatrix *ᵥ u) = u 0 * v 0 - u 1 * v 1`. -/
theorem dotProduct_lldInteriorMatrix_symm (u v : Fin 2 → ℝ) :
    dotProduct u (lldInteriorMatrix *ᵥ v) + dotProduct v (lldInteriorMatrix *ᵥ u) =
      u 0 * v 0 - u 1 * v 1 := by simp [dotProduct, Fin.sum_univ_two]; ring

/-- Quadratic positivity identity for the lumped mass matrix $\mathbb{M}$:
`u ⬝ᵥ (lldMassMatrix *ᵥ u) = (1 / 2) * (u 0 ^ 2 + u 1 ^ 2)`. -/
theorem dotProduct_lldMassMatrix_self (u : Fin 2 → ℝ) :
    dotProduct u (lldMassMatrix *ᵥ u) = (1 / 2) * (u 0 ^ 2 + u 1 ^ 2) := by
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Bilinear evaluation `u ⬝ᵥ (lldBoundaryMatrix *ᵥ v) = u 1 * v 1 - u 0 * v 0`. -/
theorem dotProduct_lldBoundaryMatrix (u v : Fin 2 → ℝ) :
    dotProduct u (lldBoundaryMatrix *ᵥ v) = u 1 * v 1 - u 0 * v 0 := by
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Bilinear evaluation `u ⬝ᵥ (lldMassMatrix *ᵥ v) = (1 / 2) * (u 0 * v 0 + u 1 * v 1)`. -/
theorem dotProduct_lldMassMatrix (u v : Fin 2 → ℝ) :
    dotProduct u (lldMassMatrix *ᵥ v) = (1 / 2) * (u 0 * v 0 + u 1 * v 1) := by
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Cell conservation row-sum identity: summing rows $0$ and $1$ of
$\mathbb{L}^b \boldsymbol{u}^b + \mathbb{L} \boldsymbol{u}$ cancels interior cell values and
leaves the net boundary difference `ub 1 - ub 0`. -/
theorem lldBoundaryMatrix_add_lldInteriorMatrix_sum (ub u : Fin 2 → ℝ) :
    (lldBoundaryMatrix *ᵥ ub + lldInteriorMatrix *ᵥ u) 0 +
      (lldBoundaryMatrix *ᵥ ub + lldInteriorMatrix *ᵥ u) 1 = ub 1 - ub 0 := by
  simp [Pi.add_apply]; ring

end LLDMatrices

section AngularQuadratureAndMoments

/-- Symmetric positive discrete-ordinates angular quadrature set $\{\mu_m, w_m\}_{m=0}^{n_\mu - 1}$
on $[-1, 1] \setminus \{0\}$ exact on polynomials of degree $\le 3$. -/
structure AngularQuadrature where
  /-- Number of discrete ordinate directions $n_\mu > 0$. -/
  nmu : ℕ
  /-- Discrete ordinate cosines $\mu_m \in [-1, 1] \setminus \{0\}$. -/
  mu : Fin nmu → ℝ
  /-- Strictly positive quadrature weights $w_m > 0$. -/
  weight : Fin nmu → ℝ
  /-- All ordinate cosines lie in $[-1, 1]$. -/
  mu_mem_Icc : ∀ m, mu m ∈ Set.Icc (-1 : ℝ) 1
  /-- All ordinate cosines are nonzero. -/
  mu_ne_zero : ∀ m, mu m ≠ 0
  /-- All quadrature weights are strictly positive. -/
  weight_pos : ∀ m, 0 < weight m
  /-- Zeroth quadrature moment $\sum_{m=0}^{n_\mu - 1} w_m = 2$. -/
  sum_weight_eq : ∑ m, weight m = 2
  /-- First quadrature moment $\sum_{m=0}^{n_\mu - 1} w_m \mu_m = 0$. -/
  sum_weight_mul_mu_eq : ∑ m, weight m * mu m = 0
  /-- Second quadrature moment $\sum_{m=0}^{n_\mu - 1} w_m \mu_m^2 = \frac{2}{3}$. -/
  sum_weight_mul_mu_sq_eq : ∑ m, weight m * mu m ^ 2 = 2 / 3
  /-- Third quadrature moment $\sum_{m=0}^{n_\mu - 1} w_m \mu_m^3 = 0$. -/
  sum_weight_mul_mu_cube_eq : ∑ m, weight m * mu m ^ 3 = 0

/-- Positivity $n_\mu > 0$ of the quadrature node count (since $\sum_m w_m = 2$). -/
theorem AngularQuadrature.nmu_pos (quad : AngularQuadrature) : 0 < quad.nmu := by
  rcases quad with ⟨nmu, mu, weight, _, _, _, hsum, _, _, _⟩
  cases nmu with | zero => simp at hsum | succ k => exact Nat.succ_pos k

/-- Quadrature orthogonality to $3\mu^2 - 1$: $\sum_m w_m (3\mu_m^2 - 1) = 0$. -/
theorem AngularQuadrature.sum_weight_mul_three_mu_sq_sub_one (quad : AngularQuadrature) :
    ∑ m : Fin quad.nmu, quad.weight m * (3 * quad.mu m ^ 2 - 1) = 0 := by
  rw [show (fun m : Fin quad.nmu ↦ quad.weight m * (3 * quad.mu m ^ 2 - 1)) = fun m ↦
      3 * (quad.weight m * quad.mu m ^ 2) - quad.weight m from funext fun m ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, quad.sum_weight_mul_mu_sq_eq,
    quad.sum_weight_eq]; ring

/-- Quadrature orthogonality to $\mu(3\mu^2 - 1)$: $\sum_m w_m \mu_m (3\mu_m^2 - 1) = 0$. -/
theorem AngularQuadrature.sum_weight_mul_mu_mul_three_mu_sq_sub_one (quad : AngularQuadrature) :
    ∑ m : Fin quad.nmu, quad.weight m * quad.mu m * (3 * quad.mu m ^ 2 - 1) = 0 := by
  rw [show (fun m : Fin quad.nmu ↦ quad.weight m * quad.mu m * (3 * quad.mu m ^ 2 - 1)) = fun m ↦
      3 * (quad.weight m * quad.mu m ^ 3) - quad.weight m * quad.mu m from funext fun m ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, quad.sum_weight_mul_mu_cube_eq,
    quad.sum_weight_mul_mu_eq]; ring

/-- Discrete cell-edge scalar flux vector $\boldsymbol{\phi}_i[\psi] \in \mathbb{R}^2$ on cell
`i`: $\phi_{i,\alpha} = 2\pi \sum_{m=0}^{n_\mu - 1} w_m \psi_{m,i,\alpha}$. -/
def discreteCellScalarFlux (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) : Fin 2 → ℝ :=
  fun α ↦ 2 * π * ∑ m, quad.weight m * ψ m i α

/-- Definitional unfolding of `discreteCellScalarFlux`. -/
theorem discreteCellScalarFlux_def (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) :
    discreteCellScalarFlux quad ψ i = fun α ↦ 2 * π * ∑ m, quad.weight m * ψ m i α := rfl

/-- Componentwise evaluation of `discreteCellScalarFlux`. -/
@[simp] theorem discreteCellScalarFlux_apply (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) :
    discreteCellScalarFlux quad ψ i α = 2 * π * ∑ m, quad.weight m * ψ m i α := rfl

/-- Discrete cell-edge angular current vector $\boldsymbol{J}_i[\psi] \in \mathbb{R}^2$ on cell
`i`: $J_{i,\alpha} = 2\pi \sum_{m=0}^{n_\mu - 1} w_m \mu_m \psi_{m,i,\alpha}$. -/
def discreteCellCurrent (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) : Fin 2 → ℝ :=
  fun α ↦ 2 * π * ∑ m, quad.weight m * quad.mu m * ψ m i α

/-- Definitional unfolding of `discreteCellCurrent`. -/
theorem discreteCellCurrent_def (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) :
    discreteCellCurrent quad ψ i = fun α ↦ 2 * π * ∑ m, quad.weight m * quad.mu m * ψ m i α := rfl

/-- Componentwise evaluation of `discreteCellCurrent`. -/
@[simp] theorem discreteCellCurrent_apply (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) :
    discreteCellCurrent quad ψ i α = 2 * π * ∑ m, quad.weight m * quad.mu m * ψ m i α := rfl

/-- Discrete cell-edge second-moment closure vector $\boldsymbol{P}_i[\psi] \in \mathbb{R}^2$ on
cell `i`: $P_{i,\alpha} = \frac{2\pi}{3} \sum_{m=0}^{n_\mu - 1} w_m (1 - 3\mu_m^2)
\psi_{m,i,\alpha}$. -/
def discreteCellSecondMoment (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) : Fin 2 → ℝ :=
  fun α ↦ (2 * π / 3) * ∑ m, quad.weight m * (1 - 3 * quad.mu m ^ 2) * ψ m i α

/-- Definitional unfolding of `discreteCellSecondMoment`. -/
theorem discreteCellSecondMoment_def (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) :
    discreteCellSecondMoment quad ψ i = fun α ↦
      (2 * π / 3) * ∑ m, quad.weight m * (1 - 3 * quad.mu m ^ 2) * ψ m i α := rfl

/-- Componentwise evaluation of `discreteCellSecondMoment`. -/
@[simp] theorem discreteCellSecondMoment_apply (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) :
    discreteCellSecondMoment quad ψ i α = (2 * π / 3) *
      ∑ m, quad.weight m * (1 - 3 * quad.mu m ^ 2) * ψ m i α := rfl

/-- Exact discrete second-moment identity:
$2\pi \sum_m w_m \mu_m^2 \psi_{m,i,\alpha} = \frac{1}{3} \phi_{i,\alpha} - P_{i,\alpha}$. -/
theorem two_pi_sum_weight_mul_mu_sq_mul_psi (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) :
    2 * π * ∑ m, quad.weight m * quad.mu m ^ 2 * ψ m i α =
      (1 / 3 : ℝ) * discreteCellScalarFlux quad ψ i α - discreteCellSecondMoment quad ψ i α := by
  rw [discreteCellScalarFlux_apply, discreteCellSecondMoment_apply,
    show (fun m ↦ quad.weight m * (1 - 3 * quad.mu m ^ 2) * ψ m i α) =
      fun m ↦ quad.weight m * ψ m i α - 3 * (quad.weight m * quad.mu m ^ 2 * ψ m i α) from
      funext fun m ↦ by ring, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Left cell-edge boundary closure factor
$B_{i,0}[\psi] = 2\pi \sum_{m=0}^{n_\mu - 1} w_m (\frac{1}{2} - |\mu_m|) \psi_{m,i,0}$. -/
def discreteCellBoundaryB0 (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) : ℝ :=
  2 * π * ∑ m, quad.weight m * (1 / 2 - |quad.mu m|) * ψ m i 0

/-- Definitional unfolding of `discreteCellBoundaryB0`. -/
theorem discreteCellBoundaryB0_def (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) :
    discreteCellBoundaryB0 quad ψ i =
      2 * π * ∑ m, quad.weight m * (1 / 2 - |quad.mu m|) * ψ m i 0 := rfl

/-- Right cell-edge boundary closure factor
$B_{i,1}[\psi] = 2\pi \sum_{m=0}^{n_\mu - 1} w_m (\frac{1}{2} - |\mu_m|) \psi_{m,i,1}$. -/
def discreteCellBoundaryB1 (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) : ℝ :=
  2 * π * ∑ m, quad.weight m * (1 / 2 - |quad.mu m|) * ψ m i 1

/-- Definitional unfolding of `discreteCellBoundaryB1`. -/
theorem discreteCellBoundaryB1_def (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) :
    discreteCellBoundaryB1 quad ψ i =
      2 * π * ∑ m, quad.weight m * (1 / 2 - |quad.mu m|) * ψ m i 1 := rfl

/-- Discrete incoming partial current at the left slab boundary $x = 0$:
$J_{in}^{+,\mathrm{disc}} = 2\pi \sum_{\mu_m > 0} w_m \mu_m \psi_{in,m}^+$. -/
def discreteInflowCurrentPos (quad : AngularQuadrature) (ψInPos : Fin quad.nmu → ℝ) : ℝ :=
  2 * π * ∑ m, if 0 < quad.mu m then quad.weight m * quad.mu m * ψInPos m else 0

/-- Definitional unfolding of `discreteInflowCurrentPos`. -/
theorem discreteInflowCurrentPos_def (quad : AngularQuadrature) (ψInPos : Fin quad.nmu → ℝ) :
    discreteInflowCurrentPos quad ψInPos =
      2 * π * ∑ m, if 0 < quad.mu m then quad.weight m * quad.mu m * ψInPos m else 0 := rfl

/-- Discrete oriented incoming partial current at the right slab boundary $x = X$:
$J_{in}^{-,\mathrm{disc}} = 2\pi \sum_{\mu_m < 0} w_m \mu_m \psi_{in,m}^-$. -/
def discreteInflowCurrentNeg (quad : AngularQuadrature) (ψInNeg : Fin quad.nmu → ℝ) : ℝ :=
  2 * π * ∑ m, if quad.mu m < 0 then quad.weight m * quad.mu m * ψInNeg m else 0

/-- Definitional unfolding of `discreteInflowCurrentNeg`. -/
theorem discreteInflowCurrentNeg_def (quad : AngularQuadrature) (ψInNeg : Fin quad.nmu → ℝ) :
    discreteInflowCurrentNeg quad ψInNeg =
      2 * π * ∑ m, if quad.mu m < 0 then quad.weight m * quad.mu m * ψInNeg m else 0 := rfl

/-- Upwind cell-face angular flux trace $\boldsymbol{\psi}_{m,i}^b = [\psi_{m,i,L}^b,
\psi_{m,i,R}^b]^\top$ on cell `i` for ordinate `m`. -/
def upwindCellTrace (quad : AngularQuadrature) {nx : ℕ} (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (m : Fin quad.nmu) (i : Fin nx) (α : Fin 2) : ℝ :=
  if α = 0 then
    if 0 < quad.mu m then if i.val = 0 then ψInPos m else ψ m ⟨i.val - 1, by omega⟩ 1 else ψ m i 0
  else if quad.mu m < 0 then if h : i.val + 1 < nx then ψ m ⟨i.val + 1, h⟩ 0 else ψInNeg m
  else ψ m i 1

/-- Definitional unfolding of `upwindCellTrace`. -/
theorem upwindCellTrace_def (quad : AngularQuadrature) {nx : ℕ} (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (m : Fin quad.nmu) (i : Fin nx) (α : Fin 2) :
    upwindCellTrace quad ψInPos ψInNeg ψ m i α = if α = 0 then
        if 0 < quad.mu m then if i.val = 0 then ψInPos m else ψ m ⟨i.val - 1, by omega⟩ 1
        else ψ m i 0
      else if quad.mu m < 0 then if h : i.val + 1 < nx then ψ m ⟨i.val + 1, h⟩ 0 else ψInNeg m
      else ψ m i 1 := rfl

/-- Single-valuedness of the upwind trace across every interior cell interface
$x_{i+1}$: $\psi_{m,i+1,L}^b = \psi_{m,i,R}^b$ for all `i : Fin n` in an `(n + 1)`-cell mesh. -/
theorem upwindCellTrace_interior_eq (quad : AngularQuadrature) {n : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin (n + 1) → Fin 2 → ℝ)
    (m : Fin quad.nmu) (i : Fin n) :
    upwindCellTrace quad ψInPos ψInNeg ψ m i.succ 0 =
      upwindCellTrace quad ψInPos ψInNeg ψ m i.castSucc 1 := by
  rw [upwindCellTrace_def, upwindCellTrace_def]; simp only [↓reduceIte, one_ne_zero]
  rcases lt_trichotomy (quad.mu m) 0 with hneg | hzero | hpos
  · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg,
      dite_eq_left (by simp [Fin.val_castSucc] : (i.castSucc : Fin (n + 1)).val + 1 < n + 1)]; rfl
  · exact absurd hzero (quad.mu_ne_zero m)
  · rw [ite_eq_left hpos, ite_eq_right (by simp [Fin.val_succ] : (i.succ : Fin (n + 1)).val ≠ 0),
      ite_eq_right (not_lt.mpr hpos.le)]; rfl

private theorem upwindCellTrace_left_boundary (quad : AngularQuadrature) {nx : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (m : Fin quad.nmu) (i : Fin nx) (hi : i.val = 0) :
    upwindCellTrace quad ψInPos ψInNeg ψ m i 0 =
      if 0 < quad.mu m then ψInPos m else ψ m i 0 := by rw [upwindCellTrace_def]; simp [hi]

private theorem upwindCellTrace_right_boundary (quad : AngularQuadrature) {nx : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (m : Fin quad.nmu) (i : Fin nx) (hi : ¬ i.val + 1 < nx) :
    upwindCellTrace quad ψInPos ψInNeg ψ m i 1 =
      if quad.mu m < 0 then ψInNeg m else ψ m i 1 := by
  rw [upwindCellTrace_def]; simp [dite_eq_right hi]

/-- Discrete nonlinear Eddington factor $E_{i,\alpha} =
(\sum_{m'} \mu_{m'}^2 \psi_{m',i,\alpha} w_{m'}) / (\sum_{m'} \psi_{m',i,\alpha} w_{m'})$. -/
def discreteEddingtonFactor (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) : Fin 2 → ℝ :=
  fun α ↦ (∑ m', quad.weight m' * quad.mu m' ^ 2 * ψ m' i α) / (∑ m', quad.weight m' * ψ m' i α)

/-- Definitional unfolding of `discreteEddingtonFactor`. -/
theorem discreteEddingtonFactor_def (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) :
    discreteEddingtonFactor quad ψ i = fun α ↦
      (∑ m', quad.weight m' * quad.mu m' ^ 2 * ψ m' i α) / (∑ m', quad.weight m' * ψ m' i α) :=
  rfl

/-- Componentwise evaluation of `discreteEddingtonFactor`. -/
@[simp] theorem discreteEddingtonFactor_apply (quad : AngularQuadrature) {nx : ℕ}
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) :
    discreteEddingtonFactor quad ψ i α =
      (∑ m', quad.weight m' * quad.mu m' ^ 2 * ψ m' i α) / (∑ m', quad.weight m' * ψ m' i α) :=
  rfl

/-- Discrete nonlinear phase-residual factor $F_{s,m,i,\alpha}^* =
(\sum_{m'} f_{s,i}^*(\mu_{m'}, \mu_m) \psi_{m',i,\alpha} w_{m'}) /
(\sum_{m'} \psi_{m',i,\alpha} w_{m'})$. -/
def discreteResidualFactor (quad : AngularQuadrature) {nx : ℕ} (fs : Fin nx → ℝ → ℝ)
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (m : Fin quad.nmu) (i : Fin nx) : Fin 2 → ℝ :=
  fun α ↦ (∑ m',
      quad.weight m' * azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) * ψ m' i α) /
    (∑ m', quad.weight m' * ψ m' i α)

/-- Definitional unfolding of `discreteResidualFactor`. -/
theorem discreteResidualFactor_def (quad : AngularQuadrature) {nx : ℕ} (fs : Fin nx → ℝ → ℝ)
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (m : Fin quad.nmu) (i : Fin nx) :
    discreteResidualFactor quad fs ψ m i = fun α ↦ (∑ m', quad.weight m' *
        azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) * ψ m' i α) /
      (∑ m', quad.weight m' * ψ m' i α) := rfl

/-- Componentwise evaluation of `discreteResidualFactor`. -/
@[simp] theorem discreteResidualFactor_apply (quad : AngularQuadrature) {nx : ℕ}
    (fs : Fin nx → ℝ → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (m : Fin quad.nmu) (i : Fin nx) (α : Fin 2) :
    discreteResidualFactor quad fs ψ m i α = (∑ m', quad.weight m' *
        azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) * ψ m' i α) /
      (∑ m', quad.weight m' * ψ m' i α) := rfl

/-- Discrete angular quadrature exactness on the truncated $P_2$ scattering residual: the $0$-th
and $1$-st discrete moments of $\mu \mapsto f_{s,i}^*(\mu', \mu)$ vanish for every cell `i` and
incoming ordinate `m'`. -/
def QuadratureVanishesResidual (quad : AngularQuadrature) {nx : ℕ} (fs : Fin nx → ℝ → ℝ) : Prop :=
  ∀ i m', (∑ m, quad.weight m * azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) = 0) ∧
    (∑ m, quad.weight m * quad.mu m *
      azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) = 0)

/-- Characterization of `QuadratureVanishesResidual`. -/
@[simp] theorem QuadratureVanishesResidual_iff (quad : AngularQuadrature) {nx : ℕ}
    (fs : Fin nx → ℝ → ℝ) :
    QuadratureVanishesResidual quad fs ↔ ∀ i m',
      (∑ m, quad.weight m * azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) = 0) ∧
      (∑ m, quad.weight m * quad.mu m *
        azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) = 0) := Iff.rfl

end AngularQuadratureAndMoments

section DiscreteLLDEquations

private theorem fin2_eq_zero_or_one (α : Fin 2) : α = 0 ∨ α = 1 := by fin_cases α <;> simp

private theorem lldBoundaryMatrix_mulVec_apply (u : Fin 2 → ℝ) (α : Fin 2) :
    (lldBoundaryMatrix *ᵥ u) α = if α = 0 then -u 0 else u 1 := by
  rcases fin2_eq_zero_or_one α with rfl | rfl <;> simp

private theorem lldInteriorMatrix_mulVec_apply (u : Fin 2 → ℝ) (α : Fin 2) :
    (lldInteriorMatrix *ᵥ u) α = (if α = 0 then 1 / 2 else -(1 / 2)) * (u 0 + u 1) := by
  rcases fin2_eq_zero_or_one α with rfl | rfl <;> simp

private theorem lldMassMatrix_mulVec_apply (u : Fin 2 → ℝ) (α : Fin 2) :
    (lldMassMatrix *ᵥ u) α = (1 / 2 : ℝ) * u α := by
  rcases fin2_eq_zero_or_one α with rfl | rfl <;> simp

/-- Cell-wise anisotropic scattering cross section $\sigma_{s,\ell,i} = \sigma_{s,i} f_{s,\ell,i}$.
-/
def discreteAnisotropicCrossSection {nx : ℕ} (σs : Fin nx → ℝ) (fs : Fin nx → ℝ → ℝ)
    (ℓ : ℕ) (i : Fin nx) : ℝ := σs i * phaseLegendreCoeff (fs i) ℓ

/-- Definitional unfolding of `discreteAnisotropicCrossSection`. -/
theorem discreteAnisotropicCrossSection_def {nx : ℕ} (σs : Fin nx → ℝ)
    (fs : Fin nx → ℝ → ℝ) (ℓ : ℕ) (i : Fin nx) :
    discreteAnisotropicCrossSection σs fs ℓ i = σs i * phaseLegendreCoeff (fs i) ℓ := rfl

/-- Right-hand side of the LLD-discretized high-order transport equation on cell `i` and ordinate
`m` with the nonlinear prolonged scattering operator. -/
def discreteProlongedRHS (quad : AngularQuadrature) (mesh : SpatialMesh) (σs : Fin mesh.nx → ℝ)
    (fs : Fin mesh.nx → ℝ → ℝ) (q φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (m : Fin quad.nmu) (i : Fin mesh.nx) :
    Fin 2 → ℝ :=
  ((cellWidth mesh i / (4 * π)) * σs i) • (phaseLegendreCoeff (fs i) 0 • (lldMassMatrix *ᵥ φ i) +
      (3 * phaseLegendreCoeff (fs i) 1 * quad.mu m) • (lldMassMatrix *ᵥ J i) +
      ((5 / 4) * phaseLegendreCoeff (fs i) 2 * (3 * quad.mu m ^ 2 - 1)) •
        (lldMassMatrix *ᵥ (3 • hadamardVec (discreteEddingtonFactor quad ψ i) (φ i) - φ i)) +
      (2 : ℝ) • (lldMassMatrix *ᵥ hadamardVec (discreteResidualFactor quad fs ψ m i) (φ i))) +
    ((1 / (4 * π)) * cellWidth mesh i) • (lldMassMatrix *ᵥ q i)

/-- Definitional unfolding of `discreteProlongedRHS`. -/
theorem discreteProlongedRHS_def (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (m : Fin quad.nmu) (i : Fin mesh.nx) :
    discreteProlongedRHS quad mesh σs fs q φ J ψ m i = ((cellWidth mesh i / (4 * π)) * σs i) •
        (phaseLegendreCoeff (fs i) 0 • (lldMassMatrix *ᵥ φ i) +
          (3 * phaseLegendreCoeff (fs i) 1 * quad.mu m) • (lldMassMatrix *ᵥ J i) +
          ((5 / 4) * phaseLegendreCoeff (fs i) 2 * (3 * quad.mu m ^ 2 - 1)) • (lldMassMatrix *ᵥ
            (3 • hadamardVec (discreteEddingtonFactor quad ψ i) (φ i) - φ i)) +
          (2 : ℝ) • (lldMassMatrix *ᵥ hadamardVec (discreteResidualFactor quad fs ψ m i) (φ i))) +
      ((1 / (4 * π)) * cellWidth mesh i) • (lldMassMatrix *ᵥ q i) := rfl

/-- Right-hand side of the LLD-discretized Boltzmann transport equation (BTE) on cell `i` and
ordinate `m` using direct discrete-ordinates scattering integration. -/
def discreteBTERHS (quad : AngularQuadrature) (mesh : SpatialMesh) (σs : Fin mesh.nx → ℝ)
    (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (m : Fin quad.nmu) (i : Fin mesh.nx) :
    Fin 2 → ℝ :=
  (cellWidth mesh i * σs i) • (lldMassMatrix *ᵥ fun α ↦
    ∑ m', quad.weight m' * azimuthalAvg (fs i) (quad.mu m') (quad.mu m) * ψ m' i α) +
    ((1 / (4 * π)) * cellWidth mesh i) • (lldMassMatrix *ᵥ q i)

/-- Definitional unfolding of `discreteBTERHS`. -/
theorem discreteBTERHS_def (quad : AngularQuadrature) (mesh : SpatialMesh) (σs : Fin mesh.nx → ℝ)
    (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (m : Fin quad.nmu) (i : Fin mesh.nx) :
    discreteBTERHS quad mesh σs fs q ψ m i = (cellWidth mesh i * σs i) • (lldMassMatrix *ᵥ
        fun α ↦ ∑ m', quad.weight m' * azimuthalAvg (fs i) (quad.mu m') (quad.mu m) * ψ m' i α) +
      ((1 / (4 * π)) * cellWidth mesh i) • (lldMassMatrix *ᵥ q i) := rfl

/-- Exact equivalence between `discreteProlongedRHS` and `discreteBTERHS` when `φ` and `J` equal
the discrete cell-edge scalar flux and current of `ψ` and cell-edge scalar fluxes are nonzero. -/
theorem discreteProlongedRHS_eq_discreteBTERHS {quad : AngularQuadrature} {mesh : SpatialMesh}
    {σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ} {q : Fin mesh.nx → Fin 2 → ℝ}
    {ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ} (hfs : ∀ i : Fin mesh.nx, Continuous (fs i))
    (hflux : ∀ (i : Fin mesh.nx) (α : Fin 2), discreteCellScalarFlux quad ψ i α ≠ 0)
    (m : Fin quad.nmu) (i : Fin mesh.nx) :
    discreteProlongedRHS quad mesh σs fs q
        (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) ψ m i =
      discreteBTERHS quad mesh σs fs q ψ m i := by
  ext α
  have hS0 : (∑ m' : Fin quad.nmu, quad.weight m' * ψ m' i α) ≠ 0 := by
    have hf := hflux i α; rw [discreteCellScalarFlux_apply] at hf; exact right_ne_zero_of_mul hf
  rw [discreteProlongedRHS_def, discreteBTERHS_def]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, lldMassMatrix_mulVec_apply,
    hadamardVec_apply, discreteCellScalarFlux_apply, discreteCellCurrent_apply,
    discreteEddingtonFactor_apply, discreteResidualFactor_apply]
  rw [show (fun m' ↦ quad.weight m' * azimuthalAvg (fs i) (quad.mu m') (quad.mu m) * ψ m' i α) =
      fun m' ↦ (1 / 2) * phaseLegendreCoeff (fs i) 0 * (quad.weight m' * ψ m' i α) +
        (3 / 2) * phaseLegendreCoeff (fs i) 1 * quad.mu m *
          (quad.weight m' * quad.mu m' * ψ m' i α) +
        (5 / 8) * phaseLegendreCoeff (fs i) 2 * (3 * quad.mu m ^ 2 - 1) *
          (3 * (quad.weight m' * quad.mu m' ^ 2 * ψ m' i α) - quad.weight m' * ψ m' i α) +
        quad.weight m' * azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) *
          ψ m' i α from funext fun m' ↦ by
      rw [azimuthalAvg_phaseFunction_eq (hfs i) (quad.mu_mem_Icc m') (quad.mu_mem_Icc m)]; ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp [hS0, Real.pi_ne_zero]; ring

/-- High-order LLD discrete-ordinates transport equation on `mesh` and `quad`. -/
def HoldsDiscreteHighOrderLLD (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) : Prop :=
  ∀ i m, quad.mu m • (lldBoundaryMatrix *ᵥ upwindCellTrace quad ψInPos ψInNeg ψ m i +
      lldInteriorMatrix *ᵥ ψ m i) + (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i) =
    discreteProlongedRHS quad mesh σs fs q φ J ψ m i

/-- Characterization of `HoldsDiscreteHighOrderLLD`. -/
@[simp] theorem HoldsDiscreteHighOrderLLD_iff (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) :
    HoldsDiscreteHighOrderLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ ↔
      ∀ i m, quad.mu m • (lldBoundaryMatrix *ᵥ upwindCellTrace quad ψInPos ψInNeg ψ m i +
          lldInteriorMatrix *ᵥ ψ m i) + (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i) =
        discreteProlongedRHS quad mesh σs fs q φ J ψ m i := Iff.rfl

/-- Direct LLD discrete-ordinates Boltzmann transport equation (BTE) on `mesh` and `quad`. -/
def HoldsDiscreteBTELLD (quad : AngularQuadrature) (mesh : SpatialMesh) (σt σs : Fin mesh.nx → ℝ)
    (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ) (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) : Prop :=
  ∀ i m, quad.mu m • (lldBoundaryMatrix *ᵥ upwindCellTrace quad ψInPos ψInNeg ψ m i +
      lldInteriorMatrix *ᵥ ψ m i) + (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i) =
    discreteBTERHS quad mesh σs fs q ψ m i

/-- Characterization of `HoldsDiscreteBTELLD`. -/
@[simp] theorem HoldsDiscreteBTELLD_iff (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) :
    HoldsDiscreteBTELLD quad mesh σt σs fs q ψInPos ψInNeg ψ ↔
      ∀ i m, quad.mu m • (lldBoundaryMatrix *ᵥ upwindCellTrace quad ψInPos ψInNeg ψ m i +
          lldInteriorMatrix *ᵥ ψ m i) + (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i) =
        discreteBTERHS quad mesh σs fs q ψ m i := Iff.rfl

/-- Half-range $P_1$ low-order cell-face angular current trace $\boldsymbol{J}_i^{b,\mathrm{LO}}$
on cell `i` and face `α`. -/
def losmFaceCurrentLO {nx : ℕ} (φ J : Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) : ℝ :=
  if α = 0 then if i.val = 0 then (1 / 2) * J i 0 - (1 / 4) * φ i 0
    else (1 / 2) * (J ⟨i.val - 1, by omega⟩ 1 + J i 0) +
      (1 / 4) * (φ ⟨i.val - 1, by omega⟩ 1 - φ i 0)
  else if h : i.val + 1 < nx then
    (1 / 2) * (J i 1 + J ⟨i.val + 1, h⟩ 0) + (1 / 4) * (φ i 1 - φ ⟨i.val + 1, h⟩ 0)
  else (1 / 2) * J i 1 + (1 / 4) * φ i 1

/-- Definitional unfolding of `losmFaceCurrentLO`. -/
theorem losmFaceCurrentLO_def {nx : ℕ} (φ J : Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) :
    losmFaceCurrentLO φ J i α = if α = 0 then if i.val = 0 then (1 / 2) * J i 0 - (1 / 4) * φ i 0
        else (1 / 2) * (J ⟨i.val - 1, by omega⟩ 1 + J i 0) +
          (1 / 4) * (φ ⟨i.val - 1, by omega⟩ 1 - φ i 0)
      else if h : i.val + 1 < nx then
        (1 / 2) * (J i 1 + J ⟨i.val + 1, h⟩ 0) + (1 / 4) * (φ i 1 - φ ⟨i.val + 1, h⟩ 0)
      else (1 / 2) * J i 1 + (1 / 4) * φ i 1 := rfl

/-- High-order boundary and interface closure contribution to the LOSM face current on cell `i` and
face `α`. -/
def losmFaceCurrentClosure (quad : AngularQuadrature) {nx : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (i : Fin nx) (α : Fin 2) : ℝ :=
  if α = 0 then if i.val = 0 then
      discreteInflowCurrentPos quad ψInPos + (1 / 2) * discreteCellBoundaryB0 quad ψ i
    else -(1 / 2) *
      (discreteCellBoundaryB1 quad ψ ⟨i.val - 1, by omega⟩ - discreteCellBoundaryB0 quad ψ i)
  else if h : i.val + 1 < nx then -(1 / 2) *
    (discreteCellBoundaryB1 quad ψ i - discreteCellBoundaryB0 quad ψ ⟨i.val + 1, h⟩)
  else discreteInflowCurrentNeg quad ψInNeg - (1 / 2) * discreteCellBoundaryB1 quad ψ i

/-- Definitional unfolding of `losmFaceCurrentClosure`. -/
theorem losmFaceCurrentClosure_def (quad : AngularQuadrature) {nx : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (i : Fin nx) (α : Fin 2) :
    losmFaceCurrentClosure quad ψInPos ψInNeg ψ i α = if α = 0 then if i.val = 0 then
          discreteInflowCurrentPos quad ψInPos + (1 / 2) * discreteCellBoundaryB0 quad ψ i
        else -(1 / 2) *
          (discreteCellBoundaryB1 quad ψ ⟨i.val - 1, by omega⟩ - discreteCellBoundaryB0 quad ψ i)
      else if h : i.val + 1 < nx then -(1 / 2) *
        (discreteCellBoundaryB1 quad ψ i - discreteCellBoundaryB0 quad ψ ⟨i.val + 1, h⟩)
      else discreteInflowCurrentNeg quad ψInNeg - (1 / 2) * discreteCellBoundaryB1 quad ψ i := rfl

/-- Total consistent LOSM cell-face current trace $\boldsymbol{J}_i^b$ on cell `i` and face `α`.
-/
def losmFaceCurrent (quad : AngularQuadrature) {nx : ℕ} (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (φ J : Fin nx → Fin 2 → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (i : Fin nx) (α : Fin 2) : ℝ :=
  losmFaceCurrentLO φ J i α + losmFaceCurrentClosure quad ψInPos ψInNeg ψ i α

/-- Definitional unfolding of `losmFaceCurrent`. -/
theorem losmFaceCurrent_def (quad : AngularQuadrature) {nx : ℕ} (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (φ J : Fin nx → Fin 2 → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (i : Fin nx) (α : Fin 2) :
    losmFaceCurrent quad ψInPos ψInNeg φ J ψ i α =
      losmFaceCurrentLO φ J i α + losmFaceCurrentClosure quad ψInPos ψInNeg ψ i α := rfl

/-- Single-valuedness of `losmFaceCurrent` across every interior cell interface $x_{i+1}$. -/
theorem losmFaceCurrent_interior_eq (quad : AngularQuadrature) {n : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (φ J : Fin (n + 1) → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin (n + 1) → Fin 2 → ℝ) (i : Fin n) :
    losmFaceCurrent quad ψInPos ψInNeg φ J ψ i.succ 0 =
      losmFaceCurrent quad ψInPos ψInNeg φ J ψ i.castSucc 1 := by
  have hne0 : (i.succ : Fin (n + 1)).val ≠ 0 := Nat.add_one_ne_zero i.val
  have hlt : (i.castSucc : Fin (n + 1)).val + 1 < n + 1 := by simp [Fin.val_castSucc]
  rw [losmFaceCurrent_def, losmFaceCurrent_def, losmFaceCurrentLO_def, losmFaceCurrentLO_def,
    losmFaceCurrentClosure_def, losmFaceCurrentClosure_def]
  simp only [↓reduceIte, one_ne_zero, hne0, dite_eq_left hlt]
  rw [show (⟨(i.succ : Fin (n + 1)).val - 1, by omega⟩ : Fin (n + 1)) = i.castSucc from
      Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc]),
    show (⟨(i.castSucc : Fin (n + 1)).val + 1, hlt⟩ : Fin (n + 1)) = i.succ from
      Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc])]

/-- Half-range $P_1$ low-order cell-face scalar flux trace $\boldsymbol{\phi}_i^{b,\mathrm{LO}}$
on cell `i` and face `α`. -/
def losmFaceScalarFluxLO {nx : ℕ} (φ J : Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) : ℝ :=
  if α = 0 then if i.val = 0 then (1 / 2) * φ i 0 - (3 / 4) * J i 0
    else (1 / 2) * (φ ⟨i.val - 1, by omega⟩ 1 + φ i 0) +
      (3 / 4) * (J ⟨i.val - 1, by omega⟩ 1 - J i 0)
  else if h : i.val + 1 < nx then
    (1 / 2) * (φ i 1 + φ ⟨i.val + 1, h⟩ 0) + (3 / 4) * (J i 1 - J ⟨i.val + 1, h⟩ 0)
  else (1 / 2) * φ i 1 + (3 / 4) * J i 1

/-- Definitional unfolding of `losmFaceScalarFluxLO`. -/
theorem losmFaceScalarFluxLO_def {nx : ℕ} (φ J : Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) :
    losmFaceScalarFluxLO φ J i α = if α = 0 then if i.val = 0 then (1 / 2) * φ i 0 - (3 / 4) * J i 0
        else (1 / 2) * (φ ⟨i.val - 1, by omega⟩ 1 + φ i 0) +
          (3 / 4) * (J ⟨i.val - 1, by omega⟩ 1 - J i 0)
      else if h : i.val + 1 < nx then
        (1 / 2) * (φ i 1 + φ ⟨i.val + 1, h⟩ 0) + (3 / 4) * (J i 1 - J ⟨i.val + 1, h⟩ 0)
      else (1 / 2) * φ i 1 + (3 / 4) * J i 1 := rfl

/-- Effective high-order cell-face second-moment closure $\boldsymbol{P}_i^{b,\mathrm{eff}}[\psi]$
on cell `i` and face `α`. -/
def losmFaceSecondMomentClosure (quad : AngularQuadrature) {nx : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (i : Fin nx) (α : Fin 2) : ℝ :=
  let ψb := upwindCellTrace quad ψInPos ψInNeg ψ
  discreteCellSecondMoment quad ψb i α + (1 / 3) *
    (losmFaceScalarFluxLO (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) i α -
      discreteCellScalarFlux quad ψb i α)

/-- Definitional unfolding of `losmFaceSecondMomentClosure`. -/
theorem losmFaceSecondMomentClosure_def (quad : AngularQuadrature) {nx : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ)
    (i : Fin nx) (α : Fin 2) :
    losmFaceSecondMomentClosure quad ψInPos ψInNeg ψ i α =
      discreteCellSecondMoment quad (upwindCellTrace quad ψInPos ψInNeg ψ) i α + (1 / 3) *
        (losmFaceScalarFluxLO (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) i α -
          discreteCellScalarFlux quad (upwindCellTrace quad ψInPos ψInNeg ψ) i α) := rfl

/-- Discrete low-order second-moment (LOSM) LLD equations on `mesh` and `quad`. -/
def HoldsDiscreteLOSMLLD (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) : Prop :=
  (∀ i, lldBoundaryMatrix *ᵥ losmFaceCurrent quad ψInPos ψInNeg φ J ψ i +
      lldInteriorMatrix *ᵥ J i + (cellWidth mesh i * (σt i -
        discreteAnisotropicCrossSection σs fs 0 i)) • (lldMassMatrix *ᵥ φ i) =
      cellWidth mesh i • (lldMassMatrix *ᵥ q i)) ∧
  (∀ i, (1 / 3 : ℝ) • (lldBoundaryMatrix *ᵥ losmFaceScalarFluxLO φ J i + lldInteriorMatrix *ᵥ φ i) +
      (cellWidth mesh i * (σt i - discreteAnisotropicCrossSection σs fs 1 i)) •
        (lldMassMatrix *ᵥ J i) = lldBoundaryMatrix *ᵥ losmFaceSecondMomentClosure
        quad ψInPos ψInNeg ψ i + lldInteriorMatrix *ᵥ discreteCellSecondMoment quad ψ i)

/-- Characterization of `HoldsDiscreteLOSMLLD`. -/
@[simp] theorem HoldsDiscreteLOSMLLD_iff (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) :
    HoldsDiscreteLOSMLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ ↔
      (∀ i, lldBoundaryMatrix *ᵥ losmFaceCurrent quad ψInPos ψInNeg φ J ψ i +
          lldInteriorMatrix *ᵥ J i + (cellWidth mesh i * (σt i -
            discreteAnisotropicCrossSection σs fs 0 i)) • (lldMassMatrix *ᵥ φ i) =
          cellWidth mesh i • (lldMassMatrix *ᵥ q i)) ∧
      (∀ i, (1 / 3 : ℝ) • (lldBoundaryMatrix *ᵥ losmFaceScalarFluxLO φ J i +
            lldInteriorMatrix *ᵥ φ i) + (cellWidth mesh i * (σt i -
            discreteAnisotropicCrossSection σs fs 1 i)) • (lldMassMatrix *ᵥ J i) =
          lldBoundaryMatrix *ᵥ losmFaceSecondMomentClosure quad ψInPos ψInNeg ψ i +
            lldInteriorMatrix *ᵥ discreteCellSecondMoment quad ψ i) := Iff.rfl

private theorem sum_quad_mul_mu_ite_sign (quad : AngularQuadrature) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (f g : Fin quad.nmu → ℝ) :
    2 * π * ∑ m : Fin quad.nmu,
        quad.weight m * quad.mu m * (if 0 < s * quad.mu m then f m else g m) =
      (2 * π * ∑ m, if 0 < s * quad.mu m then quad.weight m * quad.mu m * f m else 0) +
        (1 / 2 : ℝ) * (2 * π * ∑ m, quad.weight m * quad.mu m * g m) -
        (s / 4 : ℝ) * (2 * π * ∑ m, quad.weight m * g m) +
        (s / 2 : ℝ) * (2 * π * ∑ m, quad.weight m * (1 / 2 - |quad.mu m|) * g m) := by
  rw [show (fun m ↦ quad.weight m * quad.mu m * (if 0 < s * quad.mu m then f m else g m)) =
      fun m ↦ (if 0 < s * quad.mu m then quad.weight m * quad.mu m * f m else 0) +
        (1 / 2) * (quad.weight m * quad.mu m * g m) - (s / 4) * (quad.weight m * g m) +
        (s / 2) * (quad.weight m * (1 / 2 - |quad.mu m|) * g m) from funext fun m ↦ by
      rcases hs with rfl | rfl <;> rcases lt_trichotomy (quad.mu m) 0 with hneg | hzero | hpos
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), abs_of_neg hneg]; ring
      · exact absurd hzero (quad.mu_ne_zero m)
      · rw [ite_eq_left (by linarith), ite_eq_left (by linarith), abs_of_pos hpos]; ring
      · rw [ite_eq_left (by linarith), ite_eq_left (by linarith), abs_of_neg hneg]; ring
      · exact absurd hzero (quad.mu_ne_zero m)
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), abs_of_pos hpos]; ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private theorem discreteCellCurrent_upwindCellTrace_interior
    (quad : AngularQuadrature) {n : ℕ} (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (ψ : Fin quad.nmu → Fin (n + 1) → Fin 2 → ℝ) (i : Fin n) :
    discreteCellCurrent quad (upwindCellTrace quad ψInPos ψInNeg ψ) i.castSucc 1 =
      (1 / 2) * (discreteCellCurrent quad ψ i.castSucc 1 + discreteCellCurrent quad ψ i.succ 0) +
        (1 / 4 : ℝ) *
          (discreteCellScalarFlux quad ψ i.castSucc 1 - discreteCellScalarFlux quad ψ i.succ 0) -
        (1 / 2 : ℝ) *
          (discreteCellBoundaryB1 quad ψ i.castSucc - discreteCellBoundaryB0 quad ψ i.succ) := by
  rw [discreteCellCurrent_apply, discreteCellCurrent_apply, discreteCellCurrent_apply,
    discreteCellScalarFlux_apply, discreteCellScalarFlux_apply,
    discreteCellBoundaryB1_def, discreteCellBoundaryB0_def,
    show (fun m ↦ quad.weight m * quad.mu m *
        upwindCellTrace quad ψInPos ψInNeg ψ m i.castSucc 1) =
      fun m ↦ (1 / 2) * (quad.weight m * quad.mu m * ψ m i.castSucc 1 +
          quad.weight m * quad.mu m * ψ m i.succ 0) +
        (1 / 4) * (quad.weight m * ψ m i.castSucc 1 - quad.weight m * ψ m i.succ 0) -
        (1 / 2) * (quad.weight m * (1 / 2 - |quad.mu m|) * ψ m i.castSucc 1 -
          quad.weight m * (1 / 2 - |quad.mu m|) * ψ m i.succ 0) from funext fun m ↦ by
      have hlt : (i.castSucc : Fin (n + 1)).val + 1 < n + 1 := by simp [Fin.val_castSucc]
      simp only [upwindCellTrace_def, one_ne_zero, ↓reduceIte, dite_eq_left hlt]
      rw [show (⟨(i.castSucc : Fin (n + 1)).val + 1, hlt⟩ : Fin (n + 1)) = i.succ from
        Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])]
      rcases lt_trichotomy (quad.mu m) 0 with hneg | hzero | hpos
      · rw [ite_eq_left hneg, abs_of_neg hneg]; ring
      · exact absurd hzero (quad.mu_ne_zero m)
      · rw [ite_eq_right (not_lt.mpr hpos.le), abs_of_pos hpos]; ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private theorem discreteCellCurrent_upwindCellTrace_eq_losmFaceCurrent
    (quad : AngularQuadrature) {nx : ℕ} (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) :
    discreteCellCurrent quad (upwindCellTrace quad ψInPos ψInNeg ψ) i =
      losmFaceCurrent quad ψInPos ψInNeg
        (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) ψ i := by
  ext α; rw [losmFaceCurrent_def, losmFaceCurrentLO_def, losmFaceCurrentClosure_def]
  rcases fin2_eq_zero_or_one α with rfl | rfl
  · simp only [↓reduceIte]
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left hi0, ite_eq_left hi0, discreteCellCurrent_apply, discreteCellCurrent_apply,
        discreteCellScalarFlux_apply, discreteInflowCurrentPos_def, discreteCellBoundaryB0_def]
      simp_rw [upwindCellTrace_left_boundary quad ψInPos ψInNeg ψ _ i hi0]
      have hs := sum_quad_mul_mu_ite_sign quad 1 (Or.inl rfl) ψInPos (fun m ↦ ψ m i 0)
      simp only [one_mul] at hs; rw [hs]; ring
    · rw [ite_eq_right hi0, ite_eq_right hi0]
      obtain ⟨n, hn⟩ : ∃ n, nx = n + 1 := ⟨nx - 1, by omega⟩; subst hn
      let iPred : Fin n := ⟨i.val - 1, by omega⟩
      have hcast : iPred.castSucc = ⟨i.val - 1, by omega⟩ := rfl
      have hsucc : iPred.succ = i := by ext; simp [iPred]; omega
      rw [show discreteCellCurrent quad (upwindCellTrace quad ψInPos ψInNeg ψ) i 0 =
          discreteCellCurrent quad (upwindCellTrace quad ψInPos ψInNeg ψ) iPred.castSucc 1 from by
        simp only [discreteCellCurrent_apply, ← hsucc,
          upwindCellTrace_interior_eq quad ψInPos ψInNeg ψ _ iPred],
        discreteCellCurrent_upwindCellTrace_interior, hcast, hsucc]; ring
  · simp only [one_ne_zero, ↓reduceIte]
    by_cases hlt : i.val + 1 < nx
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      obtain ⟨n, hn⟩ : ∃ n, nx = n + 1 := ⟨nx - 1, by omega⟩; subst hn
      let iCur : Fin n := ⟨i.val, by omega⟩
      have h1 : iCur.castSucc = i := rfl
      have h2 : iCur.succ = ⟨i.val + 1, hlt⟩ := rfl
      rw [show discreteCellCurrent quad (upwindCellTrace quad ψInPos ψInNeg ψ) i 1 =
          discreteCellCurrent quad (upwindCellTrace quad ψInPos ψInNeg ψ) iCur.castSucc 1 from rfl,
        discreteCellCurrent_upwindCellTrace_interior, h1, h2]; ring
    · rw [dite_eq_right hlt, dite_eq_right hlt, discreteCellCurrent_apply,
        discreteCellCurrent_apply, discreteCellScalarFlux_apply, discreteInflowCurrentNeg_def,
        discreteCellBoundaryB1_def]
      simp_rw [upwindCellTrace_right_boundary quad ψInPos ψInNeg ψ _ i hlt]
      have hs := sum_quad_mul_mu_ite_sign quad (-1) (Or.inr rfl) ψInNeg (fun m ↦ ψ m i 1)
      simp only [neg_mul, one_mul, neg_pos] at hs; rw [hs]; ring

private theorem sum_quad_mul_discreteResidualFactor (quad : AngularQuadrature) {nx : ℕ}
    (fs : Fin nx → ℝ → ℝ) (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx)
    (α : Fin 2) (g : Fin quad.nmu → ℝ) (hg : ∀ m' : Fin quad.nmu, ∑ m : Fin quad.nmu,
      g m * azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) = 0) :
    ∑ m, g m * discreteResidualFactor quad fs ψ m i α = 0 := by
  simp_rw [discreteResidualFactor_apply, mul_div_assoc']; rw [← Finset.sum_div]
  rw [show (∑ x, g x * ∑ m', quad.weight m' *
        azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu x) * ψ m' i α) =
      ∑ m', (quad.weight m' * ψ m' i α) * ∑ x,
        g x * azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu x) from by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring,
    Finset.sum_eq_zero fun m' _ ↦ by rw [hg m', mul_zero], zero_div]

private theorem sum_quad_mul_discreteProlongedRHS (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (i : Fin mesh.nx) (α : Fin 2)
    (g : Fin quad.nmu → ℝ) (hg2 : ∑ m, g m * (3 * quad.mu m ^ 2 - 1) = 0)
    (hresG : ∀ m' : Fin quad.nmu, ∑ m : Fin quad.nmu,
      g m * azimuthalAvg (phaseResidual (fs i)) (quad.mu m') (quad.mu m) = 0) :
    2 * π * ∑ m, g m * discreteProlongedRHS quad mesh σs fs q φ J ψ m i α =
      (∑ m, g m) * ((1 / 2 : ℝ) * (cellWidth mesh i * discreteAnisotropicCrossSection σs fs 0 i *
          (lldMassMatrix *ᵥ φ i) α + cellWidth mesh i * (lldMassMatrix *ᵥ q i) α)) +
        (∑ m, g m * quad.mu m) * ((3 / 2 : ℝ) *
          (cellWidth mesh i * discreteAnisotropicCrossSection σs fs 1 i *
            (lldMassMatrix *ᵥ J i) α)) := by
  have hres_sum : ∑ m, g m *
      (lldMassMatrix *ᵥ hadamardVec (discreteResidualFactor quad fs ψ m i) (φ i)) α = 0 := by
    simp only [lldMassMatrix_mulVec_apply, hadamardVec_apply]
    rw [show (∑ m, g m * ((1 / 2 : ℝ) * (discreteResidualFactor quad fs ψ m i α * φ i α))) =
        ((1 / 2 : ℝ) * φ i α) * ∑ m, g m * discreteResidualFactor quad fs ψ m i α from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring,
      sum_quad_mul_discreteResidualFactor quad fs ψ i α g hresG, mul_zero]
  set c := (cellWidth mesh i / (4 * π)) * σs i
  set S0 := c * (phaseLegendreCoeff (fs i) 0 * (lldMassMatrix *ᵥ φ i) α)
  set S1 := c * (3 * phaseLegendreCoeff (fs i) 1 * (lldMassMatrix *ᵥ J i) α)
  set S2 := c * ((5 / 4) * phaseLegendreCoeff (fs i) 2 *
    (lldMassMatrix *ᵥ (3 • hadamardVec (discreteEddingtonFactor quad ψ i) (φ i) - φ i)) α)
  set Sq := ((1 / (4 * π)) * cellWidth mesh i) * (lldMassMatrix *ᵥ q i) α
  rw [show (fun m ↦ g m * discreteProlongedRHS quad mesh σs fs q φ J ψ m i α) =
      fun m ↦ g m * S0 + (g m * quad.mu m) * S1 + (g m * (3 * quad.mu m ^ 2 - 1)) * S2 +
        (c * 2) * (g m *
          (lldMassMatrix *ᵥ hadamardVec (discreteResidualFactor quad fs ψ m i) (φ i)) α) +
        g m * Sq from funext fun m ↦ by
      simp only [discreteProlongedRHS_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        c, S0, S1, S2, Sq]; ring]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hg2, hres_sum, zero_mul, mul_zero, add_zero]
  simp only [c, S0, S1, Sq, discreteAnisotropicCrossSection_def]; field_simp [Real.pi_ne_zero]; ring

private theorem moment0_discreteProlongedRHS {quad : AngularQuadrature} {mesh : SpatialMesh}
    {σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ} {q φ J : Fin mesh.nx → Fin 2 → ℝ}
    {ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ}
    (hres : QuadratureVanishesResidual quad fs) (i : Fin mesh.nx) :
    (2 * π : ℝ) • ∑ m, quad.weight m • discreteProlongedRHS quad mesh σs fs q φ J ψ m i =
      (cellWidth mesh i * discreteAnisotropicCrossSection σs fs 0 i) • (lldMassMatrix *ᵥ φ i) +
        cellWidth mesh i • (lldMassMatrix *ᵥ q i) := by
  ext α; simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul]
  rw [sum_quad_mul_discreteProlongedRHS quad mesh σs fs q φ J ψ i α quad.weight
    quad.sum_weight_mul_three_mu_sq_sub_one (fun m' ↦ (hres i m').1),
    quad.sum_weight_eq, quad.sum_weight_mul_mu_eq]; ring

private theorem moment1_discreteProlongedRHS {quad : AngularQuadrature} {mesh : SpatialMesh}
    {σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ} {q φ J : Fin mesh.nx → Fin 2 → ℝ}
    {ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ}
    (hres : QuadratureVanishesResidual quad fs) (i : Fin mesh.nx) :
    (2 * π : ℝ) • ∑ m,
        (quad.weight m * quad.mu m) • discreteProlongedRHS quad mesh σs fs q φ J ψ m i =
      (cellWidth mesh i * discreteAnisotropicCrossSection σs fs 1 i) •
          (lldMassMatrix *ᵥ J i) := by
  ext α; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [sum_quad_mul_discreteProlongedRHS quad mesh σs fs q φ J ψ i α
    (fun m ↦ quad.weight m * quad.mu m) quad.sum_weight_mul_mu_mul_three_mu_sq_sub_one
    (fun m' ↦ (hres i m').2), quad.sum_weight_mul_mu_eq,
    show ∑ m, (quad.weight m * quad.mu m) * quad.mu m = 2 / 3 from by
      simp only [mul_assoc, ← sq, quad.sum_weight_mul_mu_sq_eq]]; ring

private theorem sum_quad_mul_streaming0 (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt : Fin mesh.nx → ℝ) (ψb ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (i : Fin mesh.nx) :
    (2 * π : ℝ) • ∑ m, quad.weight m •
        (quad.mu m • (lldBoundaryMatrix *ᵥ ψb m i + lldInteriorMatrix *ᵥ ψ m i) +
          (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i)) =
      lldBoundaryMatrix *ᵥ discreteCellCurrent quad ψb i +
        lldInteriorMatrix *ᵥ discreteCellCurrent quad ψ i +
        (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ discreteCellScalarFlux quad ψ i) := by
  ext α; simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul,
    lldBoundaryMatrix_mulVec_apply, lldInteriorMatrix_mulVec_apply, lldMassMatrix_mulVec_apply,
    discreteCellCurrent_apply, discreteCellScalarFlux_apply]
  rcases fin2_eq_zero_or_one α with rfl | rfl
  · simp only [↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [one_ne_zero, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

private theorem sum_quad_mul_streaming1 (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt : Fin mesh.nx → ℝ) (ψb ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (i : Fin mesh.nx) :
    (2 * π : ℝ) • ∑ m, (quad.weight m * quad.mu m) •
        (quad.mu m • (lldBoundaryMatrix *ᵥ ψb m i + lldInteriorMatrix *ᵥ ψ m i) +
          (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i)) =
      lldBoundaryMatrix *ᵥ
          ((1 / 3 : ℝ) • discreteCellScalarFlux quad ψb i - discreteCellSecondMoment quad ψb i) +
        lldInteriorMatrix *ᵥ
          ((1 / 3 : ℝ) • discreteCellScalarFlux quad ψ i - discreteCellSecondMoment quad ψ i) +
        (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ discreteCellCurrent quad ψ i) := by
  ext α
  have h2pi (χ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (α' : Fin 2) :
      (1 / 3 : ℝ) * discreteCellScalarFlux quad χ i α' - discreteCellSecondMoment quad χ i α' =
        2 * π * ∑ m, quad.weight m * quad.mu m ^ 2 * χ m i α' :=
    (two_pi_sum_weight_mul_mu_sq_mul_psi quad χ i α').symm
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    lldBoundaryMatrix_mulVec_apply, lldInteriorMatrix_mulVec_apply, lldMassMatrix_mulVec_apply,
    discreteCellCurrent_apply]
  rcases fin2_eq_zero_or_one α with rfl | rfl
  · simp only [↓reduceIte, h2pi ψb 0, h2pi ψ 0, h2pi ψ 1, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [one_ne_zero, ↓reduceIte, h2pi ψb 1, h2pi ψ 0, h2pi ψ 1, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- General discrete angular moment equations obtained by applying $2\pi \sum_m w_m (\cdot)$ and
$2\pi \sum_m w_m \mu_m (\cdot)$ to `HoldsDiscreteHighOrderLLD` for arbitrary $(\boldsymbol{\phi},
\boldsymbol{J})$. -/
theorem discreteHighOrderLLD_moment_equations {quad : AngularQuadrature} {mesh : SpatialMesh}
    {σt σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ} {q : Fin mesh.nx → Fin 2 → ℝ}
    {ψInPos ψInNeg : Fin quad.nmu → ℝ} {φ J : Fin mesh.nx → Fin 2 → ℝ}
    {ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ}
    (hho : HoldsDiscreteHighOrderLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ)
    (hres : QuadratureVanishesResidual quad fs) :
    (∀ i, lldBoundaryMatrix *ᵥ losmFaceCurrent quad ψInPos ψInNeg
          (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) ψ i +
        lldInteriorMatrix *ᵥ discreteCellCurrent quad ψ i +
        (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ discreteCellScalarFlux quad ψ i) =
      (cellWidth mesh i * discreteAnisotropicCrossSection σs fs 0 i) • (lldMassMatrix *ᵥ φ i) +
        cellWidth mesh i • (lldMassMatrix *ᵥ q i)) ∧
    (∀ i, (1 / 3 : ℝ) • (lldBoundaryMatrix *ᵥ
          losmFaceScalarFluxLO (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) i +
        lldInteriorMatrix *ᵥ discreteCellScalarFlux quad ψ i) +
        (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ discreteCellCurrent quad ψ i) =
      (cellWidth mesh i * discreteAnisotropicCrossSection σs fs 1 i) • (lldMassMatrix *ᵥ J i) +
        (lldBoundaryMatrix *ᵥ losmFaceSecondMomentClosure quad ψInPos ψInNeg ψ i +
          lldInteriorMatrix *ᵥ discreteCellSecondMoment quad ψ i)) := by
  let ψb := upwindCellTrace quad ψInPos ψInNeg ψ
  have hm (i : Fin mesh.nx) (g : Fin quad.nmu → ℝ) : (2 * π : ℝ) • ∑ m, g m • (quad.mu m •
      (lldBoundaryMatrix *ᵥ ψb m i + lldInteriorMatrix *ᵥ ψ m i) +
      (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i)) =
      (2 * π : ℝ) • ∑ m, g m • discreteProlongedRHS quad mesh σs fs q φ J ψ m i :=
    congrArg ((2 * π : ℝ) • ·) (Finset.sum_congr rfl fun m _ ↦ by rw [hho i m])
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hm0 := hm i quad.weight
    rw [moment0_discreteProlongedRHS hres i, sum_quad_mul_streaming0,
      discreteCellCurrent_upwindCellTrace_eq_losmFaceCurrent] at hm0; exact hm0
  · have hm1 := hm i (fun m ↦ quad.weight m * quad.mu m)
    rw [moment1_discreteProlongedRHS hres i, sum_quad_mul_streaming1] at hm1
    ext α; have hm1α := congrFun hm1 α
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      lldBoundaryMatrix_mulVec_apply, lldInteriorMatrix_mulVec_apply,
      lldMassMatrix_mulVec_apply] at hm1α ⊢
    have hsub (β : Fin 2) : (1 / 3 : ℝ) * discreteCellScalarFlux quad ψb i β -
          discreteCellSecondMoment quad ψb i β =
        (1 / 3 : ℝ) * losmFaceScalarFluxLO (discreteCellScalarFlux quad ψ)
            (discreteCellCurrent quad ψ) i β -
          losmFaceSecondMomentClosure quad ψInPos ψInNeg ψ i β := by
      rw [losmFaceSecondMomentClosure_def]; ring
    rcases fin2_eq_zero_or_one α with rfl | rfl <;>
      · simp only [↓reduceIte, one_ne_zero] at hm1α ⊢
        try rw [hsub 0] at hm1α
        try rw [hsub 1] at hm1α
        linear_combination hm1α

/-- Algebraic consistency theorem: taking $2\pi \sum_m w_m (\cdot)$ and $2\pi \sum_m w_m \mu_m
(\cdot)$ of `HoldsDiscreteHighOrderLLD` yields `HoldsDiscreteLOSMLLD` when
`QuadratureVanishesResidual` holds and `φ = discreteCellScalarFlux quad ψ`,
`J = discreteCellCurrent quad ψ`. -/
theorem discreteHighOrderLLD_moments_eq_discreteLOSMLLD {quad : AngularQuadrature}
    {mesh : SpatialMesh} {σt σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ}
    {q : Fin mesh.nx → Fin 2 → ℝ} {ψInPos ψInNeg : Fin quad.nmu → ℝ}
    {φ J : Fin mesh.nx → Fin 2 → ℝ} {ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ}
    (hho : HoldsDiscreteHighOrderLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ)
    (hres : QuadratureVanishesResidual quad fs)
    (hφ : φ = discreteCellScalarFlux quad ψ) (hJ : J = discreteCellCurrent quad ψ) :
    HoldsDiscreteLOSMLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ := by
  subst hφ hJ; rcases discreteHighOrderLLD_moment_equations hho hres with ⟨heq0, heq1⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> ext α
  · have h0 := congrFun (heq0 i) α
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linear_combination h0
  · have h1 := congrFun (heq1 i) α
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢; linear_combination h1

/-- Single-valuedness of `losmFaceScalarFluxLO` across every interior cell interface $x_{i+1}$. -/
theorem losmFaceScalarFluxLO_interior_eq {n : ℕ} (φ J : Fin (n + 1) → Fin 2 → ℝ) (i : Fin n) :
    losmFaceScalarFluxLO φ J i.succ 0 = losmFaceScalarFluxLO φ J i.castSucc 1 := by
  have hne0 : (i.succ : Fin (n + 1)).val ≠ 0 := Nat.add_one_ne_zero i.val
  have hlt : (i.castSucc : Fin (n + 1)).val + 1 < n + 1 := by simp [Fin.val_castSucc]
  rw [losmFaceScalarFluxLO_def, losmFaceScalarFluxLO_def]
  simp only [↓reduceIte, one_ne_zero, hne0, dite_eq_left hlt]
  rw [show (⟨(i.succ : Fin (n + 1)).val - 1, by omega⟩ : Fin (n + 1)) = i.castSucc from
      Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc]),
    show (⟨(i.castSucc : Fin (n + 1)).val + 1, hlt⟩ : Fin (n + 1)) = i.succ from
      Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc])]

/-- Single-valuedness of `losmFaceSecondMomentClosure` across every interior cell interface
$x_{i+1}$. -/
theorem losmFaceSecondMomentClosure_interior_eq (quad : AngularQuadrature) {n : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (ψ : Fin quad.nmu → Fin (n + 1) → Fin 2 → ℝ) (i : Fin n) :
    losmFaceSecondMomentClosure quad ψInPos ψInNeg ψ i.succ 0 =
      losmFaceSecondMomentClosure quad ψInPos ψInNeg ψ i.castSucc 1 := by
  simp only [losmFaceSecondMomentClosure_def, discreteCellSecondMoment_apply,
    discreteCellScalarFlux_apply, upwindCellTrace_interior_eq, losmFaceScalarFluxLO_interior_eq]

/-- Global discrete particle conservation: summing row $L$ + row $R$ of the $0$-th discrete LOSM
equation over all cells $i \in \mathrm{Fin}\,n_x$ telescopes all interior interfaces and yields
exact global balance between boundary net outflow, total absorption, and total source. -/
theorem discreteLOSM_global_conservation {quad : AngularQuadrature} {mesh : SpatialMesh}
    {σt σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ} {q : Fin mesh.nx → Fin 2 → ℝ}
    {ψInPos ψInNeg : Fin quad.nmu → ℝ} {φ J : Fin mesh.nx → Fin 2 → ℝ}
    {ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ}
    (hlosm : HoldsDiscreteLOSMLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ) :
    losmFaceCurrent quad ψInPos ψInNeg φ J ψ
        ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ 1 -
      losmFaceCurrent quad ψInPos ψInNeg φ J ψ ⟨0, mesh.nx_pos⟩ 0 +
      ∑ i : Fin mesh.nx,
        cellWidth mesh i * (σt i - discreteAnisotropicCrossSection σs fs 0 i) *
          ((φ i 0 + φ i 1) / 2) =
      ∑ i : Fin mesh.nx, cellWidth mesh i * ((q i 0 + q i 1) / 2) := by
  have hcell : ∀ i : Fin mesh.nx, (losmFaceCurrent quad ψInPos ψInNeg φ J ψ i 1 -
      losmFaceCurrent quad ψInPos ψInNeg φ J ψ i 0) + cellWidth mesh i *
        (σt i - discreteAnisotropicCrossSection σs fs 0 i) * ((φ i 0 + φ i 1) / 2) =
      cellWidth mesh i * ((q i 0 + q i 1) / 2) := fun i ↦ by
    have h0 := congrFun (hlosm.1 i) 0; have h1 := congrFun (hlosm.1 i) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lldBoundaryMatrix_mulVec_zero,
      lldBoundaryMatrix_mulVec_one, lldInteriorMatrix_mulVec_zero, lldInteriorMatrix_mulVec_one,
      lldMassMatrix_mulVec_zero, lldMassMatrix_mulVec_one] at h0 h1
    linear_combination h0 + h1
  have htot : ∑ i : Fin mesh.nx, ((losmFaceCurrent quad ψInPos ψInNeg φ J ψ i 1 -
      losmFaceCurrent quad ψInPos ψInNeg φ J ψ i 0) + cellWidth mesh i *
        (σt i - discreteAnisotropicCrossSection σs fs 0 i) * ((φ i 0 + φ i 1) / 2)) =
      ∑ i : Fin mesh.nx, cellWidth mesh i * ((q i 0 + q i 1) / 2) :=
    Finset.sum_congr rfl fun i _ ↦ hcell i
  have htel : ∑ i : Fin mesh.nx, (losmFaceCurrent quad ψInPos ψInNeg φ J ψ i 1 -
      losmFaceCurrent quad ψInPos ψInNeg φ J ψ i 0) =
    losmFaceCurrent quad ψInPos ψInNeg φ J ψ ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ 1 -
      losmFaceCurrent quad ψInPos ψInNeg φ J ψ ⟨0, mesh.nx_pos⟩ 0 := by
    rcases mesh with ⟨nx, hnx, edges, edges0, hmono⟩
    cases nx with
    | zero => exact absurd hnx (by omega)
    | succ m =>
      exact sum_fin_succ_sub _ _ (fun i ↦ losmFaceCurrent_interior_eq quad ψInPos ψInNeg φ J ψ i)
  rw [Finset.sum_add_distrib, htel] at htot; exact htot

/-- Canonical 2-point Gauss-Legendre $S_2$ angular quadrature on $[-1, 1]$ with nodes
$\mu = \pm 1/\sqrt{3}$ and weights $w = (1, 1)$. -/
def s2Quadrature : AngularQuadrature where
  nmu := 2
  mu := ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3]
  weight := ![1, 1]
  mu_mem_Icc m := by
    have hle : (Real.sqrt 3)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    have hlt : (0 : ℝ) < (Real.sqrt 3)⁻¹ := by positivity
    fin_cases m <;> simp [Set.mem_Icc] <;> constructor <;> linarith
  mu_ne_zero m := by fin_cases m <;> simp
  weight_pos m := by fin_cases m <;> norm_num
  sum_weight_eq := by norm_num
  sum_weight_mul_mu_eq := by simp
  sum_weight_mul_mu_sq_eq := by simp [Real.sq_sqrt]; norm_num
  sum_weight_mul_mu_cube_eq := by simp; ring

/-- Non-uniform 2-cell spatial mesh on $[0, 1]$ with interface at $x_1 = 1/3$. -/
def twoCellMesh : SpatialMesh where
  nx := 2
  nx_pos := Nat.zero_lt_succ 1
  edges := ![0, 1 / 3, 1]
  edges_zero := rfl
  strictMono_edges := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num

/-- Non-vacuity benchmark witness: on the non-uniform 2-cell mesh `twoCellMesh` ($\Delta x_0 =
1/3$, $\Delta x_1 = 2/3$) with $S_2$ Gauss-Legendre quadrature `s2Quadrature` and isotropic phase
function $f_s = \frac{1}{4\pi}$, the exact linear angular flux $\psi_{m,i,\alpha} = 2 +
x_{i,\alpha} - \mu_m$ satisfies `HoldsDiscreteBTELLD`, `QuadratureVanishesResidual`, and
non-vanishing cell-edge scalar fluxes. -/
theorem benchmark_holdsDiscreteBTELLD :
    let fsBench : Fin twoCellMesh.nx → ℝ → ℝ := fun _ _ ↦ 1 / (4 * π)
    let σtBench : Fin twoCellMesh.nx → ℝ := fun _ ↦ 1
    let σsBench : Fin twoCellMesh.nx → ℝ := fun _ ↦ 1 / 2
    let xNode (i : Fin twoCellMesh.nx) (α : Fin 2) : ℝ :=
      twoCellMesh.edges ⟨i.val + α.val,
        Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp α.isLt)⟩
    let qBench (i : Fin twoCellMesh.nx) (α : Fin 2) : ℝ := 2 * π * (2 + xNode i α)
    let ψInPos : Fin s2Quadrature.nmu → ℝ := fun m ↦ 2 - s2Quadrature.mu m
    let ψInNeg : Fin s2Quadrature.nmu → ℝ := fun m ↦ 2 + 1 - s2Quadrature.mu m
    let ψBench (m : Fin s2Quadrature.nmu) (i : Fin twoCellMesh.nx) (α : Fin 2) : ℝ :=
      2 + xNode i α - s2Quadrature.mu m
    HoldsDiscreteBTELLD s2Quadrature twoCellMesh σtBench σsBench fsBench
        qBench ψInPos ψInNeg ψBench ∧
      QuadratureVanishesResidual s2Quadrature fsBench ∧
      ∀ i α, discreteCellScalarFlux s2Quadrature ψBench i α ≠ 0 := by
  intro fsBench σtBench σsBench xNode qBench ψInPos ψInNeg ψBench
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have haz : ∀ μ' μ : ℝ, azimuthalAvg (fun _ : ℝ ↦ 1 / (4 * π)) μ' μ = 1 / 2 := fun μ' μ ↦ by
    rw [azimuthalAvg_eq_single_integral, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hpi]; ring
  have hfc0 : phaseLegendreCoeff (fun _ : ℝ ↦ 1 / (4 * π)) 0 = 1 := by
    rw [phaseLegendreCoeff_def]; simp [Polynomial.legendre_zero]; field_simp [hpi]; ring
  have hfc1 : phaseLegendreCoeff (fun _ : ℝ ↦ 1 / (4 * π)) 1 = 0 := by
    rw [phaseLegendreCoeff_def, intervalIntegral.integral_const_mul]
    simp only [Polynomial.legendre_one, Polynomial.eval_X]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]; norm_num
  have hfc2 : phaseLegendreCoeff (fun _ : ℝ ↦ 1 / (4 * π)) 2 = 0 := by
    rw [phaseLegendreCoeff_def, intervalIntegral.integral_const_mul,
      show (fun x ↦ Polynomial.eval x (Polynomial.legendre 2)) =
          fun x : ℝ ↦ (3 / 2) * x ^ 2 - 1 / 2 from
        funext fun x ↦ by simp [Polynomial.legendre_two],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (((hasDerivAt_pow 3 x).sub
        (hasDerivAt_id x)).div_const 2).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]; norm_num
  have h1 : (1 : ℕ) < s2Quadrature.nmu := by simp [s2Quadrature]
  have hsum_s2 (g : Fin s2Quadrature.nmu → ℝ) :
      ∑ m : Fin s2Quadrature.nmu, g m = g ⟨0, s2Quadrature.nmu_pos⟩ + g ⟨1, h1⟩ := by
    have heq : (∑ m : Fin s2Quadrature.nmu, g m) =
        ∑ m : Fin 2, g ⟨m.val, by dsimp [s2Quadrature]; omega⟩ :=
      (Fintype.sum_equiv (Fin.castOrderIso (rfl : s2Quadrature.nmu = 2)).toEquiv
        _ _ (fun _ ↦ rfl)).symm
    rw [heq, Fin.sum_univ_two]; rfl
  have hup : ∀ m i α, upwindCellTrace s2Quadrature ψInPos ψInNeg ψBench m i α = ψBench m i α := by
    intro m i α; rw [upwindCellTrace_def]
    dsimp only [s2Quadrature, twoCellMesh, ψInPos, ψInNeg, ψBench, xNode] at m i ⊢
    fin_cases m <;> fin_cases i <;> fin_cases α <;> simp
  refine ⟨fun i m ↦ ?_, fun i m' ↦ ?_, fun i α ↦ ?_⟩
  · have hup' : upwindCellTrace s2Quadrature ψInPos ψInNeg ψBench m i = ψBench m i :=
      funext (hup m i)
    rw [hup']; ext α; rw [discreteBTERHS_def]
    simp only [lldMassMatrix_mulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum_s2]
    dsimp only [twoCellMesh, s2Quadrature, fsBench, σtBench, σsBench, xNode, qBench,
      ψBench] at i m ⊢
    rw [haz, haz]
    fin_cases i <;> fin_cases m <;> fin_cases α <;>
      · simp [cellWidth_def]; field_simp [hpi]; ring
  · have hres0 : phaseResidual (fsBench i) = fun _ ↦ 0 := funext fun μ₀ ↦ by
      rw [phaseResidual_def, hfc0, hfc1, hfc2]; simp [fsBench]
    simp [hres0, azimuthalAvg_eq_single_integral]
  · rw [discreteCellScalarFlux_apply, hsum_s2]
    dsimp only [twoCellMesh, s2Quadrature, xNode, ψBench] at i ⊢
    fin_cases i <;> fin_cases α <;> simp <;> norm_num

end DiscreteLLDEquations

end Papers.arxiv_2607_03967

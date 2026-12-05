module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Gryazin, Ron Gonzales, Xiaoye Sherry
   Li, "High-Resolution Solvers for 3D Helmholtz Scattering Problems Using PFFT and
   Eigenvector-Based Preconditioning", arXiv:2602.07711, https://arxiv.org/abs/2602.07711.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# 3D Helmholtz Compact Finite-Difference Discretization and Sommerfeld Boundary Elimination

This module formalizes Section 2 of `arXiv:2602.07711`:
- Cartesian 3D computational grids and first- and second-order central finite-difference operators
  $\delta_x, \delta_x^2, \delta_y, \delta_y^2, \delta_z, \delta_z^2$.
- Fourth-order compact finite-difference scheme $L_h^{(IV)} U = f^{(IV)}$ on arbitrary rectangular
  grids and its exact fourth-derivative elimination identity from the Helmholtz PDE.
- Sixth-order compact finite-difference scheme $L_h^{(VI)} U = f^{(VI)}$ on uniform grids, its
  constant-coefficient reduction, and an exact polynomial counterexample quantifying the
  $O(h^4)$ mixed-derivative coefficient discrepancy in the paper's modified right-hand side.
- Central-difference Sommerfeld absorbing boundary elimination $U_0 = \gamma_x U_1$,
  $U_{N_x+1} = \gamma_x U_{N_x}$ with unit-modulus reflection factor
  $\gamma_x = (2 + i k_0 h_x) / (2 - i k_0 h_x)$.

## Main declarations

- `Grid3D`, `Grid3D.hx`, `Grid3D.hy`, `Grid3D.hz`, `Grid3D.IsUniform`
- `deltaX`, `deltaX2`, `deltaY`, `deltaY2`, `deltaZ`, `deltaZ2`, `discreteLaplacian`
- `compactFourthOp`, `compactFourthRhs`, `fourthOrder_pde_elimination_identity`
- `deltaHVarCoeff`, `compactSixthOp`, `compactSixthRhs`, `compactSixthRhsCorrected`,
  `compactSixth_constCoeff_reduction`, `compactSixth_rhs_discrepancy_counterexample`
- `sommerfeldReflectionCoeff`, `sommerfeld_ghost_elimination_left`,
  `sommerfeld_ghost_elimination_right`, `norm_sommerfeldReflectionCoeff_of_real`

## Source correspondence

- `LinAlgebra_2025_Revised_UNmarked.tex`:
  - Section 2.1 (Eqs. (1), (3), (4)): `Grid3D`, `deltaX`,
    `deltaX2`, `deltaY`, `deltaY2`, `deltaZ`, `deltaZ2`.
  - Section 2.2 (Eqs. (5), (6), (7)): `compactFourthOp`, `compactFourthRhs`,
    `fourthOrder_pde_elimination_identity`.
  - Section 2.3 (Eq. (8)): `deltaHVarCoeff`, `compactSixthOp`, `compactSixthRhs`,
    `compactSixthRhsCorrected`, `compactSixth_constCoeff_reduction`,
    `compactSixth_rhs_discrepancy_counterexample`.
  - Section 2.4 (Eq. (9)): `sommerfeldReflectionCoeff`,
    `sommerfeld_ghost_elimination_left`, `sommerfeld_ghost_elimination_right`,
    `norm_sommerfeldReflectionCoeff_of_real`.

## Formalization notes

- In Eq. (8), line 256 of `LinAlgebra_2025_Revised_UNmarked.tex`, the modified
  right-hand side $f^{(VI)}_{i,j,l}$ carries the coefficient $h^4 / 90$ on
  $(\partial_x^2 \partial_y^2 f + \partial_x^2 \partial_z^2 f + \partial_y^2 \partial_z^2 f)$.
  Expanding $\delta_x^2 + \delta_y^2 + \delta_z^2$ and $\frac{h^2}{6}(\delta_x^2 \delta_y^2 +
  \delta_x^2 \delta_z^2 + \delta_y^2 \delta_z^2)$ to $O(h^6)$ yields the coefficient $h^4 / 180$
  (`compactSixthRhsCorrected`); see `compactSixth_rhs_discrepancy_counterexample` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07711

/-- A 3D rectangular computational domain $[L_x^l, L_x^r] \times [L_y^l, L_y^r] \times
$[L_z^l, L_z^r]$ equipped with a tensor-product grid of $N_x \times N_y \times N_z$ points. -/
structure Grid3D where
  /-- Left endpoint in the $x$-direction. -/
  lxL : ℝ
  /-- Right endpoint in the $x$-direction. -/
  lxR : ℝ
  /-- Left endpoint in the $y$-direction. -/
  lyL : ℝ
  /-- Right endpoint in the $y$-direction. -/
  lyR : ℝ
  /-- Left endpoint in the $z$-direction. -/
  lzL : ℝ
  /-- Right endpoint in the $z$-direction. -/
  lzR : ℝ
  /-- Number of grid nodes in the $x$-direction. -/
  nx : ℕ
  /-- Number of grid nodes in the $y$-direction. -/
  ny : ℕ
  /-- Number of grid nodes in the $z$-direction. -/
  nz : ℕ
  /-- At least two $x$-nodes are required to define a nonzero step $h_x$. -/
  hnx : 2 ≤ nx
  /-- At least two $y$-nodes are required to define a nonzero step $h_y$. -/
  hny : 2 ≤ ny
  /-- At least two $z$-nodes are required to define a nonzero step $h_z$. -/
  hnz : 2 ≤ nz
  /-- Non-degenerate $x$-interval. -/
  hlx : lxL < lxR
  /-- Non-degenerate $y$-interval. -/
  hly : lyL < lyR
  /-- Non-degenerate $z$-interval. -/
  hlz : lzL < lzR

namespace Grid3D

/-- Grid spacing $h_x = (L_x^r - L_x^l) / (N_x - 1)$ in the $x$-direction. -/
def hx (g : Grid3D) : ℝ := (g.lxR - g.lxL) / ((g.nx : ℝ) - 1)

/-- Grid spacing $h_y = (L_y^r - L_y^l) / (N_y - 1)$ in the $y$-direction. -/
def hy (g : Grid3D) : ℝ := (g.lyR - g.lyL) / ((g.ny : ℝ) - 1)

/-- Grid spacing $h_z = (L_z^r - L_z^l) / (N_z - 1)$ in the $z$-direction. -/
def hz (g : Grid3D) : ℝ := (g.lzR - g.lzL) / ((g.nz : ℝ) - 1)

theorem hx_def (g : Grid3D) : g.hx = (g.lxR - g.lxL) / ((g.nx : ℝ) - 1) := by rfl

theorem hy_def (g : Grid3D) : g.hy = (g.lyR - g.lyL) / ((g.ny : ℝ) - 1) := by rfl

theorem hz_def (g : Grid3D) : g.hz = (g.lzR - g.lzL) / ((g.nz : ℝ) - 1) := by rfl

/-- Positivity of the $x$-direction grid spacing $h_x$. -/
theorem hx_pos (g : Grid3D) : 0 < g.hx := by
  have h1 : (1 : ℝ) < g.nx := by exact_mod_cast Nat.succ_le_iff.mp g.hnx
  exact div_pos (sub_pos.mpr g.hlx) (sub_pos.mpr h1)

/-- Positivity of the $y$-direction grid spacing $h_y$. -/
theorem hy_pos (g : Grid3D) : 0 < g.hy := by
  have h1 : (1 : ℝ) < g.ny := by exact_mod_cast Nat.succ_le_iff.mp g.hny
  exact div_pos (sub_pos.mpr g.hly) (sub_pos.mpr h1)

/-- Positivity of the $z$-direction grid spacing $h_z$. -/
theorem hz_pos (g : Grid3D) : 0 < g.hz := by
  have h1 : (1 : ℝ) < g.nz := by exact_mod_cast Nat.succ_le_iff.mp g.hnz
  exact div_pos (sub_pos.mpr g.hlz) (sub_pos.mpr h1)

/-- The $i$-th $x$-coordinate $x_i = L_x^l + i h_x$ (0-indexed). -/
def coordX (g : Grid3D) (i : ℤ) : ℝ := g.lxL + (i : ℝ) * g.hx

/-- The $j$-th $y$-coordinate $y_j = L_y^l + j h_y$ (0-indexed). -/
def coordY (g : Grid3D) (j : ℤ) : ℝ := g.lyL + (j : ℝ) * g.hy

/-- The $l$-th $z$-coordinate $z_l = L_z^l + l h_z$ (0-indexed). -/
def coordZ (g : Grid3D) (l : ℤ) : ℝ := g.lzL + (l : ℝ) * g.hz

theorem coordX_def (g : Grid3D) (i : ℤ) : g.coordX i = g.lxL + (i : ℝ) * g.hx := by rfl

theorem coordY_def (g : Grid3D) (j : ℤ) : g.coordY j = g.lyL + (j : ℝ) * g.hy := by rfl

theorem coordZ_def (g : Grid3D) (l : ℤ) : g.coordZ l = g.lzL + (l : ℝ) * g.hz := by rfl

/-- Uniform grid spacing predicate $h_x = h_y = h_z$ required by the sixth-order scheme. -/
def IsUniform (g : Grid3D) : Prop := g.hx = g.hy ∧ g.hy = g.hz

end Grid3D

/-- First-order central difference operator $\delta_x u_{i,j,l} = (u_{i+1,j,l} - u_{i-1,j,l}) /
(2 h_x)$. -/
def deltaX (hx : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  (u (i + 1, j, l) - u (i - 1, j, l)) / (2 * (hx : ℂ))

/-- Second-order central difference operator
$\delta_x^2 u_{i,j,l} = (u_{i+1,j,l} - 2 u_{i,j,l} + u_{i-1,j,l}) / h_x^2$. -/
def deltaX2 (hx : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  (u (i + 1, j, l) - 2 * u (i, j, l) + u (i - 1, j, l)) / ((hx : ℂ) ^ 2)

/-- First-order central difference operator $\delta_y u_{i,j,l} = (u_{i,j+1,l} - u_{i,j-1,l}) /
(2 h_y)$. -/
def deltaY (hy : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  (u (i, j + 1, l) - u (i, j - 1, l)) / (2 * (hy : ℂ))

/-- Second-order central difference operator
$\delta_y^2 u_{i,j,l} = (u_{i,j+1,l} - 2 u_{i,j,l} + u_{i,j-1,l}) / h_y^2$. -/
def deltaY2 (hy : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  (u (i, j + 1, l) - 2 * u (i, j, l) + u (i, j - 1, l)) / ((hy : ℂ) ^ 2)

/-- First-order central difference operator $\delta_z u_{i,j,l} = (u_{i,j,l+1} - u_{i,j,l-1}) /
(2 h_z)$. -/
def deltaZ (hz : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  (u (i, j, l + 1) - u (i, j, l - 1)) / (2 * (hz : ℂ))

/-- Second-order central difference operator
$\delta_z^2 u_{i,j,l} = (u_{i,j,l+1} - 2 u_{i,j,l} + u_{i,j,l-1}) / h_z^2$. -/
def deltaZ2 (hz : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  (u (i, j, l + 1) - 2 * u (i, j, l) + u (i, j, l - 1)) / ((hz : ℂ) ^ 2)

/-- Second-order discrete Laplacian $(\delta_x^2 + \delta_y^2 + \delta_z^2) u_{i,j,l}$. -/
def discreteLaplacian (hx hy hz : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  deltaX2 hx u i j l + deltaY2 hy u i j l + deltaZ2 hz u i j l

/-- Commutativity of $\delta_x^2$ and $\delta_y^2$ on arbitrary grid functions. -/
theorem deltaX2_deltaY2_comm (hx hy : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) :
    deltaX2 hx (fun p ↦ deltaY2 hy u p.1 p.2.1 p.2.2) i j l =
      deltaY2 hy (fun p ↦ deltaX2 hx u p.1 p.2.1 p.2.2) i j l := by
  dsimp [deltaX2, deltaY2]
  ring

/-- Commutativity of $\delta_x^2$ and $\delta_z^2$ on arbitrary grid functions. -/
theorem deltaX2_deltaZ2_comm (hx hz : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) :
    deltaX2 hx (fun p ↦ deltaZ2 hz u p.1 p.2.1 p.2.2) i j l =
      deltaZ2 hz (fun p ↦ deltaX2 hx u p.1 p.2.1 p.2.2) i j l := by
  dsimp [deltaX2, deltaZ2]
  ring

/-- Commutativity of $\delta_y^2$ and $\delta_z^2$ on arbitrary grid functions. -/
theorem deltaY2_deltaZ2_comm (hy hz : ℝ) (u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) :
    deltaY2 hy (fun p ↦ deltaZ2 hz u p.1 p.2.1 p.2.2) i j l =
      deltaZ2 hz (fun p ↦ deltaY2 hy u p.1 p.2.1 p.2.2) i j l := by
  dsimp [deltaY2, deltaZ2]
  ring

/-- Left-hand side operator of the fourth-order compact finite-difference scheme for
$\nabla^2 u + k^2 u = f$ on a rectangular grid with spacings $(h_x, h_y, h_z)$. -/
def compactFourthOp (hx hy hz : ℝ) (kSq u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  discreteLaplacian hx hy hz u i j l +
    (((hx : ℂ) ^ 2 + (hy : ℂ) ^ 2) / 12) *
      deltaX2 hx (fun p ↦ deltaY2 hy u p.1 p.2.1 p.2.2) i j l +
    (((hx : ℂ) ^ 2 + (hz : ℂ) ^ 2) / 12) *
      deltaX2 hx (fun p ↦ deltaZ2 hz u p.1 p.2.1 p.2.2) i j l +
    (((hy : ℂ) ^ 2 + (hz : ℂ) ^ 2) / 12) *
      deltaY2 hy (fun p ↦ deltaZ2 hz u p.1 p.2.1 p.2.2) i j l +
    (kSq (i, j, l) * u (i, j, l) +
      ((hx : ℂ) ^ 2 / 12) * deltaX2 hx (fun p ↦ kSq p * u p) i j l +
      ((hy : ℂ) ^ 2 / 12) * deltaY2 hy (fun p ↦ kSq p * u p) i j l +
      ((hz : ℂ) ^ 2 / 12) * deltaZ2 hz (fun p ↦ kSq p * u p) i j l)

/-- Modified right-hand side $f^{(IV)}_{i,j,l}$ of the fourth-order compact scheme. -/
def compactFourthRhs (hx hy hz : ℝ) (f : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  f (i, j, l) +
    ((hx : ℂ) ^ 2 / 12) * deltaX2 hx f i j l +
    ((hy : ℂ) ^ 2 / 12) * deltaY2 hy f i j l +
    ((hz : ℂ) ^ 2 / 12) * deltaZ2 hz f i j l

/-- **Exact fourth-order compact scheme derivation identity**: given second-derivative truncation
remainders $e_\alpha = \delta_\alpha^2 u - u_{\alpha\alpha} - \frac{h_\alpha^2}{12}
u_{\alpha\alpha\alpha\alpha}$ and second-order fourth-derivative remainders
$\eta_\alpha = \delta_\alpha^2 f - \sum_{\beta \ne \alpha} \delta_\alpha^2 \delta_\beta^2 u -
\delta_\alpha^2(k^2 u) - u_{\alpha\alpha\alpha\alpha}$ at a point satisfying
$u_{xx} + u_{yy} + u_{zz} + k^2 u = f$, the compact residual $L_h^{(IV)} u - f^{(IV)}$ equals
$\sum_\alpha (e_\alpha - \frac{h_\alpha^2}{12} \eta_\alpha)$ (hence $O(h^4)$). -/
theorem fourthOrder_pde_elimination_identity (hx hy hz : ℝ)
    (kSq u f : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ)
    (uxx uyy uzz uxxxx uyyyy uzzzz ex ey ez etax etay etaz : ℂ)
    (hpde : uxx + uyy + uzz + kSq (i, j, l) * u (i, j, l) = f (i, j, l))
    (hex : deltaX2 hx u i j l = uxx + ((hx : ℂ) ^ 2 / 12) * uxxxx + ex)
    (hey : deltaY2 hy u i j l = uyy + ((hy : ℂ) ^ 2 / 12) * uyyyy + ey)
    (hez : deltaZ2 hz u i j l = uzz + ((hz : ℂ) ^ 2 / 12) * uzzzz + ez)
    (hetax : deltaX2 hx f i j l -
      deltaX2 hx (fun p ↦ deltaY2 hy u p.1 p.2.1 p.2.2) i j l -
      deltaX2 hx (fun p ↦ deltaZ2 hz u p.1 p.2.1 p.2.2) i j l -
      deltaX2 hx (fun p ↦ kSq p * u p) i j l = uxxxx + etax)
    (hetay : deltaY2 hy f i j l -
      deltaY2 hy (fun p ↦ deltaX2 hx u p.1 p.2.1 p.2.2) i j l -
      deltaY2 hy (fun p ↦ deltaZ2 hz u p.1 p.2.1 p.2.2) i j l -
      deltaY2 hy (fun p ↦ kSq p * u p) i j l = uyyyy + etay)
    (hetaz : deltaZ2 hz f i j l -
      deltaZ2 hz (fun p ↦ deltaX2 hx u p.1 p.2.1 p.2.2) i j l -
      deltaZ2 hz (fun p ↦ deltaY2 hy u p.1 p.2.1 p.2.2) i j l -
      deltaZ2 hz (fun p ↦ kSq p * u p) i j l = uzzzz + etaz) :
    compactFourthOp hx hy hz kSq u i j l - compactFourthRhs hx hy hz f i j l =
      ex + ey + ez -
        ((hx : ℂ) ^ 2 / 12) * etax -
        ((hy : ℂ) ^ 2 / 12) * etay -
        ((hz : ℂ) ^ 2 / 12) * etaz := by
  have hxy := deltaX2_deltaY2_comm hx hy u i j l
  have hxz := deltaX2_deltaZ2_comm hx hz u i j l
  have hyz := deltaY2_deltaZ2_comm hy hz u i j l
  dsimp [compactFourthOp, discreteLaplacian, compactFourthRhs]
  rw [hex, hey, hez]
  linear_combination
    hpde - ((hx : ℂ) ^ 2 / 12) * hetax - ((hy : ℂ) ^ 2 / 12) * hetay -
      ((hz : ℂ) ^ 2 / 12) * hetaz +
      ((hy : ℂ) ^ 2 / 12) * hxy + ((hz : ℂ) ^ 2 / 12) * hxz + ((hz : ℂ) ^ 2 / 12) * hyz

/-- Auxiliary variable-wavenumber operator $\Delta_h(k^2 U)_{i,j,l}$ appearing in the
sixth-order compact scheme on a uniform grid of spacing $h$. -/
def deltaHVarCoeff (h : ℝ) (kSq kSqX kSqY kSqZ lapKSq f fX fY fZ u : ℤ × ℤ × ℤ → ℂ)
    (i j l : ℤ) : ℂ :=
  kSq (i, j, l) * f (i, j, l) +
    (lapKSq (i, j, l) - kSq (i, j, l) ^ 2) * u (i, j, l) +
    2 * kSqX (i, j, l) *
      (deltaX h (fun p ↦
        (1 + ((h : ℂ) ^ 2 / 6) *
          (deltaY2 h u p.1 p.2.1 p.2.2 + deltaZ2 h u p.1 p.2.1 p.2.2 +
            kSq p * u p))) i j l -
        ((h : ℂ) ^ 2 / 6) * fX (i, j, l)) +
    2 * kSqY (i, j, l) *
      (deltaY h (fun p ↦
        (1 + ((h : ℂ) ^ 2 / 6) *
          (deltaX2 h u p.1 p.2.1 p.2.2 + deltaZ2 h u p.1 p.2.1 p.2.2 +
            kSq p * u p))) i j l -
        ((h : ℂ) ^ 2 / 6) * fY (i, j, l)) +
    2 * kSqZ (i, j, l) *
      (deltaZ h (fun p ↦
        (1 + ((h : ℂ) ^ 2 / 6) *
          (deltaX2 h u p.1 p.2.1 p.2.2 + deltaY2 h u p.1 p.2.1 p.2.2 +
            kSq p * u p))) i j l -
        ((h : ℂ) ^ 2 / 6) * fZ (i, j, l))

/-- Left-hand side operator of the sixth-order compact finite-difference scheme on a uniform grid
of spacing $h$. -/
def compactSixthOp (h : ℝ) (kSq kSqX kSqY kSqZ lapKSq f fX fY fZ u : ℤ × ℤ × ℤ → ℂ)
    (i j l : ℤ) : ℂ :=
  discreteLaplacian h h h (fun p ↦ (1 + kSq p * (h : ℂ) ^ 2 / 30) * u p) i j l +
    ((h : ℂ) ^ 4 / 30) *
      deltaX2 h (fun p ↦ deltaY2 h (fun q ↦ deltaZ2 h u q.1 q.2.1 q.2.2) p.1 p.2.1 p.2.2) i j l +
    kSq (i, j, l) * u (i, j, l) +
    ((h : ℂ) ^ 2 / 6) *
      (deltaX2 h (fun p ↦ deltaY2 h (fun q ↦ (1 + kSq q * (h : ℂ) ^ 2 / 15) * u q)
          p.1 p.2.1 p.2.2) i j l +
        deltaX2 h (fun p ↦ deltaZ2 h (fun q ↦ (1 + kSq q * (h : ℂ) ^ 2 / 15) * u q)
          p.1 p.2.1 p.2.2) i j l +
        deltaY2 h (fun p ↦ deltaZ2 h (fun q ↦ (1 + kSq q * (h : ℂ) ^ 2 / 15) * u q)
          p.1 p.2.1 p.2.2) i j l) +
    ((h : ℂ) ^ 2 / 20) * deltaHVarCoeff h kSq kSqX kSqY kSqZ lapKSq f fX fY fZ u i j l

/-- Modified right-hand side $f^{(VI)}_{i,j,l}$ of the sixth-order compact scheme as written in
the source paper (with coefficient $h^4 / 90$ on the mixed fourth derivatives of $f$). -/
def compactSixthRhs (h : ℝ) (f lapF biharmF mixedFourthF : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) : ℂ :=
  f (i, j, l) +
    ((h : ℂ) ^ 2 / 12) * lapF (i, j, l) +
    ((h : ℂ) ^ 4 / 360) * biharmF (i, j, l) +
    ((h : ℂ) ^ 4 / 90) * mixedFourthF (i, j, l)

/-- Corrected sixth-order modified right-hand side with the exact Taylor coefficient $h^4 / 180$
on the mixed fourth derivatives $(\partial_x^2 \partial_y^2 + \partial_x^2 \partial_z^2 +
\partial_y^2 \partial_z^2) f$. -/
def compactSixthRhsCorrected (h : ℝ) (f lapF biharmF mixedFourthF : ℤ × ℤ × ℤ → ℂ)
    (i j l : ℤ) : ℂ :=
  f (i, j, l) +
    ((h : ℂ) ^ 2 / 12) * lapF (i, j, l) +
    ((h : ℂ) ^ 4 / 360) * biharmF (i, j, l) +
    ((h : ℂ) ^ 4 / 180) * mixedFourthF (i, j, l)

/-- Constant-coefficient reduction of `compactSixthOp`: when $k^2 \equiv k_0^2$ is constant and
all derivatives of $k^2$ vanish, the sixth-order compact operator simplifies to the 27-point
constant-coefficient stencil plus $\frac{k_0^2 h^2}{20} f$. -/
theorem compactSixth_constCoeff_reduction (h : ℝ) (k₀Sq : ℂ)
    (f fX fY fZ u : ℤ × ℤ × ℤ → ℂ) (i j l : ℤ) :
    compactSixthOp h (fun _ ↦ k₀Sq) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) f fX fY fZ u i j l =
      (1 + k₀Sq * (h : ℂ) ^ 2 / 30) * discreteLaplacian h h h u i j l +
        ((h : ℂ) ^ 2 / 6) * (1 + k₀Sq * (h : ℂ) ^ 2 / 15) *
          (deltaX2 h (fun p ↦ deltaY2 h u p.1 p.2.1 p.2.2) i j l +
            deltaX2 h (fun p ↦ deltaZ2 h u p.1 p.2.1 p.2.2) i j l +
            deltaY2 h (fun p ↦ deltaZ2 h u p.1 p.2.1 p.2.2) i j l) +
        ((h : ℂ) ^ 4 / 30) *
          deltaX2 h (fun p ↦ deltaY2 h (fun q ↦ deltaZ2 h u q.1 q.2.1 q.2.2)
            p.1 p.2.1 p.2.2) i j l +
        (k₀Sq - k₀Sq ^ 2 * (h : ℂ) ^ 2 / 20) * u (i, j, l) +
        (k₀Sq * (h : ℂ) ^ 2 / 20) * f (i, j, l) := by
  dsimp [compactSixthOp, deltaHVarCoeff, discreteLaplacian, deltaX2, deltaY2, deltaZ2]
  ring

/-- **Polynomial counterexample for the sixth-order modified right-hand side**: for $k = 0$ and
the smooth exact solution $u(x,y,z) = \frac{1}{12} x^4 y^2 - \frac{1}{360} x^6$ of
$\nabla^2 u = f(x,y,z) = x^2 y^2 + \frac{1}{12} x^4$ on a uniform grid of spacing $h > 0$,
`compactSixthRhsCorrected` matches `compactSixthOp` identically at $(0,0,0)$, whereas the paper's
`compactSixthRhs` (with $h^4 / 90$) differs by $h^4 / 45 \ne 0$. -/
theorem compactSixth_rhs_discrepancy_counterexample {h : ℝ} (hh : h ≠ 0) :
    let u : ℤ × ℤ × ℤ → ℂ := fun p ↦
      let x : ℂ := (p.1 : ℂ) * (h : ℂ)
      let y : ℂ := (p.2.1 : ℂ) * (h : ℂ)
      x ^ 4 * y ^ 2 / 12 - x ^ 6 / 360
    let f : ℤ × ℤ × ℤ → ℂ := fun p ↦
      let x : ℂ := (p.1 : ℂ) * (h : ℂ)
      let y : ℂ := (p.2.1 : ℂ) * (h : ℂ)
      x ^ 2 * y ^ 2 + x ^ 4 / 12
    let lapF : ℤ × ℤ × ℤ → ℂ := fun p ↦
      let x : ℂ := (p.1 : ℂ) * (h : ℂ)
      let y : ℂ := (p.2.1 : ℂ) * (h : ℂ)
      3 * x ^ 2 + 2 * y ^ 2
    let biharmF : ℤ × ℤ × ℤ → ℂ := fun _ ↦ 10
    let mixedFourthF : ℤ × ℤ × ℤ → ℂ := fun _ ↦ 4
    let lhs := compactSixthOp h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) f (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) u 0 0 0
    lhs = compactSixthRhsCorrected h f lapF biharmF mixedFourthF 0 0 0 ∧
      compactSixthRhs h f lapF biharmF mixedFourthF 0 0 0 - lhs = (h : ℂ) ^ 4 / 45 ∧
      compactSixthRhs h f lapF biharmF mixedFourthF 0 0 0 ≠ lhs := by
  intro u f lapF biharmF mixedFourthF lhs
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hlhs : lhs = (h : ℂ) ^ 4 / 20 := by
    dsimp [lhs, compactSixthOp, deltaHVarCoeff, discreteLaplacian, deltaX2, deltaY2, deltaZ2, u, f]
    simp only [Int.cast_zero, zero_sub, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    field_simp [hhC]
    ring
  have hcorr : compactSixthRhsCorrected h f lapF biharmF mixedFourthF 0 0 0 = (h : ℂ) ^ 4 / 20 := by
    dsimp [compactSixthRhsCorrected, f, lapF, biharmF, mixedFourthF]
    simp only [Int.cast_zero, zero_mul]
    ring
  have hraw : compactSixthRhs h f lapF biharmF mixedFourthF 0 0 0 = 13 * (h : ℂ) ^ 4 / 180 := by
    dsimp [compactSixthRhs, f, lapF, biharmF, mixedFourthF]
    simp only [Int.cast_zero, zero_mul]
    ring
  refine ⟨hlhs.trans hcorr.symm, ?_, ?_⟩
  · rw [hraw, hlhs]
    ring
  · intro heq
    have hdiff : compactSixthRhs h f lapF biharmF mixedFourthF 0 0 0 - lhs = 0 :=
      sub_eq_zero.mpr heq
    rw [hraw, hlhs] at hdiff
    have h45 : (h : ℂ) ^ 4 / 45 = 0 := by linear_combination hdiff
    have hpow : (h : ℂ) ^ 4 = 0 := by linear_combination 45 * h45
    exact pow_ne_zero 4 hhC hpow

/-- Discrete Sommerfeld reflection coefficient $\gamma_\alpha = (2 + i k_0 h_\alpha) /
(2 - i k_0 h_\alpha)$ obtained by eliminating fictitious exterior grid points. -/
def sommerfeldReflectionCoeff (k₀ : ℂ) (h : ℝ) : ℂ :=
  (2 + Complex.I * k₀ * (h : ℂ)) / (2 - Complex.I * k₀ * (h : ℂ))

/-- Left-boundary fictitious-point elimination: the central-difference Sommerfeld condition
$(U_1 - U_0)/h + i k_0 (U_1 + U_0)/2 = 0$ holds if and only if
$U_0 = \gamma U_1$. -/
theorem sommerfeld_ghost_elimination_left {k₀ u₀ u₁ : ℂ} {h : ℝ}
    (hh : (h : ℂ) ≠ 0) (hden : 2 - Complex.I * k₀ * (h : ℂ) ≠ 0) :
    (u₁ - u₀) / (h : ℂ) + Complex.I * k₀ * ((u₁ + u₀) / 2) = 0 ↔
      u₀ = sommerfeldReflectionCoeff k₀ h * u₁ := by
  unfold sommerfeldReflectionCoeff
  constructor
  · intro heq
    have hlin : 2 * (u₁ - u₀) + Complex.I * k₀ * (h : ℂ) * (u₁ + u₀) = 0 := by
      have hmul := congr_arg (· * (2 * (h : ℂ))) heq
      field_simp [hh] at hmul
      linear_combination hmul
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination -hlin
  · intro hu0
    rw [hu0]
    field_simp [hh, hden]
    ring

/-- Right-boundary fictitious-point elimination: the central-difference Sommerfeld condition
$(U_{N+1} - U_N)/h - i k_0 (U_{N+1} + U_N)/2 = 0$ holds if and only if
$U_{N+1} = \gamma U_N$. -/
theorem sommerfeld_ghost_elimination_right {k₀ uLast uNext : ℂ} {h : ℝ}
    (hh : (h : ℂ) ≠ 0) (hden : 2 - Complex.I * k₀ * (h : ℂ) ≠ 0) :
    (uNext - uLast) / (h : ℂ) - Complex.I * k₀ * ((uNext + uLast) / 2) = 0 ↔
      uNext = sommerfeldReflectionCoeff k₀ h * uLast := by
  unfold sommerfeldReflectionCoeff
  constructor
  · intro heq
    have hlin : 2 * (uNext - uLast) - Complex.I * k₀ * (h : ℂ) * (uNext + uLast) = 0 := by
      have hmul := congr_arg (· * (2 * (h : ℂ))) heq
      field_simp [hh] at hmul
      linear_combination hmul
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination hlin
  · intro hunext
    rw [hunext]
    field_simp [hh, hden]
    ring

/-- For real wavenumber $k_0 \in \mathbb{R}$ and real step $h \in \mathbb{R}$, the denominator
$2 - i k_0 h$ never vanishes and the discrete Sommerfeld reflection coefficient has unit modulus
$\|\gamma\| = 1$. -/
theorem norm_sommerfeldReflectionCoeff_of_real (k₀ h : ℝ) :
    2 - Complex.I * (k₀ : ℂ) * (h : ℂ) ≠ 0 ∧
      ‖sommerfeldReflectionCoeff (k₀ : ℂ) h‖ = 1 := by
  have hden : 2 - Complex.I * (k₀ : ℂ) * (h : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
  refine ⟨hden, ?_⟩
  unfold sommerfeldReflectionCoeff
  rw [norm_div]
  have hnum_sq : Complex.normSq (2 + Complex.I * (k₀ : ℂ) * (h : ℂ)) = 4 + (k₀ * h) ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hden_sq : Complex.normSq (2 - Complex.I * (k₀ : ℂ) * (h : ℂ)) = 4 + (k₀ * h) ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hnorm_eq : ‖2 + Complex.I * (k₀ : ℂ) * (h : ℂ)‖ = ‖2 - Complex.I * (k₀ : ℂ) * (h : ℂ)‖ := by
    rw [Complex.norm_def, Complex.norm_def, hnum_sq, hden_sq]
  rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hden)]

end Papers.arxiv_2602_07711

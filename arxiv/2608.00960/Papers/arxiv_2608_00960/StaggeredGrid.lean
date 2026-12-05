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

public import PaperLib.Analysis.EllipticPDE.OneDimHomogenization
public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import Papers.arxiv_2608_00960.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Staggered Cartesian Grid and Discrete Spatial Operators

Continuous 2D Newtonian viscous stress divergence (`TauCeti.PDE.{symmGrad, divMatrix}`),
supplementary harmonic-mean lemmas (`NumericalAnalysis.DiscontinuousGalerkin.harmonicMean`),
uniform 2D periodic staggered Cartesian grid operators, and periodic shift-summation helpers.

## Main declarations

- `Papers.arxiv_2608_00960.viscousStressTensor`, `viscousStressTensor_symm`,
  `viscousStressTensor_eq_zero_of_mu_zero`, `div_viscousStress_eq_0`, `div_viscousStress_eq_1`,
  `div_viscousStress_split_0`, `div_viscousStress_split_1`
- `Papers.arxiv_2608_00960.harmonicMean_eq_two_div_inv_add`, `harmonicMean_le_arithMean`
- `Papers.arxiv_2608_00960.cellCenterCoords`, `faceHarmonicCondX`, `faceHarmonicCondY`,
  `nodeHarmonicVisc`, `nodeHarmonicVisc_bounds`, `gridInner`, `discreteDiv`, `discreteGradX`,
  `discreteGradY`, `discreteDiffusion`, `discreteViscousX`, `discreteViscousY`
- `Papers.arxiv_2608_00960.shiftXEquiv`, `shiftYEquiv`, `sum_diff_equiv`,
  `sum_mul_diff_equiv`, `sum_mul_bwd_diff_equiv`, `sum_mul_fwd_x`, `sum_mul_fwd_y`,
  `sum_mul_bwd_x`, `sum_mul_bwd_y`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`):
- `\label{eq_visc_cont}`: `viscousStressTensor`, `div_viscousStress_eq_0`,
  `div_viscousStress_eq_1`, `div_viscousStress_split_0`, `div_viscousStress_split_1`,
  `viscousStressTensor_symm`, `viscousStressTensor_eq_zero_of_mu_zero`.
- `\label{fig_cfd_grid}`, `\label{eqn_discrete_gradient}`:
  `cellCenterCoords`, `faceHarmonicCondX`, `faceHarmonicCondY`, `nodeHarmonicVisc`, `discreteDiv`,
  `discreteGradX`, `discreteGradY`, `discreteDiffusion`, `discreteViscousX`, `discreteViscousY`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open NumericalAnalysis.DiscontinuousGalerkin PaperLib.Analysis.PDE TauCeti.PDE

/-! ### 1. Continuous 2D Viscous Strain-Rate Tensor Divergence -/

section ContinuousViscousStress

/-- Symmetric Newtonian viscous stress tensor
$\tau = \mu (\nabla \mathbf{u} + (\nabla \mathbf{u})^\intercal) = 2\mu\,\varepsilon(\mathbf{u})$
on $\mathbb{R}^2$. -/
noncomputable def viscousStressTensor (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ := (2 * μ x) • symmGrad u x

section
variable (μ : EuclideanSpace ℝ (Fin 2) → ℝ)
  (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))

lemma viscousStressTensor_def : viscousStressTensor μ u x = (2 * μ x) • symmGrad u x := by rfl
@[simp] lemma viscousStressTensor_apply_00 :
    viscousStressTensor μ u x 0 0 = 2 * μ x * partialDeriv 0 (fun y ↦ u y 0) x := by
  rw [viscousStressTensor_def, Matrix.smul_apply, smul_eq_mul, symmGrad_apply]; ring
@[simp] lemma viscousStressTensor_apply_01 :
    viscousStressTensor μ u x 0 1 =
      μ x * (partialDeriv 1 (fun y ↦ u y 0) x + partialDeriv 0 (fun y ↦ u y 1) x) := by
  rw [viscousStressTensor_def, Matrix.smul_apply, smul_eq_mul, symmGrad_apply]; ring
@[simp] lemma viscousStressTensor_apply_10 :
    viscousStressTensor μ u x 1 0 =
      μ x * (partialDeriv 0 (fun y ↦ u y 1) x + partialDeriv 1 (fun y ↦ u y 0) x) := by
  rw [viscousStressTensor_def, Matrix.smul_apply, smul_eq_mul, symmGrad_apply]; ring
@[simp] lemma viscousStressTensor_apply_11 :
    viscousStressTensor μ u x 1 1 = 2 * μ x * partialDeriv 1 (fun y ↦ u y 1) x := by
  rw [viscousStressTensor_def, Matrix.smul_apply, smul_eq_mul, symmGrad_apply]; ring

/-- Symmetry of the Newtonian viscous stress tensor `viscousStressTensor`. -/
theorem viscousStressTensor_symm : (viscousStressTensor μ u x).IsSymm := by
  rw [viscousStressTensor_def, Matrix.IsSymm, Matrix.transpose_smul, (isSymm_symmGrad u x).eq]
end

section
variable {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
  {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}

/-- Vanishing of `viscousStressTensor` whenever the dynamic viscosity vanishes at `x`. -/
theorem viscousStressTensor_eq_zero_of_mu_zero (hμ : μ x = 0) :
    viscousStressTensor μ u x = 0 := by
  rw [viscousStressTensor_def, hμ, mul_zero, zero_smul]

/-- The $0$-component ($x$-component) of $\nabla \cdot [\mu (\nabla \mathbf{u} +
(\nabla \mathbf{u})^\intercal)]$ equals $2 \partial_x(\mu \partial_x u_0) +
\partial_y(\mu \partial_y u_0 + \mu \partial_x u_1)$ when $y \mapsto \mu(y)\,\partial_x u_0(y)$
is differentiable at $x$. -/
theorem div_viscousStress_eq_0
    (hx : DifferentiableAt ℝ (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 0) y) x) :
    divMatrix (viscousStressTensor μ u) x 0 =
      2 * partialDeriv 0 (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 0) y) x +
        partialDeriv 1 (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 0) y +
          μ y * partialDeriv 0 (fun z ↦ u z 1) y) x := by
  rw [divMatrix_apply, Fin.sum_univ_two, show (fun y ↦ viscousStressTensor μ u y 0 0) =
      fun y ↦ (2 : ℝ) • (μ y * partialDeriv 0 (fun z ↦ u z 0) y) from
      funext fun y ↦ by simp only [viscousStressTensor_apply_00, smul_eq_mul, mul_assoc],
    partialDeriv_const_smul 0 2 hx, smul_eq_mul, show (fun y ↦ viscousStressTensor μ u y 0 1) =
      fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 0) y + μ y * partialDeriv 0 (fun z ↦ u z 1) y from
      funext fun y ↦ by simp only [viscousStressTensor_apply_01, mul_add]]

/-- Split three-term expansion of the $0$-component ($x$-component) of the viscous stress
divergence under differentiability of the individual stress terms. -/
theorem div_viscousStress_split_0
    (hx : DifferentiableAt ℝ (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 0) y) x)
    (hyu : DifferentiableAt ℝ (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 0) y) x)
    (hyv : DifferentiableAt ℝ (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 1) y) x) :
    divMatrix (viscousStressTensor μ u) x 0 =
      2 * partialDeriv 0 (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 0) y) x +
        partialDeriv 1 (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 0) y) x +
        partialDeriv 1 (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 1) y) x := by
  rw [div_viscousStress_eq_0 hx, partialDeriv_add 1 hyu hyv, add_assoc]

/-- The $1$-component ($y$-component) of $\nabla \cdot [\mu (\nabla \mathbf{u} +
(\nabla \mathbf{u})^\intercal)]$ equals $2 \partial_y(\mu \partial_y u_1) +
\partial_x(\mu \partial_x u_1 + \mu \partial_y u_0)$ when $y \mapsto \mu(y)\,\partial_y u_1(y)$
is differentiable at $x$. -/
theorem div_viscousStress_eq_1
    (hy : DifferentiableAt ℝ (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 1) y) x) :
    divMatrix (viscousStressTensor μ u) x 1 =
      2 * partialDeriv 1 (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 1) y) x +
        partialDeriv 0 (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 1) y +
          μ y * partialDeriv 1 (fun z ↦ u z 0) y) x := by
  rw [divMatrix_apply, Fin.sum_univ_two, add_comm, show (fun y ↦ viscousStressTensor μ u y 1 1) =
      fun y ↦ (2 : ℝ) • (μ y * partialDeriv 1 (fun z ↦ u z 1) y) from
      funext fun y ↦ by simp only [viscousStressTensor_apply_11, smul_eq_mul, mul_assoc],
    partialDeriv_const_smul 1 2 hy, smul_eq_mul, show (fun y ↦ viscousStressTensor μ u y 1 0) =
      fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 1) y + μ y * partialDeriv 1 (fun z ↦ u z 0) y from
      funext fun y ↦ by simp only [viscousStressTensor_apply_10, mul_add]]

/-- Split three-term expansion of the $1$-component ($y$-component) of the viscous stress
divergence under differentiability of the individual stress terms. -/
theorem div_viscousStress_split_1
    (hy : DifferentiableAt ℝ (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 1) y) x)
    (hxv : DifferentiableAt ℝ (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 1) y) x)
    (hxu : DifferentiableAt ℝ (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 0) y) x) :
    divMatrix (viscousStressTensor μ u) x 1 =
      2 * partialDeriv 1 (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 1) y) x +
        partialDeriv 0 (fun y ↦ μ y * partialDeriv 0 (fun z ↦ u z 1) y) x +
        partialDeriv 0 (fun y ↦ μ y * partialDeriv 1 (fun z ↦ u z 0) y) x := by
  rw [div_viscousStress_eq_1 hy, partialDeriv_add 0 hxv hxu, add_assoc]
end

end ContinuousViscousStress

/-! ### 2. Harmonic Mean Supplementary Lemmas -/

section HarmonicMeans

/-- Reciprocal-average representation `harmonicMean a b = 2 / (a⁻¹ + b⁻¹)` for positive reals. -/
theorem harmonicMean_eq_two_div_inv_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    harmonicMean a b = 2 / (a⁻¹ + b⁻¹) := by
  rw [harmonicMean_def]; have hab : a + b ≠ 0 := by linarith
  field_simp [ha.ne', hb.ne', hab]; ring

/-- Harmonic–arithmetic mean inequality `harmonicMean a b ≤ (a + b) / 2` for positive reals. -/
theorem harmonicMean_le_arithMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    harmonicMean a b ≤ (a + b) / 2 := by
  rw [harmonicMean_def, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [sq_nonneg (a - b)]

end HarmonicMeans

/-! ### 3. 2D Staggered Cartesian Grid Coordinates and Discrete Operators -/

section StaggeredGridOperators

variable (g : StaggeredGrid2D)

/-- Physical coordinates $\mathbf{x}_{i,j} = ((i + \tfrac{1}{2})\Delta x, (j + \tfrac{1}{2})\Delta
y)$ of cell center $(i, j)$ in $\mathbb{R}^2$. -/
noncomputable def cellCenterCoords (i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((i : ℝ) + 1 / 2) * g.Δx, ((j : ℝ) + 1 / 2) * g.Δy]
lemma cellCenterCoords_def (i j : ℕ) : cellCenterCoords g i j =
    WithLp.toLp 2 ![((i : ℝ) + 1 / 2) * g.Δx, ((j : ℝ) + 1 / 2) * g.Δy] := by rfl
@[simp] lemma cellCenterCoords_apply_0 (i j : ℕ) :
    cellCenterCoords g i j 0 = ((i : ℝ) + 1 / 2) * g.Δx := by rw [cellCenterCoords_def]; rfl
@[simp] lemma cellCenterCoords_apply_1 (i j : ℕ) :
    cellCenterCoords g i j 1 = ((j : ℝ) + 1 / 2) * g.Δy := by rw [cellCenterCoords_def]; rfl

/-- Harmonic interpolation of cell-centered conductivity $\kappa$ to $x$-face
$(i - \tfrac{1}{2}, j)$ (indexed by `(i, j)`). -/
noncomputable def faceHarmonicCondX (κ : ZMod g.Nx × ZMod g.Ny → ℝ)
    (c : ZMod g.Nx × ZMod g.Ny) : ℝ := harmonicMean (κ (c.1 - 1, c.2)) (κ c)
lemma faceHarmonicCondX_def (κ : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    faceHarmonicCondX g κ c = harmonicMean (κ (c.1 - 1, c.2)) (κ c) := by rfl
/-- Positivity of `faceHarmonicCondX` for strictly positive cell conductivities. -/
theorem faceHarmonicCondX_pos (κ : ZMod g.Nx × ZMod g.Ny → ℝ) (hκ : ∀ c, 0 < κ c)
    (c : ZMod g.Nx × ZMod g.Ny) : 0 < faceHarmonicCondX g κ c := by
  rw [faceHarmonicCondX_def]; exact harmonicMean_pos (hκ _) (hκ _)
/-- Constant preservation of `faceHarmonicCondX` for nonzero constant conductivity. -/
theorem faceHarmonicCondX_const {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) (c : ZMod g.Nx × ZMod g.Ny) :
    faceHarmonicCondX g (fun _ ↦ κ₀) c = κ₀ := by
  rw [faceHarmonicCondX_def, harmonicMean_self hκ₀]

/-- Harmonic interpolation of cell-centered conductivity $\kappa$ to $y$-face
$(i, j - \tfrac{1}{2})$ (indexed by `(i, j)`). -/
noncomputable def faceHarmonicCondY (κ : ZMod g.Nx × ZMod g.Ny → ℝ)
    (c : ZMod g.Nx × ZMod g.Ny) : ℝ := harmonicMean (κ (c.1, c.2 - 1)) (κ c)
lemma faceHarmonicCondY_def (κ : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    faceHarmonicCondY g κ c = harmonicMean (κ (c.1, c.2 - 1)) (κ c) := by rfl
/-- Positivity of `faceHarmonicCondY` for strictly positive cell conductivities. -/
theorem faceHarmonicCondY_pos (κ : ZMod g.Nx × ZMod g.Ny → ℝ) (hκ : ∀ c, 0 < κ c)
    (c : ZMod g.Nx × ZMod g.Ny) : 0 < faceHarmonicCondY g κ c := by
  rw [faceHarmonicCondY_def]; exact harmonicMean_pos (hκ _) (hκ _)
/-- Constant preservation of `faceHarmonicCondY` for nonzero constant conductivity. -/
theorem faceHarmonicCondY_const {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) (c : ZMod g.Nx × ZMod g.Ny) :
    faceHarmonicCondY g (fun _ ↦ κ₀) c = κ₀ := by
  rw [faceHarmonicCondY_def, harmonicMean_self hκ₀]

/-- Four-cell harmonic interpolation of cell-centered viscosity $\mu$ to node
$(i - \tfrac{1}{2}, j - \tfrac{1}{2})$ (indexed by `(i, j)`). -/
noncomputable def nodeHarmonicVisc (μ : ZMod g.Nx × ZMod g.Ny → ℝ)
    (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  discreteHarmonicMean Finset.univ
    ![μ (c.1 - 1, c.2 - 1), μ (c.1, c.2 - 1), μ (c.1 - 1, c.2), μ c]
lemma nodeHarmonicVisc_def (μ : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    nodeHarmonicVisc g μ c = discreteHarmonicMean Finset.univ
      ![μ (c.1 - 1, c.2 - 1), μ (c.1, c.2 - 1), μ (c.1 - 1, c.2), μ c] := by rfl
/-- Positivity of `nodeHarmonicVisc` for strictly positive cell viscosities. -/
theorem nodeHarmonicVisc_pos (μ : ZMod g.Nx × ZMod g.Ny → ℝ) (hμ : ∀ c, 0 < μ c)
    (c : ZMod g.Nx × ZMod g.Ny) : 0 < nodeHarmonicVisc g μ c := by
  rw [nodeHarmonicVisc_def]
  refine discreteHarmonicMean_pos Finset.univ_nonempty fun i _ ↦ ?_
  fin_cases i <;> exact hμ _
/-- Constant preservation of `nodeHarmonicVisc` for nonzero constant viscosity. -/
theorem nodeHarmonicVisc_const {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) (c : ZMod g.Nx × ZMod g.Ny) :
    nodeHarmonicVisc g (fun _ ↦ μ₀) c = μ₀ := by
  rw [nodeHarmonicVisc_def]
  have hvec : (![μ₀, μ₀, μ₀, μ₀] : Fin 4 → ℝ) = fun _ ↦ μ₀ := by ext i; fin_cases i <;> rfl
  rw [hvec, discreteHarmonicMean_const Finset.univ_nonempty hμ₀]
/-- Idempotence of `nodeHarmonicVisc` on a positive constant viscosity. -/
theorem nodeHarmonicVisc_self {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (c : ZMod g.Nx × ZMod g.Ny) :
    nodeHarmonicVisc g (fun _ ↦ μ₀) c = μ₀ := nodeHarmonicVisc_const g hμ₀.ne' c

/-- Reuss–Voigt enclosure bounds for `nodeHarmonicVisc` on strictly positive cell viscosities. -/
theorem nodeHarmonicVisc_bounds (μ : ZMod g.Nx × ZMod g.Ny → ℝ) (hμ : ∀ c, 0 < μ c)
    (c : ZMod g.Nx × ZMod g.Ny) :
    min (min (μ (c.1 - 1, c.2 - 1)) (μ (c.1, c.2 - 1))) (min (μ (c.1 - 1, c.2)) (μ c)) ≤
        nodeHarmonicVisc g μ c ∧
      nodeHarmonicVisc g μ c ≤
        max (max (μ (c.1 - 1, c.2 - 1)) (μ (c.1, c.2 - 1))) (max (μ (c.1 - 1, c.2)) (μ c)) := by
  rw [nodeHarmonicVisc_def]
  refine discreteHarmonicMean_bounds Finset.univ_nonempty
    (lt_min (lt_min (hμ _) (hμ _)) (lt_min (hμ _) (hμ _))) fun i _ ↦ ?_
  fin_cases i
  · exact ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩

/-- Area-weighted discrete $L^2$ inner product
$\langle f_1, f_2 \rangle_h = \bigl(\sum_c f_1(c) f_2(c)\bigr) \Delta x \Delta y$. -/
noncomputable def gridInner (f₁ f₂ : ZMod g.Nx × ZMod g.Ny → ℝ) : ℝ :=
  (∑ c : ZMod g.Nx × ZMod g.Ny, f₁ c * f₂ c) * g.Δx * g.Δy
lemma gridInner_def (f₁ f₂ : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g f₁ f₂ = (∑ c : ZMod g.Nx × ZMod g.Ny, f₁ c * f₂ c) * g.Δx * g.Δy := by rfl
/-- Symmetry of the discrete grid inner product `gridInner`. -/
theorem gridInner_comm (f₁ f₂ : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g f₁ f₂ = gridInner g f₂ f₁ := by
  rw [gridInner_def, gridInner_def]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
lemma gridInner_add_left (f₁ f₂ f₃ : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g (f₁ + f₂) f₃ = gridInner g f₁ f₃ + gridInner g f₂ f₃ := by
  simp only [gridInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma gridInner_add_right (f₁ f₂ f₃ : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g f₁ (f₂ + f₃) = gridInner g f₁ f₂ + gridInner g f₁ f₃ := by
  rw [gridInner_comm, gridInner_add_left, gridInner_comm g f₂ f₁, gridInner_comm g f₃ f₁]
lemma gridInner_smul_left (a : ℝ) (f₁ f₂ : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g (a • f₁) f₂ = a * gridInner g f₁ f₂ := by
  simp only [gridInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
lemma gridInner_smul_right (a : ℝ) (f₁ f₂ : ZMod g.Nx × ZMod g.Ny → ℝ) :
    gridInner g f₁ (a • f₂) = a * gridInner g f₁ f₂ := by
  rw [gridInner_comm, gridInner_smul_left, gridInner_comm]

/-- Discrete divergence $(\nabla_h \cdot \mathbf{u})_{i,j}$ at cell center `(i, j)` from face
velocities `u` at `(i - 1/2, j)` and `v` at `(i, j - 1/2)`. -/
noncomputable def discreteDiv (u v : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  (u (c.1 + 1, c.2) - u c) / g.Δx + (v (c.1, c.2 + 1) - v c) / g.Δy
lemma discreteDiv_def (u v : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteDiv g u v c =
      (u (c.1 + 1, c.2) - u c) / g.Δx + (v (c.1, c.2 + 1) - v c) / g.Δy := by rfl

/-- Discrete $x$-gradient $(\nabla_h p)^x_{i - 1/2, j}$ at $x$-face `(i, j)`. -/
noncomputable def discreteGradX (p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  (p c - p (c.1 - 1, c.2)) / g.Δx
lemma discreteGradX_def (p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteGradX g p c = (p c - p (c.1 - 1, c.2)) / g.Δx := by rfl

/-- Discrete $y$-gradient $(\nabla_h p)^y_{i, j - 1/2}$ at $y$-face `(i, j)`. -/
noncomputable def discreteGradY (p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  (p c - p (c.1, c.2 - 1)) / g.Δy
lemma discreteGradY_def (p : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteGradY g p c = (p c - p (c.1, c.2 - 1)) / g.Δy := by rfl

/-- Discrete variable-coefficient diffusion $\nabla_h \cdot (\kappa \nabla_h T)$ at cell center
`(i, j)` with face conductivities `κx` at `(i - 1/2, j)` and `κy` at `(i, j - 1/2)`. -/
noncomputable def discreteDiffusion (κx κy T : ZMod g.Nx × ZMod g.Ny → ℝ)
    (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  (κx (c.1 + 1, c.2) * (T (c.1 + 1, c.2) - T c) / g.Δx -
      κx c * (T c - T (c.1 - 1, c.2)) / g.Δx) / g.Δx +
    (κy (c.1, c.2 + 1) * (T (c.1, c.2 + 1) - T c) / g.Δy -
      κy c * (T c - T (c.1, c.2 - 1)) / g.Δy) / g.Δy
lemma discreteDiffusion_def (κx κy T : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteDiffusion g κx κy T c =
      (κx (c.1 + 1, c.2) * (T (c.1 + 1, c.2) - T c) / g.Δx -
          κx c * (T c - T (c.1 - 1, c.2)) / g.Δx) / g.Δx +
        (κy (c.1, c.2 + 1) * (T (c.1, c.2 + 1) - T c) / g.Δy -
          κy c * (T c - T (c.1, c.2 - 1)) / g.Δy) / g.Δy := by rfl

/-- Discrete $x$-component $(\mathbf{L}_\mu \mathbf{u})^x_{i - 1/2, j}$ of the variable-viscosity
strain-rate divergence at $x$-face `(i, j)` using cell viscosity `μc` and node viscosity `μn`. -/
noncomputable def discreteViscousX (μc μn u v : ZMod g.Nx × ZMod g.Ny → ℝ)
    (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  (2 / g.Δx) * (μc c * (u (c.1 + 1, c.2) - u c) / g.Δx -
      μc (c.1 - 1, c.2) * (u c - u (c.1 - 1, c.2)) / g.Δx) +
    (1 / g.Δy) * (μn (c.1, c.2 + 1) * (u (c.1, c.2 + 1) - u c) / g.Δy -
      μn c * (u c - u (c.1, c.2 - 1)) / g.Δy) +
    (1 / g.Δy) * (μn (c.1, c.2 + 1) * (v (c.1, c.2 + 1) - v (c.1 - 1, c.2 + 1)) / g.Δx -
      μn c * (v c - v (c.1 - 1, c.2)) / g.Δx)
lemma discreteViscousX_def (μc μn u v : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteViscousX g μc μn u v c =
      (2 / g.Δx) * (μc c * (u (c.1 + 1, c.2) - u c) / g.Δx -
          μc (c.1 - 1, c.2) * (u c - u (c.1 - 1, c.2)) / g.Δx) +
        (1 / g.Δy) * (μn (c.1, c.2 + 1) * (u (c.1, c.2 + 1) - u c) / g.Δy -
          μn c * (u c - u (c.1, c.2 - 1)) / g.Δy) +
        (1 / g.Δy) * (μn (c.1, c.2 + 1) * (v (c.1, c.2 + 1) - v (c.1 - 1, c.2 + 1)) / g.Δx -
          μn c * (v c - v (c.1 - 1, c.2)) / g.Δx) := by rfl

/-- Discrete $y$-component $(\mathbf{L}_\mu \mathbf{u})^y_{i, j - 1/2}$ of the variable-viscosity
strain-rate divergence at $y$-face `(i, j)` using cell viscosity `μc` and node viscosity `μn`. -/
noncomputable def discreteViscousY (μc μn u v : ZMod g.Nx × ZMod g.Ny → ℝ)
    (c : ZMod g.Nx × ZMod g.Ny) : ℝ :=
  (2 / g.Δy) * (μc c * (v (c.1, c.2 + 1) - v c) / g.Δy -
      μc (c.1, c.2 - 1) * (v c - v (c.1, c.2 - 1)) / g.Δy) +
    (1 / g.Δx) * (μn (c.1 + 1, c.2) * (v (c.1 + 1, c.2) - v c) / g.Δx -
      μn c * (v c - v (c.1 - 1, c.2)) / g.Δx) +
    (1 / g.Δx) * (μn (c.1 + 1, c.2) * (u (c.1 + 1, c.2) - u (c.1 + 1, c.2 - 1)) / g.Δy -
      μn c * (u c - u (c.1, c.2 - 1)) / g.Δy)
lemma discreteViscousY_def (μc μn u v : ZMod g.Nx × ZMod g.Ny → ℝ) (c : ZMod g.Nx × ZMod g.Ny) :
    discreteViscousY g μc μn u v c =
      (2 / g.Δy) * (μc c * (v (c.1, c.2 + 1) - v c) / g.Δy -
          μc (c.1, c.2 - 1) * (v c - v (c.1, c.2 - 1)) / g.Δy) +
        (1 / g.Δx) * (μn (c.1 + 1, c.2) * (v (c.1 + 1, c.2) - v c) / g.Δx -
          μn c * (v c - v (c.1 - 1, c.2)) / g.Δx) +
        (1 / g.Δx) * (μn (c.1 + 1, c.2) * (u (c.1 + 1, c.2) - u (c.1 + 1, c.2 - 1)) / g.Δy -
          μn c * (u c - u (c.1, c.2 - 1)) / g.Δy) := by rfl

end StaggeredGridOperators

/-! ### 4. Periodic Grid Shift Equivalences and Summation-by-Parts Helpers -/

section ShiftSummationHelpers

/-- Periodic unit shift equivalence `(i, j) ↦ (i + 1, j)` on `ZMod g.Nx × ZMod g.Ny`. -/
def shiftXEquiv (g : StaggeredGrid2D) : (ZMod g.Nx × ZMod g.Ny) ≃ (ZMod g.Nx × ZMod g.Ny) where
  toFun c := (c.1 + 1, c.2)
  invFun c := (c.1 - 1, c.2)
  left_inv c := Prod.ext (add_sub_cancel_right c.1 1) rfl
  right_inv c := Prod.ext (sub_add_cancel c.1 1) rfl
@[simp] lemma shiftXEquiv_apply (g : StaggeredGrid2D) (c : ZMod g.Nx × ZMod g.Ny) :
    shiftXEquiv g c = (c.1 + 1, c.2) := by rfl
@[simp] lemma shiftXEquiv_symm_apply (g : StaggeredGrid2D) (c : ZMod g.Nx × ZMod g.Ny) :
    (shiftXEquiv g).symm c = (c.1 - 1, c.2) := by rfl

/-- Periodic unit shift equivalence `(i, j) ↦ (i, j + 1)` on `ZMod g.Nx × ZMod g.Ny`. -/
def shiftYEquiv (g : StaggeredGrid2D) : (ZMod g.Nx × ZMod g.Ny) ≃ (ZMod g.Nx × ZMod g.Ny) where
  toFun c := (c.1, c.2 + 1)
  invFun c := (c.1, c.2 - 1)
  left_inv c := Prod.ext rfl (add_sub_cancel_right c.2 1)
  right_inv c := Prod.ext rfl (sub_add_cancel c.2 1)
@[simp] lemma shiftYEquiv_apply (g : StaggeredGrid2D) (c : ZMod g.Nx × ZMod g.Ny) :
    shiftYEquiv g c = (c.1, c.2 + 1) := by rfl
@[simp] lemma shiftYEquiv_symm_apply (g : StaggeredGrid2D) (c : ZMod g.Nx × ZMod g.Ny) :
    (shiftYEquiv g).symm c = (c.1, c.2 - 1) := by rfl

/-- Telescoping cancellation of differences shifted by an equivalence `e : α ≃ α`. -/
lemma sum_diff_equiv {α : Type*} [Fintype α] (e : α ≃ α) (a : α → ℝ) :
    ∑ c : α, (a (e c) - a c) = 0 := by
  rw [Finset.sum_sub_distrib, Fintype.sum_equiv e (fun c ↦ a (e c)) a (fun _ ↦ rfl), sub_self]

/-- Forward summation-by-parts identity with respect to an equivalence `e : α ≃ α`. -/
lemma sum_mul_diff_equiv {α : Type*} [Fintype α] (e : α ≃ α) (f a : α → ℝ) :
    ∑ c : α, f c * (a (e c) - a c) = -∑ c : α, (f c - f (e.symm c)) * a c := by
  have hshift : ∑ c : α, f c * a (e c) = ∑ c : α, f (e.symm c) * a c :=
    Fintype.sum_equiv e (fun c ↦ f c * a (e c)) (fun c ↦ f (e.symm c) * a c) fun c ↦ by simp
  rw [show (∑ c : α, f c * (a (e c) - a c)) = ∑ c : α, f c * a (e c) - ∑ c : α, f c * a c by
      simp_rw [mul_sub, Finset.sum_sub_distrib],
    hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Backward summation-by-parts identity with respect to an equivalence `e : α ≃ α`. -/
lemma sum_mul_bwd_diff_equiv {α : Type*} [Fintype α] (e : α ≃ α) (f a : α → ℝ) :
    ∑ c : α, f c * (a c - a (e.symm c)) = -∑ c : α, (f (e c) - f c) * a c := by
  have hneg : ∑ c : α, f c * (a c - a (e.symm c)) = -∑ c : α, f c * (a (e.symm c) - a c) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg, sum_mul_diff_equiv e.symm f a, neg_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.symm_symm]; ring

lemma sum_mul_fwd_x (g : StaggeredGrid2D) (f a : ZMod g.Nx × ZMod g.Ny → ℝ) :
    ∑ c : ZMod g.Nx × ZMod g.Ny, f c * (a (c.1 + 1, c.2) - a c) =
      -∑ c : ZMod g.Nx × ZMod g.Ny, (f c - f (c.1 - 1, c.2)) * a c :=
  sum_mul_diff_equiv (shiftXEquiv g) f a

lemma sum_mul_fwd_y (g : StaggeredGrid2D) (f a : ZMod g.Nx × ZMod g.Ny → ℝ) :
    ∑ c : ZMod g.Nx × ZMod g.Ny, f c * (a (c.1, c.2 + 1) - a c) =
      -∑ c : ZMod g.Nx × ZMod g.Ny, (f c - f (c.1, c.2 - 1)) * a c :=
  sum_mul_diff_equiv (shiftYEquiv g) f a

lemma sum_mul_bwd_x (g : StaggeredGrid2D) (f a : ZMod g.Nx × ZMod g.Ny → ℝ) :
    ∑ c : ZMod g.Nx × ZMod g.Ny, f c * (a c - a (c.1 - 1, c.2)) =
      -∑ c : ZMod g.Nx × ZMod g.Ny, (f (c.1 + 1, c.2) - f c) * a c :=
  sum_mul_bwd_diff_equiv (shiftXEquiv g) f a

lemma sum_mul_bwd_y (g : StaggeredGrid2D) (f a : ZMod g.Nx × ZMod g.Ny → ℝ) :
    ∑ c : ZMod g.Nx × ZMod g.Ny, f c * (a c - a (c.1, c.2 - 1)) =
      -∑ c : ZMod g.Nx × ZMod g.Ny, (f (c.1, c.2 + 1) - f c) * a c :=
  sum_mul_bwd_diff_equiv (shiftYEquiv g) f a

end ShiftSummationHelpers

end Papers.arxiv_2608_00960

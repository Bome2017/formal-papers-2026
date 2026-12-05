module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Juan Zhang, "Data-driven
   accelerated multigrid method for Riesz space fractional diffusion equations",
   arXiv:2610.27017v1, https://arxiv.org/abs/2610.27017. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.PSeries

/-!
# Riesz Space Fractional Diffusion PDE and Shifted Grünwald Discretization

Formalizes the continuous two-dimensional Riesz space fractional diffusion initial-boundary value
problem, the shifted Grünwald–Letnikov fractional difference weights and their analytic properties,
the symmetric positive definite shifted Grünwald matrices, and the resulting implicit finite
difference and zero-diffusion block-Toeplitz-with-Toeplitz-blocks (BTTB) linear systems from
`Fde_arxiv.tex` (`arXiv:2610.27017v1`, Sections 1 and 2), under
standard Lean axioms.

## Main declarations

1. **Continuous 2D Riesz Space Fractional Diffusion Problem**:
   - `Papers.arxiv_2610_27017.RieszDiffusionPDE`: problem specification on a rectangle
     $(x_L, x_R) \times (y_L, y_R) \times (0, T)$ with fractional orders
     $\gamma_1, \gamma_2 \in (1, 2)$.
   - `Papers.arxiv_2610_27017.rieszDiffusionCoeff`, `rieszDiffusionCoeff_pos`: Riesz diffusion
     weight $\sigma_\gamma = -(2 \cos(\pi \gamma / 2))^{-1} > 0$.
   - `Papers.arxiv_2610_27017.rieszDerivX`, `rieszDerivY`,
     `Papers.arxiv_2610_27017.IsClassicalRieszSolution`, `rieszDerivX_eq_caputo`: directional
     Riesz fractional derivatives, classical solution predicate, and Caputo–Riemann–Liouville
     coincidence under homogeneous first-order boundary vanishing.
2. **Space–Time Grid and Shifted Grünwald Coefficients**:
   - `gridStepX`, `gridStepY`, `gridStepT`, `gridPointX`, `gridPointY`, `gridPointT`.
   - `grunwaldCoeff`, `grunwaldCoeff_eq_prod`, `grunwaldCoeff_strictAntiOn`,
     `grunwaldCoeff_partial_sum`, `grunwaldCoeff_le_inv_sq`, `hasSum_grunwaldCoeff`,
     `tsum_grunwaldCoeff`, `tsum_grunwaldCoeff_ne_one`.
3. **Shifted Grünwald Matrix**:
   - `grunwaldMatrix`, `isSymm_grunwaldMatrix`, `grunwaldMatrix_strictDiagDominant`,
     `posDef_grunwaldMatrix`.
4. **Discrete Difference Operators and Implicit / BTTB Linear Systems**:
   - `shiftedGrunwaldLeftOp`, `shiftedGrunwaldRightOp`, `etaX`, `etaY`, `etaRatio`,
     `etaY_div_etaX_eq`.
   - `systemMatrixUnscaled`, `systemMatrix`, `systemRhs`, `zeroDiffusionMatrix`,
     `systemMatrixUnscaled_mulVec_eq_iff`, `posDef_zeroDiffusionMatrix`, `posDef_systemMatrix`,
     `isBlockToeplitz_zeroDiffusionMatrix`.

## Source correspondence

- `Fde_arxiv.tex` (`arXiv:2610.27017v1`, Sections 1 and 2):
  - Section 1 (initial-boundary value problem and Riesz fractional derivatives):
    `RieszDiffusionPDE`, `rieszDiffusionCoeff`, `rieszDerivX`, `rieszDerivY`,
    `IsClassicalRieszSolution`, `rieszDerivX_eq_caputo`.
  - Section 2 (uniform space–time mesh, shifted Grünwald weights and Lemma on recurrence,
    product formula, monotonicity, and zero sum): `gridStepX`, `gridStepY`, `gridStepT`,
    `gridPointX`, `gridPointY`, `gridPointT`, `grunwaldCoeff`, `grunwaldCoeff_eq_prod`,
    `grunwaldCoeff_strictAntiOn`, `grunwaldCoeff_partial_sum`, `grunwaldCoeff_le_inv_sq`,
    `hasSum_grunwaldCoeff`, `tsum_grunwaldCoeff`, `tsum_grunwaldCoeff_ne_one`.
  - Section 2 (shifted Grünwald matrix, strict diagonal dominance, positive definiteness,
    implicit scheme, and zero-diffusion BTTB matrix): `grunwaldMatrix`, `posDef_grunwaldMatrix`,
    `shiftedGrunwaldLeftOp`, `shiftedGrunwaldRightOp`, `etaX`, `etaY`, `etaRatio`,
    `systemMatrixUnscaled`, `systemMatrix`, `systemRhs`, `zeroDiffusionMatrix`,
    `posDef_zeroDiffusionMatrix`, `posDef_systemMatrix`, `isBlockToeplitz_zeroDiffusionMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2610_27017

/-! ### 1. Continuous 2D Riesz Space Fractional Diffusion PDE -/

section ContinuousPDE

/-- Continuous two-dimensional Riesz space fractional diffusion problem on
$(x_L, x_R) \times (y_L, y_R) \times (0, T)$ with spatial fractional orders
$\gamma_1, \gamma_2 \in (1, 2)$, diffusion coefficient $d$, source term $f$, and initial data
$u_0$. -/
@[ext]
structure RieszDiffusionPDE where
  /-- Left spatial endpoint in the $x$-direction. -/
  xL : ℝ
  /-- Right spatial endpoint in the $x$-direction. -/
  xR : ℝ
  /-- Lower spatial endpoint in the $y$-direction. -/
  yL : ℝ
  /-- Upper spatial endpoint in the $y$-direction. -/
  yR : ℝ
  /-- Final time horizon. -/
  T : ℝ
  /-- Fractional diffusion order in the $x$-direction. -/
  γ₁ : ℝ
  /-- Fractional diffusion order in the $y$-direction. -/
  γ₂ : ℝ
  /-- Non-degeneracy of the $x$-interval. -/
  hx : xL < xR
  /-- Non-degeneracy of the $y$-interval. -/
  hy : yL < yR
  /-- Positivity of the time horizon. -/
  hT : 0 < T
  /-- Fractional order $\gamma_1 \in (1, 2)$. -/
  hγ₁ : γ₁ ∈ Set.Ioo 1 2
  /-- Fractional order $\gamma_2 \in (1, 2)$. -/
  hγ₂ : γ₂ ∈ Set.Ioo 1 2
  /-- Time-dependent diffusion coefficient function. -/
  d : ℝ → ℝ → ℝ → ℝ
  /-- Source term. -/
  f : ℝ → ℝ → ℝ → ℝ
  /-- Initial condition at $t = 0$. -/
  u₀ : ℝ → ℝ → ℝ

/-- Riesz fractional diffusion weight $\sigma_\gamma = -\frac{1}{2 \cos(\pi \gamma / 2)}$. -/
noncomputable def rieszDiffusionCoeff (γ : ℝ) : ℝ :=
  -(1 / (2 * Real.cos (Real.pi * γ / 2)))

/-- Definitional unfolding of `rieszDiffusionCoeff`. -/
theorem rieszDiffusionCoeff_def (γ : ℝ) :
    rieszDiffusionCoeff γ = -(1 / (2 * Real.cos (Real.pi * γ / 2))) := rfl

@[simp, grind =]
theorem rieszDiffusionCoeff_apply (γ : ℝ) :
    rieszDiffusionCoeff γ = -(1 / (2 * Real.cos (Real.pi * γ / 2))) := rfl

/-- For $\gamma \in (1, 2)$, the Riesz diffusion weight $\sigma_\gamma$ is strictly positive. -/
theorem rieszDiffusionCoeff_pos {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    0 < rieszDiffusionCoeff γ := by
  rw [rieszDiffusionCoeff_apply]
  have harg : Real.pi * γ / 2 = Real.pi * (γ - 1) / 2 + Real.pi / 2 := by ring
  rw [harg, Real.cos_add_pi_div_two]
  have hsin : 0 < Real.sin (Real.pi * (γ - 1) / 2) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have h1 : 0 < γ - 1 := sub_pos.mpr hγ.1
      positivity
    · have h2 : γ - 1 < 1 := sub_lt_iff_lt_add.mpr (by linarith [hγ.2])
      nlinarith [Real.pi_pos]
  rw [mul_neg, div_neg, neg_neg]
  positivity

/-- Spatial Riesz fractional derivative in the $x$-direction of order $\gamma_1 \in (1, 2)$ on
$(x_L, x_R)$. -/
noncomputable def rieszDerivX (γ₁ xL xR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  rieszDiffusionCoeff γ₁ *
    (MeasureTheory.riemannLiouvilleDerivOrder 2 γ₁ xL (fun ξ ↦ u ξ y t) x +
      MeasureTheory.riemannLiouvilleDerivRightOrder 2 γ₁ xR (fun ξ ↦ u ξ y t) x)

/-- Definitional unfolding of `rieszDerivX`. -/
theorem rieszDerivX_def (γ₁ xL xR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rieszDerivX γ₁ xL xR u x y t =
      rieszDiffusionCoeff γ₁ *
        (MeasureTheory.riemannLiouvilleDerivOrder 2 γ₁ xL (fun ξ ↦ u ξ y t) x +
          MeasureTheory.riemannLiouvilleDerivRightOrder 2 γ₁ xR (fun ξ ↦ u ξ y t) x) := rfl

@[simp, grind =]
theorem rieszDerivX_apply (γ₁ xL xR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rieszDerivX γ₁ xL xR u x y t =
      rieszDiffusionCoeff γ₁ *
        (MeasureTheory.riemannLiouvilleDerivOrder 2 γ₁ xL (fun ξ ↦ u ξ y t) x +
          MeasureTheory.riemannLiouvilleDerivRightOrder 2 γ₁ xR (fun ξ ↦ u ξ y t) x) := rfl

/-- Spatial Riesz fractional derivative in the $y$-direction of order $\gamma_2 \in (1, 2)$ on
$(y_L, y_R)$. -/
noncomputable def rieszDerivY (γ₂ yL yR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  rieszDiffusionCoeff γ₂ *
    (MeasureTheory.riemannLiouvilleDerivOrder 2 γ₂ yL (fun η ↦ u x η t) y +
      MeasureTheory.riemannLiouvilleDerivRightOrder 2 γ₂ yR (fun η ↦ u x η t) y)

/-- Definitional unfolding of `rieszDerivY`. -/
theorem rieszDerivY_def (γ₂ yL yR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rieszDerivY γ₂ yL yR u x y t =
      rieszDiffusionCoeff γ₂ *
        (MeasureTheory.riemannLiouvilleDerivOrder 2 γ₂ yL (fun η ↦ u x η t) y +
          MeasureTheory.riemannLiouvilleDerivRightOrder 2 γ₂ yR (fun η ↦ u x η t) y) := rfl

@[simp, grind =]
theorem rieszDerivY_apply (γ₂ yL yR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    rieszDerivY γ₂ yL yR u x y t =
      rieszDiffusionCoeff γ₂ *
        (MeasureTheory.riemannLiouvilleDerivOrder 2 γ₂ yL (fun η ↦ u x η t) y +
          MeasureTheory.riemannLiouvilleDerivRightOrder 2 γ₂ yR (fun η ↦ u x η t) y) := rfl

/-- Classical solution predicate for the continuous 2D Riesz space fractional diffusion
initial-boundary value problem `P`. -/
def IsClassicalRieszSolution (P : RieszDiffusionPDE) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x y t, (x, y, t) ∈ Set.Ioo P.xL P.xR ×ˢ Set.Ioo P.yL P.yR ×ˢ Set.Ioo 0 P.T →
    P.d x y t * deriv (fun τ ↦ u x y τ) t -
      rieszDerivX P.γ₁ P.xL P.xR u x y t -
      rieszDerivY P.γ₂ P.yL P.yR u x y t = P.f x y t) ∧
  (∀ x y t, ((x, y), t) ∈ frontier (Set.Ioo P.xL P.xR ×ˢ Set.Ioo P.yL P.yR) ×ˢ Set.Ioo 0 P.T →
    u x y t = 0) ∧
  (∀ x y, (x, y) ∈ Set.Icc P.xL P.xR ×ˢ Set.Icc P.yL P.yR →
    u x y 0 = P.u₀ x y)

/-- Definitional unfolding of `IsClassicalRieszSolution`. -/
theorem isClassicalRieszSolution_def (P : RieszDiffusionPDE) (u : ℝ → ℝ → ℝ → ℝ) :
    IsClassicalRieszSolution P u ↔
      (∀ x y t, (x, y, t) ∈ Set.Ioo P.xL P.xR ×ˢ Set.Ioo P.yL P.yR ×ˢ Set.Ioo 0 P.T →
        P.d x y t * deriv (fun τ ↦ u x y τ) t -
          rieszDerivX P.γ₁ P.xL P.xR u x y t -
          rieszDerivY P.γ₂ P.yL P.yR u x y t = P.f x y t) ∧
      (∀ x y t, ((x, y), t) ∈ frontier (Set.Ioo P.xL P.xR ×ˢ Set.Ioo P.yL P.yR) ×ˢ Set.Ioo 0 P.T →
        u x y t = 0) ∧
      (∀ x y, (x, y) ∈ Set.Icc P.xL P.xR ×ˢ Set.Icc P.yL P.yR →
        u x y 0 = P.u₀ x y) :=
  Iff.rfl

@[simp, grind =]
theorem isClassicalRieszSolution_iff (P : RieszDiffusionPDE) (u : ℝ → ℝ → ℝ → ℝ) :
    IsClassicalRieszSolution P u ↔
      (∀ x y t, (x, y, t) ∈ Set.Ioo P.xL P.xR ×ˢ Set.Ioo P.yL P.yR ×ˢ Set.Ioo 0 P.T →
        P.d x y t * deriv (fun τ ↦ u x y τ) t -
          rieszDerivX P.γ₁ P.xL P.xR u x y t -
          rieszDerivY P.γ₂ P.yL P.yR u x y t = P.f x y t) ∧
      (∀ x y t, ((x, y), t) ∈ frontier (Set.Ioo P.xL P.xR ×ˢ Set.Ioo P.yL P.yR) ×ˢ Set.Ioo 0 P.T →
        u x y t = 0) ∧
      (∀ x y, (x, y) ∈ Set.Icc P.xL P.xR ×ˢ Set.Icc P.yL P.yR →
        u x y 0 = P.u₀ x y) :=
  Iff.rfl

/-- Caputo–Riemann–Liouville coincidence bridge for `rieszDerivX`: for $\gamma_1 \in (1, 2)$,
$x \in (x_L, x_R)$, and $g \in C^2(\mathbb{R})$ vanishing to order $1$ at $x_L$ and $x_R$, the
Riemann–Liouville directional Riesz derivative coincides with the Caputo directional Riesz
derivative. -/
theorem rieszDerivX_eq_caputo {γ₁ xL xR x y t : ℝ} {g : ℝ → ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hx : x ∈ Set.Ioo xL xR) (hg : ContDiff ℝ 2 g)
    (hgL : g xL = 0) (hdgL : deriv g xL = 0) (hgR : g xR = 0) (hdgR : deriv g xR = 0) :
    rieszDerivX γ₁ xL xR (fun ξ _ _ ↦ g ξ) x y t =
      rieszDiffusionCoeff γ₁ *
        (MeasureTheory.caputoDerivOrder 2 γ₁ xL g x +
          MeasureTheory.caputoDerivRightOrder 2 γ₁ xR g x) := by
  have hL : ∀ k < 2, iteratedDeriv k g xL = 0 := by
    intro k hk
    rcases k with _ | _ | k
    · simpa using hgL
    · simpa using hdgL
    · omega
  have hR : ∀ k < 2, iteratedDeriv k g xR = 0 := by
    intro k hk
    rcases k with _ | _ | k
    · simpa using hgR
    · simpa using hdgR
    · omega
  rw [rieszDerivX_apply,
    MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero
      (n := 2) (by omega) (by norm_num; exact hγ₁.1) (by norm_num; exact hγ₁.2) hx.1 hg hL,
    MeasureTheory.riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_of_iteratedDeriv_eq_zero
      (n := 2) (by omega) (by norm_num; exact hγ₁.1) (by norm_num; exact hγ₁.2) hx.2 hg hR]

end ContinuousPDE

/-! ### 2. Space–Time Grid and Shifted Grünwald Coefficients -/

section GridAndWeights

/-- Uniform spatial step size $\Delta x = \frac{x_R - x_L}{N + 1}$ in the $x$-direction. -/
noncomputable def gridStepX (xL xR : ℝ) (N : ℕ) : ℝ :=
  (xR - xL) / ((N + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `gridStepX`. -/
theorem gridStepX_def (xL xR : ℝ) (N : ℕ) :
    gridStepX xL xR N = (xR - xL) / ((N + 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem gridStepX_apply (xL xR : ℝ) (N : ℕ) :
    gridStepX xL xR N = (xR - xL) / ((N + 1 : ℕ) : ℝ) := rfl

/-- Positivity of `gridStepX` when $x_L < x_R$. -/
theorem gridStepX_pos {xL xR : ℝ} (hx : xL < xR) (N : ℕ) : 0 < gridStepX xL xR N := by
  rw [gridStepX_apply]
  have hnum : 0 < xR - xL := sub_pos.mpr hx
  positivity

/-- Uniform spatial step size $\Delta y = \frac{y_R - y_L}{N + 1}$ in the $y$-direction. -/
noncomputable def gridStepY (yL yR : ℝ) (N : ℕ) : ℝ :=
  (yR - yL) / ((N + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `gridStepY`. -/
theorem gridStepY_def (yL yR : ℝ) (N : ℕ) :
    gridStepY yL yR N = (yR - yL) / ((N + 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem gridStepY_apply (yL yR : ℝ) (N : ℕ) :
    gridStepY yL yR N = (yR - yL) / ((N + 1 : ℕ) : ℝ) := rfl

/-- Positivity of `gridStepY` when $y_L < y_R$. -/
theorem gridStepY_pos {yL yR : ℝ} (hy : yL < yR) (N : ℕ) : 0 < gridStepY yL yR N := by
  rw [gridStepY_apply]
  have hnum : 0 < yR - yL := sub_pos.mpr hy
  positivity

/-- Uniform temporal step size $\Delta t = \frac{T}{M}$. -/
noncomputable def gridStepT (T : ℝ) (M : ℕ) : ℝ :=
  T / (M : ℝ)

/-- Definitional unfolding of `gridStepT`. -/
theorem gridStepT_def (T : ℝ) (M : ℕ) :
    gridStepT T M = T / (M : ℝ) := rfl

@[simp, grind =]
theorem gridStepT_apply (T : ℝ) (M : ℕ) :
    gridStepT T M = T / (M : ℝ) := rfl

/-- Positivity of `gridStepT` when $0 < T$ and $0 < M$. -/
theorem gridStepT_pos {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M) : 0 < gridStepT T M := by
  rw [gridStepT_apply]
  positivity

/-- Spatial grid node $x_i = x_L + i\,\Delta x$. -/
noncomputable def gridPointX (xL xR : ℝ) (N i : ℕ) : ℝ :=
  xL + (i : ℝ) * gridStepX xL xR N

/-- Definitional unfolding of `gridPointX`. -/
theorem gridPointX_def (xL xR : ℝ) (N i : ℕ) :
    gridPointX xL xR N i = xL + (i : ℝ) * gridStepX xL xR N := rfl

@[simp, grind =]
theorem gridPointX_apply (xL xR : ℝ) (N i : ℕ) :
    gridPointX xL xR N i = xL + (i : ℝ) * gridStepX xL xR N := rfl

/-- Spatial grid node $y_j = y_L + j\,\Delta y$. -/
noncomputable def gridPointY (yL yR : ℝ) (N j : ℕ) : ℝ :=
  yL + (j : ℝ) * gridStepY yL yR N

/-- Definitional unfolding of `gridPointY`. -/
theorem gridPointY_def (yL yR : ℝ) (N j : ℕ) :
    gridPointY yL yR N j = yL + (j : ℝ) * gridStepY yL yR N := rfl

@[simp, grind =]
theorem gridPointY_apply (yL yR : ℝ) (N j : ℕ) :
    gridPointY yL yR N j = yL + (j : ℝ) * gridStepY yL yR N := rfl

/-- Temporal grid node $t_m = m\,\Delta t$. -/
noncomputable def gridPointT (T : ℝ) (M m : ℕ) : ℝ :=
  (m : ℝ) * gridStepT T M

/-- Definitional unfolding of `gridPointT`. -/
theorem gridPointT_def (T : ℝ) (M m : ℕ) :
    gridPointT T M m = (m : ℝ) * gridStepT T M := rfl

@[simp, grind =]
theorem gridPointT_apply (T : ℝ) (M m : ℕ) :
    gridPointT T M m = (m : ℝ) * gridStepT T M := rfl

/-- Shifted Grünwald–Letnikov fractional difference weights $g_k^{(\gamma)}$, defined recursively
by $g_0^{(\gamma)} = 1$ and $g_{k+1}^{(\gamma)} = \left(1 - \frac{\gamma + 1}{k + 1}\right)
g_k^{(\gamma)}$. -/
noncomputable def grunwaldCoeff (γ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - (γ + 1) / ((k + 1 : ℕ) : ℝ)) * grunwaldCoeff γ k

/-- Definitional unfolding of `grunwaldCoeff` via `Nat.rec`. -/
theorem grunwaldCoeff_def (γ : ℝ) :
    grunwaldCoeff γ = Nat.rec 1 (fun k ih ↦ (1 - (γ + 1) / ((k + 1 : ℕ) : ℝ)) * ih) := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih => rw [grunwaldCoeff, ih]

@[simp, grind =]
theorem grunwaldCoeff_zero (γ : ℝ) : grunwaldCoeff γ 0 = 1 := rfl

@[simp, grind =]
theorem grunwaldCoeff_succ (γ : ℝ) (k : ℕ) :
    grunwaldCoeff γ (k + 1) = (1 - (γ + 1) / ((k + 1 : ℕ) : ℝ)) * grunwaldCoeff γ k := rfl

/-- Value of `grunwaldCoeff` at index $1$: $g_1^{(\gamma)} = -\gamma$. -/
@[grind =]
theorem grunwaldCoeff_one (γ : ℝ) : grunwaldCoeff γ 1 = -γ := by
  rw [grunwaldCoeff_succ, grunwaldCoeff_zero]
  norm_num

/-- Value of `grunwaldCoeff` at index $2$: $g_2^{(\gamma)} = \frac{\gamma(\gamma - 1)}{2}$. -/
theorem grunwaldCoeff_two (γ : ℝ) : grunwaldCoeff γ 2 = γ * (γ - 1) / 2 := by
  rw [grunwaldCoeff_succ, grunwaldCoeff_one]
  norm_num
  ring

/-- Closed product formula for shifted Grünwald weights:
$g_k^{(\gamma)} = \frac{(-1)^k}{k!} \prod_{j=0}^{k-1} (\gamma - j)$. -/
theorem grunwaldCoeff_eq_prod (γ : ℝ) (k : ℕ) :
    grunwaldCoeff γ k =
      ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * ∏ j ∈ Finset.range k, (γ - (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [grunwaldCoeff_succ, ih, Finset.prod_range_succ, Nat.factorial_succ, pow_succ']
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp [hk, hfac]
    ring

/-- For $\gamma \in (1, 2)$, $g_2^{(\gamma)} > 0$. -/
theorem grunwaldCoeff_two_pos {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) : 0 < grunwaldCoeff γ 2 := by
  rw [grunwaldCoeff_two]
  have h1 : 0 < γ := by linarith [hγ.1]
  have h2 : 0 < γ - 1 := sub_pos.mpr hγ.1
  positivity

/-- For $\gamma \in (1, 2)$, $g_2^{(\gamma)} < 1$. -/
theorem grunwaldCoeff_two_lt_one {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) : grunwaldCoeff γ 2 < 1 := by
  rw [grunwaldCoeff_two]
  have h1 : 0 < γ := by linarith [hγ.1]
  have h2 : γ < 2 := hγ.2
  have h3 : γ - 1 < 1 := by linarith
  nlinarith

/-- For $\gamma \in (1, 2)$ and $k \ge 2$, $g_k^{(\gamma)} > 0$. -/
theorem grunwaldCoeff_pos_of_two_le {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) {k : ℕ} (hk : 2 ≤ k) :
    0 < grunwaldCoeff γ k := by
  induction k, hk using Nat.le_induction with
  | base => exact grunwaldCoeff_two_pos hγ
  | succ k hk ih =>
    rw [grunwaldCoeff_succ]
    have hstep : 0 < 1 - (γ + 1) / ((k + 1 : ℕ) : ℝ) := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [sub_pos, div_lt_one hk1]
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      linarith [hγ.2]
    exact mul_pos hstep ih

/-- For $\gamma \in (1, 2)$ and $k \ge 2$, $g_{k+1}^{(\gamma)} < g_k^{(\gamma)}$. -/
theorem grunwaldCoeff_succ_lt_of_two_le {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) {k : ℕ} (hk : 2 ≤ k) :
    grunwaldCoeff γ (k + 1) < grunwaldCoeff γ k := by
  have hg : 0 < grunwaldCoeff γ k := grunwaldCoeff_pos_of_two_le hγ hk
  rw [grunwaldCoeff_succ]
  have hlt : 1 - (γ + 1) / ((k + 1 : ℕ) : ℝ) < 1 := by
    rw [sub_lt_self_iff]
    have h1 : 0 < γ + 1 := by linarith [hγ.1]
    positivity
  exact mul_lt_of_lt_one_left hg hlt

private lemma grunwaldCoeff_add_lt_of_two_le {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    ∀ (k a : ℕ), 2 ≤ a → grunwaldCoeff γ (a + k + 1) < grunwaldCoeff γ a
  | 0, a, ha => grunwaldCoeff_succ_lt_of_two_le hγ ha
  | k + 1, a, ha =>
    (grunwaldCoeff_succ_lt_of_two_le hγ (by omega)).trans
      (grunwaldCoeff_add_lt_of_two_le hγ k a ha)

/-- For $\gamma \in (1, 2)$, the sequence $k \mapsto g_k^{(\gamma)}$ is strictly decreasing on
$\{k \in \mathbb{N} \mid k \ge 2\}$. -/
theorem grunwaldCoeff_strictAntiOn {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    StrictAntiOn (grunwaldCoeff γ) (Set.Ici 2) := by
  intro a ha b _ hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  exact grunwaldCoeff_add_lt_of_two_le hγ d a ha

/-- For $\gamma \in (1, 2)$ and $k \ge 2$, $g_k^{(\gamma)} < 1$. -/
theorem grunwaldCoeff_lt_one_of_two_le {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) {k : ℕ} (hk : 2 ≤ k) :
    grunwaldCoeff γ k < 1 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · exact grunwaldCoeff_two_lt_one hγ
  · exact (grunwaldCoeff_strictAntiOn hγ (by simp) (by simp; omega) hgt).trans
      (grunwaldCoeff_two_lt_one hγ)

/-- Closed partial-sum telescoping identity for shifted Grünwald weights: for $\gamma \neq 0$ and
$K \ge 1$, $\sum_{k=0}^{K} g_k^{(\gamma)} = -\frac{K + 1}{\gamma} g_{K+1}^{(\gamma)}$. -/
theorem grunwaldCoeff_partial_sum {γ : ℝ} (hγ : γ ≠ 0) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range (K + 1), grunwaldCoeff γ k =
      -(((K + 1 : ℕ) : ℝ) / γ) * grunwaldCoeff γ (K + 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, grunwaldCoeff_zero, grunwaldCoeff_one,
      grunwaldCoeff_two]
    push_cast
    field_simp [hγ]
    ring
  | succ K hK ih =>
    rw [Finset.sum_range_succ, ih, grunwaldCoeff_succ (k := K + 1)]
    have hK2 : ((K + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (K + 1))
    push_cast
    field_simp [hγ, hK2]
    ring

/-- Inverse-quadratic decay bound for shifted Grünwald weights: for $\gamma \in (1, 2)$ and
$k \ge 2$, $g_k^{(\gamma)} \le \frac{2\,g_2^{(\gamma)}}{k(k - 1)}$. -/
theorem grunwaldCoeff_le_inv_sq {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) {k : ℕ} (hk : 2 ≤ k) :
    grunwaldCoeff γ k ≤ 2 * grunwaldCoeff γ 2 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
    ring_nf
    exact le_rfl
  | succ k hk ih =>
    have hg_nonneg : 0 ≤ grunwaldCoeff γ k := (grunwaldCoeff_pos_of_two_le hγ hk).le
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep_le : 1 - (γ + 1) / ((k + 1 : ℕ) : ℝ) ≤ ((k : ℝ) - 1) / ((k + 1 : ℕ) : ℝ) := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [one_sub_div hk1.ne']
      refine div_le_div_of_nonneg_right ?_ hk1.le
      push_cast
      linarith [hγ.1]
    have hstep_nonneg : 0 ≤ ((k : ℝ) - 1) / ((k + 1 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (by positivity)
    rw [grunwaldCoeff_succ]
    calc
      (1 - (γ + 1) / ((k + 1 : ℕ) : ℝ)) * grunwaldCoeff γ k
          ≤ (((k : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) * grunwaldCoeff γ k :=
        mul_le_mul_of_nonneg_right hstep_le hg_nonneg
      _ ≤ (((k : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) *
            (2 * grunwaldCoeff γ 2 / ((k : ℝ) * ((k : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left ih hstep_nonneg
      _ = 2 * grunwaldCoeff γ 2 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) := by
        have hk0 : (k : ℝ) ≠ 0 := by linarith
        have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        push_cast
        field_simp [hk0, hkm1, hk1]
        ring

/-- For $\gamma \in (1, 2)$, the shifted Grünwald weight sequence is summable. -/
theorem summable_grunwaldCoeff {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    Summable (grunwaldCoeff γ) := by
  rw [← summable_nat_add_iff 2]
  have hp : Summable (fun k : ℕ ↦ (2 * grunwaldCoeff γ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ (grunwaldCoeff_pos_of_two_le hγ (by omega)).le) ?_ hp
  intro k
  have hle := grunwaldCoeff_le_inv_sq hγ (k := k + 2) (by omega)
  have h2g : 0 < 2 * grunwaldCoeff γ 2 := mul_pos two_pos (grunwaldCoeff_two_pos hγ)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hden : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by
    push_cast
    nlinarith
  calc
    grunwaldCoeff γ (k + 2)
        ≤ 2 * grunwaldCoeff γ 2 / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) := hle
    _ ≤ 2 * grunwaldCoeff γ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left h2g.le hk1 hden
    _ = (2 * grunwaldCoeff γ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- For $\gamma \in (1, 2)$, the norm sequence $k \mapsto \|g_k^{(\gamma)}\|$ is summable. -/
theorem summable_norm_grunwaldCoeff {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    Summable (fun k ↦ ‖grunwaldCoeff γ k‖) :=
  (summable_grunwaldCoeff hγ).norm

/-- For $\gamma \in (1, 2)$, the shifted Grünwald weight series sums to $0$:
$\sum_{k=0}^{\infty} g_k^{(\gamma)} = 0$. -/
theorem hasSum_grunwaldCoeff {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    HasSum (grunwaldCoeff γ) 0 := by
  rw [(summable_grunwaldCoeff hγ).hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 2]
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have h2g : 0 < 2 * grunwaldCoeff γ 2 := mul_pos two_pos (grunwaldCoeff_two_pos hγ)
  have hlo : ∀ K : ℕ, -((2 * grunwaldCoeff γ 2 / γ) / ((K + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.range (K + 2), grunwaldCoeff γ k := by
    intro K
    rw [grunwaldCoeff_partial_sum hγ_pos.ne' (by omega)]
    have hle := grunwaldCoeff_le_inv_sq hγ (k := K + 2) (by omega)
    have hK2 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
    have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hmul : (((K + 2 : ℕ) : ℝ) / γ) * grunwaldCoeff γ (K + 2) ≤
        (2 * grunwaldCoeff γ 2 / γ) / ((K + 1 : ℕ) : ℝ) := by
      calc
        (((K + 2 : ℕ) : ℝ) / γ) * grunwaldCoeff γ (K + 2)
            ≤ (((K + 2 : ℕ) : ℝ) / γ) *
                (2 * grunwaldCoeff γ 2 / (((K + 2 : ℕ) : ℝ) * (((K + 2 : ℕ) : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (2 * grunwaldCoeff γ 2 / γ) / ((K + 1 : ℕ) : ℝ) := by
          have hK1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hK2' : ((K + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsub : ((K + 2 : ℕ) : ℝ) - 1 = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub]
          field_simp [hγ_pos.ne', hK1, hK2']
    linarith
  have hhi : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 2), grunwaldCoeff γ k ≤ 0 := by
    intro K
    rw [grunwaldCoeff_partial_sum hγ_pos.ne' (by omega)]
    have hg_pos : 0 < grunwaldCoeff γ (K + 2) := grunwaldCoeff_pos_of_two_le hγ (by omega)
    have hK2 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
    have hprod : 0 ≤ (((K + 2 : ℕ) : ℝ) / γ) * grunwaldCoeff γ (K + 2) := by positivity
    linarith
  have htend : Tendsto (fun K : ℕ ↦ -((2 * grunwaldCoeff γ 2 / γ) / ((K + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun K : ℕ ↦ (2 * grunwaldCoeff γ 2 / γ) / ((K + 1 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    simpa using h0.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds hlo hhi

/-- For $\gamma \in (1, 2)$, $\sum_{k=0}^{\infty} g_k^{(\gamma)} = 0$. -/
theorem tsum_grunwaldCoeff {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    ∑' k, grunwaldCoeff γ k = 0 :=
  (hasSum_grunwaldCoeff hγ).tsum_eq

/-- For $\gamma \in (1, 2)$, $\sum_{k \neq 1} g_k^{(\gamma)} = \gamma$. -/
theorem tsum_grunwaldCoeff_ne_one {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    (∑' k, if k = 1 then 0 else grunwaldCoeff γ k) = γ := by
  have hsingle : HasSum (Pi.single (1 : ℕ) (grunwaldCoeff γ 1)) (grunwaldCoeff γ 1) :=
    hasSum_single (f := Pi.single (1 : ℕ) (grunwaldCoeff γ 1)) 1 fun k hk ↦
      Pi.single_eq_of_ne hk _
  have hsub := (hasSum_grunwaldCoeff hγ).sub hsingle
  have hfun : (fun k : ℕ ↦
      grunwaldCoeff γ k - Pi.single (M := fun _ : ℕ ↦ ℝ) (1 : ℕ) (grunwaldCoeff γ 1) k) =
      fun k : ℕ ↦ if k = 1 then 0 else grunwaldCoeff γ k := by
    ext k
    rcases eq_or_ne k 1 with rfl | hk <;> simp [*]
  rw [hfun] at hsub
  rw [hsub.tsum_eq, grunwaldCoeff_one]
  ring

end GridAndWeights

/-! ### 3. Shifted Grünwald Matrix -/

section GrunwaldMatrix

/-- Shifted Grünwald matrix $T_N^\gamma \in \mathbb{R}^{N \times N}$ of order $N$ and fractional
order $\gamma$. -/
noncomputable def grunwaldMatrix (N : ℕ) (γ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -2 * grunwaldCoeff γ 1
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -(grunwaldCoeff γ 0 + grunwaldCoeff γ 2)
    else if i.1 < j.1 then -grunwaldCoeff γ (j.1 - i.1 + 1)
    else -grunwaldCoeff γ (i.1 - j.1 + 1)

/-- Definitional unfolding of `grunwaldMatrix`. -/
theorem grunwaldMatrix_def (N : ℕ) (γ : ℝ) :
    grunwaldMatrix N γ = Matrix.of fun i j ↦
      if i = j then -2 * grunwaldCoeff γ 1
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -(grunwaldCoeff γ 0 + grunwaldCoeff γ 2)
      else if i.1 < j.1 then -grunwaldCoeff γ (j.1 - i.1 + 1)
      else -grunwaldCoeff γ (i.1 - j.1 + 1) := rfl

@[simp, grind =]
theorem grunwaldMatrix_apply (N : ℕ) (γ : ℝ) (i j : Fin N) :
    grunwaldMatrix N γ i j =
      if i = j then -2 * grunwaldCoeff γ 1
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -(grunwaldCoeff γ 0 + grunwaldCoeff γ 2)
      else if i.1 < j.1 then -grunwaldCoeff γ (j.1 - i.1 + 1)
      else -grunwaldCoeff γ (i.1 - j.1 + 1) := rfl

/-- The shifted Grünwald matrix $T_N^\gamma$ is symmetric. -/
theorem isSymm_grunwaldMatrix (N : ℕ) (γ : ℝ) : (grunwaldMatrix N γ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, grunwaldMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [ite_eq_right hij, ite_eq_right hij.symm]
    have hij' : i.1 ≠ j.1 := Fin.ext_iff.ne.mp hij
    simp_rw [or_comm (a := j.1 + 1 = i.1)]
    split_ifs <;> first | rfl | omega

/-- The shifted Grünwald matrix $T_N^\gamma$ is Hermitian. -/
theorem isHermitian_grunwaldMatrix (N : ℕ) (γ : ℝ) : (grunwaldMatrix N γ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_grunwaldMatrix N γ)

/-- Every diagonal entry of $T_N^\gamma$ equals $2\gamma$. -/
@[grind =]
theorem grunwaldMatrix_diag_eq (N : ℕ) (γ : ℝ) (i : Fin N) :
    grunwaldMatrix N γ i i = 2 * γ := by
  simp [grunwaldMatrix_apply]

/-- For $\gamma \in (1, 2)$, every diagonal entry of $T_N^\gamma$ is strictly positive. -/
theorem grunwaldMatrix_diag_pos {N : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) (i : Fin N) :
    0 < grunwaldMatrix N γ i i := by
  rw [grunwaldMatrix_diag_eq]
  linarith [hγ.1]

/-- For $\gamma \in (1, 2)$, every off-diagonal entry of $T_N^\gamma$ is strictly negative. -/
theorem grunwaldMatrix_offDiag_neg {N : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2)
    {i j : Fin N} (hij : i ≠ j) :
    grunwaldMatrix N γ i j < 0 := by
  rw [grunwaldMatrix_apply, ite_eq_right hij]
  split_ifs with hadj hlt
  · have h2 : 0 < grunwaldCoeff γ 2 := grunwaldCoeff_two_pos hγ
    rw [grunwaldCoeff_zero]
    linarith
  · have hpos : 0 < grunwaldCoeff γ (j.1 - i.1 + 1) :=
      grunwaldCoeff_pos_of_two_le hγ (by omega)
    linarith
  · have hij_val : i.1 ≠ j.1 := Fin.ext_iff.ne.mp hij
    have hpos : 0 < grunwaldCoeff γ (i.1 - j.1 + 1) :=
      grunwaldCoeff_pos_of_two_le hγ (by omega)
    linarith

private lemma grunwaldCoeff_zero_add_sum_Icc_lt {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2)
    {M : ℕ} (hM : 1 ≤ M) :
    grunwaldCoeff γ 0 + ∑ k ∈ Finset.Icc 2 (M + 1), grunwaldCoeff γ k < γ := by
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have hsplit : ∑ k ∈ Finset.range (M + 2), grunwaldCoeff γ k =
      grunwaldCoeff γ 0 + grunwaldCoeff γ 1 +
        ∑ k ∈ Finset.Icc 2 (M + 1), grunwaldCoeff γ k := by
    have hset : Finset.range (M + 2) = insert 0 (insert 1 (Finset.Icc 2 (M + 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  have hpart := grunwaldCoeff_partial_sum hγ_pos.ne' (K := M + 1) (by omega)
  have hpos : 0 < grunwaldCoeff γ (M + 2) := grunwaldCoeff_pos_of_two_le hγ (by omega)
  have hM2 : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
  have hneg : -(((M + 2 : ℕ) : ℝ) / γ) * grunwaldCoeff γ (M + 2) < 0 := by
    have hp : 0 < (((M + 2 : ℕ) : ℝ) / γ) * grunwaldCoeff γ (M + 2) := by positivity
    linarith
  rw [grunwaldCoeff_one] at hsplit
  linarith

private lemma sum_abs_grunwaldMatrix_lt (N : ℕ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) (i : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1), |grunwaldMatrix N γ i j|) < γ := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hemp : Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ by omega
    rw [hemp, Finset.sum_empty]
    linarith [hγ.1]
  · set s : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1)
    have hentry : ∀ j ∈ s, |grunwaldMatrix N γ i j| =
        (if j.1 + 1 = i.1 then grunwaldCoeff γ 0 else 0) + grunwaldCoeff γ (i.1 - j.1 + 1) := by
      intro j hj
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hij : i ≠ j := Fin.ext_iff.ne.mpr (by omega)
      rw [grunwaldMatrix_apply, ite_eq_right hij]
      by_cases hadj : j.1 + 1 = i.1
      · have hor : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Or.inr hadj
        rw [ite_eq_left hor, ite_eq_left hadj]
        have h2 : 0 < grunwaldCoeff γ 2 := grunwaldCoeff_two_pos hγ
        have h0 : 0 < grunwaldCoeff γ 0 := by simp
        have heq2 : i.1 - j.1 + 1 = 2 := by omega
        rw [heq2, abs_of_neg (by linarith)]
        ring
      · have hnhor : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
        have hnlt : ¬(i.1 < j.1) := by omega
        rw [ite_eq_right hnhor, ite_eq_right hnlt, ite_eq_right hadj]
        have hpos : 0 < grunwaldCoeff γ (i.1 - j.1 + 1) :=
          grunwaldCoeff_pos_of_two_le hγ (by omega)
        rw [abs_neg, abs_of_pos hpos, zero_add]
    rw [Finset.sum_congr rfl hentry, Finset.sum_add_distrib]
    let j₀ : Fin N := ⟨i.1 - 1, by omega⟩
    have hj₀_mem : j₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by dsimp [j₀]; omega⟩
    have hsum1 : (∑ j ∈ s, if j.1 + 1 = i.1 then grunwaldCoeff γ 0 else 0) =
        grunwaldCoeff γ 0 := by
      trans (if j₀.1 + 1 = i.1 then grunwaldCoeff γ 0 else 0)
      · refine Finset.sum_eq_single j₀ ?_ ?_
        · intro j _ hjne
          exact ite_eq_right (fun h ↦ hjne (Fin.ext (by dsimp [j₀]; omega)))
        · intro hmem
          exact absurd hj₀_mem hmem
      · exact ite_eq_left (by dsimp [j₀]; omega)
    have hsum2 : (∑ j ∈ s, grunwaldCoeff γ (i.1 - j.1 + 1)) =
        ∑ k ∈ Finset.Icc 2 (i.1 + 1), grunwaldCoeff γ k := by
      refine Finset.sum_bij' (fun j _ ↦ i.1 - j.1 + 1)
        (fun k hk ↦ ⟨i.1 + 1 - k, by simp only [Finset.mem_Icc] at hk; omega⟩)
        ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Icc]
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Fin.ext (by simp; omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp; omega
    rw [hsum1, hsum2]
    exact grunwaldCoeff_zero_add_sum_Icc_lt hγ hipos

private lemma sum_abs_grunwaldMatrix_gt (N : ℕ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) (i : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1), |grunwaldMatrix N γ i j|) < γ := by
  by_cases hiN : i.1 + 1 < N
  · set s : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1)
    have hentry : ∀ j ∈ s, |grunwaldMatrix N γ i j| =
        (if i.1 + 1 = j.1 then grunwaldCoeff γ 0 else 0) + grunwaldCoeff γ (j.1 - i.1 + 1) := by
      intro j hj
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hij : i ≠ j := Fin.ext_iff.ne.mpr (by omega)
      rw [grunwaldMatrix_apply, ite_eq_right hij]
      by_cases hadj : i.1 + 1 = j.1
      · have hor : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Or.inl hadj
        rw [ite_eq_left hor, ite_eq_left hadj]
        have h2 : 0 < grunwaldCoeff γ 2 := grunwaldCoeff_two_pos hγ
        have h0 : 0 < grunwaldCoeff γ 0 := by simp
        have heq2 : j.1 - i.1 + 1 = 2 := by omega
        rw [heq2, abs_of_neg (by linarith)]
        ring
      · have hnhor : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
        rw [ite_eq_right hnhor, ite_eq_left hj, ite_eq_right hadj]
        have hpos : 0 < grunwaldCoeff γ (j.1 - i.1 + 1) :=
          grunwaldCoeff_pos_of_two_le hγ (by omega)
        rw [abs_neg, abs_of_pos hpos, zero_add]
    rw [Finset.sum_congr rfl hentry, Finset.sum_add_distrib]
    let j₁ : Fin N := ⟨i.1 + 1, hiN⟩
    have hj₁_mem : j₁ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by dsimp [j₁]; omega⟩
    have hsum1 : (∑ j ∈ s, if i.1 + 1 = j.1 then grunwaldCoeff γ 0 else 0) =
        grunwaldCoeff γ 0 := by
      rw [Finset.sum_eq_single_of_mem j₁ hj₁_mem]
      · exact ite_eq_left rfl
      · intro j _ hjne
        exact ite_eq_right (fun h ↦ hjne (Fin.ext (by dsimp [j₁]; omega)))
    have hsum2 : (∑ j ∈ s, grunwaldCoeff γ (j.1 - i.1 + 1)) =
        ∑ k ∈ Finset.Icc 2 (N - i.1), grunwaldCoeff γ k := by
      refine Finset.sum_bij' (fun j _ ↦ j.1 - i.1 + 1)
        (fun k hk ↦ ⟨i.1 + k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩)
        ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Icc]
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Fin.ext (by simp; omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp; omega
    rw [hsum1, hsum2, show N - i.1 = (N - i.1 - 1) + 1 by omega]
    exact grunwaldCoeff_zero_add_sum_Icc_lt hγ (M := N - i.1 - 1) (by omega)
  · have hemp : Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ by have hj := j.isLt; omega
    rw [hemp, Finset.sum_empty]
    linarith [hγ.1]

/-- For $\gamma \in (1, 2)$, the shifted Grünwald matrix $T_N^\gamma$ is strictly diagonally
dominant. -/
theorem grunwaldMatrix_strictDiagDominant {N : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, |grunwaldMatrix N γ i j| < grunwaldMatrix N γ i i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j : Fin N ↦ j.1 < i.1)]
  have hf1 : (Finset.univ.erase i).filter (fun j : Fin N ↦ j.1 < i.1) =
      Finset.univ.filter (fun j : Fin N ↦ j.1 < i.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Fin.ext_iff.ne.mpr (by omega), h⟩⟩
  have hf2 : (Finset.univ.erase i).filter (fun j : Fin N ↦ ¬(j.1 < i.1)) =
      Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, not_lt]
    refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun hlt ↦ ⟨Fin.ext_iff.ne.mpr (by omega), hlt.le⟩⟩
    have hne' : j.1 ≠ i.1 := Fin.ext_iff.ne.mp hne
    omega
  rw [hf1, hf2, grunwaldMatrix_diag_eq]
  linarith [sum_abs_grunwaldMatrix_lt N hγ i, sum_abs_grunwaldMatrix_gt N hγ i]

private lemma posDef_of_isSymm_strictDiagDominant {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hSymm : M.IsSymm)
    (hDom : ∀ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
  intro w hw
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  change w i₀ ≠ 0 at hi₀
  have hquad : w ⬝ᵥ (M *ᵥ w) =
      (∑ i : n, M i i * w i ^ 2) +
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, M i j * w i * w j := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun j ↦ w i * (M i j * w j))
      (Finset.mem_univ i)]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hbound : ∀ i j : n,
      -(|M i j| / 2 * w i ^ 2 + |M i j| / 2 * w j ^ 2) ≤ M i j * w i * w j := by
    intro i j
    have h1 : -(|M i j| * |w i * w j|) ≤ M i j * (w i * w j) := by
      rw [← abs_mul]
      exact neg_abs_le _
    have h2 : |w i * w j| ≤ (w i ^ 2 + w j ^ 2) / 2 := by
      rw [abs_mul, ← sq_abs (w i), ← sq_abs (w j)]
      nlinarith [sq_nonneg (|w i| - |w j|)]
    have h3 : |M i j| * |w i * w j| ≤ |M i j| / 2 * w i ^ 2 + |M i j| / 2 * w j ^ 2 := by
      calc
        |M i j| * |w i * w j| ≤ |M i j| * ((w i ^ 2 + w j ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = |M i j| / 2 * w i ^ 2 + |M i j| / 2 * w j ^ 2 := by ring
    linarith
  have hsum_off :
      -(∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * w i ^ 2) ≤
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, M i j * w i * w j := by
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hbound i j
    have hswap : (∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| / 2 * w j ^ 2) =
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| / 2 * w i ^ 2 := by
      simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hSymm.apply i j]
    have hsplit : (∑ i : n, ∑ j ∈ Finset.univ.erase i,
          -(|M i j| / 2 * w i ^ 2 + |M i j| / 2 * w j ^ 2)) =
        -(∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * w i ^ 2) := by
      simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hswap]
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hdiff : ∑ i : n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * w i ^ 2 ≤
      star w ⬝ᵥ (M *ᵥ w) := by
    rw [star_trivial, hquad]
    have hrew : (∑ i : n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * w i ^ 2) =
        (∑ i : n, M i i * w i ^ 2) - ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * w i ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    linarith
  have hpos_sum : 0 < ∑ i : n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * w i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (hDom i).le) (sq_nonneg _)
    · exact mul_pos (sub_pos.mpr (hDom i₀)) (sq_pos_of_ne_zero hi₀)
  exact hpos_sum.trans_le hdiff

/-- For $\gamma \in (1, 2)$, the shifted Grünwald matrix $T_N^\gamma$ is symmetric positive
definite. -/
theorem posDef_grunwaldMatrix (N : ℕ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    (grunwaldMatrix N γ).PosDef :=
  posDef_of_isSymm_strictDiagDominant (isSymm_grunwaldMatrix N γ)
    (grunwaldMatrix_strictDiagDominant hγ)

end GrunwaldMatrix

/-! ### 4. Discrete Difference Operators and Implicit / BTTB Systems -/

section DiscreteOperatorsAndSystems

/-- Left-sided shifted Grünwald difference operator at spatial grid index $i$ with step size $h$
and fractional order $\gamma$:
$h^{-\gamma} \sum_{k=0}^{i+1} g_k^{(\gamma)} v_{i + 1 - k}$. -/
noncomputable def shiftedGrunwaldLeftOp (γ h : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 / h ^ γ) * ∑ k ∈ Finset.range (i + 2), grunwaldCoeff γ k * v (i + 1 - k)

/-- Definitional unfolding of `shiftedGrunwaldLeftOp`. -/
theorem shiftedGrunwaldLeftOp_def (γ h : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    shiftedGrunwaldLeftOp γ h v i =
      (1 / h ^ γ) * ∑ k ∈ Finset.range (i + 2), grunwaldCoeff γ k * v (i + 1 - k) := rfl

@[simp, grind =]
theorem shiftedGrunwaldLeftOp_apply (γ h : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    shiftedGrunwaldLeftOp γ h v i =
      (1 / h ^ γ) * ∑ k ∈ Finset.range (i + 2), grunwaldCoeff γ k * v (i + 1 - k) := rfl

/-- Right-sided shifted Grünwald difference operator at spatial grid index $i$ with interior grid
size $N$, step size $h$, and fractional order $\gamma$:
$h^{-\gamma} \sum_{k=0}^{N - i + 2} g_k^{(\gamma)} v_{i + k - 1}$. -/
noncomputable def shiftedGrunwaldRightOp (N : ℕ) (γ h : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 / h ^ γ) * ∑ k ∈ Finset.range (N + 3 - i), grunwaldCoeff γ k * v (i + k - 1)

/-- Definitional unfolding of `shiftedGrunwaldRightOp`. -/
theorem shiftedGrunwaldRightOp_def (N : ℕ) (γ h : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    shiftedGrunwaldRightOp N γ h v i =
      (1 / h ^ γ) * ∑ k ∈ Finset.range (N + 3 - i), grunwaldCoeff γ k * v (i + k - 1) := rfl

@[simp, grind =]
theorem shiftedGrunwaldRightOp_apply (N : ℕ) (γ h : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    shiftedGrunwaldRightOp N γ h v i =
      (1 / h ^ γ) * ∑ k ∈ Finset.range (N + 3 - i), grunwaldCoeff γ k * v (i + k - 1) := rfl

/-- Mesh-diffusion ratio $\eta_1 = \sigma_{\gamma_1} \frac{\Delta t}{\Delta x^{\gamma_1}}$ in the
$x$-direction. -/
noncomputable def etaX (xL xR T γ₁ : ℝ) (N M : ℕ) : ℝ :=
  rieszDiffusionCoeff γ₁ * (gridStepT T M / gridStepX xL xR N ^ γ₁)

/-- Definitional unfolding of `etaX`. -/
theorem etaX_def (xL xR T γ₁ : ℝ) (N M : ℕ) :
    etaX xL xR T γ₁ N M =
      rieszDiffusionCoeff γ₁ * (gridStepT T M / gridStepX xL xR N ^ γ₁) := rfl

@[simp, grind =]
theorem etaX_apply (xL xR T γ₁ : ℝ) (N M : ℕ) :
    etaX xL xR T γ₁ N M =
      rieszDiffusionCoeff γ₁ * (gridStepT T M / gridStepX xL xR N ^ γ₁) := rfl

/-- Positivity of `etaX` under standard domain and parameter assumptions. -/
theorem etaX_pos {xL xR T γ₁ : ℝ} (hx : xL < xR) (hT : 0 < T) (hγ₁ : γ₁ ∈ Set.Ioo 1 2)
    (N : ℕ) {M : ℕ} (hM : 0 < M) :
    0 < etaX xL xR T γ₁ N M := by
  rw [etaX_apply]
  have hσ : 0 < rieszDiffusionCoeff γ₁ := rieszDiffusionCoeff_pos hγ₁
  have hdx : 0 < gridStepX xL xR N ^ γ₁ := Real.rpow_pos_of_pos (gridStepX_pos hx N) γ₁
  have hdt : 0 < gridStepT T M := gridStepT_pos hT hM
  positivity

/-- Mesh-diffusion ratio $\eta_2 = \sigma_{\gamma_2} \frac{\Delta t}{\Delta y^{\gamma_2}}$ in the
$y$-direction. -/
noncomputable def etaY (yL yR T γ₂ : ℝ) (N M : ℕ) : ℝ :=
  rieszDiffusionCoeff γ₂ * (gridStepT T M / gridStepY yL yR N ^ γ₂)

/-- Definitional unfolding of `etaY`. -/
theorem etaY_def (yL yR T γ₂ : ℝ) (N M : ℕ) :
    etaY yL yR T γ₂ N M =
      rieszDiffusionCoeff γ₂ * (gridStepT T M / gridStepY yL yR N ^ γ₂) := rfl

@[simp, grind =]
theorem etaY_apply (yL yR T γ₂ : ℝ) (N M : ℕ) :
    etaY yL yR T γ₂ N M =
      rieszDiffusionCoeff γ₂ * (gridStepT T M / gridStepY yL yR N ^ γ₂) := rfl

/-- Positivity of `etaY` under standard domain and parameter assumptions. -/
theorem etaY_pos {yL yR T γ₂ : ℝ} (hy : yL < yR) (hT : 0 < T) (hγ₂ : γ₂ ∈ Set.Ioo 1 2)
    (N : ℕ) {M : ℕ} (hM : 0 < M) :
    0 < etaY yL yR T γ₂ N M := by
  rw [etaY_apply]
  have hσ : 0 < rieszDiffusionCoeff γ₂ := rieszDiffusionCoeff_pos hγ₂
  have hdy : 0 < gridStepY yL yR N ^ γ₂ := Real.rpow_pos_of_pos (gridStepY_pos hy N) γ₂
  have hdt : 0 < gridStepT T M := gridStepT_pos hT hM
  positivity

/-- Time-step-independent anisotropy ratio
$\frac{\eta_2}{\eta_1} = \frac{\sigma_{\gamma_2} \Delta x^{\gamma_1}}{\sigma_{\gamma_1}
\Delta y^{\gamma_2}}$. -/
noncomputable def etaRatio (xL xR yL yR γ₁ γ₂ : ℝ) (N : ℕ) : ℝ :=
  (rieszDiffusionCoeff γ₂ / rieszDiffusionCoeff γ₁) *
    (gridStepX xL xR N ^ γ₁ / gridStepY yL yR N ^ γ₂)

/-- Definitional unfolding of `etaRatio`. -/
theorem etaRatio_def (xL xR yL yR γ₁ γ₂ : ℝ) (N : ℕ) :
    etaRatio xL xR yL yR γ₁ γ₂ N =
      (rieszDiffusionCoeff γ₂ / rieszDiffusionCoeff γ₁) *
        (gridStepX xL xR N ^ γ₁ / gridStepY yL yR N ^ γ₂) := rfl

@[simp, grind =]
theorem etaRatio_apply (xL xR yL yR γ₁ γ₂ : ℝ) (N : ℕ) :
    etaRatio xL xR yL yR γ₁ γ₂ N =
      (rieszDiffusionCoeff γ₂ / rieszDiffusionCoeff γ₁) *
        (gridStepX xL xR N ^ γ₁ / gridStepY yL yR N ^ γ₂) := rfl

/-- Positivity of `etaRatio` under standard domain and parameter assumptions. -/
theorem etaRatio_pos {xL xR yL yR γ₁ γ₂ : ℝ} (hx : xL < xR) (hy : yL < yR)
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (N : ℕ) :
    0 < etaRatio xL xR yL yR γ₁ γ₂ N := by
  rw [etaRatio_apply]
  have hσ₁ : 0 < rieszDiffusionCoeff γ₁ := rieszDiffusionCoeff_pos hγ₁
  have hσ₂ : 0 < rieszDiffusionCoeff γ₂ := rieszDiffusionCoeff_pos hγ₂
  have hdx : 0 < gridStepX xL xR N ^ γ₁ := Real.rpow_pos_of_pos (gridStepX_pos hx N) γ₁
  have hdy : 0 < gridStepY yL yR N ^ γ₂ := Real.rpow_pos_of_pos (gridStepY_pos hy N) γ₂
  positivity

/-- For $0 < T$ and $0 < M$, the ratio $\eta_2 / \eta_1$ simplifies to `etaRatio`. -/
theorem etaY_div_etaX_eq {xL xR yL yR T γ₁ γ₂ : ℝ} (hx : xL < xR) (hy : yL < yR)
    (hT : 0 < T) (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2)
    (N : ℕ) {M : ℕ} (hM : 0 < M) :
    etaY yL yR T γ₂ N M / etaX xL xR T γ₁ N M = etaRatio xL xR yL yR γ₁ γ₂ N := by
  rw [etaY_apply, etaX_apply, etaRatio_apply]
  have hσ₁ : rieszDiffusionCoeff γ₁ ≠ 0 := (rieszDiffusionCoeff_pos hγ₁).ne'
  have hσ₂ : rieszDiffusionCoeff γ₂ ≠ 0 := (rieszDiffusionCoeff_pos hγ₂).ne'
  have hdx : gridStepX xL xR N ^ γ₁ ≠ 0 := (Real.rpow_pos_of_pos (gridStepX_pos hx N) γ₁).ne'
  have hdy : gridStepY yL yR N ^ γ₂ ≠ 0 := (Real.rpow_pos_of_pos (gridStepY_pos hy N) γ₂).ne'
  have hdt : gridStepT T M ≠ 0 := (gridStepT_pos hT hM).ne'
  field_simp [hσ₁, hσ₂, hdx, hdy, hdt]

/-- Unscaled implicit finite-difference system matrix
$D^{(m)} + \eta_1 (I_N \otimes T_N^{\gamma_1}) + \eta_2 (T_N^{\gamma_2} \otimes I_N)$. -/
noncomputable def systemMatrixUnscaled (N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ)
    (dVec : Fin N × Fin N → ℝ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.diagonal dVec +
    η₁ • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁) +
    η₂ • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))

/-- Definitional unfolding of `systemMatrixUnscaled`. -/
theorem systemMatrixUnscaled_def (N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ) (dVec : Fin N × Fin N → ℝ) :
    systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec =
      Matrix.diagonal dVec +
        η₁ • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁) +
        η₂ • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := rfl

@[simp, grind =]
theorem systemMatrixUnscaled_apply (N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ) (dVec : Fin N × Fin N → ℝ)
    (p q : Fin N × Fin N) :
    systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec p q =
      (Matrix.diagonal dVec +
        η₁ • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁) +
        η₂ • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) p q := rfl

/-- Normalized implicit finite-difference system matrix
$A_N^{(m)} = \frac{1}{\eta_1} D^{(m)} + (I_N \otimes T_N^{\gamma_1}) +
\frac{\eta_2}{\eta_1} (T_N^{\gamma_2} \otimes I_N)$. -/
noncomputable def systemMatrix (N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ) (dVec : Fin N × Fin N → ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  (1 / η₁) • Matrix.diagonal dVec +
    ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁) +
    (η₂ / η₁) • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))

/-- Definitional unfolding of `systemMatrix`. -/
theorem systemMatrix_def (N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ) (dVec : Fin N × Fin N → ℝ) :
    systemMatrix N γ₁ γ₂ η₁ η₂ dVec =
      (1 / η₁) • Matrix.diagonal dVec +
        ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁) +
        (η₂ / η₁) • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := rfl

@[simp, grind =]
theorem systemMatrix_apply (N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ) (dVec : Fin N × Fin N → ℝ)
    (p q : Fin N × Fin N) :
    systemMatrix N γ₁ γ₂ η₁ η₂ dVec p q =
      ((1 / η₁) • Matrix.diagonal dVec +
        ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁) +
        (η₂ / η₁) • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) p q := rfl

/-- Normalized implicit finite-difference right-hand side vector
$\mathbf{b}^{(m)} = \frac{\Delta t}{\eta_1} \mathbf{f}^{(m)} +
\frac{1}{\eta_1} D^{(m)} \mathbf{u}^{(m-1)}$. -/
noncomputable def systemRhs {N : ℕ} (η₁ dt : ℝ) (fVec uPrev dVec : Fin N × Fin N → ℝ) :
    Fin N × Fin N → ℝ :=
  (dt / η₁) • fVec + (1 / η₁) • (dVec * uPrev)

/-- Definitional unfolding of `systemRhs`. -/
theorem systemRhs_def {N : ℕ} (η₁ dt : ℝ) (fVec uPrev dVec : Fin N × Fin N → ℝ) :
    systemRhs η₁ dt fVec uPrev dVec =
      (dt / η₁) • fVec + (1 / η₁) • (dVec * uPrev) := rfl

@[simp, grind =]
theorem systemRhs_apply {N : ℕ} (η₁ dt : ℝ) (fVec uPrev dVec : Fin N × Fin N → ℝ)
    (p : Fin N × Fin N) :
    systemRhs η₁ dt fVec uPrev dVec p =
      (dt / η₁) * fVec p + (1 / η₁) * (dVec p * uPrev p) := by
  simp [systemRhs_def]

/-- Zero-diffusion BTTB system matrix
$A_N = (I_N \otimes T_N^{\gamma_1}) + \frac{\eta_2}{\eta_1} (T_N^{\gamma_2} \otimes I_N)$. -/
noncomputable def zeroDiffusionMatrix (N : ℕ) (γ₁ γ₂ η_ratio : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁ +
    η_ratio • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))

/-- Definitional unfolding of `zeroDiffusionMatrix`. -/
theorem zeroDiffusionMatrix_def (N : ℕ) (γ₁ γ₂ η_ratio : ℝ) :
    zeroDiffusionMatrix N γ₁ γ₂ η_ratio =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁ +
        η_ratio • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := rfl

@[simp, grind =]
theorem zeroDiffusionMatrix_apply (N : ℕ) (γ₁ γ₂ η_ratio : ℝ) (p q : Fin N × Fin N) :
    zeroDiffusionMatrix N γ₁ γ₂ η_ratio p q =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁ +
        η_ratio • (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) p q := rfl

/-- Decomposition of $A_N^{(m)}$ as $A_N + \frac{1}{\eta_1} D^{(m)}$. -/
theorem systemMatrix_eq_zeroDiffusionMatrix_add_diag (N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ)
    (dVec : Fin N × Fin N → ℝ) :
    systemMatrix N γ₁ γ₂ η₁ η₂ dVec =
      zeroDiffusionMatrix N γ₁ γ₂ (η₂ / η₁) + (1 / η₁) • Matrix.diagonal dVec := by
  simp only [systemMatrix_def, zeroDiffusionMatrix_def]
  abel

/-- Equivalence between the unscaled and normalized implicit finite-difference linear systems
when $\eta_1 \neq 0$. -/
theorem systemMatrixUnscaled_mulVec_eq_iff {N : ℕ} {γ₁ γ₂ η₁ η₂ dt : ℝ} (hη₁ : η₁ ≠ 0)
    (dVec fVec uPrev u : Fin N × Fin N → ℝ) :
    systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = dt • fVec + dVec * uPrev ↔
      systemMatrix N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = systemRhs η₁ dt fVec uPrev dVec := by
  have hmat : systemMatrix N γ₁ γ₂ η₁ η₂ dVec =
      (1 / η₁) • systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec := by
    simp only [systemMatrix_def, systemMatrixUnscaled_def, smul_add, smul_smul]
    rw [one_div_mul_cancel hη₁, one_smul, show (1 / η₁) * η₂ = η₂ / η₁ by ring]
  have hrhs : systemRhs η₁ dt fVec uPrev dVec = (1 / η₁) • (dt • fVec + dVec * uPrev) := by
    simp only [systemRhs_def, smul_add, smul_smul, show (1 / η₁) * dt = dt / η₁ by ring]
  rw [hmat, hrhs, Matrix.smul_mulVec]
  exact (smul_right_inj (one_div_ne_zero hη₁)).symm

/-- The zero-diffusion matrix $A_N$ is symmetric. -/
theorem isSymm_zeroDiffusionMatrix (N : ℕ) (γ₁ γ₂ η_ratio : ℝ) :
    (zeroDiffusionMatrix N γ₁ γ₂ η_ratio).IsSymm := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.transpose_apply, zeroDiffusionMatrix_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  rw [(isSymm_grunwaldMatrix N γ₁).apply j₁ j₂, (isSymm_grunwaldMatrix N γ₂).apply i₁ i₂]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj, Ne.symm]

/-- The implicit system matrix $A_N^{(m)}$ is symmetric. -/
theorem isSymm_systemMatrix (N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ) (dVec : Fin N × Fin N → ℝ) :
    (systemMatrix N γ₁ γ₂ η₁ η₂ dVec).IsSymm := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.transpose_apply, systemMatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [(isSymm_grunwaldMatrix N γ₁).apply j₁ j₂, (isSymm_grunwaldMatrix N γ₂).apply i₁ i₂]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj, Ne.symm]

/-- Every diagonal entry of $A_N$ equals $2\gamma_1 + \frac{\eta_2}{\eta_1}(2\gamma_2)$. -/
@[grind =]
theorem zeroDiffusionMatrix_diag_eq (N : ℕ) (γ₁ γ₂ η_ratio : ℝ) (p : Fin N × Fin N) :
    zeroDiffusionMatrix N γ₁ γ₂ η_ratio p p = 2 * γ₁ + η_ratio * (2 * γ₂) := by
  rcases p with ⟨i, j⟩
  simp

/-- For $\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} > 0$, the zero-diffusion
matrix $A_N$ is strictly diagonally dominant. -/
theorem zeroDiffusionMatrix_strictDiagDominant {N : ℕ} {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio)
    (p : Fin N × Fin N) :
    ∑ q ∈ Finset.univ.erase p, |zeroDiffusionMatrix N γ₁ γ₂ η_ratio p q| <
      zeroDiffusionMatrix N γ₁ γ₂ η_ratio p p := by
  rcases p with ⟨i, j⟩
  set T₁ := grunwaldMatrix N γ₁
  set T₂ := grunwaldMatrix N γ₂
  have hsum_all : (∑ q : Fin N × Fin N, |zeroDiffusionMatrix N γ₁ γ₂ η_ratio (i, j) q|) =
      |zeroDiffusionMatrix N γ₁ γ₂ η_ratio (i, j) (i, j)| +
        (∑ j' ∈ Finset.univ.erase j, |T₁ j j'|) +
        η_ratio * (∑ i' ∈ Finset.univ.erase i, |T₂ i i'|) := by
    rw [Fintype.sum_prod_type]
    have hrow_eq : ∀ i' : Fin N,
        (∑ j' : Fin N, |zeroDiffusionMatrix N γ₁ γ₂ η_ratio (i, j) (i', j')|) =
          if i' = i then
            |zeroDiffusionMatrix N γ₁ γ₂ η_ratio (i, j) (i, j)| +
              ∑ j' ∈ Finset.univ.erase j, |T₁ j j'|
          else η_ratio * |T₂ i i'| := by
      intro i'
      rcases eq_or_ne i' i with rfl | hi'
      · rw [ite_eq_left rfl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun j' hj' ↦ ?_)
        have hj'ne : j' ≠ j := Finset.ne_of_mem_erase hj'
        simp [Matrix.one_apply_ne hj'ne.symm, T₁]
      · rw [ite_eq_right hi', Finset.sum_eq_single j]
        · have hent : zeroDiffusionMatrix N γ₁ γ₂ η_ratio (i, j) (i', j) = η_ratio * T₂ i i' := by
            simp [Matrix.one_apply_ne hi'.symm, T₂]
          rw [hent, abs_mul, abs_of_pos hη]
        · intro j' _ hj'ne
          simp [Matrix.one_apply_ne hi'.symm, Matrix.one_apply_ne hj'ne.symm]
        · intro hm
          exact absurd (Finset.mem_univ j) hm
    rw [Finset.sum_congr rfl fun i' _ ↦ hrow_eq i',
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
    have hcol : (∑ i' ∈ Finset.univ.erase i,
          if i' = i then |zeroDiffusionMatrix N γ₁ γ₂ η_ratio (i, j) (i, j)| +
            ∑ j' ∈ Finset.univ.erase j, |T₁ j j'| else η_ratio * |T₂ i i'|) =
        η_ratio * ∑ i' ∈ Finset.univ.erase i, |T₂ i i'| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hi')]
    exact congrArg (_ + ·) hcol
  have herase : (∑ q ∈ Finset.univ.erase (i, j),
        |zeroDiffusionMatrix N γ₁ γ₂ η_ratio (i, j) q|) =
      (∑ j' ∈ Finset.univ.erase j, |T₁ j j'|) +
        η_ratio * (∑ i' ∈ Finset.univ.erase i, |T₂ i i'|) := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun q ↦ |zeroDiffusionMatrix N γ₁ γ₂ η_ratio (i, j) q|) (Finset.mem_univ (i, j))
    linarith
  have hdom₁ := grunwaldMatrix_strictDiagDominant hγ₁ j
  have hdom₂ := grunwaldMatrix_strictDiagDominant hγ₂ i
  rw [grunwaldMatrix_diag_eq] at hdom₁ hdom₂
  rw [herase, zeroDiffusionMatrix_diag_eq]
  nlinarith

/-- For $\gamma_1, \gamma_2 \in (1, 2)$ and $\eta_{\mathrm{ratio}} > 0$, the zero-diffusion
matrix $A_N$ is symmetric positive definite. -/
theorem posDef_zeroDiffusionMatrix (N : ℕ) {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    (zeroDiffusionMatrix N γ₁ γ₂ η_ratio).PosDef :=
  posDef_of_isSymm_strictDiagDominant (isSymm_zeroDiffusionMatrix N γ₁ γ₂ η_ratio)
    (zeroDiffusionMatrix_strictDiagDominant hγ₁ hγ₂ hη)

/-- For $\gamma_1, \gamma_2 \in (1, 2)$, $\eta_1, \eta_2 > 0$, and nonnegative diffusion entries
$d_{i,j} \ge 0$, the implicit system matrix $A_N^{(m)}$ is symmetric positive definite. -/
theorem posDef_systemMatrix (N : ℕ) {γ₁ γ₂ η₁ η₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    {dVec : Fin N × Fin N → ℝ} (hd : ∀ i, 0 ≤ dVec i) :
    (systemMatrix N γ₁ γ₂ η₁ η₂ dVec).PosDef := by
  rw [systemMatrix_eq_zeroDiffusionMatrix_add_diag]
  have hdiag_psd : ((1 / η₁) • Matrix.diagonal dVec).PosSemidef := by
    have hsymm : ((1 / η₁) • Matrix.diagonal dVec).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.diagonal_transpose]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have h1 : 0 ≤ (1 / η₁) * dVec i := mul_nonneg (one_div_nonneg.mpr hη₁.le) (hd i)
    nlinarith [sq_nonneg (x i)]
  exact (posDef_zeroDiffusionMatrix N hγ₁ hγ₂ (div_pos hη₂ hη₁)).add_posSemidef hdiag_psd

/-- The zero-diffusion matrix $A_N$ is a block-Toeplitz-with-Toeplitz-blocks (BTTB) matrix. -/
theorem isBlockToeplitz_zeroDiffusionMatrix (N : ℕ) (γ₁ γ₂ η_ratio : ℝ) :
    Matrix.IsBlockToeplitz (zeroDiffusionMatrix N γ₁ γ₂ η_ratio) := by
  rw [zeroDiffusionMatrix_def]
  refine (Matrix.isBlockToeplitz_one_kronecker (grunwaldMatrix N γ₁)).add ?_
  refine Matrix.IsBlockToeplitz.smul η_ratio ?_
  intro i₁ j₁ i₂ j₂ a c heq
  simp only [Matrix.kronecker_apply]
  have hT : grunwaldMatrix N γ₂ i₁ j₁ = grunwaldMatrix N γ₂ i₂ j₂ := by
    simp only [grunwaldMatrix_apply]
    have hdiag : i₁ = j₁ ↔ i₂ = j₂ := by simp only [Fin.ext_iff]; omega
    have hadj : (i₁.1 + 1 = j₁.1 ∨ j₁.1 + 1 = i₁.1) ↔
        (i₂.1 + 1 = j₂.1 ∨ j₂.1 + 1 = i₂.1) := by omega
    have hlt : i₁.1 < j₁.1 ↔ i₂.1 < j₂.1 := by omega
    by_cases h1 : i₁ = j₁
    · rw [ite_eq_left h1, ite_eq_left (hdiag.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hdiag.mpr h))]
      by_cases h2 : i₁.1 + 1 = j₁.1 ∨ j₁.1 + 1 = i₁.1
      · rw [ite_eq_left h2, ite_eq_left (hadj.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hadj.mpr h))]
        by_cases h3 : i₁.1 < j₁.1
        · rw [ite_eq_left h3, ite_eq_left (hlt.mp h3),
            show j₁.1 - i₁.1 + 1 = j₂.1 - i₂.1 + 1 by omega]
        · rw [ite_eq_right h3, ite_eq_right (fun h ↦ h3 (hlt.mpr h)),
            show i₁.1 - j₁.1 + 1 = i₂.1 - j₂.1 + 1 by omega]
  rw [hT]

end DiscreteOperatorsAndSystems

end Papers.arxiv_2610_27017

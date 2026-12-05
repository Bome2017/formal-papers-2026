module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12915.CellCenterAcoustic
public import Papers.arxiv_2605_12915.VertexAcoustic
public import Papers.arxiv_2605_12915.VerticalEdgeStencil

import Mathlib.Tactic.Module

/-!
# Transported Acoustic-Increment Scheme, Conservative Coupling, and Bubble Localization

Formalization of the Roe--Barsukow with Transported Acoustic Increments (RB-TAI) scheme,
cellwise $Q_2$ increment reconstruction, thermodynamic footpoint tie, conservative space-time
Simpson coupling, and interior $Q_2$ bubble localization from Section 4 (Eq.
`\label{eq:transported-update}`, L760–1036) of Duraisamy (`arXiv:2605.12915v1`):

1. **Cellwise $Q_2$ increment reconstruction, thermodynamic footpoint tie, and coupled RB-TAI step**
   (Sec. 4 L770–1036):
   `vertexInc`, `vertEdgeInc`, `horizEdgeInc`, `centerAcousticInc`, `localIncrementNodes`,
   `cellIncrementReconstruct` (with $C^0$ inter-element continuity), `thermoTiedIncrement`,
   `rbtaiPointUpdate`, `vertEdgeAcousticUpdate`, `horizEdgeAcousticUpdate`,
   `gridVertEdgeAcoustic`, `gridHorizEdgeAcoustic`,
   `gridVertexAcoustic_eq_gridVertEdgeAcoustic_y_indep`,
   `globalPrimReconstruct`, `globalIncrementReconstruct`, `rbtaiPointAt`, `rbtaiStageField`,
   `rbtaiCellAvgStep`, and the self-contained coupled operator `rbtaiActiveFluxStep` (wiring
   `gridVertexAcoustic`, `gridVertEdgeAcoustic`, `gridHorizEdgeAcoustic`, and `centerAcousticInc`),
   proving exact discrete conservation, uniform-state preservation, and exact agreement on the
   piecewise-$Q_2$ $|x|$ witness `absXTestField`.
2. **Interior $Q_2$ bubble localization and third-order / hyperbolic $O(h^4)$ increment accuracy**
   (Sec. 4 L985–1024):
   `cellIncrementReconstruct_center_perturb`, boundary invisibility, cell-center maximality,
   third-order $O(\Delta x^3 + \Delta y^3)$ accuracy `norm_sub_cellIncrementReconstruct_le`,
   hyperbolic $O(h^4)$ accuracy `norm_sub_cellIncrementReconstruct_hyperbolic_le`, and Lipschitz
   stability of `thermoTiedIncrement`.

## Main declarations

* `Papers.arxiv_2605_12915.centerAcousticInc`, `Papers.arxiv_2605_12915.localIncrementNodes`,
  `Papers.arxiv_2605_12915.cellIncrementReconstruct`
* `Papers.arxiv_2605_12915.thermoTiedIncrement`,
  `Papers.arxiv_2605_12915.thermoTiedIncrement_preserves_invariant`,
  `Papers.arxiv_2605_12915.untied_increment_thermo_defect`,
  `Papers.arxiv_2605_12915.rbtaiPointUpdate`
* `Papers.arxiv_2605_12915.vertEdgeAcousticUpdate`,
  `Papers.arxiv_2605_12915.horizEdgeAcousticUpdate`,
  `Papers.arxiv_2605_12915.gridVertEdgeAcoustic`,
  `Papers.arxiv_2605_12915.gridHorizEdgeAcoustic`,
  `Papers.arxiv_2605_12915.gridVertexAcoustic_eq_gridVertEdgeAcoustic_y_indep`
* `Papers.arxiv_2605_12915.globalPrimReconstruct`,
  `Papers.arxiv_2605_12915.globalIncrementReconstruct`, `Papers.arxiv_2605_12915.rbtaiPointAt`,
  `Papers.arxiv_2605_12915.rbtaiStageField`, `Papers.arxiv_2605_12915.rbtaiCellAvgStep`,
  `Papers.arxiv_2605_12915.rbtaiActiveFluxStep`
* `Papers.arxiv_2605_12915.sum_rbtaiCellAvgStep`,
  `Papers.arxiv_2605_12915.sum_rbtaiActiveFluxStep_cellAvg`,
  `Papers.arxiv_2605_12915.rbtaiActiveFluxStep_uniform`,
  `Papers.arxiv_2605_12915.absXTestField`,
  `Papers.arxiv_2605_12915.rbtaiActiveFluxStep_abs_x_witness`
* `Papers.arxiv_2605_12915.cellIncrementReconstruct_center_perturb`,
  `Papers.arxiv_2605_12915.cellIncrementReconstruct_center_perturb_boundary`,
  `Papers.arxiv_2605_12915.cellIncrementReconstruct_center_perturb_origin_and_le`,
  `Papers.arxiv_2605_12915.norm_sub_cellIncrementReconstruct_le`,
  `Papers.arxiv_2605_12915.norm_sub_cellIncrementReconstruct_hyperbolic_le`

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 4 (`\label{sec:transported}`, L760–1036)

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12915

open AcousticWave FiniteElement NumericalAnalysis NumericalAnalysis.FiniteVolume Set
open scoped ContDiff Matrix

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> decide
private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> decide

/-! ### 1. Cellwise $Q_2$ Increment Reconstruction, Thermodynamic Tie, and RB-TAI Step -/

section IncrementReconstructAndScheme

/-- Vertex acoustic increment $\Delta^V_{i,j} = \bm W^{V,\mathrm{ac}}_{i,j} - \bm W^V_{i,j}$
(Sec. 4, L839--841). -/
def vertexInc {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (vertexAc : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  vertexAc i j - Z.vertex i j
/-- Definitional equation for `vertexInc`. -/
theorem vertexInc_def {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (vertexAc : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (i : ZMod Nx) (j : ZMod Ny) :
    vertexInc Z vertexAc i j = vertexAc i j - Z.vertex i j := by rfl
@[simp, grind =] theorem vertexInc_self {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : vertexInc Z Z.vertex i j = 0 := sub_self _

/-- Vertical-edge midpoint acoustic increment
$\Delta^{E_v}_{i,j} = \bm W^{E_v,\mathrm{ac}}_{i,j} - \bm W^{E_v}_{i,j}$ (Sec. 4, L843--845). -/
def vertEdgeInc {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (vertEdgeAc : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  vertEdgeAc i j - Z.vertEdge i j
/-- Definitional equation for `vertEdgeInc`. -/
theorem vertEdgeInc_def {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (vertEdgeAc : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (i : ZMod Nx) (j : ZMod Ny) :
    vertEdgeInc Z vertEdgeAc i j = vertEdgeAc i j - Z.vertEdge i j := by rfl
@[simp, grind =] theorem vertEdgeInc_self {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : vertEdgeInc Z Z.vertEdge i j = 0 := sub_self _

/-- Horizontal-edge midpoint acoustic increment
$\Delta^{E_h}_{i,j} = \bm W^{E_h,\mathrm{ac}}_{i,j} - \bm W^{E_h}_{i,j}$ (Sec. 4, L847--849). -/
def horizEdgeInc {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (horizEdgeAc : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  horizEdgeAc i j - Z.horizEdge i j
/-- Definitional equation for `horizEdgeInc`. -/
theorem horizEdgeInc_def {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (horizEdgeAc : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (i : ZMod Nx) (j : ZMod Ny) :
    horizEdgeInc Z horizEdgeAc i j = horizEdgeAc i j - Z.horizEdge i j := by rfl
@[simp, grind =] theorem horizEdgeInc_self {Nx Ny : ℕ} (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : horizEdgeInc Z Z.horizEdge i j = 0 := sub_self _

/-- Locally frozen cell-center acoustic increment $\Delta^C_{i,j} =
\bm W^{C,\mathrm{ac}}_{i,j}(\tau) - \bm W^C_{i,j}$ on cell $C_{i,j}$, freezing $\rho_0 =
\rho^C_{i,j}$ and $c_0 = c^C_{i,j}$ at `recoveredCenterPrim γ Z i j` (Sec. 4, L906--918). -/
def centerAcousticInc {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  let Wc := recoveredCenterPrim γ Z i j
  let c₀ := soundSpeed2D γ Wc
  cellCenterAcousticUpdate (Wc 0) c₀ h (c₀ * τ / h) (localPrimNodes γ Z i j) - Wc

/-- Definitional equation for `centerAcousticInc`. -/
theorem centerAcousticInc_def {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    centerAcousticInc γ h τ Z i j =
      let Wc := recoveredCenterPrim γ Z i j
      let c₀ := soundSpeed2D γ Wc
      cellCenterAcousticUpdate (Wc 0) c₀ h (c₀ * τ / h) (localPrimNodes γ Z i j) - Wc := by rfl

/-- Density-pressure invariant tie of `centerAcousticInc` at the cell-center sound speed. -/
theorem centerAcousticInc_zero_eq {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    centerAcousticInc γ h τ Z i j 0 =
      centerAcousticInc γ h τ Z i j 3 / soundSpeed2D γ (recoveredCenterPrim γ Z i j) ^ 2 := by
  rw [centerAcousticInc_def]; dsimp only
  simpa only [localPrimNodes_one_one] using
    cellCenterAcousticUpdate_sub_zero (recoveredCenterPrim γ Z i j 0)
      (soundSpeed2D γ (recoveredCenterPrim γ Z i j)) h
      (soundSpeed2D γ (recoveredCenterPrim γ Z i j) * τ / h) (localPrimNodes γ Z i j)

/-- On `uniformActiveFluxField2D Nx Ny γ W₀` for any physical state `W₀`, `centerAcousticInc`
vanishes identically (Sec. 4, L1025--1030). -/
@[simp]
theorem centerAcousticInc_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hW₀ : IsPhysicalPrim2D γ W₀) (h τ : ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    centerAcousticInc γ h τ (uniformActiveFluxField2D Nx Ny γ W₀) i j = 0 := by
  rcases (isPhysicalPrim2D_iff γ W₀).mp hW₀ with ⟨hγ, hρ, _⟩
  rw [centerAcousticInc_def]; dsimp only
  rw [recoveredCenterPrim_uniform Nx Ny hγ.ne' hρ.ne' i j,
    localPrimNodes_uniform Nx Ny hγ.ne' hρ.ne' i j,
    cellCenterAcousticUpdate_const hρ.ne' (soundSpeed2D_pos hW₀).ne', sub_self]

/-- Nine-node cell acoustic increment array on cell $C_{i,j}$ combining the eight shared boundary
increments $(\Delta^V, \Delta^{E_v}, \Delta^{E_h})$ with $\Delta^C_{i,j}$ (Sec. 4, L947--970). -/
def localIncrementNodes {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (a b : Fin 3) : Fin 4 → ℝ :=
  match a, b with
  | 0, 0 => ΔV i j | 2, 0 => ΔV (i + 1) j
  | 0, 2 => ΔV i (j + 1) | 2, 2 => ΔV (i + 1) (j + 1)
  | 1, 0 => ΔEh i j | 1, 2 => ΔEh i (j + 1)
  | 0, 1 => ΔEv i j | 2, 1 => ΔEv (i + 1) j
  | 1, 1 => ΔC i j

/-- Definitional equation for `localIncrementNodes`. -/
theorem localIncrementNodes_def {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (a b : Fin 3) :
    localIncrementNodes ΔV ΔEv ΔEh ΔC i j a b = match a, b with
      | 0, 0 => ΔV i j | 2, 0 => ΔV (i + 1) j
      | 0, 2 => ΔV i (j + 1) | 2, 2 => ΔV (i + 1) (j + 1)
      | 1, 0 => ΔEh i j | 1, 2 => ΔEh i (j + 1)
      | 0, 1 => ΔEv i j | 2, 1 => ΔEv (i + 1) j
      | 1, 1 => ΔC i j := by rfl

@[simp, grind =] theorem localIncrementNodes_one_one {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (i : ZMod Nx) (j : ZMod Ny) :
    localIncrementNodes ΔV ΔEv ΔEh ΔC i j 1 1 = ΔC i j := by rfl

@[simp] theorem localIncrementNodes_zero {Nx Ny : ℕ} (i : ZMod Nx) (j : ZMod Ny) :
    localIncrementNodes (0 : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) 0 0 0 i j = 0 := by
  ext a b k
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;> rfl

/-- Shared nodal increments along the vertical interface $x_{i+1}$. -/
theorem localIncrementNodes_match_vertical {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (b : Fin 3) :
    localIncrementNodes ΔV ΔEv ΔEh ΔC i j 2 b =
      localIncrementNodes ΔV ΔEv ΔEh ΔC (i + 1) j 0 b := by
  rcases fin3_cases b with rfl | rfl | rfl <;> rfl

/-- Shared nodal increments along the horizontal interface $y_{j+1}$. -/
theorem localIncrementNodes_match_horizontal {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (a : Fin 3) :
    localIncrementNodes ΔV ΔEv ΔEh ΔC i j a 2 =
      localIncrementNodes ΔV ΔEv ΔEh ΔC i (j + 1) a 0 := by
  rcases fin3_cases a with rfl | rfl | rfl <;> rfl

/-- Cellwise tensor-product biquadratic ($Q_2$) reconstruction $R_\Delta|_{C_{i,j}}(\xi, \eta)$
of the acoustic increment field (`main.tex` Sec. 4, L947--970). -/
def cellIncrementReconstruct {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (ξ η : ℝ) : Fin 4 → ℝ :=
  q2Reconstruct (localIncrementNodes ΔV ΔEv ΔEh ΔC i j) ξ η

/-- Definitional equation for `cellIncrementReconstruct`. -/
theorem cellIncrementReconstruct_def {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (ξ η : ℝ) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j ξ η =
      q2Reconstruct (localIncrementNodes ΔV ΔEv ΔEh ΔC i j) ξ η := by rfl

/-- Explicit nine-term Lagrange expansion matching `main.tex` L947--970 term-for-term. -/
theorem cellIncrementReconstruct_eq_nine {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (ξ η : ℝ) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j ξ η =
      (lagrangeQuadBasis 0 ξ * lagrangeQuadBasis 0 η) • ΔV i j +
      (lagrangeQuadBasis 1 ξ * lagrangeQuadBasis 0 η) • ΔEh i j +
      (lagrangeQuadBasis 2 ξ * lagrangeQuadBasis 0 η) • ΔV (i + 1) j +
      (lagrangeQuadBasis 0 ξ * lagrangeQuadBasis 1 η) • ΔEv i j +
      (lagrangeQuadBasis 1 ξ * lagrangeQuadBasis 1 η) • ΔC i j +
      (lagrangeQuadBasis 2 ξ * lagrangeQuadBasis 1 η) • ΔEv (i + 1) j +
      (lagrangeQuadBasis 0 ξ * lagrangeQuadBasis 2 η) • ΔV i (j + 1) +
      (lagrangeQuadBasis 1 ξ * lagrangeQuadBasis 2 η) • ΔEh i (j + 1) +
      (lagrangeQuadBasis 2 ξ * lagrangeQuadBasis 2 η) • ΔV (i + 1) (j + 1) := by
  rw [cellIncrementReconstruct_def, q2Reconstruct_def]
  simp only [Fin.sum_univ_three, localIncrementNodes_def]; abel

@[simp, grind =] theorem cellIncrementReconstruct_nodeRef {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (a b : Fin 3) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j (nodeRef a) (nodeRef b) =
      localIncrementNodes ΔV ΔEv ΔEh ΔC i j a b := by
  rw [cellIncrementReconstruct_def, q2Reconstruct_nodeRef]

@[simp] theorem cellIncrementReconstruct_zero {Nx Ny : ℕ} (i : ZMod Nx) (j : ZMod Ny) (ξ η : ℝ) :
    cellIncrementReconstruct (0 : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) 0 0 0 i j ξ η = 0 := by
  rw [cellIncrementReconstruct_def, localIncrementNodes_zero, q2Reconstruct_zero]

/-- **Global inter-element $C^0$ continuity** across vertical cell interfaces (`ξ = ±1`). -/
theorem cellIncrementReconstruct_match_vertical {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (η : ℝ) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j 1 η =
      cellIncrementReconstruct ΔV ΔEv ΔEh ΔC (i + 1) j (-1) η :=
  q2Reconstruct_match_vertical_edge (localIncrementNodes_match_vertical ΔV ΔEv ΔEh ΔC i j) η

/-- **Global inter-element $C^0$ continuity** across horizontal cell interfaces (`η = ±1`). -/
theorem cellIncrementReconstruct_match_horizontal {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (ξ : ℝ) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j ξ 1 =
      cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i (j + 1) ξ (-1) :=
  q2Reconstruct_match_horizontal_edge (localIncrementNodes_match_horizontal ΔV ΔEv ΔEh ΔC i j) ξ

/-- Thermodynamically tied acoustic increment $(\Delta p / c_{P_f}^2, \Delta u, \Delta v,
\Delta p)^T$ at a convective footpoint (`main.tex` Sec. 4, L798--816). -/
def thermoTiedIncrement (cFootSq : ℝ) (ΔW : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![ΔW 3 / cFootSq, ΔW 1, ΔW 2, ΔW 3]

/-- Definitional equation for `thermoTiedIncrement`. -/
theorem thermoTiedIncrement_def (cFootSq : ℝ) (ΔW : Fin 4 → ℝ) :
    thermoTiedIncrement cFootSq ΔW = ![ΔW 3 / cFootSq, ΔW 1, ΔW 2, ΔW 3] := by rfl
@[simp, grind =] theorem thermoTiedIncrement_zero_comp (cFootSq : ℝ) (ΔW : Fin 4 → ℝ) :
    thermoTiedIncrement cFootSq ΔW 0 = ΔW 3 / cFootSq := by rfl
@[simp, grind =] theorem thermoTiedIncrement_one_comp (cFootSq : ℝ) (ΔW : Fin 4 → ℝ) :
    thermoTiedIncrement cFootSq ΔW 1 = ΔW 1 := by rfl
@[simp, grind =] theorem thermoTiedIncrement_two_comp (cFootSq : ℝ) (ΔW : Fin 4 → ℝ) :
    thermoTiedIncrement cFootSq ΔW 2 = ΔW 2 := by rfl
@[simp, grind =] theorem thermoTiedIncrement_three_comp (cFootSq : ℝ) (ΔW : Fin 4 → ℝ) :
    thermoTiedIncrement cFootSq ΔW 3 = ΔW 3 := by rfl
@[simp] theorem thermoTiedIncrement_zero_vec (cFootSq : ℝ) :
    thermoTiedIncrement cFootSq 0 = 0 := by
  ext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp

/-- **Exact local thermodynamic invariant preservation at the convective foot** (Sec. 4,
L798--816): for `cFootSq ≠ 0`, adding `thermoTiedIncrement cFootSq ΔW` preserves
`W 0 * cFootSq - W 3` identically. -/
theorem thermoTiedIncrement_preserves_invariant {cFootSq : ℝ} (hc : cFootSq ≠ 0)
    (Wfoot ΔW : Fin 4 → ℝ) :
    (Wfoot + thermoTiedIncrement cFootSq ΔW) 0 * cFootSq -
        (Wfoot + thermoTiedIncrement cFootSq ΔW) 3 =
      Wfoot 0 * cFootSq - Wfoot 3 := by
  simp only [Pi.add_apply, thermoTiedIncrement_zero_comp, thermoTiedIncrement_three_comp]
  field_simp [hc]; ring

/-- **Spurious thermodynamic error of an untied increment** (Sec. 4, L798--805): adding raw `ΔW`
changes `W 0 * cFootSq - W 3` by `ΔW 0 * cFootSq - ΔW 3`, which is nonzero whenever
`ΔW 0 * cFootSq ≠ ΔW 3`. -/
theorem untied_increment_thermo_defect (cFootSq : ℝ) (Wfoot ΔW : Fin 4 → ℝ) :
    ((Wfoot + ΔW) 0 * cFootSq - (Wfoot + ΔW) 3) - (Wfoot 0 * cFootSq - Wfoot 3) =
      ΔW 0 * cFootSq - ΔW 3 ∧
    (ΔW 0 * cFootSq ≠ ΔW 3 →
      (Wfoot + ΔW) 0 * cFootSq - (Wfoot + ΔW) 3 ≠ Wfoot 0 * cFootSq - Wfoot 3) := by
  refine ⟨by simp only [Pi.add_apply]; ring, fun hne heq ↦ hne ?_⟩
  simp only [Pi.add_apply] at heq; linarith

/-- **Uniform-background consistency of `thermoTiedIncrement`** (Sec. 4, L800--816): when
`cFootSq = c₀ ^ 2` (`c₀ ≠ 0`) and all nine nodal increments on cell $C_{i,j}$ satisfy
$\Delta \rho = \Delta p / c_0^2$, `thermoTiedIncrement (c₀ ^ 2)` acts as the identity on
`cellIncrementReconstruct`. -/
theorem thermoTiedIncrement_cellIncrementReconstruct_eq {Nx Ny : ℕ} {c₀ : ℝ} (_hc : c₀ ≠ 0)
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (i : ZMod Nx) (j : ZMod Ny)
    (htie : ∀ a b : Fin 3,
      localIncrementNodes ΔV ΔEv ΔEh ΔC i j a b 0 =
        localIncrementNodes ΔV ΔEv ΔEh ΔC i j a b 3 / c₀ ^ 2)
    (ξ η : ℝ) :
    thermoTiedIncrement (c₀ ^ 2) (cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j ξ η) =
      cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j ξ η := by
  ext k; rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simp only [thermoTiedIncrement_zero_comp, cellIncrementReconstruct_def, q2Reconstruct_def,
      Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, htie]; ring
  · rfl
  · rfl
  · rfl

/-- Transported acoustic-increment (RB-TAI) point update (`\label{eq:transported-update}`,
Sec. 4, L771--816). -/
def rbtaiPointUpdate (Wadv : Fin 4 → ℝ) (cFootSq : ℝ) (ΔWfoot : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Wadv + thermoTiedIncrement cFootSq ΔWfoot
/-- Definitional equation for `rbtaiPointUpdate`. -/
theorem rbtaiPointUpdate_def (Wadv : Fin 4 → ℝ) (cFootSq : ℝ) (ΔWfoot : Fin 4 → ℝ) :
    rbtaiPointUpdate Wadv cFootSq ΔWfoot = Wadv + thermoTiedIncrement cFootSq ΔWfoot := by rfl
@[simp, grind =] theorem rbtaiPointUpdate_zero_inc (Wadv : Fin 4 → ℝ) (cFootSq : ℝ) :
    rbtaiPointUpdate Wadv cFootSq 0 = Wadv := by
  rw [rbtaiPointUpdate_def, thermoTiedIncrement_zero_vec, add_zero]

/-- Vertical-edge half-disk primitive acoustic point update combining `vertEdgeAcoustic{U,V,P,Rho}`
across left cell `Wleft` and right cell `Wright` (Appendix B, L2378--2388). -/
def vertEdgeAcousticUpdate (ρStar cStar ν : ℝ)
    (Wleft Wright : Fin 3 → Fin 3 → (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  let Zstar := ρStar * cStar
  let pAc := vertEdgeAcousticP ν Zstar (fun a b ↦ Wright a b 1) (fun a b ↦ Wright a b 2)
    (fun a b ↦ Wright a b 3) (fun a b ↦ Wleft a b 1) (fun a b ↦ Wleft a b 2) (fun a b ↦ Wleft a b 3)
  ![vertEdgeAcousticRho (Wright 0 1 0) (Wright 0 1 3) cStar pAc,
    vertEdgeAcousticU ν Zstar (fun a b ↦ Wright a b 1) (fun a b ↦ Wright a b 2)
      (fun a b ↦ Wright a b 3) (fun a b ↦ Wleft a b 1) (fun a b ↦ Wleft a b 2)
      (fun a b ↦ Wleft a b 3),
    vertEdgeAcousticV ν Zstar (fun a b ↦ Wright a b 1) (fun a b ↦ Wright a b 2)
      (fun a b ↦ Wright a b 3) (fun a b ↦ Wleft a b 1) (fun a b ↦ Wleft a b 2)
      (fun a b ↦ Wleft a b 3), pAc]

/-- Definitional equation for `vertEdgeAcousticUpdate`. -/
theorem vertEdgeAcousticUpdate_def (ρStar cStar ν : ℝ)
    (Wleft Wright : Fin 3 → Fin 3 → (Fin 4 → ℝ)) :
    vertEdgeAcousticUpdate ρStar cStar ν Wleft Wright =
      let Zstar := ρStar * cStar
      let pAc := vertEdgeAcousticP ν Zstar (fun a b ↦ Wright a b 1) (fun a b ↦ Wright a b 2)
        (fun a b ↦ Wright a b 3) (fun a b ↦ Wleft a b 1) (fun a b ↦ Wleft a b 2)
        (fun a b ↦ Wleft a b 3)
      ![vertEdgeAcousticRho (Wright 0 1 0) (Wright 0 1 3) cStar pAc,
        vertEdgeAcousticU ν Zstar (fun a b ↦ Wright a b 1) (fun a b ↦ Wright a b 2)
          (fun a b ↦ Wright a b 3) (fun a b ↦ Wleft a b 1) (fun a b ↦ Wleft a b 2)
          (fun a b ↦ Wleft a b 3),
        vertEdgeAcousticV ν Zstar (fun a b ↦ Wright a b 1) (fun a b ↦ Wright a b 2)
          (fun a b ↦ Wright a b 3) (fun a b ↦ Wleft a b 1) (fun a b ↦ Wleft a b 2)
          (fun a b ↦ Wleft a b 3), pAc] := by rfl

/-- Uniform-state preservation of `vertEdgeAcousticUpdate`. -/
@[simp] theorem vertEdgeAcousticUpdate_uniform (ρStar cStar ν : ℝ) (W₀ : Fin 4 → ℝ) :
    vertEdgeAcousticUpdate ρStar cStar ν (fun _ _ ↦ W₀) (fun _ _ ↦ W₀) = W₀ := by
  rw [vertEdgeAcousticUpdate_def]
  simp only [vertEdgeAcousticU_const, vertEdgeAcousticV_const, vertEdgeAcousticP_const,
    vertEdgeAcousticRho_const]
  ext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl

/-- Horizontal-edge half-disk primitive acoustic point update across bottom cell `Wbot` and top
cell `Wtop`, obtained from `vertEdgeAcoustic{U,V,P,Rho}` by swapping $(x, y) \leftrightarrow (y, x)$
and $(u, v) \leftrightarrow (v, u)$. -/
def horizEdgeAcousticUpdate (ρStar cStar ν : ℝ)
    (Wbot Wtop : Fin 3 → Fin 3 → (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  let Zstar := ρStar * cStar
  let pAc := vertEdgeAcousticP ν Zstar (fun a b ↦ Wtop b a 2) (fun a b ↦ Wtop b a 1)
    (fun a b ↦ Wtop b a 3) (fun a b ↦ Wbot b a 2) (fun a b ↦ Wbot b a 1) (fun a b ↦ Wbot b a 3)
  ![vertEdgeAcousticRho (Wtop 1 0 0) (Wtop 1 0 3) cStar pAc,
    vertEdgeAcousticV ν Zstar (fun a b ↦ Wtop b a 2) (fun a b ↦ Wtop b a 1)
      (fun a b ↦ Wtop b a 3) (fun a b ↦ Wbot b a 2) (fun a b ↦ Wbot b a 1) (fun a b ↦ Wbot b a 3),
    vertEdgeAcousticU ν Zstar (fun a b ↦ Wtop b a 2) (fun a b ↦ Wtop b a 1)
      (fun a b ↦ Wtop b a 3) (fun a b ↦ Wbot b a 2) (fun a b ↦ Wbot b a 1) (fun a b ↦ Wbot b a 3),
    pAc]

/-- Definitional equation for `horizEdgeAcousticUpdate`. -/
theorem horizEdgeAcousticUpdate_def (ρStar cStar ν : ℝ)
    (Wbot Wtop : Fin 3 → Fin 3 → (Fin 4 → ℝ)) :
    horizEdgeAcousticUpdate ρStar cStar ν Wbot Wtop =
      let Zstar := ρStar * cStar
      let pAc := vertEdgeAcousticP ν Zstar (fun a b ↦ Wtop b a 2) (fun a b ↦ Wtop b a 1)
        (fun a b ↦ Wtop b a 3) (fun a b ↦ Wbot b a 2) (fun a b ↦ Wbot b a 1)
        (fun a b ↦ Wbot b a 3)
      ![vertEdgeAcousticRho (Wtop 1 0 0) (Wtop 1 0 3) cStar pAc,
        vertEdgeAcousticV ν Zstar (fun a b ↦ Wtop b a 2) (fun a b ↦ Wtop b a 1)
          (fun a b ↦ Wtop b a 3) (fun a b ↦ Wbot b a 2) (fun a b ↦ Wbot b a 1)
          (fun a b ↦ Wbot b a 3),
        vertEdgeAcousticU ν Zstar (fun a b ↦ Wtop b a 2) (fun a b ↦ Wtop b a 1)
          (fun a b ↦ Wtop b a 3) (fun a b ↦ Wbot b a 2) (fun a b ↦ Wbot b a 1)
          (fun a b ↦ Wbot b a 3), pAc] := by rfl

/-- Uniform-state preservation of `horizEdgeAcousticUpdate`. -/
@[simp] theorem horizEdgeAcousticUpdate_uniform (ρStar cStar ν : ℝ) (W₀ : Fin 4 → ℝ) :
    horizEdgeAcousticUpdate ρStar cStar ν (fun _ _ ↦ W₀) (fun _ _ ↦ W₀) = W₀ := by
  rw [horizEdgeAcousticUpdate_def]
  simp only [vertEdgeAcousticU_const, vertEdgeAcousticV_const, vertEdgeAcousticP_const,
    vertEdgeAcousticRho_const]
  ext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl

/-- Exact 1D $y$-normal acoustic Riemann jump law for `horizEdgeAcousticUpdate` on
piecewise-constant bottom/top cell states. -/
theorem horizEdgeAcousticUpdate_riemann_jump (ρStar cStar ν ρB uB vB pB ρT uT vT pT : ℝ) :
    let Zstar := ρStar * cStar
    let pAc := (pB + pT) / 2 - Zstar * (vT - vB) / 2
    horizEdgeAcousticUpdate ρStar cStar ν
      (fun _ _ ↦ ![ρB, uB, vB, pB]) (fun _ _ ↦ ![ρT, uT, vT, pT]) =
      ![ρT + (pAc - pT) / cStar ^ 2, (uB + uT) / 2,
        (vB + vT) / 2 - (pT - pB) / (2 * Zstar), pAc] := by
  rw [horizEdgeAcousticUpdate_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, vertEdgeAcousticV_piecewise_const,
    vertEdgeAcousticU_piecewise_const, vertEdgeAcousticP_piecewise_const, vertEdgeAcousticRho_def]

/-- Thermodynamic density-pressure relation of the horizontal-edge acoustic increment. -/
theorem horizEdgeAcousticUpdate_sub_zero (ρStar cStar ν : ℝ)
    (Wbot Wtop : Fin 3 → Fin 3 → (Fin 4 → ℝ)) :
    (horizEdgeAcousticUpdate ρStar cStar ν Wbot Wtop - Wtop 1 0) 0 =
      (horizEdgeAcousticUpdate ρStar cStar ν Wbot Wtop - Wtop 1 0) 3 / cStar ^ 2 := by
  simp only [horizEdgeAcousticUpdate_def, vertEdgeAcousticRho_def, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    add_sub_cancel_left]

/-- Grid-level locally frozen vertical-edge acoustic update across cells `(i - 1, j)` and `(i, j)`.
-/
def gridVertEdgeAcoustic {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  let Wstar := Z.vertEdge i j
  let cStar := soundSpeed2D γ Wstar
  vertEdgeAcousticUpdate (Wstar 0) cStar (cStar * τ / h)
    (localPrimNodes γ Z (i - 1) j) (localPrimNodes γ Z i j)

/-- Definitional equation for `gridVertEdgeAcoustic`. -/
theorem gridVertEdgeAcoustic_def {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    gridVertEdgeAcoustic γ h τ Z i j =
      let Wstar := Z.vertEdge i j
      let cStar := soundSpeed2D γ Wstar
      vertEdgeAcousticUpdate (Wstar 0) cStar (cStar * τ / h)
        (localPrimNodes γ Z (i - 1) j) (localPrimNodes γ Z i j) := by rfl

/-- Grid-level locally frozen horizontal-edge acoustic update across cells `(i, j - 1)` and
`(i, j)`. -/
def gridHorizEdgeAcoustic {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  let Wstar := Z.horizEdge i j
  let cStar := soundSpeed2D γ Wstar
  horizEdgeAcousticUpdate (Wstar 0) cStar (cStar * τ / h)
    (localPrimNodes γ Z i (j - 1)) (localPrimNodes γ Z i j)

/-- Definitional equation for `gridHorizEdgeAcoustic`. -/
theorem gridHorizEdgeAcoustic_def {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    gridHorizEdgeAcoustic γ h τ Z i j =
      let Wstar := Z.horizEdge i j
      let cStar := soundSpeed2D γ Wstar
      horizEdgeAcousticUpdate (Wstar 0) cStar (cStar * τ / h)
        (localPrimNodes γ Z i (j - 1)) (localPrimNodes γ Z i j) := by rfl

/-- Uniform-state preservation of `gridVertEdgeAcoustic` (`γ ≠ 1`, `W₀ 0 ≠ 0`). -/
theorem gridVertEdgeAcoustic_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hγ : γ ≠ 1) (hρ : W₀ 0 ≠ 0) (h τ : ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    gridVertEdgeAcoustic γ h τ (uniformActiveFluxField2D Nx Ny γ W₀) i j = W₀ := by
  rw [gridVertEdgeAcoustic_def]; dsimp only
  rw [localPrimNodes_uniform Nx Ny hγ hρ (i - 1) j, localPrimNodes_uniform Nx Ny hγ hρ i j,
    vertEdgeAcousticUpdate_uniform]

/-- Uniform-state preservation of `gridHorizEdgeAcoustic` (`γ ≠ 1`, `W₀ 0 ≠ 0`). -/
theorem gridHorizEdgeAcoustic_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hγ : γ ≠ 1) (hρ : W₀ 0 ≠ 0) (h τ : ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    gridHorizEdgeAcoustic γ h τ (uniformActiveFluxField2D Nx Ny γ W₀) i j = W₀ := by
  rw [gridHorizEdgeAcoustic_def]; dsimp only
  rw [localPrimNodes_uniform Nx Ny hγ hρ i (j - 1), localPrimNodes_uniform Nx Ny hγ hρ i j,
    horizEdgeAcousticUpdate_uniform]

/-- **Exact $y$-translation symmetry on grid fields**: when the four cells surrounding vertex
`(i, j)` have $y$-independent `localPrimNodes` matching `(wL, wR)` (`wR 0 = wL 2`) and
`Z.vertEdge i j = Z.vertex i j`, the four-quadrant vertex update `gridVertexAcoustic` coincides
identically with the two-half-plane vertical-edge update `gridVertEdgeAcoustic`. -/
theorem gridVertexAcoustic_eq_gridVertEdgeAcoustic_y_indep {Nx Ny : ℕ} {γ h : ℝ}
    (hh : h ≠ 0) (τ : ℝ) (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny)
    (hZ : Z.vertex i j 0 ≠ 0) (hc : soundSpeed2D γ (Z.vertex i j) ≠ 0)
    (hVE : Z.vertEdge i j = Z.vertex i j)
    (wL wR : Fin 3 → (Fin 4 → ℝ)) (hC0 : wR 0 = wL 2)
    (hNE : ∀ a b : Fin 3, localPrimNodes γ Z i j a b = wR a)
    (hNW : ∀ a b : Fin 3, localPrimNodes γ Z (i - 1) j a b = wL a)
    (hSW : ∀ a b : Fin 3, localPrimNodes γ Z (i - 1) (j - 1) a b = wL a)
    (hSE : ∀ a b : Fin 3, localPrimNodes γ Z i (j - 1) a b = wR a) :
    gridVertexAcoustic γ h τ Z i j = gridVertEdgeAcoustic γ h τ Z i j := by
  rw [gridVertexAcoustic_def, gridVertEdgeAcoustic_def]; dsimp only
  rw [hVE]
  have hNE' : localPrimNodes γ Z i j = fun a _ ↦ wR a := funext₂ hNE
  have hNW' : localPrimNodes γ Z (i - 1) j = fun a _ ↦ wL a := funext₂ hNW
  have hSW' : localPrimNodes γ Z (i - 1) (j - 1) = fun a _ ↦ wL a := funext₂ hSW
  have hSE' : localPrimNodes γ Z i (j - 1) = fun a _ ↦ wR a := funext₂ hSE
  rw [hNE', hNW', hSW', hSE', vertEdgeAcousticUpdate_def]
  exact vertexAcousticUpdate_eq_vertEdge_y_indep hh (mul_ne_zero hZ hc) wL wR hC0

/-- Physical coordinates `(i.val * h, j.val * h)` of grid vertex `(i, j)`. -/
def vertexCoord {Nx Ny : ℕ} (h : ℝ) (i : ZMod Nx) (j : ZMod Ny) : Fin 2 → ℝ :=
  ![(i.val : ℝ) * h, (j.val : ℝ) * h]
/-- Definitional equation for `vertexCoord`. -/
theorem vertexCoord_def {Nx Ny : ℕ} (h : ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    vertexCoord h i j = ![(i.val : ℝ) * h, (j.val : ℝ) * h] := by rfl

/-- Physical coordinates `(i.val * h, (j.val + 1 / 2) * h)` of vertical-edge midpoint `(i, j)`. -/
def vertEdgeCoord {Nx Ny : ℕ} (h : ℝ) (i : ZMod Nx) (j : ZMod Ny) : Fin 2 → ℝ :=
  ![(i.val : ℝ) * h, ((j.val : ℝ) + 1 / 2) * h]
/-- Definitional equation for `vertEdgeCoord`. -/
theorem vertEdgeCoord_def {Nx Ny : ℕ} (h : ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    vertEdgeCoord h i j = ![(i.val : ℝ) * h, ((j.val : ℝ) + 1 / 2) * h] := by rfl

/-- Physical coordinates `((i.val + 1 / 2) * h, j.val * h)` of horizontal-edge midpoint `(i, j)`.
-/
def horizEdgeCoord {Nx Ny : ℕ} (h : ℝ) (i : ZMod Nx) (j : ZMod Ny) : Fin 2 → ℝ :=
  ![((i.val : ℝ) + 1 / 2) * h, (j.val : ℝ) * h]
/-- Definitional equation for `horizEdgeCoord`. -/
theorem horizEdgeCoord_def {Nx Ny : ℕ} (h : ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    horizEdgeCoord h i j = ![((i.val : ℝ) + 1 / 2) * h, (j.val : ℝ) * h] := by rfl

/-- Global periodic cellwise $Q_2$ primitive reconstruction $R_W^n$ locating the cell containing
`Q` and evaluating `cellPrimReconstruct` (Sec. 4, L899--900). -/
def globalPrimReconstruct {Nx Ny : ℕ} (γ h : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (Q : Fin 2 → ℝ) : Fin 4 → ℝ :=
  cellPrimReconstruct γ Z (⌊Q 0 / h⌋ : ZMod Nx) (⌊Q 1 / h⌋ : ZMod Ny)
    (2 * Int.fract (Q 0 / h) - 1) (2 * Int.fract (Q 1 / h) - 1)

/-- Definitional equation for `globalPrimReconstruct`. -/
theorem globalPrimReconstruct_def {Nx Ny : ℕ} (γ h : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (Q : Fin 2 → ℝ) :
    globalPrimReconstruct γ h Z Q =
      cellPrimReconstruct γ Z (⌊Q 0 / h⌋ : ZMod Nx) (⌊Q 1 / h⌋ : ZMod Ny)
        (2 * Int.fract (Q 0 / h) - 1) (2 * Int.fract (Q 1 / h) - 1) := by rfl

/-- Constant-state reproduction of `globalPrimReconstruct` on `uniformActiveFluxField2D`. -/
theorem globalPrimReconstruct_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hγ : γ ≠ 1) (hρ : W₀ 0 ≠ 0) (h : ℝ) :
    globalPrimReconstruct γ h (uniformActiveFluxField2D Nx Ny γ W₀) = fun _ ↦ W₀ := by
  ext Q k; rw [globalPrimReconstruct_def, cellPrimReconstruct_uniform Nx Ny hγ hρ]

/-- Global periodic cellwise $Q_2$ acoustic increment reconstruction $R_\Delta(\cdot; \tau)$
locating the cell containing `Q` (`main.tex` Sec. 4, L974--983). -/
def globalIncrementReconstruct {Nx Ny : ℕ} (h : ℝ)
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (Q : Fin 2 → ℝ) : Fin 4 → ℝ :=
  cellIncrementReconstruct ΔV ΔEv ΔEh ΔC (⌊Q 0 / h⌋ : ZMod Nx) (⌊Q 1 / h⌋ : ZMod Ny)
    (2 * Int.fract (Q 0 / h) - 1) (2 * Int.fract (Q 1 / h) - 1)

/-- Definitional equation for `globalIncrementReconstruct`. -/
theorem globalIncrementReconstruct_def {Nx Ny : ℕ} (h : ℝ)
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (Q : Fin 2 → ℝ) :
    globalIncrementReconstruct h ΔV ΔEv ΔEh ΔC Q =
      cellIncrementReconstruct ΔV ΔEv ΔEh ΔC (⌊Q 0 / h⌋ : ZMod Nx) (⌊Q 1 / h⌋ : ZMod Ny)
        (2 * Int.fract (Q 0 / h) - 1) (2 * Int.fract (Q 1 / h) - 1) := by rfl

@[simp] theorem globalIncrementReconstruct_zero {Nx Ny : ℕ} (h : ℝ) (Q : Fin 2 → ℝ) :
    globalIncrementReconstruct h (0 : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) 0 0 0 Q = 0 := by
  rw [globalIncrementReconstruct_def, cellIncrementReconstruct_zero]

private lemma floor_add_half_int (n : ℕ) : ⌊(n : ℝ) + 1 / 2⌋ = (n : ℤ) :=
  Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma fract_add_half_int (n : ℕ) : Int.fract ((n : ℝ) + 1 / 2) = 1 / 2 := by
  rw [Int.fract, floor_add_half_int]; push_cast; ring

/-- Exact nodal interpolation of `globalPrimReconstruct` at every active grid point (`h ≠ 0`). -/
theorem globalPrimReconstruct_at_gridPoints {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (γ : ℝ) {h : ℝ} (hh : h ≠ 0) (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny) :
    globalPrimReconstruct γ h Z (vertexCoord h i j) = Z.vertex i j ∧
    globalPrimReconstruct γ h Z (vertEdgeCoord h i j) = Z.vertEdge i j ∧
    globalPrimReconstruct γ h Z (horizEdgeCoord h i j) = Z.horizEdge i j := by
  have hcastX : ((i.val : ℤ) : ZMod Nx) = i := by simp
  have hcastY : ((j.val : ℤ) : ZMod Ny) = j := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [globalPrimReconstruct_def, vertexCoord_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel_right₀ _ hh,
      show (i.val : ℝ) = ((i.val : ℤ) : ℝ) by simp,
      show (j.val : ℝ) = ((j.val : ℤ) : ℝ) by simp,
      Int.floor_intCast, Int.fract_intCast, mul_zero, zero_sub, hcastX, hcastY]
    simpa only [nodeRef_zero, localPrimNodes_zero_zero] using
      cellPrimReconstruct_nodeRef γ Z i j 0 0
  · rw [globalPrimReconstruct_def, vertEdgeCoord_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel_right₀ _ hh,
      floor_add_half_int, fract_add_half_int]
    rw [show (i.val : ℝ) = ((i.val : ℤ) : ℝ) by simp, Int.floor_intCast, Int.fract_intCast,
      hcastX, hcastY, show (2 : ℝ) * 0 - 1 = -1 by ring, show (2 : ℝ) * (1 / 2) - 1 = 0 by ring]
    simpa only [nodeRef_zero, nodeRef_one, localPrimNodes_zero_one] using
      cellPrimReconstruct_nodeRef γ Z i j 0 1
  · rw [globalPrimReconstruct_def, horizEdgeCoord_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel_right₀ _ hh,
      floor_add_half_int, fract_add_half_int]
    rw [show (j.val : ℝ) = ((j.val : ℤ) : ℝ) by simp, Int.floor_intCast, Int.fract_intCast,
      hcastX, hcastY, show (2 : ℝ) * (1 / 2) - 1 = 0 by ring, show (2 : ℝ) * 0 - 1 = -1 by ring]
    simpa only [nodeRef_one, nodeRef_zero, localPrimNodes_one_zero] using
      cellPrimReconstruct_nodeRef γ Z i j 1 0

/-- Full RB-TAI point evolution operator at target location `P`, evaluating Picard advection and
the thermodynamically tied $Q_2$ acoustic increment at `eulerConvectiveFoot2D` (`main.tex` Sec.
4, L771--816, L974--983). -/
def rbtaiPointAt {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (P : Fin 2 → ℝ) : Fin 4 → ℝ :=
  let Wfield := globalPrimReconstruct γ h Z
  let Pf := eulerConvectiveFoot2D Wfield τ P
  rbtaiPointUpdate (eulerPicardAdvect2D Wfield τ P) (soundSpeedSq2D γ (Wfield Pf))
    (globalIncrementReconstruct h ΔV ΔEv ΔEh ΔC Pf)

/-- Definitional equation for `rbtaiPointAt`. -/
theorem rbtaiPointAt_def {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ)) (P : Fin 2 → ℝ) :
    rbtaiPointAt γ h τ Z ΔV ΔEv ΔEh ΔC P =
      let Wfield := globalPrimReconstruct γ h Z
      let Pf := eulerConvectiveFoot2D Wfield τ P
      rbtaiPointUpdate (eulerPicardAdvect2D Wfield τ P) (soundSpeedSq2D γ (Wfield Pf))
        (globalIncrementReconstruct h ΔV ΔEv ΔEh ΔC Pf) := by rfl

/-- Stage Active Flux field at $t^n + \tau$ updating all active point DOFs via `rbtaiPointAt`
using `gridVertexAcoustic`, `gridVertEdgeAcoustic`, `gridHorizEdgeAcoustic`, and
`centerAcousticInc` (Sec. 3.1 L397, L435--445; Sec. 4 L722--726, L974--983). -/
def rbtaiStageField {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny) :
    ActiveFluxField2D Nx Ny where
  cellAvg := Z.cellAvg
  vertex i j := rbtaiPointAt γ h τ Z
    (vertexInc Z (gridVertexAcoustic γ h τ Z))
    (vertEdgeInc Z (gridVertEdgeAcoustic γ h τ Z))
    (horizEdgeInc Z (gridHorizEdgeAcoustic γ h τ Z))
    (centerAcousticInc γ h τ Z) (vertexCoord h i j)
  vertEdge i j := rbtaiPointAt γ h τ Z
    (vertexInc Z (gridVertexAcoustic γ h τ Z))
    (vertEdgeInc Z (gridVertEdgeAcoustic γ h τ Z))
    (horizEdgeInc Z (gridHorizEdgeAcoustic γ h τ Z))
    (centerAcousticInc γ h τ Z) (vertEdgeCoord h i j)
  horizEdge i j := rbtaiPointAt γ h τ Z
    (vertexInc Z (gridVertexAcoustic γ h τ Z))
    (vertEdgeInc Z (gridVertEdgeAcoustic γ h τ Z))
    (horizEdgeInc Z (gridHorizEdgeAcoustic γ h τ Z))
    (centerAcousticInc γ h τ Z) (horizEdgeCoord h i j)

/-- Definitional equation for `rbtaiStageField`. -/
theorem rbtaiStageField_def {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny) :
    rbtaiStageField γ h τ Z =
      { cellAvg := Z.cellAvg
        vertex := fun i j ↦ rbtaiPointAt γ h τ Z
          (vertexInc Z (gridVertexAcoustic γ h τ Z))
          (vertEdgeInc Z (gridVertEdgeAcoustic γ h τ Z))
          (horizEdgeInc Z (gridHorizEdgeAcoustic γ h τ Z))
          (centerAcousticInc γ h τ Z) (vertexCoord h i j)
        vertEdge := fun i j ↦ rbtaiPointAt γ h τ Z
          (vertexInc Z (gridVertexAcoustic γ h τ Z))
          (vertEdgeInc Z (gridVertEdgeAcoustic γ h τ Z))
          (horizEdgeInc Z (gridHorizEdgeAcoustic γ h τ Z))
          (centerAcousticInc γ h τ Z) (vertEdgeCoord h i j)
        horizEdge := fun i j ↦ rbtaiPointAt γ h τ Z
          (vertexInc Z (gridVertexAcoustic γ h τ Z))
          (vertEdgeInc Z (gridVertEdgeAcoustic γ h τ Z))
          (horizEdgeInc Z (gridHorizEdgeAcoustic γ h τ Z))
          (centerAcousticInc γ h τ Z) (horizEdgeCoord h i j) } := by rfl

/-- Conservative cell-average update of the full discrete RB-TAI step across $(t^n, t^{n+1/2},
t^{n+1})$ using `rbtaiStageField` at `dt / 2` and `dt` (Sec. 3.1, Sec. 4). -/
def rbtaiCellAvgStep {Nx Ny : ℕ} (γ dt h : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  eulerCellAvgUpdate γ dt h Z (rbtaiStageField γ h (dt / 2) Z) (rbtaiStageField γ h dt Z) i j

/-- Definitional equation for `rbtaiCellAvgStep`. -/
theorem rbtaiCellAvgStep_def {Nx Ny : ℕ} (γ dt h : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    rbtaiCellAvgStep γ dt h Z i j =
      eulerCellAvgUpdate γ dt h Z
        (rbtaiStageField γ h (dt / 2) Z) (rbtaiStageField γ h dt Z) i j := by rfl

/-- Coupled self-contained discrete RB-TAI Active Flux time-step operator mapping $Z^n$ to
$Z^{n+1}$ (Sec. 3.1, Sec. 4). -/
def rbtaiActiveFluxStep {Nx Ny : ℕ} (γ dt h : ℝ) (Z : ActiveFluxField2D Nx Ny) :
    ActiveFluxField2D Nx Ny :=
  let ZFull := rbtaiStageField γ h dt Z
  ⟨rbtaiCellAvgStep γ dt h Z, ZFull.vertex, ZFull.vertEdge, ZFull.horizEdge⟩

/-- Definitional equation for `rbtaiActiveFluxStep`. -/
theorem rbtaiActiveFluxStep_def {Nx Ny : ℕ} (γ dt h : ℝ) (Z : ActiveFluxField2D Nx Ny) :
    rbtaiActiveFluxStep γ dt h Z =
      let ZFull := rbtaiStageField γ h dt Z
      ⟨rbtaiCellAvgStep γ dt h Z, ZFull.vertex, ZFull.vertEdge, ZFull.horizEdge⟩ := by rfl

/-- **Exact discrete conservation of mass, $x$-momentum, $y$-momentum, and total energy** for
`rbtaiCellAvgStep` across `ZMod Nx × ZMod Ny`. -/
theorem sum_rbtaiCellAvgStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (γ dt h : ℝ)
    (Z : ActiveFluxField2D Nx Ny) :
    ∑ i : ZMod Nx, ∑ j : ZMod Ny, rbtaiCellAvgStep γ dt h Z i j =
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, Z.cellAvg i j :=
  sum_eulerCellAvgUpdate Nx Ny γ dt h Z _ _

/-- Componentwise discrete conservation of `rbtaiActiveFluxStep` for every `k : Fin 4`. -/
theorem sum_rbtaiActiveFluxStep_cellAvg (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (γ dt h : ℝ)
    (Z : ActiveFluxField2D Nx Ny) (k : Fin 4) :
    (∑ i : ZMod Nx, ∑ j : ZMod Ny, (rbtaiActiveFluxStep γ dt h Z).cellAvg i j k) =
      ∑ i : ZMod Nx, ∑ j : ZMod Ny, Z.cellAvg i j k := by
  have hvec := congr_fun (sum_rbtaiCellAvgStep Nx Ny γ dt h Z) k
  simp only [rbtaiActiveFluxStep_def, Finset.sum_apply] at hvec ⊢; exact hvec

/-- Uniform-state preservation of `rbtaiStageField` (`main.tex` Sec. 4, L1025--1036). -/
theorem rbtaiStageField_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hW₀ : IsPhysicalPrim2D γ W₀) (h τ : ℝ) :
    let Z₀ := uniformActiveFluxField2D Nx Ny γ W₀
    rbtaiStageField γ h τ Z₀ = Z₀ := by
  intro Z₀
  rcases (isPhysicalPrim2D_iff γ W₀).mp hW₀ with ⟨hγ, hρ, _⟩
  have hvInc : vertexInc Z₀ (gridVertexAcoustic γ h τ Z₀) = 0 := by
    ext i j k; rw [vertexInc_def, gridVertexAcoustic_uniform Nx Ny hW₀ h τ i j]; simp [Z₀]
  have hveInc : vertEdgeInc Z₀ (gridVertEdgeAcoustic γ h τ Z₀) = 0 := by
    ext i j k; rw [vertEdgeInc_def, gridVertEdgeAcoustic_uniform Nx Ny hγ.ne' hρ.ne' h τ i j]
    simp [Z₀]
  have hheInc : horizEdgeInc Z₀ (gridHorizEdgeAcoustic γ h τ Z₀) = 0 := by
    ext i j k; rw [horizEdgeInc_def, gridHorizEdgeAcoustic_uniform Nx Ny hγ.ne' hρ.ne' h τ i j]
    simp [Z₀]
  have hcInc : centerAcousticInc γ h τ Z₀ = 0 := by
    ext i j k; rw [centerAcousticInc_uniform Nx Ny hW₀ h τ i j]; rfl
  ext i j k
  · rfl
  · simp only [rbtaiStageField_def, rbtaiPointAt_def, hvInc, hveInc, hheInc, hcInc,
      globalIncrementReconstruct_zero, rbtaiPointUpdate_zero_inc, Z₀,
      globalPrimReconstruct_uniform Nx Ny hγ.ne' hρ.ne' h, eulerPicardAdvect2D_const,
      uniformActiveFluxField2D_vertex]
  · simp only [rbtaiStageField_def, rbtaiPointAt_def, hvInc, hveInc, hheInc, hcInc,
      globalIncrementReconstruct_zero, rbtaiPointUpdate_zero_inc, Z₀,
      globalPrimReconstruct_uniform Nx Ny hγ.ne' hρ.ne' h, eulerPicardAdvect2D_const,
      uniformActiveFluxField2D_vertEdge]
  · simp only [rbtaiStageField_def, rbtaiPointAt_def, hvInc, hveInc, hheInc, hcInc,
      globalIncrementReconstruct_zero, rbtaiPointUpdate_zero_inc, Z₀,
      globalPrimReconstruct_uniform Nx Ny hγ.ne' hρ.ne' h, eulerPicardAdvect2D_const,
      uniformActiveFluxField2D_horizEdge]

/-- **Exact uniform-state fixed-point theorem for `rbtaiActiveFluxStep`** (`main.tex` Sec. 4,
L1025--1036): `uniformActiveFluxField2D Nx Ny γ W₀` is an exact fixed point of the full coupled
RB-TAI Active Flux step for every physical state `W₀`, time step `dt`, and mesh size `h`. -/
theorem rbtaiActiveFluxStep_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hW₀ : IsPhysicalPrim2D γ W₀) (dt h : ℝ) :
    rbtaiActiveFluxStep γ dt h (uniformActiveFluxField2D Nx Ny γ W₀) =
      uniformActiveFluxField2D Nx Ny γ W₀ := by
  have hHalf := rbtaiStageField_uniform Nx Ny hW₀ h (dt / 2)
  have hFull := rbtaiStageField_uniform Nx Ny hW₀ h dt
  dsimp only at hHalf hFull
  rw [rbtaiActiveFluxStep_def]; dsimp only
  rw [hFull]
  ext i j k
  · simp only [rbtaiCellAvgStep_def, hHalf, hFull, eulerCellAvgUpdate_uniform,
      uniformActiveFluxField2D_cellAvg]
  · rfl
  · rfl
  · rfl

/-- Periodic $2 \times 2$ $y$-independent piecewise-$Q_2$ test field realizing $u_0(x, y) = |x|$
on $(-1, 1) \times \mathbb{R}$ with $\rho = 1$, $v = 0$, $p = 5 / 7$, $\gamma = 7 / 5$, and
$h = 1$ (satisfying $c_* = 1$ and exact 2D Simpson center recovery `![1, 1 / 2, 0, 5 / 7]`). -/
def absXTestField : ActiveFluxField2D 2 2 where
  cellAvg _ _ := ![1, 1 / 2, 0, 41 / 21]
  vertex i _ := if i = 0 then ![1, 0, 0, 5 / 7] else ![1, 1, 0, 5 / 7]
  vertEdge i _ := if i = 0 then ![1, 0, 0, 5 / 7] else ![1, 1, 0, 5 / 7]
  horizEdge _ _ := ![1, 1 / 2, 0, 5 / 7]

/-- Definitional equation for `absXTestField`. -/
theorem absXTestField_def :
    absXTestField =
      { cellAvg := fun _ _ ↦ ![1, 1 / 2, 0, 41 / 21]
        vertex := fun i _ ↦ if i = 0 then ![1, 0, 0, 5 / 7] else ![1, 1, 0, 5 / 7]
        vertEdge := fun i _ ↦ if i = 0 then ![1, 0, 0, 5 / 7] else ![1, 1, 0, 5 / 7]
        horizEdge := fun _ _ ↦ ![1, 1 / 2, 0, 5 / 7] } := by rfl

/-- **Non-triviality and $y$-symmetry witness on piecewise-$Q_2$ $|x|$ data**: on `absXTestField`
with `γ = 7 / 5`, `h = 1`, `τ = 1 / 4`, the four-quadrant vertex update `gridVertexAcoustic` and
vertical-edge update `gridVertEdgeAcoustic` both recover the exact d'Alembert/Barsukow velocity
`1 / 4`, and the full coupled step `rbtaiActiveFluxStep` yields `1 / 4` at both `vertex 0 0` and
`vertEdge 0 0`. -/
theorem rbtaiActiveFluxStep_abs_x_witness :
    gridVertexAcoustic (7 / 5) 1 (1 / 4) absXTestField 0 0 =
      gridVertEdgeAcoustic (7 / 5) 1 (1 / 4) absXTestField 0 0 ∧
    gridVertexAcoustic (7 / 5) 1 (1 / 4) absXTestField 0 0 1 = 1 / 4 ∧
    (rbtaiActiveFluxStep (7 / 5) (1 / 4) 1 absXTestField).vertex 0 0 1 = 1 / 4 ∧
    (rbtaiActiveFluxStep (7 / 5) (1 / 4) 1 absXTestField).vertEdge 0 0 1 = 1 / 4 := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hv0 : absXTestField.vertex 0 = fun _ ↦ ![1, 0, 0, 5 / 7] := rfl
  have hv1 : absXTestField.vertex 1 = fun _ ↦ ![1, 1, 0, 5 / 7] := by
    ext _ _; simp [absXTestField, show (1 : ZMod 2) ≠ 0 by decide]
  have hev0 : absXTestField.vertEdge 0 = fun _ ↦ ![1, 0, 0, 5 / 7] := rfl
  have hev1 : absXTestField.vertEdge 1 = fun _ ↦ ![1, 1, 0, 5 / 7] := by
    ext _ _; simp [absXTestField, show (1 : ZMod 2) ≠ 0 by decide]
  have hhe : absXTestField.horizEdge = fun _ _ ↦ ![1, 1 / 2, 0, 5 / 7] := rfl
  have hca : absXTestField.cellAvg = fun _ _ ↦ ![1, 1 / 2, 0, 41 / 21] := rfl
  have h01 : (0 + 1 : ZMod 2) = 1 := zero_add 1
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hm1 : (0 - 1 : ZMod 2) = 1 := by decide
  have hcons : ∀ i j : ZMod 2,
      recoveredCenterCons (7 / 5) absXTestField i j =
        primToCons2D (7 / 5) ![1, 1 / 2, 0, 5 / 7] := by
    intro i j
    rcases hZ2 i with rfl | rfl <;> rcases hZ2 j with rfl | rfl <;>
      · rw [recoveredCenterCons_eq, hca]
        try rw [h01]
        try rw [h11]
        rw [hv0, hv1, hev0, hev1, hhe]
        ext k; fin_cases k <;> simp only [primToCons2D_def, Pi.sub_apply, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three] <;>
          norm_num
  have hprim : ∀ i j : ZMod 2,
      recoveredCenterPrim (7 / 5) absXTestField i j = ![1, 1 / 2, 0, 5 / 7] := by
    intro i j; rw [recoveredCenterPrim_def, hcons i j]
    exact consToPrim2D_primToCons2D (by norm_num) (by norm_num)
  let wR : Fin 3 → (Fin 4 → ℝ) :=
    ![ ![1, 0, 0, 5 / 7], ![1, 1 / 2, 0, 5 / 7], ![1, 1, 0, 5 / 7] ]
  let wL : Fin 3 → (Fin 4 → ℝ) :=
    ![ ![1, 1, 0, 5 / 7], ![1, 1 / 2, 0, 5 / 7], ![1, 0, 0, 5 / 7] ]
  have hNE : ∀ a b : Fin 3, localPrimNodes (7 / 5) absXTestField 0 0 a b = wR a := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [localPrimNodes_def, hprim, h01, hv0, hv1, hev0, hev1, hhe, wR]
  have hNW : ∀ a b : Fin 3, localPrimNodes (7 / 5) absXTestField (0 - 1) 0 a b = wL a := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [localPrimNodes_def, hprim, hm1, h11, hv0, hv1, hev0, hev1, hhe, wL]
  have hSW : ∀ a b : Fin 3, localPrimNodes (7 / 5) absXTestField (0 - 1) (0 - 1) a b = wL a := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [localPrimNodes_def, hprim, hm1, h11, hv0, hv1, hev0, hev1, hhe, wL]
  have hSE : ∀ a b : Fin 3, localPrimNodes (7 / 5) absXTestField 0 (0 - 1) a b = wR a := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp [localPrimNodes_def, hprim, h01, hv0, hv1, hev0, hev1, hhe, wR]
  have hcV : soundSpeed2D (7 / 5) (absXTestField.vertex 0 0) = 1 := by
    rw [soundSpeed2D_def, soundSpeedSq2D_def, hv0]; norm_num
  have hEq : gridVertexAcoustic (7 / 5) 1 (1 / 4) absXTestField 0 0 =
      gridVertEdgeAcoustic (7 / 5) 1 (1 / 4) absXTestField 0 0 :=
    gridVertexAcoustic_eq_gridVertEdgeAcoustic_y_indep one_ne_zero (1 / 4) absXTestField 0 0
      (by rw [hv0]; norm_num) (by rw [hcV]; norm_num) rfl wL wR rfl hNE hNW hSW hSE
  have hVE1 : gridVertEdgeAcoustic (7 / 5) 1 (1 / 4) absXTestField 0 0 1 = 1 / 4 := by
    rw [gridVertEdgeAcoustic_def]; dsimp only
    rw [hev0]
    have hc0 : soundSpeed2D (7 / 5) ![1, 0, 0, 5 / 7] = 1 := by
      rw [soundSpeed2D_def, soundSpeedSq2D_def]; norm_num
    rw [hc0, one_mul, div_one, vertEdgeAcousticUpdate_def]; dsimp only
    rw [funext₂ hNW, funext₂ hNE]
    simp only [Matrix.cons_val_one, vertEdgeAcousticU_def,
      vertEdgeUR_def, vertEdgeUL_def, stencilPair_def, stencilARuu_def, stencilALuu_def,
      stencilARuv_def, stencilALuv_def, stencilARup_def, stencilALup_def, Fin.sum_univ_three,
      wR, wL]
    norm_num
  have hV1 : gridVertexAcoustic (7 / 5) 1 (1 / 4) absXTestField 0 0 1 = 1 / 4 := by
    rw [hEq, hVE1]
  obtain ⟨hAtV, hAtEv, _⟩ :=
    globalPrimReconstruct_at_gridPoints (7 / 5) one_ne_zero absXTestField 0 0
  have hVval : absXTestField.vertex 0 0 = ![1, 0, 0, 5 / 7] := by rw [hv0]
  have hEvVal : absXTestField.vertEdge 0 0 = ![1, 0, 0, 5 / 7] := by rw [hev0]
  have hVelV : primVelocity2D (globalPrimReconstruct (7 / 5) 1 absXTestField
      (vertexCoord (Nx := 2) (Ny := 2) 1 0 0)) = 0 := by
    rw [hAtV, hVval, primVelocity2D_def]; ext k; fin_cases k <;> simp
  have hVelEv : primVelocity2D (globalPrimReconstruct (7 / 5) 1 absXTestField
      (vertEdgeCoord (Nx := 2) (Ny := 2) 1 0 0)) = 0 := by
    rw [hAtEv, hEvVal, primVelocity2D_def]; ext k; fin_cases k <;> simp
  have hFootV : eulerConvectiveFoot2D (globalPrimReconstruct (7 / 5) 1 absXTestField) (1 / 4)
      (vertexCoord (Nx := 2) (Ny := 2) 1 0 0) = vertexCoord (Nx := 2) (Ny := 2) 1 0 0 := by
    rw [eulerConvectiveFoot2D_eq, hVelV, smul_zero, sub_zero, hVelV, smul_zero, sub_zero]
  have hFootEv : eulerConvectiveFoot2D (globalPrimReconstruct (7 / 5) 1 absXTestField) (1 / 4)
      (vertEdgeCoord (Nx := 2) (Ny := 2) 1 0 0) = vertEdgeCoord (Nx := 2) (Ny := 2) 1 0 0 := by
    rw [eulerConvectiveFoot2D_eq, hVelEv, smul_zero, sub_zero, hVelEv, smul_zero, sub_zero]
  have hAdvV : eulerPicardAdvect2D (globalPrimReconstruct (7 / 5) 1 absXTestField) (1 / 4)
      (vertexCoord (Nx := 2) (Ny := 2) 1 0 0) = ![1, 0, 0, 5 / 7] := by
    rw [eulerPicardAdvect2D_eq_eval_foot, hFootV, hAtV, hVval]
  have hAdvEv : eulerPicardAdvect2D (globalPrimReconstruct (7 / 5) 1 absXTestField) (1 / 4)
      (vertEdgeCoord (Nx := 2) (Ny := 2) 1 0 0) = ![1, 0, 0, 5 / 7] := by
    rw [eulerPicardAdvect2D_eq_eval_foot, hFootEv, hAtEv, hEvVal]
  have hIncV : ∀ ΔV ΔEv ΔEh ΔC : ZMod 2 → ZMod 2 → (Fin 4 → ℝ),
      globalIncrementReconstruct 1 ΔV ΔEv ΔEh ΔC (vertexCoord (Nx := 2) (Ny := 2) 1 0 0) =
        ΔV 0 0 := by
    intro ΔV ΔEv ΔEh ΔC
    rw [globalIncrementReconstruct_def,
      show vertexCoord (Nx := 2) (Ny := 2) 1 0 0 = ![0, 0] by simp [vertexCoord_def]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, Int.floor_zero,
      Int.fract_zero, Int.cast_zero, mul_zero, zero_sub]
    simpa only [nodeRef_zero, localIncrementNodes_def] using
      cellIncrementReconstruct_nodeRef ΔV ΔEv ΔEh ΔC 0 0 0 0
  have hIncEv : ∀ ΔV ΔEv ΔEh ΔC : ZMod 2 → ZMod 2 → (Fin 4 → ℝ),
      globalIncrementReconstruct 1 ΔV ΔEv ΔEh ΔC (vertEdgeCoord (Nx := 2) (Ny := 2) 1 0 0) =
        ΔEv 0 0 := by
    intro ΔV ΔEv ΔEh ΔC
    rw [globalIncrementReconstruct_def,
      show vertEdgeCoord (Nx := 2) (Ny := 2) 1 0 0 = ![0, 1 / 2] by simp [vertEdgeCoord_def]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.floor_zero,
      Int.fract_zero, Int.cast_zero, div_one, mul_zero, zero_sub]
    rw [Int.fract, show ⌊(1 / 2 : ℝ)⌋ = 0 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]
    norm_num
    simpa only [nodeRef_zero, nodeRef_one, localIncrementNodes_def] using
      cellIncrementReconstruct_nodeRef ΔV ΔEv ΔEh ΔC 0 0 0 1
  refine ⟨hEq, hV1, ?_, ?_⟩
  · simp only [rbtaiActiveFluxStep_def, rbtaiStageField_def, rbtaiPointAt_def, hFootV, hAdvV,
      hIncV, rbtaiPointUpdate_def, Pi.add_apply, thermoTiedIncrement_one_comp,
      vertexInc_def, Pi.sub_apply, hVval]
    norm_num [hV1]
  · simp only [rbtaiActiveFluxStep_def, rbtaiStageField_def, rbtaiPointAt_def, hFootEv, hAdvEv,
      hIncEv, rbtaiPointUpdate_def, Pi.add_apply, thermoTiedIncrement_one_comp,
      vertEdgeInc_def, Pi.sub_apply, hEvVal]
    norm_num [hVE1]

end IncrementReconstructAndScheme

/-! ### 2. Center-Increment Bubble Localization and Third-Order Increment Accuracy -/

section BubbleAndAccuracy

/-- Replacing the center-increment field `ΔC` by `ΔC'` updates only the `(1, 1)` center node of
`localIncrementNodes`. -/
theorem localIncrementNodes_eq_updateCenter {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC ΔC' : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) :
    localIncrementNodes ΔV ΔEv ΔEh ΔC' i j =
      updateCenter (localIncrementNodes ΔV ΔEv ΔEh ΔC i j) (ΔC' i j) := by
  ext a b k
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [localIncrementNodes_def, updateCenter_def]

/-- **Interior $Q_2$ bubble localization of center-increment perturbations** (`main.tex` Sec. 4,
L987--1000): changing $\Delta^C_{i,j}$ to $\Delta^C_{i,j} + e^C_{i,j}$ alters
`cellIncrementReconstruct` on cell $C_{i,j}$ by $((1 - \xi^2)(1 - \eta^2)) \cdot e^C_{i,j}$. -/
theorem cellIncrementReconstruct_center_perturb {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC ΔC' : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) {eC : Fin 4 → ℝ} (he : ΔC' i j = ΔC i j + eC) (ξ η : ℝ) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC' i j ξ η -
        cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j ξ η =
      ((1 - ξ ^ 2) * (1 - η ^ 2)) • eC := by
  rw [cellIncrementReconstruct_def, cellIncrementReconstruct_def,
    localIncrementNodes_eq_updateCenter ΔV ΔEv ΔEh ΔC ΔC' i j, he,
    ← localIncrementNodes_one_one ΔV ΔEv ΔEh ΔC i j, q2Reconstruct_updateCenter_sub,
    q2InteriorBubble_eq]

/-- **Boundary invisibility of center-increment errors** (`main.tex` Sec. 4, L1001--1002): on all
four boundary edges of $[-1, 1]^2$, `cellIncrementReconstruct` is independent of $\Delta^C$. -/
theorem cellIncrementReconstruct_center_perturb_boundary {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC ΔC' : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) {ξ η : ℝ} (h : ξ = -1 ∨ ξ = 1 ∨ η = -1 ∨ η = 1) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC' i j ξ η =
      cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j ξ η := by
  rw [cellIncrementReconstruct_def, cellIncrementReconstruct_def,
    localIncrementNodes_eq_updateCenter ΔV ΔEv ΔEh ΔC ΔC' i j,
    q2Reconstruct_updateCenter_boundary _ _ h]

/-- **Cell-center maximality of center-increment errors** (`main.tex` Sec. 4, L1002--1007):
perturbing $\Delta^C_{i,j}$ by $e^C_{i,j}$ shifts `cellIncrementReconstruct` at $(0, 0)$ by
$e^C_{i,j}$, and is bounded in norm by `‖eC‖` throughout $[-1, 1]^2$. -/
theorem cellIncrementReconstruct_center_perturb_origin_and_le {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC ΔC' : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) {eC : Fin 4 → ℝ} (he : ΔC' i j = ΔC i j + eC) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC' i j 0 0 -
        cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j 0 0 = eC ∧
    ∀ ξ ∈ Icc (-1 : ℝ) 1, ∀ η ∈ Icc (-1 : ℝ) 1,
      ‖cellIncrementReconstruct ΔV ΔEv ΔEh ΔC' i j ξ η -
          cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j ξ η‖ ≤ ‖eC‖ := by
  refine ⟨?_, fun ξ hξ η hη ↦ ?_⟩
  · rw [cellIncrementReconstruct_center_perturb ΔV ΔEv ΔEh ΔC ΔC' i j he]; norm_num
  · rw [cellIncrementReconstruct_center_perturb ΔV ΔEv ΔEh ΔC ΔC' i j he, ← q2InteriorBubble_eq,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg eC) (abs_q2InteriorBubble_le_one hξ hη)

/-- Identification of `cellIncrementReconstruct` on physical cell `[xc - dx / 2, xc + dx / 2] ×
[yc - dy / 2, yc + dy / 2]` with `FiniteElement.q2CellReconstruct`. -/
theorem cellIncrementReconstruct_eq_q2CellReconstruct {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) (Δac : ℝ → ℝ → (Fin 4 → ℝ)) (xc yc dx dy : ℝ)
    (hnodes : ∀ a b : Fin 3, localIncrementNodes ΔV ΔEv ΔEh ΔC i j a b =
      Δac (xc + nodeRef a * (dx / 2)) (yc + nodeRef b * (dy / 2)))
    (x y : ℝ) :
    cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j (2 * (x - xc) / dx) (2 * (y - yc) / dy) =
      q2CellReconstruct Δac xc yc dx dy x y := by
  rw [cellIncrementReconstruct_def, q2CellReconstruct_def, funext₂ hnodes]

/-- **Third-order $O(\Delta x^3 + \Delta y^3)$ cellwise increment reconstruction accuracy**
(`main.tex` Sec. 4, L1012--1021). -/
theorem norm_sub_cellIncrementReconstruct_le {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) {Δac : ℝ → ℝ → (Fin 4 → ℝ)}
    {xc yc dx dy Mx My x y : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hx_mem : x ∈ Icc (xc - dx / 2) (xc + dx / 2))
    (hy_mem : y ∈ Icc (yc - dy / 2) (yc + dy / 2))
    (hnodes : ∀ a b : Fin 3, localIncrementNodes ΔV ΔEv ΔEh ΔC i j a b =
      Δac (xc + nodeRef a * (dx / 2)) (yc + nodeRef b * (dy / 2)))
    (hΔx : ContDiffOn ℝ 3 (fun t ↦ Δac t y) (Icc (xc - dx / 2) (xc + dx / 2)))
    (hMx : ∀ t ∈ Icc (xc - dx / 2) (xc + dx / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ Δac u y) (Icc (xc - dx / 2) (xc + dx / 2)) t‖ ≤ Mx)
    (hΔy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ Δac (xc + nodeRef a * (dx / 2)) s)
      (Icc (yc - dy / 2) (yc + dy / 2)))
    (hMy : ∀ a : Fin 3, ∀ s ∈ Icc (yc - dy / 2) (yc + dy / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ Δac (xc + nodeRef a * (dx / 2)) v)
        (Icc (yc - dy / 2) (yc + dy / 2)) s‖ ≤ My) :
    ‖Δac x y -
        cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j (2 * (x - xc) / dx) (2 * (y - yc) / dy)‖ ≤
      (1 / (72 * Real.sqrt 3)) * (Mx * dx ^ 3 + (5 / 4) * My * dy ^ 3) := by
  rw [cellIncrementReconstruct_eq_q2CellReconstruct ΔV ΔEv ΔEh ΔC i j Δac xc yc dx dy hnodes]
  exact norm_sub_q2CellReconstruct_le hdx hdy hx_mem hy_mem hΔx hMx hΔy hMy

/-- **Hyperbolic-scaling $O(h^4)$ cellwise increment reconstruction accuracy** (`main.tex` Sec. 4,
L1022--1024). -/
theorem norm_sub_cellIncrementReconstruct_hyperbolic_le {Nx Ny : ℕ}
    (ΔV ΔEv ΔEh ΔC : ZMod Nx → ZMod Ny → (Fin 4 → ℝ))
    (i : ZMod Nx) (j : ZMod Ny) {Δac : ℝ → ℝ → (Fin 4 → ℝ)}
    {xc yc h ν Mx My x y : ℝ} (hh : 0 < h)
    (hx_mem : x ∈ Icc (xc - h / 2) (xc + h / 2))
    (hy_mem : y ∈ Icc (yc - h / 2) (yc + h / 2))
    (hnodes : ∀ a b : Fin 3, localIncrementNodes ΔV ΔEv ΔEh ΔC i j a b =
      Δac (xc + nodeRef a * (h / 2)) (yc + nodeRef b * (h / 2)))
    (hΔx : ContDiffOn ℝ 3 (fun t ↦ Δac t y) (Icc (xc - h / 2) (xc + h / 2)))
    (hMx : ∀ t ∈ Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ Δac u y) (Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ (ν * h) * Mx)
    (hΔy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ Δac (xc + nodeRef a * (h / 2)) s)
      (Icc (yc - h / 2) (yc + h / 2)))
    (hMy : ∀ a : Fin 3, ∀ s ∈ Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ Δac (xc + nodeRef a * (h / 2)) v)
        (Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ (ν * h) * My) :
    ‖Δac x y -
        cellIncrementReconstruct ΔV ΔEv ΔEh ΔC i j (2 * (x - xc) / h) (2 * (y - yc) / h)‖ ≤
      (ν / (72 * Real.sqrt 3)) * (Mx + (5 / 4) * My) * h ^ 4 := by
  rw [cellIncrementReconstruct_eq_q2CellReconstruct ΔV ΔEv ΔEh ΔC i j Δac xc yc h h hnodes]
  exact norm_sub_q2CellReconstruct_hyperbolic_le hh hx_mem hy_mem hΔx hMx hΔy hMy

/-- Lipschitz stability of `thermoTiedIncrement` in the sup norm on `Fin 4 → ℝ` (`0 < cFootSq`). -/
theorem norm_thermoTiedIncrement_sub_le {cFootSq : ℝ} (hc : 0 < cFootSq) (a b : Fin 4 → ℝ) :
    ‖thermoTiedIncrement cFootSq a - thermoTiedIncrement cFootSq b‖ ≤
      max 1 (1 / cFootSq) * ‖a - b‖ := by
  have hmax0 : 0 ≤ max 1 (1 / cFootSq) := le_max_of_le_left zero_le_one
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hmax0 (norm_nonneg (a - b)))]
  intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simp only [Pi.sub_apply, thermoTiedIncrement_zero_comp, ← sub_div, Real.norm_eq_abs,
      abs_div, abs_of_pos hc]
    calc |a 3 - b 3| / cFootSq
        = (1 / cFootSq) * ‖(a - b) 3‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]; ring
      _ ≤ max 1 (1 / cFootSq) * ‖a - b‖ :=
          mul_le_mul (le_max_right 1 (1 / cFootSq)) (norm_le_pi_norm (a - b) 3)
            (norm_nonneg _) hmax0
  · rw [Pi.sub_apply, thermoTiedIncrement_one_comp, thermoTiedIncrement_one_comp,
      ← Pi.sub_apply a b 1]
    exact (norm_le_pi_norm (a - b) 1).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 (1 / cFootSq)))
  · rw [Pi.sub_apply, thermoTiedIncrement_two_comp, thermoTiedIncrement_two_comp,
      ← Pi.sub_apply a b 2]
    exact (norm_le_pi_norm (a - b) 2).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 (1 / cFootSq)))
  · rw [Pi.sub_apply, thermoTiedIncrement_three_comp, thermoTiedIncrement_three_comp,
      ← Pi.sub_apply a b 3]
    exact (norm_le_pi_norm (a - b) 3).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 (1 / cFootSq)))

end BubbleAndAccuracy

end Papers.arxiv_2605_12915

end

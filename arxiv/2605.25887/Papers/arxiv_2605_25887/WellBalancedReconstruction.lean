module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Ávila, Manuel Castro, Victor
   Michel-Dansac, José M. Gallardo, "Well-Balanced Schemes for Hyperbolic Kinetic Relaxation",
   arXiv:2605.25887, https://arxiv.org/abs/2605.25887. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Papers.arxiv_2605_25887.Defs

/-!
# Exactly Well-Balanced Reconstruction Operators and Semi-Discrete Finite Volume Equilibria

This module formalizes uniform one-dimensional spatial meshes, quadrature and integral cell averages
on `Quadrature.UnitRule`, exactly well-balanced reconstruction operators, the Castro-Gallardo-Parés
well-balanced reconstruction operator (`wbReconstruct`), and equilibrium preservation of the general
semi-discrete well-balanced finite volume scheme from Section 2.2 of Ávila León, Castro Díaz,
Gallardo, and Michel-Dansac (`arXiv:2605.25887v2`).

## Main declarations

- `Papers.«arxiv-2605.25887».cellLeft`, `Papers.«arxiv-2605.25887».cellRight`,
  `Papers.«arxiv-2605.25887».cellMid`, `Papers.«arxiv-2605.25887».openCell`,
  `Papers.«arxiv-2605.25887».closedCell`: uniform one-dimensional spatial mesh bridged to
  `NumericalAnalysis.FiniteVolume.{cellLeftEdge, cellRightEdge, cellCenter}`.
- `Papers.«arxiv-2605.25887».quadNode`, `Papers.«arxiv-2605.25887».quadCellAvg`,
  `Papers.«arxiv-2605.25887».exactCellAvg`,
  `Papers.«arxiv-2605.25887».quadCellAvg_eval_poly_eq_exactCellAvg`: cell quadrature nodes and
  cell-average operators built on `Quadrature.UnitRule` and `Quadrature.gaussLegendreUnitRule`.
- `Papers.«arxiv-2605.25887».IsWellBalancedReconstruction`,
  `Papers.«arxiv-2605.25887».IsClosedCellWellBalanced`,
  `Papers.«arxiv-2605.25887».IsDualCellWellBalanced`,
  `Papers.«arxiv-2605.25887».IsWellBalancedReconstruction.isClosedCellWellBalanced`:
  exact well-balancedness on open cells `I_i`, closed cells `Ī_i` (derived from `I_i` under
  continuity), and dual cells `[x_j, x_{j+1}]`.
- `Papers.«arxiv-2605.25887».localStationary`, `Papers.«arxiv-2605.25887».wbFluctuation`,
  `Papers.«arxiv-2605.25887».wbReconstruct`,
  `Papers.«arxiv-2605.25887».isWellBalancedReconstruction_wbReconstruct`: well-balanced
  reconstruction operator and proof of its exactness.
- `Papers.«arxiv-2605.25887».semiDiscreteWBFiniteVolumeRHS`,
  `Papers.«arxiv-2605.25887».semiDiscreteWBFiniteVolumeRHS_equilibrium_eq_zero`: semi-discrete
  well-balanced finite volume ODE right-hand side and its equilibrium theorem.

## Source correspondence

- `arXiv:2605.25887v2`, Section 2.2: `cellLeft`, `cellRight`, `cellMid`, `openCell`,
  `closedCell`, `quadNode`, `quadCellAvg`, `exactCellAvg`, `quadCellAvg_eval_poly_eq_exactCellAvg`.
- Section 2.2, Definition 2.1: `IsWellBalancedReconstruction`, `IsClosedCellWellBalanced`,
  `IsDualCellWellBalanced`.
- Section 2.2, Algorithm 1: `localStationary`, `wbFluctuation`, `wbReconstruct`,
  `IsZeroExactReconstruction`, `HasUniqueCellAvgRecovery`,
  `isWellBalancedReconstruction_wbReconstruct`.
- Section 2.2, eq. (2.15): `semiDiscreteWBFiniteVolumeRHS`,
  `semiDiscreteWBFiniteVolumeRHS_equilibrium_eq_zero`.
-/

public section

namespace Papers.arxiv_2605_25887

open NumericalAnalysis.FiniteVolume NumericalAnalysis.SummationByParts Quadrature

/-! ### Uniform One-Dimensional Spatial Mesh -/

/-- Left cell interface `x_{i - 1/2} = x₀ + (i - 1 / 2) Δx` on a uniform mesh with origin `x₀` and
width `Δx`. -/
noncomputable def cellLeft (x₀ dx : ℝ) (i : ℤ) : ℝ :=
  x₀ + cellLeftEdge dx i

/-- Right cell interface `x_{i + 1/2} = x₀ + (i + 1 / 2) Δx` on a uniform mesh with origin `x₀`
and width `Δx`. -/
noncomputable def cellRight (x₀ dx : ℝ) (i : ℤ) : ℝ :=
  x₀ + cellRightEdge dx i

/-- Cell center `x_i = x₀ + i Δx` on a uniform mesh with origin `x₀` and width `Δx`. -/
noncomputable def cellMid (x₀ dx : ℝ) (i : ℤ) : ℝ :=
  x₀ + cellCenter dx i

/-- Open primal cell `I_i = (x_{i - 1/2}, x_{i + 1/2})`. -/
noncomputable def openCell (x₀ dx : ℝ) (i : ℤ) : Set ℝ :=
  Set.Ioo (cellLeft x₀ dx i) (cellRight x₀ dx i)

/-- Closed primal cell `Ī_i = [x_{i - 1/2}, x_{i + 1/2}]`. -/
noncomputable def closedCell (x₀ dx : ℝ) (i : ℤ) : Set ℝ :=
  Set.Icc (cellLeft x₀ dx i) (cellRight x₀ dx i)

lemma cellLeft_def (x₀ dx : ℝ) (i : ℤ) :
    cellLeft x₀ dx i = x₀ + cellLeftEdge dx i := by rfl

lemma cellRight_def (x₀ dx : ℝ) (i : ℤ) :
    cellRight x₀ dx i = x₀ + cellRightEdge dx i := by rfl

lemma cellMid_def (x₀ dx : ℝ) (i : ℤ) :
    cellMid x₀ dx i = x₀ + cellCenter dx i := by rfl

lemma openCell_def (x₀ dx : ℝ) (i : ℤ) :
    openCell x₀ dx i = Set.Ioo (cellLeft x₀ dx i) (cellRight x₀ dx i) := by rfl

lemma closedCell_def (x₀ dx : ℝ) (i : ℤ) :
    closedCell x₀ dx i = Set.Icc (cellLeft x₀ dx i) (cellRight x₀ dx i) := by rfl

@[simp]
lemma cellLeft_zero_origin (dx : ℝ) (i : ℤ) : cellLeft 0 dx i = cellLeftEdge dx i := by
  rw [cellLeft_def, zero_add]

@[simp]
lemma cellRight_zero_origin (dx : ℝ) (i : ℤ) : cellRight 0 dx i = cellRightEdge dx i := by
  rw [cellRight_def, zero_add]

@[simp]
lemma cellMid_zero_origin (dx : ℝ) (i : ℤ) : cellMid 0 dx i = cellCenter dx i := by
  rw [cellMid_def, zero_add]

theorem cellLeft_eq (x₀ dx : ℝ) (i : ℤ) :
    cellLeft x₀ dx i = x₀ + ((i : ℝ) - 1 / 2) * dx := by
  rw [cellLeft_def, cellLeftEdge_def]

theorem cellRight_eq (x₀ dx : ℝ) (i : ℤ) :
    cellRight x₀ dx i = x₀ + ((i : ℝ) + 1 / 2) * dx := by
  rw [cellRight_def, cellRightEdge_def]

theorem cellMid_eq (x₀ dx : ℝ) (i : ℤ) :
    cellMid x₀ dx i = x₀ + (i : ℝ) * dx := by
  rw [cellMid_def, cellCenter_def]

/-- Shared interface identity `x_{i + 1/2} = x_{(i + 1) - 1/2}`. -/
theorem cellRight_eq_cellLeft_add_one (x₀ dx : ℝ) (i : ℤ) :
    cellRight x₀ dx i = cellLeft x₀ dx (i + 1) := by
  rw [cellRight_def, cellLeft_def, cellRightEdge_eq_succ_cellLeftEdge]

/-- Shared interface identity `x_{(i - 1) + 1/2} = x_{i - 1/2}`. -/
theorem cellRight_sub_one_eq_cellLeft (x₀ dx : ℝ) (i : ℤ) :
    cellRight x₀ dx (i - 1) = cellLeft x₀ dx i := by
  have h := cellRight_eq_cellLeft_add_one x₀ dx (i - 1)
  simpa using h

/-- Uniform cell width `x_{i + 1/2} - x_{i - 1/2} = Δx`. -/
@[simp]
theorem cellRight_sub_cellLeft (x₀ dx : ℝ) (i : ℤ) :
    cellRight x₀ dx i - cellLeft x₀ dx i = dx := by
  rw [cellRight_eq, cellLeft_eq]
  ring

/-- Dual cell width `x_{j + 1} - x_j = Δx`. -/
@[simp]
theorem cellMid_add_one_sub_cellMid (x₀ dx : ℝ) (j : ℤ) :
    cellMid x₀ dx (j + 1) - cellMid x₀ dx j = dx := by
  rw [cellMid_eq, cellMid_eq]
  push_cast
  ring

/-- For `0 < Δx`, `x_{i - 1/2} < x_{i + 1/2}`. -/
theorem cellLeft_lt_cellRight (x₀ : ℝ) {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    cellLeft x₀ dx i < cellRight x₀ dx i := by
  rw [cellLeft_def, cellRight_def]
  linarith [cellLeftEdge_lt_cellRightEdge hdx i]

/-- For `0 < Δx`, the cell center `x_i` lies strictly inside the open cell `I_i`. -/
theorem cellMid_mem_openCell (x₀ : ℝ) {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    cellMid x₀ dx i ∈ openCell x₀ dx i := by
  rw [openCell_def, Set.mem_Ioo, cellLeft_eq, cellMid_eq, cellRight_eq]
  constructor <;> linarith

/-- Left endpoint membership `x_{i - 1/2} ∈ Ī_i` for `0 ≤ Δx`. -/
theorem cellLeft_mem_closedCell (x₀ : ℝ) {dx : ℝ} (hdx : 0 ≤ dx) (i : ℤ) :
    cellLeft x₀ dx i ∈ closedCell x₀ dx i := by
  rw [closedCell_def, Set.mem_Icc, cellLeft_eq, cellRight_eq]
  exact ⟨le_rfl, by linarith⟩

/-- Right endpoint membership `x_{i + 1/2} ∈ Ī_i` for `0 ≤ Δx`. -/
theorem cellRight_mem_closedCell (x₀ : ℝ) {dx : ℝ} (hdx : 0 ≤ dx) (i : ℤ) :
    cellRight x₀ dx i ∈ closedCell x₀ dx i := by
  rw [closedCell_def, Set.mem_Icc, cellLeft_eq, cellRight_eq]
  exact ⟨by linarith, le_rfl⟩

/-- For `0 < Δx`, the topological closure of the open cell `I_i` is the closed cell `Ī_i`. -/
theorem closure_openCell (x₀ : ℝ) {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    closure (openCell x₀ dx i) = closedCell x₀ dx i := by
  rw [openCell_def, closedCell_def]
  exact closure_Ioo (cellLeft_lt_cellRight x₀ hdx i).ne

/-! ### Reference Quadrature Rules and Cell Averages -/

/-- Physical quadrature node `x_i^r = x_{i - 1/2} + α_r Δx` inside the `i`-th cell for a unit
quadrature rule `quad : Quadrature.UnitRule M`. -/
noncomputable def quadNode {M : ℕ} (x₀ dx : ℝ) (quad : UnitRule M) (i : ℤ)
    (r : Fin M) : ℝ :=
  cellLeft x₀ dx i + quad.nodes r * dx

lemma quadNode_def {M : ℕ} (x₀ dx : ℝ) (quad : UnitRule M) (i : ℤ) (r : Fin M) :
    quadNode x₀ dx quad i r = cellLeft x₀ dx i + quad.nodes r * dx := by rfl

lemma quadNode_apply {M : ℕ} (x₀ dx : ℝ) (quad : UnitRule M) (i : ℤ) (r : Fin M) :
    quadNode x₀ dx quad i r = cellLeft x₀ dx i + quad.nodes r * dx := by rfl

/-- For `0 ≤ Δx` and `quad.IsInUnitInterval`, every quadrature node `x_i^r` belongs to `Ī_i`. -/
theorem quadNode_mem_closedCell {M : ℕ} (x₀ : ℝ) {dx : ℝ} (hdx : 0 ≤ dx)
    {quad : UnitRule M} (hquad : quad.IsInUnitInterval) (i : ℤ) (r : Fin M) :
    quadNode x₀ dx quad i r ∈ closedCell x₀ dx i := by
  rcases hquad r with ⟨h0, h1⟩
  rw [closedCell_def, Set.mem_Icc, quadNode_apply, cellLeft_eq, cellRight_eq]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For the one-point Gauss-Legendre midpoint rule `gaussLegendreUnitRule 0`, the single quadrature
node in cell `i` is the cell center `x_i`. -/
@[simp]
theorem quadNode_gaussLegendreUnitRule_zero (x₀ dx : ℝ) (i : ℤ) (r : Fin 1) :
    quadNode x₀ dx (gaussLegendreUnitRule 0) i r = cellMid x₀ dx i := by
  rw [Fin.eq_zero r, quadNode_apply, gaussLegendreUnitRule_nodes,
    gaussLegendreUnitNodes_zero_zero, cellLeft_eq, cellMid_eq]
  ring

/-- Quadrature cell average `ū_i = ∑_{r = 1}^M ω_r • u(x_i^r)` on cell `i`, defined via
`Quadrature.UnitRule.eval`. -/
noncomputable def quadCellAvg {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ dx : ℝ) (quad : UnitRule M) (u : ℝ → E) (i : ℤ) : E :=
  quad.eval (fun τ ↦ u (cellLeft x₀ dx i + τ * dx))

lemma quadCellAvg_def {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ dx : ℝ) (quad : UnitRule M) (u : ℝ → E) (i : ℤ) :
    quadCellAvg x₀ dx quad u i = quad.eval (fun τ ↦ u (cellLeft x₀ dx i + τ * dx)) := by rfl

theorem quadCellAvg_apply {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ dx : ℝ) (quad : UnitRule M) (u : ℝ → E) (i : ℤ) :
    quadCellAvg x₀ dx quad u i =
      ∑ r : Fin M, quad.weights r • u (quadNode x₀ dx quad i r) := by
  rw [quadCellAvg_def, UnitRule.eval_apply]
  rfl

/-- Constant profiles are reproduced identically by `quadCellAvg` whenever `∑_r ω_r = 1`. -/
theorem quadCellAvg_const {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ dx : ℝ) {quad : UnitRule M} (hsum : ∑ r : Fin M, quad.weights r = 1) (c : E) (i : ℤ) :
    quadCellAvg x₀ dx quad (fun _ ↦ c) i = c := by
  rw [quadCellAvg_def, quad.eval_const, hsum, one_smul]

/-- Every quadrature rule exact of degree `d` reproduces constant profiles under `quadCellAvg`. -/
theorem quadCellAvg_const_of_isExactOfDegree {M d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ dx : ℝ) {quad : UnitRule M} (hdeg : quad.IsExactOfDegree d) (c : E) (i : ℤ) :
    quadCellAvg x₀ dx quad (fun _ ↦ c) i = c :=
  quadCellAvg_const x₀ dx hdeg.sum_weights c i

/-- One-point Gauss-Legendre (`gaussLegendreUnitRule 0`) cell average evaluates `u` at `x_i`. -/
@[simp]
theorem quadCellAvg_gaussLegendreUnitRule_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x₀ dx : ℝ) (u : ℝ → E) (i : ℤ) :
    quadCellAvg x₀ dx (gaussLegendreUnitRule 0) u i = u (cellMid x₀ dx i) := by
  rw [quadCellAvg_apply, Fin.sum_univ_one, quadNode_gaussLegendreUnitRule_zero,
    gaussLegendreUnitRule_zero_weights_zero, one_smul]

/-- Exact integral cell average `(1 / Δx) • ∫_{x_{i - 1/2}}^{x_{i + 1/2}} u(x) dx`. -/
noncomputable def exactCellAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ dx : ℝ) (u : ℝ → E) (i : ℤ) : E :=
  dx⁻¹ • ∫ x in cellLeft x₀ dx i..cellRight x₀ dx i, u x

lemma exactCellAvg_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ dx : ℝ) (u : ℝ → E) (i : ℤ) :
    exactCellAvg x₀ dx u i = dx⁻¹ • ∫ x in cellLeft x₀ dx i..cellRight x₀ dx i, u x := by rfl

/-- At `x₀ = 0`, `exactCellAvg` coincides with `NumericalAnalysis.FiniteVolume.cellAverageInt`. -/
@[simp]
theorem exactCellAvg_zero_origin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dx : ℝ) (u : ℝ → E) (i : ℤ) :
    exactCellAvg 0 dx u i = cellAverageInt dx u i := by
  rw [exactCellAvg_def, cellLeft_zero_origin, cellRight_zero_origin, cellAverageInt_def]

/-- Polynomial exactness of `quadCellAvg`: if `quad` is exact of degree `d` on `[0, 1]` and
`dx ≠ 0`, then `quadCellAvg` agrees identically with `exactCellAvg` on every real polynomial of
degree at most `d`. -/
theorem quadCellAvg_eval_poly_eq_exactCellAvg {M d : ℕ} {x₀ dx : ℝ} (hdx : dx ≠ 0)
    {quad : UnitRule M} (hdeg : quad.IsExactOfDegree d) {p : Polynomial ℝ} (hp : p.natDegree ≤ d)
    (i : ℤ) :
    quadCellAvg x₀ dx quad (fun x ↦ p.eval x) i = exactCellAvg x₀ dx (fun x ↦ p.eval x) i := by
  have hpoly := hdeg.evalInterval_poly (cellLeft x₀ dx i) dx hp
  have hedge : cellLeft x₀ dx i + dx = cellRight x₀ dx i := by
    linarith [cellRight_sub_cellLeft x₀ dx i]
  rw [exactCellAvg_def, ← hedge, ← hpoly, UnitRule.evalInterval_eq_smul_eval, smul_smul,
    inv_mul_cancel₀ hdx, one_smul, quadCellAvg_def]
  exact quad.eval_congr fun r ↦ by rw [mul_comm]

/-! ### Exactly Well-Balanced Reconstruction Operators -/

section Reconstruction

variable {E : Type*}

/-- Locality of a spatial reconstruction operator `P` with respect to cell stencils `S_i`:
`P_i(·; ū)` depends only on the values `{ū_j}_{j ∈ S_i}`. -/
def RespectsStencil (stencil : ℤ → Set ℤ) (P : ℤ → (ℤ → E) → ℝ → E) : Prop :=
  ∀ i : ℤ, ∀ uBar vBar : ℤ → E, (∀ j ∈ stencil i, uBar j = vBar j) →
    ∀ x : ℝ, P i uBar x = P i vBar x

/-- A cellwise reconstruction operator `P` is *exactly well-balanced* for a profile `uEq` with
respect to cell-averaging map `avg` if `P_i(x; avg uEq) = uEq(x)` for every cell `i ∈ ℤ` and every
`x ∈ I_i = (x_{i - 1/2}, x_{i + 1/2})`. -/
def IsWellBalancedReconstruction (x₀ dx : ℝ) (avg : (ℝ → E) → ℤ → E)
    (P : ℤ → (ℤ → E) → ℝ → E) (uEq : ℝ → E) : Prop :=
  ∀ i : ℤ, ∀ x ∈ openCell x₀ dx i, P i (avg uEq) x = uEq x

lemma isWellBalancedReconstruction_def (x₀ dx : ℝ) (avg : (ℝ → E) → ℤ → E)
    (P : ℤ → (ℤ → E) → ℝ → E) (uEq : ℝ → E) :
    IsWellBalancedReconstruction x₀ dx avg P uEq =
      ∀ i : ℤ, ∀ x ∈ openCell x₀ dx i, P i (avg uEq) x = uEq x := by rfl

@[simp]
lemma isWellBalancedReconstruction_iff {x₀ dx : ℝ} {avg : (ℝ → E) → ℤ → E}
    {P : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E} :
    IsWellBalancedReconstruction x₀ dx avg P uEq ↔
      ∀ i : ℤ, ∀ x ∈ openCell x₀ dx i, P i (avg uEq) x = uEq x := by rfl

/-- Closed-cell exact well-balancedness: `P_i(x; avg uEq) = uEq(x)` for every `i ∈ ℤ` and every
`x ∈ Ī_i = [x_{i - 1/2}, x_{i + 1/2}]`, including cell interfaces `x_{i ± 1/2}`. -/
def IsClosedCellWellBalanced (x₀ dx : ℝ) (avg : (ℝ → E) → ℤ → E)
    (P : ℤ → (ℤ → E) → ℝ → E) (uEq : ℝ → E) : Prop :=
  ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i, P i (avg uEq) x = uEq x

lemma isClosedCellWellBalanced_def (x₀ dx : ℝ) (avg : (ℝ → E) → ℤ → E)
    (P : ℤ → (ℤ → E) → ℝ → E) (uEq : ℝ → E) :
    IsClosedCellWellBalanced x₀ dx avg P uEq =
      ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i, P i (avg uEq) x = uEq x := by rfl

@[simp]
lemma isClosedCellWellBalanced_iff {x₀ dx : ℝ} {avg : (ℝ → E) → ℤ → E}
    {P : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E} :
    IsClosedCellWellBalanced x₀ dx avg P uEq ↔
      ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i, P i (avg uEq) x = uEq x := by rfl

/-- Closed-cell well-balancedness implies open-cell well-balancedness. -/
theorem IsClosedCellWellBalanced.isWellBalancedReconstruction {x₀ dx : ℝ}
    {avg : (ℝ → E) → ℤ → E} {P : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E}
    (h : IsClosedCellWellBalanced x₀ dx avg P uEq) :
    IsWellBalancedReconstruction x₀ dx avg P uEq :=
  fun i x hx ↦ h i x (Set.Ioo_subset_Icc_self hx)

/-- Dual-cell exact well-balancedness for Semi-Lagrangian interpolation: on every dual interval
`[x_j, x_{j+1}]`, both adjacent reconstructions `P_j` and `P_{j+1}` reproduce `uEq(x)`. -/
def IsDualCellWellBalanced (x₀ dx : ℝ) (avg : (ℝ → E) → ℤ → E)
    (P : ℤ → (ℤ → E) → ℝ → E) (uEq : ℝ → E) : Prop :=
  ∀ j : ℤ, ∀ x ∈ Set.Icc (cellMid x₀ dx j) (cellMid x₀ dx (j + 1)),
    P j (avg uEq) x = uEq x ∧ P (j + 1) (avg uEq) x = uEq x

lemma isDualCellWellBalanced_def (x₀ dx : ℝ) (avg : (ℝ → E) → ℤ → E)
    (P : ℤ → (ℤ → E) → ℝ → E) (uEq : ℝ → E) :
    IsDualCellWellBalanced x₀ dx avg P uEq =
      ∀ j : ℤ, ∀ x ∈ Set.Icc (cellMid x₀ dx j) (cellMid x₀ dx (j + 1)),
        P j (avg uEq) x = uEq x ∧ P (j + 1) (avg uEq) x = uEq x := by rfl

@[simp]
lemma isDualCellWellBalanced_iff {x₀ dx : ℝ} {avg : (ℝ → E) → ℤ → E}
    {P : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E} :
    IsDualCellWellBalanced x₀ dx avg P uEq ↔
      ∀ j : ℤ, ∀ x ∈ Set.Icc (cellMid x₀ dx j) (cellMid x₀ dx (j + 1)),
        P j (avg uEq) x = uEq x ∧ P (j + 1) (avg uEq) x = uEq x := by rfl

/-- Global exactness `P_i(x; avg uEq) = uEq(x)` for all `i ∈ ℤ` and `x ∈ ℝ`. -/
def IsGlobalWellBalanced (avg : (ℝ → E) → ℤ → E) (P : ℤ → (ℤ → E) → ℝ → E)
    (uEq : ℝ → E) : Prop :=
  ∀ i : ℤ, ∀ x : ℝ, P i (avg uEq) x = uEq x

lemma isGlobalWellBalanced_def (avg : (ℝ → E) → ℤ → E) (P : ℤ → (ℤ → E) → ℝ → E)
    (uEq : ℝ → E) :
    IsGlobalWellBalanced avg P uEq = ∀ i : ℤ, ∀ x : ℝ, P i (avg uEq) x = uEq x := by rfl

theorem IsGlobalWellBalanced.isClosedCellWellBalanced {avg : (ℝ → E) → ℤ → E}
    {P : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E} (h : IsGlobalWellBalanced avg P uEq)
    (x₀ dx : ℝ) : IsClosedCellWellBalanced x₀ dx avg P uEq :=
  fun i x _ ↦ h i x

theorem IsGlobalWellBalanced.isDualCellWellBalanced {avg : (ℝ → E) → ℤ → E}
    {P : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E} (h : IsGlobalWellBalanced avg P uEq)
    (x₀ dx : ℝ) : IsDualCellWellBalanced x₀ dx avg P uEq :=
  fun j x _ ↦ ⟨h j x, h (j + 1) x⟩

/-- Topological extension from open cells `I_i` to closed cells `Ī_i` (including interfaces
`x_{i ± 1/2}`): if `0 < Δx` and both `P_i(·; avg uEq)` and `uEq` are continuous on `Ī_i`, then
`IsWellBalancedReconstruction` implies `IsClosedCellWellBalanced`. -/
theorem IsWellBalancedReconstruction.isClosedCellWellBalanced [TopologicalSpace E] [T2Space E]
    {x₀ dx : ℝ} (hdx : 0 < dx) {avg : (ℝ → E) → ℤ → E}
    {P : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E}
    (hwb : IsWellBalancedReconstruction x₀ dx avg P uEq)
    (hPcont : ∀ i : ℤ, ContinuousOn (P i (avg uEq)) (closedCell x₀ dx i))
    (huCont : ∀ i : ℤ, ContinuousOn uEq (closedCell x₀ dx i)) :
    IsClosedCellWellBalanced x₀ dx avg P uEq := by
  intro i x hx
  have hxcl : x ∈ closure (openCell x₀ dx i) := by
    rwa [closure_openCell x₀ hdx i]
  have hne : (nhdsWithin x (openCell x₀ dx i)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have hsub : openCell x₀ dx i ⊆ closedCell x₀ dx i := Set.Ioo_subset_Icc_self
  have hP_lim : Filter.Tendsto (P i (avg uEq)) (nhdsWithin x (openCell x₀ dx i))
      (nhds (P i (avg uEq) x)) :=
    ((hPcont i x hx).mono hsub).tendsto
  have hu_lim : Filter.Tendsto uEq (nhdsWithin x (openCell x₀ dx i)) (nhds (uEq x)) :=
    ((huCont i x hx).mono hsub).tendsto
  have hev : P i (avg uEq) =ᶠ[nhdsWithin x (openCell x₀ dx i)] uEq :=
    eventuallyEq_nhdsWithin_of_eqOn (hwb i)
  exact @tendsto_nhds_unique E ℝ _ _ (P i (avg uEq)) (nhdsWithin x (openCell x₀ dx i))
    (P i (avg uEq) x) (uEq x) hne hP_lim (hu_lim.congr' hev.symm)

/-- Uniqueness of cell-average identification within a candidate family `family` of stationary
solutions: two members of `family` sharing the same cell average in cell `i` coincide. -/
def HasUniqueCellAvgRecovery (family : Set (ℝ → E)) (avg : (ℝ → E) → ℤ → E) : Prop :=
  ∀ i : ℤ, ∀ u₁ ∈ family, ∀ u₂ ∈ family, avg u₁ i = avg u₂ i → u₁ = u₂

lemma hasUniqueCellAvgRecovery_def (family : Set (ℝ → E)) (avg : (ℝ → E) → ℤ → E) :
    HasUniqueCellAvgRecovery family avg =
      ∀ i : ℤ, ∀ u₁ ∈ family, ∀ u₂ ∈ family, avg u₁ i = avg u₂ i → u₁ = u₂ := by rfl

end Reconstruction

/-! ### Castro-Gallardo-Parés Well-Balanced Reconstruction Operator -/

section AlgorithmOne

variable {E : Type*} [AddCommGroup E]

/-- A standard reconstruction operator `Q` is exact for the zero grid function if `Q_i(x; 0) = 0`
for every cell `i` and point `x`. -/
def IsZeroExactReconstruction (Q : ℤ → (ℤ → E) → ℝ → E) : Prop :=
  ∀ i : ℤ, ∀ x : ℝ, Q i 0 x = 0

lemma isZeroExactReconstruction_def (Q : ℤ → (ℤ → E) → ℝ → E) :
    IsZeroExactReconstruction Q = ∀ i : ℤ, ∀ x : ℝ, Q i 0 x = 0 := by rfl

@[simp]
lemma isZeroExactReconstruction_iff {Q : ℤ → (ℤ → E) → ℝ → E} :
    IsZeroExactReconstruction Q ↔ ∀ i : ℤ, ∀ x : ℝ, Q i 0 x = 0 := by rfl

/-- Local stationary selector: in cell `i`, select a profile `u_i^e ∈ family` whose cell average
in cell `i` equals `uBar i`, falling back to `0` if no such profile exists in `family`. -/
noncomputable def localStationary (family : Set (ℝ → E)) (avg : (ℝ → E) → ℤ → E)
    (uBar : ℤ → E) (i : ℤ) : ℝ → E := by
  classical
  exact if h : ∃ uLoc ∈ family, avg uLoc i = uBar i then h.choose else 0

/-- Cell-average fluctuation `v_j = uBar j - avg(u_i^e)_j` relative to the local stationary
profile `u_i^e` of cell `i`. -/
noncomputable def wbFluctuation (family : Set (ℝ → E)) (avg : (ℝ → E) → ℤ → E)
    (uBar : ℤ → E) (i j : ℤ) : E :=
  uBar j - avg (localStationary family avg uBar i) j

lemma wbFluctuation_def (family : Set (ℝ → E)) (avg : (ℝ → E) → ℤ → E)
    (uBar : ℤ → E) (i j : ℤ) :
    wbFluctuation family avg uBar i j =
      uBar j - avg (localStationary family avg uBar i) j := by rfl

/-- Well-balanced reconstruction operator `P_i(x; uBar) = u_i^e(x) + Q_i(x; {v_j})` built from
`localStationary` and a standard fluctuation reconstruction `Q`. -/
noncomputable def wbReconstruct (family : Set (ℝ → E)) (avg : (ℝ → E) → ℤ → E)
    (Q : ℤ → (ℤ → E) → ℝ → E) (i : ℤ) (uBar : ℤ → E) (x : ℝ) : E :=
  localStationary family avg uBar i x + Q i (wbFluctuation family avg uBar i) x

lemma wbReconstruct_def (family : Set (ℝ → E)) (avg : (ℝ → E) → ℤ → E)
    (Q : ℤ → (ℤ → E) → ℝ → E) (i : ℤ) (uBar : ℤ → E) (x : ℝ) :
    wbReconstruct family avg Q i uBar x =
      localStationary family avg uBar i x + Q i (wbFluctuation family avg uBar i) x := by rfl

/-- Under `HasUniqueCellAvgRecovery`, `localStationary` recovers `uEq` identically in every cell
`i` from its cell averages `avg uEq`. -/
theorem localStationary_eq_of_mem {family : Set (ℝ → E)} {avg : (ℝ → E) → ℤ → E}
    (huniq : HasUniqueCellAvgRecovery family avg) {uEq : ℝ → E} (huEq : uEq ∈ family) (i : ℤ) :
    localStationary family avg (avg uEq) i = uEq := by
  have hex : ∃ uLoc ∈ family, avg uLoc i = avg uEq i := ⟨uEq, huEq, rfl⟩
  unfold localStationary
  split
  · next h => exact huniq i _ h.choose_spec.1 uEq huEq h.choose_spec.2
  · next h => exact False.elim (h hex)

/-- At equilibrium cell averages `avg uEq`, every fluctuation `v_j` vanishes. -/
theorem wbFluctuation_eq_zero_of_mem {family : Set (ℝ → E)} {avg : (ℝ → E) → ℤ → E}
    (huniq : HasUniqueCellAvgRecovery family avg) {uEq : ℝ → E} (huEq : uEq ∈ family) (i : ℤ) :
    wbFluctuation family avg (avg uEq) i = 0 := by
  ext j
  rw [wbFluctuation_def, localStationary_eq_of_mem huniq huEq i, sub_self, Pi.zero_apply]

/-- If `Q` is exact for the zero function and `family` has unique cell-average recovery, then
`wbReconstruct` reproduces every `uEq ∈ family` globally. -/
theorem isGlobalWellBalanced_wbReconstruct {family : Set (ℝ → E)} {avg : (ℝ → E) → ℤ → E}
    {Q : ℤ → (ℤ → E) → ℝ → E} (hQ : IsZeroExactReconstruction Q)
    (huniq : HasUniqueCellAvgRecovery family avg) {uEq : ℝ → E} (huEq : uEq ∈ family) :
    IsGlobalWellBalanced avg (wbReconstruct family avg Q) uEq := by
  intro i x
  rw [wbReconstruct_def, localStationary_eq_of_mem huniq huEq i,
    wbFluctuation_eq_zero_of_mem huniq huEq i, hQ i x, add_zero]

/-- If `Q` is exact for the zero function and `family` has unique cell-average recovery, then
`wbReconstruct` satisfies `IsWellBalancedReconstruction` for every `uEq ∈ family`. -/
theorem isWellBalancedReconstruction_wbReconstruct (x₀ dx : ℝ) {family : Set (ℝ → E)}
    {avg : (ℝ → E) → ℤ → E} {Q : ℤ → (ℤ → E) → ℝ → E} (hQ : IsZeroExactReconstruction Q)
    (huniq : HasUniqueCellAvgRecovery family avg) {uEq : ℝ → E} (huEq : uEq ∈ family) :
    IsWellBalancedReconstruction x₀ dx avg (wbReconstruct family avg Q) uEq :=
  ((isGlobalWellBalanced_wbReconstruct hQ huniq huEq).isClosedCellWellBalanced x₀ dx
    ).isWellBalancedReconstruction

end AlgorithmOne

/-! ### General Semi-Discrete Well-Balanced Finite Volume Method -/

/-- Right-hand side of the general semi-discrete well-balanced finite volume ODE:
`-(1 / Δx)(F_{i+1/2} - F_{i-1/2}) + (1 / Δx)(F(u_i^e(x_{i+1/2})) - F(u_i^e(x_{i-1/2})))`
`+ ∑_{r = 1}^M ω_r (S(P_i(x_i^r), x_i^r) - S(u_i^e(x_i^r), x_i^r))`. -/
noncomputable def semiDiscreteWBFiniteVolumeRHS {M : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (x₀ dx : ℝ) (quad : UnitRule M) (flux : E → E) (source : E → ℝ → E)
    (numFlux : E → E → E) (P : ℤ → (ℤ → E) → ℝ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E)
    (uBar : ℤ → E) (i : ℤ) : E :=
  let xL := cellLeft x₀ dx i
  let xR := cellRight x₀ dx i
  let fRight := numFlux (P i uBar xR) (P (i + 1) uBar xR)
  let fLeft := numFlux (P (i - 1) uBar xL) (P i uBar xL);
  -(dx⁻¹ • (fRight - fLeft)) +
    dx⁻¹ • (flux (uLoc uBar i xR) - flux (uLoc uBar i xL)) +
    (∑ r : Fin M, quad.weights r •
      (source (P i uBar (quadNode x₀ dx quad i r)) (quadNode x₀ dx quad i r) -
        source (uLoc uBar i (quadNode x₀ dx quad i r)) (quadNode x₀ dx quad i r)))

/-- For any consistent numerical flux `numFlux` on `Ω`, any unit-interval quadrature rule `quad`,
and any stationary profile `uEq` taking values in `Ω`, if `P` is closed-cell well-balanced for
`uEq` and `uLoc (avg uEq) i = uEq`, then `{avg uEq}` is an exact equilibrium (`RHS = 0`) of
`semiDiscreteWBFiniteVolumeRHS`. -/
theorem semiDiscreteWBFiniteVolumeRHS_equilibrium_eq_zero {M : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {Ω : Set E} {x₀ dx : ℝ} (hdx : 0 ≤ dx) {quad : UnitRule M}
    (hquad : quad.IsInUnitInterval) {flux : E → E} (source : E → ℝ → E) {numFlux : E → E → E}
    (hcons : IsConsistentFlux Ω flux numFlux) {avg : (ℝ → E) → ℤ → E}
    {P : ℤ → (ℤ → E) → ℝ → E} {uLoc : (ℤ → E) → ℤ → ℝ → E} {uEq : ℝ → E}
    (hΩ : ∀ x : ℝ, uEq x ∈ Ω) (hwb : IsClosedCellWellBalanced x₀ dx avg P uEq)
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq) (i : ℤ) :
    semiDiscreteWBFiniteVolumeRHS x₀ dx quad flux source numFlux P uLoc (avg uEq) i = 0 := by
  unfold semiDiscreteWBFiniteVolumeRHS
  dsimp only
  have hxL_i : P i (avg uEq) (cellLeft x₀ dx i) = uEq (cellLeft x₀ dx i) :=
    hwb i _ (cellLeft_mem_closedCell x₀ hdx i)
  have hxR_i : P i (avg uEq) (cellRight x₀ dx i) = uEq (cellRight x₀ dx i) :=
    hwb i _ (cellRight_mem_closedCell x₀ hdx i)
  have hxR_succ : P (i + 1) (avg uEq) (cellRight x₀ dx i) = uEq (cellRight x₀ dx i) := by
    rw [cellRight_eq_cellLeft_add_one]
    exact hwb (i + 1) _ (cellLeft_mem_closedCell x₀ hdx (i + 1))
  have hxL_pred : P (i - 1) (avg uEq) (cellLeft x₀ dx i) = uEq (cellLeft x₀ dx i) := by
    rw [← cellRight_sub_one_eq_cellLeft]
    exact hwb (i - 1) _ (cellRight_mem_closedCell x₀ hdx (i - 1))
  have hsum0 : (∑ r : Fin M, quad.weights r •
      (source (P i (avg uEq) (quadNode x₀ dx quad i r)) (quadNode x₀ dx quad i r) -
        source (uLoc (avg uEq) i (quadNode x₀ dx quad i r)) (quadNode x₀ dx quad i r))) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hwb i _ (quadNode_mem_closedCell x₀ hdx hquad i r), huLoc i, sub_self, smul_zero]
  rw [hsum0, hxR_i, hxR_succ, hxL_pred, hxL_i, huLoc i,
    hcons _ (hΩ (cellRight x₀ dx i)), hcons _ (hΩ (cellLeft x₀ dx i)), add_zero,
    neg_add_cancel]

end Papers.arxiv_2605_25887

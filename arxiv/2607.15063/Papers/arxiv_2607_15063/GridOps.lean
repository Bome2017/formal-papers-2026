module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Huang, Eric Chung, Wing Tat Leung,
   "An Adaptive and Physics-Preserving Multiscale Method for Two-Phase Flow Simulations in
   High-Contrast Heterogeneous Porous Media", arXiv:2607.15063,
   https://arxiv.org/abs/2607.15063. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.CartesianIntegral
public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.RightInverse
public import Papers.arxiv_2607_15063.Mobility

/-!
# Permeability Fields, Grid Edge-Flux Geometry, Cancellation Identities, and Discrete Norms

This module formalizes the permeability fields, mobility-weighted effective permeability,
adaptive CEM error indicator, Cartesian cell-edge outward fluxes, interior-edge cancellation
identities, Dirichlet boundary normal pairing, and discrete cellwise $L^2$ and global
$L^\infty$ velocity norms on two-level nested Cartesian grids under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_15063.PermeabilityField`, `Papers.arxiv_2607_15063.effPerm`,
  `Papers.arxiv_2607_15063.invSqrtDiff`, `Papers.arxiv_2607_15063.adaptiveIndicator`:
  bounded positive absolute permeability, mobility-weighted effective permeability
  $\kappa_n = \lambda_t(S_w^n) K$, and inverse-square-root adaptive error indicator
  $\eta_n = \|(\kappa_i^H)^{-1/2} - (\kappa_n^H)^{-1/2}\|_{L^2(\Omega)}$.
* `Papers.arxiv_2607_15063.Dir2D`, `Papers.arxiv_2607_15063.edgeLength`,
  `Papers.arxiv_2607_15063.cellOutwardFlux`, `Papers.arxiv_2607_15063.isBdryEdge`,
  `Papers.arxiv_2607_15063.neighborIdx`, `Papers.arxiv_2607_15063.neighborCell`,
  `Papers.arxiv_2607_15063.neighborVal`: cell-edge geometry, outward normal fluxes, discrete
  divergence identity, and neighbor-cell involution across shared interior fine edges.
* `Papers.arxiv_2607_15063.sum_edgeLength_mul_weight_mul_cellOutwardFlux_eq_zero`,
  `Papers.arxiv_2607_15063.bdryDirichletForm`: global interior-edge flux cancellation for
  homogeneous no-flow velocities and Dirichlet boundary normal pairing $b_D(v, p^B)$.
* `Papers.arxiv_2607_15063.l2CellNorm`, `Papers.arxiv_2607_15063.cellCornerVelNorm`,
  `Papers.arxiv_2607_15063.linfVelNorm`: cell-subset $L^2$ norm and global $L^\infty(\Omega)$
  Euclidean velocity norm with pointwise spatial and edge-flux bounds.

## Source correspondence

* `main.tex` (`arXiv:2607.15063v1`), Section 2.2 (lines 155–203):
  effective permeability $\kappa = \lambda_t(S_w) K$, outward normal fluxes, and boundary-clamped
  neighbor values.
* `main.tex`, Section 3 (lines 219–226, 328–360): Dirichlet
  boundary form $b_D(v, p^B)$ and adaptive CEM indicator $\eta_n$.
-/

public section

noncomputable section

open FiniteElement.MixedCEM
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_15063

/-! ### 1. Permeability, Effective Mobility-Weighted Permeability, and Adaptive Indicator -/

/-- Bounded, strictly positive cellwise absolute permeability field $K \in Q_h$ on a two-level
nested Cartesian grid `G`. -/
structure PermeabilityField (G : NestedGrid2D) where
  /-- Cellwise absolute permeability $K(K^h)$. -/
  K : P0Space G.fineN1 G.fineN2
  /-- Uniform positive lower bound $K_{\min} > 0$. -/
  Kmin : ℝ
  /-- Uniform upper bound $K_{\max}$. -/
  Kmax : ℝ
  /-- Strict positivity of $K_{\min}$. -/
  Kmin_pos : 0 < Kmin
  /-- Pointwise lower bound $K_{\min} \le K_{i,j}$. -/
  Kmin_le : ∀ i j, Kmin ≤ K i j
  /-- Pointwise upper bound $K_{i,j} \le K_{\max}$. -/
  le_Kmax : ∀ i j, K i j ≤ Kmax

namespace PermeabilityField

variable {G : NestedGrid2D} (P : PermeabilityField G)

theorem K_pos (i : Fin G.fineN1) (j : Fin G.fineN2) : 0 < P.K i j :=
  P.Kmin_pos.trans_le (P.Kmin_le i j)

theorem K_nonneg (i : Fin G.fineN1) (j : Fin G.fineN2) : 0 ≤ P.K i j :=
  (P.K_pos i j).le

theorem K_ne_zero (i : Fin G.fineN1) (j : Fin G.fineN2) : P.K i j ≠ 0 :=
  (P.K_pos i j).ne'

theorem Kmin_le_Kmax : P.Kmin ≤ P.Kmax :=
  (P.Kmin_le ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩).trans
    (P.le_Kmax ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩)

theorem Kmax_pos : 0 < P.Kmax := P.Kmin_pos.trans_le P.Kmin_le_Kmax

end PermeabilityField

/-- Mobility-weighted effective permeability $\kappa = \lambda_t(S_w) K$ on the fine grid. -/
def effPerm (G : NestedGrid2D) (F : TwoPhaseFluid)
    (K Sw : P0Space G.fineN1 G.fineN2) : P0Space G.fineN1 G.fineN2 :=
  fun i j ↦ F.totalMob (Sw i j) * K i j

theorem effPerm_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (K Sw : P0Space G.fineN1 G.fineN2) :
    effPerm G F K Sw = fun i j ↦ F.totalMob (Sw i j) * K i j := by rfl

@[simp]
theorem effPerm_apply (G : NestedGrid2D) (F : TwoPhaseFluid)
    (K Sw : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    effPerm G F K Sw i j = F.totalMob (Sw i j) * K i j := by rfl

theorem effPerm_pos {G : NestedGrid2D} (F : TwoPhaseFluid)
    {K : P0Space G.fineN1 G.fineN2} (hK : ∀ i j, 0 < K i j)
    (Sw : P0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    0 < effPerm G F K Sw i j :=
  mul_pos (F.totalMob_pos (Sw i j)) (hK i j)

theorem mobMin_mul_le_effPerm {G : NestedGrid2D} (F : TwoPhaseFluid)
    {K : P0Space G.fineN1 G.fineN2} {Kmin : ℝ} (hK0 : 0 ≤ Kmin)
    (hKmin : ∀ i j, Kmin ≤ K i j) (Sw : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    F.mobMin * Kmin ≤ effPerm G F K Sw i j :=
  mul_le_mul (F.mobMin_le_totalMob (Sw i j)) (hKmin i j) hK0 (F.totalMob_pos (Sw i j)).le

theorem effPerm_le_mobMax_mul {G : NestedGrid2D} (F : TwoPhaseFluid)
    {K : P0Space G.fineN1 G.fineN2} {Kmax : ℝ} (hK0 : ∀ i j, 0 ≤ K i j)
    (hKmax : ∀ i j, K i j ≤ Kmax) {Sw : P0Space G.fineN1 G.fineN2}
    (hSw : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    effPerm G F K Sw i j ≤ F.mobMax * Kmax :=
  mul_le_mul (F.totalMob_le_mobMax (hSw i j)) (hKmax i j) (hK0 i j) F.mobMax_pos.le

theorem effPerm_bounds (G : NestedGrid2D) (F : TwoPhaseFluid) (P : PermeabilityField G)
    {Sw : P0Space G.fineN1 G.fineN2} (hSw : ∀ i j, Sw i j ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    F.mobMin * P.Kmin ≤ effPerm G F P.K Sw i j ∧
      effPerm G F P.K Sw i j ≤ F.mobMax * P.Kmax :=
  ⟨mobMin_mul_le_effPerm F P.Kmin_pos.le P.Kmin_le Sw i j,
    effPerm_le_mobMax_mul F P.K_nonneg P.le_Kmax hSw i j⟩

@[simp]
theorem swapPhases_effPerm (G : NestedGrid2D) (F : TwoPhaseFluid)
    (K Sw : P0Space G.fineN1 G.fineN2) :
    effPerm G F.swapPhases K (fun i j ↦ 1 - Sw i j) = effPerm G F K Sw := by
  funext i j
  simp [effPerm_apply]

/-- Inverse-square-root difference field $(\kappa_{\mathrm{old}})^{-1/2} -
(\kappa_{\mathrm{new}})^{-1/2}$ entering the adaptive CEM space-update indicator. -/
def invSqrtDiff (G : NestedGrid2D) (κOld κNew : P0Space G.fineN1 G.fineN2) :
    P0Space G.fineN1 G.fineN2 :=
  fun i j ↦ (Real.sqrt (κOld i j))⁻¹ - (Real.sqrt (κNew i j))⁻¹

theorem invSqrtDiff_def (G : NestedGrid2D) (κOld κNew : P0Space G.fineN1 G.fineN2) :
    invSqrtDiff G κOld κNew =
      fun i j ↦ (Real.sqrt (κOld i j))⁻¹ - (Real.sqrt (κNew i j))⁻¹ := by rfl

@[simp]
theorem invSqrtDiff_apply (G : NestedGrid2D) (κOld κNew : P0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) :
    invSqrtDiff G κOld κNew i j = (Real.sqrt (κOld i j))⁻¹ - (Real.sqrt (κNew i j))⁻¹ := by rfl

/-- Adaptive error indicator
$\eta_n = \|(\kappa_i^H)^{-1/2} - (\kappa_n^H)^{-1/2}\|_{L^2(\Omega)}$
monitoring saturation-induced variation of the mobility-weighted permeability field. -/
def adaptiveIndicator (G : NestedGrid2D) (κOld κNew : P0Space G.fineN1 G.fineN2) : ℝ :=
  l2PressureNormOn G G.fullCells (invSqrtDiff G κOld κNew)

theorem adaptiveIndicator_def (G : NestedGrid2D) (κOld κNew : P0Space G.fineN1 G.fineN2) :
    adaptiveIndicator G κOld κNew =
      l2PressureNormOn G G.fullCells
        (fun i j ↦ (Real.sqrt (κOld i j))⁻¹ - (Real.sqrt (κNew i j))⁻¹) := by rfl

theorem adaptiveIndicator_nonneg (G : NestedGrid2D) (κOld κNew : P0Space G.fineN1 G.fineN2) :
    0 ≤ adaptiveIndicator G κOld κNew :=
  l2PressureNormOn_nonneg G G.fullCells _

@[simp]
theorem adaptiveIndicator_self (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2) :
    adaptiveIndicator G κ κ = 0 := by
  have hz : invSqrtDiff G κ κ = 0 := by funext i j; simp
  rw [adaptiveIndicator, hz, l2PressureNormOn_def, l2PressureFormOn_zero_left, Real.sqrt_zero]

theorem adaptiveIndicator_comm (G : NestedGrid2D) (κ₁ κ₂ : P0Space G.fineN1 G.fineN2) :
    adaptiveIndicator G κ₁ κ₂ = adaptiveIndicator G κ₂ κ₁ := by
  have hneg : invSqrtDiff G κ₁ κ₂ = -invSqrtDiff G κ₂ κ₁ := by
    funext i j; simp [invSqrtDiff_apply]
  rw [adaptiveIndicator, adaptiveIndicator, hneg, l2PressureNormOn_def, l2PressureNormOn_def,
    l2PressureFormOn_neg_left, l2PressureFormOn_neg_right, neg_neg]

theorem adaptiveIndicator_triangle (G : NestedGrid2D)
    (κ₁ κ₂ κ₃ : P0Space G.fineN1 G.fineN2) :
    adaptiveIndicator G κ₁ κ₃ ≤ adaptiveIndicator G κ₁ κ₂ + adaptiveIndicator G κ₂ κ₃ := by
  have hsum : invSqrtDiff G κ₁ κ₃ = invSqrtDiff G κ₁ κ₂ + invSqrtDiff G κ₂ κ₃ := by
    funext i j; simp only [Pi.add_apply, invSqrtDiff_apply]; ring
  rw [adaptiveIndicator, hsum]
  exact l2PressureNormOn_add_le G G.fullCells _ _

/-! ### 2. Cell-Edge Geometry, Outward Fluxes, Interior Cancellation & Norms -/

/-- Four cardinal boundary directions of an axis-aligned 2D grid cell. -/
inductive Dir2D : Type
  | west
  | east
  | south
  | north
  deriving DecidableEq, Repr

/-- Explicit four-element `Fintype` structure on `Dir2D`. -/
instance instFintypeDir2D : Fintype Dir2D where
  elems :=
    Finset.cons .west (Finset.cons .east (Finset.cons .south {.north} (by decide)) (by decide))
      (by decide)
  complete d := by cases d <;> simp

namespace Dir2D

@[simp]
theorem sum_dir2D {M : Type*} [AddCommMonoid M] (g : Dir2D → M) :
    (∑ d : Dir2D, g d) = g .west + g .east + g .south + g .north := by
  change (Finset.cons .west
    (Finset.cons .east (Finset.cons .south {.north} (by decide)) (by decide))
      (by decide)).sum g = _
  simp only [Finset.sum_cons, Finset.sum_singleton]
  abel

/-- Opposite cardinal direction across an interior fine-grid edge. -/
def opposite : Dir2D → Dir2D
  | .west => .east
  | .east => .west
  | .south => .north
  | .north => .south

theorem opposite_def :
    opposite = fun d ↦ match d with
      | .west => .east | .east => .west | .south => .north | .north => .south := by rfl

@[simp] theorem opposite_west : Dir2D.west.opposite = .east := by rfl
@[simp] theorem opposite_east : Dir2D.east.opposite = .west := by rfl
@[simp] theorem opposite_south : Dir2D.south.opposite = .north := by rfl
@[simp] theorem opposite_north : Dir2D.north.opposite = .south := by rfl
@[simp] theorem opposite_opposite (d : Dir2D) : d.opposite.opposite = d := by cases d <;> rfl

/-- Normal coordinate axis (`0` for `west`/`east`, `1` for `south`/`north`). -/
def axis : Dir2D → Fin 2
  | .west => 0
  | .east => 0
  | .south => 1
  | .north => 1

theorem axis_def :
    axis = fun d ↦ match d with | .west | .east => 0 | .south | .north => 1 := by rfl

@[simp] theorem axis_west : Dir2D.west.axis = 0 := by rfl
@[simp] theorem axis_east : Dir2D.east.axis = 0 := by rfl
@[simp] theorem axis_south : Dir2D.south.axis = 1 := by rfl
@[simp] theorem axis_north : Dir2D.north.axis = 1 := by rfl

/-- Outer boundary side selector (`false` at $x_k = 0$, `true` at $x_k = L_k$) matching
`NestedGrid2D.isDirichlet`. -/
def side : Dir2D → Bool
  | .west => false
  | .east => true
  | .south => false
  | .north => true

theorem side_def :
    side = fun d ↦ match d with
      | .west => false | .east => true | .south => false | .north => true := by rfl

@[simp] theorem side_west : Dir2D.west.side = false := by rfl
@[simp] theorem side_east : Dir2D.east.side = true := by rfl
@[simp] theorem side_south : Dir2D.south.side = false := by rfl
@[simp] theorem side_north : Dir2D.north.side = true := by rfl

end Dir2D

/-- Geometric 1D measure $|F|$ of edge `d` of fine cell `(i, j)`. -/
def edgeLength (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) : ℝ :=
  match d with
  | .west | .east => G.fineWidth2 j
  | .south | .north => G.fineWidth1 i

theorem edgeLength_def (G : NestedGrid2D) :
    edgeLength G = fun i j d ↦ match d with
      | .west | .east => G.fineWidth2 j
      | .south | .north => G.fineWidth1 i := by rfl

@[simp] theorem edgeLength_west (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    edgeLength G i j .west = G.fineWidth2 j := by rfl
@[simp] theorem edgeLength_east (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    edgeLength G i j .east = G.fineWidth2 j := by rfl
@[simp] theorem edgeLength_south (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    edgeLength G i j .south = G.fineWidth1 i := by rfl
@[simp] theorem edgeLength_north (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    edgeLength G i j .north = G.fineWidth1 i := by rfl

theorem edgeLength_pos (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    0 < edgeLength G i j d := by
  cases d <;> [exact G.fineWidth2_pos j; exact G.fineWidth2_pos j;
    exact G.fineWidth1_pos i; exact G.fineWidth1_pos i]

theorem edgeLength_nonneg (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    0 ≤ edgeLength G i j d :=
  (edgeLength_pos G i j d).le

theorem edgeLength_le_fineMeshSize (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (d : Dir2D) : edgeLength G i j d ≤ G.fineMeshSize := by
  cases d <;> [exact G.fineWidth2_le_fineMeshSize j; exact G.fineWidth2_le_fineMeshSize j;
    exact G.fineWidth1_le_fineMeshSize i; exact G.fineWidth1_le_fineMeshSize i]

theorem sum_edgeLength (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (∑ d : Dir2D, edgeLength G i j d) = 2 * (G.fineWidth1 i + G.fineWidth2 j) := by
  rw [Dir2D.sum_dir2D]; simp; ring

/-- Outward normal flux $(u \cdot \mathbf{n})|_F$ of an `RT0Space` field across edge `d` of cell
`(i, j)`. -/
def cellOutwardFlux {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) (d : Dir2D) : ℝ :=
  match d with
  | .west => -u.xFlux i.castSucc j
  | .east => u.xFlux i.succ j
  | .south => -u.yFlux i j.castSucc
  | .north => u.yFlux i j.succ

theorem cellOutwardFlux_def {M₁ M₂ : ℕ} :
    cellOutwardFlux (M₁ := M₁) (M₂ := M₂) = fun u i j d ↦ match d with
      | .west => -u.xFlux i.castSucc j
      | .east => u.xFlux i.succ j
      | .south => -u.yFlux i j.castSucc
      | .north => u.yFlux i j.succ := by rfl

@[simp] theorem cellOutwardFlux_west {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    cellOutwardFlux u i j .west = -u.xFlux i.castSucc j := by rfl
@[simp] theorem cellOutwardFlux_east {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    cellOutwardFlux u i j .east = u.xFlux i.succ j := by rfl
@[simp] theorem cellOutwardFlux_south {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    cellOutwardFlux u i j .south = -u.yFlux i j.castSucc := by rfl
@[simp] theorem cellOutwardFlux_north {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    cellOutwardFlux u i j .north = u.yFlux i j.succ := by rfl

@[simp] theorem cellOutwardFlux_zero {M₁ M₂ : ℕ} (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    cellOutwardFlux (0 : RT0Space M₁ M₂) i j d = 0 := by cases d <;> simp

@[simp] theorem cellOutwardFlux_add {M₁ M₂ : ℕ} (u v : RT0Space M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    cellOutwardFlux (u + v) i j d = cellOutwardFlux u i j d + cellOutwardFlux v i j d := by
  cases d <;> simp <;> ring

@[simp] theorem cellOutwardFlux_neg {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    cellOutwardFlux (-u) i j d = -cellOutwardFlux u i j d := by
  cases d <;> simp

@[simp] theorem cellOutwardFlux_sub {M₁ M₂ : ℕ} (u v : RT0Space M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    cellOutwardFlux (u - v) i j d = cellOutwardFlux u i j d - cellOutwardFlux v i j d := by
  cases d <;> simp <;> ring

@[simp] theorem cellOutwardFlux_smul {M₁ M₂ : ℕ} (c : ℝ) (u : RT0Space M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    cellOutwardFlux (c • u) i j d = c * cellOutwardFlux u i j d := by
  cases d <;> simp

/-- Exact elementwise Gauss–Green identity relating edge outward fluxes to `RT0Space.divOp`:
$\sum_{d} |F_d| (u \cdot n_d) = |K^h_{i,j}| (\nabla \cdot u)_{i,j}$. -/
theorem sum_edgeLength_mul_cellOutwardFlux (G : NestedGrid2D)
    (u : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (∑ d : Dir2D, edgeLength G i j d * cellOutwardFlux u i j d) =
      G.cellArea i j * RT0Space.divOp G u i j := by
  have hw1 : G.fineWidth1 i ≠ 0 := (G.fineWidth1_pos i).ne'
  have hw2 : G.fineWidth2 j ≠ 0 := (G.fineWidth2_pos j).ne'
  rw [Dir2D.sum_dir2D, G.cellArea_def, RT0Space.divOp_apply]
  simp only [edgeLength_west, edgeLength_east, edgeLength_south, edgeLength_north,
    cellOutwardFlux_west, cellOutwardFlux_east, cellOutwardFlux_south, cellOutwardFlux_north]
  field_simp
  ring

/-- Boolean predicate identifying whether edge `d` of fine cell `(i, j)` lies on the outer
boundary $\partial \Omega$. -/
def isBdryEdge (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) : Bool :=
  match d with
  | .west => decide (i.1 = 0)
  | .east => decide (i.1 + 1 = G.fineN1)
  | .south => decide (j.1 = 0)
  | .north => decide (j.1 + 1 = G.fineN2)

theorem isBdryEdge_def (G : NestedGrid2D) :
    isBdryEdge G = fun i j d ↦ match d with
      | .west => decide (i.1 = 0)
      | .east => decide (i.1 + 1 = G.fineN1)
      | .south => decide (j.1 = 0)
      | .north => decide (j.1 + 1 = G.fineN2) := by rfl

@[simp] theorem isBdryEdge_west (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    isBdryEdge G i j .west = decide (i.1 = 0) := by rfl
@[simp] theorem isBdryEdge_east (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    isBdryEdge G i j .east = decide (i.1 + 1 = G.fineN1) := by rfl
@[simp] theorem isBdryEdge_south (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    isBdryEdge G i j .south = decide (j.1 = 0) := by rfl
@[simp] theorem isBdryEdge_north (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    isBdryEdge G i j .north = decide (j.1 + 1 = G.fineN2) := by rfl

/-- Adjacent fine cell across edge `d` of cell `(i, j)`, clamped to `(i, j)` when `d` lies on the
outer boundary $\partial \Omega$. -/
def neighborIdx {M₁ M₂ : ℕ} (i : Fin M₁) (j : Fin M₂) (d : Dir2D) : Fin M₁ × Fin M₂ :=
  match d with
  | .west =>
    if 0 < i.1 then (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, j) else (i, j)
  | .east =>
    if h : i.1 + 1 < M₁ then (⟨i.1 + 1, h⟩, j) else (i, j)
  | .south =>
    if 0 < j.1 then (i, ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) else (i, j)
  | .north =>
    if h : j.1 + 1 < M₂ then (i, ⟨j.1 + 1, h⟩) else (i, j)

/-- Neighbor fine cell on `G` across edge `d`. -/
abbrev neighborCell (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    Fin G.fineN1 × Fin G.fineN2 :=
  neighborIdx i j d

/-- Evaluation of a cellwise quantity on the neighbor across edge `d` (clamped to `S i j` on
outer boundary edges, matching $S_{w,\alpha}^{*,h}|_e = S_w^h|_{K^h}$ on
$\Gamma_{\mathrm{in}}$). -/
def neighborVal {α : Type*} {M₁ M₂ : ℕ} (S : Fin M₁ → Fin M₂ → α)
    (i : Fin M₁) (j : Fin M₂) (d : Dir2D) : α :=
  S (neighborIdx i j d).1 (neighborIdx i j d).2

theorem neighborVal_def {α : Type*} {M₁ M₂ : ℕ} (S : Fin M₁ → Fin M₂ → α) :
    neighborVal S = fun i j d ↦ S (neighborIdx i j d).1 (neighborIdx i j d).2 := by rfl

@[simp]
theorem neighborVal_apply {α : Type*} {M₁ M₂ : ℕ} (S : Fin M₁ → Fin M₂ → α)
    (i : Fin M₁) (j : Fin M₂) (d : Dir2D) :
    neighborVal S i j d = S (neighborIdx i j d).1 (neighborIdx i j d).2 := by rfl

theorem neighborCell_def (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    neighborCell G i j d = neighborIdx i j d := by rfl

theorem neighborVal_eq_neighborCell {α : Type*} (G : NestedGrid2D)
    (S : Fin G.fineN1 → Fin G.fineN2 → α) (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    neighborVal S i j d = S (neighborCell G i j d).1 (neighborCell G i j d).2 := by rfl

theorem neighborCell_of_isBdryEdge {G : NestedGrid2D} {i : Fin G.fineN1} {j : Fin G.fineN2}
    {d : Dir2D} (h : isBdryEdge G i j d = true) :
    neighborCell G i j d = (i, j) := by
  have hi := i.2
  have hj := j.2
  cases d <;> simp only [isBdryEdge, decide_eq_true_eq] at h <;>
    simp only [neighborCell, neighborIdx] <;> split_ifs with hc <;> first | rfl | omega

theorem neighborVal_of_isBdryEdge {α : Type*} {G : NestedGrid2D}
    (S : Fin G.fineN1 → Fin G.fineN2 → α) {i : Fin G.fineN1} {j : Fin G.fineN2} {d : Dir2D}
    (h : isBdryEdge G i j d = true) :
    neighborVal S i j d = S i j := by
  rw [neighborVal_apply]
  change S (neighborCell G i j d).1 (neighborCell G i j d).2 = S i j
  rw [neighborCell_of_isBdryEdge h]

theorem isBdryEdge_neighborCell_opposite {G : NestedGrid2D} {i : Fin G.fineN1} {j : Fin G.fineN2}
    {d : Dir2D} (h : isBdryEdge G i j d = false) :
    isBdryEdge G (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite = false := by
  have hi := i.2
  have hj := j.2
  cases d <;> simp only [isBdryEdge, decide_eq_false_iff_not] at h <;>
    simp only [neighborCell, neighborIdx, Dir2D.opposite] <;>
    split_ifs with hc <;> try omega
  all_goals simp only [isBdryEdge, decide_eq_false_iff_not]; omega

theorem neighborCell_opposite_of_not_bdry {G : NestedGrid2D} {i : Fin G.fineN1} {j : Fin G.fineN2}
    {d : Dir2D} (h : isBdryEdge G i j d = false) :
    neighborCell G (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite = (i, j) := by
  have hi := i.2
  have hj := j.2
  cases d <;> simp only [isBdryEdge, decide_eq_false_iff_not] at h <;>
    simp only [neighborCell, neighborIdx, Dir2D.opposite] <;>
    split_ifs <;> ext <;> simp at * <;> omega

theorem edgeLength_neighborCell_opposite {G : NestedGrid2D} {i : Fin G.fineN1} {j : Fin G.fineN2}
    {d : Dir2D} (h : isBdryEdge G i j d = false) :
    edgeLength G (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite =
      edgeLength G i j d := by
  have hi := i.2
  have hj := j.2
  cases d <;> simp only [isBdryEdge, decide_eq_false_iff_not] at h <;>
    simp only [neighborCell, neighborIdx, Dir2D.opposite] <;>
    split_ifs with hc <;> try omega
  all_goals simp

theorem cellOutwardFlux_neighborCell_opposite {G : NestedGrid2D}
    (u : RT0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2} {d : Dir2D}
    (h : isBdryEdge G i j d = false) :
    cellOutwardFlux u (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite =
      -cellOutwardFlux u i j d := by
  have hi := i.2
  have hj := j.2
  cases d
  · simp only [isBdryEdge_west, decide_eq_false_iff_not] at h
    have hpos : 0 < i.1 := Nat.pos_of_ne_zero h
    simp only [neighborCell, neighborIdx, ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn,
      Dir2D.opposite_west, cellOutwardFlux_east, cellOutwardFlux_west, neg_neg]
    have hfin : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin G.fineN1).succ =
        i.castSucc := Fin.ext (by simp; omega)
    rw [hfin]
  · simp only [isBdryEdge_east, decide_eq_false_iff_not] at h
    have hlt : i.1 + 1 < G.fineN1 := by omega
    simp only [neighborCell, neighborIdx, dite_eq_left_of_eq_true (eq_true hlt),
      Dir2D.opposite_east, cellOutwardFlux_west, cellOutwardFlux_east]
    have hfin : (⟨i.1 + 1, hlt⟩ : Fin G.fineN1).castSucc = i.succ := Fin.ext rfl
    rw [hfin]
  · simp only [isBdryEdge_south, decide_eq_false_iff_not] at h
    have hpos : 0 < j.1 := Nat.pos_of_ne_zero h
    simp only [neighborCell, neighborIdx, ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn,
      Dir2D.opposite_south, cellOutwardFlux_north, cellOutwardFlux_south, neg_neg]
    have hfin : (⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ : Fin G.fineN2).succ =
        j.castSucc := Fin.ext (by simp; omega)
    rw [hfin]
  · simp only [isBdryEdge_north, decide_eq_false_iff_not] at h
    have hlt : j.1 + 1 < G.fineN2 := by omega
    simp only [neighborCell, neighborIdx, dite_eq_left_of_eq_true (eq_true hlt),
      Dir2D.opposite_north, cellOutwardFlux_south, cellOutwardFlux_north]
    have hfin : (⟨j.1 + 1, hlt⟩ : Fin G.fineN2).castSucc = j.succ := Fin.ext rfl
    rw [hfin]

theorem cellOutwardFlux_eq_zero_of_isBdryEdge_of_mem_globalNoFlow {G : NestedGrid2D}
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ globalNoFlowSubmodule G)
    {i : Fin G.fineN1} {j : Fin G.fineN2} {d : Dir2D} (h : isBdryEdge G i j d = true) :
    cellOutwardFlux u i j d = 0 := by
  rw [mem_globalNoFlowSubmodule_iff] at hu
  cases d
  · simp only [isBdryEdge_west, decide_eq_true_eq] at h
    simp only [cellOutwardFlux_west, neg_eq_zero]
    by_contra hne
    have h0 := (hu.1 i.castSucc j hne).1
    simp [h] at h0
  · simp only [isBdryEdge_east, decide_eq_true_eq] at h
    simp only [cellOutwardFlux_east]
    by_contra hne
    have h1 := (hu.1 i.succ j hne).2
    simp [h] at h1
  · simp only [isBdryEdge_south, decide_eq_true_eq] at h
    simp only [cellOutwardFlux_south, neg_eq_zero]
    by_contra hne
    have h0 := (hu.2 i j.castSucc hne).1
    simp [h] at h0
  · simp only [isBdryEdge_north, decide_eq_true_eq] at h
    simp only [cellOutwardFlux_north]
    by_contra hne
    have h1 := (hu.2 i j.succ hne).2
    simp [h] at h1

/-- Global interior-edge cancellation: for any cell-edge weight `wEdge` taking equal values from
both sides of every shared interior fine edge and any homogeneous no-flow velocity
`u ∈ globalNoFlowSubmodule G`, the weighted edge-flux sum across the entire mesh vanishes. -/
theorem sum_edgeLength_mul_weight_mul_cellOutwardFlux_eq_zero {G : NestedGrid2D}
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ globalNoFlowSubmodule G)
    (wEdge : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ)
    (hsym : ∀ i j d, isBdryEdge G i j d = false →
      wEdge (neighborCell G i j d).1 (neighborCell G i j d).2 d.opposite = wEdge i j d) :
    (∑ i : Fin G.fineN1, ∑ j : Fin G.fineN2, ∑ d : Dir2D,
      edgeLength G i j d * wEdge i j d * cellOutwardFlux u i j d) = 0 := by
  let term : Fin G.fineN1 × Fin G.fineN2 × Dir2D → ℝ :=
    fun t ↦ edgeLength G t.1 t.2.1 t.2.2 * wEdge t.1 t.2.1 t.2.2 *
      cellOutwardFlux u t.1 t.2.1 t.2.2
  let swap : Fin G.fineN1 × Fin G.fineN2 × Dir2D → Fin G.fineN1 × Fin G.fineN2 × Dir2D :=
    fun t ↦ if isBdryEdge G t.1 t.2.1 t.2.2 then t
      else ((neighborCell G t.1 t.2.1 t.2.2).1, (neighborCell G t.1 t.2.1 t.2.2).2,
        t.2.2.opposite)
  have hinv : Function.Involutive swap := by
    rintro ⟨i, j, d⟩
    dsimp only [swap]
    by_cases hb : isBdryEdge G i j d = true
    · simp [hb]
    · simp only [Bool.not_eq_true] at hb
      have hb' := isBdryEdge_neighborCell_opposite hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hb', Dir2D.opposite_opposite]
      have hnb := neighborCell_opposite_of_not_bdry hb
      have hnb1 := congrArg Prod.fst hnb
      have hnb2 := congrArg Prod.snd hnb
      exact Prod.ext hnb1 (Prod.ext hnb2 rfl)
  have hneg : ∀ t, term (swap t) = -term t := by
    rintro ⟨i, j, d⟩
    dsimp only [swap, term]
    by_cases hb : isBdryEdge G i j d = true
    · simp [hb, cellOutwardFlux_eq_zero_of_isBdryEdge_of_mem_globalNoFlow hu hb]
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, edgeLength_neighborCell_opposite hb,
        hsym i j d hb, cellOutwardFlux_neighborCell_opposite u hb, mul_neg]
  have hbij : (∑ t : Fin G.fineN1 × Fin G.fineN2 × Dir2D, term (swap t)) =
      ∑ t : Fin G.fineN1 × Fin G.fineN2 × Dir2D, term t :=
    Equiv.sum_comp (Function.Involutive.toPerm swap hinv) term
  have hzero : (∑ t : Fin G.fineN1 × Fin G.fineN2 × Dir2D, term t) = 0 := by
    simp only [hneg, Finset.sum_neg_distrib] at hbij
    linarith
  simpa only [term, Fintype.sum_prod_type] using hzero

/-- Dirichlet boundary normal pairing $b_D(v, p^B) = \int_{\Gamma_D} p^B (v \cdot \mathbf{n})\,ds$
summed over outer boundary fine edges selected by `G.isDirichlet`. -/
def bdryDirichletForm (G : NestedGrid2D) (v : RT0Space G.fineN1 G.fineN2)
    (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) : ℝ :=
  ∑ i : Fin G.fineN1, ∑ j : Fin G.fineN2, ∑ d : Dir2D,
    if isBdryEdge G i j d ∧ G.isDirichlet d.axis d.side then
      edgeLength G i j d * pB i j d * cellOutwardFlux v i j d
    else 0

theorem bdryDirichletForm_def (G : NestedGrid2D) (v : RT0Space G.fineN1 G.fineN2)
    (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) :
    bdryDirichletForm G v pB =
      ∑ i : Fin G.fineN1, ∑ j : Fin G.fineN2, ∑ d : Dir2D,
        if isBdryEdge G i j d ∧ G.isDirichlet d.axis d.side then
          edgeLength G i j d * pB i j d * cellOutwardFlux v i j d
        else 0 := by rfl

@[simp] theorem bdryDirichletForm_zero_left (G : NestedGrid2D)
    (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) : bdryDirichletForm G 0 pB = 0 := by
  simp [bdryDirichletForm_def]

@[simp] theorem bdryDirichletForm_zero_right (G : NestedGrid2D) (v : RT0Space G.fineN1 G.fineN2) :
    bdryDirichletForm G v 0 = 0 := by simp [bdryDirichletForm_def]

theorem bdryDirichletForm_add_left (G : NestedGrid2D) (u v : RT0Space G.fineN1 G.fineN2)
    (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) :
    bdryDirichletForm G (u + v) pB =
      bdryDirichletForm G u pB + bdryDirichletForm G v pB := by
  simp only [bdryDirichletForm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp [mul_add]

theorem bdryDirichletForm_sub_right (G : NestedGrid2D) (v : RT0Space G.fineN1 G.fineN2)
    (p₁ p₂ : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) :
    bdryDirichletForm G v (p₁ - p₂) =
      bdryDirichletForm G v p₁ - bdryDirichletForm G v p₂ := by
  simp only [bdryDirichletForm_def, ← Finset.sum_sub_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> ring

theorem bdryDirichletForm_eq_zero_of_mem_globalNoFlow {G : NestedGrid2D}
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ globalNoFlowSubmodule G)
    (pB : Fin G.fineN1 → Fin G.fineN2 → Dir2D → ℝ) :
    bdryDirichletForm G v pB = 0 := by
  rw [bdryDirichletForm_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun d _ ↦ ?_
  split_ifs with h
  · simp [cellOutwardFlux_eq_zero_of_isBdryEdge_of_mem_globalNoFlow hv h.1]
  · rfl

/-- Cell-subset $L^2$ norm $\|S\|_{2,T}$ on a collection `T` of fine cells. -/
def l2CellNorm (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (S : P0Space G.fineN1 G.fineN2) : ℝ := l2PressureNormOn G T S

theorem l2CellNorm_def (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (S : P0Space G.fineN1 G.fineN2) :
    l2CellNorm G T S = l2PressureNormOn G T S := by rfl

@[simp] theorem l2CellNorm_apply (G : NestedGrid2D) (T : Finset (Fin G.fineN1 × Fin G.fineN2))
    (S : P0Space G.fineN1 G.fineN2) :
    l2CellNorm G T S = l2PressureNormOn G T S := by rfl

/-- Cellwise corner Euclidean velocity magnitude of an `RT0Space` vector field on cell
`(i, j)`. -/
def cellCornerVelNorm {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) : ℝ :=
  Real.sqrt (max (u.xFlux i.castSucc j ^ 2) (u.xFlux i.succ j ^ 2) +
    max (u.yFlux i j.castSucc ^ 2) (u.yFlux i j.succ ^ 2))

theorem cellCornerVelNorm_def {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    cellCornerVelNorm u i j =
      Real.sqrt (max (u.xFlux i.castSucc j ^ 2) (u.xFlux i.succ j ^ 2) +
        max (u.yFlux i j.castSucc ^ 2) (u.yFlux i j.succ ^ 2)) := by rfl

theorem cellCornerVelNorm_nonneg {M₁ M₂ : ℕ} (u : RT0Space M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    0 ≤ cellCornerVelNorm u i j := Real.sqrt_nonneg _

/-- Global $L^\infty(\Omega)$ Euclidean norm of the piecewise-affine $\mathrm{RT}_0$ velocity
realization `RT0Space.toField G u` across the domain `G.domain`. -/
def linfVelNorm (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ cellCornerVelNorm u p.1 p.2)

theorem linfVelNorm_def (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2) :
    linfVelNorm G u = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ cellCornerVelNorm u p.1 p.2) := by rfl

theorem cellCornerVelNorm_le_linfVelNorm (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) : cellCornerVelNorm u i j ≤ linfVelNorm G u :=
  Finset.le_sup' (fun p : Fin G.fineN1 × Fin G.fineN2 ↦ cellCornerVelNorm u p.1 p.2)
    (Finset.mem_univ (i, j))

theorem linfVelNorm_nonneg (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2) :
    0 ≤ linfVelNorm G u :=
  (cellCornerVelNorm_nonneg u ⟨0, G.fineN1_pos⟩ ⟨0, G.fineN2_pos⟩).trans
    (cellCornerVelNorm_le_linfVelNorm G u _ _)

@[simp] theorem linfVelNorm_zero (G : NestedGrid2D) : linfVelNorm G 0 = 0 := by
  apply le_antisymm _ (linfVelNorm_nonneg G 0)
  rw [linfVelNorm_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ by simp [cellCornerVelNorm_def]

/-- Pointwise Euclidean norm bound `‖RT0Space.toField G u x‖ ≤ linfVelNorm G u` across
$\mathbb{R}^2$ (in particular on `G.domain`). -/
theorem norm_toField_le_linfVelNorm (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖RT0Space.toField G u x‖ ≤ linfVelNorm G u := by
  by_cases hx : x ∈ ⋃ p : Fin G.fineN1 × Fin G.fineN2, G.fineCellSet p.1 p.2
  · obtain ⟨⟨i, j⟩, hij⟩ := Set.mem_iUnion.1 hx
    have hsq := RT0Space.norm_sq_toField_le_of_mem_fineCellSet G u hij
    have hcorner : ‖RT0Space.toField G u x‖ ≤ cellCornerVelNorm u i j := by
      rw [cellCornerVelNorm_def, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    exact hcorner.trans (cellCornerVelNorm_le_linfVelNorm G u i j)
  · rw [RT0Space.toField_of_notMem_iUnion G u hx, norm_zero]
    exact linfVelNorm_nonneg G u

/-- Directional inner-product bound `|⟪RT0Space.toField G u x, e⟫| ≤ linfVelNorm G u` for every
vector `e` with `‖e‖ ≤ 1`. -/
theorem abs_inner_toField_le_linfVelNorm (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (x e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ ≤ 1) :
    |⟪RT0Space.toField G u x, e⟫| ≤ linfVelNorm G u := by
  calc |⟪RT0Space.toField G u x, e⟫|
      ≤ ‖RT0Space.toField G u x‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ linfVelNorm G u * 1 :=
        mul_le_mul (norm_toField_le_linfVelNorm G u x) he (norm_nonneg _) (linfVelNorm_nonneg G u)
    _ = linfVelNorm G u := mul_one _

/-- Edge normal-flux bound `|cellOutwardFlux u i j d| ≤ linfVelNorm G u` on every fine edge. -/
theorem abs_cellOutwardFlux_le_linfVelNorm (G : NestedGrid2D) (u : RT0Space G.fineN1 G.fineN2)
    (i : Fin G.fineN1) (j : Fin G.fineN2) (d : Dir2D) :
    |cellOutwardFlux u i j d| ≤ linfVelNorm G u := by
  refine le_trans ?_ (cellCornerVelNorm_le_linfVelNorm G u i j)
  rw [cellCornerVelNorm_def, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
  apply Real.sqrt_le_sqrt
  cases d
  · simp only [cellOutwardFlux_west, neg_sq]
    linarith [le_max_left (u.xFlux i.castSucc j ^ 2) (u.xFlux i.succ j ^ 2),
      le_max_left (u.yFlux i j.castSucc ^ 2) (u.yFlux i j.succ ^ 2),
      sq_nonneg (u.yFlux i j.castSucc)]
  · simp only [cellOutwardFlux_east]
    linarith [le_max_right (u.xFlux i.castSucc j ^ 2) (u.xFlux i.succ j ^ 2),
      le_max_left (u.yFlux i j.castSucc ^ 2) (u.yFlux i j.succ ^ 2),
      sq_nonneg (u.yFlux i j.castSucc)]
  · simp only [cellOutwardFlux_south, neg_sq]
    linarith [le_max_left (u.xFlux i.castSucc j ^ 2) (u.xFlux i.succ j ^ 2),
      le_max_left (u.yFlux i j.castSucc ^ 2) (u.yFlux i j.succ ^ 2),
      sq_nonneg (u.xFlux i.castSucc j)]
  · simp only [cellOutwardFlux_north]
    linarith [le_max_left (u.xFlux i.castSucc j ^ 2) (u.xFlux i.succ j ^ 2),
      le_max_right (u.yFlux i j.castSucc ^ 2) (u.yFlux i j.succ ^ 2),
      sq_nonneg (u.xFlux i.castSucc j)]

end Papers.arxiv_2607_15063

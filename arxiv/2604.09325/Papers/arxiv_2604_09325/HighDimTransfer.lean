module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elise Bonnet-Weill, Virginie Ehrlacher,
   and Luca Nenna, "A reduced-order model for parametrized Optimal Transport problems",
   arXiv:2604.09325v1, https://arxiv.org/abs/2604.09325v1. Original paper copyright (c) 2026
   Elise Bonnet-Weill, Virginie Ehrlacher, Luca Nenna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09325.BasisLinearAlgebra
public import Papers.arxiv_2604_09325.HighFidelity

/-!
# Matrix-Free High-Dimensional ROM Assembly, Barycentric Maps, and 3D Color Transfer

Formalization of Sections 5.2 and 5.3 of Elise Bonnet-Weill, Virginie Ehrlacher, and Luca Nenna,
*A reduced-order model for parametrized Optimal Transport problems* (`arXiv:2604.09325v1`):
matrix-free assembly of the primal reduced-order cost vector and marginal constraint matrix without
forming the ambient $\mathcal{N}_x \mathcal{N}_y \times R$ snapshot matrix, $O(R \mathcal{N}_x)$
online barycentric transport map reconstruction from precomputed snapshot row moments and row
masses, and the 3D RGB color transfer problem with convex-combination target palettes, discrete
Monge pushforward ill-posedness, Kantorovich relaxation, strong duality, and Lipschitz continuity
in the palette weights.

## Main declarations (in `namespace Papers.arxiv_2604_09325`)

- **Matrix-free ROM assembly**: `primalSnapshotMatrix`,
  `primalSnapshotMatrix_mulVec`,
  `primalSnapshotMatrix_mulVec_eq_sum`,
  `primalSnapshotMatrix_mulVec_nonneg`,
  `transpose_primalSnapshotMatrix_mulVec_vecCol`,
  `transpose_primalSnapshotMatrix_mulVec_eq_hfPrimalVal`,
  `otRowSumBlock_mul_primalSnapshotMatrix`,
  `otColSumBlock_mul_primalSnapshotMatrix`,
  `otConstraintMatrix_mul_primalSnapshotMatrix`,
  `otConstraintMatrix_mulVec_primalSnapshotMatrix_mulVec`.
- **Barycentric transport map reconstruction**: `barycentricQuotient`,
  `le_barycentricQuotient`, `barycentricQuotient_le`,
  `barycentricQuotient_deterministic`, `barycentricFloorMap`,
  `one_le_barycentricQuotient_fin`, `barycentricQuotient_fin_le`,
  `barycentricFloorMap_mem_Icc`,
  `exists_fin_eq_barycentricFloorMap`,
  `barycentricFloorMap_deterministic`, `precomputedRowMoment`,
  `precomputedRowMass`, `precomputedRowMass_eq_paramSource`,
  `unvecCol_primalSnapshotMatrix_mulVec`,
  `barycentricQuotient_reconstructed`,
  `barycentricFloorMap_reconstructed`,
  `barycentricFloorMap_reconstructed_mem_Icc`.
- **3D color transfer, discrete Monge relaxation, and palette regularity**:
  `ColorGrid`, `card_colorGrid`,
  `colorTransferCost`, `colorTransferCost_nonneg`,
  `colorTransferCost_self`, `colorTransferCost_eq_zero_iff`,
  `colorTransferCost_comm`, `transpose_colorTransferCost`,
  `isSymm_colorTransferCost`, `norm_colorTransferCost_eq`,
  `IsDiscreteMongeMap`, `exists_no_discreteMongeMap_colorGrid`,
  `mongePlan`, `isMatrixTransportPlan_mongePlan`,
  `frobeniusInner_mongePlan`, `barycentricFloorMap_mongePlan`,
  `colorBarycentricMap`, `colorBarycentricMap_mongePlan`,
  `colorBarycentricMap_reconstructed`, `colorTransferParam`,
  `colorTransferTarget`, `colorTransferPrimalVal`,
  `colorTransferDualVal`, `colorTransferPrimalVal_eq_sInf_matrix`,
  `colorTransferDualVal_eq_sSup`,
  `exists_colorTransfer_optimal_plan`,
  `colorTransferPrimalVal_le_monge_cost`,
  `colorTransferPrimalVal_eq_colorTransferDualVal`,
  `colorTransferPrimalVal_eq_zero_iff`,
  `abs_colorTransferPrimalVal_sub_le`,
  `abs_colorTransferPrimalVal_sub_le_explicit`,
  `continuousOn_colorTransferPrimalVal`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2604.09325v1`):
- Section 5.2, primal snapshot matrix (lines 1588–1595): `primalSnapshotMatrix`,
  `primalSnapshotMatrix_mulVec`.
- `\label{eq: reduced cost}` (lines 1596–1602):
  `transpose_primalSnapshotMatrix_mulVec_vecCol`,
  `transpose_primalSnapshotMatrix_mulVec_eq_hfPrimalVal`.
- `\label{eq: reduced constraints}` (lines 1605–1611):
  `otRowSumBlock_mul_primalSnapshotMatrix`,
  `otColSumBlock_mul_primalSnapshotMatrix`,
  `otConstraintMatrix_mul_primalSnapshotMatrix`.
- `\label{subsubsection: build map T}` (lines 1615–1639): `barycentricQuotient`,
  `barycentricFloorMap`, `precomputedRowMoment`,
  `precomputedRowMass`, `unvecCol_primalSnapshotMatrix_mulVec`,
  `barycentricQuotient_reconstructed`,
  `barycentricFloorMap_reconstructed`.
- `\label{subsection: color transfer}` and `\label{eq: color transfer}` (lines 1640–1674):
  `ColorGrid`, `colorTransferCost`,
  `IsDiscreteMongeMap`, `exists_no_discreteMongeMap_colorGrid`,
  `mongePlan`, `isMatrixTransportPlan_mongePlan`,
  `frobeniusInner_mongePlan`, `colorBarycentricMap`,
  `colorTransferPrimalVal`, `colorTransferDualVal`,
  `colorTransferPrimalVal_eq_colorTransferDualVal`,
  `abs_colorTransferPrimalVal_sub_le`,
  `continuousOn_colorTransferPrimalVal`.

## Formalization Notes

1. In `\label{subsubsection: build map T}` (lines 1630–1633 of `arXiv:2604.09325v1`), the
   denominator of the first fraction in the two-line display includes an extraneous factor $j$
   ($\sum_j \sum_r \mathbf{p}_*^r(\boldsymbol{\alpha}) \mathbf{\Pi}_{*ij}(\boldsymbol{\alpha}_r)
   j$); the second line writes the intended row-mass denominator
   $\sum_r \mathbf{p}_*^r(\boldsymbol{\alpha}) (\sum_j \mathbf{\Pi}_{*ij}(\boldsymbol{\alpha}_r))$.
2. In `\label{subsection: color transfer}` (lines 1647–1657 of `arXiv:2604.09325v1`), transport
   maps and costs are written with ambient vector-space notation
   $T(\boldsymbol{\alpha}) : \mathbb{R}^{\mathcal{N}_x^3} \to \mathbb{R}^{\mathcal{N}_y^3}$ and
   $\mathbf{C} : \mathbb{R}^{\mathcal{N}_x^3 \times \mathcal{N}_y^3} \to \mathbb{R}_+$ while
   indexed over discrete 3D voxel grids, and the displayed Monge sum omits the source histogram
   weight $\boldsymbol{\mu}_i$ relaxed by $\langle \mathbf{\Pi}, \mathbf{C} \rangle$ in
   `\label{eq: color transfer}`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2604_09325

open ProbabilityTheory (IsProbDist isProbDist_iff)

/-! ### 1. Matrix-Free High-Dimensional ROM Assembly -/

section PrimalSnapshotMatrix
variable {ιx ιy ρ : Type*}

/-- Primal snapshot matrix $\widehat{\mathbf{W}} = (\boldsymbol{\pi}_1 \mid \cdots \mid
\boldsymbol{\pi}_R)$ stacking column-vectorized transport plans columnwise. -/
def primalSnapshotMatrix (πs : ρ → ιy × ιx → ℝ) : Matrix (ιy × ιx) ρ ℝ := colMatrix πs

theorem primalSnapshotMatrix_def (πs : ρ → ιy × ιx → ℝ) :
    primalSnapshotMatrix πs = colMatrix πs := rfl
@[simp, grind =] theorem primalSnapshotMatrix_apply (πs : ρ → ιy × ιx → ℝ) (q : ιy × ιx) (r : ρ) :
    primalSnapshotMatrix πs q r = πs r q := by
  rw [primalSnapshotMatrix_def, colMatrix_apply]
@[simp, grind =] theorem col_primalSnapshotMatrix (πs : ρ → ιy × ιx → ℝ) :
    (primalSnapshotMatrix πs).col = πs := by rw [primalSnapshotMatrix_def, col_colMatrix]

/-- Multiplying `primalSnapshotMatrix πs` by `p` evaluates entrywise to `∑ r, p r * πs r q`. -/
theorem primalSnapshotMatrix_mulVec [Fintype ρ] (πs : ρ → ιy × ιx → ℝ) (p : ρ → ℝ) :
    primalSnapshotMatrix πs *ᵥ p = fun q ↦ ∑ r, p r * πs r q := by
  rw [primalSnapshotMatrix_def, colMatrix_mulVec]

/-- Multiplying `primalSnapshotMatrix πs` by `p` forms `∑ r, p r • πs r`. -/
theorem primalSnapshotMatrix_mulVec_eq_sum [Fintype ρ] (πs : ρ → ιy × ιx → ℝ) (p : ρ → ℝ) :
    primalSnapshotMatrix πs *ᵥ p = ∑ r, p r • πs r := by
  rw [primalSnapshotMatrix_def, colMatrix_mulVec_eq_sum]

/-- Nonnegative reduced coordinates applied to entrywise nonnegative primal snapshots produce an
entrywise nonnegative reconstructed plan vector. -/
theorem primalSnapshotMatrix_mulVec_nonneg [Fintype ρ] {πs : ρ → ιy × ιx → ℝ} {p : ρ → ℝ}
    (hπs : ∀ r q, 0 ≤ πs r q) (hp : ∀ r, 0 ≤ p r) (q : ιy × ιx) :
    0 ≤ (primalSnapshotMatrix πs *ᵥ p) q := by
  rw [primalSnapshotMatrix_mulVec]; exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hp r) (hπs r q)

/-- Entry `r` of `(primalSnapshotMatrix πs)ᵀ *ᵥ Matrix.vecCol C` equals `Matrix.vecCol C ⬝ᵥ πs r`.
-/
theorem transpose_primalSnapshotMatrix_mulVec_vecCol [Fintype ιx] [Fintype ιy]
    (πs : ρ → ιy × ιx → ℝ) (C : Matrix ιx ιy ℝ) (r : ρ) :
    ((primalSnapshotMatrix πs)ᵀ *ᵥ Matrix.vecCol C) r = Matrix.vecCol C ⬝ᵥ πs r := by
  rw [primalSnapshotMatrix_def, transpose_colMatrix_mulVec, dotProduct_comm]
end PrimalSnapshotMatrix

section PrimalSnapshotROM
variable {κx κy ιx ιy ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
variable {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ}

/-- Matrix-free reduced cost identity: when each `πs r` is optimal at `αs r`,
`(primalSnapshotMatrix πs)ᵀ *ᵥ Matrix.vecCol C` stacks `hfPrimalVal C μ ν (αs r)`. -/
theorem transpose_primalSnapshotMatrix_mulVec_eq_hfPrimalVal {C : Matrix ιx ιy ℝ}
    (hopt : ∀ r, IsHFPrimalOptimal C μ ν (αs r) (πs r)) :
    (primalSnapshotMatrix πs)ᵀ *ᵥ Matrix.vecCol C = fun r ↦ hfPrimalVal C μ ν (αs r) := by
  ext r; rw [transpose_primalSnapshotMatrix_mulVec_vecCol, (hopt r).dotProduct_eq_hfPrimalVal]

/-- Matrix-free upper constraint block: when each `πs r` is high-fidelity primal feasible at
`αs r`, `otRowSumBlock ιx ιy * primalSnapshotMatrix πs` stacks `paramSource μ (αs r)`. -/
theorem otRowSumBlock_mul_primalSnapshotMatrix [DecidableEq ιx]
    (hfeas : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    otRowSumBlock ιx ιy * primalSnapshotMatrix πs =
      colMatrix (fun r ↦ paramSource μ (αs r)) := by
  ext i r
  have hmul : (otRowSumBlock ιx ιy * primalSnapshotMatrix πs) i r =
      (otRowSumBlock ιx ιy *ᵥ Matrix.vecCol (Matrix.unvecCol (πs r))) i := by
    rw [Matrix.vecCol_unvecCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [primalSnapshotMatrix_apply]
  rw [hmul, otRowSumBlock_mulVec_vecCol, colMatrix_apply]
  simpa only [Matrix.unvecCol_apply] using (isHFPrimalFeasible_iff.mp (hfeas r)).2.1 i

/-- Matrix-free lower constraint block: when each `πs r` is high-fidelity primal feasible at
`αs r`, `otColSumBlock ιx ιy * primalSnapshotMatrix πs` stacks `paramTarget ν (αs r)`. -/
theorem otColSumBlock_mul_primalSnapshotMatrix [DecidableEq ιy]
    (hfeas : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    otColSumBlock ιx ιy * primalSnapshotMatrix πs =
      colMatrix (fun r ↦ paramTarget ν (αs r)) := by
  ext j r
  have hmul : (otColSumBlock ιx ιy * primalSnapshotMatrix πs) j r =
      (otColSumBlock ιx ιy *ᵥ Matrix.vecCol (Matrix.unvecCol (πs r))) j := by
    rw [Matrix.vecCol_unvecCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [primalSnapshotMatrix_apply]
  rw [hmul, otColSumBlock_mulVec_vecCol, colMatrix_apply]
  simpa only [Matrix.unvecCol_apply] using (isHFPrimalFeasible_iff.mp (hfeas r)).2.2 j

/-- Matrix-free full constraint matrix identity: when each `πs r` is high-fidelity primal feasible
at `αs r`, `otConstraintMatrix ιx ιy * primalSnapshotMatrix πs` stacks `paramMarginals μ ν (αs r)`.
-/
theorem otConstraintMatrix_mul_primalSnapshotMatrix [DecidableEq ιx] [DecidableEq ιy]
    (hfeas : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    otConstraintMatrix ιx ιy * primalSnapshotMatrix πs =
      colMatrix (fun r ↦ paramMarginals μ ν (αs r)) := by
  ext (i | j) r
  · simpa only [Matrix.mul_apply, otConstraintMatrix_inl, colMatrix_apply,
      paramMarginals_apply_inl] using
      congrFun (congrFun (otRowSumBlock_mul_primalSnapshotMatrix hfeas) i) r
  · simpa only [Matrix.mul_apply, otConstraintMatrix_inr, colMatrix_apply,
      paramMarginals_apply_inr] using
      congrFun (congrFun (otColSumBlock_mul_primalSnapshotMatrix hfeas) j) r

/-- Applying `otConstraintMatrix ιx ιy` to `primalSnapshotMatrix πs *ᵥ p` yields the corresponding
linear combination of snapshot marginals. -/
theorem otConstraintMatrix_mulVec_primalSnapshotMatrix_mulVec [Fintype ρ]
    [DecidableEq ιx] [DecidableEq ιy]
    (hfeas : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) (p : ρ → ℝ) :
    otConstraintMatrix ιx ιy *ᵥ (primalSnapshotMatrix πs *ᵥ p) =
      ∑ r, p r • paramMarginals μ ν (αs r) := by
  rw [Matrix.mulVec_mulVec, otConstraintMatrix_mul_primalSnapshotMatrix hfeas,
    colMatrix_mulVec_eq_sum]
end PrimalSnapshotROM

/-! ### 2. Barycentric Transport Map Reconstruction -/

section BarycentricQuotient
variable {ιx ιy : Type*} [Fintype ιy]

/-- Conditional barycentric expectation `(∑ j, P i j * coord j) / (∑ j, P i j)` of `coord` along
row `i` of a transport plan `P`. -/
def barycentricQuotient (coord : ιy → ℝ) (P : Matrix ιx ιy ℝ) (i : ιx) : ℝ :=
  (∑ j : ιy, P i j * coord j) / (∑ j : ιy, P i j)

theorem barycentricQuotient_def (coord : ιy → ℝ) (P : Matrix ιx ιy ℝ) (i : ιx) :
    barycentricQuotient coord P i = (∑ j : ιy, P i j * coord j) / (∑ j : ιy, P i j) := rfl

/-- Lower convex-combination bound on `barycentricQuotient` when row `i` is nonnegative with
strictly positive total mass. -/
theorem le_barycentricQuotient {coord : ιy → ℝ} {P : Matrix ιx ιy ℝ} {i : ιx} {a : ℝ}
    (hnn : ∀ j, 0 ≤ P i j) (hpos : 0 < ∑ j, P i j) (hcoord : ∀ j, a ≤ coord j) :
    a ≤ barycentricQuotient coord P i := by
  rw [barycentricQuotient_def, le_div_iff₀ hpos, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hcoord j) (hnn j)

/-- Upper convex-combination bound on `barycentricQuotient` when row `i` is nonnegative with
strictly positive total mass. -/
theorem barycentricQuotient_le {coord : ιy → ℝ} {P : Matrix ιx ιy ℝ} {i : ιx} {b : ℝ}
    (hnn : ∀ j, 0 ≤ P i j) (hpos : 0 < ∑ j, P i j) (hcoord : ∀ j, coord j ≤ b) :
    barycentricQuotient coord P i ≤ b := by
  rw [barycentricQuotient_def, div_le_iff₀ hpos, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (hcoord j) (hnn j)

/-- Exact recovery of `coord (T i)` by `barycentricQuotient` on a row concentrated at `T i` with
nonzero mass `w`. -/
theorem barycentricQuotient_deterministic [DecidableEq ιy] (coord : ιy → ℝ)
    {P : Matrix ιx ιy ℝ} {w : ℝ} {T : ιx → ιy} {i : ιx}
    (hP : ∀ j, P i j = w * if j = T i then 1 else 0) (hw : w ≠ 0) :
    barycentricQuotient coord P i = coord (T i) := by
  have hnum : ∑ j : ιy, P i j * coord j = w * coord (T i) := by
    simp only [hP, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hden : ∑ j : ιy, P i j = w := by
    simp only [hP, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [barycentricQuotient_def, hnum, hden, mul_div_cancel_left₀ _ hw]
end BarycentricQuotient

section BarycentricFloorMap
variable {ιx : Type*} {Ny : ℕ}

/-- Discretized 1-indexed barycentric floor transport map
$\mathbf{T}_i = \lfloor (\sum_{j=1}^{\mathcal{N}_y} \mathbf{\Pi}_{ij} j) /
(\sum_{j=1}^{\mathcal{N}_y} \mathbf{\Pi}_{ij}) \rfloor$. -/
def barycentricFloorMap (P : Matrix ιx (Fin Ny) ℝ) (i : ιx) : ℤ :=
  ⌊barycentricQuotient (fun j : Fin Ny ↦ (j.val + 1 : ℝ)) P i⌋

theorem barycentricFloorMap_def (P : Matrix ιx (Fin Ny) ℝ) (i : ιx) :
    barycentricFloorMap P i = ⌊barycentricQuotient (fun j : Fin Ny ↦ (j.val + 1 : ℝ)) P i⌋ := rfl

/-- Lower bound `1 ≤ barycentricQuotient` for 1-indexed target coordinates when `0 < ∑ j, P i j`. -/
theorem one_le_barycentricQuotient_fin {P : Matrix ιx (Fin Ny) ℝ} {i : ιx}
    (hnn : ∀ j, 0 ≤ P i j) (hpos : 0 < ∑ j, P i j) :
    1 ≤ barycentricQuotient (fun j : Fin Ny ↦ (j.val + 1 : ℝ)) P i :=
  le_barycentricQuotient hnn hpos fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j.val]

/-- Upper bound `barycentricQuotient ≤ Ny` for 1-indexed target coordinates when `0 < ∑ j, P i j`.
-/
theorem barycentricQuotient_fin_le {P : Matrix ιx (Fin Ny) ℝ} {i : ιx}
    (hnn : ∀ j, 0 ≤ P i j) (hpos : 0 < ∑ j, P i j) :
    barycentricQuotient (fun j : Fin Ny ↦ (j.val + 1 : ℝ)) P i ≤ Ny :=
  barycentricQuotient_le hnn hpos fun j ↦ by exact_mod_cast Nat.succ_le_of_lt j.isLt

/-- Range safety: when row `i` is nonnegative with strictly positive row sum, `barycentricFloorMap`
lies in `[1, Ny]`. -/
theorem barycentricFloorMap_mem_Icc {P : Matrix ιx (Fin Ny) ℝ} {i : ιx}
    (hnn : ∀ j, 0 ≤ P i j) (hpos : 0 < ∑ j, P i j) :
    (1 : ℤ) ≤ barycentricFloorMap P i ∧ barycentricFloorMap P i ≤ (Ny : ℤ) := by
  rw [barycentricFloorMap_def]
  exact ⟨Int.le_floor.mpr (by simpa using one_le_barycentricQuotient_fin hnn hpos),
    by exact_mod_cast (Int.floor_le _).trans (barycentricQuotient_fin_le hnn hpos)⟩

/-- Every in-bounds `barycentricFloorMap P i` corresponds to a 0-indexed `j : Fin Ny` via
`(j.val : ℤ) + 1`. -/
theorem exists_fin_eq_barycentricFloorMap {P : Matrix ιx (Fin Ny) ℝ} {i : ιx}
    (hnn : ∀ j, 0 ≤ P i j) (hpos : 0 < ∑ j, P i j) :
    ∃ j : Fin Ny, (j.val : ℤ) + 1 = barycentricFloorMap P i := by
  obtain ⟨hlb, hub⟩ := barycentricFloorMap_mem_Icc hnn hpos
  have hsub : 0 ≤ barycentricFloorMap P i - 1 := by omega
  refine ⟨⟨(barycentricFloorMap P i - 1).toNat, by omega⟩, ?_⟩
  change (((barycentricFloorMap P i - 1).toNat : ℕ) : ℤ) + 1 = barycentricFloorMap P i
  rw [Int.toNat_of_nonneg hsub, sub_add_cancel]

/-- Exact recovery on deterministic graph plans: `P i j = μ i * (if j = T i then 1 else 0)` with
`0 < μ i` gives `barycentricFloorMap P i = (T i).val + 1`. -/
theorem barycentricFloorMap_deterministic {P : Matrix ιx (Fin Ny) ℝ} {μ : ιx → ℝ}
    {T : ιx → Fin Ny} {i : ιx}
    (hP : ∀ j, P i j = μ i * if j = T i then 1 else 0) (hμ : 0 < μ i) :
    barycentricFloorMap P i = (T i).val + 1 := by
  rw [barycentricFloorMap_def, barycentricQuotient_deterministic _ hP hμ.ne']
  exact_mod_cast Int.floor_intCast ((T i).val + 1 : ℤ)
end BarycentricFloorMap

section PrecomputedRowReconstruction

/-- Offline precomputed weighted row moment `∑ j, Ps r i j * coord j` of snapshot `Ps r`. -/
def precomputedRowMoment {ιx ιy ρ : Type*} [Fintype ιy]
    (coord : ιy → ℝ) (Ps : ρ → Matrix ιx ιy ℝ) (r : ρ) (i : ιx) : ℝ :=
  ∑ j : ιy, Ps r i j * coord j

theorem precomputedRowMoment_def {ιx ιy ρ : Type*} [Fintype ιy]
    (coord : ιy → ℝ) (Ps : ρ → Matrix ιx ιy ℝ) (r : ρ) (i : ιx) :
    precomputedRowMoment coord Ps r i = ∑ j : ιy, Ps r i j * coord j := rfl

/-- Offline precomputed row mass `∑ j, Ps r i j` of snapshot `Ps r` at source index `i`. -/
def precomputedRowMass {ιx ιy ρ : Type*} [Fintype ιy]
    (Ps : ρ → Matrix ιx ιy ℝ) (r : ρ) (i : ιx) : ℝ :=
  ∑ j : ιy, Ps r i j

theorem precomputedRowMass_def {ιx ιy ρ : Type*} [Fintype ιy]
    (Ps : ρ → Matrix ιx ιy ℝ) (r : ρ) (i : ιx) : precomputedRowMass Ps r i = ∑ j : ιy, Ps r i j :=
  rfl

/-- When `Ps r` is a matrix transport plan with source marginal `paramSource μ (αs r)`, its
precomputed row mass at `i` equals `paramSource μ (αs r) i`. -/
theorem precomputedRowMass_eq_paramSource
    {κx κy ιx ιy ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
    {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {αs : ρ → κx ⊕ κy → ℝ} {Ps : ρ → Matrix ιx ιy ℝ} {r : ρ}
    (hPs : IsMatrixTransportPlan (paramSource μ (αs r)) (paramTarget ν (αs r)) (Ps r)) (i : ιx) :
    precomputedRowMass Ps r i = paramSource μ (αs r) i := by
  rw [precomputedRowMass_def, hPs.row_sum]

/-- Unvectorizing `primalSnapshotMatrix (fun r ↦ Matrix.vecCol (Ps r)) *ᵥ p` recovers
`∑ r, p r • Ps r`. -/
theorem unvecCol_primalSnapshotMatrix_mulVec {ιx ιy ρ : Type*} [Fintype ρ]
    (Ps : ρ → Matrix ιx ιy ℝ) (p : ρ → ℝ) :
    Matrix.unvecCol (primalSnapshotMatrix (fun r ↦ Matrix.vecCol (Ps r)) *ᵥ p) =
      ∑ r : ρ, p r • Ps r := by
  ext i j
  rw [Matrix.unvecCol_apply, primalSnapshotMatrix_mulVec, Matrix.sum_apply]
  simp only [Matrix.vecCol_apply, Matrix.smul_apply, smul_eq_mul]

private lemma sum_smul_row_eq_precomputedRowMass {ιx ιy ρ : Type*} [Fintype ιy] [Fintype ρ]
    (Ps : ρ → Matrix ιx ιy ℝ) (p : ρ → ℝ) (i : ιx) :
    ∑ j : ιy, (∑ r : ρ, p r • Ps r) i j = ∑ r : ρ, p r * precomputedRowMass Ps r i := by
  calc
    ∑ j : ιy, (∑ r : ρ, p r • Ps r) i j = ∑ j : ιy, ∑ r : ρ, p r * Ps r i j :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    _ = ∑ r : ρ, p r * precomputedRowMass Ps r i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, precomputedRowMass_def]

/-- Online $O(R \mathcal{N}_x)$ reduction of `barycentricQuotient` for a reconstructed reduced
transport plan in terms of offline `precomputedRowMoment` and `precomputedRowMass`. -/
theorem barycentricQuotient_reconstructed {ιx ιy ρ : Type*} [Fintype ιy] [Fintype ρ]
    (coord : ιy → ℝ) (Ps : ρ → Matrix ιx ιy ℝ) (p : ρ → ℝ) (i : ιx) :
    barycentricQuotient coord
        (Matrix.unvecCol (primalSnapshotMatrix (fun r ↦ Matrix.vecCol (Ps r)) *ᵥ p)) i =
      (∑ r : ρ, p r * precomputedRowMoment coord Ps r i) /
        (∑ r : ρ, p r * precomputedRowMass Ps r i) := by
  rw [unvecCol_primalSnapshotMatrix_mulVec, barycentricQuotient_def,
    sum_smul_row_eq_precomputedRowMass]
  congr 1
  calc
    ∑ j : ιy, (∑ r : ρ, p r • Ps r) i j * coord j
        = ∑ j : ιy, ∑ r : ρ, p r * (Ps r i j * coord j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.sum_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    _ = ∑ r : ρ, p r * precomputedRowMoment coord Ps r i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, precomputedRowMoment_def]

/-- Online $O(R \mathcal{N}_x)$ formula for `barycentricFloorMap` of a reconstructed reduced
transport plan in terms of offline precomputed row moments and row masses. -/
theorem barycentricFloorMap_reconstructed {ιx ρ : Type*} {Ny : ℕ} [Fintype ρ]
    (Ps : ρ → Matrix ιx (Fin Ny) ℝ) (p : ρ → ℝ) (i : ιx) :
    barycentricFloorMap
        (Matrix.unvecCol (primalSnapshotMatrix (fun r ↦ Matrix.vecCol (Ps r)) *ᵥ p)) i =
      ⌊(∑ r : ρ, p r * precomputedRowMoment (fun j : Fin Ny ↦ (j.val + 1 : ℝ)) Ps r i) /
        (∑ r : ρ, p r * precomputedRowMass Ps r i)⌋ := by
  rw [barycentricFloorMap_def, barycentricQuotient_reconstructed]

/-- Range safety for the reconstructed barycentric floor map when `p` and `Ps` are entrywise
nonnegative and `∑ r, p r * precomputedRowMass Ps r i` is positive. -/
theorem barycentricFloorMap_reconstructed_mem_Icc {ιx ρ : Type*} {Ny : ℕ} [Fintype ρ]
    {Ps : ρ → Matrix ιx (Fin Ny) ℝ} {p : ρ → ℝ} {i : ιx}
    (hPs : ∀ r j, 0 ≤ Ps r i j) (hp : ∀ r, 0 ≤ p r)
    (hpos : 0 < ∑ r : ρ, p r * precomputedRowMass Ps r i) :
    (1 : ℤ) ≤ barycentricFloorMap
        (Matrix.unvecCol (primalSnapshotMatrix (fun r ↦ Matrix.vecCol (Ps r)) *ᵥ p)) i ∧
      barycentricFloorMap
        (Matrix.unvecCol (primalSnapshotMatrix (fun r ↦ Matrix.vecCol (Ps r)) *ᵥ p)) i ≤
          (Ny : ℤ) := by
  refine barycentricFloorMap_mem_Icc (fun j ↦ ?_) ?_
  · rw [unvecCol_primalSnapshotMatrix_mulVec, Matrix.sum_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hp r) (hPs r j)
  · rwa [unvecCol_primalSnapshotMatrix_mulVec, sum_smul_row_eq_precomputedRowMass]
end PrecomputedRowReconstruction

/-! ### 3. 3D RGB Color Transfer, Discrete Monge Relaxation, and Palette Regularity -/

section ColorGridAndCost

/-- Discrete 3D RGB color histogram grid `{0, ..., N - 1}³` of cardinality `N³`. -/
abbrev ColorGrid (N : ℕ) : Type := Fin N × Fin N × Fin N

/-- A 3D RGB grid of resolution `N` per channel has `N ^ 3` voxels. -/
theorem card_colorGrid (N : ℕ) : Fintype.card (ColorGrid N) = N ^ 3 := by simp [pow_three]

/-- Squared Euclidean 3D RGB transport cost matrix on `ColorGrid Nx × ColorGrid Ny`. -/
def colorTransferCost (Nx Ny : ℕ) : Matrix (ColorGrid Nx) (ColorGrid Ny) ℝ :=
  Matrix.of fun i j ↦
    ((i.1.val : ℝ) - j.1.val) ^ 2 + ((i.2.1.val : ℝ) - j.2.1.val) ^ 2 +
      ((i.2.2.val : ℝ) - j.2.2.val) ^ 2

theorem colorTransferCost_def (Nx Ny : ℕ) : colorTransferCost Nx Ny = Matrix.of fun i j ↦
    ((i.1.val : ℝ) - j.1.val) ^ 2 + ((i.2.1.val : ℝ) - j.2.1.val) ^ 2 +
      ((i.2.2.val : ℝ) - j.2.2.val) ^ 2 := rfl
@[simp, grind =] theorem colorTransferCost_apply (Nx Ny : ℕ)
    (i : ColorGrid Nx) (j : ColorGrid Ny) : colorTransferCost Nx Ny i j =
      ((i.1.val : ℝ) - j.1.val) ^ 2 + ((i.2.1.val : ℝ) - j.2.1.val) ^ 2 +
        ((i.2.2.val : ℝ) - j.2.2.val) ^ 2 := rfl

/-- Every entry of `colorTransferCost Nx Ny` is nonnegative. -/
theorem colorTransferCost_nonneg (Nx Ny : ℕ) (i : ColorGrid Nx) (j : ColorGrid Ny) :
    0 ≤ colorTransferCost Nx Ny i j := by rw [colorTransferCost_apply]; positivity

/-- The diagonal of `colorTransferCost N N` vanishes identically. -/
theorem colorTransferCost_self (N : ℕ) (i : ColorGrid N) :
    colorTransferCost N N i i = 0 := by simp

/-- On `ColorGrid N`, `colorTransferCost N N i j = 0` holds if and only if `i = j`. -/
theorem colorTransferCost_eq_zero_iff {N : ℕ} {i j : ColorGrid N} :
    colorTransferCost N N i j = 0 ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ colorTransferCost_self N i⟩
  rw [colorTransferCost_apply] at h
  have s1 := sq_nonneg ((i.1.val : ℝ) - j.1.val)
  have s2 := sq_nonneg ((i.2.1.val : ℝ) - j.2.1.val)
  have s3 := sq_nonneg ((i.2.2.val : ℝ) - j.2.2.val)
  have h1 : ((i.1.val : ℝ) - j.1.val) ^ 2 = 0 := by linarith
  have h2 : ((i.2.1.val : ℝ) - j.2.1.val) ^ 2 = 0 := by linarith
  have h3 : ((i.2.2.val : ℝ) - j.2.2.val) ^ 2 = 0 := by linarith
  exact Prod.ext (Fin.ext (by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp h1)))
    (Prod.ext (Fin.ext (by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp h2)))
      (Fin.ext (by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp h3))))

/-- Symmetry of `colorTransferCost` upon swapping source and target grids. -/
theorem colorTransferCost_comm (Nx Ny : ℕ) (i : ColorGrid Nx) (j : ColorGrid Ny) :
    colorTransferCost Nx Ny i j = colorTransferCost Ny Nx j i := by
  simp only [colorTransferCost_apply]; ring

/-- Transposing `colorTransferCost Nx Ny` yields `colorTransferCost Ny Nx`. -/
@[simp] theorem transpose_colorTransferCost (Nx Ny : ℕ) :
    (colorTransferCost Nx Ny)ᵀ = colorTransferCost Ny Nx := by
  ext j i; exact colorTransferCost_comm Nx Ny i j

/-- When `Nx = Ny = N`, `colorTransferCost N N` is a symmetric matrix. -/
theorem isSymm_colorTransferCost (N : ℕ) : (colorTransferCost N N).IsSymm :=
  transpose_colorTransferCost N N

open scoped Matrix.Norms.Elementwise in
/-- Exact elementwise $\ell_\infty$ norm `‖colorTransferCost N N‖ = 3 * (N - 1)²` for `N ≥ 1`. -/
theorem norm_colorTransferCost_eq (N : ℕ) [NeZero N] :
    ‖colorTransferCost N N‖ = 3 * ((N - 1 : ℕ) : ℝ) ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    rw [Real.norm_eq_abs, abs_of_nonneg (colorTransferCost_nonneg N N i j), colorTransferCost_apply]
    have hsq : ∀ a b : Fin N, ((a.val : ℝ) - b.val) ^ 2 ≤ ((N - 1 : ℕ) : ℝ) ^ 2 := fun a b ↦ by
      rw [sq_le_sq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N - 1)), abs_le]
      have ha : (a.val : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt a.isLt
      have hb : (b.val : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt b.isLt
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) a.val],
        by linarith [Nat.cast_nonneg (α := ℝ) b.val]⟩
    linarith [hsq i.1 j.1, hsq i.2.1 j.2.1, hsq i.2.2 j.2.2]
  · have hpos : 0 < N := NeZero.pos N
    let c0 : Fin N := ⟨0, hpos⟩
    let c1 : Fin N := ⟨N - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hval : ‖colorTransferCost N N (c0, c0, c0) (c1, c1, c1)‖ ≤ ‖colorTransferCost N N‖ :=
      Matrix.norm_apply_le_norm (colorTransferCost N N)
    rw [Real.norm_eq_abs, abs_of_nonneg (colorTransferCost_nonneg N N _ _),
      colorTransferCost_apply] at hval
    dsimp only [c0, c1] at hval
    linarith [show (((0 : ℕ) : ℝ) - ((N - 1 : ℕ) : ℝ)) ^ 2 +
        (((0 : ℕ) : ℝ) - ((N - 1 : ℕ) : ℝ)) ^ 2 +
        (((0 : ℕ) : ℝ) - ((N - 1 : ℕ) : ℝ)) ^ 2 = 3 * ((N - 1 : ℕ) : ℝ) ^ 2 by ring]
end ColorGridAndCost

section DiscreteMongeAndRelaxation

/-- Discrete Monge pushforward feasibility: `T : ιx → ιy` pushes `p` forward to `q` if
`∑ i ∈ {i | T i = j}, p i = q j` for every `j : ιy`. -/
def IsDiscreteMongeMap {ιx ιy : Type*} [Fintype ιx] [DecidableEq ιy]
    (p : ιx → ℝ) (q : ιy → ℝ) (T : ιx → ιy) : Prop :=
  ∀ j : ιy, ∑ i ∈ Finset.univ.filter (fun i ↦ T i = j), p i = q j

theorem isDiscreteMongeMap_def {ιx ιy : Type*} [Fintype ιx] [DecidableEq ιy]
    (p : ιx → ℝ) (q : ιy → ℝ) (T : ιx → ιy) : IsDiscreteMongeMap p q T =
      (∀ j : ιy, ∑ i ∈ Finset.univ.filter (fun i ↦ T i = j), p i = q j) := rfl
@[simp, grind =] theorem isDiscreteMongeMap_iff {ιx ιy : Type*} [Fintype ιx] [DecidableEq ιy]
    {p : ιx → ℝ} {q : ιy → ℝ} {T : ιx → ιy} : IsDiscreteMongeMap p q T ↔
      ∀ j : ιy, ∑ i ∈ Finset.univ.filter (fun i ↦ T i = j), p i = q j := Iff.rfl

/-- Characterization of `IsDiscreteMongeMap` via indicator sums over `ιx`. -/
theorem isDiscreteMongeMap_iff_sum_ite {ιx ιy : Type*} [Fintype ιx] [DecidableEq ιy]
    {p : ιx → ℝ} {q : ιy → ℝ} {T : ιx → ιy} :
    IsDiscreteMongeMap p q T ↔ ∀ j : ιy, ∑ i : ιx, (if T i = j then p i else 0) = q j := by
  simp only [isDiscreteMongeMap_iff, Finset.sum_filter]

/-- The identity map is a discrete Monge map from any histogram `p` to itself. -/
theorem isDiscreteMongeMap_id {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    IsDiscreteMongeMap p p id := by rw [isDiscreteMongeMap_iff_sum_ite]; intro j; simp

/-- Explicit witness on `ColorGrid 2` of two probability histograms `p, q` with empty discrete
Monge feasible set (`{T | IsDiscreteMongeMap p q T} = ∅`). -/
theorem exists_no_discreteMongeMap_colorGrid :
    ∃ (p q : ColorGrid 2 → ℝ), IsProbDist p ∧ IsProbDist q ∧
      {T : ColorGrid 2 → ColorGrid 2 | IsDiscreteMongeMap p q T} = ∅ := by
  let v₀ : ColorGrid 2 := (0, 0, 0)
  let v₁ : ColorGrid 2 := (1, 0, 0)
  have hv : v₀ ≠ v₁ := by decide
  let p : ColorGrid 2 → ℝ := fun i ↦ if i = v₀ then 1 else 0
  let q : ColorGrid 2 → ℝ := fun j ↦ (if j = v₀ then (1 / 2 : ℝ) else 0) +
    (if j = v₁ then (1 / 2 : ℝ) else 0)
  have hp : IsProbDist p :=
    isProbDist_iff.mpr ⟨fun i ↦ by dsimp only [p]; split_ifs <;> norm_num, by simp [p]⟩
  have hq : IsProbDist q := isProbDist_iff.mpr ⟨fun j ↦ by dsimp only [q]; positivity, by
    simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num⟩
  refine ⟨p, q, hp, hq, Set.eq_empty_iff_forall_notMem.mpr fun T hT ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isDiscreteMongeMap_iff] at hT
  let jStar : ColorGrid 2 := if T v₀ = v₀ then v₁ else v₀
  have hne : T v₀ ≠ jStar := by
    dsimp only [jStar]; split_ifs with h0
    · rw [h0]; exact hv
    · exact h0
  have hsum0 : ∑ i ∈ Finset.univ.filter (fun i ↦ T i = jStar), p i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_ne : i ≠ v₀ := fun h ↦ hne (h ▸ (Finset.mem_filter.mp hi).2)
      simp [p, hi_ne]
  have hq_half : q jStar = 1 / 2 := by
    by_cases h0 : T v₀ = v₀
    · simp [q, jStar, h0, hv.symm]
    · simp [q, jStar, h0, hv]
  linarith [hT jStar]

/-- Kantorovich coupling matrix `(i, j) ↦ if T i = j then p i else 0` induced by `T` and `p`. -/
def mongePlan {ιx ιy : Type*} [DecidableEq ιy] (p : ιx → ℝ) (T : ιx → ιy) : Matrix ιx ιy ℝ :=
  Matrix.of fun i j ↦ if T i = j then p i else 0

theorem mongePlan_def {ιx ιy : Type*} [DecidableEq ιy] (p : ιx → ℝ) (T : ιx → ιy) :
    mongePlan p T = Matrix.of fun i j ↦ if T i = j then p i else 0 := rfl
@[simp, grind =] theorem mongePlan_apply {ιx ιy : Type*} [DecidableEq ιy]
    (p : ιx → ℝ) (T : ιx → ιy) (i : ιx) (j : ιy) :
    mongePlan p T i j = if T i = j then p i else 0 := rfl

/-- Every discrete Monge map `T` transporting a probability distribution `p` to `q` induces a
feasible Kantorovich transport plan `mongePlan p T`. -/
theorem isMatrixTransportPlan_mongePlan {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] [DecidableEq ιy]
    {p : ιx → ℝ} {q : ιy → ℝ} {T : ιx → ιy}
    (hp : IsProbDist p) (hT : IsDiscreteMongeMap p q T) :
    IsMatrixTransportPlan p q (mongePlan p T) := by
  rw [isMatrixTransportPlan_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [mongePlan_apply]; split_ifs; exacts [hp.nonneg i, le_rfl]
  · simp [mongePlan_apply]
  · simpa only [mongePlan_apply] using isDiscreteMongeMap_iff_sum_ite.mp hT j

/-- `frobeniusInner (mongePlan p T) C` equals the source-weighted Monge transport cost
`∑ i, p i * C i (T i)`. -/
theorem frobeniusInner_mongePlan {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] [DecidableEq ιy]
    (p : ιx → ℝ) (T : ιx → ιy) (C : Matrix ιx ιy ℝ) :
    frobeniusInner (mongePlan p T) C = ∑ i : ιx, p i * C i (T i) := by
  rw [frobeniusInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mongePlan_apply, ite_mul]

/-- Exact recovery of `coord (T i)` by `barycentricQuotient` on `mongePlan p T` when `p i ≠ 0`. -/
theorem barycentricQuotient_mongePlan {ιx ιy : Type*} [Fintype ιy] [DecidableEq ιy]
    (coord : ιy → ℝ) {p : ιx → ℝ} (T : ιx → ιy) {i : ιx} (hp : p i ≠ 0) :
    barycentricQuotient coord (mongePlan p T) i = coord (T i) := by
  refine barycentricQuotient_deterministic coord (fun j ↦ ?_) hp
  by_cases h : T i = j
  · subst h; simp
  · have h' : j ≠ T i := Ne.symm h; simp [h, h']

/-- Exact recovery of `(T i).val + 1` by `barycentricFloorMap` on `mongePlan p T` when `0 < p i`. -/
theorem barycentricFloorMap_mongePlan {ιx : Type*} {Ny : ℕ}
    {p : ιx → ℝ} (T : ιx → Fin Ny) {i : ιx} (hp : 0 < p i) :
    barycentricFloorMap (mongePlan p T) i = (T i).val + 1 := by
  rw [barycentricFloorMap_def, barycentricQuotient_mongePlan _ T hp.ne']
  exact_mod_cast Int.floor_intCast ((T i).val + 1 : ℤ)

/-- Channelwise 1-indexed floor barycentric RGB map reconstructing a 3D color transfer map on
`ColorGrid Nx` from `P : Matrix (ColorGrid Nx) (ColorGrid Ny) ℝ`. -/
def colorBarycentricMap {Nx Ny : ℕ}
    (P : Matrix (ColorGrid Nx) (ColorGrid Ny) ℝ) (i : ColorGrid Nx) : ℤ × ℤ × ℤ :=
  (⌊barycentricQuotient (fun j : ColorGrid Ny ↦ (j.1.val + 1 : ℝ)) P i⌋,
   ⌊barycentricQuotient (fun j : ColorGrid Ny ↦ (j.2.1.val + 1 : ℝ)) P i⌋,
   ⌊barycentricQuotient (fun j : ColorGrid Ny ↦ (j.2.2.val + 1 : ℝ)) P i⌋)

theorem colorBarycentricMap_def {Nx Ny : ℕ}
    (P : Matrix (ColorGrid Nx) (ColorGrid Ny) ℝ) (i : ColorGrid Nx) :
    colorBarycentricMap P i =
      (⌊barycentricQuotient (fun j : ColorGrid Ny ↦ (j.1.val + 1 : ℝ)) P i⌋,
       ⌊barycentricQuotient (fun j : ColorGrid Ny ↦ (j.2.1.val + 1 : ℝ)) P i⌋,
       ⌊barycentricQuotient (fun j : ColorGrid Ny ↦ (j.2.2.val + 1 : ℝ)) P i⌋) := rfl

/-- Exact recovery of the 1-indexed 3D RGB coordinates of `T i` by `colorBarycentricMap` on
`mongePlan p T` whenever `0 < p i`. -/
theorem colorBarycentricMap_mongePlan {Nx Ny : ℕ}
    {p : ColorGrid Nx → ℝ} (T : ColorGrid Nx → ColorGrid Ny) {i : ColorGrid Nx} (hp : 0 < p i) :
    colorBarycentricMap (mongePlan p T) i =
      (((T i).1.val : ℤ) + 1, ((T i).2.1.val : ℤ) + 1, ((T i).2.2.val : ℤ) + 1) := by
  rw [colorBarycentricMap_def, barycentricQuotient_mongePlan _ T hp.ne',
    barycentricQuotient_mongePlan _ T hp.ne', barycentricQuotient_mongePlan _ T hp.ne']
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> exact_mod_cast Int.floor_intCast _

/-- Online $O(R \mathcal{N}_x^3)$ evaluation of `colorBarycentricMap` on a reconstructed reduced
3D transport plan via precomputed channelwise row moments and row masses. -/
theorem colorBarycentricMap_reconstructed {Nx Ny : ℕ} {ρ : Type*} [Fintype ρ]
    (Ps : ρ → Matrix (ColorGrid Nx) (ColorGrid Ny) ℝ) (p : ρ → ℝ) (i : ColorGrid Nx) :
    colorBarycentricMap
        (Matrix.unvecCol (primalSnapshotMatrix (fun r ↦ Matrix.vecCol (Ps r)) *ᵥ p)) i =
      (⌊(∑ r : ρ, p r * precomputedRowMoment (fun j : ColorGrid Ny ↦ (j.1.val + 1 : ℝ)) Ps r i) /
          (∑ r : ρ, p r * precomputedRowMass Ps r i)⌋,
       ⌊(∑ r : ρ, p r * precomputedRowMoment (fun j : ColorGrid Ny ↦ (j.2.1.val + 1 : ℝ)) Ps r i) /
          (∑ r : ρ, p r * precomputedRowMass Ps r i)⌋,
       ⌊(∑ r : ρ, p r * precomputedRowMoment (fun j : ColorGrid Ny ↦ (j.2.2.val + 1 : ℝ)) Ps r i) /
          (∑ r : ρ, p r * precomputedRowMass Ps r i)⌋) := by
  rw [colorBarycentricMap_def, barycentricQuotient_reconstructed,
    barycentricQuotient_reconstructed, barycentricQuotient_reconstructed]
end DiscreteMongeAndRelaxation

section ParametrizedColorTransfer

/-- Embedding `Sum.elim (fun _ : Unit ↦ 1) α` of target palette convex-combination weights
`α : Fin Ky → ℝ` into `Unit ⊕ Fin Ky → ℝ` with a single fixed source histogram. -/
def colorTransferParam {Ky : ℕ} (α : Fin Ky → ℝ) : Unit ⊕ Fin Ky → ℝ := Sum.elim (fun _ ↦ 1) α

theorem colorTransferParam_def {Ky : ℕ} (α : Fin Ky → ℝ) :
    colorTransferParam α = Sum.elim (fun _ ↦ 1) α := rfl
@[simp, grind =] theorem colorTransferParam_inl {Ky : ℕ} (α : Fin Ky → ℝ) (u : Unit) :
    colorTransferParam α (.inl u) = 1 := rfl
@[simp, grind =] theorem colorTransferParam_inr {Ky : ℕ} (α : Fin Ky → ℝ) (l : Fin Ky) :
    colorTransferParam α (.inr l) = α l := rfl

/-- `colorTransferParam α` lies in `paramSet Unit (Fin Ky)` iff `α` satisfies `IsProbDist`. -/
theorem colorTransferParam_mem_paramSet_iff {Ky : ℕ} {α : Fin Ky → ℝ} :
    colorTransferParam α ∈ paramSet Unit (Fin Ky) ↔ IsProbDist α := by
  rw [colorTransferParam_def, sumElim_mem_paramSet_iff]
  exact and_iff_right (isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩)

/-- The $\ell_\infty$ distance between embedded parameters equals `‖α - α'‖`. -/
@[simp] theorem norm_colorTransferParam_sub {Ky : ℕ} (α α' : Fin Ky → ℝ) :
    ‖colorTransferParam α - colorTransferParam α'‖ = ‖α - α'‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (α - α'))]
    rintro (u | l)
    · simp [norm_nonneg (α - α')]
    · simpa only [Pi.sub_apply, colorTransferParam_inr] using norm_le_pi_norm (α - α') l
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro l
    simpa only [Pi.sub_apply, colorTransferParam_inr] using
      norm_le_pi_norm (colorTransferParam α - colorTransferParam α') (.inr l)

/-- Convex-combination target color palette $\boldsymbol{\nu}(\boldsymbol{\alpha}) =
\sum_{l=1}^{K_y} \boldsymbol{\alpha}_l \boldsymbol{\nu}_l$. -/
def colorTransferTarget {Ny Ky : ℕ}
    (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) : ColorGrid Ny → ℝ :=
  fun j ↦ ∑ l : Fin Ky, α l * ν l j

theorem colorTransferTarget_def {Ny Ky : ℕ} (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) :
    colorTransferTarget ν α = fun j ↦ ∑ l : Fin Ky, α l * ν l j := rfl
@[simp, grind =] theorem colorTransferTarget_apply {Ny Ky : ℕ}
    (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) (j : ColorGrid Ny) :
    colorTransferTarget ν α j = ∑ l : Fin Ky, α l * ν l j := rfl
@[simp] theorem paramSource_colorTransferParam {Nx Ky : ℕ}
    (μ₀ : ColorGrid Nx → ℝ) (α : Fin Ky → ℝ) :
    paramSource (fun _ : Unit ↦ μ₀) (colorTransferParam α) = μ₀ := by ext i; simp
@[simp] theorem paramTarget_colorTransferParam {Ny Ky : ℕ}
    (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) :
    paramTarget ν (colorTransferParam α) = colorTransferTarget ν α := by ext j; simp

/-- Any convex combination of probability color palettes `ν` with weights `IsProbDist α` is a
probability distribution on `ColorGrid Ny`. -/
theorem isProbDist_colorTransferTarget {Ny Ky : ℕ}
    {ν : Fin Ky → ColorGrid Ny → ℝ} (hν : ∀ l, IsProbDist (ν l))
    {α : Fin Ky → ℝ} (hα : IsProbDist α) : IsProbDist (colorTransferTarget ν α) := by
  rw [← paramTarget_colorTransferParam]
  exact isProbDist_paramTarget hν (colorTransferParam_mem_paramSet_iff.mpr hα)

/-- Optimal Kantorovich primal cost of the parametrized 3D color transfer problem transporting a
fixed source histogram `μ₀` onto `colorTransferTarget ν α` under `colorTransferCost Nx Ny`. -/
def colorTransferPrimalVal {Nx Ny Ky : ℕ}
    (μ₀ : ColorGrid Nx → ℝ) (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) : ℝ :=
  hfPrimalVal (colorTransferCost Nx Ny) (fun _ : Unit ↦ μ₀) ν (colorTransferParam α)

theorem colorTransferPrimalVal_def {Nx Ny Ky : ℕ}
    (μ₀ : ColorGrid Nx → ℝ) (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) :
    colorTransferPrimalVal μ₀ ν α =
      hfPrimalVal (colorTransferCost Nx Ny) (fun _ : Unit ↦ μ₀) ν (colorTransferParam α) := rfl

/-- Optimal Kantorovich dual value of the parametrized 3D color transfer problem at weights `α`. -/
def colorTransferDualVal {Nx Ny Ky : ℕ}
    (μ₀ : ColorGrid Nx → ℝ) (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) : ℝ :=
  hfDualVal (colorTransferCost Nx Ny) (fun _ : Unit ↦ μ₀) ν (colorTransferParam α)

theorem colorTransferDualVal_def {Nx Ny Ky : ℕ}
    (μ₀ : ColorGrid Nx → ℝ) (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) :
    colorTransferDualVal μ₀ ν α =
      hfDualVal (colorTransferCost Nx Ny) (fun _ : Unit ↦ μ₀) ν (colorTransferParam α) := rfl

/-- Matrix formulation of `colorTransferPrimalVal` as the infimum of
`frobeniusInner P (colorTransferCost Nx Ny)` over transport plans between `μ₀` and
`colorTransferTarget ν α`. -/
theorem colorTransferPrimalVal_eq_sInf_matrix {Nx Ny Ky : ℕ}
    (μ₀ : ColorGrid Nx → ℝ) (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) :
    colorTransferPrimalVal μ₀ ν α =
      sInf ((fun P ↦ frobeniusInner P (colorTransferCost Nx Ny)) ''
        {P | IsMatrixTransportPlan μ₀ (colorTransferTarget ν α) P}) := by
  rw [colorTransferPrimalVal_def, hfPrimalVal_eq_sInf_matrix, paramSource_colorTransferParam,
    paramTarget_colorTransferParam]

/-- Dual supremum formula for `colorTransferDualVal` over Kantorovich dual potentials on
`ColorGrid Nx` and `ColorGrid Ny`. -/
theorem colorTransferDualVal_eq_sSup {Nx Ny Ky : ℕ}
    (μ₀ : ColorGrid Nx → ℝ) (ν : Fin Ky → ColorGrid Ny → ℝ) (α : Fin Ky → ℝ) :
    colorTransferDualVal μ₀ ν α = sSup ((fun p : (ColorGrid Nx → ℝ) × (ColorGrid Ny → ℝ) ↦
      p.1 ⬝ᵥ μ₀ + p.2 ⬝ᵥ colorTransferTarget ν α) ''
        {p | IsHFDualFeasible (colorTransferCost Nx Ny) p.1 p.2}) := by
  rw [colorTransferDualVal_def, hfDualVal_def, paramSource_colorTransferParam,
    paramTarget_colorTransferParam]

section ColorTransferDualityAndRegularity
variable {Nx Ny Ky : ℕ} {μ₀ : ColorGrid Nx → ℝ} {ν : Fin Ky → ColorGrid Ny → ℝ} {α α' : Fin Ky → ℝ}

/-- Attainment of `colorTransferPrimalVal` as a minimum over matrix transport plans. -/
theorem isLeast_colorTransferPrimalVal
    (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l)) (hα : IsProbDist α) :
    IsLeast ((fun P ↦ frobeniusInner P (colorTransferCost Nx Ny)) ''
      {P | IsMatrixTransportPlan μ₀ (colorTransferTarget ν α) P})
      (colorTransferPrimalVal μ₀ ν α) := by
  have hαp : colorTransferParam α ∈ paramSet Unit (Fin Ky) :=
    colorTransferParam_mem_paramSet_iff.mpr hα
  obtain ⟨π, hπ⟩ := exists_isHFPrimalOptimal (colorTransferCost Nx Ny) (fun _ ↦ hμ₀) hν hαp
  have hfeas : IsMatrixTransportPlan μ₀ (colorTransferTarget ν α) (Matrix.unvecCol π) := by
    simpa only [isHFPrimalFeasible_def, paramSource_colorTransferParam,
      paramTarget_colorTransferParam] using hπ.isHFPrimalFeasible
  have hval : frobeniusInner (Matrix.unvecCol π) (colorTransferCost Nx Ny) =
      colorTransferPrimalVal μ₀ ν α := by
    rw [frobeniusInner_comm, frobeniusInner_eq_vecCol_dotProduct,
      Matrix.vecCol_unvecCol, colorTransferPrimalVal_def, hπ.dotProduct_eq_hfPrimalVal]
  refine ⟨⟨Matrix.unvecCol π, hfeas, hval⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩; dsimp only
  rw [← hval, frobeniusInner_comm, frobeniusInner_eq_vecCol_dotProduct,
    Matrix.vecCol_unvecCol, frobeniusInner_comm P,
    frobeniusInner_eq_vecCol_dotProduct]
  refine hπ.le_dotProduct (isHFPrimalFeasible_vecCol_iff.mpr ?_)
  rw [paramSource_colorTransferParam, paramTarget_colorTransferParam]; exact hP

/-- Existence of an optimal 3D color transfer coupling matrix achieving `colorTransferPrimalVal`. -/
theorem exists_colorTransfer_optimal_plan
    (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l)) (hα : IsProbDist α) :
    ∃ P : Matrix (ColorGrid Nx) (ColorGrid Ny) ℝ,
      IsMatrixTransportPlan μ₀ (colorTransferTarget ν α) P ∧
        frobeniusInner P (colorTransferCost Nx Ny) = colorTransferPrimalVal μ₀ ν α ∧
        ∀ P', IsMatrixTransportPlan μ₀ (colorTransferTarget ν α) P' →
          frobeniusInner P (colorTransferCost Nx Ny) ≤
            frobeniusInner P' (colorTransferCost Nx Ny) := by
  obtain ⟨⟨P, hP, hval⟩, hmin⟩ := isLeast_colorTransferPrimalVal hμ₀ hν hα
  dsimp only at hval
  exact ⟨P, hP, hval, fun P' hP' ↦ by rw [hval]; exact hmin ⟨P', hP', rfl⟩⟩

/-- Relaxation bound: `colorTransferPrimalVal` lower-bounds the weighted Monge transport cost of
any feasible discrete Monge map `T` from `μ₀` to `colorTransferTarget ν α`. -/
theorem colorTransferPrimalVal_le_monge_cost {T : ColorGrid Nx → ColorGrid Ny}
    (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l)) (hα : IsProbDist α)
    (hT : IsDiscreteMongeMap μ₀ (colorTransferTarget ν α) T) :
    colorTransferPrimalVal μ₀ ν α ≤
      ∑ i : ColorGrid Nx, μ₀ i * colorTransferCost Nx Ny i (T i) := by
  rw [← frobeniusInner_mongePlan]
  exact (isLeast_colorTransferPrimalVal hμ₀ hν hα).2
    ⟨mongePlan μ₀ T, isMatrixTransportPlan_mongePlan hμ₀ hT, rfl⟩

/-- Strong Kantorovich duality for the parametrized 3D color transfer problem. -/
theorem colorTransferPrimalVal_eq_colorTransferDualVal
    (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l)) (hα : IsProbDist α) :
    colorTransferPrimalVal μ₀ ν α = colorTransferDualVal μ₀ ν α :=
  hfPrimalVal_eq_hfDualVal (colorTransferCost Nx Ny) (fun _ ↦ hμ₀) hν
    (colorTransferParam_mem_paramSet_iff.mpr hα)

/-- Nonnegativity of the optimal 3D color transfer cost. -/
theorem colorTransferPrimalVal_nonneg
    (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l)) (hα : IsProbDist α) :
    0 ≤ colorTransferPrimalVal μ₀ ν α := by
  obtain ⟨P, hP, hval, -⟩ := exists_colorTransfer_optimal_plan hμ₀ hν hα
  rw [← hval]
  exact frobeniusInner_nonneg_of_nonneg hP.nonneg (colorTransferCost_nonneg Nx Ny)

open scoped Matrix.Norms.Elementwise in
/-- Quantitative Lipschitz bound on `colorTransferPrimalVal μ₀ ν` in the palette weights `α`:
because `μ₀` is fixed, only the target dual potential norm `2 * ‖C‖` enters. -/
theorem abs_colorTransferPrimalVal_sub_le
    (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l)) (hα : IsProbDist α) (hα' : IsProbDist α') :
    |colorTransferPrimalVal μ₀ ν α - colorTransferPrimalVal μ₀ ν α'| ≤
      2 * ‖colorTransferCost Nx Ny‖ * (Ky : ℝ) * ‖α - α'‖ := by
  have hαp : colorTransferParam α ∈ paramSet Unit (Fin Ky) :=
    colorTransferParam_mem_paramSet_iff.mpr hα
  have hαp' : colorTransferParam α' ∈ paramSet Unit (Fin Ky) :=
    colorTransferParam_mem_paramSet_iff.mpr hα'
  obtain ⟨φ, ψ, hopt, -, -, hψ, -⟩ :=
    exists_isHFDualOptimal_symm_bounds (colorTransferCost Nx Ny) (fun _ ↦ hμ₀) hν hαp
  obtain ⟨φ', ψ', hopt', -, -, hψ', -⟩ :=
    exists_isHFDualOptimal_symm_bounds (colorTransferCost Nx Ny) (fun _ ↦ hμ₀) hν hαp'
  have hbase := abs_hfPrimalVal_sub_le_of_isHFDualOptimal (fun _ ↦ hμ₀) hν hαp hαp' hopt hopt'
  rw [← colorTransferPrimalVal_def, ← colorTransferPrimalVal_def,
    paramSource_colorTransferParam, paramSource_colorTransferParam, sub_self, l1Norm_zero,
    mul_zero, zero_add] at hbase
  have htgt := l1Norm_paramTarget_sub_le hν (colorTransferParam α) (colorTransferParam α')
  rw [Fintype.card_fin, norm_colorTransferParam_sub] at htgt
  calc
    |colorTransferPrimalVal μ₀ ν α - colorTransferPrimalVal μ₀ ν α'|
        ≤ max ‖ψ‖ ‖ψ'‖ * l1Norm (paramTarget ν (colorTransferParam α) -
            paramTarget ν (colorTransferParam α')) := hbase
    _ ≤ (2 * ‖colorTransferCost Nx Ny‖) * ((Ky : ℝ) * ‖α - α'‖) :=
        mul_le_mul (max_le hψ hψ') htgt (l1Norm_nonneg _) (by positivity)
    _ = 2 * ‖colorTransferCost Nx Ny‖ * (Ky : ℝ) * ‖α - α'‖ := by ring

/-- Continuity of `colorTransferPrimalVal μ₀ ν` on `{α : Fin Ky → ℝ | IsProbDist α}`. -/
theorem continuousOn_colorTransferPrimalVal (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l)) :
    ContinuousOn (colorTransferPrimalVal μ₀ ν) {α : Fin Ky → ℝ | IsProbDist α} := by
  open scoped Matrix.Norms.Elementwise in
  let L : ℝ≥0 := ⟨2 * ‖colorTransferCost Nx Ny‖ * (Ky : ℝ), by positivity⟩
  have hLip : LipschitzOnWith L (colorTransferPrimalVal μ₀ ν) {α : Fin Ky → ℝ | IsProbDist α} := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro β hβ β' hβ'; rw [Real.dist_eq, dist_eq_norm]
    exact abs_colorTransferPrimalVal_sub_le hμ₀ hν hβ hβ'
  exact hLip.continuousOn
end ColorTransferDualityAndRegularity

/-- On matching grid resolutions `N × N`, `colorTransferPrimalVal μ₀ ν α = 0` holds if and only if
`colorTransferTarget ν α = μ₀`. -/
theorem colorTransferPrimalVal_eq_zero_iff {N Ky : ℕ}
    {μ₀ : ColorGrid N → ℝ} {ν : Fin Ky → ColorGrid N → ℝ} {α : Fin Ky → ℝ}
    (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l)) (hα : IsProbDist α) :
    colorTransferPrimalVal μ₀ ν α = 0 ↔ colorTransferTarget ν α = μ₀ := by
  refine ⟨fun hzero ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨P, hP, hval, -⟩ := exists_colorTransfer_optimal_plan hμ₀ hν hα
    rw [hzero, frobeniusInner_def] at hval
    have hrow0 : ∀ i, ∑ j, P i j * colorTransferCost N N i j = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (hP.nonneg i' j') (colorTransferCost_nonneg N N i' j')).mp hval i
        (Finset.mem_univ i)
    have hoff : ∀ i j, i ≠ j → P i j = 0 := fun i j hij ↦ by
      have hterm : P i j * colorTransferCost N N i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
          mul_nonneg (hP.nonneg i j') (colorTransferCost_nonneg N N i j')).mp (hrow0 i)
          j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hterm).resolve_right (mt colorTransferCost_eq_zero_iff.mp hij)
    ext k
    have hr : P k k = μ₀ k := by
      rw [← hP.row_sum k]
      exact (Finset.sum_eq_single k (fun j _ hjk ↦ hoff k j hjk.symm)
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).symm
    have hc : P k k = colorTransferTarget ν α k := by
      rw [← hP.col_sum k]
      exact (Finset.sum_eq_single k (fun i _ hik ↦ hoff i k hik)
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).symm
    exact hc.symm.trans hr
  · refine le_antisymm ?_ (colorTransferPrimalVal_nonneg hμ₀ hν hα)
    have hid : IsDiscreteMongeMap μ₀ (colorTransferTarget ν α) id := heq ▸ isDiscreteMongeMap_id μ₀
    exact (colorTransferPrimalVal_le_monge_cost hμ₀ hν hα hid).trans_eq (by simp)

/-- Explicit closed-form Lipschitz bound on `colorTransferPrimalVal μ₀ ν` on `ColorGrid N` (`N ≥ 1`)
with constant `6 * (N - 1)² * Ky`. -/
theorem abs_colorTransferPrimalVal_sub_le_explicit {N Ky : ℕ} [NeZero N]
    {μ₀ : ColorGrid N → ℝ} {ν : Fin Ky → ColorGrid N → ℝ} {α α' : Fin Ky → ℝ}
    (hμ₀ : IsProbDist μ₀) (hν : ∀ l, IsProbDist (ν l))
    (hα : IsProbDist α) (hα' : IsProbDist α') :
    |colorTransferPrimalVal μ₀ ν α - colorTransferPrimalVal μ₀ ν α'| ≤
      6 * ((N - 1 : ℕ) : ℝ) ^ 2 * (Ky : ℝ) * ‖α - α'‖ := by
  open scoped Matrix.Norms.Elementwise in
  calc
    |colorTransferPrimalVal μ₀ ν α - colorTransferPrimalVal μ₀ ν α'|
        ≤ 2 * ‖colorTransferCost N N‖ * (Ky : ℝ) * ‖α - α'‖ :=
          abs_colorTransferPrimalVal_sub_le hμ₀ hν hα hα'
    _ = 6 * ((N - 1 : ℕ) : ℝ) ^ 2 * (Ky : ℝ) * ‖α - α'‖ := by
          rw [norm_colorTransferCost_eq]; ring
end ParametrizedColorTransfer

end Papers.arxiv_2604_09325

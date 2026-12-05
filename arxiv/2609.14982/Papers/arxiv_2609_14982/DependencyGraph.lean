module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuwei Huang, Pingchuan Ma, Peng Yu, Takao
   Koyama, Luolei Zhang, Chongjin Zhao, Mingxin Chu, "efficient matrix-free gauss-newton
   traveltime tomography on full-metric deformed grids", arXiv:2609.14982,
   https://arxiv.org/abs/2609.14982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frozen Discrete Transport and the Tomography Dependency Graph

Formalization of Section 3 (§3.1–§3.6) and Section 5.2 graph diagnostics and regimes of Huang et
al., *Efficient Matrix-Free Gauss-Newton Traveltime Tomography on Full-Metric Deformed Grids*
(`arXiv:2609.14982v1`):

1. **Face-based upwinding (§3.1, Eqs. 13–14)**: `normalizeUpwindWeights`, `upwindTransportMatrix`
   ($A = I - W$), row-sum and nonnegativity properties, and the 3-D structured hexahedral stencil
   `hexahedralUpwindWeights` (`card_hexahedral_dependencies_le_six`).
2. **Scale-consistent transport right-hand side (§3.2)**: `slownessCalibrationCoeff` and
   `calibratedTransportRhs`, proving exact uniform velocity scaling $\mathbf{q} = -A\mathbf{T}$
   and $\delta\mathbf{T} = -\mathbf{T}$ (`calibratedTransportRhs_uniform_scaling`).
3. **Dependency digraph and scalar triangularization (§3.3, Prop. 3.1, Eq. 15)**:
   `dependencyDigraph` ($\mathcal{G}(A)$) and `prop_dag_triangular`.
4. **Traveltime ordering versus algebraic causality (§3.4)**: `IsTraveltimeOrdered`,
   `IsTraveltimeOrderViolating`, `IsTraveltimeOrdered.isAcyclic`, and `Fin 3` strict-hierarchy
   witnesses (`exists_dag_not_traveltimeOrdered`, `exists_digraph_not_isAcyclic`).
5. **Kahn topological elimination and downstream closure (§3.5, Prop. 3.2)**: `kahnStep`,
   `kahnResidual`, `prop_kahn_downstream_closure`, and arbitrary downstream
   amplification (`kahn_downstream_amplification`).
6. **Directional sweeping as an iterative matrix splitting (§3.6, Eq. 16)**: `sweepSplitM`,
   `sweepSplitN`, `isMatrixSplitting_sweep`, and `sweepIterMatrix` (`sweepSplit_one_pass_exact`,
   `sweepSplitN_ne_zero_of_not_isAcyclic`).
7. **Deformed-grid graph diagnostics and regimes (§5.2, Eq. 45, Table 2)**: `violationFraction`,
   `cyclicVertexFraction`, `kahnUnresolvedFraction`, and finite witnesses for Regimes A, B, C.

## Main declarations

- `normalizeUpwindWeights`, `upwindTransportMatrix`, `hexahedralCoupling`,
  `hexahedralUpwindWeights`, `card_hexahedral_dependencies_le_six`
- `slownessCalibrationCoeff`, `calibratedTransportRhs`, `calibratedTransportRhs_uniform_scaling`
- `dependencyDigraph`, `dependencyDigraph_one_sub`, `prop_dag_triangular`,
  `isAcyclic_dependencyDigraph_iff_exists_isTriangular`
- `IsTraveltimeOrdered`, `IsTraveltimeOrderViolating`, `IsTraveltimeOrdered.isAcyclic`,
  `exists_dag_not_traveltimeOrdered`, `exists_digraph_not_isAcyclic`
- `kahnStep`, `kahnResidual`, `prop_kahn_downstream_closure`, `kahn_downstream_amplification`
- `sweepSplitM`, `sweepSplitN`, `isMatrixSplitting_sweep`, `sweepIterMatrix`,
  `sweepIterMatrix_eq_zero_of_topo`, `sweepSplit_one_pass_exact`,
  `sweepSplitN_ne_zero_of_not_isAcyclic`
- `violationFraction`, `cyclicVertexFraction`, `kahnUnresolvedFraction`,
  `cyclicVertexFraction_le_kahnUnresolvedFraction`, `exists_regimeA_witness`,
  `exists_regimeB_witness`, `exists_regimeC_witness`

## Source correspondence

- `METRIC_SISC_final_submission.tex` (`arXiv:2609.14982v1`):
  - §3.1 (`\label{face-based-upwind-transport}`, Eqs. 13–14): `normalizeUpwindWeights`,
    `upwindTransportMatrix`, `hexahedralCoupling`, `hexahedralUpwindWeights`,
    `card_hexahedral_dependencies_le_six`.
  - §3.2: `slownessCalibrationCoeff`,
    `calibratedTransportRhs`, `calibratedTransportRhs_uniform_scaling`.
  - §3.3 (`\label{from-a-sensitivity-equation-to-a-directed-graph}`,
    Eq. 15): `dependencyDigraph`, `dependencyDigraph_one_sub`, `prop_dag_triangular`,
    `isAcyclic_dependencyDigraph_iff_exists_isTriangular`.
  - §3.4:
    `IsTraveltimeOrdered`, `IsTraveltimeOrderViolating`, `IsTraveltimeOrdered.isAcyclic`,
    `exists_dag_not_traveltimeOrdered`, `exists_digraph_not_isAcyclic`.
  - §3.5: `kahnStep`, `kahnResidual`, `prop_kahn_downstream_closure`,
    `kahn_downstream_amplification`.
  - §3.6 (`\label{repeated-directional-sweeping-as-an-iterative-matrix-splitting}`, Eq. 16):
    `sweepSplitM`, `sweepSplitN`, `isMatrixSplitting_sweep`, `sweepIterMatrix`,
    `sweepIterMatrix_eq_zero_of_topo`, `sweepSplit_one_pass_exact`,
    `sweepSplitN_ne_zero_of_not_isAcyclic`.
  - §5.2 (`\label{dependency-structure-on-full-metric-deformed-grids}`, Eq. 45, Table 2):
    `violationFraction`, `cyclicVertexFraction`, `kahnUnresolvedFraction`,
    `cyclicVertexFraction_le_kahnUnresolvedFraction`, `exists_regimeA_witness`,
    `exists_regimeB_witness`, `exists_regimeC_witness`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation Matrix

namespace Papers.arxiv_2609_14982

/-! ### §3.1 Face-based upwinding -/

section FaceBasedUpwinding
variable {V : Type*} [Fintype V]

/-- Row-normalized upwind weight matrix `W` with `w_{ij} = c_{ij} / ∑ k, c_{ik}` on interior rows
with positive total coupling, and `0` on source-seed or zero-coupling rows. -/
@[expose] noncomputable def normalizeUpwindWeights (c : V → V → ℝ) (isSource : V → Prop) :
    Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦
    if ¬ isSource i ∧ 0 < ∑ k : V, c i k then c i j / ∑ k : V, c i k else 0

theorem normalizeUpwindWeights_def (c : V → V → ℝ) (isSource : V → Prop) :
    normalizeUpwindWeights c isSource = by
      classical exact Matrix.of fun i j ↦
        if ¬ isSource i ∧ 0 < ∑ k : V, c i k then c i j / ∑ k : V, c i k else 0 := rfl

@[simp] theorem normalizeUpwindWeights_apply_of_isSource (c : V → V → ℝ) {isSource : V → Prop}
    {i : V} (hi : isSource i) (j : V) : normalizeUpwindWeights c isSource i j = 0 := by
  classical simp [normalizeUpwindWeights_def, hi]

theorem normalizeUpwindWeights_apply_of_interior (c : V → V → ℝ) {isSource : V → Prop} {i : V}
    (hi : ¬ isSource i) (hpos : 0 < ∑ k : V, c i k) (j : V) :
    normalizeUpwindWeights c isSource i j = c i j / ∑ k : V, c i k := by
  classical simp [normalizeUpwindWeights_def, hi, hpos]

theorem normalizeUpwindWeights_nonneg {c : V → V → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (isSource : V → Prop) (i j : V) : 0 ≤ normalizeUpwindWeights c isSource i j := by
  classical simp only [normalizeUpwindWeights_def, Matrix.of_apply]
  split_ifs with h; exacts [div_nonneg (hc i j) h.2.le, le_rfl]

theorem sum_normalizeUpwindWeights_le_one (c : V → V → ℝ) (isSource : V → Prop) (i : V) :
    ∑ j : V, normalizeUpwindWeights c isSource i j ≤ 1 := by
  classical simp only [normalizeUpwindWeights_def, Matrix.of_apply]
  split_ifs with h; · rw [← Finset.sum_div, div_self h.2.ne']
  · simp

theorem sum_normalizeUpwindWeights_eq_one (c : V → V → ℝ) {isSource : V → Prop} {i : V}
    (hi : ¬ isSource i) (hpos : 0 < ∑ k : V, c i k) :
    ∑ j : V, normalizeUpwindWeights c isSource i j = 1 := by
  simp_rw [normalizeUpwindWeights_apply_of_interior c hi hpos]
  rw [← Finset.sum_div, div_self hpos.ne']

/-- Frozen upwind transport operator `A = I - W` (Equation 14). -/
@[expose] def upwindTransportMatrix {U : Type*} [DecidableEq U] (W : Matrix U U ℝ) :
    Matrix U U ℝ := 1 - W

theorem upwindTransportMatrix_def {U : Type*} [DecidableEq U] (W : Matrix U U ℝ) :
    upwindTransportMatrix W = 1 - W := rfl

@[simp] theorem upwindTransportMatrix_apply_diag {U : Type*} [DecidableEq U] (W : Matrix U U ℝ)
    (i : U) : upwindTransportMatrix W i i = 1 - W i i := by simp [upwindTransportMatrix_def]

@[simp] theorem upwindTransportMatrix_apply_ne {U : Type*} [DecidableEq U] (W : Matrix U U ℝ)
    {i j : U} (hij : i ≠ j) : upwindTransportMatrix W i j = -W i j := by
  simp [upwindTransportMatrix_def, hij]

theorem upwindTransportMatrix_apply_diag_of_zero {U : Type*} [DecidableEq U] {W : Matrix U U ℝ}
    {i : U} (hii : W i i = 0) : upwindTransportMatrix W i i = 1 := by simp [hii]

/-- Row action `(A *ᵥ δT) i = δT i - ∑ j, W i j * δT j` (Equation 13). -/
theorem upwindTransportMatrix_mulVec_apply [DecidableEq V] (W : Matrix V V ℝ) (δT : V → ℝ)
    (i : V) : (upwindTransportMatrix W *ᵥ δT) i = δT i - ∑ j : V, W i j * δT j := by
  rw [upwindTransportMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; rfl

/-- Unnormalized face-based upwind coupling on `Fin nx × Fin ny × Fin nz` from staggered logical
characteristic fluxes `(aXi, aEta, aZeta)`. -/
@[expose] noncomputable def hexahedralCoupling {nx ny nz : ℕ}
    (aXi : Fin (nx + 1) × Fin ny × Fin nz → ℝ) (aEta : Fin nx × Fin (ny + 1) × Fin nz → ℝ)
    (aZeta : Fin nx × Fin ny × Fin (nz + 1) → ℝ) (p q : Fin nx × Fin ny × Fin nz) : ℝ := by
  classical
  exact
    (if q.1.1 + 1 = p.1.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 then
      max (aXi (⟨p.1.1, Nat.lt_succ_of_lt p.1.isLt⟩, p.2.1, p.2.2)) 0 else 0) +
    (if q.1.1 = p.1.1 + 1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 then
      max (-aXi (⟨p.1.1 + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2.1, p.2.2)) 0 else 0) +
    (if q.1 = p.1 ∧ q.2.1.1 + 1 = p.2.1.1 ∧ q.2.2 = p.2.2 then
      max (aEta (p.1, ⟨p.2.1.1, Nat.lt_succ_of_lt p.2.1.isLt⟩, p.2.2)) 0 else 0) +
    (if q.1 = p.1 ∧ q.2.1.1 = p.2.1.1 + 1 ∧ q.2.2 = p.2.2 then
      max (-aEta (p.1, ⟨p.2.1.1 + 1, Nat.succ_lt_succ p.2.1.isLt⟩, p.2.2)) 0 else 0) +
    (if q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 + 1 = p.2.2.1 then
      max (aZeta (p.1, p.2.1, ⟨p.2.2.1, Nat.lt_succ_of_lt p.2.2.isLt⟩)) 0 else 0) +
    (if q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 + 1 then
      max (-aZeta (p.1, p.2.1, ⟨p.2.2.1 + 1, Nat.succ_lt_succ p.2.2.isLt⟩)) 0 else 0)

theorem hexahedralCoupling_nonneg {nx ny nz : ℕ} (aXi : Fin (nx + 1) × Fin ny × Fin nz → ℝ)
    (aEta : Fin nx × Fin (ny + 1) × Fin nz → ℝ) (aZeta : Fin nx × Fin ny × Fin (nz + 1) → ℝ)
    (p q : Fin nx × Fin ny × Fin nz) : 0 ≤ hexahedralCoupling aXi aEta aZeta p q := by
  classical unfold hexahedralCoupling; positivity

@[simp] theorem hexahedralCoupling_self {nx ny nz : ℕ} (aXi : Fin (nx + 1) × Fin ny × Fin nz → ℝ)
    (aEta : Fin nx × Fin (ny + 1) × Fin nz → ℝ) (aZeta : Fin nx × Fin ny × Fin (nz + 1) → ℝ)
    (p : Fin nx × Fin ny × Fin nz) : hexahedralCoupling aXi aEta aZeta p p = 0 := by
  classical simp [hexahedralCoupling]

/-- Row-normalized face-based upwind weights on the 3-D structured hexahedral grid. -/
@[expose] noncomputable def hexahedralUpwindWeights {nx ny nz : ℕ}
    (aXi : Fin (nx + 1) × Fin ny × Fin nz → ℝ) (aEta : Fin nx × Fin (ny + 1) × Fin nz → ℝ)
    (aZeta : Fin nx × Fin ny × Fin (nz + 1) → ℝ) (isSource : Fin nx × Fin ny × Fin nz → Prop) :
    Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ :=
  normalizeUpwindWeights (hexahedralCoupling aXi aEta aZeta) isSource

/-- On the 3-D structured hexahedral stencil, every node depends on at most six geometric face
neighbors. -/
theorem card_hexahedral_dependencies_le_six {nx ny nz : ℕ}
    (aXi : Fin (nx + 1) × Fin ny × Fin nz → ℝ) (aEta : Fin nx × Fin (ny + 1) × Fin nz → ℝ)
    (aZeta : Fin nx × Fin ny × Fin (nz + 1) → ℝ) (isSource : Fin nx × Fin ny × Fin nz → Prop)
    (p : Fin nx × Fin ny × Fin nz) :
    (Finset.univ.filter
      fun q ↦ hexahedralUpwindWeights aXi aEta aZeta isSource p q ≠ 0).card ≤ 6 := by
  classical
  have hpx := p.1.isLt; have hpy := p.2.1.isLt; have hpz := p.2.2.isLt
  let s1 : Finset (Fin nx × Fin ny × Fin nz) := {(⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2)}
  let s2 : Finset (Fin nx × Fin ny × Fin nz) :=
    if h : p.1.1 + 1 < nx then {(⟨p.1.1 + 1, h⟩, p.2.1, p.2.2)} else ∅
  let s3 : Finset (Fin nx × Fin ny × Fin nz) := {(p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2)}
  let s4 : Finset (Fin nx × Fin ny × Fin nz) :=
    if h : p.2.1.1 + 1 < ny then {(p.1, ⟨p.2.1.1 + 1, h⟩, p.2.2)} else ∅
  let s5 : Finset (Fin nx × Fin ny × Fin nz) := {(p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩)}
  let s6 : Finset (Fin nx × Fin ny × Fin nz) :=
    if h : p.2.2.1 + 1 < nz then {(p.1, p.2.1, ⟨p.2.2.1 + 1, h⟩)} else ∅
  have hsub :
      (Finset.univ.filter
        fun q ↦ hexahedralUpwindWeights aXi aEta aZeta isSource p q ≠ 0) ⊆
      s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hexahedralUpwindWeights,
      normalizeUpwindWeights_def, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall] at hq
    have hc : hexahedralCoupling aXi aEta aZeta p q ≠ 0 := left_ne_zero_of_mul hq.2
    simp only [hexahedralCoupling, ne_eq] at hc
    by_cases h1 : q.1.1 + 1 = p.1.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2
    · have : q ∈ s1 := Finset.mem_singleton.mpr
        (Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext h1.2.1 h1.2.2))
      grind
    by_cases h2 : q.1.1 = p.1.1 + 1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2
    · have : q ∈ s2 := by
        dsimp [s2]; rw [dite_eq_left (h2.1 ▸ q.1.isLt)]
        exact Finset.mem_singleton.mpr (Prod.ext (Fin.ext h2.1) (Prod.ext h2.2.1 h2.2.2))
      grind
    by_cases h3 : q.1 = p.1 ∧ q.2.1.1 + 1 = p.2.1.1 ∧ q.2.2 = p.2.2
    · have : q ∈ s3 := Finset.mem_singleton.mpr
        (Prod.ext h3.1 (Prod.ext (Fin.ext (by dsimp; omega)) h3.2.2))
      grind
    by_cases h4 : q.1 = p.1 ∧ q.2.1.1 = p.2.1.1 + 1 ∧ q.2.2 = p.2.2
    · have : q ∈ s4 := by
        dsimp [s4]; rw [dite_eq_left (h4.2.1 ▸ q.2.1.isLt)]
        exact Finset.mem_singleton.mpr (Prod.ext h4.1 (Prod.ext (Fin.ext h4.2.1) h4.2.2))
      grind
    by_cases h5 : q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 + 1 = p.2.2.1
    · have : q ∈ s5 := Finset.mem_singleton.mpr
        (Prod.ext h5.1 (Prod.ext h5.2.1 (Fin.ext (by dsimp; omega))))
      grind
    by_cases h6 : q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 + 1
    · have : q ∈ s6 := by
        dsimp [s6]; rw [dite_eq_left (h6.2.2 ▸ q.2.2.isLt)]
        exact Finset.mem_singleton.mpr (Prod.ext h6.1 (Prod.ext h6.2.1 (Fin.ext h6.2.2)))
      grind
    exfalso; apply hc; simp [h1, h2, h3, h4, h5, h6]
  have hc2 : s2.card ≤ 1 := by dsimp [s2]; split_ifs <;> simp
  have hc4 : s4.card ≤ 1 := by dsimp [s4]; split_ifs <;> simp
  have hc6 : s6.card ≤ 1 := by dsimp [s6]; split_ifs <;> simp
  exact (Finset.card_le_card hsub).trans (by
    have := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) s6
    have := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4) s5
    have := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
    have := Finset.card_union_le (s1 ∪ s2) s3
    have := Finset.card_union_le s1 s2
    simp [s1, s3, s5] at *; omega)

end FaceBasedUpwinding

/-! ### §3.2 Scale-consistent transport right-hand side -/

section ScaleConsistentRhs
variable {V : Type*} [Fintype V]

/-- Slowness calibration coefficient `c_i^{(s)} = (A *ᵥ T) i / s i` on nonsource rows. -/
@[expose] noncomputable def slownessCalibrationCoeff (A : Matrix V V ℝ) (T s : V → ℝ)
    (isSource : V → Prop) (i : V) : ℝ := by
  classical exact if isSource i then 0 else (A *ᵥ T) i / s i

theorem slownessCalibrationCoeff_def (A : Matrix V V ℝ) (T s : V → ℝ)
    (isSource : V → Prop) (i : V) :
    slownessCalibrationCoeff A T s isSource i = by
      classical exact if isSource i then 0 else (A *ᵥ T) i / s i := rfl

/-- Scale-consistent transport right-hand side `q_i = c_i^{(s)} δs_i` on nonsource rows, and
`qSrc i` on source rows. -/
@[expose] noncomputable def calibratedTransportRhs (A : Matrix V V ℝ) (T s δs : V → ℝ)
    (isSource : V → Prop) (qSrc : V → ℝ) (i : V) : ℝ := by
  classical exact if isSource i then qSrc i else slownessCalibrationCoeff A T s isSource i * δs i

theorem calibratedTransportRhs_def (A : Matrix V V ℝ) (T s δs : V → ℝ)
    (isSource : V → Prop) (qSrc : V → ℝ) (i : V) :
    calibratedTransportRhs A T s δs isSource qSrc i = by
      classical
      exact if isSource i then qSrc i else slownessCalibrationCoeff A T s isSource i * δs i := rfl

/-- Under uniform relative velocity scaling `δv = v` (`δs = -s` on nonsource rows), `q = -A *ᵥ T`,
and when `A` is invertible, `A *ᵥ δT = q ↔ δT = -T`. -/
theorem calibratedTransportRhs_uniform_scaling [DecidableEq V] (A : Matrix V V ℝ)
    (T s δs : V → ℝ) (isSource : V → Prop) (qSrc : V → ℝ)
    (hs : ∀ i, ¬ isSource i → s i ≠ 0) (hδs : ∀ i, ¬ isSource i → δs i = -s i)
    (hsrc : ∀ i, isSource i → qSrc i = -(A *ᵥ T) i) :
    calibratedTransportRhs A T s δs isSource qSrc = -(A *ᵥ T) ∧
      (IsUnit A → ∀ δT : V → ℝ,
        A *ᵥ δT = calibratedTransportRhs A T s δs isSource qSrc ↔ δT = -T) := by
  have hq : calibratedTransportRhs A T s δs isSource qSrc = -(A *ᵥ T) := by
    classical ext i
    simp only [calibratedTransportRhs_def, slownessCalibrationCoeff_def, Pi.neg_apply]
    split_ifs with hi
    · exact hsrc i hi
    · rw [hδs i hi, mul_neg, div_mul_cancel₀ _ (hs i hi)]
  refine ⟨hq, fun hA δT ↦ ?_⟩
  rw [hq]
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_neg]⟩
  calc δT = (A⁻¹ * A) *ᵥ δT := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ δT) := (Matrix.mulVec_mulVec δT A⁻¹ A).symm
    _ = -((A⁻¹ * A) *ᵥ T) := by rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    _ = -T := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

end ScaleConsistentRhs

/-! ### §3.3 Dependency digraph and Proposition 3.1 -/

section DependencyDigraph

/-- Directed dependency graph `𝒢(A)` with edge `j → i` iff `i ≠ j` and `A i j ≠ 0`. -/
@[expose] def dependencyDigraph {V R : Type*} [Zero R] (A : Matrix V V R) : Digraph V where
  Adj j i := i ≠ j ∧ A i j ≠ 0

theorem dependencyDigraph_def {V R : Type*} [Zero R] (A : Matrix V V R) :
    dependencyDigraph A = ⟨fun j i ↦ i ≠ j ∧ A i j ≠ 0⟩ := rfl

@[simp, grind =] theorem dependencyDigraph_adj {V R : Type*} [Zero R] (A : Matrix V V R)
    (j i : V) : (dependencyDigraph A).Adj j i ↔ i ≠ j ∧ A i j ≠ 0 := .rfl

theorem isLoopless_dependencyDigraph {V R : Type*} [Zero R] (A : Matrix V V R) :
    (dependencyDigraph A).IsLoopless := fun _ h ↦ h.1 rfl

/-- For `A = I - W` with `W ≥ 0`, `j → i` in `𝒢(A)` iff `i ≠ j` and `0 < W i j`. -/
theorem dependencyDigraph_one_sub {V : Type*} [DecidableEq V] {W : Matrix V V ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (j i : V) :
    (dependencyDigraph (upwindTransportMatrix W)).Adj j i ↔ i ≠ j ∧ 0 < W i j := by
  simp only [dependencyDigraph_adj]
  refine and_congr_right fun hij ↦ ?_
  rw [upwindTransportMatrix_apply_ne W hij, neg_ne_zero]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hW i j) hne.symm, fun hpos ↦ hpos.ne'⟩

/-- Acyclicity of `𝒢(A)` is equivalent to lower triangularity of `A.reindex σ σ` for some
permutation `σ`. -/
theorem isAcyclic_dependencyDigraph_iff_exists_isLowerTriangular {V R : Type*} [Fintype V]
    [Zero R] (A : Matrix V V R) :
    (dependencyDigraph A).IsAcyclic ↔
      ∃ σ : V ≃ Fin (Fintype.card V), (A.reindex σ σ).IsLowerTriangular := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, fun a b hab ↦ ?_⟩, fun ⟨σ, htri⟩ ↦ ⟨σ, fun j i hadj ↦ ?_⟩⟩
  · change a < b at hab; by_contra hne
    have hlt := hσ ⟨fun h ↦ hab.ne (σ.symm.injective h), hne⟩
    simp only [Equiv.apply_symm_apply] at hlt; omega
  · by_contra hnot
    have hlt : σ i < σ j := by have hne : σ i ≠ σ j := fun h ↦ hadj.1 (σ.injective h); omega
    have hzero := htri (show OrderDual.toDual (σ j) < OrderDual.toDual (σ i) from hlt)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hzero
    exact hadj.2 hzero

/-- **Proposition 3.1**: assuming `A` has nonzero diagonal entries,
`𝒢(A)` is a DAG iff some permutation `σ` makes `A.reindex σ σ` nonsingular lower triangular. -/
theorem prop_dag_triangular {V K : Type*} [Fintype V] [Field K]
    (A : Matrix V V K) (hdiag : ∀ i, A i i ≠ 0) :
    (dependencyDigraph A).IsAcyclic ↔
      ∃ σ : V ≃ Fin (Fintype.card V),
        (A.reindex σ σ).IsLowerTriangular ∧ IsUnit (A.reindex σ σ) := by
  rw [isAcyclic_dependencyDigraph_iff_exists_isLowerTriangular]
  refine ⟨fun ⟨σ, htri⟩ ↦ ⟨σ, htri, ?_⟩, fun ⟨σ, htri, _⟩ ↦ ⟨σ, htri⟩⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ htri, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro k _; simpa using hdiag (σ.symm k)

/-- Corollary of Proposition 3.1 (Eq. 15): `𝒢(A)` is a DAG iff some permutation puts `A` into
lower- or upper-triangular form. -/
theorem isAcyclic_dependencyDigraph_iff_exists_isTriangular {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) :
    (dependencyDigraph A).IsAcyclic ↔
      ∃ σ : V ≃ Fin (Fintype.card V),
        (A.reindex σ σ).IsLowerTriangular ∨ (A.reindex σ σ).IsUpperTriangular := by
  rw [isAcyclic_dependencyDigraph_iff_exists_isLowerTriangular]
  refine ⟨fun ⟨σ, htri⟩ ↦ ⟨σ, .inl htri⟩, fun ⟨σ, htri⟩ ↦ ?_⟩
  rcases htri with hlo | hup
  · exact ⟨σ, hlo⟩
  · exact ⟨σ.trans Fin.revPerm, fun a b hab ↦ hup (Fin.rev_lt_rev.mpr hab)⟩

end DependencyDigraph

/-! ### §3.4 Traveltime ordering versus algebraic causality -/

section TraveltimeOrdering

/-- A digraph `G` is traveltime ordered by `T : V → ℝ` if every edge `j → i` has `T j < T i`. -/
@[expose] def IsTraveltimeOrdered {V : Type*} (G : Digraph V) (T : V → ℝ) : Prop :=
  ∀ ⦃j i : V⦄, G.Adj j i → T j < T i

theorem isTraveltimeOrdered_def {V : Type*} (G : Digraph V) (T : V → ℝ) :
    IsTraveltimeOrdered G T = ∀ ⦃j i : V⦄, G.Adj j i → T j < T i := rfl

@[simp, grind =] theorem isTraveltimeOrdered_iff {V : Type*} (G : Digraph V) (T : V → ℝ) :
    IsTraveltimeOrdered G T ↔ ∀ ⦃j i : V⦄, G.Adj j i → T j < T i := .rfl

/-- An edge `j → i` is traveltime-order violating if `G.Adj j i` and `T i ≤ T j`. -/
@[expose] def IsTraveltimeOrderViolating {V : Type*} (G : Digraph V) (T : V → ℝ) (j i : V) :
    Prop := G.Adj j i ∧ T i ≤ T j

theorem isTraveltimeOrderViolating_def {V : Type*} (G : Digraph V) (T : V → ℝ) (j i : V) :
    IsTraveltimeOrderViolating G T j i = (G.Adj j i ∧ T i ≤ T j) := rfl

@[simp, grind =] theorem isTraveltimeOrderViolating_iff {V : Type*} (G : Digraph V) (T : V → ℝ)
    (j i : V) : IsTraveltimeOrderViolating G T j i ↔ G.Adj j i ∧ T i ≤ T j := .rfl

/-- Every traveltime-ordered digraph is acyclic. -/
theorem IsTraveltimeOrdered.isAcyclic {V : Type*} {G : Digraph V} {T : V → ℝ}
    (h : IsTraveltimeOrdered G T) : G.IsAcyclic := by
  have hlt : ∀ {u v : V}, TransGen G.Adj u v → T u < T v := by
    intro u v huv; induction huv with
    | single hadj => exact h hadj
    | tail _ hadj ih => exact ih.trans (h hadj)
  exact fun v hvv ↦ lt_irrefl (T v) (hlt hvv)

/-- Strict hierarchy witness (1): an acyclic digraph on `Fin 3` not traveltime ordered. -/
theorem exists_dag_not_traveltimeOrdered :
    ∃ (G : Digraph (Fin 3)) (T : Fin 3 → ℝ), G.IsAcyclic ∧ ¬ IsTraveltimeOrdered G T := by
  let G : Digraph (Fin 3) := ⟨fun j i ↦ j = 2 ∧ i = 1⟩
  let T : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ)
  refine ⟨G, T, ?_, fun hord ↦ ?_⟩
  · rw [Digraph.isAcyclic_iff_exists_equiv_fin]
    refine ⟨Fin.revPerm, fun j i hadj ↦ ?_⟩
    rcases hadj with ⟨rfl, rfl⟩; decide
  · have hlt : T 2 < T 1 := hord ⟨rfl, rfl⟩; norm_num [T] at hlt

/-- Strict hierarchy witness (2): a loopless digraph on `Fin 3` that is not acyclic. -/
theorem exists_digraph_not_isAcyclic :
    ∃ G : Digraph (Fin 3), G.IsLoopless ∧ ¬ G.IsAcyclic := by
  obtain ⟨G, hor, hacyc, _, _⟩ := Digraph.exists_fin_three_isOriented_and_not_isAcyclic
  exact ⟨G, hor.isLoopless, hacyc⟩

end TraveltimeOrdering

/-! ### §3.5 Kahn's topological elimination and Proposition 3.2 -/

section KahnElimination

/-- One step of Kahn's topological elimination: retain vertices in `S` with at least one
incoming arc from inside `S`. -/
@[expose] noncomputable def kahnStep {V : Type*} (G : Digraph V) (S : Finset V) : Finset V := by
  classical exact S.filter fun v ↦ ∃ u ∈ S, G.Adj u v

theorem kahnStep_def {V : Type*} (G : Digraph V) (S : Finset V) :
    kahnStep G S = by classical exact S.filter fun v ↦ ∃ u ∈ S, G.Adj u v := rfl

@[simp] theorem mem_kahnStep_iff {V : Type*} (G : Digraph V) (S : Finset V) (v : V) :
    v ∈ kahnStep G S ↔ v ∈ S ∧ ∃ u ∈ S, G.Adj u v := by classical simp [kahnStep_def]

theorem kahnStep_subset {V : Type*} (G : Digraph V) (S : Finset V) : kahnStep G S ⊆ S :=
  fun v hv ↦ (mem_kahnStep_iff G S v).mp hv |>.1

/-- The Kahn residual set `R` remaining after `Fintype.card V` elimination rounds. -/
@[expose] noncomputable def kahnResidual {V : Type*} [Fintype V] (G : Digraph V) : Finset V :=
  (kahnStep G)^[Fintype.card V] Finset.univ

theorem kahnResidual_def {V : Type*} [Fintype V] (G : Digraph V) :
    kahnResidual G = (kahnStep G)^[Fintype.card V] Finset.univ := rfl

private theorem kahnStep_iterate_stable {V : Type*} [Fintype V] (G : Digraph V) {k : ℕ}
    (heq : (kahnStep G)^[k + 1] Finset.univ = (kahnStep G)^[k] Finset.univ) (m : ℕ) :
    (kahnStep G)^[k + m] Finset.univ = (kahnStep G)^[k] Finset.univ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply' (kahnStep G), ih,
      ← Function.iterate_succ_apply' (kahnStep G), heq]

/-- `kahnResidual G` is a fixed point of `kahnStep G`. -/
theorem kahnStep_kahnResidual {V : Type*} [Fintype V] (G : Digraph V) :
    kahnStep G (kahnResidual G) = kahnResidual G := by
  by_cases hex : ∃ k < Fintype.card V,
      (kahnStep G)^[k + 1] Finset.univ = (kahnStep G)^[k] Finset.univ
  · obtain ⟨k, hlt, heq⟩ := hex
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [kahnResidual_def, hm, ← Function.iterate_succ_apply' (kahnStep G),
      Nat.succ_eq_add_one, show k.succ + m + 1 = k + (m + 2) by omega,
      show k.succ + m = k + (m + 1) by omega,
      kahnStep_iterate_stable G heq (m + 2), kahnStep_iterate_stable G heq (m + 1)]
  · push Not at hex
    have hcard : ∀ k ≤ Fintype.card V,
        ((kahnStep G)^[k] Finset.univ).card + k ≤ Fintype.card V := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hlt_k : k < Fintype.card V := Nat.lt_of_succ_le hk
        have hsub : (kahnStep G)^[k + 1] Finset.univ ⊆ (kahnStep G)^[k] Finset.univ := by
          rw [Function.iterate_succ_apply' (kahnStep G)]; exact kahnStep_subset G _
        have hlt_card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hex k hlt_k⟩)
        have hprev := ih (Nat.le_of_lt hlt_k); omega
    have hemp : kahnResidual G = ∅ := Finset.card_eq_zero.mp (by
      have h := hcard (Fintype.card V) le_rfl; rw [← kahnResidual_def] at h; omega)
    rw [hemp]; ext v; simp

/-- Every vertex in `kahnResidual G` has at least one predecessor in `kahnResidual G`. -/
theorem exists_pred_in_kahnResidual {V : Type*} [Fintype V] (G : Digraph V) {v : V}
    (hv : v ∈ kahnResidual G) : ∃ u ∈ kahnResidual G, G.Adj u v := by
  rw [← kahnStep_kahnResidual G, mem_kahnStep_iff] at hv; exact hv.2

/-- **Proposition 3.2 (`\label{prop:kahn}`, Downstream closure of the Kahn residual)**:
`v ∈ kahnResidual G` iff `v` lies on or is reachable from a directed cycle. -/
theorem prop_kahn_downstream_closure {V : Type*} [Fintype V] (G : Digraph V) (v : V) :
    v ∈ kahnResidual G ↔
      ∃ c : V, Relation.TransGen G.Adj c c ∧ Relation.ReflTransGen G.Adj c v := by
  constructor
  · intro hv
    choose pred hpred_mem hpred_adj using fun x : {x // x ∈ kahnResidual G} ↦
      exists_pred_in_kahnResidual G x.2
    let f : ℕ → {x // x ∈ kahnResidual G} := Nat.rec ⟨v, hv⟩ fun _ x ↦ ⟨pred x, hpred_mem x⟩
    obtain ⟨ai, bi, hab_ne_fin, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card {x // x ∈ kahnResidual G} + 1) ↦ f i.1) (by simp)
    have hab_ne : ai.1 ≠ bi.1 := Fin.val_ne_of_ne hab_ne_fin
    have hwalk : ∀ m k : ℕ, Relation.ReflTransGen G.Adj (f (k + m)).1 (f k).1 := by
      intro m; induction m with
      | zero => intro k; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro k; rw [show k + (m + 1) = k + m + 1 by omega]
        exact Relation.ReflTransGen.head (hpred_adj (f (k + m))) (ih k)
    have hpos : ∀ m k : ℕ, 0 < m → Relation.TransGen G.Adj (f (k + m)).1 (f k).1 := by
      intro m k hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact Relation.TransGen.head' (hpred_adj (f (k + d))) (hwalk d k)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      refine ⟨(f ai.1).1, ?_, by simpa [f] using hwalk ai.1 0⟩
      have hcyc := hpos (1 + m) ai.1 (by omega)
      have hidx : ai.1 + (1 + m) = bi.1 := by omega
      rwa [hidx, ← hab_eq] at hcyc
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
      refine ⟨(f bi.1).1, ?_, by simpa [f] using hwalk bi.1 0⟩
      have hcyc := hpos (1 + m) bi.1 (by omega)
      have hidx : bi.1 + (1 + m) = ai.1 := by omega
      rwa [hidx, hab_eq] at hcyc
  · rintro ⟨c, hcyc, hcv⟩
    have hreach : ∀ k : ℕ, ∀ y : V,
        Relation.ReflTransGen G.Adj c y → y ∈ (kahnStep G)^[k] Finset.univ := by
      intro k; induction k with
      | zero => intro y _; exact Finset.mem_univ y
      | succ k ih =>
        intro y hcy
        rw [Function.iterate_succ_apply' (kahnStep G), mem_kahnStep_iff]
        refine ⟨ih y hcy, ?_⟩
        rcases eq_or_ne y c with rfl | hne
        · obtain ⟨u, hcu, huc⟩ := Relation.TransGen.tail'_iff.mp hcyc
          exact ⟨u, ih u hcu, huc⟩
        · obtain ⟨u, hcu, huy⟩ := (Relation.ReflTransGen.cases_tail hcy).resolve_left hne
          exact ⟨u, ih u hcu, huy⟩
    exact hreach (Fintype.card V) v hcv

/-- `kahnResidual G` is empty if and only if `G` is acyclic. -/
theorem kahnResidual_eq_empty_iff_isAcyclic {V : Type*} [Fintype V] (G : Digraph V) :
    kahnResidual G = ∅ ↔ G.IsAcyclic := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp_rw [prop_kahn_downstream_closure]
  refine ⟨fun h v hvv ↦ h v ⟨v, hvv, .refl⟩, fun h v ⟨c, hcc, _⟩ ↦ h c hcc⟩

/-- Downstream amplification digraph on `Fin (m + 2)`: a 2-cycle `{0, 1}` feeding `m` downstream
sink vertices `{2, …, m + 1}`. -/
@[expose] def amplificationDigraph (m : ℕ) : Digraph (Fin (m + 2)) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ 2 ≤ v.1)

/-- For every `m ≥ 1`, `amplificationDigraph m` has `m + 2` Kahn-unresolved vertices while only `2`
vertices lie on directed cycles. -/
theorem kahn_downstream_amplification (m : ℕ) (_hm : 1 ≤ m) :
    (kahnResidual (amplificationDigraph m)).card = m + 2 ∧
      (by classical exact #{v : Fin (m + 2) |
        Relation.TransGen (amplificationDigraph m).Adj v v}) = 2 := by
  classical
  let G := amplificationDigraph m
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h10 : G.Adj 1 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h00 : Relation.TransGen G.Adj 0 0 := (Relation.TransGen.single h01).tail h10
  have h11 : Relation.TransGen G.Adj 1 1 := (Relation.TransGen.single h10).tail h01
  have hres_univ : kahnResidual G = Finset.univ := by
    ext v; simp only [Finset.mem_univ, iff_true, prop_kahn_downstream_closure]
    refine ⟨0, h00, ?_⟩
    rcases Nat.eq_zero_or_pos v.1 with hv0 | hvpos
    · have : v = 0 := Fin.ext hv0; subst this; exact .refl
    · rcases eq_or_ne v.1 1 with hv1 | hvne1
      · have : v = 1 := Fin.ext hv1; subst this; exact .single h01
      · have hv2 : 2 ≤ v.1 := by omega
        exact ((Relation.TransGen.single h01).tail (Or.inr (Or.inr ⟨rfl, hv2⟩))).to_reflTransGen
  have hcyc_set :
      (Finset.univ.filter fun v : Fin (m + 2) ↦ Relation.TransGen G.Adj v v) = {0, 1} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hvv ↦ ?_, fun hv ↦ hv.elim (fun h ↦ h ▸ h00) (fun h ↦ h ▸ h11)⟩
    obtain ⟨w, hvw, _⟩ := Relation.TransGen.head'_iff.mp hvv
    change (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 1 ∧ 2 ≤ w.1) at hvw
    rcases hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [.inl rfl, .inr rfl, .inr rfl]
  refine ⟨by rw [hres_univ, Finset.card_univ, Fintype.card_fin], ?_⟩
  change (Finset.univ.filter fun v : Fin (m + 2) ↦ Relation.TransGen G.Adj v v).card = 2
  rw [hcyc_set, Finset.card_pair (by simp : (0 : Fin (m + 2)) ≠ 1)]

end KahnElimination

/-! ### §3.6 Repeated directional sweeping as an iterative matrix splitting -/

section DirectionalSweeping
variable {V : Type*} [Fintype V]

/-- Lower-triangular Gauss–Seidel sweep matrix `M_σ` containing the diagonal and entries at or
before `i` in the sweep ordering `σ`. -/
@[expose] def sweepSplitM {R : Type*} [Zero R] (A : Matrix V V R)
    (σ : V ≃ Fin (Fintype.card V)) : Matrix V V R :=
  Matrix.of fun i j ↦ if σ j ≤ σ i then A i j else 0

theorem sweepSplitM_def {R : Type*} [Zero R] (A : Matrix V V R) (σ : V ≃ Fin (Fintype.card V)) :
    sweepSplitM A σ = Matrix.of fun i j ↦ if σ j ≤ σ i then A i j else 0 := rfl

/-- Remainder matrix `N_σ` containing negated entries strictly after `i` in `σ`. -/
@[expose] def sweepSplitN {R : Type*} [Neg R] [Zero R] (A : Matrix V V R)
    (σ : V ≃ Fin (Fintype.card V)) : Matrix V V R :=
  Matrix.of fun i j ↦ if σ i < σ j then -A i j else 0

theorem sweepSplitN_def {R : Type*} [Neg R] [Zero R] (A : Matrix V V R)
    (σ : V ≃ Fin (Fintype.card V)) :
    sweepSplitN A σ = Matrix.of fun i j ↦ if σ i < σ j then -A i j else 0 := rfl

/-- Exact splitting decomposition `A = M_σ - N_σ`. -/
theorem eq_sweepSplitM_sub_sweepSplitN {R : Type*} [AddCommGroup R] (A : Matrix V V R)
    (σ : V ≃ Fin (Fintype.card V)) : A = sweepSplitM A σ - sweepSplitN A σ := by
  ext i j; simp only [sweepSplitM_def, sweepSplitN_def, Matrix.sub_apply, Matrix.of_apply]
  rcases le_or_gt (σ j) (σ i) with hle | hgt
  · simp [hle, not_lt_of_ge hle]
  · simp [hgt, not_le_of_gt hgt]

/-- Reindexing `sweepSplitM A σ` by `σ` produces a lower-triangular matrix. -/
theorem isLowerTriangular_reindex_sweepSplitM {R : Type*} [Zero R] (A : Matrix V V R)
    (σ : V ≃ Fin (Fintype.card V)) : ((sweepSplitM A σ).reindex σ σ).IsLowerTriangular := by
  intro a b hab; change a < b at hab; simp [sweepSplitM_def, not_le_of_gt hab]

/-- When `A` has nonzero diagonal entries, `(M_σ, N_σ)` is a nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_sweep [DecidableEq V] {K : Type*} [Field K] (A : Matrix V V K)
    (σ : V ≃ Fin (Fintype.card V)) (hdiag : ∀ i, A i i ≠ 0) :
    A.IsMatrixSplitting (sweepSplitM A σ) (sweepSplitN A σ) := by
  rw [Matrix.isMatrixSplitting_iff]
  refine ⟨?_, eq_sweepSplitM_sub_sweepSplitN A σ⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self σ (sweepSplitM A σ),
    Matrix.det_of_isLowerTriangular _ (isLowerTriangular_reindex_sweepSplitM A σ),
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _; simpa [sweepSplitM_def] using hdiag (σ.symm k)

/-- Stationary iteration matrix `G_σ = M_σ⁻¹ * N_σ` for directional sweeping under ordering `σ`. -/
@[expose] noncomputable def sweepIterMatrix [DecidableEq V] {K : Type*} [Field K]
    (A : Matrix V V K) (σ : V ≃ Fin (Fintype.card V)) : Matrix V V K :=
  Matrix.splittingIterMatrix (sweepSplitM A σ) (sweepSplitN A σ)

theorem sweepIterMatrix_def [DecidableEq V] {K : Type*} [Field K] (A : Matrix V V K)
    (σ : V ≃ Fin (Fintype.card V)) :
    sweepIterMatrix A σ = Matrix.splittingIterMatrix (sweepSplitM A σ) (sweepSplitN A σ) := rfl

/-- `sweepSplitN A σ = 0` holds iff `σ` is a topological ordering of `𝒢(A)`. -/
theorem sweepSplitN_eq_zero_iff_topo {R : Type*} [AddGroup R] (A : Matrix V V R)
    (σ : V ≃ Fin (Fintype.card V)) :
    sweepSplitN A σ = 0 ↔ ∀ ⦃j i : V⦄, (dependencyDigraph A).Adj j i → σ j < σ i := by
  constructor
  · intro hN j i hadj; by_contra hnot
    have hlt : σ i < σ j := by have hne : σ i ≠ σ j := fun h ↦ hadj.1 (σ.injective h); omega
    have hzero : sweepSplitN A σ i j = 0 := by rw [hN]; rfl
    simp only [sweepSplitN_def, Matrix.of_apply, hlt, ↓reduceIte, neg_eq_zero] at hzero
    exact hadj.2 hzero
  · intro hσ; ext i j
    simp only [sweepSplitN_def, Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff, neg_eq_zero]
    intro hlt; by_contra hne
    have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hlt' := hσ ⟨hij, hne⟩; omega

/-- When `σ` is a topological ordering of `𝒢(A)`, `N_σ = 0` and `G_σ = 0`. -/
theorem sweepIterMatrix_eq_zero_of_topo [DecidableEq V] {K : Type*} [Field K] (A : Matrix V V K)
    (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃j i : V⦄, (dependencyDigraph A).Adj j i → σ j < σ i) :
    sweepSplitN A σ = 0 ∧ sweepIterMatrix A σ = 0 := by
  have hN : sweepSplitN A σ = 0 := (sweepSplitN_eq_zero_iff_topo A σ).mpr hσ
  exact ⟨hN, by simp [sweepIterMatrix_def, hN]⟩

/-- One-pass exact convergence: when `σ` is a topological ordering of `𝒢(A)` and `A` has nonzero
diagonal entries, a single Gauss–Seidel sweep recovers `A⁻¹ *ᵥ b` from any initial guess `x₀`. -/
theorem sweepSplit_one_pass_exact [DecidableEq V] {K : Type*} [Field K] (A : Matrix V V K)
    (σ : V ≃ Fin (Fintype.card V)) (hdiag : ∀ i, A i i ≠ 0)
    (hσ : ∀ ⦃j i : V⦄, (dependencyDigraph A).Adj j i → σ j < σ i)
    (b x₀ : V → K) :
    Matrix.splittingStep (sweepSplitM A σ) (sweepSplitN A σ) b x₀ = A⁻¹ *ᵥ b := by
  have hsplit := isMatrixSplitting_sweep A σ hdiag
  have hA : IsUnit A := by
    obtain ⟨_, _, hunit⟩ := (prop_dag_triangular A hdiag).mp
      (Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨σ, hσ⟩)
    rw [Matrix.isUnit_iff_isUnit_det] at hunit ⊢; rwa [Matrix.det_reindex_self] at hunit
  have h1 := Matrix.splittingStep_iterate_sub_inv_mulVec hsplit hA b x₀ 1
  obtain ⟨_, hG⟩ := sweepIterMatrix_eq_zero_of_topo A σ hσ
  rw [sweepIterMatrix_def] at hG
  simp only [Function.iterate_one, pow_one, hG, Matrix.zero_mulVec, sub_eq_zero] at h1
  exact h1

/-- When `𝒢(A)` is not acyclic, every scalar ordering `σ` has `N_σ ≠ 0` (and `G_σ ≠ 0` when
diagonal entries are nonzero). -/
theorem sweepSplitN_ne_zero_of_not_isAcyclic [DecidableEq V] {K : Type*} [Field K]
    (A : Matrix V V K) (hnot : ¬ (dependencyDigraph A).IsAcyclic)
    (σ : V ≃ Fin (Fintype.card V)) :
    sweepSplitN A σ ≠ 0 ∧ ((∀ i, A i i ≠ 0) → sweepIterMatrix A σ ≠ 0) := by
  have hN : sweepSplitN A σ ≠ 0 := fun hzero ↦
    hnot (Digraph.isAcyclic_iff_exists_equiv_fin.mpr
      ⟨σ, (sweepSplitN_eq_zero_iff_topo A σ).mp hzero⟩)
  refine ⟨hN, fun hdiag hG ↦ hN ?_⟩
  have hdet := (sweepSplitM A σ).isUnit_iff_isUnit_det.mp
    (isMatrixSplitting_sweep A σ hdiag).isUnit
  rw [sweepIterMatrix_def, Matrix.splittingIterMatrix_def] at hG
  calc sweepSplitN A σ = (sweepSplitM A σ * (sweepSplitM A σ)⁻¹) * sweepSplitN A σ := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    _ = sweepSplitM A σ * ((sweepSplitM A σ)⁻¹ * sweepSplitN A σ) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hG, Matrix.mul_zero]

end DirectionalSweeping

/-! ### §5.2 Dependency diagnostics and regimes -/

section DiagnosticsAndRegimes
variable {V : Type*} [Fintype V]

/-- Total directed edge count `N_E` of a finite digraph `G`. -/
@[expose] noncomputable def edgeCount (G : Digraph V) : ℕ := by
  classical exact #{p : V × V | G.Adj p.1 p.2}

/-- Count `N_vio` of directed edges `j → i` opposing increasing traveltime `T j < T i`. -/
@[expose] noncomputable def violatingEdgeCount (G : Digraph V) (T : V → ℝ) : ℕ := by
  classical exact #{p : V × V | IsTraveltimeOrderViolating G T p.1 p.2}

/-- Traveltime-order violation fraction `f_vio = N_vio / N_E` (Equation 45). -/
@[expose] noncomputable def violationFraction (G : Digraph V) (T : V → ℝ) : ℝ :=
  (violatingEdgeCount G T : ℝ) / (edgeCount G : ℝ)

/-- Count `N_cyc` of cyclic vertices (vertices lying on at least one directed cycle). -/
@[expose] noncomputable def cyclicVertexCount (G : Digraph V) : ℕ := by
  classical exact #{v : V | Relation.TransGen G.Adj v v}

/-- Cyclic vertex fraction `f_cyc = N_cyc / N` (Equation 45). -/
@[expose] noncomputable def cyclicVertexFraction (G : Digraph V) : ℝ :=
  (cyclicVertexCount G : ℝ) / (Fintype.card V : ℝ)

/-- Count `N_{Kahn unresolved}` of vertices remaining after scalar Kahn elimination. -/
@[expose] noncomputable def kahnUnresolvedCount (G : Digraph V) : ℕ := (kahnResidual G).card

/-- Kahn-unresolved vertex fraction `f_unr = N_{Kahn unresolved} / N` (Equation 45). -/
@[expose] noncomputable def kahnUnresolvedFraction (G : Digraph V) : ℝ :=
  (kahnUnresolvedCount G : ℝ) / (Fintype.card V : ℝ)

/-- Every cyclic vertex remains unresolved by Kahn elimination, so `f_cyc ≤ f_unr`. -/
theorem cyclicVertexFraction_le_kahnUnresolvedFraction (G : Digraph V) :
    cyclicVertexFraction G ≤ kahnUnresolvedFraction G := by
  unfold cyclicVertexFraction kahnUnresolvedFraction kahnUnresolvedCount
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ by
    classical simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact (prop_kahn_downstream_closure G v).mpr ⟨v, hv, .refl⟩)

/-- Regime A witness on `Fin 3` (Cartesian radial regime): `f_vio = 0`, `f_cyc = 0`, `f_unr = 0`. -/
theorem exists_regimeA_witness :
    ∃ (G : Digraph (Fin 3)) (T : Fin 3 → ℝ),
      G.IsAcyclic ∧ violationFraction G T = 0 ∧
      cyclicVertexFraction G = 0 ∧ kahnUnresolvedFraction G = 0 := by
  let c : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
  let G := dependencyDigraph (upwindTransportMatrix (normalizeUpwindWeights c (· = 0)))
  let T : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ)
  have hG_adj : ∀ j i : Fin 3, G.Adj j i ↔ (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) := by
    intro j i; fin_cases j <;> fin_cases i <;>
      simp [G, upwindTransportMatrix_def, normalizeUpwindWeights_def, c]
  have hord : IsTraveltimeOrdered G T := by
    intro j i hadj
    rcases (hG_adj j i).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [T]
  have hacyc : G.IsAcyclic := hord.isAcyclic
  have hvio : violatingEdgeCount G T = 0 := by
    classical rw [violatingEdgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p _ hp ↦ not_le_of_gt (hord hp.1) hp.2
  have hcyc : cyclicVertexCount G = 0 := by
    classical rw [cyclicVertexCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v _ hv ↦ hacyc v hv
  have hunr : kahnUnresolvedCount G = 0 := by
    rw [kahnUnresolvedCount, (kahnResidual_eq_empty_iff_isAcyclic G).mpr hacyc, Finset.card_empty]
  exact ⟨G, T, hacyc, by simp [violationFraction, hvio], by simp [cyclicVertexFraction, hcyc],
    by simp [kahnUnresolvedFraction, hunr]⟩

/-- Regime B witness on `Fin 3` (deformed-grid reorderable DAG regime): `0 < f_vio`, `f_cyc = 0`,
`f_unr = 0`. -/
theorem exists_regimeB_witness :
    ∃ (G : Digraph (Fin 3)) (T : Fin 3 → ℝ),
      G.IsAcyclic ∧ 0 < violationFraction G T ∧
      cyclicVertexFraction G = 0 ∧ kahnUnresolvedFraction G = 0 := by
  let c : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0
  let G := dependencyDigraph (upwindTransportMatrix (normalizeUpwindWeights c (· = 0)))
  let T : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ)
  have hG_adj : ∀ j i : Fin 3,
      G.Adj j i ↔ (j = 0 ∧ i = 1) ∨ (j = 0 ∧ i = 2) ∨ (j = 2 ∧ i = 1) := by
    intro j i; dsimp [G, dependencyDigraph, upwindTransportMatrix, normalizeUpwindWeights]
    rw [Fin.sum_univ_three]; fin_cases j <;> fin_cases i <;> simp [c]
  have hacyc : G.IsAcyclic := by
    rw [Digraph.isAcyclic_iff_exists_equiv_fin]
    refine ⟨⟨![0, 2, 1], ![0, 2, 1], by intro x; fin_cases x <;> rfl,
      by intro x; fin_cases x <;> rfl⟩, fun j i hadj ↦ ?_⟩
    rcases (hG_adj j i).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hvio_pos : 0 < violationFraction G T := by
    unfold violationFraction; refine div_pos (Nat.cast_pos.mpr ?_) (Nat.cast_pos.mpr ?_)
    · classical refine Finset.card_pos.mpr ⟨(2, 1), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTraveltimeOrderViolating_iff]
      exact ⟨(hG_adj 2 1).mpr (.inr (.inr ⟨rfl, rfl⟩)), by norm_num [T]⟩
    · classical refine Finset.card_pos.mpr ⟨(0, 1), ?_⟩
      simp [(hG_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)]
  have hcyc : cyclicVertexCount G = 0 := by
    classical rw [cyclicVertexCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v _ hv ↦ hacyc v hv
  have hunr : kahnUnresolvedCount G = 0 := by
    rw [kahnUnresolvedCount, (kahnResidual_eq_empty_iff_isAcyclic G).mpr hacyc, Finset.card_empty]
  exact ⟨G, T, hacyc, hvio_pos, by simp [cyclicVertexFraction, hcyc],
    by simp [kahnUnresolvedFraction, hunr]⟩

/-- Regime C witness on `Fin 3` (localized SCC with downstream obstruction): `0 < f_vio` and
`0 < f_cyc < f_unr`. -/
theorem exists_regimeC_witness :
    ∃ (G : Digraph (Fin 3)) (T : Fin 3 → ℝ),
      0 < violationFraction G T ∧
      0 < cyclicVertexFraction G ∧
      cyclicVertexFraction G < kahnUnresolvedFraction G := by
  let c : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 else 0
  let G := dependencyDigraph (upwindTransportMatrix (normalizeUpwindWeights c (fun _ ↦ False)))
  let T : Fin 3 → ℝ := ![1, 0, 2]
  have hG_eq : G = amplificationDigraph 1 := by
    ext j i
    dsimp [G, dependencyDigraph, upwindTransportMatrix, normalizeUpwindWeights,
      amplificationDigraph]
    rw [Fin.sum_univ_three]; fin_cases j <;> fin_cases i <;> simp [c]
  obtain ⟨hunr_card, hcyc_card⟩ := kahn_downstream_amplification 1 le_rfl
  rw [← hG_eq] at hunr_card hcyc_card
  have hvio_pos : 0 < violationFraction G T := by
    unfold violationFraction; refine div_pos (Nat.cast_pos.mpr ?_) (Nat.cast_pos.mpr ?_)
    · classical refine Finset.card_pos.mpr ⟨(0, 1), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTraveltimeOrderViolating_iff]
      exact ⟨by rw [hG_eq]; exact Or.inl ⟨rfl, rfl⟩, by norm_num [T]⟩
    · classical refine Finset.card_pos.mpr ⟨(0, 1), ?_⟩
      simp [hG_eq, amplificationDigraph]
  have hcyc_eq : cyclicVertexFraction G = 2 / 3 := by
    unfold cyclicVertexFraction cyclicVertexCount; rw [hcyc_card]; norm_num
  have hunr_eq : kahnUnresolvedFraction G = 1 := by
    unfold kahnUnresolvedFraction kahnUnresolvedCount; rw [hunr_card]; norm_num
  refine ⟨G, T, hvio_pos, ?_, ?_⟩ <;> linarith

end DiagnosticsAndRegimes

end Papers.arxiv_2609_14982

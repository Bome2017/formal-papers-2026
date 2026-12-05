module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eros De Simone, Giuseppe Bifulco, Lorenza
   Di Mauro, Antonio Policicchio, Raoul Heese, "Sparse Quantum Voxel Encoding for
   Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices", arXiv:2607.26925,
   https://arxiv.org/abs/2607.26925. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Voxelization Encoding: Core Definitions

Core mathematical definitions for *Sparse Quantum Voxel Encoding for Readout-Efficient Molecular
Geometry Reconstruction on NISQ Devices* (`arXiv:2607.26925`), Section 3, Section 4.2, and
Appendix B.3.

## Main definitions

* `Atom`, `Molecule`, `centroid`, `centerMolecule`: 3D molecular geometry in
  `EuclideanSpace ℝ (Fin 3)` with discrete chemical species (`\label{eq:M}`, Appendix B.3).
* `VoxelGrid`, `VoxelGrid.halfExtent`, `VoxelGrid.axisIndex`, `VoxelGrid.voxelCoords`,
  `VoxelGrid.voxelCenter`, `VoxelGrid.voxelCell`, `VoxelGrid.InGrid`, `VoxelGrid.CollisionFree`:
  regular `V × V × V` 3D discretization of edge length `s_voxel` and half-extent
  `r_grid = V * s_voxel / 2`.
* `voxelLinearEquiv`, `combinedIndexEquiv`, `atomConfigEquiv`: row-major 3D-to-1D voxel indexing
  `v_a = i_a * V^2 + j_a * V + k_a` and combined product indexing
  `c_a = v_a * T + τ_a`.
* `qubitCount`, `equalSuperpositionState`, `voxelQuantumState`: `n = ⌈log₂(V^3 * T)⌉`-qubit
  equal-superposition quantum state in `Cslib.Quantum.Qubits n`
  using `Cslib.BitString.equivFin` and `Cslib.BitString.indexBits`.
* `OutcomeClass`, `classifyOutcome`: partition of `2^n` computational basis outcomes into
  correct atoms, empty voxels, and invalid indices.
-/

public section

namespace Papers.arxiv_2607_26925

open Cslib Cslib.Quantum Finset

/-- An atom characterized by its 3D Euclidean coordinates `(x, y, z) ∈ ℝ³` and discrete chemical
species index `τ ∈ {0, ..., T - 1}` (`main.tex`, Eq. (1) `\label{eq:M}`). -/
@[ext]
structure Atom (T : ℕ) where
  /-- 3D Cartesian coordinates in Euclidean space `ℝ³`. -/
  pos : EuclideanSpace ℝ (Fin 3)
  /-- Discrete atom-type (chemical species) index in `Fin T`. -/
  atomType : Fin T

/-- An ordered `A`-atom molecule with `T` distinct atom types
(`main.tex`, Eq. (1) `\label{eq:M}`). -/
abbrev Molecule (A T : ℕ) : Type := Fin A → Atom T

/-- The geometric centroid `c = (1 / A) ∑_{a=1}^A r_a` of an `A`-atom molecule
(`main.tex`, Appendix B.3 `\label{app:preprocessing}`). -/
noncomputable def centroid {A T : ℕ} (M : Molecule A T) : EuclideanSpace ℝ (Fin 3) :=
  ((A : ℝ)⁻¹) • ∑ a : Fin A, (M a).pos

/-- Centering a molecule at its geometric centroid: `r'_a = r_a - c` while preserving species
(`main.tex`, Appendix B.3 `\label{app:preprocessing}`). -/
noncomputable def centerMolecule {A T : ℕ} (M : Molecule A T) : Molecule A T :=
  fun a ↦ ⟨(M a).pos - centroid M, (M a).atomType⟩

/-- Centering preserves atom types. -/
@[simp]
theorem centerMolecule_atomType {A T : ℕ} (M : Molecule A T) (a : Fin A) :
    (centerMolecule M a).atomType = (M a).atomType := by
  rfl

/-- Centering shifts every atom's position by `- centroid M`. -/
@[simp]
theorem centerMolecule_pos {A T : ℕ} (M : Molecule A T) (a : Fin A) :
    (centerMolecule M a).pos = (M a).pos - centroid M := by
  rfl

/-- Centering preserves all pairwise Euclidean inter-atomic distances. -/
theorem dist_centerMolecule {A T : ℕ} (M : Molecule A T) (a b : Fin A) :
    dist (centerMolecule M a).pos (centerMolecule M b).pos = dist (M a).pos (M b).pos := by
  simp [dist_eq_norm, sub_sub_sub_cancel_right]

/-- For a nonempty molecule (`0 < A`), the centered molecule has centroid `0`. -/
theorem centroid_centerMolecule {A T : ℕ} (hA : 0 < A) (M : Molecule A T) :
    centroid (centerMolecule M) = 0 := by
  simp only [centroid, centerMolecule_pos, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  have hA' : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hA)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hA', one_smul, sub_self, smul_zero]

/-- Centering is idempotent for nonempty molecules (`0 < A`). -/
theorem centerMolecule_idempotent {A T : ℕ} (hA : 0 < A) (M : Molecule A T) :
    centerMolecule (centerMolecule M) = centerMolecule M := by
  funext a
  ext : 1
  · simp [centroid_centerMolecule hA M]
  · rfl

/-- A regular cubic 3D voxel grid with resolution `V` along each axis (`V^3` voxels total) and
positive voxel edge length `s_voxel` (`main.tex`, Section 3.1). -/
@[ext]
structure VoxelGrid where
  /-- Number of voxels `V` along each spatial axis. -/
  res : ℕ
  /-- Positivity of the grid resolution `V > 0`. -/
  res_pos : 0 < res
  /-- Edge length `s_voxel > 0` of each cubic voxel. -/
  voxelSize : ℝ
  /-- Positivity of the voxel edge length `s_voxel > 0`. -/
  voxelSize_pos : 0 < voxelSize

namespace VoxelGrid

/-- Half-extent of the voxel grid along each coordinate axis: `r_grid = V * s_voxel / 2`
(`main.tex`, Section 3.1). -/
noncomputable def halfExtent (G : VoxelGrid) : ℝ :=
  (G.res : ℝ) * G.voxelSize / 2

/-- The grid half-extent is strictly positive. -/
theorem halfExtent_pos (G : VoxelGrid) : 0 < G.halfExtent := by
  unfold halfExtent
  have hV : (0 : ℝ) < G.res := Nat.cast_pos.mpr G.res_pos
  have hs : 0 < G.voxelSize := G.voxelSize_pos
  positivity

/-- Twice the grid half-extent equals the total grid span `V * s_voxel`. -/
theorem two_mul_halfExtent (G : VoxelGrid) : 2 * G.halfExtent = (G.res : ℝ) * G.voxelSize := by
  unfold halfExtent
  ring

/-- 1D voxel index `⌊(u + r_grid) / s_voxel⌋` clipped to `{0, ..., V - 1}`
(`main.tex`, Section 3.1, Eqs. (2)–(4)). -/
noncomputable def axisIndex (G : VoxelGrid) (u : ℝ) : Fin G.res :=
  ⟨min (Int.floor ((u + G.halfExtent) / G.voxelSize)).toNat (G.res - 1),
    by have := G.res_pos; omega⟩

/-- The 1D clipped voxel index is monotone in the real coordinate. -/
theorem axisIndex_mono (G : VoxelGrid) : Monotone G.axisIndex := by
  intro u v huv
  change min (Int.floor ((u + G.halfExtent) / G.voxelSize)).toNat (G.res - 1) ≤
    min (Int.floor ((v + G.halfExtent) / G.voxelSize)).toNat (G.res - 1)
  have hdiv : (u + G.halfExtent) / G.voxelSize ≤ (v + G.halfExtent) / G.voxelSize :=
    div_le_div_of_nonneg_right (by linarith) G.voxelSize_pos.le
  have hfl : Int.floor ((u + G.halfExtent) / G.voxelSize) ≤
      Int.floor ((v + G.halfExtent) / G.voxelSize) := Int.floor_mono hdiv
  exact min_le_min_right _ (Int.toNat_le_toNat hfl)

/-- For a coordinate `u` in the half-open grid span `[-r_grid, r_grid)`, the unclipped floor lies
strictly below `V`, so `axisIndex` equals the exact floor without clipping. -/
theorem axisIndex_val_of_mem_Ico (G : VoxelGrid) {u : ℝ}
    (hlo : -G.halfExtent ≤ u) (hhi : u < G.halfExtent) :
    (G.axisIndex u : ℕ) = (Int.floor ((u + G.halfExtent) / G.voxelSize)).toNat := by
  have h0 : 0 ≤ (u + G.halfExtent) / G.voxelSize :=
    div_nonneg (by linarith) G.voxelSize_pos.le
  have hlt : (u + G.halfExtent) / G.voxelSize < (G.res : ℝ) := by
    rw [div_lt_iff₀ G.voxelSize_pos]
    have h2 : 2 * G.halfExtent = (G.res : ℝ) * G.voxelSize := G.two_mul_halfExtent
    linarith
  have hfl_lt : Int.floor ((u + G.halfExtent) / G.voxelSize) < (G.res : ℤ) :=
    Int.floor_lt.mpr (by exact_mod_cast hlt)
  have hfl_nonneg : (0 : ℤ) ≤ Int.floor ((u + G.halfExtent) / G.voxelSize) :=
    Int.floor_nonneg.mpr h0
  have hnat_lt : (Int.floor ((u + G.halfExtent) / G.voxelSize)).toNat < G.res := by omega
  change min (Int.floor ((u + G.halfExtent) / G.voxelSize)).toNat (G.res - 1) = _
  omega

/-- For a coordinate `u` in the closed grid span `[-r_grid, r_grid]`, the voxel index `i` satisfies
`i * s_voxel - r_grid ≤ u ≤ (i + 1) * s_voxel - r_grid`. -/
theorem mem_voxel_interval_of_mem_Icc (G : VoxelGrid) {u : ℝ}
    (hlo : -G.halfExtent ≤ u) (hhi : u ≤ G.halfExtent) :
    ((G.axisIndex u : ℕ) : ℝ) * G.voxelSize - G.halfExtent ≤ u ∧
    u ≤ (((G.axisIndex u : ℕ) : ℝ) + 1) * G.voxelSize - G.halfExtent := by
  by_cases hlt : u < G.halfExtent
  · rw [G.axisIndex_val_of_mem_Ico hlo hlt]
    set q : ℝ := (u + G.halfExtent) / G.voxelSize
    have hq0 : 0 ≤ q := div_nonneg (by linarith) G.voxelSize_pos.le
    have hfl0 : (0 : ℤ) ≤ Int.floor q := Int.floor_nonneg.mpr hq0
    have hcast : ((Int.floor q).toNat : ℝ) = (Int.floor q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl0
    have h1 : (Int.floor q : ℝ) ≤ q := Int.floor_le q
    have h2 : q < (Int.floor q : ℝ) + 1 := Int.lt_floor_add_one q
    rw [hcast]
    have hmul1 : (Int.floor q : ℝ) * G.voxelSize ≤ u + G.halfExtent :=
      (le_div_iff₀ G.voxelSize_pos).mp h1
    have hmul2 : u + G.halfExtent < ((Int.floor q : ℝ) + 1) * G.voxelSize :=
      (div_lt_iff₀ G.voxelSize_pos).mp h2
    constructor <;> linarith
  · have hu : u = G.halfExtent := le_antisymm hhi (not_lt.mp hlt)
    have hq : (u + G.halfExtent) / G.voxelSize = (G.res : ℝ) := by
      rw [hu, ← two_mul, G.two_mul_halfExtent, mul_div_cancel_right₀ _ G.voxelSize_pos.ne']
    have hidx : (G.axisIndex u : ℕ) = G.res - 1 := by
      change min (Int.floor ((u + G.halfExtent) / G.voxelSize)).toNat (G.res - 1) = G.res - 1
      rw [hq, Int.floor_natCast, Int.toNat_natCast]
      omega
    rw [hidx]
    have hV : 1 ≤ G.res := G.res_pos
    have hcast : ((G.res - 1 : ℕ) : ℝ) = (G.res : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hV
    rw [hcast]
    have h2 : 2 * G.halfExtent = (G.res : ℝ) * G.voxelSize := G.two_mul_halfExtent
    have hs : 0 < G.voxelSize := G.voxelSize_pos
    constructor <;> nlinarith

/-- For a coordinate `u` in the half-open grid span `[-r_grid, r_grid)`, the upper bound in its
voxel interval is strict: `u < (i + 1) * s_voxel - r_grid`. -/
theorem lt_voxel_upper_of_mem_Ico (G : VoxelGrid) {u : ℝ}
    (hlo : -G.halfExtent ≤ u) (hhi : u < G.halfExtent) :
    u < (((G.axisIndex u : ℕ) : ℝ) + 1) * G.voxelSize - G.halfExtent := by
  rw [G.axisIndex_val_of_mem_Ico hlo hhi]
  set q : ℝ := (u + G.halfExtent) / G.voxelSize
  have hq0 : 0 ≤ q := div_nonneg (by linarith) G.voxelSize_pos.le
  have hfl0 : (0 : ℤ) ≤ Int.floor q := Int.floor_nonneg.mpr hq0
  have hcast : ((Int.floor q).toNat : ℝ) = (Int.floor q : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl0
  have h2 : q < (Int.floor q : ℝ) + 1 := Int.lt_floor_add_one q
  rw [hcast]
  have hmul2 : u + G.halfExtent < ((Int.floor q : ℝ) + 1) * G.voxelSize :=
    (div_lt_iff₀ G.voxelSize_pos).mp h2
  linarith

/-- If `u` lies in the half-open voxel interval `[i * s_voxel - r_grid, (i + 1) * s_voxel - r_grid)`
for `i : Fin G.res`, then `G.axisIndex u = i`. -/
theorem axisIndex_eq_of_mem_voxel (G : VoxelGrid) {u : ℝ} (i : Fin G.res)
    (hlo : (i.val : ℝ) * G.voxelSize - G.halfExtent ≤ u)
    (hhi : u < ((i.val : ℝ) + 1) * G.voxelSize - G.halfExtent) :
    G.axisIndex u = i := by
  have hs : 0 < G.voxelSize := G.voxelSize_pos
  have hi_le : (i.val : ℝ) + 1 ≤ (G.res : ℝ) := by exact_mod_cast i.isLt
  have hgrid_lo : -G.halfExtent ≤ u := by
    have : (0 : ℝ) ≤ (i.val : ℝ) * G.voxelSize := by positivity
    linarith
  have hgrid_hi : u < G.halfExtent := by
    have h2 : 2 * G.halfExtent = (G.res : ℝ) * G.voxelSize := G.two_mul_halfExtent
    nlinarith
  apply Fin.ext
  rw [G.axisIndex_val_of_mem_Ico hgrid_lo hgrid_hi]
  have hq_lo : (i.val : ℝ) ≤ (u + G.halfExtent) / G.voxelSize :=
    (le_div_iff₀ hs).mpr (by linarith)
  have hq_hi : (u + G.halfExtent) / G.voxelSize < (i.val : ℝ) + 1 :=
    (div_lt_iff₀ hs).mpr (by linarith)
  have hfl : Int.floor ((u + G.halfExtent) / G.voxelSize) = (i.val : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hq_lo, by exact_mod_cast hq_hi⟩
  rw [hfl, Int.toNat_natCast]

/-- 3D voxel index tuple `(i, j, k) ∈ {0, ..., V - 1}³` for a 3D point `p`
(`main.tex`, Section 3.1, Eqs. (2)–(4)). -/
noncomputable def voxelCoords (G : VoxelGrid) (p : EuclideanSpace ℝ (Fin 3)) :
    Fin G.res × Fin G.res × Fin G.res :=
  (G.axisIndex (p 0), G.axisIndex (p 1), G.axisIndex (p 2))

/-- First (`x`) coordinate of `voxelCoords`. -/
@[simp]
theorem voxelCoords_fst (G : VoxelGrid) (p : EuclideanSpace ℝ (Fin 3)) :
    (G.voxelCoords p).1 = G.axisIndex (p 0) := by
  rfl

/-- Second (`y`) coordinate of `voxelCoords`. -/
@[simp]
theorem voxelCoords_snd_fst (G : VoxelGrid) (p : EuclideanSpace ℝ (Fin 3)) :
    (G.voxelCoords p).2.1 = G.axisIndex (p 1) := by
  rfl

/-- Third (`z`) coordinate of `voxelCoords`. -/
@[simp]
theorem voxelCoords_snd_snd (G : VoxelGrid) (p : EuclideanSpace ℝ (Fin 3)) :
    (G.voxelCoords p).2.2 = G.axisIndex (p 2) := by
  rfl

/-- Predicate asserting that a 3D point lies within the closed cubic grid `[-r_grid, r_grid]³`. -/
def InGrid (G : VoxelGrid) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ d : Fin 3, -G.halfExtent ≤ p d ∧ p d ≤ G.halfExtent

/-- Characterization of `InGrid` by per-axis bounds. -/
theorem inGrid_iff (G : VoxelGrid) (p : EuclideanSpace ℝ (Fin 3)) :
    G.InGrid p ↔ ∀ d : Fin 3, -G.halfExtent ≤ p d ∧ p d ≤ G.halfExtent := by
  rfl

/-- Predicate asserting that a 3D point lies within the half-open grid `[-r_grid, r_grid)³`,
where discretization requires no boundary clipping. -/
def InGridHalfOpen (G : VoxelGrid) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ d : Fin 3, -G.halfExtent ≤ p d ∧ p d < G.halfExtent

/-- Characterization of `InGridHalfOpen` by per-axis bounds. -/
theorem inGridHalfOpen_iff (G : VoxelGrid) (p : EuclideanSpace ℝ (Fin 3)) :
    G.InGridHalfOpen p ↔ ∀ d : Fin 3, -G.halfExtent ≤ p d ∧ p d < G.halfExtent := by
  rfl

/-- Points in the half-open grid lie in the closed grid. -/
theorem InGridHalfOpen.inGrid {G : VoxelGrid} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : G.InGridHalfOpen p) : G.InGrid p :=
  fun d ↦ ⟨(hp d).1, (hp d).2.le⟩

/-- Predicate asserting that all atoms of `M` occupy distinct voxels on grid `G`
(`main.tex`, Section 3.1: "each voxel contains at most one atom"). -/
def CollisionFree (G : VoxelGrid) {A T : ℕ} (M : Molecule A T) : Prop :=
  Function.Injective (fun a ↦ G.voxelCoords (M a).pos)

/-- Characterization of `CollisionFree` by injectivity of voxel coordinates. -/
theorem collisionFree_iff (G : VoxelGrid) {A T : ℕ} (M : Molecule A T) :
    G.CollisionFree M ↔ Function.Injective (fun a ↦ G.voxelCoords (M a).pos) := by
  rfl

/-- Center of the voxel `(i, j, k)`:
`x̂ = (i + 1/2) * s_voxel - r_grid`, and analogously for `ŷ, ẑ`
(`main.tex`, Section 3.3, Eq. (12) `\label{eq:voxel_center}`). -/
noncomputable def voxelCenter (G : VoxelGrid) (idx : Fin G.res × Fin G.res × Fin G.res) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    ((idx.1 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent,
    ((idx.2.1 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent,
    ((idx.2.2 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent]

/-- Coordinate `0` of `voxelCenter`. -/
@[simp]
theorem voxelCenter_zero (G : VoxelGrid) (idx : Fin G.res × Fin G.res × Fin G.res) :
    G.voxelCenter idx 0 = ((idx.1 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent := by
  rfl

/-- Coordinate `1` of `voxelCenter`. -/
@[simp]
theorem voxelCenter_one (G : VoxelGrid) (idx : Fin G.res × Fin G.res × Fin G.res) :
    G.voxelCenter idx 1 = ((idx.2.1 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent := by
  rfl

/-- Coordinate `2` of `voxelCenter`. -/
@[simp]
theorem voxelCenter_two (G : VoxelGrid) (idx : Fin G.res × Fin G.res × Fin G.res) :
    G.voxelCenter idx 2 = ((idx.2.2 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent := by
  rfl

/-- The closed cubic cell of edge length `s_voxel` centered at `G.voxelCenter idx`. -/
def voxelCell (G : VoxelGrid) (idx : Fin G.res × Fin G.res × Fin G.res) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ d : Fin 3,
    G.voxelCenter idx d - G.voxelSize / 2 ≤ p d ∧
    p d ≤ G.voxelCenter idx d + G.voxelSize / 2}

/-- Membership characterization for `voxelCell`. -/
theorem mem_voxelCell_iff (G : VoxelGrid) (idx : Fin G.res × Fin G.res × Fin G.res)
    (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ G.voxelCell idx ↔
      ∀ d : Fin 3,
        G.voxelCenter idx d - G.voxelSize / 2 ≤ p d ∧
        p d ≤ G.voxelCenter idx d + G.voxelSize / 2 := by
  rfl

end VoxelGrid

/-- Row-major bijection between 3D voxel indices `(i, j, k) ∈ {0, ..., V - 1}³` and 1D linear
indices `v = i * V² + j * V + k ∈ {0, ..., V³ - 1}`
(`main.tex`, Eq. (5) `\label{eq:voxel_1d_mapping}`). -/
def voxelLinearEquiv (V : ℕ) : Fin V × Fin V × Fin V ≃ Fin (V ^ 3) :=
  (Equiv.prodAssoc (Fin V) (Fin V) (Fin V)).symm.trans <|
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin V))).trans <|
      finProdFinEquiv.trans (finCongr (by ring : V * V * V = V ^ 3))

/-- Exact row-major index formula `v = i * V² + j * V + k` (`main.tex`, Eq. (5)). -/
theorem voxelLinearEquiv_val (V : ℕ) (i j k : Fin V) :
    (voxelLinearEquiv V (i, j, k) : ℕ) = i.val * V ^ 2 + j.val * V + k.val := by
  simp only [voxelLinearEquiv, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, finCongr_apply, Fin.val_cast,
    finProdFinEquiv, Equiv.coe_fn_mk]
  ring

/-- Inverse coordinate recovery from linear voxel index `v ∈ Fin (V ^ 3)`. -/
theorem voxelLinearEquiv_symm_val (V : ℕ) (v : Fin (V ^ 3)) :
    ((voxelLinearEquiv V).symm v).1.val = v.val / V ^ 2 ∧
    ((voxelLinearEquiv V).symm v).2.1.val = (v.val / V) % V ∧
    ((voxelLinearEquiv V).symm v).2.2.val = v.val % V := by
  have hV : 0 < V := by
    by_contra h
    have h0 : V = 0 := by omega
    subst h0
    exact Fin.elim0 (v.cast (by norm_num))
  set t := (voxelLinearEquiv V).symm v
  have hv : v.val = t.1.val * V ^ 2 + t.2.1.val * V + t.2.2.val := by
    have h := congrArg Fin.val ((voxelLinearEquiv V).apply_symm_apply v)
    rw [voxelLinearEquiv_val] at h
    exact h.symm
  have hj : t.2.1.val < V := t.2.1.isLt
  have hk : t.2.2.val < V := t.2.2.isLt
  have h1 : v.val = V * (t.1.val * V + t.2.1.val) + t.2.2.val := by
    rw [hv]; ring
  have hdivV : v.val / V = t.1.val * V + t.2.1.val := by
    rw [h1, Nat.mul_add_div hV, Nat.div_eq_of_lt hk, add_zero]
  have hmodV : v.val % V = t.2.2.val := by
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have hdivV' : v.val / V = V * t.1.val + t.2.1.val := by
    rw [hdivV]; ring
  have hdivV2 : v.val / V ^ 2 = t.1.val := by
    rw [sq, ← Nat.div_div_eq_div_mul, hdivV', Nat.mul_add_div hV, Nat.div_eq_of_lt hj, add_zero]
  have hmodV2 : (v.val / V) % V = t.2.1.val := by
    rw [hdivV', Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact ⟨hdivV2.symm, hmodV2.symm, hmodV.symm⟩

/-- Product-encoding bijection between `(voxel index, atom type)` and the combined linear index
`c = v * T + τ ∈ {0, ..., V³ T - 1}` (`main.tex`, Eq. (6) `\label{eq:combined_index}`). -/
def combinedIndexEquiv (V T : ℕ) : Fin (V ^ 3) × Fin T ≃ Fin (V ^ 3 * T) :=
  finProdFinEquiv

/-- Exact product-encoding formula `c = v * T + τ` (`main.tex`, Eq. (6)). -/
theorem combinedIndexEquiv_val (V T : ℕ) (v : Fin (V ^ 3)) (τ : Fin T) :
    (combinedIndexEquiv V T (v, τ) : ℕ) = v.val * T + τ.val := by
  simp only [combinedIndexEquiv, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-- Inverse recovery of linear voxel index `v` and atom type `τ` from combined index `c`. -/
theorem combinedIndexEquiv_symm_val (V T : ℕ) (c : Fin (V ^ 3 * T)) :
    ((combinedIndexEquiv V T).symm c).1.val = c.val / T ∧
    ((combinedIndexEquiv V T).symm c).2.val = c.val % T := by
  have hT : 0 < T := by
    by_contra h
    have h0 : T = 0 := by omega
    subst h0
    exact Fin.elim0 (c.cast (by simp))
  set p := (combinedIndexEquiv V T).symm c
  have hc : c.val = T * p.1.val + p.2.val := by
    have h := congrArg Fin.val ((combinedIndexEquiv V T).apply_symm_apply c)
    rw [combinedIndexEquiv_val] at h
    linarith
  have hτ : p.2.val < T := p.2.isLt
  constructor
  · rw [hc, Nat.mul_add_div hT, Nat.div_eq_of_lt hτ, add_zero]
  · rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hτ]

/-- Full single-atom configuration bijection `((i, j, k), τ) ≃ c ∈ {0, ..., V³ T - 1}`. -/
def atomConfigEquiv (V T : ℕ) : (Fin V × Fin V × Fin V) × Fin T ≃ Fin (V ^ 3 * T) :=
  (voxelLinearEquiv V |>.prodCongr (Equiv.refl (Fin T))).trans (combinedIndexEquiv V T)

/-- Explicit value of `atomConfigEquiv`. -/
theorem atomConfigEquiv_val (V T : ℕ) (i j k : Fin V) (τ : Fin T) :
    (atomConfigEquiv V T ((i, j, k), τ) : ℕ) =
      (i.val * V ^ 2 + j.val * V + k.val) * T + τ.val := by
  simp only [atomConfigEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, combinedIndexEquiv_val, voxelLinearEquiv_val]

/-- Combined linear configuration index `c_a ∈ Fin (V³ T)` assigned to an atom on grid `G`
(`main.tex`, Eq. (6)). -/
noncomputable def VoxelGrid.atomIndex (G : VoxelGrid) {T : ℕ} (atom : Atom T) :
    Fin (G.res ^ 3 * T) :=
  atomConfigEquiv G.res T (G.voxelCoords atom.pos, atom.atomType)

/-- Value of `VoxelGrid.atomIndex` in terms of `atomConfigEquiv`. -/
theorem VoxelGrid.atomIndex_eq (G : VoxelGrid) {T : ℕ} (atom : Atom T) :
    G.atomIndex atom = atomConfigEquiv G.res T (G.voxelCoords atom.pos, atom.atomType) := by
  rfl

/-- Voxelization encoding `M^* = {c_1, ..., c_A} ⊆ Fin (V³ T)` of a molecule `M`
(`main.tex`, Eq. (8) `\label{eq:Menc}`). -/
noncomputable def VoxelGrid.encodeMolecule (G : VoxelGrid) {A T : ℕ} (M : Molecule A T) :
    Finset (Fin (G.res ^ 3 * T)) :=
  Finset.univ.image (fun a ↦ G.atomIndex (M a))

/-- Membership characterization for `VoxelGrid.encodeMolecule`. -/
theorem VoxelGrid.mem_encodeMolecule_iff (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (c : Fin (G.res ^ 3 * T)) :
    c ∈ G.encodeMolecule M ↔ ∃ a : Fin A, G.atomIndex (M a) = c := by
  simp [VoxelGrid.encodeMolecule]

/-- On a collision-free grid, the atom-index map `a ↦ c_a` is injective. -/
theorem VoxelGrid.atomIndex_injective_of_collisionFree {G : VoxelGrid} {A T : ℕ}
    {M : Molecule A T} (hcf : G.CollisionFree M) :
    Function.Injective (fun a ↦ G.atomIndex (M a)) := by
  intro a b hab
  unfold VoxelGrid.atomIndex at hab
  have hpair := (atomConfigEquiv G.res T).injective hab
  exact hcf (congrArg Prod.fst hpair)

/-- On a collision-free grid, the encoded configuration set `M^*` has exact cardinality `A`. -/
theorem VoxelGrid.card_encodeMolecule {G : VoxelGrid} {A T : ℕ} {M : Molecule A T}
    (hcf : G.CollisionFree M) :
    (G.encodeMolecule M).card = A := by
  unfold VoxelGrid.encodeMolecule
  rw [Finset.card_image_of_injective _ (G.atomIndex_injective_of_collisionFree hcf),
    Finset.card_univ, Fintype.card_fin]

/-- Number of qubits required to represent single-atom configurations:
`n := ⌈log₂ C⌉ = ⌈log₂ (V³ T)⌉` (`main.tex`, Section 3.1). -/
def qubitCount (V T : ℕ) : ℕ :=
  Nat.clog 2 (V ^ 3 * T)

/-- Explicit formula for `qubitCount` via `Nat.clog`. -/
theorem qubitCount_eq (V T : ℕ) : qubitCount V T = Nat.clog 2 (V ^ 3 * T) := by
  rfl

/-- Single-atom configuration space size `C = V³ T` fits inside the `2^n`-dimensional Hilbert
space with `n = qubitCount V T` qubits. -/
theorem configCount_le_two_pow_qubitCount (V T : ℕ) :
    V ^ 3 * T ≤ 2 ^ qubitCount V T :=
  Nat.le_pow_clog one_lt_two (V ^ 3 * T)

/-- Canonical embedding of valid single-atom indices `Fin (V³ T)` into computational basis indices
`Fin (2 ^ qubitCount V T)`. -/
def configToBasisIndex (V T : ℕ) (c : Fin (V ^ 3 * T)) : Fin (2 ^ qubitCount V T) :=
  Fin.castLE (configCount_le_two_pow_qubitCount V T) c

/-- The underlying natural number of `configToBasisIndex` equals `c.val`. -/
@[simp]
theorem configToBasisIndex_val (V T : ℕ) (c : Fin (V ^ 3 * T)) :
    (configToBasisIndex V T c : ℕ) = c.val := by
  rfl

/-- The embedding of valid single-atom configurations into computational basis indices is
injective. -/
theorem configToBasisIndex_injective (V T : ℕ) :
    Function.Injective (configToBasisIndex V T) :=
  Fin.castLE_injective (configCount_le_two_pow_qubitCount V T)

/-- Little-endian binary encoding of `c : Fin (V³ T)` into an `n`-qubit bitstring via
`Cslib.BitString.indexBits` (`main.tex`, Eq. (10) `\label{eq:b}`). -/
def configToBitstring (V T : ℕ) (c : Fin (V ^ 3 * T)) : BitString (qubitCount V T) :=
  BitString.indexBits c

/-- Decoding `configToBitstring V T c` via `Cslib.BitString.equivFin` recovers
`configToBasisIndex V T c`. -/
@[simp]
theorem equivFin_configToBitstring (V T : ℕ) (c : Fin (V ^ 3 * T)) :
    BitString.equivFin (qubitCount V T) (configToBitstring V T c) = configToBasisIndex V T c := by
  unfold configToBitstring BitString.indexBits configToBasisIndex qubitCount
  simp

/-- Equal-superposition `n`-qubit quantum state over a finite support `S ⊆ Fin (2^n)`:
`|ψ_S⟩ = (1 / √|S|) ∑_{c ∈ S} |c⟩` (`main.tex`, Eq. (9) `\label{eq:quantum_state}`). -/
noncomputable def equalSuperpositionState {n : ℕ} (S : Finset (Fin (2 ^ n))) : Qubits n :=
  (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) • ∑ c ∈ S, ket ((BitString.equivFin n).symm c)

/-- Amplitude of `equalSuperpositionState S` on computational basis bitstring `x : BitString n`. -/
theorem equalSuperpositionState_ofLp {n : ℕ} (S : Finset (Fin (2 ^ n))) (x : BitString n) :
    (equalSuperpositionState S).ofLp x =
      if BitString.equivFin n x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  unfold equalSuperpositionState
  change ((((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ)) *
      (∑ c ∈ S, ket ((BitString.equivFin n).symm c)).ofLp x = _
  have hsum : (∑ c ∈ S, ket ((BitString.equivFin n).symm c)).ofLp x =
      ∑ c ∈ S, (ket ((BitString.equivFin n).symm c)).ofLp x := by
    simp
  rw [hsum]
  simp only [ket_apply]
  have heq : ∀ c : Fin (2 ^ n),
      (x = (BitString.equivFin n).symm c) ↔ BitString.equivFin n x = c :=
    fun c ↦ ⟨fun h ↦ by simp [h], fun h ↦ by rw [← h, Equiv.symm_apply_apply]⟩
  have hite : (∑ c ∈ S, if x = (BitString.equivFin n).symm c then (1 : ℂ) else 0) =
      if BitString.equivFin n x ∈ S then 1 else 0 := by
    trans ∑ c ∈ S, if BitString.equivFin n x = c then (1 : ℂ) else 0
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h : BitString.equivFin n x = c
      · simp [(heq c).mpr h]
      · have h' : x ≠ (BitString.equivFin n).symm c := fun hx ↦ h ((heq c).mp hx)
        simp [h, h']
    · simp
  rw [hite]
  split_ifs <;> simp

/-- Computational-basis support `M^* ⊆ Fin (2 ^ qubitCount V T)` of an encoded molecule. -/
noncomputable def VoxelGrid.encodedBasisSupport (G : VoxelGrid) {A T : ℕ} (M : Molecule A T) :
    Finset (Fin (2 ^ qubitCount G.res T)) :=
  (G.encodeMolecule M).image (configToBasisIndex G.res T)

/-- Membership characterization for `VoxelGrid.encodedBasisSupport`. -/
theorem VoxelGrid.mem_encodedBasisSupport_iff (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (b : Fin (2 ^ qubitCount G.res T)) :
    b ∈ G.encodedBasisSupport M ↔
      ∃ a : Fin A, configToBasisIndex G.res T (G.atomIndex (M a)) = b := by
  simp [VoxelGrid.encodedBasisSupport, VoxelGrid.encodeMolecule]

/-- Every basis index in `G.encodedBasisSupport M` lies strictly below `C = V³ T`. -/
theorem VoxelGrid.val_lt_of_mem_encodedBasisSupport (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    {b : Fin (2 ^ qubitCount G.res T)} (hb : b ∈ G.encodedBasisSupport M) :
    b.val < G.res ^ 3 * T := by
  rcases (G.mem_encodedBasisSupport_iff M b).mp hb with ⟨a, rfl⟩
  exact (G.atomIndex (M a)).isLt

/-- Permuting the ordering of atoms does not change the encoded basis support `M^*`. -/
theorem VoxelGrid.encodedBasisSupport_comp_equiv (G : VoxelGrid) {A T : ℕ} (M : Molecule A T)
    (σ : Equiv.Perm (Fin A)) :
    G.encodedBasisSupport (M ∘ σ) = G.encodedBasisSupport M := by
  ext b
  rw [G.mem_encodedBasisSupport_iff, G.mem_encodedBasisSupport_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨σ a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨σ.symm a, by simpa using ha⟩

/-- On a collision-free grid, the embedded basis support has cardinality `A`. -/
theorem VoxelGrid.card_encodedBasisSupport {G : VoxelGrid} {A T : ℕ} {M : Molecule A T}
    (hcf : G.CollisionFree M) :
    (G.encodedBasisSupport M).card = A := by
  unfold VoxelGrid.encodedBasisSupport
  rw [Finset.card_image_of_injective _ (configToBasisIndex_injective G.res T),
    G.card_encodeMolecule hcf]

/-- Encoded equal-superposition quantum state `|ψ_{M^*}⟩` of molecule `M` on voxel grid `G`
(`main.tex`, Eq. (9) `\label{eq:quantum_state}`). -/
noncomputable def voxelQuantumState (G : VoxelGrid) {A T : ℕ} (M : Molecule A T) :
    Qubits (qubitCount G.res T) :=
  equalSuperpositionState (G.encodedBasisSupport M)

/-- Reduction of `voxelQuantumState` to `equalSuperpositionState` on `encodedBasisSupport`. -/
theorem voxelQuantumState_eq (G : VoxelGrid) {A T : ℕ} (M : Molecule A T) :
    voxelQuantumState G M = equalSuperpositionState (G.encodedBasisSupport M) := by
  rfl

/-- Three-way classification of a computational-basis measurement outcome `b ∈ {0, ..., 2^n - 1}`
(`main.tex`, Section 4.2 `\label{subsec:measurement_statistics}`). -/
inductive OutcomeClass where
  /-- Outcome `b ∈ M^*` matches an encoded atom of the molecule. -/
  | correctAtom
  /-- Outcome `b < C` with `b ∉ M^*` corresponds to an unoccupied voxel/species slot. -/
  | emptyVoxel
  /-- Outcome `b ≥ C` falls outside the valid single-atom encoding subspace. -/
  | invalidIndex
deriving DecidableEq, Repr

/-- Classification of a computational-basis outcome `b : Fin (2^n)` relative to encoding space
size `C` and encoded support `S ⊆ Fin (2^n)` (`main.tex`, Section 4.2). -/
def classifyOutcome {n : ℕ} (C : ℕ) (S : Finset (Fin (2 ^ n))) (b : Fin (2 ^ n)) : OutcomeClass :=
  if b ∈ S then OutcomeClass.correctAtom
  else if b.val < C then OutcomeClass.emptyVoxel
  else OutcomeClass.invalidIndex

/-- An outcome `b ∈ S` is classified as `correctAtom`. -/
theorem classifyOutcome_of_mem {n : ℕ} {C : ℕ} {S : Finset (Fin (2 ^ n))} {b : Fin (2 ^ n)}
    (hb : b ∈ S) : classifyOutcome C S b = OutcomeClass.correctAtom := by
  simp [classifyOutcome, hb]

/-- An outcome `b ∉ S` with `b < C` is classified as `emptyVoxel`. -/
theorem classifyOutcome_of_notMem_lt {n : ℕ} {C : ℕ} {S : Finset (Fin (2 ^ n))} {b : Fin (2 ^ n)}
    (hb : b ∉ S) (hlt : b.val < C) : classifyOutcome C S b = OutcomeClass.emptyVoxel := by
  simp [classifyOutcome, hb, hlt]

/-- An outcome `b ∉ S` with `C ≤ b` is classified as `invalidIndex`. -/
theorem classifyOutcome_of_notMem_le {n : ℕ} {C : ℕ} {S : Finset (Fin (2 ^ n))} {b : Fin (2 ^ n)}
    (hb : b ∉ S) (hle : C ≤ b.val) : classifyOutcome C S b = OutcomeClass.invalidIndex := by
  simp [classifyOutcome, hb, not_lt.mpr hle]

/-- Predicate for a wasted shot (either an empty voxel or an invalid index;
`main.tex`, Section 4.2). -/
def OutcomeClass.isWasted : OutcomeClass → Bool
  | OutcomeClass.correctAtom => false
  | OutcomeClass.emptyVoxel => true
  | OutcomeClass.invalidIndex => true

/-- Correct-atom detections are not wasted shots. -/
@[simp]
theorem OutcomeClass.isWasted_correctAtom : OutcomeClass.correctAtom.isWasted = false := by
  rfl

/-- Empty-voxel detections are wasted shots. -/
@[simp]
theorem OutcomeClass.isWasted_emptyVoxel : OutcomeClass.emptyVoxel.isWasted = true := by
  rfl

/-- Invalid-index detections are wasted shots. -/
@[simp]
theorem OutcomeClass.isWasted_invalidIndex : OutcomeClass.invalidIndex.isWasted = true := by
  rfl

/-- An outcome is non-wasted if and only if it is classified as `correctAtom`. -/
theorem OutcomeClass.isWasted_eq_false_iff (c : OutcomeClass) :
    c.isWasted = false ↔ c = OutcomeClass.correctAtom := by
  cases c <;> simp

end Papers.arxiv_2607_26925

end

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

public import Papers.arxiv_2607_26925.Combinatorics
public import Papers.arxiv_2607_26925.CouponCollector
public import Papers.arxiv_2607_26925.Geometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ethylamine (`C₂H₇N`) Case Study, Tables 1–2, and Joint Non-Vacuity Witnesses

Formalization of the concrete ethylamine benchmark from *Sparse Quantum Voxel Encoding for
Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices* (`arXiv:2607.26925`),
Section 3.3, Section 4.1 (`\label{sec:experiments}`,
Table 1 `\label{tab:encoding}`), Section 4.2,
Appendix C.3 (Table 2 `\label{tab:shot_budgets}`), and Appendix C.4.

## Main definitions

* `ethylamineGrid`: experimental `4 × 4 × 4` voxel grid with edge length `s_voxel = 0.95` Å and
  half-extent `r_grid = 1.9` Å.
* `ethylamineMolecule`: exact centered 10-atom `C₂H₇N` geometry from Table 1 (`T = 3`:
  `0 = C`, `1 = H`, `2 = N`).
* `ethylamineComposition`: chemical composition `![2, 7, 1]` for `C₂H₇N`.
* `ethylamineRefinedGrid`: finer `7 × 7 × 7` grid (`s_voxel = 0.55` Å) satisfying the worst-case
  diagonal separation criterion `√3 * s_voxel < d_min`.
* `shotBudgetReal`: continuous coupon-collector shot budget formula
  `S_{ε,η} = (A / η) (ln A + ln(1 / ε))`.
* `ethylamineErasurePMF`: concrete uniform-erasure measurement PMF over 8-qubit basis outcomes
  for ethylamine at useful-mass efficiency `η ∈ [0, 1]`.

## Main results

* `ethylamine_voxelCount`, `ethylamine_configCount`, `ethylamine_qubitCount`,
  `ethylamine_unusedBasisCount`, `ethylamine_emptyVoxelCount`: exact encoding space dimensions
  (`V³ = 64`, `C = 192`, `n = 8`, `64` invalid indices, `182` empty voxels).
* `ethylamine_inGrid`, `ethylamine_table1_voxelCoords`, `ethylamine_table1_linearVoxel`,
  `ethylamine_table1_combinedIndex`, `ethylamine_collisionFree`: complete machine-checked
  verification of every row and column of Table 1.
* `ethylamine_norm_voxelQuantumState`, `ethylamine_outcome_counts`: unit normalization and
  `(10, 182, 64)` three-way basis partition for ethylamine's 8-qubit state.
* `ethylamine_rms_error`, `ethylamine_max_error_bounds`: experimental quantization error bounds
  `Δ_rms = 0.475` Å and `0.82 < Δ_max < 0.83` Å.
* `ethylamine_refined_collisionFree_witness`: unconditional non-degenerate joint-hypothesis
  witness instantiating `collisionFree_of_sqrt_three_mul_lt` on ethylamine.
* `ethylamine_fixedComp_witness`, `ethylamine_ordered_witness`,
  `ethylamine_config_counts_hierarchy`: concrete combinatorial configuration witnesses and
  cardinality hierarchy for `C₂H₇N`.
* `ethylamine_table2_confidence_90`, `_95`, `_975`, `_99`, `_999`, `_9999`: verification of all
  30 ceiling-rounded shot budgets in Table 2.
* `ethylamine_ideal_confidence_47`, `_70`, `_116`, `ethylamineErasurePMF_confidence_bound`,
  `ethylamineErasurePMF_expected_recall`: end-to-end ideal and erasure-noise readout guarantees
  instantiated directly on ethylamine.
-/

public section

namespace Papers.arxiv_2607_26925

open Cslib.Probability.PMF Finset
open scoped ENNReal

/-! ### Ethylamine Grid and Molecular Geometry (Table 1) -/

/-- Experimental `4 × 4 × 4` cubic voxel grid with edge length `s_voxel = 0.95` Å and half-extent
`r_grid = 1.9` Å (`main.tex`, Section 4.1). -/
@[expose] noncomputable def ethylamineGrid : VoxelGrid where
  res := 4
  res_pos := by norm_num
  voxelSize := 19 / 20
  voxelSize_pos := by norm_num

/-- Grid resolution of `ethylamineGrid` is `V = 4`. -/
@[simp]
theorem ethylamineGrid_res : ethylamineGrid.res = 4 := by
  rfl

/-- Voxel edge length of `ethylamineGrid` is `s_voxel = 19 / 20` (`0.95` Å). -/
@[simp]
theorem ethylamineGrid_voxelSize : ethylamineGrid.voxelSize = 19 / 20 := by
  rfl

/-- Half-extent of `ethylamineGrid` is `r_grid = 19 / 10` (`1.9` Å). -/
theorem ethylamineGrid_halfExtent : ethylamineGrid.halfExtent = 19 / 10 := by
  have h2 := ethylamineGrid.two_mul_halfExtent
  simp only [ethylamineGrid_res, ethylamineGrid_voxelSize] at h2
  norm_num at h2
  linarith

/-- Helper constructing a 3D point in `EuclideanSpace ℝ (Fin 3)` from Cartesian coordinates. -/
private noncomputable def mkPoint (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

/-- Exact 10-atom centered ethylamine (`C₂H₇N`) geometry from Table 1 (`main.tex`), with
chemical species `0 = C`, `1 = H`, `2 = N`. -/
noncomputable def ethylamineMolecule : Molecule 10 3
  | ⟨0, _⟩ => ⟨mkPoint (991 / 1000) (-248 / 1000) (-177 / 1000), ⟨0, by decide⟩⟩
  | ⟨1, _⟩ => ⟨mkPoint (-215 / 1000) (223 / 1000) (618 / 1000), ⟨0, by decide⟩⟩
  | ⟨2, _⟩ => ⟨mkPoint (-1420 / 1000) (222 / 1000) (-203 / 1000), ⟨2, by decide⟩⟩
  | ⟨3, _⟩ => ⟨mkPoint (1179 / 1000) (405 / 1000) (-1036 / 1000), ⟨1, by decide⟩⟩
  | ⟨4, _⟩ => ⟨mkPoint (1885 / 1000) (-241 / 1000) (454 / 1000), ⟨1, by decide⟩⟩
  | ⟨5, _⟩ => ⟨mkPoint (848 / 1000) (-1269 / 1000) (-548 / 1000), ⟨1, by decide⟩⟩
  | ⟨6, _⟩ => ⟨mkPoint (-368 / 1000) (-430 / 1000) (1483 / 1000), ⟨1, by decide⟩⟩
  | ⟨7, _⟩ => ⟨mkPoint (-39 / 1000) (1234 / 1000) (997 / 1000), ⟨1, by decide⟩⟩
  | ⟨8, _⟩ => ⟨mkPoint (-1583 / 1000) (-715 / 1000) (-570 / 1000), ⟨1, by decide⟩⟩
  | ⟨9, _⟩ => ⟨mkPoint (-1279 / 1000) (819 / 1000) (-1017 / 1000), ⟨1, by decide⟩⟩

/-- Chemical composition vector `![2, 7, 1]` of ethylamine (`C₂H₇N`: 2 C, 7 H, 1 N). -/
def ethylamineComposition : Fin 3 → ℕ :=
  ![2, 7, 1]

/-- Ethylamine has total atom count `∑ τ, m τ = 10`. -/
theorem sum_ethylamineComposition : ∑ τ : Fin 3, ethylamineComposition τ = 10 := by
  decide

/-! ### Encoding Space Dimensions and Table 1 Verification -/

/-- The `4 × 4 × 4` experimental grid has `V³ = 64` voxels (`main.tex`, Section 4.1). -/
theorem ethylamine_voxelCount : ethylamineGrid.res ^ 3 = 64 := by
  norm_num [ethylamineGrid_res]

/-- The ethylamine single-atom configuration space has dimension `C = V³ T = 192`
(`main.tex`, Section 4.1). -/
theorem ethylamine_configCount : ethylamineGrid.res ^ 3 * 3 = 192 := by
  norm_num [ethylamineGrid_res]

/-- Ethylamine requires `n = ⌈log₂(192)⌉ = 8` qubits (`main.tex`, Section 4.1). -/
theorem ethylamine_qubitCount : qubitCount ethylamineGrid.res 3 = 8 := by
  rw [qubitCount_eq, ethylamine_configCount]
  decide

/-- Out of `2^8 = 256` basis states, `256 - 192 = 64` are invalid indices (`main.tex`,
Section 4.1 & 4.2). -/
theorem ethylamine_unusedBasisCount :
    2 ^ qubitCount ethylamineGrid.res 3 - ethylamineGrid.res ^ 3 * 3 = 64 := by
  rw [ethylamine_qubitCount, ethylamine_configCount]
  norm_num

/-- Out of `C = 192` valid configurations, `192 - 10 = 182` correspond to unoccupied empty voxels
(`main.tex`, Section 4.2, Figure 3 caption). -/
theorem ethylamine_emptyVoxelCount : ethylamineGrid.res ^ 3 * 3 - 10 = 182 := by
  rw [ethylamine_configCount]

/-- Experimental shot protocol arithmetic (`main.tex`, Section 4.1): 5 shot counts
`{47, 70, 116, 200, 300}` × 10 repetitions yield `50` circuit executions and `7330` total
measurements. -/
theorem ethylamine_experiment_total_shots :
    5 * 10 = 50 ∧ 10 * (47 + 70 + 116 + 200 + 300) = 7330 := by
  norm_num

/-- Every atom of `ethylamineMolecule` lies within `ethylamineGrid`'s closed span `[-1.9, 1.9]³`. -/
theorem ethylamine_inGrid (a : Fin 10) : ethylamineGrid.InGrid (ethylamineMolecule a).pos := by
  rw [ethylamineGrid.inGrid_iff]
  intro d
  rw [ethylamineGrid_halfExtent]
  fin_cases a <;> fin_cases d <;>
    dsimp [ethylamineMolecule, mkPoint, EuclideanSpace.equiv] <;> norm_num

/-- Expected `(i_a, j_a, k_a)` voxel coordinates from Table 1 (`main.tex`). -/
def table1VoxelCoords : Fin 10 → Fin 4 × Fin 4 × Fin 4
  | ⟨0, _⟩ => (3, 1, 1)
  | ⟨1, _⟩ => (1, 2, 2)
  | ⟨2, _⟩ => (0, 2, 1)
  | ⟨3, _⟩ => (3, 2, 0)
  | ⟨4, _⟩ => (3, 1, 2)
  | ⟨5, _⟩ => (2, 0, 1)
  | ⟨6, _⟩ => (1, 1, 3)
  | ⟨7, _⟩ => (1, 3, 3)
  | ⟨8, _⟩ => (0, 1, 1)
  | ⟨9, _⟩ => (0, 2, 0)

/-- Expected 1D linear voxel indices `v_a` from Table 1 (`main.tex`). -/
def table1LinearVoxel : Fin 10 → ℕ
  | ⟨0, _⟩ => 53
  | ⟨1, _⟩ => 26
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 56
  | ⟨4, _⟩ => 54
  | ⟨5, _⟩ => 33
  | ⟨6, _⟩ => 23
  | ⟨7, _⟩ => 31
  | ⟨8, _⟩ => 5
  | ⟨9, _⟩ => 8

/-- Expected combined indices `c_a = 3 v_a + τ_a` from Table 1 (`main.tex`). -/
def table1CombinedIndex : Fin 10 → ℕ
  | ⟨0, _⟩ => 159
  | ⟨1, _⟩ => 78
  | ⟨2, _⟩ => 29
  | ⟨3, _⟩ => 169
  | ⟨4, _⟩ => 163
  | ⟨5, _⟩ => 100
  | ⟨6, _⟩ => 70
  | ⟨7, _⟩ => 94
  | ⟨8, _⟩ => 16
  | ⟨9, _⟩ => 25

/-- Exact verification of every `(i_a, j_a, k_a)` voxel coordinate in Table 1 (`main.tex`). -/
theorem ethylamine_table1_voxelCoords (a : Fin 10) :
    ethylamineGrid.voxelCoords (ethylamineMolecule a).pos = table1VoxelCoords a := by
  have hhalf := ethylamineGrid_halfExtent
  have h1d : ∀ (u : ℝ) (i : Fin 4),
      ((i.val : ℝ) * (19 / 20 : ℝ) - 19 / 10 ≤ u) →
      (u < ((i.val : ℝ) + 1) * (19 / 20 : ℝ) - 19 / 10) →
      ethylamineGrid.axisIndex u = i := by
    intro u i hlo hhi
    exact ethylamineGrid.axisIndex_eq_of_mem_voxel i
      (by simpa [ethylamineGrid_voxelSize, hhalf] using hlo)
      (by simpa [ethylamineGrid_voxelSize, hhalf] using hhi)
  fin_cases a <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [VoxelGrid.voxelCoords_fst, VoxelGrid.voxelCoords_snd_fst,
      VoxelGrid.voxelCoords_snd_snd, ethylamineMolecule, table1VoxelCoords, mkPoint,
      EuclideanSpace.equiv] <;>
    exact h1d _ _ (by norm_num) (by norm_num)

/-- Exact verification of every 1D linear voxel index `v_a` in Table 1 (`main.tex`). -/
theorem ethylamine_table1_linearVoxel (a : Fin 10) :
    (voxelLinearEquiv ethylamineGrid.res (ethylamineGrid.voxelCoords (ethylamineMolecule a).pos) :
        ℕ) = table1LinearVoxel a := by
  rw [ethylamine_table1_voxelCoords a]
  change (voxelLinearEquiv 4 (table1VoxelCoords a) : ℕ) = table1LinearVoxel a
  fin_cases a <;>
    (dsimp only [table1VoxelCoords, table1LinearVoxel]; rw [voxelLinearEquiv_val]; decide)

/-- Exact verification of every combined index `c_a` in Table 1 (`main.tex`). -/
theorem ethylamine_table1_combinedIndex (a : Fin 10) :
    (ethylamineGrid.atomIndex (ethylamineMolecule a) : ℕ) = table1CombinedIndex a := by
  rw [VoxelGrid.atomIndex_eq, ethylamine_table1_voxelCoords a]
  change (atomConfigEquiv 4 3 (table1VoxelCoords a, (ethylamineMolecule a).atomType) : ℕ) =
    table1CombinedIndex a
  fin_cases a <;>
    (dsimp only [table1VoxelCoords, table1CombinedIndex, ethylamineMolecule];
     rw [atomConfigEquiv_val]; decide)

/-- All 10 atoms of ethylamine occupy distinct voxels on the experimental `4 × 4 × 4` grid
(`main.tex`, Section 4.1). -/
theorem ethylamine_collisionFree : ethylamineGrid.CollisionFree ethylamineMolecule := by
  rw [ethylamineGrid.collisionFree_iff]
  intro a b hab
  dsimp only at hab
  rw [ethylamine_table1_voxelCoords a, ethylamine_table1_voxelCoords b] at hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact (by cases hab)

/-- The encoded configuration set `M^*` for ethylamine has cardinality `10`. -/
theorem ethylamine_card_encodeMolecule :
    (ethylamineGrid.encodeMolecule ethylamineMolecule).card = 10 :=
  ethylamineGrid.card_encodeMolecule ethylamine_collisionFree

/-- The encoded 8-qubit quantum state `|ψ_{M^*}⟩` of ethylamine has unit norm. -/
theorem ethylamine_norm_voxelQuantumState :
    ‖voxelQuantumState ethylamineGrid ethylamineMolecule‖ = 1 :=
  norm_voxelQuantumState (by norm_num) ethylamine_collisionFree

/-- Exact `(10, 182, 64)` three-way classification of all `2^8 = 256` computational basis
outcomes for ethylamine (`main.tex`, Section 4.2). -/
theorem ethylamine_outcome_counts :
    let S := ethylamineGrid.encodedBasisSupport ethylamineMolecule
    (Finset.univ.filter fun b ↦ classifyOutcome 192 S b = OutcomeClass.correctAtom).card = 10 ∧
    (Finset.univ.filter fun b ↦ classifyOutcome 192 S b = OutcomeClass.emptyVoxel).card = 182 ∧
    (Finset.univ.filter fun b ↦ classifyOutcome 192 S b = OutcomeClass.invalidIndex).card = 64 := by
  intro S
  have hcard : S.card = 10 := ethylamineGrid.card_encodedBasisSupport ethylamine_collisionFree
  have hC : 192 ≤ 2 ^ qubitCount ethylamineGrid.res 3 := by
    rw [ethylamine_qubitCount]; norm_num
  have hS : ∀ b ∈ S, b.val < 192 := fun b hb ↦ by
    simpa [ethylamine_configCount] using
      ethylamineGrid.val_lt_of_mem_encodedBasisSupport ethylamineMolecule hb
  refine ⟨?_, ?_, ?_⟩
  · rw [card_correctAtom_outcomes, hcard]
  · rw [card_emptyVoxel_outcomes hC hS, hcard]
  · rw [card_invalidIndex_outcomes hC hS, ethylamine_qubitCount]
    norm_num

/-! ### Quantization Error and Refined Collision-Free Witness -/

/-- Exact RMS quantization error on the experimental grid (`main.tex`, Section 3.3):
`Δ_rms = s_voxel / 2 = 0.475` Å (`≈ 0.48` Å). -/
theorem ethylamine_rms_error : ethylamineGrid.voxelSize / 2 = 19 / 40 := by
  norm_num [ethylamineGrid_voxelSize]

/-- Worst-case quantization error on the experimental grid (`main.tex`, Section 3.3):
`0.82 < Δ_max = (√3 / 2) * 0.95 < 0.83` Å (`≈ 0.82` Å). -/
theorem ethylamine_max_error_bounds :
    (82 / 100 : ℝ) < (Real.sqrt 3 / 2) * ethylamineGrid.voxelSize ∧
    (Real.sqrt 3 / 2) * ethylamineGrid.voxelSize < (83 / 100 : ℝ) := by
  rw [ethylamineGrid_voxelSize]
  have hsqrt_lo : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_hi : Real.sqrt 3 < (174 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Refined `7 × 7 × 7` cubic grid (`s_voxel = 0.55` Å, `r_grid = 1.925` Å) satisfying the
sufficient worst-case diagonal separation criterion `√3 * s_voxel < d_min` for ethylamine. -/
noncomputable def ethylamineRefinedGrid : VoxelGrid where
  res := 7
  res_pos := by norm_num
  voxelSize := 11 / 20
  voxelSize_pos := by norm_num

/-- Unconditional non-degenerate joint-hypothesis witness for `collisionFree_of_sqrt_three_mul_lt`
on ethylamine (`main.tex`, Section 3.1 & Section 4.1): all 10 atoms lie inside
`ethylamineRefinedGrid`, every distinct pair of atoms is separated by at least `d_min = 1` Å, and
`√3 * s_voxel < 1`, certifying `ethylamineRefinedGrid.CollisionFree ethylamineMolecule`. -/
theorem ethylamine_refined_collisionFree_witness :
    (∀ a : Fin 10, ethylamineRefinedGrid.InGrid (ethylamineMolecule a).pos) ∧
    (∀ a b : Fin 10, a ≠ b → (1 : ℝ) ≤ dist (ethylamineMolecule a).pos (ethylamineMolecule b).pos) ∧
    Real.sqrt 3 * ethylamineRefinedGrid.voxelSize < 1 ∧
    ethylamineRefinedGrid.CollisionFree ethylamineMolecule := by
  have hhalf : ethylamineRefinedGrid.halfExtent = 77 / 40 := by
    have h2 := ethylamineRefinedGrid.two_mul_halfExtent
    change 2 * ethylamineRefinedGrid.halfExtent = (7 : ℝ) * (11 / 20) at h2
    linarith
  have hin : ∀ a : Fin 10, ethylamineRefinedGrid.InGrid (ethylamineMolecule a).pos := by
    intro a
    rw [ethylamineRefinedGrid.inGrid_iff]
    intro d
    rw [hhalf]
    fin_cases a <;> fin_cases d <;>
      dsimp [ethylamineMolecule, mkPoint, EuclideanSpace.equiv] <;> norm_num
  have hsep : ∀ a b : Fin 10, a ≠ b →
      (1 : ℝ) ≤ dist (ethylamineMolecule a).pos (ethylamineMolecule b).pos := by
    intro a b hab
    rw [EuclideanSpace.dist_eq]
    have h1 : (1 : ℝ) = Real.sqrt 1 := by norm_num
    rw [h1]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      first
      | exact (hab rfl).elim
      | (dsimp [ethylamineMolecule, mkPoint, EuclideanSpace.equiv];
         simp only [Real.dist_eq]; norm_num)
  have hdiag : Real.sqrt 3 * ethylamineRefinedGrid.voxelSize < 1 := by
    change Real.sqrt 3 * (11 / 20 : ℝ) < 1
    have hlt : Real.sqrt 3 < 20 / 11 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact ⟨hin, hsep, hdiag, collisionFree_of_sqrt_three_mul_lt hin hsep hdiag⟩

/-! ### Combinatorial Configuration Witnesses for Ethylamine -/

/-- Unconditional non-degenerate witness of a feasible fixed-composition configuration
(`FixedCompVoxelConfig 4 3 10 ![2, 7, 1]`) directly constructed from ethylamine's Table 1
encoding (`main.tex`, Appendix A `\label{eq:hatCpp}`). -/
theorem ethylamine_fixedComp_witness :
    Nonempty (FixedCompVoxelConfig 4 3 10 ethylamineComposition) := by
  have hcard : (ethylamineGrid.encodeMolecule ethylamineMolecule).card = 10 :=
    ethylamine_card_encodeMolecule
  have hsymm_fst : ∀ a : Fin 10,
      (((combinedIndexEquiv ethylamineGrid.res 3).symm
          (ethylamineGrid.atomIndex (ethylamineMolecule a))).1 : ℕ) =
        table1LinearVoxel a := by
    intro a
    rw [(combinedIndexEquiv_symm_val ethylamineGrid.res 3 _).1, ethylamine_table1_combinedIndex a]
    fin_cases a <;> decide
  have hsymm_snd : ∀ a : Fin 10,
      ((combinedIndexEquiv ethylamineGrid.res 3).symm
          (ethylamineGrid.atomIndex (ethylamineMolecule a))).2 =
        (ethylamineMolecule a).atomType := by
    intro a
    apply Fin.ext
    rw [(combinedIndexEquiv_symm_val ethylamineGrid.res 3 _).2, ethylamine_table1_combinedIndex a]
    fin_cases a <;> decide
  have hdis : Set.InjOn (fun c ↦ ((combinedIndexEquiv ethylamineGrid.res 3).symm c).1)
      ((ethylamineGrid.encodeMolecule ethylamineMolecule :
          Finset (Fin (ethylamineGrid.res ^ 3 * 3))) :
        Set (Fin (ethylamineGrid.res ^ 3 * 3))) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    rcases (ethylamineGrid.mem_encodeMolecule_iff ethylamineMolecule c₁).mp hc₁ with ⟨a, rfl⟩
    rcases (ethylamineGrid.mem_encodeMolecule_iff ethylamineMolecule c₂).mp hc₂ with ⟨b, rfl⟩
    have hv : table1LinearVoxel a = table1LinearVoxel b := by
      have hval := congrArg Fin.val hEq
      rwa [hsymm_fst a, hsymm_fst b] at hval
    have hab : a = b := by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
    rw [hab]
  have hcount : ∀ τ : Fin 3,
      ((ethylamineGrid.encodeMolecule ethylamineMolecule).filter
          fun c ↦ ((combinedIndexEquiv ethylamineGrid.res 3).symm c).2 = τ).card =
        ethylamineComposition τ := by
    intro τ
    have himg : ((ethylamineGrid.encodeMolecule ethylamineMolecule).filter
          fun c ↦ ((combinedIndexEquiv ethylamineGrid.res 3).symm c).2 = τ) =
        (Finset.univ.filter fun a : Fin 10 ↦ (ethylamineMolecule a).atomType = τ).image
          (fun a ↦ ethylamineGrid.atomIndex (ethylamineMolecule a)) := by
      ext c
      simp only [Finset.mem_filter, ethylamineGrid.mem_encodeMolecule_iff, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, hτ⟩
        exact ⟨a, (hsymm_snd a).symm.trans hτ, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, rfl⟩, (hsymm_snd a).trans ha⟩
    rw [himg, Finset.card_image_of_injective _
      (ethylamineGrid.atomIndex_injective_of_collisionFree ethylamine_collisionFree)]
    fin_cases τ <;> decide
  have hcfg : FixedCompVoxelConfig ethylamineGrid.res 3 10 ethylamineComposition :=
    ⟨⟨ethylamineGrid.encodeMolecule ethylamineMolecule, hcard, hdis⟩, hcount⟩
  exact ⟨hcfg⟩

/-- Unconditional non-degenerate witness of an ordered feasible configuration
(`OrderedVoxelConfig 4 3 10`) constructed directly from ethylamine. -/
theorem ethylamine_ordered_witness : Nonempty (OrderedVoxelConfig 4 3 10) := by
  refine ⟨⟨fun a ↦ voxelLinearEquiv 4 (ethylamineGrid.voxelCoords (ethylamineMolecule a).pos),
    fun a ↦ (ethylamineMolecule a).atomType, ?_⟩⟩
  intro a b hab
  exact (ethylamineGrid.collisionFree_iff _).mp ethylamine_collisionFree
    ((voxelLinearEquiv 4).injective hab)

/-- Configuration count hierarchy `\hat{C}'' ≤ \hat{C}' ≤ \hat{C} ≤ C^A` instantiated on
ethylamine (`V = 4`, `T = 3`, `A = 10`, composition `C₂H₇N`; `main.tex`, Appendix A). -/
theorem ethylamine_config_counts_hierarchy :
    fixedCompConfigCount 4 3 10 ethylamineComposition ≤ unorderedConfigCount 4 3 10 ∧
    unorderedConfigCount 4 3 10 ≤ orderedConfigCount 4 3 10 ∧
    orderedConfigCount 4 3 10 ≤ (4 ^ 3 * 3) ^ 10 :=
  ⟨fixedCompConfigCount_le_unorderedConfigCount sum_ethylamineComposition (by norm_num),
    unorderedConfigCount_le_orderedConfigCount 4 3 10,
    orderedConfigCount_le_total 4 3 10⟩

/-! ### Table 2: Complete Verification of All 30 Shot Budgets -/

/-- Continuous erasure-noise shot budget formula (`main.tex`, Appendix C.2, Eq. at line 486):
`S_{ε,η} = (A / η) (ln A + ln(1 / ε))`. -/
noncomputable def shotBudgetReal (A : ℕ) (η ε : ℝ) : ℝ :=
  ((A : ℝ) / η) * (Real.log A + Real.log (1 / ε))

/-- Helper: characterizing `⌈x⌉₊ = n` by `(n - 1) < x ≤ n` for `n ≠ 0`. -/
private theorem ceil_eq_of_Ioc {x : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hlo : ((n - 1 : ℕ) : ℝ) < x) (hhi : x ≤ (n : ℝ)) : ⌈x⌉₊ = n :=
  (Nat.ceil_eq_iff hn).mpr ⟨hlo, hhi⟩

/-- Exact reduction of `ln 10 + ln(1 / ε)` to `a * ln 2 + b * ln 5` for the six Table 2
confidence levels. -/
private theorem log_ten_add_log_inv_eps :
    Real.log 10 + Real.log (1 / (1 / 10 : ℝ)) = 2 * Real.log 2 + 2 * Real.log 5 ∧
    Real.log 10 + Real.log (1 / (1 / 20 : ℝ)) = 3 * Real.log 2 + 2 * Real.log 5 ∧
    Real.log 10 + Real.log (1 / (1 / 40 : ℝ)) = 4 * Real.log 2 + 2 * Real.log 5 ∧
    Real.log 10 + Real.log (1 / (1 / 100 : ℝ)) = 3 * Real.log 2 + 3 * Real.log 5 ∧
    Real.log 10 + Real.log (1 / (1 / 1000 : ℝ)) = 4 * Real.log 2 + 4 * Real.log 5 ∧
    Real.log 10 + Real.log (1 / (1 / 10000 : ℝ)) = 5 * Real.log 2 + 5 * Real.log 5 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    have : (20 : ℝ) = 2 * 10 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), h10]; ring
  have h40 : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
    have : (40 : ℝ) = 2 * 20 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), h20]; ring
  have h100 : Real.log 100 = 2 * Real.log 2 + 2 * Real.log 5 := by
    have : (100 : ℝ) = 10 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow, h10]; ring
  have h1000 : Real.log 1000 = 3 * Real.log 2 + 3 * Real.log 5 := by
    have : (1000 : ℝ) = 10 ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow, h10]; ring
  have h10000 : Real.log 10000 = 4 * Real.log 2 + 4 * Real.log 5 := by
    have : (10000 : ℝ) = 10 ^ (4 : ℕ) := by norm_num
    rw [this, Real.log_pow, h10]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [one_div_one_div]; linarith [h10, h20, h40, h100, h1000, h10000])

/-- Single-entry ceiling evaluator for Table 2 using Mathlib's 9-digit bounds on `ln 2` and
`ln 5`. -/
private theorem ceil_shotBudget10 {η ε a b : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hlog : Real.log 10 + Real.log (1 / ε) = a * Real.log 2 + b * Real.log 5)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η)
    (hlo : ((n - 1 : ℕ) : ℝ) < (10 / η) * (a * 0.6931471803 + b * 1.6094379123))
    (hhi : (10 / η) * (a * 0.6931471808 + b * 1.6094379126) ≤ (n : ℝ)) :
    ⌈shotBudgetReal 10 η ε⌉₊ = n := by
  have hmul : 0 < 10 / η := by positivity
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  apply ceil_eq_of_Ioc hn
  · unfold shotBudgetReal
    rw [show ((10 : ℕ) : ℝ) = 10 by norm_num, hlog]
    have hinner : a * 0.6931471803 + b * 1.6094379123 ≤ a * Real.log 2 + b * Real.log 5 := by
      nlinarith
    nlinarith
  · unfold shotBudgetReal
    rw [show ((10 : ℕ) : ℝ) = 10 by norm_num, hlog]
    have hinner : a * Real.log 2 + b * Real.log 5 ≤ a * 0.6931471808 + b * 1.6094379126 := by
      nlinarith
    nlinarith

/-- Row evaluator verifying all five `η ∈ {1, 0.8, 0.6, 0.4, 0.2}` columns of a Table 2 row. -/
private theorem table2_row_ceils {ε a b : ℝ} {n1 n2 n3 n4 n5 : ℕ}
    (hlog : Real.log 10 + Real.log (1 / ε) = a * Real.log 2 + b * Real.log 5)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : n1 ≠ 0 ∧ ((n1 - 1 : ℕ) : ℝ) < (10 / 1) * (a * 0.6931471803 + b * 1.6094379123) ∧
      (10 / 1) * (a * 0.6931471808 + b * 1.6094379126) ≤ (n1 : ℝ))
    (h2 : n2 ≠ 0 ∧ ((n2 - 1 : ℕ) : ℝ) < (10 / (4 / 5)) * (a * 0.6931471803 + b * 1.6094379123) ∧
      (10 / (4 / 5)) * (a * 0.6931471808 + b * 1.6094379126) ≤ (n2 : ℝ))
    (h3 : n3 ≠ 0 ∧ ((n3 - 1 : ℕ) : ℝ) < (10 / (3 / 5)) * (a * 0.6931471803 + b * 1.6094379123) ∧
      (10 / (3 / 5)) * (a * 0.6931471808 + b * 1.6094379126) ≤ (n3 : ℝ))
    (h4 : n4 ≠ 0 ∧ ((n4 - 1 : ℕ) : ℝ) < (10 / (2 / 5)) * (a * 0.6931471803 + b * 1.6094379123) ∧
      (10 / (2 / 5)) * (a * 0.6931471808 + b * 1.6094379126) ≤ (n4 : ℝ))
    (h5 : n5 ≠ 0 ∧ ((n5 - 1 : ℕ) : ℝ) < (10 / (1 / 5)) * (a * 0.6931471803 + b * 1.6094379123) ∧
      (10 / (1 / 5)) * (a * 0.6931471808 + b * 1.6094379126) ≤ (n5 : ℝ)) :
    ⌈shotBudgetReal 10 1 ε⌉₊ = n1 ∧
    ⌈shotBudgetReal 10 (4 / 5) ε⌉₊ = n2 ∧
    ⌈shotBudgetReal 10 (3 / 5) ε⌉₊ = n3 ∧
    ⌈shotBudgetReal 10 (2 / 5) ε⌉₊ = n4 ∧
    ⌈shotBudgetReal 10 (1 / 5) ε⌉₊ = n5 :=
  ⟨ceil_shotBudget10 h1.1 hlog ha hb (by norm_num) h1.2.1 h1.2.2,
    ceil_shotBudget10 h2.1 hlog ha hb (by norm_num) h2.2.1 h2.2.2,
    ceil_shotBudget10 h3.1 hlog ha hb (by norm_num) h3.2.1 h3.2.2,
    ceil_shotBudget10 h4.1 hlog ha hb (by norm_num) h4.2.1 h4.2.2,
    ceil_shotBudget10 h5.1 hlog ha hb (by norm_num) h5.2.1 h5.2.2⟩

/-- Table 2, Row 1 (`90.00%` confidence, `ε = 0.1`): ceiling-rounded shot budgets for
`η ∈ {1, 0.8, 0.6, 0.4, 0.2}` are `(47, 58, 77, 116, 231)` (`main.tex`). -/
theorem ethylamine_table2_confidence_90 :
    ⌈shotBudgetReal 10 1 (1 / 10)⌉₊ = 47 ∧
    ⌈shotBudgetReal 10 (4 / 5) (1 / 10)⌉₊ = 58 ∧
    ⌈shotBudgetReal 10 (3 / 5) (1 / 10)⌉₊ = 77 ∧
    ⌈shotBudgetReal 10 (2 / 5) (1 / 10)⌉₊ = 116 ∧
    ⌈shotBudgetReal 10 (1 / 5) (1 / 10)⌉₊ = 231 :=
  table2_row_ceils log_ten_add_log_inv_eps.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table 2, Row 2 (`95.00%` confidence, `ε = 0.05`): ceiling-rounded shot budgets for
`η ∈ {1, 0.8, 0.6, 0.4, 0.2}` are `(53, 67, 89, 133, 265)` (`main.tex`). -/
theorem ethylamine_table2_confidence_95 :
    ⌈shotBudgetReal 10 1 (1 / 20)⌉₊ = 53 ∧
    ⌈shotBudgetReal 10 (4 / 5) (1 / 20)⌉₊ = 67 ∧
    ⌈shotBudgetReal 10 (3 / 5) (1 / 20)⌉₊ = 89 ∧
    ⌈shotBudgetReal 10 (2 / 5) (1 / 20)⌉₊ = 133 ∧
    ⌈shotBudgetReal 10 (1 / 5) (1 / 20)⌉₊ = 265 :=
  table2_row_ceils log_ten_add_log_inv_eps.2.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table 2, Row 3 (`97.50%` confidence, `ε = 0.025`): ceiling-rounded shot budgets for
`η ∈ {1, 0.8, 0.6, 0.4, 0.2}` are `(60, 75, 100, 150, 300)` (`main.tex`). -/
theorem ethylamine_table2_confidence_975 :
    ⌈shotBudgetReal 10 1 (1 / 40)⌉₊ = 60 ∧
    ⌈shotBudgetReal 10 (4 / 5) (1 / 40)⌉₊ = 75 ∧
    ⌈shotBudgetReal 10 (3 / 5) (1 / 40)⌉₊ = 100 ∧
    ⌈shotBudgetReal 10 (2 / 5) (1 / 40)⌉₊ = 150 ∧
    ⌈shotBudgetReal 10 (1 / 5) (1 / 40)⌉₊ = 300 :=
  table2_row_ceils log_ten_add_log_inv_eps.2.2.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table 2, Row 4 (`99.00%` confidence, `ε = 0.01`): ceiling-rounded shot budgets for
`η ∈ {1, 0.8, 0.6, 0.4, 0.2}` are `(70, 87, 116, 173, 346)` (`main.tex`). -/
theorem ethylamine_table2_confidence_99 :
    ⌈shotBudgetReal 10 1 (1 / 100)⌉₊ = 70 ∧
    ⌈shotBudgetReal 10 (4 / 5) (1 / 100)⌉₊ = 87 ∧
    ⌈shotBudgetReal 10 (3 / 5) (1 / 100)⌉₊ = 116 ∧
    ⌈shotBudgetReal 10 (2 / 5) (1 / 100)⌉₊ = 173 ∧
    ⌈shotBudgetReal 10 (1 / 5) (1 / 100)⌉₊ = 346 :=
  table2_row_ceils log_ten_add_log_inv_eps.2.2.2.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table 2, Row 5 (`99.90%` confidence, `ε = 0.001`): ceiling-rounded shot budgets for
`η ∈ {1, 0.8, 0.6, 0.4, 0.2}` are `(93, 116, 154, 231, 461)` (`main.tex`). -/
theorem ethylamine_table2_confidence_999 :
    ⌈shotBudgetReal 10 1 (1 / 1000)⌉₊ = 93 ∧
    ⌈shotBudgetReal 10 (4 / 5) (1 / 1000)⌉₊ = 116 ∧
    ⌈shotBudgetReal 10 (3 / 5) (1 / 1000)⌉₊ = 154 ∧
    ⌈shotBudgetReal 10 (2 / 5) (1 / 1000)⌉₊ = 231 ∧
    ⌈shotBudgetReal 10 (1 / 5) (1 / 1000)⌉₊ = 461 :=
  table2_row_ceils log_ten_add_log_inv_eps.2.2.2.2.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Table 2, Row 6 (`99.99%` confidence, `ε = 0.0001`): ceiling-rounded shot budgets for
`η ∈ {1, 0.8, 0.6, 0.4, 0.2}` are `(116, 144, 192, 288, 576)` (`main.tex`). -/
theorem ethylamine_table2_confidence_9999 :
    ⌈shotBudgetReal 10 1 (1 / 10000)⌉₊ = 116 ∧
    ⌈shotBudgetReal 10 (4 / 5) (1 / 10000)⌉₊ = 144 ∧
    ⌈shotBudgetReal 10 (3 / 5) (1 / 10000)⌉₊ = 192 ∧
    ⌈shotBudgetReal 10 (2 / 5) (1 / 10000)⌉₊ = 288 ∧
    ⌈shotBudgetReal 10 (1 / 5) (1 / 10000)⌉₊ = 576 :=
  table2_row_ceils log_ten_add_log_inv_eps.2.2.2.2.2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### End-to-End Ideal & Erasure-Noise Guarantees on Ethylamine -/

/-- End-to-end ideal quantum readout guarantee for ethylamine at `S = 47` shots (`≥ 90%`
confidence; `main.tex`, Section 4.1). -/
theorem ethylamine_ideal_confidence_47 :
    (9 / 10 : ℝ) ≤
      ((iid (decodedVoxelMeasurementPMF ethylamineGrid ethylamineMolecule (by norm_num)
          ethylamine_collisionFree) 47).toOuterMeasure
        {shots | IsCompleteReconstruction
          (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree)
          shots}).toReal := by
  have hceil : ⌈shotBudgetReal 10 1 (1 / 10)⌉₊ = 47 := ethylamine_table2_confidence_90.1
  have hle : (10 : ℝ) * (Real.log (10 : ℕ) + Real.log (1 / (1 / 10 : ℝ))) ≤ (47 : ℝ) := by
    have hc := Nat.le_ceil (shotBudgetReal 10 1 (1 / 10))
    rw [hceil] at hc
    simpa [shotBudgetReal] using hc
  have hconf := ideal_voxel_confidence_bound ethylamineGrid ethylamineMolecule (by norm_num)
    ethylamine_collisionFree (ε := 1 / 10) (by norm_num) hle
  linarith [hconf.2]

/-- End-to-end ideal quantum readout guarantee for ethylamine at `S = 70` shots (`≥ 99%`
confidence; `main.tex`, Section 4.1). -/
theorem ethylamine_ideal_confidence_70 :
    (99 / 100 : ℝ) ≤
      ((iid (decodedVoxelMeasurementPMF ethylamineGrid ethylamineMolecule (by norm_num)
          ethylamine_collisionFree) 70).toOuterMeasure
        {shots | IsCompleteReconstruction
          (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree)
          shots}).toReal := by
  have hceil : ⌈shotBudgetReal 10 1 (1 / 100)⌉₊ = 70 := ethylamine_table2_confidence_99.1
  have hle : (10 : ℝ) * (Real.log (10 : ℕ) + Real.log (1 / (1 / 100 : ℝ))) ≤ (70 : ℝ) := by
    have hc := Nat.le_ceil (shotBudgetReal 10 1 (1 / 100))
    rw [hceil] at hc
    simpa [shotBudgetReal] using hc
  have hconf := ideal_voxel_confidence_bound ethylamineGrid ethylamineMolecule (by norm_num)
    ethylamine_collisionFree (ε := 1 / 100) (by norm_num) hle
  linarith [hconf.2]

/-- End-to-end ideal quantum readout guarantee for ethylamine at `S = 116` shots (`≥ 99.99%`
confidence; `main.tex`, Section 4.1). -/
theorem ethylamine_ideal_confidence_116 :
    (9999 / 10000 : ℝ) ≤
      ((iid (decodedVoxelMeasurementPMF ethylamineGrid ethylamineMolecule (by norm_num)
          ethylamine_collisionFree) 116).toOuterMeasure
        {shots | IsCompleteReconstruction
          (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree)
          shots}).toReal := by
  have hceil : ⌈shotBudgetReal 10 1 (1 / 10000)⌉₊ = 116 := ethylamine_table2_confidence_9999.1
  have hle : (10 : ℝ) * (Real.log (10 : ℕ) + Real.log (1 / (1 / 10000 : ℝ))) ≤ (116 : ℝ) := by
    have hc := Nat.le_ceil (shotBudgetReal 10 1 (1 / 10000))
    rw [hceil] at hc
    simpa [shotBudgetReal] using hc
  have hconf := ideal_voxel_confidence_bound ethylamineGrid ethylamineMolecule (by norm_num)
    ethylamine_collisionFree (ε := 1 / 10000) (by norm_num) hle
  linarith [hconf.2]

/-- Concrete uniform erasure-noise distribution on ethylamine's 8-qubit basis space placing
probability `η / 10` on each of the 10 valid atom basis states and wasted probability `1 - η` on
the invalid basis state `255 ≥ 192`. -/
noncomputable def ethylamineErasurePMF (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    PMF (Fin (2 ^ qubitCount ethylamineGrid.res 3)) := by
  classical
  let S := ethylamineGrid.encodedBasisSupport ethylamineMolecule
  let sink : Fin (2 ^ qubitCount ethylamineGrid.res 3) :=
    ⟨255, by rw [ethylamine_qubitCount]; norm_num⟩
  have hsink_notMem : sink ∉ S := by
    intro hmem
    have hlt := ethylamineGrid.val_lt_of_mem_encodedBasisSupport ethylamineMolecule hmem
    rw [ethylamine_configCount] at hlt
    exact absurd hlt (by decide)
  refine PMF.ofFintype
    (fun b ↦ if b ∈ S then ENNReal.ofReal (η / 10)
      else if b = sink then ENNReal.ofReal (1 - η) else 0) ?_
  have hsum_split : (∑ b : Fin (2 ^ qubitCount ethylamineGrid.res 3),
        if b ∈ S then ENNReal.ofReal (η / 10)
        else if b = sink then ENNReal.ofReal (1 - η) else 0) =
      (∑ b ∈ S, ENNReal.ofReal (η / 10)) +
      (∑ b ∈ Sᶜ, if b = sink then ENNReal.ofReal (1 - η) else 0) := by
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun b hb ↦ by simp [hb]
    · refine Finset.sum_congr rfl fun b hb ↦ by simp [Finset.mem_compl.mp hb]
  rw [hsum_split, Finset.sum_const,
    ethylamineGrid.card_encodedBasisSupport ethylamine_collisionFree, nsmul_eq_mul]
  have hsink_mem : sink ∈ Sᶜ := Finset.mem_compl.mpr hsink_notMem
  rw [Finset.sum_ite_eq' Sᶜ sink (fun _ ↦ ENNReal.ofReal (1 - η))]
  simp only [hsink_mem, ↓reduceIte]
  have h10 : ((10 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (η / 10) = ENNReal.ofReal η := by
    rw [show ((10 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10)]
    congr 1
    ring
  rw [h10, ← ENNReal.ofReal_add hη0 (by linarith)]
  norm_num

/-- Each ethylamine atom receives exact measurement probability `η / 10` under
`ethylamineErasurePMF η`. -/
theorem ethylamineErasurePMF_apply_atom (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (a : Fin 10) :
    (ethylamineErasurePMF η hη0 hη1
      (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree a)).toReal =
      η / 10 := by
  classical
  have hmem : ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree a ∈
      ethylamineGrid.encodedBasisSupport ethylamineMolecule :=
    (ethylamineGrid.mem_encodedBasisSupport_iff ethylamineMolecule _).mpr
      ⟨a, (ethylamineGrid.atomBasisEmbedding_apply
        ethylamineMolecule ethylamine_collisionFree a).symm⟩
  unfold ethylamineErasurePMF
  simp only [PMF.ofFintype_apply, hmem, ↓reduceIte]
  exact ENNReal.toReal_ofReal (by linarith)

/-- Unconditional non-degenerate joint-hypothesis witness instantiating `erasure_confidence_bound`
on `ethylamineErasurePMF (2 / 5)` at `ε = 0.1` and `S = 116` shots (`≥ 90%` confidence, Table 2
Row 1 Column 4). -/
theorem ethylamineErasurePMF_confidence_bound :
    (9 / 10 : ℝ) ≤
      ((iid (ethylamineErasurePMF (2 / 5) (by norm_num) (by norm_num)) 116).toOuterMeasure
        {shots | IsCompleteReconstruction
          (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree)
          shots}).toReal := by
  have hceil : ⌈shotBudgetReal 10 (2 / 5) (1 / 10)⌉₊ = 116 :=
    ethylamine_table2_confidence_90.2.2.2.1
  have hle : ((10 : ℕ) : ℝ) / (2 / 5 : ℝ) *
      (Real.log (10 : ℕ) + Real.log (1 / (1 / 10 : ℝ))) ≤ (116 : ℝ) := by
    have hc := Nat.le_ceil (shotBudgetReal 10 (2 / 5) (1 / 10))
    rw [hceil] at hc
    simpa [shotBudgetReal] using hc
  have hunif : ∀ a : Fin 10,
      (ethylamineErasurePMF (2 / 5) (by norm_num) (by norm_num)
        (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree a)).toReal =
        (2 / 5 : ℝ) / ((10 : ℕ) : ℝ) := by
    intro a
    simpa using ethylamineErasurePMF_apply_atom (2 / 5) (by norm_num) (by norm_num) a
  have hconf := erasure_confidence_bound (by norm_num)
    (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree)
    (ethylamineErasurePMF (2 / 5) (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) < 2 / 5) hunif (ε := 1 / 10) (by norm_num) hle
  linarith [hconf.2]

/-- Unconditional non-degenerate joint-hypothesis witness instantiating `expected_recall_erasure`
and `etaEstimator_expected_recall` directly on `ethylamineErasurePMF`. -/
theorem ethylamineErasurePMF_expected_recall (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (s : ℕ)
    (hs : 0 < s) :
    (∑ shots : Fin s → Fin (2 ^ qubitCount ethylamineGrid.res 3),
        ((iid (ethylamineErasurePMF η hη0 hη1) s) shots).toReal *
          reconstructionRecall
            (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree)
            shots =
      1 - (1 - η / 10) ^ s) ∧
    etaEstimator 10 s (1 - (1 - η / 10) ^ s) = η := by
  constructor
  · have hunif : ∀ a : Fin 10,
        (ethylamineErasurePMF η hη0 hη1
          (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree a)).toReal
          = η / ((10 : ℕ) : ℝ) := fun a ↦ by
      simpa using ethylamineErasurePMF_apply_atom η hη0 hη1 a
    simpa using expected_recall_erasure (by norm_num)
      (ethylamineGrid.atomBasisEmbedding ethylamineMolecule ethylamine_collisionFree)
      (ethylamineErasurePMF η hη0 hη1) hunif
  · simpa using etaEstimator_expected_recall (A := 10) (s := s) (by norm_num) hs
      (by norm_num; linarith)

end Papers.arxiv_2607_26925

end

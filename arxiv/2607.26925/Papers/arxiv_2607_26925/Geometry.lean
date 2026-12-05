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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2607_26925.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voxelization Geometry: Collision-Free Grids and Quantization Error

Formalization of the geometric guarantees of 3D quantum voxelization from
*Sparse Quantum Voxel Encoding for Readout-Efficient Molecular Geometry Reconstruction on NISQ
Devices* (`arXiv:2607.26925`), Section 3.1 and
Section 3.3.

## Main results

* `same_voxel_dist_le`: two points in `[-r_grid, r_grid]³` mapped to the same voxel have
  Euclidean distance at most `√3 * s_voxel`.
* `collisionFree_of_sqrt_three_mul_lt`: if `√3 * s_voxel < d_min` where `d_min` is a lower bound
  on distinct inter-atomic distances, then the voxelization is collision-free (`main.tex`,
  Section 3.1).
* `exists_collisionFree_grid_of_bounds`, `exists_collisionFree_grid`: quantitative linear
  refinement (`V > 2 √3 R / d_min`) and unconditional existence of a collision-free grid for any
  molecule with distinct atomic coordinates.
* `quantization_error_le_max`: worst-case Euclidean quantization error is bounded by
  `Δ_max = (√3 / 2) * s_voxel` (`main.tex`, Section 3.3).
* `quantization_error_attained_at_corner`: the bound `Δ_max = (√3 / 2) * s_voxel` is attained at
  a corner of every voxel.
* `voxelCenter_minimax_optimal`: the voxel center minimizes the worst-case Euclidean error over
  each voxel cube.
* `quantization_rms_error_eq`: under the uniform probability measure on a voxel cube, the exact
  root-mean-square Euclidean error equals `Δ_rms = s_voxel / 2` (`main.tex`, Section 3.3).
-/

public section

namespace Papers.arxiv_2607_26925

open MeasureTheory ProbabilityTheory Finset

/-! ### Collision-Free Voxelization Guarantees -/

/-- Two 1D coordinates in `[-r_grid, r_grid]` assigned the same clipped voxel index differ by at
most `s_voxel`. -/
theorem same_axisIndex_abs_sub_le (G : VoxelGrid) {u v : ℝ}
    (hu : -G.halfExtent ≤ u ∧ u ≤ G.halfExtent)
    (hv : -G.halfExtent ≤ v ∧ v ≤ G.halfExtent)
    (hidx : G.axisIndex u = G.axisIndex v) :
    |u - v| ≤ G.voxelSize := by
  have hu' := G.mem_voxel_interval_of_mem_Icc hu.1 hu.2
  have hv' := G.mem_voxel_interval_of_mem_Icc hv.1 hv.2
  rw [hidx] at hu'
  rw [abs_le]
  constructor <;> linarith

/-- Two 3D points in the closed grid `[-r_grid, r_grid]³` assigned the same voxel lie within
Euclidean distance at most the voxel cube diagonal `√3 * s_voxel`. -/
theorem same_voxel_dist_le (G : VoxelGrid) {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : G.InGrid p) (hq : G.InGrid q)
    (hvox : G.voxelCoords p = G.voxelCoords q) :
    dist p q ≤ Real.sqrt 3 * G.voxelSize := by
  rw [G.inGrid_iff] at hp hq
  have h0 : G.axisIndex (p 0) = G.axisIndex (q 0) := by
    simpa only [VoxelGrid.voxelCoords_fst] using congrArg Prod.fst hvox
  have h1 : G.axisIndex (p 1) = G.axisIndex (q 1) := by
    simpa only [VoxelGrid.voxelCoords_snd_fst] using congrArg (fun t ↦ t.2.1) hvox
  have h2 : G.axisIndex (p 2) = G.axisIndex (q 2) := by
    simpa only [VoxelGrid.voxelCoords_snd_snd] using congrArg (fun t ↦ t.2.2) hvox
  have hd : ∀ d : Fin 3, dist (p d) (q d) ^ 2 ≤ G.voxelSize ^ 2 := by
    intro d
    rw [Real.dist_eq]
    have habs : |p d - q d| ≤ G.voxelSize := by
      fin_cases d
      · exact same_axisIndex_abs_sub_le G (hp 0) (hq 0) h0
      · exact same_axisIndex_abs_sub_le G (hp 1) (hq 1) h1
      · exact same_axisIndex_abs_sub_le G (hp 2) (hq 2) h2
    nlinarith [abs_nonneg (p d - q d), G.voxelSize_pos]
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ d : Fin 3, dist (p d) (q d) ^ 2 ≤ 3 * G.voxelSize ^ 2 := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun d _ ↦ hd d
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  calc
    Real.sqrt (∑ d : Fin 3, dist (p d) (q d) ^ 2)
      ≤ Real.sqrt (3 * G.voxelSize ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 3 * Real.sqrt (G.voxelSize ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 3 * G.voxelSize := by rw [Real.sqrt_sq G.voxelSize_pos.le]

/-- Sufficient collision-free voxelization criterion (`main.tex`, Section 3.1):
if every atom lies in the grid, distinct atoms are separated by at least `d_min`, and the voxel
diagonal satisfies `√3 * s_voxel < d_min`, then all atoms occupy distinct voxels. -/
theorem collisionFree_of_sqrt_three_mul_lt {G : VoxelGrid} {A T : ℕ} {M : Molecule A T}
    {dMin : ℝ} (hin : ∀ a, G.InGrid (M a).pos)
    (hsep : ∀ a b : Fin A, a ≠ b → dMin ≤ dist (M a).pos (M b).pos)
    (hdiag : Real.sqrt 3 * G.voxelSize < dMin) :
    G.CollisionFree M := by
  rw [G.collisionFree_iff]
  intro a b hvox
  by_contra hne
  have hle : dist (M a).pos (M b).pos ≤ Real.sqrt 3 * G.voxelSize :=
    same_voxel_dist_le G (hin a) (hin b) hvox
  have hge : dMin ≤ dist (M a).pos (M b).pos := hsep a b hne
  linarith

/-- Quantitative linear refinement construction (`main.tex`, Section 3.1):
given a bounding radius `R > 0` containing all atomic coordinates and a positive minimum
inter-atomic distance `d_min > 0`, any resolution `V > 2 √3 R / d_min` with voxel size
`s_voxel = 2 R / V` produces a collision-free grid covering all atoms. -/
theorem exists_collisionFree_grid_of_bounds {A T : ℕ} {M : Molecule A T} {R dMin : ℝ}
    (hR : 0 < R) (hd : 0 < dMin)
    (hbound : ∀ a : Fin A, ∀ d : Fin 3, |(M a).pos d| ≤ R)
    (hsep : ∀ a b : Fin A, a ≠ b → dMin ≤ dist (M a).pos (M b).pos)
    {V : ℕ} (hV : 2 * Real.sqrt 3 * R / dMin < (V : ℝ)) :
    ∃ G : VoxelGrid,
      G.res = V ∧ G.voxelSize = 2 * R / V ∧ G.halfExtent = R ∧
      (∀ a, G.InGrid (M a).pos) ∧ G.CollisionFree M := by
  have hVpos_real : (0 : ℝ) < V := by
    have hnum : 0 < 2 * Real.sqrt 3 * R / dMin := by positivity
    linarith
  have hVpos : 0 < V := by exact_mod_cast hVpos_real
  have hspos : 0 < 2 * R / (V : ℝ) := by positivity
  let G : VoxelGrid := ⟨V, hVpos, 2 * R / (V : ℝ), hspos⟩
  have hhalf : G.halfExtent = R := by
    have h2 : 2 * G.halfExtent = (G.res : ℝ) * G.voxelSize := G.two_mul_halfExtent
    have hprod : (V : ℝ) * (2 * R / (V : ℝ)) = 2 * R := mul_div_cancel₀ _ hVpos_real.ne'
    change (V : ℝ) * (2 * R / (V : ℝ)) = 2 * R at hprod
    have hG2 : 2 * G.halfExtent = 2 * R := by simpa [G] using h2.trans hprod
    linarith
  have hin : ∀ a, G.InGrid (M a).pos := by
    intro a
    rw [G.inGrid_iff]
    intro d
    rw [hhalf]
    exact abs_le.mp (hbound a d)
  have hdiag : Real.sqrt 3 * G.voxelSize < dMin := by
    have h1 : 2 * Real.sqrt 3 * R < (V : ℝ) * dMin := (div_lt_iff₀ hd).mp hV
    have h2 : Real.sqrt 3 * (2 * R / (V : ℝ)) = 2 * Real.sqrt 3 * R / (V : ℝ) := by ring
    change Real.sqrt 3 * (2 * R / (V : ℝ)) < dMin
    rw [h2, div_lt_iff₀ hVpos_real]
    linarith
  exact ⟨G, rfl, rfl, hhalf, hin, collisionFree_of_sqrt_three_mul_lt hin hsep hdiag⟩

/-- Unconditional existence of a collision-free voxel grid (`main.tex`, Section 3.1):
every finite molecule with pairwise distinct 3D atomic positions admits a collision-free grid
containing all its atoms. -/
theorem exists_collisionFree_grid {A T : ℕ} (M : Molecule A T)
    (hinj : Function.Injective (fun a ↦ (M a).pos)) :
    ∃ G : VoxelGrid, (∀ a, G.InGrid (M a).pos) ∧ G.CollisionFree M := by
  let R : ℝ := 1 + ∑ a : Fin A, ∑ d : Fin 3, |(M a).pos d|
  have hR : 0 < R := by
    have hnn : 0 ≤ ∑ a : Fin A, ∑ d : Fin 3, |(M a).pos d| :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun d _ ↦ abs_nonneg _
    linarith
  have hbound : ∀ a : Fin A, ∀ d : Fin 3, |(M a).pos d| ≤ R := by
    intro a d
    have h1 : |(M a).pos d| ≤ ∑ d' : Fin 3, |(M a).pos d'| :=
      Finset.single_le_sum (f := fun d' : Fin 3 ↦ |(M a).pos d'|)
        (fun d' _ ↦ abs_nonneg _) (Finset.mem_univ d)
    have h2 : ∑ d' : Fin 3, |(M a).pos d'| ≤ ∑ a' : Fin A, ∑ d' : Fin 3, |(M a').pos d'| :=
      Finset.single_le_sum (f := fun a' : Fin A ↦ ∑ d' : Fin 3, |(M a').pos d'|)
        (fun a' _ ↦ Finset.sum_nonneg fun d' _ ↦ abs_nonneg _)
        (Finset.mem_univ a)
    linarith
  let offDiag : Finset (Fin A × Fin A) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  by_cases hemp : offDiag.Nonempty
  · let dists : Finset ℝ := offDiag.image fun p ↦ dist (M p.1).pos (M p.2).pos
    have hd_ne : dists.Nonempty := hemp.image _
    let dMin : ℝ := dists.min' hd_ne
    have hd_pos : 0 < dMin := by
      have hmem : dMin ∈ dists := Finset.min'_mem dists hd_ne
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      rw [← hpeq]
      exact dist_pos.mpr (fun heq ↦ hne (hinj heq))
    have hsep : ∀ a b : Fin A, a ≠ b → dMin ≤ dist (M a).pos (M b).pos := by
      intro a b hab
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
    obtain ⟨V, hV⟩ := exists_nat_gt (2 * Real.sqrt 3 * R / dMin)
    obtain ⟨G, _, _, _, hin, hcf⟩ :=
      exists_collisionFree_grid_of_bounds hR hd_pos hbound hsep hV
    exact ⟨G, hin, hcf⟩
  · have hsep : ∀ a b : Fin A, a ≠ b → (1 : ℝ) ≤ dist (M a).pos (M b).pos := by
      intro a b hab
      exfalso
      exact hemp ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    obtain ⟨V, hV⟩ := exists_nat_gt (2 * Real.sqrt 3 * R / 1)
    obtain ⟨G, _, _, _, hin, hcf⟩ :=
      exists_collisionFree_grid_of_bounds hR one_pos hbound hsep hV
    exact ⟨G, hin, hcf⟩

/-! ### Quantization Error Bounds and Minimax Optimality -/

/-- Worst-case per-axis quantization error bound (`main.tex`, Section 3.3):
for any point `p ∈ [-r_grid, r_grid]³`, each coordinate differs from the decoded voxel center by
at most `s_voxel / 2`. -/
theorem abs_sub_voxelCenter_le (G : VoxelGrid) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : G.InGrid p) (d : Fin 3) :
    |p d - G.voxelCenter (G.voxelCoords p) d| ≤ G.voxelSize / 2 := by
  rw [G.inGrid_iff] at hp
  match d with
  | 0 =>
    have hmem := G.mem_voxel_interval_of_mem_Icc (hp 0).1 (hp 0).2
    rw [VoxelGrid.voxelCenter_zero, VoxelGrid.voxelCoords_fst, abs_le]
    constructor <;> linarith
  | 1 =>
    have hmem := G.mem_voxel_interval_of_mem_Icc (hp 1).1 (hp 1).2
    rw [VoxelGrid.voxelCenter_one, VoxelGrid.voxelCoords_snd_fst, abs_le]
    constructor <;> linarith
  | 2 =>
    have hmem := G.mem_voxel_interval_of_mem_Icc (hp 2).1 (hp 2).2
    rw [VoxelGrid.voxelCenter_two, VoxelGrid.voxelCoords_snd_snd, abs_le]
    constructor <;> linarith

/-- Every point in the closed grid lies in the closed voxel cell of its assigned voxel. -/
theorem mem_voxelCell_of_inGrid (G : VoxelGrid) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : G.InGrid p) :
    p ∈ G.voxelCell (G.voxelCoords p) := by
  rw [G.mem_voxelCell_iff]
  intro d
  have h := abs_le.mp (abs_sub_voxelCenter_le G hp d)
  constructor <;> linarith

/-- Worst-case Euclidean quantization error bound (`main.tex`, Section 3.3):
decoding every voxel to its center incurs Euclidean coordinate error at most
`Δ_max = (√3 / 2) * s_voxel`. -/
theorem quantization_error_le_max (G : VoxelGrid) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : G.InGrid p) :
    dist p (G.voxelCenter (G.voxelCoords p)) ≤ (Real.sqrt 3 / 2) * G.voxelSize := by
  rw [EuclideanSpace.dist_eq]
  have hd : ∀ d : Fin 3,
      dist (p d) (G.voxelCenter (G.voxelCoords p) d) ^ 2 ≤ (G.voxelSize / 2) ^ 2 := by
    intro d
    rw [Real.dist_eq]
    have habs := abs_sub_voxelCenter_le G hp d
    nlinarith [abs_nonneg (p d - G.voxelCenter (G.voxelCoords p) d), G.voxelSize_pos]
  have hsum : ∑ d : Fin 3, dist (p d) (G.voxelCenter (G.voxelCoords p) d) ^ 2 ≤
      3 * (G.voxelSize / 2) ^ 2 := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun d _ ↦ hd d
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  calc
    Real.sqrt (∑ d : Fin 3, dist (p d) (G.voxelCenter (G.voxelCoords p) d) ^ 2)
      ≤ Real.sqrt (3 * (G.voxelSize / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 3 * Real.sqrt ((G.voxelSize / 2) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 3 * (G.voxelSize / 2) := by
        rw [Real.sqrt_sq (by linarith [G.voxelSize_pos])]
    _ = (Real.sqrt 3 / 2) * G.voxelSize := by ring

/-- Sharpness of the worst-case quantization error bound (`main.tex`, Section 3.3):
for every voxel `(i, j, k)`, its lower corner lies in the grid, maps to `(i, j, k)`, lies in the
voxel cell, and attains Euclidean error exactly `Δ_max = (√3 / 2) * s_voxel`. -/
theorem quantization_error_attained_at_corner (G : VoxelGrid)
    (idx : Fin G.res × Fin G.res × Fin G.res) :
    ∃ p : EuclideanSpace ℝ (Fin 3),
      G.InGrid p ∧ p ∈ G.voxelCell idx ∧ G.voxelCoords p = idx ∧
      dist p (G.voxelCenter idx) = (Real.sqrt 3 / 2) * G.voxelSize := by
  let p : EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm fun d ↦ G.voxelCenter idx d - G.voxelSize / 2
  have hp_d : ∀ d : Fin 3, p d = G.voxelCenter idx d - G.voxelSize / 2 := fun _ ↦ rfl
  have hs : 0 < G.voxelSize := G.voxelSize_pos
  have hcoord : G.voxelCoords p = idx := by
    ext
    · rw [VoxelGrid.voxelCoords_fst, hp_d 0, VoxelGrid.voxelCenter_zero]
      have h := G.axisIndex_eq_of_mem_voxel idx.1 (u :=
        ((idx.1 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent - G.voxelSize / 2)
        (by linarith) (by linarith)
      exact congrArg Fin.val h
    · rw [VoxelGrid.voxelCoords_snd_fst, hp_d 1, VoxelGrid.voxelCenter_one]
      have h := G.axisIndex_eq_of_mem_voxel idx.2.1 (u :=
        ((idx.2.1 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent - G.voxelSize / 2)
        (by linarith) (by linarith)
      exact congrArg Fin.val h
    · rw [VoxelGrid.voxelCoords_snd_snd, hp_d 2, VoxelGrid.voxelCenter_two]
      have h := G.axisIndex_eq_of_mem_voxel idx.2.2 (u :=
        ((idx.2.2 : ℕ) + (1 / 2 : ℝ)) * G.voxelSize - G.halfExtent - G.voxelSize / 2)
        (by linarith) (by linarith)
      exact congrArg Fin.val h
  have hin : G.InGrid p := by
    rw [G.inGrid_iff]
    intro d
    have h2 : 2 * G.halfExtent = (G.res : ℝ) * G.voxelSize := G.two_mul_halfExtent
    match d with
    | 0 =>
      rw [hp_d 0, VoxelGrid.voxelCenter_zero]
      have hlt : (idx.1.val : ℝ) ≤ (G.res : ℝ) := by exact_mod_cast idx.1.isLt.le
      have hnn : (0 : ℝ) ≤ (idx.1.val : ℝ) * G.voxelSize := by positivity
      constructor <;> nlinarith
    | 1 =>
      rw [hp_d 1, VoxelGrid.voxelCenter_one]
      have hlt : (idx.2.1.val : ℝ) ≤ (G.res : ℝ) := by exact_mod_cast idx.2.1.isLt.le
      have hnn : (0 : ℝ) ≤ (idx.2.1.val : ℝ) * G.voxelSize := by positivity
      constructor <;> nlinarith
    | 2 =>
      rw [hp_d 2, VoxelGrid.voxelCenter_two]
      have hlt : (idx.2.2.val : ℝ) ≤ (G.res : ℝ) := by exact_mod_cast idx.2.2.isLt.le
      have hnn : (0 : ℝ) ≤ (idx.2.2.val : ℝ) * G.voxelSize := by positivity
      constructor <;> nlinarith
  have hcell : p ∈ G.voxelCell idx := by
    rw [G.mem_voxelCell_iff]
    intro d
    rw [hp_d d]
    constructor <;> linarith
  have hdist : dist p (G.voxelCenter idx) = (Real.sqrt 3 / 2) * G.voxelSize := by
    rw [EuclideanSpace.dist_eq]
    have hterm : ∀ d : Fin 3, dist (p d) (G.voxelCenter idx d) ^ 2 = (G.voxelSize / 2) ^ 2 := by
      intro d
      rw [Real.dist_eq, hp_d d]
      have hsub : G.voxelCenter idx d - G.voxelSize / 2 - G.voxelCenter idx d =
          -(G.voxelSize / 2) := by ring
      rw [hsub, abs_neg, abs_of_pos (by linarith)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    ring
  exact ⟨p, hin, hcell, hcoord, hdist⟩

/-- Minimax optimality of the voxel center (`main.tex`, Section 3.3: "This is the estimator
minimizing the worst-case error within a voxel"): for any alternative decoded point `q ∈ ℝ³`,
some corner `p` of the voxel cell has `dist p q ≥ (√3 / 2) * s_voxel`. -/
theorem voxelCenter_minimax_optimal (G : VoxelGrid)
    (idx : Fin G.res × Fin G.res × Fin G.res) (q : EuclideanSpace ℝ (Fin 3)) :
    ∃ p ∈ G.voxelCell idx, (Real.sqrt 3 / 2) * G.voxelSize ≤ dist p q := by
  let p : EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm fun d ↦
      if G.voxelCenter idx d ≤ q d then
        G.voxelCenter idx d - G.voxelSize / 2
      else
        G.voxelCenter idx d + G.voxelSize / 2
  have hp_d : ∀ d : Fin 3, p d =
      if G.voxelCenter idx d ≤ q d then
        G.voxelCenter idx d - G.voxelSize / 2
      else
        G.voxelCenter idx d + G.voxelSize / 2 := fun _ ↦ rfl
  have hs : 0 < G.voxelSize := G.voxelSize_pos
  have hcell : p ∈ G.voxelCell idx := by
    rw [G.mem_voxelCell_iff]
    intro d
    rw [hp_d d]
    split_ifs <;> constructor <;> linarith
  have hdist : (Real.sqrt 3 / 2) * G.voxelSize ≤ dist p q := by
    rw [EuclideanSpace.dist_eq]
    have hd : ∀ d : Fin 3, (G.voxelSize / 2) ^ 2 ≤ dist (p d) (q d) ^ 2 := by
      intro d
      rw [Real.dist_eq, hp_d d]
      have habs : G.voxelSize / 2 ≤ |if G.voxelCenter idx d ≤ q d then
          G.voxelCenter idx d - G.voxelSize / 2 - q d
        else G.voxelCenter idx d + G.voxelSize / 2 - q d| := by
        split_ifs with hle
        · rw [abs_of_nonpos (by linarith)]
          linarith
        · rw [abs_of_nonneg (by linarith)]
          linarith
      have hite : (if G.voxelCenter idx d ≤ q d then G.voxelCenter idx d - G.voxelSize / 2
          else G.voxelCenter idx d + G.voxelSize / 2) - q d =
        if G.voxelCenter idx d ≤ q d then G.voxelCenter idx d - G.voxelSize / 2 - q d
        else G.voxelCenter idx d + G.voxelSize / 2 - q d := by
        split_ifs <;> rfl
      rw [hite]
      nlinarith [abs_nonneg (if G.voxelCenter idx d ≤ q d then
        G.voxelCenter idx d - G.voxelSize / 2 - q d
      else G.voxelCenter idx d + G.voxelSize / 2 - q d)]
    have hsum : 3 * (G.voxelSize / 2) ^ 2 ≤ ∑ d : Fin 3, dist (p d) (q d) ^ 2 := by
      have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun d _ ↦ hd d
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    calc
      (Real.sqrt 3 / 2) * G.voxelSize
        = Real.sqrt 3 * (G.voxelSize / 2) := by ring
      _ = Real.sqrt 3 * Real.sqrt ((G.voxelSize / 2) ^ 2) := by
          rw [Real.sqrt_sq (by linarith)]
      _ = Real.sqrt (3 * (G.voxelSize / 2) ^ 2) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (∑ d : Fin 3, dist (p d) (q d) ^ 2) := Real.sqrt_le_sqrt hsum
  exact ⟨p, hcell, hdist⟩

/-! ### Uniform-Distribution RMS Quantization Error -/

/-- Exact 1D second moment about the center of an interval `[c - s/2, c + s/2]` under the uniform
conditional Lebesgue probability measure: `𝔼[(X - c)²] = s² / 12`. -/
private theorem uniform_interval_sq_moment (c s : ℝ) (hs : 0 < s) :
    ∫ t : ℝ, (t - c) ^ 2 ∂(ProbabilityTheory.cond volume (Set.Icc (c - s / 2) (c + s / 2))) =
      s ^ 2 / 12 := by
  have hvol : volume (Set.Icc (c - s / 2) (c + s / 2)) = ENNReal.ofReal s := by
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [ProbabilityTheory.cond, hvol, MeasureTheory.integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hs.le]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c - s / 2 ≤ c + s / 2)]
  have hshift : ∫ t in (c - s / 2)..(c + s / 2), (t - c) ^ 2 =
      ∫ u in (-(s / 2))..(s / 2), u ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) c
      (a := c - s / 2) (b := c + s / 2)
    have hlo : c - s / 2 - c = -(s / 2) := by ring
    have hhi : c + s / 2 - c = s / 2 := by ring
    rw [hlo, hhi] at h
    exact h
  rw [hshift, integral_pow]
  have hs' : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- The product of 1D conditional uniform measures on `[c_d - s/2, c_d + s/2]` equals the 3D
conditional Lebesgue measure on the box `Set.univ.pi (fun d ↦ Icc (c_d - s/2) (c_d + s/2))`. -/
private theorem pi_cond_Icc_eq_cond_pi (c : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s) :
    Measure.pi (fun d : Fin 3 ↦
        ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (c d - s / 2) (c d + s / 2))) =
      ProbabilityTheory.cond (volume : Measure (Fin 3 → ℝ))
        (Set.univ.pi fun d : Fin 3 ↦ Set.Icc (c d - s / 2) (c d + s / 2)) := by
  let I : Fin 3 → Set ℝ := fun d ↦ Set.Icc (c d - s / 2) (c d + s / 2)
  have hI_meas : ∀ d : Fin 3, MeasurableSet (I d) := fun _ ↦ measurableSet_Icc
  have hvol1 : ∀ d : Fin 3, (volume : Measure ℝ) (I d) = ENNReal.ofReal s := by
    intro d
    rw [Real.volume_Icc]
    congr 1
    ring
  have hvol3 : (volume : Measure (Fin 3 → ℝ)) (Set.univ.pi I) =
      ∏ d : Fin 3, (volume : Measure ℝ) (I d) := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi I) = _
    rw [Measure.pi_pi]
  have hprob1 :
      ∀ d : Fin 3, IsProbabilityMeasure (ProbabilityTheory.cond (volume : Measure ℝ) (I d)) :=
    fun d ↦ ⟨by
      rw [ProbabilityTheory.cond_apply (hI_meas d), Set.inter_univ, hvol1 d]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top⟩
  refine Measure.pi_eq (μ := fun d : Fin 3 ↦ ProbabilityTheory.cond (volume : Measure ℝ) (I d))
    fun t ht ↦ ?_
  rw [ProbabilityTheory.cond_apply (MeasurableSet.univ_pi hI_meas), hvol3]
  have hinter : Set.univ.pi I ∩ Set.univ.pi t = Set.univ.pi (fun d ↦ I d ∩ t d) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ_pi]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hinter]
  have hvol_inter : (volume : Measure (Fin 3 → ℝ)) (Set.univ.pi (fun d ↦ I d ∩ t d)) =
      ∏ d : Fin 3, (volume : Measure ℝ) (I d ∩ t d) := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
  rw [hvol_inter]
  have hinv_prod : (∏ d : Fin 3, (volume : Measure ℝ) (I d))⁻¹ =
      ∏ d : Fin 3, ((volume : Measure ℝ) (I d))⁻¹ := by
    simp [hvol1, ENNReal.inv_pow]
  rw [hinv_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [ProbabilityTheory.cond_apply (hI_meas d)]

/-- Exact mean-square quantization error under the uniform probability distribution on a voxel
cube (`main.tex`, Section 3.3): `𝔼[‖X - x̂‖₂²] = s_voxel² / 4`. -/
theorem quantization_mse_eq (G : VoxelGrid) (idx : Fin G.res × Fin G.res × Fin G.res) :
    ∫ p, dist p (G.voxelCenter idx) ^ 2 ∂(ProbabilityTheory.cond volume (G.voxelCell idx)) =
      G.voxelSize ^ 2 / 4 := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let c : Fin 3 → ℝ := fun d ↦ G.voxelCenter idx d
  let box : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun d : Fin 3 ↦ Set.Icc (c d - G.voxelSize / 2) (c d + G.voxelSize / 2)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcell_eq : G.voxelCell idx = e ⁻¹' box := by
    ext p
    simp only [G.mem_voxelCell_iff, Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_Icc, e, c]
    rfl
  have hvol_cell : volume (G.voxelCell idx) = volume box := by
    rw [hcell_eq, hmp.measure_preimage hbox_meas.nullMeasurableSet]
  have hcond_mp : MeasurePreserving e
      (ProbabilityTheory.cond volume (G.voxelCell idx))
      (ProbabilityTheory.cond volume box) := by
    refine ⟨e.measurable, ?_⟩
    ext t ht
    rw [Measure.map_apply e.measurable ht,
      ProbabilityTheory.cond_apply (hcell_eq ▸ hbox_meas.preimage e.measurable),
      ProbabilityTheory.cond_apply hbox_meas, hvol_cell, hcell_eq, ← Set.preimage_inter,
      hmp.measure_preimage (hbox_meas.inter ht).nullMeasurableSet]
  have hdist_sq : ∀ p : EuclideanSpace ℝ (Fin 3),
      dist p (G.voxelCenter idx) ^ 2 = ∑ d : Fin 3, (e p d - c d) ^ 2 := by
    intro p
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun d _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
    rfl
  simp_rw [hdist_sq]
  have hchange :
      ∫ p, ∑ d : Fin 3, (e p d - c d) ^ 2 ∂(ProbabilityTheory.cond volume (G.voxelCell idx)) =
      ∫ y : Fin 3 → ℝ, ∑ d : Fin 3, (y d - c d) ^ 2 ∂(ProbabilityTheory.cond volume box) :=
    hcond_mp.integral_comp e.measurableEmbedding (fun y : Fin 3 → ℝ ↦ ∑ d : Fin 3, (y d - c d) ^ 2)
  rw [hchange]
  rw [← pi_cond_Icc_eq_cond_pi c G.voxelSize G.voxelSize_pos]
  let μ : Fin 3 → Measure ℝ := fun d ↦
    ProbabilityTheory.cond volume (Set.Icc (c d - G.voxelSize / 2) (c d + G.voxelSize / 2))
  have hprob : ∀ d : Fin 3, IsProbabilityMeasure (μ d) := fun d ↦ ⟨by
    have hvol : (volume : Measure ℝ) (Set.Icc (c d - G.voxelSize / 2) (c d + G.voxelSize / 2)) =
        ENNReal.ofReal G.voxelSize := by
      rw [Real.volume_Icc]
      congr 1
      ring
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_univ, hvol]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr G.voxelSize_pos).ne'
      ENNReal.ofReal_ne_top⟩
  have hint : ∀ d : Fin 3,
      Integrable (fun y : Fin 3 → ℝ ↦ (y d - c d) ^ 2) (Measure.pi μ) := by
    intro d
    have h1 : Integrable (fun t : ℝ ↦ (t - c d) ^ 2) (μ d) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (t - c d) ^ 2)
          (Set.Icc (c d - G.voxelSize / 2) (c d + G.voxelSize / 2)) :=
        ((continuous_id.sub continuous_const).pow 2).continuousOn
      have hint_on : Integrable (fun t : ℝ ↦ (t - c d) ^ 2)
          ((volume : Measure ℝ).restrict
            (Set.Icc (c d - G.voxelSize / 2) (c d + G.voxelSize / 2))) :=
        hcont.integrableOn_Icc
      change Integrable _ ((volume (Set.Icc _ _))⁻¹ • volume.restrict _)
      exact hint_on.smul_measure (ENNReal.inv_ne_top.mpr (by
        rw [Real.volume_Icc]
        have hsub : c d + G.voxelSize / 2 - (c d - G.voxelSize / 2) = G.voxelSize := by ring
        rw [hsub]
        exact (ENNReal.ofReal_pos.mpr G.voxelSize_pos).ne'))
    have hmp_d : MeasurePreserving (Function.eval d) (Measure.pi μ) (μ d) :=
      MeasureTheory.measurePreserving_eval μ d
    refine ⟨(((continuous_apply d).sub continuous_const).pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hl : ∫⁻ y : Fin 3 → ℝ, ‖(y d - c d) ^ 2‖ₑ ∂Measure.pi μ =
        ∫⁻ t : ℝ, ‖(t - c d) ^ 2‖ₑ ∂(μ d) :=
      hmp_d.lintegral_comp (((continuous_id.sub continuous_const).pow 2).eNorm.measurable)
    rw [hl]
    exact h1.2
  rw [MeasureTheory.integral_finsetSum _ fun d _ ↦ hint d]
  have heach : ∀ d : Fin 3,
      ∫ y : Fin 3 → ℝ, (y d - c d) ^ 2 ∂Measure.pi μ = G.voxelSize ^ 2 / 12 := by
    intro d
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ (t - c d) ^ 2) (μ d) :=
      ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
    have hev := MeasureTheory.integral_comp_eval (μ := μ) (i := d) hm
    rw [hev]
    exact uniform_interval_sq_moment (c d) G.voxelSize G.voxelSize_pos
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Root-mean-square quantization error under uniform atomic positions within a voxel
(`main.tex`, Section 3.3): `Δ_rms = √(𝔼[‖X - x̂‖₂²]) = s_voxel / 2`. -/
theorem quantization_rms_error_eq (G : VoxelGrid) (idx : Fin G.res × Fin G.res × Fin G.res) :
    Real.sqrt
        (∫ p, dist p (G.voxelCenter idx) ^ 2 ∂(ProbabilityTheory.cond volume (G.voxelCell idx))) =
      G.voxelSize / 2 := by
  rw [quantization_mse_eq G idx]
  have hsq : G.voxelSize ^ 2 / 4 = (G.voxelSize / 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith [G.voxelSize_pos])]

end Papers.arxiv_2607_26925

end

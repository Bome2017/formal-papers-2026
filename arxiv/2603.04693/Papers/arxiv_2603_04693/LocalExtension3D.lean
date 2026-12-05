module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.LocalExtension2D
public import Papers.arxiv_2603_04693.VirtualSurfaces3D

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 3D and Higher-Dimensional Obstacles to Minimal Locally Regulated Partitions

This module formalizes the 3-dimensional obstacle theorem, its higher-dimensional corollary, and
Theorem 1.3 from Sections 1 and 5 of Su Gao and Steve
Jackson, *On regulated partitions* (`arXiv:2603.04693v1`), proved under standard Lean axioms.

## Main declarations

- The concrete 3-dimensional obstacle (`fig:5`):
  `Papers.arxiv_2603_04693.obstacleCube3`, `Papers.arxiv_2603_04693.obstacleBox0`,
  `Papers.arxiv_2603_04693.obstacleBox1`, `Papers.arxiv_2603_04693.obstacleBox2`,
  `Papers.arxiv_2603_04693.obstacleFamily3`, `Papers.arxiv_2603_04693.obstacleFamily3_le`,
  `Papers.arxiv_2603_04693.obstacleFamily3_pairwiseDisjoint_Icc`,
  `Papers.arxiv_2603_04693.obstacleFamily3_pairwiseDisjoint_Ioo`.
- Section 5 3D obstacle theorem (L1095):
  `Papers.arxiv_2603_04693.not_exists_isMinimalLocallyRegulated_obstacleFamily3`,
  `Papers.arxiv_2603_04693.exists_obstacle_minimal_locally_regulated_dim3`.
- Section 5 $n$-dimensional obstacle corollary (L1137) and arbitrary-box lifting:
  `Papers.arxiv_2603_04693.exists_obstacle_minimal_locally_regulated`.
- Theorem 1.3:
  `Papers.arxiv_2603_04693.minimal_locally_regulated_extension_dichotomy`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 5: Theorem (L1095) and Figure `fig:5` (L1099), Corollary (L1137).
  - Section 1: Theorem 1.3 (L273).
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

/-! ### 1. The Concrete 3-Dimensional Obstacle (`fig:5`) -/

section ConcreteObstacle3D

private def vec2 (a₀ a₁ : ℝ) : Fin 2 → ℝ :=
  fun k ↦ match k with
  | 0 => a₀
  | 1 => a₁

private def mkBox2 (a₀ b₀ a₁ b₁ : ℝ) (h0 : a₀ < b₀) (h1 : a₁ < b₁) : Box (Fin 2) where
  lower := vec2 a₀ a₁
  upper := vec2 b₀ b₁
  lower_lt_upper := fun k ↦ by fin_cases k <;> simpa [vec2] using ‹_›

/-- The cube $R = [0, 4]^3$ of Figure `fig:5`. -/
def obstacleCube3 : Box (Fin 3) where
  lower := fun _ ↦ 0
  upper := fun _ ↦ 4
  lower_lt_upper := fun _ ↦ by norm_num

/-- Definitional unfolding of `Papers.arxiv_2603_04693.obstacleCube3`. -/
lemma obstacleCube3_def :
    obstacleCube3 = ⟨fun _ ↦ 0, fun _ ↦ 4, fun _ ↦ by norm_num⟩ := by
  rfl

@[simp] lemma obstacleCube3_lower (k : Fin 3) : obstacleCube3.lower k = 0 := by rfl

@[simp] lemma obstacleCube3_upper (k : Fin 3) : obstacleCube3.upper k = 4 := by rfl

/-- The subrectangle $P_0 = [0, 3] \times [0, 2] \times [0, 1]$ of Figure `fig:5`. -/
def obstacleBox0 : Box (Fin 3) where
  lower := fun _ ↦ 0
  upper := fun k ↦ match k with | 0 => 3 | 1 => 2 | 2 => 1
  lower_lt_upper := fun k ↦ by fin_cases k <;> norm_num

/-- Definitional unfolding of `Papers.arxiv_2603_04693.obstacleBox0`. -/
lemma obstacleBox0_def :
    obstacleBox0 = ⟨fun _ ↦ 0, fun k ↦ match k with | 0 => 3 | 1 => 2 | 2 => 1,
      fun k ↦ by fin_cases k <;> norm_num⟩ := by
  rfl

@[simp] lemma obstacleBox0_lower_0 : obstacleBox0.lower 0 = 0 := by rfl
@[simp] lemma obstacleBox0_lower_1 : obstacleBox0.lower 1 = 0 := by rfl
@[simp] lemma obstacleBox0_lower_2 : obstacleBox0.lower 2 = 0 := by rfl
@[simp] lemma obstacleBox0_upper_0 : obstacleBox0.upper 0 = 3 := by rfl
@[simp] lemma obstacleBox0_upper_1 : obstacleBox0.upper 1 = 2 := by rfl
@[simp] lemma obstacleBox0_upper_2 : obstacleBox0.upper 2 = 1 := by rfl

/-- The subrectangle $P_1 = [2, 4] \times [3, 4] \times [0, 3]$ of Figure `fig:5`. -/
def obstacleBox1 : Box (Fin 3) where
  lower := fun k ↦ match k with | 0 => 2 | 1 => 3 | 2 => 0
  upper := fun k ↦ match k with | 0 => 4 | 1 => 4 | 2 => 3
  lower_lt_upper := fun k ↦ by fin_cases k <;> norm_num

/-- Definitional unfolding of `Papers.arxiv_2603_04693.obstacleBox1`. -/
lemma obstacleBox1_def :
    obstacleBox1 = ⟨fun k ↦ match k with | 0 => 2 | 1 => 3 | 2 => 0,
      fun k ↦ match k with | 0 => 4 | 1 => 4 | 2 => 3,
      fun k ↦ by fin_cases k <;> norm_num⟩ := by
  rfl

@[simp] lemma obstacleBox1_lower_0 : obstacleBox1.lower 0 = 2 := by rfl
@[simp] lemma obstacleBox1_lower_1 : obstacleBox1.lower 1 = 3 := by rfl
@[simp] lemma obstacleBox1_lower_2 : obstacleBox1.lower 2 = 0 := by rfl
@[simp] lemma obstacleBox1_upper_0 : obstacleBox1.upper 0 = 4 := by rfl
@[simp] lemma obstacleBox1_upper_1 : obstacleBox1.upper 1 = 4 := by rfl
@[simp] lemma obstacleBox1_upper_2 : obstacleBox1.upper 2 = 3 := by rfl

/-- The subrectangle $P_2 = [0, 1] \times [1, 4] \times [2, 4]$ of Figure `fig:5`. -/
def obstacleBox2 : Box (Fin 3) where
  lower := fun k ↦ match k with | 0 => 0 | 1 => 1 | 2 => 2
  upper := fun k ↦ match k with | 0 => 1 | 1 => 4 | 2 => 4
  lower_lt_upper := fun k ↦ by fin_cases k <;> norm_num

/-- Definitional unfolding of `Papers.arxiv_2603_04693.obstacleBox2`. -/
lemma obstacleBox2_def :
    obstacleBox2 = ⟨fun k ↦ match k with | 0 => 0 | 1 => 1 | 2 => 2,
      fun k ↦ match k with | 0 => 1 | 1 => 4 | 2 => 4,
      fun k ↦ by fin_cases k <;> norm_num⟩ := by
  rfl

@[simp] lemma obstacleBox2_lower_0 : obstacleBox2.lower 0 = 0 := by rfl
@[simp] lemma obstacleBox2_lower_1 : obstacleBox2.lower 1 = 1 := by rfl
@[simp] lemma obstacleBox2_lower_2 : obstacleBox2.lower 2 = 2 := by rfl
@[simp] lemma obstacleBox2_upper_0 : obstacleBox2.upper 0 = 1 := by rfl
@[simp] lemma obstacleBox2_upper_1 : obstacleBox2.upper 1 = 4 := by rfl
@[simp] lemma obstacleBox2_upper_2 : obstacleBox2.upper 2 = 4 := by rfl

/-- The 3-element obstacle family $\mathcal{P}_0 = \{P_0, P_1, P_2\}$ inside $[0, 4]^3$. -/
noncomputable def obstacleFamily3 : Finset (Box (Fin 3)) :=
  by classical exact {obstacleBox0, obstacleBox1, obstacleBox2}

/-- Definitional unfolding of `Papers.arxiv_2603_04693.obstacleFamily3`. -/
lemma obstacleFamily3_def :
    obstacleFamily3 = (by classical exact {obstacleBox0, obstacleBox1, obstacleBox2}) := by
  rfl

lemma obstacleBox0_mem_obstacleFamily3 : obstacleBox0 ∈ obstacleFamily3 := by
  classical simp [obstacleFamily3_def]

lemma obstacleBox1_mem_obstacleFamily3 : obstacleBox1 ∈ obstacleFamily3 := by
  classical simp [obstacleFamily3_def]

lemma obstacleBox2_mem_obstacleFamily3 : obstacleBox2 ∈ obstacleFamily3 := by
  classical simp [obstacleFamily3_def]

/-- Every box in `obstacleFamily3` is a subbox of `obstacleCube3`. -/
theorem obstacleFamily3_le : ∀ Q ∈ obstacleFamily3, Q ≤ obstacleCube3 := by
  classical
  intro Q hQ
  simp only [obstacleFamily3_def, Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl <;>
    exact Box.le_iff_bounds.mpr ⟨fun k ↦ by fin_cases k <;> norm_num [obstacleCube3,
      obstacleBox0, obstacleBox1, obstacleBox2],
      fun k ↦ by fin_cases k <;> norm_num [obstacleCube3,
      obstacleBox0, obstacleBox1, obstacleBox2]⟩

private lemma disjoint_Icc_obstacleBox0_obstacleBox1 :
    Disjoint (Box.Icc obstacleBox0) (Box.Icc obstacleBox1) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have h0 := (mem_boxIcc_iff.mp hx0 1).2
  have h1 := (mem_boxIcc_iff.mp hx1 1).1
  simp only [obstacleBox0_upper_1, obstacleBox1_lower_1] at h0 h1
  linarith

private lemma disjoint_Icc_obstacleBox0_obstacleBox2 :
    Disjoint (Box.Icc obstacleBox0) (Box.Icc obstacleBox2) := by
  rw [Set.disjoint_left]
  intro x hx0 hx2
  have h0 := (mem_boxIcc_iff.mp hx0 2).2
  have h2 := (mem_boxIcc_iff.mp hx2 2).1
  simp only [obstacleBox0_upper_2, obstacleBox2_lower_2] at h0 h2
  linarith

private lemma disjoint_Icc_obstacleBox1_obstacleBox2 :
    Disjoint (Box.Icc obstacleBox1) (Box.Icc obstacleBox2) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 := (mem_boxIcc_iff.mp hx1 0).1
  have h2 := (mem_boxIcc_iff.mp hx2 0).2
  simp only [obstacleBox1_lower_0, obstacleBox2_upper_0] at h1 h2
  linarith

/-- The three boxes of `obstacleFamily3` are pairwise disjoint as closed boxes. -/
theorem obstacleFamily3_pairwiseDisjoint_Icc :
    (obstacleFamily3 : Set (Box (Fin 3))).PairwiseDisjoint (fun Q ↦ Box.Icc Q) := by
  classical
  intro A hA B hB hne
  simp only [Finset.mem_coe, obstacleFamily3_def, Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact disjoint_Icc_obstacleBox0_obstacleBox1
  · exact disjoint_Icc_obstacleBox0_obstacleBox2
  · exact disjoint_Icc_obstacleBox0_obstacleBox1.symm
  · exact absurd rfl hne
  · exact disjoint_Icc_obstacleBox1_obstacleBox2
  · exact disjoint_Icc_obstacleBox0_obstacleBox2.symm
  · exact disjoint_Icc_obstacleBox1_obstacleBox2.symm
  · exact absurd rfl hne

/-- The three boxes of `obstacleFamily3` are pairwise interior-disjoint. -/
theorem obstacleFamily3_pairwiseDisjoint_Ioo :
    (obstacleFamily3 : Set (Box (Fin 3))).PairwiseDisjoint (fun Q ↦ Box.Ioo Q) :=
  fun A hA B hB hne ↦
    (obstacleFamily3_pairwiseDisjoint_Icc hA hB hne).mono
      (Box.Ioo_subset_Icc A) (Box.Ioo_subset_Icc B)

end ConcreteObstacle3D

/-! ### 2. Proof of the 3-Dimensional Obstacle Theorem (Section 5, L1095) -/

section Proof3D

private lemma box_ext {ι : Type*} {P Q : Box ι}
    (hlo : ∀ i, P.lower i = Q.lower i) (hup : ∀ i, P.upper i = Q.upper i) : P = Q := by
  cases P; cases Q; simp only [Box.mk.injEq]; exact ⟨funext hlo, funext hup⟩

private lemma box_face2_lower (Q : Box (Fin 3)) (i : Fin 2) :
    (Q.face 2).lower i = Q.lower i.castSucc := by fin_cases i <;> rfl

private lemma box_face2_upper (Q : Box (Fin 3)) (i : Fin 2) :
    (Q.face 2).upper i = Q.upper i.castSucc := by fin_cases i <;> rfl

private lemma snoc_2 (y : Fin 2 → ℝ) (z : ℝ) : (Fin.snoc y z : Fin 3 → ℝ) 2 = z :=
  Fin.snoc_last (α := fun _ ↦ ℝ) z y

private lemma snoc_castSucc (y : Fin 2 → ℝ) (z : ℝ) (i : Fin 2) :
    (Fin.snoc y z : Fin 3 → ℝ) i.castSucc = y i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) z y i

private lemma snoc_mem_boxIoo_iff {Q : Box (Fin 3)} {y : Fin 2 → ℝ} {z : ℝ} :
    (Fin.snoc y z : Fin 3 → ℝ) ∈ Box.Ioo Q ↔
      y ∈ Box.Ioo (Q.face 2) ∧ Q.lower 2 < z ∧ z < Q.upper 2 := by
  simp only [mem_boxIoo_iff, box_face2_lower, box_face2_upper]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [snoc_castSucc] using h i.castSucc,
    by simpa [snoc_2] using h (2 : Fin 3)⟩, fun ⟨hy, hz⟩ i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · change Q.lower 2 < (Fin.snoc y z : Fin 3 → ℝ) 2 ∧ (Fin.snoc y z : Fin 3 → ℝ) 2 < Q.upper 2
    simpa [snoc_2] using hz
  · simpa [snoc_castSucc] using hy j

private lemma isOpen_boxIoo {n : ℕ} (B : Box (Fin n)) : IsOpen (Box.Ioo B) := by
  rw [← interior_boxIcc B]; exact isOpen_interior

private lemma isConnected_boxIoo {n : ℕ} (B : Box (Fin n)) : IsConnected (Box.Ioo B) := by
  refine ⟨⟨fun i ↦ (B.lower i + B.upper i) / 2, mem_boxIoo_iff.mpr fun i ↦ ?_⟩, ?_⟩
  · have := B.lower_lt_upper i; constructor <;> linarith
  · exact isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioo

private lemma not_mem_biUnion_frontier_of_mem_boxIoo {R : Box (Fin 3)}
    {P : Finset (Box (Fin 3))} (hpart : IsLocallyRegulatedPartition R P)
    {Q : Box (Fin 3)} (hQ : Q ∈ P) {x : Fin 3 → ℝ} (hx : x ∈ Box.Ioo Q) :
    x ∉ ⋃ Q' ∈ P, frontier (Box.Icc Q') := by
  intro hmem
  obtain ⟨Q', hQ', hxQ'⟩ := Set.mem_iUnion₂.mp hmem
  rw [frontier_boxIcc] at hxQ'
  by_cases hEq : Q = Q'
  · subst hEq; exact hxQ'.2 hx
  · have hcl : x ∈ closure (Box.Ioo Q') := by rw [closure_boxIoo]; exact hxQ'.1
    obtain ⟨w, hwQ, hwQ'⟩ := mem_closure_iff.mp hcl (Box.Ioo Q) (isOpen_boxIoo Q) hx
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ hQ' hEq) hwQ hwQ'

/-- For any level `d ∈ (0, 3)`, the open projection `(2, 4) × (3, 4)` of `P₁` is disjoint from
`levelUnion3 P d`. -/
private lemma disjoint_P1_levelUnion3 {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition obstacleCube3 P) (hP1 : obstacleBox1 ∈ P)
    {d : ℝ} (hd0 : 0 < d) (hd3 : d < 3) :
    Disjoint (Box.Ioo (obstacleBox1.face 2)) (levelUnion3 P d) := by
  rw [Set.disjoint_left]
  intro y hy1 hyU
  obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.mp (levelUnion3_def P d ▸ hyU)
  obtain ⟨hQP, hQup⟩ := mem_levelBelow3_iff.mp hQ
  have hQne : Q ≠ obstacleBox1 := by
    rintro rfl
    simp only [obstacleBox1_upper_2] at hQup
    linarith
  have hcl : y ∈ closure (Box.Ioo (Q.face 2)) := by rw [closure_boxIoo]; exact hyQ
  obtain ⟨w, hw1, hwQ⟩ :=
    mem_closure_iff.mp hcl (Box.Ioo (obstacleBox1.face 2)) (isOpen_boxIoo _) hy1
  have hQlo0 : 0 ≤ Q.lower 2 := by
    simpa [obstacleCube3_lower] using (Box.le_iff_bounds.mp (hpart.isCover.le_of_mem hQP)).1 2
  have hQlt : Q.lower 2 < d := hQup ▸ Q.lower_lt_upper 2
  let z : ℝ := (Q.lower 2 + d) / 2
  have hzQ : (Fin.snoc w z : Fin 3 → ℝ) ∈ Box.Ioo Q :=
    snoc_mem_boxIoo_iff.mpr ⟨hwQ, by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hz1 : (Fin.snoc w z : Fin 3 → ℝ) ∈ Box.Ioo obstacleBox1 :=
    snoc_mem_boxIoo_iff.mpr ⟨hw1, by simp [z]; linarith, by simp [z]; linarith⟩
  exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQP hP1 hQne) hzQ hz1

/-- Any maximal surface on level `d ∈ (0, 3)` containing `π₁₂(P₀)` satisfies `M.upper 1 ≤ 3`. -/
private lemma upper_one_le_three_of_maxSurface3 {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition obstacleCube3 P) (hP1 : obstacleBox1 ∈ P)
    {d : ℝ} (hd0 : 0 < d) (hd3 : d < 3) {M : Box (Fin 2)}
    (hM : IsMaximalSurface3 obstacleCube3 P d (Box.Icc M))
    (hP0M : Box.Icc (obstacleBox0.face 2) ⊆ Box.Icc M) :
    M.upper 1 ≤ 3 := by
  by_contra hgt
  push Not at hgt
  have hMR : Box.Icc M ⊆ Box.Icc (obstacleCube3.face 2) := by
    refine (isMaximalSurface3_def obstacleCube3 P d _ ▸ hM).2.1.trans ?_
    rw [levelUnion3_def]
    exact Set.iUnion₂_subset fun Q hQ ↦
      Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelow3_iff.mp hQ).1) 2)
  have hbMR := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hMR)
  have hb0M := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hP0M)
  have hMlo0 : M.lower 0 ≤ 0 := by have h := hb0M.1 0; rw [box_face2_lower] at h; simpa using h
  have hMhi0 : 3 ≤ M.upper 0 := by have h := hb0M.2 0; rw [box_face2_upper] at h; simpa using h
  have hMlo1 : M.lower 1 ≤ 0 := by have h := hb0M.1 1; rw [box_face2_lower] at h; simpa using h
  have hMhi1 : M.upper 1 ≤ 4 := by have h := hbMR.2 1; rw [box_face2_upper] at h; simpa using h
  let a : Fin 2 → ℝ := vec2 (5 / 2) ((3 + M.upper 1) / 2)
  have haM : a ∈ Box.Icc M := mem_boxIcc_iff.mpr fun k ↦ match k with
    | 0 => by simp only [a, vec2]; constructor <;> linarith
    | 1 => by simp only [a, vec2]; constructor <;> linarith
  have ha1 : a ∈ Box.Ioo (obstacleBox1.face 2) := mem_boxIoo_iff.mpr fun k ↦ match k with
    | 0 => by simp only [a, vec2, box_face2_lower, box_face2_upper]; norm_num
    | 1 => by
      simp only [a, vec2, box_face2_lower, box_face2_upper, Fin.castSucc_one,
        obstacleBox1_lower_1, obstacleBox1_upper_1]
      constructor <;> linarith
  exact Set.disjoint_left.mp (disjoint_P1_levelUnion3 hpart hP1 hd0 hd3) ha1
    ((isMaximalSurface3_def obstacleCube3 P d _ ▸ hM).2.1 haM)

/-- Stepping from `M₁ ⊆ [0, 4] × [0, 3]` along maximal surfaces on level `d ∈ (0, 3)` preserves
`M₂.upper 1 ≤ 3`. -/
private lemma upper_one_le_three_of_step {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition obstacleCube3 P) (hP1 : obstacleBox1 ∈ P)
    {d : ℝ} (hd0 : 0 < d) (hd3 : d < 3) {M₁ M₂ : Box (Fin 2)}
    (hP0M₁ : Box.Icc (obstacleBox0.face 2) ⊆ Box.Icc M₁)
    (hM₁3 : M₁.upper 1 ≤ 3) (hM₁M₂ : Box.Icc M₁ ⊆ Box.Icc M₂)
    (hM₂R : Box.Icc M₂ ⊆ Box.Icc (obstacleCube3.face 2))
    (hcov : ∀ a ∈ Box.Icc M₂ \ Box.Icc M₁,
      ∃ N : Box (Fin 2), IsMaximalSurface3 obstacleCube3 P d (Box.Icc N) ∧
        a ∈ Box.Icc N ∧ (Box.Ioo N ∩ Box.Ioo M₁).Nonempty) :
    M₂.upper 1 ≤ 3 := by
  by_contra hgt
  push Not at hgt
  have hb0M₂ := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr (hP0M₁.trans hM₁M₂))
  have hbM₂R := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hM₂R)
  have hM₂lo0 : M₂.lower 0 ≤ 0 := by have h := hb0M₂.1 0; rw [box_face2_lower] at h; simpa using h
  have hM₂hi0 : 3 ≤ M₂.upper 0 := by have h := hb0M₂.2 0; rw [box_face2_upper] at h; simpa using h
  have hM₂lo1 : M₂.lower 1 ≤ 0 := by have h := hb0M₂.1 1; rw [box_face2_lower] at h; simpa using h
  have hM₂hi1 : M₂.upper 1 ≤ 4 := by have h := hbM₂R.2 1; rw [box_face2_upper] at h; simpa using h
  let a : Fin 2 → ℝ := vec2 (5 / 2) ((3 + M₂.upper 1) / 2)
  have haM₂ : a ∈ Box.Icc M₂ := mem_boxIcc_iff.mpr fun k ↦ match k with
    | 0 => by simp only [a, vec2]; constructor <;> linarith
    | 1 => by simp only [a, vec2]; constructor <;> linarith
  have hanM₁ : a ∉ Box.Icc M₁ := fun hmem ↦ by
    have h1 := (mem_boxIcc_iff.mp hmem 1).2
    simp only [a, vec2] at h1
    linarith
  obtain ⟨N, hN, haN, _⟩ := hcov a ⟨haM₂, hanM₁⟩
  have ha1 : a ∈ Box.Ioo (obstacleBox1.face 2) := mem_boxIoo_iff.mpr fun k ↦ match k with
    | 0 => by simp only [a, vec2, box_face2_lower, box_face2_upper]; norm_num
    | 1 => by
      simp only [a, vec2, box_face2_lower, box_face2_upper, Fin.castSucc_one,
        obstacleBox1_lower_1, obstacleBox1_upper_1]
      constructor <;> linarith
  exact Set.disjoint_left.mp (disjoint_P1_levelUnion3 hpart hP1 hd0 hd3) ha1
    ((isMaximalSurface3_def obstacleCube3 P d _ ▸ hN).2.1 haN)

/-- Because of `P₂ = [0, 1] × [1, 4] × [2, 4]`, no virtual maximal surface `M` with
`π₁₂(P₀) ⊆ M`, `M.upper 1 ≤ 3`, and lower level `d₁ ≤ 2` can extend past level `2`. -/
private lemma vms_upper_le_two {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition obstacleCube3 P) (hP2 : obstacleBox2 ∈ P)
    {d₁ d₂ : ℝ} {M : Box (Fin 2)} (hd₁ : d₁ ≤ 2)
    (hvm : IsVirtualMaximalSurface3 obstacleCube3 P d₁ d₂ M)
    (hP0M : Box.Icc (obstacleBox0.face 2) ⊆ Box.Icc M) (hM3 : M.upper 1 ≤ 3) :
    d₂ ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨_, _, hd₂le, _, hwall⟩ := isVirtualMaximalSurface3_def obstacleCube3 P d₁ d₂ M ▸ hvm
  simp only [obstacleCube3_upper] at hd₂le
  have hb0M := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hP0M)
  have hMlo0 : M.lower 0 ≤ 0 := by have h := hb0M.1 0; rw [box_face2_lower] at h; simpa using h
  have hMhi0 : 3 ≤ M.upper 0 := by have h := hb0M.2 0; rw [box_face2_upper] at h; simpa using h
  have hMlo1 : M.lower 1 ≤ 0 := by have h := hb0M.1 1; rw [box_face2_lower] at h; simpa using h
  have hMhi1 : 2 ≤ M.upper 1 := by have h := hb0M.2 1; rw [box_face2_upper] at h; simpa using h
  let y : Fin 2 → ℝ := vec2 (1 / 2) (M.upper 1)
  let z : ℝ := (2 + d₂) / 2
  have hyM : y ∈ Box.Icc M := mem_boxIcc_iff.mpr fun k ↦ match k with
    | 0 => by simp only [y, vec2]; constructor <;> linarith
    | 1 => by simp only [y, vec2]; constructor <;> linarith
  have hyFr : y ∈ frontier (Box.Icc M) :=
    mem_frontier_boxIcc_iff.mpr ⟨hyM, 1, Or.inr rfl⟩
  have hzIcc : z ∈ Set.Icc d₁ d₂ := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hmemWall := hwall y hyFr z hzIcc
  have hmemP2 : (Fin.snoc y z : Fin 3 → ℝ) ∈ Box.Ioo obstacleBox2 := by
    refine snoc_mem_boxIoo_iff.mpr ⟨mem_boxIoo_iff.mpr fun k ↦ match k with
      | 0 => by simp only [y, vec2, box_face2_lower, box_face2_upper]; norm_num
      | 1 => by
        simp only [y, vec2, box_face2_lower, box_face2_upper, Fin.castSucc_one,
          obstacleBox2_lower_1, obstacleBox2_upper_1]
        constructor <;> linarith,
      by simp [z]; linarith, by simp [z]; linarith⟩
  exact not_mem_biUnion_frontier_of_mem_boxIoo hpart hP2 hmemP2 hmemWall

private noncomputable def coordEndpoints (P : Finset (Box (Fin 3))) (k : Fin 2) : Finset ℝ := by
  classical
  exact (P.image fun Q ↦ Q.lower k.castSucc) ∪ (P.image fun Q ↦ Q.upper k.castSucc)

/-- Every coordinate bound of a virtual maximal surface lies among the coordinate endpoints of
boxes in `P`. -/
private lemma vms_endpoints_mem {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    {d₁ d₂ : ℝ} {M : Box (Fin 2)} (hvm : IsVirtualMaximalSurface3 R P d₁ d₂ M) :
    ∀ k : Fin 2, M.lower k ∈ coordEndpoints P k ∧ M.upper k ∈ coordEndpoints P k := by
  classical
  obtain ⟨_, hd₁d₂, _, _, hwall⟩ := isVirtualMaximalSurface3_def R P d₁ d₂ M ▸ hvm
  let Z : Finset ℝ := (P.image fun Q ↦ Q.lower 2) ∪ (P.image fun Q ↦ Q.upper 2)
  have hside : ∀ (k : Fin 2) (e : ℝ),
      (e = M.lower k ∨ e = M.upper k) → e ∈ coordEndpoints P k := by
    intro k e he
    let j : Fin 2 := if k = 0 then 1 else 0
    have hkj : k ≠ j := by fin_cases k <;> decide
    obtain ⟨t, htIoo, htE⟩ :=
      ((Set.Ioo_infinite (M.lower_lt_upper j)).sdiff (coordEndpoints P j).finite_toSet).nonempty
    obtain ⟨z, hzIoo, hzZ⟩ :=
      ((Set.Ioo_infinite hd₁d₂).sdiff Z.finite_toSet).nonempty
    let y : Fin 2 → ℝ := fun m ↦ if m = k then e else t
    have hyM : y ∈ Box.Icc M := mem_boxIcc_iff.mpr fun m ↦ by
      by_cases hmk : m = k
      · subst hmk; simp only [y, ↓reduceIte]
        rcases he with rfl | rfl <;> constructor <;> linarith [M.lower_lt_upper m]
      · have hmj : m = j := by fin_cases k <;> fin_cases m <;> simp_all [j]
        subst hmj; simp only [y, hmk, ↓reduceIte]
        exact ⟨htIoo.1.le, htIoo.2.le⟩
    have hyFr : y ∈ frontier (Box.Icc M) :=
      mem_frontier_boxIcc_iff.mpr ⟨hyM, k, by simpa [y] using he⟩
    have hmemWall := hwall y hyFr z ⟨hzIoo.1.le, hzIoo.2.le⟩
    obtain ⟨Q, hQP, hQfr⟩ := Set.mem_iUnion₂.mp hmemWall
    obtain ⟨_, m, hm⟩ := mem_frontier_boxIcc_iff.mp hQfr
    refine Fin.lastCases ?_ (fun r ↦ ?_) m hm
    · intro h2
      exfalso
      change (Fin.snoc y z : Fin 3 → ℝ) 2 = Q.lower 2 ∨ (Fin.snoc y z : Fin 3 → ℝ) 2 = Q.upper 2
        at h2
      rw [snoc_2] at h2
      refine hzZ (Finset.mem_coe.mpr (Finset.mem_union.mpr ?_))
      rcases h2 with h2 | h2
      · exact Or.inl (Finset.mem_image.mpr ⟨Q, hQP, h2.symm⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨Q, hQP, h2.symm⟩)
    · intro hr
      rw [snoc_castSucc] at hr
      by_cases hrk : r = k
      · subst hrk
        simp only [y, ↓reduceIte] at hr
        simp only [coordEndpoints, Finset.mem_union, Finset.mem_image]
        rcases hr with hr | hr
        · exact Or.inl ⟨Q, hQP, hr.symm⟩
        · exact Or.inr ⟨Q, hQP, hr.symm⟩
      · exfalso
        have hrj : r = j := by fin_cases k <;> fin_cases r <;> simp_all [j]
        subst hrj
        simp only [y, hrk, ↓reduceIte] at hr
        refine htE (Finset.mem_coe.mpr (Finset.mem_union.mpr ?_))
        rcases hr with hr | hr
        · exact Or.inl (Finset.mem_image.mpr ⟨Q, hQP, hr.symm⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨Q, hQP, hr.symm⟩)
  intro k
  exact ⟨hside k _ (Or.inl rfl), hside k _ (Or.inr rfl)⟩

private lemma perim_lt_of_ssubset {M₁ M₂ : Box (Fin 2)} (hss : Box.Icc M₁ ⊂ Box.Icc M₂) :
    (M₁.upper 0 - M₁.lower 0) + (M₁.upper 1 - M₁.lower 1) <
      (M₂.upper 0 - M₂.lower 0) + (M₂.upper 1 - M₂.lower 1) := by
  have hb := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hss.1)
  have hlo0 := hb.1 0; have hhi0 := hb.2 0
  have hlo1 := hb.1 1; have hhi1 := hb.2 1
  by_contra hnot
  push Not at hnot
  have hEq : M₁ = M₂ := box_ext
    (fun k ↦ match k with | 0 => by linarith | 1 => by linarith)
    (fun k ↦ match k with | 0 => by linarith | 1 => by linarith)
  exact hss.2 (hEq ▸ Set.Subset.rfl)

/-- Helper constructing the maximal surface on level `d` containing `Q.face 2` when
`Box.Icc (Q.face 2) ⊆ levelUnion3 P d`. -/
private lemma exists_maxSurface3_containing_box {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hmin : IsMinimalLocallyRegulated R P) {d : ℝ} (hlev : IsLevel3 R P d)
    {B : Box (Fin 2)} (hBU : Box.Icc B ⊆ levelUnion3 P d) :
    ∃ N : Box (Fin 2), IsMaximalSurface3 R P d (Box.Icc N) ∧ Box.Icc B ⊆ Box.Icc N := by
  obtain ⟨y₀, hy₀⟩ := (isConnected_boxIoo B).1
  have hBint : Box.Ioo B ⊆ interior (levelUnion3 P d) :=
    interior_maximal ((Box.Ioo_subset_Icc B).trans hBU) (isOpen_boxIoo B)
  let Mset := closure (connectedComponentIn (interior (levelUnion3 P d)) y₀)
  have hMset : IsMaximalSurface3 R P d Mset :=
    (isMaximalSurface3_iff_connectedComponent R P d Mset).mpr ⟨hlev, y₀, hBint hy₀, rfl⟩
  obtain ⟨N, hNeq⟩ := isBox_of_isMaximalSurface3 hmin hMset
  have hBIoo : Box.Ioo B ⊆ Box.Icc N := by
    rw [← hNeq]
    exact ((isConnected_boxIoo B).2.subset_connectedComponentIn hy₀ hBint).trans subset_closure
  have hBIcc : Box.Icc B ⊆ Box.Icc N := by
    rw [← closure_boxIoo B]
    exact (Box.isCompact_Icc N).isClosed.closure_subset_iff.mpr hBIoo
  exact ⟨N, hNeq ▸ hMset, hBIcc⟩

/-- **Section 5 Theorem (L1095, concrete form)**: the 3-box obstacle `obstacleFamily3` in
`[0, 4]^3` cannot be extended to any minimal locally regulated partition of `[0, 4]^3`. -/
theorem not_exists_isMinimalLocallyRegulated_obstacleFamily3 :
    ¬ ∃ P : Finset (Box (Fin 3)),
      IsMinimalLocallyRegulated obstacleCube3 P ∧ obstacleFamily3 ⊆ P := by
  classical
  rintro ⟨P, hmin, hsub⟩
  have hpart : IsLocallyRegulatedPartition obstacleCube3 P :=
    (isMinimalLocallyRegulated_def obstacleCube3 P ▸ hmin).1
  have hP0 : obstacleBox0 ∈ P := hsub obstacleBox0_mem_obstacleFamily3
  have hP1 : obstacleBox1 ∈ P := hsub obstacleBox1_mem_obstacleFamily3
  have hP2 : obstacleBox2 ∈ P := hsub obstacleBox2_mem_obstacleFamily3
  have hlev1 : IsLevel3 obstacleCube3 P 1 :=
    (isLevel3_def obstacleCube3 P 1).mpr
      ⟨by simp, by simp, obstacleBox0, hP0, obstacleBox0_upper_2⟩
  have hP0U1 : Box.Icc (obstacleBox0.face 2) ⊆ levelUnion3 P 1 := by
    rw [levelUnion3_def]
    exact fun x hx ↦ Set.mem_biUnion (mem_levelBelow3_iff.mpr ⟨hP0, obstacleBox0_upper_2⟩) hx
  obtain ⟨M₁, hM₁, hP0M₁⟩ := exists_maxSurface3_containing_box hmin hlev1 hP0U1
  have hM₁3 : M₁.upper 1 ≤ 3 :=
    upper_one_le_three_of_maxSurface3 hpart hP1 (by norm_num) (by norm_num) hM₁ hP0M₁
  obtain ⟨d₀, d₂₀, _, hd₀lt, hd₂₀gt, hd₂₀le, hvm₀⟩ :=
    exists_isVirtualMaximalSurface3_of_isMaximalSurface3 hmin hM₁
  have hvm₁ : IsVirtualMaximalSurface3 obstacleCube3 P 1 d₂₀ M₁ := by
    obtain ⟨_, _, _, hM₁R, hwall₀⟩ :=
      isVirtualMaximalSurface3_def obstacleCube3 P d₀ d₂₀ M₁ ▸ hvm₀
    exact (isVirtualMaximalSurface3_def obstacleCube3 P 1 d₂₀ M₁).mpr
      ⟨by simp, hd₂₀gt, hd₂₀le, hM₁R, fun y hy z hz ↦ hwall₀ y hy z ⟨hd₀lt.le.trans hz.1, hz.2⟩⟩
  have hd₂₀_le2 : d₂₀ ≤ 2 := vms_upper_le_two hpart hP2 (by norm_num) hvm₁ hP0M₁ hM₁3
  let X₀ := coordEndpoints P 0
  let X₁ := coordEndpoints P 1
  let mkOpt : (ℝ × ℝ) × (ℝ × ℝ) → Option (Box (Fin 2)) := fun p ↦
    if h : p.1.1 < p.1.2 ∧ p.2.1 < p.2.2 then some (mkBox2 p.1.1 p.1.2 p.2.1 p.2.2 h.1 h.2)
    else none
  let allBoxes : Finset (Box (Fin 2)) :=
    ((X₀ ×ˢ X₀) ×ˢ (X₁ ×ˢ X₁)).biUnion fun p ↦ (mkOpt p).toFinset
  have hmem_all : ∀ B : Box (Fin 2),
      (∀ k : Fin 2, B.lower k ∈ coordEndpoints P k ∧ B.upper k ∈ coordEndpoints P k) →
      B ∈ allBoxes := by
    intro B hB
    refine Finset.mem_biUnion.mpr ⟨((B.lower 0, B.upper 0), (B.lower 1, B.upper 1)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr (hB 0), Finset.mem_product.mpr (hB 1)⟩, ?_⟩
    have hlt : B.lower 0 < B.upper 0 ∧ B.lower 1 < B.upper 1 :=
      ⟨B.lower_lt_upper 0, B.lower_lt_upper 1⟩
    have hEq : mkBox2 (B.lower 0) (B.upper 0) (B.lower 1) (B.upper 1) hlt.1 hlt.2 = B :=
      box_ext (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
    simp [mkOpt, hlt, hEq]
  let validBoxes : Finset (Box (Fin 2)) := allBoxes.filter fun M ↦
    Box.Icc (obstacleBox0.face 2) ⊆ Box.Icc M ∧ M.upper 1 ≤ 3 ∧
      ∃ d₁ d₂ : ℝ, 1 ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ 2 ∧ IsVirtualMaximalSurface3 obstacleCube3 P d₁ d₂ M
  have hM₁_valid : M₁ ∈ validBoxes := Finset.mem_filter.mpr
    ⟨hmem_all M₁ (vms_endpoints_mem hvm₁), hP0M₁, hM₁3, 1, d₂₀, le_rfl, hd₂₀gt, hd₂₀_le2, hvm₁⟩
  let perim : Box (Fin 2) → ℝ := fun B ↦ (B.upper 0 - B.lower 0) + (B.upper 1 - B.lower 1)
  obtain ⟨M, hMvalid, hMmax⟩ := Finset.exists_max_image validBoxes perim ⟨M₁, hM₁_valid⟩
  obtain ⟨_, hP0M, hM3, d₁, d₂, hd₁_ge1, hd₁d₂, hd₂_le2, hvmM⟩ := Finset.mem_filter.mp hMvalid
  obtain ⟨d₂', hd₂le', _, hvm', hmax'⟩ := exists_maximal_upper_vms3 hvmM
  have hd₁_le2 : d₁ ≤ 2 := hd₁d₂.le.trans hd₂_le2
  have hd₂'_le2 : d₂' ≤ 2 := vms_upper_le_two hpart hP2 hd₁_le2 hvm' hP0M hM3
  have hd₁_lt_d₂' : d₁ < d₂' := hd₁d₂.trans_le hd₂le'
  obtain ⟨d₃, M', hd₃gt, hd₃le, hvmM', hss, hiic, hiid⟩ :=
    exists_next_virtualMaximalSurface3 hmin (by simp; linarith) hd₁_lt_d₂'
      (by simp; linarith) hvm' hmax'
  have hM'R : Box.Icc M' ⊆ Box.Icc (obstacleCube3.face 2) :=
    (isVirtualMaximalSurface3_def obstacleCube3 P d₂' d₃ M' ▸ hvmM').2.2.2.1
  have hM'3 : M'.upper 1 ≤ 3 :=
    upper_one_le_three_of_step hpart hP1 (by linarith) (by linarith) hP0M hM3 hss.1 hM'R hiic
  by_cases hd₂'2 : d₂' = 2
  · subst hd₂'2
    have hlev2 : IsLevel3 obstacleCube3 P 2 :=
      (isLevel3_iff_exists_lower hpart ⟨by simp, by simp; norm_num⟩).mpr ⟨obstacleBox2, hP2, rfl⟩
    have hP2U2 : Box.Icc (obstacleBox2.face 2) ⊆ levelUnion3 P 2 := by
      rw [← levelUnion3_eq_levelAbove3 hpart ⟨by simp, by simp; norm_num⟩]
      exact fun x hx ↦ Set.mem_biUnion (mem_levelAbove3_iff.mpr ⟨hP2, obstacleBox2_lower_2⟩) hx
    obtain ⟨N, hN, hP2N⟩ := exists_maxSurface3_containing_box hmin hlev2 hP2U2
    let y₂ : Fin 2 → ℝ := vec2 (1 / 2) (3 / 2)
    have hy₂P2 : y₂ ∈ Box.Ioo (obstacleBox2.face 2) := mem_boxIoo_iff.mpr fun k ↦ by
      fin_cases k <;> simp only [y₂, vec2, box_face2_lower, box_face2_upper] <;>
        norm_num [obstacleBox2_lower_0, obstacleBox2_upper_0, obstacleBox2_lower_1,
          obstacleBox2_upper_1]
    have hy₂P0 : y₂ ∈ Box.Ioo (obstacleBox0.face 2) := mem_boxIoo_iff.mpr fun k ↦ by
      fin_cases k <;> simp only [y₂, vec2, box_face2_lower, box_face2_upper] <;>
        norm_num [obstacleBox0_lower_0, obstacleBox0_upper_0, obstacleBox0_lower_1,
          obstacleBox0_upper_1]
    have hy₂N : y₂ ∈ Box.Ioo N := by
      rw [← interior_boxIcc]
      exact interior_mono hP2N (interior_boxIcc _ ▸ hy₂P2)
    have hy₂M : y₂ ∈ Box.Ioo M := by
      rw [← interior_boxIcc]
      exact interior_mono hP0M (interior_boxIcc _ ▸ hy₂P0)
    have hNM' : Box.Icc N ⊆ Box.Icc M' := hiid N hN ⟨y₂, hy₂N, hy₂M⟩
    have h4le : (4 : ℝ) ≤ M'.upper 1 := by
      have hb := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr (hP2N.trans hNM'))
      have h := hb.2 1; rw [box_face2_upper] at h; simpa using h
    linarith
  · have hd₃_le2 : d₃ ≤ 2 :=
      vms_upper_le_two hpart hP2 hd₂'_le2 hvmM' (hP0M.trans hss.1) hM'3
    have hM'_valid : M' ∈ validBoxes := Finset.mem_filter.mpr
      ⟨hmem_all M' (vms_endpoints_mem hvmM'), hP0M.trans hss.1, hM'3,
        d₂', d₃, hd₁_ge1.trans hd₁_lt_d₂'.le, hd₃gt, hd₃_le2, hvmM'⟩
    have hle := hMmax M' hM'_valid
    have hlt := perim_lt_of_ssubset hss
    linarith

/-- **Section 5 Theorem (L1095)**: there exist a 3-dimensional rectangle `R` and a finite
collection `P₀` of pairwise disjoint 3-dimensional subrectangles of `R` that cannot be extended
to any minimal locally regulated partition of `R`. -/
theorem exists_obstacle_minimal_locally_regulated_dim3 :
    ∃ (R : Box (Fin 3)) (P₀ : Finset (Box (Fin 3))),
      (∀ Q ∈ P₀, Q ≤ R) ∧
      (P₀ : Set (Box (Fin 3))).PairwiseDisjoint (fun Q ↦ Box.Icc Q) ∧
      ¬ ∃ P : Finset (Box (Fin 3)), IsMinimalLocallyRegulated R P ∧ P₀ ⊆ P :=
  ⟨obstacleCube3, obstacleFamily3, obstacleFamily3_le, obstacleFamily3_pairwiseDisjoint_Icc,
    not_exists_isMinimalLocallyRegulated_obstacleFamily3⟩

end Proof3D

/-! ### 3. Affine Scaling Invariance and Slicing from Dimension $n \ge 3$ to $3$ -/

section ScalingAndSlicing

/-- Coordinatewise affine order isomorphism sending `a₁ ↦ a₂` and `b₁ ↦ b₂`. -/
private noncomputable def affineOrderIso (a₁ b₁ a₂ b₂ : ℝ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    ℝ ≃o ℝ where
  toFun t := a₂ + (t - a₁) * ((b₂ - a₂) / (b₁ - a₁))
  invFun s := a₁ + (s - a₂) * ((b₁ - a₁) / (b₂ - a₂))
  left_inv t := by
    have hd1 : b₁ - a₁ ≠ 0 := (sub_pos.mpr h₁).ne'
    have hd2 : b₂ - a₂ ≠ 0 := (sub_pos.mpr h₂).ne'
    dsimp only; field_simp [hd1, hd2]; ring
  right_inv s := by
    have hd1 : b₁ - a₁ ≠ 0 := (sub_pos.mpr h₁).ne'
    have hd2 : b₂ - a₂ ≠ 0 := (sub_pos.mpr h₂).ne'
    dsimp only; field_simp [hd1, hd2]; ring
  map_rel_iff' := by
    intro t₁ t₂
    have hpos : 0 < (b₂ - a₂) / (b₁ - a₁) := div_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)
    change a₂ + (t₁ - a₁) * ((b₂ - a₂) / (b₁ - a₁)) ≤
      a₂ + (t₂ - a₁) * ((b₂ - a₂) / (b₁ - a₁)) ↔ t₁ ≤ t₂
    constructor <;> intro h <;> nlinarith

private lemma affineOrderIso_left {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    affineOrderIso a₁ b₁ a₂ b₂ h₁ h₂ a₁ = a₂ := by
  change a₂ + (a₁ - a₁) * ((b₂ - a₂) / (b₁ - a₁)) = a₂
  ring

private lemma affineOrderIso_right {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    affineOrderIso a₁ b₁ a₂ b₂ h₁ h₂ b₁ = b₂ := by
  have hd : b₁ - a₁ ≠ 0 := (sub_pos.mpr h₁).ne'
  change a₂ + (b₁ - a₁) * ((b₂ - a₂) / (b₁ - a₁)) = b₂
  field_simp [hd]; ring

/-- Applying a coordinatewise family of order isomorphisms `f : Fin m → (ℝ ≃o ℝ)` to boxes. -/
private def mapBoxEquiv {m : ℕ} (f : Fin m → (ℝ ≃o ℝ)) : Box (Fin m) ≃ Box (Fin m) where
  toFun Q := ⟨fun i ↦ f i (Q.lower i), fun i ↦ f i (Q.upper i),
    fun i ↦ (f i).strictMono (Q.lower_lt_upper i)⟩
  invFun Q := ⟨fun i ↦ (f i).symm (Q.lower i), fun i ↦ (f i).symm (Q.upper i),
    fun i ↦ (f i).symm.strictMono (Q.lower_lt_upper i)⟩
  left_inv _ := box_ext (fun i ↦ (f i).symm_apply_apply _) (fun i ↦ (f i).symm_apply_apply _)
  right_inv _ := box_ext (fun i ↦ (f i).apply_symm_apply _) (fun i ↦ (f i).apply_symm_apply _)

private lemma mem_boxIcc_mapBoxEquiv {m : ℕ} (f : Fin m → (ℝ ≃o ℝ)) (Q : Box (Fin m))
    (x : Fin m → ℝ) :
    (fun i ↦ f i (x i)) ∈ Box.Icc (mapBoxEquiv f Q) ↔ x ∈ Box.Icc Q := by
  simp only [mem_boxIcc_iff, mapBoxEquiv, Equiv.coe_fn_mk]
  exact forall_congr' fun i ↦ by rw [(f i).le_iff_le, (f i).le_iff_le]

private lemma mem_boxIoo_mapBoxEquiv {m : ℕ} (f : Fin m → (ℝ ≃o ℝ)) (Q : Box (Fin m))
    (x : Fin m → ℝ) :
    (fun i ↦ f i (x i)) ∈ Box.Ioo (mapBoxEquiv f Q) ↔ x ∈ Box.Ioo Q := by
  simp only [mem_boxIoo_iff, mapBoxEquiv, Equiv.coe_fn_mk]
  exact forall_congr' fun i ↦ by rw [(f i).lt_iff_lt, (f i).lt_iff_lt]

private lemma boundaryIncidence_mapBoxEquiv {m : ℕ} (f : Fin m → (ℝ ≃o ℝ)) (Q : Box (Fin m))
    (x : Fin m → ℝ) (i : Fin m) :
    boundaryIncidence (mapBoxEquiv f Q) (fun j ↦ f j (x j)) i = boundaryIncidence Q x i := by
  classical
  simp only [boundaryIncidence_def, mapBoxEquiv, Equiv.coe_fn_mk, (f i).injective.eq_iff]

/-- Coordinatewise order isomorphisms preserve minimal locally regulated partitions. -/
private lemma isMinimalLocallyRegulated_mapBox {m : ℕ} (f : Fin m → (ℝ ≃o ℝ))
    {R : Box (Fin m)} {P : Finset (Box (Fin m))} (hmin : IsMinimalLocallyRegulated R P) :
    IsMinimalLocallyRegulated (mapBoxEquiv f R) (P.map (mapBoxEquiv f).toEmbedding) := by
  classical
  have hpart := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  have hminpt := (isMinimalLocallyRegulated_def R P ▸ hmin).2
  set P' := P.map (mapBoxEquiv f).toEmbedding
  have hcov' : IsLocallyRegulatedCover (mapBoxEquiv f R) P' := by
    rw [isLocallyRegulatedCover_def]
    ext y
    let x : Fin m → ℝ := fun i ↦ (f i).symm (y i)
    have hxy : (fun i ↦ f i (x i)) = y := funext fun i ↦ (f i).apply_symm_apply (y i)
    have hx := Set.ext_iff.mp hpart.isCover.biUnion_Icc x
    rw [← hxy, mem_boxIcc_mapBoxEquiv, ← hx]
    simp only [Set.mem_iUnion, P', Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨Q, hQ, rfl⟩, hyQ⟩ ↦ ⟨Q, hQ, (mem_boxIcc_mapBoxEquiv f Q x).mp hyQ⟩,
      fun ⟨Q, hQ, hxQ⟩ ↦ ⟨mapBoxEquiv f Q, ⟨Q, hQ, rfl⟩, (mem_boxIcc_mapBoxEquiv f Q x).mpr hxQ⟩⟩
  have hdisj' : (P' : Set (Box (Fin m))).PairwiseDisjoint (fun Q ↦ Box.Ioo Q) := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_map] at hB₁ hB₂
    rcases hB₁ with ⟨Q₁, hQ₁, rfl⟩; rcases hB₂ with ⟨Q₂, hQ₂, rfl⟩
    have hQne : Q₁ ≠ Q₂ := fun h ↦ hne (congr_arg _ h)
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    let x : Fin m → ℝ := fun i ↦ (f i).symm (y i)
    have hxy : (fun i ↦ f i (x i)) = y := funext fun i ↦ (f i).apply_symm_apply (y i)
    rw [← hxy] at hy₁ hy₂
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ₁ hQ₂ hQne)
      ((mem_boxIoo_mapBoxEquiv f Q₁ x).mp hy₁) ((mem_boxIoo_mapBoxEquiv f Q₂ x).mp hy₂)
  refine (isMinimalLocallyRegulated_def _ _).mpr
    ⟨(isLocallyRegulatedPartition_def _ _).mpr ⟨hcov', hdisj'⟩, fun y hyR' ↦ ?_⟩
  let x : Fin m → ℝ := fun i ↦ (f i).symm (y i)
  have hxy : (fun i ↦ f i (x i)) = y := funext fun i ↦ (f i).apply_symm_apply (y i)
  have hxR : x ∈ Box.Ioo R := (mem_boxIoo_mapBoxEquiv f R x).mp (hxy.symm ▸ hyR')
  have hnu : partitionNum (P' : Set (Box (Fin m))) y = partitionNum (P : Set (Box (Fin m))) x := by
    rw [partitionNum_finset, partitionNum_finset]
    have hfilt : P'.filter (fun B ↦ y ∈ Box.Icc B) =
        (P.filter fun Q ↦ x ∈ Box.Icc Q).map (mapBoxEquiv f).toEmbedding := by
      ext B
      simp only [P', Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hyB⟩
        exact ⟨Q, ⟨hQ, (mem_boxIcc_mapBoxEquiv f Q x).mp (hxy.symm ▸ hyB)⟩, rfl⟩
      · rintro ⟨Q, ⟨hQ, hxQ⟩, rfl⟩
        exact ⟨⟨Q, hQ, rfl⟩, hxy ▸ (mem_boxIcc_mapBoxEquiv f Q x).mpr hxQ⟩
    rw [hfilt, Finset.card_map]
  have hbv : boundaryVecs (P' : Set (Box (Fin m))) y = boundaryVecs (P : Set (Box (Fin m))) x := by
    ext i
    simp only [mem_boundaryVecs_iff, isBoundaryVec_def, Finset.mem_coe, P', Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, hyQ, hne⟩
      refine ⟨Q, hQ, (mem_boxIcc_mapBoxEquiv f Q x).mp (hxy.symm ▸ hyQ), ?_⟩
      rwa [← hxy, boundaryIncidence_mapBoxEquiv] at hne
    · rintro ⟨Q, hQ, hxQ, hne⟩
      refine ⟨mapBoxEquiv f Q, ⟨Q, hQ, rfl⟩, hxy ▸ (mem_boxIcc_mapBoxEquiv f Q x).mpr hxQ, ?_⟩
      rwa [← hxy, boundaryIncidence_mapBoxEquiv]
  rw [hnu, boundaryRank_def, hbv, ← boundaryRank_def]
  exact hminpt x hxR

/-- Coordinate projection `Box (Fin n) → Box (Fin 3)` onto the first three coordinates. -/
private def proj3 {n : ℕ} (hn : 3 ≤ n) (Q : Box (Fin n)) : Box (Fin 3) where
  lower := fun k ↦ Q.lower (Fin.castLE hn k)
  upper := fun k ↦ Q.upper (Fin.castLE hn k)
  lower_lt_upper := fun k ↦ Q.lower_lt_upper (Fin.castLE hn k)

/-- Lifting a 3D box `B` into an `n`-dimensional box `R` by taking full intervals on coordinates
`i ≥ 3`. -/
private def lift3 {n : ℕ} (R : Box (Fin n)) (B : Box (Fin 3)) : Box (Fin n) where
  lower := fun i ↦ if h : i.val < 3 then B.lower ⟨i.val, h⟩ else R.lower i
  upper := fun i ↦ if h : i.val < 3 then B.upper ⟨i.val, h⟩ else R.upper i
  lower_lt_upper := fun i ↦ by
    split_ifs with h
    · exact B.lower_lt_upper ⟨i.val, h⟩
    · exact R.lower_lt_upper i

private lemma proj3_lift3 {n : ℕ} (hn : 3 ≤ n) (R : Box (Fin n)) (B : Box (Fin 3)) :
    proj3 hn (lift3 R B) = B :=
  box_ext (fun k ↦ by simp [proj3, lift3]) (fun k ↦ by simp [proj3, lift3])

private lemma lift3_injective {n : ℕ} (hn : 3 ≤ n) (R : Box (Fin n)) :
    Function.Injective (lift3 R) := fun B₁ B₂ h ↦ by
  rw [← proj3_lift3 hn R B₁, ← proj3_lift3 hn R B₂, h]

private lemma lift3_le {n : ℕ} (hn : 3 ≤ n) {R : Box (Fin n)} {B : Box (Fin 3)}
    (hB : B ≤ proj3 hn R) :
    lift3 R B ≤ R := by
  have hb := Box.le_iff_bounds.mp hB
  refine Box.le_iff_bounds.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [lift3]; split_ifs with h
    · simpa [proj3] using hb.1 ⟨i.val, h⟩
    · exact le_rfl
  · dsimp only [lift3]; split_ifs with h
    · simpa [proj3] using hb.2 ⟨i.val, h⟩
    · exact le_rfl

/-- Slicing a minimal locally regulated partition of `R : Box (Fin n)` (`n ≥ 3`) along a generic
3-dimensional coordinate slice yields a minimal locally regulated partition of `proj3 hn R`
containing the projections of all full-height boxes. -/
private lemma exists_slice3_isMinimalLocallyRegulated {n : ℕ} (hn : 3 ≤ n)
    {R : Box (Fin n)} {P : Finset (Box (Fin n))} (hmin : IsMinimalLocallyRegulated R P)
    {A₃ : Finset (Box (Fin 3))}
    (hAsub : A₃.map ⟨lift3 R, lift3_injective hn R⟩ ⊆ P) :
    ∃ P₃ : Finset (Box (Fin 3)),
      IsMinimalLocallyRegulated (proj3 hn R) P₃ ∧ A₃ ⊆ P₃ := by
  classical
  have hpart := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  have hminpt := (isMinimalLocallyRegulated_def R P ▸ hmin).2
  have hex_c : ∀ i : Fin n, ∃ t : ℝ,
      R.lower i < t ∧ t < R.upper i ∧ ∀ Q ∈ P, t ≠ Q.lower i ∧ t ≠ Q.upper i := by
    intro i
    let E : Finset ℝ := (P.image fun Q ↦ Q.lower i) ∪ (P.image fun Q ↦ Q.upper i)
    obtain ⟨t, htIoo, htE⟩ :=
      ((Set.Ioo_infinite (R.lower_lt_upper i)).sdiff E.finite_toSet).nonempty
    refine ⟨t, htIoo.1, htIoo.2, fun Q hQP ↦ ⟨fun h ↦ htE ?_, fun h ↦ htE ?_⟩⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Q, hQP, h.symm⟩))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q, hQP, h.symm⟩))
  choose c hc_lo hc_hi hc_avoid using hex_c
  let embed : (Fin 3 → ℝ) → (Fin n → ℝ) :=
    fun y i ↦ if h : i.val < 3 then y ⟨i.val, h⟩ else c i
  let S : Finset (Box (Fin n)) := P.filter fun Q ↦
    ∀ i : Fin n, 3 ≤ i.val → Q.lower i < c i ∧ c i < Q.upper i
  let P₃ : Finset (Box (Fin 3)) := S.image (proj3 hn)
  have hmemIcc : ∀ Q ∈ P, ∀ y : Fin 3 → ℝ,
      embed y ∈ Box.Icc Q ↔ Q ∈ S ∧ y ∈ Box.Icc (proj3 hn Q) := by
    intro Q hQP y
    simp only [mem_boxIcc_iff, S, Finset.mem_filter, proj3, hQP, true_and]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun k ↦ by simpa [embed, k.isLt] using h (Fin.castLE hn k)⟩
      have hci := h i
      have hlt : ¬ (i.val < 3) := by omega
      simp only [embed, hlt, ↓reduceDIte] at hci
      have hav := hc_avoid i Q hQP
      exact ⟨lt_of_le_of_ne hci.1 hav.1.symm, lt_of_le_of_ne hci.2 hav.2⟩
    · rintro ⟨hS, hy⟩ i
      by_cases h : i.val < 3
      · simpa [embed, h] using hy ⟨i.val, h⟩
      · simp only [embed, h, ↓reduceDIte]
        have hci := hS i (by omega)
        exact ⟨hci.1.le, hci.2.le⟩
  have hmemIoo : ∀ Q ∈ S, ∀ y : Fin 3 → ℝ,
      embed y ∈ Box.Ioo Q ↔ y ∈ Box.Ioo (proj3 hn Q) := by
    intro Q hQS y
    obtain ⟨_, hSc⟩ := Finset.mem_filter.mp hQS
    simp only [mem_boxIoo_iff, proj3]
    refine ⟨fun h k ↦ by simpa [embed, k.isLt] using h (Fin.castLE hn k), fun hy i ↦ ?_⟩
    by_cases h : i.val < 3
    · simpa [embed, h] using hy ⟨i.val, h⟩
    · simp only [embed, h, ↓reduceDIte]; exact hSc i (by omega)
  have hdisjS : ∀ Q₁ ∈ S, ∀ Q₂ ∈ S, Q₁ ≠ Q₂ →
      Disjoint (Box.Ioo (proj3 hn Q₁)) (Box.Ioo (proj3 hn Q₂)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact Set.disjoint_left.mp
      (hpart.pairwiseDisjoint (Finset.mem_filter.mp hQ₁).1 (Finset.mem_filter.mp hQ₂).1 hne)
      ((hmemIoo Q₁ hQ₁ y).mpr hy₁) ((hmemIoo Q₂ hQ₂ y).mpr hy₂)
  have hinjS : Set.InjOn (proj3 hn) (S : Set (Box (Fin n))) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hEq
    by_contra hne
    obtain ⟨y, hy⟩ := (isConnected_boxIoo (proj3 hn Q₁)).1
    exact Set.disjoint_left.mp (hdisjS Q₁ hQ₁ Q₂ hQ₂ hne) hy (hEq ▸ hy)
  have hcov₃ : IsLocallyRegulatedCover (proj3 hn R) P₃ := by
    rw [isLocallyRegulatedCover_def]
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun B hB ↦ ?_
      obtain ⟨Q, hQS, rfl⟩ := Finset.mem_image.mp hB
      have hb := Box.le_iff_bounds.mp (hpart.isCover.le_of_mem (Finset.mem_filter.mp hQS).1)
      exact Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr
        ⟨fun k ↦ hb.1 (Fin.castLE hn k), fun k ↦ hb.2 (Fin.castLE hn k)⟩)
    · intro y hyR₃
      have hyR : embed y ∈ Box.Icc R := mem_boxIcc_iff.mpr fun i ↦ by
        by_cases h : i.val < 3
        · simpa [embed, h, proj3] using mem_boxIcc_iff.mp hyR₃ ⟨i.val, h⟩
        · simp only [embed, h, ↓reduceDIte]; exact ⟨(hc_lo i).le, (hc_hi i).le⟩
      rw [← hpart.isCover.biUnion_Icc] at hyR
      obtain ⟨Q, hQP, hQy⟩ := Set.mem_iUnion₂.mp hyR
      obtain ⟨hQS, hyQ⟩ := (hmemIcc Q hQP y).mp hQy
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ hQS) hyQ
  have hdisj₃ : (P₃ : Set (Box (Fin 3))).PairwiseDisjoint (fun B ↦ Box.Ioo B) := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
    rcases hB₁ with ⟨Q₁, hQ₁, rfl⟩; rcases hB₂ with ⟨Q₂, hQ₂, rfl⟩
    exact hdisjS Q₁ hQ₁ Q₂ hQ₂ (fun h ↦ hne (congr_arg _ h))
  have hpart₃ : IsLocallyRegulatedPartition (proj3 hn R) P₃ :=
    (isLocallyRegulatedPartition_def _ _).mpr ⟨hcov₃, hdisj₃⟩
  have hmin₃ : IsMinimalLocallyRegulated (proj3 hn R) P₃ := by
    refine (isMinimalLocallyRegulated_def _ _).mpr ⟨hpart₃, fun y hyR₃ ↦ ?_⟩
    have hyR : embed y ∈ Box.Ioo R := mem_boxIoo_iff.mpr fun i ↦ by
      by_cases h : i.val < 3
      · simpa [embed, h, proj3] using mem_boxIoo_iff.mp hyR₃ ⟨i.val, h⟩
      · simp only [embed, h, ↓reduceDIte]; exact ⟨hc_lo i, hc_hi i⟩
    have hnu : partitionNum (P₃ : Set (Box (Fin 3))) y =
        partitionNum (P : Set (Box (Fin n))) (embed y) := by
      rw [partitionNum_finset, partitionNum_finset]
      have hfilt : P₃.filter (fun B ↦ y ∈ Box.Icc B) =
          (P.filter fun Q ↦ embed y ∈ Box.Icc Q).image (proj3 hn) := by
        ext B
        simp only [P₃, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨Q, hQS, rfl⟩, hyQ⟩
          have hQP := (Finset.mem_filter.mp hQS).1
          exact ⟨Q, ⟨hQP, (hmemIcc Q hQP y).mpr ⟨hQS, hyQ⟩⟩, rfl⟩
        · rintro ⟨Q, ⟨hQP, hyQ⟩, rfl⟩
          obtain ⟨hQS, hyQ'⟩ := (hmemIcc Q hQP y).mp hyQ
          exact ⟨⟨Q, hQS, rfl⟩, hyQ'⟩
      rw [hfilt, Finset.card_image_of_injOn]
      intro Q₁ hQ₁ Q₂ hQ₂ hEq
      have h1 := (Finset.mem_filter.mp hQ₁)
      have h2 := (Finset.mem_filter.mp hQ₂)
      exact hinjS ((hmemIcc Q₁ h1.1 y).mp h1.2).1 ((hmemIcc Q₂ h2.1 y).mp h2.2).1 hEq
    have hbr : boundaryRank (P₃ : Set (Box (Fin 3))) y =
        boundaryRank (P : Set (Box (Fin n))) (embed y) := by
      rw [boundaryRank_def, boundaryRank_def]
      have hbv_eq : boundaryVecs (P : Set (Box (Fin n))) (embed y) =
          (boundaryVecs (P₃ : Set (Box (Fin 3))) y).image (Fin.castLE hn) := by
        ext i
        simp only [mem_boundaryVecs_iff, Finset.mem_image, isBoundaryVec_def, Finset.mem_coe]
        constructor
        · rintro ⟨Q, hQP, hyQ, hbi⟩
          by_cases h : i.val < 3
          · refine ⟨⟨i.val, h⟩, ⟨proj3 hn Q, Finset.mem_image_of_mem _ ((hmemIcc Q hQP y).mp hyQ).1,
              ((hmemIcc Q hQP y).mp hyQ).2, ?_⟩, rfl⟩
            have hEq : boundaryIncidence (proj3 hn Q) y ⟨i.val, h⟩ =
                boundaryIncidence Q (embed y) i := by
              simp only [boundaryIncidence_def, proj3, embed, h, ↓reduceDIte]
              rfl
            rwa [hEq]
          · exfalso
            have hav := hc_avoid i Q hQP
            have hbi0 : boundaryIncidence Q (embed y) i = 0 := by
              rw [boundaryIncidence_eq_zero_iff]
              simpa [embed, h] using hav
            exact hbi hbi0
        · rintro ⟨k, ⟨B, hBP₃, hyB, hbi⟩, rfl⟩
          obtain ⟨Q, hQS, rfl⟩ := Finset.mem_image.mp hBP₃
          have hQP := (Finset.mem_filter.mp hQS).1
          refine ⟨Q, hQP, (hmemIcc Q hQP y).mpr ⟨hQS, hyB⟩, ?_⟩
          have hEq : boundaryIncidence Q (embed y) (Fin.castLE hn k) =
              boundaryIncidence (proj3 hn Q) y k := by
            simp only [boundaryIncidence_def, proj3, embed, Fin.val_castLE, k.isLt, ↓reduceDIte]
          rwa [hEq]
      rw [hbv_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hn)]
    rw [hnu, hbr]
    exact hminpt (embed y) hyR
  refine ⟨P₃, hmin₃, fun B hBA₃ ↦ ?_⟩
  have hliftP : lift3 R B ∈ P := hAsub (Finset.mem_map_of_mem _ hBA₃)
  have hliftS : lift3 R B ∈ S := Finset.mem_filter.mpr ⟨hliftP, fun i hi ↦ by
    have hlt : ¬ (i.val < 3) := by omega
    simp only [lift3, hlt, ↓reduceDIte]
    exact ⟨hc_lo i, hc_hi i⟩⟩
  rw [← proj3_lift3 hn R B]
  exact Finset.mem_image_of_mem _ hliftS

/-- **Section 5 Corollary (L1137) and Theorem 1.3 ($n \ge 3$ negative half)**: for every `n ≥ 3`
and every `n`-dimensional rectangle `R : Box (Fin n)`, there exists a finite collection `P₀` of
pairwise disjoint subrectangles of `R` that cannot be extended to any minimal locally regulated
partition of `R`. -/
theorem exists_obstacle_minimal_locally_regulated {n : ℕ} (hn : 3 ≤ n) (R : Box (Fin n)) :
    ∃ P₀ : Finset (Box (Fin n)),
      (∀ Q ∈ P₀, Q ≤ R) ∧
      (P₀ : Set (Box (Fin n))).PairwiseDisjoint (fun Q ↦ Box.Icc Q) ∧
      ¬ ∃ P : Finset (Box (Fin n)), IsMinimalLocallyRegulated R P ∧ P₀ ⊆ P := by
  classical
  let R₃ : Box (Fin 3) := proj3 hn R
  let f : Fin 3 → (ℝ ≃o ℝ) := fun k ↦
    affineOrderIso (obstacleCube3.lower k) (obstacleCube3.upper k) (R₃.lower k) (R₃.upper k)
      (obstacleCube3.lower_lt_upper k) (R₃.lower_lt_upper k)
  have hf_cube : mapBoxEquiv f obstacleCube3 = R₃ :=
    box_ext (fun k ↦ affineOrderIso_left _ _) (fun k ↦ affineOrderIso_right _ _)
  let A₃ : Finset (Box (Fin 3)) := obstacleFamily3.map (mapBoxEquiv f).toEmbedding
  let P₀ : Finset (Box (Fin n)) := A₃.map ⟨lift3 R, lift3_injective hn R⟩
  have hA₃_le : ∀ B ∈ A₃, B ≤ R₃ := by
    intro B hB
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hB
    have hb := Box.le_iff_bounds.mp (obstacleFamily3_le Q hQ)
    rw [← hf_cube]
    exact Box.le_iff_bounds.mpr ⟨fun k ↦ (f k).monotone (hb.1 k), fun k ↦ (f k).monotone (hb.2 k)⟩
  have hP₀_le : ∀ Q ∈ P₀, Q ≤ R := by
    intro Q hQ
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hQ
    exact lift3_le hn (hA₃_le B hB)
  have hA₃_disj : (A₃ : Set (Box (Fin 3))).PairwiseDisjoint (fun B ↦ Box.Icc B) := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_map] at hB₁ hB₂
    rcases hB₁ with ⟨Q₁, hQ₁, rfl⟩; rcases hB₂ with ⟨Q₂, hQ₂, rfl⟩
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    let x : Fin 3 → ℝ := fun k ↦ (f k).symm (y k)
    have hxy : (fun k ↦ f k (x k)) = y := funext fun k ↦ (f k).apply_symm_apply (y k)
    rw [← hxy] at hy₁ hy₂
    exact Set.disjoint_left.mp
      (obstacleFamily3_pairwiseDisjoint_Icc hQ₁ hQ₂ (fun h ↦ hne (congr_arg _ h)))
      ((mem_boxIcc_mapBoxEquiv f Q₁ x).mp hy₁) ((mem_boxIcc_mapBoxEquiv f Q₂ x).mp hy₂)
  have hP₀_disj : (P₀ : Set (Box (Fin n))).PairwiseDisjoint (fun Q ↦ Box.Icc Q) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_coe, Finset.mem_map] at hQ₁ hQ₂
    rcases hQ₁ with ⟨B₁, hB₁, rfl⟩; rcases hQ₂ with ⟨B₂, hB₂, rfl⟩
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    let y : Fin 3 → ℝ := fun k ↦ x (Fin.castLE hn k)
    have hy₁ : y ∈ Box.Icc B₁ := mem_boxIcc_iff.mpr fun k ↦ by
      have hk := mem_boxIcc_iff.mp hx₁ (Fin.castLE hn k)
      simpa [y, lift3, Fin.val_castLE] using hk
    have hy₂ : y ∈ Box.Icc B₂ := mem_boxIcc_iff.mpr fun k ↦ by
      have hk := mem_boxIcc_iff.mp hx₂ (Fin.castLE hn k)
      simpa [y, lift3, Fin.val_castLE] using hk
    exact Set.disjoint_left.mp (hA₃_disj hB₁ hB₂ (fun h ↦ hne (congr_arg _ h))) hy₁ hy₂
  refine ⟨P₀, hP₀_le, hP₀_disj, ?_⟩
  rintro ⟨P, hmin, hP₀P⟩
  obtain ⟨P₃, hmin₃, hA₃P₃⟩ := exists_slice3_isMinimalLocallyRegulated hn hmin hP₀P
  let finv : Fin 3 → (ℝ ≃o ℝ) := fun k ↦ (f k).symm
  have hfinv_cube : mapBoxEquiv finv R₃ = obstacleCube3 := by
    rw [← hf_cube]
    exact box_ext (fun k ↦ (f k).symm_apply_apply _) (fun k ↦ (f k).symm_apply_apply _)
  have hmin_cube : IsMinimalLocallyRegulated obstacleCube3
      (P₃.map (mapBoxEquiv finv).toEmbedding) := by
    rw [← hfinv_cube]
    exact isMinimalLocallyRegulated_mapBox finv hmin₃
  have hsub_cube : obstacleFamily3 ⊆ P₃.map (mapBoxEquiv finv).toEmbedding := by
    intro Q hQ
    have hmem : mapBoxEquiv f Q ∈ P₃ := hA₃P₃ (Finset.mem_map_of_mem _ hQ)
    refine Finset.mem_map.mpr ⟨mapBoxEquiv f Q, hmem, ?_⟩
    exact box_ext (fun k ↦ (f k).symm_apply_apply _) (fun k ↦ (f k).symm_apply_apply _)
  exact not_exists_isMinimalLocallyRegulated_obstacleFamily3 ⟨_, hmin_cube, hsub_cube⟩

end ScalingAndSlicing

/-! ### 4. Theorem 1.3 -/

section TheoremMain2

/-- **Theorem 1.3**:
(1) For any 2-dimensional rectangle `R` and any finite collection `P₀` of pairwise disjoint
subrectangles of `R`, there exists a finite minimal locally regulated partition `P` of `R` with
`P₀ ⊆ P`.
(2) In contrast, for every `n ≥ 3` and every `n`-dimensional rectangle `R`, there exists a finite
collection `P₀` of pairwise disjoint `n`-dimensional subrectangles of `R` that cannot be extended
to any finite minimal locally regulated partition of `R`. -/
theorem minimal_locally_regulated_extension_dichotomy :
    (∀ (R : Box (Fin 2)) (P₀ : Finset (Box (Fin 2))),
      (∀ Q ∈ P₀, Q ≤ R) →
      (P₀ : Set (Box (Fin 2))).PairwiseDisjoint (fun Q ↦ Box.Icc Q) →
      ∃ P : Finset (Box (Fin 2)), IsMinimalLocallyRegulated R P ∧ P₀ ⊆ P) ∧
    (∀ (n : ℕ), 3 ≤ n → ∀ (R : Box (Fin n)),
      ∃ P₀ : Finset (Box (Fin n)),
        (∀ Q ∈ P₀, Q ≤ R) ∧
        (P₀ : Set (Box (Fin n))).PairwiseDisjoint (fun Q ↦ Box.Icc Q) ∧
        ¬ ∃ P : Finset (Box (Fin n)), IsMinimalLocallyRegulated R P ∧ P₀ ⊆ P) :=
  ⟨fun R P₀ hsub hdisj ↦ exists_isMinimalLocallyRegulated_superset_dim2 R P₀ hsub hdisj,
    fun _ hn R ↦ exists_obstacle_minimal_locally_regulated hn R⟩

end TheoremMain2

end Papers.arxiv_2603_04693

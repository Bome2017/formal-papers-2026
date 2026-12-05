module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.SeparativeMatrix
public import Papers.arxiv_2603_04693.MinimalRn

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximal Surfaces and Virtual Maximal Surfaces in Dimension 3

This module formalizes the 3-dimensional maximal-surface and virtual-maximal-surface theory of
Section 5 of Su Gao and Steve Jackson, *On regulated partitions*
(`arXiv:2603.04693v1`), proved under standard Lean axioms.

## Main declarations

- Levels and maximal surfaces (`\label{def:maximalsurface}` and the following lemma):
  `Papers.arxiv_2603_04693.IsLevel3`, `Papers.arxiv_2603_04693.levelBelow3`,
  `Papers.arxiv_2603_04693.levelAbove3`, `Papers.arxiv_2603_04693.levelUnion3`,
  `Papers.arxiv_2603_04693.IsMaximalSurface3`,
  `Papers.arxiv_2603_04693.isMaximalSurface3_iff_connectedComponent`,
  `Papers.arxiv_2603_04693.levelUnion3_eq_levelAbove3`,
  `Papers.arxiv_2603_04693.isLevel3_iff_exists_lower`.
- Maximal surfaces are rectangles:
  `Papers.arxiv_2603_04693.isBox_of_isMaximalSurface3`.
- Virtual maximal surfaces:
  `Papers.arxiv_2603_04693.IsVirtualMaximalSurface3`,
  `Papers.arxiv_2603_04693.exists_isVirtualMaximalSurface3_of_isMaximalSurface3`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 5: `\label{def:maximalsurface}`, level observation lemma, and `\label{lem:vms0}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

/-! ### 1. Levels, Maximal Surfaces, and Basic Properties -/

section LevelsAndMaximalSurfaces

/-- `d` is an interior level of a finite 3D box family `P` in `R` if `R.lower 2 < d < R.upper 2`
and `d` is the upper level of some `Q ∈ P` (`\label{def:maximalsurface}` (2)). -/
def IsLevel3 (R : Box (Fin 3)) (P : Finset (Box (Fin 3))) (d : ℝ) : Prop :=
  R.lower 2 < d ∧ d < R.upper 2 ∧ ∃ Q ∈ P, Q.upper 2 = d

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsLevel3`. -/
lemma isLevel3_def (R : Box (Fin 3)) (P : Finset (Box (Fin 3))) (d : ℝ) :
    IsLevel3 R P d = (R.lower 2 < d ∧ d < R.upper 2 ∧ ∃ Q ∈ P, Q.upper 2 = d) := by rfl

/-- The subcollection $\mathcal{P}_{d,-}$ of boxes in `P` with upper level `d`
(`\label{def:maximalsurface}` (3)). -/
noncomputable def levelBelow3 (P : Finset (Box (Fin 3))) (d : ℝ) : Finset (Box (Fin 3)) :=
  by classical exact P.filter fun Q ↦ Q.upper 2 = d

/-- Definitional unfolding of `Papers.arxiv_2603_04693.levelBelow3`. -/
lemma levelBelow3_def (P : Finset (Box (Fin 3))) (d : ℝ) :
    levelBelow3 P d = (by classical exact P.filter fun Q ↦ Q.upper 2 = d) := by rfl

/-- Membership characterization for `Papers.arxiv_2603_04693.levelBelow3`. -/
@[simp] lemma mem_levelBelow3_iff {P : Finset (Box (Fin 3))} {d : ℝ} {Q : Box (Fin 3)} :
    Q ∈ levelBelow3 P d ↔ Q ∈ P ∧ Q.upper 2 = d := by classical simp [levelBelow3_def]

/-- The subcollection $\mathcal{P}_{d,+}$ of boxes in `P` with lower level `d`. -/
noncomputable def levelAbove3 (P : Finset (Box (Fin 3))) (d : ℝ) : Finset (Box (Fin 3)) :=
  by classical exact P.filter fun Q ↦ Q.lower 2 = d

/-- Definitional unfolding of `Papers.arxiv_2603_04693.levelAbove3`. -/
lemma levelAbove3_def (P : Finset (Box (Fin 3))) (d : ℝ) :
    levelAbove3 P d = (by classical exact P.filter fun Q ↦ Q.lower 2 = d) := by rfl

/-- Membership characterization for `Papers.arxiv_2603_04693.levelAbove3`. -/
@[simp] lemma mem_levelAbove3_iff {P : Finset (Box (Fin 3))} {d : ℝ} {Q : Box (Fin 3)} :
    Q ∈ levelAbove3 P d ↔ Q ∈ P ∧ Q.lower 2 = d := by classical simp [levelAbove3_def]

/-- The union $\bigcup \pi_{1,2}(\mathcal{P}_{d,-}) \subseteq \mathbb{R}^2$ at level `d`. -/
def levelUnion3 (P : Finset (Box (Fin 3))) (d : ℝ) : Set (Fin 2 → ℝ) :=
  ⋃ Q ∈ levelBelow3 P d, Box.Icc (Q.face 2)

/-- Definitional unfolding of `Papers.arxiv_2603_04693.levelUnion3`. -/
lemma levelUnion3_def (P : Finset (Box (Fin 3))) (d : ℝ) :
    levelUnion3 P d = ⋃ Q ∈ levelBelow3 P d, Box.Icc (Q.face 2) := by rfl

/-- `M ⊆ ℝ²` is a maximal surface on level `d` of `P` in `R` (`\label{def:maximalsurface}` (4)):
`d` is a level of `P`, and `M` is a maximal regular-closed subset of `levelUnion3 P d` with
connected nonempty interior. -/
def IsMaximalSurface3 (R : Box (Fin 3)) (P : Finset (Box (Fin 3))) (d : ℝ)
    (M : Set (Fin 2 → ℝ)) : Prop :=
  IsLevel3 R P d ∧ M ⊆ levelUnion3 P d ∧ M = closure (interior M) ∧ IsConnected (interior M) ∧
    ∀ M' : Set (Fin 2 → ℝ),
      M' ⊆ levelUnion3 P d → M' = closure (interior M') → IsConnected (interior M') →
      M ⊆ M' → M' = M

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsMaximalSurface3`. -/
lemma isMaximalSurface3_def (R : Box (Fin 3)) (P : Finset (Box (Fin 3))) (d : ℝ)
    (M : Set (Fin 2 → ℝ)) :
    IsMaximalSurface3 R P d M =
      (IsLevel3 R P d ∧ M ⊆ levelUnion3 P d ∧ M = closure (interior M) ∧ IsConnected (interior M) ∧
        ∀ M' : Set (Fin 2 → ℝ),
          M' ⊆ levelUnion3 P d → M' = closure (interior M') → IsConnected (interior M') →
          M ⊆ M' → M' = M) := by rfl

private lemma box_ext {ι : Type*} {P Q : Box ι}
    (hlo : ∀ i, P.lower i = Q.lower i) (hup : ∀ i, P.upper i = Q.upper i) : P = Q := by
  cases P; cases Q; simp only [Box.mk.injEq]; exact ⟨funext hlo, funext hup⟩

private lemma box_face2_lower (Q : Box (Fin 3)) (i : Fin 2) :
    (Q.face 2).lower i = Q.lower i.castSucc := by fin_cases i <;> rfl

private lemma box_face2_upper (Q : Box (Fin 3)) (i : Fin 2) :
    (Q.face 2).upper i = Q.upper i.castSucc := by fin_cases i <;> rfl

private lemma snoc_0 (y : Fin 2 → ℝ) (z : ℝ) : (Fin.snoc y z : Fin 3 → ℝ) 0 = y 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) z y 0

private lemma snoc_1 (y : Fin 2 → ℝ) (z : ℝ) : (Fin.snoc y z : Fin 3 → ℝ) 1 = y 1 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) z y 1

private lemma snoc_2 (y : Fin 2 → ℝ) (z : ℝ) : (Fin.snoc y z : Fin 3 → ℝ) 2 = z :=
  Fin.snoc_last (α := fun _ ↦ ℝ) z y

private lemma snoc_mem_boxIcc_iff {Q : Box (Fin 3)} {y : Fin 2 → ℝ} {z : ℝ} :
    (Fin.snoc y z : Fin 3 → ℝ) ∈ Box.Icc Q ↔
      y ∈ Box.Icc (Q.face 2) ∧ Q.lower 2 ≤ z ∧ z ≤ Q.upper 2 := by
  simp only [mem_boxIcc_iff, box_face2_lower, box_face2_upper]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
    by simpa [snoc_2] using h (2 : Fin 3)⟩, fun ⟨hy, hz⟩ i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · change Q.lower 2 ≤ (Fin.snoc y z : Fin 3 → ℝ) 2 ∧ (Fin.snoc y z : Fin 3 → ℝ) 2 ≤ Q.upper 2
    simpa [snoc_2] using hz
  · simpa [Fin.snoc_castSucc] using hy j

private lemma snoc_mem_boxIoo_iff {Q : Box (Fin 3)} {y : Fin 2 → ℝ} {z : ℝ} :
    (Fin.snoc y z : Fin 3 → ℝ) ∈ Box.Ioo Q ↔
      y ∈ Box.Ioo (Q.face 2) ∧ Q.lower 2 < z ∧ z < Q.upper 2 := by
  simp only [mem_boxIoo_iff, box_face2_lower, box_face2_upper]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
    by simpa [snoc_2] using h (2 : Fin 3)⟩, fun ⟨hy, hz⟩ i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
  · change Q.lower 2 < (Fin.snoc y z : Fin 3 → ℝ) 2 ∧ (Fin.snoc y z : Fin 3 → ℝ) 2 < Q.upper 2
    simpa [snoc_2] using hz
  · simpa [Fin.snoc_castSucc] using hy j

private lemma boxIoo_mono {n : ℕ} {B₁ B₂ : Box (Fin n)} (h : Box.Icc B₁ ⊆ Box.Icc B₂) :
    Box.Ioo B₁ ⊆ Box.Ioo B₂ := by
  rw [← interior_boxIcc B₁, ← interior_boxIcc B₂]; exact interior_mono h

private lemma isOpen_boxIoo {n : ℕ} (B : Box (Fin n)) : IsOpen (Box.Ioo B) := by
  rw [← interior_boxIcc B]; exact isOpen_interior

private lemma isConnected_boxIoo {n : ℕ} (B : Box (Fin n)) : IsConnected (Box.Ioo B) := by
  refine ⟨⟨fun i ↦ (B.lower i + B.upper i) / 2, mem_boxIoo_iff.mpr fun i ↦ ?_⟩, ?_⟩
  · have := B.lower_lt_upper i; constructor <;> linarith
  · exact isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioo

private lemma isClosed_biUnion_boxIcc {n : ℕ} (S : Finset (Box (Fin n))) :
    IsClosed (⋃ B ∈ S, Box.Icc B) :=
  S.finite_toSet.isClosed_biUnion fun B _ ↦ (Box.isCompact_Icc B).isClosed

private lemma isClosed_levelUnion3 (P : Finset (Box (Fin 3))) (d : ℝ) :
    IsClosed (levelUnion3 P d) :=
  (levelBelow3 P d).finite_toSet.isClosed_biUnion fun Q _ ↦ (Box.isCompact_Icc (Q.face 2)).isClosed

private lemma exists_gap_gt (F : Finset ℝ) (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ F, a < t → a + ε < t := by
  classical
  let S := F.filter fun t ↦ a < t
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : a < m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    exact ⟨(m - a) / 2, by linarith, fun t ht hlt ↦ by
      have : m ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨ht, hlt⟩); linarith⟩
  · exact ⟨1, by norm_num, fun t ht hlt ↦ absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩ hS⟩

private lemma exists_gap_lt (F : Finset ℝ) (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ F, t < a → t < a - ε := by
  classical
  let S := F.filter fun t ↦ t < a
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm : m < a := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    exact ⟨(a - m) / 2, by linarith, fun t ht hlt ↦ by
      have : t ≤ m := Finset.le_max' S t (Finset.mem_filter.mpr ⟨ht, hlt⟩); linarith⟩
  · exact ⟨1, by norm_num, fun t ht hlt ↦ absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩ hS⟩

private lemma exists_box_avoid_radius {n : ℕ} (T : Finset (Box (Fin n))) (x : Fin n → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Q ∈ T, x ∉ Box.Icc Q →
      ∀ y : Fin n → ℝ, (∀ i, |y i - x i| ≤ ε) → y ∉ Box.Icc Q := by
  classical
  let G : Finset ℝ := T.biUnion fun Q ↦ Finset.univ.biUnion fun i : Fin n ↦
    {Q.lower i - x i, x i - Q.upper i}
  obtain ⟨ε, hε, hgap⟩ := exists_gap_gt G 0
  refine ⟨ε, hε, fun Q hQT hnot y hy hyQ ↦ hnot (mem_boxIcc_iff.mpr fun i ↦ ?_)⟩
  have hyi := mem_boxIcc_iff.mp hyQ i; have habs := abs_le.mp (hy i)
  constructor
  · by_contra hlt; push Not at hlt
    have hmem : Q.lower i - x i ∈ G := Finset.mem_biUnion.mpr ⟨Q, hQT,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩
    linarith [hgap _ hmem (sub_pos.mpr hlt)]
  · by_contra hlt; push Not at hlt
    have hmem : x i - Q.upper i ∈ G := Finset.mem_biUnion.mpr ⟨Q, hQT,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩⟩
    linarith [hgap _ hmem (sub_pos.mpr hlt)]

private lemma exists_boxIoo_subset_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    ∃ B : Box (Fin n), y ∈ Box.Ioo B ∧ Box.Ioo B ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  refine ⟨⟨fun i ↦ y i - ε / 2, fun i ↦ y i + ε / 2, fun i ↦ by linarith⟩,
    mem_boxIoo_iff.mpr fun i ↦ by constructor <;> linarith, fun z hz ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i; have hzi := mem_boxIoo_iff.mp hz i; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma isOpen_connectedComponentIn_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (y : Fin n → ℝ) :
    IsOpen (connectedComponentIn U y) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨B, hzB, hBU⟩ := exists_boxIoo_subset_of_isOpen hU (connectedComponentIn_subset U y hz)
  refine ⟨Box.Ioo B, ?_, isOpen_boxIoo B, hzB⟩
  rw [connectedComponentIn_eq hz]
  exact (isConnected_boxIoo B).2.subset_connectedComponentIn hzB hBU

private lemma interior_closure_connectedComponentIn_eq {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsClosed U) (y : Fin n → ℝ) :
    interior (closure (connectedComponentIn (interior U) y)) =
      connectedComponentIn (interior U) y := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨B, hzB, hBsub⟩ := exists_boxIoo_subset_of_isOpen isOpen_interior hz
    have hB_cl : Box.Ioo B ⊆ closure (connectedComponentIn (interior U) y) :=
      hBsub.trans interior_subset
    have hB_intU : Box.Ioo B ⊆ interior U :=
      interior_maximal (hB_cl.trans (hU.closure_subset_iff.mpr
        ((connectedComponentIn_subset _ _).trans interior_subset))) (isOpen_boxIoo B)
    obtain ⟨w, hwB, hwC⟩ := mem_closure_iff.mp (hB_cl hzB) (Box.Ioo B) (isOpen_boxIoo B) hzB
    have hsub := (isConnected_boxIoo B).2.subset_connectedComponentIn hwB hB_intU
    rw [(connectedComponentIn_eq hwC).symm] at hsub
    exact hsub hzB
  · exact interior_maximal subset_closure
      (isOpen_connectedComponentIn_of_isOpen isOpen_interior y)

/-- A set `M` is a maximal surface on level `d` if and only if `d` is a level and `M` is the
closure of a connected component of `interior (levelUnion3 P d)`. -/
theorem isMaximalSurface3_iff_connectedComponent (R : Box (Fin 3)) (P : Finset (Box (Fin 3)))
    (d : ℝ) (M : Set (Fin 2 → ℝ)) :
    IsMaximalSurface3 R P d M ↔
      IsLevel3 R P d ∧
        ∃ y ∈ interior (levelUnion3 P d),
          M = closure (connectedComponentIn (interior (levelUnion3 P d)) y) := by
  rw [isMaximalSurface3_def]
  constructor
  · rintro ⟨hlev, hsub, hreg, hconn, hmax⟩
    obtain ⟨y, hyM⟩ := hconn.1
    have hyU : y ∈ interior (levelUnion3 P d) := interior_mono hsub hyM
    let C := connectedComponentIn (interior (levelUnion3 P d)) y
    have hMsub : M ⊆ closure C := by
      rw [hreg]; exact closure_mono (hconn.2.subset_connectedComponentIn hyM (interior_mono hsub))
    have hcl_sub : closure C ⊆ levelUnion3 P d :=
      (isClosed_levelUnion3 P d).closure_subset_iff.mpr
        ((connectedComponentIn_subset _ _).trans interior_subset)
    have hint_cl : interior (closure C) = C :=
      interior_closure_connectedComponentIn_eq (isClosed_levelUnion3 P d) y
    have hCconn : IsConnected C :=
      ⟨⟨y, mem_connectedComponentIn hyU⟩, isPreconnected_connectedComponentIn⟩
    exact ⟨hlev, y, hyU,
      (hmax (closure C) hcl_sub (by rw [hint_cl]) (by rw [hint_cl]; exact hCconn) hMsub).symm⟩
  · rintro ⟨hlev, y, hyU, rfl⟩
    let C := connectedComponentIn (interior (levelUnion3 P d)) y
    have hcl_sub : closure C ⊆ levelUnion3 P d :=
      (isClosed_levelUnion3 P d).closure_subset_iff.mpr
        ((connectedComponentIn_subset _ _).trans interior_subset)
    have hint_cl : interior (closure C) = C :=
      interior_closure_connectedComponentIn_eq (isClosed_levelUnion3 P d) y
    have hCconn : IsConnected C :=
      ⟨⟨y, mem_connectedComponentIn hyU⟩, isPreconnected_connectedComponentIn⟩
    refine ⟨hlev, hcl_sub, by rw [hint_cl], by rw [hint_cl]; exact hCconn, ?_⟩
    intro M' hM'sub hM'reg hM'conn hsub
    have hyM' : y ∈ interior M' := by
      have : C ⊆ interior M' := by rw [← hint_cl]; exact interior_mono hsub
      exact this (mem_connectedComponentIn hyU)
    apply Set.Subset.antisymm _ hsub
    rw [hM'reg]
    exact closure_mono (hM'conn.2.subset_connectedComponentIn hyM' (interior_mono hM'sub))

private lemma eq_of_boxIoo_inter_boxIcc {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition R P) {Q₁ Q₂ : Box (Fin 3)} (hQ₁ : Q₁ ∈ P) (hQ₂ : Q₂ ∈ P)
    {x : Fin 3 → ℝ} (hx₁ : x ∈ Box.Ioo Q₁) (hx₂ : x ∈ Box.Icc Q₂) : Q₁ = Q₂ := by
  by_contra hne
  obtain ⟨z, hz₁, hz₂⟩ := mem_closure_iff.mp (closure_boxIoo Q₂ ▸ hx₂)
    (Box.Ioo Q₁) (isOpen_boxIoo Q₁) hx₁
  exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ₁ hQ₂ hne) hz₁ hz₂

/-- For any locally regulated partition `P` of `R` and any $d \in (R.\mathrm{lower}_2,
R.\mathrm{upper}_2)$, the projected unions $\bigcup \pi_{1,2}(\mathcal{P}_{d,+})$ and
$\bigcup \pi_{1,2}(\mathcal{P}_{d,-})$ coincide (Section 5, level lemma (ii)). -/
theorem levelUnion3_eq_levelAbove3 {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition R P) {d : ℝ} (hd : d ∈ Set.Ioo (R.lower 2) (R.upper 2)) :
    (⋃ Q ∈ levelAbove3 P d, Box.Icc (Q.face 2)) = levelUnion3 P d := by
  classical
  let Z : Finset ℝ :=
    {R.lower 2, R.upper 2} ∪ (P.image fun Q ↦ Q.lower 2) ∪ (P.image fun Q ↦ Q.upper 2)
  rw [levelUnion3_def]
  apply Set.Subset.antisymm
  · obtain ⟨δ, hδpos, hδgap⟩ := exists_gap_lt Z d
    have hδlo : R.lower 2 < d - δ := hδgap (R.lower 2) (by simp [Z]) hd.1
    refine Set.iUnion₂_subset fun Q hQ ↦ ?_
    obtain ⟨hQP, hQlo⟩ := mem_levelAbove3_iff.mp hQ
    have hcl : IsClosed (⋃ Q' ∈ levelBelow3 P d, Box.Icc (Q'.face 2)) :=
      (levelBelow3 P d).finite_toSet.isClosed_biUnion fun Q' _ ↦
        (Box.isCompact_Icc (Q'.face 2)).isClosed
    rw [← closure_boxIoo (Q.face 2)]
    refine hcl.closure_subset_iff.mpr fun y hy ↦ ?_
    have hpR : (Fin.snoc y (d - δ) : Fin 3 → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff.mpr
      ⟨Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem hQP) 2) (Box.Ioo_subset_Icc _ hy),
        hδlo.le, by linarith [hd.2]⟩
    rw [← hpart.isCover.biUnion_Icc] at hpR
    obtain ⟨Q', hQ'P, hpQ'⟩ := Set.mem_iUnion₂.mp hpR
    obtain ⟨hyQ', hQ'lo, hQ'up⟩ := snoc_mem_boxIcc_iff.mp hpQ'
    have hQ'up_eq : Q'.upper 2 = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : Q'.upper 2 ∈ Z := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ'P)
        linarith [hδgap _ hmem hlt]
      · have hQup_gt : d < Q.upper 2 := hQlo ▸ Q.lower_lt_upper 2
        have hltm := lt_min hQup_gt hgt
        have h1 := min_le_left (Q.upper 2) (Q'.upper 2)
        have h2 := min_le_right (Q.upper 2) (Q'.upper 2)
        have hEq : Q = Q' := eq_of_boxIoo_inter_boxIcc hpart hQP hQ'P
          (x := Fin.snoc y ((d + min (Q.upper 2) (Q'.upper 2)) / 2))
          (snoc_mem_boxIoo_iff.mpr ⟨hy, by linarith, by linarith⟩)
          (snoc_mem_boxIcc_iff.mpr ⟨hyQ', by linarith, by linarith⟩)
        subst hEq; linarith
    exact Set.mem_biUnion (mem_levelBelow3_iff.mpr ⟨hQ'P, hQ'up_eq⟩) hyQ'
  · obtain ⟨δ, hδpos, hδgap⟩ := exists_gap_gt Z d
    have hδhi : d + δ < R.upper 2 := hδgap (R.upper 2) (by simp [Z]) hd.2
    refine Set.iUnion₂_subset fun Q hQ ↦ ?_
    obtain ⟨hQP, hQup⟩ := mem_levelBelow3_iff.mp hQ
    have hcl : IsClosed (⋃ Q' ∈ levelAbove3 P d, Box.Icc (Q'.face 2)) :=
      (levelAbove3 P d).finite_toSet.isClosed_biUnion fun Q' _ ↦
        (Box.isCompact_Icc (Q'.face 2)).isClosed
    rw [← closure_boxIoo (Q.face 2)]
    refine hcl.closure_subset_iff.mpr fun y hy ↦ ?_
    have hpR : (Fin.snoc y (d + δ) : Fin 3 → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff.mpr
      ⟨Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem hQP) 2) (Box.Ioo_subset_Icc _ hy),
        by linarith [hd.1], hδhi.le⟩
    rw [← hpart.isCover.biUnion_Icc] at hpR
    obtain ⟨Q', hQ'P, hpQ'⟩ := Set.mem_iUnion₂.mp hpR
    obtain ⟨hyQ', hQ'lo, hQ'up⟩ := snoc_mem_boxIcc_iff.mp hpQ'
    have hQ'lo_eq : Q'.lower 2 = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hQlo_lt : Q.lower 2 < d := hQup ▸ Q.lower_lt_upper 2
        have hmax := max_lt hQlo_lt hlt
        have h1 := le_max_left (Q.lower 2) (Q'.lower 2)
        have h2 := le_max_right (Q.lower 2) (Q'.lower 2)
        have hEq : Q = Q' := eq_of_boxIoo_inter_boxIcc hpart hQP hQ'P
          (x := Fin.snoc y ((max (Q.lower 2) (Q'.lower 2) + d) / 2))
          (snoc_mem_boxIoo_iff.mpr ⟨hy, by linarith, by linarith⟩)
          (snoc_mem_boxIcc_iff.mpr ⟨hyQ', by linarith, by linarith⟩)
        subst hEq; linarith
      · have hmem : Q'.lower 2 ∈ Z := Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ'P))
        linarith [hδgap _ hmem hgt]
    exact Set.mem_biUnion (mem_levelAbove3_iff.mpr ⟨hQ'P, hQ'lo_eq⟩) hyQ'

/-- For any locally regulated partition `P` of `R` and any $d \in (R.\mathrm{lower}_2,
R.\mathrm{upper}_2)$, `d` is a level of `P` if and only if `d` is the lower level of some `Q ∈ P`
(Section 5, level lemma (i)). -/
theorem isLevel3_iff_exists_lower {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hpart : IsLocallyRegulatedPartition R P) {d : ℝ} (hd : d ∈ Set.Ioo (R.lower 2) (R.upper 2)) :
    IsLevel3 R P d ↔ ∃ Q ∈ P, Q.lower 2 = d := by
  have hEq := levelUnion3_eq_levelAbove3 hpart hd
  rw [isLevel3_def]
  constructor
  · rintro ⟨_, _, Q, hQP, hQup⟩
    have hmem : (Q.face 2).lower ∈ levelUnion3 P d :=
      Set.mem_biUnion (mem_levelBelow3_iff.mpr ⟨hQP, hQup⟩) (Box.lower_mem_Icc _)
    rw [← hEq] at hmem
    obtain ⟨Q', hQ', -⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨Q', (mem_levelAbove3_iff.mp hQ').1, (mem_levelAbove3_iff.mp hQ').2⟩
  · rintro ⟨Q, hQP, hQlo⟩
    have hmem : (Q.face 2).lower ∈ ⋃ Q' ∈ levelAbove3 P d, Box.Icc (Q'.face 2) :=
      Set.mem_biUnion (mem_levelAbove3_iff.mpr ⟨hQP, hQlo⟩) (Box.lower_mem_Icc _)
    rw [hEq, levelUnion3_def] at hmem
    obtain ⟨Q', hQ', -⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨hd.1, hd.2, Q', (mem_levelBelow3_iff.mp hQ').1, (mem_levelBelow3_iff.mp hQ').2⟩

end LevelsAndMaximalSurfaces

/-! ### 2. Maximal Surfaces Are Rectangles -/

section MaximalSurfacesAreBoxes

private def quadBox (x : Fin 2 → ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (ha₀ : a₀ < x 0) (hb₀ : x 0 < b₀) (ha₁ : a₁ < x 1) (hb₁ : x 1 < b₁)
    (s₀ s₁ : Bool) : Box (Fin 2) where
  lower := fun k ↦ if k = 0 then (if s₀ then x 0 else a₀) else (if s₁ then x 1 else a₁)
  upper := fun k ↦ if k = 0 then (if s₀ then b₀ else x 0) else (if s₁ then b₁ else x 1)
  lower_lt_upper := fun k ↦ by fin_cases k <;> [cases s₀; cases s₁] <;> simpa using ‹_›

private def HasConcaveCorner (U C : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (x : Fin 2 → ℝ) (a₀ b₀ a₁ b₁ : ℝ) (ha₀ : a₀ < x 0) (hb₀ : x 0 < b₀)
    (ha₁ : a₁ < x 1) (hb₁ : x 1 < b₁) (s₀ s₁ : Bool),
    Disjoint (Box.Ioo (quadBox x a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ s₀ s₁)) U ∧
    ∀ t₀ t₁ : Bool, (t₀, t₁) ≠ (s₀, s₁) →
      Box.Ioo (quadBox x a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ t₀ t₁) ⊆ C

private def mkBox2 (a₀ b₀ a₁ b₁ : ℝ) (h0 : a₀ < b₀) (h1 : a₁ < b₁) : Box (Fin 2) :=
  ⟨fun k ↦ if k = 0 then a₀ else a₁, fun k ↦ if k = 0 then b₀ else b₁,
    fun k ↦ by fin_cases k <;> simpa using ‹_›⟩

private def vec2 (a b : ℝ) : Fin 2 → ℝ := fun k ↦ if k = 0 then a else b

private lemma vec2_0 (a b : ℝ) : vec2 a b 0 = a := rfl
private lemma vec2_1 (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma open_box_meets_some_open_box {S : Finset (Box (Fin 2))} {B : Box (Fin 2)}
    (hsub : Box.Ioo B ⊆ ⋃ Q ∈ S, Box.Icc Q) :
    ∃ Q ∈ S, (Box.Ioo B ∩ Box.Ioo Q).Nonempty := by
  classical
  have haux : ∀ (T : Finset (Box (Fin 2))) (V : Set (Fin 2 → ℝ)),
      IsOpen V → V.Nonempty → V ⊆ ⋃ Q ∈ T, Box.Icc Q →
      ∃ Q ∈ T, (V ∩ Box.Ioo Q).Nonempty := by
    intro T; induction T using Finset.induction_on with
    | empty => intro V _ ⟨w, hw⟩ hsub; simpa using hsub hw
    | @insert Q T' _ ih =>
      intro V hV hVne hsub
      by_cases hhit : (V ∩ Box.Ioo Q).Nonempty
      · exact ⟨Q, Finset.mem_insert_self _ _, hhit⟩
      · have hV'ne : (V \ Box.Icc Q).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          obtain ⟨w, hw⟩ := hVne
          exact hhit ⟨w, hw, interior_boxIcc Q ▸ interior_maximal hemp hV hw⟩
        have hsub' : V \ Box.Icc Q ⊆ ⋃ Q' ∈ T', Box.Icc Q' := fun w ⟨hwV, hwnQ⟩ ↦ by
          have hw := hsub hwV
          simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hw ⊢
          rcases hw with ⟨Q', rfl | hQ'T', hwQ'⟩
          · exact absurd hwQ' hwnQ
          · exact ⟨Q', hQ'T', hwQ'⟩
        obtain ⟨Q', hQ'T', w, ⟨hwV, _⟩, hwQ'⟩ :=
          ih (V \ Box.Icc Q) (hV.sdiff (Box.isCompact_Icc Q).isClosed) hV'ne hsub'
        exact ⟨Q', Finset.mem_insert_of_mem hQ'T', w, hwV, hwQ'⟩
  exact haux S (Box.Ioo B) (isOpen_boxIoo B) (isConnected_boxIoo B).1 hsub

private def other2 (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private def mkPt2 (i : Fin 2) (u v : ℝ) : Fin 2 → ℝ :=
  if i = 0 then vec2 u v else vec2 v u

private lemma mkPt2_self (i : Fin 2) (u v : ℝ) : mkPt2 i u v i = u := by fin_cases i <;> rfl
private lemma mkPt2_other (i : Fin 2) (u v : ℝ) : mkPt2 i u v (other2 i) = v := by
  fin_cases i <;> rfl

private lemma mkPt2_eta (i : Fin 2) (y : Fin 2 → ℝ) : mkPt2 i (y i) (y (other2 i)) = y := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

private def mkBox2i (i : Fin 2) (a b c d : ℝ) (hab : a < b) (hcd : c < d) : Box (Fin 2) :=
  if i = 0 then mkBox2 a b c d hab hcd else mkBox2 c d a b hcd hab

private lemma mkBox2i_mem_Ioo {i : Fin 2} {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {y : Fin 2 → ℝ} :
    y ∈ Box.Ioo (mkBox2i i a b c d hab hcd) ↔ y i ∈ Set.Ioo a b ∧ y (other2 i) ∈ Set.Ioo c d := by
  rw [mem_boxIoo_iff]; constructor
  · intro h; fin_cases i
    · exact ⟨h 0, h 1⟩
    · exact ⟨h 1, h 0⟩
  · rintro ⟨h1, h2⟩ k; fin_cases i <;> fin_cases k <;> simpa [mkBox2i, mkBox2, other2] using ‹_›

private lemma mkBox2i_mem_Icc {i : Fin 2} {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {y : Fin 2 → ℝ} :
    y ∈ Box.Icc (mkBox2i i a b c d hab hcd) ↔ y i ∈ Set.Icc a b ∧ y (other2 i) ∈ Set.Icc c d := by
  rw [mem_boxIcc_iff]; constructor
  · intro h; fin_cases i
    · exact ⟨h 0, h 1⟩
    · exact ⟨h 1, h 0⟩
  · rintro ⟨h1, h2⟩ k; fin_cases i <;> fin_cases k <;> simpa [mkBox2i, mkBox2, other2] using ‹_›

private lemma mkPt2_mem_boxIoo_iff (i : Fin 2) (B : Box (Fin 2)) (u v : ℝ) :
    mkPt2 i u v ∈ Box.Ioo B ↔
      u ∈ Set.Ioo (B.lower i) (B.upper i) ∧
      v ∈ Set.Ioo (B.lower (other2 i)) (B.upper (other2 i)) := by
  rw [mem_boxIoo_iff]; constructor
  · intro h; fin_cases i
    · exact ⟨h 0, h 1⟩
    · exact ⟨h 1, h 0⟩
  · rintro ⟨hu, hv⟩ k; fin_cases i <;> fin_cases k <;>
      simpa [mkPt2, vec2, other2] using ‹_›

private lemma mkPt2_mem_boxIcc_iff (i : Fin 2) (B : Box (Fin 2)) (u v : ℝ) :
    mkPt2 i u v ∈ Box.Icc B ↔
      u ∈ Set.Icc (B.lower i) (B.upper i) ∧
      v ∈ Set.Icc (B.lower (other2 i)) (B.upper (other2 i)) := by
  rw [mem_boxIcc_iff]; constructor
  · intro h; fin_cases i
    · exact ⟨h 0, h 1⟩
    · exact ⟨h 1, h 0⟩
  · rintro ⟨hu, hv⟩ k; fin_cases i <;> fin_cases k <;>
      simpa [mkPt2, vec2, other2] using ‹_›

private lemma perim_mkBox2i (i : Fin 2) (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    ((mkBox2i i a b c d hab hcd).upper 0 - (mkBox2i i a b c d hab hcd).lower 0) +
    ((mkBox2i i a b c d hab hcd).upper 1 - (mkBox2i i a b c d hab hcd).lower 1) =
      (b - a) + (d - c) := by
  fin_cases i
  · simp [mkBox2i, mkBox2]
  · simp [mkBox2i, mkBox2]; ring

private lemma quadBox_mem_Ioo_iff (x : Fin 2 → ℝ) (a₀ b₀ a₁ b₁ : ℝ)
    (ha₀ : a₀ < x 0) (hb₀ : x 0 < b₀) (ha₁ : a₁ < x 1) (hb₁ : x 1 < b₁)
    (t₀ t₁ : Bool) (y : Fin 2 → ℝ) :
    y ∈ Box.Ioo (quadBox x a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ t₀ t₁) ↔
      (if t₀ then x 0 < y 0 ∧ y 0 < b₀ else a₀ < y 0 ∧ y 0 < x 0) ∧
      (if t₁ then x 1 < y 1 ∧ y 1 < b₁ else a₁ < y 1 ∧ y 1 < x 1) := by
  rw [mem_boxIoo_iff]; constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0; cases t₀ <;> simpa [quadBox] using h0
    · have h1 := h 1; cases t₁ <;> simpa [quadBox] using h1
  · rintro ⟨h0, h1⟩ k
    fin_cases k
    · cases t₀ <;> simpa [quadBox] using h0
    · cases t₁ <;> simpa [quadBox] using h1

private lemma hasConcaveCorner_of_strip {U C : Set (Fin 2 → ℝ)} {B : Box (Fin 2)}
    (i : Fin 2) {lo_out hi_out tstar ε : ℝ} {sGood : Bool}
    (h_out : lo_out < hi_out) (hadj : hi_out = B.lower i ∨ lo_out = B.upper i)
    (hε : 0 < ε) (hε_lo : B.lower (other2 i) < tstar - ε)
    (hε_hi : tstar + ε < B.upper (other2 i))
    (hgood_lt : (if sGood then tstar - ε else tstar) < (if sGood then tstar else tstar + ε))
    (hbad_lt : (if sGood then tstar else tstar - ε) < (if sGood then tstar + ε else tstar))
    (hBC : Box.Ioo B ⊆ C)
    (hgood_sub : Box.Ioo (mkBox2i i lo_out hi_out
      (if sGood then tstar - ε else tstar) (if sGood then tstar else tstar + ε)
      h_out hgood_lt) ⊆ C)
    (hbad_disj : Disjoint (Box.Ioo (mkBox2i i lo_out hi_out
      (if sGood then tstar else tstar - ε) (if sGood then tstar + ε else tstar)
      h_out hbad_lt)) U) :
    HasConcaveCorner U C := by
  have hcore : ∀ (dir : Bool) (c a_i b_i : ℝ) (ha_i : a_i < c) (hb_i : c < b_i),
      ((if dir then c else a_i) = lo_out ∧ (if dir then b_i else c) = hi_out) →
      ((if dir then a_i else c) = B.lower i ∧ (if dir then c else b_i) = B.upper i) →
      HasConcaveCorner U C := by
    intro dir c a_i b_i ha_i hb_i hout hBside
    let x := mkPt2 i c tstar
    have haux : ∀ (a₀ b₀ a₁ b₁ : ℝ) (ha₀ : a₀ < x 0) (hb₀ : x 0 < b₀)
        (ha₁ : a₁ < x 1) (hb₁ : x 1 < b₁) (s₀ s₁ : Bool)
        (hproj : ∀ (u₀ u₁ : Bool) (y : Fin 2 → ℝ),
          y ∈ Box.Ioo (quadBox x a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ u₀ u₁) →
          (if (if i = 0 then u₀ else u₁) then c < y i ∧ y i < b_i else a_i < y i ∧ y i < c) ∧
          (if (if i = 0 then u₁ else u₀) then tstar < y (other2 i) ∧ y (other2 i) < tstar + ε
            else tstar - ε < y (other2 i) ∧ y (other2 i) < tstar)),
        (if i = 0 then s₀ else s₁) = dir → (if i = 0 then s₁ else s₀) = sGood →
        HasConcaveCorner U C := by
      intro a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ s₀ s₁ hproj hs_i hs_j
      refine ⟨x, a₀, b₀, a₁, b₁, ha₀, hb₀, ha₁, hb₁, s₀, s₁, ?_, ?_⟩
      · refine hbad_disj.mono_left fun y hy ↦ ?_
        obtain ⟨hyi, hyj⟩ := hproj s₀ s₁ y hy
        rw [hs_i] at hyi; rw [hs_j] at hyj
        refine mkBox2i_mem_Ioo.mpr ⟨?_, ?_⟩
        · cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hout hyi
          · rw [← hout.1, ← hout.2]; exact hyi
          · rw [← hout.1, ← hout.2]; exact hyi
        · cases sGood <;> simpa using hyj
      · intro u₀ u₁ hne y hy
        obtain ⟨hyi, hyj⟩ := hproj u₀ u₁ y hy
        by_cases hui : (if i = 0 then u₀ else u₁) = dir
        · have huj : (if i = 0 then u₁ else u₀) = !sGood := by
            have hneq : (if i = 0 then u₁ else u₀) ≠ sGood := by
              intro hEq
              apply hne
              by_cases hi : i = 0
              · simp only [hi, ↓reduceIte] at hui hEq hs_i hs_j
                exact Prod.ext (hui.trans hs_i.symm) (hEq.trans hs_j.symm)
              · simp only [hi, ↓reduceIte] at hui hEq hs_i hs_j
                exact Prod.ext (hEq.trans hs_j.symm) (hui.trans hs_i.symm)
            cases h : (if i = 0 then u₁ else u₀) <;> cases sGood <;> simp_all
          rw [hui] at hyi; rw [huj] at hyj
          refine hgood_sub (mkBox2i_mem_Ioo.mpr ⟨?_, ?_⟩)
          · cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hout hyi
            · rw [← hout.1, ← hout.2]; exact hyi
            · rw [← hout.1, ← hout.2]; exact hyi
          · cases sGood <;> simpa using hyj
        · have hui' : (if i = 0 then u₀ else u₁) = !dir := by
            cases h : (if i = 0 then u₀ else u₁) <;> cases dir <;> simp_all
          rw [hui'] at hyi
          have hyiB : y i ∈ Set.Ioo (B.lower i) (B.upper i) := by
            cases dir
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hBside hyi
              rw [← hBside.1, ← hBside.2]; exact hyi
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBside hyi
              rw [← hBside.1, ← hBside.2]; exact hyi
          have hyjB : y (other2 i) ∈ Set.Ioo (B.lower (other2 i)) (B.upper (other2 i)) := by
            split_ifs at hyj <;> exact ⟨by linarith [hyj.1], by linarith [hyj.2]⟩
          rw [← mkPt2_eta i y]
          exact hBC ((mkPt2_mem_boxIoo_iff i B (y i) (y (other2 i))).mpr ⟨hyiB, hyjB⟩)
    fin_cases i
    · exact haux a_i b_i (tstar - ε) (tstar + ε) ha_i hb_i
        (by simp [x, mkPt2, vec2]; linarith) (by simp [x, mkPt2, vec2]; linarith) dir sGood
        (fun u₀ u₁ y hy ↦ by
          have := (quadBox_mem_Ioo_iff x a_i b_i (tstar - ε) (tstar + ε) ha_i hb_i
            (by simp [x, mkPt2, vec2]; linarith) (by simp [x, mkPt2, vec2]; linarith) u₀ u₁ y).mp hy
          simpa [x, mkPt2, vec2, other2] using this) rfl rfl
    · exact haux (tstar - ε) (tstar + ε) a_i b_i
        (by simp [x, mkPt2, vec2]; linarith) (by simp [x, mkPt2, vec2]; linarith)
        ha_i hb_i sGood dir
        (fun u₀ u₁ y hy ↦ by
          have := (quadBox_mem_Ioo_iff x (tstar - ε) (tstar + ε) a_i b_i
            (by simp [x, mkPt2, vec2]; linarith) (by simp [x, mkPt2, vec2]; linarith)
            ha_i hb_i u₀ u₁ y).mp hy
          exact ⟨by simpa [x, mkPt2, vec2] using this.2,
            by simpa [x, mkPt2, vec2, other2] using this.1⟩) rfl rfl
  rcases hadj with hlo_eq | hhi_eq
  · exact hcore false (B.lower i) lo_out (B.upper i) (hlo_eq ▸ h_out) (B.lower_lt_upper i)
      ⟨rfl, hlo_eq.symm⟩ ⟨rfl, rfl⟩
  · exact hcore true (B.upper i) (B.lower i) hi_out (B.lower_lt_upper i) (hhi_eq ▸ h_out)
      ⟨hhi_eq.symm, rfl⟩ ⟨rfl, rfl⟩

private lemma boxIoo_join_subset_interior {U : Set (Fin 2 → ℝ)} (hU : IsClosed U)
    (i : Fin 2) {a c b d e : ℝ} (hac : a < c) (hcb : c < b) (hde : d < e)
    (h1 : Box.Ioo (mkBox2i i a c d e hac hde) ⊆ U)
    (h2 : Box.Ioo (mkBox2i i c b d e hcb hde) ⊆ U) :
    Box.Ioo (mkBox2i i a b d e (hac.trans hcb) hde) ⊆ interior U := by
  refine interior_maximal (fun y hy ↦ ?_) (isOpen_boxIoo _)
  obtain ⟨⟨hya, hyb⟩, hyd, hye⟩ := mkBox2i_mem_Ioo.mp hy
  rcases le_total (y i) c with hle | hge
  · exact hU.closure_subset_iff.mpr h1 (closure_boxIoo _ ▸
      mkBox2i_mem_Icc.mpr ⟨⟨hya.le, hle⟩, hyd.le, hye.le⟩)
  · exact hU.closure_subset_iff.mpr h2 (closure_boxIoo _ ▸
      mkBox2i_mem_Icc.mpr ⟨⟨hge, hyb.le⟩, hyd.le, hye.le⟩)

private lemma exists_bdy_of_open_lt {a b t₀ t₁ : ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (ht₀ : t₀ ∈ Set.Ioo a b) (ht₁ : t₁ ∈ Set.Ioo a b) (hlt : t₀ < t₁)
    (hm₀ : t₀ ∈ J) (hm₁ : t₁ ∉ J) :
    ∃ tstar ∈ Set.Ioo a b, tstar ∉ J ∧ t₀ < tstar ∧ Set.Ioo t₀ tstar ⊆ J := by
  let T : Set ℝ := {t ∈ Set.Icc t₀ t₁ | Set.Icc t₀ t ⊆ J}
  have hTne : T.Nonempty := ⟨t₀, ⟨le_rfl, hlt.le⟩, fun s hs ↦ le_antisymm hs.2 hs.1 ▸ hm₀⟩
  have hTbdd : BddAbove T := ⟨t₁, fun t ht ↦ ht.1.2⟩
  set tstar := sSup T
  have ht0_lt : t₀ < tstar := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ t₀ hm₀
    have ht'T : min (t₀ + δ / 2) t₁ ∈ T := ⟨⟨le_min (by linarith) hlt.le, min_le_right _ _⟩,
      fun s hs ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := min_le_left (t₀ + δ / 2) t₁; constructor <;> linarith [hs.1, hs.2])⟩
    exact (lt_min (by linarith) hlt).trans_le (le_csSup hTbdd ht'T)
  have htstar_le : tstar ≤ t₁ := csSup_le hTne fun t ht ↦ ht.1.2
  have hIoo : Set.Ioo t₀ tstar ⊆ J := fun t ht ↦ by
    obtain ⟨u, huT, htu⟩ := exists_lt_of_lt_csSup hTne ht.2
    exact huT.2 ⟨ht.1.le, htu.le⟩
  have hnot : tstar ∉ J := by
    intro hmem
    have hlt1 : tstar < t₁ := lt_of_le_of_ne htstar_le fun h ↦ hm₁ (h ▸ hmem)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ tstar hmem
    have ht'T : min (tstar + δ / 2) t₁ ∈ T := ⟨⟨le_min (by linarith) hlt.le, min_le_right _ _⟩,
      fun s hs ↦ by
        by_cases hst : s < tstar
        · by_cases hs0 : s = t₀
          · exact hs0 ▸ hm₀
          · exact hIoo ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hst⟩
        · exact hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have := min_le_left (tstar + δ / 2) t₁; constructor <;> linarith [hs.2])⟩
    linarith [lt_min (by linarith : tstar < tstar + δ / 2) hlt1, le_csSup hTbdd ht'T]
  exact ⟨tstar, ⟨ht₀.1.trans ht0_lt, htstar_le.trans_lt ht₁.2⟩, hnot, ht0_lt, hIoo⟩

private lemma exists_bdy_of_open_mem_not_mem {a b t₀ t₁ : ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (ht₀ : t₀ ∈ Set.Ioo a b) (ht₁ : t₁ ∈ Set.Ioo a b)
    (hm₀ : t₀ ∈ J) (hm₁ : t₁ ∉ J) :
    ∃ tstar ∈ Set.Ioo a b, tstar ∉ J ∧ ∃ (sGood : Bool) (δ : ℝ), 0 < δ ∧
      (if sGood then Set.Ioo (tstar - δ) tstar else Set.Ioo tstar (tstar + δ)) ⊆ J := by
  have hne : t₀ ≠ t₁ := fun h ↦ hm₁ (h ▸ hm₀)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ts, hts, hnot, h0lt, hIoo⟩ := exists_bdy_of_open_lt hJ ht₀ ht₁ hlt hm₀ hm₁
    exact ⟨ts, hts, hnot, true, ts - t₀, sub_pos.mpr h0lt, by simpa using hIoo⟩
  · obtain ⟨ts, hts, hnot, h0lt, hIoo⟩ := exists_bdy_of_open_lt
      (continuous_neg.isOpen_preimage J hJ) (a := -b) (b := -a) (t₀ := -t₀) (t₁ := -t₁)
      ⟨neg_lt_neg ht₀.2, neg_lt_neg ht₀.1⟩ ⟨neg_lt_neg ht₁.2, neg_lt_neg ht₁.1⟩
      (neg_lt_neg hgt) (by simpa using hm₀) (by simpa using hm₁)
    refine ⟨-ts, ⟨by linarith [hts.2], by linarith [hts.1]⟩, by simpa using hnot, false,
      ts + t₀, by linarith, fun t ht ↦ ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    have hmem : -t ∈ Set.Ioo (-t₀) ts := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using hIoo hmem

private lemma finite_box_union_rect_or_concave {S : Finset (Box (Fin 2))} {y₀ : Fin 2 → ℝ}
    (hy₀ : y₀ ∈ interior (⋃ Q ∈ S, Box.Icc Q)) :
    (∃ B : Box (Fin 2), closure (connectedComponentIn (interior (⋃ Q ∈ S, Box.Icc Q)) y₀) =
      Box.Icc B) ∨
      HasConcaveCorner (⋃ Q ∈ S, Box.Icc Q)
        (connectedComponentIn (interior (⋃ Q ∈ S, Box.Icc Q)) y₀) := by
  classical
  set U := ⋃ Q ∈ S, Box.Icc Q
  set C := connectedComponentIn (interior U) y₀
  have hUcl : IsClosed U := isClosed_biUnion_boxIcc S
  have hCopen : IsOpen C := isOpen_connectedComponentIn_of_isOpen isOpen_interior y₀
  have hCconn : IsConnected C :=
    ⟨⟨y₀, mem_connectedComponentIn hy₀⟩, isPreconnected_connectedComponentIn⟩
  let X : Fin 2 → Finset ℝ := fun k ↦ S.biUnion fun Q ↦ {Q.lower k, Q.upper k}
  let mkOpt : (ℝ × ℝ) × (ℝ × ℝ) → Option (Box (Fin 2)) := fun p ↦
    if h : p.1.1 < p.1.2 ∧ p.2.1 < p.2.2 then some (mkBox2 p.1.1 p.1.2 p.2.1 p.2.2 h.1 h.2)
    else none
  let G : Finset (Box (Fin 2)) :=
    (((X 0 ×ˢ X 0) ×ˢ (X 1 ×ˢ X 1)).biUnion fun p ↦ (mkOpt p).toFinset).filter fun B ↦ Box.Ioo B ⊆ C
  have hmemG : ∀ B : Box (Fin 2),
      (∀ k, B.lower k ∈ X k ∧ B.upper k ∈ X k) → Box.Ioo B ⊆ C → B ∈ G := by
    intro B hX hBC
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨((B.lower 0, B.upper 0),
      (B.lower 1, B.upper 1)), Finset.mem_product.mpr ⟨Finset.mem_product.mpr (hX 0),
      Finset.mem_product.mpr (hX 1)⟩, ?_⟩, hBC⟩
    have hlt : B.lower 0 < B.upper 0 ∧ B.lower 1 < B.upper 1 :=
      ⟨B.lower_lt_upper 0, B.lower_lt_upper 1⟩
    have hEq : mkBox2 (B.lower 0) (B.upper 0) (B.lower 1) (B.upper 1) hlt.1 hlt.2 = B :=
      box_ext (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl)
    simp [mkOpt, hlt, hEq]
  have hGne : G.Nonempty := by
    obtain ⟨Bv, hyBv, hBvC⟩ := exists_boxIoo_subset_of_isOpen hCopen (mem_connectedComponentIn hy₀)
    obtain ⟨Q, hQS, w, hwBv, hwQ⟩ := open_box_meets_some_open_box
      (hBvC.trans ((connectedComponentIn_subset _ _).trans interior_subset))
    have hQC : Box.Ioo Q ⊆ C := by
      have hsub := (isConnected_boxIoo Q).2.subset_connectedComponentIn hwQ
        (interior_maximal ((Box.Ioo_subset_Icc Q).trans (Set.subset_biUnion_of_mem hQS))
          (isOpen_boxIoo Q))
      change Box.Ioo Q ⊆ connectedComponentIn (interior U) w at hsub
      rwa [← connectedComponentIn_eq (hBvC hwBv)] at hsub
    exact ⟨Q, hmemG Q (fun k ↦ ⟨Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩,
      Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩⟩) hQC⟩
  let perim : Box (Fin 2) → ℝ := fun B ↦ (B.upper 0 - B.lower 0) + (B.upper 1 - B.lower 1)
  obtain ⟨B, hBG, hBmax⟩ := Finset.exists_max_image G perim hGne
  have hBC : Box.Ioo B ⊆ C := (Finset.mem_filter.mp hBG).2
  have hBX : ∀ k, B.lower k ∈ X k ∧ B.upper k ∈ X k := by
    obtain ⟨p, hp, hmk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hBG).1
    have hlt : p.1.1 < p.1.2 ∧ p.2.1 < p.2.2 := by
      by_contra h; simp [mkOpt, h] at hmk
    have hBeq : B = mkBox2 p.1.1 p.1.2 p.2.1 p.2.2 hlt.1 hlt.2 := by
      simpa [mkOpt, hlt] using hmk
    obtain ⟨hp0, hp1⟩ := Finset.mem_product.mp hp
    intro k; subst hBeq; fin_cases k
    · exact Finset.mem_product.mp hp0
    · exact Finset.mem_product.mp hp1
  by_cases hCsub : C ⊆ Box.Icc B
  · left; refine ⟨B, ?_⟩
    have hCeq : C = Box.Ioo B :=
      Set.Subset.antisymm (interior_boxIcc B ▸ interior_maximal hCsub hCopen) hBC
    rw [hCeq, closure_boxIoo]
  right
  have hfr_ne : (C ∩ frontier (Box.Icc B)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov : C ⊆ Box.Ioo B ∪ (Box.Icc B)ᶜ := fun z hz ↦ by
      by_cases hzB : z ∈ Box.Icc B
      · by_cases hzIoo : z ∈ Box.Ioo B
        · exact Or.inl hzIoo
        · exfalso
          exact Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, frontier_boxIcc B ▸ ⟨hzB, hzIoo⟩⟩
      · exact Or.inr hzB
    obtain ⟨z₁, hz₁⟩ := (isConnected_boxIoo B).1
    obtain ⟨z₂, hz₂C, hz₂nB⟩ := Set.not_subset.mp hCsub
    have hne := hCconn.2 (Box.Ioo B) (Box.Icc B)ᶜ (isOpen_boxIoo B)
      (Box.isCompact_Icc B).isClosed.isOpen_compl hcov
      ⟨z₁, hBC hz₁, hz₁⟩ ⟨z₂, hz₂C, hz₂nB⟩
    obtain ⟨z, _, hzIoo, hznIcc⟩ := hne
    exact hznIcc (Box.Ioo_subset_Icc B hzIoo)
  obtain ⟨w, hwC, hwfr⟩ := hfr_ne
  obtain ⟨Bw, hwBw, hBwC⟩ := exists_boxIoo_subset_of_isOpen hCopen hwC
  have hwB : w ∈ Box.Icc B := (frontier_boxIcc B ▸ hwfr).1
  have hwnIoo : w ∉ Box.Ioo B := (frontier_boxIcc B ▸ hwfr).2
  have hex_side : ∃ i : Fin 2, w i = B.lower i ∨ w i = B.upper i := by
    by_contra hno; push Not at hno
    exact hwnIoo (mem_boxIoo_iff.mpr fun k ↦
      ⟨lt_of_le_of_ne (mem_boxIcc_iff.mp hwB k).1 (Ne.symm (hno k).1),
       lt_of_le_of_ne (mem_boxIcc_iff.mp hwB k).2 (hno k).2⟩)
  obtain ⟨i, hwi⟩ := hex_side
  let j := other2 i
  have hlo_lt_hi : max (B.lower j) (Bw.lower j) < min (B.upper j) (Bw.upper j) := by
    have h1 := mem_boxIcc_iff.mp hwB j; have h2 := mem_boxIoo_iff.mp hwBw j
    exact max_lt (lt_min (B.lower_lt_upper j) (by linarith))
      (lt_min (by linarith) (Bw.lower_lt_upper j))
  set t₀ : ℝ := (max (B.lower j) (Bw.lower j) + min (B.upper j) (Bw.upper j)) / 2 with ht₀_def
  have ht₀B : t₀ ∈ Set.Ioo (B.lower j) (B.upper j) := by
    have := le_max_left (B.lower j) (Bw.lower j); have := min_le_left (B.upper j) (Bw.upper j)
    exact ⟨by linarith, by linarith⟩
  have ht₀Bw : t₀ ∈ Set.Ioo (Bw.lower j) (Bw.upper j) := by
    have := le_max_right (B.lower j) (Bw.lower j); have := min_le_right (B.upper j) (Bw.upper j)
    exact ⟨by linarith, by linarith⟩
  have hstrip_data : ∃ (lo_out hi_out : ℝ) (h_out : lo_out < hi_out),
      lo_out ∈ X i ∧ hi_out ∈ X i ∧ (hi_out = B.lower i ∨ lo_out = B.upper i) ∧
      (∀ Q ∈ S, Q.lower i ∉ Set.Ioo lo_out hi_out ∧ Q.upper i ∉ Set.Ioo lo_out hi_out) ∧
      ∃ s₀ ∈ Set.Ioo lo_out hi_out, mkPt2 i s₀ t₀ ∈ C := by
    rcases hwi with hlo | hhi
    · have hlt : Bw.lower i < B.lower i := hlo ▸ (mem_boxIoo_iff.mp hwBw i).1
      have hhi_w : B.lower i < Bw.upper i := hlo ▸ (mem_boxIoo_iff.mp hwBw i).2
      set s_out := (Bw.lower i + B.lower i) / 2 with hs_out_def
      have hsBw : mkPt2 i s_out t₀ ∈ Box.Ioo Bw :=
        (mkPt2_mem_boxIoo_iff i Bw s_out t₀).mpr ⟨⟨by linarith, by linarith⟩, ht₀Bw⟩
      obtain ⟨Q₀, hQ₀S, hQ₀mem⟩ := Set.mem_iUnion₂.mp
        (interior_subset (connectedComponentIn_subset _ _ (hBwC hsBw)))
      let Slt := (X i).filter fun t ↦ t < B.lower i
      have hSlt_ne : Slt.Nonempty := ⟨Q₀.lower i, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨Q₀, hQ₀S, by simp⟩,
         by have := (mem_boxIcc_iff.mp hQ₀mem i).1; rw [mkPt2_self] at this; linarith⟩⟩
      set lo_out := Slt.max' hSlt_ne with hlo_out_def
      have hlo_mem := Finset.mem_filter.mp (Finset.max'_mem Slt hSlt_ne)
      have hlo_lt : lo_out < B.lower i := hlo_mem.2
      have hlt' : max lo_out (Bw.lower i) < B.lower i := max_lt hlo_lt hlt
      set s₀ := (max lo_out (Bw.lower i) + B.lower i) / 2 with hs₀_def
      refine ⟨lo_out, B.lower i, hlo_lt, hlo_mem.1, (hBX i).1, Or.inl rfl, fun Q hQS ↦ ⟨?_, ?_⟩,
        s₀, ⟨by linarith [le_max_left lo_out (Bw.lower i)], by linarith⟩, hBwC ?_⟩
      · intro h
        have hle : Q.lower i ≤ lo_out := Finset.le_max' Slt (Q.lower i)
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩, h.2⟩)
        linarith [h.1]
      · intro h
        have hle : Q.upper i ≤ lo_out := Finset.le_max' Slt (Q.upper i)
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩, h.2⟩)
        linarith [h.1]
      · have h1 := le_max_right lo_out (Bw.lower i)
        exact (mkPt2_mem_boxIoo_iff i Bw s₀ t₀).mpr ⟨⟨by linarith, by linarith⟩, ht₀Bw⟩
    · have hgt : B.upper i < Bw.upper i := hhi ▸ (mem_boxIoo_iff.mp hwBw i).2
      have hlo_w : Bw.lower i < B.upper i := hhi ▸ (mem_boxIoo_iff.mp hwBw i).1
      set s_out := (B.upper i + Bw.upper i) / 2 with hs_out_def
      have hsBw : mkPt2 i s_out t₀ ∈ Box.Ioo Bw :=
        (mkPt2_mem_boxIoo_iff i Bw s_out t₀).mpr ⟨⟨by linarith, by linarith⟩, ht₀Bw⟩
      obtain ⟨Q₀, hQ₀S, hQ₀mem⟩ := Set.mem_iUnion₂.mp
        (interior_subset (connectedComponentIn_subset _ _ (hBwC hsBw)))
      let Sgt := (X i).filter fun t ↦ B.upper i < t
      have hSgt_ne : Sgt.Nonempty := ⟨Q₀.upper i, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨Q₀, hQ₀S, by simp⟩,
         by have := (mem_boxIcc_iff.mp hQ₀mem i).2; rw [mkPt2_self] at this; linarith⟩⟩
      set hi_out := Sgt.min' hSgt_ne with hhi_out_def
      have hhi_mem := Finset.mem_filter.mp (Finset.min'_mem Sgt hSgt_ne)
      have hhi_gt : B.upper i < hi_out := hhi_mem.2
      have hgt' : B.upper i < min hi_out (Bw.upper i) := lt_min hhi_gt hgt
      set s₀ := (B.upper i + min hi_out (Bw.upper i)) / 2 with hs₀_def
      refine ⟨B.upper i, hi_out, hhi_gt, (hBX i).2, hhi_mem.1, Or.inr rfl, fun Q hQS ↦ ⟨?_, ?_⟩,
        s₀, ⟨by linarith, by linarith [min_le_left hi_out (Bw.upper i)]⟩, hBwC ?_⟩
      · intro h
        have hle : hi_out ≤ Q.lower i := Finset.min'_le Sgt (Q.lower i)
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩, h.1⟩)
        linarith [h.2]
      · intro h
        have hle : hi_out ≤ Q.upper i := Finset.min'_le Sgt (Q.upper i)
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩, h.1⟩)
        linarith [h.2]
      · have h1 := min_le_right hi_out (Bw.upper i)
        exact (mkPt2_mem_boxIoo_iff i Bw s₀ t₀).mpr ⟨⟨by linarith, by linarith⟩, ht₀Bw⟩
  obtain ⟨lo_out, hi_out, h_out, hloX, hhiX, hadj, hnoX, s₀, hs₀, hs₀C⟩ := hstrip_data
  have hstripU : ∀ {s t : ℝ}, s ∈ Set.Ioo lo_out hi_out → mkPt2 i s t ∈ U →
      ∀ s' ∈ Set.Icc lo_out hi_out, mkPt2 i s' t ∈ U := by
    intro s t hs hU s' hs'
    obtain ⟨Q, hQS, hQmem⟩ := Set.mem_iUnion₂.mp hU
    obtain ⟨hqi, hqj⟩ := (mkPt2_mem_boxIcc_iff i Q s t).mp hQmem
    have hlo : Q.lower i ≤ lo_out := by
      by_contra hlt; push Not at hlt; exact (hnoX Q hQS).1 ⟨hlt, by linarith [hs.2, hqi.1]⟩
    have hhi : hi_out ≤ Q.upper i := by
      by_contra hlt; push Not at hlt; exact (hnoX Q hQS).2 ⟨by linarith [hs.1, hqi.2], hlt⟩
    exact Set.mem_biUnion hQS ((mkPt2_mem_boxIcc_iff i Q s' t).mpr
      ⟨⟨hlo.trans hs'.1, hs'.2.trans hhi⟩, hqj⟩)
  have hstripC : ∀ {s t : ℝ}, s ∈ Set.Ioo lo_out hi_out → mkPt2 i s t ∈ C →
      ∀ s' ∈ Set.Ioo lo_out hi_out, mkPt2 i s' t ∈ C := by
    intro s t hs hC s' hs'
    obtain ⟨Bs, hsBs, hBsC⟩ := exists_boxIoo_subset_of_isOpen hCopen hC
    obtain ⟨hsi, hsj⟩ := (mkPt2_mem_boxIoo_iff i Bs s t).mp hsBs
    let sb := mkBox2i i lo_out hi_out (Bs.lower j) (Bs.upper j) h_out (Bs.lower_lt_upper j)
    have hsbU : Box.Ioo sb ⊆ U := fun y hy ↦ by
      obtain ⟨hyi, hyj⟩ := mkBox2i_mem_Ioo.mp hy
      have hsm : mkPt2 i s (y j) ∈ Box.Ioo Bs := (mkPt2_mem_boxIoo_iff i Bs s (y j)).mpr ⟨hsi, hyj⟩
      rw [← mkPt2_eta i y]
      exact hstripU hs (interior_subset (connectedComponentIn_subset _ _ (hBsC hsm)))
        (y i) ⟨hyi.1.le, hyi.2.le⟩
    have hsub := (isConnected_boxIoo sb).2.subset_connectedComponentIn
      (show mkPt2 i s t ∈ Box.Ioo sb from
        mkBox2i_mem_Ioo.mpr ⟨by simpa [mkPt2_self] using hs, by simpa [mkPt2_other] using hsj⟩)
      (interior_maximal hsbU (isOpen_boxIoo sb))
    rw [← connectedComponentIn_eq hC] at hsub
    exact hsub (mkBox2i_mem_Ioo.mpr ⟨by simpa [mkPt2_self] using hs',
      by simpa [mkPt2_other] using hsj⟩)
  set mid := (lo_out + hi_out) / 2 with hmid_def
  have hmid : mid ∈ Set.Ioo lo_out hi_out := ⟨by linarith, by linarith⟩
  have hmt₀ : mkPt2 i mid t₀ ∈ C := hstripC hs₀ hs₀C mid hmid
  have hex_not : ∃ t₁ ∈ Set.Ioo (B.lower j) (B.upper j), mkPt2 i mid t₁ ∉ C := by
    by_contra hall; push Not at hall
    have hstrip_sub : Box.Ioo (mkBox2i i lo_out hi_out (B.lower j) (B.upper j) h_out
        (B.lower_lt_upper j)) ⊆ U := fun y hy ↦ by
      obtain ⟨hyi, hyj⟩ := mkBox2i_mem_Ioo.mp hy
      rw [← mkPt2_eta i y]
      exact interior_subset
        (connectedComponentIn_subset _ _ (hstripC hmid (hall (y j) hyj) (y i) hyi))
    have hBeq_i : mkBox2i i (B.lower i) (B.upper i) (B.lower j) (B.upper j)
        (B.lower_lt_upper i) (B.lower_lt_upper j) = B :=
      box_ext (fun k ↦ by fin_cases i <;> fin_cases k <;> rfl)
        (fun k ↦ by fin_cases i <;> fin_cases k <;> rfl)
    have hBU : Box.Ioo (mkBox2i i (B.lower i) (B.upper i) (B.lower j) (B.upper j)
        (B.lower_lt_upper i) (B.lower_lt_upper j)) ⊆ U := by
      rw [hBeq_i]; exact hBC.trans ((connectedComponentIn_subset _ _).trans interior_subset)
    have hBp : perim B = (B.upper i - B.lower i) + (B.upper j - B.lower j) := by
      fin_cases i
      · simp [perim, j, other2]
      · simp [perim, j, other2]; ring
    rcases hadj with hlo_eq | hhi_eq
    · let B' := mkBox2i i lo_out (B.upper i) (B.lower j) (B.upper j)
        (by linarith [hlo_eq, h_out, B.lower_lt_upper i]) (B.lower_lt_upper j)
      have hB'int : Box.Ioo B' ⊆ interior U :=
        boxIoo_join_subset_interior hUcl i (hlo_eq ▸ h_out) (B.lower_lt_upper i)
          (B.lower_lt_upper j) (by simpa [hlo_eq] using hstrip_sub) hBU
      obtain ⟨z, hzB⟩ := (isConnected_boxIoo B).1
      have hzB' : z ∈ Box.Ioo B' := mkBox2i_mem_Ioo.mpr
        ⟨⟨by linarith [(mem_boxIoo_iff.mp hzB i).1], (mem_boxIoo_iff.mp hzB i).2⟩,
          mem_boxIoo_iff.mp hzB j⟩
      have hB'C : Box.Ioo B' ⊆ C := by
        have hsub := (isConnected_boxIoo B').2.subset_connectedComponentIn hzB' hB'int
        rwa [← connectedComponentIn_eq (hBC hzB)] at hsub
      have hB'G : B' ∈ G := hmemG B' (fun k ↦ by
        fin_cases i <;> fin_cases k <;>
          first | exact ⟨hloX, (hBX _).2⟩ | exact hBX _) hB'C
      have hB'p : perim B' = (B.upper i - lo_out) + (B.upper j - B.lower j) :=
        perim_mkBox2i i lo_out (B.upper i) (B.lower j) (B.upper j) _ _
      linarith [hBmax B' hB'G, hlo_eq ▸ h_out]
    · let B' := mkBox2i i (B.lower i) hi_out (B.lower j) (B.upper j)
        (by linarith [hhi_eq, h_out, B.lower_lt_upper i]) (B.lower_lt_upper j)
      have hB'int : Box.Ioo B' ⊆ interior U :=
        boxIoo_join_subset_interior hUcl i (B.lower_lt_upper i) (hhi_eq ▸ h_out)
          (B.lower_lt_upper j) hBU (by simpa [hhi_eq] using hstrip_sub)
      obtain ⟨z, hzB⟩ := (isConnected_boxIoo B).1
      have hzB' : z ∈ Box.Ioo B' := mkBox2i_mem_Ioo.mpr
        ⟨⟨(mem_boxIoo_iff.mp hzB i).1, by linarith [(mem_boxIoo_iff.mp hzB i).2]⟩,
          mem_boxIoo_iff.mp hzB j⟩
      have hB'C : Box.Ioo B' ⊆ C := by
        have hsub := (isConnected_boxIoo B').2.subset_connectedComponentIn hzB' hB'int
        rwa [← connectedComponentIn_eq (hBC hzB)] at hsub
      have hB'G : B' ∈ G := hmemG B' (fun k ↦ by
        fin_cases i <;> fin_cases k <;>
          first | exact ⟨(hBX _).1, hhiX⟩ | exact hBX _) hB'C
      have hB'p : perim B' = (hi_out - B.lower i) + (B.upper j - B.lower j) :=
        perim_mkBox2i i (B.lower i) hi_out (B.lower j) (B.upper j) _ _
      linarith [hBmax B' hB'G, hhi_eq ▸ h_out]
  obtain ⟨t₁, ht₁B, hmt₁⟩ := hex_not
  let J : Set ℝ := {t ∈ Set.Ioo (B.lower j) (B.upper j) | mkPt2 i mid t ∈ C}
  have hJopen : IsOpen J := by
    have hcont : Continuous (fun t : ℝ ↦ mkPt2 i mid t) := continuous_pi fun k ↦ by
      fin_cases i <;> fin_cases k <;> first | exact continuous_const | exact continuous_id
    exact isOpen_Ioo.inter (hcont.isOpen_preimage C hCopen)
  obtain ⟨tstar, htstarB, htstar_nJ, sGood, δ, hδ, hIgood⟩ := exists_bdy_of_open_mem_not_mem hJopen
    ht₀B ht₁B ⟨ht₀B, hmt₀⟩ (fun h ↦ hmt₁ h.2)
  have htstar_nC : mkPt2 i mid tstar ∉ C := fun h ↦ htstar_nJ ⟨htstarB, h⟩
  let Ggap : Finset ℝ :=
    {δ, tstar - B.lower j, B.upper j - tstar} ∪ (X j).image fun t ↦ |t - tstar|
  obtain ⟨ε, hε, hgap⟩ := exists_gap_gt Ggap 0
  have hε_δ : ε < δ := by linarith [hgap δ (by simp [Ggap]) hδ]
  have hε_lo : B.lower j < tstar - ε := by
    linarith [hgap (tstar - B.lower j) (by simp [Ggap]) (sub_pos.mpr htstarB.1)]
  have hε_hi : tstar + ε < B.upper j := by
    linarith [hgap (B.upper j - tstar) (by simp [Ggap]) (sub_pos.mpr htstarB.2)]
  have hnoY : ∀ Q ∈ S,
      (Q.lower j ∉ Set.Ioo (tstar - ε) tstar ∧ Q.lower j ∉ Set.Ioo tstar (tstar + ε)) ∧
      (Q.upper j ∉ Set.Ioo (tstar - ε) tstar ∧ Q.upper j ∉ Set.Ioo tstar (tstar + ε)) := by
    have hno1 : ∀ t ∈ X j, t ∉ Set.Ioo (tstar - ε) tstar ∧ t ∉ Set.Ioo tstar (tstar + ε) := by
      intro t htX
      have hmem : |t - tstar| ∈ Ggap := Finset.mem_union_right _ (Finset.mem_image_of_mem _ htX)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have habs : |t - tstar| = tstar - t := by rw [abs_of_neg (by linarith [h.2])]; ring
        linarith [hgap _ hmem (by linarith [h.2] : 0 < |t - tstar|), h.1]
      · have habs : |t - tstar| = t - tstar := abs_of_pos (by linarith [h.1])
        linarith [hgap _ hmem (by linarith [h.1] : 0 < |t - tstar|), h.2]
    exact fun Q hQS ↦ ⟨hno1 _ (Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩),
      hno1 _ (Finset.mem_biUnion.mpr ⟨Q, hQS, by simp⟩)⟩
  let lo_g := if sGood then tstar - ε else tstar
  let hi_g := if sGood then tstar else tstar + ε
  let lo_b := if sGood then tstar else tstar - ε
  let hi_b := if sGood then tstar + ε else tstar
  have hgood_lt : lo_g < hi_g := by cases sGood <;> simp [lo_g, hi_g] <;> linarith
  have hbad_lt : lo_b < hi_b := by cases sGood <;> simp [lo_b, hi_b] <;> linarith
  have hgood_sub : Box.Ioo (mkBox2i i lo_out hi_out lo_g hi_g h_out hgood_lt) ⊆ C := by
    intro y hy; obtain ⟨hyi, hyj⟩ := mkBox2i_mem_Ioo.mp hy
    rw [← mkPt2_eta i y]
    refine hstripC hmid ?_ (y i) hyi
    cases sGood
    · simp only [lo_g, hi_g, Bool.false_eq_true, ↓reduceIte] at hyj
      exact (hIgood (by
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hyj.1, by linarith [hyj.2]⟩)).2
    · simp only [lo_g, hi_g, ↓reduceIte] at hyj
      exact (hIgood (by simp only [↓reduceIte]; exact ⟨by linarith [hyj.1], hyj.2⟩)).2
  have hbad_disj : Disjoint (Box.Ioo (mkBox2i i lo_out hi_out lo_b hi_b h_out hbad_lt)) U := by
    refine Set.disjoint_left.mpr fun z hz hzU ↦ ?_
    obtain ⟨hzi, hzj⟩ := mkBox2i_mem_Ioo.mp hz
    obtain ⟨Q, hQS, hzQ⟩ := Set.mem_iUnion₂.mp hzU
    have hqi := mem_boxIcc_iff.mp hzQ i; have hqj := mem_boxIcc_iff.mp hzQ j
    have hQsub : Box.Ioo (mkBox2i i lo_out hi_out lo_b hi_b h_out hbad_lt) ⊆ U := by
      have hlo_i : Q.lower i ≤ lo_out := by
        by_contra hlt; push Not at hlt; exact (hnoX Q hQS).1 ⟨hlt, by linarith [hzi.2, hqi.1]⟩
      have hhi_i : hi_out ≤ Q.upper i := by
        by_contra hlt; push Not at hlt; exact (hnoX Q hQS).2 ⟨by linarith [hzi.1, hqi.2], hlt⟩
      have hlo_j : Q.lower j ≤ lo_b := by
        by_contra hlt; push Not at hlt
        cases sGood
        · simp only [lo_b, hi_b, Bool.false_eq_true, ↓reduceIte] at hlt hzj
          exact (hnoY Q hQS).1.1 ⟨hlt, by linarith [hzj.2, hqj.1]⟩
        · simp only [lo_b, hi_b, ↓reduceIte] at hlt hzj
          exact (hnoY Q hQS).1.2 ⟨hlt, by linarith [hzj.2, hqj.1]⟩
      have hhi_j : hi_b ≤ Q.upper j := by
        by_contra hlt; push Not at hlt
        cases sGood
        · simp only [lo_b, hi_b, Bool.false_eq_true, ↓reduceIte] at hlt hzj
          exact (hnoY Q hQS).2.1 ⟨by linarith [hzj.1, hqj.2], hlt⟩
        · simp only [lo_b, hi_b, ↓reduceIte] at hlt hzj
          exact (hnoY Q hQS).2.2 ⟨by linarith [hzj.1, hqj.2], hlt⟩
      intro y hy; obtain ⟨hyi, hyj⟩ := mkBox2i_mem_Ioo.mp hy
      exact Set.mem_biUnion hQS (mem_boxIcc_iff.mpr fun k ↦ by
        fin_cases i <;> fin_cases k <;>
          first | exact ⟨hlo_i.trans hyi.1.le, hyi.2.le.trans hhi_i⟩ |
            exact ⟨hlo_j.trans hyj.1.le, hyj.2.le.trans hhi_j⟩)
    have hW_sub : Box.Ioo (mkBox2i j (tstar - ε) (tstar + ε) lo_out hi_out
        (by linarith) h_out) ⊆ interior U := by
      have hswap_box : ∀ (a b : ℝ) (hab : a < b),
          Box.Ioo (mkBox2i j a b lo_out hi_out hab h_out) =
          Box.Ioo (mkBox2i i lo_out hi_out a b h_out hab) := fun a b hab ↦ by
        ext y; simp only [mkBox2i_mem_Ioo, j, other2]; fin_cases i <;> exact and_comm
      have hgood_U : Box.Ioo (mkBox2i i lo_out hi_out lo_g hi_g h_out hgood_lt) ⊆ U :=
        hgood_sub.trans ((connectedComponentIn_subset _ _).trans interior_subset)
      cases sGood
      · exact boxIoo_join_subset_interior hUcl j (c := tstar) (by linarith) (by linarith) h_out
          (by rw [hswap_box]; exact hQsub) (by rw [hswap_box]; exact hgood_U)
      · exact boxIoo_join_subset_interior hUcl j (c := tstar) (by linarith) (by linarith) h_out
          (by rw [hswap_box]; exact hgood_U) (by rw [hswap_box]; exact hQsub)
    let y_g := mkPt2 i mid ((lo_g + hi_g) / 2)
    have hyg_C : y_g ∈ C := hgood_sub (mkBox2i_mem_Ioo.mpr
      ⟨by simpa [y_g, mkPt2_self] using hmid,
       by dsimp only [y_g]; rw [mkPt2_other]; exact ⟨by linarith, by linarith⟩⟩)
    have hyg_W : y_g ∈ Box.Ioo (mkBox2i j (tstar - ε) (tstar + ε) lo_out hi_out
        (by linarith) h_out) := mkBox2i_mem_Ioo.mpr
      ⟨by dsimp only [y_g, j]; rw [mkPt2_other]
          cases sGood <;> simp [lo_g, hi_g] <;> constructor <;> linarith,
       by fin_cases i <;> simpa [j, other2, y_g, mkPt2, vec2] using hmid⟩
    have hW_C := (isConnected_boxIoo _).2.subset_connectedComponentIn hyg_W hW_sub
    rw [← connectedComponentIn_eq hyg_C] at hW_C
    exact htstar_nC (hW_C (mkBox2i_mem_Ioo.mpr
      ⟨by dsimp only [j]; rw [mkPt2_other]; exact ⟨by linarith, by linarith⟩,
       by fin_cases i <;> simpa [mkPt2, vec2, j, other2] using hmid⟩))
  exact hasConcaveCorner_of_strip i h_out hadj hε hε_lo hε_hi hgood_lt hbad_lt hBC
    hgood_sub hbad_disj

private lemma exists_two_boxes_covering_three_quads {T : Finset (Box (Fin 3))}
    {U : Set (Fin 2 → ℝ)} (hTU : (⋃ Q ∈ T, Box.Icc (Q.face 2)) = U)
    {x : Fin 2 → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : a₀ < x 0) (hb₀ : x 0 < b₀) (ha₁ : a₁ < x 1) (hb₁ : x 1 < b₁) {s₀ s₁ : Bool}
    (hdisj : Disjoint (Box.Ioo (quadBox x a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ s₀ s₁)) U)
    (h3 : ∀ t₀ t₁ : Bool, (t₀, t₁) ≠ (s₀, s₁) →
      Box.Ioo (quadBox x a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ t₀ t₁) ⊆ U) :
    ∃ Q₁ ∈ T, ∃ Q₂ ∈ T, Q₁ ≠ Q₂ ∧ x ∈ Box.Icc (Q₁.face 2) ∧ x ∈ Box.Icc (Q₂.face 2) := by
  classical
  obtain ⟨ε₀, hε₀, hfar⟩ := exists_box_avoid_radius (T.image fun Q ↦ Q.face 2) x
  let ε : ℝ := min ε₀ (min (min (x 0 - a₀) (b₀ - x 0)) (min (x 1 - a₁) (b₁ - x 1)) / 2)
  have hε : 0 < ε := lt_min hε₀ (by
    have := lt_min (lt_min (sub_pos.mpr ha₀) (sub_pos.mpr hb₀))
      (lt_min (sub_pos.mpr ha₁) (sub_pos.mpr hb₁)); linarith)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεq : ε ≤ min (min (x 0 - a₀) (b₀ - x 0)) (min (x 1 - a₁) (b₁ - x 1)) / 2 := min_le_right _ _
  let pt : Bool → Bool → Fin 2 → ℝ := fun t₀ t₁ k ↦
    if k = 0 then x 0 + (if t₀ then ε else -ε) else x 1 + (if t₁ then ε else -ε)
  have hpt_mem : ∀ t₀ t₁ : Bool,
      pt t₀ t₁ ∈ Box.Ioo (quadBox x a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ t₀ t₁) := fun t₀ t₁ ↦
    mem_boxIoo_iff.mpr fun k ↦ by
      have h0 := min_le_left (min (x 0 - a₀) (b₀ - x 0)) (min (x 1 - a₁) (b₁ - x 1))
      have h1 := min_le_right (min (x 0 - a₀) (b₀ - x 0)) (min (x 1 - a₁) (b₁ - x 1))
      fin_cases k
      · have := min_le_left (x 0 - a₀) (b₀ - x 0); have := min_le_right (x 0 - a₀) (b₀ - x 0)
        cases t₀ <;> simp [pt, quadBox] <;> constructor <;> linarith
      · have := min_le_left (x 1 - a₁) (b₁ - x 1); have := min_le_right (x 1 - a₁) (b₁ - x 1)
        cases t₁ <;> simp [pt, quadBox] <;> constructor <;> linarith
  have hclose : ∀ t₀ t₁ k, |pt t₀ t₁ k - x k| ≤ ε₀ := fun t₀ t₁ k ↦ by
    fin_cases k <;> [cases t₀; cases t₁] <;> simp [pt, abs_of_pos hε, hεle]
  have hp1U : pt (!s₀) s₁ ∈ U := h3 (!s₀) s₁ (by cases s₀ <;> simp) (hpt_mem (!s₀) s₁)
  have hp2U : pt s₀ (!s₁) ∈ U := h3 s₀ (!s₁) (by cases s₁ <;> simp) (hpt_mem s₀ (!s₁))
  rw [← hTU] at hp1U hp2U
  obtain ⟨Q₁, hQ₁T, hp1Q₁⟩ := Set.mem_iUnion₂.mp hp1U
  obtain ⟨Q₂, hQ₂T, hp2Q₂⟩ := Set.mem_iUnion₂.mp hp2U
  have hxQ₁ : x ∈ Box.Icc (Q₁.face 2) := by
    by_contra hnot
    exact hfar _ (Finset.mem_image_of_mem _ hQ₁T) hnot (pt (!s₀) s₁) (hclose (!s₀) s₁) hp1Q₁
  have hxQ₂ : x ∈ Box.Icc (Q₂.face 2) := by
    by_contra hnot
    exact hfar _ (Finset.mem_image_of_mem _ hQ₂T) hnot (pt s₀ (!s₁)) (hclose s₀ (!s₁)) hp2Q₂
  refine ⟨Q₁, hQ₁T, Q₂, hQ₂T, fun hEq ↦ ?_, hxQ₁, hxQ₂⟩
  subst hEq
  have hp3Q : pt s₀ s₁ ∈ Box.Icc (Q₁.face 2) := mem_boxIcc_iff.mpr fun k ↦ by
    fin_cases k <;> [simpa [pt] using mem_boxIcc_iff.mp hp2Q₂ 0;
      simpa [pt] using mem_boxIcc_iff.mp hp1Q₁ 1]
  exact Set.disjoint_left.mp hdisj (hpt_mem s₀ s₁) (hTU ▸ Set.mem_biUnion hQ₁T hp3Q)

/-- In any minimal locally regulated partition `P` of a 3D box `R`, every maximal surface on any
level `d` is a 2-dimensional rectangle. -/
theorem isBox_of_isMaximalSurface3 {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    (hmin : IsMinimalLocallyRegulated R P) {d : ℝ} {M : Set (Fin 2 → ℝ)}
    (hM : IsMaximalSurface3 R P d M) :
    ∃ B : Box (Fin 2), M = Box.Icc B := by
  classical
  have hpart : IsLocallyRegulatedPartition R P := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  have hminpt := (isMinimalLocallyRegulated_def R P ▸ hmin).2
  obtain ⟨hlev, y₀, hy₀, rfl⟩ := (isMaximalSurface3_iff_connectedComponent R P d M).mp hM
  obtain ⟨hdlo, hdhi, _⟩ := isLevel3_def R P d ▸ hlev
  let S : Finset (Box (Fin 2)) := (levelBelow3 P d).image fun Q ↦ Q.face 2
  have hSU : (⋃ B ∈ S, Box.Icc B) = levelUnion3 P d := by rw [levelUnion3_def]; ext y; simp [S]
  rw [← hSU] at hy₀ ⊢
  rcases finite_box_union_rect_or_concave hy₀ with hbox |
    ⟨x₂, a₀, b₀, a₁, b₁, ha₀, hb₀, ha₁, hb₁, s₀, s₁, hdisj, h3⟩
  · exact hbox
  · exfalso
    rw [hSU] at hdisj
    have h3U : ∀ t₀ t₁ : Bool, (t₀, t₁) ≠ (s₀, s₁) →
        Box.Ioo (quadBox x₂ a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ t₀ t₁) ⊆ levelUnion3 P d := fun t₀ t₁ hne ↦
      hSU ▸ (h3 t₀ t₁ hne).trans ((connectedComponentIn_subset _ _).trans interior_subset)
    have hsubR : levelUnion3 P d ⊆ Box.Icc (R.face 2) := Set.iUnion₂_subset fun Q hQ ↦
      Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelow3_iff.mp hQ).1) 2)
    have hx₂R : x₂ ∈ Box.Ioo (R.face 2) := by
      have hqs : ∀ t₀ t₁ : Bool, (t₀, t₁) ≠ (s₀, s₁) →
          ∃ z, z ∈ Box.Ioo (quadBox x₂ a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ t₀ t₁) ∧
            z ∈ Box.Icc (R.face 2) := fun t₀ t₁ hne ↦ by
        obtain ⟨z, hz⟩ := (isConnected_boxIoo (quadBox x₂ a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ t₀ t₁)).1
        exact ⟨z, hz, hsubR (h3U t₀ t₁ hne hz)⟩
      obtain ⟨z₁, hz₁, hz₁R⟩ := hqs (!s₀) s₁ (by cases s₀ <;> simp)
      obtain ⟨z₂, hz₂, hz₂R⟩ := hqs s₀ (!s₁) (by cases s₁ <;> simp)
      refine mem_boxIoo_iff.mpr fun k ↦ match k with
      | 0 => by
        have h1 := mem_boxIoo_iff.mp hz₁ 0; have h2 := mem_boxIoo_iff.mp hz₂ 0
        have r1 := mem_boxIcc_iff.mp hz₁R 0; have r2 := mem_boxIcc_iff.mp hz₂R 0
        cases s₀ <;> simp [quadBox] at h1 h2 <;> constructor <;> linarith
      | 1 => by
        have h1 := mem_boxIoo_iff.mp hz₁ 1; have h2 := mem_boxIoo_iff.mp hz₂ 1
        have r1 := mem_boxIcc_iff.mp hz₁R 1; have r2 := mem_boxIcc_iff.mp hz₂R 1
        cases s₁ <;> simp [quadBox] at h1 h2 <;> constructor <;> linarith
    let x : Fin 3 → ℝ := Fin.snoc x₂ d
    have hxR : x ∈ Box.Ioo R := snoc_mem_boxIoo_iff.mpr ⟨hx₂R, hdlo, hdhi⟩
    obtain ⟨B₁, hB₁, B₂, hB₂, hBne, hxB₁, hxB₂⟩ := exists_two_boxes_covering_three_quads rfl
      ha₀ hb₀ ha₁ hb₁ hdisj h3U
    obtain ⟨A₁, hA₁, A₂, hA₂, hAne, hxA₁, hxA₂⟩ := exists_two_boxes_covering_three_quads
      (levelUnion3_eq_levelAbove3 hpart ⟨hdlo, hdhi⟩) ha₀ hb₀ ha₁ hb₁ hdisj h3U
    obtain ⟨ε₀, hε₀, hfar⟩ := exists_box_avoid_radius P x
    have hr0 := mem_boxIoo_iff.mp hx₂R 0; have hr1 := mem_boxIoo_iff.mp hx₂R 1
    rw [box_face2_lower, box_face2_upper] at hr0 hr1
    let G : Finset ℝ := {ε₀, x₂ 0 - a₀, b₀ - x₂ 0, x₂ 1 - a₁, b₁ - x₂ 1,
      x₂ 0 - R.lower 0, R.upper 0 - x₂ 0, x₂ 1 - R.lower 1, R.upper 1 - x₂ 1}
    obtain ⟨δ, hδpos, hgap⟩ := exists_gap_gt G 0
    have hδle : δ ≤ ε₀ := by linarith [hgap ε₀ (by simp [G]) hε₀]
    let y : Fin 2 → ℝ := fun k ↦
      if k = 0 then x₂ 0 + (if s₀ then δ else -δ) else x₂ 1 + (if s₁ then δ else -δ)
    have hyR : (Fin.snoc y d : Fin 3 → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff.mpr
      ⟨mem_boxIcc_iff.mpr fun k ↦ by
        rw [box_face2_lower, box_face2_upper]
        fin_cases k
        · have := hgap (x₂ 0 - R.lower 0) (by simp [G]) (sub_pos.mpr hr0.1)
          have := hgap (R.upper 0 - x₂ 0) (by simp [G]) (sub_pos.mpr hr0.2)
          cases s₀ <;> simp [y] <;> constructor <;> linarith
        · have := hgap (x₂ 1 - R.lower 1) (by simp [G]) (sub_pos.mpr hr1.1)
          have := hgap (R.upper 1 - x₂ 1) (by simp [G]) (sub_pos.mpr hr1.2)
          cases s₁ <;> simp [y] <;> constructor <;> linarith,
       hdlo.le, hdhi.le⟩
    rw [← hpart.isCover.biUnion_Icc] at hyR
    obtain ⟨K, hKP, hyK⟩ := Set.mem_iUnion₂.mp hyR
    have hxK : x ∈ Box.Icc K := by
      by_contra hnot
      refine hfar K hKP hnot (Fin.snoc y d) (fun i ↦ match i with
        | 0 => by dsimp only [x]; rw [snoc_0, snoc_0]; cases s₀ <;> simp [y, abs_of_pos hδpos, hδle]
        | 1 => by dsimp only [x]; rw [snoc_1, snoc_1]; cases s₁ <;> simp [y, abs_of_pos hδpos, hδle]
        | 2 => by dsimp only [x]; rw [snoc_2, snoc_2]; simp [hε₀.le]) hyK
    have hyQuad : y ∈ Box.Ioo (quadBox x₂ a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ s₀ s₁) :=
      mem_boxIoo_iff.mpr fun k ↦ by
        fin_cases k
        · have := hgap (x₂ 0 - a₀) (by simp [G]) (sub_pos.mpr ha₀)
          have := hgap (b₀ - x₂ 0) (by simp [G]) (sub_pos.mpr hb₀)
          cases s₀ <;> simp [y, quadBox] <;> constructor <;> linarith
        · have := hgap (x₂ 1 - a₁) (by simp [G]) (sub_pos.mpr ha₁)
          have := hgap (b₁ - x₂ 1) (by simp [G]) (sub_pos.mpr hb₁)
          cases s₁ <;> simp [y, quadBox] <;> constructor <;> linarith
    have hKnb : K ∉ levelBelow3 P d := fun hKb ↦
      Set.disjoint_left.mp hdisj hyQuad (Set.mem_biUnion hKb (snoc_mem_boxIcc_iff.mp hyK).1)
    have hKna : K ∉ levelAbove3 P d := fun hKa ↦
      Set.disjoint_left.mp hdisj hyQuad
        (levelUnion3_eq_levelAbove3 hpart ⟨hdlo, hdhi⟩ ▸
          Set.mem_biUnion hKa (snoc_mem_boxIcc_iff.mp hyK).1)
    have hBA : ∀ B A : Box (Fin 3), B ∈ levelBelow3 P d → A ∈ levelAbove3 P d → B ≠ A := by
      intro B A hB hA hEq; subst hEq
      linarith [(mem_levelBelow3_iff.mp hB).2, (mem_levelAbove3_iff.mp hA).2, B.lower_lt_upper 2]
    let F : Finset (Box (Fin 3)) := {B₁, B₂, A₁, A₂, K}
    have hFcard : F.card = 5 := by
      have h13 := hBA _ _ hB₁ hA₁; have h14 := hBA _ _ hB₁ hA₂
      have h23 := hBA _ _ hB₂ hA₁; have h24 := hBA _ _ hB₂ hA₂
      have h15 : B₁ ≠ K := fun h ↦ hKnb (h ▸ hB₁); have h25 : B₂ ≠ K := fun h ↦ hKnb (h ▸ hB₂)
      have h35 : A₁ ≠ K := fun h ↦ hKna (h ▸ hA₁); have h45 : A₂ ≠ K := fun h ↦ hKna (h ▸ hA₂)
      simp [F, hBne, hAne, h13, h14, h23, h24, h15, h25, h35, h45]
    have hFsub : F ⊆ P.filter fun Q ↦ x ∈ Box.Icc Q := by
      intro Q hQ; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hQ
      refine Finset.mem_filter.mpr ?_
      rcases hQ with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(mem_levelBelow3_iff.mp hB₁).1, snoc_mem_boxIcc_iff.mpr
          ⟨hxB₁, (mem_levelBelow3_iff.mp hB₁).2 ▸ (Q.lower_lt_upper 2).le,
            (mem_levelBelow3_iff.mp hB₁).2.ge⟩⟩
      · exact ⟨(mem_levelBelow3_iff.mp hB₂).1, snoc_mem_boxIcc_iff.mpr
          ⟨hxB₂, (mem_levelBelow3_iff.mp hB₂).2 ▸ (Q.lower_lt_upper 2).le,
            (mem_levelBelow3_iff.mp hB₂).2.ge⟩⟩
      · exact ⟨(mem_levelAbove3_iff.mp hA₁).1, snoc_mem_boxIcc_iff.mpr
          ⟨hxA₁, (mem_levelAbove3_iff.mp hA₁).2.le,
            (mem_levelAbove3_iff.mp hA₁).2 ▸ (Q.lower_lt_upper 2).le⟩⟩
      · exact ⟨(mem_levelAbove3_iff.mp hA₂).1, snoc_mem_boxIcc_iff.mpr
          ⟨hxA₂, (mem_levelAbove3_iff.mp hA₂).2.le,
            (mem_levelAbove3_iff.mp hA₂).2 ▸ (Q.lower_lt_upper 2).le⟩⟩
      · exact ⟨hKP, hxK⟩
    have h5le : 5 ≤ partitionNum (P : Set (Box (Fin 3))) x := by
      rw [partitionNum_finset]; simpa [hFcard] using Finset.card_le_card hFsub
    have hle4 : partitionNum (P : Set (Box (Fin 3))) x ≤ 4 := by
      rw [hminpt x hxR]; have := boundaryRank_le (P : Set (Box (Fin 3))) x; omega
    omega

end MaximalSurfacesAreBoxes

/-! ### 3. Virtual Maximal Surfaces -/

section VirtualMaximalSurfaces

/-- A 2D rectangle `M` is a virtual maximal surface from `d₁` to `d₂` for `P` in `R` if
$R.\mathrm{lower}_2 \le d_1 < d_2 \le R.\mathrm{upper}_2$,
$M \subseteq \pi_{1,2}(R)$, and
$\partial M \times [d_1, d_2] \subseteq \bigcup_{Q \in P} \partial Q$. -/
def IsVirtualMaximalSurface3 (R : Box (Fin 3)) (P : Finset (Box (Fin 3)))
    (d₁ d₂ : ℝ) (M : Box (Fin 2)) : Prop :=
  R.lower 2 ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ R.upper 2 ∧
    Box.Icc M ⊆ Box.Icc (R.face 2) ∧
    ∀ y ∈ frontier (Box.Icc M), ∀ z ∈ Set.Icc d₁ d₂,
      (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsVirtualMaximalSurface3`. -/
lemma isVirtualMaximalSurface3_def (R : Box (Fin 3)) (P : Finset (Box (Fin 3)))
    (d₁ d₂ : ℝ) (M : Box (Fin 2)) :
    IsVirtualMaximalSurface3 R P d₁ d₂ M =
      (R.lower 2 ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ R.upper 2 ∧
        Box.Icc M ⊆ Box.Icc (R.face 2) ∧
        ∀ y ∈ frontier (Box.Icc M), ∀ z ∈ Set.Icc d₁ d₂,
          (Fin.snoc y z : Fin 3 → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)) := by rfl

private lemma biUnion_subboxes_eq_maximalSurface {R : Box (Fin 3)} {P : Finset (Box (Fin 3))}
    {d : ℝ} {B : Box (Fin 2)} (hM : IsMaximalSurface3 R P d (Box.Icc B))
    {T TM : Finset (Box (Fin 3))}
    (hTU : (⋃ Q ∈ T, Box.Icc (Q.face 2)) = levelUnion3 P d)
    (hTM : ∀ Q, Q ∈ TM ↔ Q ∈ T ∧ Box.Icc (Q.face 2) ⊆ Box.Icc B) :
    (⋃ Q ∈ TM, Box.Icc (Q.face 2)) = Box.Icc B := by
  classical
  apply Set.Subset.antisymm (Set.iUnion₂_subset fun Q hQ ↦ (hTM Q).mp hQ |>.2)
  have hcl : IsClosed (⋃ Q ∈ TM, Box.Icc (Q.face 2)) :=
    TM.finite_toSet.isClosed_biUnion fun Q _ ↦ (Box.isCompact_Icc (Q.face 2)).isClosed
  rw [← closure_boxIoo B]
  refine hcl.closure_subset_iff.mpr fun y hy ↦ ?_
  by_contra hnot
  obtain ⟨Bv, hyBv, hBvsub⟩ :=
    exists_boxIoo_subset_of_isOpen ((isOpen_boxIoo B).sdiff hcl) ⟨hy, hnot⟩
  have hBvS : Box.Ioo Bv ⊆ ⋃ B' ∈ T.image (fun Q : Box (Fin 3) ↦ Q.face 2), Box.Icc B' :=
    fun z hz ↦ by
      have hzU : z ∈ ⋃ Q ∈ T, Box.Icc (Q.face 2) :=
        hTU.symm ▸ (isMaximalSurface3_def R P d _ ▸ hM).2.1 (Box.Ioo_subset_Icc B (hBvsub hz).1)
      obtain ⟨Q, hQT, hzQ⟩ := Set.mem_iUnion₂.mp hzU
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ hQT) hzQ
  obtain ⟨B', hB'im, w, hwBv, hwB'⟩ := open_box_meets_some_open_box hBvS
  obtain ⟨Q, hQT, rfl⟩ := Finset.mem_image.mp hB'im
  have hQint : Box.Ioo (Q.face 2) ⊆ interior (levelUnion3 P d) :=
    interior_maximal (fun z hz ↦ hTU ▸ Set.mem_biUnion hQT (Box.Ioo_subset_Icc _ hz))
      (isOpen_boxIoo _)
  obtain ⟨_, y₀, _, hBeq⟩ := (isMaximalSurface3_iff_connectedComponent R P d (Box.Icc B)).mp hM
  have hBint : Box.Ioo B = connectedComponentIn (interior (levelUnion3 P d)) y₀ := by
    rw [← interior_boxIcc, hBeq]
    exact interior_closure_connectedComponentIn_eq (isClosed_levelUnion3 P d) y₀
  have hQsubC : Box.Ioo (Q.face 2) ⊆ Box.Ioo B := by
    rw [hBint, connectedComponentIn_eq (hBint ▸ (hBvsub hwBv).1)]
    exact (isConnected_boxIoo (Q.face 2)).2.subset_connectedComponentIn hwB' hQint
  have hQIcc : Box.Icc (Q.face 2) ⊆ Box.Icc B := by
    rw [← closure_boxIoo (Q.face 2), ← closure_boxIoo B]; exact closure_mono hQsubC
  exact (hBvsub hwBv).2 (Set.mem_biUnion ((hTM Q).mpr ⟨hQT, hQIcc⟩) (Box.Ioo_subset_Icc _ hwB'))

/-- Every maximal surface `Box.Icc M` on level `d` of a minimal locally regulated partition `P` of
`R` is a virtual maximal surface from some `d₁ < d` to some `d₂ > d`. -/
theorem exists_isVirtualMaximalSurface3_of_isMaximalSurface3 {R : Box (Fin 3)}
    {P : Finset (Box (Fin 3))} (hmin : IsMinimalLocallyRegulated R P) {d : ℝ} {M : Box (Fin 2)}
    (hM : IsMaximalSurface3 R P d (Box.Icc M)) :
    ∃ d₁ d₂ : ℝ, R.lower 2 ≤ d₁ ∧ d₁ < d ∧ d < d₂ ∧ d₂ ≤ R.upper 2 ∧
      IsVirtualMaximalSurface3 R P d₁ d₂ M := by
  classical
  have hpart : IsLocallyRegulatedPartition R P := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  obtain ⟨hdlo, hdhi, _⟩ := isLevel3_def R P d ▸ (isMaximalSurface3_def R P d _ ▸ hM).1
  let Pb := (levelBelow3 P d).filter fun Q ↦ Box.Icc (Q.face 2) ⊆ Box.Icc M
  let Pa := (levelAbove3 P d).filter fun Q ↦ Box.Icc (Q.face 2) ⊆ Box.Icc M
  have hPb_eq : (⋃ Q ∈ Pb, Box.Icc (Q.face 2)) = Box.Icc M :=
    biUnion_subboxes_eq_maximalSurface hM rfl fun Q ↦ Finset.mem_filter
  have hPa_eq : (⋃ Q ∈ Pa, Box.Icc (Q.face 2)) = Box.Icc M :=
    biUnion_subboxes_eq_maximalSurface hM (levelUnion3_eq_levelAbove3 hpart ⟨hdlo, hdhi⟩)
      fun Q ↦ Finset.mem_filter
  have hPb_ne : Pb.Nonempty :=
    let ⟨Q, hQ, _⟩ := Set.mem_iUnion₂.mp (hPb_eq.symm ▸ Box.lower_mem_Icc M); ⟨Q, hQ⟩
  have hPa_ne : Pa.Nonempty :=
    let ⟨Q, hQ, _⟩ := Set.mem_iUnion₂.mp (hPa_eq.symm ▸ Box.lower_mem_Icc M); ⟨Q, hQ⟩
  let fLo : Box (Fin 3) → ℝ := fun Q ↦ Q.lower 2
  let fUp : Box (Fin 3) → ℝ := fun Q ↦ Q.upper 2
  let d₁ : ℝ := (Pb.image fLo).max' (hPb_ne.image fLo)
  let d₂ : ℝ := (Pa.image fUp).min' (hPa_ne.image fUp)
  have hd₁_ge : R.lower 2 ≤ d₁ := by
    obtain ⟨Q, hQ⟩ := hPb_ne
    exact ((Box.le_iff_bounds.mp (hpart.isCover.le_of_mem
      (mem_levelBelow3_iff.mp (Finset.mem_filter.mp hQ).1).1)).1 2).trans
      (Finset.le_max' (Pb.image fLo) (fLo Q) (Finset.mem_image_of_mem fLo hQ))
  have hd₁_lt : d₁ < d := by
    obtain ⟨Q, hQ, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem (Pb.image fLo) (hPb_ne.image fLo))
    have hQup := (mem_levelBelow3_iff.mp (Finset.mem_filter.mp hQ).1).2
    have : fLo Q = d₁ := hEq
    dsimp only [fLo] at this; linarith [Q.lower_lt_upper 2]
  have hd₂_gt : d < d₂ := by
    obtain ⟨Q, hQ, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem (Pa.image fUp) (hPa_ne.image fUp))
    have hQlo := (mem_levelAbove3_iff.mp (Finset.mem_filter.mp hQ).1).2
    have : fUp Q = d₂ := hEq
    dsimp only [fUp] at this; linarith [Q.lower_lt_upper 2]
  have hd₂_le : d₂ ≤ R.upper 2 := by
    obtain ⟨Q, hQ⟩ := hPa_ne
    exact (Finset.min'_le (Pa.image fUp) (fUp Q) (Finset.mem_image_of_mem fUp hQ)).trans
      ((Box.le_iff_bounds.mp (hpart.isCover.le_of_mem
        (mem_levelAbove3_iff.mp (Finset.mem_filter.mp hQ).1).1)).2 2)
  have hMsubR : Box.Icc M ⊆ Box.Icc (R.face 2) :=
    (isMaximalSurface3_def R P d _ ▸ hM).2.1.trans (Set.iUnion₂_subset fun Q hQ ↦
      Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelow3_iff.mp hQ).1) 2))
  refine ⟨d₁, d₂, hd₁_ge, hd₁_lt, hd₂_gt, hd₂_le, hd₁_ge, hd₁_lt.trans hd₂_gt, hd₂_le, hMsubR, ?_⟩
  intro y hy z hz
  have hyM : y ∈ Box.Icc M := (frontier_boxIcc M ▸ hy).1
  have hynIoo : y ∉ Box.Ioo M := (frontier_boxIcc M ▸ hy).2
  by_cases hzd : z ≤ d
  · obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.mp (hPb_eq.symm ▸ hyM)
    obtain ⟨hQb, hQM⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hQP, hQup⟩ := mem_levelBelow3_iff.mp hQb
    refine Set.mem_biUnion hQP (frontier_boxIcc Q ▸ ⟨snoc_mem_boxIcc_iff.mpr
      ⟨hyQ, (Finset.le_max' (Pb.image fLo) (fLo Q) (Finset.mem_image_of_mem fLo hQ)).trans hz.1,
        hQup.symm ▸ hzd⟩,
      fun hIoo ↦ hynIoo (boxIoo_mono hQM (snoc_mem_boxIoo_iff.mp hIoo).1)⟩)
  · push Not at hzd
    obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.mp (hPa_eq.symm ▸ hyM)
    obtain ⟨hQa, hQM⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hQP, hQlo⟩ := mem_levelAbove3_iff.mp hQa
    refine Set.mem_biUnion hQP (frontier_boxIcc Q ▸ ⟨snoc_mem_boxIcc_iff.mpr
      ⟨hyQ, hQlo.symm ▸ hzd.le,
        hz.2.trans (Finset.min'_le (Pa.image fUp) (fUp Q) (Finset.mem_image_of_mem fUp hQ))⟩,
      fun hIoo ↦ hynIoo (boxIoo_mono hQM (snoc_mem_boxIoo_iff.mp hIoo).1)⟩)

end VirtualMaximalSurfaces

end Papers.arxiv_2603_04693

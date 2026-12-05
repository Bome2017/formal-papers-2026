module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.MinimalTree
public import Papers.arxiv_2603_04693.MinimalRn

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Maximal Surfaces and Virtual Maximal Surfaces in Higher Dimensions

This module formalizes the higher-dimensional maximal-surface definitions, the rectangular
polyhedron lemma, and the higher-dimensional rectangle theorem for
maximal surfaces from Section 9 of Su Gao and
Steve Jackson, *On regulated partitions* (`arXiv:2603.04693v1`), proved under standard Lean axioms.

Because the literal global statement of `\label{thm:maxsurface0}` fails for unbounded maximal
surfaces (e.g., $\mathbb{R}^{n-1}$ in `evenCoordMinimalPartition n`), we prove:
1. A counterexample disproving the literal global statement (`not_thm_maxsurface0_global_literal`).
2. The sharp local box repair (`isBox_of_isMaximalSurfaceN`).
3. The sharp global bounded repair (`isBox_of_isGlobalMaximalSurfaceN_bounded`).

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 9 (`\label{sec:9}`, lines 2368–2440): definitions extending `\label{def:maximalsurface}`
  and `\label{def:vms}`, and `\label{thm:maxsurface0}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

/-! ### 1. General-Dimension Levels, Maximal Surfaces, and Virtual Maximal Surfaces -/

section HigherDimDefinitions

variable {m : ℕ}

/-- `d` is an interior level of a finite `(m + 1)`-dimensional box family `P` in `R` with respect
to the last coordinate $\pi_{m+1}$. -/
def IsLevelN (R : Box (Fin (m + 1))) (P : Finset (Box (Fin (m + 1)))) (d : ℝ) : Prop :=
  R.lower (Fin.last m) < d ∧ d < R.upper (Fin.last m) ∧ ∃ Q ∈ P, Q.upper (Fin.last m) = d

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsLevelN`. -/
lemma isLevelN_def (R : Box (Fin (m + 1))) (P : Finset (Box (Fin (m + 1)))) (d : ℝ) :
    IsLevelN R P d = (R.lower (Fin.last m) < d ∧ d < R.upper (Fin.last m) ∧
      ∃ Q ∈ P, Q.upper (Fin.last m) = d) := by rfl

/-- The subcollection $\mathcal{P}_{d,-}$ of boxes in `P` with upper last coordinate `d`. -/
noncomputable def levelBelowN (P : Finset (Box (Fin (m + 1)))) (d : ℝ) :
    Finset (Box (Fin (m + 1))) :=
  by classical exact P.filter fun Q ↦ Q.upper (Fin.last m) = d

/-- Definitional unfolding of `Papers.arxiv_2603_04693.levelBelowN`. -/
lemma levelBelowN_def (P : Finset (Box (Fin (m + 1)))) (d : ℝ) :
    levelBelowN P d = (by classical exact P.filter fun Q ↦ Q.upper (Fin.last m) = d) := by rfl

/-- Membership characterization for `Papers.arxiv_2603_04693.levelBelowN`. -/
@[simp] lemma mem_levelBelowN_iff {P : Finset (Box (Fin (m + 1)))} {d : ℝ} {Q : Box (Fin (m + 1))} :
    Q ∈ levelBelowN P d ↔ Q ∈ P ∧ Q.upper (Fin.last m) = d := by
  classical simp [levelBelowN_def]

/-- The subcollection $\mathcal{P}_{d,+}$ of boxes in `P` with lower last coordinate `d`. -/
noncomputable def levelAboveN (P : Finset (Box (Fin (m + 1)))) (d : ℝ) :
    Finset (Box (Fin (m + 1))) :=
  by classical exact P.filter fun Q ↦ Q.lower (Fin.last m) = d

/-- Definitional unfolding of `Papers.arxiv_2603_04693.levelAboveN`. -/
lemma levelAboveN_def (P : Finset (Box (Fin (m + 1)))) (d : ℝ) :
    levelAboveN P d = (by classical exact P.filter fun Q ↦ Q.lower (Fin.last m) = d) := by rfl

/-- Membership characterization for `Papers.arxiv_2603_04693.levelAboveN`. -/
@[simp] lemma mem_levelAboveN_iff {P : Finset (Box (Fin (m + 1)))} {d : ℝ} {Q : Box (Fin (m + 1))} :
    Q ∈ levelAboveN P d ↔ Q ∈ P ∧ Q.lower (Fin.last m) = d := by
  classical simp [levelAboveN_def]

/-- The projected union $\bigcup_{Q \in \mathcal{P}_{d,-}} \pi_{1,\dots,m}(Q)$ at level `d`. -/
def levelUnionN (P : Finset (Box (Fin (m + 1)))) (d : ℝ) : Set (Fin m → ℝ) :=
  ⋃ Q ∈ levelBelowN P d, Box.Icc (Q.face (Fin.last m))

/-- Definitional unfolding of `Papers.arxiv_2603_04693.levelUnionN`. -/
lemma levelUnionN_def (P : Finset (Box (Fin (m + 1)))) (d : ℝ) :
    levelUnionN P d = ⋃ Q ∈ levelBelowN P d, Box.Icc (Q.face (Fin.last m)) := by rfl

/-- `M ⊆ ℝ^m` is a maximal surface on level `d` of a locally regulated partition `P` of `R`. -/
def IsMaximalSurfaceN (R : Box (Fin (m + 1))) (P : Finset (Box (Fin (m + 1)))) (d : ℝ)
    (M : Set (Fin m → ℝ)) : Prop :=
  IsLevelN R P d ∧ M ⊆ levelUnionN P d ∧ M = closure (interior M) ∧ IsConnected (interior M) ∧
    ∀ M' : Set (Fin m → ℝ), M' ⊆ levelUnionN P d → M' = closure (interior M') →
      IsConnected (interior M') → M ⊆ M' → M' = M

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsMaximalSurfaceN`. -/
lemma isMaximalSurfaceN_def (R : Box (Fin (m + 1))) (P : Finset (Box (Fin (m + 1)))) (d : ℝ)
    (M : Set (Fin m → ℝ)) :
    IsMaximalSurfaceN R P d M =
      (IsLevelN R P d ∧ M ⊆ levelUnionN P d ∧ M = closure (interior M) ∧
        IsConnected (interior M) ∧ ∀ M' : Set (Fin m → ℝ), M' ⊆ levelUnionN P d →
          M' = closure (interior M') → IsConnected (interior M') → M ⊆ M' → M' = M) := by rfl

/-- An `m`-dimensional rectangle `M` is a virtual maximal surface from `d₁` to `d₂` for `P` in `R`
if $R.\mathrm{lower}_{m+1} \le d_1 < d_2 \le R.\mathrm{upper}_{m+1}$,
$M \subseteq \pi_{1,\dots,m}(R)$, and
$\partial M \times [d_1, d_2] \subseteq \bigcup_{Q \in P} \partial Q$. -/
def IsVirtualMaximalSurfaceN (R : Box (Fin (m + 1))) (P : Finset (Box (Fin (m + 1))))
    (d₁ d₂ : ℝ) (M : Box (Fin m)) : Prop :=
  R.lower (Fin.last m) ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ R.upper (Fin.last m) ∧
    Box.Icc M ⊆ Box.Icc (R.face (Fin.last m)) ∧
    ∀ y ∈ frontier (Box.Icc M), ∀ z ∈ Set.Icc d₁ d₂,
      (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsVirtualMaximalSurfaceN`. -/
lemma isVirtualMaximalSurfaceN_def (R : Box (Fin (m + 1))) (P : Finset (Box (Fin (m + 1))))
    (d₁ d₂ : ℝ) (M : Box (Fin m)) :
    IsVirtualMaximalSurfaceN R P d₁ d₂ M =
      (R.lower (Fin.last m) ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ R.upper (Fin.last m) ∧
        Box.Icc M ⊆ Box.Icc (R.face (Fin.last m)) ∧ ∀ y ∈ frontier (Box.Icc M), ∀ z ∈ Set.Icc d₁ d₂,
          (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)) := by rfl

/-- `d` is a global level of a partition `P` of $\mathbb{R}^{m+1}$. -/
def IsGlobalLevelN (P : Set (Box (Fin (m + 1)))) (d : ℝ) : Prop :=
  ∃ Q ∈ P, Q.upper (Fin.last m) = d

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsGlobalLevelN`. -/
lemma isGlobalLevelN_def (P : Set (Box (Fin (m + 1)))) (d : ℝ) :
    IsGlobalLevelN P d = (∃ Q ∈ P, Q.upper (Fin.last m) = d) := by rfl

/-- The global projected union $\bigcup_{Q \in \mathcal{P}_{d,-}} \pi_{1,\dots,m}(Q)$. -/
def globalLevelUnionN (P : Set (Box (Fin (m + 1)))) (d : ℝ) : Set (Fin m → ℝ) :=
  ⋃ Q ∈ {Q ∈ P | Q.upper (Fin.last m) = d}, Box.Icc (Q.face (Fin.last m))

/-- Definitional unfolding of `Papers.arxiv_2603_04693.globalLevelUnionN`. -/
lemma globalLevelUnionN_def (P : Set (Box (Fin (m + 1)))) (d : ℝ) :
    globalLevelUnionN P d =
      ⋃ Q ∈ {Q ∈ P | Q.upper (Fin.last m) = d}, Box.Icc (Q.face (Fin.last m)) := by rfl

/-- `M ⊆ ℝ^m` is a global maximal surface on level `d` of a partition `P` of $\mathbb{R}^{m+1}$. -/
def IsGlobalMaximalSurfaceN (P : Set (Box (Fin (m + 1)))) (d : ℝ) (M : Set (Fin m → ℝ)) : Prop :=
  IsGlobalLevelN P d ∧ M ⊆ globalLevelUnionN P d ∧ M = closure (interior M) ∧
    IsConnected (interior M) ∧ ∀ M' : Set (Fin m → ℝ), M' ⊆ globalLevelUnionN P d →
      M' = closure (interior M') → IsConnected (interior M') → M ⊆ M' → M' = M

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsGlobalMaximalSurfaceN`. -/
lemma isGlobalMaximalSurfaceN_def (P : Set (Box (Fin (m + 1)))) (d : ℝ) (M : Set (Fin m → ℝ)) :
    IsGlobalMaximalSurfaceN P d M =
      (IsGlobalLevelN P d ∧ M ⊆ globalLevelUnionN P d ∧ M = closure (interior M) ∧
        IsConnected (interior M) ∧ ∀ M' : Set (Fin m → ℝ), M' ⊆ globalLevelUnionN P d →
          M' = closure (interior M') → IsConnected (interior M') → M ⊆ M' → M' = M) := by rfl

lemma box_face_last_lower (Q : Box (Fin (m + 1))) (i : Fin m) :
    (Q.face (Fin.last m)).lower i = Q.lower i.castSucc := by
  change Q.lower ((Fin.last m).succAbove i) = Q.lower i.castSucc; rw [Fin.succAbove_last]

lemma box_face_last_upper (Q : Box (Fin (m + 1))) (i : Fin m) :
    (Q.face (Fin.last m)).upper i = Q.upper i.castSucc := by
  change Q.upper ((Fin.last m).succAbove i) = Q.upper i.castSucc; rw [Fin.succAbove_last]

lemma snoc_mem_boxIcc_iff_last {Q : Box (Fin (m + 1))} {y : Fin m → ℝ} {z : ℝ} :
    (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ Box.Icc Q ↔
      y ∈ Box.Icc (Q.face (Fin.last m)) ∧ Q.lower (Fin.last m) ≤ z ∧ z ≤ Q.upper (Fin.last m) := by
  simp only [mem_boxIcc_iff, box_face_last_lower, box_face_last_upper]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
    by simpa [Fin.snoc_last] using h (Fin.last m)⟩,
    fun ⟨hy, hz⟩ i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hz)
      (fun j ↦ by simpa [Fin.snoc_castSucc] using hy j) i⟩

lemma snoc_mem_boxIoo_iff_last {Q : Box (Fin (m + 1))} {y : Fin m → ℝ} {z : ℝ} :
    (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ Box.Ioo Q ↔
      y ∈ Box.Ioo (Q.face (Fin.last m)) ∧ Q.lower (Fin.last m) < z ∧ z < Q.upper (Fin.last m) := by
  simp only [mem_boxIoo_iff, box_face_last_lower, box_face_last_upper]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.snoc_castSucc] using h i.castSucc,
    by simpa [Fin.snoc_last] using h (Fin.last m)⟩,
    fun ⟨hy, hz⟩ i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hz)
      (fun j ↦ by simpa [Fin.snoc_castSucc] using hy j) i⟩

private lemma boxIoo_mono_hd {n : ℕ} {B₁ B₂ : Box (Fin n)} (h : Box.Icc B₁ ⊆ Box.Icc B₂) :
    Box.Ioo B₁ ⊆ Box.Ioo B₂ := by
  rw [← interior_boxIcc B₁, ← interior_boxIcc B₂]; exact interior_mono h

private lemma isOpen_boxIoo_hd {n : ℕ} (B : Box (Fin n)) : IsOpen (Box.Ioo B) := by
  rw [← interior_boxIcc B]; exact isOpen_interior

private lemma isConnected_boxIoo_hd {n : ℕ} (B : Box (Fin n)) : IsConnected (Box.Ioo B) :=
  ⟨exists_mem_boxIoo B, isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioo⟩

private lemma isClosed_levelUnionN (P : Finset (Box (Fin (m + 1)))) (d : ℝ) :
    IsClosed (levelUnionN P d) :=
  (levelBelowN P d).finite_toSet.isClosed_biUnion fun Q _ ↦
    (Box.isCompact_Icc (Q.face (Fin.last m))).isClosed

private lemma exists_gap_gt_hd (F : Finset ℝ) (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ F, a < t → a + ε < t := by
  classical
  let S := F.filter fun t ↦ a < t
  by_cases hS : S.Nonempty
  · have hmn : a < S.min' hS := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    exact ⟨(S.min' hS - a) / 2, by linarith, fun t ht hlt ↦ by
      linarith [Finset.min'_le S t (Finset.mem_filter.mpr ⟨ht, hlt⟩)]⟩
  · exact ⟨1, one_pos, fun t ht hlt ↦ absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩ hS⟩

private lemma exists_gap_lt_hd (F : Finset ℝ) (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ F, t < a → t < a - ε := by
  classical
  obtain ⟨ε, hε, hgap⟩ := exists_gap_gt_hd (F.image (-·)) (-a)
  exact ⟨ε, hε, fun t ht hlt ↦ by linarith [hgap (-t) (Finset.mem_image_of_mem _ ht) (by linarith)]⟩

private lemma exists_box_avoid_radius_hd {n : ℕ} (T : Finset (Box (Fin n))) (x : Fin n → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Q ∈ T, x ∉ Box.Icc Q →
      ∀ y : Fin n → ℝ, (∀ i, |y i - x i| ≤ ε) → y ∉ Box.Icc Q := by
  classical
  let G : Finset ℝ := T.biUnion fun Q ↦ Finset.univ.biUnion fun i : Fin n ↦
    {Q.lower i - x i, x i - Q.upper i}
  obtain ⟨ε, hε, hgap⟩ := exists_gap_gt_hd G 0
  refine ⟨ε, hε, fun Q hQT hnot y hy hyQ ↦ hnot (mem_boxIcc_iff.mpr fun i ↦ ?_)⟩
  have hyi := mem_boxIcc_iff.mp hyQ i; have habs := abs_le.mp (hy i)
  constructor <;>
  · by_contra hlt; push Not at hlt
    linarith [hgap _ (Finset.mem_biUnion.mpr ⟨Q, hQT, Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, by simp⟩⟩) (sub_pos.mpr hlt)]

private lemma exists_boxIoo_subset_of_isOpen_hd {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {y : Fin n → ℝ} (hy : y ∈ U) : ∃ B : Box (Fin n), y ∈ Box.Ioo B ∧ Box.Ioo B ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  refine ⟨⟨fun i ↦ y i - ε / 2, fun i ↦ y i + ε / 2, fun _ ↦ by linarith⟩,
    mem_boxIoo_iff.mpr fun _ ↦ by constructor <;> linarith, fun z hz ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i; have hzi := mem_boxIoo_iff.mp hz i; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma isOpen_connectedComponentIn_hd {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (y : Fin n → ℝ) : IsOpen (connectedComponentIn U y) := by
  rw [isOpen_iff_forall_mem_open]; intro z hz
  obtain ⟨B, hzB, hBU⟩ := exists_boxIoo_subset_of_isOpen_hd hU (connectedComponentIn_subset U y hz)
  exact ⟨Box.Ioo B, by rw [connectedComponentIn_eq hz]; exact
    (isConnected_boxIoo_hd B).2.subset_connectedComponentIn hzB hBU, isOpen_boxIoo_hd B, hzB⟩

private lemma interior_closure_connectedComponentIn_hd {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsClosed U) (y : Fin n → ℝ) :
    interior (closure (connectedComponentIn (interior U) y)) =
      connectedComponentIn (interior U) y := by
  apply Set.Subset.antisymm _ (interior_maximal subset_closure
    (isOpen_connectedComponentIn_hd isOpen_interior y))
  intro z hz
  obtain ⟨B, hzB, hBsub⟩ := exists_boxIoo_subset_of_isOpen_hd isOpen_interior hz
  have hB_cl : Box.Ioo B ⊆ closure (connectedComponentIn (interior U) y) :=
    hBsub.trans interior_subset
  have hB_intU : Box.Ioo B ⊆ interior U := interior_maximal (hB_cl.trans
    (hU.closure_subset_iff.mpr ((connectedComponentIn_subset _ _).trans interior_subset)))
    (isOpen_boxIoo_hd B)
  obtain ⟨w, hwB, hwC⟩ := mem_closure_iff.mp (hB_cl hzB) (Box.Ioo B) (isOpen_boxIoo_hd B) hzB
  have hsub := (isConnected_boxIoo_hd B).2.subset_connectedComponentIn hwB hB_intU
  rw [← connectedComponentIn_eq hwC] at hsub; exact hsub hzB

/-- A set `M` is a maximal surface on level `d` if and only if `d` is a level and `M` is the
closure of a connected component of `interior (levelUnionN P d)`. -/
theorem isMaximalSurfaceN_iff_connectedComponent (R : Box (Fin (m + 1)))
    (P : Finset (Box (Fin (m + 1)))) (d : ℝ) (M : Set (Fin m → ℝ)) :
    IsMaximalSurfaceN R P d M ↔ IsLevelN R P d ∧
      ∃ y ∈ interior (levelUnionN P d),
        M = closure (connectedComponentIn (interior (levelUnionN P d)) y) := by
  rw [isMaximalSurfaceN_def]; constructor
  · rintro ⟨hlev, hsub, hreg, hconn, hmax⟩; obtain ⟨y, hyM⟩ := hconn.1
    have hyU : y ∈ interior (levelUnionN P d) := interior_mono hsub hyM
    let C := connectedComponentIn (interior (levelUnionN P d)) y
    have hcl_sub : closure C ⊆ levelUnionN P d := (isClosed_levelUnionN P d).closure_subset_iff.mpr
      ((connectedComponentIn_subset _ _).trans interior_subset)
    have hint_cl := interior_closure_connectedComponentIn_hd (isClosed_levelUnionN P d) y
    have hCconn : IsConnected C :=
      ⟨⟨y, mem_connectedComponentIn hyU⟩, isPreconnected_connectedComponentIn⟩
    have hMsub : M ⊆ closure C :=
      hreg ▸ closure_mono (hconn.2.subset_connectedComponentIn hyM (interior_mono hsub))
    exact ⟨hlev, y, hyU,
      (hmax (closure C) hcl_sub (by rw [hint_cl]) (by rw [hint_cl]; exact hCconn) hMsub).symm⟩
  · rintro ⟨hlev, y, hyU, rfl⟩
    let C := connectedComponentIn (interior (levelUnionN P d)) y
    have hcl_sub : closure C ⊆ levelUnionN P d := (isClosed_levelUnionN P d).closure_subset_iff.mpr
      ((connectedComponentIn_subset _ _).trans interior_subset)
    have hint_cl : interior (closure C) = C :=
      interior_closure_connectedComponentIn_hd (isClosed_levelUnionN P d) y
    refine ⟨hlev, hcl_sub, by rw [hint_cl], by
      rw [hint_cl]; exact ⟨⟨y, mem_connectedComponentIn hyU⟩, isPreconnected_connectedComponentIn⟩,
      fun M' hM'sub hM'reg hM'conn hsub ↦ ?_⟩
    have hyM' : y ∈ interior M' :=
      (show C ⊆ interior M' by rw [← hint_cl]; exact interior_mono hsub)
        (mem_connectedComponentIn hyU)
    exact Set.Subset.antisymm (hM'reg ▸ closure_mono
      (hM'conn.2.subset_connectedComponentIn hyM' (interior_mono hM'sub))) hsub

private lemma eq_of_boxIoo_inter_boxIcc_hd {n : ℕ} {R : Box (Fin n)} {P : Finset (Box (Fin n))}
    (hpart : IsLocallyRegulatedPartition R P) {Q₁ Q₂ : Box (Fin n)} (hQ₁ : Q₁ ∈ P) (hQ₂ : Q₂ ∈ P)
    {x : Fin n → ℝ} (hx₁ : x ∈ Box.Ioo Q₁) (hx₂ : x ∈ Box.Icc Q₂) : Q₁ = Q₂ := by
  by_contra hne
  obtain ⟨z, hz₁, hz₂⟩ := mem_closure_iff.mp (closure_boxIoo Q₂ ▸ hx₂)
    (Box.Ioo Q₁) (isOpen_boxIoo_hd Q₁) hx₁
  exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ₁ hQ₂ hne) hz₁ hz₂

/-- For any locally regulated partition `P` of `R` and interior level coordinate `d`,
the projected unions $\bigcup \pi_{1,\dots,m}(\mathcal{P}_{d,+})$ and
$\bigcup \pi_{1,\dots,m}(\mathcal{P}_{d,-})$ coincide. -/
theorem levelUnionN_eq_levelAboveN {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))}
    (hpart : IsLocallyRegulatedPartition R P) {d : ℝ}
    (hd : d ∈ Set.Ioo (R.lower (Fin.last m)) (R.upper (Fin.last m))) :
    (⋃ Q ∈ levelAboveN P d, Box.Icc (Q.face (Fin.last m))) = levelUnionN P d := by
  classical
  let Z : Finset ℝ := {R.lower (Fin.last m), R.upper (Fin.last m)} ∪
    (P.image fun Q ↦ Q.lower (Fin.last m)) ∪ (P.image fun Q ↦ Q.upper (Fin.last m))
  rw [levelUnionN_def]; apply Set.Subset.antisymm
  · obtain ⟨δ, hδpos, hδgap⟩ := exists_gap_lt_hd Z d
    have hδlo : R.lower (Fin.last m) < d - δ := hδgap (R.lower (Fin.last m)) (by simp [Z]) hd.1
    have hcl : IsClosed (⋃ Q' ∈ levelBelowN P d, Box.Icc (Q'.face (Fin.last m))) :=
      (levelBelowN P d).finite_toSet.isClosed_biUnion fun Q' _ ↦ (Box.isCompact_Icc _).isClosed
    refine Set.iUnion₂_subset fun Q hQ ↦ ?_; obtain ⟨hQP, hQlo⟩ := mem_levelAboveN_iff.mp hQ
    rw [← closure_boxIoo (Q.face (Fin.last m))]; refine hcl.closure_subset_iff.mpr fun y hy ↦ ?_
    have hpR : (Fin.snoc y (d - δ) : Fin (m + 1) → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff_last.mpr
      ⟨Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem hQP) (Fin.last m))
        (Box.Ioo_subset_Icc _ hy), hδlo.le, by linarith [hd.2]⟩
    obtain ⟨Q', hQ'P, hpQ'⟩ := Set.mem_iUnion₂.mp (hpart.isCover.biUnion_Icc.symm ▸ hpR)
    obtain ⟨hyQ', hQ'lo, hQ'up⟩ := snoc_mem_boxIcc_iff_last.mp hpQ'
    have hQ'up_eq : Q'.upper (Fin.last m) = d := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hδgap _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ'P)) hlt]
      · have hltm := lt_min (hQlo ▸ Q.lower_lt_upper (Fin.last m)) hgt
        have hEq := eq_of_boxIoo_inter_boxIcc_hd hpart hQP hQ'P
          (x := Fin.snoc y ((d + min (Q.upper (Fin.last m)) (Q'.upper (Fin.last m))) / 2))
          (snoc_mem_boxIoo_iff_last.mpr ⟨hy, by linarith,
            by linarith [min_le_left (Q.upper (Fin.last m)) (Q'.upper (Fin.last m))]⟩)
          (snoc_mem_boxIcc_iff_last.mpr ⟨hyQ', by linarith,
            by linarith [min_le_right (Q.upper (Fin.last m)) (Q'.upper (Fin.last m))]⟩)
        subst hEq; linarith
    exact Set.mem_biUnion (mem_levelBelowN_iff.mpr ⟨hQ'P, hQ'up_eq⟩) hyQ'
  · obtain ⟨δ, hδpos, hδgap⟩ := exists_gap_gt_hd Z d
    have hδhi : d + δ < R.upper (Fin.last m) := hδgap (R.upper (Fin.last m)) (by simp [Z]) hd.2
    have hcl : IsClosed (⋃ Q' ∈ levelAboveN P d, Box.Icc (Q'.face (Fin.last m))) :=
      (levelAboveN P d).finite_toSet.isClosed_biUnion fun Q' _ ↦ (Box.isCompact_Icc _).isClosed
    refine Set.iUnion₂_subset fun Q hQ ↦ ?_; obtain ⟨hQP, hQup⟩ := mem_levelBelowN_iff.mp hQ
    rw [← closure_boxIoo (Q.face (Fin.last m))]; refine hcl.closure_subset_iff.mpr fun y hy ↦ ?_
    have hpR : (Fin.snoc y (d + δ) : Fin (m + 1) → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff_last.mpr
      ⟨Box.le_iff_Icc.mp (Box.face_mono (hpart.isCover.le_of_mem hQP) (Fin.last m))
        (Box.Ioo_subset_Icc _ hy), by linarith [hd.1], hδhi.le⟩
    obtain ⟨Q', hQ'P, hpQ'⟩ := Set.mem_iUnion₂.mp (hpart.isCover.biUnion_Icc.symm ▸ hpR)
    obtain ⟨hyQ', hQ'lo, hQ'up⟩ := snoc_mem_boxIcc_iff_last.mp hpQ'
    have hQ'lo_eq : Q'.lower (Fin.last m) = d := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmax := max_lt (hQup ▸ Q.lower_lt_upper (Fin.last m)) hlt
        have hEq := eq_of_boxIoo_inter_boxIcc_hd hpart hQP hQ'P
          (x := Fin.snoc y ((max (Q.lower (Fin.last m)) (Q'.lower (Fin.last m)) + d) / 2))
          (snoc_mem_boxIoo_iff_last.mpr ⟨hy,
            by linarith [le_max_left (Q.lower (Fin.last m)) (Q'.lower (Fin.last m))], by linarith⟩)
          (snoc_mem_boxIcc_iff_last.mpr ⟨hyQ',
            by linarith [le_max_right (Q.lower (Fin.last m)) (Q'.lower (Fin.last m))], by linarith⟩)
        subst hEq; linarith
      · linarith [hδgap _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ'P))) hgt]
    exact Set.mem_biUnion (mem_levelAboveN_iff.mpr ⟨hQ'P, hQ'lo_eq⟩) hyQ'

/-- For a locally regulated partition `P` of `R` and interior `d`, `d` is a level iff some `Q ∈ P`
has `Q.lower (Fin.last m) = d`. -/
theorem isLevelN_iff_exists_lower {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))}
    (hpart : IsLocallyRegulatedPartition R P) {d : ℝ}
    (hd : d ∈ Set.Ioo (R.lower (Fin.last m)) (R.upper (Fin.last m))) :
    IsLevelN R P d ↔ ∃ Q ∈ P, Q.lower (Fin.last m) = d := by
  have hEq := levelUnionN_eq_levelAboveN hpart hd; rw [isLevelN_def]; constructor
  · rintro ⟨_, _, Q, hQP, hQup⟩
    have hmem : (Q.face (Fin.last m)).lower ∈ levelUnionN P d :=
      Set.mem_biUnion (mem_levelBelowN_iff.mpr ⟨hQP, hQup⟩) (Box.lower_mem_Icc _)
    obtain ⟨Q', hQ', -⟩ := Set.mem_iUnion₂.mp (hEq ▸ hmem)
    exact ⟨Q', (mem_levelAboveN_iff.mp hQ').1, (mem_levelAboveN_iff.mp hQ').2⟩
  · rintro ⟨Q, hQP, hQlo⟩
    have hmem : (Q.face (Fin.last m)).lower ∈
        ⋃ Q' ∈ levelAboveN P d, Box.Icc (Q'.face (Fin.last m)) :=
      Set.mem_biUnion (mem_levelAboveN_iff.mpr ⟨hQP, hQlo⟩) (Box.lower_mem_Icc _)
    obtain ⟨Q', hQ', -⟩ := Set.mem_iUnion₂.mp (levelUnionN_def P d ▸ hEq ▸ hmem)
    exact ⟨hd.1, hd.2, Q', (mem_levelBelowN_iff.mp hQ').1, (mem_levelBelowN_iff.mp hQ').2⟩

/-- Every box `Q ∈ levelBelowN P d` is contained in a maximal surface on level `d`. -/
theorem exists_isMaximalSurfaceN_of_mem_levelBelowN {R : Box (Fin (m + 1))}
    {P : Finset (Box (Fin (m + 1)))} {d : ℝ} (hlev : IsLevelN R P d) {Q : Box (Fin (m + 1))}
    (hQ : Q ∈ levelBelowN P d) :
    ∃ M : Set (Fin m → ℝ), IsMaximalSurfaceN R P d M ∧ Box.Icc (Q.face (Fin.last m)) ⊆ M := by
  obtain ⟨y, hy⟩ := exists_mem_boxIoo (Q.face (Fin.last m))
  have hQint : Box.Ioo (Q.face (Fin.last m)) ⊆ interior (levelUnionN P d) :=
    interior_maximal (fun z hz ↦ Set.mem_biUnion hQ (Box.Ioo_subset_Icc _ hz)) (isOpen_boxIoo_hd _)
  refine ⟨closure (connectedComponentIn (interior (levelUnionN P d)) y),
    (isMaximalSurfaceN_iff_connectedComponent R P d _).mpr ⟨hlev, y, hQint hy, rfl⟩,
    closure_boxIoo (Q.face (Fin.last m)) ▸ closure_mono
      ((isConnected_boxIoo_hd _).2.subset_connectedComponentIn hy hQint)⟩

end HigherDimDefinitions

/-! ### 2. Rectangular Polyhedron Lemma -/

section RectangularPolyhedronLemma

variable {k : ℕ}

private lemma open_box_meets_some_open_box_hd {B₀ : Box (Fin k)} {S : Finset (Box (Fin k))}
    (hsub : Box.Ioo B₀ ⊆ ⋃ B ∈ S, Box.Icc B) : ∃ B ∈ S, (Box.Ioo B₀ ∩ Box.Ioo B).Nonempty := by
  classical
  have aux : ∀ T : Finset (Box (Fin k)), ∀ U : Set (Fin k → ℝ),
      IsOpen U → U.Nonempty → U ⊆ ⋃ B ∈ T, Box.Icc B → ∃ B ∈ T, (U ∩ Box.Ioo B).Nonempty := by
    intro T; induction T using Finset.induction_on with
    | empty => intro U _ ⟨x, hx⟩ hU; exact absurd (hU hx) (by simp)
    | insert A T' _ ih =>
      intro U hU hUne hUsub
      by_cases hmeet : (U ∩ Box.Ioo A).Nonempty
      · exact ⟨A, Finset.mem_insert_self A T', hmeet⟩
      · have hUsubT : U \ Box.Icc A ⊆ ⋃ B ∈ T', Box.Icc B := fun x ⟨hxU, hxnotA⟩ ↦ by
          have hx := hUsub hxU; simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hx ⊢
          rcases hx with ⟨B, rfl | hBT', hxB⟩
          · exact absurd hxB hxnotA
          · exact ⟨B, hBT', hxB⟩
        have hne' : (U \ Box.Icc A).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          obtain ⟨x, hxU⟩ := hUne
          exact hmeet ⟨x, hxU, interior_boxIcc A ▸ interior_maximal hemp hU hxU⟩
        obtain ⟨B, hBT', w, ⟨hwU, _⟩, hwB⟩ :=
          ih (U \ Box.Icc A) (hU.sdiff (Box.isCompact_Icc A).isClosed) hne' hUsubT
        exact ⟨B, Finset.mem_insert_of_mem hBT', w, hwU, hwB⟩
  exact aux S (Box.Ioo B₀) (isOpen_boxIoo_hd B₀) (exists_mem_boxIoo B₀) hsub

private noncomputable def segLow (U : Set (Fin k → ℝ)) (i : Fin k) (x : Fin k → ℝ) : ℝ :=
  sInf {t : ℝ | t ≤ x i ∧ ∀ s ∈ Set.Ioc t (x i), Function.update x i s ∈ U}

private noncomputable def segHigh (U : Set (Fin k → ℝ)) (i : Fin k) (x : Fin k → ℝ) : ℝ :=
  sSup {t : ℝ | x i ≤ t ∧ ∀ s ∈ Set.Ico (x i) t, Function.update x i s ∈ U}

private def negBox (B : Box (Fin k)) : Box (Fin k) :=
  ⟨fun i ↦ -B.upper i, fun i ↦ -B.lower i, fun i ↦ neg_lt_neg (B.lower_lt_upper i)⟩

private lemma neg_preimage_boxIcc (B : Box (Fin k)) :
    (fun x : Fin k → ℝ ↦ -x) ⁻¹' Box.Icc B = Box.Icc (negBox B) := by
  ext x; simp only [Set.mem_preimage, mem_boxIcc_iff, Pi.neg_apply, negBox]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma neg_preimage_boxIoo (B : Box (Fin k)) :
    (fun x : Fin k → ℝ ↦ -x) ⁻¹' Box.Ioo B = Box.Ioo (negBox B) := by
  ext x; simp only [Set.mem_preimage, mem_boxIoo_iff, Pi.neg_apply, negBox]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma segHigh_eq_neg_segLow {S : Box (Fin k)} {U : Set (Fin k → ℝ)}
    (hUsub : U ⊆ Box.Ioo S) {i : Fin k} {x : Fin k → ℝ} (hx : x ∈ U) :
    segHigh U i x = -segLow ((fun z : Fin k → ℝ ↦ -z) ⁻¹' U) i (-x) := by
  let A := {t : ℝ | x i ≤ t ∧ ∀ s ∈ Set.Ico (x i) t, Function.update x i s ∈ U}
  let B := {t : ℝ | t ≤ (-x) i ∧
    ∀ s ∈ Set.Ioc t ((-x) i), Function.update (-x) i s ∈ (fun z : Fin k → ℝ ↦ -z) ⁻¹' U}
  have hAB : ∀ t, t ∈ A ↔ -t ∈ B := fun t ↦ by
    simp only [A, B, Set.mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff]
    refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
    · have heq : -(Function.update (-x) i s) = Function.update x i (-s) := by
        ext j; by_cases hj : j = i <;> simp [hj]
      simpa [Set.mem_preimage, heq] using h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · have heq : -(Function.update (-x) i (-s)) = Function.update x i s := by
        ext j; by_cases hj : j = i <;> simp [hj]
      simpa [Set.mem_preimage, heq] using h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hAne : A.Nonempty := ⟨x i, le_rfl, fun _ hs ↦ absurd (hs.1.trans_lt hs.2) (lt_irrefl _)⟩
  have hBne : B.Nonempty := ⟨(-x) i, le_rfl, fun _ hs ↦ absurd (hs.1.trans_le hs.2) (lt_irrefl _)⟩
  have hAbdd : BddAbove A := ⟨S.upper i, fun t ⟨_, ht⟩ ↦ by
    by_contra hlt; push Not at hlt
    have h := (mem_boxIoo_iff.mp (hUsub (ht (S.upper i)
      ⟨(mem_boxIoo_iff.mp (hUsub hx) i).2.le, hlt⟩)) i).2; simp at h⟩
  have hBbdd : BddBelow B := ⟨-S.upper i, fun t ht ↦ neg_le.mp <| by
    have hm : -t ∈ A := (hAB (-t)).mpr (by simpa using ht); by_contra hlt; push Not at hlt
    have h := (mem_boxIoo_iff.mp (hUsub (hm.2 (S.upper i)
      ⟨(mem_boxIoo_iff.mp (hUsub hx) i).2.le, by linarith⟩)) i).2; simp at h⟩
  change sSup A = -sInf B
  exact le_antisymm (csSup_le hAne fun t ht ↦ le_neg.mpr (csInf_le hBbdd ((hAB t).mp ht)))
    (neg_le.mp (le_csInf hBne fun t ht ↦
      neg_le.mp (le_csSup hAbdd ((hAB (-t)).mpr (by simpa using ht)))))

private lemma segLow_bddBelow {S : Box (Fin k)} {U : Set (Fin k → ℝ)} (hUsub : U ⊆ Box.Ioo S)
    {i : Fin k} {x : Fin k → ℝ} (hx : x ∈ U) :
    ∀ t ∈ {t : ℝ | t ≤ x i ∧ ∀ s ∈ Set.Ioc t (x i), Function.update x i s ∈ U}, S.lower i ≤ t := by
  intro t ⟨_, ht⟩; by_contra hlt; push Not at hlt
  have h := (mem_boxIoo_iff.mp (hUsub (ht (S.lower i)
    ⟨hlt, (mem_boxIoo_iff.mp (hUsub hx) i).1.le⟩)) i).1; simp at h

private lemma segLow_props {S : Box (Fin k)} {U : Set (Fin k → ℝ)} (hUopen : IsOpen U)
    (hUsub : U ⊆ Box.Ioo S) {i : Fin k} {x : Fin k → ℝ} (hx : x ∈ U) :
    S.lower i ≤ segLow U i x ∧ segLow U i x < x i ∧
      (∀ s ∈ Set.Ioc (segLow U i x) (x i), Function.update x i s ∈ U) ∧
      Function.update x i (segLow U i x) ∉ U := by
  let A : Set ℝ := {t : ℝ | t ≤ x i ∧ ∀ s ∈ Set.Ioc t (x i), Function.update x i s ∈ U}
  have hAne : A.Nonempty := ⟨x i, le_rfl, fun _ hs ↦ absurd (hs.1.trans_le hs.2) (lt_irrefl _)⟩
  have hAbdd : BddBelow A := ⟨S.lower i, segLow_bddBelow hUsub hx⟩
  have hlt : segLow U i x < x i := by
    obtain ⟨B, hxB, hBU⟩ := exists_boxIoo_subset_of_isOpen_hd hUopen hx
    have hBx := mem_boxIoo_iff.mp hxB
    have ht₀A : (B.lower i + x i) / 2 ∈ A := ⟨by linarith [(hBx i).1], fun s hs ↦
      hBU (mem_boxIoo_iff.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]
          constructor <;> linarith [(hBx j).1, (hBx j).2, hs.1, hs.2]
        · simp only [Function.update_of_ne hj]; exact hBx j)⟩
    exact lt_of_le_of_lt (csInf_le hAbdd ht₀A) (by linarith [(hBx i).1])
  have hIoc : ∀ s ∈ Set.Ioc (segLow U i x) (x i), Function.update x i s ∈ U := fun s hs ↦
    let ⟨_, htA, hts⟩ := (csInf_lt_iff hAbdd hAne).mp hs.1; htA.2 s ⟨hts, hs.2⟩
  refine ⟨le_csInf hAne (segLow_bddBelow hUsub hx), hlt, hIoc, fun hmem ↦ ?_⟩
  obtain ⟨B, hpB, hBU⟩ := exists_boxIoo_subset_of_isOpen_hd hUopen hmem
  have hBp := mem_boxIoo_iff.mp hpB
  have hBi : B.lower i < segLow U i x ∧ segLow U i x < B.upper i := by simpa using hBp i
  have ht₁A : (B.lower i + segLow U i x) / 2 ∈ A := ⟨by linarith, fun s hs ↦ by
    by_cases hgt : segLow U i x < s
    · exact hIoc s ⟨hgt, hs.2⟩
    · refine hBU (mem_boxIoo_iff.mpr fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; constructor <;> linarith [hs.1, hgt]
      · have := hBp j; simp only [Function.update_of_ne hj] at this ⊢; exact this⟩
  have hle : segLow U i x ≤ (B.lower i + segLow U i x) / 2 := csInf_le hAbdd ht₁A; linarith

private lemma segHigh_props {S : Box (Fin k)} {U : Set (Fin k → ℝ)} (hUopen : IsOpen U)
    (hUsub : U ⊆ Box.Ioo S) {i : Fin k} {x : Fin k → ℝ} (hx : x ∈ U) :
    segHigh U i x ≤ S.upper i ∧ x i < segHigh U i x ∧
      (∀ s ∈ Set.Ico (x i) (segHigh U i x), Function.update x i s ∈ U) := by
  have hUsub' : (fun z : Fin k → ℝ ↦ -z) ⁻¹' U ⊆ Box.Ioo (negBox S) := by
    rw [← neg_preimage_boxIoo]; exact Set.preimage_mono hUsub
  obtain ⟨hge, hlt, hIoc, _⟩ :=
    segLow_props (i := i) (hUopen.preimage continuous_neg) hUsub' (x := -x) (by simpa using hx)
  rw [segHigh_eq_neg_segLow hUsub hx]; have hxi : (-x) i = -x i := rfl
  refine ⟨by change -S.upper i ≤ _ at hge; linarith, by linarith, fun s hs ↦ ?_⟩
  have heq : -(Function.update (-x) i (-s)) = Function.update x i s := by
    ext j; by_cases hj : j = i <;> simp [hj]
  simpa [Set.mem_preimage, heq] using hIoc (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma compact_seg_open_tube {U : Set (Fin k → ℝ)} (hUopen : IsOpen U)
    {i : Fin k} {x : Fin k → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ s ∈ Set.Icc a b, Function.update x i s ∈ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ y : Fin k → ℝ, (∀ j, j ≠ i → |y j - x j| < η) →
      ∀ s ∈ Set.Icc a b, Function.update y i s ∈ U := by
  classical
  choose r hr using fun s : Set.Icc a b ↦ Metric.isOpen_iff.mp hUopen _ (hseg s.1 s.2)
  obtain ⟨F, hFcov⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Set.Icc a b ↦ Set.Ioo (s.1 - r s) (s.1 + r s)) (fun _ ↦ isOpen_Ioo)
    fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, by have := (hr ⟨t, ht⟩).1; constructor <;> linarith⟩
  have hFne : F.Nonempty := let ⟨s, hsF, _⟩ := Set.mem_iUnion₂.mp (hFcov ⟨le_rfl, hab⟩); ⟨s, hsF⟩
  let S_r : Finset ℝ := F.image (fun s : Set.Icc a b ↦ r s)
  let η : ℝ := S_r.min' (hFne.image _)
  refine ⟨η, by
    obtain ⟨s, _, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem S_r (hFne.image _))
    have : r s = η := hEq; linarith [(hr s).1], fun y hy t ht ↦ ?_⟩
  obtain ⟨s, hsF, hts⟩ := Set.mem_iUnion₂.mp (hFcov ht)
  refine (hr s).2 (Metric.mem_ball.mpr ((dist_pi_lt_iff (hr s).1).mpr fun j ↦ ?_))
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self, Real.dist_eq, abs_lt]
    constructor <;> linarith [hts.1, hts.2]
  · simp only [Function.update_of_ne hj, Real.dist_eq]
    exact lt_of_lt_of_le (hy j hj) (Finset.min'_le S_r _ (Finset.mem_image_of_mem _ hsF))

private lemma segLow_mem_frontier {S : Box (Fin k)} {M : Set (Fin k → ℝ)}
    (hMreg : M = closure (interior M)) (hMsub : M ⊆ Box.Icc S) {i : Fin k} {x : Fin k → ℝ}
    (hx : x ∈ interior M) : Function.update x i (segLow (interior M) i x) ∈ frontier M := by
  have hUsub : interior M ⊆ Box.Ioo S := by rw [← interior_boxIcc S]; exact interior_mono hMsub
  set L := segLow (interior M) i x
  obtain ⟨_, hlt, hIoc, hnotU⟩ := segLow_props (i := i) isOpen_interior hUsub hx
  refine ⟨?_, hnotU⟩
  rw [hMreg, closure_closure, mem_closure_iff]; intro V hV hpV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hpV
  let s := min (x i) (L + ε / 2)
  have hsIoc : s ∈ Set.Ioc L (x i) := ⟨lt_min hlt (by linarith), min_le_left _ _⟩
  refine ⟨Function.update x i s, hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun j ↦ ?_)),
    hIoc s hsIoc⟩
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self, Real.dist_eq, abs_lt]
    constructor <;> linarith [hsIoc.1, min_le_right (x j) (L + ε / 2)]
  · simp [Function.update_of_ne hj, hε]

private lemma segLow_strict_local_const {S : Box (Fin k)} {M : Set (Fin k → ℝ)}
    (hMreg : M = closure (interior M)) (hMsub : M ⊆ Box.Icc S)
    (hloc : ∀ x ∈ frontier M ∩ Box.Ioo S,
      ∃ R : Box (Fin k), x ∈ Box.Ioo R ∧ ∃ B : Box (Fin k), Box.Icc R ∩ M = Box.Icc B)
    {i : Fin k} {x : Fin k → ℝ} (hx : x ∈ interior M) (hgt : S.lower i < segLow (interior M) i x) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ s ∈ Set.Ioo (segLow (interior M) i x - δ) (segLow (interior M) i x),
        Function.update x i s ∉ M) ∧
      (∀ y ∈ interior M, (∀ j, |y j - x j| < δ) →
        segLow (interior M) i y = segLow (interior M) i x) := by
  have hUsub : interior M ⊆ Box.Ioo S := by rw [← interior_boxIcc S]; exact interior_mono hMsub
  set L := segLow (interior M) i x; set p := Function.update x i L
  obtain ⟨_, hLlt, hIoc, hnotU⟩ := segLow_props (i := i) isOpen_interior hUsub hx
  obtain ⟨_, hHgt, hIco⟩ := segHigh_props (i := i) isOpen_interior hUsub hx
  have hpFr : p ∈ frontier M := segLow_mem_frontier hMreg hMsub hx
  have hpS : p ∈ Box.Ioo S := mem_boxIoo_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact ⟨by simpa [p] using hgt,
        by simpa [p] using hLlt.trans (mem_boxIoo_iff.mp (hUsub hx) j).2⟩
    · simp only [p, Function.update_of_ne hj]; exact mem_boxIoo_iff.mp (hUsub hx) j
  obtain ⟨R₀, hpR₀, B₀, hB₀⟩ := hloc p ⟨hpFr, hpS⟩
  have hR₀p := mem_boxIoo_iff.mp hpR₀
  have hR₀i : R₀.lower i < L ∧ L < R₀.upper i := by simpa [p] using hR₀p i
  let s₀ := (L + min (x i) (R₀.upper i)) / 2
  have hs₀ : s₀ ∈ Set.Ioc L (x i) :=
    ⟨by dsimp [s₀]; linarith [lt_min hLlt hR₀i.2],
     by dsimp [s₀]; linarith [min_le_left (x i) (R₀.upper i)]⟩
  have hq₀U : Function.update x i s₀ ∈ interior M ∩ Box.Ioo R₀ :=
    ⟨hIoc s₀ hs₀, mem_boxIoo_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; dsimp [s₀] at hs₀ ⊢
        constructor <;> linarith [hs₀.1, hR₀i.1, min_le_right (x j) (R₀.upper j)]
      · have := hR₀p j; simp only [p, Function.update_of_ne hj] at this ⊢; exact this⟩
  obtain ⟨Bq, hq₀Bq, hBqsub⟩ := exists_boxIoo_subset_of_isOpen_hd
    (isOpen_interior.inter (isOpen_boxIoo_hd R₀)) hq₀U
  have hBqB₀ : Box.Ioo Bq ⊆ Box.Icc B₀ := fun z hz ↦
    hB₀ ▸ ⟨Box.Ioo_subset_Icc R₀ (hBqsub hz).2, interior_subset (hBqsub hz).1⟩
  have hBqleB₀ : Bq ≤ B₀ := Box.le_iff_Icc.mpr (by
    rw [← closure_boxIoo Bq]; exact (Box.isCompact_Icc B₀).isClosed.closure_subset_iff.mpr hBqB₀)
  have hB₀_other : ∀ j, j ≠ i → B₀.lower j < x j ∧ x j < B₀.upper j := fun j hj ↦ by
    have h1 := mem_boxIoo_iff.mp hq₀Bq j; simp only [Function.update_of_ne hj] at h1
    have hbd := Box.le_iff_bounds.mp hBqleB₀
    exact ⟨lt_of_le_of_lt (hbd.1 j) h1.1, lt_of_lt_of_le h1.2 (hbd.2 j)⟩
  have hB₀_up : L < B₀.upper i := by
    have := (mem_boxIcc_iff.mp (hBqB₀ hq₀Bq) i).2
    simp only [Function.update_self] at this; linarith [hs₀.1]
  have hpM : p ∈ M := by have h := hpFr.1; rw [hMreg, closure_closure] at h; rwa [hMreg]
  have hpB₀ : p ∈ Box.Icc B₀ := hB₀ ▸ ⟨Box.Ioo_subset_Icc R₀ hpR₀, hpM⟩
  have hB₀subU : Box.Ioo B₀ ⊆ interior M :=
    interior_maximal (fun z hz ↦ (hB₀.symm ▸ Box.Ioo_subset_Icc B₀ hz).2) (isOpen_boxIoo_hd B₀)
  have hB₀_lo : B₀.lower i = L := by
    apply le_antisymm (by simpa [p] using (mem_boxIcc_iff.mp hpB₀ i).1)
    by_contra hlt; push Not at hlt
    exact hnotU (hB₀subU (mem_boxIoo_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact ⟨hlt, hB₀_up⟩
      · simp only [Function.update_of_ne hj]; exact hB₀_other j hj))
  let W : Set (Fin k → ℝ) := Box.Ioo R₀ ∩
    {z | z i < B₀.upper i ∧ z i < x i ∧ ∀ j, j ≠ i → B₀.lower j < z j ∧ z j < B₀.upper j}
  have hWopen : IsOpen W := by
    have hWeq : W = Box.Ioo R₀ ∩ ({z | z i < B₀.upper i} ∩ ({z | z i < x i} ∩
        ⋂ (j : Fin k), ⋂ (_ : j ≠ i), {z | B₀.lower j < z j} ∩ {z | z j < B₀.upper j})) := by
      ext z; simp [W]
    rw [hWeq]
    exact (isOpen_boxIoo_hd R₀).inter ((isOpen_lt (continuous_apply i) continuous_const).inter
      ((isOpen_lt (continuous_apply i) continuous_const).inter
        (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
          (isOpen_lt continuous_const (continuous_apply j)).inter
            (isOpen_lt (continuous_apply j) continuous_const))))
  obtain ⟨ε₁, hε₁pos, hWball⟩ := Metric.isOpen_iff.mp hWopen p
    ⟨hpR₀, by simpa [p] using hB₀_up, by simpa [p] using hLlt,
      fun j hj ↦ by simpa [p, hj] using hB₀_other j hj⟩
  let rH := (segHigh (interior M) i x - x i) / 2
  have hrHpos : 0 < rH := by dsimp [rH]; linarith
  have hL_lt_x : L + ε₁ / 2 < x i := by
    have h1 := (hWball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε₁pos).mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [p, Function.update_self, Real.dist_eq]
        rw [add_sub_cancel_left, abs_of_pos (by linarith : (0 : ℝ) < ε₁ / 2)]; linarith
      · simp [p, Function.update_of_ne hj, hε₁pos])) : Function.update x i (L + ε₁ / 2) ∈ W).2.2.1
    simpa using h1
  obtain ⟨η, hηpos, htube⟩ := compact_seg_open_tube isOpen_interior
    (a := L + ε₁ / 2) (b := x i + rH) (by linarith) fun s hs ↦ by
      by_cases hsx : s ≤ x i
      · exact hIoc s ⟨by linarith [hs.1], hsx⟩
      · exact hIco s ⟨by linarith, by dsimp [rH] at hs; linarith [hs.2]⟩
  let δ := min (min (ε₁ / 2) (η / 2)) rH
  have hδpos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) hrHpos
  have hmemW : ∀ y : Fin k → ℝ, (∀ j, j ≠ i → |y j - x j| < δ) →
      ∀ s : ℝ, |s - L| < ε₁ → Function.update y i s ∈ W := fun y hy s hs ↦
    hWball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε₁pos).mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [p, Real.dist_eq] using hs
      · simp only [p, Function.update_of_ne hj, Real.dist_eq]
        exact lt_of_lt_of_le (hy j hj)
          (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))))
  have hnotM : ∀ y : Fin k → ℝ, (∀ j, j ≠ i → |y j - x j| < δ) →
      ∀ s ∈ Set.Ioo (L - δ) L, Function.update y i s ∉ M := fun y hy s hs hsM ↦ by
    have hsw : Function.update y i s ∈ W := hmemW y hy s (abs_lt.mpr
      ⟨by linarith [hs.1, min_le_left (ε₁ / 2) (η / 2), min_le_left (min (ε₁ / 2) (η / 2)) rH],
       by linarith [hs.2]⟩)
    have hsB : Function.update y i s ∈ Box.Icc B₀ := hB₀ ▸ ⟨Box.Ioo_subset_Icc R₀ hsw.1, hsM⟩
    have h1 := (mem_boxIcc_iff.mp hsB i).1
    simp only [Function.update_self, hB₀_lo] at h1; linarith [hs.2]
  refine ⟨δ, hδpos, hnotM x (fun _ _ ↦ by simpa using hδpos), fun y hyU hy ↦ le_antisymm ?_ ?_⟩
  · refine csInf_le ⟨S.lower i, segLow_bddBelow hUsub hyU⟩ ⟨by
        linarith [(abs_lt.mp (hy i)).1,
          (min_le_left (min (ε₁ / 2) (η / 2)) rH).trans (min_le_left _ _)],
      fun s hs ↦ ?_⟩
    by_cases hs1 : s < L + ε₁ / 2
    · have hsw := hmemW y (fun j _ ↦ hy j) s (abs_lt.mpr ⟨by linarith [hs.1], by linarith⟩)
      refine hB₀subU (mem_boxIoo_iff.mpr fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self, hB₀_lo]; exact ⟨hs.1, by simpa using hsw.2.1⟩
      · simpa [Function.update_of_ne hj] using hsw.2.2.2 j hj
    · exact htube y (fun j _ ↦ lt_of_lt_of_le (hy j)
        (((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith))) s ⟨by linarith,
        by linarith [(abs_lt.mp (hy i)).2, hs.2, min_le_right (min (ε₁ / 2) (η / 2)) rH]⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨_, hyLlt, hyIoc, _⟩ := segLow_props (i := i) isOpen_interior hUsub hyU
    let s' := (max (segLow (interior M) i y) (L - δ) + L) / 2
    have hmlt : max (segLow (interior M) i y) (L - δ) < L := max_lt hlt (by linarith)
    exact hnotM y (fun j _ ↦ hy j) s'
      ⟨by dsimp [s']; linarith [le_max_right (segLow (interior M) i y) (L - δ)],
       by dsimp [s']; linarith⟩
      (interior_subset (hyIoc s'
        ⟨by dsimp [s']; linarith [le_max_left (segLow (interior M) i y) (L - δ)],
         by dsimp [s']; linarith [(abs_lt.mp (hy i)).1,
           (min_le_left (min (ε₁ / 2) (η / 2)) rH).trans (min_le_left _ _)]⟩))

private lemma segLow_local_const {S : Box (Fin k)} {F : Finset (Box (Fin k))}
    {M : Set (Fin k → ℝ)} (hMF : M = ⋃ B ∈ F, Box.Icc B) (hMreg : M = closure (interior M))
    (hMsub : M ⊆ Box.Icc S)
    (hloc : ∀ x ∈ frontier M ∩ Box.Ioo S,
      ∃ R : Box (Fin k), x ∈ Box.Ioo R ∧ ∃ B : Box (Fin k), Box.Icc R ∩ M = Box.Icc B)
    (i : Fin k) :
    ∀ x ∈ interior M, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ interior M, (∀ j, |y j - x j| < δ) →
      segLow (interior M) i y = segLow (interior M) i x := by
  classical
  have hUsub : interior M ⊆ Box.Ioo S := by rw [← interior_boxIcc S]; exact interior_mono hMsub
  intro x hx; obtain ⟨hge, hLlt, hIoc, _⟩ := segLow_props (i := i) isOpen_interior hUsub hx
  rcases eq_or_lt_of_le hge with hEq | hgt
  · obtain ⟨_, hHgt, hIco⟩ := segHigh_props (i := i) isOpen_interior hUsub hx
    let G : Finset ℝ := insert (x i) (F.image fun B ↦ B.lower i)
    obtain ⟨ε, hεpos, hεgap⟩ := exists_gap_gt_hd G (S.lower i)
    let t₀ := S.lower i + ε; let rH := (segHigh (interior M) i x - x i) / 2
    have ht₀_lt_x : t₀ < x i := hεgap (x i) (Finset.mem_insert_self _ _) (by linarith)
    have hrHpos : 0 < rH := by dsimp [rH]; linarith
    obtain ⟨η, hηpos, htube⟩ := compact_seg_open_tube isOpen_interior
      (a := t₀) (b := x i + rH) (by linarith) fun s hs ↦ by
        by_cases hsx : s ≤ x i
        · exact hIoc s ⟨by dsimp [t₀] at hs; linarith [hs.1], hsx⟩
        · exact hIco s ⟨by linarith, by dsimp [rH] at hs; linarith [hs.2]⟩
    let δ := min (min η rH) (x i - t₀)
    refine ⟨δ, lt_min (lt_min hηpos hrHpos) (sub_pos.mpr ht₀_lt_x), fun y hyU hy ↦ ?_⟩
    obtain ⟨hyge, hyLlt, hyIoc, hynotU⟩ := segLow_props (i := i) isOpen_interior hUsub hyU
    have hy_le_t₀ : segLow (interior M) i y ≤ t₀ :=
      csInf_le ⟨S.lower i, segLow_bddBelow hUsub hyU⟩
        ⟨by linarith [(abs_lt.mp (hy i)).1, min_le_right (min η rH) (x i - t₀)],
        fun s hs ↦ htube y (fun j _ ↦ lt_of_lt_of_le (hy j)
          ((min_le_left _ _).trans (min_le_left _ _))) s ⟨hs.1.le, by
            linarith [(abs_lt.mp (hy i)).2, hs.2,
              (min_le_left (min η rH) (x i - t₀)).trans (min_le_right _ _)]⟩⟩
    suffices hy_eq : S.lower i = segLow (interior M) i y by rw [← hy_eq, hEq]
    by_contra hne; have hygt : S.lower i < segLow (interior M) i y := lt_of_le_of_ne hyge hne
    have hLy_lt_t₀ : segLow (interior M) i y < t₀ := by
      by_contra hge'; push Not at hge'
      exact hynotU ((le_antisymm hy_le_t₀ hge') ▸ htube y
        (fun j _ ↦ lt_of_lt_of_le (hy j) ((min_le_left _ _).trans (min_le_left _ _))) t₀
        ⟨le_rfl, by linarith⟩)
    obtain ⟨δy, hδypos, hnotMy, _⟩ := segLow_strict_local_const hMreg hMsub hloc hyU hygt
    let s₁ := (segLow (interior M) i y + min t₀ (y i)) / 2
    have hs₁_gt : segLow (interior M) i y < s₁ := by dsimp [s₁]; linarith [lt_min hLy_lt_t₀ hyLlt]
    have hs₁_lt_t₀ : s₁ < t₀ := by dsimp [s₁]; linarith [min_le_left t₀ (y i)]
    obtain ⟨B, hBF, hs₁B⟩ := Set.mem_iUnion₂.mp (hMF ▸ interior_subset (hyIoc s₁
      ⟨hs₁_gt, by dsimp [s₁]; linarith [min_le_right t₀ (y i)]⟩) : _ ∈ ⋃ B ∈ F, Box.Icc B)
    have hBlo_le : B.lower i ≤ S.lower i := by
      by_contra hlt'; push Not at hlt'
      have hs₁B_i := (mem_boxIcc_iff.mp hs₁B i).1; simp only [Function.update_self] at hs₁B_i
      have := hεgap (B.lower i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hBF)) hlt'
      dsimp [t₀] at hs₁_lt_t₀; linarith
    let s₂ := (max (S.lower i) (segLow (interior M) i y - δy) + segLow (interior M) i y) / 2
    have hs₂_Ioo : s₂ ∈ Set.Ioo (segLow (interior M) i y - δy) (segLow (interior M) i y) := by
      have h1 := max_lt hygt (show segLow (interior M) i y - δy < _ by linarith)
      have h2 := le_max_right (S.lower i) (segLow (interior M) i y - δy)
      dsimp [s₂]; constructor <;> linarith
    refine hnotMy s₂ hs₂_Ioo (hMF.symm ▸ Set.mem_biUnion hBF (mem_boxIcc_iff.mpr fun j ↦ ?_))
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      have h1 := le_max_left (S.lower j) (segLow (interior M) j y - δy)
      have h2 := (mem_boxIcc_iff.mp hs₁B j).2; simp only [Function.update_self] at h2
      exact ⟨hBlo_le.trans (by dsimp [s₂]; linarith), (hs₂_Ioo.2.trans hs₁_gt).le.trans h2⟩
    · have := mem_boxIcc_iff.mp hs₁B j; simp only [Function.update_of_ne hj] at this ⊢; exact this
  · obtain ⟨δ, hδpos, _, hconst⟩ := segLow_strict_local_const hMreg hMsub hloc hx hgt
    exact ⟨δ, hδpos, hconst⟩

private lemma segHigh_local_const {S : Box (Fin k)} {F : Finset (Box (Fin k))}
    {M : Set (Fin k → ℝ)} (hMF : M = ⋃ B ∈ F, Box.Icc B) (hMreg : M = closure (interior M))
    (hMsub : M ⊆ Box.Icc S)
    (hloc : ∀ x ∈ frontier M ∩ Box.Ioo S,
      ∃ R : Box (Fin k), x ∈ Box.Ioo R ∧ ∃ B : Box (Fin k), Box.Icc R ∩ M = Box.Icc B)
    (i : Fin k) :
    ∀ x ∈ interior M, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ interior M, (∀ j, |y j - x j| < δ) →
      segHigh (interior M) i y = segHigh (interior M) i x := by
  classical
  have hUsub : interior M ⊆ Box.Ioo S := by rw [← interior_boxIcc S]; exact interior_mono hMsub
  let e : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) := Homeomorph.neg (Fin k → ℝ)
  let M' : Set (Fin k → ℝ) := e ⁻¹' M; have he_val : ∀ z : Fin k → ℝ, e z = -z := fun _ ↦ rfl
  have hMF' : M' = ⋃ B ∈ F.image negBox, Box.Icc B := by
    ext x
    simp only [M', Set.mem_preimage, he_val, hMF, Set.mem_iUnion, Finset.mem_image, exists_prop]
    exact ⟨fun ⟨B, hBF, hxB⟩ ↦
        ⟨negBox B, ⟨B, hBF, rfl⟩, by rw [← neg_preimage_boxIcc B]; exact hxB⟩,
      fun ⟨_, ⟨B, hBF, rfl⟩, hxB⟩ ↦ ⟨B, hBF, by rw [← neg_preimage_boxIcc B] at hxB; exact hxB⟩⟩
  have hint' : interior M' = e ⁻¹' interior M := (e.preimage_interior M).symm
  have hMreg' : M' = closure (interior M') := by
    rw [hint', ← e.preimage_closure]; exact congr_arg (e ⁻¹' ·) hMreg
  have hMsub' : M' ⊆ Box.Icc (negBox S) := by
    rw [← neg_preimage_boxIcc]; exact Set.preimage_mono hMsub
  have hloc' : ∀ x ∈ frontier M' ∩ Box.Ioo (negBox S),
      ∃ R : Box (Fin k), x ∈ Box.Ioo R ∧ ∃ B : Box (Fin k), Box.Icc R ∩ M' = Box.Icc B := by
    intro x ⟨hxFr, hxS⟩
    have hxFr' : -x ∈ frontier M := by change x ∈ e ⁻¹' frontier M; rwa [e.preimage_frontier M]
    have hxS' : -x ∈ Box.Ioo S := by rw [← neg_preimage_boxIoo S] at hxS; exact hxS
    obtain ⟨R, hxR, B, hB⟩ := hloc (-x) ⟨hxFr', hxS'⟩
    refine ⟨negBox R, by rw [← neg_preimage_boxIoo R]; exact hxR, negBox B, ?_⟩
    rw [← neg_preimage_boxIcc R, ← neg_preimage_boxIcc B]
    change (e ⁻¹' Box.Icc R) ∩ (e ⁻¹' M) = e ⁻¹' Box.Icc B; rw [← Set.preimage_inter, hB]
  intro x hx
  obtain ⟨δ, hδpos, hconst⟩ := segLow_local_const hMF' hMreg' hMsub' hloc' i (-x)
    (by rw [hint']; exact show -(-x) ∈ interior M by simpa using hx)
  refine ⟨δ, hδpos, fun y hy hdist ↦ ?_⟩
  have hy' : -y ∈ interior M' := by rw [hint']; exact show -(-y) ∈ interior M by simpa using hy
  have heq := hconst (-y) hy' fun j ↦ by
    have hsub : (-y) j - (-x) j = -(y j - x j) := by simp; ring
    rw [hsub, abs_neg]; exact hdist j
  rw [segHigh_eq_neg_segLow hUsub hy, segHigh_eq_neg_segLow hUsub hx]
  change -segLow (e ⁻¹' interior M) i (-y) = -segLow (e ⁻¹' interior M) i (-x); rw [← hint', heq]

private lemma const_of_locally_const_on_connected {U : Set (Fin k → ℝ)} (hU : IsConnected U)
    (f : (Fin k → ℝ) → ℝ)
    (hloc : ∀ x ∈ U, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ U, (∀ j, |y j - x j| < δ) → f y = f x) :
    ∀ x ∈ U, ∀ y ∈ U, f y = f x := by
  intro x₀ hx₀; choose δ hδ using fun x : U ↦ hloc x.1 x.2
  have hball : ∀ x : U, ∀ y ∈ U, y ∈ Metric.ball x.1 (δ x) → f y = f x.1 := fun x y hy h ↦
    (hδ x).2 y hy fun j ↦ by
      simpa [Real.dist_eq] using (dist_pi_lt_iff (hδ x).1).mp (Metric.mem_ball.mp h) j
  let W₁ := ⋃ x : {x : U // f x.1 = f x₀}, Metric.ball x.1.1 (δ x.1)
  let W₂ := ⋃ x : {x : U // f x.1 ≠ f x₀}, Metric.ball x.1.1 (δ x.1)
  have hcov : U ⊆ W₁ ∪ W₂ := fun y hy ↦ by
    by_cases hEq : f y = f x₀
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨⟨y, hy⟩, hEq⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩).1⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨y, hy⟩, hEq⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩).1⟩)
  intro y hy
  have hyW₁ : y ∈ W₁ := by
    by_contra hnot
    obtain ⟨z, hzU, hz₁, hz₂⟩ := hU.2 W₁ W₂ (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
      (isOpen_iUnion fun _ ↦ Metric.isOpen_ball) hcov
      ⟨x₀, hx₀, Set.mem_iUnion.mpr ⟨⟨⟨x₀, hx₀⟩, rfl⟩, Metric.mem_ball_self (hδ ⟨x₀, hx₀⟩).1⟩⟩
      ⟨y, hy, (hcov hy).resolve_left hnot⟩
    obtain ⟨⟨x₁, hx₁⟩, hzx₁⟩ := Set.mem_iUnion.mp hz₁
    obtain ⟨⟨x₂, hx₂⟩, hzx₂⟩ := Set.mem_iUnion.mp hz₂
    exact hx₂ ((hball x₂ z hzU hzx₂).symm.trans ((hball x₁ z hzU hzx₁).trans hx₁))
  obtain ⟨⟨x₁, hx₁⟩, hyx₁⟩ := Set.mem_iUnion.mp hyW₁
  exact (hball x₁ y hy hyx₁).trans hx₁

/-- Core form of Lemma `\label{lem:kdimbasic}`: if `M ⊆ Box.Icc S` is a regular-closed finite
union of closed `k`-boxes with connected nonempty interior, and at every interior frontier point
`x ∈ frontier M ∩ Box.Ioo S` some box neighborhood intersects `M` in a `k`-box, then `M` is a
single `k`-box. -/
theorem isBox_of_locally_box_in_box {S : Box (Fin k)} {F : Finset (Box (Fin k))}
    {M : Set (Fin k → ℝ)} (hMF : M = ⋃ B ∈ F, Box.Icc B)
    (hMreg : M = closure (interior M)) (hMconn : IsConnected (interior M)) (hMsub : M ⊆ Box.Icc S)
    (hloc : ∀ x ∈ frontier M ∩ Box.Ioo S,
      ∃ R : Box (Fin k), x ∈ Box.Ioo R ∧ ∃ B : Box (Fin k), Box.Icc R ∩ M = Box.Icc B) :
    ∃ B : Box (Fin k), M = Box.Icc B := by
  have hUsub : interior M ⊆ Box.Ioo S := by rw [← interior_boxIcc S]; exact interior_mono hMsub
  obtain ⟨x₀, hx₀⟩ := hMconn.1
  have hlow_const : ∀ i : Fin k, ∀ y ∈ interior M,
      segLow (interior M) i y = segLow (interior M) i x₀ := fun i ↦
    const_of_locally_const_on_connected hMconn _ (segLow_local_const hMF hMreg hMsub hloc i) x₀ hx₀
  have hhigh_const : ∀ i : Fin k, ∀ y ∈ interior M,
      segHigh (interior M) i y = segHigh (interior M) i x₀ := fun i ↦
    const_of_locally_const_on_connected hMconn _ (segHigh_local_const hMF hMreg hMsub hloc i) x₀ hx₀
  let B : Box (Fin k) := ⟨fun i ↦ segLow (interior M) i x₀, fun i ↦ segHigh (interior M) i x₀,
    fun i ↦ (segLow_props (i := i) isOpen_interior hUsub hx₀).2.1.trans
      (segHigh_props (i := i) isOpen_interior hUsub hx₀).2.1⟩
  have hint_eq : interior M = Box.Ioo B := Set.Subset.antisymm
    (fun y hy ↦ mem_boxIoo_iff.mpr fun i ↦
      ⟨by dsimp [B]; rw [← hlow_const i y hy]
          exact (segLow_props (i := i) isOpen_interior hUsub hy).2.1,
       by dsimp [B]; rw [← hhigh_const i y hy]
          exact (segHigh_props (i := i) isOpen_interior hUsub hy).2.1⟩)
    fun z hz ↦ by
      have hstep : ∀ r : ℕ, r ≤ k →
          (fun j : Fin k ↦ if j.1 < r then z j else x₀ j) ∈ interior M := fun r ↦ by
        induction r with
        | zero => intro _; simpa using hx₀
        | succ r ih =>
          intro hr; have hw := ih (by omega); let i₀ : Fin k := ⟨r, by omega⟩
          have hupd : (fun j : Fin k ↦ if j.1 < r + 1 then z j else x₀ j) =
              Function.update (fun j : Fin k ↦ if j.1 < r then z j else x₀ j) i₀ (z i₀) := by
            ext j; by_cases hj : j = i₀
            · subst hj; simp [i₀]
            · have : (j.1 < r + 1) ↔ (j.1 < r) := by
                have : j.1 ≠ r := fun h ↦ hj (Fin.ext h); omega
              simp [hj, this]
          rw [hupd]; have hzi := mem_boxIoo_iff.mp hz i₀
          by_cases hle : z i₀ ≤ (if i₀.1 < r then z i₀ else x₀ i₀)
          · exact (segLow_props (i := i₀) isOpen_interior hUsub hw).2.2.1 (z i₀)
              ⟨(hlow_const i₀ _ hw).symm ▸ hzi.1, hle⟩
          · exact (segHigh_props (i := i₀) isOpen_interior hUsub hw).2.2 (z i₀)
              ⟨le_of_not_ge hle, (hhigh_const i₀ _ hw).symm ▸ hzi.2⟩
      convert hstep k le_rfl using 1; ext j; simp [j.isLt]
  exact ⟨B, by rw [hMreg, hint_eq, closure_boxIoo]⟩

/-- Lemma `\label{lem:kdimbasic}`: let $M \subseteq \mathbb{R}^k$ be a rectangular polyhedron
(homeomorphic to $[-1, 1]^k$ and a finite union of closed $k$-dimensional rectangles). If for every
$x \in \partial M$ and all sufficiently small $k$-dimensional rectangles $R$ centered at $x$,
$R \cap M$ is a $k$-dimensional rectangle, then $M$ is a $k$-dimensional rectangle. -/
theorem isBox_of_locally_box {M : Set (Fin k → ℝ)}
    (hhomeo : Nonempty (M ≃ₜ Box.Icc (unitBox k)))
    (hfin : ∃ F : Finset (Box (Fin k)), M = ⋃ B ∈ F, Box.Icc B)
    (hloc : ∀ x ∈ frontier M, ∃ δ : ℝ, 0 < δ ∧ ∀ R : Box (Fin k),
      (∀ i : Fin k, (R.lower i + R.upper i) / 2 = x i) →
      (∀ i : Fin k, R.upper i - R.lower i < δ) → ∃ B : Box (Fin k), Box.Icc R ∩ M = Box.Icc B) :
    ∃ B : Box (Fin k), M = Box.Icc B := by
  classical
  obtain ⟨F, hMF⟩ := hfin; obtain ⟨e⟩ := hhomeo
  have hMconn_set : IsConnected M := by
    have hunit : IsConnected (Box.Icc (unitBox k)) :=
      closure_boxIoo (unitBox k) ▸ (isConnected_boxIoo_hd (unitBox k)).closure
    have : ConnectedSpace (Box.Icc (unitBox k)) := isConnected_iff_connectedSpace.mp hunit
    have hsubM : IsConnected (Set.univ : Set M) := by
      have := (isConnected_univ (α := Box.Icc (unitBox k))).image e.symm
        e.symm.continuous.continuousOn
      rwa [Set.image_univ, e.symm.surjective.range_eq] at this
    simpa [Set.image_univ, Subtype.range_coe] using
      hsubM.image Subtype.val continuous_subtype_val.continuousOn
  have hMclosed : IsClosed M :=
    hMF.symm ▸ F.finite_toSet.isClosed_biUnion fun B _ ↦ (Box.isCompact_Icc B).isClosed
  have hMreg : M = closure (interior M) := Set.Subset.antisymm
    (hMF.symm ▸ Set.iUnion₂_subset fun B hBF ↦ by
      rw [← closure_boxIoo B]
      exact closure_mono (interior_maximal (fun z hz ↦
        hMF.symm ▸ Set.mem_biUnion hBF (Box.Ioo_subset_Icc B hz)) (isOpen_boxIoo_hd B)))
    (hMclosed.closure_subset_iff.mpr interior_subset)
  have hFne : F.Nonempty := by
    obtain ⟨_, hx⟩ := hMconn_set.1
    obtain ⟨B, hBF, -⟩ := Set.mem_iUnion₂.mp (hMF ▸ hx); exact ⟨B, hBF⟩
  let S : Box (Fin k) := ⟨fun i ↦ (F.image fun B ↦ B.lower i).min' (hFne.image _) - 1,
    fun i ↦ (F.image fun B ↦ B.upper i).max' (hFne.image _) + 1, fun i ↦ by
      obtain ⟨B, hBF⟩ := hFne
      linarith [Finset.min'_le (F.image fun B ↦ B.lower i) _ (Finset.mem_image_of_mem _ hBF),
        Finset.le_max' (F.image fun B ↦ B.upper i) _ (Finset.mem_image_of_mem _ hBF),
        B.lower_lt_upper i]⟩
  have hMsub : M ⊆ Box.Icc S := hMF.symm ▸ Set.iUnion₂_subset fun B hBF x hx ↦
    mem_boxIcc_iff.mpr fun i ↦ by
      have hxi := mem_boxIcc_iff.mp hx i
      have h1 := Finset.min'_le (F.image fun B ↦ B.lower i) _ (Finset.mem_image_of_mem _ hBF)
      have h2 := Finset.le_max' (F.image fun B ↦ B.upper i) _ (Finset.mem_image_of_mem _ hBF)
      exact ⟨by dsimp [S]; linarith, by dsimp [S]; linarith⟩
  have hloc_one : ∀ x ∈ frontier M,
      ∃ R : Box (Fin k), x ∈ Box.Ioo R ∧ ∃ B : Box (Fin k), Box.Icc R ∩ M = Box.Icc B := by
    intro x hxFr; obtain ⟨δ, hδpos, hR⟩ := hloc x hxFr
    let R : Box (Fin k) := ⟨fun i ↦ x i - δ / 3, fun i ↦ x i + δ / 3, fun _ ↦ by linarith⟩
    exact ⟨R, mem_boxIoo_iff.mpr fun _ ↦ by dsimp [R]; constructor <;> linarith,
      hR R (fun _ ↦ by dsimp [R]; ring) (fun _ ↦ by dsimp [R]; linarith)⟩
  have hIntConn : IsConnected (interior M) := by
    refine ⟨?_, fun V₁ V₂ hV₁ hV₂ hcov hne₁ hne₂ ↦ ?_⟩
    · by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨x, hx⟩ := hMconn_set.1; rw [hMreg, hemp, closure_empty] at hx; exact hx
    · by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
      let W₁ := closure (interior M ∩ V₁); let W₂ := closure (interior M ∩ V₂)
      have hWcov : M ⊆ W₁ ∪ W₂ := by
        rw [hMreg, ← closure_union]
        exact closure_mono fun z hz ↦
          (hcov hz).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩)
      have hWinter : (M ∩ (W₁ ∩ W₂)).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        rcases isPreconnected_iff_subset_of_disjoint_closed.mp hMconn_set.2 W₁ W₂
          isClosed_closure isClosed_closure hWcov hemp with h1 | h2
        · obtain ⟨z, hz, hz2⟩ := hne₂
          have hm : z ∈ M ∩ (W₁ ∩ W₂) :=
            ⟨interior_subset hz, h1 (interior_subset hz), subset_closure ⟨hz, hz2⟩⟩
          rw [hemp] at hm; exact hm
        · obtain ⟨z, hz, hz1⟩ := hne₁
          have hm : z ∈ M ∩ (W₁ ∩ W₂) :=
            ⟨interior_subset hz, subset_closure ⟨hz, hz1⟩, h2 (interior_subset hz)⟩
          rw [hemp] at hm; exact hm
      obtain ⟨x, hxM, hxW₁, hxW₂⟩ := hWinter
      obtain ⟨R, hxR, B, hB⟩ : ∃ R : Box (Fin k), x ∈ Box.Ioo R ∧
          ∃ B : Box (Fin k), Box.Icc R ∩ M = Box.Icc B := by
        by_cases hxInt : x ∈ interior M
        · obtain ⟨R, hxR, hRsub⟩ := exists_boxIoo_subset_of_isOpen_hd isOpen_interior hxInt
          exact ⟨R, hxR, R, Set.inter_eq_left.mpr (by
            rw [← closure_boxIoo R]
            exact hMclosed.closure_subset_iff.mpr (hRsub.trans interior_subset))⟩
        · exact hloc_one x ⟨subset_closure hxM, hxInt⟩
      have hBint : Box.Ioo R ∩ interior M = Box.Ioo B := Set.Subset.antisymm
        (fun z ⟨hzR, hzInt⟩ ↦ by
          have hsub : Box.Ioo R ∩ interior M ⊆ Box.Icc R ∩ M :=
            fun w hw ↦ ⟨Box.Ioo_subset_Icc R hw.1, interior_subset hw.2⟩
          have hzU := interior_maximal hsub
            ((isOpen_boxIoo_hd R).inter isOpen_interior) ⟨hzR, hzInt⟩
          rwa [hB, interior_boxIcc] at hzU)
        fun z hzB ↦ ⟨boxIoo_mono_hd (hB ▸ Set.inter_subset_left) hzB,
          interior_maximal (fun w hw ↦ (hB.symm ▸ Box.Ioo_subset_Icc B hw).2)
            (isOpen_boxIoo_hd B) hzB⟩
      have hBne₁ : (Box.Ioo B ∩ V₁).Nonempty :=
        let ⟨z, hzR, hzInt, hz1⟩ := mem_closure_iff.mp hxW₁ (Box.Ioo R) (isOpen_boxIoo_hd R) hxR
        ⟨z, hBint ▸ ⟨hzR, hzInt⟩, hz1⟩
      have hBne₂ : (Box.Ioo B ∩ V₂).Nonempty :=
        let ⟨z, hzR, hzInt, hz2⟩ := mem_closure_iff.mp hxW₂ (Box.Ioo R) (isOpen_boxIoo_hd R) hxR
        ⟨z, hBint ▸ ⟨hzR, hzInt⟩, hz2⟩
      obtain ⟨z, hzB, hz1, hz2⟩ := (isConnected_boxIoo_hd B).2 V₁ V₂ hV₁ hV₂
        (fun z hz ↦ hcov (hBint.symm ▸ hz).2) hBne₁ hBne₂
      have hm : z ∈ interior M ∩ (V₁ ∩ V₂) := ⟨(hBint.symm ▸ hzB).2, hz1, hz2⟩
      rw [hdisj] at hm; exact hm
  exact isBox_of_locally_box_in_box hMF hMreg hIntConn hMsub fun x hx ↦ hloc_one x hx.1

end RectangularPolyhedronLemma

/-! ### 3. Tree-Partition Level Structure, and Erratum #3 -/

section MaximalSurfacesHigherDim

variable {m : ℕ}

private lemma boxIcc_inter_eq_Icc_hd {n : ℕ} (P R : Box (Fin n)) :
    Box.Icc P ∩ Box.Icc R =
      Set.Icc (fun i ↦ max (P.lower i) (R.lower i)) (fun i ↦ min (P.upper i) (R.upper i)) := by
  ext y
  simp only [Set.mem_inter_iff, mem_boxIcc_iff, Set.mem_Icc, Pi.le_def, max_le_iff, le_min_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩⟩

private lemma boxIoo_eq_inter_of_boxIcc_eq_inter_hd {n : ℕ} {P R Q : Box (Fin n)}
    (h : Box.Icc P ∩ Box.Icc R = Box.Icc Q) : Box.Ioo Q = Box.Ioo P ∩ Box.Ioo R := by
  rw [← interior_boxIcc Q, ← h, interior_inter, interior_boxIcc P, interior_boxIcc R]

private lemma upper_eq_iff_of_boxIcc_inter_hd {n : ℕ} {B Q R : Box (Fin n)}
    (hIcc : Box.Icc B = Box.Icc Q ∩ Box.Icc R) {i : Fin n} {d : ℝ} (hlt : d < R.upper i) :
    B.upper i = d ↔ Q.upper i = d := by
  have hb := (Set.Icc_eq_Icc_iff fun j ↦ (B.lower_lt_upper j).le).mp
    (boxIcc_inter_eq_Icc_hd Q R ▸ hIcc)
  have hmin : B.upper i = min (Q.upper i) (R.upper i) := congr_fun hb.2 i
  rw [hmin]; constructor
  · intro h; rcases min_cases (Q.upper i) (R.upper i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · intro h; rw [h, min_eq_left hlt.le]

/-- Localizing a minimal locally regulated partition `P` of `R` at `x ∈ Box.Ioo R` yields an
arbitrarily small subbox `R_s ≤ R` around `x` on which `restrictFinset P R_s` is a minimal
locally regulated partition about `x` and `Box.Icc R_s` is disjoint from every box of `P` not
containing `x`. -/
theorem exists_restrict_isMinimalAbout_disjoint {n : ℕ} {R : Box (Fin n)}
    {P : Finset (Box (Fin n))} (hmin : IsMinimalLocallyRegulated R P)
    {x : Fin n → ℝ} (hxR : x ∈ Box.Ioo R) {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ R_s ≤ R, x ∈ Box.Ioo R_s ∧
      (∀ i : Fin n, x i - r_max < R_s.lower i ∧ R_s.upper i < x i + r_max) ∧
      IsMinimalAbout R_s x (restrictFinset P R_s) ∧
      ∀ Q ∈ P, x ∉ Box.Icc Q → Disjoint (Box.Icc R_s) (Box.Icc Q) := by
  classical
  obtain ⟨hpart, hminpt⟩ := isMinimalLocallyRegulated_def R P ▸ hmin
  obtain ⟨ε₀, hε₀pos, hfar⟩ := exists_box_avoid_radius_hd P x
  let G : Finset ℝ := {ε₀, r_max} ∪
    Finset.univ.biUnion fun i : Fin n ↦ {x i - R.lower i, R.upper i - x i}
  obtain ⟨r, hrpos, hrgap⟩ := exists_gap_gt_hd G 0
  have hr_ε₀ : r < ε₀ := by linarith [hrgap ε₀ (by simp [G]) hε₀pos]
  have hr_max' : r < r_max := by linarith [hrgap r_max (by simp [G]) hr_max]
  let R₀ : Box (Fin n) := ⟨fun i ↦ x i - r, fun i ↦ x i + r, fun _ ↦ by linarith⟩
  have hR₀_le : R₀ ≤ R := Box.le_iff_bounds.mpr ⟨fun i ↦ by
    have := hrgap (x i - R.lower i) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, by simp⟩)) (sub_pos.mpr (mem_boxIoo_iff.mp hxR i).1)
    dsimp [R₀]; linarith, fun i ↦ by
    have := hrgap (R.upper i - x i) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, by simp⟩)) (sub_pos.mpr (mem_boxIoo_iff.mp hxR i).2)
    dsimp [R₀]; linarith⟩
  have hxR₀ : x ∈ Box.Ioo R₀ := mem_boxIoo_iff.mpr fun _ ↦ by dsimp [R₀]; constructor <;> linarith
  have hdisj₀ : ∀ Q ∈ P, x ∉ Box.Icc Q → Disjoint (Box.Icc R₀) (Box.Icc Q) := fun Q hQP hnot ↦
    Set.disjoint_left.mpr fun y hyR₀ hyQ ↦ hfar Q hQP hnot y (fun i ↦ by
      have hyi := mem_boxIcc_iff.mp hyR₀ i
      dsimp [R₀] at hyi; rw [abs_le]; constructor <;> linarith) hyQ
  have hpart₀ : IsLocallyRegulatedPartition R₀ (restrictFinset P R₀) := by
    rw [isLocallyRegulatedPartition_def, isLocallyRegulatedCover_def]
    refine ⟨Set.Subset.antisymm (Set.iUnion₂_subset fun B hB ↦
        let ⟨_, _, hIcc⟩ := mem_restrictFinset_iff.mp hB; hIcc ▸ Set.inter_subset_right)
      fun y hyR₀ ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
    · obtain ⟨Q, hQP, hyQ⟩ := Set.mem_iUnion₂.mp
        (hpart.isCover.biUnion_Icc.symm ▸ Box.le_iff_Icc.mp hR₀_le hyR₀)
      have hxQ : x ∈ Box.Icc Q := by
        by_contra hnot; exact Set.disjoint_left.mp (hdisj₀ Q hQP hnot) hyR₀ hyQ
      obtain ⟨B, hB, -⟩ := exists_interBox_of_mem_boxIoo hxQ hxR₀
      have hIcc := interBox_eq_some_iff.mp hB
      exact Set.mem_biUnion (mem_restrictFinset_iff.mpr ⟨Q, hQP, hIcc⟩) (hIcc.symm ▸ ⟨hyQ, hyR₀⟩)
    · obtain ⟨Q₁, hQ₁, hIcc₁⟩ := mem_restrictFinset_iff.mp hB₁
      obtain ⟨Q₂, hQ₂, hIcc₂⟩ := mem_restrictFinset_iff.mp hB₂
      have hQne : Q₁ ≠ Q₂ := by rintro rfl; exact hne (Box.Icc.injective (hIcc₁.trans hIcc₂.symm))
      change Disjoint (Box.Ioo B₁) (Box.Ioo B₂)
      rw [boxIoo_eq_inter_of_boxIcc_eq_inter_hd hIcc₁.symm,
        boxIoo_eq_inter_of_boxIcc_eq_inter_hd hIcc₂.symm]
      exact (hpart.pairwiseDisjoint hQ₁ hQ₂ hQne).mono Set.inter_subset_left Set.inter_subset_left
  obtain ⟨R_s, hRs_le₀, hxRs, hpart_s, hab_s, -, hPN_s, hBV_s, hBR_s⟩ :=
    exists_restrict_isAbout_of_partition hpart₀ hxR₀
  have hrf_eq : restrictFinset (restrictFinset P R₀) R_s = restrictFinset P R_s := by
    ext B; simp only [mem_restrictFinset_iff]; constructor
    · rintro ⟨_, ⟨Q, hQP, hIcc₀⟩, hIcc⟩
      exact ⟨Q, hQP, by
        rw [hIcc, hIcc₀, Set.inter_assoc, Set.inter_eq_right.mpr (Box.le_iff_Icc.mp hRs_le₀)]⟩
    · rintro ⟨Q, hQP, hIcc⟩
      have hxQ : x ∈ Box.Icc Q := by
        by_contra hnot
        exact Set.disjoint_left.mp (hdisj₀ Q hQP hnot)
          (Box.le_iff_Icc.mp hRs_le₀ (hIcc ▸ Box.lower_mem_Icc B).2) (hIcc ▸ Box.lower_mem_Icc B).1
      obtain ⟨B₀, hB₀, -⟩ := exists_interBox_of_mem_boxIoo hxQ hxR₀
      have hIcc₀ := interBox_eq_some_iff.mp hB₀
      exact ⟨B₀, ⟨Q, hQP, hIcc₀⟩, by
        rw [hIcc, hIcc₀, Set.inter_assoc, Set.inter_eq_right.mpr (Box.le_iff_Icc.mp hRs_le₀)]⟩
  rw [hrf_eq] at hpart_s hab_s hPN_s hBV_s hBR_s
  have hPN₀ : partitionNum (restrictFinset P R₀ : Set (Box (Fin n))) x =
      partitionNum (P : Set (Box (Fin n))) x := by
    rw [partitionNum_finset, partitionNum_finset]
    refine Finset.card_bij
      (fun B hB ↦ (mem_restrictFinset_iff.mp (Finset.mem_filter.mp hB).1).choose)
      (fun B hB ↦ let h := (mem_restrictFinset_iff.mp (Finset.mem_filter.mp hB).1).choose_spec
        Finset.mem_filter.mpr ⟨h.1, (h.2 ▸ (Finset.mem_filter.mp hB).2).1⟩)
      (fun B₁ hB₁ B₂ hB₂ hEq ↦ by
        have h1 := (mem_restrictFinset_iff.mp (Finset.mem_filter.mp hB₁).1).choose_spec
        have h2 := (mem_restrictFinset_iff.mp (Finset.mem_filter.mp hB₂).1).choose_spec
        rw [hEq] at h1; exact Box.Icc.injective (h1.2.trans h2.2.symm))
      fun Q hQ ↦ by
        obtain ⟨hQP, hxQ⟩ := Finset.mem_filter.mp hQ
        obtain ⟨B, hB, hxB⟩ := exists_interBox_of_mem_boxIoo hxQ hxR₀
        have hIcc := interBox_eq_some_iff.mp hB
        have hBmem : B ∈ restrictFinset P R₀ := mem_restrictFinset_iff.mpr ⟨Q, hQP, hIcc⟩
        refine ⟨B, Finset.mem_filter.mpr ⟨hBmem, hxB⟩, ?_⟩
        have hspec := (mem_restrictFinset_iff.mp hBmem).choose_spec
        by_contra hne; obtain ⟨mid, hmid⟩ := exists_mem_boxIoo B
        exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hspec.1 hQP hne)
          (boxIoo_eq_inter_of_boxIcc_eq_inter_hd hspec.2.symm ▸ hmid).1
          (boxIoo_eq_inter_of_boxIcc_eq_inter_hd hIcc.symm ▸ hmid).1
  have hBV₀ : boundaryVecs (restrictFinset P R₀ : Set (Box (Fin n))) x =
      boundaryVecs (P : Set (Box (Fin n))) x := by
    ext i
    simp only [mem_boundaryVecs_iff, isBoundaryVec_def, Finset.mem_coe, mem_restrictFinset_iff]
    exact ⟨fun ⟨B, ⟨Q, hQP, hIcc⟩, hxB, hne⟩ ↦
        ⟨Q, hQP, (hIcc ▸ hxB).1, by rwa [← boundaryIncidence_eq_of_boxIcc_inter hIcc hxR₀ i]⟩,
      fun ⟨Q, hQP, hxQ, hne⟩ ↦
        let ⟨B, hB, hxB⟩ := exists_interBox_of_mem_boxIoo hxQ hxR₀
        ⟨B, ⟨Q, hQP, interBox_eq_some_iff.mp hB⟩, hxB,
          by rwa [boundaryIncidence_eq_of_boxIcc_inter (interBox_eq_some_iff.mp hB) hxR₀ i]⟩⟩
  have hRs_bd := Box.le_iff_bounds.mp hRs_le₀
  exact ⟨R_s, hRs_le₀.trans hR₀_le, hxRs,
    fun i ↦ ⟨by have := hRs_bd.1 i; dsimp [R₀] at this; linarith,
      by have := hRs_bd.2 i; dsimp [R₀] at this; linarith⟩,
    (isMinimalAbout_def _ _ _).mpr ⟨hpart_s, hab_s, by
      rw [hPN_s, hPN₀, hBR_s, boundaryRank_def, hBV₀, ← boundaryRank_def]; exact hminpt x hxR⟩,
    fun Q hQP hnot ↦ (hdisj₀ Q hQP hnot).mono_left (Box.le_iff_Icc.mp hRs_le₀)⟩

private lemma halfBox_face_union {R : Box (Fin (m + 1))} {x : Fin (m + 1) → ℝ}
    (hx : x ∈ Box.Ioo R) {Q : Box (Fin (m + 1))} {j : Fin (m + 1)} (hj : j ≠ Fin.last m)
    (hQlo : Q.lower j = R.lower j) (hQup : Q.upper j = R.upper j) :
    Box.Icc ((halfBoxPos R x hx Q j).face (Fin.last m)) ∪
        Box.Icc ((halfBoxNeg R x hx Q j).face (Fin.last m)) =
      Box.Icc (Q.face (Fin.last m)) := by
  have hxj := mem_boxIoo_iff.mp hx j; ext y
  simp only [Set.mem_union, mem_boxIcc_iff, box_face_last_lower, box_face_last_upper,
    halfBoxPos_lower, halfBoxPos_upper, halfBoxNeg_lower, halfBoxNeg_upper]
  constructor
  · rintro (h | h) i <;> (have hi := h i; by_cases heq : i.castSucc = j)
    · simp only [heq, ↓reduceIte] at hi; rw [heq, hQlo, hQup]; exact ⟨by linarith, hi.2⟩
    · simpa [heq] using hi
    · simp only [heq, ↓reduceIte] at hi; rw [heq, hQlo, hQup]; exact ⟨hi.1, by linarith⟩
    · simpa [heq] using hi
  · intro hy; obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    by_cases hle : x j₀.castSucc ≤ y j₀
    · refine Or.inl fun i ↦ ?_; by_cases hi : i = j₀
      · subst hi; simp only [↓reduceIte]; exact ⟨hle, hQup ▸ (hy i).2⟩
      · simpa [show i.castSucc ≠ j₀.castSucc from fun h ↦ hi (Fin.castSucc_inj.mp h)] using hy i
    · refine Or.inr fun i ↦ ?_; by_cases hi : i = j₀
      · subst hi; simp only [↓reduceIte]; exact ⟨hQlo ▸ (hy i).1, le_of_not_ge hle⟩
      · simpa [show i.castSucc ≠ j₀.castSucc from fun h ↦ hi (Fin.castSucc_inj.mp h)] using hy i

/-- For any canonical tree partition `treePartition R x hx idx T` with injective `idx`:
- if `Fin.last m ∉ Set.range idx`, then `levelBelowN` at `x (Fin.last m)` is empty;
- if `Fin.last m ∈ Set.range idx`, then `levelUnionN` at `x (Fin.last m)` is a single `m`-box
  `Box.Icc C`, matching `R.face (Fin.last m)` when `idx 0 = Fin.last m` and hitting `x (idx 0)`
  when `idx 0 ≠ Fin.last m`. -/
theorem levelUnionN_treePartition {k : ℕ} (R : Box (Fin (m + 1))) (x : Fin (m + 1) → ℝ)
    (hx : x ∈ Box.Ioo R) {idx : Fin k → Fin (m + 1)} (hidx : Function.Injective idx)
    (T : LabelledFullSimpleTree k) :
    (Fin.last m ∉ Set.range idx →
      levelBelowN (treePartition R x hx idx T) (x (Fin.last m)) = ∅) ∧
    (Fin.last m ∈ Set.range idx →
      ∃ C : Box (Fin m),
        levelUnionN (treePartition R x hx idx T) (x (Fin.last m)) = Box.Icc C ∧
        (∀ hk : 0 < k, idx ⟨0, hk⟩ = Fin.last m → C = R.face (Fin.last m)) ∧
        (∀ hk : 0 < k, ∀ j₀ : Fin m, idx ⟨0, hk⟩ = j₀.castSucc →
          C.lower j₀ = x j₀.castSucc ∨ C.upper j₀ = x j₀.castSucc)) := by
  classical
  induction T with
  | root =>
    refine ⟨fun _ ↦ ?_, fun ⟨ℓ, _⟩ ↦ ℓ.elim0⟩
    rw [treePartition_root]; ext Q
    simp only [mem_levelBelowN_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hup⟩; linarith [(mem_boxIoo_iff.mp hx (Fin.last m)).2]
  | @extend k' T' leaf ih =>
    have hidx' : Function.Injective (idx ∘ Fin.castSucc) := hidx.comp (Fin.castSucc_injective k')
    obtain ⟨ih_not, ih_in⟩ := ih hidx'
    set j := idx (Fin.last k')
    set Q := treeBox R x hx (idx ∘ Fin.castSucc) T' leaf
    set Ppos := halfBoxPos R x hx Q j; set Pneg := halfBoxNeg R x hx Q j
    have hPart := treePartition_extend R x hx hidx T' leaf
    have hQmem : Q ∈ treePartition R x hx (idx ∘ Fin.castSucc) T' :=
      mem_treePartition_iff.mpr ⟨leaf, rfl⟩
    have hmin' := isMinimalAbout_treePartition R x hx hidx' T'
    have hQcoords :=
      (coords_of_boundaryIncidence hmin'.isPartition.isCover hmin'.isAbout hQmem j).2.2
        ((boundaryIncidence_treeBox_eq R x hx hidx' T' leaf).2 j
          fun ⟨ℓ', hEq⟩ ↦ Fin.castSucc_ne_last ℓ' (hidx hEq))
    have hrange_iff : Fin.last m ∈ Set.range idx ↔
        j = Fin.last m ∨ Fin.last m ∈ Set.range (idx ∘ Fin.castSucc) :=
      ⟨fun ⟨ℓ, hℓ⟩ ↦ Fin.lastCases (Or.inl ·) (fun ℓ' hℓ' ↦ Or.inr ⟨ℓ', hℓ'⟩) ℓ hℓ,
       fun h ↦ h.elim (fun h ↦ ⟨Fin.last k', h⟩) fun ⟨ℓ', hℓ'⟩ ↦ ⟨ℓ'.castSucc, hℓ'⟩⟩
    refine ⟨fun hnot ↦ ?_, fun hin ↦ ?_⟩
    · have hjne : j ≠ Fin.last m := fun h ↦ hnot (hrange_iff.mpr (Or.inl h))
      have hemp' := ih_not fun h ↦ hnot (hrange_iff.mpr (Or.inr h))
      ext B; simp only [mem_levelBelowN_iff, Finset.notMem_empty, iff_false, not_and]
      intro hB hBup; rw [hPart] at hB; simp only [Finset.mem_insert, Finset.mem_erase] at hB
      rcases hB with rfl | rfl | ⟨_, hB'⟩
      · change (halfBoxPos R x hx Q j).upper (Fin.last m) = x (Fin.last m) at hBup
        rw [halfBoxPos_upper, ite_eq_right_iff.mpr fun h ↦ absurd h hjne.symm] at hBup
        exact absurd (mem_levelBelowN_iff.mpr ⟨hQmem, hBup⟩) (by rw [hemp']; simp)
      · change (halfBoxNeg R x hx Q j).upper (Fin.last m) = x (Fin.last m) at hBup
        rw [halfBoxNeg_upper, ite_eq_right_iff.mpr fun h ↦ absurd h hjne.symm] at hBup
        exact absurd (mem_levelBelowN_iff.mpr ⟨hQmem, hBup⟩) (by rw [hemp']; simp)
      · exact absurd (mem_levelBelowN_iff.mpr ⟨hB', hBup⟩) (by rw [hemp']; simp)
    · rcases hrange_iff.mp hin with hjeq | hin'
      · have hemp' := ih_not fun ⟨ℓ', hℓ'⟩ ↦ Fin.castSucc_ne_last ℓ' (hidx (hℓ'.trans hjeq.symm))
        have hlb_eq : levelBelowN (treePartition R x hx idx (.extend T' leaf)) (x (Fin.last m)) =
            {Pneg} := by
          ext B; simp only [mem_levelBelowN_iff, Finset.mem_singleton]
          refine ⟨fun ⟨hB, hBup⟩ ↦ ?_, fun h ↦ h ▸ ⟨hPart.symm ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _), by simp [Pneg, halfBoxNeg_upper, hjeq.symm]⟩⟩
          rw [hPart] at hB; simp only [Finset.mem_insert, Finset.mem_erase] at hB
          rcases hB with rfl | rfl | ⟨_, hB'⟩
          · change (halfBoxPos R x hx Q j).upper (Fin.last m) = x (Fin.last m) at hBup
            rw [halfBoxPos_upper, ite_eq_left_iff.mpr fun h ↦ absurd hjeq.symm h, hjeq] at hBup
            linarith [(mem_boxIoo_iff.mp hx (Fin.last m)).2]
          · rfl
          · exact absurd (mem_levelBelowN_iff.mpr ⟨hB', hBup⟩) (by rw [hemp']; simp)
        refine ⟨Pneg.face (Fin.last m), by rw [levelUnionN_def, hlb_eq]; simp,
          fun hk h0 ↦ ?_, fun hk j₀ h0 ↦ ?_⟩
        · have hk'0 : k' = 0 := by simpa using (congr_arg Fin.val (hidx (h0.trans hjeq.symm))).symm
          subst hk'0; have hQR : Q = R := by cases T'; exact treeBox_root R x hx _ leaf
          refine box_ext (fun i ↦ by
            simp [Pneg, hQR, hjeq, halfBoxNeg_lower, Fin.castSucc_ne_last i]) fun i ↦ by
              simp [Pneg, hQR, hjeq, halfBoxNeg_upper, Fin.castSucc_ne_last i]
        · cases k' with
          | zero =>
            have h0eq : (⟨0, hk⟩ : Fin 1) = Fin.last 0 := Fin.ext rfl
            rw [h0eq] at h0; exact absurd (h0.symm.trans hjeq) (Fin.castSucc_ne_last j₀)
          | succ k'' =>
            have hbi0 := (boundaryIncidence_treeBox_eq R x hx hidx' T' leaf).1 0
            rw [show (idx ∘ Fin.castSucc) 0 = j₀.castSucc from h0] at hbi0
            have hne0 : boundaryIncidence Q x j₀.castSucc ≠ 0 := by
              rw [hbi0]
              rcases T'.leafLabelPath_zero_ne_zero leaf with h | h <;> rw [h] <;> norm_num
            have hQside : Q.lower j₀.castSucc = x j₀.castSucc ∨
                Q.upper j₀.castSucc = x j₀.castSucc := by
              rcases boundaryIncidence_mem_sign Q x j₀.castSucc with h | h | h
              · exact absurd h hne0
              · exact Or.inl (boundaryIncidence_eq_one_iff.mp h).symm
              · exact Or.inr (boundaryIncidence_eq_neg_one_iff.mp h).symm
            rw [box_face_last_lower, box_face_last_upper]
            simpa [Pneg, halfBoxNeg_lower, halfBoxNeg_upper, hjeq, Fin.castSucc_ne_last j₀]
              using hQside
      · have hjne : j ≠ Fin.last m := fun hEq ↦
          let ⟨ℓ', hℓ'⟩ := hin'; Fin.castSucc_ne_last ℓ' (hidx (hℓ'.trans hEq.symm))
        obtain ⟨C, hCeq, hC0, hCj⟩ := ih_in hin'
        have hLU_eq : levelUnionN (treePartition R x hx idx (.extend T' leaf)) (x (Fin.last m)) =
            levelUnionN (treePartition R x hx (idx ∘ Fin.castSucc) T') (x (Fin.last m)) := by
          rw [levelUnionN_def, levelUnionN_def]
          have hPpos_up : Ppos.upper (Fin.last m) = Q.upper (Fin.last m) := by
            simp [Ppos, halfBoxPos_upper, hjne.symm]
          have hPneg_up : Pneg.upper (Fin.last m) = Q.upper (Fin.last m) := by
            simp [Pneg, halfBoxNeg_upper, hjne.symm]
          have hfaceU := halfBox_face_union hx hjne hQcoords.1 hQcoords.2
          ext y; simp only [Set.mem_iUnion, mem_levelBelowN_iff, exists_prop]; constructor
          · rintro ⟨B, ⟨hB, hBup⟩, hyB⟩; rw [hPart] at hB
            simp only [Finset.mem_insert, Finset.mem_erase] at hB
            rcases hB with rfl | rfl | ⟨_, hB'⟩
            · exact ⟨Q, ⟨hQmem, hPpos_up ▸ hBup⟩, hfaceU ▸ Or.inl hyB⟩
            · exact ⟨Q, ⟨hQmem, hPneg_up ▸ hBup⟩, hfaceU ▸ Or.inr hyB⟩
            · exact ⟨B, ⟨hB', hBup⟩, hyB⟩
          · rintro ⟨B, ⟨hB', hBup⟩, hyB⟩
            by_cases hBQ : B = Q
            · subst hBQ; rcases hfaceU.symm ▸ hyB with hy1 | hy2
              · exact ⟨Ppos, ⟨hPart.symm ▸ Finset.mem_insert_self _ _, hPpos_up.trans hBup⟩, hy1⟩
              · exact ⟨Pneg, ⟨hPart.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                  hPneg_up.trans hBup⟩, hy2⟩
            · exact ⟨B, ⟨hPart.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hBQ, hB'⟩)), hBup⟩, hyB⟩
        have hk'pos : 0 < k' :=
          let ⟨ℓ', _⟩ := hin'; Nat.pos_of_ne_zero fun h ↦ (h ▸ ℓ').elim0
        exact ⟨C, hLU_eq.trans hCeq, fun _ h0 ↦ hC0 hk'pos h0, fun _ j₀ h0 ↦ hCj hk'pos j₀ h0⟩

/-- Theorem `\label{thm:maxsurface0}` (sharp local box version): in any minimal locally regulated
partition `P` of an `(m + 1)`-dimensional box `R`, every maximal surface `M` on level `d` is an
`m`-dimensional rectangle `Box.Icc B`. -/
theorem isBox_of_isMaximalSurfaceN {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))}
    (hmin : IsMinimalLocallyRegulated R P) {d : ℝ} {M : Set (Fin m → ℝ)}
    (hM : IsMaximalSurfaceN R P d M) :
    ∃ B : Box (Fin m), M = Box.Icc B := by
  classical
  have hpart : IsLocallyRegulatedPartition R P := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  obtain ⟨hlev, y₀, hy₀, rfl⟩ := (isMaximalSurfaceN_iff_connectedComponent R P d M).mp hM
  obtain ⟨hdlo, hdhi, _⟩ := isLevelN_def R P d ▸ hlev
  set M₀ : Set (Fin m → ℝ) := closure (connectedComponentIn (interior (levelUnionN P d)) y₀)
  have hM₀_int : interior M₀ = connectedComponentIn (interior (levelUnionN P d)) y₀ :=
    interior_closure_connectedComponentIn_hd (isClosed_levelUnionN P d) y₀
  have hM₀_reg : M₀ = closure (interior M₀) := by rw [hM₀_int]
  have hM₀_conn : IsConnected (interior M₀) := by
    rw [hM₀_int]; exact ⟨⟨y₀, mem_connectedComponentIn hy₀⟩, isPreconnected_connectedComponentIn⟩
  have hM₀_subU : M₀ ⊆ levelUnionN P d := (isClosed_levelUnionN P d).closure_subset_iff.mpr
    ((connectedComponentIn_subset _ _).trans interior_subset)
  have hM₀_subS : M₀ ⊆ Box.Icc (R.face (Fin.last m)) :=
    hM₀_subU.trans (Set.iUnion₂_subset fun Q hQ ↦ Box.le_iff_Icc.mp
      (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelowN_iff.mp hQ).1) (Fin.last m)))
  let F : Finset (Box (Fin m)) :=
    ((levelBelowN P d).filter fun Q ↦ Box.Icc (Q.face (Fin.last m)) ⊆ M₀).image
      (fun Q ↦ Q.face (Fin.last m))
  have hMF : M₀ = ⋃ B ∈ F, Box.Icc B := by
    refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun B hBF ↦
      let ⟨Q, hQ, hEq⟩ := Finset.mem_image.mp hBF; hEq ▸ (Finset.mem_filter.mp hQ).2)
    have hclF : IsClosed (⋃ B ∈ F, Box.Icc B) :=
      F.finite_toSet.isClosed_biUnion fun B _ ↦ (Box.isCompact_Icc B).isClosed
    rw [hM₀_reg]; refine hclF.closure_subset_iff.mpr fun y hy ↦ ?_; by_contra hnot
    obtain ⟨Bv, hyBv, hBvsub⟩ :=
      exists_boxIoo_subset_of_isOpen_hd (isOpen_interior.sdiff hclF) ⟨hy, hnot⟩
    obtain ⟨B', hB'im, w, hwBv, hwB'⟩ := open_box_meets_some_open_box_hd
      (B₀ := Bv) (S := (levelBelowN P d).image (fun Q ↦ Q.face (Fin.last m))) fun z hz ↦
        let ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp (hM₀_subU (interior_subset (hBvsub hz).1))
        Set.mem_biUnion (Finset.mem_image_of_mem _ hQ) hzQ
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hB'im
    have hQint : Box.Ioo (Q.face (Fin.last m)) ⊆ interior (levelUnionN P d) :=
      interior_maximal (fun z hz ↦ Set.mem_biUnion hQ (Box.Ioo_subset_Icc _ hz))
        (isOpen_boxIoo_hd _)
    have hcw : w ∈ connectedComponentIn (interior (levelUnionN P d)) y₀ := hM₀_int ▸ (hBvsub hwBv).1
    have hQIcc : Box.Icc (Q.face (Fin.last m)) ⊆ M₀ := by
      rw [← closure_boxIoo (Q.face (Fin.last m)), hM₀_reg, hM₀_int, connectedComponentIn_eq hcw]
      exact closure_mono ((isConnected_boxIoo_hd _).2.subset_connectedComponentIn hwB' hQint)
    exact (hBvsub hwBv).2 (Set.mem_biUnion (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨hQ, hQIcc⟩)) (Box.Ioo_subset_Icc _ hwB'))
  refine isBox_of_locally_box_in_box hMF hM₀_reg hM₀_conn hM₀_subS fun x ⟨hxFr, hxS⟩ ↦ ?_
  have hxM₀ : x ∈ M₀ := by
    have h := hxFr.1; rw [hM₀_reg, closure_closure] at h; rwa [hM₀_reg]
  let x' : Fin (m + 1) → ℝ := Fin.snoc x d
  obtain ⟨R_s, _, hx'Rs, _, hmin_s, hdisj⟩ := exists_restrict_isMinimalAbout_disjoint hmin
    (snoc_mem_boxIoo_iff_last.mpr ⟨hxS, hdlo, hdhi⟩) one_pos
  obtain ⟨idx, T, hidx, hPs_eq⟩ := exists_treePartition_of_isMinimalAbout hmin_s
  have hx'Rs' := snoc_mem_boxIoo_iff_last.mp hx'Rs
  have hLU_inter : Box.Icc (R_s.face (Fin.last m)) ∩ levelUnionN P d =
      levelUnionN (restrictFinset P R_s) d := by
    ext y; simp only [Set.mem_inter_iff, levelUnionN_def, Set.mem_iUnion, mem_levelBelowN_iff,
      exists_prop, mem_restrictFinset_iff]
    constructor
    · rintro ⟨hyRs, Q, ⟨hQP, hQup⟩, hyQ⟩
      have hptQ : (Fin.snoc y d : Fin (m + 1) → ℝ) ∈ Box.Icc Q := snoc_mem_boxIcc_iff_last.mpr
        ⟨hyQ, hQup ▸ (Q.lower_lt_upper (Fin.last m)).le, hQup.ge⟩
      have hptRs : (Fin.snoc y d : Fin (m + 1) → ℝ) ∈ Box.Icc R_s :=
        snoc_mem_boxIcc_iff_last.mpr ⟨hyRs, hx'Rs'.2.1.le, hx'Rs'.2.2.le⟩
      have hx'Q : x' ∈ Box.Icc Q := by
        by_contra hnot; exact Set.disjoint_left.mp (hdisj Q hQP hnot) hptRs hptQ
      obtain ⟨B, hB, -⟩ := exists_interBox_of_mem_boxIoo hx'Q hx'Rs
      have hIcc := interBox_eq_some_iff.mp hB
      have hptB : (Fin.snoc y d : Fin (m + 1) → ℝ) ∈ Box.Icc B := hIcc.symm ▸ ⟨hptQ, hptRs⟩
      exact ⟨B, ⟨⟨Q, hQP, hIcc⟩, (upper_eq_iff_of_boxIcc_inter_hd hIcc hx'Rs'.2.2).mpr hQup⟩,
        (snoc_mem_boxIcc_iff_last.mp hptB).1⟩
    · rintro ⟨B, ⟨⟨Q, hQP, hIcc⟩, hBup⟩, hyB⟩
      have hpt : (Fin.snoc y d : Fin (m + 1) → ℝ) ∈ Box.Icc Q ∩ Box.Icc R_s := hIcc ▸
        snoc_mem_boxIcc_iff_last.mpr ⟨hyB, hBup ▸ (B.lower_lt_upper (Fin.last m)).le, hBup.ge⟩
      exact ⟨(snoc_mem_boxIcc_iff_last.mp hpt.2).1, Q,
        ⟨hQP, (upper_eq_iff_of_boxIcc_inter_hd hIcc hx'Rs'.2.2).mp hBup⟩,
        (snoc_mem_boxIcc_iff_last.mp hpt.1).1⟩
  have hlast_in : Fin.last m ∈ Set.range idx := by
    obtain ⟨B, hB, -⟩ := Set.mem_iUnion₂.mp (hLU_inter ▸
      ⟨Box.Ioo_subset_Icc _ hx'Rs'.1, hM₀_subU hxM₀⟩ : x ∈ levelUnionN (restrictFinset P R_s) d)
    by_contra hnot
    have hemp := (levelUnionN_treePartition R_s x' hmin_s.mem_boxIoo hidx T).1 hnot
    rw [← hPs_eq] at hemp
    exact absurd (show B ∈ levelBelowN (restrictFinset P R_s) (x' (Fin.last m)) by
      simpa [x', Fin.snoc_last] using hB) (by rw [hemp]; simp)
  obtain ⟨C, hCeq, -, -⟩ := (levelUnionN_treePartition R_s x' hmin_s.mem_boxIoo hidx T).2 hlast_in
  have hCeq' : Box.Icc (R_s.face (Fin.last m)) ∩ levelUnionN P d = Box.Icc C := by
    rw [hLU_inter, hPs_eq]; simpa [x', Fin.snoc_last] using hCeq
  refine ⟨R_s.face (Fin.last m), hx'Rs'.1, C,
    Set.Subset.antisymm ((Set.inter_subset_inter_right _ hM₀_subU).trans hCeq'.subset) ?_⟩
  obtain ⟨w, hwRs, hwInt⟩ := mem_closure_iff.mp (hM₀_reg ▸ hxM₀)
    (Box.Ioo (R_s.face (Fin.last m))) (isOpen_boxIoo_hd _) hx'Rs'.1
  have hCintU : Box.Ioo C ⊆ interior (levelUnionN P d) :=
    interior_maximal (fun z hz ↦ (hCeq'.symm ▸ Box.Ioo_subset_Icc C hz).2) (isOpen_boxIoo_hd C)
  have hwC : w ∈ Box.Ioo C := by
    have hsub : Box.Ioo (R_s.face (Fin.last m)) ∩ interior (levelUnionN P d) ⊆
        Box.Icc (R_s.face (Fin.last m)) ∩ levelUnionN P d :=
      fun z hz ↦ ⟨Box.Ioo_subset_Icc _ hz.1, interior_subset hz.2⟩
    have hwIn := interior_maximal hsub ((isOpen_boxIoo_hd _).inter isOpen_interior)
      ⟨hwRs, interior_mono hM₀_subU hwInt⟩
    rwa [hCeq', interior_boxIcc] at hwIn
  have hCsubM : Box.Icc C ⊆ M₀ := by
    have hcw : w ∈ connectedComponentIn (interior (levelUnionN P d)) y₀ := hM₀_int ▸ hwInt
    rw [← closure_boxIoo C, hM₀_reg, hM₀_int, connectedComponentIn_eq hcw]
    exact closure_mono ((isConnected_boxIoo_hd C).2.subset_connectedComponentIn hwC hCintU)
  exact Set.subset_inter (hCeq' ▸ Set.inter_subset_left) hCsubM

/-- Erratum #3 disproof: for every $m \ge 2$ (dimension $n = m + 1 \ge 3$), the literal global
statement of Theorem `\label{thm:maxsurface0}` fails. In `evenCoordMinimalPartition (m + 1)`,
`d = 2` is a global level and `Set.univ : Set (Fin m → ℝ)` is a global maximal surface at level
`2` which is not an `m`-dimensional rectangle `Box.Icc B`. -/
theorem not_thm_maxsurface0_global_literal (hm : 2 ≤ m) :
    ¬ (∀ (P : Set (Box (Fin (m + 1)))), IsMinimalRegulated P →
        ∀ (d : ℝ) (M : Set (Fin m → ℝ)), IsGlobalMaximalSurfaceN P d M →
          ∃ B : Box (Fin m), M = Box.Icc B) := by
  intro hAll
  let P := evenCoordMinimalPartition (m + 1)
  have hP₀cov : ∀ y : Fin m → ℝ, ∃ R ∈ evenCoordMinimalPartition m, y ∈ Box.Icc R :=
    (isRegulatedCover_def _ ▸ (isRegulatedPartition_def _ ▸ (isGammaRegulated_def (m + 1) _ ▸
      (isMinimalRegulated_def _ ▸ isMinimalRegulated_evenCoordMinimalPartition m)).1).1).2
  have hmemP : ∀ R ∈ evenCoordMinimalPartition m,
      snocBox (scaleBox 2 (by norm_num) R) (4 * (0 : ℤ)) (4 * (0 : ℤ) + 2) (by norm_num) ∈ P :=
    fun R hR ↦ by rw [show P = evenCoordMinimalPartition (m + 1) from rfl,
      evenCoordMinimalPartition_succ]; exact Or.inl ⟨R, hR, 0, rfl⟩
  have hU_univ : globalLevelUnionN P 2 = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨R, hRP₀, hyR⟩ := hP₀cov (fun i ↦ y i / 2)
    refine globalLevelUnionN_def P 2 ▸
      Set.mem_biUnion ⟨hmemP R hRP₀, by simp [snocBox_upper_last]⟩ (mem_boxIcc_iff.mpr fun i ↦ ?_)
    rw [box_face_last_lower, box_face_last_upper]
    simp only [snocBox_lower_castSucc, snocBox_upper_castSucc, scaleBox_lower, scaleBox_upper]
    have h := mem_boxIcc_iff.mp hyR i; constructor <;> linarith
  obtain ⟨R₀, hR₀, _⟩ := hP₀cov 0
  have hM : IsGlobalMaximalSurfaceN P 2 Set.univ := by
    rw [isGlobalMaximalSurfaceN_def]
    refine ⟨⟨_, hmemP R₀ hR₀, by simp [snocBox_upper_last]⟩, hU_univ.symm.subset, by simp, ?_,
      fun _ _ _ _ hsub ↦ Set.eq_univ_of_univ_subset hsub⟩
    rw [interior_univ]; refine ⟨⟨0, Set.mem_univ _⟩, ?_⟩
    have heq : (Set.univ : Set (Fin m → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by ext; simp
    rw [heq]; exact isPreconnected_univ_pi fun _ ↦ isPreconnected_univ
  obtain ⟨B, hBeq⟩ := hAll P (isMinimalRegulated_evenCoordMinimalPartition (m + 1)) 2 Set.univ hM
  let i₀ : Fin m := ⟨0, by omega⟩
  linarith [(mem_boxIcc_iff.mp (hBeq ▸ Set.mem_univ _ :
    (fun _ : Fin m ↦ B.upper i₀ + 1) ∈ Box.Icc B) i₀).2]

/-- Theorem `\label{thm:maxsurface0}` (sharp global bounded repair): in any global minimal
regulated partition `P` of $\mathbb{R}^{m+1}$, every **bounded** global maximal surface `M` on
level `d` is an `m`-dimensional rectangle `Box.Icc B`. -/
theorem isBox_of_isGlobalMaximalSurfaceN_bounded {P : Set (Box (Fin (m + 1)))}
    (hmin : IsMinimalRegulated P) {d : ℝ} {M : Set (Fin m → ℝ)}
    (hM : IsGlobalMaximalSurfaceN P d M) (hbdd : Bornology.IsBounded M) :
    ∃ B : Box (Fin m), M = Box.Icc B := by
  classical
  have hPreg : IsRegulatedPartition P :=
    (isGammaRegulated_def (m + 2) P ▸ (isMinimalRegulated_def P ▸ hmin)).1
  obtain ⟨_, hMsubU, hMreg, hMconn, hMmax⟩ := isGlobalMaximalSurfaceN_def P d M ▸ hM
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : Fin m → ℝ)
  let r : ℝ := max C 0 + 1
  let R : Box (Fin (m + 1)) :=
    ⟨Fin.snoc (fun _ : Fin m ↦ -r) (d - 1), Fin.snoc (fun _ : Fin m ↦ r) (d + 1),
     Fin.lastCases (by simp; linarith) (fun _ ↦ by simp; linarith [le_max_right C 0])⟩
  have hMsubR : M ⊆ Box.Ioo (R.face (Fin.last m)) := fun y hy ↦ mem_boxIoo_iff.mpr fun i ↦ by
    rw [box_face_last_lower, box_face_last_upper]; simp only [R, Fin.snoc_castSucc]
    have habs := abs_le.mp (show |y i| ≤ C by simpa [Real.dist_eq] using
      (dist_le_pi_dist y (0 : Fin m → ℝ) i).trans (Metric.mem_closedBall.mp (hC hy)))
    have : C < r := by dsimp [r]; linarith [le_max_left C 0]
    exact ⟨by linarith, by linarith⟩
  have hd_lo : R.lower (Fin.last m) < d := by simp [R]
  have hd_up : d < R.upper (Fin.last m) := by simp [R]
  obtain ⟨PR, hPR_coe, hPR_part, hPR_stats⟩ := isLocallyRegulatedPartition_restrictSet hPreg R
  have hPR_min : IsMinimalLocallyRegulated R PR := (isMinimalLocallyRegulated_def R PR).mpr
    ⟨hPR_part, fun x hxR ↦ by
      obtain ⟨hPN, _, hBR⟩ := hPR_stats x hxR; rw [hPN, hBR]
      exact partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated hmin x⟩
  have hLU_sub : levelUnionN PR d ⊆ globalLevelUnionN P d := Set.iUnion₂_subset fun B hB y hyB ↦ by
    obtain ⟨hBPR, hBup⟩ := mem_levelBelowN_iff.mp hB
    obtain ⟨Q, hQP, hIcc⟩ := mem_restrictSet_iff.mp (hPR_coe ▸ Finset.mem_coe.mpr hBPR)
    refine Set.mem_biUnion ⟨hQP, (upper_eq_iff_of_boxIcc_inter_hd hIcc hd_up).mp hBup⟩ ?_
    exact (snoc_mem_boxIcc_iff_last.mp (hIcc ▸ snoc_mem_boxIcc_iff_last.mpr
      ⟨hyB, hBup ▸ (B.lower_lt_upper (Fin.last m)).le, hBup.ge⟩).1).1
  have hMsubPR : M ⊆ levelUnionN PR d := fun y hyM ↦ by
    obtain ⟨Q, ⟨hQP, hQup⟩, hyQ⟩ := Set.mem_iUnion₂.mp (hMsubU hyM)
    obtain ⟨B, hB, hptB⟩ := exists_interBox_of_mem_boxIoo
      (snoc_mem_boxIcc_iff_last.mpr ⟨hyQ, hQup ▸ (Q.lower_lt_upper (Fin.last m)).le, hQup.ge⟩)
      (snoc_mem_boxIoo_iff_last.mpr ⟨hMsubR hyM, hd_lo, hd_up⟩)
    have hIcc := interBox_eq_some_iff.mp hB
    exact Set.mem_biUnion (mem_levelBelowN_iff.mpr
      ⟨Finset.mem_coe.mp (hPR_coe.symm ▸ mem_restrictSet_iff.mpr ⟨Q, hQP, hIcc⟩),
       (upper_eq_iff_of_boxIcc_inter_hd hIcc hd_up).mpr hQup⟩) (snoc_mem_boxIcc_iff_last.mp hptB).1
  obtain ⟨_, hy⟩ := hMconn.1
  obtain ⟨B₀, hB₀, -⟩ := Set.mem_iUnion₂.mp (hMsubPR (interior_subset hy))
  exact isBox_of_isMaximalSurfaceN (d := d) hPR_min ((isMaximalSurfaceN_def R PR d M).mpr
    ⟨⟨hd_lo, hd_up, B₀, (mem_levelBelowN_iff.mp hB₀).1, (mem_levelBelowN_iff.mp hB₀).2⟩,
      hMsubPR, hMreg, hMconn,
      fun M' hM'sub hM'reg hM'conn hsub ↦ hMmax M' (hM'sub.trans hLU_sub) hM'reg hM'conn hsub⟩)

end MaximalSurfacesHigherDim

end Papers.arxiv_2603_04693

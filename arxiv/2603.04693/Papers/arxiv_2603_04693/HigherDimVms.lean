module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.HigherDimSurfaces

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Basic

/-!
# Virtual Maximal Surfaces and Extension Theorem in Higher Dimensions

This module formalizes the higher-dimensional virtual maximal surface existence lemma (generalizing
`\label{lem:vms0}`) and the higher-dimensional virtual maximal surface extension theorem from
Section 9 of Su Gao and Steve Jackson,
*On regulated partitions* (`arXiv:2603.04693v1`), proved under standard Lean axioms.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 9 (`\label{sec:9}`, lines 2368–2376 and 2715–2815): virtual maximal surface existence,
  maximal height extension, and `\label{thm:maxsurface1}`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set

/-! ### 1. Basic Local Partition and Maximal Surface Helpers -/

section VmsHelpers

variable {m : ℕ}

private lemma isOpen_boxIoo_vms {n : ℕ} (B : Box (Fin n)) : IsOpen (Box.Ioo B) := by
  rw [← interior_boxIcc B]; exact isOpen_interior

private lemma isConnected_boxIoo_vms {n : ℕ} (B : Box (Fin n)) : IsConnected (Box.Ioo B) :=
  ⟨exists_mem_boxIoo B, isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioo⟩

private lemma boxIoo_mono_vms {n : ℕ} {B₁ B₂ : Box (Fin n)} (h : Box.Icc B₁ ⊆ Box.Icc B₂) :
    Box.Ioo B₁ ⊆ Box.Ioo B₂ := by
  rw [← interior_boxIcc B₁, ← interior_boxIcc B₂]; exact interior_mono h

private lemma exists_gap_gt_vms (F : Finset ℝ) (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ F, a < t → a + ε < t := by
  classical
  let S := F.filter fun t ↦ a < t
  by_cases hS : S.Nonempty
  · have hmn : a < S.min' hS := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    exact ⟨(S.min' hS - a) / 2, by linarith, fun t ht hlt ↦ by
      linarith [Finset.min'_le S t (Finset.mem_filter.mpr ⟨ht, hlt⟩)]⟩
  · exact ⟨1, one_pos, fun t ht hlt ↦ absurd ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩ hS⟩

private lemma eq_of_boxIoo_inter_boxIcc_vms {n : ℕ} {R : Box (Fin n)} {P : Finset (Box (Fin n))}
    (hpart : IsLocallyRegulatedPartition R P) {Q₁ Q₂ : Box (Fin n)} (hQ₁ : Q₁ ∈ P) (hQ₂ : Q₂ ∈ P)
    {x : Fin n → ℝ} (hx₁ : x ∈ Box.Ioo Q₁) (hx₂ : x ∈ Box.Icc Q₂) : Q₁ = Q₂ := by
  by_contra hne
  obtain ⟨z, hz₁, hz₂⟩ := mem_closure_iff.mp (closure_boxIoo Q₂ ▸ hx₂)
    (Box.Ioo Q₁) (isOpen_boxIoo_vms Q₁) hx₁
  exact Set.disjoint_left.mp (hpart.pairwiseDisjoint hQ₁ hQ₂ hne) hz₁ hz₂

private lemma boxIoo_disjoint_union_frontier {n : ℕ} {R : Box (Fin n)} {P : Finset (Box (Fin n))}
    (hpart : IsLocallyRegulatedPartition R P) {Q : Box (Fin n)} (hQP : Q ∈ P) {x : Fin n → ℝ}
    (hxQ : x ∈ Box.Ioo Q) : x ∉ ⋃ Q' ∈ P, frontier (Box.Icc Q') := by
  rintro hmem; obtain ⟨Q', hQ'P, hxFr⟩ := Set.mem_iUnion₂.mp hmem
  have hQeq : Q = Q' := eq_of_boxIoo_inter_boxIcc_vms hpart hQP hQ'P hxQ
    ((Box.isCompact_Icc Q').isClosed.closure_eq ▸ hxFr.1)
  subst hQeq; exact hxFr.2 (interior_boxIcc Q ▸ hxQ)

private lemma exists_boxIoo_of_not_mem_union_frontier {n : ℕ} {R : Box (Fin n)}
    {P : Finset (Box (Fin n))} (hpart : IsLocallyRegulatedPartition R P) {x : Fin n → ℝ}
    (hxR : x ∈ Box.Icc R) (hnot : x ∉ ⋃ Q ∈ P, frontier (Box.Icc Q)) :
    ∃ Q ∈ P, x ∈ Box.Ioo Q := by
  obtain ⟨Q, hQP, hxQ⟩ := Set.mem_iUnion₂.mp (hpart.isCover.biUnion_Icc.symm ▸ hxR)
  refine ⟨Q, hQP, ?_⟩
  by_contra hnotIoo
  exact hnot (Set.mem_biUnion hQP
    ⟨(Box.isCompact_Icc Q).isClosed.closure_eq.symm ▸ hxQ, by rwa [interior_boxIcc]⟩)

private lemma mem_boxIcc_iff_not_mem_boxIoo_frontier {n : ℕ} {B : Box (Fin n)} {x : Fin n → ℝ} :
    x ∈ frontier (Box.Icc B) ↔
      x ∈ Box.Icc B ∧ ∃ i : Fin n, x i = B.lower i ∨ x i = B.upper i := by
  rw [frontier, (Box.isCompact_Icc B).isClosed.closure_eq, interior_boxIcc]
  refine and_congr_right fun hxIcc ↦ ?_
  simp only [mem_boxIoo_iff, not_forall, not_and_or, not_lt]
  refine exists_congr fun i ↦ ?_
  have hi := mem_boxIcc_iff.mp hxIcc i
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (le_antisymm h1 hi.1))
      (fun h2 ↦ Or.inr (le_antisymm hi.2 h2)),
    fun h ↦ h.elim (fun h1 ↦ Or.inl h1.le) (fun h2 ↦ Or.inr h2.ge)⟩

private lemma inter_boxIoo_nonempty_of_inter_frontier {n : ℕ} {A B : Box (Fin n)}
    (h : (Box.Ioo A ∩ frontier (Box.Icc B)).Nonempty) : (Box.Ioo A ∩ Box.Ioo B).Nonempty := by
  obtain ⟨y, hyA, hyFr⟩ := h
  have hyCl : y ∈ closure (Box.Ioo B) :=
    closure_boxIoo B ▸ (Box.isCompact_Icc B).isClosed.closure_eq ▸ hyFr.1
  exact mem_closure_iff.mp hyCl (Box.Ioo A) (isOpen_boxIoo_vms A) hyA

private lemma maximalSurfaceN_box_eq_of_inter_boxIoo {R : Box (Fin (m + 1))}
    {P : Finset (Box (Fin (m + 1)))} {d : ℝ} {M₁ M₂ : Box (Fin m)}
    (hM₁ : IsMaximalSurfaceN R P d (Box.Icc M₁)) (hM₂ : IsMaximalSurfaceN R P d (Box.Icc M₂))
    (hmeet : (Box.Ioo M₁ ∩ Box.Ioo M₂).Nonempty) : M₁ = M₂ := by
  obtain ⟨_, y₁, hy₁, hEq₁⟩ := (isMaximalSurfaceN_iff_connectedComponent R P d _).mp hM₁
  obtain ⟨_, y₂, hy₂, hEq₂⟩ := (isMaximalSurfaceN_iff_connectedComponent R P d _).mp hM₂
  have hint₁ : Box.Ioo M₁ = connectedComponentIn (interior (levelUnionN P d)) y₁ := by
    have h1 := (isMaximalSurfaceN_def R P d (Box.Icc M₁) ▸ hM₁).2.2.1
    rw [interior_boxIcc] at h1
    have hsub₁ : Box.Ioo M₁ ⊆ connectedComponentIn (interior (levelUnionN P d)) y₁ := by
      have := (isMaximalSurfaceN_def R P d (Box.Icc M₁) ▸ hM₁).2.1
      have hopen : Box.Ioo M₁ ⊆ interior (levelUnionN P d) := by
        rw [← interior_boxIcc M₁]; exact interior_mono this
      obtain ⟨w, hw₁, _⟩ := hmeet
      have hwC : w ∈ connectedComponentIn (interior (levelUnionN P d)) y₁ := by
        by_contra hnot
        have hdisj : Disjoint (Box.Ioo M₁) (connectedComponentIn (interior (levelUnionN P d)) y₁) :=
          Set.disjoint_left.mpr fun z hzM hzC ↦ hnot (by
            rw [connectedComponentIn_eq hzC]
            exact (isConnected_boxIoo_vms M₁).2.subset_connectedComponentIn hzM hopen hw₁)
        obtain ⟨u, huM, huC⟩ := mem_closure_iff.mp (hEq₁ ▸ Box.Ioo_subset_Icc M₁ hw₁)
          (Box.Ioo M₁) (isOpen_boxIoo_vms M₁) hw₁
        exact Set.disjoint_left.mp hdisj huM huC
      rw [connectedComponentIn_eq hwC]
      exact (isConnected_boxIoo_vms M₁).2.subset_connectedComponentIn hw₁ hopen
    refine Set.Subset.antisymm hsub₁ ?_
    have hsub₂ : connectedComponentIn (interior (levelUnionN P d)) y₁ ⊆ Box.Icc M₁ := by
      rw [hEq₁]; exact subset_closure
    have hopenC : IsOpen (connectedComponentIn (interior (levelUnionN P d)) y₁) := by
      rw [isOpen_iff_forall_mem_open]; intro z hz
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z
        (connectedComponentIn_subset _ _ hz)
      let Bz : Box (Fin m) := ⟨fun i ↦ z i - ε / 2, fun i ↦ z i + ε / 2, fun _ ↦ by linarith⟩
      have hzBz : z ∈ Box.Ioo Bz :=
        mem_boxIoo_iff.mpr fun _ ↦ by dsimp [Bz]; constructor <;> linarith
      have hBzU : Box.Ioo Bz ⊆ interior (levelUnionN P d) := fun u hu ↦ hball <| by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i
        have := mem_boxIoo_iff.mp hu i; dsimp [Bz] at this
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact ⟨Box.Ioo Bz, by rw [connectedComponentIn_eq hz]; exact
        (isConnected_boxIoo_vms Bz).2.subset_connectedComponentIn hzBz hBzU,
        isOpen_boxIoo_vms Bz, hzBz⟩
    exact interior_boxIcc M₁ ▸ interior_maximal hsub₂ hopenC
  have hint₂ : Box.Ioo M₂ = connectedComponentIn (interior (levelUnionN P d)) y₂ := by
    have hopen : Box.Ioo M₂ ⊆ interior (levelUnionN P d) := by
      rw [← interior_boxIcc M₂]; exact interior_mono (isMaximalSurfaceN_def R P d _ ▸ hM₂).2.1
    obtain ⟨w, _, hw₂⟩ := hmeet
    have hwC : w ∈ connectedComponentIn (interior (levelUnionN P d)) y₂ := by
      by_contra hnot
      have hdisj : Disjoint (Box.Ioo M₂) (connectedComponentIn (interior (levelUnionN P d)) y₂) :=
        Set.disjoint_left.mpr fun z hzM hzC ↦ hnot (by
          rw [connectedComponentIn_eq hzC]
          exact (isConnected_boxIoo_vms M₂).2.subset_connectedComponentIn hzM hopen hw₂)
      obtain ⟨u, huM, huC⟩ := mem_closure_iff.mp (hEq₂ ▸ Box.Ioo_subset_Icc M₂ hw₂)
        (Box.Ioo M₂) (isOpen_boxIoo_vms M₂) hw₂
      exact Set.disjoint_left.mp hdisj huM huC
    refine Set.Subset.antisymm (by
      rw [connectedComponentIn_eq hwC]
      exact (isConnected_boxIoo_vms M₂).2.subset_connectedComponentIn hw₂ hopen) ?_
    have hsub₂ : connectedComponentIn (interior (levelUnionN P d)) y₂ ⊆ Box.Icc M₂ :=
      hEq₂ ▸ subset_closure
    have hopenC : IsOpen (connectedComponentIn (interior (levelUnionN P d)) y₂) := by
      rw [isOpen_iff_forall_mem_open]; intro z hz
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z
        (connectedComponentIn_subset _ _ hz)
      let Bz : Box (Fin m) := ⟨fun i ↦ z i - ε / 2, fun i ↦ z i + ε / 2, fun _ ↦ by linarith⟩
      have hzBz : z ∈ Box.Ioo Bz :=
        mem_boxIoo_iff.mpr fun _ ↦ by dsimp [Bz]; constructor <;> linarith
      have hBzU : Box.Ioo Bz ⊆ interior (levelUnionN P d) := fun u hu ↦ hball <| by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i
        have := mem_boxIoo_iff.mp hu i; dsimp [Bz] at this
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact ⟨Box.Ioo Bz, by rw [connectedComponentIn_eq hz]; exact
        (isConnected_boxIoo_vms Bz).2.subset_connectedComponentIn hzBz hBzU,
        isOpen_boxIoo_vms Bz, hzBz⟩
    exact interior_boxIcc M₂ ▸ interior_maximal hsub₂ hopenC
  obtain ⟨w, hw₁, hw₂⟩ := hmeet
  have hCeq : connectedComponentIn (interior (levelUnionN P d)) y₁ =
      connectedComponentIn (interior (levelUnionN P d)) y₂ :=
    (connectedComponentIn_eq (hint₁ ▸ hw₁)).trans (connectedComponentIn_eq (hint₂ ▸ hw₂)).symm
  exact Box.Icc.injective (by rw [hEq₁, hEq₂, hCeq])

private lemma exists_maximalSurfaceN_box_of_mem_levelAboveN {R : Box (Fin (m + 1))}
    {P : Finset (Box (Fin (m + 1)))} (hmin : IsMinimalLocallyRegulated R P) {d : ℝ}
    (hd : d ∈ Set.Ioo (R.lower (Fin.last m)) (R.upper (Fin.last m))) {Q : Box (Fin (m + 1))}
    (hQ : Q ∈ levelAboveN P d) :
    ∃ N : Box (Fin m), IsMaximalSurfaceN R P d (Box.Icc N) ∧
      Box.Icc (Q.face (Fin.last m)) ⊆ Box.Icc N := by
  have hpart := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  have hlev : IsLevelN R P d :=
    (isLevelN_iff_exists_lower hpart hd).mpr ⟨Q, (mem_levelAboveN_iff.mp hQ).1,
      (mem_levelAboveN_iff.mp hQ).2⟩
  have hQsub : Box.Icc (Q.face (Fin.last m)) ⊆ levelUnionN P d := by
    rw [← levelUnionN_eq_levelAboveN hpart hd]
    exact fun x hx ↦ Set.mem_biUnion hQ hx
  obtain ⟨y, hy⟩ := exists_mem_boxIoo (Q.face (Fin.last m))
  have hQint : Box.Ioo (Q.face (Fin.last m)) ⊆ interior (levelUnionN P d) :=
    interior_maximal (Box.Ioo_subset_Icc _ |>.trans hQsub) (isOpen_boxIoo_vms _)
  let M : Set (Fin m → ℝ) := closure (connectedComponentIn (interior (levelUnionN P d)) y)
  have hMsurf : IsMaximalSurfaceN R P d M :=
    (isMaximalSurfaceN_iff_connectedComponent R P d M).mpr ⟨hlev, y, hQint hy, rfl⟩
  obtain ⟨N, hNeq⟩ := isBox_of_isMaximalSurfaceN hmin hMsurf
  refine ⟨N, hNeq ▸ hMsurf, ?_⟩
  rw [← hNeq, ← closure_boxIoo (Q.face (Fin.last m))]
  exact closure_mono ((isConnected_boxIoo_vms _).2.subset_connectedComponentIn hy hQint)

/-- Every endpoint coordinate of a maximal surface box `M` on level `d` belongs to the
discreteness set `D` witnessing `HasDiscretenessConst`. -/
theorem isMaximalSurfaceN_endpoints_mem {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))}
    {d : ℝ} {M : Box (Fin m)} (hM : IsMaximalSurfaceN R P d (Box.Icc M))
    {D : Set ℝ} (hD : ∀ Q ∈ P, ∀ c : Fin (m + 1), Q.lower c ∈ D ∧ Q.upper c ∈ D) :
    ∀ i : Fin m, M.lower i ∈ D ∧ M.upper i ∈ D := by
  classical
  obtain ⟨_, hMsubU, _, _, _⟩ := isMaximalSurfaceN_def R P d (Box.Icc M) ▸ hM
  obtain ⟨_, y₀, hy₀, hMeq⟩ := (isMaximalSurfaceN_iff_connectedComponent R P d _).mp hM
  have hint_eq : Box.Ioo M = connectedComponentIn (interior (levelUnionN P d)) y₀ := by
    have hopen : Box.Ioo M ⊆ interior (levelUnionN P d) := by
      rw [← interior_boxIcc M]; exact interior_mono hMsubU
    obtain ⟨w, hwM⟩ := exists_mem_boxIoo M
    have hwC : w ∈ connectedComponentIn (interior (levelUnionN P d)) y₀ := by
      by_contra hnot
      have hdisj : Disjoint (Box.Ioo M) (connectedComponentIn (interior (levelUnionN P d)) y₀) :=
        Set.disjoint_left.mpr fun z hzM hzC ↦ hnot (by
          rw [connectedComponentIn_eq hzC]
          exact (isConnected_boxIoo_vms M).2.subset_connectedComponentIn hzM hopen hwM)
      obtain ⟨u, huM, huC⟩ := mem_closure_iff.mp (hMeq ▸ Box.Ioo_subset_Icc M hwM)
        (Box.Ioo M) (isOpen_boxIoo_vms M) hwM
      exact Set.disjoint_left.mp hdisj huM huC
    refine Set.Subset.antisymm (by
      rw [connectedComponentIn_eq hwC]
      exact (isConnected_boxIoo_vms M).2.subset_connectedComponentIn hwM hopen) ?_
    have hsub : connectedComponentIn (interior (levelUnionN P d)) y₀ ⊆ Box.Icc M :=
      hMeq ▸ subset_closure
    have hopenC : IsOpen (connectedComponentIn (interior (levelUnionN P d)) y₀) := by
      rw [isOpen_iff_forall_mem_open]; intro z hz
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z
        (connectedComponentIn_subset _ _ hz)
      let Bz : Box (Fin m) := ⟨fun i ↦ z i - ε / 2, fun i ↦ z i + ε / 2, fun _ ↦ by linarith⟩
      have hzBz : z ∈ Box.Ioo Bz :=
        mem_boxIoo_iff.mpr fun _ ↦ by dsimp [Bz]; constructor <;> linarith
      have hBzU : Box.Ioo Bz ⊆ interior (levelUnionN P d) := fun u hu ↦ hball <| by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i
        have := mem_boxIoo_iff.mp hu i; dsimp [Bz] at this
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact ⟨Box.Ioo Bz, by rw [connectedComponentIn_eq hz]; exact
        (isConnected_boxIoo_vms Bz).2.subset_connectedComponentIn hzBz hBzU,
        isOpen_boxIoo_vms Bz, hzBz⟩
    exact interior_boxIcc M ▸ interior_maximal hsub hopenC
  let S_M : Finset (Box (Fin (m + 1))) :=
    (levelBelowN P d).filter fun Q ↦ Box.Icc (Q.face (Fin.last m)) ⊆ Box.Icc M
  have hcov : Box.Icc M ⊆ ⋃ Q ∈ S_M, Box.Icc (Q.face (Fin.last m)) := by
    have hcl : IsClosed (⋃ Q ∈ S_M, Box.Icc (Q.face (Fin.last m))) :=
      S_M.finite_toSet.isClosed_biUnion fun Q _ ↦ (Box.isCompact_Icc _).isClosed
    rw [← closure_boxIoo M]; refine hcl.closure_subset_iff.mpr fun y hyM ↦ ?_; by_contra hnot
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((isOpen_boxIoo_vms M).sdiff hcl) y ⟨hyM, hnot⟩
    let Bv : Box (Fin m) := ⟨fun i ↦ y i - ε / 2, fun i ↦ y i + ε / 2, fun _ ↦ by linarith⟩
    have hBvsub : Box.Ioo Bv ⊆ Box.Ioo M \ ⋃ Q ∈ S_M, Box.Icc (Q.face (Fin.last m)) := fun z hz ↦
      hball <| by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i
        have := mem_boxIoo_iff.mp hz i; dsimp [Bv] at this
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have haux : ∀ T : Finset (Box (Fin (m + 1))), ∀ U : Set (Fin m → ℝ),
        IsOpen U → U.Nonempty → U ⊆ ⋃ Q ∈ T, Box.Icc (Q.face (Fin.last m)) →
        ∃ Q ∈ T, (U ∩ Box.Ioo (Q.face (Fin.last m))).Nonempty := by
      intro T; induction T using Finset.induction_on with
      | empty => intro U _ ⟨z, hz⟩ hU; exact absurd (hU hz) (by simp)
      | insert A T' _ ih =>
        intro U hU hUne hUsub
        by_cases hm : (U ∩ Box.Ioo (A.face (Fin.last m))).Nonempty
        · exact ⟨A, Finset.mem_insert_self _ _, hm⟩
        · have hne' : (U \ Box.Icc (A.face (Fin.last m))).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
            obtain ⟨z, hz⟩ := hUne
            exact hm ⟨z, hz, interior_boxIcc _ ▸ interior_maximal hemp hU hz⟩
          obtain ⟨Q, hQT', w, ⟨hwU, _⟩, hwQ⟩ := ih (U \ Box.Icc (A.face (Fin.last m)))
            (hU.sdiff (Box.isCompact_Icc _).isClosed) hne' fun z ⟨hzU, hznotA⟩ ↦ by
              have hz := hUsub hzU
              simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hz ⊢
              rcases hz with ⟨B, rfl | hBT', hzB⟩
              · exact absurd hzB hznotA
              · exact ⟨B, hBT', hzB⟩
          exact ⟨Q, Finset.mem_insert_of_mem hQT', w, hwU, hwQ⟩
    obtain ⟨Q, hQ, w, hwBv, hwQ⟩ := haux (levelBelowN P d) (Box.Ioo Bv)
      (isOpen_boxIoo_vms Bv) (exists_mem_boxIoo Bv) fun z hz ↦
        levelUnionN_def P d ▸ hMsubU (Box.Ioo_subset_Icc M (hBvsub hz).1)
    have hQint : Box.Ioo (Q.face (Fin.last m)) ⊆ interior (levelUnionN P d) :=
      interior_maximal (fun z hz ↦ levelUnionN_def P d ▸
        Set.mem_biUnion hQ (Box.Ioo_subset_Icc _ hz)) (isOpen_boxIoo_vms _)
    have hQsubM : Box.Icc (Q.face (Fin.last m)) ⊆ Box.Icc M := by
      rw [← closure_boxIoo (Q.face (Fin.last m)), ← closure_boxIoo M, hint_eq]
      rw [connectedComponentIn_eq (hint_eq ▸ (hBvsub hwBv).1)]
      exact closure_mono ((isConnected_boxIoo_vms _).2.subset_connectedComponentIn hwQ hQint)
    exact (hBvsub hwBv).2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hQ, hQsubM⟩)
      (Box.Ioo_subset_Icc _ hwQ))
  intro i; constructor
  · obtain ⟨Q, hQ, hloQ⟩ := Set.mem_iUnion₂.mp (hcov (Box.lower_mem_Icc M))
    obtain ⟨hQlb, hQsub⟩ := Finset.mem_filter.mp hQ
    have hbd := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hQsub)
    have h1 := (mem_boxIcc_iff.mp hloQ i).1; have h2 := hbd.1 i
    rw [box_face_last_lower] at h1 h2
    have hEq : M.lower i = Q.lower i.castSucc := le_antisymm h2 h1
    rw [hEq]; exact (hD Q (mem_levelBelowN_iff.mp hQlb).1 i.castSucc).1
  · obtain ⟨Q, hQ, hupQ⟩ := Set.mem_iUnion₂.mp (hcov (Box.upper_mem_Icc M))
    obtain ⟨hQlb, hQsub⟩ := Finset.mem_filter.mp hQ
    have hbd := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hQsub)
    have h1 := (mem_boxIcc_iff.mp hupQ i).2; have h2 := hbd.2 i
    rw [box_face_last_upper] at h1 h2
    have hEq : M.upper i = Q.upper i.castSucc := le_antisymm h1 h2
    rw [hEq]; exact (hD Q (mem_levelBelowN_iff.mp hQlb).1 i.castSucc).2

end VmsHelpers

/-! ### 2. Existence and Maximality of Virtual Maximal Surfaces -/

section VmsExistence

variable {m : ℕ}

/-- General-dimension Lemma `\label{lem:vms0}`: if `M : Box (Fin m)` is a maximal surface on level
`d` of a locally regulated partition `P` of `R`, then there exists `d' > d` with
`d' ≤ R.upper (Fin.last m)` such that `M` is a virtual maximal surface from `d` to `d'`. -/
theorem exists_isVirtualMaximalSurfaceN_of_isMaximalSurfaceN {R : Box (Fin (m + 1))}
    {P : Finset (Box (Fin (m + 1)))} (hpart : IsLocallyRegulatedPartition R P)
    {d : ℝ} {M : Box (Fin m)} (hM : IsMaximalSurfaceN R P d (Box.Icc M)) :
    ∃ d' : ℝ, d < d' ∧ d' ≤ R.upper (Fin.last m) ∧ IsVirtualMaximalSurfaceN R P d d' M := by
  classical
  obtain ⟨hlev, hMsubU, _, _, hMmax⟩ := isMaximalSurfaceN_def R P d (Box.Icc M) ▸ hM
  obtain ⟨hdlo, hdhi, _⟩ := isLevelN_def R P d ▸ hlev
  have hMsubR : Box.Icc M ⊆ Box.Icc (R.face (Fin.last m)) :=
    hMsubU.trans (by
      rw [levelUnionN_def]
      exact Set.iUnion₂_subset fun Q hQ ↦ Box.le_iff_Icc.mp
        (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelowN_iff.mp hQ).1) (Fin.last m)))
  let Z : Finset ℝ := {R.upper (Fin.last m)} ∪ (P.image fun Q ↦ Q.lower (Fin.last m)) ∪
    (P.image fun Q ↦ Q.upper (Fin.last m))
  obtain ⟨δ, hδpos, hδgap⟩ := exists_gap_gt_vms Z d
  have hd'lt : d + δ < R.upper (Fin.last m) := hδgap (R.upper (Fin.last m)) (by simp [Z]) hdhi
  refine ⟨d + δ, by linarith, hd'lt.le,
    (isVirtualMaximalSurfaceN_def R P d (d + δ) M).mpr
      ⟨hdlo.le, by linarith, hd'lt.le, hMsubR, fun y hyFr z hz ↦ ?_⟩⟩
  by_contra hnot
  have hpR : (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff_last.mpr
    ⟨hMsubR ((Box.isCompact_Icc M).isClosed.closure_eq ▸ hyFr.1),
      by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨Q, hQP, hpQ⟩ := exists_boxIoo_of_not_mem_union_frontier hpart hpR hnot
  obtain ⟨hyQ, hQlo, hQup⟩ := snoc_mem_boxIoo_iff_last.mp hpQ
  have hQlo_le : Q.lower (Fin.last m) ≤ d := by
    by_contra hgt; push Not at hgt
    have := hδgap (Q.lower (Fin.last m))
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQP))) hgt
    linarith [hz.2]
  have hyCl : y ∈ closure (Box.Ioo M) :=
    closure_boxIoo M ▸ (Box.isCompact_Icc M).isClosed.closure_eq ▸ hyFr.1
  obtain ⟨w, hwQ, hwM⟩ := mem_closure_iff.mp hyCl (Box.Ioo (Q.face (Fin.last m)))
    (isOpen_boxIoo_vms _) hyQ
  rcases lt_or_eq_of_le hQlo_le with hQlo_lt | hQlo_eq
  · obtain ⟨Q', hQ'lb, hwQ'⟩ := Set.mem_iUnion₂.mp (levelUnionN_def P d ▸ hMsubU
      (Box.Ioo_subset_Icc M hwM))
    obtain ⟨hQ'P, hQ'up⟩ := mem_levelBelowN_iff.mp hQ'lb
    have hmax := max_lt hQlo_lt (hQ'up ▸ Q'.lower_lt_upper (Fin.last m))
    let z' := (max (Q.lower (Fin.last m)) (Q'.lower (Fin.last m)) + d) / 2
    have hEq := eq_of_boxIoo_inter_boxIcc_vms hpart hQP hQ'P (x := Fin.snoc w z')
      (snoc_mem_boxIoo_iff_last.mpr ⟨hwQ,
        by dsimp [z']; linarith [le_max_left (Q.lower (Fin.last m)) (Q'.lower (Fin.last m))],
        by dsimp [z']; linarith [hz.1]⟩)
      (snoc_mem_boxIcc_iff_last.mpr ⟨hwQ',
        by dsimp [z']; linarith [le_max_right (Q.lower (Fin.last m)) (Q'.lower (Fin.last m))],
        by dsimp [z']; linarith⟩)
    subst hEq; linarith [hz.1]
  · have hQsubU : Box.Icc (Q.face (Fin.last m)) ⊆ levelUnionN P d := by
      rw [← levelUnionN_eq_levelAboveN hpart ⟨hdlo, hdhi⟩]
      exact fun x hx ↦ Set.mem_biUnion (mem_levelAboveN_iff.mpr ⟨hQP, hQlo_eq⟩) hx
    let M' : Set (Fin m → ℝ) := Box.Icc M ∪ Box.Icc (Q.face (Fin.last m))
    have hUconn : IsConnected (Box.Ioo M ∪ Box.Ioo (Q.face (Fin.last m))) :=
      ⟨⟨w, Or.inl hwM⟩, (isConnected_boxIoo_vms M).2.union w hwM hwQ (isConnected_boxIoo_vms _).2⟩
    have hM'int_eq : interior M' = interior (Box.Icc M ∪ Box.Icc (Q.face (Fin.last m))) := rfl
    have hsubInt : Box.Ioo M ∪ Box.Ioo (Q.face (Fin.last m)) ⊆ interior M' :=
      interior_maximal (Set.union_subset_union (Box.Ioo_subset_Icc M) (Box.Ioo_subset_Icc _))
        ((isOpen_boxIoo_vms M).union (isOpen_boxIoo_vms _))
    have hM'reg : M' = closure (interior M') := Set.Subset.antisymm
      (by
        change Box.Icc M ∪ Box.Icc (Q.face (Fin.last m)) ⊆ closure (interior M')
        rw [← closure_boxIoo M, ← closure_boxIoo (Q.face (Fin.last m)), ← closure_union]
        exact closure_mono hsubInt)
      (((Box.isCompact_Icc M).isClosed.union (Box.isCompact_Icc _).isClosed).closure_subset_iff.mpr
        interior_subset)
    have hM'conn : IsConnected (interior M') :=
      ⟨⟨w, hsubInt (Or.inl hwM)⟩, hUconn.2.subset_closure hsubInt
        (by rw [closure_union, closure_boxIoo, closure_boxIoo]; exact interior_subset)⟩
    have hM'eq : M' = Box.Icc M :=
      hMmax M' (Set.union_subset hMsubU hQsubU) hM'reg hM'conn Set.subset_union_left
    have hyInt : y ∈ interior (Box.Icc M) := by
      rw [← hM'eq]; exact hsubInt (Or.inr hyQ)
    exact hyFr.2 hyInt

/-- Every virtual maximal surface `M` from `d₁` to `d₂₀` extends to a virtual maximal surface from
`d₁` to a largest height `d₂ ≥ d₂₀`. -/
theorem exists_maximal_vms_upper {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))}
    {d₁ d₂₀ : ℝ} {M : Box (Fin m)} (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂₀ M) :
    ∃ d₂ : ℝ, d₂₀ ≤ d₂ ∧ IsVirtualMaximalSurfaceN R P d₁ d₂ M ∧
      ∀ d' : ℝ, d₂ < d' → ¬ IsVirtualMaximalSurfaceN R P d₁ d' M := by
  obtain ⟨hd₁lo, hd₁lt, hd₂₀hi, hMsubR, hFr₀⟩ := isVirtualMaximalSurfaceN_def R P d₁ d₂₀ M ▸ hVms
  let S : Set ℝ := {t : ℝ | d₂₀ ≤ t ∧ t ≤ R.upper (Fin.last m) ∧
    ∀ y ∈ frontier (Box.Icc M), ∀ z ∈ Set.Icc d₁ t,
      (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q)}
  have hSne : S.Nonempty := ⟨d₂₀, le_rfl, hd₂₀hi, hFr₀⟩
  have hSbdd : BddAbove S := ⟨R.upper (Fin.last m), fun _ ht ↦ ht.2.1⟩
  let d₂ : ℝ := sSup S
  have hd₂₀le : d₂₀ ≤ d₂ := le_csSup hSbdd ⟨le_rfl, hd₂₀hi, hFr₀⟩
  have hd₂le : d₂ ≤ R.upper (Fin.last m) := csSup_le hSne fun _ ht ↦ ht.2.1
  have hFr₂ : ∀ y ∈ frontier (Box.Icc M), ∀ z ∈ Set.Icc d₁ d₂,
      (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ ⋃ Q ∈ P, frontier (Box.Icc Q) := by
    intro y hyFr z hz
    rcases lt_or_eq_of_le hz.2 with hzlt | rfl
    · obtain ⟨t, htS, hzt⟩ := (lt_csSup_iff hSbdd hSne).mp hzlt
      exact htS.2.2 y hyFr z ⟨hz.1, hzt.le⟩
    · have hcl : IsClosed (⋃ Q ∈ P, frontier (Box.Icc Q)) :=
        P.finite_toSet.isClosed_biUnion fun Q _ ↦ isClosed_frontier
      rw [← hcl.closure_eq, mem_closure_iff]; intro V hV hpV
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hpV
      let z' := max d₁ (d₂ - ε / 2)
      have hz'lt : z' < d₂ := max_lt (lt_of_lt_of_le hd₁lt hd₂₀le) (by linarith)
      obtain ⟨t, htS, hz't⟩ := (lt_csSup_iff hSbdd hSne).mp hz'lt
      refine ⟨Fin.snoc y z', hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun c ↦ ?_)),
        htS.2.2 y hyFr z' ⟨le_max_left _ _, hz't.le⟩⟩
      refine Fin.lastCases ?_ (fun i ↦ by simp [hε]) c
      simp only [Fin.snoc_last, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right d₁ (d₂ - ε / 2)]
  refine ⟨d₂, hd₂₀le, (isVirtualMaximalSurfaceN_def R P d₁ d₂ M).mpr
    ⟨hd₁lo, lt_of_lt_of_le hd₁lt hd₂₀le, hd₂le, hMsubR, hFr₂⟩, fun d' hd' hVms' ↦ ?_⟩
  obtain ⟨_, _, hd'hi, _, hFr'⟩ := isVirtualMaximalSurfaceN_def R P d₁ d' M ▸ hVms'
  have : d' ≤ d₂ := le_csSup hSbdd ⟨hd₂₀le.trans hd'.le, hd'hi, hFr'⟩
  linarith

private lemma exists_straddling_maximalSurfaceN_of_maximal_vms_lt {R : Box (Fin (m + 1))}
    {P : Finset (Box (Fin (m + 1)))} (hmin : IsMinimalLocallyRegulated R P)
    {d₁ d₂ : ℝ} {M₁ : Box (Fin m)} (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂ M₁)
    (hd₂lt : d₂ < R.upper (Fin.last m))
    (hmax : ∀ d' : ℝ, d₂ < d' → ¬ IsVirtualMaximalSurfaceN R P d₁ d' M₁) :
    IsLevelN R P d₂ ∧ ∃ N : Box (Fin m), IsMaximalSurfaceN R P d₂ (Box.Icc N) ∧
      (Box.Ioo N ∩ frontier (Box.Icc M₁)).Nonempty := by
  classical
  have hpart := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  obtain ⟨hd₁lo, hd₁lt, _, hM₁subR, hFr₁⟩ := isVirtualMaximalSurfaceN_def R P d₁ d₂ M₁ ▸ hVms
  let Z : Finset ℝ := {R.upper (Fin.last m)} ∪ (P.image fun Q ↦ Q.lower (Fin.last m)) ∪
    (P.image fun Q ↦ Q.upper (Fin.last m))
  obtain ⟨δ, hδpos, hδgap⟩ := exists_gap_gt_vms Z d₂
  have hd'lt : d₂ + δ < R.upper (Fin.last m) := hδgap (R.upper (Fin.last m)) (by simp [Z]) hd₂lt
  have hnotVms : ¬ IsVirtualMaximalSurfaceN R P d₁ (d₂ + δ) M₁ := hmax (d₂ + δ) (by linarith)
  rw [isVirtualMaximalSurfaceN_def] at hnotVms
  push Not at hnotVms
  obtain ⟨y, hyFr, z, hz, hnotFr⟩ := hnotVms hd₁lo (by linarith) hd'lt.le hM₁subR
  have hpR : (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff_last.mpr
    ⟨hM₁subR ((Box.isCompact_Icc M₁).isClosed.closure_eq ▸ hyFr.1),
      by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨Q, hQP, hpQ⟩ := exists_boxIoo_of_not_mem_union_frontier hpart hpR hnotFr
  obtain ⟨hyQ, hQlo, hQup⟩ := snoc_mem_boxIoo_iff_last.mp hpQ
  have hz_gt : d₂ < z := by
    by_contra hle; push Not at hle
    exact boxIoo_disjoint_union_frontier hpart hQP hpQ (hFr₁ y hyFr z ⟨hz.1, hle⟩)
  have hQlo_le : Q.lower (Fin.last m) ≤ d₂ := by
    by_contra hgt; push Not at hgt
    have := hδgap (Q.lower (Fin.last m))
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQP))) hgt
    linarith [hz.2]
  have hQlo_eq : Q.lower (Fin.last m) = d₂ := by
    rcases lt_or_eq_of_le hQlo_le with hlt | heq
    · exact absurd (hFr₁ y hyFr d₂ ⟨hd₁lt.le, le_rfl⟩)
        (boxIoo_disjoint_union_frontier hpart hQP
          (snoc_mem_boxIoo_iff_last.mpr ⟨hyQ, hlt, by linarith⟩))
    · exact heq
  have hd₂Ioo : d₂ ∈ Set.Ioo (R.lower (Fin.last m)) (R.upper (Fin.last m)) :=
    ⟨by linarith, hd₂lt⟩
  obtain ⟨N, hNsurf, hQN⟩ := exists_maximalSurfaceN_box_of_mem_levelAboveN hmin hd₂Ioo
    (mem_levelAboveN_iff.mpr ⟨hQP, hQlo_eq⟩)
  exact ⟨(isMaximalSurfaceN_def R P d₂ _ ▸ hNsurf).1, N, hNsurf, y,
    boxIoo_mono_vms hQN hyQ, hyFr⟩

end VmsExistence

/-! ### 3. Tree Ordering Lemma and Forbidden-Triple Obstruction -/

section ForbiddenTriple

variable {m : ℕ}

private lemma leafLabelPath_zero_ne_zero_of_pos {k : ℕ} (hk : 0 < k)
    (T : LabelledFullSimpleTree k) (m : Fin (k + 1)) :
    T.leafLabelPath m ⟨0, hk⟩ = -1 ∨ T.leafLabelPath m ⟨0, hk⟩ = 1 := by
  cases k with
  | zero => omega
  | succ k' => exact T.leafLabelPath_zero_ne_zero m

/-- Tree ordering lemma on `LabelledFullSimpleTree`: if `ℓ₁ < ℓ₂`, then all leaves with nonzero
label at `ℓ₂` share the exact same label at `ℓ₁`. -/
private lemma leafLabelPath_eq_of_lt_nonzero {k : ℕ} (T : LabelledFullSimpleTree k)
    {ℓ₁ ℓ₂ : Fin k} (hℓ : ℓ₁ < ℓ₂) {m₁ m₂ : Fin (k + 1)}
    (hm₁ : T.leafLabelPath m₁ ℓ₂ ≠ 0) (hm₂ : T.leafLabelPath m₂ ℓ₂ ≠ 0) :
    T.leafLabelPath m₁ ℓ₁ = T.leafLabelPath m₂ ℓ₁ := by
  induction T with
  | root => exact ℓ₁.elim0
  | @extend k' T' leaf ih =>
    obtain ⟨ℓ₁', rfl⟩ : ∃ ℓ₁' : Fin k', ℓ₁'.castSucc = ℓ₁ :=
      Fin.exists_castSucc_eq.mpr fun h ↦ by
        rw [h] at hℓ; exact absurd hℓ (not_lt.mpr (Fin.le_last _))
    refine Fin.lastCases ?_ (fun ℓ₂' hℓ hm₁ hm₂ ↦ ?_) ℓ₂ hℓ hm₁ hm₂
    · intro _ hm₁ hm₂
      have hparent : ∀ a : Fin (k' + 2),
          (T'.extend leaf).leafLabelPath a (Fin.last k') ≠ 0 →
          (T'.extend leaf).leafLabelPath a ℓ₁'.castSucc = T'.leafLabelPath leaf ℓ₁' := fun a ha ↦ by
        refine Fin.lastCases
          (fun _ ↦ by rw [LabelledFullSimpleTree.leafLabelPath_extend_last, Fin.lastCases_castSucc])
          (fun a' ha' ↦ ?_) a ha
        rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc, Fin.lastCases_last] at ha'
        have ha'eq : a' = leaf := by by_contra hne; simp [hne] at ha'
        subst ha'eq
        rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc, Fin.lastCases_castSucc]
      exact (hparent m₁ hm₁).trans (hparent m₂ hm₂).symm
    · have hprev : ∀ a : Fin (k' + 2), ∃ a' : Fin (k' + 1),
          ∀ ℓ' : Fin k', (T'.extend leaf).leafLabelPath a ℓ'.castSucc = T'.leafLabelPath a' ℓ' :=
        fun a ↦ Fin.lastCases
          ⟨leaf, fun ℓ' ↦ by
            rw [LabelledFullSimpleTree.leafLabelPath_extend_last, Fin.lastCases_castSucc]⟩
          (fun a' ↦ ⟨a', fun ℓ' ↦ by
            rw [LabelledFullSimpleTree.leafLabelPath_extend_castSucc, Fin.lastCases_castSucc]⟩) a
      obtain ⟨m₁', hm₁'⟩ := hprev m₁; obtain ⟨m₂', hm₂'⟩ := hprev m₂
      rw [hm₁' ℓ₁', hm₂' ℓ₁']
      exact ih (Fin.castSucc_lt_castSucc_iff.mp hℓ) (hm₁' ℓ₂' ▸ hm₁) (hm₂' ℓ₂' ▸ hm₂)

private lemma boxIcc_inter_eq_Icc_vms {n : ℕ} (P R : Box (Fin n)) :
    Box.Icc P ∩ Box.Icc R =
      Set.Icc (fun i ↦ max (P.lower i) (R.lower i)) (fun i ↦ min (P.upper i) (R.upper i)) := by
  ext y
  simp only [Set.mem_inter_iff, mem_boxIcc_iff, Set.mem_Icc, Pi.le_def, max_le_iff, le_min_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h.1 i).1, (h.2 i).1⟩, fun i ↦ ⟨(h.1 i).2, (h.2 i).2⟩⟩⟩

private lemma upper_eq_iff_of_boxIcc_inter_vms {n : ℕ} {B Q R : Box (Fin n)}
    (hIcc : Box.Icc B = Box.Icc Q ∩ Box.Icc R) {i : Fin n} {d : ℝ} (hlt : d < R.upper i) :
    B.upper i = d ↔ Q.upper i = d := by
  have hb := (Set.Icc_eq_Icc_iff fun j ↦ (B.lower_lt_upper j).le).mp
    (boxIcc_inter_eq_Icc_vms Q R ▸ hIcc)
  have hmin : B.upper i = min (Q.upper i) (R.upper i) := congr_fun hb.2 i
  rw [hmin]; constructor
  · intro h; rcases min_cases (Q.upper i) (R.upper i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · intro h; rw [h, min_eq_left hlt.le]

/-- Unified forbidden-triple obstruction: if `M₁` is a virtual maximal surface from `d₁` to `d₂ <
R.upper (Fin.last m)` and `N` is a maximal surface on level `d₂` with `(Box.Ioo N ∩
Box.Ioo M₁).Nonempty`, there cannot exist distinct coordinates `i ≠ j` in `Fin m` such that `N`
straddles a face of `M₁` in coordinate `i` while `M₁` straddles a face of `N` in coordinate `j`. -/
private lemma not_forbidden_triple_of_vms_and_maximalSurfaceN {R : Box (Fin (m + 1))}
    {P : Finset (Box (Fin (m + 1)))} (hmin : IsMinimalLocallyRegulated R P)
    {d₁ d₂ : ℝ} {M₁ N : Box (Fin m)} (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂ M₁)
    (hd₂lt : d₂ < R.upper (Fin.last m)) (hN : IsMaximalSurfaceN R P d₂ (Box.Icc N))
    (hmeet : (Box.Ioo N ∩ Box.Ioo M₁).Nonempty)
    {i j : Fin m} (hij : i ≠ j) {w_i g_j : ℝ}
    (hw_side : w_i = M₁.lower i ∨ w_i = M₁.upper i) (hw_in : w_i ∈ Set.Ioo (N.lower i) (N.upper i))
    (hg_side : g_j = N.lower j ∨ g_j = N.upper j)
    (hg_in : g_j ∈ Set.Ioo (M₁.lower j) (M₁.upper j)) : False := by
  classical
  have hpart := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  obtain ⟨hd₁lo, hd₁lt, _, hM₁subR, hFr₁⟩ := isVirtualMaximalSurfaceN_def R P d₁ d₂ M₁ ▸ hVms
  obtain ⟨_, hNsubU, _, _, _⟩ := isMaximalSurfaceN_def R P d₂ (Box.Icc N) ▸ hN
  have hNsubR : Box.Icc N ⊆ Box.Icc (R.face (Fin.last m)) :=
    hNsubU.trans (by
      rw [levelUnionN_def]
      exact Set.iUnion₂_subset fun Q hQ ↦ Box.le_iff_Icc.mp
        (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelowN_iff.mp hQ).1) (Fin.last m)))
  obtain ⟨u, huN, huM₁⟩ := hmeet
  let y : Fin m → ℝ := Function.update (Function.update u i w_i) j g_j
  let z : Fin (m + 1) → ℝ := Fin.snoc y d₂
  have hy_i : y i = w_i := by simp [y, hij]
  have hy_j : y j = g_j := by simp [y]
  have hy_other : ∀ r : Fin m, r ≠ i → r ≠ j → y r = u r := fun r hri hrj ↦ by simp [y, hri, hrj]
  have hM₁bd := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hM₁subR)
  have hNbd := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hNsubR)
  have hzR : z ∈ Box.Ioo R := snoc_mem_boxIoo_iff_last.mpr ⟨mem_boxIoo_iff.mpr fun r ↦ by
    by_cases hri : r = i
    · subst hri; rw [hy_i]
      exact ⟨lt_of_le_of_lt (hNbd.1 r) hw_in.1, lt_of_lt_of_le hw_in.2 (hNbd.2 r)⟩
    · by_cases hrj : r = j
      · subst hrj; rw [hy_j]
        exact ⟨lt_of_le_of_lt (hM₁bd.1 r) hg_in.1, lt_of_lt_of_le hg_in.2 (hM₁bd.2 r)⟩
      · rw [hy_other r hri hrj]
        have hu := mem_boxIoo_iff.mp huM₁ r
        exact ⟨lt_of_le_of_lt (hM₁bd.1 r) hu.1, lt_of_lt_of_le hu.2 (hM₁bd.2 r)⟩,
    by linarith, hd₂lt⟩
  let G : Finset ℝ := {d₂ - d₁, w_i - N.lower i, N.upper i - w_i,
      g_j - M₁.lower j, M₁.upper j - g_j} ∪
    Finset.univ.biUnion fun r : Fin m ↦
      {u r - N.lower r, N.upper r - u r, u r - M₁.lower r, M₁.upper r - u r}
  obtain ⟨r_max, hr_pos, hrgap⟩ := exists_gap_gt_vms G 0
  have hr_d : r_max < d₂ - d₁ := by linarith [hrgap (d₂ - d₁) (by simp [G]) (by linarith)]
  have hr_wi_lo : r_max < w_i - N.lower i := by
    linarith [hrgap (w_i - N.lower i) (by simp [G]) (sub_pos.mpr hw_in.1)]
  have hr_wi_up : r_max < N.upper i - w_i := by
    linarith [hrgap (N.upper i - w_i) (by simp [G]) (sub_pos.mpr hw_in.2)]
  have hr_gj_lo : r_max < g_j - M₁.lower j := by
    linarith [hrgap (g_j - M₁.lower j) (by simp [G]) (sub_pos.mpr hg_in.1)]
  have hr_gj_up : r_max < M₁.upper j - g_j := by
    linarith [hrgap (M₁.upper j - g_j) (by simp [G]) (sub_pos.mpr hg_in.2)]
  have hr_u : ∀ r : Fin m, r_max < u r - N.lower r ∧ r_max < N.upper r - u r ∧
      r_max < u r - M₁.lower r ∧ r_max < M₁.upper r - u r := fun r ↦ by
    have hN' := mem_boxIoo_iff.mp huN r; have hM' := mem_boxIoo_iff.mp huM₁ r
    have hmem : ∀ t ∈ ({u r - N.lower r, N.upper r - u r,
        u r - M₁.lower r, M₁.upper r - u r} : Finset ℝ), t ∈ G := fun t ht ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ht⟩)
    exact ⟨by linarith [hrgap _ (hmem _ (by simp)) (sub_pos.mpr hN'.1)],
      by linarith [hrgap _ (hmem _ (by simp)) (sub_pos.mpr hN'.2)],
      by linarith [hrgap _ (hmem _ (by simp)) (sub_pos.mpr hM'.1)],
      by linarith [hrgap _ (hmem _ (by simp)) (sub_pos.mpr hM'.2)]⟩
  obtain ⟨R_s, _, hzRs, hRs_rad, hmin_s, hdisj⟩ :=
    exists_restrict_isMinimalAbout_disjoint hmin hzR hr_pos
  let k : ℕ := boundaryRank (restrictFinset P R_s : Set (Box (Fin (m + 1)))) z
  obtain ⟨idx, T, hidx, hPs_eq⟩ := exists_treePartition_of_isMinimalAbout hmin_s
  have hzRs' := snoc_mem_boxIoo_iff_last.mp hzRs
  have hLU_inter : Box.Icc (R_s.face (Fin.last m)) ∩ levelUnionN P d₂ =
      levelUnionN (restrictFinset P R_s) d₂ := by
    ext v; simp only [Set.mem_inter_iff, levelUnionN_def, Set.mem_iUnion, mem_levelBelowN_iff,
      exists_prop, mem_restrictFinset_iff]; constructor
    · rintro ⟨hvRs, Q, ⟨hQP, hQup⟩, hvQ⟩
      have hptQ : (Fin.snoc v d₂ : Fin (m + 1) → ℝ) ∈ Box.Icc Q := snoc_mem_boxIcc_iff_last.mpr
        ⟨hvQ, hQup ▸ (Q.lower_lt_upper (Fin.last m)).le, hQup.ge⟩
      have hptRs : (Fin.snoc v d₂ : Fin (m + 1) → ℝ) ∈ Box.Icc R_s :=
        snoc_mem_boxIcc_iff_last.mpr ⟨hvRs, hzRs'.2.1.le, hzRs'.2.2.le⟩
      have hzQ : z ∈ Box.Icc Q := by
        by_contra hnot; exact Set.disjoint_left.mp (hdisj Q hQP hnot) hptRs hptQ
      obtain ⟨B, hB, -⟩ := exists_interBox_of_mem_boxIoo hzQ hzRs
      have hIcc := interBox_eq_some_iff.mp hB
      have hptB : (Fin.snoc v d₂ : Fin (m + 1) → ℝ) ∈ Box.Icc B := hIcc.symm ▸ ⟨hptQ, hptRs⟩
      exact ⟨B, ⟨⟨Q, hQP, hIcc⟩, (upper_eq_iff_of_boxIcc_inter_vms hIcc hzRs'.2.2).mpr hQup⟩,
        (snoc_mem_boxIcc_iff_last.mp hptB).1⟩
    · rintro ⟨B, ⟨⟨Q, hQP, hIcc⟩, hBup⟩, hvB⟩
      have hpt : (Fin.snoc v d₂ : Fin (m + 1) → ℝ) ∈ Box.Icc Q ∩ Box.Icc R_s := hIcc ▸
        snoc_mem_boxIcc_iff_last.mpr ⟨hvB, hBup ▸ (B.lower_lt_upper (Fin.last m)).le, hBup.ge⟩
      exact ⟨(snoc_mem_boxIcc_iff_last.mp hpt.2).1, Q,
        ⟨hQP, (upper_eq_iff_of_boxIcc_inter_vms hIcc hzRs'.2.2).mp hBup⟩,
        (snoc_mem_boxIcc_iff_last.mp hpt.1).1⟩
  have hyN : y ∈ Box.Icc N := mem_boxIcc_iff.mpr fun r ↦ by
    by_cases hri : r = i
    · subst hri; rw [hy_i]; exact ⟨hw_in.1.le, hw_in.2.le⟩
    · by_cases hrj : r = j
      · subst hrj; rw [hy_j]; rcases hg_side with h | h <;> rw [h]
        · exact ⟨le_rfl, (N.lower_lt_upper r).le⟩
        · exact ⟨(N.lower_lt_upper r).le, le_rfl⟩
      · rw [hy_other r hri hrj]; exact mem_boxIcc_iff.mp (Box.Ioo_subset_Icc N huN) r
  have hlast_in : Fin.last m ∈ Set.range idx := by
    obtain ⟨B, hB, -⟩ := Set.mem_iUnion₂.mp (levelUnionN_def (restrictFinset P R_s) d₂ ▸
      (hLU_inter ▸ ⟨Box.Ioo_subset_Icc _ hzRs'.1, hNsubU hyN⟩ :
        y ∈ levelUnionN (restrictFinset P R_s) d₂))
    by_contra hnot
    have hemp := (levelUnionN_treePartition R_s z hmin_s.mem_boxIoo hidx T).1 hnot
    rw [← hPs_eq] at hemp
    exact absurd (show B ∈ levelBelowN (restrictFinset P R_s) (z (Fin.last m)) by
      simpa [z, Fin.snoc_last] using hB) (by rw [hemp]; simp)
  obtain ⟨C, hCeq, hC0, hCj⟩ :=
    (levelUnionN_treePartition R_s z hmin_s.mem_boxIoo hidx T).2 hlast_in
  have hCeq' : Box.Icc (R_s.face (Fin.last m)) ∩ levelUnionN P d₂ = Box.Icc C := by
    rw [hLU_inter, hPs_eq]; simpa [z, Fin.snoc_last] using hCeq
  have hCN : Box.Icc (R_s.face (Fin.last m)) ∩ Box.Icc N = Box.Icc C := by
    refine Set.Subset.antisymm ((Set.inter_subset_inter_right _ hNsubU).trans hCeq'.subset) ?_
    obtain ⟨w, hwRs, hwN⟩ := mem_closure_iff.mp (closure_boxIoo N ▸ hyN)
      (Box.Ioo (R_s.face (Fin.last m))) (isOpen_boxIoo_vms _) hzRs'.1
    have hCintU : Box.Ioo C ⊆ interior (levelUnionN P d₂) :=
      interior_maximal (fun v hv ↦ (hCeq'.symm ▸ Box.Ioo_subset_Icc C hv).2) (isOpen_boxIoo_vms C)
    have hwC : w ∈ Box.Ioo C := by
      have hsub : Box.Ioo (R_s.face (Fin.last m)) ∩ interior (levelUnionN P d₂) ⊆
          Box.Icc (R_s.face (Fin.last m)) ∩ levelUnionN P d₂ :=
        fun v hv ↦ ⟨Box.Ioo_subset_Icc _ hv.1, interior_subset hv.2⟩
      have hNintU : Box.Ioo N ⊆ interior (levelUnionN P d₂) :=
        interior_boxIcc N ▸ interior_mono hNsubU
      have hwIn := interior_maximal hsub ((isOpen_boxIoo_vms _).inter isOpen_interior)
        ⟨hwRs, hNintU hwN⟩
      rwa [hCeq', interior_boxIcc] at hwIn
    have hCsubN : Box.Icc C ⊆ Box.Icc N := by
      obtain ⟨_, _, _, _, hNmax⟩ := isMaximalSurfaceN_def R P d₂ (Box.Icc N) ▸ hN
      have hUconn : IsConnected (Box.Ioo N ∪ Box.Ioo C) :=
        ⟨⟨w, Or.inl hwN⟩, (isConnected_boxIoo_vms N).2.union w hwN hwC (isConnected_boxIoo_vms C).2⟩
      have hsubInt : Box.Ioo N ∪ Box.Ioo C ⊆ interior (Box.Icc N ∪ Box.Icc C) :=
        interior_maximal (Set.union_subset_union (Box.Ioo_subset_Icc N) (Box.Ioo_subset_Icc C))
          ((isOpen_boxIoo_vms N).union (isOpen_boxIoo_vms C))
      have hreg : Box.Icc N ∪ Box.Icc C = closure (interior (Box.Icc N ∪ Box.Icc C)) :=
        Set.Subset.antisymm (by
          conv_lhs => rw [← closure_boxIoo N, ← closure_boxIoo C, ← closure_union]
          exact closure_mono hsubInt)
          (((Box.isCompact_Icc N).isClosed.union
            (Box.isCompact_Icc C).isClosed).closure_subset_iff.mpr interior_subset)
      have hEq := hNmax (Box.Icc N ∪ Box.Icc C)
        (Set.union_subset hNsubU (fun v hv ↦ (hCeq'.symm ▸ hv).2)) hreg
        ⟨⟨w, hsubInt (Or.inl hwN)⟩, hUconn.2.subset_closure hsubInt
          (by rw [closure_union, closure_boxIoo, closure_boxIoo]; exact interior_subset)⟩
        Set.subset_union_left
      exact hEq ▸ Set.subset_union_right
    exact Set.subset_inter (hCeq' ▸ Set.inter_subset_left) hCsubN
  have hCbd := (Set.Icc_eq_Icc_iff fun r ↦ (C.lower_lt_upper r).le).mp
    (boxIcc_inter_eq_Icc_vms (R_s.face (Fin.last m)) N ▸ hCN.symm)
  have hCne : C ≠ R_s.face (Fin.last m) := by
    intro hEq
    have hRsj := mem_boxIoo_iff.mp hzRs'.1 j
    rw [box_face_last_lower, box_face_last_upper, hy_j] at hRsj
    rcases hg_side with hg | hg
    · have h1 := congr_fun hCbd.1 j
      have hle : R_s.lower j.castSucc ≤ N.lower j := by linarith
      rw [hEq, box_face_last_lower, max_eq_right hle] at h1
      linarith
    · have h2 := congr_fun hCbd.2 j
      have hle : N.upper j ≤ R_s.upper j.castSucc := by linarith
      rw [hEq, box_face_last_upper, min_eq_right hle] at h2
      linarith
  have hkpos : 0 < k := let ⟨ℓ, _⟩ := hlast_in; (Nat.zero_le ℓ.val).trans_lt ℓ.isLt
  have hidx0 : idx ⟨0, hkpos⟩ = j.castSucc := by
    refine Fin.lastCases (motive := fun c ↦ idx ⟨0, hkpos⟩ = c → c = j.castSucc)
      (fun h ↦ absurd (hC0 hkpos h) hCne) (fun r₀ hr₀ ↦ ?_) (idx ⟨0, hkpos⟩) rfl
    by_contra hne
    have hr₀ne : r₀ ≠ j := fun h ↦ hne (congr_arg Fin.castSucc h)
    have hside := hCj hkpos r₀ hr₀
    have hRsr := mem_boxIoo_iff.mp hzRs'.1 r₀
    have hrad := hRs_rad r₀.castSucc
    simp only [z, Fin.snoc_castSucc] at hside hrad
    rw [box_face_last_lower, box_face_last_upper] at hRsr
    have hClo : C.lower r₀ = R_s.lower r₀.castSucc := by
      have h1 := congr_fun hCbd.1 r₀; rw [box_face_last_lower] at h1
      rw [h1, max_eq_left]; by_cases hri : r₀ = i
      · subst hri; rw [hy_i] at hrad; linarith
      · rw [hy_other r₀ hri hr₀ne] at hrad; linarith [(hr_u r₀).1]
    have hCup : C.upper r₀ = R_s.upper r₀.castSucc := by
      have h2 := congr_fun hCbd.2 r₀; rw [box_face_last_upper] at h2
      rw [h2, min_eq_left]; by_cases hri : r₀ = i
      · subst hri; rw [hy_i] at hrad; linarith
      · rw [hy_other r₀ hri hr₀ne] at hrad; linarith [(hr_u r₀).2.1]
    rcases hside with h | h <;> linarith
  have hbuild : ∀ t_j : ℝ, R_s.lower j.castSucc < t_j → t_j < R_s.upper j.castSucc → t_j ≠ g_j →
      ∃ mB : Fin (k + 1), ∃ ℓW : Fin k, idx ℓW = i.castSucc ∧ T.leafLabelPath mB ℓW ≠ 0 ∧
        (g_j < t_j → T.leafLabelPath mB ⟨0, hkpos⟩ = 1) ∧
        (t_j < g_j → T.leafLabelPath mB ⟨0, hkpos⟩ = -1) := by
    intro t_j htlo htup htne
    let q : Fin m → ℝ := fun r ↦
      if r = i then w_i else if r = j then t_j else (u r + R_s.upper r.castSucc) / 2
    let z₀ : ℝ := (R_s.lower (Fin.last m) + d₂) / 2
    let p : Fin (m + 1) → ℝ := Fin.snoc q z₀
    have hqFr : q ∈ frontier (Box.Icc M₁) := mem_boxIcc_iff_not_mem_boxIoo_frontier.mpr
      ⟨mem_boxIcc_iff.mpr fun r ↦ by
        by_cases hri : r = i
        · subst hri; simp only [q, ↓reduceIte]
          rcases hw_side with h | h <;> rw [h]
          · exact ⟨le_rfl, (M₁.lower_lt_upper r).le⟩
          · exact ⟨(M₁.lower_lt_upper r).le, le_rfl⟩
        · by_cases hrj : r = j
          · subst hrj; simp only [q, hri, ↓reduceIte]
            have hrad := hRs_rad r.castSucc; simp only [z, Fin.snoc_castSucc, hy_j] at hrad
            exact ⟨by linarith, by linarith⟩
          · simp only [q, hri, hrj, ↓reduceIte]
            have hrad := hRs_rad r.castSucc
            simp only [z, Fin.snoc_castSucc, hy_other r hri hrj] at hrad
            have hu := mem_boxIoo_iff.mp huM₁ r
            have hRsr := mem_boxIoo_iff.mp hzRs'.1 r
            rw [box_face_last_upper, hy_other r hri hrj] at hRsr
            exact ⟨by linarith, by linarith [(hr_u r).2.2.2]⟩,
      i, by simp [q, hw_side]⟩
    have hz₀Icc : z₀ ∈ Set.Icc d₁ d₂ := by
      have hrad := hRs_rad (Fin.last m); simp only [z, Fin.snoc_last] at hrad
      exact ⟨by dsimp [z₀]; linarith [hzRs'.2.1], by dsimp [z₀]; linarith [hzRs'.2.1]⟩
    have hpFrP : p ∈ ⋃ Q ∈ P, frontier (Box.Icc Q) := hFr₁ q hqFr z₀ hz₀Icc
    have hpRs : p ∈ Box.Ioo R_s := snoc_mem_boxIoo_iff_last.mpr ⟨mem_boxIoo_iff.mpr fun r ↦ by
      rw [box_face_last_lower, box_face_last_upper]
      by_cases hri : r = i
      · subst hri; simp only [q, ↓reduceIte]
        have h := mem_boxIoo_iff.mp hzRs'.1 r
        rwa [box_face_last_lower, box_face_last_upper, hy_i] at h
      · by_cases hrj : r = j
        · subst hrj; simp only [q, hri, ↓reduceIte]; exact ⟨htlo, htup⟩
        · simp only [q, hri, hrj, ↓reduceIte]
          have := mem_boxIoo_iff.mp hzRs'.1 r
          rw [box_face_last_lower, box_face_last_upper, hy_other r hri hrj] at this
          exact ⟨by linarith, by linarith⟩,
      by dsimp [z₀]; linarith [hzRs'.2.1], by dsimp [z₀]; linarith [hzRs'.2.1, hzRs'.2.2]⟩
    obtain ⟨Q, hQP, hpFrQ⟩ := Set.mem_iUnion₂.mp hpFrP
    have hpQ : p ∈ Box.Icc Q := (Box.isCompact_Icc Q).isClosed.closure_eq ▸ hpFrQ.1
    have hzQ : z ∈ Box.Icc Q := by
      by_contra hnot
      exact Set.disjoint_left.mp (hdisj Q hQP hnot) (Box.Ioo_subset_Icc R_s hpRs) hpQ
    obtain ⟨B, hB, -⟩ := exists_interBox_of_mem_boxIoo hzQ hzRs
    have hIcc := interBox_eq_some_iff.mp hB
    have hBmem : B ∈ treePartition R_s z hmin_s.mem_boxIoo idx T :=
      hPs_eq ▸ mem_restrictFinset_iff.mpr ⟨Q, hQP, hIcc⟩
    obtain ⟨mB, rfl⟩ := mem_treePartition_iff.mp hBmem
    set B := treeBox R_s z hmin_s.mem_boxIoo idx T mB
    have hpB : p ∈ Box.Icc B := hIcc.symm ▸ ⟨hpQ, Box.Ioo_subset_Icc R_s hpRs⟩
    have hpNotIooB : p ∉ Box.Ioo B := fun h ↦ by
      have hBIoo : Box.Ioo B = Box.Ioo Q ∩ Box.Ioo R_s := by
        rw [← interior_boxIcc B, hIcc, interior_inter, interior_boxIcc Q, interior_boxIcc R_s]
      exact hpFrQ.2 (interior_boxIcc Q ▸ (hBIoo ▸ h).1)
    obtain ⟨-, c, hc_side⟩ := mem_boxIcc_iff_not_mem_boxIoo_frontier.mp
      ⟨(Box.isCompact_Icc B).isClosed.closure_eq.symm ▸ hpB, by rwa [interior_boxIcc]⟩
    have hBcoords := ((isAbout_iff_coords (hPs_eq ▸ hmin_s.isPartition.isCover)).mp
      (hPs_eq ▸ hmin_s.isAbout)).2 B hBmem c
    have hc_eq : c = i.castSucc := by
      by_contra hne
      have hp_ne : p c ≠ z c ∧ p c ≠ R_s.lower c ∧ p c ≠ R_s.upper c := by
        refine Fin.lastCases ?_ (fun r hne' ↦ ?_) c hne
        · intro _
          simp only [p, z, z₀, Fin.snoc_last]
          exact ⟨by linarith [hzRs'.2.1], by linarith [hzRs'.2.1],
            by linarith [hzRs'.2.1, hzRs'.2.2]⟩
        · have hri : r ≠ i := fun h ↦ hne' (congr_arg Fin.castSucc h)
          simp only [p, z, Fin.snoc_castSucc]
          by_cases hrj : r = j
          · subst hrj; simp only [q, hri, ↓reduceIte, hy_j]
            exact ⟨htne, htlo.ne', htup.ne⟩
          · simp only [q, hri, hrj, ↓reduceIte, hy_other r hri hrj]
            have hRsr := mem_boxIoo_iff.mp hzRs'.1 r
            rw [box_face_last_lower, box_face_last_upper, hy_other r hri hrj] at hRsr
            exact ⟨by linarith, by linarith, by linarith⟩
      rcases hc_side with h | h
      · rcases hBcoords.1 with h1 | h1 <;> rw [h1] at h <;> [exact hp_ne.1 h; exact hp_ne.2.1 h]
      · rcases hBcoords.2 with h1 | h1 <;> rw [h1] at h <;> [exact hp_ne.1 h; exact hp_ne.2.2 h]
    subst hc_eq
    have hbi_ne : boundaryIncidence B z i.castSucc ≠ 0 := by
      intro h0
      have hpz : p i.castSucc = z i.castSucc := by simp [p, q, z, hy_i]
      rw [hpz] at hc_side
      obtain ⟨h1, h2⟩ := boundaryIncidence_eq_zero_iff.mp h0
      exact hc_side.elim (fun h ↦ h1 h) (fun h ↦ h2 h)
    have hi_in : i.castSucc ∈ Set.range idx := by
      by_contra hnot
      exact hbi_ne ((boundaryIncidence_treeBox_eq R_s z hmin_s.mem_boxIoo hidx T mB).2
        i.castSucc hnot)
    obtain ⟨ℓW, hℓW⟩ := hi_in
    refine ⟨mB, ℓW, hℓW, ?_, fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · rwa [← (boundaryIncidence_treeBox_eq R_s z hmin_s.mem_boxIoo hidx T mB).1 ℓW, hℓW]
    · have h0ne := leafLabelPath_zero_ne_zero_of_pos hkpos T mB
      have hbi0 := (boundaryIncidence_treeBox_eq R_s z hmin_s.mem_boxIoo hidx T mB).1 ⟨0, hkpos⟩
      rw [hidx0] at hbi0
      rcases h0ne with hm1 | h1
      · exfalso
        have hup : B.upper j.castSucc = z j.castSucc :=
          (boundaryIncidence_eq_neg_one_iff.mp (hbi0.trans hm1)).symm
        have hpj := (mem_boxIcc_iff.mp hpB j.castSucc).2
        simp only [p, q, z, Fin.snoc_castSucc, hij.symm, ↓reduceIte, hy_j] at hpj hup
        linarith
      · exact h1
    · have h0ne := leafLabelPath_zero_ne_zero_of_pos hkpos T mB
      have hbi0 := (boundaryIncidence_treeBox_eq R_s z hmin_s.mem_boxIoo hidx T mB).1 ⟨0, hkpos⟩
      rw [hidx0] at hbi0
      rcases h0ne with hm1 | h1
      · exact hm1
      · exfalso
        have hlo : B.lower j.castSucc = z j.castSucc :=
          (boundaryIncidence_eq_one_iff.mp (hbi0.trans h1)).symm
        have hpj := (mem_boxIcc_iff.mp hpB j.castSucc).1
        simp only [p, q, z, Fin.snoc_castSucc, hij.symm, ↓reduceIte, hy_j] at hpj hlo
        linarith
  have hRsj := mem_boxIoo_iff.mp hzRs'.1 j
  rw [box_face_last_lower, box_face_last_upper, hy_j] at hRsj
  obtain ⟨m₁, ℓW₁, hℓW₁, hm₁W, hm₁_pos, -⟩ :=
    hbuild ((g_j + R_s.upper j.castSucc) / 2) (by linarith) (by linarith) (by linarith)
  obtain ⟨m₂, ℓW₂, hℓW₂, hm₂W, -, hm₂_neg⟩ :=
    hbuild ((R_s.lower j.castSucc + g_j) / 2) (by linarith) (by linarith) (by linarith)
  have hℓeq : ℓW₁ = ℓW₂ := hidx (hℓW₁.trans hℓW₂.symm)
  subst hℓeq
  have h0lt : (⟨0, hkpos⟩ : Fin k) < ℓW₁ := by
    apply lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _))
    intro h0eq; have h1 := congr_arg idx h0eq
    rw [hidx0, hℓW₁] at h1; exact hij (Fin.castSucc_inj.mp h1.symm)
  have hsame := leafLabelPath_eq_of_lt_nonzero T h0lt hm₁W hm₂W
  have h1 := hm₁_pos (by linarith); have h2 := hm₂_neg (by linarith)
  omega

/-- Axis-straddle lemma: under Case (ii) (where `N` does not contain `M₁`), any maximal surface `N`
on level `d₂` whose interior meets `frontier (Box.Icc M₁)` agrees with `M₁` in all but a unique
coordinate `i₀`, where `N` strictly straddles either `M₁.lower i₀` or `M₁.upper i₀`. -/
private lemma axis_straddle_of_vms_and_maximalSurfaceN {R : Box (Fin (m + 1))}
    {P : Finset (Box (Fin (m + 1)))} (hmin : IsMinimalLocallyRegulated R P)
    {d₁ d₂ : ℝ} {M₁ N : Box (Fin m)} (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂ M₁)
    (hd₂lt : d₂ < R.upper (Fin.last m)) (hN : IsMaximalSurfaceN R P d₂ (Box.Icc N))
    (hstr : (Box.Ioo N ∩ frontier (Box.Icc M₁)).Nonempty) (hnotsub : ¬ Box.Icc M₁ ⊆ Box.Icc N) :
    ∃ i₀ : Fin m, (∀ r : Fin m, r ≠ i₀ → N.lower r = M₁.lower r ∧ N.upper r = M₁.upper r) ∧
      ((N.lower i₀ < M₁.lower i₀ ∧ M₁.lower i₀ < N.upper i₀ ∧ N.upper i₀ < M₁.upper i₀) ∨
       (M₁.lower i₀ < N.lower i₀ ∧ N.lower i₀ < M₁.upper i₀ ∧ M₁.upper i₀ < N.upper i₀)) := by
  have hmeet : (Box.Ioo N ∩ Box.Ioo M₁).Nonempty := inter_boxIoo_nonempty_of_inter_frontier hstr
  obtain ⟨u, huN, huM₁⟩ := hmeet
  obtain ⟨y, hyN, hyFr⟩ := hstr
  obtain ⟨-, i₀, hi₀_side⟩ := mem_boxIcc_iff_not_mem_boxIoo_frontier.mp hyFr
  have hw_in : y i₀ ∈ Set.Ioo (N.lower i₀) (N.upper i₀) := mem_boxIoo_iff.mp hyN i₀
  have hnotbd : ¬ (∀ r : Fin m, N.lower r ≤ M₁.lower r ∧ M₁.upper r ≤ N.upper r) := fun h ↦
    hnotsub (Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun r ↦ (h r).1, fun r ↦ (h r).2⟩))
  push Not at hnotbd
  obtain ⟨j₀, hj₀⟩ := hnotbd
  have hgj_ex : ∃ g : ℝ, (g = N.lower j₀ ∨ g = N.upper j₀) ∧
      g ∈ Set.Ioo (M₁.lower j₀) (M₁.upper j₀) := by
    have huN' := mem_boxIoo_iff.mp huN j₀; have huM' := mem_boxIoo_iff.mp huM₁ j₀
    by_cases h1 : M₁.lower j₀ < N.lower j₀
    · exact ⟨N.lower j₀, Or.inl rfl, h1, huN'.1.trans huM'.2⟩
    · exact ⟨N.upper j₀, Or.inr rfl, huM'.1.trans huN'.2, hj₀ (not_lt.mp h1)⟩
  obtain ⟨g₀, hg₀_side, hg₀_in⟩ := hgj_ex
  have hij_eq : i₀ = j₀ := by
    by_contra hne
    exact not_forbidden_triple_of_vms_and_maximalSurfaceN hmin hVms hd₂lt hN ⟨u, huN, huM₁⟩ hne
      hi₀_side hw_in hg₀_side hg₀_in
  subst hij_eq
  refine ⟨i₀, fun r hr ↦ ?_, ?_⟩
  · have huN' := mem_boxIoo_iff.mp huN r; have huM' := mem_boxIoo_iff.mp huM₁ r
    constructor
    · apply le_antisymm
      · by_contra hlt; push Not at hlt
        exact not_forbidden_triple_of_vms_and_maximalSurfaceN hmin hVms hd₂lt hN ⟨u, huN, huM₁⟩
          hr.symm hi₀_side hw_in (Or.inl rfl) ⟨hlt, huN'.1.trans huM'.2⟩
      · by_contra hlt; push Not at hlt
        exact not_forbidden_triple_of_vms_and_maximalSurfaceN hmin hVms hd₂lt hN ⟨u, huN, huM₁⟩
          hr (Or.inl rfl) ⟨hlt, huM'.1.trans huN'.2⟩ hg₀_side hg₀_in
    · apply le_antisymm
      · by_contra hlt; push Not at hlt
        exact not_forbidden_triple_of_vms_and_maximalSurfaceN hmin hVms hd₂lt hN ⟨u, huN, huM₁⟩
          hr (Or.inr rfl) ⟨huN'.1.trans huM'.2, hlt⟩ hg₀_side hg₀_in
      · by_contra hlt; push Not at hlt
        exact not_forbidden_triple_of_vms_and_maximalSurfaceN hmin hVms hd₂lt hN ⟨u, huN, huM₁⟩
          hr.symm hi₀_side hw_in (Or.inr rfl) ⟨huM'.1.trans huN'.2, hlt⟩
  · rcases hi₀_side with hlo | hup
    · rw [hlo] at hw_in
      rcases hg₀_side with hgl | hgu
      · rw [hgl] at hg₀_in; linarith [hw_in.1, hg₀_in.1]
      · exact Or.inl ⟨hw_in.1, hw_in.2, hgu ▸ hg₀_in.2⟩
    · rw [hup] at hw_in
      rcases hg₀_side with hgl | hgu
      · exact Or.inr ⟨hgl ▸ hg₀_in.1, hgl ▸ hg₀_in.2, hw_in.2⟩
      · rw [hgu] at hg₀_in; linarith [hw_in.2, hg₀_in.2]

end ForbiddenTriple

/-! ### 4. Theorem `\label{thm:maxsurface1}` -/

section MaxSurfaceExtension

variable {m : ℕ}

/-- Theorem `\label{thm:maxsurface1}`: let `P` be a minimal locally regulated partition of an
`(m + 1)`-dimensional box `R`, and let `M₁ : Box (Fin m)` be a virtual maximal surface from `d₁`
to `d₂` with `R.lower (Fin.last m) ≤ d₁ < d₂ < R.upper (Fin.last m)` and `d₂` largest such.
Then either:
- (i) there is a unique maximal surface `M₂ : Box (Fin m)` on level `d₂` with
  `Box.Icc M₁ ⊂ Box.Icc M₂`; or
- (ii) there exist `d₃ > d₂` and a virtual maximal surface `M₂ : Box (Fin m)` from `d₂` to `d₃`
  such that `Box.Icc M₁ ⊂ Box.Icc M₂`, `M₁` and `M₂` differ in a unique coordinate `i : Fin m`,
  and every point of `Box.Icc M₂ \ Box.Icc M₁` lies in a maximal surface `N` on level `d₂` whose
  open interior meets `Box.Ioo M₁`. -/
theorem exists_maximalSurface_or_virtualMaximalSurface_of_maximal_vms
    {R : Box (Fin (m + 1))} {P : Finset (Box (Fin (m + 1)))}
    (hmin : IsMinimalLocallyRegulated R P) {d₁ d₂ : ℝ} {M₁ : Box (Fin m)}
    (hVms : IsVirtualMaximalSurfaceN R P d₁ d₂ M₁) (hd₂lt : d₂ < R.upper (Fin.last m))
    (hmax : ∀ d' : ℝ, d₂ < d' → ¬ IsVirtualMaximalSurfaceN R P d₁ d' M₁) :
    (∃! M₂ : Box (Fin m), IsMaximalSurfaceN R P d₂ (Box.Icc M₂) ∧ Box.Icc M₁ ⊂ Box.Icc M₂) ∨
    (∃ d₃ : ℝ, d₂ < d₃ ∧ ∃ M₂ : Box (Fin m), IsVirtualMaximalSurfaceN R P d₂ d₃ M₂ ∧
      Box.Icc M₁ ⊂ Box.Icc M₂ ∧
      (∃! i : Fin m, (M₁.lower i, M₁.upper i) ≠ (M₂.lower i, M₂.upper i)) ∧
      ∀ a ∈ Box.Icc M₂ \ Box.Icc M₁, ∃ N : Box (Fin m),
        IsMaximalSurfaceN R P d₂ (Box.Icc N) ∧ a ∈ Box.Icc N ∧
          (Box.Ioo N ∩ Box.Ioo M₁).Nonempty) := by
  classical
  have hpart := (isMinimalLocallyRegulated_def R P ▸ hmin).1
  obtain ⟨hd₁lo, hd₁lt, _, hM₁subR, hFr₁⟩ := isVirtualMaximalSurfaceN_def R P d₁ d₂ M₁ ▸ hVms
  by_cases hCase1 : ∃ M₂ : Box (Fin m),
      IsMaximalSurfaceN R P d₂ (Box.Icc M₂) ∧ Box.Icc M₁ ⊂ Box.Icc M₂
  · left; obtain ⟨M₂, hM₂surf, hM₁ssub⟩ := hCase1
    refine ⟨M₂, ⟨hM₂surf, hM₁ssub⟩, fun M₂' ⟨hM₂'surf, hM₁ssub'⟩ ↦ ?_⟩
    obtain ⟨w, hw⟩ := exists_mem_boxIoo M₁
    exact maximalSurfaceN_box_eq_of_inter_boxIoo hM₂'surf hM₂surf
      ⟨w, boxIoo_mono_vms hM₁ssub'.1 hw, boxIoo_mono_vms hM₁ssub.1 hw⟩
  · right
    have hnot_sub : ∀ N : Box (Fin m), IsMaximalSurfaceN R P d₂ (Box.Icc N) →
        (Box.Ioo N ∩ frontier (Box.Icc M₁)).Nonempty → ¬ Box.Icc M₁ ⊆ Box.Icc N := by
      intro N hNsurf hstr hsub
      by_cases hEq : Box.Icc M₁ = Box.Icc N
      · obtain ⟨y, hyN, hyFr⟩ := hstr
        exact hyFr.2 (interior_boxIcc M₁ ▸ (Box.Icc.injective hEq ▸ hyN))
      · exact hCase1 ⟨N, hNsurf, ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩⟩
    obtain ⟨hlev₂, N₀, hN₀surf, hN₀str⟩ :=
      exists_straddling_maximalSurfaceN_of_maximal_vms_lt hmin hVms hd₂lt hmax
    obtain ⟨i₀, hN₀_other, hN₀_str⟩ := axis_straddle_of_vms_and_maximalSurfaceN hmin hVms hd₂lt
      hN₀surf hN₀str (hnot_sub N₀ hN₀surf hN₀str)
    have hall_i₀ : ∀ N : Box (Fin m), IsMaximalSurfaceN R P d₂ (Box.Icc N) →
        (Box.Ioo N ∩ frontier (Box.Icc M₁)).Nonempty →
        (∀ r : Fin m, r ≠ i₀ → N.lower r = M₁.lower r ∧ N.upper r = M₁.upper r) ∧
        ((N.lower i₀ < M₁.lower i₀ ∧ M₁.lower i₀ < N.upper i₀ ∧ N.upper i₀ < M₁.upper i₀) ∨
         (M₁.lower i₀ < N.lower i₀ ∧ N.lower i₀ < M₁.upper i₀ ∧ M₁.upper i₀ < N.upper i₀)) := by
      intro N hNsurf hNstr
      obtain ⟨j, hN_other, hN_str⟩ := axis_straddle_of_vms_and_maximalSurfaceN hmin hVms hd₂lt
        hNsurf hNstr (hnot_sub N hNsurf hNstr)
      have hj_eq : j = i₀ := by
        by_contra hne
        obtain ⟨u₀, hu₀N₀, hu₀M₁⟩ := inter_boxIoo_nonempty_of_inter_frontier hN₀str
        obtain ⟨u, huN, huM₁⟩ := inter_boxIoo_nonempty_of_inter_frontier hNstr
        let v : Fin m → ℝ := fun r ↦
          if r = i₀ then u₀ i₀ else if r = j then u j else (M₁.lower r + M₁.upper r) / 2
        have hvN₀ : v ∈ Box.Ioo N₀ := mem_boxIoo_iff.mpr fun r ↦ by
          by_cases h1 : r = i₀
          · subst h1; simpa [v] using mem_boxIoo_iff.mp hu₀N₀ r
          · rw [(hN₀_other r h1).1, (hN₀_other r h1).2]
            by_cases h2 : r = j
            · subst h2; simpa [v, h1] using mem_boxIoo_iff.mp huM₁ r
            · simp only [v, h1, h2, ↓reduceIte]; constructor <;> linarith [M₁.lower_lt_upper r]
        have hvN : v ∈ Box.Ioo N := mem_boxIoo_iff.mpr fun r ↦ by
          by_cases h2 : r = j
          · subst h2; simpa [v, hne] using mem_boxIoo_iff.mp huN r
          · rw [(hN_other r h2).1, (hN_other r h2).2]
            by_cases h1 : r = i₀
            · subst h1; simpa [v] using mem_boxIoo_iff.mp hu₀M₁ r
            · simp only [v, h1, h2, ↓reduceIte]; constructor <;> linarith [M₁.lower_lt_upper r]
        have hEq : N = N₀ := maximalSurfaceN_box_eq_of_inter_boxIoo hNsurf hN₀surf ⟨v, hvN, hvN₀⟩
        subst hEq
        have := (hN_other i₀ (Ne.symm hne))
        rcases hN₀_str with h | h <;> linarith
      subst hj_eq; exact ⟨hN_other, hN_str⟩
    let IsLo (N : Box (Fin m)) : Prop := IsMaximalSurfaceN R P d₂ (Box.Icc N) ∧
      (∀ r : Fin m, r ≠ i₀ → N.lower r = M₁.lower r ∧ N.upper r = M₁.upper r) ∧
      N.lower i₀ < M₁.lower i₀ ∧ M₁.lower i₀ < N.upper i₀ ∧ N.upper i₀ < M₁.upper i₀
    let IsHi (N : Box (Fin m)) : Prop := IsMaximalSurfaceN R P d₂ (Box.Icc N) ∧
      (∀ r : Fin m, r ≠ i₀ → N.lower r = M₁.lower r ∧ N.upper r = M₁.upper r) ∧
      M₁.lower i₀ < N.lower i₀ ∧ N.lower i₀ < M₁.upper i₀ ∧ M₁.upper i₀ < N.upper i₀
    have hLo_uniq : ∀ N₁ N₂, IsLo N₁ → IsLo N₂ → N₁ = N₂ := fun N₁ N₂ h1 h2 ↦ by
      let mid : Fin m → ℝ := fun r ↦
        if r = i₀ then M₁.lower i₀ else (M₁.lower r + M₁.upper r) / 2
      refine maximalSurfaceN_box_eq_of_inter_boxIoo h1.1 h2.1 ⟨mid, ?_, ?_⟩
      · refine mem_boxIoo_iff.mpr fun r ↦ by
          by_cases hr : r = i₀
          · subst hr; simp only [mid, ↓reduceIte]; exact ⟨h1.2.2.1, h1.2.2.2.1⟩
          · simp only [mid, hr, ↓reduceIte]; rw [(h1.2.1 r hr).1, (h1.2.1 r hr).2]
            constructor <;> linarith [M₁.lower_lt_upper r]
      · refine mem_boxIoo_iff.mpr fun r ↦ by
          by_cases hr : r = i₀
          · subst hr; simp only [mid, ↓reduceIte]; exact ⟨h2.2.2.1, h2.2.2.2.1⟩
          · simp only [mid, hr, ↓reduceIte]; rw [(h2.2.1 r hr).1, (h2.2.1 r hr).2]
            constructor <;> linarith [M₁.lower_lt_upper r]
    have hHi_uniq : ∀ N₁ N₂, IsHi N₁ → IsHi N₂ → N₁ = N₂ := fun N₁ N₂ h1 h2 ↦ by
      let mid : Fin m → ℝ := fun r ↦
        if r = i₀ then M₁.upper i₀ else (M₁.lower r + M₁.upper r) / 2
      refine maximalSurfaceN_box_eq_of_inter_boxIoo h1.1 h2.1 ⟨mid, ?_, ?_⟩
      · refine mem_boxIoo_iff.mpr fun r ↦ by
          by_cases hr : r = i₀
          · subst hr; simp only [mid, ↓reduceIte]; exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
          · simp only [mid, hr, ↓reduceIte]; rw [(h1.2.1 r hr).1, (h1.2.1 r hr).2]
            constructor <;> linarith [M₁.lower_lt_upper r]
      · refine mem_boxIoo_iff.mpr fun r ↦ by
          by_cases hr : r = i₀
          · subst hr; simp only [mid, ↓reduceIte]; exact ⟨h2.2.2.2.1, h2.2.2.2.2⟩
          · simp only [mid, hr, ↓reduceIte]; rw [(h2.2.1 r hr).1, (h2.2.1 r hr).2]
            constructor <;> linarith [M₁.lower_lt_upper r]
    let a₂ : ℝ := if h : ∃ N, IsLo N then h.choose.lower i₀ else M₁.lower i₀
    let b₂ : ℝ := if h : ∃ N, IsHi N then h.choose.upper i₀ else M₁.upper i₀
    have ha₂_le : a₂ ≤ M₁.lower i₀ := by
      dsimp [a₂]; split_ifs with h
      · exact h.choose_spec.2.2.1.le
      · exact le_rfl
    have hb₂_ge : M₁.upper i₀ ≤ b₂ := by
      dsimp [b₂]; split_ifs with h
      · exact h.choose_spec.2.2.2.2.le
      · exact le_rfl
    have hstrict : a₂ < M₁.lower i₀ ∨ M₁.upper i₀ < b₂ := by
      rcases hN₀_str with hlo | hhi
      · left; have hex : ∃ N, IsLo N := ⟨N₀, hN₀surf, hN₀_other, hlo⟩
        simp only [a₂, dite_eq_left, hex]; exact hex.choose_spec.2.2.1
      · right; have hex : ∃ N, IsHi N := ⟨N₀, hN₀surf, hN₀_other, hhi⟩
        simp only [b₂, dite_eq_left, hex]; exact hex.choose_spec.2.2.2.2
    let M₂ : Box (Fin m) :=
      ⟨Function.update M₁.lower i₀ a₂, Function.update M₁.upper i₀ b₂, fun r ↦ by
        by_cases hr : r = i₀
        · subst hr; simp only [Function.update_self]; linarith [M₁.lower_lt_upper r]
        · simp only [Function.update_of_ne hr]; exact M₁.lower_lt_upper r⟩
    have hM₁_sub_M₂ : Box.Icc M₁ ⊆ Box.Icc M₂ := Box.le_iff_Icc.mp <|
      Box.le_iff_bounds.mpr ⟨fun r ↦ by
        by_cases hr : r = i₀
        · subst hr; simpa [M₂] using ha₂_le
        · simp [M₂, hr], fun r ↦ by
        by_cases hr : r = i₀
        · subst hr; simpa [M₂] using hb₂_ge
        · simp [M₂, hr]⟩
    have hM₁_ssub_M₂ : Box.Icc M₁ ⊂ Box.Icc M₂ := ssubset_iff_subset_ne.mpr
      ⟨hM₁_sub_M₂, fun hEq ↦ by
        have hbox := Box.Icc.injective hEq
        have h1 : M₁.lower i₀ = a₂ := by
          have := congr_fun (congr_arg Box.lower hbox) i₀; simpa [M₂] using this
        have h2 : M₁.upper i₀ = b₂ := by
          have := congr_fun (congr_arg Box.upper hbox) i₀; simpa [M₂] using this
        rcases hstrict with h | h <;> linarith⟩
    have hNsubM₂ : ∀ N : Box (Fin m), (IsLo N ∨ IsHi N) → Box.Icc N ⊆ Box.Icc M₂ := by
      intro N hLH; refine Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun r ↦ ?_, fun r ↦ ?_⟩)
      · by_cases hr : r = i₀
        · subst hr; simp only [M₂, Function.update_self]
          rcases hLH with hLo | hHi
          · have hex : ∃ N', IsLo N' := ⟨N, hLo⟩
            simp only [a₂, dite_eq_left, hex]
            rw [hLo_uniq hex.choose N hex.choose_spec hLo]
          · linarith [hHi.2.2.1]
        · simp only [M₂, Function.update_of_ne hr]
          rcases hLH with hLo | hHi
          · rw [(hLo.2.1 r hr).1]
          · rw [(hHi.2.1 r hr).1]
      · by_cases hr : r = i₀
        · subst hr; simp only [M₂, Function.update_self]
          rcases hLH with hLo | hHi
          · linarith [hLo.2.2.2.2]
          · have hex : ∃ N', IsHi N' := ⟨N, hHi⟩
            simp only [b₂, dite_eq_left, hex]
            rw [hHi_uniq hex.choose N hex.choose_spec hHi]
        · simp only [M₂, Function.update_of_ne hr]
          rcases hLH with hLo | hHi
          · rw [(hLo.2.1 r hr).2]
          · rw [(hHi.2.1 r hr).2]
    have hM₂subR : Box.Icc M₂ ⊆ Box.Icc (R.face (Fin.last m)) := by
      have hM₁bd := Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hM₁subR)
      refine Box.le_iff_Icc.mp (Box.le_iff_bounds.mpr ⟨fun r ↦ ?_, fun r ↦ ?_⟩)
      · by_cases hr : r = i₀
        · subst hr; simp only [M₂, Function.update_self]; dsimp [a₂]; split_ifs with h
          · have hsub : Box.Icc h.choose ⊆ Box.Icc (R.face (Fin.last m)) :=
              (isMaximalSurfaceN_def R P d₂ _ ▸ h.choose_spec.1).2.1.trans (by
                rw [levelUnionN_def]
                exact Set.iUnion₂_subset fun Q hQ ↦ Box.le_iff_Icc.mp
                  (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelowN_iff.mp hQ).1)
                    (Fin.last m)))
            exact (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hsub)).1 r
          · exact hM₁bd.1 r
        · simp only [M₂, Function.update_of_ne hr]; exact hM₁bd.1 r
      · by_cases hr : r = i₀
        · subst hr; simp only [M₂, Function.update_self]; dsimp [b₂]; split_ifs with h
          · have hsub : Box.Icc h.choose ⊆ Box.Icc (R.face (Fin.last m)) :=
              (isMaximalSurfaceN_def R P d₂ _ ▸ h.choose_spec.1).2.1.trans (by
                rw [levelUnionN_def]
                exact Set.iUnion₂_subset fun Q hQ ↦ Box.le_iff_Icc.mp
                  (Box.face_mono (hpart.isCover.le_of_mem (mem_levelBelowN_iff.mp hQ).1)
                    (Fin.last m)))
            exact (Box.le_iff_bounds.mp (Box.le_iff_Icc.mpr hsub)).2 r
          · exact hM₁bd.2 r
        · simp only [M₂, Function.update_of_ne hr]; exact hM₁bd.2 r
    have hdiff_cover : ∀ a ∈ Box.Icc M₂ \ Box.Icc M₁, ∃ N : Box (Fin m),
        (IsLo N ∨ IsHi N) ∧ a ∈ Box.Icc N := by
      intro a ⟨haM₂, haNotM₁⟩
      have ha_other : ∀ r : Fin m, r ≠ i₀ → M₁.lower r ≤ a r ∧ a r ≤ M₁.upper r := fun r hr ↦ by
        have := mem_boxIcc_iff.mp haM₂ r; simpa [M₂, hr] using this
      have ha_i₀ := mem_boxIcc_iff.mp haM₂ i₀; simp only [M₂, Function.update_self] at ha_i₀
      have hnot_i₀ : ¬ (M₁.lower i₀ ≤ a i₀ ∧ a i₀ ≤ M₁.upper i₀) := fun h ↦ haNotM₁ <|
        mem_boxIcc_iff.mpr fun r ↦ by
          by_cases hr : r = i₀
          · exact hr ▸ h
          · exact ha_other r hr
      push Not at hnot_i₀
      by_cases hlt : a i₀ < M₁.lower i₀
      · have hex : ∃ N, IsLo N := by
          by_contra hno; simp only [a₂, dite_eq_right, hno, not_false_eq_true] at ha_i₀; linarith
        refine ⟨hex.choose, Or.inl hex.choose_spec, mem_boxIcc_iff.mpr fun r ↦ ?_⟩
        by_cases hr : r = i₀
        · subst hr; simp only [a₂, dite_eq_left, hex] at ha_i₀
          exact ⟨ha_i₀.1, by linarith [hex.choose_spec.2.2.2.1]⟩
        · rw [(hex.choose_spec.2.1 r hr).1, (hex.choose_spec.2.1 r hr).2]; exact ha_other r hr
      · have hgt : M₁.upper i₀ < a i₀ := hnot_i₀ (not_lt.mp hlt)
        have hex : ∃ N, IsHi N := by
          by_contra hno; simp only [b₂, dite_eq_right, hno, not_false_eq_true] at ha_i₀; linarith
        refine ⟨hex.choose, Or.inr hex.choose_spec, mem_boxIcc_iff.mpr fun r ↦ ?_⟩
        by_cases hr : r = i₀
        · subst hr; simp only [b₂, dite_eq_left, hex] at ha_i₀
          exact ⟨by linarith [hex.choose_spec.2.2.2.1], ha_i₀.2⟩
        · rw [(hex.choose_spec.2.1 r hr).1, (hex.choose_spec.2.1 r hr).2]; exact ha_other r hr
    let Z : Finset ℝ := {R.upper (Fin.last m)} ∪ (P.image fun Q ↦ Q.lower (Fin.last m)) ∪
      (P.image fun Q ↦ Q.upper (Fin.last m))
    obtain ⟨δ, hδpos, hδgap⟩ := exists_gap_gt_vms Z d₂
    have hd₃lt : d₂ + δ < R.upper (Fin.last m) := hδgap (R.upper (Fin.last m)) (by simp [Z]) hd₂lt
    have hVms₂ : IsVirtualMaximalSurfaceN R P d₂ (d₂ + δ) M₂ := by
      refine (isVirtualMaximalSurfaceN_def R P d₂ (d₂ + δ) M₂).mpr
        ⟨by linarith, by linarith, hd₃lt.le, hM₂subR, fun y hyFr z hz ↦ ?_⟩
      by_contra hnot
      have hyM₂ : y ∈ Box.Icc M₂ := (Box.isCompact_Icc M₂).isClosed.closure_eq ▸ hyFr.1
      have hpR : (Fin.snoc y z : Fin (m + 1) → ℝ) ∈ Box.Icc R := snoc_mem_boxIcc_iff_last.mpr
        ⟨hM₂subR hyM₂, by linarith [hz.1], by linarith [hz.2]⟩
      obtain ⟨Q, hQP, hpQ⟩ := exists_boxIoo_of_not_mem_union_frontier hpart hpR hnot
      obtain ⟨hyQ, hQlo, hQup⟩ := snoc_mem_boxIoo_iff_last.mp hpQ
      have hQlo_le : Q.lower (Fin.last m) ≤ d₂ := by
        by_contra hgt; push Not at hgt
        have := hδgap (Q.lower (Fin.last m))
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQP))) hgt
        linarith [hz.2]
      rcases lt_or_eq_of_le hQlo_le with hQlo_lt | hQlo_eq
      · by_cases hyM₁ : y ∈ Box.Icc M₁
        · have hyFr₁ : y ∈ frontier (Box.Icc M₁) :=
            ⟨(Box.isCompact_Icc M₁).isClosed.closure_eq.symm ▸ hyM₁, fun hyInt ↦
              hyFr.2 (interior_boxIcc M₂ ▸ boxIoo_mono_vms hM₁_sub_M₂ (interior_boxIcc M₁ ▸ hyInt))⟩
          exact boxIoo_disjoint_union_frontier hpart hQP
            (snoc_mem_boxIoo_iff_last.mpr ⟨hyQ, hQlo_lt, by linarith [hz.1]⟩)
            (hFr₁ y hyFr₁ d₂ ⟨hd₁lt.le, le_rfl⟩)
        · obtain ⟨N, hNLH, hyN⟩ := hdiff_cover y ⟨hyM₂, hyM₁⟩
          have hNsurf : IsMaximalSurfaceN R P d₂ (Box.Icc N) := hNLH.elim (·.1) (·.1)
          have hNsubU := (isMaximalSurfaceN_def R P d₂ _ ▸ hNsurf).2.1
          obtain ⟨w, hwQ, hwN⟩ := mem_closure_iff.mp (closure_boxIoo N ▸ hyN)
            (Box.Ioo (Q.face (Fin.last m))) (isOpen_boxIoo_vms _) hyQ
          obtain ⟨Q', hQ'lb, hwQ'⟩ := Set.mem_iUnion₂.mp
            (levelUnionN_def P d₂ ▸ hNsubU (Box.Ioo_subset_Icc N hwN))
          obtain ⟨hQ'P, hQ'up⟩ := mem_levelBelowN_iff.mp hQ'lb
          have hmax' := max_lt hQlo_lt (hQ'up ▸ Q'.lower_lt_upper (Fin.last m))
          let z' := (max (Q.lower (Fin.last m)) (Q'.lower (Fin.last m)) + d₂) / 2
          have hEq := eq_of_boxIoo_inter_boxIcc_vms hpart hQP hQ'P (x := Fin.snoc w z')
            (snoc_mem_boxIoo_iff_last.mpr ⟨hwQ,
              by dsimp [z']; linarith [le_max_left (Q.lower (Fin.last m)) (Q'.lower (Fin.last m))],
              by dsimp [z']; linarith [hz.1]⟩)
            (snoc_mem_boxIcc_iff_last.mpr ⟨hwQ',
              by dsimp [z']; linarith [le_max_right (Q.lower (Fin.last m)) (Q'.lower (Fin.last m))],
              by dsimp [z']; linarith⟩)
          subst hEq; linarith [hz.1]
      · obtain ⟨NQ, hNQsurf, hQNQ⟩ := exists_maximalSurfaceN_box_of_mem_levelAboveN hmin
          ⟨by linarith, hd₂lt⟩ (mem_levelAboveN_iff.mpr ⟨hQP, hQlo_eq⟩)
        have hyNQ : y ∈ Box.Ioo NQ := boxIoo_mono_vms hQNQ hyQ
        by_cases hyM₁ : y ∈ Box.Icc M₁
        · have hyFr₁ : y ∈ frontier (Box.Icc M₁) :=
            ⟨(Box.isCompact_Icc M₁).isClosed.closure_eq.symm ▸ hyM₁, fun hyInt ↦
              hyFr.2 (interior_boxIcc M₂ ▸ boxIoo_mono_vms hM₁_sub_M₂ (interior_boxIcc M₁ ▸ hyInt))⟩
          obtain ⟨hNQ_other, hNQ_str⟩ := hall_i₀ NQ hNQsurf ⟨y, hyNQ, hyFr₁⟩
          have hNQ_sub : Box.Icc NQ ⊆ Box.Icc M₂ :=
            hNsubM₂ NQ (hNQ_str.elim (fun h ↦ Or.inl ⟨hNQsurf, hNQ_other, h⟩)
              (fun h ↦ Or.inr ⟨hNQsurf, hNQ_other, h⟩))
          exact hyFr.2 (interior_boxIcc M₂ ▸ boxIoo_mono_vms hNQ_sub hyNQ)
        · obtain ⟨N, hNLH, hyN⟩ := hdiff_cover y ⟨hyM₂, hyM₁⟩
          have hNsurf : IsMaximalSurfaceN R P d₂ (Box.Icc N) := hNLH.elim (·.1) (·.1)
          obtain ⟨w, hwNQ, hwN⟩ := mem_closure_iff.mp (closure_boxIoo N ▸ hyN)
            (Box.Ioo NQ) (isOpen_boxIoo_vms NQ) hyNQ
          have hEq : NQ = N := maximalSurfaceN_box_eq_of_inter_boxIoo hNQsurf hNsurf ⟨w, hwNQ, hwN⟩
          subst hEq
          exact hyFr.2 (interior_boxIcc M₂ ▸ boxIoo_mono_vms (hNsubM₂ NQ hNLH) hyNQ)
    refine ⟨d₂ + δ, by linarith, M₂, hVms₂, hM₁_ssub_M₂, ⟨i₀, ?_, ?_⟩, fun a ha ↦ ?_⟩
    · intro hEq
      have h1 : M₁.lower i₀ = a₂ := by
        have := congr_arg Prod.fst hEq; simpa [M₂] using this
      have h2 : M₁.upper i₀ = b₂ := by
        have := congr_arg Prod.snd hEq; simpa [M₂] using this
      rcases hstrict with h | h <;> linarith
    · intro r hr; by_contra hne
      exact hr (Prod.ext (by simp [M₂, hne]) (by simp [M₂, hne]))
    · obtain ⟨N, hNLH, haN⟩ := hdiff_cover a ha
      refine ⟨N, hNLH.elim (·.1) (·.1), haN, ?_⟩
      rcases hNLH with hLo | hHi
      · let w : Fin m → ℝ := fun r ↦
          if r = i₀ then (M₁.lower i₀ + N.upper i₀) / 2 else (M₁.lower r + M₁.upper r) / 2
        refine ⟨w, mem_boxIoo_iff.mpr fun r ↦ ?_, mem_boxIoo_iff.mpr fun r ↦ ?_⟩
        · by_cases hr : r = i₀
          · subst hr; simp only [w, ↓reduceIte]; constructor <;> linarith [hLo.2.2.1, hLo.2.2.2.1]
          · simp only [w, hr, ↓reduceIte]; rw [(hLo.2.1 r hr).1, (hLo.2.1 r hr).2]
            constructor <;> linarith [M₁.lower_lt_upper r]
        · by_cases hr : r = i₀
          · subst hr; simp only [w, ↓reduceIte]
            constructor <;> linarith [hLo.2.2.2.1, hLo.2.2.2.2]
          · simp only [w, hr, ↓reduceIte]; constructor <;> linarith [M₁.lower_lt_upper r]
      · let w : Fin m → ℝ := fun r ↦
          if r = i₀ then (N.lower i₀ + M₁.upper i₀) / 2 else (M₁.lower r + M₁.upper r) / 2
        refine ⟨w, mem_boxIoo_iff.mpr fun r ↦ ?_, mem_boxIoo_iff.mpr fun r ↦ ?_⟩
        · by_cases hr : r = i₀
          · subst hr; simp only [w, ↓reduceIte]
            constructor <;> linarith [hHi.2.2.2.1, hHi.2.2.2.2]
          · simp only [w, hr, ↓reduceIte]; rw [(hHi.2.1 r hr).1, (hHi.2.1 r hr).2]
            constructor <;> linarith [M₁.lower_lt_upper r]
        · by_cases hr : r = i₀
          · subst hr; simp only [w, ↓reduceIte]; constructor <;> linarith [hHi.2.2.1, hHi.2.2.2.1]
          · simp only [w, hr, ↓reduceIte]; constructor <;> linarith [M₁.lower_lt_upper r]

end MaxSurfaceExtension

end Papers.arxiv_2603_04693

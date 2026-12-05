module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PowerDomination.Forts
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Fort Number Bounds, Sharpness Thresholds, and Entrance Cover

Formalizes minimum fort structural results from Sections 3.2 and 3.3 of Bjorkman–English–Koch
(`Cost-Benefit Analysis for PMU Placement in Power Grids`):

- **Marginal observance bounds**: `two_le_powerDomMaxObs_sub_pred` (Lemma 3.4),
  `lemma_3_5_minFortNumber_ge_three_iff` (Lemma 3.5), `three_le_powerDomMaxObs_sub_pred`
  (Lemma 3.6), and `two_mul_powerDomNumber_le_card` (`2 * γ_P(G) ≤ |V(G)|`).
- **Sharpness constructions**: `disjointK2` (`(n/2) K_2`) and `case3Graph` with their exact
  minimum fort numbers, power domination numbers, and maximum observance bounds.
- **Minimal fort entrance cover**: `theorem_3_11_pds_in_minimal_fort_entrances` (Theorem 3.11)
  for connected finite graphs on at least three vertices.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. Marginal Observance and Minimum Fort Size (Lemmas 3.4–3.6, Observation 3.7) -/

section MarginalFort

variable {V : Type*}

private lemma walk_crosses_boundary {G : SimpleGraph V} {A : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a ∈ A, ∃ b, b ∉ A ∧ G.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ A
    · exact ih hy hv
    · exact ⟨x, hu, y, hy, hxy⟩

private lemma isFort_connectedComponent_supp {G : SimpleGraph V} (C : G.ConnectedComponent) :
    G.IsFort C.supp := by
  refine (G.isFort_iff C.supp).mpr ⟨C.nonempty_supp, fun x hx y hy hxy ↦ ?_⟩
  exfalso
  exact hx (C.mem_supp_of_adj_mem_supp hy hxy.symm)

private lemma exists_two_neighbors_of_three_le_connectedComponent [Finite V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) (hcard : 3 ≤ C.supp.ncard) :
    ∃ v ∈ C.supp, ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  have hlt1 : 1 < C.supp.ncard := by omega
  obtain ⟨u, hu, b, hb, hub⟩ := (Set.one_lt_ncard (Set.toFinite C.supp)).mp hlt1
  have hreach_ub : G.Reachable u b := C.reachable_of_mem_supp hu hb
  obtain ⟨p, _⟩ := hreach_ub.exists_isPath
  cases p with
  | nil => exact absurd rfl hub
  | @cons _ x _ hux _ =>
    have hxC : x ∈ C.supp := C.mem_supp_of_adj_mem_supp hu hux
    have hnot : ¬ C.supp ⊆ {u, x} := fun hsub ↦ by
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite ({u, x} : Set V))).trans
        (Set.ncard_insert_le u {x})
      simp only [Set.ncard_singleton] at hle
      omega
    obtain ⟨c, hcC, hc_not⟩ := Set.not_subset.mp hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc_not
    have hreach_uc : G.Reachable u c := C.reachable_of_mem_supp hu hcC
    obtain ⟨r, hr⟩ := hreach_uc.exists_isPath
    by_cases hmult : ∃ w : V, w ≠ x ∧ G.Adj u w
    · obtain ⟨w, hwx, huw⟩ := hmult
      exact ⟨u, hu, x, w, hwx.symm, hux, huw⟩
    · push Not at hmult
      cases r with
      | nil => exact absurd rfl hc_not.1
      | @cons _ y _ huy r' =>
        have hyx : y = x := by
          by_contra hne
          exact hmult y hne huy
        cases r' with
        | nil => exact absurd hyx hc_not.2
        | @cons _ z _ hyz r'' =>
          have hnodup : (u :: (Walk.cons hyz r'').support).Nodup := by
            simpa [Walk.support_cons] using hr.support_nodup
          have hu_not_r' : u ∉ (Walk.cons hyz r'').support := (List.nodup_cons.mp hnodup).1
          have hzu : z ≠ u := fun h ↦
            hu_not_r' (h ▸ List.mem_cons_of_mem _ (Walk.start_mem_support r''))
          exact ⟨x, hxC, u, z, hzu.symm, hux.symm, by simpa [hyx] using hyz⟩

private lemma two_le_ncard_sdiff_insert_pair {V : Type*} [Finite V] {A B : Set V}
    {x y : V} (hAB : A ⊆ B) (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∈ B) (hyB : y ∈ B)
    (hxy : x ≠ y) : A.ncard + 2 ≤ B.ncard := by
  have hsub : insert x (insert y A) ⊆ B := by
    intro v hv
    rcases hv with rfl | rfl | hvA
    · exact hxB
    · exact hyB
    · exact hAB hvA
  have h1 : x ∉ insert y A := by simp [hxy, hxA]
  have hc1 : (insert x (insert y A)).ncard = (insert y A).ncard + 1 :=
    Set.ncard_insert_of_notMem h1 (Set.toFinite _)
  have hc2 : (insert y A).ncard = A.ncard + 1 :=
    Set.ncard_insert_of_notMem hyA (Set.toFinite _)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite B)
  omega

private lemma exists_insert_two_le_ncard_observed [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hfort : 2 ≤ G.minFortNumber) {S : Finset V} (hnot : ¬ G.IsPowerDominatingSet (S : Set V)) :
    ∃ x : V, x ∉ S ∧
      (G.powerDomClosure (S : Set V)).ncard + 2 ≤
        (G.powerDomClosure (insert x (S : Set V))).ncard := by
  classical
  set Obs := G.powerDomClosure (S : Set V)
  by_cases hcomp : ∃ C : G.ConnectedComponent, Disjoint C.supp Obs
  · obtain ⟨C, hdisj⟩ := hcomp
    obtain ⟨x, hxC⟩ := C.nonempty_supp
    have hxObs : x ∉ Obs := Set.disjoint_left.mp hdisj hxC
    have hxS : x ∉ S := fun hx ↦ hxObs (G.subset_powerDomClosure _ hx)
    have hnotIso : ¬ G.IsIsolated x :=
      (G.two_le_minFortNumber_iff_forall_not_isIsolated).mp hfort x
    have hadj : ∃ y, G.Adj x y := by
      by_contra hnone; push Not at hnone
      exact hnotIso hnone
    obtain ⟨y, hxy⟩ := hadj
    have hyC : y ∈ C.supp := C.mem_supp_of_adj_mem_supp hxC hxy
    have hyObs : y ∉ Obs := Set.disjoint_left.mp hdisj hyC
    have hsub : Obs ⊆ G.powerDomClosure (insert x (S : Set V)) :=
      powerDomClosure_mono (Set.subset_insert _ _)
    have hxObs' : x ∈ G.powerDomClosure (insert x (S : Set V)) :=
      G.subset_powerDomClosure _ (Set.mem_insert _ _)
    have hyObs' : y ∈ G.powerDomClosure (insert x (S : Set V)) :=
      G.setClosedNeighborSet_subset_powerDomClosure _
        ((G.mem_setClosedNeighborSet _ y).mpr (Or.inr ⟨x, Set.mem_insert _ _, hxy⟩))
    exact ⟨x, hxS, two_le_ncard_sdiff_insert_pair hsub hxObs hyObs hxObs' hyObs'
      (G.ne_of_adj hxy)⟩
  · push Not at hcomp
    have hF : G.IsFort Obsᶜ := IsFort.compl_powerDomClosure hnot
    obtain ⟨u, huF⟩ := hF.nonempty
    obtain ⟨v, hvC, hvObs⟩ := Set.not_disjoint_iff.mp (hcomp (G.connectedComponentMk u))
    have hreach : G.Reachable u v :=
      (G.connectedComponentMk u).reachable_of_mem_supp
        ConnectedComponent.connectedComponentMk_mem hvC
    obtain ⟨p⟩ := hreach
    obtain ⟨y, hyF, x, hxF, hyx⟩ :=
      walk_crosses_boundary p huF (Set.notMem_compl_iff.mpr hvObs)
    have hxObs : x ∈ Obs := Set.notMem_compl_iff.mp hxF
    have hxS : x ∉ S := fun hx ↦
      hyF (G.setClosedNeighborSet_subset_powerDomClosure _
        ((G.mem_setClosedNeighborSet _ y).mpr (Or.inr ⟨x, hx, hyx.symm⟩)))
    obtain ⟨z, hzF, hzy, hxz⟩ := hF.exists_ne_adj hxF hyF hyx.symm
    have hyObs : y ∉ Obs := hyF
    have hzObs : z ∉ Obs := hzF
    have hsub : Obs ⊆ G.powerDomClosure (insert x (S : Set V)) :=
      powerDomClosure_mono (Set.subset_insert _ _)
    have hyObs' : y ∈ G.powerDomClosure (insert x (S : Set V)) :=
      G.setClosedNeighborSet_subset_powerDomClosure _
        ((G.mem_setClosedNeighborSet _ y).mpr (Or.inr ⟨x, Set.mem_insert _ _, hyx.symm⟩))
    have hzObs' : z ∈ G.powerDomClosure (insert x (S : Set V)) :=
      G.setClosedNeighborSet_subset_powerDomClosure _
        ((G.mem_setClosedNeighborSet _ z).mpr (Or.inr ⟨x, Set.mem_insert _ _, hxz⟩))
    exact ⟨x, hxS, two_le_ncard_sdiff_insert_pair hsub hyObs hzObs hyObs' hzObs' hzy.symm⟩

/-- **Lemma 3.4 (difference form)**: if `2 ≤ G.minFortNumber`, then each marginal observance step
`1 ≤ i ≤ γ_P(G)` adds at least `2` observed vertices. -/
theorem two_le_powerDomMaxObs_sub_pred [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hfort : 2 ≤ G.minFortNumber) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ G.powerDomNumber) :
    2 ≤ G.powerDomMaxObs i - G.powerDomMaxObs (i - 1) := by
  classical
  have hle : i - 1 ≤ Nat.card V :=
    (Nat.sub_le i 1).trans (hi₂.trans G.powerDomNumber_le_natCard)
  obtain ⟨S, hScard, hSobs⟩ := G.exists_finset_card_eq_powerDomMaxObs hle
  have hnot : ¬ G.IsPowerDominatingSet (S : Set V) := fun hpds ↦ by
    have := G.powerDomNumber_le_card_of_isPowerDominatingSet hpds
    omega
  obtain ⟨x, hxS, hinc⟩ := exists_insert_two_le_ncard_observed G hfort hnot
  have hcard1 : (insert x S).card = i := by
    rw [Finset.card_insert_of_notMem hxS, hScard]
    omega
  have hle_max :
      (G.powerDomClosure (insert x (S : Set V))).ncard ≤
        G.powerDomMaxObs i := by
    rw [← Finset.coe_insert, ← hcard1]
    exact G.ncard_powerDomClosure_le_powerDomMaxObs (insert x S)
  omega

/-- **Lemma 3.5**: A nonempty finite graph has minimum fort number at least `3` iff it has
neither isolated vertices nor twin vertices. -/
theorem lemma_3_5_minFortNumber_ge_three_iff [Finite V] [Nonempty V] (G : SimpleGraph V) :
    3 ≤ G.minFortNumber ↔ (∀ v : V, ¬ G.IsIsolated v) ∧ (∀ x y : V, ¬ G.AreTwinVertices x y) :=
  G.three_le_minFortNumber_iff

private lemma three_le_ncard_sdiff_insert_triple {V : Type*} [Finite V] {A B : Set V}
    {x y z : V} (hAB : A ⊆ B) (hxA : x ∉ A) (hyA : y ∉ A) (hzA : z ∉ A)
    (hxB : x ∈ B) (hyB : y ∈ B) (hzB : z ∈ B) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    A.ncard + 3 ≤ B.ncard := by
  have hsub : insert x (insert y (insert z A)) ⊆ B := by
    intro v hv
    rcases hv with rfl | rfl | rfl | hvA
    · exact hxB
    · exact hyB
    · exact hzB
    · exact hAB hvA
  have h1 : x ∉ insert y (insert z A) := by simp [hxy, hxz, hxA]
  have h2 : y ∉ insert z A := by simp [hyz, hyA]
  have hc1 : (insert x (insert y (insert z A))).ncard = (insert y (insert z A)).ncard + 1 :=
    Set.ncard_insert_of_notMem h1 (Set.toFinite _)
  have hc2 : (insert y (insert z A)).ncard = (insert z A).ncard + 1 :=
    Set.ncard_insert_of_notMem h2 (Set.toFinite _)
  have hc3 : (insert z A).ncard = A.ncard + 1 :=
    Set.ncard_insert_of_notMem hzA (Set.toFinite _)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite B)
  omega

private lemma exists_diff_neighbor_of_not_areTwinVertices {G : SimpleGraph V} {x₁ x₂ : V}
    (hne : x₁ ≠ x₂) (hntw : ¬ G.AreTwinVertices x₁ x₂) :
    (∃ y, y ≠ x₁ ∧ y ≠ x₂ ∧ G.Adj x₁ y ∧ ¬ G.Adj x₂ y) ∨
      (∃ y, y ≠ x₂ ∧ y ≠ x₁ ∧ G.Adj x₂ y ∧ ¬ G.Adj x₁ y) := by
  rw [areTwinVertices_iff] at hntw
  push Not at hntw
  obtain ⟨hopen, hclosed⟩ := hntw hne
  by_cases hadj : G.Adj x₁ x₂
  · have hmem1 : x₁ ∈ G.closedNeighborSet x₂ :=
      (G.mem_closedNeighborSet _ _).mpr (Or.inr hadj.symm)
    have hmem2 : x₂ ∈ G.closedNeighborSet x₁ := (G.mem_closedNeighborSet _ _).mpr (Or.inr hadj)
    by_cases hsub : G.closedNeighborSet x₁ ⊆ G.closedNeighborSet x₂
    · have hnot : ¬ G.closedNeighborSet x₂ ⊆ G.closedNeighborSet x₁ :=
        fun h ↦ hclosed (Set.Subset.antisymm hsub h)
      obtain ⟨y, hy2, hy1⟩ := Set.not_subset.mp hnot
      have hyx2 : y ≠ x₂ := fun h ↦ hy1 (h ▸ hmem2)
      have hyx1 : y ≠ x₁ := fun h ↦ hy1 (h ▸ G.self_mem_closedNeighborSet x₁)
      have hadj2 : G.Adj x₂ y := ((G.mem_closedNeighborSet _ _).mp hy2).resolve_left hyx2
      have hnadj1 : ¬ G.Adj x₁ y := fun h ↦ hy1 ((G.mem_closedNeighborSet _ _).mpr (Or.inr h))
      exact Or.inr ⟨y, hyx2, hyx1, hadj2, hnadj1⟩
    · obtain ⟨y, hy1, hy2⟩ := Set.not_subset.mp hsub
      have hyx1 : y ≠ x₁ := fun h ↦ hy2 (h ▸ hmem1)
      have hyx2 : y ≠ x₂ := fun h ↦ hy2 (h ▸ G.self_mem_closedNeighborSet x₂)
      have hadj1 : G.Adj x₁ y := ((G.mem_closedNeighborSet _ _).mp hy1).resolve_left hyx1
      have hnadj2 : ¬ G.Adj x₂ y := fun h ↦ hy2 ((G.mem_closedNeighborSet _ _).mpr (Or.inr h))
      exact Or.inl ⟨y, hyx1, hyx2, hadj1, hnadj2⟩
  · by_cases hsub : G.neighborSet x₁ ⊆ G.neighborSet x₂
    · have hnot : ¬ G.neighborSet x₂ ⊆ G.neighborSet x₁ :=
        fun h ↦ hopen (Set.Subset.antisymm hsub h)
      obtain ⟨y, hy2, hy1⟩ := Set.not_subset.mp hnot
      have hadj2 : G.Adj x₂ y := hy2
      have hnadj1 : ¬ G.Adj x₁ y := hy1
      have hyx2 : y ≠ x₂ := (G.ne_of_adj hadj2).symm
      have hyx1 : y ≠ x₁ := fun h ↦ hadj (h ▸ hadj2.symm)
      exact Or.inr ⟨y, hyx2, hyx1, hadj2, hnadj1⟩
    · obtain ⟨y, hy1, hy2⟩ := Set.not_subset.mp hsub
      have hadj1 : G.Adj x₁ y := hy1
      have hnadj2 : ¬ G.Adj x₂ y := hy2
      have hyx1 : y ≠ x₁ := (G.ne_of_adj hadj1).symm
      have hyx2 : y ≠ x₂ := fun h ↦ hadj (h ▸ hadj1)
      exact Or.inl ⟨y, hyx1, hyx2, hadj1, hnadj2⟩

private lemma closedNeighborSet_inter_eq_pair [Finite V] {G : SimpleGraph V} {X : Set V}
    {u a b : V} (hlt : (G.closedNeighborSet u ∩ X).ncard < 3)
    (ha : a ∈ G.closedNeighborSet u ∩ X) (hb : b ∈ G.closedNeighborSet u ∩ X) (hab : a ≠ b) :
    G.closedNeighborSet u ∩ X = {a, b} := by
  have hsub : {a, b} ⊆ G.closedNeighborSet u ∩ X := by
    intro v hv; rcases hv with rfl | rfl <;> assumption
  have hnc : (G.closedNeighborSet u ∩ X).ncard ≤ ({a, b} : Set V).ncard := by
    rw [Set.ncard_pair hab]; omega
  exact (Set.eq_of_subset_of_ncard_le hsub hnc (Set.toFinite _)).symm

private lemma exists_insert_three_le_ncard_observed [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hfort : 3 ≤ G.minFortNumber) {S : Finset V} (hnot : ¬ G.IsPowerDominatingSet (S : Set V)) :
    ∃ w : V, w ∉ S ∧
      (G.powerDomClosure (S : Set V)).ncard + 3 ≤
        (G.powerDomClosure (insert w (S : Set V))).ncard := by
  classical
  set Obs := G.powerDomClosure (S : Set V)
  set X := Obsᶜ
  have hX : G.IsFort X := IsFort.compl_powerDomClosure hnot
  by_cases hbig : ∃ v : V, 3 ≤ (G.closedNeighborSet v ∩ X).ncard
  · obtain ⟨v, hv⟩ := hbig
    have hvS : v ∉ S := fun hmem ↦ by
      have hsub : G.closedNeighborSet v ⊆ Obs := fun u hu ↦
        G.setClosedNeighborSet_subset_powerDomClosure _ (by
          rcases (G.mem_closedNeighborSet v u).mp hu with rfl | hadj
          · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inl hmem)
          · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨v, hmem, hadj⟩))
      have hemp : G.closedNeighborSet v ∩ X = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hsub)
      rw [hemp, Set.ncard_empty] at hv
      omega
    have hsub1 : Obs ⊆ G.powerDomClosure (insert v (S : Set V)) :=
      powerDomClosure_mono (Set.subset_insert _ _)
    have hsub2 : G.closedNeighborSet v ∩ X ⊆
        G.powerDomClosure (insert v (S : Set V)) := fun u hu ↦
      G.setClosedNeighborSet_subset_powerDomClosure _ (by
        rcases (G.mem_closedNeighborSet v u).mp hu.1 with rfl | hadj
        · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inl (Set.mem_insert _ _))
        · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨v, Set.mem_insert _ _, hadj⟩))
    have hdisj : Disjoint Obs (G.closedNeighborSet v ∩ X) :=
      disjoint_compl_right.mono_right Set.inter_subset_right
    have hunion : Obs ∪ (G.closedNeighborSet v ∩ X) ⊆
        G.powerDomClosure (insert v (S : Set V)) :=
      Set.union_subset hsub1 hsub2
    have hle := Set.ncard_le_ncard hunion (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at hle
    exact ⟨v, hvS, by omega⟩
  · push Not at hbig
    have hcross : ∃ x₁ ∈ X, ∃ z ∈ Obs, G.Adj z x₁ := by
      obtain ⟨u, huX⟩ := hX.nonempty
      set C := G.connectedComponentMk u
      by_cases hmeet : ∃ v ∈ C.supp, v ∈ Obs
      · obtain ⟨v, hvC, hvObs⟩ := hmeet
        have hreach : G.Reachable u v :=
          C.reachable_of_mem_supp ConnectedComponent.connectedComponentMk_mem hvC
        obtain ⟨p⟩ := hreach
        obtain ⟨x₁, hx₁, z, hz, hxz⟩ :=
          walk_crosses_boundary p huX (Set.notMem_compl_iff.mpr hvObs)
        exact ⟨x₁, hx₁, z, Set.notMem_compl_iff.mp hz, hxz.symm⟩
      · exfalso
        push Not at hmeet
        have hCsub : C.supp ⊆ X := fun v hvC ↦ hmeet v hvC
        have hCfort : G.IsFort C.supp := isFort_connectedComponent_supp C
        have h3 : 3 ≤ C.supp.ncard := hfort.trans (G.minFortNumber_le_of_isFort hCfort)
        obtain ⟨v, hvC, a, b, hab, hva, hvb⟩ :=
          exists_two_neighbors_of_three_le_connectedComponent C h3
        have haC : a ∈ C.supp := C.mem_supp_of_adj_mem_supp hvC hva
        have hbC : b ∈ C.supp := C.mem_supp_of_adj_mem_supp hvC hvb
        have hsub : {v, a, b} ⊆ G.closedNeighborSet v ∩ X := by
          intro w hw
          rcases hw with hw | hw | hw
          · rw [hw]; exact ⟨G.self_mem_closedNeighborSet v, hCsub hvC⟩
          · rw [hw]; exact ⟨(G.mem_closedNeighborSet v a).mpr (Or.inr hva), hCsub haC⟩
          · rw [hw]; exact ⟨(G.mem_closedNeighborSet v b).mpr (Or.inr hvb), hCsub hbC⟩
        have hv1 : v ∉ ({a, b} : Set V) := by
          simp [(G.ne_of_adj hva), (G.ne_of_adj hvb)]
        have h3le : 3 ≤ ({v, a, b} : Set V).ncard := by
          rw [Set.ncard_insert_of_notMem hv1 (Set.toFinite _), Set.ncard_pair hab]
        have hle := h3le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
        have := hbig v
        omega
    obtain ⟨x₁, hx₁X, z, hzObs, hzx₁⟩ := hcross
    have hzX : z ∉ X := fun hz ↦ hz hzObs
    obtain ⟨x₂, hx₂X, hx₂ne, hzx₂⟩ := hX.exists_ne_adj hzX hx₁X hzx₁
    have hN_z : G.closedNeighborSet z ∩ X = {x₁, x₂} :=
      closedNeighborSet_inter_eq_pair (hbig z)
        ⟨(G.mem_closedNeighborSet z x₁).mpr (Or.inr hzx₁), hx₁X⟩
        ⟨(G.mem_closedNeighborSet z x₂).mpr (Or.inr hzx₂), hx₂X⟩
        hx₂ne.symm
    have hntw : ¬ G.AreTwinVertices x₁ x₂ :=
      ((lemma_3_5_minFortNumber_ge_three_iff G).mp hfort).2 x₁ x₂
    wlog hdiff : ∃ y, y ≠ x₁ ∧ y ≠ x₂ ∧ G.Adj x₁ y ∧ ¬ G.Adj x₂ y generalizing x₁ x₂
    · have hcase := exists_diff_neighbor_of_not_areTwinVertices hx₂ne.symm hntw
      rcases hcase with h1 | h2
      · exact absurd h1 hdiff
      · have hNz' : G.closedNeighborSet z ∩ X = {x₂, x₁} := by
          rw [Set.pair_comm]; exact hN_z
        exact this x₂ hx₂X hzx₂ x₁ hx₁X hx₂ne.symm hzx₁ hNz'
          ((lemma_3_5_minFortNumber_ge_three_iff G).mp hfort |>.2 x₂ x₁) h2
    obtain ⟨y, hyx₁, hyx₂, hx₁y, hnx₂y⟩ := hdiff
    by_cases hyX : y ∈ X
    · have hzS : z ∉ S := fun hz ↦
        hx₁X (G.setClosedNeighborSet_subset_powerDomClosure _
          ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨z, hz, hzx₁⟩)))
      set S' : Set V := insert z (S : Set V)
      set Obs' := G.powerDomClosure S'
      have hsub : Obs ⊆ Obs' := powerDomClosure_mono (Set.subset_insert _ _)
      have hx₁Obs' : x₁ ∈ Obs' :=
        G.setClosedNeighborSet_subset_powerDomClosure _
          ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨z, Set.mem_insert _ _, hzx₁⟩))
      have hx₂Obs' : x₂ ∈ Obs' :=
        G.setClosedNeighborSet_subset_powerDomClosure _
          ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨z, Set.mem_insert _ _, hzx₂⟩))
      have hN_x₁ : G.closedNeighborSet x₁ ∩ X = {x₁, y} :=
        closedNeighborSet_inter_eq_pair (hbig x₁)
          ⟨G.self_mem_closedNeighborSet x₁, hx₁X⟩
          ⟨(G.mem_closedNeighborSet x₁ y).mpr (Or.inr hx₁y), hyX⟩
          hyx₁.symm
      have hyObs' : y ∈ Obs' := by
        by_contra hy_not
        have hzf : G.ZeroForces Obs' x₁ y := by
          refine (G.zeroForces_iff Obs' x₁ y).mpr ⟨hx₁Obs', hy_not, hx₁y, fun u hxu hu_not ↦ ?_⟩
          have huX : u ∈ X := fun huObs ↦ hu_not (hsub huObs)
          have hu_mem : u ∈ G.closedNeighborSet x₁ ∩ X :=
            ⟨(G.mem_closedNeighborSet x₁ u).mpr (Or.inr hxu), huX⟩
          rw [hN_x₁] at hu_mem
          rcases hu_mem with rfl | rfl
          · exact absurd hxu (G.loopless.irrefl u)
          · rfl
        have hy_step : y ∈ G.zeroForcingStep Obs' :=
          (G.mem_zeroForcingStep Obs' y).mpr (Or.inr ⟨x₁, hzf⟩)
        rw [G.zeroForcingStep_powerDomClosure] at hy_step
        exact hy_not hy_step
      exact ⟨z, hzS, three_le_ncard_sdiff_insert_triple hsub hx₁X hx₂X hyX
        hx₁Obs' hx₂Obs' hyObs' hx₂ne.symm hyx₁.symm hyx₂.symm⟩
    · have hyObs : y ∈ Obs := Set.notMem_compl_iff.mp hyX
      have hyS : y ∉ S := fun hy ↦
        hx₁X (G.setClosedNeighborSet_subset_powerDomClosure _
          ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨y, hy, hx₁y.symm⟩)))
      obtain ⟨x₃, hx₃X, hx₃ne, hyx₃⟩ := hX.exists_ne_adj hyX hx₁X hx₁y.symm
      have hx₃ne2 : x₃ ≠ x₂ := fun h ↦ hnx₂y (h ▸ hyx₃.symm)
      set S' : Set V := insert y (S : Set V)
      set Obs' := G.powerDomClosure S'
      have hsub : Obs ⊆ Obs' := powerDomClosure_mono (Set.subset_insert _ _)
      have hx₁Obs' : x₁ ∈ Obs' :=
        G.setClosedNeighborSet_subset_powerDomClosure _
          ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨y, Set.mem_insert _ _, hx₁y.symm⟩))
      have hx₃Obs' : x₃ ∈ Obs' :=
        G.setClosedNeighborSet_subset_powerDomClosure _
          ((G.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨y, Set.mem_insert _ _, hyx₃⟩))
      have hzObs' : z ∈ Obs' := hsub hzObs
      have hx₂Obs' : x₂ ∈ Obs' := by
        by_contra hx₂_not
        have hzf : G.ZeroForces Obs' z x₂ := by
          refine (G.zeroForces_iff Obs' z x₂).mpr ⟨hzObs', hx₂_not, hzx₂, fun u hzu hu_not ↦ ?_⟩
          have huX : u ∈ X := fun huObs ↦ hu_not (hsub huObs)
          have hu_mem : u ∈ G.closedNeighborSet z ∩ X :=
            ⟨(G.mem_closedNeighborSet z u).mpr (Or.inr hzu), huX⟩
          rw [hN_z] at hu_mem
          rcases hu_mem with rfl | rfl
          · exact absurd hx₁Obs' hu_not
          · rfl
        have hx₂_step : x₂ ∈ G.zeroForcingStep Obs' :=
          (G.mem_zeroForcingStep Obs' x₂).mpr (Or.inr ⟨z, hzf⟩)
        rw [G.zeroForcingStep_powerDomClosure] at hx₂_step
        exact hx₂_not hx₂_step
      exact ⟨y, hyS, three_le_ncard_sdiff_insert_triple hsub hx₁X hx₂X hx₃X
        hx₁Obs' hx₂Obs' hx₃Obs' hx₂ne.symm hx₃ne.symm hx₃ne2.symm⟩

/-- **Lemma 3.6 (difference form)**: if `3 ≤ G.minFortNumber`, then each marginal observance step
`1 ≤ i ≤ γ_P(G)` adds at least `3` observed vertices. -/
theorem three_le_powerDomMaxObs_sub_pred [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hfort : 3 ≤ G.minFortNumber) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ G.powerDomNumber) :
    3 ≤ G.powerDomMaxObs i - G.powerDomMaxObs (i - 1) := by
  classical
  have hle : i - 1 ≤ Nat.card V :=
    (Nat.sub_le i 1).trans (hi₂.trans G.powerDomNumber_le_natCard)
  obtain ⟨S, hScard, hSobs⟩ := G.exists_finset_card_eq_powerDomMaxObs hle
  have hnot : ¬ G.IsPowerDominatingSet (S : Set V) := fun hpds ↦ by
    have := G.powerDomNumber_le_card_of_isPowerDominatingSet hpds
    omega
  obtain ⟨w, hwS, hinc⟩ := exists_insert_three_le_ncard_observed G hfort hnot
  have hcard1 : (insert w S).card = i := by
    rw [Finset.card_insert_of_notMem hwS, hScard]
    omega
  have hle_max :
      (G.powerDomClosure (insert w (S : Set V))).ncard ≤
        G.powerDomMaxObs i := by
    rw [← Finset.coe_insert, ← hcard1]
    exact G.ncard_powerDomClosure_le_powerDomMaxObs (insert w S)
  omega

end MarginalFort

/-! ### 2. Domination and Power Domination Bounds Without Isolated Vertices -/

section NoIsolatedBound

variable {V : Type*}

/-- Every finite graph without isolated vertices satisfies `2 * γ_P(G) ≤ |V(G)|`. -/
theorem two_mul_powerDomNumber_le_card [Fintype V] (G : SimpleGraph V)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) : 2 * G.powerDomNumber ≤ Fintype.card V := by
  classical
  obtain ⟨I, hImem, hImax⟩ :=
    Finset.exists_max_image G.indepFinsets Finset.card ⟨∅, G.empty_mem_indepFinsets⟩
  have hIindep : G.IsIndepSet (I : Set V) := (G.mem_indepFinsets I).mp hImem
  have hIdom : G.IsDominatingSet (I : Set V) := by
    rw [isDominatingSet_iff]
    intro u hu
    by_contra hnone; push Not at hnone
    have hJ : G.IsIndepSet ((insert u I : Finset V) : Set V) := by
      rw [Finset.coe_insert]
      exact Set.pairwise_insert.mpr ⟨hIindep, fun v hv _ ↦
        ⟨fun huv ↦ hnone v hv huv, fun hvu ↦ hnone v hv hvu.symm⟩⟩
    have hle := hImax (insert u I) ((G.mem_indepFinsets _).mpr hJ)
    rw [Finset.card_insert_of_notMem hu] at hle
    omega
  have hCdom : G.IsDominatingSet ((Finset.univ \ I : Finset V) : Set V) := by
    rw [isDominatingSet_iff]
    intro u hu
    have huI : u ∈ I := by
      by_contra hnot
      exact hu (by simp [hnot])
    have hadj : ∃ v, G.Adj u v := by
      by_contra hnone; push Not at hnone
      exact hiso u hnone
    obtain ⟨v, huv⟩ := hadj
    have hvI : v ∉ I := fun hv ↦ hIindep huI hv (G.ne_of_adj huv) huv
    exact ⟨v, by simp [hvI], huv⟩
  have hγ1 := G.powerDomNumber_le_card_of_isPowerDominatingSet
    (IsDominatingSet.isPowerDominatingSet hIdom)
  have hγ2 := G.powerDomNumber_le_card_of_isPowerDominatingSet
    (IsDominatingSet.isPowerDominatingSet hCdom)
  have hsum : I.card + (Finset.univ \ I).card = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    have := I.card_le_univ
    omega
  omega

end NoIsolatedBound

/-! ### 3. Sharpness Graph Families (`(n/2) K_2`, Case 3, Figure 4) -/

section SharpnessGraphs

/-- Disjoint union of `k` edges (`k K_2`) on `Fin k × Fin 2`. -/
def disjointK2 (k : ℕ) : SimpleGraph (Fin k × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional adjacency characterization for `disjointK2`. -/
@[simp]
theorem disjointK2_adj {k : ℕ} (u v : Fin k × Fin 2) :
    (disjointK2 k).Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := Iff.rfl

/-- Decidability of adjacency in `disjointK2`. -/
instance instDecidableRelDisjointK2Adj (k : ℕ) : DecidableRel (disjointK2 k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

theorem disjointK2_minFortNumber {k : ℕ} (hk : 1 ≤ k) : (disjointK2 k).minFortNumber = 2 := by
  have : Nonempty (Fin k × Fin 2) := ⟨(⟨0, hk⟩, 0)⟩
  refine le_antisymm ?_ ?_
  · let i0 : Fin k := ⟨0, hk⟩
    have hne : (i0, (0 : Fin 2)) ≠ (i0, (1 : Fin 2)) := by simp
    have htw : (disjointK2 k).AreTwinVertices (i0, (0 : Fin 2)) (i0, (1 : Fin 2)) := by
      rw [areTwinVertices_iff]
      refine ⟨hne, Or.inr (Set.ext fun w ↦ ?_)⟩
      simp only [mem_closedNeighborSet, disjointK2_adj]
      rcases w with ⟨j, b⟩
      fin_cases b <;> constructor <;> intro h <;>
        rcases h with h | ⟨hj, hne'⟩ <;> simp_all
    exact ((disjointK2 k).minFortNumber_le_of_isFort
      (((disjointK2 k).isFort_pair_iff_areTwinVertices hne).mpr htw)).trans_eq (Set.ncard_pair hne)
  · rw [two_le_minFortNumber_iff_forall_not_isIsolated]
    rintro ⟨i, a⟩ hiso
    fin_cases a
    · exact hiso (i, 1) (by simp)
    · exact hiso (i, 0) (by simp)

private lemma disjointK2_pair_isFort (k : ℕ) (i : Fin k) :
    (disjointK2 k).IsFort ({(i, (0 : Fin 2)), (i, (1 : Fin 2))} : Set (Fin k × Fin 2)) := by
  have hne : (i, (0 : Fin 2)) ≠ (i, (1 : Fin 2)) := by simp
  rw [(disjointK2 k).isFort_pair_iff_areTwinVertices hne, areTwinVertices_iff]
  refine ⟨hne, Or.inr (Set.ext fun w ↦ ?_)⟩
  rcases w with ⟨j, b⟩
  simp only [mem_closedNeighborSet, disjointK2_adj]
  fin_cases b <;> constructor <;> intro h <;> rcases h with h | ⟨hj, hne'⟩ <;> simp_all

private lemma disjointK2_pair_fortClosure (k : ℕ) (i : Fin k) :
    (disjointK2 k).fortClosure ({(i, (0 : Fin 2)), (i, (1 : Fin 2))} : Set (Fin k × Fin 2)) =
      {(i, (0 : Fin 2)), (i, (1 : Fin 2))} := by
  ext ⟨j, b⟩
  simp only [mem_fortClosure, Set.mem_insert_iff, Set.mem_singleton_iff, disjointK2_adj]
  constructor
  · rintro (h | ⟨y, hy, hxy⟩)
    · exact h
    · rcases hy with rfl | rfl <;> fin_cases b <;> simp_all
  · exact Or.inl

theorem disjointK2_powerDomNumber (k : ℕ) :
    (disjointK2 k).powerDomNumber = k := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin k × Fin 2) := Finset.univ.image fun i : Fin k ↦ (i, (0 : Fin 2))
    have hdom : (disjointK2 k).IsDominatingSet (S : Set (Fin k × Fin 2)) := by
      rintro ⟨i, b⟩ hu
      refine ⟨(i, 0), by simp [S], ?_⟩
      fin_cases b
      · exfalso; exact hu (by simp [S])
      · simp
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective _ fun i j h ↦ by simpa using Prod.ext_iff.mp h |>.1,
        Finset.card_univ, Fintype.card_fin]
    exact ((disjointK2 k).powerDomNumber_le_card_of_isPowerDominatingSet
      (IsDominatingSet.isPowerDominatingSet hdom)).trans_eq hcard
  · rw [le_powerDomNumber_iff]
    intro S hS
    have hfor : ∀ i : Fin k, ∃ x ∈ S, x.1 = i := fun i ↦ by
      obtain ⟨x, hxS, hxc⟩ := hS.inter_fortClosure_nonempty (disjointK2_pair_isFort k i)
      rw [disjointK2_pair_fortClosure] at hxc
      rcases hxc with rfl | rfl <;> exact ⟨_, hxS, rfl⟩
    choose f hfS hf1 using hfor
    have hinj : Function.Injective f := fun i j hij ↦ by rw [← hf1 i, hij, hf1 j]
    have hsub : Set.range f ⊆ S := Set.range_subset_iff.mpr hfS
    calc
      k = (Set.range f).ncard := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
      _ ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)

theorem disjointK2_ncard_observed_le {k : ℕ} (S : Finset (Fin k × Fin 2)) :
    ((disjointK2 k).powerDomClosure (S : Set (Fin k × Fin 2))).ncard ≤ 2 * S.card := by
  classical
  let I : Finset (Fin k) := S.image Prod.fst
  let B : Set (Fin k × Fin 2) := {p | p.1 ∈ I}
  have hSB : (disjointK2 k).setClosedNeighborSet (S : Set (Fin k × Fin 2)) ⊆ B := by
    intro p hp
    rcases ((disjointK2 k).mem_setClosedNeighborSet _ _).mp hp with hpS | ⟨q, hqS, hqp⟩
    · exact Finset.mem_image.mpr ⟨p, hpS, rfl⟩
    · rw [disjointK2_adj] at hqp
      change p.1 ∈ I
      rw [← hqp.1]
      exact Finset.mem_image.mpr ⟨q, hqS, rfl⟩
  have hzf : (disjointK2 k).zeroForcingStep B = B := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) ((disjointK2 k).subset_zeroForcingStep B)
    rcases ((disjointK2 k).mem_zeroForcingStep B v).mp hv with hvB | ⟨u, huB, _, huv, _⟩
    · exact hvB
    · rw [disjointK2_adj] at huv
      change v.1 ∈ I
      rw [← huv.1]
      exact huB
  have hobsSub : (disjointK2 k).powerDomClosure (S : Set (Fin k × Fin 2)) ⊆ B :=
    (disjointK2 k).powerDomClosure_subset_of_zeroForcingStep_eq hSB hzf
  have hB_eq : B = ((I ×ˢ (Finset.univ : Finset (Fin 2)) : Finset (Fin k × Fin 2)) :
      Set (Fin k × Fin 2)) := by
    ext ⟨i, b⟩
    simp [B]
  have hBcard : B.ncard = 2 * I.card := by
    rw [hB_eq, Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      mul_comm]
  have hIcard : I.card ≤ S.card := Finset.card_image_le
  have hle := Set.ncard_le_ncard hobsSub (Set.toFinite B)
  omega

theorem disjointK2_powerDomMaxObs {k j : ℕ} (hj : j ≤ k) :
    (disjointK2 k).powerDomMaxObs j = 2 * j := by
  refine le_antisymm ?_ ?_
  · rw [powerDomMaxObs_def]
    by_cases hemp : {m : ℕ | ∃ S : Finset (Fin k × Fin 2), S.card = j ∧
        ((disjointK2 k).powerDomClosure (S : Set (Fin k × Fin 2))).ncard = m}.Nonempty
    · refine csSup_le hemp ?_
      rintro m ⟨S, hScard, rfl⟩
      exact hScard ▸ disjointK2_ncard_observed_le S
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, csSup_empty]
      exact Nat.zero_le _
  · let J : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.val < j
    let S : Finset (Fin k × Fin 2) := J.image fun i ↦ (i, (0 : Fin 2))
    have hJcard : J.card = j := by
      have himg : J = (Finset.univ : Finset (Fin j)).map
          ⟨fun m : Fin j ↦ ⟨m.1, Nat.lt_of_lt_of_le m.2 hj⟩,
            fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext ⟨i, hi⟩
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hij ↦ ⟨⟨i, hij⟩, rfl⟩,
          fun ⟨m, hm⟩ ↦ (show (m : ℕ) = i from congrArg Fin.val hm) ▸ m.2⟩
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hScard : S.card = j := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.ext_iff.mp h).1, hJcard]
    have hsub : ((J ×ˢ (Finset.univ : Finset (Fin 2)) : Finset (Fin k × Fin 2)) :
        Set (Fin k × Fin 2)) ⊆
        (disjointK2 k).powerDomClosure (S : Set (Fin k × Fin 2)) := by
      rintro ⟨i, b⟩ hmem
      simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Finset.mem_coe,
        Set.mem_univ, and_true] at hmem
      refine (disjointK2 k).setClosedNeighborSet_subset_powerDomClosure _ ?_
      fin_cases b
      · exact ((disjointK2 k).mem_setClosedNeighborSet _ _).mpr (Or.inl (by simp [S, hmem]))
      · exact ((disjointK2 k).mem_setClosedNeighborSet _ _).mpr
          (Or.inr ⟨(i, 0), by simp [S, hmem], by simp⟩)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      hJcard, mul_comm] at hle
    have hobs := (disjointK2 k).ncard_powerDomClosure_le_powerDomMaxObs S
    rw [hScard] at hobs
    exact hle.trans hobs

/-- The Case 3 graph family on `Fin k × Fin 6` (`6k` vertices): `k` disjoint `C_6` cycles
with a clique placed on all even-indexed vertices `K = {(i, 0), (i, 2), (i, 4)}`. -/
def case3Graph (k : ℕ) : SimpleGraph (Fin k × Fin 6) where
  Adj u v := (u.1 = v.1 ∧ (cycleGraph 6).Adj u.2 v.2) ∨
    (u ≠ v ∧ u.2.val % 2 = 0 ∧ v.2.val % 2 = 0)
  symm := ⟨fun _ _ h ↦ h.elim
    (fun h1 ↦ Or.inl ⟨h1.1.symm, ((cycleGraph 6).adj_comm _ _).mp h1.2⟩)
    (fun h2 ↦ Or.inr ⟨h2.1.symm, h2.2.2, h2.2.1⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ (cycleGraph 6).loopless.irrefl _ h1.2)
    fun h2 ↦ h2.1 rfl⟩

/-- Adjacency characterization for `case3Graph`. -/
@[simp]
theorem case3Graph_adj {k : ℕ} (u v : Fin k × Fin 6) :
    (case3Graph k).Adj u v ↔
      (u.1 = v.1 ∧ (cycleGraph 6).Adj u.2 v.2) ∨
        (u ≠ v ∧ u.2.val % 2 = 0 ∧ v.2.val % 2 = 0) :=
  Iff.rfl

/-- Decidability of adjacency in `case3Graph`. -/
instance instDecidableRelCase3GraphAdj (k : ℕ) : DecidableRel (case3Graph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 = v.1 ∧ (cycleGraph 6).Adj u.2 v.2) ∨
      (u ≠ v ∧ u.2.val % 2 = 0 ∧ v.2.val % 2 = 0)))

private lemma c6_01 : (cycleGraph 6).Adj 0 1 := by decide
private lemma c6_21 : (cycleGraph 6).Adj 2 1 := by decide
private lemma c6_23 : (cycleGraph 6).Adj 2 3 := by decide
private lemma c6_43 : (cycleGraph 6).Adj 4 3 := by decide
private lemma c6_05 : (cycleGraph 6).Adj 0 5 := by decide

private lemma cycleGraph6_even_mod :
    ((0 : Fin 6).val % 2 = 0) ∧ ((2 : Fin 6).val % 2 = 0) ∧ ((4 : Fin 6).val % 2 = 0) := by
  decide

private lemma cycleGraph6_odd_mod :
    ((1 : Fin 6).val % 2 ≠ 0) ∧ ((3 : Fin 6).val % 2 ≠ 0) ∧ ((5 : Fin 6).val % 2 ≠ 0) := by
  decide

private lemma cycleGraph6_odd_fort_step_all :
    ∀ b : Fin 6, b ≠ 1 → b ≠ 3 → b ≠ 5 →
      ∀ a : Fin 6, (a = 1 ∨ a = 3 ∨ a = 5) → (cycleGraph 6).Adj b a →
        ∃ c : Fin 6, (c = 1 ∨ c = 3 ∨ c = 5) ∧ c ≠ a ∧ (cycleGraph 6).Adj b c := by
  decide

private lemma cycleGraph6_fiber_non_twin :
    ∀ a b : Fin 6, a ≠ b → ∃ c : Fin 6, c ≠ a ∧ c ≠ b ∧
      (((cycleGraph 6).Adj a c ∨ (a ≠ c ∧ a.val % 2 = 0 ∧ c.val % 2 = 0)) ↔
        ¬ ((cycleGraph 6).Adj b c ∨ (b ≠ c ∧ b.val % 2 = 0 ∧ c.val % 2 = 0))) := by
  decide

private lemma cycleGraph6_adj_two_only :
    ∀ c : Fin 6, (cycleGraph 6).Adj 2 c → c = 1 ∨ c = 3 := by
  decide

private lemma cycleGraph6_even_neighbors :
    ∀ b : Fin 6, b.val % 2 = 0 →
      (cycleGraph 6).Adj b (b + 1) ∧ (cycleGraph 6).Adj b (b + 5) ∧
        (b + 1).val % 2 ≠ 0 ∧ (b + 5).val % 2 ≠ 0 ∧ b + 1 ≠ b + 5 := by
  decide

private lemma cycleGraph6_has_adj : ∀ a : Fin 6, ∃ c : Fin 6, (cycleGraph 6).Adj a c := by
  decide

private lemma case3Graph_odd_set_isFort (k : ℕ) (i : Fin k) :
    (case3Graph k).IsFort ({(i, 1), (i, 3), (i, 5)} : Set (Fin k × Fin 6)) := by
  refine ((case3Graph k).isFort_iff _).mpr ⟨by simp, fun x hx y hy hxy ↦ ?_⟩
  rcases x with ⟨j, b⟩
  rcases y with ⟨i', a⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
  have hi' : i' = i := by rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have ha_odd : a = 1 ∨ a = 3 ∨ a = 5 := by
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have ha_mod : a.val % 2 ≠ 0 := by
    rcases ha_odd with rfl | rfl | rfl
    · exact cycleGraph6_odd_mod.1
    · exact cycleGraph6_odd_mod.2.1
    · exact cycleGraph6_odd_mod.2.2
  rcases (case3Graph_adj (j, b) (i', a)).mp hxy with ⟨hji', hcy⟩ | ⟨_, _, ha0⟩
  · have hji : j = i := hji'.trans hi'
    have hb : b ≠ 1 ∧ b ≠ 3 ∧ b ≠ 5 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact hx (by simp [hji])
    obtain ⟨c, hc_odd, hca, hbc⟩ :=
      cycleGraph6_odd_fort_step_all b hb.1 hb.2.1 hb.2.2 a ha_odd hcy
    have hc_mem : (i, c) ∈ ({(i, (1 : Fin 6)), (i, 3), (i, 5)} : Set (Fin k × Fin 6)) := by
      rcases hc_odd with rfl | rfl | rfl <;> simp
    have hc_ne : (i, c) ≠ (i', a) := fun h ↦ hca (Prod.ext_iff.mp h).2
    exact ⟨(i, c), hc_mem, hc_ne, Or.inl ⟨hji, hbc⟩⟩
  · exact absurd ha0 ha_mod

private lemma case3Graph_odd_set_fortClosure (k : ℕ) (i : Fin k) :
    (case3Graph k).fortClosure ({(i, 1), (i, 3), (i, 5)} : Set (Fin k × Fin 6)) =
      {p : Fin k × Fin 6 | p.1 = i} := by
  ext ⟨j, b⟩
  simp only [mem_fortClosure, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    case3Graph_adj]
  constructor
  · rintro (h | ⟨⟨m, a⟩, hy, hxy⟩)
    · rcases h with h | h | h <;> exact (Prod.ext_iff.mp h).1
    · simp only [Prod.mk.injEq] at hy
      have hm : m = i := by rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      have ha_mod : a.val % 2 ≠ 0 := by
        rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact cycleGraph6_odd_mod.1
        · exact cycleGraph6_odd_mod.2.1
        · exact cycleGraph6_odd_mod.2.2
      rcases hxy with ⟨hjm, _⟩ | ⟨_, _, ha0⟩
      · exact hjm.trans hm
      · exact absurd ha0 ha_mod
  · intro hj
    change j = i at hj
    subst hj
    fin_cases b
    · exact Or.inr ⟨(j, 1), Or.inl rfl, Or.inl ⟨rfl, c6_01⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨(j, 1), Or.inl rfl, Or.inl ⟨rfl, c6_21⟩⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr ⟨(j, 3), Or.inr (Or.inl rfl), Or.inl ⟨rfl, c6_43⟩⟩
    · exact Or.inl (Or.inr (Or.inr rfl))

private lemma cycleGraph6_adj_succ (a : Fin 6) : (cycleGraph 6).Adj a (a + 1) := by
  fin_cases a <;> decide

private lemma mod2_succ_ne_zero (a : Fin 6) (ha : a.val % 2 = 0) :
    (a + 1).val % 2 ≠ 0 := by
  fin_cases a <;> simp at ha ⊢

private lemma case3Graph_not_areTwinVertices {k : ℕ} (u v : Fin k × Fin 6) :
    ¬ (case3Graph k).AreTwinVertices u v := by
  intro htw
  rw [areTwinVertices_iff] at htw
  obtain ⟨hne, htw⟩ := htw
  have hagree : ∀ w : Fin k × Fin 6, w ≠ u → w ≠ v →
      ((case3Graph k).Adj u w ↔ (case3Graph k).Adj v w) := fun w hwu hwv ↦ by
    rcases htw with hopen | hclosed
    · simpa [mem_neighborSet] using Set.ext_iff.mp hopen w
    · have h := Set.ext_iff.mp hclosed w
      simpa [mem_closedNeighborSet, hwu, hwv] using h
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    have hab : a ≠ b := fun h ↦ hne (congrArg (i, ·) h)
    obtain ⟨c, hca, hcb, hdiff⟩ := cycleGraph6_fiber_non_twin a b hab
    have hwc1 : (i, c) ≠ (i, a) := fun h ↦ hca (Prod.ext_iff.mp h).2
    have hwc2 : (i, c) ≠ (i, b) := fun h ↦ hcb (Prod.ext_iff.mp h).2
    have hag := hagree (i, c) hwc1 hwc2
    have hleft : (case3Graph k).Adj (i, a) (i, c) ↔
        ((cycleGraph 6).Adj a c ∨ (a ≠ c ∧ a.val % 2 = 0 ∧ c.val % 2 = 0)) := by
      simp [case3Graph_adj, Prod.ext_iff]
    have hright : (case3Graph k).Adj (i, b) (i, c) ↔
        ((cycleGraph 6).Adj b c ∨ (b ≠ c ∧ b.val % 2 = 0 ∧ c.val % 2 = 0)) := by
      simp [case3Graph_adj, Prod.ext_iff]
    rw [hleft, hright] at hag
    by_cases hA : (cycleGraph 6).Adj a c ∨ (a ≠ c ∧ a.val % 2 = 0 ∧ c.val % 2 = 0)
    · exact hdiff.mp hA (hag.mp hA)
    · exact hA (hdiff.mpr fun hB ↦ hA (hag.mpr hB))
  · have hstep : ∀ {x y : Fin k × Fin 6}, x.1 ≠ y.1 →
        (x.2.val % 2 = 0 ∨ y.2.val % 2 ≠ 0) →
        (∀ w, w ≠ x → w ≠ y → ((case3Graph k).Adj x w ↔ (case3Graph k).Adj y w)) → False := by
      rintro ⟨ix, ax⟩ ⟨iy, ay⟩ hne hpar hag
      have hw1 : (ix, ax + 1) ≠ (ix, ax) := by simp
      have hw2 : (ix, ax + 1) ≠ (iy, ay) := fun h ↦ hne (Prod.ext_iff.mp h).1
      have h1 : (case3Graph k).Adj (ix, ax) (ix, ax + 1) :=
        Or.inl ⟨rfl, cycleGraph6_adj_succ ax⟩
      have h2 : ¬ (case3Graph k).Adj (iy, ay) (ix, ax + 1) := by
        rw [case3Graph_adj]
        rintro (⟨hji, _⟩ | ⟨_, hay, hmod⟩)
        · exact hne hji.symm
        · exact hpar.elim (fun h ↦ mod2_succ_ne_zero ax h hmod) (· hay)
      exact h2 ((hag (ix, ax + 1) hw1 hw2).mp h1)
    by_cases ha : a.val % 2 = 0
    · exact hstep hij (Or.inl ha) hagree
    · by_cases hb : b.val % 2 = 0
      · exact hstep (Ne.symm hij) (Or.inl hb) fun w h1 h2 ↦ (hagree w h2 h1).symm
      · exact hstep hij (Or.inr hb) hagree

theorem case3Graph_minFortNumber {k : ℕ} (hk : 1 ≤ k) : (case3Graph k).minFortNumber = 3 := by
  have : Nonempty (Fin k × Fin 6) := ⟨(⟨0, hk⟩, 0)⟩
  refine le_antisymm ?_ ?_
  · let i0 : Fin k := ⟨0, hk⟩
    have hfort := case3Graph_odd_set_isFort k i0
    have hcard : ({(i0, (1 : Fin 6)), (i0, 3), (i0, 5)} : Set (Fin k × Fin 6)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_pair (by simp)]
    exact hcard ▸ (case3Graph k).minFortNumber_le_of_isFort hfort
  · rw [three_le_minFortNumber_iff]
    refine ⟨fun ⟨i, a⟩ hiso ↦ ?_, case3Graph_not_areTwinVertices⟩
    obtain ⟨c, hac⟩ := cycleGraph6_has_adj a
    exact hiso (i, c) (Or.inl ⟨rfl, hac⟩)

private lemma case3Graph_even_mem_closedNeighborSet_of_zero {k : ℕ} {S : Set (Fin k × Fin 6)}
    {i m : Fin k} (hi : (i, 0) ∈ S) {c : Fin 6} (hc : c.val % 2 = 0) :
    (m, c) ∈ (case3Graph k).setClosedNeighborSet S := by
  by_cases h : (i, (0 : Fin 6)) = (m, c)
  · exact ((case3Graph k).mem_setClosedNeighborSet _ _).mpr (Or.inl (h ▸ hi))
  · exact ((case3Graph k).mem_setClosedNeighborSet _ _).mpr
      (Or.inr ⟨(i, 0), hi, Or.inr ⟨h, cycleGraph6_even_mod.1, hc⟩⟩)

private lemma case3Graph_fiber_subset_observed_of_zero {k : ℕ} {S : Set (Fin k × Fin 6)}
    {i : Fin k} (hi : (i, 0) ∈ S) (b : Fin 6) :
    (i, b) ∈ (case3Graph k).powerDomClosure S := by
  have hdom : ∀ c : Fin 6, c ≠ 3 → (i, c) ∈ (case3Graph k).setClosedNeighborSet S := by
    intro c hc
    fin_cases c
    · exact case3Graph_even_mem_closedNeighborSet_of_zero hi cycleGraph6_even_mod.1
    · exact ((case3Graph k).mem_setClosedNeighborSet _ _).mpr
        (Or.inr ⟨(i, 0), hi, Or.inl ⟨rfl, c6_01⟩⟩)
    · exact case3Graph_even_mem_closedNeighborSet_of_zero hi cycleGraph6_even_mod.2.1
    · exact absurd rfl hc
    · exact case3Graph_even_mem_closedNeighborSet_of_zero hi cycleGraph6_even_mod.2.2
    · exact ((case3Graph k).mem_setClosedNeighborSet _ _).mpr
        (Or.inr ⟨(i, 0), hi, Or.inl ⟨rfl, c6_05⟩⟩)
  by_cases hb3 : b = 3
  · subst hb3
    by_cases h3in : (i, (3 : Fin 6)) ∈ (case3Graph k).setClosedNeighborSet S
    · exact (case3Graph k).setClosedNeighborSet_subset_powerDomClosure _ h3in
    · rw [powerDomClosure_def]
      refine (case3Graph k).zeroForcingStep_subset_zeroForcingClosure _ ?_
      refine ((case3Graph k).mem_zeroForcingStep _ _).mpr (Or.inr ⟨(i, 2), ?_⟩)
      refine ((case3Graph k).zeroForces_iff _ _ _).mpr
        ⟨hdom 2 (by decide), h3in, Or.inl ⟨rfl, c6_23⟩, fun w hw hwB ↦ ?_⟩
      rcases w with ⟨m, c⟩
      rw [case3Graph_adj] at hw
      rcases hw with ⟨hm, hcy⟩ | ⟨_, _, hc0⟩
      · subst hm
        rcases cycleGraph6_adj_two_only c hcy with rfl | rfl
        · exact absurd (hdom 1 (by decide)) hwB
        · rfl
      · exact absurd (case3Graph_even_mem_closedNeighborSet_of_zero hi hc0) hwB
  · exact (case3Graph k).setClosedNeighborSet_subset_powerDomClosure _ (hdom b hb3)

theorem case3Graph_powerDomNumber (k : ℕ) :
    (case3Graph k).powerDomNumber = k := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin k × Fin 6) := Finset.univ.image fun i : Fin k ↦ (i, (0 : Fin 6))
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.ext_iff.mp h).1,
        Finset.card_univ, Fintype.card_fin]
    have hpds : (case3Graph k).IsPowerDominatingSet (S : Set (Fin k × Fin 6)) := by
      rw [isPowerDominatingSet_iff]
      refine Set.eq_univ_of_univ_subset fun ⟨i, a⟩ _ ↦
        case3Graph_fiber_subset_observed_of_zero (by simp [S]) a
    exact ((case3Graph k).powerDomNumber_le_card_of_isPowerDominatingSet hpds).trans_eq
      hScard
  · rw [le_powerDomNumber_iff]
    intro S hS
    have hfor : ∀ i : Fin k, ∃ x ∈ S, x.1 = i := fun i ↦ by
      obtain ⟨x, hxS, hxc⟩ := hS.inter_fortClosure_nonempty (case3Graph_odd_set_isFort k i)
      rw [case3Graph_odd_set_fortClosure] at hxc
      exact ⟨x, hxS, hxc⟩
    choose f hfS hf1 using hfor
    have hinj : Function.Injective f := fun i j hij ↦ by rw [← hf1 i, hij, hf1 j]
    have hsub : Set.range f ⊆ S := Set.range_subset_iff.mpr hfS
    calc
      k = (Set.range f).ncard := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
      _ ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)

theorem case3Graph_ncard_observed_singleton {k : ℕ} (hk : 1 ≤ k) :
    ((case3Graph k).powerDomClosure ({((⟨0, hk⟩ : Fin k), (0 : Fin 6))} :
      Set (Fin k × Fin 6))).ncard = 3 * k + 3 := by
  let i0 : Fin k := ⟨0, hk⟩
  let S : Set (Fin k × Fin 6) := {(i0, 0)}
  let B : Set (Fin k × Fin 6) := {p | p.1 = i0 ∨ p.2.val % 2 = 0}
  have hobs_sub : B ⊆ (case3Graph k).powerDomClosure S := by
    rintro ⟨j, b⟩ (hj | hb0)
    · change j = i0 at hj
      subst hj
      exact case3Graph_fiber_subset_observed_of_zero (Set.mem_singleton (i0, 0)) b
    · exact (case3Graph k).setClosedNeighborSet_subset_powerDomClosure _
        (case3Graph_even_mem_closedNeighborSet_of_zero (Set.mem_singleton (i0, 0)) hb0)
  have hsub_B : (case3Graph k).setClosedNeighborSet S ⊆ B := by
    intro ⟨j, b⟩ hp
    rcases ((case3Graph k).mem_setClosedNeighborSet _ _).mp hp with hpS | ⟨q, hqS, hqp⟩
    · simp only [S, Set.mem_singleton_iff] at hpS
      rw [hpS]; exact Or.inl rfl
    · simp only [S, Set.mem_singleton_iff] at hqS
      rw [hqS, case3Graph_adj] at hqp
      rcases hqp with ⟨hj, _⟩ | ⟨_, _, hb0⟩
      · exact Or.inl hj.symm
      · exact Or.inr hb0
  have hzf : (case3Graph k).zeroForcingStep B = B := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) ((case3Graph k).subset_zeroForcingStep B)
    rcases ((case3Graph k).mem_zeroForcingStep B v).mp hv with
      hvB | ⟨⟨j, b⟩, huB, hvB, huv, huniq⟩
    · exact hvB
    · exfalso
      by_cases hj : j = i0
      · subst hj
        rw [case3Graph_adj] at huv
        rcases huv with ⟨h1, _⟩ | ⟨_, _, hv0⟩
        · exact hvB (Or.inl h1.symm)
        · exact hvB (Or.inr hv0)
      · have hb0 : b.val % 2 = 0 := huB.resolve_left hj
        obtain ⟨hadj1_c, hadj5_c, hmod1, hmod5, hne_b⟩ := cycleGraph6_even_neighbors b hb0
        have h1not : (j, b + 1) ∉ B := by
          simp only [B, Set.mem_ofPred_eq, hj, false_or]
          exact hmod1
        have h5not : (j, b + 5) ∉ B := by
          simp only [B, Set.mem_ofPred_eq, hj, false_or]
          exact hmod5
        have hadj1 : (case3Graph k).Adj (j, b) (j, b + 1) := Or.inl ⟨rfl, hadj1_c⟩
        have hadj5 : (case3Graph k).Adj (j, b) (j, b + 5) := Or.inl ⟨rfl, hadj5_c⟩
        have heq1 := huniq (j, b + 1) hadj1 h1not
        have heq5 := huniq (j, b + 5) hadj5 h5not
        have hne : (j, b + 1) ≠ (j, b + 5) := fun h ↦ hne_b (Prod.ext_iff.mp h).2
        exact hne (heq1.trans heq5.symm)
  have heq : (case3Graph k).powerDomClosure S = B :=
    Set.Subset.antisymm
      ((case3Graph k).powerDomClosure_subset_of_zeroForcingStep_eq hsub_B hzf) hobs_sub
  rw [heq]
  classical
  let Bf : Finset (Fin k × Fin 6) := Finset.univ.filter fun p ↦ p.1 = i0 ∨ p.2.val % 2 = 0
  have hBcoe : B = (Bf : Set (Fin k × Fin 6)) := by ext; simp [B, Bf]
  have hpart : Bf = ({i0} ×ˢ Finset.univ) ∪
      ((Finset.univ \ {i0}) ×ˢ ({0, 2, 4} : Finset (Fin 6))) := by
    ext ⟨j, b⟩
    simp only [Bf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert]
    fin_cases b <;> simp <;> tauto
  have hdisj : Disjoint ({i0} ×ˢ (Finset.univ : Finset (Fin 6)))
      ((Finset.univ \ {i0}) ×ˢ ({0, 2, 4} : Finset (Fin 6))) := by
    rw [Finset.disjoint_left]
    rintro ⟨j, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff] at h1 h2
    exact h2.1.2 h1.1
  rw [hBcoe, Set.ncard_coe_finset, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_univ,
    Fintype.card_fin, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_singleton, Fintype.card_fin]
  have hcard3 : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by decide
  rw [hcard3]
  omega

end SharpnessGraphs

/-! ### 4. Minimal Fort Entrance Cover (Theorem 3.11) -/

section EntranceCover

variable {V : Type*}

private lemma exists_two_le_degree_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ v : V, ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  classical
  let _ : Nonempty V := hconn.nonempty
  obtain ⟨v0⟩ := hconn.nonempty
  let C : G.ConnectedComponent := G.connectedComponentMk v0
  have hC : C.supp = Set.univ := by
    ext w
    simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_univ, iff_true]
    exact hconn w v0
  have hnc : 3 ≤ C.supp.ncard := by
    rw [hC, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨v, _, a, b, hab, hva, hvb⟩ :=
    exists_two_neighbors_of_three_le_connectedComponent C hnc
  exact ⟨v, a, b, hab, hva, hvb⟩

private lemma ne_univ_of_isMinimalFort [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {F : Set V} (hF : G.IsMinimalFort F) :
    F ≠ Set.univ := by
  intro heq
  subst heq
  obtain ⟨v, a, b, hab, hva, hvb⟩ := exists_two_le_degree_of_connected hconn hcard
  let F' : Set V := {v}ᶜ
  have hF'ne : F' ≠ Set.univ := fun h ↦ by
    have : v ∈ ({v}ᶜ : Set V) := Set.eq_univ_iff_forall.mp h v
    exact this rfl
  have hF'nonempty : F'.Nonempty := ⟨a, fun h ↦ (G.ne_of_adj hva).symm h⟩
  have hF'fort : G.IsFort F' := by
    refine (G.isFort_iff F').mpr ⟨hF'nonempty, fun x hx y hy hxy ↦ ?_⟩
    have hxv : x = v := by simpa [F'] using hx
    subst hxv
    by_cases hya : y = a
    · exact ⟨b, fun h ↦ (G.ne_of_adj hvb).symm h, hya ▸ hab.symm, hvb⟩
    · exact ⟨a, fun h ↦ (G.ne_of_adj hva).symm h, fun h ↦ hya h.symm, hva⟩
  exact hF'ne (((G.isMinimalFort_iff Set.univ).mp hF).2 F' hF'fort (Set.subset_univ _))

private lemma fortEntrance_nonempty_of_isMinimalFort [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {F : Set V} (hF : G.IsMinimalFort F) :
    (G.fortEntrance F).Nonempty := by
  have hne : F ≠ Set.univ := ne_univ_of_isMinimalFort hconn hcard hF
  obtain ⟨u, hu⟩ := hF.isFort.nonempty
  have hnot_sub : ¬ Set.univ ⊆ F := fun h ↦ hne (Set.Subset.antisymm (Set.subset_univ _) h)
  obtain ⟨v, _, hvF⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨p⟩ := hconn u v
  obtain ⟨y, hyF, x, hxF, hyx⟩ := walk_crosses_boundary p hu hvF
  exact ⟨x, (G.mem_fortEntrance F x).mpr ⟨hxF, y, hyF, hyx.symm⟩⟩

private noncomputable def badSet [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact S.filter fun x ↦ ¬ ∃ F : Set V, G.IsMinimalFort F ∧ x ∈ G.fortEntrance F

private def rSet (G : SimpleGraph V) (w : V) (T : Finset V) : Set (Set V) :=
  {F | G.IsMinimalFort F ∧ w ∈ G.fortClosure F ∧ Disjoint (T : Set V) (G.fortClosure F)}

private def aSet (G : SimpleGraph V) (w : V) (T : Finset V) : Set V :=
  ⋃ F ∈ rSet G w T, G.fortEntrance F

private noncomputable def distToSet (G : SimpleGraph V) (x : V) (A : Set V) : ℕ :=
  sInf ((G.dist x) '' A)

private lemma distToSet_le {G : SimpleGraph V} {x a : V} {A : Set V} (ha : a ∈ A) :
    distToSet G x A ≤ G.dist x a :=
  Nat.sInf_le ⟨a, ha, rfl⟩

private lemma exists_dist_eq_distToSet {G : SimpleGraph V} {x : V} {A : Set V}
    (hA : A.Nonempty) : ∃ a ∈ A, G.dist x a = distToSet G x A := by
  obtain ⟨a, ha⟩ := hA
  have hm := Nat.sInf_mem (s := (G.dist x) '' A) ⟨G.dist x a, a, ha, rfl⟩
  obtain ⟨a', ha', heq⟩ := hm
  exact ⟨a', ha', heq⟩

private lemma exists_adj_distToSet_lt {G : SimpleGraph V} (hconn : G.Connected) {w : V}
    {A : Set V} (hA : A.Nonempty) (hwA : w ∉ A) :
    ∃ y : V, G.Adj w y ∧ distToSet G y A < distToSet G w A := by
  obtain ⟨a, haA, hdist⟩ := exists_dist_eq_distToSet (G := G) (x := w) hA
  have hwa : w ≠ a := fun h ↦ hwA (h ▸ haA)
  obtain ⟨p, hlen⟩ := hconn.exists_walk_length_eq_dist w a
  cases p with
  | nil => exact absurd rfl hwa
  | @cons _ y _ hwy q =>
    have hpos : 0 < G.dist w a := hconn.pos_dist_of_ne hwa
    have hq : q.length + 1 = G.dist w a := by simpa [Walk.length_cons] using hlen
    have hle : distToSet G y A ≤ G.dist y a := distToSet_le haA
    have hqle : G.dist y a ≤ q.length := G.dist_le q
    refine ⟨y, hwy, by omega⟩

private lemma mem_badSet_iff [Fintype V] {G : SimpleGraph V} {S : Finset V} {x : V} :
    x ∈ badSet G S ↔ x ∈ S ∧ ¬ ∃ F : Set V, G.IsMinimalFort F ∧ x ∈ G.fortEntrance F := by
  classical
  simp [badSet]

/-- **Theorem 3.11 (unnumbered, Section 3.3)**: Every connected finite graph on at least three
vertices admits a minimum power dominating set `S` whose every element belongs to the entrance
`G.fortEntrance F` of some minimal fort `F`. -/
theorem theorem_3_11_pds_in_minimal_fort_entrances [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ S : Finset V, G.IsPowerDominatingSet (S : Set V) ∧ S.card = G.powerDomNumber ∧
      ∀ x ∈ S, ∃ F : Set V, G.IsMinimalFort F ∧ x ∈ G.fortEntrance F := by
  classical
  let kset : Set ℕ :=
    {k | ∃ S : Finset V, G.IsPowerDominatingSet (S : Set V) ∧
      S.card = G.powerDomNumber ∧ (badSet G S).card = k}
  have hk_nonempty : kset.Nonempty := by
    obtain ⟨S₀, hS₀, hS₀c⟩ := G.exists_isPowerDominatingSet_finset_card_eq
    exact ⟨(badSet G S₀).card, S₀, hS₀, hS₀c, rfl⟩
  let n : ℕ := sInf kset
  have hn_mem : n ∈ kset := Nat.sInf_mem hk_nonempty
  by_cases hn0 : n = 0
  · obtain ⟨S, hS, hSc, hbad⟩ := hn_mem
    rw [hn0, Finset.card_eq_zero] at hbad
    refine ⟨S, hS, hSc, fun x hx ↦ ?_⟩
    by_contra hnone
    have hmem : x ∈ badSet G S := mem_badSet_iff.mpr ⟨hx, hnone⟩
    rw [hbad] at hmem
    exact Finset.notMem_empty x hmem
  · exfalso
    let dset : Set ℕ :=
      {m | ∃ S : Finset V, G.IsPowerDominatingSet (S : Set V) ∧
        S.card = G.powerDomNumber ∧ (badSet G S).card = n ∧
        ∃ w ∈ badSet G S, distToSet G w (aSet G w (S.erase w)) = m}
    have hd_nonempty : dset.Nonempty := by
      obtain ⟨S, hS, hSc, hbad⟩ := hn_mem
      have hpos : 0 < (badSet G S).card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨_, S, hS, hSc, hbad, w, hw, rfl⟩
    let d : ℕ := sInf dset
    obtain ⟨S, hS, hSc, hbad, w, hw, hdw⟩ := Nat.sInf_mem hd_nonempty
    obtain ⟨hwS, hw_not_ent⟩ := mem_badSet_iff.mp hw
    have hR_nonempty : (rSet G w (S.erase w)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hpds_erase : G.IsPowerDominatingSet ((S.erase w : Finset V) : Set V) := by
        rw [G.isPowerDominatingSet_iff_forall_isMinimalFort_inter_fortClosure]
        intro F hF
        by_contra hdisj
        rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hdisj
        have hF_S : ((S : Set V) ∩ G.fortClosure F).Nonempty :=
          hS.inter_fortClosure_nonempty hF.isFort
        have hw_fc : w ∈ G.fortClosure F := by
          obtain ⟨u, huS, huF⟩ := hF_S
          by_cases huw : u = w
          · exact huw ▸ huF
          · exfalso
            exact Set.disjoint_left.mp hdisj
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huw, huS⟩)) huF
        have hmemR : F ∈ rSet G w (S.erase w) := ⟨hF, hw_fc, hdisj⟩
        rw [hemp] at hmemR
        exact hmemR
      have hle := G.powerDomNumber_le_card_of_isPowerDominatingSet hpds_erase
      have hcard_erase : (S.erase w).card = S.card - 1 := Finset.card_erase_of_mem hwS
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨w, hwS⟩
      omega
    have hA_nonempty : (aSet G w (S.erase w)).Nonempty := by
      obtain ⟨F, hFR⟩ := hR_nonempty
      obtain ⟨a, ha⟩ := fortEntrance_nonempty_of_isMinimalFort hconn hcard hFR.1
      exact ⟨a, Set.mem_biUnion hFR ha⟩
    have hwA : w ∉ aSet G w (S.erase w) := by
      intro hmem
      obtain ⟨F, hFR, hwe⟩ := Set.mem_iUnion₂.mp hmem
      exact hw_not_ent ⟨F, hFR.1, hwe⟩
    obtain ⟨y, hwy, hy_dist⟩ := exists_adj_distToSet_lt hconn hA_nonempty hwA
    let S' : Finset V := insert y (S.erase w)
    have hS'pds : G.IsPowerDominatingSet (S' : Set V) := by
      rw [G.isPowerDominatingSet_iff_forall_isMinimalFort_inter_fortClosure]
      intro F hF
      by_cases hdisj : Disjoint ((S.erase w : Finset V) : Set V) (G.fortClosure F)
      · have hw_fc : w ∈ G.fortClosure F := by
          obtain ⟨u, huS, huF⟩ := hS.inter_fortClosure_nonempty hF.isFort
          by_cases huw : u = w
          · exact huw ▸ huF
          · exfalso
            exact Set.disjoint_left.mp hdisj
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huw, huS⟩)) huF
        have hwF : w ∈ F := by
          by_contra hw_not_F
          rcases (G.mem_fortClosure F w).mp hw_fc with hwF' | ⟨z, hzF, hwz⟩
          · exact hw_not_F hwF'
          · exact hw_not_ent ⟨F, hF, (G.mem_fortEntrance F w).mpr ⟨hw_not_F, z, hzF, hwz⟩⟩
        have hy_fc : y ∈ G.fortClosure F :=
          (G.mem_fortClosure F y).mpr (Or.inr ⟨w, hwF, hwy.symm⟩)
        exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self y _), hy_fc⟩
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨u, hu, huF⟩ := hdisj
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu), huF⟩
    have hy_not_erase : y ∉ S.erase w := by
      intro hy_mem
      have hcard_le : S'.card ≤ (S.erase w).card := by
        dsimp only [S']
        rw [Finset.insert_eq_of_mem hy_mem]
      have hle := G.powerDomNumber_le_card_of_isPowerDominatingSet hS'pds
      have hcard_erase : (S.erase w).card = S.card - 1 := Finset.card_erase_of_mem hwS
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨w, hwS⟩
      omega
    have hS'card : S'.card = G.powerDomNumber := by
      rw [Finset.card_insert_of_notMem hy_not_erase, Finset.card_erase_of_mem hwS, hSc]
      have hpos : 1 ≤ G.powerDomNumber := by
        rw [← hSc]
        exact Finset.card_pos.mpr ⟨w, hwS⟩
      omega
    have hS'_erase : S'.erase y = S.erase w := by
      ext u
      simp only [S', Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨huy, rfl | ⟨huw, huS⟩⟩
        · exact absurd rfl huy
        · exact ⟨huw, huS⟩
      · rintro ⟨huw, huS⟩
        exact ⟨fun h ↦ hy_not_erase (h ▸ Finset.mem_erase.mpr ⟨huw, huS⟩), Or.inr ⟨huw, huS⟩⟩
    have hR_eq : rSet G y (S'.erase y) = rSet G w (S.erase w) := by
      rw [hS'_erase]
      ext F
      simp only [rSet, Set.mem_ofPred_eq]
      refine and_congr_right fun hF ↦ and_congr_left fun hdisj ↦ ?_
      constructor
      · intro _
        obtain ⟨u, huS, huF⟩ := hS.inter_fortClosure_nonempty hF.isFort
        by_cases huw : u = w
        · exact huw ▸ huF
        · exfalso
          exact Set.disjoint_left.mp hdisj
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huw, huS⟩)) huF
      · intro hw_fc
        have hwF : w ∈ F := by
          by_contra hw_not_F
          rcases (G.mem_fortClosure F w).mp hw_fc with hwF' | ⟨z, hzF, hwz⟩
          · exact hw_not_F hwF'
          · exact hw_not_ent ⟨F, hF, (G.mem_fortEntrance F w).mpr ⟨hw_not_F, z, hzF, hwz⟩⟩
        exact (G.mem_fortClosure F y).mpr (Or.inr ⟨w, hwF, hwy.symm⟩)
    have hA_eq : aSet G y (S'.erase y) = aSet G w (S.erase w) := by
      simp [aSet, hR_eq]
    by_cases hy_ent : ∃ F : Set V, G.IsMinimalFort F ∧ y ∈ G.fortEntrance F
    · have hbad_sub : badSet G S' ⊆ (badSet G S).erase w := by
        intro u hu
        obtain ⟨huS', hu_not⟩ := mem_badSet_iff.mp hu
        have huw : u ≠ w := by
          intro h_eq
          rw [h_eq] at huS'
          rcases Finset.mem_insert.mp huS' with hwy_eq | hu_erase
          · exact hy_not_erase (Finset.mem_erase.mpr ⟨G.ne_of_adj hwy.symm, hwy_eq ▸ hwS⟩)
          · exact (Finset.mem_erase.mp hu_erase).1 rfl
        have huS : u ∈ S := by
          rcases Finset.mem_insert.mp huS' with rfl | hu_erase
          · exact absurd hy_ent hu_not
          · exact (Finset.mem_erase.mp hu_erase).2
        exact Finset.mem_erase.mpr ⟨huw, mem_badSet_iff.mpr ⟨huS, hu_not⟩⟩
      have hbad_lt : (badSet G S').card < n := by
        calc
          (badSet G S').card ≤ ((badSet G S).erase w).card := Finset.card_le_card hbad_sub
          _ = (badSet G S).card - 1 := Finset.card_erase_of_mem hw
          _ < n := by
            rw [hbad]
            exact Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one
      have hk_le : n ≤ (badSet G S').card :=
        Nat.sInf_le ⟨S', hS'pds, hS'card, rfl⟩
      omega
    · have hbad_eq : badSet G S' = insert y ((badSet G S).erase w) := by
        ext u
        simp only [mem_badSet_iff, Finset.mem_insert, Finset.mem_erase, S']
        constructor
        · rintro ⟨rfl | ⟨huw, huS⟩, hu_not⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huw, huS, hu_not⟩
        · rintro (rfl | ⟨huw, huS, hu_not⟩)
          · exact ⟨Or.inl rfl, hy_ent⟩
          · exact ⟨Or.inr ⟨huw, huS⟩, hu_not⟩
      have hy_not_bad : y ∉ (badSet G S).erase w := fun hy_mem ↦
        hy_not_erase (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hy_mem).1, (mem_badSet_iff.mp (Finset.mem_erase.mp hy_mem).2).1⟩)
      have hbad_card : (badSet G S').card = n := by
        rw [hbad_eq, Finset.card_insert_of_notMem hy_not_bad, Finset.card_erase_of_mem hw, hbad]
        have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        omega
      have hy_bad : y ∈ badSet G S' :=
        mem_badSet_iff.mpr ⟨Finset.mem_insert_self y _, hy_ent⟩
      have hd_mem : distToSet G y (aSet G y (S'.erase y)) ∈ dset :=
        ⟨S', hS'pds, hS'card, hbad_card, y, hy_bad, rfl⟩
      have hd_le : d ≤ distToSet G y (aSet G y (S'.erase y)) := Nat.sInf_le hd_mem
      have hdw' : distToSet G w (aSet G w (S.erase w)) = d := hdw
      rw [hA_eq, ← hdw'] at hd_le
      omega

/-- List formulation of Theorem 3.11: for any connected finite graph on at least three vertices,
there exist a minimum power dominating set `S` and a finite list `ℱ` of minimal forts whose
entrances cover `S`. -/
theorem theorem_3_11_pds_in_minimal_fort_entrances_list [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ (S : Finset V) (ℱ : List (Set V)),
      G.IsPowerDominatingSet (S : Set V) ∧ S.card = G.powerDomNumber ∧
      (∀ F ∈ ℱ, G.IsMinimalFort F) ∧
      (S : Set V) ⊆ ⋃ F ∈ ℱ, G.fortEntrance F := by
  classical
  obtain ⟨S, hS, hScard, hcov⟩ := theorem_3_11_pds_in_minimal_fort_entrances G hconn hcard
  let ℱ : List (Set V) := S.attach.toList.map fun ⟨x, hx⟩ ↦ Classical.choose (hcov x hx)
  refine ⟨S, ℱ, hS, hScard, fun F hF ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hF
    exact (Classical.choose_spec (hcov y hy)).1
  · have hx' : x ∈ S := hx
    let F := Classical.choose (hcov x hx')
    have hFmem : F ∈ ℱ :=
      List.mem_map.mpr ⟨⟨x, hx'⟩, Finset.mem_toList.mpr (Finset.mem_attach S _), rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨F, hFmem, (Classical.choose_spec (hcov x hx')).2⟩

end EntranceCover

end Papers.arxiv_2601_19775

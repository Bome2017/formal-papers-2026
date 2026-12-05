module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26599.MetropolisChain
public import Papers.arxiv_2608_26599.CoupledFlows

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Papers.arxiv_2608_26599.SwitchingInequality

/-!
# Canonical-Route Congestion Analysis and Hole-Restricted Poincaré Bounds

This module formalizes the congestion analysis of the augmenting-path canonical routes
$\gamma_{I, F}$ for the Jerrum–Sinclair–Vigoda (JSV) Metropolis chain $\mathrm{MC}(\lambda, w)$
and deduces the $O(n^3)$ hole-restricted relaxation-time bounds for ideal and rough hole weights,
following Sections 4.2 and 5 of Xiaoyu Chen, Eric Vigoda, and Xiongxin Yang (`arXiv:2608.26599v1`)
under standard Lean axioms.

## Main declarations

* `slideEncode`, `slideEncode_val_add`, `slideEncode_val_eq_sub`, `matchingWeight_slideEncode`,
  `slideEncode_injective`: multiset-complement slide encoding $\Psi_u^{\mathrm{sl}}$, multiset and
  activity conservation, and unique reconstruction of $(I, F)$.
* `sum_slide_step_le_unnorm`, `sum_addition_step_le_unnorm`,
  `sum_canonicalRoute_step_eq_zero_of_forall_ne`, `sum_canonicalRoute_step_le_min_unnorm`,
  `sum_fixed_source_canonicalRoute_step_le`, `sum_all_sources_canonicalRoute_step_le`:
  fixed-source and all-sources transition load bounds along canonical routes (linking the addition
  encoding directly to `coupleNearPerfect` and `sum_couplePerfect_fiber`).
* `holeTargetRouting`, `holeCoupledFlow`, `targetCoupledCongestion_holeCoupledFlow_le`:
  target-block coupled flow from near-perfect blocks $\mathcal{N}(u, z)$ to $\mathcal{P}$ and the
  congestion bound $\rho_{\mathcal{S}_{\mathrm{holes}}, r}(\Psi) \le 16 n^3$.
* `holeRelaxationTime_ideal_le`, `holeRelaxationTime_rough_le`,
  `sum_sq_sub_couplePerfect_le_dirichletForm`: hole-restricted relaxation time bounds
  $\tau_{\mathrm{holes}}(\lambda, w^*) \le 16 n^3$ and
  $\tau_{\mathrm{holes}}(\lambda, w) \le 256 n^3$, plus the coupled-route Dirichlet comparison.

## Source correspondence

* `arXiv:2608.26599v1` (`main.tex`):
  * Section 4.2 (, ,
    , ,
    , lines 989–1118)
  * Section 5 (, ,
    , , ,
    , ,
    , ,
    , lines 1274–1484)

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators symmDiff

namespace Papers.arxiv_2608_26599

/-! ### 1. Slide Encoding, Activity Conservation, and Multiset Reconstruction -/

private theorem finset_count_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    Multiset.count x s.val = if x ∈ s then 1 else 0 := by
  by_cases hx : x ∈ s
  · simp [hx, Multiset.count_eq_one_of_mem s.nodup hx]
  · simp [hx]

private theorem mem_routeRemovedIEdges_iff {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) (e : Fin n × Fin n) :
    e ∈ routeRemovedIEdges I F m ↔
      ∃ j < m, (altWalkLeft I F (j + 1), altWalkRight I F j) = e := by
  rw [routeRemovedIEdges_def, mem_image]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, mem_range.mp hj, h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, mem_range.mpr hj, h⟩⟩

private theorem mem_routeAddedFEdges_iff {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) (e : Fin n × Fin n) :
    e ∈ routeAddedFEdges I F m ↔
      ∃ j < m, (altWalkLeft I F j, altWalkRight I F j) = e := by
  rw [routeAddedFEdges_def, mem_image]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, mem_range.mp hj, h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, mem_range.mpr hj, h⟩⟩

private theorem mem_altPathFEdges_of_le {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {j : ℕ} (hj : j ≤ altPathLen I F) :
    (altWalkLeft I F j, altWalkRight I F j) ∈ altPathFEdges I F := by
  rw [altPathFEdges_def]; exact mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩

private theorem mem_altPathIEdges_of_lt {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {j : ℕ} (hj : j < altPathLen I F) :
    (altWalkLeft I F (j + 1), altWalkRight I F j) ∈ altPathIEdges I F := by
  rw [altPathIEdges_def]; exact mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩

private theorem edges_eq_of_nearPerfect_eq {n : ℕ} {u₁ z₁ u₂ z₂ : Fin n}
    {M₁ : NearPerfectMatching n u₁ z₁} {M₂ : NearPerfectMatching n u₂ z₂}
    (h : MatchingSpace.nearPerfect M₁ = MatchingSpace.nearPerfect M₂) : M₁.1 = M₂.1 := by
  simpa only [MatchingSpace.edges_nearPerfect] using congrArg MatchingSpace.edges h

/-- Multiset-complement slide encoding $\Psi_u^{\mathrm{sl}}(I, F) \in \mathcal{N}(u, b_{m+1})$ at
slide step `m < altPathLen I F`, retaining all `F`-edges outside the first `m + 1` path `F`-edges
together with the first `m` removed path `I`-edges. -/
noncomputable def slideEncode {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m < altPathLen I F) :
    NearPerfectMatching n u (altWalkRight I F m) :=
  have hm1 : m + 1 ≤ altPathLen I F := Nat.succ_le_of_lt hm
  have hFsub : routeAddedFEdges I F (m + 1) ⊆ F.1 :=
    (routeAddedFEdges_subset I F hm1).trans (altPathFEdges_subset_F I F)
  have hIsub : routeRemovedIEdges I F m ⊆ I.1 :=
    (routeRemovedIEdges_subset I F hm.le).trans (altPathIEdges_subset_I I F)
  have hdisj : Disjoint (F.1 \ routeAddedFEdges I F (m + 1)) (routeRemovedIEdges I F m) :=
    ((disjoint_altPathIEdges_F I F).symm.mono_left sdiff_subset).mono_right
      (routeRemovedIEdges_subset I F hm.le)
  ⟨(F.1 \ routeAddedFEdges I F (m + 1)) ∪ routeRemovedIEdges I F m,
    by
      refine (F.isMatching.mono sdiff_subset).union_of_disjoint (I.isMatching.mono hIsub) ?_ ?_
      · intro a ha b hb hfst
        rcases (mem_routeRemovedIEdges_iff I F m b).mp hb with ⟨j, hj', rfl⟩
        have hcF := (mem_routeAddedFEdges_iff I F (m + 1) _).mpr ⟨j + 1, Nat.succ_lt_succ hj', rfl⟩
        exact (mem_sdiff.mp ha).2 ((F.isMatching.eq_of_fst_eq (mem_sdiff.mp ha).1
          (hFsub hcF) hfst) ▸ hcF)
      · intro a ha b hb hsnd
        rcases (mem_routeRemovedIEdges_iff I F m b).mp hb with ⟨j, hj', rfl⟩
        have hcF := (mem_routeAddedFEdges_iff I F (m + 1) _).mpr ⟨j, Nat.lt_succ_of_lt hj', rfl⟩
        exact (mem_sdiff.mp ha).2 ((F.isMatching.eq_of_snd_eq (mem_sdiff.mp ha).1
          (hFsub hcF) hsnd) ▸ hcF),
    by
      rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hFsub, F.card_eq,
        routeAddedFEdges_card I F hm1, routeRemovedIEdges_card I F hm.le]
      have hk := altPathLen_lt I F; omega,
    by
      intro e he; rcases mem_union.mp he with heF | heI
      · refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hc0 : (u, altWalkRight I F 0) ∈ routeAddedFEdges I F (m + 1) :=
            (mem_routeAddedFEdges_iff I F (m + 1) _).mpr ⟨0, Nat.succ_pos m, by simp⟩
          exact (mem_sdiff.mp heF).2 ((F.isMatching.eq_of_fst_eq (mem_sdiff.mp heF).1
            (hFsub hc0) h1) ▸ hc0)
        · have hcm := (mem_routeAddedFEdges_iff I F (m + 1) _).mpr ⟨m, Nat.lt_succ_self m, rfl⟩
          exact (mem_sdiff.mp heF).2 ((F.isMatching.eq_of_snd_eq (mem_sdiff.mp heF).1
            (hFsub hcm) h2) ▸ hcm)
      · rcases (mem_routeRemovedIEdges_iff I F m e).mp heI with ⟨j, hjlt, rfl⟩
        refine ⟨(I.avoids_holes (hIsub heI)).1, fun h2 ↦ ?_⟩
        have := altWalkRight_injOn I F (hjlt.le.trans hm.le) hm.le h2; omega⟩

theorem slideEncode_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m < altPathLen I F) :
    (slideEncode I F hm).1 =
      (F.1 \ routeAddedFEdges I F (m + 1)) ∪ routeRemovedIEdges I F m := by rfl

@[simp] theorem slideEncode_edges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m < altPathLen I F) :
    (slideEncode I F hm).1 =
      (F.1 \ routeAddedFEdges I F (m + 1)) ∪ routeRemovedIEdges I F m := by rfl

/-- Multiset conservation at slide step `m`: the edge multisets of the current route state
$\alpha$, the slide encoding $K = \Psi_u^{\mathrm{sl}}(I, F)$, and the inserted slide edge
$(a_m, b_{m+1})$ partition $I \uplus F$. -/
theorem slideEncode_val_add {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m < altPathLen I F) :
    (routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩).1.val + (slideEncode I F hm).1.val +
      ({(altWalkLeft I F m, altWalkRight I F m)} : Finset (Fin n × Fin n)).val =
      I.1.val + F.1.val := by
  have hmF := mem_altPathFEdges_of_le I F hm.le
  have hFsub := (routeAddedFEdges_subset I F hm.le).trans (altPathFEdges_subset_F I F)
  have hIsub := (routeRemovedIEdges_subset I F hm.le).trans (altPathIEdges_subset_I I F)
  have hm_notAF : (altWalkLeft I F m, altWalkRight I F m) ∉ routeAddedFEdges I F m := by
    intro hmem; rcases (mem_routeAddedFEdges_iff I F m _).mp hmem with ⟨j, hjm, heq⟩
    have := altWalkLeft_injOn I F (hjm.le.trans hm.le) hm.le (Prod.mk.inj heq).1; omega
  ext e
  simp only [Multiset.count_add, finset_count_val, routeStep_edges, slideEncode_edges,
    routeAddedFEdges_succ, mem_union, mem_sdiff, mem_insert, mem_singleton]
  by_cases hem : e = (altWalkLeft I F m, altWalkRight I F m)
  · subst hem; have hnotI := Finset.disjoint_left.mp (disjoint_altPathFEdges_I I F) hmF
    have hnotRI : (altWalkLeft I F m, altWalkRight I F m) ∉ routeRemovedIEdges I F m :=
      fun h ↦ hnotI (hIsub h)
    simp [altPathFEdges_subset_F I F hmF, hnotI, hm_notAF, hnotRI]
  · by_cases hAF : e ∈ routeAddedFEdges I F m
    · have hnotI := Finset.disjoint_left.mp (disjoint_altPathFEdges_I I F)
        (routeAddedFEdges_subset I F hm.le hAF)
      have hnotRI : e ∉ routeRemovedIEdges I F m := fun h ↦ hnotI (hIsub h)
      simp [hem, hAF, hFsub hAF, hnotI, hnotRI]
    · by_cases hRI : e ∈ routeRemovedIEdges I F m
      · have hnotF := Finset.disjoint_left.mp (disjoint_altPathIEdges_F I F)
          (routeRemovedIEdges_subset I F hm.le hRI)
        simp [hem, hAF, hRI, hIsub hRI, hnotF]
      · by_cases hI : e ∈ I.1 <;> by_cases hF : e ∈ F.1 <;> simp [hem, hAF, hRI, hI, hF]

/-- Multiset-subtraction representation $K = (I \uplus F) \setminus (\alpha \uplus \{(v, a)\})$
of `slideEncode`. -/
theorem slideEncode_val_eq_sub {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m < altPathLen I F) :
    (slideEncode I F hm).1.val = (I.1.val + F.1.val) -
      ((routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩).1.val +
        ({(altWalkLeft I F m, altWalkRight I F m)} : Finset (Fin n × Fin n)).val) := by
  rw [← slideEncode_val_add I F hm,
    add_right_comm (routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩).1.val, add_tsub_cancel_left]

/-- Multiplicative activity identity $\lambda(I)\lambda(F) = \lambda(\alpha)\lambda(K)\lambda_{va}$
for the slide encoding at step `m`. -/
theorem matchingWeight_slideEncode {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m < altPathLen I F) :
    matchingWeight lam I.1 * matchingWeight lam F.1 =
      matchingWeight lam (routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩).1 *
        matchingWeight lam (slideEncode I F hm).1 *
        lam (altWalkLeft I F m) (altWalkRight I F m) := by
  have hp := congrArg (fun s : Multiset (Fin n × Fin n) ↦ (s.map fun e ↦ lam e.1 e.2).prod)
    (slideEncode_val_add I F hm).symm
  simp only [Multiset.map_add, Multiset.prod_add, Finset.singleton_val, Multiset.map_singleton,
    Multiset.prod_singleton] at hp
  simpa only [matchingWeight_def, Finset.prod_eq_multiset_prod, mul_assoc] using hp

private theorem symmDiff_eq_of_val_add {α : Type*} [DecidableEq α] {A B A' B' : Finset α}
    (h : A.val + B.val = A'.val + B'.val) : A ∆ B = A' ∆ B' := by
  ext e; have hc := congrArg (Multiset.count e) h
  simp only [Multiset.count_add, finset_count_val] at hc; simp only [mem_symmDiff]
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;>
    by_cases hA' : e ∈ A' <;> by_cases hB' : e ∈ B' <;> simp_all

private theorem altWalk_eq_of_symmDiff_eq {n : ℕ} {u z : Fin n}
    {I I' : NearPerfectMatching n u z} {F F' : PerfectMatching n}
    (hsd : I.1 ∆ F.1 = I'.1 ∆ F'.1) :
    ∀ r ≤ altPathLen I F,
      altWalkLeft I F r = altWalkLeft I' F' r ∧ altWalkRight I F r = altWalkRight I' F' r
  | 0, _ => by
    refine ⟨by simp only [altWalkLeft_zero], ?_⟩
    have heF : (u, altWalkRight I F 0) ∈ F.1 := by
      simpa only [altWalkRight_def, altWalkLeft_zero] using perfectMatchingEquivPerm_apply_mem F u
    have hmem' : (u, altWalkRight I F 0) ∈ I'.1 ∆ F'.1 :=
      hsd ▸ mem_symmDiff.mpr (Or.inr ⟨heF, fun h ↦ (I.avoids_holes h).1 rfl⟩)
    have heF' : (u, altWalkRight I F 0) ∈ F'.1 :=
      (mem_symmDiff.mp hmem').elim
        (fun h ↦ absurd h.1 (fun h' ↦ (I'.avoids_holes h').1 rfl)) And.left
    rw [altWalkRight_def I' F' 0, altWalkLeft_zero]
    exact ((mem_iff_perfectMatchingEquivPerm_eq F' u _).mp heF').symm
  | r + 1, hr => by
    obtain ⟨hL, hR⟩ := altWalk_eq_of_symmDiff_eq hsd r (Nat.le_of_succ_le hr)
    have hr_lt : r < altPathLen I F := hr
    have he₁_sd' : (altWalkLeft I F (r + 1), altWalkRight I F r) ∈ I'.1 ∆ F'.1 := by
      rw [← hsd]; refine altPathEdges_subset_symmDiff I F ?_
      rw [altPathEdges_def]; exact mem_union_right _ (mem_altPathIEdges_of_lt I F hr_lt)
    have he₁_notF' : (altWalkLeft I F (r + 1), altWalkRight I F r) ∉ F'.1 := by
      intro heF'
      have hprevF' : (altWalkLeft I F r, altWalkRight I F r) ∈ F'.1 := by
        rw [hL, hR, altWalkRight_def]; exact perfectMatchingEquivPerm_apply_mem F' _
      have := altWalkLeft_injOn I F hr hr_lt.le
        (congrArg Prod.fst (F'.isMatching.eq_of_snd_eq heF' hprevF' rfl))
      omega
    have he₁_I' : (altWalkLeft I F (r + 1), altWalkRight I F r) ∈ I'.1 :=
      (mem_symmDiff.mp he₁_sd').elim And.left (fun h ↦ absurd h.1 he₁_notF')
    have hL1 : altWalkLeft I F (r + 1) = altWalkLeft I' F' (r + 1) := by
      rw [altWalkLeft_succ_of_ne I' F' (hR ▸ altWalkRight_ne_z_of_lt I F hr_lt)]
      exact (I'.partnerRight_eq_of_mem (hR ▸ he₁_I')).symm
    refine ⟨hL1, ?_⟩
    have he₂_sd' : (altWalkLeft I F (r + 1), altWalkRight I F (r + 1)) ∈ I'.1 ∆ F'.1 := by
      rw [← hsd]; refine altPathEdges_subset_symmDiff I F ?_
      rw [altPathEdges_def]; exact mem_union_left _ (mem_altPathFEdges_of_le I F hr)
    have he₂_notI' : (altWalkLeft I F (r + 1), altWalkRight I F (r + 1)) ∉ I'.1 := by
      intro heI'
      have := altWalkRight_injOn I F hr hr_lt.le
        (congrArg Prod.snd (I'.isMatching.eq_of_fst_eq heI' he₁_I' rfl))
      omega
    have he₂_F' : (altWalkLeft I F (r + 1), altWalkRight I F (r + 1)) ∈ F'.1 :=
      (mem_symmDiff.mp he₂_sd').elim (fun h ↦ absurd h.1 he₂_notI') And.left
    rw [altWalkRight_def I' F' (r + 1)]
    exact ((mem_iff_perfectMatchingEquivPerm_eq F' _ _).mp (hL1 ▸ he₂_F')).symm

private theorem altPathLen_eq_of_symmDiff_eq {n : ℕ} {u z : Fin n}
    {I I' : NearPerfectMatching n u z} {F F' : PerfectMatching n}
    (hsd : I.1 ∆ F.1 = I'.1 ∆ F'.1) : altPathLen I F = altPathLen I' F' := by
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    have hR := (altWalk_eq_of_symmDiff_eq hsd.symm (altPathLen I' F') le_rfl).2
    rw [altWalkRight_altPathLen] at hR; exact altWalkRight_ne_z_of_lt I F hlt hR.symm
  · rw [altPathLen_def I' F']
    exact Nat.find_min' (exists_altWalkRight_eq_z I' F') ⟨altPathLen_lt I F,
      by rw [← (altWalk_eq_of_symmDiff_eq hsd (altPathLen I F) le_rfl).2, altWalkRight_altPathLen]⟩

/-- Injectivity of the slide encoding: for fixed holes `(u, z)`, a route state `α` at step `m` and
its multiset complement `slideEncode I F hm` uniquely reconstruct the pair `(I, F)`. -/
theorem slideEncode_injective {n : ℕ} {u z : Fin n}
    {I I' : NearPerfectMatching n u z} {F F' : PerfectMatching n}
    {m : ℕ} (hm : m < altPathLen I F) {m' : ℕ} (hm' : m' < altPathLen I' F')
    (hα : MatchingSpace.nearPerfect (routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩) =
      MatchingSpace.nearPerfect (routeStep I' F' ⟨m', Nat.lt_succ_of_lt hm'⟩))
    (hK : MatchingSpace.nearPerfect (slideEncode I F hm) =
      MatchingSpace.nearPerfect (slideEncode I' F' hm')) :
    I = I' ∧ F = F' := by
  have hL_m := (MatchingSpace.nearPerfect_eq_holes hα).1
  have hR_m := (MatchingSpace.nearPerfect_eq_holes hK).2
  have hα_edges := edges_eq_of_nearPerfect_eq hα
  have hval : I.1.val + F.1.val = I'.1.val + F'.1.val := by
    rw [← slideEncode_val_add I F hm, ← slideEncode_val_add I' F' hm',
      hα_edges, edges_eq_of_nearPerfect_eq hK, hL_m, hR_m]
  have hsd := symmDiff_eq_of_val_add hval
  have hwalk := altWalk_eq_of_symmDiff_eq hsd
  have hm_eq : m = m' := by
    have hm'_le : m' ≤ altPathLen I F := (altPathLen_eq_of_symmDiff_eq hsd) ▸ hm'.le
    exact altWalkLeft_injOn I F hm.le hm'_le (hL_m.trans (hwalk m' hm'_le).1.symm)
  subst hm_eq
  have hRI : routeRemovedIEdges I F m = routeRemovedIEdges I' F' m := by
    rw [routeRemovedIEdges_def, routeRemovedIEdges_def]; refine Finset.image_congr fun j hj ↦ ?_
    have hj' : j < m := mem_range.mp hj
    rw [(hwalk (j + 1) (Nat.succ_le_of_lt (hj'.trans hm))).1, (hwalk j (hj'.le.trans hm.le)).2]
  have hAF : routeAddedFEdges I F m = routeAddedFEdges I' F' m := by
    rw [routeAddedFEdges_def, routeAddedFEdges_def]; refine Finset.image_congr fun j hj ↦ ?_
    have hj' : j < m := mem_range.mp hj
    rw [(hwalk j (hj'.le.trans hm.le)).1, (hwalk j (hj'.le.trans hm.le)).2]
  have hI_eq : I = I' := by
    apply NearPerfectMatching.ext; ext e
    by_cases heRI : e ∈ routeRemovedIEdges I F m
    · simp [altPathIEdges_subset_I I F (routeRemovedIEdges_subset I F hm.le heRI),
        altPathIEdges_subset_I I' F' (routeRemovedIEdges_subset I' F' hm'.le (hRI ▸ heRI))]
    · by_cases heAF : e ∈ routeAddedFEdges I F m
      · simp [Finset.disjoint_left.mp (disjoint_altPathFEdges_I I F)
          (routeAddedFEdges_subset I F hm.le heAF),
          Finset.disjoint_left.mp (disjoint_altPathFEdges_I I' F')
          (routeAddedFEdges_subset I' F' hm'.le (hAF ▸ heAF))]
      · have hstep : e ∈ (routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩).1 ↔
            e ∈ (routeStep I' F' ⟨m, Nat.lt_succ_of_lt hm'⟩).1 := by rw [hα_edges]
        have heRI' : e ∉ routeRemovedIEdges I' F' m := hRI ▸ heRI
        have heAF' : e ∉ routeAddedFEdges I' F' m := hAF ▸ heAF
        simpa [routeStep_edges, heRI, heAF, heRI', heAF'] using hstep
  refine ⟨hI_eq, PerfectMatching.ext (Finset.val_inj.mp ?_)⟩
  rw [hI_eq] at hval; exact add_left_cancel hval

/-! ### 2. Fixed-Source and All-Sources Canonical-Route Transition Load Bounds -/

/-- Every canonical route starting in $\mathcal{N}(u, z)$ preserves the right hole $z$ on all
pre-addition states, so any transition whose source `α` is not in $\bigsqcup_v \mathcal{N}(v, z)$
receives zero weight. -/
theorem sum_canonicalRoute_step_eq_zero_of_forall_ne {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (u z : Fin n) (α β : MatchingSpace n)
    (hno : ∀ (v : Fin n) (M : NearPerfectMatching n v z), α ≠ MatchingSpace.nearPerfect M) :
    (∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
        (α, β) ∈ (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1) = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases (mem_zip_tail_canonicalRoute_iff p.1 p.2 α β).mp (mem_filter.mp hp).2 with
    ⟨_, _, hα, _⟩ | ⟨hα, _⟩ <;> exact absurd hα (hno _ _)

private theorem routeStep_mem_next_edge {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m < altPathLen I F) :
    (altWalkLeft I F (m + 1), altWalkRight I F m) ∈
      (routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩).1 := by
  rw [routeStep_edges]
  refine mem_union_left _ (mem_sdiff.mpr ⟨altPathIEdges_subset_I I F
    (mem_altPathIEdges_of_lt I F hm), fun hmem ↦ ?_⟩)
  rcases (mem_routeRemovedIEdges_iff I F m _).mp hmem with ⟨j, hjm, heq⟩
  have := altWalkRight_injOn I F (hjm.le.trans hm.le) hm.le (Prod.mk.inj heq).2; omega

/-- Unnormalized fixed-source slide bound: for a right-hole-fixing slide from
$M_1 \in \mathcal{N}(v, z)$ to $M_2 \in \mathcal{N}(x, z)$ removing $(x, a) \in M_1$, the product
weight of pairs $(I, F) \in \mathcal{N}(u, z) \times \mathcal{P}$ traversing $M_1 \mapsto M_2$ is
at most $\lambda(M_1) \lambda(v, a) Z_{ua}$. -/
theorem sum_slide_step_le_unnorm {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) {u v x a z : Fin n}
    (M₁ : NearPerfectMatching n v z) (M₂ : NearPerfectMatching n x z) (hxa : (x, a) ∈ M₁.1) :
    (∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
        (MatchingSpace.nearPerfect M₁, MatchingSpace.nearPerfect M₂) ∈
          (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1) ≤
    matchingWeight lam M₁.1 * lam v a * nearPerfectPartFn lam u a := by
  classical
  have ⟨K₀⟩ : Nonempty (NearPerfectMatching n u a) :=
    Fintype.card_pos_iff.mp (by simp [Nat.factorial_pos])
  let S := Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
    (MatchingSpace.nearPerfect M₁, MatchingSpace.nearPerfect M₂) ∈
      (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail)
  have hex : ∀ p ∈ S, ∃ (m : ℕ) (hm : m < altPathLen p.1 p.2),
      MatchingSpace.nearPerfect M₁ =
        MatchingSpace.nearPerfect (routeStep p.1 p.2 ⟨m, Nat.lt_succ_of_lt hm⟩) ∧
      MatchingSpace.nearPerfect M₂ =
        MatchingSpace.nearPerfect (routeStep p.1 p.2 ⟨m + 1, Nat.succ_lt_succ hm⟩) := fun p hp ↦
    ((mem_zip_tail_canonicalRoute_iff p.1 p.2 _ _).mp (mem_filter.mp hp).2).elim id
      (fun ⟨_, h⟩ ↦ absurd h (MatchingSpace.nearPerfect_ne_perfect _ _))
  have ha_eq : ∀ (p : NearPerfectMatching n u z × PerfectMatching n)
      {m : ℕ} (hm : m < altPathLen p.1 p.2),
      MatchingSpace.nearPerfect M₁ =
        MatchingSpace.nearPerfect (routeStep p.1 p.2 ⟨m, Nat.lt_succ_of_lt hm⟩) →
      MatchingSpace.nearPerfect M₂ =
        MatchingSpace.nearPerfect (routeStep p.1 p.2 ⟨m + 1, Nat.succ_lt_succ hm⟩) →
      altWalkRight p.1 p.2 m = a := fun p m hm h1 h2 ↦ by
    have hm_in : (x, altWalkRight p.1 p.2 m) ∈ M₁.1 := by
      rw [(MatchingSpace.nearPerfect_eq_holes h2).1, edges_eq_of_nearPerfect_eq h1]
      exact routeStep_mem_next_edge p.1 p.2 hm
    exact congrArg Prod.snd (M₁.isMatching.eq_of_fst_eq hm_in hxa rfl)
  let enc : NearPerfectMatching n u z × PerfectMatching n → NearPerfectMatching n u a :=
    fun p ↦ if hp : p ∈ S then
      let hm := (hex p hp).choose_spec.choose
      let h12 := (hex p hp).choose_spec.choose_spec
      ha_eq p hm h12.1 h12.2 ▸ slideEncode p.1 p.2 hm
    else K₀
  have hnear_cast : ∀ {b : Fin n} (hb : b = a) (N : NearPerfectMatching n u b),
      MatchingSpace.nearPerfect (hb ▸ N) = MatchingSpace.nearPerfect N := by rintro _ rfl _; rfl
  have hinj : Set.InjOn enc ↑S := by
    intro p₁ hp₁ p₂ hp₂ heq; rw [mem_coe] at hp₁ hp₂
    simp only [enc, hp₁, hp₂, ↓reduceDIte] at heq
    let hm₁ := (hex p₁ hp₁).choose_spec.choose; let h12₁ := (hex p₁ hp₁).choose_spec.choose_spec
    let hm₂ := (hex p₂ hp₂).choose_spec.choose; let h12₂ := (hex p₂ hp₂).choose_spec.choose_spec
    have hK_eq : MatchingSpace.nearPerfect (slideEncode p₁.1 p₁.2 hm₁) =
        MatchingSpace.nearPerfect (slideEncode p₂.1 p₂.2 hm₂) := by
      rw [← hnear_cast (ha_eq p₁ hm₁ h12₁.1 h12₁.2),
        ← hnear_cast (ha_eq p₂ hm₂ h12₂.1 h12₂.2), heq]
    obtain ⟨hI, hF⟩ := slideEncode_injective hm₁ hm₂ (h12₁.1.symm.trans h12₂.1) hK_eq
    exact Prod.ext hI hF
  have hw_eq : ∀ p ∈ S, matchingWeight lam p.1.1 * matchingWeight lam p.2.1 =
      matchingWeight lam M₁.1 * lam v a * matchingWeight lam (enc p).1 := by
    intro p hp
    let m := (hex p hp).choose; let hm := (hex p hp).choose_spec.choose
    let h12 := (hex p hp).choose_spec.choose_spec
    have hv_eq : v = altWalkLeft p.1 p.2 m := (MatchingSpace.nearPerfect_eq_holes h12.1).1
    have ha' : altWalkRight p.1 p.2 m = a := ha_eq p hm h12.1 h12.2
    have henc_edges : (enc p).1 = (slideEncode p.1 p.2 hm).1 :=
      edges_eq_of_nearPerfect_eq (by simp only [enc, hp, ↓reduceDIte]; exact hnear_cast ha' _)
    rw [matchingWeight_slideEncode lam p.1 p.2 hm, ← edges_eq_of_nearPerfect_eq h12.1,
      ← henc_edges, congrArg₂ lam hv_eq.symm ha']; ring
  rw [nearPerfectPartFn_def, mul_sum]
  exact Finset.sum_le_sum_of_injOn enc hinj (subset_univ _) (fun p hp ↦ (hw_eq p hp).le)
    (fun K _ _ ↦ mul_nonneg (mul_nonneg (matchingWeight_nonneg hlam M₁.1) (hlam v a))
      (matchingWeight_nonneg hlam K.1))

/-- Unnormalized fixed-source addition bound: for any state `α` and perfect matching `J₀`, the
product weight of pairs `(I, F) ∈ 𝒩(u, z) × 𝒫` traversing `α ↦ perfect J₀` is at most
$Z_{uz} \lambda(J_0)$ via `coupleNearPerfect` and `sum_couplePerfect_fiber`. -/
theorem sum_addition_step_le_unnorm {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) (u z : Fin n) (α : MatchingSpace n) (J₀ : PerfectMatching n) :
    (∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
        (α, MatchingSpace.perfect J₀) ∈ (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1) ≤
    nearPerfectPartFn lam u z * matchingWeight lam J₀.1 := by
  rw [← sum_couplePerfect_fiber lam J₀]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦
    mul_nonneg (matchingWeight_nonneg hlam p.1.1) (matchingWeight_nonneg hlam p.2.1))
  rw [mem_filter] at hp ⊢; refine ⟨mem_univ p, ?_⟩
  rcases (mem_zip_tail_canonicalRoute_iff p.1 p.2 α (MatchingSpace.perfect J₀)).mp hp.2 with
    ⟨_, _, _, hβ⟩ | ⟨_, hβ⟩
  · exact absurd hβ (MatchingSpace.perfect_ne_nearPerfect _ _)
  · exact (MatchingSpace.perfect_inj.mp hβ).symm

private theorem unnorm_slide_endpoint_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) {u y a z : Fin n} (M : NearPerfectMatching n y z)
    (hsw : lam y a * nearPerfectPartFn lam u a * nearPerfectPartFn lam y z ≤
      2 * nearPerfectPartFn lam u z * perfectPartFn lam) :
    matchingWeight lam M.1 * lam y a * nearPerfectPartFn lam u a ≤
      2 * nearPerfectPartFn lam u z * (idealHoleWeight lam y z * matchingWeight lam M.1) := by
  rw [idealHoleWeight_def]
  have hdiv : lam y a * nearPerfectPartFn lam u a ≤
      2 * nearPerfectPartFn lam u z * (perfectPartFn lam / nearPerfectPartFn lam y z) := by
    rw [mul_div_assoc', le_div_iff₀ (nearPerfectPartFn_pos hlam y z)]; exact hsw
  have hmul := mul_le_mul_of_nonneg_left hdiv (matchingWeight_pos hlam M.1).le
  linarith [show matchingWeight lam M.1 * (lam y a * nearPerfectPartFn lam u a) =
      matchingWeight lam M.1 * lam y a * nearPerfectPartFn lam u a by ring,
    show matchingWeight lam M.1 *
        (2 * nearPerfectPartFn lam u z * (perfectPartFn lam / nearPerfectPartFn lam y z)) =
      2 * nearPerfectPartFn lam u z *
        (perfectPartFn lam / nearPerfectPartFn lam y z * matchingWeight lam M.1) by ring]

/-- Unnormalized fixed-source transition load bound along canonical routes: for any `u, z : Fin n`
and any states `α, β : MatchingSpace n`, the total product weight `λ(I) λ(F)` of pairs
`(I, F) ∈ 𝒩(u, z) × 𝒫` whose canonical route traverses `α ↦ β` is at most
`2 Z_{uz} min{wt_{λ, w^*}(α), wt_{λ, w^*}(β)}` (and vanishes when the right hole is not `z`). -/
theorem sum_canonicalRoute_step_le_min_unnorm {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (u z : Fin n) (α β : MatchingSpace n) :
    (∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
        (α, β) ∈ (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1) ≤
    2 * nearPerfectPartFn lam u z *
      min (jsvUnnormWeight lam (idealHoleWeight lam) α)
        (jsvUnnormWeight lam (idealHoleWeight lam) β) := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hlam_nn : ∀ i j, 0 ≤ lam i j := fun i j ↦ (hlam i j).le
  have hZuz_pos := nearPerfectPartFn_pos hlam u z
  have hw_pos : ∀ i j, 0 < wStar i j := idealHoleWeight_pos hlam
  let S := Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
    (α, β) ∈ (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail)
  change (∑ p ∈ S, matchingWeight lam p.1.1 * matchingWeight lam p.2.1) ≤
    2 * nearPerfectPartFn lam u z * min (jsvUnnormWeight lam wStar α) (jsvUnnormWeight lam wStar β)
  rcases S.eq_empty_or_nonempty with hS | ⟨⟨I₀, F₀⟩, hp₀⟩
  · rw [hS, sum_empty]; exact mul_nonneg (by positivity)
      (le_min (jsvUnnormWeight_pos hlam hw_pos α).le (jsvUnnormWeight_pos hlam hw_pos β).le)
  · rcases (mem_zip_tail_canonicalRoute_iff I₀ F₀ α β).mp (mem_filter.mp hp₀).2 with
      ⟨m₀, hm₀, hα_eq, hβ_eq⟩ | ⟨hα_eq, hβ_eq⟩
    · let v := altWalkLeft I₀ F₀ m₀; let x := altWalkLeft I₀ F₀ (m₀ + 1)
      let a := altWalkRight I₀ F₀ m₀
      let M₁ : NearPerfectMatching n v z := routeStep I₀ F₀ ⟨m₀, Nat.lt_succ_of_lt hm₀⟩
      let M₂ : NearPerfectMatching n x z := routeStep I₀ F₀ ⟨m₀ + 1, Nat.succ_lt_succ hm₀⟩
      have hα' : α = MatchingSpace.nearPerfect M₁ := hα_eq
      have hβ' : β = MatchingSpace.nearPerfect M₂ := hβ_eq
      have hxa : (x, a) ∈ M₁.1 := routeStep_mem_next_edge I₀ F₀ hm₀
      have hM₂_edges : M₂.1 = insert (v, a) (M₁.1.erase (x, a)) := by
        rcases (isRightFixedSlideMove_def _ _).mp (routeStep_slide I₀ F₀ hm₀) with
          ⟨_, _, a', _, _, _, hxa', hM₂', h₁, h₂⟩
        obtain ⟨rfl, rfl⟩ := MatchingSpace.nearPerfect_eq_holes h₁
        obtain rfl := MatchingSpace.nearPerfect_inj.mp h₁
        obtain ⟨rfl, _⟩ := MatchingSpace.nearPerfect_eq_holes h₂
        obtain rfl := MatchingSpace.nearPerfect_inj.mp h₂
        have ha' : a = a' := congrArg Prod.snd (M₁.isMatching.eq_of_fst_eq hxa hxa' rfl)
        subst ha'; exact hM₂'
      have haz : a ≠ z := altWalkRight_ne_z_of_lt I₀ F₀ hm₀
      have hux : u ≠ x := (altWalkLeft_ne_u_of_pos I₀ F₀ (Nat.succ_pos m₀)
        (Nat.succ_le_of_lt hm₀)).symm
      have hbd : (∑ p ∈ S, matchingWeight lam p.1.1 * matchingWeight lam p.2.1) ≤
          matchingWeight lam M₁.1 * lam v a * nearPerfectPartFn lam u a := by
        dsimp only [S]; rw [hα', hβ']; exact sum_slide_step_le_unnorm hlam_nn (u := u) M₁ M₂ hxa
      rw [hα', hβ', mul_min_of_nonneg _ _ (by positivity)]
      refine le_min (hbd.trans ?_) (hbd.trans ?_)
      · rw [jsvUnnormWeight_nearPerfect]
        refine unnorm_slide_endpoint_le hlam M₁ ?_
        by_cases huv : u = v
        · rw [← huv]; nlinarith [lam_mul_nearPerfectPartFn_le_perfectPartFn hlam_nn u a,
            perfectPartFn_pos hlam, hZuz_pos]
        · exact bsvv_switching_inequality lam hlam_nn huv haz
      · have hva_not : (v, a) ∉ M₁.1.erase (x, a) :=
          fun h ↦ (M₁.avoids_holes (mem_erase.mp h).2).1 rfl
        have hw_rel : matchingWeight lam M₁.1 * lam v a = matchingWeight lam M₂.1 * lam x a := by
          rw [hM₂_edges, matchingWeight_insert lam hva_not, ← matchingWeight_erase lam hxa]; ring
        rw [hw_rel, jsvUnnormWeight_nearPerfect]
        exact unnorm_slide_endpoint_le hlam M₂ (bsvv_switching_inequality lam hlam_nn hux haz)
    · let x := altWalkLeft I₀ F₀ (altPathLen I₀ F₀)
      let M₁ : NearPerfectMatching n x z := routeStep I₀ F₀ (Fin.last (altPathLen I₀ F₀))
      let J₀ : PerfectMatching n := couplePerfect I₀ F₀
      have hα' : α = MatchingSpace.nearPerfect M₁ := hα_eq
      have hβ' : β = MatchingSpace.perfect J₀ := hβ_eq
      have hJ₀_eq : M₁.insertHole = J₀ := by
        rcases (isAdditionMove_def _ _).mp (routeStep_last_addition I₀ F₀) with ⟨_, _, _, h₁, h₂⟩
        obtain ⟨rfl, rfl⟩ := MatchingSpace.nearPerfect_eq_holes h₁
        obtain rfl := MatchingSpace.nearPerfect_inj.mp h₁
        exact (MatchingSpace.perfect_inj.mp h₂).symm
      have hbd : (∑ p ∈ S, matchingWeight lam p.1.1 * matchingWeight lam p.2.1) ≤
          nearPerfectPartFn lam u z * matchingWeight lam J₀.1 := by
        dsimp only [S]; rw [hα', hβ']
        exact sum_addition_step_le_unnorm hlam_nn u z (MatchingSpace.nearPerfect M₁) J₀
      rw [hα', hβ', mul_min_of_nonneg _ _ (by positivity)]
      refine le_min (hbd.trans ?_) (hbd.trans ?_)
      · rw [← hJ₀_eq, M₁.matchingWeight_insertHole lam, jsvUnnormWeight_nearPerfect]
        change nearPerfectPartFn lam u z * (lam x z * matchingWeight lam M₁.1) ≤
          2 * nearPerfectPartFn lam u z * (idealHoleWeight lam x z * matchingWeight lam M₁.1)
        have hins : lam x z ≤ idealHoleWeight lam x z := by
          rw [idealHoleWeight_def, le_div_iff₀ (nearPerfectPartFn_pos hlam x z)]
          exact lam_mul_nearPerfectPartFn_le_perfectPartFn hlam_nn x z
        have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hins (matchingWeight_pos hlam M₁.1).le) hZuz_pos.le
        have h2 : 0 ≤ nearPerfectPartFn lam u z *
            (idealHoleWeight lam x z * matchingWeight lam M₁.1) :=
          mul_nonneg hZuz_pos.le
            (mul_nonneg (idealHoleWeight_pos hlam x z).le (matchingWeight_pos hlam M₁.1).le)
        linarith
      · rw [jsvUnnormWeight_perfect]; nlinarith [matchingWeight_pos hlam J₀.1]

/-- Normalized fixed-source transition load bound: for any holes `u, z : Fin n` and states
`α, β : MatchingSpace n`, the product probability $\pi_{uz}(I) \pi_\emptyset(F)$ of pairs
traversing `α ↦ β` is at most $2 (n^2 + 1) \min\{\pi^*(\alpha), \pi^*(\beta)\}$. -/
theorem sum_fixed_source_canonicalRoute_step_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (u z : Fin n) (α β : MatchingSpace n) :
    (∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
        (α, β) ∈ (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
      (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) *
        (matchingWeight lam p.2.1 / perfectPartFn lam)) ≤
    2 * ((n : ℝ) ^ 2 + 1) *
      min (jsvStationary lam (idealHoleWeight lam) α)
        (jsvStationary lam (idealHoleWeight lam) β) := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hZuz := nearPerfectPartFn_pos hlam u z; have hZ0 := perfectPartFn_pos hlam
  have hZstar : jsvPartFn lam wStar = ((n : ℝ) ^ 2 + 1) * perfectPartFn lam := jsvPartFn_ideal hlam
  change _ ≤ 2 * ((n : ℝ) ^ 2 + 1) * min (jsvStationary lam wStar α) (jsvStationary lam wStar β)
  simp_rw [div_mul_div_comm, ← sum_div]
  rw [div_le_iff₀ (mul_pos hZuz hZ0)]
  refine (sum_canonicalRoute_step_le_min_unnorm hlam u z α β).trans_eq ?_
  have hinv_nn : (0 : ℝ) ≤ (((n : ℝ) ^ 2 + 1) * perfectPartFn lam)⁻¹ := by positivity
  have hmin : min (jsvStationary lam wStar α) (jsvStationary lam wStar β) =
      min (jsvUnnormWeight lam wStar α) (jsvUnnormWeight lam wStar β) /
        (((n : ℝ) ^ 2 + 1) * perfectPartFn lam) := by
    rw [jsvStationary_apply, jsvStationary_apply, hZstar, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv, mul_comm (min _ _), mul_min_of_nonneg _ _ hinv_nn, mul_comm,
      mul_comm _ (jsvUnnormWeight lam wStar β)]
  rw [hmin]; generalize min (jsvUnnormWeight lam wStar α) (jsvUnnormWeight lam wStar β) = m_ab
  have hn2 : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hn2, hZ0.ne']

/-- All-sources canonical-route transition load bound: summing $\pi_{uz}(I) \pi_\emptyset(F)$ over
all source blocks $(u, z) \in V_1 \times V_2$ and all pairs traversing `α ↦ β` gives at most
$2 n (n^2 + 1) \min\{\pi^*(\alpha), \pi^*(\beta)\}$, since at most one right hole $z$ is active. -/
theorem sum_all_sources_canonicalRoute_step_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (α β : MatchingSpace n) :
    (∑ u : Fin n, ∑ z : Fin n,
      ∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
          (α, β) ∈ (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
        (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) *
          (matchingWeight lam p.2.1 / perfectPartFn lam)) ≤
    2 * (n : ℝ) * ((n : ℝ) ^ 2 + 1) *
      min (jsvStationary lam (idealHoleWeight lam) α)
        (jsvStationary lam (idealHoleWeight lam) β) := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  change _ ≤ 2 * (n : ℝ) * ((n : ℝ) ^ 2 + 1) *
    min (jsvStationary lam wStar α) (jsvStationary lam wStar β)
  have hzero (u z : Fin n)
      (hno : ∀ (v : Fin n) (M : NearPerfectMatching n v z), α ≠ MatchingSpace.nearPerfect M) :
      (∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
          (α, β) ∈ (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
        (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) *
          (matchingWeight lam p.2.1 / perfectPartFn lam)) = 0 := by
    simp_rw [div_mul_div_comm, ← sum_div,
      sum_canonicalRoute_step_eq_zero_of_forall_ne lam u z α β hno, zero_div]
  rcases MatchingSpace.cases α with ⟨M, rfl⟩ | ⟨v₀, z₀, M₀, rfl⟩
  · simp only [fun u z ↦ hzero u z (fun _ _ ↦ MatchingSpace.perfect_ne_nearPerfect _ _),
      sum_const_zero]
    have hw_pos : ∀ i j, 0 < wStar i j := idealHoleWeight_pos hlam
    exact mul_nonneg (by positivity)
      (le_min (jsvStationary_pos hlam hw_pos _).le (jsvStationary_pos hlam hw_pos _).le)
  · have hz_single (u : Fin n) : (∑ z : Fin n,
        ∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
            (MatchingSpace.nearPerfect M₀, β) ∈
              (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
          (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) *
            (matchingWeight lam p.2.1 / perfectPartFn lam)) = _ :=
      Finset.sum_eq_single z₀ (fun z _ hne ↦ hzero u z fun _ _ h ↦
        hne (MatchingSpace.nearPerfect_eq_holes h).2.symm) (fun h ↦ absurd (mem_univ z₀) h)
    simp_rw [hz_single]
    refine (Finset.sum_le_sum fun u _ ↦
      sum_fixed_source_canonicalRoute_step_le hlam u z₀ (MatchingSpace.nearPerfect M₀) β).trans_eq
      ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### 3. Target-Block Coupled Flow, Congestion Bound, and Hole-Restricted Poincaré -/

/-- Parameterized canonical-route data from every near-perfect hole block $\mathcal{N}(u, z)$ to
the perfect-matching target block $\mathcal{P}$ under the ideal-weight JSV Metropolis chain. -/
noncomputable def holeTargetRouting {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) :
    CanonicalTargetRouting (jsvMatrix lam (idealHoleWeight lam))
      (jsvStationary lam (idealHoleWeight lam)) (holePartition n) (perfectBlock n)
      (PerfectMatching n) where
  target_mem := mem_holePartition_parts_iff.mpr (Or.inl rfl)
  partner _B x F := match x with
    | Sum.inl M => MatchingSpace.perfect M
    | Sum.inr ⟨_, I⟩ => MatchingSpace.perfect (couplePerfect I F)
  paramWeight _B x F := match x with
    | Sum.inl _ => 0
    | Sum.inr ⟨p, I⟩ =>
        (matchingWeight lam I.1 / nearPerfectPartFn lam p.1 p.2) *
          (matchingWeight lam F.1 / perfectPartFn lam)
  paramWeight_nonneg B hB x hx F := by
    rw [erase_perfectBlock_holePartition, mem_image] at hB; rcases hB with ⟨⟨u, z⟩, _, rfl⟩
    obtain ⟨I, rfl⟩ := mem_nearPerfectBlock_iff.mp hx; rw [MatchingSpace.nearPerfect_def]
    exact mul_nonneg (div_pos (matchingWeight_pos hlam I.1) (nearPerfectPartFn_pos hlam u z)).le
      (div_pos (matchingWeight_pos hlam F.1) (perfectPartFn_pos hlam)).le
  partner_mem _B _hB x _hx _F _hnz := by
    rcases x with M | ⟨_, I⟩ <;> exact mem_perfectBlock_iff.mpr ⟨_, rfl⟩
  sum_paramWeight_right B hB x hx := by
    let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
    rw [erase_perfectBlock_holePartition, mem_image] at hB; rcases hB with ⟨⟨u, z⟩, _, rfl⟩
    obtain ⟨I, rfl⟩ := mem_nearPerfectBlock_iff.mp hx
    change _ = condDist (jsvStationary lam wStar) (nearPerfectBlock u z)
      (MatchingSpace.nearPerfect I)
    rw [condDist_nearPerfectBlock_nearPerfect hlam (idealHoleWeight_pos hlam) I]
    simp only [MatchingSpace.nearPerfect_def]
    rw [← mul_sum, ← sum_div, ← perfectPartFn_def, div_self (perfectPartFn_pos hlam).ne', mul_one]
  sum_paramWeight_left B hB y hy := by
    let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
    rw [erase_perfectBlock_holePartition, mem_image] at hB; rcases hB with ⟨⟨u, z⟩, _, rfl⟩
    obtain ⟨J₀, rfl⟩ := mem_perfectBlock_iff.mp hy
    change _ = condDist (jsvStationary lam wStar) (perfectBlock n) (MatchingSpace.perfect J₀)
    rw [condDist_perfectBlock_perfect hlam (idealHoleWeight_pos hlam) J₀, nearPerfectBlock_def,
      Finset.sum_image (MatchingSpace.nearPerfect_injective u z).injOn]
    refine Eq.trans ?_ (couple_I_J_marginal (u := u) (z := z) hlam J₀)
    simp only [MatchingSpace.nearPerfect_def, MatchingSpace.perfect_inj, sum_filter]
    rw [Fintype.sum_prod_type]
  routeList _B x F := match x with
    | Sum.inl M => [MatchingSpace.perfect M]
    | Sum.inr ⟨_, I⟩ => canonicalRoute I F
  isSimpleRoute B hB x hx F _hnz := by
    let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
    rw [erase_perfectBlock_holePartition, mem_image] at hB; rcases hB with ⟨⟨u, z⟩, _, rfl⟩
    obtain ⟨I, rfl⟩ := mem_nearPerfectBlock_iff.mp hx
    change IsSimpleTransitionPath (jsvMatrix lam wStar) (MatchingSpace.nearPerfect I) _ _
    rw [isSimpleTransitionPath_iff]
    refine ⟨by simpa only [MatchingSpace.nearPerfect_def] using canonicalRoute_head? I F,
      by simpa only [MatchingSpace.nearPerfect_def] using canonicalRoute_getLast? I F,
      by simpa only [MatchingSpace.nearPerfect_def] using canonicalRoute_nodup I F, ?_⟩
    simpa only [MatchingSpace.nearPerfect_def] using (canonicalRoute_isChain I F).imp
      fun {a b} hadj ↦ ⟨hadj.ne, (jsvMatrix_pos_iff_of_ne hlam (idealHoleWeight_pos hlam)
        hadj.ne).mpr hadj⟩

theorem holeTargetRouting_def {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) :
    (holeTargetRouting hlam).routeList = fun _B x F ↦ match x with
      | Sum.inl M => [MatchingSpace.perfect M]
      | Sum.inr ⟨_, I⟩ => canonicalRoute I F := by rfl

@[simp] theorem holeTargetRouting_routeList_nearPerfect {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (B : Finset (MatchingSpace n)) {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (holeTargetRouting hlam).routeList B (MatchingSpace.nearPerfect I) F = canonicalRoute I F := by
  rw [MatchingSpace.nearPerfect_def]; rfl

@[simp] theorem holeTargetRouting_paramWeight_nearPerfect {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (B : Finset (MatchingSpace n)) {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (holeTargetRouting hlam).paramWeight B (MatchingSpace.nearPerfect I) F =
      (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
        (matchingWeight lam F.1 / perfectPartFn lam) := by
  rw [MatchingSpace.nearPerfect_def]; rfl

/-- Target-block coupled flow $\Psi$ on $\mathcal{S}_{\mathrm{holes}}$ with target block
$\mathcal{P}$ induced by `holeTargetRouting`. -/
noncomputable def holeCoupledFlow {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) :
    TargetBlockCoupledFlow (jsvMatrix lam (idealHoleWeight lam))
      (jsvStationary lam (idealHoleWeight lam)) (holePartition n) (perfectBlock n) :=
  (holeTargetRouting hlam).toTargetBlockCoupledFlow
    (fun s ↦ (jsvStationary_pos hlam (idealHoleWeight_pos hlam) s).le)

theorem holeCoupledFlow_def {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) :
    holeCoupledFlow hlam = (holeTargetRouting hlam).toTargetBlockCoupledFlow
      (fun s ↦ (jsvStationary_pos hlam (idealHoleWeight_pos hlam) s).le) := by rfl

private theorem pos_of_ne_matchingSpace {n : ℕ} {α β : MatchingSpace n} (hne : α ≠ β) :
    0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases MatchingSpace.cases α with ⟨M₁, rfl⟩ | ⟨u, _, _, _⟩
    · rcases MatchingSpace.cases β with ⟨M₂, rfl⟩ | ⟨u, _, _, _⟩
      · exact absurd (congrArg MatchingSpace.perfect
          (PerfectMatching.ext (by ext ⟨i, _⟩; exact Fin.elim0 i))) hne
      · exact Fin.elim0 u
    · exact Fin.elim0 u
  · exact hn

private theorem holeTargetRouting_dirLoad_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (α β : MatchingSpace n) :
    (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
      ∑ I : NearPerfectMatching n u z,
        ∑ F ∈ Finset.univ.filter (fun F : PerfectMatching n ↦
            (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail),
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
            (matchingWeight lam F.1 / perfectPartFn lam)) ≤
    2 * (n : ℝ) *
      min (jsvStationary lam (idealHoleWeight lam) α)
        (jsvStationary lam (idealHoleWeight lam) β) := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  change _ ≤ 2 * (n : ℝ) * min (jsvStationary lam wStar α) (jsvStationary lam wStar β)
  have hsum : (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
      ∑ I : NearPerfectMatching n u z,
        ∑ F ∈ Finset.univ.filter (fun F : PerfectMatching n ↦
            (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail),
          (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
            (matchingWeight lam F.1 / perfectPartFn lam)) =
      (1 / ((n : ℝ) ^ 2 + 1)) * ∑ u : Fin n, ∑ z : Fin n,
        ∑ p ∈ Finset.univ.filter (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
            (α, β) ∈ (canonicalRoute p.1 p.2).zip (canonicalRoute p.1 p.2).tail),
          (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) *
            (matchingWeight lam p.2.1 / perfectPartFn lam) := by
    rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun z _ ↦ ?_
    congr 1; simp only [sum_filter]; rw [Fintype.sum_prod_type]
  rw [hsum]; have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
  refine (mul_le_mul_of_nonneg_left (sum_all_sources_canonicalRoute_step_le hlam α β)
    (by positivity)).trans_eq ?_
  change 1 / ((n : ℝ) ^ 2 + 1) * (2 * (n : ℝ) * ((n : ℝ) ^ 2 + 1) *
    min (jsvStationary lam wStar α) (jsvStationary lam wStar β)) = _
  field_simp [hn2.ne']

private theorem holeTargetRouting_dirLoad_eq {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (α β : MatchingSpace n) :
    (∑ B ∈ (holePartition n).parts.erase (perfectBlock n),
      blockMass (jsvStationary lam (idealHoleWeight lam)) B *
        ∑ x ∈ B, ∑ F ∈ Finset.univ.filter (fun F : PerfectMatching n ↦
            (α, β) ∈ ((holeTargetRouting hlam).routeList B x F).zip
              ((holeTargetRouting hlam).routeList B x F).tail),
          (holeTargetRouting hlam).paramWeight B x F) =
    ∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) * ∑ I : NearPerfectMatching n u z,
      ∑ F ∈ Finset.univ.filter (fun F : PerfectMatching n ↦
          (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail),
        (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
          (matchingWeight lam F.1 / perfectPartFn lam) := by
  rw [erase_perfectBlock_holePartition, Finset.sum_image (fun ⟨u₁, z₁⟩ _ ⟨u₂, z₂⟩ _ h ↦
    Prod.ext (nearPerfectBlock_inj.mp h).1 (nearPerfectBlock_inj.mp h).2),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun z _ ↦ ?_
  rw [ideal_weights_uniform hlam (mem_holePartition_parts_iff.mpr (Or.inr ⟨u, z, rfl⟩)),
    nearPerfectBlock_def, Finset.sum_image (MatchingSpace.nearPerfect_injective u z).injOn]
  congr 1; refine sum_congr rfl fun I _ ↦ ?_
  simp only [holeTargetRouting_routeList_nearPerfect, holeTargetRouting_paramWeight_nearPerfect]

private theorem holeTargetRouting_step_arith {n : ℕ} {S_load m_ab : ℝ} (hn : (0 : ℝ) < n)
    (hm : 0 < m_ab) (hdir : S_load ≤ 2 * (n : ℝ) * m_ab) :
    1 / (1 / (4 * (n : ℝ)) * m_ab) * S_load ≤ 8 * (n : ℝ) ^ 2 := by
  have hc_nn : 0 ≤ 1 / (1 / (4 * (n : ℝ)) * m_ab) :=
    div_nonneg zero_le_one (mul_nonneg (one_div_nonneg.mpr (by positivity)) hm.le)
  refine (mul_le_mul_of_nonneg_left hdir hc_nn).trans_eq ?_
  field_simp [hn.ne', hm.ne']; ring

/-- Congestion bound for `holeCoupledFlow`: under positive activities $\lambda$, the coupled flow
from near-perfect blocks to $\mathcal{P}$ has congestion at most $16 n^3$. -/
theorem targetCoupledCongestion_holeCoupledFlow_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) :
    targetCoupledCongestion (holeCoupledFlow hlam) ≤ 16 * (n : ℝ) ^ 3 := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hw_pos : ∀ u z, 0 < wStar u z := idealHoleWeight_pos hlam
  have hP := (isStochasticMatrix_jsvMatrix hlam hw_pos).nonneg
  have hrev := isReversibleMeasure_jsvMatrix hlam hw_pos
  have hπ := jsvStationary_pos hlam hw_pos
  rw [holeCoupledFlow_def]
  refine (targetCoupledCongestion_toTargetBlockCoupledFlow_le hP hrev hπ
    (holeTargetRouting hlam) (L := n) ?_ (M := 8 * (n : ℝ) ^ 2) (by positivity) ?_).trans_eq
    (by ring)
  · intro B hB x hx F _
    rw [erase_perfectBlock_holePartition, mem_image] at hB; rcases hB with ⟨⟨u, z⟩, _, rfl⟩
    obtain ⟨I, rfl⟩ := mem_nearPerfectBlock_iff.mp hx
    rw [holeTargetRouting_routeList_nearPerfect]; have := canonicalRoute_length_le I F; omega
  · intro α β hne hpos
    have hadj : IsJSVAdjacent α β := (jsvMatrix_pos_iff_of_ne hlam hw_pos hne).mp hpos
    have hn_cast : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_ne_matchingSpace hne)
    rw [jsvStationary_mul_jsvMatrix_of_adj hlam hw_pos hadj]
    have hmin_pos : 0 < min (jsvStationary lam wStar α) (jsvStationary lam wStar β) :=
      lt_min (hπ α) (hπ β)
    have hc_nn : 0 ≤ 1 / (1 / (4 * (n : ℝ)) *
        min (jsvStationary lam wStar α) (jsvStationary lam wStar β)) :=
      div_nonneg zero_le_one (mul_nonneg (one_div_nonneg.mpr (by positivity)) hmin_pos.le)
    refine (mul_le_mul_of_nonneg_left (c := 2 * (n : ℝ) *
        min (jsvStationary lam wStar α) (jsvStationary lam wStar β)) ?_ hc_nn).trans_eq ?_
    · convert (holeTargetRouting_dirLoad_eq hlam α β).trans_le
        (holeTargetRouting_dirLoad_le hlam α β)
    · generalize min (jsvStationary lam wStar α) (jsvStationary lam wStar β) = m_ab at hmin_pos ⊢
      field_simp [hn_cast.ne', hmin_pos.ne']; ring

/-- Ideal-weight hole-restricted Poincaré bound: for positive activities $\lambda$ and ideal hole
weights $w^*$, the hole-restricted relaxation time satisfies $\tau_{\mathrm{holes}} \le 16 n^3$. -/
theorem holeRelaxationTime_ideal_le {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) :
    holeRelaxationTime lam (idealHoleWeight lam) ≤ 16 * (n : ℝ) ^ 3 := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hw_pos : ∀ u z, 0 < wStar u z := idealHoleWeight_pos hlam
  change holeRelaxationTime lam wStar ≤ 16 * (n : ℝ) ^ 3; rw [holeRelaxationTime_def]
  exact (restrictedRelaxationTime_le_targetCoupledCongestion
    (isStochasticMatrix_jsvMatrix hlam hw_pos).nonneg (isProbDist_jsvStationary hlam hw_pos)
    (jsvStationary_pos hlam hw_pos) (holeCoupledFlow hlam)).trans
    (targetCoupledCongestion_holeCoupledFlow_le hlam)

/-- Rough-weight hole-restricted Poincaré bound: for positive activities $\lambda$ and rough hole
weights $w$, the hole-restricted relaxation time satisfies $\tau_{\mathrm{holes}} \le 256 n^3$. -/
theorem holeRelaxationTime_rough_le {n : ℕ} {lam w : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (hw : IsRoughHoleWeight lam w) :
    holeRelaxationTime lam w ≤ 256 * (n : ℝ) ^ 3 := by
  linarith [holeRelaxationTime_le_of_isRoughHoleWeight hlam hw, holeRelaxationTime_ideal_le hlam]

/-- Coupled-route Dirichlet comparison: routing `(I, couplePerfect I F)` along `canonicalRoute I F`
bounds the average squared difference across all hole blocks by `16 n^3` times the ideal-weight
Dirichlet form. -/
theorem sum_sq_sub_couplePerfect_le_dirichletForm {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (f : MatchingSpace n → ℝ) :
    (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
      ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
        (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
          (matchingWeight lam F.1 / perfectPartFn lam) *
          (f (MatchingSpace.nearPerfect I) - f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) ≤
    16 * (n : ℝ) ^ 3 *
      dirichletForm (jsvMatrix lam (idealHoleWeight lam))
        (jsvStationary lam (idealHoleWeight lam)) f := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hw_pos : ∀ u z, 0 < wStar u z := idealHoleWeight_pos hlam
  let P := jsvMatrix lam wStar; let π := jsvStationary lam wStar
  change _ ≤ 16 * (n : ℝ) ^ 3 * dirichletForm P π f
  have hP := (isStochasticMatrix_jsvMatrix hlam hw_pos).nonneg
  have hrev := isReversibleMeasure_jsvMatrix hlam hw_pos
  have hπ := jsvStationary_pos hlam hw_pos
  let Q := Σ p : Fin n × Fin n, NearPerfectMatching n p.1 p.2 × PerfectMatching n
  let cIF {u z : Fin n} (I : NearPerfectMatching n u z) (F : PerfectMatching n) : ℝ :=
    (matchingWeight lam I.1 / nearPerfectPartFn lam u z) *
      (matchingWeight lam F.1 / perfectPartFn lam)
  have hcIF_nn {u z : Fin n} (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
      0 ≤ cIF I F :=
    mul_nonneg (div_pos (matchingWeight_pos hlam I.1) (nearPerfectPartFn_pos hlam u z)).le
      (div_pos (matchingWeight_pos hlam F.1) (perfectPartFn_pos hlam)).le
  let γOf {u z : Fin n} (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
      SimpleTransitionPath P (MatchingSpace.nearPerfect I)
        (MatchingSpace.perfect (couplePerfect I F)) :=
    ⟨canonicalRoute I F, (isSimpleTransitionPath_iff _ _ _ _).mpr
      ⟨canonicalRoute_head? I F, canonicalRoute_getLast? I F, canonicalRoute_nodup I F,
        (canonicalRoute_isChain I F).imp fun {a b} hadj ↦
          ⟨hadj.ne, (jsvMatrix_pos_iff_of_ne hlam hw_pos hadj.ne).mpr hadj⟩⟩⟩
  have hpack (g : ∀ u z : Fin n, NearPerfectMatching n u z → PerfectMatching n → ℝ) :
      (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
        ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n, g u z I F) =
      ∑ q : Q, (1 / ((n : ℝ) ^ 2 + 1)) * g q.1.1 q.1.2 q.2.1 q.2.2 := by
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun z _ ↦ ?_
    rw [mul_sum]; refine (sum_congr rfl fun I _ ↦ mul_sum ..).trans ?_
    exact (Fintype.sum_prod_type (fun p : NearPerfectMatching n u z × PerfectMatching n ↦
      (1 / ((n : ℝ) ^ 2 + 1)) * g u z p.1 p.2)).symm
  have hpath_le {u z : Fin n} (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
      (f (MatchingSpace.nearPerfect I) - f (MatchingSpace.perfect (couplePerfect I F))) ^ 2 ≤
        (n : ℝ) * ∑ e ∈ undirectedTransitions P,
          (if usesUndirectedEdge (γOf I F) e then 1 else 0) * sym2SqDiff f e := by
    have hlen : (pathLen (γOf I F) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr <| by
      rw [pathLen_apply]; change (canonicalRoute I F).length - 1 ≤ n
      have := canonicalRoute_length_le I F; omega
    refine ((sq_sub_le_pathLen_mul_sum_undirectedTransitions hP (γOf I F) f).trans
      (mul_le_mul_of_nonneg_right hlen (sum_nonneg fun e _ ↦ sym2SqDiff_nonneg f e))).trans_eq ?_
    rw [sum_filter]; congr 1; refine sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring
  have hstep1 : (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
      ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n, cIF I F *
        (f (MatchingSpace.nearPerfect I) - f (MatchingSpace.perfect (couplePerfect I F))) ^ 2) ≤
      ∑ e ∈ undirectedTransitions P, ((n : ℝ) * ∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
        ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
          (if usesUndirectedEdge (γOf I F) e then cIF I F else 0)) * sym2SqDiff f e := by
    rw [hpack]
    refine (sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hpath_le q.2.1 q.2.2) (hcIF_nn q.2.1 q.2.2))
      (by positivity)).trans_eq ?_
    have hq (q : Q) : (1 / ((n : ℝ) ^ 2 + 1)) * (cIF q.2.1 q.2.2 * ((n : ℝ) *
        ∑ e ∈ undirectedTransitions P,
          (if usesUndirectedEdge (γOf q.2.1 q.2.2) e then 1 else 0) * sym2SqDiff f e)) =
        ∑ e ∈ undirectedTransitions P, (n : ℝ) * ((1 / ((n : ℝ) ^ 2 + 1)) *
          (if usesUndirectedEdge (γOf q.2.1 q.2.2) e then cIF q.2.1 q.2.2 else 0)) *
          sym2SqDiff f e := by
      rw [← mul_assoc, ← mul_assoc, mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring
    rw [sum_congr rfl fun q _ ↦ hq q, sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← sum_mul, ← mul_sum,
      ← hpack (fun u z I F ↦ if usesUndirectedEdge (γOf I F) e then cIF I F else 0)]
  have hstep2 (e : Sym2 (MatchingSpace n)) (he : e ∈ undirectedTransitions P) :
      ((n : ℝ) * ∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
        ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
          if usesUndirectedEdge (γOf I F) e then cIF I F else 0) ≤
      16 * (n : ℝ) ^ 3 * sym2Capacity P π e := by
    induction e using Sym2.ind with | _ α β =>
      have hab := (isUndirectedTransition_mk_iff hP hrev hπ α β).mp
        (mem_undirectedTransitions_iff.mp he)
      have hadj : IsJSVAdjacent α β := (jsvMatrix_pos_iff_of_ne hlam hw_pos hab.1).mp hab.2
      have hn_cast : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_ne_matchingSpace hab.1)
      have hind_le {u z : Fin n} (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
          (if usesUndirectedEdge (γOf I F) s(α, β) then cIF I F else 0) ≤
            (if (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail then cIF I F else 0) +
            (if (β, α) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail then cIF I F else 0) :=
        by
          have hw_nn := hcIF_nn I F
          by_cases hedge : usesUndirectedEdge (γOf I F) s(α, β)
          · simp only [hedge, ↓reduceIte]
            rw [usesUndirectedEdge_mk_iff, usesDirectedStep_iff, usesDirectedStep_iff,
              pathDirectedSteps_apply] at hedge
            change (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail ∨
              (β, α) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail at hedge
            rcases hedge with h1 | h2 <;> split_ifs <;> linarith
          · simp only [hedge, ↓reduceIte]; refine add_nonneg ?_ ?_ <;> (split_ifs <;> linarith)
      have hsum_split : (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
          ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
            if usesUndirectedEdge (γOf I F) s(α, β) then cIF I F else 0) ≤
          4 * (n : ℝ) * min (π α) (π β) := by
        have hinv_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2 + 1) := by positivity
        have hle := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin n))) ↦
          sum_le_sum fun z (_ : z ∈ (univ : Finset (Fin n))) ↦
            mul_le_mul_of_nonneg_left
              (sum_le_sum fun I (_ : I ∈ (univ : Finset (NearPerfectMatching n u z))) ↦
                sum_le_sum fun F (_ : F ∈ (univ : Finset (PerfectMatching n))) ↦ hind_le I F)
              hinv_nn
        have hrhs : (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) *
            ∑ I : NearPerfectMatching n u z, ∑ F : PerfectMatching n,
              ((if (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail
                then cIF I F else 0) +
               (if (β, α) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail
                then cIF I F else 0))) =
            (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) * ∑ I : NearPerfectMatching n u z,
              ∑ F ∈ Finset.univ.filter (fun F ↦
                  (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail), cIF I F) +
            (∑ u : Fin n, ∑ z : Fin n, (1 / ((n : ℝ) ^ 2 + 1)) * ∑ I : NearPerfectMatching n u z,
              ∑ F ∈ Finset.univ.filter (fun F ↦
                  (β, α) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail), cIF I F) := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun u _ ↦ ?_
          rw [← sum_add_distrib]; refine sum_congr rfl fun z _ ↦ ?_
          rw [← mul_add, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun I _ ↦ ?_
          rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        rw [hrhs] at hle
        have h1 : _ ≤ 2 * (n : ℝ) * min (π α) (π β) := holeTargetRouting_dirLoad_le hlam α β
        have h2 : _ ≤ 2 * (n : ℝ) * min (π β) (π α) := holeTargetRouting_dirLoad_le hlam β α
        rw [min_comm] at h2; linarith
      rw [sym2Capacity_mk_of_reversible hrev α β,
        jsvStationary_mul_jsvMatrix_of_adj hlam hw_pos hadj]
      refine (mul_le_mul_of_nonneg_left hsum_split (Nat.cast_nonneg n)).trans_eq ?_
      generalize min (π α) (π β) = m_ab; field_simp [hn_cast.ne']; ring
  refine (hstep1.trans (sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_right (hstep2 e he) (sym2SqDiff_nonneg f e))).trans_eq ?_
  rw [dirichletForm_eq_sum_undirectedTransitions hP f, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

end Papers.arxiv_2608_26599

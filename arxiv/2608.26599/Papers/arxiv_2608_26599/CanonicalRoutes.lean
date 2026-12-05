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

public import Mathlib.Data.Finset.SymmDiff
public import Papers.arxiv_2608_26599.BipartiteMatchings

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Alternating-Path Coupling and Canonical Routes

This module formalizes the deterministic augmenting-path decomposition of $I \oplus F$ for a
near-perfect matching $I \in \mathcal{N}(u, z)$ and a perfect matching $F \in \mathcal{P}$, the
weight-preserving coupling involution $\Phi(I, F) = (F \oplus \mathcal{A}, I \oplus \mathcal{A})$
and its marginal identity, the Jerrum–Sinclair–Vigoda (JSV) transition moves on `MatchingSpace n`,
and the canonical routing path $\gamma_{I, F}$ via right-hole-fixing slides followed by one final
edge addition under standard Lean axioms.

## Main declarations

* `altWalkLeft`, `altWalkRight`, `altPathLen`, `altPathFEdges`, `altPathIEdges`, `altPathEdges`:
  the deterministic alternating walk from `u` to `z` in $I \oplus F$ and its edge decomposition.
* `couplePerfect`, `coupleNearPerfect`, `coupleInvolution`, `coupleInvolution_involutive`,
  `matchingWeight_coupleInvolution`, `sum_couplePerfect_fiber`, `couple_I_J_marginal`:
  the augmenting-path coupling involution and marginal preservation.
* `IsAdditionMove`, `IsRightFixedSlideMove`, `IsLeftFixedSlideMove`, `IsJSVAdjacent`:
  transition adjacency of the Metropolis chain on perfect and near-perfect matchings.
* `routeRemovedIEdges`, `routeAddedFEdges`, `routeStep`, `canonicalRoute`,
  `canonicalRoute_isChain`, `canonicalRoute_nodup`, `mem_zip_tail_canonicalRoute_iff`:
  canonical path $\gamma_{I, F}$ from $I$ to $J = I \oplus \mathcal{A}$ and explicit step-by-step
  characterization of its transitions.

## Source correspondence

* `arXiv:2608.26599v1` (`main.tex`):
  * Metropolis transition moves (, lines 943–961)
  * Augmenting-path coupling lemma (, lines 1014–1022, 1120–1181)
  * Canonical routing path $\gamma_{I, F}$ (, lines 1024–1040)

## Formalization Notes

None.
-/

public section

open scoped symmDiff
open Finset Equiv

namespace Papers.arxiv_2608_26599

/-! ### Alternating-Path Walk and Augmenting-Path Decomposition -/

/-- Left vertices $a_0, a_1, \dots$ along the deterministic walk from `u` in $I \oplus F$,
following `F` from left to right and `I` from right to left until reaching `z`. -/
noncomputable def altWalkLeft {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : ℕ → Fin n
  | 0 => u
  | m + 1 =>
    let b := perfectMatchingEquivPerm n F (altWalkLeft I F m)
    if hb : b = z then altWalkLeft I F m else I.partnerRight hb

/-- Right vertices $b_1, b_2, \dots$ along the deterministic walk from `u` in $I \oplus F$,
given by $b_{m+1} = \sigma_F(a_m)$. -/
noncomputable def altWalkRight {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) : Fin n :=
  perfectMatchingEquivPerm n F (altWalkLeft I F m)

theorem altWalkRight_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) :
    altWalkRight I F m = perfectMatchingEquivPerm n F (altWalkLeft I F m) := by rfl

@[simp]
theorem altWalkLeft_zero {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : altWalkLeft I F 0 = u := by rfl

theorem altWalkLeft_succ {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) :
    altWalkLeft I F (m + 1) =
      if hb : altWalkRight I F m = z then altWalkLeft I F m else I.partnerRight hb := by rfl

theorem altWalkLeft_succ_of_ne {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ}
    (hm : altWalkRight I F m ≠ z) : altWalkLeft I F (m + 1) = I.partnerRight hm := by
  rw [altWalkLeft_succ]; split_ifs with h
  · exact absurd h hm
  · rfl

private theorem altWalkLeft_ne_u_of_prev {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ}
    (hm : 1 ≤ m) (hprev : ∀ j < m, altWalkRight I F j ≠ z) : altWalkLeft I F m ≠ u := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨m', rfl⟩
  rw [altWalkLeft_succ_of_ne I F (hprev m' (Nat.lt_succ_self m'))]
  exact I.partnerRight_ne _

private theorem altWalkLeft_inj_of_lt {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    ∀ m : ℕ, (∀ j < m, altWalkRight I F j ≠ z) →
      ∀ i ≤ m, ∀ j ≤ m, altWalkLeft I F i = altWalkLeft I F j → i = j
  | 0, _, i, hi, j, hj, _ => by omega
  | m + 1, hprev, i, hi, j, hj, heq => by
    have hprev' : ∀ r < m, altWalkRight I F r ≠ z :=
      fun r hr ↦ hprev r (Nat.lt_succ_of_lt hr)
    have hlast : ∀ r ≤ m, altWalkLeft I F r ≠ altWalkLeft I F (m + 1) := by
      intro r hr heq_r
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact altWalkLeft_ne_u_of_prev I F (Nat.succ_pos m) hprev heq_r.symm
      · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrpos) with ⟨r', rfl⟩
        have hr'' : r' < m := Nat.lt_of_succ_le hr
        have hrr := hprev' r' hr''
        have hrm := hprev m (Nat.lt_succ_self m)
        rw [altWalkLeft_succ_of_ne I F hrr, altWalkLeft_succ_of_ne I F hrm] at heq_r
        have hmem : (I.partnerRight hrr, altWalkRight I F m) ∈ I.1 := by
          rw [heq_r]; exact I.partnerRight_mem hrm
        have hrb : altWalkRight I F r' = altWalkRight I F m := by
          rw [← I.partnerLeft_partnerRight hrr]; exact I.partnerLeft_eq_of_mem hmem
        have := altWalkLeft_inj_of_lt I F m hprev' r' (Nat.le_of_lt hr'') m le_rfl
          ((perfectMatchingEquivPerm n F).injective hrb)
        omega
    rcases Nat.of_le_succ hi with hi_le | rfl
    · rcases Nat.of_le_succ hj with hj_le | rfl
      · exact altWalkLeft_inj_of_lt I F m hprev' i hi_le j hj_le heq
      · exact absurd heq (hlast i hi_le)
    · rcases Nat.of_le_succ hj with hj_le | rfl
      · exact absurd heq.symm (hlast j hj_le)
      · rfl

theorem exists_altWalkRight_eq_z {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    ∃ k < n, altWalkRight I F k = z := by
  by_contra h; push Not at h
  have hinj : Set.InjOn (altWalkLeft I F) ↑(Finset.range (n + 1)) := by
    intro i hi j hj heq; rw [Finset.coe_range, Set.mem_Iio] at hi hj
    exact altWalkLeft_inj_of_lt I F n h i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj) heq
  have hcard : ((Finset.range (n + 1)).image (altWalkLeft I F)).card ≤ Fintype.card (Fin n) :=
    card_le_univ _
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_fin] at hcard; omega

/-- Number of `I`-edges $k < n$ on the unique augmenting path $\mathcal{A}$ from `u` to `z`
in $I \oplus F$ (so $\mathcal{A}$ has $k + 1$ edges of $F$ and $k$ edges of $I$). -/
noncomputable def altPathLen {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : ℕ :=
  Nat.find (exists_altWalkRight_eq_z I F)

theorem altPathLen_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    altPathLen I F = Nat.find (exists_altWalkRight_eq_z I F) := by rfl

theorem altPathLen_lt {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : altPathLen I F < n :=
  (Nat.find_spec (exists_altWalkRight_eq_z I F)).1

@[simp]
theorem altWalkRight_altPathLen {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    altWalkRight I F (altPathLen I F) = z :=
  (Nat.find_spec (exists_altWalkRight_eq_z I F)).2

theorem altWalkRight_ne_z_of_lt {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {j : ℕ}
    (hj : j < altPathLen I F) : altWalkRight I F j ≠ z :=
  fun h ↦ Nat.find_min (exists_altWalkRight_eq_z I F) hj ⟨lt_trans hj (altPathLen_lt I F), h⟩

theorem altWalkLeft_ne_u_of_pos {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ altPathLen I F) : altWalkLeft I F m ≠ u :=
  altWalkLeft_ne_u_of_prev I F hm_pos fun _ hj ↦
    altWalkRight_ne_z_of_lt I F (lt_of_lt_of_le hj hm_le)

theorem altWalkLeft_injOn {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    Set.InjOn (altWalkLeft I F) {i | i ≤ altPathLen I F} :=
  fun _ hi _ hj heq ↦ altWalkLeft_inj_of_lt I F (altPathLen I F)
    (fun _ hr ↦ altWalkRight_ne_z_of_lt I F hr) _ hi _ hj heq

theorem altWalkRight_injOn {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    Set.InjOn (altWalkRight I F) {i | i ≤ altPathLen I F} :=
  fun _ hi _ hj heq ↦ altWalkLeft_injOn I F hi hj ((perfectMatchingEquivPerm n F).injective heq)

/-- The `F`-edges $(a_i, b_{i+1})$ for $0 \le i \le k$ along the augmenting path $\mathcal{A}$. -/
noncomputable def altPathFEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : Finset (Fin n × Fin n) :=
  (Finset.range (altPathLen I F + 1)).image fun i ↦ (altWalkLeft I F i, altWalkRight I F i)

theorem altPathFEdges_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    altPathFEdges I F =
      (Finset.range (altPathLen I F + 1)).image
        fun i ↦ (altWalkLeft I F i, altWalkRight I F i) := by rfl

/-- The `I`-edges $(a_{i+1}, b_{i+1})$ for $0 \le i < k$ along the augmenting path $\mathcal{A}$. -/
noncomputable def altPathIEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : Finset (Fin n × Fin n) :=
  (Finset.range (altPathLen I F)).image fun i ↦ (altWalkLeft I F (i + 1), altWalkRight I F i)

theorem altPathIEdges_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    altPathIEdges I F =
      (Finset.range (altPathLen I F)).image
        fun i ↦ (altWalkLeft I F (i + 1), altWalkRight I F i) := by rfl

/-- The edge set of the unique augmenting path $\mathcal{A}$ from `u` to `z` in $I \oplus F$. -/
noncomputable def altPathEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : Finset (Fin n × Fin n) :=
  altPathFEdges I F ∪ altPathIEdges I F

theorem altPathEdges_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    altPathEdges I F = altPathFEdges I F ∪ altPathIEdges I F := by rfl

theorem altPathFEdges_subset_F {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : altPathFEdges I F ⊆ F.1 := by
  intro e he; rcases mem_image.mp he with ⟨i, _, rfl⟩
  exact perfectMatchingEquivPerm_apply_mem F _

theorem altPathIEdges_subset_I {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : altPathIEdges I F ⊆ I.1 := by
  intro e he; rcases mem_image.mp he with ⟨i, hi, rfl⟩
  rw [altWalkLeft_succ_of_ne I F (altWalkRight_ne_z_of_lt I F (mem_range.mp hi))]
  exact I.partnerRight_mem _

theorem disjoint_altPathFEdges_I {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    Disjoint (altPathFEdges I F) I.1 := by
  rw [Finset.disjoint_left]; intro e heF heI; rcases mem_image.mp heF with ⟨i, hi, rfl⟩
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi)) with hilt | heq_k
  · have heI' : (altWalkLeft I F (i + 1), altWalkRight I F i) ∈ I.1 := by
      rw [altWalkLeft_succ_of_ne I F (altWalkRight_ne_z_of_lt I F hilt)]
      exact I.partnerRight_mem _
    have := altWalkLeft_injOn I F (Nat.le_of_lt hilt) (Nat.succ_le_of_lt hilt)
      (congrArg Prod.fst (I.isMatching.eq_of_snd_eq heI heI' rfl))
    omega
  · rw [heq_k, altWalkRight_altPathLen] at heI; exact (I.avoids_holes heI).2 rfl

theorem disjoint_altPathIEdges_F {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    Disjoint (altPathIEdges I F) F.1 := by
  rw [Finset.disjoint_left]; intro e heI heF; rcases mem_image.mp heI with ⟨i, hi, rfl⟩
  have hi' := mem_range.mp hi
  have := altWalkLeft_injOn I F (Nat.succ_le_of_lt hi') (Nat.le_of_lt hi')
    (congrArg Prod.fst (F.isMatching.eq_of_snd_eq heF (perfectMatchingEquivPerm_apply_mem F _) rfl))
  omega

theorem disjoint_altPathFEdges_altPathIEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    Disjoint (altPathFEdges I F) (altPathIEdges I F) :=
  (disjoint_altPathFEdges_I I F).mono_right (altPathIEdges_subset_I I F)

@[simp]
theorem altPathFEdges_card {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (altPathFEdges I F).card = altPathLen I F + 1 := by
  rw [altPathFEdges_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  exact altWalkLeft_injOn I F (Nat.lt_succ_iff.mp (mem_range.mp hi))
    (Nat.lt_succ_iff.mp (mem_range.mp hj)) (Prod.mk.inj heq).1

@[simp]
theorem altPathIEdges_card {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (altPathIEdges I F).card = altPathLen I F := by
  rw [altPathIEdges_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj heq
  exact altWalkRight_injOn I F (Nat.le_of_lt (mem_range.mp hi))
    (Nat.le_of_lt (mem_range.mp hj)) (Prod.mk.inj heq).2

theorem altPathEdges_subset_symmDiff {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    altPathEdges I F ⊆ I.1 ∆ F.1 := by
  intro e he; rcases mem_union.mp he with heF | heI
  · exact mem_symmDiff.mpr (Or.inr ⟨altPathFEdges_subset_F I F heF,
      Finset.disjoint_left.mp (disjoint_altPathFEdges_I I F) heF⟩)
  · exact mem_symmDiff.mpr (Or.inl ⟨altPathIEdges_subset_I I F heI,
      Finset.disjoint_left.mp (disjoint_altPathIEdges_F I F) heI⟩)

theorem I_symmDiff_altPathEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    I.1 ∆ altPathEdges I F = (I.1 \ altPathIEdges I F) ∪ altPathFEdges I F := by
  ext e; simp only [mem_symmDiff, altPathEdges, mem_union, mem_sdiff]
  by_cases hI : e ∈ I.1
  · have hPF := Finset.disjoint_right.mp (disjoint_altPathFEdges_I I F) hI; simp [hI, hPF]
  · have hPI : e ∉ altPathIEdges I F := fun h ↦ hI (altPathIEdges_subset_I I F h)
    simp [hI, hPI]

theorem F_symmDiff_altPathEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    F.1 ∆ altPathEdges I F = (F.1 \ altPathFEdges I F) ∪ altPathIEdges I F := by
  ext e; simp only [mem_symmDiff, altPathEdges, mem_union, mem_sdiff]
  by_cases hF : e ∈ F.1
  · have hPI := Finset.disjoint_right.mp (disjoint_altPathIEdges_F I F) hF; simp [hF, hPI]
  · have hPF : e ∉ altPathFEdges I F := fun h ↦ hF (altPathFEdges_subset_F I F h)
    simp [hF, hPF]

private theorem left_endpoints_altPathFEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (altPathFEdges I F).image Prod.fst = insert u ((altPathIEdges I F).image Prod.fst) := by
  ext v; simp only [altPathFEdges, altPathIEdges, mem_image, mem_range, mem_insert]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact Or.inl rfl
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hipos) with ⟨i', rfl⟩
      exact Or.inr ⟨_, ⟨i', Nat.lt_of_succ_lt_succ hi, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨0, Nat.succ_pos _, rfl⟩, rfl⟩
    · exact ⟨_, ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩, rfl⟩

private theorem right_endpoints_altPathFEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (altPathFEdges I F).image Prod.snd = insert z ((altPathIEdges I F).image Prod.snd) := by
  ext w; simp only [altPathFEdges, altPathIEdges, mem_image, mem_range, mem_insert]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · exact Or.inr ⟨_, ⟨i, hilt, rfl⟩, rfl⟩
    · exact Or.inl (altWalkRight_altPathLen I F)
  · rintro (rfl | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨altPathLen I F, Nat.lt_succ_self _, rfl⟩, altWalkRight_altPathLen I F⟩
    · exact ⟨_, ⟨i, Nat.lt_succ_of_lt hi, rfl⟩, rfl⟩

/-! ### Augmenting-Path Coupling Involution and Marginal Identity -/

/-- Coupled perfect matching $J := I \oplus \mathcal{A}$ obtained by switching the unique
$u$--$z$ augmenting path $\mathcal{A}$ of $I \oplus F$ inside $I$. -/
noncomputable def couplePerfect {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : PerfectMatching n :=
  ⟨I.1 ∆ altPathEdges I F,
    by
      rw [I_symmDiff_altPathEdges]
      refine (I.isMatching.mono sdiff_subset).union_of_disjoint
        (F.isMatching.mono (altPathFEdges_subset_F I F)) ?_ ?_
      · intro a ha b hb hfst
        have hbL : b.1 ∈ insert u ((altPathIEdges I F).image Prod.fst) := by
          rw [← left_endpoints_altPathFEdges]; exact mem_image_of_mem _ hb
        rcases mem_insert.mp hbL with hbu | hbI
        · exact (I.avoids_holes (mem_sdiff.mp ha).1).1 (hfst.trans hbu)
        · rcases mem_image.mp hbI with ⟨c, hcI, hcb⟩
          exact (mem_sdiff.mp ha).2 ((I.isMatching.eq_of_fst_eq (mem_sdiff.mp ha).1
            (altPathIEdges_subset_I I F hcI) (hfst.trans hcb.symm)) ▸ hcI)
      · intro a ha b hb hsnd
        have hbR : b.2 ∈ insert z ((altPathIEdges I F).image Prod.snd) := by
          rw [← right_endpoints_altPathFEdges]; exact mem_image_of_mem _ hb
        rcases mem_insert.mp hbR with hbz | hbI
        · exact (I.avoids_holes (mem_sdiff.mp ha).1).2 (hsnd.trans hbz)
        · rcases mem_image.mp hbI with ⟨c, hcI, hcb⟩
          exact (mem_sdiff.mp ha).2 ((I.isMatching.eq_of_snd_eq (mem_sdiff.mp ha).1
            (altPathIEdges_subset_I I F hcI) (hsnd.trans hcb.symm)) ▸ hcI),
    by
      rw [I_symmDiff_altPathEdges, card_union_of_disjoint
        ((disjoint_altPathFEdges_I I F).symm.mono_left sdiff_subset),
        card_sdiff_of_subset (altPathIEdges_subset_I I F), I.card_eq,
        altPathIEdges_card, altPathFEdges_card]
      have hk := altPathLen_lt I F; omega⟩

@[simp]
theorem couplePerfect_edges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (couplePerfect I F).1 = I.1 ∆ altPathEdges I F := by rfl

/-- Coupled near-perfect matching $I' := F \oplus \mathcal{A}$ obtained by switching the unique
$u$--$z$ augmenting path $\mathcal{A}$ of $I \oplus F$ inside $F$. -/
noncomputable def coupleNearPerfect {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : NearPerfectMatching n u z :=
  ⟨F.1 ∆ altPathEdges I F,
    by
      rw [F_symmDiff_altPathEdges]
      refine (F.isMatching.mono sdiff_subset).union_of_disjoint
        (I.isMatching.mono (altPathIEdges_subset_I I F)) ?_ ?_
      · intro a ha b hb hfst
        have hbF : b.1 ∈ (altPathFEdges I F).image Prod.fst := by
          rw [left_endpoints_altPathFEdges]; exact mem_insert_of_mem (mem_image_of_mem _ hb)
        rcases mem_image.mp hbF with ⟨c, hcF, hcb⟩
        exact (mem_sdiff.mp ha).2 ((F.isMatching.eq_of_fst_eq (mem_sdiff.mp ha).1
          (altPathFEdges_subset_F I F hcF) (hfst.trans hcb.symm)) ▸ hcF)
      · intro a ha b hb hsnd
        have hbF : b.2 ∈ (altPathFEdges I F).image Prod.snd := by
          rw [right_endpoints_altPathFEdges]; exact mem_insert_of_mem (mem_image_of_mem _ hb)
        rcases mem_image.mp hbF with ⟨c, hcF, hcb⟩
        exact (mem_sdiff.mp ha).2 ((F.isMatching.eq_of_snd_eq (mem_sdiff.mp ha).1
          (altPathFEdges_subset_F I F hcF) (hsnd.trans hcb.symm)) ▸ hcF),
    by
      rw [F_symmDiff_altPathEdges, card_union_of_disjoint
        ((disjoint_altPathIEdges_F I F).symm.mono_left sdiff_subset),
        card_sdiff_of_subset (altPathFEdges_subset_F I F), F.card_eq,
        altPathFEdges_card, altPathIEdges_card]
      have hk := altPathLen_lt I F; omega,
    by
      intro e he; rw [F_symmDiff_altPathEdges] at he
      rcases mem_union.mp he with heF | heI
      · refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hu : u ∈ (altPathFEdges I F).image Prod.fst := by
            rw [left_endpoints_altPathFEdges]; exact mem_insert_self u _
          rcases mem_image.mp hu with ⟨c, hcF, hcu⟩
          exact (mem_sdiff.mp heF).2 ((F.isMatching.eq_of_fst_eq (mem_sdiff.mp heF).1
            (altPathFEdges_subset_F I F hcF) (h1.trans hcu.symm)) ▸ hcF)
        · have hz : z ∈ (altPathFEdges I F).image Prod.snd := by
            rw [right_endpoints_altPathFEdges]; exact mem_insert_self z _
          rcases mem_image.mp hz with ⟨c, hcF, hcz⟩
          exact (mem_sdiff.mp heF).2 ((F.isMatching.eq_of_snd_eq (mem_sdiff.mp heF).1
            (altPathFEdges_subset_F I F hcF) (h2.trans hcz.symm)) ▸ hcF)
      · exact I.avoids_holes (altPathIEdges_subset_I I F heI)⟩

@[simp]
theorem coupleNearPerfect_edges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (coupleNearPerfect I F).1 = F.1 ∆ altPathEdges I F := by rfl

private theorem altWalkLeft_coupleInvolution {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    ∀ m ≤ altPathLen I F,
      altWalkLeft (coupleNearPerfect I F) (couplePerfect I F) m = altWalkLeft I F m
  | 0, _ => rfl
  | m + 1, hm => by
    have hm' : m ≤ altPathLen I F := Nat.le_of_succ_le hm
    have hFmem : (altWalkLeft I F m, altWalkRight I F m) ∈ (couplePerfect I F).1 := by
      rw [couplePerfect_edges, I_symmDiff_altPathEdges]
      exact mem_union_right _ (mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_of_le hm'), rfl⟩)
    have hR : altWalkRight (coupleNearPerfect I F) (couplePerfect I F) m =
        altWalkRight I F m := by
      rw [altWalkRight_def, altWalkLeft_coupleInvolution I F m hm']
      exact (mem_iff_perfectMatchingEquivPerm_eq _ _ _).mp hFmem
    have hne : altWalkRight (coupleNearPerfect I F) (couplePerfect I F) m ≠ z := by
      rw [hR]; exact altWalkRight_ne_z_of_lt I F (Nat.lt_of_succ_le hm)
    have hImem : (altWalkLeft I F (m + 1),
        altWalkRight (coupleNearPerfect I F) (couplePerfect I F) m) ∈
        (coupleNearPerfect I F).1 := by
      rw [hR, coupleNearPerfect_edges, F_symmDiff_altPathEdges]
      exact mem_union_right _ (mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_of_succ_le hm), rfl⟩)
    rw [altWalkLeft_succ_of_ne _ _ hne]
    exact NearPerfectMatching.partnerRight_eq_of_mem _ hImem

private theorem altWalkRight_coupleInvolution {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ}
    (hm : m ≤ altPathLen I F) :
    altWalkRight (coupleNearPerfect I F) (couplePerfect I F) m = altWalkRight I F m := by
  have hFmem : (altWalkLeft I F m, altWalkRight I F m) ∈ (couplePerfect I F).1 := by
    rw [couplePerfect_edges, I_symmDiff_altPathEdges]
    exact mem_union_right _ (mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩)
  rw [altWalkRight_def, altWalkLeft_coupleInvolution I F m hm]
  exact (mem_iff_perfectMatchingEquivPerm_eq _ _ _).mp hFmem

theorem altPathLen_coupleInvolution {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    altPathLen (coupleNearPerfect I F) (couplePerfect I F) = altPathLen I F := by
  apply le_antisymm
  · exact Nat.find_min' _ ⟨altPathLen_lt I F,
      by rw [altWalkRight_coupleInvolution I F le_rfl, altWalkRight_altPathLen]⟩
  · by_contra hlt; push Not at hlt
    have hspec := altWalkRight_altPathLen (coupleNearPerfect I F) (couplePerfect I F)
    rw [altWalkRight_coupleInvolution I F (Nat.le_of_lt hlt)] at hspec
    exact altWalkRight_ne_z_of_lt I F hlt hspec

theorem altPathEdges_coupleInvolution {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    altPathEdges (coupleNearPerfect I F) (couplePerfect I F) = altPathEdges I F := by
  have hk := altPathLen_coupleInvolution I F
  rw [altPathEdges_def, altPathEdges_def]; congr 1
  · simp only [altPathFEdges_def, hk]
    refine Finset.image_congr fun m hm ↦ ?_
    have hm' := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [altWalkLeft_coupleInvolution I F m hm', altWalkRight_coupleInvolution I F hm']
  · simp only [altPathIEdges_def, hk]
    refine Finset.image_congr fun m hm ↦ ?_
    have hm' := mem_range.mp hm
    rw [altWalkLeft_coupleInvolution I F (m + 1) (Nat.succ_le_of_lt hm'),
      altWalkRight_coupleInvolution I F (Nat.le_of_lt hm')]

/-- Augmenting-path coupling involution $\Phi(I, F) = (F \oplus \mathcal{A}, I \oplus \mathcal{A})$
on $\mathcal{N}(u, z) \times \mathcal{P}$. -/
noncomputable def coupleInvolution {n : ℕ} (u z : Fin n) :
    NearPerfectMatching n u z × PerfectMatching n →
      NearPerfectMatching n u z × PerfectMatching n :=
  fun p ↦ (coupleNearPerfect p.1 p.2, couplePerfect p.1 p.2)

theorem coupleInvolution_def {n : ℕ} (u z : Fin n) :
    coupleInvolution u z = fun p ↦ (coupleNearPerfect p.1 p.2, couplePerfect p.1 p.2) := by rfl

@[simp]
theorem coupleInvolution_apply {n : ℕ} (u z : Fin n)
    (p : NearPerfectMatching n u z × PerfectMatching n) :
    coupleInvolution u z p = (coupleNearPerfect p.1 p.2, couplePerfect p.1 p.2) := by rfl

theorem coupleInvolution_involutive {n : ℕ} (u z : Fin n) :
    Function.Involutive (coupleInvolution u z) := by
  rintro ⟨I, F⟩; ext1
  · apply NearPerfectMatching.ext
    change (coupleNearPerfect (coupleNearPerfect I F) (couplePerfect I F)).1 = I.1
    rw [coupleNearPerfect_edges, couplePerfect_edges, altPathEdges_coupleInvolution,
      symmDiff_symmDiff_cancel_right]
  · apply PerfectMatching.ext
    change (couplePerfect (coupleNearPerfect I F) (couplePerfect I F)).1 = F.1
    rw [couplePerfect_edges, coupleNearPerfect_edges, altPathEdges_coupleInvolution,
      symmDiff_symmDiff_cancel_right]

theorem coupleInvolution_bijective {n : ℕ} (u z : Fin n) :
    Function.Bijective (coupleInvolution u z) :=
  (coupleInvolution_involutive u z).bijective

private theorem finset_count_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    Multiset.count x s.val = if x ∈ s then 1 else 0 := by
  by_cases hx : x ∈ s
  · simp [hx, Multiset.count_eq_one_of_mem s.nodup hx]
  · simp [hx]

theorem coupleInvolution_val_add {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (coupleNearPerfect I F).1.val + (couplePerfect I F).1.val = I.1.val + F.1.val := by
  ext e
  simp only [Multiset.count_add, finset_count_val, coupleNearPerfect_edges,
    couplePerfect_edges, I_symmDiff_altPathEdges, F_symmDiff_altPathEdges,
    mem_union, mem_sdiff]
  by_cases hPF : e ∈ altPathFEdges I F
  · simp [hPF, altPathFEdges_subset_F I F hPF,
      Finset.disjoint_left.mp (disjoint_altPathFEdges_I I F) hPF,
      Finset.disjoint_left.mp (disjoint_altPathFEdges_altPathIEdges I F) hPF]
  · by_cases hPI : e ∈ altPathIEdges I F
    · simp [hPF, hPI, altPathIEdges_subset_I I F hPI,
        Finset.disjoint_left.mp (disjoint_altPathIEdges_F I F) hPI]
    · by_cases hI : e ∈ I.1 <;> by_cases hF : e ∈ F.1 <;> simp [hPF, hPI, hI, hF]

theorem matchingWeight_coupleInvolution {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {u z : Fin n} (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    matchingWeight lam (coupleNearPerfect I F).1 *
        matchingWeight lam (couplePerfect I F).1 =
      matchingWeight lam I.1 * matchingWeight lam F.1 :=
  matchingWeight_mul_eq_of_val_add lam (coupleInvolution_val_add I F)

/-- Unnormalized fiber sum identity for `couplePerfect`: summing $\lambda(I)\lambda(F)$ over all
pairs $(I, F) \in \mathcal{N}(u, z) \times \mathcal{P}$ with $I \oplus \mathcal{A} = J_0$ yields
$Z_{uz} \lambda(J_0)$. -/
theorem sum_couplePerfect_fiber {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {u z : Fin n} (J₀ : PerfectMatching n) :
    ∑ p ∈ Finset.univ.filter
        (fun p : NearPerfectMatching n u z × PerfectMatching n ↦ couplePerfect p.1 p.2 = J₀),
      matchingWeight lam p.1.1 * matchingWeight lam p.2.1 =
    nearPerfectPartFn lam u z * matchingWeight lam J₀.1 := by
  rw [nearPerfectPartFn_def, Finset.sum_mul]
  refine Finset.sum_bij (fun p _ ↦ coupleNearPerfect p.1 p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    exact (coupleInvolution_bijective u z).1
      (Prod.ext heq ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm))
  · intro I' _
    refine ⟨coupleInvolution u z (I', J₀), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact congrArg Prod.snd (coupleInvolution_involutive u z (I', J₀))
    · exact congrArg Prod.fst (coupleInvolution_involutive u z (I', J₀))
  · intro p hp; rw [← matchingWeight_coupleInvolution lam p.1 p.2, (mem_filter.mp hp).2]

/-- Marginal preservation of the augmenting-path coupling: when $(I, F)$ is distributed according
to the product law $\pi_{uz} \otimes \pi_\emptyset$, the coupled perfect matching
$J = I \oplus \mathcal{A}$ has marginal distribution $\pi_\emptyset$. -/
theorem couple_I_J_marginal {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) {u z : Fin n} (J₀ : PerfectMatching n) :
    ∑ p ∈ Finset.univ.filter
        (fun p : NearPerfectMatching n u z × PerfectMatching n ↦ couplePerfect p.1 p.2 = J₀),
      (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) *
        (matchingWeight lam p.2.1 / perfectPartFn lam) =
    matchingWeight lam J₀.1 / perfectPartFn lam := by
  have hZuz : nearPerfectPartFn lam u z ≠ 0 := (nearPerfectPartFn_pos hlam u z).ne'
  have hrew : ∀ p : NearPerfectMatching n u z × PerfectMatching n,
      (matchingWeight lam p.1.1 / nearPerfectPartFn lam u z) *
        (matchingWeight lam p.2.1 / perfectPartFn lam) =
      (matchingWeight lam p.1.1 * matchingWeight lam p.2.1) *
        (nearPerfectPartFn lam u z * perfectPartFn lam)⁻¹ := fun _ ↦ by
    rw [div_mul_div_comm, div_eq_mul_inv]
  simp_rw [hrew, ← Finset.sum_mul, sum_couplePerfect_fiber]
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ hZuz]

/-! ### JSV Metropolis Transitions and Canonical Routing Paths -/

/-- Addition move in the Metropolis chain: filling the hole edge `(u, z)` of `M ∈ 𝒩(u, z)` to
reach `M.insertHole ∈ 𝒫`. -/
def IsAdditionMove {n : ℕ} (s₁ s₂ : MatchingSpace n) : Prop :=
  ∃ (u z : Fin n) (M : NearPerfectMatching n u z),
    s₁ = MatchingSpace.nearPerfect M ∧ s₂ = MatchingSpace.perfect M.insertHole

theorem isAdditionMove_def {n : ℕ} (s₁ s₂ : MatchingSpace n) :
    IsAdditionMove s₁ s₂ ↔
      ∃ (u z : Fin n) (M : NearPerfectMatching n u z),
        s₁ = MatchingSpace.nearPerfect M ∧ s₂ = MatchingSpace.perfect M.insertHole := by rfl

/-- Slide move fixing the right hole `z`: replacing `(x, a) ∈ M₁` with `(v, a)` to move from
`M₁ ∈ 𝒩(v, z)` to `M₂ ∈ 𝒩(x, z)`. -/
def IsRightFixedSlideMove {n : ℕ} (s₁ s₂ : MatchingSpace n) : Prop :=
  ∃ (v x a z : Fin n) (M₁ : NearPerfectMatching n v z) (M₂ : NearPerfectMatching n x z),
    (x, a) ∈ M₁.1 ∧ M₂.1 = insert (v, a) (M₁.1.erase (x, a)) ∧
      s₁ = MatchingSpace.nearPerfect M₁ ∧ s₂ = MatchingSpace.nearPerfect M₂

theorem isRightFixedSlideMove_def {n : ℕ} (s₁ s₂ : MatchingSpace n) :
    IsRightFixedSlideMove s₁ s₂ ↔
      ∃ (v x a z : Fin n) (M₁ : NearPerfectMatching n v z) (M₂ : NearPerfectMatching n x z),
        (x, a) ∈ M₁.1 ∧ M₂.1 = insert (v, a) (M₁.1.erase (x, a)) ∧
          s₁ = MatchingSpace.nearPerfect M₁ ∧ s₂ = MatchingSpace.nearPerfect M₂ := by rfl

/-- Slide move fixing the left hole `u`: replacing `(x, y) ∈ M₁` with `(x, v)` to move from
`M₁ ∈ 𝒩(u, v)` to `M₂ ∈ 𝒩(u, y)`. -/
def IsLeftFixedSlideMove {n : ℕ} (s₁ s₂ : MatchingSpace n) : Prop :=
  ∃ (u v x y : Fin n) (M₁ : NearPerfectMatching n u v) (M₂ : NearPerfectMatching n u y),
    (x, y) ∈ M₁.1 ∧ M₂.1 = insert (x, v) (M₁.1.erase (x, y)) ∧
      s₁ = MatchingSpace.nearPerfect M₁ ∧ s₂ = MatchingSpace.nearPerfect M₂

theorem isLeftFixedSlideMove_def {n : ℕ} (s₁ s₂ : MatchingSpace n) :
    IsLeftFixedSlideMove s₁ s₂ ↔
      ∃ (u v x y : Fin n) (M₁ : NearPerfectMatching n u v) (M₂ : NearPerfectMatching n u y),
        (x, y) ∈ M₁.1 ∧ M₂.1 = insert (x, v) (M₁.1.erase (x, y)) ∧
          s₁ = MatchingSpace.nearPerfect M₁ ∧ s₂ = MatchingSpace.nearPerfect M₂ := by rfl

/-- Symmetric adjacency relation $M \sim M'$ of the Metropolis chain on `MatchingSpace n`. -/
def IsJSVAdjacent {n : ℕ} (s₁ s₂ : MatchingSpace n) : Prop :=
  IsAdditionMove s₁ s₂ ∨ IsAdditionMove s₂ s₁ ∨
    IsRightFixedSlideMove s₁ s₂ ∨ IsLeftFixedSlideMove s₁ s₂

theorem isJSVAdjacent_def {n : ℕ} (s₁ s₂ : MatchingSpace n) :
    IsJSVAdjacent s₁ s₂ ↔
      IsAdditionMove s₁ s₂ ∨ IsAdditionMove s₂ s₁ ∨
        IsRightFixedSlideMove s₁ s₂ ∨ IsLeftFixedSlideMove s₁ s₂ := by rfl

theorem IsRightFixedSlideMove.symm {n : ℕ} {s₁ s₂ : MatchingSpace n}
    (h : IsRightFixedSlideMove s₁ s₂) : IsRightFixedSlideMove s₂ s₁ := by
  rcases h with ⟨v, x, a, z, M₁, M₂, hxa, hM₂, rfl, rfl⟩
  refine ⟨x, v, a, z, M₂, M₁, ?_, ?_, rfl, rfl⟩
  · rw [hM₂]; exact mem_insert_self _ _
  · have hxv : x ≠ v := (M₁.avoids_holes hxa).1
    have hv_not : (v, a) ∉ M₁.1 := fun h' ↦ (M₁.avoids_holes h').1 rfl
    ext e; rw [hM₂]
    by_cases he : e = (x, a)
    · subst he; simp [hxa, hxv]
    · by_cases he' : e = (v, a)
      · subst he'; simp [he, hv_not]
      · simp [he, he']

theorem IsLeftFixedSlideMove.symm {n : ℕ} {s₁ s₂ : MatchingSpace n}
    (h : IsLeftFixedSlideMove s₁ s₂) : IsLeftFixedSlideMove s₂ s₁ := by
  rcases h with ⟨u, v, x, y, M₁, M₂, hxy, hM₂, rfl, rfl⟩
  refine ⟨u, y, x, v, M₂, M₁, ?_, ?_, rfl, rfl⟩
  · rw [hM₂]; exact mem_insert_self _ _
  · have hyv : y ≠ v := (M₁.avoids_holes hxy).2
    have hv_not : (x, v) ∉ M₁.1 := fun h' ↦ (M₁.avoids_holes h').2 rfl
    ext e; rw [hM₂]
    by_cases he : e = (x, y)
    · subst he; simp [hxy, hyv]
    · by_cases he' : e = (x, v)
      · subst he'; simp [he, hv_not]
      · simp [he, he']

theorem IsJSVAdjacent.symm {n : ℕ} {s₁ s₂ : MatchingSpace n}
    (h : IsJSVAdjacent s₁ s₂) : IsJSVAdjacent s₂ s₁ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- Prefix of `I`-edges $(a_{j+1}, b_{j+1})$ for $0 \le j < m$ removed by step `m` of the
canonical path from $I$ to $J$. -/
noncomputable def routeRemovedIEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) :
    Finset (Fin n × Fin n) :=
  (Finset.range m).image fun j ↦ (altWalkLeft I F (j + 1), altWalkRight I F j)

theorem routeRemovedIEdges_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) :
    routeRemovedIEdges I F m =
      (Finset.range m).image fun j ↦ (altWalkLeft I F (j + 1), altWalkRight I F j) := by rfl

/-- Prefix of `F`-edges $(a_j, b_{j+1})$ for $0 \le j < m$ inserted by step `m` of the
canonical path from $I$ to $J$. -/
noncomputable def routeAddedFEdges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) :
    Finset (Fin n × Fin n) :=
  (Finset.range m).image fun j ↦ (altWalkLeft I F j, altWalkRight I F j)

theorem routeAddedFEdges_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) :
    routeAddedFEdges I F m =
      (Finset.range m).image fun j ↦ (altWalkLeft I F j, altWalkRight I F j) := by rfl

@[simp]
theorem routeRemovedIEdges_zero {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    routeRemovedIEdges I F 0 = ∅ := by simp [routeRemovedIEdges]

@[simp]
theorem routeAddedFEdges_zero {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    routeAddedFEdges I F 0 = ∅ := by simp [routeAddedFEdges]

theorem routeRemovedIEdges_succ {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) :
    routeRemovedIEdges I F (m + 1) =
      insert (altWalkLeft I F (m + 1), altWalkRight I F m) (routeRemovedIEdges I F m) := by
  rw [routeRemovedIEdges, routeRemovedIEdges, Finset.range_add_one, Finset.image_insert]

theorem routeAddedFEdges_succ {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (m : ℕ) :
    routeAddedFEdges I F (m + 1) =
      insert (altWalkLeft I F m, altWalkRight I F m) (routeAddedFEdges I F m) := by
  rw [routeAddedFEdges, routeAddedFEdges, Finset.range_add_one, Finset.image_insert]

theorem routeRemovedIEdges_altPathLen {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    routeRemovedIEdges I F (altPathLen I F) = altPathIEdges I F := by rfl

theorem routeRemovedIEdges_subset {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m ≤ altPathLen I F) :
    routeRemovedIEdges I F m ⊆ altPathIEdges I F :=
  image_subset_image (Finset.range_mono hm)

theorem routeAddedFEdges_subset {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m ≤ altPathLen I F) :
    routeAddedFEdges I F m ⊆ altPathFEdges I F :=
  image_subset_image (Finset.range_mono (Nat.le_succ_of_le hm))

theorem routeRemovedIEdges_card {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m ≤ altPathLen I F) :
    (routeRemovedIEdges I F m).card = m := by
  rw [routeRemovedIEdges_def, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  exact altWalkRight_injOn I F (Nat.le_of_lt (lt_of_lt_of_le (mem_range.mp hj₁) hm))
    (Nat.le_of_lt (lt_of_lt_of_le (mem_range.mp hj₂) hm)) (Prod.mk.inj heq).2

theorem routeAddedFEdges_card {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) {m : ℕ} (hm : m ≤ altPathLen I F) :
    (routeAddedFEdges I F m).card = m := by
  rw [routeAddedFEdges_def, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  exact altWalkLeft_injOn I F (Nat.le_of_lt (lt_of_lt_of_le (mem_range.mp hj₁) hm))
    (Nat.le_of_lt (lt_of_lt_of_le (mem_range.mp hj₂) hm)) (Prod.mk.inj heq).1

/-- Intermediate near-perfect matching $M_i \in \mathcal{N}(a_i, z)$ after performing the first
`i` right-hole-fixing slides along the canonical path from $I$ to $J$. -/
noncomputable def routeStep {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (i : Fin (altPathLen I F + 1)) :
    NearPerfectMatching n (altWalkLeft I F i) z :=
  have hi : i.1 ≤ altPathLen I F := Nat.lt_succ_iff.mp i.2
  have hIsub : routeRemovedIEdges I F i.1 ⊆ I.1 :=
    (routeRemovedIEdges_subset I F hi).trans (altPathIEdges_subset_I I F)
  have hFsub : routeAddedFEdges I F i.1 ⊆ F.1 :=
    (routeAddedFEdges_subset I F hi).trans (altPathFEdges_subset_F I F)
  have hdisj : Disjoint (I.1 \ routeRemovedIEdges I F i.1) (routeAddedFEdges I F i.1) :=
    ((disjoint_altPathFEdges_I I F).symm.mono_left sdiff_subset).mono_right
      (routeAddedFEdges_subset I F hi)
  ⟨(I.1 \ routeRemovedIEdges I F i.1) ∪ routeAddedFEdges I F i.1,
    by
      refine (I.isMatching.mono sdiff_subset).union_of_disjoint (F.isMatching.mono hFsub) ?_ ?_
      · intro a ha b hb hfst
        rcases mem_image.mp hb with ⟨j, hj, rfl⟩
        have hj' := mem_range.mp hj
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact (I.avoids_holes (mem_sdiff.mp ha).1).1 hfst
        · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hjpos) with ⟨j', rfl⟩
          have hmemI : (altWalkLeft I F (j' + 1), altWalkRight I F j') ∈ I.1 :=
            altPathIEdges_subset_I I F
              (mem_image.mpr ⟨j', mem_range.mpr (lt_of_lt_of_le (Nat.lt_of_succ_lt hj') hi), rfl⟩)
          exact (mem_sdiff.mp ha).2 ((I.isMatching.eq_of_fst_eq (mem_sdiff.mp ha).1 hmemI hfst) ▸
            mem_image.mpr ⟨j', mem_range.mpr (Nat.lt_of_succ_lt hj'), rfl⟩)
      · intro a ha b hb hsnd
        rcases mem_image.mp hb with ⟨j, hj, rfl⟩
        have hj' := mem_range.mp hj
        have hmemI : (altWalkLeft I F (j + 1), altWalkRight I F j) ∈ I.1 :=
          altPathIEdges_subset_I I F
            (mem_image.mpr ⟨j, mem_range.mpr (lt_of_lt_of_le hj' hi), rfl⟩)
        exact (mem_sdiff.mp ha).2 ((I.isMatching.eq_of_snd_eq (mem_sdiff.mp ha).1 hmemI hsnd) ▸
          mem_image.mpr ⟨j, mem_range.mpr hj', rfl⟩),
    by
      rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hIsub, I.card_eq,
        routeRemovedIEdges_card I F hi, routeAddedFEdges_card I F hi]
      have hk := altPathLen_lt I F; omega,
    by
      intro e he
      rcases mem_union.mp he with heI | heF
      · refine ⟨fun h1 ↦ ?_, (I.avoids_holes (mem_sdiff.mp heI).1).2⟩
        rcases Nat.eq_zero_or_pos i.1 with h0 | hipos
        · rw [h0, altWalkLeft_zero] at h1; exact (I.avoids_holes (mem_sdiff.mp heI).1).1 h1
        · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hipos) with ⟨m', hm'⟩
          have hm'k : m' < altPathLen I F := by omega
          have hmemI : (altWalkLeft I F (m' + 1), altWalkRight I F m') ∈ I.1 :=
            altPathIEdges_subset_I I F (mem_image.mpr ⟨m', mem_range.mpr hm'k, rfl⟩)
          have hfst' : e.1 = (altWalkLeft I F (m' + 1), altWalkRight I F m').1 := by
            rw [h1, hm']
          exact (mem_sdiff.mp heI).2
            ((I.isMatching.eq_of_fst_eq (mem_sdiff.mp heI).1 hmemI hfst') ▸
              mem_image.mpr ⟨m', mem_range.mpr (by omega), rfl⟩)
      · rcases mem_image.mp heF with ⟨j, hj, rfl⟩
        have hjlt : j < i.1 := mem_range.mp hj
        have hjk : j < altPathLen I F := lt_of_lt_of_le hjlt hi
        refine ⟨fun h1 ↦ ?_, altWalkRight_ne_z_of_lt I F hjk⟩
        exact absurd (hjlt.trans_eq (altWalkLeft_injOn I F (Nat.le_of_lt hjk) hi h1).symm)
          (lt_irrefl _)⟩

@[simp]
theorem routeStep_edges {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) (i : Fin (altPathLen I F + 1)) :
    (routeStep I F i).1 =
      (I.1 \ routeRemovedIEdges I F i.1) ∪ routeAddedFEdges I F i.1 := by rfl

theorem routeStep_zero {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    MatchingSpace.nearPerfect (routeStep I F ⟨0, Nat.succ_pos _⟩) =
      MatchingSpace.nearPerfect I := by
  apply MatchingSpace.edges_injective
  simp only [MatchingSpace.edges_nearPerfect, routeStep_edges, routeRemovedIEdges_zero,
    routeAddedFEdges_zero, Finset.sdiff_empty, Finset.union_empty]

theorem routeStep_slide {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n)
    {m : ℕ} (hm : m < altPathLen I F) :
    IsRightFixedSlideMove
      (MatchingSpace.nearPerfect (routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩))
      (MatchingSpace.nearPerfect (routeStep I F ⟨m + 1, Nat.succ_lt_succ hm⟩)) := by
  refine ⟨altWalkLeft I F m, altWalkLeft I F (m + 1), altWalkRight I F m, z,
    routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩,
    routeStep I F ⟨m + 1, Nat.succ_lt_succ hm⟩, ?_, ?_, rfl, rfl⟩
  · rw [routeStep_edges]; refine mem_union_left _ (mem_sdiff.mpr ⟨?_, ?_⟩)
    · exact altPathIEdges_subset_I I F (mem_image.mpr ⟨m, mem_range.mpr hm, rfl⟩)
    · intro hmem; rcases mem_image.mp hmem with ⟨j, hj, heq⟩; have hjm : j < m := mem_range.mp hj
      have := altWalkRight_injOn I F (Nat.le_of_lt (lt_trans hjm hm)) (Nat.le_of_lt hm)
        (Prod.mk.inj heq).2
      omega
  · ext e
    simp only [routeStep_edges, routeRemovedIEdges_def, routeAddedFEdges_def,
      Finset.range_add_one, Finset.image_insert, mem_insert, mem_erase, mem_union, mem_sdiff]
    have hnotF : (altWalkLeft I F (m + 1), altWalkRight I F m) ∉
        (Finset.range m).image (fun j ↦ (altWalkLeft I F j, altWalkRight I F j)) := by
      intro hmem; rcases mem_image.mp hmem with ⟨j, hj, heq⟩; have hjm : j < m := mem_range.mp hj
      have := altWalkRight_injOn I F (Nat.le_of_lt (lt_trans hjm hm)) (Nat.le_of_lt hm)
        (Prod.mk.inj heq).2
      omega
    have hnotI : (altWalkLeft I F m, altWalkRight I F m) ∉ I.1 :=
      Finset.disjoint_left.mp (disjoint_altPathFEdges_I I F)
        (mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_of_lt hm), rfl⟩)
    by_cases h1 : e = (altWalkLeft I F m, altWalkRight I F m)
    · subst h1; simp [hnotI]
    · by_cases h2 : e = (altWalkLeft I F (m + 1), altWalkRight I F m)
      · subst h2; simp [h1, hnotF]
      · simp [h1, h2]

theorem routeStep_last_addition {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    IsAdditionMove
      (MatchingSpace.nearPerfect (routeStep I F (Fin.last (altPathLen I F))))
      (MatchingSpace.perfect (couplePerfect I F)) := by
  refine ⟨altWalkLeft I F (altPathLen I F), z, routeStep I F (Fin.last (altPathLen I F)), rfl, ?_⟩
  congr 1; apply PerfectMatching.ext
  rw [NearPerfectMatching.insertHole_edges, routeStep_edges, couplePerfect_edges,
    I_symmDiff_altPathEdges, Fin.val_last]
  have hadd : altPathFEdges I F =
      insert (altWalkLeft I F (altPathLen I F), z) (routeAddedFEdges I F (altPathLen I F)) := by
    rw [altPathFEdges_def, routeAddedFEdges_def, Finset.range_add_one, Finset.image_insert,
      altWalkRight_altPathLen]
  rw [hadd, Finset.union_insert, routeRemovedIEdges_altPathLen]

/-- Canonical routing path $\gamma_{I, F}$ from $I \in \mathcal{N}(u, z)$ to
$J = I \oplus \mathcal{A} \in \mathcal{P}$, traversing $k$ right-hole-fixing slides followed by
one final hole addition ($k + 2$ states, $k + 1 \le n$ transitions). -/
noncomputable def canonicalRoute {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : List (MatchingSpace n) :=
  ((List.finRange (altPathLen I F + 1)).map fun i ↦ MatchingSpace.nearPerfect (routeStep I F i)) ++
    [MatchingSpace.perfect (couplePerfect I F)]

theorem canonicalRoute_def {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    canonicalRoute I F =
      ((List.finRange (altPathLen I F + 1)).map
        fun i ↦ MatchingSpace.nearPerfect (routeStep I F i)) ++
      [MatchingSpace.perfect (couplePerfect I F)] := by rfl

@[simp]
theorem canonicalRoute_length {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (canonicalRoute I F).length = altPathLen I F + 2 := by simp [canonicalRoute]

theorem canonicalRoute_length_le {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (canonicalRoute I F).length ≤ n + 1 := by
  rw [canonicalRoute_length]; have hk := altPathLen_lt I F; omega

@[simp]
theorem canonicalRoute_head? {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (canonicalRoute I F).head? = some (MatchingSpace.nearPerfect I) := by
  simp only [canonicalRoute, List.finRange_succ, List.map_cons, List.cons_append,
    List.head?_cons, Option.some.injEq]
  exact routeStep_zero I F

@[simp]
theorem canonicalRoute_getLast? {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (canonicalRoute I F).getLast? = some (MatchingSpace.perfect (couplePerfect I F)) := by
  simp [canonicalRoute]

theorem canonicalRoute_getElem_of_le {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n)
    {i : ℕ} (hi : i ≤ altPathLen I F)
    (hlt : i < (canonicalRoute I F).length := by rw [canonicalRoute_length]; omega) :
    (canonicalRoute I F)[i]'hlt =
      MatchingSpace.nearPerfect (routeStep I F ⟨i, Nat.lt_succ_of_le hi⟩) := by
  have hl : i < ((List.finRange (altPathLen I F + 1)).map
      fun j ↦ MatchingSpace.nearPerfect (routeStep I F j)).length := by
    simp; omega
  simp only [canonicalRoute, List.getElem_append_left hl, List.getElem_map]
  congr 2 <;> simp only [List.getElem_finRange, Fin.cast_mk]

theorem canonicalRoute_getElem_last {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n)
    (hlt : altPathLen I F + 1 < (canonicalRoute I F).length := by
      rw [canonicalRoute_length]; omega) :
    (canonicalRoute I F)[altPathLen I F + 1]'hlt =
      MatchingSpace.perfect (couplePerfect I F) := by
  simp [canonicalRoute]

theorem canonicalRoute_isChain {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    (canonicalRoute I F).IsChain IsJSVAdjacent := by
  rw [List.isChain_iff_getElem]; intro i hi; rw [canonicalRoute_length] at hi
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
  · have hilt' : i < altPathLen I F := Nat.lt_of_succ_lt_succ hilt
    rw [canonicalRoute_getElem_of_le I F (Nat.le_of_lt hilt'),
      canonicalRoute_getElem_of_le I F (Nat.succ_le_of_lt hilt')]
    exact Or.inr (Or.inr (Or.inl (routeStep_slide I F hilt')))
  · have hi' : i = altPathLen I F := Nat.succ.inj hieq
    subst hi'
    rw [canonicalRoute_getElem_of_le I F le_rfl, canonicalRoute_getElem_last I F]
    exact Or.inl (routeStep_last_addition I F)

theorem canonicalRoute_nodup {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) : (canonicalRoute I F).Nodup := by
  rw [canonicalRoute, List.nodup_append]
  refine ⟨(List.nodup_finRange _).map ?_, List.nodup_singleton _, ?_⟩
  · intro i j hij
    have hp := (MatchingSpace.nearPerfect_eq_holes hij).1
    exact Fin.ext (altWalkLeft_injOn I F (Nat.lt_succ_iff.mp i.2)
      (Nat.lt_succ_iff.mp j.2) hp)
  · intro x hx y hy; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    rw [List.mem_singleton] at hy; rw [hy]
    exact MatchingSpace.nearPerfect_ne_perfect _ _

theorem length_zip_tail_canonicalRoute {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    ((canonicalRoute I F).zip (canonicalRoute I F).tail).length = altPathLen I F + 1 := by
  simp [List.length_zip]

theorem getElem_zip_tail_canonicalRoute {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n)
    {i : ℕ} (hi : i < ((canonicalRoute I F).zip (canonicalRoute I F).tail).length) :
    ((canonicalRoute I F).zip (canonicalRoute I F).tail)[i]'hi =
      ((canonicalRoute I F)[i]'(by
          rw [length_zip_tail_canonicalRoute] at hi; simp; omega),
       (canonicalRoute I F)[i + 1]'(by
          rw [length_zip_tail_canonicalRoute] at hi; simp; omega)) := by
  simp [List.getElem_zip, List.getElem_tail]

/-- Explicit transition characterization of the directed steps along `canonicalRoute I F`: a pair
`(α, β)` appears as a consecutive step in `(canonicalRoute I F).zip (canonicalRoute I F).tail` if
and only if it is either the `m`-th right-hole-fixing slide (`0 ≤ m < altPathLen I F`) or the
final hole addition into `couplePerfect I F`. -/
theorem mem_zip_tail_canonicalRoute_iff {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n)
    (α β : MatchingSpace n) :
    (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail ↔
      (∃ (m : ℕ) (hm : m < altPathLen I F),
        α = MatchingSpace.nearPerfect (routeStep I F ⟨m, Nat.lt_succ_of_lt hm⟩) ∧
        β = MatchingSpace.nearPerfect (routeStep I F ⟨m + 1, Nat.succ_lt_succ hm⟩)) ∨
      (α = MatchingSpace.nearPerfect (routeStep I F (Fin.last (altPathLen I F))) ∧
        β = MatchingSpace.perfect (couplePerfect I F)) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [getElem_zip_tail_canonicalRoute I F hi, Prod.mk.injEq] at heq
    rw [length_zip_tail_canonicalRoute] at hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · refine Or.inl ⟨i, hilt, ?_, ?_⟩
      · rw [← heq.1, canonicalRoute_getElem_of_le I F (Nat.le_of_lt hilt)]
      · rw [← heq.2, canonicalRoute_getElem_of_le I F (Nat.succ_le_of_lt hilt)]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [← heq.1, canonicalRoute_getElem_of_le I F le_rfl]; rfl
      · rw [← heq.2, canonicalRoute_getElem_last I F]
  · rintro (⟨m, hm, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hm' : m < ((canonicalRoute I F).zip (canonicalRoute I F).tail).length := by
        rw [length_zip_tail_canonicalRoute]; omega
      refine ⟨m, hm', ?_⟩
      rw [getElem_zip_tail_canonicalRoute I F hm',
        canonicalRoute_getElem_of_le I F (Nat.le_of_lt hm),
        canonicalRoute_getElem_of_le I F (Nat.succ_le_of_lt hm)]
    · have hk : altPathLen I F < ((canonicalRoute I F).zip (canonicalRoute I F).tail).length := by
        rw [length_zip_tail_canonicalRoute]; omega
      refine ⟨altPathLen I F, hk, ?_⟩
      rw [getElem_zip_tail_canonicalRoute I F hk,
        canonicalRoute_getElem_of_le I F le_rfl, canonicalRoute_getElem_last I F]
      rfl

theorem nodup_zip_tail_canonicalRoute {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n) :
    ((canonicalRoute I F).zip (canonicalRoute I F).tail).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  rw [getElem_zip_tail_canonicalRoute I F hi, getElem_zip_tail_canonicalRoute I F hj] at heq
  have hfst := (Prod.mk.inj heq).1
  have hi' : i < (canonicalRoute I F).length := by
    rw [length_zip_tail_canonicalRoute] at hi; rw [canonicalRoute_length]; omega
  have hj' : j < (canonicalRoute I F).length := by
    rw [length_zip_tail_canonicalRoute] at hj; rw [canonicalRoute_length]; omega
  have hinj := List.nodup_iff_injective_getElem.mp (canonicalRoute_nodup I F)
  have hfin : (⟨i, hi'⟩ : Fin (canonicalRoute I F).length) = ⟨j, hj'⟩ := hinj hfst
  exact Fin.ext (Fin.mk.inj hfin)

theorem isJSVAdjacent_of_mem_zip_tail_canonicalRoute {n : ℕ} {u z : Fin n}
    (I : NearPerfectMatching n u z) (F : PerfectMatching n)
    {α β : MatchingSpace n}
    (h : (α, β) ∈ (canonicalRoute I F).zip (canonicalRoute I F).tail) :
    IsJSVAdjacent α β := by
  rcases (mem_zip_tail_canonicalRoute_iff I F α β).mp h with ⟨m, hm, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl (routeStep_slide I F hm)))
  · exact Or.inl (routeStep_last_addition I F)

end Papers.arxiv_2608_26599

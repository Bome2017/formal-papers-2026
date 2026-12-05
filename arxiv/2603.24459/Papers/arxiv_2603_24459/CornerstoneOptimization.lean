module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maike C. de Jongh, Richard J. Boucherie, M.
   N. M. van Lieshout, "Optimal local interventions in the two-dimensional Abelian sandpile
   model", arXiv:2603.24459, https://arxiv.org/abs/2603.24459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24459.SquareAvalanches

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cornerstone Vertices and Stability Levels of Square Sandpile Generators

Closed-form conditional expected avalanche sizes after emptying subsquare corner vertices and
non-corner ring vertices of $N \times N$ square generators, exact scale-free characterization of
cornerstone vertex sets, closed-form generator stability levels, literal box-restricted interior
corollaries, a boundary-touching discrepancy counterexample, and a joint $5 \times 5$-in-$7 \times
7$ non-vacuity witness, formalized under standard Lean axioms.

## Main declarations
- `condExpAvalancheSize_removeGrains_erase_of_mem_squareCorners`,
  `condExpAvalancheSize_removeGrains_ring_corner_erase`,
  `condExpAvalancheSize_removeGrains_ring_corner`,
  `condExpAvalancheSize_removeGrains_ring_corner_of_odd`,
  `condExpAvalancheSize_removeGrains_ring_corner_of_even`: exact conditional expected avalanche size
  after emptying an outer corner $v \in C(A)$ or concentric subsquare corner
  $v \in C(\bigcup_{j=1}^k R_j(A))$ for $2 \le k \le \lceil N / 2 \rceil$.
- `condExpAvalancheSize_removeGrains_erase_of_mem_innerBoundary`,
  `condExpAvalancheSize_removeGrains_ring_noncorner_erase`,
  `condExpAvalancheSize_removeGrains_ring_noncorner`,
  `condExpAvalancheSize_removeGrains_ring_noncorner_of_odd`,
  `condExpAvalancheSize_removeGrains_ring_noncorner_of_even`: exact conditional expected avalanche
  size after emptying an inner-boundary vertex $v \in \delta^{\mathrm{in}}(A)$ or non-corner ring
  vertex $v \in R_k(A) \setminus C(\bigcup_{j=1}^k R_j(A))$ for $2 \le k \le \lceil N / 2 \rceil$.
- `cornerstones_of_isSquareSet`: exact characterization of the cornerstone set $B^*_A(\eta)$ of an
  $N \times N$ square generator $A$ ($R_1(A)$ for $N \le 2$, $R_2(A) \setminus C(A)$ for
  $N \in \{3, 4\}$, and $R_3(A) \setminus C(\bigcup_{j=1}^3 R_j(A))$ for $N \ge 5$).
- `stabilityLevel_of_isSquareSet`: exact stability level $\lambda(\eta, A)$ of an $N \times N$
  square generator $A$ across all side lengths $N \ge 1$.
- `condExpAvalancheSize_removeGrains_center_box`,
  `condExpAvalancheSize_removeGrains_ring_noncorner_box`,
  `condExpAvalancheSize_removeGrains_ring_corner_box`, `cornerstones_of_isInteriorSquare_box`:
  corollaries for strictly interior squares (`IsInteriorSquare`) stated in terms of literal
  $V$-restricted `boxSquareRing` and `boxCorners`.
- `boxSquareRing_boundary_counterexample`, `interiorSquareFive_in_seven_nonvacuous`: boundary
  counterexample on $L = 4, N = 3$ separating `boxSquareRing` from `squareRing`, and joint
  non-vacuity witness on $L = 7, N = 5$.

## Source correspondence
- `20260316.tex` (`arXiv:2603.24459v1`), Section 4 (lines 659–754)
  and Appendix A (lines 867–1222): Lemma 4.4 (`\label{lem_cornerstones_R}`, eqs.
  `\label{Exp_av_size_R}` and `\label{Exp_av_size_R_2}`), Lemma 4.5 (`\label{lem_cornerstones_C}`,
  eqs. `\label{Exp_av_size_C}`, `\label{Exp_av_size_C_2}`, and `\label{Exp_av_size_C_int}`),
  Theorem 4.6 (`\label{thm_cornerstones_square_GOA}`), and Corollary 4.7 (lines 738–753).
-/

@[expose] public section

namespace Papers.arxiv_2603_24459

/-! ### Private Helpers for Wave Sequences, Degrees, and Ring Peeling -/

private lemma list_count_le_one_of_nodup {α : Type*} [DecidableEq α] {s : List α} (hs : s.Nodup)
    (x : α) : s.count x ≤ 1 := by
  induction s with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hs
    by_cases hxy : x = y
    · subst hxy; rw [List.count_cons_self, List.count_eq_zero.mpr hy]
    · rw [List.count_cons_of_ne (Ne.symm hxy)]; exact ih hys

private lemma list_count_eq_ite_of_nodup {L : ℕ} {s : List (Vertex L)} {S : Finset (Vertex L)}
    (hnod : s.Nodup) (hfin : s.toFinset = S) (w : Vertex L) :
    s.count w = if w ∈ S then 1 else 0 := by
  by_cases hw : w ∈ S
  · have hmem : w ∈ s := List.mem_toFinset.mp (hfin.symm ▸ hw)
    simp only [hw, ↓reduceIte]
    exact le_antisymm (list_count_le_one_of_nodup hnod w) (List.count_pos_iff.mpr hmem)
  · have hnmem : w ∉ s := fun h ↦ hw (hfin ▸ List.mem_toFinset.mpr h)
    simp [hw, List.count_eq_zero.mpr hnmem]

private lemma toppleSeq_apply_of_nodup_toFinset {L : ℕ} {s : List (Vertex L)}
    {S : Finset (Vertex L)} (hnod : s.Nodup) (hfin : s.toFinset = S) (ξ : Sandpile L)
    (w : Vertex L) :
    toppleSeq s ξ w = ξ w - (if w ∈ S then 4 else 0) + (internalDegree S w : ℤ) := by
  rw [toppleSeq_apply]
  have hcnt : ∀ u : Vertex L, (s.count u : ℤ) = if u ∈ S then 1 else 0 := fun u ↦ by
    rw [list_count_eq_ite_of_nodup hnod hfin u]; split_ifs <;> simp
  simp_rw [hcnt]
  have hsum : (∑ u ∈ (latticeGraph L).neighborFinset w, if u ∈ S then (1 : ℤ) else 0) =
      (internalDegree S w : ℤ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_one,
      ← internalDegree_def]
  rw [hsum]; split_ifs <;> ring

private lemma noncritical_of_notMem_of_pos_internalDegree {L : ℕ} {η : Sandpile L}
    {S : Finset (Vertex L)} (hη : IsStable η) (hgen : IsGenerator η S) {w : Vertex L}
    (hw : w ∉ S) (hdeg : 0 < internalDegree S w) : η w ≤ 2 := by
  rw [internalDegree_def] at hdeg
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hdeg
  obtain ⟨hadj_wz, hzS⟩ := Finset.mem_inter.mp hz
  have hadj_zw : (latticeGraph L).Adj z w :=
    ((SimpleGraph.mem_neighborFinset _ _ _).mp hadj_wz).symm
  obtain ⟨_, _, hclosed⟩ := Eq.mp (isGenerator_def η S) hgen
  have hw_ne3 : η w ≠ 3 := fun h3 ↦ hw (hclosed z hzS w hadj_zw h3)
  have hw_lt4 : η w < 4 := (isStable_iff.mp hη w).2
  omega

private lemma internalDegree_erase_self {L : ℕ} (A : Finset (Vertex L)) (v : Vertex L) :
    internalDegree (A.erase v) v = internalDegree A v := by
  rw [internalDegree_def, internalDegree_def]; congr 1; ext u
  simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨hadj, _, huA⟩ ↦ ⟨hadj, huA⟩, fun ⟨hadj, huA⟩ ↦ ⟨hadj, hadj.ne', huA⟩⟩

private lemma internalDegree_erase_of_not_adj {L : ℕ} (A : Finset (Vertex L)) {v w : Vertex L}
    (hnadj : ¬ (latticeGraph L).Adj v w) :
    internalDegree (A.erase v) w = internalDegree A w := by
  rw [internalDegree_def, internalDegree_def]; congr 1; ext u
  simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  refine ⟨fun ⟨hadj, _, huA⟩ ↦ ⟨hadj, huA⟩, fun ⟨hadj, huA⟩ ↦ ⟨hadj, ?_, huA⟩⟩
  rintro rfl; exact hnadj hadj.symm

private lemma internalDegree_insert_of_not_adj {L : ℕ} (A : Finset (Vertex L)) {v w : Vertex L}
    (hnadj : ¬ (latticeGraph L).Adj v w) :
    internalDegree (insert v A) w = internalDegree A w := by
  rw [internalDegree_def, internalDegree_def]; congr 1; ext u
  simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  refine ⟨fun ⟨hadj, h⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, huA⟩ ↦ ⟨hadj, Or.inr huA⟩⟩
  rcases h with rfl | huA
  · exact False.elim (hnadj hadj.symm)
  · exact huA

private lemma odd_sub_two_iff {N : ℕ} (hN : 2 ≤ N) : Odd (N - 2) ↔ Odd N :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩⟩

private lemma peel_step_poly_id {N : ℕ} (hN : 5 ≤ N) (C : ℝ) :
    (N : ℝ) ^ 2 + ((((N - 2 : ℕ) : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2 - 1)) *
      ((3 * ((N - 2 : ℕ) : ℝ) ^ 5 + 15 * ((N - 2 : ℕ) : ℝ) ^ 4 +
        15 * ((N - 2 : ℕ) : ℝ) ^ 3 - 15 * ((N - 2 : ℕ) : ℝ) ^ 2 -
        18 * ((N - 2 : ℕ) : ℝ) + C) / (30 * (((N - 2 : ℕ) : ℝ) ^ 2 - 1))) =
      (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
        18 * (N : ℝ) + C) / (30 * ((N : ℝ) ^ 2 - 1)) := by
  set m : ℕ := N - 2
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
  have hNm : N = m + 2 := by omega
  have hm_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hN_ne : ((m : ℝ) + 2) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hNm]; push_cast; field_simp [hm_ne, hN_ne]; ring

private lemma mul_erase_div_thirty_sq {N : ℕ} (hN : 3 ≤ N) (num : ℝ) :
    (((N : ℝ) ^ 2 - 1) / (N : ℝ) ^ 2) * (num / (30 * ((N : ℝ) ^ 2 - 1))) =
      num / (30 * (N : ℝ) ^ 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hN_sq_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  field_simp [hN_ne, hN_sq_ne]

private lemma peelLayers_eq_biUnion_squareRing {L N k : ℕ} {A : Finset (Vertex L)}
    (hsq : IsSquareSet N A) (hk1 : 1 ≤ k) (hkm : k ≤ ceilHalf N) :
    peelLayers (ceilHalf N - k) A = (Finset.Icc 1 k).biUnion (squareRing N A) := by
  obtain ⟨hN1, r₀, c₀, hr, hc, rfl⟩ := Eq.mp (isSquareSet_def N A) hsq
  have h2t : 2 * (ceilHalf N - k) ≤ N := by
    have hkm' := hkm; rw [ceilHalf_def] at hkm' ⊢; omega
  rw [peelLayers_squareSet (ceilHalf N - k) h2t hr hc,
    biUnion_squareRing_squareSet hN1 hr hc hk1 hkm]

private lemma squareRing_sdiff_squareCorners_biUnion {L N k : ℕ} {A : Finset (Vertex L)}
    (hsq : IsSquareSet N A) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N) :
    squareRing N A k \ squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A)) =
      innerBoundary ((Finset.Icc 1 k).biUnion (squareRing N A)) := by
  have hpeel := peelLayers_eq_biUnion_squareRing hsq (by omega) hkm
  have hnot0 : ¬ (k = 0 ∨ ceilHalf N < k) := by omega
  have hne1 : k ≠ 1 := by omega
  have hring : squareRing N A k =
      innerBoundary ((Finset.Icc 1 k).biUnion (squareRing N A)) ∪
        squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A)) := by
    rw [squareRing_def]; simp [hnot0, hne1, hpeel]
  have hdisj :=
    disjoint_innerBoundary_squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))
  rw [hring]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨h, hnc⟩ ↦ h.resolve_right hnc,
    fun hib ↦ ⟨Or.inl hib, Finset.disjoint_left.mp hdisj hib⟩⟩

private lemma nonempty_innerBoundary_biUnion_squareRing {L N k : ℕ} {A : Finset (Vertex L)}
    (hsq : IsSquareSet N A) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N) :
    (innerBoundary ((Finset.Icc 1 k).biUnion (squareRing N A))).Nonempty := by
  have hsub_sq := hsq.biUnion_squareRing (by omega) hkm
  have hside : 3 ≤ N - 2 * (ceilHalf N - k) := three_le_subsquare_side hk2 hkm
  obtain ⟨_, r₀, c₀, hr, hc, heq⟩ := Eq.mp (isSquareSet_def _ _) hsub_sq
  rw [← Finset.card_pos, heq, card_innerBoundary_squareSet hside hr hc]; omega

private lemma biUnion_squareRing_eq_squareInterior {L N k : ℕ} {A : Finset (Vertex L)}
    (hsq : IsSquareSet N A) (hN : 3 ≤ N) (hkm : k < ceilHalf N) :
    (Finset.Icc 1 k).biUnion (squareRing N A) =
      (Finset.Icc 1 k).biUnion (squareRing (N - 2) (squareInterior A)) := by
  refine Finset.biUnion_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact squareRing_eq_squareRing_squareInterior hsq hN hj.1 (by omega)

/-! ### Section 1: Subsquare-Corner Interventions -/

private lemma remainingCritical_removeGrains_erase_of_mem_squareCorners {L N : ℕ}
    {η : Sandpile L} {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) {v : Vertex L} (hv : v ∈ squareCorners A) :
    remainingCritical (removeGrains v η) (A.erase v) = squareInterior A := by
  have hvA : v ∈ A := squareCorners_subset A hv
  have hv_not_int : v ∉ squareInterior A :=
    Finset.disjoint_right.mp (disjoint_squareInterior_squareCorners A) hv
  obtain ⟨_, hgen_rem⟩ :=
    isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen (by omega) hvA
  obtain ⟨_, hcrit_rem, _⟩ := Eq.mp (isGenerator_def _ _) hgen_rem
  have hgw :=
    generatorWave_removeGrains_erase_of_notMem_squareInterior hη hsq hgen (by omega) hvA hv_not_int
  have hdisj := disjoint_neighborFinset_squareInterior_of_mem_squareCorners hsq hN hv
  ext w; rw [mem_remainingCritical_iff]; constructor
  · rintro ⟨hw_er, hw3⟩
    obtain ⟨_, hwA⟩ := Finset.mem_erase.mp hw_er
    rw [postWaveSandpile_apply, hgw, ← internalDegree_def, hcrit_rem w hw_er] at hw3
    simp only [hw_er, ↓reduceIte] at hw3
    have hdeg_le := internalDegree_mono (Finset.erase_subset v A) w
    have hdeg4 : internalDegree A w = 4 := by have := internalDegree_le_four A w; omega
    exact mem_squareInterior.mpr ⟨hwA, outsideLatticeDegree_eq_zero_iff.mpr hdeg4⟩
  · intro hw_int
    have hwv : w ≠ v := fun h ↦ hv_not_int (h ▸ hw_int)
    have hw_er : w ∈ A.erase v := Finset.mem_erase.mpr ⟨hwv, squareInterior_subset A hw_int⟩
    have hnadj : ¬ (latticeGraph L).Adj v w := fun hadj ↦
      Finset.disjoint_left.mp hdisj ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj) hw_int
    have hdeg4 : internalDegree (A.erase v) w = 4 := by
      rw [internalDegree_erase_of_not_adj A hnadj]
      exact internalDegree_eq_four_of_mem_squareInterior hw_int
    refine ⟨hw_er, ?_⟩
    rw [postWaveSandpile_apply, hgw, ← internalDegree_def, hcrit_rem w hw_er, hdeg4]
    simp [hw_er]

/-- Closed-form conditional expected avalanche size over the punctured generator $A \setminus \{v\}$
after emptying an outer corner vertex $v \in C(A)$ of an $N \times N$ square generator $A$
($N \ge 3$) in a stable sandpile $\eta \in \Omega$. -/
theorem condExpAvalancheSize_removeGrains_erase_of_mem_squareCorners {L N : ℕ}
    {η : Sandpile L} {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) {v : Vertex L} (hv : v ∈ squareCorners A) :
    condExpAvalancheSize (removeGrains v η) (A.erase v) =
      (3 * (N : ℝ) ^ 4 + 18 * (N : ℝ) ^ 3 + 38 * (N : ℝ) ^ 2 - 22 * (N : ℝ) - 30) /
        (30 * ((N : ℝ) + 1)) := by
  have hvA : v ∈ A := squareCorners_subset A hv
  have hv_not_int : v ∉ squareInterior A :=
    Finset.disjoint_right.mp (disjoint_squareInterior_squareCorners A) hv
  obtain ⟨hη_rem, hgen_rem⟩ :=
    isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen (by omega) hvA
  have hsq_int : IsSquareSet (N - 2) (squareInterior A) := hsq.squareInterior hN
  have hrem := remainingCritical_removeGrains_erase_of_mem_squareCorners hη hsq hgen hN hv
  have hnext : nextGenerators (removeGrains v η) (A.erase v) = {squareInterior A} := by
    rw [nextGenerators_def, hrem]
    exact connectedComponentsOf_eq_singleton_of_connected (connected_of_isSquareSet hsq_int)
  have hcard_er : (A.erase v).card = N ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem hvA, hsq.card]
  have hstab_post : IsStable (postWaveSandpile (removeGrains v η) (A.erase v)) :=
    isStable_postWaveSandpile_of_two_le_card hη_rem hgen_rem (by
      rw [hcard_er]; have : 9 ≤ N ^ 2 := by nlinarith
      omega)
  have hgen_post : IsGenerator (postWaveSandpile (removeGrains v η) (A.erase v))
      (squareInterior A) :=
    isGenerator_of_mem_nextGenerators hη_rem hgen_rem (by rw [hnext]; simp)
  rw [condExpAvalancheSize_generator_eq_add_sum hη_rem hgen_rem,
    generatorWaveSize_removeGrains_erase_of_notMem_squareInterior
      hη hsq hgen (by omega) hvA hv_not_int,
    hnext, Finset.sum_singleton, hcard_er, hsq_int.card,
    condExpAvalancheSize_of_isSquareSet hstab_post hsq_int hgen_post]
  set m : ℕ := N - 2
  have hm1 : 1 ≤ m := by omega
  have hNm : N = m + 2 := by omega
  have h1_le_sq : 1 ≤ (m + 2) ^ 2 := by nlinarith
  rw [hNm, Nat.cast_sub h1_le_sq]; push_cast
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm3_ne : (m : ℝ) + 3 ≠ 0 := by positivity
  have hsq_ne : ((m : ℝ) + 2) ^ 2 - 1 ≠ 0 := by
    have : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith
  field_simp [hm_ne, hm3_ne, hsq_ne]; ring

/-- Closed-form conditional expected avalanche size over the punctured generator $A \setminus \{v\}$
after emptying a concentric subsquare corner $v \in C(\bigcup_{j=1}^k R_j(A))$
($2 \le k \le \lceil N / 2 \rceil$) of an $N \times N$ square generator $A$ ($N \ge 3$) in a stable
sandpile $\eta \in \Omega$. -/
theorem condExpAvalancheSize_removeGrains_ring_corner_erase {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L} (hv : v ∈ squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) :
    condExpAvalancheSize (removeGrains v η) (A.erase v) =
      if Odd N then
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 3)) /
        (30 * ((N : ℝ) ^ 2 - 1))
      else
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 18 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 3)) /
        (30 * ((N : ℝ) ^ 2 - 1)) := by
  induction N using Nat.strong_induction_on generalizing η A with
  | ind N ih =>
    by_cases htop : k = ceilHalf N
    · subst htop
      rw [biUnion_squareRing_eq_self hsq] at hv
      rw [condExpAvalancheSize_removeGrains_erase_of_mem_squareCorners hη hsq hgen hN hv]
      set c : ℕ := ceilHalf N
      have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hk2
      by_cases hodd : Odd N
      · simp only [hodd, ↓reduceIte]
        have h2c : (2 : ℝ) * (c : ℝ) = (N : ℝ) + 1 := by
          exact_mod_cast two_mul_ceilHalf_of_odd hodd
        have hNc : (N : ℝ) = 2 * (c : ℝ) - 1 := by linarith
        rw [hNc, div_eq_div_iff (by linarith) (by nlinarith)]; ring
      · simp only [hodd, ↓reduceIte]
        have heven : Even N := Nat.not_odd_iff_even.mp hodd
        have hNc : (N : ℝ) = 2 * (c : ℝ) := by
          exact_mod_cast (two_mul_ceilHalf_of_even heven).symm
        rw [hNc, div_eq_div_iff (by linarith) (by nlinarith)]; ring
    · have hlt : k < ceilHalf N := lt_of_le_of_ne hkm htop
      have hN5 : 5 ≤ N := by rw [ceilHalf_def] at hlt; omega
      have hceil_sub : ceilHalf N = ceilHalf (N - 2) + 1 := by
        have h2 : N - 2 + 2 = N := by omega
        rw [← ceilHalf_add_two (N - 2), h2]
      have hv' : v ∈ squareCorners
          ((Finset.Icc 1 k).biUnion (squareRing (N - 2) (squareInterior A))) := by
        rwa [← biUnion_squareRing_eq_squareInterior hsq hN hlt]
      have hv_int : v ∈ squareInterior A :=
        Finset.biUnion_subset.mpr (fun j _ ↦ squareRing_subset (N - 2) (squareInterior A) j)
          (squareCorners_subset _ hv')
      obtain ⟨η', hη', hgen', hrec⟩ :=
        exists_interior_sandpile_condExpAvalancheSize_removeGrains_erase
          hη hsq hgen (by omega) hv_int
      rw [hrec, ih (N - 2) (by omega) hη' (hsq.squareInterior hN) hgen' (by omega) (by omega) hv']
      have hodd_iff := odd_sub_two_iff (N := N) (by omega)
      by_cases hodd : Odd N
      · simp only [hodd, hodd_iff.mpr hodd, ↓reduceIte]
        exact peel_step_poly_id hN5 _
      · have hnodd_m : ¬ Odd (N - 2) := fun hm ↦ hodd (hodd_iff.mp hm)
        simp only [hodd, hnodd_m, ↓reduceIte]
        exact peel_step_poly_id hN5 _

/-- Closed-form conditional expected avalanche size $\mathbb{E}[X(\gamma_v \eta) \mid Y \in A]$
after emptying a concentric subsquare corner $v \in C(\bigcup_{j=1}^k R_j(A))$
($2 \le k \le \lceil N / 2 \rceil$) of an $N \times N$ square generator $A$ ($N \ge 3$) in a stable
sandpile $\eta \in \Omega$. -/
theorem condExpAvalancheSize_removeGrains_ring_corner {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L}
    (hv : v ∈ squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) :
    condExpAvalancheSize (removeGrains v η) A =
      if Odd N then
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 3)) /
        (30 * (N : ℝ) ^ 2)
      else
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 18 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 3)) /
        (30 * (N : ℝ) ^ 2) := by
  have hvA : v ∈ A :=
    Finset.biUnion_subset.mpr (fun j _ ↦ squareRing_subset N A j) (squareCorners_subset _ hv)
  rw [condExpAvalancheSize_removeGrains_eq_mul_erase hη hsq hvA,
    condExpAvalancheSize_removeGrains_ring_corner_erase hη hsq hgen hN hk2 hkm hv]
  split_ifs <;> exact mul_erase_div_thirty_sq hN _

/-- Odd-$N$ specialization of `condExpAvalancheSize_removeGrains_ring_corner`. -/
theorem condExpAvalancheSize_removeGrains_ring_corner_of_odd {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (hodd : Odd N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L} (hv : v ∈ squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) :
    condExpAvalancheSize (removeGrains v η) A =
      (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
        18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 3)) /
      (30 * (N : ℝ) ^ 2) := by
  rw [condExpAvalancheSize_removeGrains_ring_corner hη hsq hgen hN hk2 hkm hv]; simp [hodd]

/-- Even-$N$ specialization of `condExpAvalancheSize_removeGrains_ring_corner`. -/
theorem condExpAvalancheSize_removeGrains_ring_corner_of_even {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (heven : Even N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L} (hv : v ∈ squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) :
    condExpAvalancheSize (removeGrains v η) A =
      (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
        18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 18 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 3)) /
      (30 * (N : ℝ) ^ 2) := by
  rw [condExpAvalancheSize_removeGrains_ring_corner hη hsq hgen hN hk2 hkm hv]
  simp [Nat.not_odd_iff_even.mpr heven]

/-! ### Section 2: Non-Corner Ring Interventions -/

private lemma postWave_innerBoundary_heights {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) {v u₃ : Vertex L} (hv : v ∈ innerBoundary A)
    (hu₃_mem : u₃ ∈ (latticeGraph L).neighborFinset v ∩ squareInterior A)
    (hu₃_uniq : ∀ u, u ∈ (latticeGraph L).neighborFinset v ∩ squareInterior A → u = u₃) :
    postWaveSandpile (removeGrains v η) (A.erase v) v = 3 ∧
      postWaveSandpile (removeGrains v η) (A.erase v) u₃ = 2 ∧
      remainingCritical (removeGrains v η) (A.erase v) = (squareInterior A).erase u₃ := by
  have hvA : v ∈ A := innerBoundary_subset A hv
  have hv_not_int : v ∉ squareInterior A :=
    Finset.disjoint_right.mp (disjoint_squareInterior_innerBoundary A) hv
  obtain ⟨hadj_vu₃, hu₃_int⟩ := Finset.mem_inter.mp hu₃_mem
  rw [SimpleGraph.mem_neighborFinset] at hadj_vu₃
  obtain ⟨_, hgen_rem⟩ :=
    isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen (by omega) hvA
  obtain ⟨_, hcrit_rem, _⟩ := Eq.mp (isGenerator_def _ _) hgen_rem
  have hgw :=
    generatorWave_removeGrains_erase_of_notMem_squareInterior hη hsq hgen (by omega) hvA hv_not_int
  have hv_post : postWaveSandpile (removeGrains v η) (A.erase v) v = 3 := by
    rw [postWaveSandpile_apply, hgw, ← internalDegree_def, internalDegree_erase_self,
      internalDegree_eq_three_of_mem_innerBoundary hv, removeGrains_apply]
    simp [Finset.notMem_erase v A]
  have hu₃_er : u₃ ∈ A.erase v :=
    Finset.mem_erase.mpr ⟨hadj_vu₃.ne', squareInterior_subset A hu₃_int⟩
  have hu₃_deg : internalDegree (A.erase v) u₃ = 3 := by
    have heq_set : (latticeGraph L).neighborFinset u₃ ∩ A.erase v =
        ((latticeGraph L).neighborFinset u₃ ∩ A).erase v := by
      ext z; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
    have hv_in : v ∈ (latticeGraph L).neighborFinset u₃ ∩ A :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_vu₃.symm, hvA⟩
    rw [internalDegree_def, heq_set, Finset.card_erase_of_mem hv_in, ← internalDegree_def,
      internalDegree_eq_four_of_mem_squareInterior hu₃_int]
  have hu₃_post : postWaveSandpile (removeGrains v η) (A.erase v) u₃ = 2 := by
    rw [postWaveSandpile_apply, hgw, ← internalDegree_def, hcrit_rem u₃ hu₃_er, hu₃_deg]
    simp only [hu₃_er, ↓reduceIte]; omega
  refine ⟨hv_post, hu₃_post, ?_⟩
  ext w; rw [mem_remainingCritical_iff]; constructor
  · rintro ⟨hw_er, hw3⟩
    have hw_ne_u₃ : w ≠ u₃ := by rintro rfl; omega
    obtain ⟨_, hwA⟩ := Finset.mem_erase.mp hw_er
    rw [postWaveSandpile_apply, hgw, ← internalDegree_def, hcrit_rem w hw_er] at hw3
    simp only [hw_er, ↓reduceIte] at hw3
    have hdeg_le := internalDegree_mono (Finset.erase_subset v A) w
    have hdeg4 : internalDegree A w = 4 := by have := internalDegree_le_four A w; omega
    exact Finset.mem_erase.mpr
      ⟨hw_ne_u₃, mem_squareInterior.mpr ⟨hwA, outsideLatticeDegree_eq_zero_iff.mpr hdeg4⟩⟩
  · intro hw_er_int
    obtain ⟨hw_ne_u₃, hw_int⟩ := Finset.mem_erase.mp hw_er_int
    have hwv : w ≠ v := fun h ↦ hv_not_int (h ▸ hw_int)
    have hw_er : w ∈ A.erase v := Finset.mem_erase.mpr ⟨hwv, squareInterior_subset A hw_int⟩
    have hnadj : ¬ (latticeGraph L).Adj v w := fun hadj ↦
      hw_ne_u₃ (hu₃_uniq w (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hw_int⟩))
    have hdeg4 : internalDegree (A.erase v) w = 4 := by
      rw [internalDegree_erase_of_not_adj A hnadj]
      exact internalDegree_eq_four_of_mem_squareInterior hw_int
    refine ⟨hw_er, ?_⟩
    rw [postWaveSandpile_apply, hgw, ← internalDegree_def, hcrit_rem w hw_er, hdeg4]
    simp [hw_er]

private lemma sum_internalDegree_erase_insert_le {L : ℕ} {A : Finset (Vertex L)}
    {v : Vertex L} (hvA : v ∈ A) (hv_not_int : v ∉ squareInterior A) (w : Vertex L) :
    internalDegree (A.erase v) w + internalDegree (insert v (squareInterior A)) w ≤
      internalDegree A w + ((latticeGraph L).neighborFinset w ∩ squareInterior A).card := by
  set Nw := (latticeGraph L).neighborFinset w
  set X := Nw ∩ A.erase v
  set Y := Nw ∩ insert v (squareInterior A)
  have hunion_sub : X ∪ Y ⊆ Nw ∩ A := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hzX).1,
        Finset.mem_of_mem_erase (Finset.mem_inter.mp hzX).2⟩
    · obtain ⟨hzN, hzv⟩ := Finset.mem_inter.mp hzY
      rcases Finset.mem_insert.mp hzv with rfl | hz_int
      · exact Finset.mem_inter.mpr ⟨hzN, hvA⟩
      · exact Finset.mem_inter.mpr ⟨hzN, squareInterior_subset A hz_int⟩
  have hinter_eq : X ∩ Y = Nw ∩ squareInterior A := by
    ext z; simp only [X, Y, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]; constructor
    · rintro ⟨⟨hzN, hzv, _⟩, ⟨_, rfl | hz_int⟩⟩
      · exact False.elim (hzv rfl)
      · exact ⟨hzN, hz_int⟩
    · rintro ⟨hzN, hz_int⟩
      have hzv : z ≠ v := fun h ↦ hv_not_int (h ▸ hz_int)
      exact ⟨⟨hzN, hzv, squareInterior_subset A hz_int⟩, ⟨hzN, Or.inr hz_int⟩⟩
  have hcard_sum := Finset.card_union_add_card_inter X Y
  have hle_union : (X ∪ Y).card ≤ internalDegree A w := by
    rw [internalDegree_def]; exact Finset.card_le_card hunion_sub
  rw [internalDegree_def, internalDegree_def]
  change X.card + Y.card ≤ _
  rw [← hcard_sum, hinter_eq]; omega

private lemma secondWave_innerBoundary_peel {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 4 ≤ N) {v u₃ : Vertex L} (hv : v ∈ innerBoundary A)
    (hu₃_mem : u₃ ∈ (latticeGraph L).neighborFinset v ∩ squareInterior A)
    (hu₃_uniq : ∀ u, u ∈ (latticeGraph L).neighborFinset v ∩ squareInterior A → u = u₃) :
    let ξ₁ := postWaveSandpile (removeGrains v η) (A.erase v)
    let B₁ := (squareInterior A).erase u₃
    IsStable ξ₁ ∧ IsGenerator ξ₁ B₁ ∧
      generatorWave ξ₁ B₁ = insert v (squareInterior A) ∧
      generatorWaveSize ξ₁ B₁ = (N - 2) ^ 2 + 1 ∧
      remainingCritical ξ₁ B₁ = squareInterior (squareInterior A) := by
  dsimp only
  let ξ₁ := postWaveSandpile (removeGrains v η) (A.erase v)
  let B₁ := (squareInterior A).erase u₃
  let S₂ := insert v (squareInterior A)
  have hvA : v ∈ A := innerBoundary_subset A hv
  have hv_not_int : v ∉ squareInterior A :=
    Finset.disjoint_right.mp (disjoint_squareInterior_innerBoundary A) hv
  obtain ⟨hadj_vu₃, hu₃_int⟩ := Finset.mem_inter.mp hu₃_mem
  rw [SimpleGraph.mem_neighborFinset] at hadj_vu₃
  obtain ⟨hη_rem, hgen_rem⟩ :=
    isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen (by omega) hvA
  obtain ⟨_, hcrit_rem, _⟩ := Eq.mp (isGenerator_def _ _) hgen_rem
  have hgw₁ :=
    generatorWave_removeGrains_erase_of_notMem_squareInterior hη hsq hgen (by omega) hvA hv_not_int
  obtain ⟨hv_ξ₁, hu₃_ξ₁, hrem₁⟩ :=
    postWave_innerBoundary_heights hη hsq hgen (by omega) hv hu₃_mem hu₃_uniq
  change ξ₁ v = 3 at hv_ξ₁
  change ξ₁ u₃ = 2 at hu₃_ξ₁
  have hsq_int : IsSquareSet (N - 2) (squareInterior A) := hsq.squareInterior (by omega)
  have hB₁_conn : ((latticeGraph L).induce
      ((B₁ : Finset (Vertex L)) : Set (Vertex L))).Connected :=
    connected_erase_of_isSquareSet (by omega) hsq_int hu₃_int
  have hnext₁ : nextGenerators (removeGrains v η) (A.erase v) = {B₁} := by
    rw [nextGenerators_def, hrem₁]; exact connectedComponentsOf_eq_singleton_of_connected hB₁_conn
  have hξ₁_stab : IsStable ξ₁ :=
    isStable_postWaveSandpile_of_two_le_card hη_rem hgen_rem (by
      rw [Finset.card_erase_of_mem hvA, hsq.card]; have : 16 ≤ N ^ 2 := by nlinarith
      omega)
  have hB₁_gen : IsGenerator ξ₁ B₁ :=
    isGenerator_of_mem_nextGenerators hη_rem hgen_rem (by rw [hnext₁]; simp)
  obtain ⟨_, hcrit_B₁, _⟩ := Eq.mp (isGenerator_def _ _) hB₁_gen
  obtain ⟨u₀, hu₀⟩ := hB₁_gen.nonempty
  obtain ⟨t_B, hnod_B, hfin_B, hleg_B⟩ := exists_isLegalSeq_perm_of_isGenerator hB₁_gen hu₀
  have hu₃_not_B₁ : u₃ ∉ B₁ := Finset.notMem_erase u₃ (squareInterior A)
  have hu₃_not_list : u₃ ∉ u₀ :: t_B := fun hm ↦
    hu₃_not_B₁ (hfin_B ▸ List.mem_toFinset.mpr hm)
  have hnod_1 : (u₀ :: (t_B ++ [u₃])).Nodup := by
    change ((u₀ :: t_B) ++ [u₃]).Nodup; rw [List.nodup_append]
    exact ⟨hnod_B, List.nodup_singleton u₃, fun x hx y hy hxy ↦ by
      rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hu₃_not_list hx⟩
  have hfin_1 : (u₀ :: (t_B ++ [u₃])).toFinset = squareInterior A := by
    change ((u₀ :: t_B) ++ [u₃]).toFinset = squareInterior A
    rw [List.toFinset_append, hfin_B]; ext w; rw [← Finset.insert_erase hu₃_int]; simp [B₁]
  obtain ⟨hu₃_outer, hu₃_deg2⟩ :=
    mem_outerLayer_squareInterior_of_adj_innerBoundary hsq hN hv hu₃_mem
  have hu₃_leg : IsLegalTopple (toppleSeq (u₀ :: t_B) (addGrain u₀ ξ₁)) u₃ := by
    rw [isLegalTopple_iff, toppleSeq_apply_of_nodup_toFinset hnod_B hfin_B, addGrain_apply]
    have hu₃_ne_u₀ : u₃ ≠ u₀ := fun h ↦ hu₃_not_B₁ (h ▸ hu₀)
    have hdeg_B₁ : internalDegree B₁ u₃ = internalDegree (squareInterior A) u₃ :=
      internalDegree_erase_self (squareInterior A) u₃
    simp only [hu₃_ne_u₀, ↓reduceIte, hu₃_not_B₁, hu₃_ξ₁, hdeg_B₁]; omega
  have hleg_1 : IsLegalSeq (addGrain u₀ ξ₁) (u₀ :: (t_B ++ [u₃])) := by
    change IsLegalSeq (addGrain u₀ ξ₁) ((u₀ :: t_B) ++ [u₃]); rw [isLegalSeq_append]
    exact ⟨hleg_B, (isLegalSeq_cons _ _ _).mpr ⟨hu₃_leg, trivial⟩⟩
  have hv_not_1 : v ∉ u₀ :: (t_B ++ [u₃]) := fun hm ↦
    hv_not_int (hfin_1 ▸ List.mem_toFinset.mpr hm)
  have hnod_2 : (u₀ :: ((t_B ++ [u₃]) ++ [v])).Nodup := by
    change ((u₀ :: (t_B ++ [u₃])) ++ [v]).Nodup; rw [List.nodup_append]
    exact ⟨hnod_1, List.nodup_singleton v, fun x hx y hy hxy ↦ by
      rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hv_not_1 hx⟩
  have hfin_2 : (u₀ :: ((t_B ++ [u₃]) ++ [v])).toFinset = S₂ := by
    change ((u₀ :: (t_B ++ [u₃])) ++ [v]).toFinset = insert v (squareInterior A)
    rw [List.toFinset_append, hfin_1]; ext w; simp
  have hv_leg : IsLegalTopple (toppleSeq (u₀ :: (t_B ++ [u₃])) (addGrain u₀ ξ₁)) v := by
    rw [isLegalTopple_iff, toppleSeq_apply_of_nodup_toFinset hnod_1 hfin_1, addGrain_apply]
    have hv_ne_u₀ : v ≠ u₀ := fun h ↦ hv_not_1 (by simp [h])
    have hv_deg_pos : 1 ≤ internalDegree (squareInterior A) v := by
      rw [internalDegree_def]; exact Finset.one_le_card.mpr ⟨u₃, hu₃_mem⟩
    simp only [hv_ne_u₀, ↓reduceIte, hv_not_int, hv_ξ₁]; omega
  have hleg_2 : IsLegalSeq (addGrain u₀ ξ₁) (u₀ :: ((t_B ++ [u₃]) ++ [v])) := by
    change IsLegalSeq (addGrain u₀ ξ₁) ((u₀ :: (t_B ++ [u₃])) ++ [v]); rw [isLegalSeq_append]
    exact ⟨hleg_1, (isLegalSeq_cons _ _ _).mpr ⟨hv_leg, trivial⟩⟩
  have hwave₂ : IsWaveSeq ξ₁ u₀ (u₀ :: ((t_B ++ [u₃]) ++ [v])) := by
    rw [isWaveSeq_def]
    obtain ⟨hu₀_leg, ht_leg⟩ := (isLegalSeq_cons _ _ _).mp hleg_2
    refine ⟨(t_B ++ [u₃]) ++ [v], rfl, hu₀_leg,
      isRestrictedLegalSeq_iff.mpr ⟨ht_leg, (List.nodup_cons.mp hnod_2).1⟩, fun w hwu₀ ↦ ?_⟩
    rw [toppleSeq_apply_of_nodup_toFinset hnod_2 hfin_2, addGrain_apply]
    simp only [hwu₀, ↓reduceIte]
    by_cases hwS₂ : w ∈ S₂
    · have hw_le3 : ξ₁ w ≤ 3 := by have := (isStable_iff.mp hξ₁_stab w).2; omega
      have hdeg_le4 : internalDegree S₂ w ≤ 4 := internalDegree_le_four S₂ w
      simp only [hwS₂, ↓reduceIte]; omega
    · simp only [hwS₂, ↓reduceIte]
      dsimp only [S₂]
      have hwv : w ≠ v := fun h ↦ hwS₂ (h ▸ Finset.mem_insert_self v _)
      have hw_not_int : w ∉ squareInterior A := fun h ↦ hwS₂ (Finset.mem_insert_of_mem h)
      have hsum_deg := sum_internalDegree_erase_insert_le hvA hv_not_int w
      by_cases hwA : w ∈ A
      · have hw_er : w ∈ A.erase v := Finset.mem_erase.mpr ⟨hwv, hwA⟩
        have hw_ξ₁ : ξ₁ w = (internalDegree (A.erase v) w : ℤ) - 1 := by
          dsimp only [ξ₁]
          rw [postWaveSandpile_apply, hgw₁, ← internalDegree_def, hcrit_rem w hw_er]
          simp only [hw_er, ↓reduceIte]; omega
        have hw_layer : w ∈ innerBoundary A ∪ squareCorners A := by
          by_contra hnl
          have hm : w ∈ A \ (innerBoundary A ∪ squareCorners A) := Finset.mem_sdiff.mpr ⟨hwA, hnl⟩
          rw [sdiff_innerBoundary_union_squareCorners (by omega) hsq] at hm
          exact hw_not_int hm
        rcases Finset.mem_union.mp hw_layer with hw_ib | hw_c
        · have hdegA : internalDegree A w = 3 := internalDegree_eq_three_of_mem_innerBoundary hw_ib
          obtain ⟨z₀, _, hz₀_uniq⟩ :=
            existsUnique_neighbor_mem_squareInterior_of_mem_innerBoundary hsq (by omega) hw_ib
          have hcard_int : ((latticeGraph L).neighborFinset w ∩ squareInterior A).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb ↦ (hz₀_uniq a ha).trans (hz₀_uniq b hb).symm
          rw [hw_ξ₁]; omega
        · have hdegA : internalDegree A w = 2 := internalDegree_eq_two_of_mem_squareCorners hw_c
          have hdisj_c :=
            disjoint_neighborFinset_squareInterior_of_mem_squareCorners hsq (by omega) hw_c
          have hcard_int : ((latticeGraph L).neighborFinset w ∩ squareInterior A).card = 0 := by
            rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj_c, Finset.card_empty]
          rw [hw_ξ₁]; omega
      · have hw_ner : w ∉ A.erase v := fun h ↦ hwA (Finset.mem_of_mem_erase h)
        have hw_ξ₁ : ξ₁ w = η w + (internalDegree (A.erase v) w : ℤ) := by
          dsimp only [ξ₁]
          rw [postWaveSandpile_apply, hgw₁, ← internalDegree_def, removeGrains_apply]
          simp [hwv, hw_ner]
        have hcard_int : ((latticeGraph L).neighborFinset w ∩ squareInterior A).card = 0 := by
          apply Finset.card_eq_zero.mpr; ext z
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hzN hz_int
          have hadj_zw := ((SimpleGraph.mem_neighborFinset _ _ _).mp hzN).symm
          exact hwA (neighborFinset_subset_of_mem_squareInterior hz_int
            ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_zw))
        have hdegA_le1 : internalDegree A w ≤ 1 := internalDegree_le_one_of_notMem hsq hwA
        by_cases hdegA0 : internalDegree A w = 0
        · have hη_lt4 : η w < 4 := (isStable_iff.mp hη w).2
          rw [hw_ξ₁]; omega
        · have hη_le2 := noncritical_of_notMem_of_pos_internalDegree hη hgen hwA (by omega)
          rw [hw_ξ₁]; omega
  have hle_ξ₁ : ∀ w, w ≠ u₀ → ξ₁ w ≤ 3 := fun w _ ↦ by
    have := (isStable_iff.mp hξ₁_stab w).2; omega
  have hgw₂ : generatorWave ξ₁ B₁ = S₂ := by
    rw [generatorWave_eq_firstWave hξ₁_stab hB₁_gen hu₀,
      firstWave_eq_toFinset (hcrit_B₁ u₀ hu₀) hle_ξ₁ hwave₂, hfin_2]
  have hgws₂ : generatorWaveSize ξ₁ B₁ = (N - 2) ^ 2 + 1 := by
    rw [generatorWaveSize_def, hgw₂, Finset.card_insert_of_notMem hv_not_int, hsq_int.card]
  refine ⟨hξ₁_stab, hB₁_gen, hgw₂, hgws₂, ?_⟩
  have hu₃_not_int2 : u₃ ∉ squareInterior (squareInterior A) := by
    rcases Finset.mem_union.mp hu₃_outer with hb | hc
    · exact Finset.disjoint_right.mp (disjoint_squareInterior_innerBoundary _) hb
    · exact Finset.disjoint_right.mp (disjoint_squareInterior_squareCorners _) hc
  change remainingCritical ξ₁ B₁ = squareInterior (squareInterior A)
  ext u; rw [mem_remainingCritical_iff]; constructor
  · rintro ⟨huB₁, hu3⟩
    obtain ⟨hu_ne_u₃, hu_int⟩ := Finset.mem_erase.mp huB₁
    have huS₂ : u ∈ S₂ := Finset.mem_insert_of_mem hu_int
    have hnadj_vu : ¬ (latticeGraph L).Adj v u := fun hadj ↦
      hu_ne_u₃ (hu₃_uniq u (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hu_int⟩))
    rw [postWaveSandpile_apply, hgw₂, ← internalDegree_def, hcrit_B₁ u huB₁] at hu3
    simp only [huS₂, ↓reduceIte] at hu3
    dsimp only [S₂] at hu3
    rw [internalDegree_insert_of_not_adj (squareInterior A) hnadj_vu] at hu3
    exact mem_squareInterior.mpr ⟨hu_int, outsideLatticeDegree_eq_zero_iff.mpr (by omega)⟩
  · intro hu_int2
    have hu_int : u ∈ squareInterior A := squareInterior_subset _ hu_int2
    have hu_ne_u₃ : u ≠ u₃ := fun h ↦ hu₃_not_int2 (h ▸ hu_int2)
    have huB₁ : u ∈ B₁ := Finset.mem_erase.mpr ⟨hu_ne_u₃, hu_int⟩
    have huS₂ : u ∈ S₂ := Finset.mem_insert_of_mem hu_int
    have hnadj_vu : ¬ (latticeGraph L).Adj v u := fun hadj ↦
      hu_ne_u₃ (hu₃_uniq u (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hu_int⟩))
    refine ⟨huB₁, ?_⟩
    rw [postWaveSandpile_apply, hgw₂, ← internalDegree_def, hcrit_B₁ u huB₁]
    simp only [huS₂, ↓reduceIte]
    dsimp only [S₂]
    rw [internalDegree_insert_of_not_adj (squareInterior A) hnadj_vu,
      internalDegree_eq_four_of_mem_squareInterior hu_int2]
    omega

/-- Closed-form conditional expected avalanche size over the punctured generator $A \setminus \{v\}$
after emptying an inner-boundary vertex $v \in \delta^{\mathrm{in}}(A)$ of an $N \times N$ square
generator $A$ ($N \ge 3$) in a stable sandpile $\eta \in \Omega$. -/
theorem condExpAvalancheSize_removeGrains_erase_of_mem_innerBoundary {L N : ℕ}
    {η : Sandpile L} {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) {v : Vertex L} (hv : v ∈ innerBoundary A) :
    condExpAvalancheSize (removeGrains v η) (A.erase v) =
      ((N : ℝ) * (3 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 + 20 * (N : ℝ) ^ 2 - 60 * (N : ℝ) - 8)) /
        (30 * ((N : ℝ) ^ 2 - 1)) := by
  have hvA : v ∈ A := innerBoundary_subset A hv
  have hv_not_int : v ∉ squareInterior A :=
    Finset.disjoint_right.mp (disjoint_squareInterior_innerBoundary A) hv
  obtain ⟨hη_rem, hgen_rem⟩ :=
    isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen (by omega) hvA
  obtain ⟨u₃, hu₃_mem, hu₃_uniq⟩ :=
    existsUnique_neighbor_mem_squareInterior_of_mem_innerBoundary hsq hN hv
  have hu₃_int : u₃ ∈ squareInterior A := (Finset.mem_inter.mp hu₃_mem).2
  obtain ⟨_, _, hrem₁⟩ := postWave_innerBoundary_heights hη hsq hgen hN hv hu₃_mem hu₃_uniq
  by_cases hN3 : N = 3
  · subst hN3
    have hsq_int : IsSquareSet 1 (squareInterior A) := hsq.squareInterior le_rfl
    have hcard0 : ((squareInterior A).erase u₃).card = 0 := by
      rw [Finset.card_erase_of_mem hu₃_int, hsq_int.card]; rfl
    have hrem_not : ¬ (remainingCritical (removeGrains v η) (A.erase v)).Nonempty := by
      rw [hrem₁, Finset.card_eq_zero.mp hcard0]; exact Finset.not_nonempty_empty
    rw [condExpAvalancheSize_generator_rec hη_rem hgen_rem]
    simp only [hrem_not, ↓reduceIte,
      generatorWaveSize_removeGrains_erase_of_notMem_squareInterior
        hη hsq hgen (by omega) hvA hv_not_int]
    norm_num
  · have hN4 : 4 ≤ N := by omega
    obtain ⟨hξ₁_stab, hB₁_gen, _, hgws₂, hrem₂⟩ :=
      secondWave_innerBoundary_peel hη hsq hgen hN4 hv hu₃_mem hu₃_uniq
    set ξ₁ := postWaveSandpile (removeGrains v η) (A.erase v)
    set B₁ := (squareInterior A).erase u₃
    have hsq_int : IsSquareSet (N - 2) (squareInterior A) := hsq.squareInterior hN
    have hnext₁ : nextGenerators (removeGrains v η) (A.erase v) = {B₁} := by
      rw [nextGenerators_def, hrem₁]
      exact connectedComponentsOf_eq_singleton_of_connected hB₁_gen.1
    have hcard_er : (A.erase v).card = N ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem hvA, hsq.card]
    have hcard_B₁ : B₁.card = (N - 2) ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem hu₃_int, hsq_int.card]
    by_cases hN4_eq : N = 4
    · subst hN4_eq
      have hrem₂_not : ¬ (remainingCritical ξ₁ B₁).Nonempty := by
        rw [hrem₂, squareInterior_eq_empty_of_le_two hsq_int le_rfl]
        exact Finset.not_nonempty_empty
      have hB₁_exp : condExpAvalancheSize ξ₁ B₁ = 5 := by
        rw [condExpAvalancheSize_generator_rec hξ₁_stab hB₁_gen]
        simp only [hrem₂_not, ↓reduceIte, hgws₂]; norm_num
      rw [condExpAvalancheSize_generator_eq_add_sum hη_rem hgen_rem,
        generatorWaveSize_removeGrains_erase_of_notMem_squareInterior
          hη hsq hgen (by omega) hvA hv_not_int,
        hnext₁, Finset.sum_singleton, hcard_er, hcard_B₁, hB₁_exp]
      norm_num
    · have hN5 : 5 ≤ N := by omega
      have hsq_int2 : IsSquareSet (N - 4) (squareInterior (squareInterior A)) := by
        have hsub : N - 2 - 2 = N - 4 := by omega
        exact hsub ▸ hsq_int.squareInterior (by omega)
      have hnext₂ : nextGenerators ξ₁ B₁ = {squareInterior (squareInterior A)} := by
        rw [nextGenerators_def, hrem₂]
        exact connectedComponentsOf_eq_singleton_of_connected (connected_of_isSquareSet hsq_int2)
      have hξ₂_stab : IsStable (postWaveSandpile ξ₁ B₁) :=
        isStable_postWaveSandpile_of_two_le_card hξ₁_stab hB₁_gen (by
          rw [hcard_B₁]; have : 3 ≤ N - 2 := by omega
          have : 9 ≤ (N - 2) ^ 2 := by nlinarith
          omega)
      have hgen₂ : IsGenerator (postWaveSandpile ξ₁ B₁) (squareInterior (squareInterior A)) :=
        isGenerator_of_mem_nextGenerators hξ₁_stab hB₁_gen (by rw [hnext₂]; simp)
      rw [condExpAvalancheSize_generator_eq_add_sum hη_rem hgen_rem,
        generatorWaveSize_removeGrains_erase_of_notMem_squareInterior
          hη hsq hgen (by omega) hvA hv_not_int,
        hnext₁, Finset.sum_singleton, hcard_er, hcard_B₁,
        condExpAvalancheSize_generator_eq_add_sum hξ₁_stab hB₁_gen, hgws₂, hnext₂,
        Finset.sum_singleton, hcard_B₁, hsq_int2.card,
        condExpAvalancheSize_of_isSquareSet hξ₂_stab hsq_int2 hgen₂]
      set m : ℕ := N - 4
      have hm1 : 1 ≤ m := by omega
      have hNm : N = m + 4 := by omega
      have hNm2 : N - 2 = m + 2 := by omega
      have h1_m2 : 1 ≤ (m + 2) ^ 2 := by nlinarith
      have h1_m4 : 1 ≤ (m + 4) ^ 2 := by nlinarith
      rw [hNm2, hNm, Nat.cast_sub h1_m2, Nat.cast_sub h1_m4]; push_cast
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hm2_ne : ((m : ℝ) + 2) ^ 2 - 1 ≠ 0 := by
        have : (0 : ℝ) ≤ (m : ℝ) := by positivity
        nlinarith
      have hm4_ne : ((m : ℝ) + 4) ^ 2 - 1 ≠ 0 := by
        have : (0 : ℝ) ≤ (m : ℝ) := by positivity
        nlinarith
      field_simp [hm_ne, hm2_ne, hm4_ne]; ring

/-- Closed-form conditional expected avalanche size over the punctured generator $A \setminus \{v\}$
after emptying a non-corner ring vertex $v \in R_k(A) \setminus C(\bigcup_{j=1}^k R_j(A))$
($2 \le k \le \lceil N / 2 \rceil$) of an $N \times N$ square generator $A$ ($N \ge 3$) in a stable
sandpile $\eta \in \Omega$. -/
theorem condExpAvalancheSize_removeGrains_ring_noncorner_erase {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L}
    (hv : v ∈ squareRing N A k \
      squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) :
    condExpAvalancheSize (removeGrains v η) (A.erase v) =
      if Odd N then
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 6)) /
        (30 * ((N : ℝ) ^ 2 - 1))
      else
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 20 * (k : ℝ) * (2 * (k : ℝ) ^ 2 - 9 * (k : ℝ) + 1)) /
        (30 * ((N : ℝ) ^ 2 - 1)) := by
  induction N using Nat.strong_induction_on generalizing η A with
  | ind N ih =>
    by_cases htop : k = ceilHalf N
    · subst htop
      rw [squareRing_sdiff_squareCorners_biUnion hsq hk2 le_rfl,
        biUnion_squareRing_eq_self hsq] at hv
      rw [condExpAvalancheSize_removeGrains_erase_of_mem_innerBoundary hη hsq hgen hN hv]
      set c : ℕ := ceilHalf N
      have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hk2
      by_cases hodd : Odd N
      · simp only [hodd, ↓reduceIte]
        have h2c : (2 : ℝ) * (c : ℝ) = (N : ℝ) + 1 := by
          exact_mod_cast two_mul_ceilHalf_of_odd hodd
        have hNc : (N : ℝ) = 2 * (c : ℝ) - 1 := by linarith
        rw [hNc, div_eq_div_iff (by nlinarith) (by nlinarith)]; ring
      · simp only [hodd, ↓reduceIte]
        have heven : Even N := Nat.not_odd_iff_even.mp hodd
        have hNc : (N : ℝ) = 2 * (c : ℝ) := by
          exact_mod_cast (two_mul_ceilHalf_of_even heven).symm
        rw [hNc, div_eq_div_iff (by nlinarith) (by nlinarith)]; ring
    · have hlt : k < ceilHalf N := lt_of_le_of_ne hkm htop
      have hN5 : 5 ≤ N := by rw [ceilHalf_def] at hlt; omega
      have hceil_sub : ceilHalf N = ceilHalf (N - 2) + 1 := by
        have h2 : N - 2 + 2 = N := by omega
        rw [← ceilHalf_add_two (N - 2), h2]
      have hring_eq : squareRing N A k = squareRing (N - 2) (squareInterior A) k :=
        squareRing_eq_squareRing_squareInterior hsq hN (by omega) (by omega)
      have hv' : v ∈ squareRing (N - 2) (squareInterior A) k \
          squareCorners ((Finset.Icc 1 k).biUnion (squareRing (N - 2) (squareInterior A))) := by
        rwa [← hring_eq, ← biUnion_squareRing_eq_squareInterior hsq hN hlt]
      have hv_int : v ∈ squareInterior A :=
        squareRing_subset (N - 2) (squareInterior A) k (Finset.sdiff_subset hv')
      obtain ⟨η', hη', hgen', hrec⟩ :=
        exists_interior_sandpile_condExpAvalancheSize_removeGrains_erase
          hη hsq hgen (by omega) hv_int
      rw [hrec, ih (N - 2) (by omega) hη' (hsq.squareInterior hN) hgen' (by omega) (by omega) hv']
      have hodd_iff := odd_sub_two_iff (N := N) (by omega)
      by_cases hodd : Odd N
      · simp only [hodd, hodd_iff.mpr hodd, ↓reduceIte]
        exact peel_step_poly_id hN5 _
      · have hnodd_m : ¬ Odd (N - 2) := fun hm ↦ hodd (hodd_iff.mp hm)
        simp only [hodd, hnodd_m, ↓reduceIte]
        exact peel_step_poly_id hN5 _

/-- Closed-form conditional expected avalanche size $\mathbb{E}[X(\gamma_v \eta) \mid Y \in A]$
after emptying a non-corner ring vertex $v \in R_k(A) \setminus C(\bigcup_{j=1}^k R_j(A))$
($2 \le k \le \lceil N / 2 \rceil$) of an $N \times N$ square generator $A$ ($N \ge 3$) in a stable
sandpile $\eta \in \Omega$. -/
theorem condExpAvalancheSize_removeGrains_ring_noncorner {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L}
    (hv : v ∈ squareRing N A k \
      squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) :
    condExpAvalancheSize (removeGrains v η) A =
      if Odd N then
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 6)) /
        (30 * (N : ℝ) ^ 2)
      else
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 20 * (k : ℝ) * (2 * (k : ℝ) ^ 2 - 9 * (k : ℝ) + 1)) /
        (30 * (N : ℝ) ^ 2) := by
  have hvA : v ∈ A := squareRing_subset N A k (Finset.sdiff_subset hv)
  rw [condExpAvalancheSize_removeGrains_eq_mul_erase hη hsq hvA,
    condExpAvalancheSize_removeGrains_ring_noncorner_erase hη hsq hgen hN hk2 hkm hv]
  split_ifs <;> exact mul_erase_div_thirty_sq hN _

/-- Odd-$N$ specialization of `condExpAvalancheSize_removeGrains_ring_noncorner`. -/
theorem condExpAvalancheSize_removeGrains_ring_noncorner_of_odd {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (hodd : Odd N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L}
    (hv : v ∈ squareRing N A k \
      squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) :
    condExpAvalancheSize (removeGrains v η) A =
      (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
        18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 6)) /
      (30 * (N : ℝ) ^ 2) := by
  rw [condExpAvalancheSize_removeGrains_ring_noncorner hη hsq hgen hN hk2 hkm hv]; simp [hodd]

/-- Even-$N$ specialization of `condExpAvalancheSize_removeGrains_ring_noncorner`. -/
theorem condExpAvalancheSize_removeGrains_ring_noncorner_of_even {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (heven : Even N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L}
    (hv : v ∈ squareRing N A k \
      squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A))) :
    condExpAvalancheSize (removeGrains v η) A =
      (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
        18 * (N : ℝ) + 20 * (k : ℝ) * (2 * (k : ℝ) ^ 2 - 9 * (k : ℝ) + 1)) /
      (30 * (N : ℝ) ^ 2) := by
  rw [condExpAvalancheSize_removeGrains_ring_noncorner hη hsq hgen hN hk2 hkm hv]
  simp [Nat.not_odd_iff_even.mpr heven]

/-! ### Section 3: Characterization of Cornerstone Vertices -/

private lemma cornerstones_eq_of_eq_and_lt {L : ℕ} {η : Sandpile L} {A T : Finset (Vertex L)}
    (hpos : 0 < condExpAvalancheSize η A) (hT_ne : T.Nonempty) (hT_sub : T ⊆ A) {c : ℝ}
    (hT_eq : ∀ v ∈ T, condExpAvalancheSize (removeGrains v η) A = c)
    (h_lt : ∀ w ∈ A, w ∉ T → c < condExpAvalancheSize (removeGrains w η) A) :
    cornerstones η A = T := by
  obtain ⟨v₀, hv₀T⟩ := hT_ne
  ext v; rw [mem_cornerstones_iff_le_condExp_of_pos hpos]; constructor
  · rintro ⟨hvA, hmin⟩
    by_contra hvT
    have hlt := h_lt v hvA hvT
    have hle := hmin v₀ (hT_sub hv₀T)
    rw [hT_eq v₀ hv₀T] at hle; linarith
  · intro hvT
    refine ⟨hT_sub hvT, fun w hwA ↦ ?_⟩
    rw [hT_eq v hvT]
    by_cases hwT : w ∈ T
    · rw [hT_eq w hwT]
    · exact (h_lt w hwA hwT).le

private lemma odd_noncorner_poly_gt_of_ne_three {k : ℕ} (hk2 : 2 ≤ k) (hne3 : k ≠ 3) :
    (-450 : ℝ) < 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 6) := by
  by_cases hk_eq2 : k = 2
  · subst hk_eq2; norm_num
  · set d : ℕ := k - 4
    have hkd : (k : ℝ) = (d : ℝ) + 4 := by exact_mod_cast (by omega : k = d + 4)
    rw [hkd]
    have hexp : 10 * (4 * ((d : ℝ) + 4) ^ 3 - 24 * ((d : ℝ) + 4) ^ 2 + 23 * ((d : ℝ) + 4) - 6) -
        (-450) = 10 * (4 * (d : ℝ) ^ 3 + 24 * (d : ℝ) ^ 2 + 23 * (d : ℝ) + 3) := by ring
    have hpos : (0 : ℝ) < 10 * (4 * (d : ℝ) ^ 3 + 24 * (d : ℝ) ^ 2 + 23 * (d : ℝ) + 3) := by
      positivity
    linarith

private lemma odd_corner_poly_gt {k : ℕ} (hk2 : 2 ≤ k) :
    (-450 : ℝ) < 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 3) := by
  by_cases hk_le3 : k ≤ 3
  · rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> norm_num
  · linarith [odd_noncorner_poly_gt_of_ne_three hk2 (by omega)]

private lemma even_noncorner_poly_gt_of_ne_three {k : ℕ} (hk2 : 2 ≤ k) (hne3 : k ≠ 3) :
    (-480 : ℝ) < 20 * (k : ℝ) * (2 * (k : ℝ) ^ 2 - 9 * (k : ℝ) + 1) := by
  by_cases hk_eq2 : k = 2
  · subst hk_eq2; norm_num
  · set d : ℕ := k - 4
    have hkd : (k : ℝ) = (d : ℝ) + 4 := by exact_mod_cast (by omega : k = d + 4)
    rw [hkd]
    have hexp : 20 * ((d : ℝ) + 4) * (2 * ((d : ℝ) + 4) ^ 2 - 9 * ((d : ℝ) + 4) + 1) - (-480) =
        20 * (2 * (d : ℝ) ^ 3 + 15 * (d : ℝ) ^ 2 + 25 * (d : ℝ) + 12) := by ring
    have hpos : (0 : ℝ) < 20 * (2 * (d : ℝ) ^ 3 + 15 * (d : ℝ) ^ 2 + 25 * (d : ℝ) + 12) := by
      positivity
    linarith

private lemma even_corner_poly_gt {k : ℕ} (hk2 : 2 ≤ k) :
    (-480 : ℝ) < 10 * (4 * (k : ℝ) ^ 3 - 18 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 3) := by
  by_cases hk_le3 : k ≤ 3
  · rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> norm_num
  · linarith [even_noncorner_poly_gt_of_ne_three hk2 (by omega)]

/-- Scale-free characterization of the cornerstone vertex set $B^*_A(\eta)$ of an $N \times N$
square generator $A$ in a stable sandpile $\eta \in \Omega$: $R_1(A)$ for $N \in \{1, 2\}$,
$R_2(A) \setminus C(A)$ for $N \in \{3, 4\}$, and $R_3(A) \setminus C(\bigcup_{j=1}^3 R_j(A))$ for
all $N \ge 5$. -/
theorem cornerstones_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) :
    cornerstones η A =
      if N ≤ 2 then squareRing N A 1
      else if N ≤ 4 then squareRing N A 2 \ squareCorners A
      else squareRing N A 3 \ squareCorners ((Finset.Icc 1 3).biUnion (squareRing N A)) := by
  have hN1 : 1 ≤ N := (Eq.mp (isSquareSet_def N A) hsq).1
  have hpos : 0 < condExpAvalancheSize η A := condExpAvalancheSize_pos_of_isGenerator hη hgen
  by_cases hN2 : N ≤ 2
  · simp only [hN2, ↓reduceIte]
    rcases (by omega : N = 1 ∨ N = 2) with rfl | rfl
    · rw [squareRing_one_one]
      refine cornerstones_eq_of_eq_and_lt hpos hsq.nonempty (Finset.Subset.refl A)
        (c := 0) (fun v hv ↦ ?_) (fun _ hw hnot ↦ False.elim (hnot hw))
      rw [condExpAvalancheSize_removeGrains_eq_mul_erase hη hsq hv]; norm_num
    · rw [squareRing_two_one]
      refine cornerstones_eq_of_eq_and_lt hpos hsq.nonempty (Finset.Subset.refl A)
        (c := 9 / 4) (fun v hv ↦ ?_) (fun _ hw hnot ↦ False.elim (hnot hw))
      have hv_r1 : v ∈ squareRing 2 A 1 := by rwa [squareRing_two_one]
      rw [condExpAvalancheSize_removeGrains_center_of_even hη hsq hgen le_rfl ⟨1, rfl⟩ hv_r1]
      norm_num
  · simp only [hN2, ↓reduceIte]
    by_cases hN4 : N ≤ 4
    · simp only [hN4, ↓reduceIte]
      rcases (by omega : N = 3 ∨ N = 4) with rfl | rfl
      · have hbiU : (Finset.Icc 1 2).biUnion (squareRing 3 A) = A := by
          rw [← ceilHalf_three]; exact biUnion_squareRing_eq_self hsq
        have hT_ne : (squareRing 3 A 2 \ squareCorners A).Nonempty := by
          have hib := squareRing_sdiff_squareCorners_biUnion hsq le_rfl (by rw [ceilHalf_three])
          have hne := nonempty_innerBoundary_biUnion_squareRing hsq le_rfl (by rw [ceilHalf_three])
          rw [← hib] at hne; rwa [hbiU] at hne
        refine cornerstones_eq_of_eq_and_lt hpos hT_ne
          (Finset.sdiff_subset.trans (squareRing_subset 3 A 2)) (c := 64 / 9)
          (fun v hv ↦ ?_) (fun w hwA hwT ↦ ?_)
        · have hv' : v ∈ squareRing 3 A 2 \
              squareCorners ((Finset.Icc 1 2).biUnion (squareRing 3 A)) := by rwa [hbiU]
          rw [condExpAvalancheSize_removeGrains_ring_noncorner_of_odd hη hsq hgen le_rfl
            ⟨1, rfl⟩ le_rfl (by rw [ceilHalf_three]) hv']; norm_num
        · rcases mem_squareSet_ring_trichotomy hsq hwA with hw1 | ⟨k, hk, hwk⟩ | ⟨k, hk, hwk⟩
          · rw [condExpAvalancheSize_removeGrains_center_of_odd hη hsq hgen (by omega) ⟨1, rfl⟩ hw1]
            norm_num
          · have hk2 : k = 2 := by rw [Finset.mem_Icc, ceilHalf_three] at hk; omega
            subst hk2; rw [hbiU] at hwk; exact False.elim (hwT hwk)
          · have hk2 : k = 2 := by rw [Finset.mem_Icc, ceilHalf_three] at hk; omega
            subst hk2
            rw [condExpAvalancheSize_removeGrains_ring_corner_of_odd hη hsq hgen le_rfl
              ⟨1, rfl⟩ le_rfl (by rw [ceilHalf_three]) hwk]; norm_num
      · have hbiU : (Finset.Icc 1 2).biUnion (squareRing 4 A) = A := by
          rw [← ceilHalf_four]; exact biUnion_squareRing_eq_self hsq
        have hT_ne : (squareRing 4 A 2 \ squareCorners A).Nonempty := by
          have hib := squareRing_sdiff_squareCorners_biUnion hsq le_rfl (by rw [ceilHalf_four])
          have hne := nonempty_innerBoundary_biUnion_squareRing hsq le_rfl (by rw [ceilHalf_four])
          rw [← hib] at hne; rwa [hbiU] at hne
        refine cornerstones_eq_of_eq_and_lt hpos hT_ne
          (Finset.sdiff_subset.trans (squareRing_subset 4 A 2)) (c := 15)
          (fun v hv ↦ ?_) (fun w hwA hwT ↦ ?_)
        · have hv' : v ∈ squareRing 4 A 2 \
              squareCorners ((Finset.Icc 1 2).biUnion (squareRing 4 A)) := by rwa [hbiU]
          rw [condExpAvalancheSize_removeGrains_ring_noncorner_of_even hη hsq hgen (by omega)
            ⟨2, rfl⟩ le_rfl (by rw [ceilHalf_four]) hv']; norm_num
        · rcases mem_squareSet_ring_trichotomy hsq hwA with hw1 | ⟨k, hk, hwk⟩ | ⟨k, hk, hwk⟩
          · rw [condExpAvalancheSize_removeGrains_center_of_even hη hsq hgen (by omega)
              ⟨2, rfl⟩ hw1]; norm_num
          · have hk2 : k = 2 := by rw [Finset.mem_Icc, ceilHalf_four] at hk; omega
            subst hk2; rw [hbiU] at hwk; exact False.elim (hwT hwk)
          · have hk2 : k = 2 := by rw [Finset.mem_Icc, ceilHalf_four] at hk; omega
            subst hk2
            rw [condExpAvalancheSize_removeGrains_ring_corner_of_even hη hsq hgen (by omega)
              ⟨2, rfl⟩ le_rfl (by rw [ceilHalf_four]) hwk]; norm_num
    · simp only [hN4, ↓reduceIte]
      have hN5 : 5 ≤ N := by omega
      have h3m : 3 ≤ ceilHalf N := three_le_ceilHalf hN5
      let T := squareRing N A 3 \ squareCorners ((Finset.Icc 1 3).biUnion (squareRing N A))
      have hT_ne : T.Nonempty := by
        dsimp only [T]
        rw [squareRing_sdiff_squareCorners_biUnion hsq (by omega) h3m]
        exact nonempty_innerBoundary_biUnion_squareRing hsq (by omega) h3m
      have hT_sub : T ⊆ A := Finset.sdiff_subset.trans (squareRing_subset N A 3)
      have hden_pos : (0 : ℝ) < 30 * (N : ℝ) ^ 2 := by positivity
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      set P : ℝ := 3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 -
        15 * (N : ℝ) ^ 2 - 18 * (N : ℝ)
      by_cases hodd : Odd N
      · refine cornerstones_eq_of_eq_and_lt hpos hT_ne hT_sub
          (c := (P - 450) / (30 * (N : ℝ) ^ 2)) (fun v hv ↦ ?_) (fun w hwA hwT ↦ ?_)
        · rw [condExpAvalancheSize_removeGrains_ring_noncorner_of_odd hη hsq hgen (by omega)
            hodd (by omega) h3m hv]; dsimp only [P]; ring
        · rcases mem_squareSet_ring_trichotomy hsq hwA with hw1 | ⟨k, hk, hwk⟩ | ⟨k, hk, hwk⟩
          · rw [condExpAvalancheSize_removeGrains_center_of_odd hη hsq hgen (by omega) hodd hw1]
            have heq : (((N : ℝ) ^ 2 - 1) * ((N : ℝ) ^ 2 + 5 * (N : ℝ) + 6)) / (10 * (N : ℝ)) =
                P / (30 * (N : ℝ) ^ 2) := by dsimp only [P]; field_simp [hN_ne]; ring
            rw [heq, div_lt_div_iff_of_pos_right hden_pos]; linarith
          · obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
            have hne3 : k ≠ 3 := by rintro rfl; exact hwT hwk
            have hgt := odd_noncorner_poly_gt_of_ne_three hk2 hne3
            rw [condExpAvalancheSize_removeGrains_ring_noncorner_of_odd hη hsq hgen (by omega)
              hodd hk2 hkm hwk, div_lt_div_iff_of_pos_right hden_pos]; dsimp only [P]; linarith
          · obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
            have hgt := odd_corner_poly_gt hk2
            rw [condExpAvalancheSize_removeGrains_ring_corner_of_odd hη hsq hgen (by omega)
              hodd hk2 hkm hwk, div_lt_div_iff_of_pos_right hden_pos]; dsimp only [P]; linarith
      · have heven : Even N := Nat.not_odd_iff_even.mp hodd
        refine cornerstones_eq_of_eq_and_lt hpos hT_ne hT_sub
          (c := (P - 480) / (30 * (N : ℝ) ^ 2)) (fun v hv ↦ ?_) (fun w hwA hwT ↦ ?_)
        · rw [condExpAvalancheSize_removeGrains_ring_noncorner_of_even hη hsq hgen (by omega)
            heven (by omega) h3m hv]; dsimp only [P]; ring
        · rcases mem_squareSet_ring_trichotomy hsq hwA with hw1 | ⟨k, hk, hwk⟩ | ⟨k, hk, hwk⟩
          · rw [condExpAvalancheSize_removeGrains_center_of_even hη hsq hgen (by omega) heven hw1]
            have heq : ((N : ℝ) ^ 5 + 5 * (N : ℝ) ^ 4 + 5 * (N : ℝ) ^ 3 -
                5 * (N : ℝ) ^ 2 - 6 * (N : ℝ) - 30) / (10 * (N : ℝ) ^ 2) =
                (P - 90) / (30 * (N : ℝ) ^ 2) := by dsimp only [P]; field_simp [hN_ne]; ring
            rw [heq, div_lt_div_iff_of_pos_right hden_pos]; linarith
          · obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
            have hne3 : k ≠ 3 := by rintro rfl; exact hwT hwk
            have hgt := even_noncorner_poly_gt_of_ne_three hk2 hne3
            rw [condExpAvalancheSize_removeGrains_ring_noncorner_of_even hη hsq hgen (by omega)
              heven hk2 hkm hwk, div_lt_div_iff_of_pos_right hden_pos]; dsimp only [P]; linarith
          · obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
            have hgt := even_corner_poly_gt hk2
            rw [condExpAvalancheSize_removeGrains_ring_corner_of_even hη hsq hgen (by omega)
              heven hk2 hkm hwk, div_lt_div_iff_of_pos_right hden_pos]; dsimp only [P]; linarith

/-! ### Section 4: Closed-Form Stability Level of Square Generators -/

/-- Exact stability level $\lambda(\eta, A)$ of an $N \times N$ square generator $A$ in a stable
sandpile $\eta \in \Omega$. -/
theorem stabilityLevel_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) :
    stabilityLevel η A =
      if N = 1 then 0
      else if N = 2 then 9 / 16
      else if N = 3 then 32 / 41
      else if N = 4 then 15 / 17
      else if Odd N then
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) - 450) /
        ((N : ℝ) * (3 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 + 20 * (N : ℝ) ^ 2 - 8))
      else
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) - 480) /
        ((N : ℝ) * (3 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 + 20 * (N : ℝ) ^ 2 - 8)) := by
  have hN1 : 1 ≤ N := (Eq.mp (isSquareSet_def N A) hsq).1
  obtain ⟨v, hv_cs⟩ := cornerstones_nonempty_of_nonempty η hsq.nonempty
  rw [stabilityLevel_eq_of_mem_cornerstones hv_cs, condExpAvalancheSize_of_isSquareSet hη hsq hgen]
  rw [cornerstones_of_isSquareSet hη hsq hgen] at hv_cs
  by_cases h1 : N = 1
  · subst h1; simp only [↓reduceIte]
    have hvA : v ∈ A := by simpa using hv_cs
    rw [condExpAvalancheSize_removeGrains_eq_mul_erase hη hsq hvA]; norm_num
  · simp only [h1, ↓reduceIte]
    by_cases h2 : N = 2
    · subst h2; simp only [↓reduceIte] at hv_cs ⊢
      rw [condExpAvalancheSize_removeGrains_center_of_even hη hsq hgen le_rfl ⟨1, rfl⟩ hv_cs]
      norm_num
    · simp only [h2, ↓reduceIte]
      by_cases h3 : N = 3
      · subst h3
        have hnot32 : ¬ (3 : ℕ) ≤ 2 := by decide
        have h34 : (3 : ℕ) ≤ 4 := by decide
        simp only [hnot32, h34, ↓reduceIte] at hv_cs ⊢
        have hbiU : (Finset.Icc 1 2).biUnion (squareRing 3 A) = A := by
          rw [← ceilHalf_three]; exact biUnion_squareRing_eq_self hsq
        have hv' : v ∈ squareRing 3 A 2 \
            squareCorners ((Finset.Icc 1 2).biUnion (squareRing 3 A)) := by rwa [hbiU]
        rw [condExpAvalancheSize_removeGrains_ring_noncorner_of_odd hη hsq hgen le_rfl
          ⟨1, rfl⟩ le_rfl (by rw [ceilHalf_three]) hv']; norm_num
      · simp only [h3, ↓reduceIte]
        by_cases h4 : N = 4
        · subst h4
          have hnot42 : ¬ (4 : ℕ) ≤ 2 := by decide
          simp only [hnot42, le_rfl, ↓reduceIte] at hv_cs ⊢
          have hbiU : (Finset.Icc 1 2).biUnion (squareRing 4 A) = A := by
            rw [← ceilHalf_four]; exact biUnion_squareRing_eq_self hsq
          have hv' : v ∈ squareRing 4 A 2 \
              squareCorners ((Finset.Icc 1 2).biUnion (squareRing 4 A)) := by rwa [hbiU]
          rw [condExpAvalancheSize_removeGrains_ring_noncorner_of_even hη hsq hgen (by omega)
            ⟨2, rfl⟩ le_rfl (by rw [ceilHalf_four]) hv']; norm_num
        · simp only [h4, ↓reduceIte]
          have hN5 : 5 ≤ N := by omega
          have hnot2 : ¬ N ≤ 2 := by omega
          have hnot4 : ¬ N ≤ 4 := by omega
          simp only [hnot2, hnot4, ↓reduceIte] at hv_cs
          have h3m : 3 ≤ ceilHalf N := three_le_ceilHalf hN5
          have hN_ge : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
          have hN_ne : (N : ℝ) ≠ 0 := by positivity
          have hpoly_ne :
              3 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 + 20 * (N : ℝ) ^ 2 - 8 ≠ 0 := by
            have : (0 : ℝ) < 3 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 + 20 * (N : ℝ) ^ 2 - 8 := by
              nlinarith
            exact this.ne'
          rw [condExpAvalancheSize_removeGrains_ring_noncorner hη hsq hgen (by omega)
            (by omega) h3m hv_cs]
          split_ifs <;> (field_simp [hN_ne, hpoly_ne]; ring)

/-! ### Section 5: Interior-Square Literal Box Corollaries, Counterexample & Non-Vacuity -/

private lemma boxCorners_biUnion_boxSquareRing_eq {L N k : ℕ} {A : Finset (Vertex L)}
    (hint : IsInteriorSquare N A) :
    boxCorners ((Finset.Icc 1 k).biUnion (boxSquareRing N A)) =
      squareCorners ((Finset.Icc 1 k).biUnion (squareRing N A)) := by
  have hbiU : (Finset.Icc 1 k).biUnion (boxSquareRing N A) =
      (Finset.Icc 1 k).biUnion (squareRing N A) :=
    Finset.biUnion_congr rfl fun j _ ↦ boxSquareRing_eq_squareRing_of_isInteriorSquare hint j
  rw [hbiU]
  exact boxCorners_eq_squareCorners fun u hu ↦
    hint.interior_coords u (Finset.biUnion_subset.mpr (fun j _ ↦ squareRing_subset N A j) hu)

/-- Interior-square center-ring intervention formula in terms of literal $V$-restricted
`boxSquareRing`. -/
theorem condExpAvalancheSize_removeGrains_center_box {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hint : IsInteriorSquare N A)
    (hgen : IsGenerator η A) (hN : 2 ≤ N) {v : Vertex L} (hv : v ∈ boxSquareRing N A 1) :
    condExpAvalancheSize (removeGrains v η) A =
      if Odd N then
        (((N : ℝ) ^ 2 - 1) * ((N : ℝ) ^ 2 + 5 * (N : ℝ) + 6)) / (10 * (N : ℝ))
      else
        ((N : ℝ) ^ 5 + 5 * (N : ℝ) ^ 4 + 5 * (N : ℝ) ^ 3 - 5 * (N : ℝ) ^ 2 -
          6 * (N : ℝ) - 30) / (10 * (N : ℝ) ^ 2) := by
  rw [boxSquareRing_eq_squareRing_of_isInteriorSquare hint 1] at hv
  exact condExpAvalancheSize_removeGrains_center hη hint.isSquareSet hgen hN hv

/-- Interior-square non-corner ring intervention formula in terms of literal $V$-restricted
`boxSquareRing` and `boxCorners`. -/
theorem condExpAvalancheSize_removeGrains_ring_noncorner_box {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hint : IsInteriorSquare N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L}
    (hv : v ∈ boxSquareRing N A k \
      boxCorners ((Finset.Icc 1 k).biUnion (boxSquareRing N A))) :
    condExpAvalancheSize (removeGrains v η) A =
      if Odd N then
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 6)) /
        (30 * (N : ℝ) ^ 2)
      else
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 20 * (k : ℝ) * (2 * (k : ℝ) ^ 2 - 9 * (k : ℝ) + 1)) /
        (30 * (N : ℝ) ^ 2) := by
  rw [boxSquareRing_eq_squareRing_of_isInteriorSquare hint k,
    boxCorners_biUnion_boxSquareRing_eq hint] at hv
  exact condExpAvalancheSize_removeGrains_ring_noncorner hη hint.isSquareSet hgen hN hk2 hkm hv

/-- Interior-square concentric subsquare corner intervention formula in terms of literal
$V$-restricted `boxSquareRing` and `boxCorners`. -/
theorem condExpAvalancheSize_removeGrains_ring_corner_box {L N k : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hint : IsInteriorSquare N A)
    (hgen : IsGenerator η A) (hN : 3 ≤ N) (hk2 : 2 ≤ k) (hkm : k ≤ ceilHalf N)
    {v : Vertex L}
    (hv : v ∈ boxCorners ((Finset.Icc 1 k).biUnion (boxSquareRing N A))) :
    condExpAvalancheSize (removeGrains v η) A =
      if Odd N then
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 24 * (k : ℝ) ^ 2 + 23 * (k : ℝ) - 3)) /
        (30 * (N : ℝ) ^ 2)
      else
        (3 * (N : ℝ) ^ 5 + 15 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 - 15 * (N : ℝ) ^ 2 -
          18 * (N : ℝ) + 10 * (4 * (k : ℝ) ^ 3 - 18 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 3)) /
        (30 * (N : ℝ) ^ 2) := by
  rw [boxCorners_biUnion_boxSquareRing_eq hint] at hv
  exact condExpAvalancheSize_removeGrains_ring_corner hη hint.isSquareSet hgen hN hk2 hkm hv

/-- Cornerstone characterization for strictly interior $N \times N$ square generators
(`IsInteriorSquare N A`) phrased directly in terms of literal $V$-restricted `boxSquareRing` and
`boxCorners`. -/
theorem cornerstones_of_isInteriorSquare_box {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hint : IsInteriorSquare N A)
    (hgen : IsGenerator η A) :
    cornerstones η A =
      if N ≤ 2 then boxSquareRing N A 1
      else if N ≤ 4 then boxSquareRing N A 2 \ boxCorners A
      else boxSquareRing N A 3 \ boxCorners ((Finset.Icc 1 3).biUnion (boxSquareRing N A)) := by
  rw [cornerstones_of_isSquareSet hη hint.isSquareSet hgen,
    boxSquareRing_eq_squareRing_of_isInteriorSquare hint 1,
    boxSquareRing_eq_squareRing_of_isInteriorSquare hint 2,
    boxSquareRing_eq_squareRing_of_isInteriorSquare hint 3,
    hint.boxCorners_eq, boxCorners_biUnion_boxSquareRing_eq hint]

/-- Boundary-touching counterexample on the $4 \times 4$ wired lattice: for the $3 \times 3$ square
generator $A = \mathrm{squareSet}\,4\,0\,0\,3$ touching the sink boundary, the box corner $(0, 0)$
lies in the literal $V$-restricted center ring `boxSquareRing 3 A 1` yet yields
$\mathbb{E}[X(\gamma_{(0,0)} \eta) \mid Y \in A] = 65 / 9 \ne 8$, and the true cornerstone set
`cornerstones η A` differs from `boxSquareRing 3 A 2 \ boxCorners A`. -/
theorem boxSquareRing_boundary_counterexample :
    let A : Finset (Vertex 4) := squareSet 4 0 0 3
    let η : Sandpile 4 := fun v ↦ if v ∈ A then 3 else 0
    IsStable η ∧ IsSquareSet 3 A ∧ IsGenerator η A ∧
      ((0 : Fin 4), (0 : Fin 4)) ∈ boxSquareRing 3 A 1 ∧
      condExpAvalancheSize (removeGrains ((0 : Fin 4), (0 : Fin 4)) η) A = 65 / 9 ∧
      cornerstones η A ≠ boxSquareRing 3 A 2 \ boxCorners A := by
  dsimp only
  let A : Finset (Vertex 4) := squareSet 4 0 0 3
  let η : Sandpile 4 := fun v ↦ if v ∈ A then 3 else 0
  let v₀ : Vertex 4 := ((0 : Fin 4), (0 : Fin 4))
  let v₁ : Vertex 4 := ((0 : Fin 4), (1 : Fin 4))
  have hη : IsStable η := by
    rw [isStable_iff]; intro v; dsimp only [η]; split_ifs <;> omega
  have hsq : IsSquareSet 3 A := by
    rw [isSquareSet_def]; exact ⟨by omega, 0, 0, by omega, by omega, rfl⟩
  have hgen : IsGenerator η A := by
    rw [isGenerator_def]
    refine ⟨connected_of_isSquareSet hsq, fun v hv ↦ by simp [η, hv], ?_⟩
    intro v _ w _ hw3; by_contra hwA; simp [η, hwA] at hw3
  have hv₀_box : v₀ ∈ boxSquareRing 3 A 1 := by decide
  have hbiU : (Finset.Icc 1 2).biUnion (squareRing 3 A) = A := by
    rw [← ceilHalf_three]; exact biUnion_squareRing_eq_self hsq
  have hv₀_corner : v₀ ∈ squareCorners ((Finset.Icc 1 2).biUnion (squareRing 3 A)) := by
    rw [hbiU, mem_squareCorners_squareSet_iff (by omega) (by omega) (by omega)]
    simp [v₀]
  have hexp : condExpAvalancheSize (removeGrains v₀ η) A = 65 / 9 := by
    rw [condExpAvalancheSize_removeGrains_ring_corner_of_odd hη hsq hgen le_rfl ⟨1, rfl⟩
      le_rfl (by rw [ceilHalf_three]) hv₀_corner]; norm_num
  have hcs_ne : cornerstones η A ≠ boxSquareRing 3 A 2 \ boxCorners A := by
    rw [cornerstones_of_isSquareSet hη hsq hgen]
    have hnot32 : ¬ (3 : ℕ) ≤ 2 := by decide
    have h34 : (3 : ℕ) ≤ 4 := by decide
    simp only [hnot32, h34, ↓reduceIte]
    intro heq
    have hv₁_in : v₁ ∈ squareRing 3 A 2 \ squareCorners A := by
      have hib := squareRing_sdiff_squareCorners_biUnion hsq le_rfl (by rw [ceilHalf_three])
      rw [hbiU] at hib
      rw [hib, mem_innerBoundary_squareSet_iff le_rfl (by omega) (by omega)]
      exact Or.inl ⟨Or.inl rfl, by decide, by decide⟩
    have hv₁_not : v₁ ∉ boxSquareRing 3 A 2 \ boxCorners A := by decide
    exact hv₁_not (heq ▸ hv₁_in)
  exact ⟨hη, hsq, hgen, hv₀_box, hexp, hcs_ne⟩

/-- Joint non-vacuity witness in the generic $N \ge 5$ regime: on the $7 \times 7$ wired lattice,
the strictly interior $5 \times 5$ critical square $A = \mathrm{squareSet}\,7\,1\,1\,5$ surrounded
by height-$1$ vertices is a genuine interior square generator with conditional expected avalanche
size $707 / 25$, depth $3$, $12$-vertex cornerstone set $R_3(A) \setminus C(A)$, and stability level
$657 / 707$. -/
theorem interiorSquareFive_in_seven_nonvacuous :
    let A : Finset (Vertex 7) := squareSet 7 1 1 5
    let η : Sandpile 7 := fun v ↦ if v ∈ A then 3 else 1
    IsStable η ∧ IsInteriorSquare 5 A ∧ IsSquareSet 5 A ∧ IsGenerator η A ∧
      condExpAvalancheSize η A = 707 / 25 ∧ generatorDepth η A = 3 ∧
      cornerstones η A = squareRing 5 A 3 \ squareCorners A ∧
      (cornerstones η A).card = 12 ∧ stabilityLevel η A = 657 / 707 := by
  dsimp only
  let A : Finset (Vertex 7) := squareSet 7 1 1 5
  let η : Sandpile 7 := fun v ↦ if v ∈ A then 3 else 1
  have hη : IsStable η := by
    rw [isStable_iff]; intro v; dsimp only [η]; split_ifs <;> omega
  have hint : IsInteriorSquare 5 A := by
    rw [isInteriorSquare_def]
    exact ⟨by omega, 1, 1, by omega, by omega, by omega, by omega, rfl⟩
  have hsq : IsSquareSet 5 A := hint.isSquareSet
  have hgen : IsGenerator η A := by
    rw [isGenerator_def]
    refine ⟨connected_of_isSquareSet hsq, fun v hv ↦ by simp [η, hv], ?_⟩
    intro v _ w _ hw3; by_contra hwA; simp [η, hwA] at hw3
  have hceil5 : ceilHalf 5 = 3 := by rw [ceilHalf_def]
  have hbiU : (Finset.Icc 1 3).biUnion (squareRing 5 A) = A := by
    rw [← hceil5]; exact biUnion_squareRing_eq_self hsq
  have hcs : cornerstones η A = squareRing 5 A 3 \ squareCorners A := by
    rw [cornerstones_of_isSquareSet hη hsq hgen]
    have hnot52 : ¬ (5 : ℕ) ≤ 2 := by decide
    have hnot54 : ¬ (5 : ℕ) ≤ 4 := by decide
    simp only [hnot52, hnot54, ↓reduceIte, hbiU]
  have hcard : (cornerstones η A).card = 12 := by
    have hib := squareRing_sdiff_squareCorners_biUnion hsq (by omega : 2 ≤ 3) (by rw [hceil5])
    rw [hbiU] at hib
    rw [hcs, hib]
    exact card_innerBoundary_squareSet (L := 7) (r₀ := 1) (c₀ := 1) (N := 5)
      (by omega) (by omega) (by omega)
  refine ⟨hη, hint, hsq, hgen, ?_, ?_, hcs, hcard, ?_⟩
  · rw [condExpAvalancheSize_of_isSquareSet hη hsq hgen]; norm_num
  · rw [generatorDepth_of_isSquareSet hη hsq hgen, hceil5]
  · rw [stabilityLevel_of_isSquareSet hη hsq hgen]
    have h51 : (5 : ℕ) ≠ 1 := by decide
    have h52 : (5 : ℕ) ≠ 2 := by decide
    have h53 : (5 : ℕ) ≠ 3 := by decide
    have h54 : (5 : ℕ) ≠ 4 := by decide
    have hodd5 : Odd 5 := ⟨2, rfl⟩
    simp only [h51, h52, h53, h54, hodd5, ↓reduceIte]; norm_num

end Papers.arxiv_2603_24459

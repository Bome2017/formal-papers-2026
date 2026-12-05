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

public import Papers.arxiv_2603_24459.SquareRings
public import Papers.arxiv_2603_24459.WaveDecomposition

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Avalanches, Generator Depth, and Center Interventions on Square Generators

Exact wave-peeling dynamics, closed-form conditional expected avalanche sizes, local confinement
bounds, generator depths, punctured-square conditioning, unified interior-puncture wave peeling,
and center-ring grain-removal expectations for $N \times N$ square generators in the two-dimensional
Abelian sandpile model, formalized under standard Lean axioms.

## Main declarations
- `generatorWave_of_isSquareSet`, `generatorWaveSize_of_isSquareSet`,
  `postWaveSandpile_of_isSquareSet`, `remainingCritical_of_isSquareSet`,
  `nextGenerators_of_isSquareSet_of_three_le`, `isGenerator_squareInterior_postWaveSandpile`:
  single-wave peeling of an intact $N \times N$ square generator $A$ into its concentric
  $(N - 2) \times (N - 2)$ interior `squareInterior A`.
- `condExpAvalancheSize_of_isSquareSet`: exact conditional expected avalanche size
  $\mathbb{E}[X(\eta) \mid Y \in A] = (3 N^4 + 15 N^3 + 20 N^2 - 8) / (30 N)$ of an $N \times N$
  square generator $A$.
- `topplingCount_eq_zero_of_notMem_of_isSquareSet`,
  `relax_addGrain_eq_of_notMem_union_outerBoundary`,
  `condExpAvalancheSize_le_of_isSquareSet_of_outerBoundary_noncritical`: confinement of avalanches
  inside a square generator and monotone upper bound for any stable sandpile on an $N \times N$
  square surrounded by noncritical outer-boundary vertices.
- `generatorDepth_of_isSquareSet`: exact depth $\rho(\eta, A) = \lceil N / 2 \rceil$ of an
  $N \times N$ square generator $A$.
- `isGenerator_removeGrains_erase_of_isSquareSet`, `condExpAvalancheSize_removeGrains_eq_mul_erase`,
  `punctured_interior_wave_peel`,
  `condExpAvalancheSize_removeGrains_erase_of_mem_squareInterior_three`,
  `exists_interior_sandpile_condExpAvalancheSize_removeGrains_erase`: punctured-square conditioning
  and unified wave-peeling reduction for grain removal at any interior vertex
  $v \in \mathrm{int}(A)$.
- `condExpAvalancheSize_removeGrains_center_erase`, `condExpAvalancheSize_removeGrains_center`,
  `condExpAvalancheSize_removeGrains_center_of_odd`,
  `condExpAvalancheSize_removeGrains_center_of_even`: exact conditional expected avalanche size
  after emptying a center-ring vertex $v \in R_1(A)$.

## Source correspondence
- `20260316.tex` (`arXiv:2603.24459v1`), Section 4 (lines 450–656):
  Theorem 4.1 (`\label{thm_exp_av_size_square}`, eq. `\label{exp_av_size_square}`), Remark 1
  (`\label{remark}`), Theorem 4.2 (`\label{thm_depth_square}`, eq. `\label{depth_square_expr}`),
  and Lemma 4.3 (`\label{lem_cornerstones_center}`, eqs. `\label{Exp_av_size_center}` and
  `\label{Exp_av_size_center_2}`).
-/

@[expose] public section

namespace Papers.arxiv_2603_24459

/-! ### Private List-Multiplicity and Degree Helpers -/

private lemma list_count_le_one_of_nodup {α : Type*} [DecidableEq α] {s : List α} (hs : s.Nodup)
    (x : α) : s.count x ≤ 1 := by
  induction s with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hs
    by_cases hxy : x = y
    · subst hxy
      rw [List.count_cons_self, List.count_eq_zero.mpr hy]
    · rw [List.count_cons_of_ne (Ne.symm hxy)]
      exact ih hys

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
    rw [list_count_eq_ite_of_nodup hnod hfin u]
    split_ifs <;> simp
  simp_rw [hcnt]
  have hsum : (∑ u ∈ (latticeGraph L).neighborFinset w, if u ∈ S then (1 : ℤ) else 0) =
      (internalDegree S w : ℤ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_one,
      ← internalDegree_def]
  rw [hsum]
  split_ifs <;> ring

private lemma noncritical_of_notMem_of_pos_internalDegree {L : ℕ} {η : Sandpile L}
    {S : Finset (Vertex L)} (hη : IsStable η) (hgen : IsGenerator η S) {w : Vertex L}
    (hw : w ∉ S) (hdeg : 0 < internalDegree S w) :
    η w ≤ 2 := by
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
  rw [internalDegree_def, internalDegree_def]
  congr 1
  ext u
  simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨hadj, _, huA⟩ ↦ ⟨hadj, huA⟩, fun ⟨hadj, huA⟩ ↦ ⟨hadj, hadj.ne', huA⟩⟩

private lemma odd_sub_two_iff {N : ℕ} (hN : 2 ≤ N) : Odd (N - 2) ↔ Odd N := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩

/-! ### Section 1: Intact $N \times N$ Square Generator Wave Peeling -/

/-- For an $N \times N$ square generator $A$ in a stable sandpile $\eta$ and any $u \in A$, there
exists a duplicate-free wave sequence $u :: t_A$ whose vertex set is $A$. -/
theorem exists_isWaveSeq_toFinset_of_isSquareSet {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    {u : Vertex L} (hu : u ∈ A) :
    ∃ tA : List (Vertex L), (u :: tA).Nodup ∧ (u :: tA).toFinset = A ∧
      IsWaveSeq η u (u :: tA) := by
  obtain ⟨_, hcrit, _⟩ := Eq.mp (isGenerator_def η A) hgen
  obtain ⟨tA, hnod, hfin, hleg⟩ := exists_isLegalSeq_perm_of_isGenerator hgen hu
  refine ⟨tA, hnod, hfin, ?_⟩
  rw [isWaveSeq_def]
  obtain ⟨hu_leg, ht_leg⟩ := (isLegalSeq_cons _ _ _).mp hleg
  have ht_res : IsRestrictedLegalSeq u (topple u (addGrain u η)) tA :=
    isRestrictedLegalSeq_iff.mpr ⟨ht_leg, (List.nodup_cons.mp hnod).1⟩
  refine ⟨tA, rfl, hu_leg, ht_res, fun w hwu ↦ ?_⟩
  rw [toppleSeq_apply_of_nodup_toFinset hnod hfin, addGrain_apply]
  simp only [hwu, ↓reduceIte]
  by_cases hwA : w ∈ A
  · have hw3 : η w = 3 := hcrit w hwA
    have hdeg : internalDegree A w ≤ 4 := internalDegree_le_four A w
    simp only [hwA, ↓reduceIte]
    omega
  · simp only [hwA, ↓reduceIte]
    have hdeg_le : internalDegree A w ≤ 1 := internalDegree_le_one_of_notMem hsq hwA
    by_cases hdeg0 : internalDegree A w = 0
    · have hw_lt4 : η w < 4 := (isStable_iff.mp hη w).2
      omega
    · have hpos : 0 < internalDegree A w := by omega
      have hw_le2 : η w ≤ 2 := noncritical_of_notMem_of_pos_internalDegree hη hgen hwA hpos
      omega

/-- Dropping a sand grain at any vertex $u \in A$ of an $N \times N$ square generator $A$ in a
stable sandpile $\eta$ produces the first wave `firstWave η u = A`. -/
theorem firstWave_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    {u : Vertex L} (hu : u ∈ A) :
    firstWave η u = A := by
  obtain ⟨_, hcrit, _⟩ := Eq.mp (isGenerator_def η A) hgen
  have hle : ∀ w, w ≠ u → η w ≤ 3 := fun w _ ↦ by
    have := (isStable_iff.mp hη w).2
    omega
  obtain ⟨tA, _, hfin, hwave⟩ := exists_isWaveSeq_toFinset_of_isSquareSet hη hsq hgen hu
  rw [firstWave_eq_toFinset (hcrit u hu) hle hwave, hfin]

/-- The generator first wave $W_A(\eta)$ of an $N \times N$ square generator $A$ in a stable
sandpile $\eta$ equals $A$ itself. -/
theorem generatorWave_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) :
    generatorWave η A = A := by
  obtain ⟨u, hu⟩ := hsq.nonempty
  rw [generatorWave_eq_firstWave hη hgen hu, firstWave_of_isSquareSet hη hsq hgen hu]

/-- The first wave of an $N \times N$ square generator $A$ in a stable sandpile $\eta$ has size
$w_A(\eta) = N^2$. -/
theorem generatorWaveSize_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) :
    generatorWaveSize η A = N ^ 2 := by
  rw [generatorWaveSize_def, generatorWave_of_isSquareSet hη hsq hgen, hsq.card]

/-- Pointwise height formula for the post-wave sandpile $\eta^A$ of an $N \times N$ square
generator $A$: vertices $v \in A$ have height $3 - \mathrm{outsideLatticeDegree}(A, v)$, while
vertices $w \notin A$ have height $\eta(w) + \mathrm{internalDegree}(A, w)$. -/
theorem postWaveSandpile_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) :
    (∀ v ∈ A, postWaveSandpile η A v = 3 - (outsideLatticeDegree A v : ℤ)) ∧
      (∀ w, w ∉ A → postWaveSandpile η A w = η w + (internalDegree A w : ℤ)) := by
  obtain ⟨_, hcrit, _⟩ := Eq.mp (isGenerator_def η A) hgen
  have hgw : generatorWave η A = A := generatorWave_of_isSquareSet hη hsq hgen
  refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · rw [postWaveSandpile_apply, hgw, ← internalDegree_def, hcrit v hv]
    simp only [hv, ↓reduceIte]
    have hsum := internalDegree_add_outsideLatticeDegree A v
    omega
  · rw [postWaveSandpile_apply, hgw, ← internalDegree_def]
    simp only [hw, ↓reduceIte, sub_zero]

/-- After the first wave of an $N \times N$ square generator $A$ in a stable sandpile $\eta$, the
subset of vertices in $A$ remaining critical equals `squareInterior A`. -/
theorem remainingCritical_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) :
    remainingCritical η A = squareInterior A := by
  have hpost := (postWaveSandpile_of_isSquareSet hη hsq hgen).1
  ext v
  rw [mem_remainingCritical_iff, mem_squareInterior]
  constructor
  · rintro ⟨hvA, h3⟩
    rw [hpost v hvA] at h3
    exact ⟨hvA, by omega⟩
  · rintro ⟨hvA, h0⟩
    rw [hpost v hvA, h0]
    exact ⟨hvA, by norm_num⟩

/-- For $N \le 2$, any $N \times N$ square subset $A$ has empty `squareInterior`. -/
theorem squareInterior_eq_empty_of_le_two {L N : ℕ} {A : Finset (Vertex L)}
    (hsq : IsSquareSet N A) (hN : N ≤ 2) :
    squareInterior A = ∅ := by
  obtain ⟨hN1, r₀, c₀, hr, hc, rfl⟩ := Eq.mp (isSquareSet_def N A) hsq
  rcases (by omega : N = 1 ∨ N = 2) with rfl | rfl
  · exact squareInterior_squareSet_one hr hc
  · exact squareInterior_squareSet_two hr hc

/-- For $N \le 2$, no vertex of an $N \times N$ square generator $A$ remains critical after the
first wave. -/
theorem remainingCritical_eq_empty_of_isSquareSet_of_le_two {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : N ≤ 2) :
    remainingCritical η A = ∅ := by
  rw [remainingCritical_of_isSquareSet hη hsq hgen, squareInterior_eq_empty_of_le_two hsq hN]

/-- For $N \ge 2$, the post-wave sandpile $\eta^A$ of an $N \times N$ square generator $A$ in a
stable sandpile $\eta$ is stable. -/
theorem isStable_postWaveSandpile_of_isSquareSet {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 2 ≤ N) :
    IsStable (postWaveSandpile η A) := by
  apply isStable_postWaveSandpile_of_two_le_card hη hgen
  rw [hsq.card]
  nlinarith

/-- For $N \ge 3$, the child generator set `nextGenerators η A` of an $N \times N$ square generator
$A$ in a stable sandpile $\eta$ is the singleton `{squareInterior A}`. -/
theorem nextGenerators_of_isSquareSet_of_three_le {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 3 ≤ N) :
    nextGenerators η A = {squareInterior A} := by
  rw [nextGenerators_def, remainingCritical_of_isSquareSet hη hsq hgen]
  exact connectedComponentsOf_eq_singleton_of_connected
    (connected_of_isSquareSet (hsq.squareInterior hN))

/-- For $N \ge 3$, `squareInterior A` is an $(N - 2) \times (N - 2)$ square generator in the
post-wave sandpile $\eta^A$. -/
theorem isGenerator_squareInterior_postWaveSandpile {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 3 ≤ N) :
    IsGenerator (postWaveSandpile η A) (squareInterior A) := by
  apply isGenerator_of_mem_nextGenerators hη hgen
  rw [nextGenerators_of_isSquareSet_of_three_le hη hsq hgen hN]
  exact Finset.mem_singleton_self _

/-! ### Section 2: Conditional Expected Avalanche Size of Square Generators -/

/-- Closed-form conditional expected avalanche size of an $N \times N$ square generator $A$ in a
stable sandpile $\eta \in \Omega$:
$\mathbb{E}[X(\eta) \mid Y \in A] = (3 N^4 + 15 N^3 + 20 N^2 - 8) / (30 N)$. -/
theorem condExpAvalancheSize_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) :
    condExpAvalancheSize η A =
      (3 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 + 20 * (N : ℝ) ^ 2 - 8) / (30 * (N : ℝ)) := by
  induction N using Nat.strong_induction_on generalizing η A with
  | ind N ih =>
    have hN1 : 1 ≤ N := (Eq.mp (isSquareSet_def N A) hsq).1
    by_cases hN2 : N ≤ 2
    · have hrem : ¬ (remainingCritical η A).Nonempty := by
        rw [remainingCritical_eq_empty_of_isSquareSet_of_le_two hη hsq hgen hN2]
        exact Finset.not_nonempty_empty
      rw [condExpAvalancheSize_generator_rec hη hgen]
      simp only [hrem, ↓reduceIte, generatorWaveSize_of_isSquareSet hη hsq hgen]
      rcases (by omega : N = 1 ∨ N = 2) with rfl | rfl <;> norm_num
    · have hN3 : 3 ≤ N := by omega
      have hstab' : IsStable (postWaveSandpile η A) :=
        isStable_postWaveSandpile_of_isSquareSet hη hsq hgen (by omega)
      have hsq' : IsSquareSet (N - 2) (squareInterior A) := hsq.squareInterior hN3
      have hgen' : IsGenerator (postWaveSandpile η A) (squareInterior A) :=
        isGenerator_squareInterior_postWaveSandpile hη hsq hgen hN3
      rw [condExpAvalancheSize_generator_eq_add_sum hη hgen,
        generatorWaveSize_of_isSquareSet hη hsq hgen,
        nextGenerators_of_isSquareSet_of_three_le hη hsq hgen hN3, Finset.sum_singleton,
        hsq.card, hsq'.card, ih (N - 2) (by omega) hstab' hsq' hgen']
      set m : ℕ := N - 2
      have hm1 : 1 ≤ m := by omega
      have hNm : N = m + 2 := by omega
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hN_ne : ((m : ℝ) + 2) ≠ 0 := by positivity
      rw [hNm]
      push_cast
      field_simp
      ring

/-! ### Section 3: Local Confinement of Avalanches and Noncritical-Boundary Upper Bound -/

/-- Every avalanche triggered at a vertex $u \in A$ of an $N \times N$ square generator $A$ in a
stable sandpile $\eta$ is strictly confined to $A$: no vertex $w \notin A$ ever topples. -/
theorem topplingCount_eq_zero_of_notMem_of_isSquareSet {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    {u w : Vertex L} (hu : u ∈ A) (hw : w ∉ A) :
    topplingCount η u w = 0 := by
  induction N using Nat.strong_induction_on generalizing η A with
  | ind N ih =>
    obtain ⟨_, hcrit, _⟩ := Eq.mp (isGenerator_def η A) hgen
    by_cases hu_rem : u ∈ remainingCritical η A
    · have hrec := ((avalancheSize_and_topplingCount_of_mem_generator hη hgen hu).2 hu_rem).2.2 w
      rw [generatorWave_of_isSquareSet hη hsq hgen] at hrec
      simp only [hw, ↓reduceIte, zero_add] at hrec
      have hN3 : 3 ≤ N := by
        by_contra hlt
        rw [remainingCritical_eq_empty_of_isSquareSet_of_le_two hη hsq hgen (by omega)] at hu_rem
        exact Finset.notMem_empty u hu_rem
      have hu_int : u ∈ squareInterior A := by
        rwa [← remainingCritical_of_isSquareSet hη hsq hgen]
      have hw_int : w ∉ squareInterior A := fun h ↦ hw (squareInterior_subset A h)
      rw [hrec]
      exact ih (N - 2) (by omega)
        (isStable_postWaveSandpile_of_isSquareSet hη hsq hgen (by omega))
        (hsq.squareInterior hN3)
        (isGenerator_squareInterior_postWaveSandpile hη hsq hgen hN3)
        hu_int hw_int
    · have hu_ne3 : postWaveSandpile η A u ≠ 3 := fun h3 ↦
        hu_rem (mem_remainingCritical_iff.mpr ⟨hu, h3⟩)
      have hpost_le3 : postWaveSandpile η A u ≤ 3 := (postWaveSandpile_bounds hη hgen).2 u hu
      have hop := firstWaveOp_eq_addGrain_postWaveSandpile hη hgen hu
      have hfw_le3 : firstWaveOp η u u ≤ 3 := by
        rw [hop, addGrain_apply]
        simp only [↓reduceIte]
        omega
      have hcnt := (isStable_and_relax_eq_of_firstWaveOp_le_three hη (hcrit u hu) hfw_le3).2.2.1 w
      rw [hcnt, firstWave_of_isSquareSet hη hsq hgen hu]
      simp [hw]

/-- Dropping a sand grain inside an $N \times N$ square generator $A$ in a stable sandpile $\eta$
and relaxing leaves the sandpile height unchanged at every vertex outside $A \cup
\mathrm{outerBoundary}(A)$. -/
theorem relax_addGrain_eq_of_notMem_union_outerBoundary {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    {u w : Vertex L} (hu : u ∈ A) (hw : w ∉ A ∪ outerBoundary A) :
    relax (addGrain u η) w = η w := by
  have hwA : w ∉ A := fun h ↦ hw (Finset.mem_union_left _ h)
  have hwOut : w ∉ outerBoundary A := fun h ↦ hw (Finset.mem_union_right _ h)
  let s := (exists_isStabilizingSeq (addGrain u η)).choose
  have hs : IsStabilizingSeq (addGrain u η) s :=
    (exists_isStabilizingSeq (addGrain u η)).choose_spec
  have hcnt_eq : ∀ z : Vertex L, s.count z = topplingCount η u z :=
    fun z ↦ (topplingCount_eq_count hs z).symm
  have hcnt_w : s.count w = 0 := by
    rw [hcnt_eq w, topplingCount_eq_zero_of_notMem_of_isSquareSet hη hsq hgen hu hwA]
  have hsum_zero : (∑ z ∈ (latticeGraph L).neighborFinset w, (s.count z : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have hadj : (latticeGraph L).Adj w z := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
    have hzA : z ∉ A := fun hz_in ↦
      hwOut (mem_outerBoundary.mpr ⟨hwA, z, hz_in, hadj⟩)
    rw [hcnt_eq z, topplingCount_eq_zero_of_notMem_of_isSquareSet hη hsq hgen hu hzA]
    rfl
  have hwu : w ≠ u := fun h ↦ hwA (h ▸ hu)
  rw [relax_eq_toppleSeq hs, toppleSeq_apply, addGrain_apply]
  simp [hwu, hcnt_w, hsum_zero]

/-- Monotone upper bound on the conditional expected avalanche size over any $N \times N$ square $A$
whose outer boundary consists entirely of noncritical vertices in a stable sandpile $\eta \in
\Omega$, without requiring $A$ itself to be critical or a generator. -/
theorem condExpAvalancheSize_le_of_isSquareSet_of_outerBoundary_noncritical {L N : ℕ}
    {η : Sandpile L} {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hb : ∀ w ∈ outerBoundary A, IsNoncritical η w) :
    condExpAvalancheSize η A ≤
      (3 * (N : ℝ) ^ 4 + 15 * (N : ℝ) ^ 3 + 20 * (N : ℝ) ^ 2 - 8) / (30 * (N : ℝ)) := by
  let η_max : Sandpile L := fun v ↦ if v ∈ A then 3 else η v
  have hη_max : IsStable η_max := by
    rw [isStable_iff]
    intro v
    dsimp only [η_max]
    split_ifs
    · omega
    · exact isStable_iff.mp hη v
  have hle : η ≤ η_max := fun v ↦ by
    dsimp only [η_max]
    split_ifs
    · have := (isStable_iff.mp hη v).2
      omega
    · exact le_rfl
  have hgen_max : IsGenerator η_max A := by
    rw [isGenerator_def]
    refine ⟨connected_of_isSquareSet hsq, fun v hv ↦ by simp [η_max, hv], ?_⟩
    intro v hv w hadj hw3
    by_contra hwA
    have hw_eq : η w = 3 := by simpa [η_max, hwA] using hw3
    have hw_out : w ∈ outerBoundary A := mem_outerBoundary.mpr ⟨hwA, v, hv, hadj.symm⟩
    have hw_nc : η w < 3 := isNoncritical_iff.mp (hb w hw_out)
    omega
  exact (condExpAvalancheSize_mono hle A).trans_eq
    (condExpAvalancheSize_of_isSquareSet hη_max hsq hgen_max)

/-! ### Section 4: Generator Depth of Square Generators -/

/-- Exact generator depth of an $N \times N$ square generator $A$ in a stable sandpile $\eta \in
\Omega$: $\rho(\eta, A) = \lceil N / 2 \rceil$. -/
theorem generatorDepth_of_isSquareSet {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) :
    generatorDepth η A = ceilHalf N := by
  induction N using Nat.strong_induction_on generalizing η A with
  | ind N ih =>
    have hN1 : 1 ≤ N := (Eq.mp (isSquareSet_def N A) hsq).1
    by_cases hN2 : N ≤ 2
    · have hrem : ¬ (remainingCritical η A).Nonempty := by
        rw [remainingCritical_eq_empty_of_isSquareSet_of_le_two hη hsq hgen hN2]
        exact Finset.not_nonempty_empty
      simp only [generatorDepth_eq hη hgen, hrem, ↓reduceDIte]
      rcases (by omega : N = 1 ∨ N = 2) with rfl | rfl <;> simp
    · have hN3 : 3 ≤ N := by omega
      have hsq' : IsSquareSet (N - 2) (squareInterior A) := hsq.squareInterior hN3
      have hne : (remainingCritical η A).Nonempty := by
        rw [remainingCritical_of_isSquareSet hη hsq hgen]
        exact hsq'.nonempty
      rw [generatorDepth_of_remainingCritical_nonempty hη hgen hne]
      have hnext : nextGenerators η A = {squareInterior A} :=
        nextGenerators_of_isSquareSet_of_three_le hη hsq hgen hN3
      have himg : (nextGenerators η A).image (generatorDepth (postWaveSandpile η A)) =
          {generatorDepth (postWaveSandpile η A) (squareInterior A)} := by
        rw [hnext, Finset.image_singleton]
      have hmax :
          ((nextGenerators η A).image (generatorDepth (postWaveSandpile η A))).max'
            ((nonempty_nextGenerators_iff.mpr hne).image _) =
          generatorDepth (postWaveSandpile η A) (squareInterior A) := by
        simp [himg]
      rw [hmax, ih (N - 2) (by omega)
        (isStable_postWaveSandpile_of_isSquareSet hη hsq hgen (by omega))
        hsq' (isGenerator_squareInterior_postWaveSandpile hη hsq hgen hN3)]
      have hceil : ceilHalf N = ceilHalf (N - 2) + 1 := by
        rw [← ceilHalf_add_two (N - 2)]
        congr 1
        omega
      omega

/-! ### Section 5: Punctured-Square Conditioning & Unified Interior-Puncture Wave Peeling -/

/-- Emptying any vertex $v \in A$ of an $N \times N$ square generator $A$ ($N \ge 2$) in a stable
sandpile $\eta$ yields a stable sandpile $\gamma_v \eta$ in which $A \setminus \{v\}$ is a
generator. -/
theorem isGenerator_removeGrains_erase_of_isSquareSet {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 2 ≤ N) {v : Vertex L} (hv : v ∈ A) :
    IsStable (removeGrains v η) ∧ IsGenerator (removeGrains v η) (A.erase v) := by
  obtain ⟨_, hcrit, hclosed⟩ := Eq.mp (isGenerator_def η A) hgen
  refine ⟨isStable_removeGrains hη v, ?_⟩
  rw [isGenerator_def]
  refine ⟨connected_erase_of_isSquareSet hN hsq hv, ?_, ?_⟩
  · intro u hu
    obtain ⟨huv, huA⟩ := Finset.mem_erase.mp hu
    rw [removeGrains_apply]
    simp [huv, hcrit u huA]
  · intro u hu w hadj hw3
    have huA : u ∈ A := Finset.mem_of_mem_erase hu
    rw [removeGrains_apply] at hw3
    have hwv : w ≠ v := by
      rintro rfl
      simp at hw3
    simp only [hwv, ↓reduceIte] at hw3
    exact Finset.mem_erase.mpr ⟨hwv, hclosed u huA w hadj hw3⟩

/-- Conditioning identity for emptying a vertex $v \in A$ of an $N \times N$ square $A$ in a stable
sandpile $\eta$:
$\mathbb{E}[X(\gamma_v \eta) \mid Y \in A] = \frac{N^2 - 1}{N^2} \mathbb{E}[X(\gamma_v \eta) \mid
Y \in A \setminus \{v\}]$. -/
theorem condExpAvalancheSize_removeGrains_eq_mul_erase {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) {v : Vertex L}
    (hv : v ∈ A) :
    condExpAvalancheSize (removeGrains v η) A =
      (((N : ℝ) ^ 2 - 1) / (N : ℝ) ^ 2) *
        condExpAvalancheSize (removeGrains v η) (A.erase v) := by
  have hN1 : 1 ≤ N := (Eq.mp (isSquareSet_def N A) hsq).1
  have hη_rem : IsStable (removeGrains v η) := isStable_removeGrains hη v
  have hle3 : ∀ w, removeGrains v η w ≤ 3 := fun w ↦ by
    have := (isStable_iff.mp hη_rem w).2
    omega
  have hv0 : avalancheSize (removeGrains v η) v = 0 :=
    avalancheSize_eq_zero_of_lt_three hle3 (by simp)
  by_cases hN_eq1 : N = 1
  · subst hN_eq1
    have hcardA : A.card = 1 := by simpa using hsq.card
    have hcard_er : (A.erase v).card = 0 := by
      rw [Finset.card_erase_of_mem hv, hcardA]
    have her_empty : A.erase v = ∅ := Finset.card_eq_zero.mp hcard_er
    have hA_sing : A = {v} := by
      rw [← Finset.insert_erase hv, her_empty]
      rfl
    rw [condExpAvalancheSize_eq_sum_div (removeGrains v η) ⟨v, hv⟩, hA_sing]
    simp [hv0]
  · have hN2 : 2 ≤ N := by omega
    have hcard_er : (A.erase v).card = N ^ 2 - 1 := by
      rw [Finset.card_erase_of_mem hv, hsq.card]
    have hpos_er : 0 < (A.erase v).card := by
      have : 4 ≤ N ^ 2 := by nlinarith
      omega
    have hne_er : (A.erase v).Nonempty := Finset.card_pos.mp hpos_er
    rw [condExpAvalancheSize_eq_sum_div (removeGrains v η) ⟨v, hv⟩,
      condExpAvalancheSize_eq_sum_div (removeGrains v η) hne_er,
      ← Finset.add_sum_erase _ _ hv, hv0, Nat.cast_zero, zero_add, hsq.card, hcard_er]
    have h1_le_sq : 1 ≤ N ^ 2 := by nlinarith
    rw [Nat.cast_sub h1_le_sq, Nat.cast_pow, Nat.cast_one]
    have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := by positivity
    have hsub_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        nlinarith
      linarith
    field_simp

/-- When a boundary or corner vertex $v \in A \setminus \mathrm{int}(A)$ of an $N \times N$ square
generator $A$ ($N \ge 2$) is emptied, $v$ receives at most $3$ grains when $A \setminus \{v\}$
topples and therefore does not topple in the first wave: `generatorWave (removeGrains v η)
(A.erase v) = A.erase v`. -/
theorem generatorWave_removeGrains_erase_of_notMem_squareInterior {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 2 ≤ N) {v : Vertex L} (hvA : v ∈ A) (hv_not_int : v ∉ squareInterior A) :
    generatorWave (removeGrains v η) (A.erase v) = A.erase v := by
  obtain ⟨hη_rem, hgen_rem⟩ := isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen hN hvA
  obtain ⟨_, hcrit_rem, _⟩ := Eq.mp (isGenerator_def _ _) hgen_rem
  obtain ⟨u, hu⟩ := hgen_rem.nonempty
  obtain ⟨t_er, hnod, hfin, hleg⟩ := exists_isLegalSeq_perm_of_isGenerator hgen_rem hu
  have hwave : IsWaveSeq (removeGrains v η) u (u :: t_er) := by
    rw [isWaveSeq_def]
    obtain ⟨hu_leg, ht_leg⟩ := (isLegalSeq_cons _ _ _).mp hleg
    refine ⟨t_er, rfl, hu_leg,
      isRestrictedLegalSeq_iff.mpr ⟨ht_leg, (List.nodup_cons.mp hnod).1⟩, fun w hwu ↦ ?_⟩
    rw [toppleSeq_apply_of_nodup_toFinset hnod hfin, addGrain_apply]
    simp only [hwu, ↓reduceIte]
    by_cases hw_er : w ∈ A.erase v
    · have hw3 : removeGrains v η w = 3 := hcrit_rem w hw_er
      have hdeg : internalDegree (A.erase v) w ≤ 4 := internalDegree_le_four _ w
      simp only [hw_er, ↓reduceIte]
      omega
    · simp only [hw_er, ↓reduceIte]
      by_cases hwv : w = v
      · subst hwv
        have hout_ne0 : outsideLatticeDegree A w ≠ 0 := fun h0 ↦
          hv_not_int (mem_squareInterior.mpr ⟨hvA, h0⟩)
        have hsum := internalDegree_add_outsideLatticeDegree A w
        have hdeg_le3 : internalDegree (A.erase w) w ≤ 3 := by
          rw [internalDegree_erase_self]
          omega
        simp only [removeGrains_apply, ↓reduceIte]
        omega
      · have hw_notA : w ∉ A := fun hA ↦ hw_er (Finset.mem_erase.mpr ⟨hwv, hA⟩)
        have hdeg_le1 : internalDegree (A.erase v) w ≤ 1 :=
          (internalDegree_mono (Finset.erase_subset v A) w).trans
            (internalDegree_le_one_of_notMem hsq hw_notA)
        rw [removeGrains_apply]
        simp only [hwv, ↓reduceIte]
        by_cases hdeg0 : internalDegree (A.erase v) w = 0
        · have := (isStable_iff.mp hη w).2
          omega
        · have hposA : 0 < internalDegree A w :=
            lt_of_lt_of_le (by omega) (internalDegree_mono (Finset.erase_subset v A) w)
          have hw_le2 : η w ≤ 2 := noncritical_of_notMem_of_pos_internalDegree hη hgen hw_notA hposA
          omega
  have hle : ∀ w, w ≠ u → removeGrains v η w ≤ 3 := fun w _ ↦ by
    have := (isStable_iff.mp hη_rem w).2
    omega
  rw [generatorWave_eq_firstWave hη_rem hgen_rem hu,
    firstWave_eq_toFinset (hcrit_rem u hu) hle hwave, hfin]

/-- When $v \in A \setminus \mathrm{int}(A)$ ($N \ge 2$), the first wave of $A \setminus \{v\}$ in
$\gamma_v \eta$ has size $N^2 - 1$. -/
theorem generatorWaveSize_removeGrains_erase_of_notMem_squareInterior {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 2 ≤ N) {v : Vertex L} (hvA : v ∈ A) (hv_not_int : v ∉ squareInterior A) :
    generatorWaveSize (removeGrains v η) (A.erase v) = N ^ 2 - 1 := by
  rw [generatorWaveSize_def,
    generatorWave_removeGrains_erase_of_notMem_squareInterior hη hsq hgen hN hvA hv_not_int,
    Finset.card_erase_of_mem hvA, hsq.card]

/-- When an interior vertex $v \in \mathrm{int}(A)$ of an $N \times N$ square generator $A$
($N \ge 3$) is emptied, all four lattice neighbors of $v$ lie in $A \setminus \{v\}$ and topple onto
$v$, causing $v$ itself to topple in the first wave so that `generatorWave (removeGrains v η)
(A.erase v) = A`. -/
theorem generatorWave_removeGrains_erase_of_mem_squareInterior {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 3 ≤ N) {v : Vertex L} (hv : v ∈ squareInterior A) :
    generatorWave (removeGrains v η) (A.erase v) = A := by
  have hvA : v ∈ A := squareInterior_subset A hv
  have hnb_sub : (latticeGraph L).neighborFinset v ⊆ A.erase v := fun w hw ↦
    Finset.mem_erase.mpr
      ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp hw).ne',
        neighborFinset_subset_of_mem_squareInterior hv hw⟩
  obtain ⟨hη_rem, hgen_rem⟩ :=
    isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen (by omega) hvA
  obtain ⟨_, hcrit_rem, _⟩ := Eq.mp (isGenerator_def _ _) hgen_rem
  obtain ⟨u, hu⟩ := hgen_rem.nonempty
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  obtain ⟨t_er, hnod_er, hfin_er, hleg_er⟩ := exists_isLegalSeq_perm_of_isGenerator hgen_rem hu
  have hv_not_mem : v ∉ u :: t_er := fun hmem ↦
    Finset.notMem_erase v A (hfin_er ▸ List.mem_toFinset.mpr hmem)
  have hnod_full : (u :: (t_er ++ [v])).Nodup := by
    change ((u :: t_er) ++ [v]).Nodup
    rw [List.nodup_append]
    exact ⟨hnod_er, List.nodup_singleton v, fun x hx y hy hxy ↦ by
      rw [List.mem_singleton] at hy
      subst hy; subst hxy
      exact hv_not_mem hx⟩
  have hfin_full : (u :: (t_er ++ [v])).toFinset = A := by
    ext w
    have hmem : w ∈ (u :: t_er).toFinset ↔ w ∈ A.erase v := by rw [hfin_er]
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hmem ⊢
    rw [← Finset.insert_erase hvA, Finset.mem_insert]
    tauto
  have hv_leg : IsLegalTopple (toppleSeq (u :: t_er) (addGrain u (removeGrains v η))) v := by
    rw [isLegalTopple_iff, toppleSeq_apply_of_nodup_toFinset hnod_er hfin_er, addGrain_apply,
      removeGrains_apply]
    have hv_not_er : v ∉ A.erase v := Finset.notMem_erase v A
    have hdeg_v : internalDegree (A.erase v) v = 4 := by
      rw [internalDegree_def, Finset.inter_eq_left.mpr hnb_sub, ← Finset.inter_eq_left.mpr
        (neighborFinset_subset_of_mem_squareInterior hv), ← internalDegree_def]
      exact internalDegree_eq_four_of_mem_squareInterior hv
    simp only [huv.symm, ↓reduceIte, hv_not_er, hdeg_v]
    omega
  have hleg_full : IsLegalSeq (addGrain u (removeGrains v η)) (u :: (t_er ++ [v])) := by
    change IsLegalSeq (addGrain u (removeGrains v η)) ((u :: t_er) ++ [v])
    rw [isLegalSeq_append]
    exact ⟨hleg_er, (isLegalSeq_cons _ _ _).mpr ⟨hv_leg, trivial⟩⟩
  have hwave : IsWaveSeq (removeGrains v η) u (u :: (t_er ++ [v])) := by
    rw [isWaveSeq_def]
    obtain ⟨hu_leg, ht_leg⟩ := (isLegalSeq_cons _ _ _).mp hleg_full
    refine ⟨t_er ++ [v], rfl, hu_leg,
      isRestrictedLegalSeq_iff.mpr ⟨ht_leg, (List.nodup_cons.mp hnod_full).1⟩, fun w hwu ↦ ?_⟩
    rw [toppleSeq_apply_of_nodup_toFinset hnod_full hfin_full, addGrain_apply]
    simp only [hwu, ↓reduceIte]
    by_cases hwv : w = v
    · subst hwv
      have hdeg4 := internalDegree_eq_four_of_mem_squareInterior hv
      simp only [removeGrains_apply, ↓reduceIte, hvA, hdeg4]
      omega
    · rw [removeGrains_apply]
      simp only [hwv, ↓reduceIte]
      by_cases hwA : w ∈ A
      · have hw_er : w ∈ A.erase v := Finset.mem_erase.mpr ⟨hwv, hwA⟩
        have hw3 : η w = 3 := by
          have := hcrit_rem w hw_er
          rwa [removeGrains_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hwv h)] at this
        have hdeg : internalDegree A w ≤ 4 := internalDegree_le_four A w
        simp only [hwA, ↓reduceIte]
        omega
      · simp only [hwA, ↓reduceIte]
        have hdeg_le1 : internalDegree A w ≤ 1 := internalDegree_le_one_of_notMem hsq hwA
        by_cases hdeg0 : internalDegree A w = 0
        · have := (isStable_iff.mp hη w).2
          omega
        · have hw_le2 : η w ≤ 2 :=
            noncritical_of_notMem_of_pos_internalDegree hη hgen hwA (by omega)
          omega
  have hle : ∀ w, w ≠ u → removeGrains v η w ≤ 3 := fun w _ ↦ by
    have := (isStable_iff.mp hη_rem w).2
    omega
  rw [generatorWave_eq_firstWave hη_rem hgen_rem hu,
    firstWave_eq_toFinset (hcrit_rem u hu) hle hwave, hfin_full]

/-- When $v \in \mathrm{int}(A)$ ($N \ge 3$), the first wave of $A \setminus \{v\}$ in $\gamma_v
\eta$ has size $N^2$. -/
theorem generatorWaveSize_removeGrains_erase_of_mem_squareInterior {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 3 ≤ N) {v : Vertex L} (hv : v ∈ squareInterior A) :
    generatorWaveSize (removeGrains v η) (A.erase v) = N ^ 2 := by
  rw [generatorWaveSize_def,
    generatorWave_removeGrains_erase_of_mem_squareInterior hη hsq hgen hN hv, hsq.card]

/-- Commutation of interior grain removal with square wave peeling ($N \ge 3$, $v \in
\mathrm{int}(A)$): the post-wave sandpile $(\gamma_v \eta)^{A \setminus \{v\}}$ coincides with
$\gamma_v (\eta^A)$. -/
theorem postWaveSandpile_removeGrains_erase_of_mem_squareInterior {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 3 ≤ N) {v : Vertex L} (hv : v ∈ squareInterior A) :
    postWaveSandpile (removeGrains v η) (A.erase v) = removeGrains v (postWaveSandpile η A) := by
  have hvA : v ∈ A := squareInterior_subset A hv
  ext w
  rw [postWaveSandpile_apply,
    generatorWave_removeGrains_erase_of_mem_squareInterior hη hsq hgen hN hv,
    ← internalDegree_def, removeGrains_apply, removeGrains_apply]
  by_cases hwv : w = v
  · subst hwv
    have hdeg4 := internalDegree_eq_four_of_mem_squareInterior hv
    simp [hvA, hdeg4]
  · simp only [hwv, ↓reduceIte]
    rw [postWaveSandpile_apply, generatorWave_of_isSquareSet hη hsq hgen, ← internalDegree_def]

/-- For $N \ge 3$ and $v \in \mathrm{int}(A)$, the vertices of $A \setminus \{v\}$ remaining
critical after the first wave of $\gamma_v \eta$ are `(squareInterior A).erase v`. -/
theorem remainingCritical_removeGrains_erase_of_mem_squareInterior {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A)
    (hN : 3 ≤ N) {v : Vertex L} (hv : v ∈ squareInterior A) :
    remainingCritical (removeGrains v η) (A.erase v) = (squareInterior A).erase v := by
  ext w
  rw [mem_remainingCritical_iff,
    postWaveSandpile_removeGrains_erase_of_mem_squareInterior hη hsq hgen hN hv,
    Finset.mem_erase, Finset.mem_erase, ← remainingCritical_of_isSquareSet hη hsq hgen,
    mem_remainingCritical_iff, removeGrains_apply]
  by_cases hwv : w = v
  · simp [hwv]
  · simp [hwv]

/-- Unified interior-puncture wave-peeling theorem ($N \ge 3$, $v \in \mathrm{int}(A)$): the first
wave of $A \setminus \{v\}$ in $\gamma_v \eta$ equals $A$ of size $N^2$, leaves
`(squareInterior A).erase v` critical, and produces a post-wave sandpile of the form
$\gamma_v \eta_{\mathrm{int}}$ where $\eta_{\mathrm{int}}$ is stable and has `squareInterior A` as
an intact $(N - 2) \times (N - 2)$ square generator. -/
theorem punctured_interior_wave_peel {L N : ℕ} {η : Sandpile L} {A : Finset (Vertex L)}
    (hη : IsStable η) (hsq : IsSquareSet N A) (hgen : IsGenerator η A) (hN : 3 ≤ N)
    {v : Vertex L} (hv : v ∈ squareInterior A) :
    let η_int : Sandpile L := fun w ↦
      if w = v then 3 else postWaveSandpile (removeGrains v η) (A.erase v) w
    generatorWave (removeGrains v η) (A.erase v) = A ∧
      generatorWaveSize (removeGrains v η) (A.erase v) = N ^ 2 ∧
      remainingCritical (removeGrains v η) (A.erase v) = (squareInterior A).erase v ∧
      IsStable η_int ∧ IsGenerator η_int (squareInterior A) ∧
      postWaveSandpile (removeGrains v η) (A.erase v) = removeGrains v η_int := by
  dsimp only
  have hv_post3 : postWaveSandpile η A v = 3 := by
    have hv_rem : v ∈ remainingCritical η A := by
      rwa [remainingCritical_of_isSquareSet hη hsq hgen]
    exact (mem_remainingCritical_iff.mp hv_rem).2
  have hpost_eq : postWaveSandpile (removeGrains v η) (A.erase v) =
      removeGrains v (postWaveSandpile η A) :=
    postWaveSandpile_removeGrains_erase_of_mem_squareInterior hη hsq hgen hN hv
  have hη_int_eq : (fun w ↦
      if w = v then 3 else postWaveSandpile (removeGrains v η) (A.erase v) w) =
      postWaveSandpile η A := by
    ext w
    rw [hpost_eq, removeGrains_apply]
    split_ifs with hwv
    · subst hwv
      exact hv_post3.symm
    · rfl
  refine ⟨generatorWave_removeGrains_erase_of_mem_squareInterior hη hsq hgen hN hv,
    generatorWaveSize_removeGrains_erase_of_mem_squareInterior hη hsq hgen hN hv,
    remainingCritical_removeGrains_erase_of_mem_squareInterior hη hsq hgen hN hv, ?_, ?_, ?_⟩
  · rw [hη_int_eq]
    exact isStable_postWaveSandpile_of_isSquareSet hη hsq hgen (by omega)
  · rw [hη_int_eq]
    exact isGenerator_squareInterior_postWaveSandpile hη hsq hgen hN
  · rw [hη_int_eq]
    exact hpost_eq

/-- For a $3 \times 3$ square generator $A$ in a stable sandpile $\eta$ and its unique interior
vertex $v \in \mathrm{int}(A)$, $\mathbb{E}[X(\gamma_v \eta) \mid Y \in A \setminus \{v\}] = 9$. -/
theorem condExpAvalancheSize_removeGrains_erase_of_mem_squareInterior_three {L : ℕ}
    {η : Sandpile L} {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet 3 A)
    (hgen : IsGenerator η A) {v : Vertex L} (hv : v ∈ squareInterior A) :
    condExpAvalancheSize (removeGrains v η) (A.erase v) = 9 := by
  have hvA : v ∈ A := squareInterior_subset A hv
  obtain ⟨hη_rem, hgen_rem⟩ :=
    isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen (by omega) hvA
  have hsq_int : IsSquareSet 1 (squareInterior A) := hsq.squareInterior le_rfl
  have hcard_er : ((squareInterior A).erase v).card = 0 := by
    rw [Finset.card_erase_of_mem hv, hsq_int.card]
    rfl
  have her_empty : (squareInterior A).erase v = ∅ := Finset.card_eq_zero.mp hcard_er
  have hrem_not : ¬ (remainingCritical (removeGrains v η) (A.erase v)).Nonempty := by
    rw [remainingCritical_removeGrains_erase_of_mem_squareInterior hη hsq hgen le_rfl hv, her_empty]
    exact Finset.not_nonempty_empty
  rw [condExpAvalancheSize_generator_rec hη_rem hgen_rem]
  simp only [hrem_not, ↓reduceIte,
    generatorWaveSize_removeGrains_erase_of_mem_squareInterior hη hsq hgen le_rfl hv]
  norm_num

/-- One-step wave-peeling reduction for conditional expected avalanche size after emptying any
interior vertex $v \in \mathrm{int}(A)$ of an $N \times N$ square generator $A$ with $N \ge 4$. -/
theorem exists_interior_sandpile_condExpAvalancheSize_removeGrains_erase {L N : ℕ}
    {η : Sandpile L} {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 4 ≤ N) {v : Vertex L} (hv : v ∈ squareInterior A) :
    ∃ η' : Sandpile L, IsStable η' ∧ IsGenerator η' (squareInterior A) ∧
      condExpAvalancheSize (removeGrains v η) (A.erase v) =
        (N : ℝ) ^ 2 +
          ((((N - 2 : ℕ) : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2 - 1)) *
            condExpAvalancheSize (removeGrains v η') ((squareInterior A).erase v) := by
  have hvA : v ∈ A := squareInterior_subset A hv
  obtain ⟨hη_rem, hgen_rem⟩ :=
    isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen (by omega) hvA
  have hsq_int : IsSquareSet (N - 2) (squareInterior A) := hsq.squareInterior (by omega)
  have hconn_er : ((latticeGraph L).induce
      (((squareInterior A).erase v : Finset (Vertex L)) : Set (Vertex L))).Connected :=
    connected_erase_of_isSquareSet (by omega) hsq_int hv
  have hnext : nextGenerators (removeGrains v η) (A.erase v) = {(squareInterior A).erase v} := by
    rw [nextGenerators_def,
      remainingCritical_removeGrains_erase_of_mem_squareInterior hη hsq hgen (by omega) hv]
    exact connectedComponentsOf_eq_singleton_of_connected hconn_er
  refine ⟨postWaveSandpile η A,
    isStable_postWaveSandpile_of_isSquareSet hη hsq hgen (by omega),
    isGenerator_squareInterior_postWaveSandpile hη hsq hgen (by omega), ?_⟩
  rw [condExpAvalancheSize_generator_eq_add_sum hη_rem hgen_rem,
    generatorWaveSize_removeGrains_erase_of_mem_squareInterior hη hsq hgen (by omega) hv,
    hnext, Finset.sum_singleton,
    postWaveSandpile_removeGrains_erase_of_mem_squareInterior hη hsq hgen (by omega) hv,
    Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hvA, hsq_int.card, hsq.card]
  have h1_int : 1 ≤ (N - 2) ^ 2 := by
    have : 2 ≤ N - 2 := by omega
    nlinarith
  have h1_N : 1 ≤ N ^ 2 := by nlinarith
  rw [Nat.cast_pow, Nat.cast_sub h1_int, Nat.cast_sub h1_N]
  push_cast
  rfl

/-! ### Section 6: Center-Ring Grain-Removal Expectations -/

/-- Closed-form conditional expected avalanche size over the punctured generator $A \setminus \{v\}$
after emptying a center-ring vertex $v \in R_1(A)$ of an $N \times N$ square generator $A$
($N \ge 2$) in a stable sandpile $\eta \in \Omega$. -/
theorem condExpAvalancheSize_removeGrains_center_erase {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 2 ≤ N) {v : Vertex L} (hv : v ∈ squareRing N A 1) :
    condExpAvalancheSize (removeGrains v η) (A.erase v) =
      if Odd N then
        ((N : ℝ) * ((N : ℝ) ^ 2 + 5 * (N : ℝ) + 6)) / 10
      else
        ((N : ℝ) ^ 5 + 5 * (N : ℝ) ^ 4 + 5 * (N : ℝ) ^ 3 - 5 * (N : ℝ) ^ 2 -
          6 * (N : ℝ) - 30) / (10 * ((N : ℝ) ^ 2 - 1)) := by
  induction N using Nat.strong_induction_on generalizing η A with
  | ind N ih =>
    by_cases hN2_eq : N = 2
    · subst hN2_eq
      have hvA : v ∈ A := squareRing_subset 2 A 1 hv
      have hv_not_int : v ∉ squareInterior A := by
        rw [squareInterior_eq_empty_of_le_two hsq le_rfl]
        exact Finset.notMem_empty v
      obtain ⟨hη_rem, hgen_rem⟩ :=
        isGenerator_removeGrains_erase_of_isSquareSet hη hsq hgen le_rfl hvA
      obtain ⟨_, r₀, c₀, hr, hc, hA_eq⟩ := Eq.mp (isSquareSet_def 2 A) hsq
      have hcorners : squareCorners A = A := by
        rw [hA_eq]
        exact squareCorners_squareSet_two hr hc
      have hgw_er : generatorWave (removeGrains v η) (A.erase v) = A.erase v :=
        generatorWave_removeGrains_erase_of_notMem_squareInterior hη hsq hgen le_rfl hvA hv_not_int
      have hrem_not : ¬ (remainingCritical (removeGrains v η) (A.erase v)).Nonempty := by
        rintro ⟨w, hw_rem⟩
        obtain ⟨hw_er, hw3⟩ := mem_remainingCritical_iff.mp hw_rem
        obtain ⟨hwv, hwA⟩ := Finset.mem_erase.mp hw_er
        obtain ⟨_, hcrit_rem, _⟩ := Eq.mp (isGenerator_def _ _) hgen_rem
        rw [postWaveSandpile_apply, hgw_er, ← internalDegree_def, hcrit_rem w hw_er] at hw3
        simp only [hw_er, ↓reduceIte] at hw3
        have hw_c : w ∈ squareCorners A := hcorners.symm ▸ hwA
        have hdeg_le2 : internalDegree (A.erase v) w ≤ 2 :=
          (internalDegree_mono (Finset.erase_subset v A) w).trans
            (internalDegree_eq_two_of_mem_squareCorners hw_c).le
        omega
      rw [condExpAvalancheSize_generator_rec hη_rem hgen_rem]
      simp only [hrem_not, ↓reduceIte,
        generatorWaveSize_removeGrains_erase_of_notMem_squareInterior
          hη hsq hgen le_rfl hvA hv_not_int]
      have hnot_odd : ¬ Odd 2 := by decide
      simp only [hnot_odd, ↓reduceIte]
      norm_num
    · by_cases hN3_eq : N = 3
      · subst hN3_eq
        have hring3 : squareRing 3 A 1 = squareInterior A := by
          rw [squareRing_eq_squareRing_squareInterior hsq le_rfl le_rfl (by simp),
            squareRing_one_one]
        have hv_int : v ∈ squareInterior A := hring3 ▸ hv
        rw [condExpAvalancheSize_removeGrains_erase_of_mem_squareInterior_three hη hsq hgen hv_int]
        have hodd3 : Odd 3 := ⟨1, rfl⟩
        simp only [hodd3, ↓reduceIte]
        norm_num
      · have hN4 : 4 ≤ N := by omega
        have hm_ring : ceilHalf N ≥ 2 := two_le_ceilHalf (by omega)
        have hring_shift : squareRing N A 1 = squareRing (N - 2) (squareInterior A) 1 :=
          squareRing_eq_squareRing_squareInterior hsq (by omega) le_rfl (by omega)
        have hv' : v ∈ squareRing (N - 2) (squareInterior A) 1 := hring_shift ▸ hv
        have hv_int : v ∈ squareInterior A :=
          squareRing_subset (N - 2) (squareInterior A) 1 hv'
        obtain ⟨η', hη', hgen', hrec⟩ :=
          exists_interior_sandpile_condExpAvalancheSize_removeGrains_erase hη hsq hgen hN4 hv_int
        have hsq' : IsSquareSet (N - 2) (squareInterior A) := hsq.squareInterior (by omega)
        rw [hrec, ih (N - 2) (by omega) hη' hsq' hgen' (by omega) hv']
        have hodd_iff : Odd (N - 2) ↔ Odd N := odd_sub_two_iff (by omega)
        set m : ℕ := N - 2
        have hm2 : 2 ≤ m := by omega
        have hNm : N = m + 2 := by omega
        have hm_sq_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by
          have : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            nlinarith
          linarith
        have hN_sq_ne : ((m : ℝ) + 2) ^ 2 - 1 ≠ 0 := by
          have : (0 : ℝ) ≤ (m : ℝ) := by positivity
          nlinarith
        by_cases hodd : Odd N
        · have hodd_m : Odd m := hodd_iff.mpr hodd
          simp only [hodd, hodd_m, ↓reduceIte]
          rw [hNm]
          push_cast
          field_simp
          ring
        · have hnodd_m : ¬ Odd m := fun hm ↦ hodd (hodd_iff.mp hm)
          simp only [hodd, hnodd_m, ↓reduceIte]
          rw [hNm]
          push_cast
          field_simp
          ring

/-- Closed-form conditional expected avalanche size $\mathbb{E}[X(\gamma_v \eta) \mid Y \in A]$
after emptying any center-ring vertex $v \in R_1(A)$ of an $N \times N$ square generator $A$
($N \ge 2$) in a stable sandpile $\eta \in \Omega$. -/
theorem condExpAvalancheSize_removeGrains_center {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 2 ≤ N) {v : Vertex L} (hv : v ∈ squareRing N A 1) :
    condExpAvalancheSize (removeGrains v η) A =
      if Odd N then
        (((N : ℝ) ^ 2 - 1) * ((N : ℝ) ^ 2 + 5 * (N : ℝ) + 6)) / (10 * (N : ℝ))
      else
        ((N : ℝ) ^ 5 + 5 * (N : ℝ) ^ 4 + 5 * (N : ℝ) ^ 3 - 5 * (N : ℝ) ^ 2 -
          6 * (N : ℝ) - 30) / (10 * (N : ℝ) ^ 2) := by
  have hvA : v ∈ A := squareRing_subset N A 1 hv
  rw [condExpAvalancheSize_removeGrains_eq_mul_erase hη hsq hvA,
    condExpAvalancheSize_removeGrains_center_erase hη hsq hgen hN hv]
  have hN_ne : (N : ℝ) ≠ 0 := by
    have : 1 ≤ N := by omega
    positivity
  have hN_sq_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    linarith
  split_ifs with hodd
  · field_simp
  · field_simp

/-- Odd-$N$ specialization of `condExpAvalancheSize_removeGrains_center`. -/
theorem condExpAvalancheSize_removeGrains_center_of_odd {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 2 ≤ N) (hodd : Odd N) {v : Vertex L}
    (hv : v ∈ squareRing N A 1) :
    condExpAvalancheSize (removeGrains v η) A =
      (((N : ℝ) ^ 2 - 1) * ((N : ℝ) ^ 2 + 5 * (N : ℝ) + 6)) / (10 * (N : ℝ)) := by
  rw [condExpAvalancheSize_removeGrains_center hη hsq hgen hN hv]
  simp [hodd]

/-- Even-$N$ specialization of `condExpAvalancheSize_removeGrains_center`. -/
theorem condExpAvalancheSize_removeGrains_center_of_even {L N : ℕ} {η : Sandpile L}
    {A : Finset (Vertex L)} (hη : IsStable η) (hsq : IsSquareSet N A)
    (hgen : IsGenerator η A) (hN : 2 ≤ N) (heven : Even N) {v : Vertex L}
    (hv : v ∈ squareRing N A 1) :
    condExpAvalancheSize (removeGrains v η) A =
      ((N : ℝ) ^ 5 + 5 * (N : ℝ) ^ 4 + 5 * (N : ℝ) ^ 3 - 5 * (N : ℝ) ^ 2 -
        6 * (N : ℝ) - 30) / (10 * (N : ℝ) ^ 2) := by
  rw [condExpAvalancheSize_removeGrains_center hη hsq hgen hN hv]
  have hnodd : ¬ Odd N := Nat.not_odd_iff_even.mpr heven
  simp [hnodd]

/-! ### Non-Degenerate Benchmark Witnesses on Interior $3 \times 3$ and $4 \times 4$ Squares -/

/-- Non-vacuity witness on the $5 \times 5$ wired lattice: the interior $3 \times 3$ critical square
`squareSet 5 1 1 3` surrounded by height-$0$ vertices is a genuine square generator with expected
avalanche size $82 / 9$, generator depth $2$, and center-intervention expectation $8$. -/
theorem interiorSquareThree_benchmark :
    let A : Finset (Vertex 5) := squareSet 5 1 1 3
    let η : Sandpile 5 := fun v ↦ if v ∈ A then 3 else 0
    let c : Vertex 5 := ((2 : Fin 5), (2 : Fin 5))
    IsStable η ∧ IsInteriorSquare 3 A ∧ IsGenerator η A ∧ c ∈ squareRing 3 A 1 ∧
      condExpAvalancheSize η A = 82 / 9 ∧ generatorDepth η A = 2 ∧
      condExpAvalancheSize (removeGrains c η) A = 8 := by
  dsimp only
  let A : Finset (Vertex 5) := squareSet 5 1 1 3
  let η : Sandpile 5 := fun v ↦ if v ∈ A then 3 else 0
  let c : Vertex 5 := ((2 : Fin 5), (2 : Fin 5))
  have hη : IsStable η := by
    rw [isStable_iff]
    intro v
    dsimp only [η]
    split_ifs <;> omega
  have hint : IsInteriorSquare 3 A := by
    rw [isInteriorSquare_def]
    exact ⟨by omega, 1, 1, by omega, by omega, by omega, by omega, rfl⟩
  have hsq : IsSquareSet 3 A := hint.isSquareSet
  have hgen : IsGenerator η A := by
    rw [isGenerator_def]
    refine ⟨connected_of_isSquareSet hsq, fun v hv ↦ by simp [η, hv], ?_⟩
    intro v _ w _ hw3
    by_contra hwA
    simp [η, hwA] at hw3
  have hc_ring : c ∈ squareRing 3 A 1 := by
    rw [squareRing_eq_squareRing_squareInterior hsq le_rfl le_rfl (by simp), squareRing_one_one,
      squareInterior_squareSet (by omega) (by omega), mem_squareSet]
    decide
  refine ⟨hη, hint, hgen, hc_ring, ?_, ?_, ?_⟩
  · rw [condExpAvalancheSize_of_isSquareSet hη hsq hgen]
    norm_num
  · rw [generatorDepth_of_isSquareSet hη hsq hgen]
    rfl
  · rw [condExpAvalancheSize_removeGrains_center_of_odd hη hsq hgen (by omega) ⟨1, rfl⟩ hc_ring]
    norm_num

/-- Non-vacuity witness on the $6 \times 6$ wired lattice: the interior $4 \times 4$ critical square
`squareSet 6 1 1 4` surrounded by height-$2$ vertices is a genuine square generator with expected
avalanche size $17$, generator depth $2$, and center-intervention expectation $249 / 16$. -/
theorem interiorSquareFour_benchmark :
    let A : Finset (Vertex 6) := squareSet 6 1 1 4
    let η : Sandpile 6 := fun v ↦ if v ∈ A then 3 else 2
    let c : Vertex 6 := ((2 : Fin 6), (2 : Fin 6))
    IsStable η ∧ IsInteriorSquare 4 A ∧ IsGenerator η A ∧ c ∈ squareRing 4 A 1 ∧
      condExpAvalancheSize η A = 17 ∧ generatorDepth η A = 2 ∧
      condExpAvalancheSize (removeGrains c η) A = 249 / 16 := by
  dsimp only
  let A : Finset (Vertex 6) := squareSet 6 1 1 4
  let η : Sandpile 6 := fun v ↦ if v ∈ A then 3 else 2
  let c : Vertex 6 := ((2 : Fin 6), (2 : Fin 6))
  have hη : IsStable η := by
    rw [isStable_iff]
    intro v
    dsimp only [η]
    split_ifs <;> omega
  have hint : IsInteriorSquare 4 A := by
    rw [isInteriorSquare_def]
    exact ⟨by omega, 1, 1, by omega, by omega, by omega, by omega, rfl⟩
  have hsq : IsSquareSet 4 A := hint.isSquareSet
  have hgen : IsGenerator η A := by
    rw [isGenerator_def]
    refine ⟨connected_of_isSquareSet hsq, fun v hv ↦ by simp [η, hv], ?_⟩
    intro v _ w _ hw3
    by_contra hwA
    simp [η, hwA] at hw3
  have hc_ring : c ∈ squareRing 4 A 1 := by
    rw [squareRing_eq_squareRing_squareInterior hsq (by omega) le_rfl (by simp), squareRing_two_one,
      squareInterior_squareSet (by omega) (by omega), mem_squareSet]
    decide
  refine ⟨hη, hint, hgen, hc_ring, ?_, ?_, ?_⟩
  · rw [condExpAvalancheSize_of_isSquareSet hη hsq hgen]
    norm_num
  · rw [generatorDepth_of_isSquareSet hη hsq hgen]
    rfl
  · rw [condExpAvalancheSize_removeGrains_center_of_even hη hsq hgen (by omega) ⟨2, rfl⟩ hc_ring]
    norm_num

end Papers.arxiv_2603_24459

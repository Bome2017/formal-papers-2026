module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "The equality cases
   $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures", arXiv:2608.24948,
   https://arxiv.org/abs/2608.24948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24948.MeasuresAndTrees
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Stopped Random Walk, Running Mass of $\mathbb{N}$, Node Languages, and Defect Expansions

This module formalizes the stopped random walk $S^w_n$, killed occupation probabilities
$\rho^w_m(x)$, the node language $N(T)$ of a binary tree and its identification with subwords of
$\overleftarrow{w}$, the one-step and telescoping mass formulas for $P_w(\mathbb{N})$, Cheng's
subword defect expansion, and the explicit leaf representation of $P_w$ for Dawid Tarłowski's
paper *The equality cases $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures*
(`arXiv:2608.24948`), under standard Lean axioms.

## Main declarations

- `stoppedWalk`, `lastInternalTime`, `killedOcc`: stopped simple random walk
  $S^w_n = S_{\min(\tau_w, n)}$, last internal hitting time $\eta_w = \tau_w - 1$, and killed
  occupation probabilities $\rho^w_m(x) = \mathbb{P}[\tau_w > m,\, S_m = x]$.
- `nodeLanguage`, `nodeLanguage_growthTree`: tree node language $N(T)$ and Cheng's identity
  $N(T_w) = \mathrm{Sub}(\overleftarrow{w})$, together with the cylinder decomposition of
  $\{\tau_T > n\}$ and the first-exit characterization of $\tau_w$.
- `stoppedWalk_succ_prob_diff`, `wordMeasure_real_Ici_zero_eq_one_sub_half_tsum`,
  `wordMeasure_real_Ici_zero_eq_half_add_half_tsum`: one-step running-mass increments, parity
  monotonicity, and telescoping series for $P_w(\mathbb{N})$.
- `pathLevelSet`, `pathDefect`, `pathLevelSet_eq_levelSet_reverse`, `pathDefect_eq_defect`:
  path-level sets $\widetilde{B}_n^x(w)$, path defects $\widetilde{\Delta}^-_m(w)$, and
  identification with subword level sets $B_n^x(\overleftarrow{w})$ and defects $\Delta^-_m(w)$.
- `wordMeasure_real_Ici_zero_eq_half_add_sum_defect`,
  `wordMeasure_real_Ici_zero_eq_half_add_tsum_defect`, `wordMeasure_reverse_real_Ici_zero`:
  Cheng's defect series $P_w(\mathbb{N}) = \frac12 + \sum_{m \ge 1} 2^{-2m-1} \Delta^-_m(w)$ and
  reversal invariance $P_{\overleftarrow{w}}(\mathbb{N}) = P_w(\mathbb{N})$.
- `leafLanguage`, `wordMeasure_eq_sum_leafLanguage`: leaf language $\Lambda(u)$ and the explicit
  discrete representation $P_u = \sum_{v \in \Lambda(u)} 2^{-\ell(v)} \delta_{b(v)}$.

## Source correspondence

- `main2.tex`:
  - Section 3 (stopped walk $S^w_n$, $\eta_w$, $\rho^w_m(x)$, one-step increment, telescoping
    identity, path levels $\widetilde{B}_n^x(w)$, and path defect expansion): `stoppedWalk`,
    `lastInternalTime`, `killedOcc`, `stoppedWalk_succ_prob_diff`,
    `wordMeasure_real_Ici_zero_eq_one_sub_half_tsum`,
    `wordMeasure_real_Ici_zero_eq_half_add_half_tsum`, `pathLevelSet`, `pathDefect`,
    `wordMeasure_real_Ici_zero_eq_half_add_sum_pathDefect`.
  - Section 4 (node language $N(T)$, cylinder partition, first-exit time $\tau_w$,
    $N(T_w) = \mathrm{Sub}(\overleftarrow{w})$, Cheng's defect expansion, leaf language
    $\Lambda(u)$, and explicit formula for $P_u$): `nodeLanguage`,
    `setOf_lt_treeStoppingTime_eq_biUnion_nodeLanguage`,
    `treeStoppingTime_eq_sInf_notMem_nodeLanguage`, `nodeLanguage_growthTree`,
    `treeStoppingTime_growthTree_eq_sInf`, `pathLevelSet_eq_levelSet_reverse`,
    `pathDefect_eq_defect`, `wordMeasure_real_Ici_zero_eq_half_add_tsum_defect`,
    `leafLanguage`, `wordMeasure_eq_sum_leafLanguage`.

## Formalization Notes

None.
-/

@[expose] public section

open BinaryTree MeasureTheory ProbabilityTheory
open scoped ENNReal List MeasureTheory

namespace Papers.arxiv_2608_24948

/-! ### Stopped random walk and killed occupation probabilities -/

/-- Simple random walk stopped at the exit time of $T_w$ and truncated at horizon `n`,
$S^w_n(\omega) = S_{\min(\tau_w(\omega), n)}(\omega)$. -/
def stoppedWalk (w : List (Fin 2)) (n : ℕ) (ω : ℕ → Fin 2) : ℤ :=
  walk (min (treeStoppingTime (growthTree w) ω) n) ω

lemma stoppedWalk_def (w : List (Fin 2)) (n : ℕ) (ω : ℕ → Fin 2) :
    stoppedWalk w n ω = walk (min (treeStoppingTime (growthTree w) ω) n) ω :=
  rfl

@[simp, grind =]
lemma stoppedWalk_zero (w : List (Fin 2)) (ω : ℕ → Fin 2) : stoppedWalk w 0 ω = 0 := by
  simp [stoppedWalk_def]

lemma stoppedWalk_eq_walk_of_le (w : List (Fin 2)) {n : ℕ} {ω : ℕ → Fin 2}
    (h : n ≤ treeStoppingTime (growthTree w) ω) :
    stoppedWalk w n ω = walk n ω := by
  rw [stoppedWalk_def, min_eq_right h]

lemma stoppedWalk_eq_walk_treeStoppingTime (w : List (Fin 2)) {n : ℕ} {ω : ℕ → Fin 2}
    (h : treeStoppingTime (growthTree w) ω ≤ n) :
    stoppedWalk w n ω = walk (treeStoppingTime (growthTree w) ω) ω := by
  rw [stoppedWalk_def, min_eq_left h]

lemma stoppedWalk_eq_walk_treeStoppingTime_of_le (w : List (Fin 2)) {n : ℕ}
    (hn : w.length + 1 ≤ n) (ω : ℕ → Fin 2) :
    stoppedWalk w n ω = walk (treeStoppingTime (growthTree w) ω) ω :=
  stoppedWalk_eq_walk_treeStoppingTime w ((treeStoppingTime_growthTree_le w ω).trans hn)

@[fun_prop]
lemma measurable_stoppedWalk (w : List (Fin 2)) (n : ℕ) : Measurable (stoppedWalk w n) := by
  intro s _
  have hpre : stoppedWalk w n ⁻¹' s =
      ⋃ k : ℕ, {ω : ℕ → Fin 2 | min (treeStoppingTime (growthTree w) ω) n = k} ∩
        walk k ⁻¹' s := by
    ext ω
    simp [stoppedWalk_def]
  rw [hpre]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter ?_ ?_
  · exact (measurableSet_singleton k).preimage
      ((measurable_treeStoppingTime (growthTree w)).min measurable_const)
  · exact MeasurableSet.of_discrete.preimage (measurable_walk k)

lemma wordMeasure_eq_map_stoppedWalk_of_le (w : List (Fin 2)) {n : ℕ} (hn : w.length + 1 ≤ n) :
    wordMeasure w =
      Measure.map (stoppedWalk w n) ProbabilityTheory.fairBernoulliTreeMeasure := by
  have hfun : stoppedWalk w n = fun ω ↦ walk (treeStoppingTime (growthTree w) ω) ω := by
    ext ω
    exact stoppedWalk_eq_walk_treeStoppingTime_of_le w hn ω
  rw [← treeLaw_growthTree w, treeLaw_def, hfun]

lemma wordMeasure_eq_map_stoppedWalk (w : List (Fin 2)) :
    wordMeasure w =
      Measure.map (stoppedWalk w (w.length + 1)) ProbabilityTheory.fairBernoulliTreeMeasure :=
  wordMeasure_eq_map_stoppedWalk_of_le w le_rfl

lemma wordMeasure_apply_eq_stoppedWalk (w : List (Fin 2)) {n : ℕ} (hn : w.length + 1 ≤ n)
    (s : Set ℤ) :
    wordMeasure w s =
      ProbabilityTheory.fairBernoulliTreeMeasure {ω : ℕ → Fin 2 | stoppedWalk w n ω ∈ s} := by
  rw [wordMeasure_eq_map_stoppedWalk_of_le w hn,
    Measure.map_apply (measurable_stoppedWalk w n) MeasurableSet.of_discrete]
  rfl

lemma wordMeasure_real_apply_eq_stoppedWalk (w : List (Fin 2)) {n : ℕ} (hn : w.length + 1 ≤ n)
    (s : Set ℤ) :
    (wordMeasure w).real s =
      ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | stoppedWalk w n ω ∈ s} := by
  rw [Measure.real, wordMeasure_apply_eq_stoppedWalk w hn s, Measure.real]

lemma wordMeasure_real_Ici_zero_eq_stoppedWalk_of_le (w : List (Fin 2)) {n : ℕ}
    (hn : w.length + 1 ≤ n) :
    (wordMeasure w).real (Set.Ici 0) =
      ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w n ω} :=
  wordMeasure_real_apply_eq_stoppedWalk w hn (Set.Ici 0)

lemma wordMeasure_real_Ici_zero_eq_stoppedWalk (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (w.length + 1) ω} :=
  wordMeasure_real_Ici_zero_eq_stoppedWalk_of_le w le_rfl

lemma stoppedWalk_zero_real_nonneg (w : List (Fin 2)) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
      {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w 0 ω} = 1 := by
  have huniv : ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w 0 ω} : Set (ℕ → Fin 2)) = Set.univ := by
    ext ω
    simp [stoppedWalk_zero]
  rw [huniv, probReal_univ]

lemma stoppedWalk_one_real_nonneg (w : List (Fin 2)) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
      {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w 1 ω} = 1 / 2 := by
  have hset : ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w 1 ω} : Set (ℕ → Fin 2)) =
      ProbabilityTheory.wordCylinder [1] := by
    ext ω
    rw [Set.mem_ofPred_eq, stoppedWalk_eq_walk_of_le w (one_le_treeStoppingTime_growthTree w ω),
      walk_succ, walk_zero, zero_add, walkStep_def, ProbabilityTheory.mem_wordCylinder_iff,
      List.length_singleton, ProbabilityTheory.prefixList_succ, ProbabilityTheory.prefixList_zero,
      List.nil_append, List.cons.injEq]
    rcases (by omega : ω 0 = 0 ∨ ω 0 = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hset, ProbabilityTheory.fairBernoulliTreeMeasure_real_wordCylinder, List.length_singleton,
    pow_one]

/-- Last internal-node hitting time $\eta_w = \tau_w - 1$. -/
def lastInternalTime (w : List (Fin 2)) (ω : ℕ → Fin 2) : ℕ :=
  treeStoppingTime (growthTree w) ω - 1

lemma lastInternalTime_def (w : List (Fin 2)) (ω : ℕ → Fin 2) :
    lastInternalTime w ω = treeStoppingTime (growthTree w) ω - 1 :=
  rfl

lemma lt_treeStoppingTime_iff_le_lastInternalTime (w : List (Fin 2)) (m : ℕ) (ω : ℕ → Fin 2) :
    m < treeStoppingTime (growthTree w) ω ↔ m ≤ lastInternalTime w ω := by
  have h1 := one_le_treeStoppingTime_growthTree w ω
  rw [lastInternalTime_def]
  omega

lemma lastInternalTime_le_length (w : List (Fin 2)) (ω : ℕ → Fin 2) :
    lastInternalTime w ω ≤ w.length := by
  have h := treeStoppingTime_growthTree_le w ω
  rw [lastInternalTime_def]
  omega

@[fun_prop]
lemma measurable_lastInternalTime (w : List (Fin 2)) : Measurable (lastInternalTime w) :=
  (measurable_treeStoppingTime (growthTree w)).sub measurable_const

/-- Killed occupation probability $\rho^w_m(x) = \mathbb{P}[\tau_w > m,\, S_m = x]$. -/
noncomputable def killedOcc (w : List (Fin 2)) (m : ℕ) (x : ℤ) : ℝ :=
  ProbabilityTheory.fairBernoulliTreeMeasure.real
    {ω : ℕ → Fin 2 | m < treeStoppingTime (growthTree w) ω ∧ walk m ω = x}

lemma killedOcc_def (w : List (Fin 2)) (m : ℕ) (x : ℤ) :
    killedOcc w m x = ProbabilityTheory.fairBernoulliTreeMeasure.real
      {ω : ℕ → Fin 2 | m < treeStoppingTime (growthTree w) ω ∧ walk m ω = x} :=
  rfl

lemma killedOcc_eq_lastInternalTime (w : List (Fin 2)) (m : ℕ) (x : ℤ) :
    killedOcc w m x = ProbabilityTheory.fairBernoulliTreeMeasure.real
      {ω : ℕ → Fin 2 | m ≤ lastInternalTime w ω ∧ walk m ω = x} := by
  rw [killedOcc_def]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, lt_treeStoppingTime_iff_le_lastInternalTime]

lemma killedOcc_nonneg (w : List (Fin 2)) (m : ℕ) (x : ℤ) : 0 ≤ killedOcc w m x :=
  measureReal_nonneg

lemma killedOcc_le_one (w : List (Fin 2)) (m : ℕ) (x : ℤ) : killedOcc w m x ≤ 1 :=
  measureReal_le_one

lemma killedOcc_zero_zero (w : List (Fin 2)) : killedOcc w 0 0 = 1 := by
  have huniv :
      ({ω : ℕ → Fin 2 | 0 < treeStoppingTime (growthTree w) ω ∧ walk 0 ω = 0} :
          Set (ℕ → Fin 2)) =
        Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ ⟨one_le_treeStoppingTime_growthTree w ω, walk_zero ω⟩
  rw [killedOcc_def, huniv, probReal_univ]

lemma killedOcc_zero_of_ne (w : List (Fin 2)) {x : ℤ} (hx : x ≠ 0) : killedOcc w 0 x = 0 := by
  have hempty :
      ({ω : ℕ → Fin 2 | 0 < treeStoppingTime (growthTree w) ω ∧ walk 0 ω = x} :
          Set (ℕ → Fin 2)) =
        ∅ := by
    ext ω
    simp [hx.symm]
  rw [killedOcc_def, hempty, measureReal_empty]

lemma killedOcc_eq_zero_of_length_lt (w : List (Fin 2)) {m : ℕ} (hm : w.length < m) (x : ℤ) :
    killedOcc w m x = 0 := by
  have hempty :
      ({ω : ℕ → Fin 2 | m < treeStoppingTime (growthTree w) ω ∧ walk m ω = x} :
          Set (ℕ → Fin 2)) =
        ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hlt
    have hle := treeStoppingTime_growthTree_le w ω
    omega
  rw [killedOcc_def, hempty, measureReal_empty]

lemma killedOcc_eq_zero_of_lt_natAbs (w : List (Fin 2)) {m : ℕ} {x : ℤ} (hx : m < x.natAbs) :
    killedOcc w m x = 0 := by
  have hempty :
      ({ω : ℕ → Fin 2 | m < treeStoppingTime (growthTree w) ω ∧ walk m ω = x} :
          Set (ℕ → Fin 2)) =
        ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hwalk
    have habs := natAbs_wordBalance_le_length (ProbabilityTheory.prefixList m ω)
    rw [← walk_eq_wordBalance_prefixList, hwalk, ProbabilityTheory.length_prefixList] at habs
    omega
  rw [killedOcc_def, hempty, measureReal_empty]

lemma killedOcc_eq_zero_of_not_modEq (w : List (Fin 2)) {m : ℕ} {x : ℤ}
    (hmod : ¬ ((m : ℤ) ≡ x [ZMOD 2])) : killedOcc w m x = 0 := by
  have hempty :
      ({ω : ℕ → Fin 2 | m < treeStoppingTime (growthTree w) ω ∧ walk m ω = x} :
          Set (ℕ → Fin 2)) =
        ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hwalk
    have hm := length_modEq_wordBalance (ProbabilityTheory.prefixList m ω)
    rw [← walk_eq_wordBalance_prefixList, hwalk, ProbabilityTheory.length_prefixList] at hm
    exact hmod hm
  rw [killedOcc_def, hempty, measureReal_empty]

lemma killedOcc_two_mul_add_one_zero (w : List (Fin 2)) (n : ℕ) :
    killedOcc w (2 * n + 1) 0 = 0 :=
  killedOcc_eq_zero_of_not_modEq w (by rw [Int.ModEq]; omega)

lemma killedOcc_two_mul_neg_one (w : List (Fin 2)) (n : ℕ) :
    killedOcc w (2 * n) (-1) = 0 :=
  killedOcc_eq_zero_of_not_modEq w (by rw [Int.ModEq]; omega)

/-! ### Node language and exit-time geometry -/

/-- Node language $N(T)$ of binary words labeling the internal nodes of a full binary tree `T`. -/
def nodeLanguage : BinaryTree Unit → Finset (List (Fin 2))
  | .nil => ∅
  | .node _ l r =>
    insert [] ((nodeLanguage l).image (0 :: ·) ∪ (nodeLanguage r).image (1 :: ·))

lemma nodeLanguage_def (T : BinaryTree Unit) :
    nodeLanguage T =
      match T with
      | .nil => ∅
      | .node _ l r =>
        insert [] ((nodeLanguage l).image (0 :: ·) ∪ (nodeLanguage r).image (1 :: ·)) := by
  cases T <;> rfl

@[simp, grind =]
lemma nodeLanguage_nil : nodeLanguage .nil = ∅ := rfl

@[simp, grind =]
lemma nodeLanguage_node (l r : BinaryTree Unit) :
    nodeLanguage (l △ r) =
      insert [] ((nodeLanguage l).image (0 :: ·) ∪ (nodeLanguage r).image (1 :: ·)) :=
  rfl

lemma mem_nodeLanguage_node {l r : BinaryTree Unit} {u : List (Fin 2)} :
    u ∈ nodeLanguage (l △ r) ↔
      u = [] ∨ (∃ v ∈ nodeLanguage l, 0 :: v = u) ∨ (∃ v ∈ nodeLanguage r, 1 :: v = u) := by
  simp [nodeLanguage_node]

lemma nil_mem_nodeLanguage_node (l r : BinaryTree Unit) : [] ∈ nodeLanguage (l △ r) := by
  simp [nodeLanguage_node]

lemma zero_cons_mem_nodeLanguage_node {l r : BinaryTree Unit} {u : List (Fin 2)} :
    0 :: u ∈ nodeLanguage (l △ r) ↔ u ∈ nodeLanguage l := by
  simp [nodeLanguage_node]

lemma one_cons_mem_nodeLanguage_node {l r : BinaryTree Unit} {u : List (Fin 2)} :
    1 :: u ∈ nodeLanguage (l △ r) ↔ u ∈ nodeLanguage r := by
  simp [nodeLanguage_node]

lemma mem_nodeLanguage_left_iff (T : BinaryTree Unit) (u : List (Fin 2)) :
    u ∈ nodeLanguage T.left ↔ 0 :: u ∈ nodeLanguage T := by
  rcases T with _ | ⟨⟨⟩, l, r⟩ <;> simp

lemma mem_nodeLanguage_right_iff (T : BinaryTree Unit) (u : List (Fin 2)) :
    u ∈ nodeLanguage T.right ↔ 1 :: u ∈ nodeLanguage T := by
  rcases T with _ | ⟨⟨⟩, l, r⟩ <;> simp

lemma nodeLanguage_left (l r : BinaryTree Unit) :
    (nodeLanguage l : Set (List (Fin 2))) = {u : List (Fin 2) | 0 :: u ∈ nodeLanguage (l △ r)} := by
  ext u
  simp

lemma nodeLanguage_right (l r : BinaryTree Unit) :
    (nodeLanguage r : Set (List (Fin 2))) = {u : List (Fin 2) | 1 :: u ∈ nodeLanguage (l △ r)} := by
  ext u
  simp

lemma mem_nodeLanguage_of_append {T : BinaryTree Unit} {u v : List (Fin 2)}
    (h : u ++ v ∈ nodeLanguage T) : u ∈ nodeLanguage T := by
  induction u generalizing T v with
  | nil =>
    rcases T with _ | ⟨⟨⟩, l, r⟩
    · simp at h
    · exact nil_mem_nodeLanguage_node l r
  | cons a u' ih =>
    rcases T with _ | ⟨⟨⟩, l, r⟩
    · simp at h
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · rw [List.cons_append, zero_cons_mem_nodeLanguage_node] at h
        rw [zero_cons_mem_nodeLanguage_node]
        exact ih h
      · rw [List.cons_append, one_cons_mem_nodeLanguage_node] at h
        rw [one_cons_mem_nodeLanguage_node]
        exact ih h

lemma mem_nodeLanguage_of_prefix {T : BinaryTree Unit} {u w : List (Fin 2)}
    (hpre : u <+: w) (hw : w ∈ nodeLanguage T) : u ∈ nodeLanguage T := by
  obtain ⟨v, rfl⟩ := hpre
  exact mem_nodeLanguage_of_append hw

lemma take_mem_nodeLanguage {T : BinaryTree Unit} {w : List (Fin 2)} (k : ℕ)
    (hw : w ∈ nodeLanguage T) : w.take k ∈ nodeLanguage T :=
  mem_nodeLanguage_of_prefix (List.take_prefix k w) hw

lemma dropLast_mem_nodeLanguage {T : BinaryTree Unit} {w : List (Fin 2)}
    (hw : w ∈ nodeLanguage T) : w.dropLast ∈ nodeLanguage T :=
  mem_nodeLanguage_of_prefix (List.dropLast_prefix w) hw

lemma length_lt_height_of_mem_nodeLanguage {T : BinaryTree Unit} {u : List (Fin 2)}
    (hu : u ∈ nodeLanguage T) : u.length < T.height := by
  induction T using BinaryTree.unitRecOn generalizing u with
  | base => simp at hu
  | ind l r ihl ihr =>
    rcases mem_nodeLanguage_node.mp hu with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp [BinaryTree.height]
    · have hl := ihl hv
      simp [BinaryTree.height]
      omega
    · have hr := ihr hv
      simp [BinaryTree.height]
      omega

lemma nodeLanguage_growthTree_nil : nodeLanguage (growthTree []) = {[]} := by
  simp [growthTree_nil]

lemma nodeLanguage_growthTree_zero : nodeLanguage (growthTree [0]) = {[], [0]} := by
  rw [show ([0] : List (Fin 2)) = [] ++ [0] from rfl, growthTree_append_zero]
  ext u
  simp [growthTree_nil]

lemma nodeLanguage_growthTree_one : nodeLanguage (growthTree [1]) = {[], [1]} := by
  rw [show ([1] : List (Fin 2)) = [] ++ [1] from rfl, growthTree_append_one]
  ext u
  simp [growthTree_nil]

lemma lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage (T : BinaryTree Unit) (n : ℕ)
    (ω : ℕ → Fin 2) :
    n < treeStoppingTime T ω ↔ ProbabilityTheory.prefixList n ω ∈ nodeLanguage T := by
  induction T using BinaryTree.unitRecOn generalizing n ω with
  | base => simp
  | ind l r ihl ihr =>
    cases n with
    | zero => simp
    | succ k =>
      rw [treeStoppingTime_node, prefixList_succ_shiftSeq]
      rcases (by omega : ω 0 = 0 ∨ ω 0 = 1) with h0 | h1
      · rw [h0]
        simp only [↓reduceIte, zero_cons_mem_nodeLanguage_node, ← ihl]
        omega
      · rw [h1]
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp only [hne, ↓reduceIte, one_cons_mem_nodeLanguage_node, ← ihr]
        omega

/-- Cylinder partition of the survival event $\{\tau_T > n\}$ over depth-$n$ internal nodes. -/
lemma setOf_lt_treeStoppingTime_eq_biUnion_nodeLanguage (T : BinaryTree Unit) (n : ℕ) :
    {ω : ℕ → Fin 2 | n < treeStoppingTime T ω} =
      ⋃ u ∈ (nodeLanguage T).filter (·.length = n), ProbabilityTheory.wordCylinder u := by
  ext ω
  simp only [Set.mem_ofPred_eq, lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage,
    Set.mem_iUnion, Finset.mem_filter, ProbabilityTheory.mem_wordCylinder_iff]
  constructor
  · intro hmem
    exact ⟨ProbabilityTheory.prefixList n ω, ⟨hmem, ProbabilityTheory.length_prefixList n ω⟩,
      by simp⟩
  · rintro ⟨u, ⟨hu, rfl⟩, hpre⟩
    rw [hpre]
    exact hu

lemma wordCylinder_subset_lt_treeStoppingTime_iff (T : BinaryTree Unit) (u : List (Fin 2)) :
    ProbabilityTheory.wordCylinder u ⊆ {ω : ℕ → Fin 2 | u.length < treeStoppingTime T ω} ↔
      u ∈ nodeLanguage T := by
  constructor
  · intro hsub
    obtain ⟨ω, hω⟩ := ProbabilityTheory.wordCylinder_nonempty u
    have hlt := hsub hω
    rw [Set.mem_ofPred_eq, lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage,
      ProbabilityTheory.mem_wordCylinder_iff.mp hω] at hlt
    exact hlt
  · intro hu ω hω
    rw [Set.mem_ofPred_eq, lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage,
      ProbabilityTheory.mem_wordCylinder_iff.mp hω]
    exact hu

lemma measurableSet_lt_treeStoppingTime (T : BinaryTree Unit) (n : ℕ) :
    MeasurableSet {ω : ℕ → Fin 2 | n < treeStoppingTime T ω} :=
  measurableSet_lt measurable_const (measurable_treeStoppingTime T)

lemma isLeast_treeStoppingTime_notMem_nodeLanguage (T : BinaryTree Unit) (ω : ℕ → Fin 2) :
    IsLeast {n : ℕ | ProbabilityTheory.prefixList n ω ∉ nodeLanguage T}
      (treeStoppingTime T ω) := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, ← lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage]
    exact lt_irrefl _
  · rw [Set.mem_ofPred_eq, ← lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage] at hn
    exact Nat.le_of_not_lt hn

/-- First-exit characterization of $\tau_T$ as the minimal prefix depth outside $N(T)$. -/
lemma treeStoppingTime_eq_sInf_notMem_nodeLanguage (T : BinaryTree Unit) (ω : ℕ → Fin 2) :
    treeStoppingTime T ω = sInf {n : ℕ | ProbabilityTheory.prefixList n ω ∉ nodeLanguage T} :=
  (isLeast_treeStoppingTime_notMem_nodeLanguage T ω).csInf_eq.symm

/-- Cheng's node-language theorem: the internal nodes of $T_w$ are the scattered subwords of
$\overleftarrow{w}$. -/
lemma nodeLanguage_growthTree (w : List (Fin 2)) :
    nodeLanguage (growthTree w) = subwords w.reverse := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have hright : (nodeLanguage (growthTree w).right).image (1 :: ·) =
          (subwords w.reverse).filter (fun u ↦ u.head? = some 1) := by
        ext u
        cases u with
        | nil => simp
        | cons b v =>
          rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
          · simp
          · rw [Finset.mem_image, Finset.mem_filter]
            simp only [List.head?_cons, List.cons.injEq, true_and, and_true, mem_subwords]
            constructor
            · rintro ⟨v', hv', rfl⟩
              rw [mem_nodeLanguage_right_iff, ih, mem_subwords] at hv'
              exact hv'
            · intro hv
              refine ⟨v, ?_, rfl⟩
              rw [mem_nodeLanguage_right_iff, ih, mem_subwords]
              exact hv
      rw [growthTree_append_zero, nodeLanguage_node, ih, hright, List.reverse_append,
        List.reverse_singleton, List.singleton_append, subwords_zero_cons]
    · have hleft : (nodeLanguage (growthTree w).left).image (0 :: ·) =
          (subwords w.reverse).filter (fun u ↦ u.head? = some 0) := by
        ext u
        cases u with
        | nil => simp
        | cons b v =>
          rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
          · rw [Finset.mem_image, Finset.mem_filter]
            simp only [List.head?_cons, List.cons.injEq, true_and, and_true, mem_subwords]
            constructor
            · rintro ⟨v', hv', rfl⟩
              rw [mem_nodeLanguage_left_iff, ih, mem_subwords] at hv'
              exact hv'
            · intro hv
              refine ⟨v, ?_, rfl⟩
              rw [mem_nodeLanguage_left_iff, ih, mem_subwords]
              exact hv
          · simp
      rw [growthTree_append_one, nodeLanguage_node, ih, hleft, List.reverse_append,
        List.reverse_singleton, List.singleton_append, subwords_one_cons, Finset.union_comm]

lemma lt_treeStoppingTime_growthTree_iff (u : List (Fin 2)) (n : ℕ) (ω : ℕ → Fin 2) :
    n < treeStoppingTime (growthTree u) ω ↔ ProbabilityTheory.prefixList n ω <+ u.reverse := by
  rw [lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage, nodeLanguage_growthTree, mem_subwords]

lemma treeStoppingTime_growthTree_le_iff (u : List (Fin 2)) (n : ℕ) (ω : ℕ → Fin 2) :
    treeStoppingTime (growthTree u) ω ≤ n ↔ ¬ ProbabilityTheory.prefixList n ω <+ u.reverse := by
  rw [← not_lt, lt_treeStoppingTime_growthTree_iff]

lemma isLeast_treeStoppingTime_growthTree (u : List (Fin 2)) (ω : ℕ → Fin 2) :
    IsLeast {n : ℕ | 1 ≤ n ∧ ¬ ProbabilityTheory.prefixList n ω <+ u.reverse}
      (treeStoppingTime (growthTree u) ω) := by
  refine ⟨⟨one_le_treeStoppingTime_growthTree u ω, ?_⟩, fun n hn ↦ ?_⟩
  · exact (treeStoppingTime_growthTree_le_iff u (treeStoppingTime (growthTree u) ω) ω).mp le_rfl
  · exact (treeStoppingTime_growthTree_le_iff u n ω).mpr hn.2

/-- First-exit characterization of $\tau_u$ via subwords of $\overleftarrow{u}$. -/
lemma treeStoppingTime_growthTree_eq_sInf (u : List (Fin 2)) (ω : ℕ → Fin 2) :
    treeStoppingTime (growthTree u) ω =
      sInf {n : ℕ | 1 ≤ n ∧ ¬ ProbabilityTheory.prefixList n ω <+ u.reverse} :=
  (isLeast_treeStoppingTime_growthTree u ω).csInf_eq.symm

/-! ### One-step increments, telescoping, and path-level sets -/

private lemma fairBernoulliTreeMeasure_real_eq_sum_length (m : ℕ) {S : Set (ℕ → Fin 2)}
    (hS : MeasurableSet S) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real S =
      ∑ u : {u : List (Fin 2) // u.length = m},
        ProbabilityTheory.fairBernoulliTreeMeasure.real
          (S ∩ ProbabilityTheory.wordCylinder u.1) := by
  have huniv :
      (⋃ u ∈ (Finset.univ : Finset {u : List (Fin 2) // u.length = m}),
          ProbabilityTheory.wordCylinder u.1) = Set.univ := by
    simpa using ProbabilityTheory.iUnion_wordCylinder_length_eq_univ (α := Fin 2) m
  have hS_eq :
      ⋃ u ∈ (Finset.univ : Finset {u : List (Fin 2) // u.length = m}),
          (S ∩ ProbabilityTheory.wordCylinder u.1) = S := by
    rw [← Set.inter_iUnion₂, huniv, Set.inter_univ]
  have hdisj :
      ((Finset.univ : Finset {u : List (Fin 2) // u.length = m}) :
          Set {u : List (Fin 2) // u.length = m}).PairwiseDisjoint
        (fun u ↦ S ∩ ProbabilityTheory.wordCylinder u.1) := by
    intro u₁ _ u₂ _ hne
    exact (ProbabilityTheory.pairwise_disjoint_wordCylinder_of_length m hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas : ∀ u ∈ (Finset.univ : Finset {u : List (Fin 2) // u.length = m}),
      MeasurableSet (S ∩ ProbabilityTheory.wordCylinder u.1) := fun u _ ↦
    hS.inter (ProbabilityTheory.measurableSet_wordCylinder u.1)
  have hsum := MeasureTheory.measure_biUnion_finset
    (μ := ProbabilityTheory.fairBernoulliTreeMeasure) hdisj hmeas
  rw [hS_eq] at hsum
  rw [Measure.real, hsum, ENNReal.toReal_sum fun u _ ↦
    measure_ne_top ProbabilityTheory.fairBernoulliTreeMeasure _]
  rfl

private lemma set_inter_eq_ite {α : Type*} (P : Prop) [Decidable P] (A B : Set α)
    (h : ∀ x ∈ B, (x ∈ A ↔ P)) : A ∩ B = if P then B else ∅ := by
  split_ifs with hp
  · exact Set.inter_eq_right.mpr fun x hx ↦ (h x hx).mpr hp
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxA hxB
    exact hp ((h x hxB).mp hxA)

private lemma killedOcc_eq_sum_length (w : List (Fin 2)) (m : ℕ) (x : ℤ) :
    killedOcc w m x =
      ∑ u : {u : List (Fin 2) // u.length = m},
        if u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = x then (1 / 2 : ℝ) ^ m else 0 := by
  have hmeas : MeasurableSet
      {ω : ℕ → Fin 2 | m < treeStoppingTime (growthTree w) ω ∧ walk m ω = x} :=
    (measurableSet_lt_treeStoppingTime (growthTree w) m).inter
      ((measurableSet_singleton x).preimage (measurable_walk m))
  rw [killedOcc_def, fairBernoulliTreeMeasure_real_eq_sum_length m hmeas]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hevent := set_inter_eq_ite
    (u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = x)
    {ω : ℕ → Fin 2 | m < treeStoppingTime (growthTree w) ω ∧ walk m ω = x}
    (ProbabilityTheory.wordCylinder u.1) fun ω hω ↦ by
      have hpre : ProbabilityTheory.prefixList m ω = u.1 := by
        simpa [u.2] using ProbabilityTheory.mem_wordCylinder_iff.mp hω
      have hwalk : walk m ω = wordBalance u.1 := by
        calc
          walk m ω = walk u.1.length ω := by rw [u.2]
          _ = wordBalance u.1 := walk_eq_wordBalance_of_mem_wordCylinder hω
      simp only [Set.mem_ofPred_eq, lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage, hpre,
        hwalk]
  rw [hevent]
  split_ifs
  · rw [ProbabilityTheory.fairBernoulliTreeMeasure_real_wordCylinder, u.2]
  · simp

private lemma stoppedWalk_cylinder_diff (w : List (Fin 2)) (m : ℕ)
    (u : {u : List (Fin 2) // u.length = m}) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩ ProbabilityTheory.wordCylinder u.1) -
      ProbabilityTheory.fairBernoulliTreeMeasure.real
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w m ω} ∩ ProbabilityTheory.wordCylinder u.1) =
      (if u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = -1 then
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m else 0) -
        (if u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = 0 then
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m else 0) := by
  by_cases hu : u.1 ∈ nodeLanguage (growthTree w)
  · have hlt : ∀ ω ∈ ProbabilityTheory.wordCylinder u.1,
        m < treeStoppingTime (growthTree w) ω := fun ω hω ↦ by
      have hpre : ProbabilityTheory.prefixList m ω = u.1 := by
        simpa [u.2] using ProbabilityTheory.mem_wordCylinder_iff.mp hω
      rwa [lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage, hpre]
    have hm_eq :
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w m ω} ∩ ProbabilityTheory.wordCylinder u.1 :
            Set (ℕ → Fin 2)) =
          if 0 ≤ wordBalance u.1 then ProbabilityTheory.wordCylinder u.1 else ∅ :=
      set_inter_eq_ite _ _ _ fun ω hω ↦ by
        have hwalk : walk m ω = wordBalance u.1 := by
          calc
            walk m ω = walk u.1.length ω := by rw [u.2]
            _ = wordBalance u.1 := walk_eq_wordBalance_of_mem_wordCylinder hω
        rw [Set.mem_ofPred_eq, stoppedWalk_eq_walk_of_le w (hlt ω hω).le, hwalk]
    have hsplit : ProbabilityTheory.wordCylinder u.1 =
        ProbabilityTheory.wordCylinder (u.1 ++ [0]) ∪
          ProbabilityTheory.wordCylinder (u.1 ++ [1]) := by
      rw [ProbabilityTheory.wordCylinder_eq_biUnion_append_singleton u.1]
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_union]
      exact ⟨fun ⟨a, ha⟩ ↦ by
          rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> [exact Or.inl ha; exact Or.inr ha],
        fun h ↦ by rcases h with h0 | h1 <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩]⟩
    have hsucc_part (a : Fin 2) :
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩
            ProbabilityTheory.wordCylinder (u.1 ++ [a]) : Set (ℕ → Fin 2)) =
          if 0 ≤ wordBalance (u.1 ++ [a]) then
            ProbabilityTheory.wordCylinder (u.1 ++ [a])
          else ∅ :=
      set_inter_eq_ite _ _ _ fun ω hω ↦ by
        have hωu := ProbabilityTheory.wordCylinder_append_singleton_subset u.1 a hω
        have hlen : (u.1 ++ [a]).length = m + 1 := by simp [u.2]
        have hwalk : walk (m + 1) ω = wordBalance (u.1 ++ [a]) := by
          rw [← hlen]
          exact walk_eq_wordBalance_of_mem_wordCylinder hω
        rw [Set.mem_ofPred_eq, stoppedWalk_eq_walk_of_le w (hlt ω hωu), hwalk]
    have hdisj : Disjoint
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩
          ProbabilityTheory.wordCylinder (u.1 ++ [0]))
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩
          ProbabilityTheory.wordCylinder (u.1 ++ [1])) :=
      (ProbabilityTheory.disjoint_wordCylinder_of_length_eq (by simp)
        fun (h : u.1 ++ [0] = u.1 ++ [1]) ↦ by
          have h' := List.append_cancel_left h
          exact absurd (List.cons.inj h').1 (by decide)).mono
        Set.inter_subset_right Set.inter_subset_right
    have hmeas1 : MeasurableSet
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩
          ProbabilityTheory.wordCylinder (u.1 ++ [1])) :=
      (measurableSet_le measurable_const (measurable_stoppedWalk w (m + 1))).inter
        (ProbabilityTheory.measurableSet_wordCylinder _)
    have hsucc_eq :
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩ ProbabilityTheory.wordCylinder u.1 :
            Set (ℕ → Fin 2)) =
          ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩
              ProbabilityTheory.wordCylinder (u.1 ++ [0])) ∪
            ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩
              ProbabilityTheory.wordCylinder (u.1 ++ [1])) := by
      rw [hsplit, Set.inter_union_distrib_left]
    rw [hsucc_eq, measureReal_union hdisj hmeas1, hsucc_part 0, hsucc_part 1, hm_eq]
    have hm0 : ProbabilityTheory.fairBernoulliTreeMeasure.real
        (ProbabilityTheory.wordCylinder (u.1 ++ [0])) = (1 / 2 : ℝ) ^ (m + 1) := by
      rw [ProbabilityTheory.fairBernoulliTreeMeasure_real_wordCylinder, List.length_append,
        List.length_singleton, u.2]
    have hm1 : ProbabilityTheory.fairBernoulliTreeMeasure.real
        (ProbabilityTheory.wordCylinder (u.1 ++ [1])) = (1 / 2 : ℝ) ^ (m + 1) := by
      rw [ProbabilityTheory.fairBernoulliTreeMeasure_real_wordCylinder, List.length_append,
        List.length_singleton, u.2]
    have hmu : ProbabilityTheory.fairBernoulliTreeMeasure.real
        (ProbabilityTheory.wordCylinder u.1) = (1 / 2 : ℝ) ^ m := by
      rw [ProbabilityTheory.fairBernoulliTreeMeasure_real_wordCylinder, u.2]
    have hb0 : wordBalance (u.1 ++ [0]) = wordBalance u.1 - 1 := by
      rw [wordBalance_append, show wordBalance [0] = -1 by decide]
      ring
    have hb1 : wordBalance (u.1 ++ [1]) = wordBalance u.1 + 1 := by
      rw [wordBalance_append, show wordBalance [1] = 1 by decide]
    rw [hb0, hb1]
    rcases (by omega :
        1 ≤ wordBalance u.1 ∨ wordBalance u.1 = 0 ∨ wordBalance u.1 = -1 ∨
          wordBalance u.1 ≤ -2) with hpos | h0 | hm1' | hneg
    · have h0' : 0 ≤ wordBalance u.1 - 1 := by omega
      have h1' : 0 ≤ wordBalance u.1 + 1 := by omega
      have h2' : 0 ≤ wordBalance u.1 := by omega
      have hne0 : ¬ wordBalance u.1 = 0 := by omega
      have hnem1 : ¬ wordBalance u.1 = -1 := by omega
      simp only [hu, h0', h1', h2', hne0, hnem1, and_false, ↓reduceIte, hm0, hm1, hmu]
      ring
    · rw [h0]
      norm_num [hu, hm1, hmu]
      ring
    · rw [hm1']
      norm_num [hu, hm1]
      ring
    · have h0' : ¬ (0 ≤ wordBalance u.1 - 1) := by omega
      have h1' : ¬ (0 ≤ wordBalance u.1 + 1) := by omega
      have h2' : ¬ (0 ≤ wordBalance u.1) := by omega
      have hne0 : ¬ wordBalance u.1 = 0 := by omega
      have hnem1 : ¬ wordBalance u.1 = -1 := by omega
      simp only [hu, h0', h1', h2', hne0, hnem1, and_false, ↓reduceIte, measureReal_empty]
      ring
  · have hle : ∀ ω ∈ ProbabilityTheory.wordCylinder u.1,
        treeStoppingTime (growthTree w) ω ≤ m := fun ω hω ↦ by
      have hpre : ProbabilityTheory.prefixList m ω = u.1 := by
        simpa [u.2] using ProbabilityTheory.mem_wordCylinder_iff.mp hω
      rw [← not_lt, lt_treeStoppingTime_iff_prefixList_mem_nodeLanguage, hpre]
      exact hu
    have hset_eq :
        ({ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} ∩ ProbabilityTheory.wordCylinder u.1 :
            Set (ℕ → Fin 2)) =
          {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w m ω} ∩ ProbabilityTheory.wordCylinder u.1 := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨hs, hω⟩ <;> [
        rw [stoppedWalk_eq_walk_treeStoppingTime w ((hle ω hω).trans (Nat.le_succ m))] at hs;
        rw [stoppedWalk_eq_walk_treeStoppingTime w (hle ω hω)] at hs]
      · rw [stoppedWalk_eq_walk_treeStoppingTime w (hle ω hω)]
        exact ⟨hs, hω⟩
      · rw [stoppedWalk_eq_walk_treeStoppingTime w ((hle ω hω).trans (Nat.le_succ m))]
        exact ⟨hs, hω⟩
    simp [hu, hset_eq]

/-- One-step increment identity for the running mass $\mathbb{P}[S^w_m \ge 0]$. -/
lemma stoppedWalk_succ_prob_diff (w : List (Fin 2)) (m : ℕ) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} -
      ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w m ω} =
      -(1 / 2 : ℝ) * killedOcc w m 0 + (1 / 2 : ℝ) * killedOcc w m (-1) := by
  have hm1 : MeasurableSet {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (m + 1) ω} :=
    measurableSet_le measurable_const (measurable_stoppedWalk w (m + 1))
  have hm0 : MeasurableSet {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w m ω} :=
    measurableSet_le measurable_const (measurable_stoppedWalk w m)
  rw [fairBernoulliTreeMeasure_real_eq_sum_length m hm1,
    fairBernoulliTreeMeasure_real_eq_sum_length m hm0, ← Finset.sum_sub_distrib]
  simp_rw [stoppedWalk_cylinder_diff w m]
  rw [Finset.sum_sub_distrib]
  have h1 :
      (∑ u : {u : List (Fin 2) // u.length = m},
          if u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = -1 then
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m else 0) =
        (1 / 2 : ℝ) * killedOcc w m (-1) := by
    rw [killedOcc_eq_sum_length, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring
  have h0 :
      (∑ u : {u : List (Fin 2) // u.length = m},
          if u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = 0 then
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m else 0) =
        (1 / 2 : ℝ) * killedOcc w m 0 := by
    rw [killedOcc_eq_sum_length, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h0]
  ring

lemma stoppedWalk_two_mul_succ_prob (w : List (Fin 2)) (n : ℕ) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * n + 1) ω} =
      ProbabilityTheory.fairBernoulliTreeMeasure.real
          {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * n) ω} -
        (1 / 2 : ℝ) * killedOcc w (2 * n) 0 := by
  have h := stoppedWalk_succ_prob_diff w (2 * n)
  rw [killedOcc_two_mul_neg_one w n, mul_zero, add_zero] at h
  linarith

lemma stoppedWalk_two_mul_add_two_prob (w : List (Fin 2)) (n : ℕ) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * n + 2) ω} =
      ProbabilityTheory.fairBernoulliTreeMeasure.real
          {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * n + 1) ω} +
        (1 / 2 : ℝ) * killedOcc w (2 * n + 1) (-1) := by
  have h := stoppedWalk_succ_prob_diff w (2 * n + 1)
  rw [killedOcc_two_mul_add_one_zero w n, mul_zero, zero_add,
    show 2 * n + 1 + 1 = 2 * n + 2 by omega] at h
  linarith

lemma stoppedWalk_two_mul_succ_prob_le (w : List (Fin 2)) (n : ℕ) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * n + 1) ω} ≤
      ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * n) ω} := by
  rw [stoppedWalk_two_mul_succ_prob]
  have hk := killedOcc_nonneg w (2 * n) 0
  linarith

lemma stoppedWalk_two_mul_succ_prob_le_two_mul_add_two (w : List (Fin 2)) (n : ℕ) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * n + 1) ω} ≤
      ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * n + 2) ω} := by
  rw [stoppedWalk_two_mul_add_two_prob]
  have hk := killedOcc_nonneg w (2 * n + 1) (-1)
  linarith

private lemma telescope_even_sum (f : ℕ → ℝ) (N : ℕ) :
    f (2 * N) = f 0 + ∑ n ∈ Finset.range N, (f (2 * (n + 1)) - f (2 * n)) := by
  have htel := Finset.sum_range_sub (fun n ↦ f (2 * n)) N
  linarith

private lemma telescope_odd_sum (f : ℕ → ℝ) (N : ℕ) :
    f (2 * N + 1) = f 1 + ∑ n ∈ Finset.range N, (f (2 * (n + 1) + 1) - f (2 * n + 1)) := by
  have htel := Finset.sum_range_sub (fun n ↦ f (2 * n + 1)) N
  linarith

lemma stoppedWalk_two_mul_prob_eq_telescope (w : List (Fin 2)) (N : ℕ) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * N) ω} =
      1 - (1 / 2 : ℝ) * ∑ n ∈ Finset.range N,
        (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) := by
  let f : ℕ → ℝ := fun k ↦
    ProbabilityTheory.fairBernoulliTreeMeasure.real {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w k ω}
  have hstep (n : ℕ) :
      f (2 * (n + 1)) - f (2 * n) =
        -(1 / 2 : ℝ) * (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) := by
    dsimp [f]
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, stoppedWalk_two_mul_add_two_prob,
      stoppedWalk_two_mul_succ_prob]
    ring
  have hsum :
      ∑ n ∈ Finset.range N, (f (2 * (n + 1)) - f (2 * n)) =
        -(1 / 2 : ℝ) * ∑ n ∈ Finset.range N,
          (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) := by
    simp_rw [hstep]
    rw [← Finset.mul_sum]
  change f (2 * N) = _
  rw [telescope_even_sum f N, hsum, show f 0 = 1 from stoppedWalk_zero_real_nonneg w]
  ring

lemma stoppedWalk_two_mul_add_one_prob_eq_telescope (w : List (Fin 2)) (N : ℕ) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real
        {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w (2 * N + 1) ω} =
      1 / 2 + (1 / 2 : ℝ) * ∑ n ∈ Finset.range N,
        (killedOcc w (2 * n + 1) (-1) - killedOcc w (2 * n + 2) 0) := by
  let f : ℕ → ℝ := fun k ↦
    ProbabilityTheory.fairBernoulliTreeMeasure.real {ω : ℕ → Fin 2 | 0 ≤ stoppedWalk w k ω}
  have hstep (n : ℕ) :
      f (2 * (n + 1) + 1) - f (2 * n + 1) =
        (1 / 2 : ℝ) * (killedOcc w (2 * n + 1) (-1) - killedOcc w (2 * n + 2) 0) := by
    dsimp [f]
    rw [stoppedWalk_two_mul_succ_prob w (n + 1),
      show 2 * (n + 1) = 2 * n + 2 by omega, stoppedWalk_two_mul_add_two_prob w n]
    ring
  have hsum :
      ∑ n ∈ Finset.range N, (f (2 * (n + 1) + 1) - f (2 * n + 1)) =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.range N,
          (killedOcc w (2 * n + 1) (-1) - killedOcc w (2 * n + 2) 0) := by
    simp_rw [hstep]
    rw [← Finset.mul_sum]
  change f (2 * N + 1) = _
  rw [telescope_odd_sum f N, hsum, show f 1 = 1 / 2 from stoppedWalk_one_real_nonneg w]

lemma wordMeasure_real_Ici_zero_eq_one_sub_half_sum_of_lt (w : List (Fin 2)) {N : ℕ}
    (hN : w.length < 2 * N) :
    (wordMeasure w).real (Set.Ici 0) =
      1 - (1 / 2 : ℝ) * ∑ n ∈ Finset.range N,
        (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) := by
  rw [wordMeasure_real_Ici_zero_eq_stoppedWalk_of_le w (n := 2 * N) (by omega),
    stoppedWalk_two_mul_prob_eq_telescope]

lemma wordMeasure_real_Ici_zero_eq_half_add_half_sum_of_le (w : List (Fin 2)) {N : ℕ}
    (hN : w.length ≤ 2 * N) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + (1 / 2 : ℝ) * ∑ n ∈ Finset.range N,
        (killedOcc w (2 * n + 1) (-1) - killedOcc w (2 * n + 2) 0) := by
  rw [wordMeasure_real_Ici_zero_eq_stoppedWalk_of_le w (n := 2 * N + 1) (by omega),
    stoppedWalk_two_mul_add_one_prob_eq_telescope]

lemma summable_killedOcc_even_sub_odd (w : List (Fin 2)) :
    Summable (fun n : ℕ ↦ killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (w.length + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [killedOcc_eq_zero_of_length_lt w (by omega), killedOcc_eq_zero_of_length_lt w (by omega),
    sub_zero]

lemma summable_killedOcc_odd_sub_even (w : List (Fin 2)) :
    Summable (fun n : ℕ ↦ killedOcc w (2 * n + 1) (-1) - killedOcc w (2 * n + 2) 0) := by
  refine summable_of_ne_finset_zero (s := Finset.range (w.length + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [killedOcc_eq_zero_of_length_lt w (by omega), killedOcc_eq_zero_of_length_lt w (by omega),
    sub_zero]

/-- Even telescoping series for $P_w(\mathbb{N})$ in terms of killed occupations. -/
lemma wordMeasure_real_Ici_zero_eq_one_sub_half_tsum (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      1 - (1 / 2 : ℝ) * ∑' n : ℕ, (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) := by
  rw [wordMeasure_real_Ici_zero_eq_one_sub_half_sum_of_lt w (N := w.length + 1) (by omega),
    tsum_eq_sum (s := Finset.range (w.length + 1))]
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [killedOcc_eq_zero_of_length_lt w (by omega), killedOcc_eq_zero_of_length_lt w (by omega),
    sub_zero]

/-- Odd telescoping series for $P_w(\mathbb{N})$ in terms of killed occupations. -/
lemma wordMeasure_real_Ici_zero_eq_half_add_half_tsum (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + (1 / 2 : ℝ) * ∑' n : ℕ,
        (killedOcc w (2 * n + 1) (-1) - killedOcc w (2 * n + 2) 0) := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_half_sum_of_le w (N := w.length + 1) (by omega),
    tsum_eq_sum (s := Finset.range (w.length + 1))]
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [killedOcc_eq_zero_of_length_lt w (by omega), killedOcc_eq_zero_of_length_lt w (by omega),
    sub_zero]

lemma half_le_wordMeasure_real_Ici_zero_iff_sum_le_one (w : List (Fin 2)) {N : ℕ}
    (hN : w.length < 2 * N) :
    (1 / 2 : ℝ) ≤ (wordMeasure w).real (Set.Ici 0) ↔
      ∑ n ∈ Finset.range N, (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) ≤ 1 := by
  rw [wordMeasure_real_Ici_zero_eq_one_sub_half_sum_of_lt w hN]
  constructor <;> intro h <;> linarith

lemma half_lt_wordMeasure_real_Ici_zero_iff_sum_lt_one (w : List (Fin 2)) {N : ℕ}
    (hN : w.length < 2 * N) :
    (1 / 2 : ℝ) < (wordMeasure w).real (Set.Ici 0) ↔
      ∑ n ∈ Finset.range N, (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) < 1 := by
  rw [wordMeasure_real_Ici_zero_eq_one_sub_half_sum_of_lt w hN]
  constructor <;> intro h <;> linarith

lemma half_le_wordMeasure_real_Ici_zero_iff_tsum_le_one (w : List (Fin 2)) :
    (1 / 2 : ℝ) ≤ (wordMeasure w).real (Set.Ici 0) ↔
      ∑' n : ℕ, (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) ≤ 1 := by
  rw [wordMeasure_real_Ici_zero_eq_one_sub_half_tsum w]
  constructor <;> intro h <;> linarith

lemma half_lt_wordMeasure_real_Ici_zero_iff_tsum_lt_one (w : List (Fin 2)) :
    (1 / 2 : ℝ) < (wordMeasure w).real (Set.Ici 0) ↔
      ∑' n : ℕ, (killedOcc w (2 * n) 0 - killedOcc w (2 * n + 1) (-1)) < 1 := by
  rw [wordMeasure_real_Ici_zero_eq_one_sub_half_tsum w]
  constructor <;> intro h <;> linarith

/-- Path-level set $\widetilde{B}_n^x(w) = \{u \in \{0,1\}^n : [u] \subseteq \{\tau_w > n\},\,
b(u) = x\}$. -/
noncomputable def pathLevelSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) : Finset (List (Fin 2)) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Fin 2)).image List.ofFn).filter
    (fun u ↦ ProbabilityTheory.wordCylinder u ⊆
      {ω : ℕ → Fin 2 | n < treeStoppingTime (growthTree w) ω} ∧ wordBalance u = x)

@[simp, grind =]
lemma mem_pathLevelSet {w : List (Fin 2)} {n : ℕ} {x : ℤ} {u : List (Fin 2)} :
    u ∈ pathLevelSet w n x ↔
      u.length = n ∧
        ProbabilityTheory.wordCylinder u ⊆
          {ω : ℕ → Fin 2 | n < treeStoppingTime (growthTree w) ω} ∧
        wordBalance u = x := by
  classical
  rw [pathLevelSet, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hsub, hbal⟩
    exact ⟨List.length_ofFn, hsub, hbal⟩
  · rintro ⟨rfl, hsub, hbal⟩
    refine ⟨⟨fun k ↦ u[k.1]'k.2, Finset.mem_univ _, ?_⟩, hsub, hbal⟩
    exact List.ofFn_getElem

lemma pathLevelSet_def (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    (pathLevelSet w n x : Set (List (Fin 2))) =
      {u : List (Fin 2) | u.length = n ∧
        ProbabilityTheory.wordCylinder u ⊆
          {ω : ℕ → Fin 2 | n < treeStoppingTime (growthTree w) ω} ∧
        wordBalance u = x} := by
  ext u
  simp

lemma pathLevelSet_eq_nodeLanguage_filter (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    pathLevelSet w n x =
      (nodeLanguage (growthTree w)).filter (fun u ↦ u.length = n ∧ wordBalance u = x) := by
  ext u
  rw [mem_pathLevelSet, Finset.mem_filter]
  constructor
  · rintro ⟨rfl, hsub, hbal⟩
    exact ⟨(wordCylinder_subset_lt_treeStoppingTime_iff (growthTree w) u).mp hsub, rfl, hbal⟩
  · rintro ⟨hu, rfl, hbal⟩
    exact ⟨rfl, (wordCylinder_subset_lt_treeStoppingTime_iff (growthTree w) u).mpr hu, hbal⟩

lemma killedOcc_eq_card_pathLevelSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    killedOcc w n x = (1 / 2 : ℝ) ^ n * ((pathLevelSet w n x).card : ℝ) := by
  rw [killedOcc_eq_sum_length w n x]
  have hfilter :
      (Finset.univ : Finset {u : List (Fin 2) // u.length = n}).filter
          (fun u ↦ u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = x) =
        (pathLevelSet w n x).attach.map
          ⟨fun u ↦ ⟨u.1, (mem_pathLevelSet.mp u.2).1⟩,
            fun a b h ↦ by cases a; cases b; simpa using h⟩ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.ext_iff]
    constructor
    · rintro ⟨hmem, hbal⟩
      refine ⟨⟨u.1, ?_⟩, rfl⟩
      rw [pathLevelSet_eq_nodeLanguage_filter, Finset.mem_filter]
      exact ⟨hmem, u.2, hbal⟩
    · rintro ⟨⟨v, hv⟩, hvu⟩
      rw [pathLevelSet_eq_nodeLanguage_filter, Finset.mem_filter] at hv
      rw [← hvu]
      exact ⟨hv.1, hv.2.2⟩
  have hsum :
      (∑ u : {u : List (Fin 2) // u.length = n},
          if u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = x then
            (1 / 2 : ℝ) ^ n else 0) =
        ∑ _ ∈ (Finset.univ : Finset {u : List (Fin 2) // u.length = n}).filter
          (fun u ↦ u.1 ∈ nodeLanguage (growthTree w) ∧ wordBalance u.1 = x),
            (1 / 2 : ℝ) ^ n := by
    rw [Finset.sum_filter]
  rw [hsum, hfilter, Finset.sum_const, Finset.card_map, Finset.card_attach, nsmul_eq_mul,
    mul_comm]

lemma killedOcc_eq_card_pathLevelSet_div (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    killedOcc w n x = ((pathLevelSet w n x).card : ℝ) / (2 : ℝ) ^ n := by
  rw [killedOcc_eq_card_pathLevelSet, one_div, inv_pow, inv_mul_eq_div]

/-- Path-level defect $\widetilde{\Delta}^-_m(w) = 2 |\widetilde{B}_{2m-1}^{-1}(w)| -
|\widetilde{B}_{2m}^0(w)|$. -/
noncomputable def pathDefect (w : List (Fin 2)) (m : ℕ) : ℤ :=
  2 * ((pathLevelSet w (2 * m - 1) (-1)).card : ℤ) - ((pathLevelSet w (2 * m) 0).card : ℤ)

lemma pathDefect_def (w : List (Fin 2)) (m : ℕ) :
    pathDefect w m =
      2 * ((pathLevelSet w (2 * m - 1) (-1)).card : ℤ) - ((pathLevelSet w (2 * m) 0).card : ℤ) :=
  rfl

@[simp]
lemma pathDefect_zero (w : List (Fin 2)) : pathDefect w 0 = -1 := by
  have h1 : pathLevelSet w 0 (-1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hlen, _, hbal⟩ := mem_pathLevelSet.mp hu
    have h0 := List.length_eq_zero_iff.mp hlen
    subst h0
    simp at hbal
  have h0 : pathLevelSet w 0 0 = {[]} := by
    ext u
    simp only [mem_pathLevelSet, List.length_eq_zero_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
    subst h
    refine ⟨rfl, ?_, wordBalance_nil⟩
    intro ω _
    exact one_le_treeStoppingTime_growthTree w ω
  simp [pathDefect_def, h1, h0]

lemma pathDefect_eq_zero_of_lt {w : List (Fin 2)} {m : ℕ} (hm : w.length < 2 * m - 1) :
    pathDefect w m = 0 := by
  have h1 : pathLevelSet w (2 * m - 1) (-1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hlen, hsub, _⟩ := mem_pathLevelSet.mp hu
    obtain ⟨ω, hω⟩ := ProbabilityTheory.wordCylinder_nonempty u
    have hlt : 2 * m - 1 < treeStoppingTime (growthTree w) ω := by simpa [hlen] using hsub hω
    have hle := treeStoppingTime_growthTree_le w ω
    omega
  have h2 : pathLevelSet w (2 * m) 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hlen, hsub, _⟩ := mem_pathLevelSet.mp hu
    obtain ⟨ω, hω⟩ := ProbabilityTheory.wordCylinder_nonempty u
    have hlt : 2 * m < treeStoppingTime (growthTree w) ω := by simpa [hlen] using hsub hω
    have hle := treeStoppingTime_growthTree_le w ω
    omega
  simp [pathDefect_def, h1, h2]

lemma summable_pathDefect_term (w : List (Fin 2)) :
    Summable (fun m : ℕ ↦
      if 1 ≤ m then (1 / 2 : ℝ) ^ (2 * m + 1) * (pathDefect w m : ℝ) else 0) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc 1 (w.length + 1)) fun m hm ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with hm0 | hmhi
  · have : ¬ 1 ≤ m := by omega
    simp [this]
  · split_ifs
    · rw [pathDefect_eq_zero_of_lt (by omega)]
      simp
    · rfl

lemma wordMeasure_real_Ici_zero_eq_half_add_sum_pathDefect_of_le (w : List (Fin 2)) {N : ℕ}
    (hN : w.length ≤ 2 * N) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + ∑ m ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ (2 * m + 1) * (pathDefect w m : ℝ) := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_half_sum_of_le w hN]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro n _
    rw [killedOcc_eq_card_pathLevelSet, killedOcc_eq_card_pathLevelSet, pathDefect_def]
    push_cast
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
      show 2 * (n + 1) = 2 * n + 2 by omega]
    ring

/-- Path-defect expansion $P_w(\mathbb{N}) = \frac12 + \sum_{m=1}^{|w|+1} 2^{-2m-1}
\widetilde{\Delta}^-_m(w)$. -/
lemma wordMeasure_real_Ici_zero_eq_half_add_sum_pathDefect (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + ∑ m ∈ Finset.Icc 1 (w.length + 1),
        (1 / 2 : ℝ) ^ (2 * m + 1) * (pathDefect w m : ℝ) :=
  wordMeasure_real_Ici_zero_eq_half_add_sum_pathDefect_of_le w (by omega)

lemma wordMeasure_real_Ici_zero_eq_half_add_tsum_pathDefect (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + ∑' m : ℕ,
        if 1 ≤ m then (1 / 2 : ℝ) ^ (2 * m + 1) * (pathDefect w m : ℝ) else 0 := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_sum_pathDefect w,
    tsum_eq_sum (s := Finset.Icc 1 (w.length + 1))]
  · congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    simp [hm.1]
  · intro m hm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm0 | hmhi
    · have : ¬ 1 ≤ m := by omega
      simp [this]
    · split_ifs
      · rw [pathDefect_eq_zero_of_lt (by omega)]
        simp
      · rfl

/-! ### Subword defects, Cheng's series, and explicit leaf representation -/

/-- Path-level sets coincide with subword level sets of the reversed word:
$\widetilde{B}_n^x(w) = B_n^x(\overleftarrow{w})$. -/
lemma pathLevelSet_eq_levelSet_reverse (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    pathLevelSet w n x = levelSet w.reverse n x := by
  rw [pathLevelSet_eq_nodeLanguage_filter, nodeLanguage_growthTree, levelSet_eq_subwords_filter]

lemma card_pathLevelSet_eq_card_levelSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    (pathLevelSet w n x).card = (levelSet w n x).card := by
  rw [pathLevelSet_eq_levelSet_reverse, card_levelSet_reverse]

/-- Path defects agree with subword defects: $\widetilde{\Delta}^-_m(w) = \Delta^-_m(w)$. -/
lemma pathDefect_eq_defect (w : List (Fin 2)) (m : ℕ) : pathDefect w m = defect w m := by
  rw [pathDefect_def, card_pathLevelSet_eq_card_levelSet, card_pathLevelSet_eq_card_levelSet,
    defect_def]

lemma killedOcc_eq_card_levelSet (w : List (Fin 2)) (n : ℕ) (x : ℤ) :
    killedOcc w n x = (1 / 2 : ℝ) ^ n * ((levelSet w n x).card : ℝ) := by
  rw [killedOcc_eq_card_pathLevelSet, card_pathLevelSet_eq_card_levelSet]

lemma summable_defect_term (w : List (Fin 2)) :
    Summable (fun m : ℕ ↦
      if 1 ≤ m then (1 / 2 : ℝ) ^ (2 * m + 1) * (defect w m : ℝ) else 0) := by
  simpa [pathDefect_eq_defect] using summable_pathDefect_term w

/-- Cheng's defect expansion (general finite horizon):
$P_w(\mathbb{N}) = \frac12 + \sum_{m=1}^{N} 2^{-2m-1} \Delta^-_m(w)$ whenever $|w| \le 2N$. -/
lemma wordMeasure_real_Ici_zero_eq_half_add_sum_defect_of_le (w : List (Fin 2)) {N : ℕ}
    (hN : w.length ≤ 2 * N) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + ∑ m ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ (2 * m + 1) * (defect w m : ℝ) := by
  simpa [pathDefect_eq_defect] using wordMeasure_real_Ici_zero_eq_half_add_sum_pathDefect_of_le w hN

/-- Cheng's defect expansion on the canonical finite range $1 \le m \le |w| + 1$. -/
lemma wordMeasure_real_Ici_zero_eq_half_add_sum_defect (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + ∑ m ∈ Finset.Icc 1 (w.length + 1),
        (1 / 2 : ℝ) ^ (2 * m + 1) * (defect w m : ℝ) :=
  wordMeasure_real_Ici_zero_eq_half_add_sum_defect_of_le w (by omega)

/-- Cheng's defect series: $P_w(\mathbb{N}) = \frac12 + \sum_{m \ge 1} 2^{-2m-1} \Delta^-_m(w)$. -/
lemma wordMeasure_real_Ici_zero_eq_half_add_tsum_defect (w : List (Fin 2)) :
    (wordMeasure w).real (Set.Ici 0) =
      1 / 2 + ∑' m : ℕ, if 1 ≤ m then (1 / 2 : ℝ) ^ (2 * m + 1) * (defect w m : ℝ) else 0 := by
  simpa [pathDefect_eq_defect] using wordMeasure_real_Ici_zero_eq_half_add_tsum_pathDefect w

/-- Reversal symmetry: $P_{\overleftarrow{w}}(\mathbb{N}) = P_w(\mathbb{N})$. -/
lemma wordMeasure_reverse_real_Ici_zero (w : List (Fin 2)) :
    (wordMeasure w.reverse).real (Set.Ici 0) = (wordMeasure w).real (Set.Ici 0) := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_tsum_defect w.reverse,
    wordMeasure_real_Ici_zero_eq_half_add_tsum_defect w]
  simp_rw [defect_reverse]

/-- Leaf language $\Lambda(u)$ of words labeling the leaves of $T_u$. -/
def leafLanguage (u : List (Fin 2)) : Finset (List (Fin 2)) :=
  ((subwords u.reverse).biUnion fun p ↦ {p ++ [0], p ++ [1]}).filter (fun v ↦ ¬ v <+ u.reverse)

lemma leafLanguage_def (u : List (Fin 2)) :
    leafLanguage u =
      ((subwords u.reverse).biUnion fun p ↦ {p ++ [0], p ++ [1]}).filter
        (fun v ↦ ¬ v <+ u.reverse) :=
  rfl

lemma mem_leafLanguage {u v : List (Fin 2)} :
    v ∈ leafLanguage u ↔ 1 ≤ v.length ∧ v.dropLast <+ u.reverse ∧ ¬ v <+ u.reverse := by
  rw [leafLanguage_def, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨p, hp, hpa⟩, hnot⟩
    rw [mem_subwords] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpa
    have hdrop_eq (a : Fin 2) : (p ++ [a]).dropLast = p := by
      rw [List.dropLast_eq_take]
      simp
    rcases hpa with rfl | rfl
    · exact ⟨by simp, by simpa [hdrop_eq 0] using hp, hnot⟩
    · exact ⟨by simp, by simpa [hdrop_eq 1] using hp, hnot⟩
  · rintro ⟨hlen, hdrop, hnot⟩
    have hne : v ≠ [] := List.ne_nil_of_length_pos hlen
    have hv_eq : v = v.dropLast ++ [v.getLast hne] := (List.dropLast_append_getLast hne).symm
    refine ⟨⟨v.dropLast, mem_subwords.mpr hdrop, ?_⟩, hnot⟩
    rcases (by omega : v.getLast hne = 0 ∨ v.getLast hne = 1) with h0 | h1
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (by rw [← h0]; exact hv_eq)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (by rw [← h1]; exact hv_eq)

lemma mem_leafLanguage_iff_take {u v : List (Fin 2)} :
    v ∈ leafLanguage u ↔
      1 ≤ v.length ∧ v.take (v.length - 1) <+ u.reverse ∧ ¬ v <+ u.reverse := by
  rw [mem_leafLanguage, List.dropLast_eq_take]

lemma mem_leafLanguage_iff_nodeLanguage {u v : List (Fin 2)} :
    v ∈ leafLanguage u ↔
      1 ≤ v.length ∧ v.dropLast ∈ nodeLanguage (growthTree u) ∧
        v ∉ nodeLanguage (growthTree u) := by
  rw [mem_leafLanguage, nodeLanguage_growthTree, mem_subwords, mem_subwords]

lemma mem_leafLanguage_iff_append {u v : List (Fin 2)} :
    v ∈ leafLanguage u ↔ ∃ p a, p <+ u.reverse ∧ v = p ++ [a] ∧ ¬ v <+ u.reverse := by
  rw [mem_leafLanguage]
  constructor
  · rintro ⟨hlen, hdrop, hnot⟩
    have hne : v ≠ [] := List.ne_nil_of_length_pos hlen
    exact ⟨v.dropLast, v.getLast hne, hdrop, (List.dropLast_append_getLast hne).symm, hnot⟩
  · rintro ⟨p, a, hp, rfl, hnot⟩
    have hdrop_eq : (p ++ [a]).dropLast = p := by
      rw [List.dropLast_eq_take]
      simp
    exact ⟨by simp, by simpa [hdrop_eq] using hp, hnot⟩

lemma treeStoppingTime_eq_length_of_mem_wordCylinder_leafLanguage {u v : List (Fin 2)}
    (hv : v ∈ leafLanguage u) {ω : ℕ → Fin 2} (hω : ω ∈ ProbabilityTheory.wordCylinder v) :
    treeStoppingTime (growthTree u) ω = v.length := by
  obtain ⟨hlen, htake, hnot⟩ := mem_leafLanguage_iff_take.mp hv
  have hpre : ProbabilityTheory.prefixList v.length ω = v :=
    ProbabilityTheory.mem_wordCylinder_iff.mp hω
  have hle : treeStoppingTime (growthTree u) ω ≤ v.length :=
    (treeStoppingTime_growthTree_le_iff u v.length ω).mpr (by rwa [hpre])
  have hlt : v.length - 1 < treeStoppingTime (growthTree u) ω := by
    rw [lt_treeStoppingTime_growthTree_iff,
      ← ProbabilityTheory.take_prefixList (m := v.length - 1) (n := v.length) (by omega) ω, hpre]
    exact htake
  omega

lemma prefixList_treeStoppingTime_mem_leafLanguage (u : List (Fin 2)) (ω : ℕ → Fin 2) :
    ProbabilityTheory.prefixList (treeStoppingTime (growthTree u) ω) ω ∈ leafLanguage u := by
  rw [mem_leafLanguage_iff_take, ProbabilityTheory.length_prefixList]
  refine ⟨one_le_treeStoppingTime_growthTree u ω, ?_, ?_⟩
  · have h1 := one_le_treeStoppingTime_growthTree u ω
    rw [ProbabilityTheory.take_prefixList (m := treeStoppingTime (growthTree u) ω - 1)
      (n := treeStoppingTime (growthTree u) ω) (by omega) ω, ← lt_treeStoppingTime_growthTree_iff]
    omega
  · rw [← treeStoppingTime_growthTree_le_iff]

lemma pairwiseDisjoint_wordCylinder_leafLanguage (u : List (Fin 2)) :
    (leafLanguage u : Set (List (Fin 2))).PairwiseDisjoint ProbabilityTheory.wordCylinder := by
  intro v₁ hv₁ v₂ hv₂ hne
  refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne ?_
  have ht₁ := treeStoppingTime_eq_length_of_mem_wordCylinder_leafLanguage hv₁ hω₁
  have ht₂ := treeStoppingTime_eq_length_of_mem_wordCylinder_leafLanguage hv₂ hω₂
  have hlen : v₁.length = v₂.length := ht₁.symm.trans ht₂
  rw [← ProbabilityTheory.mem_wordCylinder_iff.mp hω₁, hlen,
    ProbabilityTheory.mem_wordCylinder_iff.mp hω₂]

lemma iUnion_wordCylinder_leafLanguage (u : List (Fin 2)) :
    (⋃ v ∈ leafLanguage u, ProbabilityTheory.wordCylinder v) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨ProbabilityTheory.prefixList (treeStoppingTime (growthTree u) ω) ω,
    prefixList_treeStoppingTime_mem_leafLanguage u ω,
    ProbabilityTheory.mem_wordCylinder_iff.mpr (by simp)⟩

/-- Explicit representation of $P_u$ over the leaf language $\Lambda(u)$:
$P_u = \sum_{v \in \Lambda(u)} 2^{-\ell(v)} \delta_{b(v)}$. -/
lemma wordMeasure_eq_sum_leafLanguage (u : List (Fin 2)) :
    wordMeasure u =
      ∑ v ∈ leafLanguage u, ((1 / 2 : ℝ≥0∞) ^ v.length) • Measure.dirac (wordBalance v) := by
  classical
  ext s hs
  rw [← treeLaw_growthTree u, treeLaw_def,
    Measure.map_apply (measurable_walk_treeStoppingTime (growthTree u)) hs]
  have hpre :
      (fun ω ↦ walk (treeStoppingTime (growthTree u) ω) ω) ⁻¹' s =
        ⋃ v ∈ leafLanguage u,
          ((fun ω ↦ walk (treeStoppingTime (growthTree u) ω) ω) ⁻¹' s ∩
            ProbabilityTheory.wordCylinder v) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hsω
      have hmem := (Set.eq_univ_iff_forall.mp (iUnion_wordCylinder_leafLanguage u)) ω
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨v, hv, hω⟩ := hmem
      exact ⟨v, hv, hsω, hω⟩
    · rintro ⟨_, _, hsω, _⟩
      exact hsω
  have hdisj :
      (leafLanguage u : Set (List (Fin 2))).PairwiseDisjoint
        (fun v ↦ (fun ω ↦ walk (treeStoppingTime (growthTree u) ω) ω) ⁻¹' s ∩
          ProbabilityTheory.wordCylinder v) := fun v₁ hv₁ v₂ hv₂ hne ↦
    (pairwiseDisjoint_wordCylinder_leafLanguage u hv₁ hv₂ hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas : ∀ v ∈ leafLanguage u,
      MeasurableSet ((fun ω ↦ walk (treeStoppingTime (growthTree u) ω) ω) ⁻¹' s ∩
        ProbabilityTheory.wordCylinder v) := fun v _ ↦
    (hs.preimage (measurable_walk_treeStoppingTime (growthTree u))).inter
      (ProbabilityTheory.measurableSet_wordCylinder v)
  rw [hpre, MeasureTheory.measure_biUnion_finset hdisj hmeas]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have heq :
      ((fun ω ↦ walk (treeStoppingTime (growthTree u) ω) ω) ⁻¹' s ∩
          ProbabilityTheory.wordCylinder v : Set (ℕ → Fin 2)) =
        if wordBalance v ∈ s then ProbabilityTheory.wordCylinder v else ∅ :=
    set_inter_eq_ite _ _ _ fun ω hω ↦ by
      rw [Set.mem_preimage, treeStoppingTime_eq_length_of_mem_wordCylinder_leafLanguage hv hω,
        walk_eq_wordBalance_of_mem_wordCylinder hω]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    exact (one_div 2).symm
  rw [heq]
  split_ifs with hvs
  · rw [ProbabilityTheory.fairBernoulliTreeMeasure_wordCylinder, ENNReal.ofReal_pow (by positivity),
      hhalf, Measure.dirac_apply' _ hs, Set.indicator_of_mem hvs, Pi.one_apply, mul_one]
  · rw [measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hvs, mul_zero]

lemma wordMeasure_apply_leafLanguage (u : List (Fin 2)) (s : Set ℤ) :
    wordMeasure u s =
      ∑ v ∈ leafLanguage u,
        s.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞) ^ v.length) (wordBalance v) := by
  classical
  rw [wordMeasure_eq_sum_leafLanguage]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : wordBalance v ∈ s <;> simp [h]

lemma wordMeasure_apply_singleton_leafLanguage (u : List (Fin 2)) (k : ℤ) :
    wordMeasure u {k} =
      ∑ v ∈ (leafLanguage u).filter (fun v ↦ wordBalance v = k),
        (1 / 2 : ℝ≥0∞) ^ v.length := by
  rw [wordMeasure_apply_leafLanguage, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [Set.indicator_apply, eq_comm]

lemma wordMeasure_real_apply_leafLanguage (u : List (Fin 2)) (s : Set ℤ) :
    (wordMeasure u).real s =
      ∑ v ∈ leafLanguage u,
        s.indicator (fun _ ↦ (1 / 2 : ℝ) ^ v.length) (wordBalance v) := by
  classical
  rw [Measure.real, wordMeasure_apply_leafLanguage, ENNReal.toReal_sum fun v _ ↦ by
    rw [Set.indicator_apply]
    split_ifs
    · exact ENNReal.pow_ne_top (by simp)
    · simp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Set.indicator_apply]
  split_ifs
  · simp [ENNReal.toReal_pow]
  · simp

lemma wordMeasure_real_Ici_zero_eq_sum_leafLanguage (u : List (Fin 2)) :
    (wordMeasure u).real (Set.Ici 0) =
      ∑ v ∈ leafLanguage u, if 0 ≤ wordBalance v then (1 / 2 : ℝ) ^ v.length else 0 := by
  rw [wordMeasure_real_apply_leafLanguage u (Set.Ici 0)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [Set.indicator_apply]

lemma sum_leafLanguage_half_pow (u : List (Fin 2)) :
    ∑ v ∈ leafLanguage u, (1 / 2 : ℝ) ^ v.length = 1 := by
  have h := wordMeasure_real_apply_leafLanguage u Set.univ
  simp only [probReal_univ, Set.indicator_univ] at h
  exact h.symm

/-! ### Benchmark sanity lemmas -/

lemma leafLanguage_nil : leafLanguage [] = {[0], [1]} := by
  ext v
  rw [mem_leafLanguage]
  rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩
  · simp
  · fin_cases a <;> decide
  · simp only [List.reverse_nil]
    constructor
    · rintro ⟨_, hsub, _⟩
      have hlen := hsub.length_le
      rw [List.length_dropLast] at hlen
      simp at hlen
    · intro h
      simp at h

private lemma subwords_oneZero :
    subwords ([1, 0] : List (Fin 2)) = {[], [0], [1], [1, 0]} := by
  ext u
  rw [mem_subwords]
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · decide
  · fin_cases a <;> decide
  · fin_cases a <;> fin_cases b <;> decide
  · constructor
    · intro h
      have hlen := h.length_le
      simp at hlen
    · simp

lemma leafLanguage_zeroOne :
    leafLanguage [0, 1] = {[0, 0], [0, 1], [1, 1], [1, 0, 0], [1, 0, 1]} := by
  rw [leafLanguage_def, show ([0, 1] : List (Fin 2)).reverse = [1, 0] from rfl,
    subwords_oneZero]
  decide

lemma wordMeasure_nil_via_leafLanguage :
    wordMeasure [] =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  rw [wordMeasure_eq_sum_leafLanguage, leafLanguage_nil,
    Finset.sum_pair (by decide : ([0] : List (Fin 2)) ≠ [1])]
  have hb0 : wordBalance [0] = -1 := by decide
  have hb1 : wordBalance [1] = 1 := by decide
  simp [hb0, hb1]

lemma wordMeasure_zeroOne_real_Ici_zero_via_cheng :
    (wordMeasure [0, 1]).real (Set.Ici 0) = 5 / 8 := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_sum_defect]
  have hIcc : Finset.Icc 1 (([0, 1] : List (Fin 2)).length + 1) = {1, 2, 3} := by decide
  have hd2 : defect [0, 1] 2 = 0 := defect_eq_zero_of_lt (by decide)
  have hd3 : defect [0, 1] 3 = 0 := defect_eq_zero_of_lt (by decide)
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, defect_zeroOne_one, hd2, hd3]
  norm_num

lemma wordMeasure_oneZeroOne_real_Ici_zero_via_cheng :
    (wordMeasure [1, 0, 1]).real (Set.Ici 0) = 1 / 2 := by
  rw [wordMeasure_real_Ici_zero_eq_half_add_sum_defect]
  have hsum :
      ∑ m ∈ Finset.Icc 1 (([1, 0, 1] : List (Fin 2)).length + 1),
          (1 / 2 : ℝ) ^ (2 * m + 1) * (defect [1, 0, 1] m : ℝ) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      rw [defect_oneZeroOne hm.1, Int.cast_zero, mul_zero]
  rw [hsum, add_zero]

end Papers.arxiv_2608_24948

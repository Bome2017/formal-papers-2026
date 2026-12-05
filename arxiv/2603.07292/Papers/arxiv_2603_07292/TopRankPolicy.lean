module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadsaber Bahadori, Seyed Pooya
   Shariatpanahi, Behnam Bahrak, "TopRank-Based Delivery Rate Optimization for Coded Caching
   under Non-Uniform Demands", arXiv:2603.07292, https://arxiv.org/abs/2603.07292. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2603_07292.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_07292.OracleMonotonicity
import Papers.arxiv_2603_07292.StepThreshold

/-!
# TopRank-Based Policy, Peeling Topological Partition, and History Selection (Algorithm 1)

This module formalizes Section III (`main.tex:151-231`) and Algorithm 1 (`\label{alg:Algorithm}`,
`main.tex:192-228`) of `arXiv:2603.07292`, including:
- the exact TopRank confidence constant `c = 4 √(2 / π) / erf(√2)` (using `TauCeti.Real.erf`) and
  concentration threshold `τ_{γij} = √(2 V_{γij} log(c √V_{γij} / δ))` (`main.tex:163, 195, 213`);
- the sub-round binary decomposition of multi-user request counts `C_{ti} ∈ [0, K]` into `θ_t`
  binary steps (`main.tex:165, 205-222`);
- the peeling topological partition `P_{t1}, ..., P_{t M_t}` (`main.tex:157, 217-221`), reusing
  `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`) and
  `CslibFrontier.Foundations.Relation.Acyclic` (`Relation.Acyclic.exists_rank`);
- uniform-attack invariance of Algorithm 1 (`main.tex:159, 270`);
- history-based popular group selection Method 1 (OPM1) and Method 2 (OPM2) (`\label{Fpopg}`,
  `main.tex:170-187`), including the full-history degeneracy of Method 1 (`main.tex:184`);
- an unconditional non-degenerate joint non-vacuity witness for the system model and policy.

## Main definitions

- `topRankConst`, `topRankThreshold`: confidence constant `c` and pairwise threshold `τ`.
- `topLayer`, `peelingPartition`, `partitionIndex`: peeling topological sort of a relation `G`.
- `maxRequestCount`, `subRoundIndicator`, `pairUpdateU`: sub-round binary decomposition and
  within-partition pairwise differences `U_{γij}`.
- `TopRankState`, `TopRankState.init`, `subStep`, `roundUpdate`: full state machine of
  Algorithm 1.
- `prefixPartitionUnion`, `setDeliveryRate`, `method1SelectPrefix`, `method2SelectPrefix`:
  prefix partition unions and history-based popular group selectors (Methods 1 and 2).

## Main results

- `three_lt_topRankConst`, `topRankThreshold_pos`: positivity of `c` and `τ_{γij}`.
- `sum_subRoundIndicator_eq_requestCount`: exact conservation `∑_{α < θ_t} β_{α i} = C_{ti}`.
- `peelingPartition_pairwise_disjoint`, `peelingPartition_antichain`,
  `sum_card_peelingPartition_of_acyclic`, `partitionIndex_lt_of_mem_rel_of_acyclic`:
  disjointness, internal independence, cardinality identity `∑ |P_{tl}| = N`, and strict
  topological ordering for acyclic relations `G` (`main.tex:157`).
- `peelingPartition_empty`, `peelingPartition_oracleOrderRel`: initial single-block partition
  (`M_0 = 1`) and oracle singleton partition (`main.tex:196, 238`).
- `subStep_preserves_skew_symm`, `roundUpdate_eq_of_uniform_attack`: algebraic invariants and
  exact invariance under uniform/attack request rounds (`main.tex:159, 270`).
- `method1_full_history_selects_all`, `method2SelectPrefix_is_mode`: full-history degeneracy of
  Method 1 (`main.tex:184`) and mode optimality of Method 2 (`main.tex:186`).
- `nonvacuity_system_and_policy`: concrete non-degenerate joint witness on `N = 5, K = 5, M = 1`.
-/

public section

namespace Papers.arxiv_2603_07292

open Finset

/-! ### TopRank confidence constant and threshold (Algorithm 1, `main.tex:161-164, 195, 213`) -/

/-- The TopRank threshold constant `c = 4 √(2 / π) / erf(√2)` (`main.tex:195`), defined using
the canonical error function `TauCeti.Real.erf`. -/
noncomputable def topRankConst : ℝ :=
  4 * Real.sqrt (2 / Real.pi) / TauCeti.Real.erf (Real.sqrt 2)

/-- Explicit formula for `topRankConst`. -/
theorem topRankConst_eq :
    topRankConst = 4 * Real.sqrt (2 / Real.pi) / TauCeti.Real.erf (Real.sqrt 2) := by
  unfold topRankConst
  rfl

/-- Strict lower bound `3 < topRankConst` (since `0 < erf(√2) < 1` and `π < 3.15`). -/
theorem three_lt_topRankConst : 3 < topRankConst := by
  rw [topRankConst_eq]
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have herf0 : 0 < TauCeti.Real.erf (Real.sqrt 2) :=
    TauCeti.Real.erf_pos (Real.sqrt_pos.mpr (by norm_num))
  have herf1 : TauCeti.Real.erf (Real.sqrt 2) < 1 := TauCeti.Real.erf_lt_one _
  have hdiv : (9 / 16 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) hpi0]
    linarith
  have hsqrt : (3 / 4 : ℝ) < Real.sqrt (2 / Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hnum : (3 : ℝ) < 4 * Real.sqrt (2 / Real.pi) := by linarith
  rw [lt_div_iff₀ herf0]
  nlinarith [hnum]

/-- `1 < topRankConst`. -/
theorem one_lt_topRankConst : 1 < topRankConst :=
  lt_trans (by norm_num) three_lt_topRankConst

/-- The TopRank comparison threshold `τ(V, δ) = √(2 V log(c √V / δ))` (`main.tex:163, 213`). -/
noncomputable def topRankThreshold (V : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (V : ℝ) * Real.log (topRankConst * Real.sqrt (V : ℝ) / δ))

/-- Explicit formula for `topRankThreshold`. -/
theorem topRankThreshold_eq (V : ℕ) (δ : ℝ) :
    topRankThreshold V δ =
      Real.sqrt (2 * (V : ℝ) * Real.log (topRankConst * Real.sqrt (V : ℝ) / δ)) := by
  unfold topRankThreshold
  rfl

/-- For every `V ≥ 1` and confidence parameter `δ ∈ (0, 1)`, the TopRank threshold is strictly
positive (`main.tex:161, 213`). -/
theorem topRankThreshold_pos {V : ℕ} (hV : 1 ≤ V) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < topRankThreshold V δ := by
  rw [topRankThreshold_eq]
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hsq1 : 1 ≤ Real.sqrt (V : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hVpos)]
    linarith
  have hc1 : 1 < topRankConst := one_lt_topRankConst
  have harg : 1 < topRankConst * Real.sqrt (V : ℝ) / δ := by
    rw [one_lt_div hδ0]
    nlinarith
  have hlog : 0 < Real.log (topRankConst * Real.sqrt (V : ℝ) / δ) := Real.log_pos harg
  exact Real.sqrt_pos.mpr (by positivity)

/-! ### Peeling topological partition (§III, `main.tex:157`; Algorithm 1, `main.tex:217-221`) -/

/-- The top (undominated) layer `min_G(A)` of a remaining file subset `A ⊆ Fin N`: all files
`j ∈ A` for which no `i ∈ A` has evidence `(j, i) ∈ G` of higher popularity (`main.tex:157, 219`).
-/
def topLayer {N : ℕ} (G : Finset (Fin N × Fin N)) (A : Finset (Fin N)) : Finset (Fin N) :=
  A.filter fun j ↦ ∀ i ∈ A, (j, i) ∉ G

/-- Membership in `topLayer G A` means `j ∈ A` and no `i ∈ A` satisfies `(j, i) ∈ G`. -/
theorem mem_topLayer_iff {N : ℕ} {G : Finset (Fin N × Fin N)} {A : Finset (Fin N)} {j : Fin N} :
    j ∈ topLayer G A ↔ j ∈ A ∧ ∀ i ∈ A, (j, i) ∉ G := by
  simp [topLayer]

/-- `topLayer G A` is a subset of `A`. -/
theorem topLayer_subset {N : ℕ} (G : Finset (Fin N × Fin N)) (A : Finset (Fin N)) :
    topLayer G A ⊆ A :=
  Finset.filter_subset _ A

/-- No two files inside `topLayer G A` have a discovered popularity comparison in `G`. -/
theorem topLayer_antichain {N : ℕ} (G : Finset (Fin N × Fin N)) (A : Finset (Fin N)) :
    ∀ u ∈ topLayer G A, ∀ v ∈ topLayer G A, (u, v) ∉ G := by
  intro u hu v hv
  exact (mem_topLayer_iff.mp hu).2 v (topLayer_subset G A hv)

/-- For any acyclic relation `G` (using `Cslib.Foundations.Relation.Defs` `Relation.Acyclic`) and
nonempty subset `A`, `topLayer G A` is nonempty. -/
theorem topLayer_nonempty_of_acyclic {N : ℕ} {G : Finset (Fin N × Fin N)}
    (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G) {A : Finset (Fin N)} (hA : A.Nonempty) :
    (topLayer G A).Nonempty := by
  obtain ⟨f, _, hf⟩ := hG.exists_rank Finset.univ
    (fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  obtain ⟨j, hjA, hjmax⟩ := A.exists_max_image f hA
  refine ⟨j, mem_topLayer_iff.mpr ⟨hjA, fun i hiA hji ↦ ?_⟩⟩
  have hlt := hf j i hji
  have hle := hjmax i hiA
  omega

/-- Recursive peeling partition of a remaining subset `A ⊆ Fin N` (`main.tex:157, 217-221`). -/
def peelingPartitionAux {N : ℕ} (G : Finset (Fin N × Fin N)) (A : Finset (Fin N)) :
    List (Finset (Fin N)) :=
  if _hL : (topLayer G A).Nonempty then
    topLayer G A :: peelingPartitionAux G (A \ topLayer G A)
  else
    []
termination_by A.card
decreasing_by
  exact Finset.card_lt_card (Finset.sdiff_ssubset (topLayer_subset G A) _hL)

/-- The peeling topological partition `P₁, ..., P_M` of `Fin N` induced by relation `G`
(`main.tex:157, 217-221`). -/
def peelingPartition {N : ℕ} (G : Finset (Fin N × Fin N)) : List (Finset (Fin N)) :=
  peelingPartitionAux G Finset.univ

/-- The 0-based partition index `D_i` of file `i` in a partition list `P` (`main.tex:159, 210`). -/
def partitionIndex {N : ℕ} : List (Finset (Fin N)) → Fin N → ℕ
  | [], _ => 0
  | B :: rest, x => if x ∈ B then 0 else partitionIndex rest x + 1

private theorem peelingPartitionAux_forall_blocks {N : ℕ} (G : Finset (Fin N × Fin N))
    (P : Finset (Fin N) → Prop) (A : Finset (Fin N))
    (hP : ∀ A' ⊆ A, (topLayer G A').Nonempty → P (topLayer G A')) :
    ∀ B ∈ peelingPartitionAux G A, P B := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [peelingPartitionAux]
    split_ifs with hL
    · intro B hB
      simp only [List.mem_cons] at hB
      rcases hB with rfl | hB'
      · exact hP A Finset.Subset.rfl hL
      · have hlt : (A \ topLayer G A).card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.sdiff_ssubset (topLayer_subset G A) hL)
        exact ih _ hlt (A \ topLayer G A)
          (fun A' hA' ↦ hP A' (Finset.Subset.trans hA' Finset.sdiff_subset)) rfl B hB'
    · intro B hB
      simp at hB

private theorem peelingPartitionAux_subset {N : ℕ} (G : Finset (Fin N × Fin N))
    (A : Finset (Fin N)) :
    ∀ B ∈ peelingPartitionAux G A, B ⊆ A :=
  peelingPartitionAux_forall_blocks G (· ⊆ A) A fun A' hA' _ ↦
    Finset.Subset.trans (topLayer_subset G A') hA'

private theorem peelingPartitionAux_nonempty_blocks {N : ℕ} (G : Finset (Fin N × Fin N))
    (A : Finset (Fin N)) :
    ∀ B ∈ peelingPartitionAux G A, B.Nonempty :=
  peelingPartitionAux_forall_blocks G Finset.Nonempty A fun _ _ hL ↦ hL

private theorem peelingPartitionAux_pairwise_disjoint {N : ℕ} (G : Finset (Fin N × Fin N))
    (A : Finset (Fin N)) :
    (peelingPartitionAux G A).Pairwise Disjoint := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [peelingPartitionAux]
    split_ifs with hL
    · rw [List.pairwise_cons]
      refine ⟨fun B hB ↦ ?_, ?_⟩
      · have hsub : B ⊆ A \ topLayer G A := peelingPartitionAux_subset G (A \ topLayer G A) B hB
        exact Disjoint.mono_right hsub Finset.disjoint_sdiff
      · have hlt : (A \ topLayer G A).card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.sdiff_ssubset (topLayer_subset G A) hL)
        exact ih _ hlt (A \ topLayer G A) rfl
    · exact List.Pairwise.nil

private theorem peelingPartitionAux_antichain {N : ℕ} (G : Finset (Fin N × Fin N))
    (A : Finset (Fin N)) :
    ∀ B ∈ peelingPartitionAux G A, ∀ u ∈ B, ∀ v ∈ B, (u, v) ∉ G :=
  peelingPartitionAux_forall_blocks G (fun B ↦ ∀ u ∈ B, ∀ v ∈ B, (u, v) ∉ G) A fun A' _ _ ↦
    topLayer_antichain G A'

private theorem peelingPartitionAux_covers_of_acyclic {N : ℕ} {G : Finset (Fin N × Fin N)}
    (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G) (A : Finset (Fin N)) :
    ∀ x ∈ A, ∃ B ∈ peelingPartitionAux G A, x ∈ B := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro x hxA
    have hA : A.Nonempty := ⟨x, hxA⟩
    have hL : (topLayer G A).Nonempty := topLayer_nonempty_of_acyclic hG hA
    rw [peelingPartitionAux]
    simp only [hL, ↓reduceDIte]
    by_cases hxL : x ∈ topLayer G A
    · exact ⟨topLayer G A, List.mem_cons_self, hxL⟩
    · have hlt : (A \ topLayer G A).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset (topLayer_subset G A) hL)
      obtain ⟨B, hB, hxB⟩ := ih _ hlt (A \ topLayer G A) rfl x (Finset.mem_sdiff.mpr ⟨hxA, hxL⟩)
      exact ⟨B, List.mem_cons_of_mem _ hB, hxB⟩

private theorem sum_card_peelingPartitionAux_of_acyclic {N : ℕ} {G : Finset (Fin N × Fin N)}
    (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G) (A : Finset (Fin N)) :
    ((peelingPartitionAux G A).map Finset.card).sum = A.card := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : A.Nonempty
    · have hL : (topLayer G A).Nonempty := topLayer_nonempty_of_acyclic hG hA
      rw [peelingPartitionAux]
      simp only [hL, ↓reduceDIte, List.map_cons, List.sum_cons]
      have hlt : (A \ topLayer G A).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset (topLayer_subset G A) hL)
      rw [ih _ hlt (A \ topLayer G A) rfl, add_comm,
        Finset.card_sdiff_add_card_eq_card (topLayer_subset G A), hn]
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      rw [peelingPartitionAux]
      have hEmpty : ¬(topLayer G ∅).Nonempty := by simp [topLayer]
      simp only [hEmpty, ↓reduceDIte, List.map_nil, List.sum_nil]
      simpa using hn

private theorem partitionIndex_lt_of_mem_rel_aux {N : ℕ} {G : Finset (Fin N × Fin N)}
    (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G) (A : Finset (Fin N)) :
    ∀ {j i : Fin N}, j ∈ A → i ∈ A → (j, i) ∈ G →
      partitionIndex (peelingPartitionAux G A) i < partitionIndex (peelingPartitionAux G A) j := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro j i hjA hiA hji
    have hL : (topLayer G A).Nonempty := topLayer_nonempty_of_acyclic hG ⟨j, hjA⟩
    rw [peelingPartitionAux]
    simp only [hL, ↓reduceDIte]
    have hjnotL : j ∉ topLayer G A := by
      intro hjL
      exact (mem_topLayer_iff.mp hjL).2 i hiA hji
    simp only [partitionIndex, hjnotL, ↓reduceIte]
    by_cases hiL : i ∈ topLayer G A
    · simp only [hiL, ↓reduceIte]
      exact Nat.succ_pos _
    · simp only [hiL, ↓reduceIte]
      have hlt : (A \ topLayer G A).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset (topLayer_subset G A) hL)
      have hrec := ih _ hlt (A \ topLayer G A) rfl
        (Finset.mem_sdiff.mpr ⟨hjA, hjnotL⟩) (Finset.mem_sdiff.mpr ⟨hiA, hiL⟩) hji
      omega

/-- Every block of `peelingPartition G` is nonempty (`main.tex:157`). -/
theorem peelingPartition_nonempty_blocks {N : ℕ} (G : Finset (Fin N × Fin N)) :
    ∀ B ∈ peelingPartition G, B.Nonempty :=
  peelingPartitionAux_nonempty_blocks G Finset.univ

/-- No two distinct blocks of `peelingPartition G` share a common file (`main.tex:157`). -/
theorem peelingPartition_pairwise_disjoint {N : ℕ} (G : Finset (Fin N × Fin N)) :
    (peelingPartition G).Pairwise Disjoint :=
  peelingPartitionAux_pairwise_disjoint G Finset.univ

/-- Within each block of `peelingPartition G`, no two files have a discovered relative popularity
comparison in `G` (`main.tex:157`). -/
theorem peelingPartition_antichain {N : ℕ} (G : Finset (Fin N × Fin N)) :
    ∀ B ∈ peelingPartition G, ∀ u ∈ B, ∀ v ∈ B, (u, v) ∉ G :=
  peelingPartitionAux_antichain G Finset.univ

/-- For any acyclic relation `G`, every file belongs to some block of `peelingPartition G`. -/
theorem peelingPartition_covers_of_acyclic {N : ℕ} {G : Finset (Fin N × Fin N)}
    (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G) (x : Fin N) :
    ∃ B ∈ peelingPartition G, x ∈ B :=
  peelingPartitionAux_covers_of_acyclic hG Finset.univ x (Finset.mem_univ x)

/-- Partition cardinality identity (`main.tex:157`): for any acyclic `G`,
`∑_{l=1}^{M_t} |P_{tl}| = N`. -/
theorem sum_card_peelingPartition_of_acyclic {N : ℕ} {G : Finset (Fin N × Fin N)}
    (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G) :
    ((peelingPartition G).map Finset.card).sum = N := by
  simpa [peelingPartition] using sum_card_peelingPartitionAux_of_acyclic hG Finset.univ

/-- Strict topological ordering (`main.tex:157`): for any acyclic `G`, if `(j, i) ∈ G` (file `i`
has evidence of strictly higher popularity than file `j`), then file `i` is placed in a strictly
smaller-index partition than file `j`. -/
theorem partitionIndex_lt_of_mem_rel_of_acyclic {N : ℕ} {G : Finset (Fin N × Fin N)}
    (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G) {j i : Fin N} (hji : (j, i) ∈ G) :
    partitionIndex (peelingPartition G) i < partitionIndex (peelingPartition G) j :=
  partitionIndex_lt_of_mem_rel_aux hG Finset.univ (Finset.mem_univ j) (Finset.mem_univ i) hji

/-- If `topLayer G Finset.univ` is empty (for instance when `G` is cyclic on all vertices), then
`peelingPartition G` terminates immediately with the empty list `[]`. -/
theorem peelingPartition_eq_nil_of_topLayer_empty {N : ℕ} {G : Finset (Fin N × Fin N)}
    (h : topLayer G Finset.univ = ∅) :
    peelingPartition G = [] := by
  unfold peelingPartition
  rw [peelingPartitionAux]
  have hno : ¬(topLayer G Finset.univ).Nonempty := by simp [h]
  simp only [hno, ↓reduceDIte]

/-- Initial partition (Algorithm 1, `main.tex:196`): for `G₀ = ∅` and `N > 0`, `M₀ = 1` and
`P_{(0)1} = [N]`. -/
theorem peelingPartition_empty {N : ℕ} (hN : 0 < N) :
    peelingPartition (∅ : Finset (Fin N × Fin N)) = [Finset.univ] := by
  unfold peelingPartition
  rw [peelingPartitionAux]
  have htop : topLayer (∅ : Finset (Fin N × Fin N)) Finset.univ = Finset.univ := by
    ext x; simp [mem_topLayer_iff]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simp only [htop, hne, ↓reduceDIte, Finset.sdiff_self]
  congr 1
  rw [peelingPartitionAux]
  have hEmpty : ¬(topLayer (∅ : Finset (Fin N × Fin N)) ∅).Nonempty := by simp [topLayer]
  simp only [hEmpty, ↓reduceDIte]

/-- The oracle's complete strict popularity relation on `Fin N`: `(j, i) ∈ oracleOrderRel N` iff
`i < j` (smaller index corresponds to strictly higher popularity, `main.tex:82, 238`). -/
def oracleOrderRel (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1

/-- `oracleOrderRel N` is acyclic. -/
theorem oracleOrderRel_acyclic (N : ℕ) :
    Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ oracleOrderRel N := by
  apply Relation.acyclic_of_rank (f := fun i : Fin N ↦ N - i.val)
  intro u v huv
  simp only [oracleOrderRel, Finset.mem_filter, Finset.mem_univ, true_and] at huv
  have : u.val < N := u.isLt
  have : v.val < u.val := huv
  omega

private theorem peelingPartitionAux_oracleOrderRel_tail (N k : ℕ) (hk : k ≤ N) :
    peelingPartitionAux (oracleOrderRel N)
      (Finset.univ.filter fun i : Fin N ↦ k ≤ i.val) =
      ((List.finRange N).drop k).map fun i ↦ ({i} : Finset (Fin N)) := by
  induction hm : N - k generalizing k with
  | zero =>
    have hEq : k = N := by omega
    rw [hEq]
    have hEmpty : (Finset.univ.filter fun i : Fin N ↦ N ≤ i.val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_le.mpr i.isLt
    rw [hEmpty, peelingPartitionAux]
    have hno : ¬(topLayer (oracleOrderRel N) ∅).Nonempty := by simp [topLayer]
    simp only [hno, ↓reduceDIte]
    have hdrop : (List.finRange N).drop N = [] := by
      rw [List.drop_eq_nil_iff, List.length_finRange]
    rw [hdrop, List.map_nil]
  | succ m ih =>
    have hklt : k < N := by omega
    let tail := Finset.univ.filter fun i : Fin N ↦ k ≤ i.val
    let elem : Fin N := ⟨k, hklt⟩
    have htop : topLayer (oracleOrderRel N) tail = {elem} := by
      ext j
      simp only [mem_topLayer_iff, tail, oracleOrderRel, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Fin.ext_iff, elem]
      constructor
      · rintro ⟨hkj, hno⟩
        by_contra hne
        have hlt : k < j.val := by omega
        exact hno ⟨k, hklt⟩ le_rfl hlt
      · rintro rfl
        refine ⟨le_rfl, fun i hi hlt ↦ ?_⟩
        exact not_lt.mpr hi hlt
    have hsdiff : tail \ {elem} = Finset.univ.filter fun i : Fin N ↦ k + 1 ≤ i.val := by
      ext j
      simp only [tail, elem, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    change peelingPartitionAux (oracleOrderRel N) tail = _
    rw [peelingPartitionAux]
    simp only [htop, Finset.singleton_nonempty elem, ↓reduceDIte, hsdiff]
    rw [ih (k + 1) (by omega) (by omega)]
    have hdrop : (List.finRange N).drop k = elem :: (List.finRange N).drop (k + 1) := by
      have hlen : k < (List.finRange N).length := by simp [hklt]
      rw [List.drop_eq_getElem_cons hlen]
      simp [elem]
    rw [hdrop, List.map_cons]

/-- Oracle partition theorem (§IV, `main.tex:238`): under the oracle's complete popularity order,
each peeling partition block is a singleton and there are `N` blocks in popularity order
`[{0}, {1}, ..., {N - 1}]`. -/
theorem peelingPartition_oracleOrderRel (N : ℕ) :
    peelingPartition (oracleOrderRel N) =
      (List.finRange N).map fun i ↦ ({i} : Finset (Fin N)) := by
  have h0 := peelingPartitionAux_oracleOrderRel_tail N 0 (Nat.zero_le N)
  have huniv : (Finset.univ.filter fun i : Fin N ↦ 0 ≤ i.val) = Finset.univ := by
    ext i; simp
  simpa [peelingPartition, huniv] using h0

/-! ### Sub-round decomposition and Algorithm 1 state machine (`main.tex:159-165, 192-228`) -/

/-- The number of binary sub-steps in round `t`, `θ_t = max_i C_{ti}` (`main.tex:165, 205`). -/
def maxRequestCount {K N : ℕ} (d : Fin K → Fin N) : ℕ :=
  Finset.univ.sup (requestCount d)

/-- `requestCount d i ≤ maxRequestCount d` for every file `i`. -/
theorem requestCount_le_maxRequestCount {K N : ℕ} (d : Fin K → Fin N) (i : Fin N) :
    requestCount d i ≤ maxRequestCount d :=
  Finset.le_sup (f := requestCount d) (Finset.mem_univ i)

/-- The sub-step count `θ_t` never exceeds the number of users `K`. -/
theorem maxRequestCount_le_users {K N : ℕ} (d : Fin K → Fin N) :
    maxRequestCount d ≤ K :=
  Finset.sup_le fun i _ ↦ requestCount_le_users d i

/-- The binary request indicator `β_{α i} = I{C_{ti} > α} ∈ {0, 1}` at 0-based sub-step `α`
(`main.tex:208, 222`). -/
def subRoundIndicator {K N : ℕ} (d : Fin K → Fin N) (α : ℕ) (i : Fin N) : ℕ :=
  if α < requestCount d i then 1 else 0

/-- Every sub-round indicator lies in `{0, 1}` (`main.tex:165, 208`). -/
theorem subRoundIndicator_mem_zero_one {K N : ℕ} (d : Fin K → Fin N) (α : ℕ) (i : Fin N) :
    subRoundIndicator d α i = 0 ∨ subRoundIndicator d α i = 1 := by
  unfold subRoundIndicator
  split_ifs <;> simp

/-- Exact conservation of requests across sub-rounds (`main.tex:165, 206-223`):
`∑_{α=0}^{θ_t - 1} β_{α i} = C_{ti}` for every file `i`. -/
theorem sum_subRoundIndicator_eq_requestCount {K N : ℕ} (d : Fin K → Fin N) (i : Fin N) :
    ∑ α ∈ Finset.range (maxRequestCount d), subRoundIndicator d α i = requestCount d i := by
  have hle : requestCount d i ≤ maxRequestCount d := requestCount_le_maxRequestCount d i
  unfold subRoundIndicator
  rw [Finset.sum_boole]
  have hfilt : (Finset.range (maxRequestCount d)).filter (fun α ↦ α < requestCount d i) =
      Finset.range (requestCount d i) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, Finset.card_range, Nat.cast_id]

/-- Within-partition pairwise difference `U_{γij} = I{D_{γi} = D_{γj}} (β_{γi} - β_{γj})`
(`main.tex:159, 210`). -/
def pairUpdateU {N : ℕ} (P : List (Finset (Fin N))) (β : Fin N → ℕ) (i j : Fin N) : ℤ :=
  if partitionIndex P i = partitionIndex P j then (β i : ℤ) - (β j : ℤ) else 0

/-- Skew-symmetry of `pairUpdateU`: `U_{γji} = -U_{γij}`. -/
theorem pairUpdateU_skew {N : ℕ} (P : List (Finset (Fin N))) (β : Fin N → ℕ) (i j : Fin N) :
    pairUpdateU P β j i = -pairUpdateU P β i j := by
  unfold pairUpdateU
  by_cases h : partitionIndex P i = partitionIndex P j
  · simp only [h, ↓reduceIte]
    ring
  · have h' : partitionIndex P j ≠ partitionIndex P i := Ne.symm h
    simp only [h, h', ↓reduceIte, neg_zero]

/-- Self-difference vanishes: `U_{γii} = 0`. -/
@[simp]
theorem pairUpdateU_self {N : ℕ} (P : List (Finset (Fin N))) (β : Fin N → ℕ) (i : Fin N) :
    pairUpdateU P β i i = 0 := by
  simp [pairUpdateU]

/-- For binary indicators `β : Fin N → ℕ` taking values in `{0, 1}`, `|U_{γij}| ≤ 1`. -/
theorem abs_pairUpdateU_le_one {N : ℕ} (P : List (Finset (Fin N))) {β : Fin N → ℕ}
    (hβ : ∀ k, β k = 0 ∨ β k = 1) (i j : Fin N) :
    |pairUpdateU P β i j| ≤ 1 := by
  unfold pairUpdateU
  split_ifs
  · rcases hβ i with hi | hi <;> rcases hβ j with hj | hj <;> simp [hi, hj]
  · simp

/-- Frozen-pair property: once `(j, i) ∈ G` (or `(i, j) ∈ G`) for an acyclic relation `G`, files
`i` and `j` sit in different partitions, so `U_{γij} = 0` (`main.tex:159`). -/
theorem pairUpdateU_eq_zero_of_mem_rel {N : ℕ} {G : Finset (Fin N × Fin N)}
    (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G) (β : Fin N → ℕ) {i j : Fin N}
    (hrel : (j, i) ∈ G ∨ (i, j) ∈ G) :
    pairUpdateU (peelingPartition G) β i j = 0 := by
  unfold pairUpdateU
  have hne : partitionIndex (peelingPartition G) i ≠ partitionIndex (peelingPartition G) j := by
    rcases hrel with hji | hij
    · exact ne_of_lt (partitionIndex_lt_of_mem_rel_of_acyclic hG hji)
    · exact ne_of_gt (partitionIndex_lt_of_mem_rel_of_acyclic hG hij)
  simp [hne]

/-- State of Algorithm 1 (`\label{alg:Algorithm}`, `main.tex:192-228`) on `N` files:
discovered popularity relation `G`, cumulative pairwise differences `S`, cumulative absolute
differences `V`, and current peeling partition `P`. -/
@[ext]
structure TopRankState (N : ℕ) where
  /-- Discovered pairwise popularity relation `G ⊆ [N]^2` (`(j, i) ∈ rel` means `p_i > p_j`). -/
  rel : Finset (Fin N × Fin N)
  /-- Cumulative pairwise difference statistics `S_{γij}`. -/
  statS : Fin N → Fin N → ℤ
  /-- Cumulative pairwise absolute-difference counts `V_{γij}`. -/
  statV : Fin N → Fin N → ℕ
  /-- Current peeling topological partition `P_{γ1}, ..., P_{γ M_γ}`. -/
  partition : List (Finset (Fin N))

/-- Initial state of Algorithm 1 (`main.tex:195-196`): `G₀ = ∅`, `S = 0`, `V = 0`, and
`P₀ = peelingPartition ∅`. -/
def TopRankState.init (N : ℕ) : TopRankState N where
  rel := ∅
  statS := fun _ _ ↦ 0
  statV := fun _ _ ↦ 0
  partition := peelingPartition ∅

/-- One binary sub-step of Algorithm 1 (lines 8–21, `main.tex:207-221`): updates `S`, `V`, adds
every pair `(j, i)` exceeding `τ(V, δ)` with `V > 0` to `G`, and recomputes the peeling partition.
-/
noncomputable def subStep {N : ℕ} (δ : ℝ) (st : TopRankState N) (β : Fin N → ℕ) :
    TopRankState N := by
  classical
  let U : Fin N → Fin N → ℤ := pairUpdateU st.partition β
  let S' : Fin N → Fin N → ℤ := fun i j ↦ st.statS i j + U i j
  let V' : Fin N → Fin N → ℕ := fun i j ↦ st.statV i j + (U i j).natAbs
  let added : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N ↦
      0 < V' p.2 p.1 ∧ topRankThreshold (V' p.2 p.1) δ ≤ (S' p.2 p.1 : ℝ)
  let G' : Finset (Fin N × Fin N) := st.rel ∪ added
  exact { rel := G', statS := S', statV := V', partition := peelingPartition G' }

/-- Full round update of Algorithm 1 (lines 6–24, `main.tex:205-225`): decomposes `d` into
`θ_t = maxRequestCount d` binary sub-steps and applies `subStep` sequentially. -/
noncomputable def roundUpdate {K N : ℕ} (δ : ℝ) (st : TopRankState N) (d : Fin K → Fin N) :
    TopRankState N :=
  (List.range (maxRequestCount d)).foldl (fun s α ↦ subStep δ s (subRoundIndicator d α)) st

/-- Monotonicity of the discovered relation `G` under `subStep` (`main.tex:215`). -/
theorem subStep_rel_subset {N : ℕ} (δ : ℝ) (st : TopRankState N) (β : Fin N → ℕ) :
    st.rel ⊆ (subStep δ st β).rel := by
  classical
  unfold subStep
  exact Finset.subset_union_left

/-- Algebraic skew-symmetry and domination invariant for `(S, V)`. -/
def TopRankState.HasSkewSymmStats {N : ℕ} (st : TopRankState N) : Prop :=
  (∀ i j, st.statS j i = -st.statS i j) ∧
  (∀ i j, st.statV j i = st.statV i j) ∧
  (∀ i j, (st.statS i j).natAbs ≤ st.statV i j)

/-- The initial state satisfies `HasSkewSymmStats`. -/
theorem TopRankState.init_hasSkewSymmStats (N : ℕ) : (TopRankState.init N).HasSkewSymmStats := by
  refine ⟨fun _ _ ↦ by simp [TopRankState.init], fun _ _ ↦ rfl,
    fun _ _ ↦ by simp [TopRankState.init]⟩

/-- `subStep` preserves skew-symmetry of `S`, symmetry of `V`, and `|S_{ij}| ≤ V_{ij}`. -/
theorem subStep_preserves_skew_symm {N : ℕ} (δ : ℝ) {st : TopRankState N}
    (h : st.HasSkewSymmStats) (β : Fin N → ℕ) :
    (subStep δ st β).HasSkewSymmStats := by
  classical
  obtain ⟨hS, hV, hle⟩ := h
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · change st.statS j i + pairUpdateU st.partition β j i =
      -(st.statS i j + pairUpdateU st.partition β i j)
    rw [hS, pairUpdateU_skew]
    ring
  · change st.statV j i + (pairUpdateU st.partition β j i).natAbs =
      st.statV i j + (pairUpdateU st.partition β i j).natAbs
    rw [hV, pairUpdateU_skew, Int.natAbs_neg]
  · change (st.statS i j + pairUpdateU st.partition β i j).natAbs ≤
      st.statV i j + (pairUpdateU st.partition β i j).natAbs
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (hle i j) _)

/-- Under `HasSkewSymmStats` and `δ ∈ (0, 1)`, a single `subStep` adds no self-loop `(i, i)` and
cannot add both `(j, i)` and `(i, j)` simultaneously. -/
theorem subStep_no_new_self_loop_and_asymmetric {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {st : TopRankState N} (h : st.HasSkewSymmStats) (β : Fin N → ℕ) :
    (∀ i : Fin N, (i, i) ∈ (subStep δ st β).rel → (i, i) ∈ st.rel) ∧
    (∀ i j : Fin N, (j, i) ∈ (subStep δ st β).rel → (i, j) ∈ (subStep δ st β).rel →
      (j, i) ∈ st.rel ∨ (i, j) ∈ st.rel) := by
  classical
  have h' := subStep_preserves_skew_symm δ h β
  obtain ⟨hS', hV', _⟩ := h'
  constructor
  · intro i hi
    unfold subStep at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with hold | ⟨hVpos, hSge⟩
    · exact hold
    · exfalso
      have hSi0 : (subStep δ st β).statS i i = 0 := by
        have hself := hS' i i
        omega
      have hSi_eq : st.statS i i + pairUpdateU st.partition β i i = 0 := hSi0
      rw [hSi_eq] at hSge
      have hτpos := topRankThreshold_pos hVpos hδ0 hδ1
      simp only [Int.cast_zero] at hSge
      linarith
  · intro i j hji hij
    by_contra hneither
    push Not at hneither
    unfold subStep at hji hij
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hji hij
    rcases hji with hold | ⟨hVpos, hSge1⟩
    · exact hneither.1 hold
    · rcases hij with hold | ⟨_, hSge2⟩
      · exact hneither.2 hold
      · have hSskew : (st.statS j i + pairUpdateU st.partition β j i) =
            -(st.statS i j + pairUpdateU st.partition β i j) := hS' i j
        have hVeq : (st.statV j i + (pairUpdateU st.partition β j i).natAbs) =
            (st.statV i j + (pairUpdateU st.partition β i j).natAbs) := hV' i j
        rw [hSskew, hVeq, Int.cast_neg] at hSge2
        have hτpos := topRankThreshold_pos hVpos hδ0 hδ1
        linarith

/-- State consistency invariant of Algorithm 1: the stored partition matches `peelingPartition rel`,
and every pair already exceeding the threshold is already recorded in `rel`. -/
def TopRankState.IsConsistent {N : ℕ} (δ : ℝ) (st : TopRankState N) : Prop :=
  st.partition = peelingPartition st.rel ∧
  ∀ i j : Fin N, 0 < st.statV i j → topRankThreshold (st.statV i j) δ ≤ (st.statS i j : ℝ) →
    (j, i) ∈ st.rel

/-- The initial state `TopRankState.init N` is consistent for every `δ`. -/
theorem TopRankState.init_isConsistent (δ : ℝ) (N : ℕ) : (TopRankState.init N).IsConsistent δ := by
  refine ⟨rfl, fun _ _ hV _ ↦ ?_⟩
  simp [TopRankState.init] at hV

/-- Every `subStep` outputs a consistent state. -/
theorem subStep_isConsistent {N : ℕ} (δ : ℝ) (st : TopRankState N) (β : Fin N → ℕ) :
    (subStep δ st β).IsConsistent δ := by
  classical
  refine ⟨rfl, fun i j hV hS ↦ ?_⟩
  unfold subStep
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨hV, hS⟩

/-- Within-partition constant binary feedback leaves any consistent state completely unchanged. -/
theorem subStep_eq_of_partition_const {N : ℕ} {δ : ℝ} {st : TopRankState N}
    (hcons : st.IsConsistent δ) {β : Fin N → ℕ}
    (hconst : ∀ i j : Fin N, partitionIndex st.partition i = partitionIndex st.partition j →
      β i = β j) :
    subStep δ st β = st := by
  classical
  have hU0 : ∀ i j : Fin N, pairUpdateU st.partition β i j = 0 := by
    intro i j
    unfold pairUpdateU
    split_ifs with heq
    · rw [hconst i j heq, sub_self]
    · rfl
  have hrel_eq : (subStep δ st β).rel = st.rel := by
    ext ⟨j, i⟩
    unfold subStep
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hU0, add_zero,
      Int.natAbs_zero]
    exact ⟨fun h ↦ h.elim id fun ⟨hV, hS⟩ ↦ hcons.2 i j hV hS, Or.inl⟩
  apply TopRankState.ext hrel_eq
  · funext i j
    change st.statS i j + pairUpdateU st.partition β i j = st.statS i j
    rw [hU0, add_zero]
  · funext i j
    change st.statV i j + (pairUpdateU st.partition β i j).natAbs = st.statV i j
    rw [hU0]
    simp
  · change peelingPartition (subStep δ st β).rel = st.partition
    rw [hrel_eq, hcons.1]

/-- **Within-partition attack invariance (§III, `main.tex:159`)**: if every pair of files in the
same current partition receives equal request counts in round `t`, then `roundUpdate` leaves the
entire TopRank state `(G, S, V, P)` completely unchanged. -/
theorem roundUpdate_eq_of_partition_const {K N : ℕ} {δ : ℝ} {st : TopRankState N}
    (hcons : st.IsConsistent δ) {d : Fin K → Fin N}
    (hconst : ∀ i j : Fin N, partitionIndex st.partition i = partitionIndex st.partition j →
      requestCount d i = requestCount d j) :
    roundUpdate δ st d = st := by
  unfold roundUpdate
  have hfold : ∀ l : List ℕ,
      l.foldl (fun s α ↦ subStep δ s (subRoundIndicator d α)) st = st := by
    intro l
    induction l with
    | nil => rfl
    | cons α rest ih =>
      rw [List.foldl_cons]
      have hstep : subStep δ st (subRoundIndicator d α) = st := by
        apply subStep_eq_of_partition_const hcons
        intro i j hij
        simp only [subRoundIndicator, hconst i j hij]
      rw [hstep, ih]
  exact hfold _

/-- **Uniform-attack invariance (§III, `main.tex:159`; §V, `main.tex:270`)**: in an abnormal
"Attack" round where all files receive the exact same number of requests (e.g., every file is
requested once), Algorithm 1's state `(G, S, V, P)` is completely unchanged. -/
theorem roundUpdate_eq_of_uniform_attack {K N : ℕ} {δ : ℝ} {st : TopRankState N}
    (hcons : st.IsConsistent δ) {d : Fin K → Fin N}
    (hattack : ∀ i j : Fin N, requestCount d i = requestCount d j) :
    roundUpdate δ st d = st :=
  roundUpdate_eq_of_partition_const hcons fun i j _ ↦ hattack i j

/-! ### History-based popular group selection: Method 1 & Method 2 (`main.tex:170-187`) -/

/-- Prefix union `⋃_{i=1}^b P_i` of the first `b` blocks of partition list `P` (`main.tex:174`). -/
def prefixPartitionUnion {N : ℕ} (P : List (Finset (Fin N))) (b : ℕ) : Finset (Fin N) :=
  (P.take b).foldr (· ∪ ·) ∅

/-- Membership in `prefixPartitionUnion P b` iff membership in one of the first `b` blocks. -/
theorem mem_prefixPartitionUnion_iff {N : ℕ} (P : List (Finset (Fin N))) (b : ℕ) (x : Fin N) :
    x ∈ prefixPartitionUnion P b ↔ ∃ B ∈ P.take b, x ∈ B := by
  unfold prefixPartitionUnion
  induction P.take b with
  | nil => simp
  | cons B rest ih =>
    simp [ih]

/-- For pairwise disjoint blocks, the cardinality of `prefixPartitionUnion P b` equals the sum of
the block cardinalities `∑_{i=1}^b |P_i|` (`main.tex:177`). -/
theorem card_prefixPartitionUnion_of_pairwise {N : ℕ} {P : List (Finset (Fin N))}
    (hdisj : P.Pairwise Disjoint) (b : ℕ) :
    (prefixPartitionUnion P b).card = ((P.take b).map Finset.card).sum := by
  unfold prefixPartitionUnion
  have htake : (P.take b).Pairwise Disjoint := hdisj.sublist (List.take_sublist b P)
  generalize P.take b = l at htake ⊢
  induction l with
  | nil => simp
  | cons B rest ih =>
    rw [List.pairwise_cons] at htake
    rw [List.foldr_cons, List.map_cons, List.sum_cons]
    have hdisj_fold : Disjoint B (rest.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_left]
      intro x hxB hxrest
      have hex : ∃ C ∈ rest, x ∈ C := by
        clear htake ih
        induction rest with
        | nil => simp at hxrest
        | cons C cs ihc =>
          simp only [List.foldr_cons, Finset.mem_union] at hxrest
          rcases hxrest with hxC | hxcs
          · exact ⟨C, List.mem_cons_self, hxC⟩
          · obtain ⟨D, hD, hxD⟩ := ihc hxcs
            exact ⟨D, List.mem_cons_of_mem _ hD, hxD⟩
      obtain ⟨C, hC, hxC⟩ := hex
      exact Finset.disjoint_left.mp (htake.1 C hC) hxB hxC
    rw [Finset.card_union_of_disjoint hdisj_fold, ih htake.2]

/-- If `P` covers `Finset.univ`, then `prefixPartitionUnion P P.length = Finset.univ`. -/
theorem prefixPartitionUnion_length_eq_univ {N : ℕ} {P : List (Finset (Fin N))}
    (hcov : ∀ x : Fin N, ∃ B ∈ P, x ∈ B) :
    prefixPartitionUnion P P.length = Finset.univ := by
  ext x
  simp only [mem_prefixPartitionUnion_iff, List.take_length, Finset.mem_univ, iff_true]
  exact hcov x

/-- For a nonempty-block pairwise-disjoint partition `P`, `prefixPartitionUnion P b` has strictly
increasing cardinality in `b ∈ {0, ..., P.length}`. -/
theorem card_prefixPartitionUnion_strictMono {N : ℕ} {P : List (Finset (Fin N))}
    (hne : ∀ B ∈ P, B.Nonempty) (hdisj : P.Pairwise Disjoint) {b₁ b₂ : ℕ}
    (hlt : b₁ < b₂) (hle : b₂ ≤ P.length) :
    (prefixPartitionUnion P b₁).card < (prefixPartitionUnion P b₂).card := by
  rw [card_prefixPartitionUnion_of_pairwise hdisj b₁,
    card_prefixPartitionUnion_of_pairwise hdisj b₂]
  have hsplit : P.take b₂ = P.take b₁ ++ (P.drop b₁).take (b₂ - b₁) := by
    rw [← List.take_add, Nat.add_sub_of_le (le_of_lt hlt)]
  rw [hsplit, List.map_append, List.sum_append]
  have hdrop_ne : ((P.drop b₁).take (b₂ - b₁)).length ≠ 0 := by
    rw [List.length_take, List.length_drop]
    omega
  obtain ⟨B, rest, hcons⟩ := List.exists_cons_of_length_pos (Nat.pos_of_ne_zero hdrop_ne)
  rw [hcons, List.map_cons, List.sum_cons]
  have hBmem : B ∈ P := by
    have h1 : B ∈ (P.drop b₁).take (b₂ - b₁) := by rw [hcons]; exact List.mem_cons_self
    exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
  have hBpos : 0 < B.card := Finset.card_pos.mpr (hne B hBmem)
  omega

/-- Physical delivery rate for an arbitrary set `D` of distinct requested files and popular group
`P` with cache size `M` (`main.tex:139, 183, 202-204`). -/
noncomputable def setDeliveryRate {N : ℕ} (M : ℝ) (D P : Finset (Fin N)) : ℝ :=
  (if M < (P.card : ℝ) then popularDeliveryRate (P.card : ℝ) M (D ∩ P).card else 0) +
    ((D \ P).card : ℝ)

/-- `groupDeliveryRate M d P` agrees with `setDeliveryRate M (requestedFiles d) P`. -/
theorem groupDeliveryRate_eq_setDeliveryRate {K N : ℕ} (M : ℝ) (d : Fin K → Fin N)
    (P : Finset (Fin N)) :
    groupDeliveryRate M d P = setDeliveryRate M (requestedFiles d) P := by
  unfold setDeliveryRate
  by_cases h : M < (P.card : ℝ)
  · rw [groupDeliveryRate_eq_totalDeliveryRate h, totalDeliveryRate_eq_add,
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), popularRequests_eq_card]
    have hsum := popularRequests_add_unpopularRequests d P
    have hcast : (popularRequests d P : ℝ) + (unpopularRequests d P : ℝ) =
        (distinctRequests d : ℝ) := by exact_mod_cast hsum
    rw [popularRequests_eq_card, unpopularRequests_eq_card] at hcast
    linarith
  · push Not at h
    rw [groupDeliveryRate_of_le h, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr h)),
      zero_add, unpopularRequests_eq_card]

/-- Aggregated request set `⋃_{d ∈ hist} requestedFiles d` over a history window `hist`
(Method 1, `main.tex:183`). -/
def historyAggregatedRequests {K N : ℕ} (hist : List (Fin K → Fin N)) : Finset (Fin N) :=
  hist.foldr (fun d acc ↦ requestedFiles d ∪ acc) ∅

private noncomputable def argminPrefixAux {N : ℕ} (M : ℝ) (P : List (Finset (Fin N)))
    (D : Finset (Fin N)) : ℕ → List ℕ → ℕ
  | best, [] => best
  | best, b :: bs =>
    if setDeliveryRate M D (prefixPartitionUnion P b) <
        setDeliveryRate M D (prefixPartitionUnion P best) then
      argminPrefixAux M P D b bs
    else
      argminPrefixAux M P D best bs

private theorem argminPrefixAux_spec {N : ℕ} (M : ℝ) (P : List (Finset (Fin N)))
    (D : Finset (Fin N)) (best : ℕ) (bs : List ℕ) :
    argminPrefixAux M P D best bs ∈ best :: bs ∧
    ∀ b ∈ best :: bs,
      setDeliveryRate M D (prefixPartitionUnion P (argminPrefixAux M P D best bs)) ≤
        setDeliveryRate M D (prefixPartitionUnion P b) := by
  induction bs generalizing best with
  | nil =>
    simp [argminPrefixAux]
  | cons x xs ih =>
    unfold argminPrefixAux
    split_ifs with hlt
    · obtain ⟨hmem, hmin⟩ := ih x
      refine ⟨List.mem_cons_of_mem best hmem, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact le_trans (hmin x List.mem_cons_self) (le_of_lt hlt)
      · exact hmin b hb'
    · push Not at hlt
      obtain ⟨hmem, hmin⟩ := ih best
      refine ⟨?_, fun b hb ↦ ?_⟩
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with hEq | hmem'
        · exact Or.inl hEq
        · exact Or.inr (Or.inr hmem')
      · rcases List.mem_cons.mp hb with hEq | hb1
        · rw [hEq]
          exact hmin best List.mem_cons_self
        · rcases List.mem_cons.mp hb1 with hEq | hb'
          · rw [hEq]
            exact le_trans (hmin best List.mem_cons_self) hlt
          · exact hmin b (List.mem_cons_of_mem best hb')

/-- Optimal prefix count `b* ∈ {1, ..., P.length}` minimizing `setDeliveryRate` on request set `D`
(`\label{Fpopg}`, `main.tex:172-178`). Returns `0` if `P` is empty. -/
noncomputable def bestPrefixCount {N : ℕ} (M : ℝ) (P : List (Finset (Fin N)))
    (D : Finset (Fin N)) : ℕ :=
  if P.length = 0 then 0
  else argminPrefixAux M P D 1 (List.range' 2 (P.length - 1))

/-- Optimality and range of `bestPrefixCount`: for nonempty `P`, `1 ≤ b* ≤ P.length` and `b*`
minimizes `setDeliveryRate M D (prefixPartitionUnion P b)` over all `b ∈ {1, ..., P.length}`. -/
theorem bestPrefixCount_spec {N : ℕ} (M : ℝ) {P : List (Finset (Fin N))} (hP : P ≠ [])
    (D : Finset (Fin N)) :
    1 ≤ bestPrefixCount M P D ∧ bestPrefixCount M P D ≤ P.length ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ P.length →
      setDeliveryRate M D (prefixPartitionUnion P (bestPrefixCount M P D)) ≤
        setDeliveryRate M D (prefixPartitionUnion P b) := by
  have hlen : P.length ≠ 0 := by simp [hP]
  unfold bestPrefixCount
  simp only [hlen, ↓reduceIte]
  obtain ⟨hmem, hmin⟩ := argminPrefixAux_spec M P D 1 (List.range' 2 (P.length - 1))
  have hmem_iff : ∀ x : ℕ, x ∈ 1 :: List.range' 2 (P.length - 1) ↔ 1 ≤ x ∧ x ≤ P.length := by
    intro x
    simp only [List.mem_cons, List.mem_range', one_mul]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
    · rintro ⟨hx1, hx2⟩
      by_cases h1 : x = 1
      · exact Or.inl h1
      · exact Or.inr ⟨x - 2, by omega, by omega⟩
  have hr := (hmem_iff _).mp hmem
  exact ⟨hr.1, hr.2, fun b hb1 hb2 ↦ hmin b ((hmem_iff b).mpr ⟨hb1, hb2⟩)⟩

/-- **Method 1 (OPM1, `main.tex:183`)**: aggregates requests over the history window `hist` into a
single set and picks `b*` minimizing delivery rate. -/
noncomputable def method1SelectPrefix {K N : ℕ} (M : ℝ) (P : List (Finset (Fin N)))
    (hist : List (Fin K → Fin N)) : ℕ :=
  bestPrefixCount M P (historyAggregatedRequests hist)

private def argmaxCountAux (votes : List ℕ) : ℕ → List ℕ → ℕ
  | best, [] => best
  | best, b :: bs =>
    if votes.count best < votes.count b then
      argmaxCountAux votes b bs
    else
      argmaxCountAux votes best bs

private theorem argmaxCountAux_spec (votes : List ℕ) (best : ℕ) (bs : List ℕ) :
    argmaxCountAux votes best bs ∈ best :: bs ∧
    ∀ b ∈ best :: bs, votes.count b ≤ votes.count (argmaxCountAux votes best bs) := by
  induction bs generalizing best with
  | nil => simp [argmaxCountAux]
  | cons x xs ih =>
    unfold argmaxCountAux
    split_ifs with hlt
    · obtain ⟨hmem, hmax⟩ := ih x
      refine ⟨List.mem_cons_of_mem best hmem, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact le_trans (le_of_lt hlt) (hmax x List.mem_cons_self)
      · exact hmax b hb'
    · push Not at hlt
      obtain ⟨hmem, hmax⟩ := ih best
      refine ⟨?_, fun b hb ↦ ?_⟩
      · simp only [List.mem_cons] at hmem ⊢
        rcases hmem with hEq | hmem'
        · exact Or.inl hEq
        · exact Or.inr (Or.inr hmem')
      · rcases List.mem_cons.mp hb with hEq | hb1
        · rw [hEq]
          exact hmax best List.mem_cons_self
        · rcases List.mem_cons.mp hb1 with hEq | hb'
          · rw [hEq]
            exact le_trans hlt (hmax best List.mem_cons_self)
          · exact hmax b (List.mem_cons_of_mem best hb')

/-- Per-round optimal prefix counts `[b*(d) | d ∈ hist]` used by Method 2 (`main.tex:186`). -/
noncomputable def method2Votes {K N : ℕ} (M : ℝ) (P : List (Finset (Fin N)))
    (hist : List (Fin K → Fin N)) : List ℕ :=
  hist.map fun d ↦ bestPrefixCount M P (requestedFiles d)

/-- **Method 2 (OPM2, `main.tex:186`)**: computes the per-round optimal prefix count `b*(d)` for
each round `d ∈ hist` and selects the most frequent (mode) value. -/
noncomputable def method2SelectPrefix {K N : ℕ} (M : ℝ) (P : List (Finset (Fin N)))
    (hist : List (Fin K → Fin N)) : ℕ :=
  match method2Votes M P hist with
  | [] => P.length
  | b :: bs => argmaxCountAux (b :: bs) b bs

/-- Mode optimality of Method 2 (`main.tex:186`): for nonempty history `hist`,
`method2SelectPrefix` achieves the maximum frequency among per-round optimal prefix counts. -/
theorem method2SelectPrefix_is_mode {K N : ℕ} (M : ℝ) (P : List (Finset (Fin N)))
    {hist : List (Fin K → Fin N)} (hhist : hist ≠ []) :
    method2SelectPrefix M P hist ∈ method2Votes M P hist ∧
    ∀ b ∈ method2Votes M P hist,
      (method2Votes M P hist).count b ≤
        (method2Votes M P hist).count (method2SelectPrefix M P hist) := by
  cases hist with
  | nil => exact absurd rfl hhist
  | cons d rest =>
    dsimp only [method2SelectPrefix, method2Votes, List.map_cons]
    exact argmaxCountAux_spec _ _ _

/-- When all `N` files are requested (`D = Finset.univ`) and `0 < M`, `setDeliveryRate` is
strictly decreasing in the cardinality `|P|` of the popular group (`main.tex:184`). -/
theorem setDeliveryRate_univ_strictAnti {N : ℕ} {M : ℝ} (hM : 0 < M) {P₁ P₂ : Finset (Fin N)}
    (hcard : P₁.card < P₂.card) :
    setDeliveryRate M Finset.univ P₂ < setDeliveryRate M Finset.univ P₁ := by
  have heq : ∀ P : Finset (Fin N),
      setDeliveryRate M Finset.univ P =
        groupDeliveryRate M (id : Fin N → Fin N) (prefixGroup N P.card) := by
    intro P
    have hreq : requestedFiles (id : Fin N → Fin N) = Finset.univ := by
      ext i; exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ mem_requestedFiles_iff.mpr ⟨i, rfl⟩⟩
    have hPle : P.card ≤ N := by
      simpa using Finset.card_le_univ P
    rw [groupDeliveryRate_eq_setDeliveryRate, hreq]
    unfold setDeliveryRate
    have hc : (prefixGroup N P.card).card = P.card := card_prefixGroup_of_le hPle
    have hsdiff1 : (Finset.univ \ P).card = N - P.card := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
      have hcardN : (Finset.univ : Finset (Fin N)).card = N := by simp
      omega
    have hsdiff2 : (Finset.univ \ prefixGroup N P.card).card = N - P.card := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (prefixGroup N P.card))
      have hcardN : (Finset.univ : Finset (Fin N)).card = N := by simp
      rw [hc] at hadd
      omega
    simp [hc, hsdiff1, hsdiff2]
  rw [heq P₁, heq P₂]
  have hreq : requestedFiles (id : Fin N → Fin N) = Finset.univ := by
    ext i; exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ mem_requestedFiles_iff.mpr ⟨i, rfl⟩⟩
  have hP₂le : P₂.card ≤ N := by simpa using Finset.card_le_univ P₂
  exact groupDeliveryRate_all_requested_strictAnti hM hreq hcard hP₂le

/-- **Method 1 full-history degeneracy theorem (§III, `main.tex:184`)**:
for any acyclic relation `G` on `N > 0` files and cache size `M > 0`, if the aggregated request
history contains every file on the server (`historyAggregatedRequests hist = Finset.univ`), then
Method 1 uniquely selects all partitions (`b* = (peelingPartition G).length`) and classifies all
`N` files as popular. -/
theorem method1_full_history_selects_all {K N : ℕ} (hN : 0 < N) {M : ℝ} (hM : 0 < M)
    {G : Finset (Fin N × Fin N)} (hG : Relation.Acyclic fun u v : Fin N ↦ (u, v) ∈ G)
    {hist : List (Fin K → Fin N)} (hall : historyAggregatedRequests hist = Finset.univ) :
    method1SelectPrefix M (peelingPartition G) hist = (peelingPartition G).length ∧
    prefixPartitionUnion (peelingPartition G) (method1SelectPrefix M (peelingPartition G) hist) =
      Finset.univ := by
  set P := peelingPartition G
  have hne_blocks : ∀ B ∈ P, B.Nonempty := peelingPartition_nonempty_blocks G
  have hdisj : P.Pairwise Disjoint := peelingPartition_pairwise_disjoint G
  have hcov : ∀ x : Fin N, ∃ B ∈ P, x ∈ B := peelingPartition_covers_of_acyclic hG
  have hPne : P ≠ [] := by
    intro hemp
    obtain ⟨B, hB, _⟩ := hcov ⟨0, hN⟩
    rw [hemp] at hB
    simp at hB
  have hspec := bestPrefixCount_spec M hPne (historyAggregatedRequests hist)
  set b := method1SelectPrefix M P hist
  have hb_eq : b = P.length := by
    by_contra hne
    have hlt : b < P.length := lt_of_le_of_ne hspec.2.1 hne
    have hcard_lt : (prefixPartitionUnion P b).card < (prefixPartitionUnion P P.length).card :=
      card_prefixPartitionUnion_strictMono hne_blocks hdisj hlt le_rfl
    have hrate_lt : setDeliveryRate M Finset.univ (prefixPartitionUnion P P.length) <
        setDeliveryRate M Finset.univ (prefixPartitionUnion P b) :=
      setDeliveryRate_univ_strictAnti hM hcard_lt
    have hPpos : 1 ≤ P.length := Nat.pos_of_ne_zero (by simp [hPne])
    have hmin := hspec.2.2 P.length hPpos le_rfl
    have hb_def : method1SelectPrefix M P hist =
        bestPrefixCount M P (historyAggregatedRequests hist) := rfl
    rw [← hb_def] at hmin
    rw [hall] at hmin
    exact not_lt.mpr hmin hrate_lt
  refine ⟨hb_eq, ?_⟩
  rw [hb_eq]
  exact prefixPartitionUnion_length_eq_univ hcov

/-! ### Concrete non-degenerate joint non-vacuity witness -/

/-- Unconditional concrete non-degenerate joint non-vacuity witness (`N = 5`, `K = 5`, `M = 1`,
`δ = 1 / 10`): simultaneously inhabits a strictly non-uniform sorted popularity distribution
`p = (5/15, 4/15, 3/15, 2/15, 1/15)`, an acyclic relation with nontrivial edges, a peeling
partition summing to `5` respecting topological order, a consistent skew-symmetric `TopRankState`
invariant under uniform attack, and strict rate improvement. -/
theorem nonvacuity_system_and_policy :
    ∃ (p : PMF (Fin 5)) (G : Finset (Fin 5 × Fin 5)) (d_attack : Fin 5 → Fin 5),
      IsSortedPopularity p ∧
      p ⟨4, by omega⟩ < p ⟨0, by omega⟩ ∧
      G.Nonempty ∧
      (Relation.Acyclic fun u v : Fin 5 ↦ (u, v) ∈ G) ∧
      ((peelingPartition G).map Finset.card).sum = 5 ∧
      (∀ i j : Fin 5, (j, i) ∈ G →
        partitionIndex (peelingPartition G) i < partitionIndex (peelingPartition G) j) ∧
      (TopRankState.init 5).HasSkewSymmStats ∧
      (TopRankState.init 5).IsConsistent (1 / 10) ∧
      roundUpdate (1 / 10 : ℝ) (TopRankState.init 5) d_attack = TopRankState.init 5 ∧
      totalDeliveryRate 4 1 2 5 < totalDeliveryRate 2 1 1 5 := by
  let w : Fin 5 → ENNReal := fun i ↦ ((5 - i.val : ℕ) : ENNReal) / 15
  have hsum : ∑ i : Fin 5, w i = 1 := by
    simp only [w, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
    simp only [← ENNReal.add_div]
    have hnum : (((5 - 0 : ℕ) : ENNReal) + ((5 - 1 : ℕ) : ENNReal) +
        ((5 - 2 : ℕ) : ENNReal) + ((5 - 3 : ℕ) : ENNReal) + ((5 - 4 : ℕ) : ENNReal)) = 15 := by
      norm_num
    rw [hnum]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let p : PMF (Fin 5) := ⟨w, by rw [← hsum]; exact hasSum_fintype w⟩
  let G : Finset (Fin 5 × Fin 5) := oracleOrderRel 5
  let d_attack : Fin 5 → Fin 5 := id
  have hp : IsSortedPopularity p := by
    rw [isSortedPopularity_iff]
    intro i j hij
    change w j ≤ w i
    simp only [w]
    have hnat : 5 - j.val ≤ 5 - i.val := by
      have : i.val ≤ j.val := hij
      omega
    gcongr
  have hnonunif : p ⟨4, by omega⟩ < p ⟨0, by omega⟩ := by
    change w ⟨4, by omega⟩ < w ⟨0, by omega⟩
    simp only [w]
    have h1 : (((5 - 4 : ℕ) : ENNReal) : ENNReal) < (((5 - 0 : ℕ) : ENNReal) : ENNReal) := by
      norm_num
    exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) h1
  have hGne : G.Nonempty := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by
    simp [G, oracleOrderRel]⟩
  have hGac : Relation.Acyclic fun u v : Fin 5 ↦ (u, v) ∈ G := oracleOrderRel_acyclic 5
  have hcard : ((peelingPartition G).map Finset.card).sum = 5 :=
    sum_card_peelingPartition_of_acyclic hGac
  have htopo : ∀ i j : Fin 5, (j, i) ∈ G →
      partitionIndex (peelingPartition G) i < partitionIndex (peelingPartition G) j :=
    fun _ _ hji ↦ partitionIndex_lt_of_mem_rel_of_acyclic hGac hji
  have hreq : ∀ i j : Fin 5, requestCount d_attack i = requestCount d_attack j := by
    intro i j
    have hc : ∀ x : Fin 5, requestCount d_attack x = 1 := by
      intro x
      rw [requestCount_eq_card]
      have : (Finset.univ.filter fun k : Fin 5 ↦ d_attack k = x) = {x} := by
        ext k; simp [d_attack]
      rw [this, Finset.card_singleton]
    rw [hc i, hc j]
  have hinv := roundUpdate_eq_of_uniform_attack (TopRankState.init_isConsistent (1 / 10) 5) hreq
  have hrate : totalDeliveryRate 4 1 2 5 < totalDeliveryRate 2 1 1 5 := by
    have h := lemma_stepsneed_sufficient (N₂ := 2) (M := 1) (S := 2) (h := 1) (i := 1)
      (by norm_num) (by norm_num) le_rfl le_rfl 5 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  exact ⟨p, G, d_attack, hp, hnonunif, hGne, hGac, hcard, htopo,
    TopRankState.init_hasSkewSymmStats 5,
    TopRankState.init_isConsistent (1 / 10) 5, hinv, hrate⟩

end Papers.arxiv_2603_07292

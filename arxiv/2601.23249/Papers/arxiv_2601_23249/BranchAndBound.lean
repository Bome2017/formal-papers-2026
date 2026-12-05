module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "Theoretical
   Challenges in Learning for Branch-and-Cut", arXiv:2601.23249 (v1),
   https://arxiv.org/abs/2601.23249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BranchCut
public import Papers.arxiv_2601_23249.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-and-Bound Execution, Structural Invariants, and Minimum Tree Size

This module formalizes the exact best-bound Branch-and-Bound (B&B) search tree execution, general
subtree/depth node-count theorems, best-bound chain diving, and static fractional B&B search trees
from Section 2 of Hongyu Cheng and Amitabh Basu, *Theoretical Challenges in Learning for
Branch-and-Cut* (`arXiv:2601.23249v1`), under standard Lean axioms:

- Exact best-bound queue B&B execution (`bbTreeNodes`, `bbInternalNodes`, `bbTreeSize`), proving
  termination on bounded relaxations via integer lattice-box cardinalities, the full-binary
  node-count identity `bbTreeSize π I 𝒞 = 2 * (bbInternalNodes π I 𝒞).card + 1` (and its subtree
  analogue), mandatory branching of fractional nodes whose LP value strictly exceeds
  $\mathrm{OPT}(I)$, exponential subtree size bounds, and exact spine-plus-sibling chain execution
  under best-bound diving.
- General B&B search trees (`BBSearchTree n`) and the minimum fractional B&B tree size
  `minBBTreeSize I 𝒞` ($|\mathcal{T}(I; \mathcal{C})|$), linking dynamic best-bound runs to static
  disjunction trees and establishing non-emptiness and root-optimality characterizations.

## Main declarations

- `Papers.arxiv_2601_23249.bbTreeNodes`, `bbInternalNodes`, `bbTreeSize`,
  `children_of_mem_bbInternalNodes`, `ancestor_mem_bbInternalNodes`, `mem_bbTreeNodes_cases`,
  `bbTreeNodes_induct`, `card_bbTreeNodes_eq_two_mul_card_bbInternalNodes_add_one`,
  `mem_bbInternalNodes_and_children_of_gt_mipOptVal`, `two_pow_mul_add_le_card_bbSubtreeNodes`,
  `two_pow_succ_sub_one_le_bbTreeSize`, `bbTreeNodes_eq_chain_of_best_bound_dive`: best-bound B&B
  execution, tree traversal/induction principles, and master structural theorems.
- `Papers.arxiv_2601_23249.BBSearchTree`, `IsValidDisjunctionTree`, `IsValidFractionalBBTree`,
  `minBBTreeSize`, `minBBTreeSize_le_bbTreeSize`, `one_le_minBBTreeSize`,
  `minBBTreeSize_eq_one_of_root_hasIntegralLPOpt`, `minBBTreeSize_eq_one_of_root_lpVal_le`:
  minimum B&B tree size over all fractional branching and node selection rules.

## Source correspondence

- : `bbTreeNodes`, `bbInternalNodes`, `bbTreeSize`, `BBSearchTree`,
  `IsValidFractionalBBTree`, `minBBTreeSize`,
  `card_bbTreeNodes_eq_two_mul_card_bbInternalNodes_add_one`, `minBBTreeSize_le_bbTreeSize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_23249

/-! ### 1. Exact Best-Bound Queue Branch-and-Bound Execution -/

private def stepLower {n : ℕ} (ℓ : Fin n → ℤ) : Fin n × Bool × ℤ → Fin n → ℤ
  | (_, false, _) => ℓ
  | (j, true, k) => Function.update ℓ j (max (ℓ j) (k + 1))

private def stepUpper {n : ℕ} (u : Fin n → ℤ) : Fin n × Bool × ℤ → Fin n → ℤ
  | (j, false, k) => Function.update u j (min (u j) k)
  | (_, true, _) => u

private def nodeLower {n : ℕ} (ℓ₀ : Fin n → ℤ) (N : BBNode n) : Fin n → ℤ :=
  N.history.foldl stepLower ℓ₀

private def nodeUpper {n : ℕ} (u₀ : Fin n → ℤ) (N : BBNode n) : Fin n → ℤ :=
  N.history.foldl stepUpper u₀

private lemma region_subset_nodeBox {m n : ℕ} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {ℓ₀ u₀ : Fin n → ℤ} (hBox : I.cutRegion 𝒞 ⊆ Set.Icc (fun i ↦ (ℓ₀ i : ℝ)) (fun i ↦ (u₀ i : ℝ)))
    (N : BBNode n) :
    N.region I 𝒞 ⊆ Set.Icc (fun i ↦ (nodeLower ℓ₀ N i : ℝ)) (fun i ↦ (nodeUpper u₀ N i : ℝ)) := by
  rcases N with ⟨hist⟩
  induction hist using List.reverseRecOn with
  | nil => simpa [BBNode.region_def, nodeLower, nodeUpper] using hBox
  | append_singleton hs step ih =>
    intro x hx
    obtain ⟨hℓ, hu⟩ := ih (BBNode.region_subset_of_isPrefix ⟨[step], rfl⟩ I 𝒞 hx)
    have hstep : x ∈ BBNode.stepConstraint step := hx.2 step (by simp)
    rcases step with ⟨j, _ | _, k⟩
    · refine ⟨by simpa [nodeLower, stepLower] using hℓ, fun i ↦ ?_⟩
      simp only [nodeUpper, List.foldl_append, List.foldl_cons, List.foldl_nil, stepUpper]
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, Int.cast_min, le_inf_iff]; exact ⟨hu i, hstep⟩
      · rw [Function.update_of_ne hij]; exact hu i
    · refine ⟨fun i ↦ ?_, by simpa [nodeUpper, stepUpper] using hu⟩
      simp only [nodeLower, List.foldl_append, List.foldl_cons, List.foldl_nil, stepLower]
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, Int.cast_max, Int.cast_add, Int.cast_one,
          sup_le_iff]; exact ⟨hℓ i, hstep⟩
      · rw [Function.update_of_ne hij]; exact hℓ i

private def nodeWeight {n : ℕ} (ℓ₀ u₀ : Fin n → ℤ) (N : BBNode n) : ℕ :=
  max 1 (3 * (Finset.Icc (nodeLower ℓ₀ N) (nodeUpper u₀ N)).card - 1)

private lemma one_le_nodeWeight {n : ℕ} (ℓ₀ u₀ : Fin n → ℤ) (N : BBNode n) :
    1 ≤ nodeWeight ℓ₀ u₀ N := le_max_left _ _

private lemma nodeWeight_children_lt {m n : ℕ} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {ℓ₀ u₀ : Fin n → ℤ} (hBox : I.cutRegion 𝒞 ⊆ Set.Icc (fun i ↦ (ℓ₀ i : ℝ)) (fun i ↦ (u₀ i : ℝ)))
    {N : BBNode n} {j : Fin n} (hj : j ∈ N.candidateVars I 𝒞) :
    nodeWeight ℓ₀ u₀ (N.child0 j (N.splitBound I 𝒞 j)) +
      nodeWeight ℓ₀ u₀ (N.child1 j (N.splitBound I 𝒞 j)) < nodeWeight ℓ₀ u₀ N := by
  obtain ⟨xStar, hxOpt, hni, hk⟩ := N.exists_lpOptSet_not_isIntVal_and_splitBound_eq hj
  have hxBox := region_subset_nodeBox hBox N hxOpt.1
  have hceil : ⌈xStar j⌉ = ⌊xStar j⌋ + 1 :=
    (Int.ceil_eq_floor_add_one_iff_notMem (xStar j)).mpr fun ⟨z, hz⟩ ↦ hni ⟨z, hz⟩
  have hfu : ⌊xStar j⌋ ≤ nodeUpper u₀ N j :=
    Int.cast_le.mp ((Int.floor_le (xStar j)).trans (hxBox.2 j))
  have hℓc : nodeLower ℓ₀ N j ≤ ⌈xStar j⌉ :=
    Int.cast_le.mp ((hxBox.1 j).trans (Int.le_ceil (xStar j)))
  have hc0_lo : nodeLower ℓ₀ (N.child0 j (N.splitBound I 𝒞 j)) = nodeLower ℓ₀ N := by
    simp [nodeLower, BBNode.child0_history, stepLower]
  have hc0_hi : nodeUpper u₀ (N.child0 j (N.splitBound I 𝒞 j)) =
      Function.update (nodeUpper u₀ N) j ⌊xStar j⌋ := by
    simp [nodeUpper, BBNode.child0_history, stepUpper, hk,
      min_eq_right (by simpa [nodeUpper] using hfu)]
  have hc1_lo : nodeLower ℓ₀ (N.child1 j (N.splitBound I 𝒞 j)) =
      Function.update (nodeLower ℓ₀ N) j ⌈xStar j⌉ := by
    simp [nodeLower, BBNode.child1_history, stepLower, hk, ← hceil,
      max_eq_right (by simpa [nodeLower] using hℓc)]
  have hc1_hi : nodeUpper u₀ (N.child1 j (N.splitBound I 𝒞 j)) = nodeUpper u₀ N := by
    simp [nodeUpper, BBNode.child1_history, stepUpper]
  have h1 := one_le_card_Icc_update_floor hxBox j
  have h2 := one_le_card_Icc_update_ceil hxBox j
  have hadd := card_Icc_update_floor_add_ceil hxBox hni
  simp only [nodeWeight, hc0_lo, hc0_hi, hc1_lo, hc1_hi]; omega

private def queueWeight {n : ℕ} (ℓ₀ u₀ : Fin n → ℤ) (queue : List (ℕ × BBNode n)) : ℕ :=
  (queue.map fun e ↦ nodeWeight ℓ₀ u₀ e.2).sum

private lemma queueWeight_erase_eq {n : ℕ} (ℓ₀ u₀ : Fin n → ℤ) {queue : List (ℕ × BBNode n)}
    {e : ℕ × BBNode n} (he : e ∈ queue) :
    queueWeight ℓ₀ u₀ queue = nodeWeight ℓ₀ u₀ e.2 + queueWeight ℓ₀ u₀ (queue.erase e) := by
  simpa [queueWeight] using
    ((List.perm_cons_erase he).map (fun p : ℕ × BBNode n ↦ nodeWeight ℓ₀ u₀ p.2)).sum_eq

private lemma queueWeight_append {n : ℕ} (ℓ₀ u₀ : Fin n → ℤ) (q₁ q₂ : List (ℕ × BBNode n)) :
    queueWeight ℓ₀ u₀ (q₁ ++ q₂) = queueWeight ℓ₀ u₀ q₁ + queueWeight ℓ₀ u₀ q₂ := by
  simp [queueWeight]

private lemma queueWeight_erase_lt {n : ℕ} (ℓ₀ u₀ : Fin n → ℤ) {queue : List (ℕ × BBNode n)}
    {e : ℕ × BBNode n} (he : e ∈ queue) :
    queueWeight ℓ₀ u₀ (queue.erase e) < queueWeight ℓ₀ u₀ queue := by
  have := queueWeight_erase_eq ℓ₀ u₀ he; have := one_le_nodeWeight ℓ₀ u₀ e.2; omega

private lemma queueWeight_branch_lt {m n : ℕ} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    {ℓ₀ u₀ : Fin n → ℤ} (hBox : I.cutRegion 𝒞 ⊆ Set.Icc (fun i ↦ (ℓ₀ i : ℝ)) (fun i ↦ (u₀ i : ℝ)))
    {queue : List (ℕ × BBNode n)} {e : ℕ × BBNode n} (he : e ∈ queue)
    {j : Fin n} (hj : j ∈ e.2.candidateVars I 𝒞) (id0 id1 : ℕ) :
    queueWeight ℓ₀ u₀ (queue.erase e ++ [(id0, e.2.child0 j (e.2.splitBound I 𝒞 j)),
      (id1, e.2.child1 j (e.2.splitBound I 𝒞 j))]) < queueWeight ℓ₀ u₀ queue := by
  have heq := queueWeight_erase_eq ℓ₀ u₀ he; have hlt := nodeWeight_children_lt hBox hj
  rw [queueWeight_append]; simp only [queueWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at heq ⊢; omega

private noncomputable def leQueueEntry {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (a b : ℕ × BBNode n) : Prop :=
  a.2.lpVal I 𝒞 < b.2.lpVal I 𝒞 ∨ (a.2.lpVal I 𝒞 = b.2.lpVal I 𝒞 ∧ b.1 ≤ a.1)

private lemma leQueueEntry_refl {m n : ℕ} (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (a : ℕ × BBNode n) : leQueueEntry I 𝒞 a a := Or.inr ⟨rfl, le_rfl⟩

private lemma leQueueEntry_trans {m n : ℕ} (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    {a b c : ℕ × BBNode n} (hab : leQueueEntry I 𝒞 a b) (hbc : leQueueEntry I 𝒞 b c) :
    leQueueEntry I 𝒞 a c := by
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  exacts [Or.inl (h1.trans h2), Or.inl (e2 ▸ h1), Or.inl (e1.symm ▸ h2),
    Or.inr ⟨e1.trans e2, l2.trans l1⟩]

private noncomputable def pickBetterEntry {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (a b : ℕ × BBNode n) : ℕ × BBNode n :=
  @ite _ (a.2.lpVal I 𝒞 < b.2.lpVal I 𝒞) (Classical.propDecidable _) b
    (@ite _ (b.2.lpVal I 𝒞 < a.2.lpVal I 𝒞) (Classical.propDecidable _) a
      (if b.1 < a.1 then b else a))

private lemma pickBetterEntry_spec {m n : ℕ} (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (a b : ℕ × BBNode n) :
    (pickBetterEntry I 𝒞 a b = a ∨ pickBetterEntry I 𝒞 a b = b) ∧
      leQueueEntry I 𝒞 a (pickBetterEntry I 𝒞 a b) ∧
      leQueueEntry I 𝒞 b (pickBetterEntry I 𝒞 a b) := by
  unfold pickBetterEntry; split_ifs with h1 h2 h3
  · exact ⟨Or.inr rfl, Or.inl h1, leQueueEntry_refl I 𝒞 b⟩
  · exact ⟨Or.inl rfl, leQueueEntry_refl I 𝒞 a, Or.inl h2⟩
  · exact ⟨Or.inr rfl, Or.inr ⟨le_antisymm (not_lt.mp h2) (not_lt.mp h1), h3.le⟩,
      leQueueEntry_refl I 𝒞 b⟩
  · exact ⟨Or.inl rfl, leQueueEntry_refl I 𝒞 a,
      Or.inr ⟨le_antisymm (not_lt.mp h1) (not_lt.mp h2), not_lt.mp h3⟩⟩

private noncomputable def selectBestQueueEntry {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : (queue : List (ℕ × BBNode n)) → queue ≠ [] → ℕ × BBNode n
  | [], h => False.elim (h rfl)
  | head :: tail, _ => tail.foldl (pickBetterEntry I 𝒞) head

private lemma foldl_pickBetterEntry_spec {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (tail : List (ℕ × BBNode n)) (acc : ℕ × BBNode n) :
    let best := tail.foldl (pickBetterEntry I 𝒞) acc
    (best = acc ∨ best ∈ tail) ∧ leQueueEntry I 𝒞 acc best ∧
      ∀ e ∈ tail, leQueueEntry I 𝒞 e best := by
  induction tail generalizing acc with
  | nil => exact ⟨Or.inl rfl, leQueueEntry_refl I 𝒞 acc, by simp⟩
  | cons hd tl ih =>
    obtain ⟨hmp, hap, hhp⟩ := pickBetterEntry_spec I 𝒞 acc hd
    obtain ⟨hmt, hpb, htb⟩ := ih (pickBetterEntry I 𝒞 acc hd)
    refine ⟨?_, leQueueEntry_trans I 𝒞 hap hpb, fun e he ↦ ?_⟩
    · exact hmt.elim (fun h1 ↦ hmp.elim (fun h2 ↦ Or.inl (h1.trans h2))
        (fun h2 ↦ Or.inr (List.mem_cons.mpr (Or.inl (h1.trans h2)))))
        (fun h1 ↦ Or.inr (List.mem_cons_of_mem hd h1))
    · rcases List.mem_cons.mp he with rfl | hetl
      exacts [leQueueEntry_trans I 𝒞 hhp hpb, htb e hetl]

private lemma selectBestQueueEntry_mem {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) {queue : List (ℕ × BBNode n)} (hq : queue ≠ []) :
    selectBestQueueEntry I 𝒞 queue hq ∈ queue := by
  rcases queue with _ | ⟨hd, tl⟩; · exact False.elim (hq rfl)
  exact (foldl_pickBetterEntry_spec I 𝒞 tl hd).1.elim
    (fun h ↦ List.mem_cons.mpr (Or.inl h)) (List.mem_cons_of_mem hd)

private lemma leQueueEntry_selectBestQueueEntry {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) {queue : List (ℕ × BBNode n)} (hq : queue ≠ [])
    {e : ℕ × BBNode n} (he : e ∈ queue) :
    leQueueEntry I 𝒞 e (selectBestQueueEntry I 𝒞 queue hq) := by
  rcases queue with _ | ⟨hd, tl⟩; · exact False.elim (hq rfl)
  obtain ⟨_, hhd, htl⟩ := foldl_pickBetterEntry_spec I 𝒞 tl hd
  exact (List.mem_cons.mp he).elim (fun h ↦ h ▸ hhd) (htl e)

private lemma selectBestQueueEntry_eq_of_strict_max {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) {queue : List (ℕ × BBNode n)} (hq : queue ≠ [])
    {eStar : ℕ × BBNode n} (heStar : eStar ∈ queue)
    (hstrict : ∀ e ∈ queue, e ≠ eStar → e.2.lpVal I 𝒞 < eStar.2.lpVal I 𝒞) :
    selectBestQueueEntry I 𝒞 queue hq = eStar := by
  by_contra hne
  have hlt := hstrict _ (selectBestQueueEntry_mem I 𝒞 hq) hne
  exact (leQueueEntry_selectBestQueueEntry I 𝒞 hq heStar).elim
    (fun hgt ↦ lt_irrefl _ (hlt.trans hgt)) (fun ⟨heq, _⟩ ↦ lt_irrefl _ (heq ▸ hlt))

/-- Variable selected at an internal node `N` with nonempty candidate set: returns `a` if
`π N = some a` with `a ∈ N.candidateVars I 𝒞`, and falls back to `(N.candidateVars I 𝒞).min'`
otherwise. -/
noncomputable def selectBranchVar {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (N : BBNode n) (hCand : (N.candidateVars I 𝒞).Nonempty) : Fin n :=
  match π N with
  | some a =>
      @ite _ (a ∈ N.candidateVars I 𝒞) (Classical.propDecidable _) a
        ((N.candidateVars I 𝒞).min' hCand)
  | none => (N.candidateVars I 𝒞).min' hCand

theorem selectBranchVar_mem_candidateVars {m n : ℕ} (π : BranchingPolicy n)
    (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) (N : BBNode n)
    (hCand : (N.candidateVars I 𝒞).Nonempty) :
    selectBranchVar π I 𝒞 N hCand ∈ N.candidateVars I 𝒞 := by
  cases hπ : π N with
  | none =>
    simp [selectBranchVar, hπ, Finset.min'_mem]
  | some a =>
    by_cases ha : a ∈ N.candidateVars I 𝒞
    · simp [selectBranchVar, hπ, ha]
    · simp [selectBranchVar, hπ, ha, Finset.min'_mem]

theorem selectBranchVar_eq_of_eq_some {m n : ℕ} {π : BranchingPolicy n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {N : BBNode n} (hCand : (N.candidateVars I 𝒞).Nonempty)
    {j : Fin n} (hπ : π N = some j) (hj : j ∈ N.candidateVars I 𝒞) :
    selectBranchVar π I 𝒞 N hCand = j := by
  simp [selectBranchVar, hπ, hj]

private def isDominatedByInc {m n : ℕ} (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (N : BBNode n) : Option ℝ → Prop
  | none => False
  | some zInc => N.lpVal I 𝒞 ≤ (zInc : EReal)

private noncomputable def updateIncumbent (inc : Option ℝ) (zNew : ℝ) : Option ℝ :=
  match inc with
  | none => some zNew
  | some zInc => some (max zInc zNew)

private noncomputable def bbLoop {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (ℓ₀ u₀ : Fin n → ℤ)
    (hBox : I.cutRegion 𝒞 ⊆ Set.Icc (fun i ↦ (ℓ₀ i : ℝ)) (fun i ↦ (u₀ i : ℝ)))
    (queue : List (ℕ × BBNode n)) (nextId : ℕ) (inc : Option ℝ)
    (explored internals : Finset (BBNode n)) : Finset (BBNode n) × Finset (BBNode n) :=
  if hq : queue = [] then
    (explored, internals)
  else
    let e := selectBestQueueEntry I 𝒞 queue hq
    let N := e.2
    let rest := queue.erase e
    @dite _ (N.region I 𝒞 = ∅) (Classical.propDecidable _)
      (fun _ ↦ bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox rest nextId inc explored internals)
      (fun hNe ↦
        @ite _ (isDominatedByInc I 𝒞 N inc) (Classical.propDecidable _)
          (bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox rest nextId inc explored internals)
          (@dite _ (N.hasIntegralLPOpt I 𝒞) (Classical.propDecidable _)
            (fun _ ↦
              let inc' := updateIncumbent inc (N.lpVal I 𝒞).toReal
              bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox rest nextId inc' explored internals)
            (fun hNotInt ↦
              let hCand := N.nonempty_candidateVars hBdd (Set.nonempty_iff_ne_empty.mpr hNe) hNotInt
              let j := selectBranchVar π I 𝒞 N hCand
              let k := N.splitBound I 𝒞 j
              let c0 := N.child0 j k
              let c1 := N.child1 j k
              let queue' := rest ++ [(nextId, c0), (nextId + 1, c1)]
              bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox queue' (nextId + 2) inc
                (insert c0 (insert c1 explored)) (insert N internals))))
termination_by queueWeight ℓ₀ u₀ queue
decreasing_by
  · exact queueWeight_erase_lt ℓ₀ u₀ (selectBestQueueEntry_mem I 𝒞 hq)
  · exact queueWeight_erase_lt ℓ₀ u₀ (selectBestQueueEntry_mem I 𝒞 hq)
  · exact queueWeight_erase_lt ℓ₀ u₀ (selectBestQueueEntry_mem I 𝒞 hq)
  · exact queueWeight_branch_lt hBox (selectBestQueueEntry_mem I 𝒞 hq)
      (selectBranchVar_mem_candidateVars π I 𝒞 _ _) nextId (nextId + 1)

private noncomputable def bbRun {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : Finset (BBNode n) × Finset (BBNode n) :=
  @dite _ (Bornology.IsBounded (I.cutRegion 𝒞)) (Classical.propDecidable _)
    (fun hBdd ↦
      let hEx := exists_int_box_of_isBounded hBdd
      let ℓ₀ := Classical.choose hEx
      let u₀ := Classical.choose (Classical.choose_spec hEx)
      let hBox := (Classical.choose_spec (Classical.choose_spec hEx)).2
      bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox [(0, BBNode.root)] 1 none {BBNode.root} ∅)
    (fun _ ↦ ({BBNode.root}, ∅))

/-- Set $\mathcal{T}_\pi(I; \mathcal{C})$ of all B&B nodes explored by best-bound branch-and-bound
under policy `π` on instance `I` with root cut set `𝒞`. -/
noncomputable def bbTreeNodes {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : Finset (BBNode n) :=
  (bbRun π I 𝒞).1

/-- Set $\mathcal{U}_\pi(I; \mathcal{C})$ of internal (branched) B&B nodes generated by best-bound
branch-and-bound under policy `π` on instance `I` with root cut set `𝒞`. -/
noncomputable def bbInternalNodes {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : Finset (BBNode n) :=
  (bbRun π I 𝒞).2

/-- Total number $|\mathcal{T}_\pi(I; \mathcal{C})|$ of explored nodes in the best-bound B&B tree
under policy `π` on instance `I` with root cut set `𝒞`. -/
@[expose] noncomputable def bbTreeSize {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : ℕ :=
  (bbTreeNodes π I 𝒞).card

/-- Explored nodes of `bbTreeNodes π I 𝒞` lying in the subtree rooted at `R`. -/
@[expose] noncomputable def bbSubtreeNodes {m n : ℕ} (π : BranchingPolicy n)
    (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) (R : BBNode n) : Finset (BBNode n) :=
  (bbTreeNodes π I 𝒞).filter fun M ↦ R.history <+: M.history

/-- Internal nodes of `bbInternalNodes π I 𝒞` lying in the subtree rooted at `R`. -/
@[expose] noncomputable def bbSubtreeInternalNodes {m n : ℕ} (π : BranchingPolicy n)
    (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) (R : BBNode n) : Finset (BBNode n) :=
  (bbInternalNodes π I 𝒞).filter fun M ↦ R.history <+: M.history

/-! ### 2. Structural Invariant of `bbLoop` -/

private def IncumbentSound {m n : ℕ} (I : MILPInstance m n) : Option ℝ → Prop
  | none => True
  | some zInc => I.mipRegion.Nonempty ∧ zInc ≤ I.mipOptVal

private def LeafPrunedProp {m n : ℕ} (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (M : BBNode n) : Prop :=
  M.region I 𝒞 = ∅ ∨ M.hasIntegralLPOpt I 𝒞 ∨
    (I.mipRegion.Nonempty ∧ M.lpVal I 𝒞 ≤ ((I.mipOptVal : ℝ) : EReal))

private def BBPartialTreeProp {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (explored internals : Finset (BBNode n)) : Prop :=
  BBNode.root ∈ explored ∧
    internals ⊆ explored ∧
    (∀ M ∈ explored, ∀ p : List (Fin n × Bool × ℤ),
      p <+: M.history → p ≠ M.history → (⟨p⟩ : BBNode n) ∈ internals) ∧
    (∀ N ∈ internals,
      ∃ (hne : (N.region I 𝒞).Nonempty) (hNotInt : ¬ N.hasIntegralLPOpt I 𝒞),
        let hCand := N.nonempty_candidateVars hBdd hne hNotInt
        let j := selectBranchVar π I 𝒞 N hCand
        let k := N.splitBound I 𝒞 j
        N.child0 j k ∈ explored ∧ N.child1 j k ∈ explored ∧
          ∀ M ∈ explored, N.history <+: M.history → N ≠ M →
            (N.child0 j k).history <+: M.history ∨ (N.child1 j k).history <+: M.history) ∧
    (∀ R ∈ explored,
      (explored.filter fun M ↦ R.history <+: M.history).card =
        2 * (internals.filter fun M ↦ R.history <+: M.history).card + 1)

private def BBQueueInv {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (queue : List (ℕ × BBNode n)) (nextId : ℕ) (inc : Option ℝ)
    (explored internals : Finset (BBNode n)) : Prop :=
  BBPartialTreeProp π I 𝒞 hBdd explored internals ∧
    (queue.map Prod.fst).Nodup ∧
    (queue.map Prod.snd).Nodup ∧
    (∀ e ∈ queue, e.1 < nextId ∧ e.2 ∈ explored ∧ e.2 ∉ internals) ∧
    IncumbentSound I inc ∧
    (∀ M ∈ explored, M ∉ internals → M ∉ queue.map Prod.snd → LeafPrunedProp I 𝒞 M)

private lemma prefix_ne_of_child {n : ℕ} (N : BBNode n) (j : Fin n) (dir : Bool) (k : ℤ) :
    N.history ≠ (N.child j dir k).history := by
  intro h; have hlen := congr_arg List.length h; simp at hlen

private lemma child_isPrefix_history {n : ℕ} (N : BBNode n) (j : Fin n) (dir : Bool) (k : ℤ) :
    N.history <+: (N.child j dir k).history := ⟨[(j, dir, k)], rfl⟩

private lemma child0_isPrefix_history {n : ℕ} (N : BBNode n) (j : Fin n) (k : ℤ) :
    N.history <+: (N.child0 j k).history := child_isPrefix_history N j false k

private lemma child1_isPrefix_history {n : ℕ} (N : BBNode n) (j : Fin n) (k : ℤ) :
    N.history <+: (N.child1 j k).history := child_isPrefix_history N j true k

private lemma isPrefix_of_isPrefix_append_singleton {α : Type*} {p l : List α} {a : α}
    (hp : p <+: l ++ [a]) (hne : p ≠ l ++ [a]) : p <+: l := by
  obtain ⟨t, ht⟩ := hp
  cases t using List.reverseRecOn with
  | nil => simp only [List.append_nil] at ht; exact False.elim (hne ht)
  | append_singleton ts b =>
    rw [← List.append_assoc] at ht; exact ⟨ts, (List.append_inj' ht (by simp)).1⟩

private lemma card_filter_new_child {n : ℕ} {explored internals : Finset (BBNode n)}
    (hSub : internals ⊆ explored) {N : BBNode n} (hN_notInt : N ∉ internals)
    (hNoStrictExt : ∀ M ∈ explored, N.history <+: M.history → N = M)
    {j : Fin n} {dir : Bool} {k : ℤ} :
    let c := N.child j dir k
    let cOther := N.child j (!dir) k
    ((insert c (insert cOther explored)).filter fun M ↦ c.history <+: M.history).card =
      2 * ((insert N internals).filter fun M ↦ c.history <+: M.history).card + 1 := by
  intro c cOther
  have hc_ne : c ≠ cOther := by
    cases dir; exacts [N.child0_ne_child1 j j k k, (N.child0_ne_child1 j j k k).symm]
  have hexp : ((insert c (insert cOther explored)).filter fun M ↦ c.history <+: M.history) =
      {c} := by
    ext M; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hM, hp⟩ ↦ ?_, fun hEq ↦ ⟨Or.inl hEq, hEq ▸ List.prefix_rfl⟩⟩
    rcases hM with rfl | rfl | hMold
    · rfl
    · have hEq := (List.prefix_iff_eq_take.mp hp).trans
        (List.take_of_length_le (by simp [c, cOther]))
      exact False.elim (hc_ne (BBNode.ext hEq))
    · have hNM := hNoStrictExt M hMold ((child_isPrefix_history N j dir k).trans hp)
      subst hNM; have hlen := hp.length_le; simp [c] at hlen
  have hint : ((insert N internals).filter fun M ↦ c.history <+: M.history) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro M hM
    obtain ⟨hMin, hp⟩ := Finset.mem_filter.mp hM
    rcases Finset.mem_insert.mp hMin with rfl | hMold
    · have hlen := hp.length_le; simp [c] at hlen
    · exact hN_notInt (hNoStrictExt M (hSub hMold) ((child_isPrefix_history N j dir k).trans hp) ▸
        hMold)
  rw [hexp, hint]; simp

private lemma bbPartialTreeProp_branch {m n : ℕ} {π : BranchingPolicy n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {hBdd : Bornology.IsBounded (I.cutRegion 𝒞)}
    {explored internals : Finset (BBNode n)}
    (hTree : BBPartialTreeProp π I 𝒞 hBdd explored internals)
    {N : BBNode n} (hN_exp : N ∈ explored) (hN_notInt : N ∉ internals)
    (hne : (N.region I 𝒞).Nonempty) (hNotIntLP : ¬ N.hasIntegralLPOpt I 𝒞) :
    let hCand := N.nonempty_candidateVars hBdd hne hNotIntLP
    let j := selectBranchVar π I 𝒞 N hCand
    let k := N.splitBound I 𝒞 j
    let c0 := N.child0 j k
    let c1 := N.child1 j k
    c0 ∉ explored ∧ c1 ∉ explored ∧
      BBPartialTreeProp π I 𝒞 hBdd (insert c0 (insert c1 explored)) (insert N internals) := by
  intro hCand j k c0 c1
  obtain ⟨hRoot, hSub, hAnc, hBranch, hCard⟩ := hTree
  have hNoStrictExt : ∀ M ∈ explored, N.history <+: M.history → N = M := fun M hM hp ↦ by
    by_contra hneM; exact hN_notInt (hAnc M hM N.history hp fun hh ↦ hneM (BBNode.ext hh))
  have hc0_not : c0 ∉ explored := fun hc0 ↦ prefix_ne_of_child N j false k
    (congr_arg BBNode.history (hNoStrictExt c0 hc0 (child0_isPrefix_history N j k)))
  have hc1_not : c1 ∉ explored := fun hc1 ↦ prefix_ne_of_child N j true k
    (congr_arg BBNode.history (hNoStrictExt c1 hc1 (child1_isPrefix_history N j k)))
  have hc0_ne_c1 : c0 ≠ c1 := N.child0_ne_child1 j j k k
  refine ⟨hc0_not, hc1_not, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hRoot), ?_, ?_, ?_,
    ?_⟩
  · intro M hM; refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact (Finset.mem_insert.mp hM).elim (fun h ↦ h ▸ hN_exp) fun h ↦ hSub h
  · intro M hM p hp hpne
    have hNanc (hpN : p <+: N.history) : (⟨p⟩ : BBNode n) ∈ insert N internals := by
      by_cases hpEq : p = N.history
      · exact hpEq ▸ Finset.mem_insert_self N internals
      · exact Finset.mem_insert_of_mem (hAnc N hN_exp p hpN hpEq)
    simp only [Finset.mem_insert] at hM; rcases hM with rfl | rfl | hMold
    exacts [hNanc (isPrefix_of_isPrefix_append_singleton hp hpne),
      hNanc (isPrefix_of_isPrefix_append_singleton hp hpne),
      Finset.mem_insert_of_mem (hAnc M hMold p hp hpne)]
  · intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hPold
    · refine ⟨hne, hNotIntLP, Finset.mem_insert_self c0 _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self c1 _), fun M hM hp hPM ↦ ?_⟩
      simp only [Finset.mem_insert] at hM; rcases hM with rfl | rfl | hMold
      exacts [Or.inl List.prefix_rfl, Or.inr List.prefix_rfl,
        False.elim (hPM (hNoStrictExt M hMold hp))]
    · obtain ⟨hneP, hNotIntP, hc0P, hc1P, hExtP⟩ := hBranch P hPold
      have hPN : P ≠ N := fun hEq ↦ hN_notInt (hEq ▸ hPold)
      have hPc0_ne : P.history ≠ c0.history := fun hh ↦
        hc0_not ((BBNode.ext hh).symm ▸ hSub hPold)
      have hPc1_ne : P.history ≠ c1.history := fun hh ↦
        hc1_not ((BBNode.ext hh).symm ▸ hSub hPold)
      refine ⟨hneP, hNotIntP, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc0P),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc1P), fun M hM hp hPM ↦ ?_⟩
      simp only [Finset.mem_insert] at hM; rcases hM with rfl | rfl | hMold
      · exact (hExtP N hN_exp (isPrefix_of_isPrefix_append_singleton hp hPc0_ne) hPN).imp
          (·.trans (child0_isPrefix_history N j k)) (·.trans (child0_isPrefix_history N j k))
      · exact (hExtP N hN_exp (isPrefix_of_isPrefix_append_singleton hp hPc1_ne) hPN).imp
          (·.trans (child1_isPrefix_history N j k)) (·.trans (child1_isPrefix_history N j k))
      · exact hExtP M hMold hp hPM
  · intro R hR; simp only [Finset.mem_insert] at hR; rcases hR with rfl | rfl | hRold
    · exact card_filter_new_child hSub hN_notInt hNoStrictExt (dir := false)
    · rw [Finset.insert_comm c0 c1 explored]
      exact card_filter_new_child hSub hN_notInt hNoStrictExt (dir := true)
    · by_cases hRN : R.history <+: N.history
      · have hRc0 : R.history <+: c0.history := hRN.trans (child0_isPrefix_history N j k)
        have hRc1 : R.history <+: c1.history := hRN.trans (child1_isPrefix_history N j k)
        rw [Finset.filter_insert, ite_eq_left hRc0, Finset.filter_insert, ite_eq_left hRc1,
          Finset.filter_insert, ite_eq_left hRN]
        have hc0_notF : c0 ∉ explored.filter fun M ↦ R.history <+: M.history :=
          fun h ↦ hc0_not (Finset.mem_filter.mp h).1
        have hc1_notF : c1 ∉ explored.filter fun M ↦ R.history <+: M.history :=
          fun h ↦ hc1_not (Finset.mem_filter.mp h).1
        have hN_notF : N ∉ internals.filter fun M ↦ R.history <+: M.history :=
          fun h ↦ hN_notInt (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem (by simp [hc0_ne_c1, hc0_notF]),
          Finset.card_insert_of_notMem hc1_notF, Finset.card_insert_of_notMem hN_notF,
          hCard R hRold]; omega
      · have hnotRc0 : ¬ R.history <+: c0.history := fun hp ↦
          hRN (isPrefix_of_isPrefix_append_singleton hp fun hh ↦ by
            have hEq : R = c0 := BBNode.ext hh; exact hc0_not (hEq ▸ hRold))
        have hnotRc1 : ¬ R.history <+: c1.history := fun hp ↦
          hRN (isPrefix_of_isPrefix_append_singleton hp fun hh ↦ by
            have hEq : R = c1 := BBNode.ext hh; exact hc1_not (hEq ▸ hRold))
        rw [Finset.filter_insert, ite_eq_right hnotRc0, Finset.filter_insert,
          ite_eq_right hnotRc1, Finset.filter_insert, ite_eq_right hRN]
        exact hCard R hRold

private lemma nodup_erase_of_nodup_map {α β : Type*} [DecidableEq α] {l : List α} {f : α → β}
    (hnd : (l.map f).Nodup) (x : α) : ((l.erase x).map f).Nodup :=
  List.Nodup.sublist (List.erase_sublist.map f) hnd

private lemma notMem_map_snd_erase_of_nodup {n : ℕ} {queue : List (ℕ × BBNode n)}
    (hnd : (queue.map Prod.snd).Nodup) {e : ℕ × BBNode n} (he : e ∈ queue) :
    e.2 ∉ (queue.erase e).map Prod.snd :=
  (List.nodup_cons.mp (((List.perm_cons_erase he).map Prod.snd).nodup_iff.mp hnd)).1

private lemma bbLoop_preserves_inv {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) (ℓ₀ u₀ : Fin n → ℤ)
    (hBox : I.cutRegion 𝒞 ⊆ Set.Icc (fun i ↦ (ℓ₀ i : ℝ)) (fun i ↦ (u₀ i : ℝ)))
    (queue : List (ℕ × BBNode n)) (nextId : ℕ) (inc : Option ℝ)
    (explored internals : Finset (BBNode n))
    (hInv : BBQueueInv π I 𝒞 hBdd queue nextId inc explored internals) :
    let out := bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox queue nextId inc explored internals
    explored ⊆ out.1 ∧ internals ⊆ out.2 ∧
      BBPartialTreeProp π I 𝒞 hBdd out.1 out.2 ∧
      (∀ M ∈ out.1, M ∉ out.2 → LeafPrunedProp I 𝒞 M) := by
  induction hW : queueWeight ℓ₀ u₀ queue using Nat.strong_induction_on
    generalizing queue nextId inc explored internals with
  | ind W ih =>
    rw [bbLoop.eq_1]
    by_cases hq : queue = []
    · rw [dite_eq_left hq]
      obtain ⟨hTree, _, _, _, _, hLeaf⟩ := hInv
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, hTree,
        fun M hM hMni ↦ hLeaf M hM hMni (by simp [hq])⟩
    · rw [dite_eq_right hq]; dsimp only
      let e := selectBestQueueEntry I 𝒞 queue hq
      have he_mem : e ∈ queue := selectBestQueueEntry_mem I 𝒞 hq
      have hW_erase : queueWeight ℓ₀ u₀ (queue.erase e) < W :=
        hW ▸ queueWeight_erase_lt ℓ₀ u₀ he_mem
      obtain ⟨hTree, hnd1, hnd2, hQmem, hInc, hLeaf⟩ := hInv
      obtain ⟨_, he_exp, he_notInt⟩ := hQmem e he_mem
      have hEraseInvBase : ((queue.erase e).map Prod.fst).Nodup ∧
          ((queue.erase e).map Prod.snd).Nodup ∧
          (∀ p ∈ queue.erase e, p.1 < nextId ∧ p.2 ∈ explored ∧ p.2 ∉ internals) :=
        ⟨nodup_erase_of_nodup_map hnd1 e, nodup_erase_of_nodup_map hnd2 e,
          fun p hp ↦ hQmem p (List.mem_of_mem_erase hp)⟩
      have hLeafHelper (hPruned : LeafPrunedProp I 𝒞 e.2) :
          ∀ M ∈ explored, M ∉ internals → M ∉ (queue.erase e).map Prod.snd →
            LeafPrunedProp I 𝒞 M := fun M hM hMni hMnotErase ↦ by
        by_cases hMe : M = e.2
        · exact hMe ▸ hPruned
        · refine hLeaf M hM hMni fun hMq ↦ ?_
          obtain ⟨p, hpq, hpM⟩ := List.mem_map.mp hMq
          have hpe : p ≠ e := fun hEq ↦ hMe (hpM.symm.trans (congr_arg Prod.snd hEq))
          exact hMnotErase (List.mem_map.mpr ⟨p, (List.mem_erase_of_ne hpe).mpr hpq, hpM⟩)
      by_cases hEmpty : e.2.region I 𝒞 = ∅
      · rw [dite_eq_left hEmpty]
        exact ih _ hW_erase (queue.erase e) nextId inc explored internals
          ⟨hTree, hEraseInvBase.1, hEraseInvBase.2.1, hEraseInvBase.2.2, hInc,
            hLeafHelper (Or.inl hEmpty)⟩ rfl
      · rw [dite_eq_right hEmpty]
        by_cases hDom : isDominatedByInc I 𝒞 e.2 inc
        · rw [ite_eq_left hDom]
          have hPrunedDom : LeafPrunedProp I 𝒞 e.2 := by
            rcases inc with _ | zInc; · exact False.elim hDom
            exact Or.inr (Or.inr ⟨hInc.1, hDom.trans (EReal.coe_le_coe_iff.mpr hInc.2)⟩)
          exact ih _ hW_erase (queue.erase e) nextId inc explored internals
            ⟨hTree, hEraseInvBase.1, hEraseInvBase.2.1, hEraseInvBase.2.2, hInc,
              hLeafHelper hPrunedDom⟩ rfl
        · rw [ite_eq_right hDom]
          by_cases hIntLP : e.2.hasIntegralLPOpt I 𝒞
          · rw [dite_eq_left hIntLP]
            have hMIPBound := e.2.lpVal_le_mipOptVal_of_hasIntegralLPOpt hBdd hValid hIntLP
            obtain ⟨xStar, hxOpt, _⟩ := id hIntLP
            have hval : e.2.lpVal I 𝒞 = ((I.c ⬝ᵥ xStar : ℝ) : EReal) :=
              e.2.lpVal_eq_coe_of_mem_lpOptSet hxOpt
            have htoReal : (e.2.lpVal I 𝒞).toReal ≤ I.mipOptVal := by
              rw [hval, EReal.toReal_coe]; exact EReal.coe_le_coe_iff.mp (hval ▸ hMIPBound.2)
            have hInc' : IncumbentSound I (updateIncumbent inc (e.2.lpVal I 𝒞).toReal) := by
              rcases inc with _ | zInc
              exacts [⟨hMIPBound.1, htoReal⟩, ⟨hMIPBound.1, max_le hInc.2 htoReal⟩]
            exact ih _ hW_erase (queue.erase e) nextId
              (updateIncumbent inc (e.2.lpVal I 𝒞).toReal) explored internals
              ⟨hTree, hEraseInvBase.1, hEraseInvBase.2.1, hEraseInvBase.2.2, hInc',
                hLeafHelper (Or.inr (Or.inl hIntLP))⟩ rfl
          · rw [dite_eq_right hIntLP]
            have hneReg : (e.2.region I 𝒞).Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
            obtain ⟨hc0_not, hc1_not, hTree'⟩ :=
              bbPartialTreeProp_branch hTree he_exp he_notInt hneReg hIntLP
            let hCand := e.2.nonempty_candidateVars hBdd hneReg hIntLP
            let j := selectBranchVar π I 𝒞 e.2 hCand
            let k := e.2.splitBound I 𝒞 j
            let c0 := e.2.child0 j k
            let c1 := e.2.child1 j k
            have hj := selectBranchVar_mem_candidateVars π I 𝒞 e.2 hCand
            have hW' : queueWeight ℓ₀ u₀ (queue.erase e ++ [(nextId, c0), (nextId + 1, c1)]) < W :=
              hW ▸ queueWeight_branch_lt hBox he_mem hj nextId (nextId + 1)
            have hc0_ne_c1 : c0 ≠ c1 := e.2.child0_ne_child1 j j k k
            have hnd1' :
                ((queue.erase e ++ [(nextId, c0), (nextId + 1, c1)]).map Prod.fst).Nodup := by
              rw [List.map_append, List.nodup_append]
              refine ⟨hEraseInvBase.1, by simp, fun a ha b hb hab ↦ ?_⟩
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
              have hplt := (hEraseInvBase.2.2 p hp).1
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hb; rcases hb with rfl | rfl <;> omega
            have hnd2' :
                ((queue.erase e ++ [(nextId, c0), (nextId + 1, c1)]).map Prod.snd).Nodup := by
              rw [List.map_append, List.nodup_append]
              refine ⟨hEraseInvBase.2.1, by simp [hc0_ne_c1], fun a ha b hb hab ↦ ?_⟩
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
              have hp_exp := (hEraseInvBase.2.2 p hp).2.1
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hb
              rcases hb with rfl | rfl <;> rw [hab] at hp_exp
              exacts [hc0_not hp_exp, hc1_not hp_exp]
            have hQmem' : ∀ p ∈ queue.erase e ++ [(nextId, c0), (nextId + 1, c1)],
                p.1 < nextId + 2 ∧ p.2 ∈ insert c0 (insert c1 explored) ∧
                  p.2 ∉ insert e.2 internals := by
              intro p hp; rcases List.mem_append.mp hp with hpErase | hpNew
              · obtain ⟨h1p, h2p, h3p⟩ := hEraseInvBase.2.2 p hpErase
                have hp_ne_e2 : p.2 ≠ e.2 := fun hEq ↦
                  notMem_map_snd_erase_of_nodup hnd2 he_mem (List.mem_map.mpr ⟨p, hpErase, hEq⟩)
                exact ⟨by omega, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2p),
                  by simp [hp_ne_e2, h3p]⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpNew
                rcases hpNew with rfl | rfl
                · refine ⟨by omega, Finset.mem_insert_self c0 _, fun h ↦ ?_⟩
                  exact (Finset.mem_insert.mp h).elim
                    (fun hEq ↦ prefix_ne_of_child e.2 j false k (congr_arg BBNode.history hEq.symm))
                    fun hOld ↦ hc0_not (hTree.2.1 hOld)
                · refine ⟨by omega, Finset.mem_insert_of_mem (Finset.mem_insert_self c1 _),
                    fun h ↦ ?_⟩
                  exact (Finset.mem_insert.mp h).elim
                    (fun hEq ↦ prefix_ne_of_child e.2 j true k (congr_arg BBNode.history hEq.symm))
                    fun hOld ↦ hc1_not (hTree.2.1 hOld)
            have hLeaf' : ∀ M ∈ insert c0 (insert c1 explored), M ∉ insert e.2 internals →
                M ∉ (queue.erase e ++ [(nextId, c0), (nextId + 1, c1)]).map Prod.snd →
                LeafPrunedProp I 𝒞 M := by
              intro M hM hMni hMnotQ; simp only [Finset.mem_insert] at hM
              rcases hM with rfl | rfl | hMold
              · exact False.elim (hMnotQ (by simp))
              · exact False.elim (hMnotQ (by simp))
              · have hM_ne : M ≠ e.2 := fun hEq ↦ hMni (hEq ▸ Finset.mem_insert_self _ _)
                refine hLeaf M hMold (fun h ↦ hMni (Finset.mem_insert_of_mem h)) fun hMq ↦ ?_
                obtain ⟨p, hpq, hpM⟩ := List.mem_map.mp hMq
                have hpe : p ≠ e := fun hEq ↦ hM_ne (hpM.symm.trans (congr_arg Prod.snd hEq))
                exact hMnotQ (List.mem_map.mpr ⟨p, List.mem_append_left _
                  ((List.mem_erase_of_ne hpe).mpr hpq), hpM⟩)
            obtain ⟨hSubExp, hSubInt, hTreeOut, hLeafOut⟩ :=
              ih _ hW' (queue.erase e ++ [(nextId, c0), (nextId + 1, c1)]) (nextId + 2) inc
                (insert c0 (insert c1 explored)) (insert e.2 internals)
                ⟨hTree', hnd1', hnd2', hQmem', hInc, hLeaf'⟩ rfl
            exact ⟨(Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans hSubExp),
              (Finset.subset_insert _ _).trans hSubInt, hTreeOut, hLeafOut⟩

private lemma bbRun_eq_of_isBounded {m n : ℕ} (π : BranchingPolicy n) {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) :
    bbRun π I 𝒞 =
      let hEx := exists_int_box_of_isBounded hBdd
      let ℓ₀ := Classical.choose hEx
      let u₀ := Classical.choose (Classical.choose_spec hEx)
      let hBox := (Classical.choose_spec (Classical.choose_spec hEx)).2
      bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox [(0, BBNode.root)] 1 none {BBNode.root} ∅ := by
  unfold bbRun; exact dite_eq_left hBdd

private lemma bbRun_spec {m n : ℕ} (π : BranchingPolicy n) {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    BBPartialTreeProp π I 𝒞 hBdd (bbTreeNodes π I 𝒞) (bbInternalNodes π I 𝒞) ∧
      ∀ M ∈ bbTreeNodes π I 𝒞, M ∉ bbInternalNodes π I 𝒞 → LeafPrunedProp I 𝒞 M := by
  let hEx := exists_int_box_of_isBounded hBdd
  let ℓ₀ := Classical.choose hEx
  let u₀ := Classical.choose (Classical.choose_spec hEx)
  let hBox := (Classical.choose_spec (Classical.choose_spec hEx)).2
  have hInitTree : BBPartialTreeProp π I 𝒞 hBdd {BBNode.root} ∅ := by
    refine ⟨Finset.mem_singleton_self _, Finset.empty_subset _, ?_, by simp, ?_⟩
    · intro M hM p hp hpne; rw [Finset.mem_singleton] at hM; subst hM
      simp only [BBNode.root_history, List.prefix_nil] at hp; exact False.elim (hpne hp)
    · intro R hR; rw [Finset.mem_singleton] at hR; subst hR
      have hf : (({BBNode.root} : Finset (BBNode n)).filter
          fun M ↦ (BBNode.root : BBNode n).history <+: M.history) = {BBNode.root} := by ext M; simp
      rw [hf]; simp
  have hInitInv : BBQueueInv π I 𝒞 hBdd [(0, BBNode.root)] 1 none {BBNode.root} ∅ := by
    refine ⟨hInitTree, by simp, by simp, ?_, trivial, ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; simp
    · intro M hM _ hMnotQ; rw [Finset.mem_singleton] at hM; subst hM
      exact False.elim (hMnotQ (by simp))
  obtain ⟨_, _, hTreeOut, hLeafOut⟩ :=
    bbLoop_preserves_inv π I 𝒞 hBdd hValid ℓ₀ u₀ hBox [(0, BBNode.root)] 1 none {BBNode.root} ∅
      hInitInv
  rw [bbTreeNodes, bbInternalNodes, bbRun_eq_of_isBounded π hBdd]
  exact ⟨hTreeOut, hLeafOut⟩

/-- The root node always belongs to `bbTreeNodes π I 𝒞`. -/
@[simp]
theorem root_mem_bbTreeNodes {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) :
    BBNode.root ∈ bbTreeNodes π I 𝒞 := by
  by_cases hBdd : Bornology.IsBounded (I.cutRegion 𝒞)
  · let hEx := exists_int_box_of_isBounded hBdd
    let ℓ₀ := Classical.choose hEx
    let u₀ := Classical.choose (Classical.choose_spec hEx)
    let hBox := (Classical.choose_spec (Classical.choose_spec hEx)).2
    rw [bbTreeNodes, bbRun_eq_of_isBounded π hBdd]
    suffices ∀ q nid inc exp ints, exp ⊆ (bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox q nid inc exp ints).1 from
      this _ _ _ _ _ (Finset.mem_singleton_self _)
    intro q nid inc exp ints
    induction hW : queueWeight ℓ₀ u₀ q using Nat.strong_induction_on
      generalizing q nid inc exp ints with
    | ind W ih =>
      rw [bbLoop.eq_1]
      by_cases hq : q = []
      · rw [dite_eq_left hq]
      · rw [dite_eq_right hq]; dsimp only
        have he := selectBestQueueEntry_mem I 𝒞 hq
        have hWe := hW ▸ queueWeight_erase_lt ℓ₀ u₀ he
        by_cases hE : (selectBestQueueEntry I 𝒞 q hq).2.region I 𝒞 = ∅
        · rw [dite_eq_left hE]; exact ih _ hWe _ _ _ _ _ rfl
        · rw [dite_eq_right hE]
          by_cases hD : isDominatedByInc I 𝒞 (selectBestQueueEntry I 𝒞 q hq).2 inc
          · rw [ite_eq_left hD]; exact ih _ hWe _ _ _ _ _ rfl
          · rw [ite_eq_right hD]
            by_cases hI : (selectBestQueueEntry I 𝒞 q hq).2.hasIntegralLPOpt I 𝒞
            · rw [dite_eq_left hI]; exact ih _ hWe _ _ _ _ _ rfl
            · rw [dite_eq_right hI]
              have hCand := (selectBestQueueEntry I 𝒞 q hq).2.nonempty_candidateVars hBdd
                (Set.nonempty_iff_ne_empty.mpr hE) hI
              have hW' := hW ▸ queueWeight_branch_lt hBox he
                (selectBranchVar_mem_candidateVars π I 𝒞 _ hCand) nid (nid + 1)
              exact (Finset.subset_insert _ _).trans
                ((Finset.subset_insert _ _).trans (ih _ hW' _ _ _ _ _ rfl))
  · have hRun : bbRun π I 𝒞 = ({BBNode.root}, ∅) := by
      unfold bbRun; exact dite_eq_right hBdd
    simp [bbTreeNodes, hRun]

theorem bbInternalNodes_subset_bbTreeNodes {m n : ℕ} (π : BranchingPolicy n)
    {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    bbInternalNodes π I 𝒞 ⊆ bbTreeNodes π I 𝒞 :=
  (bbRun_spec π hBdd hValid).1.2.1

/-- Every internal node `N ∈ bbInternalNodes π I 𝒞` is LP-feasible without an integral LP
optimum, has both canonical children in `bbTreeNodes π I 𝒞`, and partitions its strict explored
descendants between those two children. -/
theorem children_of_mem_bbInternalNodes {m n : ℕ} {π : BranchingPolicy n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) {N : BBNode n} (hN : N ∈ bbInternalNodes π I 𝒞) :
    ∃ (hne : (N.region I 𝒞).Nonempty) (hNotInt : ¬ N.hasIntegralLPOpt I 𝒞),
      let j := selectBranchVar π I 𝒞 N (N.nonempty_candidateVars hBdd hne hNotInt)
      let k := N.splitBound I 𝒞 j
      N.child0 j k ∈ bbTreeNodes π I 𝒞 ∧ N.child1 j k ∈ bbTreeNodes π I 𝒞 ∧
        ∀ M ∈ bbTreeNodes π I 𝒞, N.history <+: M.history → N ≠ M →
          (N.child0 j k).history <+: M.history ∨ (N.child1 j k).history <+: M.history :=
  (bbRun_spec π hBdd hValid).1.2.2.2.1 N hN

/-- Every strict ancestor of an explored node in `bbTreeNodes π I 𝒞` belongs to
`bbInternalNodes π I 𝒞`. -/
theorem ancestor_mem_bbInternalNodes {m n : ℕ} {π : BranchingPolicy n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) {M P : BBNode n} (hM : M ∈ bbTreeNodes π I 𝒞)
    (hp : P.history <+: M.history) (hne : P ≠ M) : P ∈ bbInternalNodes π I 𝒞 :=
  (bbRun_spec π hBdd hValid).1.2.2.1 M hM P.history hp fun hh ↦ hne (BBNode.ext hh)

/-- Every explored node `M ∈ bbTreeNodes π I 𝒞` is either `BBNode.root` or one of the two
canonical children of an internal parent `P ∈ bbInternalNodes π I 𝒞`. -/
theorem mem_bbTreeNodes_cases {m n : ℕ} {π : BranchingPolicy n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) {M : BBNode n} (hM : M ∈ bbTreeNodes π I 𝒞) :
    M = BBNode.root ∨
      ∃ (P : BBNode n) (_ : P ∈ bbInternalNodes π I 𝒞) (hne : (P.region I 𝒞).Nonempty)
        (hNotInt : ¬ P.hasIntegralLPOpt I 𝒞),
        let j := selectBranchVar π I 𝒞 P (P.nonempty_candidateVars hBdd hne hNotInt)
        let k := P.splitBound I 𝒞 j
        M = P.child0 j k ∨ M = P.child1 j k := by
  rcases M with ⟨hist⟩
  cases hist using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton p step =>
    right
    let P : BBNode n := ⟨p⟩
    have hPM : P ≠ ⟨p ++ [step]⟩ := fun h ↦ by
      have hlen := congr_arg (List.length ∘ BBNode.history) h; simp [P] at hlen
    have hPint : P ∈ bbInternalNodes π I 𝒞 :=
      ancestor_mem_bbInternalNodes hBdd hValid hM ⟨[step], rfl⟩ hPM
    obtain ⟨hne, hNotInt, _, _, hExt⟩ := children_of_mem_bbInternalNodes hBdd hValid hPint
    refine ⟨P, hPint, hne, hNotInt,
      (hExt ⟨p ++ [step]⟩ hM ⟨[step], rfl⟩ hPM).imp (fun hp ↦ ?_) (fun hp ↦ ?_)⟩
    · exact BBNode.ext ((List.prefix_iff_eq_take.mp hp).trans
        (List.take_of_length_le (by simp [P]))).symm
    · exact BBNode.ext ((List.prefix_iff_eq_take.mp hp).trans
        (List.take_of_length_le (by simp [P]))).symm

/-- Structural induction along explored nodes `M ∈ bbTreeNodes π I 𝒞` from `BBNode.root` through
canonical branching steps. -/
theorem bbTreeNodes_induct {m n : ℕ} {π : BranchingPolicy n} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) {Motive : BBNode n → Prop}
    (hRoot : Motive BBNode.root)
    (hStep : ∀ (P : BBNode n), P ∈ bbInternalNodes π I 𝒞 → Motive P →
      ∀ (hne : (P.region I 𝒞).Nonempty) (hNotInt : ¬ P.hasIntegralLPOpt I 𝒞),
        let j := selectBranchVar π I 𝒞 P (P.nonempty_candidateVars hBdd hne hNotInt)
        let k := P.splitBound I 𝒞 j
        (P.child0 j k ∈ bbTreeNodes π I 𝒞 → Motive (P.child0 j k)) ∧
          (P.child1 j k ∈ bbTreeNodes π I 𝒞 → Motive (P.child1 j k)))
    {M : BBNode n} (hM : M ∈ bbTreeNodes π I 𝒞) : Motive M := by
  induction hd : M.depth using Nat.strong_induction_on generalizing M with
  | ind d ih =>
    rcases mem_bbTreeNodes_cases hBdd hValid hM with rfl | ⟨P, hPint, hne, hNotInt, hChild⟩
    · exact hRoot
    · have hMP : Motive P := ih P.depth (by rcases hChild with rfl | rfl <;> simp [← hd])
        (bbInternalNodes_subset_bbTreeNodes π hBdd hValid hPint) rfl
      rcases hChild with rfl | rfl
      · exact (hStep P hPint hMP hne hNotInt).1 hM
      · exact (hStep P hPint hMP hne hNotInt).2 hM

/-- For any explored node `R ∈ bbTreeNodes π I 𝒞`, the number of explored nodes in the subtree at
`R` equals `2 * card(bbSubtreeInternalNodes π I 𝒞 R) + 1`. -/
theorem card_bbSubtreeNodes_eq {m n : ℕ} (π : BranchingPolicy n) {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) {R : BBNode n} (hR : R ∈ bbTreeNodes π I 𝒞) :
    (bbSubtreeNodes π I 𝒞 R).card = 2 * (bbSubtreeInternalNodes π I 𝒞 R).card + 1 :=
  (bbRun_spec π hBdd hValid).1.2.2.2.2 R hR

/-- Full-binary node-count identity: for any bounded relaxation with valid cuts,
`bbTreeSize π I 𝒞 = 2 * (bbInternalNodes π I 𝒞).card + 1`. -/
theorem card_bbTreeNodes_eq_two_mul_card_bbInternalNodes_add_one {m n : ℕ} (π : BranchingPolicy n)
    {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    bbTreeSize π I 𝒞 = 2 * (bbInternalNodes π I 𝒞).card + 1 := by
  have hSubRoot : bbSubtreeNodes π I 𝒞 BBNode.root = bbTreeNodes π I 𝒞 := by
    ext M; simp [bbSubtreeNodes]
  have hIntRoot : bbSubtreeInternalNodes π I 𝒞 BBNode.root = bbInternalNodes π I 𝒞 := by
    ext M; simp [bbSubtreeInternalNodes]
  rw [bbTreeSize, ← hSubRoot, ← hIntRoot]
  exact card_bbSubtreeNodes_eq π hBdd hValid (root_mem_bbTreeNodes π I 𝒞)

/-- **Master B&B Non-Pruning & Child-Generation Theorem.** Suppose `I.cutRegion 𝒞` is bounded and
all cuts in `𝒞` are valid for `I`. If an explored node `N ∈ bbTreeNodes π I 𝒞` is LP-feasible, has
no integral LP optimum, and satisfies `I.mipOptVal < N.lpVal I 𝒞`, then `N` cannot be pruned:
`N ∈ bbInternalNodes π I 𝒞`, and when `π` selects `j ∈ N.candidateVars I 𝒞`, both children
`N.child0 j (N.splitBound I 𝒞 j)` and `N.child1 j (N.splitBound I 𝒞 j)` belong to
`bbTreeNodes π I 𝒞`. -/
theorem mem_bbInternalNodes_and_children_of_gt_mipOptVal {m n : ℕ} {π : BranchingPolicy n}
    {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I)
    {N : BBNode n} (hN : N ∈ bbTreeNodes π I 𝒞) (hne : (N.region I 𝒞).Nonempty)
    (hNotInt : ¬ N.hasIntegralLPOpt I 𝒞) (hgt : ((I.mipOptVal : ℝ) : EReal) < N.lpVal I 𝒞) :
    N ∈ bbInternalNodes π I 𝒞 ∧
      ∀ j : Fin n, j ∈ N.candidateVars I 𝒞 → π N = some j →
        N.child0 j (N.splitBound I 𝒞 j) ∈ bbTreeNodes π I 𝒞 ∧
          N.child1 j (N.splitBound I 𝒞 j) ∈ bbTreeNodes π I 𝒞 := by
  obtain ⟨hTree, hLeaf⟩ := bbRun_spec π hBdd hValid
  have hN_int : N ∈ bbInternalNodes π I 𝒞 := by
    by_contra hN_notInt
    rcases hLeaf N hN hN_notInt with hEmpty | hIntLP | ⟨_, hLeOpt⟩
    · exact hne.ne_empty hEmpty
    · exact hNotInt hIntLP
    · exact lt_irrefl _ (hgt.trans_le hLeOpt)
  refine ⟨hN_int, fun j hj hπ ↦ ?_⟩
  obtain ⟨hne', hNotInt', hc0, hc1, _⟩ := hTree.2.2.2.1 N hN_int
  have hsel : selectBranchVar π I 𝒞 N (N.nonempty_candidateVars hBdd hne' hNotInt') = j :=
    selectBranchVar_eq_of_eq_some _ hπ hj
  rw [hsel] at hc0 hc1
  exact ⟨hc0, hc1⟩

/-- Disjointness of `bbSubtreeNodes` for any two explored nodes of equal depth. -/
theorem disjoint_bbSubtreeNodes_of_depth_eq {m n : ℕ} (π : BranchingPolicy n)
    (I : MILPInstance m n) (𝒞 : Finset (LinearCut n)) {R₁ R₂ : BBNode n}
    (hdepth : R₁.depth = R₂.depth) (hne : R₁ ≠ R₂) :
    Disjoint (bbSubtreeNodes π I 𝒞 R₁) (bbSubtreeNodes π I 𝒞 R₂) := by
  rw [Finset.disjoint_left]
  intro M hM1 hM2
  have heq1 := List.prefix_iff_eq_take.mp (Finset.mem_filter.mp hM1).2
  have heq2 := List.prefix_iff_eq_take.mp (Finset.mem_filter.mp hM2).2
  rw [← BBNode.depth_def, hdepth, BBNode.depth_def, ← heq2] at heq1
  exact hne (BBNode.ext heq1)

/-- General exponential subtree lower bound: if every node in `bbSubtreeNodes π I 𝒞 R` of depth
`< R.depth + k` is internal, and every node in `bbSubtreeNodes π I 𝒞 R` of depth `R.depth + k` has
at least `L` subtree nodes, then `2 ^ k * L + (2 ^ k - 1) ≤ (bbSubtreeNodes π I 𝒞 R).card`. -/
theorem two_pow_mul_add_le_card_bbSubtreeNodes {m n : ℕ} (π : BranchingPolicy n)
    {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I)
    (k L : ℕ) {R : BBNode n} (hR : R ∈ bbTreeNodes π I 𝒞)
    (hInt : ∀ N ∈ bbSubtreeNodes π I 𝒞 R, N.depth < R.depth + k → N ∈ bbInternalNodes π I 𝒞)
    (hLeaf : ∀ M ∈ bbSubtreeNodes π I 𝒞 R, M.depth = R.depth + k →
      L ≤ (bbSubtreeNodes π I 𝒞 M).card) :
    2 ^ k * L + (2 ^ k - 1) ≤ (bbSubtreeNodes π I 𝒞 R).card := by
  induction k generalizing R with
  | zero =>
    simpa using hLeaf R (Finset.mem_filter.mpr ⟨hR, List.prefix_rfl⟩) (by simp)
  | succ k ih =>
    have hRsub : R ∈ bbSubtreeNodes π I 𝒞 R := Finset.mem_filter.mpr ⟨hR, List.prefix_rfl⟩
    have hRint : R ∈ bbInternalNodes π I 𝒞 := hInt R hRsub (by omega)
    obtain ⟨hneR, hNotIntR, hc0, hc1, _⟩ := (bbRun_spec π hBdd hValid).1.2.2.2.1 R hRint
    set j := selectBranchVar π I 𝒞 R (R.nonempty_candidateVars hBdd hneR hNotIntR)
    set b := R.splitBound I 𝒞 j
    set c0 := R.child0 j b
    set c1 := R.child1 j b
    have hSub0 : bbSubtreeNodes π I 𝒞 c0 ⊆ bbSubtreeNodes π I 𝒞 R := fun M hM ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM).1,
        (child0_isPrefix_history R j b).trans (Finset.mem_filter.mp hM).2⟩
    have hSub1 : bbSubtreeNodes π I 𝒞 c1 ⊆ bbSubtreeNodes π I 𝒞 R := fun M hM ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM).1,
        (child1_isPrefix_history R j b).trans (Finset.mem_filter.mp hM).2⟩
    have hDisj : Disjoint (bbSubtreeNodes π I 𝒞 c0) (bbSubtreeNodes π I 𝒞 c1) :=
      disjoint_bbSubtreeNodes_of_depth_eq π I 𝒞 (by simp [c0, c1]) (R.child0_ne_child1 j j b b)
    have hRnot0 : R ∉ bbSubtreeNodes π I 𝒞 c0 := by
      intro h; have hlen := (Finset.mem_filter.mp h).2.length_le; simp [c0] at hlen
    have hRnot1 : R ∉ bbSubtreeNodes π I 𝒞 c1 := by
      intro h; have hlen := (Finset.mem_filter.mp h).2.length_le; simp [c1] at hlen
    have hc0Depth : c0.depth = R.depth + 1 := R.depth_child0 j b
    have hc1Depth : c1.depth = R.depth + 1 := R.depth_child1 j b
    have ih0 := ih hc0 (fun N hN hd ↦ hInt N (hSub0 hN) (by omega))
      (fun M hM hd ↦ hLeaf M (hSub0 hM) (by omega))
    have ih1 := ih hc1 (fun N hN hd ↦ hInt N (hSub1 hN) (by omega))
      (fun M hM hd ↦ hLeaf M (hSub1 hM) (by omega))
    have hSubUnion : insert R (bbSubtreeNodes π I 𝒞 c0 ∪ bbSubtreeNodes π I 𝒞 c1) ⊆
        bbSubtreeNodes π I 𝒞 R := by
      intro M hM
      rcases Finset.mem_insert.mp hM with rfl | hMu
      · exact hRsub
      · exact (Finset.mem_union.mp hMu).elim (fun h ↦ hSub0 h) (fun h ↦ hSub1 h)
    have hCardLe := Finset.card_le_card hSubUnion
    have hRnotU : R ∉ bbSubtreeNodes π I 𝒞 c0 ∪ bbSubtreeNodes π I 𝒞 c1 := by
      simp [hRnot0, hRnot1]
    rw [Finset.card_insert_of_notMem hRnotU, Finset.card_union_of_disjoint hDisj] at hCardLe
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hmul : 2 ^ (k + 1) * L = 2 ^ k * L + 2 ^ k * L := by ring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Full binary tree depth lower bound: if every explored node of depth `< d` is internal, then
`2 ^ (d + 1) - 1 ≤ bbTreeSize π I 𝒞`. -/
theorem two_pow_succ_sub_one_le_bbTreeSize {m n : ℕ} (π : BranchingPolicy n)
    {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I)
    (d : ℕ) (hInt : ∀ N ∈ bbTreeNodes π I 𝒞, N.depth < d → N ∈ bbInternalNodes π I 𝒞) :
    2 ^ (d + 1) - 1 ≤ bbTreeSize π I 𝒞 := by
  have hSubRoot : bbSubtreeNodes π I 𝒞 BBNode.root = bbTreeNodes π I 𝒞 := by
    ext M; simp [bbSubtreeNodes]
  have h := two_pow_mul_add_le_card_bbSubtreeNodes π hBdd hValid d 1
    (root_mem_bbTreeNodes π I 𝒞)
    (fun N hN hd ↦ hInt N (Finset.mem_filter.mp hN).1 (by simpa using hd))
    (fun M hM _ ↦ Finset.one_le_card.mpr ⟨M, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hM).1, List.prefix_rfl⟩⟩)
  rw [hSubRoot] at h
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [bbTreeSize]
  omega

/-! ### 3. Master Best-Bound Dive Chain Theorem -/

/-- Spine node sequence of length `d` obtained by repeatedly branching on `vars t` along direction
`dirs t` with `0` split threshold. -/
@[expose] def diveSpine {n d : ℕ} (vars : Fin d → Fin n) (dirs : Fin d → Bool) : ℕ → BBNode n
  | 0 => BBNode.root
  | t + 1 =>
      if h : t < d then
        (diveSpine vars dirs t).child (vars ⟨t, h⟩) (dirs ⟨t, h⟩) 0
      else
        diveSpine vars dirs t

/-- Off-spine sibling created at step `t : Fin d` along `diveSpine vars dirs`. -/
@[expose] def diveSibling {n d : ℕ} (vars : Fin d → Fin n) (dirs : Fin d → Bool)
    (t : Fin d) : BBNode n :=
  (diveSpine vars dirs t.val).child (vars t) (!dirs t) 0

@[simp]
lemma diveSpine_zero {n d : ℕ} (vars : Fin d → Fin n) (dirs : Fin d → Bool) :
    diveSpine vars dirs 0 = BBNode.root := rfl

lemma diveSpine_succ_of_lt {n d : ℕ} (vars : Fin d → Fin n) (dirs : Fin d → Bool) {t : ℕ}
    (ht : t < d) :
    diveSpine vars dirs (t + 1) =
      (diveSpine vars dirs t).child (vars ⟨t, ht⟩) (dirs ⟨t, ht⟩) 0 :=
  dite_eq_left ht

@[simp]
lemma depth_diveSpine {n d : ℕ} (vars : Fin d → Fin n) (dirs : Fin d → Bool) {t : ℕ}
    (ht : t ≤ d) : (diveSpine vars dirs t).depth = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < d := Nat.lt_of_succ_le ht
    rw [diveSpine_succ_of_lt vars dirs hlt, BBNode.depth_child, ih hlt.le]

lemma diveSpine_isPrefix {n d : ℕ} (vars : Fin d → Fin n) (dirs : Fin d → Bool) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) :
    (diveSpine vars dirs t₁).history <+: (diveSpine vars dirs t₂).history := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step s _ ih =>
    by_cases hs : s < d
    · rw [diveSpine_succ_of_lt vars dirs hs]
      exact ih.trans (child_isPrefix_history _ _ _ _)
    · simp [diveSpine, hs, ih]

private lemma bbLoop_all_pruned_of_le_inc {m n : ℕ} (π : BranchingPolicy n) (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (ℓ₀ u₀ : Fin n → ℤ)
    (hBox : I.cutRegion 𝒞 ⊆ Set.Icc (fun i ↦ (ℓ₀ i : ℝ)) (fun i ↦ (u₀ i : ℝ)))
    (queue : List (ℕ × BBNode n)) (nextId : ℕ) (zInc : ℝ) (explored internals : Finset (BBNode n))
    (hPrune : ∀ e ∈ queue, e.2.lpVal I 𝒞 ≤ (zInc : EReal)) :
    bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox queue nextId (some zInc) explored internals =
      (explored, internals) := by
  induction hW : queueWeight ℓ₀ u₀ queue using Nat.strong_induction_on generalizing queue with
  | ind W ih =>
    rw [bbLoop.eq_1]
    by_cases hq : queue = []
    · rw [dite_eq_left hq]
    · rw [dite_eq_right hq]; dsimp only
      let e := selectBestQueueEntry I 𝒞 queue hq
      have he_mem : e ∈ queue := selectBestQueueEntry_mem I 𝒞 hq
      have hW_er : queueWeight ℓ₀ u₀ (queue.erase e) < W := hW ▸ queueWeight_erase_lt ℓ₀ u₀ he_mem
      have hDom : isDominatedByInc I 𝒞 e.2 (some zInc) := hPrune e he_mem
      have hPruneErase : ∀ p ∈ queue.erase e, p.2.lpVal I 𝒞 ≤ (zInc : EReal) :=
        fun p hp ↦ hPrune p (List.mem_of_mem_erase hp)
      by_cases hEmpty : e.2.region I 𝒞 = ∅
      · rw [dite_eq_left hEmpty]; exact ih _ hW_er (queue.erase e) hPruneErase rfl
      · rw [dite_eq_right hEmpty, ite_eq_left hDom]
        exact ih _ hW_er (queue.erase e) hPruneErase rfl

private lemma selectBest_and_erase_mid {m n : ℕ} (I : MILPInstance m n) (𝒞 : Finset (LinearCut n))
    (qL qR : List (ℕ × BBNode n)) (eSp : ℕ × BBNode n)
    (hStrict : ∀ e ∈ qL ++ qR, e.2.lpVal I 𝒞 < eSp.2.lpVal I 𝒞) (hqNe : qL ++ eSp :: qR ≠ []) :
    selectBestQueueEntry I 𝒞 (qL ++ eSp :: qR) hqNe = eSp ∧
      (qL ++ eSp :: qR).erase (selectBestQueueEntry I 𝒞 (qL ++ eSp :: qR) hqNe) = qL ++ qR := by
  have hBest : selectBestQueueEntry I 𝒞 (qL ++ eSp :: qR) hqNe = eSp := by
    refine selectBestQueueEntry_eq_of_strict_max I 𝒞 hqNe (by simp) fun e he hne ↦ hStrict e ?_
    rcases List.mem_append.mp he with hL | hR
    · exact List.mem_append_left qR hL
    · exact (List.mem_cons.mp hR).elim (fun h ↦ False.elim (hne h)) (List.mem_append_right qL)
  have hNotInL : eSp ∉ qL := fun h ↦ lt_irrefl _ (hStrict eSp (List.mem_append_left qR h))
  exact ⟨hBest, by rw [hBest, List.erase_append_right _ hNotInL, List.erase_cons_head]⟩

/-- **Master Best-Bound Dive Chain Theorem.** Suppose `I.cutRegion 𝒞` is bounded, all cuts in `𝒞`
are valid, and `I` is a $0$--$1$ MILP. If best-bound B&B under `π` follows `diveSpine vars dirs`
for `d` steps where:
1. At each `t < d`, `diveSpine vars dirs t` is LP-feasible without an integral LP optimum and `π`
   selects `vars t ∈ candidateVars`;
2. `diveSpine vars dirs d` has an integral LP optimum with LP value equal to `I.mipOptVal`;
3. Every off-spine sibling `diveSibling vars dirs s` has LP value strictly below `I.mipOptVal`;
then `bbInternalNodes π I 𝒞` consists precisely of `{diveSpine vars dirs 0, ..., diveSpine vars
dirs (d - 1)}` of cardinality `d`, and `bbTreeSize π I 𝒞 = 2 * d + 1`. -/
theorem bbTreeNodes_eq_chain_of_best_bound_dive {m n d : ℕ} {π : BranchingPolicy n}
    {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I)
    (hZO : I.IsZeroOneMILP)
    (vars : Fin d → Fin n) (dirs : Fin d → Bool)
    (hSpineFeas : ∀ t : Fin d, ((diveSpine vars dirs t.val).region I 𝒞).Nonempty)
    (hSpineNotInt : ∀ t : Fin d, ¬ (diveSpine vars dirs t.val).hasIntegralLPOpt I 𝒞)
    (hSpineCand : ∀ t : Fin d, vars t ∈ (diveSpine vars dirs t.val).candidateVars I 𝒞)
    (hSpinePol : ∀ t : Fin d, π (diveSpine vars dirs t.val) = some (vars t))
    (hEndInt : (diveSpine vars dirs d).hasIntegralLPOpt I 𝒞)
    (hEndVal : (diveSpine vars dirs d).lpVal I 𝒞 = ((I.mipOptVal : ℝ) : EReal))
    (hSibLt : ∀ s : Fin d, (diveSibling vars dirs s).lpVal I 𝒞 < ((I.mipOptVal : ℝ) : EReal)) :
    bbInternalNodes π I 𝒞 = Finset.univ.image (fun t : Fin d ↦ diveSpine vars dirs t.val) ∧
      (bbInternalNodes π I 𝒞).card = d ∧
      bbTreeSize π I 𝒞 = 2 * d + 1 := by
  have hSpineGe (t : ℕ) (ht : t ≤ d) :
      ((I.mipOptVal : ℝ) : EReal) ≤ (diveSpine vars dirs t).lpVal I 𝒞 := by
    rw [← hEndVal]
    exact BBNode.lpVal_mono_of_isPrefix (diveSpine_isPrefix vars dirs ht) I 𝒞
  let hEx := exists_int_box_of_isBounded hBdd
  let ℓ₀ := Classical.choose hEx
  let u₀ := Classical.choose (Classical.choose_spec hEx)
  let hBox := (Classical.choose_spec (Classical.choose_spec hEx)).2
  have hStep : ∀ t : ℕ, (ht : t ≤ d) →
      ∃ (qL qR : List (ℕ × BBNode n)) (idSpine nextId : ℕ) (explored : Finset (BBNode n)),
        (∀ e ∈ qL ++ qR, ∃ s : Fin d, e.2 = diveSibling vars dirs s) ∧
        bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox [(0, BBNode.root)] 1 none {BBNode.root} ∅ =
          bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox (qL ++ (idSpine, diveSpine vars dirs t) :: qR)
            nextId none explored
            ((Finset.univ.filter fun s : Fin d ↦ s.val < t).image
              fun s ↦ diveSpine vars dirs s.val) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨[], [], 0, 1, {BBNode.root}, by simp, ?_⟩
      have hEmp : ((Finset.univ.filter fun s : Fin d ↦ s.val < 0).image
          fun s ↦ diveSpine vars dirs s.val) = ∅ := by ext x; simp
      rw [hEmp]; rfl
    | succ t ih =>
      have hlt : t < d := Nat.lt_of_succ_le ht
      let tFin : Fin d := ⟨t, hlt⟩
      obtain ⟨qL, qR, idSpine, nextId, explored, hqSibs, hLoopEq⟩ := ih hlt.le
      let eSp : ℕ × BBNode n := (idSpine, diveSpine vars dirs t)
      let queue_t := qL ++ eSp :: qR
      have hqNe : queue_t ≠ [] := by simp [queue_t]
      obtain ⟨hBest, hEraseEq⟩ := selectBest_and_erase_mid I 𝒞 qL qR eSp (fun e he ↦ by
          obtain ⟨s, hs⟩ := hqSibs e he
          exact hs ▸ (hSibLt s).trans_le (hSpineGe t hlt.le)) hqNe
      have hBest2 : (selectBestQueueEntry I 𝒞 queue_t hqNe).2 = diveSpine vars dirs t :=
        congr_arg Prod.snd hBest
      have hRegNe : (selectBestQueueEntry I 𝒞 queue_t hqNe).2.region I 𝒞 ≠ ∅ :=
        hBest2 ▸ (hSpineFeas tFin).ne_empty
      have hNotDom : ¬ isDominatedByInc I 𝒞 (selectBestQueueEntry I 𝒞 queue_t hqNe).2 none := id
      have hNotIntT : ¬ (selectBestQueueEntry I 𝒞 queue_t hqNe).2.hasIntegralLPOpt I 𝒞 :=
        hBest2 ▸ hSpineNotInt tFin
      let c0 := (diveSpine vars dirs t).child0 (vars tFin) 0
      let c1 := (diveSpine vars dirs t).child1 (vars tFin) 0
      have hStepUnfold :
          bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox queue_t nextId none explored
            ((Finset.univ.filter fun s : Fin d ↦ s.val < t).image
              fun s ↦ diveSpine vars dirs s.val) =
          bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox ((qL ++ qR) ++ [(nextId, c0), (nextId + 1, c1)])
            (nextId + 2) none (insert c0 (insert c1 explored))
            (insert (diveSpine vars dirs t)
              ((Finset.univ.filter fun s : Fin d ↦ s.val < t).image
                fun s ↦ diveSpine vars dirs s.val)) := by
        rw [bbLoop.eq_1, dite_eq_right hqNe]; dsimp only
        rw [dite_eq_right hRegNe, ite_eq_right hNotDom, dite_eq_right hNotIntT]
        have hSplitSp : (diveSpine vars dirs t).splitBound I 𝒞 (vars tFin) = 0 :=
          (diveSpine vars dirs t).splitBound_eq_zero_of_isZeroOneMILP hZO 𝒞
            (BBNode.mem_candidateVars_iff.mp (hSpineCand tFin)).1
        generalize_proofs hp1; revert hp1; rw [hBest2, hEraseEq]; intro hp1
        have hSel' : selectBranchVar π I 𝒞 (diveSpine vars dirs t) hp1 = vars tFin :=
          selectBranchVar_eq_of_eq_some hp1 (hSpinePol tFin) (hSpineCand tFin)
        simp only [hSel', hSplitSp, c0, c1]
      have hImgSucc : insert (diveSpine vars dirs t)
          ((Finset.univ.filter fun s : Fin d ↦ s.val < t).image
            fun s ↦ diveSpine vars dirs s.val) =
          ((Finset.univ.filter fun s : Fin d ↦ s.val < t + 1).image
            fun s ↦ diveSpine vars dirs s.val) := by
        ext M
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨s, hs, rfl⟩)
          · exact ⟨tFin, Nat.lt_succ_self t, rfl⟩
          · exact ⟨s, Nat.lt_succ_of_lt hs, rfl⟩
        · rintro ⟨s, hs, rfl⟩
          exact (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (fun h ↦ Or.inr ⟨s, h, rfl⟩)
            (fun h ↦ h ▸ Or.inl rfl)
      rw [hLoopEq, hStepUnfold, hImgSucc]
      cases hdir : dirs tFin with
      | false =>
        have hc0Eq : c0 = diveSpine vars dirs (t + 1) := by
          rw [diveSpine_succ_of_lt vars dirs hlt]; apply BBNode.ext; simp [c0, tFin, hdir]
        have hc1Eq : c1 = diveSibling vars dirs tFin := by
          apply BBNode.ext; simp [c1, diveSibling, tFin, hdir]
        refine ⟨qL ++ qR, [(nextId + 1, c1)], nextId, nextId + 2, insert c0 (insert c1 explored),
          fun e he ↦ ?_, by simp [hc0Eq]⟩
        rcases List.mem_append.mp he with heOld | heNew
        · exact hqSibs e heOld
        · simp only [List.mem_singleton] at heNew; exact ⟨tFin, heNew ▸ hc1Eq⟩
      | true =>
        have hc0Eq : c0 = diveSibling vars dirs tFin := by
          apply BBNode.ext; simp [c0, diveSibling, tFin, hdir]
        have hc1Eq : c1 = diveSpine vars dirs (t + 1) := by
          rw [diveSpine_succ_of_lt vars dirs hlt]; apply BBNode.ext; simp [c1, tFin, hdir]
        refine ⟨(qL ++ qR) ++ [(nextId, c0)], [], nextId + 1, nextId + 2,
          insert c0 (insert c1 explored), fun e he ↦ ?_, by simp [hc1Eq, List.append_assoc]⟩
        rw [List.append_nil] at he
        rcases List.mem_append.mp he with heOld | heNew
        · exact hqSibs e heOld
        · simp only [List.mem_singleton] at heNew; exact ⟨tFin, heNew ▸ hc0Eq⟩
  obtain ⟨qL, qR, idEnd, nextId, explored, hqSibs, hLoopEq⟩ := hStep d le_rfl
  let eEnd : ℕ × BBNode n := (idEnd, diveSpine vars dirs d)
  let queue_d := qL ++ eEnd :: qR
  have hqNe : queue_d ≠ [] := by simp [queue_d]
  obtain ⟨hBest, hEraseEq⟩ := selectBest_and_erase_mid I 𝒞 qL qR eEnd (fun e he ↦ by
      obtain ⟨s, hs⟩ := hqSibs e he
      exact hs ▸ (hSibLt s).trans_le hEndVal.symm.le) hqNe
  have hBest2 : (selectBestQueueEntry I 𝒞 queue_d hqNe).2 = diveSpine vars dirs d :=
    congr_arg Prod.snd hBest
  have hEndRegNe : (selectBestQueueEntry I 𝒞 queue_d hqNe).2.region I 𝒞 ≠ ∅ :=
    hBest2 ▸ (BBNode.hasIntegralLPOpt_nonempty_region hEndInt).ne_empty
  have hNotDom : ¬ isDominatedByInc I 𝒞 (selectBestQueueEntry I 𝒞 queue_d hqNe).2 none := id
  have hEndIntBest : (selectBestQueueEntry I 𝒞 queue_d hqNe).2.hasIntegralLPOpt I 𝒞 :=
    hBest2 ▸ hEndInt
  have hToReal : ((selectBestQueueEntry I 𝒞 queue_d hqNe).2.lpVal I 𝒞).toReal = I.mipOptVal := by
    rw [hBest2, hEndVal, EReal.toReal_coe]
  have hFiltUniv : (Finset.univ.filter fun s : Fin d ↦ s.val < d) = Finset.univ := by ext s; simp
  have hEndUnfold :
      bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox queue_d nextId none explored
        (Finset.univ.image fun s : Fin d ↦ diveSpine vars dirs s.val) =
      bbLoop π I 𝒞 hBdd ℓ₀ u₀ hBox (qL ++ qR) nextId (some I.mipOptVal) explored
        (Finset.univ.image fun s : Fin d ↦ diveSpine vars dirs s.val) := by
    rw [bbLoop.eq_1, dite_eq_right hqNe]; dsimp only
    rw [dite_eq_right hEndRegNe, ite_eq_right hNotDom, dite_eq_left hEndIntBest]
    dsimp only [queue_d]; rw [hEraseEq, hToReal]; rfl
  have hPruneRest : ∀ e ∈ qL ++ qR, e.2.lpVal I 𝒞 ≤ (I.mipOptVal : EReal) :=
    fun e he ↦ by obtain ⟨s, hsEq⟩ := hqSibs e he; exact hsEq ▸ (hSibLt s).le
  have hFinal : bbInternalNodes π I 𝒞 =
      Finset.univ.image (fun t : Fin d ↦ diveSpine vars dirs t.val) := by
    rw [bbInternalNodes, bbRun_eq_of_isBounded π hBdd]
    dsimp only
    rw [hLoopEq, hFiltUniv, hEndUnfold,
      bbLoop_all_pruned_of_le_inc π I 𝒞 hBdd ℓ₀ u₀ hBox (qL ++ qR) nextId I.mipOptVal
        explored _ hPruneRest]
  have hInj : Function.Injective (fun t : Fin d ↦ diveSpine vars dirs t.val) := by
    intro t₁ t₂ hEq; ext
    have hd := congr_arg BBNode.depth hEq; dsimp only at hd
    rwa [depth_diveSpine vars dirs t₁.isLt.le, depth_diveSpine vars dirs t₂.isLt.le] at hd
  have hCardInt : (bbInternalNodes π I 𝒞).card = d := by
    rw [hFinal, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have hTreeSz : bbTreeSize π I 𝒞 = 2 * d + 1 := by
    rw [card_bbTreeNodes_eq_two_mul_card_bbInternalNodes_add_one π hBdd hValid, hCardInt]
  exact ⟨hFinal, hCardInt, hTreeSz⟩

/-! ### 4. General Branch-and-Bound Search Trees and Minimum Tree Size -/

/-- Static binary search tree representing variable-bound branch-and-bound disjunctions on `n`
variables. -/
inductive BBSearchTree (n : ℕ) where
  /-- Pruned leaf node. -/
  | leaf : BBSearchTree n
  /-- Internal branching node splitting variable `j` on $x_j \le k$ vs. $x_j \ge k + 1$. -/
  | branch (j : Fin n) (k : ℤ) (left right : BBSearchTree n) : BBSearchTree n

namespace BBSearchTree

variable {n : ℕ}

/-- Total number of nodes (internal + leaves) in a `BBSearchTree`. -/
@[expose] def nodeCount : BBSearchTree n → ℕ
  | .leaf => 1
  | .branch _ _ left right => 1 + left.nodeCount + right.nodeCount

@[simp] lemma nodeCount_leaf : (leaf : BBSearchTree n).nodeCount = 1 := rfl

@[simp] lemma nodeCount_branch (j : Fin n) (k : ℤ) (left right : BBSearchTree n) :
    (branch j k left right).nodeCount = 1 + left.nodeCount + right.nodeCount := rfl

theorem one_le_nodeCount (T : BBSearchTree n) : 1 ≤ T.nodeCount := by
  cases T with | leaf => exact le_rfl | branch _ _ _ _ => simp; omega

/-- Predicate asserting that every internal split threshold in `T` equals `0`. -/
@[expose] def AllSplitZero : BBSearchTree n → Prop
  | .leaf => True
  | .branch _ k left right => k = 0 ∧ left.AllSplitZero ∧ right.AllSplitZero

end BBSearchTree

/-- Static variable-disjunction B&B certificate tree rooted at `N` over relaxation `P`. -/
@[expose] def IsValidDisjunctionTree {n : ℕ} (P : Set (Fin n → ℝ)) (intVars : Set (Fin n))
    (c : Fin n → ℝ) (optVal : ℝ) (N : BBNode n) : BBSearchTree n → Prop
  | .leaf => BBNode.rawRegion P N = ∅ ∨ ∀ x ∈ BBNode.rawRegion P N, c ⬝ᵥ x ≤ optVal
  | .branch j k left right =>
      j ∈ intVars ∧
        IsValidDisjunctionTree P intVars c optVal (N.child0 j k) left ∧
        IsValidDisjunctionTree P intVars c optVal (N.child1 j k) right

/-- Fractional-variable B&B tree validity rooted at `N` on `(I, 𝒞)`. -/
@[expose] def IsValidFractionalBBTreeAt {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (N : BBNode n) : BBSearchTree n → Prop
  | .leaf =>
      N.region I 𝒞 = ∅ ∨ N.hasIntegralLPOpt I 𝒞 ∨
        (I.mipRegion.Nonempty ∧ N.lpVal I 𝒞 ≤ ((I.mipOptVal : ℝ) : EReal))
  | .branch j k left right =>
      j ∈ N.candidateVars I 𝒞 ∧
        (∃ xStar ∈ N.lpOptSet I 𝒞, ¬ IsIntVal (xStar j) ∧ k = ⌊xStar j⌋) ∧
        IsValidFractionalBBTreeAt I 𝒞 (N.child0 j k) left ∧
        IsValidFractionalBBTreeAt I 𝒞 (N.child1 j k) right

/-- Top-level fractional B&B tree validity on `(I, 𝒞)` rooted at `BBNode.root`. -/
@[expose] def IsValidFractionalBBTree {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) (T : BBSearchTree n) : Prop :=
  IsValidFractionalBBTreeAt I 𝒞 BBNode.root T

theorem IsValidFractionalBBTreeAt.isValidDisjunctionTree {m n : ℕ} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) {N : BBNode n} {T : BBSearchTree n}
    (hT : IsValidFractionalBBTreeAt I 𝒞 N T) :
    IsValidDisjunctionTree (I.cutRegion 𝒞) I.intVarSet I.c I.mipOptVal N T := by
  induction T generalizing N with
  | leaf =>
    rcases hT with hEmpty | hIntLP | ⟨_, hLeOpt⟩
    · exact Or.inl hEmpty
    · right; intro x hx
      have hBound := (N.lpVal_le_mipOptVal_of_hasIntegralLPOpt hBdd hValid hIntLP).2
      exact EReal.coe_le_coe_iff.mp ((N.le_lpVal_of_mem_region hx).trans hBound)
    · exact Or.inr fun x hx ↦ EReal.coe_le_coe_iff.mp ((N.le_lpVal_of_mem_region hx).trans hLeOpt)
  | branch j k left right ihL ihR =>
    obtain ⟨hj, _, hL, hR⟩ := hT
    exact ⟨(BBNode.mem_candidateVars_iff.mp hj).1, ihL hL, ihR hR⟩

/-- Every valid fractional B&B tree on a bounded, valid-cut relaxation induces a valid variable
disjunction certificate tree for `I.mipOptVal`. -/
theorem IsValidFractionalBBTree.isValidDisjunctionTree {m n : ℕ} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) {T : BBSearchTree n}
    (hT : IsValidFractionalBBTree I 𝒞 T) :
    IsValidDisjunctionTree (I.cutRegion 𝒞) I.intVarSet I.c I.mipOptVal BBNode.root T :=
  IsValidFractionalBBTreeAt.isValidDisjunctionTree hBdd hValid hT

theorem IsValidFractionalBBTreeAt.allSplitZero_of_isZeroOneMILP {m n : ℕ} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hZO : I.IsZeroOneMILP) {N : BBNode n} {T : BBSearchTree n}
    (hT : IsValidFractionalBBTreeAt I 𝒞 N T) : T.AllSplitZero := by
  induction T generalizing N with
  | leaf => trivial
  | branch j k left right ihL ihR =>
    obtain ⟨hj, ⟨xStar, hxOpt, hni, hk⟩, hL, hR⟩ := hT
    have hjInt := (BBNode.mem_candidateVars_iff.mp hj).1
    have hxLP := I.cutRegion_subset_lpRegion 𝒞 (N.region_subset_cutRegion I 𝒞 hxOpt.1)
    exact ⟨hk.trans (floor_eq_zero_of_mem_Icc_of_not_isIntVal (hZO xStar hxLP j hjInt) hni),
      ihL hL, ihR hR⟩

/-- On a $0$--$1$ MILP, every internal node of a valid fractional B&B tree splits at `0`. -/
theorem IsValidFractionalBBTree.allSplitZero_of_isZeroOneMILP {m n : ℕ} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hZO : I.IsZeroOneMILP) {T : BBSearchTree n}
    (hT : IsValidFractionalBBTree I 𝒞 T) : T.AllSplitZero :=
  IsValidFractionalBBTreeAt.allSplitZero_of_isZeroOneMILP hZO hT

/-- Minimum B&B tree size $|\mathcal{T}(I; \mathcal{C})|$ over all node selection and fractional
branching rules solving `I` after adding root cuts `𝒞`. -/
noncomputable def minBBTreeSize {m n : ℕ} (I : MILPInstance m n)
    (𝒞 : Finset (LinearCut n)) : ℕ :=
  sInf {k : ℕ | ∃ T : BBSearchTree n, IsValidFractionalBBTree I 𝒞 T ∧ T.nodeCount = k}

/-- Every best-bound run under any policy `π` on a bounded valid-cut relaxation realizes a valid
fractional B&B tree of size `bbTreeSize π I 𝒞`. -/
theorem exists_isValidFractionalBBTree_eq_bbTreeSize {m n : ℕ} (π : BranchingPolicy n)
    {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    ∃ T : BBSearchTree n, IsValidFractionalBBTree I 𝒞 T ∧ T.nodeCount = bbTreeSize π I 𝒞 := by
  obtain ⟨hTree, hLeaf⟩ := bbRun_spec π hBdd hValid
  suffices ∀ R : BBNode n, R ∈ bbTreeNodes π I 𝒞 →
      ∃ T : BBSearchTree n, IsValidFractionalBBTreeAt I 𝒞 R T ∧
        T.nodeCount = (bbSubtreeNodes π I 𝒞 R).card by
    obtain ⟨T, hT, hCnt⟩ := this BBNode.root (root_mem_bbTreeNodes π I 𝒞)
    have hSubRoot : bbSubtreeNodes π I 𝒞 BBNode.root = bbTreeNodes π I 𝒞 := by
      ext M; simp [bbSubtreeNodes]
    exact ⟨T, hT, hCnt.trans (by rw [hSubRoot, bbTreeSize])⟩
  intro R hR
  induction hM : (bbSubtreeNodes π I 𝒞 R).card using Nat.strong_induction_on generalizing R with
  | ind M ih =>
    by_cases hRint : R ∈ bbInternalNodes π I 𝒞
    · obtain ⟨hneR, hNotIntR, hc0, hc1, hExt⟩ := hTree.2.2.2.1 R hRint
      set hCand := R.nonempty_candidateVars hBdd hneR hNotIntR
      set j := selectBranchVar π I 𝒞 R hCand
      set k := R.splitBound I 𝒞 j
      set c0 := R.child0 j k
      set c1 := R.child1 j k
      have hj := selectBranchVar_mem_candidateVars π I 𝒞 R hCand
      have hPart : bbSubtreeNodes π I 𝒞 R =
          insert R (bbSubtreeNodes π I 𝒞 c0 ∪ bbSubtreeNodes π I 𝒞 c1) := by
        ext X
        simp only [bbSubtreeNodes, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        refine ⟨fun ⟨hX, hp⟩ ↦ ?_, ?_⟩
        · by_cases hRX : R = X
          · exact Or.inl hRX.symm
          · exact Or.inr ((hExt X hX hp hRX).imp (fun h ↦ ⟨hX, h⟩) (fun h ↦ ⟨hX, h⟩))
        · rintro (rfl | ⟨hX, hp⟩ | ⟨hX, hp⟩)
          · exact ⟨hR, List.prefix_rfl⟩
          · exact ⟨hX, (child0_isPrefix_history R j k).trans hp⟩
          · exact ⟨hX, (child1_isPrefix_history R j k).trans hp⟩
      have hDisj : Disjoint (bbSubtreeNodes π I 𝒞 c0) (bbSubtreeNodes π I 𝒞 c1) :=
        disjoint_bbSubtreeNodes_of_depth_eq π I 𝒞 (by simp [c0, c1]) (R.child0_ne_child1 j j k k)
      have hRnot0 : R ∉ bbSubtreeNodes π I 𝒞 c0 := by
        intro h; have hlen := (Finset.mem_filter.mp h).2.length_le; simp [c0] at hlen
      have hRnot1 : R ∉ bbSubtreeNodes π I 𝒞 c1 := by
        intro h; have hlen := (Finset.mem_filter.mp h).2.length_le; simp [c1] at hlen
      have hRnotU : R ∉ bbSubtreeNodes π I 𝒞 c0 ∪ bbSubtreeNodes π I 𝒞 c1 := by
        simp [hRnot0, hRnot1]
      have hCardEq : M = 1 + (bbSubtreeNodes π I 𝒞 c0).card + (bbSubtreeNodes π I 𝒞 c1).card := by
        rw [← hM, hPart, Finset.card_insert_of_notMem hRnotU,
          Finset.card_union_of_disjoint hDisj]; omega
      have hc0Pos : 1 ≤ (bbSubtreeNodes π I 𝒞 c0).card :=
        Finset.one_le_card.mpr ⟨c0, Finset.mem_filter.mpr ⟨hc0, List.prefix_rfl⟩⟩
      have hc1Pos : 1 ≤ (bbSubtreeNodes π I 𝒞 c1).card :=
        Finset.one_le_card.mpr ⟨c1, Finset.mem_filter.mpr ⟨hc1, List.prefix_rfl⟩⟩
      obtain ⟨T₀, hT₀, hCnt₀⟩ := ih (bbSubtreeNodes π I 𝒞 c0).card (by omega) c0 hc0 rfl
      obtain ⟨T₁, hT₁, hCnt₁⟩ := ih (bbSubtreeNodes π I 𝒞 c1).card (by omega) c1 hc1 rfl
      refine ⟨.branch j k T₀ T₁, ⟨hj, R.exists_lpOptSet_not_isIntVal_and_splitBound_eq hj,
        hT₀, hT₁⟩, ?_⟩
      simp [hCnt₀, hCnt₁, ← hCardEq]
    · have hSingle : bbSubtreeNodes π I 𝒞 R = {R} := by
        ext X
        simp only [bbSubtreeNodes, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hX, hp⟩ ↦ ?_, fun hEq ↦ ⟨hEq ▸ hR, hEq ▸ List.prefix_rfl⟩⟩
        by_contra hneX
        exact hRint (hTree.2.2.1 X hX R.history hp fun hh ↦ hneX (BBNode.ext hh).symm)
      exact ⟨.leaf, hLeaf R hR hRint, by rw [← hM, hSingle]; simp⟩

theorem minBBTreeSize_le_of_isValidFractionalBBTree {m n : ℕ} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} {T : BBSearchTree n} (hT : IsValidFractionalBBTree I 𝒞 T) :
    minBBTreeSize I 𝒞 ≤ T.nodeCount :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- `minBBTreeSize I 𝒞` never exceeds `bbTreeSize π I 𝒞` for any policy `π` on a bounded valid-cut
relaxation. -/
theorem minBBTreeSize_le_bbTreeSize {m n : ℕ} (π : BranchingPolicy n) {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hBdd : Bornology.IsBounded (I.cutRegion 𝒞))
    (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    minBBTreeSize I 𝒞 ≤ bbTreeSize π I 𝒞 := by
  obtain ⟨T, hT, hCnt⟩ := exists_isValidFractionalBBTree_eq_bbTreeSize π hBdd hValid
  exact hCnt ▸ minBBTreeSize_le_of_isValidFractionalBBTree hT

/-- Non-vacuity lower bound: `1 ≤ minBBTreeSize I 𝒞` whenever `I.cutRegion 𝒞` is bounded and `𝒞`
consists of valid cuts (never totalized `sInf ∅ = 0`). -/
theorem one_le_minBBTreeSize {m n : ℕ} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I) :
    1 ≤ minBBTreeSize I 𝒞 := by
  obtain ⟨T₀, hT₀, _⟩ := exists_isValidFractionalBBTree_eq_bbTreeSize (fun _ ↦ none) hBdd hValid
  exact le_csInf ⟨T₀.nodeCount, T₀, hT₀, rfl⟩ fun _ ⟨T, _, hEq⟩ ↦ hEq ▸ T.one_le_nodeCount

/-- Lower-bounding `minBBTreeSize I 𝒞` reduces to lower-bounding `T.nodeCount` for all valid
fractional B&B trees `T`. -/
theorem le_minBBTreeSize_of_forall {m n : ℕ} {I : MILPInstance m n} {𝒞 : Finset (LinearCut n)}
    (hBdd : Bornology.IsBounded (I.cutRegion 𝒞)) (hValid : ∀ cut ∈ 𝒞, cut.IsValidFor I)
    {b : ℕ} (h : ∀ T : BBSearchTree n, IsValidFractionalBBTree I 𝒞 T → b ≤ T.nodeCount) :
    b ≤ minBBTreeSize I 𝒞 := by
  obtain ⟨T₀, hT₀, _⟩ := exists_isValidFractionalBBTree_eq_bbTreeSize (fun _ ↦ none) hBdd hValid
  exact le_csInf ⟨T₀.nodeCount, T₀, hT₀, rfl⟩ fun _ ⟨T, hValidT, hEq⟩ ↦ hEq ▸ h T hValidT

/-- Whenever the root node already admits an integral LP optimum, `minBBTreeSize I 𝒞 = 1`. -/
theorem minBBTreeSize_eq_one_of_root_hasIntegralLPOpt {m n : ℕ} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hRoot : (BBNode.root : BBNode n).hasIntegralLPOpt I 𝒞) :
    minBBTreeSize I 𝒞 = 1 :=
  have hLeaf : IsValidFractionalBBTree I 𝒞 .leaf := Or.inr (Or.inl hRoot)
  le_antisymm (minBBTreeSize_le_of_isValidFractionalBBTree hLeaf)
    (le_csInf ⟨1, .leaf, hLeaf, rfl⟩ fun _ ⟨T, _, hEq⟩ ↦ hEq ▸ T.one_le_nodeCount)

/-- Whenever `I.mipRegion` is nonempty and the root LP value is at most `I.mipOptVal`,
`minBBTreeSize I 𝒞 = 1`. -/
theorem minBBTreeSize_eq_one_of_root_lpVal_le {m n : ℕ} {I : MILPInstance m n}
    {𝒞 : Finset (LinearCut n)} (hMIP : I.mipRegion.Nonempty)
    (hLe : (BBNode.root : BBNode n).lpVal I 𝒞 ≤ ((I.mipOptVal : ℝ) : EReal)) :
    minBBTreeSize I 𝒞 = 1 :=
  have hLeaf : IsValidFractionalBBTree I 𝒞 .leaf := Or.inr (Or.inr ⟨hMIP, hLe⟩)
  le_antisymm (minBBTreeSize_le_of_isValidFractionalBBTree hLeaf)
    (le_csInf ⟨1, .leaf, hLeaf, rfl⟩ fun _ ⟨T, _, hEq⟩ ↦ hEq ▸ T.one_le_nodeCount)

end Papers.arxiv_2601_23249

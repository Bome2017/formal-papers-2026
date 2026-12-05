module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Smith, "The Sandpile Group of a Cone
   Over a Bi-Coconut Tree", arXiv:2602.18621, https://arxiv.org/abs/2602.18621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_18621.GraphsAndPreliminaries
public import Papers.arxiv_2602_18621.SequencesAndGeneratingFunction

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spanning-Tree Numbers of Coconut and Bi-Coconut Cones and the Left Comb Tree

This module formalizes, under standard Lean axioms, the spanning-tree counts for cones and
augmented cones over coconut trees and bi-coconut trees together with the cyclicity and generator
rank of the sandpile group of the cone over the left comb tree (`arXiv:2602.18621v1`).

## Main declarations

* `Papers.arxiv_2602_18621.spanningTreeCount_cone_coconutTree`,
  `Papers.arxiv_2602_18621.card_spanningTree_cone_coconutTree`,
  `Papers.arxiv_2602_18621.det_coneReducedLaplacian_coconutTree`,
  `Papers.arxiv_2602_18621.natCard_sandpileGroup_cone_coconutTree`,
  `Papers.arxiv_2602_18621.spanningTreeCount_conePlus_coconutTree`: exact Fibonacci formulas for
  $\tau(\mathrm{Cone}(\mathrm{CT}(p, s)))$ and $\tau(\mathrm{Cone}^{(+\pi_1)}(\mathrm{CT}(p, s)))$.
* `Papers.arxiv_2602_18621.biCoconutTreeOnePathIsoCoconutTree`,
  `Papers.arxiv_2602_18621.spanningTreeCount_conePlus_biCoconutTree_path_zero`,
  `Papers.arxiv_2602_18621.spanningTreeCount_cone_biCoconutTree`,
  `Papers.arxiv_2602_18621.card_spanningTree_cone_biCoconutTree`,
  `Papers.arxiv_2602_18621.det_coneReducedLaplacian_biCoconutTree`,
  `Papers.arxiv_2602_18621.natCard_coneSandpileGroup_biCoconutTree`,
  `Papers.arxiv_2602_18621.natCard_sandpileGroup_cone_biCoconutTree`: the spanning-tree identity
  $\tau(\mathrm{Cone}(T(p, s_1, s_2))) = t(p, s_1, s_2)$ and its determinant and sandpile-order
  corollaries.
* `Papers.arxiv_2602_18621.coneReducedLaplacian_leftCombTree_spine_zero`,
  `Papers.arxiv_2602_18621.coneReducedLaplacian_leftCombTree_spine_interior`,
  `Papers.arxiv_2602_18621.coneReducedLaplacian_leftCombTree_spine_last`,
  `Papers.arxiv_2602_18621.coneReducedLaplacian_leftCombTree_spine_ne`,
  `Papers.arxiv_2602_18621.coneReducedLaplacian_leftCombTree_spine_leaf`,
  `Papers.arxiv_2602_18621.coneReducedLaplacian_leftCombTree_leaf_spine`,
  `Papers.arxiv_2602_18621.coneReducedLaplacian_leftCombTree_leaf_leaf`,
  `Papers.arxiv_2602_18621.coneReducedLaplacian_leftCombTree_toBlocks₂₂`: explicit entries and
  lower-right block of the reduced Laplacian of $\mathrm{Cone}(T_p)$.
* `Papers.arxiv_2602_18621.odd_adjugate_coneReducedLaplacian_leftCombTree_first`,
  `Papers.arxiv_2602_18621.odd_natAbs_adjugate_coneReducedLaplacian_leftCombTree_first`,
  `Papers.arxiv_2602_18621.natAbs_adjugate_coneReducedLaplacian_leftCombTree_first_last`,
  `Papers.arxiv_2602_18621.adjugateGcd_coneReducedLaplacian_leftCombTree`,
  `Papers.arxiv_2602_18621.isAddCyclic_coneSandpileGroup_leftCombTree`,
  `Papers.arxiv_2602_18621.isAddCyclic_sandpileGroup_cone_leftCombTree`,
  `Papers.arxiv_2602_18621.nontrivial_sandpileGroup_cone_leftCombTree`,
  `Papers.arxiv_2602_18621.sandpileRank_cone_leftCombTree`,
  `Papers.arxiv_2602_18621.comb_tree_theorem`: cofactor coprimality, cyclicity of
  $K(\mathrm{Cone}(T_p))$, and $\mu(\mathrm{Cone}(T_p)) = 1$ with $\ell(T_p) = p$ for $p \ge 2$.
* `Papers.arxiv_2602_18621.spanningTreeCount_cone_coconutTree_one_one`,
  `Papers.arxiv_2602_18621.spanningTreeCount_cone_biCoconutTree_two_one_one`,
  `Papers.arxiv_2602_18621.sandpileRank_cone_leftCombTree_two`,
  `Papers.arxiv_2602_18621.sandpileRank_cone_leftCombTree_three`: concrete benchmark evaluations.

## Source correspondence

* `\label{old-theorem_in_RS}`, `\label{eq:2}` (`main.tex` lines 281–294):
  `spanningTreeCount_cone_coconutTree`, `card_spanningTree_cone_coconutTree`,
  `det_coneReducedLaplacian_coconutTree`, `natCard_sandpileGroup_cone_coconutTree`,
  `spanningTreeCount_conePlus_coconutTree`.
* `\label{spanning-tree-number-theorem}`,
  `\label{induct 2.7-3}` (`main.tex` lines 223–229, 379–866):
  `biCoconutTreeOnePathIsoCoconutTree`, `spanningTreeCount_conePlus_biCoconutTree_path_zero`,
  `spanningTreeCount_cone_biCoconutTree`, `card_spanningTree_cone_biCoconutTree`,
  `det_coneReducedLaplacian_biCoconutTree`, `natCard_coneSandpileGroup_biCoconutTree`,
  `natCard_sandpileGroup_cone_biCoconutTree`.
* `\label{comb-tree-theorem}`, `\label{M'}` (`main.tex` lines 373–375,
  2006–2211):
  `coneReducedLaplacian_leftCombTree_*`,
  `odd_adjugate_coneReducedLaplacian_leftCombTree_first`,
  `odd_natAbs_adjugate_coneReducedLaplacian_leftCombTree_first`,
  `natAbs_adjugate_coneReducedLaplacian_leftCombTree_first_last`,
  `adjugateGcd_coneReducedLaplacian_leftCombTree`,
  `isAddCyclic_coneSandpileGroup_leftCombTree`,
  `isAddCyclic_sandpileGroup_cone_leftCombTree`,
  `nontrivial_sandpileGroup_cone_leftCombTree`,
  `sandpileRank_cone_leftCombTree`, `comb_tree_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18621

open scoped BigOperators Graph Matrix

/-! ### 1. Spanning-Tree Counts for Cones over Coconut Trees -/

private lemma det_add_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (i : ι) :
    (A + Matrix.single i i (1 : ℤ)).det =
      A.det + (A.submatrix (Subtype.val : {x : ι // x ≠ i} → ι)
        (Subtype.val : {x : ι // x ≠ i} → ι)).det := by
  let B : Matrix ι ι ℤ := A + Matrix.single i i 1
  let sub : {x : ι // x ≠ i} → ι := Subtype.val
  have hsub : B.submatrix sub sub = A.submatrix sub sub := by
    ext x y; simp [B, sub, Matrix.single, x.2.symm]
  have hrow : (fun j : {x : ι // x ≠ i} ↦ B i j.1) = fun j ↦ A i j.1 := by
    ext j; simp [B, Matrix.single, j.2.symm]
  have hcol : (fun k : {x : ι // x ≠ i} ↦ B k.1 i) = fun k ↦ A k.1 i := by
    ext k; simp [B, Matrix.single, k.2.symm]
  have hdiag : B i i = A i i + 1 := by simp [B]
  have h1 := Matrix.det_eq_submatrix_ne_mul_sub B i
  have h2 := Matrix.det_eq_submatrix_ne_mul_sub A i
  change B.det = (B.submatrix sub sub).det * B i i -
    (fun j : {x : ι // x ≠ i} ↦ B i j.1) ⬝ᵥ
      ((B.submatrix sub sub).adjugate *ᵥ fun k : {x : ι // x ≠ i} ↦ B k.1 i) at h1
  rw [hsub, hdiag, hrow, hcol] at h1
  linarith [h1, h2]

private def coconutOneNeStartEquiv (s : ℕ) :
    Fin s ≃ {v : CoconutVert 1 s // v ≠ coconutStart s le_rfl} where
  toFun j := ⟨Sum.inr j, Sum.inr_ne_inl⟩
  invFun x := match x with
    | ⟨Sum.inl i, hx⟩ => False.elim (hx (congrArg Sum.inl (Fin.eq_zero i)))
    | ⟨Sum.inr j, _⟩ => j
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨i | j, hx⟩
    · exact False.elim (hx (congrArg Sum.inl (Fin.eq_zero i)))
    · rfl

private lemma det_submatrix_ne_coconutStart_one (s : ℕ) :
    ((coneReducedLaplacian (coconutTree 1 s)).submatrix
      (Subtype.val : {v : CoconutVert 1 s // v ≠ coconutStart s le_rfl} → CoconutVert 1 s)
      (Subtype.val : {v : CoconutVert 1 s // v ≠ coconutStart s le_rfl} → CoconutVert 1 s)).det =
      (2 : ℤ) ^ s := by
  let sub : {v : CoconutVert 1 s // v ≠ coconutStart s le_rfl} → CoconutVert 1 s := Subtype.val
  let e := coconutOneNeStartEquiv s
  have hmat : ((coneReducedLaplacian (coconutTree 1 s)).submatrix sub sub).submatrix e e =
      Matrix.diagonal (fun _ : Fin s ↦ (2 : ℤ)) := by
    ext j₁ j₂
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
    change coneReducedLaplacian (coconutTree 1 s) (Sum.inr j₁) (Sum.inr j₂) = _
    by_cases hj : j₁ = j₂
    · subst hj
      have hdeg : (coconutTree 1 s).degree (Sum.inr j₁) = 1 :=
        (isSimpleLeaf_iff_degree_eq_one _ _).mp (isSimpleLeaf_coconutTree_inr le_rfl j₁)
      rw [coneReducedLaplacian_apply_diag, hdeg, Matrix.diagonal_apply_eq]
      norm_num
    · rw [coneReducedLaplacian_apply_of_ne_of_not_adj _ (Sum.inr_injective.ne hj)
        (coconutTree_adj_inr_inr j₁ j₂), Matrix.diagonal_apply_ne _ hj]
  rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_diagonal]
  simp

private lemma spanningTreeCount_conePlus_coconutTree_one (s : ℕ) :
    (conePlusMultigraph (coconutTree 1 s) (coconutStart s le_rfl)).spanningTreeCount =
      (Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree 1 s))).spanningTreeCount +
        2 ^ s := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [← det_coneReducedLaplacian_add_single, det_add_single_one,
    det_coneReducedLaplacian_eq_card_spanningTree, ← spanningTreeCount_ofSimpleGraph_coneGraph,
    det_submatrix_ne_coconutStart_one]

private lemma spanningTreeCount_cone_coconutTree_one_zero :
    (Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree 1 0))).spanningTreeCount = 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [spanningTreeCount_ofSimpleGraph_coneGraph, ← det_coneReducedLaplacian_eq_card_spanningTree]
  let u₀ : CoconutVert 1 0 := coconutStart 0 le_rfl
  have _ : Unique (CoconutVert 1 0) :=
    { default := u₀
      uniq := fun x ↦ match x with
        | Sum.inl i => congrArg Sum.inl (Fin.eq_zero i)
        | Sum.inr j => Fin.elim0 j }
  rw [Matrix.det_unique, coneReducedLaplacian_apply_diag]
  have hdeg : (coconutTree 1 0).degree default = 0 := by
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro (i | j) hm
    · exact (coconutTree 1 0).loopless.irrefl (Sum.inl i)
        (by simpa [Subsingleton.elim default (Sum.inl i)] using
          ((coconutTree 1 0).mem_neighborFinset _ _).mp hm)
    · exact Fin.elim0 j
  rw [hdeg]
  norm_num

private lemma spanningTreeCount_coconutTree_one_aux (s : ℕ) :
    (1 ≤ s →
      ((Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree 1 s))).spanningTreeCount : ℤ) =
        (2 : ℤ) ^ (s - 1) * ((s : ℤ) + 2)) ∧
    (1 ≤ s →
      ((conePlusMultigraph (coconutTree 1 s) (coconutStart s le_rfl)).spanningTreeCount : ℤ) =
        (2 : ℤ) ^ (s - 1) * ((s : ℤ) + 4)) := by
  induction s with
  | zero => exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  | succ k ih =>
    have hleaf := isSimpleLeaf_coconutTree_inr (p := 1) (s := k + 1) le_rfl ⟨0, Nat.succ_pos k⟩
    have hadj : (coconutTree 1 (k + 1)).Adj (Sum.inr ⟨0, Nat.succ_pos k⟩)
        (coconutStart (k + 1) le_rfl) := by rw [coconutStart_def]; simp
    have hrec := spanningTreeCount_cone_tree_leaf (isTree_coconutTree (k + 1) le_rfl) hleaf hadj
    let iso := coconutTreeInduceNeLeafIso (p := 1) (s := k + 1) (Nat.succ_pos k)
    rw [spanningTreeCount_ofSimpleGraph_coneGraph_congr iso,
      spanningTreeCount_conePlusMultigraph_congr iso,
      coconutTreeInduceNeLeafIso_apply_start le_rfl (Nat.succ_pos k)] at hrec
    change (Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree 1 (k + 1)))).spanningTreeCount =
      (Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree 1 k))).spanningTreeCount +
        (conePlusMultigraph (coconutTree 1 k) (coconutStart k le_rfl)).spanningTreeCount at hrec
    rcases k with _ | m
    · have hc0 := spanningTreeCount_cone_coconutTree_one_zero
      have hp0 := spanningTreeCount_conePlus_coconutTree_one 0
      have hc1 : (Graph.ofSimpleGraph
          (SimpleGraph.coneGraph (coconutTree 1 1))).spanningTreeCount = 3 := by
        rw [hrec, hp0, hc0]; norm_num
      have hp1 : (conePlusMultigraph (coconutTree 1 1)
          (coconutStart 1 le_rfl)).spanningTreeCount = 5 := by
        rw [spanningTreeCount_conePlus_coconutTree_one 1, hc1]; norm_num
      exact ⟨fun _ ↦ by rw [hc1]; norm_num, fun _ ↦ by rw [hp1]; norm_num⟩
    · have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hc_prev := ih.1 hm1
      have hp_prev := ih.2 hm1
      have hc_next : ((Graph.ofSimpleGraph
          (SimpleGraph.coneGraph (coconutTree 1 (m + 1 + 1)))).spanningTreeCount : ℤ) =
          (2 : ℤ) ^ (m + 1) * (((m + 1 + 1 : ℕ) : ℤ) + 2) := by
        rw [hrec]; push_cast; rw [hc_prev, hp_prev]
        simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
      have hp_next : ((conePlusMultigraph (coconutTree 1 (m + 1 + 1))
          (coconutStart (m + 1 + 1) le_rfl)).spanningTreeCount : ℤ) =
          (2 : ℤ) ^ (m + 1) * (((m + 1 + 1 : ℕ) : ℤ) + 4) := by
        rw [spanningTreeCount_conePlus_coconutTree_one (m + 1 + 1)]
        push_cast; rw [hc_next, pow_succ (2 : ℤ) (m + 1)]; push_cast; ring
      exact ⟨fun _ ↦ hc_next, fun _ ↦ hp_next⟩

private lemma spanningTreeCount_coconutTree_both {p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    ((Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree p s))).spanningTreeCount : ℤ) =
      (2 : ℤ) ^ (s - 1) *
        (2 * (Nat.fib (2 * p + 1) : ℤ) + ((s : ℤ) - 2) * (Nat.fib (2 * p - 1) : ℤ)) ∧
    ((conePlusMultigraph (coconutTree p s) (coconutStart s hp)).spanningTreeCount : ℤ) =
      (2 : ℤ) ^ (s - 1) *
        (2 * (Nat.fib (2 * p + 2) : ℤ) + ((s : ℤ) - 2) * (Nat.fib (2 * p) : ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : p ≠ 0)
  rw [show coconutStart s hp = coconutStart s (Nat.succ_pos k) from rfl]
  clear hp
  induction k with
  | zero =>
    obtain ⟨hc, hp'⟩ := spanningTreeCount_coconutTree_one_aux s
    have hf1 : Nat.fib 1 = 1 := rfl; have hf2 : Nat.fib 2 = 1 := rfl
    have hf3 : Nat.fib 3 = 2 := rfl; have hf4 : Nat.fib 4 = 3 := rfl
    refine ⟨?_, ?_⟩
    · rw [hc hs]; simp only [zero_add, mul_one]
      rw [(by decide : 2 + 1 = 3), (by decide : 2 - 1 = 1), hf3, hf1]; push_cast; ring
    · rw [hp' hs]; simp only [zero_add, mul_one]
      rw [(by decide : 2 + 2 = 4), hf4, hf2]; push_cast; ring
  | succ m ih =>
    have hp2 : 2 ≤ m + 1 + 1 := by omega
    obtain ⟨ih_cone, ih_plus⟩ := ih
    have htree := isTree_coconutTree s (Nat.succ_pos (m + 1))
    have hleaf := isSimpleLeaf_coconutStart s hp2
    have hadj := coconutTree_adj_coconutStart s hp2
    let iso := coconutTreeInduceNeStartIso s hp2
    have hcone := spanningTreeCount_cone_tree_leaf htree hleaf hadj
    have hplus := spanningTreeCount_conePlus_tree_leaf htree hleaf hadj
    rw [spanningTreeCount_ofSimpleGraph_coneGraph_congr iso,
      spanningTreeCount_conePlusMultigraph_congr iso,
      coconutTreeInduceNeStartIso_apply_one s hp2] at hcone
    rw [spanningTreeCount_conePlusMultigraph_congr iso,
      coconutTreeInduceNeStartIso_apply_one s hp2] at hplus
    change (Graph.ofSimpleGraph
      (SimpleGraph.coneGraph (coconutTree (m + 1 + 1) s))).spanningTreeCount =
      (Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree (m + 1) s))).spanningTreeCount +
        (conePlusMultigraph (coconutTree (m + 1) s)
          (coconutStart s (Nat.succ_pos m))).spanningTreeCount at hcone
    change (conePlusMultigraph (coconutTree (m + 1 + 1) s)
      (coconutStart s (Nat.succ_pos (m + 1)))).spanningTreeCount =
      (Graph.ofSimpleGraph
        (SimpleGraph.coneGraph (coconutTree (m + 1 + 1) s))).spanningTreeCount +
        (conePlusMultigraph (coconutTree (m + 1) s)
          (coconutStart s (Nat.succ_pos m))).spanningTreeCount at hplus
    have hf_odd1 : Nat.fib (2 * (m + 1 + 1) - 1) =
        Nat.fib (2 * (m + 1) - 1) + Nat.fib (2 * (m + 1)) := by
      have h := @Nat.fib_add_two (2 * (m + 1) - 1)
      rwa [(by omega : 2 * (m + 1) - 1 + 2 = 2 * (m + 1 + 1) - 1),
        (by omega : 2 * (m + 1) - 1 + 1 = 2 * (m + 1))] at h
    have hf_odd2 : Nat.fib (2 * (m + 1 + 1) + 1) =
        Nat.fib (2 * (m + 1) + 1) + Nat.fib (2 * (m + 1) + 2) := by
      have h := @Nat.fib_add_two (2 * (m + 1) + 1)
      rwa [(by omega : 2 * (m + 1) + 1 + 2 = 2 * (m + 1 + 1) + 1),
        (by omega : 2 * (m + 1) + 1 + 1 = 2 * (m + 1) + 2)] at h
    have hcone_val : ((Graph.ofSimpleGraph
        (SimpleGraph.coneGraph (coconutTree (m + 1 + 1) s))).spanningTreeCount : ℤ) =
        (2 : ℤ) ^ (s - 1) *
          (2 * (Nat.fib (2 * (m + 1 + 1) + 1) : ℤ) +
            ((s : ℤ) - 2) * (Nat.fib (2 * (m + 1 + 1) - 1) : ℤ)) := by
      rw [hcone]
      push_cast
      rw [ih_cone, ih_plus, hf_odd2, hf_odd1]
      push_cast
      ring
    have hf_even1 : Nat.fib (2 * (m + 1 + 1)) =
        Nat.fib (2 * (m + 1)) + Nat.fib (2 * (m + 1 + 1) - 1) := by
      have h := @Nat.fib_add_two (2 * (m + 1))
      rwa [(by omega : 2 * (m + 1) + 2 = 2 * (m + 1 + 1)),
        (by omega : 2 * (m + 1) + 1 = 2 * (m + 1 + 1) - 1)] at h
    have hf_even2 : Nat.fib (2 * (m + 1 + 1) + 2) =
        Nat.fib (2 * (m + 1) + 2) + Nat.fib (2 * (m + 1 + 1) + 1) := by
      have h := @Nat.fib_add_two (2 * (m + 1) + 2)
      rwa [(by omega : 2 * (m + 1) + 2 + 2 = 2 * (m + 1 + 1) + 2),
        (by omega : 2 * (m + 1) + 2 + 1 = 2 * (m + 1 + 1) + 1)] at h
    have hplus_val : ((conePlusMultigraph (coconutTree (m + 1 + 1) s)
        (coconutStart s (Nat.succ_pos (m + 1)))).spanningTreeCount : ℤ) =
        (2 : ℤ) ^ (s - 1) *
          (2 * (Nat.fib (2 * (m + 1 + 1) + 2) : ℤ) +
            ((s : ℤ) - 2) * (Nat.fib (2 * (m + 1 + 1)) : ℤ)) := by
      rw [hplus]
      push_cast
      rw [hcone_val, ih_plus, hf_even2, hf_even1]
      push_cast
      ring
    exact ⟨hcone_val, hplus_val⟩

/-- Spanning-tree count formula for the cone over the coconut tree $\mathrm{CT}(p, s)$ when
$1 \le p$ and $1 \le s$:
$\tau(\mathrm{Cone}(\mathrm{CT}(p, s))) = 2^{s-1}(2 F_{2p+1} + (s - 2) F_{2p-1})$. -/
theorem spanningTreeCount_cone_coconutTree {p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    ((Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree p s))).spanningTreeCount : ℤ) =
      (2 : ℤ) ^ (s - 1) *
        (2 * (Nat.fib (2 * p + 1) : ℤ) + ((s : ℤ) - 2) * (Nat.fib (2 * p - 1) : ℤ)) :=
  (spanningTreeCount_coconutTree_both hp hs).1

/-- Cardinality of `SimpleGraph.SpanningTree` for `SimpleGraph.coneGraph (coconutTree p s)` when
$1 \le p$ and $1 \le s$. -/
theorem card_spanningTree_cone_coconutTree {p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    (Fintype.card (SimpleGraph.coneGraph (coconutTree p s)).SpanningTree : ℤ) =
      (2 : ℤ) ^ (s - 1) *
        (2 * (Nat.fib (2 * p + 1) : ℤ) + ((s : ℤ) - 2) * (Nat.fib (2 * p - 1) : ℤ)) := by
  rw [← spanningTreeCount_ofSimpleGraph_coneGraph, spanningTreeCount_cone_coconutTree hp hs]

/-- Reduced-Laplacian determinant formula for `coconutTree p s` when $1 \le p$ and $1 \le s$. -/
theorem det_coneReducedLaplacian_coconutTree {p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    (coneReducedLaplacian (coconutTree p s)).det =
      (2 : ℤ) ^ (s - 1) *
        (2 * (Nat.fib (2 * p + 1) : ℤ) + ((s : ℤ) - 2) * (Nat.fib (2 * p - 1) : ℤ)) := by
  rw [det_coneReducedLaplacian_eq_card_spanningTree, card_spanningTree_cone_coconutTree hp hs]

/-- Order of the sandpile group `sandpileGroup (SimpleGraph.coneGraph (coconutTree p s))` when
$1 \le p$ and $1 \le s$. -/
theorem natCard_sandpileGroup_cone_coconutTree {p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    (Nat.card (sandpileGroup (SimpleGraph.coneGraph (coconutTree p s))) : ℤ) =
      (2 : ℤ) ^ (s - 1) *
        (2 * (Nat.fib (2 * p + 1) : ℤ) + ((s : ℤ) - 2) * (Nat.fib (2 * p - 1) : ℤ)) := by
  rw [natCard_sandpileGroup_coneGraph, spanningTreeCount_cone_coconutTree hp hs]

/-- Spanning-tree count formula for the augmented cone multigraph
$\mathrm{Cone}^{(+\pi_1)}(\mathrm{CT}(p, s))$ when $1 \le p$ and $1 \le s$:
$\tau(\mathrm{Cone}^{(+\pi_1)}(\mathrm{CT}(p, s))) = 2^{s-1}(2 F_{2p+2} + (s - 2) F_{2p})$. -/
theorem spanningTreeCount_conePlus_coconutTree {p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    ((conePlusMultigraph (coconutTree p s) (coconutStart s hp)).spanningTreeCount : ℤ) =
      (2 : ℤ) ^ (s - 1) *
        (2 * (Nat.fib (2 * p + 2) : ℤ) + ((s : ℤ) - 2) * (Nat.fib (2 * p) : ℤ)) :=
  (spanningTreeCount_coconutTree_both hp hs).2

/-! ### 2. Spanning-Tree Number of the Cone over a Bi-Coconut Tree -/

/-- At path length `1`, the bi-coconut tree $T(1, s_1, s_2)$ is isomorphic to the coconut tree
$\mathrm{CT}(1, s_1 + s_2)$ by coalescing the two leaf stars attached to the single path vertex. -/
def biCoconutTreeOnePathIsoCoconutTree (s₁ s₂ : ℕ) :
    biCoconutTree 1 s₁ s₂ ≃g coconutTree 1 (s₁ + s₂) where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv
  map_rel_iff' := by
    rintro (i | (j | k)) (i' | (j' | k'))
    · change (coconutTree 1 (s₁ + s₂)).Adj (Sum.inl i) (Sum.inl i') ↔
        (biCoconutTree 1 s₁ s₂).Adj (biCoconutPath i) (biCoconutPath i')
      simp
    · have hi := i.2
      change (coconutTree 1 (s₁ + s₂)).Adj (Sum.inl i) (Sum.inr _) ↔
        (biCoconutTree 1 s₁ s₂).Adj (biCoconutPath i) (biCoconutLeftLeaf j')
      simp
    · have hi := i.2
      change (coconutTree 1 (s₁ + s₂)).Adj (Sum.inl i) (Sum.inr _) ↔
        (biCoconutTree 1 s₁ s₂).Adj (biCoconutPath i) (biCoconutRightLeaf k')
      simp
    · have hi' := i'.2
      change (coconutTree 1 (s₁ + s₂)).Adj (Sum.inr _) (Sum.inl i') ↔
        (biCoconutTree 1 s₁ s₂).Adj (biCoconutLeftLeaf j) (biCoconutPath i')
      simp
    · exact iff_of_false (coconutTree_adj_inr_inr _ _)
        (biCoconutTree_adj_inr_inr (Sum.inl j) (Sum.inl j'))
    · exact iff_of_false (coconutTree_adj_inr_inr _ _)
        (biCoconutTree_adj_inr_inr (Sum.inl j) (Sum.inr k'))
    · have hi' := i'.2
      change (coconutTree 1 (s₁ + s₂)).Adj (Sum.inr _) (Sum.inl i') ↔
        (biCoconutTree 1 s₁ s₂).Adj (biCoconutRightLeaf k) (biCoconutPath i')
      simp
    · exact iff_of_false (coconutTree_adj_inr_inr _ _)
        (biCoconutTree_adj_inr_inr (Sum.inr k) (Sum.inl j'))
    · exact iff_of_false (coconutTree_adj_inr_inr _ _)
        (biCoconutTree_adj_inr_inr (Sum.inr k) (Sum.inr k'))

private def biCoconutRightFun {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p) :
    CoconutVert (p - 1) s₂ → BiCoconutVert p s₁ s₂
  | Sum.inl i => biCoconutPath ⟨i.1 + 1, by omega⟩
  | Sum.inr r => biCoconutRightLeaf r

private def biCoconutRightEmb {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p) :
    CoconutVert (p - 1) s₂ ↪ BiCoconutVert p s₁ s₂ where
  toFun := biCoconutRightFun s₁ s₂ hp
  inj' u v h := by
    rcases u with ⟨i₁, hi₁⟩ | r₁ <;> rcases v with ⟨i₂, hi₂⟩ | r₂
    · exact congrArg Sum.inl (Fin.ext (by have := Fin.mk.inj (Sum.inl.inj h); omega))
    · nomatch h
    · nomatch h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))

private def biCoconutNePathZeroEquiv {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p) :
    Fin s₁ ⊕ CoconutVert (p - 1) s₂ ≃
      {v : BiCoconutVert p s₁ s₂ // v ≠ biCoconutPath ⟨0, by omega⟩} where
  toFun
    | Sum.inl j => ⟨biCoconutLeftLeaf j, Sum.inr_ne_inl⟩
    | Sum.inr u => ⟨biCoconutRightEmb s₁ s₂ hp u, by
        rcases u with ⟨i, hi⟩ | r
        · intro h; have := Fin.mk.inj (Sum.inl.inj h); omega
        · exact Sum.inr_ne_inl⟩
  invFun x := match x with
    | ⟨Sum.inl ⟨i, hi⟩, hx⟩ =>
      have hi0 : i ≠ 0 := fun h0 ↦ hx (by subst h0; rfl)
      Sum.inr (Sum.inl ⟨i - 1, by omega⟩)
    | ⟨Sum.inr (Sum.inl j), _⟩ => Sum.inl j
    | ⟨Sum.inr (Sum.inr r), _⟩ => Sum.inr (Sum.inr r)
  left_inv x := by
    rcases x with j | (⟨i, hi⟩ | r)
    · rfl
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp [biCoconutRightEmb, biCoconutRightFun]))
    · rfl
  right_inv x := by
    rcases x with ⟨⟨i, hi⟩ | (j | r), hx⟩
    · have hi0 : i ≠ 0 := fun h0 ↦ hx (by subst h0; rfl)
      exact Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    · rfl
    · rfl

private lemma biCoconutRightEmb_adj_iff {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p)
    (u v : CoconutVert (p - 1) s₂) :
    (biCoconutTree p s₁ s₂).Adj (biCoconutRightEmb s₁ s₂ hp u)
      (biCoconutRightEmb s₁ s₂ hp v) ↔ (coconutTree (p - 1) s₂).Adj u v := by
  rcases u with ⟨i₁, hi₁⟩ | r₁ <;> rcases v with ⟨i₂, hi₂⟩ | r₂
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath _) (biCoconutPath _) ↔ _
    simp
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath _) (biCoconutRightLeaf r₂) ↔ _
    simp; omega
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutRightLeaf r₁) (biCoconutPath _) ↔ _
    simp; omega
  · exact iff_of_false (biCoconutTree_adj_inr_inr (Sum.inr r₁) (Sum.inr r₂))
      (coconutTree_adj_inr_inr r₁ r₂)

private lemma biCoconutRightEmb_not_adj_leftLeaf {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p)
    (u : CoconutVert (p - 1) s₂) (j : Fin s₁) :
    ¬ (biCoconutTree p s₁ s₂).Adj (biCoconutRightEmb s₁ s₂ hp u) (biCoconutLeftLeaf j) := by
  rcases u with ⟨i, hi⟩ | r
  · change ¬ (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨i + 1, _⟩) (biCoconutLeftLeaf j)
    simp
  · exact biCoconutTree_adj_inr_inr (Sum.inr r) (Sum.inl j)

private lemma biCoconutRightEmb_adj_path_zero_iff {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p)
    (u : CoconutVert (p - 1) s₂) :
    (biCoconutTree p s₁ s₂).Adj (biCoconutRightEmb s₁ s₂ hp u)
      (biCoconutPath ⟨0, by omega⟩) ↔ u = coconutStart s₂ (by omega) := by
  rcases u with ⟨i, hi⟩ | r
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutPath ⟨i + 1, _⟩) (biCoconutPath ⟨0, _⟩) ↔ _
    rw [coconutStart_def]; simp [Fin.ext_iff]
  · change (biCoconutTree p s₁ s₂).Adj (biCoconutRightLeaf r) (biCoconutPath ⟨0, _⟩) ↔ _
    rw [coconutStart_def]; simp; omega

private lemma biCoconutRightEmb_degree {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p)
    (u : CoconutVert (p - 1) s₂) :
    (biCoconutTree p s₁ s₂).degree (biCoconutRightEmb s₁ s₂ hp u) =
      (coconutTree (p - 1) s₂).degree u +
        if u = coconutStart s₂ (by omega) then 1 else 0 := by
  let G₁ := coconutTree (p - 1) s₂
  let G₂ := biCoconutTree p s₁ s₂
  let f := biCoconutRightEmb s₁ s₂ hp
  let π₁ : BiCoconutVert p s₁ s₂ := biCoconutPath ⟨0, by omega⟩
  have hnotMem : π₁ ∉ (G₁.neighborFinset u).map f := by
    simp only [Finset.mem_map, not_exists, not_and]
    rintro (⟨i, hi⟩ | r) _ h
    · have := Fin.mk.inj (Sum.inl.inj h); omega
    · nomatch h
  have hmem_iff : ∀ z : BiCoconutVert p s₁ s₂,
      z ∈ G₂.neighborFinset (f u) ↔
        (z = π₁ ∧ u = coconutStart s₂ (by omega)) ∨ z ∈ (G₁.neighborFinset u).map f := by
    intro z
    rw [G₂.mem_neighborFinset, Finset.mem_map]
    rcases z with ⟨i, hi⟩ | (j | r)
    · by_cases hi0 : i = 0
      · have hzπ : (Sum.inl ⟨i, hi⟩ : BiCoconutVert p s₁ s₂) = π₁ :=
          congrArg Sum.inl (Fin.ext hi0)
        rw [hzπ, biCoconutRightEmb_adj_path_zero_iff]
        refine ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ ?_⟩
        rcases h with ⟨_, hu⟩ | ⟨w, hw, hfw⟩
        · exact hu
        · exact False.elim (hnotMem (Finset.mem_map.mpr ⟨w, hw, hfw⟩))
      · have hneπ : (Sum.inl ⟨i, hi⟩ : BiCoconutVert p s₁ s₂) ≠ π₁ :=
          fun h ↦ hi0 (Fin.mk.inj (Sum.inl.inj h))
        let w₀ : CoconutVert (p - 1) s₂ := Sum.inl ⟨i - 1, by omega⟩
        have hz_eq : (Sum.inl ⟨i, hi⟩ : BiCoconutVert p s₁ s₂) = f w₀ :=
          congrArg Sum.inl (Fin.ext (by dsimp [f, biCoconutRightEmb, biCoconutRightFun, w₀]; omega))
        have hfw_ne : f w₀ ≠ π₁ := hz_eq ▸ hneπ
        rw [hz_eq, biCoconutRightEmb_adj_iff]
        simp only [hfw_ne, false_and, false_or]
        exact ⟨fun h ↦ ⟨w₀, (G₁.mem_neighborFinset u w₀).mpr h, rfl⟩,
          by rintro ⟨w, hw, hfw⟩; rw [← f.injective hfw]; exact (G₁.mem_neighborFinset u w).mp hw⟩
    · refine iff_of_false (biCoconutRightEmb_not_adj_leftLeaf s₁ s₂ hp u j) ?_
      rintro (⟨hπ, _⟩ | ⟨⟨_, _⟩ | _, _, hfw⟩) <;> [nomatch hπ; nomatch hfw; nomatch hfw]
    · let w₀ : CoconutVert (p - 1) s₂ := Sum.inr r
      have hz_eq : (Sum.inr (Sum.inr r) : BiCoconutVert p s₁ s₂) = f w₀ := rfl
      have hfw_ne : f w₀ ≠ π₁ := Sum.inr_ne_inl
      rw [hz_eq, biCoconutRightEmb_adj_iff]
      simp only [hfw_ne, false_and, false_or]
      exact ⟨fun h ↦ ⟨w₀, (G₁.mem_neighborFinset u w₀).mpr h, rfl⟩,
        by rintro ⟨w, hw, hfw⟩; rw [← f.injective hfw]; exact (G₁.mem_neighborFinset u w).mp hw⟩
  by_cases hu : u = coconutStart s₂ (by omega)
  · have hfin : G₂.neighborFinset (f u) = insert π₁ ((G₁.neighborFinset u).map f) := by
      ext z; simp [hmem_iff z, hu]
    rw [SimpleGraph.degree, hfin, Finset.card_insert_of_notMem hnotMem, Finset.card_map,
      SimpleGraph.degree]
    simp only [hu, ↓reduceIte]; rfl
  · have hfin : G₂.neighborFinset (f u) = (G₁.neighborFinset u).map f := by
      ext z; simp [hmem_iff z, hu]
    rw [SimpleGraph.degree, hfin, Finset.card_map, SimpleGraph.degree]
    simp only [hu, ↓reduceIte, add_zero]; rfl

private lemma det_submatrix_ne_biCoconutPath_zero {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p) :
    ((coneReducedLaplacian (biCoconutTree p s₁ s₂)).submatrix
      (Subtype.val :
        {v : BiCoconutVert p s₁ s₂ // v ≠ biCoconutPath ⟨0, by omega⟩} → BiCoconutVert p s₁ s₂)
      (Subtype.val :
        {v : BiCoconutVert p s₁ s₂ // v ≠ biCoconutPath ⟨0, by omega⟩} →
          BiCoconutVert p s₁ s₂)).det =
      (2 : ℤ) ^ s₁ *
        ((conePlusMultigraph (coconutTree (p - 1) s₂)
          (coconutStart s₂ (by omega))).spanningTreeCount : ℤ) := by
  let sub :
      {v : BiCoconutVert p s₁ s₂ // v ≠ biCoconutPath ⟨0, by omega⟩} → BiCoconutVert p s₁ s₂ :=
    Subtype.val
  let e := biCoconutNePathZeroEquiv s₁ s₂ hp
  have hblocks : ((coneReducedLaplacian (biCoconutTree p s₁ s₂)).submatrix sub sub).submatrix e e =
      Matrix.fromBlocks (Matrix.diagonal fun _ : Fin s₁ ↦ (2 : ℤ)) 0 0
        (coneReducedLaplacian (coconutTree (p - 1) s₂) +
          Matrix.single (coconutStart s₂ (by omega)) (coconutStart s₂ (by omega)) 1) := by
    ext (j₁ | u₁) (j₂ | u₂)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      change coneReducedLaplacian (biCoconutTree p s₁ s₂)
        (biCoconutLeftLeaf j₁) (biCoconutLeftLeaf j₂) = _
      by_cases hj : j₁ = j₂
      · subst hj
        have hdeg : (biCoconutTree p s₁ s₂).degree (biCoconutLeftLeaf j₁) = 1 :=
          (isSimpleLeaf_iff_degree_eq_one _ _).mp
            (isSimpleLeaf_biCoconutLeftLeaf (by omega) j₁)
        rw [coneReducedLaplacian_apply_diag, hdeg, Matrix.diagonal_apply_eq]
        norm_num
      · have hne : (biCoconutLeftLeaf j₁ : BiCoconutVert p s₁ s₂) ≠ biCoconutLeftLeaf j₂ :=
          fun h ↦ hj (Sum.inl.inj (Sum.inr.inj h))
        rw [coneReducedLaplacian_apply_of_ne_of_not_adj _ hne
          (biCoconutTree_adj_inr_inr (Sum.inl j₁) (Sum.inl j₂)), Matrix.diagonal_apply_ne _ hj]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      change coneReducedLaplacian (biCoconutTree p s₁ s₂)
        (biCoconutLeftLeaf j₁) (biCoconutRightEmb s₁ s₂ hp u₂) = 0
      have hne : (biCoconutLeftLeaf j₁ : BiCoconutVert p s₁ s₂) ≠
          biCoconutRightEmb s₁ s₂ hp u₂ := by
        rcases u₂ with ⟨_, _⟩ | _ <;> intro h <;> nomatch h
      exact coneReducedLaplacian_apply_of_ne_of_not_adj _ hne fun hadj ↦
        biCoconutRightEmb_not_adj_leftLeaf s₁ s₂ hp u₂ j₁ hadj.symm
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      change coneReducedLaplacian (biCoconutTree p s₁ s₂)
        (biCoconutRightEmb s₁ s₂ hp u₁) (biCoconutLeftLeaf j₂) = 0
      have hne : biCoconutRightEmb s₁ s₂ hp u₁ ≠ biCoconutLeftLeaf j₂ := by
        rcases u₁ with ⟨_, _⟩ | _ <;> intro h <;> nomatch h
      exact coneReducedLaplacian_apply_of_ne_of_not_adj _ hne
        (biCoconutRightEmb_not_adj_leftLeaf s₁ s₂ hp u₁ j₂)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply]
      change coneReducedLaplacian (biCoconutTree p s₁ s₂)
        (biCoconutRightEmb s₁ s₂ hp u₁) (biCoconutRightEmb s₁ s₂ hp u₂) = _
      by_cases hu : u₁ = u₂
      · subst hu
        rw [coneReducedLaplacian_apply_diag, coneReducedLaplacian_apply_diag,
          biCoconutRightEmb_degree]
        split_ifs with hc
        · rw [hc, Matrix.single_apply_same]; push_cast; ring
        · have hs0 : (Matrix.single (coconutStart s₂ (by omega))
              (coconutStart s₂ (by omega)) (1 : ℤ)) u₁ u₁ = 0 := by
            simp [Matrix.single, Ne.symm hc]
          rw [hs0]; push_cast; ring
      · have hs0 : (Matrix.single (coconutStart s₂ (by omega))
            (coconutStart s₂ (by omega)) (1 : ℤ)) u₁ u₂ = 0 := by
          simp only [Matrix.single, Matrix.of_apply]
          exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hu
        rw [hs0, add_zero]
        have hf_ne : biCoconutRightEmb s₁ s₂ hp u₁ ≠ biCoconutRightEmb s₁ s₂ hp u₂ :=
          (biCoconutRightEmb s₁ s₂ hp).injective.ne hu
        by_cases hadj : (coconutTree (p - 1) s₂).Adj u₁ u₂
        · rw [coneReducedLaplacian_apply_of_adj _
              ((biCoconutRightEmb_adj_iff s₁ s₂ hp u₁ u₂).mpr hadj),
            coneReducedLaplacian_apply_of_adj _ hadj]
        · rw [coneReducedLaplacian_apply_of_ne_of_not_adj _ hf_ne
              (mt (biCoconutRightEmb_adj_iff s₁ s₂ hp u₁ u₂).mp hadj),
            coneReducedLaplacian_apply_of_ne_of_not_adj _ hu hadj]
  rw [← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal, det_coneReducedLaplacian_add_single]
  simp

/-- Spanning-tree recurrence for the augmented cone $\mathrm{Cone}^{(+\pi_1)}(T(p, s_1, s_2))$ when
$2 \le p$: deleting and contracting the parallel apex edge at $\pi_1$ decomposes its spanning-tree
count into $\tau(\mathrm{Cone}(T(p, s_1, s_2))) +
2^{s_1} \tau(\mathrm{Cone}^{(+\pi_1)}(\mathrm{CT}(p - 1, s_2)))$. -/
theorem spanningTreeCount_conePlus_biCoconutTree_path_zero {p : ℕ} (s₁ s₂ : ℕ) (hp : 2 ≤ p) :
    (conePlusMultigraph (biCoconutTree p s₁ s₂)
      (biCoconutPath ⟨0, by omega⟩)).spanningTreeCount =
      (Graph.ofSimpleGraph (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂))).spanningTreeCount +
        2 ^ s₁ *
          (conePlusMultigraph (coconutTree (p - 1) s₂)
            (coconutStart s₂ (by omega))).spanningTreeCount := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [← det_coneReducedLaplacian_add_single, det_add_single_one,
    det_coneReducedLaplacian_eq_card_spanningTree, ← spanningTreeCount_ofSimpleGraph_coneGraph,
    det_submatrix_ne_biCoconutPath_zero s₁ s₂ hp]

/-- Spanning-tree count formula for the cone over the bi-coconut tree $T(p, s_1, s_2)$ when
$1 \le p$, $1 \le s_1$, and $1 \le s_2$:
$\tau(\mathrm{Cone}(T(p, s_1, s_2))) = t(p, s_1, s_2)$. -/
theorem spanningTreeCount_cone_biCoconutTree {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) :
    (Graph.ofSimpleGraph (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂))).spanningTreeCount =
      tCount p s₁ s₂ := by
  apply Nat.cast_injective (R := ℤ)
  by_cases hp1 : p = 1
  · subst hp1
    rw [spanningTreeCount_ofSimpleGraph_coneGraph_congr (biCoconutTreeOnePathIsoCoconutTree s₁ s₂),
      spanningTreeCount_cone_coconutTree le_rfl (by omega : 1 ≤ s₁ + s₂),
      tCount_int_of_one_le le_rfl s₁ hs₂]
    have hf3 : Nat.fib 3 = 2 := rfl
    have hf1 : Nat.fib 1 = 1 := rfl
    rw [(by decide : 2 * 1 + 1 = 3), (by decide : 2 * 1 - 1 = 1), hf3, hf1,
      (by omega : 2 * ((1 : ℕ) : ℤ) - 3 = -1), (by omega : 2 * ((1 : ℕ) : ℤ) - 4 = -2),
      bSeq_neg_one_of_one_le hs₁, bSeq_neg_two]
    have hpow0 : (2 : ℤ) ^ s₁ = (2 : ℤ) ^ (s₁ - 1) * 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : s₁ ≠ 0)
      rw [Nat.add_sub_cancel, pow_succ]
    have hpow_sum : (2 : ℤ) ^ (s₂ - 1) * (2 : ℤ) ^ (s₁ - 1) * 2 = (2 : ℤ) ^ (s₁ + s₂ - 1) := by
      rw [mul_assoc, ← pow_succ, ← pow_add]
      congr 1; omega
    rw [hpow0]
    push_cast
    linear_combination ((s₁ : ℤ) + (s₂ : ℤ) + 2) * hpow_sum.symm
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : s₁ ≠ 0)
    clear hs₁
    induction k with
    | zero =>
      rw [spanningTreeCount_ofSimpleGraph_coneGraph_congr (biCoconutTreeOneIsoCoconutTree s₂ hp),
        spanningTreeCount_cone_coconutTree (by omega : 1 ≤ p + 1) hs₂, tCount_one_left hp hs₂]
      have hf : Nat.fib (2 * (p + 1) + 1) = Nat.fib (2 * p + 1) + Nat.fib (2 * p + 2) := by
        simpa [(by omega : 2 * p + 1 + 2 = 2 * (p + 1) + 1),
          (by omega : 2 * p + 1 + 1 = 2 * p + 2)] using @Nat.fib_add_two (2 * p + 1)
      rw [(by omega : 2 * (p + 1) - 1 = 2 * p + 1), hf]
      push_cast; ring
    | succ m ih =>
      have htree := isTree_biCoconutTree (m + 1 + 1) s₂ hp
      have hleaf := isSimpleLeaf_biCoconutLeftLeaf (p := p) (s₁ := m + 1 + 1) (s₂ := s₂) hp
        ⟨0, Nat.succ_pos (m + 1)⟩
      have hadj := biCoconutTree_adj_leftLeaf_zero (p := p) (s₁ := m + 1 + 1) (s₂ := s₂) hp
        ⟨0, Nat.succ_pos (m + 1)⟩
      have hrec := spanningTreeCount_cone_tree_leaf htree hleaf hadj
      let iso := biCoconutTreeInduceNeLeftLeafIso s₂ hp (Nat.succ_pos (m + 1))
      rw [spanningTreeCount_ofSimpleGraph_coneGraph_congr iso,
        spanningTreeCount_conePlusMultigraph_congr iso,
        biCoconutTreeInduceNeLeftLeafIso_apply_path_zero] at hrec
      change (Graph.ofSimpleGraph
        (SimpleGraph.coneGraph (biCoconutTree p (m + 1 + 1) s₂))).spanningTreeCount =
        (Graph.ofSimpleGraph
          (SimpleGraph.coneGraph (biCoconutTree p (m + 1) s₂))).spanningTreeCount +
          (conePlusMultigraph (biCoconutTree p (m + 1) s₂)
            (biCoconutPath ⟨0, by omega⟩)).spanningTreeCount at hrec
      rw [hrec, spanningTreeCount_conePlus_biCoconutTree_path_zero (m + 1) s₂ hp2]
      push_cast
      rw [ih, spanningTreeCount_conePlus_coconutTree (by omega : 1 ≤ p - 1) hs₂,
        tCount_step_s₁ hp (by omega : 1 ≤ m + 1 + 1) hs₂, Nat.add_sub_cancel,
        (by omega : 2 * (p - 1) + 2 = 2 * p), (by omega : 2 * (p - 1) = 2 * p - 2)]
      have hpow : (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (s₂ - 1) =
          (2 : ℤ) ^ (m + 1 + 1 + s₂ - 2) := by
        rw [← pow_add]; congr 1; omega
      linear_combination
        (2 * (Nat.fib (2 * p) : ℤ) + ((s₂ : ℤ) - 2) * (Nat.fib (2 * p - 2) : ℤ)) * hpow

/-- Cardinality of `SimpleGraph.SpanningTree` for `SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)`
equals `tCount p s₁ s₂` when $1 \le p$, $1 \le s_1$, and $1 \le s_2$. -/
theorem card_spanningTree_cone_biCoconutTree {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) :
    Fintype.card (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂)).SpanningTree = tCount p s₁ s₂ := by
  rw [← spanningTreeCount_ofSimpleGraph_coneGraph, spanningTreeCount_cone_biCoconutTree hp hs₁ hs₂]

/-- Reduced-Laplacian determinant formula for `biCoconutTree p s₁ s₂` when $1 \le p$, $1 \le s_1$,
and $1 \le s_2$. -/
theorem det_coneReducedLaplacian_biCoconutTree {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) :
    (coneReducedLaplacian (biCoconutTree p s₁ s₂)).det = (tCount p s₁ s₂ : ℤ) := by
  rw [det_coneReducedLaplacian_eq_card_spanningTree,
    card_spanningTree_cone_biCoconutTree hp hs₁ hs₂]

/-- Order of the rooted sandpile presentation `coneSandpileGroup (biCoconutTree p s₁ s₂)` equals
`tCount p s₁ s₂` when $1 \le p$, $1 \le s_1$, and $1 \le s_2$. -/
theorem natCard_coneSandpileGroup_biCoconutTree {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) :
    Nat.card (coneSandpileGroup (biCoconutTree p s₁ s₂)) = tCount p s₁ s₂ := by
  rw [natCard_coneSandpileGroup_eq_det, det_coneReducedLaplacian_biCoconutTree hp hs₁ hs₂,
    Int.natAbs_natCast]

/-- Order of the sandpile group `sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂))`
equals `tCount p s₁ s₂` when $1 \le p$, $1 \le s_1$, and $1 \le s_2$. -/
theorem natCard_sandpileGroup_cone_biCoconutTree {p s₁ s₂ : ℕ} (hp : 1 ≤ p) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) :
    Nat.card (sandpileGroup (SimpleGraph.coneGraph (biCoconutTree p s₁ s₂))) = tCount p s₁ s₂ := by
  rw [natCard_sandpileGroup_coneGraph, spanningTreeCount_cone_biCoconutTree hp hs₁ hs₂]

/-! ### 3. Reduced Laplacian and Cyclic Sandpile Group of the Cone over the Left Comb Tree -/

/-- Entry `(π₁, π₁)` of `coneReducedLaplacian (leftCombTree p)` equals `2` for $2 \le p$. -/
theorem coneReducedLaplacian_leftCombTree_spine_zero {p : ℕ} (hp : 2 ≤ p) :
    coneReducedLaplacian (leftCombTree p)
      (leftCombSpine ⟨0, by omega⟩) (leftCombSpine ⟨0, by omega⟩) = 2 := by
  rw [coneReducedLaplacian_apply_diag, degree_leftCombSpine_zero hp]
  norm_num

/-- Diagonal entry of `coneReducedLaplacian (leftCombTree p)` at an interior spine vertex
($0 < i < p - 1$) equals `4`. -/
theorem coneReducedLaplacian_leftCombTree_spine_interior {p : ℕ} (i : Fin p) (hi₀ : 0 < (i : ℕ))
    (hi₁ : (i : ℕ) < p - 1) :
    coneReducedLaplacian (leftCombTree p) (leftCombSpine i) (leftCombSpine i) = 4 := by
  rw [coneReducedLaplacian_apply_diag, degree_leftCombSpine_interior i hi₀ hi₁]
  norm_num

/-- Entry `(π_p, π_p)` of `coneReducedLaplacian (leftCombTree p)` equals `3` for $2 \le p$. -/
theorem coneReducedLaplacian_leftCombTree_spine_last {p : ℕ} (hp : 2 ≤ p) :
    coneReducedLaplacian (leftCombTree p)
      (leftCombSpine ⟨p - 1, by omega⟩) (leftCombSpine ⟨p - 1, by omega⟩) = 3 := by
  rw [coneReducedLaplacian_apply_diag, degree_leftCombSpine_last hp]
  norm_num

/-- Off-diagonal spine–spine entry of `coneReducedLaplacian (leftCombTree p)`. -/
theorem coneReducedLaplacian_leftCombTree_spine_ne {p : ℕ} {i i' : Fin p} (hne : i ≠ i') :
    coneReducedLaplacian (leftCombTree p) (leftCombSpine i) (leftCombSpine i') =
      if (i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i then -1 else 0 := by
  split_ifs with hadj
  · exact coneReducedLaplacian_apply_of_adj _ ((leftCombTree_adj_spine_spine i i').mpr hadj)
  · exact coneReducedLaplacian_apply_of_ne_of_not_adj _ (fun h ↦ hne (Sum.inl.inj h))
      (mt (leftCombTree_adj_spine_spine i i').mp hadj)

/-- Spine–leaf entry of `coneReducedLaplacian (leftCombTree p)`. -/
theorem coneReducedLaplacian_leftCombTree_spine_leaf {p : ℕ} (i : Fin p) (j : Fin (p - 1)) :
    coneReducedLaplacian (leftCombTree p) (leftCombSpine i) (leftCombLeaf j) =
      if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by
  split_ifs with hadj
  · exact coneReducedLaplacian_apply_of_adj _ ((leftCombTree_adj_spine_leaf i j).mpr hadj)
  · exact coneReducedLaplacian_apply_of_ne_of_not_adj _ Sum.inl_ne_inr
      (mt (leftCombTree_adj_spine_leaf i j).mp hadj)

/-- Leaf–spine entry of `coneReducedLaplacian (leftCombTree p)`. -/
theorem coneReducedLaplacian_leftCombTree_leaf_spine {p : ℕ} (j : Fin (p - 1)) (i : Fin p) :
    coneReducedLaplacian (leftCombTree p) (leftCombLeaf j) (leftCombSpine i) =
      if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := by
  split_ifs with hadj
  · exact coneReducedLaplacian_apply_of_adj _ ((leftCombTree_adj_leaf_spine j i).mpr hadj)
  · exact coneReducedLaplacian_apply_of_ne_of_not_adj _ Sum.inr_ne_inl
      (mt (leftCombTree_adj_leaf_spine j i).mp hadj)

/-- Leaf–leaf entry of `coneReducedLaplacian (leftCombTree p)`. -/
theorem coneReducedLaplacian_leftCombTree_leaf_leaf {p : ℕ} (j j' : Fin (p - 1)) :
    coneReducedLaplacian (leftCombTree p) (leftCombLeaf j) (leftCombLeaf j') =
      if j = j' then 2 else 0 := by
  split_ifs with hjj
  · subst hjj
    rw [coneReducedLaplacian_apply_diag, degree_leftCombLeaf]
    norm_num
  · exact coneReducedLaplacian_apply_of_ne_of_not_adj _ (fun h ↦ hjj (Sum.inr.inj h))
      (leftCombTree_adj_leaf_leaf j j')

/-- The leaf–leaf block `(coneReducedLaplacian (leftCombTree p)).toBlocks₂₂` equals $2 I_{p-1}$. -/
theorem coneReducedLaplacian_leftCombTree_toBlocks₂₂ (p : ℕ) :
    (coneReducedLaplacian (leftCombTree p)).toBlocks₂₂ =
      (2 : ℤ) • (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ) := by
  ext j j'
  change coneReducedLaplacian (leftCombTree p) (leftCombLeaf j) (leftCombLeaf j') = _
  rw [coneReducedLaplacian_leftCombTree_leaf_leaf]
  by_cases h : j = j' <;> simp [h]

private def leftCombNeSpineZeroEquiv {p : ℕ} (hp : 2 ≤ p) :
    Fin (p - 1) ⊕ Fin (p - 1) ≃
      {v : LeftCombVert p // v ≠ leftCombSpine ⟨0, by omega⟩} where
  toFun
    | Sum.inl j => ⟨leftCombSpine ⟨j.1 + 1, by omega⟩,
        fun h ↦ by have := Fin.mk.inj (Sum.inl.inj h); omega⟩
    | Sum.inr j => ⟨leftCombLeaf j, Sum.inr_ne_inl⟩
  invFun x := match x with
    | ⟨Sum.inl ⟨i, hi⟩, hx⟩ =>
      have hi0 : i ≠ 0 := fun h0 ↦ hx (by subst h0; rfl)
      Sum.inl ⟨i - 1, by omega⟩
    | ⟨Sum.inr j, _⟩ => Sum.inr j
  left_inv x := by
    rcases x with ⟨j, hj⟩ | j
    · exact congrArg Sum.inl (Fin.ext (by dsimp))
    · rfl
  right_inv x := by
    rcases x with ⟨⟨i, hi⟩ | j, hx⟩
    · have hi0 : i ≠ 0 := fun h0 ↦ hx (by subst h0; rfl)
      exact Subtype.ext (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    · rfl

/-- Deleting the first row and first column ($\pi_1$) of `coneReducedLaplacian (leftCombTree p)`
($p \ge 2$) yields an odd principal cofactor. -/
theorem odd_adjugate_coneReducedLaplacian_leftCombTree_first {p : ℕ} (hp : 2 ≤ p) :
    Odd ((coneReducedLaplacian (leftCombTree p)).adjugate
      (leftCombSpine ⟨0, by omega⟩) (leftCombSpine ⟨0, by omega⟩)) := by
  let π₁ : LeftCombVert p := leftCombSpine ⟨0, by omega⟩
  let sub : {v : LeftCombVert p // v ≠ π₁} → LeftCombVert p := Subtype.val
  let e := leftCombNeSpineZeroEquiv hp
  let M : Matrix (Fin (p - 1) ⊕ Fin (p - 1)) (Fin (p - 1) ⊕ Fin (p - 1)) ℤ :=
    ((coneReducedLaplacian (leftCombTree p)).submatrix sub sub).submatrix e e
  rw [Matrix.adjugate_apply_self_eq_det_submatrix_ne, ← Matrix.det_submatrix_equiv_self e]
  change Odd M.det
  let φ := Int.castRingHom (ZMod 2)
  let S : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod 2) := M.toBlocks₁₁.map φ
  have hmap : M.map φ = Matrix.fromBlocks S 1 1 0 := by
    ext (i | i) (j | j)
    · rfl
    · simp only [Matrix.map_apply, Matrix.fromBlocks_apply₁₂]
      change φ (coneReducedLaplacian (leftCombTree p)
        (leftCombSpine ⟨i.1 + 1, by omega⟩) (leftCombLeaf j)) = _
      rw [coneReducedLaplacian_leftCombTree_spine_leaf]
      by_cases hij : i = j
      · subst hij; simp [φ]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp at h; omega)) hij, map_zero,
          Matrix.one_apply_ne hij]
    · simp only [Matrix.map_apply, Matrix.fromBlocks_apply₂₁]
      change φ (coneReducedLaplacian (leftCombTree p)
        (leftCombLeaf i) (leftCombSpine ⟨j.1 + 1, by omega⟩)) = _
      rw [coneReducedLaplacian_leftCombTree_leaf_spine]
      by_cases hij : i = j
      · subst hij; simp [φ]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp at h; omega)) hij, map_zero,
          Matrix.one_apply_ne hij]
    · simp only [Matrix.map_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      change φ (coneReducedLaplacian (leftCombTree p) (leftCombLeaf i) (leftCombLeaf j)) = 0
      rw [coneReducedLaplacian_leftCombTree_leaf_leaf]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, eq_intCast, Int.cast_ofNat]; exact ZMod.natCast_self 2
      · simp [hij]
  have hSS : S + S = 0 := by
    ext i j; change S i j + S i j = 0
    rw [show S i j + S i j = (2 : ZMod 2) * S i j by ring,
      show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
  have hmul : (M.map φ) * Matrix.fromBlocks (0 : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod 2)) 1 1 S
      = 1 := by
    rw [hmap, Matrix.fromBlocks_multiply]; simp [hSS, Matrix.fromBlocks_one]
  have hdet_one : (M.map φ).det *
      (Matrix.fromBlocks (0 : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod 2)) 1 1 S).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hdet_ne : (M.det : ZMod 2) ≠ 0 := by
    have hcast : (M.map φ).det = (M.det : ZMod 2) := by
      simpa [φ] using (RingHom.map_det φ M).symm
    intro h0; rw [hcast, h0, zero_mul] at hdet_one; exact zero_ne_one hdet_one
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  exact fun hdvd ↦ hdet_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd M.det 2).mpr hdvd)

/-- Natural-number form: the absolute value of the $(\pi_1, \pi_1)$ cofactor of
`coneReducedLaplacian (leftCombTree p)` is odd for $2 \le p$. -/
theorem odd_natAbs_adjugate_coneReducedLaplacian_leftCombTree_first {p : ℕ} (hp : 2 ≤ p) :
    Odd (((coneReducedLaplacian (leftCombTree p)).adjugate
      (leftCombSpine ⟨0, by omega⟩) (leftCombSpine ⟨0, by omega⟩)).natAbs) :=
  Int.natAbs_odd.mpr (odd_adjugate_coneReducedLaplacian_leftCombTree_first hp)

private lemma natAbs_adjugate_eq_det_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (A : Matrix ι ι ℤ) (eRow eCol : Fin k ⊕ Unit ≃ ι) :
    (A.adjugate (eCol (Sum.inr ())) (eRow (Sum.inr ()))).natAbs =
      (A.submatrix (eRow ∘ Sum.inl) (eCol ∘ Sum.inl)).det.natAbs := by
  let r₀ := eRow (Sum.inr ()); let c₀ := eCol (Sum.inr ())
  let B := A.updateRow r₀ (Pi.single c₀ (1 : ℤ))
  let σ : Equiv.Perm ι := eRow.symm.trans eCol
  have hB_sub : B.submatrix eRow eCol = (B.submatrix id σ).submatrix eRow eRow := by
    ext x y; simp [σ]
  have hperm : (B.submatrix id σ).det = (Equiv.Perm.sign σ : ℤ) * B.det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]; simp
  have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.mp (Equiv.Perm.sign σ).isUnit
  have hblocks : B.submatrix eRow eCol =
      Matrix.fromBlocks (A.submatrix (eRow ∘ Sum.inl) (eCol ∘ Sum.inl))
        (B.submatrix (eRow ∘ Sum.inl) (eCol ∘ Sum.inr)) 0 1 := by
    ext (a | ⟨⟩) (b | ⟨⟩)
    · have hne : eRow (Sum.inl a) ≠ r₀ := eRow.injective.ne Sum.inl_ne_inr
      change (A.updateRow r₀ (Pi.single c₀ 1)) (eRow (Sum.inl a)) (eCol (Sum.inl b)) = _
      rw [Matrix.updateRow_ne hne]; rfl
    · rfl
    · have hne : eCol (Sum.inl b) ≠ c₀ := eCol.injective.ne Sum.inl_ne_inr
      change (A.updateRow r₀ (Pi.single c₀ 1)) r₀ (eCol (Sum.inl b)) = 0
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    · simp [B, r₀, c₀]
  have hdet_blocks : (B.submatrix eRow eCol).det =
      (A.submatrix (eRow ∘ Sum.inl) (eCol ∘ Sum.inl)).det := by
    rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [Matrix.adjugate_apply]; change B.det.natAbs = _
  rw [← hdet_blocks, hB_sub, Matrix.det_submatrix_equiv_self eRow, hperm, Int.natAbs_mul, hsign,
    one_mul]

private def claim2Row {p : ℕ} (hp : 2 ≤ p) : Fin (2 * (p - 1)) ⊕ Unit → LeftCombVert p
  | Sum.inl r =>
    if r.1 % 2 = 0 then leftCombSpine ⟨r.1 / 2 + 1, by omega⟩ else leftCombLeaf ⟨r.1 / 2, by omega⟩
  | Sum.inr () => leftCombSpine ⟨0, by omega⟩

private def leftCombClaim2RowEquiv {p : ℕ} (hp : 2 ≤ p) :
    Fin (2 * (p - 1)) ⊕ Unit ≃ LeftCombVert p where
  toFun := claim2Row hp
  invFun
    | Sum.inl ⟨0, _⟩ => Sum.inr ()
    | Sum.inl ⟨k + 1, hk⟩ => Sum.inl ⟨2 * k, by omega⟩
    | Sum.inr ⟨t, ht⟩ => Sum.inl ⟨2 * t + 1, by omega⟩
  left_inv x := by
    rcases x with ⟨r, hr⟩ | ⟨⟩
    · by_cases hmod : r % 2 = 0
      · simp only [claim2Row, hmod, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · simp only [claim2Row, hmod, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · rfl
  right_inv v := by
    rcases v with ⟨_ | k, hk⟩ | ⟨t, ht⟩
    · rfl
    · have hmod : (2 * k) % 2 = 0 := by omega
      simp only [claim2Row, hmod, ↓reduceIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have hmod : (2 * t + 1) % 2 ≠ 0 := by omega
      simp only [claim2Row, hmod, ↓reduceIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private def claim2Col {p : ℕ} (hp : 2 ≤ p) : Fin (2 * (p - 1)) ⊕ Unit → LeftCombVert p
  | Sum.inl c =>
    if c.1 % 2 = 0 then Sum.inl ⟨c.1 / 2, by omega⟩
    else if c.1 / 2 < p - 2 then Sum.inr ⟨c.1 / 2, by omega⟩
    else Sum.inl ⟨p - 1, by omega⟩
  | Sum.inr () => Sum.inr ⟨p - 2, by omega⟩

private def leftCombClaim2ColEquiv {p : ℕ} (hp : 2 ≤ p) :
    Fin (2 * (p - 1)) ⊕ Unit ≃ LeftCombVert p where
  toFun := claim2Col hp
  invFun
    | Sum.inl ⟨i, hi⟩ =>
      if hi' : i < p - 1 then Sum.inl ⟨2 * i, by omega⟩ else Sum.inl ⟨2 * (p - 1) - 1, by omega⟩
    | Sum.inr ⟨j, hj⟩ =>
      if hj' : j < p - 2 then Sum.inl ⟨2 * j + 1, by omega⟩ else Sum.inr ()
  left_inv x := by
    rcases x with ⟨c, hc⟩ | ⟨⟩
    · by_cases hmod : c % 2 = 0
      · have hlt : c / 2 < p - 1 := by omega
        simp only [claim2Col, hmod, ↓reduceIte, hlt, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · by_cases hlt : c / 2 < p - 2
        · simp only [claim2Col, hmod, hlt, ↓reduceIte, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · have hnlt : ¬ (p - 1 < p - 1) := Nat.lt_irrefl _
          simp only [claim2Col, hmod, hlt, ↓reduceIte, hnlt, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp [claim2Col]
  right_inv v := by
    rcases v with ⟨i, hi⟩ | ⟨j, hj⟩
    · by_cases hi' : i < p - 1
      · have hmod : (2 * i) % 2 = 0 := by omega
        simp only [claim2Col, hi', ↓reduceDIte, hmod, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · have hmod : (2 * (p - 1) - 1) % 2 ≠ 0 := by omega
        have hnlt : ¬ ((2 * (p - 1) - 1) / 2 < p - 2) := by omega
        simp only [claim2Col, hi', ↓reduceDIte, hmod, hnlt, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · by_cases hj' : j < p - 2
      · have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
        have hlt : (2 * j + 1) / 2 < p - 2 := by omega
        simp only [claim2Col, hj', ↓reduceDIte, hmod, hlt, ↓reduceIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · simp only [claim2Col, hj', ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private lemma natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

/-- Deleting the first row ($\pi_1$) and last column ($\ell_{p-1}$) of
`coneReducedLaplacian (leftCombTree p)` ($p \ge 2$) yields a cofactor of absolute value
$2^{p - 2}$. -/
theorem natAbs_adjugate_coneReducedLaplacian_leftCombTree_first_last {p : ℕ} (hp : 2 ≤ p) :
    ((coneReducedLaplacian (leftCombTree p)).adjugate
      (leftCombLeaf ⟨p - 2, by omega⟩) (leftCombSpine ⟨0, by omega⟩)).natAbs = 2 ^ (p - 2) := by
  let eRow := leftCombClaim2RowEquiv hp; let eCol := leftCombClaim2ColEquiv hp
  let U : Matrix (Fin (2 * (p - 1))) (Fin (2 * (p - 1))) ℤ :=
    (coneReducedLaplacian (leftCombTree p)).submatrix (eRow ∘ Sum.inl) (eCol ∘ Sum.inl)
  have hadj := natAbs_adjugate_eq_det_submatrix (coneReducedLaplacian (leftCombTree p)) eRow eCol
  change ((coneReducedLaplacian (leftCombTree p)).adjugate (leftCombLeaf ⟨p - 2, by omega⟩)
    (leftCombSpine ⟨0, by omega⟩)).natAbs = U.det.natAbs at hadj
  have htri : U.IsUpperTriangular := by
    intro ⟨r, hr⟩ ⟨c, hc⟩ hlt
    have hcr : c < r := hlt
    change coneReducedLaplacian (leftCombTree p)
      (claim2Row hp (Sum.inl ⟨r, hr⟩)) (claim2Col hp (Sum.inl ⟨c, hc⟩)) = 0
    by_cases hrmod : r % 2 = 0
    · have hrow : claim2Row hp (Sum.inl ⟨r, hr⟩) = leftCombSpine ⟨r / 2 + 1, by omega⟩ := by
        simp [claim2Row, hrmod]
      by_cases hcmod : c % 2 = 0
      · have hcol : claim2Col hp (Sum.inl ⟨c, hc⟩) = leftCombSpine ⟨c / 2, by omega⟩ := by
          simp only [claim2Col, hcmod, ↓reduceIte]; rfl
        have hne : (⟨r / 2 + 1, by omega⟩ : Fin p) ≠ ⟨c / 2, by omega⟩ :=
          fun h ↦ by have := Fin.mk.inj h; omega
        rw [hrow, hcol, coneReducedLaplacian_leftCombTree_spine_ne hne, ite_eq_right_iff]
        dsimp; omega
      · have hclt : c / 2 < p - 2 := by omega
        have hcol : claim2Col hp (Sum.inl ⟨c, hc⟩) = leftCombLeaf ⟨c / 2, by omega⟩ := by
          simp only [claim2Col, hcmod, hclt, ↓reduceIte]; rfl
        rw [hrow, hcol, coneReducedLaplacian_leftCombTree_spine_leaf, ite_eq_right_iff]
        dsimp; omega
    · have hrow : claim2Row hp (Sum.inl ⟨r, hr⟩) = leftCombLeaf ⟨r / 2, by omega⟩ := by
        simp [claim2Row, hrmod]
      by_cases hcmod : c % 2 = 0
      · have hcol : claim2Col hp (Sum.inl ⟨c, hc⟩) = leftCombSpine ⟨c / 2, by omega⟩ := by
          simp only [claim2Col, hcmod, ↓reduceIte]; rfl
        rw [hrow, hcol, coneReducedLaplacian_leftCombTree_leaf_spine, ite_eq_right_iff]
        dsimp; omega
      · have hclt : c / 2 < p - 2 := by omega
        have hcol : claim2Col hp (Sum.inl ⟨c, hc⟩) = leftCombLeaf ⟨c / 2, by omega⟩ := by
          simp only [claim2Col, hcmod, hclt, ↓reduceIte]; rfl
        rw [hrow, hcol, coneReducedLaplacian_leftCombTree_leaf_leaf, ite_eq_right_iff]
        intro h; have := Fin.mk.inj h; omega
  have hdiag : ∀ r : Fin (2 * (p - 1)),
      (U r r).natAbs = if r.1 % 2 = 1 ∧ r.1 / 2 < p - 2 then 2 else 1 := by
    intro ⟨r, hr⟩
    change (coneReducedLaplacian (leftCombTree p)
      (claim2Row hp (Sum.inl ⟨r, hr⟩)) (claim2Col hp (Sum.inl ⟨r, hr⟩))).natAbs = _
    by_cases hrmod : r % 2 = 0
    · have hrow : claim2Row hp (Sum.inl ⟨r, hr⟩) = leftCombSpine ⟨r / 2 + 1, by omega⟩ := by
        simp [claim2Row, hrmod]
      have hcol : claim2Col hp (Sum.inl ⟨r, hr⟩) = leftCombSpine ⟨r / 2, by omega⟩ := by
        simp only [claim2Col, hrmod, ↓reduceIte]; rfl
      have hne : (⟨r / 2 + 1, by omega⟩ : Fin p) ≠ ⟨r / 2, by omega⟩ :=
        fun h ↦ by have := Fin.mk.inj h; omega
      have hcond : ¬ (r % 2 = 1 ∧ r / 2 < p - 2) := by omega
      rw [hrow, hcol, coneReducedLaplacian_leftCombTree_spine_ne hne]; simp [hcond]
    · have hr1 : r % 2 = 1 := by omega
      have hrow : claim2Row hp (Sum.inl ⟨r, hr⟩) = leftCombLeaf ⟨r / 2, by omega⟩ := by
        simp [claim2Row, hrmod]
      by_cases hlt : r / 2 < p - 2
      · have hcol : claim2Col hp (Sum.inl ⟨r, hr⟩) = leftCombLeaf ⟨r / 2, by omega⟩ := by
          simp only [claim2Col, hrmod, hlt, ↓reduceIte]; rfl
        rw [hrow, hcol, coneReducedLaplacian_leftCombTree_leaf_leaf]; simp [hr1, hlt]
      · have hcol : claim2Col hp (Sum.inl ⟨r, hr⟩) = leftCombSpine ⟨p - 1, by omega⟩ := by
          simp only [claim2Col, hrmod, hlt, ↓reduceIte]; rfl
        have heq : p - 1 = r / 2 + 1 := by omega
        rw [hrow, hcol, coneReducedLaplacian_leftCombTree_leaf_spine]; simp [heq, hr1, hlt]
  let emb : Fin (p - 2) ↪ Fin (2 * (p - 1)) :=
    ⟨fun k ↦ ⟨2 * k.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have hval : 2 * a.1 + 1 = 2 * b.1 + 1 := congrArg Fin.val h; omega)⟩
  have hfilt : (Finset.univ.filter fun r : Fin (2 * (p - 1)) ↦
        r.1 % 2 = 1 ∧ r.1 / 2 < p - 2) = (Finset.univ : Finset (Fin (p - 2))).map emb := by
    ext ⟨r, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun ⟨h1, hlt⟩ ↦ ⟨⟨r / 2, hlt⟩, Fin.ext (by change 2 * (r / 2) + 1 = r; omega)⟩, ?_⟩
    rintro ⟨⟨k, hk⟩, h⟩
    have hrk : r = 2 * k + 1 := (congrArg Fin.val h).symm
    omega
  rw [hadj, Matrix.det_of_isUpperTriangular htri, natAbs_prod]
  simp_rw [hdiag]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilt, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]

/-- The adjugate content `(coneReducedLaplacian (leftCombTree p)).adjugateGcd` equals `1` for
all $2 \le p$. -/
theorem adjugateGcd_coneReducedLaplacian_leftCombTree {p : ℕ} (hp : 2 ≤ p) :
    (coneReducedLaplacian (leftCombTree p)).adjugateGcd = 1 := by
  let π₁ : LeftCombVert p := leftCombSpine ⟨0, by omega⟩
  let ℓ : LeftCombVert p := leftCombLeaf ⟨p - 2, by omega⟩
  have hodd := odd_natAbs_adjugate_coneReducedLaplacian_leftCombTree_first hp
  have hpow := natAbs_adjugate_coneReducedLaplacian_leftCombTree_first_last hp
  have hcop : Nat.Coprime
      ((coneReducedLaplacian (leftCombTree p)).adjugate π₁ π₁).natAbs (2 ^ (p - 2)) :=
    (Odd.coprime_two_right hodd).pow_right (p - 2)
  have hdvd1 := (coneReducedLaplacian (leftCombTree p)).adjugateGcd_dvd_natAbs_adjugate π₁ π₁
  have hdvd2 : (coneReducedLaplacian (leftCombTree p)).adjugateGcd ∣ 2 ^ (p - 2) := by
    rw [← hpow]
    exact (coneReducedLaplacian (leftCombTree p)).adjugateGcd_dvd_natAbs_adjugate ℓ π₁
  have hdvd_gcd := Nat.dvd_gcd hdvd1 hdvd2
  rw [hcop.gcd_eq_one] at hdvd_gcd
  exact Nat.eq_one_of_dvd_one hdvd_gcd

/-- The rooted cone sandpile presentation `coneSandpileGroup (leftCombTree p)` is cyclic for all
$2 \le p$. -/
theorem isAddCyclic_coneSandpileGroup_leftCombTree {p : ℕ} (hp : 2 ≤ p) :
    IsAddCyclic (coneSandpileGroup (leftCombTree p)) := by
  have _ : Nonempty (LeftCombVert p) := ⟨leftCombSpine ⟨0, by omega⟩⟩
  exact (Matrix.isAddCyclic_quotient_range_mulVecLin_iff_adjugateGcd_eq_one
    (coneReducedLaplacian (leftCombTree p))
    (det_coneReducedLaplacian_pos (leftCombTree p)).ne').mpr
    (adjugateGcd_coneReducedLaplacian_leftCombTree hp)

/-- The sandpile group $K(\mathrm{Cone}(T_p))$ is cyclic for all $2 \le p$. -/
theorem isAddCyclic_sandpileGroup_cone_leftCombTree {p : ℕ} (hp : 2 ≤ p) :
    IsAddCyclic (sandpileGroup (SimpleGraph.coneGraph (leftCombTree p))) :=
  (coneSandpileGroupEquivSandpileGroup (leftCombTree p)).isAddCyclic.mp
    (isAddCyclic_coneSandpileGroup_leftCombTree hp)

/-- The sandpile group $K(\mathrm{Cone}(T_p))$ is nontrivial for all $2 \le p$. -/
theorem nontrivial_sandpileGroup_cone_leftCombTree {p : ℕ} (hp : 2 ≤ p) :
    Nontrivial (sandpileGroup (SimpleGraph.coneGraph (leftCombTree p))) := by
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [natCard_sandpileGroup_coneGraph]
  have htree := isTree_leftCombTree (by omega : 1 ≤ p)
  have hleaf := isSimpleLeaf_leftCombSpine_zero hp
  have hadj : (leftCombTree p).Adj (leftCombSpine ⟨0, by omega⟩) (leftCombSpine ⟨1, hp⟩) :=
    (leftCombTree_adj_spine_spine ⟨0, by omega⟩ ⟨1, hp⟩).mpr (Or.inl rfl)
  rw [spanningTreeCount_cone_tree_leaf htree hleaf hadj]
  let T' := (leftCombTree p).induce {x : LeftCombVert p | x ≠ leftCombSpine ⟨0, by omega⟩}
  have hpos1 : 0 < (Graph.ofSimpleGraph (SimpleGraph.coneGraph T')).spanningTreeCount := by
    rw [spanningTreeCount_ofSimpleGraph_coneGraph]
    have hdet := det_coneReducedLaplacian_pos T'
    rw [det_coneReducedLaplacian_eq_card_spanningTree] at hdet
    exact_mod_cast hdet
  have hE₀ : E(Graph.ofSimpleGraph (SimpleGraph.coneGraph T')).Finite := Set.toFinite _
  let M := conePlusMultigraph T' ⟨leftCombSpine ⟨1, hp⟩, hadj.ne.symm⟩
  have hEM : E(M).Finite := by
    rw [conePlusMultigraph_edgeSet]
    exact (hE₀.image Sum.inl).union (Set.finite_singleton _)
  have _ : Finite E(M) := hEM.to_subtype
  have hpos2 : 0 < M.spanningTreeCount := (conePlusMultigraph_connected _ _).spanningTreeCount_pos
  change 1 < (Graph.ofSimpleGraph (SimpleGraph.coneGraph T')).spanningTreeCount +
    M.spanningTreeCount
  omega

/-- Minimum generator rank $\mu(\mathrm{Cone}(T_p)) = 1$ for every $p \ge 2$. -/
theorem sandpileRank_cone_leftCombTree {p : ℕ} (hp : 2 ≤ p) :
    sandpileRank (SimpleGraph.coneGraph (leftCombTree p)) = 1 :=
  (sandpileRank_eq_one_iff _).mpr
    ⟨isAddCyclic_sandpileGroup_cone_leftCombTree hp, nontrivial_sandpileGroup_cone_leftCombTree hp⟩

/-- For every $p \ge 2$, the cone over the left comb tree $T_p$ has sandpile generator rank
$\mu(\mathrm{Cone}(T_p)) = 1$ while $T_p$ has $\ell(T_p) = p$ leaves. -/
theorem comb_tree_theorem {p : ℕ} (hp : 2 ≤ p) :
    sandpileRank (SimpleGraph.coneGraph (leftCombTree p)) = 1 ∧ leafCount (leftCombTree p) = p :=
  ⟨sandpileRank_cone_leftCombTree hp, leafCount_leftCombTree hp⟩

/-! ### 4. Concrete Benchmark Evaluations -/

/-- Benchmark evaluation $\tau(\mathrm{Cone}(\mathrm{CT}(1, 1))) = 3$. -/
theorem spanningTreeCount_cone_coconutTree_one_one :
    (Graph.ofSimpleGraph (SimpleGraph.coneGraph (coconutTree 1 1))).spanningTreeCount = 3 := by
  apply Nat.cast_injective (R := ℤ)
  rw [spanningTreeCount_cone_coconutTree le_rfl le_rfl]
  decide

/-- Benchmark evaluation $\tau(\mathrm{Cone}(T(2, 1, 1))) = 21$ (the fan graph on $5$ vertices). -/
theorem spanningTreeCount_cone_biCoconutTree_two_one_one :
    (Graph.ofSimpleGraph (SimpleGraph.coneGraph (biCoconutTree 2 1 1))).spanningTreeCount = 21 := by
  rw [spanningTreeCount_cone_biCoconutTree (by decide) le_rfl le_rfl]
  apply Nat.cast_injective (R := ℤ)
  rw [tCount_one_left (by decide) le_rfl]
  decide

/-- Benchmark evaluation on the smallest left comb tree $T_2$:
$\mu(\mathrm{Cone}(T_2)) = 1$ and $\ell(T_2) = 2$. -/
theorem sandpileRank_cone_leftCombTree_two :
    sandpileRank (SimpleGraph.coneGraph (leftCombTree 2)) = 1 ∧ leafCount (leftCombTree 2) = 2 :=
  comb_tree_theorem le_rfl

/-- Benchmark evaluation on $T_3$: $\mu(\mathrm{Cone}(T_3)) = 1$ while $\ell(T_3) = 3$, showing
strict slack in the general tree leaf bound $\mu(\mathrm{Cone}(T)) \le \ell(T) - 1$. -/
theorem sandpileRank_cone_leftCombTree_three :
    sandpileRank (SimpleGraph.coneGraph (leftCombTree 3)) = 1 ∧ leafCount (leftCombTree 3) = 3 :=
  comb_tree_theorem (by decide)

end Papers.arxiv_2602_18621

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Constructing orientable and negative orientable sequences with asymptotically optimal
   period", arXiv:2603.18646, https://arxiv.org/abs/2603.18646. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2603_18646.Subgraphs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit Partition of `H_k(n - 1)`, Negasymmetric Circuits, and Enlarged Eulerian Digraphs

This module formalizes the pseudoweight-subgraph properties of `E_k(n - 1)`, the vertex-degree and
cyclic-shift circuit partition theory of `H_k(n - 1)` and `\mathcal{C}_k(n - 1)`, periodicity and
pair structure of negasymmetric tuples inside circuits, reverse-complementary circuit pairs, and
the Eulerian and antinegasymmetric properties of enlarged edge sets `X_k(n - 1)` from Sections 1.3,
2, and 3 of Chris J. Mitchell and Peter R. Wild, *"Constructing orientable and negative orientable
sequences with asymptotically optimal period"* (`arXiv:2603.18646v2`).

## Main declarations

- `isAntinegasymmetricSet_lowerPseudoweightEdges`, `two_mul_ncard_lowerPseudoweightEdges_add`,
  `ncard_lowerPseudoweightEdges`, `isBalanced_lowerDigraph`, `isEulerianDigraph_lowerDigraph`:
  antinegasymmetry, cardinality `(k^n - r_{k, n, k n / 2}) / 2`, balance, and Eulerianness of
  `E_k(n - 1)`.
- `vertexPseudoweight`, `inDegree_middleDigraph_odd`, `outDegree_middleDigraph_odd`,
  `inDegree_middleDigraph_even`, `outDegree_middleDigraph_even`, `isBalanced_middleDigraph`:
  vertex in-degree and out-degree formulas in `H_k(n - 1)` for odd and even `k`.
- `isBalanced_subdigraphOfEdges_circuitEdges`, `isEulerianDigraph_subdigraphOfEdges_circuitEdges`,
  `biUnion_circuitEdges_middleCircuits`, `disjoint_circuitVertices_of_ne_odd`,
  `eq_image_circuitEdges_middleCircuits_of_partition`:
  cyclic-shift circuit partition `\mathcal{C}_k(n - 1)` of `H_k(n - 1)` and its vertex-disjoint
  uniqueness for odd `k`.
- `isNegasymmetricTuple_iff_prefix_of_add_eq`, `isNegasymmetricCircuit_mk_iff_prefix`,
  `mem_middleCircuits_and_isNegasymmetricCircuit_mk_iff_prefix`,
  `tuplePeriod_dvd_two_mul_of_isNegasymmetricTuple`, `even_circuitPeriod_and_eq_halfShift_of_ne`,
  `ncard_isNegasymmetricTuple_circuitEdges_le_two`:
  periodicity reduction to `c \mid n` and half-period structure of negasymmetric tuples in circuits.
- `exists_subset_middleCircuits_diff_of_isEulerianDigraph`,
  `circuitNegReverse_mem_middleCircuits`, `isNegasymmetricCircuit_iff_circuitNegReverse_eq`,
  `existsUnique_isNegasymmetricTuple_of_odd_circuitPeriod`,
  `isEulerianDigraph_of_isEnlargedEdgeSet`, `isAntinegasymmetricSet_of_isEnlargedEdgeSet`,
  `isEulerianDigraph_enlargedDigraph`, `isAntinegasymmetricSet_enlargedEdgeSet`:
  reverse-complementary pairs, unique negasymmetric tuples in odd-period negasymmetric circuits,
  and Eulerianness and antinegasymmetry of `X_k(n - 1)`.

## Source correspondence

Corresponds to `Adding_tuples_260814_w_bbl.tex`
(`arXiv:2603.18646v2`):
- Lines 185–190, 234–240 — `isAntinegasymmetricSet_lowerPseudoweightEdges`,
  `ncard_lowerPseudoweightEdges`, `isBalanced_lowerDigraph`, `isEulerianDigraph_lowerDigraph`.
- Lines 270–286 (Lemma 2.1) — `inDegree_middleDigraph_odd`,
  `outDegree_middleDigraph_odd`, `inDegree_middleDigraph_even`, `outDegree_middleDigraph_even`,
  `isBalanced_middleDigraph`.
- Lines 307–333 (Lemma 2.2, Corollary 2.3) — `circuitEdges_subset_middlePseudoweightEdges`,
  `biUnion_circuitEdges_middleCircuits`, `disjoint_circuitVertices_of_ne_odd`,
  `eq_image_circuitEdges_middleCircuits_of_partition`.
- Lines 363–428 (Lemma 2.4, Lemma 2.5, Corollary 2.6) —
  `isNegasymmetricTuple_iff_prefix_of_add_eq`,
  `mem_middleCircuits_and_isNegasymmetricCircuit_mk_iff_prefix`,
  `tuplePeriod_dvd_two_mul_of_isNegasymmetricTuple`, `even_circuitPeriod_and_eq_halfShift_of_ne`.
- Lines 569–692 (Lemmas 2.7–2.9) —
  `exists_subset_middleCircuits_diff_of_isEulerianDigraph`, `circuitNegReverse_mem_middleCircuits`,
  `existsUnique_isNegasymmetricTuple_of_odd_circuitPeriod`.
- Lines 717–753 (Theorem 3.1) — `isEulerianDigraph_of_isEnlargedEdgeSet`,
  `isAntinegasymmetricSet_of_isEnlargedEdgeSet`, `isEulerianDigraph_enlargedDigraph`,
  `isAntinegasymmetricSet_enlargedEdgeSet`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4.4 and 5.2).
-/

public section

namespace Papers.arxiv_2603_18646

open Finset Function Relation

/-! ### Vertex pseudoweight and endpoint decomposition helpers -/

section VertexPseudoweight

/-- Pseudoweight `w^*(v)` of a vertex `v` in `B_k(n - 1)`, defined as the tuple pseudoweight of
its `(n - 1)`-tuple representation. -/
def vertexPseudoweight {k n : ℕ} (v : DeBruijnVertex (ZMod k) (n - 1)) : ℚ :=
  pseudoweight (DeBruijnVertex.equivTuple (ZMod k) (n - 1) v)

lemma vertexPseudoweight_def {k n : ℕ} (v : DeBruijnVertex (ZMod k) (n - 1)) :
    vertexPseudoweight v = pseudoweight (DeBruijnVertex.equivTuple (ZMod k) (n - 1) v) := by
  rfl

private lemma pseudoweight_eq_vertexPseudoweight_edgeSource_add {k n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → ZMod k) :
    pseudoweight a =
      vertexPseudoweight (edgeSource a) + symbolPseudoweight k (a ⟨n - 1, by omega⟩) := by
  rw [pseudoweight_def, vertexPseudoweight_def, pseudoweight_def]
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx), add_comm]
  congr 1; symm
  refine Finset.sum_bij (fun (i : Fin (n - 1)) _ ↦ (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i _; rw [Finset.mem_erase]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [lastIdx] at this; omega, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    have hj_ne : j.1 ≠ n - 1 := fun h ↦
      (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp [lastIdx]; exact h))
    exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; rw [equivTuple_edgeSource]

private lemma pseudoweight_eq_add_vertexPseudoweight_edgeTarget {k n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → ZMod k) :
    pseudoweight a =
      symbolPseudoweight k (a ⟨0, by omega⟩) + vertexPseudoweight (edgeTarget a) := by
  rw [pseudoweight_def, vertexPseudoweight_def, pseudoweight_def]
  let firstIdx : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ firstIdx)]
  congr 1; symm
  refine Finset.sum_bij (fun (i : Fin (n - 1)) _ ↦ (⟨i.1 + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i _; rw [Finset.mem_erase]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [firstIdx] at this; omega,
      Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h; have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega)
  · intro j hj
    have hj_ne : j.1 ≠ 0 := fun h ↦
      (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp [firstIdx]; exact h))
    exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro i _; rw [equivTuple_edgeTarget]

private lemma pseudoweight_extendVertexRight {k n : ℕ} (hn : 1 ≤ n)
    (u : DeBruijnVertex (ZMod k) (n - 1)) (x : ZMod k) :
    pseudoweight (extendVertexRight u x) = vertexPseudoweight u + symbolPseudoweight k x := by
  rw [pseudoweight_eq_vertexPseudoweight_edgeSource_add hn, edgeSource_extendVertexRight,
    extendVertexRight_def]; simp

private lemma pseudoweight_extendVertexLeft {k n : ℕ} (hn : 1 ≤ n)
    (x : ZMod k) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    pseudoweight (extendVertexLeft x v) = symbolPseudoweight k x + vertexPseudoweight v := by
  rw [pseudoweight_eq_add_vertexPseudoweight_edgeTarget hn, edgeTarget_extendVertexLeft,
    extendVertexLeft_def]; simp

private lemma subdigraphOfEdges_mono {α : Type*} {n : ℕ} {E₁ E₂ : Set (Fin n → α)}
    (h : E₁ ⊆ E₂) : subdigraphOfEdges E₁ ≤ subdigraphOfEdges E₂ := by
  intro u v hadj
  rw [subdigraphOfEdges_adj] at hadj ⊢
  obtain ⟨a, ha, rfl, rfl⟩ := hadj
  exact ⟨a, h ha, rfl, rfl⟩

end VertexPseudoweight

/-! ### Section 1.3: Antinegasymmetry, cardinality, and Eulerianness of `E_k(n - 1)` -/

section LowerDigraph

/-- For `k ≥ 2`, the lower-pseudoweight edge set `E_k(n - 1)` is antinegasymmetric. -/
theorem isAntinegasymmetricSet_lowerPseudoweightEdges {k n : ℕ} (hk : 2 ≤ k) :
    IsAntinegasymmetricSet (lowerPseudoweightEdges k n) := by
  rw [isAntinegasymmetricSet_iff]
  intro a ha b hb hab
  rw [mem_lowerPseudoweightEdges_iff] at ha hb
  have hpw : pseudoweight a = (k : ℚ) * n - pseudoweight b := by
    rw [hab, pseudoweight_neg hk, pseudoweight_tupleReverse]
  linarith

/-- Twice the cardinality of `E_k(n - 1)` plus `r_{k, n, k n / 2}` equals `k ^ n` (`k ≥ 2`). -/
theorem two_mul_ncard_lowerPseudoweightEdges_add {k n : ℕ} (hk : 2 ≤ k) :
    2 * (lowerPseudoweightEdges k n).ncard + pseudoweightCount k n ((k : ℚ) * n / 2) = k ^ n := by
  have : NeZero k := ⟨by omega⟩
  set L : Set (Fin n → ZMod k) := lowerPseudoweightEdges k n
  set M : Set (Fin n → ZMod k) := middlePseudoweightEdges k n
  let U : Set (Fin n → ZMod k) := {a : Fin n → ZMod k | (k : ℚ) * n / 2 < pseudoweight a}
  have hinv_inj : Injective (fun a : Fin n → ZMod k ↦ -tupleReverse a) := fun a b hab ↦ by
    simpa [tupleReverse_neg, tupleReverse_tupleReverse] using congrArg (fun x ↦ -tupleReverse x) hab
  have hU_eq : U = (fun a : Fin n → ZMod k ↦ -tupleReverse a) '' L := by
    ext b
    simp only [U, L, Set.mem_ofPred_eq, Set.mem_image, mem_lowerPseudoweightEdges_iff]
    refine ⟨fun hb ↦ ⟨-tupleReverse b, ?_, by simp [tupleReverse_neg]⟩, ?_⟩
    · rw [pseudoweight_neg hk, pseudoweight_tupleReverse]; linarith
    · rintro ⟨a, ha, rfl⟩; rw [pseudoweight_neg hk, pseudoweight_tupleReverse]; linarith
  have hU_card : U.ncard = L.ncard := by rw [hU_eq, Set.ncard_image_of_injective L hinv_inj]
  have hdisj_LU : Disjoint L U := Set.disjoint_left.mpr fun a haL haU ↦ by
    rw [mem_lowerPseudoweightEdges_iff] at haL; dsimp [U] at haU; linarith
  have hdisj_LUM : Disjoint (L ∪ U) M := Set.disjoint_left.mpr fun a haLU haM ↦ by
    rw [mem_middlePseudoweightEdges_iff] at haM
    rcases haLU with haL | haU
    · rw [mem_lowerPseudoweightEdges_iff] at haL; linarith
    · dsimp [U] at haU; linarith
  have huniv : (L ∪ U) ∪ M = Set.univ := by
    ext a
    simp only [L, M, U, Set.mem_union, Set.mem_ofPred_eq, mem_lowerPseudoweightEdges_iff,
      mem_middlePseudoweightEdges_iff, Set.mem_univ, iff_true]
    rcases lt_trichotomy (pseudoweight a) ((k : ℚ) * n / 2) with hlt | heq | hgt
    exacts [.inl (.inl hlt), .inr heq, .inl (.inr hgt)]
  have hsum := congrArg Set.ncard huniv
  rw [Set.ncard_union_eq hdisj_LUM (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj_LU (Set.toFinite _) (Set.toFinite _), hU_card,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
  have hM : M.ncard = pseudoweightCount k n ((k : ℚ) * n / 2) := by
    rw [pseudoweightCount_def, ← middlePseudoweightEdges_def]
  omega

/-- Exact cardinality `(k ^ n - r_{k, n, k n / 2}) / 2` of `E_k(n - 1)` for `k ≥ 2`. -/
theorem ncard_lowerPseudoweightEdges {k n : ℕ} (hk : 2 ≤ k) :
    (lowerPseudoweightEdges k n).ncard =
      (k ^ n - pseudoweightCount k n ((k : ℚ) * n / 2)) / 2 := by
  have h := two_mul_ncard_lowerPseudoweightEdges_add hk (n := n)
  omega

/-- For `k ≥ 3` and `n ≥ 1`, the all-ones tuple belongs to `E_k(n - 1)`, so `E_k(n - 1)` is
nonempty. -/
theorem nonempty_lowerPseudoweightEdges {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (lowerPseudoweightEdges k n).Nonempty := by
  refine ⟨fun _ ↦ 1, mem_lowerPseudoweightEdges_iff.mpr ?_⟩
  rw [pseudoweight_def]
  simp only [symbolPseudoweight_one (by omega : 2 ≤ k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- Every vertex in `lowerDigraph k n` has in-degree equal to out-degree (`n ≥ 2`). -/
theorem isBalanced_lowerDigraph {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    (lowerDigraph k n).IsBalanced := by
  rw [Digraph.isBalanced_iff]
  intro v
  rw [lowerDigraph_def, (inDegree_subdigraphOfEdges hn _ v).2,
    (outDegree_subdigraphOfEdges hn _ v).2]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, mem_lowerPseudoweightEdges_iff,
    pseudoweight_extendVertexLeft (by omega : 1 ≤ n),
    pseudoweight_extendVertexRight (by omega : 1 ≤ n)]
  rw [add_comm]

private def allOnesVertex (k n : ℕ) : DeBruijnVertex (ZMod k) (n - 1) :=
  (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).symm (fun _ ↦ 1)

private def shiftOneStep {k n : ℕ} (u : DeBruijnVertex (ZMod k) (n - 1)) :
    DeBruijnVertex (ZMod k) (n - 1) :=
  edgeTarget (extendVertexRight u 1)

private lemma isActive_lowerDigraph_iff {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (u : DeBruijnVertex (ZMod k) (n - 1)) :
    (lowerDigraph k n).IsActive u ↔ vertexPseudoweight u + 1 < (k : ℚ) * n / 2 := by
  rw [Digraph.isActive_iff]
  simp only [lowerDigraph_adj]
  constructor
  · rintro ⟨w, ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩⟩
    · rw [mem_lowerPseudoweightEdges_iff,
        pseudoweight_eq_vertexPseudoweight_edgeSource_add (by omega)] at ha
      linarith [one_le_symbolPseudoweight hk (a ⟨n - 1, by omega⟩)]
    · rw [mem_lowerPseudoweightEdges_iff,
        pseudoweight_eq_add_vertexPseudoweight_edgeTarget (by omega)] at ha
      linarith [one_le_symbolPseudoweight hk (a ⟨0, by omega⟩)]
  · intro hlt
    refine ⟨shiftOneStep u, .inl ⟨extendVertexRight u 1, ?_,
      edgeSource_extendVertexRight u 1, rfl⟩⟩
    rwa [mem_lowerPseudoweightEdges_iff, pseudoweight_extendVertexRight (by omega),
      symbolPseudoweight_one (by omega)]

private lemma adj_and_le_shiftOneStep {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    {u : DeBruijnVertex (ZMod k) (n - 1)} (hu : vertexPseudoweight u + 1 < (k : ℚ) * n / 2) :
    (lowerDigraph k n).Adj u (shiftOneStep u) ∧
      vertexPseudoweight (shiftOneStep u) ≤ vertexPseudoweight u := by
  rw [lowerDigraph_adj]
  refine ⟨⟨extendVertexRight u 1, ?_, edgeSource_extendVertexRight u 1, rfl⟩, ?_⟩
  · rwa [mem_lowerPseudoweightEdges_iff, pseudoweight_extendVertexRight (by omega),
      symbolPseudoweight_one (by omega)]
  · have h1 := pseudoweight_extendVertexRight (by omega : 1 ≤ n) u 1
    have h2 := pseudoweight_eq_add_vertexPseudoweight_edgeTarget (by omega : 1 ≤ n)
      (extendVertexRight u 1)
    rw [symbolPseudoweight_one (by omega)] at h1
    have hge := one_le_symbolPseudoweight hk (extendVertexRight u 1 ⟨0, by omega⟩)
    change vertexPseudoweight (edgeTarget (extendVertexRight u 1)) ≤ vertexPseudoweight u
    linarith

private lemma equivTuple_iterate_shiftOneStep {k n : ℕ} :
    ∀ (r : ℕ) (u : DeBruijnVertex (ZMod k) (n - 1)) (i : Fin (n - 1)),
      DeBruijnVertex.equivTuple (ZMod k) (n - 1) (shiftOneStep^[r] u) i =
        if hi : i.1 + r < n - 1 then DeBruijnVertex.equivTuple (ZMod k) (n - 1) u ⟨i.1 + r, hi⟩
        else 1 := by
  intro r
  induction r with
  | zero => intro u i; simp [i.2]
  | succ r ih =>
    intro u i
    rw [Function.iterate_succ_apply, ih (shiftOneStep u) i]
    by_cases hlt : i.1 + (r + 1) < n - 1
    · have hlt' : i.1 + r < n - 1 := by omega
      have hstep : i.1 + r + 1 < n - 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte, shiftOneStep]
      rw [equivTuple_edgeTarget, extendVertexRight_def]
      simp only [hstep, ↓reduceDIte]
      exact congrArg (DeBruijnVertex.equivTuple (ZMod k) (n - 1) u) (Fin.ext (by dsimp; omega))
    · simp only [hlt, ↓reduceDIte]
      split_ifs with hlt'
      · have hnot : ¬ i.1 + r + 1 < n - 1 := by omega
        dsimp only [shiftOneStep]
        rw [equivTuple_edgeTarget, extendVertexRight_def]
        simp [hnot]
      · rfl

private lemma reflTransGen_lowerDigraph_allOnesVertex {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    {u : DeBruijnVertex (ZMod k) (n - 1)} (hu : vertexPseudoweight u + 1 < (k : ℚ) * n / 2) :
    ReflTransGen (lowerDigraph k n).Adj u (allOnesVertex k n) := by
  have hiter : ∀ r : ℕ, ReflTransGen (lowerDigraph k n).Adj u (shiftOneStep^[r] u) ∧
      vertexPseudoweight (shiftOneStep^[r] u) + 1 < (k : ℚ) * n / 2 := by
    intro r
    induction r with
    | zero => exact ⟨.refl, hu⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hadj, hle⟩ := adj_and_le_shiftOneStep hk hn ih.2
      exact ⟨ih.1.tail hadj, by linarith [ih.2]⟩
  have hend : shiftOneStep^[n - 1] u = allOnesVertex k n := by
    apply (DeBruijnVertex.equivTuple (ZMod k) (n - 1)).injective
    ext i; rw [equivTuple_iterate_shiftOneStep]
    have hnot : ¬ i.1 + (n - 1) < n - 1 := by omega
    simp [hnot, allOnesVertex]
  exact hend ▸ (hiter (n - 1)).1

/-- For `k ≥ 3` and `n ≥ 2`, `lowerDigraph k n` is an Eulerian digraph. -/
theorem isEulerianDigraph_lowerDigraph {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n) :
    IsEulerianDigraph (lowerDigraph k n) := by
  have hbal := isBalanced_lowerDigraph (k := k) hn
  rw [isEulerianDigraph_iff]
  refine ⟨hbal, allOnesVertex k n, (Digraph.exists_closed_isEulerianTrail_iff _ _).mpr ⟨hbal, ?_⟩⟩
  intro u hu
  rw [← hbal.reflTransGen_iff_reachable, hbal.reflTransGen_comm]
  exact reflTransGen_lowerDigraph_allOnesVertex hk hn ((isActive_lowerDigraph_iff hk hn u).mp hu)

end LowerDigraph

/-! ### Section 2.1: Vertex degrees in `H_k(n - 1)` and cyclic-shift circuit partition -/

section MiddleDigraphAndCircuits

private lemma ncard_symbolPseudoweight_eq {k : ℕ} (hk : 2 ≤ k) (s : ℚ) :
    {x : ZMod k | symbolPseudoweight k x = s}.ncard =
      if s = (k : ℚ) / (2 : ℚ) then parityFactor k
      else if ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)), s = (i : ℚ) then 1 else 0 := by
  have : NeZero k := ⟨by omega⟩
  split_ifs with hhalf hex
  · subst hhalf
    have hset : {x : ZMod k | symbolPseudoweight k x = (k : ℚ) / 2} =
        {x : ZMod k | IsHalfSymbol k x} := by ext x; exact symbolPseudoweight_eq_half_iff hk x
    rw [hset, ncard_isHalfSymbol hk]
  · obtain ⟨i, hi, rfl⟩ := hex
    rw [Finset.mem_Icc] at hi
    have hi_lt : i < k := by omega
    have hset : {x : ZMod k | symbolPseudoweight k x = (i : ℚ)} = {(i : ZMod k)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_cases hx0 : x = 0
        · subst hx0; rw [symbolPseudoweight_zero] at hx; exact (hhalf hx.symm).elim
        · rw [symbolPseudoweight_of_ne_zero hx0] at hx
          have hval : x.val = i := by exact_mod_cast hx
          rw [← hval, ZMod.natCast_zmod_val]
      · rintro rfl
        have hne0 : ((i : ℕ) : ZMod k) ≠ 0 := fun h0 ↦ by
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_zero, ZMod.val_natCast_of_lt hi_lt] at hv; omega
        rw [symbolPseudoweight_of_ne_zero hne0, ZMod.val_natCast_of_lt hi_lt]
    rw [hset, Set.ncard_singleton]
  · rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro x hx; simp only [Set.mem_ofPred_eq] at hx
    by_cases hx0 : x = 0
    · subst hx0; rw [symbolPseudoweight_zero] at hx; exact hhalf hx.symm
    · rw [symbolPseudoweight_of_ne_zero hx0] at hx
      have hpos : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero x).mpr hx0)
      exact hex ⟨x.val, Finset.mem_Icc.mpr ⟨hpos, by have := x.val_lt; omega⟩, hx.symm⟩

private lemma inDegree_and_outDegree_middleDigraph_eq {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 2 ≤ n) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (middleDigraph k n).inDegree v =
      (if vertexPseudoweight v = (k : ℚ) * ((n : ℚ) - (1 : ℚ)) / (2 : ℚ) then parityFactor k
        else if ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)),
            vertexPseudoweight v = (k : ℚ) * n / (2 : ℚ) - i
          then 1 else 0) ∧
    (middleDigraph k n).outDegree v =
      (if vertexPseudoweight v = (k : ℚ) * ((n : ℚ) - (1 : ℚ)) / (2 : ℚ) then parityFactor k
        else if ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)),
            vertexPseudoweight v = (k : ℚ) * n / (2 : ℚ) - i
          then 1 else 0) := by
  let s : ℚ := (k : ℚ) * n / 2 - vertexPseudoweight v
  have hin : (middleDigraph k n).inDegree v = {x : ZMod k | symbolPseudoweight k x = s}.ncard := by
    rw [middleDigraph_def, (inDegree_subdigraphOfEdges hn _ v).2]
    congr 1; ext x
    simp only [Set.mem_ofPred_eq, mem_middlePseudoweightEdges_iff,
      pseudoweight_extendVertexLeft (by omega : 1 ≤ n), s]
    constructor <;> intro h <;> linarith
  have hout : (middleDigraph k n).outDegree v =
      {x : ZMod k | symbolPseudoweight k x = s}.ncard := by
    rw [middleDigraph_def, (outDegree_subdigraphOfEdges hn _ v).2]
    congr 1; ext x
    simp only [Set.mem_ofPred_eq, mem_middlePseudoweightEdges_iff,
      pseudoweight_extendVertexRight (by omega : 1 ≤ n), s]
    constructor <;> intro h <;> linarith
  have hs1 : s = (k : ℚ) / (2 : ℚ) ↔
      vertexPseudoweight v = (k : ℚ) * ((n : ℚ) - (1 : ℚ)) / (2 : ℚ) := by
    dsimp [s]; constructor <;> intro h <;> linarith
  have hs2 : (∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)), s = (i : ℚ)) ↔
      ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)),
        vertexPseudoweight v = (k : ℚ) * n / (2 : ℚ) - i := by
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    dsimp [s]; constructor <;> intro h <;> linarith
  have hval : {x : ZMod k | symbolPseudoweight k x = s}.ncard =
      if vertexPseudoweight v = (k : ℚ) * ((n : ℚ) - (1 : ℚ)) / (2 : ℚ) then parityFactor k
      else if ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)),
          vertexPseudoweight v = (k : ℚ) * n / (2 : ℚ) - i
        then 1 else 0 := by
    rw [ncard_symbolPseudoweight_eq hk s]
    simp only [hs1, hs2]
  exact ⟨hin.trans hval, hout.trans hval⟩

private lemma ite_one_zero_or (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∨ Q)] :
    (if P then 1 else if Q then 1 else 0) = if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Vertex in-degree formula in `H_k(n - 1)` for odd `k ≥ 3` and `n ≥ 3`. -/
theorem inDegree_middleDigraph_odd {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k) (hn : 3 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (middleDigraph k n).inDegree v =
      if vertexPseudoweight v = (k : ℚ) * ((n : ℚ) - (1 : ℚ)) / (2 : ℚ) ∨
          ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)),
            vertexPseudoweight v = (k : ℚ) * n / (2 : ℚ) - i
        then 1 else 0 := by
  rw [(inDegree_and_outDegree_middleDigraph_eq (by omega) (by omega) v).1,
    parityFactor_of_odd hodd, ite_one_zero_or]

/-- Vertex out-degree formula in `H_k(n - 1)` for odd `k ≥ 3` and `n ≥ 3`. -/
theorem outDegree_middleDigraph_odd {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k) (hn : 3 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (middleDigraph k n).outDegree v =
      if vertexPseudoweight v = (k : ℚ) * ((n : ℚ) - (1 : ℚ)) / (2 : ℚ) ∨
          ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)),
            vertexPseudoweight v = (k : ℚ) * n / (2 : ℚ) - i
        then 1 else 0 := by
  rw [(inDegree_and_outDegree_middleDigraph_eq (by omega) (by omega) v).2,
    parityFactor_of_odd hodd, ite_one_zero_or]

/-- Vertex in-degree formula in `H_k(n - 1)` for even `k ≥ 3` and `n ≥ 3`. -/
theorem inDegree_middleDigraph_even {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (heven : Even k) (hn : 3 ≤ n)
    (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (middleDigraph k n).inDegree v =
      if vertexPseudoweight v = (k : ℚ) * ((n : ℚ) - (1 : ℚ)) / (2 : ℚ) then 2
      else if ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)),
          vertexPseudoweight v = (k : ℚ) * n / (2 : ℚ) - i
        then 1 else 0 := by
  rw [(inDegree_and_outDegree_middleDigraph_eq (by omega) (by omega) v).1,
    parityFactor_of_even heven]

/-- Vertex out-degree formula in `H_k(n - 1)` for even `k ≥ 3` and `n ≥ 3`. -/
theorem outDegree_middleDigraph_even {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (heven : Even k)
    (hn : 3 ≤ n) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (middleDigraph k n).outDegree v =
      if vertexPseudoweight v = (k : ℚ) * ((n : ℚ) - (1 : ℚ)) / (2 : ℚ) then 2
      else if ∃ i ∈ Finset.Icc (1 : ℕ) (k - (1 : ℕ)),
          vertexPseudoweight v = (k : ℚ) * n / (2 : ℚ) - i
        then 1 else 0 := by
  rw [(inDegree_and_outDegree_middleDigraph_eq (by omega) (by omega) v).2,
    parityFactor_of_even heven]

/-- Every vertex in `H_k(n - 1)` has in-degree equal to out-degree (`k ≥ 3`, `n ≥ 3`). -/
theorem isBalanced_middleDigraph {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 3 ≤ n) :
    (middleDigraph k n).IsBalanced := by
  rw [Digraph.isBalanced_iff]
  intro v
  rcases Nat.even_or_odd k with heven | hodd
  · rw [inDegree_middleDigraph_even hk heven hn, outDegree_middleDigraph_even hk heven hn]
  · rw [inDegree_middleDigraph_odd hk hodd hn, outDegree_middleDigraph_odd hk hodd hn]

/-- For odd `k ≥ 3` and `n ≥ 3`, every vertex in `H_k(n - 1)` has in-degree at most `1`. -/
theorem inDegree_middleDigraph_le_one_of_odd {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k)
    (hn : 3 ≤ n) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (middleDigraph k n).inDegree v ≤ 1 := by
  rw [inDegree_middleDigraph_odd hk hodd hn]; split_ifs <;> omega

/-- For odd `k ≥ 3` and `n ≥ 3`, every vertex in `H_k(n - 1)` has out-degree at most `1`. -/
theorem outDegree_middleDigraph_le_one_of_odd {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k)
    (hn : 3 ≤ n) (v : DeBruijnVertex (ZMod k) (n - 1)) :
    (middleDigraph k n).outDegree v ≤ 1 := by
  rw [outDegree_middleDigraph_odd hk hodd hn]; split_ifs <;> omega

/-- For `n ≥ 2`, the target vertex of an `n`-tuple `a` equals the source vertex of
`cyclicShift 1 a`. -/
theorem edgeTarget_eq_edgeSource_cyclicShift_one {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → α) :
    edgeTarget a = edgeSource (cyclicShift 1 a) := by
  have : NeZero n := ⟨by omega⟩
  apply (DeBruijnVertex.equivTuple α (n - 1)).injective; ext i
  rw [equivTuple_edgeTarget, equivTuple_edgeSource, cyclicShift_apply_mod]
  exact congrArg a (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)

private lemma isBalanced_subdigraphOfEdges_necklacePreimage {α : Type*} [Fintype α] {n : ℕ}
    (hn : 2 ≤ n) (T : Set (Necklace α n)) :
    (subdigraphOfEdges {b : Fin n → α | Necklace.mk b ∈ T}).IsBalanced := by
  rw [Digraph.isBalanced_iff]; intro v
  let E : Set (Fin n → α) := {b : Fin n → α | Necklace.mk b ∈ T}
  rw [(inDegree_subdigraphOfEdges hn E v).1, (outDegree_subdigraphOfEdges hn E v).1]
  have himg : {d ∈ E | edgeSource d = v} = (cyclicShift 1) '' {b ∈ E | edgeTarget b = v} := by
    ext d; simp only [E, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hdT, rfl⟩
      have hsh : cyclicShift 1 (cyclicShift (n - 1) d) = d := by
        rw [← cyclicShift_add, show 1 + (n - 1) = n by omega, cyclicShift_self]
      refine ⟨cyclicShift (n - 1) d, ⟨?_, ?_⟩, hsh⟩
      · rwa [← necklace_mk_cyclicShift 1 (cyclicShift (n - 1) d), hsh]
      · rw [edgeTarget_eq_edgeSource_cyclicShift_one hn, hsh]
    · rintro ⟨b, ⟨hbT, rfl⟩, rfl⟩
      exact ⟨by rwa [necklace_mk_cyclicShift], (edgeTarget_eq_edgeSource_cyclicShift_one hn b).symm⟩
  rw [himg, Set.ncard_image_of_injective _ (cyclicShift_injective 1)]

/-- Every cyclic-shift circuit `C : Necklace α n` (`n ≥ 2`) induces a balanced subdigraph. -/
theorem isBalanced_subdigraphOfEdges_circuitEdges {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (C : Necklace α n) :
    (subdigraphOfEdges (circuitEdges C)).IsBalanced := by
  have heq : circuitEdges C = {b : Fin n → α | Necklace.mk b ∈ ({C} : Set (Necklace α n))} := by
    ext b; simp
  exact heq ▸ isBalanced_subdigraphOfEdges_necklacePreimage hn {C}

/-- Every cyclic-shift circuit `C : Necklace α n` (`n ≥ 2`) induces an Eulerian subdigraph. -/
theorem isEulerianDigraph_subdigraphOfEdges_circuitEdges {α : Type*} [Fintype α] {n : ℕ}
    (hn : 2 ≤ n) (C : Necklace α n) :
    IsEulerianDigraph (subdigraphOfEdges (circuitEdges C)) := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  have hbal := isBalanced_subdigraphOfEdges_circuitEdges hn (Necklace.mk a)
  rw [isEulerianDigraph_iff]
  refine ⟨hbal, edgeSource a, (Digraph.exists_closed_isEulerianTrail_iff _ _).mpr ⟨hbal, ?_⟩⟩
  intro u hu; rw [← hbal.reflTransGen_iff_reachable]
  have hwalk : ∀ r : ℕ, ReflTransGen (subdigraphOfEdges (circuitEdges (Necklace.mk a))).Adj
      (edgeSource a) (edgeSource (cyclicShift r a)) := by
    intro r; induction r with
    | zero => rw [cyclicShift_zero]
    | succ r ih =>
      refine ih.tail ((subdigraphOfEdges_adj _ _ _).mpr
        ⟨cyclicShift r a, mem_circuitEdges_iff.mpr (necklace_mk_cyclicShift r a), rfl, ?_⟩)
      rw [edgeTarget_eq_edgeSource_cyclicShift_one hn, ← cyclicShift_add, add_comm]
  rw [Digraph.isActive_iff] at hu
  simp only [subdigraphOfEdges_adj] at hu
  rcases hu with ⟨w, ⟨b, hb, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩⟩
  · obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (mem_circuitEdges_iff.mp hb).symm
    exact hwalk r
  · obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (mem_circuitEdges_iff.mp hb).symm
    rw [edgeTarget_eq_edgeSource_cyclicShift_one hn, ← cyclicShift_add, add_comm]
    exact hwalk (r + 1)

/-- If `a ∈ middlePseudoweightEdges k n`, every edge of `[a]` lies in `middlePseudoweightEdges k n`
and `[a]` has period dividing `n`. -/
theorem circuitEdges_subset_middlePseudoweightEdges {k n : ℕ} {a : Fin n → ZMod k}
    (ha : a ∈ middlePseudoweightEdges k n) :
    circuitEdges (Necklace.mk a) ⊆ middlePseudoweightEdges k n ∧
      circuitPeriod (Necklace.mk a) ∣ n := by
  refine ⟨fun b hb ↦ ?_, circuitPeriod_dvd_len (Necklace.mk a)⟩
  obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (mem_circuitEdges_iff.mp hb).symm
  rw [mem_middlePseudoweightEdges_iff] at ha ⊢
  rw [pseudoweight_cyclicShift, ha]

/-- Every cyclic-shift circuit `C : Necklace α n` has nonempty edge set `circuitEdges C`. -/
theorem circuitEdges_nonempty {α : Type*} {n : ℕ} (C : Necklace α n) :
    (circuitEdges C).Nonempty := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  exact ⟨a, mem_circuitEdges_iff.mpr rfl⟩

/-- Distinct cyclic-shift circuits have disjoint edge sets. -/
theorem disjoint_circuitEdges_of_ne {α : Type*} {n : ℕ} {C₁ C₂ : Necklace α n} (hne : C₁ ≠ C₂) :
    Disjoint (circuitEdges C₁) (circuitEdges C₂) :=
  Set.disjoint_left.mpr fun _ ha₁ ha₂ ↦
    hne ((mem_circuitEdges_iff.mp ha₁).symm.trans (mem_circuitEdges_iff.mp ha₂))

/-- The circuits in `\mathcal{C}_k(n - 1)` partition `middlePseudoweightEdges k n`. -/
theorem biUnion_circuitEdges_middleCircuits (k n : ℕ) :
    (⋃ C ∈ middleCircuits k n, circuitEdges C) = middlePseudoweightEdges k n := by
  ext b
  simp only [Set.mem_iUnion, exists_prop, mem_middleCircuits_iff, mem_circuitEdges_iff]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hba⟩ ↦
    (circuitEdges_subset_middlePseudoweightEdges ha).1 (mem_circuitEdges_iff.mpr hba),
    fun hb ↦ ⟨Necklace.mk b, ⟨b, hb, rfl⟩, rfl⟩⟩

/-- For odd `k ≥ 3` and `n ≥ 3`, distinct circuits in `\mathcal{C}_k(n - 1)` are vertex-disjoint. -/
theorem disjoint_circuitVertices_of_ne_odd {k n : ℕ} (hk : 3 ≤ k) (hodd : Odd k) (hn : 3 ≤ n)
    {C₁ C₂ : Necklace (ZMod k) n} (hC₁ : C₁ ∈ middleCircuits k n) (hC₂ : C₂ ∈ middleCircuits k n)
    (hne : C₁ ≠ C₂) :
    Disjoint (circuitVertices C₁) (circuitVertices C₂) := by
  have : NeZero k := ⟨by omega⟩
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_circuitVertices_iff] at hv₁ hv₂
  rw [mem_middleCircuits_iff] at hC₁ hC₂
  obtain ⟨a₁, ha₁, rfl⟩ := hv₁
  obtain ⟨a₂, ha₂, hv_eq⟩ := hv₂
  obtain ⟨b₁, hb₁, rfl⟩ := hC₁
  obtain ⟨b₂, hb₂, rfl⟩ := hC₂
  have ha₁_mid := (circuitEdges_subset_middlePseudoweightEdges hb₁).1 ha₁
  have ha₂_mid := (circuitEdges_subset_middlePseudoweightEdges hb₂).1 ha₂
  have ha_ne : a₁ ≠ a₂ := fun h ↦
    Set.disjoint_left.mp (disjoint_circuitEdges_of_ne hne) ha₁ (h ▸ ha₂)
  have hsrc : edgeSource a₂ = edgeSource a₁ := by rw [edgeSource_def, edgeSource_def, hv_eq]
  have hpair : ({a₁, a₂} : Set (Fin n → ZMod k)) ⊆
      {a ∈ middlePseudoweightEdges k n | edgeSource a = edgeSource a₁} := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact ⟨ha₁_mid, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx']; exact ⟨ha₂_mid, hsrc⟩
  have hle := Set.ncard_le_ncard hpair (Set.toFinite _)
  rw [Set.ncard_pair ha_ne, ← (outDegree_subdigraphOfEdges (by omega : 2 ≤ n) _ _).1,
    ← middleDigraph_def] at hle
  have hle1 := outDegree_middleDigraph_le_one_of_odd hk hodd hn (edgeSource a₁)
  omega

private lemma closed_cyclicShift_of_balanced_subset_middle {k n : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) {S : Set (Fin n → ZMod k)}
    (hS_sub : S ⊆ middlePseudoweightEdges k n) (hbal : (subdigraphOfEdges S).IsBalanced) :
    ∀ a ∈ S, circuitEdges (Necklace.mk a) ⊆ S := by
  have hstep : ∀ b ∈ S, cyclicShift 1 b ∈ S := by
    intro b hb
    let v := edgeTarget b
    have hin_pos : 1 ≤ (subdigraphOfEdges S).inDegree v := by
      rw [(inDegree_subdigraphOfEdges (by omega : 2 ≤ n) S v).1]
      have hsub_b : ({b} : Set (Fin n → ZMod k)) ⊆ {a ∈ S | edgeTarget a = v} := fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]; exact ⟨hb, rfl⟩
      exact (Set.ncard_singleton b).symm.trans_le (Set.ncard_le_ncard hsub_b (Set.toFinite _))
    have hout_pos : 0 < {d ∈ S | edgeSource d = v}.ncard := by
      rw [← (outDegree_subdigraphOfEdges (by omega : 2 ≤ n) S v).1, ← hbal.inDegree_eq_outDegree v]
      omega
    obtain ⟨d, hdS, hd_src⟩ := (Set.ncard_pos (Set.toFinite _)).mp hout_pos
    have hb1_mid : cyclicShift 1 b ∈ middlePseudoweightEdges k n := by
      rw [mem_middlePseudoweightEdges_iff, pseudoweight_cyclicShift]
      exact mem_middlePseudoweightEdges_iff.mp (hS_sub hb)
    have hb1_src : edgeSource (cyclicShift 1 b) = v :=
      (edgeTarget_eq_edgeSource_cyclicShift_one (by omega : 2 ≤ n) b).symm
    have hd_eq : d = cyclicShift 1 b := by
      by_contra hne
      have hpair : ({d, cyclicShift 1 b} : Set (Fin n → ZMod k)) ⊆
          {e ∈ middlePseudoweightEdges k n | edgeSource e = v} := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact ⟨hS_sub hdS, hd_src⟩
        · rw [Set.mem_singleton_iff.mp hx']; exact ⟨hb1_mid, hb1_src⟩
      have hle := Set.ncard_le_ncard hpair (Set.toFinite _)
      rw [Set.ncard_pair hne, ← (outDegree_subdigraphOfEdges (by omega : 2 ≤ n) _ v).1,
        ← middleDigraph_def] at hle
      have hle1 := outDegree_middleDigraph_le_one_of_odd hk hodd hn v
      omega
    exact hd_eq ▸ hdS
  have hiter : ∀ (r : ℕ) {a : Fin n → ZMod k}, a ∈ S → cyclicShift r a ∈ S := by
    intro r; induction r with
    | zero => intro a ha; simpa using ha
    | succ r ih => intro a ha; rw [Nat.add_comm r 1, cyclicShift_add]; exact hstep _ (ih ha)
  intro a ha b hb
  obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (mem_circuitEdges_iff.mp hb).symm
  exact hiter r ha

/-- For odd `k ≥ 3` and `n ≥ 3`, `\mathcal{C}_k(n - 1)` is the unique partition of
`middlePseudoweightEdges k n` into nonempty Eulerian edge sets. -/
theorem eq_image_circuitEdges_middleCircuits_of_partition {k n : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) {P : Set (Set (Fin n → ZMod k))}
    (hcov : ⋃₀ P = middlePseudoweightEdges k n) (hne : ∀ S ∈ P, S.Nonempty)
    (heul : ∀ S ∈ P, IsEulerianDigraph (subdigraphOfEdges S)) :
    P = circuitEdges '' middleCircuits k n := by
  have hsingle : ∀ S ∈ P, ∀ a₀ ∈ S, S = circuitEdges (Necklace.mk a₀) := by
    intro S hSP a₀ ha₀
    have hS_sub : S ⊆ middlePseudoweightEdges k n := hcov ▸ Set.subset_sUnion_of_mem hSP
    obtain ⟨hbal, v₀, p, hp⟩ := isEulerianDigraph_iff.mp (heul S hSP)
    have hclosed := closed_cyclicShift_of_balanced_subset_middle hk hodd hn hS_sub hbal
    refine Set.Subset.antisymm (fun b hb ↦ ?_) (hclosed a₀ ha₀)
    by_contra hb_not
    let C₀ := Necklace.mk a₀
    have hC₀ : C₀ ∈ middleCircuits k n := mem_middleCircuits_iff.mpr ⟨a₀, hS_sub ha₀, rfl⟩
    let V₀ : Set (DeBruijnVertex (ZMod k) (n - 1)) :=
      {u | DeBruijnVertex.equivTuple (ZMod k) (n - 1) u ∈ circuitVertices C₀}
    have hsrc_mem_self : ∀ d : Fin n → ZMod k,
        DeBruijnVertex.equivTuple (ZMod k) (n - 1) (edgeSource d) ∈
          circuitVertices (Necklace.mk d) := fun d ↦
      mem_circuitVertices_iff.mpr
        ⟨d, mem_circuitEdges_iff.mpr rfl, by ext i; exact (equivTuple_edgeSource d i).symm⟩
    have hends : ∀ e ∈ S, (edgeSource e ∈ V₀ ↔ edgeTarget e ∈ V₀) := by
      intro e heS
      by_cases heC : e ∈ circuitEdges C₀
      · have he_eq : Necklace.mk e = C₀ := mem_circuitEdges_iff.mp heC
        have hs : edgeSource e ∈ V₀ := by dsimp [V₀]; rw [← he_eq]; exact hsrc_mem_self e
        have ht : edgeTarget e ∈ V₀ := by
          dsimp [V₀]
          rw [edgeTarget_eq_edgeSource_cyclicShift_one (by omega : 2 ≤ n), ← he_eq,
            ← necklace_mk_cyclicShift 1 e]
          exact hsrc_mem_self (cyclicShift 1 e)
        exact iff_of_true hs ht
      · have hdisj := disjoint_circuitVertices_of_ne_odd hk hodd hn hC₀
          (mem_middleCircuits_iff.mpr ⟨e, hS_sub heS, rfl⟩)
          (fun h ↦ heC (mem_circuitEdges_iff.mpr h.symm))
        have hs : edgeSource e ∉ V₀ := fun hsV ↦
          Set.disjoint_left.mp hdisj hsV (hsrc_mem_self e)
        have ht : edgeTarget e ∉ V₀ := by
          rw [edgeTarget_eq_edgeSource_cyclicShift_one (by omega : 2 ≤ n)]
          exact fun htV ↦ Set.disjoint_left.mp hdisj htV
            (by rw [← necklace_mk_cyclicShift 1 e]; exact hsrc_mem_self (cyclicShift 1 e))
        exact iff_of_false hs ht
    have htrap : ∀ {x y : DeBruijnVertex (ZMod k) (n - 1)},
        (subdigraphOfEdges S).toSimpleGraphInclusive.Reachable x y → x ∈ V₀ → y ∈ V₀ := by
      intro x y hr hx; obtain ⟨w⟩ := hr
      induction w with
      | nil => exact hx
      | @cons u z _ hadj _ ih =>
        have hadj' := hadj.2
        simp only [subdigraphOfEdges_adj] at hadj'
        rcases hadj' with ⟨e, heS, rfl, rfl⟩ | ⟨e, heS, rfl, rfl⟩
        exacts [ih ((hends e heS).mp hx), ih ((hends e heS).mpr hx)]
    have ha₀_act : (subdigraphOfEdges S).IsActive (edgeSource a₀) :=
      .of_adj_left ((subdigraphOfEdges_adj _ _ _).mpr ⟨a₀, ha₀, rfl, rfl⟩)
    have hb_act : (subdigraphOfEdges S).IsActive (edgeSource b) :=
      .of_adj_left ((subdigraphOfEdges_adj _ _ _).mpr ⟨b, hb, rfl, rfl⟩)
    have hreach := (hp.reachable_of_isActive ha₀_act).symm.trans (hp.reachable_of_isActive hb_act)
    have hb_V : edgeSource b ∈ V₀ := htrap hreach (hsrc_mem_self a₀)
    have hdisj := disjoint_circuitVertices_of_ne_odd hk hodd hn hC₀
      (mem_middleCircuits_iff.mpr ⟨b, hS_sub hb, rfl⟩)
      (fun h ↦ hb_not (mem_circuitEdges_iff.mpr h.symm))
    exact Set.disjoint_left.mp hdisj hb_V (hsrc_mem_self b)
  ext S; simp only [Set.mem_image]
  constructor
  · intro hSP
    obtain ⟨a₀, ha₀⟩ := hne S hSP
    have hS_sub : S ⊆ middlePseudoweightEdges k n := hcov ▸ Set.subset_sUnion_of_mem hSP
    exact ⟨Necklace.mk a₀, mem_middleCircuits_iff.mpr ⟨a₀, hS_sub ha₀, rfl⟩,
      (hsingle S hSP a₀ ha₀).symm⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨a, ha_mid, rfl⟩ := mem_middleCircuits_iff.mp hC
    obtain ⟨S, hSP, haS⟩ := Set.mem_sUnion.mp (hcov.symm ▸ ha_mid)
    rwa [← hsingle S hSP a haS]

end MiddleDigraphAndCircuits

/-! ### Section 2.1: Periodicity and negasymmetric tuples in circuits -/

section PeriodicityAndNegasymmetry

private lemma apply_eq_mod_of_add_eq {α : Type*} {n c : ℕ}
    {a : Fin n → α} (ha : ∀ i : Fin n, ∀ h : i.1 + c < n, a i = a ⟨i.1 + c, h⟩) (j : Fin n) :
    a j = a ⟨j.1 % c, Nat.lt_of_le_of_lt (Nat.mod_le j.1 c) j.2⟩ := by
  have hstep : ∀ (t : ℕ) (ht : j.1 % c + c * t < n),
      a ⟨j.1 % c, Nat.lt_of_le_of_lt (Nat.mod_le j.1 c) j.2⟩ = a ⟨j.1 % c + c * t, ht⟩ := by
    intro t; induction t with
    | zero => intro ht; exact congrArg a (Fin.ext (by simp))
    | succ t ih =>
      intro ht
      have ht' : j.1 % c + c * t < n := by rw [Nat.mul_succ] at ht; omega
      have hadd : (j.1 % c + c * t) + c < n := by rw [Nat.mul_succ] at ht; omega
      exact (ih ht').trans ((ha ⟨j.1 % c + c * t, ht'⟩ hadd).trans
        (congrArg a (Fin.ext (by dsimp; rw [Nat.mul_succ]; omega))))
  have heq : j.1 % c + c * (j.1 / c) = j.1 := Nat.mod_add_div j.1 c
  exact (congrArg a (Fin.ext heq.symm)).trans (hstep (j.1 / c) (heq.symm ▸ j.2)).symm

private lemma rev_mod_eq_of_dvd {n c : ℕ} (hc : 0 < c) (hcn : c ∣ n) (j : Fin n) :
    j.rev.1 % c = c - 1 - j.1 % c := by
  obtain ⟨q, rfl⟩ := hcn
  have hd_lt : j.1 / c < q := Nat.div_lt_of_lt_mul (by have := j.2; omega)
  have hdiv := Nat.mod_add_div j.1 c
  have hrm : j.1 % c < c := Nat.mod_lt j.1 hc
  have hrew : c * q - (j.1 + 1) = (c - 1 - j.1 % c) + c * (q - 1 - j.1 / c) := by
    have hmul : c * (q - 1 - j.1 / c) + c * (j.1 / c) + c = c * q := by
      have hq1 : (q - 1 - j.1 / c) + j.1 / c + 1 = q := by omega
      calc c * (q - 1 - j.1 / c) + c * (j.1 / c) + c
        _ = c * ((q - 1 - j.1 / c) + j.1 / c + 1) := by ring
        _ = c * q := by rw [hq1]
    omega
  rw [Fin.val_rev, hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- For `c ∣ n` (`c > 0`, `n > 0`), a `c`-periodic `n`-tuple `a` (`a_i = a_{i + c}`) is
negasymmetric if and only if its length-`c` prefix is negasymmetric. -/
theorem isNegasymmetricTuple_iff_prefix_of_add_eq {k n c : ℕ} (hc : 0 < c) (hn : 0 < n)
    (hcn : c ∣ n) {a : Fin n → ZMod k}
    (ha : ∀ i : Fin n, ∀ h : i.1 + c < n, a i = a ⟨i.1 + c, h⟩) :
    IsNegasymmetricTuple a ↔
      IsNegasymmetricTuple (fun i : Fin c ↦
        a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_dvd hn hcn)⟩) := by
  have hle : c ≤ n := Nat.le_of_dvd hn hcn
  let ac : Fin c → ZMod k := fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
  have hmod : ∀ j : Fin n, a j = ac ⟨j.1 % c, Nat.mod_lt j.1 hc⟩ := fun j ↦
    apply_eq_mod_of_add_eq ha j
  rw [isNegasymmetricTuple_iff_forall, isNegasymmetricTuple_iff_forall]
  constructor
  · intro h i
    let idx : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
    have hi := h idx
    rw [hmod idx, hmod idx.rev] at hi
    have hrm := rev_mod_eq_of_dvd hc hcn idx
    dsimp only [idx] at hi hrm
    simp only [Nat.mod_eq_of_lt i.2] at hi hrm
    exact hi.trans (congrArg Neg.neg (congrArg ac (Fin.ext (by
      dsimp only; rw [hrm, Fin.val_rev]; omega))))
  · intro h j
    rw [hmod j, hmod j.rev]
    refine (h ⟨j.1 % c, Nat.mod_lt j.1 hc⟩).trans (congrArg Neg.neg (congrArg ac (Fin.ext ?_)))
    dsimp only; rw [Fin.val_rev]; dsimp only; rw [rev_mod_eq_of_dvd hc hcn j]
    have := Nat.mod_lt j.1 hc; omega

/-- Equivalent `cyclicShift c a = a` formulation of prefix negasymmetry for `c ∣ n`. -/
theorem isNegasymmetricTuple_iff_prefix_of_cyclicShift_eq {k n c : ℕ} (hc : 0 < c) (hn : 0 < n)
    (hcn : c ∣ n) {a : Fin n → ZMod k} (ha : cyclicShift c a = a) :
    IsNegasymmetricTuple a ↔
      IsNegasymmetricTuple (fun i : Fin c ↦
        a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_dvd hn hcn)⟩) := by
  have : NeZero n := ⟨by omega⟩
  refine isNegasymmetricTuple_iff_prefix_of_add_eq hc hn hcn fun i hi ↦ ?_
  conv_lhs => rw [← ha, cyclicShift_apply_mod]
  exact congrArg a (Fin.ext (Nat.mod_eq_of_lt hi))

/-- If `c` is odd, `c ∣ n`, `a_i = a_{i + c}`, and `a` is negasymmetric (`k ≥ 2`), then the middle
prefix symbol `a_{(c - 1) / 2}` is `0` or (for even `k`) `k / 2`. -/
theorem isHalfSymbol_mid_of_add_eq_odd {k n c : ℕ} (hk : 2 ≤ k) (hc : Odd c) (hn : 0 < n)
    (hcn : c ∣ n) {a : Fin n → ZMod k}
    (ha : ∀ i : Fin n, ∀ h : i.1 + c < n, a i = a ⟨i.1 + c, h⟩)
    (hnega : IsNegasymmetricTuple a) :
    IsHalfSymbol k (a ⟨(c - 1) / 2, by
      have := Odd.pos hc; have := Nat.le_of_dvd hn hcn; omega⟩) := by
  have hc_pos : 0 < c := Odd.pos hc
  have hle : c ≤ n := Nat.le_of_dvd hn hcn
  have hpre := (isNegasymmetricTuple_iff_prefix_of_add_eq hc_pos hn hcn ha).mp hnega
  have hmid := isNegasymmetricTuple_iff_forall.mp hpre ⟨(c - 1) / 2, by omega⟩
  have hrev : (⟨(c - 1) / 2, by omega⟩ : Fin c).rev = ⟨(c - 1) / 2, by omega⟩ := by
    obtain ⟨m, rfl⟩ := hc; ext; simp [Fin.val_rev]; omega
  rw [hrev] at hmid
  exact (isHalfSymbol_iff_eq_neg hk).mpr hmid

/-- A circuit `[a]` is negasymmetric if and only if `-a^R` is a cyclic shift of `a`. -/
theorem isNegasymmetricCircuit_iff_exists_cyclicShift {k n : ℕ} (a : Fin n → ZMod k) :
    IsNegasymmetricCircuit (Necklace.mk a) ↔ ∃ s : ℕ, cyclicShift s a = -tupleReverse a := by
  rw [isNegasymmetricCircuit_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [mem_circuitEdges_iff] at hu hv
    have h1 := congrArg circuitNegReverse hv
    rw [circuitNegReverse_mk, circuitNegReverse_mk, ← huv, hu] at h1
    exact necklace_mk_eq_mk_iff_exists_cyclicShift.mp h1
  · rintro ⟨s, hs⟩
    exact ⟨cyclicShift s a, mem_circuitEdges_iff.mpr (necklace_mk_cyclicShift s a),
      a, mem_circuitEdges_iff.mpr rfl, hs⟩

/-- For `c ∣ n` (`c > 0`, `n > 0`) and `tuplePeriod a ∣ c`, `[a_0, ..., a_{n - 1}]` is a
negasymmetric circuit if and only if `[a_0, ..., a_{c - 1}]` is a negasymmetric circuit. -/
theorem isNegasymmetricCircuit_mk_iff_prefix {k n c : ℕ} (hc : 0 < c) (hn : 0 < n) (hcn : c ∣ n)
    {a : Fin n → ZMod k} (hper : tuplePeriod a ∣ c) :
    IsNegasymmetricCircuit (Necklace.mk a) ↔
      IsNegasymmetricCircuit (Necklace.mk (fun i : Fin c ↦
        a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_dvd hn hcn)⟩)) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero c := ⟨by omega⟩
  have hle : c ≤ n := Nat.le_of_dvd hn hcn
  let ac : Fin c → ZMod k := fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
  have hsh_eq : cyclicShift c a = a := (tuplePeriod_dvd_iff a c).mp hper
  have had : ∀ i : Fin n, ∀ h : i.1 + c < n, a i = a ⟨i.1 + c, h⟩ := fun i hi ↦ by
    conv_lhs => rw [← hsh_eq, cyclicShift_apply_mod]
    exact congrArg a (Fin.ext (Nat.mod_eq_of_lt hi))
  have hmod : ∀ j : Fin n, a j = ac ⟨j.1 % c, Nat.mod_lt j.1 hc⟩ := fun j ↦
    apply_eq_mod_of_add_eq had j
  have hshift_mod : ∀ (s : ℕ) (j : Fin n),
      cyclicShift s a j = cyclicShift s ac ⟨j.1 % c, Nat.mod_lt j.1 hc⟩ := by
    intro s j; rw [cyclicShift_apply_mod, hmod, cyclicShift_apply_mod]
    exact congrArg ac (Fin.ext (by dsimp only; rw [Nat.mod_mod_of_dvd _ hcn, Nat.mod_add_mod]))
  rw [isNegasymmetricCircuit_iff_exists_cyclicShift, isNegasymmetricCircuit_iff_exists_cyclicShift]
  refine exists_congr fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · ext i
    have hi := congrFun hs ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
    rw [hshift_mod s] at hi; simp only [Nat.mod_eq_of_lt i.2] at hi
    refine hi.trans ?_
    simp only [Pi.neg_apply, tupleReverse_apply]; rw [hmod]
    refine congrArg Neg.neg (congrArg ac (Fin.ext ?_))
    have hrm := rev_mod_eq_of_dvd hc hcn ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
    dsimp only at hrm ⊢; rw [Nat.mod_eq_of_lt i.2] at hrm; rw [hrm, Fin.val_rev]; omega
  · ext j
    rw [hshift_mod s j, congrFun hs ⟨j.1 % c, Nat.mod_lt j.1 hc⟩]
    simp only [Pi.neg_apply, tupleReverse_apply]; rw [hmod j.rev]
    refine congrArg Neg.neg (congrArg ac (Fin.ext ?_))
    dsimp only; rw [Fin.val_rev]; dsimp only; rw [rev_mod_eq_of_dvd hc hcn j]
    have := Nat.mod_lt j.1 hc; omega

/-- For `c ∣ n` (`c > 0`, `n > 0`) and `tuplePeriod a ∣ c`, `[a_0, ..., a_{n - 1}]` belongs to
`\mathcal{C}_k(n - 1)` if and only if `[a_0, ..., a_{c - 1}]` belongs to `\mathcal{C}_k(c - 1)`. -/
theorem mem_middleCircuits_mk_iff_prefix {k n c : ℕ} (hc : 0 < c) (hn : 0 < n) (hcn : c ∣ n)
    {a : Fin n → ZMod k} (hper : tuplePeriod a ∣ c) :
    Necklace.mk a ∈ middleCircuits k n ↔
      Necklace.mk (fun i : Fin c ↦
        a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_dvd hn hcn)⟩) ∈ middleCircuits k c := by
  have : NeZero n := ⟨by omega⟩
  have hle : c ≤ n := Nat.le_of_dvd hn hcn
  set ac : Fin c → ZMod k := fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
  have hmc_iff : ∀ {m : ℕ} (b : Fin m → ZMod k),
      Necklace.mk b ∈ middleCircuits k m ↔ pseudoweight b = (k : ℚ) * m / 2 := by
    intro m b; rw [mem_middleCircuits_iff]
    refine ⟨fun ⟨d, hd, hdb⟩ ↦ ?_, fun hb ↦ ⟨b, mem_middlePseudoweightEdges_iff.mpr hb, rfl⟩⟩
    obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp hdb
    rw [pseudoweight_cyclicShift, mem_middlePseudoweightEdges_iff.mp hd]
  rw [hmc_iff, hmc_iff]
  have hsh_eq : cyclicShift c a = a := (tuplePeriod_dvd_iff a c).mp hper
  have had : ∀ i : Fin n, ∀ h : i.1 + c < n, a i = a ⟨i.1 + c, h⟩ := fun i hi ↦ by
    conv_lhs => rw [← hsh_eq, cyclicShift_apply_mod]
    exact congrArg a (Fin.ext (Nat.mod_eq_of_lt hi))
  have hmod : ∀ j : Fin n, a j = ac ⟨j.1 % c, Nat.mod_lt j.1 hc⟩ := fun j ↦
    apply_eq_mod_of_add_eq had j
  obtain ⟨q, hnq⟩ := hcn
  have hq_pos : 0 < q := by nlinarith
  let e : Fin n ≃ Fin q × Fin c :=
    { toFun := fun j ↦ (⟨j.1 / c, Nat.div_lt_of_lt_mul (hnq ▸ j.2)⟩, ⟨j.1 % c, Nat.mod_lt j.1 hc⟩)
      invFun := fun ⟨t, i⟩ ↦ ⟨i.1 + c * t.1, by
        have hmul : c * t.1 + c ≤ c * q := by
          calc c * t.1 + c = c * (t.1 + 1) := by ring
            _ ≤ c * q := Nat.mul_le_mul_left c t.2
        have := i.2; omega⟩
      left_inv := fun j ↦ Fin.ext (Nat.mod_add_div j.1 c)
      right_inv := fun ⟨t, i⟩ ↦ Prod.ext
        (Fin.ext (by dsimp only; rw [Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt i.2, zero_add]))
        (Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2])) }
  have hpw : pseudoweight a = (q : ℚ) * pseudoweight ac := by
    rw [pseudoweight_def, pseudoweight_def]
    simp_rw [hmod]
    have hsum : (∑ j : Fin n, symbolPseudoweight k (ac ⟨j.1 % c, Nat.mod_lt j.1 hc⟩)) =
        ∑ p : Fin q × Fin c, symbolPseudoweight k (ac p.2) :=
      Equiv.sum_comp e (fun p : Fin q × Fin c ↦ symbolPseudoweight k (ac p.2))
    simp only [hsum, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hq_ne : (q : ℚ) ≠ 0 := by positivity
  have hnq_q : (n : ℚ) = (c : ℚ) * q := by exact_mod_cast hnq
  rw [hpw, hnq_q]
  exact ⟨fun h ↦ mul_left_cancel₀ hq_ne (by linarith), fun h ↦ by rw [h]; ring⟩

/-- Combined `H_k(n - 1)` and `H_k(c - 1)` negasymmetric-circuit equivalence for `c ∣ n`. -/
theorem mem_middleCircuits_and_isNegasymmetricCircuit_mk_iff_prefix {k n c : ℕ} (hc : 0 < c)
    (hn : 0 < n) (hcn : c ∣ n) {a : Fin n → ZMod k} (hper : tuplePeriod a ∣ c) :
    (Necklace.mk a ∈ middleCircuits k n ∧ IsNegasymmetricCircuit (Necklace.mk a)) ↔
      (Necklace.mk (fun i : Fin c ↦
          a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_dvd hn hcn)⟩) ∈ middleCircuits k c ∧
        IsNegasymmetricCircuit (Necklace.mk (fun i : Fin c ↦
          a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_dvd hn hcn)⟩))) :=
  and_congr (mem_middleCircuits_mk_iff_prefix hc hn hcn hper)
    (isNegasymmetricCircuit_mk_iff_prefix hc hn hcn hper)

private lemma cyclicShift_neg_tupleReverse_cyclicShift {k n : ℕ} (t : ℕ) (a : Fin n → ZMod k) :
    cyclicShift t (-tupleReverse (cyclicShift t a)) = -tupleReverse a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hin : cyclicShift (t + 1) a = cyclicShift 1 (cyclicShift t a) := by
      rw [add_comm, cyclicShift_add]
    rw [hin, cyclicShift_add t 1, cyclicShift_one_neg_tupleReverse_cyclicShift_one, ih]

/-- If both `a` and `cyclicShift t a` are negasymmetric, then `tuplePeriod a` divides `2 * t`. -/
theorem tuplePeriod_dvd_two_mul_of_isNegasymmetricTuple {k n t : ℕ} {a : Fin n → ZMod k}
    (ha : IsNegasymmetricTuple a) (ht : IsNegasymmetricTuple (cyclicShift t a)) :
    tuplePeriod a ∣ 2 * t := by
  rw [tuplePeriod_dvd_iff]
  have h1 := cyclicShift_neg_tupleReverse_cyclicShift t a
  rwa [← isNegasymmetricTuple_iff.mp ht, ← isNegasymmetricTuple_iff.mp ha, ← cyclicShift_add,
    ← two_mul] at h1

/-- If a circuit `C` contains two distinct negasymmetric `n`-tuples `u ≠ v`, then `circuitPeriod C`
is even, `v` is the half-period cyclic shift of `u`, and `{u, v}` is the set of all negasymmetric
tuples in `C`. -/
theorem even_circuitPeriod_and_eq_halfShift_of_ne {k n : ℕ} {C : Necklace (ZMod k) n}
    {u v : Fin n → ZMod k} (huC : u ∈ circuitEdges C) (hvC : v ∈ circuitEdges C)
    (hu : IsNegasymmetricTuple u) (hv : IsNegasymmetricTuple v) (huv : u ≠ v) :
    Even (circuitPeriod C) ∧ v = cyclicShift (circuitPeriod C / 2) u ∧
      {b ∈ circuitEdges C | IsNegasymmetricTuple b} = {u, v} := by
  rw [mem_circuitEdges_iff] at huC; subst huC; rw [circuitPeriod_mk]
  let c := tuplePeriod u
  have hc_pos : 0 < c := tuplePeriod_pos u
  have hmem_cases : ∀ {b : Fin n → ZMod k}, b ∈ circuitEdges (Necklace.mk u) →
      IsNegasymmetricTuple b → b = u ∨ (Even c ∧ b = cyclicShift (c / 2) u) := by
    intro b hbC hb_nega
    obtain ⟨r, rfl⟩ :=
      necklace_mk_eq_mk_iff_exists_cyclicShift.mp (mem_circuitEdges_iff.mp hbC).symm
    let t := r % c
    have hsh : cyclicShift t u = cyclicShift r u := cyclicShift_mod_tuplePeriod r u
    have ht_lt : t < c := Nat.mod_lt r hc_pos
    obtain ⟨q, hq⟩ := tuplePeriod_dvd_two_mul_of_isNegasymmetricTuple hu (hsh.symm ▸ hb_nega)
    have hq_lt : q < 2 := by nlinarith
    interval_cases q
    · left; rw [← hsh, show t = 0 by omega, cyclicShift_zero]
    · right; refine ⟨⟨t, by omega⟩, ?_⟩; rw [show c / 2 = t by omega, hsh]
  rcases hmem_cases hvC hv with rfl | ⟨heven, hv_eq⟩
  · exact (huv rfl).elim
  · refine ⟨heven, hv_eq, ?_⟩
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hbC, hb_nega⟩ ↦ ?_, ?_⟩
    · rcases hmem_cases hbC hb_nega with rfl | ⟨_, hb_eq⟩
      exacts [.inl rfl, .inr (hb_eq.trans hv_eq.symm)]
    · rintro (rfl | rfl)
      exacts [⟨mem_circuitEdges_iff.mpr rfl, hu⟩, ⟨hvC, hv⟩]

/-- Every cyclic-shift circuit contains at most two negasymmetric `n`-tuples. -/
theorem ncard_isNegasymmetricTuple_circuitEdges_le_two {k n : ℕ} (C : Necklace (ZMod k) n) :
    {b ∈ circuitEdges C | IsNegasymmetricTuple b}.ncard ≤ 2 := by
  set S := {b ∈ circuitEdges C | IsNegasymmetricTuple b}
  by_cases hS : S = ∅
  · rw [hS, Set.ncard_empty]; omega
  · obtain ⟨u, huS⟩ := Set.nonempty_iff_ne_empty.mpr hS
    by_cases hall : ∀ v ∈ S, v = u
    · have hsub : S ⊆ {u} := fun v hv ↦ Set.mem_singleton_iff.mpr (hall v hv)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · push Not at hall; obtain ⟨v, hvS, hvu⟩ := hall
      have hset := (even_circuitPeriod_and_eq_halfShift_of_ne huS.1 hvS.1 huS.2 hvS.2 hvu.symm).2.2
      dsimp only [S]
      rw [hset, Set.ncard_pair hvu.symm]

end PeriodicityAndNegasymmetry

/-! ### Sections 2.4 & 3: Reverse-complementary pairs and enlarged Eulerian digraphs -/

section ReverseComplementaryAndEnlarged

/-- For odd `k ≥ 3` and `n ≥ 3`, if `X` contains `E_k(n - 1)`, is antinegasymmetric, and induces a
balanced subdigraph, then `X \ E_k(n - 1)` is a union of complete non-negasymmetric circuits from
`\mathcal{C}_k(n - 1)`. -/
theorem exists_subset_middleCircuits_diff_of_isBalanced {k n : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) {X : Set (Fin n → ZMod k)}
    (hsub : lowerPseudoweightEdges k n ⊆ X) (hanti : IsAntinegasymmetricSet X)
    (hbal : (subdigraphOfEdges X).IsBalanced) :
    ∃ S ⊆ middleCircuits k n, (∀ C ∈ S, ¬ IsNegasymmetricCircuit C) ∧
      X \ lowerPseudoweightEdges k n = ⋃ C ∈ S, circuitEdges C := by
  set E₀ := lowerPseudoweightEdges k n
  set Y := X \ E₀
  have hY_mid : Y ⊆ middlePseudoweightEdges k n := by
    intro a ⟨haX, haE⟩
    rw [mem_lowerPseudoweightEdges_iff, not_lt] at haE
    rw [mem_middlePseudoweightEdges_iff]
    by_contra hne
    have hgt : (k : ℚ) * n / 2 < pseudoweight a := lt_of_le_of_ne haE (Ne.symm hne)
    have hbE : -tupleReverse a ∈ E₀ := by
      rw [mem_lowerPseudoweightEdges_iff, pseudoweight_neg (by omega), pseudoweight_tupleReverse]
      linarith
    exact isAntinegasymmetricSet_iff.mp hanti a haX (-tupleReverse a) (hsub hbE)
      (by simp [tupleReverse_neg])
  have hY_bal : (subdigraphOfEdges Y).IsBalanced := by
    rw [Digraph.isBalanced_iff]; intro v
    have hunion : E₀ ∪ Y = X := Set.union_sdiff_cancel hsub
    have hdisj0 : Disjoint E₀ Y := disjoint_sdiff_self_right
    obtain ⟨hout, hin⟩ := degree_subdigraphOfEdges_union (by omega : 2 ≤ n) hdisj0 v
    rw [hunion] at hout hin
    have hbalX := hbal.inDegree_eq_outDegree v
    have hbal0 := (isBalanced_lowerDigraph (k := k) (by omega : 2 ≤ n)).inDegree_eq_outDegree v
    rw [lowerDigraph_def] at hbal0
    dsimp only [E₀] at hout hin
    omega
  have hclosed := closed_cyclicShift_of_balanced_subset_middle hk hodd hn hY_mid hY_bal
  refine ⟨Necklace.mk '' Y, ?_, ?_, ?_⟩
  · rintro _ ⟨a, haY, rfl⟩; exact mem_middleCircuits_iff.mpr ⟨a, hY_mid haY, rfl⟩
  · rintro _ ⟨a, haY, rfl⟩ hnega
    obtain ⟨u, huC, v, hvC, huv⟩ := isNegasymmetricCircuit_iff.mp hnega
    exact isAntinegasymmetricSet_iff.mp hanti u (hclosed a haY huC).1 v (hclosed a haY hvC).1 huv
  · ext b; simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
    exact ⟨fun hbY ↦ ⟨Necklace.mk b, ⟨b, hbY, rfl⟩, mem_circuitEdges_iff.mpr rfl⟩,
      fun ⟨_, ⟨a, haY, rfl⟩, hbC⟩ ↦ hclosed a haY hbC⟩

/-- Eulerian specialization of Lemma 2.7 (`Adding_tuples_260814_w_bbl.tex:569–574`): for odd `k ≥ 3`
and `n ≥ 3`,
if `X` contains `E_k(n - 1)`, is antinegasymmetric, and induces an Eulerian subdigraph, then
`X \ E_k(n - 1)` is a union of complete non-negasymmetric circuits from `\mathcal{C}_k(n - 1)`. -/
theorem exists_subset_middleCircuits_diff_of_isEulerianDigraph {k n : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hodd : Odd k) (hn : 3 ≤ n) {X : Set (Fin n → ZMod k)}
    (hsub : lowerPseudoweightEdges k n ⊆ X) (hanti : IsAntinegasymmetricSet X)
    (heul : IsEulerianDigraph (subdigraphOfEdges X)) :
    ∃ S ⊆ middleCircuits k n, (∀ C ∈ S, ¬ IsNegasymmetricCircuit C) ∧
      X \ lowerPseudoweightEdges k n = ⋃ C ∈ S, circuitEdges C :=
  exists_subset_middleCircuits_diff_of_isBalanced hk hodd hn hsub hanti
    (isEulerianDigraph_iff.mp heul).1

/-- Negating a representative of `\mathcal{C}_k(n - 1)` stays in `\mathcal{C}_k(n - 1)` (`k ≥
2`). -/
theorem necklace_mk_neg_mem_middleCircuits {k n : ℕ} (hk : 2 ≤ k) {a : Fin n → ZMod k}
    (ha : Necklace.mk a ∈ middleCircuits k n) :
    Necklace.mk (-a) ∈ middleCircuits k n := by
  obtain ⟨b, hb, hba⟩ := mem_middleCircuits_iff.mp ha
  have ha_mid :=
    (circuitEdges_subset_middlePseudoweightEdges hb).1 (mem_circuitEdges_iff.mpr hba.symm)
  refine mem_middleCircuits_iff.mpr ⟨-a, ?_, rfl⟩
  rw [mem_middlePseudoweightEdges_iff] at ha_mid ⊢
  rw [pseudoweight_neg hk, ha_mid]; ring

/-- The reverse-complementary involution `circuitNegReverse` maps `\mathcal{C}_k(n - 1)` to itself
(`k ≥ 2`). -/
theorem circuitNegReverse_mem_middleCircuits {k n : ℕ} (hk : 2 ≤ k) {C : Necklace (ZMod k) n}
    (hC : C ∈ middleCircuits k n) :
    circuitNegReverse C ∈ middleCircuits k n := by
  obtain ⟨a, ha, rfl⟩ := mem_middleCircuits_iff.mp hC
  rw [circuitNegReverse_mk]
  refine mem_middleCircuits_iff.mpr ⟨-tupleReverse a, ?_, rfl⟩
  rw [mem_middlePseudoweightEdges_iff] at ha ⊢
  rw [pseudoweight_neg hk, pseudoweight_tupleReverse, ha]; ring

/-- A circuit `C` is negasymmetric if and only if it is fixed by `circuitNegReverse`. -/
theorem isNegasymmetricCircuit_iff_circuitNegReverse_eq {k n : ℕ} (C : Necklace (ZMod k) n) :
    IsNegasymmetricCircuit C ↔ circuitNegReverse C = C := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  rw [circuitNegReverse_mk, eq_comm, necklace_mk_eq_mk_iff_exists_cyclicShift,
    isNegasymmetricCircuit_iff_exists_cyclicShift]

/-- `circuitNegReverse C` is negasymmetric if and only if `C` is negasymmetric. -/
theorem isNegasymmetricCircuit_circuitNegReverse_iff {k n : ℕ} (C : Necklace (ZMod k) n) :
    IsNegasymmetricCircuit (circuitNegReverse C) ↔ IsNegasymmetricCircuit C := by
  rw [isNegasymmetricCircuit_iff_circuitNegReverse_eq, circuitNegReverse_circuitNegReverse, eq_comm,
    ← isNegasymmetricCircuit_iff_circuitNegReverse_eq]

/-- If `C` is non-negasymmetric, then `circuitNegReverse C` is also non-negasymmetric and shares
no edges with `C`. -/
theorem disjoint_circuitEdges_circuitNegReverse {k n : ℕ} {C : Necklace (ZMod k) n}
    (hnn : ¬ IsNegasymmetricCircuit C) :
    ¬ IsNegasymmetricCircuit (circuitNegReverse C) ∧
      Disjoint (circuitEdges C) (circuitEdges (circuitNegReverse C)) :=
  ⟨mt (isNegasymmetricCircuit_circuitNegReverse_iff C).mp hnn,
    disjoint_circuitEdges_of_ne fun heq ↦
      hnn ((isNegasymmetricCircuit_iff_circuitNegReverse_eq C).mpr heq.symm)⟩

/-- Every negasymmetric circuit of odd period contains a unique negasymmetric `n`-tuple. -/
theorem existsUnique_isNegasymmetricTuple_of_odd_circuitPeriod {k n : ℕ}
    {C : Necklace (ZMod k) n} (hnega : IsNegasymmetricCircuit C) (hodd : Odd (circuitPeriod C)) :
    ∃! b : Fin n → ZMod k, b ∈ circuitEdges C ∧ IsNegasymmetricTuple b := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  rw [circuitPeriod_mk] at hodd
  obtain ⟨s₀, hs₀⟩ := (isNegasymmetricCircuit_iff_exists_cyclicShift a).mp hnega
  have hex : ∃ m : ℕ, Even m ∧ cyclicShift m a = -tupleReverse a := by
    rcases Nat.even_or_odd s₀ with hev | hod
    · exact ⟨s₀, hev, hs₀⟩
    · refine ⟨s₀ + tuplePeriod a, hod.add_odd hodd, ?_⟩
      rw [cyclicShift_add, (tuplePeriod_dvd_iff a (tuplePeriod a)).mp dvd_rfl, hs₀]
  obtain ⟨m, ⟨r, rfl⟩, hm⟩ := hex
  have hr_nega : IsNegasymmetricTuple (cyclicShift r a) := by
    rw [isNegasymmetricTuple_iff]; apply cyclicShift_injective r
    rw [← cyclicShift_add, hm, ← cyclicShift_neg_tupleReverse_cyclicShift r a]
  have hr_mem : cyclicShift r a ∈ circuitEdges (Necklace.mk a) :=
    mem_circuitEdges_iff.mpr (necklace_mk_cyclicShift r a)
  refine ⟨cyclicShift r a, ⟨hr_mem, hr_nega⟩, fun b ⟨hbC, hb_nega⟩ ↦ ?_⟩
  by_contra hne
  have heven :=
    (even_circuitPeriod_and_eq_halfShift_of_ne hr_mem hbC hr_nega hb_nega (Ne.symm hne)).1
  rw [circuitPeriod_mk] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- Every negasymmetric circuit of odd period has `{b ∈ circuitEdges C | IsNegasymmetricTuple b}`
of cardinality `1`. -/
theorem ncard_isNegasymmetricTuple_of_odd_circuitPeriod {k n : ℕ} {C : Necklace (ZMod k) n}
    (hnega : IsNegasymmetricCircuit C) (hodd : Odd (circuitPeriod C)) :
    {b ∈ circuitEdges C | IsNegasymmetricTuple b}.ncard = 1 := by
  obtain ⟨b₀, hb₀, huniq⟩ := existsUnique_isNegasymmetricTuple_of_odd_circuitPeriod hnega hodd
  have hset : {b ∈ circuitEdges C | IsNegasymmetricTuple b} = {b₀} := by
    ext b; exact ⟨fun hb ↦ Set.mem_singleton_iff.mpr (huniq b hb),
      fun hb ↦ Set.mem_singleton_iff.mp hb ▸ hb₀⟩
  rw [hset, Set.ncard_singleton]

/-- Every odd-period negasymmetric circuit in `\mathcal{C}_k(n - 1)` belongs to
`negaCircuitSet 1 n k`. -/
theorem mem_negaCircuitSet_one_of_odd_circuitPeriod {k n : ℕ} {C : Necklace (ZMod k) n}
    (hC : C ∈ middleCircuits k n) (hnega : IsNegasymmetricCircuit C)
    (hodd : Odd (circuitPeriod C)) :
    C ∈ negaCircuitSet 1 n k :=
  mem_negaCircuitSet_iff.mpr ⟨hC, hnega, ncard_isNegasymmetricTuple_of_odd_circuitPeriod hnega hodd⟩

/-- For `k ≥ 3` and `n ≥ 3`, every enlarged edge set `X` satisfying `IsEnlargedEdgeSet k n X`
induces an Eulerian subdigraph of `B_k(n - 1)`. -/
theorem isEulerianDigraph_of_isEnlargedEdgeSet {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 3 ≤ n)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    IsEulerianDigraph (subdigraphOfEdges X) := by
  rw [isEnlargedEdgeSet_def] at hX
  obtain ⟨T, hT_sub, _, rfl⟩ := hX
  set E₀ := lowerPseudoweightEdges k n
  set U := ⋃ C ∈ T, circuitEdges C
  have hU_pre : U = {b : Fin n → ZMod k | Necklace.mk b ∈ T} := by ext b; simp [U]
  have hU_mid : U ⊆ middlePseudoweightEdges k n := by
    intro b hb; rw [hU_pre, Set.mem_ofPred_eq] at hb
    obtain ⟨a, ha, hba⟩ := mem_middleCircuits_iff.mp (hT_sub _ hb).1
    exact (circuitEdges_subset_middlePseudoweightEdges ha).1 (mem_circuitEdges_iff.mpr hba.symm)
  have hdisj : Disjoint E₀ U := Set.disjoint_left.mpr fun b hb0 hbU ↦ by
    have hlt := mem_lowerPseudoweightEdges_iff.mp hb0
    have heq := mem_middlePseudoweightEdges_iff.mp (hU_mid hbU)
    linarith
  have hU_bal : (subdigraphOfEdges U).IsBalanced :=
    hU_pre ▸ isBalanced_subdigraphOfEdges_necklacePreimage (by omega : 2 ≤ n) T
  have hX_bal : (subdigraphOfEdges (E₀ ∪ U)).IsBalanced := by
    rw [Digraph.isBalanced_iff]; intro v
    obtain ⟨hout, hin⟩ := degree_subdigraphOfEdges_union (by omega : 2 ≤ n) hdisj v
    have h0 := (isBalanced_lowerDigraph (k := k) (by omega : 2 ≤ n)).inDegree_eq_outDegree v
    rw [lowerDigraph_def] at h0
    have h1 := hU_bal.inDegree_eq_outDegree v
    dsimp only [E₀] at *
    rw [hin, hout, h0, h1]
  rw [isEulerianDigraph_iff]
  refine ⟨hX_bal, allOnesVertex k n,
    (Digraph.exists_closed_isEulerianTrail_iff _ _).mpr ⟨hX_bal, ?_⟩⟩
  intro u hu; rw [← hX_bal.reflTransGen_iff_reachable, hX_bal.reflTransGen_comm]
  have hle0 : lowerDigraph k n ≤ subdigraphOfEdges (E₀ ∪ U) := by
    rw [lowerDigraph_def]; exact subdigraphOfEdges_mono Set.subset_union_left
  have hact_cases : (lowerDigraph k n).IsActive u ∨
      ∃ C ∈ T, (subdigraphOfEdges (circuitEdges C)).IsActive u := by
    rw [Digraph.isActive_iff] at hu; simp only [subdigraphOfEdges_adj] at hu
    rcases hu with ⟨w, ⟨e, he0 | heU, rfl, rfl⟩ | ⟨e, he0 | heU, rfl, rfl⟩⟩
    · exact .inl (.of_adj_left ((lowerDigraph_adj _ _ _ _).mpr ⟨e, he0, rfl, rfl⟩))
    · obtain ⟨C, hCT, heC⟩ := Set.mem_iUnion₂.mp heU
      exact .inr ⟨C, hCT, .of_adj_left ((subdigraphOfEdges_adj _ _ _).mpr ⟨e, heC, rfl, rfl⟩)⟩
    · exact .inl (.of_adj_right ((lowerDigraph_adj _ _ _ _).mpr ⟨e, he0, rfl, rfl⟩))
    · obtain ⟨C, hCT, heC⟩ := Set.mem_iUnion₂.mp heU
      exact .inr ⟨C, hCT, .of_adj_right ((subdigraphOfEdges_adj _ _ _).mpr ⟨e, heC, rfl, rfl⟩)⟩
  rcases hact_cases with hu0 | ⟨C, hCT, huC⟩
  · exact ReflTransGen.mono hle0 _ _
      (reflTransGen_lowerDigraph_allOnesVertex hk (by omega)
        ((isActive_lowerDigraph_iff hk (by omega) u).mp hu0))
  · obtain ⟨e, heC⟩ := circuitEdges_nonempty C
    have he_pw : pseudoweight e = (k : ℚ) * n / 2 :=
      mem_middlePseudoweightEdges_iff.mp (hU_mid (Set.mem_biUnion hCT heC))
    have hex_gt : ∃ i₀ : Fin n, (1 : ℚ) < symbolPseudoweight k (e i₀) := by
      by_contra hall; push Not at hall
      have hsum : pseudoweight e ≤ (n : ℚ) := by
        rw [pseudoweight_def]
        exact (Finset.sum_le_sum fun i _ ↦ hall i).trans (by simp)
      have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
      have hn' : (3 : ℚ) ≤ n := by exact_mod_cast hn
      nlinarith
    obtain ⟨i₀, hi₀⟩ := hex_gt
    let b := cyclicShift (i₀.1 + 1) e
    have hbC : b ∈ circuitEdges C := by
      rw [mem_circuitEdges_iff] at heC ⊢; rw [necklace_mk_cyclicShift, heC]
    have hblast : b ⟨n - 1, by omega⟩ = e i₀ := by
      have : NeZero n := ⟨by omega⟩
      dsimp [b]; rw [cyclicShift_apply_mod]
      refine congrArg e (Fin.ext ?_); dsimp only
      rw [show n - 1 + (i₀.1 + 1) = i₀.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
    have hb_src_lt : vertexPseudoweight (edgeSource b) + 1 < (k : ℚ) * n / 2 := by
      have hpw_b : pseudoweight b = (k : ℚ) * n / 2 := by rw [pseudoweight_cyclicShift]; exact he_pw
      rw [pseudoweight_eq_vertexPseudoweight_edgeSource_add (by omega), hblast] at hpw_b
      linarith
    obtain ⟨hC_bal, vC, pC, hpC⟩ :=
      isEulerianDigraph_iff.mp (isEulerianDigraph_subdigraphOfEdges_circuitEdges (by omega) C)
    have hb_act : (subdigraphOfEdges (circuitEdges C)).IsActive (edgeSource b) :=
      .of_adj_left ((subdigraphOfEdges_adj _ _ _).mpr ⟨b, hbC, rfl, rfl⟩)
    have hrt_C : ReflTransGen (subdigraphOfEdges (circuitEdges C)).Adj u (edgeSource b) :=
      hC_bal.reflTransGen_iff_reachable.mpr
        ((hpC.reachable_of_isActive huC).symm.trans (hpC.reachable_of_isActive hb_act))
    have hleC : subdigraphOfEdges (circuitEdges C) ≤ subdigraphOfEdges (E₀ ∪ U) :=
      subdigraphOfEdges_mono ((Set.subset_biUnion_of_mem hCT).trans Set.subset_union_right)
    exact (ReflTransGen.mono hleC _ _ hrt_C).trans
      (ReflTransGen.mono hle0 _ _ (reflTransGen_lowerDigraph_allOnesVertex hk (by omega) hb_src_lt))

/-- For `k ≥ 2`, every enlarged edge set `X` satisfying `IsEnlargedEdgeSet k n X` is
antinegasymmetric. -/
theorem isAntinegasymmetricSet_of_isEnlargedEdgeSet {k n : ℕ} (hk : 2 ≤ k)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    IsAntinegasymmetricSet X := by
  rw [isEnlargedEdgeSet_def] at hX
  obtain ⟨T, hT_sub, hT_pair, rfl⟩ := hX
  rw [isAntinegasymmetricSet_iff]
  intro a ha b hb hab
  have hsum : pseudoweight a + pseudoweight b = (k : ℚ) * n := by
    rw [hab, pseudoweight_neg hk, pseudoweight_tupleReverse]; ring
  have hmid : ∀ x ∈ ⋃ C ∈ T, circuitEdges C, pseudoweight x = (k : ℚ) * n / 2 := by
    intro x hx
    obtain ⟨C, hCT, hxC⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨d, hd, hdx⟩ := mem_middleCircuits_iff.mp (hT_sub C hCT).1
    exact mem_middlePseudoweightEdges_iff.mp
      ((circuitEdges_subset_middlePseudoweightEdges hd).1 (hdx ▸ hxC))
  rcases ha with ha0 | haU
  · rw [mem_lowerPseudoweightEdges_iff] at ha0
    rcases hb with hb0 | hbU
    · rw [mem_lowerPseudoweightEdges_iff] at hb0; linarith
    · linarith [hmid b hbU]
  · have ha_pw := hmid a haU
    rcases hb with hb0 | hbU
    · rw [mem_lowerPseudoweightEdges_iff] at hb0; linarith
    · obtain ⟨C₁, hC₁T, haC₁⟩ := Set.mem_iUnion₂.mp haU
      obtain ⟨C₂, hC₂T, hbC₂⟩ := Set.mem_iUnion₂.mp hbU
      rw [mem_circuitEdges_iff] at haC₁ hbC₂
      have hrev_eq : circuitNegReverse C₂ = C₁ := by rw [← hbC₂, circuitNegReverse_mk, ← hab, haC₁]
      obtain ⟨hC₂_mc, hC₂_nn⟩ := hT_sub C₂ hC₂T
      exact (hT_pair C₂ hC₂_mc hC₂_nn).mp hC₂T (hrev_eq ▸ hC₁T)

/-- For `k ≥ 3` and `n ≥ 1`, every enlarged edge set `X` satisfying `IsEnlargedEdgeSet k n X` is
nonempty. -/
theorem nonempty_of_isEnlargedEdgeSet {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    X.Nonempty := by
  rw [isEnlargedEdgeSet_def] at hX
  obtain ⟨_, _, _, rfl⟩ := hX
  exact (nonempty_lowerPseudoweightEdges hk hn).mono Set.subset_union_left

/-- For `k ≥ 3` and `n ≥ 3`, the canonical enlarged digraph `enlargedDigraph k n` is Eulerian. -/
theorem isEulerianDigraph_enlargedDigraph {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 3 ≤ n) :
    IsEulerianDigraph (enlargedDigraph k n) := by
  rw [enlargedDigraph_def]
  exact isEulerianDigraph_of_isEnlargedEdgeSet hk hn (isEnlargedEdgeSet_enlargedEdgeSet (by omega))

/-- For `k ≥ 2`, the canonical enlarged edge set `enlargedEdgeSet k n` is antinegasymmetric. -/
theorem isAntinegasymmetricSet_enlargedEdgeSet {k n : ℕ} (hk : 2 ≤ k) :
    IsAntinegasymmetricSet (enlargedEdgeSet k n) :=
  isAntinegasymmetricSet_of_isEnlargedEdgeSet hk (isEnlargedEdgeSet_enlargedEdgeSet (by omega))

/-- For `k ≥ 3` and `n ≥ 1`, `enlargedEdgeSet k n` is nonempty. -/
theorem nonempty_enlargedEdgeSet {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (enlargedEdgeSet k n).Nonempty :=
  nonempty_of_isEnlargedEdgeSet hk hn (isEnlargedEdgeSet_enlargedEdgeSet (by omega))

end ReverseComplementaryAndEnlarged

end Papers.arxiv_2603_18646

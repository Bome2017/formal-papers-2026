module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Julien Codsi,
   Matjaž Krnc, Martin Milanič, "Excluding paths and bicliques", arXiv:2607.13995,
   https://arxiv.org/abs/2607.13995. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Treedepth

import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Transitive Closures of Complete Binary Trees ($T^+_k$)

This module formalizes Subsection 2.2, Figure 1, and Proposition 8 of `main.tex`
(`arXiv:2607.13995`) under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2607_13995.BinTreeVert`, `completeBinaryTree`, `denseBinaryTree`: the vertex type,
  complete binary tree $T_k$, and its rooted-forest comparability closure $T^+_k$.
* `Papers.arxiv_2607_13995.universalJoin`: adding a universal vertex to a graph, with
  $\{P_4, K_{2,2}\}$-freeness preservation under disjoint unions and universal vertex addition.
* `Papers.arxiv_2607_13995.denseBinaryTree_inductiveIso`, `prop8a_inductive_def`: inductive
  decomposition of $T^+_k$ as two copies of $T^+_{k-1}$ plus a universal vertex.
* `Papers.arxiv_2607_13995.prop8b_traceable_pathNumber`: traceability and
  $\mathrm{pn}(T^+_k) = |V(T^+_k)| = 2^k - 1$.
* `Papers.arxiv_2607_13995.prop8c_path4_biclique22_free`: $\{P_4, K_{2,2}\}$-freeness of $T^+_k$.
* `Papers.arxiv_2607_13995.prop8d_parameters`:
  $\omega(T^+_k) = \mathrm{pw}(T^+_k) + 1 = \mathrm{td}(T^+_k) = k$.
* `Papers.arxiv_2607_13995.fig1_dense_tree_four`: explicit parameter realization for $T^+_4$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13995`):
* `\label{fig:dense-tree}` (`main.tex` lines 237–291) — `BinTreeVert`, `completeBinaryTree`,
  `denseBinaryTree`, `fig1_dense_tree_four`.
* `\label{prop:dense-trees}`, `\label{P-inductive-def}` (`main.tex` lines 294–318) —
  `denseBinaryTree_inductiveIso`, `prop8a_inductive_def`, `prop8b_traceable_pathNumber`,
  `prop8c_path4_biclique22_free`, `prop8d_parameters`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13995

open SimpleGraph

/-! ### Complete Binary Trees `T_k` -/

/-- Vertices of the complete binary tree of depth `k`. -/
inductive BinTreeVert : ℕ → Type
  | root {k : ℕ} : BinTreeVert (k + 1)
  | left {k : ℕ} : BinTreeVert k → BinTreeVert (k + 1)
  | right {k : ℕ} : BinTreeVert k → BinTreeVert (k + 1)
  deriving DecidableEq

instance instIsEmptyBinTreeVertZero : IsEmpty (BinTreeVert 0) where
  false v := nomatch v

instance instNonemptyBinTreeVertSucc (k : ℕ) : Nonempty (BinTreeVert (k + 1)) :=
  ⟨BinTreeVert.root⟩

private lemma binTreeVert_one_eq_root (v : BinTreeVert 1) : v = .root := by
  rcases v with _ | u | u
  · rfl
  · exact isEmptyElim u
  · exact isEmptyElim u

instance instSubsingletonBinTreeVertOne : Subsingleton (BinTreeVert 1) where
  allEq a b := (binTreeVert_one_eq_root a).trans (binTreeVert_one_eq_root b).symm

/-- Canonical root vertex of `BinTreeVert k` whenever `1 ≤ k`. -/
def BinTreeVert.rootOf : ∀ {k : ℕ}, 1 ≤ k → BinTreeVert k
  | _ + 1, _ => .root

/-- Definitional reduction of `BinTreeVert.rootOf` at successor depth `k + 1`. -/
@[simp] theorem BinTreeVert.rootOf_succ (k : ℕ) (hk : 1 ≤ k + 1) :
    BinTreeVert.rootOf hk = (BinTreeVert.root : BinTreeVert (k + 1)) := by
  rfl

/-- For every `k ≥ 1`, `BinTreeVert k` is nonempty. -/
theorem nonempty_binTreeVert_of_one_le {k : ℕ} (hk : 1 ≤ k) : Nonempty (BinTreeVert k) :=
  ⟨BinTreeVert.rootOf hk⟩

/-- Equivalence decomposing `BinTreeVert (k + 1)` into root plus left/right depth-`k` subtrees. -/
def binTreeVertEquivOptionSum (k : ℕ) :
    BinTreeVert (k + 1) ≃ Option (BinTreeVert k ⊕ BinTreeVert k) where
  toFun
    | .root => none
    | .left u => some (.inl u)
    | .right u => some (.inr u)
  invFun
    | none => .root
    | some (.inl u) => .left u
    | some (.inr u) => .right u
  left_inv := by rintro (_ | u | u) <;> rfl
  right_inv := by rintro (_ | (u | u)) <;> rfl

/-- Reduction of `binTreeVertEquivOptionSum` on `BinTreeVert.root`. -/
@[simp] theorem binTreeVertEquivOptionSum_root (k : ℕ) :
    binTreeVertEquivOptionSum k .root = none := by
  rfl

/-- Reduction of `binTreeVertEquivOptionSum` on `BinTreeVert.left u`. -/
@[simp] theorem binTreeVertEquivOptionSum_left {k : ℕ} (u : BinTreeVert k) :
    binTreeVertEquivOptionSum k (.left u) = some (.inl u) := by
  rfl

/-- Reduction of `binTreeVertEquivOptionSum` on `BinTreeVert.right u`. -/
@[simp] theorem binTreeVertEquivOptionSum_right {k : ℕ} (u : BinTreeVert k) :
    binTreeVertEquivOptionSum k (.right u) = some (.inr u) := by
  rfl

instance instFintypeBinTreeVert : ∀ (k : ℕ), Fintype (BinTreeVert k)
  | 0 => Fintype.ofIsEmpty
  | k + 1 =>
    let _ := instFintypeBinTreeVert k
    Fintype.ofEquiv (Option (BinTreeVert k ⊕ BinTreeVert k))
      (binTreeVertEquivOptionSum k).symm

/-- Number of vertices in a complete binary tree of depth `k` is `2 ^ k - 1`. -/
@[simp] theorem card_binTreeVert (k : ℕ) : Fintype.card (BinTreeVert k) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq := Fintype.card_congr (binTreeVertEquivOptionSum k)
    simp only [Fintype.card_option, Fintype.card_sum, ih] at heq
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [heq, Nat.pow_succ]
    omega

/-- `Nat.card (BinTreeVert k) = 2 ^ k - 1`. -/
theorem natCard_binTreeVert (k : ℕ) : Nat.card (BinTreeVert k) = 2 ^ k - 1 := by
  rw [Nat.card_eq_fintype_card, card_binTreeVert]

private def completeBinaryTreeAdj : ∀ (k : ℕ), BinTreeVert k → BinTreeVert k → Prop
  | 0 => fun _ _ ↦ False
  | k + 1 =>
    match k with
    | 0 => fun _ _ ↦ False
    | m + 1 => fun u v ↦
      match u, v with
      | .root, .left .root => True
      | .root, .right .root => True
      | .left .root, .root => True
      | .right .root, .root => True
      | .left a, .left b => completeBinaryTreeAdj (m + 1) a b
      | .right a, .right b => completeBinaryTreeAdj (m + 1) a b
      | _, _ => False

private lemma completeBinaryTreeAdj_symm :
    ∀ (k : ℕ) {u v : BinTreeVert k},
      completeBinaryTreeAdj k u v → completeBinaryTreeAdj k v u
  | 0, _, _, h => False.elim h
  | 1, _, _, h => False.elim h
  | k + 2, u, v, h => by
    cases u with
    | root =>
      cases v with
      | root => exact False.elim h
      | left b => cases b <;> simp [completeBinaryTreeAdj] at h ⊢
      | right b => cases b <;> simp [completeBinaryTreeAdj] at h ⊢
    | left a =>
      cases v with
      | root => cases a <;> simp [completeBinaryTreeAdj] at h ⊢
      | left b =>
        simp only [completeBinaryTreeAdj] at h ⊢
        exact completeBinaryTreeAdj_symm (k + 1) h
      | right _ => simp [completeBinaryTreeAdj] at h
    | right a =>
      cases v with
      | root => cases a <;> simp [completeBinaryTreeAdj] at h ⊢
      | left _ => simp [completeBinaryTreeAdj] at h
      | right b =>
        simp only [completeBinaryTreeAdj] at h ⊢
        exact completeBinaryTreeAdj_symm (k + 1) h

private lemma completeBinaryTreeAdj_irrefl :
    ∀ (k : ℕ) (u : BinTreeVert k), ¬ completeBinaryTreeAdj k u u
  | 0, u => isEmptyElim u
  | 1, _ => fun h ↦ h
  | k + 2, u => by
    cases u with
    | root => exact fun h ↦ h
    | left a =>
      simp only [completeBinaryTreeAdj]
      exact completeBinaryTreeAdj_irrefl (k + 1) a
    | right a =>
      simp only [completeBinaryTreeAdj]
      exact completeBinaryTreeAdj_irrefl (k + 1) a

/-- The complete binary tree `T_k` of depth `k` on `BinTreeVert k`. -/
def completeBinaryTree : ∀ (k : ℕ), SimpleGraph (BinTreeVert k)
  | 0 => ⊥
  | k + 1 =>
    { Adj := completeBinaryTreeAdj (k + 1)
      symm := ⟨fun _ _ ↦ completeBinaryTreeAdj_symm (k + 1)⟩
      loopless := ⟨completeBinaryTreeAdj_irrefl (k + 1)⟩ }

/-- At depth `0`, `completeBinaryTree 0` is the empty graph `⊥`. -/
@[simp] theorem completeBinaryTree_zero : completeBinaryTree 0 = ⊥ := by
  rfl

/-- The root is not adjacent to itself in `completeBinaryTree (k + 1)`. -/
theorem completeBinaryTree_adj_root_root :
    ∀ (k : ℕ), ¬ (completeBinaryTree (k + 1)).Adj .root .root
  | 0 => fun h ↦ h
  | _ + 1 => fun h ↦ h

/-- Left-subtree adjacency in `completeBinaryTree (k + 1)`. -/
@[simp] theorem completeBinaryTree_adj_left_left :
    ∀ {k : ℕ} (u v : BinTreeVert k),
      (completeBinaryTree (k + 1)).Adj (.left u) (.left v) ↔ (completeBinaryTree k).Adj u v
  | 0, u, _ => isEmptyElim u
  | _ + 1, _, _ => by simp [completeBinaryTree, completeBinaryTreeAdj]

/-- Right-subtree adjacency in `completeBinaryTree (k + 1)`. -/
@[simp] theorem completeBinaryTree_adj_right_right :
    ∀ {k : ℕ} (u v : BinTreeVert k),
      (completeBinaryTree (k + 1)).Adj (.right u) (.right v) ↔ (completeBinaryTree k).Adj u v
  | 0, u, _ => isEmptyElim u
  | _ + 1, _, _ => by simp [completeBinaryTree, completeBinaryTreeAdj]

/-- There are no edges between the left and right subtrees in `completeBinaryTree (k + 1)`. -/
@[simp] theorem completeBinaryTree_adj_left_right :
    ∀ {k : ℕ} (u v : BinTreeVert k),
      ¬ (completeBinaryTree (k + 1)).Adj (.left u) (.right v)
  | 0, u, _ => isEmptyElim u
  | _ + 1, _, _ => by simp [completeBinaryTree, completeBinaryTreeAdj]

/-- There are no edges between the right and left subtrees in `completeBinaryTree (k + 1)`. -/
@[simp] theorem completeBinaryTree_adj_right_left :
    ∀ {k : ℕ} (u v : BinTreeVert k),
      ¬ (completeBinaryTree (k + 1)).Adj (.right u) (.left v)
  | 0, u, _ => isEmptyElim u
  | _ + 1, _, _ => by simp [completeBinaryTree, completeBinaryTreeAdj]

/-- Root-to-left adjacency in `completeBinaryTree (k + 2)`. -/
@[simp] theorem completeBinaryTree_adj_root_left_iff {k : ℕ} (u : BinTreeVert (k + 1)) :
    (completeBinaryTree (k + 2)).Adj .root (.left u) ↔ u = .root := by
  cases u <;> simp [completeBinaryTree, completeBinaryTreeAdj]

/-- Left-to-root adjacency in `completeBinaryTree (k + 2)`. -/
@[simp] theorem completeBinaryTree_adj_left_root_iff {k : ℕ} (u : BinTreeVert (k + 1)) :
    (completeBinaryTree (k + 2)).Adj (.left u) .root ↔ u = .root :=
  ((completeBinaryTree (k + 2)).adj_comm (.left u) .root).trans
    (completeBinaryTree_adj_root_left_iff u)

/-- Root-to-right adjacency in `completeBinaryTree (k + 2)`. -/
@[simp] theorem completeBinaryTree_adj_root_right_iff {k : ℕ} (u : BinTreeVert (k + 1)) :
    (completeBinaryTree (k + 2)).Adj .root (.right u) ↔ u = .root := by
  cases u <;> simp [completeBinaryTree, completeBinaryTreeAdj]

/-- Right-to-root adjacency in `completeBinaryTree (k + 2)`. -/
@[simp] theorem completeBinaryTree_adj_right_root_iff {k : ℕ} (u : BinTreeVert (k + 1)) :
    (completeBinaryTree (k + 2)).Adj (.right u) .root ↔ u = .root :=
  ((completeBinaryTree (k + 2)).adj_comm (.right u) .root).trans
    (completeBinaryTree_adj_root_right_iff u)

private def binTreeParent : ∀ {k : ℕ}, BinTreeVert k → BinTreeVert k
  | _ + 1, .root => .root
  | _ + 1, .left .root => .root
  | _ + 1, .right .root => .root
  | _ + 1, .left (.left w) => .left (binTreeParent (.left w))
  | _ + 1, .left (.right w) => .left (binTreeParent (.right w))
  | _ + 1, .right (.left w) => .right (binTreeParent (.left w))
  | _ + 1, .right (.right w) => .right (binTreeParent (.right w))

private lemma binTreeParent_root (k : ℕ) :
    binTreeParent (.root : BinTreeVert (k + 1)) = .root := rfl

private lemma binTreeParent_left_eq {k : ℕ} (u : BinTreeVert (k + 1)) :
    binTreeParent (.left u) = if u = .root then .root else .left (binTreeParent u) := by
  cases u <;> rfl

private lemma binTreeParent_right_eq {k : ℕ} (u : BinTreeVert (k + 1)) :
    binTreeParent (.right u) = if u = .root then .root else .right (binTreeParent u) := by
  cases u <;> rfl

private lemma completeBinaryTree_eq_graphOfParentMap (k : ℕ) :
    completeBinaryTree (k + 1) = graphOfParentMap binTreeParent := by
  induction k with
  | zero =>
    ext u v
    rw [binTreeVert_one_eq_root u, binTreeVert_one_eq_root v]
    simp
  | succ k ih =>
    ext u v
    rw [graphOfParentMap_adj]
    cases u with
    | root =>
      cases v with
      | root => simp
      | left v =>
        rw [completeBinaryTree_adj_root_left_iff, binTreeParent_root, binTreeParent_left_eq]
        by_cases hv : v = .root <;> simp [hv]
      | right v =>
        rw [completeBinaryTree_adj_root_right_iff, binTreeParent_root, binTreeParent_right_eq]
        by_cases hv : v = .root <;> simp [hv]
    | left u =>
      cases v with
      | root =>
        rw [completeBinaryTree_adj_left_root_iff, binTreeParent_root, binTreeParent_left_eq]
        by_cases hu : u = .root <;> simp [hu]
      | left v =>
        rw [completeBinaryTree_adj_left_left, ih, graphOfParentMap_adj]
        simp only [ne_eq, BinTreeVert.left.injEq, binTreeParent_left_eq]
        by_cases hu : u = .root <;> by_cases hv : v = .root <;>
          simp [hu, hv, binTreeParent_root, eq_comm]
      | right v =>
        simp only [completeBinaryTree_adj_left_right, ne_eq, reduceCtorEq, not_false_eq_true,
          binTreeParent_left_eq, binTreeParent_right_eq, true_and, false_iff, not_or]
        constructor <;> (split_ifs <;> simp)
    | right u =>
      cases v with
      | root =>
        rw [completeBinaryTree_adj_right_root_iff, binTreeParent_root, binTreeParent_right_eq]
        by_cases hu : u = .root <;> simp [hu]
      | left v =>
        simp only [completeBinaryTree_adj_right_left, ne_eq, reduceCtorEq, not_false_eq_true,
          binTreeParent_right_eq, binTreeParent_left_eq, true_and, false_iff, not_or]
        constructor <;> (split_ifs <;> simp)
      | right v =>
        rw [completeBinaryTree_adj_right_right, ih, graphOfParentMap_adj]
        simp only [ne_eq, BinTreeVert.right.injEq, binTreeParent_right_eq]
        by_cases hu : u = .root <;> by_cases hv : v = .root <;>
          simp [hu, hv, binTreeParent_root, eq_comm]

private lemma binTreeParent_iterate_root (k n : ℕ) :
    binTreeParent^[n] (.root : BinTreeVert (k + 1)) = .root := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, binTreeParent_root]

private lemma binTreeParent_iterate_left_of_eq_root {k n : ℕ} {u : BinTreeVert (k + 1)}
    (hu : binTreeParent^[n] u = .root) : binTreeParent^[n + 1] (.left u) = .root := by
  induction n generalizing u with
  | zero => simp_all [binTreeParent_left_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hu ⊢
    by_cases hur : u = .root
    · subst hur
      simp only [binTreeParent_left_eq, ↓reduceIte, binTreeParent_iterate_root]
    · rw [binTreeParent_left_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hur)]; exact ih hu

private lemma binTreeParent_iterate_right_of_eq_root {k n : ℕ} {u : BinTreeVert (k + 1)}
    (hu : binTreeParent^[n] u = .root) : binTreeParent^[n + 1] (.right u) = .root := by
  induction n generalizing u with
  | zero => simp_all [binTreeParent_right_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hu ⊢
    by_cases hur : u = .root
    · subst hur
      simp only [binTreeParent_right_eq, ↓reduceIte, binTreeParent_iterate_root]
    · rw [binTreeParent_right_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hur)]; exact ih hu

private lemma binTreeParent_iterate_depth_eq_root :
    ∀ (k : ℕ) (v : BinTreeVert (k + 1)), binTreeParent^[k] v = .root
  | 0, v => binTreeVert_one_eq_root v
  | k + 1, .root => binTreeParent_iterate_root (k + 1) (k + 1)
  | k + 1, .left u =>
    binTreeParent_iterate_left_of_eq_root (binTreeParent_iterate_depth_eq_root k u)
  | k + 1, .right u =>
    binTreeParent_iterate_right_of_eq_root (binTreeParent_iterate_depth_eq_root k u)

/-- For every `k : ℕ`, `completeBinaryTree (k + 1)` is a tree. -/
theorem isTree_completeBinaryTree_succ (k : ℕ) : (completeBinaryTree (k + 1)).IsTree := by
  rw [completeBinaryTree_eq_graphOfParentMap]
  exact isTree_graphOfParentMap (binTreeParent_root k)
    fun v ↦ ⟨k, binTreeParent_iterate_depth_eq_root k v⟩

/-- `(completeBinaryTree (k + 1), {BinTreeVert.root})` is a rooted forest. -/
theorem isRootedForest_completeBinaryTree_succ (k : ℕ) :
    (completeBinaryTree (k + 1)).IsRootedForest {BinTreeVert.root} :=
  (isTree_completeBinaryTree_succ k).isRootedForest_singleton .root

/-- For every `k ≥ 1`, `(completeBinaryTree k, {BinTreeVert.rootOf hk})` is a rooted forest. -/
theorem isRootedForest_completeBinaryTree :
    ∀ {k : ℕ} (hk : 1 ≤ k), (completeBinaryTree k).IsRootedForest {BinTreeVert.rootOf hk}
  | 0, hk => absurd hk (by omega)
  | k + 1, _ => isRootedForest_completeBinaryTree_succ k

/-! ### Dense Binary Trees `T^+_k` (Transitive Closures) -/

/-- The graph `T^+_k` obtained as the transitive closure of the complete binary tree `T_k`. -/
noncomputable def denseBinaryTree (k : ℕ) (hk : 1 ≤ k) : SimpleGraph (BinTreeVert k) :=
  rootedForestClosure (isRootedForest_completeBinaryTree hk)

/-- Definitional unfolding of `denseBinaryTree`. -/
lemma denseBinaryTree_def (k : ℕ) (hk : 1 ≤ k) :
    denseBinaryTree k hk = rootedForestClosure (isRootedForest_completeBinaryTree hk) := by
  rfl

private lemma forestParent_completeBinaryTree_succ (k : ℕ) :
    (isRootedForest_completeBinaryTree_succ k).forestParent = binTreeParent := by
  let p : {f : BinTreeVert (k + 1) → BinTreeVert (k + 1) //
      f .root = .root ∧ ∀ v, ∃ n, f^[n] v = .root} :=
    ⟨binTreeParent, binTreeParent_root k, fun v ↦ ⟨k, binTreeParent_iterate_depth_eq_root k v⟩⟩
  let T : {G : SimpleGraph (BinTreeVert (k + 1)) // G.IsTree} :=
    (rootedTreeEquivParentMap BinTreeVert.root).symm p
  have hTeq : T.1 = completeBinaryTree (k + 1) :=
    (rootedTreeEquivParentMap_symm_apply BinTreeVert.root p).trans
      (completeBinaryTree_eq_graphOfParentMap k).symm
  have hparT : T.2.rootParent BinTreeVert.root = binTreeParent :=
    congrArg Subtype.val ((rootedTreeEquivParentMap BinTreeVert.root).apply_symm_apply p)
  ext v
  let hF := isRootedForest_completeBinaryTree_succ k
  have hr : hF.rootOf v = BinTreeVert.root := hF.rootOf_mem_roots v
  have hw := ((T.2.rootParent_eq_iff BinTreeVert.root v
    (T.2.rootParent BinTreeVert.root v)).mp rfl)
  rw [hparT, hTeq, ← hr] at hw
  exact (hF.forestParent_eq_iff v (binTreeParent v)).mpr hw

private lemma forestParent_completeBinaryTree (k : ℕ) (hk : 1 ≤ k + 1) :
    (isRootedForest_completeBinaryTree hk).forestParent = binTreeParent :=
  forestParent_completeBinaryTree_succ k

private lemma binTreeParent_iterate_left_mem {k : ℕ} (n : ℕ) (v : BinTreeVert (k + 1)) :
    (∃ w : BinTreeVert (k + 1), binTreeParent^[n] (.left v) = .left w) ∨
      binTreeParent^[n] (.left v) = .root := by
  induction n with
  | zero => exact .inl ⟨v, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨w, hw⟩ | hw
    · rw [hw, binTreeParent_left_eq]
      split_ifs
      · exact .inr rfl
      · exact .inl ⟨binTreeParent w, rfl⟩
    · rw [hw, binTreeParent_root]; exact .inr rfl

private lemma binTreeParent_iterate_right_mem {k : ℕ} (n : ℕ) (v : BinTreeVert (k + 1)) :
    (∃ w : BinTreeVert (k + 1), binTreeParent^[n] (.right v) = .right w) ∨
      binTreeParent^[n] (.right v) = .root := by
  induction n with
  | zero => exact .inl ⟨v, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨w, hw⟩ | hw
    · rw [hw, binTreeParent_right_eq]
      split_ifs
      · exact .inr rfl
      · exact .inl ⟨binTreeParent w, rfl⟩
    · rw [hw, binTreeParent_root]; exact .inr rfl

private lemma binTreeParent_iterate_left_eq_left_iff {k : ℕ} (u v : BinTreeVert (k + 1)) :
    (∃ n : ℕ, binTreeParent^[n] (.left v) = .left u) ↔ (∃ n : ℕ, binTreeParent^[n] v = u) := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero => exact ⟨0, BinTreeVert.left.inj hn⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      by_cases hv : v = .root
      · subst hv
        simp only [binTreeParent_left_eq, ↓reduceIte, binTreeParent_iterate_root] at hn
        nomatch hn
      · rw [binTreeParent_left_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)] at hn
        obtain ⟨j, hj⟩ := ih _ hn
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero => exact ⟨0, congrArg BinTreeVert.left hn⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      by_cases hv : v = .root
      · subst hv; rw [binTreeParent_root, binTreeParent_iterate_root] at hn
        subst hn; exact ⟨0, rfl⟩
      · obtain ⟨j, hj⟩ := ih _ hn
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply, binTreeParent_left_eq,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
        exact hj

private lemma binTreeParent_iterate_right_eq_right_iff {k : ℕ} (u v : BinTreeVert (k + 1)) :
    (∃ n : ℕ, binTreeParent^[n] (.right v) = .right u) ↔ (∃ n : ℕ, binTreeParent^[n] v = u) := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero => exact ⟨0, BinTreeVert.right.inj hn⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      by_cases hv : v = .root
      · subst hv
        simp only [binTreeParent_right_eq, ↓reduceIte, binTreeParent_iterate_root] at hn
        nomatch hn
      · rw [binTreeParent_right_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)] at hn
        obtain ⟨j, hj⟩ := ih _ hn
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero => exact ⟨0, congrArg BinTreeVert.right hn⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      by_cases hv : v = .root
      · subst hv; rw [binTreeParent_root, binTreeParent_iterate_root] at hn
        subst hn; exact ⟨0, rfl⟩
      · obtain ⟨j, hj⟩ := ih _ hn
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply, binTreeParent_right_eq,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
        exact hj

/-- No vertex is adjacent to itself in `denseBinaryTree (k + 1)`. -/
theorem denseBinaryTree_adj_root_root (k : ℕ) (hk : 1 ≤ k + 1) :
    ¬ (denseBinaryTree (k + 1) hk).Adj .root .root :=
  (denseBinaryTree (k + 1) hk).loopless.irrefl .root

private lemma binTreeAncestor_iff {k : ℕ} (hk : 1 ≤ k + 1) (u v : BinTreeVert (k + 1)) :
    (isRootedForest_completeBinaryTree hk).IsForestAncestor u v ↔
      ∃ n : ℕ, binTreeParent^[n] v = u := by
  exact isForestAncestor_iff.trans (by rw [forestParent_completeBinaryTree])

/-- The root is adjacent to every left-subtree vertex in `denseBinaryTree (k + 1)`. -/
@[simp] theorem denseBinaryTree_adj_root_left {k : ℕ} (hk : 1 ≤ k + 1) (u : BinTreeVert k) :
    (denseBinaryTree (k + 1) hk).Adj .root (.left u) := by
  cases k with
  | zero => exact isEmptyElim u
  | succ k =>
    rw [denseBinaryTree_def]
    refine (rootedForestClosure_adj _).mpr ⟨by simp, .inl ?_⟩
    exact (binTreeAncestor_iff hk _ _).mpr
      ⟨k + 1, binTreeParent_iterate_depth_eq_root (k + 1) (.left u)⟩

/-- Every left-subtree vertex is adjacent to the root in `denseBinaryTree (k + 1)`. -/
@[simp] theorem denseBinaryTree_adj_left_root {k : ℕ} (hk : 1 ≤ k + 1) (u : BinTreeVert k) :
    (denseBinaryTree (k + 1) hk).Adj (.left u) .root :=
  (denseBinaryTree_adj_root_left hk u).symm

/-- The root is adjacent to every right-subtree vertex in `denseBinaryTree (k + 1)`. -/
@[simp] theorem denseBinaryTree_adj_root_right {k : ℕ} (hk : 1 ≤ k + 1) (u : BinTreeVert k) :
    (denseBinaryTree (k + 1) hk).Adj .root (.right u) := by
  cases k with
  | zero => exact isEmptyElim u
  | succ k =>
    rw [denseBinaryTree_def]
    refine (rootedForestClosure_adj _).mpr ⟨by simp, .inl ?_⟩
    exact (binTreeAncestor_iff hk _ _).mpr
      ⟨k + 1, binTreeParent_iterate_depth_eq_root (k + 1) (.right u)⟩

/-- Every right-subtree vertex is adjacent to the root in `denseBinaryTree (k + 1)`. -/
@[simp] theorem denseBinaryTree_adj_right_root {k : ℕ} (hk : 1 ≤ k + 1) (u : BinTreeVert k) :
    (denseBinaryTree (k + 1) hk).Adj (.right u) .root :=
  (denseBinaryTree_adj_root_right hk u).symm

/-- Left-subtree adjacency in `denseBinaryTree (k + 2)`. -/
@[simp] theorem denseBinaryTree_adj_left_left {k : ℕ} (hk : 1 ≤ k + 2)
    (u v : BinTreeVert (k + 1)) :
    (denseBinaryTree (k + 2) hk).Adj (.left u) (.left v) ↔
      (denseBinaryTree (k + 1) (Nat.succ_pos k)).Adj u v := by
  simp only [denseBinaryTree_def, rootedForestClosure_adj, ne_eq, BinTreeVert.left.injEq,
    binTreeAncestor_iff, binTreeParent_iterate_left_eq_left_iff]

/-- Right-subtree adjacency in `denseBinaryTree (k + 2)`. -/
@[simp] theorem denseBinaryTree_adj_right_right {k : ℕ} (hk : 1 ≤ k + 2)
    (u v : BinTreeVert (k + 1)) :
    (denseBinaryTree (k + 2) hk).Adj (.right u) (.right v) ↔
      (denseBinaryTree (k + 1) (Nat.succ_pos k)).Adj u v := by
  simp only [denseBinaryTree_def, rootedForestClosure_adj, ne_eq, BinTreeVert.right.injEq,
    binTreeAncestor_iff, binTreeParent_iterate_right_eq_right_iff]

/-- There are no edges between the left and right subtrees in `denseBinaryTree (k + 1)`. -/
@[simp] theorem denseBinaryTree_adj_left_right {k : ℕ} (hk : 1 ≤ k + 1) (u v : BinTreeVert k) :
    ¬ (denseBinaryTree (k + 1) hk).Adj (.left u) (.right v) := by
  cases k with
  | zero => exact isEmptyElim u
  | succ k =>
    rw [denseBinaryTree_def, rootedForestClosure_adj]
    rintro ⟨_, h | h⟩ <;> rw [binTreeAncestor_iff] at h
    · rcases h with ⟨n, hn⟩
      rcases binTreeParent_iterate_right_mem n v with ⟨w, hw⟩ | hw <;>
        rw [hw] at hn <;> nomatch hn
    · rcases h with ⟨n, hn⟩
      rcases binTreeParent_iterate_left_mem n u with ⟨w, hw⟩ | hw <;>
        rw [hw] at hn <;> nomatch hn

/-- There are no edges between the right and left subtrees in `denseBinaryTree (k + 1)`. -/
@[simp] theorem denseBinaryTree_adj_right_left {k : ℕ} (hk : 1 ≤ k + 1) (u v : BinTreeVert k) :
    ¬ (denseBinaryTree (k + 1) hk).Adj (.right u) (.left v) :=
  fun h ↦ denseBinaryTree_adj_left_right hk v u h.symm

/-! ### Universal Vertex Addition and Induced-Subgraph Preservation -/

/-- Graph obtained from `G` by adding a new universal vertex `none`. -/
def universalJoin {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj u v :=
    match u, v with
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
    | _, _ => False
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact G.loopless.irrefl a h⟩

/-- Definitional unfolding of `universalJoin`. -/
lemma universalJoin_def {V : Type*} (G : SimpleGraph V) :
    universalJoin G =
      { Adj := fun u v ↦ match u, v with
          | none, some _ => True
          | some _, none => True
          | some a, some b => G.Adj a b
          | _, _ => False
        symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
        loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact G.loopless.irrefl a h⟩ } := by
  rfl

/-- `none` is not adjacent to `none` in `universalJoin G`. -/
theorem universalJoin_adj_none_none {V : Type*} (G : SimpleGraph V) :
    ¬ (universalJoin G).Adj none none := by
  intro h; exact h

/-- `none` is adjacent to every `some v` in `universalJoin G`. -/
@[simp] theorem universalJoin_adj_none_some {V : Type*} (G : SimpleGraph V) (v : V) :
    (universalJoin G).Adj none (some v) := by
  trivial

/-- Every `some v` is adjacent to `none` in `universalJoin G`. -/
@[simp] theorem universalJoin_adj_some_none {V : Type*} (G : SimpleGraph V) (v : V) :
    (universalJoin G).Adj (some v) none := by
  trivial

/-- Adjacency between `some u` and `some v` in `universalJoin G` agrees with `G.Adj u v`. -/
@[simp] theorem universalJoin_adj_some_some {V : Type*} (G : SimpleGraph V) (u v : V) :
    (universalJoin G).Adj (some u) (some v) ↔ G.Adj u v := by
  rfl

/-- Disjoint union preserves `H`-freeness whenever `H` is connected. -/
theorem isInducedSubgraphFree_sum_iff {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H : SimpleGraph W} (hH : H.Connected) :
    (G₁ ⊕g G₂).IsInducedSubgraphFree H ↔
      G₁.IsInducedSubgraphFree H ∧ G₂.IsInducedSubgraphFree H := by
  refine ⟨fun h ↦ ⟨h.of_embedding Embedding.sumInl, h.of_embedding Embedding.sumInr⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  rw [isInducedSubgraphFree_iff] at h₁ h₂ ⊢
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨w₀⟩ := hH.nonempty
  cases hfw₀ : f w₀ with
  | inl v₀ =>
    have himg : ∀ w : W, ∃ v : V₁, f w = .inl v := fun w ↦ by
      cases hfw : f w with
      | inl v => exact ⟨v, rfl⟩
      | inr u =>
        have hreach : (G₁ ⊕g G₂).Reachable (.inl v₀) (.inr u) := by
          rw [← hfw₀, ← hfw]
          exact (hH w₀ w).map f.toHom
        exact False.elim (not_reachable_sum_inl_inr v₀ u hreach)
    let g : H ↪g G₁ :=
      { toFun := fun w ↦ (himg w).choose
        inj' := fun a b hab ↦ f.injective (((himg a).choose_spec.trans
          (congrArg Sum.inl hab)).trans (himg b).choose_spec.symm)
        map_rel_iff' := fun {a b} ↦ by
          have ha := (himg a).choose_spec
          have hb := (himg b).choose_spec
          calc G₁.Adj (himg a).choose (himg b).choose
              ↔ (G₁ ⊕g G₂).Adj (.inl (himg a).choose) (.inl (himg b).choose) := sum_adj_inl.symm
            _ ↔ (G₁ ⊕g G₂).Adj (f a) (f b) := by rw [← ha, ← hb]
            _ ↔ H.Adj a b := f.map_rel_iff }
    exact h₁.false g
  | inr u₀ =>
    have himg : ∀ w : W, ∃ u : V₂, f w = .inr u := fun w ↦ by
      cases hfw : f w with
      | inl v =>
        have hreach : (G₁ ⊕g G₂).Reachable (.inl v) (.inr u₀) := by
          rw [← hfw, ← hfw₀]
          exact (hH w w₀).map f.toHom
        exact False.elim (not_reachable_sum_inl_inr v u₀ hreach)
      | inr u => exact ⟨u, rfl⟩
    let g : H ↪g G₂ :=
      { toFun := fun w ↦ (himg w).choose
        inj' := fun a b hab ↦ f.injective (((himg a).choose_spec.trans
          (congrArg Sum.inr hab)).trans (himg b).choose_spec.symm)
        map_rel_iff' := fun {a b} ↦ by
          have ha := (himg a).choose_spec
          have hb := (himg b).choose_spec
          calc G₂.Adj (himg a).choose (himg b).choose
              ↔ (G₁ ⊕g G₂).Adj (.inr (himg a).choose) (.inr (himg b).choose) := sum_adj_inr.symm
            _ ↔ (G₁ ⊕g G₂).Adj (f a) (f b) := by rw [← ha, ← hb]
            _ ↔ H.Adj a b := f.map_rel_iff }
    exact h₂.false g

/-- Adding a universal vertex preserves `H`-freeness whenever `H` has no universal vertex. -/
theorem isInducedSubgraphFree_universalJoin_of_no_universal {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hno : ∀ w : W, ¬ H.IsUniversal w)
    (hG : G.IsInducedSubgraphFree H) :
    (universalJoin G).IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_iff] at hG ⊢
  refine ⟨fun f ↦ ?_⟩
  have hsome : ∀ w : W, ∃ v : V, f w = some v := fun w ↦ by
    cases hfw : f w with
    | some v => exact ⟨v, rfl⟩
    | none =>
      exfalso
      refine hno w fun w' hne ↦ ?_
      have hfne : f w' ≠ none := by
        rw [← hfw]
        exact f.injective.ne hne.symm
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hfne
      exact f.map_rel_iff.mp (by rw [hfw, hy]; exact universalJoin_adj_none_some G y)
  let g : H ↪g G :=
    { toFun := fun w ↦ (hsome w).choose
      inj' := fun a b hab ↦ f.injective (((hsome a).choose_spec.trans
        (congrArg some hab)).trans (hsome b).choose_spec.symm)
      map_rel_iff' := fun {a b} ↦ by
        have ha := (hsome a).choose_spec
        have hb := (hsome b).choose_spec
        calc G.Adj (hsome a).choose (hsome b).choose
            ↔ (universalJoin G).Adj (some (hsome a).choose) (some (hsome b).choose) :=
              (universalJoin_adj_some_some G _ _).symm
          _ ↔ (universalJoin G).Adj (f a) (f b) := by rw [← ha, ← hb]
          _ ↔ H.Adj a b := f.map_rel_iff }
  exact hG.false g

private lemma not_isUniversal_pathGraph_four (w : Fin 4) : ¬ (pathGraph 4).IsUniversal w := by
  intro hw
  fin_cases w
  · exact absurd (hw (by decide : (0 : Fin 4) ≠ 2)) (by simp [pathGraph_adj])
  · exact absurd (hw (by decide : (1 : Fin 4) ≠ 3)) (by simp [pathGraph_adj])
  · exact absurd (hw (by decide : (2 : Fin 4) ≠ 0)) (by simp [pathGraph_adj])
  · exact absurd (hw (by decide : (3 : Fin 4) ≠ 1)) (by simp [pathGraph_adj])

private lemma connected_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  have toZero : ∀ x : Fin 2 ⊕ Fin 2,
      (completeBipartiteGraph (Fin 2) (Fin 2)).Reachable x (.inl 0) := by
    rintro (i | j)
    · exact (Adj.reachable (by simp :
        (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl i) (.inr 0))).trans
        (Adj.reachable (by simp :
          (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inr 0) (.inl 0)))
    · exact Adj.reachable (by simp)
  exact (toZero u).trans (toZero v).symm

private lemma not_isUniversal_completeBipartiteGraph_two_two (w : Fin 2 ⊕ Fin 2) :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsUniversal w := by
  intro hw
  rcases w with i | i <;> fin_cases i
  · exact absurd (hw (by decide : (.inl 0 : Fin 2 ⊕ Fin 2) ≠ .inl 1)) (by simp)
  · exact absurd (hw (by decide : (.inl 1 : Fin 2 ⊕ Fin 2) ≠ .inl 0)) (by simp)
  · exact absurd (hw (by decide : (.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1)) (by simp)
  · exact absurd (hw (by decide : (.inr 1 : Fin 2 ⊕ Fin 2) ≠ .inr 0)) (by simp)

/-! ### Inductive Structure, Parameter Identities, and Examples (`T^+_k`) -/

/-- Inductive graph isomorphism between `T^+_k` (`k ≥ 2`) and the graph obtained from
`T^+_{k-1} ⊕g T^+_{k-1}` by adding a universal vertex. -/
noncomputable def denseBinaryTree_inductiveIso :
    ∀ (k : ℕ) (hk : 2 ≤ k),
      denseBinaryTree k (Nat.one_le_of_lt hk) ≃g
        universalJoin
          (denseBinaryTree (k - 1) (Nat.sub_pos_of_lt hk) ⊕g
            denseBinaryTree (k - 1) (Nat.sub_pos_of_lt hk))
  | 0, hk => absurd hk (by omega)
  | 1, hk => absurd hk (by omega)
  | m + 2, _ =>
    { toEquiv := binTreeVertEquivOptionSum (m + 1)
      map_rel_iff' := by
        rintro (_ | u | u) (_ | v | v) <;> simp }

/-- `denseBinaryTree_inductiveIso` maps `root` to `none`. -/
theorem denseBinaryTree_inductiveIso_root {m : ℕ} (hk : 2 ≤ m + 2) :
    denseBinaryTree_inductiveIso (m + 2) hk .root = none := by
  rfl

/-- `denseBinaryTree_inductiveIso` maps `left u` to `some (Sum.inl u)`. -/
theorem denseBinaryTree_inductiveIso_left {m : ℕ} (hk : 2 ≤ m + 2)
    (u : BinTreeVert (m + 1)) :
    denseBinaryTree_inductiveIso (m + 2) hk (.left u) = some (.inl u) := by
  rfl

/-- `denseBinaryTree_inductiveIso` maps `right u` to `some (Sum.inr u)`. -/
theorem denseBinaryTree_inductiveIso_right {m : ℕ} (hk : 2 ≤ m + 2)
    (u : BinTreeVert (m + 1)) :
    denseBinaryTree_inductiveIso (m + 2) hk (.right u) = some (.inr u) := by
  rfl

/-- For `k > 1`, `T^+_k` is isomorphic to the disjoint union of two copies of `T^+_{k-1}` with a
universal vertex added. -/
theorem prop8a_inductive_def {k : ℕ} (hk : 1 < k) :
    Nonempty
      (denseBinaryTree k (Nat.one_le_of_lt hk) ≃g
        universalJoin
          (denseBinaryTree (k - 1) (Nat.sub_pos_of_lt hk) ⊕g
            denseBinaryTree (k - 1) (Nat.sub_pos_of_lt hk))) :=
  ⟨denseBinaryTree_inductiveIso k hk⟩

private lemma isTraceable_universalJoin_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTraceable) (hH : H.IsTraceable) : (universalJoin (G ⊕g H)).IsTraceable := by
  classical
  obtain ⟨u₁, v₁, p, hp⟩ := isTraceable_iff.mp hG
  obtain ⟨u₂, v₂, q, hq⟩ := isTraceable_iff.mp hH
  let fL : G →g universalJoin (G ⊕g H) :=
    { toFun := fun v ↦ some (.inl v)
      map_rel' := fun hadj ↦ (universalJoin_adj_some_some _ _ _).mpr (sum_adj_inl.mpr hadj) }
  let fR : H →g universalJoin (G ⊕g H) :=
    { toFun := fun w ↦ some (.inr w)
      map_rel' := fun hadj ↦ (universalJoin_adj_some_some _ _ _).mpr (sum_adj_inr.mpr hadj) }
  have hfL_apply : ∀ v : V, fL v = some (.inl v) := fun _ ↦ rfl
  have hfR_apply : ∀ w : W, fR w = some (.inr w) := fun _ ↦ rfl
  let p' : (universalJoin (G ⊕g H)).Walk (some (.inl u₁)) (some (.inl v₁)) := p.map fL
  let q' : (universalJoin (G ⊕g H)).Walk (some (.inr u₂)) (some (.inr v₂)) := q.map fR
  let r := p'.append (Walk.cons (universalJoin_adj_some_none (G ⊕g H) (.inl v₁))
    (Walk.cons (universalJoin_adj_none_some (G ⊕g H) (.inr u₂)) q'))
  have hr_supp : r.support = p'.support ++ (none :: q'.support) := by
    simp [r, Walk.support_append, Walk.support_cons]
  have hp'_nodup : p'.support.Nodup := by
    rw [show p'.support = p.support.map fL from Walk.support_map fL p]
    exact hp.isPath.support_nodup.map (fun _ _ h ↦ Sum.inl.inj (Option.some.inj h))
  have hq'_nodup : q'.support.Nodup := by
    rw [show q'.support = q.support.map fR from Walk.support_map fR q]
    exact hq.isPath.support_nodup.map (fun _ _ h ↦ Sum.inr.inj (Option.some.inj h))
  have hr_path : r.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [hr_supp, List.nodup_append]
    refine ⟨hp'_nodup, List.nodup_cons.mpr ⟨?_, hq'_nodup⟩, ?_⟩
    · simp [q', Walk.support_map, hfR_apply]
    · intro x hx
      simp only [p', Walk.support_map, List.mem_map, hfL_apply] at hx
      rcases hx with ⟨a, _, rfl⟩
      simp [q', Walk.support_map, hfR_apply]
  refine isTraceable_iff.mpr ⟨some (.inl u₁), some (.inr v₂), r,
    hr_path.isHamiltonian_of_mem ?_⟩
  rintro (_ | (x | y))
  · rw [hr_supp]; simp
  · rw [hr_supp]
    refine List.mem_append_left _ ?_
    rw [show p'.support = p.support.map fL from Walk.support_map fL p]
    exact List.mem_map_of_mem (hp.mem_support x)
  · rw [hr_supp]
    refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
    rw [show q'.support = q.support.map fR from Walk.support_map fR q]
    exact List.mem_map_of_mem (hq.mem_support y)

/-- For every `k ≥ 1`, `T^+_k` is traceable and has path number and order `2 ^ k - 1`. -/
theorem prop8b_traceable_pathNumber {k : ℕ} (hk : 1 ≤ k) :
    (denseBinaryTree k hk).IsTraceable ∧
      (denseBinaryTree k hk).pathNumber = 2 ^ k - 1 ∧
      Nat.card (BinTreeVert k) = 2 ^ k - 1 := by
  have htrace : ∀ m : ℕ, (denseBinaryTree (m + 1) (Nat.succ_pos m)).IsTraceable := fun m ↦ by
    induction m with
    | zero =>
      classical
      have : Subsingleton (BinTreeVert (0 + 1)) := instSubsingletonBinTreeVertOne
      exact isTraceable_iff.mpr ⟨.root, .root, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩
    | succ m ih =>
      rw [(denseBinaryTree_inductiveIso (m + 2) (by omega)).isTraceable_iff]
      exact isTraceable_universalJoin_sum ih ih
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ht := htrace m
  exact ⟨ht,
    (isTraceable_iff_pathNumber_eq_natCard.mp ht).trans (natCard_binTreeVert (m + 1)),
    natCard_binTreeVert (m + 1)⟩

/-- For every `k ≥ 1`, `T^+_k` is `{P_4, K_{2,2}}`-free. -/
theorem prop8c_path4_biclique22_free {k : ℕ} (hk : 1 ≤ k) :
    (denseBinaryTree k hk).IsInducedSubgraphFree (pathGraph 4) ∧
      (denseBinaryTree k hk).IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  have haux : ∀ m : ℕ,
      (denseBinaryTree (m + 1) (Nat.succ_pos m)).IsInducedSubgraphFree (pathGraph 4) ∧
        (denseBinaryTree (m + 1) (Nat.succ_pos m)).IsInducedSubgraphFree
          (completeBipartiteGraph (Fin 2) (Fin 2)) := fun m ↦ by
    induction m with
    | zero =>
      have : Subsingleton (BinTreeVert (0 + 1)) := instSubsingletonBinTreeVertOne
      simp only [isInducedSubgraphFree_iff]
      refine ⟨⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
      · exact (by decide : (0 : Fin 4) ≠ 1) (f.injective (Subsingleton.elim (f 0) (f 1)))
      · exact Sum.inl_ne_inr (f.injective (Subsingleton.elim (f (.inl 0)) (f (.inr 0))))
    | succ m ih =>
      have e := denseBinaryTree_inductiveIso (m + 2) (by omega)
      rw [e.isInducedSubgraphFree_iff_left, e.isInducedSubgraphFree_iff_left]
      exact ⟨isInducedSubgraphFree_universalJoin_of_no_universal not_isUniversal_pathGraph_four
          ((isInducedSubgraphFree_sum_iff (connected_pathGraph_add_one 3)).mpr ⟨ih.1, ih.1⟩),
        isInducedSubgraphFree_universalJoin_of_no_universal
          not_isUniversal_completeBipartiteGraph_two_two
          ((isInducedSubgraphFree_sum_iff connected_completeBipartiteGraph_two_two).mpr
            ⟨ih.2, ih.2⟩)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact haux m

private def leftSpineVert : ∀ (k : ℕ), Fin k → BinTreeVert k
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => .root
  | k + 1, ⟨i + 1, hi⟩ => .left (leftSpineVert k ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private lemma leftSpineVert_injective : ∀ (k : ℕ), Function.Injective (leftSpineVert k)
  | 0 => fun i ↦ Fin.elim0 i
  | k + 1 => by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ j => simp [leftSpineVert] at h
    | succ i =>
      cases b with
      | zero => simp [leftSpineVert] at h
      | succ j =>
        have hij := leftSpineVert_injective k (BinTreeVert.left.inj h)
        exact Fin.ext (congrArg (·.val + 1) hij)

private lemma isClique_leftSpine :
    ∀ (m : ℕ),
      (denseBinaryTree (m + 1) (Nat.succ_pos m)).IsClique
        ((Finset.univ.image (leftSpineVert (m + 1)) : Finset (BinTreeVert (m + 1))) :
          Set (BinTreeVert (m + 1)))
  | 0 => fun x _ y _ hxy ↦
      False.elim (hxy ((binTreeVert_one_eq_root x).trans (binTreeVert_one_eq_root y).symm))
  | m + 1 => by
    rintro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨⟨a, ha⟩, rfl⟩
    rcases hy with ⟨⟨b, hb⟩, rfl⟩
    cases a with
    | zero =>
      cases b with
      | zero => exact False.elim (hxy rfl)
      | succ j => exact denseBinaryTree_adj_root_left (Nat.succ_pos (m + 1)) _
    | succ i =>
      cases b with
      | zero => exact denseBinaryTree_adj_left_root (Nat.succ_pos (m + 1)) _
      | succ j =>
        refine (denseBinaryTree_adj_left_left (Nat.succ_pos (m + 1)) _ _).mpr ?_
        have hne : leftSpineVert (m + 1) ⟨i, Nat.lt_of_succ_lt_succ ha⟩ ≠
            leftSpineVert (m + 1) ⟨j, Nat.lt_of_succ_lt_succ hb⟩ :=
          fun h ↦ hxy (congrArg BinTreeVert.left h)
        exact isClique_leftSpine m
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hne

private lemma binTree_exists_walk_root_le (k : ℕ) (v : BinTreeVert (k + 1)) :
    ∃ w : (completeBinaryTree (k + 1)).Walk v .root, w.length ≤ k := by
  have hwalk : ∀ (m : ℕ) (x : BinTreeVert (k + 1)),
      binTreeParent^[m] x = .root →
        ∃ w : (completeBinaryTree (k + 1)).Walk x .root, w.length ≤ m := fun m ↦ by
    induction m with
    | zero =>
      intro x hx
      change x = .root at hx
      subst hx
      exact ⟨Walk.nil, le_rfl⟩
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply] at hx
      obtain ⟨w, hw⟩ := ih (binTreeParent x) hx
      by_cases hxp : x = binTreeParent x
      · refine ⟨w.copy hxp.symm rfl, ?_⟩
        rw [Walk.length_copy]
        omega
      · have hadj : (completeBinaryTree (k + 1)).Adj x (binTreeParent x) := by
          rw [completeBinaryTree_eq_graphOfParentMap, graphOfParentMap_adj]
          exact ⟨hxp, .inl rfl⟩
        exact ⟨Walk.cons hadj w, by rw [Walk.length_cons]; omega⟩
  exact hwalk k v (binTreeParent_iterate_depth_eq_root k v)

/-- For every `k ≥ 1`, `ω(T^+_k) = pw(T^+_k) + 1 = td(T^+_k) = k`. -/
theorem prop8d_parameters {k : ℕ} (hk : 1 ≤ k) :
    (denseBinaryTree k hk).cliqueNum = k ∧
      (denseBinaryTree k hk).pathwidth + 1 = k ∧
      (denseBinaryTree k hk).treedepth = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcl : m + 1 ≤ (denseBinaryTree (m + 1) (Nat.succ_pos m)).cliqueNum := by
    have hcard := (isClique_leftSpine m).card_le_cliqueNum
    rwa [Finset.card_image_of_injective _ (leftSpineVert_injective (m + 1)),
      Finset.card_fin] at hcard
  have htd : (denseBinaryTree (m + 1) (Nat.succ_pos m)).treedepth ≤ m + 1 := by
    rw [treedepth_le_iff, hasTreedepthLe_iff]
    refine ⟨completeBinaryTree (m + 1), {BinTreeVert.root},
      isRootedForest_completeBinaryTree_succ m, le_rfl, ?_⟩
    rw [rootedForestDepth_def]
    refine ciSup_le fun v ↦ ?_
    rw [(isRootedForest_completeBinaryTree_succ m).rootOf_mem_roots v]
    obtain ⟨w, hw⟩ := binTree_exists_walk_root_le m v
    exact Nat.add_le_add_right ((SimpleGraph.dist_le w).trans hw) 1
  have h1 := (denseBinaryTree (m + 1) (Nat.succ_pos m)).cliqueNum_le_pathwidth_add_one
  have h2 := (denseBinaryTree (m + 1) (Nat.succ_pos m)).pathwidth_add_one_le_treedepth
  omega

/-- The graph `T^+_4` on 15 vertices satisfies `ω(T^+_4) = 4`, `pw(T^+_4) = 3`,
`td(T^+_4) = 4`, and `pn(T^+_4) = 15`. -/
theorem fig1_dense_tree_four :
    Nat.card (BinTreeVert 4) = 15 ∧
      (denseBinaryTree 4 (by omega)).cliqueNum = 4 ∧
      (denseBinaryTree 4 (by omega)).pathwidth = 3 ∧
      (denseBinaryTree 4 (by omega)).treedepth = 4 ∧
      (denseBinaryTree 4 (by omega)).pathNumber = 15 := by
  obtain ⟨_, hpn, hcard⟩ := prop8b_traceable_pathNumber (k := 4) (by omega)
  obtain ⟨hcl, hpw, htd⟩ := prop8d_parameters (k := 4) (by omega)
  exact ⟨by omega, hcl, by omega, htd, by omega⟩

end Papers.arxiv_2607_13995

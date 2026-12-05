module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sittoni, Emanuele Zangrando, Angelo
   A. Casulli, Nicola Guglielmi, Francesco Tudisco, "Neural-HSS: Hierarchical Semi-Separable
   Neural PDE Solver", arXiv:2602.18248 (v1), https://arxiv.org/abs/2602.18248. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalMatrix

/-!
# Cluster Trees and Block-Diagonal Generators (`arXiv:2602.18248v1`)

Binary cluster trees, balanced and coarsened cluster trees, depth-indexed nodes, leaf index
equivalences, and leaf-indexed block-diagonal matrix constructors for *Neural-HSS: Hierarchical
Semi-Separable Neural PDE Solver* (`arXiv:2602.18248v1`), verified under standard Lean axioms.

## Main declarations

- **Binary tree combinatorics**: `twoPowMul`, `splitLeafEquiv`, `leafParent`, `leafAncestor`,
  `leafAncestor_self`, and `leafAncestor_leafParent`.
- **Cluster trees and index partitions**: `ClusterTree`, `ClusterTree.castDim`,
  `ClusterTree.Leaf`, `ClusterTree.Node`, `ClusterTree.leafSize`, `ClusterTree.indexEquiv`,
  `ClusterTree.IsBalanced`, `ClusterTree.balanced`, `ClusterTree.coarseTree`,
  `ClusterTree.coarseLeafEquiv`, `ClusterTree.nodeIndices`, `ClusterTree.disjoint_nodeIndices`,
  and `ClusterTree.mem_nodeIndices_coarseTree_iff`.
- **Leaf-block matrix constructors**: `ClusterTree.blkDiagSquare` and `ClusterTree.blkDiagCols`.

## Source correspondence

From `arxiv_preprint.tex`:
- `\label{def:Perfect_balance_bt}`: `ClusterTree`, `ClusterTree.IsBalanced`,
  `ClusterTree.balanced`, `ClusterTree.Node`, `ClusterTree.nodeIndices`.
- `\label{def:telesc-decomp}`: `ClusterTree.coarseTree`, `ClusterTree.blkDiagSquare`,
  `ClusterTree.blkDiagCols`.
-/

public section

namespace Papers.arxiv_2602_18248

open scoped Matrix

/-! ### 1. Perfect Binary Tree Indexing on `Fin (2 ^ L)` -/

/-- Doubling identity `2 ^ (L + 1) * r = 2 ^ L * r + 2 ^ L * r` for coarsening dimensions. -/
theorem twoPowMul (L r : ℕ) : 2 ^ (L + 1) * r = 2 ^ L * r + 2 ^ L * r := by
  rw [pow_succ', two_mul, add_mul]

private theorem twoPowSucc (L : ℕ) : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by
  rw [pow_succ', two_mul]

/-- Canonical equivalence splitting `Fin (2 ^ (L + 1))` into left and right `Fin (2 ^ L)` halves. -/
noncomputable def splitLeafEquiv (L : ℕ) : Fin (2 ^ L) ⊕ Fin (2 ^ L) ≃ Fin (2 ^ (L + 1)) :=
  finSumFinEquiv.trans (finCongr (twoPowSucc L).symm)

/-- Parent map merging sibling leaf pairs of `Fin (2 ^ (L + 1))` into `Fin (2 ^ L)`. -/
noncomputable def leafParent : ∀ L : ℕ, Fin (2 ^ (L + 1)) → Fin (2 ^ L)
  | 0, _ => 0
  | L + 1, i =>
    match (splitLeafEquiv (L + 1)).symm i with
    | .inl j => splitLeafEquiv L (.inl (leafParent L j))
    | .inr j => splitLeafEquiv L (.inr (leafParent L j))

@[simp, grind =] theorem leafParent_succ_inl (L : ℕ) (j : Fin (2 ^ (L + 1))) :
    leafParent (L + 1) (splitLeafEquiv (L + 1) (.inl j)) =
      splitLeafEquiv L (.inl (leafParent L j)) := by
  simp [leafParent]

@[simp, grind =] theorem leafParent_succ_inr (L : ℕ) (j : Fin (2 ^ (L + 1))) :
    leafParent (L + 1) (splitLeafEquiv (L + 1) (.inr j)) =
      splitLeafEquiv L (.inr (leafParent L j)) := by
  simp [leafParent]

/-- Ancestor of leaf `i : Fin (2 ^ L)` at depth `ℓ ≤ L`, valued in `Fin (2 ^ ℓ)`. -/
noncomputable def leafAncestor : ∀ {L ℓ : ℕ}, ℓ ≤ L → Fin (2 ^ L) → Fin (2 ^ ℓ)
  | _, 0, _, _ => 0
  | 0, _ + 1, hℓ, _ => absurd hℓ (Nat.not_succ_le_zero _)
  | L + 1, ℓ + 1, hℓ, i =>
    let h' : ℓ ≤ L := Nat.le_of_succ_le_succ hℓ
    match (splitLeafEquiv L).symm i with
    | .inl j => splitLeafEquiv ℓ (.inl (leafAncestor h' j))
    | .inr j => splitLeafEquiv ℓ (.inr (leafAncestor h' j))

@[simp, grind =] theorem leafAncestor_zero {L : ℕ} (hℓ : 0 ≤ L) (i : Fin (2 ^ L)) :
    leafAncestor hℓ i = 0 := by
  cases L <;> rfl

@[simp, grind =] theorem leafAncestor_succ_inl {L ℓ : ℕ} (hℓ : ℓ + 1 ≤ L + 1)
    (j : Fin (2 ^ L)) :
    leafAncestor hℓ (splitLeafEquiv L (.inl j)) =
      splitLeafEquiv ℓ (.inl (leafAncestor (Nat.le_of_succ_le_succ hℓ) j)) := by
  simp [leafAncestor]

@[simp, grind =] theorem leafAncestor_succ_inr {L ℓ : ℕ} (hℓ : ℓ + 1 ≤ L + 1)
    (j : Fin (2 ^ L)) :
    leafAncestor hℓ (splitLeafEquiv L (.inr j)) =
      splitLeafEquiv ℓ (.inr (leafAncestor (Nat.le_of_succ_le_succ hℓ) j)) := by
  simp [leafAncestor]

private theorem finTwoPowZero_eq_zero (i : Fin (2 ^ 0)) : i = 0 :=
  Fin.ext (Nat.lt_one_iff.mp i.2)

/-- At full depth `ℓ = L`, every leaf is its own ancestor. -/
@[simp, grind =] theorem leafAncestor_self : ∀ (L : ℕ) (hℓ : L ≤ L) (i : Fin (2 ^ L)),
    leafAncestor hℓ i = i
  | 0, _, i => (finTwoPowZero_eq_zero i).symm
  | L + 1, hℓ, i => by
    obtain ⟨j | j, rfl⟩ := (splitLeafEquiv L).surjective i
    · simp [leafAncestor_self L]
    · simp [leafAncestor_self L]

/-- Taking the depth-`ℓ` ancestor of `leafParent L i` agrees with the depth-`ℓ` ancestor of `i`. -/
theorem leafAncestor_leafParent : ∀ {L ℓ : ℕ} (hℓ : ℓ ≤ L) (hℓ' : ℓ ≤ L + 1)
    (i : Fin (2 ^ (L + 1))),
    leafAncestor hℓ (leafParent L i) = leafAncestor hℓ' i
  | _, 0, _, _, _ => by simp
  | 0, _ + 1, hℓ, _, _ => absurd hℓ (Nat.not_succ_le_zero _)
  | L + 1, ℓ + 1, hℓ, hℓ', i => by
    obtain ⟨j | j, rfl⟩ := (splitLeafEquiv (L + 1)).surjective i
    · simp [leafAncestor_leafParent (Nat.le_of_succ_le_succ hℓ) (Nat.le_of_succ_le_succ hℓ') j]
    · simp [leafAncestor_leafParent (Nat.le_of_succ_le_succ hℓ) (Nat.le_of_succ_le_succ hℓ') j]

/-! ### 2. Binary Cluster Trees and Leaf Partitions -/

/-- Binary cluster tree of depth `L` partitioning `d` indices `Fin d`. -/
inductive ClusterTree : ℕ → ℕ → Type
  | leaf (d : ℕ) : ClusterTree 0 d
  | split {L d₁ d₂ : ℕ} (left : ClusterTree L d₁) (right : ClusterTree L d₂) :
      ClusterTree (L + 1) (d₁ + d₂)

namespace ClusterTree

/-- Transport a cluster tree along a dimension equality `h : d₁ = d₂`. -/
def castDim {L d₁ d₂ : ℕ} (h : d₁ = d₂) (t : ClusterTree L d₁) : ClusterTree L d₂ := h ▸ t

theorem castDim_def {L d₁ d₂ : ℕ} (h : d₁ = d₂) (t : ClusterTree L d₁) :
    t.castDim h = h ▸ t := by rfl

@[simp, grind =] theorem castDim_rfl {L d : ℕ} (t : ClusterTree L d) : t.castDim rfl = t := by rfl

@[simp, grind =] theorem castDim_castDim {L d₁ d₂ d₃ : ℕ} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃)
    (t : ClusterTree L d₁) : (t.castDim h₁).castDim h₂ = t.castDim (h₁.trans h₂) := by
  subst h₁ h₂; rfl

/-- Leaves of `t : ClusterTree L d`, indexed left-to-right by `Fin (2 ^ L)`. -/
abbrev Leaf {L d : ℕ} (_ : ClusterTree L d) : Type := Fin (2 ^ L)

/-- Nodes at depth `ℓ` in `t : ClusterTree L d`, indexed left-to-right by `Fin (2 ^ ℓ)`. -/
abbrev Node {L d : ℕ} (_ : ClusterTree L d) (ℓ : ℕ) : Type := Fin (2 ^ ℓ)

/-- Number of indices assigned to leaf `i : Fin (2 ^ L)` of a cluster tree. -/
noncomputable def leafSize : ∀ {L d : ℕ}, ClusterTree L d → Fin (2 ^ L) → ℕ
  | 0, d, .leaf _, _ => d
  | L + 1, _, .split left right, i =>
    match (splitLeafEquiv L).symm i with
    | .inl j => left.leafSize j
    | .inr j => right.leafSize j

@[simp, grind =] theorem leafSize_leaf (d : ℕ) (i : Fin (2 ^ 0)) :
    (ClusterTree.leaf d).leafSize i = d := by rfl

@[simp, grind =] theorem leafSize_split_inl {L d₁ d₂ : ℕ} (l : ClusterTree L d₁)
    (r : ClusterTree L d₂) (j : Fin (2 ^ L)) :
    (ClusterTree.split l r).leafSize (splitLeafEquiv L (.inl j)) = l.leafSize j := by
  simp [leafSize]

@[simp, grind =] theorem leafSize_split_inr {L d₁ d₂ : ℕ} (l : ClusterTree L d₁)
    (r : ClusterTree L d₂) (j : Fin (2 ^ L)) :
    (ClusterTree.split l r).leafSize (splitLeafEquiv L (.inr j)) = r.leafSize j := by
  simp [leafSize]

@[simp, grind =] theorem leafSize_castDim {L d₁ d₂ : ℕ} (h : d₁ = d₂) (t : ClusterTree L d₁)
    (i : Fin (2 ^ L)) : (t.castDim h).leafSize i = t.leafSize i := by subst h; rfl

/-- The sum of all leaf sizes in `t : ClusterTree L d` equals `d`. -/
@[simp, grind =] theorem sum_leafSize : ∀ {L d : ℕ} (t : ClusterTree L d),
    ∑ i : Fin (2 ^ L), t.leafSize i = d
  | 0, d, .leaf _ => by simp
  | L + 1, _, .split left right => by
    rw [← (splitLeafEquiv L).sum_comp, Fintype.sum_sum_type]
    simp [sum_leafSize left, sum_leafSize right]

private noncomputable def splitSigmaEquiv {L d₁ d₂ : ℕ} (left : ClusterTree L d₁)
    (right : ClusterTree L d₂) :
    (Σ i : Fin (2 ^ L), Fin (left.leafSize i)) ⊕ (Σ j : Fin (2 ^ L), Fin (right.leafSize j)) ≃
      Σ k : Fin (2 ^ (L + 1)), Fin ((ClusterTree.split left right).leafSize k) :=
  ((Equiv.sumCongr
      (Equiv.sigmaCongrRight fun i ↦ finCongr (leafSize_split_inl left right i).symm)
      (Equiv.sigmaCongrRight fun j ↦ finCongr (leafSize_split_inr left right j).symm)).trans
    (Equiv.sumSigmaDistrib fun s : Fin (2 ^ L) ⊕ Fin (2 ^ L) ↦
      Fin ((ClusterTree.split left right).leafSize (splitLeafEquiv L s))).symm).trans
    (@Equiv.sigmaCongrLeft _ _
      (fun k ↦ Fin ((ClusterTree.split left right).leafSize k)) (splitLeafEquiv L))

/-- Equivalence partitioning `Fin d` into leaf blocks `Σ i : Fin (2 ^ L), Fin (t.leafSize i)` in
left-to-right split order. -/
noncomputable def indexEquiv :
    ∀ {L d : ℕ} (t : ClusterTree L d), Fin d ≃ Σ i : Fin (2 ^ L), Fin (t.leafSize i)
  | 0, _, .leaf _ =>
    { toFun := fun k ↦ ⟨0, k⟩
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, a⟩ ↦ by cases finTwoPowZero_eq_zero i; rfl }
  | _ + 1, _, .split left right =>
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr left.indexEquiv right.indexEquiv).trans (splitSigmaEquiv left right))

theorem indexEquiv_leaf_snd (d : ℕ) (k : Fin d) :
    ((ClusterTree.leaf d).indexEquiv k).2 =
      Fin.cast (leafSize_leaf d ((ClusterTree.leaf d).indexEquiv k).1).symm k := by rfl

theorem indexEquiv_symm_leaf (d : ℕ) (i : Fin (2 ^ 0))
    (k : Fin ((ClusterTree.leaf d).leafSize i)) :
    (ClusterTree.leaf d).indexEquiv.symm ⟨i, k⟩ = Fin.cast (leafSize_leaf d i) k := by rfl

@[simp, grind =] theorem indexEquiv_castDim_fst {L d₁ d₂ : ℕ} (h : d₁ = d₂)
    (t : ClusterTree L d₁) (k : Fin d₂) :
    ((t.castDim h).indexEquiv k).1 = (t.indexEquiv (Fin.cast h.symm k)).1 := by
  subst h; rfl

@[simp, grind =] theorem indexEquiv_symm_castDim {L d₁ d₂ : ℕ} (h : d₁ = d₂)
    (t : ClusterTree L d₁) (i : Fin (2 ^ L)) (a : Fin ((t.castDim h).leafSize i)) :
    (t.castDim h).indexEquiv.symm ⟨i, a⟩ =
      Fin.cast h (t.indexEquiv.symm ⟨i, Fin.cast (leafSize_castDim h t i) a⟩) := by
  subst h; rfl

theorem indexEquiv_split_inl_fst {L d₁ d₂ : ℕ} (l : ClusterTree L d₁)
    (r : ClusterTree L d₂) (k : Fin d₁) :
    ((ClusterTree.split l r).indexEquiv (finSumFinEquiv (.inl k))).1 =
      splitLeafEquiv L (.inl (l.indexEquiv k).1) := by
  rw [indexEquiv]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  simp [splitSigmaEquiv]

theorem indexEquiv_split_inr_fst {L d₁ d₂ : ℕ} (l : ClusterTree L d₁)
    (r : ClusterTree L d₂) (k : Fin d₂) :
    ((ClusterTree.split l r).indexEquiv (finSumFinEquiv (.inr k))).1 =
      splitLeafEquiv L (.inr (r.indexEquiv k).1) := by
  rw [indexEquiv]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  simp [splitSigmaEquiv]

@[simp, grind =] theorem indexEquiv_symm_split_inl {L d₁ d₂ : ℕ} (l : ClusterTree L d₁)
    (r : ClusterTree L d₂) (i : Fin (2 ^ L)) (a : Fin (l.leafSize i)) :
    (ClusterTree.split l r).indexEquiv.symm
      ⟨splitLeafEquiv L (.inl i), Fin.cast (leafSize_split_inl l r i).symm a⟩ =
      finSumFinEquiv (.inl (l.indexEquiv.symm ⟨i, a⟩)) := by
  apply (ClusterTree.split l r).indexEquiv.injective
  rw [Equiv.apply_symm_apply, indexEquiv]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.apply_symm_apply]
  simp [splitSigmaEquiv]

@[simp, grind =] theorem indexEquiv_symm_split_inr {L d₁ d₂ : ℕ} (l : ClusterTree L d₁)
    (r : ClusterTree L d₂) (j : Fin (2 ^ L)) (b : Fin (r.leafSize j)) :
    (ClusterTree.split l r).indexEquiv.symm
      ⟨splitLeafEquiv L (.inr j), Fin.cast (leafSize_split_inr l r j).symm b⟩ =
      finSumFinEquiv (.inr (r.indexEquiv.symm ⟨j, b⟩)) := by
  apply (ClusterTree.split l r).indexEquiv.injective
  rw [Equiv.apply_symm_apply, indexEquiv]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.apply_symm_apply]
  simp [splitSigmaEquiv]

/-! ### 3. Balanced and Coarsened Cluster Trees -/

/-- Balancedness predicate for cluster trees: equal subtree sizes at every split. -/
def IsBalanced : ∀ {L d : ℕ}, ClusterTree L d → Prop
  | 0, _, .leaf _ => True
  | _ + 1, _, .split (d₁ := d₁) (d₂ := d₂) left right =>
    d₁ = d₂ ∧ left.IsBalanced ∧ right.IsBalanced

@[simp] theorem isBalanced_leaf (d : ℕ) : (ClusterTree.leaf d).IsBalanced := trivial

@[simp, grind =] theorem isBalanced_split {L d₁ d₂ : ℕ} (left : ClusterTree L d₁)
    (right : ClusterTree L d₂) :
    (ClusterTree.split left right).IsBalanced ↔
      d₁ = d₂ ∧ left.IsBalanced ∧ right.IsBalanced := Iff.rfl

@[simp, grind =] theorem isBalanced_castDim {L d₁ d₂ : ℕ} (h : d₁ = d₂) (t : ClusterTree L d₁) :
    (t.castDim h).IsBalanced ↔ t.IsBalanced := by subst h; rfl

/-- Canonical balanced cluster tree of depth `L` with `2 ^ L` leaves of uniform size `k`. -/
def balanced : (L k : ℕ) → ClusterTree L (2 ^ L * k)
  | 0, k => (ClusterTree.leaf k).castDim (one_mul k).symm
  | L + 1, k => (ClusterTree.split (balanced L k) (balanced L k)).castDim (twoPowMul L k).symm

theorem balanced_zero (k : ℕ) :
    balanced 0 k = (ClusterTree.leaf k).castDim (one_mul k).symm := by rfl

theorem balanced_succ (L k : ℕ) :
    balanced (L + 1) k =
      (ClusterTree.split (balanced L k) (balanced L k)).castDim (twoPowMul L k).symm := by rfl

/-- Every `ClusterTree.balanced L k` is balanced. -/
theorem isBalanced_balanced : ∀ (L k : ℕ), (balanced L k).IsBalanced
  | 0, k => by rw [balanced, isBalanced_castDim]; exact isBalanced_leaf k
  | L + 1, k => by
    rw [balanced, isBalanced_castDim, isBalanced_split]
    exact ⟨rfl, isBalanced_balanced L k, isBalanced_balanced L k⟩

/-- Every leaf of `ClusterTree.balanced L k` has size `k`. -/
@[simp, grind =] theorem leafSize_balanced : ∀ (L k : ℕ) (i : Fin (2 ^ L)),
    (balanced L k).leafSize i = k
  | 0, k, i => by rw [balanced, leafSize_castDim, leafSize_leaf]
  | L + 1, k, i => by
    rw [balanced, leafSize_castDim]
    obtain ⟨j | j, rfl⟩ := (splitLeafEquiv L).surjective i
    · rw [leafSize_split_inl, leafSize_balanced]
    · rw [leafSize_split_inr, leafSize_balanced]

theorem indexEquiv_symm_balanced_zero (k : ℕ) (i : Fin (2 ^ 0))
    (a : Fin ((balanced 0 k).leafSize i)) :
    (balanced 0 k).indexEquiv.symm ⟨i, a⟩ =
      Fin.cast (one_mul k).symm (Fin.cast (leafSize_balanced 0 k i) a) :=
  (indexEquiv_symm_castDim (one_mul k).symm (.leaf k) i a).trans
    (by rw [indexEquiv_symm_leaf]; ext; rfl)

/-- Coarsened balanced tree of depth `L` over `2 ^ (L + 1) * r` indices obtained by merging
sibling leaf pairs of a depth-`L + 1` cluster tree into leaves of size `2 * r`. -/
def coarseTree : ∀ {L d : ℕ}, ClusterTree (L + 1) d → (r : ℕ) →
    ClusterTree L (2 ^ (L + 1) * r)
  | 0, _, .split _ _, r => ClusterTree.leaf (2 ^ 1 * r)
  | L + 1, _, .split left right, r =>
    (ClusterTree.split (left.coarseTree r) (right.coarseTree r)).castDim
      (twoPowMul (L + 1) r).symm

theorem coarseTree_zero {d₁ d₂ : ℕ} (left : ClusterTree 0 d₁) (right : ClusterTree 0 d₂)
    (r : ℕ) : (ClusterTree.split left right).coarseTree r = ClusterTree.leaf (2 ^ 1 * r) := by rfl

theorem coarseTree_succ {L d₁ d₂ : ℕ} (left : ClusterTree (L + 1) d₁)
    (right : ClusterTree (L + 1) d₂) (r : ℕ) :
    (ClusterTree.split left right).coarseTree r =
      (ClusterTree.split (left.coarseTree r) (right.coarseTree r)).castDim
        (twoPowMul (L + 1) r).symm := by rfl

@[simp, grind =] theorem coarseTree_castDim {L d₁ d₂ : ℕ} (h : d₁ = d₂)
    (t : ClusterTree (L + 1) d₁) (r : ℕ) :
    (t.castDim h).coarseTree r = t.coarseTree r := by subst h; rfl

/-- Every `t.coarseTree r` is a balanced cluster tree. -/
theorem isBalanced_coarseTree : ∀ {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ),
    (t.coarseTree r).IsBalanced
  | 0, _, .split _ _, _ => trivial
  | L + 1, _, .split left right, r => by
    rw [coarseTree_succ, isBalanced_castDim, isBalanced_split]
    exact ⟨rfl, isBalanced_coarseTree left r, isBalanced_coarseTree right r⟩

/-- Every leaf of `t.coarseTree r` has size `2 * r`. -/
@[simp, grind =] theorem leafSize_coarseTree : ∀ {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (i : Fin (2 ^ L)), (t.coarseTree r).leafSize i = 2 * r
  | 0, _, .split _ _, r, i => by rw [coarseTree_zero, leafSize_leaf, pow_one]
  | L + 1, _, .split left right, r, i => by
    rw [coarseTree_succ, leafSize_castDim]
    obtain ⟨j | j, rfl⟩ := (splitLeafEquiv L).surjective i
    · rw [leafSize_split_inl, leafSize_coarseTree]
    · rw [leafSize_split_inr, leafSize_coarseTree]

private noncomputable def splitCoarseSigmaEquiv (L r : ℕ) :
    (Σ _ : Fin (2 ^ L), Fin r) ⊕ (Σ _ : Fin (2 ^ L), Fin r) ≃
      Σ _ : Fin (2 ^ (L + 1)), Fin r where
  toFun
    | .inl ⟨i, a⟩ => ⟨splitLeafEquiv L (.inl i), a⟩
    | .inr ⟨j, b⟩ => ⟨splitLeafEquiv L (.inr j), b⟩
  invFun p :=
    match (splitLeafEquiv L).symm p.1 with
    | .inl i => .inl ⟨i, p.2⟩
    | .inr j => .inr ⟨j, p.2⟩
  left_inv
    | .inl ⟨_, _⟩ => by simp
    | .inr ⟨_, _⟩ => by simp
  right_inv := fun ⟨k, _⟩ ↦ by
    obtain ⟨i | j, rfl⟩ := (splitLeafEquiv L).surjective k <;> simp

/-- Equivalence partitioning coarse indices `Fin (2 ^ L * r)` into `Σ _ : Fin (2 ^ L), Fin r`
in left-to-right split order. -/
noncomputable def coarseLeafEquiv : ∀ (L r : ℕ), Fin (2 ^ L * r) ≃ Σ _ : Fin (2 ^ L), Fin r
  | 0, r =>
    (finCongr (one_mul r)).trans
      { toFun := fun a ↦ ⟨0, a⟩
        invFun := fun p ↦ p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨i, _⟩ ↦ by cases finTwoPowZero_eq_zero i; rfl }
  | L + 1, r =>
    (finCongr (twoPowMul L r)).trans
      (finSumFinEquiv.symm.trans
        ((Equiv.sumCongr (coarseLeafEquiv L r) (coarseLeafEquiv L r)).trans
          (splitCoarseSigmaEquiv L r)))

/-- Equivalence partitioning coarse indices `Fin (2 ^ (L + 1) * r)` into `Σ _ : t.Leaf, Fin r`. -/
noncomputable abbrev coarseIndexEquiv {L d : ℕ} (_ : ClusterTree (L + 1) d) (r : ℕ) :
    Fin (2 ^ (L + 1) * r) ≃ Σ _ : Fin (2 ^ (L + 1)), Fin r :=
  coarseLeafEquiv (L + 1) r

theorem coarseLeafEquiv_succ_inl_fst (L r : ℕ) (k : Fin (2 ^ L * r)) :
    (coarseLeafEquiv (L + 1) r (Fin.cast (twoPowMul L r).symm (finSumFinEquiv (.inl k)))).1 =
      splitLeafEquiv L (.inl (coarseLeafEquiv L r k).1) := by
  rw [coarseLeafEquiv]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem coarseLeafEquiv_succ_inr_fst (L r : ℕ) (k : Fin (2 ^ L * r)) :
    (coarseLeafEquiv (L + 1) r (Fin.cast (twoPowMul L r).symm (finSumFinEquiv (.inr k)))).1 =
      splitLeafEquiv L (.inr (coarseLeafEquiv L r k).1) := by
  rw [coarseLeafEquiv]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

/-- The leaf assigned by `(t.coarseTree r).indexEquiv` to coarse index `k` is the parent of the
fine leaf `(coarseLeafEquiv (L + 1) r k).1`. -/
theorem indexEquiv_coarseTree_fst : ∀ {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (k : Fin (2 ^ (L + 1) * r)),
    ((t.coarseTree r).indexEquiv k).1 = leafParent L (coarseLeafEquiv (L + 1) r k).1
  | 0, _, .split _ _, _, _ => finTwoPowZero_eq_zero _
  | L + 1, _, .split left right, r, k => by
    rw [coarseTree_succ, indexEquiv_castDim_fst]
    obtain ⟨s, hs⟩ := finSumFinEquiv.surjective (Fin.cast (twoPowMul (L + 1) r) k)
    have hk : k = Fin.cast (twoPowMul (L + 1) r).symm (finSumFinEquiv s) := by
      ext; simpa using congrArg Fin.val hs.symm
    rw [hk, Fin.cast_cast, Fin.cast_refl, id_eq]
    rcases s with k₁ | k₂
    · rw [indexEquiv_split_inl_fst, coarseLeafEquiv_succ_inl_fst, leafParent_succ_inl,
        indexEquiv_coarseTree_fst left r k₁]
    · rw [indexEquiv_split_inr_fst, coarseLeafEquiv_succ_inr_fst, leafParent_succ_inr,
        indexEquiv_coarseTree_fst right r k₂]

/-! ### 4. Node Index Subsets and Coarsening Compatibility -/

/-- Subset of indices `Fin d` belonging to node `σ : Fin (2 ^ ℓ)` at depth `ℓ ≤ L`. -/
noncomputable def nodeIndices {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ} (hℓ : ℓ ≤ L)
    (σ : Fin (2 ^ ℓ)) : Finset (Fin d) :=
  Finset.univ.filter fun k ↦ leafAncestor hℓ (t.indexEquiv k).1 = σ

@[simp, grind =] theorem mem_nodeIndices_iff {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) (k : Fin d) :
    k ∈ t.nodeIndices hℓ σ ↔ leafAncestor hℓ (t.indexEquiv k).1 = σ := by
  simp [nodeIndices]

@[simp, grind =] theorem nodeIndices_zero {L d : ℕ} (t : ClusterTree L d)
    (σ : Fin (2 ^ 0)) : t.nodeIndices (Nat.zero_le L) σ = Finset.univ := by
  ext k; simp [(finTwoPowZero_eq_zero σ).symm]

/-- At full depth `ℓ = L`, `k ∈ t.nodeIndices le_rfl i` iff `(t.indexEquiv k).1 = i`. -/
theorem mem_nodeIndices_self_iff {L d : ℕ} (t : ClusterTree L d)
    (i : Fin (2 ^ L)) (k : Fin d) :
    k ∈ t.nodeIndices le_rfl i ↔ (t.indexEquiv k).1 = i := by
  simp

/-- Distinct nodes at the same depth have disjoint index sets. -/
theorem disjoint_nodeIndices {L d : ℕ} (t : ClusterTree L d) {ℓ : ℕ} (hℓ : ℓ ≤ L)
    {σ₁ σ₂ : Fin (2 ^ ℓ)} (hne : σ₁ ≠ σ₂) :
    Disjoint (t.nodeIndices hℓ σ₁) (t.nodeIndices hℓ σ₂) := by
  rw [Finset.disjoint_left]
  intro k h₁ h₂
  rw [mem_nodeIndices_iff] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- A coarse index `k : Fin (2 ^ (L + 1) * r)` belongs to depth-`ℓ` node `σ` of `t.coarseTree r`
(`ℓ ≤ L`) iff its leaf `(coarseLeafEquiv (L + 1) r k).1` has depth-`ℓ` ancestor `σ`. -/
theorem mem_nodeIndices_coarseTree_iff {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ)) (k : Fin (2 ^ (L + 1) * r)) :
    k ∈ (t.coarseTree r).nodeIndices hℓ σ ↔
      leafAncestor (Nat.le_succ_of_le hℓ) (coarseLeafEquiv (L + 1) r k).1 = σ := by
  rw [mem_nodeIndices_iff, indexEquiv_coarseTree_fst, leafAncestor_leafParent]

/-! ### 5. Leaf-Indexed Block-Diagonal Matrix Constructors -/

/-- Assemble leaf-indexed square blocks `D` into a `d × d` matrix ordered by `t.indexEquiv`. -/
noncomputable def blkDiagSquare {L d : ℕ} (t : ClusterTree L d)
    (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.reindex t.indexEquiv.symm t.indexEquiv.symm (Matrix.blockDiagonal' D)

theorem blkDiagSquare_def {L d : ℕ} (t : ClusterTree L d)
    (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ) :
    t.blkDiagSquare D =
      Matrix.reindex t.indexEquiv.symm t.indexEquiv.symm (Matrix.blockDiagonal' D) := by rfl

@[simp, grind =] theorem blkDiagSquare_apply_ne {L d : ℕ} (t : ClusterTree L d)
    (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ)
    {p q : Fin d} (h : (t.indexEquiv p).1 ≠ (t.indexEquiv q).1) :
    t.blkDiagSquare D p q = 0 := by
  simp only [blkDiagSquare_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  exact Matrix.blockDiagonal'_apply_ne D _ _ h

@[simp, grind =] theorem blkDiagSquare_apply_symm {L d : ℕ} (t : ClusterTree L d)
    (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ)
    (i : Fin (2 ^ L)) (a b : Fin (t.leafSize i)) :
    t.blkDiagSquare D (t.indexEquiv.symm ⟨i, a⟩) (t.indexEquiv.symm ⟨i, b⟩) = D i a b := by
  simp [blkDiagSquare_def, Matrix.blockDiagonal'_apply_eq]

@[simp, grind =] theorem blkDiagSquare_zero {L d : ℕ} (t : ClusterTree L d) :
    t.blkDiagSquare 0 = 0 := by ext p q; simp [blkDiagSquare_def]

@[simp, grind =] theorem blkDiagSquare_one {L d : ℕ} (t : ClusterTree L d) :
    t.blkDiagSquare (fun _ ↦ 1) = 1 := by
  ext p q
  simp only [blkDiagSquare_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.blockDiagonal'_apply, Matrix.one_apply]
  by_cases h : (t.indexEquiv p).1 = (t.indexEquiv q).1
  · cases hp : t.indexEquiv p with | mk ip ap =>
    cases hq : t.indexEquiv q with | mk iq aq =>
    simp only [hp, hq] at h; subst h
    have hpq : p = q ↔ ap = aq := by
      constructor
      · intro e; subst e; rw [hp] at hq; exact Sigma.mk.inj_iff.mp hq |>.2 |> eq_of_heq
      · intro e; subst e; exact t.indexEquiv.injective (hp.trans hq.symm)
    simp [hpq]
  · have hpq : p ≠ q := fun e ↦ h (e ▸ rfl)
    simp [h, hpq]

/-- Blockwise evaluation of `t.blkDiagSquare D *ᵥ x` on leaf `i`. -/
theorem blkDiagSquare_mulVec {L d : ℕ} (t : ClusterTree L d)
    (D : ∀ i : Fin (2 ^ L), Matrix (Fin (t.leafSize i)) (Fin (t.leafSize i)) ℝ)
    (x : Fin d → ℝ) (i : Fin (2 ^ L)) (a : Fin (t.leafSize i)) :
    (t.blkDiagSquare D *ᵥ x) (t.indexEquiv.symm ⟨i, a⟩) =
      (D i *ᵥ fun b ↦ x (t.indexEquiv.symm ⟨i, b⟩)) a := by
  rw [Matrix.mulVec]; simp only [dotProduct, blkDiagSquare_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← t.indexEquiv.symm.sum_comp]; simp only [Equiv.apply_symm_apply, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Matrix.blockDiagonal'_apply]
  rw [Fintype.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j hj; exact Finset.sum_eq_zero fun _ _ ↦ by rw [dite_eq_right hj.symm, zero_mul]

/-- Assemble leaf-indexed rectangular basis blocks `U` of shape `leafSize i × r` into a
`d × (2 ^ (L + 1) * r)` matrix ordered by `t.indexEquiv` and `coarseLeafEquiv (L + 1) r`. -/
noncomputable def blkDiagCols {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ) :
    Matrix (Fin d) (Fin (2 ^ (L + 1) * r)) ℝ :=
  Matrix.reindex t.indexEquiv.symm (coarseLeafEquiv (L + 1) r).symm (Matrix.blockDiagonal' U)

theorem blkDiagCols_def {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ) :
    t.blkDiagCols r U =
      Matrix.reindex t.indexEquiv.symm (coarseLeafEquiv (L + 1) r).symm
        (Matrix.blockDiagonal' U) := by rfl

@[simp, grind =] theorem blkDiagCols_apply_ne {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    {p : Fin d} {q : Fin (2 ^ (L + 1) * r)}
    (h : (t.indexEquiv p).1 ≠ (coarseLeafEquiv (L + 1) r q).1) :
    t.blkDiagCols r U p q = 0 := by
  simp only [blkDiagCols_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  exact Matrix.blockDiagonal'_apply_ne U _ _ h

@[simp, grind =] theorem blkDiagCols_apply_symm {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    (i : Fin (2 ^ (L + 1))) (a : Fin (t.leafSize i)) (b : Fin r) :
    t.blkDiagCols r U (t.indexEquiv.symm ⟨i, a⟩) ((coarseLeafEquiv (L + 1) r).symm ⟨i, b⟩) =
      U i a b := by simp [blkDiagCols_def, Matrix.blockDiagonal'_apply_eq]

@[simp, grind =] theorem blkDiagCols_zero {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ) :
    t.blkDiagCols r 0 = 0 := by ext p q; simp [blkDiagCols_def]

/-- Entries of `t.blkDiagCols r U` vanish when the fine row index belongs to node `σ` while the
coarse column index lies outside node `σ` of `t.coarseTree r`. -/
theorem blkDiagCols_apply_eq_zero_of_mem_notMem {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ))
    (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    {p : Fin d} {q : Fin (2 ^ (L + 1) * r)}
    (hp : p ∈ t.nodeIndices (Nat.le_succ_of_le hℓ) σ)
    (hq : q ∉ (t.coarseTree r).nodeIndices hℓ σ) :
    t.blkDiagCols r U p q = 0 := by
  refine t.blkDiagCols_apply_ne r U fun heq ↦ hq ?_
  rw [t.mem_nodeIndices_coarseTree_iff r hℓ σ q, ← heq]
  exact (t.mem_nodeIndices_iff (Nat.le_succ_of_le hℓ) σ p).mp hp

/-- Entries of `t.blkDiagCols r U` vanish when the fine row index lies outside node `σ` while the
coarse column index belongs to node `σ` of `t.coarseTree r`. -/
theorem blkDiagCols_apply_eq_zero_of_notMem_mem {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) (σ : Fin (2 ^ ℓ))
    (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    {p : Fin d} {q : Fin (2 ^ (L + 1) * r)}
    (hp : p ∉ t.nodeIndices (Nat.le_succ_of_le hℓ) σ)
    (hq : q ∈ (t.coarseTree r).nodeIndices hℓ σ) :
    t.blkDiagCols r U p q = 0 := by
  refine t.blkDiagCols_apply_ne r U fun heq ↦ hp ?_
  rw [t.mem_nodeIndices_iff (Nat.le_succ_of_le hℓ) σ p, heq]
  exact (t.mem_nodeIndices_coarseTree_iff r hℓ σ q).mp hq

/-- Column-orthonormal leaf generators assemble into a column-orthonormal `blkDiagCols` matrix. -/
theorem blkDiagCols_transpose_mul_eq_one_of_isometry {L d : ℕ} (t : ClusterTree (L + 1) d)
    (r : ℕ) (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    (hU : ∀ i : Fin (2 ^ (L + 1)), (U i)ᵀ * U i = 1) :
    (t.blkDiagCols r U)ᵀ * t.blkDiagCols r U = 1 := by
  simp only [blkDiagCols_def, Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv (M := (Matrix.blockDiagonal' U)ᵀ) (N := Matrix.blockDiagonal' U)
      (e₁ := coarseLeafEquiv (L + 1) r) (e₂ := t.indexEquiv) (e₃ := coarseLeafEquiv (L + 1) r),
    (Matrix.transpose_blockDiagonal'_mul_blockDiagonal'_eq_one_iff U).mpr hU]
  ext a b; simp [Matrix.one_apply]

/-- Blockwise evaluation of `t.blkDiagCols r U *ᵥ y` on leaf `i`. -/
theorem blkDiagCols_mulVec {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (U : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    (y : Fin (2 ^ (L + 1) * r) → ℝ) (i : Fin (2 ^ (L + 1))) (a : Fin (t.leafSize i)) :
    (t.blkDiagCols r U *ᵥ y) (t.indexEquiv.symm ⟨i, a⟩) =
      (U i *ᵥ fun b ↦ y ((coarseLeafEquiv (L + 1) r).symm ⟨i, b⟩)) a := by
  rw [Matrix.mulVec]; simp only [dotProduct, blkDiagCols_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← (coarseLeafEquiv (L + 1) r).symm.sum_comp]; simp only [Equiv.apply_symm_apply,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.blockDiagonal'_apply]
  rw [Fintype.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j hj; exact Finset.sum_eq_zero fun _ _ ↦ by rw [dite_eq_right hj.symm, zero_mul]

/-- Blockwise evaluation of `(t.blkDiagCols r V)ᵀ *ᵥ x` on leaf `i`. -/
theorem blkDiagCols_transpose_mulVec {L d : ℕ} (t : ClusterTree (L + 1) d) (r : ℕ)
    (V : ∀ i : Fin (2 ^ (L + 1)), Matrix (Fin (t.leafSize i)) (Fin r) ℝ)
    (x : Fin d → ℝ) (i : Fin (2 ^ (L + 1))) (b : Fin r) :
    ((t.blkDiagCols r V)ᵀ *ᵥ x) ((coarseLeafEquiv (L + 1) r).symm ⟨i, b⟩) =
      ((V i)ᵀ *ᵥ fun a ↦ x (t.indexEquiv.symm ⟨i, a⟩)) b := by
  rw [Matrix.mulVec]; simp only [dotProduct, Matrix.transpose_apply, blkDiagCols_def,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← t.indexEquiv.symm.sum_comp]; simp only [Equiv.apply_symm_apply, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Matrix.blockDiagonal'_apply]
  rw [Fintype.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j hj; exact Finset.sum_eq_zero fun _ _ ↦ by rw [dite_eq_right hj, zero_mul]

end ClusterTree

end Papers.arxiv_2602_18248

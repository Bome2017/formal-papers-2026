module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04760.UpperBound

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested-Symmetric Modular Circuit Upper Bound (`thm:upperbound2`, Section 5)

This module proves Theorem `thm:upperbound2` (`arxiv_version.tex:1058`) unconditionally under
standard Lean axioms: for every modulus `m > 0` with `r ≥ 2` distinct prime factors and every
height `h ≥ 1`, there is a constant `c > 0` (depending only on `m` and `h`) such that for every
branching tuple `k : Fin h → ℕ` with `∀ i, 2 ≤ k i`, there exists an `Aut(T_n^k)`-symmetric
`MOD_m`-circuit of depth `≤ 2 * h` computing `AND_n` (on `n = ∏ i, k i` variables) with size
`≤ 2^(c * k_max^(1/r) * log k_max)`.
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Part 1: Tree Block Combinatorics & `Aut(T_n^k)` Action on Blocks -/

section TreeBlockHelpers

variable {h : ℕ} {k : Fin h → ℕ}

/-- The common parent node at level `B.level.val + 1` of a sibling block `B`. -/
private def TreeBlock.parentNode (B : TreeBlock k) : TreeNode k :=
  ⟨⟨B.level.val + 1, Nat.succ_lt_succ B.level.isLt⟩, B.parentPath⟩

/-- Two blocks with the same parent node are equal. -/
private theorem treeBlock_ext_parentNode {B₁ B₂ : TreeBlock k}
    (heq : B₁.parentNode = B₂.parentNode) : B₁ = B₂ := by
  rcases B₁ with ⟨l₁, p₁⟩
  rcases B₂ with ⟨l₂, p₂⟩
  have hl_val : l₁.val + 1 = l₂.val + 1 := congrArg (fun v : TreeNode k ↦ v.1.val) heq
  have hl : l₁ = l₂ := Fin.ext (by omega)
  subst hl
  congr 1
  exact eq_of_heq (Sigma.mk.inj heq).2

/-- Helper for heterogeneous equality of tree path functions at equal levels. -/
private theorem treePath_heq {a b : ℕ} (hab : a = b)
    (g₁ : (j : { j : Fin h // a ≤ j.val }) → Fin (k j.1))
    (g₂ : (j : { j : Fin h // b ≤ j.val }) → Fin (k j.1))
    (heq : ∀ (j : Fin h) (h₁ : a ≤ j.val) (h₂ : b ≤ j.val), g₁ ⟨j, h₁⟩ = g₂ ⟨j, h₂⟩) :
    HEq g₁ g₂ := by
  subst hab
  exact heq_of_eq (funext fun ⟨j, hj⟩ ↦ heq j hj hj)

/-- The parent of `B.node c` is `B.parentNode`. -/
private theorem treeParent_blockNode (B : TreeBlock k) (c : Fin (k B.level)) :
    treeParent (B.node c) B.level.isLt = B.parentNode := by
  refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  have hlt : B.level.val < j.1.val := by
    have hj : B.level.val + 1 ≤ j.1.val := j.2
    omega
  exact (treeParent_snd (B.node c) B.level.isLt j).trans
    (treeBlock_node_snd_of_lt B c ⟨j.1, Nat.le_of_succ_le j.2⟩ hlt)

/-- Child block whose parent node is `B.node c` (for `0 < B.level.val`). -/
private def childBlock (B : TreeBlock k) (hpos : 0 < B.level.val) (c : Fin (k B.level)) :
    TreeBlock k where
  level := ⟨B.level.val - 1, by omega⟩
  parentPath j := (B.node c).2 ⟨j.1, by
    have hj : (B.level.val - 1) + 1 ≤ j.1.val := j.2
    change B.level.val ≤ j.1.val
    omega⟩

/-- The parent node of `childBlock B hpos c` is `B.node c`. -/
private theorem parentNode_childBlock (B : TreeBlock k) (hpos : 0 < B.level.val)
    (c : Fin (k B.level)) :
    (childBlock B hpos c).parentNode = B.node c := by
  have hsub : B.level.val - 1 + 1 = B.level.val := Nat.sub_add_cancel hpos
  refine Sigma.ext (Fin.ext hsub) ?_
  exact treePath_heq hsub _ _ fun j _ _ ↦ rfl

/-- `childBlock B hpos` is injective in the child index `c`. -/
private theorem childBlock_injective (B : TreeBlock k) (hpos : 0 < B.level.val) :
    Function.Injective (childBlock B hpos) := by
  intro c₁ c₂ heq
  apply B.node_injective
  rw [← parentNode_childBlock B hpos c₁, ← parentNode_childBlock B hpos c₂, heq]

/-- Action of a tree automorphism `σ ∈ Aut(T_n^k)` on sibling blocks (preserving `B.level`
definitionally). -/
private def actBlock (σ : treeAut k) (B : TreeBlock k) : TreeBlock k where
  level := B.level
  parentPath j := (σ.1 B.parentNode).2 ⟨j.1, by
    rw [(isTreeAut_of_mem σ.2).map_level]
    exact j.2⟩

/-- `(actBlock σ B).parentNode = σ.1 B.parentNode`. -/
private theorem parentNode_actBlock (σ : treeAut k) (B : TreeBlock k) :
    (actBlock σ B).parentNode = σ.1 B.parentNode := by
  have hlev : (σ.1 B.parentNode).1 = B.parentNode.1 := (isTreeAut_of_mem σ.2).map_level _
  refine Sigma.ext hlev.symm ?_
  exact treePath_heq (congrArg Fin.val hlev.symm) _ _ fun _ _ _ ↦ rfl

private theorem actBlock_one (B : TreeBlock k) : actBlock (1 : treeAut k) B = B :=
  treeBlock_ext_parentNode (by rw [parentNode_actBlock]; rfl)

private theorem actBlock_mul (σ τ : treeAut k) (B : TreeBlock k) :
    actBlock (σ * τ) B = actBlock σ (actBlock τ B) :=
  treeBlock_ext_parentNode (by
    rw [parentNode_actBlock, parentNode_actBlock, parentNode_actBlock]; rfl)

/-- If `v : TreeNode k` has `v.1.val = B.level.val` and `treeParent v hv = B.parentNode`, then
`v = B.node (v.2 ⟨B.level, ...⟩)`. -/
private theorem treeNode_eq_blockNode {v : TreeNode k} {B : TreeBlock k}
    (hv : v.1.val < h) (hl : v.1.val = B.level.val)
    (hpar : treeParent v hv = B.parentNode) :
    v = B.node (v.2 ⟨B.level, by omega⟩) := by
  have h1 : v.1 = (B.node (v.2 ⟨B.level, by omega⟩)).1 := Fin.ext hl
  refine Sigma.ext h1 ?_
  refine treePath_heq hl _ _ fun j h₁ h₂ ↦ ?_
  by_cases hlt : B.level.val < j.val
  · have hpar_j := congrArg (fun u : TreeNode k ↦
      if hu : u.1.val ≤ j.val then u.2 ⟨j, hu⟩ else v.2 ⟨j, h₁⟩) hpar
    have hle_par : (treeParent v hv).1.val ≤ j.val := by
      change v.1.val + 1 ≤ j.val; omega
    have hle_B : B.parentNode.1.val ≤ j.val := by
      change B.level.val + 1 ≤ j.val; omega
    simp only [hle_par, hle_B, ↓reduceDIte] at hpar_j
    exact hpar_j.trans (treeBlock_node_snd_of_lt B (v.2 ⟨B.level, by omega⟩) ⟨j, h₂⟩ hlt).symm
  · have hj_eq : B.level = j := Fin.ext (by omega)
    subst hj_eq
    exact (treeBlock_node_snd_self B (v.2 ⟨B.level, by omega⟩) h₂).symm

/-- The child-index permutation `Fin (k B.level) ≃ Fin (k B.level)` induced by `σ : treeAut k`
mapping block `B` to `actBlock σ B`. -/
private def actBlockChild (σ : treeAut k) (B : TreeBlock k) : Equiv.Perm (Fin (k B.level)) where
  toFun c := (σ.1 (B.node c)).2 ⟨B.level, by
    rw [(isTreeAut_of_mem σ.2).map_level]; exact le_rfl⟩
  invFun c := (σ⁻¹.1 ((actBlock σ B).node c)).2 ⟨B.level, by
    rw [(isTreeAut_of_mem σ⁻¹.2).map_level]; exact le_rfl⟩
  left_inv c := by
    let c' : Fin (k B.level) :=
      (σ.1 (B.node c)).2 ⟨B.level, by rw [(isTreeAut_of_mem σ.2).map_level]; exact le_rfl⟩
    have hl : (σ.1 (B.node c)).1.val = (actBlock σ B).level.val := by
      rw [(isTreeAut_of_mem σ.2).map_level]; rfl
    have hv : (σ.1 (B.node c)).1.val < h := by rw [hl]; exact B.level.isLt
    have hpar : treeParent (σ.1 (B.node c)) hv = (actBlock σ B).parentNode := by
      rw [(isTreeAut_of_mem σ.2).map_parent (B.node c) B.level.isLt, treeParent_blockNode,
        parentNode_actBlock]
    have hnode : σ.1 (B.node c) = (actBlock σ B).node c' :=
      treeNode_eq_blockNode hv hl hpar
    have hinv : σ⁻¹.1 ((actBlock σ B).node c') = B.node c := by
      rw [← hnode]; exact σ.1.symm_apply_apply _
    have hval := congrArg (fun u : TreeNode k ↦
      if hu : u.1.val ≤ B.level.val then u.2 ⟨B.level, hu⟩ else c) hinv
    have hle1 : (σ⁻¹.1 ((actBlock σ B).node c')).1.val ≤ B.level.val := by
      rw [(isTreeAut_of_mem σ⁻¹.2).map_level]; exact le_rfl
    have hle2 : (B.node c).1.val ≤ B.level.val := le_rfl
    simp only [hle1, hle2, ↓reduceDIte, treeBlock_node_snd_self] at hval
    exact hval
  right_inv c := by
    let c' : Fin (k B.level) :=
      (σ⁻¹.1 ((actBlock σ B).node c)).2 ⟨B.level, by
        rw [(isTreeAut_of_mem σ⁻¹.2).map_level]; exact le_rfl⟩
    have hl : (σ⁻¹.1 ((actBlock σ B).node c)).1.val = B.level.val := by
      rw [(isTreeAut_of_mem σ⁻¹.2).map_level]; rfl
    have hv : (σ⁻¹.1 ((actBlock σ B).node c)).1.val < h := by rw [hl]; exact B.level.isLt
    have hpar : treeParent (σ⁻¹.1 ((actBlock σ B).node c)) hv = B.parentNode := by
      rw [(isTreeAut_of_mem σ⁻¹.2).map_parent ((actBlock σ B).node c) B.level.isLt,
        treeParent_blockNode (actBlock σ B) c, parentNode_actBlock]
      exact σ.1.symm_apply_apply _
    have hnode : σ⁻¹.1 ((actBlock σ B).node c) = B.node c' :=
      treeNode_eq_blockNode hv hl hpar
    have hfwd : σ.1 (B.node c') = (actBlock σ B).node c := by
      rw [← hnode]; exact σ.1.apply_symm_apply _
    have hval := congrArg (fun u : TreeNode k ↦
      if hu : u.1.val ≤ B.level.val then u.2 ⟨B.level, hu⟩ else c) hfwd
    have hle1 : (σ.1 (B.node c')).1.val ≤ B.level.val := by
      rw [(isTreeAut_of_mem σ.2).map_level]; exact le_rfl
    have hle2 : ((actBlock σ B).node c).1.val ≤ B.level.val := le_rfl
    simp only [hle1, hle2, ↓reduceDIte] at hval
    have hself : ((actBlock σ B).node c).2 ⟨B.level, hle2⟩ = c :=
      treeBlock_node_snd_self (actBlock σ B) c hle2
    rw [hself] at hval
    exact hval

/-- Equivariance of `B.node`: `σ.1 (B.node c) = (actBlock σ B).node (actBlockChild σ B c)`. -/
private theorem treeAut_blockNode_eq (σ : treeAut k) (B : TreeBlock k) (c : Fin (k B.level)) :
    σ.1 (B.node c) = (actBlock σ B).node (actBlockChild σ B c) := by
  have hl : (σ.1 (B.node c)).1.val = (actBlock σ B).level.val := by
    rw [(isTreeAut_of_mem σ.2).map_level]; rfl
  have hv : (σ.1 (B.node c)).1.val < h := by rw [hl]; exact B.level.isLt
  have hpar : treeParent (σ.1 (B.node c)) hv = (actBlock σ B).parentNode := by
    rw [(isTreeAut_of_mem σ.2).map_parent (B.node c) B.level.isLt, treeParent_blockNode,
      parentNode_actBlock]
  exact treeNode_eq_blockNode hv hl hpar

/-- Equivariance of `childBlock` under `actBlock`. -/
private theorem actBlock_childBlock (σ : treeAut k) (B : TreeBlock k) (hpos : 0 < B.level.val)
    (c : Fin (k B.level)) :
    actBlock σ (childBlock B hpos c) = childBlock (actBlock σ B) hpos (actBlockChild σ B c) := by
  apply treeBlock_ext_parentNode
  rw [parentNode_actBlock, parentNode_childBlock,
    parentNode_childBlock (actBlock σ B) hpos (actBlockChild σ B c), treeAut_blockNode_eq]

/-- Equivalence between `TreeBlock k` and the corresponding sigma type over levels. -/
private def treeBlockEquivSigma (k : Fin h → ℕ) :
    TreeBlock k ≃ Σ ℓ : Fin h, ((j : { j : Fin h // ℓ.val + 1 ≤ j.val }) → Fin (k j.1)) where
  toFun B := ⟨B.level, B.parentPath⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_treeBlock_sigma_le (hh : 0 < h) (hkpos : ∀ j : Fin h, 0 < k j) :
    Fintype.card (Σ ℓ : Fin h, ((j : { j : Fin h // ℓ.val + 1 ≤ j.val }) → Fin (k j.1))) ≤
      h * (Finset.univ.sup k) ^ (h - 1) := by
  set kmax := Finset.univ.sup k
  have hkmax_pos : 1 ≤ kmax := by
    have h0 : 0 < k ⟨0, hh⟩ := hkpos ⟨0, hh⟩
    have hle : k ⟨0, hh⟩ ≤ kmax := Finset.le_sup (f := k) (Finset.mem_univ (⟨0, hh⟩ : Fin h))
    omega
  rw [Fintype.card_sigma]
  calc ∑ ℓ : Fin h, Fintype.card ((j : { j : Fin h // ℓ.val + 1 ≤ j.val }) → Fin (k j.1))
      ≤ ∑ _ℓ : Fin h, kmax ^ (h - 1) := by
        apply Finset.sum_le_sum
        intro ℓ _
        rw [Fintype.card_pi]
        have hle_prod : (∏ j : { j : Fin h // ℓ.val + 1 ≤ j.val }, k j.1) ≤
            ∏ _j : { j : Fin h // ℓ.val + 1 ≤ j.val }, kmax :=
          Finset.prod_le_prod fun j _ ↦ Finset.le_sup (f := k) (Finset.mem_univ j.1)
        simp only [Fintype.card_fin]
        calc (∏ j : { j : Fin h // ℓ.val + 1 ≤ j.val }, k j.1)
            ≤ kmax ^ Fintype.card { j : Fin h // ℓ.val + 1 ≤ j.val } := by
              simpa [Finset.prod_const] using hle_prod
          _ ≤ kmax ^ (h - 1) := by
              apply Nat.pow_le_pow_right hkmax_pos
              have hcard_lt : Fintype.card { j : Fin h // ℓ.val + 1 ≤ j.val } < h := by
                have hne : (⟨0, hh⟩ : Fin h) ∉
                    Finset.univ.filter (fun j : Fin h ↦ ℓ.val + 1 ≤ j.val) := by
                  rw [Finset.mem_filter]; simp
                have hss : Finset.univ.filter (fun j : Fin h ↦ ℓ.val + 1 ≤ j.val) ⊂
                    Finset.univ := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
                  have hmem : (⟨0, hh⟩ : Fin h) ∈
                      Finset.univ.filter (fun j : Fin h ↦ ℓ.val + 1 ≤ j.val) := by
                    rw [heq]; exact Finset.mem_univ _
                  exact hne hmem
                have hlt := Finset.card_lt_card hss
                simpa [Fintype.card_subtype] using hlt
              omega
    _ = h * kmax ^ (h - 1) := by simp

private theorem subtreeLeaves_parentNode (B : TreeBlock k) :
    subtreeLeaves B.parentNode = blockLeaves B := by
  ext i
  rw [mem_subtreeLeaves_iff, mem_blockLeaves_iff]
  simp only [mem_subtreeLeaves_iff, leafInSubtree_iff]
  set w := (treeLeafEquiv k).symm i
  constructor
  · intro hw
    refine ⟨w B.level, fun ⟨j, hjle⟩ ↦ ?_⟩
    by_cases hlt : B.level.val < j.val
    · rw [treeBlock_node_snd_of_lt B _ _ hlt]
      exact hw ⟨j, hlt⟩
    · have hjle' : B.level.val ≤ j.val := hjle
      have hj : B.level = j := Fin.ext (by omega)
      subst hj
      rw [treeBlock_node_snd_self]
  · rintro ⟨c, hc⟩ j
    have hlt : B.level.val < j.1.val := by
      have hj : B.level.val + 1 ≤ j.1.val := j.2
      omega
    have h1 := hc ⟨j.1, by change B.level.val ≤ j.1.val; omega⟩
    rw [treeBlock_node_snd_of_lt B c _ hlt] at h1
    exact h1

private theorem subtreeLeaves_leafLevel (B : TreeBlock k) (h0 : B.level.val = 0)
    (c : Fin (k B.level)) :
    subtreeLeaves (B.node c) =
      {treeLeafEquiv k (leafOfTreeNode (B.node c) (Fin.ext h0))} := by
  ext i
  rw [mem_subtreeLeaves_iff, Finset.mem_singleton, leafInSubtree_iff_treeAnc]
  have heq_iff : treeAnc ((treeLeafEquiv k).symm i) (B.node c).1 = B.node c ↔
      treeNodeOfLeaf k ((treeLeafEquiv k).symm i) = B.node c := by
    have h1 : (B.node c).1 = 0 := Fin.ext h0
    rw [h1, treeAnc_zero]
  rw [heq_iff]
  constructor
  · intro h1
    have h2 : (treeLeafEquiv k).symm i = leafOfTreeNode (B.node c) (Fin.ext h0) := by
      apply treeNodeOfLeaf_injective k
      rw [h1, treeNodeOfLeaf_leafOfTreeNode]
    rw [← h2, Equiv.apply_symm_apply]
  · intro h1
    rw [h1, Equiv.symm_apply_apply, treeNodeOfLeaf_leafOfTreeNode]

private theorem subtreeLeaves_parentNode_top (B : TreeBlock k) (hB : B.level.val + 1 = h) :
    subtreeLeaves B.parentNode = Finset.univ := by
  ext i
  simp only [mem_subtreeLeaves_iff, leafInSubtree_iff, Finset.mem_univ, iff_true]
  intro j
  have h1 : B.level.val + 1 ≤ j.1.val := j.2
  have h2 : j.1.val < h := j.1.isLt
  omega

end TreeBlockHelpers

/-! ### Part 2: Theorem `thm:upperbound2` (Depth-`2h` `Aut(T_n^k)`-Symmetric Upper Bound) -/

section UpperBound2

/-- `thm:upperbound2` (`arxiv_version.tex:1058`): for every modulus `m > 0` with `r ≥ 2` distinct
prime divisors and every height `h ≥ 1`, there is a constant `c > 0` (depending only on `m` and
`h`) such that for every branching tuple `k : Fin h → ℕ` with `∀ i, 2 ≤ k i`, there exists an
`Aut(T_n^k)`-symmetric `MOD_m`-circuit of depth `≤ 2 * h` computing `AND_n` (on
`n = treeLeafCount k = ∏ i, k i` inputs) with size `≤ 2^(c * k_max^(1/r) * log k_max)`. -/
theorem upperbound2 {m h : ℕ} (hm : 0 < m) (hr : 2 ≤ m.primeFactors.card) (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : Fin h → ℕ, (∀ j : Fin h, 2 ≤ k j) →
      ∃ C : ModCircuit m (treeLeafCount k),
        C.IsSymmetric (treeAutSubgroup k) ∧
        C.Computes (andFun (treeLeafCount k)) ∧
        C.depth ≤ 2 * h ∧
        (C.size : ℝ) ≤
          (2 : ℝ) ^ (c * ((Finset.univ.sup k : ℕ) : ℝ) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) *
            Real.log ((Finset.univ.sup k : ℕ) : ℝ)) := by
  classical
  set r := m.primeFactors.card
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set cBase : ℝ := (((m + 2) * (2 * m + 5) : ℕ) : ℝ) / Real.log (2 : ℝ)
  set cNest : ℝ := cBase + ((2 * h + 4 : ℕ) : ℝ) / Real.log (2 : ℝ)
  refine ⟨cNest, by positivity, fun k hk2 ↦ ?_⟩
  have hkpos : ∀ j : Fin h, 0 < k j := fun j ↦ by have := hk2 j; omega
  have hClvl : ∀ ℓ : Fin h,
      ∃ Cℓ : ModCircuit m (k ℓ),
        Cℓ.IsSymmetric ⊤ ∧
        Cℓ.Computes (andFun (k ℓ)) ∧
        (∀ u : Cℓ.Gate, Cℓ.gateDepth u ≤ 2) ∧
        (∃ rG : Fin Cℓ.numInternal, Cℓ.root = Sum.inr rG) ∧
        (Cℓ.size : ℝ) ≤
          (2 : ℝ) ^ (cBase * ((k ℓ : ℝ) ^ ((1 : ℝ) / (r : ℝ))) * Real.log (k ℓ : ℝ)) := by
    intro ℓ
    set n := k ℓ
    rcases upperbound1_explicit hm hr n with ⟨Cℓ, hsym, hcomp, _, hdep, hrG, hsz⟩
    refine ⟨Cℓ, hsym, hcomp, hdep, hrG, ?_⟩
    have hn : 2 ≤ n := hk2 ℓ
    set B : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (r : ℝ)))
    set A : ℕ := m * (n + 1)
    have hm2 : 2 ≤ m := by
      rcases Finset.card_pos.mp (by omega : 0 < m.primeFactors.card) with ⟨q₀, hq₀⟩
      exact le_trans (Nat.prime_of_mem_primeFactors hq₀).two_le
        (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hq₀))
    have hr_le_m : r ≤ m := by
      have hsub : m.primeFactors ⊆ Finset.Icc 1 m := fun p hp ↦
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)⟩
      calc r ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
        _ = m := by simp
    have hA2 : 2 ≤ A := by dsimp only [A]; nlinarith
    have hMpow_le : 1 + A ^ (m * B + m) ≤ A ^ (m * B + m + 1) := by
      have h1 : 1 ≤ A ^ (m * B + m) := Nat.one_le_pow _ _ (by omega)
      calc 1 + A ^ (m * B + m) ≤ A ^ (m * B + m) + A ^ (m * B + m) := Nat.add_le_add_right h1 _
        _ = A ^ (m * B + m) * 2 := by ring
        _ ≤ A ^ (m * B + m) * A := Nat.mul_le_mul_left _ hA2
        _ = A ^ (m * B + m + 1) := (pow_succ _ _).symm
    have hfactor_le : 1 + n * m + m + m * m ≤ A ^ 2 := by
      have hsq : A ^ 2 = m * m * n * n + 2 * m * m * n + m * m := by dsimp only [A]; ring
      have hmn : 4 ≤ m * n := by nlinarith
      have hmn2 : m * m * n * n = (m * n) * (m * n) := by ring
      nlinarith
    have hC_le_pow : Cℓ.size ≤ A ^ (m * B + m + 5) := by
      set M := 1 + A ^ (m * B + m)
      have h1 : Cℓ.size ≤ n + 1 + r * (M * (1 + n * m + m + m * m)) := by
        have hsz' : Cℓ.size ≤ n + 1 + r * (M * (1 + n * m + m) + M * (m * m)) := hsz
        have heq : M * (1 + n * m + m) + M * (m * m) = M * (1 + n * m + m + m * m) := by ring
        rwa [heq] at hsz'
      have h2 : r * (M * (1 + n * m + m + m * m)) ≤ A ^ (m * B + m + 4) := by
        calc r * (M * (1 + n * m + m + m * m))
            ≤ A * (A ^ (m * B + m + 1) * A ^ 2) :=
              Nat.mul_le_mul (by dsimp only [A]; nlinarith) (Nat.mul_le_mul hMpow_le hfactor_le)
          _ = A ^ (m * B + m + 4) := by ring
      have h3 : n + 1 ≤ A ^ (m * B + m + 4) := by
        calc n + 1 ≤ A := by dsimp only [A]; nlinarith
          _ = A ^ 1 := (pow_one A).symm
          _ ≤ A ^ (m * B + m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      calc Cℓ.size ≤ A ^ (m * B + m + 4) + A ^ (m * B + m + 4) := le_trans h1 (Nat.add_le_add h3 h2)
        _ = A ^ (m * B + m + 4) * 2 := by ring
        _ ≤ A ^ (m * B + m + 4) * A := Nat.mul_le_mul_left _ hA2
        _ = A ^ (m * B + m + 5) := (pow_succ _ _).symm
    have hA_le_n : A ≤ n ^ (m + 2) := by
      have h2m : 2 * m ≤ 2 ^ (m + 1) := by
        have hlt : m < 2 ^ m := Nat.lt_two_pow_self
        rw [pow_succ']
        omega
      have hpow2 : 2 ^ (m + 1) ≤ n ^ (m + 1) := Nat.pow_le_pow_left hn (m + 1)
      calc A = m * (n + 1) := rfl
        _ ≤ m * (2 * n) := Nat.mul_le_mul_left m (by omega)
        _ = (2 * m) * n := by ring
        _ ≤ n ^ (m + 1) * n := Nat.mul_le_mul_right n (le_trans h2m hpow2)
        _ = n ^ (m + 2) := (pow_succ _ _).symm
    have hC_le_n : Cℓ.size ≤ n ^ ((m + 2) * (m * B + m + 5)) := by
      calc Cℓ.size ≤ A ^ (m * B + m + 5) := hC_le_pow
        _ ≤ (n ^ (m + 2)) ^ (m * B + m + 5) := Nat.pow_le_pow_left hA_le_n _
        _ = n ^ ((m + 2) * (m * B + m + 5)) := (pow_mul _ _ _).symm
    have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    have hB_le : (B : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := Nat.floor_le (by positivity)
    have hexp_le : (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) ≤
        (((m + 2) * (2 * m + 5) : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
      push_cast
      have hinner : (m : ℝ) * (B : ℝ) + (m : ℝ) + 5 ≤
          (2 * (m : ℝ) + 5) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
        have h1 : (m : ℝ) * (B : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg m)
        have h2 : ((m : ℝ) + 5) * 1 ≤ ((m : ℝ) + 5) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hnr_ge1 (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)
      linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hC_real : (Cℓ.size : ℝ) ≤ (n : ℝ) ^ (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hC_le_n
    have hrpow_eq : ∀ E : ℝ, (n : ℝ) ^ E = (2 : ℝ) ^ (E * Real.log (n : ℝ) / Real.log (2 : ℝ)) := by
      intro E
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ)),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
      congr 1
      field_simp
    rw [hrpow_eq] at hC_real
    refine le_trans hC_real (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have h1 : (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        (((m + 2) * (2 * m + 5) : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hexp_le hlogn_pos.le
    calc (((m + 2) * (m * B + m + 5) : ℕ) : ℝ) * Real.log (n : ℝ) / Real.log (2 : ℝ)
        ≤ (((m + 2) * (2 * m + 5) : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) /
            Real.log (2 : ℝ) := div_le_div_of_nonneg_right h1 hlog2_pos.le
      _ = cBase * (n : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (n : ℝ) := by dsimp only [cBase]; ring
  let Cℓ : (ℓ : Fin h) → ModCircuit m (k ℓ) := fun ℓ ↦ (hClvl ℓ).choose
  have hCℓ_sym : ∀ ℓ, (Cℓ ℓ).IsSymmetric ⊤ := fun ℓ ↦ (hClvl ℓ).choose_spec.1
  have hCℓ_comp : ∀ ℓ, (Cℓ ℓ).Computes (andFun (k ℓ)) := fun ℓ ↦ (hClvl ℓ).choose_spec.2.1
  have hCℓ_dep : ∀ ℓ (u : (Cℓ ℓ).Gate), (Cℓ ℓ).gateDepth u ≤ 2 :=
    fun ℓ ↦ (hClvl ℓ).choose_spec.2.2.1
  let rG : (ℓ : Fin h) → Fin (Cℓ ℓ).numInternal :=
    fun ℓ ↦ (hClvl ℓ).choose_spec.2.2.2.1.choose
  have hrG_eq : ∀ ℓ, (Cℓ ℓ).root = Sum.inr (rG ℓ) :=
    fun ℓ ↦ (hClvl ℓ).choose_spec.2.2.2.1.choose_spec
  have hCℓ_sz : ∀ ℓ, ((Cℓ ℓ).size : ℝ) ≤
      (2 : ℝ) ^ (cBase * ((k ℓ : ℝ) ^ ((1 : ℝ) / (r : ℝ))) * Real.log (k ℓ : ℝ)) :=
    fun ℓ ↦ (hClvl ℓ).choose_spec.2.2.2.2
  -- Assemble the nested circuit over `IntIdx = Σ B : TreeBlock k, Fin (Cℓ B.level).numInternal`.
  have : Fintype (TreeBlock k) := Fintype.ofEquiv _ (treeBlockEquivSigma k).symm
  let IntIdx := Σ B : TreeBlock k, Fin (Cℓ B.level).numInternal
  let N : ℕ := Fintype.card IntIdx
  let eInt : IntIdx ≃ Fin N := Fintype.equivFin IntIdx
  let B_root : TreeBlock k :=
    ⟨⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, fun j ↦ absurd j.2 (by
      have := j.1.isLt; change ¬ (h - 1) + 1 ≤ j.1.val; omega)⟩
  let rootGate : Fin N := eInt ⟨B_root, rG B_root.level⟩
  -- For each block `B` and child index `c : Fin (k B.level)`, `childGate B c` is the wire feeding
  -- input `c` of `Cℓ B.level` (either a leaf input if `B.level = 0`, or the child block's root).
  let childGate (B : TreeBlock k) (c : Fin (k B.level)) : Fin (treeLeafCount k) ⊕ IntIdx :=
    if h0 : B.level.val = 0 then
      Sum.inl (treeLeafEquiv k (leafOfTreeNode (B.node c) (Fin.ext h0)))
    else
      Sum.inr ⟨childBlock B (Nat.pos_of_ne_zero h0) c, rG ⟨B.level.val - 1, by omega⟩⟩
  have hchildGate_inj : ∀ B : TreeBlock k, Function.Injective (childGate B) := by
    intro B c₁ c₂ heq
    dsimp only [childGate] at heq
    by_cases h0 : B.level.val = 0
    · simp only [h0, ↓reduceDIte, Sum.inl.injEq] at heq
      apply B.node_injective
      have h1 := (treeLeafEquiv k).injective heq
      rw [← treeNodeOfLeaf_leafOfTreeNode (B.node c₁) (Fin.ext h0),
        ← treeNodeOfLeaf_leafOfTreeNode (B.node c₂) (Fin.ext h0), h1]
    · simp only [h0, ↓reduceDIte, Sum.inr.injEq] at heq
      exact childBlock_injective B (Nat.pos_of_ne_zero h0) (Sigma.mk.inj heq).1
  have hchildGate_ne_self : ∀ (B : TreeBlock k) (c : Fin (k B.level))
      (j' : Fin (Cℓ B.level).numInternal), childGate B c ≠ Sum.inr ⟨B, j'⟩ := by
    intro B c j' heq
    dsimp only [childGate] at heq
    by_cases h0 : B.level.val = 0
    · simp only [h0, ↓reduceDIte] at heq
      cases heq
    · simp only [h0, ↓reduceDIte, Sum.inr.injEq] at heq
      have hB := congrArg TreeBlock.level (Sigma.mk.inj heq).1
      have hval : B.level.val - 1 = B.level.val := congrArg Fin.val hB
      omega
  let multRaw (u : Fin (treeLeafCount k) ⊕ IntIdx) (v : IntIdx) : ℕ :=
    match u with
    | Sum.inr ⟨B', j'⟩ =>
      if hB : B' = v.1 then (Cℓ v.1.level).mult (Sum.inr (hB ▸ j')) v.2
      else if hc : ∃ c : Fin (k v.1.level), childGate v.1 c = Sum.inr ⟨B', j'⟩ then
        (Cℓ v.1.level).mult (Sum.inl hc.choose) v.2
      else 0
    | Sum.inl i =>
      if hc : ∃ c : Fin (k v.1.level), childGate v.1 c = Sum.inl i then
        (Cℓ v.1.level).mult (Sum.inl hc.choose) v.2
      else 0
  have hmultRaw_same : ∀ (B : TreeBlock k) (j' j : Fin (Cℓ B.level).numInternal),
      multRaw (Sum.inr ⟨B, j'⟩) ⟨B, j⟩ = (Cℓ B.level).mult (Sum.inr j') j := by
    intro B j' j
    simp [multRaw]
  have hmultRaw_child : ∀ (B : TreeBlock k) (c : Fin (k B.level))
    (j : Fin (Cℓ B.level).numInternal),
      multRaw (childGate B c) ⟨B, j⟩ = (Cℓ B.level).mult (Sum.inl c) j := by
    intro B c j
    cases hu : childGate B c with
    | inl i =>
      dsimp only [multRaw]
      have hex : ∃ c' : Fin (k B.level), childGate B c' = Sum.inl i := ⟨c, hu⟩
      simp only [hex, ↓reduceDIte]
      have hceq : hex.choose = c := hchildGate_inj B (hex.choose_spec.trans hu.symm)
      rw [hceq]
    | inr p =>
      rcases p with ⟨B', j'⟩
      dsimp only [multRaw]
      have hne : B' ≠ B := fun hB ↦ by
        subst hB
        exact hchildGate_ne_self B' c j' hu
      have hex : ∃ c' : Fin (k B.level), childGate B c' = Sum.inr ⟨B', j'⟩ := ⟨c, hu⟩
      simp only [hne, hex, ↓reduceDIte]
      have hceq : hex.choose = c := hchildGate_inj B (hex.choose_spec.trans hu.symm)
      rw [hceq]
  have hmultRaw_zero : ∀ (u : Fin (treeLeafCount k) ⊕ IntIdx) (B : TreeBlock k)
      (j : Fin (Cℓ B.level).numInternal),
      (∀ j' : Fin (Cℓ B.level).numInternal, u ≠ Sum.inr ⟨B, j'⟩) →
      (∀ c : Fin (k B.level), u ≠ childGate B c) →
      multRaw u ⟨B, j⟩ = 0 := by
    intro u B j h1 h2
    cases u with
    | inl i =>
      dsimp only [multRaw]
      have hno : ¬ ∃ c : Fin (k B.level), childGate B c = Sum.inl i :=
        fun ⟨c, hc⟩ ↦ h2 c hc.symm
      simp only [hno, ↓reduceDIte]
    | inr p =>
      rcases p with ⟨B', j'⟩
      dsimp only [multRaw]
      have hne : B' ≠ B := fun hB ↦ by subst hB; exact h1 j' rfl
      have hno : ¬ ∃ c : Fin (k B.level), childGate B c = Sum.inr ⟨B', j'⟩ :=
        fun ⟨c, hc⟩ ↦ h2 c hc.symm
      simp only [hne, hno, ↓reduceDIte]
  -- Key sum decomposition for ANY weight function `f`!
  have hsum_multRaw : ∀ (B : TreeBlock k) (j : Fin (Cℓ B.level).numInternal)
      (f : (Fin (treeLeafCount k) ⊕ IntIdx) → ℕ),
      (∑ u : Fin (treeLeafCount k) ⊕ IntIdx, multRaw u ⟨B, j⟩ * f u) =
        (∑ c : Fin (k B.level), (Cℓ B.level).mult (Sum.inl c) j * f (childGate B c)) +
        (∑ j' : Fin (Cℓ B.level).numInternal,
          (Cℓ B.level).mult (Sum.inr j') j * f (Sum.inr ⟨B, j'⟩)) := by
    intro B j f
    let S₁ : Finset (Fin (treeLeafCount k) ⊕ IntIdx) := Finset.univ.image (childGate B)
    let S₂ : Finset (Fin (treeLeafCount k) ⊕ IntIdx) :=
      Finset.univ.image (fun j' : Fin (Cℓ B.level).numInternal ↦ Sum.inr ⟨B, j'⟩)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      rcases Finset.mem_image.mp hu1 with ⟨c, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨j', _, heq⟩
      exact hchildGate_ne_self B c j' heq.symm
    have hsub : (∑ u : Fin (treeLeafCount k) ⊕ IntIdx, multRaw u ⟨B, j⟩ * f u) =
        ∑ u ∈ S₁ ∪ S₂, multRaw u ⟨B, j⟩ * f u := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists] at hu
      have hz := hmultRaw_zero u B j (fun j' h ↦ hu.2 j' h.symm) (fun c h ↦ hu.1 c h.symm)
      rw [hz, zero_mul]
    rw [hsub, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image (fun c₁ _ c₂ _ heq ↦ hchildGate_inj B heq)]
      apply Finset.sum_congr rfl
      intro c _
      rw [hmultRaw_child]
    · rw [Finset.sum_image (fun j₁ _ j₂ _ heq ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2)]
      apply Finset.sum_congr rfl
      intro j' _
      rw [hmultRaw_same]
  -- Define the nested `ModCircuit m (treeLeafCount k)`!
  let liftWire (u : Fin (treeLeafCount k) ⊕ Fin N) : Fin (treeLeafCount k) ⊕ IntIdx :=
    match u with | Sum.inl i => Sum.inl i | Sum.inr j' => Sum.inr (eInt.symm j')
  let unliftWire (u : Fin (treeLeafCount k) ⊕ IntIdx) : Fin (treeLeafCount k) ⊕ Fin N :=
    match u with | Sum.inl i => Sum.inl i | Sum.inr v => Sum.inr (eInt v)
  have hlift_unlift : ∀ u, liftWire (unliftWire u) = u := by
    rintro (i | v) <;> simp [liftWire, unliftWire]
  have hunlift_lift : ∀ u, unliftWire (liftWire u) = u := by
    rintro (i | j) <;> simp [liftWire, unliftWire]
  let eWire : (Fin (treeLeafCount k) ⊕ Fin N) ≃ (Fin (treeLeafCount k) ⊕ IntIdx) :=
    ⟨liftWire, unliftWire, hunlift_lift, hlift_unlift⟩
  let rk : Fin (treeLeafCount k) ⊕ Fin N → ℕ
    | Sum.inl _ => 0
    | Sum.inr j => 3 * (eInt.symm j).1.level.val + 1 +
        (Cℓ (eInt.symm j).1.level).gateDepth (Sum.inr (eInt.symm j).2)
  let C : ModCircuit m (treeLeafCount k) :=
    { numInternal := N
      root := Sum.inr rootGate
      accept := fun j ↦ (Cℓ (eInt.symm j).1.level).accept (eInt.symm j).2
      mult := fun u j ↦ multRaw (liftWire u) (eInt.symm j)
      acyclic := by
        refine Subrelation.wf ?_ (InvImage.wf rk wellFounded_lt)
        intro u v h
        cases v with
        | inl _ => exact False.elim h
        | inr j =>
          change rk u < rk (Sum.inr j)
          rcases hj : eInt.symm j with ⟨B, jB⟩
          have hpos : 0 < multRaw (liftWire u) ⟨B, jB⟩ := by
            change 0 < multRaw (liftWire u) (eInt.symm j) at h
            rwa [hj] at h
          have hrk_v : rk (Sum.inr j) =
              3 * B.level.val + 1 + (Cℓ B.level).gateDepth (Sum.inr jB) := by
            dsimp only [rk]; rw [hj]
          rw [hrk_v]
          cases u with
          | inl i =>
            dsimp only [rk]; omega
          | inr j' =>
            rcases hj' : eInt.symm j' with ⟨B', jB'⟩
            have hrk_u : rk (Sum.inr j') =
                3 * B'.level.val + 1 + (Cℓ B'.level).gateDepth (Sum.inr jB') := by
              dsimp only [rk]; rw [hj']
            rw [hrk_u]
            have hpos' : 0 < multRaw (Sum.inr ⟨B', jB'⟩) ⟨B, jB⟩ := by
              simpa [liftWire, hj'] using hpos
            dsimp only [multRaw] at hpos'
            by_cases hB : B' = B
            · subst hB
              simp only [↓reduceDIte] at hpos'
              have hlt := (Cℓ B'.level).gateDepth_lt_of_mult_pos hpos'
              omega
            · simp only [hB, ↓reduceDIte] at hpos'
              by_cases hc : ∃ c : Fin (k B.level), childGate B c = Sum.inr ⟨B', jB'⟩
              · rcases hc with ⟨c, hceq⟩
                dsimp only [childGate] at hceq
                by_cases h0 : B.level.val = 0
                · simp only [h0, ↓reduceDIte] at hceq; cases hceq
                · simp only [h0, ↓reduceDIte, Sum.inr.injEq] at hceq
                  have hB'lev : B'.level.val = B.level.val - 1 := by
                    have h1 := congrArg TreeBlock.level (Sigma.mk.inj hceq).1.symm
                    exact congrArg Fin.val h1
                  have hdep_le : (Cℓ B'.level).gateDepth (Sum.inr jB') ≤ 2 :=
                    hCℓ_dep B'.level (Sum.inr jB')
                  omega
              · simp only [hc, ↓reduceDIte] at hpos'; omega }
  -- Step 1: Depth bound `C.gateDepth (Sum.inr (eInt ⟨B, j⟩)) ≤ 2 * B.level.val + (Cℓ
  -- B.level).gateDepth (Sum.inr j)`.
  have hdepth_ind : ∀ (d : ℕ) (B : TreeBlock k), B.level.val = d →
      ∀ (j : Fin (Cℓ B.level).numInternal),
        C.gateDepth (Sum.inr (eInt ⟨B, j⟩)) ≤
          2 * d + (Cℓ B.level).gateDepth (Sum.inr j) := by
    intro d
    induction d with
    | zero =>
      intro B hB0 j
      induction hj : (Sum.inr j : (Cℓ B.level).Gate) using (Cℓ B.level).acyclic.induction
        generalizing j with
      | h g ih =>
        subst hj
        rw [C.gateDepth_inr]
        apply Finset.sup_le
        intro u _
        by_cases hpos : 0 < C.mult u (eInt ⟨B, j⟩)
        · simp only [hpos, ↓reduceIte]
          have hpos' : 0 < multRaw (liftWire u) ⟨B, j⟩ := by simpa [C] using hpos
          cases hu : liftWire u with
          | inl i =>
            have hu_inl : u = Sum.inl i := by
              rw [← hunlift_lift u, hu]
            rw [hu_inl, C.gateDepth_inl]
            have hex : ∃ c : Fin (k B.level), childGate B c = Sum.inl i := by
              rw [hu] at hpos'; dsimp only [multRaw] at hpos'
              by_contra hno; simp only [hno, ↓reduceDIte] at hpos'; omega
            rcases hex with ⟨c, hceq⟩
            rw [hu, ← hceq, hmultRaw_child] at hpos'
            have hlt := (Cℓ B.level).gateDepth_lt_of_mult_pos hpos'
            omega
          | inr p =>
            rcases p with ⟨B', j'⟩
            have hu_inr : u = Sum.inr (eInt ⟨B', j'⟩) := by
              rw [← hunlift_lift u, hu]
            rw [hu_inr]
            rw [hu] at hpos'
            have hBeq : B' = B := by
              dsimp only [multRaw] at hpos'
              by_contra hne
              simp only [hne, ↓reduceDIte] at hpos'
              have hno : ¬ ∃ c : Fin (k B.level), childGate B c = Sum.inr ⟨B', j'⟩ := by
                rintro ⟨c, hc⟩; simp [childGate, hB0] at hc
              simp only [hno, ↓reduceDIte] at hpos'; omega
            subst hBeq
            rw [hmultRaw_same] at hpos'
            have hih := ih (Sum.inr j') hpos' j' rfl
            have hlt := (Cℓ B'.level).gateDepth_lt_of_mult_pos hpos'
            omega
        · simp only [hpos, ↓reduceIte]; exact Nat.zero_le _
    | succ d ih_d =>
      intro B hBd j
      induction hj : (Sum.inr j : (Cℓ B.level).Gate) using (Cℓ B.level).acyclic.induction
        generalizing j with
      | h g ih =>
        subst hj
        rw [C.gateDepth_inr]
        apply Finset.sup_le
        intro u _
        by_cases hpos : 0 < C.mult u (eInt ⟨B, j⟩)
        · simp only [hpos, ↓reduceIte]
          have hpos' : 0 < multRaw (liftWire u) ⟨B, j⟩ := by simpa [C] using hpos
          cases hu : liftWire u with
          | inl i =>
            rw [hu] at hpos'; dsimp only [multRaw] at hpos'
            have hno : ¬ ∃ c : Fin (k B.level), childGate B c = Sum.inl i := by
              rintro ⟨c, hc⟩; simp [childGate, hBd] at hc
            simp only [hno, ↓reduceDIte] at hpos'; omega
          | inr p =>
            rcases p with ⟨B', j'⟩
            have hu_inr : u = Sum.inr (eInt ⟨B', j'⟩) := by
              rw [← hunlift_lift u, hu]
            rw [hu_inr]
            rw [hu] at hpos'
            by_cases hBeq : B' = B
            · subst hBeq
              rw [hmultRaw_same] at hpos'
              have hih := ih (Sum.inr j') hpos' j' rfl
              have hlt := (Cℓ B'.level).gateDepth_lt_of_mult_pos hpos'
              omega
            · have hex : ∃ c : Fin (k B.level), childGate B c = Sum.inr ⟨B', j'⟩ := by
                dsimp only [multRaw] at hpos'
                simp only [hBeq, ↓reduceDIte] at hpos'
                by_contra hno; simp only [hno, ↓reduceDIte] at hpos'; omega
              rcases hex with ⟨c, hceq⟩
              rw [← hceq, hmultRaw_child] at hpos'
              have hlt := (Cℓ B.level).gateDepth_lt_of_mult_pos hpos'
              have hB'lev : B'.level.val = d := by
                have hne0 : B.level.val ≠ 0 := by omega
                simp only [childGate, hne0, ↓reduceDIte, Sum.inr.injEq] at hceq
                have h1 := congrArg TreeBlock.level (Sigma.mk.inj hceq).1.symm
                have h2 := congrArg Fin.val h1
                change B'.level.val = B.level.val - 1 at h2
                omega
              have hch_dep := ih_d B' hB'lev j'
              have h2 := hCℓ_dep B'.level (Sum.inr j')
              omega
        · simp only [hpos, ↓reduceIte]; exact Nat.zero_le _
  -- Step 2: Evaluation correctness!
  let subtreeAnd (v : TreeNode k) (x : Fin (treeLeafCount k) → Bool) : Bool :=
    decide (∀ i ∈ subtreeLeaves v, x i = true)
  have heval_ind : ∀ (x : Fin (treeLeafCount k) → Bool) (d : ℕ) (B : TreeBlock k),
      B.level.val = d → ∀ (j : Fin (Cℓ B.level).numInternal),
        C.evalGate x (Sum.inr (eInt ⟨B, j⟩)) =
          (Cℓ B.level).evalGate (fun c ↦ subtreeAnd (B.node c) x) (Sum.inr j) := by
    intro x d
    induction d with
    | zero =>
      intro B hB0 j
      induction hj : (Sum.inr j : (Cℓ B.level).Gate) using (Cℓ B.level).acyclic.induction
        generalizing j with
      | h g ih =>
        subst hj
        rw [C.evalGate_inr, (Cℓ B.level).evalGate_inr]
        have hacc : C.accept (eInt ⟨B, j⟩) = (Cℓ B.level).accept j := by
          dsimp only [C]; rw [eInt.symm_apply_apply]
        rw [hacc]
        congr 3
        rw [Fintype.sum_equiv eWire
          (fun u ↦ C.mult u (eInt ⟨B, j⟩) * (C.evalGate x u).toNat)
          (fun w ↦ multRaw w ⟨B, j⟩ * (C.evalGate x (unliftWire w)).toNat)
          (fun u ↦ by simp [C, eWire, hunlift_lift])]
        rw [hsum_multRaw B j (fun w ↦ (C.evalGate x (unliftWire w)).toNat), Fintype.sum_sum_type]
        congr 1
        · apply Finset.sum_congr rfl
          intro c _
          congr 2
          rw [(Cℓ B.level).evalGate_inl]
          have hch : unliftWire (childGate B c) =
              Sum.inl (treeLeafEquiv k (leafOfTreeNode (B.node c) (Fin.ext hB0))) := by
            simp [childGate, hB0, unliftWire]
          rw [hch, C.evalGate_inl]
          dsimp only [subtreeAnd]
          rw [subtreeLeaves_leafLevel B hB0 c]
          cases hxi : x (treeLeafEquiv k (leafOfTreeNode (B.node c) (Fin.ext hB0))) <;> simp [hxi]
        · apply Finset.sum_congr rfl
          intro j' _
          by_cases hpos : 0 < (Cℓ B.level).mult (Sum.inr j') j
          · congr 2
            exact ih (Sum.inr j') hpos j' rfl
          · have hz : (Cℓ B.level).mult (Sum.inr j') j = 0 := Nat.eq_zero_of_not_pos hpos
            simp [hz]
    | succ d ih_d =>
      intro B hBd j
      induction hj : (Sum.inr j : (Cℓ B.level).Gate) using (Cℓ B.level).acyclic.induction
        generalizing j with
      | h g ih =>
        subst hj
        rw [C.evalGate_inr, (Cℓ B.level).evalGate_inr]
        have hacc : C.accept (eInt ⟨B, j⟩) = (Cℓ B.level).accept j := by
          dsimp only [C]; rw [eInt.symm_apply_apply]
        rw [hacc]
        congr 3
        rw [Fintype.sum_equiv eWire
          (fun u ↦ C.mult u (eInt ⟨B, j⟩) * (C.evalGate x u).toNat)
          (fun w ↦ multRaw w ⟨B, j⟩ * (C.evalGate x (unliftWire w)).toNat)
          (fun u ↦ by simp [C, eWire, hunlift_lift])]
        rw [hsum_multRaw B j (fun w ↦ (C.evalGate x (unliftWire w)).toNat), Fintype.sum_sum_type]
        congr 1
        · apply Finset.sum_congr rfl
          intro c _
          congr 2
          rw [(Cℓ B.level).evalGate_inl]
          have hne0 : B.level.val ≠ 0 := by omega
          set B' := childBlock B (Nat.pos_of_ne_zero hne0) c
          have hch : unliftWire (childGate B c) = Sum.inr (eInt ⟨B', rG B'.level⟩) := by
            simp [childGate, hne0, unliftWire, B', childBlock]
          rw [hch]
          have hB'lev : B'.level.val = d := by change B.level.val - 1 = d; omega
          have hih := ih_d B' hB'lev (rG B'.level)
          rw [hih, ← hrG_eq B'.level, ← (Cℓ B'.level).eval_eq,
            (Cℓ B'.level).computes_iff.mp (hCℓ_comp B'.level)]
          rw [Bool.eq_iff_iff, andFun_eq_true_iff]
          simp only [subtreeAnd, decide_eq_true_eq]
          rw [← parentNode_childBlock B (Nat.pos_of_ne_zero hne0) c, subtreeLeaves_parentNode B']
          simp only [mem_blockLeaves_iff]
          exact ⟨fun h i ⟨c', hc'⟩ ↦ h c' i hc', fun h c' i hc' ↦ h i ⟨c', hc'⟩⟩
        · apply Finset.sum_congr rfl
          intro j' _
          by_cases hpos : 0 < (Cℓ B.level).mult (Sum.inr j') j
          · congr 2
            exact ih (Sum.inr j') hpos j' rfl
          · have hz : (Cℓ B.level).mult (Sum.inr j') j = 0 := Nat.eq_zero_of_not_pos hpos
            simp [hz]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · -- Step 3: `Aut(T_n^k)`-symmetry of `C`!
    rw [ModCircuit.isSymmetric_iff]
    intro π hπ
    rcases mem_treeAutSubgroup_iff.mp hπ with ⟨σ, rfl⟩
    -- For each block `B`, pick an automorphism of `Cℓ B.level` realizing `actBlockChild σ B`!
    have hα : ∀ B : TreeBlock k,
        ∃ α : (Cℓ B.level).autGroup, (Cℓ B.level).restrictInputs α = actBlockChild σ B := fun B ↦
      (Cℓ B.level).isSymmetric_iff.mp (hCℓ_sym B.level) (actBlockChild σ B) trivial
    let α : (B : TreeBlock k) → (Cℓ B.level).autGroup := fun B ↦ (hα B).choose
    have hα_res : ∀ B, (Cℓ B.level).restrictInputs (α B) = actBlockChild σ B :=
      fun B ↦ (hα B).choose_spec
    have hα_aut : ∀ B, (Cℓ B.level).IsAut (α B).1 :=
      fun B ↦ ModCircuit.isAut_of_mem_autGroup (α B).2
    -- Extract the induced permutation `ψ B : Equiv.Perm (Fin (Cℓ B.level).numInternal)`.
    let ψFun (B : TreeBlock k) (j : Fin (Cℓ B.level).numInternal) :
        Fin (Cℓ B.level).numInternal := ((hα_aut B).map_inr j).choose
    have hψFun : ∀ B j, (α B).1 (Sum.inr j) = Sum.inr (ψFun B j) :=
      fun B j ↦ ((hα_aut B).map_inr j).choose_spec
    let ψInv (B : TreeBlock k) (j : Fin (Cℓ B.level).numInternal) :
        Fin (Cℓ B.level).numInternal :=
      ((ModCircuit.isAut_of_mem_autGroup ((α B)⁻¹).2).map_inr j).choose
    have hψInv : ∀ B j, ((α B)⁻¹).1 (Sum.inr j) = Sum.inr (ψInv B j) :=
      fun B j ↦ ((ModCircuit.isAut_of_mem_autGroup ((α B)⁻¹).2).map_inr j).choose_spec
    have hψ_left : ∀ B j, ψInv B (ψFun B j) = j := fun B j ↦ by
      apply Sum.inr.inj
      rw [← hψInv B (ψFun B j), ← hψFun B j]
      exact (α B).1.symm_apply_apply _
    have hψ_right : ∀ B j, ψFun B (ψInv B j) = j := fun B j ↦ by
      apply Sum.inr.inj
      rw [← hψFun B (ψInv B j), ← hψInv B j]
      exact (α B).1.apply_symm_apply _
    have hψ_root : ∀ B, ψFun B (rG B.level) = rG B.level := fun B ↦ by
      apply Sum.inr.inj
      rw [← hψFun B (rG B.level), ← hrG_eq B.level]
      exact (hα_aut B).map_root
    have hα_inl : ∀ B (c : Fin (k B.level)),
        (α B).1 (Sum.inl c) = Sum.inl (actBlockChild σ B c) := fun B c ↦ by
      rw [← hα_res B]
      exact (Cℓ B.level).restrictInputs_spec (α B) c
    have hψInv_heq : ∀ (B₁ B₂ : TreeBlock k) (_ : B₁ = B₂)
        (x : Fin (Cℓ B₁.level).numInternal) (y : Fin (Cℓ B₂.level).numInternal),
        HEq x y → HEq (ψInv B₁ x) (ψInv B₂ y) := by
      rintro B₁ _ rfl x y h; rw [eq_of_heq h]
    let toInt : IntIdx → IntIdx := fun ⟨B, j⟩ ↦ ⟨actBlock σ B, ψFun B j⟩
    let invInt : IntIdx → IntIdx := fun ⟨B, j⟩ ↦ ⟨actBlock σ⁻¹ B, ψInv (actBlock σ⁻¹ B) j⟩
    have hact_inv : ∀ B, actBlock σ⁻¹ (actBlock σ B) = B := fun B ↦ by
      rw [← actBlock_mul, inv_mul_cancel, actBlock_one]
    have hact_inv' : ∀ B, actBlock σ (actBlock σ⁻¹ B) = B := fun B ↦ by
      rw [← actBlock_mul, mul_inv_cancel, actBlock_one]
    let σInt : Equiv.Perm IntIdx :=
      { toFun := toInt
        invFun := invInt
        left_inv := fun ⟨B, j⟩ ↦ by
          dsimp only [toInt, invInt]
          exact Sigma.ext (hact_inv B)
            (HEq.trans (hψInv_heq _ _ (hact_inv B) _ _ HEq.rfl) (heq_of_eq (hψ_left B j)))
        right_inv := fun ⟨B, j⟩ ↦ by
          dsimp only [toInt, invInt]
          exact Sigma.ext (hact_inv' B) (heq_of_eq (hψ_right (actBlock σ⁻¹ B) j)) }
    let σWire : Equiv.Perm (Fin (treeLeafCount k) ⊕ IntIdx) :=
      Equiv.sumCongr (treeAutToPerm k σ) σInt
    let σFin : Equiv.Perm (Fin N) := eInt.permCongr σInt
    let σGate : Equiv.Perm C.Gate := Equiv.sumCongr (treeAutToPerm k σ) σFin
    -- Key equivariance: `σWire (childGate B c) = childGate (actBlock σ B) (actBlockChild σ B c)`!
    have hσWire_child : ∀ (B : TreeBlock k) (c : Fin (k B.level)),
        σWire (childGate B c) = childGate (actBlock σ B) (actBlockChild σ B c) := by
      intro B c
      dsimp only [childGate]
      by_cases h0 : B.level.val = 0
      · have h0' : (actBlock σ B).level.val = 0 := h0
        simp only [h0, h0', ↓reduceDIte]
        change Sum.inl (treeAutToPerm k σ
            (treeLeafEquiv k (leafOfTreeNode (B.node c) (Fin.ext h0)))) =
          Sum.inl (treeLeafEquiv k
            (leafOfTreeNode ((actBlock σ B).node (actBlockChild σ B c)) (Fin.ext h0')))
        congr 1
        rw [treeAutToPerm_apply, Equiv.symm_apply_apply]
        congr 1
        apply treeNodeOfLeaf_injective k
        rw [treeNodeOfLeaf_treeAutActLeaf, treeNodeOfLeaf_leafOfTreeNode,
          treeNodeOfLeaf_leafOfTreeNode, treeAut_blockNode_eq]
      · have h0' : (actBlock σ B).level.val ≠ 0 := h0
        simp only [h0, h0', ↓reduceDIte]
        change Sum.inr (toInt ⟨childBlock B (Nat.pos_of_ne_zero h0) c,
            rG ⟨B.level.val - 1, by omega⟩⟩) =
          Sum.inr ⟨childBlock (actBlock σ B) (Nat.pos_of_ne_zero h0') (actBlockChild σ B c),
            rG ⟨(actBlock σ B).level.val - 1, by omega⟩⟩
        congr 1
        dsimp only [toInt]
        have hchB := actBlock_childBlock σ B (Nat.pos_of_ne_zero h0) c
        have hrg := hψ_root (childBlock B (Nat.pos_of_ne_zero h0) c)
        exact Sigma.ext hchB (heq_of_eq hrg)
    have hmultRaw_aut : ∀ (u : Fin (treeLeafCount k) ⊕ IntIdx) (v : IntIdx),
        multRaw (σWire u) (σInt v) = multRaw u v := by
      intro u ⟨B, j⟩
      change multRaw (σWire u) ⟨actBlock σ B, ψFun B j⟩ = multRaw u ⟨B, j⟩
      by_cases h1 : ∃ j' : Fin (Cℓ B.level).numInternal, u = Sum.inr ⟨B, j'⟩
      · rcases h1 with ⟨j', rfl⟩
        change multRaw (Sum.inr ⟨actBlock σ B, ψFun B j'⟩) ⟨actBlock σ B, ψFun B j⟩ =
          multRaw (Sum.inr ⟨B, j'⟩) ⟨B, j⟩
        rw [hmultRaw_same (actBlock σ B) (ψFun B j') (ψFun B j), hmultRaw_same]
        have hm' := (hα_aut B).map_mult (Sum.inr j') j (ψFun B j) (hψFun B j)
        rwa [hψFun B j'] at hm'
      · by_cases h2 : ∃ c : Fin (k B.level), u = childGate B c
        · rcases h2 with ⟨c, rfl⟩
          rw [hσWire_child, hmultRaw_child (actBlock σ B) (actBlockChild σ B c) (ψFun B j),
            hmultRaw_child]
          have hm' := (hα_aut B).map_mult (Sum.inl c) j (ψFun B j) (hψFun B j)
          rwa [hα_inl B c] at hm'
        · push Not at h1 h2
          rw [hmultRaw_zero u B j h1 h2]
          apply hmultRaw_zero (σWire u) (actBlock σ B) (ψFun B j)
          · intro j' heq
            have hj' : u = σWire.symm (Sum.inr ⟨actBlock σ B, j'⟩) := by
              rw [← heq, Equiv.symm_apply_apply]
            have hinv_eq : σWire.symm (Sum.inr ⟨actBlock σ B, j'⟩) =
                Sum.inr ⟨B, ψInv B j'⟩ := by
              change Sum.inr (invInt ⟨actBlock σ B, j'⟩) = Sum.inr ⟨B, ψInv B j'⟩
              congr 1
              dsimp only [invInt]
              exact Sigma.ext (hact_inv B) (hψInv_heq _ _ (hact_inv B) _ _ HEq.rfl)
            exact h1 (ψInv B j') (hj'.trans hinv_eq)
          · intro c' heq
            have hc : u = childGate B ((actBlockChild σ B)⁻¹ c') := by
              apply σWire.injective
              rw [heq, hσWire_child]
              congr 1
              exact ((actBlockChild σ B).apply_symm_apply c').symm
            exact h2 ((actBlockChild σ B)⁻¹ c') hc
    have hAut : C.IsAut σGate :=
      { map_root := by
          change Sum.inr (σFin rootGate) = Sum.inr rootGate
          congr 1
          dsimp only [σFin, rootGate, Equiv.permCongr_apply]
          rw [eInt.symm_apply_apply]
          congr 1
          change toInt ⟨B_root, rG B_root.level⟩ = ⟨B_root, rG B_root.level⟩
          dsimp only [toInt]
          have hBroot_fix : actBlock σ B_root = B_root := by
            apply treeBlock_ext_parentNode
            rw [parentNode_actBlock]
            have hlev : (σ.1 B_root.parentNode).1 = B_root.parentNode.1 :=
              (isTreeAut_of_mem σ.2).map_level _
            refine Sigma.ext hlev ?_
            refine treePath_heq (congrArg Fin.val hlev) _ _ fun j _ h₂ ↦ ?_
            have h1 : B_root.level.val + 1 ≤ j.val := h₂
            have hlt : j.val < h := j.isLt
            have hB : B_root.level.val = h - 1 := rfl
            omega
          refine Sigma.ext hBroot_fix ?_
          rw [hψ_root B_root]
          rfl
        map_inl := fun i ↦ ⟨treeAutToPerm k σ i, rfl⟩
        map_inr := fun j ↦ ⟨σFin j, rfl⟩
        map_accept := fun j j' hjj' ↦ by
          have hj' : j' = σFin j := (Sum.inr.inj hjj').symm
          subst hj'
          have heq : eInt.symm (σFin j) = σInt (eInt.symm j) := by
            simp [σFin, Equiv.permCongr_apply]
          change (Cℓ (eInt.symm (σFin j)).1.level).accept (eInt.symm (σFin j)).2 =
            (Cℓ (eInt.symm j).1.level).accept (eInt.symm j).2
          rw [heq]
          rcases eInt.symm j with ⟨B, jB⟩
          exact (hα_aut B).map_accept jB (ψFun B jB) (hψFun B jB)
        map_mult := fun u j j' hjj' ↦ by
          have hj' : j' = σFin j := (Sum.inr.inj hjj').symm
          subst hj'
          have heq_j : eInt.symm (σFin j) = σInt (eInt.symm j) := by
            simp [σFin, Equiv.permCongr_apply]
          have heq_u : liftWire (σGate u) = σWire (liftWire u) := by
            cases u with
            | inl i => rfl
            | inr j₀ =>
              change Sum.inr (eInt.symm (σFin j₀)) = Sum.inr (σInt (eInt.symm j₀))
              simp [σFin, Equiv.permCongr_apply]
          change multRaw (liftWire (σGate u)) (eInt.symm (σFin j)) =
            multRaw (liftWire u) (eInt.symm j)
          rw [heq_j, heq_u]
          exact hmultRaw_aut (liftWire u) (eInt.symm j) }
    refine ⟨⟨σGate, ModCircuit.mem_autGroup_iff.mpr hAut⟩, Equiv.Perm.ext fun i ↦ ?_⟩
    have h1 := C.restrictInputs_spec ⟨σGate, ModCircuit.mem_autGroup_iff.mpr hAut⟩ i
    exact (Sum.inl.inj h1).symm
  · -- Step 4: `C.Computes (andFun (treeLeafCount k))`!
    rw [C.computes_iff]
    intro x
    rw [C.eval_eq]
    change C.evalGate x (Sum.inr (eInt ⟨B_root, rG B_root.level⟩)) = andFun (treeLeafCount k) x
    rw [heval_ind x (h - 1) B_root rfl (rG B_root.level), ← hrG_eq B_root.level,
      ← (Cℓ B_root.level).eval_eq, (Cℓ B_root.level).computes_iff.mp (hCℓ_comp B_root.level)]
    rw [Bool.eq_iff_iff, andFun_eq_true_iff, andFun_eq_true_iff]
    simp only [subtreeAnd, decide_eq_true_eq]
    have huniv : blockLeaves B_root = Finset.univ := by
      rw [← subtreeLeaves_parentNode B_root,
        subtreeLeaves_parentNode_top B_root (by change h - 1 + 1 = h; omega)]
    constructor
    · intro hall i
      have hi : i ∈ blockLeaves B_root := by rw [huniv]; exact Finset.mem_univ i
      rcases mem_blockLeaves_iff.mp hi with ⟨c, hc⟩
      exact hall c i hc
    · intro hall c i _
      exact hall i
  · -- Step 5: `C.depth ≤ 2 * h`!
    rw [C.depth_eq]
    change C.gateDepth (Sum.inr (eInt ⟨B_root, rG B_root.level⟩)) ≤ 2 * h
    have h1 := hdepth_ind (h - 1) B_root rfl (rG B_root.level)
    have h2 := hCℓ_dep B_root.level (Sum.inr (rG B_root.level))
    omega
  · -- Step 6: Size bound `(C.size : ℝ) ≤ 2^(cNest * k_max^(1/r) * log k_max)`!
    set kmax := Finset.univ.sup k
    have hkmax2 : 2 ≤ kmax := by
      have h0 : 2 ≤ k ⟨0, hh⟩ := hk2 ⟨0, hh⟩
      have hle : k ⟨0, hh⟩ ≤ kmax := Finset.le_sup (f := k) (Finset.mem_univ (⟨0, hh⟩ : Fin h))
      omega
    have hn_le : treeLeafCount k ≤ kmax ^ h := by
      rw [treeLeafCount_eq_prod]
      calc ∏ j : Fin h, k j
          ≤ ∏ _j : Fin h, kmax :=
            Finset.prod_le_prod fun j _ ↦ Finset.le_sup (f := k) (Finset.mem_univ j)
        _ = kmax ^ h := by simp
    have hcard_blocks : Fintype.card (TreeBlock k) ≤ h * kmax ^ (h - 1) := by
      rw [Fintype.card_congr (treeBlockEquivSigma k)]
      exact card_treeBlock_sigma_le hh hkpos
    -- Bound `C.size` via sum of block circuit sizes!
    have hedge_eq : C.edgeCount = ∑ B : TreeBlock k, (Cℓ B.level).edgeCount := by
      simp only [ModCircuit.edgeCount_eq_sum]
      rw [Finset.sum_comm]
      rw [Fintype.sum_equiv eInt.symm
        (fun j ↦ ∑ u : C.Gate, C.mult u j)
        (fun v ↦ ∑ u : C.Gate, multRaw (liftWire u) v)
        (fun _ ↦ rfl)]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro B _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_equiv eWire
        (fun u ↦ multRaw (liftWire u) ⟨B, j⟩)
        (fun w ↦ multRaw w ⟨B, j⟩)
        (fun _ ↦ rfl)]
      have h1 := hsum_multRaw B j (fun _ ↦ 1)
      simp only [mul_one] at h1
      rw [h1, Fintype.sum_sum_type]
    have hC_size_le : C.size ≤ treeLeafCount k + ∑ B : TreeBlock k, (Cℓ B.level).size := by
      have hN_eq : C.numInternal = ∑ B : TreeBlock k, (Cℓ B.level).numInternal := by
        change Fintype.card IntIdx = _
        simp [IntIdx, Fintype.card_sigma]
      have hsum_add : (∑ B : TreeBlock k, (Cℓ B.level).numInternal) +
          (∑ B : TreeBlock k, (Cℓ B.level).edgeCount) ≤
          ∑ B : TreeBlock k, (Cℓ B.level).size := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro B _
        rw [ModCircuit.size_eq_add, ModCircuit.vertexCount_eq_add]
        omega
      calc C.size = treeLeafCount k + C.numInternal + C.edgeCount := rfl
        _ = treeLeafCount k + ((∑ B : TreeBlock k, (Cℓ B.level).numInternal) +
              (∑ B : TreeBlock k, (Cℓ B.level).edgeCount)) := by
            rw [hN_eq, hedge_eq]; ring
        _ ≤ treeLeafCount k + ∑ B : TreeBlock k, (Cℓ B.level).size :=
            Nat.add_le_add_left hsum_add _
    -- Bound every `(Cℓ B.level).size` by `2^(cBase * kmax^(1/r) * log kmax)`!
    set Ebase : ℝ := cBase * (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (kmax : ℝ)
    have hlogkmax_pos : 0 < Real.log (kmax : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < kmax))
    have hinv_r_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) :=
      div_nonneg zero_le_one (Nat.cast_nonneg r)
    have hEbase_ge : ∀ ℓ : Fin h, ((Cℓ ℓ).size : ℝ) ≤ (2 : ℝ) ^ Ebase := by
      intro ℓ
      refine le_trans (hCℓ_sz ℓ) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hk_le : (k ℓ : ℝ) ≤ (kmax : ℝ) := by
        exact_mod_cast Finset.le_sup (f := k) (Finset.mem_univ ℓ)
      have hpow_le : (k ℓ : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le hinv_r_nonneg
      have hlog_le : Real.log (k ℓ : ℝ) ≤ Real.log (kmax : ℝ) :=
        Real.log_le_log (by exact_mod_cast hkpos ℓ) hk_le
      have hlog_nonneg : 0 ≤ Real.log (k ℓ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by have := hk2 ℓ; omega : 1 ≤ k ℓ))
      have hc_nonneg : 0 ≤ cBase := by positivity
      have h1 : cBase * (k ℓ : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤
          cBase * (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le hc_nonneg
      exact mul_le_mul h1 hlog_le hlog_nonneg (by positivity)
    have hsum_real : ((∑ B : TreeBlock k, (Cℓ B.level).size : ℕ) : ℝ) ≤
        (h * kmax ^ (h - 1) : ℕ) * (2 : ℝ) ^ Ebase := by
      rw [Nat.cast_sum]
      calc ∑ B : TreeBlock k, ((Cℓ B.level).size : ℝ)
          ≤ ∑ _B : TreeBlock k, (2 : ℝ) ^ Ebase := Finset.sum_le_sum (fun B _ ↦ hEbase_ge B.level)
        _ = (Fintype.card (TreeBlock k) : ℝ) * (2 : ℝ) ^ Ebase := by simp
        _ ≤ ((h * kmax ^ (h - 1) : ℕ) : ℝ) * (2 : ℝ) ^ Ebase :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blocks) (by positivity)
    have hEbase_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ Ebase :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hC_real : (C.size : ℝ) ≤ ((kmax ^ h + h * kmax ^ (h - 1) : ℕ) : ℝ) * (2 : ℝ) ^ Ebase := by
      have h1 : (C.size : ℝ) ≤ (treeLeafCount k : ℝ) +
          ((∑ B : TreeBlock k, (Cℓ B.level).size : ℕ) : ℝ) := by exact_mod_cast hC_size_le
      have h2 : (treeLeafCount k : ℝ) ≤ ((kmax ^ h : ℕ) : ℝ) * (2 : ℝ) ^ Ebase := by
        calc (treeLeafCount k : ℝ) ≤ ((kmax ^ h : ℕ) : ℝ) := by exact_mod_cast hn_le
          _ = ((kmax ^ h : ℕ) : ℝ) * 1 := (mul_one _).symm
          _ ≤ ((kmax ^ h : ℕ) : ℝ) * (2 : ℝ) ^ Ebase :=
              mul_le_mul_of_nonneg_left hEbase_ge1 (Nat.cast_nonneg _)
      push_cast at h1 h2 hsum_real ⊢
      linarith
    -- Show `kmax^h + h * kmax^(h-1) ≤ kmax^(2 * h + 4)`!
    have hpref_nat : kmax ^ h + h * kmax ^ (h - 1) ≤ kmax ^ (2 * h + 4) := by
      have hh_le : h ≤ 2 ^ h := Nat.le_of_lt Nat.lt_two_pow_self
      have h2h_le : 2 ^ h ≤ kmax ^ h := Nat.pow_le_pow_left hkmax2 h
      have hterm1 : kmax ^ h ≤ kmax ^ (2 * h + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hterm2 : h * kmax ^ (h - 1) ≤ kmax ^ (2 * h + 3) := by
        calc h * kmax ^ (h - 1) ≤ kmax ^ h * kmax ^ (h - 1) :=
              Nat.mul_le_mul_right _ (le_trans hh_le h2h_le)
          _ = kmax ^ (h + (h - 1)) := (pow_add _ _ _).symm
          _ ≤ kmax ^ (2 * h + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      calc kmax ^ h + h * kmax ^ (h - 1) ≤ kmax ^ (2 * h + 3) + kmax ^ (2 * h + 3) :=
            Nat.add_le_add hterm1 hterm2
        _ = kmax ^ (2 * h + 3) * 2 := by ring
        _ ≤ kmax ^ (2 * h + 3) * kmax := Nat.mul_le_mul_left _ hkmax2
        _ = kmax ^ (2 * h + 4) := (pow_succ _ _).symm
    have hpref_real : ((kmax ^ h + h * kmax ^ (h - 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (((2 * h + 4 : ℕ) : ℝ) / Real.log (2 : ℝ) *
          (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (kmax : ℝ)) := by
      have h1 : ((kmax ^ h + h * kmax ^ (h - 1) : ℕ) : ℝ) ≤
          (kmax : ℝ) ^ ((2 * h + 4 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hpref_nat
      have hrpow_eq : (kmax : ℝ) ^ ((2 * h + 4 : ℕ) : ℝ) =
          (2 : ℝ) ^ (((2 * h + 4 : ℕ) : ℝ) * Real.log (kmax : ℝ) / Real.log (2 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (kmax : ℝ)),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))]
        congr 1; field_simp
      rw [hrpow_eq] at h1
      refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hkr_ge1 : (1 : ℝ) ≤ (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ kmax)) hinv_r_nonneg
      have hmul : ((2 * h + 4 : ℕ) : ℝ) / Real.log (2 : ℝ) * 1 * Real.log (kmax : ℝ) ≤
          ((2 * h + 4 : ℕ) : ℝ) / Real.log (2 : ℝ) * (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) *
            Real.log (kmax : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkr_ge1 (by positivity)) hlogkmax_pos.le
      calc ((2 * h + 4 : ℕ) : ℝ) * Real.log (kmax : ℝ) / Real.log (2 : ℝ)
          = ((2 * h + 4 : ℕ) : ℝ) / Real.log (2 : ℝ) * 1 * Real.log (kmax : ℝ) := by ring
        _ ≤ _ := hmul
    calc (C.size : ℝ)
        ≤ ((kmax ^ h + h * kmax ^ (h - 1) : ℕ) : ℝ) * (2 : ℝ) ^ Ebase := hC_real
      _ ≤ (2 : ℝ) ^ (((2 * h + 4 : ℕ) : ℝ) / Real.log (2 : ℝ) *
            (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (kmax : ℝ)) * (2 : ℝ) ^ Ebase :=
          mul_le_mul_of_nonneg_right hpref_real (by positivity)
      _ = (2 : ℝ) ^ ((((2 * h + 4 : ℕ) : ℝ) / Real.log (2 : ℝ) *
            (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (kmax : ℝ)) + Ebase) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (cNest * (kmax : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (kmax : ℝ)) := by
          congr 1; dsimp only [cNest, Ebase]; ring

end UpperBound2

end Papers.arxiv_2604_04760

end

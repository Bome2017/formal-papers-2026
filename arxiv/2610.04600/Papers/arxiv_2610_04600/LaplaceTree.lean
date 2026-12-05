module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04600.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic Laplace Trees and Challenger/Final Gibbs Distributions

This module develops, under standard Lean axioms, the dyadic Laplace tree data structures and
running private mean estimators together with the challenger and final Gibbs sampling measures of
`arXiv:2610.04600v1`.

## Main declarations

- `Papers.arxiv_2610_04600.treeDepth`, `Papers.arxiv_2610_04600.treeLeaves`,
  `Papers.arxiv_2610_04600.treeHeight`, `Papers.arxiv_2610_04600.laplaceScale`,
  `Papers.arxiv_2610_04600.TreeNode`, `Papers.arxiv_2610_04600.prefixNodes`,
  `Papers.arxiv_2610_04600.LaplaceTree`, `Papers.arxiv_2610_04600.buildTree`,
  `Papers.arxiv_2610_04600.initForest`, `Papers.arxiv_2610_04600.updateNode`,
  `Papers.arxiv_2610_04600.updateForest`, `Papers.arxiv_2610_04600.privatePrefixSum`,
  `Papers.arxiv_2610_04600.computeMeans`, `Papers.arxiv_2610_04600.clipToCount`,
  `Papers.arxiv_2610_04600.privEmpMean`, `Papers.arxiv_2610_04600.clippedPrivEmpMean`,
  `Papers.arxiv_2610_04600.privMeanEst`.
- `Papers.arxiv_2610_04600.challengerGibbsPartition`,
  `Papers.arxiv_2610_04600.challengerGibbsMeasure`,
  `Papers.arxiv_2610_04600.finalGibbsPartition`,
  `Papers.arxiv_2610_04600.finalGibbsDensity`,
  `Papers.arxiv_2610_04600.finalGibbsMeasure`,
  `Papers.arxiv_2610_04600.finalGibbsMeasure_real_bestArm_ne_eq_altSet`.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Appendix/table_notations.tex`, lines 14–22: `clipToCount`, `privEmpMean`,
  `clippedPrivEmpMean`, `privMeanEst`.
- `Appendix/laplace_tree.tex`, lines 25–165 (Algorithms 2–7): `treeDepth`,
  `treeLeaves`, `treeHeight`, `laplaceScale`, `TreeNode`, `prefixNodes`, `LaplaceTree`,
  `buildTree`, `initForest`, `updateNode`, `updateForest`, `privatePrefixSum`, `computeMeans`.
- `Sections/methodology.tex`, lines 19–41:
  `challengerGibbsPartition`, `challengerGibbsMeasure`, `finalGibbsPartition`,
  `finalGibbsDensity`, `finalGibbsMeasure`.
- `Sections/upper_bound.tex`, lines 154–159 & `Appendix/upper_bound_proof.tex`, line 12:
  `finalGibbsMeasure_real_bestArm_ne_eq_altSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-! ### 1. Dyadic Laplace Trees and Private Running Statistics -/

/-- Dyadic Laplace tree depth $\lceil \log_2 T \rceil$. -/
def treeDepth (T : ℕ) : ℕ := Nat.clog 2 T
lemma treeDepth_def (T : ℕ) : treeDepth T = Nat.clog 2 T := rfl

/-- Padded dyadic leaf count $L_T = 2^{\lceil \log_2 T \rceil}$. -/
def treeLeaves (T : ℕ) : ℕ := 2 ^ treeDepth T
lemma treeLeaves_def (T : ℕ) : treeLeaves T = 2 ^ treeDepth T := rfl

theorem treeLeaves_pos (T : ℕ) : 0 < treeLeaves T := by rw [treeLeaves_def]; positivity
theorem le_treeLeaves (T : ℕ) : T ≤ treeLeaves T := Nat.le_pow_clog (by omega) T

theorem treeLeaves_le_two_mul {T : ℕ} (hT : 1 ≤ T) : treeLeaves T ≤ 2 * T := by
  rw [treeLeaves_def, treeDepth_def]
  rcases eq_or_lt_of_le hT with rfl | hT1
  · simp
  · set k := Nat.clog 2 T
    have hk : 1 ≤ k := by
      by_contra! hk0
      have hle := Nat.le_pow_clog (by omega : 1 < 2) T
      rw [← show k = Nat.clog 2 T from rfl, show k = 0 by omega] at hle; omega
    have hlt : 2 ^ (k - 1) < T := by
      by_contra! hge; have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hge; omega
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega

/-- Dyadic Laplace tree height $m_T = \lceil \log_2 T \rceil + 1$. -/
def treeHeight (T : ℕ) : ℕ := treeDepth T + 1
lemma treeHeight_def (T : ℕ) : treeHeight T = treeDepth T + 1 := rfl
theorem one_le_treeHeight (T : ℕ) : 1 ≤ treeHeight T := Nat.le_add_left 1 (treeDepth T)
theorem treeHeight_pos (T : ℕ) : 0 < treeHeight T := one_le_treeHeight T

/-- Nodewise Laplace noise scale $b = m_T / \varepsilon$. -/
noncomputable def laplaceScale (ε : ℝ) (T : ℕ) : ℝ := (treeHeight T : ℝ) / ε
lemma laplaceScale_def (ε : ℝ) (T : ℕ) : laplaceScale ε T = (treeHeight T : ℝ) / ε := rfl
theorem laplaceScale_pos {ε : ℝ} (hε : 0 < ε) (T : ℕ) : 0 < laplaceScale ε T :=
  div_pos (Nat.cast_pos.mpr (treeHeight_pos T)) hε

/-- Canonical node index in a complete binary tree of depth $d$ over leaves $\{1, \dots, 2^d\}$. -/
inductive TreeNode : ℕ → Type
  | root {d : ℕ} : TreeNode d
  | left {d : ℕ} : TreeNode d → TreeNode (d + 1)
  | right {d : ℕ} : TreeNode d → TreeNode (d + 1)
  deriving DecidableEq

/-- Equivalence between `TreeNode 0` and `Unit`. -/
def treeNodeZeroEquiv : TreeNode 0 ≃ Unit :=
  ⟨fun _ ↦ (), fun _ ↦ .root, fun u ↦ by cases u; rfl, fun _ ↦ rfl⟩

/-- Recursive decomposition of `TreeNode (d + 1)` into root, left subtree, and right subtree. -/
def treeNodeSuccEquiv (d : ℕ) : TreeNode (d + 1) ≃ Unit ⊕ TreeNode d ⊕ TreeNode d where
  toFun | .root => .inl () | .left u => .inr (.inl u) | .right u => .inr (.inr u)
  invFun | .inl () => .root | .inr (.inl u) => .left u | .inr (.inr u) => .right u
  left_inv u := by cases u <;> rfl
  right_inv s := by rcases s with ⟨⟩ | u | u <;> rfl

/-- Finite enumeration of all nodes in a complete binary tree of depth $d$. -/
instance instFintypeTreeNode : (d : ℕ) → Fintype (TreeNode d)
  | 0 => Fintype.ofEquiv Unit treeNodeZeroEquiv.symm
  | d + 1 =>
    have := instFintypeTreeNode d
    Fintype.ofEquiv (Unit ⊕ TreeNode d ⊕ TreeNode d) (treeNodeSuccEquiv d).symm

@[simp]
theorem card_treeNode (d : ℕ) : Fintype.card (TreeNode d) = 2 * 2 ^ d - 1 := by
  induction d with
  | zero =>
    rw [show Fintype.card (TreeNode 0) = Fintype.card Unit from
      Fintype.card_congr treeNodeZeroEquiv]; simp
  | succ d ih =>
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [show Fintype.card (TreeNode (d + 1)) = Fintype.card (Unit ⊕ TreeNode d ⊕ TreeNode d) from
      Fintype.card_congr (treeNodeSuccEquiv d)]
    simp only [Fintype.card_sum, Fintype.card_unit, ih, pow_succ']; omega

theorem card_treeNode_treeDepth (T : ℕ) :
    Fintype.card (TreeNode (treeDepth T)) = 2 * treeLeaves T - 1 := by
  rw [card_treeNode, treeLeaves_def]

/-- Left endpoint $\ell_u \in \{1, \dots, 2^d\}$ of node $u$'s dyadic interval. -/
def nodeLeft : {d : ℕ} → TreeNode d → ℕ
  | _, .root => 1 | _, .left u => nodeLeft u | d + 1, .right u => 2 ^ d + nodeLeft u

/-- Right endpoint $r_u \in \{1, \dots, 2^d\}$ of node $u$'s dyadic interval. -/
def nodeRight : {d : ℕ} → TreeNode d → ℕ
  | d, .root => 2 ^ d | _, .left u => nodeRight u | d + 1, .right u => 2 ^ d + nodeRight u

@[simp, grind =] lemma nodeLeft_root (d : ℕ) : nodeLeft (TreeNode.root (d := d)) = 1 := rfl
@[simp, grind =] lemma nodeRight_root (d : ℕ) : nodeRight (TreeNode.root (d := d)) = 2 ^ d := rfl
@[simp, grind =] lemma nodeLeft_left {d : ℕ} (u : TreeNode d) : nodeLeft u.left = nodeLeft u := rfl
@[simp, grind =] lemma nodeRight_left {d : ℕ} (u : TreeNode d) :
    nodeRight u.left = nodeRight u := rfl
@[simp, grind =] lemma nodeLeft_right {d : ℕ} (u : TreeNode d) :
    nodeLeft u.right = 2 ^ d + nodeLeft u := rfl
@[simp, grind =] lemma nodeRight_right {d : ℕ} (u : TreeNode d) :
    nodeRight u.right = 2 ^ d + nodeRight u := rfl

theorem nodeInterval_bounds {d : ℕ} (u : TreeNode d) :
    1 ≤ nodeLeft u ∧ nodeLeft u ≤ nodeRight u ∧ nodeRight u ≤ 2 ^ d := by
  induction u with
  | @root d => exact ⟨le_rfl, Nat.one_le_two_pow, le_rfl⟩
  | @left d u ih => simp only [nodeLeft_left, nodeRight_left, pow_succ']; omega
  | @right d u ih => simp only [nodeLeft_right, nodeRight_right, pow_succ']; omega

/-- Left-subtree embedding `TreeNode d ↪ TreeNode (d + 1)`. -/
def treeLeftEmb (d : ℕ) : TreeNode d ↪ TreeNode (d + 1) := ⟨.left, fun _ _ h ↦ TreeNode.left.inj h⟩
/-- Right-subtree embedding `TreeNode d ↪ TreeNode (d + 1)`. -/
def treeRightEmb (d : ℕ) : TreeNode d ↪ TreeNode (d + 1) :=
  ⟨.right, fun _ _ h ↦ TreeNode.right.inj h⟩
@[simp] lemma treeLeftEmb_apply (d : ℕ) (u : TreeNode d) : treeLeftEmb d u = .left u := rfl
@[simp] lemma treeRightEmb_apply (d : ℕ) (u : TreeNode d) : treeRightEmb d u = .right u := rfl

/-- Exact set of completed dyadic nodes summed by `privatePrefixSum` at prefix length $n$. -/
def prefixNodes : (d n : ℕ) → Finset (TreeNode d)
  | 0, 0 => ∅
  | 0, _ + 1 => {.root}
  | _ + 1, 0 => ∅
  | d + 1, n + 1 =>
    if 2 ^ (d + 1) ≤ n + 1 then {.root}
    else (prefixNodes d (min (n + 1) (2 ^ d))).map (treeLeftEmb d) ∪
      (prefixNodes d ((n + 1) - 2 ^ d)).map (treeRightEmb d)

@[simp, grind =] lemma prefixNodes_zero_right (d : ℕ) : prefixNodes d 0 = ∅ := by cases d <;> rfl

lemma prefixNodes_of_pow_le {d n : ℕ} (hn : 2 ^ d ≤ n) : prefixNodes d n = {.root} := by
  have : 1 ≤ n := Nat.one_le_two_pow.trans hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases d with | zero => rfl | succ d => simp [prefixNodes, hn]

lemma prefixNodes_succ_of_lt {d n : ℕ} (hn0 : 1 ≤ n) (hn : n < 2 ^ (d + 1)) :
    prefixNodes (d + 1) n =
      (prefixNodes d (min n (2 ^ d))).map (treeLeftEmb d) ∪
        (prefixNodes d (n - 2 ^ d)).map (treeRightEmb d) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; simp [prefixNodes, not_le.mpr hn]

private lemma disjoint_left_right_map {d : ℕ} (s₁ s₂ : Finset (TreeNode d)) :
    Disjoint (s₁.map (treeLeftEmb d)) (s₂.map (treeRightEmb d)) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hx₁; obtain ⟨_, -, h⟩ := Finset.mem_map.mp hx₂; cases h

private lemma card_prefixNodes_lt_pow {d n : ℕ} (hn : n < 2 ^ d) : (prefixNodes d n).card ≤ d := by
  induction d generalizing n with
  | zero => simp at hn; simp [hn]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [prefixNodes_succ_of_lt hn_pos hn,
        Finset.card_union_of_disjoint (disjoint_left_right_map _ _), Finset.card_map,
        Finset.card_map]
      by_cases hmid : n < 2 ^ d
      · rw [min_eq_left hmid.le, show n - 2 ^ d = 0 by omega, prefixNodes_zero_right]
        exact (ih hmid).trans (Nat.le_succ d)
      · push Not at hmid
        rw [min_eq_right hmid, prefixNodes_of_pow_le le_rfl, Finset.card_singleton]
        linarith [ih (show n - 2 ^ d < 2 ^ d by rw [pow_succ'] at hn; omega)]

theorem card_prefixNodes_le (d n : ℕ) : (prefixNodes d n).card ≤ d + 1 := by
  by_cases hn : n < 2 ^ d
  · exact (card_prefixNodes_lt_pow hn).trans (Nat.le_succ d)
  · rw [prefixNodes_of_pow_le (not_lt.mp hn), Finset.card_singleton]; exact Nat.le_add_left 1 d

theorem card_prefixNodes_treeDepth_le (T n : ℕ) :
    (prefixNodes (treeDepth T) n).card ≤ treeHeight T := card_prefixNodes_le (treeDepth T) n

theorem pairwiseDisjoint_prefixNodes (d n : ℕ) :
    (prefixNodes d n : Set (TreeNode d)).PairwiseDisjoint
      (fun u ↦ Finset.Icc (nodeLeft u) (nodeRight u)) := by
  induction d generalizing n with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [prefixNodes_of_pow_le (by simpa using Nat.succ_le_of_lt hn)]; simp
  | succ d ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · by_cases hn : 2 ^ (d + 1) ≤ n
      · rw [prefixNodes_of_pow_le hn]; simp
      · rw [prefixNodes_succ_of_lt hn_pos (not_le.mp hn), Finset.coe_union]
        refine Set.PairwiseDisjoint.union ?_ ?_ fun u₁ hu₁ u₂ hu₂ _ ↦ ?_
        · intro x hx y hy hxy
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hy
          exact ih _ hu₁ hu₂ (fun h ↦ hxy (congrArg _ h))
        · intro x hx y hy hxy
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hy
          have hd : Disjoint (Finset.Icc (nodeLeft u₁) (nodeRight u₁))
              (Finset.Icc (nodeLeft u₂) (nodeRight u₂)) := ih _ hu₁ hu₂ (fun h ↦ hxy (congrArg _ h))
          change Disjoint _ _; rw [Finset.disjoint_left] at hd ⊢; intro s hs₁ hs₂
          simp only [treeRightEmb_apply, nodeLeft_right, nodeRight_right, Finset.mem_Icc] at hs₁ hs₂
          exact @hd (s - 2 ^ d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · obtain ⟨v₁, -, rfl⟩ := Finset.mem_map.mp hu₁
          obtain ⟨v₂, -, rfl⟩ := Finset.mem_map.mp hu₂
          rw [Finset.disjoint_left]; intro s hs₁ hs₂
          have := (nodeInterval_bounds v₁).2.2; have := (nodeInterval_bounds v₂).1
          simp only [treeLeftEmb_apply, treeRightEmb_apply, nodeRight_left, nodeLeft_right,
            Finset.mem_Icc] at hs₁ hs₂; omega

theorem biUnion_prefixNodes_eq_Icc {d n : ℕ} (hn : n ≤ 2 ^ d) :
    (prefixNodes d n).biUnion (fun u ↦ Finset.Icc (nodeLeft u) (nodeRight u)) =
      Finset.Icc 1 n := by
  induction d generalizing n with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · obtain rfl : n = 1 := le_antisymm hn hn_pos; simp [prefixNodes]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rcases eq_or_lt_of_le hn with rfl | hlt
      · rw [prefixNodes_of_pow_le le_rfl]; simp
      · have hleft := ih (min_le_right n (2 ^ d))
        have hright := ih (show n - 2 ^ d ≤ 2 ^ d by rw [pow_succ'] at hlt; omega)
        ext s; simp only [prefixNodes_succ_of_lt hn_pos hlt, Finset.mem_biUnion, Finset.mem_union,
          Finset.mem_map, Finset.mem_Icc]
        refine ⟨?_, fun ⟨hs1, hsn⟩ ↦ ?_⟩
        · rintro ⟨_, (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩), hsl, hsr⟩
          · have hmem : s ∈ Finset.Icc 1 (min n (2 ^ d)) := by
              rw [← hleft]; exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_Icc.mpr ⟨hsl, hsr⟩⟩
            rw [Finset.mem_Icc] at hmem; exact ⟨hmem.1, hmem.2.trans (min_le_left n (2 ^ d))⟩
          · simp only [treeRightEmb_apply, nodeLeft_right, nodeRight_right] at hsl hsr
            have hmem : s - 2 ^ d ∈ Finset.Icc 1 (n - 2 ^ d) := by
              rw [← hright]
              exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            rw [Finset.mem_Icc] at hmem; omega
        · by_cases hmid : s ≤ 2 ^ d
          · have hmem : s ∈ Finset.Icc 1 (min n (2 ^ d)) :=
              Finset.mem_Icc.mpr ⟨hs1, le_min hsn hmid⟩
            rw [← hleft, Finset.mem_biUnion] at hmem; obtain ⟨u, hu, hsu⟩ := hmem
            exact ⟨.left u, Or.inl ⟨u, hu, rfl⟩, Finset.mem_Icc.mp hsu⟩
          · have hmem : s - 2 ^ d ∈ Finset.Icc 1 (n - 2 ^ d) :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rw [← hright, Finset.mem_biUnion] at hmem; obtain ⟨u, hu, hsu⟩ := hmem
            rw [Finset.mem_Icc] at hsu
            exact ⟨.right u, Or.inr ⟨u, hu, rfl⟩, by simp; omega, by simp; omega⟩

theorem sum_prefixNodes_eq_sum_Icc {M : Type*} [AddCommMonoid M] {d n : ℕ} (hn : n ≤ 2 ^ d)
    (y : ℕ → M) :
    ∑ u ∈ prefixNodes d n, ∑ s ∈ Finset.Icc (nodeLeft u) (nodeRight u), y s =
      ∑ s ∈ Finset.Icc 1 n, y s := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_prefixNodes d n), biUnion_prefixNodes_eq_Icc hn]

private lemma univ_treeNode_succ (d : ℕ) :
    (Finset.univ : Finset (TreeNode (d + 1))) =
      insert .root (Finset.univ.map (treeLeftEmb d) ∪ Finset.univ.map (treeRightEmb d)) := by
  ext u; cases u <;> simp

theorem card_filter_mem_nodeInterval_eq {d s : ℕ} (hs : s ∈ Set.Icc 1 (2 ^ d)) :
    ((Finset.univ : Finset (TreeNode d)).filter
      (fun u ↦ s ∈ Set.Icc (nodeLeft u) (nodeRight u))).card = d + 1 := by
  induction d generalizing s with
  | zero =>
    obtain rfl : s = 1 := le_antisymm hs.2 hs.1
    have huniv : (Finset.univ : Finset (TreeNode 0)) = {.root} := by ext u; cases u; simp
    rw [huniv, Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (by simp : 1 ∈ _) h]; rfl
  | succ d ih =>
    have hroot : s ∈ Set.Icc (nodeLeft (TreeNode.root (d := d + 1)))
        (nodeRight (TreeNode.root (d := d + 1))) := hs
    rw [univ_treeNode_succ, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hroot h]
    have hnot : TreeNode.root ∉
        (Finset.univ.map (treeLeftEmb d) ∪ Finset.univ.map (treeRightEmb d)).filter
          (fun u ↦ s ∈ Set.Icc (nodeLeft u) (nodeRight u)) := by simp
    rw [Finset.card_insert_of_notMem hnot, Finset.filter_union,
      Finset.card_union_of_disjoint
        ((disjoint_left_right_map _ _).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hl_eq : ((Finset.univ.map (treeLeftEmb d)).filter
        (fun u ↦ s ∈ Set.Icc (nodeLeft u) (nodeRight u))) =
        (Finset.univ.filter
          (fun u : TreeNode d ↦ s ∈ Set.Icc (nodeLeft u) (nodeRight u))).map (treeLeftEmb d) := by
      ext v; cases v <;> simp [Finset.mem_map, and_comm]
    have hr_eq : ((Finset.univ.map (treeRightEmb d)).filter
        (fun u ↦ s ∈ Set.Icc (nodeLeft u) (nodeRight u))) =
        (Finset.univ.filter
          (fun u : TreeNode d ↦ s ∈ Set.Icc (2 ^ d + nodeLeft u) (2 ^ d + nodeRight u))).map
          (treeRightEmb d) := by
      ext v; cases v <;> simp [Finset.mem_map, and_comm]
    rw [hl_eq, hr_eq, Finset.card_map, Finset.card_map]
    by_cases hmid : s ≤ 2 ^ d
    · have hre : Finset.univ.filter
          (fun u : TreeNode d ↦ s ∈ Set.Icc (2 ^ d + nodeLeft u) (2 ^ d + nodeRight u)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun u _ hu ↦ by
          have := (nodeInterval_bounds u).1; rw [Set.mem_Icc] at hu; omega
      rw [hre, Finset.card_empty, add_zero, ih ⟨hs.1, hmid⟩]
    · have hright : s - 2 ^ d ∈ Set.Icc 1 (2 ^ d) :=
        ⟨by omega, by have hs2 := hs.2; rw [pow_succ'] at hs2; omega⟩
      have hle : Finset.univ.filter
          (fun u : TreeNode d ↦ s ∈ Set.Icc (nodeLeft u) (nodeRight u)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun u _ hu ↦ by
          have := (nodeInterval_bounds u).2.2; rw [Set.mem_Icc] at hu; omega
      have hshift : Finset.univ.filter
            (fun u : TreeNode d ↦ s ∈ Set.Icc (2 ^ d + nodeLeft u) (2 ^ d + nodeRight u)) =
          Finset.univ.filter
            (fun u : TreeNode d ↦ s - 2 ^ d ∈ Set.Icc (nodeLeft u) (nodeRight u)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]; omega
      rw [hle, Finset.card_empty, zero_add, hshift, ih hright]

/-- Clipping operator $[S]_0^N = \min(N, \max(0, S))$ projecting cumulative sums to $[0, N]$. -/
def clipToCount (S : ℝ) (N : ℕ) : ℝ := min (N : ℝ) (max 0 S)
lemma clipToCount_def (S : ℝ) (N : ℕ) : clipToCount S N = min (N : ℝ) (max 0 S) := rfl
@[simp, grind =] lemma clipToCount_zero_right (S : ℝ) : clipToCount S 0 = 0 := by
  rw [clipToCount_def, Nat.cast_zero, min_eq_left (le_max_left 0 S)]

theorem clipToCount_mem_Icc (S : ℝ) (N : ℕ) : clipToCount S N ∈ Set.Icc 0 (N : ℝ) :=
  ⟨le_min (Nat.cast_nonneg N) (le_max_left 0 S), min_le_left (N : ℝ) (max 0 S)⟩

theorem clipToCount_of_mem_Icc {S : ℝ} {N : ℕ} (hS : S ∈ Set.Icc 0 (N : ℝ)) :
    clipToCount S N = S := by rw [clipToCount_def, max_eq_right hS.1, min_eq_right hS.2]

@[simp] theorem clipToCount_natCast {n N : ℕ} (hn : n ≤ N) : clipToCount (n : ℝ) N = (n : ℝ) :=
  clipToCount_of_mem_Icc ⟨Nat.cast_nonneg n, by exact_mod_cast hn⟩

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy <;>
    simp only [max_eq_left, max_eq_right, *] <;>
    exact abs_le.mpr ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
      by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩

private lemma abs_min_sub_min_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    exact abs_le.mpr ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
      by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩

theorem abs_clipToCount_sub_le (S₁ S₂ : ℝ) (N : ℕ) :
    |clipToCount S₁ N - clipToCount S₂ N| ≤ |S₁ - S₂| :=
  (abs_min_sub_min_le (N : ℝ) (max 0 S₁) (max 0 S₂)).trans (abs_max_sub_max_le 0 S₁ S₂)

/-- Unclipped private empirical mean $\tilde{\mu}_{a, t} = \tilde{S}_{a, t} / (N_{a, t} + 1)$. -/
noncomputable def privEmpMean (S_tilde : ℝ) (N : ℕ) : ℝ := S_tilde / ((N : ℝ) + 1)
lemma privEmpMean_def (S_tilde : ℝ) (N : ℕ) : privEmpMean S_tilde N = S_tilde / ((N : ℝ) + 1) :=
  rfl

/-- Clipped private empirical mean $\tilde{\mu}'_{a, t} = [\tilde{S}_{a, t}]_0^{N} / (N + 1)$. -/
noncomputable def clippedPrivEmpMean (S_tilde : ℝ) (N : ℕ) : ℝ :=
  clipToCount S_tilde N / ((N : ℝ) + 1)
lemma clippedPrivEmpMean_def (S_tilde : ℝ) (N : ℕ) :
    clippedPrivEmpMean S_tilde N = clipToCount S_tilde N / ((N : ℝ) + 1) := rfl

theorem clippedPrivEmpMean_mem_Ico (S_tilde : ℝ) (N : ℕ) :
    clippedPrivEmpMean S_tilde N ∈ Set.Ico 0 1 := by
  obtain ⟨h0, hN⟩ := clipToCount_mem_Icc S_tilde N
  exact ⟨div_nonneg h0 (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Laplace-smoothed private mean estimator $m_{a, t} = (1 + [\tilde{S}_{a, t}]_0^N) / (2 + N)$. -/
noncomputable def privMeanEst (S_tilde : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 1 / 2 else (1 + clipToCount S_tilde N) / (2 + (N : ℝ))
lemma privMeanEst_def (S_tilde : ℝ) (N : ℕ) :
    privMeanEst S_tilde N =
      if N = 0 then 1 / 2 else (1 + clipToCount S_tilde N) / (2 + (N : ℝ)) := rfl

@[simp, grind =]
theorem privMeanEst_eq (S_tilde : ℝ) (N : ℕ) :
    privMeanEst S_tilde N = (1 + clipToCount S_tilde N) / (2 + (N : ℝ)) := by
  rw [privMeanEst_def]; by_cases hN : N = 0 <;> simp [hN]

theorem one_div_le_privMeanEst (S_tilde : ℝ) (N : ℕ) :
    1 / (2 + (N : ℝ)) ≤ privMeanEst S_tilde N := by
  rw [privMeanEst_eq]
  exact div_le_div_of_nonneg_right (by linarith [(clipToCount_mem_Icc S_tilde N).1]) (by positivity)

theorem privMeanEst_lt_one (S_tilde : ℝ) (N : ℕ) : privMeanEst S_tilde N < 1 := by
  rw [privMeanEst_eq, div_lt_one (by positivity)]; linarith [(clipToCount_mem_Icc S_tilde N).2]

theorem privMeanEst_mem_Ioo (S_tilde : ℝ) (N : ℕ) : privMeanEst S_tilde N ∈ Set.Ioo 0 1 :=
  ⟨lt_of_lt_of_le (by positivity) (one_div_le_privMeanEst S_tilde N), privMeanEst_lt_one S_tilde N⟩

theorem abs_privMeanEst_sub_clippedPrivEmpMean_le (S_tilde : ℝ) (N : ℕ) :
    |privMeanEst S_tilde N - clippedPrivEmpMean S_tilde N| ≤ 1 / ((N : ℝ) + 2) := by
  have hμ := clippedPrivEmpMean_mem_Ico S_tilde N
  have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < 2 + (N : ℝ) := by positivity
  have hident : privMeanEst S_tilde N - clippedPrivEmpMean S_tilde N =
      (1 - clippedPrivEmpMean S_tilde N) / (2 + (N : ℝ)) := by
    rw [privMeanEst_eq, clippedPrivEmpMean_def]; field_simp [hpos1.ne', hpos2.ne']; ring
  rw [hident, abs_of_pos (div_pos (by linarith [hμ.2]) hpos2),
    show (N : ℝ) + 2 = 2 + (N : ℝ) by ring]
  exact div_le_div_of_nonneg_right (by linarith [hμ.1]) hpos2.le

/-- Explicit binary Laplace tree node storing interval $[\ell, r]$, raw sum, pre-sampled noise $Z$,
completed noisy sum $\widetilde{\mathrm{raw}}$, and completion flag. -/
inductive LaplaceTree : Type
  | leaf (ell r : ℕ) (raw z rawTilde : ℝ) (complete : Bool) : LaplaceTree
  | branch (ell r : ℕ) (raw z rawTilde : ℝ) (complete : Bool)
      (left right : LaplaceTree) : LaplaceTree

/-- Left interval endpoint $\ell_u$ of a `LaplaceTree` node. -/
def LaplaceTree.ell : LaplaceTree → ℕ
  | .leaf ell _ _ _ _ _ => ell | .branch ell _ _ _ _ _ _ _ => ell
/-- Right interval endpoint $r_u$ of a `LaplaceTree` node. -/
def LaplaceTree.r : LaplaceTree → ℕ
  | .leaf _ r _ _ _ _ => r | .branch _ r _ _ _ _ _ _ => r
/-- Completed noisy subtree sum $\widetilde{\mathrm{raw}}_u$ of a `LaplaceTree` node. -/
def LaplaceTree.rawTilde : LaplaceTree → ℝ
  | .leaf _ _ _ _ rawTilde _ => rawTilde | .branch _ _ _ _ rawTilde _ _ _ => rawTilde

/-- Shifted dyadic tree constructor over $[\mathrm{offset} + 1, \mathrm{offset} + 2^d]$. -/
def buildTreeAux (offset : ℕ) : (d : ℕ) → (TreeNode d → ℝ) → LaplaceTree
  | 0, Z => .leaf (offset + 1) (offset + 1) 0 (Z .root) 0 false
  | d + 1, Z =>
    .branch (offset + 1) (offset + 2 ^ (d + 1)) 0 (Z .root) 0 false
      (buildTreeAux offset d (fun u ↦ Z (.left u)))
      (buildTreeAux (offset + 2 ^ d) d (fun u ↦ Z (.right u)))

/-- Build an initialized dyadic `LaplaceTree` of depth $d$ over $[1, 2^d]$ with node noises $Z$. -/
def buildTree (d : ℕ) (Z : TreeNode d → ℝ) : LaplaceTree := buildTreeAux 0 d Z
lemma buildTree_def (d : ℕ) (Z : TreeNode d → ℝ) : buildTree d Z = buildTreeAux 0 d Z := rfl

/-- Initialize the arm-wise Laplace forest and zero pull counts for $K$ arms and horizon $T$. -/
def initForest (K T : ℕ) (Z : Fin K × TreeNode (treeDepth T) → ℝ) :
    (Fin K → LaplaceTree) × (Fin K → ℕ) :=
  (fun a ↦ buildTree (treeDepth T) (fun u ↦ Z (a, u)), fun _ ↦ 0)

/-- Insert reward $y$ at local pull index $s$ into a `LaplaceTree`. -/
def updateNode : LaplaceTree → ℕ → ℝ → LaplaceTree
  | .leaf ell r raw z rawTilde complete, s, y =>
    if s < ell ∨ r < s then .leaf ell r raw z rawTilde complete
    else .leaf ell r (raw + y) z (raw + y + z) true
  | .branch ell r raw z rawTilde complete left right, s, y =>
    if s < ell ∨ r < s then .branch ell r raw z rawTilde complete left right
    else
      let raw' := raw + y
      let left' := if s ≤ left.r then updateNode left s y else left
      let right' := if s ≤ left.r then right else updateNode right s y
      let rawTilde' := if s = r ∧ complete = false then raw' + z else rawTilde
      let complete' := if s = r ∧ complete = false then true else complete
      .branch ell r raw' z rawTilde' complete' left' right'

/-- Update arm $a$'s pull count and Laplace tree upon observing reward $y$. -/
def updateForest {K : ℕ} (forest : Fin K → LaplaceTree) (counts : Fin K → ℕ) (a : Fin K)
    (y : ℝ) : (Fin K → LaplaceTree) × (Fin K → ℕ) :=
  let n' := counts a + 1
  (Function.update forest a (updateNode (forest a) n' y), Function.update counts a n')

/-- Sequentially insert rewards $y(1), \dots, y(n)$ at leaves $1, \dots, n$. -/
def runUpdates (t : LaplaceTree) (y : ℕ → ℝ) : ℕ → LaplaceTree
  | 0 => t
  | n + 1 => updateNode (runUpdates t y n) (n + 1) (y (n + 1))

/-- Query the noisy prefix sum over $[1, n]$ from a `LaplaceTree`. -/
def privatePrefixSum : LaplaceTree → ℕ → ℝ
  | .leaf ell r _ _ rawTilde _, n => if n < ell then 0 else if r ≤ n then rawTilde else 0
  | .branch ell r _ _ rawTilde _ left right, n =>
    if n < ell then 0 else if r ≤ n then rawTilde
    else privatePrefixSum left n + privatePrefixSum right n

/-- Compute private cumulative sums, clipped sums, and smoothed mean estimates from an arm-wise
`LaplaceTree` forest and pull-count vector. -/
noncomputable def computeMeans {K : ℕ} (forest : Fin K → LaplaceTree) (counts : Fin K → ℕ) :
    (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) :=
  let sTilde := fun a ↦ if counts a = 0 then 0 else privatePrefixSum (forest a) (counts a)
  (sTilde, fun a ↦ clipToCount (sTilde a) (counts a), fun a ↦ privMeanEst (sTilde a) (counts a))

private def evalTreeAux (offset : ℕ) : (d : ℕ) → (TreeNode d → ℝ) → (ℕ → ℝ) → ℕ → LaplaceTree
  | 0, Z, y, n =>
    if offset + 1 ≤ n then
      .leaf (offset + 1) (offset + 1) (y (offset + 1)) (Z .root) (y (offset + 1) + Z .root) true
    else .leaf (offset + 1) (offset + 1) 0 (Z .root) 0 false
  | d + 1, Z, y, n =>
    let ell := offset + 1
    let r := offset + 2 ^ (d + 1)
    .branch ell r (∑ s ∈ Finset.Icc ell (min n r), y s) (Z .root)
      (if r ≤ n then (∑ s ∈ Finset.Icc ell r, y s) + Z .root else 0) (decide (r ≤ n))
      (evalTreeAux offset d (fun u ↦ Z (.left u)) y n)
      (evalTreeAux (offset + 2 ^ d) d (fun u ↦ Z (.right u)) y n)

private lemma evalTreeAux_r (offset d : ℕ) (Z : TreeNode d → ℝ) (y : ℕ → ℝ) (n : ℕ) :
    (evalTreeAux offset d Z y n).r = offset + 2 ^ d := by
  cases d with | zero => dsimp [evalTreeAux]; split_ifs <;> rfl | succ d => rfl

private lemma evalTreeAux_zero (offset d : ℕ) (Z : TreeNode d → ℝ) (y : ℕ → ℝ) :
    evalTreeAux offset d Z y 0 = buildTreeAux offset d Z := by
  induction d generalizing offset with
  | zero => simp [evalTreeAux, buildTreeAux]
  | succ d ih =>
    have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    simp [evalTreeAux, buildTreeAux, show ¬ (offset + 2 ^ (d + 1) ≤ 0) by omega, ih]

private lemma updateNode_evalTreeAux_out (offset d : ℕ) (Z : TreeNode d → ℝ) (y : ℕ → ℝ)
    (n s : ℕ) (hs : s < offset + 1 ∨ offset + 2 ^ d < s) (v : ℝ) :
    updateNode (evalTreeAux offset d Z y n) s v = evalTreeAux offset d Z y n := by
  cases d with
  | zero =>
    have hs0 : s < offset + 1 ∨ offset + 1 < s := by simpa using hs
    dsimp [evalTreeAux]; split_ifs <;> exact ite_eq_left_iff.mpr fun h ↦ absurd hs0 h
  | succ d => dsimp [evalTreeAux, updateNode]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

private lemma updateNode_evalTreeAux_succ (offset d : ℕ) (Z : TreeNode d → ℝ) (y : ℕ → ℝ)
    (n : ℕ) :
    updateNode (evalTreeAux offset d Z y n) (n + 1) (y (n + 1)) =
      evalTreeAux offset d Z y (n + 1) := by
  induction d generalizing offset with
  | zero =>
    rcases lt_trichotomy (n + 1) (offset + 1) with hlt | heq | hgt
    · rw [updateNode_evalTreeAux_out _ _ _ _ _ _ (Or.inl hlt)]
      simp [evalTreeAux, show ¬ (offset + 1 ≤ n) by omega, show ¬ (offset + 1 ≤ n + 1) by omega]
    · simp [evalTreeAux, updateNode, ← heq]
    · rw [updateNode_evalTreeAux_out _ _ _ _ _ _ (Or.inr (by simpa using hgt))]
      simp [evalTreeAux, show offset + 1 ≤ n by omega, show offset + 1 ≤ n + 1 by omega]
  | succ d ih =>
    have hpow1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    by_cases hout : n + 1 < offset + 1 ∨ offset + 2 ^ (d + 1) < n + 1
    · rw [updateNode_evalTreeAux_out _ _ _ _ _ _ hout]; dsimp only [evalTreeAux]
      rcases hout with hlt | hgt
      · have hl := (updateNode_evalTreeAux_out offset d (fun u ↦ Z (.left u)) y n (n + 1)
          (Or.inl hlt) (y (n + 1))).symm.trans (ih offset _)
        have hri := (updateNode_evalTreeAux_out (offset + 2 ^ d) d (fun u ↦ Z (.right u)) y n
          (n + 1) (Or.inl (by omega)) (y (n + 1))).symm.trans (ih (offset + 2 ^ d) _)
        have hr1 : ¬ (offset + 2 ^ (d + 1) ≤ n) := by omega
        have hr2 : ¬ (offset + 2 ^ (d + 1) ≤ n + 1) := by omega
        rw [Finset.Icc_eq_empty_of_lt (lt_of_le_of_lt (min_le_left _ _) (by omega)),
          Finset.Icc_eq_empty_of_lt (lt_of_le_of_lt (min_le_left _ _) hlt),
          ite_eq_right_iff.mpr fun h ↦ absurd h hr1, ite_eq_right_iff.mpr fun h ↦ absurd h hr2,
          decide_eq_false hr1, decide_eq_false hr2, hl, hri]
      · have hl := (updateNode_evalTreeAux_out offset d (fun u ↦ Z (.left u)) y n (n + 1)
          (Or.inr (by omega)) (y (n + 1))).symm.trans (ih offset _)
        have hri := (updateNode_evalTreeAux_out (offset + 2 ^ d) d (fun u ↦ Z (.right u)) y n
          (n + 1) (Or.inr (by omega)) (y (n + 1))).symm.trans (ih (offset + 2 ^ d) _)
        have hr1 : offset + 2 ^ (d + 1) ≤ n := by omega
        have hr2 : offset + 2 ^ (d + 1) ≤ n + 1 := by omega
        rw [min_eq_right (by omega), min_eq_right (by omega),
          ite_eq_left_iff.mpr fun h ↦ absurd hr1 h, ite_eq_left_iff.mpr fun h ↦ absurd hr2 h,
          decide_eq_true hr1, decide_eq_true hr2, hl, hri]
    · have hin : offset + 1 ≤ n + 1 ∧ n + 1 ≤ offset + 2 ^ (d + 1) := by
        push Not at hout; exact hout
      dsimp only [evalTreeAux, updateNode]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hout, evalTreeAux_r]
      have hraw : (∑ s ∈ Finset.Icc (offset + 1) (min n (offset + 2 ^ (d + 1))), y s) +
            y (n + 1) =
          ∑ s ∈ Finset.Icc (offset + 1) (min (n + 1) (offset + 2 ^ (d + 1))), y s := by
        rw [min_eq_left (by omega), min_eq_left hin.2]
        have hins : Finset.Icc (offset + 1) (n + 1) =
            insert (n + 1) (Finset.Icc (offset + 1) n) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), add_comm]
      have hr_not_le : ¬ (offset + 2 ^ (d + 1) ≤ n) := by omega
      have hleft_step :
          (if n + 1 ≤ offset + 2 ^ d then
            updateNode (evalTreeAux offset d (fun u ↦ Z (.left u)) y n) (n + 1) (y (n + 1))
           else evalTreeAux offset d (fun u ↦ Z (.left u)) y n) =
            evalTreeAux offset d (fun u ↦ Z (.left u)) y (n + 1) := by
        split_ifs with hle
        · exact ih offset _
        · exact (updateNode_evalTreeAux_out offset d _ y n (n + 1) (Or.inr (by omega)) _).symm.trans
            (ih offset _)
      have hright_step :
          (if n + 1 ≤ offset + 2 ^ d then
            evalTreeAux (offset + 2 ^ d) d (fun u ↦ Z (.right u)) y n
           else updateNode (evalTreeAux (offset + 2 ^ d) d (fun u ↦ Z (.right u)) y n)
              (n + 1) (y (n + 1))) =
            evalTreeAux (offset + 2 ^ d) d (fun u ↦ Z (.right u)) y (n + 1) := by
        split_ifs with hle
        · exact (updateNode_evalTreeAux_out (offset + 2 ^ d) d _ y n (n + 1)
            (Or.inl (by omega)) _).symm.trans (ih (offset + 2 ^ d) _)
        · exact ih (offset + 2 ^ d) _
      rw [hleft_step, hright_step, hraw, decide_eq_false hr_not_le,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr_not_le]
      by_cases heq : n + 1 = offset + 2 ^ (d + 1)
      · rw [heq, min_self, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, decide_eq_true le_rfl]
      · have hr_nle : ¬ (offset + 2 ^ (d + 1) ≤ n + 1) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 heq,
          ite_eq_right_iff.mpr fun h ↦ absurd h.1 heq,
          ite_eq_right_iff.mpr fun h ↦ absurd h hr_nle, decide_eq_false hr_nle]

private lemma runUpdates_buildTreeAux (offset d : ℕ) (Z : TreeNode d → ℝ) (y : ℕ → ℝ) (n : ℕ) :
    runUpdates (buildTreeAux offset d Z) y n = evalTreeAux offset d Z y n := by
  induction n with
  | zero => exact (evalTreeAux_zero offset d Z y).symm
  | succ n ih => rw [runUpdates, ih, updateNode_evalTreeAux_succ]

private lemma privatePrefixSum_evalTreeAux (offset d : ℕ) (Z : TreeNode d → ℝ) (y : ℕ → ℝ)
    {m n : ℕ} (hm : m ≤ 2 ^ d) (hmn : offset + m ≤ n) :
    privatePrefixSum (evalTreeAux offset d Z y n) (offset + m) =
      ∑ u ∈ prefixNodes d m,
        ((∑ s ∈ Finset.Icc (offset + nodeLeft u) (offset + nodeRight u), y s) + Z u) := by
  induction d generalizing offset m with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · dsimp [evalTreeAux]; split_ifs <;> simp [privatePrefixSum]
    · obtain rfl : m = 1 := le_antisymm hm hm_pos
      simp [evalTreeAux, hmn, privatePrefixSum, prefixNodes]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [evalTreeAux, privatePrefixSum]
    · rcases eq_or_lt_of_le hm with rfl | hlt
      · simp only [evalTreeAux, privatePrefixSum, show ¬ (offset + 2 ^ (d + 1) < offset + 1) by
          have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow; omega, ↓reduceIte, le_rfl, hmn,
          prefixNodes_of_pow_le le_rfl, Finset.sum_singleton, nodeLeft_root, nodeRight_root]
      · simp only [evalTreeAux, privatePrefixSum, show ¬ (offset + m < offset + 1) by omega,
          show ¬ (offset + 2 ^ (d + 1) ≤ offset + m) by omega, ↓reduceIte]
        rw [prefixNodes_succ_of_lt hm_pos hlt,
          Finset.sum_union (disjoint_left_right_map _ _), Finset.sum_map, Finset.sum_map]
        by_cases hmid : m ≤ 2 ^ d
        · have hl := ih offset (fun u ↦ Z (.left u)) hmid hmn
          have hr0 : privatePrefixSum
              (evalTreeAux (offset + 2 ^ d) d (fun u ↦ Z (.right u)) y n) (offset + m) = 0 := by
            cases d with
            | zero =>
              dsimp [evalTreeAux, privatePrefixSum]; split_ifs <;>
                exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
            | succ d' =>
              dsimp [evalTreeAux, privatePrefixSum]
              exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          simp only [min_eq_left hmid, show m - 2 ^ d = 0 by omega, prefixNodes_zero_right,
            Finset.sum_empty, add_zero, hr0, hl, treeLeftEmb_apply, nodeLeft_left, nodeRight_left]
        · push Not at hmid
          have hl_cap : privatePrefixSum
              (evalTreeAux offset d (fun u ↦ Z (.left u)) y n) (offset + m) =
              privatePrefixSum
                (evalTreeAux offset d (fun u ↦ Z (.left u)) y n) (offset + 2 ^ d) := by
            cases d with
            | zero =>
              dsimp [evalTreeAux]; split_ifs <;>
                simp [privatePrefixSum, show ¬ (offset + m < offset + 1) by omega,
                  show offset + 1 ≤ offset + m by omega]
            | succ d' =>
              simp [evalTreeAux, privatePrefixSum, show ¬ (offset + m < offset + 1) by omega,
                show offset + 2 ^ (d' + 1) ≤ offset + m by simpa using hmid.le,
                show ¬ (offset + 2 ^ (d' + 1) < offset + 1) by
                  have : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_two_pow; omega]
          have hl := ih offset (fun u ↦ Z (.left u)) le_rfl (by omega)
          have hr := ih (offset + 2 ^ d) (fun u ↦ Z (.right u)) (m := m - 2 ^ d)
            (by rw [pow_succ'] at hlt; omega) (by omega)
          rw [hl_cap, hl, ← show (offset + 2 ^ d) + (m - 2 ^ d) = offset + m by omega, hr,
            min_eq_right hmid.le]
          congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext s; simp only [Finset.mem_Icc, treeRightEmb_apply, nodeLeft_right, nodeRight_right]
          omega

theorem privatePrefixSum_runUpdates_buildTree {d n : ℕ} (hn : n ≤ 2 ^ d) (Z : TreeNode d → ℝ)
    (y : ℕ → ℝ) :
    privatePrefixSum (runUpdates (buildTree d Z) y n) n =
      (∑ s ∈ Finset.Icc 1 n, y s) + ∑ u ∈ prefixNodes d n, Z u := by
  rw [buildTree_def, runUpdates_buildTreeAux]
  have h := privatePrefixSum_evalTreeAux 0 d Z y (m := n) (n := n) hn (by omega)
  simpa only [zero_add, Finset.sum_add_distrib, sum_prefixNodes_eq_sum_Icc hn] using h

/-! ### 2. Challenger and Final Gibbs Distributions -/

private abbrev RatIoo01 := {r : ℚ // (0 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 1}
private instance instNonemptyRatIoo01 : Nonempty RatIoo01 := ⟨⟨1 / 2, by norm_num⟩⟩

private noncomputable def bernoulliDivMeas (ε p q : ℝ) : ℝ :=
  have := Classical.dec (0 ≤ ε)
  if 0 ≤ ε then
    (⨅ r : RatIoo01,
      ENNReal.ofReal (ε * |p - (r : ℝ)| + InformationTheory.binaryKLDiv (r : ℝ) q)).toReal
  else 0

private lemma bernoulliDivMeas_eq {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (p : ℝ) :
    bernoulliDivMeas ε p q = bernoulliDiv ε p q := by
  classical
  simp only [bernoulliDivMeas, ite_eq_left_iff.mpr fun h ↦ absurd hε h]
  let g : ℝ → ℝ := fun u ↦ ε * |p - u| + InformationTheory.binaryKLDiv u q
  set I : ℝ≥0∞ := ⨅ r : RatIoo01, ENNReal.ofReal (g (r : ℝ))
  have hg_nn : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ g u := fun hu ↦
    add_nonneg (mul_nonneg hε (abs_nonneg _))
      (InformationTheory.binaryKLDiv_nonneg (Set.Ioo_subset_Icc_self hu) hq)
  have hI_top : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iInf_le (fun r : RatIoo01 ↦ ENNReal.ofReal (g (r : ℝ))) ⟨1 / 2, by norm_num⟩)
  refine le_antisymm (le_csInf (Set.Nonempty.image _ ⟨1 / 2, by norm_num⟩) ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hq0 : q ≠ 0 := hq.1.ne'; have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
    have huq : u / q ≠ 0 := (div_pos hu.1 hq.1).ne'
    have huq1 : (1 - u) / (1 - q) ≠ 0 := (div_pos (sub_pos.mpr hu.2) (sub_pos.mpr hq.2)).ne'
    have hcont : ContinuousAt g u := by
      dsimp only [g]; simp_rw [InformationTheory.binaryKLDiv_def]; fun_prop (disch := assumption)
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont δ hδ
    have hab : max 0 (u - η) < min 1 (u + η) :=
      lt_min (max_lt zero_lt_one (by linarith [hu.2])) (max_lt (by linarith [hu.1]) (by linarith))
    obtain ⟨r, hra, hrb⟩ := exists_rat_btwn hab
    have hr01 : (0 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 1 :=
      ⟨lt_of_le_of_lt (le_max_left 0 _) hra, lt_of_lt_of_le hrb (min_le_left 1 _)⟩
    have hd := hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right 0 (u - η)],
      by linarith [min_le_right 1 (u + η)]⟩)
    rw [Real.dist_eq, abs_lt] at hd
    have hIr : I.toReal ≤ g (r : ℝ) := by
      simpa [ENNReal.toReal_ofReal (hg_nn hr01)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (iInf_le (fun r' : RatIoo01 ↦ ENNReal.ofReal (g (r' : ℝ))) ⟨r, hr01⟩)
    linarith
  · have hle : ENNReal.ofReal (bernoulliDiv ε p q) ≤ I := le_iInf fun r ↦
      ENNReal.ofReal_le_ofReal (csInf_le ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact hg_nn hu⟩
        ⟨(r : ℝ), r.2, rfl⟩)
    simpa [ENNReal.toReal_ofReal (bernoulliDiv_nonneg hε hq p)] using ENNReal.toReal_mono hI_top hle

private lemma measurable_bernoulliDivMeas_comp {X : Type*} [MeasurableSpace X] (ε : ℝ)
    {p q : X → ℝ} (hp : Measurable p) (hq : Measurable q) :
    Measurable fun x ↦ bernoulliDivMeas ε (p x) (q x) := by
  have hm3 : Measurable fun z : ℝ × ℝ × ℝ ↦ bernoulliDivMeas z.1 z.2.1 z.2.2 := by
    dsimp only [bernoulliDivMeas]
    refine Measurable.ite (measurableSet_le measurable_const measurable_fst) ?_ measurable_const
    refine (Measurable.iInf fun r : RatIoo01 ↦ Measurable.ennreal_ofReal ?_).ennreal_toReal
    simp_rw [InformationTheory.binaryKLDiv_def]; fun_prop
  exact hm3.comp (measurable_const.prodMk (hp.prodMk hq))

attribute [irreducible] bernoulliDivMeas

theorem measurable_bernoulliDiv {X : Type*} [MeasurableSpace X] {ε : ℝ} (hε : 0 ≤ ε)
    {p q : X → ℝ} (hp : Measurable p) (hq : Measurable q) (hq_mem : ∀ x, q x ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable fun x ↦ bernoulliDiv ε (p x) (q x) := by
  have heq : (fun x ↦ bernoulliDiv ε (p x) (q x)) = fun x ↦ bernoulliDivMeas ε (p x) (q x) :=
    funext fun x ↦ (bernoulliDivMeas_eq hε (hq_mem x) (p x)).symm
  rw [heq]; exact measurable_bernoulliDivMeas_comp ε hp hq

private lemma continuous_bernoulliDiv_fst' {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous fun p ↦ bernoulliDiv ε p q := by
  refine Metric.continuous_iff.mpr fun p δ hδ ↦ ⟨δ / (ε + 1), div_pos hδ (by positivity), ?_⟩
  intro p' hp'; rw [Real.dist_eq] at hp' ⊢
  calc |bernoulliDiv ε p' q - bernoulliDiv ε p q|
      ≤ ε * |p' - p| := abs_bernoulliDiv_sub_le_fst hε hq p' p
    _ ≤ (ε + 1) * |p' - p| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (ε + 1) * (δ / (ε + 1)) := mul_lt_mul_of_pos_left hp' (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

theorem measurableSet_paramSpace (K : ℕ) : MeasurableSet (paramSpace K) :=
  (isOpen_paramSpace K).measurableSet

@[simp]
theorem volume_paramSpace (K : ℕ) : (volume : Measure (Fin K → ℝ)) (paramSpace K) = 1 := by
  rw [paramSpace_def, MeasureTheory.volume_pi, Measure.pi_pi]; simp [Real.volume_Ioo]

theorem isOpen_altForArm (K : ℕ) (a₀ : Fin K) : IsOpen (altForArm K a₀) := by
  have heq : altForArm K a₀ = paramSpace K ∩ ⋃ b : Fin K, {θ : Fin K → ℝ | θ a₀ < θ b} := by
    ext θ; simp [mem_altForArm_iff]
  rw [heq]; exact (isOpen_paramSpace K).inter
    (isOpen_iUnion fun b ↦ isOpen_lt (continuous_apply a₀) (continuous_apply b))

theorem measurableSet_altForArm (K : ℕ) (a₀ : Fin K) : MeasurableSet (altForArm K a₀) :=
  (isOpen_altForArm K a₀).measurableSet

theorem measurableSet_altSet {K : ℕ} [NeZero K] (θ : Fin K → ℝ) : MeasurableSet (altSet θ) :=
  measurableSet_altForArm K (bestArm θ)

private lemma exists_ne_arm {K : ℕ} (hK : 2 ≤ K) (a : Fin K) : ∃ b : Fin K, b ≠ a := by
  refine ⟨if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun h ↦ ?_⟩
  have hval := congrArg Fin.val h
  by_cases ha0 : a.val = 0
  · simp [ha0] at hval
  · simp [ha0] at hval; omega

theorem volume_altForArm_bounds {K : ℕ} (hK : 2 ≤ K) (a₀ : Fin K) :
    ENNReal.ofReal (1 / 4) ≤ volume (altForArm K a₀) ∧ volume (altForArm K a₀) ≤ 1 := by
  obtain ⟨b₀, hb₀⟩ := exists_ne_arm hK a₀
  let B : Set (Fin K → ℝ) := Set.univ.pi fun c ↦
    if c = a₀ then Set.Ioo (0 : ℝ) (1 / 2)
    else if c = b₀ then Set.Ioo (1 / 2 : ℝ) 1 else Set.Ioo (0 : ℝ) 1
  have hB_sub : B ⊆ altForArm K a₀ := fun θ hθ ↦ by
    rw [mem_altForArm_iff]; refine ⟨mem_paramSpace_iff.mpr fun c ↦ ?_, b₀, ?_⟩
    · have hc := hθ c trivial
      rcases eq_or_ne c a₀ with rfl | hca
      · simp only [↓reduceIte, Set.mem_Ioo] at hc; exact ⟨hc.1, by linarith⟩
      · rcases eq_or_ne c b₀ with rfl | hcb
        · simp only [hca, ↓reduceIte, Set.mem_Ioo] at hc; exact ⟨by linarith, hc.2⟩
        · simpa [hca, hcb] using hc
    · have ha := hθ a₀ trivial; have hb := hθ b₀ trivial
      simp only [↓reduceIte, hb₀, Set.mem_Ioo] at ha hb; linarith
  have hB_vol : volume B = ENNReal.ofReal (1 / 4) := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    have hfac : ∀ c : Fin K, volume (if c = a₀ then Set.Ioo (0 : ℝ) (1 / 2)
        else if c = b₀ then Set.Ioo (1 / 2 : ℝ) 1 else Set.Ioo (0 : ℝ) 1) =
        if c = a₀ then volume (Set.Ioo (0 : ℝ) (1 / 2))
        else if c = b₀ then volume (Set.Ioo (1 / 2 : ℝ) 1) else 1 := fun c ↦ by
      split_ifs <;> simp [Real.volume_Ioo]
    simp_rw [hfac]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
      ← Finset.mul_prod_erase (Finset.univ.erase a₀) _
        (Finset.mem_erase.mpr ⟨hb₀, Finset.mem_univ b₀⟩)]
    have hrest : ∏ x ∈ (Finset.univ.erase a₀).erase b₀,
        (if x = a₀ then volume (Set.Ioo (0 : ℝ) (1 / 2))
         else if x = b₀ then volume (Set.Ioo (1 / 2 : ℝ) 1) else (1 : ℝ≥0∞)) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
    rw [hrest, mul_one]
    simp only [↓reduceIte, hb₀, Real.volume_Ioo, sub_zero]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  exact ⟨hB_vol ▸ measure_mono hB_sub,
    (measure_mono fun _ h ↦ (mem_altForArm_iff.mp h).1).trans_eq (volume_paramSpace K)⟩

theorem volume_altForArm_ne_zero {K : ℕ} (hK : 2 ≤ K) (a₀ : Fin K) :
    volume (altForArm K a₀) ≠ 0 :=
  ((ENNReal.ofReal_pos.mpr (by norm_num)).trans_le (volume_altForArm_bounds hK a₀).1).ne'

theorem volume_altForArm_lt_top (K : ℕ) (a₀ : Fin K) : volume (altForArm K a₀) < ⊤ :=
  ((measure_mono fun _ h ↦ (mem_altForArm_iff.mp h).1).trans_eq (volume_paramSpace K)).trans_lt
    ENNReal.one_lt_top

theorem measureReal_restrict_altForArm_mem_Icc {K : ℕ} (hK : 2 ≤ K) (a₀ : Fin K) :
    (volume.restrict (altForArm K a₀)).real Set.univ ∈ Set.Icc (1 / 4 : ℝ) 1 := by
  have hb := volume_altForArm_bounds hK a₀; have htop := (volume_altForArm_lt_top K a₀).ne
  rw [measureReal_def, Measure.restrict_apply_univ]
  exact ⟨by simpa using ENNReal.toReal_mono htop hb.1,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hb.2⟩

private lemma integrableOn_gibbsWeight {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (c m : Fin K → ℝ)
    (hm : m ∈ paramSpace K) {S : Set (Fin K → ℝ)} (hS : S ⊆ paramSpace K) (hSm : MeasurableSet S) :
    IntegrableOn (fun θ : Fin K → ℝ ↦
      Real.exp (- ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a))) S volume := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact ((measure_mono hS).trans_eq (volume_paramSpace K)).trans_lt ENNReal.one_lt_top⟩
  have hcont : Continuous (fun θ : Fin K → ℝ ↦
      Real.exp (- ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a))) := by
    have : ∀ a : Fin K, Continuous fun θ : Fin K → ℝ ↦ bernoulliDiv ε (θ a) (m a) := fun a ↦
      (continuous_bernoulliDiv_fst' hε (mem_paramSpace_iff.mp hm a)).comp (continuous_apply a)
    fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp (∑ a : Fin K, |c a| * ε))
    (ae_restrict_of_forall_mem hSm fun θ hθ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc - ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a)
      ≤ |∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a)| := neg_le_abs _
    _ ≤ ∑ a : Fin K, |c a * bernoulliDiv ε (θ a) (m a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin K, |c a| * ε := Finset.sum_le_sum fun a _ ↦ by
        have hma := mem_paramSpace_iff.mp hm a
        rw [abs_mul, abs_of_nonneg (bernoulliDiv_nonneg hε hma _)]
        exact mul_le_mul_of_nonneg_left
          (bernoulliDiv_le_eps hε (mem_Icc_of_mem_paramSpace (hS hθ) a) hma) (abs_nonneg _)

private lemma gibbsIntegral_bounds {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {c m : Fin K → ℝ}
    (hc : ∀ a, 0 ≤ c a) (hm : m ∈ paramSpace K) {S : Set (Fin K → ℝ)} (hS : S ⊆ paramSpace K)
    (hSm : MeasurableSet S) :
    (volume.restrict S).real Set.univ * Real.exp (-ε * ∑ a : Fin K, c a) ≤
        (∫ θ in S, Real.exp (- ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a))) ∧
      (∫ θ in S, Real.exp (- ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a))) ≤
        (volume.restrict S).real Set.univ := by
  have hlt : volume S < ⊤ :=
    ((measure_mono hS).trans_eq (volume_paramSpace K)).trans_lt ENNReal.one_lt_top
  have hint := integrableOn_gibbsWeight hε c m hm hS hSm
  rw [measureReal_restrict_apply_univ]
  refine ⟨?_, ?_⟩
  · have hlow : ∀ θ ∈ S, Real.exp (-ε * ∑ a : Fin K, c a) ≤
        Real.exp (- ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a)) := fun θ hθ ↦ by
      rw [Real.exp_le_exp]
      have hsum : ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a) ≤ ∑ a : Fin K, c a * ε :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (bernoulliDiv_le_eps hε (mem_Icc_of_mem_paramSpace (hS hθ) a)
            (mem_paramSpace_iff.mp hm a)) (hc a)
      rw [← Finset.sum_mul] at hsum; linarith
    simpa [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on (integrableOn_const hlt.ne) hint hSm hlow
  · have hhigh : ∀ θ ∈ S, Real.exp (- ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a)) ≤ 1 :=
      fun θ _ ↦ by
        rw [← Real.exp_zero, Real.exp_le_exp]
        linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ mul_nonneg (hc a)
          (bernoulliDiv_nonneg hε (mem_paramSpace_iff.mp hm a) (θ a))]
    simpa [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on hint (integrableOn_const hlt.ne) hSm hhigh

/-- Partition function $Z_t = \int_{\mathrm{Alt}(\hat{a})} \exp(-\beta \sum_a w_a
d_\varepsilon^{\mathrm{Ber}}(\theta_a, m_a))\,d\theta$ of the challenger Gibbs distribution. -/
noncomputable def challengerGibbsPartition {K : ℕ} (ε β : ℝ) (a_hat : Fin K)
    (w m : Fin K → ℝ) : ℝ :=
  ∫ θ in altForArm K a_hat, Real.exp (-β * ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a))

private lemma neg_mul_sum_eq {K : ℕ} (β : ℝ) (w f : Fin K → ℝ) :
    -β * ∑ a : Fin K, w a * f a = - ∑ a : Fin K, (β * w a) * f a := by
  rw [neg_mul, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem challengerGibbsPartition_mem_Icc {K : ℕ} (hK : 2 ≤ K) {ε β : ℝ} (hε : 0 ≤ ε)
    (hβ : 0 ≤ β) (a_hat : Fin K) {w m : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) (hm : m ∈ paramSpace K) :
    challengerGibbsPartition ε β a_hat w m ∈
      Set.Icc ((1 / 4) * Real.exp (-β * ε * ∑ a : Fin K, w a)) 1 := by
  have hb := gibbsIntegral_bounds hε (c := fun a ↦ β * w a) (fun a ↦ mul_nonneg hβ (hw a)) hm
    (fun _ h ↦ (mem_altForArm_iff.mp h).1) (measurableSet_altForArm K a_hat)
  have hvol := measureReal_restrict_altForArm_mem_Icc hK a_hat
  have heq : challengerGibbsPartition ε β a_hat w m =
      ∫ θ in altForArm K a_hat,
        Real.exp (- ∑ a : Fin K, (β * w a) * bernoulliDiv ε (θ a) (m a)) := by
    simp only [challengerGibbsPartition, neg_mul_sum_eq]
  have hsum : -ε * ∑ a : Fin K, β * w a = -β * ε * ∑ a : Fin K, w a := by
    rw [← Finset.mul_sum]; ring
  rw [heq]; rw [hsum] at hb
  exact ⟨(mul_le_mul_of_nonneg_right hvol.1 (Real.exp_pos _).le).trans hb.1, hb.2.trans hvol.2⟩

theorem challengerGibbsPartition_pos {K : ℕ} (hK : 2 ≤ K) {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (a_hat : Fin K) {w m : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) (hm : m ∈ paramSpace K) :
    0 < challengerGibbsPartition ε β a_hat w m :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _))
    (challengerGibbsPartition_mem_Icc hK hε hβ a_hat hw hm).1

/-- Challenger Gibbs probability distribution $q_t$ on $\mathrm{Alt}(\hat{a}_t)$. -/
noncomputable def challengerGibbsMeasure {K : ℕ} (hK : 2 ≤ K) (ε β : ℝ) (a_hat : Fin K)
    (w m : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  have := hK
  @ite _ (0 ≤ ε ∧ 0 ≤ β ∧ (∀ a, 0 ≤ w a) ∧ m ∈ paramSpace K) (Classical.dec _)
    ((volume.restrict (altForArm K a_hat)).withDensity fun θ ↦
      ENNReal.ofReal (Real.exp (-β * ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)) /
        challengerGibbsPartition ε β a_hat w m))
    ((volume (altForArm K a_hat))⁻¹ • volume.restrict (altForArm K a_hat))

theorem challengerGibbsMeasure_eq_withDensity {K : ℕ} (hK : 2 ≤ K) {ε β : ℝ} (hε : 0 ≤ ε)
    (hβ : 0 ≤ β) (a_hat : Fin K) {w m : Fin K → ℝ} (hw : ∀ a, 0 ≤ w a) (hm : m ∈ paramSpace K) :
    challengerGibbsMeasure hK ε β a_hat w m =
      (volume.restrict (altForArm K a_hat)).withDensity fun θ ↦
        ENNReal.ofReal (Real.exp (-β * ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)) /
          challengerGibbsPartition ε β a_hat w m) := by
  exact ite_eq_left ⟨hε, hβ, hw, hm⟩

instance instIsProbabilityMeasureChallengerGibbs {K : ℕ} (hK : 2 ≤ K) (ε β : ℝ) (a_hat : Fin K)
    (w m : Fin K → ℝ) : IsProbabilityMeasure (challengerGibbsMeasure hK ε β a_hat w m) := by
  classical
  constructor
  by_cases hcond : 0 ≤ ε ∧ 0 ≤ β ∧ (∀ a, 0 ≤ w a) ∧ m ∈ paramSpace K
  · obtain ⟨hε, hβ, hw, hm⟩ := hcond
    rw [challengerGibbsMeasure_eq_withDensity hK hε hβ a_hat hw hm,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hZ := challengerGibbsPartition_pos hK hε hβ a_hat hw hm
    have hint : Integrable (fun θ : Fin K → ℝ ↦
        Real.exp (-β * ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)) /
          challengerGibbsPartition ε β a_hat w m) (volume.restrict (altForArm K a_hat)) := by
      simpa only [IntegrableOn, neg_mul_sum_eq] using
        (integrableOn_gibbsWeight hε (fun a ↦ β * w a) m hm
          (fun _ h ↦ (mem_altForArm_iff.mp h).1) (measurableSet_altForArm K a_hat)).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le hZ.le),
      integral_div, ← challengerGibbsPartition, div_self hZ.ne', ENNReal.ofReal_one]
  · simp only [challengerGibbsMeasure, hcond, ↓reduceIte, smul_apply,
      Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (volume_altForArm_ne_zero hK a_hat)
      (volume_altForArm_lt_top K a_hat).ne

private lemma challengerGibbsMeasure_compl_altForArm {K : ℕ} (hK : 2 ≤ K) (ε β : ℝ)
    (a_hat : Fin K) (w m : Fin K → ℝ) :
    challengerGibbsMeasure hK ε β a_hat w m (altForArm K a_hat)ᶜ = 0 := by
  classical
  have hnull : volume.restrict (altForArm K a_hat) (altForArm K a_hat)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_altForArm K a_hat).compl, Set.compl_inter_self,
      measure_empty]
  dsimp only [challengerGibbsMeasure]; split_ifs
  · exact withDensity_absolutelyContinuous _ _ hnull
  · simp [hnull]

@[simp] theorem challengerGibbsMeasure_altForArm {K : ℕ} (hK : 2 ≤ K) (ε β : ℝ) (a_hat : Fin K)
    (w m : Fin K → ℝ) : challengerGibbsMeasure hK ε β a_hat w m (altForArm K a_hat) = 1 :=
  (prob_compl_eq_zero_iff (measurableSet_altForArm K a_hat)).mp
    (challengerGibbsMeasure_compl_altForArm hK ε β a_hat w m)

@[simp] theorem challengerGibbsMeasure_paramSpace {K : ℕ} (hK : 2 ≤ K) (ε β : ℝ) (a_hat : Fin K)
    (w m : Fin K → ℝ) : challengerGibbsMeasure hK ε β a_hat w m (paramSpace K) = 1 :=
  le_antisymm prob_le_one ((challengerGibbsMeasure_altForArm hK ε β a_hat w m).symm.trans_le
    (measure_mono fun _ h ↦ (mem_altForArm_iff.mp h).1))

private lemma measurable_gibbsRatioOn {X : Type*} [MeasurableSpace X] {K : ℕ} (ε : ℝ)
    {c m : X → Fin K → ℝ} (hc : ∀ a, Measurable fun x ↦ c x a)
    (hm : ∀ a, Measurable fun x ↦ m x a) (S E : Set (Fin K → ℝ)) :
    Measurable fun x ↦
      (∫⁻ θ, ENNReal.ofReal
        (Real.exp (- ∑ a : Fin K, c x a * bernoulliDivMeas ε (θ a) (m x a)))
        ∂volume.restrict S)⁻¹ *
      (∫⁻ θ in E, ENNReal.ofReal
        (Real.exp (- ∑ a : Fin K, c x a * bernoulliDivMeas ε (θ a) (m x a)))
        ∂volume.restrict S) := by
  let g : X → (Fin K → ℝ) → ℝ≥0∞ := fun x θ ↦
    ENNReal.ofReal (Real.exp (- ∑ a : Fin K, c x a * bernoulliDivMeas ε (θ a) (m x a)))
  have hg : Measurable (Function.uncurry g) := by
    refine Measurable.ennreal_ofReal (Real.measurable_exp.comp (Measurable.neg ?_))
    refine Finset.measurable_sum _ fun a _ ↦ ((hc a).comp measurable_fst).mul ?_
    exact measurable_bernoulliDivMeas_comp ε ((measurable_pi_apply a).comp measurable_snd)
      ((hm a).comp measurable_fst)
  exact hg.lintegral_prod_right'.inv.mul hg.lintegral_prod_right'

private lemma measurable_prod_fintype_ennreal {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] {f : α → β → ℝ≥0∞}
    (hf : ∀ a, Measurable (f a)) : Measurable fun p : α × β ↦ f p.1 p.2 := by
  classical
  cases nonempty_fintype α
  have hsum : (fun p : α × β ↦ f p.1 p.2) = fun p ↦
      ∑ a : α, Set.indicator {q : α × β | q.1 = a} (fun q ↦ f a q.2) p := by
    ext ⟨a, b⟩; rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [ha'.symm]
    · simp
  rw [hsum]
  exact Finset.measurable_sum _ fun a _ ↦
    ((hf a).comp measurable_snd).indicator ((measurableSet_singleton a).preimage measurable_fst)

theorem measurable_challengerGibbsMeasure {K : ℕ} (hK : 2 ≤ K) (ε β : ℝ) :
    Measurable fun p : Fin K × (Fin K → ℝ) × (Fin K → ℝ) ↦
      challengerGibbsMeasure hK ε β p.1 p.2.1 p.2.2 := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦
    measurable_prod_fintype_ennreal
      (f := fun (a_hat : Fin K) (q : (Fin K → ℝ) × (Fin K → ℝ)) ↦
        challengerGibbsMeasure hK ε β a_hat q.1 q.2 E) fun a_hat ↦ ?_
  by_cases hεβ : 0 ≤ ε ∧ 0 ≤ β
  · obtain ⟨hε, hβ⟩ := hεβ
    let Svalid : Set ((Fin K → ℝ) × (Fin K → ℝ)) := {q | (∀ a, 0 ≤ q.1 a) ∧ q.2 ∈ paramSpace K}
    have hSvalid : MeasurableSet Svalid := by
      have hset : Svalid =
          (⋂ a : Fin K, {q : (Fin K → ℝ) × (Fin K → ℝ) | (0 : ℝ) ≤ q.1 a}) ∩
            Prod.snd ⁻¹' paramSpace K := by ext q; simp [Svalid]
      rw [hset]
      refine (MeasurableSet.iInter fun a ↦ ?_).inter
        ((measurableSet_paramSpace K).preimage measurable_snd)
      exact measurableSet_le measurable_const
        ((measurable_pi_apply a).comp (measurable_fst (α := Fin K → ℝ) (β := Fin K → ℝ)))
    have hrat := measurable_gibbsRatioOn ε
      (c := fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦ fun a ↦ β * q.1 a) (m := fun q ↦ q.2)
      (fun a ↦ measurable_const.mul ((measurable_pi_apply a).comp measurable_fst))
      (fun a ↦ (measurable_pi_apply a).comp measurable_snd) (altForArm K a_hat) E
    have heq : (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦
          challengerGibbsMeasure hK ε β a_hat q.1 q.2 E) =
        fun q ↦ if q ∈ Svalid then
          (∫⁻ θ, ENNReal.ofReal
            (Real.exp (- ∑ a : Fin K, (β * q.1 a) * bernoulliDivMeas ε (θ a) (q.2 a)))
            ∂volume.restrict (altForArm K a_hat))⁻¹ *
          (∫⁻ θ in E, ENNReal.ofReal
            (Real.exp (- ∑ a : Fin K, (β * q.1 a) * bernoulliDivMeas ε (θ a) (q.2 a)))
            ∂volume.restrict (altForArm K a_hat))
        else (volume (altForArm K a_hat))⁻¹ * volume.restrict (altForArm K a_hat) E := by
      ext ⟨w, m⟩
      by_cases hv : (w, m) ∈ Svalid
      · obtain ⟨hw, hm⟩ := hv; have hv' : (w, m) ∈ Svalid := ⟨hw, hm⟩
        rw [challengerGibbsMeasure_eq_withDensity hK hε hβ a_hat hw hm, withDensity_apply _ hE,
          ite_eq_left_iff.mpr fun h ↦ absurd hv' h]
        have hZ := challengerGibbsPartition_pos hK hε hβ a_hat hw hm
        have hg_eq : ∀ θ : Fin K → ℝ,
            Real.exp (- ∑ a : Fin K, (β * w a) * bernoulliDivMeas ε (θ a) (m a)) =
              Real.exp (-β * ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)) := fun θ ↦ by
          simp_rw [bernoulliDivMeas_eq hε (mem_paramSpace_iff.mp hm _), neg_mul_sum_eq]
        have hint : IntegrableOn (fun θ : Fin K → ℝ ↦
            Real.exp (-β * ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)))
            (altForArm K a_hat) volume := by
          simpa only [neg_mul_sum_eq] using integrableOn_gibbsWeight hε (fun a ↦ β * w a) m hm
            (fun _ h ↦ (mem_altForArm_iff.mp h).1) (measurableSet_altForArm K a_hat)
        have hden : (∫⁻ θ, ENNReal.ofReal
            (Real.exp (-β * ∑ a : Fin K, w a * bernoulliDiv ε (θ a) (m a)))
            ∂volume.restrict (altForArm K a_hat)) =
            ENNReal.ofReal (challengerGibbsPartition ε β a_hat w m) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
        simp_rw [hg_eq, hden, ← lintegral_const_mul' _ _
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne')]
        refine lintegral_congr fun θ ↦ ?_
        rw [← ENNReal.ofReal_inv_of_pos hZ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
          inv_mul_eq_div]
      · have hnc : ¬ (0 ≤ ε ∧ 0 ≤ β ∧ (∀ a, 0 ≤ w a) ∧ m ∈ paramSpace K) :=
          fun h ↦ hv ⟨h.2.2.1, h.2.2.2⟩
        simp only [challengerGibbsMeasure, hnc, hv, ↓reduceIte, smul_apply, smul_eq_mul]
    rw [heq]; exact Measurable.ite hSvalid hrat measurable_const
  · have heq : (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦
          challengerGibbsMeasure hK ε β a_hat q.1 q.2 E) =
        fun _ ↦ (volume (altForArm K a_hat))⁻¹ * volume.restrict (altForArm K a_hat) E := by
      ext ⟨w, m⟩
      have hnc : ¬ (0 ≤ ε ∧ 0 ≤ β ∧ (∀ a, 0 ≤ w a) ∧ m ∈ paramSpace K) :=
        fun h ↦ hεβ ⟨h.1, h.2.1⟩
      simp only [challengerGibbsMeasure, hnc, ↓reduceIte, smul_apply, smul_eq_mul]
    rw [heq]; exact measurable_const

/-- Partition function $\int_{\Theta} \exp(-\sum_a N_a d_\varepsilon^{\mathrm{Ber}}(\theta_a,
m_a))\,d\theta$ of the final Gibbs distribution $q_{\mathrm{Final}}$. -/
noncomputable def finalGibbsPartition {K : ℕ} (ε : ℝ) (N : Fin K → ℕ) (m : Fin K → ℝ) : ℝ :=
  ∫ θ in paramSpace K, Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a))

/-- Normalized Lebesgue density $q_{\mathrm{Final}}(\theta)$ supported on `paramSpace K`. -/
noncomputable def finalGibbsDensity {K : ℕ} (ε : ℝ) (N : Fin K → ℕ) (m θ : Fin K → ℝ) : ℝ :=
  @ite _ (θ ∈ paramSpace K) (Classical.dec _)
    (Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) / finalGibbsPartition ε N m)
    0

theorem finalGibbsPartition_mem_Icc {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (N : Fin K → ℕ)
    {m : Fin K → ℝ} (hm : m ∈ paramSpace K) :
    finalGibbsPartition ε N m ∈ Set.Icc (Real.exp (-ε * ∑ a : Fin K, (N a : ℝ))) 1 := by
  have hb := gibbsIntegral_bounds hε (c := fun a ↦ (N a : ℝ)) (fun _ ↦ Nat.cast_nonneg _) hm
    Subset.rfl (measurableSet_paramSpace K)
  have hvol : (volume.restrict (paramSpace K)).real Set.univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, volume_paramSpace, ENNReal.toReal_one]
  rw [hvol, one_mul] at hb; exact hb

theorem finalGibbsPartition_pos {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (N : Fin K → ℕ)
    {m : Fin K → ℝ} (hm : m ∈ paramSpace K) : 0 < finalGibbsPartition ε N m :=
  lt_of_lt_of_le (Real.exp_pos _) (finalGibbsPartition_mem_Icc hε N hm).1

theorem finalGibbsPartition_le_one {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (N : Fin K → ℕ)
    {m : Fin K → ℝ} (hm : m ∈ paramSpace K) : finalGibbsPartition ε N m ≤ 1 :=
  (finalGibbsPartition_mem_Icc hε N hm).2

theorem finalGibbsDensity_div_finalGibbsDensity {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (N : Fin K → ℕ)
    {m θ μ : Fin K → ℝ} (hm : m ∈ paramSpace K) (hθ : θ ∈ paramSpace K) (hμ : μ ∈ paramSpace K) :
    finalGibbsDensity ε N m θ / finalGibbsDensity ε N m μ =
      Real.exp (- ∑ a : Fin K,
        (N a : ℝ) * (bernoulliDiv ε (θ a) (m a) - bernoulliDiv ε (μ a) (m a))) := by
  have hZ := (finalGibbsPartition_pos hε N hm).ne'
  simp only [finalGibbsDensity, hθ, hμ, ↓reduceIte, div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
  congr 1; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

/-- Final Gibbs recommendation distribution $q_{\mathrm{Final}}$ on `paramSpace K`. -/
noncomputable def finalGibbsMeasure {K : ℕ} (ε : ℝ) (N : Fin K → ℕ) (m : Fin K → ℝ) :
    Measure (Fin K → ℝ) :=
  @ite _ (0 ≤ ε ∧ m ∈ paramSpace K) (Classical.dec _)
    ((volume.restrict (paramSpace K)).withDensity fun θ ↦
      ENNReal.ofReal (finalGibbsDensity ε N m θ))
    (volume.restrict (paramSpace K))

theorem finalGibbsMeasure_eq_withDensity {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (N : Fin K → ℕ)
    {m : Fin K → ℝ} (hm : m ∈ paramSpace K) :
    finalGibbsMeasure ε N m =
      (volume.restrict (paramSpace K)).withDensity fun θ ↦
        ENNReal.ofReal (finalGibbsDensity ε N m θ) := by
  simp only [finalGibbsMeasure, hε, hm, and_self, ↓reduceIte]

instance instIsProbabilityMeasureFinalGibbs {K : ℕ} (ε : ℝ) (N : Fin K → ℕ) (m : Fin K → ℝ) :
    IsProbabilityMeasure (finalGibbsMeasure ε N m) := by
  classical
  constructor
  by_cases hc : 0 ≤ ε ∧ m ∈ paramSpace K
  · obtain ⟨hε, hm⟩ := hc
    rw [finalGibbsMeasure_eq_withDensity hε N hm, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hZ := finalGibbsPartition_pos hε N hm
    have hcongr : (fun θ ↦ ENNReal.ofReal (finalGibbsDensity ε N m θ)) =ᶠ[
        ae (volume.restrict (paramSpace K))] fun θ ↦
        ENNReal.ofReal (Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) /
          finalGibbsPartition ε N m) :=
      ae_restrict_of_forall_mem (measurableSet_paramSpace K) fun θ hθ ↦ by
        simp only [finalGibbsDensity, hθ, ↓reduceIte]
    rw [lintegral_congr_ae hcongr]
    have hint := (integrableOn_gibbsWeight hε (fun a ↦ (N a : ℝ)) m hm Subset.rfl
      (measurableSet_paramSpace K)).div_const (finalGibbsPartition ε N m)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le hZ.le),
      integral_div, ← finalGibbsPartition, div_self hZ.ne', ENNReal.ofReal_one]
  · simp only [finalGibbsMeasure, hc, ↓reduceIte, Measure.restrict_apply_univ, volume_paramSpace]

private lemma finalGibbsMeasure_compl_paramSpace {K : ℕ} (ε : ℝ) (N : Fin K → ℕ)
    (m : Fin K → ℝ) : finalGibbsMeasure ε N m (paramSpace K)ᶜ = 0 := by
  classical
  have hnull : volume.restrict (paramSpace K) (paramSpace K)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_paramSpace K).compl, Set.compl_inter_self,
      measure_empty]
  dsimp only [finalGibbsMeasure]; split_ifs
  · exact withDensity_absolutelyContinuous _ _ hnull
  · exact hnull

@[simp] theorem finalGibbsMeasure_paramSpace {K : ℕ} (ε : ℝ) (N : Fin K → ℕ) (m : Fin K → ℝ) :
    finalGibbsMeasure ε N m (paramSpace K) = 1 :=
  (prob_compl_eq_zero_iff (measurableSet_paramSpace K)).mp
    (finalGibbsMeasure_compl_paramSpace ε N m)

theorem finalGibbsMeasure_real_apply {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (N : Fin K → ℕ)
    {m : Fin K → ℝ} (hm : m ∈ paramSpace K) {S : Set (Fin K → ℝ)} (hS : MeasurableSet S) :
    (finalGibbsMeasure ε N m).real S =
      (∫ θ in S ∩ paramSpace K,
        Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a))) /
        finalGibbsPartition ε N m := by
  classical
  have hZ := finalGibbsPartition_pos hε N hm
  rw [measureReal_def, finalGibbsMeasure_eq_withDensity hε N hm, withDensity_apply _ hS,
    Measure.restrict_restrict hS]
  have hcongr : (fun θ ↦ ENNReal.ofReal (finalGibbsDensity ε N m θ)) =ᶠ[
      ae (volume.restrict (S ∩ paramSpace K))] fun θ ↦
      ENNReal.ofReal (Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) /
        finalGibbsPartition ε N m) :=
    ae_restrict_of_forall_mem (hS.inter (measurableSet_paramSpace K)) fun θ hθ ↦ by
      simp only [finalGibbsDensity, hθ.2, ↓reduceIte]
  rw [lintegral_congr_ae hcongr]
  have hint := (integrableOn_gibbsWeight hε (fun a ↦ (N a : ℝ)) m hm Set.inter_subset_right
    (hS.inter (measurableSet_paramSpace K))).div_const (finalGibbsPartition ε N m)
  have hnn : 0 ≤ ∫ θ in S ∩ paramSpace K,
      Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) /
        finalGibbsPartition ε N m :=
    integral_nonneg fun _ ↦ div_nonneg (Real.exp_pos _).le hZ.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le hZ.le),
    ENNReal.toReal_ofReal hnn, integral_div]

private lemma volume_tie_hyperplane_eq_zero {K : ℕ} {a b : Fin K} (hab : b ≠ a) :
    (volume : Measure (Fin K → ℝ)) {θ : Fin K → ℝ | θ b = θ a} = 0 := by
  classical
  let L : (Fin K → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) b -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) a
  have hset : {θ : Fin K → ℝ | θ b = θ a} = (LinearMap.ker L : Set (Fin K → ℝ)) := by
    ext θ; simp [L, sub_eq_zero]
  have hne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    have hv : Function.update (0 : Fin K → ℝ) b 1 ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    simp [L, hab.symm] at hv
  rw [hset]; exact Measure.addHaar_submodule volume (LinearMap.ker L) hne

theorem finalGibbsMeasure_real_bestArm_ne_eq_altSet {K : ℕ} [NeZero K] (ε : ℝ) (N : Fin K → ℕ)
    (m θ_star : Fin K → ℝ) :
    (finalGibbsMeasure ε N m).real {θ : Fin K → ℝ | bestArm θ ≠ bestArm θ_star} =
      (finalGibbsMeasure ε N m).real (altSet θ_star) := by
  classical
  set μ := finalGibbsMeasure ε N m
  set a₀ := bestArm θ_star
  have hac : μ ≪ volume := by
    dsimp only [μ, finalGibbsMeasure]; split_ifs
    · exact (withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous
    · exact Measure.restrict_le_self.absolutelyContinuous
  have hsub : altSet θ_star ⊆ {θ : Fin K → ℝ | bestArm θ ≠ a₀} := fun θ hθ heq ↦ by
    obtain ⟨-, b, hlt⟩ := mem_altSet_iff.mp hθ
    have hle : θ b ≤ θ (bestArm θ) := isOptimalArm_bestArm θ b
    rw [heq] at hle; exact not_lt_of_ge hle hlt
  have hdiff_null : μ ({θ : Fin K → ℝ | bestArm θ ≠ a₀} \ altSet θ_star) = 0 := by
    have hcov : {θ : Fin K → ℝ | bestArm θ ≠ a₀} \ altSet θ_star ⊆
        (paramSpace K)ᶜ ∪ ⋃ b ∈ Finset.univ.erase a₀, {θ : Fin K → ℝ | θ b = θ a₀} := by
      intro θ ⟨hne, hnot⟩
      by_cases hp : θ ∈ paramSpace K
      · right
        have hopt : IsOptimalArm θ a₀ := by
          by_contra hno
          exact hnot (mem_altForArm_iff.mpr ⟨hp, by simpa [isOptimalArm_iff] using hno⟩)
        exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (bestArm θ)⟩)
          (le_antisymm (hopt (bestArm θ)) (isOptimalArm_bestArm θ a₀))
      · exact Or.inl hp
    refine measure_mono_null hcov (measure_union_null (finalGibbsMeasure_compl_paramSpace ε N m) ?_)
    exact (measure_biUnion_null_iff (Finset.univ.erase a₀).countable_toSet).mpr fun b hb ↦
      hac (volume_tie_hyperplane_eq_zero (Finset.mem_erase.mp hb).1)
  have hmeas_eq : μ {θ : Fin K → ℝ | bestArm θ ≠ a₀} = μ (altSet θ_star) := by
    refine le_antisymm ?_ (measure_mono hsub)
    calc μ {θ : Fin K → ℝ | bestArm θ ≠ a₀}
        = μ (altSet θ_star ∪ ({θ : Fin K → ℝ | bestArm θ ≠ a₀} \ altSet θ_star)) := by
            rw [Set.union_sdiff_cancel hsub]
      _ ≤ μ (altSet θ_star) + μ ({θ : Fin K → ℝ | bestArm θ ≠ a₀} \ altSet θ_star) :=
            measure_union_le _ _
      _ = μ (altSet θ_star) := by rw [hdiff_null, add_zero]
  simp only [measureReal_def, hmeas_eq]

theorem measurable_finalGibbsMeasure {K : ℕ} (ε : ℝ) :
    Measurable fun p : (Fin K → ℕ) × (Fin K → ℝ) ↦ finalGibbsMeasure ε p.1 p.2 := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  by_cases hε : 0 ≤ ε
  · let Svalid : Set ((Fin K → ℕ) × (Fin K → ℝ)) := {p | p.2 ∈ paramSpace K}
    have hSvalid : MeasurableSet Svalid := (measurableSet_paramSpace K).preimage measurable_snd
    have hrat := measurable_gibbsRatioOn ε
      (c := fun p : (Fin K → ℕ) × (Fin K → ℝ) ↦ fun a ↦ (p.1 a : ℝ)) (m := fun p ↦ p.2)
      (fun a ↦ (measurable_from_top (α := ℕ)).comp ((measurable_pi_apply a).comp measurable_fst))
      (fun a ↦ (measurable_pi_apply a).comp measurable_snd) (paramSpace K) E
    have heq : (fun p : (Fin K → ℕ) × (Fin K → ℝ) ↦ finalGibbsMeasure ε p.1 p.2 E) =
        fun p ↦ if p ∈ Svalid then
          (∫⁻ θ, ENNReal.ofReal
            (Real.exp (- ∑ a : Fin K, (p.1 a : ℝ) * bernoulliDivMeas ε (θ a) (p.2 a)))
            ∂volume.restrict (paramSpace K))⁻¹ *
          (∫⁻ θ in E, ENNReal.ofReal
            (Real.exp (- ∑ a : Fin K, (p.1 a : ℝ) * bernoulliDivMeas ε (θ a) (p.2 a)))
            ∂volume.restrict (paramSpace K))
        else volume.restrict (paramSpace K) E := by
      ext ⟨N, m⟩
      by_cases hm : m ∈ paramSpace K
      · have hv : (N, m) ∈ Svalid := hm
        rw [finalGibbsMeasure_eq_withDensity hε N hm, withDensity_apply _ hE,
          ite_eq_left_iff.mpr fun h ↦ absurd hv h, Measure.restrict_restrict hE]
        have hZ := finalGibbsPartition_pos hε N hm
        have hden : (∫⁻ θ, ENNReal.ofReal
            (Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDivMeas ε (θ a) (m a)))
            ∂volume.restrict (paramSpace K)) = ENNReal.ofReal (finalGibbsPartition ε N m) := by
          have h1 : ∀ θ : Fin K → ℝ,
              Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDivMeas ε (θ a) (m a)) =
                Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) := fun _ ↦ by
            simp_rw [bernoulliDivMeas_eq hε (mem_paramSpace_iff.mp hm _)]
          simp_rw [h1]
          exact (ofReal_integral_eq_lintegral_ofReal
            (integrableOn_gibbsWeight hε (fun a ↦ (N a : ℝ)) m hm Subset.rfl
              (measurableSet_paramSpace K))
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
        rw [hden, ← lintegral_const_mul' _ _
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne')]
        have hcongr : (fun θ ↦ ENNReal.ofReal (finalGibbsDensity ε N m θ)) =ᶠ[
            ae (volume.restrict (E ∩ paramSpace K))] fun θ ↦
            (ENNReal.ofReal (finalGibbsPartition ε N m))⁻¹ * ENNReal.ofReal
              (Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDivMeas ε (θ a) (m a))) :=
          ae_restrict_of_forall_mem (hE.inter (measurableSet_paramSpace K)) fun θ hθ ↦ by
            simp only [finalGibbsDensity, hθ.2, ↓reduceIte,
              bernoulliDivMeas_eq hε (mem_paramSpace_iff.mp hm _),
              ← ENNReal.ofReal_inv_of_pos hZ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
              inv_mul_eq_div]
        rw [lintegral_congr_ae hcongr]
      · have hv : (N, m) ∉ Svalid := hm
        simp only [finalGibbsMeasure, hm, hv, and_false, ↓reduceIte]
    rw [heq]; exact Measurable.ite hSvalid hrat measurable_const
  · have heq : (fun p : (Fin K → ℕ) × (Fin K → ℝ) ↦ finalGibbsMeasure ε p.1 p.2 E) =
        fun _ ↦ volume.restrict (paramSpace K) E := by
      ext ⟨N, m⟩; simp only [finalGibbsMeasure, hε, false_and, ↓reduceIte]
    rw [heq]; exact measurable_const

end Papers.arxiv_2610_04600

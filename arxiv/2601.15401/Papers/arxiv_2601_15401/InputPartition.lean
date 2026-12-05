module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Multi-Input Ciphertext Multiplication for Homomorphic Encryption", arXiv:2601.15401,
   https://arxiv.org/abs/2601.15401, DOI: https://doi.org/10.1109/TCSI.2026.3674689. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Input Partitioning, Multiplicative Depth Optimality, and Complexity Comparisons

This module formalizes Section 5.3, Table 2, and Section 6.2 (Table 4) of
*Multi-Input Ciphertext Multiplication for Homomorphic Encryption* (`arXiv:2601.15401`,
`main.tex:418-487, 630-687, 708`):

* Recursive input-partition trees `PartitionTree`, leaf counts `leafCount`, multiplicative depth
  `multDepth`, binary trees, and trees using multi-rescaling (`UsesMultiRS`, i.e., some internal
  node has `m ≥ 3` groups).
* **Universal multiplicative-depth lower bound (`clog_le_multDepth`)**: every valid partition
  tree on `n` inputs satisfies `⌈log₂ n⌉ ≤ multDepth T`.
* **Root-partition optimality criterion (`depthOptimal_root_iff`, `main.tex:435-436`)**: a
  top-level partition `(n₁, …, n_m)` of `n` extends to a depth-`⌈log₂ n⌉` tree if and only if
  every group satisfies `⌈log₂ n_i⌉ + (m - 1) ≤ ⌈log₂ n⌉`.
* **Power-of-two rigidity & characterization (`depthOptimal_pow_two_eq_balancedBinary`,
  `exists_depthOptimal_usesMultiRS_iff`, `main.tex:483, 943`)**: when `n = 2 ^ a`, the unique
  depth-optimal partition tree is the perfectly balanced binary tree (so combined rescaling
  cannot be applied without increasing depth); conversely, every non-power-of-two `n ≥ 1`
  admits a depth-optimal partition tree utilizing multi-rescaling.
* Exact verification of the 6-input examples (`fig: 6-CT mult`, `main.tex:433-435`), the
  17-input binary vs. optimized trees (`fig: tree structure for 17-PM`, `main.tex:449-452`,
  `79 + 2 = 81` vs. `41 + 2 = 43` rescaling units), all 10 rows of Table 2
  (`tab: partitioning example`, `main.tex:467-476`, including exact level-aligned `(I)NTT`
  formulas and the 4 minor arithmetic discrepancies in the table's parenthetical `(I)NTT`
  column), and the Section 6.2 Table 4 three-input complexity and latency savings
  (`tab: improved 3-ct mult`, `main.tex:630-687, 708`).

## Main definitions

* `Papers.arxiv_2601_15401.PartitionTree`: recursive multi-input multiplication partition tree.
* `Papers.arxiv_2601_15401.PartitionTree.leafCount`,
  `Papers.arxiv_2601_15401.PartitionTree.multDepth`,
  `Papers.arxiv_2601_15401.PartitionTree.IsDepthOptimal`: structural and depth predicates.
* `Papers.arxiv_2601_15401.PartitionTree.preRootRsUnits`,
  `Papers.arxiv_2601_15401.PartitionTree.totalRsUnits`,
  `Papers.arxiv_2601_15401.PartitionTree.preRootLevelINtt`: rescaling-unit and level-aligned
  `(I)NTT` cost functionals.
* `Papers.arxiv_2601_15401.priorThreeInputCost`,
  `Papers.arxiv_2601_15401.improvedThreeInputCost`: Table 4 operation-count and latency models.

## Main results

* `Papers.arxiv_2601_15401.PartitionTree.clog_le_multDepth`:
  `Nat.clog 2 T.leafCount ≤ T.multDepth`.
* `Papers.arxiv_2601_15401.depthOptimal_root_iff`: exact Section 5.3 depth-budget criterion.
* `Papers.arxiv_2601_15401.PartitionTree.depthOptimal_pow_two_eq_balancedBinary`: uniqueness
  of the perfectly balanced binary tree for `n = 2 ^ a`.
* `Papers.arxiv_2601_15401.exists_depthOptimal_usesMultiRS_iff`: multi-rescaling is feasible
  at optimal depth iff `n` is not a power of two.
* `Papers.arxiv_2601_15401.example17_rsUnits_comparison`,
  `Papers.arxiv_2601_15401.table2_rsUnits_summary`,
  `Papers.arxiv_2601_15401.improvedThreeInput_savings`: verified concrete and Table 2/4 results.
-/

public section

namespace Papers.arxiv_2601_15401

/-! ### Recursive Input-Partition Trees (`main.tex:418-485`) -/

/-- A recursive input-partition tree for multi-input ciphertext multiplication
(`main.tex:422-485`): a leaf is a single input ciphertext, and an internal node `node cs`
multiplies the outputs of `cs.length` child groups followed by `cs.length - 1` rescalings. -/
inductive PartitionTree : Type where
  /-- A single input ciphertext (`n = 1`). -/
  | leaf : PartitionTree
  /-- An internal multiplication node combining the subtrees in `children`. -/
  | node (children : List PartitionTree) : PartitionTree

namespace PartitionTree

/-- Sum of `f` over a list of partition trees. -/
def sumList (f : PartitionTree → ℕ) : List PartitionTree → ℕ
  | [] => 0
  | t :: ts => f t + sumList f ts

/-- Maximum of `f` over a list of partition trees. -/
def maxList (f : PartitionTree → ℕ) : List PartitionTree → ℕ
  | [] => 0
  | t :: ts => max (f t) (maxList f ts)

/-- Every element in `cs` has `f c ≤ maxList f cs`. -/
theorem le_maxList {f : PartitionTree → ℕ} :
    ∀ {cs : List PartitionTree} {c : PartitionTree}, c ∈ cs → f c ≤ maxList f cs
  | [], _, h => absurd h List.not_mem_nil
  | t :: ts, c, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_maxList hmem) (le_max_right _ _)

/-- If every element in `cs` satisfies `f c ≤ d`, then `maxList f cs ≤ d`. -/
theorem maxList_le {f : PartitionTree → ℕ} {d : ℕ} :
    ∀ {cs : List PartitionTree}, (∀ c ∈ cs, f c ≤ d) → maxList f cs ≤ d
  | [], _ => Nat.zero_le d
  | t :: _, h =>
    max_le (h t (List.mem_cons_self ..)) (maxList_le fun c hc ↦ h c (List.mem_cons_of_mem t hc))

/-- If every element in `cs` satisfies `f c ≤ B`, then `sumList f cs ≤ cs.length * B`. -/
theorem sumList_le_length_mul {f : PartitionTree → ℕ} {B : ℕ} :
    ∀ {cs : List PartitionTree}, (∀ c ∈ cs, f c ≤ B) → sumList f cs ≤ cs.length * B
  | [], _ => by simp [sumList]
  | t :: ts, h => by
    have ht : f t ≤ B := h t (List.mem_cons_self ..)
    have hts : sumList f ts ≤ ts.length * B :=
      sumList_le_length_mul fun c hc ↦ h c (List.mem_cons_of_mem t hc)
    simp only [sumList, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- `sumList f cs` equals `(cs.map f).sum`. -/
theorem sumList_eq_map_sum (f : PartitionTree → ℕ) :
    ∀ cs : List PartitionTree, sumList f cs = (cs.map f).sum
  | [] => rfl
  | t :: ts => by simp [sumList, sumList_eq_map_sum f ts]

mutual
/-- Number of input ciphertexts (leaves) of a partition tree. -/
def leafCount : PartitionTree → ℕ
  | .leaf => 1
  | .node cs => leafCountList cs

/-- Sum of `leafCount` over a list of partition trees. -/
def leafCountList : List PartitionTree → ℕ
  | [] => 0
  | t :: ts => leafCount t + leafCountList ts
end

/-- `leafCountList cs` equals `sumList leafCount cs`. -/
theorem leafCountList_eq_sumList :
    ∀ cs : List PartitionTree, leafCountList cs = sumList leafCount cs
  | [] => by rfl
  | t :: ts => by simp [leafCountList, sumList, leafCountList_eq_sumList ts]

@[simp]
theorem leafCount_leaf : leafCount .leaf = 1 := by
  rfl

@[simp]
theorem leafCount_node (cs : List PartitionTree) :
    leafCount (.node cs) = (cs.map leafCount).sum := by
  rw [leafCount, leafCountList_eq_sumList, sumList_eq_map_sum]

mutual
/-- Multiplicative depth of a partition tree (`main.tex:435`):
`0` for a leaf, and `(cs.length - 1) + max_{c ∈ cs} multDepth c` for an internal node. -/
def multDepth : PartitionTree → ℕ
  | .leaf => 0
  | .node cs => (cs.length - 1) + maxDepthList cs

/-- Maximum `multDepth` over a list of partition trees. -/
def maxDepthList : List PartitionTree → ℕ
  | [] => 0
  | t :: ts => max (multDepth t) (maxDepthList ts)
end

/-- `maxDepthList cs` equals `maxList multDepth cs`. -/
theorem maxDepthList_eq_maxList :
    ∀ cs : List PartitionTree, maxDepthList cs = maxList multDepth cs
  | [] => by rfl
  | t :: ts => by simp [maxDepthList, maxList, maxDepthList_eq_maxList ts]

@[simp]
theorem multDepth_leaf : multDepth .leaf = 0 := by
  rfl

@[simp]
theorem multDepth_node (cs : List PartitionTree) :
    multDepth (.node cs) = (cs.length - 1) + maxList multDepth cs := by
  rw [multDepth, maxDepthList_eq_maxList]

/-- A partition tree is valid when every internal node partitions its inputs into `m ≥ 2`
valid child subtrees. -/
inductive IsValid : PartitionTree → Prop where
  /-- A single ciphertext input is valid. -/
  | leaf : IsValid .leaf
  /-- An internal node with `m ≥ 2` valid children is valid. -/
  | node {cs : List PartitionTree} (hlen : 2 ≤ cs.length) (hcs : ∀ c ∈ cs, IsValid c) :
      IsValid (.node cs)

/-- A partition tree is binary when every internal node has exactly `2` children. -/
inductive IsBinary : PartitionTree → Prop where
  /-- A single ciphertext leaf is trivially binary. -/
  | leaf : IsBinary .leaf
  /-- An internal node with `2` binary children is binary. -/
  | node {cs : List PartitionTree} (hlen : cs.length = 2) (hcs : ∀ c ∈ cs, IsBinary c) :
      IsBinary (.node cs)

/-- A partition tree uses combined multi-rescaling (`main.tex:437`) when at least one internal
node combines `m ≥ 3` groups (producing `m - 1 ≥ 2` concatenated rescalings). -/
inductive UsesMultiRS : PartitionTree → Prop where
  /-- Multi-rescaling occurs directly at a node with `m ≥ 3` children. -/
  | root {cs : List PartitionTree} (hlen : 3 ≤ cs.length) : UsesMultiRS (.node cs)
  /-- Multi-rescaling occurs inside one of the child subtrees. -/
  | child {cs : List PartitionTree} {c : PartitionTree} (hmem : c ∈ cs) (h : UsesMultiRS c) :
      UsesMultiRS (.node cs)

/-- A partition tree is depth-optimal if it is valid and attains the minimum multiplicative depth
`⌈log₂ n⌉ = Nat.clog 2 T.leafCount`. -/
def IsDepthOptimal (T : PartitionTree) : Prop :=
  T.IsValid ∧ T.multDepth = Nat.clog 2 T.leafCount

/-- Every valid partition tree has at least one leaf (`0 < T.leafCount`). -/
theorem leafCount_pos {T : PartitionTree} (h : T.IsValid) : 0 < T.leafCount := by
  induction h with
  | leaf => exact Nat.zero_lt_one
  | @node cs hlen _ ih =>
    rcases cs with _ | ⟨t, ts⟩
    · simp at hlen
    · have ht := ih t (List.mem_cons_self ..)
      simp only [leafCount_node, List.map_cons, List.sum_cons]
      omega

/-- Perfectly balanced binary tree of height `a`, having `2 ^ a` leaves. -/
def balancedBinary : ℕ → PartitionTree
  | 0 => .leaf
  | a + 1 => .node [balancedBinary a, balancedBinary a]

/-- `balancedBinary a` is valid for every `a`. -/
theorem isValid_balancedBinary : ∀ a : ℕ, (balancedBinary a).IsValid
  | 0 => .leaf
  | a + 1 => .node (by simp) fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact isValid_balancedBinary a

/-- `balancedBinary a` is binary for every `a`. -/
theorem isBinary_balancedBinary : ∀ a : ℕ, (balancedBinary a).IsBinary
  | 0 => .leaf
  | a + 1 => .node rfl fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact isBinary_balancedBinary a

/-- `balancedBinary a` has exactly `2 ^ a` leaves. -/
@[simp]
theorem leafCount_balancedBinary : ∀ a : ℕ, (balancedBinary a).leafCount = 2 ^ a
  | 0 => by rfl
  | a + 1 => by
    simp only [balancedBinary, leafCount_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, leafCount_balancedBinary a, pow_succ]
    ring

/-- `balancedBinary a` has multiplicative depth `a`. -/
@[simp]
theorem multDepth_balancedBinary : ∀ a : ℕ, (balancedBinary a).multDepth = a
  | 0 => by rfl
  | a + 1 => by
    simp only [balancedBinary, multDepth_node, List.length_cons, List.length_nil, maxList,
      multDepth_balancedBinary a, Nat.max_zero, max_self]
    omega

/-- `balancedBinary a` is depth-optimal for every `a`. -/
theorem isDepthOptimal_balancedBinary (a : ℕ) : (balancedBinary a).IsDepthOptimal := by
  refine ⟨isValid_balancedBinary a, ?_⟩
  rw [multDepth_balancedBinary, leafCount_balancedBinary, Nat.clog_pow 2 a one_lt_two]

/-! ### Core Multiplicative Depth Theorems (Section 5.3, `main.tex:422-485`) -/

/-- Elementary inequality `m ≤ 2 ^ (m - 1)` for `1 ≤ m`. -/
private theorem le_two_pow_pred : ∀ {m : ℕ}, 1 ≤ m → m ≤ 2 ^ (m - 1)
  | 0, h => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := le_two_pow_pred (m := m + 1) (by omega)
    have h1 : m + 2 - 1 = m + 1 := rfl
    have h2 : m + 1 - 1 = m := rfl
    rw [h2] at ih
    rw [h1, pow_succ]
    omega

/-- Strict inequality `m < 2 ^ (m - 1)` for `3 ≤ m`. -/
private theorem lt_two_pow_pred : ∀ {m : ℕ}, 3 ≤ m → m < 2 ^ (m - 1)
  | 0, h | 1, h | 2, h => by omega
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := lt_two_pow_pred (m := m + 3) (by omega)
    have h1 : m + 4 - 1 = m + 3 := rfl
    have h2 : m + 3 - 1 = m + 2 := rfl
    rw [h2] at ih
    rw [h1, pow_succ]
    omega

/-- **Leaf-capacity upper bound**: any valid partition tree of multiplicative depth `d` has at
most `2 ^ d` leaves (`T.leafCount ≤ 2 ^ T.multDepth`). -/
theorem leafCount_le_two_pow_multDepth {T : PartitionTree} (h : T.IsValid) :
    T.leafCount ≤ 2 ^ T.multDepth := by
  induction h with
  | leaf => simp
  | @node cs hlen _ ih =>
    rw [leafCount_node, ← sumList_eq_map_sum, multDepth_node]
    have hchild : ∀ c ∈ cs, c.leafCount ≤ 2 ^ maxList multDepth cs := fun c hc ↦
      le_trans (ih c hc) (Nat.pow_le_pow_right two_pos (le_maxList hc))
    calc sumList leafCount cs
        ≤ cs.length * 2 ^ maxList multDepth cs := sumList_le_length_mul hchild
      _ ≤ 2 ^ (cs.length - 1) * 2 ^ maxList multDepth cs :=
          Nat.mul_le_mul_right _ (le_two_pow_pred (by omega))
      _ = 2 ^ (cs.length - 1 + maxList multDepth cs) := (pow_add 2 _ _).symm

/-- **Universal multiplicative-depth lower bound** (`main.tex:307, 422, 435`):
Every valid multi-input partition tree on `n` ciphertexts has multiplicative depth at least
`⌈log₂ n⌉ = Nat.clog 2 n`. -/
theorem clog_le_multDepth {T : PartitionTree} (hT : T.IsValid) :
    Nat.clog 2 T.leafCount ≤ T.multDepth :=
  (Nat.clog_le_iff_le_pow one_lt_two).mpr (leafCount_le_two_pow_multDepth hT)

/-- A binary partition tree never uses multi-rescaling (`m ≥ 3`). -/
theorem not_usesMultiRS_of_isBinary {T : PartitionTree} (h : T.IsBinary) : ¬ T.UsesMultiRS := by
  induction h with
  | leaf => rintro ⟨⟩
  | @node cs hlen _ ih =>
    intro hu
    cases hu with
    | root h3 => omega
    | child hmem hcu => exact ih _ hmem hcu

/-- **Power-of-two rigidity theorem** (`main.tex:483, 943`):
When `n = 2 ^ a`, the **unique** depth-optimal partition tree on `n` inputs is the perfectly
balanced binary tree `balancedBinary a`. -/
theorem depthOptimal_pow_two_eq_balancedBinary :
    ∀ {a : ℕ} {T : PartitionTree}, T.IsDepthOptimal → T.leafCount = 2 ^ a → T = balancedBinary a
  | 0, .leaf, _, _ => rfl
  | 0, .node cs, hopt, hcnt => by
    exfalso
    cases hopt.1 with
    | node hlen hcs =>
      rcases cs with _ | ⟨c1, _ | ⟨c2, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · have h1 := leafCount_pos (hcs c1 (by simp))
        have h2 := leafCount_pos (hcs c2 (by simp))
        simp only [leafCount_node, List.map_cons, List.sum_cons, pow_zero] at hcnt
        omega
  | a + 1, .leaf, _, hcnt => by
    exfalso
    simp only [leafCount_leaf] at hcnt
    have : 2 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_le_pow a 2 two_pos
      omega
    omega
  | a + 1, .node cs, hopt, hcnt => by
    cases hopt.1 with
    | node hge2 hcs =>
      have hdepth : (cs.length - 1) + maxList multDepth cs = a + 1 := by
        have hd := hopt.2
        rw [hcnt, Nat.clog_pow 2 (a + 1) one_lt_two, multDepth_node] at hd
        exact hd
      have hchild_le : ∀ c ∈ cs, c.leafCount ≤ 2 ^ maxList multDepth cs := fun c hc ↦
        le_trans (leafCount_le_two_pow_multDepth (hcs c hc))
          (Nat.pow_le_pow_right two_pos (le_maxList hc))
      have hsum_le : 2 ^ (a + 1) ≤ cs.length * 2 ^ maxList multDepth cs := by
        rw [← hcnt, leafCount_node, ← sumList_eq_map_sum]
        exact sumList_le_length_mul hchild_le
      have hpow_le : 2 ^ (cs.length - 1) ≤ cs.length := by
        have hmul : 2 ^ (cs.length - 1) * 2 ^ maxList multDepth cs ≤
            cs.length * 2 ^ maxList multDepth cs := by
          rw [← pow_add, hdepth]
          exact hsum_le
        exact Nat.le_of_mul_le_mul_right hmul (pow_pos two_pos _)
      have hlen : cs.length = 2 := by
        by_contra hne
        have hge3 : 3 ≤ cs.length := by omega
        have := lt_two_pow_pred hge3
        omega
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩
      · simp at hlen
      · simp at hlen
      · have hD : maxList multDepth [c1, c2] = a := by
          simp only [List.length_cons, List.length_nil] at hdepth
          omega
        have hc1_le : c1.leafCount ≤ 2 ^ a := hD ▸ hchild_le c1 (by simp)
        have hc2_le : c2.leafCount ≤ 2 ^ a := hD ▸ hchild_le c2 (by simp)
        have hsum_eq : c1.leafCount + c2.leafCount = 2 ^ a + 2 ^ a := by
          simp only [leafCount_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, pow_succ] at hcnt
          omega
        have hc1_eq : c1.leafCount = 2 ^ a := by omega
        have hc2_eq : c2.leafCount = 2 ^ a := by omega
        have hc1_v : c1.IsValid := hcs c1 (by simp)
        have hc2_v : c2.IsValid := hcs c2 (by simp)
        have hc1_d_le : c1.multDepth ≤ a := hD ▸ le_maxList (f := multDepth) (by simp)
        have hc2_d_le : c2.multDepth ≤ a := hD ▸ le_maxList (f := multDepth) (by simp)
        have hc1_d_ge : a ≤ c1.multDepth := by
          have := clog_le_multDepth hc1_v
          rw [hc1_eq, Nat.clog_pow 2 a one_lt_two] at this
          exact this
        have hc2_d_ge : a ≤ c2.multDepth := by
          have := clog_le_multDepth hc2_v
          rw [hc2_eq, Nat.clog_pow 2 a one_lt_two] at this
          exact this
        have hc1_opt : c1.IsDepthOptimal :=
          ⟨hc1_v, by rw [hc1_eq, Nat.clog_pow 2 a one_lt_two]; omega⟩
        have hc2_opt : c2.IsDepthOptimal :=
          ⟨hc2_v, by rw [hc2_eq, Nat.clog_pow 2 a one_lt_two]; omega⟩
        rw [balancedBinary, depthOptimal_pow_two_eq_balancedBinary hc1_opt hc1_eq,
          depthOptimal_pow_two_eq_balancedBinary hc2_opt hc2_eq]
      · simp at hlen

/-- **Corollary (impossibility of multi-rescaling for powers of two)** (`main.tex:483, 943`):
When `n = 2 ^ a`, no depth-optimal partition tree can use multi-rescaling (`m ≥ 3`). -/
theorem depthOptimal_pow_two_not_usesMultiRS {a : ℕ} {T : PartitionTree}
    (hopt : T.IsDepthOptimal) (hcnt : T.leafCount = 2 ^ a) : ¬ T.UsesMultiRS := by
  rw [depthOptimal_pow_two_eq_balancedBinary hopt hcnt]
  exact not_usesMultiRS_of_isBinary (isBinary_balancedBinary a)

end PartitionTree

/-- **Existence of a depth-optimal binary tree for every `n ≥ 1`** (`main.tex:307, 422`). -/
theorem exists_depthOptimal_binary :
    ∀ n : ℕ, 0 < n → ∃ T : PartitionTree, T.IsDepthOptimal ∧ T.IsBinary ∧ T.leafCount = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      exact ⟨.leaf, ⟨.leaf, by simp⟩, .leaf, rfl⟩
    · have hge2 : 2 ≤ n := by omega
      let a := n / 2
      let b := n - a
      have ha_pos : 0 < a := by omega
      have hb_pos : 0 < b := by omega
      have ha_lt : a < n := by omega
      have hb_lt : b < n := by omega
      obtain ⟨Ta, hTa_opt, hTa_bin, hTa_cnt⟩ := ih a ha_lt ha_pos
      obtain ⟨Tb, hTb_opt, hTb_bin, hTb_cnt⟩ := ih b hb_lt hb_pos
      have hd_pos : 0 < Nat.clog 2 n :=
        (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by simp; omega)
      have hn_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
      have hpow_split : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        have hsucc : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
        conv_lhs => rw [hsucc, pow_succ, mul_comm]
      have ha_le : a ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
      have hb_le : b ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
      have hca : Nat.clog 2 a ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr ha_le
      have hcb : Nat.clog 2 b ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr hb_le
      have hvalid : (PartitionTree.node [Ta, Tb]).IsValid := .node (by simp) fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hTa_opt.1
        · exact hTb_opt.1
      have hbin : (PartitionTree.node [Ta, Tb]).IsBinary := .node rfl fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hTa_bin
        · exact hTb_bin
      have hcnt : (PartitionTree.node [Ta, Tb]).leafCount = n := by
        simp only [PartitionTree.leafCount_node, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, hTa_cnt, hTb_cnt]
        omega
      have hge : Nat.clog 2 n ≤ (PartitionTree.node [Ta, Tb]).multDepth := by
        rw [← hcnt]
        exact PartitionTree.clog_le_multDepth hvalid
      have hle : (PartitionTree.node [Ta, Tb]).multDepth ≤ Nat.clog 2 n := by
        simp only [PartitionTree.multDepth_node, List.length_cons, List.length_nil,
          PartitionTree.maxList, Nat.max_zero, hTa_opt.2, hTb_opt.2, hTa_cnt, hTb_cnt]
        omega
      exact ⟨.node [Ta, Tb], ⟨hvalid, by rw [hcnt]; omega⟩, hbin, hcnt⟩

/-- **Section 5.3 root-partition optimality criterion** (`main.tex:435-436`):
A top-level partition `ns = (n₁, …, n_m)` of `n` (with `m ≥ 2` positive parts summing to `n`)
extends to a depth-optimal partition tree of multiplicative depth `⌈log₂ n⌉` **if and only if**
every group satisfies `⌈log₂ n_i⌉ + (m - 1) ≤ ⌈log₂ n⌉`. -/
theorem depthOptimal_root_iff {ns : List ℕ} (hlen : 2 ≤ ns.length) (hpos : ∀ k ∈ ns, 0 < k) :
    (∃ cs : List PartitionTree,
        cs.map PartitionTree.leafCount = ns ∧ (PartitionTree.node cs).IsDepthOptimal) ↔
      ∀ k ∈ ns, Nat.clog 2 k + (ns.length - 1) ≤ Nat.clog 2 ns.sum := by
  constructor
  · rintro ⟨cs, hmap, hopt⟩ k hk
    cases hopt.1 with
    | node _ hcs =>
      have hmem : ∃ c ∈ cs, c.leafCount = k := List.mem_map.mp (hmap ▸ hk)
      obtain ⟨c, hc, rfl⟩ := hmem
      have hclen : cs.length = ns.length := by rw [← hmap, List.length_map]
      have hsum : (PartitionTree.node cs).leafCount = ns.sum := by
        rw [PartitionTree.leafCount_node, hmap]
      have hc_le : Nat.clog 2 c.leafCount ≤ c.multDepth :=
        PartitionTree.clog_le_multDepth (hcs c hc)
      have hmax : c.multDepth ≤ PartitionTree.maxList PartitionTree.multDepth cs :=
        PartitionTree.le_maxList hc
      have hdepth := hopt.2
      rw [PartitionTree.multDepth_node, hclen, hsum] at hdepth
      omega
  · intro hbudget
    have hbuild : ∀ l : List ℕ, (∀ k ∈ l, 0 < k) →
        ∃ cs : List PartitionTree, cs.map PartitionTree.leafCount = l ∧
          ∀ c ∈ cs, c.IsDepthOptimal := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons k ks ih =>
        obtain ⟨Tk, hTk_opt, _, hTk_cnt⟩ :=
          exists_depthOptimal_binary k (hl k (List.mem_cons_self ..))
        obtain ⟨cs, hcs_map, hcs_opt⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem k hx)
        refine ⟨Tk :: cs, by simp [hTk_cnt, hcs_map], fun c hc ↦ ?_⟩
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · exact hTk_opt
        · exact hcs_opt c hmem
    obtain ⟨cs, hmap, hcs_opt⟩ := hbuild ns hpos
    have hclen : cs.length = ns.length := by rw [← hmap, List.length_map]
    have hsum : (PartitionTree.node cs).leafCount = ns.sum := by
      rw [PartitionTree.leafCount_node, hmap]
    have hvalid : (PartitionTree.node cs).IsValid :=
      .node (hclen ▸ hlen) fun c hc ↦ (hcs_opt c hc).1
    refine ⟨cs, hmap, hvalid, ?_⟩
    have hge : Nat.clog 2 ns.sum ≤ (PartitionTree.node cs).multDepth := by
      rw [← hsum]
      exact PartitionTree.clog_le_multDepth hvalid
    have hmax_le : PartitionTree.maxList PartitionTree.multDepth cs ≤
        Nat.clog 2 ns.sum - (ns.length - 1) := by
      refine PartitionTree.maxList_le fun c hc ↦ ?_
      have hkc : c.leafCount ∈ ns := hmap ▸ List.mem_map_of_mem hc
      have hb := hbudget c.leafCount hkc
      rw [(hcs_opt c hc).2]
      omega
    have hle : (PartitionTree.node cs).multDepth ≤ Nat.clog 2 ns.sum := by
      rw [PartitionTree.multDepth_node, hclen]
      have hnonempty : ∃ k, k ∈ ns := by
        rcases ns with _ | ⟨k, _⟩
        · simp at hlen
        · exact ⟨k, List.mem_cons_self ..⟩
      obtain ⟨k0, hk0⟩ := hnonempty
      have hb0 := hbudget k0 hk0
      omega
    rw [hsum]
    omega

/-- **Complete characterization of when multi-rescaling is feasible at optimal depth**
(`main.tex:483, 943`):
For `n ≥ 1`, there exists a depth-optimal partition tree on `n` inputs that uses multi-rescaling
(`m ≥ 3` at some node) **if and only if** `n` is not a power of two. -/
theorem exists_depthOptimal_usesMultiRS_iff {n : ℕ} (hn : 0 < n) :
    (∃ T : PartitionTree, T.IsDepthOptimal ∧ T.leafCount = n ∧ T.UsesMultiRS) ↔
      ¬ ∃ a : ℕ, n = 2 ^ a := by
  constructor
  · rintro ⟨T, hopt, hcnt, hmulti⟩ ⟨a, rfl⟩
    exact PartitionTree.depthOptimal_pow_two_not_usesMultiRS hopt hcnt hmulti
  · intro hnotpow
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hne1 : n ≠ 1 := fun h ↦ hnotpow ⟨0, by simpa using h⟩
      have hne2 : n ≠ 2 := fun h ↦ hnotpow ⟨1, by simpa using h⟩
      have hge3 : 3 ≤ n := by omega
      let a := Nat.clog 2 n
      have ha_ge2 : 2 ≤ a := by
        have hlt : 1 < a := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
        omega
      have hn_le : n ≤ 2 ^ a := Nat.le_pow_clog one_lt_two n
      have hn_lt : n < 2 ^ a := lt_of_le_of_ne hn_le fun h ↦ hnotpow ⟨a, h⟩
      have hn_gt : 2 ^ (a - 1) < n := by
        have hlt : a - 1 < Nat.clog 2 n := by omega
        exact (Nat.lt_clog_iff_pow_lt one_lt_two).mp hlt
      let B := 2 ^ (a - 2)
      have hB_pos : 0 < B := pow_pos two_pos (a - 2)
      have h2B : 2 * B = 2 ^ (a - 1) := by
        have hsucc : a - 1 = (a - 2) + 1 := by omega
        rw [hsucc, pow_succ, mul_comm]
      have h4B : 4 * B = 2 ^ a := by
        have hsucc : a = (a - 1) + 1 := by omega
        rw [hsucc, pow_succ, mul_comm, ← h2B]
        ring
      by_cases hcase : n ≤ 3 * B
      · let k1 := min B (n - 2)
        let k2 := min B (n - 1 - k1)
        let k3 := n - k1 - k2
        have hk1_pos : 0 < k1 := by omega
        have hk2_pos : 0 < k2 := by omega
        have hk3_pos : 0 < k3 := by omega
        have hk1_le : k1 ≤ B := min_le_left _ _
        have hk2_le : k2 ≤ B := min_le_left _ _
        have hk3_le : k3 ≤ B := by omega
        have hsum : [k1, k2, k3].sum = n := by simp [k1, k2, k3]
        have hbudget : ∀ k ∈ [k1, k2, k3], Nat.clog 2 k + ([k1, k2, k3].length - 1) ≤
            Nat.clog 2 [k1, k2, k3].sum := by
          intro k hk
          rw [hsum]
          simp only [List.length_cons, List.length_nil]
          have hkle : k ≤ B := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl <;> assumption
          have hck : Nat.clog 2 k ≤ a - 2 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hkle
          change Nat.clog 2 k + 2 ≤ a
          omega
        have hpos3 : ∀ k ∈ [k1, k2, k3], 0 < k := by
          intro k hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl <;> assumption
        obtain ⟨cs, hmap, hopt⟩ := (depthOptimal_root_iff (by simp) hpos3).mpr hbudget
        refine ⟨.node cs, hopt, ?_, .root ?_⟩
        · rw [PartitionTree.leafCount_node, hmap, hsum]
        · have : cs.length = 3 := by
            rw [← List.length_map (f := PartitionTree.leafCount), hmap]
            rfl
          omega
      · let r := n - 2 ^ (a - 1)
        have hr_pos : 0 < r := by omega
        have hr_lt : r < n := by omega
        have hr_gt : B < r := by omega
        have hr_lt2 : r < 2 ^ (a - 1) := by omega
        have hr_notpow : ¬ ∃ b : ℕ, r = 2 ^ b := by
          rintro ⟨b, hb⟩
          have hle1 : a - 2 < b := by
            by_contra h
            have hpow := Nat.pow_le_pow_right two_pos (show b ≤ a - 2 by omega)
            omega
          have hle2 : b < a - 1 := by
            by_contra h
            have hpow := Nat.pow_le_pow_right two_pos (show a - 1 ≤ b by omega)
            omega
          omega
        obtain ⟨Tr, hTr_opt, hTr_cnt, hTr_multi⟩ := ih r hr_lt hr_pos hr_notpow
        have hr_clog : Nat.clog 2 r = a - 1 := by
          have h1 : Nat.clog 2 r ≤ a - 1 :=
            (Nat.clog_le_iff_le_pow one_lt_two).mpr (le_of_lt hr_lt2)
          have h2 : a - 2 < Nat.clog 2 r :=
            (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hr_gt
          omega
        let T := PartitionTree.node [PartitionTree.balancedBinary (a - 1), Tr]
        have hT_cnt : T.leafCount = n := by
          simp only [T, PartitionTree.leafCount_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, PartitionTree.leafCount_balancedBinary, hTr_cnt]
          omega
        have hT_valid : T.IsValid := .node (by simp) fun c hc ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact PartitionTree.isValid_balancedBinary (a - 1)
          · exact hTr_opt.1
        have hT_depth : T.multDepth = a := by
          simp only [T, PartitionTree.multDepth_node, List.length_cons, List.length_nil,
            PartitionTree.maxList, Nat.max_zero, PartitionTree.multDepth_balancedBinary,
            hTr_opt.2, hTr_cnt, hr_clog, max_self]
          omega
        exact ⟨T, ⟨hT_valid, by rw [hT_cnt]; exact hT_depth⟩, hT_cnt,
          .child (by simp) hTr_multi⟩

/-! ### Rescaling-Unit & Level-Aligned `(I)NTT` Cost Models (`main.tex:449-479`) -/

namespace PartitionTree

mutual
/-- Number of rescaling units required inside a non-root subtree `T` (including `T.leafCount + 1`
units on the output edge of `T` when `T` is an internal node, and `0` for a single input leaf,
matching `fig: tree structure for 17-PM` and `tab: partitioning example`, `main.tex:449-479`). -/
def subtreeRsUnits : PartitionTree → ℕ
  | .leaf => 0
  | .node cs => (leafCount (.node cs) + 1) + sumSubtreeRsUnits cs

/-- Sum of `subtreeRsUnits` over a list of child subtrees. -/
def sumSubtreeRsUnits : List PartitionTree → ℕ
  | [] => 0
  | t :: ts => subtreeRsUnits t + sumSubtreeRsUnits ts
end

/-- Pre-root rescaling units of a full multiplication tree (sum over the root's children). -/
def preRootRsUnits : PartitionTree → ℕ
  | .leaf => 0
  | .node cs => sumSubtreeRsUnits cs

/-- Total rescaling units including the `2` post-relinearization rescaling units at the root
(`main.tex:449-452, 467-476`). -/
def totalRsUnits : PartitionTree → ℕ
  | .leaf => 0
  | .node cs => preRootRsUnits (.node cs) + 2

mutual
/-- Level-aligned `(I)NTT` count for a non-root subtree whose output is aligned to modulus level
`Lout` (assuming each `(m - 1)`-RS unit uses Algorithm 1 with `Lin = Lout + (m - 1)` `(I)NTT`s
per polynomial). -/
def subtreeLevelINtt (Lout : ℕ) : PartitionTree → ℕ
  | .leaf => 0
  | .node cs =>
    let Lin := Lout + (cs.length - 1)
    (leafCount (.node cs) + 1) * Lin + sumSubtreeLevelINtt Lin cs

/-- Sum of `subtreeLevelINtt` over a list of child subtrees aligned to `Lin`. -/
def sumSubtreeLevelINtt (Lin : ℕ) : List PartitionTree → ℕ
  | [] => 0
  | t :: ts => subtreeLevelINtt Lin t + sumSubtreeLevelINtt Lin ts
end

/-- Pre-root level-aligned `(I)NTT` count of a full multiplication tree starting at level `L`. -/
def preRootLevelINtt (L : ℕ) : PartitionTree → ℕ
  | .leaf => 0
  | .node cs =>
    let D := multDepth (.node cs)
    let LrootIn := L - (D - (cs.length - 1))
    sumSubtreeLevelINtt LrootIn cs

/-- Post-relinearization root `(I)NTT` count (`2 * LrootIn`) for a tree starting at level `L`. -/
def rootLevelINtt (L : ℕ) : PartitionTree → ℕ
  | .leaf => 0
  | .node cs =>
    let D := multDepth (.node cs)
    let LrootIn := L - (D - (cs.length - 1))
    2 * LrootIn

end PartitionTree

/-! ### Verified Concrete Trees: 6-Input, 17-Input, and Table 2 (`n = 3..12`) -/

/-- Shorthand for an `m`-ary flat multiplication node on `m` single ciphertext leaves. -/
def flatNode (m : ℕ) : PartitionTree :=
  .node (List.replicate m .leaf)

/-- 6-input partition `(2, 2, 2)` (`fig: 6-CT mult`(a), `main.tex:433-435`): achieves optimal
depth `⌈log₂ 6⌉ = 3`. -/
def tree6_222 : PartitionTree :=
  .node [flatNode 2, flatNode 2, flatNode 2]

/-- 6-input partition `(5, 1) | (3, 2)` (`fig: 6-CT mult`(b), `main.tex:433-435`): has suboptimal
depth `4 > ⌈log₂ 6⌉ = 3`. -/
def tree6_51_32 : PartitionTree :=
  .node [.node [flatNode 3, flatNode 2], .leaf]

/-- Verification of the two 6-input examples in `fig: 6-CT mult` (`main.tex:433-435`). -/
theorem example6_comparison :
    tree6_222.leafCount = 6 ∧ tree6_222.multDepth = 3 ∧ tree6_222.IsDepthOptimal ∧
    tree6_51_32.leafCount = 6 ∧ tree6_51_32.multDepth = 4 ∧ ¬ tree6_51_32.IsDepthOptimal := by
  have hclog6 : Nat.clog 2 6 = 3 := by decide
  have hl1 : tree6_222.leafCount = 6 := by decide
  have hd1 : tree6_222.multDepth = 3 := by decide
  have hl2 : tree6_51_32.leafCount = 6 := by decide
  have hd2 : tree6_51_32.multDepth = 4 := by decide
  refine ⟨hl1, hd1, ⟨?_, by rw [hl1, hd1, hclog6]⟩, hl2, hd2, fun h ↦ ?_⟩
  · refine .node (by decide) fun c hc ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      exact .node (by decide) fun x hx ↦ by
        simp only [List.replicate, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact .leaf
  · have h2 := h.2
    rw [hl2, hd2, hclog6] at h2
    omega

/-- 17-input conventional binary tree `(16, 1)` (`fig: tree structure for 17-PM`(a),
`main.tex:449-450`). -/
def tree17_binary : PartitionTree :=
  .node [PartitionTree.balancedBinary 4, .leaf]

/-- 17-input proposed optimized tree `(9, 8) | (3, 3, 3), (4, 4)`
(`fig: tree structure for 17-PM`(b), `main.tex:451-452`). -/
def tree17_proposed : PartitionTree :=
  .node [.node [flatNode 3, flatNode 3, flatNode 3], .node [flatNode 4, flatNode 4]]

/-- **Verification of the 17-input tree comparison** (`fig: tree structure for 17-PM`,
`main.tex:449-452`):
* Binary tree `(16, 1)`: depth `5 = ⌈log₂ 17⌉`, `62` lower-layer + `17` top-edge `= 79` pre-root
  RS units (`81` total).
* Proposed multi-RS tree `(9, 8) | (3, 3, 3), (4, 4)`: depth `5 = ⌈log₂ 17⌉`, `22 + 19 = 41`
  pre-root RS units (`43` total, reducing total RS units from `81` to `43`). -/
theorem example17_rsUnits_comparison :
    tree17_binary.leafCount = 17 ∧ tree17_binary.multDepth = 5 ∧
      PartitionTree.preRootRsUnits (PartitionTree.balancedBinary 4) = 62 ∧
      tree17_binary.preRootRsUnits = 79 ∧ tree17_binary.totalRsUnits = 81 ∧
    tree17_proposed.leafCount = 17 ∧ tree17_proposed.multDepth = 5 ∧
      tree17_proposed.preRootRsUnits = 41 ∧ tree17_proposed.totalRsUnits = 43 := by
  decide

/-! ### Table 2 (`tab: partitioning example`, `n = 3..12`, `main.tex:467-476`) -/

/-- Binary-tree partitions in Table 2 (`tab: partitioning example`) for `n = 3, …, 12`. -/
def table2Binary : Fin 10 → PartitionTree
  | 0 => .node [flatNode 2, .leaf]
  | 1 => PartitionTree.balancedBinary 2
  | 2 => .node [PartitionTree.balancedBinary 2, .leaf]
  | 3 => .node [PartitionTree.balancedBinary 2, flatNode 2]
  | 4 => .node [PartitionTree.balancedBinary 2, .node [flatNode 2, .leaf]]
  | 5 => PartitionTree.balancedBinary 3
  | 6 => .node [PartitionTree.balancedBinary 3, .leaf]
  | 7 => .node [PartitionTree.balancedBinary 3, flatNode 2]
  | 8 => .node [PartitionTree.balancedBinary 3, .node [flatNode 2, .leaf]]
  | 9 => .node [PartitionTree.balancedBinary 3, PartitionTree.balancedBinary 2]

/-- Proposed optimized partitions in Table 2 (`tab: partitioning example`) for `n = 3, …, 12`. -/
def table2Proposed : Fin 10 → PartitionTree
  | 0 => flatNode 3
  | 1 => PartitionTree.balancedBinary 2
  | 2 => .node [flatNode 2, flatNode 2, .leaf]
  | 3 => .node [flatNode 3, flatNode 3]
  | 4 => .node [PartitionTree.balancedBinary 2, flatNode 3]
  | 5 => PartitionTree.balancedBinary 3
  | 6 => .node [flatNode 3, flatNode 3, flatNode 3]
  | 7 => .node [flatNode 3, flatNode 3, PartitionTree.balancedBinary 2]
  | 8 => .node [PartitionTree.balancedBinary 2, PartitionTree.balancedBinary 2, flatNode 3]
  | 9 => .node [.node [flatNode 3, flatNode 3], .node [flatNode 3, flatNode 3]]

/-- **Table 2 verification (`n = 3..12`)**: leaf counts, optimal multiplicative depths
`⌈log₂ n⌉`, and exact pre-root rescaling-unit counts for all 10 rows of Table 2
(`tab: partitioning example`, `main.tex:467-476`). -/
theorem table2_rsUnits_summary :
    (∀ i : Fin 10, (table2Binary i).leafCount = i.1 + 3 ∧
      (table2Binary i).multDepth = Nat.clog 2 (i.1 + 3) ∧
      (table2Proposed i).leafCount = i.1 + 3 ∧
      (table2Proposed i).multDepth = Nat.clog 2 (i.1 + 3)) ∧
    ((List.finRange 10).map fun i ↦ (table2Binary i).preRootRsUnits) =
      [3, 6, 11, 14, 18, 22, 31, 34, 38, 42] ∧
    ((List.finRange 10).map fun i ↦ (table2Proposed i).preRootRsUnits) =
      [0, 6, 6, 8, 15, 22, 12, 19, 26, 30] := by
  decide

/-- **Table 2 exact level-aligned `(I)NTT` counts (`L ≥ 4`)** (`tab: partitioning example`,
`main.tex:467-476`):
Computes the exact `(preRootLevelINtt L, rootLevelINtt L)` pair for all 10 rows (both binary
and proposed). Sixteen of the twenty entries match the parenthetical expressions printed in
Table 2 verbatim; the four remaining rows (`n = 3` binary, `n = 10` binary, `n = 11` proposed,
and `n = 12` proposed) exhibit small arithmetic discrepancies in Table 2's printed `(I)NTT`
column, documented in `README.md` under `## Formalization Notes`. -/
theorem table2_levelAligned_intt_exact {L : ℕ} (hL : 4 ≤ L) :
    ((table2Proposed 0).preRootLevelINtt L = 0 ∧ (table2Proposed 0).rootLevelINtt L = 2 * L) ∧
    ((table2Binary 1).preRootLevelINtt L = 6 * L ∧
      (table2Binary 1).rootLevelINtt L = 2 * (L - 1)) ∧
    ((table2Proposed 1).preRootLevelINtt L = 6 * L ∧
      (table2Proposed 1).rootLevelINtt L = 2 * (L - 1)) ∧
    ((table2Binary 2).preRootLevelINtt L = 11 * L - 5 ∧
      (table2Binary 2).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Proposed 2).preRootLevelINtt L = 6 * L ∧
      (table2Proposed 2).rootLevelINtt L = 2 * (L - 1)) ∧
    ((table2Binary 3).preRootLevelINtt L = 14 * L - 8 ∧
      (table2Binary 3).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Proposed 3).preRootLevelINtt L = 8 * L ∧
      (table2Proposed 3).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Binary 4).preRootLevelINtt L = 18 * L - 9 ∧
      (table2Binary 4).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Proposed 4).preRootLevelINtt L = 15 * L - 5 ∧
      (table2Proposed 4).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Binary 5).preRootLevelINtt L = 22 * L - 10 ∧
      (table2Binary 5).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Proposed 5).preRootLevelINtt L = 22 * L - 10 ∧
      (table2Proposed 5).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Binary 6).preRootLevelINtt L = 31 * L - 28 ∧
      (table2Binary 6).rootLevelINtt L = 2 * (L - 3)) ∧
    ((table2Proposed 6).preRootLevelINtt L = 12 * L ∧
      (table2Proposed 6).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Proposed 7).preRootLevelINtt L = 19 * L - 5 ∧
      (table2Proposed 7).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Binary 8).preRootLevelINtt L = 38 * L - 39 ∧
      (table2Binary 8).rootLevelINtt L = 2 * (L - 3)) ∧
    ((table2Binary 9).preRootLevelINtt L = 42 * L - 44 ∧
      (table2Binary 9).rootLevelINtt L = 2 * (L - 3)) ∧
    ((table2Binary 0).preRootLevelINtt L = 3 * L ∧
      (table2Binary 0).rootLevelINtt L = 2 * (L - 1)) ∧
    ((table2Binary 7).preRootLevelINtt L = 34 * L - 34 ∧
      (table2Binary 7).rootLevelINtt L = 2 * (L - 3)) ∧
    ((table2Proposed 8).preRootLevelINtt L = 26 * L - 10 ∧
      (table2Proposed 8).rootLevelINtt L = 2 * (L - 2)) ∧
    ((table2Proposed 9).preRootLevelINtt L = 30 * L - 28 ∧
      (table2Proposed 9).rootLevelINtt L = 2 * (L - 3)) := by
  have hf2 : flatNode 2 = .node [.leaf, .leaf] := rfl
  have hf3 : flatNode 3 = .node [.leaf, .leaf, .leaf] := rfl
  have hb2 : PartitionTree.balancedBinary 2 =
      .node [.node [.leaf, .leaf], .node [.leaf, .leaf]] := rfl
  have hb3 : PartitionTree.balancedBinary 3 =
      .node [.node [.node [.leaf, .leaf], .node [.leaf, .leaf]],
        .node [.node [.leaf, .leaf], .node [.leaf, .leaf]]] := rfl
  simp only [table2Binary, table2Proposed, hf2, hf3, hb2, hb3,
    PartitionTree.preRootLevelINtt, PartitionTree.rootLevelINtt, PartitionTree.subtreeLevelINtt,
    PartitionTree.sumSubtreeLevelINtt, PartitionTree.multDepth_node,
    PartitionTree.multDepth_leaf, PartitionTree.maxList, PartitionTree.leafCount_node,
    PartitionTree.leafCount_leaf, List.length_cons, List.length_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.max_zero,
    max_self, add_zero, zero_add, true_and, and_true]
  omega

/-- Concrete discrepancy theorem for the four Table 2 parenthetical `(I)NTT` entries at
`L = 24` (`tab: partitioning example`, `main.tex:467, 474-476`). -/
theorem table2_intt_column_discrepancy_at_24 :
    (table2Binary 0).rootLevelINtt 24 ≠ 2 * 24 ∧
    (table2Binary 7).preRootLevelINtt 24 ≠ 34 * 24 - 32 ∧
    (table2Proposed 8).preRootLevelINtt 24 ≠ 26 * 24 - 14 ∧
    ((table2Proposed 9).preRootLevelINtt 24 ≠ 30 * 24 - 24 ∧
      (table2Proposed 9).rootLevelINtt 24 ≠ 2 * (24 - 2)) := by
  decide

/-! ### Section 6.2 Table 4 Three-Input Complexity Comparison (`tab: improved 3-ct mult`) -/

/-- Exact operation-count and latency profile for a 3-input ciphertext multiplier
(`tab: improved 3-ct mult`, `main.tex:630-687`). -/
@[ext]
structure ThreeInputCost where
  /-- Number of NTT units in relinearization. -/
  relinNtt : ℕ
  /-- Number of NTT units in rescaling. -/
  rsNtt : ℕ
  /-- Number of INTT units in relinearization. -/
  relinIntt : ℕ
  /-- Number of INTT units in rescaling. -/
  rsIntt : ℕ
  /-- Number of modular multipliers across PM, relinearization, and rescaling. -/
  totalModMult : ℕ
  /-- Total clock-cycle latency. -/
  totalLatency : ℕ

/-- Total `(I)NTT` units in relinearization. -/
def ThreeInputCost.relinINtt (c : ThreeInputCost) : ℕ :=
  c.relinNtt + c.relinIntt

/-- Total `(I)NTT` units in rescaling. -/
def ThreeInputCost.rsINtt (c : ThreeInputCost) : ℕ :=
  c.rsNtt + c.rsIntt

/-- Total `(I)NTT` units across the entire 3-input multiplier. -/
def ThreeInputCost.totalINtt (c : ThreeInputCost) : ℕ :=
  c.relinINtt + c.rsINtt

/-- Prior 3-input ciphertext multiplier complexity from Table 4 (`[3-ct_mult]`,
`main.tex:639-661`), parameterized by `L` factors of `Q`, `K` factors of `P`, and ring dimension
`N = 2 ^ logN` (for `L ≥ 2`, `logN ≥ 1`). -/
def priorThreeInputCost (L K logN : ℕ) : ThreeInputCost where
  relinNtt := 2 * L + 2 * K
  rsNtt := 4 * L - 6
  relinIntt := 4 * L + 2 * K
  rsIntt := 4
  totalModMult := 16 * L + (12 * L + 8 * K) + (8 * L - 12)
  totalLatency := 8 + (2 * 2 ^ logN + 22 + 20 * logN) + (2 * 2 ^ logN + 8 + 20 * logN)

/-- Proposed Section 4 improved 3-input ciphertext multiplier complexity from Table 4
(`main.tex:639-676`), parameterized by `L`, `K`, and `N = 2 ^ logN` (for `L ≥ 2`, `logN ≥ 1`). -/
def improvedThreeInputCost (L K logN : ℕ) : ThreeInputCost where
  relinNtt := 2 * K
  rsNtt := 2 * L - 4
  relinIntt := 4 * L + 2 * K
  rsIntt := 0
  totalModMult := 16 * L + (8 * L + 8 * K) + (8 * L - 12)
  totalLatency :=
    8 + (3 * 2 ^ (logN - 1) + 18 + 15 * logN) + (2 ^ (logN - 1) + 8 + 5 * logN)

/-- **Table 4 and Section 6.2 exact complexity savings theorem** (`tab: improved 3-ct mult`,
`main.tex:630-687, 708`):
For all `L ≥ 2`, `K ≥ 0`, and `N = 2 ^ logN` (`logN ≥ 1`):
1. Relinearization `(I)NTT`s are reduced by `2 * L`.
2. Rescaling `(I)NTT`s are reduced by `2 * L + 2`.
3. Total `(I)NTT`s are reduced by `4 * L + 2` (equaling `98` at `L = 24`, `main.tex:708`).
4. Total modular multiplications are reduced by `4 * L` (from `36L + 8K - 12` to `32L + 8K - 12`).
5. Total clock-cycle latency drops from `4N + 38 + 40 log₂ N` to `2N + 34 + 20 log₂ N`,
   saving `2N + 4 + 20 log₂ N` clock cycles. -/
theorem improvedThreeInput_savings {L K logN : ℕ} (hL : 2 ≤ L) (hlogN : 1 ≤ logN) :
    let pri := priorThreeInputCost L K logN
    let imp := improvedThreeInputCost L K logN
    pri.relinINtt - imp.relinINtt = 2 * L ∧
    pri.rsINtt - imp.rsINtt = 2 * L + 2 ∧
    pri.totalINtt - imp.totalINtt = 4 * L + 2 ∧
    pri.totalModMult = 36 * L + 8 * K - 12 ∧
    imp.totalModMult = 32 * L + 8 * K - 12 ∧
    pri.totalModMult - imp.totalModMult = 4 * L ∧
    pri.totalLatency = 4 * 2 ^ logN + 38 + 40 * logN ∧
    imp.totalLatency = 2 * 2 ^ logN + 34 + 20 * logN ∧
    pri.totalLatency - imp.totalLatency = 2 * 2 ^ logN + 4 + 20 * logN := by
  have hpow : 2 ^ logN = 2 * 2 ^ (logN - 1) := by
    have hsucc : logN = (logN - 1) + 1 := by omega
    conv_lhs => rw [hsucc, pow_succ, mul_comm]
  simp only [priorThreeInputCost, improvedThreeInputCost, ThreeInputCost.totalINtt,
    ThreeInputCost.relinINtt, ThreeInputCost.rsINtt]
  omega

/-- Verification at the paper's benchmark parameters `L = K = 24`, `N = 2 ^ 16` (`main.tex:708`):
exact reduction of `98` `(I)NTT` units. -/
theorem improvedThreeInput_benchmark_24 :
    (priorThreeInputCost 24 24 16).totalINtt -
      (improvedThreeInputCost 24 24 16).totalINtt = 98 := by
  decide

end Papers.arxiv_2601_15401

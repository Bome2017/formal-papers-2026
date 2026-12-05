module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell A. Brown, "A Comparison of Two
   Dynamic k-d Trees", arXiv:2607.22764, https://arxiv.org/abs/2607.22764. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22764.LogKdTree

import Mathlib.Tactic.Linarith

/-!
# Insertion Algorithms for a Logarithmic k-d Tree

This module formalizes Sections 2.1 and 2.4 of Russell A. Brown,
*A Comparison of Two Dynamic k-d Trees* (`arXiv:2607.22764`):

1. **Unimproved insertion** (`main.tex:135-155`, Equations 1–2): scans from `T_0` for the first
   empty static tree `T_i`, harvests all tuples from `T_0, ..., T_{i-1}` together with the newly
   inserted tuple (total size `s + 1` where `s = ∑_{j=0}^{i-1} |T_j|`), and builds a new balanced
   static `k`-d tree.
2. **Formalization note on the target-index test** (`main.tex:151-154`): Equation (2) defines
   `s = ∑_{j=0}^{i-1} |T_j|` excluding the newly inserted node, and the prose states that if
   `s ≤ 2^(i - 1)` the new tree is assigned to `T_{i - 1}` and otherwise to `T_i`. When `i = 0`,
   `T_{i - 1}` does not exist; and for every `i ≥ 1`, whenever `s = 2^(i - 1)`, assigning the new
   tree of size `s + 1 = 2^(i - 1) + 1` to `T_{i - 1}` violates Equation (1)
   (`|T_{i - 1}| ≤ 2^(i - 1)`). We prove public counterexample theorems for the literal test and
   prove full invariant preservation for the sharp repair testing `s + 1 ≤ 2^(i - 1)`
   (with `i = 0 ↦ 0`).
3. **Improved insertion** (`main.tex:205-218`, Equation 8): scans from `T_0` for the first
   non-full tree satisfying `2^(i - 2) < |T_i| < 2^i`, inserts and rebalances in place, and falls
   back to unimproved insertion (which becomes an exact binary-counter increment) when all
   nonempty trees are full.

## Main definitions

- `literalInsertTarget`, `insertTarget`: literal and repaired target-slot selection rules.
- `LogKdTree.insertUnimproved`: unimproved logarithmic insertion (`main.tex:147-155`).
- `LogKdTree.insertImproved`: improved logarithmic insertion (`main.tex:210-217`).

## Main results

- `literalInsertTarget_violates_sizeBound_all`, `literalInsert_violates_sizeBound_concrete`:
  compiling counterexamples for the literal `s ≤ 2^(i - 1)` rule.
- `insertTarget_halfFull`, `LogKdTree.valid_insertUnimproved`: full invariant preservation and
  post-rebuild half-fullness for repaired unimproved insertion.
- `LogKdTree.valid_insertImproved`, `LogKdTree.fallback_is_binary_increment`: full invariant
  preservation and exact binary-counter fallback characterization for improved insertion.
-/

public section

namespace Papers.arxiv_2607_22764

open Cslib.DataStructure

section TargetSelection

/-- The literal target-slot test written in `main.tex:154` applied to `s = ∑_{j=0}^{i-1} |T_j|`
from Equation (2) (`main.tex:151`): assigns to `i - 1` when `s ≤ 2^(i - 1)` and to `i`
otherwise. -/
def literalInsertTarget (i s : ℕ) : ℕ :=
  if s ≤ 2 ^ (i - 1) then i - 1 else i

/-- Repaired target-slot selection rule: when `i = 0` (`T_0` is empty), assign to `T_0`;
for `i ≥ 1`, compare the total rebuilt size `s + 1` (including the newly inserted tuple) against
`2^(i - 1)`, assigning to `T_{i - 1}` iff `s + 1 ≤ 2^(i - 1)` and to `T_i` otherwise. -/
def insertTarget (i s : ℕ) : ℕ :=
  if i = 0 then 0 else if s + 1 ≤ 2 ^ (i - 1) then i - 1 else i

@[simp]
theorem insertTarget_zero (s : ℕ) : insertTarget 0 s = 0 := by
  simp [insertTarget]

theorem insertTarget_of_le {i s : ℕ} (hi : i ≠ 0) (hle : s + 1 ≤ 2 ^ (i - 1)) :
    insertTarget i s = i - 1 := by
  simp [insertTarget, hi, hle]

theorem insertTarget_of_gt {i s : ℕ} (hi : i ≠ 0) (hgt : ¬ s + 1 ≤ 2 ^ (i - 1)) :
    insertTarget i s = i := by
  simp [insertTarget, hi, hgt]

/-- Witness tree-size sequence for the literal-rule counterexample at any first empty index `i ≥ 1`:
`|T_0| = 1`, `|T_j| = 2^(j - 1)` for `1 ≤ j < i`, and `|T_j| = 0` for `j ≥ i`. -/
def counterexampleSizes (i j : ℕ) : ℕ :=
  if j = 0 then 1 else if j < i then 2 ^ (j - 1) else 0

theorem counterexampleSizes_sizeBound (i j : ℕ) :
    SizeBound j (counterexampleSizes i j) := by
  unfold counterexampleSizes
  split_ifs with h0 hlt
  · subst h0; rw [sizeBound_iff]; right; norm_num
  · rw [sizeBound_iff]; right
    have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
      cases j with
      | zero => exact absurd rfl h0
      | succ m => simp [pow_succ, mul_comm]
    have hpos : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _
    omega
  · exact sizeBound_zero j

theorem counterexampleSizes_pos {i j : ℕ} (hj : j < i) :
    0 < counterexampleSizes i j := by
  unfold counterexampleSizes
  split_ifs with h0
  · decide
  · exact Nat.two_pow_pos _

theorem counterexampleSizes_sum {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Finset.range i, counterexampleSizes i j = 2 ^ (i - 1) := by
  induction i with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [counterexampleSizes]
    | succ n =>
      rw [Finset.sum_range_succ]
      have hsub : ∑ j ∈ Finset.range (n + 1), counterexampleSizes (n + 2) j =
          ∑ j ∈ Finset.range (n + 1), counterexampleSizes (n + 1) j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        unfold counterexampleSizes
        split_ifs <;> omega
      rw [hsub, ih (by omega)]
      have hlast : counterexampleSizes (n + 2) (n + 1) = 2 ^ n := by
        simp [counterexampleSizes]
      rw [hlast]
      simp [pow_succ, mul_two]

/-- Public counterexample to the literal `s ≤ 2^(i - 1)` assignment rule (`main.tex:151-154`):
for every first empty index `i ≥ 1`, there exists a size sequence satisfying Equation (1) with
all `T_0, ..., T_{i-1}` nonempty and `T_i` empty whose Equation (2) sum `s = ∑_{j<i} |T_j|`
causes `literalInsertTarget i s` to place the new tree of size `s + 1` in `T_{i - 1}`,
violating Equation (1) (`|T_{i - 1}| ≤ 2^(i - 1)`). -/
theorem literalInsertTarget_violates_sizeBound_all {i : ℕ} (hi : 1 ≤ i) :
    (∀ j, SizeBound j (counterexampleSizes i j)) ∧
      (∀ j < i, 0 < counterexampleSizes i j) ∧
      counterexampleSizes i i = 0 ∧
      let s := ∑ j ∈ Finset.range i, counterexampleSizes i j
      literalInsertTarget i s = i - 1 ∧
        ¬ SizeBound (literalInsertTarget i s) (s + 1) := by
  refine ⟨counterexampleSizes_sizeBound i, fun _ hj ↦ counterexampleSizes_pos hj, ?_, ?_, ?_⟩
  · unfold counterexampleSizes; split_ifs <;> omega
  · show literalInsertTarget i (∑ j ∈ Finset.range i, counterexampleSizes i j) = i - 1
    rw [counterexampleSizes_sum hi]
    simp [literalInsertTarget]
  · show ¬ SizeBound (literalInsertTarget i (∑ j ∈ Finset.range i, counterexampleSizes i j))
      ((∑ j ∈ Finset.range i, counterexampleSizes i j) + 1)
    rw [counterexampleSizes_sum hi]
    simp only [literalInsertTarget, le_refl, ↓reduceIte]
    intro hsb
    have hle := hsb.le_pow
    omega

/-- Upper bound on the Equation (2) sum: if every `T_j` (`j < i`) satisfies Equation (1),
then `∑_{j=0}^{i-1} |T_j| ≤ 2^i - 1`, so the rebuilt tree has size `s + 1 ≤ 2^i`. -/
theorem sum_sizes_le_pow_sub_one {f : ℕ → ℕ} {i : ℕ} (h : ∀ j < i, SizeBound j (f j)) :
    ∑ j ∈ Finset.range i, f j ≤ 2 ^ i - 1 := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    have hlast := (h m (Nat.lt_succ_self m)).le_pow
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    omega

/-- Lower bound on the rebuilt size for `i ≥ 2`: if every `T_0, ..., T_{i-1}` is nonempty and
satisfies Equation (1), then `2^(i - 2) + i ≤ (∑_{j=0}^{i-1} |T_j|) + 1`. -/
theorem sum_sizes_add_one_ge {f : ℕ → ℕ} {i : ℕ} (hi : 2 ≤ i)
    (hpos : ∀ j < i, 0 < f j) (hsb : ∀ j < i, SizeBound j (f j)) :
    2 ^ (i - 2) + i ≤ (∑ j ∈ Finset.range i, f j) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, pow_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 := hpos 0 (by decide)
    have h1 := hpos 1 (by decide)
    omega
  | succ n ih =>
    have hprev := ih (by omega) (fun j hj ↦ hpos j (by omega)) (fun j hj ↦ hsb j (by omega))
    have hlast : 2 ^ n < f (n + 2) := by
      have hgt := (hsb (n + 2) (by omega)).gt_pow_sub_two (by omega) (hpos (n + 2) (by omega))
      simpa using hgt
    have hsum : ∑ j ∈ Finset.range (n + 1 + 2), f j =
        (∑ j ∈ Finset.range (n + 2), f j) + f (n + 2) := by
      have : n + 1 + 2 = (n + 2) + 1 := by omega
      rw [this, Finset.sum_range_succ]
    have hpow : 2 ^ (n + 1 + 2 - 2) = 2 ^ n + 2 ^ n := by
      have : n + 1 + 2 - 2 = n + 1 := by omega
      rw [this, pow_succ, mul_two]
    have hsub : n + 2 - 2 = n := by omega
    rw [hsub] at hprev
    rw [hsum, hpow]
    omega

/-- For `i < 4` (`i ∈ {0, 1, 2, 3}`), the repaired target rule always assigns the newly built
tree to `T_i` (the `T_{i - 1}` branch can first occur at `i = 4`, where `1 + 1 + 2 + 3 + 1 =
  8 ≤ 2^3`). -/
theorem insertTarget_eq_self_of_lt_four {f : ℕ → ℕ} {i : ℕ} (hi : i < 4)
    (hpos : ∀ j < i, 0 < f j) (hsb : ∀ j < i, SizeBound j (f j)) :
    insertTarget i (∑ j ∈ Finset.range i, f j) = i := by
  unfold insertTarget
  match i with
  | 0 => rfl
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, Finset.sum_range_one]
    have h0 := hpos 0 (by decide)
    split_ifs <;> omega
  | 2 =>
    have hlo := sum_sizes_add_one_ge (i := 2) (by decide) hpos hsb
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    split_ifs <;> omega
  | 3 =>
    have hlo := sum_sizes_add_one_ge (i := 3) (by decide) hpos hsb
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    split_ifs <;> omega

/-- Core size guarantee of repaired unimproved insertion: the newly built static tree of size
`s + 1` at target index `r = insertTarget i s` is strictly half-full (`HalfFull r (s + 1)`),
and therefore satisfies Equation (1) (`SizeBound r (s + 1)`). -/
theorem insertTarget_halfFull {f : ℕ → ℕ} {i : ℕ}
    (hpos : ∀ j < i, 0 < f j) (hsb : ∀ j < i, SizeBound j (f j)) :
    let s := ∑ j ∈ Finset.range i, f j
    HalfFull (insertTarget i s) (s + 1) := by
  dsimp only
  set s := ∑ j ∈ Finset.range i, f j
  have hup : s ≤ 2 ^ i - 1 := sum_sizes_le_pow_sub_one hsb
  have hpos_pow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  unfold insertTarget
  split_ifs with h0 hle
  · subst h0
    rw [halfFull_zero_iff]
    simp [s]
  · have hi4 : 4 ≤ i := by
      by_contra hlt
      have hi_lt : i < 4 := Nat.lt_of_not_ge hlt
      have heq := insertTarget_eq_self_of_lt_four hi_lt hpos hsb
      change insertTarget i s = i at heq
      unfold insertTarget at heq
      simp only [h0, hle, ↓reduceIte] at heq
      omega
    have hlo := sum_sizes_add_one_ge (by omega) hpos hsb
    rw [halfFull_of_ne_zero_iff (by omega)]
    have hsub : i - 1 - 1 = i - 2 := by omega
    rw [hsub]
    exact ⟨by omega, hle⟩
  · rw [halfFull_of_ne_zero_iff h0]
    exact ⟨by omega, by omega⟩

theorem insertTarget_sizeBound {f : ℕ → ℕ} {i : ℕ}
    (hpos : ∀ j < i, 0 < f j) (hsb : ∀ j < i, SizeBound j (f j)) :
    let s := ∑ j ∈ Finset.range i, f j
    SizeBound (insertTarget i s) (s + 1) :=
  (insertTarget_halfFull hpos hsb).sizeBound

/-- When all preceding static trees `T_0, ..., T_{i-1}` are completely full (`|T_j| = 2^j`),
their Equation (2) sum is `2^i - 1`, and `insertTarget` always assigns the new full tree of
size `2^i` to `T_i` (exact binary-counter increment). -/
theorem sum_two_pow_range (i : ℕ) :
    ∑ j ∈ Finset.range i, 2 ^ j = 2 ^ i - 1 := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    omega

theorem insertTarget_binary_increment (i : ℕ) :
    insertTarget i (2 ^ i - 1) = i := by
  unfold insertTarget
  split_ifs with h0 hle
  · exact h0.symm
  · have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
      cases i with
      | zero => exact absurd rfl h0
      | succ m => simp [pow_succ, mul_comm]
    have hpos1 : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
    omega
  · rfl

end TargetSelection

section InsertionAlgorithms

variable {k : ℕ} [NeZero k] {α β : Type*} [LinearOrder α] [DecidableEq β]

namespace LogKdTree

/-- Unimproved insertion algorithm for a logarithmic `k`-d tree (`main.tex:147-155`), using the
repaired `insertTarget` slot selection rule:
- If `x` is already present in the AVL dictionary, insert `v` into its `TreeSet` (`values x`)
  without modifying any static `k`-d tree (`main.tex:133, 147`).
- If `x` is absent, find the first empty tree `T_i`, harvest all tuples from `T_0, ..., T_{i-1}`
  plus `x`, build a balanced static `k`-d tree, place it at `r = insertTarget i s`, clear
  `T_0, ..., T_{i-1}` (except `T_r`), update `avl`, and set `kdIndex` to `r` for all harvested
  nodes. -/
noncomputable def insertUnimproved (T : LogKdTree k α β) (x : Lex (Fin k → α)) (v : β) :
    LogKdTree k α β :=
  match T.kdIndex x with
  | some _ =>
      { T with values := updateKey T.values x (Insert.insert v (T.values x)) }
  | none =>
      let i := T.firstEmpty
      let harvested : Finset (Lex (Fin k → α)) :=
        Insert.insert x ((Finset.range i).biUnion (fun j ↦ kdElements (T.treeAt j)))
      let s := T.sumSizes i
      let r := insertTarget i s
      let newTree := buildKdTree 0 harvested
      let newTrees := setTreeList (clearPrefixList T.trees i) r newTree
      { avl := AVLTree.insert x T.avl
        trees := newTrees
        kdIndex := fun y ↦ if y ∈ harvested then some r else T.kdIndex y
        values := updateKey T.values x {v} }

/-- Improved insertion algorithm for a logarithmic `k`-d tree (`main.tex:205-218`, Equation 8):
- If `x` is already present in the AVL dictionary, insert `v` into its `TreeSet`.
- Otherwise scan from `T_0` for the first non-full tree `T_i` satisfying Equation (8); if found,
  insert `x` into `T_i` and rebalance `T_i` via the single-tree algorithm (`main.tex:217`).
- If no non-full tree exists, revert to `insertUnimproved` (`main.tex:217`). -/
noncomputable def insertImproved (T : LogKdTree k α β) (x : Lex (Fin k → α)) (v : β) :
    LogKdTree k α β :=
  match T.kdIndex x with
  | some _ =>
      { T with values := updateKey T.values x (Insert.insert v (T.values x)) }
  | none =>
      match T.firstNonFull with
      | some i =>
          let newTree := kdRebalance 0 (kdInsert 0 x (T.treeAt i))
          { avl := AVLTree.insert x T.avl
            trees := setTreeList T.trees i newTree
            kdIndex := updateKey T.kdIndex x (some i)
            values := updateKey T.values x {v} }
      | none => T.insertUnimproved x v

/-- Re-inserting a value for an already-stored tuple leaves the AVL tree, all static `k`-d
trees, and all `kdIndex` pointers unchanged (`main.tex:133, 147`). -/
theorem insertUnimproved_of_mem {T : LogKdTree k α β} {x : Lex (Fin k → α)} {i : ℕ}
    (hx : T.kdIndex x = some i) (v : β) :
    T.insertUnimproved x v =
      { T with values := updateKey T.values x (Insert.insert v (T.values x)) } := by
  simp [insertUnimproved, hx]

/-- Re-inserting an already-stored tuple preserves every static tree size. -/
theorem treeSize_insertUnimproved_of_mem {T : LogKdTree k α β} {x : Lex (Fin k → α)} {i : ℕ}
    (hx : T.kdIndex x = some i) (v : β) (j : ℕ) :
    (T.insertUnimproved x v).treeSize j = T.treeSize j := by
  rw [insertUnimproved_of_mem hx v, treeSize_eq_numNodes, treeSize_eq_numNodes]
  cases T
  simp

/-- Exact static tree sizes after inserting a new tuple via `insertUnimproved`: slot
`r = insertTarget i s` receives size `s + 1`, all other slots `< i` become `0`, and all slots
`≥ i` (other than `r`) are unchanged. -/
theorem treeSize_insertUnimproved_of_none {T : LogKdTree k α β} (hT : T.Valid)
    {x : Lex (Fin k → α)} (hx : T.kdIndex x = none) (v : β) (j : ℕ) :
    let i := T.firstEmpty
    let s := T.sumSizes i
    let r := insertTarget i s
    (T.insertUnimproved x v).treeSize j =
      if j = r then s + 1 else if j < i then 0 else T.treeSize j := by
  dsimp only
  set i := T.firstEmpty
  set prefixUnion : Finset (Lex (Fin k → α)) :=
    (Finset.range i).biUnion (fun m ↦ kdElements (T.treeAt m))
  set harvested : Finset (Lex (Fin k → α)) := Insert.insert x prefixUnion
  set s := T.sumSizes i
  set r := insertTarget i s
  have hNotMem : x ∉ prefixUnion := by
    intro hmem
    obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hmem
    have := (hT.indexSound x m).mpr hxm
    simp [hx] at this
  have hcard : harvested.card = s + 1 := by
    rw [Finset.card_insert_of_notMem hNotMem, Finset.card_biUnion]
    · rw [show s = ∑ m ∈ Finset.range i, T.treeSize m from sumSizes_eq T i]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [treeSize_eq_numNodes]
      exact card_kdElements (hT.kdOrdered m)
    · intro a _ b _ hab
      exact hT.disjoint_trees_of_ne hab
  have hTget : T.trees.getD j .nil = T.treeAt j := by
    cases T; exact (treeAt_mk _ _ _ _ j).symm
  have htree : (T.insertUnimproved x v).treeAt j =
      if j = r then buildKdTree 0 harvested else if j < i then .nil else T.treeAt j := by
    unfold insertUnimproved
    rw [hx]
    dsimp only
    rw [treeAt_mk, getD_setTreeList, getD_clearPrefixList, hTget]
  rw [treeSize_eq_numNodes, htree]
  split_ifs
  · rw [numNodes_buildKdTree, hcard]
  · simp [BinaryTree.numNodes]
  · rw [treeSize_eq_numNodes]

/-- Exact multimap semantics of `insertUnimproved`: adds `v` to `T.values x` and preserves all
other keys' value sets. -/
theorem values_insertUnimproved {T : LogKdTree k α β} (hT : T.Valid) (x : Lex (Fin k → α))
    (v : β) (y : Lex (Fin k → α)) :
    (T.insertUnimproved x v).values y =
      if y = x then Insert.insert v (T.values x) else T.values y := by
  unfold insertUnimproved
  cases hx : T.kdIndex x with
  | some i =>
    dsimp only
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, updateKey_of_ne _ _ hyx]
  | none =>
    dsimp only
    have hempty : T.values x = ∅ := by
      by_contra hne
      have hnon : (T.values x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hsome := (hT.valuesSync x).mp hnon
      simp [hx] at hsome
    by_cases hyx : y = x
    · subst hyx; simp [hempty]
    · simp [hyx, updateKey_of_ne _ _ hyx]

/-- `insertUnimproved` inserts `x` into the AVL dictionary's element set. -/
theorem avl_elements_insertUnimproved {T : LogKdTree k α β} (hT : T.Valid)
    (x : Lex (Fin k → α)) (v : β) :
    (T.insertUnimproved x v).avl.elements = Insert.insert x T.avl.elements := by
  unfold insertUnimproved
  cases hx : T.kdIndex x with
  | some i =>
    dsimp only
    have hmem : x ∈ T.avl.elements := (hT.avlSync x).mpr (by simp [hx])
    exact (Finset.insert_eq_of_mem hmem).symm
  | none =>
    dsimp only
    ext y
    rw [mem_avl_insert_iff, Finset.mem_insert]

/-- Complete correctness theorem for unimproved insertion (`main.tex:147-155`):
preserves `LogKdTree.Valid` (AVL validity, cyclic `k`-d ordering, Equation (1) size bounds,
index/AVL/value synchronization). -/
theorem valid_insertUnimproved {T : LogKdTree k α β} (hT : T.Valid) (x : Lex (Fin k → α))
    (v : β) : (T.insertUnimproved x v).Valid := by
  unfold insertUnimproved
  cases hx : T.kdIndex x with
  | some i =>
    dsimp only
    refine ⟨hT.avlValid, fun j ↦ by rw [treeAt_with_values]; exact hT.kdOrdered j,
      fun j ↦ by rw [treeSize_with_values]; exact hT.sizeInv j,
      fun y j ↦ by rw [treeAt_with_values]; exact hT.indexSound y j, hT.avlSync, ?_⟩
    intro y
    by_cases hyx : y = x
    · subst hyx
      simp [hx]
    · simp [updateKey_of_ne _ _ hyx, hT.valuesSync y]
  | none =>
    dsimp only
    set i := T.firstEmpty
    set prefixUnion : Finset (Lex (Fin k → α)) :=
      (Finset.range i).biUnion (fun j ↦ kdElements (T.treeAt j))
    set harvested : Finset (Lex (Fin k → α)) := Insert.insert x prefixUnion
    set s := T.sumSizes i
    set r := insertTarget i s
    set newTree := buildKdTree 0 harvested
    set newTrees := setTreeList (clearPrefixList T.trees i) r newTree
    set T' : LogKdTree k α β :=
      { avl := AVLTree.insert x T.avl
        trees := newTrees
        kdIndex := fun y ↦ if y ∈ harvested then some r else T.kdIndex y
        values := updateKey T.values x {v} }
    have hNotMemPrefix : x ∉ prefixUnion := by
      intro hmem
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hmem
      have hsome := (hT.indexSound x j).mpr hxj
      simp [hx] at hsome
    have hPrefixCard : prefixUnion.card = s := by
      rw [Finset.card_biUnion]
      · rw [show s = ∑ j ∈ Finset.range i, T.treeSize j from sumSizes_eq T i]
        apply Finset.sum_congr rfl
        intro j _
        rw [treeSize_eq_numNodes]
        exact card_kdElements (hT.kdOrdered j)
      · intro a _ b _ hab
        exact hT.disjoint_trees_of_ne hab
    have hHarvestCard : harvested.card = s + 1 := by
      rw [Finset.card_insert_of_notMem hNotMemPrefix, hPrefixCard]
    have hNewTreeSize : newTree.numNodes = s + 1 := by
      rw [numNodes_buildKdTree, hHarvestCard]
    have hTreeAt : ∀ j, T'.treeAt j =
        if j = r then newTree else if j < i then .nil else T.treeAt j := by
      intro j
      change (LogKdTree.mk _ newTrees _ _).treeAt j = _
      rw [treeAt_mk, getD_setTreeList, getD_clearPrefixList]
      have hT : T.trees.getD j .nil = T.treeAt j := by
        cases T; exact (treeAt_mk _ _ _ _ j).symm
      rw [hT]
    have hHalfFull : HalfFull r (s + 1) := by
      have hsEq : s = ∑ j ∈ Finset.range i, T.treeSize j := sumSizes_eq T i
      rw [show r = insertTarget i (∑ j ∈ Finset.range i, T.treeSize j) by rw [← hsEq], hsEq]
      exact insertTarget_halfFull (f := T.treeSize)
        (fun j hj ↦ treeSize_pos_of_lt_firstEmpty hj)
        (fun j _ ↦ hT.sizeInv j)
    have hr_le : r ≤ i := by
      unfold r insertTarget
      split_ifs <;> omega
    have hEmptyI : T.treeAt i = .nil := treeAt_firstEmpty T
    refine ⟨AVLTree.valid_insert hT.avlValid x, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [hTreeAt j]
      split_ifs
      · exact kdOrdered_buildKdTree 0 harvested
      · exact kdOrdered_nil 0
      · exact hT.kdOrdered j
    · intro j
      rw [treeSize_eq_numNodes, hTreeAt j]
      split_ifs with hjr
      · subst hjr; rw [hNewTreeSize]; exact hHalfFull.sizeBound
      · simp [BinaryTree.numNodes]
      · rw [← treeSize_eq_numNodes]; exact hT.sizeInv j
    · intro y j
      rw [hTreeAt j]
      change (if y ∈ harvested then some r else T.kdIndex y) = some j ↔ _
      by_cases hy : y ∈ harvested
      · simp only [hy, ↓reduceIte]
        split_ifs with hjr hji
        · subst hjr
          simp [newTree, kdElements_buildKdTree, hy]
        · simp only [Option.some.injEq, kdElements_nil, Finset.notMem_empty, iff_false]
          exact Ne.symm hjr
        · simp only [Option.some.injEq]
          constructor
          · intro h; exact absurd h.symm hjr
          · intro hyj
            have hyIdx : T.kdIndex y = some j := (hT.indexSound y j).mpr hyj
            rcases Finset.mem_insert.mp hy with rfl | hyp
            · simp [hx] at hyIdx
            · obtain ⟨j', hj', hyj'⟩ := Finset.mem_biUnion.mp hyp
              rw [Finset.mem_range] at hj'
              have hyIdx' : T.kdIndex y = some j' := (hT.indexSound y j').mpr hyj'
              have heq : j = j' := Option.some.inj (hyIdx.symm.trans hyIdx')
              omega
      · simp only [hy, ↓reduceIte]
        split_ifs with hjr hji
        · subst hjr
          simp only [newTree, kdElements_buildKdTree, hy, iff_false]
          intro hIdx
          have hyr : y ∈ kdElements (T.treeAt r) := (hT.indexSound y r).mp hIdx
          rcases lt_or_eq_of_le hr_le with hrlt | hreq
          · exact hy (Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrlt, hyr⟩))
          · rw [hreq, hEmptyI, kdElements_nil] at hyr
            exact Finset.notMem_empty y hyr
        · simp only [kdElements_nil, Finset.notMem_empty, iff_false]
          intro hIdx
          have hyj : y ∈ kdElements (T.treeAt j) := (hT.indexSound y j).mp hIdx
          exact hy (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hji, hyj⟩))
        · exact hT.indexSound y j
    · intro y
      change y ∈ (AVLTree.insert x T.avl).elements ↔
        (if y ∈ harvested then some r else T.kdIndex y).isSome
      rw [mem_avl_insert_iff, hT.avlSync]
      by_cases hy : y ∈ harvested
      · simp only [hy, ↓reduceIte, Option.isSome_some, iff_true]
        rcases Finset.mem_insert.mp hy with rfl | hyp
        · exact Or.inl rfl
        · obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyp
          exact Or.inr (by rw [(hT.indexSound y j).mpr hyj]; rfl)
      · have hyx : y ≠ x := fun h ↦ hy (h ▸ Finset.mem_insert_self _ _)
        simp [hy, hyx]
    · intro y
      change (updateKey T.values x {v} y).Nonempty ↔
        (if y ∈ harvested then some r else T.kdIndex y).isSome
      by_cases hyx : y = x
      · subst hyx
        simp [harvested]
      · simp only [updateKey_of_ne _ _ hyx, hT.valuesSync y]
        by_cases hy : y ∈ harvested
        · simp only [hy, ↓reduceIte, Option.isSome_some, iff_true]
          rcases Finset.mem_insert.mp hy with h | hyp
          · exact absurd h hyx
          · obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyp
            rw [(hT.indexSound y j).mpr hyj]; rfl
        · simp [hy]

/-- When inserting a new tuple via `insertUnimproved`, the newly built static tree at
`r = insertTarget T.firstEmpty (T.sumSizes T.firstEmpty)` is balanced with height at most
`Nat.log 2 (s + 1) + 1`. -/
theorem height_rebuilt_insertUnimproved {T : LogKdTree k α β} (hT : T.Valid)
    {x : Lex (Fin k → α)} (hx : T.kdIndex x = none) (v : β) :
    let i := T.firstEmpty
    let s := T.sumSizes i
    let r := insertTarget i s
    ((T.insertUnimproved x v).treeAt r).height ≤ Nat.log 2 (s + 1) + 1 := by
  dsimp only
  set i := T.firstEmpty
  set prefixUnion : Finset (Lex (Fin k → α)) :=
    (Finset.range i).biUnion (fun j ↦ kdElements (T.treeAt j))
  set harvested : Finset (Lex (Fin k → α)) := Insert.insert x prefixUnion
  set s := T.sumSizes i
  set r := insertTarget i s
  have hNotMem : x ∉ prefixUnion := by
    intro hmem
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hmem
    have := (hT.indexSound x j).mpr hxj
    simp [hx] at this
  have hcard : harvested.card = s + 1 := by
    rw [Finset.card_insert_of_notMem hNotMem, Finset.card_biUnion]
    · rw [show s = ∑ j ∈ Finset.range i, T.treeSize j from sumSizes_eq T i]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [treeSize_eq_numNodes]
      exact card_kdElements (hT.kdOrdered j)
    · intro a _ b _ hab
      exact hT.disjoint_trees_of_ne hab
  have htree : (T.insertUnimproved x v).treeAt r = buildKdTree 0 harvested := by
    unfold insertUnimproved
    rw [hx]
    dsimp only
    rw [treeAt_mk, getD_setTreeList]
    simp [i, s, r, harvested, prefixUnion]
  rw [htree, ← hcard]
  exact height_buildKdTree_le 0 (Finset.insert_nonempty x prefixUnion)

/-- Exact multimap semantics of `insertImproved`. -/
theorem values_insertImproved {T : LogKdTree k α β} (hT : T.Valid) (x : Lex (Fin k → α))
    (v : β) (y : Lex (Fin k → α)) :
    (T.insertImproved x v).values y =
      if y = x then Insert.insert v (T.values x) else T.values y := by
  unfold insertImproved
  cases hx : T.kdIndex x with
  | some i =>
    dsimp only
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, updateKey_of_ne _ _ hyx]
  | none =>
    dsimp only
    cases hnf : T.firstNonFull with
    | some i =>
      dsimp only
      have hempty : T.values x = ∅ := by
        by_contra hne
        have hsome := (hT.valuesSync x).mp (Finset.nonempty_iff_ne_empty.mpr hne)
        simp [hx] at hsome
      by_cases hyx : y = x
      · subst hyx; simp [hempty]
      · simp [hyx, updateKey_of_ne _ _ hyx]
    | none => exact values_insertUnimproved hT x v y

/-- `insertImproved` inserts `x` into the AVL dictionary's element set. -/
theorem avl_elements_insertImproved {T : LogKdTree k α β} (hT : T.Valid)
    (x : Lex (Fin k → α)) (v : β) :
    (T.insertImproved x v).avl.elements = Insert.insert x T.avl.elements := by
  unfold insertImproved
  cases hx : T.kdIndex x with
  | some i =>
    dsimp only
    have hmem : x ∈ T.avl.elements := (hT.avlSync x).mpr (by simp [hx])
    exact (Finset.insert_eq_of_mem hmem).symm
  | none =>
    dsimp only
    cases hnf : T.firstNonFull with
    | some i =>
      dsimp only
      ext y
      rw [mem_avl_insert_iff, Finset.mem_insert]
    | none => exact avl_elements_insertUnimproved hT x v

/-- Complete correctness theorem for improved insertion (`main.tex:205-218`, Equation 8):
preserves `LogKdTree.Valid`. -/
theorem valid_insertImproved {T : LogKdTree k α β} (hT : T.Valid) (x : Lex (Fin k → α))
    (v : β) : (T.insertImproved x v).Valid := by
  unfold insertImproved
  cases hx : T.kdIndex x with
  | some i =>
    dsimp only
    refine ⟨hT.avlValid, fun j ↦ by rw [treeAt_with_values]; exact hT.kdOrdered j,
      fun j ↦ by rw [treeSize_with_values]; exact hT.sizeInv j,
      fun y j ↦ by rw [treeAt_with_values]; exact hT.indexSound y j, hT.avlSync, ?_⟩
    intro y
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simp [updateKey_of_ne _ _ hyx, hT.valuesSync y]
  | none =>
    dsimp only
    cases hnf : T.firstNonFull with
    | none => exact valid_insertUnimproved hT x v
    | some i =>
      dsimp only
      obtain ⟨hNonFull, _⟩ := firstNonFull_some hnf
      set newTree := kdRebalance 0 (kdInsert 0 x (T.treeAt i))
      set T' : LogKdTree k α β :=
        { avl := AVLTree.insert x T.avl
          trees := setTreeList T.trees i newTree
          kdIndex := updateKey T.kdIndex x (some i)
          values := updateKey T.values x {v} }
      have hxNotI : x ∉ kdElements (T.treeAt i) := fun hmem ↦ by
        have := (hT.indexSound x i).mpr hmem
        simp [hx] at this
      have hNewElems : kdElements newTree = Insert.insert x (kdElements (T.treeAt i)) := by
        simp [newTree]
      have hNewSize : newTree.numNodes = T.treeSize i + 1 := by
        rw [← card_kdElements (kdOrdered_kdRebalance 0 _), hNewElems,
          Finset.card_insert_of_notMem hxNotI, card_kdElements (hT.kdOrdered i),
          treeSize_eq_numNodes]
      have hTreeAt : ∀ j, T'.treeAt j = if j = i then newTree else T.treeAt j := by
        intro j
        change (LogKdTree.mk _ (setTreeList T.trees i newTree) _ _).treeAt j = _
        rw [treeAt_mk, getD_setTreeList]
        have hT : T.trees.getD j .nil = T.treeAt j := by
          cases T; exact (treeAt_mk _ _ _ _ j).symm
        rw [hT]
      refine ⟨AVLTree.valid_insert hT.avlValid x, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        rw [hTreeAt j]
        split_ifs
        · exact kdOrdered_kdRebalance 0 _
        · exact hT.kdOrdered j
      · intro j
        rw [treeSize_eq_numNodes, hTreeAt j]
        split_ifs with hji
        · subst hji; rw [hNewSize]; exact hNonFull.sizeBound_succ
        · rw [← treeSize_eq_numNodes]; exact hT.sizeInv j
      · intro y j
        rw [hTreeAt j]
        change updateKey T.kdIndex x (some i) y = some j ↔ _
        by_cases hyx : y = x
        · subst hyx
          simp only [updateKey_self, Option.some.injEq]
          split_ifs with hji
          · subst hji; simp [hNewElems]
          · simp only [Ne.symm hji, false_iff]
            intro hmem
            have := (hT.indexSound y j).mpr hmem
            simp [hx] at this
        · simp only [updateKey_of_ne _ _ hyx]
          split_ifs with hji
          · subst hji
            rw [hNewElems, Finset.mem_insert, or_iff_right hyx]
            exact hT.indexSound y j
          · exact hT.indexSound y j
      · intro y
        change y ∈ (AVLTree.insert x T.avl).elements ↔
          (updateKey T.kdIndex x (some i) y).isSome
        rw [mem_avl_insert_iff, hT.avlSync]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, updateKey_of_ne _ _ hyx]
      · intro y
        change (updateKey T.values x {v} y).Nonempty ↔
          (updateKey T.kdIndex x (some i) y).isSome
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [updateKey_of_ne _ _ hyx, hT.valuesSync y]

/-- When `insertImproved` finds a non-full tree `T_i`, the updated static tree at index `i` is
balanced with height at most `Nat.log 2 (T.treeSize i + 1) + 1`. -/
theorem height_updated_insertImproved {T : LogKdTree k α β} (hT : T.Valid)
    {x : Lex (Fin k → α)} (hx : T.kdIndex x = none) {i : ℕ} (hnf : T.firstNonFull = some i)
    (v : β) :
    ((T.insertImproved x v).treeAt i).height ≤ Nat.log 2 (T.treeSize i + 1) + 1 := by
  have hxNotI : x ∉ kdElements (T.treeAt i) := fun hmem ↦ by
    have := (hT.indexSound x i).mpr hmem
    simp [hx] at this
  have htree : (T.insertImproved x v).treeAt i = kdRebalance 0 (kdInsert 0 x (T.treeAt i)) := by
    unfold insertImproved
    rw [hx, hnf]
    dsimp only
    rw [treeAt_mk, getD_setTreeList]
    simp
  rw [htree]
  have hcard : (kdElements (kdInsert 0 x (T.treeAt i))).card = T.treeSize i + 1 := by
    rw [kdElements_kdInsert, Finset.card_insert_of_notMem hxNotI, card_kdElements (hT.kdOrdered i),
      treeSize_eq_numNodes]
  rw [← hcard]
  exact height_kdRebalance_le 0 (by rw [kdElements_kdInsert]; exact Finset.insert_nonempty _ _)

omit [DecidableEq β] in
/-- If no non-full static tree exists (`T.firstNonFull = none`), then every static tree in a
valid logarithmic `k`-d tree is either empty (`0`) or completely full (`2^j`). -/
theorem no_nonFull_implies_all_full {T : LogKdTree k α β} (hT : T.Valid)
    (hnone : T.firstNonFull = none) (j : ℕ) :
    T.treeSize j = 0 ∨ T.treeSize j = 2 ^ j :=
  eq_zero_or_eq_pow_of_not_nonFullBound (hT.sizeInv j) (firstNonFull_none hnone j)

/-- Fallback characterization (`main.tex:217`): when no non-full tree exists, all trees before
`i = T.firstEmpty` are full (`|T_j| = 2^j`), their sum is `2^i - 1`, and the fallback
unimproved insertion reduces to exact binary-counter addition placing a full tree of size
`2^i` into `T_i`. -/
theorem fallback_is_binary_increment {T : LogKdTree k α β} (hT : T.Valid)
    (hnone : T.firstNonFull = none) {x : Lex (Fin k → α)} (hx : T.kdIndex x = none) (v : β) :
    let i := T.firstEmpty
    T.sumSizes i = 2 ^ i - 1 ∧
      insertTarget i (T.sumSizes i) = i ∧
      (T.insertImproved x v).treeSize i = 2 ^ i := by
  dsimp only
  set i := T.firstEmpty
  have hfull : ∀ j < i, T.treeSize j = 2 ^ j := by
    intro j hj
    have hpos := treeSize_pos_of_lt_firstEmpty hj
    rcases no_nonFull_implies_all_full hT hnone j with h0 | hpow
    · omega
    · exact hpow
  have hsum : T.sumSizes i = 2 ^ i - 1 := by
    rw [sumSizes_eq, Finset.sum_congr rfl (fun j hj ↦ hfull j (Finset.mem_range.mp hj))]
    exact sum_two_pow_range i
  have htarget : insertTarget i (T.sumSizes i) = i := by
    rw [hsum]
    exact insertTarget_binary_increment i
  refine ⟨hsum, htarget, ?_⟩
  have hfb : T.insertImproved x v = T.insertUnimproved x v := by
    simp [insertImproved, hx, hnone]
  rw [hfb]
  set prefixUnion : Finset (Lex (Fin k → α)) :=
    (Finset.range i).biUnion (fun j ↦ kdElements (T.treeAt j))
  set harvested : Finset (Lex (Fin k → α)) := Insert.insert x prefixUnion
  have hNotMem : x ∉ prefixUnion := by
    intro hmem
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hmem
    have := (hT.indexSound x j).mpr hxj
    simp [hx] at this
  have hcard : harvested.card = T.sumSizes i + 1 := by
    rw [Finset.card_insert_of_notMem hNotMem, Finset.card_biUnion, sumSizes_eq]
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [treeSize_eq_numNodes]
      exact card_kdElements (hT.kdOrdered j)
    · intro a _ b _ hab
      exact hT.disjoint_trees_of_ne hab
  have htree : (T.insertUnimproved x v).treeAt i = buildKdTree 0 harvested := by
    unfold insertUnimproved
    rw [hx]
    dsimp only
    rw [treeAt_mk, getD_setTreeList]
    have htgt : insertTarget T.firstEmpty (T.sumSizes T.firstEmpty) = i := htarget
    simp [htgt, i, harvested, prefixUnion]
  have hpos1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [treeSize_eq_numNodes, htree, numNodes_buildKdTree, hcard, hsum]
  omega

/-- Concrete valid `LogKdTree` counterexample to the literal `s ≤ 2^(i - 1)` rule (`main.tex:154`):
starting from a valid 3D logarithmic `k`-d tree with `|T_0| = 1`, `|T_1| = 1`, `|T_2| = 0`
(first empty index `i = 2`, Equation (2) sum `s = 2`), the literal rule assigns the newly built
3-node tree to `T_1`, violating Equation (1) (`|T_1| ≤ 2`). -/
theorem literalInsert_violates_sizeBound_concrete :
    ∃ (T : LogKdTree 3 ℕ ℕ),
      T.Valid ∧ T.firstEmpty = 2 ∧ T.sumSizes 2 = 2 ∧
        literalInsertTarget 2 (T.sumSizes 2) = 1 ∧
        ¬ SizeBound (literalInsertTarget 2 (T.sumSizes 2)) (T.sumSizes 2 + 1) := by
  let p0 : Lex (Fin 3 → ℕ) := toLex ![0, 0, 0]
  let p1 : Lex (Fin 3 → ℕ) := toLex ![1, 0, 0]
  have hne : p0 ≠ p1 := fun h ↦ by
    have := congrFun (congrArg ofLex h) 0
    simp [p0, p1] at this
  let t0 : BinaryTree (Lex (Fin 3 → ℕ)) := .node p0 .nil .nil
  let t1 : BinaryTree (Lex (Fin 3 → ℕ)) := .node p1 .nil .nil
  let avlTree : AVLTree (Lex (Fin 3 → ℕ)) := AVLTree.insert p1 (AVLTree.insert p0 .nil)
  let T : LogKdTree 3 ℕ ℕ :=
    { avl := avlTree
      trees := [t0, t1]
      kdIndex := updateKey (updateKey (fun _ ↦ none) p1 (some 1)) p0 (some 0)
      values := updateKey (updateKey (fun _ ↦ ∅) p1 {0}) p0 {0} }
  have hAt0 : T.treeAt 0 = t0 := by simp [T]
  have hAt1 : T.treeAt 1 = t1 := by simp [T]
  have hAtGe : ∀ j, T.treeAt (j + 2) = .nil := fun j ↦ by simp [T]
  have hValid : T.Valid := by
    refine ⟨AVLTree.valid_insert (AVLTree.valid_insert AVLTree.valid_nil p0) p1,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      match j with
      | 0 =>
        rw [hAt0, kdOrdered_node_iff]
        exact ⟨kdOrdered_nil 1, kdOrdered_nil 1, by simp, by simp⟩
      | 1 =>
        rw [hAt1, kdOrdered_node_iff]
        exact ⟨kdOrdered_nil 1, kdOrdered_nil 1, by simp, by simp⟩
      | j + 2 => rw [hAtGe j]; exact kdOrdered_nil 0
    · intro j
      match j with
      | 0 => rw [treeSize_eq_numNodes, hAt0, sizeBound_zero_idx_iff]; simp [t0]
      | 1 => rw [treeSize_eq_numNodes, hAt1, sizeBound_one_idx_iff]; simp [t1]
      | j + 2 => rw [treeSize_eq_numNodes, hAtGe j]; simp
    · intro x j
      match j with
      | 0 =>
        rw [hAt0]
        simp only [t0, kdElements_node, kdElements_nil, Finset.union_empty]
        by_cases h0 : x = p0
        · subst h0; simp [T]
        · by_cases h1 : x = p1
          · subst h1; simp [T, updateKey_of_ne _ _ h0, h0]
          · simp [T, updateKey_of_ne _ _ h0, updateKey_of_ne _ _ h1, h0]
      | 1 =>
        rw [hAt1]
        simp only [t1, kdElements_node, kdElements_nil, Finset.union_empty]
        by_cases h0 : x = p0
        · subst h0; simp [T, hne]
        · by_cases h1 : x = p1
          · subst h1; simp [T, updateKey_of_ne _ _ h0]
          · simp [T, updateKey_of_ne _ _ h0, updateKey_of_ne _ _ h1, h1]
      | j + 2 =>
        rw [hAtGe j]
        simp only [T, kdElements_nil, Finset.notMem_empty, iff_false]
        by_cases h0 : x = p0
        · subst h0; simp
        · by_cases h1 : x = p1
          · subst h1; simp [updateKey_of_ne _ _ h0]
          · simp [updateKey_of_ne _ _ h0, updateKey_of_ne _ _ h1]
    · intro x
      simp only [T, avlTree]
      rw [mem_avl_insert_iff, mem_avl_insert_iff, AVLTree.elements_nil]
      simp only [Finset.notMem_empty, or_false]
      by_cases h0 : x = p0
      · subst h0; simp
      · by_cases h1 : x = p1
        · subst h1; simp [updateKey_of_ne _ _ h0]
        · simp [updateKey_of_ne _ _ h0, updateKey_of_ne _ _ h1, h0, h1]
    · intro x
      simp only [T]
      by_cases h0 : x = p0
      · subst h0; simp
      · by_cases h1 : x = p1
        · subst h1; simp [updateKey_of_ne _ _ h0]
        · simp [updateKey_of_ne _ _ h0, updateKey_of_ne _ _ h1]
  have hFE : T.firstEmpty = 2 := by
    rw [firstEmpty_eq]
    simp [T, t0, t1, BinaryTree.numNodes]
  have hSum : T.sumSizes 2 = 2 := by
    rw [sumSizes_eq, Finset.sum_range_succ, Finset.sum_range_one,
      treeSize_eq_numNodes, treeSize_eq_numNodes, hAt0, hAt1]
    simp [t0, t1, BinaryTree.numNodes]
  refine ⟨T, hValid, hFE, hSum, ?_, ?_⟩
  · rw [hSum]; simp [literalInsertTarget]
  · rw [hSum]
    simp only [literalInsertTarget, Nat.reduceSub, pow_one, le_refl, ↓reduceIte,
      sizeBound_one_idx_iff]
    omega

end LogKdTree

end InsertionAlgorithms

end Papers.arxiv_2607_22764

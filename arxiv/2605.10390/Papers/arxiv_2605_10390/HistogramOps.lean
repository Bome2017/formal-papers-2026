module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dang'ana, "FractalSortCPU:
   Bandwidth-Efficient Compressed Radix Sort on CPU", arXiv:2605.10390,
   https://arxiv.org/abs/2605.10390. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2605_10390.Defs

import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# FractalSortCPU: Histogram Operations and Algorithms 1–4

Formalizes the sparse histogram operations of Michael Dang'ana,
*FractalSortCPU: Bandwidth-Efficient Compressed Radix Sort on CPU* (`arXiv:2605.10390`),
Sections 3.1–3.6 (`main.tex:167-299`):

## Main definitions

- `Papers.arxiv_2605_10390.addItemLiteral`: literal bounded model of Algorithm 1
  (`main.tex:195-221`) exhibiting the new-node double-counting discrepancy.
- `Papers.arxiv_2605_10390.ValTrie` and `Papers.arxiv_2605_10390.getItemLiteral`:
  literal model of Algorithm 2 (`main.tex:227-248`) exhibiting the inverted branch guard.
- `Papers.arxiv_2605_10390.getItem`, `Papers.arxiv_2605_10390.getItemM`, and
  `Papers.arxiv_2605_10390.trieSort`: repaired order-statistic lookup (Algorithm 2 prose,
  `main.tex:225`) and full trie-based sorting.
- `Papers.arxiv_2605_10390.getIndex` and `Papers.arxiv_2605_10390.getIndexM`:
  repaired MSB-first key rank lookup (Algorithm 3 prose, `main.tex:250`).
- `Papers.arxiv_2605_10390.nodeBitWidth`: per-node storage cost under computable pointer
  optimization (Algorithm 4, `main.tex:280-299`).

## Main results

- `FractalTrie.countAt_build` and `FractalTrie.levelSum_build`: exact prefix-count and
  level-sum conservation for batch histogram construction.
- `fractalRMW_time`: exact $L = \min(p, \lceil \log_2 n \rceil)$ Atomic RMW count per key
  (§3.2.1, `main.tex:177`).
- `addItemLiteral_double_count_counterexample` and `getItemLiteral_counterexample`:
  compiling counterexamples for the literal pseudocode of Algorithms 1 and 2.
- `getItem_build_eq_mergeSort`, `trieSort_perm`, `trieSort_sorted`, `getItemM_time_le`:
  full correctness and $O(\min(p, \log n))$ depth bound for repaired Algorithm 2.
- `getIndex_build_eq_count_lt`, `getItem_getIndex_eq`, `getIndex_getItem_eq_of_nodup`,
  `getIndexM_time_le`: rank correctness, round-trip inversion, and $O(p)$ bound for Algorithm 3.
- `computableAddress_bounds`, `computableAddress_injective`,
  `computable_pointer_bit_savings`: collision-free implicit addressing and bit savings for
  Algorithm 4 (§3.6.1, `main.tex:281`).
-/

public section

namespace Papers.arxiv_2605_10390

open Cslib.Algorithms.Lean
open Cslib.BitString

private theorem perm_filter_not_append_filter (p : ℕ → Bool) (xs : List ℕ) :
    (xs.filter (fun k => !p k) ++ xs.filter p).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x with
    | false =>
      simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons x
    | true =>
      simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (List.perm_middle.trans (ih.cons x))

private theorem length_filter_not_add_length_filter (p : ℕ → Bool) (xs : List ℕ) :
    (xs.filter (fun k => !p k)).length + (xs.filter p).length = xs.length := by
  have h := (perm_filter_not_append_filter p xs).length_eq
  rwa [List.length_append] at h

/-! ### Structural Decomposition and Conservation Laws for `FractalTrie.build` -/

namespace FractalTrie

/-- The root counter of `build p d keys` equals `keys.length`. -/
theorem rootCount_build (p d : ℕ) (keys : List ℕ) :
    (build p d keys).rootCount = keys.length := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    rw [build_cons, rootCount_insertPath, ih]
    simp

/-- `build p d keys` is always well-formed at depth `d`. -/
theorem isWellFormed_build (p d : ℕ) (keys : List ℕ) :
    (build p d keys).IsWellFormed d := by
  induction keys with
  | nil =>
    rw [build_nil]
    exact isWellFormed_empty d
  | cons k ks ih =>
    rw [build_cons]
    exact isWellFormed_insertPath (length_keyPathMSB p d k) 1 ih

/-- Structural MSB split of a nonempty `build (p + 1) (d + 1) keys` into left (`bit p = 0`)
and right (`bit p = 1`) subtrees. -/
theorem build_succ_succ_of_ne_nil (p d : ℕ) {keys : List ℕ} (hne : keys ≠ []) :
    build (p + 1) (d + 1) keys =
      node keys.length
        (build p d (keys.filter (fun k => !k.testBit p)))
        (build p d (keys.filter (fun k => k.testBit p))) := by
  induction keys with
  | nil => exact absurd rfl hne
  | cons k ks ih =>
    cases ks with
    | nil =>
      rw [build_singleton, keyPathMSB_succ_succ]
      cases hb : k.testBit p <;> simp [hb]
    | cons k' ks' =>
      have hne' : k' :: ks' ≠ [] := List.cons_ne_nil _ _
      rw [build_cons, keyPathMSB_succ_succ, ih hne']
      cases hb : k.testBit p with
      | false =>
        simp only [insertPath_cons_false_node, List.length_cons, List.filter_cons,
          hb, Bool.not_false, ↓reduceIte, Bool.false_eq_true, build_cons]
      | true =>
        simp only [insertPath_cons_true_node, List.length_cons, List.filter_cons,
          hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, build_cons]

/-- Building a depth-`d` trie (`d ≤ p`) depends on each key only modulo `2 ^ p`. -/
theorem build_map_sub_two_pow {p d : ℕ} (hd : d ≤ p) {keys : List ℕ}
    (hlo : ∀ k ∈ keys, 2 ^ p ≤ k) (hhi : ∀ k ∈ keys, k < 2 ^ (p + 1)) :
    build p d (keys.map (· - 2 ^ p)) = build p d keys := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, build_cons]
    have hklo : 2 ^ p ≤ k := hlo k (List.mem_cons_self)
    have hkhi : k < 2 ^ (p + 1) := hhi k (List.mem_cons_self)
    rw [keyPathMSB_sub_two_pow hd hklo hkhi]
    rw [ih (fun x hx => hlo x (List.mem_cons_of_mem k hx))
      (fun x hx => hhi x (List.mem_cons_of_mem k hx))]

/-- Exact prefix-count invariant: for every prefix `π` of length `≤ d ≤ p`,
`countAt (build p d keys) π` equals the number of input keys whose MSB prefix is `π`. -/
theorem countAt_build {p d : ℕ} (hd : d ≤ p) (keys : List ℕ) (π : List Bool)
    (hπ : π.length ≤ d) :
    (build p d keys).countAt π =
      (keys.filter (fun k => decide (keyPathMSB p π.length k = π))).length := by
  induction π generalizing p d keys with
  | nil =>
    rw [countAt_nil, rootCount_build]
    simp
  | cons b rest ih =>
    cases d with
    | zero => simp at hπ
    | succ d' =>
      cases p with
      | zero => omega
      | succ p' =>
        have hd' : d' ≤ p' := by omega
        have hrest : rest.length ≤ d' := by simpa using hπ
        by_cases hne : keys = []
        · subst hne
          simp
        · rw [build_succ_succ_of_ne_nil p' d' hne]
          cases b with
          | false =>
            simp only [countAt_node_cons_false]
            rw [ih hd' _ hrest, List.filter_filter]
            congr 1
            apply List.filter_congr
            intro k _
            simp only [List.length_cons, keyPathMSB_succ_succ, List.cons.injEq]
            cases hk : k.testBit p' <;> simp
          | true =>
            simp only [countAt_node_cons_true]
            rw [ih hd' _ hrest, List.filter_filter]
            congr 1
            apply List.filter_congr
            intro k _
            simp only [List.length_cons, keyPathMSB_succ_succ, List.cons.injEq]
            cases hk : k.testBit p' <;> simp

/-- Conservation of key counts across every level `l ≤ d ≤ p` of the sparse histogram trie. -/
theorem levelSum_build {p d l : ℕ} (hl : l ≤ d) (hd : d ≤ p) (keys : List ℕ) :
    (build p d keys).levelSum l = keys.length := by
  induction l generalizing p d keys with
  | zero =>
    cases keys with
    | nil => simp
    | cons k ks =>
      rw [build_cons]
      have hrc :
          (insertPath (keyPathMSB p d k) 1 (build p d ks)).rootCount = (k :: ks).length := by
        rw [← build_cons, rootCount_build]
      cases h : insertPath (keyPathMSB p d k) 1 (build p d ks) with
      | empty =>
        rw [h] at hrc
        simp at hrc
      | node c left right =>
        rw [h] at hrc
        simpa using hrc
  | succ l' ih =>
    cases d with
    | zero => omega
    | succ d' =>
      cases p with
      | zero => omega
      | succ p' =>
        by_cases hne : keys = []
        · subst hne
          simp
        · rw [build_succ_succ_of_ne_nil p' d' hne, levelSum_node_succ]
          rw [ih (by omega) (by omega), ih (by omega) (by omega)]
          exact length_filter_not_add_length_filter (fun k => k.testBit p') keys

/-- Height of `build p d keys` is at most `d + 1` (root plus `d` edge levels). -/
theorem height_build_le (p d : ℕ) (keys : List ℕ) :
    (build p d keys).height ≤ d + 1 := by
  induction d generalizing p keys with
  | zero =>
    cases keys with
    | nil => simp
    | cons k ks =>
      have hwf := isWellFormed_build p 0 (k :: ks)
      cases h : build p 0 (k :: ks) with
      | empty => simp
      | node c l r =>
        rw [h, isWellFormed_zero_node_iff] at hwf
        rcases hwf with ⟨rfl, rfl⟩
        simp
  | succ d' ih =>
    cases p with
    | zero =>
      induction keys with
      | nil => simp
      | cons k ks ihk =>
        rw [build_cons]
        have hpath : (keyPathMSB 0 (d' + 1) k).length = d' + 1 := length_keyPathMSB 0 (d' + 1) k
        have hstep : ∀ (path : List Bool) (w : ℕ) (t : FractalTrie),
            t.height ≤ path.length + 1 → (insertPath path w t).height ≤ path.length + 1 := by
          intro path
          induction path with
          | nil =>
            intro w t ht
            cases t with
            | empty => simp
            | node c l r => simpa using ht
          | cons b rest ihr =>
            intro w t ht
            cases b <;> cases t with
            | empty =>
              have h1 := ihr w empty (by simp)
              simp only [insertPath_cons_false_empty, insertPath_cons_true_empty, height_node,
                height_empty, List.length_cons]
              omega
            | node c l r =>
              simp only [height_node, List.length_cons] at ht
              have hl : l.height ≤ rest.length + 1 := by omega
              have hr : r.height ≤ rest.length + 1 := by omega
              have h1 := ihr w l hl
              have h2 := ihr w r hr
              simp only [insertPath_cons_false_node, insertPath_cons_true_node, height_node,
                List.length_cons]
              omega
        have := hstep (keyPathMSB 0 (d' + 1) k) 1 (build 0 (d' + 1) ks)
          (by rw [hpath]; exact ihk)
        rwa [hpath] at this
    | succ p' =>
      by_cases hne : keys = []
      · subst hne
        simp
      · rw [build_succ_succ_of_ne_nil p' d' hne, height_node]
        have hl := ih p' (keys.filter (fun k => !k.testBit p'))
        have hr := ih p' (keys.filter (fun k => k.testBit p'))
        omega

end FractalTrie

/-- Fractal RMW path update touches exactly $L = \min(p, \lceil \log_2 n \rceil)$
child nodes via Atomic RMW operations (§3.2.1, `main.tex:177`). -/
theorem fractalRMW_time (p n k : ℕ) (t : FractalTrie) :
    (FractalTrie.insertPathM (keyPathMSB p (pathDepth p n) k) 1 t).time = pathDepth p n := by
  rw [FractalTrie.insertPathM_time, length_keyPathMSB]

/-! ### Algorithm 1 (`AddItem`, `main.tex:195-221`): Literal Pseudocode Discrepancy -/

/-- Literal recursive model of Algorithm 1 (`AddItem`, `main.tex:201-219`):
when a child pointer is `empty`, lines 209 and 214 allocate a child initialized with
counter `w`, and line 218 then recurses on that child, executing line 206
`child.counter := child.counter + w'`. -/
def addItemLiteral : List Bool → List ℕ → FractalTrie → FractalTrie
  | _, _, .empty => .empty
  | [], [], t => t
  | [], w :: _, .node c l r => .node (c + w) l r
  | _ :: _, [], t => t
  | false :: rest, w :: ws, .node c l r =>
    let l₀ := match l with
      | .empty => .node w .empty .empty
      | _ => l
    .node (c + w) (addItemLiteral rest ws l₀) r
  | true :: rest, w :: ws, .node c l r =>
    let r₀ := match r with
      | .empty => .node w .empty .empty
      | _ => r
    .node (c + w) l (addItemLiteral rest ws r₀)

/-- Discrepancy witness for literal Algorithm 1 (`main.tex:206-218`):
inserting a single key along `[false]` with unit weights `[1, 1]` into a zero-initialized
root allocates the left child with counter `1` and immediately adds `1` in the recursive call,
producing counter `2 ≠ 1` and breaking subtree-count conservation. -/
theorem addItemLiteral_double_count_counterexample :
    let root := FractalTrie.node 0 .empty .empty
    let t := addItemLiteral [false] [1, 1] root
    t.rootCount = 1 ∧ t.countAt [false] = 2 ∧ ¬ t.IsWellFormed 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [addItemLiteral]
  · simp [addItemLiteral]
  · simp only [addItemLiteral]
    rw [FractalTrie.isWellFormed_succ_node_iff]
    simp

/-! ### Algorithm 2 (`GetItem`, `main.tex:227-248`): Literal Discrepancy & Repaired Lookup -/

/-- Value-annotated binary histogram tree matching the fields `counter`, `value`, `left`,
and `right` referenced by Algorithm 2 (`main.tex:233-246`). -/
inductive ValTrie where
  | empty : ValTrie
  | node (counter value : ℕ) (left right : ValTrie) : ValTrie
  deriving DecidableEq, Repr

/-- Literal translation of Algorithm 2 (`GetItem`, `main.tex:233-246`):
branches left when `node.counter ≤ index` and branches right with `index - node.counter`
otherwise. -/
def getItemLiteral : ValTrie → ℕ → ℕ → ℕ
  | .empty, _, defaultVal => defaultVal
  | .node cnt val l r, idx, _ =>
    if cnt ≤ idx then
      getItemLiteral l idx val
    else
      getItemLiteral r (idx - cnt) val

/-- Discrepancy witness for literal Algorithm 2 (`main.tex:238-245`):
on the 2-key histogram for `[0, 1]` (root counter `2`, left leaf `0`, right leaf `1`),
querying index `0` enters the `else` branch and returns `1 ≠ 0`; even if the root stores
`left.counter = 1`, the inverted `≤` guard still returns `1` at index `0` and `0` at index `1`. -/
theorem getItemLiteral_counterexample :
    let leftLeaf := ValTrie.node 1 0 .empty .empty
    let rightLeaf := ValTrie.node 1 1 .empty .empty
    let totalRoot := ValTrie.node 2 0 leftLeaf rightLeaf
    let leftCountRoot := ValTrie.node 1 0 leftLeaf rightLeaf
    getItemLiteral totalRoot 0 99 = 1 ∧
      getItemLiteral leftCountRoot 0 99 = 1 ∧
      getItemLiteral leftCountRoot 1 99 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [getItemLiteral]

/-- Repaired Algorithm 2 (`getItem`, faithful to the prose specification at `main.tex:225`):
descends a depth-`d` MSB-first histogram trie comparing `idx` against `left.rootCount`,
descending left when `idx < left.rootCount` and descending right with `idx - left.rootCount`
and bit weight `2 ^ d` otherwise. -/
def getItem : ℕ → FractalTrie → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, .empty, _ => 0
  | d + 1, .node _ l r, idx =>
    if idx < l.rootCount then
      getItem d l idx
    else
      2 ^ d + getItem d r (idx - l.rootCount)

/-- Cost-tracked version of repaired Algorithm 2 using `Cslib.Algorithms.Lean.TimeM`
(`main.tex:225`). -/
def getItemM : ℕ → FractalTrie → ℕ → TimeM ℕ ℕ
  | 0, _, _ => pure 0
  | _ + 1, .empty, _ => pure 0
  | d + 1, .node _ l r, idx => do
    TimeM.tick 1
    if idx < l.rootCount then
      getItemM d l idx
    else
      let v ← getItemM d r (idx - l.rootCount)
      pure (2 ^ d + v)

/-- Complete trie-based sorting obtained by extracting indices `0, ..., n - 1` via `getItem`. -/
def trieSort (p : ℕ) (keys : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin keys.length => getItem p (FractalTrie.build p p keys) i.val)

@[simp] theorem getItem_zero (t : FractalTrie) (idx : ℕ) : getItem 0 t idx = 0 := by rfl
@[simp] theorem getItem_succ_empty (d idx : ℕ) : getItem (d + 1) .empty idx = 0 := by rfl

/-- `getItemM` returns the same key as `getItem`. -/
theorem getItemM_ret (d : ℕ) (t : FractalTrie) (idx : ℕ) :
    (getItemM d t idx).ret = getItem d t idx := by
  induction d generalizing t idx with
  | zero => simp [getItemM, getItem]
  | succ d ih =>
    cases t with
    | empty => simp [getItemM, getItem]
    | node c l r =>
      unfold getItemM getItem
      split
      · simp [TimeM.ret_bind, ih]
      · simp [TimeM.ret_bind, ih]

/-- Traversal latency of `getItemM` is bounded by `min d t.height`, giving `O(min(p, log n))`
on a depth-`L` histogram trie (`main.tex:225`). -/
theorem getItemM_time_le (d : ℕ) (t : FractalTrie) (idx : ℕ) :
    (getItemM d t idx).time ≤ min d t.height := by
  induction d generalizing t idx with
  | zero => simp [getItemM]
  | succ d ih =>
    cases t with
    | empty => simp [getItemM]
    | node c l r =>
      unfold getItemM
      split
      · simp only [TimeM.time_bind, TimeM.time_tick, FractalTrie.height_node]
        have h := ih l idx
        omega
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, FractalTrie.height_node]
        have h := ih r (idx - l.rootCount)
        omega

private theorem mergeSort_eq_of_perm_pairwise {xs ys : List ℕ}
    (hperm : ys.Perm xs) (hsort : ys.Pairwise (· ≤ ·)) :
    xs.mergeSort (· ≤ ·) = ys := by
  have h1 : (xs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) xs
  have h2 : (xs.mergeSort (· ≤ ·)).Perm ys := (List.mergeSort_perm xs (· ≤ ·)).trans hperm.symm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hle hge => le_antisymm hle hge) h1 hsort h2

private theorem mergeSort_split_bit {p : ℕ} {keys : List ℕ}
    (hkeys : ∀ k ∈ keys, k < 2 ^ (p + 1)) :
    keys.mergeSort (· ≤ ·) =
      (keys.filter (fun k => !k.testBit p)).mergeSort (· ≤ ·) ++
        (keys.filter (fun k => k.testBit p)).mergeSort (· ≤ ·) := by
  set L := keys.filter (fun k => !k.testBit p)
  set R := keys.filter (fun k => k.testBit p)
  apply mergeSort_eq_of_perm_pairwise
  · exact ((List.mergeSort_perm L (· ≤ ·)).append (List.mergeSort_perm R (· ≤ ·))).trans
      (perm_filter_not_append_filter (fun k => k.testBit p) keys)
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_mergeSort' (· ≤ ·) L, List.pairwise_mergeSort' (· ≤ ·) R, ?_⟩
    intro a ha b hb
    have ha' : a ∈ L := (List.mergeSort_perm L (· ≤ ·)).subset ha
    have hb' : b ∈ R := (List.mergeSort_perm R (· ≤ ·)).subset hb
    rw [List.mem_filter] at ha' hb'
    have hfa : a.testBit p = false := by simpa using ha'.2
    have hlt : a < 2 ^ p := (testBit_top_eq_false_iff (hkeys a ha'.1)).mp hfa
    have hge : 2 ^ p ≤ b := (testBit_top_eq_true_iff (hkeys b hb'.1)).mp hb'.2
    omega

private theorem mergeSort_map_sub_two_pow (p : ℕ) (xs : List ℕ) :
    (xs.map (· - 2 ^ p)).mergeSort (· ≤ ·) = (xs.mergeSort (· ≤ ·)).map (· - 2 ^ p) := by
  apply mergeSort_eq_of_perm_pairwise
  · exact (List.mergeSort_perm xs (· ≤ ·)).map (· - 2 ^ p)
  · rw [List.pairwise_map]
    refine (List.pairwise_mergeSort' (· ≤ ·) xs).imp ?_
    intro a b hab
    exact Nat.sub_le_sub_right hab (2 ^ p)

/-- Headline correctness theorem for repaired Algorithm 2 (`main.tex:225`):
for every list `keys` of `p`-bit keys and every valid index `idx < keys.length`,
`getItem p (FractalTrie.build p p keys) idx` returns the exact `idx`-th element
of `keys.mergeSort (· ≤ ·)`. -/
theorem getItem_build_eq_mergeSort (p : ℕ) (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p)
    (idx : ℕ) (hidx : idx < keys.length) :
    getItem p (FractalTrie.build p p keys) idx =
      (keys.mergeSort (· ≤ ·))[idx]'(by simpa [List.length_mergeSort] using hidx) := by
  induction p generalizing keys idx with
  | zero =>
    have hmem : (keys.mergeSort (· ≤ ·))[idx]'(by simpa [List.length_mergeSort] using hidx) ∈
        keys :=
      (List.mergeSort_perm keys (· ≤ ·)).subset (List.getElem_mem _)
    have hlt := hkeys _ hmem
    simp only [pow_zero] at hlt
    simp only [getItem_zero]
    omega
  | succ p ih =>
    have hne : keys ≠ [] := by
      intro h
      subst h
      simp at hidx
    set L := keys.filter (fun k => !k.testBit p)
    set R := keys.filter (fun k => k.testBit p)
    have hLkeys : ∀ k ∈ L, k < 2 ^ p := by
      intro k hk
      rw [List.mem_filter] at hk
      exact (testBit_top_eq_false_iff (hkeys k hk.1)).mp (by simpa using hk.2)
    have hRlo : ∀ k ∈ R, 2 ^ p ≤ k := by
      intro k hk
      rw [List.mem_filter] at hk
      exact (testBit_top_eq_true_iff (hkeys k hk.1)).mp hk.2
    have hRhi : ∀ k ∈ R, k < 2 ^ (p + 1) := by
      intro k hk
      rw [List.mem_filter] at hk
      exact hkeys k hk.1
    have hRsub : ∀ k ∈ R.map (· - 2 ^ p), k < 2 ^ p := by
      intro k hk
      rw [List.mem_map] at hk
      rcases hk with ⟨x, hx, rfl⟩
      have hxhi := hRhi x hx
      rw [Nat.pow_succ'] at hxhi
      omega
    have hlenSum : L.length + R.length = keys.length :=
      length_filter_not_add_length_filter (fun k => k.testBit p) keys
    have hsplit := mergeSort_split_bit hkeys
    rw [FractalTrie.build_succ_succ_of_ne_nil p p hne]
    unfold getItem
    rw [FractalTrie.rootCount_build]
    have hidxLR : idx < (L.mergeSort (· ≤ ·) ++ R.mergeSort (· ≤ ·)).length := by
      simp only [List.length_append, List.length_mergeSort]
      omega
    have heq :
        (keys.mergeSort (· ≤ ·))[idx]'(by simpa [List.length_mergeSort] using hidx) =
          (L.mergeSort (· ≤ ·) ++ R.mergeSort (· ≤ ·))[idx]'hidxLR := by
      simp only [hsplit]
      rfl
    by_cases hlt : idx < (keys.filter (fun k => !k.testBit p)).length
    · simp only [hlt, ↓reduceIte]
      have hgetL := ih L hLkeys idx hlt
      rw [hgetL]
      have hidxL : idx < (L.mergeSort (· ≤ ·)).length := by
        simpa [List.length_mergeSort] using hlt
      rw [heq, List.getElem_append_left hidxL]
    · simp only [hlt, ↓reduceIte]
      have hge : L.length ≤ idx := Nat.le_of_not_lt hlt
      have hidxR : idx - L.length < R.length := by omega
      have hidxRmap : idx - L.length < (R.map (· - 2 ^ p)).length := by
        simpa using hidxR
      rw [← FractalTrie.build_map_sub_two_pow (le_refl p) hRlo hRhi]
      rw [ih (R.map (· - 2 ^ p)) hRsub (idx - L.length) hidxRmap]
      have hms := mergeSort_map_sub_two_pow p R
      have hlenL : (L.mergeSort (· ≤ ·)).length = L.length := List.length_mergeSort _
      rw [heq, List.getElem_append_right (by omega)]
      simp only [hlenL]
      have hsubEq :
          ((R.map (· - 2 ^ p)).mergeSort (· ≤ ·))[idx - L.length]'(by
            simpa [List.length_mergeSort] using hidxRmap) =
            (R.mergeSort (· ≤ ·))[idx - L.length]'(by
              simpa [List.length_mergeSort] using hidxR) - 2 ^ p := by
        simp [hms]
      rw [hsubEq]
      have hmemR : (R.mergeSort (· ≤ ·))[idx - L.length]'(by
          simpa [List.length_mergeSort] using hidxR) ∈ R :=
        (List.mergeSort_perm R (· ≤ ·)).subset (List.getElem_mem _)
      have hgeR := hRlo _ hmemR
      omega

/-- Extracting all `n` indices from the depth-`p` histogram trie equals
`keys.mergeSort (· ≤ ·)`. -/
theorem trieSort_eq_mergeSort (p : ℕ) (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) :
    trieSort p keys = keys.mergeSort (· ≤ ·) := by
  apply List.ext_getElem
  · simp [trieSort, List.length_mergeSort]
  · intro i hi₁ hi₂
    have hi : i < keys.length := by simpa [trieSort] using hi₁
    simp only [trieSort, List.getElem_ofFn]
    exact getItem_build_eq_mergeSort p keys hkeys i hi

/-- `trieSort` returns a permutation of the input keys. -/
theorem trieSort_perm (p : ℕ) (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) :
    (trieSort p keys).Perm keys := by
  rw [trieSort_eq_mergeSort p keys hkeys]
  exact List.mergeSort_perm keys (· ≤ ·)

/-- `trieSort` returns keys in ascending numeric order. -/
theorem trieSort_sorted (p : ℕ) (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) :
    (trieSort p keys).Pairwise (· ≤ ·) := by
  rw [trieSort_eq_mergeSort p keys hkeys]
  exact List.pairwise_mergeSort' (· ≤ ·) keys

/-! ### Algorithm 3 (`GetIndex`, `main.tex:253-272`): Repaired Rank Lookup & Round-Trip -/

/-- Repaired Algorithm 3 (`getIndex`, faithful to the $O(p)$ rank lookup prose at `main.tex:250`):
descends the depth-`p` MSB-first histogram trie along the bits of `key`, accumulating
`left.rootCount` whenever descending into the right (`bit = 1`) subtree. -/
def getIndex : ℕ → FractalTrie → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, .empty, _ => 0
  | d + 1, .node _ l r, key =>
    if key.testBit d then
      l.rootCount + getIndex d r key
    else
      getIndex d l key

/-- Cost-tracked version of repaired Algorithm 3 using `Cslib.Algorithms.Lean.TimeM`
(`main.tex:250`). -/
def getIndexM : ℕ → FractalTrie → ℕ → TimeM ℕ ℕ
  | 0, _, _ => pure 0
  | _ + 1, .empty, _ => pure 0
  | d + 1, .node _ l r, key => do
    TimeM.tick 1
    if key.testBit d then
      let idx ← getIndexM d r key
      pure (l.rootCount + idx)
    else
      getIndexM d l key

/-- `getIndexM` returns the same starting rank as `getIndex`. -/
theorem getIndexM_ret (d : ℕ) (t : FractalTrie) (key : ℕ) :
    (getIndexM d t key).ret = getIndex d t key := by
  induction d generalizing t key with
  | zero => simp [getIndexM, getIndex]
  | succ d ih =>
    cases t with
    | empty => simp [getIndexM, getIndex]
    | node c l r =>
      unfold getIndexM getIndex
      split
      · simp [TimeM.ret_bind, ih]
      · simp [TimeM.ret_bind, ih]

/-- Latency of `getIndexM` is bounded by `p` ($O(p)$ lookup, `main.tex:250`). -/
theorem getIndexM_time_le (p : ℕ) (t : FractalTrie) (key : ℕ) :
    (getIndexM p t key).time ≤ p := by
  induction p generalizing t key with
  | zero => simp [getIndexM]
  | succ d ih =>
    cases t with
    | empty => simp [getIndexM]
    | node c l r =>
      unfold getIndexM
      split
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        have h := ih r key
        omega
      · simp only [TimeM.time_bind, TimeM.time_tick]
        have h := ih l key
        omega

private theorem getIndex_congr_bits (d : ℕ) (t : FractalTrie) {v₁ v₂ : ℕ}
    (hbit : ∀ j < d, v₁.testBit j = v₂.testBit j) :
    getIndex d t v₁ = getIndex d t v₂ := by
  induction d generalizing t with
  | zero => rfl
  | succ d' ih =>
    cases t with
    | empty => rfl
    | node c l r =>
      unfold getIndex
      rw [hbit d' (Nat.lt_succ_self d')]
      split
      · rw [ih r (fun j hj => hbit j (Nat.lt_succ_of_lt hj))]
      · rw [ih l (fun j hj => hbit j (Nat.lt_succ_of_lt hj))]

private theorem getIndex_sub_two_pow (d : ℕ) (t : FractalTrie) {v : ℕ}
    (hlo : 2 ^ d ≤ v) (hhi : v < 2 ^ (d + 1)) :
    getIndex d t (v - 2 ^ d) = getIndex d t v := by
  have hmod : v % 2 ^ d = v - 2 ^ d := by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ']; omega
    have hlt : v - 2 ^ d < 2 ^ d := by omega
    have hsplit : v = (v - 2 ^ d) + 2 ^ d * 1 := by omega
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  apply getIndex_congr_bits
  intro j hj
  rw [← hmod, Nat.testBit_mod_two_pow]
  simp [hj]

/-- Exact rank theorem for repaired Algorithm 3 (`main.tex:250`):
for `p`-bit keys and any target key `v < 2 ^ p`, `getIndex p (build p p keys) v` equals
the number of input keys strictly smaller than `v`. -/
theorem getIndex_build_eq_count_lt (p : ℕ) (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p)
    (v : ℕ) (hv : v < 2 ^ p) :
    getIndex p (FractalTrie.build p p keys) v =
      (keys.filter (fun k => decide (k < v))).length := by
  induction p generalizing keys v with
  | zero =>
    simp only [pow_zero] at hv
    have hv0 : v = 0 := by omega
    subst hv0
    simp [getIndex]
  | succ p ih =>
    by_cases hne : keys = []
    · subst hne
      simp [getIndex]
    · set L := keys.filter (fun k => !k.testBit p)
      set R := keys.filter (fun k => k.testBit p)
      have hLkeys : ∀ k ∈ L, k < 2 ^ p := by
        intro k hk
        rw [List.mem_filter] at hk
        exact (testBit_top_eq_false_iff (hkeys k hk.1)).mp (by simpa using hk.2)
      have hRlo : ∀ k ∈ R, 2 ^ p ≤ k := by
        intro k hk
        rw [List.mem_filter] at hk
        exact (testBit_top_eq_true_iff (hkeys k hk.1)).mp hk.2
      have hRhi : ∀ k ∈ R, k < 2 ^ (p + 1) := by
        intro k hk
        rw [List.mem_filter] at hk
        exact hkeys k hk.1
      have hRsub : ∀ k ∈ R.map (· - 2 ^ p), k < 2 ^ p := by
        intro k hk
        rw [List.mem_map] at hk
        rcases hk with ⟨x, hx, rfl⟩
        have hxhi := hRhi x hx
        rw [Nat.pow_succ'] at hxhi
        omega
      have hperm := perm_filter_not_append_filter (fun k => k.testBit p) keys
      have hfiltLen :
          (keys.filter (fun k => decide (k < v))).length =
            (L.filter (fun k => decide (k < v))).length +
              (R.filter (fun k => decide (k < v))).length := by
        have hfp := (hperm.filter (fun k => decide (k < v))).length_eq
        rw [List.filter_append, List.length_append] at hfp
        exact hfp.symm
      rw [FractalTrie.build_succ_succ_of_ne_nil p p hne]
      unfold getIndex
      rw [FractalTrie.rootCount_build, hfiltLen]
      cases hbit : v.testBit p with
      | true =>
        simp only [↓reduceIte]
        have hvlo : 2 ^ p ≤ v := (testBit_top_eq_true_iff hv).mp hbit
        have hvsub : v - 2 ^ p < 2 ^ p := by
          rw [Nat.pow_succ'] at hv
          omega
        have hLall : L.filter (fun k => decide (k < v)) = L := by
          rw [List.filter_eq_self]
          intro k hk
          have hklt := hLkeys k hk
          simp only [decide_eq_true_eq]
          omega
        rw [hLall, ← FractalTrie.build_map_sub_two_pow (le_refl p) hRlo hRhi]
        rw [← getIndex_sub_two_pow p _ hvlo hv, ih (R.map (· - 2 ^ p)) hRsub (v - 2 ^ p) hvsub]
        congr 1
        rw [List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro k hk
        have hklo := hRlo k hk
        simp only [Function.comp_apply, decide_eq_decide]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hvlt : v < 2 ^ p := (testBit_top_eq_false_iff hv).mp hbit
        have hRnone : R.filter (fun k => decide (k < v)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k hk
          have hklo := hRlo k hk
          simp only [decide_eq_true_eq]
          omega
        rw [hRnone, List.length_nil, add_zero]
        exact ih L hLkeys v hvlt

private theorem count_lt_sorted_eq_getElem_lt {xs : List ℕ} (hsort : xs.Pairwise (· ≤ ·))
    {v : ℕ} (hv : v ∈ xs) :
    let idx := (xs.filter (fun k => decide (k < v))).length
    ∃ hidx : idx < xs.length, xs[idx]'hidx = v := by
  induction xs with
  | nil => cases hv
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    rcases hsort with ⟨ha, hrest⟩
    rcases List.mem_cons.mp hv with rfl | hvrest
    · have hnone : (v :: rest).filter (fun k => decide (k < v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hk with rfl | hk'
        · omega
        · have := ha k hk'
          omega
      refine ⟨by simp [hnone], ?_⟩
      simp [hnone]
    · have hale : a ≤ v := ha v hvrest
      by_cases heq : a = v
      · subst heq
        have hnone : (a :: rest).filter (fun k => decide (k < a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k hk
          simp only [decide_eq_true_eq]
          rcases List.mem_cons.mp hk with rfl | hk'
          · omega
          · have := ha k hk'
            omega
        refine ⟨by simp [hnone], ?_⟩
        simp [hnone]
      · have halt : a < v := lt_of_le_of_ne hale heq
        rcases ih hrest hvrest with ⟨hidx, hval⟩
        have hfilt :
            ((a :: rest).filter (fun k => decide (k < v))).length =
              (rest.filter (fun k => decide (k < v))).length + 1 := by
          simp [halt]
        refine ⟨by simp only [hfilt, List.length_cons]; omega, ?_⟩
        simp only [hfilt]
        exact hval

/-- Round-trip inversion: for every key `v ∈ keys`, looking up its rank via `getIndex`
and indexing back via `getItem` recovers `v`. -/
theorem getItem_getIndex_eq (p : ℕ) (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p)
    {v : ℕ} (hv : v ∈ keys) :
    getItem p (FractalTrie.build p p keys) (getIndex p (FractalTrie.build p p keys) v) = v := by
  have hvlt : v < 2 ^ p := hkeys v hv
  rw [getIndex_build_eq_count_lt p keys hkeys v hvlt]
  set s := keys.mergeSort (· ≤ ·)
  have hperm : s.Perm keys := List.mergeSort_perm keys (· ≤ ·)
  have hsort : s.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) keys
  have hvs : v ∈ s := hperm.symm.subset hv
  have hfilt : (keys.filter (fun k => decide (k < v))).length =
      (s.filter (fun k => decide (k < v))).length :=
    (hperm.symm.filter _).length_eq
  rcases count_lt_sorted_eq_getElem_lt hsort hvs with ⟨hidx, hget⟩
  have hidx' : (keys.filter (fun k => decide (k < v))).length < keys.length := by
    rw [hfilt, ← hperm.length_eq]
    exact hidx
  rw [getItem_build_eq_mergeSort p keys hkeys _ hidx']
  simpa [s, hfilt] using hget

private theorem sorted_filter_lt_eq_of_nodup {xs : List ℕ} (hsort : xs.Pairwise (· ≤ ·))
    (hnodup : xs.Nodup) {i : ℕ} (hi : i < xs.length) :
    (xs.filter (fun k => decide (k < xs[i]))).length = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    rw [List.nodup_cons] at hnodup
    rcases hsort with ⟨ha, hrest⟩
    rcases hnodup with ⟨hanot, hnodup_rest⟩
    cases i with
    | zero =>
      have hnone : (a :: rest).filter (fun k => decide (k < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hk with rfl | hk'
        · omega
        · have := ha k hk'
          omega
      simp [hnone]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hmem : rest[j] ∈ rest := List.getElem_mem hj
      have hale : a ≤ rest[j] := ha rest[j] hmem
      have hane : a ≠ rest[j] := fun h => hanot (h ▸ hmem)
      have halt : a < rest[j] := lt_of_le_of_ne hale hane
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true halt, ↓reduceIte,
        List.length_cons]
      rw [ih hrest hnodup_rest hj]

/-- On duplicate-free `p`-bit keys, `getIndex` is the exact left inverse of `getItem`. -/
theorem getIndex_getItem_eq_of_nodup (p : ℕ) (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p)
    (hnodup : keys.Nodup) (idx : ℕ) (hidx : idx < keys.length) :
    getIndex p (FractalTrie.build p p keys)
      (getItem p (FractalTrie.build p p keys) idx) = idx := by
  rw [getItem_build_eq_mergeSort p keys hkeys idx hidx]
  set s := keys.mergeSort (· ≤ ·)
  have hperm : s.Perm keys := List.mergeSort_perm keys (· ≤ ·)
  have hsort : s.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) keys
  have hnodup_s : s.Nodup := hperm.nodup_iff.mpr hnodup
  have hidxs : idx < s.length := by simpa [s, List.length_mergeSort] using hidx
  have hvlt : s[idx]'hidxs < 2 ^ p := hkeys _ (hperm.subset (List.getElem_mem hidxs))
  rw [getIndex_build_eq_count_lt p keys hkeys _ hvlt]
  have hfilt : (keys.filter (fun k => decide (k < s[idx]'hidxs))).length =
      (s.filter (fun k => decide (k < s[idx]'hidxs))).length :=
    (hperm.symm.filter _).length_eq
  rw [hfilt]
  exact sorted_filter_lt_eq_of_nodup hsort hnodup_s hidxs

/-! ### Algorithm 4 (`NodeOrTuple`, `main.tex:280-299`): Computable Pointer Guarantees -/

/-- Level-`l` computable addresses occupy the exact dyadic interval `[2 ^ l, 2 ^ (l + 1))`. -/
theorem computableAddress_bounds (path : List Bool) :
    2 ^ path.length ≤ computableAddress path ∧ computableAddress path < 2 ^ (path.length + 1) := by
  rw [computableAddress_eq]
  have hlt := binaryValue_lt_two_pow path
  rw [Nat.pow_succ']
  omega

/-- Computable addresses are globally collision-free across all paths and all levels (§3.6.1). -/
theorem computableAddress_injective : Function.Injective computableAddress := by
  intro u v h
  have hu := computableAddress_bounds u
  have hv := computableAddress_bounds v
  have hlen : u.length = v.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length :=
        Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 ^ (v.length + 1) ≤ 2 ^ u.length :=
        Nat.pow_le_pow_right (by decide) hgt
      omega
  rw [computableAddress_eq, computableAddress_eq, hlen] at h
  have hbv : binaryValue u = binaryValue v := Nat.add_left_cancel h
  exact binaryValue_injective_of_length_eq hlen hbv

/-- All paths up to configurable depth `L_c` fit in an implicit array of size `< 2 ^ (L_c + 1)`. -/
theorem computableAddress_lt_of_length_le {L_c : ℕ} {path : List Bool} (h : path.length ≤ L_c) :
    computableAddress path < 2 ^ (L_c + 1) := by
  have hb := (computableAddress_bounds path).2
  have hpow : 2 ^ (path.length + 1) ≤ 2 ^ (L_c + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h 1)
  omega

/-- Per-node storage in bits under Algorithm 4 (`main.tex:281`):
computable-address levels `l ≤ L_c` store only the `w_c`-bit counter, eliminating explicit
identifier bits `w_i` and two child pointers `2 * w_r`. -/
def nodeBitWidth (L_c l w_c w_i w_r : ℕ) : ℕ :=
  if l ≤ L_c then w_c else w_c + w_i + 2 * w_r

/-- Exact per-node bit savings of computable pointer storage at levels `l ≤ L_c` (§3.6.1). -/
theorem computable_pointer_bit_savings {L_c l : ℕ} (hl : l ≤ L_c) (w_c w_i w_r : ℕ) :
    nodeBitWidth L_c l w_c w_i w_r + (w_i + 2 * w_r) = w_c + w_i + 2 * w_r := by
  simp [nodeBitWidth, hl]
  omega

/-- Unconditional non-degenerate joint witness for `FractalTrie.build`, `IsWellFormed`,
`trieSort`, `getItem`, `getIndex`, and `fractalRMW_time` at precision `p = 4` on the
4-key input `[13, 2, 9, 5]`. -/
theorem histogramOps_nondegenerate_witness :
    let keys := [13, 2, 9, 5]
    let t := FractalTrie.build 4 4 keys
    t.IsWellFormed 4 ∧
      trieSort 4 keys = [2, 5, 9, 13] ∧
      getIndex 4 t 9 = 2 ∧
      getItem 4 t 2 = 9 ∧
      (FractalTrie.insertPathM (keyPathMSB 4 (pathDepth 4 keys.length) 13) 1 .empty).time = 2 := by
  have hkeys : ∀ k ∈ ([13, 2, 9, 5] : List ℕ), k < 2 ^ 4 := by decide
  have hsortEq : ([13, 2, 9, 5].mergeSort (· ≤ ·)) = [2, 5, 9, 13] := by
    have hsort₁ : ([13, 2, 9, 5].mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
      List.pairwise_mergeSort' (· ≤ ·) _
    have hsort₂ : ([2, 5, 9, 13] : List ℕ).Pairwise (· ≤ ·) := by decide
    have hperm : ([13, 2, 9, 5].mergeSort (· ≤ ·)).Perm [2, 5, 9, 13] :=
      (List.mergeSort_perm [13, 2, 9, 5] (· ≤ ·)).trans (by decide)
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ hle hge => le_antisymm hle hge) hsort₁ hsort₂ hperm
  refine ⟨FractalTrie.isWellFormed_build 4 4 [13, 2, 9, 5], ?_, ?_, ?_, ?_⟩
  · rw [trieSort_eq_mergeSort 4 [13, 2, 9, 5] hkeys, hsortEq]
  · rw [getIndex_build_eq_count_lt 4 [13, 2, 9, 5] hkeys 9 (by decide)]
    decide
  · rw [getItem_build_eq_mergeSort 4 [13, 2, 9, 5] hkeys 2 (by decide)]
    simp [hsortEq]
  · rw [fractalRMW_time, pathDepth_eq]
    have hclog : Nat.clog 2 4 = 2 := Nat.clog_pow 2 2 (by decide : 1 < 2)
    simp [hclog]

end Papers.arxiv_2605_10390

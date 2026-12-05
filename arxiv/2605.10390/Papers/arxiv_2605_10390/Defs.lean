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
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FractalSortCPU: Core Definitions and Sparse Histogram Trie

Core mathematical carriers for Michael Dang'ana,
*FractalSortCPU: Bandwidth-Efficient Compressed Radix Sort on CPU* (`arXiv:2605.10390`).

## Main definitions

- `Papers.arxiv_2605_10390.pathDepth`: Fractal RMW path depth
  $L = \min(p, \lceil \log_2 n \rceil)$ (§3.2.1, `main.tex:177`).
- `Papers.arxiv_2605_10390.keyBitMSB` and `Papers.arxiv_2605_10390.keyPathMSB`:
  MSB-first bit extraction and length-$d$ trie paths for $p$-bit keys.
- `Papers.arxiv_2605_10390.bitReverse`: $w$-bit reversal defined via
  `Cslib.BitString.binaryValue` and `Cslib.BitString.lowBits` (§3.7.3, `main.tex:353,358`).
- `Papers.arxiv_2605_10390.FractalTrie`: sparse binary tree histogram carrier with
  counter insertion (`insertPath`, cost-tracked `insertPathM`), pointwise tree merge
  (`merge`), batch construction (`build`), level counts, and node counts (§1, §3.1–§3.4).
- `Papers.arxiv_2605_10390.CompactNode`, `Papers.arxiv_2605_10390.nodeOrTuple`,
  and `Papers.arxiv_2605_10390.computableAddress`: computable pointer storage and
  implicit heap addressing for Algorithm 4 (§3.6.1, `main.tex:280-299`).

## Scope

All definitions and theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2605_10390

open Cslib.Algorithms.Lean
open Cslib.BitString

/-! ### Key Bit Addressing and Bit Reversal -/

/-- Fractal RMW traversal depth $L = \min(p, \lceil \log_2 n \rceil)$ for $p$-bit keys
and a batch of $n$ inputs (§3.2.1, `main.tex:177`). -/
def pathDepth (p n : ℕ) : ℕ :=
  min p (Nat.clog 2 n)

/-- The `l`-th most-significant bit (0-indexed from the MSB) of a `p`-bit key `k`. -/
def keyBitMSB (p l k : ℕ) : Bool :=
  k.testBit (p - 1 - l)

/-- The length-`d` MSB-first bit prefix of a `p`-bit key `k`. -/
def keyPathMSB (p d k : ℕ) : List Bool :=
  List.ofFn (fun i : Fin d => keyBitMSB p i.val k)

/-- Bit reversal of the lowest `w` bits of `x`, defined directly using
`Cslib.BitString.binaryValue` and `Cslib.BitString.lowBits` (§3.7.3, `main.tex:353,358`). -/
def bitReverse (w x : ℕ) : ℕ :=
  binaryValue (lowBits w x)

/-- `pathDepth` is bounded above by the key bit-precision `p`. -/
@[simp]
theorem pathDepth_le_precision (p n : ℕ) : pathDepth p n ≤ p := by
  exact Nat.min_le_left _ _

/-- `pathDepth` is bounded above by `⌈log₂ n⌉`. -/
@[simp]
theorem pathDepth_le_clog (p n : ℕ) : pathDepth p n ≤ Nat.clog 2 n := by
  exact Nat.min_le_right _ _

/-- Unfolding equation for `pathDepth`. -/
theorem pathDepth_eq (p n : ℕ) : pathDepth p n = min p (Nat.clog 2 n) := by
  rfl

/-- Leading bit of a `(p + 1)`-bit key is `testBit p`. -/
@[simp]
theorem keyBitMSB_zero_succ (p k : ℕ) : keyBitMSB (p + 1) 0 k = k.testBit p := by
  simp [keyBitMSB]

/-- Shifting both precision and MSB bit index by `1` preserves `keyBitMSB`. -/
@[simp]
theorem keyBitMSB_succ_succ (p l k : ℕ) :
    keyBitMSB (p + 1) (l + 1) k = keyBitMSB p l k := by
  unfold keyBitMSB
  congr 1
  omega

/-- Lower indices of a `(p + 1)`-bit key agree with `k / 2` at precision `p`. -/
@[simp]
theorem keyBitMSB_castSucc (p l k : ℕ) (hl : l < p) :
    keyBitMSB (p + 1) l k = keyBitMSB p l (k / 2) := by
  unfold keyBitMSB
  have hsub : p + 1 - 1 - l = (p - 1 - l) + 1 := by omega
  rw [hsub, Nat.testBit_succ]

/-- The final bit of a `(p + 1)`-bit key is its LSB `testBit 0`. -/
@[simp]
theorem keyBitMSB_last (p k : ℕ) : keyBitMSB (p + 1) p k = k.testBit 0 := by
  unfold keyBitMSB
  have hsub : p + 1 - 1 - p = 0 := by omega
  rw [hsub]

/-- Length of `keyPathMSB p d k` is `d`. -/
@[simp]
theorem length_keyPathMSB (p d k : ℕ) : (keyPathMSB p d k).length = d := by
  simp [keyPathMSB]

/-- Zero-length MSB path is empty. -/
@[simp]
theorem keyPathMSB_zero (p k : ℕ) : keyPathMSB p 0 k = [] := by
  simp [keyPathMSB]

/-- Cons decomposition of `keyPathMSB (p + 1) (d + 1) k` splitting off bit `p`. -/
theorem keyPathMSB_succ_succ (p d k : ℕ) :
    keyPathMSB (p + 1) (d + 1) k = k.testBit p :: keyPathMSB p d k := by
  simp [keyPathMSB, List.ofFn_succ]

/-- Snoc decomposition of `keyPathMSB (p + 1) (p + 1) k` splitting off the LSB. -/
theorem keyPathMSB_succ_snoc (p k : ℕ) :
    keyPathMSB (p + 1) (p + 1) k = keyPathMSB p p (k / 2) ++ [k.testBit 0] := by
  rw [keyPathMSB, List.ofFn_succ', List.concat_eq_append]
  congr 1
  · unfold keyPathMSB
    congr 1
    funext i
    exact keyBitMSB_castSucc p i.val k i.isLt
  · simp [keyBitMSB_last]

/-- Reducing `k` modulo `2 ^ p` does not change its length-`d` MSB path when `d ≤ p`. -/
theorem keyPathMSB_mod_two_pow {p d k : ℕ} (hd : d ≤ p) :
    keyPathMSB p d (k % 2 ^ p) = keyPathMSB p d k := by
  unfold keyPathMSB keyBitMSB
  congr 1
  funext i
  have hi : p - 1 - i.val < p := by omega
  exact Nat.testBit_mod_two_pow k p (p - 1 - i.val) |>.trans (by simp [hi])

/-- Subtracting `2 ^ p` from a key in `[2 ^ p, 2 ^ (p + 1))` preserves its lower-`p` MSB path. -/
theorem keyPathMSB_sub_two_pow {p d k : ℕ} (hd : d ≤ p) (hlo : 2 ^ p ≤ k)
    (hhi : k < 2 ^ (p + 1)) : keyPathMSB p d (k - 2 ^ p) = keyPathMSB p d k := by
  have hmod : k % 2 ^ p = k - 2 ^ p := by
    have hpow : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
    have hlt : k - 2 ^ p < 2 ^ p := by omega
    have hsplit : k = (k - 2 ^ p) + 2 ^ p * 1 := by omega
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [← hmod]
  exact keyPathMSB_mod_two_pow hd

/-- Interpreting the full length-`p` MSB path via `Cslib.BitString.binaryValue` recovers
`k % 2 ^ p`. -/
theorem binaryValue_keyPathMSB (p k : ℕ) :
    binaryValue (keyPathMSB p p k) = k % 2 ^ p := by
  induction p generalizing k with
  | zero =>
    simp [keyPathMSB, binaryValue, Nat.mod_one]
  | succ p ih =>
    rw [keyPathMSB_succ_snoc, binaryValue_snoc, ih (k / 2)]
    have hbit : (k.testBit 0).toNat = k % 2 := by
      rw [Nat.testBit_zero]
      cases h : decide (k % 2 = 1) <;> simp_all
    rw [hbit, Nat.pow_succ']
    have hmod : k % (2 * 2 ^ p) = 2 * ((k / 2) % 2 ^ p) + k % 2 := by
      have h1 := Nat.div_add_mod k 2
      have h2 := Nat.div_add_mod (k / 2) (2 ^ p)
      have hlt : 2 * ((k / 2) % 2 ^ p) + k % 2 < 2 * 2 ^ p := by
        have := Nat.mod_lt (k / 2) (Nat.two_pow_pos p)
        have := Nat.mod_lt k (by decide : 0 < 2)
        omega
      have hdecomp :
          k = (2 * ((k / 2) % 2 ^ p) + k % 2) + (2 * 2 ^ p) * ((k / 2) / 2 ^ p) := by
        linarith
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    exact hmod.symm

/-- For `k < 2 ^ p`, `binaryValue (keyPathMSB p p k) = k`. -/
theorem binaryValue_keyPathMSB_of_lt {p k : ℕ} (hk : k < 2 ^ p) :
    binaryValue (keyPathMSB p p k) = k := by
  rw [binaryValue_keyPathMSB, Nat.mod_eq_of_lt hk]

/-- Full length-`p` MSB paths uniquely identify `p`-bit keys. -/
theorem keyPathMSB_inj {p k₁ k₂ : ℕ} (hk₁ : k₁ < 2 ^ p) (hk₂ : k₂ < 2 ^ p)
    (h : keyPathMSB p p k₁ = keyPathMSB p p k₂) : k₁ = k₂ := by
  have hb := congrArg binaryValue h
  rwa [binaryValue_keyPathMSB_of_lt hk₁, binaryValue_keyPathMSB_of_lt hk₂] at hb

/-- For a `(p + 1)`-bit key `k`, bit `p` is `false` iff `k < 2 ^ p`. -/
theorem testBit_top_eq_false_iff {p k : ℕ} (hk : k < 2 ^ (p + 1)) :
    k.testBit p = false ↔ k < 2 ^ p := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : k / 2 ^ p < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)]
    rw [Nat.pow_succ'] at hk
    linarith
  constructor
  · intro h
    rw [decide_eq_false_iff_not] at h
    have hz : k / 2 ^ p = 0 := by
      generalize hq : k / 2 ^ p = q at hdiv h
      omega
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos p)).mp hz
  · intro hlt
    have hz : k / 2 ^ p = 0 := Nat.div_eq_of_lt hlt
    simp [hz]

/-- For a `(p + 1)`-bit key `k`, bit `p` is `true` iff `2 ^ p ≤ k`. -/
theorem testBit_top_eq_true_iff {p k : ℕ} (hk : k < 2 ^ (p + 1)) :
    k.testBit p = true ↔ 2 ^ p ≤ k := by
  have h := testBit_top_eq_false_iff hk
  cases hb : k.testBit p with
  | false =>
    simp only [Bool.false_eq_true, false_iff, not_le]
    exact h.mp hb
  | true =>
    simp only [true_iff]
    by_contra hlt
    have hfalse := h.mpr (Nat.lt_of_not_ge hlt)
    rw [hb] at hfalse
    cases hfalse

/-- Characterization of `bitReverse` via `Cslib.BitString.binaryValue` and `lowBits`. -/
theorem bitReverse_eq (w x : ℕ) : bitReverse w x = binaryValue (lowBits w x) := by
  rfl

/-- Every `w`-bit reversal lies strictly below `2 ^ w`. -/
theorem bitReverse_lt (w x : ℕ) : bitReverse w x < 2 ^ w := by
  unfold bitReverse
  simpa [length_lowBits] using binaryValue_lt_two_pow (lowBits w x)

/-- Zero-width bit reversal is `0`. -/
@[simp]
theorem bitReverse_zero_width (x : ℕ) : bitReverse 0 x = 0 := by
  simp [bitReverse, lowBits, binaryValue]

/-- `bitReverse w` depends only on the lowest `w` bits. -/
theorem bitReverse_mod_two_pow (w x : ℕ) : bitReverse w (x % 2 ^ w) = bitReverse w x := by
  simp [bitReverse, lowBits_mod_two_pow]

/-- Low `w` bits of `bitReverse w x` are the exact reverse of `lowBits w x`. -/
theorem lowBits_bitReverse (w x : ℕ) : lowBits w (bitReverse w x) = (lowBits w x).reverse := by
  unfold bitReverse
  have hlen : (lowBits w x).reverse.length = w := by simp [length_lowBits]
  have hval : binaryValue (lowBits w x) = lsbValue (lowBits w x).reverse := by
    rw [lsbValue_eq_binaryValue_reverse, List.reverse_reverse]
  rw [hval]
  have h := lowBits_lsbValue (lowBits w x).reverse
  rwa [hlen] at h

/-- Double `w`-bit reversal reduces modulo `2 ^ w`. -/
theorem bitReverse_bitReverse_mod (w x : ℕ) : bitReverse w (bitReverse w x) = x % 2 ^ w := by
  unfold bitReverse
  have h1 : lowBits w (binaryValue (lowBits w x)) = (lowBits w x).reverse :=
    lowBits_bitReverse w x
  rw [h1, ← lsbValue_eq_binaryValue_reverse, ← lowBits_mod_two_pow]
  exact lsbValue_lowBits (Nat.mod_lt x (Nat.two_pow_pos w))

/-- On `w`-bit integers (`x < 2 ^ w`), `bitReverse w` is an exact involution. -/
theorem bitReverse_bitReverse {w x : ℕ} (hx : x < 2 ^ w) :
    bitReverse w (bitReverse w x) = x := by
  rw [bitReverse_bitReverse_mod, Nat.mod_eq_of_lt hx]

/-- Bit `i < w` of `bitReverse w x` equals bit `w - 1 - i` of `x`. -/
theorem testBit_bitReverse {w x i : ℕ} (hi : i < w) :
    (bitReverse w x).testBit i = x.testBit (w - 1 - i) := by
  have h := congrArg (fun l => l[i]?) (lowBits_bitReverse w x)
  rw [lowBits_eq_ofFn, lowBits_eq_ofFn] at h
  have hL : (List.ofFn (fun j : Fin w => (bitReverse w x).testBit j.val))[i]? =
      some ((bitReverse w x).testBit i) := by
    simp [hi]
  have hR : (List.ofFn (fun j : Fin w => x.testBit j.val)).reverse[i]? =
      some (x.testBit (w - 1 - i)) := by
    have hlen : (List.ofFn (fun j : Fin w => x.testBit j.val)).reverse.length = w := by
      simp
    rw [List.getElem?_eq_getElem (by omega)]
    rw [List.getElem_reverse]
    simp
  rw [hL, hR] at h
  exact Option.some.inj h

/-- Bits at index `i ≥ w` of `bitReverse w x` are zero. -/
theorem testBit_bitReverse_of_ge {w x i : ℕ} (hi : w ≤ i) :
    (bitReverse w x).testBit i = false := by
  have hlt : bitReverse w x < 2 ^ i :=
    lt_of_lt_of_le (bitReverse_lt w x) (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_lt_two_pow hlt

/-- Bit reversal of `0` is `0` at every width. -/
theorem bitReverse_zero (w : ℕ) : bitReverse w 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [testBit_bitReverse hi]
    simp
  · rw [testBit_bitReverse_of_ge (Nat.le_of_not_lt hi)]
    simp

/-- `bitReverse w` is injective on `[0, 2 ^ w)`. -/
theorem bitReverse_eq_of_lt_two_pow {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : bitReverse w x = bitReverse w y) : x = y := by
  have h' := congrArg (bitReverse w) h
  rwa [bitReverse_bitReverse hx, bitReverse_bitReverse hy] at h'

/-! ### Sparse Binary Histogram Trie (`FractalTrie`) -/

/-- Sparse binary histogram trie storing key-prefix counters (§1, §3.1–§3.4, `main.tex:117`).
Left edges correspond to bit `0` (`false`) and right edges to bit `1` (`true`). -/
inductive FractalTrie where
  | empty : FractalTrie
  | node (counter : ℕ) (left right : FractalTrie) : FractalTrie
  deriving DecidableEq, Repr

namespace FractalTrie

/-- Counter stored at the root of a histogram trie (`0` for an empty trie). -/
def rootCount : FractalTrie → ℕ
  | empty => 0
  | node c _ _ => c

/-- Total number of allocated nodes in a sparse histogram trie. -/
def nodeCount : FractalTrie → ℕ
  | empty => 0
  | node _ l r => 1 + l.nodeCount + r.nodeCount

/-- Maximum root-to-leaf node depth of a sparse histogram trie (`0` for empty). -/
def height : FractalTrie → ℕ
  | empty => 0
  | node _ l r => 1 + max l.height r.height

/-- Counter at the node addressed by bit-path `path` (`0` if unallocated). -/
def countAt : FractalTrie → List Bool → ℕ
  | empty, _ => 0
  | node c _ _, [] => c
  | node _ l _, false :: rest => l.countAt rest
  | node _ _ r, true :: rest => r.countAt rest

/-- Number of allocated nodes at level `l` (root is level `0`). -/
def activeAtLevel : FractalTrie → ℕ → ℕ
  | empty, _ => 0
  | node _ _ _, 0 => 1
  | node _ l r, l' + 1 => l.activeAtLevel l' + r.activeAtLevel l'

/-- Sum of counters across all allocated nodes at level `l`. -/
def levelSum : FractalTrie → ℕ → ℕ
  | empty, _ => 0
  | node c _ _, 0 => c
  | node _ l r, l' + 1 => l.levelSum l' + r.levelSum l'

/-- Functional Fractal RMW path insertion (repaired Algorithm 1, §3.2.1 & §3.4.1):
increments every node along `path` (from root through depth `path.length`) by `w`,
initializing newly allocated child nodes cleanly to `0` prior to adding `w`. -/
def insertPath : List Bool → ℕ → FractalTrie → FractalTrie
  | [], w, empty => node w empty empty
  | [], w, node c l r => node (c + w) l r
  | false :: rest, w, empty => node w (insertPath rest w empty) empty
  | false :: rest, w, node c l r => node (c + w) (insertPath rest w l) r
  | true :: rest, w, empty => node w empty (insertPath rest w empty)
  | true :: rest, w, node c l r => node (c + w) l (insertPath rest w r)

/-- Cost-tracked Fractal RMW path insertion using `Cslib.Algorithms.Lean.TimeM`
(§3.2.1, `main.tex:177`): charges `1` Atomic RMW operation per level bit descent
along `path`, totaling `path.length` child RMW operations. -/
def insertPathM : List Bool → ℕ → FractalTrie → TimeM ℕ FractalTrie
  | [], w, empty => pure (node w empty empty)
  | [], w, node c l r => pure (node (c + w) l r)
  | false :: rest, w, empty => do
    TimeM.tick 1
    let l' ← insertPathM rest w empty
    pure (node w l' empty)
  | false :: rest, w, node c l r => do
    TimeM.tick 1
    let l' ← insertPathM rest w l
    pure (node (c + w) l' r)
  | true :: rest, w, empty => do
    TimeM.tick 1
    let r' ← insertPathM rest w empty
    pure (node w empty r')
  | true :: rest, w, node c l r => do
    TimeM.tick 1
    let r' ← insertPathM rest w r
    pure (node (c + w) l r')

/-- Pointwise merge of two sparse histogram tries (local-to-global CPU merge,
§3.1.1 & §3.2, `main.tex:171,174`). -/
def merge : FractalTrie → FractalTrie → FractalTrie
  | empty, t => t
  | t, empty => t
  | node c₁ l₁ r₁, node c₂ l₂ r₂ => node (c₁ + c₂) (merge l₁ l₂) (merge r₁ r₂)

/-- Build a depth-`d` sparse histogram trie from a list of `p`-bit keys using MSB-first paths. -/
def build (p d : ℕ) (keys : List ℕ) : FractalTrie :=
  keys.foldl (fun t k => insertPath (keyPathMSB p d k) 1 t) empty

@[simp] theorem rootCount_empty : rootCount empty = 0 := by rfl
@[simp] theorem rootCount_node (c : ℕ) (l r : FractalTrie) : rootCount (node c l r) = c := by rfl

@[simp] theorem nodeCount_empty : nodeCount empty = 0 := by rfl
@[simp] theorem nodeCount_node (c : ℕ) (l r : FractalTrie) :
    nodeCount (node c l r) = 1 + l.nodeCount + r.nodeCount := by rfl

@[simp] theorem height_empty : height empty = 0 := by rfl
@[simp] theorem height_node (c : ℕ) (l r : FractalTrie) :
    height (node c l r) = 1 + max l.height r.height := by rfl

@[simp] theorem countAt_empty (path : List Bool) : countAt empty path = 0 := by rfl
@[simp] theorem countAt_node_nil (c : ℕ) (l r : FractalTrie) :
    countAt (node c l r) [] = c := by rfl
@[simp] theorem countAt_node_cons_false (c : ℕ) (l r : FractalTrie) (rest : List Bool) :
    countAt (node c l r) (false :: rest) = l.countAt rest := by rfl
@[simp] theorem countAt_node_cons_true (c : ℕ) (l r : FractalTrie) (rest : List Bool) :
    countAt (node c l r) (true :: rest) = r.countAt rest := by rfl

/-- The counter at the empty path `[]` equals `rootCount`. -/
theorem countAt_nil (t : FractalTrie) : t.countAt [] = t.rootCount := by
  cases t <;> rfl

@[simp] theorem activeAtLevel_empty (l : ℕ) : activeAtLevel empty l = 0 := by rfl
@[simp] theorem activeAtLevel_node_zero (c : ℕ) (l r : FractalTrie) :
    activeAtLevel (node c l r) 0 = 1 := by rfl
@[simp] theorem activeAtLevel_node_succ (c : ℕ) (l r : FractalTrie) (d : ℕ) :
    activeAtLevel (node c l r) (d + 1) = l.activeAtLevel d + r.activeAtLevel d := by rfl

@[simp] theorem levelSum_empty (l : ℕ) : levelSum empty l = 0 := by rfl
@[simp] theorem levelSum_node_zero (c : ℕ) (l r : FractalTrie) :
    levelSum (node c l r) 0 = c := by rfl
@[simp] theorem levelSum_node_succ (c : ℕ) (l r : FractalTrie) (d : ℕ) :
    levelSum (node c l r) (d + 1) = l.levelSum d + r.levelSum d := by rfl

@[simp] theorem insertPath_nil_empty (w : ℕ) :
    insertPath [] w empty = node w empty empty := by rfl
@[simp] theorem insertPath_nil_node (w c : ℕ) (l r : FractalTrie) :
    insertPath [] w (node c l r) = node (c + w) l r := by rfl
@[simp] theorem insertPath_cons_false_empty (rest : List Bool) (w : ℕ) :
    insertPath (false :: rest) w empty = node w (insertPath rest w empty) empty := by rfl
@[simp] theorem insertPath_cons_false_node (rest : List Bool) (w c : ℕ) (l r : FractalTrie) :
    insertPath (false :: rest) w (node c l r) = node (c + w) (insertPath rest w l) r := by rfl
@[simp] theorem insertPath_cons_true_empty (rest : List Bool) (w : ℕ) :
    insertPath (true :: rest) w empty = node w empty (insertPath rest w empty) := by rfl
@[simp] theorem insertPath_cons_true_node (rest : List Bool) (w c : ℕ) (l r : FractalTrie) :
    insertPath (true :: rest) w (node c l r) = node (c + w) l (insertPath rest w r) := by rfl

@[simp] theorem merge_empty_left (t : FractalTrie) : merge empty t = t := by
  cases t <;> rfl

@[simp] theorem merge_empty_right (t : FractalTrie) : merge t empty = t := by
  cases t <;> rfl

@[simp] theorem merge_node (c₁ c₂ : ℕ) (l₁ r₁ l₂ r₂ : FractalTrie) :
    merge (node c₁ l₁ r₁) (node c₂ l₂ r₂) = node (c₁ + c₂) (merge l₁ l₂) (merge r₁ r₂) := by rfl

@[simp] theorem build_nil (p d : ℕ) : build p d [] = empty := by rfl

/-- Pointwise trie merge is commutative. -/
theorem merge_comm (t₁ t₂ : FractalTrie) : merge t₁ t₂ = merge t₂ t₁ := by
  induction t₁ generalizing t₂ with
  | empty => simp
  | node c₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | empty => simp
    | node c₂ l₂ r₂ =>
      simp [Nat.add_comm, ihl, ihr]

/-- Pointwise trie merge is associative. -/
theorem merge_assoc (t₁ t₂ t₃ : FractalTrie) :
    merge (merge t₁ t₂) t₃ = merge t₁ (merge t₂ t₃) := by
  induction t₁ generalizing t₂ t₃ with
  | empty => simp
  | node c₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | empty => simp
    | node c₂ l₂ r₂ =>
      cases t₃ with
      | empty => simp
      | node c₃ l₃ r₃ =>
        simp [Nat.add_assoc, ihl, ihr]

/-- Inserting a path equals merging with the singleton trie for that path. -/
theorem insertPath_eq_merge_singleton (path : List Bool) (w : ℕ) (t : FractalTrie) :
    insertPath path w t = merge t (insertPath path w empty) := by
  induction path generalizing t with
  | nil =>
    cases t <;> simp
  | cons b rest ih =>
    cases b with
    | false =>
      cases t with
      | empty => simp only [merge_empty_left]
      | node c l r =>
        rw [insertPath_cons_false_node, insertPath_cons_false_empty, merge_node,
          merge_empty_right, ih]
    | true =>
      cases t with
      | empty => simp only [merge_empty_left]
      | node c l r =>
        rw [insertPath_cons_true_node, insertPath_cons_true_empty, merge_node,
          merge_empty_right, ih]

/-- Inserting any two paths commutes (Atomic RMW order-independence, §3.1–§3.2). -/
theorem insertPath_comm (p₁ p₂ : List Bool) (w₁ w₂ : ℕ) (t : FractalTrie) :
    insertPath p₁ w₁ (insertPath p₂ w₂ t) = insertPath p₂ w₂ (insertPath p₁ w₁ t) := by
  calc
    insertPath p₁ w₁ (insertPath p₂ w₂ t)
        = merge (merge t (insertPath p₂ w₂ empty)) (insertPath p₁ w₁ empty) := by
          rw [insertPath_eq_merge_singleton p₁, insertPath_eq_merge_singleton p₂]
    _ = merge t (merge (insertPath p₂ w₂ empty) (insertPath p₁ w₁ empty)) := merge_assoc _ _ _
    _ = merge t (merge (insertPath p₁ w₁ empty) (insertPath p₂ w₂ empty)) := by
          rw [merge_comm (insertPath p₂ w₂ empty)]
    _ = merge (merge t (insertPath p₁ w₁ empty)) (insertPath p₂ w₂ empty) :=
          (merge_assoc _ _ _).symm
    _ = insertPath p₂ w₂ (insertPath p₁ w₁ t) := by
          rw [← insertPath_eq_merge_singleton p₁, ← insertPath_eq_merge_singleton p₂]

private theorem foldl_insertPath_merge (p d : ℕ) (xs : List ℕ) (t : FractalTrie) :
    xs.foldl (fun acc k => insertPath (keyPathMSB p d k) 1 acc) t =
      merge t (build p d xs) := by
  induction xs generalizing t with
  | nil => simp [build]
  | cons k ks ih =>
    unfold build
    simp only [List.foldl_cons]
    rw [ih, ih, insertPath_eq_merge_singleton, insertPath_eq_merge_singleton,
      merge_empty_left, merge_assoc]

/-- Building a trie from a singleton list equals inserting a single path into `empty`. -/
@[simp]
theorem build_singleton (p d k : ℕ) :
    build p d [k] = insertPath (keyPathMSB p d k) 1 empty := by
  simp [build]

/-- Building a trie from concatenated batches equals merging the per-batch tries
(local-to-global CPU merge consistency, §3.1.1 & §3.2, `main.tex:171,174`). -/
theorem build_append (p d : ℕ) (xs ys : List ℕ) :
    build p d (xs ++ ys) = merge (build p d xs) (build p d ys) := by
  unfold build
  rw [List.foldl_append]
  exact foldl_insertPath_merge p d ys _

/-- Prepending a key to a batch inserts its path into the batch trie. -/
theorem build_cons (p d k : ℕ) (ks : List ℕ) :
    build p d (k :: ks) = insertPath (keyPathMSB p d k) 1 (build p d ks) := by
  have h := build_append p d [k] ks
  simp only [List.singleton_append, build_singleton] at h
  rw [h, merge_comm, ← insertPath_eq_merge_singleton]

/-- Building a histogram trie is invariant under any permutation of the input keys
(full parallel Atomic RMW interleaving invariance, §3.1–§3.2). -/
theorem build_perm {p d : ℕ} {xs ys : List ℕ} (h : xs.Perm ys) :
    build p d xs = build p d ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    rw [build_cons, build_cons, ih]
  | swap x y l =>
    rw [build_cons, build_cons, build_cons, build_cons, insertPath_comm]
  | trans _ _ ih₁ ih₂ =>
    exact ih₁.trans ih₂

/-- Root count is additive under trie merge. -/
theorem rootCount_merge (t₁ t₂ : FractalTrie) :
    (merge t₁ t₂).rootCount = t₁.rootCount + t₂.rootCount := by
  cases t₁ <;> cases t₂ <;> simp

/-- Inserting a path of weight `w` increases the root count by `w`. -/
theorem rootCount_insertPath (path : List Bool) (w : ℕ) (t : FractalTrie) :
    (insertPath path w t).rootCount = t.rootCount + w := by
  cases path with
  | nil => cases t <;> simp
  | cons b rest => cases b <;> cases t <;> simp

/-- Node counts at every path are additive under trie merge. -/
theorem countAt_merge (t₁ t₂ : FractalTrie) (path : List Bool) :
    (merge t₁ t₂).countAt path = t₁.countAt path + t₂.countAt path := by
  induction t₁ generalizing t₂ path with
  | empty => simp
  | node c₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | empty => simp
    | node c₂ l₂ r₂ =>
      cases path with
      | nil => simp
      | cons b rest =>
        cases b
        · simp [ihl]
        · simp [ihr]

/-- Level counter sums are additive under trie merge. -/
theorem levelSum_merge (t₁ t₂ : FractalTrie) (l : ℕ) :
    (merge t₁ t₂).levelSum l = t₁.levelSum l + t₂.levelSum l := by
  induction t₁ generalizing t₂ l with
  | empty => simp
  | node c₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | empty => simp
    | node c₂ l₂ r₂ =>
      cases l with
      | zero => simp
      | succ d =>
        simp only [merge_node, levelSum_node_succ, ihl, ihr]
        omega

/-- Active node counts per level are subadditive under trie merge. -/
theorem activeAtLevel_merge_le (t₁ t₂ : FractalTrie) (l : ℕ) :
    (merge t₁ t₂).activeAtLevel l ≤ t₁.activeAtLevel l + t₂.activeAtLevel l := by
  induction t₁ generalizing t₂ l with
  | empty => simp
  | node c₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | empty => simp
    | node c₂ l₂ r₂ =>
      cases l with
      | zero => simp
      | succ d =>
        simp only [merge_node, activeAtLevel_node_succ]
        have hl := ihl l₂ d
        have hr := ihr r₂ d
        omega

/-- The value returned by cost-tracked `insertPathM` agrees with `insertPath`. -/
theorem insertPathM_ret (path : List Bool) (w : ℕ) (t : FractalTrie) :
    (insertPathM path w t).ret = insertPath path w t := by
  induction path generalizing t with
  | nil =>
    cases t <;> simp [insertPathM]
  | cons b rest ih =>
    cases b <;> cases t <;>
      simp [insertPathM, TimeM.ret_bind, ih]

/-- Cost-tracked `insertPathM` executes exactly `path.length` child RMW steps (§3.2.1). -/
theorem insertPathM_time (path : List Bool) (w : ℕ) (t : FractalTrie) :
    (insertPathM path w t).time = path.length := by
  induction path generalizing t with
  | nil =>
    cases t <;> simp [insertPathM]
  | cons b rest ih =>
    cases b <;> cases t <;>
      simp [insertPathM, TimeM.time_bind, TimeM.time_tick, ih, Nat.add_comm]

/-- A sparse histogram trie is well-formed at depth `d` when every node at depth `< d`
has counter equal to the sum of its children's root counters, and leaves at depth `d`
have empty children. -/
def IsWellFormed : ℕ → FractalTrie → Prop
  | _, empty => True
  | 0, node _ l r => l = empty ∧ r = empty
  | d + 1, node c l r =>
    c = l.rootCount + r.rootCount ∧ l.IsWellFormed d ∧ r.IsWellFormed d

/-- Empty trie is well-formed at every depth. -/
theorem isWellFormed_empty (d : ℕ) : IsWellFormed d empty := by
  cases d <;> trivial

/-- Characterization of `IsWellFormed 0` on a nonempty node. -/
theorem isWellFormed_zero_node_iff (c : ℕ) (l r : FractalTrie) :
    IsWellFormed 0 (node c l r) ↔ l = empty ∧ r = empty := by
  rfl

/-- Characterization of `IsWellFormed (d + 1)` on a nonempty node. -/
theorem isWellFormed_succ_node_iff (d c : ℕ) (l r : FractalTrie) :
    IsWellFormed (d + 1) (node c l r) ↔
      c = l.rootCount + r.rootCount ∧ l.IsWellFormed d ∧ r.IsWellFormed d := by
  rfl

/-- Merging two well-formed tries of depth `d` produces a well-formed trie of depth `d`. -/
theorem isWellFormed_merge {d : ℕ} {t₁ t₂ : FractalTrie}
    (h₁ : t₁.IsWellFormed d) (h₂ : t₂.IsWellFormed d) :
    (merge t₁ t₂).IsWellFormed d := by
  induction d generalizing t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂
    · exact isWellFormed_empty 0
    · exact h₂
    · exact h₁
    · rcases h₁ with ⟨rfl, rfl⟩
      rcases h₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | succ d ih =>
    cases t₁ <;> cases t₂
    · exact isWellFormed_empty (d + 1)
    · exact h₂
    · exact h₁
    · rcases h₁ with ⟨hc₁, hl₁, hr₁⟩
      rcases h₂ with ⟨hc₂, hl₂, hr₂⟩
      refine ⟨?_, ih hl₁ hl₂, ih hr₁ hr₂⟩
      simp only [rootCount_merge]
      omega

/-- Inserting a path of length `d` preserves `IsWellFormed d`. -/
theorem isWellFormed_insertPath {d : ℕ} {path : List Bool} (hlen : path.length = d)
    (w : ℕ) {t : FractalTrie} (ht : t.IsWellFormed d) :
    (insertPath path w t).IsWellFormed d := by
  induction path generalizing d t with
  | nil =>
    subst hlen
    cases t with
    | empty => exact ⟨rfl, rfl⟩
    | node c l r => exact ht
  | cons b rest ih =>
    cases d with
    | zero => simp at hlen
    | succ d' =>
      have hlen' : rest.length = d' := by simpa using hlen
      cases b with
      | false =>
        cases t with
        | empty =>
          refine ⟨?_, ih hlen' (isWellFormed_empty d'), isWellFormed_empty d'⟩
          simp [rootCount_insertPath]
        | node c l r =>
          rcases ht with ⟨hc, hl, hr⟩
          refine ⟨?_, ih hlen' hl, hr⟩
          simp [rootCount_insertPath]
          omega
      | true =>
        cases t with
        | empty =>
          refine ⟨?_, isWellFormed_empty d', ih hlen' (isWellFormed_empty d')⟩
          simp [rootCount_insertPath]
        | node c l r =>
          rcases ht with ⟨hc, hl, hr⟩
          refine ⟨?_, hl, ih hlen' hr⟩
          simp [rootCount_insertPath]
          omega

end FractalTrie

/-! ### Computable Pointer Storage (Algorithm 4, §3.6.1) -/

/-- Node representation returned by `NodeOrTuple` (Algorithm 4, `main.tex:283-299`):
levels `l ≤ L_c` store only a bare counter at a computable implicit address, while
deeper levels `l > L_c` allocate an explicit heap node with pointer metadata. -/
inductive CompactNode where
  | inlineCounter (counter : ℕ) : CompactNode
  | heapNode (counter : ℕ) : CompactNode
  deriving DecidableEq, Repr

/-- Algorithm 4 (`NodeOrTuple`, `main.tex:288-297`): selects computable implicit-location
counter storage when `l ≤ L_c`, or heap node allocation when `l > L_c`. -/
def nodeOrTuple (L_c l counter : ℕ) : CompactNode :=
  if l ≤ L_c then CompactNode.inlineCounter counter else CompactNode.heapNode counter

/-- Whether a `CompactNode` uses computable pointerless counter storage. -/
def CompactNode.isInline : CompactNode → Bool
  | inlineCounter _ => true
  | heapNode _ => false

/-- Counter value stored in a `CompactNode`. -/
def CompactNode.counter : CompactNode → ℕ
  | inlineCounter c => c
  | heapNode c => c

/-- Computable 1-based implicit binary-tree memory address for a path `path`
(root at `1`, left child `2 * addr`, right child `2 * addr + 1`; §3.6.1, `main.tex:281`). -/
def computableAddress (path : List Bool) : ℕ :=
  2 ^ path.length + binaryValue path

/-- Explicit level-order formula for `computableAddress`. -/
theorem computableAddress_eq (path : List Bool) :
    computableAddress path = 2 ^ path.length + binaryValue path := by
  rfl

/-- The root path has computable address `1`. -/
@[simp]
theorem computableAddress_nil : computableAddress [] = 1 := by
  simp [computableAddress, binaryValue]

/-- Extending a path by bit `b` maps address `a` to `2 * a + b.toNat`. -/
theorem computableAddress_snoc (path : List Bool) (b : Bool) :
    computableAddress (path ++ [b]) = 2 * computableAddress path + b.toNat := by
  simp only [computableAddress, List.length_append, List.length_singleton,
    binaryValue_snoc, Nat.pow_succ]
  omega

/-- `nodeOrTuple` preserves the stored counter value at every level. -/
theorem nodeOrTuple_counter (L_c l c : ℕ) : (nodeOrTuple L_c l c).counter = c := by
  unfold nodeOrTuple
  split <;> rfl

/-- `nodeOrTuple` uses inline computable storage iff `l ≤ L_c` (Algorithm 4, `main.tex:290`). -/
theorem nodeOrTuple_isInline_iff (L_c l c : ℕ) :
    (nodeOrTuple L_c l c).isInline = true ↔ l ≤ L_c := by
  unfold nodeOrTuple
  split <;> simp [CompactNode.isInline, *]

end Papers.arxiv_2605_10390

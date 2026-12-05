module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Kaneda, Hiroki Arimura, Shunsuke
   Inenaga, "Fully Persistent Dynamic LCE via AVL Trees and AVL Grammars", arXiv:2607.01580,
   https://arxiv.org/abs/2607.01580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Basic
public import Papers.arxiv_2607_01580.LCE
import Mathlib.Data.Nat.Fib.Basic

/-!
# Enhanced AVL Trees for Dynamic LCE (FeAVL, Section 3)

This module formalizes Section 3 of Kaneda, Arimura, and Inenaga (*Fully Persistent Dynamic LCE
via AVL Trees and AVL Grammars*, `arXiv:2607.01580`):

* `FeAVLTree α p`: implicit-key AVL tree whose internal nodes store the five fields
  `(char, size, height, fp, pow)` with null-child defaults `(0, 0, 0, 1)` (`main.tex:255-265`).
* Structural projection `FeAVLTree.toAVLTree` to `Cslib.DataStructure.AVLTree`, reusing
  `Cslib.DataStructure.AVLTree.fib_height_le_numNodes_add_one` to derive the logarithmic height
  bound `t.height ≤ 4 * log1 t.size`.
* Linear-time balanced construction `FeAVLTree.makeString`, logarithmic `access`, rebalancing
  `join`, telescoping `split`, and `concat`.
* Verification that `FeAVLTree` satisfies Definition 1 (`def:logpath`, `feAVL_hasLogUpdatePath`).
* Lemma 1 (`lem:splitconcat`, `main.tex:303-305`): `lemma_splitconcat`.
* Lemma 2 (`lem:rangefp`, `main.tex:320-322`): `lemma_rangefp` (including non-persistent
  re-concatenation restoring the tree).
* Corollary 1 (`cor:equal`, `main.tex:330-332`): `corollary_equal`.
* Lemma 3 (`lem:lce`, `main.tex:355-358`): `lemma_lce`.
* Theorem 2 (`thm:dynamic`, `main.tex:368-370`): `theorem_dynamic`.

## Main definitions

* `Papers.arxiv_2607_01580.FeAVLTree`, `Papers.arxiv_2607_01580.FeAVLTree.Valid`
* `Papers.arxiv_2607_01580.FeAVLTree.makeString`, `FeAVLTree.access`, `FeAVLTree.split`,
  `FeAVLTree.concat`, `FeAVLTree.rangeFpRestore`, `FeAVLTree.equal`, `FeAVLTree.lceQuery`
* `Papers.arxiv_2607_01580.feAVLSequenceTreeFamily`, `Papers.arxiv_2607_01580.feAVLFPSeqFamily`

## Main results

* `Papers.arxiv_2607_01580.feAVL_hasLogUpdatePath`
* `Papers.arxiv_2607_01580.lemma_splitconcat`
* `Papers.arxiv_2607_01580.lemma_rangefp`
* `Papers.arxiv_2607_01580.corollary_equal`
* `Papers.arxiv_2607_01580.lemma_lce`
* `Papers.arxiv_2607_01580.theorem_dynamic`
-/

public section

namespace Papers.arxiv_2607_01580

open scoped ENNReal
open Cslib.Probability

/-! ### Enhanced AVL Tree Carrier and Invariants -/

/-- Enhanced AVL tree storing `(char, size, height, fp, pow)` at each internal node
(`main.tex:255-265`). -/
inductive FeAVLTree (α : Type*) (p : ℕ) where
  /-- Empty subtree (null child): size `0`, height `0`, fingerprint `0`, power `1`. -/
  | nil : FeAVLTree α p
  /-- Internal node storing character, subtree size, AVL height, Karp--Rabin fingerprint,
  power `b^size mod p`, and left/right children. -/
  | node (char : α) (size height : ℕ) (fp pow : ZMod p)
      (left right : FeAVLTree α p) : FeAVLTree α p
  deriving DecidableEq

namespace FeAVLTree

section Core

variable {α : Type*} {p : ℕ}

/-- Cached subtree size (`0` on null child, `main.tex:258`). -/
@[expose] def size : FeAVLTree α p → ℕ
  | .nil => 0
  | .node _ s _ _ _ _ _ => s

/-- Cached AVL height (`0` on null child). -/
@[expose] def height : FeAVLTree α p → ℕ
  | .nil => 0
  | .node _ _ h _ _ _ _ => h

/-- Cached Karp--Rabin fingerprint (`0` on null child, `main.tex:258`). -/
@[expose] def fp : FeAVLTree α p → ZMod p
  | .nil => 0
  | .node _ _ _ f _ _ _ => f

/-- Cached base power `b^size mod p` (`1` on null child, `main.tex:258`). -/
@[expose] def pow : FeAVLTree α p → ZMod p
  | .nil => 1
  | .node _ _ _ _ pw _ _ => pw

/-- In-order string represented by the enhanced AVL tree (`main.tex:253`). -/
@[expose] def toList : FeAVLTree α p → List α
  | .nil => []
  | .node c _ _ _ _ l r => l.toList ++ c :: r.toList

/-- Number of internal nodes in the tree. -/
@[expose] def numNodes : FeAVLTree α p → ℕ
  | .nil => 0
  | .node _ _ _ _ _ l r => l.numNodes + r.numNodes + 1

/-- Forget auxiliary size/fingerprint/power fields to project onto `Cslib.DataStructure.AVLTree`. -/
@[expose] def toAVLTree : FeAVLTree α p → Cslib.DataStructure.AVLTree α
  | .nil => .nil
  | .node c _ h _ _ l r => .node c h l.toAVLTree r.toAVLTree

@[simp] theorem size_nil : size (.nil : FeAVLTree α p) = 0 := rfl
@[simp] theorem height_nil : height (.nil : FeAVLTree α p) = 0 := rfl
@[simp] theorem fp_nil : fp (.nil : FeAVLTree α p) = 0 := rfl
@[simp] theorem pow_nil : pow (.nil : FeAVLTree α p) = 1 := rfl
@[simp] theorem toList_nil : toList (.nil : FeAVLTree α p) = [] := rfl
@[simp] theorem numNodes_nil : numNodes (.nil : FeAVLTree α p) = 0 := rfl
@[simp] theorem toAVLTree_nil : toAVLTree (.nil : FeAVLTree α p) = .nil := rfl

@[simp] theorem size_node (c : α) (s h : ℕ) (f pw : ZMod p) (l r : FeAVLTree α p) :
    size (.node c s h f pw l r) = s := rfl
@[simp] theorem height_node (c : α) (s h : ℕ) (f pw : ZMod p) (l r : FeAVLTree α p) :
    height (.node c s h f pw l r) = h := rfl
@[simp] theorem fp_node (c : α) (s h : ℕ) (f pw : ZMod p) (l r : FeAVLTree α p) :
    fp (.node c s h f pw l r) = f := rfl
@[simp] theorem pow_node (c : α) (s h : ℕ) (f pw : ZMod p) (l r : FeAVLTree α p) :
    pow (.node c s h f pw l r) = pw := rfl
@[simp] theorem toList_node (c : α) (s h : ℕ) (f pw : ZMod p) (l r : FeAVLTree α p) :
    toList (.node c s h f pw l r) = l.toList ++ c :: r.toList := rfl
@[simp] theorem numNodes_node (c : α) (s h : ℕ) (f pw : ZMod p) (l r : FeAVLTree α p) :
    numNodes (.node c s h f pw l r) = l.numNodes + r.numNodes + 1 := rfl

theorem toAVLTree_cachedHeight (t : FeAVLTree α p) : t.toAVLTree.cachedHeight = t.height := by
  cases t <;> rfl

theorem toAVLTree_numNodes (t : FeAVLTree α p) : t.toAVLTree.numNodes = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ _ _ _ _ l r ihl ihr =>
    simp only [toAVLTree, Cslib.DataStructure.AVLTree.numNodes_node, numNodes_node, ihl, ihr]
    omega

theorem numNodes_eq_toList_length (t : FeAVLTree α p) : t.numNodes = t.toList.length := by
  induction t with
  | nil => rfl
  | node _ _ _ _ _ l r ihl ihr =>
    simp only [numNodes_node, toList_node, List.length_append, List.length_cons, ihl, ihr]
    omega

/-- Full validity invariant for an enhanced AVL tree (`main.tex:255-265`):
every internal node satisfies the cached size, AVL height, `±1` balance, fingerprint, and
base-power recurrences. -/
def Valid (enc : α → ZMod p) (b : ZMod p) : FeAVLTree α p → Prop
  | .nil => True
  | .node c s h f pw l r =>
      s = l.size + r.size + 1 ∧
      h = 1 + max l.height r.height ∧
      l.height ≤ r.height + 1 ∧
      r.height ≤ l.height + 1 ∧
      f = (l.fp * b + enc c) * r.pow + r.fp ∧
      pw = l.pow * b * r.pow ∧
      Valid enc b l ∧ Valid enc b r

theorem valid_nil (enc : α → ZMod p) (b : ZMod p) : Valid enc b (.nil : FeAVLTree α p) := trivial

theorem Valid.size_eq_numNodes {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) : t.size = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ _ _ _ _ l r ihl ihr =>
    obtain ⟨hs, -, -, -, -, -, hl, hr⟩ := ht
    simp only [size_node, numNodes_node, hs, ihl hl, ihr hr]

theorem Valid.size_eq_length {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) : t.size = t.toList.length :=
  ht.size_eq_numNodes.trans t.numNodes_eq_toList_length

theorem Valid.heightConsistent {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) : t.toAVLTree.HeightConsistent := by
  induction t with
  | nil => trivial
  | node _ _ _ _ _ l r ihl ihr =>
    obtain ⟨-, hh, -, -, -, -, hl, hr⟩ := ht
    exact ⟨by simpa only [toAVLTree_cachedHeight] using hh, ihl hl, ihr hr⟩

theorem Valid.balanced {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) : t.toAVLTree.Balanced := by
  induction t with
  | nil => trivial
  | node _ _ _ _ _ l r ihl ihr =>
    obtain ⟨-, -, hlr, hrl, -, -, hl, hr⟩ := ht
    exact ⟨by simpa only [toAVLTree_cachedHeight] using hlr,
      by simpa only [toAVLTree_cachedHeight] using hrl, ihl hl, ihr hr⟩

theorem Valid.pow_eq {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) : t.pow = b ^ t.size := by
  induction t with
  | nil => simp
  | node _ _ _ _ _ l r ihl ihr =>
    obtain ⟨hs, -, -, -, -, hpw, hl, hr⟩ := ht
    simp only [pow_node, size_node, hpw, hs, ihl hl, ihr hr]
    rw [pow_add, pow_add, pow_one]
    ring

theorem Valid.fp_eq {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) : t.fp = krFingerprint b (t.toList.map enc) := by
  induction t with
  | nil => rfl
  | node c _ _ _ _ l r ihl ihr =>
    obtain ⟨-, -, -, -, hfp, -, hl, hr⟩ := ht
    simp only [fp_node, toList_node, List.map_append, List.map_cons, hfp, ihl hl, ihr hr,
      hr.pow_eq, hr.size_eq_length, ← List.length_map (f := enc)]
    exact (krFingerprint_node b (enc c) (l.toList.map enc) (r.toList.map enc)).symm

private theorem two_pow_half_succ_le_fib : ∀ h : ℕ, 2 ^ ((h + 1) / 2) ≤ Nat.fib (h + 2)
  | 0 => by decide
  | 1 => by decide
  | h + 2 => by
    have ih := two_pow_half_succ_le_fib h
    have hmono : Nat.fib (h + 2) ≤ Nat.fib (h + 2 + 1) := Nat.fib_le_fib_succ
    rw [show h + 2 + 1 = (h + 1) + 2 by omega, Nat.add_div_right _ (by decide : 0 < 2),
      pow_succ, Nat.fib_add_two]
    omega

/-- Logarithmic height bound inherited directly from
`Cslib.DataStructure.AVLTree.fib_height_le_numNodes_add_one`:
`t.height ≤ 2 * Nat.log 2 (t.size + 1)`. -/
theorem Valid.height_le_two_mul_log {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) : t.height ≤ 2 * Nat.log 2 (t.size + 1) := by
  have hfib := Cslib.DataStructure.AVLTree.fib_height_le_numNodes_add_one
    ht.heightConsistent ht.balanced
  rw [toAVLTree_cachedHeight, toAVLTree_numNodes, ← ht.size_eq_numNodes] at hfib
  have hlog : (t.height + 1) / 2 ≤ Nat.log 2 (t.size + 1) :=
    Nat.le_log_of_pow_le (by decide) ((two_pow_half_succ_le_fib t.height).trans hfib)
  omega

/-- Logarithmic height bound in terms of `log1`: `t.height ≤ 4 * log1 t.size`. -/
theorem Valid.height_le_four_mul_log1 {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) : t.height ≤ 4 * log1 t.size := by
  have h1 := ht.height_le_two_mul_log
  have h2 := natLog_le_log1 (t.size + 1)
  have h3 := log1_add_one_le t.size
  have h4 := one_le_log1 t.size
  omega

/-! ### Constant-Time Node Constructor, Rotations, and Rebalancing -/

/-- Construct an internal node updating `size`, `height`, `fp`, and `pow` in `O(1)` time
(`main.tex:260-265`). -/
@[expose] def mkNode (enc : α → ZMod p) (b : ZMod p) (c : α)
    (l r : FeAVLTree α p) : FeAVLTree α p :=
  .node c (l.size + r.size + 1) (1 + max l.height r.height)
    ((l.fp * b + enc c) * r.pow + r.fp) (l.pow * b * r.pow) l r

@[simp] theorem height_mkNode (enc : α → ZMod p) (b : ZMod p) (c : α) (l r : FeAVLTree α p) :
    (mkNode enc b c l r).height = 1 + max l.height r.height := rfl

@[simp] theorem toList_mkNode (enc : α → ZMod p) (b : ZMod p) (c : α) (l r : FeAVLTree α p) :
    (mkNode enc b c l r).toList = l.toList ++ c :: r.toList := rfl

theorem valid_mkNode {enc : α → ZMod p} {b : ZMod p} (c : α) {l r : FeAVLTree α p}
    (hl : Valid enc b l) (hr : Valid enc b r)
    (hlr : l.height ≤ r.height + 1) (hrl : r.height ≤ l.height + 1) :
    Valid enc b (mkNode enc b c l r) :=
  ⟨rfl, rfl, hlr, hrl, rfl, rfl, hl, hr⟩

theorem valid_node_of_fields {enc : α → ZMod p} {b : ZMod p} {c : α} {s h : ℕ} {f pw : ZMod p}
    {l r : FeAVLTree α p}
    (hs : s = l.size + r.size + 1) (hh : h = 1 + max l.height r.height)
    (hlr : l.height ≤ r.height + 1) (hrl : r.height ≤ l.height + 1)
    (hf : f = (l.fp * b + enc c) * r.pow + r.fp) (hpw : pw = l.pow * b * r.pow)
    (hl : Valid enc b l) (hr : Valid enc b r) :
    Valid enc b (.node c s h f pw l r) :=
  ⟨hs, hh, hlr, hrl, hf, hpw, hl, hr⟩

/-- Single right rotation updating auxiliary fields in `O(1)` time (`2` modified nodes). -/
def rotateRight (enc : α → ZMod p) (b : ZMod p) (c : α) :
    FeAVLTree α p → FeAVLTree α p → FeAVLTree α p × ℕ × ℕ
  | .node lc _ _ _ _ ll lr, r => (mkNode enc b lc ll (mkNode enc b c lr r), 2, 2)
  | .nil, r => (mkNode enc b c .nil r, 1, 1)

/-- Single left rotation updating auxiliary fields in `O(1)` time (`2` modified nodes). -/
def rotateLeft (enc : α → ZMod p) (b : ZMod p) (c : α) (l : FeAVLTree α p) :
    FeAVLTree α p → FeAVLTree α p × ℕ × ℕ
  | .node rc _ _ _ _ rl rr => (mkNode enc b rc (mkNode enc b c l rl) rr, 2, 2)
  | .nil => (mkNode enc b c l .nil, 1, 1)

/-- AVL rebalancing for children whose heights differ by at most `2`, returning
`(balancedTree, steps, modifiedNodes)` with `steps ≤ 3` and `modifiedNodes ≤ 3`. -/
def balance (enc : α → ZMod p) (b : ZMod p) (c : α) (l r : FeAVLTree α p) :
    FeAVLTree α p × ℕ × ℕ :=
  if r.height + 1 < l.height then
    match l with
    | .nil => (mkNode enc b c l r, 1, 1)
    | .node lc _ _ _ _ ll lr =>
      if lr.height ≤ ll.height then
        rotateRight enc b c l r
      else
        let r1 := rotateLeft enc b lc ll lr
        let r2 := rotateRight enc b c r1.1 r
        (r2.1, 3, 3)
  else if l.height + 1 < r.height then
    match r with
    | .nil => (mkNode enc b c l r, 1, 1)
    | .node rc _ _ _ _ rl rr =>
      if rl.height ≤ rr.height then
        rotateLeft enc b c l r
      else
        let r1 := rotateRight enc b rc rl rr
        let r2 := rotateLeft enc b c l r1.1
        (r2.1, 3, 3)
  else
    (mkNode enc b c l r, 1, 1)

private theorem toList_rotateRight (enc : α → ZMod p) (b : ZMod p) (c : α)
    (l r : FeAVLTree α p) :
    (rotateRight enc b c l r).1.toList = l.toList ++ c :: r.toList := by
  cases l with
  | nil => rfl
  | node lc _ _ _ _ ll lr => simp [rotateRight]

private theorem toList_rotateLeft (enc : α → ZMod p) (b : ZMod p) (c : α)
    (l r : FeAVLTree α p) :
    (rotateLeft enc b c l r).1.toList = l.toList ++ c :: r.toList := by
  cases r with
  | nil => rfl
  | node rc _ _ _ _ rl rr => simp [rotateLeft]

/-- Full contract of `balance`: preserves `Valid` and in-order string, keeps height within
`[max l.height r.height, 1 + max l.height r.height]`, and modifies at most `3` nodes in `≤ 3`
steps. -/
theorem balance_spec {enc : α → ZMod p} {b : ZMod p} (c : α) {l r : FeAVLTree α p}
    (hl : Valid enc b l) (hr : Valid enc b r)
    (hlr : l.height ≤ r.height + 2) (hrl : r.height ≤ l.height + 2) :
    let res := balance enc b c l r
    Valid enc b res.1 ∧
      res.1.toList = l.toList ++ c :: r.toList ∧
      max l.height r.height ≤ res.1.height ∧
      res.1.height ≤ 1 + max l.height r.height ∧
      (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
        res.1.height = 1 + max l.height r.height) ∧
      res.2.1 ≤ 3 ∧ res.2.2 ≤ 3 := by
  dsimp only [balance]
  by_cases hleft : r.height + 1 < l.height
  · simp only [hleft, ↓reduceIte]
    cases l with
    | nil => simp only [height_nil] at hleft; omega
    | node lc ls lh lf lpw ll lr =>
      obtain ⟨-, hlh, hll_lr, hlr_ll, -, -, hll, hlr_v⟩ := hl
      simp only [height_node] at hleft hlr hrl
      dsimp only
      by_cases hsingle : lr.height ≤ ll.height
      · simp only [hsingle, ↓reduceIte, rotateRight]
        refine ⟨valid_mkNode lc hll (valid_mkNode c hlr_v hr (by omega) (by omega))
          (by simp; omega) (by simp; omega),
          by simp, by simp [height_node]; omega, by simp [height_node]; omega,
          fun h1 _ => by simp only [height_node] at h1; omega, by omega, by omega⟩
      · simp only [hsingle, ↓reduceIte]
        cases lr with
        | nil => simp only [height_nil] at hsingle; omega
        | node lrc lrs lrh lrf lrpw lrl lrr =>
          obtain ⟨-, hlrh, hlrl_lrr, hlrr_lrl, -, -, hlrl, hlrr⟩ := hlr_v
          simp only [height_node] at hlh hll_lr hlr_ll hsingle
          dsimp only [rotateLeft, rotateRight, mkNode]
          refine ⟨valid_mkNode lrc
            (valid_mkNode lc hll hlrl (by omega) (by omega))
            (valid_mkNode c hlrr hr (by omega) (by omega))
            (by simp; omega) (by simp; omega),
            by simp, by simp [height_node]; omega, by simp [height_node]; omega,
            fun h1 _ => by simp only [height_node] at h1; omega, by omega, by omega⟩
  · simp only [hleft, ↓reduceIte]
    by_cases hright : l.height + 1 < r.height
    · simp only [hright, ↓reduceIte]
      cases r with
      | nil => simp only [height_nil] at hright; omega
      | node rc rs rh rf rpw rl rr =>
        obtain ⟨-, hrh, hrl_rr, hrr_rl, -, -, hrl_v, hrr⟩ := hr
        simp only [height_node] at hleft hright hlr hrl
        dsimp only
        by_cases hsingle : rl.height ≤ rr.height
        · simp only [hsingle, ↓reduceIte, rotateLeft]
          refine ⟨valid_mkNode rc (valid_mkNode c hl hrl_v (by omega) (by omega)) hrr
            (by simp; omega) (by simp; omega),
            by simp, by simp [height_node]; omega, by simp [height_node]; omega,
            fun _ h2 => by simp only [height_node] at h2; omega, by omega, by omega⟩
        · simp only [hsingle, ↓reduceIte]
          cases rl with
          | nil => simp only [height_nil] at hsingle; omega
          | node rlc rls rlh rlf rlpw rll rlr =>
            obtain ⟨-, hrlh, hrll_rlr, hrlr_rll, -, -, hrll, hrlr⟩ := hrl_v
            simp only [height_node] at hrh hrl_rr hrr_rl hsingle
            dsimp only [rotateRight, rotateLeft, mkNode]
            refine ⟨valid_mkNode rlc
              (valid_mkNode c hl hrll (by omega) (by omega))
              (valid_mkNode rc hrlr hrr (by omega) (by omega))
              (by simp; omega) (by simp; omega),
              by simp, by simp [height_node]; omega, by simp [height_node]; omega,
              fun _ h2 => by simp only [height_node] at h2; omega, by omega, by omega⟩
    · simp only [hright, ↓reduceIte]
      exact ⟨valid_mkNode c hl hr (by omega) (by omega), rfl, by simp, by simp,
        fun _ _ => rfl, by omega, by omega⟩

/-! ### Balanced Construction (`makeString`) and Rank Access (`access`) -/

/-- Height of the balanced tree built by `makeString` on a string of length `n`. -/
private def balancedHeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.log 2 (n + 1) + 1

private theorem balancedHeight_div_two (k : ℕ) (hk : 1 ≤ k) :
    balancedHeight ((k - 1) / 2) ≤ balancedHeight (k / 2) ∧
    balancedHeight (k / 2) ≤ balancedHeight ((k - 1) / 2) + 1 ∧
    1 + max (balancedHeight (k / 2)) (balancedHeight ((k - 1) / 2)) = balancedHeight k := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  · have hk2 : 2 ≤ k := by omega
    have hpos_l : 1 ≤ k / 2 := by omega
    have hbl : balancedHeight (k / 2) = Nat.log 2 (k / 2) + 1 := by
      cases h : k / 2 with
      | zero => omega
      | succ m => rfl
    have hbk : balancedHeight k = Nat.log 2 k + 1 := by
      cases h : k with
      | zero => omega
      | succ m => rfl
    have hlogk : Nat.log 2 k = Nat.log 2 (k / 2) + 1 := by
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hk2]
    by_cases hr0 : (k - 1) / 2 = 0
    · have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      have h0 : balancedHeight 0 = 0 := rfl
      have h1 : balancedHeight 1 = 1 := by simp [balancedHeight]
      have h2 : balancedHeight 2 = 2 := by
        simp [balancedHeight, Nat.log_of_one_lt_of_le (by decide : 1 < 2) (le_refl 2)]
      simp [h0, h1, h2]
    · have hbr : balancedHeight ((k - 1) / 2) = Nat.log 2 ((k - 1) / 2) + 1 := by
        cases h : (k - 1) / 2 with
        | zero => omega
        | succ m => rfl
      have hle1 : (k - 1) / 2 ≤ k / 2 := by omega
      have hle2 : k / 2 ≤ ((k - 1) / 2) * 2 := by omega
      have hlog1 : Nat.log 2 ((k - 1) / 2) ≤ Nat.log 2 (k / 2) := Nat.log_mono_right hle1
      have hlog2 : Nat.log 2 (k / 2) ≤ Nat.log 2 ((k - 1) / 2) + 1 := by
        calc Nat.log 2 (k / 2)
            ≤ Nat.log 2 (((k - 1) / 2) * 2) := Nat.log_mono_right hle2
          _ = Nat.log 2 ((k - 1) / 2) + 1 := Nat.log_mul_base (by decide) hr0
      omega

/-- Build a balanced enhanced AVL tree representing `w` in `O(|w|)` worst-case time
(`main.tex:289-292`). Returns `(tree, time)`. -/
def makeString (enc : α → ZMod p) (b : ZMod p) (w : List α) : FeAVLTree α p × ℕ :=
  if h : w.length = 0 then
    (.nil, 1)
  else
    let m := w.length / 2
    let hm : m < w.length := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    let rl := makeString enc b (w.take m)
    let rr := makeString enc b (w.drop (m + 1))
    (mkNode enc b (w[m]'hm) rl.1 rr.1, rl.2 + rr.2 + 1)
termination_by w.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

private theorem makeString_spec_aux (enc : α → ZMod p) (b : ZMod p) (w : List α) :
    let res := makeString enc b w
    Valid enc b res.1 ∧ res.1.toList = w ∧ res.1.height = balancedHeight w.length ∧
      res.1.size = w.length ∧ res.2 = 2 * w.length + 1 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rw [makeString]
    by_cases h0 : w.length = 0
    · simp only [h0, ↓reduceDIte]
      have hw : w = [] := List.eq_nil_of_length_eq_zero h0
      subst hw
      subst hn
      exact ⟨valid_nil enc b, rfl, rfl, rfl, rfl⟩
    · simp only [h0, ↓reduceDIte]
      subst hn
      have hm : w.length / 2 < w.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hlen_l : (w.take (w.length / 2)).length = w.length / 2 :=
        List.length_take_of_le (Nat.le_of_lt hm)
      have hlen_r : (w.drop (w.length / 2 + 1)).length = (w.length - 1) / 2 := by
        rw [List.length_drop]; omega
      obtain ⟨hvl, hstrl, hhl, hsl, htl⟩ :=
        ih (w.take (w.length / 2)).length (by omega) (w.take (w.length / 2)) rfl
      obtain ⟨hvr, hstrr, hhr, hsr, htr⟩ :=
        ih (w.drop (w.length / 2 + 1)).length (by omega) (w.drop (w.length / 2 + 1)) rfl
      obtain ⟨hb1, hb2, hb3⟩ := balancedHeight_div_two w.length (Nat.pos_of_ne_zero h0)
      have hsplit : w.take (w.length / 2) ++
          w[w.length / 2]'hm :: w.drop (w.length / 2 + 1) = w := by
        simpa only [List.getElem_cons_drop hm] using List.take_append_drop (w.length / 2) w
      refine ⟨valid_mkNode _ hvl hvr (by rw [hhl, hhr, hlen_l, hlen_r]; omega)
          (by rw [hhl, hhr, hlen_l, hlen_r]; omega),
        by simp only [toList_mkNode, hstrl, hstrr, hsplit],
        by simp only [height_mkNode, hhl, hhr, hlen_l, hlen_r]; exact hb3,
        by simp only [mkNode, size_node, hsl, hsr, hlen_l, hlen_r]; omega,
        by omega⟩

/-- `makeString` builds a valid balanced `FeAVLTree` for `w` in `2 * |w| + 1` time and exact
space `|w|` (`main.tex:289-292`). -/
theorem makeString_spec (enc : α → ZMod p) (b : ZMod p) (w : List α) :
    let res := makeString enc b w
    Valid enc b res.1 ∧ res.1.toList = w ∧ res.1.size = w.length ∧
      res.2 = 2 * w.length + 1 := by
  obtain ⟨hv, hstr, -, hsz, htime⟩ := makeString_spec_aux enc b w
  exact ⟨hv, hstr, hsz, htime⟩

/-- Rank-based character access returning `(char?, steps)` (`main.tex:293-295`). -/
def access : FeAVLTree α p → ℕ → Option α × ℕ
  | .nil, _ => (none, 1)
  | .node c _ _ _ _ l r, i =>
    if i < l.size then
      let res := access l i
      (res.1, res.2 + 1)
    else if i = l.size then
      (some c, 1)
    else
      let res := access r (i - l.size - 1)
      (res.1, res.2 + 1)

/-- Rank access returns `t.toList[i]?` in at most `t.height + 1 ≤ 5 * log1 t.size` steps. -/
theorem access_spec {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) (i : ℕ) :
    (access t i).1 = t.toList[i]? ∧ (access t i).2 ≤ t.height + 1 := by
  induction t generalizing i with
  | nil => simp [access]
  | node c s h f pw l r ihl ihr =>
    obtain ⟨-, hh, -, -, -, -, hl, hr⟩ := ht
    simp only [access, toList_node, height_node]
    have hllen : l.size = l.toList.length := hl.size_eq_length
    split_ifs with hlt heq
    · obtain ⟨hacc, htime⟩ := ihl hl i
      refine ⟨?_, by omega⟩
      rw [hacc, List.getElem?_append_left (by omega)]
    · refine ⟨?_, by omega⟩
      rw [heq, hllen, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    · obtain ⟨hacc, htime⟩ := ihr hr (i - l.size - 1)
      refine ⟨?_, by omega⟩
      rw [hacc, List.getElem?_append_right (by omega), hllen]
      have hsub : i - l.toList.length = (i - l.toList.length - 1) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ, Nat.add_sub_cancel]

/-! ### AVL Join, Split, and Concatenate (`lem:splitconcat`, `main.tex:297-311`) -/

/-- AVL join of two valid trees `l` and `r` separated by pivot character `c`.
Returns `(joinedTree, steps, modifiedNodes)` with cost `O(|l.height - r.height| + 1)`. -/
def join (enc : α → ZMod p) (b : ZMod p) (l : FeAVLTree α p) (c : α) (r : FeAVLTree α p) :
    FeAVLTree α p × ℕ × ℕ :=
  if r.height + 1 < l.height then
    match l with
    | .nil => (mkNode enc b c .nil r, 1, 1)
    | .node lc _ _ _ _ ll lr =>
      let res := join enc b lr c r
      let bRes := balance enc b lc ll res.1
      (bRes.1, res.2.1 + bRes.2.1 + 1, res.2.2 + bRes.2.2)
  else if l.height + 1 < r.height then
    match r with
    | .nil => (mkNode enc b c l .nil, 1, 1)
    | .node rc _ _ _ _ rl rr =>
      let res := join enc b l c rl
      let bRes := balance enc b rc res.1 rr
      (bRes.1, res.2.1 + bRes.2.1 + 1, res.2.2 + bRes.2.2)
  else
    (mkNode enc b c l r, 1, 1)
termination_by l.numNodes + r.numNodes

/-- Full contract of `join`: preserves `Valid` and in-order string, keeps output height in
`[max l.height r.height, max l.height r.height + 1]`, and incurs at most
`4 * |l.height - r.height| + 1` time and `3 * |l.height - r.height| + 1` modified nodes. -/
theorem join_spec {enc : α → ZMod p} {b : ZMod p} {l r : FeAVLTree α p}
    (hl : Valid enc b l) (c : α) (hr : Valid enc b r) :
    let res := join enc b l c r
    Valid enc b res.1 ∧
      res.1.toList = l.toList ++ c :: r.toList ∧
      max l.height r.height ≤ res.1.height ∧
      res.1.height ≤ max l.height r.height + 1 ∧
      res.2.1 ≤ 4 * Int.natAbs ((l.height : ℤ) - r.height) + 1 ∧
      res.2.2 ≤ 3 * Int.natAbs ((l.height : ℤ) - r.height) + 1 := by
  induction hn : l.numNodes + r.numNodes using Nat.strong_induction_on generalizing l r with
  | _ n ih =>
    rw [join.eq_def]
    by_cases hleft : r.height + 1 < l.height
    · simp only [hleft, ↓reduceIte]
      cases l with
      | nil => simp only [height_nil] at hleft; omega
      | node lc ls lh lf lpw ll lr =>
        obtain ⟨-, hlh, hll_lr, hlr_ll, -, -, hll, hlr_v⟩ := hl
        simp only [height_node, numNodes_node] at hleft hlh hn
        obtain ⟨hvj, hstrj, hhj_lo, hhj_hi, htj, hmj⟩ :=
          ih (lr.numNodes + r.numNodes) (by omega) hlr_v hr rfl
        have hlr_ge_r : r.height ≤ lr.height := by omega
        have hbal_pre1 : ll.height ≤ (join enc b lr c r).1.height + 2 := by omega
        have hbal_pre2 : (join enc b lr c r).1.height ≤ ll.height + 2 := by omega
        obtain ⟨hvb, hstrb, hhb_lo, hhb_hi, hhb_eq, htb, hmb⟩ :=
          balance_spec lc hll hvj hbal_pre1 hbal_pre2
        have hlo : lh ≤ (balance enc b lc ll (join enc b lr c r).1).1.height := by
          by_cases hdiff : (join enc b lr c r).1.height ≤ ll.height + 1
          · have heq := hhb_eq (by omega) hdiff; omega
          · omega
        have hhi : (balance enc b lc ll (join enc b lr c r).1).1.height ≤ lh + 1 := by
          by_cases hlr_lt : lr.height < ll.height
          · have : (join enc b lr c r).1.height ≤ ll.height := by omega
            omega
          · omega
        refine ⟨hvb, by simp only [hstrb, hstrj, toList_node, List.append_assoc, List.cons_append],
          by simp only [height_node]; omega, by simp only [height_node]; omega,
          by simp only [height_node]; omega, by simp only [height_node]; omega⟩
    · simp only [hleft, ↓reduceIte]
      by_cases hright : l.height + 1 < r.height
      · simp only [hright, ↓reduceIte]
        cases r with
        | nil => simp only [height_nil] at hright; omega
        | node rc rs rh rf rpw rl rr =>
          obtain ⟨-, hrh, hrl_rr, hrr_rl, -, -, hrl_v, hrr⟩ := hr
          simp only [height_node, numNodes_node] at hleft hright hrh hn
          obtain ⟨hvj, hstrj, hhj_lo, hhj_hi, htj, hmj⟩ :=
            ih (l.numNodes + rl.numNodes) (by omega) hl hrl_v rfl
          have hrl_ge_l : l.height ≤ rl.height := by omega
          have hbal_pre1 : (join enc b l c rl).1.height ≤ rr.height + 2 := by omega
          have hbal_pre2 : rr.height ≤ (join enc b l c rl).1.height + 2 := by omega
          obtain ⟨hvb, hstrb, hhb_lo, hhb_hi, hhb_eq, htb, hmb⟩ :=
            balance_spec rc hvj hrr hbal_pre1 hbal_pre2
          have hlo : rh ≤ (balance enc b rc (join enc b l c rl).1 rr).1.height := by
            by_cases hdiff : (join enc b l c rl).1.height ≤ rr.height + 1
            · have heq := hhb_eq hdiff (by omega); omega
            · omega
          have hhi : (balance enc b rc (join enc b l c rl).1 rr).1.height ≤ rh + 1 := by
            by_cases hrl_lt : rl.height < rr.height
            · have : (join enc b l c rl).1.height ≤ rr.height := by omega
              omega
            · omega
          refine ⟨hvb, by
              simp only [hstrb, hstrj, toList_node, List.append_assoc, List.cons_append],
            by simp only [height_node]; omega, by simp only [height_node]; omega,
            by simp only [height_node]; omega, by simp only [height_node]; omega⟩
      · simp only [hright, ↓reduceIte]
        exact ⟨valid_mkNode c hl hr (by omega) (by omega), rfl, by simp, by simp; omega,
          by omega, by omega⟩

/-- Remove the rightmost element from a nonempty enhanced AVL tree.
Returns `(remainingTree, rightmostChar, steps, modifiedNodes)`. -/
def splitMax (enc : α → ZMod p) (b : ZMod p) (c : α) (l r : FeAVLTree α p) :
    FeAVLTree α p × α × ℕ × ℕ :=
  match r with
  | .nil => (l, c, 1, 0)
  | .node rc _ _ _ _ rl rr =>
    let res := splitMax enc b rc rl rr
    let bRes := balance enc b c l res.1
    (bRes.1, res.2.1, res.2.2.1 + bRes.2.1 + 1, res.2.2.2 + bRes.2.2)

private theorem splitMax_spec {enc : α → ZMod p} {b : ZMod p} {c : α} {s h : ℕ} {f pw : ZMod p}
    {l r : FeAVLTree α p} (ht : Valid enc b (.node c s h f pw l r)) :
    let res := splitMax enc b c l r
    Valid enc b res.1 ∧
      res.1.toList ++ [res.2.1] = (FeAVLTree.node c s h f pw l r).toList ∧
      res.1.height ≤ h ∧ h ≤ res.1.height + 1 ∧
      res.2.2.1 ≤ 4 * h ∧ res.2.2.2 ≤ 3 * h := by
  induction r generalizing c s h f pw l with
  | nil =>
    obtain ⟨-, hh, hlr, -, -, -, hl, -⟩ := ht
    simp only [height_nil] at hh hlr
    simp only [splitMax, toList_node, toList_nil]
    exact ⟨hl, by simp, by omega, by omega, by omega, by omega⟩
  | node rc rs rh rf rpw rl rr _ ihr =>
    obtain ⟨-, hh, hlr, hrl, -, -, hl, hr⟩ := ht
    simp only [height_node] at hh hlr hrl
    obtain ⟨hvr, hstrr, hhr_le, hhr_ge, htr, hmr⟩ := ihr hr
    obtain ⟨hvb, hstrb, hhb_lo, hhb_hi, hhb_eq, htb, hmb⟩ :=
      balance_spec c hl hvr (by omega) (by omega)
    have hlo : h ≤ (balance enc b c l (splitMax enc b rc rl rr).1).1.height + 1 := by
      by_cases hdiff : l.height ≤ (splitMax enc b rc rl rr).1.height + 1
      · have heq := hhb_eq hdiff (by omega); omega
      · omega
    have hhi : (balance enc b c l (splitMax enc b rc rl rr).1).1.height ≤ h := by
      by_cases hdiff : l.height ≤ (splitMax enc b rc rl rr).1.height + 1
      · have heq := hhb_eq hdiff (by omega); omega
      · omega
    simp only [splitMax]
    refine ⟨hvb, ?_, hhi, hlo, by omega, by omega⟩
    rw [hstrb, toList_node, List.append_assoc, List.cons_append, hstrr, toList_node]

/-- Rank-based split at position `i`: partitions `t` into `(left, right)` representing
`(t.toList).take i` and `(t.toList).drop i`, returning `(left, right, steps, modifiedNodes)`. -/
def split (enc : α → ZMod p) (b : ZMod p) :
    FeAVLTree α p → ℕ → FeAVLTree α p × FeAVLTree α p × ℕ × ℕ
  | .nil, _ => (.nil, .nil, 1, 0)
  | .node c _ _ _ _ l r, i =>
    if i ≤ l.size then
      let res := split enc b l i
      let jRes := join enc b res.2.1 c r
      (res.1, jRes.1, res.2.2.1 + jRes.2.1 + 1, res.2.2.2 + jRes.2.2)
    else
      let res := split enc b r (i - l.size - 1)
      let jRes := join enc b l c res.1
      (jRes.1, res.2.1, res.2.2.1 + jRes.2.1 + 1, res.2.2.2 + jRes.2.2)

/-- Telescoping potential invariant for `split` (Blelloch--Ferizovic--Sun / Tarjan analysis):
`time ≤ 6 * t.height + 4 * left.height + 4 * right.height + 1` and
`mods ≤ 4 * t.height + 3 * left.height + 3 * right.height`. -/
private theorem split_potential {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) (i : ℕ) :
    let res := split enc b t i
    Valid enc b res.1 ∧ Valid enc b res.2.1 ∧
      res.1.toList = t.toList.take i ∧ res.2.1.toList = t.toList.drop i ∧
      res.1.height ≤ t.height ∧ res.2.1.height ≤ t.height ∧
      res.2.2.1 ≤ 6 * t.height + 4 * res.1.height + 4 * res.2.1.height + 1 ∧
      res.2.2.2 ≤ 4 * t.height + 3 * res.1.height + 3 * res.2.1.height := by
  induction t generalizing i with
  | nil =>
    simp only [split, toList_nil, List.take_nil, List.drop_nil, height_nil]
    exact ⟨valid_nil enc b, valid_nil enc b, trivial, trivial, le_rfl, le_rfl, by omega, by omega⟩
  | node c s h f pw l r ihl ihr =>
    obtain ⟨-, hh, hlr, hrl, -, -, hl, hr⟩ := ht
    have hllen : l.size = l.toList.length := hl.size_eq_length
    simp only [split, height_node, toList_node]
    by_cases hle : i ≤ l.size
    · simp only [hle, ↓reduceIte]
      obtain ⟨hv1, hv2, hstr1, hstr2, hh1, hh2, ht1, hm1⟩ := ihl hl i
      obtain ⟨hvj, hstrj, hhj_lo, hhj_hi, htj, hmj⟩ := join_spec hv2 c hr
      have htake : (l.toList ++ c :: r.toList).take i = l.toList.take i := by
        rw [List.take_append_of_le_length (by omega)]
      have hdrop : (l.toList ++ c :: r.toList).drop i = l.toList.drop i ++ c :: r.toList := by
        rw [List.drop_append_of_le_length (by omega)]
      refine ⟨hv1, hvj, by rw [hstr1, htake], by rw [hstrj, hstr2, hdrop],
        by omega, by omega, by omega, by omega⟩
    · simp only [hle, ↓reduceIte]
      obtain ⟨hv1, hv2, hstr1, hstr2, hh1, hh2, ht1, hm1⟩ := ihr hr (i - l.size - 1)
      obtain ⟨hvj, hstrj, hhj_lo, hhj_hi, htj, hmj⟩ := join_spec hl c hv1
      have htake : (l.toList ++ c :: r.toList).take i =
          l.toList ++ c :: r.toList.take (i - l.size - 1) := by
        rw [List.take_append, List.take_of_length_le (by omega), hllen]
        have hsub : i - l.toList.length = (i - l.toList.length - 1) + 1 := by omega
        rw [hsub, List.take_succ_cons, Nat.add_sub_cancel]
      have hdrop : (l.toList ++ c :: r.toList).drop i = r.toList.drop (i - l.size - 1) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hllen]
        have hsub : i - l.toList.length = (i - l.toList.length - 1) + 1 := by omega
        rw [hsub, List.drop_succ_cons, Nat.add_sub_cancel]
      refine ⟨hvj, hv2, by rw [hstrj, hstr1, htake], by rw [hstr2, hdrop],
        by omega, by omega, by omega, by omega⟩

/-- Complete `O(log n)` specification of `split` (`lem:splitconcat`, `main.tex:303-311`). -/
theorem split_spec {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) (i : ℕ) :
    let res := split enc b t i
    Valid enc b res.1 ∧ Valid enc b res.2.1 ∧
      res.1.toList = t.toList.take i ∧ res.2.1.toList = t.toList.drop i ∧
      res.2.2.1 ≤ 57 * log1 t.size ∧ res.2.2.2 ≤ 40 * log1 t.size := by
  obtain ⟨hv1, hv2, hstr1, hstr2, hh1, hh2, ht1, hm1⟩ := split_potential ht i
  have hh := ht.height_le_four_mul_log1
  have h1 := one_le_log1 t.size
  exact ⟨hv1, hv2, hstr1, hstr2, by omega, by omega⟩

/-- Sequence concatenation of two enhanced AVL trees (`main.tex:299-305`).
Returns `(mergedTree, steps, modifiedNodes)`. -/
def concat (enc : α → ZMod p) (b : ZMod p) (t1 t2 : FeAVLTree α p) :
    FeAVLTree α p × ℕ × ℕ :=
  match t1 with
  | .nil => (t2, 1, 0)
  | .node c _ _ _ _ l r =>
    let sm := splitMax enc b c l r
    let jr := join enc b sm.1 sm.2.1 t2
    (jr.1, sm.2.2.1 + jr.2.1 + 1, sm.2.2.2 + jr.2.2)

/-- Complete `O(log (|t1| + |t2|))` specification of `concat` (`lem:splitconcat`). -/
theorem concat_spec {enc : α → ZMod p} {b : ZMod p} {t1 t2 : FeAVLTree α p}
    (h1 : Valid enc b t1) (h2 : Valid enc b t2) :
    let res := concat enc b t1 t2
    Valid enc b res.1 ∧ res.1.toList = t1.toList ++ t2.toList ∧
      res.2.1 ≤ 35 * log1 (t1.size + t2.size) ∧ res.2.2 ≤ 26 * log1 (t1.size + t2.size) := by
  have hlog1 : log1 t1.size ≤ log1 (t1.size + t2.size) := log1_mono (Nat.le_add_right _ _)
  have hlog2 : log1 t2.size ≤ log1 (t1.size + t2.size) := log1_mono (Nat.le_add_left _ _)
  have hpos := one_le_log1 (t1.size + t2.size)
  have hh1 : t1.height ≤ 4 * log1 (t1.size + t2.size) :=
    h1.height_le_four_mul_log1.trans (by omega)
  have hh2 : t2.height ≤ 4 * log1 (t1.size + t2.size) :=
    h2.height_le_four_mul_log1.trans (by omega)
  cases t1 with
  | nil =>
    simp only [concat, toList_nil, List.nil_append]
    exact ⟨h2, trivial, by omega, by omega⟩
  | node c s h f pw l r =>
    obtain ⟨hvsm, hstrsm, hhsm_le, hhsm_ge, htsm, hmsm⟩ := splitMax_spec h1
    obtain ⟨hvj, hstrj, -, -, htj, hmj⟩ := join_spec hvsm _ h2
    simp only [concat]
    simp only [height_node] at hh1
    refine ⟨hvj, ?_, by omega, by omega⟩
    rw [hstrj, ← List.singleton_append, ← List.append_assoc, hstrsm]

/-! ### Non-Persistent Range Fingerprint with Tree Restoration (`main.tex:315-328`) -/

/-- Non-persistent substring fingerprint query `s[i .. i + len - 1]`: splits `t` into three parts,
reads the middle root fingerprint, and concatenates the three parts back (`main.tex:315-318`).
Returns `(fingerprint, restoredTree, time, modifiedNodes)`. -/
def rangeFpRestore (enc : α → ZMod p) (b : ZMod p) (t : FeAVLTree α p) (i len : ℕ) :
    ZMod p × FeAVLTree α p × ℕ × ℕ :=
  let s1 := split enc b t i
  let s2 := split enc b s1.2.1 len
  let fpVal := s2.1.fp
  let c1 := concat enc b s1.1 s2.1
  let c2 := concat enc b c1.1 s2.2.1
  (fpVal, c2.1, s1.2.2.1 + s2.2.2.1 + c1.2.1 + c2.2.1 + 1,
    s1.2.2.2 + s2.2.2.2 + c1.2.2 + c2.2.2)

/-- Full specification of `rangeFpRestore`: returns the exact Karp--Rabin fingerprint of
`substr t.toList i len`, restores a valid tree representing `t.toList`, and runs in `O(log |t|)`
worst-case time and modified nodes (`lem:rangefp`, `main.tex:320-328`). -/
theorem rangeFpRestore_spec {enc : α → ZMod p} {b : ZMod p} {t : FeAVLTree α p}
    (ht : Valid enc b t) (i len : ℕ) :
    let res := rangeFpRestore enc b t i len
    res.1 = krFingerprint b ((substr t.toList i len).map enc) ∧
      Valid enc b res.2.1 ∧ res.2.1.toList = t.toList ∧
      res.2.2.1 ≤ 185 * log1 t.size ∧ res.2.2.2 ≤ 132 * log1 t.size := by
  dsimp only [rangeFpRestore]
  obtain ⟨hv1, hv2, hstr1, hstr2, ht1, hm1⟩ := split_spec ht i
  obtain ⟨hv21, hv22, hstr21, hstr22, ht2, hm2⟩ := split_spec hv2 len
  obtain ⟨hvc1, hstrc1, htc1, hmc1⟩ := concat_spec hv1 hv21
  obtain ⟨hvc2, hstrc2, htc2, hmc2⟩ := concat_spec hvc1 hv22
  have hsz_t : t.size = t.toList.length := ht.size_eq_length
  have hsz2 : (split enc b t i).2.1.size ≤ t.size := by
    rw [hv2.size_eq_length, hstr2, hsz_t, List.length_drop]; exact Nat.sub_le _ _
  have hsz121 : (split enc b t i).1.size + (split enc b (split enc b t i).2.1 len).1.size ≤
      t.size := by
    rw [hv1.size_eq_length, hv21.size_eq_length, hstr1, hstr21, hstr2, hsz_t,
      List.length_take, List.length_take, List.length_drop]
    omega
  have hszc12 : (concat enc b (split enc b t i).1
      (split enc b (split enc b t i).2.1 len).1).1.size +
      (split enc b (split enc b t i).2.1 len).2.1.size = t.size := by
    rw [hvc1.size_eq_length, hv22.size_eq_length, hstrc1, hstr1, hstr21, hstr22, hstr2, hsz_t]
    have hrest : t.toList.take i ++ (t.toList.drop i).take len ++ (t.toList.drop i).drop len =
        t.toList := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    have hlen := congrArg List.length hrest
    simpa only [List.length_append] using hlen
  have hlog2 : log1 (split enc b t i).2.1.size ≤ log1 t.size := log1_mono hsz2
  have hlog121 : log1 ((split enc b t i).1.size +
      (split enc b (split enc b t i).2.1 len).1.size) ≤ log1 t.size := log1_mono hsz121
  have hpos := one_le_log1 t.size
  refine ⟨?_, hvc2, ?_, ?_, ?_⟩
  · rw [hv21.fp_eq, hstr21, hstr2, take_drop_eq_substr]
  · rw [hstrc2, hstrc1, hstr1, hstr21, hstr22, hstr2, List.append_assoc,
      List.take_append_drop, List.take_append_drop]
  · rw [hszc12] at htc2
    omega
  · rw [hszc12] at hmc2
    omega

end Core

end FeAVLTree

/-! ### Instantiating `SequenceTreeFamily` (`def:logpath`) and `FPSeqFamily` -/

/-- The enhanced AVL-tree sequence family over alphabet `α` with Karp--Rabin parameters `(enc, b)`.
-/
def feAVLSequenceTreeFamily {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    SequenceTreeFamily α where
  Tree := FeAVLTree α p
  Valid := FeAVLTree.Valid enc b
  str := FeAVLTree.toList
  numNodes := FeAVLTree.size
  height := FeAVLTree.height
  access := FeAVLTree.access
  split := FeAVLTree.split enc b
  concat := FeAVLTree.concat enc b
  numNodes_eq_length _ ht := ht.size_eq_length
  access_spec _ i ht := (FeAVLTree.access_spec ht i).1
  split_spec t i ht := by
    obtain ⟨hv1, hv2, hstr1, hstr2, -, -⟩ := FeAVLTree.split_spec ht i
    exact ⟨hv1, hv2, hstr1, hstr2⟩
  concat_spec t1 t2 h1 h2 := by
    obtain ⟨hv, hstr, -, -⟩ := FeAVLTree.concat_spec h1 h2
    exact ⟨hv, hstr⟩

/-- Enhanced AVL trees satisfy **Definition 1 (`def:logpath`, `main.tex:210-213`)**, the
logarithmic update-path property. -/
theorem feAVL_hasLogUpdatePath {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    HasLogUpdatePath (feAVLSequenceTreeFamily enc b) := by
  rw [hasLogUpdatePath_iff]
  refine ⟨57, by decide, ?_, ?_, ?_, ?_⟩
  · intro t ht
    dsimp only [feAVLSequenceTreeFamily] at ht ⊢
    have h := ht.height_le_four_mul_log1
    omega
  · intro t i ht
    dsimp only [feAVLSequenceTreeFamily] at ht ⊢
    have h1 := (FeAVLTree.access_spec ht i).2
    have h2 := ht.height_le_four_mul_log1
    have h3 := one_le_log1 t.size
    omega
  · intro t i ht
    dsimp only [feAVLSequenceTreeFamily] at ht ⊢
    obtain ⟨-, -, -, -, ht1, hm1⟩ := FeAVLTree.split_spec ht i
    exact ⟨ht1, by omega⟩
  · intro t1 t2 h1 h2
    dsimp only [feAVLSequenceTreeFamily] at h1 h2 ⊢
    obtain ⟨-, -, ht1, hm1⟩ := FeAVLTree.concat_spec h1 h2
    exact ⟨by omega, by omega⟩

/-- Fingerprinted-sequence instance for ephemeral `FeAVLTree`, enabling the generic `fpEqual`
and `fpLce` engine. -/
def feAVLFPSeqFamily {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    FPSeqFamily α p enc b where
  Seq := FeAVLTree α p
  Valid := FeAVLTree.Valid enc b
  str := FeAVLTree.toList
  len := FeAVLTree.size
  fp := FeAVLTree.fp
  takePrefix t k :=
    let res := FeAVLTree.split enc b t k
    (res.1, res.2.2.1, res.2.2.2)
  dropPrefix t i :=
    let res := FeAVLTree.split enc b t i
    (res.2.1, res.2.2.1, res.2.2.2)
  cTime := 57
  cSpace := 40
  cTime_pos := by decide
  len_eq _ ht := ht.size_eq_length
  fp_eq _ ht := ht.fp_eq
  takePrefix_spec t k ht := by
    obtain ⟨hv1, -, hstr1, -, htime, hmod⟩ := FeAVLTree.split_spec ht k
    exact ⟨hv1, hstr1, htime, hmod⟩
  dropPrefix_spec t i ht := by
    obtain ⟨-, hv2, -, hstr2, htime, hmod⟩ := FeAVLTree.split_spec ht i
    exact ⟨hv2, hstr2, htime, hmod⟩

/-- Ephemeral `FeAVL` substring equality query (`cor:equal`). -/
def feAVLEqual {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (s : FeAVLTree α p) (i : ℕ) (t : FeAVLTree α p) (j len : ℕ) : Bool × ℕ × ℕ :=
  fpEqual (feAVLFPSeqFamily enc b) s i t j len

/-- Ephemeral `FeAVL` LCE query (`lem:lce`). -/
def feAVLLce {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (s : FeAVLTree α p) (i : ℕ) (t : FeAVLTree α p) (j : ℕ) : ℕ × ℕ × ℕ :=
  fpLce (feAVLFPSeqFamily enc b) s i t j

/-! ### Headline Section 3 Theorems (`lem:splitconcat`, `lem:rangefp`, `cor:equal`, `lem:lce`,
`thm:dynamic`) -/

/-- **Lemma 1 (`lem:splitconcat`, `main.tex:303-305`)**: in the enhanced AVL tree, rank split and
concatenate take `O(log n)` worst-case time and modify `O(log n)` nodes, where `n` is the total
number of nodes in the input tree or trees. -/
theorem lemma_splitconcat {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      (∀ t i, FeAVLTree.Valid enc b t →
        let res := FeAVLTree.split enc b t i
        FeAVLTree.Valid enc b res.1 ∧ FeAVLTree.Valid enc b res.2.1 ∧
          res.1.toList = t.toList.take i ∧ res.2.1.toList = t.toList.drop i ∧
          res.2.2.1 ≤ C * log1 t.size ∧ res.2.2.2 ≤ C * log1 t.size) ∧
      (∀ t1 t2, FeAVLTree.Valid enc b t1 → FeAVLTree.Valid enc b t2 →
        let res := FeAVLTree.concat enc b t1 t2
        FeAVLTree.Valid enc b res.1 ∧ res.1.toList = t1.toList ++ t2.toList ∧
          res.2.1 ≤ C * log1 (t1.size + t2.size) ∧ res.2.2 ≤ C * log1 (t1.size + t2.size)) := by
  refine ⟨57, by decide, ?_, ?_⟩
  · intro t i ht
    obtain ⟨hv1, hv2, hstr1, hstr2, htime, hmod⟩ := FeAVLTree.split_spec ht i
    exact ⟨hv1, hv2, hstr1, hstr2, htime, by omega⟩
  · intro t1 t2 h1 h2
    obtain ⟨hv, hstr, htime, hmod⟩ := FeAVLTree.concat_spec h1 h2
    exact ⟨hv, hstr, by omega, by omega⟩

/-- **Lemma 2 (`lem:rangefp`, `main.tex:320-322`)**: the fingerprint of any substring
`s[i .. i + len - 1]` of a represented string `s` can be obtained in `O(log |s|)` worst-case time
(while restoring the tree in the non-persistent structure). -/
theorem lemma_rangefp {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      ∀ t i len, FeAVLTree.Valid enc b t →
        let res := FeAVLTree.rangeFpRestore enc b t i len
        res.1 = krFingerprint b ((substr t.toList i len).map enc) ∧
          FeAVLTree.Valid enc b res.2.1 ∧ res.2.1.toList = t.toList ∧
          res.2.2.1 ≤ C * log1 t.size ∧ res.2.2.2 ≤ C * log1 t.size := by
  refine ⟨185, by decide, fun t i len ht => ?_⟩
  obtain ⟨hfp, hv, hstr, htime, hmod⟩ := FeAVLTree.rangeFpRestore_spec ht i len
  exact ⟨hfp, hv, hstr, htime, by omega⟩

/-- **Corollary 1 (`cor:equal`, `main.tex:330-332`)**: substring equality `equal(s, i, t, j, len)`
is answered in `O(log (|s| + |t|))` worst-case time and is correct w.h.p. (zero false negatives;
collision probability at most `(len - 1) / (p - 1)` over uniform nonzero `b ∈ {1, ..., p - 1}`). -/
theorem corollary_equal {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    {enc : α → ZMod p} (henc : Function.Injective enc) :
    ∃ C : ℕ, 0 < C ∧
      (∀ (b : ZMod p) (s t : FeAVLTree α p) (i j len : ℕ),
        FeAVLTree.Valid enc b s → FeAVLTree.Valid enc b t →
        let res := feAVLEqual enc b s i t j len
        res.1 = krEqualPure enc b s.toList i t.toList j len ∧
          res.2.1 ≤ C * log1 (s.size + t.size)) ∧
      (∀ (s t : List α) (i j len : ℕ),
        i + len ≤ s.length → j + len ≤ t.length →
        (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
          { b | krEqualPure enc b.val s i t j len ≠ decide (substr s i len = substr t j len) } ≤
          ((len - 1 : ℕ) : ℝ≥0∞) / (p - 1 : ℕ)) := by
  refine ⟨231, by decide, ?_, ?_⟩
  · intro b s t i j len hs ht
    dsimp only [feAVLEqual]
    obtain ⟨heq, htime, -⟩ := fpEqual_spec (feAVLFPSeqFamily enc b) hs ht i j len
    have hpos := one_le_log1 (s.size + t.size)
    have htime' : (fpEqual (feAVLFPSeqFamily enc b) s i t j len).2.1 ≤
        4 * 57 * log1 (s.size + t.size) + 3 := htime
    exact ⟨heq, by omega⟩
  · intro s t i j len hs ht
    exact krEqualPure_error_prob_le henc hs ht

/-- **Lemma 3 (`lem:lce`, `main.tex:355-358`)**: an LCE query with answer `ℓ` is answered in
`O(log n + log² ℓ)` worst-case time (deterministically in terms of the returned answer `ans`,
which equals `ℓ = lce s i t j` w.h.p., with error probability at most
`((2 * log1 n + 3) * n) / (p - 1)`). -/
theorem lemma_lce {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    {enc : α → ZMod p} (henc : Function.Injective enc) :
    ∃ C : ℕ, 0 < C ∧
      (∀ (b : ZMod p) (s t : FeAVLTree α p) (i j : ℕ),
        FeAVLTree.Valid enc b s → FeAVLTree.Valid enc b t →
        let res := feAVLLce enc b s i t j
        res.1 = krLcePure enc b s.toList i t.toList j ∧
          res.2.1 ≤ C * (log1 (s.size + t.size) + (log1 res.1) ^ 2)) ∧
      (∀ (s t : List α) (i j : ℕ),
        (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
          { b | krLcePure enc b.val s i t j ≠ lce s i t j } ≤
          (((2 * log1 (s.length + t.length) + 3) * (s.length + t.length) : ℕ) : ℝ≥0∞) /
            (p - 1 : ℕ)) := by
  refine ⟨3712, by decide, ?_, ?_⟩
  · intro b s t i j hs ht
    dsimp only [feAVLLce]
    obtain ⟨heq, htime, -⟩ := fpLce_spec (feAVLFPSeqFamily enc b) hs ht i j
    have htime' : (fpLce (feAVLFPSeqFamily enc b) s i t j).2.1 ≤
        (16 * 57 + 10) * log1 (s.size + t.size) +
          (64 * 57 + 64) * (log1 (fpLce (feAVLFPSeqFamily enc b) s i t j).1) ^ 2 := htime
    exact ⟨heq, by omega⟩
  · intro s t i j
    exact krLcePure_error_prob_le henc s i t j

/-- **Theorem 2 (`thm:dynamic`, `main.tex:368-370`)**: the ephemeral `FeAVL` dynamic string data
structure uses exact space equal to the total length of the represented strings (linear space)
and supports `makeString(w)` in `O(|w|)` worst-case time, `access`, `split`, and `concat` in
`O(log n)` worst-case time, substring equality in `O(log n)` worst-case time w.h.p., and LCE in
`O(log n + log² ℓ)` worst-case time w.h.p. -/
theorem theorem_dynamic {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    {enc : α → ZMod p} (henc : Function.Injective enc) :
    ∃ C : ℕ, 0 < C ∧
      -- Linear space across any collection (forest) of valid strings
      (∀ (b : ZMod p) (forest : List (FeAVLTree α p)),
        (∀ t ∈ forest, FeAVLTree.Valid enc b t) →
        (forest.map FeAVLTree.numNodes).sum = (forest.map (fun t => t.toList.length)).sum) ∧
      -- `makeString` in `O(|w|)` worst-case time
      (∀ (b : ZMod p) (w : List α),
        let res := FeAVLTree.makeString enc b w
        FeAVLTree.Valid enc b res.1 ∧ res.1.toList = w ∧ res.2 ≤ C * (w.length + 1)) ∧
      -- `access`, `split`, `concat` in `O(log n)` worst-case time
      (∀ (b : ZMod p) (t : FeAVLTree α p) (i : ℕ), FeAVLTree.Valid enc b t →
        (FeAVLTree.access t i).1 = t.toList[i]? ∧
          (FeAVLTree.access t i).2 ≤ C * log1 t.size) ∧
      (∀ (b : ZMod p) (t : FeAVLTree α p) (i : ℕ), FeAVLTree.Valid enc b t →
        let res := FeAVLTree.split enc b t i
        FeAVLTree.Valid enc b res.1 ∧ FeAVLTree.Valid enc b res.2.1 ∧
          res.1.toList = t.toList.take i ∧ res.2.1.toList = t.toList.drop i ∧
          res.2.2.1 ≤ C * log1 t.size) ∧
      (∀ (b : ZMod p) (t1 t2 : FeAVLTree α p),
        FeAVLTree.Valid enc b t1 → FeAVLTree.Valid enc b t2 →
        let res := FeAVLTree.concat enc b t1 t2
        FeAVLTree.Valid enc b res.1 ∧ res.1.toList = t1.toList ++ t2.toList ∧
          res.2.1 ≤ C * log1 (t1.size + t2.size)) ∧
      -- `equal` in `O(log n)` worst-case time w.h.p.
      (∀ (b : ZMod p) (s t : FeAVLTree α p) (i j len : ℕ),
        FeAVLTree.Valid enc b s → FeAVLTree.Valid enc b t →
        (feAVLEqual enc b s i t j len).1 = krEqualPure enc b s.toList i t.toList j len ∧
          (feAVLEqual enc b s i t j len).2.1 ≤ C * log1 (s.size + t.size)) ∧
      (∀ (s t : List α) (i j len : ℕ), i + len ≤ s.length → j + len ≤ t.length →
        (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
          { b | krEqualPure enc b.val s i t j len ≠ decide (substr s i len = substr t j len) } ≤
          ((len - 1 : ℕ) : ℝ≥0∞) / (p - 1 : ℕ)) ∧
      -- `lce` in `O(log n + log² ℓ)` worst-case time w.h.p.
      (∀ (b : ZMod p) (s t : FeAVLTree α p) (i j : ℕ),
        FeAVLTree.Valid enc b s → FeAVLTree.Valid enc b t →
        let res := feAVLLce enc b s i t j
        res.1 = krLcePure enc b s.toList i t.toList j ∧
          res.2.1 ≤ C * (log1 (s.size + t.size) + (log1 res.1) ^ 2)) ∧
      (∀ (s t : List α) (i j : ℕ),
        (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
          { b | krLcePure enc b.val s i t j ≠ lce s i t j } ≤
          (((2 * log1 (s.length + t.length) + 3) * (s.length + t.length) : ℕ) : ℝ≥0∞) /
            (p - 1 : ℕ)) := by
  refine ⟨3712, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b forest _
    congr 1
    refine List.map_congr_left fun t _ => t.numNodes_eq_toList_length
  · intro b w
    obtain ⟨hv, hstr, -, htime⟩ := FeAVLTree.makeString_spec enc b w
    exact ⟨hv, hstr, by omega⟩
  · intro b t i ht
    obtain ⟨hacc, htime⟩ := FeAVLTree.access_spec ht i
    have hh := ht.height_le_four_mul_log1
    have hpos := one_le_log1 t.size
    exact ⟨hacc, by omega⟩
  · intro b t i ht
    obtain ⟨hv1, hv2, hstr1, hstr2, htime, -⟩ := FeAVLTree.split_spec ht i
    exact ⟨hv1, hv2, hstr1, hstr2, by omega⟩
  · intro b t1 t2 h1 h2
    obtain ⟨hv, hstr, htime, -⟩ := FeAVLTree.concat_spec h1 h2
    exact ⟨hv, hstr, by omega⟩
  · intro b s t i j len hs ht
    obtain ⟨heq, htime, -⟩ := fpEqual_spec (feAVLFPSeqFamily enc b) hs ht i j len
    have hpos := one_le_log1 (s.size + t.size)
    change (fpEqual (feAVLFPSeqFamily enc b) s i t j len).1 = _ ∧
      (fpEqual (feAVLFPSeqFamily enc b) s i t j len).2.1 ≤ _
    have htime' : (fpEqual (feAVLFPSeqFamily enc b) s i t j len).2.1 ≤
        4 * 57 * log1 (s.size + t.size) + 3 := htime
    exact ⟨heq, by omega⟩
  · intro s t i j len hs ht
    exact krEqualPure_error_prob_le henc hs ht
  · intro b s t i j hs ht
    dsimp only [feAVLLce]
    obtain ⟨heq, htime, -⟩ := fpLce_spec (feAVLFPSeqFamily enc b) hs ht i j
    have htime' : (fpLce (feAVLFPSeqFamily enc b) s i t j).2.1 ≤
        (16 * 57 + 10) * log1 (s.size + t.size) +
          (64 * 57 + 64) * (log1 (fpLce (feAVLFPSeqFamily enc b) s i t j).1) ^ 2 := htime
    exact ⟨heq, by omega⟩
  · intro s t i j
    exact krLcePure_error_prob_le henc s i t j

end Papers.arxiv_2607_01580

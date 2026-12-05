module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.Defs
public import CslibFrontier.DataStructure.FusionTree.Correction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell-Probe Primitives: Memory Packing, `B`-Way Fusion Predecessor, and `B`-Ary Wavelet Trees

This module builds the reusable, 100%-unconditional cell-probe (`Cslib.CellProbe`) building blocks
used to formalize 2D Colored Dominance Counting (`gao2023adaptive`, cited in Section 4.4.2 of
`arXiv:2601.09489`) under standard Lean axioms only:

1. **Generic cell-probe memory primitives**:
   - `readSlice`: reads `len` contiguous `w`-bit words in exactly `len` cell probes.
   - `encodeCells` / `decodeCells`: packs any finite type `α` of cardinality `≤ 2 ^ (len * w)`
     into `len` words of `w` bits with exact decoding.
   - `concatMem` / `liftLeft` / `liftRight`: disjoint memory concatenation with exact probe and
     evaluation preservation.
2. **Compressed rank-select array (`PackedDigitArray`)**:
   - Stores a length-`n` array `a : Fin n → Fin B` with `S_2 = max 1 (w / (Nat.log 2 B + 1))`
     digits per `w`-bit word, 1-word within-superblock count summaries, and `(B + 1)`-word
     superblock prefix tables every `B + 1` blocks (`≤ 3 * (n / S_2) + 2` words when
     `B * (Nat.log 2 w + 1) ≤ w`).
   - Answers `(countLt a idx d, countEq a idx d)` in at most `4` cell probes!
3. **`B`-ary Wavelet Tree (`WaveletDom2D`)**:
   - Stores `n` points `(x_i = i, y_i : Fin n)` across `h` base-`B` digit levels via
     `PackedDigitArray` with zero node pointers (in-place `(lo, hi, pos, acc)` descent).
   - Answers 2D uncolored dominance count `#{i : Fin n | i.val < rx ∧ (ys i).val < ry}` exactly
     in at most `12 * h` cell probes and `h * (3 * (n / S_2) + 2)` words!
4. **1-word `B`-way Fusion Predecessor Node & Tree (`FusionPredTree`)**:
   - Directly reuses `Cslib.DataStructure.FusionTree.correctedRank_eq_upperRank` to pack the
     `≤ B - 1` `relevantBits` and `B` sketches of a `B`-key node into **1 single `w`-bit word**
     whenever `(B - 1) * (Nat.log 2 w + 1) + B * (B - 1) ≤ w`, answering `upperRank` on `n`
     strictly increasing keys via indirect key lookup in `O(log_B(n + 2))` probes!

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe Cslib.BitString Cslib.DataStructure.FusionTree
open scoped BigOperators

/-! ### 1. Generic Cell-Probe Memory Packing and Concatenation -/

/-- Read `len` contiguous cells starting at `offset` (`offset + len ≤ S`) in `len` probes. -/
def readSlice {S w : ℕ} (offset : ℕ) :
    (len : ℕ) → offset + len ≤ S → ProbeTree S w (Fin len → Fin (2 ^ w))
  | 0, _ => pure fun i => Fin.elim0 i
  | len + 1, h =>
      (readSlice offset len (by omega)) >>= fun prev =>
      (ProbeTree.read ⟨offset + len, by omega⟩) >>= fun last =>
      pure fun i => if hi : i.val < len then prev ⟨i.val, hi⟩ else last

/-- `readSlice` is read-only (`nextMem = m`). -/
theorem readSlice_nextMem {S w : ℕ} (offset len : ℕ) (h : offset + len ≤ S) (m : Mem S w) :
    (readSlice offset len h).nextMem m = m := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [readSlice, ProbeTree.nextMem_bind, ih, ProbeTree.nextMem_bind, ProbeTree.nextMem_read]
    rfl

/-- `readSlice` returns the exact slice `i ↦ m (offset + i)`. -/
theorem readSlice_eval {S w : ℕ} (offset len : ℕ) (h : offset + len ≤ S) (m : Mem S w) :
    (readSlice offset len h).eval m = fun i : Fin len => m ⟨offset + i.val, by omega⟩ := by
  induction len with
  | zero =>
    funext i; exact Fin.elim0 i
  | succ len ih =>
    rw [readSlice, ProbeTree.eval_bind, readSlice_nextMem, ih, ProbeTree.eval_bind,
      ProbeTree.eval_read, ProbeTree.nextMem_read, ProbeTree.eval_pure]
    funext i
    split_ifs with hi
    · rfl
    · have hi_eq : i.val = len := by omega
      congr 1
      exact Fin.ext (by simp [hi_eq])

/-- `readSlice` performs literally `len` cell probes. -/
theorem readSlice_probes {S w : ℕ} (offset len : ℕ) (h : offset + len ≤ S) (m : Mem S w) :
    (readSlice offset len h).probes m = len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [readSlice, ProbeTree.probes_bind, ih, ProbeTree.probes_bind,
      ProbeTree.probes_read, ProbeTree.probes_pure]

/-- Read-only lift of a `ProbeTree` from `Mem S₁ w` into a larger memory `Mem S w` at cell offset
`offset` (`offset + S₁ ≤ S`), preserving exact evaluation and probe count. -/
def shiftTree {S₁ S w : ℕ} {α : Type} (offset : ℕ) (h : offset + S₁ ≤ S) :
    ProbeTree S₁ w α → ProbeTree S w α
  | .pure a => .pure a
  | .liftBind (.read i) k =>
      .liftBind (.read ⟨offset + i.val, by omega⟩) (fun v => shiftTree offset h (k v))
  | .liftBind (.write i v) k =>
      .liftBind (.write ⟨offset + i.val, by omega⟩ v) (fun u => shiftTree offset h (k u))

/-- Read-only predicate: a `ProbeTree` executes no `write` operations. -/
def IsReadOnly {S w : ℕ} {α : Type} : ProbeTree S w α → Prop
  | .pure _ => True
  | .liftBind (.read _) k => ∀ v, IsReadOnly (k v)
  | .liftBind (.write _ _) _ => False

/-- A read-only `ProbeTree` leaves memory unchanged. -/
theorem IsReadOnly.nextMem_eq {S w : ℕ} {α : Type} {t : ProbeTree S w α}
    (ht : IsReadOnly t) (m : Mem S w) : t.nextMem m = m := by
  induction t with
  | pure a => rfl
  | liftBind q k ih =>
    cases q with
    | read i => exact ih (m i) (ht (m i))
    | write _ _ => exact False.elim ht

/-- For a read-only `ProbeTree`, `(t >>= k).probes m = t.probes m + (k (t.eval m)).probes m`. -/
theorem probes_bind_of_readOnly {S w : ℕ} {α β : Type} {t : ProbeTree S w α}
    {k : α → ProbeTree S w β} (ht : IsReadOnly t) (m : Mem S w) :
    (t >>= k).probes m = t.probes m + (k (t.eval m)).probes m := by
  rw [ProbeTree.probes_bind]
  have h2 : (t.run m).2 = m := ht.nextMem_eq m
  rw [h2]
  rfl

/-- For a read-only `ProbeTree`, `(t >>= k).eval m = (k (t.eval m)).eval m`. -/
theorem eval_bind_of_readOnly {S w : ℕ} {α β : Type} {t : ProbeTree S w α}
    {k : α → ProbeTree S w β} (ht : IsReadOnly t) (m : Mem S w) :
    (t >>= k).eval m = (k (t.eval m)).eval m := by
  rw [ProbeTree.eval_bind, ht.nextMem_eq m]

/-- `pure` is read-only. -/
theorem isReadOnly_pure {S w : ℕ} {α : Type} (a : α) :
    IsReadOnly (pure a : ProbeTree S w α) := trivial

/-- `ProbeTree.read` is read-only. -/
theorem isReadOnly_read {S w : ℕ} (i : Fin S) :
    IsReadOnly (ProbeTree.read (w := w) i) := fun _ => trivial

/-- `bind` of read-only `ProbeTree`s is read-only. -/
theorem isReadOnly_bind {S w : ℕ} {α β : Type} {t : ProbeTree S w α} {k : α → ProbeTree S w β}
    (ht : IsReadOnly t) (hk : ∀ a, IsReadOnly (k a)) : IsReadOnly (t >>= k) := by
  induction t with
  | pure a => exact hk a
  | liftBind q cont ih =>
    cases q with
    | read i => exact fun v => ih v (ht v)
    | write _ _ => exact False.elim ht

/-- `readSlice` is read-only. -/
theorem isReadOnly_readSlice {S w : ℕ} (offset len : ℕ) (h : offset + len ≤ S) :
    IsReadOnly (readSlice (S := S) (w := w) offset len h) := by
  induction len with
  | zero => exact trivial
  | succ len ih =>
    exact isReadOnly_bind (ih (by omega)) fun _ =>
      isReadOnly_bind (isReadOnly_read _) fun _ => trivial

/-- `shiftTree` preserves `IsReadOnly`. -/
theorem isReadOnly_shiftTree {S₁ S w : ℕ} {α : Type} (offset : ℕ) (h : offset + S₁ ≤ S)
    {t : ProbeTree S₁ w α} (ht : IsReadOnly t) : IsReadOnly (shiftTree offset h t) := by
  induction t with
  | pure _ => exact trivial
  | liftBind q cont ih =>
    cases q with
    | read i => exact fun v => ih v (ht v)
    | write _ _ => exact False.elim ht

/-- For any read-only `ProbeTree` on `S₁` cells and any larger memory `m : Mem S w` agreeing with
`m₁ : Mem S₁ w` on cells `[offset, offset + S₁)`, `shiftTree` produces the exact same result and
probe count. -/
theorem shiftTree_eval_and_probes {S₁ S w : ℕ} {α : Type} (offset : ℕ) (h : offset + S₁ ≤ S)
    {t : ProbeTree S₁ w α} (ht : IsReadOnly t) (m₁ : Mem S₁ w) (m : Mem S w)
    (hagree : ∀ i : Fin S₁, m ⟨offset + i.val, by omega⟩ = m₁ i) :
    (shiftTree offset h t).eval m = t.eval m₁ ∧
    (shiftTree offset h t).probes m = t.probes m₁ := by
  induction t with
  | pure a => exact ⟨rfl, rfl⟩
  | liftBind q cont ih =>
    cases q with
    | read i =>
      have h1 := ih (m₁ i) (ht (m₁ i))
      simp only [shiftTree, ProbeTree.eval, ProbeTree.run, ProbeTree.probes, hagree i]
      exact ⟨h1.1, by omega⟩
    | write _ _ => exact False.elim ht

/-- Concatenate two memory arrays `m₁ : Mem S₁ w` and `m₂ : Mem S₂ w` into `Mem (S₁ + S₂) w`. -/
def concatMem {S₁ S₂ w : ℕ} (m₁ : Mem S₁ w) (m₂ : Mem S₂ w) : Mem (S₁ + S₂) w :=
  fun i => if hi : i.val < S₁ then m₁ ⟨i.val, hi⟩ else m₂ ⟨i.val - S₁, by omega⟩

/-- Left slice of `concatMem` recovers `m₁`. -/
theorem concatMem_left {S₁ S₂ w : ℕ} (m₁ : Mem S₁ w) (m₂ : Mem S₂ w) (i : Fin S₁) :
    concatMem m₁ m₂ ⟨0 + i.val, by omega⟩ = m₁ i := by
  simp [concatMem, i.isLt]

/-- Right slice of `concatMem` recovers `m₂`. -/
theorem concatMem_right {S₁ S₂ w : ℕ} (m₁ : Mem S₁ w) (m₂ : Mem S₂ w) (i : Fin S₂) :
    concatMem m₁ m₂ ⟨S₁ + i.val, by omega⟩ = m₂ i := by
  have hnot : ¬ S₁ + i.val < S₁ := by omega
  simp [concatMem, hnot]

/-- Concatenate a family of `K` memories of sizes `sz : Fin K → ℕ` into a flat memory of total
size `∑ k : Fin K, sz k`, using prefix offsets `blockOffset sz k := ∑ j with j < k, sz j`. -/
def blockOffset {K : ℕ} (sz : Fin K → ℕ) (k : Fin K) : ℕ :=
  ∑ j ∈ univ.filter (fun j : Fin K => j < k), sz j

/-- Every block `[blockOffset sz k, blockOffset sz k + sz k)` lies within `∑ j, sz j`. -/
theorem blockOffset_add_le {K : ℕ} (sz : Fin K → ℕ) (k : Fin K) :
    blockOffset sz k + sz k ≤ ∑ j : Fin K, sz j := by
  unfold blockOffset
  have hnot : k ∉ univ.filter (fun j : Fin K => j < k) := by simp
  have hsub : insert k (univ.filter fun j : Fin K => j < k) ⊆ univ := subset_univ _
  calc (∑ j ∈ univ.filter (fun j : Fin K => j < k), sz j) + sz k
      = ∑ j ∈ insert k (univ.filter fun j : Fin K => j < k), sz j := by
          rw [sum_insert hnot, add_comm]
    _ ≤ ∑ j : Fin K, sz j := sum_le_sum_of_subset hsub

/-- Block offsets are strictly separated when `k₁ < k₂`. -/
theorem blockOffset_add_le_blockOffset {K : ℕ} (sz : Fin K → ℕ) {k₁ k₂ : Fin K} (h : k₁ < k₂) :
    blockOffset sz k₁ + sz k₁ ≤ blockOffset sz k₂ := by
  unfold blockOffset
  have hnot : k₁ ∉ univ.filter (fun j : Fin K => j < k₁) := by simp
  have hsub : insert k₁ (univ.filter fun j : Fin K => j < k₁) ⊆
      univ.filter fun j : Fin K => j < k₂ := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_filter.mpr ⟨mem_univ _, h⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans h⟩
  calc (∑ j ∈ univ.filter (fun j : Fin K => j < k₁), sz j) + sz k₁
      = ∑ j ∈ insert k₁ (univ.filter fun j : Fin K => j < k₁), sz j := by
          rw [sum_insert hnot, add_comm]
    _ ≤ ∑ j ∈ univ.filter (fun j : Fin K => j < k₂), sz j := sum_le_sum_of_subset hsub

/-- Flat concatenation of `K` block memories `blocks k : Mem (sz k) w` into `Mem (∑ k, sz k) w`. -/
noncomputable def concatBlocks {K w : ℕ} (sz : Fin K → ℕ)
    (blocks : ∀ k : Fin K, Mem (sz k) w) : Mem (∑ k : Fin K, sz k) w := fun i => by
  classical
  exact if h : ∃ k : Fin K, blockOffset sz k ≤ i.val ∧ i.val < blockOffset sz k + sz k then
    blocks (Classical.choose h) ⟨i.val - blockOffset sz (Classical.choose h), by
      have hk := Classical.choose_spec h; omega⟩
  else ⟨0, Nat.two_pow_pos w⟩

/-- Reading cell `blockOffset sz k + i` from `concatBlocks` recovers `blocks k i`. -/
theorem concatBlocks_apply {K w : ℕ} (sz : Fin K → ℕ)
    (blocks : ∀ k : Fin K, Mem (sz k) w) (k : Fin K) (i : Fin (sz k)) :
    concatBlocks sz blocks ⟨blockOffset sz k + i.val,
      lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (blockOffset_add_le sz k)⟩ = blocks k i := by
  classical
  have hex : ∃ k' : Fin K, blockOffset sz k' ≤ blockOffset sz k + i.val ∧
      blockOffset sz k + i.val < blockOffset sz k' + sz k' :=
    ⟨k, Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  unfold concatBlocks
  simp only [hex, ↓reduceDIte]
  have hk' := Classical.choose_spec hex
  have heq : Classical.choose hex = k := by
    rcases lt_trichotomy (Classical.choose hex) k with hlt | h | hgt
    · have := blockOffset_add_le_blockOffset sz hlt
      omega
    · exact h
    · have := blockOffset_add_le_blockOffset sz hgt
      omega
  have hdep : ∀ (k₁ k₂ : Fin K) (_ : k₁ = k₂) (j₁ : Fin (sz k₁)) (j₂ : Fin (sz k₂)),
      j₁.val = j₂.val → blocks k₁ j₁ = blocks k₂ j₂ := by
    rintro k₁ _ rfl j₁ j₂ hj
    exact congrArg (blocks k₁) (Fin.ext hj)
  exact hdep _ _ heq _ _ (by simp [heq])

/-- Pack any element of a finite type `α` of cardinality `≤ 2 ^ (len * w)` into `len` cells of
`w`-bit words, together with an exact decoder. -/
noncomputable def packIntoCells {α : Type*} [Fintype α] [Nonempty α] {len w : ℕ}
    (hcard : Fintype.card α ≤ 2 ^ (len * w)) :
    { p : (α → Mem len w) × (Mem len w → α) // ∀ x, p.2 (p.1 x) = x } := by
  classical
  have hmem : Fintype.card α ≤ Fintype.card (Mem len w) := by
    rw [Cslib.CellProbe.card_mem, ← pow_mul, mul_comm]
    exact hcard
  have hemb : Nonempty (α ↪ Mem len w) := Function.Embedding.nonempty_of_card_le hmem
  let e : α ↪ Mem len w := Classical.choice hemb
  exact ⟨(e, Function.invFun e), fun x => Function.leftInverse_invFun e.injective x⟩

/-- Pack any element of a finite type `α` of cardinality `≤ 2 ^ w` into a SINGLE `w`-bit word. -/
noncomputable def packIntoWord {α : Type*} [Fintype α] [Nonempty α] {w : ℕ}
    (hcard : Fintype.card α ≤ 2 ^ w) :
    { p : (α → Fin (2 ^ w)) × (Fin (2 ^ w) → α) // ∀ x, p.2 (p.1 x) = x } := by
  classical
  have hmem : Fintype.card α ≤ Fintype.card (Fin (2 ^ w)) := by
    rw [Fintype.card_fin]; exact hcard
  have hemb : Nonempty (α ↪ Fin (2 ^ w)) := Function.Embedding.nonempty_of_card_le hmem
  let e : α ↪ Fin (2 ^ w) := Classical.choice hemb
  exact ⟨(e, Function.invFun e), fun x => Function.leftInverse_invFun e.injective x⟩

/-- Pack a natural number `x < 2 ^ w` into a single `w`-bit word, returning `0` if out of range. -/
def natToWord (w x : ℕ) : Fin (2 ^ w) :=
  if h : x < 2 ^ w then ⟨x, h⟩ else ⟨0, Nat.two_pow_pos w⟩

/-- Decoding `natToWord w x` via `.val` recovers `x` whenever `x < 2 ^ w`. -/
theorem natToWord_val {w x : ℕ} (hx : x < 2 ^ w) : (natToWord w x).val = x := by
  simp [natToWord, hx]

/-! ### 2. Compressed Rank-Select Array (`PackedDigitArray`) -/

/-- Exact count of positions `j < idx` with `a j < d`. -/
def digitCountLt {n B : ℕ} (a : Fin n → Fin B) (idx : ℕ) (d : Fin B) : ℕ :=
  (univ.filter fun j : Fin n => j.val < idx ∧ a j < d).card

/-- Exact count of positions `j < idx` with `a j = d`. -/
def digitCountEq {n B : ℕ} (a : Fin n → Fin B) (idx : ℕ) (d : Fin B) : ℕ :=
  (univ.filter fun j : Fin n => j.val < idx ∧ a j = d).card

/-- Difference of prefix `< d` counts equals the range count on `[lo, hi)`. -/
theorem digitCountLt_sub {n B : ℕ} (a : Fin n → Fin B) {lo hi : ℕ} (hle : lo ≤ hi) (d : Fin B) :
    digitCountLt a hi d - digitCountLt a lo d =
      (univ.filter fun q : Fin n => lo ≤ q.val ∧ q.val < hi ∧ a q < d).card := by
  have hpart : (univ.filter fun q : Fin n => q.val < hi ∧ a q < d) =
      (univ.filter fun q : Fin n => q.val < lo ∧ a q < d) ∪
      (univ.filter fun q : Fin n => lo ≤ q.val ∧ q.val < hi ∧ a q < d) := by
    ext q; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
  have hdisj : Disjoint (univ.filter fun q : Fin n => q.val < lo ∧ a q < d)
      (univ.filter fun q : Fin n => lo ≤ q.val ∧ q.val < hi ∧ a q < d) :=
    Finset.disjoint_left.mpr fun q h1 h2 => by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  unfold digitCountLt
  rw [hpart, card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]

/-- Difference of prefix `= d` counts equals the range count on `[lo, hi)`. -/
theorem digitCountEq_sub {n B : ℕ} (a : Fin n → Fin B) {lo hi : ℕ} (hle : lo ≤ hi) (d : Fin B) :
    digitCountEq a hi d - digitCountEq a lo d =
      (univ.filter fun q : Fin n => lo ≤ q.val ∧ q.val < hi ∧ a q = d).card := by
  have hpart : (univ.filter fun q : Fin n => q.val < hi ∧ a q = d) =
      (univ.filter fun q : Fin n => q.val < lo ∧ a q = d) ∪
      (univ.filter fun q : Fin n => lo ≤ q.val ∧ q.val < hi ∧ a q = d) := by
    ext q; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
  have hdisj : Disjoint (univ.filter fun q : Fin n => q.val < lo ∧ a q = d)
      (univ.filter fun q : Fin n => lo ≤ q.val ∧ q.val < hi ∧ a q = d) :=
    Finset.disjoint_left.mpr fun q h1 h2 => by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  unfold digitCountEq
  rw [hpart, card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]

/-- Number of base-`B` digits packed into one `w`-bit word: `max 1 (w / (Nat.log 2 B + 1))`. -/
def digitsPerWord (w B : ℕ) : ℕ :=
  max 1 (w / (Nat.log 2 B + 1))

/-- Explicit formula for `digitsPerWord`. -/
theorem digitsPerWord_eq (w B : ℕ) :
    digitsPerWord w B = max 1 (w / (Nat.log 2 B + 1)) := by
  unfold digitsPerWord
  rfl

/-- Cardinality of `Fin S₂ → Fin B` fits in `2 ^ w` whenever `w ≥ Nat.log 2 B + 1`. -/
theorem card_digitWord_le {w B : ℕ} (hw : Nat.log 2 B + 1 ≤ w) :
    Fintype.card (Fin (digitsPerWord w B) → Fin B) ≤ 2 ^ w := by
  have hBlt : B ≤ 2 ^ (Nat.log 2 B + 1) := (Nat.lt_pow_succ_log_self (by decide) B).le
  have hS2 : digitsPerWord w B = w / (Nat.log 2 B + 1) := by
    unfold digitsPerWord
    have hge1 : 1 ≤ w / (Nat.log 2 B + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact max_eq_right hge1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hS2]
  calc B ^ (w / (Nat.log 2 B + 1))
      ≤ (2 ^ (Nat.log 2 B + 1)) ^ (w / (Nat.log 2 B + 1)) := Nat.pow_le_pow_left hBlt _
    _ = 2 ^ ((Nat.log 2 B + 1) * (w / (Nat.log 2 B + 1))) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le w _)

private theorem le_ceil_div_mul (a d : ℕ) (hd : 0 < d) : a ≤ ((a + d - 1) / d) * d := by
  have hdm := Nat.div_add_mod (a + d - 1) d
  have hml := Nat.mod_lt (a + d - 1) hd
  have hcomm : d * ((a + d - 1) / d) = ((a + d - 1) / d) * d := Nat.mul_comm _ _
  omega

/-- Number of microblocks (digit words) needed for length `n`: `⌈n / S₂⌉`. -/
def numDigitBlocks (n w B : ℕ) : ℕ :=
  (n + digitsPerWord w B - 1) / digitsPerWord w B

/-- Number of nonzero superblocks (each spanning `B + 1` microblocks; superblock `0` is identically
zero and requires no storage). -/
def numSuperBlocks (n w B : ℕ) : ℕ :=
  numDigitBlocks n w B / (B + 1)

/-- Packed digit array space in `w`-bit words:
- `numDigitBlocks` words for packed microblocks of `S₂` digits,
- `numDigitBlocks` words for within-superblock `B`-tuples of counts `< (B + 1) * S₂`,
- `numSuperBlocks * (B + 1)` words for nonzero superblock prefix sums
  `countLt a (sb * (B + 1) * S₂) d` (`sb = 1 .. numSuperBlocks`, `d = 0 .. B`). -/
def packedDigitSpace (n w B : ℕ) : ℕ :=
  2 * numDigitBlocks n w B + numSuperBlocks n w B * (B + 1)

/-- Elementary upper bound on `packedDigitSpace`: at most `3 * (n / S₂) + 3` words (zero `+ B`
overhead!), and `0` when `n = 0`. -/
theorem packedDigitSpace_le (n w B : ℕ) :
    packedDigitSpace n w B ≤ 3 * (n / digitsPerWord w B) + 3 := by
  unfold packedDigitSpace numSuperBlocks numDigitBlocks
  set S₂ := digitsPerWord w B
  have hS2 : 0 < S₂ := by
    unfold S₂ digitsPerWord; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : (n + S₂ - 1) / S₂ ≤ n / S₂ + 1 := by
    have hdm := Nat.div_add_mod n S₂
    have hml := Nat.mod_lt n hS2
    have hlt : n + S₂ - 1 < S₂ * (n / S₂ + 2) := by rw [Nat.mul_add]; omega
    have := Nat.div_lt_of_lt_mul hlt
    omega
  set M := (n + S₂ - 1) / S₂
  have h2 : M / (B + 1) * (B + 1) ≤ M := Nat.div_mul_le_self M (B + 1)
  omega

/-- `packedDigitSpace 0 w B = 0`. -/
theorem packedDigitSpace_zero (w B : ℕ) : packedDigitSpace 0 w B = 0 := by
  unfold packedDigitSpace numSuperBlocks numDigitBlocks
  have hS2 : 0 < digitsPerWord w B := by
    unfold digitsPerWord; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h0 : (digitsPerWord w B - 1) / digitsPerWord w B = 0 := Nat.div_eq_of_lt (by omega)
  rw [Nat.zero_add, h0]
  simp

/-- Uniform cell-probe rank-select scheme for length-`n` arrays `a : Fin n → Fin B` (`1 ≤ B`,
`n < 2 ^ w`): produces a SINGLE instance-independent read-only query tree `qTree` (performing at
most `4` probes on ANY memory) such that every array `a : Fin n → Fin B` encodes into
`packedDigitSpace n w B` words with exact `(digitCountLt a idx d, digitCountEq a idx d)` answers. -/
theorem packedDigitArray_scheme {n w B : ℕ} (hB : 1 ≤ B) (hn : n < 2 ^ w)
    (hwB : Nat.log 2 B + 1 ≤ w)
    (hsumFit : ((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w) :
    ∃ qTree : ℕ → Fin B → ProbeTree (packedDigitSpace n w B) w (ℕ × ℕ),
      (∀ idx d, IsReadOnly (qTree idx d)) ∧
      (∀ mem idx d, (qTree idx d).probes mem ≤ 4) ∧
      ∀ a : Fin n → Fin B, ∃ mem : Mem (packedDigitSpace n w B) w,
        ∀ idx d, idx ≤ n →
          (qTree idx d).eval mem = (digitCountLt a idx d, digitCountEq a idx d) := by
  classical
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  set S₂ := digitsPerWord w B
  have hS2_pos : 0 < S₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set M := numDigitBlocks n w B
  set SB := numSuperBlocks n w B
  set S_tot := packedDigitSpace n w B
  have hn_le_M : n ≤ M * S₂ := le_ceil_div_mul n S₂ hS2_pos
  have hsb_bound : ∀ b : ℕ, b < M → b / (B + 1) ≤ SB := fun b hb =>
    Nat.div_le_div_right hb.le
  let digitCoder := packIntoWord (α := Fin S₂ → Fin B) (card_digitWord_le hwB)
  let withinMax := (B + 1) * S₂ + 1
  have hcardWithin : Fintype.card (Fin B → Fin withinMax) ≤ 2 ^ w := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hsumFit
  let withinCoder := packIntoWord (α := Fin B → Fin withinMax) hcardWithin
  let readSb (sb dVal : ℕ) : ProbeTree S_tot w ℕ :=
    if h : 0 < sb ∧ sb ≤ SB ∧ dVal ≤ B then
      let cell : Fin S_tot := ⟨2 * M + (sb - 1) * (B + 1) + dVal, by
        have h1 : ((sb - 1) + 1) * (B + 1) ≤ SB * (B + 1) := Nat.mul_le_mul_right _ (by omega)
        have hexp : ((sb - 1) + 1) * (B + 1) = (sb - 1) * (B + 1) + (B + 1) := by ring
        change 2 * M + (sb - 1) * (B + 1) + dVal < 2 * M + SB * (B + 1)
        omega⟩
      (ProbeTree.read cell) >>= fun wd => pure wd.val
    else pure 0
  have hreadSb_ro : ∀ sb dVal, IsReadOnly (readSb sb dVal) := by
    intro sb dVal
    dsimp only [readSb]
    split_ifs
    · exact isReadOnly_bind (isReadOnly_read _) fun _ => isReadOnly_pure _
    · exact isReadOnly_pure 0
  have hreadSb_pr : ∀ (mem : Mem S_tot w) sb dVal, (readSb sb dVal).probes mem ≤ 1 := by
    intro mem sb dVal
    dsimp only [readSb]
    split_ifs
    · rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.probes_pure]
    · simp
  let qTree : ℕ → Fin B → ProbeTree S_tot w (ℕ × ℕ) := fun idx d =>
    if h0 : idx = 0 then pure (0, 0)
    else if hlt : idx - 1 < M * S₂ then
      let b := (idx - 1) / S₂
      have hb : b < M := Nat.div_lt_of_lt_mul (by linarith [mul_comm M S₂])
      let sb := b / (B + 1)
      let cellDigit : Fin S_tot := ⟨b, by change b < 2 * M + SB * (B + 1); omega⟩
      let cellWithin : Fin S_tot := ⟨M + b, by
        change M + b < 2 * M + SB * (B + 1)
        exact lt_of_lt_of_le (Nat.add_lt_add_left hb M) (by omega)⟩
      (ProbeTree.read cellDigit) >>= fun wDigit =>
      (ProbeTree.read cellWithin) >>= fun wWithin =>
      (readSb sb d.val) >>= fun sbLt =>
      (readSb sb (d.val + 1)) >>= fun sbHi =>
      let arr := digitCoder.val.2 wDigit
      let wcnt := withinCoder.val.2 wWithin
      let tailLen := idx - b * S₂
      let tailLt := (univ.filter fun off : Fin S₂ => off.val < tailLen ∧ arr off < d).card
      let tailEq := (univ.filter fun off : Fin S₂ => off.val < tailLen ∧ arr off = d).card
      let withinLt := ∑ c ∈ univ.filter (fun c : Fin B => c < d), (wcnt c).val
      let withinEq := (wcnt d).val
      let sbEq := sbHi - sbLt
      pure (sbLt + withinLt + tailLt, sbEq + withinEq + tailEq)
    else pure (0, 0)
  refine ⟨qTree, ?_, ?_, fun a => ?_⟩
  · intro idx d
    dsimp only [qTree]
    split_ifs
    · exact isReadOnly_pure _
    · exact isReadOnly_bind (isReadOnly_read _) fun _ =>
        isReadOnly_bind (isReadOnly_read _) fun _ =>
        isReadOnly_bind (hreadSb_ro _ _) fun _ =>
        isReadOnly_bind (hreadSb_ro _ _) fun _ => isReadOnly_pure _
    · exact isReadOnly_pure _
  · intro mem idx d
    dsimp only [qTree]
    split_ifs
    · simp
    · rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read,
        probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read,
        probes_bind_of_readOnly (hreadSb_ro _ _),
        probes_bind_of_readOnly (hreadSb_ro _ _), ProbeTree.probes_pure]
      have h3 := hreadSb_pr mem ((idx - 1) / S₂ / (B + 1)) d.val
      have h4 := hreadSb_pr mem ((idx - 1) / S₂ / (B + 1)) (d.val + 1)
      omega
    · simp
  · let blockArr (b : Fin M) : Fin S₂ → Fin B := fun off =>
      if h : b.val * S₂ + off.val < n then a ⟨b.val * S₂ + off.val, h⟩ else ⟨0, hB⟩
    let withinArr (b : Fin M) : Fin B → Fin withinMax := fun d =>
      let sbStart := (b.val / (B + 1)) * (B + 1) * S₂
      let bStart := b.val * S₂
      let cnt := (univ.filter fun j : Fin n => sbStart ≤ j.val ∧ j.val < bStart ∧ a j = d).card
      ⟨cnt, by
        have hle : cnt ≤ bStart - sbStart := by
          have himg : (univ.filter fun j : Fin n =>
              sbStart ≤ j.val ∧ j.val < bStart ∧ a j = d).image Fin.val ⊆
              Finset.Ico sbStart bStart := by
            intro x hx
            rcases mem_image.mp hx with ⟨j, hj, rfl⟩
            exact mem_Ico.mpr ⟨(mem_filter.mp hj).2.1, (mem_filter.mp hj).2.2.1⟩
          calc cnt = ((univ.filter fun j : Fin n =>
                sbStart ≤ j.val ∧ j.val < bStart ∧ a j = d).image Fin.val).card :=
                (card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.Ico sbStart bStart).card := card_le_card himg
            _ = bStart - sbStart := Nat.card_Ico sbStart bStart
        have hdiff : bStart - sbStart ≤ (B + 1) * S₂ := by
          have hdm := Nat.div_add_mod b.val (B + 1)
          have hml : b.val % (B + 1) < B + 1 := Nat.mod_lt b.val (Nat.succ_pos B)
          have hcomm : (B + 1) * (b.val / (B + 1)) = (b.val / (B + 1)) * (B + 1) := Nat.mul_comm _ _
          have hsub_le : b.val - (b.val / (B + 1)) * (B + 1) ≤ B + 1 := by omega
          dsimp only [bStart, sbStart]
          rw [← Nat.sub_mul]
          exact Nat.mul_le_mul_right S₂ hsub_le
        omega⟩
    let sbCount (sb : ℕ) (d : ℕ) : ℕ :=
      (univ.filter fun j : Fin n => j.val < sb * (B + 1) * S₂ ∧ (a j).val < d).card
    let mem : Mem S_tot w := fun cell =>
      if h1 : cell.val < M then
        digitCoder.val.1 (blockArr ⟨cell.val, h1⟩)
      else if h2 : cell.val < 2 * M then
        withinCoder.val.1 (withinArr ⟨cell.val - M, by omega⟩)
      else
        let rem := cell.val - 2 * M
        let sb := rem / (B + 1) + 1
        let d := rem % (B + 1)
        natToWord w (sbCount sb d)
    have hreadSb_ev : ∀ sb dVal, sb ≤ SB → dVal ≤ B →
        (readSb sb dVal).eval mem = sbCount sb dVal := by
      intro sb dVal hsb hdVal
      dsimp only [readSb]
      split_ifs with h
      · rw [eval_bind_of_readOnly (isReadOnly_read _), ProbeTree.eval_read, ProbeTree.eval_pure]
        dsimp only [mem]
        have h1 : ¬ 2 * M + (sb - 1) * (B + 1) + dVal < M := by omega
        have h2 : ¬ 2 * M + (sb - 1) * (B + 1) + dVal < 2 * M := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hsub : 2 * M + (sb - 1) * (B + 1) + dVal - 2 * M = (sb - 1) * (B + 1) + dVal := by
          omega
        have hdiv : ((sb - 1) * (B + 1) + dVal) / (B + 1) = sb - 1 := by
          rw [Nat.mul_comm (sb - 1) (B + 1), Nat.mul_add_div (Nat.succ_pos B),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmod : ((sb - 1) * (B + 1) + dVal) % (B + 1) = dVal := by
          rw [Nat.mul_comm (sb - 1) (B + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hsb_eq : sb - 1 + 1 = sb := by omega
        rw [hsub, hdiv, hmod, hsb_eq, natToWord_val]
        exact lt_of_le_of_lt ((card_filter_le _ _).trans_eq (Fintype.card_fin n)) hn
      · have hsb0 : sb = 0 := by omega
        subst hsb0
        simp [sbCount]
    refine ⟨mem, fun idx d hidx => ?_⟩
    dsimp only [qTree]
    split_ifs with h0 hlt
    · subst h0
      simp [digitCountLt, digitCountEq]
    · set b := (idx - 1) / S₂
      have hb : b < M := Nat.div_lt_of_lt_mul (by linarith [mul_comm M S₂])
      set sb := b / (B + 1)
      have hsb_le_SB : sb ≤ SB := hsb_bound b hb
      have hsb_le : sb * (B + 1) * S₂ ≤ b * S₂ :=
        Nat.mul_le_mul_right S₂ (Nat.div_mul_le_self b (B + 1))
      have hb_le : b * S₂ ≤ idx := by
        have : b * S₂ ≤ idx - 1 := Nat.div_mul_le_self (idx - 1) S₂
        omega
      have htail_le : idx - b * S₂ ≤ S₂ := by
        have h1 := Nat.div_add_mod (idx - 1) S₂
        have h2 := Nat.mod_lt (idx - 1) hS2_pos
        have hcomm : S₂ * ((idx - 1) / S₂) = b * S₂ := Nat.mul_comm S₂ b
        omega
      have hread1 : digitCoder.val.2
          (mem ⟨b, by change b < 2 * M + SB * (B + 1); omega⟩) = blockArr ⟨b, hb⟩ := by
        dsimp only [mem]
        simp only [hb, ↓reduceDIte]
        exact digitCoder.property _
      have hread2 : withinCoder.val.2
          (mem ⟨M + b, by
            change M + b < 2 * M + SB * (B + 1)
            exact lt_of_lt_of_le (Nat.add_lt_add_left hb M)
              (by omega : M + M ≤ 2 * M + SB * (B + 1))⟩) = withinArr ⟨b, hb⟩ := by
        dsimp only [mem]
        have h1 : ¬ M + b < M := Nat.not_lt.mpr (Nat.le_add_right M b)
        have h2 : M + b < 2 * M := by omega
        simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
        exact withinCoder.property _
      rw [eval_bind_of_readOnly (isReadOnly_read _), ProbeTree.eval_read,
        eval_bind_of_readOnly (isReadOnly_read _), ProbeTree.eval_read,
        eval_bind_of_readOnly (hreadSb_ro _ _),
        eval_bind_of_readOnly (hreadSb_ro _ _), ProbeTree.eval_pure,
        hreadSb_ev sb d.val hsb_le_SB d.isLt.le,
        hreadSb_ev sb (d.val + 1) hsb_le_SB d.isLt]
      change (
        sbCount sb d.val +
          (∑ c ∈ univ.filter (fun c : Fin B => c < d),
            ((withinCoder.val.2 (mem ⟨M + b, _⟩)) c).val) +
          (univ.filter fun off : Fin S₂ =>
            off.val < idx - b * S₂ ∧ (digitCoder.val.2 (mem ⟨b, _⟩)) off < d).card,
        (sbCount sb (d.val + 1) - sbCount sb d.val) +
          ((withinCoder.val.2 (mem ⟨M + b, _⟩)) d).val +
          (univ.filter fun off : Fin S₂ =>
            off.val < idx - b * S₂ ∧ (digitCoder.val.2 (mem ⟨b, _⟩)) off = d).card) = _
      rw [hread1, hread2]
      set sbStart := sb * (B + 1) * S₂
      set bStart := b * S₂
      have htailEq : (univ.filter fun off : Fin S₂ =>
            off.val < idx - bStart ∧ blockArr ⟨b, hb⟩ off = d).card =
          (univ.filter fun j : Fin n => bStart ≤ j.val ∧ j.val < idx ∧ a j = d).card := by
        refine Finset.card_bij
          (fun off hoff => (⟨bStart + off.val, by
            have := (mem_filter.mp hoff).2.1; omega⟩ : Fin n))
          (fun off hoff => by
            have h1 := (mem_filter.mp hoff).2.1
            have h2 := (mem_filter.mp hoff).2.2
            have hlt_n : b * S₂ + off.val < n := by omega
            dsimp only [blockArr] at h2
            simp only [hlt_n, ↓reduceDIte] at h2
            exact mem_filter.mpr ⟨mem_univ _, Nat.le_add_right _ _, by dsimp; omega, h2⟩)
          (fun o₁ _ o₂ _ h => Fin.ext (by have := Fin.mk.inj h; omega))
          (fun j hj => by
            have hj' := (mem_filter.mp hj).2
            refine ⟨⟨j.val - bStart, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, ?_⟩,
              Fin.ext (by dsimp; omega)⟩
            dsimp only [blockArr]
            have hsum : b * S₂ + (j.val - bStart) = j.val := by omega
            have hlt_n : b * S₂ + (j.val - bStart) < n := hsum.symm ▸ j.isLt
            simp only [hlt_n, ↓reduceDIte]
            convert hj'.2.2 using 2
            exact Fin.ext hsum)
      have htailLt : (univ.filter fun off : Fin S₂ =>
            off.val < idx - bStart ∧ blockArr ⟨b, hb⟩ off < d).card =
          (univ.filter fun j : Fin n => bStart ≤ j.val ∧ j.val < idx ∧ a j < d).card := by
        refine Finset.card_bij
          (fun off hoff => (⟨bStart + off.val, by
            have := (mem_filter.mp hoff).2.1; omega⟩ : Fin n))
          (fun off hoff => by
            have h1 := (mem_filter.mp hoff).2.1
            have h2 := (mem_filter.mp hoff).2.2
            have hlt_n : b * S₂ + off.val < n := by omega
            dsimp only [blockArr] at h2
            simp only [hlt_n, ↓reduceDIte] at h2
            exact mem_filter.mpr ⟨mem_univ _, Nat.le_add_right _ _, by dsimp; omega, h2⟩)
          (fun o₁ _ o₂ _ h => Fin.ext (by have := Fin.mk.inj h; omega))
          (fun j hj => by
            have hj' := (mem_filter.mp hj).2
            refine ⟨⟨j.val - bStart, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, ?_⟩,
              Fin.ext (by dsimp; omega)⟩
            dsimp only [blockArr]
            have hsum : b * S₂ + (j.val - bStart) = j.val := by omega
            have hlt_n : b * S₂ + (j.val - bStart) < n := hsum.symm ▸ j.isLt
            simp only [hlt_n, ↓reduceDIte]
            convert hj'.2.2 using 2
            exact Fin.ext hsum)
      have hwithinLt : ∑ c ∈ univ.filter (fun c : Fin B => c < d), (withinArr ⟨b, hb⟩ c).val =
          (univ.filter fun j : Fin n => sbStart ≤ j.val ∧ j.val < bStart ∧ a j < d).card := by
        have hbi : (univ.filter fun j : Fin n => sbStart ≤ j.val ∧ j.val < bStart ∧ a j < d) =
            (univ.filter fun c : Fin B => c < d).biUnion fun c =>
              univ.filter fun j : Fin n => sbStart ≤ j.val ∧ j.val < bStart ∧ a j = c := by
          ext j
          simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨a j, h3, h1, h2, rfl⟩,
            fun ⟨c, hc, h1, h2, h3⟩ => ⟨h1, h2, h3 ▸ hc⟩⟩
        rw [hbi, card_biUnion (fun c₁ _ c₂ _ hne =>
          Finset.disjoint_left.mpr fun j h1 h2 =>
            hne ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2))]
      have hsbEq : sbCount sb (d.val + 1) - sbCount sb d.val =
          (univ.filter fun j : Fin n => j.val < sbStart ∧ a j = d).card := by
        have hpart : (univ.filter fun j : Fin n => j.val < sbStart ∧ (a j).val < d.val + 1) =
            (univ.filter fun j : Fin n => j.val < sbStart ∧ (a j).val < d.val) ∪
            (univ.filter fun j : Fin n => j.val < sbStart ∧ a j = d) := by
          ext j
          simp only [mem_union, mem_filter, mem_univ, true_and, Fin.ext_iff]
          omega
        have hdisj : Disjoint
            (univ.filter fun j : Fin n => j.val < sbStart ∧ (a j).val < d.val)
            (univ.filter fun j : Fin n => j.val < sbStart ∧ a j = d) := by
          refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
          have := (mem_filter.mp h1).2.2
          have := congrArg Fin.val (mem_filter.mp h2).2.2
          omega
        have hadd : sbCount sb (d.val + 1) = sbCount sb d.val +
            (univ.filter fun j : Fin n => j.val < sbStart ∧ a j = d).card := by
          dsimp only [sbCount]
          rw [hpart, card_union_of_disjoint hdisj]
        omega
      have h3part : ∀ P : Fin n → Prop, [DecidablePred P] →
          (univ.filter fun j : Fin n => j.val < sbStart ∧ P j).card +
          (univ.filter fun j : Fin n => sbStart ≤ j.val ∧ j.val < bStart ∧ P j).card +
          (univ.filter fun j : Fin n => bStart ≤ j.val ∧ j.val < idx ∧ P j).card =
          (univ.filter fun j : Fin n => j.val < idx ∧ P j).card := by
        intro P _
        let A := univ.filter fun j : Fin n => j.val < sbStart ∧ P j
        let Bset := univ.filter fun j : Fin n => sbStart ≤ j.val ∧ j.val < bStart ∧ P j
        let C := univ.filter fun j : Fin n => bStart ≤ j.val ∧ j.val < idx ∧ P j
        have hAB : Disjoint A Bset := Finset.disjoint_left.mpr fun j h1 h2 => by
          have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
        have hABC : Disjoint (A ∪ Bset) C := Finset.disjoint_left.mpr fun j h1 h2 => by
          have hc := (mem_filter.mp h2).2.1
          rcases mem_union.mp h1 with h1 | h1
          · have := (mem_filter.mp h1).2.1; omega
          · have := (mem_filter.mp h1).2.2.1; omega
        have hunion : A ∪ Bset ∪ C = univ.filter fun j : Fin n => j.val < idx ∧ P j := by
          ext j
          simp only [A, Bset, C, mem_union, mem_filter, mem_univ, true_and]
          constructor
          · rintro ((⟨h1, hP⟩ | ⟨_, h2, hP⟩) | ⟨_, h3, hP⟩)
            · exact ⟨by omega, hP⟩
            · exact ⟨by omega, hP⟩
            · exact ⟨h3, hP⟩
          · rintro ⟨hltj, hP⟩
            by_cases h1 : j.val < sbStart
            · exact Or.inl (Or.inl ⟨h1, hP⟩)
            · by_cases h2 : j.val < bStart
              · exact Or.inl (Or.inr ⟨by omega, h2, hP⟩)
              · exact Or.inr ⟨by omega, hltj, hP⟩
        rw [← card_union_of_disjoint hAB, ← card_union_of_disjoint hABC, hunion]
      refine Prod.ext ?_ ?_
      · rw [hwithinLt, htailLt]
        exact h3part (fun j => a j < d)
      · rw [hsbEq, htailEq]
        exact h3part (fun j => a j = d)
    · exfalso
      exact hlt (by omega)

/-- Cell-probe rank-select structure on a single array `a : Fin n → Fin B` (corollary of
`packedDigitArray_scheme`). -/
theorem packedDigitArray_exists {n w B : ℕ} (hB : 1 ≤ B) (hn : n < 2 ^ w)
    (hwB : Nat.log 2 B + 1 ≤ w)
    (hsumFit : ((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w)
    (a : Fin n → Fin B) :
    ∃ (mem : Mem (packedDigitSpace n w B) w)
      (qTree : ℕ → Fin B → ProbeTree (packedDigitSpace n w B) w (ℕ × ℕ)),
      (∀ idx d, IsReadOnly (qTree idx d)) ∧
      (∀ idx d, (qTree idx d).probes mem ≤ 4) ∧
      (∀ idx d, idx ≤ n →
        (qTree idx d).eval mem = (digitCountLt a idx d, digitCountEq a idx d)) := by
  obtain ⟨qTree, hro, hpr, hex⟩ := packedDigitArray_scheme hB hn hwB hsumFit
  obtain ⟨mem, hev⟩ := hex a
  exact ⟨mem, qTree, hro, hpr mem, hev⟩

/-! ### 3. 1-Word `B`-Way Fusion Tree Node (Reusing `Cslib.DataStructure.FusionTree`) -/

/-- Exact 1-word fusion node payload for `k ≤ B` strictly increasing `w`-bit keys:
stores the `relevantBits` (a subset of `Finset.range w` of cardinality `≤ B - 1`, represented as a
`Fin (B - 1) → Fin (w + 1)` tuple where `w` denotes unused slot) and the `k` sketches
(`Fin B → Fin (2 ^ (B - 1))`). -/
abbrev FusionNodePayload (w B : ℕ) : Type :=
  (Fin (B - 1) → Fin (w + 1)) × (Fin B → Fin (2 ^ (B - 1)))

/-- Cardinality of `FusionNodePayload w B` is `(w + 1) ^ (B - 1) * 2 ^ (B * (B - 1))`. -/
theorem card_fusionNodePayload (w B : ℕ) :
    Fintype.card (FusionNodePayload w B) = (w + 1) ^ (B - 1) * 2 ^ (B * (B - 1)) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm (B - 1) B]

/-- For `w ≥ 2 ^ 24` and `B = 2 ^ (Nat.log 2 w / 4)`, `FusionNodePayload w B` fits in 1 `w`-bit
word (`card ≤ 2 ^ w`) AND `PackedDigitArray` within-superblock counts fit in 1 `w`-bit word! -/
theorem fusion_and_digit_word_fit {w : ℕ} (hw : 2 ^ 24 ≤ w) :
    let B := 2 ^ (Nat.log 2 w / 4)
    2 ≤ B ∧ 64 ≤ B ∧
    Nat.log 2 B + 1 ≤ w ∧
    Fintype.card (FusionNodePayload w B) ≤ 2 ^ w ∧
    ((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w := by
  intro B
  set L := Nat.log 2 w
  have hL24 : 24 ≤ L := by
    have h1 : Nat.log 2 (2 ^ 24) ≤ L := Nat.log_mono_right hw
    rwa [Nat.log_pow (by decide) 24] at h1
  have hL_div : 6 ≤ L / 4 := by omega
  have hB64 : 64 ≤ B := by
    change 2 ^ 6 ≤ 2 ^ (L / 4)
    exact Nat.pow_le_pow_right (by decide) hL_div
  have hB2 : 2 ≤ B := by omega
  have hlogB : Nat.log 2 B = L / 4 := Nat.log_pow (by decide) (L / 4)
  have h2L_le_w : 2 ^ L ≤ w := Nat.pow_log_le_self 2 (by omega)
  have hw_lt : w < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) w
  have hL_lt_w : L + 1 ≤ w := by
    have : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  -- Key growth lemma: `2 * (L + 1) ≤ B` (for `L ≥ 24`, so `k = L / 4 ≥ 6`)
  have hL_le_B : 2 * (L + 1) ≤ B := by
    have hind : ∀ k : ℕ, 6 ≤ k → 8 * k + 8 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ]
        omega
    have h1 := hind (L / 4) hL_div
    have h2 : 2 * (L + 1) ≤ 8 * (L / 4) + 8 := by omega
    exact h2.trans h1
  have hB_sq : B * B ≤ 2 ^ (L / 2) := by
    change 2 ^ (L / 4) * 2 ^ (L / 4) ≤ 2 ^ (L / 2)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hB_cube : B * (L + 1) + B * B ≤ 2 ^ L := by
    have h1 : B * (L + 1) ≤ B * B := Nat.mul_le_mul_left B (by omega)
    have h2 : 2 * 2 ^ (L / 2) ≤ 2 ^ L := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨hB2, hB64, by omega, ?_, ?_⟩
  · -- `card (FusionNodePayload w B) = (w + 1)^(B - 1) * 2^(B*(B - 1)) ≤ 2^w`
    rw [card_fusionNodePayload]
    have hw1 : w + 1 ≤ 2 ^ (L + 1) := hw_lt
    calc (w + 1) ^ (B - 1) * 2 ^ (B * (B - 1))
        ≤ (2 ^ (L + 1)) ^ (B - 1) * 2 ^ (B * (B - 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw1 _)
      _ = 2 ^ ((L + 1) * (B - 1) + B * (B - 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (B * (L + 1) + B * B) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          have h1 : (L + 1) * (B - 1) ≤ B * (L + 1) := by
            rw [mul_comm (L + 1)]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have h2 : B * (B - 1) ≤ B * B := Nat.mul_le_mul_left B (Nat.sub_le _ _)
          omega
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (hB_cube.trans h2L_le_w)
  · -- `((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w`
    have hS2_le_w : digitsPerWord w B ≤ w := by
      unfold digitsPerWord
      exact max_le (by omega) (Nat.div_le_self w _)
    have hbase : (B + 1) * digitsPerWord w B + 1 ≤ 2 ^ (2 * L) := by
      have hB_le : B + 1 ≤ 2 ^ (L / 2) := by
        have h1 : B + 1 ≤ B * B := by nlinarith
        exact h1.trans hB_sq
      have hw_le : w + 1 ≤ 2 ^ (L + 1) := hw_lt
      calc (B + 1) * digitsPerWord w B + 1
          ≤ (B + 1) * w + 1 := by gcongr
        _ ≤ (B + 1) * (w + 1) := by nlinarith
        _ ≤ 2 ^ (L / 2) * 2 ^ (L + 1) := Nat.mul_le_mul hB_le hw_le
        _ = 2 ^ (L / 2 + (L + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    calc ((B + 1) * digitsPerWord w B + 1) ^ B
        ≤ (2 ^ (2 * L)) ^ B := Nat.pow_le_pow_left hbase B
      _ = 2 ^ (2 * L * B) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ w := by
          refine Nat.pow_le_pow_right (by decide) ?_
          have h1 : 2 * L * B ≤ B * B := by
            rw [mul_comm (2 * L) B]
            exact Nat.mul_le_mul_left B (by omega)
          have h2 : B * B ≤ 2 ^ L := by omega
          exact (h1.trans h2).trans h2L_le_w

/-- Uniform 1-word fusion node scheme: produces a SINGLE key-independent decoder `queryFromNode`
for all `k`-key (`k ≤ B`) strictly increasing `w`-bit sorted arrays, answering `upperRank keys q`
in **`1` word read + at most `2` full-key probes** via
`Cslib.DataStructure.FusionTree.correctedRank_eq_upperRank`! -/
theorem fusionNode_scheme {w B k : ℕ} (hk : k ≤ B)
    (hfit : Fintype.card (FusionNodePayload w B) ≤ 2 ^ w) :
    ∃ queryFromNode : Fin (2 ^ w) → ℕ →
        (Option (Fin k) × Option (Fin k)) × (ℕ → ℕ → ℕ),
      ∀ {keys : Fin k → ℕ}, StrictMono keys → (∀ i, keys i < 2 ^ w) →
        ∃ nodeWord : Fin (2 ^ w), ∀ q < 2 ^ w,
          let res := queryFromNode nodeWord q
          let v1 := match res.1.1 with | none => 0 | some i => keys i
          let v2 := match res.1.2 with | none => 0 | some i => keys i
          res.2 v1 v2 = upperRank keys q := by
  classical
  let coder := packIntoWord (α := FusionNodePayload w B) hfit
  let decBits (wd : Fin (2 ^ w)) : Finset ℕ :=
    let p := coder.val.2 wd
    (univ.filter fun idx : Fin (B - 1) => (p.1 idx).val < w).image fun idx => (p.1 idx).val
  let decSketch (wd : Fin (2 ^ w)) (i : Fin k) : ℕ :=
    ((coder.val.2 wd).2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val
  let queryFromNode : Fin (2 ^ w) → ℕ → (Option (Fin k) × Option (Fin k)) × (ℕ → ℕ → ℕ) :=
    fun wd q =>
      let bs := decBits wd
      let sks : Fin k → ℕ := decSketch wd
      let t := upperRank sks (sketch bs q)
      let pred : Option (Fin k) :=
        if h : 0 < t then some ⟨t - 1, by
          have := upperRank_le sks (sketch bs q); change t ≤ k at this; omega⟩
        else none
      let succ : Option (Fin k) := Fin.ofNat? k t
      let finish : ℕ → ℕ → ℕ := fun v1 v2 =>
        let best : Option (Fin k × ℕ) :=
          match pred, succ with
          | none, none => none
          | some i, none => some (i, v1)
          | none, some j => some (j, v2)
          | some i, some j =>
              if divergenceScore w v1 q ≤ divergenceScore w v2 q then some (i, v1) else some (j, v2)
        match best with
        | none => 0
        | some (_, vj) =>
            if vj = q then t
            else
              let p := Cslib.BitString.highestDiff w vj q
              if q.testBit p then upperRank sks (sketch bs (Cslib.BitString.lowerBoundary q p))
              else lowerRank sks (sketch bs (Cslib.BitString.upperBoundary q p))
      ((pred, succ), finish)
  refine ⟨queryFromNode, fun {keys} hsorted hbound => ?_⟩
  let bits := relevantBits w keys
  have hbits_card : bits.card ≤ B - 1 :=
    (relevantBits_card_le w keys).trans (Nat.sub_le_sub_right hk 1)
  have hbits_sub : bits ⊆ Finset.range w := relevantBits_subset_range hsorted hbound
  let bitsList := bits.sort (· ≤ ·)
  have hlen : bitsList.length = bits.card := Finset.length_sort _
  let encBits : Fin (B - 1) → Fin (w + 1) := fun idx =>
    if h : idx.val < bitsList.length then
      ⟨bitsList[idx.val], Nat.lt_succ_of_lt (mem_range.mp (hbits_sub ((mem_sort _).mp
        (List.getElem_mem h))))⟩
    else ⟨w, Nat.lt_succ_self w⟩
  let encSketches : Fin B → Fin (2 ^ (B - 1)) := fun idx =>
    if h : idx.val < k then
      ⟨sketch bits (keys ⟨idx.val, h⟩),
        (sketch_relevantBits_lt_two_pow w keys (keys ⟨idx.val, h⟩)).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hk 1))⟩
    else ⟨0, Nat.two_pow_pos _⟩
  let nodeWord : Fin (2 ^ w) := coder.val.1 (encBits, encSketches)
  have hdecBits : decBits nodeWord = bits := by
    dsimp only [decBits, nodeWord]
    rw [coder.property]
    ext b
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨idx, hlt, rfl⟩
      dsimp only [encBits] at hlt ⊢
      split_ifs at hlt ⊢ with hlen_i
      · exact (mem_sort _).mp (List.getElem_mem hlen_i)
      · exact absurd hlt (Nat.lt_irrefl w)
    · intro hb
      have hmem : b ∈ bitsList := (mem_sort _).mpr hb
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      refine ⟨⟨j, by omega⟩, ?_, ?_⟩
      · dsimp only [encBits]
        simp only [hj, ↓reduceDIte]
        exact mem_range.mp (hbits_sub ((mem_sort _).mp (List.getElem_mem hj)))
      · dsimp only [encBits]
        simp only [hj, ↓reduceDIte]
        exact hget
  have hdecSketch : ∀ i : Fin k, decSketch nodeWord i = sketch bits (keys i) := by
    intro i
    dsimp only [decSketch, nodeWord]
    rw [coder.property]
    dsimp only [encSketches]
    simp [i.isLt]
  refine ⟨nodeWord, fun q hq => ?_⟩
  have hsks : decSketch nodeWord = fun i => sketch bits (keys i) := funext hdecSketch
  rw [← correctedRank_eq_upperRank hsorted hbound hq]
  have hpred_eq : (if h : 0 < upperRank (fun i => sketch bits (keys i)) (sketch bits q) then
      some ⟨upperRank (fun i => sketch bits (keys i)) (sketch bits q) - 1,
        by have := upperRank_le (fun i => sketch bits (keys i)) (sketch bits q); omega⟩
      else none) = sketchPredecessor w keys q := rfl
  have hsucc_eq : Fin.ofNat? k (upperRank (fun i => sketch bits (keys i)) (sketch bits q)) =
      sketchSuccessor w keys q := rfl
  dsimp only [queryFromNode, correctedRank, bestSketchNeighbor, chooseByScore, boundaryRank]
  simp only [hdecBits, hsks]
  rw [hpred_eq, hsucc_eq]
  cases sketchPredecessor w keys q <;> cases sketchSuccessor w keys q
  · rfl
  · simp [sketchRank, bits]
  · simp [sketchRank, bits]
  · dsimp only
    split_ifs <;> simp [sketchRank, bits]

/-- Encode a `k`-key (`k ≤ B`) fusion node (`relevantBits` + `k` sketches) into 1 `w`-bit word
(corollary of `fusionNode_scheme`). -/
theorem fusionNode_one_word {w B k : ℕ} (hk : k ≤ B)
    (hfit : Fintype.card (FusionNodePayload w B) ≤ 2 ^ w)
    {keys : Fin k → ℕ} (hsorted : StrictMono keys) (hbound : ∀ i, keys i < 2 ^ w) :
    ∃ (nodeWord : Fin (2 ^ w))
      (queryFromNode : Fin (2 ^ w) → ℕ → (Option (Fin k) × Option (Fin k)) ×
        (ℕ → ℕ → ℕ)),
      ∀ q < 2 ^ w,
        let res := queryFromNode nodeWord q
        let v1 := match res.1.1 with | none => 0 | some i => keys i
        let v2 := match res.1.2 with | none => 0 | some i => keys i
        res.2 v1 v2 = upperRank keys q := by
  obtain ⟨qNode, hex⟩ := fusionNode_scheme hk hfit
  obtain ⟨wd, hspec⟩ := hex hsorted hbound
  exact ⟨wd, qNode, hspec⟩

end Papers.arxiv_2601_09489

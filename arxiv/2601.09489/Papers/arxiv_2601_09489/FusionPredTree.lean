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

public import Papers.arxiv_2601_09489.CellProbePrimitives
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indirect `B`-Ary Fusion Predecessor Tree & Packed Reference Arrays

This module builds three unconditional cell-probe (`Cslib.CellProbe`) schemes on top of
`CellProbePrimitives.lean` under standard Lean axioms only:

1. **Packed small-integer arrays (`packedNatArray_scheme`, `packedNatArray_exists`)**: packs `k`
   integers `< 2 ^ bits` (`1 ≤ bits ≤ w`) into `⌈k / (w / bits)⌉ ≤ 2 * k * bits / w + 1` words of
   `w` bits, answering any single-entry lookup in `1` cell probe with an instance-independent
   reader.
2. **Indirect binary predecessor search (`binaryPredTree_scheme`, `binaryPredTree_exists`)**:
   answers `upperRank keys q` on `n` strictly increasing keys accessed via an indirect `c_k`-probe
   key reader using `0` extra words and at most `c_k * (Nat.log 2 n + 1)` probes (used when
   `w < 2 ^ 24`).
3. **Indirect `B`-ary Fusion Predecessor Tree (`fusionPredTree_scheme`, `fusionPredTree_exists`)**:
   builds a pointer-free level-packed `B`-ary search tree of `1`-word fusion nodes
   (`fusionNode_scheme`, reusing `Cslib.DataStructure.FusionTree.correctedRank_eq_upperRank`) using
   at most `4 * (n / B) + 1` words and answering `upperRank keys q` in at most
   `(1 + 2 * c_k) * (Nat.log B (n + 1) + 1)` cell probes (used when `w ≥ 2 ^ 24`).
4. **Binary digit word-fit (`digit_word_fit_binary`)**: verifies that `B = 2` satisfies the
   `PackedDigitArray` within-superblock word-fit bound for all `w ≥ 12`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe Cslib.DataStructure.FusionTree
open scoped BigOperators

/-! ### 1. Binary Digit Word-Fit (`w ≥ 12`, `B = 2`) -/

/-- For every word size `w ≥ 12`, `B = 2` satisfies the `PackedDigitArray` word-fit bounds
`Nat.log 2 2 + 1 ≤ w` and `((2 + 1) * digitsPerWord w 2 + 1) ^ 2 ≤ 2 ^ w`. -/
theorem digit_word_fit_binary {w : ℕ} (hw : 12 ≤ w) :
    Nat.log 2 2 + 1 ≤ w ∧ ((2 + 1) * digitsPerWord w 2 + 1) ^ 2 ≤ 2 ^ w := by
  have hlog2 : Nat.log 2 2 = 1 := by decide
  refine ⟨by omega, ?_⟩
  have hS2 : digitsPerWord w 2 = w / 2 := by
    rw [digitsPerWord_eq, hlog2]
    exact max_eq_right (by omega)
  rw [hS2]
  have hbase : 3 * (w / 2) + 1 ≤ 2 * w := by omega
  have hsq : ((2 + 1) * (w / 2) + 1) ^ 2 ≤ 4 * w ^ 2 := by
    calc ((2 + 1) * (w / 2) + 1) ^ 2 ≤ (2 * w) ^ 2 := Nat.pow_le_pow_left hbase 2
      _ = 4 * w ^ 2 := by ring
  have hexp : ∀ n : ℕ, 12 ≤ n → 4 * n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ' 2 m]
      have hlin : 4 * (m + 1) ^ 2 ≤ 2 * (4 * m ^ 2) := by nlinarith
      exact hlin.trans (Nat.mul_le_mul_left 2 ih)
  exact hsq.trans (hexp w hw)

/-! ### 2. Packed Small-Integer Arrays (`1` Cell Probe Lookup) -/

/-- Number of `w`-bit words required to pack `k` entries of `bits` bits each (`1 ≤ bits ≤ w`). -/
def packedNatArraySpace (k w bits : ℕ) : ℕ :=
  let m := max 1 (w / bits)
  (k + m - 1) / m

/-- Elementary space bound: `packedNatArraySpace k w bits ≤ 2 * k * bits / w + 1` whenever
`1 ≤ bits ≤ w`. -/
theorem packedNatArraySpace_le {k w bits : ℕ} (hbits : 1 ≤ bits) (hbw : bits ≤ w) :
    packedNatArraySpace k w bits ≤ 2 * k * bits / w + 1 := by
  unfold packedNatArraySpace
  have hm_ge1 : 1 ≤ w / bits := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm_eq : max 1 (w / bits) = w / bits := max_eq_right hm_ge1
  set m := w / bits
  rw [hm_eq]
  have hm_pos : 0 < m := by omega
  have hceil : (k + m - 1) / m ≤ k / m + 1 := by
    have hdm := Nat.div_add_mod k m
    have hml := Nat.mod_lt k hm_pos
    have hlt : k + m - 1 < m * (k / m + 2) := by rw [Nat.mul_add]; omega
    have := Nat.div_lt_of_lt_mul hlt
    omega
  have hw_le : w ≤ 2 * m * bits := by
    have hdm := Nat.div_add_mod w bits
    have hml := Nat.mod_lt w (by omega : 0 < bits)
    have hcomm : bits * (w / bits) = m * bits := Nat.mul_comm _ _
    have h1 : w ≤ (m + 1) * bits := by
      have : (m + 1) * bits = m * bits + bits := by ring
      omega
    have h2 : (m + 1) * bits ≤ 2 * m * bits := Nat.mul_le_mul_right bits (by omega)
    exact h1.trans h2
  have hdiv : k / m ≤ 2 * k * bits / w := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr ?_
    calc (k / m) * w ≤ (k / m) * (2 * m * bits) := Nat.mul_le_mul_left _ hw_le
      _ = 2 * ((k / m) * m) * bits := by ring
      _ ≤ 2 * k * bits := by
          have := Nat.div_mul_le_self k m
          exact Nat.mul_le_mul_right bits (Nat.mul_le_mul_left 2 this)
  dsimp only
  omega

/-- Uniform packed small-integer array scheme: produces a SINGLE data-independent `1`-probe
reader `readVal` for all `k`-entry arrays of `bits`-bit integers (`1 ≤ bits ≤ w`) stored in
`packedNatArraySpace k w bits` words of `w` bits. -/
theorem packedNatArray_scheme {k w bits : ℕ} (hbits : 1 ≤ bits) (hbw : bits ≤ w) :
    ∃ readVal : Fin k → ProbeTree (packedNatArraySpace k w bits) w ℕ,
      (∀ i, IsReadOnly (readVal i)) ∧
      (∀ i mem, (readVal i).probes mem ≤ 1) ∧
      (∀ (vals : Fin k → ℕ), (∀ i, vals i < 2 ^ bits) →
        ∃ mem : Mem (packedNatArraySpace k w bits) w,
          ∀ i, (readVal i).eval mem = vals i) := by
  classical
  have hm_ge1 : 1 ≤ w / bits := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  set m := max 1 (w / bits)
  have hm_eq : m = w / bits := max_eq_right hm_ge1
  have hm_pos : 0 < m := by omega
  set S := packedNatArraySpace k w bits
  have hcard : Fintype.card (Fin m → Fin (2 ^ bits)) ≤ 2 ^ w := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, hm_eq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le w bits)
  have : Nonempty (Fin (2 ^ bits)) := ⟨⟨0, Nat.two_pow_pos bits⟩⟩
  let coder := packIntoWord (α := Fin m → Fin (2 ^ bits)) hcard
  have hk_le : k ≤ S * m := by
    have hdm := Nat.div_add_mod (k + m - 1) m
    have hml := Nat.mod_lt (k + m - 1) hm_pos
    have hcomm : m * S = S * m := Nat.mul_comm _ _
    have hS : S = (k + m - 1) / m := rfl
    rw [← hS] at hdm
    omega
  let readVal : Fin k → ProbeTree S w ℕ := fun i =>
    have hb : i.val / m < S := Nat.div_lt_of_lt_mul (by
      have hi : i.val < S * m := lt_of_lt_of_le i.isLt hk_le
      linarith [mul_comm S m])
    (ProbeTree.read ⟨i.val / m, hb⟩) >>= fun wd =>
      pure ((coder.val.2 wd) ⟨i.val % m, Nat.mod_lt i.val hm_pos⟩).val
  refine ⟨readVal, ?_, ?_, ?_⟩
  · intro i
    exact isReadOnly_bind (isReadOnly_read _) fun _ => isReadOnly_pure _
  · intro i mem
    dsimp only [readVal]
    rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.probes_pure]
  · intro vals hbound
    let blockArr (b : Fin S) : Fin m → Fin (2 ^ bits) := fun off =>
      if h : b.val * m + off.val < k then
        ⟨vals ⟨b.val * m + off.val, h⟩, hbound _⟩
      else ⟨0, Nat.two_pow_pos bits⟩
    let mem : Mem S w := fun b => coder.val.1 (blockArr b)
    refine ⟨mem, fun i => ?_⟩
    dsimp only [readVal, mem]
    rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read, ProbeTree.eval_pure,
      coder.property]
    dsimp only [blockArr]
    have hsum : (i.val / m) * m + i.val % m = i.val := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hlt : (i.val / m) * m + i.val % m < k := hsum.symm ▸ i.isLt
    simp only [hlt, ↓reduceDIte]
    exact congrArg vals (Fin.ext hsum)

/-- Pack `k` integers `vals : Fin k → ℕ` with `vals i < 2 ^ bits` (`1 ≤ bits ≤ w`) into
`packedNatArraySpace k w bits` words of `w` bits, answering any lookup `vals i` in **`1` cell
probe** (corollary of `packedNatArray_scheme`). -/
theorem packedNatArray_exists {k w bits : ℕ} (hbits : 1 ≤ bits) (hbw : bits ≤ w)
    (vals : Fin k → ℕ) (hbound : ∀ i, vals i < 2 ^ bits) :
    ∃ (mem : Mem (packedNatArraySpace k w bits) w)
      (readVal : Fin k → ProbeTree (packedNatArraySpace k w bits) w ℕ),
      (∀ i, IsReadOnly (readVal i)) ∧
      (∀ i, (readVal i).probes mem ≤ 1) ∧
      (∀ i, (readVal i).eval mem = vals i) := by
  obtain ⟨readVal, hro, hpr, hex⟩ := packedNatArray_scheme hbits hbw
  obtain ⟨mem, hev⟩ := hex vals hbound
  exact ⟨mem, readVal, hro, fun i => hpr i mem, hev⟩

/-! ### 3. Indirect Binary Predecessor Search (`0` Extra Words) -/

/-- Characterization of `upperRank` on a strictly monotone sequence `keys : Fin n → ℕ`:
`upperRank keys q = r` iff every `i < r` has `keys i ≤ q` and every `i ≥ r` has `q < keys i`. -/
theorem upperRank_eq_of_partition {n : ℕ} {keys : Fin n → ℕ} (q r : ℕ) (hr : r ≤ n)
    (hle : ∀ i : Fin n, i.val < r → keys i ≤ q)
    (hgt : ∀ i : Fin n, r ≤ i.val → q < keys i) :
    upperRank keys q = r := by
  unfold upperRank
  have hfilt : (univ.filter fun i : Fin n => keys i ≤ q) =
      univ.filter fun i : Fin n => i.val < r := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi
      by_contra hnot
      have := hgt i (not_lt.mp hnot)
      omega
    · exact hle i
  rw [hfilt]
  refine (Finset.card_bij
    (fun (i : Fin n) hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin r))
    (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩,
      mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)).trans (Fintype.card_fin r)

/-- Index `i` precedes `upperRank keys q` iff `keys i ≤ q` (for strictly increasing `keys`). -/
theorem upperRank_iff_le {n : ℕ} {keys : Fin n → ℕ} (hsorted : StrictMono keys)
    (q : ℕ) (i : Fin n) : i.val < upperRank keys q ↔ keys i ≤ q := by
  unfold upperRank
  constructor
  · intro hlt
    by_contra hnot
    have hgt : q < keys i := not_le.mp hnot
    have hsub : (univ.filter fun j : Fin n => keys j ≤ q) ⊆ Finset.Iio i := by
      intro j hj
      exact mem_Iio.mpr (hsorted.lt_iff_lt.mp (lt_of_le_of_lt (mem_filter.mp hj).2 hgt))
    have hcard := (card_le_card hsub).trans_eq (Fin.card_Iio i)
    omega
  · intro hle
    have hsub : Finset.Iic i ⊆ univ.filter fun j : Fin n => keys j ≤ q := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (hsorted.monotone (mem_Iic.mp hj)).trans hle⟩
    have hcard := (Fin.card_Iic i).symm.trans_le (card_le_card hsub)
    omega

/-- Recursive binary-search `ProbeTree` over `[lo, lo + len)` with fuel `f`. -/
private def binSearchLoop {n S w : ℕ} (readKey : Fin n → ProbeTree S w ℕ) (q : ℕ) :
    (f lo len : ℕ) → lo + len ≤ n → ProbeTree S w ℕ
  | 0, lo, _, _ => pure lo
  | f + 1, lo, len, h =>
      if hlen : len = 0 then pure lo
      else
        let mid := lo + len / 2
        have hmid : mid < n := by omega
        (readKey ⟨mid, hmid⟩) >>= fun v =>
          if v ≤ q then
            binSearchLoop readKey q f (mid + 1) (len - len / 2 - 1) (by omega)
          else
            binSearchLoop readKey q f lo (len / 2) (by omega)

private theorem isReadOnly_binSearchLoop {n S w : ℕ} {readKey : Fin n → ProbeTree S w ℕ}
    (hro : ∀ i, IsReadOnly (readKey i)) (q : ℕ) :
    ∀ (f lo len : ℕ) (h : lo + len ≤ n), IsReadOnly (binSearchLoop readKey q f lo len h)
  | 0, _, _, _ => isReadOnly_pure _
  | f + 1, lo, len, h => by
    unfold binSearchLoop
    split_ifs
    · exact isReadOnly_pure _
    · refine isReadOnly_bind (hro _) fun v => ?_
      split_ifs
      · exact isReadOnly_binSearchLoop hro q f _ _ _
      · exact isReadOnly_binSearchLoop hro q f _ _ _

private theorem binSearchLoop_probes {n S w c_k : ℕ} {readKey : Fin n → ProbeTree S w ℕ}
    (hro : ∀ i, IsReadOnly (readKey i)) (mem : Mem S w)
    (hpr : ∀ i, (readKey i).probes mem ≤ c_k) (q : ℕ) :
    ∀ (f lo len : ℕ) (h : lo + len ≤ n),
      (binSearchLoop readKey q f lo len h).probes mem ≤ f * c_k
  | 0, _, _, _ => by simp [binSearchLoop]
  | f + 1, lo, len, h => by
    unfold binSearchLoop
    split_ifs
    · simp
    · rw [probes_bind_of_readOnly (hro _)]
      have hp1 := hpr ⟨lo + len / 2, by omega⟩
      have hp2 : (if (readKey ⟨lo + len / 2, by omega⟩).eval mem ≤ q then
            binSearchLoop readKey q f (lo + len / 2 + 1) (len - len / 2 - 1) (by omega)
          else
            binSearchLoop readKey q f lo (len / 2) (by omega)).probes mem ≤ f * c_k := by
        split_ifs
        · exact binSearchLoop_probes hro mem hpr q f _ _ _
        · exact binSearchLoop_probes hro mem hpr q f _ _ _
      have hmul : (f + 1) * c_k = f * c_k + c_k := by ring
      omega

private theorem binSearchLoop_eval {n S w : ℕ} {keys : Fin n → ℕ} (hsorted : StrictMono keys)
    {readKey : Fin n → ProbeTree S w ℕ} (hro : ∀ i, IsReadOnly (readKey i)) (mem : Mem S w)
    (hev : ∀ i, (readKey i).eval mem = keys i) (q : ℕ) :
    ∀ (f lo len : ℕ) (h : lo + len ≤ n),
      len < 2 ^ f →
      (∀ i : Fin n, i.val < lo → keys i ≤ q) →
      (∀ i : Fin n, lo + len ≤ i.val → q < keys i) →
      (binSearchLoop readKey q f lo len h).eval mem = upperRank keys q
  | 0, lo, len, h, hlt, hlo, hhi => by
    have hlen0 : len = 0 := by simp at hlt; omega
    subst hlen0
    simpa [binSearchLoop] using
      (upperRank_eq_of_partition q lo (by omega) hlo (by simpa using hhi)).symm
  | f + 1, lo, len, h, hlt, hlo, hhi => by
    unfold binSearchLoop
    split_ifs with hlen0
    · subst hlen0
      simpa using (upperRank_eq_of_partition q lo (by omega) hlo (by simpa using hhi)).symm
    · rw [ProbeTree.eval_bind, (hro _).nextMem_eq mem, hev]
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ']
      split_ifs with hle
      · refine binSearchLoop_eval hsorted hro mem hev q f (lo + len / 2 + 1)
          (len - len / 2 - 1) (by omega) (by omega) ?_ ?_
        · intro i hi
          have hle_i : i ≤ ⟨lo + len / 2, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
          exact (hsorted.monotone hle_i).trans hle
        · intro i hi
          exact hhi i (by omega)
      · refine binSearchLoop_eval hsorted hro mem hev q f lo (len / 2) (by omega) (by omega) hlo ?_
        · intro i hi
          have hge_i : ⟨lo + len / 2, by omega⟩ ≤ i := Fin.le_def.mpr (by dsimp; omega)
          exact lt_of_lt_of_le (not_le.mp hle) (hsorted.monotone hge_i)

/-- Uniform indirect binary predecessor search scheme (`0` extra cells): produces a single
key-independent query function answering `upperRank keys q` in at most `c_k * (Nat.log 2 n + 1)`
cell probes. -/
theorem binaryPredTree_scheme {w : ℕ} :
    ∃ qTree : ∀ {S_tot n : ℕ}, (Fin n → ProbeTree S_tot w ℕ) → ℕ → ProbeTree S_tot w ℕ,
      (∀ {S_tot n} (readKey : Fin n → ProbeTree S_tot w ℕ) q,
        (∀ i, IsReadOnly (readKey i)) → IsReadOnly (qTree readKey q)) ∧
      (∀ {S_tot n c_k} (totMem : Mem S_tot w) (readKey : Fin n → ProbeTree S_tot w ℕ) q,
        (∀ i, IsReadOnly (readKey i)) →
        (∀ i, (readKey i).probes totMem ≤ c_k) →
        (qTree readKey q).probes totMem ≤ c_k * (Nat.log 2 n + 1)) ∧
      (∀ {S_tot n} {keys : Fin n → ℕ} (totMem : Mem S_tot w)
          (readKey : Fin n → ProbeTree S_tot w ℕ),
        StrictMono keys →
        (∀ i, IsReadOnly (readKey i)) →
        (∀ i, (readKey i).eval totMem = keys i) →
        ∀ q, (qTree readKey q).eval totMem = upperRank keys q) := by
  refine ⟨fun {_ n} readKey q => binSearchLoop readKey q (Nat.log 2 n + 1) 0 n (by omega),
    fun _ _ hro => isReadOnly_binSearchLoop hro _ _ 0 _ (by omega),
    fun totMem readKey q hro hpr => by
      simpa [mul_comm] using binSearchLoop_probes hro totMem hpr q (Nat.log 2 _ + 1) 0 _ (by omega),
    fun totMem readKey hsorted hro hev q =>
      binSearchLoop_eval hsorted hro totMem hev q (Nat.log 2 _ + 1) 0 _ (by omega)
        (Nat.lt_pow_succ_log_self (by decide) _)
        (fun i hi => by omega)
        (fun i hi => by have := i.isLt; omega)⟩

/-- Indirect binary predecessor search: using `0` extra cells, answers `upperRank keys q` on
`n` strictly increasing keys via a read-only `c_k`-probe key reader in at most
`c_k * (Nat.log 2 n + 1)` cell probes (corollary of `binaryPredTree_scheme`). -/
theorem binaryPredTree_exists {n S w c_k : ℕ} {keys : Fin n → ℕ} (hsorted : StrictMono keys)
    (mem : Mem S w) (readKey : Fin n → ProbeTree S w ℕ)
    (hro : ∀ i, IsReadOnly (readKey i))
    (hpr : ∀ i, (readKey i).probes mem ≤ c_k)
    (hev : ∀ i, (readKey i).eval mem = keys i) :
    ∃ qTree : ℕ → ProbeTree S w ℕ,
      (∀ q, IsReadOnly (qTree q)) ∧
      (∀ q, (qTree q).probes mem ≤ c_k * (Nat.log 2 n + 1)) ∧
      (∀ q, (qTree q).eval mem = upperRank keys q) := by
  obtain ⟨qTree, hro', hpr', hev'⟩ := binaryPredTree_scheme (w := w)
  exact ⟨qTree readKey, fun q => hro' readKey q hro,
    fun q => hpr' mem readKey q hro hpr, fun q => hev' mem readKey hsorted hro hev q⟩

/-! ### 4. Pointer-Free `B`-Ary Fusion Predecessor Tree (`O(n / B + 1)` Words) -/

/-- Number of nodes at level `ℓ` (`0 ≤ ℓ ≤ H`) in the pointer-free `B`-ary fusion tree on `n`
keys: `⌈n / B ^ (ℓ + 1)⌉`. -/
def fusionLevelNodes (B n ℓ : ℕ) : ℕ :=
  (n + B ^ (ℓ + 1) - 1) / B ^ (ℓ + 1)

/-- Height (top level index) of the `B`-ary fusion tree on `n` keys: `Nat.log B (n - 1)`. -/
def fusionTreeHeight (B n : ℕ) : ℕ :=
  Nat.log B (n - 1)

/-- Total number of 1-word fusion nodes across levels `0 .. fusionTreeHeight B n` (and `0` when
`n = 0`). -/
def fusionTreeSpace (B n : ℕ) : ℕ :=
  if n = 0 then 0
  else ∑ ℓ : Fin (fusionTreeHeight B n + 1), fusionLevelNodes B n ℓ.val

/-- Monotonicity of `fusionTreeSpace` in `n`. -/
theorem fusionTreeSpace_mono {B n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    fusionTreeSpace B n₁ ≤ fusionTreeSpace B n₂ := by
  unfold fusionTreeSpace
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · have hH : fusionTreeHeight B n₁ ≤ fusionTreeHeight B n₂ := Nat.log_mono_right (by omega)
    have hlev : ∀ ℓ : ℕ, fusionLevelNodes B n₁ ℓ ≤ fusionLevelNodes B n₂ ℓ := fun ℓ =>
      Nat.div_le_div_right (by omega)
    calc ∑ ℓ : Fin (fusionTreeHeight B n₁ + 1), fusionLevelNodes B n₁ ℓ.val
        ≤ ∑ ℓ : Fin (fusionTreeHeight B n₁ + 1), fusionLevelNodes B n₂ ℓ.val :=
          sum_le_sum fun ℓ _ => hlev ℓ.val
      _ = ∑ ℓ ∈ univ.image (fun ℓ : Fin (fusionTreeHeight B n₁ + 1) =>
            (⟨ℓ.val, by omega⟩ : Fin (fusionTreeHeight B n₂ + 1))),
            fusionLevelNodes B n₂ ℓ.val := by
          rw [sum_image (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))]
      _ ≤ ∑ ℓ : Fin (fusionTreeHeight B n₂ + 1), fusionLevelNodes B n₂ ℓ.val :=
          sum_le_sum_of_subset (subset_univ _)

/-- Space bound for the `B`-ary fusion tree: `fusionTreeSpace B n ≤ 4 * (n / B) + 1` for `B ≥ 2`! -/
theorem fusionTreeSpace_le {B n : ℕ} (hB : 2 ≤ B) :
    fusionTreeSpace B n ≤ 4 * (n / B) + 1 := by
  unfold fusionTreeSpace
  split_ifs with hn0
  · omega
  · set H := fusionTreeHeight B n
    have hBpos : 0 < B := by omega
    have hn_le_top : n ≤ B ^ (H + 1) := by
      have hlt : n - 1 < B ^ (H + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < B) (n - 1)
      omega
    have htop_eq : fusionLevelNodes B n H = 1 := by
      unfold fusionLevelNodes
      have hpow_pos : 0 < B ^ (H + 1) := Nat.pow_pos hBpos
      have h1 : B ^ (H + 1) ≤ n + B ^ (H + 1) - 1 := by omega
      have h2 : n + B ^ (H + 1) - 1 < 2 * B ^ (H + 1) := by omega
      have hge : 1 ≤ (n + B ^ (H + 1) - 1) / B ^ (H + 1) :=
        (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using h1)
      have hlt : (n + B ^ (H + 1) - 1) / B ^ (H + 1) < 2 :=
        Nat.div_lt_of_lt_mul (by linarith [mul_comm 2 (B ^ (H + 1))])
      omega
    have hsplit : ∑ ℓ : Fin (H + 1), fusionLevelNodes B n ℓ.val =
        (∑ ℓ : Fin H, fusionLevelNodes B n ℓ.val) + fusionLevelNodes B n H :=
      Fin.sum_univ_castSucc _
    rw [hsplit, htop_eq]
    have hle_double : ∀ ℓ : Fin H, fusionLevelNodes B n ℓ.val ≤ 2 * (n / B ^ (ℓ.val + 1)) := by
      intro ℓ
      have hH_pos : 0 < H := Nat.pos_of_ne_zero (by intro h0; have := ℓ.isLt; omega)
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        have : H = 0 := by simp [H, fusionTreeHeight, hn1]
        omega
      have hBH_le : B ^ H ≤ n - 1 := Nat.pow_log_le_self B (by omega)
      have hpow_le : B ^ (ℓ.val + 1) ≤ n :=
        (Nat.pow_le_pow_right hBpos (by omega : ℓ.val + 1 ≤ H)).trans (by omega)
      have hpow_pos : 0 < B ^ (ℓ.val + 1) := Nat.pow_pos hBpos
      have hq_ge1 : 1 ≤ n / B ^ (ℓ.val + 1) :=
        (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hpow_le)
      unfold fusionLevelNodes
      have hdm := Nat.div_add_mod n (B ^ (ℓ.val + 1))
      have hml := Nat.mod_lt n hpow_pos
      have hlt : n + B ^ (ℓ.val + 1) - 1 < B ^ (ℓ.val + 1) * (n / B ^ (ℓ.val + 1) + 2) := by
        rw [Nat.mul_add]; omega
      have hceil : (n + B ^ (ℓ.val + 1) - 1) / B ^ (ℓ.val + 1) ≤ n / B ^ (ℓ.val + 1) + 1 := by
        have := Nat.div_lt_of_lt_mul hlt; omega
      omega
    have hgeom : ∀ m : ℕ, ∑ ℓ : Fin m, (n / B ^ (ℓ.val + 1)) ≤ 2 * (n / B) := by
      intro m
      have hstep : ∀ k : ℕ, ∀ a : ℕ, ∑ ℓ : Fin k, (a / B ^ ℓ.val) ≤ 2 * a := by
        intro k
        induction k with
        | zero => intro a; simp
        | succ k ih =>
          intro a
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
          have hdiv : ∀ i : Fin k, a / B ^ (i.val + 1) = (a / B) / B ^ i.val := fun i => by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          simp_rw [hdiv]
          have hrec := ih (a / B)
          have hhalf : 2 * (a / B) ≤ a := by
            calc 2 * (a / B) ≤ B * (a / B) := Nat.mul_le_mul_right _ hB
              _ ≤ a := Nat.mul_div_le a B
          omega
      have hrew : ∀ ℓ : Fin m, n / B ^ (ℓ.val + 1) = (n / B) / B ^ ℓ.val := fun ℓ => by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      simp_rw [hrew]
      exact hstep m (n / B)
    calc (∑ ℓ : Fin H, fusionLevelNodes B n ℓ.val) + 1
        ≤ (∑ ℓ : Fin H, 2 * (n / B ^ (ℓ.val + 1))) + 1 :=
          Nat.add_le_add_right (sum_le_sum fun ℓ _ => hle_double ℓ) 1
      _ = 2 * (∑ ℓ : Fin H, (n / B ^ (ℓ.val + 1))) + 1 := by rw [mul_sum]
      _ ≤ 2 * (2 * (n / B)) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hgeom H)) 1
      _ = 4 * (n / B) + 1 := by ring

/-- Helper: read an optional key via `readKey` (`none ↦ pure 0`, `some i ↦ readKey i`). -/
private def readOptKey {n S w : ℕ} (readKey : Fin n → ProbeTree S w ℕ) :
    Option (Fin n) → ProbeTree S w ℕ
  | none => pure 0
  | some i => readKey i

private theorem isReadOnly_readOptKey {n S w : ℕ} {readKey : Fin n → ProbeTree S w ℕ}
    (hro : ∀ i, IsReadOnly (readKey i)) (o : Option (Fin n)) :
    IsReadOnly (readOptKey readKey o) := by
  cases o with
  | none => exact isReadOnly_pure 0
  | some i => exact hro i

private theorem readOptKey_probes {n S w c_k : ℕ} {readKey : Fin n → ProbeTree S w ℕ}
    (mem : Mem S w) (hpr : ∀ i, (readKey i).probes mem ≤ c_k) (o : Option (Fin n)) :
    (readOptKey readKey o).probes mem ≤ c_k := by
  cases o with
  | none => simp [readOptKey]
  | some i => exact hpr i

/-- Offset of level `ℓ` inside the pointer-free `B`-ary fusion tree array. -/
private def fusionLevelOff (B n ℓ : ℕ) (hℓ : ℓ ≤ fusionTreeHeight B n) : ℕ :=
  blockOffset (fun i : Fin (fusionTreeHeight B n + 1) => fusionLevelNodes B n i.val)
    ⟨ℓ, Nat.lt_succ_of_le hℓ⟩

/-- Number of nonempty child blocks `∈ [1, B]` of node `(ℓ, j)` in a `B`-ary fusion tree on `n`
keys. -/
private def fusionKNode (B n ℓ j : ℕ) : ℕ :=
  min B ((n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) / B ^ ℓ)

private theorem fusionNode_mul_lt {B n ℓ j : ℕ} (hB : 2 ≤ B) (hj : j < fusionLevelNodes B n ℓ) :
    j * B ^ (ℓ + 1) < n := by
  have hpow : 0 < B ^ (ℓ + 1) := Nat.pow_pos (by omega)
  have hmul : (j + 1) * B ^ (ℓ + 1) ≤ n + B ^ (ℓ + 1) - 1 := by
    calc (j + 1) * B ^ (ℓ + 1)
        ≤ fusionLevelNodes B n ℓ * B ^ (ℓ + 1) := Nat.mul_le_mul_right _ hj
      _ ≤ n + B ^ (ℓ + 1) - 1 := Nat.div_mul_le_self _ _
  have hexp : (j + 1) * B ^ (ℓ + 1) = j * B ^ (ℓ + 1) + B ^ (ℓ + 1) := by ring
  omega

private theorem fusionKNode_pos {B n ℓ j : ℕ} (hB : 2 ≤ B) (hj : j < fusionLevelNodes B n ℓ) :
    0 < fusionKNode B n ℓ j := by
  have hpow : 0 < B ^ ℓ := Nat.pow_pos (by omega)
  have hlt := fusionNode_mul_lt hB hj
  have h1 : 1 ≤ (n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) / B ^ ℓ :=
    (Nat.le_div_iff_mul_le hpow).mpr (by omega)
  exact lt_min (by omega) h1

private theorem fusionRep_lt {B n ℓ j r : ℕ} (hB : 2 ≤ B) (hj : j < fusionLevelNodes B n ℓ)
    (hr : r < fusionKNode B n ℓ j) :
    j * B ^ (ℓ + 1) + r * B ^ ℓ < n := by
  have hpow : 0 < B ^ ℓ := Nat.pow_pos (by omega)
  have hr' : r < (n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) / B ^ ℓ :=
    lt_of_lt_of_le hr (min_le_right _ _)
  have hmul : (r + 1) * B ^ ℓ ≤ n - j * B ^ (ℓ + 1) + B ^ ℓ - 1 := by
    calc (r + 1) * B ^ ℓ
        ≤ ((n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) / B ^ ℓ) * B ^ ℓ := Nat.mul_le_mul_right _ hr'
      _ ≤ n - j * B ^ (ℓ + 1) + B ^ ℓ - 1 := Nat.div_mul_le_self _ _
  have hexp : (r + 1) * B ^ ℓ = r * B ^ ℓ + B ^ ℓ := by ring
  have hlt_j := fusionNode_mul_lt hB hj
  omega

private theorem fusionRep_cover {B n ℓ j : ℕ} (hB : 2 ≤ B) (hj : j < fusionLevelNodes B n ℓ) :
    min n ((j + 1) * B ^ (ℓ + 1)) ≤ j * B ^ (ℓ + 1) + fusionKNode B n ℓ j * B ^ ℓ := by
  have hpow : 0 < B ^ ℓ := Nat.pow_pos (by omega)
  dsimp only [fusionKNode]
  rcases le_total B ((n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) / B ^ ℓ) with hle | hle
  · rw [min_eq_left hle]
    have heq : j * B ^ (ℓ + 1) + B * B ^ ℓ = (j + 1) * B ^ (ℓ + 1) := by rw [pow_succ']; ring
    rw [heq]
    exact min_le_right _ _
  · rw [min_eq_right hle]
    have hdm := Nat.div_add_mod (n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) (B ^ ℓ)
    have hml := Nat.mod_lt (n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) hpow
    have hcomm : B ^ ℓ * ((n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) / B ^ ℓ) =
        ((n - j * B ^ (ℓ + 1) + B ^ ℓ - 1) / B ^ ℓ) * B ^ ℓ := Nat.mul_comm _ _
    have hlt_j := fusionNode_mul_lt hB hj
    exact (min_le_left _ _).trans (by omega)

private theorem fusionLevelOff_add_lt {B n ℓ j : ℕ} (hn0 : n ≠ 0)
    (hℓ : ℓ ≤ fusionTreeHeight B n) (hj : j < fusionLevelNodes B n ℓ) :
    fusionLevelOff B n ℓ hℓ + j < fusionTreeSpace B n := by
  have hsp : fusionTreeSpace B n =
      ∑ i : Fin (fusionTreeHeight B n + 1), fusionLevelNodes B n i.val := by
    simp [fusionTreeSpace, hn0]
  rw [hsp]
  exact lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    (blockOffset_add_le (fun i : Fin (fusionTreeHeight B n + 1) => fusionLevelNodes B n i.val)
      ⟨ℓ, Nat.lt_succ_of_le hℓ⟩)

/-- Top-level recursive top-down descent for the `B`-ary Fusion Predecessor Tree, parameterized
purely by the key-independent 1-word decoder `qNode` and indirect key reader `readKey`. -/
private def fusionDescend {S_tot n w B : ℕ} (hB : 2 ≤ B) (hn0 : n ≠ 0) (treeOff : ℕ)
    (htree : treeOff + fusionTreeSpace B n ≤ S_tot)
    (qNode : ∀ k, k ≤ B → Fin (2 ^ w) → ℕ → (Option (Fin k) × Option (Fin k)) × (ℕ → ℕ → ℕ))
    (readKey : Fin n → ProbeTree S_tot w ℕ) (q : ℕ) :
    (ℓ : ℕ) → (hℓ : ℓ ≤ fusionTreeHeight B n) → Fin (fusionLevelNodes B n ℓ) →
      ProbeTree S_tot w ℕ
  | 0, hℓ, j =>
      let cell : Fin S_tot := ⟨treeOff + (fusionLevelOff B n 0 hℓ + j.val), by
        have := fusionLevelOff_add_lt hn0 hℓ j.isLt; omega⟩
      let k := fusionKNode B n 0 j.val
      let repIdx : Fin k → Fin n := fun r =>
        ⟨j.val * B ^ 1 + r.val * B ^ 0, fusionRep_lt hB j.isLt r.isLt⟩
      (ProbeTree.read cell) >>= fun wd =>
      let res := qNode k (min_le_left _ _) wd q
      (readOptKey readKey (res.1.1.map repIdx)) >>= fun v1 =>
      (readOptKey readKey (res.1.2.map repIdx)) >>= fun v2 =>
      let t := res.2 v1 v2
      if t = 0 then pure (j.val * B) else pure (j.val * B + t)
  | ℓ' + 1, hℓ, j =>
      let cell : Fin S_tot := ⟨treeOff + (fusionLevelOff B n (ℓ' + 1) hℓ + j.val), by
        have := fusionLevelOff_add_lt hn0 hℓ j.isLt; omega⟩
      let k := fusionKNode B n (ℓ' + 1) j.val
      let repIdx : Fin k → Fin n := fun r =>
        ⟨j.val * B ^ (ℓ' + 2) + r.val * B ^ (ℓ' + 1), fusionRep_lt hB j.isLt r.isLt⟩
      (ProbeTree.read cell) >>= fun wd =>
      let res := qNode k (min_le_left _ _) wd q
      (readOptKey readKey (res.1.1.map repIdx)) >>= fun v1 =>
      (readOptKey readKey (res.1.2.map repIdx)) >>= fun v2 =>
      let t := res.2 v1 v2
      if t = 0 then pure (j.val * B ^ (ℓ' + 2))
      else if htk : t - 1 < k then
        let j'Val := j.val * B + (t - 1)
        have hj' : j'Val < fusionLevelNodes B n ℓ' := by
          have hlt_rep : j.val * B ^ (ℓ' + 2) + (t - 1) * B ^ (ℓ' + 1) < n :=
            fusionRep_lt hB j.isLt htk
          have heq_mul : j'Val * B ^ (ℓ' + 1) = j.val * B ^ (ℓ' + 2) + (t - 1) * B ^ (ℓ' + 1) := by
            dsimp only [j'Val]; rw [pow_succ' B (ℓ' + 1)]; ring
          have hpow_pos : 0 < B ^ (ℓ' + 1) := Nat.pow_pos (by omega)
          have hlt' : j'Val * B ^ (ℓ' + 1) < n := heq_mul.symm ▸ hlt_rep
          have hle : (j'Val + 1) * B ^ (ℓ' + 1) ≤ n + B ^ (ℓ' + 1) - 1 := by
            have : (j'Val + 1) * B ^ (ℓ' + 1) = j'Val * B ^ (ℓ' + 1) + B ^ (ℓ' + 1) := by ring
            omega
          have hge : j'Val + 1 ≤ fusionLevelNodes B n ℓ' :=
            (Nat.le_div_iff_mul_le hpow_pos).mpr hle
          omega
        fusionDescend hB hn0 treeOff htree qNode readKey q ℓ' (by omega) ⟨j'Val, hj'⟩
      else pure (j.val * B ^ (ℓ' + 2))

private theorem isReadOnly_fusionDescend {S_tot n w B : ℕ} (hB : 2 ≤ B) (hn0 : n ≠ 0)
    (treeOff : ℕ) (htree : treeOff + fusionTreeSpace B n ≤ S_tot)
    (qNode : ∀ k, k ≤ B → Fin (2 ^ w) → ℕ → (Option (Fin k) × Option (Fin k)) × (ℕ → ℕ → ℕ))
    {readKey : Fin n → ProbeTree S_tot w ℕ} (hro : ∀ i, IsReadOnly (readKey i)) (q : ℕ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ fusionTreeHeight B n) (j : Fin (fusionLevelNodes B n ℓ)),
      IsReadOnly (fusionDescend hB hn0 treeOff htree qNode readKey q ℓ hℓ j)
  | 0, hℓ, j => by
      simp only [fusionDescend]
      refine isReadOnly_bind (isReadOnly_read _) fun wd =>
        isReadOnly_bind (isReadOnly_readOptKey hro _) fun v1 =>
        isReadOnly_bind (isReadOnly_readOptKey hro _) fun v2 => ?_
      split_ifs <;> exact isReadOnly_pure _
  | ℓ' + 1, hℓ, j => by
      simp only [fusionDescend]
      refine isReadOnly_bind (isReadOnly_read _) fun wd =>
        isReadOnly_bind (isReadOnly_readOptKey hro _) fun v1 =>
        isReadOnly_bind (isReadOnly_readOptKey hro _) fun v2 => ?_
      split_ifs
      · exact isReadOnly_pure _
      · exact isReadOnly_fusionDescend hB hn0 treeOff htree qNode hro q ℓ' (by omega) _
      · exact isReadOnly_pure _

private theorem fusionDescend_probes {S_tot n w B c_k : ℕ} (hB : 2 ≤ B) (hn0 : n ≠ 0)
    (treeOff : ℕ) (htree : treeOff + fusionTreeSpace B n ≤ S_tot)
    (qNode : ∀ k, k ≤ B → Fin (2 ^ w) → ℕ → (Option (Fin k) × Option (Fin k)) × (ℕ → ℕ → ℕ))
    (totMem : Mem S_tot w) {readKey : Fin n → ProbeTree S_tot w ℕ}
    (hro : ∀ i, IsReadOnly (readKey i)) (hpr : ∀ i, (readKey i).probes totMem ≤ c_k) (q : ℕ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ fusionTreeHeight B n) (j : Fin (fusionLevelNodes B n ℓ)),
      (fusionDescend hB hn0 treeOff htree qNode readKey q ℓ hℓ j).probes totMem ≤
        (1 + 2 * c_k) * (ℓ + 1)
  | 0, hℓ, j => by
      let cell : Fin S_tot := ⟨treeOff + (fusionLevelOff B n 0 hℓ + j.val), by
        have := fusionLevelOff_add_lt hn0 hℓ j.isLt; omega⟩
      let k := fusionKNode B n 0 j.val
      let repIdx : Fin k → Fin n := fun r =>
        ⟨j.val * B ^ 1 + r.val * B ^ 0, fusionRep_lt hB j.isLt r.isLt⟩
      simp only [fusionDescend]
      rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read,
        probes_bind_of_readOnly (isReadOnly_readOptKey hro _),
        probes_bind_of_readOnly (isReadOnly_readOptKey hro _)]
      have hp1 := readOptKey_probes totMem hpr
        ((qNode k (min_le_left _ _) ((ProbeTree.read cell).eval totMem) q).1.1.map repIdx)
      have hp2 := readOptKey_probes totMem hpr
        ((qNode k (min_le_left _ _) ((ProbeTree.read cell).eval totMem) q).1.2.map repIdx)
      have hp3 : ∀ t : ℕ,
          (if t = 0 then (pure (j.val * B) : ProbeTree S_tot w ℕ)
            else pure (j.val * B + t)).probes totMem = 0 := fun t => by split_ifs <;> simp
      rw [hp3]
      calc 1 + (_ + (_ + 0))
          ≤ 1 + (c_k + (c_k + 0)) :=
            Nat.add_le_add_left (Nat.add_le_add hp1 (Nat.add_le_add_right hp2 0)) 1
        _ = (1 + 2 * c_k) * (0 + 1) := by ring
  | ℓ' + 1, hℓ, j => by
      let cell : Fin S_tot := ⟨treeOff + (fusionLevelOff B n (ℓ' + 1) hℓ + j.val), by
        have := fusionLevelOff_add_lt hn0 hℓ j.isLt; omega⟩
      let k := fusionKNode B n (ℓ' + 1) j.val
      let repIdx : Fin k → Fin n := fun r =>
        ⟨j.val * B ^ (ℓ' + 2) + r.val * B ^ (ℓ' + 1), fusionRep_lt hB j.isLt r.isLt⟩
      simp only [fusionDescend]
      rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read,
        probes_bind_of_readOnly (isReadOnly_readOptKey hro _),
        probes_bind_of_readOnly (isReadOnly_readOptKey hro _)]
      have hp1 := readOptKey_probes totMem hpr
        ((qNode k (min_le_left _ _) ((ProbeTree.read cell).eval totMem) q).1.1.map repIdx)
      have hp2 := readOptKey_probes totMem hpr
        ((qNode k (min_le_left _ _) ((ProbeTree.read cell).eval totMem) q).1.2.map repIdx)
      have hp3 : ∀ t : ℕ,
          (if t = 0 then (pure (j.val * B ^ (ℓ' + 2)) : ProbeTree S_tot w ℕ)
          else if htk : t - 1 < k then
            fusionDescend hB hn0 treeOff htree qNode readKey q ℓ' (by omega)
              ⟨j.val * B + (t - 1), by
                have hlt_rep : j.val * B ^ (ℓ' + 2) + (t - 1) * B ^ (ℓ' + 1) < n :=
                  fusionRep_lt hB j.isLt htk
                have heq_mul : (j.val * B + (t - 1)) * B ^ (ℓ' + 1) =
                    j.val * B ^ (ℓ' + 2) + (t - 1) * B ^ (ℓ' + 1) := by
                  rw [pow_succ' B (ℓ' + 1)]; ring
                have hpow_pos : 0 < B ^ (ℓ' + 1) := Nat.pow_pos (by omega)
                have hlt' : (j.val * B + (t - 1)) * B ^ (ℓ' + 1) < n := heq_mul.symm ▸ hlt_rep
                have hle : (j.val * B + (t - 1) + 1) * B ^ (ℓ' + 1) ≤ n + B ^ (ℓ' + 1) - 1 := by
                  have : (j.val * B + (t - 1) + 1) * B ^ (ℓ' + 1) =
                      (j.val * B + (t - 1)) * B ^ (ℓ' + 1) + B ^ (ℓ' + 1) := by ring
                  omega
                have hge : j.val * B + (t - 1) + 1 ≤ fusionLevelNodes B n ℓ' :=
                  (Nat.le_div_iff_mul_le hpow_pos).mpr hle
                omega⟩
          else pure (j.val * B ^ (ℓ' + 2))).probes totMem ≤ (1 + 2 * c_k) * (ℓ' + 1) := by
        intro t
        split_ifs
        · simp
        · exact fusionDescend_probes hB hn0 treeOff htree qNode totMem hro hpr q ℓ' (by omega) _
        · simp
      calc 1 + (_ + (_ + _))
          ≤ 1 + (c_k + (c_k + (1 + 2 * c_k) * (ℓ' + 1))) :=
            Nat.add_le_add_left (Nat.add_le_add hp1 (Nat.add_le_add hp2 (hp3 _))) 1
        _ = (1 + 2 * c_k) * (ℓ' + 1 + 1) := by ring

private theorem fusionDescend_eval {S_tot n w B : ℕ} (hB : 2 ≤ B) (hn0 : n ≠ 0) (treeOff : ℕ)
    (htree : treeOff + fusionTreeSpace B n ≤ S_tot)
    (qNode : ∀ k, k ≤ B → Fin (2 ^ w) → ℕ → (Option (Fin k) × Option (Fin k)) × (ℕ → ℕ → ℕ))
    {keys : Fin n → ℕ} (hsorted : StrictMono keys) (totMem : Mem S_tot w)
    {readKey : Fin n → ProbeTree S_tot w ℕ} (hro : ∀ i, IsReadOnly (readKey i))
    (hev : ∀ i, (readKey i).eval totMem = keys i)
    (hnode : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ fusionTreeHeight B n) (j : Fin (fusionLevelNodes B n ℓ))
      (q : ℕ), q < 2 ^ w →
      let k := fusionKNode B n ℓ j.val
      let repKeys : Fin k → ℕ := fun r =>
        keys ⟨j.val * B ^ (ℓ + 1) + r.val * B ^ ℓ, fusionRep_lt hB j.isLt r.isLt⟩
      let wd := totMem ⟨treeOff + (fusionLevelOff B n ℓ hℓ + j.val), by
        have := fusionLevelOff_add_lt hn0 hℓ j.isLt; omega⟩
      let res := qNode k (min_le_left _ _) wd q
      let v1 := match res.1.1 with | none => 0 | some r => repKeys r
      let v2 := match res.1.2 with | none => 0 | some r => repKeys r
      res.2 v1 v2 = upperRank repKeys q)
    {q : ℕ} (hq : q < 2 ^ w) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ fusionTreeHeight B n) (j : Fin (fusionLevelNodes B n ℓ)),
      (∀ i : Fin n, i.val < j.val * B ^ (ℓ + 1) → keys i ≤ q) →
      (∀ i : Fin n, (j.val + 1) * B ^ (ℓ + 1) ≤ i.val → q < keys i) →
      (fusionDescend hB hn0 treeOff htree qNode readKey q ℓ hℓ j).eval totMem = upperRank keys q
  | 0, hℓ, j, hlo, hhi => by
      simp only [fusionDescend]
      rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read,
        ProbeTree.eval_bind, (isReadOnly_readOptKey hro _).nextMem_eq,
        ProbeTree.eval_bind, (isReadOnly_readOptKey hro _).nextMem_eq]
      let k := fusionKNode B n 0 j.val
      let repIdx : Fin k → Fin n := fun r =>
        ⟨j.val * B ^ 1 + r.val * B ^ 0, fusionRep_lt hB j.isLt r.isLt⟩
      let repKeys : Fin k → ℕ := fun r => keys (repIdx r)
      have hrep_sorted : StrictMono repKeys := by
        intro r₁ r₂ hlt
        apply hsorted
        refine Fin.lt_def.mpr ?_
        have hr : r₁.val < r₂.val := Fin.lt_def.mp hlt
        dsimp only [repIdx]; simp only [pow_zero, mul_one]; omega
      have hv_eval : ∀ o : Option (Fin k),
          (readOptKey readKey (o.map repIdx)).eval totMem =
            match o with | none => 0 | some r => repKeys r := by
        intro o; cases o with | none => rfl | some r => exact hev (repIdx r)
      rw [hv_eval, hv_eval]
      have ht_eq := hnode 0 hℓ j q hq
      dsimp only at ht_eq ⊢
      rw [ht_eq]
      set t := upperRank repKeys q
      have ht_le : t ≤ k := upperRank_le repKeys q
      have hcov := fusionRep_cover hB j.isLt
      simp only [Nat.zero_add, pow_zero, pow_one, mul_one] at hcov ⊢
      split_ifs with ht0
      · rw [ProbeTree.eval_pure]
        have hj_le : j.val * B ≤ n := by
          have := fusionNode_mul_lt hB j.isLt; simp only [Nat.zero_add, pow_one] at this; omega
        refine (upperRank_eq_of_partition q (j.val * B) hj_le (by simpa using hlo) ?_).symm
        intro i hi
        have h0_lt : 0 < k := fusionKNode_pos hB j.isLt
        have hgt0 : q < repKeys ⟨0, h0_lt⟩ := by
          by_contra hle0
          have hmem : (⟨0, h0_lt⟩ : Fin k) ∈ univ.filter (fun r => repKeys r ≤ q) :=
            mem_filter.mpr ⟨mem_univ _, not_lt.mp hle0⟩
          have hpos : 0 < t := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        have hidx_le : repIdx ⟨0, h0_lt⟩ ≤ i :=
          Fin.le_def.mpr (by dsimp only [repIdx]; simp only [pow_one, pow_zero]; omega)
        exact lt_of_lt_of_le hgt0 (hsorted.monotone hidx_le)
      · rw [ProbeTree.eval_pure]
        have ht_le_n : j.val * B + t ≤ n := by
          have := fusionRep_lt hB j.isLt (by omega : t - 1 < k)
          simp only [Nat.zero_add, pow_zero, pow_one, mul_one] at this
          omega
        refine (upperRank_eq_of_partition q (j.val * B + t) ht_le_n ?_ ?_).symm
        · intro i hi
          have hr_lt : t - 1 < k := by omega
          have hle_last : repKeys ⟨t - 1, hr_lt⟩ ≤ q :=
            (upperRank_iff_le hrep_sorted q ⟨t - 1, hr_lt⟩).mp (by dsimp only; omega)
          have hi_le : i ≤ repIdx ⟨t - 1, hr_lt⟩ :=
            Fin.le_def.mpr (by dsimp only [repIdx]; simp only [pow_one, pow_zero, mul_one]; omega)
          exact (hsorted.monotone hi_le).trans hle_last
        · intro i hi
          by_cases htk : t < k
          · have hgt_next : q < repKeys ⟨t, htk⟩ := by
              by_contra hle
              have := (upperRank_iff_le hrep_sorted q ⟨t, htk⟩).mpr (not_lt.mp hle)
              dsimp only at this
              omega
            have hidx_le : repIdx ⟨t, htk⟩ ≤ i :=
              Fin.le_def.mpr (by dsimp only [repIdx]; simp only [pow_one, pow_zero, mul_one]; omega)
            exact lt_of_lt_of_le hgt_next (hsorted.monotone hidx_le)
          · have ht_eq_k : t = k := by omega
            have hi_ge : (j.val + 1) * B ≤ i.val := by
              have := i.isLt
              have hmin : min n ((j.val + 1) * B) ≤ j.val * B + t := by
                simpa only [ht_eq_k, k] using hcov
              rcases le_total n ((j.val + 1) * B) with hle | hle
              · rw [min_eq_left hle] at hmin; omega
              · rw [min_eq_right hle] at hmin; omega
            exact hhi i (by simpa using hi_ge)
  | ℓ' + 1, hℓ, j, hlo, hhi => by
      simp only [fusionDescend]
      rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read,
        ProbeTree.eval_bind, (isReadOnly_readOptKey hro _).nextMem_eq,
        ProbeTree.eval_bind, (isReadOnly_readOptKey hro _).nextMem_eq]
      let k := fusionKNode B n (ℓ' + 1) j.val
      let repIdx : Fin k → Fin n := fun r =>
        ⟨j.val * B ^ (ℓ' + 2) + r.val * B ^ (ℓ' + 1), fusionRep_lt hB j.isLt r.isLt⟩
      let repKeys : Fin k → ℕ := fun r => keys (repIdx r)
      have hrep_sorted : StrictMono repKeys := by
        intro r₁ r₂ hlt
        apply hsorted
        refine Fin.lt_def.mpr ?_
        have hpow : 0 < B ^ (ℓ' + 1) := Nat.pow_pos (by omega)
        have hmul : r₁.val * B ^ (ℓ' + 1) < r₂.val * B ^ (ℓ' + 1) :=
          Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hlt) hpow
        dsimp only [repIdx]; omega
      have hv_eval : ∀ o : Option (Fin k),
          (readOptKey readKey (o.map repIdx)).eval totMem =
            match o with | none => 0 | some r => repKeys r := by
        intro o; cases o with | none => rfl | some r => exact hev (repIdx r)
      rw [hv_eval, hv_eval]
      have ht_eq := hnode (ℓ' + 1) hℓ j q hq
      dsimp only at ht_eq ⊢
      change _ = upperRank repKeys q at ht_eq
      split_ifs with ht0 htk
      · rw [ProbeTree.eval_pure]
        have ht0' : upperRank repKeys q = 0 := by rw [← ht_eq]; exact ht0
        have hj_le : j.val * B ^ (ℓ' + 2) ≤ n := (fusionNode_mul_lt hB j.isLt).le
        refine (upperRank_eq_of_partition q (j.val * B ^ (ℓ' + 2)) hj_le hlo ?_).symm
        intro i hi
        have h0_lt : 0 < k := fusionKNode_pos hB j.isLt
        have hgt0 : q < repKeys ⟨0, h0_lt⟩ := by
          by_contra hle0
          have hmem : (⟨0, h0_lt⟩ : Fin k) ∈ univ.filter (fun r => repKeys r ≤ q) :=
            mem_filter.mpr ⟨mem_univ _, not_lt.mp hle0⟩
          have hpos : 0 < upperRank repKeys q := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        have hidx_le : repIdx ⟨0, h0_lt⟩ ≤ i := Fin.le_def.mpr (by dsimp only [repIdx]; omega)
        exact lt_of_lt_of_le hgt0 (hsorted.monotone hidx_le)
      · refine fusionDescend_eval hB hn0 treeOff htree qNode hsorted totMem hro hev hnode hq
          ℓ' (by omega) _ ?_ ?_
        · intro i hi
          dsimp only at hi
          rw [ht_eq] at hi ht0 htk
          have hle_last : repKeys ⟨upperRank repKeys q - 1, htk⟩ ≤ q :=
            (upperRank_iff_le hrep_sorted q ⟨upperRank repKeys q - 1, htk⟩).mp
              (by dsimp only; omega)
          have hi_le : i ≤ repIdx ⟨upperRank repKeys q - 1, htk⟩ := by
            refine Fin.le_def.mpr ?_
            dsimp only [repIdx]
            have heq_mul : (j.val * B + (upperRank repKeys q - 1)) * B ^ (ℓ' + 1) =
                j.val * B ^ (ℓ' + 2) + (upperRank repKeys q - 1) * B ^ (ℓ' + 1) := by
              rw [pow_succ' B (ℓ' + 1)]; ring
            omega
          exact (hsorted.monotone hi_le).trans hle_last
        · intro i hi
          dsimp only at hi
          rw [ht_eq] at hi ht0 htk
          set t := upperRank repKeys q
          have ht_le : t ≤ k := upperRank_le repKeys q
          have heq_next : (j.val * B + (t - 1) + 1) * B ^ (ℓ' + 1) =
              j.val * B ^ (ℓ' + 2) + t * B ^ (ℓ' + 1) := by
            have ht1 : t - 1 + 1 = t := by omega
            rw [add_assoc, ht1, pow_succ' B (ℓ' + 1)]; ring
          have hi' : j.val * B ^ (ℓ' + 2) + t * B ^ (ℓ' + 1) ≤ i.val := by omega
          by_cases ht_lt : t < k
          · have hgt_next : q < repKeys ⟨t, ht_lt⟩ := by
              by_contra hle
              have := (upperRank_iff_le hrep_sorted q ⟨t, ht_lt⟩).mpr (not_lt.mp hle)
              dsimp only at this
              omega
            have hidx_le : repIdx ⟨t, ht_lt⟩ ≤ i :=
              Fin.le_def.mpr (by dsimp only [repIdx]; exact hi')
            exact lt_of_lt_of_le hgt_next (hsorted.monotone hidx_le)
          · have ht_eq_k : t = k := by omega
            have hcov := fusionRep_cover hB j.isLt
            have hi_ge : (j.val + 1) * B ^ (ℓ' + 2) ≤ i.val := by
              have := i.isLt
              have hmin : min n ((j.val + 1) * B ^ (ℓ' + 2)) ≤
                  j.val * B ^ (ℓ' + 2) + t * B ^ (ℓ' + 1) := by
                simpa only [ht_eq_k, k] using hcov
              rcases le_total n ((j.val + 1) * B ^ (ℓ' + 2)) with hle | hle
              · rw [min_eq_left hle] at hmin; omega
              · rw [min_eq_right hle] at hmin; omega
            exact hhi i hi_ge
      · exfalso
        rw [ht_eq] at ht0 htk
        have ht_le : upperRank repKeys q ≤ k := upperRank_le repKeys q
        omega

/-- Uniform pointer-free `B`-ary Fusion Predecessor Tree scheme (`O(n / B + 1)` words): produces
a SINGLE key-independent query function `qTree` operating directly inside any ambient memory
`totMem : Mem S_tot w` where the tree memory sits at `[treeOff, treeOff + fusionTreeSpace B n)`
and `readKey` reads keys indirectly from `totMem`. -/
theorem fusionPredTree_scheme {w B : ℕ} (hB : 2 ≤ B)
    (hfit : Fintype.card (FusionNodePayload w B) ≤ 2 ^ w) :
    ∃ qTree : ∀ {S_tot n : ℕ} (treeOff : ℕ),
        treeOff + fusionTreeSpace B n ≤ S_tot →
        (Fin n → ProbeTree S_tot w ℕ) → ℕ → ProbeTree S_tot w ℕ,
      (∀ {S_tot n} treeOff htree (readKey : Fin n → ProbeTree S_tot w ℕ) q,
        (∀ i, IsReadOnly (readKey i)) → IsReadOnly (qTree treeOff htree readKey q)) ∧
      (∀ {S_tot n c_k} treeOff htree (totMem : Mem S_tot w)
          (readKey : Fin n → ProbeTree S_tot w ℕ) q,
        (∀ i, IsReadOnly (readKey i)) →
        (∀ i, (readKey i).probes totMem ≤ c_k) →
        (qTree treeOff htree readKey q).probes totMem ≤
          (1 + 2 * c_k) * (Nat.log B (n + 1) + 1)) ∧
      (∀ {n} {keys : Fin n → ℕ}, StrictMono keys → (∀ i, keys i < 2 ^ w) →
        ∃ mem_tree : Mem (fusionTreeSpace B n) w,
          ∀ {S_tot} treeOff htree (totMem : Mem S_tot w)
            (readKey : Fin n → ProbeTree S_tot w ℕ),
            (∀ i, IsReadOnly (readKey i)) →
            (∀ i, (readKey i).eval totMem = keys i) →
            (∀ i : Fin (fusionTreeSpace B n), totMem ⟨treeOff + i.val, by omega⟩ = mem_tree i) →
            ∀ q < 2 ^ w, (qTree treeOff htree readKey q).eval totMem = upperRank keys q) := by
  classical
  -- Choose ONE uniform 1-word fusion node decoder `qNode k hk` for every `k ≤ B`
  let qNode : ∀ k, k ≤ B → Fin (2 ^ w) → ℕ →
      (Option (Fin k) × Option (Fin k)) × (ℕ → ℕ → ℕ) :=
    fun k hk => Classical.choose (fusionNode_scheme hk hfit)
  have hqNode : ∀ k (hk : k ≤ B) {keys : Fin k → ℕ}, StrictMono keys → (∀ i, keys i < 2 ^ w) →
      ∃ nodeWord : Fin (2 ^ w), ∀ q < 2 ^ w,
        let res := qNode k hk nodeWord q
        let v1 := match res.1.1 with | none => 0 | some i => keys i
        let v2 := match res.1.2 with | none => 0 | some i => keys i
        res.2 v1 v2 = upperRank keys q :=
    fun k hk => Classical.choose_spec (fusionNode_scheme hk hfit)
  have htop_pos : ∀ {n : ℕ}, n ≠ 0 → 0 < fusionLevelNodes B n (fusionTreeHeight B n) := by
    intro n hn0
    have hlt : n - 1 < B ^ (fusionTreeHeight B n + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < B) (n - 1)
    have hpow : 0 < B ^ (fusionTreeHeight B n + 1) := Nat.pow_pos (by omega)
    exact (Nat.le_div_iff_mul_le hpow).mpr (by omega)
  let qTree : ∀ {S_tot n : ℕ} (treeOff : ℕ), treeOff + fusionTreeSpace B n ≤ S_tot →
      (Fin n → ProbeTree S_tot w ℕ) → ℕ → ProbeTree S_tot w ℕ :=
    fun {S_tot n} treeOff htree readKey q =>
      if hn0 : n = 0 then pure 0
      else fusionDescend hB hn0 treeOff htree qNode readKey q (fusionTreeHeight B n) le_rfl
        ⟨0, htop_pos hn0⟩
  refine ⟨qTree, ?_, ?_, ?_⟩
  · intro S_tot n treeOff htree readKey q hro
    dsimp only [qTree]
    split_ifs with hn0
    · exact isReadOnly_pure 0
    · exact isReadOnly_fusionDescend hB hn0 treeOff htree qNode hro q _ le_rfl _
  · intro S_tot n c_k treeOff htree totMem readKey q hro hpr
    dsimp only [qTree]
    split_ifs with hn0
    · simp
    · have hH_le : fusionTreeHeight B n ≤ Nat.log B (n + 1) := Nat.log_mono_right (by omega)
      exact (fusionDescend_probes hB hn0 treeOff htree qNode totMem hro hpr q _ le_rfl _).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hH_le 1))
  · intro n keys hsorted hbound
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ => ⟨0, Nat.two_pow_pos w⟩, fun treeOff htree totMem readKey _ _ _ q _ => ?_⟩
      simp [qTree, upperRank]
    · set H := fusionTreeHeight B n
      have hsp_eq : fusionTreeSpace B n = ∑ ℓ : Fin (H + 1), fusionLevelNodes B n ℓ.val := by
        simp [fusionTreeSpace, hn0, H]
      let sz : Fin (H + 1) → ℕ := fun ℓ => fusionLevelNodes B n ℓ.val
      have hnode_ex : ∀ (ℓ : Fin (H + 1)) (j : Fin (sz ℓ)),
          ∃ nodeWord : Fin (2 ^ w), ∀ q < 2 ^ w,
            let k := fusionKNode B n ℓ.val j.val
            let repKeys : Fin k → ℕ := fun r =>
              keys ⟨j.val * B ^ (ℓ.val + 1) + r.val * B ^ ℓ.val, fusionRep_lt hB j.isLt r.isLt⟩
            let res := qNode k (min_le_left _ _) nodeWord q
            let v1 := match res.1.1 with | none => 0 | some r => repKeys r
            let v2 := match res.1.2 with | none => 0 | some r => repKeys r
            res.2 v1 v2 = upperRank repKeys q := by
        intro ℓ j
        refine hqNode (fusionKNode B n ℓ.val j.val) (min_le_left _ _) ?_ (fun _ => hbound _)
        intro r₁ r₂ hlt
        apply hsorted
        refine Fin.lt_def.mpr ?_
        have hpow : 0 < B ^ ℓ.val := Nat.pow_pos (by omega)
        have hmul : r₁.val * B ^ ℓ.val < r₂.val * B ^ ℓ.val :=
          Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hlt) hpow
        dsimp only; omega
      choose nodeWord hnodeSpec using hnode_ex
      let rawMem : Mem (∑ ℓ : Fin (H + 1), sz ℓ) w := concatBlocks sz nodeWord
      let mem_tree : Mem (fusionTreeSpace B n) w := fun i =>
        rawMem ⟨i.val, hsp_eq ▸ i.isLt⟩
      refine ⟨mem_tree, fun {S_tot} treeOff htree totMem readKey hro hev hagree q hq => ?_⟩
      dsimp only [qTree]
      simp only [hn0, ↓reduceDIte]
      have hnode_tot : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ H) (j : Fin (fusionLevelNodes B n ℓ)) (q : ℕ),
          q < 2 ^ w →
          let k := fusionKNode B n ℓ j.val
          let repKeys : Fin k → ℕ := fun r =>
            keys ⟨j.val * B ^ (ℓ + 1) + r.val * B ^ ℓ, fusionRep_lt hB j.isLt r.isLt⟩
          let wd := totMem ⟨treeOff + (fusionLevelOff B n ℓ hℓ + j.val), by
            have := fusionLevelOff_add_lt hn0 hℓ j.isLt; omega⟩
          let res := qNode k (min_le_left _ _) wd q
          let v1 := match res.1.1 with | none => 0 | some r => repKeys r
          let v2 := match res.1.2 with | none => 0 | some r => repKeys r
          res.2 v1 v2 = upperRank repKeys q := by
        intro ℓ hℓ j q' hq'
        let ℓFin : Fin (H + 1) := ⟨ℓ, by omega⟩
        have hwd : totMem ⟨treeOff + (fusionLevelOff B n ℓ hℓ + j.val), by
            have := fusionLevelOff_add_lt hn0 hℓ j.isLt; omega⟩ = nodeWord ℓFin j := by
          have h1 := hagree ⟨fusionLevelOff B n ℓ hℓ + j.val, fusionLevelOff_add_lt hn0 hℓ j.isLt⟩
          have h2 : mem_tree ⟨fusionLevelOff B n ℓ hℓ + j.val,
              fusionLevelOff_add_lt hn0 hℓ j.isLt⟩ = nodeWord ℓFin j := by
            dsimp only [mem_tree, rawMem, fusionLevelOff]
            exact concatBlocks_apply sz nodeWord ℓFin j
          exact h1.trans h2
        simpa only [hwd] using hnodeSpec ℓFin j q' hq'
      have hn_le_top : n ≤ B ^ (H + 1) := by
        have hlt : n - 1 < B ^ (H + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < B) (n - 1)
        omega
      exact fusionDescend_eval hB hn0 treeOff htree qNode hsorted totMem hro hev hnode_tot hq
        H le_rfl ⟨0, htop_pos hn0⟩
        (fun i hi => by simp at hi)
        (fun i hi => by have := i.isLt; simp only [zero_add, one_mul] at hi; omega)

/-- Pointer-free `B`-ary Fusion Predecessor Tree (`O(n / B + 1)` words, corollary of
`fusionPredTree_scheme`). -/
theorem fusionPredTree_exists {n S_ref w B c_k : ℕ} (hB : 2 ≤ B)
    (hfit : Fintype.card (FusionNodePayload w B) ≤ 2 ^ w)
    {keys : Fin n → ℕ} (hsorted : StrictMono keys) (hbound : ∀ i, keys i < 2 ^ w)
    (mem_ref : Mem S_ref w) (readKey : Fin n → ProbeTree S_ref w ℕ)
    (hro : ∀ i, IsReadOnly (readKey i))
    (hpr : ∀ i, (readKey i).probes mem_ref ≤ c_k)
    (hev : ∀ i, (readKey i).eval mem_ref = keys i) :
    ∃ (mem_tree : Mem (fusionTreeSpace B n) w)
      (qTree : ℕ → ProbeTree (S_ref + fusionTreeSpace B n) w ℕ),
      (∀ q, IsReadOnly (qTree q)) ∧
      (∀ q, (qTree q).probes (concatMem mem_ref mem_tree) ≤
        (1 + 2 * c_k) * (Nat.log B (n + 1) + 1)) ∧
      (∀ q < 2 ^ w, (qTree q).eval (concatMem mem_ref mem_tree) = upperRank keys q) := by
  obtain ⟨qTree, hro', hpr', hex⟩ := fusionPredTree_scheme hB hfit
  obtain ⟨mem_tree, hev'⟩ := hex hsorted hbound
  let readKeyTot : Fin n → ProbeTree (S_ref + fusionTreeSpace B n) w ℕ :=
    fun i => shiftTree 0 (by omega : 0 + S_ref ≤ S_ref + fusionTreeSpace B n) (readKey i)
  have hro_tot : ∀ i, IsReadOnly (readKeyTot i) := fun i => isReadOnly_shiftTree 0 _ (hro i)
  have hspec_tot : ∀ i, (readKeyTot i).eval (concatMem mem_ref mem_tree) = keys i ∧
      (readKeyTot i).probes (concatMem mem_ref mem_tree) ≤ c_k := by
    intro i
    have hs := shiftTree_eval_and_probes 0 (by omega) (hro i) mem_ref (concatMem mem_ref mem_tree)
      (fun x => concatMem_left mem_ref mem_tree x)
    exact ⟨hs.1.trans (hev i), hs.2.trans_le (hpr i)⟩
  refine ⟨mem_tree, qTree S_ref le_rfl readKeyTot,
    fun q => hro' S_ref le_rfl readKeyTot q hro_tot,
    fun q => hpr' S_ref le_rfl (concatMem mem_ref mem_tree) readKeyTot q hro_tot
      (fun i => (hspec_tot i).2),
    fun q hq => hev' S_ref le_rfl (concatMem mem_ref mem_tree) readKeyTot hro_tot
      (fun i => (hspec_tot i).1) (fun i => concatMem_right mem_ref mem_tree i) q hq⟩

end Papers.arxiv_2601_09489

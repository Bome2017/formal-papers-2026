module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.Combinatorics
public import Papers.arxiv_2605_08588.WordRAM.Callee
public import CslibFrontier.Algorithms.WordRAM.MergeSort
public import CslibFrontier.Computability.WordRAM.Signed.Encoding

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Graph Encoding, Signed-Weight Shifting, and Sorted Weight Grouping

Provides the deterministic `O(n log n) ≤ O(n^2)` Word-RAM preprocessing pipeline for
*Node-Weighted Triangles: Faster and Simpler* (`arXiv:2605.08588`):

1. **Canonical Word-RAM Graph Encoding (`encodeNWT`)**: flat list encoding
   `n :: [Signed.encode (wt 0), …, Signed.encode (wt (n - 1))] ++ [adj(0, 0), …, adj(n - 1, n - 1)]`
   of an `n`-vertex `SimpleGraph (Fin n)` with integer weights `wt : Fin n → ℤ`.
2. **Signed-to-Unsigned Shifting (`shiftWeightsCode`)**: `O(n)` Word-RAM routine scanning
   `Signed.encode (wt v)`, computing `B = max_v |wt v|`, and writing nonnegative shifted weights
   `wt'(v) = (wt v + B).toNat ∈ [0, 2B]`, preserving strict `<` order and mapping zero-sum
   triangles to target-`3B` triangles.
3. **Deterministic Sorting & Grouping (`sortAndGroupCode`)**: invokes the certified
   `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm` routine (`O(n log n)`) followed by a
   single `O(n)` linear scan to partition `Fin n` into strictly increasing distinct weights
   `uniqW[0..d)` with positive frequencies `freq[0..d)` and contiguous slices in `perm[0..n)`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM

/-! ### 1. Canonical Word-RAM Encoding of a Node-Weighted Graph -/

/-- Flat Word-RAM input encoding of an `n`-vertex simple graph `G` with signed integer node
weights `wt : Fin n → ℤ`:
* `mem[0]` = `1 + n + n * n` (length header placed by `State.init`),
* `mem[1]` = `n`,
* `mem[2 + v]` = `Signed.encode (wt v)` for `v < n`,
* `mem[2 + n + u * n + v]` = `if G.Adj u v then 1 else 0` for `u, v < n`. -/
@[expose] noncomputable def encodeNWT (n : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) :
    List ℕ :=
  let _ := Classical.decRel G.Adj
  n :: ((List.finRange n).map (fun v => Signed.encode (wt v)) ++
    (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => if G.Adj u v then 1 else 0)

theorem encodeNWT_length (n : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) :
    (encodeNWT n G wt).length = 1 + n + n * n := by
  classical
  have hflat : ∀ (L : List (Fin n)),
      (L.flatMap fun u => (List.finRange n).map fun v =>
        if G.Adj u v then (1 : ℕ) else 0).length = L.length * n := by
    intro L
    induction L with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        List.length_cons, ih]
      ring
  simp only [encodeNWT, List.length_cons, List.length_append, List.length_map,
    List.length_finRange, hflat]
  omega

private theorem getElem_flatMap_finRange {n : ℕ} (f : Fin n → Fin n → ℕ)
    (u v : Fin n) :
    ((List.finRange n).flatMap fun a =>
        (List.finRange n).map fun b => f a b)[u.val * n + v.val]? =
      some (f u v) := by
  have hgen : ∀ (L : List (Fin n)) (i : ℕ) (hi : i < L.length) (v : Fin n),
      (L.flatMap fun a => (List.finRange n).map fun b => f a b)[i * n + v.val]? =
        some (f L[i] v) := by
    intro L
    induction L with
    | nil => intro i hi; simp at hi
    | cons a as ih =>
      intro i hi v
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons]
        rw [List.getElem?_append_left (by simp [v.isLt]), List.getElem?_map,
          List.getElem?_eq_getElem (by simp [v.isLt]), List.getElem_finRange]
        simp
      | succ i' =>
        simp only [List.flatMap_cons]
        have hlen : ((List.finRange n).map fun b => f a b).length = n := by simp
        have hge : n ≤ (i' + 1) * n + v.val := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [List.getElem?_append_right (by omega), hlen]
        have hsub : (i' + 1) * n + v.val - n = i' * n + v.val := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsub]
        exact ih i' (by simp at hi; omega) v
  have h := hgen (List.finRange n) u.val (by simp [u.isLt]) v
  simpa [List.getElem_finRange] using h

/-- Exact initial memory specification of `Data.init (encodeNWT n G wt)`. -/
theorem init_encodeNWT {r : ℕ} (n : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) :
    let d : Data r := Data.init (encodeNWT n G wt)
    d.mem 0 = 1 + n + n * n ∧
    d.mem 1 = n ∧
    (∀ v : Fin n, d.mem (2 + v.val) = Signed.encode (wt v)) ∧
    (∀ u v : Fin n, d.mem (2 + n + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0) := by
  classical
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [d, encodeNWT_length] using Data.init_mem_zero (r := r) (encodeNWT n G wt)
  · change (Data.init (encodeNWT n G wt) : Data r).mem (0 + 1) = n
    rw [Data.init_mem_succ]
    simp [encodeNWT]
  · intro v
    have hidx : 2 + v.val = (v.val + 1) + 1 := by omega
    rw [hidx]
    change (Data.init (encodeNWT n G wt) : Data r).mem ((v.val + 1) + 1) = Signed.encode (wt v)
    rw [Data.init_mem_succ]
    simp only [encodeNWT, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [v.isLt]), List.getElem?_map,
      List.getElem?_eq_getElem (by simp [v.isLt]), List.getElem_finRange]
    simp
  · intro u v
    have hidx : 2 + n + u.val * n + v.val = (n + u.val * n + v.val + 1) + 1 := by omega
    rw [hidx]
    change (Data.init (encodeNWT n G wt) : Data r).mem ((n + u.val * n + v.val + 1) + 1) = _
    rw [Data.init_mem_succ]
    simp only [encodeNWT, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hlen : ((List.finRange n).map (fun x => Signed.encode (wt x))).length = n := by simp
    rw [List.getElem?_append_right (by omega), hlen]
    have hsub : n + u.val * n + v.val - n = u.val * n + v.val := by omega
    rw [hsub, getElem_flatMap_finRange (fun a b => if G.Adj a b then 1 else 0) u v]
    simp

/-- `encodeNWT n G wt` fits in `w`-bit words whenever `1 + n + n*n < 2^w` and
`2 * W + 1 < 2^w` (where `∀ v, |wt v| ≤ W`). -/
theorem inputFits_encodeNWT {w n W : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W) (hn : Fits w (1 + n + n * n)) (hw : Fits w (2 * W + 1)) :
    InputFits w (encodeNWT n G wt) := by
  classical
  refine ⟨by rw [encodeNWT_length]; exact hn, ?_⟩
  intro x hx
  simp only [encodeNWT, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at hx
  rcases hx with rfl | ⟨v, rfl⟩ | ⟨u, v, rfl⟩
  · exact hn.of_le (by omega)
  · have habs : (wt v).natAbs ≤ W := by
      have h := abs_le.mp (hW v)
      omega
    exact hw.of_le (Signed.encode_le_two_mul_add_one habs)
  · split_ifs
    · exact hw.of_le (by omega)
    · exact fits_zero w

/-! ### 2. Signed-to-Unsigned Shifting (`shiftWeightsCode`, `O(n)`) -/

namespace ShiftWeights

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN : Fin 10 := 0
/-- Protocol register `1`: base address of encoded signed weights. -/
abbrev rEnc : Fin 10 := 1
/-- Protocol register `2`: destination base address of shifted unsigned weights. -/
abbrev rWt : Fin 10 := 2
/-- Protocol register `3`: output shift `B = max_v |wt v|`. -/
abbrev rB : Fin 10 := 3
private abbrev rOne : Fin 10 := 4
private abbrev rZero : Fin 10 := 5
private abbrev rI : Fin 10 := 6
private abbrev rAddr : Fin 10 := 7
private abbrev rVal : Fin 10 := 8
private abbrev rSgn : Fin 10 := 9

private def maxBody : Code .standard 10 := ram[
  rAddr ← rEnc + rI;
  rVal ← *rAddr;
  rVal ← rVal >>> rOne;
  if rB < rVal then [ rB ← rVal ] else [ rB ← rB ];
  rI ← rI + rOne ]

private def writeBody : Code .standard 10 := ram[
  rAddr ← rEnc + rI;
  rVal ← *rAddr;
  rSgn ← rVal &&& rOne;
  rVal ← rVal >>> rOne;
  if rSgn = rZero then [ rVal ← rB + rVal ] else [ rVal ← rB - rVal ];
  rAddr ← rWt + rI;
  *rAddr ← rVal;
  rI ← rI + rOne ]

private def setup : Code .standard 10 := ram[
  rZero ← #0;
  rOne ← #1;
  rB ← #0;
  rI ← #0 ]

/-- `O(n)` Word-RAM routine computing `B = max_{v < n} |wt v|` in `rB` and storing
`shiftedWeight wt B v` into `[rWt, rWt + n)`. -/
def code : Code .standard 10 := ram[
  ⟪setup⟫;
  while rI < rN do [ ⟪maxBody⟫ ];
  rI ← #0;
  while rI < rN do [ ⟪writeBody⟫ ] ]

theorem code_not_readsWidth : ¬code.ReadsWidth := by decide

theorem code_isRandFree : code.IsRandFree := by
  simp [code, setup, maxBody, writeBody, Code.IsRandFree]

private def prefixMax {n : ℕ} (wt : Fin n → ℤ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if hk : k < n then max (prefixMax wt k) (wt ⟨k, hk⟩).natAbs else prefixMax wt k

private theorem prefixMax_ge {n : ℕ} (wt : Fin n → ℤ) (k : ℕ) (v : Fin n) (hv : v.val < k) :
    (wt v).natAbs ≤ prefixMax wt k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold prefixMax
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceDIte]
      by_cases hvk : v.val = k
      · have hvf : v = ⟨k, hkn⟩ := Fin.ext hvk
        subst hvf; exact le_max_right _ _
      · exact (ih (by omega)).trans (le_max_left _ _)
    · simp only [hkn, ↓reduceDIte]
      exact ih (by have := v.isLt; omega)

private theorem prefixMax_le {n B : ℕ} {wt : Fin n → ℤ} (hB : ∀ v, |wt v| ≤ B) (k : ℕ) :
    prefixMax wt k ≤ B := by
  induction k with
  | zero => exact Nat.zero_le B
  | succ k ih =>
    unfold prefixMax
    split_ifs with hkn
    · refine max_le ih ?_
      have h := abs_le.mp (hB ⟨k, hkn⟩)
      omega
    · exact ih

/-- Execution specification for `ShiftWeights.code`: runs in `≤ 21 * n + 10` instructions,
returns `B ≤ W` with `∀ v, |wt v| ≤ B`, writes `shiftedWeight wt B v` to `[wtBase, wtBase + n)`,
and modifies ONLY `[wtBase, wtBase + n)`. -/
theorem exec {w n encBase wtBase W : ℕ} (x : Data 10) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W)
    (hdisj : encBase + n ≤ wtBase)
    (hfit_addr : Fits w (wtBase + n + 1))
    (hfit_W : Fits w (2 * W + 1))
    (hrN : x.regs rN = n) (hrEnc : x.regs rEnc = encBase) (hrWt : x.regs rWt = wtBase)
    (hmem : ∀ v : Fin n, x.mem (encBase + v.val) = Signed.encode (wt v)) :
    ∃ (y : Data 10) (B : ℕ),
      ExecWithin w code x y (21 * n + 10) ∧
      y.regs rN = n ∧ y.regs rEnc = encBase ∧ y.regs rWt = wtBase ∧ y.regs rB = B ∧
      B ≤ W ∧ (∀ v : Fin n, |wt v| ≤ B) ∧
      (∀ v : Fin n, y.mem (wtBase + v.val) = shiftedWeight wt B v) ∧
      Modifies (Block.mk wtBase n).footprint x.mem y.mem := by
  have hfit_1 : Fits w 1 := hfit_W.of_le (by omega)
  let B := prefixMax wt n
  have hBW : B ≤ W := prefixMax_le hW n
  have hBall : ∀ v : Fin n, |wt v| ≤ B := fun v => by
    have h := prefixMax_ge wt n v v.isLt
    rw [abs_le]
    omega
  let Inv1 (i : ℕ) (u : Data 10) : Prop :=
    u.regs rN = n ∧ u.regs rEnc = encBase ∧ u.regs rWt = wtBase ∧
    u.regs rZero = 0 ∧ u.regs rOne = 1 ∧
    u.regs rB = prefixMax wt i ∧ u.mem = x.mem
  have hmax_step : ∀ u, Inv1 (u.regs rI) u → u.regs rI < n →
      ∃ v, ExecWithin w maxBody u v 7 ∧ Inv1 (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨huN, huEnc, huWt, hu0, hu1, huB, huMem⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    let iFin : Fin n := ⟨iVal, hi_lt⟩
    have hfAddr : Fits w (encBase + iVal) := hfit_addr.of_le (by omega)
    have hread : u.mem (encBase + iVal) = Signed.encode (wt iFin) := by
      rw [huMem]; exact hmem iFin
    have hshr : Signed.encode (wt iFin) >>> 1 = (wt iFin).natAbs := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Signed.encode_div_two]
    have hfMag : Fits w (Signed.encode (wt iFin) >>> 1) := by
      rw [hshr]
      have h1 : (wt iFin).natAbs ≤ W := by have := abs_le.mp (hW iFin); omega
      exact hfit_W.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_addr.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold maxBody
    by_cases hlt : prefixMax wt iVal < (wt iFin).natAbs
    · wram_exec [huEnc, hu1, huB, huI, hread, hshr, hfAddr, hfMag, hfI1, hlt]
      refine ⟨⟨by wram_simp [huN], by wram_simp [huEnc], by wram_simp [huWt],
        by wram_simp [hu0], by wram_simp [hu1], ?_, huMem⟩, by wram_simp⟩
      wram_simp [prefixMax, hi_lt, ↓reduceDIte, max_eq_right hlt.le, iFin]
    · wram_exec [huEnc, hu1, huB, huI, hread, hshr, hfAddr, hfMag, hfI1, hlt]
      refine ⟨⟨by wram_simp [huN], by wram_simp [huEnc], by wram_simp [huWt],
        by wram_simp [hu0], by wram_simp [hu1], ?_, huMem⟩, by wram_simp⟩
      wram_simp [prefixMax, hi_lt, ↓reduceDIte, max_eq_left (Nat.le_of_not_lt hlt), iFin]
  let Inv2 (i : ℕ) (u : Data 10) : Prop :=
    u.regs rN = n ∧ u.regs rEnc = encBase ∧ u.regs rWt = wtBase ∧ u.regs rB = B ∧
    u.regs rZero = 0 ∧ u.regs rOne = 1 ∧
    (∀ v : Fin n, v.val < i → u.mem (wtBase + v.val) = shiftedWeight wt B v) ∧
    Modifies (Block.mk wtBase n).footprint x.mem u.mem
  have hwrite_step : ∀ u, Inv2 (u.regs rI) u → u.regs rI < n →
      ∃ v, ExecWithin w writeBody u v 10 ∧ Inv2 (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨huN, huEnc, huWt, huB, hu0, hu1, huDone, huMod⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    let iFin : Fin n := ⟨iVal, hi_lt⟩
    have hfAddrE : Fits w (encBase + iVal) := hfit_addr.of_le (by omega)
    have hfAddrW : Fits w (wtBase + iVal) := hfit_addr.of_le (by omega)
    have hread : u.mem (encBase + iVal) = Signed.encode (wt iFin) := by
      have hout := Modifies.block_iff.mp huMod (encBase + iVal) (by dsimp only; omega)
      rw [hout]; exact hmem iFin
    have hshr : Signed.encode (wt iFin) >>> 1 = (wt iFin).natAbs := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Signed.encode_div_two]
    have hand : Signed.encode (wt iFin) &&& 1 = if wt iFin < 0 then 1 else 0 := by
      rw [Nat.and_one_is_mod, Signed.encode_mod_two]
    have hfSgn : Fits w (Signed.encode (wt iFin) &&& 1) := by
      rw [hand]; split_ifs <;> [exact hfit_1; exact fits_zero w]
    have hfMag : Fits w (Signed.encode (wt iFin) >>> 1) := by
      rw [hshr]
      have h1 : (wt iFin).natAbs ≤ W := by have := abs_le.mp (hW iFin); omega
      exact hfit_W.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_addr.of_le (by omega)
    have hmag_le_B : (wt iFin).natAbs ≤ B := prefixMax_ge wt n iFin hi_lt
    have hfAdd : Fits w (B + (wt iFin).natAbs) := hfit_W.of_le (by omega)
    have hfSub : Fits w (B - (wt iFin).natAbs) := hfit_W.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold writeBody
    by_cases hneg : wt iFin < 0
    · have hand1 : Signed.encode (wt iFin) &&& 1 = 1 := by simp only [hand, hneg, ↓reduceIte]
      have hsh : B - (wt iFin).natAbs = shiftedWeight wt B iFin := by
        rw [shiftedWeight_eq_toNat]; omega
      wram_exec [huEnc, huWt, huB, hu0, hu1, huI, hread, hand1, hshr,
        hfAddrE, hfAddrW, hfSgn, hfMag, hfSub, hfI1]
      refine ⟨⟨by wram_simp [huN], by wram_simp [huEnc], by wram_simp [huWt], by wram_simp [huB],
        by wram_simp [hu0], by wram_simp [hu1], ?_, ?_⟩, by wram_simp⟩
      · intro v hv
        by_cases hveq : v.val = iVal
        · have hvf : v = iFin := Fin.ext hveq
          subst hvf
          wram_simp [Data.write_mem, iFin, Function.update_self, hsh]
        · wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : wtBase + v.val ≠ wtBase + iVal)]
          exact huDone v (by omega)
      · rw [Modifies.block_iff]
        intro a ha; dsimp only at ha
        wram_simp [Data.write_mem, Function.update_of_ne (by omega : a ≠ wtBase + iVal)]
        exact Modifies.block_iff.mp huMod a (by dsimp only; omega)
    · have hand0 : Signed.encode (wt iFin) &&& 1 = 0 := by simp only [hand, hneg, ↓reduceIte]
      have hsh : B + (wt iFin).natAbs = shiftedWeight wt B iFin := by
        rw [shiftedWeight_eq_toNat]; omega
      wram_exec [huEnc, huWt, huB, hu0, hu1, huI, hread, hand0, hshr,
        hfAddrE, hfAddrW, hfSgn, hfMag, hfAdd, hfI1]
      refine ⟨⟨by wram_simp [huN], by wram_simp [huEnc], by wram_simp [huWt], by wram_simp [huB],
        by wram_simp [hu0], by wram_simp [hu1], ?_, ?_⟩, by wram_simp⟩
      · intro v hv
        by_cases hveq : v.val = iVal
        · have hvf : v = iFin := Fin.ext hveq
          subst hvf
          wram_simp [Data.write_mem, iFin, Function.update_self, hsh]
        · wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : wtBase + v.val ≠ wtBase + iVal)]
          exact huDone v (by omega)
      · rw [Modifies.block_iff]
        intro a ha; dsimp only at ha
        wram_simp [Data.write_mem, Function.update_of_ne (by omega : a ≠ wtBase + iVal)]
        exact Modifies.block_iff.mp huMod a (by dsimp only; omega)
  have hsetup : ∃ u0, ExecWithin w setup x u0 4 ∧
      Inv1 0 u0 ∧ u0.regs rI = 0 := by
    refine WP.exists_execWithin ?_
    unfold setup
    wram_exec [hrN, hrEnc, hrWt, hfit_1]
    exact ⟨⟨by wram_simp [hrN], by wram_simp [hrEnc], by wram_simp [hrWt],
      by wram_simp, by wram_simp, by wram_simp [prefixMax], rfl⟩, by wram_simp⟩
  obtain ⟨u0, eu0, hu0, hu0I⟩ := hsetup
  obtain ⟨u1, eu1, hu1, _⟩ := ExecWithin.loop_count Inv1 (fun _ h => h.1) hmax_step
    (by omega) (hu0I ▸ hu0)
  obtain ⟨h1N, h1Enc, h1Wt, h10, h11, h1B, h1Mem⟩ := hu1
  have hreset : ∃ u2, ExecWithin w (ram[ rI ← #0 ] : Code .standard 10) u1 u2 1 ∧
      Inv2 0 u2 ∧ u2.regs rI = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [h1N, h1Enc, h1Wt, h1B, h10, h11]
    exact ⟨⟨by wram_simp [h1N], by wram_simp [h1Enc], by wram_simp [h1Wt], by wram_simp [h1B, B],
      by wram_simp [h10], by wram_simp [h11], fun _ h => absurd h (Nat.not_lt_zero _),
      h1Mem ▸ Modifies.refl _ _⟩, by wram_simp⟩
  obtain ⟨u2, eu2, hu2, hu2I⟩ := hreset
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count Inv2 (fun _ h => h.1) hwrite_step
    (by omega) (hu2I ▸ hu2)
  obtain ⟨hyN, hyEnc, hyWt, hyB, _, _, hyDone, hyMod⟩ := hy
  unfold code
  refine ⟨y, B, (eu0.seq (eu1.seq (eu2.seq ey))).mono
    (by rw [hu0I, hu2I]; simp only [Nat.sub_zero]; omega),
    hyN, hyEnc, hyWt, hyB, hBW, hBall, fun v => hyDone v v.isLt, hyMod⟩

end ShiftWeights

/-! ### 3. Deterministic Sorting & Grouping (`sortAndGroupCode`, `O(n log n)`) -/

/-- Exact postcondition of `sortAndGroupCode`: the arrays `perm`, `uniqW`, `freq`, `start` in
Word-RAM memory partition `Fin n` into `d` strictly increasing weight classes. -/
structure WeightGroups (n d : ℕ) (wt' : Fin n → ℕ)
    (permBase uniqWBase freqBase startBase : ℕ) (mem : ℕ → ℕ) where
  /-- At least one distinct weight when `n ≥ 1`, and at most `n` distinct weights. -/
  d_pos : 1 ≤ d
  d_le : d ≤ n
  /-- Concrete sorted vertex permutation list `perm` of `List.range n`. -/
  perm : List ℕ
  perm_holds : Block.HoldsList permBase perm mem
  perm_perm : perm.Perm (List.range n)
  /-- Strictly increasing distinct weights `uniqW[0..d)`. -/
  uniqW : List ℕ
  uniqW_len : uniqW.length = d
  uniqW_holds : Block.HoldsList uniqWBase uniqW mem
  uniqW_strict : uniqW.Pairwise (· < ·)
  /-- Positive frequencies `freq[0..d)`. -/
  freq : List ℕ
  freq_len : freq.length = d
  freq_holds : Block.HoldsList freqBase freq mem
  /-- Contiguous slice starting offsets `start[0..d)` inside `perm`. -/
  start : List ℕ
  start_len : start.length = d
  start_holds : Block.HoldsList startBase start mem
  /-- Contiguous partition invariant: `start[0] = 0`, `start[i+1] = start[i] + freq[i]`,
  `start[d-1] + freq[d-1] = n`, `freq[i] ≥ 1`, and every vertex in slice `i` has weight
  `uniqW[i]`. -/
  freq_pos : ∀ (i : ℕ) (hi : i < d), 1 ≤ freq[i]'(freq_len ▸ hi)
  start_add_le : ∀ (i : ℕ) (hi : i < d), start[i]'(start_len ▸ hi) + freq[i]'(freq_len ▸ hi) ≤ n
  start_zero : start[0]'(by omega) = 0
  start_step : ∀ (i : ℕ) (hi : i + 1 < d),
    start[i + 1]'(by omega) = start[i]'(by omega) + freq[i]'(by omega)
  end_eq : start[d - 1]'(by omega) + freq[d - 1]'(by omega) = n
  slice_wt : ∀ (i : ℕ) (hi : i < d) (off : ℕ) (hoff : off < freq[i]'(freq_len ▸ hi)),
    ∃ (hv : perm[start[i]'(start_len ▸ hi) + off]'(by
        have hlen : perm.length = n := by simpa using perm_perm.length_eq
        have hle := start_add_le i hi
        omega) < n),
      wt' ⟨perm[start[i]'(start_len ▸ hi) + off]'(by
        have hlen : perm.length = n := by simpa using perm_perm.length_eq
        have hle := start_add_le i hi
        omega), hv⟩ = uniqW[i]'(uniqW_len ▸ hi)

/-- Every vertex `v : Fin n` appears at a unique weight class `i < d` and slice offset
`off < freq[i]` in `WeightGroups`, with `wt' v = uniqW[i]`. -/
theorem WeightGroups.exists_pos_of_vertex {n d : ℕ} {wt' : Fin n → ℕ}
    {permBase uniqWBase freqBase startBase : ℕ} {mem : ℕ → ℕ}
    (G : WeightGroups n d wt' permBase uniqWBase freqBase startBase mem) (v : Fin n) :
    ∃ (i : ℕ) (hi : i < d) (off : ℕ), off < G.freq[i]'(by rw [G.freq_len]; exact hi) ∧
      mem (permBase + (G.start[i]'(by rw [G.start_len]; exact hi) + off)) = v.val ∧
      wt' v = G.uniqW[i]'(by rw [G.uniqW_len]; exact hi) := by
  have hmem : v.val ∈ G.perm := G.perm_perm.mem_iff.mpr (List.mem_range.mpr v.isLt)
  obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.getElem_of_mem hmem
  have hplen : G.perm.length = n := by simpa using G.perm_perm.length_eq
  have hst_len : G.start.length = d := G.start_len
  have hfr_len : G.freq.length = d := G.freq_len
  have huw_len : G.uniqW.length = d := G.uniqW_len
  have hpos_n : pos < n := hplen ▸ hpos_lt
  -- Locate the unique slice `i < d` containing `pos`
  have hex_slice : ∀ k (hk : k ≤ d) (hk1 : 1 ≤ k),
      pos < G.start[k - 1]'(by omega) + G.freq[k - 1]'(by omega) →
      ∃ (i : ℕ) (hi : i < k),
        G.start[i]'(by omega) ≤ pos ∧ pos < G.start[i]'(by omega) + G.freq[i]'(by omega) := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k' ih =>
      intro hk _ hlt
      by_cases hk0 : k' = 0
      · subst hk0
        exact ⟨0, by omega, by rw [G.start_zero]; omega, hlt⟩
      · by_cases hlt' : pos < G.start[k']'(by omega)
        · have hstep := G.start_step (k' - 1) (by omega)
          have hsub : k' - 1 + 1 = k' := by omega
          have hstep' : G.start[k']'(by omega) =
              G.start[k' - 1]'(by omega) + G.freq[k' - 1]'(by omega) := by
            simpa only [hsub] using hstep
          obtain ⟨i, hi, h1, h2⟩ := ih (by omega) (by omega) (by omega)
          exact ⟨i, by omega, h1, h2⟩
        · exact ⟨k', by omega, by omega, hlt⟩
  obtain ⟨i, hi, hle, hlt⟩ := hex_slice d le_rfl G.d_pos (by rw [G.end_eq]; exact hpos_n)
  let off := pos - G.start[i]'(by omega)
  have hoff : off < G.freq[i]'(by omega) := by omega
  have hpos_add : G.start[i]'(by omega) + off = pos := by omega
  obtain ⟨hv, hwt⟩ := G.slice_wt i hi off hoff
  refine ⟨i, hi, off, hoff, ?_, ?_⟩
  · have hget := G.perm_holds.get pos hpos_lt
    rw [hpos_add, hget, hpos_eq]
  · have hv_eq : (⟨G.perm[G.start[i]'(by omega) + off]'(by omega), hv⟩ : Fin n) = v := by
      apply Fin.ext
      simp only [hpos_add, hpos_eq]
    rw [← hv_eq, hwt]

/-- Every vertex in `Fin n` with weight `uniqW[i]` lies in slice `i`, so `freq[i]` equals the
exact frequency `weightFreq wt' (uniqW[i])`! -/
theorem WeightGroups.freq_eq_weightFreq {n d : ℕ} {wt' : Fin n → ℕ}
    {permBase uniqWBase freqBase startBase : ℕ} {mem : ℕ → ℕ}
    (G : WeightGroups n d wt' permBase uniqWBase freqBase startBase mem)
    (i : ℕ) (hi : i < d) :
    G.freq[i]'(by rw [G.freq_len]; exact hi) =
      weightFreq wt' (G.uniqW[i]'(by rw [G.uniqW_len]; exact hi)) := by
  have hplen : G.perm.length = n := by simpa using G.perm_perm.length_eq
  have hst_len : G.start.length = d := G.start_len
  have hfr_len : G.freq.length = d := G.freq_len
  have huw_len : G.uniqW.length = d := G.uniqW_len
  have hnodup : G.perm.Nodup := G.perm_perm.nodup_iff.mpr List.nodup_range
  let f : Fin (G.freq[i]'(by omega)) → Fin n := fun off =>
    ⟨G.perm[G.start[i]'(by omega) + off.val]'(by
        have := G.start_add_le i hi; omega),
      (G.slice_wt i hi off.val off.isLt).1⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [f] at hval
    have heq := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext (by omega)
  have hcard_eq : (Finset.univ.filter fun v : Fin n => wt' v = G.uniqW[i]'(by omega)).card =
      G.freq[i]'(by omega) := by
    have himg : Finset.univ.image f =
        Finset.univ.filter fun v : Fin n => wt' v = G.uniqW[i]'(by omega) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨off, rfl⟩
        exact (G.slice_wt i hi off.val off.isLt).2
      · intro hwt
        obtain ⟨j, hj, off, hoff, hmem_p, hwt_j⟩ := G.exists_pos_of_vertex v
        have hij : j = i := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_w := List.pairwise_iff_getElem.mp G.uniqW_strict j i
              (by omega) (by omega) hlt
            omega
          · have hlt_w := List.pairwise_iff_getElem.mp G.uniqW_strict i j
              (by omega) (by omega) hgt
            omega
        subst hij
        refine ⟨⟨off, hoff⟩, Fin.ext ?_⟩
        dsimp only [f]
        have hget := G.perm_holds.get (G.start[j]'(by omega) + off) (by
          have := G.start_add_le j hj; omega)
        omega
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  exact hcard_eq.symm

/-! `SortAndGroup`: calls `MergeSort.mergeSortPerm` and linearly extracts `uniqW`, `freq`,
`start` into `[workBase, workBase + 5 * n)`. -/
namespace SortAndGroup

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN : Fin 22 := 0
/-- Protocol register `1`: base address of vertex weights. -/
abbrev rWt : Fin 22 := 1
/-- Protocol register `2`: base address of `5 * n`-word workspace (`perm`, `msBuf`, `uniqW`, `freq`,
`start`). -/
abbrev rWork : Fin 22 := 2
/-- Protocol register `3`: output count `d` of distinct weight classes. -/
abbrev rD : Fin 22 := 3
private abbrev rMsBuf : Fin 22 := 4
private abbrev rUniqW : Fin 22 := 5
private abbrev rFreq : Fin 22 := 6
private abbrev rStart : Fin 22 := 7
private abbrev rOne : Fin 22 := 8
private abbrev rIdx : Fin 22 := 9
private abbrev rCurW : Fin 22 := 10
private abbrev rCurF : Fin 22 := 11
private abbrev rAddr : Fin 22 := 12
private abbrev rV : Fin 22 := 13
private abbrev rW : Fin 22 := 14
private abbrev rTmp : Fin 22 := 15
private abbrev rMs4 : Fin 22 := 16
private abbrev rMs5 : Fin 22 := 17
private abbrev rMs6 : Fin 22 := 18
private abbrev rMs7 : Fin 22 := 19
private abbrev rMs8 : Fin 22 := 20
private abbrev rMs9 : Fin 22 := 21

/-- Register embedding of `MergeSort.mergeSortPerm` (`Fin 18`) into `Fin 22`. -/
private def msMap (k : Fin 18) : Fin 22 :=
  match k.val with
  | 0 => rN
  | 1 => rWt
  | 2 => rWork
  | 3 => rMsBuf
  | 4 => rOne
  | 5 => rIdx
  | 6 => rCurW
  | 7 => rCurF
  | 8 => rAddr
  | 9 => rV
  | 10 => rW
  | 11 => rTmp
  | 12 => rMs4
  | 13 => rMs5
  | 14 => rMs6
  | 15 => rMs7
  | 16 => rMs8
  | _ => rMs9

private theorem msMap_injective : Function.Injective msMap := by decide

private def groupBody : Code .standard 22 := ram[
  rAddr ← rWork + rIdx;
  rV ← *rAddr;
  rAddr ← rWt + rV;
  rW ← *rAddr;
  if rW = rCurW then [
    rCurF ← rCurF + rOne
  ] else [
    rTmp ← rD - rOne;
    rAddr ← rFreq + rTmp;
    *rAddr ← rCurF;
    rAddr ← rUniqW + rD;
    *rAddr ← rW;
    rAddr ← rStart + rD;
    *rAddr ← rIdx;
    rCurW ← rW;
    rCurF ← rOne;
    rD ← rD + rOne
  ];
  rIdx ← rIdx + rOne ]

private def initGroup : Code .standard 22 := ram[
  rUniqW ← rMsBuf + rN;
  rFreq ← rUniqW + rN;
  rStart ← rFreq + rN;
  rOne ← #1;
  rV ← *rWork;
  rAddr ← rWt + rV;
  rCurW ← *rAddr;
  *rUniqW ← rCurW;
  rTmp ← #0;
  *rStart ← rTmp;
  rCurF ← rOne;
  rD ← rOne;
  rIdx ← rOne ]

private def finGroup : Code .standard 22 := ram[
  rTmp ← rD - rOne;
  rAddr ← rFreq + rTmp;
  *rAddr ← rCurF ]

/-- Full deterministic `O(n log n)` Word-RAM routine sorting `Fin n` by `wt'` and grouping
into strictly increasing distinct weights `uniqW[0..d)`, frequencies `freq[0..d)`, and contiguous
slice starts `start[0..d)`. Assumes `1 ≤ n`. -/
def code : Code .standard 22 := ram[
  rMsBuf ← rWork + rN;
  ⟪MergeSort.mergeSortPerm.rename msMap⟫;
  ⟪initGroup⟫;
  while rIdx < rN do [ ⟪groupBody⟫ ];
  ⟪finGroup⟫ ]

private structure GroupState (n wtBase workBase idx : ℕ) (wt' : Fin n → ℕ)
    (perm : List ℕ) (hperm_len : perm.length = n) (hperm_lt : ∀ p ∈ perm, p < n)
    (x2mem : ℕ → ℕ) (u : Data 22) where
  hrN : u.regs rN = n
  hrWt : u.regs rWt = wtBase
  hrWork : u.regs rWork = workBase
  hrUW : u.regs rUniqW = workBase + 2 * n
  hrFr : u.regs rFreq = workBase + 3 * n
  hrSt : u.regs rStart = workBase + 4 * n
  hr1 : u.regs rOne = 1
  hMod : Modifies (Block.mk (workBase + 2 * n) (3 * n)).footprint x2mem u.mem
  d : ℕ
  uniqW : List ℕ
  freqPrev : List ℕ
  start : List ℕ
  hd1 : 1 ≤ d
  hd_le : d ≤ idx
  hrD : u.regs rD = d
  hUW_len : uniqW.length = d
  hFr_len : freqPrev.length = d - 1
  hSt_len : start.length = d
  hUW_h : Block.HoldsList (workBase + 2 * n) uniqW u.mem
  hFr_h : Block.HoldsList (workBase + 3 * n) freqPrev u.mem
  hSt_h : Block.HoldsList (workBase + 4 * n) start u.mem
  hUW_strict : uniqW.Pairwise (· < ·)
  hrCW : u.regs rCurW = uniqW[d - 1]'(by omega)
  hrCF1 : 1 ≤ u.regs rCurF
  hSt0 : start[0]'(by omega) = 0
  hSt_step : ∀ (i : ℕ) (hi : i + 1 < d), 1 ≤ freqPrev[i]'(by omega) ∧
    start[i + 1]'(by omega) = start[i]'(by omega) + freqPrev[i]'(by omega)
  hEnd : start[d - 1]'(by omega) + u.regs rCurF = idx
  hSlPrev : ∀ (i : ℕ) (hi : i < d - 1) (off : ℕ), off < freqPrev[i]'(by omega) →
    ∃ (hp : start[i]'(by omega) + off < n),
      wt' ⟨perm[start[i]'(by omega) + off]'(hperm_len ▸ hp), hperm_lt _ (List.getElem_mem _)⟩ =
        uniqW[i]'(by omega)
  hSlCur : ∀ (off : ℕ), off < u.regs rCurF →
    ∃ (hp : start[d - 1]'(by omega) + off < n),
      wt' ⟨perm[start[d - 1]'(by omega) + off]'(hperm_len ▸ hp), hperm_lt _ (List.getElem_mem _)⟩ =
        uniqW[d - 1]'(by omega)

private theorem exec_groupBody {w n wtBase workBase : ℕ} (wt' : Fin n → ℕ)
    (perm : List ℕ) (hperm_len : perm.length = n) (hperm_lt : ∀ p ∈ perm, p < n)
    (hperm_mono : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a < b →
      wt' ⟨perm[a]'(hperm_len ▸ ha), hperm_lt _ (List.getElem_mem _)⟩ ≤
      wt' ⟨perm[b]'(hperm_len ▸ hb), hperm_lt _ (List.getElem_mem _)⟩)
    (x2mem : ℕ → ℕ) (h2Perm : Block.HoldsList workBase perm x2mem)
    (h2WtMem : ∀ v : Fin n, x2mem (wtBase + v.val) = wt' v)
    (hdisj : wtBase + n ≤ workBase) (hfit : Fits w (workBase + 5 * n + 2))
    (u : Data 22)
    (hs : GroupState n wtBase workBase (u.regs rIdx) wt' perm hperm_len hperm_lt x2mem u)
    (hidx_lt : u.regs rIdx < n) :
    ∃ v, ExecWithin w groupBody u v 17 ∧
      Nonempty (GroupState n wtBase workBase (u.regs rIdx + 1) wt' perm hperm_len hperm_lt
        x2mem v) ∧
      v.regs rIdx = u.regs rIdx + 1 := by
  obtain ⟨huN, huWt, huWork, huUW, huFr, huSt, hu1, huMod,
    d, uniqW, freqPrev, start, hd1, hd_le, huD, hUW_len, hFr_len, hSt_len,
    hUW_h, hFr_h, hSt_h, hUW_strict, huCW, huCF1, hSt0, hSt_step, hEnd, hSlPrev, hSlCur⟩ := hs
  set idx := u.regs rIdx
  have huIdx : u.regs rIdx = idx := rfl
  let wAt (k : ℕ) (hk : k < n) : ℕ :=
    wt' ⟨perm[k]'(hperm_len ▸ hk), hperm_lt _ (List.getElem_mem _)⟩
  have hperm_u : Block.HoldsList workBase perm u.mem :=
    h2Perm.frame fun a ha1 ha2 => Modifies.block_iff.mp huMod a (by dsimp only; omega)
  have hwt_u : ∀ v : Fin n, u.mem (wtBase + v.val) = wt' v := fun v => by
    rw [Modifies.block_iff.mp huMod (wtBase + v.val) (by dsimp only; omega)]
    exact h2WtMem v
  have hread_v : u.mem (workBase + idx) = perm[idx]'(hperm_len ▸ hidx_lt) :=
    hperm_u.get idx (hperm_len ▸ hidx_lt)
  have hv_lt : perm[idx]'(hperm_len ▸ hidx_lt) < n := hperm_lt _ (List.getElem_mem _)
  have hread_w : u.mem (wtBase + perm[idx]'(hperm_len ▸ hidx_lt)) = wAt idx hidx_lt :=
    hwt_u ⟨perm[idx]'(hperm_len ▸ hidx_lt), hv_lt⟩
  have hf_wi : Fits w (workBase + idx) := hfit.of_le (by omega)
  have hf_wtv : Fits w (wtBase + perm[idx]'(hperm_len ▸ hidx_lt)) := hfit.of_le (by omega)
  have hf_idx1 : Fits w (idx + 1) := hfit.of_le (by omega)
  have hcurF_le : u.regs rCurF ≤ idx := by omega
  have hf_curF1 : Fits w (u.regs rCurF + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold groupBody
  by_cases hweq : wAt idx hidx_lt = uniqW[d - 1]'(by omega)
  · wram_exec [huWork, huWt, hu1, huCW, huIdx, hread_v, hread_w, hweq,
      hf_wi, hf_wtv, hf_curF1, hf_idx1]
    refine ⟨⟨⟨by wram_simp [huN], by wram_simp [huWt], by wram_simp [huWork],
      by wram_simp [huUW], by wram_simp [huFr], by wram_simp [huSt], by wram_simp [hu1],
      huMod, d, uniqW, freqPrev, start, hd1, by omega, by wram_simp [huD],
      hUW_len, hFr_len, hSt_len, hUW_h, hFr_h, hSt_h, hUW_strict,
      by wram_simp [huCW], by wram_simp, hSt0, hSt_step, by wram_simp; omega,
      hSlPrev, ?_⟩⟩, by wram_simp⟩
    intro off hoff
    wram_simp at hoff
    by_cases hoff_eq : off = u.regs rCurF
    · subst hoff_eq
      refine ⟨by omega, ?_⟩
      simpa only [hEnd] using hweq
    · exact hSlCur off (by omega)
  · have hprev_lt_w : uniqW[d - 1]'(by omega) < wAt idx hidx_lt := by
      obtain ⟨hp0, hw0⟩ := hSlCur 0 (by omega)
      have hlt_idx : start[d - 1]'(by omega) + 0 < idx := by omega
      have hle := hperm_mono (start[d - 1]'(by omega) + 0) idx hp0 hidx_lt hlt_idx
      rw [hw0] at hle
      exact lt_of_le_of_ne hle (Ne.symm hweq)
    have hf_dsub : Fits w (d - 1) := hfit.of_le (by omega)
    have hf_faddr : Fits w (workBase + 3 * n + (d - 1)) := hfit.of_le (by omega)
    have hf_uaddr : Fits w (workBase + 2 * n + d) := hfit.of_le (by omega)
    have hf_saddr : Fits w (workBase + 4 * n + d) := hfit.of_le (by omega)
    have hf_d1 : Fits w (d + 1) := hfit.of_le (by omega)
    wram_exec [huWork, huWt, huUW, huFr, huSt, hu1, huD, huCW, huIdx, hread_v, hread_w, hweq,
      hf_wi, hf_wtv, hf_dsub, hf_faddr, hf_uaddr, hf_saddr, hf_d1, hf_idx1]
    refine ⟨⟨⟨by wram_simp [huN], by wram_simp [huWt], by wram_simp [huWork],
      by wram_simp [huUW], by wram_simp [huFr], by wram_simp [huSt], by wram_simp [hu1],
      ?_, d + 1, uniqW ++ [wAt idx hidx_lt], freqPrev ++ [u.regs rCurF], start ++ [idx],
      by omega, by omega, by wram_simp [huD], by simp [hUW_len], by simp [hFr_len]; omega,
      by simp [hSt_len], ?_, ?_, ?_, ?_, ?_, by wram_simp, ?_, ?_, ?_, ?_, ?_⟩⟩,
      by wram_simp⟩
    · rw [Modifies.block_iff]
      intro a ha; dsimp only at ha
      wram_simp [Data.write_mem,
        Function.update_of_ne (by omega : a ≠ workBase + 4 * n + d),
        Function.update_of_ne (by omega : a ≠ workBase + 2 * n + d),
        Function.update_of_ne (by omega : a ≠ workBase + 3 * n + (d - 1))]
      exact Modifies.block_iff.mp huMod a (by dsimp only; omega)
    · intro j
      have hj : j.val < d + 1 := by have := j.isLt; simp [hUW_len] at this; omega
      by_cases hjeq : j.val = d
      · change _ = (uniqW ++ [wAt idx hidx_lt])[j.val]
        rw [List.getElem_append_right (by omega)]
        simp only [hjeq, hUW_len, Nat.sub_self, List.getElem_cons_zero]
        wram_simp [Block.read, Data.write_mem, hjeq, Function.update_self,
          Function.update_of_ne (by omega : workBase + 2 * n + d ≠ workBase + 4 * n + d)]
      · have hjlt : j.val < uniqW.length := by omega
        change _ = (uniqW ++ [wAt idx hidx_lt])[j.val]
        rw [List.getElem_append_left hjlt]
        wram_simp [Block.read, Data.write_mem,
          Function.update_of_ne (by omega : workBase + 2 * n + j.val ≠ workBase + 4 * n + d),
          Function.update_of_ne (by omega : workBase + 2 * n + j.val ≠ workBase + 2 * n + d),
          Function.update_of_ne (by omega : workBase + 2 * n + j.val ≠ workBase + 3 * n + (d - 1))]
        exact hUW_h.get j.val hjlt
    · intro j
      have hj : j.val < d := by have := j.isLt; simp [hFr_len] at this; omega
      by_cases hjeq : j.val = d - 1
      · change _ = (freqPrev ++ [u.regs rCurF])[j.val]
        rw [List.getElem_append_right (by omega)]
        simp only [hjeq, hFr_len, Nat.sub_self, List.getElem_cons_zero]
        wram_simp [Block.read, Data.write_mem, hjeq, Function.update_self,
          Function.update_of_ne (by omega : workBase + 3 * n + (d - 1) ≠ workBase + 4 * n + d),
          Function.update_of_ne (by omega : workBase + 3 * n + (d - 1) ≠ workBase + 2 * n + d)]
      · have hjlt : j.val < freqPrev.length := by omega
        change _ = (freqPrev ++ [u.regs rCurF])[j.val]
        rw [List.getElem_append_left hjlt]
        wram_simp [Block.read, Data.write_mem,
          Function.update_of_ne (by omega : workBase + 3 * n + j.val ≠ workBase + 4 * n + d),
          Function.update_of_ne (by omega : workBase + 3 * n + j.val ≠ workBase + 2 * n + d),
          Function.update_of_ne (by omega : workBase + 3 * n + j.val ≠ workBase + 3 * n + (d - 1))]
        exact hFr_h.get j.val hjlt
    · intro j
      have hj : j.val < d + 1 := by have := j.isLt; simp [hSt_len] at this; omega
      by_cases hjeq : j.val = d
      · change _ = (start ++ [idx])[j.val]
        rw [List.getElem_append_right (by omega)]
        simp only [hjeq, hSt_len, Nat.sub_self, List.getElem_cons_zero]
        wram_simp [Block.read, Data.write_mem, hjeq, Function.update_self]
      · have hjlt : j.val < start.length := by omega
        change _ = (start ++ [idx])[j.val]
        rw [List.getElem_append_left hjlt]
        wram_simp [Block.read, Data.write_mem,
          Function.update_of_ne (by omega : workBase + 4 * n + j.val ≠ workBase + 4 * n + d),
          Function.update_of_ne (by omega : workBase + 4 * n + j.val ≠ workBase + 2 * n + d),
          Function.update_of_ne (by omega : workBase + 4 * n + j.val ≠ workBase + 3 * n + (d - 1))]
        exact hSt_h.get j.val hjlt
    · rw [List.pairwise_append]
      refine ⟨hUW_strict, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      by_cases hk_last : k = d - 1
      · subst hk_last; exact hprev_lt_w
      · have hlt := List.pairwise_iff_getElem.mp hUW_strict k (d - 1) hk (by omega) (by omega)
        exact hlt.trans hprev_lt_w
    · wram_simp
      rw [List.getElem_append_right (by omega)]
      simp [hUW_len]
    · rw [List.getElem_append_left (by omega)]
      exact hSt0
    · intro i hi
      by_cases hil : i + 1 = d
      · have hieq : i = d - 1 := by omega
        subst hieq
        have hF : (freqPrev ++ [u.regs rCurF])[d - 1]'(by
            rw [List.length_append, List.length_singleton, hFr_len]; omega) =
            u.regs rCurF := by
          rw [List.getElem_append_right (by omega)]; simp [hFr_len]
        have hS1 : (start ++ [idx])[d - 1 + 1]'(by
            rw [List.length_append, List.length_singleton, hSt_len]; omega) = idx := by
          rw [List.getElem_append_right (by omega)]
          have hsub : d - 1 + 1 - start.length = 0 := by omega
          simp [hsub]
        have hS0 : (start ++ [idx])[d - 1]'(by
            rw [List.length_append, List.length_singleton, hSt_len]; omega) =
            start[d - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hF, hS1, hS0]
        exact ⟨huCF1, hEnd.symm⟩
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega)]
        exact hSt_step i (by omega)
    · wram_simp
      rw [List.getElem_append_right (by omega)]
      simp [hSt_len]
    · intro i hi off hoff
      by_cases hieq : i = d - 1
      · subst hieq
        rw [List.getElem_append_right (by omega)] at hoff
        simp only [hFr_len, Nat.sub_self, List.getElem_cons_zero] at hoff
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact hSlCur off hoff
      · rw [List.getElem_append_left (by omega)] at hoff
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact hSlPrev i (by omega) off hoff
    · intro off hoff
      wram_simp at hoff
      have hoff0 : off = 0 := by omega
      subst hoff0
      have hS : (start ++ [idx])[d]'(by simp [hSt_len]) = idx := by
        rw [List.getElem_append_right (by omega)]; simp [hSt_len]
      have hU : (uniqW ++ [wAt idx hidx_lt])[d]'(by simp [hUW_len]) = wAt idx hidx_lt := by
        rw [List.getElem_append_right (by omega)]; simp [hUW_len]
      refine ⟨by simp only [Nat.add_sub_cancel, hS]; omega, ?_⟩
      simp only [Nat.add_sub_cancel, hS, hU, Nat.add_zero, wAt]

private theorem exec_finGroup {w n wtBase workBase : ℕ} (wt' : Fin n → ℕ)
    (perm : List ℕ) (hperm_len : perm.length = n) (hperm_lt : ∀ p ∈ perm, p < n)
    (hperm_perm : perm.Perm (List.range n))
    (xMem x2Mem : ℕ → ℕ) (x4 : Data 22)
    (h2Mod : Modifies (Block.mk workBase (2 * n)).footprint xMem x2Mem)
    (h2Perm : Block.HoldsList workBase perm x2Mem)
    (hfit : Fits w (workBase + 5 * n + 2))
    (hx4 : GroupState n wtBase workBase n wt' perm hperm_len hperm_lt x2Mem x4) :
    ∃ (y : Data 22)
      (_wg : WeightGroups n hx4.d wt' workBase (workBase + 2 * n) (workBase + 3 * n)
        (workBase + 4 * n) y.mem),
      ExecWithin w finGroup x4 y 3 ∧
      y.regs rN = n ∧ y.regs rWt = wtBase ∧ y.regs rWork = workBase ∧ y.regs rD = hx4.d ∧
      Modifies (Block.mk workBase (5 * n)).footprint xMem y.mem := by
  obtain ⟨h4N, h4Wt, h4Work, h4UW, h4Fr, h4St, h41, h4Mod,
    d, uniqW, freqPrev, start, hd1, hd_le, h4D, hUW_len, hFr_len, hSt_len,
    hUW_h, hFr_h, hSt_h, hUW_strict, _, h4CF1, hSt0, hSt_step, hEnd, hSlPrev, hSlCur⟩ := hx4
  have hf_dsub : Fits w (d - 1) := hfit.of_le (by omega)
  have hf_fend : Fits w (workBase + 3 * n + (d - 1)) := hfit.of_le (by omega)
  have hfin_raw : ∃ y, ExecWithin w finGroup x4 y 3 ∧
      y.regs rN = n ∧ y.regs rWt = wtBase ∧ y.regs rWork = workBase ∧ y.regs rD = d ∧
      Nonempty (WeightGroups n d wt' workBase (workBase + 2 * n) (workBase + 3 * n)
        (workBase + 4 * n) y.mem) ∧
      Modifies (Block.mk workBase (5 * n)).footprint xMem y.mem := by
    refine WP.exists_execWithin ?_
    unfold finGroup
    wram_exec [h4D, h41, h4Fr, hf_dsub, hf_fend]
    refine ⟨by wram_simp [h4N], by wram_simp [h4Wt], by wram_simp [h4Work], by wram_simp [h4D],
      ⟨?_⟩, ?_⟩
    · refine ⟨hd1, hd_le, perm, ?_, hperm_perm,
        uniqW, hUW_len, ?_, hUW_strict,
        freqPrev ++ [x4.regs rCurF], by simp [hFr_len]; omega, ?_,
        start, hSt_len, ?_, ?_, ?_, hSt0, ?_, ?_, ?_⟩
      · refine h2Perm.frame fun a ha1 ha2 => ?_
        wram_simp [Data.write_mem,
          Function.update_of_ne (by omega : a ≠ workBase + 3 * n + (d - 1))]
        exact Modifies.block_iff.mp h4Mod a (by dsimp only; omega)
      · refine hUW_h.frame fun a ha1 ha2 => ?_
        wram_simp [Data.write_mem,
          Function.update_of_ne (by omega : a ≠ workBase + 3 * n + (d - 1))]
      · intro j
        have hj : j.val < d := by have := j.isLt; simp [hFr_len] at this; omega
        by_cases hjeq : j.val = d - 1
        · change _ = (freqPrev ++ [x4.regs rCurF])[j.val]
          rw [List.getElem_append_right (by omega)]
          simp only [hjeq, hFr_len, Nat.sub_self, List.getElem_cons_zero]
          wram_simp [Block.read, Data.write_mem, hjeq, Function.update_self]
        · have hjlt : j.val < freqPrev.length := by omega
          change _ = (freqPrev ++ [x4.regs rCurF])[j.val]
          rw [List.getElem_append_left hjlt]
          wram_simp [Block.read, Data.write_mem,
            Function.update_of_ne
              (by omega : workBase + 3 * n + j.val ≠ workBase + 3 * n + (d - 1))]
          exact hFr_h.get j.val hjlt
      · refine hSt_h.frame fun a ha1 ha2 => ?_
        wram_simp [Data.write_mem,
          Function.update_of_ne (by omega : a ≠ workBase + 3 * n + (d - 1))]
      · intro i hi
        by_cases hieq : i = d - 1
        · subst hieq
          rw [List.getElem_append_right (by omega)]
          simpa [hFr_len] using h4CF1
        · rw [List.getElem_append_left (by omega)]
          exact (hSt_step i (by omega)).1
      · intro i hi
        by_cases hieq : i = d - 1
        · subst hieq
          rw [List.getElem_append_right (by omega)]
          simp only [hFr_len, Nat.sub_self, List.getElem_cons_zero]
          omega
        · rw [List.getElem_append_left (by omega)]
          have hst_next := (hSt_step i (by omega)).2
          have hst_le : ∀ (j : ℕ) (hj : j < d), start[j]'(by omega) ≤ n := by
            intro j hj
            suffices ∀ m (j : ℕ) (hj : j < d), d - 1 - j = m → start[j]'(by omega) ≤ n from
              this (d - 1 - j) j hj rfl
            intro m
            induction m with
            | zero =>
              intro j hj hm
              have hje : j = d - 1 := by omega
              subst hje; omega
            | succ m ih =>
              intro j hj hm
              have hstep := (hSt_step j (by omega)).2
              have hnext := ih (j + 1) (by omega) (by omega)
              omega
          have hnext_le := hst_le (i + 1) (by omega)
          omega
      · intro i hi
        rw [List.getElem_append_left (by omega)]
        exact (hSt_step i hi).2
      · rw [List.getElem_append_right (by omega)]
        simp only [hFr_len, Nat.sub_self, List.getElem_cons_zero]
        exact hEnd
      · intro i hi off hoff
        by_cases hieq : i = d - 1
        · subst hieq
          rw [List.getElem_append_right (by omega)] at hoff
          simp only [hFr_len, Nat.sub_self, List.getElem_cons_zero] at hoff
          obtain ⟨hp, hw⟩ := hSlCur off hoff
          exact ⟨hperm_lt _ (List.getElem_mem _), hw⟩
        · rw [List.getElem_append_left (by omega)] at hoff
          obtain ⟨hp, hw⟩ := hSlPrev i (by omega) off hoff
          exact ⟨hperm_lt _ (List.getElem_mem _), hw⟩
    · rw [Modifies.block_iff]
      intro a ha; dsimp only at ha
      wram_simp [Data.write_mem,
        Function.update_of_ne (by omega : a ≠ workBase + 3 * n + (d - 1))]
      have h1 := Modifies.block_iff.mp h4Mod a (by dsimp only; omega)
      have h2 := Modifies.block_iff.mp h2Mod a (by dsimp only; omega)
      exact h1.trans h2
  obtain ⟨y, ey, h1, h2, h3, h4, ⟨wg⟩, h5⟩ := hfin_raw
  exact ⟨y, wg, ey, h1, h2, h3, h4, h5⟩

/-- Charged execution theorem for `SortAndGroup.code` (`1 ≤ n`): executes in
`≤ 52 * n * Nat.clog 2 n + 24 * n + 26` instructions, produces a valid `WeightGroups`, and
modifies ONLY `[workBase, workBase + 5 * n)`. -/
theorem exec {w n wtBase workBase : ℕ} (x : Data 22) (wt' : Fin n → ℕ)
    (hn : 1 ≤ n)
    (hdisj : wtBase + n ≤ workBase)
    (hfit : Fits w (workBase + 5 * n + 2))
    (hrN : x.regs rN = n) (hrWt : x.regs rWt = wtBase) (hrWork : x.regs rWork = workBase)
    (hwt_mem : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v) :
    ∃ (y : Data 22) (d : ℕ)
      (_wg : WeightGroups n d wt' workBase (workBase + 2 * n) (workBase + 3 * n) (workBase + 4 * n)
        y.mem),
      ExecWithin w code x y (52 * n * Nat.clog 2 n + 24 * n + 26) ∧
      y.regs rN = n ∧ y.regs rWt = wtBase ∧ y.regs rWork = workBase ∧ y.regs rD = d ∧
      Modifies (Block.mk workBase (5 * n)).footprint x.mem y.mem := by
  let keys : List ℕ := (List.finRange n).map wt'
  have hkeys_len : keys.length = n := by simp [keys]
  have hkeys_holds : Block.HoldsList wtBase keys x.mem := by
    intro i
    have hi : i.val < n := hkeys_len ▸ i.isLt
    change x.mem (wtBase + i.val) = keys[i.val]
    simp only [keys, List.getElem_map, List.getElem_finRange]
    exact hwt_mem ⟨i.val, hi⟩
  have hkeys_getD : ∀ u : ℕ, (hu : u < n) → keys.getD u 0 = wt' ⟨u, hu⟩ := by
    intro u hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hkeys_len ▸ hu)]
    simp [keys]
  have hfit_ms : Fits w ((workBase + n) + 2 * keys.length + 1) :=
    hfit.of_le (by rw [hkeys_len]; omega)
  have hfit_1 : Fits w 1 := hfit.of_le (by omega)
  -- Step 1: set `rMsBuf ← rWork + rN` and invoke `MergeSort.mergeSortPerm`
  have hstep1 : ∃ x1, ExecWithin w
      (ram[ rMsBuf ← rWork + rN ] : Code .standard 22) x x1 1 ∧
      x1.regs rN = n ∧ x1.regs rWt = wtBase ∧ x1.regs rWork = workBase ∧
      x1.regs rMsBuf = workBase + n ∧ x1.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hrWork, hrN, hfit.of_le (by omega : workBase + n ≤ workBase + 5 * n + 2)]
    exact ⟨by wram_simp [hrN], by wram_simp [hrWt], by wram_simp [hrWork],
      by wram_simp, rfl⟩
  obtain ⟨x1, ex1, h1N, h1Wt, h1Work, h1MsBuf, h1Mem⟩ := hstep1
  obtain ⟨y18, ey18, perm, hmod_ms, hperm_holds, hperm_perm, _, hperm_sorted,
      hy18_n, hy18_kb, hy18_pb, hy18_bb⟩ :=
    MergeSort.mergeSortPerm_exec (kb := wtBase) (pb := workBase) (bb := workBase + n)
      keys (x1.comap msMap)
      (by simp [msMap, h1N, hkeys_len])
      (by simp [msMap, h1Wt])
      (by simp [msMap, h1Work])
      (by simp [msMap, h1MsBuf])
      (by simpa [Data.comap_mem, h1Mem] using hkeys_holds)
      (by rw [hkeys_len]; exact hdisj)
      (by rw [hkeys_len])
      hfit_ms
  obtain ⟨x2, ex2, hx2_comap, _⟩ :=
    ExecWithin.rename_post (Q := fun b => b = y18) msMap_injective ⟨y18, ey18, rfl⟩
  have h2N : x2.regs rN = n := by
    have := congrArg (fun d => d.regs MergeSort.Reg.len) hx2_comap
    simpa [msMap, hy18_n, hkeys_len] using this
  have h2Wt : x2.regs rWt = wtBase := by
    have := congrArg (fun d => d.regs MergeSort.Reg.keyBase) hx2_comap
    simpa [msMap, hy18_kb] using this
  have h2Work : x2.regs rWork = workBase := by
    have := congrArg (fun d => d.regs MergeSort.Reg.permBase) hx2_comap
    simpa [msMap, hy18_pb] using this
  have h2MsBuf : x2.regs rMsBuf = workBase + n := by
    have := congrArg (fun d => d.regs MergeSort.Reg.bufBase) hx2_comap
    simpa [msMap, hy18_bb] using this
  have h2Mem_eq : x2.mem = y18.mem := congrArg Data.mem hx2_comap
  have h2Mod : Modifies (Block.mk workBase (2 * n)).footprint x.mem x2.mem := by
    rw [h2Mem_eq, ← h1Mem]
    have hsub : workBase + n + keys.length - workBase = 2 * n := by rw [hkeys_len]; omega
    simpa only [hsub, Data.comap_mem] using hmod_ms
  have h2Perm : Block.HoldsList workBase perm x2.mem := h2Mem_eq ▸ hperm_holds
  have h2WtMem : ∀ v : Fin n, x2.mem (wtBase + v.val) = wt' v := fun v => by
    have h := Modifies.block_iff.mp h2Mod (wtBase + v.val) (by dsimp only; omega)
    rw [h]; exact hwt_mem v
  have hperm_len : perm.length = n := by
    simpa [hkeys_len] using hperm_perm.length_eq
  have hperm_lt : ∀ p ∈ perm, p < n := fun p hp =>
    List.mem_range.mp (hkeys_len ▸ hperm_perm.subset hp)
  have hperm_mono : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a < b →
      wt' ⟨perm[a]'(hperm_len ▸ ha), hperm_lt _ (List.getElem_mem _)⟩ ≤
      wt' ⟨perm[b]'(hperm_len ▸ hb), hperm_lt _ (List.getElem_mem _)⟩ := by
    intro a b ha hb hab
    have hpw := List.pairwise_iff_getElem.mp hperm_sorted a b (hperm_len ▸ ha) (hperm_len ▸ hb) hab
    have ha_lt := hperm_lt _ (List.getElem_mem (hperm_len ▸ ha))
    have hb_lt := hperm_lt _ (List.getElem_mem (hperm_len ▸ hb))
    rwa [hkeys_getD _ ha_lt, hkeys_getD _ hb_lt] at hpw
  let GroupInv (idx : ℕ) (u : Data 22) : Prop :=
    Nonempty (GroupState n wtBase workBase idx wt' perm hperm_len hperm_lt x2.mem u)
  -- Step 2a: initialize grouping from `idx = 0`
  have hread_v0 : x2.mem workBase = perm[0]'(by omega) := by
    simpa only [Nat.add_zero] using h2Perm.get 0 (by omega)
  have hv0_lt : perm[0]'(by omega) < n := hperm_lt _ (List.getElem_mem _)
  have hread_w0 : x2.mem (wtBase + perm[0]'(by omega)) =
      wt' ⟨perm[0]'(by omega), hv0_lt⟩ :=
    h2WtMem ⟨perm[0]'(by omega), hv0_lt⟩
  have hinit_g : ∃ x3, ExecWithin w initGroup x2 x3 13 ∧
      GroupInv 1 x3 ∧ x3.regs rIdx = 1 := by
    refine WP.exists_execWithin ?_
    unfold initGroup
    wram_exec [h2N, h2Wt, h2Work, h2MsBuf, hread_v0, hread_w0, hfit_1,
      hfit.of_le (by omega : workBase + n + n ≤ workBase + 5 * n + 2),
      hfit.of_le (by omega : workBase + n + n + n ≤ workBase + 5 * n + 2),
      hfit.of_le (by omega : workBase + n + n + n + n ≤ workBase + 5 * n + 2),
      hfit.of_le (by omega : wtBase + perm[0]'(by omega) ≤ workBase + 5 * n + 2)]
    refine ⟨⟨⟨by wram_simp [h2N], by wram_simp [h2Wt], by wram_simp [h2Work],
      by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp,
      ?_, 1, [wt' ⟨perm[0]'(by omega), hv0_lt⟩], [], [0], le_rfl, le_rfl, by wram_simp,
      rfl, rfl, rfl,
      ?_, Block.holdsList_nil _ _, ?_, List.pairwise_singleton _ _, by wram_simp; rfl,
      by wram_simp, rfl, fun _ hi => by omega, by wram_simp; rfl,
      fun _ hi => by omega, ?_⟩⟩, by wram_simp⟩
    · rw [Modifies.block_iff]
      intro a ha; dsimp only at ha
      wram_simp [Data.write_mem,
        Function.update_of_ne (by omega : a ≠ workBase + n + n + n + n),
        Function.update_of_ne (by omega : a ≠ workBase + n + n)]
    · intro j
      have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      change _ = ([wt' ⟨perm[0]'(by omega), hv0_lt⟩])[j.val]
      simp only [hj0, List.getElem_cons_zero]
      have hne : workBase + n + n ≠ workBase + n + n + n + n := by omega
      have heq : workBase + 2 * n = workBase + n + n := by omega
      wram_simp [Block.read, Data.write_mem, hj0, heq, Function.update_of_ne hne,
        Function.update_self]
    · intro j
      have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      change _ = ([0])[j.val]
      simp only [hj0, List.getElem_cons_zero]
      have heq : workBase + 4 * n = workBase + n + n + n + n := by omega
      wram_simp [Block.read, Data.write_mem, hj0, heq, Function.update_self]
    · intro off hoff
      wram_simp at hoff
      have hoff0 : off = 0 := by omega
      subst hoff0
      exact ⟨by simp; omega, rfl⟩
  obtain ⟨x3, ex3, hx3, hx3I⟩ := hinit_g
  obtain ⟨x4, ex4, ⟨hx4⟩, _⟩ := ExecWithin.loop_count GroupInv (fun _ ⟨h⟩ => h.hrN)
    (fun u ⟨hs⟩ hlt => exec_groupBody wt' perm hperm_len hperm_lt hperm_mono x2.mem h2Perm h2WtMem
      hdisj hfit u hs hlt)
    (by omega) (hx3I ▸ hx3)
  obtain ⟨y, wg, ey, hyN, hyWt, hyWork, hyD, hyMod⟩ :=
    exec_finGroup wt' perm hperm_len hperm_lt (hkeys_len ▸ hperm_perm)
      x.mem x2.mem x4 h2Mod h2Perm hfit hx4
  unfold code
  refine ⟨y, hx4.d, wg, (ex1.seq (ex2.seq (ex3.seq (ex4.seq ey)))).mono ?_,
    hyN, hyWt, hyWork, hyD, hyMod⟩
  rw [hkeys_len, hx3I]
  omega

end SortAndGroup

end Papers.arxiv_2605_08588

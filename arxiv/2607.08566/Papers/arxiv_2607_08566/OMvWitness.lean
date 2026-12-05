module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.OMvGadgets
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Concrete Word-RAM Online OMv Non-Vacuity Witness

This module constructs `omv_bruteforce_online_index`, a concrete brute-force `WordRAMOnlineIndex`
for **OMv** running in `O(n^2)` preprocessing time and `O(n^2)` per-query time (`O(n^3)` total for
`n` online vectors), witnessing non-vacuity of the Word-RAM online OMv model used in **Conjecture
15** (`OMvConjecture`) and **Theorem 16** (`theorem_ap_omv_lower_bound`).

## Main definitions

* `Papers.arxiv_2607_08566.omv_bruteforce_online_index`: concrete `WordRAMOnlineIndex` for OMv.

## References

* E. Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  `arXiv:2607.08566`, Section 4.3.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

private theorem isRandFree_rename {B : Basis} {r r' : ℕ} (f : Fin r → Fin r') (c : Code B r) :
    (c.rename f).IsRandFree ↔ c.IsRandFree := by
  induction c with
  | op _ => simp [Code.rename, Code.IsRandFree]
  | seq _ _ ih₁ ih₂ => simp [Code.rename, Code.IsRandFree, ih₁, ih₂]
  | branch _ _ _ ih₁ ih₂ => simp [Code.rename, Code.IsRandFree, ih₁, ih₂]
  | loop _ _ ih => simp [Code.rename, Code.IsRandFree, ih]
  | rand _ _ => simp [Code.rename, Code.IsRandFree]

private theorem readsWidth_rename {B : Basis} {r r' : ℕ} (f : Fin r → Fin r') (c : Code B r) :
    (c.rename f).ReadsWidth ↔ c.ReadsWidth := by
  induction c with
  | op o => cases o <;> simp [Code.rename, Op.rename, Code.ReadsWidth, Op.ReadsWidth]
  | seq _ _ ih₁ ih₂ => simp [Code.rename, Code.ReadsWidth, ih₁, ih₂]
  | branch _ _ _ ih₁ ih₂ => simp [Code.rename, Code.ReadsWidth, ih₁, ih₂]
  | loop _ _ ih => simp [Code.rename, Code.ReadsWidth, ih]
  | rand _ _ => simp [Code.rename, Code.ReadsWidth]

/-! ### Non-vacuity witness: concrete brute-force Word-RAM online OMv index -/

/-- Brute-force `O(n^2)`-per-query Word-RAM code computing `M v` from a stored copy of
`encBoolMatrix M` at `reg 0 = idxBase`, query vector `v` at `reg 1 = qBase` (length `reg 2`),
writing `M v` to `reg 3 = outBase` (13 registers).
- `0..4`: caller args (`idxBase, qBase, qLen, outBase, workBase`, preserved)
- `5`: `n`, `6`: `i`, `7`: `j`, `8`: `acc`, `9`: `lim = min qLen n`, `10..12`: scratch. -/
private def omvBruteforceQueryCode : Code .standard 13 :=
  .seq (.op (.load 5 0))
  (.seq (.op (.copy 9 5))
  (.seq (.branch (.lt 2 9)
    (.op (.copy 9 2))
    (.op (.copy 9 9)))
  (.seq (.op (.const 6 0))
  (.loop (.lt 6 5)
    (.seq (.op (.const 8 0))
    (.seq (.op (.const 7 0))
    (.seq (.loop (.lt 7 9)
      (.seq (.op (.bin .mul 10 6 5))
      (.seq (.op (.bin .add 10 10 7))
      (.seq (.op (.bin .add 10 10 0))
      (.seq (.op (.const 11 1))
      (.seq (.op (.bin .add 10 10 11))
      (.seq (.op (.load 10 10))
      (.seq (.op (.bin .add 12 1 7))
      (.seq (.op (.load 12 12))
      (.seq (.op (.bin .mul 10 10 12))
      (.seq (.branch (.eq 10 11)
        (.op (.const 8 1))
        (.op (.copy 8 8)))
      (.op (.bin .add 7 7 11)))))))))))))
    (.seq (.op (.bin .add 10 3 6))
    (.seq (.op (.store 10 8))
    (.seq (.op (.const 11 1))
          (.op (.bin .add 6 6 11))))))))))))

/-- Non-vacuity witness: concrete brute-force `WordRAMOnlineIndex` for **OMv** with `O(n^2)`
preprocessing (copying `encBoolMatrix M` via `copyRangeCode`) and `O(n^2)` query time (so
`O(n^3)` total time for `n` online vectors). -/
def omv_bruteforce_online_index :
    WordRAMOnlineIndex OMvMatrix (List Bool) (List Bool)
      omvAnswer encBoolMatrix encBoolVec encBoolVec
      (fun M ↦ (1 + M.dim * M.dim) * 8 + 10)
      (fun M _ ↦ M.dim * (M.dim * 18 + 12) + 12) :=
  let fCopy : Fin 6 → Fin 6 := id
  -- `prepCode`: copy `inLen` words from `inBase` (r0) to `idxBase` (r2):
  -- swap args into `copyRangeCode` layout (`r0 = inBase`, `r1 = idxBase`, `r2 = inLen`)!
  let prepCode : Code .standard 6 :=
    .seq (.op (.copy 3 1))
    (.seq (.op (.copy 1 2))
    (.seq (.op (.copy 2 3))
          (copyRangeCode.rename fCopy)))
  { rPrep := 6
    hrPrep := by omega
    prepCode := prepCode
    prep_randFree := by
      have hc := copyRangeCode_isRandFree
      simp [prepCode, Code.IsRandFree, isRandFree_rename, hc]
    prep_noWidth := by
      have hc := copyRangeCode_noWidth
      simp [prepCode, Code.ReadsWidth, Op.ReadsWidth, readsWidth_rename, hc]
    rQuery := 13
    hrQuery := by omega
    queryCode := omvBruteforceQueryCode
    query_randFree := by decide
    query_noWidth := by decide
    idxSpace := fun M ↦ 1 + M.dim * M.dim
    idxSpace_le := fun _ ↦ by omega
    workSpace := fun _ _ ↦ 0
    prepWordBound := fun _ ↦ 2
    queryWordBound := fun _ _ ↦ 2
    rep := { p | MemHolds p.2.2 p.2.1 (encBoolMatrix p.1) }
    rep_frame := fun M idxBase m₁ m₂ heq h ↦
      h.of_eq_on fun a ha1 ha2 ↦ heq a ha1 (by rw [encBoolMatrix_length] at ha2; exact ha2)
    prep_exec := fun M w inBase idxBase x hr0 hr1 hr2 hmem hdisj hfit _ ↦ by
      have hr0' : x.regs 0 = inBase := hr0
      have hr1' : x.regs 1 = (encBoolMatrix M).length := hr1
      have hr2' : x.regs 2 = idxBase := hr2
      have hlen : (encBoolMatrix M).length = 1 + M.dim * M.dim := encBoolMatrix_length M
      have hfit1 : Fits w 1 := hfit.of_le (by omega)
      have p1 : ExecWithin (B := .standard) w (.op (.copy 3 1))
          x (x.set 3 (1 + M.dim * M.dim)) 1 := by
        have h := (Exec.copy (B := .standard) (w := w) (x := x)
          (d := 3) (s := 1)).within
        simpa [hr1', hlen] using h
      set x1 := x.set 3 (1 + M.dim * M.dim)
      have p2 : ExecWithin (B := .standard) w (.op (.copy 1 2))
          x1 (x1.set 1 idxBase) 1 := by
        have h := (Exec.copy (B := .standard) (w := w) (x := x1)
          (d := 1) (s := 2)).within
        simpa [x1, hr2'] using h
      set x2 := x1.set 1 idxBase
      have p3 : ExecWithin (B := .standard) w (.op (.copy 2 3))
          x2 (x2.set 2 (1 + M.dim * M.dim)) 1 := by
        have h := (Exec.copy (B := .standard) (w := w) (x := x2)
          (d := 2) (s := 3)).within
        simpa [x2, x1] using h
      set x3 := x2.set 2 (1 + M.dim * M.dim)
      obtain ⟨y, hy_exec, ⟨hy_wr, hy_fr, _, _, _⟩, _⟩ :=
        ExecWithin.rename_post Function.injective_id
          (copyRangeCode_exec (w := w) (src := inBase) (dst := idxBase) (len := 1 + M.dim * M.dim)
            (x := x3.comap fCopy)
            (by simp [Data.comap, fCopy, x3, x2, x1, hr0'])
            (by simp [Data.comap, fCopy, x3, x2])
            (by simp [Data.comap, fCopy, x3])
            (by simpa [hlen] using hdisj) (hfit.of_le (by omega)) (hfit.of_le (by omega)) hfit1)
      refine ⟨y, (p1.seq (p2.seq (p3.seq hy_exec))).mono (by omega), ?_, hy_fr⟩
      intro i hi
      dsimp only at hi ⊢
      have hwr : y.mem (idxBase + i) = x.mem (inBase + i) := by
        simpa [Data.comap_mem, x3, x2, x1] using hy_wr i (by omega)
      rw [hwr]
      exact hmem i hi
    query_exec := fun M v w idxBase qBase outBase workBase x hr0 hr1 hr2 hr3 _
        hrep hqmem hd1 hd2 _ hd4 _ _ hfit _ ↦ by
      have hr0' : x.regs 0 = idxBase := hr0
      have hr1' : x.regs 1 = qBase := hr1
      have hr2' : x.regs 2 = (encBoolVec v).length := hr2
      have hr3' : x.regs 3 = outBase := hr3
      set n := M.dim
      set lim := min v.length n
      have hqLen : (encBoolVec v).length = v.length := by simp [encBoolVec_eq_map]
      have hAnsLen : (encBoolVec (omvAnswer M v)).length = n := by
        simp [encBoolVec_eq_map, omvAnswer_length, n]
      have hfit_idx : Fits w (idxBase + (1 + n * n) + 2) :=
        hfit.of_le (by
          have := le_max_left (idxBase + (1 + n * n)) (qBase + (encBoolVec v).length)
          have := le_max_left (max (idxBase + (1 + n * n)) (qBase + (encBoolVec v).length))
            (max (outBase + (encBoolVec (omvAnswer M v)).length) (workBase + 0))
          omega)
      have hfit_qv : Fits w (qBase + v.length + 2) :=
        hfit.of_le (by
          have := le_max_right (idxBase + (1 + n * n)) (qBase + (encBoolVec v).length)
          have := le_max_left (max (idxBase + (1 + n * n)) (qBase + (encBoolVec v).length))
            (max (outBase + (encBoolVec (omvAnswer M v)).length) (workBase + 0))
          omega)
      have hfit_out : Fits w (outBase + n + 2) :=
        hfit.of_le (by
          have := le_max_left (outBase + (encBoolVec (omvAnswer M v)).length) (workBase + 0)
          have := le_max_right (max (idxBase + (1 + n * n)) (qBase + (encBoolVec v).length))
            (max (outBase + (encBoolVec (omvAnswer M v)).length) (workBase + 0))
          omega)
      have hfit1 : Fits w 1 := hfit_idx.of_le (by omega)
      have hrep' : MemHolds x.mem idxBase (encBoolMatrix M) := hrep
      have hm0 : x.mem idxBase = n := by
        have := hrep' 0 (by rw [encBoolMatrix_length]; omega)
        simpa [encBoolMatrix_getElem_zero] using this
      have s1 : ExecWithin (B := .standard) w (.op (.load 5 0))
          x (x.set 5 n) 1 := by
        have h := (Exec.load (B := .standard) (w := w) (x := x)
          (d := 5) (a := 0)).within
        simpa [hr0', hm0] using h
      set z1 := x.set 5 n
      have s2 : ExecWithin (B := .standard) w (.op (.copy 9 5))
          z1 (z1.set 9 n) 1 := by
        have h := (Exec.copy (B := .standard) (w := w) (x := z1)
          (d := 9) (s := 5)).within
        simpa [z1] using h
      set z2 := z1.set 9 n
      have s3 : ExecWithin (B := .standard) w
          (.branch (.lt 2 9)
            (.op (.copy 9 2))
            (.op (.copy 9 9)))
          z2 (z2.set 9 lim) 3 := by
        by_cases hlt : v.length < n
        · have hc : (Cond.lt 2 9).Holds z2 := by
            simp [Cond.Holds, z2, z1, hr2', hqLen, hlt]
          have h := (Exec.copy (B := .standard) (w := w) (x := z2)
            (d := 9) (s := 2)).within
          have hmin : lim = v.length := Nat.min_eq_left hlt.le
          exact (ExecWithin.branch_pos hc (by simpa [z2, z1, hr2', hqLen, hmin] using h)).mono
            (by omega)
        · have hc : ¬(Cond.lt 2 9).Holds z2 := by
            simp [Cond.Holds, z2, z1, hr2', hqLen, hlt]
          have h := (Exec.copy (B := .standard) (w := w) (x := z2)
            (d := 9) (s := 9)).within
          have hmin : lim = n := Nat.min_eq_right (by omega)
          exact (ExecWithin.branch_neg hc (by simpa [z2, hmin] using h)).mono (by omega)
      set z3 := z2.set 9 lim
      have s4 : ExecWithin (B :=
        .standard) w (.op (.const 6 0)) z3 (z3.set 6 0) 1 :=
        (Exec.const (B := .standard) (fits_zero w)).within
      set z4 := z3.set 6 0
      let OuterP : ℕ → Data 13 → Prop := fun i y ↦
        y.regs 0 = idxBase ∧
        y.regs 1 = qBase ∧
        y.regs 3 = outBase ∧
        y.regs 5 = n ∧
        y.regs 9 = lim ∧
        i ≤ n ∧
        (∀ r (hr : r < i) (hrn : r < n), y.mem (outBase + r) =
          (boolMatVecMul M.entry (fun j ↦ v.getD j.val false) ⟨r, hrn⟩).toNat) ∧
        (∀ a, ¬(outBase ≤ a ∧ a < outBase + i) → y.mem a = x.mem a)
      have houter := ExecWithin.loop_count (B := .standard) (w := w) (N := n)
        (T := n * 18 + 10) (index := 6) (limit := 5)
        (body := .seq (.op (.const 8 0))
          (.seq (.op (.const 7 0))
          (.seq (.loop (.lt 7 9)
            (.seq (.op (.bin .mul 10 6 5))
            (.seq (.op (.bin .add 10 10 7))
            (.seq (.op (.bin .add 10 10 0))
            (.seq (.op (.const 11 1))
            (.seq (.op (.bin .add 10 10 11))
            (.seq (.op (.load 10 10))
            (.seq (.op (.bin .add 12 1 7))
            (.seq (.op (.load 12 12))
            (.seq (.op (.bin .mul 10 10 12))
            (.seq (.branch (.eq 10 11)
              (.op (.const 8 1))
              (.op (.copy 8 8)))
            (.op (.bin .add 7 7 11)))))))))))))
          (.seq (.op (.bin .add 10 3 6))
          (.seq (.op (.store 10 8))
          (.seq (.op (.const 11 1))
                (.op (.bin .add 6 6 11))))))))
        OuterP
        (fun y hy ↦ hy.2.2.2.1)
        (fun y hy hilt ↦ by
          obtain ⟨hy0, hy1, hy3, hy5, hy9, _, hy_wr, hy_fr⟩ := hy
          set i := y.regs 6
          have a1 : ExecWithin (B :=
            .standard) w (.op (.const 8 0)) y (y.set 8 0) 1 :=
            (Exec.const (B := .standard) (fits_zero w)).within
          set y1 := y.set 8 0
          have a2 : ExecWithin (B :=
            .standard) w (.op (.const 7 0)) y1 (y1.set 7 0) 1 :=
            (Exec.const (B := .standard) (fits_zero w)).within
          set y2 := y1.set 7 0
          let InnerP : ℕ → Data 13 → Prop := fun j z ↦
            z.regs 0 = idxBase ∧
            z.regs 1 = qBase ∧
            z.regs 3 = outBase ∧
            z.regs 5 = n ∧
            z.regs 6 = i ∧
            z.regs 9 = lim ∧
            z.mem = y.mem ∧
            z.regs 8 =
              (((List.finRange n).take j).any fun c ↦ M.entry ⟨i,
                hilt⟩ c && v.getD c.val false).toNat
          have hinner := ExecWithin.loop_count (B := .standard) (w := w) (N := lim) (T := 14)
            (index := 7) (limit := 9)
            (body := .seq (.op (.bin .mul 10 6 5))
              (.seq (.op (.bin .add 10 10 7))
              (.seq (.op (.bin .add 10 10 0))
              (.seq (.op (.const 11 1))
              (.seq (.op (.bin .add 10 10 11))
              (.seq (.op (.load 10 10))
              (.seq (.op (.bin .add 12 1 7))
              (.seq (.op (.load 12 12))
              (.seq (.op (.bin .mul 10 10 12))
              (.seq (.branch (.eq 10 11)
                (.op (.const 8 1))
                (.op (.copy 8 8)))
              (.op (.bin .add 7 7 11))))))))))))
            InnerP
            (fun z hz ↦ hz.2.2.2.2.2.1)
            (fun z hz hjlt ↦ by
              obtain ⟨hz0, hz1, hz3, hz5, hz6, hz9, hzmem, hz8⟩ := hz
              set j := z.regs 7
              have hj_n : j < n := by omega
              have hj_v : j < v.length := by omega
              have hidx_lt : 1 + i * n + j < 1 + n * n := by
                have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hilt
                have : (i + 1) * n = i * n + n := by ring
                omega
              have hM_mem : z.mem (idxBase + (1 + i * n + j)) =
                  (M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩).toNat := by
                rw [hzmem, hy_fr _ (by
                  have := hd2.not_mem_right (a := idxBase + (1 + i * n + j))
                    ⟨Nat.le_add_right _ _, by omega⟩
                  rw [hAnsLen] at this; omega)]
                rw [hrep' _ (by rw [encBoolMatrix_length]; exact hidx_lt)]
                exact encBoolMatrix_getElem_entry M ⟨i, hilt⟩ ⟨j, hj_n⟩
              have hv_mem : z.mem (qBase + j) = (v.getD j false).toNat := by
                rw [hzmem, hy_fr _ (by
                  have := hd4.not_mem_right (a := qBase + j)
                    ⟨Nat.le_add_right _ _, by rw [hqLen]; omega⟩
                  rw [hAnsLen] at this; omega)]
                rw [hqmem j (by omega)]
                simp [encBoolVec_eq_map, List.getD_eq_getElem?_getD, hj_v]
              have hfit_m : Fits w (idxBase + (1 + i * n + j)) := hfit_idx.of_le (by omega)
              have hfit_q : Fits w (qBase + j) := hfit_qv.of_le (by omega)
              have b1 : ExecWithin (B := .standard) w (.op (.bin .mul 10 6 5))
                  z (z.set 10 (i * n)) 1 := by
                have h := (Exec.bin (w := w) (x := z) (f := .mul)
                  (d := 10) (i := 6) (j := 5)
                  (by simp only [BinOp.eval, hz6, hz5]; exact hfit_m.of_le (by omega))).within
                simpa only [BinOp.eval, hz6, hz5] using h
              set t1 := z.set 10 (i * n)
              have b2 : ExecWithin (B := .standard) w (.op (.bin .add 10 10 7))
                  t1 (t1.set 10 (i * n + j)) 1 := by
                have ht1_10 : t1.regs 10 = i * n := by simp [t1]
                have ht1_7 : t1.regs 7 = j := by simp [t1, j]
                have h := (Exec.bin (w := w) (x := t1) (f := .add)
                  (d := 10) (i := 10) (j := 7)
                  (by simp only [BinOp.eval, ht1_10, ht1_7]; exact hfit_m.of_le (by omega))).within
                simpa only [BinOp.eval, ht1_10, ht1_7] using h
              set t2 := t1.set 10 (i * n + j)
              have b3 : ExecWithin (B := .standard) w (.op (.bin .add 10 10 0))
                  t2 (t2.set 10 (i * n + j + idxBase)) 1 := by
                have ht2_10 : t2.regs 10 = i * n + j := by simp [t2]
                have ht2_0 : t2.regs 0 = idxBase := by simp [t2, t1, hz0]
                have h := (Exec.bin (w := w) (x := t2) (f := .add)
                  (d := 10) (i := 10) (j := 0)
                  (by simp only [BinOp.eval, ht2_10, ht2_0]; exact hfit_m.of_le (by omega))).within
                simpa only [BinOp.eval, ht2_10, ht2_0] using h
              set t3 := t2.set 10 (i * n + j + idxBase)
              have b4 : ExecWithin (B := .standard) w (.op (.const 11 1)) t3 (t3.set 11 1) 1 :=
                (Exec.const (B := .standard) hfit1).within
              set t4 := t3.set 11 1
              have b5 : ExecWithin (B := .standard) w (.op (.bin .add 10 10 11))
                  t4 (t4.set 10 (idxBase + (1 + i * n + j))) 1 := by
                have ht4_10 : t4.regs 10 = i * n + j + idxBase := by simp [t4, t3]
                have ht4_11 : t4.regs 11 = 1 := by simp [t4]
                have h := (Exec.bin (w := w) (x := t4) (f := .add)
                  (d := 10) (i := 10) (j := 11)
                  (by simp only [BinOp.eval, ht4_10, ht4_11]; exact hfit_m.of_le (by omega))).within
                have heq : i * n + j + idxBase + 1 = idxBase + (1 + i * n + j) := by omega
                simpa only [BinOp.eval, ht4_10, ht4_11, heq] using h
              set t5 := t4.set 10 (idxBase + (1 + i * n + j))
              have b6 : ExecWithin (B := .standard) w (.op (.load 10 10))
                  t5 (t5.set 10 (M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩).toNat) 1 := by
                have h := (Exec.load (B := .standard) (w := w) (x := t5)
                  (d := 10) (a := 10)).within
                have hm : t5.mem (idxBase + (1 + i * n + j)) =
                    (M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩).toNat := hM_mem
                simpa [t5, hm] using h
              set t6 := t5.set 10 (M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩).toNat
              have b7 : ExecWithin (B :=
                .standard) w (.op (.bin .add 12 1 7))
                  t6 (t6.set 12 (qBase + j)) 1 := by
                have ht6_1 : t6.regs 1 = qBase := by simp [t6, t5, t4, t3, t2, t1, hz1]
                have ht6_7 : t6.regs 7 = j := by simp [t6, t5, t4, t3, t2, t1, j]
                have h := (Exec.bin (w := w) (x := t6) (f := .add)
                  (d := 12) (i := 1) (j := 7)
                  (by simp only [BinOp.eval, ht6_1, ht6_7]; exact hfit_q)).within
                simpa only [BinOp.eval, ht6_1, ht6_7] using h
              set t7 := t6.set 12 (qBase + j)
              have b8 : ExecWithin (B := .standard) w (.op (.load 12 12))
                  t7 (t7.set 12 (v.getD j false).toNat) 1 := by
                have h := (Exec.load (B := .standard) (w := w) (x := t7)
                  (d := 12) (a := 12)).within
                have hm : t7.mem (qBase + j) = (v.getD j false).toNat := hv_mem
                simpa [t7, hm] using h
              set t8 := t7.set 12 (v.getD j false).toNat
              set bit : Bool := M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩ && v.getD j false
              have hprod : (M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩).toNat * (v.getD j false).toNat =
                  bit.toNat := by
                dsimp only [bit]
                cases M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩ <;> cases v.getD j false <;> rfl
              have b9 : ExecWithin (B := .standard) w (.op (.bin .mul 10 10 12))
                  t8 (t8.set 10 bit.toNat) 1 := by
                have ht8_10 : t8.regs 10 = (M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩).toNat := by
                  simp [t8, t7, t6]
                have ht8_12 : t8.regs 12 = (v.getD j false).toNat := by simp [t8]
                have h := (Exec.bin (w := w) (x := t8) (f := .mul)
                  (d := 10) (i := 10) (j := 12)
                  (by
                    simp only [BinOp.eval, ht8_10, ht8_12, hprod]
                    cases bit <;> exact hfit1.of_le (by simp))).within
                simpa only [BinOp.eval, ht8_10, ht8_12, hprod] using h
              set t9 := t8.set 10 bit.toNat
              have htake_j : (List.finRange n).take (j + 1) =
                  (List.finRange n).take j ++ [⟨j, hj_n⟩] := by
                rw [List.take_succ_eq_append_getElem (by simp [hj_n])]; simp
              have b10 : ExecWithin (B := .standard) w
                  (.branch (.eq 10 11)
                    (.op (.const 8 1))
                    (.op (.copy 8 8)))
                  t9 (t9.set 8
                    (((List.finRange n).take (j + 1)).any fun c ↦
                      M.entry ⟨i, hilt⟩ c && v.getD c.val false).toNat) 3 := by
                have ht9_10 : t9.regs 10 = bit.toNat := by simp [t9]
                have ht9_11 : t9.regs 11 = 1 := by simp [t9, t8, t7, t6, t5, t4]
                rcases Bool.eq_false_or_eq_true bit with hmv | hmv
                · have hc : (Cond.eq 10 11).Holds t9 := by
                    simp [Cond.Holds, ht9_10, ht9_11, hmv]
                  have h : ExecWithin (B := .standard) w (.op (.const 8 1))
                      t9 (t9.set 8 1) 1 := (Exec.const (B := .standard) hfit1).within
                  have heq : (((List.finRange n).take (j + 1)).any fun c ↦
                      M.entry ⟨i, hilt⟩ c && v.getD c.val false).toNat = 1 := by
                    rw [htake_j, List.any_append]
                    have : (M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩ && v.getD j false) = true := hmv
                    simp only [List.any_cons, List.any_nil, Bool.or_false, this, Bool.or_true,
                      Bool.toNat_true]
                  rw [heq]
                  exact (ExecWithin.branch_pos hc h).mono (by omega)
                · have hc : ¬(Cond.eq 10 11).Holds t9 := by
                    simp [Cond.Holds, ht9_10, ht9_11, hmv]
                  have h := (Exec.copy (B := .standard) (w := w) (x := t9)
                    (d := 8) (s := 8)).within
                  have ht9_8 : t9.regs 8 = z.regs 8 := by
                    simp [t9, t8, t7, t6, t5, t4, t3, t2, t1]
                  have heq : (((List.finRange n).take (j + 1)).any fun c ↦
                      M.entry ⟨i, hilt⟩ c && v.getD c.val false).toNat = z.regs 8 := by
                    rw [htake_j, List.any_append, hz8]
                    have : (M.entry ⟨i, hilt⟩ ⟨j, hj_n⟩ && v.getD j false) = false := hmv
                    simp only [List.any_cons, List.any_nil, Bool.or_false, this]
                  rw [heq]
                  exact (ExecWithin.branch_neg hc (by simpa only [ht9_8] using h)).mono (by omega)
              set t10 := t9.set 8
                (((List.finRange n).take (j + 1)).any fun c ↦
                  M.entry ⟨i, hilt⟩ c && v.getD c.val false).toNat
              have b11 : ExecWithin (B :=
                .standard) w (.op (.bin .add 7 7 11))
                  t10 (t10.set 7 (j + 1)) 1 := by
                have ht10_7 : t10.regs 7 = j := by
                  simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, j]
                have ht10_11 : t10.regs 11 = 1 := by simp [t10, t9, t8, t7, t6, t5, t4]
                have h := (Exec.bin (w := w) (x := t10) (f := .add)
                  (d := 7) (i := 7) (j := 11)
                  (by simp only [BinOp.eval, ht10_7, ht10_11]; exact hfit.of_le (by omega))).within
                simpa only [BinOp.eval, ht10_7, ht10_11] using h
              set t11 := t10.set 7 (j + 1)
              have hstep_exec :=
                b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq (b7.seq (b8.seq (b9.seq
                  (b10.seq b11)))))))))
              exact ⟨t11, hstep_exec.mono (by omega),
                ⟨by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hz0],
                  by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hz1],
                  by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hz3],
                  by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hz5],
                  by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hz6],
                  by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hz9],
                  hzmem, by simp [t11, t10]⟩,
                by simp [t11]⟩)
            (x := y2) (by simp [y2])
            ⟨by simp [y2, y1, hy0], by simp [y2, y1, hy1], by simp [y2, y1, hy3],
              by simp [y2, y1, hy5], by simp [y2, y1, i], by simp [y2, y1, hy9], rfl, by simp [y2,
                y1]⟩
          obtain ⟨y3, hy3_exec, ⟨h3_0, h3_1, h3_3, h3_5, h3_6, h3_9, h3_mem, h3_8⟩, _⟩ := hinner
          -- Note `take lim` equals full `finRange n` because for `c ≥ lim = min v.length n`,
          -- `v.getD c false = false`!
          have hacc_eq : y3.regs 8 =
              (boolMatVecMul M.entry (fun j ↦ v.getD j.val false) ⟨i, hilt⟩).toNat := by
            rw [h3_8]; congr 1
            apply Bool.eq_iff_iff.mpr
            rw [boolMatVecMul_eq_true_iff]
            simp only [List.any_eq_true, Bool.and_eq_true]
            constructor
            · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
            · rintro ⟨c, hM, hv⟩
              refine ⟨c, ?_, hM, hv⟩
              have hc_v : c.val < v.length := by
                by_contra hge
                have hnone : v[c.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                simp [List.getD_eq_getElem?_getD, hnone] at hv
              have hc_lim : c.val < lim := by omega
              rw [List.mem_iff_getElem]
              exact ⟨c.val, by simp [n]; omega, by simp [List.getElem_take]⟩
          have a3 : ExecWithin (B := .standard) w (.op (.bin .add 10 3 6))
              y3 (y3.set 10 (outBase + i)) 1 := by
            have h := (Exec.bin (w := w) (x := y3) (f := .add)
              (d := 10) (i := 3) (j := 6)
              (by simp only [BinOp.eval, h3_3, h3_6]; exact hfit_out.of_le (by omega))).within
            simpa only [BinOp.eval, h3_3, h3_6] using h
          set y4 := y3.set 10 (outBase + i)
          have a4 : ExecWithin (B := .standard) w (.op (.store 10 8))
              y4 (y4.write (outBase + i)
                (boolMatVecMul M.entry (fun j ↦ v.getD j.val false) ⟨i, hilt⟩).toNat) 1 := by
            have h := (Exec.store (B := .standard) (w := w) (x := y4)
              (a := 10) (s := 8)).within
            simpa [y4, hacc_eq] using h
          set y5 := y4.write (outBase + i)
            (boolMatVecMul M.entry (fun j ↦ v.getD j.val false) ⟨i, hilt⟩).toNat
          have a5 : ExecWithin (B := .standard) w (.op (.const 11 1)) y5 (y5.set 11 1) 1 :=
            (Exec.const (B := .standard) hfit1).within
          set y6 := y5.set 11 1
          have a6 : ExecWithin (B := .standard) w (.op (.bin .add 6 6 11))
              y6 (y6.set 6 (i + 1)) 1 := by
            have hy6_6 : y6.regs 6 = i := by simp [y6, y5, y4, h3_6]
            have hy6_11 : y6.regs 11 = 1 := by simp [y6]
            have h := (Exec.bin (w := w) (x := y6) (f := .add)
              (d := 6) (i := 6) (j := 11)
              (by simp only [BinOp.eval, hy6_6, hy6_11]; exact hfit_out.of_le (by omega))).within
            simpa only [BinOp.eval, hy6_6, hy6_11] using h
          set y7 := y6.set 6 (i + 1)
          have hlim_le : lim ≤ n := Nat.min_le_right _ _
          have hinner_bd : (lim - 0) * (14 + 2) + 2 ≤ n * 18 + 2 := by
            simp only [Nat.sub_zero]; omega
          refine ⟨y7, (a1.seq (a2.seq (hy3_exec.seq (a3.seq (a4.seq (a5.seq a6)))))).mono
            (by simp [y2]; omega),
            ⟨by simp [y7, y6, y5, y4, h3_0], by simp [y7, y6, y5, y4, h3_1],
              by simp [y7, y6, y5, y4, h3_3], by simp [y7, y6, y5, y4, h3_5],
              by simp [y7, y6, y5, y4, h3_9], by omega, ?_, ?_⟩,
            by simp [y7]⟩
          · intro r hr hrn
            change Function.update y3.mem (outBase + i) _ (outBase + r) = _
            by_cases hri : r = i
            · subst hri; rw [Function.update_self]
            · rw [Function.update_of_ne (by omega), h3_mem]
              exact hy_wr r (by omega) hrn
          · intro a ha
            change Function.update y3.mem (outBase + i) _ a = x.mem a
            rw [Function.update_of_ne (by omega), h3_mem]
            exact hy_fr a (by omega))
        (x := z4) (by simp [z4])
        ⟨by simp [z4, z3, z2, z1, hr0'], by simp [z4, z3, z2, z1, hr1'],
          by simp [z4, z3, z2, z1, hr3'], by simp [z4, z3, z2, z1],
          by simp [z4, z3], Nat.zero_le n, fun r hr _ ↦ absurd hr (Nat.not_lt_zero _),
          fun _ _ ↦ rfl⟩
      obtain ⟨yFin, hyFin_exec, ⟨_, _, _, _, _, _, hy_wr, hy_fr⟩, _⟩ := houter
      refine ⟨yFin, (s1.seq (s2.seq (s3.seq (s4.seq hyFin_exec)))).mono (by
          have hz4_r6 : z4.regs 6 = 0 := by simp [z4]
          rw [hz4_r6, Nat.sub_zero, show n * 18 + 10 + 2 = n * 18 + 12 by omega]
          omega),
        ?_, ?_, ?_⟩
      · intro r hr
        rw [hAnsLen] at hr
        rw [hy_wr r hr hr]
        simp [encBoolVec_eq_map, omvAnswer_eq_map]
      · refine hrep'.of_eq_on fun a ha1 ha2 ↦ ?_
        rw [encBoolMatrix_length] at ha2
        exact hy_fr a (by
          have := hd2.not_mem_right ⟨ha1, ha2⟩
          rw [hAnsLen] at this; omega)
      · intro a _ ha_out _
        exact hy_fr a (by omega) }

end Papers.arxiv_2607_08566

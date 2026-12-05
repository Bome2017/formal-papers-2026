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

public import Papers.arxiv_2607_08566.OMvBuilder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Theorem 16 (Active-Prefix Lower Bound under OMv)

This module completes **Section 4.3** (`main.tex:453-506`) of Estéban Gabory, *Algorithms and
Indexing Lower Bounds for Variable String Matching* (`arXiv:2607.08566`):

* `omvIndexOfAP`: constructs a genuine, uniform, strictly online `WordRAMOnlineIndex` for **OMv**
  from any `WordRAMOnlineIndex` for **Active-Prefix** using `writeAPTextCode`, `copyRangeCode`,
  and `zeroRangeCode`.
* **Theorem 16** (`theorem_ap_omv_lower_bound` and `theorem_ap_omv_lower_bound_bare`,
  `main.tex:471-506`): under `OMvConjecture` (**Conjecture 15**), no Word-RAM online index
  preprocesses `(P, S)` in `poly(N + m)` time and answers active-prefix queries in
  `O(m^{2 - ε})` time for any `ε > 0`.

## Main definitions

* `Papers.arxiv_2607_08566.omvIndexOfAP`: verified Word-RAM online OMv index built from an
  Active-Prefix index.

## Main results

* `Papers.arxiv_2607_08566.theorem_ap_omv_lower_bound`: **Theorem 16** (`main.tex:471-506`).
* `Papers.arxiv_2607_08566.theorem_ap_omv_lower_bound_bare`: bare-exponent form (`O(m^{2 - ε})`).

## References

* E. Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  `arXiv:2607.08566`, Section 4.3.
* M. Henzinger, S. Krinninger, D. Nanongkai, and T. Saranurak, *Unifying and strengthening
  hardness for dynamic problems via the online matrix-vector multiplication conjecture*,
  STOC 2015.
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

private def omvQueryStep1 (rQ : ℕ) (hrQ : 11 ≤ rQ) : Code .standard rQ :=
  let fCopy : Fin 6 → Fin rQ := fun i ↦ ⟨5 + i.val, by omega⟩
  .seq (.op (.copy ⟨5, by omega⟩ ⟨1, by omega⟩))
  (.seq (.op (.copy ⟨6, by omega⟩ ⟨4, by omega⟩))
  (.seq (.op (.load ⟨7, by omega⟩ ⟨0, by omega⟩))
  (.seq (.branch (.lt ⟨2, by omega⟩ ⟨7, by omega⟩)
    (.op (.copy ⟨7, by omega⟩ ⟨2, by omega⟩))
    (.op (.copy ⟨7, by omega⟩ ⟨7, by omega⟩)))
        (copyRangeCode.rename fCopy))))

private def omvQueryStep2 (rQ : ℕ) (hrQ : 11 ≤ rQ) : Code .standard rQ :=
  let fZero : Fin 5 → Fin rQ := fun i ↦ ⟨5 + i.val, by omega⟩
  .seq (.op (.bin .add ⟨5, by omega⟩ ⟨4, by omega⟩ ⟨7, by omega⟩))
  (.seq (.op (.load ⟨8, by omega⟩ ⟨0, by omega⟩))
  (.seq (.op (.bin .add ⟨9, by omega⟩ ⟨8, by omega⟩ ⟨8, by omega⟩))
  (.seq (.op (.const ⟨10, by omega⟩ 1))
  (.seq (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩))
  (.seq (.op (.bin .sub ⟨6, by omega⟩ ⟨9, by omega⟩ ⟨7, by omega⟩))
        (zeroRangeCode.rename fZero))))))

private def omvQueryStep3 (rQuery : ℕ) (hr : 5 ≤ rQuery) (qCode : Code .standard rQuery) :
    Code .standard (11 + rQuery) :=
  let fQuery : Fin rQuery → Fin (11 + rQuery) := fun i ↦ ⟨11 + i.val, by omega⟩
  .seq (.op (.const ⟨8, by omega⟩ 1))
  (.seq (.op (.bin .add ⟨9, by omega⟩ ⟨0, by omega⟩ ⟨8, by omega⟩))
  (.seq (.op (.load (fQuery ⟨0, by omega⟩) ⟨9, by omega⟩))
  (.seq (.op (.copy (fQuery ⟨1, by omega⟩) ⟨4, by omega⟩))
  (.seq (.op (.load ⟨7, by omega⟩ ⟨0, by omega⟩))
  (.seq (.op (.bin .add ⟨9, by omega⟩ ⟨7, by omega⟩ ⟨7, by omega⟩))
  (.seq (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨8, by omega⟩))
  (.seq (.op (.copy (fQuery ⟨2, by omega⟩) ⟨9, by omega⟩))
  (.seq (.op (.bin .add ⟨10, by omega⟩ ⟨4, by omega⟩ ⟨9, by omega⟩))
  (.seq (.op (.copy (fQuery ⟨3, by omega⟩) ⟨10, by omega⟩))
  (.seq (.op (.bin .add ⟨10, by omega⟩ ⟨10, by omega⟩ ⟨9, by omega⟩))
  (.seq (.op (.copy (fQuery ⟨4, by omega⟩) ⟨10, by omega⟩))
        (qCode.rename fQuery))))))))))))

private def omvQueryStep4 (rQ : ℕ) (hrQ : 11 ≤ rQ) : Code .standard rQ :=
  let fCopy : Fin 6 → Fin rQ := fun i ↦ ⟨5 + i.val, by omega⟩
  .seq (.op (.load ⟨7, by omega⟩ ⟨0, by omega⟩))
  (.seq (.op (.bin .add ⟨9, by omega⟩ ⟨7, by omega⟩ ⟨7, by omega⟩))
  (.seq (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨7, by omega⟩))
  (.seq (.op (.const ⟨10, by omega⟩ 2))
  (.seq (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩))
  (.seq (.op (.bin .add ⟨5, by omega⟩ ⟨4, by omega⟩ ⟨9, by omega⟩))
  (.seq (.op (.copy ⟨6, by omega⟩ ⟨3, by omega⟩))
        (copyRangeCode.rename fCopy)))))))

private theorem omvQueryStep1_exec {rQ : ℕ} (hrQ : 11 ≤ rQ) {w idxBase qBase qLen outBase workBase
    n : ℕ} {x : Data rQ}
    (hr0 : x.regs ⟨0, by omega⟩ = idxBase) (hr1 : x.regs ⟨1, by omega⟩ = qBase)
    (hr2 : x.regs ⟨2, by omega⟩ = qLen) (hr3 : x.regs ⟨3, by omega⟩ = outBase)
    (hr4 : x.regs ⟨4, by omega⟩ = workBase) (hmn : x.mem idxBase = n)
    (hdisj : MemDisjoint qBase (min qLen n) workBase (min qLen n))
    (hfit_q : Fits w (qBase + min qLen n)) (hfit_w : Fits w (workBase + min qLen n))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w (omvQueryStep1 rQ hrQ) x y (min qLen n * 8 + 10) ∧
      y.regs ⟨0, by omega⟩ = idxBase ∧ y.regs ⟨3, by omega⟩ = outBase ∧
      y.regs ⟨4, by omega⟩ = workBase ∧ y.regs ⟨7, by omega⟩ = min qLen n ∧
      (∀ i < min qLen n, y.mem (workBase + i) = x.mem (qBase + i)) ∧
      (∀ a, ¬(workBase ≤ a ∧ a < workBase + min qLen n) → y.mem a = x.mem a) := by
  set k := min qLen n
  let fCopy : Fin 6 → Fin rQ := fun i ↦ ⟨5 + i.val, by omega⟩
  have hfInj : fCopy.Injective := fun a b h ↦ Fin.ext (by
    have h' := congrArg Fin.val h; simp only [fCopy, Nat.add_left_cancel_iff] at h'; exact h')
  have c1 : ExecWithin (B := .standard) w (.op (.copy ⟨5, by omega⟩ ⟨1, by omega⟩))
      x (x.set ⟨5, by omega⟩ qBase) 1 := by
    simpa [hr1] using (Exec.copy (B := .standard) (w := w) (x := x)
      (d := ⟨5, by omega⟩) (s := ⟨1, by omega⟩)).within
  set z1 := x.set ⟨5, by omega⟩ qBase
  have c2 : ExecWithin (B := .standard) w (.op (.copy ⟨6, by omega⟩ ⟨4, by omega⟩))
      z1 (z1.set ⟨6, by omega⟩ workBase) 1 := by
    have h := (Exec.copy (B := .standard) (w := w) (x := z1)
      (d := ⟨6, by omega⟩) (s := ⟨4, by omega⟩)).within
    simpa [z1, Data.set, Function.update, Fin.ext_iff, hr4] using h
  set z2 := z1.set ⟨6, by omega⟩ workBase
  have c3 : ExecWithin (B := .standard) w (.op (.load ⟨7, by omega⟩ ⟨0, by omega⟩))
      z2 (z2.set ⟨7, by omega⟩ n) 1 := by
    have h := (Exec.load (B := .standard) (w := w) (x := z2)
      (d := ⟨7, by omega⟩) (a := ⟨0, by omega⟩)).within
    have hz2_0 : z2.regs ⟨0, by omega⟩ = idxBase := by
      simp [z2, z1, Data.set, Function.update, Fin.ext_iff, hr0]
    simpa [hz2_0, z2, z1, hmn] using h
  set z3 := z2.set ⟨7, by omega⟩ n
  have hz3_2 : z3.regs ⟨2, by omega⟩ = qLen := by
    simp [z3, z2, z1, Data.set, Function.update, Fin.ext_iff, hr2]
  have hz3_7 : z3.regs ⟨7, by omega⟩ = n := by simp [z3]
  have c4 : ExecWithin (B := .standard) w
      (.branch (.lt ⟨2, by omega⟩ ⟨7, by omega⟩)
        (.op (.copy ⟨7, by omega⟩ ⟨2, by omega⟩))
        (.op (.copy ⟨7, by omega⟩ ⟨7, by omega⟩)))
      z3 (z3.set ⟨7, by omega⟩ k) 3 := by
    by_cases hlt : qLen < n
    · have hc : (Cond.lt ⟨2, by omega⟩ ⟨7, by omega⟩).Holds z3 := by
        simp [Cond.Holds, hz3_2, hz3_7, hlt]
      have hmin : k = qLen := Nat.min_eq_left hlt.le
      have h : ExecWithin (B := .standard) w (.op (.copy ⟨7, by omega⟩ ⟨2, by omega⟩))
          z3 (z3.set ⟨7, by omega⟩ k) 1 := by
        simpa [hz3_2, hmin] using (Exec.copy (B := .standard) (w := w) (x := z3)
          (d := ⟨7, by omega⟩) (s := ⟨2, by omega⟩)).within
      exact (ExecWithin.branch_pos hc h).mono (by omega)
    · have hc : ¬(Cond.lt ⟨2, by omega⟩ ⟨7, by omega⟩).Holds z3 := by
        simp [Cond.Holds, hz3_2, hz3_7, hlt]
      have hmin : k = n := Nat.min_eq_right (by omega)
      have h : ExecWithin (B := .standard) w (.op (.copy ⟨7, by omega⟩ ⟨7, by omega⟩))
          z3 (z3.set ⟨7, by omega⟩ k) 1 := by
        simpa [hz3_7, hmin] using (Exec.copy (B := .standard) (w := w) (x := z3)
          (d := ⟨7, by omega⟩) (s := ⟨7, by omega⟩)).within
      exact (ExecWithin.branch_neg hc h).mono (by omega)
  set z4 := z3.set ⟨7, by omega⟩ k
  obtain ⟨y, hy_exec, ⟨hy_wr, hy_fr, _, _, hy_r7'⟩, hy_reg⟩ :=
    ExecWithin.rename_post hfInj
      (copyRangeCode_exec (w := w) (src := qBase) (dst := workBase) (len := k)
        (x := z4.comap fCopy)
        (by simp [Data.comap, fCopy, z4, z3, z2, z1, Data.set, Function.update, Fin.ext_iff])
        (by simp [Data.comap, fCopy, z4, z3, z2, Data.set, Function.update, Fin.ext_iff])
        (by simp [Data.comap, fCopy, z4])
        hdisj hfit_q hfit_w hfit1)
  have hnot_f : ∀ i : Fin rQ, i.val < 5 → ∀ j : Fin 6, fCopy j ≠ i := by
    intro i hi j h; have := congrArg Fin.val h; simp [fCopy] at this; omega
  refine ⟨y, (c1.seq (c2.seq (c3.seq (c4.seq hy_exec)))).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy_reg ⟨0, by omega⟩ (hnot_f _ (by simp))]
    simp [z4, z3, z2, z1, Data.set, Function.update, Fin.ext_iff, hr0]
  · rw [hy_reg ⟨3, by omega⟩ (hnot_f _ (by simp))]
    simp [z4, z3, z2, z1, Data.set, Function.update, Fin.ext_iff, hr3]
  · rw [hy_reg ⟨4, by omega⟩ (hnot_f _ (by simp))]
    simp [z4, z3, z2, z1, Data.set, Function.update, Fin.ext_iff, hr4]
  · simpa [Data.comap, fCopy] using hy_r7'
  · intro i hi; simpa [Data.comap_mem, z4, z3, z2, z1] using hy_wr i hi
  · intro a ha; simpa [Data.comap_mem, z4, z3, z2, z1] using hy_fr a ha

private theorem omvQueryStep2_exec {rQ : ℕ} (hrQ : 11 ≤ rQ) {w idxBase outBase workBase n k : ℕ}
    {x : Data rQ} (hk : k ≤ n)
    (hr0 : x.regs ⟨0, by omega⟩ = idxBase) (hr3 : x.regs ⟨3, by omega⟩ = outBase)
    (hr4 : x.regs ⟨4, by omega⟩ = workBase) (hr7 : x.regs ⟨7, by omega⟩ = k)
    (hmn : x.mem idxBase = n)
    (hfit_w : Fits w (workBase + (2 * n + 1))) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w (omvQueryStep2 rQ hrQ) x y ((2 * n + 1 - k) * 6 + 10) ∧
      y.regs ⟨0, by omega⟩ = idxBase ∧ y.regs ⟨3, by omega⟩ = outBase ∧
      y.regs ⟨4, by omega⟩ = workBase ∧
      (∀ i < 2 * n + 1 - k, y.mem (workBase + k + i) = 0) ∧
      (∀ a, ¬(workBase + k ≤ a ∧ a < workBase + (2 * n + 1)) → y.mem a = x.mem a) := by
  let fZero : Fin 5 → Fin rQ := fun i ↦ ⟨5 + i.val, by omega⟩
  have hfInj : fZero.Injective := fun a b h ↦ Fin.ext (by
    have h' := congrArg Fin.val h; simp only [fZero, Nat.add_left_cancel_iff] at h'; exact h')
  have d1 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨5, by omega⟩ ⟨4, by omega⟩ ⟨7, by omega⟩))
      x (x.set ⟨5, by omega⟩ (workBase + k)) 1 := by
    have h := (Exec.bin (w := w) (x := x) (f := .add)
      (d := ⟨5, by omega⟩) (i := ⟨4, by omega⟩) (j := ⟨7, by omega⟩)
      (by simp only [BinOp.eval, hr4, hr7]; exact hfit_w.of_le (by omega))).within
    simpa only [BinOp.eval, hr4, hr7] using h
  set w1 := x.set ⟨5, by omega⟩ (workBase + k)
  have d2 : ExecWithin (B := .standard) w (.op (.load ⟨8, by omega⟩ ⟨0, by omega⟩))
      w1 (w1.set ⟨8, by omega⟩ n) 1 := by
    have h := (Exec.load (B := .standard) (w := w) (x := w1)
      (d := ⟨8, by omega⟩) (a := ⟨0, by omega⟩)).within
    simpa [w1, Data.set, Function.update, Fin.ext_iff, hr0, hmn] using h
  set w2 := w1.set ⟨8, by omega⟩ n
  have d3 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨9, by omega⟩ ⟨8, by omega⟩ ⟨8, by omega⟩))
      w2 (w2.set ⟨9, by omega⟩ (n + n)) 1 := by
    have h := (Exec.bin (w := w) (x := w2) (f := .add)
      (d := ⟨9, by omega⟩) (i := ⟨8, by omega⟩) (j := ⟨8, by omega⟩)
      (by
        simp only [BinOp.eval, w2, Data.set, Function.update_self]
        exact hfit_w.of_le (by omega))).within
    simpa [BinOp.eval, w2] using h
  set w3 := w2.set ⟨9, by omega⟩ (n + n)
  have d4 : ExecWithin (B := .standard) w (.op (.const ⟨10, by omega⟩ 1))
      w3 (w3.set ⟨10, by omega⟩ 1) 1 :=
    (Exec.const (B := .standard) hfit1).within
  set w4 := w3.set ⟨10, by omega⟩ 1
  have d5 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩))
      w4 (w4.set ⟨9, by omega⟩ (2 * n + 1)) 1 := by
    have hw4_9 : w4.regs ⟨9, by omega⟩ = n + n := by
      simp [w4, w3, Data.set, Function.update, Fin.ext_iff]
    have hw4_10 : w4.regs ⟨10, by omega⟩ = 1 := by simp [w4]
    have h := (Exec.bin (w := w) (x := w4) (f := .add)
      (d := ⟨9, by omega⟩) (i := ⟨9, by omega⟩) (j := ⟨10, by omega⟩)
      (by simp only [BinOp.eval, hw4_9, hw4_10]; exact hfit_w.of_le (by omega))).within
    have heq : n + n + 1 = 2 * n + 1 := by omega
    simpa only [BinOp.eval, hw4_9, hw4_10, heq] using h
  set w5 := w4.set ⟨9, by omega⟩ (2 * n + 1)
  have d6 : ExecWithin (B := .standard) w
      (.op (.bin .sub ⟨6, by omega⟩ ⟨9, by omega⟩ ⟨7, by omega⟩))
      w5 (w5.set ⟨6, by omega⟩ (2 * n + 1 - k)) 1 := by
    have hw5_7 : w5.regs ⟨7, by omega⟩ = k := by
      simp [w5, w4, w3, w2, w1, Data.set, Function.update, Fin.ext_iff, hr7]
    have hw5_9 : w5.regs ⟨9, by omega⟩ = 2 * n + 1 := by simp [w5]
    have h := (Exec.bin (w := w) (x := w5) (f := .sub)
      (d := ⟨6, by omega⟩) (i := ⟨9, by omega⟩) (j := ⟨7, by omega⟩)
      (by simp only [BinOp.eval, hw5_7, hw5_9]; exact hfit_w.of_le (by omega))).within
    simpa only [BinOp.eval, hw5_7, hw5_9] using h
  set w6 := w5.set ⟨6, by omega⟩ (2 * n + 1 - k)
  obtain ⟨y, hy_exec, ⟨hy_wr, hy_fr, _, _⟩, hy_reg⟩ :=
    ExecWithin.rename_post hfInj
      (zeroRangeCode_exec (w := w) (dst := workBase + k) (len := 2 * n + 1 - k)
        (x := w6.comap fZero)
        (by
          simp [Data.comap, fZero, w6, w5, w4, w3, w2, w1, Data.set, Function.update, Fin.ext_iff])
        (by simp [Data.comap, fZero, w6])
        (hfit_w.of_le (by omega)) hfit1)
  have hnot_f : ∀ i : Fin rQ, i.val < 5 → ∀ j : Fin 5, fZero j ≠ i := by
    intro i hi j h; have := congrArg Fin.val h; simp [fZero] at this; omega
  refine ⟨y, (d1.seq (d2.seq (d3.seq (d4.seq (d5.seq (d6.seq hy_exec)))))).mono (by omega),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy_reg ⟨0, by omega⟩ (hnot_f _ (by simp))]
    simp [w6, w5, w4, w3, w2, w1, Data.set, Function.update, Fin.ext_iff, hr0]
  · rw [hy_reg ⟨3, by omega⟩ (hnot_f _ (by simp))]
    simp [w6, w5, w4, w3, w2, w1, Data.set, Function.update, Fin.ext_iff, hr3]
  · rw [hy_reg ⟨4, by omega⟩ (hnot_f _ (by simp))]
    simp [w6, w5, w4, w3, w2, w1, Data.set, Function.update, Fin.ext_iff, hr4]
  · intro i hi; simpa [Data.comap_mem] using hy_wr i hi
  · intro a ha
    have ha' : ¬(workBase + k ≤ a ∧ a < workBase + k + (2 * n + 1 - k)) := by omega
    simpa [Data.comap_mem, w6, w5, w4, w3, w2, w1] using hy_fr a ha'

private theorem omvQueryStep3_exec {tPrepAP : APText → ℕ} {tQueryAP : APText → List Bool → ℕ}
    (idxAP : WordRAMOnlineIndex APText (List Bool) (List Bool)
      (fun T U ↦ activePrefix T.pat T.strs U) encAPText encBoolVec encBoolVec tPrepAP tQueryAP)
    {M : OMvMatrix} {v : List Bool} {w idxBase outBase workBase : ℕ}
    {x : Data (11 + idxAP.rQuery)}
    (hr0 : x.regs ⟨0, by omega⟩ = idxBase) (hr3 : x.regs ⟨3, by omega⟩ = outBase)
    (hr4 : x.regs ⟨4, by omega⟩ = workBase)
    (hmn : x.mem idxBase = M.dim)
    (hminner : x.mem (idxBase + 1) = idxBase + 2 + (encAPText (omvToAPText M)).length)
    (hrep : (omvToAPText M, idxBase + 2 + (encAPText (omvToAPText M)).length, x.mem) ∈ idxAP.rep)
    (hU : MemHolds x.mem workBase (encBoolVec (omvToAPQuery M.dim v)))
    (hd_in_q : MemDisjoint (idxBase + 2 + (encAPText (omvToAPText M)).length)
      (idxAP.idxSpace (omvToAPText M)) workBase (encBoolVec (omvToAPQuery M.dim v)).length)
    (hd_in_o : MemDisjoint (idxBase + 2 + (encAPText (omvToAPText M)).length)
      (idxAP.idxSpace (omvToAPText M)) (workBase + (2 * M.dim + 1))
      (encBoolVec (activePrefix (omvToAPText M).pat (omvToAPText M).strs
        (omvToAPQuery M.dim v))).length)
    (hd_in_w : MemDisjoint (idxBase + 2 + (encAPText (omvToAPText M)).length)
      (idxAP.idxSpace (omvToAPText M)) (workBase + 2 * (2 * M.dim + 1))
      (idxAP.workSpace (omvToAPText M) (omvToAPQuery M.dim v)))
    (hfit_idx1 : Fits w (idxBase + 1))
    (hfit_w2 : Fits w (workBase + 2 * (2 * M.dim + 1)))
    (hfit_ap : Fits w (max (max
      (idxBase + 2 + (encAPText (omvToAPText M)).length + idxAP.idxSpace (omvToAPText M))
      (workBase + (encBoolVec (omvToAPQuery M.dim v)).length))
      (max (workBase + (2 * M.dim + 1) +
        (encBoolVec (activePrefix (omvToAPText M).pat (omvToAPText M).strs
          (omvToAPQuery M.dim v))).length)
      (workBase + 2 * (2 * M.dim + 1) +
        idxAP.workSpace (omvToAPText M) (omvToAPQuery M.dim v))) +
      idxAP.queryWordBound (omvToAPText M) (omvToAPQuery M.dim v) + 1))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w (omvQueryStep3 idxAP.rQuery idxAP.hrQuery idxAP.queryCode) x y
        (tQueryAP (omvToAPText M) (omvToAPQuery M.dim v) + 12) ∧
      y.regs ⟨0, by omega⟩ = idxBase ∧ y.regs ⟨3, by omega⟩ = outBase ∧
      y.regs ⟨4, by omega⟩ = workBase ∧
      MemHolds y.mem (workBase + (2 * M.dim + 1))
        (encBoolVec (activePrefix (omvToAPText M).pat (omvToAPText M).strs
          (omvToAPQuery M.dim v))) ∧
      (omvToAPText M, idxBase + 2 + (encAPText (omvToAPText M)).length, y.mem) ∈ idxAP.rep ∧
      (∀ a, ¬(idxBase + 2 + (encAPText (omvToAPText M)).length ≤ a ∧
            a < idxBase + 2 + (encAPText (omvToAPText M)).length +
              idxAP.idxSpace (omvToAPText M)) →
        ¬(workBase + (2 * M.dim + 1) ≤ a ∧
            a < workBase + (2 * M.dim + 1) + (2 * M.dim + 1)) →
        ¬(workBase + 2 * (2 * M.dim + 1) ≤ a ∧
            a < workBase + 2 * (2 * M.dim + 1) +
              idxAP.workSpace (omvToAPText M) (omvToAPQuery M.dim v)) →
        y.mem a = x.mem a) := by
  have hrQ := idxAP.hrQuery
  set n := M.dim
  set T := omvToAPText M
  set U := omvToAPQuery n v
  set V := activePrefix T.pat T.strs U
  set innerIdx := idxBase + 2 + (encAPText T).length
  have hULen : (encBoolVec U).length = 2 * n + 1 := by
    simp [encBoolVec_eq_map, U, omvToAPQuery_length]
  have hVLen : (encBoolVec V).length = 2 * n + 1 := by
    simp [encBoolVec_eq_map, V, activePrefix_length, T, omvToAPText_pat, apPattern_length, n]
  let fQuery : Fin idxAP.rQuery → Fin (11 + idxAP.rQuery) := fun i ↦ ⟨11 + i.val, by omega⟩
  have hfInj : fQuery.Injective := fun a b h ↦ Fin.ext (by
    have h' := congrArg Fin.val h; simp only [fQuery, Nat.add_left_cancel_iff] at h'; exact h')
  have hr0' : x.regs 0 = idxBase := hr0
  have e1 : ExecWithin (B := .standard) w (.op (.const ⟨8, by omega⟩ 1))
      x (x.set ⟨8, by omega⟩ 1) 1 :=
    (Exec.const (B := .standard) hfit1).within
  set u1 := x.set ⟨8, by omega⟩ 1
  have e2 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨9, by omega⟩ ⟨0, by omega⟩ ⟨8, by omega⟩))
      u1 (u1.set ⟨9, by omega⟩ (idxBase + 1)) 1 := by
    have hu1_0 : u1.regs ⟨0, by omega⟩ = idxBase := by
      simp [u1, Data.set, Function.update, Fin.ext_iff, hr0']
    have hu1_8 : u1.regs ⟨8, by omega⟩ = 1 := by simp [u1]
    have h := (Exec.bin (w := w) (x := u1) (f := .add)
      (d := ⟨9, by omega⟩) (i := ⟨0, by omega⟩) (j := ⟨8, by omega⟩)
      (by simp only [BinOp.eval, hu1_0, hu1_8]; exact hfit_idx1)).within
    simpa only [BinOp.eval, hu1_0, hu1_8] using h
  set u2 := u1.set ⟨9, by omega⟩ (idxBase + 1)
  have e3 : ExecWithin (B := .standard) w (.op (.load (fQuery ⟨0, by omega⟩) ⟨9, by omega⟩))
      u2 (u2.set (fQuery ⟨0, by omega⟩) innerIdx) 1 := by
    have h := (Exec.load (B := .standard) (w := w) (x := u2)
      (d := fQuery ⟨0, by omega⟩) (a := ⟨9, by omega⟩)).within
    simpa [u2, u1, hminner] using h
  set u3 := u2.set (fQuery ⟨0, by omega⟩) innerIdx
  have e4 : ExecWithin (B := .standard) w (.op (.copy (fQuery ⟨1, by omega⟩) ⟨4, by omega⟩))
      u3 (u3.set (fQuery ⟨1, by omega⟩) workBase) 1 := by
    have h := (Exec.copy (B := .standard) (w := w) (x := u3)
      (d := fQuery ⟨1, by omega⟩) (s := ⟨4, by omega⟩)).within
    simpa [u3, u2, u1, fQuery, Data.set, Function.update, Fin.ext_iff, hr4] using h
  set u4 := u3.set (fQuery ⟨1, by omega⟩) workBase
  have e5 : ExecWithin (B := .standard) w (.op (.load ⟨7, by omega⟩ ⟨0, by omega⟩))
      u4 (u4.set ⟨7, by omega⟩ n) 1 := by
    have h := (Exec.load (B := .standard) (w := w) (x := u4)
      (d := ⟨7, by omega⟩) (a := ⟨0, by omega⟩)).within
    simpa [u4, u3, u2, u1, fQuery, Data.set, Function.update, Fin.ext_iff, hr0', hmn] using h
  set u5 := u4.set ⟨7, by omega⟩ n
  have e6 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨9, by omega⟩ ⟨7, by omega⟩ ⟨7, by omega⟩))
      u5 (u5.set ⟨9, by omega⟩ (n + n)) 1 := by
    have hu5_7 : u5.regs ⟨7, by omega⟩ = n := by simp [u5]
    have h := (Exec.bin (w := w) (x := u5) (f := .add)
      (d := ⟨9, by omega⟩) (i := ⟨7, by omega⟩) (j := ⟨7, by omega⟩)
      (by simp only [BinOp.eval, hu5_7]; exact hfit_w2.of_le (by omega))).within
    simpa only [BinOp.eval, hu5_7] using h
  set u6 := u5.set ⟨9, by omega⟩ (n + n)
  have hu6_8 : u6.regs ⟨8, by omega⟩ = 1 := by
    simp [u6, u5, u4, u3, u2, u1, fQuery, Data.set, Function.update, Fin.ext_iff]
  have e7 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨8, by omega⟩))
      u6 (u6.set ⟨9, by omega⟩ (2 * n + 1)) 1 := by
    have hu6_9 : u6.regs ⟨9, by omega⟩ = n + n := by simp [u6]
    have h := (Exec.bin (w := w) (x := u6) (f := .add)
      (d := ⟨9, by omega⟩) (i := ⟨9, by omega⟩) (j := ⟨8, by omega⟩)
      (by simp only [BinOp.eval, hu6_8, hu6_9]; exact hfit_w2.of_le (by omega))).within
    have heq : n + n + 1 = 2 * n + 1 := by omega
    simpa only [BinOp.eval, hu6_8, hu6_9, heq] using h
  set u7 := u6.set ⟨9, by omega⟩ (2 * n + 1)
  have e8 : ExecWithin (B := .standard) w (.op (.copy (fQuery ⟨2, by omega⟩) ⟨9, by omega⟩))
      u7 (u7.set (fQuery ⟨2, by omega⟩) (2 * n + 1)) 1 := by
    simpa [u7] using (Exec.copy (B := .standard) (w := w) (x := u7)
      (d := fQuery ⟨2, by omega⟩) (s := ⟨9, by omega⟩)).within
  set u8 := u7.set (fQuery ⟨2, by omega⟩) (2 * n + 1)
  have hu8_4 : u8.regs ⟨4, by omega⟩ = workBase := by
    simp [u8, u7, u6, u5, u4, u3, u2, u1, fQuery, Data.set, Function.update, Fin.ext_iff, hr4]
  have hu8_9 : u8.regs ⟨9, by omega⟩ = 2 * n + 1 := by
    simp [u8, u7, fQuery, Data.set, Function.update, Fin.ext_iff]
  have e9 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨10, by omega⟩ ⟨4, by omega⟩ ⟨9, by omega⟩))
      u8 (u8.set ⟨10, by omega⟩ (workBase + (2 * n + 1))) 1 := by
    have h := (Exec.bin (w := w) (x := u8) (f := .add)
      (d := ⟨10, by omega⟩) (i := ⟨4, by omega⟩) (j := ⟨9, by omega⟩)
      (by simp only [BinOp.eval, hu8_4, hu8_9]; exact hfit_w2.of_le (by omega))).within
    simpa only [BinOp.eval, hu8_4, hu8_9] using h
  set u9 := u8.set ⟨10, by omega⟩ (workBase + (2 * n + 1))
  have e10 : ExecWithin (B := .standard) w (.op (.copy (fQuery ⟨3, by omega⟩) ⟨10, by omega⟩))
      u9 (u9.set (fQuery ⟨3, by omega⟩) (workBase + (2 * n + 1))) 1 := by
    simpa [u9] using (Exec.copy (B := .standard) (w := w) (x := u9)
      (d := fQuery ⟨3, by omega⟩) (s := ⟨10, by omega⟩)).within
  set u10 := u9.set (fQuery ⟨3, by omega⟩) (workBase + (2 * n + 1))
  have hu10_10 : u10.regs ⟨10, by omega⟩ = workBase + (2 * n + 1) := by
    simp [u10, u9, fQuery, Data.set, Function.update, Fin.ext_iff]
  have hu10_9 : u10.regs ⟨9, by omega⟩ = 2 * n + 1 := by
    simp [u10, u9, fQuery, Data.set, Function.update, Fin.ext_iff, hu8_9]
  have e11 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨10, by omega⟩ ⟨10, by omega⟩ ⟨9, by omega⟩))
      u10 (u10.set ⟨10, by omega⟩ (workBase + 2 * (2 * n + 1))) 1 := by
    have h := (Exec.bin (w := w) (x := u10) (f := .add)
      (d := ⟨10, by omega⟩) (i := ⟨10, by omega⟩) (j := ⟨9, by omega⟩)
      (by simp only [BinOp.eval, hu10_10, hu10_9]; exact hfit_w2.of_le (by omega))).within
    have heq : workBase + (2 * n + 1) + (2 * n + 1) = workBase + 2 * (2 * n + 1) := by omega
    simpa only [BinOp.eval, hu10_10, hu10_9, heq] using h
  set u11 := u10.set ⟨10, by omega⟩ (workBase + 2 * (2 * n + 1))
  have e12 : ExecWithin (B := .standard) w (.op (.copy (fQuery ⟨4, by omega⟩) ⟨10, by omega⟩))
      u11 (u11.set (fQuery ⟨4, by omega⟩) (workBase + 2 * (2 * n + 1))) 1 := by
    simpa [u11] using (Exec.copy (B := .standard) (w := w) (x := u11)
      (d := fQuery ⟨4, by omega⟩) (s := ⟨10, by omega⟩)).within
  set u12 := u11.set (fQuery ⟨4, by omega⟩) (workBase + 2 * (2 * n + 1))
  have hU_fit : ∀ b ∈ encBoolVec U, Fits w b := by
    intro b hb; simp only [encBoolVec_eq_map, List.mem_map] at hb
    obtain ⟨x', _, rfl⟩ := hb; cases x' <;> exact hfit1.of_le (by simp)
  have hu12_r0 : (u12.comap fQuery).regs ⟨0, by omega⟩ = innerIdx := by
    simp [Data.comap, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, fQuery,
      Data.set, Function.update, Fin.ext_iff]
  have hu12_r1 : (u12.comap fQuery).regs ⟨1, by omega⟩ = workBase := by
    simp [Data.comap, u12, u11, u10, u9, u8, u7, u6, u5, u4, fQuery,
      Data.set, Function.update, Fin.ext_iff]
  have hu12_r2 : (u12.comap fQuery).regs ⟨2, by omega⟩ = (encBoolVec U).length := by
    simp [Data.comap, u12, u11, u10, u9, u8, fQuery, hULen,
      Data.set, Function.update, Fin.ext_iff]
  have hu12_r3 : (u12.comap fQuery).regs ⟨3, by omega⟩ = workBase + (2 * n + 1) := by
    simp [Data.comap, u12, u11, u10, fQuery, Data.set, Function.update, Fin.ext_iff]
  have hu12_r4 : (u12.comap fQuery).regs ⟨4, by omega⟩ = workBase + 2 * (2 * n + 1) := by
    simp [Data.comap, u12]
  have hVLen' : (encBoolVec (activePrefix T.pat T.strs U)).length = 2 * n + 1 := hVLen
  obtain ⟨y, hy_exec, ⟨hy_V, hy_rep, hy_fr⟩, hy_reg⟩ :=
    ExecWithin.rename_post hfInj
      (idxAP.query_exec T U w innerIdx workBase (workBase + (2 * n + 1))
        (workBase + 2 * (2 * n + 1)) (u12.comap fQuery)
        hu12_r0 hu12_r1 hu12_r2 hu12_r3 hu12_r4 hrep hU hd_in_q hd_in_o hd_in_w
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hfit_ap hU_fit)
  have hnot_f : ∀ i : Fin (11 + idxAP.rQuery), i.val < 5 →
      ∀ j : Fin idxAP.rQuery, fQuery j ≠ i := by
    intro i hi j h; have h' := congrArg Fin.val h; simp only [fQuery] at h'; omega
  have htot :=
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
      (e11.seq (e12.seq hy_exec)))))))))))
  refine ⟨y, htot.mono (by omega), ?_, ?_, ?_, hy_V, hy_rep, ?_⟩
  · rw [hy_reg ⟨0, by omega⟩ (hnot_f _ (by simp))]
    simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, fQuery,
      Data.set, Function.update, Fin.ext_iff, hr0']
  · rw [hy_reg ⟨3, by omega⟩ (hnot_f _ (by simp))]
    simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, fQuery,
      Data.set, Function.update, Fin.ext_iff, hr3]
  · rw [hy_reg ⟨4, by omega⟩ (hnot_f _ (by simp))]
    simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, fQuery,
      Data.set, Function.update, Fin.ext_iff, hr4]
  · intro a h1 h2 h3
    have h2' : ¬(workBase + (2 * n + 1) ≤ a ∧
        a < workBase + (2 * n + 1) + (encBoolVec V).length) := by
      rw [hVLen]; exact h2
    simpa [Data.comap_mem, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] using
      hy_fr a h1 h2' h3

private theorem omvQueryStep4_exec {rQ : ℕ} (hrQ : 11 ≤ rQ) {w idxBase outBase workBase n : ℕ}
    {x : Data rQ}
    (hr0 : x.regs ⟨0, by omega⟩ = idxBase) (hr3 : x.regs ⟨3, by omega⟩ = outBase)
    (hr4 : x.regs ⟨4, by omega⟩ = workBase) (hmn : x.mem idxBase = n)
    (hdisj : MemDisjoint (workBase + (3 * n + 2)) n outBase n)
    (hfit_w : Fits w (workBase + (3 * n + 2) + n)) (hfit_o : Fits w (outBase + n))
    (hfit2 : Fits w 2) :
    ∃ y, ExecWithin w (omvQueryStep4 rQ hrQ) x y (n * 8 + 11) ∧
      (∀ i < n, y.mem (outBase + i) = x.mem (workBase + (3 * n + 2) + i)) ∧
      (∀ a, ¬(outBase ≤ a ∧ a < outBase + n) → y.mem a = x.mem a) := by
  let fCopy : Fin 6 → Fin rQ := fun i ↦ ⟨5 + i.val, by omega⟩
  have hfInj : fCopy.Injective := fun a b h ↦ Fin.ext (by
    have h' := congrArg Fin.val h; simp only [fCopy, Nat.add_left_cancel_iff] at h'; exact h')
  have f1 : ExecWithin (B := .standard) w (.op (.load ⟨7, by omega⟩ ⟨0, by omega⟩))
      x (x.set ⟨7, by omega⟩ n) 1 := by
    simpa [hr0, hmn] using (Exec.load (B := .standard) (w := w) (x := x)
      (d := ⟨7, by omega⟩) (a := ⟨0, by omega⟩)).within
  set g1 := x.set ⟨7, by omega⟩ n
  have f2 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨9, by omega⟩ ⟨7, by omega⟩ ⟨7, by omega⟩))
      g1 (g1.set ⟨9, by omega⟩ (n + n)) 1 := by
    have hg1_7 : g1.regs ⟨7, by omega⟩ = n := by simp [g1]
    have h := (Exec.bin (w := w) (x := g1) (f := .add)
      (d := ⟨9, by omega⟩) (i := ⟨7, by omega⟩) (j := ⟨7, by omega⟩)
      (by simp only [BinOp.eval, hg1_7]; exact hfit_w.of_le (by omega))).within
    simpa only [BinOp.eval, hg1_7] using h
  set g2 := g1.set ⟨9, by omega⟩ (n + n)
  have f3 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨7, by omega⟩))
      g2 (g2.set ⟨9, by omega⟩ (3 * n)) 1 := by
    have hg2_9 : g2.regs ⟨9, by omega⟩ = n + n := by simp [g2]
    have hg2_7 : g2.regs ⟨7, by omega⟩ = n := by
      simp [g2, g1, Data.set, Function.update, Fin.ext_iff]
    have h := (Exec.bin (w := w) (x := g2) (f := .add)
      (d := ⟨9, by omega⟩) (i := ⟨9, by omega⟩) (j := ⟨7, by omega⟩)
      (by simp only [BinOp.eval, hg2_9, hg2_7]; exact hfit_w.of_le (by omega))).within
    have heq : n + n + n = 3 * n := by omega
    simpa only [BinOp.eval, hg2_9, hg2_7, heq] using h
  set g3 := g2.set ⟨9, by omega⟩ (3 * n)
  have f4 : ExecWithin (B := .standard) w (.op (.const ⟨10, by omega⟩ 2))
      g3 (g3.set ⟨10, by omega⟩ 2) 1 :=
    (Exec.const (B := .standard) hfit2).within
  set g4 := g3.set ⟨10, by omega⟩ 2
  have f5 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩))
      g4 (g4.set ⟨9, by omega⟩ (3 * n + 2)) 1 := by
    have hg4_9 : g4.regs ⟨9, by omega⟩ = 3 * n := by
      simp [g4, g3, Data.set, Function.update, Fin.ext_iff]
    have hg4_10 : g4.regs ⟨10, by omega⟩ = 2 := by simp [g4]
    have h := (Exec.bin (w := w) (x := g4) (f := .add)
      (d := ⟨9, by omega⟩) (i := ⟨9, by omega⟩) (j := ⟨10, by omega⟩)
      (by simp only [BinOp.eval, hg4_9, hg4_10]; exact hfit_w.of_le (by omega))).within
    simpa only [BinOp.eval, hg4_9, hg4_10] using h
  set g5 := g4.set ⟨9, by omega⟩ (3 * n + 2)
  have f6 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨5, by omega⟩ ⟨4, by omega⟩ ⟨9, by omega⟩))
      g5 (g5.set ⟨5, by omega⟩ (workBase + (3 * n + 2))) 1 := by
    have hg5_4 : g5.regs ⟨4, by omega⟩ = workBase := by
      simp [g5, g4, g3, g2, g1, Data.set, Function.update, Fin.ext_iff, hr4]
    have hg5_9 : g5.regs ⟨9, by omega⟩ = 3 * n + 2 := by simp [g5]
    have h := (Exec.bin (w := w) (x := g5) (f := .add)
      (d := ⟨5, by omega⟩) (i := ⟨4, by omega⟩) (j := ⟨9, by omega⟩)
      (by simp only [BinOp.eval, hg5_4, hg5_9]; exact hfit_w.of_le (by omega))).within
    simpa only [BinOp.eval, hg5_4, hg5_9] using h
  set g6 := g5.set ⟨5, by omega⟩ (workBase + (3 * n + 2))
  have f7 : ExecWithin (B := .standard) w (.op (.copy ⟨6, by omega⟩ ⟨3, by omega⟩))
      g6 (g6.set ⟨6, by omega⟩ outBase) 1 := by
    have hg6_3 : g6.regs ⟨3, by omega⟩ = outBase := by
      simp [g6, g5, g4, g3, g2, g1, Data.set, Function.update, Fin.ext_iff, hr3]
    simpa [hg6_3] using (Exec.copy (B := .standard) (w := w) (x := g6)
      (d := ⟨6, by omega⟩) (s := ⟨3, by omega⟩)).within
  set g7 := g6.set ⟨6, by omega⟩ outBase
  obtain ⟨y, hy_exec, ⟨hy_wr, hy_fr, _, _, _⟩, _⟩ :=
    ExecWithin.rename_post hfInj
      (copyRangeCode_exec (w := w) (src := workBase + (3 * n + 2)) (dst := outBase) (len := n)
        (x := g7.comap fCopy)
        (by simp [Data.comap, fCopy, g7, g6, Data.set, Function.update, Fin.ext_iff])
        (by simp [Data.comap, fCopy, g7])
        (by
          simp [Data.comap, fCopy, g7, g6, g5, g4, g3, g2, g1, Data.set, Function.update,
            Fin.ext_iff])
        hdisj hfit_w hfit_o (hfit2.of_le (by omega)))
  refine ⟨y, (f1.seq (f2.seq (f3.seq (f4.seq (f5.seq (f6.seq (f7.seq hy_exec))))))).mono
      (by omega),
    fun i hi ↦ by simpa [Data.comap_mem, g7, g6, g5, g4, g3, g2, g1] using hy_wr i hi,
    fun a ha ↦ by simpa [Data.comap_mem, g7, g6, g5, g4, g3, g2, g1] using hy_fr a ha⟩

/-- Construct a genuine, uniform, strictly online `WordRAMOnlineIndex` for **OMv** from any
`WordRAMOnlineIndex` for **Active-Prefix** (`main.tex:474-506`). -/
def omvIndexOfAP {tPrepAP : APText → ℕ} {tQueryAP : APText → List Bool → ℕ}
    (idxAP : WordRAMOnlineIndex APText (List Bool) (List Bool)
      (fun T U ↦ activePrefix T.pat T.strs U) encAPText encBoolVec encBoolVec tPrepAP tQueryAP) :
    WordRAMOnlineIndex OMvMatrix (List Bool) (List Bool)
      omvAnswer encBoolMatrix encBoolVec encBoolVec
      (fun M ↦ 30 * (M.dim + 1) ^ 3 + tPrepAP (omvToAPText M) + 60)
      (fun M v ↦ 30 * M.dim + tQueryAP (omvToAPText M) (omvToAPQuery M.dim v) + 60) :=
  let rP := 14 + idxAP.rPrep
  let fWrite : Fin 14 → Fin rP := fun i ↦ ⟨i.val, by omega⟩
  let fPrep : Fin idxAP.rPrep → Fin rP := fun i ↦ ⟨14 + i.val, by omega⟩
  let prepCode : Code .standard rP :=
    .seq (.op (.load ⟨3, by omega⟩ ⟨0, by omega⟩))
    (.seq (.op (.store ⟨2, by omega⟩ ⟨3, by omega⟩))
    (.seq (.op (.const ⟨3, by omega⟩ 2))
    (.seq (.op (.bin .add ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩))
    (.seq (writeAPTextCode.rename fWrite)
    (.seq (.op (.bin .add ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩))
    (.seq (.op (.const ⟨4, by omega⟩ 1))
    (.seq (.op (.bin .sub ⟨5, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩))
    (.seq (.op (.store ⟨5, by omega⟩ ⟨3, by omega⟩))
    (.seq (.op (.copy (fPrep ⟨0, by have := idxAP.hrPrep; omega⟩) ⟨1, by omega⟩))
    (.seq (.op (.copy (fPrep ⟨1, by have := idxAP.hrPrep; omega⟩) ⟨2, by omega⟩))
    (.seq (.op (.copy (fPrep ⟨2, by have := idxAP.hrPrep; omega⟩) ⟨3, by omega⟩))
          (idxAP.prepCode.rename fPrep))))))))))))
  let rQ := 11 + idxAP.rQuery
  let queryCode : Code .standard rQ :=
    .seq (omvQueryStep1 rQ (by omega))
    (.seq (omvQueryStep2 rQ (by omega))
    (.seq (omvQueryStep3 idxAP.rQuery idxAP.hrQuery idxAP.queryCode)
          (omvQueryStep4 rQ (by omega))))
  { rPrep := rP
    hrPrep := by omega
    prepCode := prepCode
    prep_randFree := by
      have hw := writeAPTextCode_isRandFree
      have hp := idxAP.prep_randFree
      simp [prepCode, Code.IsRandFree, isRandFree_rename, hw, hp]
    prep_noWidth := by
      have hw := writeAPTextCode_noWidth
      have hp := idxAP.prep_noWidth
      simp [prepCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, readsWidth_rename, hw, hp]
    rQuery := rQ
    hrQuery := by omega
    queryCode := queryCode
    query_randFree := by
      have hc := copyRangeCode_isRandFree
      have hz := zeroRangeCode_isRandFree
      have hq := idxAP.query_randFree
      simp [queryCode, omvQueryStep1, omvQueryStep2, omvQueryStep3, omvQueryStep4,
        Code.IsRandFree, isRandFree_rename, hc, hz, hq]
    query_noWidth := by
      have hc := copyRangeCode_noWidth
      have hz := zeroRangeCode_noWidth
      have hq := idxAP.query_noWidth
      simp [queryCode, omvQueryStep1, omvQueryStep2, omvQueryStep3, omvQueryStep4,
        Code.ReadsWidth, Op.ReadsWidth, Op.bin, readsWidth_rename, hc, hz, hq]
    idxSpace := fun M ↦ 2 + (encAPText (omvToAPText M)).length + idxAP.idxSpace (omvToAPText M)
    idxSpace_le := fun M ↦ by
      have hidx := idxAP.idxSpace_le (omvToAPText M)
      have hlen := encAPText_omvToAPText_length_le M
      omega
    workSpace := fun M v ↦
      2 * (2 * M.dim + 1) + idxAP.workSpace (omvToAPText M) (omvToAPQuery M.dim v)
    prepWordBound := fun M ↦ idxAP.prepWordBound (omvToAPText M) + 2 * M.dim + 6
    queryWordBound := fun M v ↦
      idxAP.queryWordBound (omvToAPText M) (omvToAPQuery M.dim v) + 4 * M.dim + 6
    rep := { p | p.2.2 p.2.1 = p.1.dim ∧
      p.2.2 (p.2.1 + 1) = p.2.1 + 2 + (encAPText (omvToAPText p.1)).length ∧
      (omvToAPText p.1, p.2.1 + 2 + (encAPText (omvToAPText p.1)).length, p.2.2) ∈ idxAP.rep }
    rep_frame := fun M idxBase m₁ m₂ heq ⟨h1, h2, h3⟩ ↦ by
      dsimp only at h1 h2 h3 ⊢
      exact ⟨(heq idxBase le_rfl (by omega)).trans h1,
        (heq (idxBase + 1) (by omega) (by omega)).trans h2,
        idxAP.rep_frame (omvToAPText M) (idxBase + 2 + (encAPText (omvToAPText M)).length)
          m₁ m₂ (fun a ha1 ha2 ↦ heq a (by omega) (by omega)) h3⟩
    prep_exec := fun M w inBase idxBase x hr0 hr1 hr2 hmem hdisj hfit _ ↦ by
      have hrP := idxAP.hrPrep
      have hr0z : x.regs 0 = inBase := hr0
      set n := M.dim
      set T := omvToAPText M
      set outLen := (encAPText T).length
      set spAP := idxAP.idxSpace T
      have hfit1 : Fits w 1 := hfit.of_le (by omega)
      have hfit2 : Fits w 2 := hfit.of_le (by omega)
      have hm0 : x.mem inBase = n := by
        have := hmem 0 (by rw [encBoolMatrix_length]; omega)
        simpa [encBoolMatrix_getElem_zero] using this
      have p1 : ExecWithin (B := .standard) w (.op (.load ⟨3, by omega⟩ ⟨0, by omega⟩))
          x (x.set ⟨3, by omega⟩ n) 1 := by
        have h := (Exec.load (B := .standard) (w := w) (x := x)
          (d := ⟨3, by omega⟩) (a := ⟨0, by omega⟩)).within
        simpa [hr0z, hm0] using h
      set x1 := x.set ⟨3, by omega⟩ n
      have p2 : ExecWithin (B := .standard) w (.op (.store ⟨2, by omega⟩ ⟨3, by omega⟩))
          x1 (x1.write idxBase n) 1 := by
        have h := (Exec.store (B := .standard) (w := w) (x := x1)
          (a := ⟨2, by omega⟩) (s := ⟨3, by omega⟩)).within
        simpa [x1, hr2] using h
      set x2 := x1.write idxBase n
      have p3 : ExecWithin (B :=
        .standard) w (.op (.const ⟨3, by omega⟩ 2)) x2 (x2.set ⟨3, by omega⟩ 2) 1 :=
        (Exec.const (B := .standard) hfit2).within
      set x3 := x2.set ⟨3, by omega⟩ 2
      have p4 : ExecWithin (B :=
        .standard) w (.op (.bin .add ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩))
          x3 (x3.set ⟨1, by omega⟩ (idxBase + 2)) 1 := by
        have hx3_2 : x3.regs ⟨2, by omega⟩ = idxBase := by
          simp [x3, x2, x1, Data.set, Function.update, Fin.ext_iff, hr2]
        have hx3_3 : x3.regs ⟨3, by omega⟩ = 2 := by simp [x3]
        have h := (Exec.bin (w := w) (x := x3) (f := .add)
          (d := ⟨1, by omega⟩) (i := ⟨2, by omega⟩) (j := ⟨3, by omega⟩)
          (by simp only [BinOp.eval, hx3_2, hx3_3]; exact hfit.of_le (by omega))).within
        simpa only [BinOp.eval, hx3_2, hx3_3] using h
      set x4 := x3.set ⟨1, by omega⟩ (idxBase + 2)
      have hfWrite_inj : fWrite.Injective := fun a b h ↦ Fin.ext (by simpa [fWrite] using h)
      have hx4_mem : MemHolds (x4.comap fWrite).mem inBase (encBoolMatrix M) := by
        refine hmem.of_eq_on fun a ha1 ha2 ↦ ?_
        change Function.update x.mem idxBase n a = x.mem a
        have hnot : ¬(idxBase ≤ a ∧ a < idxBase + (2 + outLen + spAP)) :=
          hdisj.not_mem_right ⟨ha1, ha2⟩
        rw [Function.update_of_ne (by omega)]
      have hdisj_w : MemDisjoint inBase (encBoolMatrix M).length (idxBase + 2) outLen := by
        rcases hdisj with h | h
        · left; omega
        · right; omega
      obtain ⟨x5, hx5_exec, ⟨hx5_mem, hx5_0, hx5_1, hx5_2, hx5_fr⟩, _⟩ :=
        ExecWithin.rename_post hfWrite_inj
          (writeAPTextCode_exec M (w := w) (inBase := inBase) (dstBase := idxBase + 2)
            (x := x4.comap fWrite)
            (by simp [Data.comap, fWrite, x4, x3, x2, x1, hr0z])
            (by simp [Data.comap, fWrite, x4])
            hx4_mem hdisj_w (hfit.of_le (by
              have h1 : max (inBase + (encBoolMatrix M).length) (idxBase + 2 + outLen) ≤
                  max (inBase + (encBoolMatrix M).length) (idxBase + (2 + outLen + spAP)) :=
                max_le (le_max_left _ _)
                  ((by omega : idxBase + 2 + outLen ≤ idxBase + (2 + outLen + spAP)).trans
                    (le_max_right _ _))
              change max (inBase + (encBoolMatrix M).length) (idxBase + 2 + outLen) +
                  2 * M.dim + 4 ≤
                max (inBase + (encBoolMatrix M).length) (idxBase + (2 + outLen + spAP)) +
                  (idxAP.prepWordBound T + 2 * M.dim + 6) + 1
              omega)))
      have hx5_fr' : ∀ a, ¬(idxBase + 2 ≤ a ∧ a < idxBase + 2 + outLen) →
          x5.mem a = x4.mem a := fun a ha ↦ by simpa [Data.comap_mem] using hx5_fr a ha
      have hx5_r1 : x5.regs ⟨1, by omega⟩ = idxBase + 2 := by simpa [Data.comap, fWrite] using hx5_1
      have hx5_r2 : x5.regs ⟨2, by omega⟩ = outLen := by simpa [Data.comap, fWrite] using hx5_2
      have q1 : ExecWithin (B := .standard) w
          (.op (.bin .add ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩))
          x5 (x5.set ⟨3, by omega⟩ (idxBase + 2 + outLen)) 1 := by
        have h := (Exec.bin (w := w) (x := x5) (f := .add)
          (d := ⟨3, by omega⟩) (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
          (by simp only [BinOp.eval, hx5_r1, hx5_r2]; exact hfit.of_le (by omega))).within
        simpa only [BinOp.eval, hx5_r1, hx5_r2] using h
      set y1 := x5.set ⟨3, by omega⟩ (idxBase + 2 + outLen)
      have q2 : ExecWithin (B := .standard) w (.op (.const ⟨4, by omega⟩ 1))
          y1 (y1.set ⟨4, by omega⟩ 1) 1 := (Exec.const (B := .standard) hfit1).within
      set y2 := y1.set ⟨4, by omega⟩ 1
      have q3 : ExecWithin (B := .standard) w
          (.op (.bin .sub ⟨5, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩))
          y2 (y2.set ⟨5, by omega⟩ (idxBase + 1)) 1 := by
        have hy2_1 : y2.regs ⟨1, by omega⟩ = idxBase + 2 := by
          simp [y2, y1, Data.set, Function.update, Fin.ext_iff, hx5_r1]
        have hy2_4 : y2.regs ⟨4, by omega⟩ = 1 := by simp [y2]
        have h := (Exec.bin (w := w) (x := y2) (f := .sub)
          (d := ⟨5, by omega⟩) (i := ⟨1, by omega⟩) (j := ⟨4, by omega⟩)
          (by simp only [BinOp.eval, hy2_1, hy2_4]; exact hfit.of_le (by omega))).within
        have hsub : idxBase + 2 - 1 = idxBase + 1 := by omega
        simpa only [BinOp.eval, hy2_1, hy2_4, hsub] using h
      set y3 := y2.set ⟨5, by omega⟩ (idxBase + 1)
      have q4 : ExecWithin (B := .standard) w (.op (.store ⟨5, by omega⟩ ⟨3, by omega⟩))
          y3 (y3.write (idxBase + 1) (idxBase + 2 + outLen)) 1 := by
        have h := (Exec.store (B := .standard) (w := w) (x := y3)
          (a := ⟨5, by omega⟩) (s := ⟨3, by omega⟩)).within
        simpa [y3, y2, y1] using h
      set y4 := y3.write (idxBase + 1) (idxBase + 2 + outLen)
      have q5 : ExecWithin (B := .standard) w (.op (.copy (fPrep ⟨0, by omega⟩) ⟨1, by omega⟩))
          y4 (y4.set (fPrep ⟨0, by omega⟩) (idxBase + 2)) 1 := by
        have h := (Exec.copy (B := .standard) (w := w) (x := y4)
          (d := fPrep ⟨0, by omega⟩) (s := ⟨1, by omega⟩)).within
        simpa [y4, y3, y2, y1, hx5_r1] using h
      set y5 := y4.set (fPrep ⟨0, by omega⟩) (idxBase + 2)
      have q6 : ExecWithin (B := .standard) w (.op (.copy (fPrep ⟨1, by omega⟩) ⟨2, by omega⟩))
          y5 (y5.set (fPrep ⟨1, by omega⟩) outLen) 1 := by
        have h := (Exec.copy (B := .standard) (w := w) (x := y5)
          (d := fPrep ⟨1, by omega⟩) (s := ⟨2, by omega⟩)).within
        have hne : (⟨2, by omega⟩ : Fin rP) ≠ fPrep ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [fPrep] at this
        simpa [y5, Data.set_regs_of_ne hne, y4, y3, y2, y1, hx5_r2] using h
      set y6 := y5.set (fPrep ⟨1, by omega⟩) outLen
      have q7 : ExecWithin (B := .standard) w (.op (.copy (fPrep ⟨2, by omega⟩) ⟨3, by omega⟩))
          y6 (y6.set (fPrep ⟨2, by omega⟩) (idxBase + 2 + outLen)) 1 := by
        have h := (Exec.copy (B := .standard) (w := w) (x := y6)
          (d := fPrep ⟨2, by omega⟩) (s := ⟨3, by omega⟩)).within
        have hne1 : (⟨3, by omega⟩ : Fin rP) ≠ fPrep ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [fPrep] at this
        have hne0 : (⟨3, by omega⟩ : Fin rP) ≠ fPrep ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [fPrep] at this
        simpa [y6, y5, Data.set_regs_of_ne hne1, Data.set_regs_of_ne hne0, y4, y3, y2, y1] using h
      set y7 := y6.set (fPrep ⟨2, by omega⟩) (idxBase + 2 + outLen)
      have hfPrep_inj : fPrep.Injective := fun a b h ↦ Fin.ext (by
        have h' := congrArg Fin.val h
        simp only [fPrep, Nat.add_left_cancel_iff] at h'
        exact h')
      have hy7_mem : MemHolds (y7.comap fPrep).mem (idxBase + 2) (encAPText T) := by
        refine hx5_mem.of_eq_on fun a ha1 ha2 ↦ ?_
        change Function.update x5.mem (idxBase + 1) (idxBase + 2 + outLen) a = x5.mem a
        rw [Function.update_of_ne (by omega)]
      have hwords_fit : ∀ v ∈ encAPText T, Fits w v := by
        have hfit_out : Fits w (outLen + 2 * n + 6) :=
          hfit.of_le (by
            have := le_max_right (inBase + (encBoolMatrix M).length)
              (idxBase + (2 + outLen + spAP))
            omega)
        intro v hv
        simp only [encAPText_eq, T, omvToAPText_pat, omvToAPText_strs, List.mem_append,
          List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with (((h | ⟨b, _, h⟩) | h) | ⟨s, hs, h | ⟨b, _, h⟩⟩)
        · rw [h, apPattern_length]; exact hfit_out.of_le (by omega)
        · rw [← h]; cases b <;> exact hfit_out.of_le (by simp)
        · rw [h, card_apStringSet_eq]
          have hle : (apStringList M).length ≤ outLen := by
            have h1 : ∀ ls : List (List Bool),
                ls.length ≤ (ls.flatMap fun s ↦ s.length :: s.map Bool.toNat).length := by
              intro ls; induction ls with
              | nil => simp
              | cons s rest ih => simp; omega
            have hfull : outLen = (2 * n + 3) +
                ((apStringList M).flatMap fun s ↦ s.length :: s.map Bool.toNat).length := by
              simp [outLen, T, encAPText_eq, omvToAPText_pat, omvToAPText_strs, sort_apStringSet,
                apPattern_length]
              omega
            have := h1 (apStringList M); omega
          exact hfit_out.of_le (by omega)
        · rw [Finset.mem_sort] at hs
          obtain ⟨i, j, _, rfl⟩ := (mem_apStringSet_iff M s).mp hs
          rw [h, apStr_length]; exact hfit_out.of_le (by omega)
        · rw [← h]; cases b <;> exact hfit_out.of_le (by simp)
      have hy7_r0 : (y7.comap fPrep).regs ⟨0, by omega⟩ = idxBase + 2 := by
        simp [Data.comap, y7, y6, y5, fPrep]
      have hy7_r1 : (y7.comap fPrep).regs ⟨1, by omega⟩ = outLen := by
        simp [Data.comap, y7, y6, fPrep]
      have hy7_r2 : (y7.comap fPrep).regs ⟨2, by omega⟩ =
          idxBase + 2 + outLen := by
        simp [Data.comap, y7]
      obtain ⟨yFin, hyFin_exec, ⟨hyFin_rep, hyFin_fr⟩, _⟩ :=
        ExecWithin.rename_post hfPrep_inj
          (idxAP.prep_exec T w (idxBase + 2) (idxBase + 2 + outLen) (y7.comap fPrep)
            hy7_r0 hy7_r1 hy7_r2 hy7_mem (Or.inl le_rfl)
            (hfit.of_le (by
              have h2 := le_max_right (inBase + (encBoolMatrix M).length)
                (idxBase + (2 + outLen + spAP))
              have h3 : max (idxBase + 2 + outLen) (idxBase + 2 + outLen + spAP) ≤
                  idxBase + (2 + outLen + spAP) := max_le (by omega) (by omega)
              omega)) hwords_fit)
      have hyFin_fr' : ∀ a, ¬(idxBase + 2 + outLen ≤ a ∧ a < idxBase + 2 + outLen + spAP) →
          yFin.mem a = y7.mem a := fun a ha ↦ by simpa [Data.comap_mem] using hyFin_fr a ha
      have htotal := p1.seq (p2.seq (p3.seq (p4.seq (hx5_exec.seq
        (q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6.seq (q7.seq hyFin_exec)))))))))))
      have ht_prep : 1 + (1 + (1 + (1 + ((30 * (M.dim + 1) ^ 3 + 40) +
          (1 + (1 + (1 + (1 + (1 + (1 + (1 + tPrepAP T))))))))))) ≤
          30 * (M.dim + 1) ^ 3 + tPrepAP T + 60 := by omega
      refine ⟨yFin, htotal.mono ht_prep, ⟨?_, ?_, hyFin_rep⟩, ?_⟩
      · dsimp only
        rw [hyFin_fr' idxBase (by omega)]
        change Function.update x5.mem (idxBase + 1) (idxBase + 2 + outLen) idxBase = n
        rw [Function.update_of_ne (by omega), hx5_fr' idxBase (by omega)]
        change Function.update x.mem idxBase n idxBase = n
        exact Function.update_self _ _ _
      · dsimp only
        rw [hyFin_fr' (idxBase + 1) (by omega)]
        change Function.update x5.mem (idxBase + 1) (idxBase + 2 + outLen) (idxBase + 1) = _
        exact Function.update_self _ _ _
      · intro a ha
        rw [hyFin_fr' a (by omega)]
        change Function.update x5.mem (idxBase + 1) (idxBase + 2 + outLen) a = x.mem a
        rw [Function.update_of_ne (by omega), hx5_fr' a (by omega)]
        change Function.update x.mem idxBase n a = x.mem a
        rw [Function.update_of_ne (by omega)]
    query_exec := fun M v w idxBase qBase outBase workBase x hr0 hr1 hr2 hr3 hr4
        hrep hqmem hd1 hd2 hd3 hd4 hd5 hd6 hfit _ ↦ by
      set n := M.dim
      set T := omvToAPText M
      set U := omvToAPQuery n v
      set V := activePrefix T.pat T.strs U
      set outLen := (encAPText T).length
      set innerIdx := idxBase + 2 + outLen
      set k := min v.length n
      obtain ⟨hm_n, hm_inner, hrepAP⟩ := hrep
      dsimp only at hm_n hm_inner hrepAP
      have hqLen : (encBoolVec v).length = v.length := by simp [encBoolVec_eq_map]
      have hULen : (encBoolVec U).length = 2 * n + 1 := by
        simp [encBoolVec_eq_map, U, omvToAPQuery_length]
      have hVLen : (encBoolVec V).length = 2 * n + 1 := by
        simp [encBoolVec_eq_map, V, activePrefix_length, T, omvToAPText_pat, apPattern_length, n]
      have hAnsLen : (encBoolVec (omvAnswer M v)).length = n := by
        simp [encBoolVec_eq_map, omvAnswer_length, n]
      have hM_idx : idxBase + (2 + outLen + idxAP.idxSpace T) ≤
          max (max (idxBase + (2 + outLen + idxAP.idxSpace T))
            (qBase + (encBoolVec v).length))
            (max (outBase + (encBoolVec (omvAnswer M v)).length)
              (workBase + (2 * (2 * n + 1) + idxAP.workSpace T U))) :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hM_q : qBase + (encBoolVec v).length ≤
          max (max (idxBase + (2 + outLen + idxAP.idxSpace T))
            (qBase + (encBoolVec v).length))
            (max (outBase + (encBoolVec (omvAnswer M v)).length)
              (workBase + (2 * (2 * n + 1) + idxAP.workSpace T U))) :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hM_out : outBase + (encBoolVec (omvAnswer M v)).length ≤
          max (max (idxBase + (2 + outLen + idxAP.idxSpace T))
            (qBase + (encBoolVec v).length))
            (max (outBase + (encBoolVec (omvAnswer M v)).length)
              (workBase + (2 * (2 * n + 1) + idxAP.workSpace T U))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hM_w : workBase + (2 * (2 * n + 1) + idxAP.workSpace T U) ≤
          max (max (idxBase + (2 + outLen + idxAP.idxSpace T))
            (qBase + (encBoolVec v).length))
            (max (outBase + (encBoolVec (omvAnswer M v)).length)
              (workBase + (2 * (2 * n + 1) + idxAP.workSpace T U))) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hfit1 : Fits w 1 := hfit.of_le (by omega)
      have hfit2 : Fits w 2 := hfit.of_le (by omega)
      have hdisj_qw : MemDisjoint qBase k workBase k := by
        rcases hd5 with h | h
        · left; omega
        · right; omega
      obtain ⟨z5, hz5_exec, hz5_r0, hz5_r3, hz5_r4, hz5_r7, hz5_wr, hz5_fr⟩ :=
        omvQueryStep1_exec (rQ := rQ) (by omega) hr0 hr1 (by rw [hqLen] at hr2; exact hr2) hr3 hr4
          hm_n hdisj_qw (hfit.of_le (by omega)) (hfit.of_le (by omega)) hfit1
      have hz5_mn : z5.mem idxBase = n := by
        rw [hz5_fr idxBase (by
          have := hd3.not_mem_right (a := idxBase) ⟨le_rfl, by omega⟩; omega)]
        exact hm_n
      obtain ⟨w7, hw7_exec, hw7_r0, hw7_r3, hw7_r4, hw7_wr, hw7_fr⟩ :=
        omvQueryStep2_exec (rQ := rQ) (by omega) (Nat.min_le_right _ _)
          hz5_r0 hz5_r3 hz5_r4 hz5_r7 hz5_mn (hfit.of_le (by omega)) hfit1
      have hw7_out : ∀ a, ¬(workBase ≤ a ∧ a < workBase + (2 * n + 1)) → w7.mem a = x.mem a :=
        fun a ha ↦ by rw [hw7_fr a (by omega), hz5_fr a (by omega)]
      have hw7_U : MemHolds w7.mem workBase (encBoolVec U) := by
        intro i hi
        rw [hULen] at hi
        by_cases hik : i < k
        · rw [hw7_fr (workBase + i) (by omega), hz5_wr i hik, hqmem i (by omega)]
          simp only [encBoolVec_eq_map, U, omvToAPQuery_eq, List.getElem_map]
          rw [List.getElem_append_left (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, show i < v.length by omega]
        · have heq : workBase + i = workBase + k + (i - k) := by omega
          rw [heq, hw7_wr (i - k) (by omega)]
          simp only [encBoolVec_eq_map, U, omvToAPQuery_eq, List.getElem_map]
          by_cases hin : i < n
          · rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_map, List.getElem_range]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show v.length ≤ i by omega)]
          · rw [List.getElem_append_right (by simp; omega)]
            simp
      have hw7_mn : w7.mem idxBase = n := by
        rw [hw7_out idxBase (by
          have := hd3.not_mem_right (a := idxBase) ⟨le_rfl, by omega⟩; omega)]
        exact hm_n
      have hw7_minner : w7.mem (idxBase + 1) = innerIdx := by
        rw [hw7_out (idxBase + 1) (by
          have := hd3.not_mem_right (a := idxBase + 1) ⟨by omega, by omega⟩; omega)]
        exact hm_inner
      have hw7_rep : (T, innerIdx, w7.mem) ∈ idxAP.rep := by
        refine idxAP.rep_frame T innerIdx x.mem w7.mem (fun a ha1 ha2 ↦ ?_) hrepAP
        exact hw7_out a (by
          have := hd3.not_mem_right (a := a) ⟨by omega, by omega⟩; omega)
      have hdisj_in_q : MemDisjoint innerIdx (idxAP.idxSpace T) workBase (encBoolVec U).length := by
        rcases hd3 with h | h
        · left; omega
        · right; omega
      have hdisj_in_o : MemDisjoint innerIdx (idxAP.idxSpace T)
          (workBase + (2 * n + 1)) (encBoolVec V).length := by
        rcases hd3 with h | h
        · left; omega
        · right; omega
      have hdisj_in_w : MemDisjoint innerIdx (idxAP.idxSpace T)
          (workBase + 2 * (2 * n + 1)) (idxAP.workSpace T U) := by
        rcases hd3 with h | h
        · left; omega
        · right; omega
      have hfit_ap : Fits w (max (max (innerIdx + idxAP.idxSpace T)
            (workBase + (encBoolVec U).length))
            (max (workBase + (2 * n + 1) + (encBoolVec V).length)
              (workBase + 2 * (2 * n + 1) + idxAP.workSpace T U)) +
          idxAP.queryWordBound T U + 1) := by
        refine hfit.of_le ?_
        have hmax_le : max (max (innerIdx + idxAP.idxSpace T)
              (workBase + (encBoolVec U).length))
              (max (workBase + (2 * n + 1) + (encBoolVec V).length)
                (workBase + 2 * (2 * n + 1) + idxAP.workSpace T U)) ≤
            max (max (idxBase + (2 + outLen + idxAP.idxSpace T))
              (qBase + (encBoolVec v).length))
              (max (outBase + (encBoolVec (omvAnswer M v)).length)
                (workBase + (2 * (2 * n + 1) + idxAP.workSpace T U))) := by
          refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
          · exact (by omega : innerIdx + idxAP.idxSpace T ≤
              idxBase + (2 + outLen + idxAP.idxSpace T)).trans hM_idx
          · exact (by omega : workBase + (encBoolVec U).length ≤
              workBase + (2 * (2 * n + 1) + idxAP.workSpace T U)).trans hM_w
          · exact (by omega : workBase + (2 * n + 1) + (encBoolVec V).length ≤
              workBase + (2 * (2 * n + 1) + idxAP.workSpace T U)).trans hM_w
          · exact (by omega : workBase + 2 * (2 * n + 1) + idxAP.workSpace T U ≤
              workBase + (2 * (2 * n + 1) + idxAP.workSpace T U)).trans hM_w
        omega
      obtain ⟨v1, hv1_exec, hv1_r0, hv1_r3, hv1_r4, hv1_V, hv1_rep, hv1_fr⟩ :=
        omvQueryStep3_exec idxAP hw7_r0 hw7_r3 hw7_r4 hw7_mn hw7_minner hw7_rep hw7_U
          hdisj_in_q hdisj_in_o hdisj_in_w (hfit.of_le (by omega)) (hfit.of_le (by omega))
          hfit_ap hfit1
      have hv1_fr' : ∀ a,
          ¬(innerIdx ≤ a ∧ a < innerIdx + idxAP.idxSpace T) →
          ¬(workBase + (2 * n + 1) ≤ a ∧ a < workBase + (2 * n + 1) + (2 * n + 1)) →
          ¬(workBase + 2 * (2 * n + 1) ≤ a ∧
            a < workBase + 2 * (2 * n + 1) + idxAP.workSpace T U) →
          v1.mem a = w7.mem a := hv1_fr
      have hv1_V' : MemHolds v1.mem (workBase + (2 * n + 1)) (encBoolVec V) := hv1_V
      have hv1_mn : v1.mem idxBase = n := by
        rw [hv1_fr' idxBase (by omega)
          (by have := hd3.not_mem_right (a := idxBase) ⟨le_rfl, by omega⟩; omega)
          (by have := hd3.not_mem_right (a := idxBase) ⟨le_rfl, by omega⟩; omega)]
        exact hw7_mn
      have hv1_minner : v1.mem (idxBase + 1) = innerIdx := by
        rw [hv1_fr' (idxBase + 1) (by omega)
          (by have := hd3.not_mem_right (a := idxBase + 1) ⟨by omega, by omega⟩; omega)
          (by have := hd3.not_mem_right (a := idxBase + 1) ⟨by omega, by omega⟩; omega)]
        exact hw7_minner
      have hdisj_vo : MemDisjoint (workBase + (3 * n + 2)) n outBase n := by
        rcases hd6 with h | h
        · right; omega
        · left; omega
      obtain ⟨yFin, hyFin_exec, hyFin_wr, hyFin_fr⟩ :=
        omvQueryStep4_exec (rQ := rQ) (by omega) hv1_r0 hv1_r3 hv1_r4 hv1_mn hdisj_vo
          (hfit.of_le (by omega)) (hfit.of_le (by omega)) hfit2
      have htotal := hz5_exec.seq (hw7_exec.seq (hv1_exec.seq hyFin_exec))
      have htq : tQueryAP (omvToAPText M) (omvToAPQuery M.dim v) = tQueryAP T U := rfl
      refine ⟨yFin, htotal.mono (by rw [htq]; omega), ?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i hi
        rw [hAnsLen] at hi
        rw [hyFin_wr i hi]
        have haddr : workBase + (3 * n + 2) + i = workBase + (2 * n + 1) + (n + 1 + i) := by omega
        rw [haddr, hv1_V' (n + 1 + i) (by omega)]
        simp only [encBoolVec_eq_map, List.getElem_map]
        exact congrArg Bool.toNat (ap_semantics_simulates_omv M v ⟨i, hi⟩)
      · dsimp only
        rw [hyFin_fr idxBase (by
          have := hd2.not_mem_right (a := idxBase) ⟨le_rfl, by omega⟩; omega)]
        exact hv1_mn
      · dsimp only
        rw [hyFin_fr (idxBase + 1) (by
          have := hd2.not_mem_right (a := idxBase + 1) ⟨by omega, by omega⟩; omega)]
        exact hv1_minner
      · refine idxAP.rep_frame T innerIdx v1.mem yFin.mem (fun a ha1 ha2 ↦ ?_) hv1_rep
        exact hyFin_fr a (by
          have := hd2.not_mem_right (a := a) ⟨by omega, by omega⟩; omega)
      · intro a ha_idx ha_out ha_work
        rw [hyFin_fr a (by omega), hv1_fr' a (by omega) (by omega) (by omega)]
        exact hw7_out a (by omega) }

/-! ### Theorem 16 (`main.tex:471-506`): Active-Prefix Indexing Lower Bound under OMv -/

/-- **Theorem 16** (`main.tex:471-506`): Assuming `OMvConjecture` (**Conjecture 15**), no
Word-RAM online index preprocesses a string set `S` of total size `N = apSetSize S` and pattern
`P` of length `m` in polynomial time `O((N + m + 1)^b)` and answers active-prefix queries in time
`O((m + 1)^{2 - ε})` for any constant `ε > 0`. -/
theorem theorem_ap_omv_lower_bound (hOMv : OMvConjecture) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ} {Cp Cq : ℝ} {tPrep : APText → ℕ} {tQuery : APText → List Bool → ℕ}
    (hIdx : Nonempty (WordRAMOnlineIndex APText (List Bool) (List Bool)
      (fun T U ↦ activePrefix T.pat T.strs U) encAPText encBoolVec encBoolVec tPrep tQuery))
    (hPrep : ∀ T : APText, (tPrep T : ℝ) ≤ Cp * ((apSetSize T.strs + T.pat.length : ℝ) + 1) ^ b)
    (hQuery : ∀ (T : APText) (U : List Bool), U.length = T.pat.length →
      (tQuery T U : ℝ) ≤ Cq * ((T.pat.length : ℝ) + 1) ^ (2 - ε)) :
    False := by
  obtain ⟨idxAP⟩ := hIdx
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have h2ε'_nn : 0 ≤ 2 - ε' := by linarith
  set Cp' : ℝ := max Cp 0 * (4 : ℝ) ^ b + 90
  set Cq' : ℝ := (max Cq 0 + 1) * (3 : ℝ) ^ (2 : ℝ) + 90
  refine hOMv ε' hε'_pos (max (3 * b) 3) Cp' Cq'
    (fun M ↦ 30 * (M.dim + 1) ^ 3 + tPrep (omvToAPText M) + 60)
    (fun M v ↦ 30 * M.dim + tQuery (omvToAPText M) (omvToAPQuery M.dim v) + 60)
    ⟨omvIndexOfAP idxAP⟩ ?_ ?_
  · -- Polynomial preprocessing bound `O((n + 1)^{max(3b, 3)})`
    intro M
    set nR : ℝ := (M.dim : ℝ) + 1
    have hn1 : 1 ≤ nR := by dsimp only [nR]; linarith [(Nat.cast_nonneg M.dim : (0 : ℝ) ≤ _)]
    have hSz : (apSetSize (apStringSet M) + (apPattern M.dim).length : ℝ) + 1 ≤ 4 * nR ^ 3 := by
      have h1 := apSetSize_apStringSet_le M
      have h2 := apPattern_length M.dim
      have hnat : apSetSize (apStringSet M) + (apPattern M.dim).length + 1 ≤
        4 * (M.dim + 1) ^ 3 := by
        have hcube : M.dim ^ 2 * (2 * M.dim + 1) + (2 * M.dim + 1) + 1 ≤ 4 * (M.dim + 1) ^ 3 := by
          nlinarith only [Nat.zero_le M.dim, Nat.zero_le (M.dim ^ 2)]
        omega
      dsimp only [nR]; exact_mod_cast hnat
    have hP1 : (tPrep (omvToAPText M) : ℝ) ≤ max Cp 0 * (4 : ℝ) ^ b * nR ^ max (3 * b) 3 := by
      have hle := hPrep (omvToAPText M)
      have hpow : ((apSetSize (apStringSet M) + (apPattern M.dim).length : ℝ) + 1) ^ b ≤
          (4 : ℝ) ^ b * nR ^ (3 * b) := by
        calc _ ≤ (4 * nR ^ 3) ^ b := pow_le_pow_left₀ (by positivity) hSz b
          _ = (4 : ℝ) ^ b * (nR ^ 3) ^ b := mul_pow _ _ _
          _ = (4 : ℝ) ^ b * nR ^ (3 * b) := by rw [← pow_mul]
      have hmono : nR ^ (3 * b) ≤ nR ^ max (3 * b) 3 := pow_le_pow_right₀ hn1 (le_max_left _ _)
      have hCp : Cp ≤ max Cp 0 := le_max_left _ _
      calc (tPrep (omvToAPText M) : ℝ)
          ≤ Cp * ((apSetSize (apStringSet M) + (apPattern M.dim).length : ℝ) + 1) ^ b := hle
        _ ≤ max Cp 0 * ((apSetSize (apStringSet M) + (apPattern M.dim).length : ℝ) + 1) ^ b :=
            mul_le_mul_of_nonneg_right hCp (by positivity)
        _ ≤ max Cp 0 * ((4 : ℝ) ^ b * nR ^ (3 * b)) :=
            mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
        _ ≤ max Cp 0 * ((4 : ℝ) ^ b * nR ^ max (3 * b) 3) := by gcongr
        _ = _ := by ring
    have h3 : nR ^ 3 ≤ nR ^ max (3 * b) 3 := pow_le_pow_right₀ hn1 (le_max_right _ _)
    have h1_le : (1 : ℝ) ≤ nR ^ max (3 * b) 3 := one_le_pow₀ hn1
    have hRHS : Cp' * nR ^ max (3 * b) 3 =
        max Cp 0 * (4 : ℝ) ^ b * nR ^ max (3 * b) 3 + 90 * nR ^ max (3 * b) 3 := by
      dsimp only [Cp']; ring
    rw [show ((M.dim : ℝ) + 1) ^ max (3 * b) 3 = nR ^ max (3 * b) 3 from rfl, hRHS]
    push_cast
    dsimp only [nR] at h3 h1_le hP1 ⊢
    linarith only [hP1, h3, h1_le]
  · -- Total online query time across `n` vectors `≤ Cq' * (n + 1)^{3 - ε'}`
    intro M vs hvs_len _
    set nR : ℝ := (M.dim : ℝ) + 1
    have hn1 : 1 ≤ nR := by dsimp only [nR]; linarith [(Nat.cast_nonneg M.dim : (0 : ℝ) ≤ _)]
    have hper : ∀ v ∈ vs,
        ((30 * M.dim + tQuery (omvToAPText M) (omvToAPQuery M.dim v) + 60 : ℕ) : ℝ) ≤
          Cq' * nR ^ (2 - ε') := by
      intro v _
      have hq := hQuery (omvToAPText M) (omvToAPQuery M.dim v) (by
        simp [omvToAPText_pat, omvToAPQuery_length, apPattern_length])
      have hpat : ((omvToAPText M).pat.length : ℝ) + 1 = 2 * (M.dim : ℝ) + 2 := by
        simp [omvToAPText_pat, apPattern_length]; ring
      have h2n2 : (2 * (M.dim : ℝ) + 2) ≤ 3 * nR := by dsimp only [nR]; linarith
      have hpow : (((omvToAPText M).pat.length : ℝ) + 1) ^ (2 - ε) ≤
          (3 : ℝ) ^ (2 : ℝ) * nR ^ (2 - ε') := by
        have hpat1 : (1 : ℝ) ≤ ((omvToAPText M).pat.length : ℝ) + 1 := by
          linarith [(Nat.cast_nonneg (omvToAPText M).pat.length : (0 : ℝ) ≤ _)]
        calc (((omvToAPText M).pat.length : ℝ) + 1) ^ (2 - ε)
            ≤ (((omvToAPText M).pat.length : ℝ) + 1) ^ (2 - ε') :=
              Real.rpow_le_rpow_of_exponent_le hpat1 (by linarith)
          _ ≤ (3 * nR) ^ (2 - ε') :=
              Real.rpow_le_rpow (by positivity) (by rw [hpat]; exact h2n2) h2ε'_nn
          _ = (3 : ℝ) ^ (2 - ε') * nR ^ (2 - ε') := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ (3 : ℝ) ^ (2 : ℝ) * nR ^ (2 - ε') :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
      have hCq : Cq ≤ max Cq 0 + 1 := (le_max_left Cq 0).trans (by linarith)
      have hq_ub : (tQuery (omvToAPText M) (omvToAPQuery M.dim v) : ℝ) ≤
          (max Cq 0 + 1) * (3 : ℝ) ^ (2 : ℝ) * nR ^ (2 - ε') := by
        calc (tQuery (omvToAPText M) (omvToAPQuery M.dim v) : ℝ)
            ≤ Cq * (((omvToAPText M).pat.length : ℝ) + 1) ^ (2 - ε) := hq
          _ ≤ (max Cq 0 + 1) * (((omvToAPText M).pat.length : ℝ) + 1) ^ (2 - ε) :=
              mul_le_mul_of_nonneg_right hCq (by positivity)
          _ ≤ (max Cq 0 + 1) * ((3 : ℝ) ^ (2 : ℝ) * nR ^ (2 - ε')) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
      have hn_le : nR ≤ nR ^ (2 - ε') := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (1 : ℝ) ≤
          2 - ε')
      have h1_le : (1 : ℝ) ≤ nR ^ (2 - ε') := Real.one_le_rpow hn1 h2ε'_nn
      have hRHS : Cq' * nR ^ (2 - ε') =
          (max Cq 0 + 1) * (3 : ℝ) ^ (2 : ℝ) * nR ^ (2 - ε') + 90 * nR ^ (2 - ε') := by
        dsimp only [Cq']; ring
      rw [hRHS]
      push_cast
      dsimp only [nR] at hn_le h1_le hq_ub ⊢
      linarith only [hq_ub, hn_le, h1_le]
    have hsum : ((vs.map fun v ↦
          30 * M.dim + tQuery (omvToAPText M) (omvToAPQuery M.dim v) + 60).sum : ℝ) ≤
        (vs.length : ℝ) * (Cq' * nR ^ (2 - ε')) := by
      have hgen : ∀ (ls : List (List Bool)) (B : ℝ),
          (∀ v ∈ ls, ((30 * M.dim + tQuery (omvToAPText M) (omvToAPQuery M.dim v) + 60 : ℕ) : ℝ) ≤
            B) →
          ((ls.map fun v ↦
            30 * M.dim + tQuery (omvToAPText M) (omvToAPQuery M.dim v) + 60).sum : ℝ) ≤
            (ls.length : ℝ) * B := by
        intro ls B hB
        induction ls with
        | nil => simp
        | cons v rest ih =>
          have hlen : ((v :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
          rw [List.map_cons, List.sum_cons, Nat.cast_add, hlen]
          have h1 := hB v (by simp)
          have h2 := ih fun v' hv' ↦ hB v' (List.mem_cons_of_mem _ hv')
          have hdist : ((rest.length : ℝ) + 1) * B = (rest.length : ℝ) * B + B := by ring
          linarith only [h1, h2, hdist]
      exact hgen vs _ hper
    have hn_mul : (vs.length : ℝ) * nR ^ (2 - ε') ≤ nR ^ (3 - ε') := by
      have hlen_le : (vs.length : ℝ) ≤ nR := by rw [hvs_len]; dsimp only [nR]; linarith
      calc (vs.length : ℝ) * nR ^ (2 - ε')
          ≤ nR * nR ^ (2 - ε') := mul_le_mul_of_nonneg_right hlen_le (by positivity)
        _ = nR ^ (1 : ℝ) * nR ^ (2 - ε') := by rw [Real.rpow_one]
        _ = nR ^ (1 + (2 - ε')) := (Real.rpow_add (by linarith : 0 < nR) _ _).symm
        _ = nR ^ (3 - ε') := by congr 1; ring
    have hCq'_nn : 0 ≤ Cq' := by positivity
    calc _ ≤ (vs.length : ℝ) * (Cq' * nR ^ (2 - ε')) := hsum
      _ = Cq' * ((vs.length : ℝ) * nR ^ (2 - ε')) := by ring
      _ ≤ Cq' * nR ^ (3 - ε') := mul_le_mul_of_nonneg_left hn_mul hCq'_nn

/-- Bare-exponent form of **Theorem 16** (`main.tex:471-506`): under `OMvConjecture`, no Word-RAM
online index preprocesses `(P, S)` in `O((N + m)^b)` time and answers active-prefix queries in
`O(m^{2 - ε})` time for `ε > 0`. -/
theorem theorem_ap_omv_lower_bound_bare (hOMv : OMvConjecture) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ} {Cp Cq : ℝ} (hCp : 0 ≤ Cp) (hCq : 0 ≤ Cq)
    {tPrep : APText → ℕ} {tQuery : APText → List Bool → ℕ}
    (hIdx : Nonempty (WordRAMOnlineIndex APText (List Bool) (List Bool)
      (fun T U ↦ activePrefix T.pat T.strs U) encAPText encBoolVec encBoolVec tPrep tQuery))
    (hPrep : ∀ T : APText, (tPrep T : ℝ) ≤ Cp * (apSetSize T.strs + T.pat.length : ℝ) ^ b)
    (hQuery : ∀ (T : APText) (U : List Bool), U.length = T.pat.length →
      (tQuery T U : ℝ) ≤ Cq * (T.pat.length : ℝ) ^ (2 - ε)) :
    False := by
  refine theorem_ap_omv_lower_bound hOMv (ε := min ε 1) (lt_min hε one_pos)
    (b := b) (Cp := Cp) (Cq := Cq) hIdx (fun T ↦ ?_) (fun T U hU ↦ ?_)
  · refine (hPrep T).trans (mul_le_mul_of_nonneg_left ?_ hCp)
    exact pow_le_pow_left₀ (by positivity) (by linarith) b
  · refine (hQuery T U hU).trans (mul_le_mul_of_nonneg_left ?_ hCq)
    have hnn : 0 ≤ 2 - min ε 1 := by
      have : min ε 1 ≤ 1 := min_le_right _ _
      linarith
    rcases Nat.eq_zero_or_pos T.pat.length with h0 | hpos
    · rw [h0, Nat.cast_zero]
      by_cases he : 2 - ε = 0
      · rw [he, Real.rpow_zero]; exact Real.one_le_rpow (by norm_num) hnn
      · rw [Real.zero_rpow he]; exact Real.rpow_nonneg (by norm_num) _
    · have h1 : (1 : ℝ) ≤ T.pat.length := by exact_mod_cast hpos
      calc (T.pat.length : ℝ) ^ (2 - ε)
          ≤ (T.pat.length : ℝ) ^ (2 - min ε 1) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left ε 1])
        _ ≤ ((T.pat.length : ℝ) + 1) ^ (2 - min ε 1) :=
            Real.rpow_le_rpow (by positivity) (by linarith) hnn

end Papers.arxiv_2607_08566

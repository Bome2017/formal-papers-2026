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

public import Papers.arxiv_2607_08566.EDCliqueLowerBound
public import Papers.arxiv_2607_08566.GDCliqueHost
import CslibFrontier.Computability.WordRAM.Call

/-!
# Section 4.2: GD-String Index Call Wrappers and Inner Loop Step

This module provides the parametric Word-RAM call wrappers and single-iteration inner loop step
used by `GDCliqueLowerBound` (**Theorem 11**, `main.tex:384-401`):

* `gdCallPrepCode` / `gdCallPrepCode_exec`: invokes a GD-string `WordRAMOnlineIndex`'s
  preprocessing routine `prepCode` on registers `(r6, r14, r7)`.
* `gdBodyPostCode` / `gdBodyPostCode_exec`: conditionally invokes `queryCode` when `r14 = 1`,
  merges the returned bit into `r12`, and increments the tuple index `r11`.
* `gdCliqueInnerStep_exec`: composes `gdBodyPreCode` with `gdBodyPostCode` for one `(k - 2)`-tuple
  iteration against an already-preprocessed group text `T`.

## Main definitions

* `Papers.arxiv_2607_08566.gdCallPrepCode`: Word-RAM wrapper calling `prepCode`.
* `Papers.arxiv_2607_08566.gdBodyPostCode`: Word-RAM wrapper calling `queryCode` and advancing
  the inner loop counter.

## Main results

* `Papers.arxiv_2607_08566.gdCallPrepCode_exec`: specification of `gdCallPrepCode`.
* `Papers.arxiv_2607_08566.gdBodyPostCode_exec`: specification of `gdBodyPostCode`.
* `Papers.arxiv_2607_08566.gdCliqueInnerStep_exec`: single-iteration specification of the inner
  query loop in `gdCliqueDeciderCode`.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-- Host-side Word-RAM wrapper that copies `(r6, r14, r7)` into a GD-string index's preprocessing
registers and executes `prepCode`. -/
@[expose] def gdCallPrepCode (rPrep rQuery : ℕ) (hrP : 3 ≤ rPrep)
    (prepCode : Code .standard rPrep) : Code .standard (54 + rPrep + rQuery) :=
  let fPrep : Fin rPrep → Fin (54 + rPrep + rQuery) := fun i ↦ ⟨54 + i.val, by omega⟩
  .seq (.op (.copy (fPrep ⟨0, by omega⟩) ⟨6, by omega⟩))
  (.seq (.op (.copy (fPrep ⟨1, by omega⟩) ⟨14, by omega⟩))
  (.seq (.op (.copy (fPrep ⟨2, by omega⟩) ⟨7, by omega⟩))
        (prepCode.rename fPrep)))

/-- Host-side Word-RAM wrapper that conditionally invokes `queryCode` when `r14 = 1`, updates the
found flag `r12`, and increments the tuple counter `r11`. -/
@[expose] def gdBodyPostCode (rPrep rQuery : ℕ) (hrQ : 5 ≤ rQuery)
    (queryCode : Code .standard rQuery) : Code .standard (54 + rPrep + rQuery) :=
  let fQuery : Fin rQuery → Fin (54 + rPrep + rQuery) := fun i ↦ ⟨54 + rPrep + i.val, by omega⟩
  .seq (.op (.const ⟨19, by omega⟩ 1))
  (.seq (.branch (.eq ⟨14, by omega⟩ ⟨19, by omega⟩)
    (.seq (.op (.copy (fQuery ⟨0, by omega⟩) ⟨7, by omega⟩))
    (.seq (.op (.copy (fQuery ⟨1, by omega⟩) ⟨4, by omega⟩))
    (.seq (.op (.copy (fQuery ⟨2, by omega⟩) ⟨15, by omega⟩))
    (.seq (.op (.copy (fQuery ⟨3, by omega⟩) ⟨5, by omega⟩))
    (.seq (.op (.copy (fQuery ⟨4, by omega⟩) ⟨9, by omega⟩))
    (.seq (queryCode.rename fQuery)
    (.seq (.op (.load ⟨20, by omega⟩ ⟨5, by omega⟩))
    (.seq (.op (.const ⟨19, by omega⟩ 1))
          (.branch (.eq ⟨20, by omega⟩ ⟨19, by omega⟩)
            (.op (.const ⟨12, by omega⟩ 1))
            (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩)))))))))))
    (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩)))
  (.seq (.op (.const ⟨19, by omega⟩ 1))
        (.op (.bin .add ⟨11, by omega⟩ ⟨11, by omega⟩ ⟨19, by omega⟩))))

/-- `gdCallPrepCode` is randomness-free whenever `prepCode` is. -/
theorem gdCallPrepCode_isRandFree {rPrep rQuery : ℕ} (hrP : 3 ≤ rPrep)
    {prepCode : Code .standard rPrep} (hp : prepCode.IsRandFree) :
    (gdCallPrepCode rPrep rQuery hrP prepCode).IsRandFree := by
  simp [gdCallPrepCode, Code.IsRandFree, code_isRandFree_rename, hp]

/-- `gdCallPrepCode` does not read the machine word width whenever `prepCode` does not. -/
theorem gdCallPrepCode_noWidth {rPrep rQuery : ℕ} (hrP : 3 ≤ rPrep)
    {prepCode : Code .standard rPrep} (hp : ¬prepCode.ReadsWidth) :
    ¬(gdCallPrepCode rPrep rQuery hrP prepCode).ReadsWidth := by
  simp [gdCallPrepCode, Code.ReadsWidth, Op.ReadsWidth, code_readsWidth_rename, hp]

/-- `gdBodyPostCode` is randomness-free whenever `queryCode` is. -/
theorem gdBodyPostCode_isRandFree {rPrep rQuery : ℕ} (hrQ : 5 ≤ rQuery)
    {queryCode : Code .standard rQuery} (hq : queryCode.IsRandFree) :
    (gdBodyPostCode rPrep rQuery hrQ queryCode).IsRandFree := by
  simp [gdBodyPostCode, Code.IsRandFree, code_isRandFree_rename, hq]

/-- `gdBodyPostCode` does not read the machine word width whenever `queryCode` does not. -/
theorem gdBodyPostCode_noWidth {rPrep rQuery : ℕ} (hrQ : 5 ≤ rQuery)
    {queryCode : Code .standard rQuery} (hq : ¬queryCode.ReadsWidth) :
    ¬(gdBodyPostCode rPrep rQuery hrQ queryCode).ReadsWidth := by
  simp [gdBodyPostCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename, hq]

/-- Execution specification of `gdCallPrepCode`: builds the GD index representation in memory at
`idxBase` while preserving all 54 host registers and memory outside `[idxBase, idxBase +
idx.idxSpace T)`. -/
theorem gdCallPrepCode_exec
    {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    (T : GDString ℕ) {w textBase idxBase : ℕ}
    {x : Data (54 + idx.rPrep + idx.rQuery)}
    (hr6 : x.regs ⟨6, by omega⟩ = textBase)
    (hr7 : x.regs ⟨7, by omega⟩ = idxBase)
    (hr14 : x.regs ⟨14, by omega⟩ = (encGDStringNat T).length)
    (hT : MemHolds x.mem textBase (encGDStringNat T))
    (hdisj : MemDisjoint textBase (encGDStringNat T).length idxBase (idx.idxSpace T))
    (hfit : Fits w (max (textBase + (encGDStringNat T).length) (idxBase + idx.idxSpace T) +
      idx.prepWordBound T + 1))
    (hvals : ∀ v ∈ encGDStringNat T, Fits w v) :
    ∃ y, ExecWithin w (gdCallPrepCode idx.rPrep idx.rQuery idx.hrPrep idx.prepCode) x y
        (tPrep T + 3) ∧
      (∀ i : Fin 54, y.regs ⟨i.val, by omega⟩ = x.regs ⟨i.val, by omega⟩) ∧
      (T, idxBase, y.mem) ∈ idx.rep ∧
      (∀ a, ¬(idxBase ≤ a ∧ a < idxBase + idx.idxSpace T) → y.mem a = x.mem a) := by
  have hrP := idx.hrPrep
  let fPrep : Fin idx.rPrep → Fin (54 + idx.rPrep + idx.rQuery) := fun i ↦ ⟨54 + i.val, by omega⟩
  have hfPrep_inj : Function.Injective fPrep := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [fPrep] at this; omega)
  set x1 := x.set (fPrep ⟨0, by omega⟩) textBase
  set x2 := x1.set (fPrep ⟨1, by omega⟩) (encGDStringNat T).length
  set x3 := x2.set (fPrep ⟨2, by omega⟩) idxBase
  have he1 : ExecWithin (B := .standard) w
      (.op (.copy (fPrep ⟨0, by omega⟩) ⟨6, by omega⟩)) x x1 1 := by
    have hc := (Exec.copy (B := .standard) (w := w) (x := x)
      (d := fPrep ⟨0, by omega⟩) (s := ⟨6, by omega⟩)).within
    rwa [hr6] at hc
  have he2 : ExecWithin (B := .standard) w
      (.op (.copy (fPrep ⟨1, by omega⟩) ⟨14, by omega⟩)) x1 x2 1 := by
    have hr14' : x1.regs ⟨14, by omega⟩ = (encGDStringNat T).length := by
      simp [x1, fPrep, Data.set, Function.update, Fin.ext_iff, hr14]
    have hc := (Exec.copy (B := .standard) (w := w) (x := x1)
      (d := fPrep ⟨1, by omega⟩) (s := ⟨14, by omega⟩)).within
    rwa [hr14'] at hc
  have he3 : ExecWithin (B := .standard) w
      (.op (.copy (fPrep ⟨2, by omega⟩) ⟨7, by omega⟩)) x2 x3 1 := by
    have hr7' : x2.regs ⟨7, by omega⟩ = idxBase := by
      simp [x2, x1, fPrep, Data.set, Function.update, Fin.ext_iff, hr7]
    have hc := (Exec.copy (B := .standard) (w := w) (x := x2)
      (d := fPrep ⟨2, by omega⟩) (s := ⟨7, by omega⟩)).within
    rwa [hr7'] at hc
  have hx3_mem : x3.mem = x.mem := rfl
  obtain ⟨y, hy_exec, hy_post, hy_fr⟩ :=
    ExecWithin.rename_post hfPrep_inj
      (idx.prep_exec T w textBase idxBase (x3.comap fPrep)
        (by simp [Data.comap, x3, x2, x1, fPrep, Data.set, Function.update, Fin.ext_iff])
        (by simp [Data.comap, x3, x2, fPrep, Data.set, Function.update, Fin.ext_iff])
        (by simp [Data.comap, x3, Data.set, Function.update])
        (by simpa [Data.comap_mem, hx3_mem] using hT) hdisj hfit hvals)
  obtain ⟨hy_rep, hy_mfr⟩ := hy_post
  refine ⟨y, (he1.seq (he2.seq (he3.seq hy_exec))).mono (by omega), ?_, ?_, ?_⟩
  · intro i
    have hne : ∀ j : Fin idx.rPrep, fPrep j ≠ ⟨i.val, by omega⟩ := fun j h ↦ by
      have := congrArg Fin.val h; dsimp [fPrep] at this; omega
    rw [hy_fr ⟨i.val, by omega⟩ hne]
    simp [x3, x2, x1, Data.set, Function.update, (hne _).symm]
  · simpa [Data.comap_mem] using hy_rep
  · intro a ha; simpa [Data.comap_mem, hx3_mem] using hy_mfr a ha

/-- Execution specification of `gdBodyPostCode`: queries `idx` when `ok = 1`, updates `r12`,
increments `r11`, and preserves host registers outside `{11, 12, 19, 20}` as well as the index
representation. -/
theorem gdBodyPostCode_exec
    {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    (T : GDString ℕ) (P : List ℕ)
    {w patBase outBase idxBase qWorkBase iter found ok : ℕ}
    {x : Data (54 + idx.rPrep + idx.rQuery)}
    (hr4 : x.regs ⟨4, by omega⟩ = patBase)
    (hr5 : x.regs ⟨5, by omega⟩ = outBase)
    (hr7 : x.regs ⟨7, by omega⟩ = idxBase)
    (hr9 : x.regs ⟨9, by omega⟩ = qWorkBase)
    (hr11 : x.regs ⟨11, by omega⟩ = iter)
    (hr12 : x.regs ⟨12, by omega⟩ = found)
    (hr14 : x.regs ⟨14, by omega⟩ = ok)
    (hfound : found ≤ 1)
    (hrep : (T, idxBase, x.mem) ∈ idx.rep)
    (hpat : ok = 1 → x.regs ⟨15, by omega⟩ = (encWordNat P).length ∧
      MemHolds x.mem patBase (encWordNat P))
    (hd1 : MemDisjoint idxBase (idx.idxSpace T) patBase (encWordNat P).length)
    (hd2 : MemDisjoint idxBase (idx.idxSpace T) outBase 1)
    (hd3 : MemDisjoint idxBase (idx.idxSpace T) qWorkBase (idx.workSpace T P))
    (hd4 : MemDisjoint patBase (encWordNat P).length outBase 1)
    (hd5 : MemDisjoint patBase (encWordNat P).length qWorkBase (idx.workSpace T P))
    (hd6 : MemDisjoint outBase 1 qWorkBase (idx.workSpace T P))
    (hfit_q : Fits w (max (max (idxBase + idx.idxSpace T) (patBase + (encWordNat P).length))
      (max (outBase + 1) (qWorkBase + idx.workSpace T P)) + idx.queryWordBound T P + 1))
    (hfit_it : Fits w (iter + 1))
    (hvals : ∀ v ∈ encWordNat P, Fits w v) :
    ∃ y, ExecWithin w (gdBodyPostCode idx.rPrep idx.rQuery idx.hrQuery idx.queryCode) x y
        (tQuery T P + 16) ∧
      (∀ i : Fin 54, i.val ≠ 11 → i.val ≠ 12 → i.val ≠ 19 → i.val ≠ 20 →
        y.regs ⟨i.val, by omega⟩ = x.regs ⟨i.val, by omega⟩) ∧
      y.regs ⟨11, by omega⟩ = iter + 1 ∧
      y.regs ⟨12, by omega⟩ ≤ 1 ∧
      (y.regs ⟨12, by omega⟩ = 1 ↔ found = 1 ∨ (ok = 1 ∧ T.toEDString.Occurs P)) ∧
      (T, idxBase, y.mem) ∈ idx.rep ∧
      (∀ a, ¬(idxBase ≤ a ∧ a < idxBase + idx.idxSpace T) → a ≠ outBase →
        ¬(qWorkBase ≤ a ∧ a < qWorkBase + idx.workSpace T P) → y.mem a = x.mem a) := by
  have hrQ := idx.hrQuery
  have hfit1 : Fits w 1 := hfit_it.of_le (by omega)
  let fQuery : Fin idx.rQuery → Fin (54 + idx.rPrep + idx.rQuery) :=
    fun i ↦ ⟨54 + idx.rPrep + i.val, by omega⟩
  have hfQuery_inj : Function.Injective fQuery := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [fQuery] at this; omega)
  set x1 := x.set ⟨19, by omega⟩ 1
  have he1 : ExecWithin (B := .standard) w (.op (.const ⟨19, by omega⟩ 1)) x x1 1 :=
    (Exec.const (B := .standard) hfit1).within
  have hbranch : ∃ z, ExecWithin w
      (.branch (.eq ⟨14, by omega⟩ ⟨19, by omega⟩)
        (.seq (.op (.copy (fQuery ⟨0, by omega⟩) ⟨7, by omega⟩))
        (.seq (.op (.copy (fQuery ⟨1, by omega⟩) ⟨4, by omega⟩))
        (.seq (.op (.copy (fQuery ⟨2, by omega⟩) ⟨15, by omega⟩))
        (.seq (.op (.copy (fQuery ⟨3, by omega⟩) ⟨5, by omega⟩))
        (.seq (.op (.copy (fQuery ⟨4, by omega⟩) ⟨9, by omega⟩))
        (.seq (idx.queryCode.rename fQuery)
        (.seq (.op (.load ⟨20, by omega⟩ ⟨5, by omega⟩))
        (.seq (.op (.const ⟨19, by omega⟩ 1))
              (.branch (.eq ⟨20, by omega⟩ ⟨19, by omega⟩)
                (.op (.const ⟨12, by omega⟩ 1))
                (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩)))))))))))
        (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩))) x1 z (tQuery T P + 13) ∧
      (∀ i : Fin 54, i.val ≠ 12 → i.val ≠ 19 → i.val ≠ 20 →
        z.regs ⟨i.val, by omega⟩ = x.regs ⟨i.val, by omega⟩) ∧
      z.regs ⟨12, by omega⟩ ≤ 1 ∧
      (z.regs ⟨12, by omega⟩ = 1 ↔ found = 1 ∨ (ok = 1 ∧ T.toEDString.Occurs P)) ∧
      (T, idxBase, z.mem) ∈ idx.rep ∧
      (∀ a, ¬(idxBase ≤ a ∧ a < idxBase + idx.idxSpace T) → a ≠ outBase →
        ¬(qWorkBase ≤ a ∧ a < qWorkBase + idx.workSpace T P) → z.mem a = x.mem a) := by
    by_cases hok1 : ok = 1
    · obtain ⟨hr15, hP_mem⟩ := hpat hok1
      have hcond : (Cond.eq ⟨14, by omega⟩ ⟨19, by omega⟩).Holds x1 := by
        simp [Cond.Holds, x1, Data.set, Function.update, Fin.ext_iff, hr14, hok1]
      set q1 := x1.set (fQuery ⟨0, by omega⟩) idxBase
      set q2 := q1.set (fQuery ⟨1, by omega⟩) patBase
      set q3 := q2.set (fQuery ⟨2, by omega⟩) (encWordNat P).length
      set q4 := q3.set (fQuery ⟨3, by omega⟩) outBase
      set q5 := q4.set (fQuery ⟨4, by omega⟩) qWorkBase
      have hne : ∀ (k : ℕ) (hk : k < 54) (j : Fin idx.rQuery), fQuery j ≠ ⟨k, by omega⟩ :=
        fun _ _ _ h ↦ by have := congrArg Fin.val h; dsimp [fQuery] at this; omega
      have hq1 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨0, by omega⟩) ⟨7, by omega⟩)) x1 q1 1 := by
        have h : x1.regs ⟨7, by omega⟩ = idxBase := by
          simp [x1, Data.set, Function.update, Fin.ext_iff, hr7]
        have hc := (Exec.copy (B := .standard) (w := w) (x := x1)
          (d := fQuery ⟨0, by omega⟩) (s := ⟨7, by omega⟩)).within
        rwa [h] at hc
      have hq2 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨1, by omega⟩) ⟨4, by omega⟩)) q1 q2 1 := by
        have h : q1.regs ⟨4, by omega⟩ = patBase := by
          simp [q1, x1, Data.set, Function.update, (hne 4 (by decide) _).symm, Fin.ext_iff, hr4]
        have hc := (Exec.copy (B := .standard) (w := w) (x := q1)
          (d := fQuery ⟨1, by omega⟩) (s := ⟨4, by omega⟩)).within
        rwa [h] at hc
      have hq3 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨2, by omega⟩) ⟨15, by omega⟩)) q2 q3 1 := by
        have h : q2.regs ⟨15, by omega⟩ = (encWordNat P).length := by
          simp [q2, q1, x1, Data.set, Function.update, (hne 15 (by decide) _).symm, Fin.ext_iff,
            hr15]
        have hc := (Exec.copy (B := .standard) (w := w) (x := q2)
          (d := fQuery ⟨2, by omega⟩) (s := ⟨15, by omega⟩)).within
        rwa [h] at hc
      have hq4 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨3, by omega⟩) ⟨5, by omega⟩)) q3 q4 1 := by
        have h : q3.regs ⟨5, by omega⟩ = outBase := by
          simp [q3, q2, q1, x1, Data.set, Function.update, (hne 5 (by decide) _).symm, Fin.ext_iff,
            hr5]
        have hc := (Exec.copy (B := .standard) (w := w) (x := q3)
          (d := fQuery ⟨3, by omega⟩) (s := ⟨5, by omega⟩)).within
        rwa [h] at hc
      have hq5 : ExecWithin (B := .standard) w
          (.op (.copy (fQuery ⟨4, by omega⟩) ⟨9, by omega⟩)) q4 q5 1 := by
        have h : q4.regs ⟨9, by omega⟩ = qWorkBase := by
          simp [q4, q3, q2, q1, x1, Data.set, Function.update, (hne 9 (by decide) _).symm,
            Fin.ext_iff, hr9]
        have hc := (Exec.copy (B := .standard) (w := w) (x := q4)
          (d := fQuery ⟨4, by omega⟩) (s := ⟨9, by omega⟩)).within
        rwa [h] at hc
      have hq5_mem : q5.mem = x.mem := rfl
      have henc1 : (encBool1 (edOccursBool T.toEDString P)).length = 1 := rfl
      obtain ⟨q6, hq6_exec, hq6_post, hq6_fr⟩ :=
        ExecWithin.rename_post hfQuery_inj
          (idx.query_exec T P w idxBase patBase outBase qWorkBase (q5.comap fQuery)
            (by simp [Data.comap, q5, q4, q3, q2, q1, fQuery, Data.set, Function.update,
              Fin.ext_iff])
            (by simp [Data.comap, q5, q4, q3, q2, fQuery, Data.set, Function.update, Fin.ext_iff])
            (by simp [Data.comap, q5, q4, q3, fQuery, Data.set, Function.update, Fin.ext_iff])
            (by simp [Data.comap, q5, q4, fQuery, Data.set, Function.update, Fin.ext_iff])
            (by simp [Data.comap, q5, Data.set, Function.update])
            (by simpa [Data.comap_mem, hq5_mem] using hrep)
            (by simpa [Data.comap_mem, hq5_mem] using hP_mem)
            hd1 (by simpa [henc1] using hd2) hd3 (by simpa [henc1] using hd4) hd5
            (by simpa [henc1] using hd6) (by simpa [henc1] using hfit_q) hvals)
      obtain ⟨hq6_ans, hq6_rep, hq6_mfr⟩ := hq6_post
      have hq6_host : ∀ i : Fin 54, i.val ≠ 19 →
          q6.regs ⟨i.val, by omega⟩ = x.regs ⟨i.val, by omega⟩ := fun i hi ↦ by
        have hne' : ∀ j : Fin idx.rQuery, fQuery j ≠ ⟨i.val, by omega⟩ := fun j h ↦ by
          have := congrArg Fin.val h; dsimp [fQuery] at this; omega
        rw [hq6_fr ⟨i.val, by omega⟩ hne']
        simp [q5, q4, q3, q2, q1, x1, Data.set, Function.update, (hne' _).symm, Fin.ext_iff, hi]
      have hq6_out : q6.mem outBase = (edOccursBool T.toEDString P).toNat := by
        have h := hq6_ans 0 (by simp [encBool1_eq])
        simpa [Data.comap_mem, encBool1_eq] using h
      set q7 := q6.set ⟨20, by omega⟩ (edOccursBool T.toEDString P).toNat
      set q8 := q7.set ⟨19, by omega⟩ 1
      have hq7 : ExecWithin (B := .standard) w
          (.op (.load ⟨20, by omega⟩ ⟨5, by omega⟩)) q6 q7 1 := by
        have h5 : q6.regs ⟨5, by omega⟩ = outBase := by
          rw [hq6_host ⟨5, by decide⟩ (by decide)]; exact hr5
        have hc := (Exec.load (B := .standard) (w := w) (x := q6)
          (d := ⟨20, by omega⟩) (a := ⟨5, by omega⟩)).within
        rwa [h5, hq6_out] at hc
      have hq8 : ExecWithin (B := .standard) w (.op (.const ⟨19, by omega⟩ 1)) q7 q8 1 :=
        (Exec.const (B := .standard) hfit1).within
      have hq6_12 : q6.regs ⟨12, by omega⟩ = found := by
        rw [hq6_host ⟨12, by decide⟩ (by decide)]; exact hr12
      by_cases hocc : T.toEDString.Occurs P
      · have hb_t : edOccursBool T.toEDString P = true :=
          (edOccursBool_eq_true_iff T.toEDString P).mpr hocc
        have hbr2 : ExecWithin (B := .standard) w
            (.branch (.eq ⟨20, by omega⟩ ⟨19, by omega⟩)
              (.op (.const ⟨12, by omega⟩ 1))
              (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩))) q8 (q8.set ⟨12, by omega⟩ 1) 3 := by
          have hc : (Cond.eq ⟨20, by omega⟩ ⟨19, by omega⟩).Holds q8 := by
            simp [Cond.Holds, q8, q7, Data.set, Function.update, Fin.ext_iff, hb_t]
          exact (ExecWithin.branch_pos hc
            (Exec.const (B := .standard) (x := q8) (d := ⟨12, by omega⟩) hfit1).within).mono
            (by omega)
        refine ⟨q8.set ⟨12, by omega⟩ 1,
          (ExecWithin.branch_pos hcond (hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq
            (hq6_exec.seq (hq7.seq (hq8.seq hbr2))))))))).mono (by omega),
          ?_, ?_, ?_, ?_, ?_⟩
        · intro i h12 h19 h20
          simpa [q8, q7, Data.set, Function.update, Fin.ext_iff, h12, h19, h20] using
            hq6_host i h19
        · simp [Data.set, Function.update]
        · simp [Data.set, Function.update, hok1, hocc]
        · simpa [q8, q7, Data.set_mem, Data.comap_mem] using hq6_rep
        · intro a ha1 ha2 ha3
          have h := hq6_mfr a ha1 (by rw [encBool1_length]; omega) ha3
          simpa [q8, q7, Data.set_mem, Data.comap_mem, hq5_mem] using h
      · have hb_f : edOccursBool T.toEDString P = false := by
          cases hb : edOccursBool T.toEDString P
          · rfl
          · exact absurd ((edOccursBool_eq_true_iff T.toEDString P).mp hb) hocc
        have hbr2 : ExecWithin (B := .standard) w
            (.branch (.eq ⟨20, by omega⟩ ⟨19, by omega⟩)
              (.op (.const ⟨12, by omega⟩ 1))
              (.op (.copy ⟨12, by omega⟩ ⟨12, by omega⟩))) q8 (q8.set ⟨12, by omega⟩ found) 3 := by
          have hc : ¬(Cond.eq ⟨20, by omega⟩ ⟨19, by omega⟩).Holds q8 := by
            simp [Cond.Holds, q8, q7, Data.set, Function.update, Fin.ext_iff, hb_f]
          have hr12' : q8.regs ⟨12, by omega⟩ = found := by
            simp [q8, q7, Data.set, Function.update, Fin.ext_iff, hq6_12]
          have hcp := (Exec.copy (B := .standard) (w := w) (x := q8)
            (d := ⟨12, by omega⟩) (s := ⟨12, by omega⟩)).within
          rw [hr12'] at hcp
          exact (ExecWithin.branch_neg hc hcp).mono (by omega)
        refine ⟨q8.set ⟨12, by omega⟩ found,
          (ExecWithin.branch_pos hcond (hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq
            (hq6_exec.seq (hq7.seq (hq8.seq hbr2))))))))).mono (by omega),
          ?_, ?_, ?_, ?_, ?_⟩
        · intro i h12 h19 h20
          simpa [q8, q7, Data.set, Function.update, Fin.ext_iff, h12, h19, h20] using
            hq6_host i h19
        · simp [Data.set, Function.update, hfound]
        · simp [Data.set, Function.update, hocc]
        · simpa [q8, q7, Data.set_mem, Data.comap_mem] using hq6_rep
        · intro a ha1 ha2 ha3
          have h := hq6_mfr a ha1 (by rw [encBool1_length]; omega) ha3
          simpa [q8, q7, Data.set_mem, Data.comap_mem, hq5_mem] using h
    · have hcond : ¬(Cond.eq ⟨14, by omega⟩ ⟨19, by omega⟩).Holds x1 := by
        simp [Cond.Holds, x1, Data.set, Function.update, Fin.ext_iff, hr14, hok1]
      have hr12' : x1.regs ⟨12, by omega⟩ = found := by
        simp [x1, Data.set, Function.update, Fin.ext_iff, hr12]
      have hcp := (Exec.copy (B := .standard) (w := w) (x := x1)
        (d := ⟨12, by omega⟩) (s := ⟨12, by omega⟩)).within
      rw [hr12'] at hcp
      refine ⟨x1.set ⟨12, by omega⟩ found, (ExecWithin.branch_neg hcond hcp).mono (by omega), ?_,
        ?_, ?_, ?_, ?_⟩
      · intro i h12 h19 _
        simp [x1, Data.set, Function.update, Fin.ext_iff, h12, h19]
      · simp [Data.set, Function.update, hfound]
      · simp [Data.set, Function.update, hok1]
      · simpa [x1, Data.set_mem] using hrep
      · intro _ _ _ _; rfl
  obtain ⟨z, hz_exec, hz_host, hz_12le, hz_12iff, hz_rep, hz_mfr⟩ := hbranch
  set z1 := z.set ⟨19, by omega⟩ 1
  set z2 := z1.set ⟨11, by omega⟩ (iter + 1)
  have hz1 : ExecWithin (B := .standard) w (.op (.const ⟨19, by omega⟩ 1)) z z1 1 :=
    (Exec.const (B := .standard) hfit1).within
  have hz2 : ExecWithin (B := .standard) w
      (.op (.bin .add ⟨11, by omega⟩ ⟨11, by omega⟩ ⟨19, by omega⟩)) z1 z2 1 := by
    have h11 : z1.regs ⟨11, by omega⟩ = iter := by
      have hne : (⟨11, by omega⟩ : Fin (54 + idx.rPrep + idx.rQuery)) ≠ ⟨19, by omega⟩ :=
        Fin.ne_of_val_ne (by simp)
      simp only [z1, Data.set_regs, Function.update_of_ne hne]
      rw [hz_host ⟨11, by decide⟩ (by decide) (by decide) (by decide), hr11]
    have h19 : z1.regs ⟨19, by omega⟩ = 1 := by simp [z1, Data.set, Function.update]
    have hfit_eval : Fits w (BinOp.add.eval (z1.regs ⟨11, by omega⟩) (z1.regs ⟨19, by omega⟩)) := by
      simp only [BinOp.eval, h11, h19]; exact hfit_it
    have hbin := (Exec.bin (w := w) (x := z1) (f := .add)
      (d := ⟨11, by omega⟩) (i := ⟨11, by omega⟩) (j := ⟨19, by omega⟩) hfit_eval).within
    simpa only [BinOp.eval, h11, h19, z2] using hbin
  refine ⟨z2, (he1.seq (hz_exec.seq (hz1.seq hz2))).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h11 h12 h19 h20
    simpa [z2, z1, Data.set, Function.update, Fin.ext_iff, h11, h19] using hz_host i h12 h19 h20
  · simp [z2, Data.set, Function.update]
  · simp [z2, z1, Data.set, Function.update, Fin.ext_iff, hz_12le]
  · simp [z2, z1, Data.set, Function.update, Fin.ext_iff, hz_12iff]
  · simpa [z2, z1, Data.set_mem] using hz_rep
  · intro a ha1 ha2 ha3
    simpa [z2, z1, Data.set_mem] using hz_mfr a ha1 ha2 ha3

/-- Single-iteration specification of the inner query loop in `gdCliqueDeciderCode`, parameterized
by an already-preprocessed group text `T`. -/
theorem gdCliqueInnerStep_exec
    {tPrep : GDString ℕ → ℕ} {tQuery : GDString ℕ → List ℕ → ℕ}
    (idx : WordRAMOnlineIndex (GDString ℕ) (List ℕ) Bool
      (fun T P ↦ edOccursBool T.toEDString P) encGDStringNat encWordNat encBool1 tPrep tQuery)
    (G : GraphInput) (T : GDString ℕ)
    {k w inBase workBase textLen cap g ng grp maxQT maxQW maxQWB it : ℕ}
    (hk : 3 ≤ k) (hn : 0 < G.dim) (hit : it < G.dim ^ (k - 2))
    {z : Data (54 + idx.rPrep + idx.rQuery)}
    (hz1 : z.regs ⟨1, by omega⟩ = cap) (hz2 : z.regs ⟨2, by omega⟩ = workBase)
    (hz3 : z.regs ⟨3, by omega⟩ = G.dim) (hz4 : z.regs ⟨4, by omega⟩ = workBase + (k - 2))
    (hz5 : z.regs ⟨5, by omega⟩ =
      workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1))
    (hz6 : z.regs ⟨6, by omega⟩ =
      workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1)
    (hz7 : z.regs ⟨7, by omega⟩ =
      workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 + textLen)
    (hz8 : z.regs ⟨8, by omega⟩ = inBase)
    (hz9 : z.regs ⟨9, by omega⟩ =
      workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 + textLen + cap)
    (hz10 : z.regs ⟨10, by omega⟩ = G.dim ^ (k - 2))
    (hz11 : z.regs ⟨11, by omega⟩ = it)
    (hz13 : z.regs ⟨13, by omega⟩ = k - 2)
    (hz16 : z.regs ⟨16, by omega⟩ = g) (hz17 : z.regs ⟨17, by omega⟩ = ng)
    (hz18 : z.regs ⟨18, by omega⟩ = grp)
    (hz12le : z.regs ⟨12, by omega⟩ ≤ 1)
    (hzG : MemHolds z.mem inBase G.enc) (hin : inBase + G.enc.length ≤ workBase)
    (hzRep : (T, workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 + textLen,
      z.mem) ∈ idx.rep)
    (hsp : idx.idxSpace T ≤ cap)
    (hqt_le : tQuery T (gdCliquePattern G.dim (gdTupleFin G.dim (k - 2) it hn)) ≤ maxQT)
    (hqw_le : idx.workSpace T (gdCliquePattern G.dim (gdTupleFin G.dim (k - 2) it hn)) ≤ maxQW)
    (hqb_le : idx.queryWordBound T
      (gdCliquePattern G.dim (gdTupleFin G.dim (k - 2) it hn)) ≤ maxQWB)
    (hfit_pre : Fits w (max it (workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1)) +
      G.dim + k + 10))
    (hfit_qmax : Fits w (workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 +
      textLen + cap + maxQW + maxQWB + 1))
    (hfit_it : Fits w (it + 1))
    (hP_vals : ∀ v ∈ encWordNat (gdCliquePattern G.dim (gdTupleFin G.dim (k - 2) it hn)),
      Fits w v) :
    ∃ z2, ExecWithin w
        (.seq (gdBodyPreCode.rename fun i : Fin 54 ↦ ⟨i.val, by omega⟩)
          (gdBodyPostCode idx.rPrep idx.rQuery idx.hrQuery idx.queryCode)) z z2
        (7 * k * G.dim + 20 * k * k + 60 * k + 96 + maxQT) ∧
      z2.regs ⟨1, by omega⟩ = cap ∧ z2.regs ⟨2, by omega⟩ = workBase ∧
      z2.regs ⟨3, by omega⟩ = G.dim ∧ z2.regs ⟨4, by omega⟩ = workBase + (k - 2) ∧
      z2.regs ⟨5, by omega⟩ = workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) ∧
      z2.regs ⟨6, by omega⟩ = workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 ∧
      z2.regs ⟨7, by omega⟩ =
        workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 + textLen ∧
      z2.regs ⟨8, by omega⟩ = inBase ∧
      z2.regs ⟨9, by omega⟩ =
        workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 + textLen + cap ∧
      z2.regs ⟨10, by omega⟩ = G.dim ^ (k - 2) ∧ z2.regs ⟨11, by omega⟩ = it + 1 ∧
      z2.regs ⟨13, by omega⟩ = k - 2 ∧ z2.regs ⟨16, by omega⟩ = g ∧ z2.regs ⟨17, by omega⟩ = ng ∧
      z2.regs ⟨18, by omega⟩ = grp ∧ z2.regs ⟨12, by omega⟩ ≤ 1 ∧
      (z2.regs ⟨12, by omega⟩ = 1 ↔ z.regs ⟨12, by omega⟩ = 1 ∨
        (G.toSimpleGraph.IsNClique (k - 2) (gdTupleFin G.dim (k - 2) it hn).toFinset ∧
          T.toEDString.Occurs (gdCliquePattern G.dim (gdTupleFin G.dim (k - 2) it hn)))) ∧
      MemHolds z2.mem inBase G.enc ∧
      (T, workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 + textLen,
        z2.mem) ∈ idx.rep := by
  let fHost : Fin 54 → Fin (54 + idx.rPrep + idx.rQuery) := fun i ↦ ⟨i.val, by omega⟩
  have hfHost_inj : Function.Injective fHost := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [fHost] at this; omega)
  set patSpace := (k - 1) * G.dim + 3 * (k - 2) + 1
  set patBase := workBase + (k - 2)
  set outBase := patBase + patSpace
  set textBase := outBase + 1
  set idxBase := textBase + textLen
  set qWorkBase := idxBase + cap
  set S := gdTupleFin G.dim (k - 2) it hn
  set P := gdCliquePattern G.dim S
  have hSlen : S.length = k - 2 := gdTupleFin_length G.dim (k - 2) it hn
  have hP_len : (encWordNat P).length = patSpace := by
    rw [encWordNat_length, gdCliquePattern_length, hSlen]
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [hk1]
  obtain ⟨z1, hz1_exec, hz1_post, _⟩ :=
    ExecWithin.rename_post hfHost_inj
      (gdBodyPreCode_exec G hk hit (w := w) (inBase := inBase) (workBase := workBase)
        (outBase := outBase) (textBase := textBase) (idxBase := idxBase)
        (idxSpaceCap := cap) (qWorkBase := qWorkBase) (total := G.dim ^ (k - 2)) (iter := it)
        (found := z.regs ⟨12, by omega⟩) (g := g) (ng := ng) (grp := grp) (x := z.comap fHost)
        (by simpa [Data.comap, fHost] using hz1) (by simpa [Data.comap, fHost] using hz2)
        (by simpa [Data.comap, fHost] using hz3) (by simpa [Data.comap, fHost] using hz4)
        (by simpa [Data.comap, fHost] using hz5) (by simpa [Data.comap, fHost] using hz6)
        (by simpa [Data.comap, fHost] using hz7) (by simpa [Data.comap, fHost] using hz8)
        (by simpa [Data.comap, fHost] using hz9) (by simpa [Data.comap, fHost] using hz10)
        (by simpa [Data.comap, fHost] using hz11) rfl
        (by simpa [Data.comap, fHost] using hz13) (by simpa [Data.comap, fHost] using hz16)
        (by simpa [Data.comap, fHost] using hz17) (by simpa [Data.comap, fHost] using hz18)
        (by simpa [Data.comap_mem] using hzG) hin hfit_pre)
  obtain ⟨hz1_1, hz1_2, hz1_3, hz1_4, hz1_5, hz1_6, hz1_7, hz1_8, hz1_9, hz1_10, hz1_11,
    hz1_12, hz1_13, hz1_16, hz1_17, hz1_18, _, hz1_14iff, hz1_pat, hz1_mfr⟩ := hz1_post
  have hz1_G : MemHolds z1.mem inBase G.enc :=
    hzG.of_eq_on fun a _ ha2 ↦ by
      have h := hz1_mfr a (fun ⟨hge, _⟩ ↦ Nat.not_le_of_lt (Nat.lt_of_lt_of_le ha2 hin) hge)
      simpa [Data.comap_mem] using h
  have hz1_rep : (T, idxBase, z1.mem) ∈ idx.rep :=
    idx.rep_frame T idxBase z.mem z1.mem (fun a ha1 _ ↦ by
      have hle : workBase + (k - 2) + patSpace ≤ idxBase :=
        Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ textLen)
      have h := hz1_mfr a (fun ⟨_, hlt'⟩ ↦ Nat.not_le_of_lt hlt' (Nat.le_trans hle ha1))
      simpa [Data.comap_mem] using h) hzRep
  have hfit_q : Fits w (max (max (idxBase + idx.idxSpace T) (patBase + (encWordNat P).length))
      (max (outBase + 1) (qWorkBase + idx.workSpace T P)) + idx.queryWordBound T P + 1) := by
    have h1 : idxBase + idx.idxSpace T ≤ qWorkBase := Nat.add_le_add_left hsp idxBase
    have h2 : patBase + (encWordNat P).length ≤ qWorkBase := by
      rw [hP_len]
      exact Nat.le_trans (Nat.le_add_right _ 1)
        (Nat.le_trans (Nat.le_add_right _ textLen) (Nat.le_add_right _ cap))
    have h3 : outBase + 1 ≤ qWorkBase :=
      Nat.le_trans (Nat.le_add_right _ textLen) (Nat.le_add_right _ cap)
    have h4 : qWorkBase + idx.workSpace T P ≤ qWorkBase + maxQW :=
      Nat.add_le_add_left hqw_le qWorkBase
    have hmax : max (max (idxBase + idx.idxSpace T) (patBase + (encWordNat P).length))
        (max (outBase + 1) (qWorkBase + idx.workSpace T P)) ≤ qWorkBase + maxQW :=
      max_le (max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_right _ _)))
        (max_le (h3.trans (Nat.le_add_right _ _)) h4)
    exact hfit_qmax.of_le (Nat.add_le_add_right (Nat.add_le_add hmax hqb_le) 1)
  have hd_pat_out : patBase + (encWordNat P).length ≤ outBase := by rw [hP_len]
  have hd_out_idx : outBase + 1 ≤ idxBase := Nat.le_add_right _ _
  have hd_pat_idx : patBase + (encWordNat P).length ≤ idxBase :=
    Nat.le_trans hd_pat_out (Nat.le_trans (Nat.le_add_right _ 1) hd_out_idx)
  have hd_idx_qw : idxBase + idx.idxSpace T ≤ qWorkBase := Nat.add_le_add_left hsp _
  have hd_pat_qw : patBase + (encWordNat P).length ≤ qWorkBase :=
    Nat.le_trans hd_pat_idx (Nat.le_add_right _ _)
  have hd_out_qw : outBase + 1 ≤ qWorkBase := Nat.le_trans hd_out_idx (Nat.le_add_right _ _)
  obtain ⟨z2, hz2_exec, hz2_host, hz2_11, hz2_12le, hz2_12iff, hz2_rep, hz2_mfr⟩ :=
    gdBodyPostCode_exec idx T P (w := w) (patBase := patBase) (outBase := outBase)
      (idxBase := idxBase) (qWorkBase := qWorkBase) (iter := it)
      (found := z.regs ⟨12, by omega⟩) (ok := z1.regs ⟨14, by omega⟩) (x := z1)
      (by simpa [Data.comap, fHost] using hz1_4) (by simpa [Data.comap, fHost] using hz1_5)
      (by simpa [Data.comap, fHost] using hz1_7) (by simpa [Data.comap, fHost] using hz1_9)
      (by simpa [Data.comap, fHost] using hz1_11) (by simpa [Data.comap, fHost] using hz1_12)
      rfl hz12le hz1_rep
      (fun h14 ↦ by
        obtain ⟨h15, hm⟩ := hz1_pat (by simpa [Data.comap, fHost] using h14)
        exact ⟨by simpa [Data.comap, fHost, P, S] using h15,
          by simpa only [Data.comap_mem] using hm⟩)
      (Or.inr hd_pat_idx) (Or.inr hd_out_idx) (Or.inl hd_idx_qw)
      (Or.inl hd_pat_out) (Or.inl hd_pat_qw) (Or.inl hd_out_qw)
      hfit_q hfit_it hP_vals
  have hz2_G : MemHolds z2.mem inBase G.enc :=
    hz1_G.of_eq_on fun a _ ha2 ↦ by
      have hlt_wb : a < workBase := Nat.lt_of_lt_of_le ha2 hin
      have hlt_ob : a < outBase := Nat.lt_of_lt_of_le hlt_wb
        (Nat.le_trans (Nat.le_add_right _ (k - 2)) (Nat.le_add_right _ patSpace))
      have hlt_ib : a < idxBase := Nat.lt_of_lt_of_le hlt_ob
        (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ textLen))
      have hlt_qw : a < qWorkBase := Nat.lt_of_lt_of_le hlt_ib (Nat.le_add_right _ cap)
      exact hz2_mfr a (fun ⟨h, _⟩ ↦ Nat.not_le_of_lt hlt_ib h) (Nat.ne_of_lt hlt_ob)
        (fun ⟨h, _⟩ ↦ Nat.not_le_of_lt hlt_qw h)
  have hkr : ∀ (i : Fin 54), i.val ≠ 11 → i.val ≠ 12 → i.val ≠ 19 → i.val ≠ 20 →
      ∀ {v}, (z1.comap fHost).regs i = v → z2.regs ⟨i.val, by omega⟩ = v :=
    fun i h1 h2 h3 h4 _ hv ↦ by
      rw [hz2_host i h1 h2 h3 h4]; simpa [Data.comap, fHost] using hv
  have h14_iff : z1.regs ⟨14, by omega⟩ = 1 ↔ G.toSimpleGraph.IsNClique (k - 2) S.toFinset := by
    simpa [Data.comap, fHost] using hz1_14iff
  refine ⟨z2, (hz1_exec.seq hz2_exec).mono (by clear * - hqt_le; omega),
    hkr ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_1,
    hkr ⟨2, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_2,
    hkr ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_3,
    hkr ⟨4, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_4,
    hkr ⟨5, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_5,
    hkr ⟨6, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_6,
    hkr ⟨7, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_7,
    hkr ⟨8, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_8,
    hkr ⟨9, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_9,
    hkr ⟨10, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_10,
    hz2_11,
    hkr ⟨13, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_13,
    hkr ⟨16, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_16,
    hkr ⟨17, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_17,
    hkr ⟨18, by decide⟩ (by decide) (by decide) (by decide) (by decide) hz1_18,
    hz2_12le, by rw [hz2_12iff, h14_iff], hz2_G, hz2_rep⟩

end Papers.arxiv_2607_08566

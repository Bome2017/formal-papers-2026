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
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3 (Helper): Verified Word-RAM Builder for the OMv-to-AP Text Gadget

This module implements and verifies `writeAPTextCode`, the `O(n^3)`-instruction `Cslib.WordRAM`
routine translating an `n × n` Boolean matrix `M` into the Active-Prefix text
`encAPText (omvToAPText M)` (`P = a^n b a^n`, `S = { s_{i,j} | M[i,j] = 1 }` in canonical sorted
order).

## Main definitions

* `Papers.arxiv_2607_08566.writeAPTextCode`: deterministic width-independent 14-register
  Word-RAM routine constructing `encAPText (omvToAPText M)` in memory.

## Main results

* `Papers.arxiv_2607_08566.writeAPTextCode_exec`: exact functional correctness, memory framing,
  and `30 * (n + 1)^3 + 40` instruction bound.

## References

* E. Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  `arXiv:2607.08566`, Section 4.3.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-- Verified Word-RAM helper: writes `encAPText (omvToAPText M)` at `[reg 1, reg 1 + outLen)`
reading `encBoolMatrix M` from `reg 0`, storing `outLen` into `reg 2` (14 registers, `O(n^3)`
instructions).

Registers:
- `0`: `inBase` (preserved), `1`: `dstBase` (preserved), `2`: `outLen` (written at end)
- `3`: `n`, `4`: write cursor `cur`, `5`: `cardAddr`, `6`: `cardCount`,
- `7`: outer loop `j`, `8`: inner loop `i`, `9`: inner write loop `t`, `10`: loop bound `lim`,
- `11`: scratch address / arithmetic, `12`: scratch constant / value, `13`: scratch `0`/`1`. -/
def writeAPTextCode : Code .standard 14 :=
  -- Phase 1: write `[2*n + 1] ++ 0^n ++ [1] ++ 0^n ++ [0]` at `dstBase`
  .seq
    (.seq (.op (.load 3 0))
    (.seq (.op (.copy 4 1))
    (.seq (.op (.bin .add 11 3 3))
    (.seq (.op (.const 12 1))
    (.seq (.op (.bin .add 11 11 12))
    (.seq (.op (.store 4 11))
    (.seq (.op (.bin .add 4 4 12))
    (.seq (.op (.const 9 0))
    (.seq (.op (.const 13 0))
    (.seq (.loop (.lt 9 3)
      (.seq (.op (.store 4 13))
      (.seq (.op (.const 12 1))
      (.seq (.op (.bin .add 4 4 12))
            (.op (.bin .add 9 9 12))))))
    (.seq (.op (.const 12 1))
    (.seq (.op (.store 4 12))
    (.seq (.op (.bin .add 4 4 12))
    (.seq (.op (.const 9 0))
    (.seq (.loop (.lt 9 3)
      (.seq (.op (.store 4 13))
      (.seq (.op (.const 12 1))
      (.seq (.op (.bin .add 4 4 12))
            (.op (.bin .add 9 9 12))))))
    (.seq (.op (.copy 5 4))
    (.seq (.op (.store 4 13))
    (.seq (.op (.const 12 1))
    (.seq (.op (.bin .add 4 4 12))
          (.op (.const 6 0)))))))))))))))))))))
  -- Phase 2: double loop `for j = 0 .. n - 1`: `for i = 0 .. n - 1`:
  (.seq (.op (.const 7 0))
  (.seq (.loop (.lt 7 3)
    (.seq (.op (.const 8 0))
    (.seq (.loop (.lt 8 3)
      -- Load `M[i, j]` from `inBase + 1 + i * n + j`
      (.seq (.op (.bin .mul 11 8 3))
      (.seq (.op (.bin .add 11 11 7))
      (.seq (.op (.bin .add 11 11 0))
      (.seq (.op (.const 12 1))
      (.seq (.op (.bin .add 11 11 12))
      (.seq (.op (.load 11 11))
      -- If `M[i, j] == 1`:
      (.seq (.branch (.eq 11 12)
        -- `cardCount += 1`
        (.seq (.op (.bin .add 6 6 12))
        -- `lim = (n - 1) - j` in r10
        (.seq (.op (.bin .sub 10 3 12))
        (.seq (.op (.bin .sub 10 10 7))
        -- Write string length `lim + 1 + (i + 1) = lim + i + 2`
        (.seq (.op (.bin .add 11 10 8))
        (.seq (.op (.const 12 2))
        (.seq (.op (.bin .add 11 11 12))
        (.seq (.op (.store 4 11))
        (.seq (.op (.const 12 1))
        (.seq (.op (.bin .add 4 4 12))
        -- Write `lim` zeros (`a^{n - 1 - j}`)
        (.seq (.op (.const 9 0))
        (.seq (.loop (.lt 9 10)
          (.seq (.op (.store 4 13))
          (.seq (.op (.const 12 1))
          (.seq (.op (.bin .add 4 4 12))
                (.op (.bin .add 9 9 12))))))
        -- Write `1` (`b`)
        (.seq (.op (.const 12 1))
        (.seq (.op (.store 4 12))
        (.seq (.op (.bin .add 4 4 12))
        -- Write `i + 1` zeros (`a^{i + 1}`)
        (.seq (.op (.bin .add 10 8 12))
        (.seq (.op (.const 9 0))
        (.loop (.lt 9 10)
          (.seq (.op (.store 4 13))
          (.seq (.op (.const 12 1))
          (.seq (.op (.bin .add 4 4 12))
                (.op (.bin .add 9 9 12))))))))))))))))))))))
        -- Else no-op (copy r13 to r13)
        (.op (.copy 13 13)))
      -- `i += 1`
      (.seq (.op (.const 12 1))
            (.op (.bin .add 8 8 12)))))))))))
    -- `j += 1`
    (.seq (.op (.const 12 1))
          (.op (.bin .add 7 7 12))))))
  -- Phase 3: store final `cardCount` at `cardAddr` and compute `outLen = cur - dstBase` into r2
  (.seq (.op (.store 5 6))
        (.op (.bin .sub 2 4 1)))))

theorem writeAPTextCode_isRandFree : writeAPTextCode.IsRandFree := by
  decide

theorem writeAPTextCode_noWidth : ¬writeAPTextCode.ReadsWidth := by
  decide

/-- Reusable inner loop helper: appends `count` zeros starting at `cur` (stored in r4),
assuming `r9 = 0`, advancing r4 by `count` in `count * 6 + 2` instructions. -/
private lemma writeZerosLoop_exec {w cur count : ℕ} {x : Data 14}
    (hr4 : x.regs 4 = cur)
    (hr9 : x.regs 9 = 0)
    (hr10 : x.regs 10 = count)
    (hr13 : x.regs 13 = 0)
    (hfit : Fits w (cur + count + 1))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin (B := .standard) w
        (.loop (.lt 9 10)
          (.seq (.op (.store 4 13))
            (.seq (.op (.const 12 1))
              (.seq (.op (.bin .add 4 4 12))
                    (.op (.bin .add 9 9 12))))))
        x y (count * 6 + 2) ∧
      y.regs 4 = cur + count ∧
      y.regs 10 = count ∧
      y.regs 13 = 0 ∧
      (∀ r : Fin 14, r.val ≠ 4 → r.val ≠ 9 → r.val ≠ 12 → y.regs r = x.regs r) ∧
      (∀ t < count, y.mem (cur + t) = 0) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + count) → y.mem a = x.mem a) := by
  let P : ℕ → Data 14 → Prop := fun k y ↦
    y.regs 4 = cur + k ∧
    y.regs 10 = count ∧
    y.regs 13 = 0 ∧
    (∀ r : Fin 14, r.val ≠ 4 → r.val ≠ 9 → r.val ≠ 12 → y.regs r = x.regs r) ∧
    (∀ t < k, y.mem (cur + t) = 0) ∧
    (∀ a, ¬(cur ≤ a ∧ a < cur + k) → y.mem a = x.mem a)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := count) (T := 4)
    (index := 9) (limit := 10) P
    (fun y hy ↦ hy.2.1)
    (fun y hy hlt ↦ by
      obtain ⟨hy4, hy10, hy13, hreg, hwr, hfr⟩ := hy
      set k := y.regs 9
      have hfit_c1 : Fits w (cur + k + 1) := hfit.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
      set y1 := y.write (cur + k) 0
      set y2 := y1.set 12 1
      set y3 := y2.set 4 (cur + k + 1)
      set y4 := y3.set 9 (k + 1)
      refine ⟨y4, ?_, ?_, by simp [y4]⟩
      · have s1 : ExecWithin (B :=
        .standard) w (.op (.store 4 13)) y y1 1 := by
          have h := (Exec.store (B := .standard) (w := w) (x := y)
            (a := 4) (s := 13)).within
          simpa [y1, hy4, hy13] using h
        have s2 : ExecWithin (B := .standard) w (.op (.const 12 1)) y1 y2 1 :=
          (Exec.const (B := .standard) hfit1).within
        have hy2_4 : y2.regs 4 = cur + k := by simp [y2, y1, hy4]
        have hy2_12 : y2.regs 12 = 1 := by simp [y2]
        have s3 : ExecWithin (B :=
          .standard) w (.op (.bin .add 4 4 12))
            y2 y3 1 := by
          have h := (Exec.bin (w := w) (x := y2) (f := .add)
            (d := 4) (i := 4) (j := 12)
            (by simp [BinOp.eval, hy2_4, hy2_12, hfit_c1])).within
          simpa [y3, BinOp.eval, hy2_4, hy2_12] using h
        have hy3_9 : y3.regs 9 = k := by simp [y3, y2, y1, k]
        have hy3_12 : y3.regs 12 = 1 := by simp [y3, y2]
        have s4 : ExecWithin (B :=
          .standard) w (.op (.bin .add 9 9 12))
            y3 y4 1 := by
          have h := (Exec.bin (w := w) (x := y3) (f := .add)
            (d := 9) (i := 9) (j := 12)
            (by simp [BinOp.eval, hy3_9, hy3_12, hfit_k1])).within
          simpa [y4, BinOp.eval, hy3_9, hy3_12] using h
        exact s1.seq (s2.seq (s3.seq s4))
      · refine ⟨by simp [y4, y3]; omega, by simp [y4, y3, y2, y1, hy10],
          by simp [y4, y3, y2, y1, hy13], fun r hr4 hr9 hr12 ↦ ?_, ?_⟩
        · have hne4 : r ≠ 4 := fun h ↦ hr4 (congrArg Fin.val h)
          have hne9 : r ≠ 9 := fun h ↦ hr9 (congrArg Fin.val h)
          have hne12 : r ≠ 12 := fun h ↦ hr12 (congrArg Fin.val h)
          simp only [y4, y3, y2, y1, Data.set_regs_of_ne hne9, Data.set_regs_of_ne hne4,
            Data.set_regs_of_ne hne12, Data.write_regs_apply]
          exact hreg r hr4 hr9 hr12
        · have hstep := prefix_write_step hwr hfr (e := fun _ ↦ 0)
            (z := Function.update y.mem (cur + k) 0) rfl
          simpa [y4, y3, y2, y1] using hstep)
    (x := x) (by omega)
    ⟨by omega, hr10, hr13, fun _ _ _ _ ↦ rfl,
      fun t ht ↦ by rw [hr9] at ht; exact absurd ht (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  obtain ⟨y, hy, ⟨hy4, hy10, hy13, hreg, hwr, hfr⟩, _⟩ := hloop
  exact ⟨y, hy.mono (by omega), hy4, hy10, hy13, hreg, hwr, hfr⟩

/-- Variant of `writeZerosLoop_exec` using limit register `r3` (assuming `r9 = 0`). -/
private lemma writeZerosLoopR3_exec {w cur count : ℕ} {x : Data 14}
    (hr3 : x.regs 3 = count)
    (hr4 : x.regs 4 = cur)
    (hr9 : x.regs 9 = 0)
    (hr13 : x.regs 13 = 0)
    (hfit : Fits w (cur + count + 1))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin (B := .standard) w
        (.loop (.lt 9 3)
          (.seq (.op (.store 4 13))
            (.seq (.op (.const 12 1))
              (.seq (.op (.bin .add 4 4 12))
                    (.op (.bin .add 9 9 12))))))
        x y (count * 6 + 2) ∧
      y.regs 3 = count ∧
      y.regs 4 = cur + count ∧
      y.regs 13 = 0 ∧
      (∀ r : Fin 14, r.val ≠ 4 → r.val ≠ 9 → r.val ≠ 12 → y.regs r = x.regs r) ∧
      (∀ t < count, y.mem (cur + t) = 0) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + count) → y.mem a = x.mem a) := by
  let P : ℕ → Data 14 → Prop := fun k y ↦
    y.regs 3 = count ∧
    y.regs 4 = cur + k ∧
    y.regs 13 = 0 ∧
    (∀ r : Fin 14, r.val ≠ 4 → r.val ≠ 9 → r.val ≠ 12 → y.regs r = x.regs r) ∧
    (∀ t < k, y.mem (cur + t) = 0) ∧
    (∀ a, ¬(cur ≤ a ∧ a < cur + k) → y.mem a = x.mem a)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := count) (T := 4)
    (index := 9) (limit := 3) P
    (fun y hy ↦ hy.1)
    (fun y hy hlt ↦ by
      obtain ⟨hy3, hy4, hy13, hreg, hwr, hfr⟩ := hy
      set k := y.regs 9
      have hfit_c1 : Fits w (cur + k + 1) := hfit.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
      set y1 := y.write (cur + k) 0
      set y2 := y1.set 12 1
      set y3 := y2.set 4 (cur + k + 1)
      set y4 := y3.set 9 (k + 1)
      refine ⟨y4, ?_, ?_, by simp [y4]⟩
      · have s1 : ExecWithin (B :=
        .standard) w (.op (.store 4 13)) y y1 1 := by
          have h := (Exec.store (B := .standard) (w := w) (x := y)
            (a := 4) (s := 13)).within
          simpa [y1, hy4, hy13] using h
        have s2 : ExecWithin (B := .standard) w (.op (.const 12 1)) y1 y2 1 :=
          (Exec.const (B := .standard) hfit1).within
        have hy2_4 : y2.regs 4 = cur + k := by simp [y2, y1, hy4]
        have hy2_12 : y2.regs 12 = 1 := by simp [y2]
        have s3 : ExecWithin (B :=
          .standard) w (.op (.bin .add 4 4 12))
            y2 y3 1 := by
          have h := (Exec.bin (w := w) (x := y2) (f := .add)
            (d := 4) (i := 4) (j := 12)
            (by simp [BinOp.eval, hy2_4, hy2_12, hfit_c1])).within
          simpa [y3, BinOp.eval, hy2_4, hy2_12] using h
        have hy3_9 : y3.regs 9 = k := by simp [y3, y2, y1, k]
        have hy3_12 : y3.regs 12 = 1 := by simp [y3, y2]
        have s4 : ExecWithin (B :=
          .standard) w (.op (.bin .add 9 9 12))
            y3 y4 1 := by
          have h := (Exec.bin (w := w) (x := y3) (f := .add)
            (d := 9) (i := 9) (j := 12)
            (by simp [BinOp.eval, hy3_9, hy3_12, hfit_k1])).within
          simpa [y4, BinOp.eval, hy3_9, hy3_12] using h
        exact s1.seq (s2.seq (s3.seq s4))
      · refine ⟨by simp [y4, y3, y2, y1, hy3], by simp [y4, y3]; omega,
          by simp [y4, y3, y2, y1, hy13], fun r hr4 hr9 hr12 ↦ ?_, ?_⟩
        · have hne4 : r ≠ 4 := fun h ↦ hr4 (congrArg Fin.val h)
          have hne9 : r ≠ 9 := fun h ↦ hr9 (congrArg Fin.val h)
          have hne12 : r ≠ 12 := fun h ↦ hr12 (congrArg Fin.val h)
          simp only [y4, y3, y2, y1, Data.set_regs_of_ne hne9, Data.set_regs_of_ne hne4,
            Data.set_regs_of_ne hne12, Data.write_regs_apply]
          exact hreg r hr4 hr9 hr12
        · have hstep := prefix_write_step hwr hfr (e := fun _ ↦ 0)
            (z := Function.update y.mem (cur + k) 0) rfl
          simpa [y4, y3, y2, y1] using hstep)
    (x := x) (by omega)
    ⟨hr3, by omega, hr13, fun _ _ _ _ ↦ rfl,
      fun t ht ↦ by rw [hr9] at ht; exact absurd ht (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  obtain ⟨y, hy, ⟨hy3, hy4, hy13, hreg, hwr, hfr⟩, _⟩ := hloop
  exact ⟨y, hy.mono (by omega), hy3, hy4, hy13, hreg, hwr, hfr⟩

/-- Encoded flat string list prefix up to `(j, i)`. -/
private def apEncFlatPrefix (M : OMvMatrix) (j i : ℕ) : List ℕ :=
  (((List.finRange M.dim).take j).flatMap fun j' ↦
      (List.finRange M.dim).filterMap fun i' ↦
        if M.entry i' j' then some (apStr M.dim i' j') else none).flatMap
    (fun s ↦ s.length :: s.map Bool.toNat) ++
  if hj : j < M.dim then
    (((List.finRange M.dim).take i).filterMap fun i' ↦
      if M.entry i' ⟨j, hj⟩ then some (apStr M.dim i' ⟨j, hj⟩) else none).flatMap
      (fun s ↦ s.length :: s.map Bool.toNat)
  else []

private def apCountPrefix (M : OMvMatrix) (j i : ℕ) : ℕ :=
  (((List.finRange M.dim).take j).flatMap fun j' ↦
      (List.finRange M.dim).filterMap fun i' ↦
        if M.entry i' j' then some (apStr M.dim i' j') else none).length +
  if hj : j < M.dim then
    (((List.finRange M.dim).take i).filterMap fun i' ↦
      if M.entry i' ⟨j, hj⟩ then some (apStr M.dim i' ⟨j, hj⟩) else none).length
  else 0

private lemma apEncFlatPrefix_add_le (M : OMvMatrix) (j i : ℕ) :
    (2 * M.dim + 3) + (apEncFlatPrefix M j i).length ≤ (encAPText (omvToAPText M)).length := by
  have hfull : (encAPText (omvToAPText M)).length =
      (2 * M.dim + 3) +
        ((apStringList M).flatMap fun s ↦ s.length :: s.map Bool.toNat).length := by
    simp [encAPText_eq, omvToAPText_pat, omvToAPText_strs, sort_apStringSet, apPattern_length]
    omega
  rw [hfull]
  have hsub : (apEncFlatPrefix M j i).length ≤
      ((apStringList M).flatMap fun s ↦ s.length :: s.map Bool.toNat).length := by
    by_cases hj : j < M.dim
    · have htake_j : List.finRange M.dim =
          (List.finRange M.dim).take j ++ [⟨j, hj⟩] ++ (List.finRange M.dim).drop (j + 1) := by
        have hd := List.drop_eq_getElem_cons (by simp [hj] : j < (List.finRange M.dim).length)
        have hg : (List.finRange M.dim)[j]'(by simp [hj]) = ⟨j, hj⟩ := by simp
        rw [List.append_assoc, List.singleton_append, ← hg, ← hd, List.take_append_drop]
      have htake_i : List.finRange M.dim =
          (List.finRange M.dim).take i ++ (List.finRange M.dim).drop i :=
        (List.take_append_drop i _).symm
      simp only [apEncFlatPrefix, hj, ↓reduceDIte, List.length_append]
      conv_rhs =>
        rw [apStringList_eq]
        arg 1; arg 2; arg 2
        rw [htake_j]
      simp only [List.flatMap_append, List.flatMap_singleton, List.length_append]
      have hmid : ((((List.finRange M.dim).take i).filterMap fun i' ↦
            if M.entry i' ⟨j, hj⟩ then some (apStr M.dim i' ⟨j, hj⟩) else none).flatMap
            fun s ↦ s.length :: s.map Bool.toNat).length ≤
          (((List.finRange M.dim).filterMap fun i' ↦
            if M.entry i' ⟨j, hj⟩ then some (apStr M.dim i' ⟨j, hj⟩) else none).flatMap
            fun s ↦ s.length :: s.map Bool.toNat).length := by
        conv_rhs => rw [htake_i]
        simp only [List.filterMap_append, List.flatMap_append, List.length_append]
        omega
      omega
    · simp only [apEncFlatPrefix, hj, ↓reduceDIte, List.append_nil]
      rw [List.take_of_length_le (by simp; omega)]
      rfl
  omega

private lemma apEncFlatPrefix_length_le (M : OMvMatrix) (j i : ℕ) :
    (apEncFlatPrefix M j i).length ≤ (encAPText (omvToAPText M)).length :=
  le_trans (Nat.le_add_left _ _) (apEncFlatPrefix_add_le M j i)

/-- Factored positive-branch helper for `writeAPTextCode_exec`: appends `|s_{i,j}| :: s_{i,j}`
at `cur0` and increments the cardinality counter `r6` in `≤ 12 * n + 19` instructions. -/
private lemma writeAPStrPos_exec {w n i j cur0 cnt : ℕ} {x : Data 14}
    (hilt : i < n) (hjlt : j < n)
    (hr3 : x.regs 3 = n) (hr4 : x.regs 4 = cur0) (hr6 : x.regs 6 = cnt)
    (hr7 : x.regs 7 = j) (hr8 : x.regs 8 = i) (hr12 : x.regs 12 = 1) (hr13 : x.regs 13 = 0)
    (hfit_end : Fits w (cur0 + ((n - 1 - j) + 1 + (i + 1)) + 2))
    (hfit_cnt : Fits w (cnt + 1))
    (hfit_2n : Fits w (2 * n + 4)) :
    let lim1 := n - 1 - j
    let slen := lim1 + 1 + (i + 1)
    ∃ y, ExecWithin (B := .standard) w
        (.seq (.op (.bin .add 6 6 12))
        (.seq (.op (.bin .sub 10 3 12))
        (.seq (.op (.bin .sub 10 10 7))
        (.seq (.op (.bin .add 11 10 8))
        (.seq (.op (.const 12 2))
        (.seq (.op (.bin .add 11 11 12))
        (.seq (.op (.store 4 11))
        (.seq (.op (.const 12 1))
        (.seq (.op (.bin .add 4 4 12))
        (.seq (.op (.const 9 0))
        (.seq (.loop (.lt 9 10)
          (.seq (.op (.store 4 13))
          (.seq (.op (.const 12 1))
          (.seq (.op (.bin .add 4 4 12))
                (.op (.bin .add 9 9 12))))))
        (.seq (.op (.const 12 1))
        (.seq (.op (.store 4 12))
        (.seq (.op (.bin .add 4 4 12))
        (.seq (.op (.bin .add 10 8 12))
        (.seq (.op (.const 9 0))
        (.loop (.lt 9 10)
          (.seq (.op (.store 4 13))
          (.seq (.op (.const 12 1))
          (.seq (.op (.bin .add 4 4 12))
                (.op (.bin .add 9 9 12))))))))))))))))))))))
        x y (12 * n + 19) ∧
      y.regs 4 = cur0 + (slen + 1) ∧
      y.regs 6 = cnt + 1 ∧
      y.regs 13 = 0 ∧
      (∀ r : Fin 14, r.val ≠ 4 → r.val ≠ 6 → r.val ≠ 9 → r.val ≠ 10 →
        r.val ≠ 11 → r.val ≠ 12 → y.regs r = x.regs r) ∧
      MemHolds y.mem cur0
        ((apStr n ⟨i, hilt⟩ ⟨j, hjlt⟩).length :: (apStr n ⟨i, hilt⟩ ⟨j, hjlt⟩).map Bool.toNat) ∧
      (∀ a, ¬(cur0 ≤ a ∧ a < cur0 + (slen + 1)) → y.mem a = x.mem a) := by
  intro lim1 slen
  have hfit1 : Fits w 1 := hfit_2n.of_le (by omega)
  have hfit2 : Fits w 2 := hfit_2n.of_le (by omega)
  apply WP.exists_execWithin
  wram_exec [hr3, hr4, hr6, hr7, hr8, hr12, hr13]
  · apply WP.name; intro b hb
    have hb_mem : b.mem = Function.update x.mem cur0 slen := by
      rw [hb]; simp [Data.set_mem, Data.write_mem]; congr 1; omega
    have hb4 : b.regs 4 = cur0 + 1 := by rw [hb]; wram_simp
    have hb6 : b.regs 6 = cnt + 1 := by rw [hb]; wram_simp
    have hb8 : b.regs 8 = i := by rw [hb]; wram_simp [hr8]
    have hb9 : b.regs 9 = 0 := by rw [hb]; wram_simp
    have hb10 : b.regs 10 = lim1 := by rw [hb]; wram_simp; rfl
    have hb13 : b.regs 13 = 0 := by rw [hb]; wram_simp [hr13]
    have hb_reg : ∀ r : Fin 14, r.val ≠ 4 → r.val ≠ 6 → r.val ≠ 9 → r.val ≠ 10 →
        r.val ≠ 11 → r.val ≠ 12 → b.regs r = x.regs r := by
      intro r h4 h6 h9 h10 h11 h12
      have hn4 : r ≠ 4 := fun h ↦ h4 (congrArg Fin.val h)
      have hn6 : r ≠ 6 := fun h ↦ h6 (congrArg Fin.val h)
      have hn9 : r ≠ 9 := fun h ↦ h9 (congrArg Fin.val h)
      have hn10 : r ≠ 10 := fun h ↦ h10 (congrArg Fin.val h)
      have hn11 : r ≠ 11 := fun h ↦ h11 (congrArg Fin.val h)
      have hn12 : r ≠ 12 := fun h ↦ h12 (congrArg Fin.val h)
      rw [hb]
      simp [Data.set_regs_of_ne hn9, Data.set_regs_of_ne hn4, Data.set_regs_of_ne hn12,
        Data.set_regs_of_ne hn11, Data.set_regs_of_ne hn10, Data.set_regs_of_ne hn6]
    obtain ⟨c1, hc1_exec, hc1_4, _, hc1_13, hc1_reg, hc1_wr, hc1_fr⟩ :=
      writeZerosLoop_exec (w := w) (cur := cur0 + 1) (count := lim1) (x := b)
        hb4 hb9 hb10 hb13 (hfit_end.of_le (by omega)) hfit1
    refine WP.of_execWithin hc1_exec ?_
    have hc1_8 : c1.regs 8 = i := by
      rw [hc1_reg 8 (by decide) (by decide) (by decide)]; exact hb8
    have hc1_6 : c1.regs 6 = cnt + 1 := by
      rw [hc1_reg 6 (by decide) (by decide) (by decide)]; exact hb6
    wram_exec [hc1_4, hc1_6, hc1_8, hc1_13]
    · apply WP.name; intro c5 hc5
      have hc5_mem : c5.mem = Function.update c1.mem (cur0 + 1 + lim1) 1 := by
        rw [hc5]; simp [Data.set_mem, Data.write_mem]
      have hc5_4 : c5.regs 4 = cur0 + 1 + lim1 + 1 := by rw [hc5]; wram_simp
      have hc5_6 : c5.regs 6 = cnt + 1 := by rw [hc5]; wram_simp [hc1_6]
      have hc5_9 : c5.regs 9 = 0 := by rw [hc5]; wram_simp
      have hc5_10 : c5.regs 10 = i + 1 := by rw [hc5]; wram_simp
      have hc5_13 : c5.regs 13 = 0 := by rw [hc5]; wram_simp [hc1_13]
      have hc5_reg : ∀ r : Fin 14, r.val ≠ 4 → r.val ≠ 9 → r.val ≠ 10 → r.val ≠ 12 →
          c5.regs r = c1.regs r := by
        intro r h4 h9 h10 h12
        have hn4 : r ≠ 4 := fun h ↦ h4 (congrArg Fin.val h)
        have hn9 : r ≠ 9 := fun h ↦ h9 (congrArg Fin.val h)
        have hn10 : r ≠ 10 := fun h ↦ h10 (congrArg Fin.val h)
        have hn12 : r ≠ 12 := fun h ↦ h12 (congrArg Fin.val h)
        rw [hc5]
        simp [Data.set_regs_of_ne hn9, Data.set_regs_of_ne hn10, Data.set_regs_of_ne hn4,
          Data.set_regs_of_ne hn12]
      obtain ⟨c6, hc6_exec, hc6_4, _, hc6_13, hc6_reg, hc6_wr, hc6_fr⟩ :=
        writeZerosLoop_exec (w := w) (cur := cur0 + 1 + lim1 + 1) (count := i + 1) (x := c5)
          hc5_4 hc5_9 hc5_10 hc5_13 (hfit_end.of_le (by omega)) hfit1
      refine WP.of_execWithin hc6_exec ?_
      refine ⟨by omega, by omega, ?_, hc6_13, ?_, ?_, ?_⟩
      · rw [hc6_reg 6 (by decide) (by decide) (by decide)]; exact hc5_6
      · intro r h4 h6 h9 h10 h11 h12
        rw [hc6_reg r h4 h9 h12, hc5_reg r h4 h9 h10 h12, hc1_reg r h4 h9 h12,
          hb_reg r h4 h6 h9 h10 h11 h12]
      · intro t ht
        cases t with
        | zero =>
          rw [hc6_fr _ (by omega), hc5_mem, Function.update_of_ne (by omega),
            hc1_fr _ (by omega), hb_mem, Nat.add_zero, Function.update_self]
          simp [apStr_length, slen, lim1]
        | succ t' =>
          simp only [List.length_cons, List.length_map, apStr_length] at ht
          by_cases ht1 : t' < lim1
          · rw [hc6_fr _ (by omega), hc5_mem, Function.update_of_ne (by omega)]
            have heq : cur0 + (t' + 1) = cur0 + 1 + t' := by omega
            rw [heq, hc1_wr t' ht1, List.getElem_cons_succ]
            simp only [apStr_eq, List.map_append, List.map_replicate, List.map_cons,
              List.map_nil, List.append_assoc]
            rw [List.getElem_append_left (by simp; omega)]
            simp
          · by_cases ht2 : t' = lim1
            · subst ht2
              rw [hc6_fr _ (by omega), hc5_mem]
              have heq : cur0 + (lim1 + 1) = cur0 + 1 + lim1 := by omega
              rw [heq, Function.update_self, List.getElem_cons_succ]
              simp only [apStr_eq, List.map_append, List.map_replicate, List.map_cons,
                List.map_nil, List.append_assoc]
              rw [List.getElem_append_right (by simp [lim1]),
                List.getElem_append_left (by simp [lim1])]
              simp [lim1]
            · have heq : cur0 + (t' + 1) = cur0 + 1 + lim1 + 1 + (t' - (lim1 + 1)) := by omega
              rw [heq, hc6_wr (t' - (lim1 + 1)) (by omega), List.getElem_cons_succ]
              simp only [apStr_eq, List.map_append, List.map_replicate, List.map_cons,
                List.map_nil, List.append_assoc]
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
      · intro a ha
        rw [hc6_fr a (by omega), hc5_mem, Function.update_of_ne (by omega),
          hc1_fr a (by omega), hb_mem, Function.update_of_ne (by omega)]

/-- Factored Phase 1 helper for `writeAPTextCode_exec`: writes
`[2*n + 1] ++ 0^n ++ [1] ++ 0^n ++ [0]` starting at `dstBase` in `12 * n + 22` instructions. -/
private lemma writeAPTextPhase1_exec {w n inBase dstBase : ℕ} {x : Data 14}
    (hr0 : x.regs 0 = inBase)
    (hr1 : x.regs 1 = dstBase)
    (hm0 : x.mem inBase = n)
    (hfit : Fits w (dstBase + (2 * n + 3) + 2 * n + 4)) :
    ∃ xA, ExecWithin (B := .standard) w
        (.seq (.op (.load 3 0))
        (.seq (.op (.copy 4 1))
        (.seq (.op (.bin .add 11 3 3))
        (.seq (.op (.const 12 1))
        (.seq (.op (.bin .add 11 11 12))
        (.seq (.op (.store 4 11))
        (.seq (.op (.bin .add 4 4 12))
        (.seq (.op (.const 9 0))
        (.seq (.op (.const 13 0))
        (.seq (.loop (.lt 9 3)
          (.seq (.op (.store 4 13))
          (.seq (.op (.const 12 1))
          (.seq (.op (.bin .add 4 4 12))
                (.op (.bin .add 9 9 12))))))
        (.seq (.op (.const 12 1))
        (.seq (.op (.store 4 12))
        (.seq (.op (.bin .add 4 4 12))
        (.seq (.op (.const 9 0))
        (.seq (.loop (.lt 9 3)
          (.seq (.op (.store 4 13))
          (.seq (.op (.const 12 1))
          (.seq (.op (.bin .add 4 4 12))
                (.op (.bin .add 9 9 12))))))
        (.seq (.op (.copy 5 4))
        (.seq (.op (.store 4 13))
        (.seq (.op (.const 12 1))
        (.seq (.op (.bin .add 4 4 12))
              (.op (.const 6 0)))))))))))))))))))))
        x xA (12 * n + 22) ∧
      xA.regs 0 = inBase ∧
      xA.regs 1 = dstBase ∧
      xA.regs 3 = n ∧
      xA.regs 4 = dstBase + (2 * n + 3) ∧
      xA.regs 5 = dstBase + (2 * n + 2) ∧
      xA.regs 6 = 0 ∧
      xA.regs 13 = 0 ∧
      MemHolds xA.mem dstBase ([2 * n + 1] ++ (apPattern n).map Bool.toNat ++ [0]) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (2 * n + 3)) → xA.mem a = x.mem a) := by
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_2n1 : Fits w (2 * n + 1) := hfit.of_le (by omega)
  have s1 : ExecWithin (B := .standard) w (.op (.load 3 0)) x (x.set 3 n) 1 := by
    have h := (Exec.load (B := .standard) (w := w) (x := x) (d := 3) (a := 0)).within
    simpa [hr0, hm0] using h
  set z1 := x.set 3 n
  have s2 : ExecWithin (B := .standard) w (.op (.copy 4 1)) z1 (z1.set 4 dstBase) 1 := by
    have h := (Exec.copy (B := .standard) (w := w) (x := z1) (d := 4) (s := 1)).within
    simpa [z1, hr1] using h
  set z2 := z1.set 4 dstBase
  have s3 : ExecWithin (B := .standard) w (.op (.bin .add 11 3 3)) z2 (z2.set 11 (n + n)) 1 := by
    have h := (Exec.bin (w := w) (x := z2) (f := .add) (d := 11) (i := 3) (j := 3)
      (by simpa [BinOp.eval, z2, z1] using hfit_2n1.of_le (by omega))).within
    simpa [BinOp.eval, z2, z1] using h
  set z3 := z2.set 11 (n + n)
  have s4 : ExecWithin (B := .standard) w (.op (.const 12 1)) z3 (z3.set 12 1) 1 :=
    (Exec.const (B := .standard) hfit1).within
  set z4 := z3.set 12 1
  have s5 : ExecWithin (B := .standard) w (.op (.bin .add 11 11 12))
      z4 (z4.set 11 (2 * n + 1)) 1 := by
    have h := (Exec.bin (w := w) (x := z4) (f := .add) (d := 11) (i := 11) (j := 12)
      (by simpa [BinOp.eval, z4, z3] using hfit_2n1.of_le (by omega))).within
    have heq : n + n + 1 = 2 * n + 1 := by omega
    simpa [BinOp.eval, z4, z3, heq] using h
  set z5 := z4.set 11 (2 * n + 1)
  have s6 : ExecWithin (B := .standard) w (.op (.store 4 11))
      z5 (z5.write dstBase (2 * n + 1)) 1 := by
    have h := (Exec.store (B := .standard) (w := w) (x := z5) (a := 4) (s := 11)).within
    simpa [z5, z4, z3, z2] using h
  set z6 := z5.write dstBase (2 * n + 1)
  have s7 : ExecWithin (B := .standard) w (.op (.bin .add 4 4 12))
      z6 (z6.set 4 (dstBase + 1)) 1 := by
    have h := (Exec.bin (w := w) (x := z6) (f := .add) (d := 4) (i := 4) (j := 12)
      (by simpa [BinOp.eval, z6, z5, z4, z3, z2] using hfit.of_le (by omega))).within
    simpa [BinOp.eval, z6, z5, z4, z3, z2] using h
  set z7 := z6.set 4 (dstBase + 1)
  have s8 : ExecWithin (B := .standard) w (.op (.const 9 0)) z7 (z7.set 9 0) 1 :=
    (Exec.const (B := .standard) (fits_zero w)).within
  set z8 := z7.set 9 0
  have s9 : ExecWithin (B := .standard) w (.op (.const 13 0)) z8 (z8.set 13 0) 1 :=
    (Exec.const (B := .standard) (fits_zero w)).within
  set z9 := z8.set 13 0
  obtain ⟨w1, hw1_exec, hw1_3, hw1_4, hw1_13, hw1_reg, hw1_wr, hw1_fr⟩ :=
    writeZerosLoopR3_exec (w := w) (cur := dstBase + 1) (count := n) (x := z9)
      (by simp [z9, z8, z7, z6, z5, z4, z3, z2, z1]) (by simp [z9, z8, z7]) (by simp [z9, z8])
      (by simp [z9]) (hfit.of_le (by omega)) hfit1
  have hw1_0 : w1.regs 0 = inBase := by
    rw [hw1_reg 0 (by decide) (by decide) (by decide)]
    simp [z9, z8, z7, z6, z5, z4, z3, z2, z1, hr0]
  have hw1_1 : w1.regs 1 = dstBase := by
    rw [hw1_reg 1 (by decide) (by decide) (by decide)]
    simp [z9, z8, z7, z6, z5, z4, z3, z2, z1, hr1]
  have sa : ExecWithin (B := .standard) w (.op (.const 12 1)) w1 (w1.set 12 1) 1 :=
    (Exec.const (B := .standard) hfit1).within
  set w2 := w1.set 12 1
  have sb : ExecWithin (B := .standard) w (.op (.store 4 12))
      w2 (w2.write (dstBase + 1 + n) 1) 1 := by
    have h := (Exec.store (B := .standard) (w := w) (x := w2) (a := 4) (s := 12)).within
    simpa [w2, hw1_4] using h
  set w3 := w2.write (dstBase + 1 + n) 1
  have sc : ExecWithin (B := .standard) w (.op (.bin .add 4 4 12))
      w3 (w3.set 4 (dstBase + n + 2)) 1 := by
    have h := (Exec.bin (w := w) (x := w3) (f := .add) (d := 4) (i := 4) (j := 12)
      (by simpa [BinOp.eval, w3, w2, hw1_4] using hfit.of_le (by omega))).within
    have heq : dstBase + 1 + n + 1 = dstBase + n + 2 := by omega
    simpa [BinOp.eval, w3, w2, hw1_4, heq] using h
  set w4 := w3.set 4 (dstBase + n + 2)
  have sc_init9 : ExecWithin (B := .standard) w (.op (.const 9 0)) w4 (w4.set 9 0) 1 :=
    (Exec.const (B := .standard) (fits_zero w)).within
  set w4' := w4.set 9 0
  obtain ⟨w5, hw5_exec, hw5_3, hw5_4, hw5_13, hw5_reg, hw5_wr, hw5_fr⟩ :=
    writeZerosLoopR3_exec (w := w) (cur := dstBase + n + 2) (count := n) (x := w4')
      (by simp [w4', w4, w3, w2, hw1_3]) (by simp [w4', w4]) (by simp [w4'])
      (by simp [w4', w4, w3, w2, hw1_13]) (hfit.of_le (by omega)) hfit1
  have hw5_0 : w5.regs 0 = inBase := by
    rw [hw5_reg 0 (by decide) (by decide) (by decide)]; simp [w4', w4, w3, w2, hw1_0]
  have hw5_1 : w5.regs 1 = dstBase := by
    rw [hw5_reg 1 (by decide) (by decide) (by decide)]; simp [w4', w4, w3, w2, hw1_1]
  have hw5_4' : w5.regs 4 = dstBase + (2 * n + 2) := by omega
  have sd : ExecWithin (B := .standard) w (.op (.copy 5 4))
      w5 (w5.set 5 (dstBase + (2 * n + 2))) 1 := by
    have h := (Exec.copy (B := .standard) (w := w) (x := w5) (d := 5) (s := 4)).within
    simpa [hw5_4'] using h
  set w6 := w5.set 5 (dstBase + (2 * n + 2))
  have se : ExecWithin (B := .standard) w (.op (.store 4 13))
      w6 (w6.write (dstBase + (2 * n + 2)) 0) 1 := by
    have h := (Exec.store (B := .standard) (w := w) (x := w6) (a := 4) (s := 13)).within
    simpa [w6, hw5_4', hw5_13] using h
  set w7 := w6.write (dstBase + (2 * n + 2)) 0
  have sf : ExecWithin (B := .standard) w (.op (.const 12 1)) w7 (w7.set 12 1) 1 :=
    (Exec.const (B := .standard) hfit1).within
  set w8 := w7.set 12 1
  have sg : ExecWithin (B := .standard) w (.op (.bin .add 4 4 12))
      w8 (w8.set 4 (dstBase + (2 * n + 3))) 1 := by
    have h := (Exec.bin (w := w) (x := w8) (f := .add) (d := 4) (i := 4) (j := 12)
      (by simpa [BinOp.eval, w8, w7, w6, hw5_4'] using hfit.of_le (by omega))).within
    have heq : dstBase + (2 * n + 2) + 1 = dstBase + (2 * n + 3) := by omega
    simpa [BinOp.eval, w8, w7, w6, hw5_4', heq] using h
  set w9 := w8.set 4 (dstBase + (2 * n + 3))
  have sh : ExecWithin (B := .standard) w (.op (.const 6 0)) w9 (w9.set 6 0) 1 :=
    (Exec.const (B := .standard) (fits_zero w)).within
  set xA := w9.set 6 0
  have htotal_exec :=
    s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq
      (hw1_exec.seq (sa.seq (sb.seq (sc.seq (sc_init9.seq (hw5_exec.seq
        (sd.seq (se.seq (sf.seq (sg.seq sh))))))))))))))))))
  refine ⟨xA, htotal_exec.mono (by omega),
    by simp [xA, w9, w8, w7, w6, hw5_0], by simp [xA, w9, w8, w7, w6, hw5_1],
    by simp [xA, w9, w8, w7, w6, hw5_3], by simp [xA, w9],
    by simp [xA, w9, w8, w7, w6], by simp [xA], by simp [xA, w9, w8, w7, w6, hw5_13], ?_, ?_⟩
  · intro idx hidx
    simp only [List.length_append, List.length_singleton, List.length_map,
      apPattern_length] at hidx
    have hmem_xA : xA.mem (dstBase + idx) =
        Function.update w5.mem (dstBase + (2 * n + 2)) 0 (dstBase + idx) := rfl
    rw [hmem_xA]
    by_cases h0 : idx = 0
    · subst h0
      rw [Function.update_of_ne (by omega), hw5_fr _ (by omega)]
      change Function.update w1.mem (dstBase + 1 + n) 1 (dstBase + 0) = _
      rw [Function.update_of_ne (by omega), hw1_fr _ (by omega)]
      simp [z9, z8, z7, z6]
    · by_cases h1 : idx ≤ n
      · rw [Function.update_of_ne (by omega), hw5_fr _ (by omega)]
        change Function.update w1.mem (dstBase + 1 + n) 1 (dstBase + idx) = _
        rw [Function.update_of_ne (by omega)]
        have heq : dstBase + idx = dstBase + 1 + (idx - 1) := by omega
        rw [heq, hw1_wr (idx - 1) (by omega)]
        simp only [apPattern_eq, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
          List.append_assoc]
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · by_cases h2 : idx = n + 1
        · subst h2
          rw [Function.update_of_ne (by omega), hw5_fr _ (by omega)]
          change Function.update w1.mem (dstBase + 1 + n) 1 (dstBase + (n + 1)) = _
          have heq : dstBase + (n + 1) = dstBase + 1 + n := by omega
          rw [heq, Function.update_self]
          simp only [apPattern_eq, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
            List.append_assoc]
          rw [List.getElem_append_right (by simp),
            List.getElem_append_right (by simp),
            List.getElem_append_left (by simp)]
          simp
        · by_cases h3 : idx < 2 * n + 2
          · rw [Function.update_of_ne (by omega)]
            have heq : dstBase + idx = dstBase + n + 2 + (idx - (n + 2)) := by omega
            rw [heq, hw5_wr (idx - (n + 2)) (by omega)]
            simp only [apPattern_eq, List.map_append, List.map_replicate, List.map_cons,
              List.map_nil, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          · have hlast : idx = 2 * n + 2 := by omega
            subst hlast
            rw [Function.update_self]
            rw [List.getElem_append_right (by simp [apPattern_length])]
            simp [apPattern_length]
  · intro a ha
    change Function.update w5.mem (dstBase + (2 * n + 2)) 0 a = x.mem a
    rw [Function.update_of_ne (by omega), hw5_fr a (by omega)]
    change Function.update w1.mem (dstBase + 1 + n) 1 a = x.mem a
    rw [Function.update_of_ne (by omega), hw1_fr a (by omega)]
    change Function.update x.mem dstBase (2 * n + 1) a = x.mem a
    rw [Function.update_of_ne (by omega)]

/-- Factored inner loop helper for `writeAPTextCode_exec`: for a fixed column `j < M.dim`, scans
rows `i = 0 .. M.dim - 1` and emits `|s_{i, j}| :: s_{i, j}` whenever `M[i, j] = true`. -/
private lemma writeAPTextInnerLoop_exec (M : OMvMatrix) {w inBase dstBase j : ℕ}
    {m₀ : ℕ → ℕ} {y0 : Data 14}
    (hjlt' : j < M.dim)
    (hmem : MemHolds m₀ inBase (encBoolMatrix M))
    (hdisj : MemDisjoint inBase (encBoolMatrix M).length dstBase (encAPText (omvToAPText M)).length)
    (hfit_out : Fits w (dstBase + (encAPText (omvToAPText M)).length + 2 * M.dim + 4))
    (hfit_in : Fits w (inBase + (encBoolMatrix M).length + 2 * M.dim + 4))
    (hy0_0 : y0.regs 0 = inBase) (hy0_1 : y0.regs 1 = dstBase) (hy0_3 : y0.regs 3 = M.dim)
    (hy0_4 : y0.regs 4 = dstBase + (2 * M.dim + 3) + (apEncFlatPrefix M j 0).length)
    (hy0_5 : y0.regs 5 = dstBase + (2 * M.dim + 2))
    (hy0_6 : y0.regs 6 = apCountPrefix M j 0)
    (hy0_7 : y0.regs 7 = j) (hy0_8 : y0.regs 8 = 0) (hy0_13 : y0.regs 13 = 0)
    (hy0_mem : MemHolds y0.mem dstBase
      (([2 * M.dim + 1] ++ (apPattern M.dim).map Bool.toNat ++ [0]) ++ apEncFlatPrefix M j 0))
    (hy0_fr : ∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (2 * M.dim + 3) + (apEncFlatPrefix M j 0).length) →
      y0.mem a = m₀ a) :
    ∃ yEnd, ExecWithin (B := .standard) w
        (.loop (.lt 8 3)
          (.seq (.op (.bin .mul 11 8 3))
          (.seq (.op (.bin .add 11 11 7))
          (.seq (.op (.bin .add 11 11 0))
          (.seq (.op (.const 12 1))
          (.seq (.op (.bin .add 11 11 12))
          (.seq (.op (.load 11 11))
          (.seq (.branch (.eq 11 12)
            (.seq (.op (.bin .add 6 6 12))
            (.seq (.op (.bin .sub 10 3 12))
            (.seq (.op (.bin .sub 10 10 7))
            (.seq (.op (.bin .add 11 10 8))
            (.seq (.op (.const 12 2))
            (.seq (.op (.bin .add 11 11 12))
            (.seq (.op (.store 4 11))
            (.seq (.op (.const 12 1))
            (.seq (.op (.bin .add 4 4 12))
            (.seq (.op (.const 9 0))
            (.seq (.loop (.lt 9 10)
              (.seq (.op (.store 4 13))
              (.seq (.op (.const 12 1))
              (.seq (.op (.bin .add 4 4 12))
                    (.op (.bin .add 9 9 12))))))
            (.seq (.op (.const 12 1))
            (.seq (.op (.store 4 12))
            (.seq (.op (.bin .add 4 4 12))
            (.seq (.op (.bin .add 10 8 12))
            (.seq (.op (.const 9 0))
            (.loop (.lt 9 10)
              (.seq (.op (.store 4 13))
              (.seq (.op (.const 12 1))
              (.seq (.op (.bin .add 4 4 12))
                    (.op (.bin .add 9 9 12))))))))))))))))))))))
            (.op (.copy 13 13)))
          (.seq (.op (.const 12 1))
                (.op (.bin .add 8 8 12)))))))))))
        y0 yEnd (M.dim * (12 * M.dim + 30) + 2) ∧
      yEnd.regs 0 = inBase ∧
      yEnd.regs 1 = dstBase ∧
      yEnd.regs 3 = M.dim ∧
      yEnd.regs 4 = dstBase + (2 * M.dim + 3) + (apEncFlatPrefix M j M.dim).length ∧
      yEnd.regs 5 = dstBase + (2 * M.dim + 2) ∧
      yEnd.regs 6 = apCountPrefix M j M.dim ∧
      yEnd.regs 7 = j ∧
      yEnd.regs 13 = 0 ∧
      MemHolds yEnd.mem dstBase
        (([2 * M.dim + 1] ++ (apPattern M.dim).map Bool.toNat ++ [0]) ++
          apEncFlatPrefix M j M.dim) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (2 * M.dim + 3) + (apEncFlatPrefix M j M.dim).length) →
        yEnd.mem a = m₀ a) := by
  set n := M.dim
  set outLen := (encAPText (omvToAPText M)).length
  have hfit1 : Fits w 1 := hfit_out.of_le (by omega)
  let InnerP : ℕ → Data 14 → Prop := fun i z ↦
    z.regs 0 = inBase ∧
    z.regs 1 = dstBase ∧
    z.regs 3 = n ∧
    z.regs 4 = dstBase + (2 * n + 3) + (apEncFlatPrefix M j i).length ∧
    z.regs 5 = dstBase + (2 * n + 2) ∧
    z.regs 6 = apCountPrefix M j i ∧
    z.regs 7 = j ∧
    z.regs 13 = 0 ∧
    MemHolds z.mem dstBase
      (([2 * n + 1] ++ (apPattern n).map Bool.toNat ++ [0]) ++ apEncFlatPrefix M j i) ∧
    (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (2 * n + 3) + (apEncFlatPrefix M j i).length) →
      z.mem a = m₀ a)
  have hinner := ExecWithin.loop_count (B := .standard) (w := w) (N := n) (T := 12 * n + 28)
    (index := 8) (limit := 3) InnerP
    (fun z hz ↦ hz.2.2.1)
    (fun z hz hilt ↦ by
      obtain ⟨hz0, hz1, hz3, hz4, hz5, hz6, hz7, hz13, hz_mem, hz_fr⟩ := hz
      set i := z.regs 8
      have hjlt_dim : j < M.dim := hjlt'
      have hilt' : i < M.dim := hilt
      have hcur_le : (apEncFlatPrefix M j i).length ≤ outLen := apEncFlatPrefix_length_le M j i
      have hpref_next_le : (apEncFlatPrefix M j (i + 1)).length ≤ outLen :=
        apEncFlatPrefix_length_le M j (i + 1)
      have haddr_lt : 1 + i * n + j < (encBoolMatrix M).length := by
        rw [encBoolMatrix_length]
        have h1 : (i + 1) * M.dim ≤ M.dim * M.dim := Nat.mul_le_mul_right M.dim hilt'
        have h2 : (i + 1) * M.dim = i * M.dim + M.dim := by ring
        change 1 + i * M.dim + j < 1 + M.dim * M.dim
        omega
      have haddr_not_dst :
          ¬(dstBase ≤ inBase + (1 + i * n + j) ∧
            inBase + (1 + i * n + j) < dstBase + (2 * n + 3) +
              (apEncFlatPrefix M j i).length) := by
        have hnot := hdisj.not_mem_right
          ⟨Nat.le_add_right inBase _, Nat.add_lt_add_left haddr_lt inBase⟩
        have hlen_all : (2 * n + 3) + (apEncFlatPrefix M j i).length ≤ outLen :=
          apEncFlatPrefix_add_le M j i
        omega
      have hMval : z.mem (inBase + (1 + i * n + j)) = (M.entry ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩).toNat := by
        rw [hz_fr _ haddr_not_dst, hmem _ haddr_lt]
        exact encBoolMatrix_getElem_entry M ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩
      have hin_fit : Fits w (inBase + (1 + i * n + j)) := hfit_in.of_le (by omega)
      have h1 : ExecWithin (B := .standard) w (.op (.bin .mul 11 8 3)) z (z.set 11 (i * n)) 1 := by
        have h := (Exec.bin (w := w) (x := z) (f := .mul) (d := 11) (i := 8) (j := 3)
          (by simpa [BinOp.eval, hz3] using hin_fit.of_le (by dsimp only [i]; omega))).within
        simpa [BinOp.eval, hz3] using h
      set a1 := z.set 11 (i * n)
      have h2 : ExecWithin (B := .standard) w (.op (.bin .add 11 11 7))
          a1 (a1.set 11 (i * n + j)) 1 := by
        have h := (Exec.bin (w := w) (x := a1) (f := .add) (d := 11) (i := 11) (j := 7)
          (by simpa [BinOp.eval, a1, hz7] using hin_fit.of_le (by omega))).within
        simpa [BinOp.eval, a1, hz7] using h
      set a2 := a1.set 11 (i * n + j)
      have h3 : ExecWithin (B := .standard) w (.op (.bin .add 11 11 0))
          a2 (a2.set 11 (i * n + j + inBase)) 1 := by
        have h := (Exec.bin (w := w) (x := a2) (f := .add) (d := 11) (i := 11) (j := 0)
          (by simpa [BinOp.eval, a2, a1, hz0] using hin_fit.of_le (by omega))).within
        simpa [BinOp.eval, a2, a1, hz0] using h
      set a3 := a2.set 11 (i * n + j + inBase)
      have h4 : ExecWithin (B := .standard) w (.op (.const 12 1)) a3 (a3.set 12 1) 1 :=
        (Exec.const (B := .standard) hfit1).within
      set a4 := a3.set 12 1
      have h5 : ExecWithin (B := .standard) w (.op (.bin .add 11 11 12))
          a4 (a4.set 11 (inBase + (1 + i * n + j))) 1 := by
        have h := (Exec.bin (w := w) (x := a4) (f := .add) (d := 11) (i := 11) (j := 12)
          (by simpa [BinOp.eval, a4, a3] using hin_fit.of_le (by omega))).within
        have heq : i * n + j + inBase + 1 = inBase + (1 + i * n + j) := by omega
        simpa [BinOp.eval, a4, a3, heq] using h
      set a5 := a4.set 11 (inBase + (1 + i * n + j))
      have h6 : ExecWithin (B := .standard) w (.op (.load 11 11))
          a5 (a5.set 11 (M.entry ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩).toNat) 1 := by
        have h := (Exec.load (B := .standard) (w := w) (x := a5) (d := 11) (a := 11)).within
        have hm_eq : a5.mem (inBase + (1 + i * n + j)) =
            (M.entry ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩).toNat := hMval
        simpa [a5, hm_eq] using h
      set a6 := a5.set 11 (M.entry ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩).toNat
      have hstep_pref : apEncFlatPrefix M j (i + 1) =
          apEncFlatPrefix M j i ++
            if M.entry ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩ then
              ((apStr M.dim ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩).length ::
                (apStr M.dim ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩).map Bool.toNat)
            else [] := by
        simp only [apEncFlatPrefix, hjlt_dim, ↓reduceDIte]
        have htake : (List.finRange M.dim).take (i + 1) =
            (List.finRange M.dim).take i ++ [⟨i, hilt'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hilt'])]; simp
        rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        split_ifs <;> simp [List.append_assoc]
      have hstep_cnt : apCountPrefix M j (i + 1) =
          apCountPrefix M j i + if M.entry ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩ then 1 else 0 := by
        simp only [apCountPrefix, hjlt_dim, ↓reduceDIte]
        have htake : (List.finRange M.dim).take (i + 1) =
            (List.finRange M.dim).take i ++ [⟨i, hilt'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hilt'])]; simp
        rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        split_ifs <;> simp [Nat.add_assoc]
      have hbranch : ∃ bEnd, ExecWithin (B := .standard) w
          (.branch (.eq 11 12)
            (.seq (.op (.bin .add 6 6 12))
            (.seq (.op (.bin .sub 10 3 12))
            (.seq (.op (.bin .sub 10 10 7))
            (.seq (.op (.bin .add 11 10 8))
            (.seq (.op (.const 12 2))
            (.seq (.op (.bin .add 11 11 12))
            (.seq (.op (.store 4 11))
            (.seq (.op (.const 12 1))
            (.seq (.op (.bin .add 4 4 12))
            (.seq (.op (.const 9 0))
            (.seq (.loop (.lt 9 10)
              (.seq (.op (.store 4 13))
              (.seq (.op (.const 12 1))
              (.seq (.op (.bin .add 4 4 12))
                    (.op (.bin .add 9 9 12))))))
            (.seq (.op (.const 12 1))
            (.seq (.op (.store 4 12))
            (.seq (.op (.bin .add 4 4 12))
            (.seq (.op (.bin .add 10 8 12))
            (.seq (.op (.const 9 0))
            (.loop (.lt 9 10)
              (.seq (.op (.store 4 13))
              (.seq (.op (.const 12 1))
              (.seq (.op (.bin .add 4 4 12))
                    (.op (.bin .add 9 9 12))))))))))))))))))))))
            (.op (.copy 13 13)))
          a6 bEnd (12 * n + 20) ∧
          bEnd.regs 0 = inBase ∧ bEnd.regs 1 = dstBase ∧ bEnd.regs 3 = n ∧
          bEnd.regs 4 = dstBase + (2 * n + 3) + (apEncFlatPrefix M j (i + 1)).length ∧
          bEnd.regs 5 = dstBase + (2 * n + 2) ∧
          bEnd.regs 6 = apCountPrefix M j (i + 1) ∧
          bEnd.regs 7 = j ∧ bEnd.regs 8 = i ∧ bEnd.regs 13 = 0 ∧
          MemHolds bEnd.mem dstBase
            (([2 * n + 1] ++ (apPattern n).map Bool.toNat ++ [0]) ++
              apEncFlatPrefix M j (i + 1)) ∧
          (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (2 * n + 3) +
            (apEncFlatPrefix M j (i + 1)).length) → bEnd.mem a = m₀ a) := by
        cases hM : M.entry ⟨i, hilt'⟩ ⟨j, hjlt_dim⟩
        · have hcond : ¬(Cond.eq 11 12).Holds a6 := by simp [Cond.Holds, a6, a5, a4, hM]
          have hcopy : ExecWithin (B := .standard) w (.op (.copy 13 13)) a6 (a6.set 13 0) 1 := by
            have h := (Exec.copy (B := .standard) (w := w) (x := a6) (d := 13) (s := 13)).within
            simpa [a6, a5, a4, a3, a2, a1, hz13] using h
          refine ⟨a6.set 13 0, (ExecWithin.branch_neg hcond hcopy).mono (by omega),
            by simp [a6, a5, a4, a3, a2, a1, hz0], by simp [a6, a5, a4, a3, a2, a1, hz1],
            by simp [a6, a5, a4, a3, a2, a1, hz3],
            by simp [a6, a5, a4, a3, a2, a1, hz4, hstep_pref, hM],
            by simp [a6, a5, a4, a3, a2, a1, hz5],
            by simp [a6, a5, a4, a3, a2, a1, hz6, hstep_cnt, hM],
            by simp [a6, a5, a4, a3, a2, a1, hz7],
            by simp [a6, a5, a4, a3, a2, a1, i], by simp,
            by simpa [a6, a5, a4, a3, a2, a1, hstep_pref, hM] using hz_mem,
            by simpa [a6, a5, a4, a3, a2, a1, hstep_pref, hM] using hz_fr⟩
        · have hcond : (Cond.eq 11 12).Holds a6 := by simp [Cond.Holds, a6, a5, a4, hM]
          set cur0 := dstBase + (2 * n + 3) + (apEncFlatPrefix M j i).length
          set lim1 := n - 1 - j
          set slen := lim1 + 1 + (i + 1)
          have hcur_end_le : cur0 + (slen + 1) ≤ dstBase + outLen := by
            have hnext_len : (apEncFlatPrefix M j (i + 1)).length =
                (apEncFlatPrefix M j i).length + (slen + 1) := by
              rw [hstep_pref]; simp [hM, apStr_length, slen, lim1]; rfl
            have hle_out : (2 * n + 3) + (apEncFlatPrefix M j (i + 1)).length ≤ outLen :=
              apEncFlatPrefix_add_le M j (i + 1)
            omega
          have hcnt_le : apCountPrefix M j i + 1 ≤ outLen := by
            have hle : apCountPrefix M j (i + 1) ≤ (apEncFlatPrefix M j (i + 1)).length := by
              have hlem : ∀ ls : List (List Bool),
                  ls.length ≤ (ls.flatMap fun s ↦ s.length :: s.map Bool.toNat).length := by
                intro ls; induction ls with
                | nil => simp
                | cons s rest ih => simp; omega
              simp only [apCountPrefix, apEncFlatPrefix, hjlt_dim, ↓reduceDIte, List.length_append]
              exact Nat.add_le_add (hlem _) (hlem _)
            rw [hstep_cnt, hM] at hle
            exact (by simpa using hle : apCountPrefix M j i + 1 ≤ _).trans hpref_next_le
          have hfit_end : Fits w (cur0 + ((n - 1 - j) + 1 + (i + 1)) + 2) :=
            hfit_out.of_le (by omega)
          have hfit_cnt : Fits w (apCountPrefix M j i + 1) := hfit_out.of_le (by omega)
          have hfit_2n : Fits w (2 * n + 4) := hfit_out.of_le (by omega)
          obtain ⟨c6, hc6_exec, hc6_4, hc6_6, hc6_13, hc6_reg, hc6_mem, hc6_fr⟩ :=
            writeAPStrPos_exec (w := w) (n := n) (i := i) (j := j) (cur0 := cur0)
              (cnt := apCountPrefix M j i) (x := a6) hilt hjlt'
              (by simp [a6, a5, a4, a3, a2, a1, hz3])
              (by simp [a6, a5, a4, a3, a2, a1, hz4, cur0])
              (by simp [a6, a5, a4, a3, a2, a1, hz6])
              (by simp [a6, a5, a4, a3, a2, a1, hz7])
              (by simp [a6, a5, a4, a3, a2, a1, i])
              (by simp [a6, a5, a4])
              (by simp [a6, a5, a4, a3, a2, a1, hz13])
              hfit_end hfit_cnt hfit_2n
          have hcur_eq : cur0 + (slen + 1) =
              dstBase + (2 * n + 3) + (apEncFlatPrefix M j (i + 1)).length := by
            rw [hstep_pref]; simp [hM, apStr_length, cur0, slen, lim1]; omega
          have ha6_reg : ∀ r : Fin 14, r.val ≠ 11 → r.val ≠ 12 → a6.regs r = z.regs r := by
            intro r h11 h12
            have hn11 : r ≠ 11 := fun h ↦ h11 (congrArg Fin.val h)
            have hn12 : r ≠ 12 := fun h ↦ h12 (congrArg Fin.val h)
            simp [a6, a5, a4, a3, a2, a1, Data.set_regs_of_ne hn11, Data.set_regs_of_ne hn12]
          have ha6_mem : a6.mem = z.mem := rfl
          refine ⟨c6, (ExecWithin.branch_pos hcond hc6_exec).mono (by omega),
            by rw [hc6_reg 0 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), ha6_reg 0 (by decide) (by decide)]; exact hz0,
            by rw [hc6_reg 1 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), ha6_reg 1 (by decide) (by decide)]; exact hz1,
            by rw [hc6_reg 3 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), ha6_reg 3 (by decide) (by decide)]; exact hz3,
            by rw [hc6_4, hcur_eq],
            by rw [hc6_reg 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), ha6_reg 5 (by decide) (by decide)]; exact hz5,
            by rw [hc6_6, hstep_cnt, hM]; simp,
            by rw [hc6_reg 7 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), ha6_reg 7 (by decide) (by decide)]; exact hz7,
            by rw [hc6_reg 8 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), ha6_reg 8 (by decide) (by decide)],
            hc6_13, ?_, ?_⟩
          · rw [hstep_pref]; simp only [hM, ↓reduceIte, ← List.append_assoc]
            rw [memHolds_append_iff]
            have hprev_len : (([2 * n + 1] ++ (apPattern n).map Bool.toNat ++ [0]) ++
                apEncFlatPrefix M j i).length =
                  (2 * n + 3) + (apEncFlatPrefix M j i).length := by
              simp [apPattern_length]; omega
            refine ⟨hz_mem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
            · rw [hprev_len] at ha2
              rw [hc6_fr a (by omega), ha6_mem]
            · intro t ht
              have haddr : dstBase + (([2 * n + 1] ++ (apPattern n).map Bool.toNat ++ [0]) ++
                  apEncFlatPrefix M j i).length + t = cur0 + t := by rw [hprev_len]; omega
              rw [haddr]
              exact hc6_mem t ht
          · intro a ha
            rw [hc6_fr a (by omega), ha6_mem]
            exact hz_fr a (by omega)
      obtain ⟨bEnd, hbEnd_exec, hb0, hb1, hb3, hb4, hb5, hb6, hb7, hb8, hb13, hb_mem, hb_fr⟩ :=
        hbranch
      have hinc1 : ExecWithin (B := .standard) w (.op (.const 12 1))
          bEnd (bEnd.set 12 1) 1 := (Exec.const (B := .standard) hfit1).within
      set bEnd1 := bEnd.set 12 1
      have hinc2 : ExecWithin (B := .standard) w (.op (.bin .add 8 8 12))
          bEnd1 (bEnd1.set 8 (i + 1)) 1 := by
        have h := (Exec.bin (w := w) (x := bEnd1) (f := .add) (d := 8) (i := 8) (j := 12)
          (by simpa [BinOp.eval, bEnd1, hb8] using hfit_out.of_le (by omega))).within
        simpa [BinOp.eval, bEnd1, hb8] using h
      set bEnd2 := bEnd1.set 8 (i + 1)
      have hbody_exec :=
        h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (hbEnd_exec.seq (hinc1.seq hinc2)))))))
      exact ⟨bEnd2, hbody_exec.mono (by omega),
        ⟨by simp [bEnd2, bEnd1, hb0], by simp [bEnd2, bEnd1, hb1],
          by simp [bEnd2, bEnd1, hb3], by simp [bEnd2, bEnd1, hb4],
          by simp [bEnd2, bEnd1, hb5], by simp [bEnd2, bEnd1, hb6],
          by simp [bEnd2, bEnd1, hb7], by simp [bEnd2, bEnd1, hb13],
          hb_mem, hb_fr⟩,
        by simp [bEnd2]⟩)
    (x := y0) (by omega)
    ⟨hy0_0, hy0_1, hy0_3, by simpa [hy0_8] using hy0_4, hy0_5, by simpa [hy0_8] using hy0_6,
      hy0_7, hy0_13, by simpa [hy0_8] using hy0_mem, by simpa [hy0_8] using hy0_fr⟩
  obtain ⟨yEnd, hyEnd_exec, ⟨he0, he1, he3, he4, he5, he6, he7, he13, he_mem, he_fr⟩, _⟩ := hinner
  exact ⟨yEnd, hyEnd_exec.mono (by rw [hy0_8]; simp only [Nat.sub_zero]; rfl), he0, he1, he3, he4,
    he5, he6, he7, he13, he_mem, he_fr⟩

/-- Full correctness, memory frame, and `O(n^3)` instruction bound for `writeAPTextCode`. -/
theorem writeAPTextCode_exec (M : OMvMatrix) {w inBase dstBase : ℕ} {x : Data 14}
    (hr0 : x.regs 0 = inBase)
    (hr1 : x.regs 1 = dstBase)
    (hmem : MemHolds x.mem inBase (encBoolMatrix M))
    (hdisj : MemDisjoint inBase (encBoolMatrix M).length dstBase (encAPText (omvToAPText M)).length)
    (hfit : Fits w (max (inBase + (encBoolMatrix M).length)
      (dstBase + (encAPText (omvToAPText M)).length) + 2 * M.dim + 4)) :
    ∃ y, ExecWithin w writeAPTextCode x y (30 * (M.dim + 1) ^ 3 + 40) ∧
      MemHolds y.mem dstBase (encAPText (omvToAPText M)) ∧
      y.regs 0 = inBase ∧
      y.regs 1 = dstBase ∧
      y.regs 2 = (encAPText (omvToAPText M)).length ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (encAPText (omvToAPText M)).length) →
        y.mem a = x.mem a) := by
  set n := M.dim
  set outLen := (encAPText (omvToAPText M)).length
  have houtLen_ge : 2 * n + 3 ≤ outLen := by
    simp [outLen, encAPText_eq, omvToAPText_pat, apPattern_length]; omega
  have hfit_out : Fits w (dstBase + outLen + 2 * n + 4) := by
    have hle := le_max_right (inBase + (encBoolMatrix M).length) (dstBase + outLen)
    exact hfit.of_le (by omega)
  have hfit_in : Fits w (inBase + (encBoolMatrix M).length + 2 * n + 4) := by
    have hle := le_max_left (inBase + (encBoolMatrix M).length) (dstBase + outLen)
    exact hfit.of_le (by omega)
  have hfit1 : Fits w 1 := hfit_out.of_le (by omega)
  have hm0 : x.mem inBase = n := by
    have := hmem 0 (by rw [encBoolMatrix_length]; omega)
    simpa [encBoolMatrix_getElem_zero] using this
  -- Phase 1: write `[2*n + 1] ++ 0^n ++ [1] ++ 0^n ++ [0]` at `dstBase`
  obtain ⟨xA, hxA_exec, hxA0, hxA1, hxA3, hxA4, hxA5, hxA6, hxA13, hxA_mem, hxA_fr⟩ :=
    writeAPTextPhase1_exec hr0 hr1 hm0 (hfit_out.of_le (by omega))
  -- Phase 2: double loop emitting all `s_{i, j}` in `(j, i)` order
  have hj_init : ExecWithin (B := .standard) w (.op (.const 7 0)) xA (xA.set 7 0) 1 :=
    (Exec.const (B := .standard) (fits_zero w)).within
  set xB := xA.set 7 0
  let OuterP : ℕ → Data 14 → Prop := fun j y ↦
    y.regs 0 = inBase ∧
    y.regs 1 = dstBase ∧
    y.regs 3 = n ∧
    y.regs 4 = dstBase + (2 * n + 3) + (apEncFlatPrefix M j 0).length ∧
    y.regs 5 = dstBase + (2 * n + 2) ∧
    y.regs 6 = apCountPrefix M j 0 ∧
    y.regs 13 = 0 ∧
    MemHolds y.mem dstBase
      (([2 * n + 1] ++ (apPattern n).map Bool.toNat ++ [0]) ++ apEncFlatPrefix M j 0) ∧
    (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (2 * n + 3) + (apEncFlatPrefix M j 0).length) →
      y.mem a = x.mem a)
  have houter := ExecWithin.loop_count (B := .standard) (w := w) (N := n) (T :=
    n * (12 * n + 30) + 7)
    (index := 7) (limit := 3) OuterP
    (fun y hy ↦ hy.2.2.1)
    (fun y hy hjlt ↦ by
      obtain ⟨hy0, hy1, hy3, hy4, hy5, hy6, hy13, hy_mem, hy_fr⟩ := hy
      set j := y.regs 7
      have hi_init : ExecWithin (B := .standard) w (.op (.const 8 0)) y (y.set 8 0) 1 :=
        (Exec.const (B := .standard) (fits_zero w)).within
      set y0 := y.set 8 0
      obtain ⟨yEnd, hyEnd_exec, he0, he1, he3, he4, he5, he6, he7, he13, he_mem, he_fr⟩ :=
        writeAPTextInnerLoop_exec M (y0 := y0) hjlt hmem hdisj hfit_out hfit_in
          (by wram_simp [y0, hy0]) (by wram_simp [y0, hy1]) (by wram_simp [y0, hy3]; rfl)
          (by wram_simp [y0, hy4]; rfl) (by wram_simp [y0, hy5]; rfl) (by wram_simp [y0, hy6])
          (by wram_simp [y0]; rfl) (by wram_simp [y0]) (by wram_simp [y0, hy13]) hy_mem hy_fr
      -- Notice `apEncFlatPrefix M j n = apEncFlatPrefix M (j + 1) 0` and same for `apCountPrefix`!
      have hjlt' : j < M.dim := hjlt
      have hflat_roll : apEncFlatPrefix M j n = apEncFlatPrefix M (j + 1) 0 := by
        have htake_j : (List.finRange M.dim).take (j + 1) =
            (List.finRange M.dim).take j ++ [⟨j, hjlt'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hjlt'])]; simp
        have htake_n : (List.finRange M.dim).take M.dim = List.finRange M.dim := by simp
        change apEncFlatPrefix M j M.dim = apEncFlatPrefix M (j + 1) 0
        simp only [apEncFlatPrefix, hjlt', ↓reduceDIte, htake_j, htake_n, List.flatMap_append,
          List.flatMap_singleton]
        by_cases hj1 : j + 1 < M.dim <;> simp [hj1]
      have hcnt_roll : apCountPrefix M j n = apCountPrefix M (j + 1) 0 := by
        have htake_j : (List.finRange M.dim).take (j + 1) =
            (List.finRange M.dim).take j ++ [⟨j, hjlt'⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hjlt'])]; simp
        have htake_n : (List.finRange M.dim).take M.dim = List.finRange M.dim := by simp
        change apCountPrefix M j M.dim = apCountPrefix M (j + 1) 0
        simp only [apCountPrefix, hjlt', ↓reduceDIte, htake_j, htake_n, List.flatMap_append,
          List.flatMap_singleton, List.length_append]
        by_cases hj1 : j + 1 < M.dim <;> simp [hj1]
      -- Increment `j += 1`
      have hj1 : ExecWithin (B :=
        .standard) w (.op (.const 12 1)) yEnd (yEnd.set 12 1) 1 :=
        (Exec.const (B := .standard) hfit1).within
      set yEnd1 := yEnd.set 12 1
      have hj2 : ExecWithin (B :=
        .standard) w (.op (.bin .add 7 7 12))
          yEnd1 (yEnd1.set 7 (j + 1)) 1 := by
        have h := (Exec.bin (w := w) (x := yEnd1) (f := .add)
          (d := 7) (i := 7) (j := 12)
          (by simpa [BinOp.eval, yEnd1, he7] using hfit_out.of_le (by omega))).within
        simpa [BinOp.eval, yEnd1, he7] using h
      set yEnd2 := yEnd1.set 7 (j + 1)
      have houter_body := hi_init.seq (hyEnd_exec.seq (hj1.seq hj2))
      have houter_t : 1 + (M.dim * (12 * M.dim + 30) + 2 + (1 + 1)) ≤ n * (12 * n + 30) + 7 := by
        change 1 + (n * (12 * n + 30) + 2 + (1 + 1)) ≤ n * (12 * n + 30) + 7; omega
      have hyEnd2_mem : yEnd2.mem = yEnd.mem := rfl
      exact ⟨yEnd2, houter_body.mono houter_t,
        ⟨by wram_simp [yEnd2, yEnd1, he0], by wram_simp [yEnd2, yEnd1, he1],
          by wram_simp [yEnd2, yEnd1, he3]; rfl,
          by wram_simp [yEnd2, yEnd1, he4, ← hflat_roll]; rfl,
          by wram_simp [yEnd2, yEnd1, he5]; rfl,
          by wram_simp [yEnd2, yEnd1, he6, ← hcnt_roll]; rfl,
          by wram_simp [yEnd2, yEnd1, he13],
          by rw [hyEnd2_mem]; simpa [n, hflat_roll] using he_mem,
          by rw [hyEnd2_mem]; simpa [n, hflat_roll] using he_fr⟩,
        by wram_simp [yEnd2]⟩)
    (x := xB) (by simp [xB])
    ⟨by simp [xB, hxA0], by simp [xB, hxA1], by simp [xB, hxA3],
      by simp [xB, hxA4, apEncFlatPrefix], by simp [xB, hxA5],
      by simp [xB, hxA6, apCountPrefix], by simp [xB, hxA13],
      by simpa [xB, apEncFlatPrefix] using hxA_mem, by simpa [xB, apEncFlatPrefix] using hxA_fr⟩
  obtain ⟨xC, hxC_exec, ⟨hc0, hc1, hc3, hc4, hc5, hc6, _, hc_mem, hc_fr⟩, _⟩ := houter
  have htake_all : (List.finRange M.dim).take M.dim = List.finRange M.dim :=
    List.take_of_length_le (by simp)
  have hflat_end : apEncFlatPrefix M n 0 =
      (apStringList M).flatMap fun s ↦ s.length :: s.map Bool.toNat := by
    change apEncFlatPrefix M M.dim 0 = _
    simp [apEncFlatPrefix, apStringList_eq, htake_all]
  have hcnt_end : apCountPrefix M n 0 = (apStringSet M).card := by
    change apCountPrefix M M.dim 0 = _
    rw [card_apStringSet_eq]
    simp [apCountPrefix, apStringList_eq, htake_all]
  have hout_eq : (2 * n + 3) + (apEncFlatPrefix M n 0).length = outLen := by
    rw [hflat_end]
    simp [outLen, encAPText_eq, omvToAPText_pat, omvToAPText_strs, sort_apStringSet,
      apPattern_length]
    omega
  -- Phase 3: store `card` at `cardAddr = dstBase + (2 * n + 2)` and compute `outLen = cur -
  -- dstBase`
  have hfin1 : ExecWithin (B := .standard) w (.op (.store 5 6))
      xC (xC.write (dstBase + (2 * n + 2)) (apStringSet M).card) 1 := by
    have h := (Exec.store (B := .standard) (w := w) (x := xC)
      (a := 5) (s := 6)).within
    simpa [hc5, hc6, hcnt_end] using h
  set xD := xC.write (dstBase + (2 * n + 2)) (apStringSet M).card
  have hfin2 : ExecWithin (B :=
    .standard) w (.op (.bin .sub 2 4 1))
      xD (xD.set 2 outLen) 1 := by
    have h := (Exec.bin (w := w) (x := xD) (f := .sub)
      (d := 2) (i := 4) (j := 1)
      (by simpa [BinOp.eval, xD, hc4, hc1] using hfit_out.of_le (by omega))).within
    have hsub : dstBase + (2 * n + 3) + (apEncFlatPrefix M n 0).length - dstBase = outLen := by
      omega
    simpa [BinOp.eval, xD, hc4, hc1, hsub] using h
  set yFin := xD.set 2 outLen
  have hfull_exec := hxA_exec.seq (hj_init.seq (hxC_exec.seq (hfin1.seq hfin2)))
  have htime : (12 * n + 22) + (1 + ((n - 0) * (n * (12 * n + 30) + 7 + 2) + 2 + (1 + 1))) ≤
      30 * (n + 1) ^ 3 + 40 := by
    simp only [Nat.sub_zero]
    nlinarith only [Nat.zero_le n, Nat.zero_le (n ^ 2)]
  refine ⟨yFin, hfull_exec.mono (by simpa [xB] using htime), ?_,
    by simp [yFin, xD, hc0], by simp [yFin, xD, hc1], by simp [yFin], ?_⟩
  · intro idx hidx
    change Function.update xC.mem (dstBase + (2 * n + 2)) (apStringSet M).card (dstBase + idx) = _
    have hdim : M.dim = n := rfl
    set pref := [2 * n + 1] ++ (apPattern n).map Bool.toNat
    have hplen : pref.length = 2 * n + 2 := by simp [pref, apPattern_length]
    have hR : encAPText (omvToAPText M) = (pref ++ [(apStringSet M).card]) ++
        apEncFlatPrefix M n 0 := by
      simp [pref, encAPText_eq, omvToAPText_pat, omvToAPText_strs, sort_apStringSet, hflat_end,
        hdim, apPattern_length, List.append_assoc]
    by_cases hcard_idx : idx = 2 * n + 2
    · subst hcard_idx
      rw [Function.update_self]
      have hidxR : 2 * n + 2 < ((pref ++ [(apStringSet M).card]) ++
          apEncFlatPrefix M n 0).length := by rwa [← hR]
      trans ((pref ++ [(apStringSet M).card]) ++ apEncFlatPrefix M n 0)[2 * n + 2]'hidxR
      · rw [List.getElem_append_left (by simp [hplen]),
          List.getElem_append_right (by omega)]
        simp [hplen]
      · simp [hR]
    · rw [Function.update_of_ne (by omega)]
      have hidxL : idx < ((pref ++ [0]) ++ apEncFlatPrefix M n 0).length := by
        simp [pref, apPattern_length]; omega
      have hidxR : idx < ((pref ++ [(apStringSet M).card]) ++
          apEncFlatPrefix M n 0).length := by rwa [← hR]
      rw [hc_mem idx hidxL]
      trans ((pref ++ [(apStringSet M).card]) ++ apEncFlatPrefix M n 0)[idx]'hidxR
      · by_cases hlt : idx < 2 * n + 2
        · conv_lhs =>
            rw [List.getElem_append_left (by simp [hplen]; omega),
              List.getElem_append_left (by omega)]
          conv_rhs =>
            rw [List.getElem_append_left (by simp [hplen]; omega),
              List.getElem_append_left (by omega)]
        · have hge : 2 * n + 3 ≤ idx := by omega
          conv_lhs => rw [List.getElem_append_right (by simp [hplen]; omega)]
          conv_rhs => rw [List.getElem_append_right (by simp [hplen]; omega)]
          congr 1; simp [hplen]
      · simp [hR]
  · intro a ha
    change Function.update xC.mem (dstBase + (2 * n + 2)) (apStringSet M).card a = x.mem a
    rw [Function.update_of_ne (by omega)]
    exact hc_fr a (by omega)


end Papers.arxiv_2607_08566

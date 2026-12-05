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

public import Papers.arxiv_2607_08566.CliqueSegBuilders
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Verified Word-RAM Edge-Segment Writers (`E(G)` and `Γ(G)`)

This module implements and verifies the `O(n^3)` `Cslib.WordRAM.Code .standard` writers for the
two edge-enumerating clique gadget segments from Section 4.2:
* `writeGDEdgeSegCode` for `gdEdgeSeg (selectedGraph G useNbr nbrV) hE` (both `G` and `G_v`), and
* `writeEDConnSegCode` for `edConnSeg G.toSimpleGraph hE`.

## Main definitions

* `Papers.arxiv_2607_08566.writeGDEdgeSegCode`,
  `Papers.arxiv_2607_08566.writeEDConnSegCode`: verified `O(n^3)` Word-RAM segment writers.

## Main results

* `Papers.arxiv_2607_08566.writeGDEdgeSegCode_exec`,
  `Papers.arxiv_2607_08566.writeEDConnSegCode_exec`: exact `encEDSegmentNat` emission, memory
  framing, and `O(n^3)` instruction bounds.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-! ### 5. Edge-segment writers (`writeGDEdgeSegCode` and `writeEDConnSegCode`) -/

private def gdEdgeCheckMap : Fin 11 → Fin 22 := fun i ↦ ⟨i.val + 11, by omega⟩
private def gdEdgeRangeMap : Fin 6 → Fin 22 := fun i ↦ ⟨i.val + 11, by omega⟩

private theorem gdEdgeCheckMap_inj : Function.Injective gdEdgeCheckMap := fun _ _ h ↦
  Fin.ext (by simpa [gdEdgeCheckMap] using congrArg Fin.val h)

private theorem gdEdgeRangeMap_inj : Function.Injective gdEdgeRangeMap := fun _ _ h ↦
  Fin.ext (by simpa [gdEdgeRangeMap] using congrArg Fin.val h)

/-- Positive-branch emitter inside `writeGDEdgeSegCode`: appends
`(n + 3) :: gdEdgeStr n u v` at `r4`, increments `r6`, and advances `r4` by `n + 4`. -/
private def gdEdgeEmitBody : Code .standard 22 :=
  .seq (.op (.bin .add 6 6 9))
  (.seq (.op (.const 10 3))
  (.seq (.op (.bin .add 10 1 10))
  (.seq (.op (.store 4 10))
  (.seq (.op (.bin .add 4 4 9))
  (.seq (.op (.copy 11 4))
  (.seq (.op (.bin .add 12 7 9))
  (.seq (.op (.bin .sub 13 1 7))
  (.seq (writeIncRangeCode.rename gdEdgeRangeMap)
  (.seq (.op (.copy 4 11))
  (.seq (.op (.const 10 0))
  (.seq (.op (.store 4 10))
  (.seq (.op (.const 9 1))
  (.seq (.op (.bin .add 4 4 9))
  (.seq (.op (.bin .add 10 8 9))
  (.seq (.op (.store 4 10))
  (.seq (.op (.bin .add 4 4 9))
  (.seq (.op (.const 10 0))
  (.seq (.op (.store 4 10))
  (.seq (.op (.bin .add 4 4 9))
  (.seq (.op (.copy 11 4))
  (.seq (.op (.const 12 1))
  (.seq (.op (.copy 13 7))
  (.seq (writeIncRangeCode.rename gdEdgeRangeMap)
        (.op (.copy 4 11)))))))))))))))))))))))))

private theorem gdEdgeEmitBody_exec {w inBase n useNbr nbrV cur0 cardAddr cnt u v : ℕ}
    (hult : u < n) (hvlt : v < n) {x : Data 22}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = n) (hr2 : x.regs 2 = useNbr)
    (hr3 : x.regs 3 = nbrV) (hr4 : x.regs 4 = cur0) (hr5 : x.regs 5 = cardAddr)
    (hr6 : x.regs 6 = cnt) (hr7 : x.regs 7 = u) (hr8 : x.regs 8 = v) (hr9 : x.regs 9 = 1)
    (hfit : Fits w (max (cur0 + n + 5) (max (cnt + 1) (n + 3)))) :
    ∃ y, ExecWithin w gdEdgeEmitBody x y (7 * n + 35) ∧
      y.regs 0 = inBase ∧ y.regs 1 = n ∧ y.regs 2 = useNbr ∧ y.regs 3 = nbrV ∧
      y.regs 4 = cur0 + (n + 4) ∧ y.regs 5 = cardAddr ∧ y.regs 6 = cnt + 1 ∧
      y.regs 7 = u ∧ y.regs 8 = v ∧
      MemHolds y.mem cur0 ((n + 3) :: gdEdgeStr n ⟨u, hult⟩ ⟨v, hvlt⟩) ∧
      (∀ a, ¬(cur0 ≤ a ∧ a < cur0 + (n + 4)) → y.mem a = x.mem a) := by
  have h1 := le_max_left (cur0 + n + 5) (max (cnt + 1) (n + 3))
  have h2 := le_max_right (cur0 + n + 5) (max (cnt + 1) (n + 3))
  have h3 := le_max_left (cnt + 1) (n + 3)
  have h4 := le_max_right (cnt + 1) (n + 3)
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfcnt : Fits w (cnt + 1) := hfit.of_le (by omega)
  have hfn3 : Fits w (n + 3) := hfit.of_le (by omega)
  have hfcur1 : Fits w (cur0 + 1) := hfit.of_le (by omega)
  have hfu1 : Fits w (u + 1) := hfit.of_le (by omega)
  have hfnu : Fits w (n - u) := hfit.of_le (by omega)
  have hfv1 : Fits w (v + 1) := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold gdEdgeEmitBody
  wram_exec [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
  apply WP.name; intro w1 hw1'
  have hw1_mem : w1.mem = Function.update x.mem cur0 (n + 3) := by
    rw [hw1']; simp [Data.set_mem, Data.write_mem]
  obtain ⟨w2, hw2_exec, hw2_post, hw2_fr⟩ :=
    ExecWithin.rename_post gdEdgeRangeMap_inj
      (writeIncRangeCode_exec (w := w) (cur := cur0 + 1) (startVal := u + 1) (count := n - u)
        (x := w1.comap gdEdgeRangeMap)
        (by rw [Data.comap_regs, hw1']; wram_simp)
        (by rw [Data.comap_regs, hw1']; wram_simp)
        (by rw [Data.comap_regs, hw1']; wram_simp)
        (hfit.of_le (by
          have := le_max_left (cur0 + 1 + (n - u)) (u + 1 + (n - u))
          have := le_max_right (cur0 + 1 + (n - u)) (u + 1 + (n - u))
          omega)) hfit1)
  obtain ⟨hw2_11, _, _, hw2_mem, hw2_mfr⟩ := hw2_post
  have hw2_0 : w2.regs 0 = inBase := by
    rw [hw2_fr 0 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr0]
  have hw2_1 : w2.regs 1 = n := by
    rw [hw2_fr 1 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr1]
  have hw2_2 : w2.regs 2 = useNbr := by
    rw [hw2_fr 2 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr2]
  have hw2_3 : w2.regs 3 = nbrV := by
    rw [hw2_fr 3 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr3]
  have hw2_5 : w2.regs 5 = cardAddr := by
    rw [hw2_fr 5 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr5]
  have hw2_6 : w2.regs 6 = cnt + 1 := by
    rw [hw2_fr 6 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp
  have hw2_7 : w2.regs 7 = u := by
    rw [hw2_fr 7 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr7]
  have hw2_8 : w2.regs 8 = v := by
    rw [hw2_fr 8 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr8]
  have hw2_11' : w2.regs 11 = cur0 + 1 + (n - u) := by simpa [gdEdgeRangeMap] using hw2_11
  have hw2_mfr' : ∀ a, ¬(cur0 + 1 ≤ a ∧ a < cur0 + 1 + (n - u)) → w2.mem a = w1.mem a :=
    fun a ha ↦ by simpa [Data.comap_mem] using hw2_mfr a ha
  have hfm1 : Fits w (cur0 + 1 + (n - u) + 1) := hfit.of_le (by omega)
  have hfm2 : Fits w (cur0 + 1 + (n - u) + 1 + 1) := hfit.of_le (by omega)
  have hfm3 : Fits w (cur0 + 1 + (n - u) + 1 + 1 + 1) := hfit.of_le (by omega)
  refine WP.of_execWithin hw2_exec ?_
  wram_exec [hw2_0, hw2_1, hw2_2, hw2_3, hw2_5, hw2_6, hw2_7, hw2_8, hw2_11']
  apply WP.name; intro w3 hw3'
  have hw3_mem : w3.mem =
      Function.update
        (Function.update
          (Function.update w2.mem (cur0 + 1 + (n - u)) 0)
          (cur0 + 1 + (n - u) + 1) (v + 1))
        (cur0 + 1 + (n - u) + 2) 0 := by
    rw [hw3']; simp [Data.set_mem, Data.write_mem, Nat.add_assoc]
  obtain ⟨w4, hw4_exec, hw4_post, hw4_fr⟩ :=
    ExecWithin.rename_post gdEdgeRangeMap_inj
      (writeIncRangeCode_exec (w := w) (cur := cur0 + 4 + (n - u)) (startVal := 1) (count := u)
        (x := w3.comap gdEdgeRangeMap)
        (by rw [Data.comap_regs, hw3']; wram_simp; omega)
        (by rw [Data.comap_regs, hw3']; wram_simp)
        (by rw [Data.comap_regs, hw3']; wram_simp)
        (hfit.of_le (by
          have := le_max_left (cur0 + 4 + (n - u) + u) (1 + u)
          have := le_max_right (cur0 + 4 + (n - u) + u) (1 + u)
          omega)) hfit1)
  obtain ⟨hw4_11, _, _, hw4_mem, hw4_mfr⟩ := hw4_post
  have hw4_0 : w4.regs 0 = inBase := by
    rw [hw4_fr 0 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_0]
  have hw4_1 : w4.regs 1 = n := by
    rw [hw4_fr 1 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_1]
  have hw4_2 : w4.regs 2 = useNbr := by
    rw [hw4_fr 2 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_2]
  have hw4_3 : w4.regs 3 = nbrV := by
    rw [hw4_fr 3 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_3]
  have hw4_5 : w4.regs 5 = cardAddr := by
    rw [hw4_fr 5 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_5]
  have hw4_6 : w4.regs 6 = cnt + 1 := by
    rw [hw4_fr 6 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_6]
  have hw4_7 : w4.regs 7 = u := by
    rw [hw4_fr 7 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_7]
  have hw4_8 : w4.regs 8 = v := by
    rw [hw4_fr 8 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_8]
  have hw4_11' : w4.regs 11 = cur0 + 4 + (n - u) + u := by simpa [gdEdgeRangeMap] using hw4_11
  have hw4_mfr' : ∀ a, ¬(cur0 + 4 + (n - u) ≤ a ∧ a < cur0 + 4 + (n - u) + u) →
      w4.mem a = w3.mem a := fun a ha ↦ by simpa [Data.comap_mem] using hw4_mfr a ha
  refine WP.of_execWithin hw4_exec ?_
  wram_exec [hw4_0, hw4_1, hw4_2, hw4_3, hw4_5, hw4_6, hw4_7, hw4_8, hw4_11']
  refine ⟨by wram_simp [hw4_0], by wram_simp [hw4_1], by wram_simp [hw4_2],
    by wram_simp [hw4_3], by wram_simp; omega, by wram_simp [hw4_5], by wram_simp [hw4_6],
    by wram_simp [hw4_7], by wram_simp [hw4_8], ?_, ?_⟩
  · have hstr_eq : (n + 3) :: gdEdgeStr n ⟨u, hult⟩ ⟨v, hvlt⟩ =
        [n + 3] ++ List.range' (u + 1) (n - u) ++ [0, v + 1, 0] ++ List.range' 1 u := by
      simp [gdEdgeStr_eq, cliqueM_drop_eq_range', cliqueM_take_eq_range' (Nat.le_of_lt hult),
        List.append_assoc]
    rw [hstr_eq, memHolds_append_iff]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [memHolds_append_iff]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [memHolds_append_iff]
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have ht0 : t = 0 := by simp at ht; omega
          subst ht0; simp only [Data.set_mem, Nat.add_zero]
          rw [hw4_mfr' _ (by omega), hw3_mem, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            hw2_mfr' _ (by omega), hw1_mem, Function.update_self]; rfl
        · simp only [List.length_range'] at ht
          simp only [Data.set_mem]
          have heq : cur0 + [n + 3].length + t = cur0 + 1 + t := by simp
          rw [heq, hw4_mfr' _ (by omega), hw3_mem, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have h := hw2_mem t (by simpa using ht)
          simp only [Data.comap_mem] at h; exact h
      · simp only [List.length_cons, List.length_nil] at ht
        simp only [Data.set_mem]
        have hlen1 : ([n + 3] ++ List.range' (u + 1) (n - u)).length = 1 + (n - u) := by
          simp; omega
        rw [hlen1]
        have heq : cur0 + (1 + (n - u)) + t = cur0 + 1 + (n - u) + t := by omega
        rw [heq, hw4_mfr' _ (by omega), hw3_mem]
        match t, ht with
        | 0, _ =>
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            add_zero, Function.update_self]; rfl
        | 1, _ =>
          rw [Function.update_of_ne (by omega), Function.update_self]; rfl
        | 2, _ =>
          rw [Function.update_self]; rfl
    · simp only [List.length_range'] at ht
      simp only [Data.set_mem]
      have hlen2 : ([n + 3] ++ List.range' (u + 1) (n - u) ++ [0, v + 1, 0]).length =
          4 + (n - u) := by simp; omega
      rw [hlen2]
      have heq : cur0 + (4 + (n - u)) + t = cur0 + 4 + (n - u) + t := by omega
      rw [heq]
      have h := hw4_mem t (by simpa using ht)
      simp only [Data.comap_mem] at h; exact h
  · intro a ha
    simp only [Data.set_mem]
    rw [hw4_mfr' a (by omega), hw3_mem, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hw2_mfr' a (by omega), hw1_mem, Function.update_of_ne (by omega)]

/-- `writeGDEdgeSegCode`: writes `encEDSegmentNat (gdEdgeSeg H hE).toEDSegment` at `r4`,
advancing `r4` by `(encEDSegmentNat ...).length`, where `H = selectedGraph G useNbr nbrV`
(22 regs).
- `r0 = inBase`, `r1 = n`, `r2 = useNbr`, `r3 = nbrV`, `r4 = cur`, `r5 = cardAddr`,
  `r6 = cardCount`, `r7 = u`, `r8 = w`, `r9 = tmp1`, `r10 = tmp2`, `r11..r21 = callee bank`. -/
def writeGDEdgeSegCode : Code .standard 22 :=
  .seq (.op (.copy 5 4))
  (.seq (.op (.const 6 0))
  (.seq (.op (.store 4 6))
  (.seq (.op (.const 9 1))
  (.seq (.op (.bin .add 4 4 9))
  (.seq (.op (.const 7 0))
  (.seq (.loop (.lt 7 1)
    (.seq (.op (.const 8 0))
    (.seq (.loop (.lt 8 1)
      (.seq (.op (.copy 11 0))
      (.seq (.op (.copy 12 1))
      (.seq (.op (.copy 13 2))
      (.seq (.op (.copy 14 3))
      (.seq (.op (.copy 15 7))
      (.seq (.op (.copy 16 8))
      (.seq (checkSelectedEdgeCode.rename gdEdgeCheckMap)
      (.seq (.op (.const 9 1))
      (.seq (.branch (.eq 17 9) gdEdgeEmitBody (.op (.copy 6 6)))
      (.seq (.op (.const 9 1))
            (.op (.bin .add 8 8 9)))))))))))))
    (.seq (.op (.const 9 1))
          (.op (.bin .add 7 7 9))))))
  (.op (.store 5 6))))))))

theorem writeGDEdgeSegCode_isRandFree : writeGDEdgeSegCode.IsRandFree := by
  simp [writeGDEdgeSegCode, gdEdgeEmitBody, Code.IsRandFree, code_isRandFree_rename,
    checkSelectedEdgeCode_isRandFree, writeIncRangeCode_isRandFree]

theorem writeGDEdgeSegCode_noWidth : ¬writeGDEdgeSegCode.ReadsWidth := by
  simp [writeGDEdgeSegCode, gdEdgeEmitBody, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    code_readsWidth_rename, checkSelectedEdgeCode_noWidth, writeIncRangeCode_noWidth]

theorem writeGDEdgeSegCode_exec (G : GraphInput) {w inBase useNbr nbrV cur : ℕ}
    (huse : useNbr = 0 ∨ (useNbr = 1 ∧ nbrV < G.dim))
    (hE : ∃ u v : Fin G.dim, (selectedGraph G useNbr nbrV).Adj u v)
    {x : Data 22}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = G.dim)
    (hr2 : x.regs 2 = useNbr) (hr3 : x.regs 3 = nbrV) (hr4 : x.regs 4 = cur)
    (hG : MemHolds x.mem inBase G.enc)
    (hdisj : MemDisjoint inBase G.enc.length cur
      (encEDSegmentNat (gdEdgeSeg (selectedGraph G useNbr nbrV) hE).toEDSegment).length)
    (hfit : Fits w (max (inBase + G.enc.length)
      (cur + (encEDSegmentNat (gdEdgeSeg (selectedGraph G useNbr nbrV) hE).toEDSegment).length) +
      G.dim + 6)) :
    ∃ y, ExecWithin w writeGDEdgeSegCode x y (G.dim * (G.dim * (14 * G.dim + 74) + 8) + 12) ∧
      y.regs 0 = inBase ∧ y.regs 1 = G.dim ∧ y.regs 2 = useNbr ∧ y.regs 3 = nbrV ∧
      y.regs 4 = cur +
        (encEDSegmentNat (gdEdgeSeg (selectedGraph G useNbr nbrV) hE).toEDSegment).length ∧
      MemHolds y.mem cur
        (encEDSegmentNat (gdEdgeSeg (selectedGraph G useNbr nbrV) hE).toEDSegment) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur +
        (encEDSegmentNat (gdEdgeSeg (selectedGraph G useNbr nbrV) hE).toEDSegment).length) →
        y.mem a = x.mem a) := by
  set H := selectedGraph G useNbr nbrV
  set seg := (gdEdgeSeg H hE).toEDSegment
  have hsort : seg.strings.sort natListRel =
      ((List.finRange G.dim).flatMap fun a ↦
        (List.finRange G.dim).filterMap fun b ↦
          if H.Adj a b then some (gdEdgeStr G.dim a b) else none) := by
    simpa [seg, GDSegment.toEDSegment_strings] using sort_gdEdgeSeg H hE
  have hflat_end : adjFlatPrefix H.Adj (gdEdgeStr G.dim) G.dim 0 =
      (seg.strings.sort natListRel).flatMap fun s ↦ s.length :: s := by
    rw [hsort]; exact adjFlatPrefix_end H.Adj (gdEdgeStr G.dim)
  have hcnt_end : adjCountPrefix H.Adj G.dim 0 = seg.strings.card := by
    rw [adjCountPrefix_end H.Adj (gdEdgeStr G.dim), ← hsort, Finset.length_sort]
  have hseg_len : (encEDSegmentNat seg).length =
      1 + (adjFlatPrefix H.Adj (gdEdgeStr G.dim) G.dim 0).length := by
    simp [encEDSegmentNat_eq, hflat_end]; omega
  have hfit_in : Fits w (inBase + G.enc.length + G.dim + 6) :=
    hfit.of_le (by
      have := le_max_left (inBase + G.enc.length) (cur + (encEDSegmentNat seg).length)
      omega)
  have hfit_cur : Fits w (cur + (encEDSegmentNat seg).length + G.dim + 6) :=
    hfit.of_le (by
      have := le_max_right (inBase + G.enc.length) (cur + (encEDSegmentNat seg).length)
      omega)
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit_cur.of_le (by omega)
  have hfit3 : Fits w 3 := hfit_cur.of_le (by omega)
  have hfit_n3 : Fits w (G.dim + 3) := hfit_cur.of_le (by omega)
  have hfit_c1 : Fits w (cur + 1) := hfit_cur.of_le (by omega)
  apply WP.exists_execWithin
  unfold writeGDEdgeSegCode
  wram_exec [hr0, hr1, hr2, hr3, hr4]
  apply wp_loop_count (N := G.dim) (T := G.dim * (14 * G.dim + 74) + 6)
    (fun u z ↦ z.regs 0 = inBase ∧ z.regs 1 = G.dim ∧ z.regs 2 = useNbr ∧ z.regs 3 = nbrV ∧
      z.regs 4 = cur + 1 + (adjFlatPrefix H.Adj (gdEdgeStr G.dim) u 0).length ∧
      z.regs 5 = cur ∧ z.regs 6 = adjCountPrefix H.Adj u 0 ∧
      MemHolds z.mem cur (0 :: adjFlatPrefix H.Adj (gdEdgeStr G.dim) u 0) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + 1 + (adjFlatPrefix H.Adj (gdEdgeStr G.dim) u 0).length) →
        z.mem a = x.mem a))
  · exact fun z hz ↦ hz.2.1
  · intro z hz hult
    obtain ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, hzmem, hzfr⟩ := hz
    set u := z.regs 7
    have hfu1 : Fits w (u + 1) := hfit_cur.of_le (by omega)
    wram_exec [hz0, hz1, hz2, hz3, hz4, hz5, hz6]
    apply wp_loop_count (N := G.dim) (T := 14 * G.dim + 72)
      (fun v z' ↦ z'.regs 0 = inBase ∧ z'.regs 1 = G.dim ∧ z'.regs 2 = useNbr ∧
        z'.regs 3 = nbrV ∧
        z'.regs 4 = cur + 1 + (adjFlatPrefix H.Adj (gdEdgeStr G.dim) u v).length ∧
        z'.regs 5 = cur ∧ z'.regs 6 = adjCountPrefix H.Adj u v ∧ z'.regs 7 = u ∧
        MemHolds z'.mem cur (0 :: adjFlatPrefix H.Adj (gdEdgeStr G.dim) u v) ∧
        (∀ a, ¬(cur ≤ a ∧ a < cur + 1 + (adjFlatPrefix H.Adj (gdEdgeStr G.dim) u v).length) →
          z'.mem a = x.mem a))
    · exact fun z' hz' ↦ hz'.2.1
    · intro z' hz' hvlt
      obtain ⟨hz'0, hz'1, hz'2, hz'3, hz'4, hz'5, hz'6, hz'7, hz'mem, hz'fr⟩ := hz'
      set v := z'.regs 8
      set pref := adjFlatPrefix H.Adj (gdEdgeStr G.dim) u v
      have hpref_le : pref.length ≤ (adjFlatPrefix H.Adj (gdEdgeStr G.dim) G.dim 0).length :=
        adjFlatPrefix_length_le H.Adj (gdEdgeStr G.dim) (Nat.le_of_lt hult) (Nat.le_of_lt hvlt)
      have hz'G : MemHolds z'.mem inBase G.enc :=
        hG.of_eq_on fun a ha1 ha2 ↦ hz'fr a (by
          have hnot := hdisj.not_mem_right ⟨ha1, ha2⟩; omega)
      have hfv1 : Fits w (v + 1) := hfit_cur.of_le (by omega)
      wram_exec [hz'0, hz'1, hz'2, hz'3, hz'4, hz'5, hz'6, hz'7]
      apply WP.name; intro z1 hz1'
      obtain ⟨z2, hz2_exec, hz2_post, hz2_fr⟩ :=
        ExecWithin.rename_post gdEdgeCheckMap_inj
          (checkSelectedEdgeCode_exec G ⟨u, hult⟩ ⟨v, hvlt⟩ huse (w := w) (inBase := inBase)
            (x := z1.comap gdEdgeCheckMap)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp; rfl)
            (by simpa [Data.comap_mem, hz1'] using hz'G)
            (hfit_in.of_le (by omega)))
      obtain ⟨_, hz2_iff, hz2_mem⟩ := hz2_post
      have hz2_0 : z2.regs 0 = inBase := by
        rw [hz2_fr 0 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'0]
      have hz2_1 : z2.regs 1 = G.dim := by
        rw [hz2_fr 1 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'1]
      have hz2_2 : z2.regs 2 = useNbr := by
        rw [hz2_fr 2 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'2]
      have hz2_3 : z2.regs 3 = nbrV := by
        rw [hz2_fr 3 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'3]
      have hz2_4 : z2.regs 4 = cur + 1 + pref.length := by
        rw [hz2_fr 4 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'4]
      have hz2_5 : z2.regs 5 = cur := by
        rw [hz2_fr 5 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'5]
      have hz2_6 : z2.regs 6 = adjCountPrefix H.Adj u v := by
        rw [hz2_fr 6 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'6]
      have hz2_7 : z2.regs 7 = u := by
        rw [hz2_fr 7 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'7]
      have hz2_8 : z2.regs 8 = v := by
        rw [hz2_fr 8 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp; rfl
      have hz2_17 : z2.regs 17 = 1 ↔ H.Adj ⟨u, hult⟩ ⟨v, hvlt⟩ := by
        simpa [gdEdgeCheckMap, H] using hz2_iff
      have hz2_mem' : z2.mem = z'.mem := by
        have hm1 : z1.mem = z'.mem := by rw [hz1']; rfl
        have hm2 : z2.mem = z1.mem := by simpa [Data.comap_mem] using hz2_mem
        rw [hm2, hm1]
      have hcard_le_len : seg.strings.card ≤ (encEDSegmentNat seg).length := by
        rw [hseg_len, hflat_end, ← Finset.length_sort (s := seg.strings) natListRel]
        have h1 : ∀ ls : List (List ℕ),
            ls.length ≤ (ls.flatMap fun s ↦ s.length :: s).length := by
          intro ls; induction ls with | nil => simp | cons _ _ ih => simp; omega
        have := h1 (seg.strings.sort natListRel); omega
      have hcnt_cur_le : adjCountPrefix H.Adj u v ≤ seg.strings.card := by
        rw [← hcnt_end]
        exact adjCountPrefix_le H.Adj (Nat.le_of_lt hult) (Nat.le_of_lt hvlt)
      refine WP.of_execWithin hz2_exec ?_
      wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz2_5, hz2_6, hz2_7, hz2_8]
      · -- Edge present (`H.Adj u v`): call `gdEdgeEmitBody_exec`
        have hadj : H.Adj ⟨u, hult⟩ ⟨v, hvlt⟩ := hz2_17.mp (by assumption)
        have hstep_f : adjFlatPrefix H.Adj (gdEdgeStr G.dim) u (v + 1) =
            pref ++ ((G.dim + 3) :: gdEdgeStr G.dim ⟨u, hult⟩ ⟨v, hvlt⟩) := by
          rw [adjFlatPrefix_step H.Adj (gdEdgeStr G.dim) hult hvlt]
          simp [pref, hadj, gdEdgeStr_length]
        have hstep_c : adjCountPrefix H.Adj u (v + 1) = adjCountPrefix H.Adj u v + 1 := by
          rw [adjCountPrefix_step H.Adj hult hvlt]; simp [hadj]
        have hstep_len : (adjFlatPrefix H.Adj (gdEdgeStr G.dim) u (v + 1)).length =
            pref.length + (G.dim + 4) := by
          rw [hstep_f]; simp [gdEdgeStr_length]
        have hnext_le : pref.length + (G.dim + 4) ≤
            (adjFlatPrefix H.Adj (gdEdgeStr G.dim) G.dim 0).length := by
          rw [← hstep_len]
          exact adjFlatPrefix_length_le H.Adj (gdEdgeStr G.dim) (Nat.le_of_lt hult) hvlt
        apply WP.name; intro b0 hb0
        have hb0_mem : b0.mem = z'.mem := by rw [hb0]; simp [Data.set_mem, hz2_mem']
        obtain ⟨b1, hb1_exec, hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, hb1_6, hb1_7, hb1_8,
            hb1_mem, hb1_fr⟩ :=
          gdEdgeEmitBody_exec hult hvlt (w := w) (inBase := inBase) (useNbr := useNbr)
            (nbrV := nbrV) (cur0 := cur + 1 + pref.length) (cardAddr := cur)
            (cnt := adjCountPrefix H.Adj u v) (x := b0)
            (by rw [hb0]; wram_simp [hz2_0]) (by rw [hb0]; wram_simp [hz2_1])
            (by rw [hb0]; wram_simp [hz2_2]) (by rw [hb0]; wram_simp [hz2_3])
            (by rw [hb0]; wram_simp [hz2_4]) (by rw [hb0]; wram_simp [hz2_5])
            (by rw [hb0]; wram_simp [hz2_6]) (by rw [hb0]; wram_simp [hz2_7])
            (by rw [hb0]; wram_simp [hz2_8]) (by rw [hb0]; wram_simp)
            (hfit_cur.of_le (by
              have := le_max_left (cur + 1 + pref.length + G.dim + 5)
                (max (adjCountPrefix H.Adj u v + 1) (G.dim + 3))
              have := le_max_right (cur + 1 + pref.length + G.dim + 5)
                (max (adjCountPrefix H.Adj u v + 1) (G.dim + 3))
              have := le_max_left (adjCountPrefix H.Adj u v + 1) (G.dim + 3)
              have := le_max_right (adjCountPrefix H.Adj u v + 1) (G.dim + 3)
              omega))
        refine WP.of_execWithin hb1_exec ?_
        wram_exec [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, hb1_6, hb1_7, hb1_8]
        refine ⟨⟨by wram_simp [hb1_0], by wram_simp [hb1_1], by wram_simp [hb1_2],
          by wram_simp [hb1_3], by wram_simp [hb1_4, hstep_len]; omega, by wram_simp [hb1_5],
          by wram_simp [hb1_6, hstep_c], by wram_simp [hb1_7], ?_, ?_⟩, by wram_simp [hb1_8]⟩
        · have hcons : 0 :: adjFlatPrefix H.Adj (gdEdgeStr G.dim) u (v + 1) =
              (0 :: pref) ++ ((G.dim + 3) :: gdEdgeStr G.dim ⟨u, hult⟩ ⟨v, hvlt⟩) := by
            rw [hstep_f]; rfl
          rw [hcons, memHolds_append_iff]
          refine ⟨hz'mem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
          · simp only [Data.set_mem, List.length_cons] at ha2 ⊢
            rw [hb1_fr a (by omega), hb0_mem]
          · simp only [Data.set_mem, List.length_cons]
            have heq : cur + (pref.length + 1) = cur + 1 + pref.length := by omega
            rw [heq]; exact hb1_mem
        · intro a ha
          rw [hstep_len] at ha
          simp only [Data.set_mem]
          rw [hb1_fr a (by omega), hb0_mem]
          exact hz'fr a (by omega)
      · -- No edge (`¬H.Adj u v`): no-op
        have hnadj : ¬H.Adj ⟨u, hult⟩ ⟨v, hvlt⟩ := fun h ↦ ‹¬z2.regs 17 = 1› (hz2_17.mpr h)
        have hstep_f : adjFlatPrefix H.Adj (gdEdgeStr G.dim) u (v + 1) = pref := by
          rw [adjFlatPrefix_step H.Adj (gdEdgeStr G.dim) hult hvlt]; simp [pref, hnadj]
        have hstep_c : adjCountPrefix H.Adj u (v + 1) = adjCountPrefix H.Adj u v := by
          rw [adjCountPrefix_step H.Adj hult hvlt]; simp [hnadj]
        exact ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
          by wram_simp [hz2_3], by wram_simp [hz2_4, hstep_f], by wram_simp [hz2_5],
          by wram_simp [hz2_6, hstep_c], by wram_simp [hz2_7],
          by simpa [Data.set_mem, hz2_mem', hstep_f] using hz'mem,
          by simpa [Data.set_mem, hz2_mem', hstep_f] using hz'fr⟩, by wram_simp [hz2_8]⟩
    · wram_simp; exact Nat.zero_le _
    · exact ⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2], by wram_simp [hz3],
        by wram_simp [hz4], by wram_simp [hz5], by wram_simp [hz6], by wram_simp; rfl,
        hzmem, hzfr⟩
    · intro z2 ⟨hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz2_5, hz2_6, hz2_7, hz2_mem, hz2_fr⟩ _
      have hrf : adjFlatPrefix H.Adj (gdEdgeStr G.dim) u G.dim =
          adjFlatPrefix H.Adj (gdEdgeStr G.dim) (u + 1) 0 :=
        adjFlatPrefix_roll H.Adj (gdEdgeStr G.dim) hult
      have hrc : adjCountPrefix H.Adj u G.dim = adjCountPrefix H.Adj (u + 1) 0 :=
        adjCountPrefix_roll H.Adj hult
      wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz2_5, hz2_6, hz2_7]
      exact ⟨by wram_simp; rw [show 14 * G.dim + 72 + 2 = 14 * G.dim + 74 by omega]; omega,
        ⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
        by wram_simp [hz2_3], by wram_simp [hz2_4, hrf], by wram_simp [hz2_5],
        by wram_simp [hz2_6, hrc], by simpa [Data.set_mem, hrf] using hz2_mem,
        by simpa [Data.set_mem, hrf] using hz2_fr⟩, by wram_simp [hz2_7]⟩
  · wram_simp; exact Nat.zero_le _
  · refine ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp [hr2], by wram_simp [hr3],
      by wram_simp; simp [adjFlatPrefix_zero_zero], by wram_simp,
      by wram_simp; simp [adjCountPrefix_zero_zero], ?_, ?_⟩
    · intro t ht; have ht0 : t = 0 := by simp [adjFlatPrefix_zero_zero] at ht; omega
      subst ht0; simp [adjFlatPrefix_zero_zero, Data.set_mem, Data.write_mem]
    · intro a ha; simp [adjFlatPrefix_zero_zero] at ha
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
  · intro y ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hymem, hyfr⟩ _
    wram_exec [hy0, hy1, hy2, hy3, hy4, hy5, hy6]
    refine ⟨by
        wram_simp
        rw [show G.dim * (14 * G.dim + 74) + 6 + 2 = G.dim * (14 * G.dim + 74) + 8 by omega]
        omega,
      by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hy2],
      by wram_simp [hy3], by wram_simp [hy4, hseg_len]; omega, ?_, ?_⟩
    · intro t ht
      simp only [Data.write_mem, encEDSegmentNat_eq, ← hflat_end, ← hcnt_end] at ht ⊢
      cases t with
      | zero => rw [Nat.add_zero, Function.update_self]; rfl
      | succ t' =>
        rw [Function.update_of_ne (by omega)]
        have h := hymem (t' + 1) (by simpa using ht)
        simpa using h
    · intro a ha
      rw [hseg_len] at ha
      simp only [Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hyfr a (by omega)

private def edConnRangeMap : Fin 6 → Fin 16 := fun i ↦ ⟨i.val + 10, by omega⟩

private theorem edConnRangeMap_inj : Function.Injective edConnRangeMap := fun _ _ h ↦
  Fin.ext (by simpa [edConnRangeMap] using congrArg Fin.val h)

/-- Positive-branch emitter inside `writeEDConnSegCode`: appends
`((n - u) + v + 3) :: edConnStr n u v` at `r2`, increments `r4`, and advances `r2` by
`(n - u) + v + 4`. -/
private def edConnEmitBody : Code .standard 16 :=
  .seq (.op (.bin .add 4 4 7))
  (.seq (.op (.bin .sub 8 1 5))
  (.seq (.op (.bin .add 9 8 6))
  (.seq (.op (.const 7 3))
  (.seq (.op (.bin .add 9 9 7))
  (.seq (.op (.store 2 9))
  (.seq (.op (.const 7 1))
  (.seq (.op (.bin .add 2 2 7))
  (.seq (.op (.copy 10 2))
  (.seq (.op (.bin .add 11 5 7))
  (.seq (.op (.copy 12 8))
  (.seq (writeIncRangeCode.rename edConnRangeMap)
  (.seq (.op (.copy 2 10))
  (.seq (.op (.const 7 1))
  (.seq (.op (.bin .add 8 1 7))
  (.seq (.op (.store 2 8))
  (.seq (.op (.bin .add 2 2 7))
  (.seq (.op (.const 9 2))
  (.seq (.op (.bin .add 9 1 9))
  (.seq (.op (.store 2 9))
  (.seq (.op (.bin .add 2 2 7))
  (.seq (.op (.store 2 8))
  (.seq (.op (.bin .add 2 2 7))
  (.seq (.op (.copy 10 2))
  (.seq (.op (.const 11 1))
  (.seq (.op (.copy 12 6))
  (.seq (writeIncRangeCode.rename edConnRangeMap)
        (.op (.copy 2 10))))))))))))))))))))))))))))

private theorem edConnEmitBody_exec {w inBase n cur0 cardAddr cnt u v : ℕ}
    (hult : u < n) (hvlt : v < n) {x : Data 16}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = n) (hr2 : x.regs 2 = cur0)
    (hr3 : x.regs 3 = cardAddr) (hr4 : x.regs 4 = cnt) (hr5 : x.regs 5 = u)
    (hr6 : x.regs 6 = v) (hr7 : x.regs 7 = 1)
    (hfit : Fits w (max (cur0 + ((n - u) + v + 5)) (max (cnt + 1) (2 * n + 3)))) :
    ∃ y, ExecWithin w edConnEmitBody x y (14 * n + 40) ∧
      y.regs 0 = inBase ∧ y.regs 1 = n ∧ y.regs 2 = cur0 + ((n - u) + v + 4) ∧
      y.regs 3 = cardAddr ∧ y.regs 4 = cnt + 1 ∧ y.regs 5 = u ∧ y.regs 6 = v ∧
      MemHolds y.mem cur0 (((n - u) + v + 3) :: edConnStr n ⟨u, hult⟩ ⟨v, hvlt⟩) ∧
      (∀ a, ¬(cur0 ≤ a ∧ a < cur0 + ((n - u) + v + 4)) → y.mem a = x.mem a) := by
  have h1 := le_max_left (cur0 + ((n - u) + v + 5)) (max (cnt + 1) (2 * n + 3))
  have h2 := le_max_right (cur0 + ((n - u) + v + 5)) (max (cnt + 1) (2 * n + 3))
  have h3 := le_max_left (cnt + 1) (2 * n + 3)
  have h4 := le_max_right (cnt + 1) (2 * n + 3)
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfcnt : Fits w (cnt + 1) := hfit.of_le (by omega)
  have hfnu : Fits w (n - u) := hfit.of_le (by omega)
  have hfnuv : Fits w (n - u + v) := hfit.of_le (by omega)
  have hfnuv3 : Fits w (n - u + v + 3) := hfit.of_le (by omega)
  have hfcur1 : Fits w (cur0 + 1) := hfit.of_le (by omega)
  have hfu1 : Fits w (u + 1) := hfit.of_le (by omega)
  have hfn1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hfn2 : Fits w (n + 2) := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold edConnEmitBody
  wram_exec [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  apply WP.name; intro w1 hw1'
  have hw1_mem : w1.mem = Function.update x.mem cur0 (n - u + v + 3) := by
    rw [hw1']; simp [Data.set_mem, Data.write_mem]
  obtain ⟨w2, hw2_exec, hw2_post, hw2_fr⟩ :=
    ExecWithin.rename_post edConnRangeMap_inj
      (writeIncRangeCode_exec (w := w) (cur := cur0 + 1) (startVal := u + 1) (count := n - u)
        (x := w1.comap edConnRangeMap)
        (by rw [Data.comap_regs, hw1']; wram_simp)
        (by rw [Data.comap_regs, hw1']; wram_simp)
        (by rw [Data.comap_regs, hw1']; wram_simp)
        (hfit.of_le (by
          have := le_max_left (cur0 + 1 + (n - u)) (u + 1 + (n - u))
          have := le_max_right (cur0 + 1 + (n - u)) (u + 1 + (n - u))
          omega)) hfit1)
  obtain ⟨hw2_10, _, _, hw2_mem, hw2_mfr⟩ := hw2_post
  have hw2_0 : w2.regs 0 = inBase := by
    rw [hw2_fr 0 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr0]
  have hw2_1 : w2.regs 1 = n := by
    rw [hw2_fr 1 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr1]
  have hw2_3 : w2.regs 3 = cardAddr := by
    rw [hw2_fr 3 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr3]
  have hw2_4 : w2.regs 4 = cnt + 1 := by
    rw [hw2_fr 4 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp
  have hw2_5 : w2.regs 5 = u := by
    rw [hw2_fr 5 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr5]
  have hw2_6 : w2.regs 6 = v := by
    rw [hw2_fr 6 (offsetMap_ne (by omega) (by decide)), hw1']; wram_simp [hr6]
  have hw2_10' : w2.regs 10 = cur0 + 1 + (n - u) := by simpa [edConnRangeMap] using hw2_10
  have hw2_mfr' : ∀ a, ¬(cur0 + 1 ≤ a ∧ a < cur0 + 1 + (n - u)) → w2.mem a = w1.mem a :=
    fun a ha ↦ by simpa [Data.comap_mem] using hw2_mfr a ha
  have hfm1 : Fits w (cur0 + 1 + (n - u) + 1) := hfit.of_le (by omega)
  have hfm2 : Fits w (cur0 + 1 + (n - u) + 1 + 1) := hfit.of_le (by omega)
  have hfm3 : Fits w (cur0 + 1 + (n - u) + 1 + 1 + 1) := hfit.of_le (by omega)
  refine WP.of_execWithin hw2_exec ?_
  wram_exec [hw2_0, hw2_1, hw2_3, hw2_4, hw2_5, hw2_6, hw2_10']
  apply WP.name; intro w3 hw3'
  have hw3_mem : w3.mem =
      Function.update
        (Function.update
          (Function.update w2.mem (cur0 + 1 + (n - u)) (n + 1))
          (cur0 + 1 + (n - u) + 1) (n + 2))
        (cur0 + 1 + (n - u) + 2) (n + 1) := by
    rw [hw3']; simp [Data.set_mem, Data.write_mem, Nat.add_assoc]
  obtain ⟨w4, hw4_exec, hw4_post, hw4_fr⟩ :=
    ExecWithin.rename_post edConnRangeMap_inj
      (writeIncRangeCode_exec (w := w) (cur := cur0 + 4 + (n - u)) (startVal := 1) (count := v)
        (x := w3.comap edConnRangeMap)
        (by rw [Data.comap_regs, hw3']; wram_simp; omega)
        (by rw [Data.comap_regs, hw3']; wram_simp)
        (by rw [Data.comap_regs, hw3']; wram_simp)
        (hfit.of_le (by
          have := le_max_left (cur0 + 4 + (n - u) + v) (1 + v)
          have := le_max_right (cur0 + 4 + (n - u) + v) (1 + v)
          omega)) hfit1)
  obtain ⟨hw4_10, _, _, hw4_mem, hw4_mfr⟩ := hw4_post
  have hw4_0 : w4.regs 0 = inBase := by
    rw [hw4_fr 0 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_0]
  have hw4_1 : w4.regs 1 = n := by
    rw [hw4_fr 1 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_1]
  have hw4_3 : w4.regs 3 = cardAddr := by
    rw [hw4_fr 3 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_3]
  have hw4_4 : w4.regs 4 = cnt + 1 := by
    rw [hw4_fr 4 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_4]
  have hw4_5 : w4.regs 5 = u := by
    rw [hw4_fr 5 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_5]
  have hw4_6 : w4.regs 6 = v := by
    rw [hw4_fr 6 (offsetMap_ne (by omega) (by decide)), hw3']; wram_simp [hw2_6]
  have hw4_10' : w4.regs 10 = cur0 + 4 + (n - u) + v := by simpa [edConnRangeMap] using hw4_10
  have hw4_mfr' : ∀ a, ¬(cur0 + 4 + (n - u) ≤ a ∧ a < cur0 + 4 + (n - u) + v) →
      w4.mem a = w3.mem a := fun a ha ↦ by simpa [Data.comap_mem] using hw4_mfr a ha
  refine WP.of_execWithin hw4_exec ?_
  wram_exec [hw4_0, hw4_1, hw4_3, hw4_4, hw4_5, hw4_6, hw4_10']
  refine ⟨by wram_simp [hw4_0], by wram_simp [hw4_1], by wram_simp; omega,
    by wram_simp [hw4_3], by wram_simp [hw4_4], by wram_simp [hw4_5], by wram_simp [hw4_6], ?_, ?_⟩
  · have hstr_eq : ((n - u) + v + 3) :: edConnStr n ⟨u, hult⟩ ⟨v, hvlt⟩ =
        [n - u + v + 3] ++ List.range' (u + 1) (n - u) ++ [n + 1, n + 2, n + 1] ++
          List.range' 1 v := by
      simp [edConnStr_eq, cliqueM_drop_eq_range', cliqueM_take_eq_range' (Nat.le_of_lt hvlt),
        List.append_assoc]
    rw [hstr_eq, memHolds_append_iff]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [memHolds_append_iff]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [memHolds_append_iff]
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have ht0 : t = 0 := by simp at ht; omega
          subst ht0; simp only [Data.set_mem, Nat.add_zero]
          rw [hw4_mfr' _ (by omega), hw3_mem, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            hw2_mfr' _ (by omega), hw1_mem, Function.update_self]; rfl
        · simp only [List.length_range'] at ht
          simp only [Data.set_mem]
          have heq : cur0 + [n - u + v + 3].length + t = cur0 + 1 + t := by simp
          rw [heq, hw4_mfr' _ (by omega), hw3_mem, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have h := hw2_mem t (by simpa using ht)
          simp only [Data.comap_mem] at h; exact h
      · simp only [List.length_cons, List.length_nil] at ht
        simp only [Data.set_mem]
        have hlen1 : ([n - u + v + 3] ++ List.range' (u + 1) (n - u)).length = 1 + (n - u) := by
          simp; omega
        rw [hlen1]
        have heq : cur0 + (1 + (n - u)) + t = cur0 + 1 + (n - u) + t := by omega
        rw [heq, hw4_mfr' _ (by omega), hw3_mem]
        match t, ht with
        | 0, _ =>
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            add_zero, Function.update_self]; rfl
        | 1, _ =>
          rw [Function.update_of_ne (by omega), Function.update_self]; rfl
        | 2, _ =>
          rw [Function.update_self]; rfl
    · simp only [List.length_range'] at ht
      simp only [Data.set_mem]
      have hlen2 : ([n - u + v + 3] ++ List.range' (u + 1) (n - u) ++
          [n + 1, n + 2, n + 1]).length = 4 + (n - u) := by simp; omega
      rw [hlen2]
      have heq : cur0 + (4 + (n - u)) + t = cur0 + 4 + (n - u) + t := by omega
      rw [heq]
      have h := hw4_mem t (by simpa using ht)
      simp only [Data.comap_mem] at h; exact h
  · intro a ha
    simp only [Data.set_mem]
    rw [hw4_mfr' a (by omega), hw3_mem, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hw2_mfr' a (by omega), hw1_mem, Function.update_of_ne (by omega)]

/-- `writeEDConnSegCode`: writes `encEDSegmentNat (edConnSeg G.toSimpleGraph hE)` at `r2`,
advancing `r2` by `(encEDSegmentNat ...).length` (16 regs).
- `r0 = inBase`, `r1 = n`, `r2 = cur`, `r3 = cardAddr`, `r4 = cardCount`, `r5 = u`, `r6 = w`,
  `r7 = tmp1`, `r8 = tmp2`, `r9 = tmp3`, `r10..r15 = writeIncRangeCode bank`. -/
def writeEDConnSegCode : Code .standard 16 :=
  .seq (.op (.copy 3 2))
  (.seq (.op (.const 4 0))
  (.seq (.op (.store 2 4))
  (.seq (.op (.const 7 1))
  (.seq (.op (.bin .add 2 2 7))
  (.seq (.op (.const 5 0))
  (.seq (.loop (.lt 5 1)
    (.seq (.op (.const 6 0))
    (.seq (.loop (.lt 6 1)
      (.seq (.op (.bin .mul 8 5 1))
      (.seq (.op (.bin .add 8 8 6))
      (.seq (.op (.bin .add 8 8 0))
      (.seq (.op (.const 7 1))
      (.seq (.op (.bin .add 8 8 7))
      (.seq (.op (.load 8 8))
      (.seq (.branch (.eq 8 7) edConnEmitBody (.op (.copy 4 4)))
      (.seq (.op (.const 7 1))
            (.op (.bin .add 6 6 7)))))))))))
    (.seq (.op (.const 7 1))
          (.op (.bin .add 5 5 7))))))
  (.op (.store 3 4))))))))

theorem writeEDConnSegCode_isRandFree : writeEDConnSegCode.IsRandFree := by
  simp [writeEDConnSegCode, edConnEmitBody, Code.IsRandFree, code_isRandFree_rename,
    writeIncRangeCode_isRandFree]

theorem writeEDConnSegCode_noWidth : ¬writeEDConnSegCode.ReadsWidth := by
  simp [writeEDConnSegCode, edConnEmitBody, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    code_readsWidth_rename, writeIncRangeCode_noWidth]

theorem writeEDConnSegCode_exec (G : GraphInput) {w inBase cur : ℕ}
    (hE : ∃ u v : Fin G.dim, G.toSimpleGraph.Adj u v)
    {x : Data 16}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = G.dim) (hr2 : x.regs 2 = cur)
    (hG : MemHolds x.mem inBase G.enc)
    (hdisj : MemDisjoint inBase G.enc.length cur
      (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length)
    (hfit : Fits w (max (inBase + G.enc.length)
      (cur + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length) + 2 * G.dim + 6)) :
    ∃ y, ExecWithin w writeEDConnSegCode x y (G.dim * (G.dim * (14 * G.dim + 56) + 8) + 12) ∧
      y.regs 0 = inBase ∧ y.regs 1 = G.dim ∧
      y.regs 2 = cur + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length ∧
      MemHolds y.mem cur (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length) →
        y.mem a = x.mem a) := by
  set H := G.toSimpleGraph
  set seg := edConnSeg H hE
  have hsort : seg.strings.sort natListRel =
      ((List.finRange G.dim).flatMap fun a ↦
        (List.finRange G.dim).filterMap fun b ↦
          if H.Adj a b then some (edConnStr G.dim a b) else none) :=
    sort_edConnSeg H hE
  have hflat_end : adjFlatPrefix H.Adj (edConnStr G.dim) G.dim 0 =
      (seg.strings.sort natListRel).flatMap fun s ↦ s.length :: s := by
    rw [hsort]; exact adjFlatPrefix_end H.Adj (edConnStr G.dim)
  have hcnt_end : adjCountPrefix H.Adj G.dim 0 = seg.strings.card := by
    rw [adjCountPrefix_end H.Adj (edConnStr G.dim), ← hsort, Finset.length_sort]
  have hseg_len : (encEDSegmentNat seg).length =
      1 + (adjFlatPrefix H.Adj (edConnStr G.dim) G.dim 0).length := by
    simp [encEDSegmentNat_eq, hflat_end]; omega
  have hfit_in : Fits w (inBase + G.enc.length + 2 * G.dim + 6) :=
    hfit.of_le (by
      have := le_max_left (inBase + G.enc.length) (cur + (encEDSegmentNat seg).length)
      omega)
  have hfit_cur : Fits w (cur + (encEDSegmentNat seg).length + 2 * G.dim + 6) :=
    hfit.of_le (by
      have := le_max_right (inBase + G.enc.length) (cur + (encEDSegmentNat seg).length)
      omega)
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit_cur.of_le (by omega)
  have hfit2 : Fits w 2 := hfit_cur.of_le (by omega)
  have hfit3 : Fits w 3 := hfit_cur.of_le (by omega)
  have hfit_n1 : Fits w (G.dim + 1) := hfit_cur.of_le (by omega)
  have hfit_n2 : Fits w (G.dim + 2) := hfit_cur.of_le (by omega)
  have hfit_c1 : Fits w (cur + 1) := hfit_cur.of_le (by omega)
  apply WP.exists_execWithin
  unfold writeEDConnSegCode
  wram_exec [hr0, hr1, hr2]
  apply wp_loop_count (N := G.dim) (T := G.dim * (14 * G.dim + 56) + 6)
    (fun u z ↦ z.regs 0 = inBase ∧ z.regs 1 = G.dim ∧
      z.regs 2 = cur + 1 + (adjFlatPrefix H.Adj (edConnStr G.dim) u 0).length ∧
      z.regs 3 = cur ∧ z.regs 4 = adjCountPrefix H.Adj u 0 ∧
      MemHolds z.mem cur (0 :: adjFlatPrefix H.Adj (edConnStr G.dim) u 0) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + 1 + (adjFlatPrefix H.Adj (edConnStr G.dim) u 0).length) →
        z.mem a = x.mem a))
  · exact fun z hz ↦ hz.2.1
  · intro z hz hult
    obtain ⟨hz0, hz1, hz2, hz3, hz4, hzmem, hzfr⟩ := hz
    set u := z.regs 5
    have hfu1 : Fits w (u + 1) := hfit_cur.of_le (by omega)
    wram_exec [hz0, hz1, hz2, hz3, hz4]
    apply wp_loop_count (N := G.dim) (T := 14 * G.dim + 54)
      (fun v z' ↦ z'.regs 0 = inBase ∧ z'.regs 1 = G.dim ∧
        z'.regs 2 = cur + 1 + (adjFlatPrefix H.Adj (edConnStr G.dim) u v).length ∧
        z'.regs 3 = cur ∧ z'.regs 4 = adjCountPrefix H.Adj u v ∧ z'.regs 5 = u ∧
        MemHolds z'.mem cur (0 :: adjFlatPrefix H.Adj (edConnStr G.dim) u v) ∧
        (∀ a, ¬(cur ≤ a ∧ a < cur + 1 + (adjFlatPrefix H.Adj (edConnStr G.dim) u v).length) →
          z'.mem a = x.mem a))
    · exact fun z' hz' ↦ hz'.2.1
    · intro z' hz' hvlt
      obtain ⟨hz'0, hz'1, hz'2, hz'3, hz'4, hz'5, hz'mem, hz'fr⟩ := hz'
      set v := z'.regs 6
      set pref := adjFlatPrefix H.Adj (edConnStr G.dim) u v
      have hpref_le : pref.length ≤ (adjFlatPrefix H.Adj (edConnStr G.dim) G.dim 0).length :=
        adjFlatPrefix_length_le H.Adj (edConnStr G.dim) (Nat.le_of_lt hult) (Nat.le_of_lt hvlt)
      have haddr_lt : 1 + u * G.dim + v < G.enc.length := by
        rw [GraphInput.enc_length]
        have h1 : (u + 1) * G.dim ≤ G.dim * G.dim := Nat.mul_le_mul_right _ hult
        have h2 : (u + 1) * G.dim = u * G.dim + G.dim := by ring
        omega
      have hGval : z'.mem (u * G.dim + v + inBase + 1) = (G.adj ⟨u, hult⟩ ⟨v, hvlt⟩).toNat := by
        have heq : u * G.dim + v + inBase + 1 = inBase + (1 + u * G.dim + v) := by omega
        rw [heq, hz'fr _ (by
          have := hdisj.not_mem_right (a := inBase + (1 + u * G.dim + v))
            ⟨Nat.le_add_right _ _, by omega⟩
          omega), hG _ haddr_lt]
        exact GraphInput.enc_getElem_entry G ⟨u, hult⟩ ⟨v, hvlt⟩
      have hcard_le_len : seg.strings.card ≤ (encEDSegmentNat seg).length := by
        rw [hseg_len, hflat_end, ← Finset.length_sort (s := seg.strings) natListRel]
        have h1 : ∀ ls : List (List ℕ),
            ls.length ≤ (ls.flatMap fun s ↦ s.length :: s).length := by
          intro ls; induction ls with | nil => simp | cons _ _ ih => simp; omega
        have := h1 (seg.strings.sort natListRel); omega
      have hcnt_cur_le : adjCountPrefix H.Adj u v ≤ seg.strings.card := by
        rw [← hcnt_end]
        exact adjCountPrefix_le H.Adj (Nat.le_of_lt hult) (Nat.le_of_lt hvlt)
      have hfmul : Fits w (u * G.dim) := hfit_in.of_le (by omega)
      have hfa1 : Fits w (u * G.dim + v) := hfit_in.of_le (by omega)
      have hfa2 : Fits w (u * G.dim + v + inBase) := hfit_in.of_le (by omega)
      have hfa3 : Fits w (u * G.dim + v + inBase + 1) := hfit_in.of_le (by omega)
      have hzv6 : z'.regs 6 = v := rfl
      wram_exec [hz'0, hz'1, hz'2, hz'3, hz'4, hz'5, hzv6, hGval]
      · -- `G.adj u v = true`: call `edConnEmitBody_exec`
        have hadj : H.Adj ⟨u, hult⟩ ⟨v, hvlt⟩ := by
          change G.adj ⟨u, hult⟩ ⟨v, hvlt⟩ = true
          cases hv : G.adj ⟨u, hult⟩ ⟨v, hvlt⟩ with
          | false => simp [hv] at hc
          | true => rfl
        have hstr_len : (edConnStr G.dim ⟨u, hult⟩ ⟨v, hvlt⟩).length = (G.dim - u) + v + 3 := by
          simp [edConnStr_eq, Nat.le_of_lt hvlt]; omega
        have hstep_f : adjFlatPrefix H.Adj (edConnStr G.dim) u (v + 1) =
            pref ++ (((G.dim - u) + v + 3) :: edConnStr G.dim ⟨u, hult⟩ ⟨v, hvlt⟩) := by
          rw [adjFlatPrefix_step H.Adj (edConnStr G.dim) hult hvlt]
          simp [pref, hadj, hstr_len]
        have hstep_c : adjCountPrefix H.Adj u (v + 1) = adjCountPrefix H.Adj u v + 1 := by
          rw [adjCountPrefix_step H.Adj hult hvlt]; simp [hadj]
        have hstep_len : (adjFlatPrefix H.Adj (edConnStr G.dim) u (v + 1)).length =
            pref.length + ((G.dim - u) + v + 4) := by
          rw [hstep_f]; simp [hstr_len]
        have hnext_le : pref.length + ((G.dim - u) + v + 4) ≤
            (adjFlatPrefix H.Adj (edConnStr G.dim) G.dim 0).length := by
          rw [← hstep_len]
          exact adjFlatPrefix_length_le H.Adj (edConnStr G.dim) (Nat.le_of_lt hult) hvlt
        apply WP.name; intro b0 hb0
        have hb0_mem : b0.mem = z'.mem := by rw [hb0]; simp [Data.set_mem]
        obtain ⟨b1, hb1_exec, hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, hb1_6, hb1_mem, hb1_fr⟩ :=
          edConnEmitBody_exec hult hvlt (w := w) (inBase := inBase)
            (cur0 := cur + 1 + pref.length) (cardAddr := cur)
            (cnt := adjCountPrefix H.Adj u v) (x := b0)
            (by rw [hb0]; wram_simp [hz'0]) (by rw [hb0]; wram_simp [hz'1])
            (by rw [hb0]; wram_simp [hz'2]) (by rw [hb0]; wram_simp [hz'3])
            (by rw [hb0]; wram_simp [hz'4]) (by rw [hb0]; wram_simp [hz'5])
            (by rw [hb0]; wram_simp [hzv6]) (by rw [hb0]; wram_simp)
            (hfit_cur.of_le (by
              have := le_max_left (cur + 1 + pref.length + ((G.dim - u) + v + 5))
                (max (adjCountPrefix H.Adj u v + 1) (2 * G.dim + 3))
              have := le_max_right (cur + 1 + pref.length + ((G.dim - u) + v + 5))
                (max (adjCountPrefix H.Adj u v + 1) (2 * G.dim + 3))
              have := le_max_left (adjCountPrefix H.Adj u v + 1) (2 * G.dim + 3)
              have := le_max_right (adjCountPrefix H.Adj u v + 1) (2 * G.dim + 3)
              omega))
        refine WP.of_execWithin hb1_exec ?_
        wram_exec [hb1_0, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, hb1_6]
        refine ⟨⟨by wram_simp [hb1_0], by wram_simp [hb1_1],
          by wram_simp [hb1_2, hstep_len]; omega, by wram_simp [hb1_3],
          by wram_simp [hb1_4, hstep_c], by wram_simp [hb1_5], ?_, ?_⟩, by wram_simp [hb1_6]⟩
        · have hcons : 0 :: adjFlatPrefix H.Adj (edConnStr G.dim) u (v + 1) =
              (0 :: pref) ++ (((G.dim - u) + v + 3) :: edConnStr G.dim ⟨u, hult⟩ ⟨v, hvlt⟩) := by
            rw [hstep_f]; rfl
          rw [hcons, memHolds_append_iff]
          refine ⟨hz'mem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
          · simp only [Data.set_mem, List.length_cons] at ha2 ⊢
            rw [hb1_fr a (by omega), hb0_mem]
          · simp only [Data.set_mem, List.length_cons]
            have heq : cur + (pref.length + 1) = cur + 1 + pref.length := by omega
            rw [heq]; exact hb1_mem
        · intro a ha
          rw [hstep_len] at ha
          simp only [Data.set_mem]
          rw [hb1_fr a (by omega), hb0_mem]
          exact hz'fr a (by omega)
      · -- `G.adj u v = false`: no-op
        have hnadj : ¬H.Adj ⟨u, hult⟩ ⟨v, hvlt⟩ := by
          intro hadj; change G.adj ⟨u, hult⟩ ⟨v, hvlt⟩ = true at hadj
          simp [hadj] at hc
        have hstep_f : adjFlatPrefix H.Adj (edConnStr G.dim) u (v + 1) = pref := by
          rw [adjFlatPrefix_step H.Adj (edConnStr G.dim) hult hvlt]; simp [pref, hnadj]
        have hstep_c : adjCountPrefix H.Adj u (v + 1) = adjCountPrefix H.Adj u v := by
          rw [adjCountPrefix_step H.Adj hult hvlt]; simp [hnadj]
        exact ⟨⟨by wram_simp [hz'0], by wram_simp [hz'1], by wram_simp [hz'2, hstep_f],
          by wram_simp [hz'3], by wram_simp [hz'4, hstep_c], by wram_simp [hz'5],
          by simpa [Data.set_mem, hstep_f] using hz'mem,
          by simpa [Data.set_mem, hstep_f] using hz'fr⟩, by wram_simp [hzv6]⟩
    · wram_simp; exact Nat.zero_le _
    · exact ⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2], by wram_simp [hz3],
        by wram_simp [hz4], by wram_simp; rfl, hzmem, hzfr⟩
    · intro z2 ⟨hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz2_5, hz2_mem, hz2_fr⟩ _
      have hrf : adjFlatPrefix H.Adj (edConnStr G.dim) u G.dim =
          adjFlatPrefix H.Adj (edConnStr G.dim) (u + 1) 0 :=
        adjFlatPrefix_roll H.Adj (edConnStr G.dim) hult
      have hrc : adjCountPrefix H.Adj u G.dim = adjCountPrefix H.Adj (u + 1) 0 :=
        adjCountPrefix_roll H.Adj hult
      wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz2_5]
      exact ⟨by wram_simp; rw [show 14 * G.dim + 54 + 2 = 14 * G.dim + 56 by omega]; omega,
        ⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2, hrf],
        by wram_simp [hz2_3], by wram_simp [hz2_4, hrc], by simpa [Data.set_mem, hrf] using hz2_mem,
        by simpa [Data.set_mem, hrf] using hz2_fr⟩, by wram_simp [hz2_5]⟩
  · wram_simp; exact Nat.zero_le _
  · refine ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp; simp [adjFlatPrefix_zero_zero],
      by wram_simp, by wram_simp; simp [adjCountPrefix_zero_zero], ?_, ?_⟩
    · intro t ht; have ht0 : t = 0 := by simp [adjFlatPrefix_zero_zero] at ht; omega
      subst ht0; simp [adjFlatPrefix_zero_zero, Data.set_mem, Data.write_mem]
    · intro a ha; simp [adjFlatPrefix_zero_zero] at ha
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
  · intro y ⟨hy0, hy1, hy2, hy3, hy4, hymem, hyfr⟩ _
    wram_exec [hy0, hy1, hy2, hy3, hy4]
    refine ⟨by
        wram_simp
        rw [show G.dim * (14 * G.dim + 56) + 6 + 2 = G.dim * (14 * G.dim + 56) + 8 by omega]
        omega,
      by wram_simp [hy0], by wram_simp [hy1],
      by wram_simp [hy2, hseg_len]; omega, ?_, ?_⟩
    · intro t ht
      simp only [Data.write_mem, encEDSegmentNat_eq, ← hflat_end, ← hcnt_end] at ht ⊢
      cases t with
      | zero => rw [Nat.add_zero, Function.update_self]; rfl
      | succ t' =>
        rw [Function.update_of_ne (by omega)]
        have h := hymem (t' + 1) (by simpa using ht)
        simpa using h
    · intro a ha
      rw [hseg_len] at ha
      simp only [Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hyfr a (by omega)

end Papers.arxiv_2607_08566

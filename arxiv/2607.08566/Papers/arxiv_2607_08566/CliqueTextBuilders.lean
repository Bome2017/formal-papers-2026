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

public import Papers.arxiv_2607_08566.CliqueEdgeSegBuilders
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Verified Word-RAM Text Builders for `T̃^k_G` and Grouped Neighborhood GD Strings

This module assembles the verified segment writers from `CliqueSegBuilders` and
`CliqueEdgeSegBuilders` into two complete `Cslib.WordRAM.Code .standard` text constructors:

* `writeEDCliqueTextCode k` (`2 ≤ k`): writes `encEDStringNat (edCliqueText G.toSimpleGraph k)`
  in `O(k * (n + 1)^3)` Word-RAM instructions (used in **Theorem 14**).
* `writeGDGroupTextCode k` (`3 ≤ k`): writes
  `encGDStringNat (gdConcatGroup n (vs.map fun v ↦ gdCliqueText (neighborSubgraph G v) (k - 1)))`
  for a contiguous slice `vs = ((List.finRange n).drop vStart).take vLen` in
  `O(vLen * k * (n + 1)^3)` Word-RAM instructions (used in **Theorem 11**).

## Main definitions

* `Papers.arxiv_2607_08566.writeEDCliqueTextCode`: ED clique text constructor (`T̃^k_G`).
* `Papers.arxiv_2607_08566.writeGDGroupTextCode`: grouped neighborhood GD text constructor.

## Main results

* `Papers.arxiv_2607_08566.writeEDCliqueTextCode_exec`,
  `Papers.arxiv_2607_08566.writeGDGroupTextCode_exec`: exact encoding correctness, memory
  framing, and polynomial instruction bounds.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-! ### 1. Replicated edge-segment loop helper -/

private theorem replicate_edgeSeg_flatMap_length (seg : EDSegment ℕ) (m : ℕ) :
    ((List.replicate m seg).flatMap encEDSegmentNat).length = m * (encEDSegmentNat seg).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatMap_cons, List.length_append, ih]
    ring

/-! ### 2. `writeEDCliqueTextCode` (`T̃^k_G`, Theorem 14) -/

private def edTxtHasEdgeMap : Fin 18 → Fin 30 := fun i ↦ ⟨i.val + 8, by omega⟩
private def edTxtVertSegMap : Fin 10 → Fin 30 := fun i ↦ ⟨i.val + 8, by omega⟩
private def edTxtEdgeSegMap : Fin 22 → Fin 30 := fun i ↦ ⟨i.val + 8, by omega⟩
private def edTxtConnSegMap : Fin 16 → Fin 30 := fun i ↦ ⟨i.val + 8, by omega⟩

private theorem edTxtHasEdgeMap_inj : Function.Injective edTxtHasEdgeMap := fun _ _ h ↦
  Fin.ext (by simpa [edTxtHasEdgeMap] using congrArg Fin.val h)

private theorem edTxtVertSegMap_inj : Function.Injective edTxtVertSegMap := fun _ _ h ↦
  Fin.ext (by simpa [edTxtVertSegMap] using congrArg Fin.val h)

private theorem edTxtEdgeSegMap_inj : Function.Injective edTxtEdgeSegMap := fun _ _ h ↦
  Fin.ext (by simpa [edTxtEdgeSegMap] using congrArg Fin.val h)

private theorem edTxtConnSegMap_inj : Function.Injective edTxtConnSegMap := fun _ _ h ↦
  Fin.ext (by simpa [edTxtConnSegMap] using congrArg Fin.val h)

/-- Positive-branch writer inside `writeEDCliqueTextCode`: writes `2 * k - 1`, `edStartSeg`,
`(k - 2)` copies of `gdEdgeSeg`, `edConnSeg`, `(k - 2)` copies of `gdEdgeSeg`, `edEndSeg`, and sets
`r2 = outLen`. -/
private def edCliqueTextPosBody (k : ℕ) : Code .standard 30 :=
  .seq (.op (.copy 4 1))
  (.seq (.op (.const 7 (2 * k - 1)))
  (.seq (.op (.store 4 7))
  (.seq (.op (.const 7 1))
  (.seq (.op (.bin .add 4 4 7))
  (.seq (.op (.copy 8 3))
  (.seq (.op (.copy 9 4))
  (.seq (writeEDStartSegCode.rename edTxtVertSegMap)
  (.seq (.op (.copy 4 9))
  (.seq (.op (.const 5 0))
  (.seq (.op (.const 6 (k - 2)))
  (.seq (.loop (.lt 5 6)
    (.seq (.op (.copy 8 0))
    (.seq (.op (.copy 9 3))
    (.seq (.op (.const 10 0))
    (.seq (.op (.const 11 0))
    (.seq (.op (.copy 12 4))
    (.seq (writeGDEdgeSegCode.rename edTxtEdgeSegMap)
    (.seq (.op (.copy 4 12))
    (.seq (.op (.const 7 1))
          (.op (.bin .add 5 5 7)))))))))))
  (.seq (.op (.copy 8 0))
  (.seq (.op (.copy 9 3))
  (.seq (.op (.copy 10 4))
  (.seq (writeEDConnSegCode.rename edTxtConnSegMap)
  (.seq (.op (.copy 4 10))
  (.seq (.op (.const 5 0))
  (.seq (.loop (.lt 5 6)
    (.seq (.op (.copy 8 0))
    (.seq (.op (.copy 9 3))
    (.seq (.op (.const 10 0))
    (.seq (.op (.const 11 0))
    (.seq (.op (.copy 12 4))
    (.seq (writeGDEdgeSegCode.rename edTxtEdgeSegMap)
    (.seq (.op (.copy 4 12))
    (.seq (.op (.const 7 1))
          (.op (.bin .add 5 5 7)))))))))))
  (.seq (.op (.copy 8 3))
  (.seq (.op (.copy 9 4))
  (.seq (writeEDEndSegCode.rename edTxtVertSegMap)
  (.seq (.op (.copy 4 9))
        (.op (.bin .sub 2 4 1))))))))))))))))))))))))

/-- `writeEDCliqueTextCode k` (`2 ≤ k`): writes `encEDStringNat (edCliqueText G.toSimpleGraph k)`
at `r1`, returning `r2 = outLen` (30 regs).
- `r0 = inBase`, `r1 = dstBase`, `r2 = outLen`, `r3 = n`, `r4 = cur`, `r5 = repIdx`,
  `r6 = k - 2`, `r7 = tmp`, `r8..r29 = callee bank`. -/
def writeEDCliqueTextCode (k : ℕ) : Code .standard 30 :=
  .seq (.op (.load 3 0))
  (.seq (.op (.copy 8 0))
  (.seq (.op (.copy 9 3))
  (.seq (.op (.const 10 0))
  (.seq (.op (.const 11 0))
  (.seq (hasEdgeCode.rename edTxtHasEdgeMap)
  (.seq (.op (.const 7 1))
  (.branch (.eq 12 7)
    (edCliqueTextPosBody k)
    -- Degenerate (`n = 0 ∨ E(G) = ∅`): write `[1, 1, 1, 0]` and `r2 = 4`
    (.seq (.op (.copy 4 1))
    (.seq (.op (.const 7 1))
    (.seq (.op (.store 4 7))
    (.seq (.op (.bin .add 4 4 7))
    (.seq (.op (.store 4 7))
    (.seq (.op (.bin .add 4 4 7))
    (.seq (.op (.store 4 7))
    (.seq (.op (.bin .add 4 4 7))
    (.seq (.op (.const 7 0))
    (.seq (.op (.store 4 7))
          (.op (.const 2 4)))))))))))))))))))

theorem writeEDCliqueTextCode_isRandFree (k : ℕ) : (writeEDCliqueTextCode k).IsRandFree := by
  simp [writeEDCliqueTextCode, edCliqueTextPosBody, Code.IsRandFree, code_isRandFree_rename,
    hasEdgeCode_isRandFree, writeEDStartSegCode_isRandFree, writeGDEdgeSegCode_isRandFree,
    writeEDConnSegCode_isRandFree, writeEDEndSegCode_isRandFree]

theorem writeEDCliqueTextCode_noWidth (k : ℕ) : ¬(writeEDCliqueTextCode k).ReadsWidth := by
  simp [writeEDCliqueTextCode, edCliqueTextPosBody, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    code_readsWidth_rename, hasEdgeCode_noWidth, writeEDStartSegCode_noWidth,
    writeGDEdgeSegCode_noWidth, writeEDConnSegCode_noWidth, writeEDEndSegCode_noWidth]

/-- Helper loop lemma: runs the `(k - 2)`-copy `writeGDEdgeSegCode` loop inside
`writeEDCliqueTextCode`. -/
private theorem edTxtEdgeLoop_exec (G : GraphInput) {w inBase dstBase startOff m : ℕ}
    (hE : ∃ u v : Fin G.dim, G.toSimpleGraph.Adj u v)
    (pref : List ℕ) (hlen_pref : pref.length = startOff)
    (totalLen : ℕ)
    (hle_tot : startOff + m * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length ≤
      totalLen)
    {x : Data 30} {m₀ : ℕ → ℕ}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = dstBase) (hr3 : x.regs 3 = G.dim)
    (hr4 : x.regs 4 = dstBase + startOff) (hr5 : x.regs 5 = 0) (hr6 : x.regs 6 = m)
    (hG : MemHolds m₀ inBase G.enc)
    (hdisj : MemDisjoint inBase G.enc.length dstBase totalLen)
    (hmem : MemHolds x.mem dstBase pref)
    (hfr : ∀ a, ¬(dstBase ≤ a ∧ a < dstBase + startOff) → x.mem a = m₀ a)
    (hfit : Fits w (max (inBase + G.enc.length) (dstBase + totalLen) + 2 * G.dim + m + 8)) :
    ∃ y, ExecWithin w
      (.loop (.lt 5 6)
        (.seq (.op (.copy 8 0))
        (.seq (.op (.copy 9 3))
        (.seq (.op (.const 10 0))
        (.seq (.op (.const 11 0))
        (.seq (.op (.copy 12 4))
        (.seq (writeGDEdgeSegCode.rename edTxtEdgeSegMap)
        (.seq (.op (.copy 4 12))
        (.seq (.op (.const 7 1))
              (.op (.bin .add 5 5 7)))))))))))
      x y (m * (G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26) + 2) ∧
      y.regs 0 = inBase ∧ y.regs 1 = dstBase ∧ y.regs 3 = G.dim ∧ y.regs 6 = m ∧
      y.regs 4 = dstBase + startOff +
        m * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length ∧
      MemHolds y.mem dstBase
        (pref ++ (List.replicate m (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).flatMap
          encEDSegmentNat) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + startOff +
          m * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length) →
        y.mem a = m₀ a) := by
  set seg := (gdEdgeSeg G.toSimpleGraph hE).toEDSegment
  set sLen := (encEDSegmentNat seg).length
  have hE' : ∃ u v : Fin G.dim, (selectedGraph G 0 0).Adj u v := by
    simpa [selectedGraph_zero] using hE
  have hseg_eq : (gdEdgeSeg (selectedGraph G 0 0) hE').toEDSegment = seg := by
    simp [seg, selectedGraph_zero]
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  apply WP.exists_execWithin
  apply wp_loop_count (N := m) (T := G.dim * (G.dim * (14 * G.dim + 74) + 8) + 24)
    (fun r z ↦ z.regs 0 = inBase ∧ z.regs 1 = dstBase ∧ z.regs 3 = G.dim ∧ z.regs 6 = m ∧
      z.regs 4 = dstBase + startOff + r * sLen ∧
      MemHolds z.mem dstBase (pref ++ (List.replicate r seg).flatMap encEDSegmentNat) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + startOff + r * sLen) → z.mem a = m₀ a))
  · exact fun z hz ↦ hz.2.2.2.1
  · intro z hz hrlt
    obtain ⟨hz0, hz1, hz3, hz6, hz4, hzmem, hzfr⟩ := hz
    set r := z.regs 5
    have hrm1_le : (r + 1) * sLen ≤ m * sLen := Nat.mul_le_mul_right sLen hrlt
    have hrm1_eq : (r + 1) * sLen = r * sLen + sLen := by ring
    have hzG : MemHolds z.mem inBase G.enc :=
      hG.of_eq_on fun a ha1 ha2 ↦ hzfr a (by
        have hnot := hdisj.not_mem_right ⟨ha1, ha2⟩; omega)
    have hdisj_seg : MemDisjoint inBase G.enc.length (dstBase + startOff + r * sLen)
        (encEDSegmentNat (gdEdgeSeg (selectedGraph G 0 0) hE').toEDSegment).length := by
      rw [hseg_eq]
      rcases hdisj with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hfit_seg : Fits w (max (inBase + G.enc.length)
        (dstBase + startOff + r * sLen +
          (encEDSegmentNat (gdEdgeSeg (selectedGraph G 0 0) hE').toEDSegment).length) +
        G.dim + 6) := by
      rw [hseg_eq]
      have h1 := le_max_left (inBase + G.enc.length) (dstBase + totalLen)
      have h2 := le_max_right (inBase + G.enc.length) (dstBase + totalLen)
      have h3 : max (inBase + G.enc.length) (dstBase + startOff + r * sLen + sLen) ≤
          max (inBase + G.enc.length) (dstBase + totalLen) :=
        max_le (by omega) (by omega)
      exact hfit.of_le (by omega)
    wram_exec [hz0, hz1, hz3, hz4, hz6]
    apply WP.name; intro z1 hz1'
    obtain ⟨z2, hz2_exec, hz2_post, hz2_fr⟩ :=
      ExecWithin.rename_post edTxtEdgeSegMap_inj
        (writeGDEdgeSegCode_exec G (Or.inl rfl) hE' (w := w) (inBase := inBase)
          (cur := dstBase + startOff + r * sLen) (x := z1.comap edTxtEdgeSegMap)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by simpa [Data.comap_mem, hz1'] using hzG)
          hdisj_seg hfit_seg)
    obtain ⟨_, _, _, _, hz2_12, hz2_mem, hz2_mfr⟩ := hz2_post
    have hz2_0 : z2.regs 0 = inBase := by
      rw [hz2_fr 0 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz0]
    have hz2_1 : z2.regs 1 = dstBase := by
      rw [hz2_fr 1 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz1]
    have hz2_3 : z2.regs 3 = G.dim := by
      rw [hz2_fr 3 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz3]
    have hz2_5 : z2.regs 5 = r := by
      rw [hz2_fr 5 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp; rfl
    have hz2_6 : z2.regs 6 = m := by
      rw [hz2_fr 6 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz6]
    have hz2_12' : z2.regs 12 = dstBase + startOff + r * sLen + sLen := by
      simpa [edTxtEdgeSegMap, hseg_eq, sLen] using hz2_12
    have hz2_mem' : MemHolds z2.mem (dstBase + startOff + r * sLen) (encEDSegmentNat seg) := by
      simpa [Data.comap_mem, hseg_eq] using hz2_mem
    have hz2_mfr' : ∀ a, ¬(dstBase + startOff + r * sLen ≤ a ∧
        a < dstBase + startOff + r * sLen + sLen) → z2.mem a = z.mem a := fun a ha ↦ by
      have hm1 : z1.mem = z.mem := by rw [hz1']; rfl
      simpa [Data.comap_mem, hseg_eq, sLen, hm1] using hz2_mfr a (by simpa [hseg_eq, sLen] using ha)
    have hfr1 : Fits w (r + 1) := hfit.of_le (by omega)
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_1, hz2_3, hz2_5, hz2_6, hz2_12']
    refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_3],
      by wram_simp [hz2_6], by wram_simp; omega, ?_, ?_⟩, by wram_simp [hz2_5]⟩
    · have hrep_next : (List.replicate (r + 1) seg).flatMap encEDSegmentNat =
          (List.replicate r seg).flatMap encEDSegmentNat ++ encEDSegmentNat seg := by
        rw [List.replicate_succ', List.flatMap_append, List.flatMap_singleton]
      rw [hrep_next, ← List.append_assoc, memHolds_append_iff]
      refine ⟨hzmem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
      · simp only [List.length_append, replicate_edgeSeg_flatMap_length, hlen_pref] at ha2
        simp only [Data.set_mem]
        exact hz2_mfr' a (by dsimp only [sLen] at *; omega)
      · simp only [List.length_append, replicate_edgeSeg_flatMap_length, hlen_pref,
          ← Nat.add_assoc]
        simpa [Data.set_mem] using hz2_mem'
    · intro a ha
      simp only [Data.set_mem]
      rw [hz2_mfr' a (by omega)]
      exact hzfr a (by omega)
  · rw [hr5]; exact Nat.zero_le _
  · exact ⟨hr0, hr1, hr3, hr6, by simpa [hr5] using hr4, by simpa [hr5] using hmem,
      by simpa [hr5] using hfr⟩
  · intro y ⟨hy0, hy1, hy3, hy6, hy4, hymem, hyfr⟩ _
    rw [hr5, Nat.sub_zero]
    exact ⟨by
        rw [show G.dim * (G.dim * (14 * G.dim + 74) + 8) + 24 + 2 =
          G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26 by omega],
      hy0, hy1, hy3, hy6, hy4, hymem, hyfr⟩

private theorem edCliqueTextPosBody_exec (G : GraphInput) {k w inBase dstBase : ℕ} (hk : 2 ≤ k)
    (hE : ∃ u v : Fin G.dim, G.toSimpleGraph.Adj u v) {x : Data 30}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = dstBase) (hr3 : x.regs 3 = G.dim)
    (hG : MemHolds x.mem inBase G.enc)
    (hdisj : MemDisjoint inBase G.enc.length dstBase
      (encEDStringNat (edCliqueText G.toSimpleGraph k)).length)
    (hfit : Fits w (max (inBase + G.enc.length)
      (dstBase + (encEDStringNat (edCliqueText G.toSimpleGraph k)).length) +
      2 * G.dim + 2 * k + 12)) :
    ∃ y, ExecWithin w (edCliqueTextPosBody k) x y
        (30 * (k + 1) * (G.dim + 1) ^ 3 + 75 * (k + 1) * (G.dim + 1) ^ 2 + 80 * (k + 1) + 40) ∧
      y.regs 2 = (encEDStringNat (edCliqueText G.toSimpleGraph k)).length ∧
      MemHolds y.mem dstBase (encEDStringNat (edCliqueText G.toSimpleGraph k)) ∧
      (∀ a, ¬(dstBase ≤ a ∧
          a < dstBase + (encEDStringNat (edCliqueText G.toSimpleGraph k)).length) →
        y.mem a = x.mem a) := by
  have hn : 0 < G.dim := by
    obtain ⟨u, _, _⟩ := hE; exact Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  set T := edCliqueText G.toSimpleGraph k
  set outLen := (encEDStringNat T).length
  have hT_eq : T = edCliqueTextCore G.toSimpleGraph k hn hE := by
    simp [T, edCliqueText_eq, hn, hE]
  have henc_T : encEDStringNat T =
      [2 * k - 1] ++ encEDSegmentNat (edStartSeg G.dim hn) ++
        (List.replicate (k - 2) (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).flatMap
          encEDSegmentNat ++
        encEDSegmentNat (edConnSeg G.toSimpleGraph hE) ++
        (List.replicate (k - 2) (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).flatMap
          encEDSegmentNat ++
        encEDSegmentNat (edEndSeg G.dim hn) := by
    rw [hT_eq]
    have hseg_len : (edCliqueTextCore G.toSimpleGraph k hn hE).segments.length = 2 * k - 1 := by
      simp [edCliqueTextCore_eq]; omega
    simp only [encEDStringNat_eq, hseg_len]
    simp [edCliqueTextCore_eq, List.flatMap_append, List.append_assoc]
  have hout_eq : outLen = 1 + (encEDSegmentNat (edStartSeg G.dim hn)).length +
      (k - 2) * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length +
      (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length +
      (k - 2) * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length +
      (encEDSegmentNat (edEndSeg G.dim hn)).length := by
    change (encEDStringNat T).length = _
    rw [henc_T]; simp; omega
  have hfit_dst : Fits w (dstBase + outLen + 2 * G.dim + 2 * k + 12) :=
    hfit.of_le (by have := le_max_right (inBase + G.enc.length) (dstBase + outLen); omega)
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit_dst.of_le (by omega)
  have hfit_2k1 : Fits w (2 * k - 1) := hfit_dst.of_le (by omega)
  have hfit_k2 : Fits w (k - 2) := hfit_dst.of_le (by omega)
  have hfit_d1 : Fits w (dstBase + 1) := hfit_dst.of_le (by omega)
  apply WP.exists_execWithin
  unfold edCliqueTextPosBody
  wram_exec [hr0, hr1, hr3]
  apply WP.name; intro a1 ha1
  have ha1_mem : a1.mem = Function.update x.mem dstBase (2 * k - 1) := by
    rw [ha1]; simp [Data.set_mem, Data.write_mem]
  -- 1. `edStartSeg`
  obtain ⟨a2, ha2_exec, ha2_post, ha2_fr⟩ :=
    ExecWithin.rename_post edTxtVertSegMap_inj
      (writeEDStartSegCode_exec hn (w := w) (cur := dstBase + 1) (x := a1.comap edTxtVertSegMap)
        (by rw [Data.comap_regs, ha1]; wram_simp)
        (by rw [Data.comap_regs, ha1]; wram_simp)
        (hfit_dst.of_le (by omega)))
  obtain ⟨_, ha2_9, ha2_mem, ha2_mfr⟩ := ha2_post
  have ha2_0 : a2.regs 0 = inBase := by
    rw [ha2_fr 0 (offsetMap_ne (by omega) (by decide)), ha1]; wram_simp [hr0]
  have ha2_1 : a2.regs 1 = dstBase := by
    rw [ha2_fr 1 (offsetMap_ne (by omega) (by decide)), ha1]; wram_simp [hr1]
  have ha2_3 : a2.regs 3 = G.dim := by
    rw [ha2_fr 3 (offsetMap_ne (by omega) (by decide)), ha1]; wram_simp [hr3]
  have ha2_9' : a2.regs 9 = dstBase + 1 + (encEDSegmentNat (edStartSeg G.dim hn)).length := by
    simpa [edTxtVertSegMap] using ha2_9
  have ha2_mfr' : ∀ a,
      ¬(dstBase + 1 ≤ a ∧ a < dstBase + 1 + (encEDSegmentNat (edStartSeg G.dim hn)).length) →
      a2.mem a = a1.mem a := fun a ha ↦ by simpa [Data.comap_mem] using ha2_mfr a ha
  have ha2_pref : MemHolds a2.mem dstBase
      ([2 * k - 1] ++ encEDSegmentNat (edStartSeg G.dim hn)) := by
    rw [memHolds_append_iff]
    refine ⟨fun t ht ↦ ?_, by simpa [Data.comap_mem] using ha2_mem⟩
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0; rw [Nat.add_zero, ha2_mfr' _ (by omega), ha1_mem, Function.update_self]; rfl
  have ha2_fr_all : ∀ a,
      ¬(dstBase ≤ a ∧ a < dstBase + (1 + (encEDSegmentNat (edStartSeg G.dim hn)).length)) →
      a2.mem a = x.mem a := fun a ha ↦ by
    rw [ha2_mfr' a (by omega), ha1_mem, Function.update_of_ne (by omega)]
  refine WP.of_execWithin ha2_exec ?_
  wram_exec [ha2_0, ha2_1, ha2_3, ha2_9']
  apply WP.name; intro a3 ha3
  -- 2. First `(k - 2)` copies of `gdEdgeSeg`
  obtain ⟨a4, ha4_exec, ha4_0, ha4_1, ha4_3, ha4_6, ha4_4, ha4_mem, ha4_fr⟩ :=
    edTxtEdgeLoop_exec G hE (startOff := 1 + (encEDSegmentNat (edStartSeg G.dim hn)).length)
      (m := k - 2) ([2 * k - 1] ++ encEDSegmentNat (edStartSeg G.dim hn)) (by simp; omega)
      outLen (by omega)
      (w := w) (x := a3) (m₀ := x.mem)
      (by rw [ha3]; wram_simp [ha2_0])
      (by rw [ha3]; wram_simp [ha2_1])
      (by rw [ha3]; wram_simp [ha2_3])
      (by rw [ha3]; wram_simp; omega)
      (by rw [ha3]; wram_simp)
      (by rw [ha3]; wram_simp)
      hG hdisj (by simpa [ha3] using ha2_pref)
      (by simpa [ha3] using ha2_fr_all) (hfit.of_le (by omega))
  refine WP.of_execWithin ha4_exec ?_
  wram_exec [ha4_0, ha4_1, ha4_3, ha4_4, ha4_6]
  apply WP.name; intro a5 ha5
  -- 3. `edConnSeg`
  set off3 := 1 + (encEDSegmentNat (edStartSeg G.dim hn)).length +
    (k - 2) * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length
  have ha5_G : MemHolds (a5.comap edTxtConnSegMap).mem inBase G.enc := by
    refine hG.of_eq_on fun a ha1' ha2' ↦ ?_
    have hm5 : (a5.comap edTxtConnSegMap).mem a = a4.mem a := by rw [Data.comap_mem, ha5]; rfl
    rw [hm5, ha4_fr a (by have := hdisj.not_mem_right ⟨ha1', ha2'⟩; omega)]
  have hdisj_conn : MemDisjoint inBase G.enc.length (dstBase + off3)
      (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length := by
    rcases hdisj with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hfit_conn : Fits w (max (inBase + G.enc.length)
      (dstBase + off3 + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length) +
      2 * G.dim + 6) := by
    have h1 := le_max_left (inBase + G.enc.length) (dstBase + outLen)
    have h2 := le_max_right (inBase + G.enc.length) (dstBase + outLen)
    have h3 : max (inBase + G.enc.length)
        (dstBase + off3 + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length) ≤
        max (inBase + G.enc.length) (dstBase + outLen) := max_le (by omega) (by omega)
    exact hfit.of_le (by omega)
  obtain ⟨a6, ha6_exec, ha6_post, ha6_fr⟩ :=
    ExecWithin.rename_post edTxtConnSegMap_inj
      (writeEDConnSegCode_exec G hE (w := w) (inBase := inBase) (cur := dstBase + off3)
        (x := a5.comap edTxtConnSegMap)
        (by rw [Data.comap_regs, ha5]; wram_simp)
        (by rw [Data.comap_regs, ha5]; wram_simp)
        (by rw [Data.comap_regs, ha5]; wram_simp; omega)
        ha5_G hdisj_conn hfit_conn)
  obtain ⟨_, _, ha6_10, ha6_mem, ha6_mfr⟩ := ha6_post
  have ha6_0 : a6.regs 0 = inBase := by
    rw [ha6_fr 0 (offsetMap_ne (by omega) (by decide)), ha5]; wram_simp [ha4_0]
  have ha6_1 : a6.regs 1 = dstBase := by
    rw [ha6_fr 1 (offsetMap_ne (by omega) (by decide)), ha5]; wram_simp [ha4_1]
  have ha6_3 : a6.regs 3 = G.dim := by
    rw [ha6_fr 3 (offsetMap_ne (by omega) (by decide)), ha5]; wram_simp [ha4_3]
  have ha6_6 : a6.regs 6 = k - 2 := by
    rw [ha6_fr 6 (offsetMap_ne (by omega) (by decide)), ha5]; wram_simp [ha4_6]
  have ha6_10' : a6.regs 10 =
      dstBase + off3 + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length := by
    simpa [edTxtConnSegMap] using ha6_10
  have ha6_mfr' : ∀ a,
      ¬(dstBase + off3 ≤ a ∧
        a < dstBase + off3 + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length) →
      a6.mem a = a4.mem a := fun a ha ↦ by
    have hm5 : a5.mem = a4.mem := by rw [ha5]; rfl
    simpa [Data.comap_mem, hm5] using ha6_mfr a ha
  have ha6_pref : MemHolds a6.mem dstBase
      (([2 * k - 1] ++ encEDSegmentNat (edStartSeg G.dim hn) ++
        (List.replicate (k - 2) (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).flatMap
          encEDSegmentNat) ++ encEDSegmentNat (edConnSeg G.toSimpleGraph hE)) := by
    rw [memHolds_append_iff]
    refine ⟨ha4_mem.of_eq_on fun a ha1' ha2' ↦ ha6_mfr' a (by
      simp only [List.length_append, List.length_singleton,
        replicate_edgeSeg_flatMap_length] at ha2'; omega), ?_⟩
    simp only [List.length_append, List.length_singleton, replicate_edgeSeg_flatMap_length]
    have heq : dstBase + (1 + (encEDSegmentNat (edStartSeg G.dim hn)).length +
        (k - 2) * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length) =
        dstBase + off3 := by omega
    rw [heq]; simpa [Data.comap_mem] using ha6_mem
  have ha6_fr_all : ∀ a,
      ¬(dstBase ≤ a ∧
        a < dstBase + (off3 + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length)) →
      a6.mem a = x.mem a := fun a ha ↦ by
    rw [ha6_mfr' a (by omega), ha4_fr a (by omega)]
  refine WP.of_execWithin ha6_exec ?_
  wram_exec [ha6_0, ha6_1, ha6_3, ha6_6, ha6_10']
  apply WP.name; intro a7 ha7
  -- 4. Second `(k - 2)` copies of `gdEdgeSeg`
  set off4 := off3 + (encEDSegmentNat (edConnSeg G.toSimpleGraph hE)).length
  obtain ⟨a8, ha8_exec, ha8_0, ha8_1, ha8_3, _, ha8_4, ha8_mem, ha8_fr⟩ :=
    edTxtEdgeLoop_exec G hE (startOff := off4) (m := k - 2)
      (([2 * k - 1] ++ encEDSegmentNat (edStartSeg G.dim hn) ++
        (List.replicate (k - 2) (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).flatMap
          encEDSegmentNat) ++ encEDSegmentNat (edConnSeg G.toSimpleGraph hE))
      (by simp [off4, off3]; omega) outLen (by omega)
      (w := w) (x := a7) (m₀ := x.mem)
      (by rw [ha7]; wram_simp [ha6_0])
      (by rw [ha7]; wram_simp [ha6_1])
      (by rw [ha7]; wram_simp [ha6_3])
      (by rw [ha7]; wram_simp; omega)
      (by rw [ha7]; wram_simp)
      (by rw [ha7]; wram_simp [ha6_6])
      hG hdisj (by simpa [ha7] using ha6_pref)
      (by simpa [ha7] using ha6_fr_all) (hfit.of_le (by omega))
  refine WP.of_execWithin ha8_exec ?_
  wram_exec [ha8_0, ha8_1, ha8_3, ha8_4]
  apply WP.name; intro a9 ha9
  -- 5. `edEndSeg`
  set off5 := off4 + (k - 2) * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length
  obtain ⟨a10, ha10_exec, ha10_post, ha10_fr⟩ :=
    ExecWithin.rename_post edTxtVertSegMap_inj
      (writeEDEndSegCode_exec hn (w := w) (cur := dstBase + off5)
        (x := a9.comap edTxtVertSegMap)
        (by rw [Data.comap_regs, ha9]; wram_simp)
        (by rw [Data.comap_regs, ha9]; wram_simp; omega)
        (hfit_dst.of_le (by omega)))
  obtain ⟨_, ha10_9, ha10_mem, ha10_mfr⟩ := ha10_post
  have ha10_1 : a10.regs 1 = dstBase := by
    rw [ha10_fr 1 (offsetMap_ne (by omega) (by decide)), ha9]; wram_simp [ha8_1]
  have ha10_9' : a10.regs 9 = dstBase + outLen := by
    have : dstBase + off5 + (encEDSegmentNat (edEndSeg G.dim hn)).length = dstBase + outLen := by
      omega
    simpa [edTxtVertSegMap, this] using ha10_9
  have ha10_mfr' : ∀ a, ¬(dstBase + off5 ≤ a ∧ a < dstBase + outLen) →
      a10.mem a = a8.mem a := fun a ha ↦ by
    have hm9 : a9.mem = a8.mem := by rw [ha9]; rfl
    simpa [Data.comap_mem, hm9] using ha10_mfr a (by omega)
  have hfit_sub : Fits w (dstBase + outLen - dstBase) := hfit_dst.of_le (by omega)
  refine WP.of_execWithin ha10_exec ?_
  wram_exec [ha10_1, ha10_9']
  refine ⟨?_, by wram_simp, ?_, ?_⟩
  · have hcube : (G.dim + 1) ^ 3 = G.dim ^ 3 + 3 * G.dim ^ 2 + 3 * G.dim + 1 := by ring
    have hsq : (G.dim + 1) ^ 2 = G.dim ^ 2 + 2 * G.dim + 1 := by ring
    have hk2_le : k - 2 ≤ k := by omega
    have htime : (G.dim * (7 * G.dim + 24) + 8) +
        ((k - 2) * (G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26) + 2) +
        (G.dim * (G.dim * (14 * G.dim + 56) + 8) + 12) +
        ((k - 2) * (G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26) + 2) +
        (G.dim * (7 * G.dim + 26) + 8) + 24 ≤
        30 * (k + 1) * (G.dim + 1) ^ 3 + 75 * (k + 1) * (G.dim + 1) ^ 2 + 80 * (k + 1) + 40 := by
      have h1 : G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26 ≤
          14 * (G.dim + 1) ^ 3 + 32 * (G.dim + 1) ^ 2 + 30 := by
        rw [hcube, hsq]; nlinarith only [Nat.zero_le G.dim, Nat.zero_le (G.dim ^ 2)]
      have h2 : (k - 2) * (G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26) ≤
          k * (14 * (G.dim + 1) ^ 3 + 32 * (G.dim + 1) ^ 2 + 30) :=
        Nat.mul_le_mul hk2_le h1
      have h3 : G.dim * (G.dim * (14 * G.dim + 56) + 8) + G.dim * (7 * G.dim + 24) +
          G.dim * (7 * G.dim + 26) ≤ 14 * (G.dim + 1) ^ 3 + 30 * (G.dim + 1) ^ 2 := by
        rw [hcube, hsq]; nlinarith only [Nat.zero_le G.dim, Nat.zero_le (G.dim ^ 2)]
      nlinarith only [h2, h3, Nat.zero_le ((G.dim + 1) ^ 3), Nat.zero_le ((G.dim + 1) ^ 2),
        Nat.zero_le k]
    omega
  · rw [henc_T, memHolds_append_iff]
    have hpre_len : ([2 * k - 1] ++ encEDSegmentNat (edStartSeg G.dim hn) ++
        (List.replicate (k - 2) (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).flatMap
          encEDSegmentNat ++
        encEDSegmentNat (edConnSeg G.toSimpleGraph hE) ++
        (List.replicate (k - 2) (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).flatMap
          encEDSegmentNat).length = off5 := by
      simp only [List.length_append, List.length_singleton, replicate_edgeSeg_flatMap_length,
        off5, off4, off3]
    refine ⟨ha8_mem.of_eq_on fun a ha1' ha2' ↦ ?_, ?_⟩
    · simp only [Data.set_mem]
      rw [hpre_len] at ha2'
      exact ha10_mfr' a (fun ⟨h1, _⟩ ↦ Nat.not_le_of_lt ha2' h1)
    · rw [hpre_len]; simpa [Data.set_mem, Data.comap_mem] using ha10_mem
  · intro a ha
    simp only [Data.set_mem]
    change ¬(dstBase ≤ a ∧ a < dstBase + outLen) at ha
    have hoff5_le : off5 ≤ outLen := by rw [hout_eq]; exact Nat.le_add_right _ _
    have h1 : ¬(dstBase + off5 ≤ a ∧ a < dstBase + outLen) :=
      fun ⟨hge, hlt⟩ ↦ ha ⟨Nat.le_trans (Nat.le_add_right _ _) hge, hlt⟩
    have h2 : ¬(dstBase ≤ a ∧ a < dstBase + off4 +
        (k - 2) * (encEDSegmentNat (gdEdgeSeg G.toSimpleGraph hE).toEDSegment).length) :=
      fun ⟨hle, hlt⟩ ↦ ha ⟨hle, Nat.lt_of_lt_of_le (by rwa [Nat.add_assoc] at hlt)
        (Nat.add_le_add_left hoff5_le dstBase)⟩
    rw [ha10_mfr' a h1]
    exact ha8_fr a h2

theorem writeEDCliqueTextCode_exec (G : GraphInput) {k w inBase dstBase : ℕ} (hk : 2 ≤ k)
    {x : Data 30}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = dstBase)
    (hG : MemHolds x.mem inBase G.enc)
    (hdisj : MemDisjoint inBase G.enc.length dstBase
      (encEDStringNat (edCliqueText G.toSimpleGraph k)).length)
    (hfit : Fits w (max (inBase + G.enc.length)
      (dstBase + (encEDStringNat (edCliqueText G.toSimpleGraph k)).length) +
      2 * G.dim + 2 * k + 12)) :
    ∃ y, ExecWithin w (writeEDCliqueTextCode k) x y
        (30 * (k + 1) * (G.dim + 1) ^ 3 + 100 * (k + 1) * (G.dim + 1) ^ 2 + 80 * (k + 1) + 60) ∧
      y.regs 2 = (encEDStringNat (edCliqueText G.toSimpleGraph k)).length ∧
      MemHolds y.mem dstBase (encEDStringNat (edCliqueText G.toSimpleGraph k)) ∧
      (∀ a, ¬(dstBase ≤ a ∧
          a < dstBase + (encEDStringNat (edCliqueText G.toSimpleGraph k)).length) →
        y.mem a = x.mem a) := by
  set T := edCliqueText G.toSimpleGraph k
  set outLen := (encEDStringNat T).length
  have hfit_in : Fits w (inBase + G.enc.length + 2 * G.dim + 2 * k + 12) :=
    hfit.of_le (by have := le_max_left (inBase + G.enc.length) (dstBase + outLen); omega)
  have hfit_dst : Fits w (dstBase + outLen + 2 * G.dim + 2 * k + 12) :=
    hfit.of_le (by have := le_max_right (inBase + G.enc.length) (dstBase + outLen); omega)
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit_dst.of_le (by omega)
  have hfit4 : Fits w 4 := hfit_dst.of_le (by omega)
  have hm0 : x.mem inBase = G.dim := by
    have h0 := hG 0 (by rw [GraphInput.enc_length]; omega)
    rw [Nat.add_zero, GraphInput.enc_getElem_zero] at h0; exact h0
  apply WP.exists_execWithin
  unfold writeEDCliqueTextCode
  wram_exec [hr0, hr1, hm0]
  apply WP.name; intro x1 hx1
  obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
    ExecWithin.rename_post edTxtHasEdgeMap_inj
      (hasEdgeCode_exec G (Or.inl rfl) (w := w) (inBase := inBase) (x := x1.comap edTxtHasEdgeMap)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1])
        (by simpa [Data.comap_mem, hx1] using hG)
        (hfit_in.of_le (by omega)))
  obtain ⟨_, hx2_iff, hx2_mem⟩ := hx2_post
  have hx2_0 : x2.regs 0 = inBase := by
    rw [hx2_fr 0 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr0]
  have hx2_1 : x2.regs 1 = dstBase := by
    rw [hx2_fr 1 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr1]
  have hx2_3 : x2.regs 3 = G.dim := by
    rw [hx2_fr 3 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp
  have hx2_12 : x2.regs 12 = 1 ↔ ∃ u v : Fin G.dim, G.toSimpleGraph.Adj u v := by
    simpa [edTxtHasEdgeMap, selectedGraph_zero] using hx2_iff
  have hx2_mem' : x2.mem = x.mem := by
    have hm1 : x1.mem = x.mem := by rw [hx1]; rfl
    have hm2 : x2.mem = x1.mem := by simpa [Data.comap_mem] using hx2_mem
    rw [hm2, hm1]
  refine WP.of_execWithin hx2_exec ?_
  wram_exec [hx2_0, hx2_1, hx2_3]
  · -- Non-degenerate: `∃ u v, G.toSimpleGraph.Adj u v`
    have hE : ∃ u v : Fin G.dim, G.toSimpleGraph.Adj u v := hx2_12.mp (by assumption)
    apply WP.name; intro b0 hb0
    have hb0_mem : b0.mem = x.mem := by rw [hb0]; simp [Data.set_mem, hx2_mem']
    obtain ⟨b1, hb1_exec, hb1_2, hb1_mem, hb1_fr⟩ :=
      edCliqueTextPosBody_exec G hk hE (w := w) (inBase := inBase) (dstBase := dstBase) (x := b0)
        (by rw [hb0]; wram_simp [hx2_0])
        (by rw [hb0]; wram_simp [hx2_1])
        (by rw [hb0]; wram_simp [hx2_3])
        (by simpa [hb0_mem] using hG) hdisj hfit
    refine WP.of_execWithin hb1_exec ?_
    refine ⟨?_, hb1_2, hb1_mem, fun a ha ↦ by rw [hb1_fr a ha, hb0_mem]⟩
    have hG2 : G.dim * (G.dim * 42 + 8) ≤ 50 * (G.dim + 1) ^ 2 := by
      nlinarith only [Nat.zero_le G.dim]
    have hbig : (G.dim * (G.dim * 42 + 8) + 6) +
        (30 * (k + 1) * (G.dim + 1) ^ 3 + 75 * (k + 1) * (G.dim + 1) ^ 2 + 80 * (k + 1) + 40) +
        14 ≤
        30 * (k + 1) * (G.dim + 1) ^ 3 + 100 * (k + 1) * (G.dim + 1) ^ 2 + 80 * (k + 1) + 60 := by
      have h1 : 50 * (G.dim + 1) ^ 2 ≤ 25 * (k + 1) * (G.dim + 1) ^ 2 := by
        have : 50 ≤ 25 * (k + 1) := by omega
        exact Nat.mul_le_mul_right _ this
      have hsum : 25 * (k + 1) * (G.dim + 1) ^ 2 + 75 * (k + 1) * (G.dim + 1) ^ 2 =
          100 * (k + 1) * (G.dim + 1) ^ 2 := by ring
      omega
    omega
  · -- Degenerate: `¬∃ u v, G.toSimpleGraph.Adj u v`
    have hnE : ¬(0 < G.dim ∧ ∃ u v : Fin G.dim, G.toSimpleGraph.Adj u v) := fun h ↦
      ‹¬x2.regs 12 = 1› (hx2_12.mpr h.2)
    have hT_eq : T = gdDummyText.toEDString := by simp [T, edCliqueText_eq, hnE]
    have henc_T : encEDStringNat T = [1, 1, 1, 0] := by rw [hT_eq]; exact encEDStringNat_gdDummyText
    have hout_eq : outLen = 4 := by simp [outLen, henc_T]
    refine ⟨?_, by wram_simp [hout_eq], ?_, ?_⟩
    · have hG2 : G.dim * (G.dim * 42 + 8) ≤ 50 * (G.dim + 1) ^ 2 := by
        nlinarith only [Nat.zero_le G.dim]
      have h1 : 50 * (G.dim + 1) ^ 2 ≤ 100 * (k + 1) * (G.dim + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [henc_T]
      intro t ht
      simp only [List.length_cons, List.length_nil] at ht
      simp only [Data.set_mem, Data.write_mem]
      match t, ht with
      | 0, _ =>
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), add_zero, Function.update_self]; rfl
      | 1, _ =>
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]; rfl
      | 2, _ =>
        rw [Function.update_of_ne (by omega), Function.update_self]; rfl
      | 3, _ =>
        rw [Function.update_self]; rfl
    · intro a ha
      simp only [Data.set_mem, Data.write_mem, hx2_mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-! ### 3. `writeGDGroupTextCode` (grouped neighborhood GD text, Theorem 11) -/

private def gdGrpHasEdgeMap : Fin 18 → Fin 34 := fun i ↦ ⟨i.val + 12, by omega⟩
private def gdGrpVertSegMap : Fin 10 → Fin 34 := fun i ↦ ⟨i.val + 12, by omega⟩
private def gdGrpEdgeSegMap : Fin 22 → Fin 34 := fun i ↦ ⟨i.val + 12, by omega⟩

private theorem gdGrpHasEdgeMap_inj : Function.Injective gdGrpHasEdgeMap := fun _ _ h ↦
  Fin.ext (by simpa [gdGrpHasEdgeMap] using congrArg Fin.val h)

private theorem gdGrpVertSegMap_inj : Function.Injective gdGrpVertSegMap := fun _ _ h ↦
  Fin.ext (by simpa [gdGrpVertSegMap] using congrArg Fin.val h)

private theorem gdGrpEdgeSegMap_inj : Function.Injective gdGrpEdgeSegMap := fun _ _ h ↦
  Fin.ext (by simpa [gdGrpEdgeSegMap] using congrArg Fin.val h)

/-- Slice of vertices `((List.finRange n).drop vStart).take vLen` for group building. -/
@[expose] def vertexSlice (n vStart vLen : ℕ) : List (Fin n) :=
  ((List.finRange n).drop vStart).take vLen

theorem vertexSlice_eq (n vStart vLen : ℕ) :
    vertexSlice n vStart vLen = ((List.finRange n).drop vStart).take vLen := rfl

theorem vertexSlice_succ {n vStart j : ℕ} (hv : vStart + j < n) :
    vertexSlice n vStart (j + 1) = vertexSlice n vStart j ++ [⟨vStart + j, hv⟩] := by
  simp only [vertexSlice]
  rw [List.take_succ_eq_append_getElem (by simp; omega)]
  simp [List.getElem_drop]

/-- Grouped neighborhood GD string for vertex slice `vertexSlice G.dim vStart vLen`. -/
@[expose] def gdGroupText (G : GraphInput) (k vStart vLen : ℕ) : GDString ℕ :=
  gdConcatGroup G.dim ((vertexSlice G.dim vStart vLen).map fun v ↦
    gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1))

theorem gdGroupText_eq (G : GraphInput) (k vStart vLen : ℕ) :
    gdGroupText G k vStart vLen = gdConcatGroup G.dim ((vertexSlice G.dim vStart vLen).map fun v ↦
      gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)) := rfl

theorem encGDStringNat_gdGroupText_succ (G : GraphInput) {k vStart j : ℕ}
    (hv : vStart + j < G.dim) :
    ((gdGroupText G k vStart (j + 1)).toEDString.segments.flatMap encEDSegmentNat) =
      ((gdGroupText G k vStart j).toEDString.segments.flatMap encEDSegmentNat) ++
        ((gdCliqueText (neighborSubgraph G.toSimpleGraph ⟨vStart + j, hv⟩)
            (k - 1)).toEDString.segments.flatMap encEDSegmentNat) ++
        [1, 1, G.dim + 1] := by
  simp only [gdGroupText, vertexSlice_succ hv, gdConcatGroup_eq, List.map_append,
    List.map_singleton, List.flatMap_append, List.flatMap_singleton, GDString.toEDString_segments,
    List.append_assoc]
  simp [encEDSegmentNat_gdDollarSeg]

theorem gdGroupText_length_succ (G : GraphInput) {k vStart j : ℕ} (hv : vStart + j < G.dim) :
    (gdGroupText G k vStart (j + 1)).segments.length =
      (gdGroupText G k vStart j).segments.length +
        (gdCliqueText (neighborSubgraph G.toSimpleGraph ⟨vStart + j, hv⟩) (k - 1)).segments.length +
        1 := by
  simp only [gdGroupText, vertexSlice_succ hv, gdConcatGroup_eq, List.map_append,
    List.map_singleton, List.flatMap_append, List.flatMap_singleton, List.length_append,
    List.length_singleton]
  omega

/-- Positive-branch emitter inside `writeGDGroupTextCode`: writes `gdStartSeg`, `(k - 2)` copies
of `gdEdgeSeg(G_v)`, `gdEndSeg`, and increments `segCount` by `k`. -/
private def gdGroupPosBody (k : ℕ) : Code .standard 34 :=
  .seq (.op (.copy 12 5))
  (.seq (.op (.copy 13 6))
  (.seq (writeGDStartSegCode.rename gdGrpVertSegMap)
  (.seq (.op (.copy 6 13))
  (.seq (.op (.const 10 0))
  (.seq (.op (.const 11 (k - 2)))
  (.seq (.loop (.lt 10 11)
    (.seq (.op (.copy 12 0))
    (.seq (.op (.copy 13 5))
    (.seq (.op (.const 14 1))
    (.seq (.op (.copy 15 9))
    (.seq (.op (.copy 16 6))
    (.seq (writeGDEdgeSegCode.rename gdGrpEdgeSegMap)
    (.seq (.op (.copy 6 16))
    (.seq (.op (.const 12 1))
          (.op (.bin .add 10 10 12)))))))))))
  (.seq (.op (.copy 12 5))
  (.seq (.op (.copy 13 6))
  (.seq (writeGDEndSegCode.rename gdGrpVertSegMap)
  (.seq (.op (.copy 6 13))
  (.seq (.op (.const 11 k))
        (.op (.bin .add 7 7 11)))))))))))))

/-- `writeGDGroupTextCode k` (`3 ≤ k`): writes `encGDStringNat (gdGroupText G k vStart vLen)`
at `r1`, returning `r4 = outLen` (34 regs).
- `r0 = inBase`, `r1 = dstBase`, `r2 = vStart`, `r3 = vLen`, `r4 = outLen`, `r5 = n`,
  `r6 = cur`, `r7 = segCount`, `r8 = idx`, `r9 = v`, `r10 = repIdx`, `r11 = tmp`,
  `r12..r33 = callee bank`. -/
def writeGDGroupTextCode (k : ℕ) : Code .standard 34 :=
  .seq (.op (.load 5 0))
  (.seq (.op (.const 7 0))
  (.seq (.op (.store 1 7))
  (.seq (.op (.const 11 1))
  (.seq (.op (.bin .add 6 1 11))
  (.seq (.op (.const 8 0))
  (.seq (.loop (.lt 8 3)
    (.seq (.op (.bin .add 9 2 8))
    (.seq (.op (.copy 12 0))
    (.seq (.op (.copy 13 5))
    (.seq (.op (.const 14 1))
    (.seq (.op (.copy 15 9))
    (.seq (hasEdgeCode.rename gdGrpHasEdgeMap)
    (.seq (.op (.const 11 1))
    (.seq (.branch (.eq 16 11)
      (gdGroupPosBody k)
      -- `G_v` has no edges: emit dummy segment `[1, 1, 0]` and `segCount += 1`
      (.seq (.op (.const 11 1))
      (.seq (.op (.store 6 11))
      (.seq (.op (.bin .add 6 6 11))
      (.seq (.op (.store 6 11))
      (.seq (.op (.bin .add 6 6 11))
      (.seq (.op (.const 10 0))
      (.seq (.op (.store 6 10))
      (.seq (.op (.bin .add 6 6 11))
            (.op (.bin .add 7 7 11)))))))))))
    -- Always emit delimiter segment `[1, 1, n + 1]` and `segCount += 1`, `idx += 1`
    (.seq (.op (.const 11 1))
    (.seq (.op (.store 6 11))
    (.seq (.op (.bin .add 6 6 11))
    (.seq (.op (.store 6 11))
    (.seq (.op (.bin .add 6 6 11))
    (.seq (.op (.bin .add 10 5 11))
    (.seq (.op (.store 6 10))
    (.seq (.op (.bin .add 6 6 11))
    (.seq (.op (.bin .add 7 7 11))
          (.op (.bin .add 8 8 11))))))))))))))))))))
  (.seq (.op (.store 1 7))
        (.op (.bin .sub 4 6 1)))))))))

theorem writeGDGroupTextCode_isRandFree (k : ℕ) : (writeGDGroupTextCode k).IsRandFree := by
  simp [writeGDGroupTextCode, gdGroupPosBody, Code.IsRandFree, code_isRandFree_rename,
    hasEdgeCode_isRandFree, writeGDStartSegCode_isRandFree, writeGDEdgeSegCode_isRandFree,
    writeGDEndSegCode_isRandFree]

theorem writeGDGroupTextCode_noWidth (k : ℕ) : ¬(writeGDGroupTextCode k).ReadsWidth := by
  simp [writeGDGroupTextCode, gdGroupPosBody, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    code_readsWidth_rename, hasEdgeCode_noWidth, writeGDStartSegCode_noWidth,
    writeGDEdgeSegCode_noWidth, writeGDEndSegCode_noWidth]

/-- Helper loop lemma: runs the `(k - 2)`-copy `writeGDEdgeSegCode` loop for `G_v` inside
`writeGDGroupTextCode`. -/
private theorem gdGrpEdgeLoop_exec (G : GraphInput)
    {w inBase dstBase vStart vLen idx startOff m : ℕ}
    (hv : vStart + idx < G.dim)
    (hE : ∃ a b : Fin G.dim, (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hv⟩).Adj a b)
    (pref : List ℕ) (hlen_pref : pref.length = startOff) (totalLen : ℕ)
    (hle_tot : startOff + m *
      (encEDSegmentNat (gdEdgeSeg (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hv⟩)
        hE).toEDSegment).length ≤ totalLen)
    {x : Data 34} {m₀ : ℕ → ℕ}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = dstBase) (hr2 : x.regs 2 = vStart)
    (hr3 : x.regs 3 = vLen) (hr5 : x.regs 5 = G.dim) (hr6 : x.regs 6 = dstBase + startOff)
    (hr7 : x.regs 7 = (gdGroupText G (m + 2) vStart idx).segments.length)
    (hr8 : x.regs 8 = idx) (hr9 : x.regs 9 = vStart + idx) (hr10 : x.regs 10 = 0)
    (hr11 : x.regs 11 = m)
    (hG : MemHolds m₀ inBase G.enc)
    (hdisj : MemDisjoint inBase G.enc.length dstBase totalLen)
    (hmem : MemHolds x.mem dstBase pref)
    (hfr : ∀ a, ¬(dstBase ≤ a ∧ a < dstBase + startOff) → x.mem a = m₀ a)
    (hfit : Fits w (max (inBase + G.enc.length) (dstBase + totalLen) + G.dim + m + 10)) :
    ∃ y, ExecWithin w
      (.loop (.lt 10 11)
        (.seq (.op (.copy 12 0))
        (.seq (.op (.copy 13 5))
        (.seq (.op (.const 14 1))
        (.seq (.op (.copy 15 9))
        (.seq (.op (.copy 16 6))
        (.seq (writeGDEdgeSegCode.rename gdGrpEdgeSegMap)
        (.seq (.op (.copy 6 16))
        (.seq (.op (.const 12 1))
              (.op (.bin .add 10 10 12)))))))))))
      x y (m * (G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26) + 2) ∧
      y.regs 0 = inBase ∧ y.regs 1 = dstBase ∧ y.regs 2 = vStart ∧ y.regs 3 = vLen ∧
      y.regs 5 = G.dim ∧ y.regs 7 = (gdGroupText G (m + 2) vStart idx).segments.length ∧
      y.regs 8 = idx ∧ y.regs 9 = vStart + idx ∧
      y.regs 6 = dstBase + startOff +
        m * (encEDSegmentNat (gdEdgeSeg (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hv⟩)
          hE).toEDSegment).length ∧
      MemHolds y.mem dstBase
        (pref ++ (List.replicate m
          (gdEdgeSeg (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hv⟩)
            hE).toEDSegment).flatMap encEDSegmentNat) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + startOff +
          m * (encEDSegmentNat (gdEdgeSeg (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hv⟩)
            hE).toEDSegment).length) → y.mem a = m₀ a) := by
  set v : Fin G.dim := ⟨vStart + idx, hv⟩
  set seg := (gdEdgeSeg (neighborSubgraph G.toSimpleGraph v) hE).toEDSegment
  set sLen := (encEDSegmentNat seg).length
  have hE' : ∃ a b : Fin G.dim, (selectedGraph G 1 (vStart + idx)).Adj a b := by
    simpa [selectedGraph_one G hv] using hE
  have hseg_eq : (gdEdgeSeg (selectedGraph G 1 (vStart + idx)) hE').toEDSegment = seg := by
    simp [seg, v, selectedGraph_one G hv]
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  apply WP.exists_execWithin
  apply wp_loop_count (N := m) (T := G.dim * (G.dim * (14 * G.dim + 74) + 8) + 24)
    (fun r z ↦ z.regs 0 = inBase ∧ z.regs 1 = dstBase ∧ z.regs 2 = vStart ∧ z.regs 3 = vLen ∧
      z.regs 5 = G.dim ∧ z.regs 7 = (gdGroupText G (m + 2) vStart idx).segments.length ∧
      z.regs 8 = idx ∧ z.regs 9 = vStart + idx ∧ z.regs 11 = m ∧
      z.regs 6 = dstBase + startOff + r * sLen ∧
      MemHolds z.mem dstBase (pref ++ (List.replicate r seg).flatMap encEDSegmentNat) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + startOff + r * sLen) → z.mem a = m₀ a))
  · exact fun z hz ↦ hz.2.2.2.2.2.2.2.2.1
  · intro z hz hrlt
    obtain ⟨hz0, hz1, hz2, hz3, hz5, hz7, hz8, hz9, hz11, hz6, hzmem, hzfr⟩ := hz
    set r := z.regs 10
    have hrm1_le : (r + 1) * sLen ≤ m * sLen := Nat.mul_le_mul_right sLen hrlt
    have hrm1_eq : (r + 1) * sLen = r * sLen + sLen := by ring
    have hzG : MemHolds z.mem inBase G.enc :=
      hG.of_eq_on fun a ha1 ha2 ↦ hzfr a (by
        have hnot := hdisj.not_mem_right ⟨ha1, ha2⟩; omega)
    have hdisj_seg : MemDisjoint inBase G.enc.length (dstBase + startOff + r * sLen)
        (encEDSegmentNat
          (gdEdgeSeg (selectedGraph G 1 (vStart + idx)) hE').toEDSegment).length := by
      rw [hseg_eq]
      rcases hdisj with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hfit_seg : Fits w (max (inBase + G.enc.length)
        (dstBase + startOff + r * sLen +
          (encEDSegmentNat (gdEdgeSeg (selectedGraph G 1 (vStart + idx)) hE').toEDSegment).length) +
        G.dim + 6) := by
      rw [hseg_eq]
      have h1 := le_max_left (inBase + G.enc.length) (dstBase + totalLen)
      have h2 := le_max_right (inBase + G.enc.length) (dstBase + totalLen)
      have h3 : max (inBase + G.enc.length) (dstBase + startOff + r * sLen + sLen) ≤
          max (inBase + G.enc.length) (dstBase + totalLen) := max_le (by omega) (by omega)
      exact hfit.of_le (by omega)
    wram_exec [hz0, hz1, hz2, hz3, hz5, hz6, hz7, hz8, hz9, hz11]
    apply WP.name; intro z1 hz1'
    obtain ⟨z2, hz2_exec, hz2_post, hz2_fr⟩ :=
      ExecWithin.rename_post gdGrpEdgeSegMap_inj
        (writeGDEdgeSegCode_exec G (Or.inr ⟨rfl, hv⟩) hE' (w := w) (inBase := inBase)
          (cur := dstBase + startOff + r * sLen) (x := z1.comap gdGrpEdgeSegMap)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by simpa [Data.comap_mem, hz1'] using hzG)
          hdisj_seg hfit_seg)
    obtain ⟨_, _, _, _, hz2_16, hz2_mem, hz2_mfr⟩ := hz2_post
    have hz2_0 : z2.regs 0 = inBase := by
      rw [hz2_fr 0 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz0]
    have hz2_1 : z2.regs 1 = dstBase := by
      rw [hz2_fr 1 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz1]
    have hz2_2 : z2.regs 2 = vStart := by
      rw [hz2_fr 2 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz2]
    have hz2_3 : z2.regs 3 = vLen := by
      rw [hz2_fr 3 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz3]
    have hz2_5 : z2.regs 5 = G.dim := by
      rw [hz2_fr 5 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz5]
    have hz2_7 : z2.regs 7 = (gdGroupText G (m + 2) vStart idx).segments.length := by
      rw [hz2_fr 7 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz7]
    have hz2_8 : z2.regs 8 = idx := by
      rw [hz2_fr 8 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz8]
    have hz2_9 : z2.regs 9 = vStart + idx := by
      rw [hz2_fr 9 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz9]
    have hz2_10 : z2.regs 10 = r := by
      rw [hz2_fr 10 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp; rfl
    have hz2_11 : z2.regs 11 = m := by
      rw [hz2_fr 11 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz11]
    have hz2_16' : z2.regs 16 = dstBase + startOff + r * sLen + sLen := by
      simpa [gdGrpEdgeSegMap, hseg_eq, sLen] using hz2_16
    have hz2_mem' : MemHolds z2.mem (dstBase + startOff + r * sLen) (encEDSegmentNat seg) := by
      simpa [Data.comap_mem, hseg_eq] using hz2_mem
    have hz2_mfr' : ∀ a, ¬(dstBase + startOff + r * sLen ≤ a ∧
        a < dstBase + startOff + r * sLen + sLen) → z2.mem a = z.mem a := fun a ha ↦ by
      have hm1 : z1.mem = z.mem := by rw [hz1']; rfl
      simpa [Data.comap_mem, hseg_eq, sLen, hm1] using hz2_mfr a (by simpa [hseg_eq, sLen] using ha)
    have hfr1 : Fits w (r + 1) := hfit.of_le (by omega)
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_5, hz2_7, hz2_8, hz2_9, hz2_10, hz2_11, hz2_16']
    refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
      by wram_simp [hz2_3], by wram_simp [hz2_5], by wram_simp [hz2_7], by wram_simp [hz2_8],
      by wram_simp [hz2_9], by wram_simp [hz2_11], by wram_simp; omega, ?_, ?_⟩,
      by wram_simp [hz2_10]⟩
    · have hrep_next : (List.replicate (r + 1) seg).flatMap encEDSegmentNat =
          (List.replicate r seg).flatMap encEDSegmentNat ++ encEDSegmentNat seg := by
        rw [List.replicate_succ', List.flatMap_append, List.flatMap_singleton]
      rw [hrep_next, ← List.append_assoc, memHolds_append_iff]
      refine ⟨hzmem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
      · simp only [List.length_append, replicate_edgeSeg_flatMap_length, hlen_pref] at ha2
        simp only [Data.set_mem]
        exact hz2_mfr' a (by dsimp only [sLen] at *; omega)
      · simp only [List.length_append, replicate_edgeSeg_flatMap_length, hlen_pref,
          ← Nat.add_assoc]
        simpa [Data.set_mem] using hz2_mem'
    · intro a ha
      simp only [Data.set_mem]
      rw [hz2_mfr' a (by omega)]
      exact hzfr a (by omega)
  · rw [hr10]; exact Nat.zero_le _
  · exact ⟨hr0, hr1, hr2, hr3, hr5, hr7, hr8, hr9, hr11, by simpa [hr10] using hr6,
      by simpa [hr10] using hmem, by simpa [hr10] using hfr⟩
  · intro y ⟨hy0, hy1, hy2, hy3, hy5, hy7, hy8, hy9, _, hy6, hymem, hyfr⟩ _
    rw [hr10, Nat.sub_zero]
    exact ⟨by
        rw [show G.dim * (G.dim * (14 * G.dim + 74) + 8) + 24 + 2 =
          G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26 by omega],
      hy0, hy1, hy2, hy3, hy5, hy7, hy8, hy9, hy6, hymem, hyfr⟩

private theorem gdGroupPosBody_exec (G : GraphInput)
    {k w inBase dstBase vStart vLen idx outLen : ℕ} (hk : 3 ≤ k) (hvlt : vStart + idx < G.dim)
    (hE : ∃ a b : Fin G.dim, (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩).Adj a b)
    (pref : List ℕ)
    (hpref_le : 1 + pref.length +
      ((gdCliqueText (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩)
          (k - 1)).toEDString.segments.flatMap encEDSegmentNat).length + 3 ≤ outLen)
    (hcnt_le : (gdGroupText G k vStart idx).segments.length + k ≤ outLen)
    {x : Data 34} {m₀ : ℕ → ℕ}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = dstBase) (hr2 : x.regs 2 = vStart)
    (hr3 : x.regs 3 = vLen) (hr5 : x.regs 5 = G.dim) (hr6 : x.regs 6 = dstBase + 1 + pref.length)
    (hr7 : x.regs 7 = (gdGroupText G k vStart idx).segments.length)
    (hr8 : x.regs 8 = idx) (hr9 : x.regs 9 = vStart + idx)
    (hG : MemHolds m₀ inBase G.enc) (hdisj : MemDisjoint inBase G.enc.length dstBase outLen)
    (hmem : MemHolds x.mem dstBase (0 :: pref))
    (hfr : ∀ a, ¬(dstBase ≤ a ∧ a < dstBase + 1 + pref.length) → x.mem a = m₀ a)
    (hfit : Fits w (max (inBase + G.enc.length) (dstBase + outLen) + G.dim + k + 12)) :
    let flatV := (gdCliqueText (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩)
      (k - 1)).toEDString.segments.flatMap encEDSegmentNat
    ∃ y, ExecWithin w (gdGroupPosBody k) x y
        (16 * (k + 1) * (G.dim + 1) ^ 3 + 65 * (k + 1) * (G.dim + 1) ^ 2 + 60 * (k + 1) + 40) ∧
      y.regs 0 = inBase ∧ y.regs 1 = dstBase ∧ y.regs 2 = vStart ∧ y.regs 3 = vLen ∧
      y.regs 5 = G.dim ∧ y.regs 6 = dstBase + 1 + pref.length + flatV.length ∧
      y.regs 7 = (gdGroupText G k vStart idx).segments.length + k ∧ y.regs 8 = idx ∧
      MemHolds y.mem dstBase ((0 :: pref) ++ flatV) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + 1 + pref.length + flatV.length) → y.mem a = m₀ a) := by
  have hn : 0 < G.dim := Nat.lt_of_le_of_lt (Nat.zero_le _) hvlt
  have hTv_eq : gdCliqueText (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩) (k - 1) =
      gdCliqueTextCore (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩) (k - 1) hn hE := by
    simp [gdCliqueText_eq, hn, hE]
  have hTv_flat : (gdCliqueText (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩)
      (k - 1)).toEDString.segments.flatMap encEDSegmentNat =
      encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment ++
        (List.replicate (k - 2)
          (gdEdgeSeg (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩)
            hE).toEDSegment).flatMap encEDSegmentNat ++
        encEDSegmentNat (gdEndSeg G.dim hn).toEDSegment := by
    rw [hTv_eq]
    have hksub : k - 1 - 1 = k - 2 := by omega
    simp [gdCliqueTextCore_eq, GDString.toEDString_segments, List.map_replicate, hksub,
      List.flatMap_append, List.append_assoc]
  have hTv_len : ((gdCliqueText (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩)
      (k - 1)).toEDString.segments.flatMap encEDSegmentNat).length =
      (encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment).length +
      (k - 2) * (encEDSegmentNat (gdEdgeSeg (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩)
        hE).toEDSegment).length +
      (encEDSegmentNat (gdEndSeg G.dim hn).toEDSegment).length := by
    rw [hTv_flat]; simp; omega
  have hfit_dst : Fits w (dstBase + outLen + G.dim + k + 12) :=
    hfit.of_le (by have := le_max_right (inBase + G.enc.length) (dstBase + outLen); omega)
  have hfit0 : Fits w 0 := fits_zero w
  have hfit_k : Fits w k := hfit_dst.of_le (by omega)
  have hfit_k2 : Fits w (k - 2) := hfit_dst.of_le (by omega)
  have hfcnt : Fits w ((gdGroupText G k vStart idx).segments.length + k) :=
    hfit_dst.of_le (by omega)
  apply WP.exists_execWithin
  unfold gdGroupPosBody
  wram_exec [hr0, hr1, hr2, hr3, hr5, hr6, hr7, hr8, hr9]
  apply WP.name; intro b1 hb1
  -- 1. `gdStartSeg`
  obtain ⟨b2, hb2_exec, hb2_post, hb2_fr⟩ :=
    ExecWithin.rename_post gdGrpVertSegMap_inj
      (writeGDStartSegCode_exec hn (w := w) (cur := dstBase + 1 + pref.length)
        (x := b1.comap gdGrpVertSegMap)
        (by rw [Data.comap_regs, hb1]; wram_simp)
        (by rw [Data.comap_regs, hb1]; wram_simp)
        (hfit_dst.of_le (by omega)))
  obtain ⟨_, hb2_13, hb2_mem, hb2_mfr⟩ := hb2_post
  have hb2_r : ∀ i : Fin 34, i.val < 12 → b2.regs i = b1.regs i := fun i hi ↦
    hb2_fr i (offsetMap_ne (by omega) hi)
  have hb2_0 : b2.regs 0 = inBase := by rw [hb2_r 0 (by decide), hb1]; wram_simp [hr0]
  have hb2_1 : b2.regs 1 = dstBase := by rw [hb2_r 1 (by decide), hb1]; wram_simp [hr1]
  have hb2_2 : b2.regs 2 = vStart := by rw [hb2_r 2 (by decide), hb1]; wram_simp [hr2]
  have hb2_3 : b2.regs 3 = vLen := by rw [hb2_r 3 (by decide), hb1]; wram_simp [hr3]
  have hb2_5 : b2.regs 5 = G.dim := by rw [hb2_r 5 (by decide), hb1]; wram_simp [hr5]
  have hb2_7 : b2.regs 7 = (gdGroupText G k vStart idx).segments.length := by
    rw [hb2_r 7 (by decide), hb1]; wram_simp [hr7]
  have hb2_8 : b2.regs 8 = idx := by rw [hb2_r 8 (by decide), hb1]; wram_simp [hr8]
  have hb2_9 : b2.regs 9 = vStart + idx := by rw [hb2_r 9 (by decide), hb1]; wram_simp [hr9]
  have hb2_13' : b2.regs 13 =
      dstBase + 1 + pref.length + (encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment).length := by
    simpa [gdGrpVertSegMap] using hb2_13
  have hb2_mfr' : ∀ a, ¬(dstBase + 1 + pref.length ≤ a ∧
      a < dstBase + 1 + pref.length + (encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment).length) →
      b2.mem a = x.mem a := fun a ha ↦ by
    have hm1 : b1.mem = x.mem := by rw [hb1]; rfl
    simpa [Data.comap_mem, hm1] using hb2_mfr a ha
  have hb2_pref : MemHolds b2.mem dstBase
      ((0 :: pref) ++ encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment) := by
    rw [memHolds_append_iff]
    refine ⟨hmem.of_eq_on fun a ha1' ha2' ↦ hb2_mfr' a (by simp at ha2'; omega), ?_⟩
    simp only [List.length_cons]
    have heq : dstBase + (pref.length + 1) = dstBase + 1 + pref.length := by omega
    rw [heq]; simpa [Data.comap_mem] using hb2_mem
  have hb2_fr_all : ∀ a, ¬(dstBase ≤ a ∧
      a < dstBase + (1 + pref.length +
        (encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment).length)) →
      b2.mem a = m₀ a := fun a ha ↦ by rw [hb2_mfr' a (by omega), hfr a (by omega)]
  refine WP.of_execWithin hb2_exec ?_
  wram_exec [hb2_0, hb2_1, hb2_2, hb2_3, hb2_5, hb2_7, hb2_8, hb2_9, hb2_13']
  apply WP.name; intro b3 hb3
  -- 2. `(k - 2)` copies of `gdEdgeSeg(G_v)`
  have hk_eq : k - 2 + 2 = k := by omega
  set off2 := 1 + pref.length + (encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment).length
  obtain ⟨b4, hb4_exec, hb4_0, hb4_1, hb4_2, hb4_3, hb4_5, hb4_7, hb4_8, hb4_9, hb4_6,
      hb4_mem, hb4_fr⟩ :=
    gdGrpEdgeLoop_exec G hvlt hE (vLen := vLen) (startOff := off2) (m := k - 2)
      ((0 :: pref) ++ encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment)
      (by simp [off2]; omega) outLen (by omega)
      (w := w) (x := b3) (m₀ := m₀)
      (by rw [hb3]; wram_simp [hb2_0])
      (by rw [hb3]; wram_simp [hb2_1])
      (by rw [hb3]; wram_simp [hb2_2])
      (by rw [hb3]; wram_simp [hb2_3])
      (by rw [hb3]; wram_simp [hb2_5])
      (by rw [hb3]; wram_simp; omega)
      (by rw [hb3, hk_eq]; wram_simp [hb2_7])
      (by rw [hb3]; wram_simp [hb2_8])
      (by rw [hb3]; wram_simp [hb2_9])
      (by rw [hb3]; wram_simp)
      (by rw [hb3]; wram_simp)
      hG hdisj (by simpa [hb3] using hb2_pref)
      (by simpa [hb3] using hb2_fr_all) (hfit.of_le (by omega))
  rw [hk_eq] at hb4_7
  refine WP.of_execWithin hb4_exec ?_
  wram_exec [hb4_0, hb4_1, hb4_2, hb4_3, hb4_5, hb4_6, hb4_7, hb4_8, hb4_9]
  apply WP.name; intro b5 hb5
  -- 3. `gdEndSeg`
  set off3 := off2 + (k - 2) *
    (encEDSegmentNat (gdEdgeSeg (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩)
      hE).toEDSegment).length
  obtain ⟨b6, hb6_exec, hb6_post, hb6_fr⟩ :=
    ExecWithin.rename_post gdGrpVertSegMap_inj
      (writeGDEndSegCode_exec hn (w := w) (cur := dstBase + off3)
        (x := b5.comap gdGrpVertSegMap)
        (by rw [Data.comap_regs, hb5]; wram_simp)
        (by rw [Data.comap_regs, hb5]; wram_simp; omega)
        (hfit_dst.of_le (by omega)))
  obtain ⟨_, hb6_13, hb6_mem, hb6_mfr⟩ := hb6_post
  have hb6_r : ∀ i : Fin 34, i.val < 12 → b6.regs i = b5.regs i := fun i hi ↦
    hb6_fr i (offsetMap_ne (by omega) hi)
  have hb6_0 : b6.regs 0 = inBase := by rw [hb6_r 0 (by decide), hb5]; wram_simp [hb4_0]
  have hb6_1 : b6.regs 1 = dstBase := by rw [hb6_r 1 (by decide), hb5]; wram_simp [hb4_1]
  have hb6_2 : b6.regs 2 = vStart := by rw [hb6_r 2 (by decide), hb5]; wram_simp [hb4_2]
  have hb6_3 : b6.regs 3 = vLen := by rw [hb6_r 3 (by decide), hb5]; wram_simp [hb4_3]
  have hb6_5 : b6.regs 5 = G.dim := by rw [hb6_r 5 (by decide), hb5]; wram_simp [hb4_5]
  have hb6_7 : b6.regs 7 = (gdGroupText G k vStart idx).segments.length := by
    rw [hb6_r 7 (by decide), hb5]; wram_simp [hb4_7]
  have hb6_8 : b6.regs 8 = idx := by rw [hb6_r 8 (by decide), hb5]; wram_simp [hb4_8]
  have hb6_13' : b6.regs 13 =
      dstBase + off3 + (encEDSegmentNat (gdEndSeg G.dim hn).toEDSegment).length := by
    simpa [gdGrpVertSegMap] using hb6_13
  have hb6_mfr' : ∀ a,
      ¬(dstBase + off3 ≤ a ∧
        a < dstBase + off3 + (encEDSegmentNat (gdEndSeg G.dim hn).toEDSegment).length) →
      b6.mem a = b4.mem a := fun a ha ↦ by
    have hm5 : b5.mem = b4.mem := by rw [hb5]; rfl
    simpa [Data.comap_mem, hm5] using hb6_mfr a ha
  refine WP.of_execWithin hb6_exec ?_
  wram_exec [hb6_0, hb6_1, hb6_2, hb6_3, hb6_5, hb6_7, hb6_8, hb6_13']
  refine ⟨?_, by wram_simp [hb6_0], by wram_simp [hb6_1], by wram_simp [hb6_2],
    by wram_simp [hb6_3], by wram_simp [hb6_5], by wram_simp; omega, by wram_simp,
    by wram_simp [hb6_8], ?_, ?_⟩
  · have hcube : (G.dim + 1) ^ 3 = G.dim ^ 3 + 3 * G.dim ^ 2 + 3 * G.dim + 1 := by ring
    have hsq : (G.dim + 1) ^ 2 = G.dim ^ 2 + 2 * G.dim + 1 := by ring
    have hk2_le : k - 2 ≤ k := by omega
    have htime : (G.dim * (14 * G.dim + 26) + 8) +
        ((k - 2) * (G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26) + 2) +
        (G.dim * (14 * G.dim + 26) + 8) + 20 ≤
        16 * (k + 1) * (G.dim + 1) ^ 3 + 65 * (k + 1) * (G.dim + 1) ^ 2 + 60 * (k + 1) + 40 := by
      have h1 : G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26 ≤
          14 * (G.dim + 1) ^ 3 + 32 * (G.dim + 1) ^ 2 + 30 := by
        rw [hcube, hsq]; nlinarith only [Nat.zero_le G.dim, Nat.zero_le (G.dim ^ 2)]
      have h2 : (k - 2) * (G.dim * (G.dim * (14 * G.dim + 74) + 8) + 26) ≤
          k * (14 * (G.dim + 1) ^ 3 + 32 * (G.dim + 1) ^ 2 + 30) :=
        Nat.mul_le_mul hk2_le h1
      have h3 : 2 * (G.dim * (14 * G.dim + 26)) ≤ 28 * (G.dim + 1) ^ 2 := by
        rw [hsq]; nlinarith only [Nat.zero_le G.dim]
      nlinarith only [h2, h3, Nat.zero_le ((G.dim + 1) ^ 3), Nat.zero_le ((G.dim + 1) ^ 2),
        Nat.zero_le k]
    omega
  · rw [hTv_flat, ← List.append_assoc, ← List.append_assoc, memHolds_append_iff]
    refine ⟨hb4_mem.of_eq_on fun a ha1' ha2' ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [List.length_append, List.length_cons, replicate_edgeSeg_flatMap_length] at ha2'
      simp only [Data.set_mem]
      exact hb6_mfr' a (by omega)
    · simp only [List.length_append, List.length_cons, replicate_edgeSeg_flatMap_length,
        Data.set_mem]
      have heq : dstBase + (pref.length + 1 +
          (encEDSegmentNat (gdStartSeg G.dim hn).toEDSegment).length +
          (k - 2) * (encEDSegmentNat (gdEdgeSeg
            (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩) hE).toEDSegment).length) + t =
          dstBase + off3 + t := by omega
      rw [heq]; simpa [Data.comap_mem] using hb6_mem t ht
  · intro a ha
    simp only [Data.set_mem]
    rw [hb6_mfr' a (by omega), hb4_fr a (by omega)]

theorem writeGDGroupTextCode_exec (G : GraphInput) {k w inBase dstBase vStart vLen : ℕ}
    (hk : 3 ≤ k) (hslice : vStart + vLen ≤ G.dim) {x : Data 34}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = dstBase)
    (hr2 : x.regs 2 = vStart) (hr3 : x.regs 3 = vLen)
    (hG : MemHolds x.mem inBase G.enc)
    (hdisj : MemDisjoint inBase G.enc.length dstBase
      (encGDStringNat (gdGroupText G k vStart vLen)).length)
    (hfit : Fits w (max (inBase + G.enc.length)
      (dstBase + (encGDStringNat (gdGroupText G k vStart vLen)).length) +
      G.dim + k + 12)) :
    ∃ y, ExecWithin w (writeGDGroupTextCode k) x y
        (vLen * (16 * (k + 1) * (G.dim + 1) ^ 3 + 90 * (k + 1) * (G.dim + 1) ^ 2 +
          60 * (k + 1) + 80) + 20) ∧
      y.regs 4 = (encGDStringNat (gdGroupText G k vStart vLen)).length ∧
      MemHolds y.mem dstBase (encGDStringNat (gdGroupText G k vStart vLen)) ∧
      (∀ a, ¬(dstBase ≤ a ∧
          a < dstBase + (encGDStringNat (gdGroupText G k vStart vLen)).length) →
        y.mem a = x.mem a) := by
  set fullT := gdGroupText G k vStart vLen
  set outLen := (encGDStringNat fullT).length
  have hfit_in : Fits w (inBase + G.enc.length + G.dim + k + 12) :=
    hfit.of_le (by have := le_max_left (inBase + G.enc.length) (dstBase + outLen); omega)
  have hfit_dst : Fits w (dstBase + outLen + G.dim + k + 12) :=
    hfit.of_le (by have := le_max_right (inBase + G.enc.length) (dstBase + outLen); omega)
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit_dst.of_le (by omega)
  have hfit_n1 : Fits w (G.dim + 1) := hfit_dst.of_le (by omega)
  have hfit_d1 : Fits w (dstBase + 1) := hfit_dst.of_le (by omega)
  have hm0 : x.mem inBase = G.dim := by
    have h0 := hG 0 (by rw [GraphInput.enc_length]; omega)
    rw [Nat.add_zero, GraphInput.enc_getElem_zero] at h0; exact h0
  -- Monotonicity of prefix encoded lengths and segment counts.
  have hpref_len_mono : ∀ j ≤ vLen,
      (encGDStringNat (gdGroupText G k vStart j)).length ≤ outLen := by
    intro j hj
    have hvs : vertexSlice G.dim vStart vLen =
        vertexSlice G.dim vStart j ++
          ((List.finRange G.dim).drop (vStart + j)).take (vLen - j) := by
      simp only [vertexSlice]
      have h1 : ((List.finRange G.dim).drop vStart).take vLen =
          (((List.finRange G.dim).drop vStart).take vLen).take j ++
            (((List.finRange G.dim).drop vStart).take vLen).drop j :=
        (List.take_append_drop j _).symm
      rw [h1, List.take_take, Nat.min_eq_left hj, List.drop_take, List.drop_drop]
    simp only [outLen, fullT, gdGroupText, hvs, encGDStringNat_eq, encEDStringNat_eq,
      gdConcatGroup_eq, GDString.toEDString_segments, List.map_append, List.flatMap_append,
      List.length_cons, List.length_append]
    omega
  have hseg_le_out : ∀ j ≤ vLen,
      (gdGroupText G k vStart j).segments.length ≤ outLen := by
    intro j hj
    have h1 : ∀ ls : List (EDSegment ℕ), ls.length ≤ (ls.flatMap encEDSegmentNat).length := by
      intro ls; induction ls with
      | nil => simp
      | cons s rest ih => simp [encEDSegmentNat_eq]; omega
    have hle := h1 (gdGroupText G k vStart j).toEDString.segments
    have hlen_eq : (gdGroupText G k vStart j).toEDString.segments.length =
        (gdGroupText G k vStart j).segments.length := by simp [GDString.toEDString_segments]
    have hmono := hpref_len_mono j hj
    simp only [encGDStringNat_eq, encEDStringNat_eq, List.length_cons] at hmono
    omega
  let flatOf : ℕ → List ℕ := fun j ↦
    (gdGroupText G k vStart j).toEDString.segments.flatMap encEDSegmentNat
  have hflat_len : ∀ j,
      (flatOf j).length + 1 = (encGDStringNat (gdGroupText G k vStart j)).length :=
    fun j ↦ by simp [flatOf, encGDStringNat_eq, encEDStringNat_eq]
  apply WP.exists_execWithin
  unfold writeGDGroupTextCode
  wram_exec [hr0, hr1, hr2, hr3, hm0]
  apply wp_loop_count (N := vLen)
    (T := 16 * (k + 1) * (G.dim + 1) ^ 3 + 90 * (k + 1) * (G.dim + 1) ^ 2 + 60 * (k + 1) + 78)
    (fun j z ↦ z.regs 0 = inBase ∧ z.regs 1 = dstBase ∧ z.regs 2 = vStart ∧ z.regs 3 = vLen ∧
      z.regs 5 = G.dim ∧ z.regs 6 = dstBase + 1 + (flatOf j).length ∧
      z.regs 7 = (gdGroupText G k vStart j).segments.length ∧
      MemHolds z.mem dstBase (0 :: flatOf j) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + 1 + (flatOf j).length) → z.mem a = x.mem a))
  · exact fun z hz ↦ hz.2.2.2.1
  · intro z hz hjlt
    obtain ⟨hz0, hz1, hz2, hz3, hz5, hz6, hz7, hzmem, hzfr⟩ := hz
    set idx := z.regs 8
    have hvlt : vStart + idx < G.dim := by omega
    set v : Fin G.dim := ⟨vStart + idx, hvlt⟩
    have hn : 0 < G.dim := Nat.lt_of_le_of_lt (Nat.zero_le _) hvlt
    have hflat_j_le : (flatOf idx).length + 1 ≤ outLen := by
      rw [hflat_len]; exact hpref_len_mono idx (Nat.le_of_lt hjlt)
    have hflat_j1_le : (flatOf (idx + 1)).length + 1 ≤ outLen := by
      rw [hflat_len]; exact hpref_len_mono (idx + 1) hjlt
    have hzG : MemHolds z.mem inBase G.enc :=
      hG.of_eq_on fun a ha1 ha2 ↦ hzfr a (by have := hdisj.not_mem_right ⟨ha1, ha2⟩; omega)
    have hfv : Fits w (vStart + idx) := hfit_dst.of_le (by omega)
    have hfidx1 : Fits w (idx + 1) := hfit_dst.of_le (by omega)
    wram_exec [hz0, hz1, hz2, hz3, hz5, hz6, hz7]
    apply WP.name; intro z1 hz1'
    obtain ⟨z2, hz2_exec, hz2_post, hz2_fr⟩ :=
      ExecWithin.rename_post gdGrpHasEdgeMap_inj
        (hasEdgeCode_exec G (Or.inr ⟨rfl, hvlt⟩) (w := w) (inBase := inBase)
          (x := z1.comap gdGrpHasEdgeMap)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp; rfl)
          (by simpa [Data.comap_mem, hz1'] using hzG)
          (hfit_in.of_le (by omega)))
    obtain ⟨_, hz2_iff, hz2_mem⟩ := hz2_post
    have hz2_r : ∀ i : Fin 34, i.val < 12 → z2.regs i = z1.regs i := fun i hi ↦
      hz2_fr i (offsetMap_ne (by omega) hi)
    have hz2_0 : z2.regs 0 = inBase := by rw [hz2_r 0 (by decide), hz1']; wram_simp [hz0]
    have hz2_1 : z2.regs 1 = dstBase := by rw [hz2_r 1 (by decide), hz1']; wram_simp [hz1]
    have hz2_2 : z2.regs 2 = vStart := by rw [hz2_r 2 (by decide), hz1']; wram_simp [hz2]
    have hz2_3 : z2.regs 3 = vLen := by rw [hz2_r 3 (by decide), hz1']; wram_simp [hz3]
    have hz2_5 : z2.regs 5 = G.dim := by rw [hz2_r 5 (by decide), hz1']; wram_simp [hz5]
    have hz2_6 : z2.regs 6 = dstBase + 1 + (flatOf idx).length := by
      rw [hz2_r 6 (by decide), hz1']; wram_simp [hz6]
    have hz2_7 : z2.regs 7 = (gdGroupText G k vStart idx).segments.length := by
      rw [hz2_r 7 (by decide), hz1']; wram_simp [hz7]
    have hz2_8 : z2.regs 8 = idx := by rw [hz2_r 8 (by decide), hz1']; wram_simp; rfl
    have hz2_9 : z2.regs 9 = vStart + idx := by rw [hz2_r 9 (by decide), hz1']; wram_simp; rfl
    have hz2_16 : z2.regs 16 = 1 ↔
        ∃ a b : Fin G.dim, (neighborSubgraph G.toSimpleGraph v).Adj a b := by
      simpa [gdGrpHasEdgeMap, v, selectedGraph_one G hvlt] using hz2_iff
    have hz2_mem' : z2.mem = z.mem := by
      have hm1 : z1.mem = z.mem := by rw [hz1']; rfl
      have hm2 : z2.mem = z1.mem := by simpa [Data.comap_mem] using hz2_mem
      rw [hm2, hm1]
    have hstep_flat := encGDStringNat_gdGroupText_succ G (k := k) hvlt
    have hstep_cnt := gdGroupText_length_succ G (k := k) hvlt
    have hcnt_next_le : (gdGroupText G k vStart (idx + 1)).segments.length ≤ outLen :=
      hseg_le_out (idx + 1) hjlt
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_5, hz2_6, hz2_7, hz2_8, hz2_9]
    · -- `G_v` has an edge: call `gdGroupPosBody_exec`, then emit `[1, 1, n + 1]`
      have hE : ∃ a b : Fin G.dim, (neighborSubgraph G.toSimpleGraph v).Adj a b :=
        hz2_16.mp (by assumption)
      have hTv_cnt : (gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)).segments.length =
          k := by simp [gdCliqueText_eq, hn, hE, gdCliqueTextCore_eq]; omega
      set flatV := (gdCliqueText (neighborSubgraph G.toSimpleGraph ⟨vStart + idx, hvlt⟩)
        (k - 1)).toEDString.segments.flatMap encEDSegmentNat
      have hflat_j1_eq : flatOf (idx + 1) = flatOf idx ++ flatV ++ [1, 1, G.dim + 1] := by
        change (gdGroupText G k vStart (idx + 1)).toEDString.segments.flatMap encEDSegmentNat = _
        rw [hstep_flat]
      have hflat_j1_len : (flatOf (idx + 1)).length = (flatOf idx).length + flatV.length + 3 := by
        rw [hflat_j1_eq]; simp; omega
      apply WP.name; intro b0 hb0
      have hb0_mem : b0.mem = z.mem := by rw [hb0]; simp [Data.set_mem, hz2_mem']
      obtain ⟨b1, hb1_exec, hb1_0, hb1_1, hb1_2, hb1_3, hb1_5, hb1_6, hb1_7, hb1_8,
          hb1_mem, hb1_fr⟩ :=
        gdGroupPosBody_exec G hk hvlt hE (vLen := vLen) (flatOf idx) (outLen := outLen)
          (by change 1 + (flatOf idx).length + flatV.length + 3 ≤ outLen; omega)
          (by rw [hstep_cnt, hTv_cnt] at hcnt_next_le; omega) (x := b0) (m₀ := x.mem)
          (by rw [hb0]; wram_simp [hz2_0]) (by rw [hb0]; wram_simp [hz2_1])
          (by rw [hb0]; wram_simp [hz2_2]) (by rw [hb0]; wram_simp [hz2_3])
          (by rw [hb0]; wram_simp [hz2_5]) (by rw [hb0]; wram_simp [hz2_6])
          (by rw [hb0]; wram_simp [hz2_7]) (by rw [hb0]; wram_simp [hz2_8])
          (by rw [hb0]; wram_simp [hz2_9])
          hG hdisj (by simpa [hb0_mem] using hzmem)
          (fun a ha ↦ by rw [hb0_mem]; exact hzfr a ha) hfit
      set cur4 := dstBase + 1 + (flatOf idx).length + flatV.length
      have hfc1 : Fits w (cur4 + 1) := hfit_dst.of_le (by omega)
      have hfc2 : Fits w (cur4 + 1 + 1) := hfit_dst.of_le (by omega)
      have hfc3 : Fits w (cur4 + 1 + 1 + 1) := hfit_dst.of_le (by omega)
      have hfcnt2 : Fits w ((gdGroupText G k vStart idx).segments.length + k + 1) :=
        hfit_dst.of_le (by rw [hstep_cnt, hTv_cnt] at hcnt_next_le; omega)
      refine WP.of_execWithin hb1_exec ?_
      wram_exec [hb1_0, hb1_1, hb1_2, hb1_3, hb1_5, hb1_6, hb1_7, hb1_8]
      refine ⟨?_, ⟨by wram_simp [hb1_0], by wram_simp [hb1_1], by wram_simp [hb1_2],
        by wram_simp [hb1_3], by wram_simp [hb1_5], by wram_simp; omega,
        by wram_simp; rw [hstep_cnt, hTv_cnt], ?_, ?_⟩, by wram_simp [hb1_8]⟩
      · have hG2 : G.dim * (G.dim * 42 + 8) ≤ 50 * (G.dim + 1) ^ 2 := by
          nlinarith only [Nat.zero_le G.dim]
        have h1 : 50 * (G.dim + 1) ^ 2 ≤ 25 * (k + 1) * (G.dim + 1) ^ 2 := by
          have : 50 ≤ 25 * (k + 1) := by omega
          exact Nat.mul_le_mul_right _ this
        have hsum : 25 * (k + 1) * (G.dim + 1) ^ 2 + 65 * (k + 1) * (G.dim + 1) ^ 2 =
            90 * (k + 1) * (G.dim + 1) ^ 2 := by ring
        omega
      · have hcons : 0 :: flatOf (idx + 1) = ((0 :: flatOf idx) ++ flatV) ++ [1, 1, G.dim + 1] := by
          rw [hflat_j1_eq]; simp [List.append_assoc]
        rw [hcons, memHolds_append_iff]
        refine ⟨hb1_mem.of_eq_on fun a ha1' ha2' ↦ ?_, fun t ht ↦ ?_⟩
        · simp only [List.length_append, List.length_cons] at ha2'
          simp only [Data.set_mem, Data.write_mem]
          have hfv_eq : flatV.length = ((gdCliqueText (neighborSubgraph G.toSimpleGraph
              ⟨vStart + idx, hvlt⟩) (k - 1)).toEDString.segments.flatMap encEDSegmentNat).length :=
            rfl
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
        · simp only [List.length_cons, List.length_nil] at ht
          simp only [List.length_append, List.length_cons, Data.set_mem, Data.write_mem]
          have heq : dstBase + ((flatOf idx).length + 1 + flatV.length) + t = cur4 + t := by omega
          rw [heq]
          match t, ht with
          | 0, _ =>
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              add_zero, Function.update_self]; rfl
          | 1, _ =>
            rw [Function.update_of_ne (by omega), Function.update_self]; rfl
          | 2, _ =>
            rw [Function.update_self]; rfl
      · intro a ha
        simp only [Data.set_mem, Data.write_mem]
        dsimp only [cur4]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hb1_fr a (by omega)
    · -- `G_v` has NO edges: write dummy segment `[1, 1, 0]` + delimiter `[1, 1, n + 1]`
      have hnE : ¬(0 < G.dim ∧ ∃ a b : Fin G.dim, (neighborSubgraph G.toSimpleGraph v).Adj a b) :=
        fun h ↦ ‹¬z2.regs 16 = 1› (hz2_16.mpr h.2)
      have hTv_eq : gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1) = gdDummyText := by
        simp [gdCliqueText_eq, hnE]
      have hTv_cnt : (gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)).segments.length =
          1 := by rw [hTv_eq]; simp [gdDummyText_eq]
      have hTv_flat :
          (gdCliqueText (neighborSubgraph G.toSimpleGraph v)
              (k - 1)).toEDString.segments.flatMap encEDSegmentNat = [1, 1, 0] := by
        rw [hTv_eq]
        simp [gdDummyText_eq, GDString.toEDString_segments, encEDSegmentNat_eq,
          GDSegment.toEDSegment_strings]
      have hflat_j1_eq : flatOf (idx + 1) = flatOf idx ++ [1, 1, 0, 1, 1, G.dim + 1] := by
        change (gdGroupText G k vStart (idx + 1)).toEDString.segments.flatMap encEDSegmentNat = _
        rw [hstep_flat, hTv_flat]; simp [flatOf, List.append_assoc]
      have hflat_j1_len : (flatOf (idx + 1)).length = (flatOf idx).length + 6 := by
        rw [hflat_j1_eq]; simp
      set cur0 := dstBase + 1 + (flatOf idx).length
      refine ⟨?_, ⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
        by wram_simp [hz2_3], by wram_simp [hz2_5], by wram_simp; omega,
        by wram_simp; rw [hstep_cnt, hTv_cnt], ?_, ?_⟩, by wram_simp [hz2_8]⟩
      · have hG2 : G.dim * (G.dim * 42 + 8) ≤ 50 * (G.dim + 1) ^ 2 := by
          nlinarith only [Nat.zero_le G.dim]
        have h1 : 50 * (G.dim + 1) ^ 2 ≤ 90 * (k + 1) * (G.dim + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hcons : 0 :: flatOf (idx + 1) = (0 :: flatOf idx) ++ [1, 1, 0, 1, 1, G.dim + 1] := by
          rw [hflat_j1_eq]; simp
        rw [hcons, memHolds_append_iff]
        refine ⟨hzmem.of_eq_on fun a ha1' ha2' ↦ ?_, fun t ht ↦ ?_⟩
        · simp only [List.length_cons] at ha2'
          simp only [Data.set_mem, Data.write_mem, hz2_mem']
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · simp only [List.length_cons, List.length_nil] at ht
          simp only [List.length_cons, Data.set_mem, Data.write_mem]
          have heq : dstBase + ((flatOf idx).length + 1) + t = cur0 + t := by omega
          rw [heq]
          match t, ht with
          | 0, _ =>
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Nat.add_zero, Function.update_self]; rfl
          | 1, _ =>
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]; rfl
          | 2, _ =>
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_self]; rfl
          | 3, _ =>
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]; rfl
          | 4, _ =>
            rw [Function.update_of_ne (by omega), Function.update_self]; rfl
          | 5, _ =>
            rw [Function.update_self]; rfl
      · intro a ha
        simp only [Data.set_mem, Data.write_mem, hz2_mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hzfr a (by omega)
  · wram_simp; exact Nat.zero_le _
  · have hfl0 : flatOf 0 = [] := by
      simp [flatOf, gdGroupText, vertexSlice, gdConcatGroup_eq, GDString.toEDString_segments]
    refine ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp [hr2], by wram_simp [hr3],
      by wram_simp, by wram_simp; simp [hfl0],
      by wram_simp; simp [gdGroupText, vertexSlice, gdConcatGroup_eq], ?_, ?_⟩
    · intro t ht; have ht0 : t = 0 := by simp [hfl0] at ht; omega
      subst ht0; simp [hfl0, Data.set_mem, Data.write_mem]
    · intro a ha; wram_simp at ha; simp only [hfl0, List.length_nil] at ha
      simp only [Data.set_mem, Data.write_mem]; rw [Function.update_of_ne (by omega)]
  · intro y ⟨hy0, hy1, hy2, hy3, hy5, hy6, hy7, hymem, hyfr⟩ _
    have hfl_end : (flatOf vLen).length + 1 = outLen := hflat_len vLen
    have hfit_sub : Fits w (dstBase + 1 + (flatOf vLen).length - dstBase) :=
      hfit_dst.of_le (by omega)
    wram_exec [hy0, hy1, hy2, hy3, hy5, hy6, hy7]
    refine ⟨by
        wram_simp
        rw [show 16 * (k + 1) * (G.dim + 1) ^ 3 + 90 * (k + 1) * (G.dim + 1) ^ 2 +
            60 * (k + 1) + 78 + 2 =
          16 * (k + 1) * (G.dim + 1) ^ 3 + 90 * (k + 1) * (G.dim + 1) ^ 2 +
            60 * (k + 1) + 80 by omega]
        omega,
      by wram_simp; omega, ?_, ?_⟩
    · intro t ht
      simp only [Data.set_mem, Data.write_mem, encGDStringNat_eq, encEDStringNat_eq] at ht ⊢
      cases t with
      | zero =>
        rw [Nat.add_zero, Function.update_self]
        simp [fullT, GDString.toEDString_segments]
      | succ t' =>
        rw [Function.update_of_ne (by omega)]
        have h := hymem (t' + 1) (by simpa [flatOf, fullT] using ht)
        simpa [flatOf, fullT, List.getElem_cons_succ] using h
    · intro a ha
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hyfr a (by omega)

end Papers.arxiv_2607_08566

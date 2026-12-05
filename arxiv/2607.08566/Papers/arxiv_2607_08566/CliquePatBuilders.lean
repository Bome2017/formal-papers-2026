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

public import Papers.arxiv_2607_08566.CliqueWordRAMHelpers
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith

/-!
# Section 4.2: Verified Word-RAM Pattern Builders for `$P_S$` and `$\tilde{P}_S$`

This module implements and verifies the linear-time `Cslib.WordRAM.Code .standard` routines that
write the canonical Word-RAM encodings of the GD clique pattern `P_S` (`gdCliquePattern`) and the
ED clique pattern `P̃_S` (`edCliquePattern`) from a tuple `S` stored in memory.

## Main definitions

* `Papers.arxiv_2607_08566.writeGDPatBodyCode`: appends `gdCliquePattern n S` without length
  prefix in `O((r + 1) * n)` instructions.
* `Papers.arxiv_2607_08566.writeGDPatCode`: writes `encWordNat (gdCliquePattern n S)`.
* `Papers.arxiv_2607_08566.writeEDPatCode`: writes `encWordNat (edCliquePattern n S)`.

## Main results

* `Papers.arxiv_2607_08566.writeGDPatBodyCode_exec`,
  `Papers.arxiv_2607_08566.writeGDPatCode_exec`,
  `Papers.arxiv_2607_08566.writeEDPatCode_exec`: exact correctness, memory framing, and linear
  `O((r + 1) * (n + 1))` instruction bounds.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-- Register map embedding `writeIncRangeCode` into registers `6..11` of `writeGDPatBodyCode`. -/
private def patRangeMap : Fin 6 → Fin 12 :=
  fun i ↦ ⟨i.val + 6, by omega⟩

private theorem patRangeMap_inj : Function.Injective patRangeMap := by
  intro a b h; exact Fin.ext (by simpa [patRangeMap] using congrArg Fin.val h)

/-- `writeGDPatBodyCode`: appends `gdCliquePattern n S` (without length prefix) starting at `r3`,
advancing `r3` by `(r + 1) * n + 3 * r` (12 regs).
- `r0 = n`, `r1 = tupleBase`, `r2 = r`, `r3 = cur`, `r4 = j`, `r5 = tmp`,
  `r6..r11 = writeIncRangeCode bank`. -/
def writeGDPatBodyCode : Code .standard 12 :=
  .seq (.op (.copy 6 3))
    (.seq (.op (.const 7 1))
      (.seq (.op (.copy 8 0))
        (.seq (writeIncRangeCode.rename patRangeMap)
          (.seq (.op (.copy 3 6))
            (.seq (.op (.const 4 0))
              (.loop (.lt 4 2)
                (.seq (.op (.const 5 0))
                  (.seq (.op (.store 3 5))
                    (.seq (.op (.const 5 1))
                      (.seq (.op (.bin .add 3 3 5))
                        (.seq (.op (.bin .add 5 1 4))
                          (.seq (.op (.load 5 5))
                            (.seq (.op (.const 6 1))
                              (.seq (.op (.bin .add 5 5 6))
                                (.seq (.op (.store 3 5))
                                  (.seq (.op (.bin .add 3 3 6))
                                    (.seq (.op (.const 5 0))
                                      (.seq (.op (.store 3 5))
                                        (.seq (.op (.bin .add 3 3 6))
                                          (.seq (.op (.copy 6 3))
                                            (.seq (.op (.const 7 1))
                                              (.seq (.op (.copy 8 0))
                                                (.seq (writeIncRangeCode.rename patRangeMap)
                                                  (.seq (.op (.copy 3 6))
                                                    (.seq (.op (.const 5 1))
                                                      (.op (.bin .add 4 4 5)))
                                                  ))))))))))))))))))))))))

theorem writeGDPatBodyCode_isRandFree : writeGDPatBodyCode.IsRandFree := by
  simp [writeGDPatBodyCode, Code.IsRandFree, code_isRandFree_rename, writeIncRangeCode_isRandFree]

theorem writeGDPatBodyCode_noWidth : ¬writeGDPatBodyCode.ReadsWidth := by
  simp [writeGDPatBodyCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeIncRangeCode_noWidth]

theorem writeGDPatBodyCode_exec {n : ℕ} (S : List (Fin n)) {w tupleBase cur : ℕ} {x : Data 12}
    (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = tupleBase)
    (hr2 : x.regs 2 = S.length) (hr3 : x.regs 3 = cur)
    (hS : MemHolds x.mem tupleBase (S.map Fin.val))
    (hdisj : MemDisjoint tupleBase S.length cur (gdCliquePattern n S).length)
    (hfit : Fits w (max (tupleBase + S.length) (cur + (gdCliquePattern n S).length) + n + 4)) :
    ∃ y, ExecWithin w writeGDPatBodyCode x y ((S.length + 1) * (7 * n + 26) + 10) ∧
      y.regs 0 = n ∧ y.regs 1 = tupleBase ∧ y.regs 2 = S.length ∧
      y.regs 3 = cur + (gdCliquePattern n S).length ∧
      MemHolds y.mem cur (gdCliquePattern n S) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (gdCliquePattern n S).length) → y.mem a = x.mem a) := by
  have hplen_eq : (gdCliquePattern n S).length = (S.length + 1) * n + 3 * S.length :=
    gdCliquePattern_length n S
  have hfit_cur : Fits w (cur + (gdCliquePattern n S).length + n + 4) := by
    have := le_max_right (tupleBase + S.length) (cur + (gdCliquePattern n S).length)
    exact hfit.of_le (by omega)
  have hfit_tb : Fits w (tupleBase + S.length + n + 4) := by
    have := le_max_left (tupleBase + S.length) (cur + (gdCliquePattern n S).length)
    exact hfit.of_le (by omega)
  have hfit1 : Fits w 1 := hfit_cur.of_le (by omega)
  have hfit0 : Fits w 0 := fits_zero w
  apply WP.exists_execWithin
  unfold writeGDPatBodyCode
  wram_exec [hr0, hr1, hr2, hr3]
  apply WP.name; intro x1 hx1
  obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
    ExecWithin.rename_post patRangeMap_inj
      (writeIncRangeCode_exec (w := w) (cur := cur) (startVal := 1) (count := n)
        (x := x1.comap patRangeMap)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (hfit_cur.of_le (by
          have : n ≤ (gdCliquePattern n S).length := by rw [hplen_eq]; nlinarith
          have := le_max_left (cur + n) (1 + n)
          have := le_max_right (cur + n) (1 + n)
          omega))
        hfit1)
  obtain ⟨hx2_6, _, _, hx2_mem, hx2_mfr⟩ := hx2_post
  have hx2_0 : x2.regs 0 = n := by
    rw [hx2_fr 0 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr0]
  have hx2_1 : x2.regs 1 = tupleBase := by
    rw [hx2_fr 1 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr1]
  have hx2_2 : x2.regs 2 = S.length := by
    rw [hx2_fr 2 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr2]
  have hx2_6' : x2.regs 6 = cur + n := by simpa [patRangeMap] using hx2_6
  have hx2_mfr' : ∀ a, ¬(cur ≤ a ∧ a < cur + n) → x2.mem a = x.mem a := by
    intro a ha; simpa [Data.comap_mem, hx1] using hx2_mfr a ha
  refine WP.of_execWithin hx2_exec ?_
  wram_exec [hx2_0, hx2_1, hx2_2, hx2_6']
  apply wp_loop_count (N := S.length) (T := 7 * n + 24)
    (fun j z ↦ z.regs 0 = n ∧ z.regs 1 = tupleBase ∧ z.regs 2 = S.length ∧
      z.regs 3 = cur + (gdCliquePattern n (S.take j)).length ∧
      MemHolds z.mem cur (gdCliquePattern n (S.take j)) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (gdCliquePattern n (S.take j)).length) → z.mem a = x.mem a))
  · exact fun z hz ↦ hz.2.2.1
  · intro z hz hjlt
    obtain ⟨hz0, hz1, hz2, hz3, hzmem, hzfr⟩ := hz
    set j := z.regs 4
    set pref := gdCliquePattern n (S.take j)
    have hpref_len : pref.length = (j + 1) * n + 3 * j := by
      simp [pref, gdCliquePattern_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjlt)]
    have hnext_eq : gdCliquePattern n (S.take (j + 1)) =
        pref ++ ([0, (S[j]'hjlt).val + 1, 0] ++ cliqueM n) := by
      have htake : S.take (j + 1) = S.take j ++ [S[j]'hjlt] :=
        List.take_succ_eq_append_getElem hjlt
      simp only [pref, gdCliquePattern_eq, htake, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]
    have hnext_len : (gdCliquePattern n (S.take (j + 1))).length = pref.length + (3 + n) := by
      rw [hnext_eq]; simp; omega
    have hnext_le_plen : pref.length + (3 + n) ≤ (gdCliquePattern n S).length := by
      rw [hpref_len, hplen_eq]
      have : (j + 2) * n ≤ (S.length + 1) * n := Nat.mul_le_mul_right n (by omega)
      nlinarith
    have hSj_not : ¬(cur ≤ tupleBase + j ∧ tupleBase + j < cur + pref.length) := by
      have hnot := hdisj.not_mem_right ⟨Nat.le_add_right tupleBase j, by omega⟩
      omega
    have hSj : z.mem (tupleBase + j) = (S[j]'hjlt).val := by
      have h := hS j (by simp; omega)
      rw [hzfr _ hSj_not]; simpa using h
    have hSj_ne : tupleBase + j ≠ cur + pref.length := by
      have hnot := hdisj.not_mem_right ⟨Nat.le_add_right tupleBase j, by omega⟩
      omega
    have hSj_upd : Function.update z.mem (cur + pref.length) 0 (tupleBase + j) =
        (S[j]'hjlt).val := by
      rw [Function.update_of_ne hSj_ne, hSj]
    have hzj4 : z.regs 4 = j := rfl
    have hfit_c1 : Fits w (cur + pref.length + 1) := hfit_cur.of_le (by omega)
    have hfit_c2 : Fits w (cur + pref.length + 2) := hfit_cur.of_le (by omega)
    have hfit_c3 : Fits w (cur + pref.length + 3) := hfit_cur.of_le (by omega)
    have hfit_tj : Fits w (tupleBase + j) := hfit_tb.of_le (by omega)
    have hfit_sj1 : Fits w ((S[j]'hjlt).val + 1) :=
      hfit_cur.of_le (by have := (S[j]'hjlt).isLt; omega)
    wram_exec [hz0, hz1, hz2, hz3, hzj4, hSj_upd]
    apply WP.name; intro z1 hz1'
    have hz1_mem : z1.mem =
        Function.update (Function.update (Function.update z.mem (cur + pref.length) 0)
          (cur + pref.length + 1) ((S[j]'hjlt).val + 1)) (cur + pref.length + 2) 0 := by
      rw [hz1']; simp [Data.set_mem, Data.write_mem, hSj, Nat.add_assoc]
    obtain ⟨z2, hz2_exec, hz2_post, hz2_fr⟩ :=
      ExecWithin.rename_post patRangeMap_inj
        (writeIncRangeCode_exec (w := w) (cur := cur + pref.length + 3) (startVal := 1)
          (count := n) (x := z1.comap patRangeMap)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (by rw [Data.comap_regs, hz1']; wram_simp)
          (hfit_cur.of_le (by
            have := le_max_left (cur + pref.length + 3 + n) (1 + n)
            have := le_max_right (cur + pref.length + 3 + n) (1 + n)
            omega))
          hfit1)
    obtain ⟨hz2_6, _, _, hz2_mem, hz2_mfr⟩ := hz2_post
    have hz2_0 : z2.regs 0 = n := by
      rw [hz2_fr 0 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz0]
    have hz2_1 : z2.regs 1 = tupleBase := by
      rw [hz2_fr 1 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz1]
    have hz2_2 : z2.regs 2 = S.length := by
      rw [hz2_fr 2 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz2]
    have hz2_4 : z2.regs 4 = j := by
      rw [hz2_fr 4 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp; rfl
    have hz2_6' : z2.regs 6 = cur + pref.length + 3 + n := by simpa [patRangeMap] using hz2_6
    have hz2_mfr' : ∀ a, ¬(cur + pref.length + 3 ≤ a ∧ a < cur + pref.length + 3 + n) →
        z2.mem a = z1.mem a := by
      intro a ha; simpa [Data.comap_mem] using hz2_mfr a ha
    have hfit_j1 : Fits w (j + 1) := hfit_tb.of_le (by omega)
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_1, hz2_2, hz2_4, hz2_6']
    refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
      by wram_simp; rw [hnext_len]; omega, ?_, ?_⟩, by wram_simp [hz2_4]⟩
    · rw [hnext_eq, memHolds_append_iff]
      refine ⟨hzmem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
      · simp only [Data.set_mem]
        rw [hz2_mfr' a (by omega), hz1_mem, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · rw [memHolds_append_iff]
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · simp only [List.length_cons, List.length_nil] at ht
          simp only [Data.set_mem]
          rw [hz2_mfr' _ (by omega), hz1_mem]
          match t, ht with
          | 0, _ =>
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Nat.add_zero, Function.update_self]; rfl
          | 1, _ =>
            rw [Function.update_of_ne (by omega), Function.update_self]; rfl
          | 2, _ =>
            rw [Function.update_self]; rfl
        · rw [cliqueM_eq_range']
          simpa [Data.set_mem, Nat.add_assoc] using hz2_mem
    · intro a ha
      simp only [Data.set_mem]
      rw [hnext_len] at ha
      rw [hz2_mfr' a (by omega), hz1_mem, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hzfr a (by omega)
  · wram_simp; exact Nat.zero_le _
  · refine ⟨by wram_simp [hx2_0], by wram_simp [hx2_1], by wram_simp [hx2_2],
      by wram_simp; simp [gdCliquePattern_eq], ?_, ?_⟩
    · wram_simp
      simpa [gdCliquePattern_eq, cliqueM_eq_range'] using hx2_mem
    · intro a ha
      wram_simp at ha ⊢
      simp only [gdCliquePattern_eq, List.take_zero, List.flatMap_nil, List.append_nil,
        cliqueM_length] at ha
      exact hx2_mfr' a ha
  · intro y ⟨hy0, hy1, hy2, hy3, hymem, hyfr⟩ _
    have htake_all : S.take S.length = S := List.take_of_length_le (le_refl _)
    rw [htake_all] at hy3 hymem hyfr
    exact ⟨by wram_simp; nlinarith, hy0, hy1, hy2, hy3, hymem, hyfr⟩

/-- Register map embedding `writeGDPatBodyCode` into registers `5..16` of `writeGDPatCode` /
`writeEDPatCode`. -/
private def patBodyMap : Fin 12 → Fin 17 :=
  fun i ↦ ⟨i.val + 5, by omega⟩

private theorem patBodyMap_inj : Function.Injective patBodyMap := by
  intro a b h; exact Fin.ext (by simpa [patBodyMap] using congrArg Fin.val h)

/-- `writeGDPatCode`: writes `encWordNat (gdCliquePattern n S)` at `r3`, setting `r4 = outLen`
(17 regs).
- `r0 = n`, `r1 = tupleBase`, `r2 = r`, `r3 = dstBase`, `r4 = outLen`, `r5..r16 = body bank`. -/
def writeGDPatCode : Code .standard 17 :=
  .seq (.op (.const 5 1))
    (.seq (.op (.bin .add 6 3 5))
      (.seq (.op (.copy 5 0))
        (.seq (.op (.copy 7 2))
          (.seq (.op (.copy 8 6))
            (.seq (.op (.copy 6 1))
              (.seq (writeGDPatBodyCode.rename patBodyMap)
                (.seq (.op (.bin .sub 4 8 3))
                  (.seq (.op (.const 5 1))
                    (.seq (.op (.bin .sub 5 4 5))
                          (.op (.store 3 5)))))))))))

theorem writeGDPatCode_isRandFree : writeGDPatCode.IsRandFree := by
  simp [writeGDPatCode, Code.IsRandFree, code_isRandFree_rename, writeGDPatBodyCode_isRandFree]

theorem writeGDPatCode_noWidth : ¬writeGDPatCode.ReadsWidth := by
  simp [writeGDPatCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeGDPatBodyCode_noWidth]

theorem writeGDPatCode_exec {n : ℕ} (S : List (Fin n)) {w tupleBase dstBase : ℕ} {x : Data 17}
    (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = tupleBase)
    (hr2 : x.regs 2 = S.length) (hr3 : x.regs 3 = dstBase)
    (hS : MemHolds x.mem tupleBase (S.map Fin.val))
    (hdisj : MemDisjoint tupleBase S.length dstBase (encWordNat (gdCliquePattern n S)).length)
    (hfit : Fits w
      (max (tupleBase + S.length) (dstBase + (encWordNat (gdCliquePattern n S)).length) + n + 4)) :
    ∃ y, ExecWithin w writeGDPatCode x y ((S.length + 1) * (7 * n + 26) + 22) ∧
      y.regs 4 = (encWordNat (gdCliquePattern n S)).length ∧
      MemHolds y.mem dstBase (encWordNat (gdCliquePattern n S)) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (encWordNat (gdCliquePattern n S)).length) →
        y.mem a = x.mem a) := by
  set plen := (gdCliquePattern n S).length
  have hwl : (encWordNat (gdCliquePattern n S)).length = plen + 1 := rfl
  have hfit_dst : Fits w (dstBase + (plen + 1) + n + 4) := by
    have h1 := le_max_right (tupleBase + S.length)
      (dstBase + (encWordNat (gdCliquePattern n S)).length)
    rw [hwl] at h1
    exact hfit.of_le (by omega)
  have hfit1 : Fits w 1 := hfit_dst.of_le (by omega)
  have hfit_d1 : Fits w (dstBase + 1) := hfit_dst.of_le (by omega)
  apply WP.exists_execWithin
  unfold writeGDPatCode
  wram_exec [hr0, hr1, hr2, hr3]
  apply WP.name; intro x1 hx1
  have hdisj_body : MemDisjoint tupleBase S.length (dstBase + 1) plen := by
    rw [hwl] at hdisj
    rcases hdisj with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hfit_body : Fits w (max (tupleBase + S.length) (dstBase + 1 + plen) + n + 4) := by
    have h1 := le_max_left (tupleBase + S.length)
      (dstBase + (encWordNat (gdCliquePattern n S)).length)
    have h2 := le_max_right (tupleBase + S.length)
      (dstBase + (encWordNat (gdCliquePattern n S)).length)
    rw [hwl] at h1 h2
    have h3 : max (tupleBase + S.length) (dstBase + 1 + plen) ≤
        max (tupleBase + S.length) (dstBase + (plen + 1)) :=
      max_le (by omega) (by omega)
    exact hfit.of_le (by rw [hwl]; omega)
  obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
    ExecWithin.rename_post patBodyMap_inj
      (writeGDPatBodyCode_exec S (w := w) (tupleBase := tupleBase) (cur := dstBase + 1)
        (x := x1.comap patBodyMap)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by simpa [Data.comap_mem, hx1] using hS)
        hdisj_body hfit_body)
  obtain ⟨_, _, _, hx2_8, hx2_mem, hx2_mfr⟩ := hx2_post
  have hx2_3 : x2.regs 3 = dstBase := by
    rw [hx2_fr 3 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr3]
  have hx2_8' : x2.regs 8 = dstBase + 1 + plen := by simpa [patBodyMap, plen] using hx2_8
  have hx2_mfr' : ∀ a, ¬(dstBase + 1 ≤ a ∧ a < dstBase + 1 + plen) → x2.mem a = x.mem a := by
    intro a ha; simpa [Data.comap_mem, hx1] using hx2_mfr a ha
  have hfit_sub1 : Fits w (dstBase + 1 + plen - dstBase) := hfit_dst.of_le (by omega)
  have hfit_sub2 : Fits w (dstBase + 1 + plen - dstBase - 1) := hfit_dst.of_le (by omega)
  refine WP.of_execWithin hx2_exec ?_
  wram_exec [hx2_3, hx2_8']
  refine ⟨by wram_simp; rw [hwl]; omega, ?_, ?_⟩
  · intro t ht
    cases t with
    | zero =>
      simp only [Data.write_mem, Nat.add_zero, Function.update_self, encWordNat_eq,
        List.getElem_cons_zero]
      omega
    | succ t' =>
      simp only [encWordNat_length] at ht
      simp only [Data.write_mem, encWordNat_eq, List.getElem_cons_succ]
      rw [Function.update_of_ne (by omega)]
      have heq : dstBase + (t' + 1) = dstBase + 1 + t' := by omega
      rw [heq]
      exact hx2_mem t' (by omega)
  · intro a ha
    simp only [encWordNat_length] at ha
    simp only [Data.write_mem]
    rw [Function.update_of_ne (by omega)]
    exact hx2_mfr' a (by omega)

/-- `writeEDPatCode`: writes `encWordNat (edCliquePattern n S)` at `r3`, setting `r4 = outLen`
(17 regs).
- `r0 = n`, `r1 = tupleBase`, `r2 = r`, `r3 = dstBase`, `r4 = outLen`, `r5..r16 = body bank`. -/
def writeEDPatCode : Code .standard 17 :=
  .seq (.op (.const 5 1))
    (.seq (.op (.bin .add 8 3 5))
      (.seq (.op (.bin .add 9 0 5))
        (.seq (.op (.store 8 9))
          (.seq (.op (.bin .add 8 8 5))
            (.seq (.op (.copy 5 0))
              (.seq (.op (.copy 6 1))
                (.seq (.op (.copy 7 2))
                  (.seq (writeGDPatBodyCode.rename patBodyMap)
                    (.seq (.op (.const 5 1))
                      (.seq (.op (.bin .add 9 0 5))
                        (.seq (.op (.store 8 9))
                          (.seq (.op (.bin .add 8 8 5))
                            (.seq (.op (.const 6 2))
                              (.seq (.op (.bin .add 10 0 6))
                                (.seq (.op (.store 8 10))
                                  (.seq (.op (.bin .add 8 8 5))
                                    (.seq (.op (.store 8 9))
                                      (.seq (.op (.bin .add 8 8 5))
                                        (.seq (.op (.copy 5 0))
                                          (.seq (.op (.copy 6 1))
                                            (.seq (.op (.copy 7 2))
                                              (.seq (writeGDPatBodyCode.rename patBodyMap)
                                                (.seq (.op (.const 5 1))
                                                  (.seq (.op (.bin .add 9 0 5))
                                                    (.seq (.op (.store 8 9))
                                                      (.seq (.op (.bin .add 8 8 5))
                                                        (.seq (.op (.bin .sub 4 8 3))
                                                          (.seq (.op (.bin .sub 6 4 5))
                                                            (.op (.store 3 6)))
                                                        )))))))))))))))))))))))))))

theorem writeEDPatCode_isRandFree : writeEDPatCode.IsRandFree := by
  simp [writeEDPatCode, Code.IsRandFree, code_isRandFree_rename, writeGDPatBodyCode_isRandFree]

theorem writeEDPatCode_noWidth : ¬writeEDPatCode.ReadsWidth := by
  simp [writeEDPatCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeGDPatBodyCode_noWidth]

theorem writeEDPatCode_exec {n : ℕ} (S : List (Fin n)) {w tupleBase dstBase : ℕ} {x : Data 17}
    (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = tupleBase)
    (hr2 : x.regs 2 = S.length) (hr3 : x.regs 3 = dstBase)
    (hS : MemHolds x.mem tupleBase (S.map Fin.val))
    (hdisj : MemDisjoint tupleBase S.length dstBase (encWordNat (edCliquePattern n S)).length)
    (hfit : Fits w
      (max (tupleBase + S.length) (dstBase + (encWordNat (edCliquePattern n S)).length) + n + 4)) :
    ∃ y, ExecWithin w writeEDPatCode x y (2 * ((S.length + 1) * (7 * n + 26) + 10) + 32) ∧
      y.regs 4 = (encWordNat (edCliquePattern n S)).length ∧
      MemHolds y.mem dstBase (encWordNat (edCliquePattern n S)) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + (encWordNat (edCliquePattern n S)).length) →
        y.mem a = x.mem a) := by
  set p := gdCliquePattern n S
  have hed_eq : edCliquePattern n S = [n + 1] ++ p ++ [n + 1, n + 2, n + 1] ++ p ++ [n + 1] := by
    simp [edCliquePattern_eq, p, List.append_assoc]
  have hed_len : (edCliquePattern n S).length = 2 * p.length + 5 := by
    rw [hed_eq]; simp; omega
  have hwl : (encWordNat (edCliquePattern n S)).length = 2 * p.length + 6 := by
    rw [encWordNat_length, hed_len]
  have hfit_dst : Fits w (dstBase + (2 * p.length + 6) + n + 4) := by
    have h1 := le_max_right (tupleBase + S.length)
      (dstBase + (encWordNat (edCliquePattern n S)).length)
    rw [hwl] at h1
    exact hfit.of_le (by omega)
  have hfit1 : Fits w 1 := hfit_dst.of_le (by omega)
  have hfit2 : Fits w 2 := hfit_dst.of_le (by omega)
  have hfit_n1 : Fits w (n + 1) := hfit_dst.of_le (by omega)
  have hfit_n2 : Fits w (n + 2) := hfit_dst.of_le (by omega)
  have hfit_d1 : Fits w (dstBase + 1) := hfit_dst.of_le (by omega)
  have hfit_d2 : Fits w (dstBase + 1 + 1) := hfit_dst.of_le (by omega)
  apply WP.exists_execWithin
  unfold writeEDPatCode
  wram_exec [hr0, hr1, hr2, hr3]
  apply WP.name; intro x1 hx1
  have hx1_mem : x1.mem = Function.update x.mem (dstBase + 1) (n + 1) := by
    rw [hx1]; simp [Data.set_mem, Data.write_mem]
  have hdisj1 : MemDisjoint tupleBase S.length (dstBase + 2) p.length := by
    have hd := hdisj; rw [hwl] at hd
    rcases hd with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hS1 : MemHolds x1.mem tupleBase (S.map Fin.val) := by
    refine hS.of_eq_on fun a ha1 ha2 ↦ ?_
    have hnot := hdisj.not_mem_right ⟨ha1, by simpa using ha2⟩
    rw [hwl] at hnot
    rw [hx1_mem, Function.update_of_ne (by omega)]
  have hfit_body1 : Fits w (max (tupleBase + S.length) (dstBase + 2 + p.length) + n + 4) := by
    have h1 := le_max_left (tupleBase + S.length)
      (dstBase + (encWordNat (edCliquePattern n S)).length)
    have h2 := le_max_right (tupleBase + S.length)
      (dstBase + (encWordNat (edCliquePattern n S)).length)
    rw [hwl] at h1 h2
    have h3 : max (tupleBase + S.length) (dstBase + 2 + p.length) ≤
        max (tupleBase + S.length) (dstBase + (2 * p.length + 6)) :=
      max_le (by omega) (by omega)
    exact hfit.of_le (by rw [hwl]; omega)
  obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
    ExecWithin.rename_post patBodyMap_inj
      (writeGDPatBodyCode_exec S (w := w) (tupleBase := tupleBase) (cur := dstBase + 2)
        (x := x1.comap patBodyMap)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by simpa [Data.comap_mem] using hS1) hdisj1 hfit_body1)
  obtain ⟨_, _, _, hx2_8, hx2_mem, hx2_mfr⟩ := hx2_post
  have hx2_0 : x2.regs 0 = n := by
    rw [hx2_fr 0 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr0]
  have hx2_1 : x2.regs 1 = tupleBase := by
    rw [hx2_fr 1 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr1]
  have hx2_2 : x2.regs 2 = S.length := by
    rw [hx2_fr 2 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr2]
  have hx2_3 : x2.regs 3 = dstBase := by
    rw [hx2_fr 3 (offsetMap_ne (by omega) (by decide)), hx1]; wram_simp [hr3]
  have hx2_8' : x2.regs 8 = dstBase + 2 + p.length := by simpa [patBodyMap, p] using hx2_8
  have hx2_mfr' : ∀ a, ¬(dstBase + 2 ≤ a ∧ a < dstBase + 2 + p.length) → x2.mem a = x1.mem a := by
    intro a ha; simpa [Data.comap_mem] using hx2_mfr a ha
  have hfit_m1 : Fits w (dstBase + 2 + p.length + 1) := hfit_dst.of_le (by omega)
  have hfit_m2 : Fits w (dstBase + 2 + p.length + 1 + 1) := hfit_dst.of_le (by omega)
  have hfit_m3 : Fits w (dstBase + 2 + p.length + 1 + 1 + 1) := hfit_dst.of_le (by omega)
  refine WP.of_execWithin hx2_exec ?_
  wram_exec [hx2_0, hx2_1, hx2_2, hx2_3, hx2_8']
  apply WP.name; intro x3 hx3
  have hx3_mem : x3.mem =
      Function.update (Function.update (Function.update x2.mem (dstBase + 2 + p.length) (n + 1))
        (dstBase + 2 + p.length + 1) (n + 2)) (dstBase + 2 + p.length + 1 + 1) (n + 1) := by
    rw [hx3]; simp [Data.set_mem, Data.write_mem]
  have hdisj2 : MemDisjoint tupleBase S.length (dstBase + 5 + p.length) p.length := by
    have hd := hdisj; rw [hwl] at hd
    rcases hd with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hS3 : MemHolds x3.mem tupleBase (S.map Fin.val) := by
    refine hS1.of_eq_on fun a ha1 ha2 ↦ ?_
    have hnot := hdisj.not_mem_right ⟨ha1, by simpa using ha2⟩
    rw [hwl] at hnot
    rw [hx3_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hx2_mfr' a (by omega)]
  have hfit_body2 : Fits w
      (max (tupleBase + S.length) (dstBase + 5 + p.length + p.length) + n + 4) := by
    have h1 := le_max_left (tupleBase + S.length)
      (dstBase + (encWordNat (edCliquePattern n S)).length)
    have h2 := le_max_right (tupleBase + S.length)
      (dstBase + (encWordNat (edCliquePattern n S)).length)
    rw [hwl] at h1 h2
    have h3 : max (tupleBase + S.length) (dstBase + 5 + p.length + p.length) ≤
        max (tupleBase + S.length) (dstBase + (2 * p.length + 6)) :=
      max_le (by omega) (by omega)
    exact hfit.of_le (by rw [hwl]; omega)
  obtain ⟨x4, hx4_exec, hx4_post, hx4_fr⟩ :=
    ExecWithin.rename_post patBodyMap_inj
      (writeGDPatBodyCode_exec S (w := w) (tupleBase := tupleBase) (cur := dstBase + 5 + p.length)
        (x := x3.comap patBodyMap)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp; omega)
        (by simpa [Data.comap_mem] using hS3) hdisj2 hfit_body2)
  obtain ⟨_, _, _, hx4_8, hx4_mem, hx4_mfr⟩ := hx4_post
  have hx4_0 : x4.regs 0 = n := by
    rw [hx4_fr 0 (offsetMap_ne (by omega) (by decide)), hx3]; wram_simp [hx2_0]
  have hx4_3 : x4.regs 3 = dstBase := by
    rw [hx4_fr 3 (offsetMap_ne (by omega) (by decide)), hx3]; wram_simp [hx2_3]
  have hx4_8' : x4.regs 8 = dstBase + 5 + p.length + p.length := by
    simpa [patBodyMap, p] using hx4_8
  have hx4_mfr' : ∀ a, ¬(dstBase + 5 + p.length ≤ a ∧ a < dstBase + 5 + p.length + p.length) →
      x4.mem a = x3.mem a := by
    intro a ha; simpa [Data.comap_mem] using hx4_mfr a ha
  have hfit_e1 : Fits w (dstBase + 5 + p.length + p.length + 1) := hfit_dst.of_le (by omega)
  have hfit_sub1 : Fits w (dstBase + 5 + p.length + p.length + 1 - dstBase) :=
    hfit_dst.of_le (by omega)
  have hfit_sub2 : Fits w (dstBase + 5 + p.length + p.length + 1 - dstBase - 1) :=
    hfit_dst.of_le (by omega)
  refine WP.of_execWithin hx4_exec ?_
  wram_exec [hx4_0, hx4_3, hx4_8']
  refine ⟨by wram_simp; rw [hwl]; omega, ?_, ?_⟩
  · have hval_eq : dstBase + 5 + p.length + p.length + 1 - dstBase - 1 = 2 * p.length + 5 := by
      omega
    intro t ht
    simp only [Data.set_mem, Data.write_mem, hval_eq]
    simp only [encWordNat_eq, hed_eq, List.cons_append, List.nil_append, List.append_assoc] at ht ⊢
    cases t with
    | zero =>
      simp; omega
    | succ t' =>
      rw [Function.update_of_ne (by omega)]
      simp only [List.getElem_cons_succ]
      cases t' with
      | zero =>
        rw [Function.update_of_ne (by omega), hx4_mfr' _ (by omega), hx3_mem,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hx2_mfr' _ (by omega), hx1_mem, Function.update_self]
        rfl
      | succ t'' =>
        simp only [List.getElem_cons_succ]
        by_cases h1 : t'' < p.length
        · rw [Function.update_of_ne (by omega), hx4_mfr' _ (by omega), hx3_mem,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), List.getElem_append_left h1]
          have heq : dstBase + (t'' + 1 + 1) = dstBase + 2 + t'' := by omega
          rw [heq]; exact hx2_mem t'' h1
        · rw [List.getElem_append_right (by omega)]
          by_cases h2 : t'' = p.length
          · subst h2
            rw [Function.update_of_ne (by omega), hx4_mfr' _ (by omega), hx3_mem,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            have heq : dstBase + (p.length + 1 + 1) = dstBase + 2 + p.length := by omega
            rw [heq, Function.update_self]; simp
          · by_cases h3 : t'' = p.length + 1
            · subst h3
              rw [Function.update_of_ne (by omega), hx4_mfr' _ (by omega), hx3_mem,
                Function.update_of_ne (by omega)]
              have heq : dstBase + (p.length + 1 + 1 + 1) = dstBase + 2 + p.length + 1 := by omega
              rw [heq, Function.update_self]; simp
            · by_cases h4 : t'' = p.length + 2
              · subst h4
                rw [Function.update_of_ne (by omega), hx4_mfr' _ (by omega), hx3_mem]
                have heq : dstBase + (p.length + 2 + 1 + 1) = dstBase + 2 + p.length + 1 + 1 := by
                  omega
                rw [heq, Function.update_self]; simp
              · by_cases h5 : t'' < 2 * p.length + 3
                · rw [Function.update_of_ne (by omega)]
                  have hstep : ∀ (a b c : ℕ) (l : List ℕ) (k : ℕ) (hk : 3 ≤ k)
                      (hk' : k < (a :: b :: c :: l).length),
                      (a :: b :: c :: l)[k]'hk' = l[k - 3]'(by simp at hk'; omega) := by
                    intro a b c l k hk hk'
                    rcases k with _ | _ | _ | k
                    · omega
                    · omega
                    · omega
                    · simp
                  rw [hstep _ _ _ _ _ (by omega), List.getElem_append_left (by omega)]
                  have heq : dstBase + (t'' + 1 + 1) =
                      dstBase + 5 + p.length + (t'' - p.length - 3) := by omega
                  rw [heq]; exact hx4_mem (t'' - p.length - 3)
                    (by change t'' - p.length - 3 < p.length; omega)
                · have hlast : t'' = 2 * p.length + 3 := by
                    simp only [List.length_cons, List.length_append, List.length_nil] at ht
                    omega
                  subst hlast
                  have heq : dstBase + (2 * p.length + 3 + 1 + 1) =
                      dstBase + 5 + p.length + p.length := by omega
                  rw [heq, Function.update_self]
                  have hidx1 : 2 * p.length + 3 - p.length = p.length + 3 := by omega
                  simp only [hidx1, List.getElem_cons_succ]
                  rw [List.getElem_append_right (le_refl _)]
                  simp only [Nat.sub_self, List.getElem_cons_zero]
  · intro a ha
    simp only [encWordNat_length, hed_len] at ha
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hx4_mfr' a (by omega), hx3_mem, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hx2_mfr' a (by omega), hx1_mem, Function.update_of_ne (by omega)]

end Papers.arxiv_2607_08566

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

public import Papers.arxiv_2607_08566.CliquePatBuilders
public import Papers.arxiv_2607_08566.CliqueTextBuilders
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith

/-!
# Section 4.2: Host Word-RAM Subroutines for the ED-String Indexing Lower Bound

This module factors the concrete `Code .standard 50` host subroutines used in the proof of
**Theorem 14** (`main.tex:441-450`):

* `edSetupPrefixCode`: reads `n = mem[inBase]`, lays out disjoint buffers for tuple unpacking,
  pattern construction, query output, text construction, index storage, and query workspace,
  builds `encEDStringNat (edCliqueText G k)`, and initializes `total = n^(k - 2)`, `iter = 0`,
  `found = 0`.
* `edBodyPreCode`: unpacks `iter` into `tupleBase`, tests whether the `(k - 2)`-tuple is a clique,
  and if so constructs `encWordNat (edCliquePattern n S)` at `patBase`.

## Main definitions

* `Papers.arxiv_2607_08566.edTupleFin`: base-`n` vertex tuple decoder.
* `Papers.arxiv_2607_08566.edSetupPrefixCode`, `Papers.arxiv_2607_08566.edBodyPreCode`:
  concrete host Word-RAM subroutines.

## Main results

* `Papers.arxiv_2607_08566.edSetupPrefixCode_exec`,
  `Papers.arxiv_2607_08566.edBodyPreCode_exec`: exact execution, memory framing, and step bounds.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-! ### 1. Register-renaming maps and host subroutines (`Code .standard 50`) -/

private def edHostPowMap : Fin 5 → Fin 50 := fun i ↦ ⟨i.val + 16, by omega⟩
private def edHostUnpackMap : Fin 8 → Fin 50 := fun i ↦ ⟨i.val + 16, by omega⟩
private def edHostCheckMap : Fin 10 → Fin 50 := fun i ↦ ⟨i.val + 16, by omega⟩
private def edHostPatMap : Fin 17 → Fin 50 := fun i ↦ ⟨i.val + 16, by omega⟩
private def edHostTextMap : Fin 30 → Fin 50 := fun i ↦ ⟨i.val + 16, by omega⟩

private theorem edHostPowMap_inj : Function.Injective edHostPowMap := fun _ _ h ↦
  Fin.ext (by simpa [edHostPowMap] using congrArg Fin.val h)

private theorem edHostUnpackMap_inj : Function.Injective edHostUnpackMap := fun _ _ h ↦
  Fin.ext (by simpa [edHostUnpackMap] using congrArg Fin.val h)

private theorem edHostCheckMap_inj : Function.Injective edHostCheckMap := fun _ _ h ↦
  Fin.ext (by simpa [edHostCheckMap] using congrArg Fin.val h)

private theorem edHostPatMap_inj : Function.Injective edHostPatMap := fun _ _ h ↦
  Fin.ext (by simpa [edHostPatMap] using congrArg Fin.val h)

private theorem edHostTextMap_inj : Function.Injective edHostTextMap := fun _ _ h ↦
  Fin.ext (by simpa [edHostTextMap] using congrArg Fin.val h)

/-- Length-`r` list of vertices `Fin n` decoded from base-`n` integer `iter`. -/
@[expose] def edTupleFin (n r iter : ℕ) (hn : 0 < n) : List (Fin n) :=
  (List.finRange r).map fun j ↦ ⟨(iter / n ^ j.val) % n, Nat.mod_lt _ hn⟩

/-- Explicit mapped-`finRange` form of `edTupleFin`. -/
theorem edTupleFin_eq (n r iter : ℕ) (hn : 0 < n) :
    edTupleFin n r iter hn =
      (List.finRange r).map fun j ↦ ⟨(iter / n ^ j.val) % n, Nat.mod_lt _ hn⟩ := rfl

/-- `edTupleFin n r iter hn` has length `r`. -/
theorem edTupleFin_length (n r iter : ℕ) (hn : 0 < n) :
    (edTupleFin n r iter hn).length = r := by
  simp [edTupleFin]

/-- Mapping `Fin.val` over `edTupleFin` recovers `tupleOfIter`. -/
theorem edTupleFin_map_val (n r iter : ℕ) (hn : 0 < n) :
    (edTupleFin n r iter hn).map Fin.val = tupleOfIter n r iter := by
  apply List.ext_getElem
  · simp [edTupleFin, tupleOfIter_eq]
  · intro j hj₁ hj₂
    simp [edTupleFin, tupleOfIter_eq]

/-- Concrete host setup routine (`Code .standard 50`): reads `n = mem[inBase]`, lays out disjoint
buffers `tupleBase`, `patBase`, `outBase`, `textBase`, builds `encEDStringNat (edCliqueText G k)`
at `textBase`, sets `idxBase = textBase + textLen`, `qWorkBase = idxBase + cap`,
`total = n^(k - 2)`, `iter = 0`, `found = 0`, `r13 = k - 2`, and `r14 = textLen`. -/
def edSetupPrefixCode (k spaceCoeff spaceExp : ℕ) : Code .standard 50 :=
  .seq (.op (.copy 8 0))
  (.seq (.op (.load 3 8))
  (.seq (.op (.const 13 (k - 2)))
  (.seq (.op (.bin .add 4 2 13))
  (.seq (.op (.const 14 (k - 1)))
  (.seq (.op (.bin .mul 14 14 3))
  (.seq (.op (.const 15 (3 * (k - 2))))
  (.seq (.op (.bin .add 14 14 15))
  (.seq (.op (.bin .add 14 14 14))
  (.seq (.op (.const 15 6))
  (.seq (.op (.bin .add 14 14 15))
  (.seq (.op (.bin .add 5 4 14))
  (.seq (.op (.const 15 1))
  (.seq (.op (.bin .add 6 5 15))
  (.seq (.op (.copy 16 8))
  (.seq (.op (.copy 17 6))
  (.seq ((writeEDCliqueTextCode k).rename edHostTextMap)
  (.seq (.op (.bin .add 7 6 18))
  (.seq (.op (.const 15 1))
  (.seq (.op (.bin .add 16 3 15))
  (.seq (.op (.const 17 spaceExp))
  (.seq (powCode.rename edHostPowMap)
  (.seq (.op (.const 14 spaceCoeff))
  (.seq (.op (.bin .mul 14 14 18))
  (.seq (.op (.bin .add 9 7 14))
  (.seq (.op (.copy 16 3))
  (.seq (.op (.copy 17 13))
  (.seq (powCode.rename edHostPowMap)
  (.seq (.op (.copy 10 18))
  (.seq (.op (.const 11 0))
  (.seq (.op (.const 12 0))
        (.op (.bin .sub 14 7 6))))))))))))))))))))))))))))))))

/-- `edSetupPrefixCode` is randomness-free. -/
theorem edSetupPrefixCode_isRandFree (k sc se : ℕ) :
    (edSetupPrefixCode k sc se).IsRandFree := by
  simp [edSetupPrefixCode, Code.IsRandFree, code_isRandFree_rename,
    writeEDCliqueTextCode_isRandFree, powCode_isRandFree]

/-- `edSetupPrefixCode` does not read the machine word width. -/
theorem edSetupPrefixCode_noWidth (k sc se : ℕ) :
    ¬(edSetupPrefixCode k sc se).ReadsWidth := by
  simp [edSetupPrefixCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeEDCliqueTextCode_noWidth, powCode_noWidth]

/-- Concrete host per-iteration prefix (`Code .standard 50`): unpacks `iter` into `tupleBase`,
checks if it is a `(k - 2)`-clique (`r14 = ok ∈ {0, 1}`), and if `ok = 1`, writes
`encWordNat (edCliquePattern n S)` at `patBase` with length in `r15`. -/
def edBodyPreCode : Code .standard 50 :=
  .seq (.op (.copy 16 11))
  (.seq (.op (.copy 17 3))
  (.seq (.op (.copy 18 2))
  (.seq (.op (.copy 19 13))
  (.seq (unpackTupleCode.rename edHostUnpackMap)
  (.seq (.op (.copy 16 8))
  (.seq (.op (.copy 17 3))
  (.seq (.op (.copy 18 2))
  (.seq (.op (.copy 19 13))
  (.seq (checkTupleCliqueCode.rename edHostCheckMap)
  (.seq (.op (.copy 14 20))
  (.seq (.op (.const 15 1))
  (.branch (.eq 14 15)
    (.seq (.op (.copy 16 3))
    (.seq (.op (.copy 17 2))
    (.seq (.op (.copy 18 13))
    (.seq (.op (.copy 19 4))
    (.seq (writeEDPatCode.rename edHostPatMap)
          (.op (.copy 15 20)))))))
    (.op (.copy 15 15))))))))))))))

/-- `edBodyPreCode` is randomness-free. -/
theorem edBodyPreCode_isRandFree : edBodyPreCode.IsRandFree := by
  simp [edBodyPreCode, Code.IsRandFree, code_isRandFree_rename, unpackTupleCode_isRandFree,
    checkTupleCliqueCode_isRandFree, writeEDPatCode_isRandFree]

/-- `edBodyPreCode` does not read the machine word width. -/
theorem edBodyPreCode_noWidth : ¬edBodyPreCode.ReadsWidth := by
  simp [edBodyPreCode, Code.ReadsWidth, Op.ReadsWidth, code_readsWidth_rename,
    unpackTupleCode_noWidth, checkTupleCliqueCode_noWidth, writeEDPatCode_noWidth]

/-! ### 2. Execution proofs for `edSetupPrefixCode` and `edBodyPreCode` -/

/-- Exact execution, memory framing, and step bound for `edSetupPrefixCode`. -/
theorem edSetupPrefixCode_exec (G : GraphInput)
    {k spaceCoeff spaceExp w inBase workBase : ℕ}
    (hk : 2 ≤ k) (hsc : 1 ≤ spaceCoeff) {x : Data 50}
    (hr0 : x.regs 0 = inBase) (hr2 : x.regs 2 = workBase)
    (hG : MemHolds x.mem inBase G.enc) (hin : inBase + G.enc.length ≤ workBase)
    (hfit : Fits w (workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6) + 1 +
      (encEDStringNat (edCliqueText G.toSimpleGraph k)).length +
      spaceCoeff * (G.dim + 1) ^ spaceExp + G.dim ^ (k - 2) +
      2 * G.dim + 3 * k + spaceCoeff + spaceExp + 20)) :
    let patSpace := 2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6
    let textBase := workBase + (k - 2) + patSpace + 1
    let textLen := (encEDStringNat (edCliqueText G.toSimpleGraph k)).length
    let idxBase := textBase + textLen
    let qWorkBase := idxBase + spaceCoeff * (G.dim + 1) ^ spaceExp
    ∃ y, ExecWithin w (edSetupPrefixCode k spaceCoeff spaceExp) x y
        (30 * (k + 1) * (G.dim + 1) ^ 3 + 100 * (k + 1) * (G.dim + 1) ^ 2 +
          80 * (k + 1) + 4 * spaceExp + 4 * k + 120) ∧
      y.regs 2 = workBase ∧ y.regs 3 = G.dim ∧ y.regs 4 = workBase + (k - 2) ∧
      y.regs 5 = workBase + (k - 2) + patSpace ∧ y.regs 6 = textBase ∧
      y.regs 7 = idxBase ∧ y.regs 8 = inBase ∧ y.regs 9 = qWorkBase ∧
      y.regs 10 = G.dim ^ (k - 2) ∧ y.regs 11 = 0 ∧ y.regs 12 = 0 ∧
      y.regs 13 = k - 2 ∧ y.regs 14 = textLen ∧
      MemHolds y.mem textBase (encEDStringNat (edCliqueText G.toSimpleGraph k)) ∧
      (∀ a, ¬(textBase ≤ a ∧ a < idxBase) → y.mem a = x.mem a) := by
  set n := G.dim
  set T := edCliqueText G.toSimpleGraph k
  set patSpace := 2 * ((k - 1) * n + 3 * (k - 2)) + 6
  set patBase := workBase + (k - 2)
  set outBase := patBase + patSpace
  set textBase := outBase + 1
  set textLen := (encEDStringNat T).length
  set idxBase := textBase + textLen
  set cap := spaceCoeff * (n + 1) ^ spaceExp
  set qWorkBase := idxBase + cap
  have hm0 : x.mem inBase = n := by
    have h0 := hG 0 (by rw [GraphInput.enc_length]; omega)
    rw [Nat.add_zero, GraphInput.enc_getElem_zero] at h0; exact h0
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit6 : Fits w 6 := hfit.of_le (by omega)
  have hfit_r : Fits w (k - 2) := hfit.of_le (by omega)
  have hfit_k1 : Fits w (k - 1) := hfit.of_le (by omega)
  have hfit_3r : Fits w (3 * (k - 2)) := hfit.of_le (by omega)
  have hfit_k1n : Fits w ((k - 1) * n) := hfit.of_le (by omega)
  have hfit_half : Fits w ((k - 1) * n + 3 * (k - 2)) := hfit.of_le (by omega)
  have hfit_2half : Fits w (((k - 1) * n + 3 * (k - 2)) + ((k - 1) * n + 3 * (k - 2))) :=
    hfit.of_le (by omega)
  have hfit_ps : Fits w patSpace := hfit.of_le (by omega)
  have hfit_pb : Fits w patBase := hfit.of_le (by omega)
  have hfit_ob : Fits w outBase := hfit.of_le (by omega)
  have hfit_tb : Fits w textBase := hfit.of_le (by omega)
  have hfit_ib : Fits w idxBase := hfit.of_le (by omega)
  have hfit_se : Fits w spaceExp := hfit.of_le (by omega)
  have hfit_sc : Fits w spaceCoeff := hfit.of_le (by omega)
  have hfit_n1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hfit_cap : Fits w cap := hfit.of_le (by omega)
  have hfit_qw : Fits w qWorkBase := hfit.of_le (by omega)
  have hfit_sub : Fits w (idxBase - textBase) := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold edSetupPrefixCode
  wram_exec [hr0, hr2, hm0]
  apply WP.name; intro x1 hx1
  have hdisj_txt : MemDisjoint inBase G.enc.length textBase textLen := Or.inl (by omega)
  have hfit_txt : Fits w (max (inBase + G.enc.length) (textBase + textLen) + 2 * n + 2 * k + 12) :=
    hfit.of_le (by
      have := le_max_left (inBase + G.enc.length) (textBase + textLen)
      have := le_max_right (inBase + G.enc.length) (textBase + textLen)
      omega)
  obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
    ExecWithin.rename_post edHostTextMap_inj
      (writeEDCliqueTextCode_exec G hk (w := w) (inBase := inBase) (dstBase := textBase)
        (x := x1.comap edHostTextMap)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp; omega)
        (by simpa [Data.comap_mem, hx1] using hG) hdisj_txt hfit_txt)
  obtain ⟨hx2_18, hx2_mem, hx2_mfr⟩ := hx2_post
  have hx2_r : ∀ i : Fin 50, i.val < 16 → x2.regs i = x1.regs i := fun i hi ↦
    hx2_fr i (offsetMap_ne (by omega) hi)
  have hx2_2 : x2.regs 2 = workBase := by rw [hx2_r 2 (by decide), hx1]; wram_simp [hr2]
  have hx2_3 : x2.regs 3 = n := by rw [hx2_r 3 (by decide), hx1]; wram_simp
  have hx2_4 : x2.regs 4 = patBase := by rw [hx2_r 4 (by decide), hx1]; wram_simp; rfl
  have hx2_5 : x2.regs 5 = outBase := by rw [hx2_r 5 (by decide), hx1]; wram_simp; omega
  have hx2_6 : x2.regs 6 = textBase := by rw [hx2_r 6 (by decide), hx1]; wram_simp; omega
  have hx2_8 : x2.regs 8 = inBase := by rw [hx2_r 8 (by decide), hx1]; wram_simp
  have hx2_13 : x2.regs 13 = k - 2 := by rw [hx2_r 13 (by decide), hx1]; wram_simp
  have hx2_18' : x2.regs 18 = textLen := by simpa [edHostTextMap, textLen, T] using hx2_18
  have hx2_mfr' : ∀ a, ¬(textBase ≤ a ∧ a < idxBase) → x2.mem a = x.mem a := fun a ha ↦ by
    have hm1 : x1.mem = x.mem := by rw [hx1]; rfl
    simpa [Data.comap_mem, hm1, idxBase, textLen, T] using
      hx2_mfr a (by simpa [idxBase, textLen, T] using ha)
  refine WP.of_execWithin hx2_exec ?_
  wram_exec [hx2_2, hx2_3, hx2_4, hx2_5, hx2_6, hx2_8, hx2_13, hx2_18']
  apply WP.name; intro x3 hx3
  have hfit_pow1 : Fits w (max ((n + 1) ^ spaceExp) spaceExp + 1) := by
    have hpow_le : (n + 1) ^ spaceExp ≤ cap := by
      simpa [cap] using Nat.mul_le_mul_right ((n + 1) ^ spaceExp) hsc
    have := le_max_left ((n + 1) ^ spaceExp) spaceExp
    have := le_max_right ((n + 1) ^ spaceExp) spaceExp
    exact hfit.of_le (by omega)
  obtain ⟨x4, hx4_exec, hx4_post, hx4_fr⟩ :=
    ExecWithin.rename_post edHostPowMap_inj
      (powCode_exec (w := w) (base := n + 1) (exp := spaceExp) (x := x3.comap edHostPowMap)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp) hfit_pow1)
  obtain ⟨_, _, hx4_18, hx4_mem⟩ := hx4_post
  have hx4_r : ∀ i : Fin 50, i.val < 16 → x4.regs i = x3.regs i := fun i hi ↦
    hx4_fr i (offsetMap_ne (by omega) hi)
  have hx4_2 : x4.regs 2 = workBase := by rw [hx4_r 2 (by decide), hx3]; wram_simp [hx2_2]
  have hx4_3 : x4.regs 3 = n := by rw [hx4_r 3 (by decide), hx3]; wram_simp [hx2_3]
  have hx4_4 : x4.regs 4 = patBase := by rw [hx4_r 4 (by decide), hx3]; wram_simp [hx2_4]
  have hx4_5 : x4.regs 5 = outBase := by rw [hx4_r 5 (by decide), hx3]; wram_simp [hx2_5]
  have hx4_6 : x4.regs 6 = textBase := by rw [hx4_r 6 (by decide), hx3]; wram_simp [hx2_6]
  have hx4_7 : x4.regs 7 = idxBase := by rw [hx4_r 7 (by decide), hx3]; wram_simp; rfl
  have hx4_8 : x4.regs 8 = inBase := by rw [hx4_r 8 (by decide), hx3]; wram_simp [hx2_8]
  have hx4_13 : x4.regs 13 = k - 2 := by rw [hx4_r 13 (by decide), hx3]; wram_simp [hx2_13]
  have hx4_18' : x4.regs 18 = (n + 1) ^ spaceExp := by simpa [edHostPowMap] using hx4_18
  have hx4_mem' : x4.mem = x2.mem := by
    have hm3 : x3.mem = x2.mem := by rw [hx3]; rfl
    have hm4 : x4.mem = x3.mem := by simpa [Data.comap_mem] using hx4_mem
    rw [hm4, hm3]
  refine WP.of_execWithin hx4_exec ?_
  wram_exec [hx4_2, hx4_3, hx4_4, hx4_5, hx4_6, hx4_7, hx4_8, hx4_13, hx4_18']
  apply WP.name; intro x5 hx5
  have hfit_pow2 : Fits w (max (n ^ (k - 2)) (k - 2) + 1) := by
    have := le_max_left (n ^ (k - 2)) (k - 2)
    have := le_max_right (n ^ (k - 2)) (k - 2)
    have hnp : n ^ (k - 2) = G.dim ^ (k - 2) := rfl
    exact hfit.of_le (by omega)
  obtain ⟨x6, hx6_exec, hx6_post, hx6_fr⟩ :=
    ExecWithin.rename_post edHostPowMap_inj
      (powCode_exec (w := w) (base := n) (exp := k - 2) (x := x5.comap edHostPowMap)
        (by rw [Data.comap_regs, hx5]; wram_simp)
        (by rw [Data.comap_regs, hx5]; wram_simp) hfit_pow2)
  obtain ⟨_, _, hx6_18, hx6_mem⟩ := hx6_post
  have hx6_r : ∀ i : Fin 50, i.val < 16 → x6.regs i = x5.regs i := fun i hi ↦
    hx6_fr i (offsetMap_ne (by omega) hi)
  have hx6_2 : x6.regs 2 = workBase := by rw [hx6_r 2 (by decide), hx5]; wram_simp [hx4_2]
  have hx6_3 : x6.regs 3 = n := by rw [hx6_r 3 (by decide), hx5]; wram_simp [hx4_3]
  have hx6_4 : x6.regs 4 = patBase := by rw [hx6_r 4 (by decide), hx5]; wram_simp [hx4_4]
  have hx6_5 : x6.regs 5 = outBase := by rw [hx6_r 5 (by decide), hx5]; wram_simp [hx4_5]
  have hx6_6 : x6.regs 6 = textBase := by rw [hx6_r 6 (by decide), hx5]; wram_simp [hx4_6]
  have hx6_7 : x6.regs 7 = idxBase := by rw [hx6_r 7 (by decide), hx5]; wram_simp [hx4_7]
  have hx6_8 : x6.regs 8 = inBase := by rw [hx6_r 8 (by decide), hx5]; wram_simp [hx4_8]
  have hx6_9 : x6.regs 9 = qWorkBase := by rw [hx6_r 9 (by decide), hx5]; wram_simp; rfl
  have hx6_13 : x6.regs 13 = k - 2 := by rw [hx6_r 13 (by decide), hx5]; wram_simp [hx4_13]
  have hx6_18' : x6.regs 18 = n ^ (k - 2) := by simpa [edHostPowMap] using hx6_18
  have hx6_mem' : x6.mem = x2.mem := by
    have hm5 : x5.mem = x4.mem := by rw [hx5]; rfl
    have hm6 : x6.mem = x5.mem := by simpa [Data.comap_mem] using hx6_mem
    rw [hm6, hm5, hx4_mem']
  refine WP.of_execWithin hx6_exec ?_
  wram_exec [hx6_2, hx6_3, hx6_4, hx6_5, hx6_6, hx6_7, hx6_8, hx6_9, hx6_13, hx6_18']
  refine ⟨by wram_simp [hx6_2], by wram_simp [hx6_3]; rfl, by wram_simp [hx6_4],
    by wram_simp [hx6_5]; rfl, by wram_simp [hx6_6]; rfl, by wram_simp [hx6_7]; rfl,
    by wram_simp [hx6_8], by wram_simp [hx6_9]; rfl, by wram_simp [hx6_18']; rfl,
    by wram_simp, by wram_simp, by wram_simp [hx6_13],
    by wram_simp; exact Nat.add_sub_cancel_left textBase textLen, ?_, ?_⟩
  · simpa [Data.set_mem, hx6_mem', T] using hx2_mem
  · intro a ha
    simpa [Data.set_mem, hx6_mem'] using hx2_mfr' a ha

/-- Exact execution, memory framing, and step bound for `edBodyPreCode`. -/
theorem edBodyPreCode_exec (G : GraphInput)
    {k w inBase workBase outBase textBase idxBase qWorkBase total iter found : ℕ}
    (hk : 3 ≤ k) (hit : iter < G.dim ^ (k - 2)) {x : Data 50}
    (hr2 : x.regs 2 = workBase) (hr3 : x.regs 3 = G.dim)
    (hr4 : x.regs 4 = workBase + (k - 2)) (hr5 : x.regs 5 = outBase)
    (hr6 : x.regs 6 = textBase) (hr7 : x.regs 7 = idxBase)
    (hr8 : x.regs 8 = inBase) (hr9 : x.regs 9 = qWorkBase)
    (hr10 : x.regs 10 = total) (hr11 : x.regs 11 = iter)
    (hr12 : x.regs 12 = found) (hr13 : x.regs 13 = k - 2)
    (hG : MemHolds x.mem inBase G.enc) (hin : inBase + G.enc.length ≤ workBase)
    (hfit : Fits w (max iter (workBase + (k - 2) + (2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6)) +
      G.dim + k + 10)) :
    have hn : 0 < G.dim := by
      by_contra h
      have h0 : G.dim = 0 := by omega
      rw [h0, zero_pow (by omega)] at hit; omega
    let S := edTupleFin G.dim (k - 2) iter hn
    let patSpace := 2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6
    ∃ y, ExecWithin w edBodyPreCode x y (14 * k * G.dim + 20 * k * k + 80 * k + 100) ∧
      y.regs 2 = workBase ∧ y.regs 3 = G.dim ∧ y.regs 4 = workBase + (k - 2) ∧
      y.regs 5 = outBase ∧ y.regs 6 = textBase ∧ y.regs 7 = idxBase ∧
      y.regs 8 = inBase ∧ y.regs 9 = qWorkBase ∧ y.regs 10 = total ∧
      y.regs 11 = iter ∧ y.regs 12 = found ∧ y.regs 13 = k - 2 ∧
      y.regs 14 ≤ 1 ∧
      (y.regs 14 = 1 ↔ G.toSimpleGraph.IsNClique (k - 2) S.toFinset) ∧
      (y.regs 14 = 1 →
        y.regs 15 = (encWordNat (edCliquePattern G.dim S)).length ∧
        MemHolds y.mem (workBase + (k - 2)) (encWordNat (edCliquePattern G.dim S))) ∧
      (∀ a, ¬(workBase ≤ a ∧ a < workBase + (k - 2) + patSpace) → y.mem a = x.mem a) := by
  have hn : 0 < G.dim := by
    by_contra h
    have h0 : G.dim = 0 := by omega
    rw [h0, zero_pow (by omega)] at hit; omega
  set S := edTupleFin G.dim (k - 2) iter hn
  set patSpace := 2 * ((k - 1) * G.dim + 3 * (k - 2)) + 6
  have hSlen : S.length = k - 2 := edTupleFin_length G.dim (k - 2) iter hn
  have hSmap : S.map Fin.val = tupleOfIter G.dim (k - 2) iter :=
    edTupleFin_map_val G.dim (k - 2) iter hn
  have hpat_len : (encWordNat (edCliquePattern G.dim S)).length = patSpace := by
    rw [encWordNat_length, edCliquePattern_length, hSlen]
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [hk1]
  have hm1 := le_max_left iter (workBase + (k - 2) + patSpace)
  have hm2 := le_max_right iter (workBase + (k - 2) + patSpace)
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold edBodyPreCode
  wram_exec [hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13]
  apply WP.name; intro x1 hx1
  have hfit_unp : Fits w (max iter (max G.dim (workBase + (k - 2))) + 1) := by
    have := le_max_left G.dim (workBase + (k - 2))
    have := le_max_right G.dim (workBase + (k - 2))
    have := le_max_left iter (max G.dim (workBase + (k - 2)))
    have := le_max_right iter (max G.dim (workBase + (k - 2)))
    exact hfit.of_le (by omega)
  obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
    ExecWithin.rename_post edHostUnpackMap_inj
      (unpackTupleCode_exec hn (w := w) (iter := iter) (tupleBase := workBase) (r := k - 2)
        (x := x1.comap edHostUnpackMap)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp) hfit_unp)
  obtain ⟨hx2_mem, hx2_mfr⟩ := hx2_post
  have hx2_r : ∀ i : Fin 50, i.val < 16 → x2.regs i = x1.regs i := fun i hi ↦
    hx2_fr i (offsetMap_ne (by omega) hi)
  have hx2_2 : x2.regs 2 = workBase := by rw [hx2_r 2 (by decide), hx1]; wram_simp [hr2]
  have hx2_3 : x2.regs 3 = G.dim := by rw [hx2_r 3 (by decide), hx1]; wram_simp [hr3]
  have hx2_4 : x2.regs 4 = workBase + (k - 2) := by rw [hx2_r 4 (by decide), hx1]; wram_simp [hr4]
  have hx2_5 : x2.regs 5 = outBase := by rw [hx2_r 5 (by decide), hx1]; wram_simp [hr5]
  have hx2_6 : x2.regs 6 = textBase := by rw [hx2_r 6 (by decide), hx1]; wram_simp [hr6]
  have hx2_7 : x2.regs 7 = idxBase := by rw [hx2_r 7 (by decide), hx1]; wram_simp [hr7]
  have hx2_8 : x2.regs 8 = inBase := by rw [hx2_r 8 (by decide), hx1]; wram_simp [hr8]
  have hx2_9 : x2.regs 9 = qWorkBase := by rw [hx2_r 9 (by decide), hx1]; wram_simp [hr9]
  have hx2_10 : x2.regs 10 = total := by rw [hx2_r 10 (by decide), hx1]; wram_simp [hr10]
  have hx2_11 : x2.regs 11 = iter := by rw [hx2_r 11 (by decide), hx1]; wram_simp [hr11]
  have hx2_12 : x2.regs 12 = found := by rw [hx2_r 12 (by decide), hx1]; wram_simp [hr12]
  have hx2_13 : x2.regs 13 = k - 2 := by rw [hx2_r 13 (by decide), hx1]; wram_simp [hr13]
  have hx2_mfr' : ∀ a, ¬(workBase ≤ a ∧ a < workBase + (k - 2)) → x2.mem a = x.mem a := by
    intro a ha
    have hm1 : x1.mem = x.mem := by rw [hx1]; rfl
    simpa [Data.comap_mem, hm1] using hx2_mfr a ha
  have hx2_S : MemHolds x2.mem workBase (S.map Fin.val) := by
    rw [hSmap]; simpa [Data.comap_mem] using hx2_mem
  have hx2_G : MemHolds x2.mem inBase G.enc :=
    hG.of_eq_on fun a ha1 ha2 ↦ hx2_mfr' a (by omega)
  refine WP.of_execWithin hx2_exec ?_
  wram_exec [hx2_2, hx2_3, hx2_4, hx2_5, hx2_6, hx2_7, hx2_8, hx2_9, hx2_10, hx2_11, hx2_12, hx2_13]
  apply WP.name; intro x3 hx3
  have hfit_chk : Fits w (max (inBase + G.enc.length) (workBase + S.length) + 2) := by
    have := le_max_left (inBase + G.enc.length) (workBase + S.length)
    have := le_max_right (inBase + G.enc.length) (workBase + S.length)
    exact hfit.of_le (by omega)
  obtain ⟨x4, hx4_exec, hx4_post, hx4_fr⟩ :=
    ExecWithin.rename_post edHostCheckMap_inj
      (checkTupleCliqueCode_exec G S (w := w) (inBase := inBase) (tupleBase := workBase)
        (x := x3.comap edHostCheckMap)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp; exact hSlen.symm)
        (by simpa [Data.comap_mem, hx3] using hx2_G)
        (by simpa [Data.comap_mem, hx3] using hx2_S) hfit_chk)
  obtain ⟨hx4_20le, hx4_20iff, hx4_mem⟩ := hx4_post
  have hx4_r : ∀ i : Fin 50, i.val < 16 → x4.regs i = x3.regs i := fun i hi ↦
    hx4_fr i (offsetMap_ne (by omega) hi)
  have hx4_2 : x4.regs 2 = workBase := by rw [hx4_r 2 (by decide), hx3]; wram_simp [hx2_2]
  have hx4_3 : x4.regs 3 = G.dim := by rw [hx4_r 3 (by decide), hx3]; wram_simp [hx2_3]
  have hx4_4 : x4.regs 4 = workBase + (k - 2) := by rw [hx4_r 4 (by decide), hx3]; wram_simp [hx2_4]
  have hx4_5 : x4.regs 5 = outBase := by rw [hx4_r 5 (by decide), hx3]; wram_simp [hx2_5]
  have hx4_6 : x4.regs 6 = textBase := by rw [hx4_r 6 (by decide), hx3]; wram_simp [hx2_6]
  have hx4_7 : x4.regs 7 = idxBase := by rw [hx4_r 7 (by decide), hx3]; wram_simp [hx2_7]
  have hx4_8 : x4.regs 8 = inBase := by rw [hx4_r 8 (by decide), hx3]; wram_simp [hx2_8]
  have hx4_9 : x4.regs 9 = qWorkBase := by rw [hx4_r 9 (by decide), hx3]; wram_simp [hx2_9]
  have hx4_10 : x4.regs 10 = total := by rw [hx4_r 10 (by decide), hx3]; wram_simp [hx2_10]
  have hx4_11 : x4.regs 11 = iter := by rw [hx4_r 11 (by decide), hx3]; wram_simp [hx2_11]
  have hx4_12 : x4.regs 12 = found := by rw [hx4_r 12 (by decide), hx3]; wram_simp [hx2_12]
  have hx4_13 : x4.regs 13 = k - 2 := by rw [hx4_r 13 (by decide), hx3]; wram_simp [hx2_13]
  have hx4_20le' : x4.regs 20 ≤ 1 := by simpa [edHostCheckMap] using hx4_20le
  have hx4_20iff' : x4.regs 20 = 1 ↔ G.toSimpleGraph.IsNClique (k - 2) S.toFinset := by
    simpa [edHostCheckMap, hSlen] using hx4_20iff
  have hx4_mem' : x4.mem = x2.mem := by
    have hm3 : x3.mem = x2.mem := by rw [hx3]; rfl
    have hm4 : x4.mem = x3.mem := by simpa [Data.comap_mem] using hx4_mem
    rw [hm4, hm3]
  refine WP.of_execWithin hx4_exec ?_
  wram_exec [hx4_2, hx4_3, hx4_4, hx4_5, hx4_6, hx4_7, hx4_8, hx4_9, hx4_10, hx4_11, hx4_12, hx4_13]
  · -- `ok = 1`: build `edCliquePattern G.dim S` at `patBase`
    have hok1 : x4.regs 20 = 1 := by assumption
    apply WP.name; intro x5 hx5
    have hdisj_pat : MemDisjoint workBase S.length (workBase + (k - 2))
        (encWordNat (edCliquePattern G.dim S)).length := Or.inl (by omega)
    have hfit_pat : Fits w (max (workBase + S.length)
        (workBase + (k - 2) + (encWordNat (edCliquePattern G.dim S)).length) + G.dim + 4) := by
      have := le_max_left (workBase + S.length)
        (workBase + (k - 2) + (encWordNat (edCliquePattern G.dim S)).length)
      have := le_max_right (workBase + S.length)
        (workBase + (k - 2) + (encWordNat (edCliquePattern G.dim S)).length)
      exact hfit.of_le (by omega)
    obtain ⟨x6, hx6_exec, hx6_post, hx6_fr⟩ :=
      ExecWithin.rename_post edHostPatMap_inj
        (writeEDPatCode_exec S (w := w) (tupleBase := workBase) (dstBase := workBase + (k - 2))
          (x := x5.comap edHostPatMap)
          (by rw [Data.comap_regs, hx5]; wram_simp)
          (by rw [Data.comap_regs, hx5]; wram_simp)
          (by rw [Data.comap_regs, hx5]; wram_simp; exact hSlen.symm)
          (by rw [Data.comap_regs, hx5]; wram_simp)
          (by simpa [Data.comap_mem, hx5, hx4_mem'] using hx2_S) hdisj_pat hfit_pat)
    obtain ⟨hx6_20, hx6_mem, hx6_mfr⟩ := hx6_post
    have hx6_r : ∀ i : Fin 50, i.val < 16 → x6.regs i = x5.regs i := fun i hi ↦
      hx6_fr i (offsetMap_ne (by omega) hi)
    have hx6_2 : x6.regs 2 = workBase := by rw [hx6_r 2 (by decide), hx5]; wram_simp [hx4_2]
    have hx6_3 : x6.regs 3 = G.dim := by rw [hx6_r 3 (by decide), hx5]; wram_simp [hx4_3]
    have hx6_4 : x6.regs 4 = workBase + (k - 2) := by
      rw [hx6_r 4 (by decide), hx5]; wram_simp [hx4_4]
    have hx6_5 : x6.regs 5 = outBase := by rw [hx6_r 5 (by decide), hx5]; wram_simp [hx4_5]
    have hx6_6 : x6.regs 6 = textBase := by rw [hx6_r 6 (by decide), hx5]; wram_simp [hx4_6]
    have hx6_7 : x6.regs 7 = idxBase := by rw [hx6_r 7 (by decide), hx5]; wram_simp [hx4_7]
    have hx6_8 : x6.regs 8 = inBase := by rw [hx6_r 8 (by decide), hx5]; wram_simp [hx4_8]
    have hx6_9 : x6.regs 9 = qWorkBase := by rw [hx6_r 9 (by decide), hx5]; wram_simp [hx4_9]
    have hx6_10 : x6.regs 10 = total := by rw [hx6_r 10 (by decide), hx5]; wram_simp [hx4_10]
    have hx6_11 : x6.regs 11 = iter := by rw [hx6_r 11 (by decide), hx5]; wram_simp [hx4_11]
    have hx6_12 : x6.regs 12 = found := by rw [hx6_r 12 (by decide), hx5]; wram_simp [hx4_12]
    have hx6_13 : x6.regs 13 = k - 2 := by rw [hx6_r 13 (by decide), hx5]; wram_simp [hx4_13]
    have hx6_14 : x6.regs 14 = 1 := by rw [hx6_r 14 (by decide), hx5]; wram_simp [hok1]
    have hx6_20' : x6.regs 20 = (encWordNat (edCliquePattern G.dim S)).length := by
      simpa [edHostPatMap] using hx6_20
    have hx6_mfr' : ∀ a, ¬(workBase + (k - 2) ≤ a ∧ a < workBase + (k - 2) + patSpace) →
        x6.mem a = x2.mem a := by
      intro a ha
      have hm5 : x5.mem = x2.mem := by rw [hx5]; simp [Data.set_mem, hx4_mem']
      simpa [Data.comap_mem, hm5] using hx6_mfr a (by omega)
    refine WP.of_execWithin hx6_exec ?_
    wram_exec [hx6_2, hx6_3, hx6_4, hx6_5, hx6_6, hx6_7, hx6_8, hx6_9, hx6_10, hx6_11, hx6_12,
      hx6_13, hx6_14, hx6_20']
    refine ⟨?_, by wram_simp [hx6_2], by wram_simp [hx6_3], by wram_simp [hx6_4],
      by wram_simp [hx6_5], by wram_simp [hx6_6], by wram_simp [hx6_7], by wram_simp [hx6_8],
      by wram_simp [hx6_9], by wram_simp [hx6_10], by wram_simp [hx6_11], by wram_simp [hx6_12],
      by wram_simp [hx6_13], by wram_simp [hx6_14],
      by wram_simp [hx6_14]; exact iff_of_true trivial (hx4_20iff'.mp hok1),
      fun _ ↦ ⟨by wram_simp [hx6_20']; rfl, by simpa [Data.set_mem, Data.comap_mem] using hx6_mem⟩,
      fun a ha ↦ by
        simp only [Data.set_mem]
        rw [hx6_mfr' a (fun ⟨h1, h2⟩ ↦ ha ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩),
          hx2_mfr' a (fun ⟨h1, h2⟩ ↦ ha ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)⟩)]⟩
    · have hk2 : k - 2 + 2 = k := Nat.sub_add_cancel (Nat.le_of_succ_le hk)
      rw [hSlen]
      nlinarith only [hk, hk2, Nat.zero_le G.dim, Nat.zero_le (k - 2)]
  · -- `ok ≠ 1`: skip pattern construction
    have hok0 : x4.regs 20 ≠ 1 := by assumption
    refine ⟨?_, by wram_simp [hx4_2], by wram_simp [hx4_3], by wram_simp [hx4_4],
      by wram_simp [hx4_5], by wram_simp [hx4_6], by wram_simp [hx4_7], by wram_simp [hx4_8],
      by wram_simp [hx4_9], by wram_simp [hx4_10], by wram_simp [hx4_11], by wram_simp [hx4_12],
      by wram_simp [hx4_13], by wram_simp; exact hx4_20le',
      by wram_simp; exact hx4_20iff',
      fun h ↦ absurd (by wram_simp at h; exact h) hok0,
      fun a ha ↦ by
        simp only [Data.set_mem]
        rw [hx4_mem',
          hx2_mfr' a (fun ⟨h1, h2⟩ ↦ ha ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)⟩)]⟩
    · have hk2 : k - 2 + 2 = k := Nat.sub_add_cancel (Nat.le_of_succ_le hk)
      rw [hSlen]
      nlinarith only [hk, hk2, Nat.zero_le G.dim, Nat.zero_le (k - 2)]

end Papers.arxiv_2607_08566

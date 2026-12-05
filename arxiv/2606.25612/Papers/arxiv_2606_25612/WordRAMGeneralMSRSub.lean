module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.GeneralGraph
public import Papers.arxiv_2606_25612.WordRAMDireachSub
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
import Mathlib.Tactic.Ring

/-!
# Word-RAM General-Graph Multi-Source Reachability Subroutines

This module compiles the standalone fixed-register Word-RAM subroutines used to reduce general
digraph multi-source reachability to topologically ordered power-of-two DAG reachability via
`Cslib.Algorithms.WordRAM.DFS.sccIndexCode`:

* `adjToCSRCode` (`Code .standard 14`): converts an `n × n` adjacency matrix into the exact
  compressed sparse row layout `CSRAt (adjListOfDigraph G)` in `O(n^2)` instructions.
* `pow2CeilCode` (`Code .standard 6`): computes `2 ^ Nat.clog 2 n` by doubling in `O(log n)`
  instructions.
* `buildCondCode` (`Code .standard 16`): populates the padded condensation DAG adjacency matrix
  `padDigraph N _ (condensationDigraph G)` and the `sccHasInternalEdge` flag array in `O(n^2)`
  instructions.

## Main results

* `Papers.arxiv_2606_25612.adjToCSRCode_spec`
* `Papers.arxiv_2606_25612.pow2CeilCode_spec`
* `Papers.arxiv_2606_25612.buildCondCode_spec`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS

/-! ### Graph-size and CSR-offset bounds -/

/-- The number of strongly connected components of a digraph on `Fin n` is at most `n`. -/
theorem sccList_length_le {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (sccList G).length ≤ n := by
  have hinj : Function.Injective (sccRoot G) :=
    Function.LeftInverse.injective (sccIndex_sccRoot G)
  simpa using Fintype.card_le_of_injective (sccRoot G) hinj

/-- Every vertex's adjacency list in `adjListOfDigraph G` has length at most `n`. -/
theorem length_adjListOfDigraph_le {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : (adjListOfDigraph G u).length ≤ n := by
  calc (adjListOfDigraph G u).length
      ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

/-- The total arc count `csrOffset (adjListOfDigraph G) n` is at most `n * n`. -/
theorem csrOffset_adjListOfDigraph_le {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    csrOffset (adjListOfDigraph G) n ≤ n * n := by
  have haux : ∀ k ≤ n, csrOffset (adjListOfDigraph G) k ≤ k * n := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [csrOffset_succ (adjListOfDigraph G) (by omega)]
      have h1 := ih (by omega)
      have h2 := length_adjListOfDigraph_le G ⟨k, by omega⟩
      have h3 : k * n + n = (k + 1) * n := by ring
      omega
  exact haux n le_rfl

/-- Decidability of adjacency in `condensationDigraph G`. -/
instance instDecidableRelCondensationDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (condensationDigraph G).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ ∃ _ _ : Fin n, _))

/-- Decidability of adjacency in `padDigraph N hm G`. -/
instance instDecidableRelPadDigraph {m N : ℕ} (hm : m ≤ N) (G : Digraph (Fin m))
    [DecidableRel G.Adj] : DecidableRel (padDigraph N hm G).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (∃ (_ : _) (_ : _), G.Adj _ _))

/-- Decidability of `sccHasInternalEdge G`. -/
instance instDecidablePredSccHasInternalEdge {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    DecidablePred (sccHasInternalEdge G) :=
  fun _ ↦ inferInstanceAs (Decidable (∃ _ _ : Fin n, _))

/-! ### 1. `adjToCSRCode`: adjacency matrix to `CSRAt (adjListOfDigraph G)` (`O(n^2)`) -/

section AdjToCSR

private abbrev cN : Fin 14 := 0
private abbrev cBG : Fin 14 := 1
private abbrev cOff : Fin 14 := 2
private abbrev cEdge : Fin 14 := 3
private abbrev c0 : Fin 14 := 4
private abbrev c1 : Fin 14 := 5
private abbrev cCur : Fin 14 := 6
private abbrev cU : Fin 14 := 7
private abbrev cV : Fin 14 := 8
private abbrev cRow : Fin 14 := 9
private abbrev cAddr : Fin 14 := 10
private abbrev cVal : Fin 14 := 11

private def adjToCSRInner : Code .standard 14 :=
  ram[
    cAddr ← cRow + cV;
    cVal ← *cAddr;
    if c0 < cVal then [
      cAddr ← cEdge + cCur;
      *cAddr ← cV;
      cCur ← cCur + c1
    ] else [
      c0 ← #0
    ];
    cV ← cV + c1
  ]

private def adjToCSROuter : Code .standard 14 :=
  .seq (ram[
    cAddr ← cOff + cU;
    *cAddr ← cCur;
    cRow ← cU * cN;
    cRow ← cBG + cRow;
    cV ← c0
  ]) (.seq (.loop (.lt cV cN) adjToCSRInner) (ram[ cU ← cU + c1 ]))

/-- Build the CSR representation `CSRAt (adjListOfDigraph G) offBase edgeBase` from an `n × n`
Boolean adjacency matrix at `baseG` in `O(n^2)` Word-RAM instructions. -/
def adjToCSRCode : Code .standard 14 :=
  .seq (ram[ c0 ← #0; c1 ← #1; cCur ← #0; cU ← #0 ])
    (.seq (.loop (.lt cU cN) adjToCSROuter)
      (ram[ cAddr ← cOff + cN; *cAddr ← cCur ]))

theorem isRandFree_adjToCSRCode : adjToCSRCode.IsRandFree := by
  simp [adjToCSRCode, adjToCSROuter, adjToCSRInner, Code.IsRandFree]

theorem not_readsWidth_adjToCSRCode : ¬ adjToCSRCode.ReadsWidth := by
  simp [adjToCSRCode, adjToCSROuter, adjToCSRInner, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Exact specification of `adjToCSRCode`: writes `CSRAt (adjListOfDigraph G) offBase edgeBase`
in `n * (n * 11 + 10) + 8` instructions, preserving memory outside `[offBase, offBase + n + 1)`
and `[edgeBase, edgeBase + n * n)`. -/
theorem adjToCSRCode_spec {n baseG offBase edgeBase w : ℕ}
    (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hdOG : DisjointRange offBase (n + 1) baseG (n * n))
    (hdEG : DisjointRange edgeBase (n * n) baseG (n * n))
    (hdOE : DisjointRange offBase (n + 1) edgeBase (n * n))
    (hfit : Fits w (max (max (baseG + n * n) (offBase + n + 1)) (edgeBase + n * n) + n + 4))
    {x : Data 14}
    (hN : x.regs 0 = n) (hBG : x.regs 1 = baseG)
    (hOff : x.regs 2 = offBase) (hEdge : x.regs 3 = edgeBase)
    (hG : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG x.mem) :
    ∃ y : Data 14,
      ExecWithin w adjToCSRCode x y (n * (n * 11 + 10) + 8) ∧
      CSRAt (adjListOfDigraph G) offBase edgeBase y.mem ∧
      (∀ addr, ¬ (offBase ≤ addr ∧ addr < offBase + n + 1) →
        ¬ (edgeBase ≤ addr ∧ addr < edgeBase + n * n) → y.mem addr = x.mem addr) := by
  have hfG : Fits w (baseG + n * n) :=
    hfit.of_le (by have := le_max_left (baseG + n * n) (offBase + n + 1)
                   have := le_max_left (max (baseG + n * n) (offBase + n + 1)) (edgeBase + n * n)
                   omega)
  have hfO : Fits w (offBase + n + 1) :=
    hfit.of_le (by have := le_max_right (baseG + n * n) (offBase + n + 1)
                   have := le_max_left (max (baseG + n * n) (offBase + n + 1)) (edgeBase + n * n)
                   omega)
  have hfE : Fits w (edgeBase + n * n) :=
    hfit.of_le (by have := le_max_right (max (baseG + n * n) (offBase + n + 1)) (edgeBase + n * n)
                   omega)
  have hfSmall : ∀ v ≤ n + 4, Fits w v := fun v hv ↦ hfit.of_le (by omega)
  have hcsr_le : csrOffset (adjListOfDigraph G) n ≤ n * n := csrOffset_adjListOfDigraph_le G
  let s1 := x.set c0 0
  let s2 := s1.set c1 1
  let s3 := s2.set cCur 0
  let s4 := s3.set cU 0
  have es1 : ExecWithin (B := .standard) w (.op (.const c0 0)) x s1 1 :=
    execConst (hfSmall 0 (by omega))
  have es2 : ExecWithin (B := .standard) w (.op (.const c1 1)) s1 s2 1 :=
    execConst (hfSmall 1 (by omega))
  have es3 : ExecWithin (B := .standard) w (.op (.const cCur 0)) s2 s3 1 :=
    execConst (hfSmall 0 (by omega))
  have es4 : ExecWithin (B := .standard) w (.op (.const cU 0)) s3 s4 1 :=
    execConst (hfSmall 0 (by omega))
  let OInv : ℕ → Data 14 → Prop := fun u s ↦
    s.regs cN = n ∧ s.regs cBG = baseG ∧ s.regs cOff = offBase ∧ s.regs cEdge = edgeBase ∧
    s.regs c0 = 0 ∧ s.regs c1 = 1 ∧ s.regs cCur = csrOffset (adjListOfDigraph G) u ∧
    (∀ u' < u, s.mem (offBase + u') = csrOffset (adjListOfDigraph G) u') ∧
    (∀ (u' : Fin n), u'.val < u → ∀ (k : ℕ) (hk : k < (adjListOfDigraph G u').length),
      s.mem (edgeBase + csrOffset (adjListOfDigraph G) u'.val + k) =
        ((adjListOfDigraph G u')[k]).val) ∧
    (∀ addr, ¬ (offBase ≤ addr ∧ addr < offBase + n + 1) →
      ¬ (edgeBase ≤ addr ∧ addr < edgeBase + n * n) → s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := n * 11 + 8)
    (index := cU) (limit := cN) (body := adjToCSROuter) (x := s4) OInv
    (fun s hs ↦ hs.1)
    (fun s hs hu_lt ↦ by
      set u := s.regs cU with hu_eq
      let uFin : Fin n := ⟨u, hu_lt⟩
      set baseOff := csrOffset (adjListOfDigraph G) u
      have huN : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu_lt
      have huN2 : u * n + n = (u + 1) * n := by ring
      have hbo_le : baseOff ≤ n * n :=
        le_trans (csrOffset_mono (adjListOfDigraph G) (le_of_lt hu_lt)) hcsr_le
      have hbo_succ : baseOff + (adjListOfDigraph G uFin).length ≤ n * n := by
        have h1 : baseOff + (adjListOfDigraph G uFin).length =
            csrOffset (adjListOfDigraph G) (u + 1) :=
          (csrOffset_succ (adjListOfDigraph G) hu_lt).symm
        rw [h1]
        exact le_trans (csrOffset_mono (adjListOfDigraph G) hu_lt) hcsr_le
      let p1 := s.set cAddr (offBase + u)
      let p2 := p1.write (offBase + u) baseOff
      let p3 := p2.set cRow (u * n)
      let p4 := p3.set cRow (baseG + u * n)
      let p5 := p4.set cV 0
      have ep1 : ExecWithin (B := .standard) w (.op (.bin .add cAddr cOff cU)) s p1 1 :=
        execBin (by simp [BinOp.eval, hs.2.2.1, hu_eq.symm]) (hfO.of_le (by omega))
      have ep2 : ExecWithin (B := .standard) w (.op (.store cAddr cCur)) p1 p2 1 :=
        execStore (by simp [p1]) (by simp [p1, cAddr, cCur, hs.2.2.2.2.2.2.1, baseOff])
      have ep3 : ExecWithin (B := .standard) w (.op (.bin .mul cRow cU cN)) p2 p3 1 :=
        execBin (by simp [BinOp.eval, p2, p1, cU, cN, cAddr, hu_eq.symm, hs.1])
          (hfG.of_le (by omega))
      have ep4 : ExecWithin (B := .standard) w (.op (.bin .add cRow cBG cRow)) p3 p4 1 :=
        execBin (by simp [BinOp.eval, p3, p2, p1, cRow, cBG, cAddr, hs.2.1])
          (hfG.of_le (by omega))
      have ep5 : ExecWithin (B := .standard) w (.op (.copy cV c0)) p4 p5 1 :=
        execCopy (by simp [p4, p3, p2, p1, c0, cRow, cAddr, hs.2.2.2.2.1])
      let pref (v : ℕ) : List (Fin n) :=
        ((List.finRange n).take v).filter fun w' ↦ decide (G.Adj uFin w')
      have hpref_len : ∀ v ≤ n, (pref v).length ≤ (adjListOfDigraph G uFin).length := fun v hv ↦ by
        have hsub : List.finRange n = (List.finRange n).take v ++ (List.finRange n).drop v :=
          (List.take_append_drop v _).symm
        rw [adjListOfDigraph_apply]
        dsimp only [pref]
        conv_rhs => rw [hsub, List.filter_append]
        simp
      let IInv : ℕ → Data 14 → Prop := fun v t ↦
        t.regs cN = n ∧ t.regs cBG = baseG ∧ t.regs cOff = offBase ∧ t.regs cEdge = edgeBase ∧
        t.regs c0 = 0 ∧ t.regs c1 = 1 ∧ t.regs cU = u ∧ t.regs cRow = baseG + u * n ∧
        t.regs cCur = baseOff + (pref v).length ∧
        (∀ u' ≤ u, t.mem (offBase + u') = csrOffset (adjListOfDigraph G) u') ∧
        (∀ (u' : Fin n), u'.val < u → ∀ (k : ℕ) (hk : k < (adjListOfDigraph G u').length),
          t.mem (edgeBase + csrOffset (adjListOfDigraph G) u'.val + k) =
            ((adjListOfDigraph G u')[k]).val) ∧
        (∀ (k : ℕ) (hk : k < (pref v).length),
          t.mem (edgeBase + baseOff + k) = ((pref v)[k]).val) ∧
        (∀ addr, ¬ (offBase ≤ addr ∧ addr < offBase + n + 1) →
          ¬ (edgeBase ≤ addr ∧ addr < edgeBase + n * n) → t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := 9)
        (index := cV) (limit := cN) (body := adjToCSRInner) (x := p5) IInv
        (fun t ht ↦ ht.1)
        (fun t ht hv_lt ↦ by
          set v := t.regs cV with hv_eq
          let vFin : Fin n := ⟨v, hv_lt⟩
          have hG_in : baseG ≤ baseG + u * n + v ∧ baseG + u * n + v < baseG + n * n := by omega
          have hG_mem : t.mem (baseG + u * n + v) = if G.Adj uFin vFin then 1 else 0 := by
            rw [ht.2.2.2.2.2.2.2.2.2.2.2.2 _
              (hdOG.symm.not_mem_of_mem hG_in) (hdEG.symm.not_mem_of_mem hG_in)]
            simpa [uFin, vFin] using hG uFin vFin
          have htake : (List.finRange n).take (v + 1) = (List.finRange n).take v ++ [vFin] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hv_lt])]
            simp [vFin]
          have hpl_le : (pref v).length ≤ (adjListOfDigraph G uFin).length :=
            hpref_len v (le_of_lt hv_lt)
          let t1 := t.set cAddr (baseG + u * n + v)
          let t2 := t1.set cVal (if G.Adj uFin vFin then 1 else 0)
          have et1 : ExecWithin (B := .standard) w (.op (.bin .add cAddr cRow cV)) t t1 1 :=
            execBin (by simp [BinOp.eval, ht.2.2.2.2.2.2.2.1, hv_eq.symm]) (hfG.of_le (by omega))
          have et2 : ExecWithin (B := .standard) w (.op (.load cVal cAddr)) t1 t2 1 :=
            execLoad (addr := baseG + u * n + v) (by simp [t1]) (by simpa [t1] using hG_mem)
          have hbr : ∃ t4 : Data 14,
              ExecWithin w (.branch (.lt c0 cVal)
                (.seq (.op (.bin .add cAddr cEdge cCur))
                  (.seq (.op (.store cAddr cV)) (.op (.bin .add cCur cCur c1))))
                (.op (.const c0 0))) t2 t4 5 ∧
              t4.regs cN = n ∧ t4.regs cBG = baseG ∧ t4.regs cOff = offBase ∧
              t4.regs cEdge = edgeBase ∧ t4.regs c0 = 0 ∧ t4.regs c1 = 1 ∧ t4.regs cU = u ∧
              t4.regs cV = v ∧ t4.regs cRow = baseG + u * n ∧
              t4.regs cCur = baseOff + (pref (v + 1)).length ∧
              (∀ u' ≤ u, t4.mem (offBase + u') = csrOffset (adjListOfDigraph G) u') ∧
              (∀ (u' : Fin n), u'.val < u → ∀ (k : ℕ) (hk : k < (adjListOfDigraph G u').length),
                t4.mem (edgeBase + csrOffset (adjListOfDigraph G) u'.val + k) =
                  ((adjListOfDigraph G u')[k]).val) ∧
              (∀ (k : ℕ) (hk : k < (pref (v + 1)).length),
                t4.mem (edgeBase + baseOff + k) = ((pref (v + 1))[k]).val) ∧
              (∀ addr, ¬ (offBase ≤ addr ∧ addr < offBase + n + 1) →
                ¬ (edgeBase ≤ addr ∧ addr < edgeBase + n * n) → t4.mem addr = x.mem addr) := by
            have ht2_0 : t2.regs c0 = 0 := by simp [t2, t1, c0, cVal, cAddr, ht.2.2.2.2.1]
            by_cases hadj : G.Adj uFin vFin
            · have hpref_succ : pref (v + 1) = pref v ++ [vFin] := by
                simp only [pref, htake, List.filter_append, List.filter_cons, List.filter_nil,
                  decide_eq_true hadj, ite_true]
              have hlen_succ : (pref (v + 1)).length = (pref v).length + 1 := by
                simp [hpref_succ]
              have hlen_lt : (pref v).length < (adjListOfDigraph G uFin).length := by
                have := hpref_len (v + 1) hv_lt; omega
              let curVal := baseOff + (pref v).length
              let t3 := t2.set cAddr (edgeBase + curVal)
              let t3b := t3.write (edgeBase + curVal) v
              let t4 := t3b.set cCur (curVal + 1)
              have et3 : ExecWithin (B := .standard) w (.op (.bin .add cAddr cEdge cCur)) t2 t3 1 :=
                execBin (by simp [BinOp.eval, t2, t1, cEdge, cCur, cVal, cAddr, ht.2.2.2.1,
                  ht.2.2.2.2.2.2.2.2.1, curVal]) (hfE.of_le (by dsimp only [curVal]; omega))
              have et3b : ExecWithin (B := .standard) w (.op (.store cAddr cV)) t3 t3b 1 :=
                execStore (by simp [t3]) (by simp [t3, t2, t1, cV, cVal, cAddr, hv_eq.symm])
              have et4 : ExecWithin (B := .standard) w (.op (.bin .add cCur cCur c1)) t3b t4 1 :=
                execBin (by simp [BinOp.eval, t3b, t3, t2, t1, cCur, c1, cVal, cAddr,
                  ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.1, curVal])
                  (hfE.of_le (by dsimp only [curVal]; omega))
              have hE_in : edgeBase ≤ edgeBase + curVal ∧ edgeBase + curVal < edgeBase + n * n := by
                dsimp only [curVal]; omega
              refine ⟨t4, (ExecWithin.branch_pos (T := 3)
                (by rw [Cond.holds_lt, ht2_0]; simp [t2, hadj]) (et3.seq (et3b.seq et4))).mono
                (by decide),
                by simp [t4, t3b, t3, t2, t1, cN, cCur, cAddr, cVal, ht.1],
                by simp [t4, t3b, t3, t2, t1, cBG, cCur, cAddr, cVal, ht.2.1],
                by simp [t4, t3b, t3, t2, t1, cOff, cCur, cAddr, cVal, ht.2.2.1],
                by simp [t4, t3b, t3, t2, t1, cEdge, cCur, cAddr, cVal, ht.2.2.2.1],
                by simp [t4, t3b, t3, t2, t1, c0, cCur, cAddr, cVal, ht.2.2.2.2.1],
                by simp [t4, t3b, t3, t2, t1, c1, cCur, cAddr, cVal, ht.2.2.2.2.2.1],
                by simp [t4, t3b, t3, t2, t1, cU, cCur, cAddr, cVal, ht.2.2.2.2.2.2.1],
                by simp [t4, t3b, t3, t2, t1, cV, cCur, cAddr, cVal, hv_eq.symm],
                by simp [t4, t3b, t3, t2, t1, cRow, cCur, cAddr, cVal, ht.2.2.2.2.2.2.2.1],
                by simp [t4, curVal, hlen_succ, Nat.add_assoc],
                fun u' hu' ↦ by
                  have hne : offBase + u' ≠ edgeBase + curVal := by
                    have hnot := hdOE.not_mem_of_mem (x := offBase + u') ⟨by omega, by omega⟩
                    intro h; exact hnot (h ▸ hE_in)
                  simp only [t4, t3b, t3, t2, t1, Data.set_mem, Data.write_mem,
                    Function.update_of_ne hne]
                  exact ht.2.2.2.2.2.2.2.2.2.1 u' hu',
                fun u' hu' k hk ↦ by
                  have hk_lt : csrOffset (adjListOfDigraph G) u'.val + k < baseOff := by
                    have h1 := csrOffset_succ (adjListOfDigraph G) u'.isLt
                    simp only [Fin.eta] at h1
                    have h2 := csrOffset_mono (adjListOfDigraph G) (by omega : u'.val + 1 ≤ u)
                    dsimp only [baseOff]; omega
                  have hne : edgeBase + csrOffset (adjListOfDigraph G) u'.val + k ≠
                      edgeBase + curVal := by dsimp only [curVal]; omega
                  simp only [t4, t3b, t3, t2, t1, Data.set_mem, Data.write_mem,
                    Function.update_of_ne hne]
                  exact ht.2.2.2.2.2.2.2.2.2.2.1 u' hu' k hk,
                fun k hk ↦ by
                  by_cases hke : k = (pref v).length
                  · subst hke
                    have hadr : edgeBase + baseOff + (pref v).length = edgeBase + curVal := by
                      dsimp only [curVal]; omega
                    rw [hadr]
                    simp only [t4, t3b, Data.set_mem, Data.write_mem, Function.update_self]
                    have hget : (pref (v + 1))[(pref v).length]'hk = vFin := by
                      simp [hpref_succ]
                    rw [hget]
                  · have hkl : k < (pref v).length := by omega
                    have hne : edgeBase + baseOff + k ≠ edgeBase + curVal := by
                      dsimp only [curVal]; omega
                    simp only [t4, t3b, t3, t2, t1, Data.set_mem, Data.write_mem,
                      Function.update_of_ne hne]
                    have hget : (pref (v + 1))[k]'hk = (pref v)[k]'hkl := by
                      simp [hpref_succ, List.getElem_append_left hkl]
                    rw [hget]
                    exact ht.2.2.2.2.2.2.2.2.2.2.2.1 k hkl,
                fun addr hO hE ↦ by
                  have hne : addr ≠ edgeBase + curVal := fun h ↦ hE (h ▸ hE_in)
                  simp only [t4, t3b, t3, t2, t1, Data.set_mem, Data.write_mem,
                    Function.update_of_ne hne]
                  exact ht.2.2.2.2.2.2.2.2.2.2.2.2 addr hO hE⟩
            · have hpref_succ : pref (v + 1) = pref v := by
                simp [pref, htake, hadj]
              let t4 := t2.set c0 0
              have et4 : ExecWithin (B := .standard) w (.op (.const c0 0)) t2 t4 1 :=
                execConst (hfSmall 0 (by omega))
              refine ⟨t4, (ExecWithin.branch_neg (T := 1)
                (by rw [Cond.holds_lt, ht2_0]; simp [t2, hadj]) et4).mono (by decide),
                by simp [t4, t2, t1, cN, c0, cAddr, cVal, ht.1],
                by simp [t4, t2, t1, cBG, c0, cAddr, cVal, ht.2.1],
                by simp [t4, t2, t1, cOff, c0, cAddr, cVal, ht.2.2.1],
                by simp [t4, t2, t1, cEdge, c0, cAddr, cVal, ht.2.2.2.1],
                by simp [t4],
                by simp [t4, t2, t1, c1, c0, cAddr, cVal, ht.2.2.2.2.2.1],
                by simp [t4, t2, t1, cU, c0, cAddr, cVal, ht.2.2.2.2.2.2.1],
                by simp [t4, t2, t1, cV, c0, cAddr, cVal, hv_eq.symm],
                by simp [t4, t2, t1, cRow, c0, cAddr, cVal, ht.2.2.2.2.2.2.2.1],
                by simp [t4, t2, t1, cCur, c0, cAddr, cVal, hpref_succ, ht.2.2.2.2.2.2.2.2.1],
                ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.1,
                by simpa [t4, t2, t1, hpref_succ] using ht.2.2.2.2.2.2.2.2.2.2.2.1,
                ht.2.2.2.2.2.2.2.2.2.2.2.2⟩
          obtain ⟨t4, ht4_ex, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hbr
          let t5 := t4.set cV (v + 1)
          have et5 : ExecWithin (B := .standard) w (.op (.bin .add cV cV c1)) t4 t5 1 :=
            execBin (by simp [BinOp.eval, h8, h6]) (hfSmall (v + 1) (by omega))
          refine ⟨t5, (et1.seq (et2.seq (ht4_ex.seq et5))).mono (by decide),
            ⟨by simp [t5, cN, cV, h1], by simp [t5, cBG, cV, h2], by simp [t5, cOff, cV, h3],
             by simp [t5, cEdge, cV, h4], by simp [t5, c0, cV, h5], by simp [t5, c1, cV, h6],
             by simp [t5, cU, cV, h7], by simp [t5, cRow, cV, h9], by simp [t5, cCur, cV, h10],
             h11, h12, h13, h14⟩, by simp [t5]⟩)
        (by simp [p5])
        ⟨by simp [p5, p4, p3, p2, p1, cN, cV, cRow, cAddr, hs.1],
         by simp [p5, p4, p3, p2, p1, cBG, cV, cRow, cAddr, hs.2.1],
         by simp [p5, p4, p3, p2, p1, cOff, cV, cRow, cAddr, hs.2.2.1],
         by simp [p5, p4, p3, p2, p1, cEdge, cV, cRow, cAddr, hs.2.2.2.1],
         by simp [p5, p4, p3, p2, p1, c0, cV, cRow, cAddr, hs.2.2.2.2.1],
         by simp [p5, p4, p3, p2, p1, c1, cV, cRow, cAddr, hs.2.2.2.2.2.1],
         by simp [p5, p4, p3, p2, p1, cU, cV, cRow, cAddr, hu_eq.symm],
         by simp [p5, p4, cRow, cV],
         by simp [p5, p4, p3, p2, p1, cCur, cV, cRow, cAddr, pref, hs.2.2.2.2.2.2.1, baseOff],
         fun u' hu' ↦ by
           by_cases heq : u' = u
           · subst heq; simp [p5, p4, p3, p2, baseOff]
           · have hne : offBase + u' ≠ offBase + u := by omega
             simp only [p5, p4, p3, p2, p1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
             exact hs.2.2.2.2.2.2.2.1 u' (by omega),
         fun u' hu' k hk ↦ by
           have hk_lt : csrOffset (adjListOfDigraph G) u'.val + k < n * n := by
             have h1 := csrOffset_succ (adjListOfDigraph G) u'.isLt
             simp only [Fin.eta] at h1
             have h2 := csrOffset_mono (adjListOfDigraph G) (by omega : u'.val + 1 ≤ n)
             have h3 := csrOffset_adjListOfDigraph_le G
             omega
           have hne : edgeBase + csrOffset (adjListOfDigraph G) u'.val + k ≠ offBase + u := by
             have hnot := hdOE.symm.not_mem_of_mem
               (x := edgeBase + csrOffset (adjListOfDigraph G) u'.val + k) ⟨by omega, by omega⟩
             intro h; exact hnot (h ▸ ⟨by omega, by omega⟩)
           simp only [p5, p4, p3, p2, p1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
           exact hs.2.2.2.2.2.2.2.2.1 u' hu' k hk,
         fun k hk ↦ by simp [p5, pref] at hk,
         fun addr hO hE ↦ by
           have hne : addr ≠ offBase + u := by omega
           simp only [p5, p4, p3, p2, p1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
           exact hs.2.2.2.2.2.2.2.2.2 addr hO hE⟩
      have hpref_n : pref n = adjListOfDigraph G uFin := by
        simp [pref, adjListOfDigraph_apply, List.take_of_length_le]
      have hcur_succ : baseOff + (pref n).length = csrOffset (adjListOfDigraph G) (u + 1) := by
        rw [hpref_n]; exact (csrOffset_succ (adjListOfDigraph G) hu_lt).symm
      let q1 := q.set cU (u + 1)
      have eq1 : ExecWithin (B := .standard) w (.op (.bin .add cU cU c1)) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.2.2.2.2.2.1, hqP.2.2.2.2.2.1]) (hfSmall (u +
          1) (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt cV cN) adjToCSRInner) p5 q (n * 11 + 2) :=
        hq_ex.mono (by simp [p5])
      refine ⟨q1,
        ((ep1.seq (ep2.seq (ep3.seq (ep4.seq ep5)))).seq (hq_ex'.seq eq1)).mono (by omega),
        ⟨by simp [q1, cN, cU, hqP.1], by simp [q1, cBG, cU, hqP.2.1],
         by simp [q1, cOff, cU, hqP.2.2.1], by simp [q1, cEdge, cU, hqP.2.2.2.1],
         by simp [q1, c0, cU, hqP.2.2.2.2.1], by simp [q1, c1, cU, hqP.2.2.2.2.2.1],
         by simp [q1, cCur, cU, hqP.2.2.2.2.2.2.2.2.1, hcur_succ],
         fun u' hu' ↦ hqP.2.2.2.2.2.2.2.2.2.1 u' (by omega),
         fun u' hu' k hk ↦ by
           by_cases heq : u'.val = u
           · have hueq : u' = uFin := Fin.ext heq
             subst hueq
             have hk' : k < (pref n).length := hpref_n.symm ▸ hk
             simpa [q1, hpref_n, baseOff, uFin] using hqP.2.2.2.2.2.2.2.2.2.2.2.1 k hk'
           · exact hqP.2.2.2.2.2.2.2.2.2.2.1 u' (by omega) k hk,
         hqP.2.2.2.2.2.2.2.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [s4])
    ⟨by simp [s4, s3, s2, s1, cN, cU, cCur, c1, c0, hN],
     by simp [s4, s3, s2, s1, cBG, cU, cCur, c1, c0, hBG],
     by simp [s4, s3, s2, s1, cOff, cU, cCur, c1, c0, hOff],
     by simp [s4, s3, s2, s1, cEdge, cU, cCur, c1, c0, hEdge],
     by simp [s4, s3, s2, s1, c0, cU, cCur, c1],
     by simp [s4, s3, s2, c1, cU, cCur],
     by simp [s4, s3, cCur, cU],
     fun _ hu ↦ by simp [s4] at hu, fun _ hu _ _ ↦ by simp [s4] at hu, fun _ _ _ ↦ rfl⟩
  let f1 := z.set cAddr (offBase + n)
  let f2 := f1.write (offBase + n) (csrOffset (adjListOfDigraph G) n)
  have ef1 : ExecWithin (B := .standard) w (.op (.bin .add cAddr cOff cN)) z f1 1 :=
    execBin (by simp [BinOp.eval, hzP.2.2.1, hzP.1]) (hfO.of_le (by omega))
  have ef2 : ExecWithin (B := .standard) w (.op (.store cAddr cCur)) f1 f2 1 :=
    execStore (by simp [f1]) (by simp [f1, cAddr, cCur, hzP.2.2.2.2.2.2.1])
  have hz_ex' : ExecWithin w (.loop (.lt cU cN) adjToCSROuter) s4 z (n * (n * 11 + 10) + 2) :=
    hz_ex.mono (by simp [s4])
  refine ⟨f2, ((es1.seq (es2.seq (es3.seq es4))).seq (hz_ex'.seq (ef1.seq ef2))).mono (by omega),
    ⟨fun u hu ↦ ?_, fun u k hk ↦ ?_⟩, fun addr hO hE ↦ ?_⟩
  · by_cases hun : u = n
    · subst hun; simp [f2]
    · have hne : offBase + u ≠ offBase + n := by omega
      simp only [f2, f1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
      exact hzP.2.2.2.2.2.2.2.1 u (by omega)
  · have hk_lt : csrOffset (adjListOfDigraph G) u.val + k < n * n := by
      have h1 := csrOffset_succ (adjListOfDigraph G) u.isLt
      simp only [Fin.eta] at h1
      have h2 := csrOffset_mono (adjListOfDigraph G) (by omega : u.val + 1 ≤ n)
      have h3 := csrOffset_adjListOfDigraph_le G
      omega
    have hne : edgeBase + csrOffset (adjListOfDigraph G) u.val + k ≠ offBase + n := by
      have hnot := hdOE.symm.not_mem_of_mem
        (x := edgeBase + csrOffset (adjListOfDigraph G) u.val + k) ⟨by omega, by omega⟩
      intro h; exact hnot (h ▸ ⟨by omega, by omega⟩)
    simp only [f2, f1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
    exact hzP.2.2.2.2.2.2.2.2.1 u u.isLt k hk
  · have hne : addr ≠ offBase + n := by omega
    simp only [f2, f1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
    exact hzP.2.2.2.2.2.2.2.2.2 addr hO hE

end AdjToCSR

/-! ### 2. `pow2CeilCode`: computing `2 ^ Nat.clog 2 n` by doubling (`O(log n)`) -/

section Pow2Ceil

/-- Compute `2 ^ Nat.clog 2 n` into register `1` from `n ≥ 1` in register `0`, preserving memory
and register `0`. -/
def pow2CeilCode : Code .standard 6 :=
  .seq (.op (.const 1 1)) (.loop (.lt 1 0) (.op (.bin .add 1 1 1)))

theorem isRandFree_pow2CeilCode : pow2CeilCode.IsRandFree := by
  simp [pow2CeilCode, Code.IsRandFree]

theorem not_readsWidth_pow2CeilCode : ¬ pow2CeilCode.ReadsWidth := by
  simp [pow2CeilCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Exact specification of `pow2CeilCode`: sets `y.regs 1 = 2 ^ Nat.clog 2 n` in
`3 * Nat.clog 2 n + 3` instructions without touching memory. -/
theorem pow2CeilCode_spec {n w : ℕ} (hn : 1 ≤ n)
    (hfit : Fits w (2 * n + 2)) {x : Data 6} (hN : x.regs 0 = n) :
    ∃ y : Data 6,
      ExecWithin w pow2CeilCode x y (3 * Nat.clog 2 n + 3) ∧
      y.regs 0 = n ∧
      y.regs 1 = 2 ^ Nat.clog 2 n ∧
      y.mem = x.mem := by
  have hclog_le : 2 ^ Nat.clog 2 n < 2 * n := (pow_clog_two_bounds hn).2
  have hclog_ge : n ≤ 2 ^ Nat.clog 2 n := (pow_clog_two_bounds hn).1
  let s0 := x.set 1 1
  have es0 : ExecWithin (B := .standard) w (.op (.const 1 1)) x s0 1 :=
    execConst (hfit.of_le (by omega))
  have hloop : ∀ (rem t : ℕ) (s : Data 6), t + rem = Nat.clog 2 n →
      s.regs 0 = n → s.regs 1 = 2 ^ t →
      ∃ y : Data 6,
        ExecWithin w (.loop (.lt 1 0) (.op (.bin .add 1 1 1))) s y (3 * rem + 2) ∧
        y.regs 0 = n ∧ y.regs 1 = 2 ^ Nat.clog 2 n ∧ y.mem = s.mem := by
    intro rem
    induction rem with
    | zero =>
      intro t s ht hs0 hs1
      have hteq : t = Nat.clog 2 n := by omega
      subst hteq
      have hend : ¬ (Cond.lt 1 0).Holds s := by
        rw [Cond.holds_lt, hs0, hs1]; omega
      exact ⟨s, ⟨2, by omega, Exec.loop_exit hend⟩, hs0, hs1, rfl⟩
    | succ rem ih =>
      intro t s ht hs0 hs1
      have hlt_clog : t < Nat.clog 2 n := by omega
      have h2t_lt : 2 ^ t < n :=
        (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp hlt_clog
      have hhold : (Cond.lt 1 0).Holds s := by
        rw [Cond.holds_lt, hs0, hs1]; exact h2t_lt
      have hpow2 : 2 ^ t + 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ]; ring
      have hfit2 : Fits w (2 ^ (t + 1)) := hfit.of_le (by
        have : 2 ^ (t + 1) ≤ 2 ^ Nat.clog 2 n := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      let s' := s.set 1 (2 ^ (t + 1))
      have es' : ExecWithin (B := .standard) w (.op (.bin .add 1 1 1)) s s' 1 :=
        execBin (by simp [BinOp.eval, hs1, hpow2]) hfit2
      obtain ⟨y, hy_ex, hy0, hy1, hym⟩ :=
        ih (t + 1) s' (by omega) (by simp [s', hs0]) (by simp [s'])
      exact ⟨y, (execLoopIter hhold es' hy_ex).mono (by omega), hy0, hy1, hym⟩
  obtain ⟨y, hy_ex, hy0, hy1, hym⟩ := hloop (Nat.clog 2 n) 0 s0 (by omega) (by simp [s0, hN])
    (by simp [s0])
  exact ⟨y, (es0.seq hy_ex).mono (by omega), hy0, hy1, hym⟩

end Pow2Ceil

/-! ### 3. `buildCondCode`: condensation DAG matrix & `sccHasInternalEdge` (`O(n^2)`) -/

section BuildCond

private abbrev bN : Fin 16 := 0
private abbrev bPadN : Fin 16 := 1
private abbrev bBG : Fin 16 := 2
private abbrev bComp : Fin 16 := 3
private abbrev bInt : Fin 16 := 4
private abbrev bCondG : Fin 16 := 5
private abbrev b0 : Fin 16 := 6
private abbrev b1 : Fin 16 := 7
private abbrev bU : Fin 16 := 8
private abbrev bV : Fin 16 := 9
private abbrev bRow : Fin 16 := 10
private abbrev bC1 : Fin 16 := 11
private abbrev bC2 : Fin 16 := 12
private abbrev bAddr : Fin 16 := 13
private abbrev bVal : Fin 16 := 14

private def buildCondInner : Code .standard 16 :=
  ram[
    bAddr ← bRow + bV;
    bVal ← *bAddr;
    if b0 < bVal then [
      bAddr ← bComp + bV;
      bC2 ← *bAddr;
      if bC1 < bC2 then [
        bAddr ← bC1 * bPadN;
        bAddr ← bCondG + bAddr;
        bAddr ← bAddr + bC2;
        *bAddr ← b1
      ] else [
        if bC1 = bC2 then [
          bAddr ← bInt + bC1;
          *bAddr ← b1
        ] else [ b0 ← #0 ]
      ]
    ] else [ b0 ← #0 ];
    bV ← bV + b1
  ]

private def buildCondOuter : Code .standard 16 :=
  .seq (ram[
    bAddr ← bComp + bU;
    bC1 ← *bAddr;
    bRow ← bU * bN;
    bRow ← bBG + bRow;
    bV ← b0
  ]) (.seq (.loop (.lt bV bN) buildCondInner) (ram[ bU ← bU + b1 ]))

/-- Scan all `n × n` adjacency entries of `G` and populate `padDigraph N _ (condensationDigraph G)`
at `baseCondG` (previously zeroed) and `sccHasInternalEdge G` at `baseHasInt` (previously zeroed)
in `O(n^2)` Word-RAM instructions. -/
def buildCondCode : Code .standard 16 :=
  .seq (ram[ b0 ← #0; b1 ← #1; bU ← #0 ]) (.loop (.lt bU bN) buildCondOuter)

theorem isRandFree_buildCondCode : buildCondCode.IsRandFree := by
  simp [buildCondCode, buildCondOuter, buildCondInner, Code.IsRandFree]

theorem not_readsWidth_buildCondCode : ¬ buildCondCode.ReadsWidth := by
  simp [buildCondCode, buildCondOuter, buildCondInner, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Exact specification of `buildCondCode`. -/
theorem buildCondCode_spec {n N baseG baseComp baseHasInt baseCondG w : ℕ}
    (hnN : n ≤ N) (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hdIG : DisjointRange baseHasInt N baseG (n * n))
    (hdIC : DisjointRange baseHasInt N baseComp n)
    (hdCG : DisjointRange baseCondG (N * N) baseG (n * n))
    (hdCC : DisjointRange baseCondG (N * N) baseComp n)
    (hdICond : DisjointRange baseHasInt N baseCondG (N * N))
    (hfit : Fits w (max (max (baseG + n * n) (baseComp + n))
      (max (baseHasInt + N) (baseCondG + N * N)) + N + 4))
    {x : Data 16}
    (hN : x.regs 0 = n) (hPadN : x.regs 1 = N)
    (hBG : x.regs 2 = baseG) (hComp : x.regs 3 = baseComp)
    (hInt : x.regs 4 = baseHasInt) (hCondG : x.regs 5 = baseCondG)
    (hG : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG x.mem)
    (hC : ∀ u : Fin n, x.mem (baseComp + u.val) = (sccIndex G u).val)
    (hInt0 : ∀ c < N, x.mem (baseHasInt + c) = 0)
    (hCond0 : ∀ idx < N * N, x.mem (baseCondG + idx) = 0) :
    have hm : (sccList G).length ≤ N := le_trans (sccList_length_le G) hnN
    ∃ y : Data 16,
      ExecWithin w buildCondCode x y (n * (n * 19 + 10) + 5) ∧
      BoolMatAt (Matrix.of fun c₁ c₂ ↦
        decide ((padDigraph N hm (condensationDigraph G)).Adj c₁ c₂)) baseCondG y.mem ∧
      (∀ c : Fin (sccList G).length,
        y.mem (baseHasInt + c.val) = if sccHasInternalEdge G c then 1 else 0) ∧
      (∀ addr, ¬ (baseHasInt ≤ addr ∧ addr < baseHasInt + N) →
        ¬ (baseCondG ≤ addr ∧ addr < baseCondG + N * N) → y.mem addr = x.mem addr) := by
  intro hm
  have hfG : Fits w (baseG + n * n) :=
    hfit.of_le (by have := le_max_left (baseG + n * n) (baseComp + n)
                   have := le_max_left (max (baseG + n * n) (baseComp + n))
                     (max (baseHasInt + N) (baseCondG + N * N))
                   omega)
  have hfC : Fits w (baseComp + n) :=
    hfit.of_le (by have := le_max_right (baseG + n * n) (baseComp + n)
                   have := le_max_left (max (baseG + n * n) (baseComp + n))
                     (max (baseHasInt + N) (baseCondG + N * N))
                   omega)
  have hfI : Fits w (baseHasInt + N) :=
    hfit.of_le (by have := le_max_left (baseHasInt + N) (baseCondG + N * N)
                   have := le_max_right (max (baseG + n * n) (baseComp + n))
                     (max (baseHasInt + N) (baseCondG + N * N))
                   omega)
  have hfCG : Fits w (baseCondG + N * N) :=
    hfit.of_le (by have := le_max_right (baseHasInt + N) (baseCondG + N * N)
                   have := le_max_right (max (baseG + n * n) (baseComp + n))
                     (max (baseHasInt + N) (baseCondG + N * N))
                   omega)
  have hfSmall : ∀ v ≤ N + 4, Fits w v := fun v hv ↦ hfit.of_le (by omega)
  let s1 := x.set b0 0
  let s2 := s1.set b1 1
  let s3 := s2.set bU 0
  have es1 : ExecWithin (B := .standard) w (.op (.const b0 0)) x s1 1 :=
    execConst (hfSmall 0 (by omega))
  have es2 : ExecWithin (B := .standard) w (.op (.const b1 1)) s1 s2 1 :=
    execConst (hfSmall 1 (by omega))
  have es3 : ExecWithin (B := .standard) w (.op (.const bU 0)) s2 s3 1 :=
    execConst (hfSmall 0 (by omega))
  let edgeUpTo (u v : ℕ) (c₁ c₂ : Fin N) : Prop :=
    c₁.val < c₂.val ∧ ∃ x' y' : Fin n,
      (x'.val < u ∨ (x'.val = u ∧ y'.val < v)) ∧
      (sccIndex G x').val = c₁.val ∧ (sccIndex G y').val = c₂.val ∧ G.Adj x' y'
  let intUpTo (u v : ℕ) (c : Fin (sccList G).length) : Prop :=
    ∃ x' y' : Fin n, (x'.val < u ∨ (x'.val = u ∧ y'.val < v)) ∧
      sccIndex G x' = c ∧ sccIndex G y' = c ∧ G.Adj x' y'
  let OInv : ℕ → Data 16 → Prop := fun u s ↦
    s.regs bN = n ∧ s.regs bPadN = N ∧ s.regs bBG = baseG ∧ s.regs bComp = baseComp ∧
    s.regs bInt = baseHasInt ∧ s.regs bCondG = baseCondG ∧ s.regs b0 = 0 ∧ s.regs b1 = 1 ∧
    (∀ c₁ c₂ : Fin N, s.mem (baseCondG + c₁.val * N + c₂.val) =
      if edgeUpTo u 0 c₁ c₂ then 1 else 0) ∧
    (∀ c : Fin (sccList G).length, s.mem (baseHasInt + c.val) =
      if intUpTo u 0 c then 1 else 0) ∧
    (∀ addr, ¬ (baseHasInt ≤ addr ∧ addr < baseHasInt + N) →
      ¬ (baseCondG ≤ addr ∧ addr < baseCondG + N * N) → s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := n * 19 + 8)
    (index := bU) (limit := bN) (body := buildCondOuter) (x := s3) OInv
    (fun s hs ↦ hs.1)
    (fun s hs hu_lt ↦ by
      set u := s.regs bU with hu_eq
      let uFin : Fin n := ⟨u, hu_lt⟩
      let c1 := (sccIndex G uFin).val
      have hc1_lt : c1 < N := lt_of_lt_of_le (sccIndex G uFin).isLt hm
      have huN : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu_lt
      have huN2 : u * n + n = (u + 1) * n := by ring
      have hCu_mem : s.mem (baseComp + u) = c1 := by
        rw [hs.2.2.2.2.2.2.2.2.2.2 _
          (hdIC.symm.not_mem_of_mem ⟨by omega, by omega⟩)
          (hdCC.symm.not_mem_of_mem ⟨by omega, by omega⟩)]
        exact hC uFin
      let p1 := s.set bAddr (baseComp + u)
      let p2 := p1.set bC1 c1
      let p3 := p2.set bRow (u * n)
      let p4 := p3.set bRow (baseG + u * n)
      let p5 := p4.set bV 0
      have ep1 : ExecWithin (B := .standard) w (.op (.bin .add bAddr bComp bU)) s p1 1 :=
        execBin (by simp [BinOp.eval, hs.2.2.2.1, hu_eq.symm]) (hfC.of_le (by omega))
      have ep2 : ExecWithin (B := .standard) w (.op (.load bC1 bAddr)) p1 p2 1 :=
        execLoad (addr := baseComp + u) (by simp [p1]) (by simpa [p1] using hCu_mem)
      have ep3 : ExecWithin (B := .standard) w (.op (.bin .mul bRow bU bN)) p2 p3 1 :=
        execBin (by simp [BinOp.eval, p2, p1, bU, bN, bC1, bAddr, hu_eq.symm, hs.1])
          (hfG.of_le (by omega))
      have ep4 : ExecWithin (B := .standard) w (.op (.bin .add bRow bBG bRow)) p3 p4 1 :=
        execBin (by simp [BinOp.eval, p3, p2, p1, bRow, bBG, bC1, bAddr, hs.2.2.1])
          (hfG.of_le (by omega))
      have ep5 : ExecWithin (B := .standard) w (.op (.copy bV b0)) p4 p5 1 :=
        execCopy (by simp [p4, p3, p2, p1, b0, bRow, bC1, bAddr, hs.2.2.2.2.2.2.1])
      let IInv : ℕ → Data 16 → Prop := fun v t ↦
        t.regs bN = n ∧ t.regs bPadN = N ∧ t.regs bBG = baseG ∧ t.regs bComp = baseComp ∧
        t.regs bInt = baseHasInt ∧ t.regs bCondG = baseCondG ∧ t.regs b0 = 0 ∧ t.regs b1 = 1 ∧
        t.regs bU = u ∧ t.regs bC1 = c1 ∧ t.regs bRow = baseG + u * n ∧
        (∀ c₁ c₂ : Fin N, t.mem (baseCondG + c₁.val * N + c₂.val) =
          if edgeUpTo u v c₁ c₂ then 1 else 0) ∧
        (∀ c : Fin (sccList G).length, t.mem (baseHasInt + c.val) =
          if intUpTo u v c then 1 else 0) ∧
        (∀ addr, ¬ (baseHasInt ≤ addr ∧ addr < baseHasInt + N) →
          ¬ (baseCondG ≤ addr ∧ addr < baseCondG + N * N) → t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := n) (T := 17)
        (index := bV) (limit := bN) (body := buildCondInner) (x := p5) IInv
        (fun t ht ↦ ht.1)
        (fun t ht hv_lt ↦ by
          set v := t.regs bV with hv_eq
          let vFin : Fin n := ⟨v, hv_lt⟩
          let c2 := (sccIndex G vFin).val
          have hc2_lt : c2 < N := lt_of_lt_of_le (sccIndex G vFin).isLt hm
          have hG_in : baseG ≤ baseG + u * n + v ∧ baseG + u * n + v < baseG + n * n := by omega
          have hG_mem : t.mem (baseG + u * n + v) = if G.Adj uFin vFin then 1 else 0 := by
            rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.2 _
              (hdIG.symm.not_mem_of_mem hG_in) (hdCG.symm.not_mem_of_mem hG_in)]
            simpa [uFin, vFin] using hG uFin vFin
          have hCv_mem : t.mem (baseComp + v) = c2 := by
            rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.2 _
              (hdIC.symm.not_mem_of_mem ⟨by omega, by omega⟩)
              (hdCC.symm.not_mem_of_mem ⟨by omega, by omega⟩)]
            exact hC vFin
          let t1 := t.set bAddr (baseG + u * n + v)
          let t2 := t1.set bVal (if G.Adj uFin vFin then 1 else 0)
          have et1 : ExecWithin (B := .standard) w (.op (.bin .add bAddr bRow bV)) t t1 1 :=
            execBin (by simp [BinOp.eval, ht.2.2.2.2.2.2.2.2.2.2.1,
              hv_eq.symm]) (hfG.of_le (by omega))
          have et2 : ExecWithin (B := .standard) w (.op (.load bVal bAddr)) t1 t2 1 :=
            execLoad (addr := baseG + u * n + v) (by simp [t1]) (by simpa [t1] using hG_mem)
          have hbr : ∃ tF : Data 16,
              ExecWithin w (.branch (.lt b0 bVal)
                (.seq (.op (.bin .add bAddr bComp bV))
                  (.seq (.op (.load bC2 bAddr))
                    (.branch (.lt bC1 bC2)
                      (.seq (.op (.bin .mul bAddr bC1 bPadN))
                        (.seq (.op (.bin .add bAddr bCondG bAddr))
                          (.seq (.op (.bin .add bAddr bAddr bC2)) (.op (.store bAddr b1)))))
                      (.branch (.eq bC1 bC2)
                        (.seq (.op (.bin .add bAddr bInt bC1)) (.op (.store bAddr b1)))
                        (.op (.const b0 0))))))
                (.op (.const b0 0))) t2 tF 13 ∧
              tF.regs bN = n ∧ tF.regs bPadN = N ∧ tF.regs bBG = baseG ∧
              tF.regs bComp = baseComp ∧ tF.regs bInt = baseHasInt ∧ tF.regs bCondG = baseCondG ∧
              tF.regs b0 = 0 ∧ tF.regs b1 = 1 ∧ tF.regs bU = u ∧ tF.regs bV = v ∧
              tF.regs bC1 = c1 ∧ tF.regs bRow = baseG + u * n ∧
              (∀ c₁ c₂ : Fin N, tF.mem (baseCondG + c₁.val * N + c₂.val) =
                if edgeUpTo u (v + 1) c₁ c₂ then 1 else 0) ∧
              (∀ c : Fin (sccList G).length, tF.mem (baseHasInt + c.val) =
                if intUpTo u (v + 1) c then 1 else 0) ∧
              (∀ addr, ¬ (baseHasInt ≤ addr ∧ addr < baseHasInt + N) →
                ¬ (baseCondG ≤ addr ∧ addr < baseCondG + N * N) → tF.mem addr = x.mem addr) := by
            have ht2_0 : t2.regs b0 = 0 := by simp [t2, t1, b0, bVal, bAddr, ht.2.2.2.2.2.2.1]
            by_cases hadj : G.Adj uFin vFin
            · let a1 := t2.set bAddr (baseComp + v)
              let a2 := a1.set bC2 c2
              have ea1 : ExecWithin (B := .standard) w (.op (.bin .add bAddr bComp bV)) t2 a1 1 :=
                execBin (by simp [BinOp.eval, t2, t1, bComp, bV, bVal, bAddr, ht.2.2.2.1,
                  hv_eq.symm])
                  (hfC.of_le (by omega))
              have ea2 : ExecWithin (B := .standard) w (.op (.load bC2 bAddr)) a1 a2 1 :=
                execLoad (addr := baseComp + v) (by simp [a1]) (by simpa [a1, t2, t1] using hCv_mem)
              have ha2_c1 : a2.regs bC1 = c1 := by
                simp [a2, a1, t2, t1, bC1, bC2, bAddr, bVal, ht.2.2.2.2.2.2.2.2.2.1]
              by_cases hlt12 : c1 < c2
              · have hc1N : (c1 + 1) * N ≤ N * N := Nat.mul_le_mul_right N hc1_lt
                have hc1N2 : c1 * N + N = (c1 + 1) * N := by ring
                let w1 := a2.set bAddr (c1 * N)
                let w2 := w1.set bAddr (baseCondG + c1 * N)
                let w3 := w2.set bAddr (baseCondG + c1 * N + c2)
                let tF := w3.write (baseCondG + c1 * N + c2) 1
                have ew1 : ExecWithin (B :=
                  .standard) w (.op (.bin .mul bAddr bC1 bPadN)) a2 w1 1 :=
                  execBin (by simp [BinOp.eval, ha2_c1, a2, a1, t2, t1, bPadN, bC2, bAddr, bVal,
                    ht.2.1]) (hfCG.of_le (by omega))
                have ew2 : ExecWithin (B :=
                  .standard) w (.op (.bin .add bAddr bCondG bAddr)) w1 w2 1 :=
                  execBin (by simp [BinOp.eval, w1, a2, a1, t2, t1, bCondG, bC2, bAddr, bVal,
                    ht.2.2.2.2.2.1]) (hfCG.of_le (by omega))
                have ew3 : ExecWithin (B :=
                  .standard) w (.op (.bin .add bAddr bAddr bC2)) w2 w3 1 :=
                  execBin (by simp [BinOp.eval, w2, w1, a2, bAddr, bC2]) (hfCG.of_le (by omega))
                have ew4 : ExecWithin (B := .standard) w (.op (.store bAddr b1)) w3 tF 1 :=
                  execStore (by simp [w3]) (by simp [w3, w2, w1, a2, a1, t2, t1, b1, bAddr, bC2,
                    bVal,
                    ht.2.2.2.2.2.2.2.1])
                have hCG_in : baseCondG ≤ baseCondG + c1 * N + c2 ∧
                    baseCondG + c1 * N + c2 < baseCondG + N * N := by omega
                refine ⟨tF, (ExecWithin.branch_pos (T := 8)
                  (by rw [Cond.holds_lt, ht2_0]; simp [t2, hadj])
                  ((ea1.seq (ea2.seq (ExecWithin.branch_pos (T := 4)
                    (by rw [Cond.holds_lt, ha2_c1]; simp [a2, hlt12])
                    (ew1.seq (ew2.seq (ew3.seq ew4)))))).mono (by decide))).mono (by decide),
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bN, bAddr, bC2, bVal, ht.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bPadN, bAddr, bC2, bVal, ht.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bBG, bAddr, bC2, bVal, ht.2.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bComp, bAddr, bC2, bVal, ht.2.2.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bInt, bAddr, bC2, bVal, ht.2.2.2.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bCondG, bAddr, bC2, bVal,
                    ht.2.2.2.2.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, b0, bAddr, bC2, bVal, ht.2.2.2.2.2.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, b1, bAddr, bC2, bVal,
                    ht.2.2.2.2.2.2.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bU, bAddr, bC2, bVal,
                    ht.2.2.2.2.2.2.2.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bV, bAddr, bC2, bVal, hv_eq.symm],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bC1, bAddr, bC2, bVal,
                    ht.2.2.2.2.2.2.2.2.2.1],
                  by simp [tF, w3, w2, w1, a2, a1, t2, t1, bRow, bAddr, bC2, bVal,
                    ht.2.2.2.2.2.2.2.2.2.2.1],
                  fun c₁ c₂ ↦ by
                    by_cases hhit : c₁.val = c1 ∧ c₂.val = c2
                    · have hadr : baseCondG + c₁.val * N + c₂.val = baseCondG + c1 * N + c2 := by
                        rw [hhit.1, hhit.2]
                      have hedge : edgeUpTo u (v + 1) c₁ c₂ :=
                        ⟨by omega, uFin, vFin, Or.inr ⟨rfl, by dsimp only [vFin]; omega⟩,
                          hhit.1.symm, hhit.2.symm, hadj⟩
                      rw [hadr]; simp [tF, hedge]
                    · have hne : baseCondG + c₁.val * N + c₂.val ≠ baseCondG + c1 * N + c2 := by
                        intro heq
                        by_cases hc : c₁.val = c1
                        · exact hhit ⟨hc, by rw [hc] at heq; omega⟩
                        · rcases lt_or_gt_of_ne hc with hlt | hgt
                          · have h1 := Nat.mul_le_mul_right N (by omega : c₁.val + 1 ≤ c1)
                            have h2 : c₁.val * N + N = (c₁.val + 1) * N := by ring
                            have := c₂.isLt; omega
                          · have h1 := Nat.mul_le_mul_right N (by omega : c1 + 1 ≤ c₁.val)
                            have h2 : c1 * N + N = (c1 + 1) * N := by ring
                            omega
                      simp only [tF, w3, w2, w1, a2, a1, t2, t1, Data.set_mem, Data.write_mem,
                        Function.update_of_ne hne]
                      rw [ht.2.2.2.2.2.2.2.2.2.2.2.1 c₁ c₂]
                      have hiff : edgeUpTo u (v + 1) c₁ c₂ ↔ edgeUpTo u v c₁ c₂ := by
                        constructor
                        · rintro ⟨hlt, x', y', hxy, hx', hy', hxyA⟩
                          refine ⟨hlt, x', y', ?_, hx', hy', hxyA⟩
                          rcases hxy with h1 | ⟨h1, h2⟩
                          · exact Or.inl h1
                          · right; refine ⟨h1, ?_⟩
                            by_contra hge
                            have hx_eq : x' = uFin := Fin.ext h1
                            have hy_eq : y' = vFin := Fin.ext (by dsimp only [vFin]; omega)
                            subst hx_eq; subst hy_eq
                            exact hhit ⟨hx'.symm, hy'.symm⟩
                        · rintro ⟨hlt, x', y', hxy, hx', hy', hxyA⟩
                          exact ⟨hlt, x', y', hxy.imp id (fun h ↦ ⟨h.1, by omega⟩), hx', hy', hxyA⟩
                      simp only [hiff],
                  fun c ↦ by
                    have hne : baseHasInt + c.val ≠ baseCondG + c1 * N + c2 := by
                      have hnot := hdICond.not_mem_of_mem (x := baseHasInt + c.val)
                        ⟨by omega, by have := lt_of_lt_of_le c.isLt hm; omega⟩
                      intro h; exact hnot (h ▸ hCG_in)
                    simp only [tF, w3, w2, w1, a2, a1, t2, t1, Data.set_mem, Data.write_mem,
                      Function.update_of_ne hne]
                    rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.1 c]
                    have hiff : intUpTo u (v + 1) c ↔ intUpTo u v c := by
                      constructor
                      · rintro ⟨x', y', hxy, hx', hy', hxyA⟩
                        refine ⟨x', y', ?_, hx', hy', hxyA⟩
                        rcases hxy with h1 | ⟨h1, h2⟩
                        · exact Or.inl h1
                        · right; refine ⟨h1, ?_⟩
                          by_contra hge
                          have hx_eq : x' = uFin := Fin.ext h1
                          have hy_eq : y' = vFin := Fin.ext (by dsimp only [vFin]; omega)
                          subst hx_eq; subst hy_eq
                          have : c1 = c2 := by dsimp only [c1, c2]; rw [hx', hy']
                          omega
                      · rintro ⟨x', y', hxy, hx', hy', hxyA⟩
                        exact ⟨x', y', hxy.imp id (fun h ↦ ⟨h.1, by omega⟩), hx', hy', hxyA⟩
                    simp only [hiff],
                  fun addr hI hCG ↦ by
                    have hne : addr ≠ baseCondG + c1 * N + c2 := fun h ↦ hCG (h ▸ hCG_in)
                    simp only [tF, w3, w2, w1, a2, a1, t2, t1, Data.set_mem, Data.write_mem,
                      Function.update_of_ne hne]
                    exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2 addr hI hCG⟩
              · have hc1_le_c2 : c1 ≤ c2 :=
                  (isSCCCondensation_sccList G).indexComponents_le_of_edge
                    ((edge_adjListOfDigraph_iff G uFin vFin).mpr hadj)
                have hc_eq : c1 = c2 := by omega
                let w1 := a2.set bAddr (baseHasInt + c1)
                let tF := w1.write (baseHasInt + c1) 1
                have ew1 : ExecWithin (B := .standard) w (.op (.bin .add bAddr bInt bC1)) a2 w1 1 :=
                  execBin (by simp [BinOp.eval, ha2_c1, a2, a1, t2, t1, bInt, bC2, bAddr, bVal,
                    ht.2.2.2.2.1]) (hfI.of_le (by omega))
                have ew2 : ExecWithin (B := .standard) w (.op (.store bAddr b1)) w1 tF 1 :=
                  execStore (by simp [w1]) (by simp [w1, a2, a1, t2, t1, b1, bAddr, bC2, bVal,
                    ht.2.2.2.2.2.2.2.1])
                have hI_in : baseHasInt ≤ baseHasInt + c1 ∧ baseHasInt + c1 < baseHasInt + N := by
                  omega
                refine ⟨tF, (ExecWithin.branch_pos (T := 8)
                  (by rw [Cond.holds_lt, ht2_0]; simp [t2, hadj])
                  ((ea1.seq (ea2.seq (ExecWithin.branch_neg (T := 4)
                    (by rw [Cond.holds_lt, ha2_c1]; simp [a2, hlt12])
                    ((ExecWithin.branch_pos (T := 2)
                      (by rw [Cond.holds_eq, ha2_c1]; simp [a2, hc_eq])
                      (ew1.seq ew2)).mono (by decide))))).mono (by decide))).mono (by decide),
                  by simp [tF, w1, a2, a1, t2, t1, bN, bAddr, bC2, bVal, ht.1],
                  by simp [tF, w1, a2, a1, t2, t1, bPadN, bAddr, bC2, bVal, ht.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, bBG, bAddr, bC2, bVal, ht.2.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, bComp, bAddr, bC2, bVal, ht.2.2.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, bInt, bAddr, bC2, bVal, ht.2.2.2.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, bCondG, bAddr, bC2, bVal, ht.2.2.2.2.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, b0, bAddr, bC2, bVal, ht.2.2.2.2.2.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, b1, bAddr, bC2, bVal, ht.2.2.2.2.2.2.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, bU, bAddr, bC2, bVal, ht.2.2.2.2.2.2.2.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, bV, bAddr, bC2, bVal, hv_eq.symm],
                  by simp [tF, w1, a2, a1, t2, t1, bC1, bAddr, bC2, bVal, ht.2.2.2.2.2.2.2.2.2.1],
                  by simp [tF, w1, a2, a1, t2, t1, bRow, bAddr, bC2, bVal,
                    ht.2.2.2.2.2.2.2.2.2.2.1],
                  fun c₁ c₂ ↦ by
                    have hCG_in := fin_addr_lt c₁ c₂
                    have hne : baseCondG + c₁.val * N + c₂.val ≠ baseHasInt + c1 := by
                      have hnot := hdICond.symm.not_mem_of_mem
                        (x := baseCondG + c₁.val * N + c₂.val) ⟨by omega, by omega⟩
                      intro h; exact hnot (h ▸ hI_in)
                    simp only [tF, w1, a2, a1, t2, t1, Data.set_mem, Data.write_mem,
                      Function.update_of_ne hne]
                    rw [ht.2.2.2.2.2.2.2.2.2.2.2.1 c₁ c₂]
                    have hiff : edgeUpTo u (v + 1) c₁ c₂ ↔ edgeUpTo u v c₁ c₂ := by
                      constructor
                      · rintro ⟨hlt, x', y', hxy, hx', hy', hxyA⟩
                        refine ⟨hlt, x', y', ?_, hx', hy', hxyA⟩
                        rcases hxy with h1 | ⟨h1, h2⟩
                        · exact Or.inl h1
                        · right; refine ⟨h1, ?_⟩
                          by_contra hge
                          have hx_eq : x' = uFin := Fin.ext h1
                          have hy_eq : y' = vFin := Fin.ext (by dsimp only [vFin]; omega)
                          subst hx_eq; subst hy_eq; omega
                      · rintro ⟨hlt, x', y', hxy, hx', hy', hxyA⟩
                        exact ⟨hlt, x', y', hxy.imp id (fun h ↦ ⟨h.1, by omega⟩), hx', hy', hxyA⟩
                    simp only [hiff],
                  fun c ↦ by
                    by_cases hcc : c.val = c1
                    · have hadr : baseHasInt + c.val = baseHasInt + c1 := by rw [hcc]
                      have hint : intUpTo u (v + 1) c :=
                        ⟨uFin, vFin, Or.inr ⟨rfl, by dsimp only [vFin]; omega⟩,
                          Fin.ext hcc.symm, Fin.ext (by dsimp only [c1, c2] at hc_eq; omega), hadj⟩
                      rw [hadr]; simp [tF, hint]
                    · have hne : baseHasInt + c.val ≠ baseHasInt + c1 := by omega
                      simp only [tF, w1, a2, a1, t2, t1, Data.set_mem, Data.write_mem,
                        Function.update_of_ne hne]
                      rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.1 c]
                      have hiff : intUpTo u (v + 1) c ↔ intUpTo u v c := by
                        constructor
                        · rintro ⟨x', y', hxy, hx', hy', hxyA⟩
                          refine ⟨x', y', ?_, hx', hy', hxyA⟩
                          rcases hxy with h1 | ⟨h1, h2⟩
                          · exact Or.inl h1
                          · right; refine ⟨h1, ?_⟩
                            by_contra hge
                            have hx_eq : x' = uFin := Fin.ext h1
                            have hy_eq : y' = vFin := Fin.ext (by dsimp only [vFin]; omega)
                            subst hx_eq; subst hy_eq
                            exact hcc (congrArg Fin.val hx').symm
                        · rintro ⟨x', y', hxy, hx', hy', hxyA⟩
                          exact ⟨x', y', hxy.imp id (fun h ↦ ⟨h.1, by omega⟩), hx', hy', hxyA⟩
                      simp only [hiff],
                  fun addr hI hCG ↦ by
                    have hne : addr ≠ baseHasInt + c1 := fun h ↦ hI (h ▸ hI_in)
                    simp only [tF, w1, a2, a1, t2, t1, Data.set_mem, Data.write_mem,
                      Function.update_of_ne hne]
                    exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2 addr hI hCG⟩
            · let tF := t2.set b0 0
              have etF : ExecWithin (B := .standard) w (.op (.const b0 0)) t2 tF 1 :=
                execConst (hfSmall 0 (by omega))
              refine ⟨tF, (ExecWithin.branch_neg (T := 1)
                (by rw [Cond.holds_lt, ht2_0]; simp [t2, hadj]) etF).mono (by decide),
                by simp [tF, t2, t1, bN, b0, bAddr, bVal, ht.1],
                by simp [tF, t2, t1, bPadN, b0, bAddr, bVal, ht.2.1],
                by simp [tF, t2, t1, bBG, b0, bAddr, bVal, ht.2.2.1],
                by simp [tF, t2, t1, bComp, b0, bAddr, bVal, ht.2.2.2.1],
                by simp [tF, t2, t1, bInt, b0, bAddr, bVal, ht.2.2.2.2.1],
                by simp [tF, t2, t1, bCondG, b0, bAddr, bVal, ht.2.2.2.2.2.1],
                by simp [tF],
                by simp [tF, t2, t1, b1, b0, bAddr, bVal, ht.2.2.2.2.2.2.2.1],
                by simp [tF, t2, t1, bU, b0, bAddr, bVal, ht.2.2.2.2.2.2.2.2.1],
                by simp [tF, t2, t1, bV, b0, bAddr, bVal, hv_eq.symm],
                by simp [tF, t2, t1, bC1, b0, bAddr, bVal, ht.2.2.2.2.2.2.2.2.2.1],
                by simp [tF, t2, t1, bRow, b0, bAddr, bVal, ht.2.2.2.2.2.2.2.2.2.2.1],
                fun c₁ c₂ ↦ by
                  simp only [tF, t2, t1, Data.set_mem]
                  rw [ht.2.2.2.2.2.2.2.2.2.2.2.1 c₁ c₂]
                  have hiff : edgeUpTo u (v + 1) c₁ c₂ ↔ edgeUpTo u v c₁ c₂ := by
                    constructor
                    · rintro ⟨hlt, x', y', hxy, hx', hy', hxyA⟩
                      refine ⟨hlt, x', y', ?_, hx', hy', hxyA⟩
                      rcases hxy with h1 | ⟨h1, h2⟩
                      · exact Or.inl h1
                      · right; refine ⟨h1, ?_⟩
                        by_contra hge
                        have hx_eq : x' = uFin := Fin.ext h1
                        have hy_eq : y' = vFin := Fin.ext (by dsimp only [vFin]; omega)
                        subst hx_eq; subst hy_eq; exact hadj hxyA
                    · rintro ⟨hlt, x', y', hxy, hx', hy', hxyA⟩
                      exact ⟨hlt, x', y', hxy.imp id (fun h ↦ ⟨h.1, by omega⟩), hx', hy', hxyA⟩
                  simp only [hiff],
                fun c ↦ by
                  simp only [tF, t2, t1, Data.set_mem]
                  rw [ht.2.2.2.2.2.2.2.2.2.2.2.2.1 c]
                  have hiff : intUpTo u (v + 1) c ↔ intUpTo u v c := by
                    constructor
                    · rintro ⟨x', y', hxy, hx', hy', hxyA⟩
                      refine ⟨x', y', ?_, hx', hy', hxyA⟩
                      rcases hxy with h1 | ⟨h1, h2⟩
                      · exact Or.inl h1
                      · right; refine ⟨h1, ?_⟩
                        by_contra hge
                        have hx_eq : x' = uFin := Fin.ext h1
                        have hy_eq : y' = vFin := Fin.ext (by dsimp only [vFin]; omega)
                        subst hx_eq; subst hy_eq; exact hadj hxyA
                    · rintro ⟨x', y', hxy, hx', hy', hxyA⟩
                      exact ⟨x', y', hxy.imp id (fun h ↦ ⟨h.1, by omega⟩), hx', hy', hxyA⟩
                  simp only [hiff],
                ht.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          obtain ⟨tF, htF_ex, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
            hbr
          let t5 := tF.set bV (v + 1)
          have et5 : ExecWithin (B := .standard) w (.op (.bin .add bV bV b1)) tF t5 1 :=
            execBin (by simp [BinOp.eval, h10, h8]) (hfSmall (v + 1) (by omega))
          refine ⟨t5, (et1.seq (et2.seq (htF_ex.seq et5))).mono (by decide),
            ⟨by simp [t5, bN, bV, h1], by simp [t5, bPadN, bV, h2], by simp [t5, bBG, bV, h3],
             by simp [t5, bComp, bV, h4], by simp [t5, bInt, bV, h5], by simp [t5, bCondG, bV, h6],
             by simp [t5, b0, bV, h7], by simp [t5, b1, bV, h8], by simp [t5, bU, bV, h9],
             by simp [t5, bC1, bV, h11], by simp [t5, bRow, bV, h12], h13, h14, h15⟩, by simp [t5]⟩)
        (by simp [p5])
        ⟨by simp [p5, p4, p3, p2, p1, bN, bV, bRow, bC1, bAddr, hs.1],
         by simp [p5, p4, p3, p2, p1, bPadN, bV, bRow, bC1, bAddr, hs.2.1],
         by simp [p5, p4, p3, p2, p1, bBG, bV, bRow, bC1, bAddr, hs.2.2.1],
         by simp [p5, p4, p3, p2, p1, bComp, bV, bRow, bC1, bAddr, hs.2.2.2.1],
         by simp [p5, p4, p3, p2, p1, bInt, bV, bRow, bC1, bAddr, hs.2.2.2.2.1],
         by simp [p5, p4, p3, p2, p1, bCondG, bV, bRow, bC1, bAddr, hs.2.2.2.2.2.1],
         by simp [p5, p4, p3, p2, p1, b0, bV, bRow, bC1, bAddr, hs.2.2.2.2.2.2.1],
         by simp [p5, p4, p3, p2, p1, b1, bV, bRow, bC1, bAddr, hs.2.2.2.2.2.2.2.1],
         by simp [p5, p4, p3, p2, p1, bU, bV, bRow, bC1, bAddr, hu_eq.symm],
         by simp [p5, p4, p3, p2, bC1, bV, bRow], by simp [p5, p4, bRow, bV],
         by simpa [p5, p4, p3, p2, p1] using hs.2.2.2.2.2.2.2.2.1,
         by simpa [p5, p4, p3, p2, p1] using hs.2.2.2.2.2.2.2.2.2.1,
         hs.2.2.2.2.2.2.2.2.2.2⟩
      let q1 := q.set bU (u + 1)
      have eq1 : ExecWithin (B := .standard) w (.op (.bin .add bU bU b1)) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.2.2.2.2.2.2.2.1, hqP.2.2.2.2.2.2.2.1])
          (hfSmall (u + 1) (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt bV bN) buildCondInner) p5 q (n * 19 + 2) :=
        hq_ex.mono (by simp [p5])
      refine ⟨q1,
        ((ep1.seq (ep2.seq (ep3.seq (ep4.seq ep5)))).seq (hq_ex'.seq eq1)).mono (by omega),
        ⟨by simp [q1, bN, bU, hqP.1], by simp [q1, bPadN, bU, hqP.2.1],
         by simp [q1, bBG, bU, hqP.2.2.1], by simp [q1, bComp, bU, hqP.2.2.2.1],
         by simp [q1, bInt, bU, hqP.2.2.2.2.1], by simp [q1, bCondG, bU, hqP.2.2.2.2.2.1],
         by simp [q1, b0, bU, hqP.2.2.2.2.2.2.1], by simp [q1, b1, bU, hqP.2.2.2.2.2.2.2.1],
         fun c₁ c₂ ↦ by
           have hiff : edgeUpTo (u + 1) 0 c₁ c₂ ↔ edgeUpTo u n c₁ c₂ := by
             simp only [edgeUpTo]; constructor <;> rintro ⟨hlt, x', y', hxy, hx', hy', ha⟩ <;>
               refine ⟨hlt, x', y', ?_, hx', hy', ha⟩
             · rcases hxy with h1 | ⟨_, h2⟩
               · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h' | h'
                 · exact Or.inl h'
                 · exact Or.inr ⟨h', y'.isLt⟩
               · omega
             · rcases hxy with h1 | ⟨h1, _⟩ <;> exact Or.inl (by omega)
           simpa [q1, hiff] using hqP.2.2.2.2.2.2.2.2.2.2.2.1 c₁ c₂,
         fun c ↦ by
           have hiff : intUpTo (u + 1) 0 c ↔ intUpTo u n c := by
             simp only [intUpTo]; constructor <;> rintro ⟨x', y', hxy, hx', hy', ha⟩ <;>
               refine ⟨x', y', ?_, hx', hy', ha⟩
             · rcases hxy with h1 | ⟨_, h2⟩
               · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h' | h'
                 · exact Or.inl h'
                 · exact Or.inr ⟨h', y'.isLt⟩
               · omega
             · rcases hxy with h1 | ⟨h1, _⟩ <;> exact Or.inl (by omega)
           simpa [q1, hiff] using hqP.2.2.2.2.2.2.2.2.2.2.2.2.1 c,
         hqP.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [s3])
    ⟨by simp [s3, s2, s1, bN, bU, b1, b0, hN], by simp [s3, s2, s1, bPadN, bU, b1, b0, hPadN],
     by simp [s3, s2, s1, bBG, bU, b1, b0, hBG], by simp [s3, s2, s1, bComp, bU, b1, b0, hComp],
     by simp [s3, s2, s1, bInt, bU, b1, b0, hInt], by simp [s3, s2, s1, bCondG, bU, b1, b0, hCondG],
     by simp [s3, s2, s1, b0, bU, b1], by simp [s3, s2, b1, bU],
     fun c₁ c₂ ↦ by
       have hno : ¬ edgeUpTo (s3.regs bU) 0 c₁ c₂ := by
         rintro ⟨_, _, _, hxy, _⟩; simp [s3] at hxy
       have hin := fin_addr_lt c₁ c₂
       simp only [s3, s2, s1, Data.set_mem, hno, ite_false]
       rw [Nat.add_assoc]; exact hCond0 (c₁.val * N + c₂.val) hin,
     fun c ↦ by
       have hno : ¬ intUpTo (s3.regs bU) 0 c := by
         rintro ⟨_, _, hxy, _⟩; simp [s3] at hxy
       simp only [s3, s2, s1, Data.set_mem, hno, ite_false]
       exact hInt0 c.val (lt_of_lt_of_le c.isLt hm),
     fun _ _ _ ↦ rfl⟩
  have hz_ex' : ExecWithin w (.loop (.lt bU bN) buildCondOuter) s3 z (n * (n * 19 + 10) + 2) :=
    hz_ex.mono (by simp [s3])
  refine ⟨z, ((es1.seq (es2.seq es3)).seq hz_ex').mono (by omega), fun c₁ c₂ ↦ ?_, fun c ↦ ?_,
    hzP.2.2.2.2.2.2.2.2.2.2⟩
  · have hiff : edgeUpTo n 0 c₁ c₂ ↔ (padDigraph N hm (condensationDigraph G)).Adj c₁ c₂ := by
      simp only [edgeUpTo, padDigraph_adj_iff, condensationDigraph_adj_iff]
      constructor
      · rintro ⟨hlt, x', y', _, hx', hy', ha⟩
        refine ⟨hx' ▸ (sccIndex G x').isLt, hy' ▸ (sccIndex G y').isLt,
          Fin.mk_lt_mk.mpr hlt, x', y', Fin.ext hx', Fin.ext hy', ha⟩
      · rintro ⟨_, _, hlt, x', y', hx', hy', ha⟩
        exact ⟨hlt, x', y', Or.inl x'.isLt, congrArg Fin.val hx', congrArg Fin.val hy', ha⟩
    simpa [hiff] using hzP.2.2.2.2.2.2.2.2.1 c₁ c₂
  · have hiff : intUpTo n 0 c ↔ sccHasInternalEdge G c := by
      simp only [intUpTo, sccHasInternalEdge_iff]
      constructor
      · rintro ⟨x', y', _, hx', hy', ha⟩; exact ⟨x', y', hx', hy', ha⟩
      · rintro ⟨x', y', hx', hy', ha⟩; exact ⟨x', y', Or.inl x'.isLt, hx', hy', ha⟩
    simpa [hiff] using hzP.2.2.2.2.2.2.2.2.2.1 c

end BuildCond

end Papers.arxiv_2606_25612

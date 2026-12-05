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

public import Papers.arxiv_2606_25612.WordRAMWitnessSub
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Word-RAM Active-Set Initialization, `halvingScore` Counting, and Filtering

This module compiles the linear-time active-set initialization (`initActiveCode`) and the unified
`halvingBand` score-and-filter scanner (`bandScanCode`) used by the deterministic Word-RAM witness
algorithm (`WordRAMWitness.lean`, **Theorem 1.2**, `thm:witness-det`, `main.tex:385-387`).

## Main definitions

* `Papers.arxiv_2606_25612.initActiveCode`
* `Papers.arxiv_2606_25612.bandScanCode`

## Main results

* `Papers.arxiv_2606_25612.initActiveCode_spec`
* `Papers.arxiv_2606_25612.bandScanCode_spec`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

section ActiveAndScore

private abbrev iaSz : Fin 14 := 0
private abbrev iaN : Fin 14 := 1
private abbrev iaLo : Fin 14 := 2
private abbrev iaHi : Fin 14 := 3
private abbrev iaBaseW : Fin 14 := 4
private abbrev iaBaseC0 : Fin 14 := 5
private abbrev iaBaseAct : Fin 14 := 6
private abbrev iaI : Fin 14 := 7
private abbrev iaAddr : Fin 14 := 8
private abbrev iaVal : Fin 14 := 9
private abbrev iaFlag : Fin 14 := 10
private abbrev iaOne : Fin 14 := 11

private def initActiveBody : Code .standard 14 :=
  ram[
    iaFlag ← #0;
    iaAddr ← iaBaseW + iaI;
    iaVal ← *iaAddr;
    if iaVal = iaN then [
      iaAddr ← iaBaseC0 + iaI;
      iaVal ← *iaAddr;
      if iaVal < iaLo then [ iaFlag ← #0 ] else [
        if iaVal < iaHi then [ iaFlag ← #1 ] else [ iaFlag ← #0 ]
      ]
    ] else [ iaFlag ← #0 ];
    iaAddr ← iaBaseAct + iaI;
    *iaAddr ← iaFlag;
    iaI ← iaI + iaOne
  ]

/-- Initialize the active indicator array for dyadic bucket `[lo, hi)`
(`regs 0..6 = sz, n, lo, hi, baseW, baseC0, baseAct`) in `sz * 17 + 4` instructions. -/
def initActiveCode : Code .standard 14 :=
  ram[
    iaI ← #0;
    iaOne ← #1;
    while iaI < iaSz do [ ⟪initActiveBody⟫ ]
  ]

theorem isRandFree_initActiveCode : initActiveCode.IsRandFree := by decide +kernel

theorem not_readsWidth_initActiveCode : ¬ initActiveCode.ReadsWidth := by decide +kernel

theorem initActiveCode_spec {a n lo hi w : ℕ} (W : Matrix (Fin a) (Fin n) (Option (Fin n)))
    (C₀ : Matrix (Fin a) (Fin n) ℕ) (baseW baseC0 baseAct : ℕ)
    (hdAW : DisjointRange baseAct (a * n) baseW (a * n))
    (hdAC : DisjointRange baseAct (a * n) baseC0 (a * n))
    (hfit : Fits w (max (max (baseW + a * n) (baseC0 + a * n)) (baseAct + a * n) + 4))
    {x : Data 14}
    (h0 : x.regs 0 = a * n) (h1 : x.regs 1 = n) (h2 : x.regs 2 = lo) (h3 : x.regs 3 = hi)
    (h4 : x.regs 4 = baseW) (h5 : x.regs 5 = baseC0) (h6 : x.regs 6 = baseAct)
    (hW : WitnessMatAt W baseW x.mem) (hC0 : MatAt C₀ baseC0 x.mem) :
    ∃ y : Data 14,
      ExecWithin w initActiveCode x y (a * n * 17 + 4) ∧
      ActiveAt ((Finset.univ : Finset (Fin a × Fin n)).filter fun ij ↦
        (W ij.1 ij.2).isNone && decide (lo ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < hi))
        baseAct y.mem ∧
      ∀ addr, ¬ (baseAct ≤ addr ∧ addr < baseAct + a * n) → y.mem addr = x.mem addr := by
  have h0' : x.regs iaSz = a * n := h0
  have h1' : x.regs iaN = n := h1
  have h2' : x.regs iaLo = lo := h2
  have h3' : x.regs iaHi = hi := h3
  have h4' : x.regs iaBaseW = baseW := h4
  have h5' : x.regs iaBaseC0 = baseC0 := h5
  have h6' : x.regs iaBaseAct = baseAct := h6
  let s1 := x.set iaI 0
  let s2 := s1.set iaOne 1
  have hs1 : ExecWithin (B := .standard) w (ram[ iaI ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have hs2 : ExecWithin (B := .standard) w (ram[ iaOne ← #1 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  let actSet : Finset (Fin a × Fin n) := Finset.univ.filter fun ij ↦
    (W ij.1 ij.2).isNone && decide (lo ≤ C₀ ij.1 ij.2 ∧ C₀ ij.1 ij.2 < hi)
  let enc (idx : ℕ) : ℕ :=
    if h : idx < a * n then
      let i : Fin a := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j : Fin n := ⟨idx % n, Nat.mod_lt idx (by
        by_contra hn0; simp [show n = 0 by omega] at h)⟩
      if (i, j) ∈ actSet then 1 else 0
    else 0
  let Inv : ℕ → Data 14 → Prop := fun idx s ↦
    s.regs iaSz = a * n ∧ s.regs iaN = n ∧ s.regs iaLo = lo ∧ s.regs iaHi = hi ∧
    s.regs iaBaseW = baseW ∧ s.regs iaBaseC0 = baseC0 ∧ s.regs iaBaseAct = baseAct ∧
    s.regs iaOne = 1 ∧ (∀ t < idx, s.mem (baseAct + t) = enc t) ∧
    ∀ addr, ¬ (baseAct ≤ addr ∧ addr < baseAct + idx) → s.mem addr = x.mem addr
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := a * n) (T := 15)
    (index := iaI) (limit := iaSz) (body := initActiveBody) (x := s2) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set idx := s.regs iaI with hidx_eq
      have hn_pos : 0 < n := by by_contra h0n; simp [show n = 0 by omega] at hlt
      let i : Fin a := ⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
      have hidx_eq_ij : i.val * n + j.val = idx := by
        dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
      have hmaxW : baseW + a * n ≤ max (max (baseW + a * n) (baseC0 + a * n)) (baseAct + a * n) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hmaxC : baseC0 + a * n ≤ max (max (baseW + a * n) (baseC0 + a * n)) (baseAct + a * n) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hmaxA : baseAct + a * n ≤ max (max (baseW + a * n) (baseC0 + a * n)) (baseAct + a * n) :=
        le_max_right _ _
      have hW_cur : s.mem (baseW + idx) = match W i j with | none => n | some k => k.val := by
        have hnotA := hdAW.symm.not_mem_of_mem
          (show baseW ≤ baseW + idx ∧ baseW + idx < baseW + a * n by omega)
        rw [hs.2.2.2.2.2.2.2.2.2 _ (fun hb ↦ hnotA ⟨hb.1, by omega⟩), ← hidx_eq_ij, ← Nat.add_assoc]
        exact hW i j
      have hC_cur : s.mem (baseC0 + idx) = C₀ i j := by
        have hnotA := hdAC.symm.not_mem_of_mem (show baseC0 ≤ baseC0 + idx ∧
          baseC0 + idx < baseC0 + a * n by omega)
        rw [hs.2.2.2.2.2.2.2.2.2 _ (fun hb ↦ hnotA ⟨hb.1, by omega⟩), ← hidx_eq_ij, ← Nat.add_assoc]
        exact hC0 i j
      set wVal := match W i j with | none => n | some k => k.val
      let t1 := s.set iaFlag 0
      let t2 := t1.set iaAddr (baseW + idx)
      let t3 := t2.set iaVal wVal
      have ht1 : ExecWithin (B := .standard) w (ram[ iaFlag ← #0 ]) s t1 1 :=
        execConst (hfit.of_le (by omega))
      have ht2 : ExecWithin (B := .standard) w (ram[ iaAddr ← iaBaseW + iaI ]) t1 t2 1 :=
        execBin (by wram_simp [BinOp.eval, t1, hs.2.2.2.2.1, hidx_eq.symm]) (hfit.of_le (by omega))
      have ht3 : ExecWithin (B := .standard) w (ram[ iaVal ← *iaAddr ]) t2 t3 1 :=
        execLoad (addr := baseW + idx) (by wram_simp [t2]) (by simpa [t2, t1] using hW_cur)
      have henc_ij : enc idx = if (i, j) ∈ actSet then 1 else 0 := by
        simp only [enc, hlt, dite_true, i, j]
      have hbr : ∃ t4 : Data 14,
          ExecWithin (B := .standard) w
            (ram[ if iaVal = iaN then [
              iaAddr ← iaBaseC0 + iaI; iaVal ← *iaAddr;
              if iaVal < iaLo then [ iaFlag ← #0 ] else [
                if iaVal < iaHi then [ iaFlag ← #1 ] else [ iaFlag ← #0 ]
              ]
            ] else [ iaFlag ← #0 ] ]) t3 t4 9 ∧
          t4.regs iaSz = a * n ∧ t4.regs iaN = n ∧ t4.regs iaLo = lo ∧ t4.regs iaHi = hi ∧
          t4.regs iaBaseW = baseW ∧ t4.regs iaBaseC0 = baseC0 ∧ t4.regs iaBaseAct = baseAct ∧
          t4.regs iaOne = 1 ∧ t4.regs iaI = idx ∧ t4.regs iaFlag = enc idx ∧ t4.mem = s.mem := by
        cases hWij : W i j with
        | some k =>
          have hne : wVal ≠ n := by simp [wVal, hWij]; have := k.isLt; omega
          have henc0 : enc idx = 0 := by rw [henc_ij]; simp [actSet, hWij]
          let t4 := t3.set iaFlag 0
          refine ⟨t4, (ExecWithin.branch_neg (T := 1)
            (by wram_simp [Cond.holds_eq, t3, t2, t1, hs.2.1, hne])
            (execConst (hfit.of_le (by omega)))).mono (by omega),
            by wram_simp [t4, t3, t2, t1, hs.1], by wram_simp [t4, t3, t2, t1, hs.2.1],
            by wram_simp [t4, t3, t2, t1, hs.2.2.1], by wram_simp [t4, t3, t2, t1, hs.2.2.2.1],
            by wram_simp [t4, t3, t2, t1, hs.2.2.2.2.1],
            by wram_simp [t4, t3, t2, t1, hs.2.2.2.2.2.1],
            by wram_simp [t4, t3, t2, t1, hs.2.2.2.2.2.2.1],
            by wram_simp [t4, t3, t2, t1, hs.2.2.2.2.2.2.2.1],
            by wram_simp [t4, t3, t2, t1, hidx_eq.symm],
            by wram_simp [t4, henc0], by simp [t4, t3, t2, t1]⟩
        | none =>
          have hwN : wVal = n := by simp [wVal, hWij]
          let u1 := t3.set iaAddr (baseC0 + idx)
          let u2 := u1.set iaVal (C₀ i j)
          have hu1 : ExecWithin (B := .standard) w (ram[ iaAddr ← iaBaseC0 + iaI ]) t3 u1 1 :=
            execBin (by wram_simp [BinOp.eval, t3, t2, t1, hs.2.2.2.2.2.1, hidx_eq.symm])
              (hfit.of_le (by omega))
          have hu2 : ExecWithin (B := .standard) w (ram[ iaVal ← *iaAddr ]) u1 u2 1 :=
            execLoad (addr := baseC0 + idx) (by wram_simp [u1])
              (by simpa [u1, t3, t2, t1] using hC_cur)
          let t4 := u2.set iaFlag (enc idx)
          have hinner : ExecWithin (B := .standard) w
              (ram[ if iaVal < iaLo then [ iaFlag ← #0 ] else [
                if iaVal < iaHi then [ iaFlag ← #1 ] else [ iaFlag ← #0 ] ] ]) u2 t4 5 := by
            by_cases hlo : C₀ i j < lo
            · have henc0 : enc idx = 0 := by rw [henc_ij]; simp [actSet, hWij]; omega
              refine (ExecWithin.branch_pos (T := 1)
                (by wram_simp [Cond.holds_lt, u2, u1, t3, t2, t1, hs.2.2.1]; exact hlo)
                (by
                  rw [show t4 = u2.set iaFlag 0 by simp [t4, henc0]]
                  exact execConst (hfit.of_le (by omega)))).mono (by omega)
            · refine (ExecWithin.branch_neg (T := 3)
                (by wram_simp [Cond.holds_lt, u2, u1, t3, t2, t1, hs.2.2.1]; exact hlo) ?_).mono
                (by omega)
              by_cases hhi : C₀ i j < hi
              · have henc1 : enc idx = 1 := by
                  rw [henc_ij]; simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and,
                    hWij, Option.isNone_none, Bool.true_and, decide_eq_true_eq]
                  have : lo ≤ C₀ i j ∧ C₀ i j < hi := ⟨by omega, hhi⟩
                  simp [this]
                refine (ExecWithin.branch_pos (T := 1)
                  (by wram_simp [Cond.holds_lt, u2, u1, t3, t2, t1, hs.2.2.2.1]; exact hhi)
                  (by
                    rw [show t4 = u2.set iaFlag 1 by simp [t4, henc1]]
                    exact execConst (hfit.of_le (by omega)))).mono (by omega)
              · have henc0 : enc idx = 0 := by rw [henc_ij]; simp [actSet, hWij, hhi]
                refine (ExecWithin.branch_neg (T := 1)
                  (by wram_simp [Cond.holds_lt, u2, u1, t3, t2, t1, hs.2.2.2.1]; exact hhi)
                  (by
                    rw [show t4 = u2.set iaFlag 0 by simp [t4, henc0]]
                    exact execConst (hfit.of_le (by omega)))).mono (by omega)
          refine ⟨t4, (ExecWithin.branch_pos (T := 7)
            (by wram_simp [Cond.holds_eq, t3, t2, t1, hs.2.1, hwN])
            (hu1.seq (hu2.seq hinner))).mono (by omega),
            by wram_simp [t4, u2, u1, t3, t2, t1, hs.1],
            by wram_simp [t4, u2, u1, t3, t2, t1, hs.2.1],
            by wram_simp [t4, u2, u1, t3, t2, t1, hs.2.2.1],
            by wram_simp [t4, u2, u1, t3, t2, t1, hs.2.2.2.1],
            by wram_simp [t4, u2, u1, t3, t2, t1, hs.2.2.2.2.1],
            by wram_simp [t4, u2, u1, t3, t2, t1, hs.2.2.2.2.2.1],
            by wram_simp [t4, u2, u1, t3, t2, t1, hs.2.2.2.2.2.2.1],
            by wram_simp [t4, u2, u1, t3, t2, t1, hs.2.2.2.2.2.2.2.1],
            by wram_simp [t4, u2, u1, t3, t2, t1, hidx_eq.symm],
            by wram_simp [t4], by simp [t4, u2, u1, t3, t2, t1]⟩
      obtain ⟨t4, ht4_ex, h4Sz, h4N, h4Lo, h4Hi, h4W, h4C, h4A, h4One, h4I, h4Fl, h4Mem⟩ := hbr
      let t5 := t4.set iaAddr (baseAct + idx)
      let t6 := t5.write (baseAct + idx) (enc idx)
      let t7 := t6.set iaI (idx + 1)
      have ht5 : ExecWithin (B := .standard) w (ram[ iaAddr ← iaBaseAct + iaI ]) t4 t5 1 :=
        execBin (by simp [BinOp.eval, h4A, h4I]) (hfit.of_le (by omega))
      have ht6 : ExecWithin (B := .standard) w (ram[ *iaAddr ← iaFlag ]) t5 t6 1 :=
        execStore (by wram_simp [t5]) (by wram_simp [t5, h4Fl])
      have ht7 : ExecWithin (B := .standard) w (ram[ iaI ← iaI + iaOne ]) t6 t7 1 :=
        execBin (by wram_simp [BinOp.eval, t6, t5, h4I, h4One]) (hfit.of_le (by omega))
      refine ⟨t7, (ht1.seq (ht2.seq (ht3.seq (ht4_ex.seq (ht5.seq (ht6.seq ht7)))))).mono
        (by omega),
        ⟨by wram_simp [t7, t6, t5, h4Sz], by wram_simp [t7, t6, t5, h4N],
          by wram_simp [t7, t6, t5, h4Lo], by wram_simp [t7, t6, t5, h4Hi],
          by wram_simp [t7, t6, t5, h4W], by wram_simp [t7, t6, t5, h4C],
          by wram_simp [t7, t6, t5, h4A], by wram_simp [t7, t6, t5, h4One],
          fun t ht ↦ ?_, fun addr haddr ↦ ?_⟩, by wram_simp [t7]⟩
      · by_cases hti : t = idx
        · subst hti; simp [t7, t6]
        · have hne : baseAct + t ≠ baseAct + idx := by omega
          simp only [t7, t6, t5, Data.set_mem, Data.write_mem, Function.update_of_ne hne, h4Mem]
          exact hs.2.2.2.2.2.2.2.2.1 t (by omega)
      · have hne : addr ≠ baseAct + idx := by omega
        simp only [t7, t6, t5, Data.set_mem, Data.write_mem, Function.update_of_ne hne, h4Mem]
        exact hs.2.2.2.2.2.2.2.2.2 addr (by omega))
    (by wram_simp [s2, s1]; exact Nat.zero_le (a * n))
    ⟨by wram_simp [s2, s1, h0'], by wram_simp [s2, s1, h1'], by wram_simp [s2, s1, h2'],
      by wram_simp [s2, s1, h3'], by wram_simp [s2, s1, h4'], by wram_simp [s2, s1, h5'],
      by wram_simp [s2, s1, h6'], by wram_simp [s2],
      fun _ ht ↦ by wram_simp [s2, s1] at ht, fun _ _ ↦ rfl⟩
  refine ⟨y, (hs1.seq (hs2.seq hy_ex)).mono ?_, fun i j ↦ ?_, hyP.2.2.2.2.2.2.2.2.2⟩
  · have hi2 : s2.regs iaI = 0 := by wram_simp [s2, s1]
    rw [hi2, Nat.sub_zero]; omega
  · have hlt_ij : i.val * n + j.val < a * n := by
      have hmul : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
      have hadd : i.val * n + n = (i.val + 1) * n := by ring
      have hj := j.isLt
      omega
    have hmem := hyP.2.2.2.2.2.2.2.2.1 (i.val * n + j.val) hlt_ij
    rw [Nat.add_assoc, hmem]
    simp only [enc, hlt_ij, dite_true]
    have hi_eq : (⟨(i.val * n + j.val) / n,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n a]; exact hlt_ij)⟩ : Fin a) = i := by
      ext; dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div (by have := j.isLt; omega),
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hj_eq : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ (by have := j.isLt; omega)⟩ : Fin n) =
        j := by
      ext; dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hi_eq, hj_eq]

private abbrev hsSz : Fin 18 := 0
private abbrev hsK : Fin 18 := 1
private abbrev hsBaseAct : Fin 18 := 2
private abbrev hsBaseC : Fin 18 := 3
private abbrev hsBaseC2 : Fin 18 := 4
private abbrev hsWrite : Fin 18 := 5
private abbrev hsScore : Fin 18 := 6
private abbrev hsI : Fin 18 := 7
private abbrev hsOne : Fin 18 := 8
private abbrev hsAddr : Fin 18 := 9
private abbrev hsAct : Fin 18 := 10
private abbrev hsC : Fin 18 := 11
private abbrev hsC2 : Fin 18 := 12
private abbrev hsK4m : Fin 18 := 13
private abbrev hsK4p : Fin 18 := 14
private abbrev hsK8 : Fin 18 := 15
private abbrev hsLhs : Fin 18 := 16
private abbrev hsMid : Fin 18 := 17

private def clearActSnippet : Code .standard 18 :=
  ram[
    if hsWrite = hsOne then [
      hsAddr ← hsBaseAct + hsI;
      hsAct ← #0;
      *hsAddr ← hsAct
    ] else [ hsOne ← #1 ]
  ]

private def bandScanBody : Code .standard 18 :=
  ram[
    hsAddr ← hsBaseAct + hsI;
    hsAct ← *hsAddr;
    if hsAct = hsOne then [
      hsAddr ← hsBaseC + hsI;
      hsC ← *hsAddr;
      hsAddr ← hsBaseC2 + hsI;
      hsC2 ← *hsAddr;
      hsLhs ← hsK4m * hsC;
      hsMid ← hsK8 * hsC2;
      hsMid ← hsMid + hsOne;
      if hsLhs < hsMid then [
        hsMid ← hsK8 * hsC2;
        hsLhs ← hsK4p * hsC;
        hsLhs ← hsLhs + hsOne;
        if hsMid < hsLhs then [
          hsScore ← hsScore + hsOne
        ] else [ ⟪clearActSnippet⟫ ]
      ] else [ ⟪clearActSnippet⟫ ]
    ] else [ hsOne ← #1 ];
    hsI ← hsI + hsOne
  ]

/-- Unified `halvingBand` scan over `sz = a * n` entries (`regs 0..5 = sz, K, baseAct, baseC,
baseC2, writeFlag`; output `reg 6 = score`). When `writeFlag ≠ 1`, memory is unchanged and `reg 6`
counts active pairs satisfying `halvingBand`; when `writeFlag = 1`, `baseAct` is also filtered in
place. Runs in `sz * 27 + 10` instructions. -/
def bandScanCode : Code .standard 18 :=
  ram[
    hsScore ← #0;
    hsI ← #0;
    hsOne ← #1;
    hsLhs ← #4;
    hsK4m ← hsLhs * hsK;
    hsK4p ← hsK4m + hsOne;
    hsK8 ← hsK4m + hsK4m;
    hsK4m ← hsK4m - hsOne;
    while hsI < hsSz do [ ⟪bandScanBody⟫ ]
  ]

theorem isRandFree_bandScanCode : bandScanCode.IsRandFree := by decide +kernel

theorem not_readsWidth_bandScanCode : ¬ bandScanCode.ReadsWidth := by decide +kernel

private theorem clearAct_spec {writeFlag baseAct idx w : ℕ}
    (hfit : Fits w (baseAct + idx + 2)) {s : Data 18}
    (hBaseA : s.regs hsBaseAct = baseAct) (hI : s.regs hsI = idx)
    (hWrite : s.regs hsWrite = writeFlag) (hOne : s.regs hsOne = 1) :
    ∃ t : Data 18,
      ExecWithin w clearActSnippet s t 4 ∧
      (∀ r : Fin 18, r ≠ hsAddr → r ≠ hsAct → t.regs r = s.regs r) ∧
      (writeFlag ≠ 1 → t.mem = s.mem) ∧
      (writeFlag = 1 → t.mem (baseAct + idx) = 0 ∧
        ∀ addr, addr ≠ baseAct + idx → t.mem addr = s.mem addr) := by
  dsimp only [clearActSnippet]
  by_cases hw : writeFlag = 1
  · let t1 := s.set hsAddr (baseAct + idx)
    let t2 := t1.set hsAct 0
    let t3 := t2.write (baseAct + idx) 0
    have e1 : ExecWithin (B := .standard) w (ram[ hsAddr ← hsBaseAct + hsI ]) s t1 1 :=
      execBin (by simp [BinOp.eval, hBaseA, hI]) (hfit.of_le (by omega))
    have e2 : ExecWithin (B := .standard) w (ram[ hsAct ← #0 ]) t1 t2 1 :=
      execConst (hfit.of_le (by omega))
    have e3 : ExecWithin (B := .standard) w (ram[ *hsAddr ← hsAct ]) t2 t3 1 :=
      execStore (by wram_simp [t2, t1]) (by wram_simp [t2])
    refine ⟨t3, (ExecWithin.branch_pos (T := 3) (by simp [Cond.holds_eq, hWrite, hOne, hw])
      (e1.seq (e2.seq e3))).mono (by omega), fun r h1 h2 ↦ by
        simp only [t3, t2, t1, Data.write_regs, Data.set_regs, Function.update_of_ne h2,
          Function.update_of_ne h1],
      fun hne ↦ absurd hw hne, fun _ ↦ ⟨by simp [t3], fun addr hne ↦ by
        simp [t3, t2, t1, Function.update_of_ne hne]⟩⟩
  · let t1 := s.set hsOne 1
    refine ⟨t1, (ExecWithin.branch_neg (T := 1) (by simp [Cond.holds_eq, hWrite, hOne, hw])
      (execConst (hfit.of_le (by omega)))).mono (by omega), fun r _ _ ↦ by
        by_cases hr : r = hsOne
        · subst hr; simp [t1, hOne]
        · simp [t1, Function.update_of_ne hr],
      fun _ ↦ rfl, fun heq ↦ absurd heq hw⟩

theorem bandScanCode_spec {a n K writeFlag w : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (act : Finset (Fin a × Fin n)) (C C2 : Matrix (Fin a) (Fin n) ℕ)
    (hC_bd : ∀ i j, C i j ≤ n) (hC2_bd : ∀ i j, C2 i j ≤ n)
    (baseAct baseC baseC2 : ℕ)
    (hdAC : DisjointRange baseAct (a * n) baseC (a * n))
    (hdAC2 : DisjointRange baseAct (a * n) baseC2 (a * n))
    (hfit : Fits w (max (max (baseAct + a * n) (baseC + a * n)) (baseC2 + a * n) +
      8 * K * n + a * n + 16))
    {x : Data 18}
    (h0 : x.regs 0 = a * n) (h1 : x.regs 1 = K) (h2 : x.regs 2 = baseAct)
    (h3 : x.regs 3 = baseC) (h4 : x.regs 4 = baseC2) (h5 : x.regs 5 = writeFlag)
    (hAct : ActiveAt act baseAct x.mem) (hC : MatAt C baseC x.mem) (hC2 : MatAt C2 baseC2 x.mem) :
    ∃ y : Data 18,
      ExecWithin w bandScanCode x y (a * n * 27 + 10) ∧
      y.regs 6 = (act.filter fun ij ↦ halvingBand K (C ij.1 ij.2) (C2 ij.1 ij.2) = true).card ∧
      (writeFlag ≠ 1 → y.mem = x.mem) ∧
      (writeFlag = 1 →
        ActiveAt (act.filter fun ij ↦ halvingBand K (C ij.1 ij.2) (C2 ij.1 ij.2) = true)
          baseAct y.mem ∧
        ∀ addr, ¬ (baseAct ≤ addr ∧ addr < baseAct + a * n) → y.mem addr = x.mem addr) := by
  have h0' : x.regs hsSz = a * n := h0
  have h1' : x.regs hsK = K := h1
  have h2' : x.regs hsBaseAct = baseAct := h2
  have h3' : x.regs hsBaseC = baseC := h3
  have h4' : x.regs hsBaseC2 = baseC2 := h4
  have h5' : x.regs hsWrite = writeFlag := h5
  have h8K_le : 8 * K ≤ 8 * K * n := Nat.le_mul_of_pos_right (8 * K) hn
  let s1 := x.set hsScore 0
  let s2 := s1.set hsI 0
  let s3 := s2.set hsOne 1
  let s4 := s3.set hsLhs 4
  let s5 := s4.set hsK4m (4 * K)
  let s6 := s5.set hsK4p (4 * K + 1)
  let s7 := s6.set hsK8 (8 * K)
  let s8 := s7.set hsK4m (4 * K - 1)
  have e1 : ExecWithin (B := .standard) w (ram[ hsScore ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have e2 : ExecWithin (B := .standard) w (ram[ hsI ← #0 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  have e3 : ExecWithin (B := .standard) w (ram[ hsOne ← #1 ]) s2 s3 1 :=
    execConst (hfit.of_le (by omega))
  have e4 : ExecWithin (B := .standard) w (ram[ hsLhs ← #4 ]) s3 s4 1 :=
    execConst (hfit.of_le (by omega))
  have e5 : ExecWithin (B := .standard) w (ram[ hsK4m ← hsLhs * hsK ]) s4 s5 1 :=
    execBin (by wram_simp [BinOp.eval, s4, s3, s2, s1, h1']) (hfit.of_le (by omega))
  have e6 : ExecWithin (B := .standard) w (ram[ hsK4p ← hsK4m + hsOne ]) s5 s6 1 :=
    execBin (by wram_simp [BinOp.eval, s5, s4, s3]) (hfit.of_le (by omega))
  have e7 : ExecWithin (B := .standard) w (ram[ hsK8 ← hsK4m + hsK4m ]) s6 s7 1 :=
    execBin (by wram_simp [BinOp.eval, s6, s5]; omega) (hfit.of_le (by omega))
  have e8 : ExecWithin (B := .standard) w (ram[ hsK4m ← hsK4m - hsOne ]) s7 s8 1 :=
    execBin (by wram_simp [BinOp.eval, s7, s6, s5, s4, s3]) (hfit.of_le (by omega))
  let surv : Finset (Fin a × Fin n) :=
    act.filter fun ij ↦ halvingBand K (C ij.1 ij.2) (C2 ij.1 ij.2) = true
  let idxToPair (idx : ℕ) (h : idx < a * n) : Fin a × Fin n :=
    (⟨idx / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩, ⟨idx % n, Nat.mod_lt idx hn⟩)
  let prefScore (k : ℕ) : ℕ :=
    ∑ t ∈ Finset.range k, if h : t < a * n then if idxToPair t h ∈ surv then 1 else 0 else 0
  let Inv : ℕ → Data 18 → Prop := fun idx s ↦
    s.regs hsSz = a * n ∧ s.regs hsBaseAct = baseAct ∧ s.regs hsBaseC = baseC ∧
    s.regs hsBaseC2 = baseC2 ∧ s.regs hsWrite = writeFlag ∧ s.regs hsOne = 1 ∧
    s.regs hsK4m = 4 * K - 1 ∧ s.regs hsK4p = 4 * K + 1 ∧ s.regs hsK8 = 8 * K ∧
    s.regs hsScore = prefScore idx ∧
    (writeFlag ≠ 1 → s.mem = x.mem) ∧
    (writeFlag = 1 →
      (∀ t (ht : t < idx) (ht' : t < a * n),
        s.mem (baseAct + t) = if idxToPair t ht' ∈ surv then 1 else 0) ∧
      ∀ addr, ¬ (baseAct ≤ addr ∧ addr < baseAct + idx) → s.mem addr = x.mem addr)
  have hpref_le : ∀ k, k ≤ a * n → prefScore k ≤ k := fun k _ ↦ by
    dsimp only [prefScore]
    calc ∑ t ∈ Finset.range k,
            (if h : t < a * n then if idxToPair t h ∈ surv then 1 else 0 else 0)
        ≤ ∑ _t ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = k := by simp
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := a * n) (T := 25)
    (index := hsI) (limit := hsSz) (body := bandScanBody) (x := s8) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set idx := s.regs hsI with hidx_eq
      let ij := idxToPair idx hlt
      let i := ij.1
      let j := ij.2
      have hidx_eq_ij : i.val * n + j.val = idx := by
        dsimp only [i, j, ij, idxToPair]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
      have hmaxA : baseAct + a * n ≤ max (max (baseAct + a * n) (baseC + a * n))
          (baseC2 + a * n) := le_trans (le_max_left _ _) (le_max_left _ _)
      have hmaxC : baseC + a * n ≤ max (max (baseAct + a * n) (baseC + a * n))
          (baseC2 + a * n) := le_trans (le_max_right _ _) (le_max_left _ _)
      have hmaxC2 : baseC2 + a * n ≤ max (max (baseAct + a * n) (baseC + a * n))
          (baseC2 + a * n) := le_max_right _ _
      have hmem_at : ∀ addr, (writeFlag = 1 → ¬ (baseAct ≤ addr ∧ addr < baseAct + idx)) →
          s.mem addr = x.mem addr := fun addr h1 ↦ by
        by_cases hw : writeFlag = 1
        · exact (hs.2.2.2.2.2.2.2.2.2.2.2 hw).2 addr (h1 hw)
        · rw [hs.2.2.2.2.2.2.2.2.2.2.1 hw]
      have hAct_cur : s.mem (baseAct + idx) = if ij ∈ act then 1 else 0 := by
        rw [hmem_at _ (fun _ ↦ by omega), ← hidx_eq_ij, ← Nat.add_assoc]; exact hAct i j
      have hC_cur : s.mem (baseC + idx) = C i j := by
        have hnotA := hdAC.symm.not_mem_of_mem (show baseC ≤ baseC + idx ∧
          baseC + idx < baseC + a * n by omega)
        rw [hmem_at _ (fun _ hb ↦ hnotA ⟨hb.1, by omega⟩), ← hidx_eq_ij, ← Nat.add_assoc]
        exact hC i j
      have hC2_cur : s.mem (baseC2 + idx) = C2 i j := by
        have hnotA := hdAC2.symm.not_mem_of_mem (show baseC2 ≤ baseC2 + idx ∧
          baseC2 + idx < baseC2 + a * n by omega)
        rw [hmem_at _ (fun _ hb ↦ hnotA ⟨hb.1, by omega⟩), ← hidx_eq_ij, ← Nat.add_assoc]
        exact hC2 i j
      have hscore_succ : prefScore (idx + 1) = prefScore idx + if ij ∈ surv then 1 else 0 := by
        dsimp only [prefScore]
        rw [Finset.sum_range_succ]
        simp only [hlt, dite_true, ij]
      let t1 := s.set hsAddr (baseAct + idx)
      let t2 := t1.set hsAct (if ij ∈ act then 1 else 0)
      have ht1 : ExecWithin (B := .standard) w (ram[ hsAddr ← hsBaseAct + hsI ]) s t1 1 :=
        execBin (by simp [BinOp.eval, hs.2.1, hidx_eq.symm]) (hfit.of_le (by omega))
      have ht2 : ExecWithin (B := .standard) w (ram[ hsAct ← *hsAddr ]) t1 t2 1 :=
        execLoad (addr := baseAct + idx) (by wram_simp [t1]) (by simpa [t1] using hAct_cur)
      have hbr : ∃ t3 : Data 18,
          ExecWithin (B := .standard) w
            (ram[ if hsAct = hsOne then [
              hsAddr ← hsBaseC + hsI; hsC ← *hsAddr;
              hsAddr ← hsBaseC2 + hsI; hsC2 ← *hsAddr;
              hsLhs ← hsK4m * hsC; hsMid ← hsK8 * hsC2; hsMid ← hsMid + hsOne;
              if hsLhs < hsMid then [
                hsMid ← hsK8 * hsC2; hsLhs ← hsK4p * hsC; hsLhs ← hsLhs + hsOne;
                if hsMid < hsLhs then [ hsScore ← hsScore + hsOne ] else [ ⟪clearActSnippet⟫ ]
              ] else [ ⟪clearActSnippet⟫ ]
            ] else [ hsOne ← #1 ] ]) t2 t3 22 ∧
          t3.regs hsSz = a * n ∧ t3.regs hsBaseAct = baseAct ∧ t3.regs hsBaseC = baseC ∧
          t3.regs hsBaseC2 = baseC2 ∧ t3.regs hsWrite = writeFlag ∧ t3.regs hsOne = 1 ∧
          t3.regs hsK4m = 4 * K - 1 ∧ t3.regs hsK4p = 4 * K + 1 ∧ t3.regs hsK8 = 8 * K ∧
          t3.regs hsI = idx ∧ t3.regs hsScore = prefScore (idx + 1) ∧
          (writeFlag ≠ 1 → t3.mem = s.mem) ∧
          (writeFlag = 1 → t3.mem (baseAct + idx) = (if ij ∈ surv then 1 else 0) ∧
            ∀ addr, addr ≠ baseAct + idx → t3.mem addr = s.mem addr) := by
        by_cases hact : ij ∈ act
        · have hC_le : (4 * K - 1) * C i j ≤ 8 * K * n := Nat.mul_le_mul (by omega) (hC_bd i j)
          have hC4p_le : (4 * K + 1) * C i j ≤ 8 * K * n := Nat.mul_le_mul (by omega) (hC_bd i j)
          have hC2_le : 8 * K * C2 i j ≤ 8 * K * n := Nat.mul_le_mul_left (8 * K) (hC2_bd i j)
          let u1 := t2.set hsAddr (baseC + idx)
          let u2 := u1.set hsC (C i j)
          let u3 := u2.set hsAddr (baseC2 + idx)
          let u4 := u3.set hsC2 (C2 i j)
          let u5 := u4.set hsLhs ((4 * K - 1) * C i j)
          let u6 := u5.set hsMid (8 * K * C2 i j)
          let u7 := u6.set hsMid (8 * K * C2 i j + 1)
          have hu1 : ExecWithin (B := .standard) w (ram[ hsAddr ← hsBaseC + hsI ]) t2 u1 1 :=
            execBin (by wram_simp [BinOp.eval, t2, t1, hs.2.2.1, hidx_eq.symm])
              (hfit.of_le (by omega))
          have hu2 : ExecWithin (B := .standard) w (ram[ hsC ← *hsAddr ]) u1 u2 1 :=
            execLoad (addr := baseC + idx) (by wram_simp [u1]) (by simpa [u1, t2, t1] using hC_cur)
          have hu3 : ExecWithin (B := .standard) w (ram[ hsAddr ← hsBaseC2 + hsI ]) u2 u3 1 :=
            execBin (by wram_simp [BinOp.eval, u2, u1, t2, t1, hs.2.2.2.1, hidx_eq.symm])
              (hfit.of_le (by omega))
          have hu4 : ExecWithin (B := .standard) w (ram[ hsC2 ← *hsAddr ]) u3 u4 1 :=
            execLoad (addr := baseC2 + idx) (by wram_simp [u3])
              (by simpa [u3, u2, u1, t2, t1] using hC2_cur)
          have hu5 : ExecWithin (B := .standard) w (ram[ hsLhs ← hsK4m * hsC ]) u4 u5 1 :=
            execBin (by wram_simp [BinOp.eval, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.2.1])
              (hfit.of_le (by omega))
          have hu6 : ExecWithin (B := .standard) w (ram[ hsMid ← hsK8 * hsC2 ]) u5 u6 1 :=
            execBin (by wram_simp [BinOp.eval, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.2.2.2.1])
              (hfit.of_le (by omega))
          have hu7 : ExecWithin (B := .standard) w (ram[ hsMid ← hsMid + hsOne ]) u6 u7 1 :=
            execBin (by wram_simp [BinOp.eval, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.1])
              (hfit.of_le (by omega))
          by_cases hb1 : (4 * K - 1) * C i j ≤ 8 * K * C2 i j
          · let v1 := u7.set hsMid (8 * K * C2 i j)
            let v2 := v1.set hsLhs ((4 * K + 1) * C i j)
            let v3 := v2.set hsLhs ((4 * K + 1) * C i j + 1)
            have hv1 : ExecWithin (B := .standard) w (ram[ hsMid ← hsK8 * hsC2 ]) u7 v1 1 :=
              execBin (by wram_simp [BinOp.eval, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                hs.2.2.2.2.2.2.2.2.1]) (hfit.of_le (by omega))
            have hv2 : ExecWithin (B := .standard) w (ram[ hsLhs ← hsK4p * hsC ]) v1 v2 1 :=
              execBin (by wram_simp [BinOp.eval, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                hs.2.2.2.2.2.2.2.1]) (hfit.of_le (by omega))
            have hv3 : ExecWithin (B := .standard) w (ram[ hsLhs ← hsLhs + hsOne ]) v2 v3 1 :=
              execBin (by wram_simp [BinOp.eval, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                hs.2.2.2.2.2.1]) (hfit.of_le (by omega))
            by_cases hb2 : 8 * K * C2 i j ≤ (4 * K + 1) * C i j
            · have hsurv : ij ∈ surv := by
                simp only [surv, Finset.mem_filter, hact, true_and, halvingBand_eq_true_iff]
                exact ⟨hb1, hb2⟩
              have hsc_eq : prefScore (idx + 1) = prefScore idx + 1 := by simp [hscore_succ, hsurv]
              have hsc_le : prefScore idx + 1 ≤ a * n := by
                have := hpref_le idx (le_of_lt hlt); omega
              let t3 := v3.set hsScore (prefScore idx + 1)
              have ht3 : ExecWithin (B := .standard) w (ram[ hsScore ← hsScore + hsOne ]) v3 t3 1 :=
                execBin (by wram_simp [BinOp.eval, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                  hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1]) (hfit.of_le (by omega))
              have hbr2 : ExecWithin (B := .standard) w
                  (ram[ if hsMid < hsLhs then [ hsScore ← hsScore + hsOne ]
                    else [ ⟪clearActSnippet⟫ ] ]) v3 t3 6 :=
                (ExecWithin.branch_pos (T := 1)
                  (by wram_simp [Cond.holds_lt, v3, v2, v1]; omega) ht3).mono (by omega)
              have hbr1 : ExecWithin (B := .standard) w
                  (ram[ if hsLhs < hsMid then [
                    hsMid ← hsK8 * hsC2; hsLhs ← hsK4p * hsC; hsLhs ← hsLhs + hsOne;
                    if hsMid < hsLhs then [ hsScore ← hsScore + hsOne ] else [ ⟪clearActSnippet⟫ ]
                  ] else [ ⟪clearActSnippet⟫ ] ]) u7 t3 12 :=
                (ExecWithin.branch_pos (T := 9)
                  (by wram_simp [Cond.holds_lt, u7, u6, u5]; omega)
                  (hv1.seq (hv2.seq (hv3.seq hbr2)))).mono (by omega)
              refine ⟨t3, (ExecWithin.branch_pos (T := 19)
                (by wram_simp [Cond.holds_eq, t2, t1, hs.2.2.2.2.2.1, hact])
                (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq (hu7.seq hbr1)))))))).mono
                (by omega),
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                  hs.2.2.2.2.2.2.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                  hs.2.2.2.2.2.2.2.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                  hs.2.2.2.2.2.2.2.2.1],
                by wram_simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hidx_eq.symm],
                by wram_simp [t3, hsc_eq], fun _ ↦ rfl,
                fun _ ↦ ⟨by simp [t3, v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hAct_cur,
                  hact, hsurv], fun _ _ ↦ rfl⟩⟩
            · have hnsurv : ij ∉ surv := by
                simp only [surv, Finset.mem_filter, halvingBand_eq_true_iff]
                intro h; exact hb2 h.2.2
              have hsc_eq : prefScore (idx + 1) = prefScore idx := by simp [hscore_succ, hnsurv]
              obtain ⟨t3, ht3_ex, ht3_reg, ht3_m0, ht3_m1⟩ := clearAct_spec
                (writeFlag := writeFlag) (baseAct := baseAct) (idx := idx) (hfit.of_le (by omega))
                (s := v3)
                (by wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.1])
                (by wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hidx_eq.symm])
                (by wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.1])
                (by wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.1])
              have hbr2 : ExecWithin (B := .standard) w
                  (ram[ if hsMid < hsLhs then [ hsScore ← hsScore + hsOne ]
                    else [ ⟪clearActSnippet⟫ ] ]) v3 t3 6 :=
                (ExecWithin.branch_neg (T := 4)
                  (by wram_simp [Cond.holds_lt, v3, v2, v1]; omega) ht3_ex).mono (by omega)
              have hbr1 : ExecWithin (B := .standard) w
                  (ram[ if hsLhs < hsMid then [
                    hsMid ← hsK8 * hsC2; hsLhs ← hsK4p * hsC; hsLhs ← hsLhs + hsOne;
                    if hsMid < hsLhs then [ hsScore ← hsScore + hsOne ] else [ ⟪clearActSnippet⟫ ]
                  ] else [ ⟪clearActSnippet⟫ ] ]) u7 t3 12 :=
                (ExecWithin.branch_pos (T := 9)
                  (by wram_simp [Cond.holds_lt, u7, u6, u5]; omega)
                  (hv1.seq (hv2.seq (hv3.seq hbr2)))).mono (by omega)
              refine ⟨t3, (ExecWithin.branch_pos (T := 19)
                (by wram_simp [Cond.holds_eq, t2, t1, hs.2.2.2.2.2.1, hact])
                (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq (hu7.seq hbr1)))))))).mono
                (by omega),
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.2.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.2.2.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                     hs.2.2.2.2.2.2.2.2.1],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1, hidx_eq.symm],
                by rw [ht3_reg _ (by decide) (by decide)]
                   wram_simp [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1,
                     hs.2.2.2.2.2.2.2.2.2.1, hsc_eq],
                fun hne ↦ by
                  simpa [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1] using ht3_m0 hne,
                fun hw ↦ ⟨by simp [(ht3_m1 hw).1, hnsurv], fun addr hne ↦ by
                  simpa [v3, v2, v1, u7, u6, u5, u4, u3, u2, u1, t2, t1] using
                    (ht3_m1 hw).2 addr hne⟩⟩
          · have hnsurv : ij ∉ surv := by
              simp only [surv, Finset.mem_filter, halvingBand_eq_true_iff]
              intro h; exact hb1 h.2.1
            have hsc_eq : prefScore (idx + 1) = prefScore idx := by simp [hscore_succ, hnsurv]
            obtain ⟨t3, ht3_ex, ht3_reg, ht3_m0, ht3_m1⟩ := clearAct_spec
              (writeFlag := writeFlag) (baseAct := baseAct) (idx := idx) (hfit.of_le (by omega))
              (s := u7)
              (by wram_simp [u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.1])
              (by wram_simp [u7, u6, u5, u4, u3, u2, u1, t2, t1, hidx_eq.symm])
              (by wram_simp [u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.1])
              (by wram_simp [u7, u6, u5, u4, u3, u2, u1, t2, t1, hs.2.2.2.2.2.1])
            have hbr1 : ExecWithin (B := .standard) w
                (ram[ if hsLhs < hsMid then [
                  hsMid ← hsK8 * hsC2; hsLhs ← hsK4p * hsC; hsLhs ← hsLhs + hsOne;
                  if hsMid < hsLhs then [ hsScore ← hsScore + hsOne ] else [ ⟪clearActSnippet⟫ ]
                ] else [ ⟪clearActSnippet⟫ ] ]) u7 t3 12 :=
              (ExecWithin.branch_neg (T := 4)
                (by wram_simp [Cond.holds_lt, u7, u6, u5]; omega) ht3_ex).mono (by omega)
            refine ⟨t3, (ExecWithin.branch_pos (T := 19)
              (by wram_simp [Cond.holds_eq, t2, t1, hs.2.2.2.2.2.1, hact])
              (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq (hu7.seq hbr1)))))))).mono
              (by omega),
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.2.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.2.2.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.2.2.2.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.2.2.2.2.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.2.2.2.2.2.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.2.2.2.2.2.2.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.2.2.2.2.2.2.2.1],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hidx_eq.symm],
              by rw [ht3_reg _ (by decide) (by decide)]; wram_simp [u7, u6, u5, u4, u3, u2, u1, t2,
                t1, hs.2.2.2.2.2.2.2.2.2.1, hsc_eq],
              fun hne ↦ by simpa [u7, u6, u5, u4, u3, u2, u1, t2, t1] using ht3_m0 hne,
              fun hw ↦ ⟨by simp [(ht3_m1 hw).1, hnsurv], fun addr hne ↦ by
                simpa [u7, u6, u5, u4, u3, u2, u1, t2, t1] using (ht3_m1 hw).2 addr hne⟩⟩
        · have hnsurv : ij ∉ surv := fun h ↦ hact (Finset.mem_filter.mp h).1
          have hsc_eq : prefScore (idx + 1) = prefScore idx := by simp [hscore_succ, hnsurv]
          let t3 := t2.set hsOne 1
          refine ⟨t3, (ExecWithin.branch_neg (T := 1)
            (by wram_simp [Cond.holds_eq, t2, t1, hs.2.2.2.2.2.1, hact])
            (execConst (hfit.of_le (by omega)))).mono (by omega),
            by wram_simp [t3, t2, t1, hs.1], by wram_simp [t3, t2, t1, hs.2.1],
            by wram_simp [t3, t2, t1, hs.2.2.1], by wram_simp [t3, t2, t1, hs.2.2.2.1],
            by wram_simp [t3, t2, t1, hs.2.2.2.2.1], by wram_simp [t3],
            by wram_simp [t3, t2, t1, hs.2.2.2.2.2.2.1],
            by wram_simp [t3, t2, t1, hs.2.2.2.2.2.2.2.1],
            by wram_simp [t3, t2, t1, hs.2.2.2.2.2.2.2.2.1],
            by wram_simp [t3, t2, t1, hidx_eq.symm],
            by wram_simp [t3, t2, t1, hs.2.2.2.2.2.2.2.2.2.1, hsc_eq],
            fun _ ↦ rfl, fun _ ↦ ⟨by simp [t3, t2, t1, hAct_cur, hact, hnsurv], fun _ _ ↦ rfl⟩⟩
      obtain ⟨t3, ht3_ex, h3Sz, h3Act, h3C, h3C2, h3Wr, h3One, h3K4m, h3K4p, h3K8, h3I, h3Sc,
        h3M0, h3M1⟩ := hbr
      let t4 := t3.set hsI (idx + 1)
      have ht4 : ExecWithin (B := .standard) w (ram[ hsI ← hsI + hsOne ]) t3 t4 1 :=
        execBin (by simp [BinOp.eval, h3I, h3One]) (hfit.of_le (by omega))
      refine ⟨t4, (ht1.seq (ht2.seq (ht3_ex.seq ht4))).mono (by omega),
        ⟨by wram_simp [t4, h3Sz], by wram_simp [t4, h3Act], by wram_simp [t4, h3C],
          by wram_simp [t4, h3C2], by wram_simp [t4, h3Wr], by wram_simp [t4, h3One],
          by wram_simp [t4, h3K4m], by wram_simp [t4, h3K4p], by wram_simp [t4, h3K8],
          by wram_simp [t4, h3Sc],
          fun hne ↦ by
            simp only [t4, Data.set_mem]
            exact (h3M0 hne).trans (hs.2.2.2.2.2.2.2.2.2.2.1 hne),
          fun hw ↦ ⟨fun t ht ht' ↦ ?_, fun addr haddr ↦ ?_⟩⟩, by wram_simp [t4]⟩
      · simp only [t4, Data.set_mem]
        by_cases hti : t = idx
        · subst hti; simpa [ij] using (h3M1 hw).1
        · rw [(h3M1 hw).2 _ (by omega)]
          exact (hs.2.2.2.2.2.2.2.2.2.2.2 hw).1 t (by omega) ht'
      · simp only [t4, Data.set_mem]
        rw [(h3M1 hw).2 _ (by omega)]
        exact (hs.2.2.2.2.2.2.2.2.2.2.2 hw).2 addr (by omega))
    (by wram_simp [s8, s7, s6, s5, s4, s3, s2]; exact Nat.zero_le (a * n))
    ⟨by wram_simp [s8, s7, s6, s5, s4, s3, s2, s1, h0'],
      by wram_simp [s8, s7, s6, s5, s4, s3, s2, s1, h2'],
      by wram_simp [s8, s7, s6, s5, s4, s3, s2, s1, h3'],
      by wram_simp [s8, s7, s6, s5, s4, s3, s2, s1, h4'],
      by wram_simp [s8, s7, s6, s5, s4, s3, s2, s1, h5'],
      by wram_simp [s8, s7, s6, s5, s4, s3],
      by wram_simp [s8], by wram_simp [s8, s7, s6], by wram_simp [s8, s7],
      by wram_simp [s8, s7, s6, s5, s4, s3, s2, s1, prefScore]; simp,
      fun _ ↦ by simp [s8, s7, s6, s5, s4, s3, s2, s1],
      fun _ ↦ ⟨fun _ ht _ ↦ by wram_simp [s8, s7, s6, s5, s4, s3, s2] at ht,
        fun _ _ ↦ by simp [s8, s7, s6, s5, s4, s3, s2, s1]⟩⟩
  have hscore_eq : prefScore (a * n) = surv.card := by
    dsimp only [prefScore]
    let hbij : Fin (a * n) ≃ Fin a × Fin n :=
      { toFun := fun t ↦ idxToPair t.val t.isLt
        invFun := fun ij ↦ ⟨ij.1.val * n + ij.2.val, by
          have hmul : (ij.1.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n ij.1.isLt
          have hadd : ij.1.val * n + n = (ij.1.val + 1) * n := by ring
          have hj := ij.2.isLt
          omega⟩
        left_inv := fun t ↦ by
          ext; dsimp only [idxToPair]; rw [Nat.mul_comm]; exact Nat.div_add_mod t.val n
        right_inv := fun ij ↦ by
          ext <;> dsimp only [idxToPair]
          · rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt ij.2.isLt, Nat.add_zero]
          · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ij.2.isLt] }
    rw [← Fin.sum_univ_eq_sum_range]
    calc ∑ t : Fin (a * n),
            (if h : t.val < a * n then if idxToPair t.val h ∈ surv then 1 else 0 else 0)
        = ∑ t : Fin (a * n), (if hbij t ∈ surv then 1 else 0) :=
          Finset.sum_congr rfl fun t _ ↦ by simp [t.isLt, hbij]
      _ = ∑ ij : Fin a × Fin n, (if ij ∈ surv then 1 else 0) :=
          Fintype.sum_equiv hbij _ _ (fun _ ↦ rfl)
      _ = surv.card := by simp
  refine ⟨y, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq hy_ex)))))))).mono ?_,
    hyP.2.2.2.2.2.2.2.2.2.1.trans hscore_eq, hyP.2.2.2.2.2.2.2.2.2.2.1,
    fun hw ↦ ⟨fun i j ↦ ?_, (hyP.2.2.2.2.2.2.2.2.2.2.2 hw).2⟩⟩
  · have hi8 : s8.regs hsI = 0 := by wram_simp [s8, s7, s6, s5, s4, s3, s2]
    rw [hi8, Nat.sub_zero]; omega
  · have hlt_ij : i.val * n + j.val < a * n := by
      have hmul : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
      have hadd : i.val * n + n = (i.val + 1) * n := by ring
      have hj := j.isLt
      omega
    rw [Nat.add_assoc, (hyP.2.2.2.2.2.2.2.2.2.2.2 hw).1 (i.val * n + j.val) hlt_ij hlt_ij]
    have hp_eq : idxToPair (i.val * n + j.val) hlt_ij = (i, j) := by
      ext <;> dsimp only [idxToPair]
      · rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hp_eq]

end ActiveAndScore

end Papers.arxiv_2606_25612

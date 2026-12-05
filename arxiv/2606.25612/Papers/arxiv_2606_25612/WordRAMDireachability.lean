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

public import Papers.arxiv_2606_25612.WordRAMDireachSub
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM DAG Multi-Source Reachability (`Direachability`) and Lemma 2.2

This module compiles the flat iterative in-order DAG multi-source reachability algorithm
`direachabilityIter` (`Direachability.lean`) onto the `Cslib.WordRAM` standard Word-RAM model
using `splitMatMulCode mm` (`WordRAMPrimitives.lean`), and proves **Lemma 2.2**
(`lem:runtime`, `main.tex:594-596`) directly on real Word-RAM instruction counts.

## Main definitions

* `Papers.arxiv_2606_25612.direachReachCode`: deterministic, width-blind `Code .standard (r + 36)`
  implementing `direachabilityIter` on any `N = 2 ^ k` digraph.
* `Papers.arxiv_2606_25612.direachBlockTime`, `Papers.arxiv_2606_25612.direachReachTime`

## Main results

* `Papers.arxiv_2606_25612.direachReachCode_spec`: exact correctness (`BoolMatAt
  (direachabilityIter G S) baseR y.mem`) and dyadic-sum instruction bound.
* `Papers.arxiv_2606_25612.lem_runtime_wordRAM` (**Lemma 2.2**, `main.tex:594-596`): whenever
  `T b ≤ c * b ^ τ` (`τ ≥ 2`, `0 ≤ σ ≤ 1`, `1 ≤ a ≤ ⌈(2^k)^σ⌉`), `direachReachTime T a k` is
  `O((2^k)^τ * k + (2^k) * a)` real Word-RAM instructions.
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

private def orReachInner (r : ℕ) : Code .standard (r + 36) :=
  let r0 := dReg r 6; let r1 := dReg r 7; let rJ := dReg r 18
  let rSrcRow := dReg r 19; let rDstRow := dReg r 20; let rAddr := dReg r 21; let rVal := dReg r 22
  ram[
    rAddr ← rSrcRow + rJ;
    rVal ← *rAddr;
    if r0 < rVal then [
      rAddr ← rDstRow + rJ;
      *rAddr ← r1
    ] else [
      r0 ← #0
    ];
    rJ ← rJ + r1
  ]

private def orReachOuter (r : ℕ) : Code .standard (r + 36) :=
  let rN := dReg r 1; let rR := dReg r 4; let r0 := dReg r 6; let r1 := dReg r 7
  let rZ := dReg r 10; let rM := dReg r 12; let rB := dReg r 13
  let rI := dReg r 17; let rJ := dReg r 18; let rSrcRow := dReg r 19; let rDstRow := dReg r 20
  .seq (ram[
    rSrcRow ← rI * rB;
    rSrcRow ← rZ + rSrcRow;
    rDstRow ← rI * rN;
    rDstRow ← rR + rDstRow;
    rDstRow ← rDstRow + rM;
    rJ ← r0
  ]) (.seq (.loop (.lt rJ rB) (orReachInner r)) (ram[ rI ← rI + r1 ]))

private def orReachBlockCode (r : ℕ) : Code .standard (r + 36) :=
  .seq (.op (.copy (dReg r 17) (dReg r 6))) (.loop (.lt (dReg r 17) (dReg r 0)) (orReachOuter r))

private theorem orReachBlockCode_spec {σ : ℝ} {T : ℕ → ℕ}
    {r a N b m baseG baseS baseR baseScr w : ℕ} {mm : RectMatMulSubroutine σ T r}
    (hm : m + b ≤ N) (M : Matrix (Fin a) (Fin N) Bool) (Z : Matrix (Fin a) (Fin b) ℕ)
    (hd : DireachDisjoint a N baseG baseS baseR baseScr (direachScratch mm a N))
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) {x : Data (r + 36)}
    (hf : DireachFrame a N baseG baseS baseR baseScr x)
    (hM : x.regs (dReg r 12) = m) (hB : x.regs (dReg r 13) = b)
    (hR : BoolMatAt M baseR x.mem)
    (hZ : MatAt Z (baseScr + a * N + N * N) x.mem) :
    let M' : Matrix (Fin a) (Fin N) Bool := Matrix.of fun i u ↦
      M i u || if h : m ≤ u.val ∧ u.val < m + b then decide (0 < Z i ⟨u.val - m, by omega⟩)
               else false
    ∃ y : Data (r + 36),
      ExecWithin w (orReachBlockCode r) x y (a * (b * 10 + 11) + 3) ∧
      BoolMatAt M' baseR y.mem ∧
      (∀ k : Fin 24, k.val < 17 → y.regs (dReg r k) = x.regs (dReg r k)) ∧
      (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) → y.mem addr = x.mem addr) := by
  intro M'
  let bZ := baseScr + a * N + N * N
  have hfR := direach_fits_R hfit
  have hfS := direach_fits_Scr hfit
  have hscr_eq : direachScratch mm a N = 2 * (a * N) + N * N + mmScratchMax mm N := rfl
  have hab_le : a * b ≤ a * N := Nat.mul_le_mul_left a (by omega)
  have hdRZ : DisjointRange baseR (a * N) bZ (a * b) := by
    rcases hd.hSR with h | h <;> [right; left] <;> dsimp only [bZ] <;> omega
  let s0 := x.set (dReg r 17) 0
  have es0 : ExecWithin (B := .standard) w (.op (.copy (dReg r 17) (dReg r 6))) x s0 1 :=
    execCopy hf.hZero
  let OInv : ℕ → Data (r + 36) → Prop := fun i s ↦
    (∀ k : Fin 24, k.val < 17 → s.regs (dReg r k) = x.regs (dReg r k)) ∧
    (∀ i' : Fin a, ∀ u : Fin N,
      s.mem (baseR + i'.val * N + u.val) =
        if (if i'.val < i then M' i' u else M i' u) then 1 else 0) ∧
    (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) → s.mem addr = x.mem addr)
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := a) (T := b * 10 + 9)
    (index := dReg r 17) (limit := dReg r 0) (body := orReachOuter r) (x := s0) OInv
    (fun s hs ↦ (hs.1 0 (by decide)).trans hf.hA)
    (fun s hs hi_lt ↦ by
      set i := s.regs (dReg r 17) with hi_eq
      let iFin : Fin a := ⟨i, hi_lt⟩
      have hsf := hf.of_agree fun k hk ↦ hs.1 k (by omega)
      have hiN : (i + 1) * N ≤ a * N := Nat.mul_le_mul_right N hi_lt
      have hiN2 : i * N + N = (i + 1) * N := by ring
      have hib : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi_lt
      have hib2 : i * b + b = (i + 1) * b := by ring
      let p1 := s.set (dReg r 19) (i * b)
      let p2 := p1.set (dReg r 19) (bZ + i * b)
      let p3 := p2.set (dReg r 20) (i * N)
      let p4 := p3.set (dReg r 20) (baseR + i * N)
      let p5 := p4.set (dReg r 20) (baseR + i * N + m)
      let p6 := p5.set (dReg r 18) 0
      have ep1 : ExecWithin (B := .standard) w
          (.op (.bin .mul (dReg r 19) (dReg r 17) (dReg r 13))) s p1 1 :=
        execBin (by simp [BinOp.eval, (hs.1 13 (by decide)).trans hB, hi_eq.symm])
          (hfS.of_le (by omega))
      have ep2 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 19) (dReg r 10) (dReg r 19))) p1 p2 1 :=
        execBin (by simp [BinOp.eval, p1, dReg_eq_iff, hsf.hZ, bZ])
          (hfS.of_le (by dsimp only [bZ]; omega))
      have ep3 : ExecWithin (B := .standard) w
          (.op (.bin .mul (dReg r 20) (dReg r 17) (dReg r 1))) p2 p3 1 :=
        execBin (by simp [BinOp.eval, p2, p1, dReg_eq_iff, hsf.hN, hi_eq.symm])
          (hfR.of_le (by omega))
      have ep4 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 20) (dReg r 4) (dReg r 20))) p3 p4 1 :=
        execBin (by simp [BinOp.eval, p3, p2, p1, dReg_eq_iff, hsf.hBaseR])
          (hfR.of_le (by omega))
      have ep5 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 20) (dReg r 20) (dReg r 12))) p4 p5 1 :=
        execBin (by simp [BinOp.eval, p4, p3, p2, p1, dReg_eq_iff, (hs.1 12 (by decide)).trans hM])
          (hfR.of_le (by omega))
      have ep6 : ExecWithin (B := .standard) w (.op (.copy (dReg r 18) (dReg r 6))) p5 p6 1 :=
        execCopy (by simp [p5, p4, p3, p2, p1, dReg_eq_iff, hsf.hZero])
      let IInv : ℕ → Data (r + 36) → Prop := fun j t ↦
        (∀ k : Fin 24, k.val < 17 → t.regs (dReg r k) = x.regs (dReg r k)) ∧
        t.regs (dReg r 17) = i ∧
        t.regs (dReg r 19) = bZ + i * b ∧
        t.regs (dReg r 20) = baseR + i * N + m ∧
        (∀ i' : Fin a, ∀ u : Fin N,
          t.mem (baseR + i'.val * N + u.val) =
            if (if i'.val < i then M' i' u
                else if i'.val = i ∧ m ≤ u.val ∧ u.val < m + j then M' i' u
                else M i' u) then 1 else 0) ∧
        (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) → t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := b) (T := 8)
        (index := dReg r 18) (limit := dReg r 13) (body := orReachInner r) (x := p6) IInv
        (fun t ht ↦ (ht.1 13 (by decide)).trans hB)
        (fun t ht hj_lt ↦ by
          set j := t.regs (dReg r 18) with hj_eq
          let jFin : Fin b := ⟨j, hj_lt⟩
          let uFin : Fin N := ⟨m + j, by omega⟩
          have hZ_in : bZ ≤ bZ + i * b + j ∧ bZ + i * b + j < bZ + a * b := by omega
          have hR_in : baseR ≤ baseR + i * N + (m + j) ∧
              baseR + i * N + (m + j) < baseR + a * N := by omega
          have hZ_mem : t.mem (bZ + i * b + j) = Z iFin jFin := by
            rw [ht.2.2.2.2.2 _ (hdRZ.symm.not_mem_of_mem hZ_in)]
            exact hZ iFin jFin
          let t1 := t.set (dReg r 21) (bZ + i * b + j)
          let t2 := t1.set (dReg r 22) (Z iFin jFin)
          have et1 : ExecWithin (B := .standard) w
              (.op (.bin .add (dReg r 21) (dReg r 19) (dReg r 18))) t t1 1 :=
            execBin (by simp [BinOp.eval, ht.2.2.1, hj_eq.symm])
              (hfS.of_le (by dsimp only [bZ]; omega))
          have et2 : ExecWithin (B := .standard) w
              (.op (.load (dReg r 22) (dReg r 21))) t1 t2 1 :=
            execLoad (addr := bZ + i * b + j) (by simp [t1]) (by simpa [t1] using hZ_mem)
          have hbr : ∃ t4 : Data (r + 36),
              ExecWithin w (.branch (.lt (dReg r 6) (dReg r 22))
                (.seq (.op (.bin .add (dReg r 21) (dReg r 20) (dReg r 18)))
                  (.op (.store (dReg r 21) (dReg r 7))))
                (.op (.const (dReg r 6) 0))) t2 t4 4 ∧
              (∀ k : Fin 24, k.val < 17 → t4.regs (dReg r k) = x.regs (dReg r k)) ∧
              t4.regs (dReg r 17) = i ∧ t4.regs (dReg r 18) = j ∧
              t4.regs (dReg r 19) = bZ + i * b ∧ t4.regs (dReg r 20) = baseR + i * N + m ∧
              (∀ i' : Fin a, ∀ u : Fin N,
                t4.mem (baseR + i'.val * N + u.val) =
                  if (if i'.val < i then M' i' u
                      else if i'.val = i ∧ m ≤ u.val ∧ u.val < m + (j + 1) then M' i' u
                      else M i' u) then 1 else 0) ∧
              (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) → t4.mem addr = x.mem addr) := by
            have ht2_0 : t2.regs (dReg r 6) = 0 := by
              simp [t2, t1, dReg_eq_iff, (ht.1 6 (by decide)).trans hf.hZero]
            by_cases hpos : 0 < Z iFin jFin
            · let t3 := t2.set (dReg r 21) (baseR + i * N + m + j)
              let t4 := t3.write (baseR + i * N + m + j) 1
              have et3 : ExecWithin (B := .standard) w
                  (.op (.bin .add (dReg r 21) (dReg r 20) (dReg r 18))) t2 t3 1 :=
                execBin (by simp [BinOp.eval, t2, t1, dReg_eq_iff, ht.2.2.2.1, hj_eq.symm])
                  (hfR.of_le (by omega))
              have et4 : ExecWithin (B := .standard) w
                  (.op (.store (dReg r 21) (dReg r 7))) t3 t4 1 :=
                execStore (by simp [t3])
                  (by simp [t3, t2, t1, dReg_eq_iff, (ht.1 7 (by decide)).trans hf.hOne])
              refine ⟨t4, (ExecWithin.branch_pos (T := 2)
                (by rw [Cond.holds_lt, ht2_0]; simp [t2, hpos]) (et3.seq et4)).mono (by omega),
                fun k hk ↦ by
                  have hne : ∀ m' : Fin 24, m'.val ≥ 17 → dReg r k ≠ dReg r m' := fun m' hm' h' ↦ by
                    have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
                  simp only [t4, t3, t2, t1, Data.set_regs, Data.write_regs,
                    Function.update_of_ne (hne 21 (by decide)),
                    Function.update_of_ne (hne 22 (by decide)), ht.1 k hk],
                by simp [t4, t3, t2, t1, dReg_eq_iff, ht.2.1],
                by simp [t4, t3, t2, t1, dReg_eq_iff, hj_eq.symm],
                by simp [t4, t3, t2, t1, dReg_eq_iff, ht.2.2.1],
                by simp [t4, t3, t2, t1, dReg_eq_iff, ht.2.2.2.1],
                fun i' u ↦ by
                  by_cases hit : i'.val = i ∧ u.val = m + j
                  · obtain ⟨hii, huu⟩ := hit
                    have hi'eq : i' = iFin := Fin.ext hii
                    have hueq : u = uFin := Fin.ext huu
                    subst hi'eq; subst hueq
                    have hadr : baseR + iFin.val * N + uFin.val = baseR + i * N + m + j := by
                      dsimp only [iFin, uFin]; omega
                    have hM'_true : M' iFin uFin = true := by
                      have hsub : (⟨uFin.val - m, by dsimp only [uFin]; omega⟩ : Fin b) = jFin := by
                        ext; dsimp only [uFin, jFin]; omega
                      simp only [M', Matrix.of_apply, Bool.or_eq_true]
                      right
                      have hbd : m ≤ uFin.val ∧ uFin.val < m + b := by dsimp only [uFin]; omega
                      rw [dite_eq_left hbd, hsub]; simp [hpos]
                    have hlt : m + j < m + (j + 1) := by omega
                    rw [hadr]; simp [t4, iFin, uFin, hlt, hM'_true]
                  · have hne : baseR + i'.val * N + u.val ≠ baseR + i * N + m + j := by
                      intro heq
                      by_cases hii : i'.val = i
                      · exact hit ⟨hii, by rw [hii] at heq; omega⟩
                      · rcases lt_or_gt_of_ne hii with hlt | hgt
                        · have h1 : (i'.val + 1) * N ≤ i * N := Nat.mul_le_mul_right N hlt
                          have h2 : i'.val * N + N = (i'.val + 1) * N := by ring
                          have := u.isLt; omega
                        · have h1 : (i + 1) * N ≤ i'.val * N := Nat.mul_le_mul_right N hgt
                          have h2 : i * N + N = (i + 1) * N := by ring
                          omega
                    simp only [t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                      Function.update_of_ne hne]
                    rw [ht.2.2.2.2.1 i' u]
                    have hiff : (i'.val = i ∧ m ≤ u.val ∧ u.val < m + (j + 1)) ↔
                        (i'.val = i ∧ m ≤ u.val ∧ u.val < m + j) := by
                      constructor <;> intro hc <;> refine ⟨hc.1, hc.2.1, ?_⟩
                      · by_contra hge; exact hit ⟨hc.1, by omega⟩
                      · omega
                    simp only [hiff],
                fun addr hout ↦ by
                  have hne : addr ≠ baseR + i * N + m + j := by omega
                  simp only [t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                    Function.update_of_ne hne]
                  exact ht.2.2.2.2.2 addr hout⟩
            · let t4 := t2.set (dReg r 6) 0
              have et4 : ExecWithin (B := .standard) w (.op (.const (dReg r 6) 0)) t2 t4 1 :=
                execConst (hfit.of_le (Nat.zero_le _))
              refine ⟨t4, (ExecWithin.branch_neg (T := 1)
                (by rw [Cond.holds_lt, ht2_0]; simp [t2, hpos]) et4).mono (by omega),
                fun k hk ↦ by
                  by_cases hk6 : k = 6
                  · subst hk6; simp [t4, hf.hZero]
                  · have hne6 : dReg r k ≠ dReg r 6 := fun h' ↦ hk6 (dReg_eq_iff.mp h')
                    have hne : ∀ m' : Fin 24, m'.val ≥ 17 → dReg r k ≠ dReg r m' :=
                      fun m' hm' h' ↦ by have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
                    simp only [t4, t2, t1, Data.set_regs, Function.update_of_ne hne6,
                      Function.update_of_ne (hne 22 (by decide)),
                      Function.update_of_ne (hne 21 (by decide)), ht.1 k hk],
                by simp [t4, t2, t1, dReg_eq_iff, ht.2.1],
                by simp [t4, t2, t1, dReg_eq_iff, hj_eq.symm],
                by simp [t4, t2, t1, dReg_eq_iff, ht.2.2.1],
                by simp [t4, t2, t1, dReg_eq_iff, ht.2.2.2.1],
                fun i' u ↦ by
                  simp only [t4, t2, t1, Data.set_mem]
                  rw [ht.2.2.2.2.1 i' u]
                  by_cases hit : i'.val = i ∧ u.val = m + j
                  · obtain ⟨hii, huu⟩ := hit
                    have hi'eq : i' = iFin := Fin.ext hii
                    have hueq : u = uFin := Fin.ext huu
                    subst hi'eq; subst hueq
                    have hM'_eq : M' iFin uFin = M iFin uFin := by
                      have hsub : (⟨uFin.val - m, by dsimp only [uFin]; omega⟩ : Fin b) = jFin := by
                        ext; dsimp only [uFin, jFin]; omega
                      have hbd : m ≤ uFin.val ∧ uFin.val < m + b := by dsimp only [uFin]; omega
                      simp only [M', Matrix.of_apply]; rw [dite_eq_left hbd, hsub]; simp [hpos]
                    have hnotlt : ¬ iFin.val < i := by dsimp only [iFin]; omega
                    simp [hnotlt, hM'_eq]
                  · have hiff : (i'.val = i ∧ m ≤ u.val ∧ u.val < m + (j + 1)) ↔
                        (i'.val = i ∧ m ≤ u.val ∧ u.val < m + j) := by
                      constructor <;> intro hc <;> refine ⟨hc.1, hc.2.1, ?_⟩
                      · by_contra hge; exact hit ⟨hc.1, by omega⟩
                      · omega
                    simp only [hiff],
                ht.2.2.2.2.2⟩
          obtain ⟨t4, ht4_ex, ht4_reg, ht4_i, ht4_j, ht4_src, ht4_dst, ht4_mem, ht4_out⟩ := hbr
          let t5 := t4.set (dReg r 18) (j + 1)
          have et5 : ExecWithin (B := .standard) w
              (.op (.bin .add (dReg r 18) (dReg r 18) (dReg r 7))) t4 t5 1 :=
            execBin (by simp [BinOp.eval, ht4_j, (ht4_reg 7 (by decide)).trans hf.hOne])
              (direach_fits_small hfit (by omega))
          refine ⟨t5, (et1.seq (et2.seq (ht4_ex.seq et5))).mono (by omega),
            ⟨fun k hk ↦ by
                have hne : dReg r k ≠ dReg r 18 := fun h' ↦ by
                  have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
                simp only [t5, Data.set_regs, Function.update_of_ne hne, ht4_reg k hk],
              by simp [t5, dReg_eq_iff, ht4_i], by simp [t5, dReg_eq_iff, ht4_src],
              by simp [t5, dReg_eq_iff, ht4_dst], ht4_mem, ht4_out⟩, by simp [t5]⟩)
        (by simp [p6])
        ⟨fun k hk ↦ by
            have hne : ∀ m' : Fin 24, m'.val ≥ 17 → dReg r k ≠ dReg r m' := fun m' hm' h' ↦ by
              have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
            simp only [p6, p5, p4, p3, p2, p1, Data.set_regs,
              Function.update_of_ne (hne 18 (by decide)),
              Function.update_of_ne (hne 20 (by decide)),
              Function.update_of_ne (hne 19 (by decide)), hs.1 k hk],
          by simp [p6, p5, p4, p3, p2, p1, dReg_eq_iff, hi_eq.symm],
          by simp [p6, p5, p4, p3, p2, dReg_eq_iff], by simp [p6, p5, dReg_eq_iff],
          fun i' u ↦ by
            have hfalse : ¬ (i'.val = i ∧ m ≤ u.val ∧ u.val < m) := by omega
            simpa [p6, p5, p4, p3, p2, p1, hfalse] using hs.2.1 i' u, hs.2.2⟩
      let q1 := q.set (dReg r 17) (i + 1)
      have eq1 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 17) (dReg r 17) (dReg r 7))) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.1, (hqP.1 7 (by decide)).trans hf.hOne])
          (direach_fits_S hfit |>.of_le (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt (dReg r 18) (dReg r 13)) (orReachInner r))
          p6 q (b * 10 + 2) :=
        hq_ex.mono (by simp [p6])
      refine ⟨q1, ((ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq ep6))))).seq
        (hq_ex'.seq eq1)).mono (by omega),
        ⟨fun k hk ↦ by
            have hne : dReg r k ≠ dReg r 17 := fun h' ↦ by
              have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
            simp only [q1, Data.set_regs, Function.update_of_ne hne, hqP.1 k hk],
          fun i' u ↦ by
            simp only [q1, Data.set_mem]
            rw [hqP.2.2.2.2.1 i' u]
            by_cases hi'lt : i'.val < i
            · have hi'lt1 : i'.val < i + 1 := by omega
              simp [hi'lt, hi'lt1]
            · by_cases hi'eq : i'.val = i
              · have hi'lt1 : i'.val < i + 1 := by omega
                by_cases hu : m ≤ u.val ∧ u.val < m + b
                · simp [hi'eq, hu.1, hu.2]
                · have hM'eq : M' i' u = M i' u := by
                    simp [M', hu]
                  simp [hi'eq, hM'eq]
              · have hi'not1 : ¬ i'.val < i + 1 := by omega
                simp [hi'lt, hi'eq, hi'not1],
          hqP.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [s0])
    ⟨fun k hk ↦ by
        have hne : dReg r k ≠ dReg r 17 := fun h' ↦ by
          have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
        simp only [s0, Data.set_regs, Function.update_of_ne hne],
      fun i' u ↦ by simpa [s0] using hR i' u, fun _ _ ↦ rfl⟩
  have hy_ex' : ExecWithin w (.loop (.lt (dReg r 17) (dReg r 0)) (orReachOuter r))
      s0 y (a * (b * 10 + 11) + 2) :=
    hy_ex.mono (by simp [s0])
  exact ⟨y, (es0.seq hy_ex').mono (by omega),
    fun i u ↦ by simpa [i.isLt] using hyP.2.1 i u, hyP.1, hyP.2.2⟩

/-! ### 4. Main DAG reachability driver (`direachReachCode mm`) and Lemma 2.2 -/

private def direachPrepMM (r : ℕ) : Code .standard (r + 36) :=
  let c0 : Fin (r + 36) := ⟨r, by omega⟩
  let c1 : Fin (r + 36) := ⟨r + 1, by omega⟩
  let c2 : Fin (r + 36) := ⟨r + 2, by omega⟩
  let c3 : Fin (r + 36) := ⟨r + 3, by omega⟩
  let c4 : Fin (r + 36) := ⟨r + 4, by omega⟩
  let c5 : Fin (r + 36) := ⟨r + 5, by omega⟩
  let c6 : Fin (r + 36) := ⟨r + 6, by omega⟩
  let r0 := dReg r 0; let r13 := dReg r 13; let r8 := dReg r 8; let r9 := dReg r 9
  let r10 := dReg r 10; let r11 := dReg r 11; let r16 := dReg r 16
  ram[
    c0 ← r0; c1 ← r13; c2 ← r8; c3 ← r9; c4 ← r10; c5 ← r11; c6 ← r16
  ]

private def direachStepBody {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    Code .standard (r + 36) :=
  let rA := dReg r 0; let rN := dReg r 1; let r1 := dReg r 7
  let rM := dReg r 12; let rB := dReg r 13; let rLo := dReg r 14
  let rQ := dReg r 15; let rCh := dReg r 16; let rTmp := dReg r 23
  .seq (lowBitPowCode r)
    (.seq (ram[
        rLo ← rM - rB;
        rQ ← rN / rB;
        rTmp ← rA + rQ;
        rTmp ← rTmp - r1;
        rCh ← rTmp / rQ
      ])
      (.seq (extractRSubCode r)
        (.seq (extractESubCode r)
          (.seq (direachPrepMM r)
            (.seq ((splitMatMulCode mm).rename (Fin.castAdd 24))
              (.seq (orReachBlockCode r) (ram[ rM ← rM + r1 ])))))))

/-- Compiled deterministic, width-blind Word-RAM DAG multi-source reachability code implementing
`direachabilityIter` (`Direachability.lean`) on `N = 2 ^ k` vertices via `splitMatMulCode mm`. -/
def direachReachCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    Code .standard (r + 36) :=
  .seq (direachSetupCode r)
    (.seq (initReachCode r)
      (.seq (.op (.copy (dReg r 12) (dReg r 7)))
        (.loop (.lt (dReg r 12) (dReg r 1)) (direachStepBody mm))))

/-- `direachReachCode mm` is deterministic (`IsRandFree`). -/
theorem isRandFree_direachReachCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) : (direachReachCode mm).IsRandFree := by
  have hsm := isRandFree_rename (Fin.castAdd 24) (isRandFree_splitMatMulCode mm)
  simp [direachReachCode, direachStepBody, direachPrepMM, orReachBlockCode,
    orReachOuter, orReachInner, isRandFree_direachSetupCode, isRandFree_initReachCode,
    isRandFree_lowBitPowCode, isRandFree_extractRSubCode, isRandFree_extractESubCode,
    Code.IsRandFree, hsm]

/-- `direachReachCode mm` is width-blind (`¬ ReadsWidth`). -/
theorem not_readsWidth_direachReachCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) : ¬ (direachReachCode mm).ReadsWidth := by
  have hsm := not_readsWidth_rename (Fin.castAdd 24) (not_readsWidth_splitMatMulCode mm)
  simp [direachReachCode, direachStepBody, direachPrepMM, orReachBlockCode,
    orReachOuter, orReachInner, not_readsWidth_direachSetupCode, not_readsWidth_initReachCode,
    not_readsWidth_lowBitPowCode, not_readsWidth_extractRSubCode, not_readsWidth_extractESubCode,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, hsm]

/-- Per-block instruction cost at block size `b = 2 ^ h` inside `direachReachCode`. -/
@[expose] def direachBlockTime (T : ℕ → ℕ) (a k b : ℕ) : ℕ :=
  let q := 2 ^ k / b
  (5 * k + 5) + 5 + (a * (b * 7 + 11) + 3) + (b * (b * 7 + 12) + 3) + 7 +
    (q * (T b + 14) + 3) + (a * (b * 10 + 11) + 3) + 3

/-- Total Word-RAM instruction bound of `direachReachCode mm` on `N = 2 ^ k` vertices and `a`
sources. -/
@[expose] def direachReachTime (T : ℕ → ℕ) (a k : ℕ) : ℕ :=
  8 + (a * (2 ^ k * 7 + 12) + 3) + 1 +
    (∑ m ∈ Finset.Ico 1 (2 ^ k), direachBlockTime T a k (lowBitPow m)) + 2

/-- **Word-RAM DAG reachability specification**: `direachReachCode mm` writes exact
`direachabilityIter G S` into `[baseR, baseR + a * N)` in at most `direachReachTime T a k`
Word-RAM instructions, preserving registers `dReg r 0 .. 5` and memory outside `baseR` and
`baseScr`. -/
theorem direachReachCode_spec {σ : ℝ} {T : ℕ → ℕ} {r a k baseG baseS baseR baseScr w : ℕ}
    (mm : RectMatMulSubroutine σ T r) (hσ1 : σ ≤ 1)
    (ha1 : 1 ≤ a) (ha_le : a ≤ Nat.ceil (((2 ^ k : ℕ) : ℝ) ^ σ))
    (G : Digraph (Fin (2 ^ k))) [DecidableRel G.Adj] (S : Fin a → Fin (2 ^ k))
    (hd : DireachDisjoint a (2 ^ k) baseG baseS baseR baseScr (direachScratch mm a (2 ^ k)))
    (hfit : Fits w (direachWordBound mm a (2 ^ k) baseG baseS baseR baseScr))
    {x : Data (r + 36)}
    (h0 : x.regs (dReg r 0) = a) (h1 : x.regs (dReg r 1) = 2 ^ k)
    (h2 : x.regs (dReg r 2) = baseG) (h3 : x.regs (dReg r 3) = baseS)
    (h4 : x.regs (dReg r 4) = baseR) (h5 : x.regs (dReg r 5) = baseScr)
    (hG : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG x.mem)
    (hS : ∀ i : Fin a, x.mem (baseS + i.val) = (S i).val) :
    ∃ y : Data (r + 36),
      ExecWithin w (direachReachCode mm) x y (direachReachTime T a k) ∧
      BoolMatAt (direachabilityIter G S) baseR y.mem ∧
      (∀ l : Fin 6, y.regs (dReg r ⟨l.val, by omega⟩) = x.regs (dReg r ⟨l.val, by omega⟩)) ∧
      (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * 2 ^ k) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + direachScratch mm a (2 ^ k)) →
        y.mem addr = x.mem addr) := by
  let N := 2 ^ k
  have hNk : N = 2 ^ k := rfl
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have haN : a ≤ N := by
    have h1' : (N : ℝ) ^ σ ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hσ1
    rw [Real.rpow_one] at h1'
    exact le_trans ha_le (Nat.ceil_le.mpr h1')
  have hfS := direach_fits_Scr hfit
  have hscr_eq : direachScratch mm a N = 2 * (a * N) + N * N + mmScratchMax mm N := rfl
  -- Step 1: Setup registers
  obtain ⟨s0, hs0_ex, hf0, hs0_mem⟩ := direachSetupCode_spec hfit h0 h1 h2 h3 h4 h5
  -- Step 2: Initialize R := direct edges from S
  obtain ⟨s1, hs1_ex, hs1_R, hf1, hs1_out⟩ :=
    initReachCode_spec (mm := mm) G S hd hfit hf0 (hs0_mem ▸ hG) (fun i ↦ hs0_mem ▸ hS i)
  -- Step 3: Set m := 1
  let s2 := s1.set (dReg r 12) 1
  have es2 : ExecWithin (B := .standard) w (.op (.copy (dReg r 12) (dReg r 7))) s1 s2 1 :=
    execCopy hf1.hOne
  have hf2 : DireachFrame a N baseG baseS baseR baseScr s2 :=
    hf1.of_agree fun l hl ↦ by
      have hne : dReg r l ≠ dReg r 12 := fun h' ↦ by
        have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
      simp only [s2, Data.set_regs, Function.update_of_ne hne]
  -- Step 4: Dyadic-sum induction over remaining iterations rem = N - m
  have hloop : ∀ (rem m : ℕ) (s : Data (r + 36)), 1 ≤ m → m + rem = N →
      DireachFrame a N baseG baseS baseR baseScr s →
      s.regs (dReg r 12) = m →
      BoolMatAt (direachIterAux G S (m - 1)) baseR s.mem →
      (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + direachScratch mm a N) →
        s.mem addr = x.mem addr) →
      ∃ y : Data (r + 36),
        ExecWithin w (.loop (.lt (dReg r 12) (dReg r 1)) (direachStepBody mm)) s y
          ((∑ m' ∈ Finset.Ico m N, direachBlockTime T a k (lowBitPow m')) + 2) ∧
        BoolMatAt (direachIterAux G S (N - 1)) baseR y.mem ∧
        DireachFrame a N baseG baseS baseR baseScr y ∧
        (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) →
          ¬ (baseScr ≤ addr ∧ addr < baseScr + direachScratch mm a N) →
          y.mem addr = x.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro m s hm1 hrem hfs hMs hRs hout
      have hmN : m = N := by omega
      subst hmN
      have hend : ¬ (Cond.lt (dReg r 12) (dReg r 1)).Holds s := by
        rw [Cond.holds_lt, hMs, hfs.hN]; omega
      exact ⟨s, ⟨2, by simp, Exec.loop_exit hend⟩, hRs, hfs, hout⟩
    | succ rem ih =>
      intro m s hm1 hrem hfs hMs hRs hout
      have hmN : m < N := by omega
      have hhold : (Cond.lt (dReg r 12) (dReg r 1)).Holds s := by
        rw [Cond.holds_lt, hMs, hfs.hN]; exact hmN
      obtain ⟨h, q0, hhk, hlb, hmq, hb_le_m, hmb_le⟩ :=
        lowBitPow_bounds_of_lt_two_pow hm1 (hNk ▸ hmN)
      set b := lowBitPow m with hb_def
      have hb_pow : b = 2 ^ h := hlb
      have hb1 : 1 ≤ b := by rw [hb_pow]; exact Nat.one_le_two_pow
      have hbN : b ≤ N := by omega
      have hlo_add : (m - b) + b = m := by omega
      have hlo_N : (m - b) + b ≤ N := by omega
      have hq_eq : N / b = 2 ^ (k - h) := by
        rw [hNk, hb_pow]
        have h2k : 2 ^ k = 2 ^ (k - h) * 2 ^ h := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hhk)]
        rw [h2k, Nat.mul_div_cancel _ (Nat.two_pow_pos h)]
      set q := N / b
      have hq1 : 1 ≤ q := by rw [hq_eq]; exact Nat.one_le_two_pow
      have hqN : q ≤ N := Nat.div_le_self N b
      set chunk := (a + q - 1) / q
      obtain ⟨hch1, hch_le, hchunks_le⟩ := div_ceil_chunk_spec hσ1 hhk ha1 ha_le
      have hch1' : 1 ≤ chunk := by simpa [chunk, hq_eq] using hch1
      have hch_le' : chunk ≤ Nat.ceil ((b : ℝ) ^ σ) := by
        simpa [chunk, hq_eq, hb_pow] using hch_le
      have hchunks_le' : (a + chunk - 1) / chunk ≤ q := by
        simpa [chunk, hq_eq] using hchunks_le
      -- Precompute disjointness and fits for splitMatMulCode mm BEFORE chaining ExecWithin
      set bRsub := baseScr
      set bEsub := baseScr + a * N
      set bZ := baseScr + a * N + N * N
      set bMM := baseScr + 2 * (a * N) + N * N
      have hab_le : a * b ≤ a * N := Nat.mul_le_mul_left a hbN
      have hbb_le : b * b ≤ N * N := Nat.mul_le_mul hbN hbN
      have hms_le : mm.scratch b ≤ mmScratchMax mm N := le_mmScratchMax mm hb1 hbN
      have hdZA : DisjointRange bZ (a * b) bRsub (a * b) := Or.inr (by omega)
      have hdZB : DisjointRange bZ (a * b) bEsub (b * b) := Or.inr (by omega)
      have hdSA : DisjointRange bMM (mm.scratch b) bRsub (a * b) := Or.inr (by omega)
      have hdSB : DisjointRange bMM (mm.scratch b) bEsub (b * b) := Or.inr (by omega)
      have hdSZ : DisjointRange bMM (mm.scratch b) bZ (a * b) := Or.inr (by omega)
      have hfit_mm : Fits w (max (max (bRsub + a * b) (bEsub + b * b))
          (max (bZ + a * b) (bMM + mm.scratch b)) + b ^ 3 + 16) := by
        have hb3 : b ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hbN 3
        have hmax1 : max (bRsub + a * b) (bEsub + b * b) ≤ baseScr + direachScratch mm a N :=
          max_le (by dsimp only [bRsub]; omega) (by dsimp only [bEsub]; omega)
        have hmax2 : max (bZ + a * b) (bMM + mm.scratch b) ≤ baseScr + direachScratch mm a N :=
          max_le (by dsimp only [bZ]; omega) (by dsimp only [bMM]; omega)
        have hmax12 : max (max (bRsub + a * b) (bEsub + b * b))
            (max (bZ + a * b) (bMM + mm.scratch b)) ≤ baseScr + direachScratch mm a N :=
          max_le hmax1 hmax2
        have hscr_le : baseScr + direachScratch mm a N ≤
            max (max (baseG + N * N) (baseS + a))
              (max (baseR + a * N) (baseScr + direachScratch mm a N)) :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        exact hfit.of_le (by
          change max (max (bRsub + a * b) (bEsub + b * b))
            (max (bZ + a * b) (bMM + mm.scratch b)) + b ^ 3 + 16 ≤
            direachWordBound mm a N baseG baseS baseR baseScr
          rw [direachWordBound_eq_sum]; omega)
      have hs_G : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG s.mem := fun u v ↦ by
        have hin := fin_addr_lt u v
        rw [hout _ (hd.hRG.symm.not_mem_of_mem ⟨by omega, by omega⟩)
          (hd.hSG.symm.not_mem_of_mem ⟨by omega, by omega⟩)]
        exact hG u v
      -- 1. lowBitPowCode
      obtain ⟨u1, hu1_ex, hu1_B, hu1_f, hu1_M, hu1_mem⟩ :=
        lowBitPowCode_spec (mm := mm) hNk hm1 hmN hfit hfs hMs
      have hu1_B' : u1.regs (dReg r 13) = b := hu1_B.trans hb_def.symm
      -- 2. Compute lo, q, chunk (5 instructions)
      let u2a := u1.set (dReg r 14) (m - b)
      let u2b := u2a.set (dReg r 15) q
      let u2c := u2b.set (dReg r 23) (a + q)
      let u2d := u2c.set (dReg r 23) (a + q - 1)
      let u2 := u2d.set (dReg r 16) chunk
      have eu2a : ExecWithin (B := .standard) w
          (.op (.bin .sub (dReg r 14) (dReg r 12) (dReg r 13))) u1 u2a 1 :=
        execBin (by simp [BinOp.eval, hu1_M, hu1_B']) (direach_fits_small hfit (by omega))
      have eu2b : ExecWithin (B := .standard) w
          (.op (.bin .div (dReg r 15) (dReg r 1) (dReg r 13))) u2a u2b 1 :=
        execBin (by simp [BinOp.eval, u2a, dReg_eq_iff, hu1_f.hN, hu1_B', q])
          (direach_fits_small hfit (by omega))
      have eu2c : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 23) (dReg r 0) (dReg r 15))) u2b u2c 1 :=
        execBin (by simp [BinOp.eval, u2b, u2a, dReg_eq_iff, hu1_f.hA])
          (direach_fits_small hfit (by omega))
      have eu2d : ExecWithin (B := .standard) w
          (.op (.bin .sub (dReg r 23) (dReg r 23) (dReg r 7))) u2c u2d 1 :=
        execBin (by simp [BinOp.eval, u2c, u2b, u2a, dReg_eq_iff, hu1_f.hOne])
          (direach_fits_small hfit (by omega))
      have eu2e : ExecWithin (B := .standard) w
          (.op (.bin .div (dReg r 16) (dReg r 23) (dReg r 15))) u2d u2 1 :=
        execBin (by simp [BinOp.eval, u2d, u2c, u2b, dReg_eq_iff, chunk])
          (direach_fits_small hfit (by
            have : chunk ≤ a + q - 1 := Nat.div_le_self _ _
            omega))
      have hu2_f : DireachFrame a N baseG baseS baseR baseScr u2 :=
        hu1_f.of_agree fun l hl ↦ by
          have hne : ∀ j : Fin 24, j.val ≥ 12 → dReg r l ≠ dReg r j := fun j hj h' ↦ by
            have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
          simp only [u2, u2d, u2c, u2b, u2a, Data.set_regs,
            Function.update_of_ne (hne 16 (by decide)),
            Function.update_of_ne (hne 23 (by decide)),
            Function.update_of_ne (hne 15 (by decide)),
            Function.update_of_ne (hne 14 (by decide))]
      -- 3. extractRSubCode
      set Mcur := direachIterAux G S (m - 1)
      let Rsub : Matrix (Fin a) (Fin b) ℕ :=
        Matrix.of fun i j ↦ if Mcur i ⟨(m - b) + j.val, by omega⟩ then 1 else 0
      obtain ⟨u3, hu3_ex, hu3_Rsub, hu3_reg, hu3_out⟩ :=
        extractRSubCode_spec (mm := mm) hlo_N Mcur hd hfit hu2_f
          (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff, hu1_B'])
          (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff]) (hu1_mem ▸ hRs)
      have hu3_f := hu2_f.of_agree fun l hl ↦ hu3_reg l (by omega)
      -- 4. extractESubCode
      let Esub : Matrix (Fin b) (Fin b) ℕ :=
        Matrix.of fun i j ↦ if G.Adj ⟨(m - b) + i.val, by omega⟩ ⟨m + j.val, by omega⟩ then 1 else 0
      have hu3_G : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG u3.mem := fun u v ↦ by
        have hin := fin_addr_lt u v
        have hnotS : ¬ (baseScr ≤ baseG + u.val * N + v.val ∧
            baseG + u.val * N + v.val < baseScr + a * b) := by
          have hdis := hd.hSG.symm.not_mem_of_mem (x := baseG + u.val * N + v.val)
            ⟨by omega, by dsimp only [N] at *; omega⟩
          intro h; exact hdis ⟨h.1, by dsimp only [N] at hscr_eq hab_le ⊢; omega⟩
        rw [hu3_out _ hnotS]
        exact hu1_mem ▸ hs_G u v
      obtain ⟨u4, hu4_ex, hu4_Esub, hu4_reg, hu4_out⟩ :=
        extractESubCode_spec (mm := mm) hlo_N (by omega : m + b ≤ N) G hd hfit hu3_f
          ((hu3_reg 12 (by decide)).trans (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff, hu1_M]))
          ((hu3_reg 13 (by decide)).trans (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff, hu1_B']))
          ((hu3_reg 14 (by decide)).trans (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff]))
          hu3_G
      have hu4_f := hu3_f.of_agree fun l hl ↦ hu4_reg l (by omega)
      -- 5. Prepare splitMatMulCode registers (7 instructions)
      let c (j : Fin 7) : Fin (r + 36) := ⟨r + j.val, by omega⟩
      have hne_cd : ∀ (j : Fin 7) (l : Fin 24), c j ≠ dReg r l := fun j l h' ↦ by
        have := congrArg Fin.val h'; simp only [c, dReg_val] at this; omega
      let p1 := u4.set (c 0) a
      let p2 := p1.set (c 1) b
      let p3 := p2.set (c 2) bRsub
      let p4 := p3.set (c 3) bEsub
      let p5 := p4.set (c 4) bZ
      let p6 := p5.set (c 5) bMM
      let p7 := p6.set (c 6) chunk
      have ep1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (dReg r 0))) u4 p1 1 :=
        execCopy hu4_f.hA
      have ep2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (dReg r 13))) p1 p2 1 :=
        execCopy (by
          simp only [p1, Data.set_regs, Function.update_of_ne (hne_cd 0 13).symm]
          exact (hu4_reg 13 (by decide)).trans ((hu3_reg 13 (by decide)).trans
            (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff, hu1_B'])))
      have ep3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (dReg r 8))) p2 p3 1 :=
        execCopy (by
          simp only [p2, p1, Data.set_regs, Function.update_of_ne (hne_cd 1 8).symm,
            Function.update_of_ne (hne_cd 0 8).symm]
          exact hu4_f.hRsub)
      have ep4 : ExecWithin (B := .standard) w (.op (.copy (c 3) (dReg r 9))) p3 p4 1 :=
        execCopy (by
          simp only [p3, p2, p1, Data.set_regs, Function.update_of_ne (hne_cd 2 9).symm,
            Function.update_of_ne (hne_cd 1 9).symm, Function.update_of_ne (hne_cd 0 9).symm]
          exact hu4_f.hEsub)
      have ep5 : ExecWithin (B := .standard) w (.op (.copy (c 4) (dReg r 10))) p4 p5 1 :=
        execCopy (by
          simp only [p4, p3, p2, p1, Data.set_regs, Function.update_of_ne (hne_cd 3 10).symm,
            Function.update_of_ne (hne_cd 2 10).symm, Function.update_of_ne (hne_cd 1 10).symm,
            Function.update_of_ne (hne_cd 0 10).symm]
          exact hu4_f.hZ)
      have ep6 : ExecWithin (B := .standard) w (.op (.copy (c 5) (dReg r 11))) p5 p6 1 :=
        execCopy (by
          simp only [p5, p4, p3, p2, p1, Data.set_regs, Function.update_of_ne (hne_cd 4 11).symm,
            Function.update_of_ne (hne_cd 3 11).symm, Function.update_of_ne (hne_cd 2 11).symm,
            Function.update_of_ne (hne_cd 1 11).symm, Function.update_of_ne (hne_cd 0 11).symm]
          exact hu4_f.hMM)
      have ep7 : ExecWithin (B := .standard) w (.op (.copy (c 6) (dReg r 16))) p6 p7 1 :=
        execCopy (by
          simp only [p6, p5, p4, p3, p2, p1, Data.set_regs,
            Function.update_of_ne (hne_cd 5 16).symm,
            Function.update_of_ne (hne_cd 4 16).symm, Function.update_of_ne (hne_cd 3 16).symm,
            Function.update_of_ne (hne_cd 2 16).symm, Function.update_of_ne (hne_cd 1 16).symm,
            Function.update_of_ne (hne_cd 0 16).symm]
          exact (hu4_reg 16 (by decide)).trans ((hu3_reg 16 (by decide)).trans (by simp [u2])))
      have hprep_ex : ExecWithin w (direachPrepMM r) u4 p7 7 :=
        (ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq (ep6.seq ep7)))))).mono (by omega)
      -- 6. Call splitMatMulCode mm via ExecWithin.rename_post
      have hp7_Rsub : MatAt Rsub bRsub (p7.comap (Fin.castAdd 24)).mem := fun i j ↦ by
        have hin := fin_addr_lt i j
        change u4.mem (bRsub + i.val * b + j.val) = Rsub i j
        rw [hu4_out _ (by omega)]
        exact hu3_Rsub i j
      have hp7_Esub : MatAt Esub bEsub (p7.comap (Fin.castAdd 24)).mem := hu4_Esub
      have hRsub_bd : ∀ i j, Rsub i j ≤ b := fun i j ↦ by
        dsimp only [Rsub, Matrix.of_apply]; split_ifs <;> omega
      have hEsub_bd : ∀ i j, Esub i j ≤ b := fun i j ↦ by
        dsimp only [Esub, Matrix.of_apply]; split_ifs <;> omega
      have hne_c : ∀ j₁ j₂ : Fin 7, j₁ ≠ j₂ → c j₁ ≠ c j₂ := fun j₁ j₂ hne h' ↦
        hne (Fin.ext (by have := congrArg Fin.val h'; simp only [c] at this; omega))
      obtain ⟨y0, hy0_ex, hy0_Z, _, hy0_out⟩ :=
        splitMatMulCode_spec mm hb1 hch1' hch_le' Rsub Esub hRsub_bd hEsub_bd
          bRsub bEsub bZ bMM hdZA hdZB hdSA hdSB hdSZ hfit_mm
          (x := p7.comap (Fin.castAdd 24))
          (by change p7.regs (c 0) = a
              simp [p7, p6, p5, p4, p3, p2, p1, hne_c])
          (by change p7.regs (c 1) = b
              simp [p7, p6, p5, p4, p3, p2, hne_c])
          (by change p7.regs (c 2) = bRsub
              simp [p7, p6, p5, p4, p3, hne_c])
          (by change p7.regs (c 3) = bEsub
              simp [p7, p6, p5, p4, hne_c])
          (by change p7.regs (c 4) = bZ
              simp [p7, p6, p5, hne_c])
          (by change p7.regs (c 5) = bMM
              simp [p7, p6, hne_c])
          (by change p7.regs (c 6) = chunk; simp [p7])
          hp7_Rsub hp7_Esub
      have hsm_post := ExecWithin.rename_post (Fin.castAdd_injective (r + 12) 24)
        (Q := fun st ↦ MatAt (Rsub * Esub) bZ st.mem ∧
          ∀ addr, ¬ (bZ ≤ addr ∧ addr < bZ + a * b) →
            ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch b) → st.mem addr = p7.mem addr)
        (by exact ⟨y0, hy0_ex, hy0_Z, hy0_out⟩)
      obtain ⟨u5, hu5_ex, ⟨hu5_Z, hu5_out⟩, hu5_pres⟩ := hsm_post
      dsimp only [Data.comap] at hu5_Z hu5_out
      have hu5_d : ∀ l : Fin 24, u5.regs (dReg r l) = p7.regs (dReg r l) := fun l ↦
        hu5_pres (dReg r l) (fun j hj ↦ by
          have := congrArg Fin.val hj; simp only [Fin.val_castAdd, dReg_val] at this; omega)
      have hu5_u4 : ∀ l : Fin 24, u5.regs (dReg r l) = u4.regs (dReg r l) := fun l ↦ by
        rw [hu5_d l]
        simp only [p7, p6, p5, p4, p3, p2, p1, Data.set_regs,
          Function.update_of_ne (hne_cd 6 l).symm, Function.update_of_ne (hne_cd 5 l).symm,
          Function.update_of_ne (hne_cd 4 l).symm, Function.update_of_ne (hne_cd 3 l).symm,
          Function.update_of_ne (hne_cd 2 l).symm, Function.update_of_ne (hne_cd 1 l).symm,
          Function.update_of_ne (hne_cd 0 l).symm]
      have hu5_f := hu4_f.of_agree fun l _ ↦ hu5_u4 l
      -- 7. orReachBlockCode
      have hu5_R : BoolMatAt Mcur baseR u5.mem := fun i u ↦ by
        have hin := fin_addr_lt i u
        have hnotS : ¬ (baseScr ≤ baseR + i.val * N + u.val ∧
            baseR + i.val * N + u.val < baseScr + direachScratch mm a N) :=
          hd.hSR.symm.not_mem_of_mem (x := baseR + i.val * N + u.val)
            ⟨by omega, by dsimp only [N] at *; omega⟩
        have hnotZ : ¬ (bZ ≤ baseR + i.val * N + u.val ∧
            baseR + i.val * N + u.val < bZ + a * b) :=
          fun h ↦ hnotS ⟨by dsimp only [bZ] at h; omega, by dsimp only [bZ] at h; omega⟩
        have hnotM : ¬ (bMM ≤ baseR + i.val * N + u.val ∧
            baseR + i.val * N + u.val < bMM + mm.scratch b) :=
          fun h ↦ hnotS ⟨by dsimp only [bMM] at h; omega, by dsimp only [bMM] at h; omega⟩
        have hnotE : ¬ (bEsub ≤ baseR + i.val * N + u.val ∧
            baseR + i.val * N + u.val < bEsub + b * b) :=
          fun h ↦ hnotS ⟨by dsimp only [bEsub] at h; omega, by dsimp only [bEsub] at h; omega⟩
        have hnotA : ¬ (bRsub ≤ baseR + i.val * N + u.val ∧
            baseR + i.val * N + u.val < bRsub + a * b) :=
          fun h ↦ hnotS ⟨by dsimp only [bRsub] at h; omega, by dsimp only [bRsub] at h; omega⟩
        rw [hu5_out _ hnotZ hnotM]
        change u4.mem _ = _
        rw [hu4_out _ hnotE, hu3_out _ hnotA]
        exact hu1_mem ▸ hRs i u
      obtain ⟨u6, hu6_ex, hu6_R, hu6_reg, hu6_out⟩ :=
        orReachBlockCode_spec (mm := mm) (by omega : m + b ≤ N) Mcur (Rsub * Esub) hd hfit hu5_f
          ((hu5_u4 12).trans ((hu4_reg 12 (by decide)).trans ((hu3_reg 12 (by decide)).trans
            (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff, hu1_M]))))
          ((hu5_u4 13).trans ((hu4_reg 13 (by decide)).trans ((hu3_reg 13 (by decide)).trans
            (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff, hu1_B']))))
          hu5_R hu5_Z
      -- Show the updated matrix equals direachIterAux G S m
      have hM_step : (Matrix.of fun i u ↦
            Mcur i u || if h : m ≤ u.val ∧ u.val < m + b then
              decide (0 < (Rsub * Esub) i ⟨u.val - m, by omega⟩) else false) =
          direachIterAux G S m := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have hm2k : m < 2 ^ k := hNk ▸ hmN
        ext i u
        conv_rhs => rw [hm_eq, direachIterAux_succ, direachIterStep_apply_of_lt G (hm_eq ▸ hm2k)]
        simp only [← hm_eq, Matrix.of_apply, ← hb_def, Mcur]
        congr 1
        by_cases hu : m ≤ u.val ∧ u.val < m + b
        · rw [dite_eq_left hu, ite_eq_left hu]
          simp only [decide_eq_decide]
          rw [Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
          constructor
          · rintro ⟨t, _, hpos⟩
            refine ⟨⟨m - b + t.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
            · dsimp only [Rsub, Matrix.of_apply] at hpos; split_ifs at hpos with h1
              · exact h1
              · simp at hpos
            · dsimp only [Esub, Matrix.of_apply] at hpos; split_ifs at hpos with h2
              · have hu_eq : (⟨m + (u.val - m), by omega⟩ : Fin (2 ^ k)) = u := by
                  ext; simp; omega
                rw [hu_eq] at h2; exact h2
              · simp at hpos
          · rintro ⟨w', hwlo, hwhi, hMw, hadj⟩
            refine ⟨⟨w'.val - (m - b), by omega⟩, Finset.mem_univ _, ?_⟩
            have hw_eq : (⟨m - b + (w'.val - (m - b)), by omega⟩ : Fin (2 ^ k)) = w' := by
              ext; simp; omega
            have hu_eq : (⟨m + (u.val - m), by omega⟩ : Fin (2 ^ k)) = u := by
              ext; simp; omega
            dsimp only [Rsub, Esub, Matrix.of_apply]
            rw [hw_eq, hu_eq]; simp [Mcur, hMw, hadj]
        · rw [dite_eq_right hu, ite_eq_right hu]
      -- 8. Increment m := m + 1
      let u7 := u6.set (dReg r 12) (m + 1)
      have hu6_M : u6.regs (dReg r 12) = m :=
        (hu6_reg 12 (by decide)).trans ((hu5_u4 12).trans ((hu4_reg 12 (by decide)).trans
          ((hu3_reg 12 (by decide)).trans (by simp [u2, u2d, u2c, u2b, u2a, dReg_eq_iff, hu1_M]))))
      have hu6_f := hu5_f.of_agree fun l hl ↦ hu6_reg l (by omega)
      have eu7 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 12) (dReg r 12) (dReg r 7))) u6 u7 1 :=
        execBin (by simp [BinOp.eval, hu6_M, hu6_f.hOne]) (direach_fits_small hfit (by omega))
      have hu7_f : DireachFrame a N baseG baseS baseR baseScr u7 :=
        hu6_f.of_agree fun l hl ↦ by
          have hne : dReg r l ≠ dReg r 12 := fun h' ↦ by
            have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
          simp only [u7, Data.set_regs, Function.update_of_ne hne]
      have hu7_out : ∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) →
          ¬ (baseScr ≤ addr ∧ addr < baseScr + direachScratch mm a N) →
          u7.mem addr = x.mem addr := fun addr hR' hS' ↦ by
        change u6.mem addr = x.mem addr
        rw [hu6_out addr hR',
          hu5_out addr (by omega) (by omega)]
        change u4.mem addr = x.mem addr
        rw [hu4_out addr (by omega), hu3_out addr (by omega)]
        exact (hu1_mem ▸ rfl : u1.mem addr = s.mem addr).trans (hout addr hR' hS')
      have hsm_time : ((a + chunk - 1) / chunk) * (T b + 14) + 3 ≤ q * (T b + 14) + 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hchunks_le') 3
      have hbody_ex : ExecWithin w (direachStepBody mm) s u7 (direachBlockTime T a k b - 2) := by
        have hseq := hu1_ex.seq ((eu2a.seq (eu2b.seq (eu2c.seq (eu2d.seq eu2e)))).seq
          (hu3_ex.seq (hu4_ex.seq (hprep_ex.seq ((hu5_ex.mono hsm_time).seq
            (hu6_ex.seq eu7))))))
        refine hseq.mono ?_
        unfold direachBlockTime
        dsimp only [q, N] at hsm_time ⊢
        omega
      obtain ⟨y, hy_ex, hyR, hyF, hyOut⟩ :=
        ih (m + 1) u7 (by omega) (by omega) hu7_f (by simp [u7])
          (by rw [Nat.add_sub_cancel, ← hM_step]; exact hu6_R) hu7_out
      have hsum_split : ∑ m' ∈ Finset.Ico m N, direachBlockTime T a k (lowBitPow m') =
          direachBlockTime T a k b +
            ∑ m' ∈ Finset.Ico (m + 1) N, direachBlockTime T a k (lowBitPow m') := by
        have hIco : Finset.Ico m N = insert m (Finset.Ico (m + 1) N) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), hb_def]
      have h2_le_blk : 2 ≤ direachBlockTime T a k b := by unfold direachBlockTime; dsimp only; omega
      exact ⟨y, (execLoopIter hhold hbody_ex hy_ex).mono (by
        rw [hsum_split]; omega), hyR, hyF, hyOut⟩
  obtain ⟨y, hy_ex, hyR, hyF, hyOut⟩ := hloop (N - 1) 1 s2 le_rfl (by omega) hf2
    (by simp [s2]) (by simpa [s2, direachIterAux_zero] using hs1_R)
    (fun addr hR' _ ↦ (hs1_out addr hR').trans (by rw [hs0_mem]))
  have hiter_eq : direachIterAux G S (N - 1) = direachabilityIter G S := by
    rw [direachabilityIter_eq_aux]
    have hN_eq : 2 ^ k = (N - 1) + 1 := by omega
    conv_rhs => rw [hN_eq, direachIterAux_succ, direachIterStep_of_le G (by omega)]
  refine ⟨y, (hs0_ex.seq (hs1_ex.seq (es2.seq hy_ex))).mono ?_, hiter_eq ▸ hyR, fun l ↦ ?_, hyOut⟩
  · unfold direachReachTime; rw [← hNk]; omega
  · fin_cases l
    · exact hyF.hA.trans h0.symm
    · exact hyF.hN.trans h1.symm
    · exact hyF.hBaseG.trans h2.symm
    · exact hyF.hBaseS.trans h3.symm
    · exact hyF.hBaseR.trans h4.symm
    · exact hyF.hBaseScr.trans h5.symm

/-- Monotonicity of `direachBlockTime` in the source count `a`. -/
theorem direachBlockTime_mono_a {T : ℕ → ℕ} {a₁ a₂ k b : ℕ} (h : a₁ ≤ a₂) :
    direachBlockTime T a₁ k b ≤ direachBlockTime T a₂ k b := by
  unfold direachBlockTime; dsimp only
  have h1 : a₁ * (b * 7 + 11) ≤ a₂ * (b * 7 + 11) := Nat.mul_le_mul_right _ h
  have h2 : a₁ * (b * 10 + 11) ≤ a₂ * (b * 10 + 11) := Nat.mul_le_mul_right _ h
  omega

/-- Monotonicity of `direachReachTime` in the source count `a`. -/
theorem direachReachTime_mono_a {T : ℕ → ℕ} {a₁ a₂ k : ℕ} (h : a₁ ≤ a₂) :
    direachReachTime T a₁ k ≤ direachReachTime T a₂ k := by
  unfold direachReachTime
  have h1 : a₁ * (2 ^ k * 7 + 12) ≤ a₂ * (2 ^ k * 7 + 12) := Nat.mul_le_mul_right _ h
  have h2 : ∑ m ∈ Finset.Ico 1 (2 ^ k), direachBlockTime T a₁ k (lowBitPow m) ≤
      ∑ m ∈ Finset.Ico 1 (2 ^ k), direachBlockTime T a₂ k (lowBitPow m) :=
    Finset.sum_le_sum fun _ _ ↦ direachBlockTime_mono_a h
  omega

/-! ### Lemma 2.2 on the Word-RAM (`lem:runtime`, `main.tex:594-596`) -/

/-- **Lemma 2.2 on the Word-RAM** (`lem:runtime`, `main.tex:594-596`): for `0 ≤ σ ≤ 1`, `2 ≤ τ`,
`1 ≤ a ≤ ⌈(2^k)^σ⌉`, and any rectangular matrix multiplication subroutine `mm` with
`T b ≤ c * b ^ τ` (`c > 0`), the total Word-RAM instruction count `direachReachTime T a k` of
`direachReachCode mm` on `N = 2 ^ k` vertices is at most
`(120 * c) * N ^ τ * k + 60 * N * a + 20`, matching `O(n^{ω(σ)} log n + n · |S|)`. -/
theorem lem_runtime_wordRAM {σ τ c : ℝ} {T : ℕ → ℕ} {r k a : ℕ}
    (mm : RectMatMulSubroutine σ T r) (hσ1 : σ ≤ 1) (hτ2 : 2 ≤ τ) (hc : 0 < c)
    (hT_bd : ∀ b : ℕ, 1 ≤ b → (T b : ℝ) ≤ c * (b : ℝ) ^ τ)
    (ha_le : a ≤ Nat.ceil (((2 ^ k : ℕ) : ℝ) ^ σ)) :
    (direachReachTime T a k : ℝ) ≤
      (120 * c) * ((2 ^ k : ℕ) : ℝ) ^ τ * (k : ℝ) + 60 * ((2 ^ k : ℕ) : ℝ) * (a : ℝ) + 20 := by
  have hc1 : (1 : ℝ) ≤ c := by
    have h1 : (1 : ℝ) ≤ (T 1 : ℝ) := by exact_mod_cast sq_le_time_of_rectMatMul mm le_rfl
    have h2 := hT_bd 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h2
    linarith
  have hN1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  -- Bound each dyadic level h ∈ [0, k)
  have hlevel : ∀ h ∈ Finset.range k,
      2 ^ (k - 1 - h) * direachBlockTime T a k (2 ^ h) ≤
        120 * 2 ^ (k - 1 - h) * 2 ^ (k - h) * T (2 ^ h) := by
    intro h hh
    rw [Finset.mem_range] at hh
    set b := 2 ^ h
    set q := 2 ^ (k - h)
    have hb1 : 1 ≤ b := Nat.one_le_two_pow
    have hq1 : 1 ≤ q := Nat.one_le_two_pow
    have h2k_eq : 2 ^ k = q * b := by
      dsimp only [q, b]; rw [← pow_add, Nat.sub_add_cancel (le_of_lt hh)]
    have hdiv_eq : 2 ^ k / b = q := by rw [h2k_eq, Nat.mul_div_cancel _ hb1]
    have hT_sq : b * b ≤ T b := sq_le_time_of_rectMatMul mm hb1
    have hT1 : 1 ≤ T b := le_trans (Nat.mul_pos hb1 hb1) hT_sq
    have hqT1 : 1 ≤ q * T b := Nat.mul_pos hq1 hT1
    have ha_le_qb : a ≤ q * b := by
      have hj_le : k - h ≤ k := by omega
      have hkh : k - (k - h) = h := by omega
      obtain ⟨_, ha_qc, _⟩ := source_split_chunks_le hσ1 hj_le ha_le
      rw [hkh] at ha_qc
      have hcb : Nat.ceil ((b : ℝ) ^ σ) ≤ b := by
        have h1 : (b : ℝ) ^ σ ≤ (b : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb1) hσ1
        rw [Real.rpow_one] at h1
        exact Nat.ceil_le.mpr h1
      exact le_trans ha_qc (Nat.mul_le_mul_left q hcb)
    have hab_le_qT : a * b ≤ q * T b := by
      calc a * b ≤ (q * b) * b := Nat.mul_le_mul_right b ha_le_qb
        _ = q * (b * b) := by ring
        _ ≤ q * T b := Nat.mul_le_mul_left q hT_sq
    have ha_le_qT : a ≤ q * T b := le_trans (Nat.le_mul_of_pos_right a hb1) hab_le_qT
    have hbb_le_qT : b * b ≤ q * T b := le_trans hT_sq (Nat.le_mul_of_pos_left _ hq1)
    have hb_le_qT : b ≤ q * T b := le_trans (Nat.le_mul_of_pos_left b hb1) hbb_le_qT
    have hk_le_qT : k ≤ q * T b := by
      have hk_le_2k : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
      calc k ≤ q * b := h2k_eq ▸ hk_le_2k
        _ ≤ q * (b * b) := Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left b hb1)
        _ ≤ q * T b := Nat.mul_le_mul_left q hT_sq
    have hq_le_qT : q ≤ q * T b := Nat.le_mul_of_pos_right q hT1
    have hblk : direachBlockTime T a k b ≤ 120 * (q * T b) := by
      dsimp only [direachBlockTime]
      rw [hdiv_eq]
      have h1 : a * (b * 7 + 11) = 7 * (a * b) + 11 * a := by ring
      have h2 : b * (b * 7 + 12) = 7 * (b * b) + 12 * b := by ring
      have h3 : q * (T b + 14) = q * T b + 14 * q := by ring
      have h4 : a * (b * 10 + 11) = 10 * (a * b) + 11 * a := by ring
      omega
    calc 2 ^ (k - 1 - h) * direachBlockTime T a k b
        ≤ 2 ^ (k - 1 - h) * (120 * (q * T b)) := Nat.mul_le_mul_left _ hblk
      _ = 120 * 2 ^ (k - 1 - h) * q * T b := by ring
  have hsum_nat : ∑ m ∈ Finset.Ico 1 (2 ^ k), direachBlockTime T a k (lowBitPow m) ≤
      ∑ h ∈ Finset.range k, 120 * 2 ^ (k - 1 - h) * 2 ^ (k - h) * T (2 ^ h) := by
    rw [sum_lowBitPow_Ico]
    exact Finset.sum_le_sum hlevel
  have hsum_real : ((∑ m ∈ Finset.Ico 1 (2 ^ k), direachBlockTime T a k (lowBitPow m) : ℕ) : ℝ) ≤
      (120 * c) * ((2 ^ k : ℕ) : ℝ) ^ τ * (k : ℝ) := by
    calc ((∑ m ∈ Finset.Ico 1 (2 ^ k), direachBlockTime T a k (lowBitPow m) : ℕ) : ℝ)
        ≤ ((∑ h ∈ Finset.range k, 120 * 2 ^ (k - 1 - h) * 2 ^ (k - h) * T (2 ^ h) : ℕ) : ℝ) := by
          exact_mod_cast hsum_nat
      _ = ∑ h ∈ Finset.range k,
            (120 : ℝ) * (2 : ℝ) ^ (k - 1 - h) * (2 : ℝ) ^ (k - h) * (T (2 ^ h) : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ _h ∈ Finset.range k, (120 * c) * ((2 ^ k : ℕ) : ℝ) ^ τ := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          rw [Finset.mem_range] at hh
          have hTb := hT_bd (2 ^ h) Nat.one_le_two_pow
          have h2_le : (2 : ℝ) ^ (k - 1 - h) ≤ (2 : ℝ) ^ (k - h) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2k_split : (2 ^ k : ℕ) = 2 ^ (k - h) * 2 ^ h := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hh)]
          have h2τ : (2 : ℝ) ^ (k - h) * (2 : ℝ) ^ (k - h) ≤ ((2 ^ (k - h) : ℕ) : ℝ) ^ τ := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - h) := one_le_pow₀ (by norm_num)
            calc (2 : ℝ) ^ (k - h) * (2 : ℝ) ^ (k - h) = ((2 : ℝ) ^ (k - h)) ^ (2 : ℝ) := by
                  rw [Real.rpow_two]; ring
              _ ≤ ((2 : ℝ) ^ (k - h)) ^ τ := Real.rpow_le_rpow_of_exponent_le h1 hτ2
          calc (120 : ℝ) * (2 : ℝ) ^ (k - 1 - h) * (2 : ℝ) ^ (k - h) * (T (2 ^ h) : ℝ)
              ≤ (120 : ℝ) * (2 : ℝ) ^ (k - h) * (2 : ℝ) ^ (k -
                h) * (c * ((2 ^ h : ℕ) : ℝ) ^ τ) := by
                have h1 : (120 : ℝ) * (2 : ℝ) ^ (k - 1 - h) * (2 : ℝ) ^ (k - h) ≤
                    (120 : ℝ) * (2 : ℝ) ^ (k - h) * (2 : ℝ) ^ (k - h) := by gcongr
                exact mul_le_mul h1 hTb (by positivity) (by positivity)
            _ = (120 * c) * (((2 : ℝ) ^ (k - h) * (2 : ℝ) ^ (k - h)) * ((2 ^ h : ℕ) : ℝ) ^ τ) := by
                ring
            _ ≤ (120 * c) * (((2 ^ (k - h) : ℕ) : ℝ) ^ τ * ((2 ^ h : ℕ) : ℝ) ^ τ) := by
                gcongr
            _ = (120 * c) * ((2 ^ k : ℕ) : ℝ) ^ τ := by
                rw [h2k_split, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      _ = (120 * c) * ((2 ^ k : ℕ) : ℝ) ^ τ * (k : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hinit_nat : 8 + (a * (2 ^ k * 7 + 12) + 3) + 1 + 2 ≤ 60 * (2 ^ k * a) + 20 := by
    have ha_le_Na : a ≤ 2 ^ k * a := Nat.le_mul_of_pos_left a hN1
    have hmul : a * (2 ^ k * 7 + 12) = 7 * (2 ^ k * a) + 12 * a := by ring
    omega
  have hinit_real : ((8 + (a * (2 ^ k * 7 + 12) + 3) + 1 + 2 : ℕ) : ℝ) ≤
      60 * ((2 ^ k : ℕ) : ℝ) * (a : ℝ) + 20 := by
    have : ((8 + (a * (2 ^ k * 7 + 12) + 3) + 1 + 2 : ℕ) : ℝ) ≤
        ((60 * (2 ^ k * a) + 20 : ℕ) : ℝ) := by exact_mod_cast hinit_nat
    push_cast at this ⊢; linarith
  unfold direachReachTime
  push_cast at hsum_real hinit_real ⊢
  linarith

end Papers.arxiv_2606_25612

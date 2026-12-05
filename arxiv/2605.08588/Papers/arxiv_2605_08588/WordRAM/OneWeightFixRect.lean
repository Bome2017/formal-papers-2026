module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.WordRAM.OneBlock

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Lemma 1 (`lem:one-weight-fix`): Direct Rectangular MM Realization

Direct rectangular matrix-multiplication Word-RAM implementation of **Lemma 1**
(`lem:one-weight-fix`, `main.tex:405-412`): given a tripartite slice `(X, Y, Z)` of sizes
`a, b, c > 0` where every vertex in `X` has weight `wVal`, constructs the `a × b` biadjacency
matrix `A` and the weight-filtered `b × c` matrix `B`, invokes any certified `rmm : RectMMCallee r`
in `rmm.time a b c` steps, and scans the `a × c` product `C` against `X × Z` edges in total time
`≤ rmm.time a b c + 15 * (a * b) + 18 * (b * c) + 18 * (a * c) + 12 * a + 12 * b + 35`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace OneWeightFixRect

/-- Number of caller registers (protocol `0..12` plus scratch `13..23`). -/
abbrev baseRegs : ℕ := 24
/-- Total register count `baseRegs + (r + 7)` including the rectangular-MM callee bank. -/
abbrev totalRegs (r : ℕ) : ℕ := baseRegs + (r + 7)

/-- Protocol register `0`: vertex count `n`. -/
abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `1`: adjacency matrix base `adjBase`. -/
abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `2`: vertex weights base `wtBase`. -/
abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `3`: fixed uniform weight `wVal` of `X`. -/
abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `4`: target triangle weight `S`. -/
abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `5`: size `a = |X|`. -/
abbrev rA {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `6`: size `b = |Y|`. -/
abbrev rB {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `7`: size `c = |Z|`. -/
abbrev rC {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `8`: base address of slice `X`. -/
abbrev rX {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `9`: base address of slice `Y`. -/
abbrev rY {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `10`: base address of slice `Z`. -/
abbrev rZ {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `11`: scratch matrix base `matBase`. -/
abbrev rMat {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs baseRegs; omega⟩
/-- Protocol register `12`: sticky Boolean output flag `rOut`. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs baseRegs; omega⟩

private abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs baseRegs; omega⟩
private abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs baseRegs; omega⟩
private abbrev rBaseB {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs baseRegs; omega⟩
private abbrev rBaseC {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs baseRegs; omega⟩
private abbrev rFree {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs baseRegs; omega⟩
private abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs baseRegs; omega⟩
private abbrev rJ {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs baseRegs; omega⟩
private abbrev rRowAdj {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs baseRegs; omega⟩
private abbrev rRowM {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs baseRegs; omega⟩
private abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨22, by unfold totalRegs baseRegs; omega⟩
private abbrev rVal {r : ℕ} : Fin (totalRegs r) := ⟨23, by unfold totalRegs baseRegs; omega⟩

/-- Disjoint register bank for `rmm.code`. -/
abbrev rectBank {r : ℕ} (k : Fin (r + 7)) : Fin (totalRegs r) := Fin.natAdd baseRegs k

theorem rectBank_injective {r : ℕ} : Function.Injective (rectBank (r := r)) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [rectBank, Fin.val_natAdd] at hv
  exact Fin.ext (by omega)

theorem caller_ne_rectBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < baseRegs)
    (k : Fin (r + 7)) : rectBank k ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [rectBank, Fin.val_natAdd] at hv
  omega

/-- `a × b` biadjacency matrix `A[i, j] = [G.Adj (X i) (Y j)]`. -/
@[expose] noncomputable def rectMatA {n a b : ℕ} (G : SimpleGraph (Fin n))
    (X : Fin a → Fin n) (Y : Fin b → Fin n) (i : Fin a) (j : Fin b) : ℕ :=
  let _ := Classical.decRel G.Adj
  if G.Adj (X i) (Y j) then 1 else 0

/-- `b × c` weight-filtered biadjacency matrix `B[j, k]`. -/
@[expose] noncomputable def rectMatB {n b c : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wVal S : ℕ) (Y : Fin b → Fin n) (Z : Fin c → Fin n) (j : Fin b) (k : Fin c) : ℕ :=
  let _ := Classical.decRel G.Adj
  if G.Adj (Y j) (Z k) ∧ wVal + wt' (Y j) + wt' (Z k) = S then 1 else 0

private theorem rectMatA_le_one {n a b : ℕ} (G : SimpleGraph (Fin n))
    (X : Fin a → Fin n) (Y : Fin b → Fin n) (i : Fin a) (j : Fin b) :
    rectMatA G X Y i j ≤ 1 := by
  unfold rectMatA; dsimp only; split_ifs <;> omega

private theorem rectMatB_le_one {n b c : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (wVal S : ℕ) (Y : Fin b → Fin n) (Z : Fin c → Fin n) (j : Fin b) (k : Fin c) :
    rectMatB G wt' wVal S Y Z j k ≤ 1 := by
  unfold rectMatB; dsimp only; split_ifs <;> omega

private def setup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0;
  rOne ← #1;
  rAddr ← rA * rB;
  rBaseB ← rMat + rAddr;
  rAddr ← rB * rC;
  rBaseC ← rBaseB + rAddr;
  rAddr ← rA * rC;
  rFree ← rBaseC + rAddr;
  rRowM ← rMat;
  rI ← #0 ]

private def rowXSetup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rX + rI;
  rVal ← *rAddr;
  rRowAdj ← rVal * rN;
  rRowAdj ← rAdj + rRowAdj;
  rJ ← #0 ]

private def fillAInner {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rY + rJ;
  rVal ← *rAddr;
  rAddr ← rRowAdj + rVal;
  rVal ← *rAddr;
  rAddr ← rRowM + rJ;
  *rAddr ← rVal;
  rJ ← rJ + rOne ]

private def fillAOuter {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪rowXSetup⟫;
  while rJ < rB do [ ⟪fillAInner⟫ ];
  rRowM ← rRowM + rB;
  rI ← rI + rOne ]

private def setupB {r : ℕ} : Code .standard (totalRegs r) := ram[
  rRowM ← rBaseB;
  rI ← #0 ]

private def rowBSetup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rY + rI;
  rVal ← *rAddr;
  rRowAdj ← rVal * rN;
  rRowAdj ← rAdj + rRowAdj;
  rAddr ← rWt + rVal;
  rVal ← *rAddr;
  rAddr ← rW + rVal;
  rJ ← #0 ]

private def fillBInner {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rZ + rJ;
  rVal ← *rAddr;
  rAddr ← rWt + rVal;
  rVal ← *rAddr;
  rVal ← rVal + rW;
  -- Read `wt[Y[i]]` via `rY + rI` (avoiding clobbering `rBaseC`/`rFree`)
  rAddr ← rY + rI;
  rAddr ← *rAddr;
  rAddr ← rWt + rAddr;
  rAddr ← *rAddr;
  rVal ← rVal + rAddr;
  if rVal = rTarget then [
    rAddr ← rZ + rJ;
    rVal ← *rAddr;
    rAddr ← rRowAdj + rVal;
    rVal ← *rAddr
  ] else [
    rVal ← rZero
  ];
  rAddr ← rRowM + rJ;
  *rAddr ← rVal;
  rJ ← rJ + rOne ]

private def fillBOuter {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪rowBSetup⟫;
  while rJ < rC do [ ⟪fillBInner⟫ ];
  rRowM ← rRowM + rC;
  rI ← rI + rOne ]

private def prepMM {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (rectBank (rectMMArg 0)) rA)⟫;
  ⟪.op (.copy (rectBank (rectMMArg 1)) rB)⟫;
  ⟪.op (.copy (rectBank (rectMMArg 2)) rC)⟫;
  ⟪.op (.copy (rectBank (rectMMArg 3)) rMat)⟫;
  ⟪.op (.copy (rectBank (rectMMArg 4)) rBaseB)⟫;
  ⟪.op (.copy (rectBank (rectMMArg 5)) rBaseC)⟫;
  ⟪.op (.copy (rectBank (rectMMArg 6)) rFree)⟫ ]

private def setupC {r : ℕ} : Code .standard (totalRegs r) := ram[
  rRowM ← rBaseC;
  rI ← #0 ]

private def scanCInner {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rRowM + rJ;
  rVal ← *rAddr;
  if rZero < rVal then [
    rAddr ← rZ + rJ;
    rVal ← *rAddr;
    rAddr ← rRowAdj + rVal;
    rVal ← *rAddr;
    if rZero < rVal then [ rOut ← rOne ] else [ rAddr ← rAddr ]
  ] else [ rAddr ← rAddr ];
  rJ ← rJ + rOne ]

private def scanCOuter {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪rowXSetup⟫;
  while rJ < rC do [ ⟪scanCInner⟫ ];
  rRowM ← rRowM + rC;
  rI ← rI + rOne ]

/-- Direct rectangular MM Word-RAM realization of **Lemma 1** (`lem:one-weight-fix`,
`main.tex:405-412`). -/
def code {r : ℕ} (rmm : RectMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪setup⟫;
  while rI < rA do [ ⟪fillAOuter⟫ ];
  ⟪setupB⟫;
  while rI < rB do [ ⟪fillBOuter⟫ ];
  ⟪prepMM⟫;
  ⟪rmm.code.rename rectBank⟫;
  ⟪setupC⟫;
  while rI < rA do [ ⟪scanCOuter⟫ ] ]

private structure RegsOK {r : ℕ}
    (n adjBase wtBase wVal S a b c xBase yBase zBase matBase : ℕ)
    (u : Data (totalRegs r)) : Prop where
  hrN : u.regs rN = n
  hrAdj : u.regs rAdj = adjBase
  hrWt : u.regs rWt = wtBase
  hrW : u.regs rW = wVal
  hrT : u.regs rTarget = S
  hrA : u.regs rA = a
  hrB : u.regs rB = b
  hrC : u.regs rC = c
  hrX : u.regs rX = xBase
  hrY : u.regs rY = yBase
  hrZ : u.regs rZ = zBase
  hrMat : u.regs rMat = matBase
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hrBB : u.regs rBaseB = matBase + a * b
  hrBC : u.regs rBaseC = matBase + a * b + b * c
  hrFr : u.regs rFree = matBase + a * b + b * c + a * c

private theorem RegsOK.of_agree
    {r n adjBase wtBase wVal S a b c xBase yBase zBase matBase : ℕ}
    {u v : Data (totalRegs r)}
    (h : RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase u)
    (hag : ∀ k : Fin (totalRegs r),
      (k.val ≤ 11 ∨ (13 ≤ k.val ∧ k.val ≤ 17)) → v.regs k = u.regs k) :
    RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase v where
  hrN := by rw [hag _ (by simp)]; exact h.hrN
  hrAdj := by rw [hag _ (by simp)]; exact h.hrAdj
  hrWt := by rw [hag _ (by simp)]; exact h.hrWt
  hrW := by rw [hag _ (by simp)]; exact h.hrW
  hrT := by rw [hag _ (by simp)]; exact h.hrT
  hrA := by rw [hag _ (by simp)]; exact h.hrA
  hrB := by rw [hag _ (by simp)]; exact h.hrB
  hrC := by rw [hag _ (by simp)]; exact h.hrC
  hrX := by rw [hag _ (by simp)]; exact h.hrX
  hrY := by rw [hag _ (by simp)]; exact h.hrY
  hrZ := by rw [hag _ (by simp)]; exact h.hrZ
  hrMat := by rw [hag _ (by simp)]; exact h.hrMat
  hr0 := by rw [hag _ (by simp)]; exact h.hr0
  hr1 := by rw [hag _ (by simp)]; exact h.hr1
  hrBB := by rw [hag _ (by simp)]; exact h.hrBB
  hrBC := by rw [hag _ (by simp)]; exact h.hrBC
  hrFr := by rw [hag _ (by simp)]; exact h.hrFr

private theorem RegsOK.set_scratch_iff
    {r n adjBase wtBase wVal S a b c xBase yBase zBase matBase : ℕ}
    {u : Data (totalRegs r)} {k : Fin (totalRegs r)}
    (hk : k.val = 12 ∨ 18 ≤ k.val) (val : ℕ) :
    RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase (u.set k val) ↔
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase u := by
  have hne : ∀ j : Fin (totalRegs r), (j.val ≤ 11 ∨ (13 ≤ j.val ∧ j.val ≤ 17)) → j ≠ k := by
    intro j hj heq; subst heq; omega
  exact ⟨fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj],
    fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj]⟩

private theorem RegsOK.write_iff
    {r n adjBase wtBase wVal S a b c xBase yBase zBase matBase : ℕ}
    {u : Data (totalRegs r)} (addr val : ℕ) :
    RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase (u.write addr val) ↔
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase u :=
  ⟨fun h => h.of_agree fun _ _ => rfl, fun h => h.of_agree fun _ _ => rfl⟩

private theorem exec_fillA {r w n a b c adjBase wtBase wVal S xBase yBase zBase matBase : ℕ}
    (x uA0 : Data (totalRegs r)) (G : SimpleGraph (Fin n))
    (X : Fin a → Fin n) (Y : Fin b → Fin n)
    (hadj_lt : adjBase + n * n ≤ matBase) (hx_lt : xBase + a ≤ matBase)
    (hy_lt : yBase + b ≤ matBase)
    (hfit : Fits w (matBase + a * b + b * c + a * c + a + b + c + 2))
    (hReg0 : RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uA0)
    (huOut0 : uA0.regs rOut = x.regs rOut) (huRM0 : uA0.regs rRowM = matBase)
    (huI0 : uA0.regs rI = 0) (huMem0 : uA0.mem = x.mem)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmX : ∀ i : Fin a, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin b, x.mem (yBase + j.val) = (Y j).val) :
    ∃ uA : Data (totalRegs r),
      ExecWithin w (.loop (.lt rI rA) fillAOuter) uA0 uA (a * (5 + (b * 9 + 2) + 2 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uA ∧
      uA.regs rOut = x.regs rOut ∧
      (∀ addr < matBase, uA.mem addr = x.mem addr) ∧
      (∀ (i : Fin a) (j : Fin b), uA.mem (matBase + i.val * b + j.val) = rectMatA G X Y i j) := by
  let AInv (i : ℕ) (u : Data (totalRegs r)) : Prop :=
    RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase u ∧
    u.regs rOut = x.regs rOut ∧ u.regs rRowM = matBase + i * b ∧
    (∀ addr < matBase, u.mem addr = x.mem addr) ∧
    (∀ (i' : Fin a) (j' : Fin b), i'.val < i →
      u.mem (matBase + i'.val * b + j'.val) = rectMatA G X Y i' j')
  have hstep : ∀ u, AInv (u.regs rI) u → u.regs rI < a →
      ∃ v, ExecWithin w fillAOuter u v (5 + (b * 9 + 2) + 2) ∧
        AInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huOut, huRM, huMem, huDone⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    let iFin : Fin a := ⟨iVal, hi_lt⟩
    have hib_le : iVal * b + b ≤ a * b := by
      have h1 : (iVal + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hXn_le : (X iFin).val * n + n ≤ n * n := by
      have h1 : ((X iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (X iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hreadX : u.mem (xBase + iVal) = (X iFin).val := by rw [huMem _ (by omega)]; exact hmX iFin
    let AJInv (j : ℕ) (p : Data (totalRegs r)) : Prop :=
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase p ∧
      p.regs rOut = x.regs rOut ∧ p.regs rI = iVal ∧
      p.regs rRowAdj = adjBase + (X iFin).val * n ∧ p.regs rRowM = matBase + iVal * b ∧
      (∀ addr < matBase, p.mem addr = x.mem addr) ∧
      (∀ (i' : Fin a) (j' : Fin b), i'.val < iVal →
        p.mem (matBase + i'.val * b + j'.val) = rectMatA G X Y i' j') ∧
      (∀ j' : Fin b, j'.val < j → p.mem (matBase + iVal * b + j'.val) = rectMatA G X Y iFin j')
    have hinit : ∃ p0, ExecWithin w rowXSetup u p0 5 ∧ AJInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      unfold rowXSetup
      wram_exec [hReg.hrX, huI, hReg.hrN, hReg.hrAdj, hreadX,
        hfit.of_le (by omega : xBase + iVal ≤ _), hfit.of_le (by omega : (X iFin).val * n ≤ _),
        hfit.of_le (by omega : adjBase + (X iFin).val * n ≤ _)]
      exact ⟨⟨by simpa [RegsOK.set_scratch_iff] using hReg,
        by wram_simp [huOut], by wram_simp [huI], by wram_simp, by wram_simp [huRM],
        huMem, huDone, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
    have hjStep : ∀ p, AJInv (p.regs rJ) p → p.regs rJ < b →
        ∃ p', ExecWithin w fillAInner p p' 7 ∧ AJInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpOut, hpI, hpRA, hpRM, hpMem, hpPrev, hpCur⟩ hj_lt
      set jVal := p.regs rJ
      have hpJ : p.regs rJ = jVal := rfl
      let jFin : Fin b := ⟨jVal, hj_lt⟩
      have hreadY : p.mem (yBase + jVal) = (Y jFin).val := by
        rw [hpMem _ (by omega)]; exact hmY jFin
      have hreadAdj : p.mem (adjBase + (X iFin).val * n + (Y jFin).val) =
          rectMatA G X Y iFin jFin := by
        rw [hpMem _ (by have := (Y jFin).isLt; omega)]; exact hmAdj (X iFin) (Y jFin)
      refine WP.exists_execWithin ?_
      unfold fillAInner
      wram_exec [hpReg.hrY, hpJ, hpRA, hpRM, hpReg.hr1, hreadY, hreadAdj,
        hfit.of_le (by omega : yBase + jVal ≤ _),
        hfit.of_le (by
          have := (Y jFin).isLt; omega : adjBase + (X iFin).val * n + (Y jFin).val ≤ _),
        hfit.of_le (by omega : matBase + iVal * b + jVal ≤ _),
        hfit.of_le (by omega : jVal + 1 ≤ _)]
      refine ⟨⟨by simpa [RegsOK.set_scratch_iff, RegsOK.write_iff] using hpReg,
        by wram_simp [hpOut], by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
        ?_, ?_, ?_⟩, by wram_simp⟩
      · intro addr ha
        wram_simp [Data.write_mem,
          Function.update_of_ne (by omega : addr ≠ matBase + iVal * b + jVal)]
        exact hpMem addr ha
      · intro i' j' hi'
        have h1 : (i'.val + 1) * b ≤ iVal * b := Nat.mul_le_mul_right b hi'
        rw [Nat.add_mul, Nat.one_mul] at h1
        wram_simp [Data.write_mem, Function.update_of_ne
          (by have := j'.isLt; omega : matBase + i'.val * b + j'.val ≠ matBase + iVal * b + jVal)]
        exact hpPrev i' j' hi'
      · intro j' hj'
        by_cases hjeq : j'.val = jVal
        · have hjf : j' = jFin := Fin.ext hjeq; subst hjf
          wram_simp [Data.write_mem, jFin, Function.update_self]
        · wram_simp [Data.write_mem, Function.update_of_ne
            (by omega : matBase + iVal * b + j'.val ≠ matBase + iVal * b + jVal)]
          exact hpCur j' (by omega)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hinit
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count AJInv (fun _ h => h.1.hrB)
      hjStep (by omega) (hp0J ▸ hp0)
    obtain ⟨hp1Reg, hp1Out, hp1I, _, hp1RM, hp1Mem, hp1Prev, hp1Cur⟩ := hp1
    have hfin : ∃ v, ExecWithin w
        (ram[ rRowM ← rRowM + rB; rI ← rI + rOne ] : Code .standard (totalRegs r)) p1 v 2 ∧
        AInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [hp1RM, hp1Reg.hrB, hp1I, hp1Reg.hr1,
        hfit.of_le (by omega : matBase + iVal * b + b ≤ _),
        hfit.of_le (by omega : iVal + 1 ≤ _)]
      refine ⟨⟨by simpa [RegsOK.set_scratch_iff] using hp1Reg,
        by wram_simp [hp1Out], by wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
        hp1Mem, ?_⟩, by wram_simp⟩
      intro i' j' hi'
      by_cases hieq : i'.val = iVal
      · have hif : i' = iFin := Fin.ext hieq; subst hif; exact hp1Cur j' j'.isLt
      · exact hp1Prev i' j' (by omega)
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    unfold fillAOuter
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hv, hvI⟩
  have hA0 : AInv 0 uA0 := ⟨hReg0, huOut0, by simpa using huRM0, fun _ _ => by rw [huMem0],
    fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨uA, euA, huA, _⟩ := ExecWithin.loop_count AInv (fun _ h => h.1.hrA)
    hstep (by omega) (huI0 ▸ hA0)
  exact ⟨uA, euA.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    huA.1, huA.2.1, huA.2.2.2.1, fun i j => huA.2.2.2.2 i j i.isLt⟩

private theorem exec_fillB {r w n a b c adjBase wtBase wVal S xBase yBase zBase matBase maxW : ℕ}
    (x uA uB0 : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (Y : Fin b → Fin n) (Z : Fin c → Fin n)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hy_lt : yBase + b ≤ matBase) (hz_lt : zBase + c ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit : Fits w (matBase + a * b + b * c + a * c + a + b + c + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hAMem : ∀ addr < matBase, uA.mem addr = x.mem addr)
    (hReg0 : RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uB0)
    (huOut0 : uB0.regs rOut = x.regs rOut) (huRM0 : uB0.regs rRowM = matBase + a * b)
    (huI0 : uB0.regs rI = 0) (huMem0 : ∀ addr < matBase + a * b, uB0.mem addr = uA.mem addr)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmY : ∀ j : Fin b, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin c, x.mem (zBase + k.val) = (Z k).val) :
    ∃ uB : Data (totalRegs r),
      ExecWithin w (.loop (.lt rI rB) fillBOuter) uB0 uB (b * (8 + (c * 21 + 2) + 2 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uB ∧
      uB.regs rOut = x.regs rOut ∧
      (∀ addr < matBase + a * b, uB.mem addr = uA.mem addr) ∧
      (∀ (j : Fin b) (k : Fin c),
        uB.mem (matBase + a * b + j.val * c + k.val) = rectMatB G wt' wVal S Y Z j k) := by
  let baseB := matBase + a * b
  let BInv (i : ℕ) (u : Data (totalRegs r)) : Prop :=
    RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase u ∧
    u.regs rOut = x.regs rOut ∧ u.regs rRowM = baseB + i * c ∧
    (∀ addr < baseB, u.mem addr = uA.mem addr) ∧
    (∀ (j' : Fin b) (k' : Fin c), j'.val < i →
      u.mem (baseB + j'.val * c + k'.val) = rectMatB G wt' wVal S Y Z j' k')
  have hstep : ∀ u, BInv (u.regs rI) u → u.regs rI < b →
      ∃ v, ExecWithin w fillBOuter u v (8 + (c * 21 + 2) + 2) ∧
        BInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huOut, huRM, huMem, huDone⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    let iFin : Fin b := ⟨iVal, hi_lt⟩
    have hic_le : iVal * c + c ≤ b * c := by
      have h1 : (iVal + 1) * c ≤ b * c := Nat.mul_le_mul_right c hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hYn_le : (Y iFin).val * n + n ≤ n * n := by
      have h1 : ((Y iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Y iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hreadY : u.mem (yBase + iVal) = (Y iFin).val := by
      rw [huMem _ (by omega), hAMem _ (by omega)]; exact hmY iFin
    have hreadWtY : u.mem (wtBase + (Y iFin).val) = wt' (Y iFin) := by
      rw [huMem _ (by have := (Y iFin).isLt; omega), hAMem _ (by have := (Y iFin).isLt; omega)]
      exact hmWt (Y iFin)
    let BJInv (k : ℕ) (p : Data (totalRegs r)) : Prop :=
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase p ∧
      p.regs rOut = x.regs rOut ∧ p.regs rI = iVal ∧
      p.regs rRowAdj = adjBase + (Y iFin).val * n ∧ p.regs rRowM = baseB + iVal * c ∧
      (∀ addr < baseB, p.mem addr = uA.mem addr) ∧
      (∀ (j' : Fin b) (k' : Fin c), j'.val < iVal →
        p.mem (baseB + j'.val * c + k'.val) = rectMatB G wt' wVal S Y Z j' k') ∧
      (∀ k' : Fin c, k'.val < k →
        p.mem (baseB + iVal * c + k'.val) = rectMatB G wt' wVal S Y Z iFin k')
    have hinit : ∃ p0, ExecWithin w rowBSetup u p0 8 ∧ BJInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      unfold rowBSetup
      wram_exec [hReg.hrY, huI, hReg.hrN, hReg.hrAdj, hReg.hrWt, hReg.hrW, hreadY, hreadWtY,
        hfit.of_le (by omega : yBase + iVal ≤ _), hfit.of_le (by omega : (Y iFin).val * n ≤ _),
        hfit.of_le (by omega : adjBase + (Y iFin).val * n ≤ _),
        hfit.of_le (by have := (Y iFin).isLt; omega : wtBase + (Y iFin).val ≤ _),
        hfit_wt.of_le (by have := hwt_le (Y iFin); omega : wVal + wt' (Y iFin) ≤ _)]
      exact ⟨⟨by simpa [RegsOK.set_scratch_iff] using hReg,
        by wram_simp [huOut], by wram_simp [huI], by wram_simp, by wram_simp [huRM, baseB],
        huMem, huDone, fun _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
    have hjStep : ∀ p, BJInv (p.regs rJ) p → p.regs rJ < c →
        ∃ p', ExecWithin w fillBInner p p' 19 ∧ BJInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpOut, hpI, hpRA, hpRM, hpMem, hpPrev, hpCur⟩ hk_lt
      set kVal := p.regs rJ
      have hpK : p.regs rJ = kVal := rfl
      let kFin : Fin c := ⟨kVal, hk_lt⟩
      have hreadZ : p.mem (zBase + kVal) = (Z kFin).val := by
        rw [hpMem _ (by omega), hAMem _ (by omega)]; exact hmZ kFin
      have hreadWtZ : p.mem (wtBase + (Z kFin).val) = wt' (Z kFin) := by
        rw [hpMem _ (by have := (Z kFin).isLt; omega), hAMem _ (by have := (Z kFin).isLt; omega)]
        exact hmWt (Z kFin)
      have hreadYp : p.mem (yBase + iVal) = (Y iFin).val := by
        rw [hpMem _ (by omega), hAMem _ (by omega)]; exact hmY iFin
      have hreadWtYp : p.mem (wtBase + (Y iFin).val) = wt' (Y iFin) := by
        rw [hpMem _ (by have := (Y iFin).isLt; omega), hAMem _ (by have := (Y iFin).isLt; omega)]
        exact hmWt (Y iFin)
      have hfSum1 : Fits w (wt' (Z kFin) + wVal) :=
        hfit_wt.of_le (by have := hwt_le (Z kFin); omega)
      have hfSum2 : Fits w (wt' (Z kFin) + wVal + wt' (Y iFin)) :=
        hfit_wt.of_le (by have := hwt_le (Z kFin); have := hwt_le (Y iFin); omega)
      by_cases hSum : wt' (Z kFin) + wVal + wt' (Y iFin) = S
      · have hSum' : wVal + wt' (Y iFin) + wt' (Z kFin) = S := by omega
        have hreadAdj : p.mem (adjBase + (Y iFin).val * n + (Z kFin).val) =
            rectMatB G wt' wVal S Y Z iFin kFin := by
          rw [hpMem _ (by have := (Z kFin).isLt; omega),
            hAMem _ (by have := (Z kFin).isLt; omega), hmAdj (Y iFin) (Z kFin)]
          unfold rectMatB; by_cases hYZ : G.Adj (Y iFin) (Z kFin) <;> simp [hYZ, hSum']
        refine WP.exists_execWithin ?_
        unfold fillBInner
        wram_exec [hpReg.hrZ, hpK, hpReg.hrWt, hpReg.hrW, hpReg.hrY, hpI, hpReg.hrT, hpRA,
          hpRM, hpReg.hr1, hreadZ, hreadWtZ, hreadYp, hreadWtYp, hreadAdj, hSum,
          hfit.of_le (by omega : zBase + kVal ≤ _),
          hfit.of_le (by have := (Z kFin).isLt; omega : wtBase + (Z kFin).val ≤ _),
          hfSum1, hfit.of_le (by omega : yBase + iVal ≤ _),
          hfit.of_le (by have := (Y iFin).isLt; omega : wtBase + (Y iFin).val ≤ _),
          hfSum2,
          hfit.of_le (by
            have := (Z kFin).isLt; omega : adjBase + (Y iFin).val * n + (Z kFin).val ≤ _),
          hfit.of_le (by omega : baseB + iVal * c + kVal ≤ _),
          hfit.of_le (by omega : kVal + 1 ≤ _)]
        refine ⟨⟨by simpa [RegsOK.set_scratch_iff, RegsOK.write_iff] using hpReg,
          by wram_simp [hpOut], by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
          ?_, ?_, ?_⟩, by wram_simp⟩
        · intro addr ha
          wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : addr ≠ baseB + iVal * c + kVal)]
          exact hpMem addr ha
        · intro j' k' hj'
          have h1 : (j'.val + 1) * c ≤ iVal * c := Nat.mul_le_mul_right c hj'
          rw [Nat.add_mul, Nat.one_mul] at h1
          wram_simp [Data.write_mem, Function.update_of_ne
            (by have := k'.isLt; omega : baseB + j'.val * c + k'.val ≠ baseB + iVal * c + kVal)]
          exact hpPrev j' k' hj'
        · intro k' hk'
          by_cases hkeq : k'.val = kVal
          · have hkf : k' = kFin := Fin.ext hkeq; subst hkf
            wram_simp [Data.write_mem, kFin, Function.update_self]
          · wram_simp [Data.write_mem, Function.update_of_ne
              (by omega : baseB + iVal * c + k'.val ≠ baseB + iVal * c + kVal)]
            exact hpCur k' (by omega)
      · have hB0 : rectMatB G wt' wVal S Y Z iFin kFin = 0 := by
          unfold rectMatB; have : wVal + wt' (Y iFin) + wt' (Z kFin) ≠ S := by omega
          simp [this]
        refine WP.exists_execWithin ?_
        unfold fillBInner
        wram_exec [hpReg.hrZ, hpK, hpReg.hrWt, hpReg.hrW, hpReg.hrY, hpI, hpReg.hrT, hpReg.hr0,
          hpRM, hpReg.hr1, hreadZ, hreadWtZ, hreadYp, hreadWtYp, hSum,
          hfit.of_le (by omega : zBase + kVal ≤ _),
          hfit.of_le (by have := (Z kFin).isLt; omega : wtBase + (Z kFin).val ≤ _),
          hfSum1, hfit.of_le (by omega : yBase + iVal ≤ _),
          hfit.of_le (by have := (Y iFin).isLt; omega : wtBase + (Y iFin).val ≤ _),
          hfSum2, hfit.of_le (by omega : baseB + iVal * c + kVal ≤ _),
          hfit.of_le (by omega : kVal + 1 ≤ _)]
        refine ⟨⟨by simpa [RegsOK.set_scratch_iff, RegsOK.write_iff] using hpReg,
          by wram_simp [hpOut], by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM],
          ?_, ?_, ?_⟩, by wram_simp⟩
        · intro addr ha
          wram_simp [Data.write_mem,
            Function.update_of_ne (by omega : addr ≠ baseB + iVal * c + kVal)]
          exact hpMem addr ha
        · intro j' k' hj'
          have h1 : (j'.val + 1) * c ≤ iVal * c := Nat.mul_le_mul_right c hj'
          rw [Nat.add_mul, Nat.one_mul] at h1
          wram_simp [Data.write_mem, Function.update_of_ne
            (by have := k'.isLt; omega : baseB + j'.val * c + k'.val ≠ baseB + iVal * c + kVal)]
          exact hpPrev j' k' hj'
        · intro k' hk'
          by_cases hkeq : k'.val = kVal
          · have hkf : k' = kFin := Fin.ext hkeq; subst hkf
            wram_simp [Data.write_mem, kFin, Function.update_self, hB0]
          · wram_simp [Data.write_mem, Function.update_of_ne
              (by omega : baseB + iVal * c + k'.val ≠ baseB + iVal * c + kVal)]
            exact hpCur k' (by omega)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hinit
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count BJInv (fun _ h => h.1.hrC)
      hjStep (by omega) (hp0J ▸ hp0)
    obtain ⟨hp1Reg, hp1Out, hp1I, _, hp1RM, hp1Mem, hp1Prev, hp1Cur⟩ := hp1
    have hfin : ∃ v, ExecWithin w
        (ram[ rRowM ← rRowM + rC; rI ← rI + rOne ] : Code .standard (totalRegs r)) p1 v 2 ∧
        BInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [hp1RM, hp1Reg.hrC, hp1I, hp1Reg.hr1,
        hfit.of_le (by omega : baseB + iVal * c + c ≤ _),
        hfit.of_le (by omega : iVal + 1 ≤ _)]
      refine ⟨⟨by simpa [RegsOK.set_scratch_iff] using hp1Reg,
        by wram_simp [hp1Out], by wram_simp [baseB, Nat.add_mul, Nat.one_mul, Nat.add_assoc],
        hp1Mem, ?_⟩, by wram_simp⟩
      intro j' k' hj'
      by_cases hieq : j'.val = iVal
      · have hif : j' = iFin := Fin.ext hieq; subst hif; exact hp1Cur k' k'.isLt
      · exact hp1Prev j' k' (by omega)
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    unfold fillBOuter
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hv, hvI⟩
  have hB0 : BInv 0 uB0 := ⟨hReg0, huOut0, by simpa [baseB] using huRM0, huMem0,
    fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨uB, euB, huB, _⟩ := ExecWithin.loop_count BInv (fun _ h => h.1.hrB)
    hstep (by omega) (huI0 ▸ hB0)
  exact ⟨uB, euB.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    huB.1, huB.2.1, huB.2.2.2.1, fun j k => huB.2.2.2.2 j k j.isLt⟩

private theorem exec_scanC {r w n a b c adjBase wtBase wVal S xBase yBase zBase matBase : ℕ}
    (x uM uC0 : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin a → Fin n) (Y : Fin b → Fin n) (Z : Fin c → Fin n)
    (hadj_lt : adjBase + n * n ≤ matBase) (hx_lt : xBase + a ≤ matBase)
    (hz_lt : zBase + c ≤ matBase)
    (hfit : Fits w (matBase + a * b + b * c + a * c + a + b + c + 2))
    (hC_spec : ∀ (i : Fin a) (k : Fin c),
      uM.mem (matBase + a * b + b * c + i.val * c + k.val) ≠ 0 ↔
        ∃ j : Fin b, rectMatA G X Y i j = 1 ∧ rectMatB G wt' wVal S Y Z j k = 1)
    (hMMem : ∀ addr < matBase, uM.mem addr = x.mem addr)
    (hReg0 : RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uC0)
    (huRM0 : uC0.regs rRowM = matBase + a * b + b * c)
    (huI0 : uC0.regs rI = 0) (huMem0 : uC0.mem = uM.mem)
    (huOut0 : uC0.regs rOut = x.regs rOut) (hrOut : x.regs rOut ≤ 1)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmX : ∀ i : Fin a, x.mem (xBase + i.val) = (X i).val)
    (hmZ : ∀ k : Fin c, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (.loop (.lt rI rA) scanCOuter) uC0 y
        (a * (5 + (c * 13 + 2) + 2 + 2) + 2) ∧
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase y ∧
      y.mem = uM.mem ∧ y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ x.regs rOut = 1 ∨
        ∃ (i : Fin a) (j : Fin b) (k : Fin c),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) := by
  let baseC := matBase + a * b + b * c
  let hasBefore (iLim : ℕ) : Prop :=
    ∃ (i : Fin a) (j : Fin b) (k : Fin c), i.val < iLim ∧
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S
  let hasAt (i : Fin a) (kLim : ℕ) : Prop :=
    ∃ (j : Fin b) (k : Fin c), k.val < kLim ∧
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S
  let CInv (i : ℕ) (u : Data (totalRegs r)) : Prop :=
    RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase u ∧
    u.regs rRowM = baseC + i * c ∧ u.mem = uM.mem ∧
    u.regs rOut ≤ 1 ∧ (u.regs rOut = 1 ↔ x.regs rOut = 1 ∨ hasBefore i)
  have hstep : ∀ u, CInv (u.regs rI) u → u.regs rI < a →
      ∃ v, ExecWithin w scanCOuter u v (5 + (c * 13 + 2) + 2) ∧
        CInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨hReg, huRM, huMem, huOutLe, huOutIff⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    let iFin : Fin a := ⟨iVal, hi_lt⟩
    have hic_le : iVal * c + c ≤ a * c := by
      have h1 : (iVal + 1) * c ≤ a * c := Nat.mul_le_mul_right c hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hXn_le : (X iFin).val * n + n ≤ n * n := by
      have h1 : ((X iFin).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (X iFin).isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
    have hreadX : u.mem (xBase + iVal) = (X iFin).val := by
      rw [huMem, hMMem _ (by omega)]; exact hmX iFin
    let CJInv (k : ℕ) (p : Data (totalRegs r)) : Prop :=
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase p ∧
      p.regs rI = iVal ∧
      p.regs rRowAdj = adjBase + (X iFin).val * n ∧ p.regs rRowM = baseC + iVal * c ∧
      p.mem = uM.mem ∧ p.regs rOut ≤ 1 ∧
      (p.regs rOut = 1 ↔ x.regs rOut = 1 ∨ hasBefore iVal ∨ hasAt iFin k)
    have hinit : ∃ p0, ExecWithin w rowXSetup u p0 5 ∧ CJInv 0 p0 ∧ p0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      unfold rowXSetup
      wram_exec [hReg.hrX, huI, hReg.hrN, hReg.hrAdj, hreadX,
        hfit.of_le (by omega : xBase + iVal ≤ _), hfit.of_le (by omega : (X iFin).val * n ≤ _),
        hfit.of_le (by omega : adjBase + (X iFin).val * n ≤ _)]
      refine ⟨⟨by simpa [RegsOK.set_scratch_iff] using hReg,
        by wram_simp [huI], by wram_simp, by wram_simp [huRM], huMem,
        by wram_simp [huOutLe], ?_⟩, by wram_simp⟩
      wram_simp [huOutIff, hasAt]; simp
    have hjStep : ∀ p, CJInv (p.regs rJ) p → p.regs rJ < c →
        ∃ p', ExecWithin w scanCInner p p' 11 ∧ CJInv (p.regs rJ + 1) p' ∧
          p'.regs rJ = p.regs rJ + 1 := by
      intro p ⟨hpReg, hpI, hpRA, hpRM, hpMem, hpOutLe, hpOutIff⟩ hk_lt
      set kVal := p.regs rJ
      have hpK : p.regs rJ = kVal := rfl
      let kFin : Fin c := ⟨kVal, hk_lt⟩
      have hC_iff : p.mem (baseC + iVal * c + kVal) ≠ 0 ↔
          ∃ j : Fin b, G.Adj (X iFin) (Y j) ∧ G.Adj (Y j) (Z kFin) ∧
            wVal + wt' (Y j) + wt' (Z kFin) = S := by
        rw [hpMem, hC_spec iFin kFin]
        constructor
        · rintro ⟨j, hA1, hB1⟩
          unfold rectMatA at hA1; unfold rectMatB at hB1
          split_ifs at hA1 with hA
          split_ifs at hB1 with hB
          exact ⟨j, hA, hB.1, hB.2⟩
        · rintro ⟨j, h1, h2, h3⟩
          exact ⟨j, by unfold rectMatA; simp [h1], by unfold rectMatB; simp [h2, h3]⟩
      by_cases hCpos : 0 < p.mem (baseC + iVal * c + kVal)
      · have hreadZ : p.mem (zBase + kVal) = (Z kFin).val := by
          rw [hpMem, hMMem _ (by omega)]; exact hmZ kFin
        have hreadAdj : p.mem (adjBase + (X iFin).val * n + (Z kFin).val) =
            let _ := Classical.decRel G.Adj; if G.Adj (X iFin) (Z kFin) then 1 else 0 := by
          rw [hpMem, hMMem _ (by have := (Z kFin).isLt; omega)]; exact hmAdj (X iFin) (Z kFin)
        by_cases hXZ : G.Adj (X iFin) (Z kFin)
        · have hAdj1 : p.mem (adjBase + (X iFin).val * n + (Z kFin).val) = 1 := by
            simp only [hreadAdj, hXZ, ↓reduceIte]
          obtain ⟨jW, hj1, hj2, hj3⟩ := hC_iff.mp (by omega)
          refine WP.exists_execWithin ?_
          unfold scanCInner
          wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hr1, hpReg.hrZ, hpRA, hCpos, hreadZ, hAdj1,
            hfit.of_le (by omega : baseC + iVal * c + kVal ≤ _),
            hfit.of_le (by omega : zBase + kVal ≤ _),
            hfit.of_le (by
              have := (Z kFin).isLt; omega : adjBase + (X iFin).val * n + (Z kFin).val ≤ _),
            hfit.of_le (by omega : kVal + 1 ≤ _)]
          refine ⟨⟨by simpa [RegsOK.set_scratch_iff] using hpReg,
            by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM], hpMem,
            by wram_simp, ?_⟩, by wram_simp⟩
          wram_simp
          exact iff_of_true trivial (Or.inr (Or.inr ⟨jW, kFin, by simp [kFin], hj1, hj2, hXZ, hj3⟩))
        · have hAdj0 : p.mem (adjBase + (X iFin).val * n + (Z kFin).val) = 0 := by
            simp only [hreadAdj, hXZ, ↓reduceIte]
          refine WP.exists_execWithin ?_
          unfold scanCInner
          wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hr1, hpReg.hrZ, hpRA, hCpos, hreadZ, hAdj0,
            hfit.of_le (by omega : baseC + iVal * c + kVal ≤ _),
            hfit.of_le (by omega : zBase + kVal ≤ _),
            hfit.of_le (by
              have := (Z kFin).isLt; omega : adjBase + (X iFin).val * n + (Z kFin).val ≤ _),
            hfit.of_le (by omega : kVal + 1 ≤ _)]
          refine ⟨⟨by simpa [RegsOK.set_scratch_iff] using hpReg,
            by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM], hpMem,
            by wram_simp [hpOutLe], ?_⟩, by wram_simp⟩
          wram_simp [hpOutIff]
          constructor
          · rintro (h | h | ⟨j, k', hk', h1, h2, h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨j, k', by omega, h1, h2, h3, h4⟩)
          · rintro (h | h | ⟨j, k', hk', h1, h2, h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · by_cases hkeq : k'.val = kVal
              · have hkf : k' = kFin := Fin.ext hkeq; subst hkf; exact absurd h3 hXZ
              · exact Or.inr (Or.inr ⟨j, k', by omega, h1, h2, h3, h4⟩)
      · have hC0 : p.mem (baseC + iVal * c + kVal) = 0 := by omega
        refine WP.exists_execWithin ?_
        unfold scanCInner
        wram_exec [hpRM, hpK, hpReg.hr0, hpReg.hr1, hC0,
          hfit.of_le (by omega : baseC + iVal * c + kVal ≤ _),
          hfit.of_le (by omega : kVal + 1 ≤ _)]
        refine ⟨⟨by simpa [RegsOK.set_scratch_iff] using hpReg,
          by wram_simp [hpI], by wram_simp [hpRA], by wram_simp [hpRM], hpMem,
          by wram_simp [hpOutLe], ?_⟩, by wram_simp⟩
        wram_simp [hpOutIff]
        constructor
        · rintro (h | h | ⟨j, k', hk', h1, h2, h3, h4⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨j, k', by omega, h1, h2, h3, h4⟩)
        · rintro (h | h | ⟨j, k', hk', h1, h2, h3, h4⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · by_cases hkeq : k'.val = kVal
            · have hkf : k' = kFin := Fin.ext hkeq; subst hkf
              exact absurd (hC_iff.mpr ⟨j, h1, h2, h4⟩) (by omega)
            · exact Or.inr (Or.inr ⟨j, k', by omega, h1, h2, h3, h4⟩)
    obtain ⟨p0, ep0, hp0, hp0J⟩ := hinit
    obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count CJInv (fun _ h => h.1.hrC)
      hjStep (by omega) (hp0J ▸ hp0)
    obtain ⟨qReg, qI, _, qRM, qMem, qOutLe, qOutIff⟩ := hp1
    have hfin : ∃ v, ExecWithin w
        (ram[ rRowM ← rRowM + rC; rI ← rI + rOne ] : Code .standard (totalRegs r)) p1 v 2 ∧
        CInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [qRM, qReg.hrC, qI, qReg.hr1,
        hfit.of_le (by omega : baseC + iVal * c + c ≤ _),
        hfit.of_le (by omega : iVal + 1 ≤ _)]
      refine ⟨⟨by simpa [RegsOK.set_scratch_iff] using qReg,
        by wram_simp [baseC, Nat.add_mul, Nat.one_mul, Nat.add_assoc], qMem,
        by wram_simp [qOutLe], ?_⟩, by wram_simp⟩
      wram_simp [qOutIff]
      constructor
      · rintro (h | ⟨i', j, k, hi', h1, h2, h3, h4⟩ | ⟨j, k, _, h1, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i', j, k, by omega, h1, h2, h3, h4⟩
        · exact Or.inr ⟨iFin, j, k, by simp [iFin], h1, h2, h3, h4⟩
      · rintro (h | ⟨i', j, k, hi', h1, h2, h3, h4⟩)
        · exact Or.inl h
        · by_cases hieq : i'.val = iVal
          · have hif : i' = iFin := Fin.ext hieq; subst hif
            exact Or.inr (Or.inr ⟨j, k, k.isLt, h1, h2, h3, h4⟩)
          · exact Or.inr (Or.inl ⟨i', j, k, by omega, h1, h2, h3, h4⟩)
    obtain ⟨v, ev, hv, hvI⟩ := hfin
    unfold scanCOuter
    exact ⟨v, (ep0.seq (ep1.seq ev)).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hv, hvI⟩
  have hC0 : CInv 0 uC0 :=
    ⟨hReg0, by simpa [baseC] using huRM0, huMem0, huOut0 ▸ hrOut, by simp [huOut0, hasBefore]⟩
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count CInv (fun _ h => h.1.hrA)
    hstep (by omega) (huI0 ▸ hC0)
  obtain ⟨yReg, _, hyMem, hyOutLe, hyOutIff⟩ := hy
  have hiff : hasBefore a ↔ ∃ (i : Fin a) (j : Fin b) (k : Fin c),
      G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
      wVal + wt' (Y j) + wt' (Z k) = S :=
    ⟨fun ⟨i, j, k, _, h1, h2, h3, h4⟩ => ⟨i, j, k, h1, h2, h3, h4⟩,
     fun ⟨i, j, k, h1, h2, h3, h4⟩ => ⟨i, j, k, i.isLt, h1, h2, h3, h4⟩⟩
  exact ⟨y, ey.mono (by rw [huI0]; simp only [Nat.sub_zero]; exact le_rfl),
    yReg, hyMem, hyOutLe, hyOutIff.trans (or_congr_right hiff)⟩

private theorem exec_setup {r w n a b c adjBase wtBase wVal S xBase yBase zBase matBase : ℕ}
    (x : Data (totalRegs r))
    (hfit : Fits w (matBase + a * b + b * c + a * c + a + b + c + 2))
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrW : x.regs rW = wVal) (hrT : x.regs rTarget = S)
    (hrA : x.regs rA = a) (hrB : x.regs rB = b) (hrC : x.regs rC = c)
    (hrX : x.regs rX = xBase) (hrY : x.regs rY = yBase) (hrZ : x.regs rZ = zBase)
    (hrMat : x.regs rMat = matBase) :
    ∃ u0, ExecWithin w setup x u0 10 ∧
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase u0 ∧
      u0.regs rOut = x.regs rOut ∧ u0.regs rRowM = matBase ∧ u0.regs rI = 0 ∧
      u0.mem = x.mem := by
  refine WP.exists_execWithin ?_
  unfold setup
  wram_exec [hrA, hrB, hrC, hrMat, hfit.of_le (by omega : 1 ≤ _),
    hfit.of_le (by omega : a * b ≤ _), hfit.of_le (by omega : matBase + a * b ≤ _),
    hfit.of_le (by omega : b * c ≤ _), hfit.of_le (by omega : matBase + a * b + b * c ≤ _),
    hfit.of_le (by omega : a * c ≤ _),
    hfit.of_le (by omega : matBase + a * b + b * c + a * c ≤ _)]
  exact ⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrWt], by wram_simp [hrW],
    by wram_simp [hrT], by wram_simp [hrA], by wram_simp [hrB], by wram_simp [hrC],
    by wram_simp [hrX], by wram_simp [hrY], by wram_simp [hrZ], by wram_simp [hrMat],
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩,
    by wram_simp, by wram_simp [hrMat], by wram_simp, rfl⟩

private theorem exec_setupB {r w n a b c adjBase wtBase wVal S xBase yBase zBase matBase : ℕ}
    (uA : Data (totalRegs r))
    (hAReg : RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uA) :
    ∃ uB0, ExecWithin w setupB uA uB0 2 ∧
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uB0 ∧
      uB0.regs rOut = uA.regs rOut ∧ uB0.regs rRowM = matBase + a * b ∧
      uB0.regs rI = 0 ∧ uB0.mem = uA.mem := by
  refine WP.exists_execWithin ?_
  unfold setupB
  wram_exec [hAReg.hrBB]
  exact ⟨by simpa [RegsOK.set_scratch_iff] using hAReg,
    by wram_simp, by wram_simp, by wram_simp, rfl⟩

private theorem exec_prepMM {r w n a b c adjBase wtBase wVal S xBase yBase zBase matBase : ℕ}
    (uB : Data (totalRegs r))
    (hBReg : RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uB) :
    ∃ uP, ExecWithin w prepMM uB uP 7 ∧
      (∀ k : Fin (totalRegs r), k.val < baseRegs → uP.regs k = uB.regs k) ∧
      uP.regs (rectBank (rectMMArg 0)) = a ∧ uP.regs (rectBank (rectMMArg 1)) = b ∧
      uP.regs (rectBank (rectMMArg 2)) = c ∧ uP.regs (rectBank (rectMMArg 3)) = matBase ∧
      uP.regs (rectBank (rectMMArg 4)) = matBase + a * b ∧
      uP.regs (rectBank (rectMMArg 5)) = matBase + a * b + b * c ∧
      uP.regs (rectBank (rectMMArg 6)) = matBase + a * b + b * c + a * c ∧
      uP.mem = uB.mem := by
  have hne : ∀ (k : Fin (totalRegs r)), k.val < baseRegs → ∀ j : Fin (r + 7), k ≠ rectBank j :=
    fun k hk j h => caller_ne_rectBank k hk j h.symm
  refine WP.exists_execWithin ?_
  unfold prepMM
  wram_exec []
  refine ⟨fun k hk => by simp only [Data.set_regs, Function.update_of_ne (hne k hk _)],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    simp [baseRegs,
      hBReg.hrA, hBReg.hrB, hBReg.hrC, hBReg.hrMat, hBReg.hrBB, hBReg.hrBC, hBReg.hrFr]

private theorem exec_setupC {r w n a b c adjBase wtBase wVal S xBase yBase zBase matBase : ℕ}
    (uM : Data (totalRegs r))
    (hMReg : RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uM) :
    ∃ uC0, ExecWithin w setupC uM uC0 2 ∧
      RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uC0 ∧
      uC0.regs rRowM = matBase + a * b + b * c ∧ uC0.regs rI = 0 ∧
      uC0.mem = uM.mem ∧ uC0.regs rOut = uM.regs rOut := by
  refine WP.exists_execWithin ?_
  unfold setupC
  wram_exec [hMReg.hrBC]
  exact ⟨by simpa [RegsOK.set_scratch_iff] using hMReg,
    by wram_simp, by wram_simp, rfl, by wram_simp⟩

/-- **Word-RAM Lemma 1 (`lem:one-weight-fix`, `main.tex:405-412`) with Rectangular MM**:
Given any `rmm : RectMMCallee r`, decides a node-weighted tripartite slice `(X, Y, Z)` with
uniform weight `wVal` on `X` in
`≤ rmm.time a b c + 15 * (a * b) + 25 * (b * c) + 18 * (a * c) + 25 * a + 15 * b + 35`
charged Word-RAM instructions (`O(MM(a, b, c) + ab + bc + ac)`). -/
theorem exec {r w n a b c adjBase wtBase wVal S xBase yBase zBase matBase maxW : ℕ}
    (rmm : RectMMCallee r) (x : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin a → Fin n) (Y : Fin b → Fin n) (Z : Fin c → Fin n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hadj_lt : adjBase + n * n ≤ matBase) (hwt_lt : wtBase + n ≤ matBase)
    (hx_lt : xBase + a ≤ matBase) (hy_lt : yBase + b ≤ matBase) (hz_lt : zBase + c ≤ matBase)
    (hwt_le : ∀ v, wt' v ≤ maxW) (hwVal_le : wVal ≤ maxW)
    (hfit : Fits w (matBase + a * b + b * c + a * c + a + b + c + 2))
    (hfit_wt : Fits w (3 * maxW + 1))
    (hw_rmm : rmm.widthCoeff * Nat.clog 2 (matBase + a * b + b * c + a * c + a + b + c + 2) ≤ w)
    (hrN : x.regs rN = n) (hrAdj : x.regs rAdj = adjBase) (hrWt : x.regs rWt = wtBase)
    (hrW : x.regs rW = wVal) (hrT : x.regs rTarget = S)
    (hrA : x.regs rA = a) (hrB : x.regs rB = b) (hrC : x.regs rC = c)
    (hrX : x.regs rX = xBase) (hrY : x.regs rY = yBase) (hrZ : x.regs rZ = zBase)
    (hrMat : x.regs rMat = matBase) (hrOut : x.regs rOut ≤ 1)
    (hmAdj : ∀ u v : Fin n, x.mem (adjBase + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0)
    (hmWt : ∀ v : Fin n, x.mem (wtBase + v.val) = wt' v)
    (hmX : ∀ i : Fin a, x.mem (xBase + i.val) = (X i).val)
    (hmY : ∀ j : Fin b, x.mem (yBase + j.val) = (Y j).val)
    (hmZ : ∀ k : Fin c, x.mem (zBase + k.val) = (Z k).val) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (code rmm) x y
        (rmm.time a b c + 15 * (a * b) + 25 * (b * c) + 18 * (a * c) + 25 * a + 15 * b + 35) ∧
      y.regs rN = n ∧ y.regs rAdj = adjBase ∧ y.regs rWt = wtBase ∧
      y.regs rW = wVal ∧ y.regs rTarget = S ∧ y.regs rA = a ∧ y.regs rB = b ∧ y.regs rC = c ∧
      y.regs rX = xBase ∧ y.regs rY = yBase ∧ y.regs rZ = zBase ∧ y.regs rMat = matBase ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ x.regs rOut = 1 ∨
        ∃ (i : Fin a) (j : Fin b) (k : Fin c),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      ∀ addr < matBase, y.mem addr = x.mem addr := by
  let baseB := matBase + a * b
  let baseC := baseB + b * c
  let free := baseC + a * c
  obtain ⟨uA0, euA0, hA0Reg, hA0Out, hA0RM, hA0I, hA0Mem⟩ :=
    exec_setup x hfit hrN hrAdj hrWt hrW hrT hrA hrB hrC hrX hrY hrZ hrMat
  obtain ⟨uA, euA, hAReg, hAOut, hAMem, hADone⟩ :=
    exec_fillA x uA0 G X Y hadj_lt hx_lt hy_lt hfit hA0Reg hA0Out hA0RM hA0I hA0Mem hmAdj hmX hmY
  obtain ⟨uB0, euB0, hB0Reg, hB0Out, hB0RM, hB0I, hB0Mem⟩ := exec_setupB uA hAReg
  obtain ⟨uB, euB, hBReg, hBOut, hBMem, hBDone⟩ :=
    exec_fillB x uA uB0 G wt' Y Z hadj_lt hwt_lt hy_lt hz_lt hwt_le hwVal_le hfit hfit_wt hAMem
      hB0Reg (hB0Out.trans hAOut) hB0RM hB0I (fun _ _ => by rw [hB0Mem]) hmAdj hmWt hmY hmZ
  obtain ⟨uP, euP, hPFrame, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hPMem⟩ := exec_prepMM uB hBReg
  obtain ⟨uM, euM, ⟨hC_spec, hM_pres⟩, hMFrame⟩ := ExecWithin.rename_post rectBank_injective
    (rmm.exec w a b c matBase baseB baseC free (uP.comap rectBank) (rectMatA G X Y)
      (rectMatB G wt' wVal S Y Z) ha hb hc le_rfl le_rfl le_rfl hw_rmm
      hP0 hP1 hP2 hP3 hP4 hP5 hP6 (rectMatA_le_one G X Y) (rectMatB_le_one G wt' wVal S Y Z)
      (fun i j => by
        change uP.mem _ = _
        have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [hPMem, hBMem _ (by have := j.isLt; omega)]; exact hADone i j)
      (fun j k => by change uP.mem _ = _; rw [hPMem]; exact hBDone j k))
  have hMEq : ∀ k : Fin (totalRegs r), k.val < baseRegs → uM.regs k = uB.regs k := fun k hk => by
    rw [hMFrame k (caller_ne_rectBank k hk), hPFrame k hk]
  have hMReg : RegsOK n adjBase wtBase wVal S a b c xBase yBase zBase matBase uM :=
    hBReg.of_agree fun k hk => hMEq k (by unfold baseRegs; omega)
  have hMOut : uM.regs rOut = x.regs rOut := by rw [hMEq rOut (by simp [baseRegs]), hBOut]
  have hMMem : ∀ addr < matBase, uM.mem addr = x.mem addr := fun addr haddr => by
    have h1 : uM.mem addr = uP.mem addr := hM_pres addr haddr
    rw [h1, hPMem, hBMem addr (by omega), hAMem addr haddr]
  obtain ⟨uC0, euC0, hC0Reg, hC0RM, hC0I, hC0Mem, hC0Out⟩ := exec_setupC uM hMReg
  obtain ⟨y, ey, yReg, hyMem, hyOutLe, hyOutIff⟩ :=
    exec_scanC x uM uC0 G wt' X Y Z hadj_lt hx_lt hz_lt hfit hC_spec hMMem hC0Reg hC0RM hC0I
      hC0Mem (hC0Out.trans hMOut) hrOut hmAdj hmX hmZ
  have htime : 10 + (a * (5 + (b * 9 + 2) + 2 + 2) + 2 +
      (2 + (b * (8 + (c * 21 + 2) + 2 + 2) + 2 +
        (7 + (rmm.time a b c + (2 + (a * (5 + (c * 13 + 2) + 2 + 2) + 2))))))) ≤
      rmm.time a b c + 15 * (a * b) + 25 * (b * c) + 18 * (a * c) + 25 * a + 15 * b + 35 := by
    have h1 : a * (5 + (b * 9 + 2) + 2 + 2) = 9 * (a * b) + 11 * a := by ring
    have h2 : b * (8 + (c * 21 + 2) + 2 + 2) = 21 * (b * c) + 14 * b := by ring
    have h3 : a * (5 + (c * 13 + 2) + 2 + 2) = 13 * (a * c) + 11 * a := by ring
    omega
  unfold code
  exact ⟨y, (euA0.seq (euA.seq (euB0.seq (euB.seq (euP.seq (euM.seq (euC0.seq ey))))))).mono htime,
    yReg.hrN, yReg.hrAdj, yReg.hrWt, yReg.hrW, yReg.hrT, yReg.hrA, yReg.hrB, yReg.hrC,
    yReg.hrX, yReg.hrY, yReg.hrZ, yReg.hrMat, hyOutLe, hyOutIff,
    fun addr haddr => by rw [hyMem]; exact hMMem addr haddr⟩

end OneWeightFixRect

end Papers.arxiv_2605_08588

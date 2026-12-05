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

public import Papers.arxiv_2606_25612.WordRAMTightnessSub
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM BMM Tightness Reduction and Non-Vacuity Witnesses

This module formalizes the tightness remark following Theorem 1.1 (`main.tex:376`): any
deterministic, width-blind Word-RAM multi-source reachability subroutine running in time `T(N)` on
`N`-vertex topologically ordered DAGs with `|S| ≤ ⌈N^σ⌉` sources yields a deterministic,
width-blind Word-RAM subroutine computing the `a × n` by `n × n` Boolean matrix product
(`1 ≤ a ≤ ⌈n^σ⌉`) in `T(a + 2 * n) + O(n^2)` Word-RAM instructions via the three-layered digraph
`threeLayeredDigraphFin A B`.

We also construct explicit unconditional, non-degenerate joint-hypothesis witnesses for:
* `MSRSubroutine` (inhabited by `msrCode schoolbookMatMul`),
* `MSRInstance (1 / 2)` on a 4-vertex general digraph containing a 2-cycle `0 ↔ 1` and DAG tail
  `1 → 2 → 3` with 2 sources, and
* `WitnessInstance (1 / 2)` on a `2 × 4` by `4 × 4` Boolean product with multi-witness entries.

## Main definitions

* `Papers.arxiv_2606_25612.MSRSubroutine`: Word-RAM multi-source reachability subroutine
  contract on topologically ordered DAGs.
* `Papers.arxiv_2606_25612.msrSubroutineOfRectMatMul`: inhabitation of `MSRSubroutine` by
  `msrCode mm`.
* `Papers.arxiv_2606_25612.threeLayeredBMMCode`: compiled deterministic, width-blind Word-RAM
  reduction from rectangular Boolean matrix multiplication to multi-source reachability.

## Main results

* `Papers.arxiv_2606_25612.thm_multi_source_tightness` (`main.tex:376`): exactness and
  `T(a + 2 * n) + 110 * n ^ 2 + 80` Word-RAM time bound of `threeLayeredBMMCode msr`.
* `Papers.arxiv_2606_25612.witnessGeneralMSRInstance_nondegenerate`,
  `Papers.arxiv_2606_25612.witnessBMMInstance_nondegenerate`,
  `Papers.arxiv_2606_25612.witnessTightness_nonvacuous`: unconditional non-degenerate
  joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM

/-! ### Decidability of `threeLayeredDigraphFin` -/

/-- Constructive decidability of edges in `threeLayeredDigraphFin A B`. -/
instance instDecidableRelThreeLayeredDigraphFin {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) Bool) (B : Matrix (Fin b) (Fin c) Bool) :
    DecidableRel (threeLayeredDigraphFin A B).Adj := fun u v ↦
  decidable_of_iff _ (threeLayeredDigraphFin_adj_iff A B u v).symm

/-! ### Multi-source reachability Word-RAM subroutine contract and inhabitation -/

/-- A deterministic, width-blind Word-RAM multi-source reachability subroutine for aspect `σ`:
solves any topologically ordered `n`-vertex DAG with `1 ≤ a ≤ ⌈n^σ⌉` sources in `T n`
instructions.

Register calling convention (`6 ≤ r`):
* `reg 0 = a`, `reg 1 = n`, `reg 2 = baseG`, `reg 3 = baseS`, `reg 4 = baseR`, `reg 5 = wb`. -/
structure MSRSubroutine (σ : ℝ) (T : ℕ → ℕ) (r : ℕ) where
  hr : 6 ≤ r
  /-- Underlying Word-RAM program implementing DAG multi-source reachability. -/
  code : Code .standard r
  randFree : code.IsRandFree
  widthBlind : ¬ code.ReadsWidth
  /-- Scratch space required above the write barrier as a function of `(a, n)`. -/
  scratch : ℕ → ℕ → ℕ
  /-- Maximum machine word value accessed as a function of `(a, n, wb)`. -/
  wordBound : ℕ → ℕ → ℕ → ℕ
  spec :
    ∀ {a n baseG baseS baseR wb w : ℕ}
      (_ha1 : 1 ≤ a) (_hn1 : 1 ≤ n) (_ha_le : a ≤ Nat.ceil ((n : ℝ) ^ σ))
      (G : Digraph (Fin n)) [DecidableRel G.Adj] (_hG_topo : IsTopoOrdered G)
      (S : Fin a → Fin n)
      (_hG_wb : baseG + n * n ≤ wb) (_hS_wb : baseS + a ≤ wb) (_hR_wb : baseR + a * n ≤ wb)
      (_hfit : Fits w (wordBound a n wb))
      {x : Data r},
      x.regs ⟨0, by omega⟩ = a →
      x.regs ⟨1, by omega⟩ = n →
      x.regs ⟨2, by omega⟩ = baseG →
      x.regs ⟨3, by omega⟩ = baseS →
      x.regs ⟨4, by omega⟩ = baseR →
      x.regs ⟨5, by omega⟩ = wb →
      BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG x.mem →
      (∀ i : Fin a, x.mem (baseS + i.val) = (S i).val) →
      ∃ y : Data r,
        ExecWithin w code x y (T n) ∧
        BoolMatAt (Matrix.of fun i v ↦ decide (Reachable G (S i) v)) baseR y.mem ∧
        ∀ addr, addr < wb → ¬ (baseR ≤ addr ∧ addr < baseR + a * n) → y.mem addr = x.mem addr

private def msrArgAdapter (r : ℕ) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let c4 : Fin (r + 64) := ⟨4, by omega⟩; let c5 : Fin (r + 64) := ⟨5, by omega⟩
  let r0 := mReg r 0; let r1 := mReg r 1; let r2 := mReg r 2
  let r3 := mReg r 3; let r4 := mReg r 4; let r5 := mReg r 5
  ram[ r0 ← c0; r1 ← c1; r2 ← c2; r3 ← c3; r4 ← c4; r5 ← c5 ]

/-- Inhabit `MSRSubroutine` using our compiled general-graph algorithm `msrCode mm`. -/
def msrSubroutineOfRectMatMul {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    MSRSubroutine σ (fun n ↦ msrTime T n n + 6) (r + 64) where
  hr := by omega
  code := .seq (msrArgAdapter r) (msrCode mm)
  randFree := by
    simp only [msrArgAdapter, Code.IsRandFree, true_and, and_true]
    exact isRandFree_msrCode mm
  widthBlind := by
    have h := not_readsWidth_msrCode mm
    simp [msrArgAdapter, Code.ReadsWidth, Op.ReadsWidth, h]
  scratch := msrScratch mm
  wordBound := msrWordBound mm
  spec := fun {a n baseG baseS baseR wb w} ha1 hn1 ha_le G _ _ S hG_wb hS_wb hR_wb hfit {x}
      h0 h1 h2 h3 h4 h5 hG hS ↦ by
    have han : a ≤ n := by
      have h1' : (n : ℝ) ^ σ ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hσ1
      rw [Real.rpow_one] at h1'
      exact le_trans ha_le (Nat.ceil_le.mpr h1')
    let c (j : Fin 6) : Fin (r + 64) := ⟨j.val, by omega⟩
    have hne : ∀ (j : Fin 6) (l : Fin 28), c j ≠ mReg r l := fun j l h ↦ by
      have := congrArg Fin.val h; simp only [c, mReg_val] at this; omega
    let s1 := x.set (mReg r 0) (x.regs (c 0))
    let s2 := s1.set (mReg r 1) (x.regs (c 1))
    let s3 := s2.set (mReg r 2) (x.regs (c 2))
    let s4 := s3.set (mReg r 3) (x.regs (c 3))
    let s5 := s4.set (mReg r 4) (x.regs (c 4))
    let s6 := s5.set (mReg r 5) (x.regs (c 5))
    have e1 : ExecWithin (B := .standard) w (.op (.copy (mReg r 0) (c 0))) x s1 1 := execCopy rfl
    have e2 : ExecWithin (B := .standard) w (.op (.copy (mReg r 1) (c 1))) s1 s2 1 :=
      execCopy (by simp [s1, hne 1 0])
    have e3 : ExecWithin (B := .standard) w (.op (.copy (mReg r 2) (c 2))) s2 s3 1 :=
      execCopy (by simp [s2, s1, hne 2 1, hne 2 0])
    have e4 : ExecWithin (B := .standard) w (.op (.copy (mReg r 3) (c 3))) s3 s4 1 :=
      execCopy (by simp [s3, s2, s1, hne 3 2, hne 3 1, hne 3 0])
    have e5 : ExecWithin (B := .standard) w (.op (.copy (mReg r 4) (c 4))) s4 s5 1 :=
      execCopy (by simp [s4, s3, s2, s1, hne 4 3, hne 4 2, hne 4 1, hne 4 0])
    have e6 : ExecWithin (B := .standard) w (.op (.copy (mReg r 5) (c 5))) s5 s6 1 :=
      execCopy (by simp [s5, s4, s3, s2, s1, hne 5 4, hne 5 3, hne 5 2, hne 5 1, hne 5 0])
    have hadapt : ExecWithin w (msrArgAdapter r) x s6 6 :=
      (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))).mono (by omega)
    obtain ⟨y, hy_ex, hy_R, _, hy_lo⟩ := msrCode_spec mm hσ0 hσ1 ha1 hn1 ha_le G S
      hG_wb hS_wb hR_wb hfit (x := s6)
      (by rw [show s6.regs (mReg r 0) = x.regs (c 0) by simp [s6, s5, s4, s3, s2, s1, mReg_eq_iff]]
          exact h0)
      (by rw [show s6.regs (mReg r 1) = x.regs (c 1) by simp [s6, s5, s4, s3, s2, mReg_eq_iff]]
          exact h1)
      (by rw [show s6.regs (mReg r 2) = x.regs (c 2) by simp [s6, s5, s4, s3, mReg_eq_iff]]
          exact h2)
      (by rw [show s6.regs (mReg r 3) = x.regs (c 3) by simp [s6, s5, s4, mReg_eq_iff]]
          exact h3)
      (by rw [show s6.regs (mReg r 4) = x.regs (c 4) by simp [s6, s5, mReg_eq_iff]]
          exact h4)
      (by rw [show s6.regs (mReg r 5) = x.regs (c 5) by simp [s6]]
          exact h5) hG hS
    have htm := msrTime_mono_a (T := T) (n := n) han
    exact ⟨y, (hadapt.seq hy_ex).mono (by omega), hy_R, hy_lo⟩

/-! ### Compiled three-layered BMM-to-MSR reduction (`main.tex:376`) -/

/-- Caller register `l` (`0 ≤ l < 18`) in the `Fin (r + 32)` frame of `threeLayeredBMMCode`,
disjoint from callee registers `0 .. r + 13`. -/
@[expose] def tReg (r : ℕ) (l : Fin 18) : Fin (r + 32) :=
  ⟨r + 14 + l.val, by omega⟩

theorem tReg_eq_iff {r : ℕ} {l₁ l₂ : Fin 18} : tReg r l₁ = tReg r l₂ ↔ l₁ = l₂ := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simp only [tReg] at this; omega
  · rintro rfl; rfl

/-- Embed callee registers `Fin m` (`m ≤ r + 14`) into `Fin (r + 32)`. -/
@[expose] def embedT (r m : ℕ) (hm : m ≤ r + 14) : Fin m → Fin (r + 32) :=
  fun j ↦ ⟨j.val, by omega⟩

theorem embedT_injective {r m : ℕ} (hm : m ≤ r + 14) : Function.Injective (embedT r m hm) := by
  intro i j h; ext; simpa [embedT] using congrArg Fin.val h

theorem embedT_ne_tReg {r m : ℕ} (hm : m ≤ r + 14) (j : Fin m) (l : Fin 18) :
    embedT r m hm j ≠ tReg r l := by
  intro h; have := congrArg Fin.val h; simp only [embedT, tReg] at this; omega

private def tightLayoutCode (r : ℕ) : Code .standard (r + 32) :=
  let rA := tReg r 0; let rN := tReg r 1; let rScr := tReg r 5
  let rN' := tReg r 6; let rBG := tReg r 7; let rBS := tReg r 8
  let rBR := tReg r 9; let rWB := tReg r 10; let rNN' := tReg r 11
  let rAN := tReg r 12; let r0 := tReg r 13; let rT := tReg r 14
  ram[
    r0 ← #0;
    rAN ← rA + rN;
    rN' ← rAN + rN;
    rBG ← rScr;
    rNN' ← rN' * rN';
    rBS ← rBG + rNN';
    rBR ← rBS + rA;
    rT ← rA * rN';
    rWB ← rBR + rT
  ]

private def tightPrepFill (r : ℕ) : Code .standard (r + 32) :=
  let c0 : Fin (r + 32) := ⟨0, by omega⟩; let c1 : Fin (r + 32) := ⟨1, by omega⟩
  let c2 : Fin (r + 32) := ⟨2, by omega⟩
  let rBG := tReg r 7; let rNN' := tReg r 11; let r0 := tReg r 13
  ram[ c0 ← rBG; c1 ← rNN'; c2 ← r0 ]

private def tightPrepLayerA (r : ℕ) : Code .standard (r + 32) :=
  let c0 : Fin (r + 32) := ⟨0, by omega⟩; let c1 : Fin (r + 32) := ⟨1, by omega⟩
  let c2 : Fin (r + 32) := ⟨2, by omega⟩; let c3 : Fin (r + 32) := ⟨3, by omega⟩
  let c4 : Fin (r + 32) := ⟨4, by omega⟩; let c5 : Fin (r + 32) := ⟨5, by omega⟩
  let c6 : Fin (r + 32) := ⟨6, by omega⟩
  let rA := tReg r 0; let rN := tReg r 1; let rBA := tReg r 2
  let rBG := tReg r 7; let rN' := tReg r 6; let r0 := tReg r 13
  ram[ c0 ← rA; c1 ← rN; c2 ← rBA; c3 ← rBG; c4 ← rN'; c5 ← r0; c6 ← rA ]

private def tightPrepLayerB (r : ℕ) : Code .standard (r + 32) :=
  let c0 : Fin (r + 32) := ⟨0, by omega⟩; let c1 : Fin (r + 32) := ⟨1, by omega⟩
  let c2 : Fin (r + 32) := ⟨2, by omega⟩; let c3 : Fin (r + 32) := ⟨3, by omega⟩
  let c4 : Fin (r + 32) := ⟨4, by omega⟩; let c5 : Fin (r + 32) := ⟨5, by omega⟩
  let c6 : Fin (r + 32) := ⟨6, by omega⟩
  let rA := tReg r 0; let rN := tReg r 1; let rBB := tReg r 3
  let rBG := tReg r 7; let rN' := tReg r 6; let rAN := tReg r 12
  ram[ c0 ← rN; c1 ← rN; c2 ← rBB; c3 ← rBG; c4 ← rN'; c5 ← rA; c6 ← rAN ]

private def tightPrepId (r : ℕ) : Code .standard (r + 32) :=
  let c0 : Fin (r + 32) := ⟨0, by omega⟩; let c1 : Fin (r + 32) := ⟨1, by omega⟩
  let rA := tReg r 0; let rBS := tReg r 8
  ram[ c0 ← rA; c1 ← rBS ]

private def tightPrepMSR (r : ℕ) : Code .standard (r + 32) :=
  let c0 : Fin (r + 32) := ⟨0, by omega⟩; let c1 : Fin (r + 32) := ⟨1, by omega⟩
  let c2 : Fin (r + 32) := ⟨2, by omega⟩; let c3 : Fin (r + 32) := ⟨3, by omega⟩
  let c4 : Fin (r + 32) := ⟨4, by omega⟩; let c5 : Fin (r + 32) := ⟨5, by omega⟩
  let rA := tReg r 0; let rN' := tReg r 6; let rBG := tReg r 7
  let rBS := tReg r 8; let rBR := tReg r 9; let rWB := tReg r 10
  ram[ c0 ← rA; c1 ← rN'; c2 ← rBG; c3 ← rBS; c4 ← rBR; c5 ← rWB ]

private def tightPrepExtract (r : ℕ) : Code .standard (r + 32) :=
  let c0 : Fin (r + 32) := ⟨0, by omega⟩; let c1 : Fin (r + 32) := ⟨1, by omega⟩
  let c2 : Fin (r + 32) := ⟨2, by omega⟩; let c3 : Fin (r + 32) := ⟨3, by omega⟩
  let c4 : Fin (r + 32) := ⟨4, by omega⟩; let c5 : Fin (r + 32) := ⟨5, by omega⟩
  let rA := tReg r 0; let rN := tReg r 1; let rBR := tReg r 9
  let rN' := tReg r 6; let rAN := tReg r 12; let rBC := tReg r 4
  ram[ c0 ← rA; c1 ← rN; c2 ← rBR; c3 ← rN'; c4 ← rAN; c5 ← rBC ]

private def threeLayeredBuildCode (r : ℕ) : Code .standard (r + 32) :=
  let fb := Code.rename (embedT r 8 (by omega)) fillBlockCode
  let cs := Code.rename (embedT r 14 (by omega)) copySubMatCode
  .seq (tightLayoutCode r)
    (.seq (tightPrepFill r)
      (.seq fb
        (.seq (tightPrepLayerA r)
          (.seq cs
            (.seq (tightPrepLayerB r) cs)))))

private def threeLayeredRunCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (msr : MSRSubroutine σ T r) :
    Code .standard (r + 32) :=
  let wi := Code.rename (embedT r 6 (by omega)) writeIdCode
  let mc := Code.rename (embedT r r (by omega)) msr.code
  let ex := Code.rename (embedT r 13 (by omega)) extractSubMatCode
  .seq (tightPrepId r)
    (.seq wi
      (.seq (tightPrepMSR r)
        (.seq mc
          (.seq (tightPrepExtract r) ex))))

/-- Compiled Word-RAM reduction from `a × n` by `n × n` Boolean matrix multiplication to any
multi-source reachability subroutine `msr` via `threeLayeredDigraphFin A B` (`main.tex:376`). -/
def threeLayeredBMMCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (msr : MSRSubroutine σ T r) :
    Code .standard (r + 32) :=
  .seq (threeLayeredBuildCode r) (threeLayeredRunCode msr)

/-- `threeLayeredBMMCode msr` is deterministic (`IsRandFree`). -/
theorem isRandFree_threeLayeredBMMCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (msr : MSRSubroutine σ T r) :
    (threeLayeredBMMCode msr).IsRandFree := by
  have h1 := isRandFree_rename (embedT r 8 (by omega)) isRandFree_fillBlockCode
  have h2 := isRandFree_rename (embedT r 14 (by omega)) isRandFree_copySubMatCode
  have h3 := isRandFree_rename (embedT r 6 (by omega)) isRandFree_writeIdCode
  have h4 := isRandFree_rename (embedT r r (by omega)) msr.randFree
  have h5 := isRandFree_rename (embedT r 13 (by omega)) isRandFree_extractSubMatCode
  simp only [threeLayeredBMMCode, threeLayeredBuildCode, threeLayeredRunCode, tightLayoutCode,
    tightPrepFill, tightPrepLayerA, tightPrepLayerB, tightPrepId, tightPrepMSR, tightPrepExtract,
    Code.IsRandFree, h1, h2, h3, h4, h5, and_self]

/-- `threeLayeredBMMCode msr` is width-blind (`¬ ReadsWidth`). -/
theorem not_readsWidth_threeLayeredBMMCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (msr : MSRSubroutine σ T r) : ¬ (threeLayeredBMMCode msr).ReadsWidth := by
  have h1 := not_readsWidth_rename (embedT r 8 (by omega)) not_readsWidth_fillBlockCode
  have h2 := not_readsWidth_rename (embedT r 14 (by omega)) not_readsWidth_copySubMatCode
  have h3 := not_readsWidth_rename (embedT r 6 (by omega)) not_readsWidth_writeIdCode
  have h4 := not_readsWidth_rename (embedT r r (by omega)) msr.widthBlind
  have h5 := not_readsWidth_rename (embedT r 13 (by omega)) not_readsWidth_extractSubMatCode
  simp [threeLayeredBMMCode, threeLayeredBuildCode, threeLayeredRunCode, tightLayoutCode,
    tightPrepFill, tightPrepLayerA, tightPrepLayerB, tightPrepId, tightPrepMSR, tightPrepExtract,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, h1, h2, h3, h4, h5]

private theorem threeLayered_mem_spec {a n baseA baseB bG : ℕ}
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (hA_s : baseA + a * n ≤ bG) (hB_s : baseB + n * n ≤ bG)
    {m0 m1 m2 m3 : ℕ → ℕ}
    (hA : BoolMatAt A baseA m0) (hB : BoolMatAt B baseB m0)
    (hm1_z : ∀ j < (a + n + n) * (a + n + n), m1 (bG + j) = 0)
    (hm1_out : ∀ addr, ¬ (bG ≤ addr ∧ addr < bG + (a + n + n) * (a + n + n)) → m1 addr = m0 addr)
    (hm2_A : ∀ (i : Fin a) (k : Fin n),
      m2 (bG + (0 + i.val) * (a + n + n) + (a + k.val)) = m1 (baseA + i.val * n + k.val))
    (hm2_out : ∀ addr, (∀ (i : Fin a) (k : Fin n),
      addr ≠ bG + (0 + i.val) * (a + n + n) + (a + k.val)) → m2 addr = m1 addr)
    (hm3_B : ∀ (k j : Fin n),
      m3 (bG + (a + k.val) * (a + n + n) + (a + n + j.val)) = m2 (baseB + k.val * n + j.val))
    (hm3_out : ∀ addr, (∀ (k j : Fin n),
      addr ≠ bG + (a + k.val) * (a + n + n) + (a + n + j.val)) → m3 addr = m2 addr) :
    BoolMatAt (Matrix.of fun u v ↦ decide ((threeLayeredDigraphFin A B).Adj u v)) bG m3 := by
  let N' := a + n + n
  intro u v
  simp only [threeLayeredDigraphFin_adj_iff]
  by_cases hA_hit : u.val < a ∧ (a ≤ v.val ∧ v.val < a + n)
  · let i : Fin a := ⟨u.val, hA_hit.1⟩
    let k : Fin n := ⟨v.val - a, by omega⟩
    have hv_eq : a + k.val = v.val := by dsimp only [k]; omega
    have hnotB : ∀ k' j' : Fin n, bG + u.val * N' + v.val ≠
        bG + (a + k'.val) * N' + (a + n + j'.val) := fun k' j' ↦ by
      have h1 := Nat.mul_le_mul_right N' (by omega : u.val + 1 ≤ a + k'.val)
      have h2 : u.val * N' + N' = (u.val + 1) * N' := by ring
      have := v.isLt; omega
    rw [hm3_out _ hnotB]
    have hadr : bG + u.val * N' + v.val = bG + (0 + i.val) * N' + (a + k.val) := by
      dsimp only [i]; rw [Nat.zero_add, hv_eq]
    rw [hadr, hm2_A i k]
    have hinA := fin_addr_lt i k
    rw [hm1_out _ (by omega), hA i k]
    have hiff : ((∃ (hu : u.val < a) (hv : a ≤ v.val ∧ v.val < a + n),
        A ⟨u.val, hu⟩ ⟨v.val - a, by omega⟩ = true) ∨
        (∃ (hu : a ≤ u.val ∧ u.val < a + n) (hv : a + n ≤ v.val),
        B ⟨u.val - a, by omega⟩ ⟨v.val - (a + n), by omega⟩ = true)) ↔ A i k = true := by
      constructor
      · rintro (⟨_, _, h⟩ | ⟨hu, _, _⟩)
        · exact h
        · omega
      · intro h; exact Or.inl ⟨hA_hit.1, hA_hit.2, h⟩
    by_cases hAt : A i k = true
    · simp [hAt, hiff.mpr hAt]
    · have hAf : A i k = false := Bool.eq_false_iff.mpr hAt
      have hnot : ¬ ((∃ (hu : u.val < a) (hv : a ≤ v.val ∧ v.val < a + n),
          A ⟨u.val, hu⟩ ⟨v.val - a, by omega⟩ = true) ∨
          (∃ (hu : a ≤ u.val ∧ u.val < a + n) (hv : a + n ≤ v.val),
          B ⟨u.val - a, by omega⟩ ⟨v.val - (a + n), by omega⟩ = true)) :=
        fun h ↦ hAt (hiff.mp h)
      simp [hAf, hnot]
  · by_cases hB_hit : (a ≤ u.val ∧ u.val < a + n) ∧ a + n ≤ v.val
    · let k : Fin n := ⟨u.val - a, by omega⟩
      let j : Fin n := ⟨v.val - (a + n), by omega⟩
      have hu_eq : a + k.val = u.val := by dsimp only [k]; omega
      have hv_eq : a + n + j.val = v.val := by dsimp only [j]; omega
      have hadr : bG + u.val * N' + v.val = bG + (a + k.val) * N' + (a + n + j.val) := by
        rw [hu_eq, hv_eq]
      rw [hadr, hm3_B k j]
      have hinB := fin_addr_lt k j
      rw [hm2_out _ (fun i' k' ↦ by omega), hm1_out _ (by omega), hB k j]
      have hiff : ((∃ (hu : u.val < a) (hv : a ≤ v.val ∧ v.val < a + n),
          A ⟨u.val, hu⟩ ⟨v.val - a, by omega⟩ = true) ∨
          (∃ (hu : a ≤ u.val ∧ u.val < a + n) (hv : a + n ≤ v.val),
          B ⟨u.val - a, by omega⟩ ⟨v.val - (a + n), by omega⟩ = true)) ↔ B k j = true := by
        constructor
        · rintro (⟨hu, _, _⟩ | ⟨_, _, h⟩)
          · omega
          · exact h
        · intro h; exact Or.inr ⟨hB_hit.1, hB_hit.2, h⟩
      by_cases hBt : B k j = true
      · simp [hBt, hiff.mpr hBt]
      · have hBf : B k j = false := Bool.eq_false_iff.mpr hBt
        have hnot : ¬ ((∃ (hu : u.val < a) (hv : a ≤ v.val ∧ v.val < a + n),
            A ⟨u.val, hu⟩ ⟨v.val - a, by omega⟩ = true) ∨
            (∃ (hu : a ≤ u.val ∧ u.val < a + n) (hv : a + n ≤ v.val),
            B ⟨u.val - a, by omega⟩ ⟨v.val - (a + n), by omega⟩ = true)) :=
          fun h ↦ hBt (hiff.mp h)
        simp [hBf, hnot]
    · have hnotB : ∀ k' j' : Fin n, bG + u.val * N' + v.val ≠
          bG + (a + k'.val) * N' + (a + n + j'.val) := fun k' j' hEq ↦ by
        by_cases hu : u.val = a + k'.val
        · have hv : v.val = a + n + j'.val := by rw [hu] at hEq; omega
          have := k'.isLt; exact hB_hit ⟨⟨by omega, by omega⟩, by omega⟩
        · rcases lt_or_gt_of_ne hu with hlt | hgt
          · have h1 := Nat.mul_le_mul_right N' (by omega : u.val + 1 ≤ a + k'.val)
            have h2 : u.val * N' + N' = (u.val + 1) * N' := by ring
            have := v.isLt; omega
          · have h1 := Nat.mul_le_mul_right N' (by omega : a + k'.val + 1 ≤ u.val)
            have h2 : (a + k'.val) * N' + N' = (a + k'.val + 1) * N' := by ring
            have := j'.isLt; omega
      have hnotA : ∀ (i' : Fin a) (k' : Fin n), bG + u.val * N' + v.val ≠
          bG + (0 + i'.val) * N' + (a + k'.val) := fun i' k' hEq ↦ by
        rw [Nat.zero_add] at hEq
        by_cases hu : u.val = i'.val
        · have hv : v.val = a + k'.val := by rw [hu] at hEq; omega
          have := i'.isLt; have := k'.isLt; exact hA_hit ⟨by omega, by omega, by omega⟩
        · rcases lt_or_gt_of_ne hu with hlt | hgt
          · have h1 := Nat.mul_le_mul_right N' (by omega : u.val + 1 ≤ i'.val)
            have h2 : u.val * N' + N' = (u.val + 1) * N' := by ring
            have := v.isLt; omega
          · have h1 := Nat.mul_le_mul_right N' (by omega : i'.val + 1 ≤ u.val)
            have h2 : i'.val * N' + N' = (i'.val + 1) * N' := by ring
            have := k'.isLt; omega
      rw [hm3_out _ hnotB, hm2_out _ hnotA, Nat.add_assoc,
        hm1_z (u.val * N' + v.val) (fin_addr_lt u v)]
      have hnone : ¬ ((∃ (hu : u.val < a) (hv : a ≤ v.val ∧ v.val < a + n),
          A ⟨u.val, hu⟩ ⟨v.val - a, by omega⟩ = true) ∨
          (∃ (hu : a ≤ u.val ∧ u.val < a + n) (hv : a + n ≤ v.val),
          B ⟨u.val - a, by omega⟩ ⟨v.val - (a + n), by omega⟩ = true)) := by
        rintro (⟨hu, hv, _⟩ | ⟨hu, hv, _⟩)
        · exact hA_hit ⟨hu, hv⟩
        · exact hB_hit ⟨hu, hv⟩
      simp [hnone]

private theorem threeLayeredBuild_spec {r a n baseA baseB baseC baseScr w : ℕ}
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (hA_s : baseA + a * n ≤ baseScr) (hB_s : baseB + n * n ≤ baseScr)
    (hfit_local : Fits w (baseScr + (a + 2 * n) * (a + 2 * n) + a + a * (a + 2 * n) +
      4 * (a + 2 * n) + 16))
    {x : Data (r + 32)}
    (h0 : x.regs (tReg r 0) = a) (h1 : x.regs (tReg r 1) = n)
    (h2 : x.regs (tReg r 2) = baseA) (h3 : x.regs (tReg r 3) = baseB)
    (h4 : x.regs (tReg r 4) = baseC) (h5 : x.regs (tReg r 5) = baseScr)
    (hA : BoolMatAt A baseA x.mem) (hB : BoolMatAt B baseB x.mem) :
    let N' := a + n + n
    let bG := baseScr
    let bS := bG + N' * N'
    let bR := bS + a
    let wb := bR + a * N'
    ∃ s3 : Data (r + 32),
      ExecWithin w (threeLayeredBuildCode r) x s3
        (9 + 3 + (N' * N' * 5 + 4) + 7 + (a * (n * 7 + 12) + 4) + 7 + (n * (n * 7 + 12) + 4)) ∧
      (s3.regs (tReg r 0) = a ∧ s3.regs (tReg r 1) = n ∧ s3.regs (tReg r 4) = baseC ∧
        s3.regs (tReg r 6) = N' ∧ s3.regs (tReg r 7) = bG ∧ s3.regs (tReg r 8) = bS ∧
        s3.regs (tReg r 9) = bR ∧ s3.regs (tReg r 10) = wb ∧ s3.regs (tReg r 12) = a + n) ∧
      BoolMatAt (Matrix.of fun u v ↦ decide ((threeLayeredDigraphFin A B).Adj u v)) bG s3.mem ∧
      (∀ addr < baseScr, s3.mem addr = x.mem addr) := by
  intro N' bG bS bR wb
  have hN'_eq : N' = a + 2 * n := by dsimp only [N']; omega
  have hbG_eq : bG = baseScr := rfl
  have hbS_eq : bS = bG + N' * N' := rfl
  have hbR_eq : bR = bS + a := rfl
  have hwb_eq : wb = bR + a * N' := rfl
  have hfit_L : Fits w (wb + 4 * N' + 16) := by
    simpa [wb, bR, bS, bG, hN'_eq] using hfit_local
  let c (j : Fin 7) : Fin (r + 32) := ⟨j.val, by omega⟩
  have hne_ct : ∀ (j : Fin 7) (l : Fin 18), c j ≠ tReg r l :=
    fun j l h ↦ by have := congrArg Fin.val h; simp only [c, tReg] at this; omega
  have hne_c : ∀ {j₁ j₂ : Fin 7}, j₁ ≠ j₂ → c j₁ ≠ c j₂ :=
    fun hne h ↦ hne (Fin.ext (by simpa [c] using congrArg Fin.val h))
  -- 1. Layout registers (9 instructions)
  let u1 := x.set (tReg r 13) 0
  let u2 := u1.set (tReg r 12) (a + n)
  let u3 := u2.set (tReg r 6) N'
  let u4 := u3.set (tReg r 7) bG
  let u5 := u4.set (tReg r 11) (N' * N')
  let u6 := u5.set (tReg r 8) bS
  let u7 := u6.set (tReg r 9) bR
  let u8 := u7.set (tReg r 14) (a * N')
  let u9 := u8.set (tReg r 10) wb
  have eu1 : ExecWithin (B := .standard) w (.op (.const (tReg r 13) 0)) x u1 1 :=
    execConst (hfit_L.of_le (Nat.zero_le _))
  have eu2 : ExecWithin (B := .standard) w
      (.op (.bin .add (tReg r 12) (tReg r 0) (tReg r 1))) u1 u2 1 :=
    execBin (by simp [BinOp.eval, u1, tReg_eq_iff, h0, h1]) (hfit_L.of_le (by omega))
  have eu3 : ExecWithin (B := .standard) w
      (.op (.bin .add (tReg r 6) (tReg r 12) (tReg r 1))) u2 u3 1 :=
    execBin (by simp [BinOp.eval, u2, u1, tReg_eq_iff, h1, N']) (hfit_L.of_le (by omega))
  have eu4 : ExecWithin (B := .standard) w (.op (.copy (tReg r 7) (tReg r 5))) u3 u4 1 :=
    execCopy (by simp [u3, u2, u1, tReg_eq_iff, h5, bG])
  have eu5 : ExecWithin (B := .standard) w
      (.op (.bin .mul (tReg r 11) (tReg r 6) (tReg r 6))) u4 u5 1 :=
    execBin (by simp [BinOp.eval, u4, u3, tReg_eq_iff]) (hfit_L.of_le (by omega))
  have eu6 : ExecWithin (B := .standard) w
      (.op (.bin .add (tReg r 8) (tReg r 7) (tReg r 11))) u5 u6 1 :=
    execBin (by simp [BinOp.eval, u5, u4, tReg_eq_iff, bS]) (hfit_L.of_le (by omega))
  have eu7 : ExecWithin (B := .standard) w
      (.op (.bin .add (tReg r 9) (tReg r 8) (tReg r 0))) u6 u7 1 :=
    execBin (by simp [BinOp.eval, u6, u5, u4, u3, u2, u1, tReg_eq_iff, h0, bR])
      (hfit_L.of_le (by omega))
  have eu8 : ExecWithin (B := .standard) w
      (.op (.bin .mul (tReg r 14) (tReg r 0) (tReg r 6))) u7 u8 1 :=
    execBin (by simp [BinOp.eval, u7, u6, u5, u4, u3, u2, u1, tReg_eq_iff, h0])
      (hfit_L.of_le (by omega))
  have eu9 : ExecWithin (B := .standard) w
      (.op (.bin .add (tReg r 10) (tReg r 9) (tReg r 14))) u8 u9 1 :=
    execBin (by simp [BinOp.eval, u8, u7, tReg_eq_iff, wb]) (hfit_L.of_le (by omega))
  have hlay : ExecWithin w (tightLayoutCode r) x u9 9 :=
    (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq (eu8.seq eu9)))))))).mono
      (by omega)
  have hu9_r : u9.regs (tReg r 0) = a ∧ u9.regs (tReg r 1) = n ∧ u9.regs (tReg r 2) = baseA ∧
      u9.regs (tReg r 3) = baseB ∧ u9.regs (tReg r 4) = baseC ∧ u9.regs (tReg r 6) = N' ∧
      u9.regs (tReg r 7) = bG ∧ u9.regs (tReg r 8) = bS ∧ u9.regs (tReg r 9) = bR ∧
      u9.regs (tReg r 10) = wb ∧ u9.regs (tReg r 11) = N' * N' ∧
      u9.regs (tReg r 12) = a + n ∧ u9.regs (tReg r 13) = 0 :=
    ⟨by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, tReg_eq_iff, h0],
     by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, tReg_eq_iff, h1],
     by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, tReg_eq_iff, h2],
     by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, tReg_eq_iff, h3],
     by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, tReg_eq_iff, h4],
     by simp [u9, u8, u7, u6, u5, u4, u3, tReg_eq_iff],
     by simp [u9, u8, u7, u6, u5, u4, tReg_eq_iff],
     by simp [u9, u8, u7, u6, tReg_eq_iff],
     by simp [u9, u8, u7, tReg_eq_iff],
     by simp [u9],
     by simp [u9, u8, u7, u6, u5, tReg_eq_iff],
     by simp [u9, u8, u7, u6, u5, u4, u3, u2, tReg_eq_iff],
     by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, tReg_eq_iff]⟩
  -- 2. Zero bG (N' * N' words) via fillBlockCode
  let f1 := u9.set (c 0) bG; let f2 := f1.set (c 1) (N' * N'); let f3 := f2.set (c 2) 0
  have ef1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (tReg r 7))) u9 f1 1 :=
    execCopy hu9_r.2.2.2.2.2.2.1
  have ef2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (tReg r 11))) f1 f2 1 :=
    execCopy (by simp [f1, (hne_ct 0 11).symm, hu9_r.2.2.2.2.2.2.2.2.2.2.1])
  have ef3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (tReg r 13))) f2 f3 1 :=
    execCopy (by simp [f2, f1, (hne_ct 1 13).symm, (hne_ct 0 13).symm,
      hu9_r.2.2.2.2.2.2.2.2.2.2.2.2])
  obtain ⟨y1, hy1_ex, hy1_z, hy1_out⟩ := fillBlockCode_spec (dst := bG) (len := N' * N') (val := 0)
    (hfit_L.of_le (by omega)) (x := f3.comap (embedT r 8 (by omega)))
    (by change f3.regs (c 0) = bG; simp [f3, f2, f1, hne_c])
    (by change f3.regs (c 1) = N' * N'; simp [f3, f2, hne_c])
    (by change f3.regs (c 2) = 0; simp [f3])
  obtain ⟨s1, hs1_ex, ⟨hs1_z, hs1_out⟩, hs1_pres⟩ := ExecWithin.rename_post
    (embedT_injective (r := r) (m := 8) (by omega))
    (Q := fun st ↦ (∀ j < N' * N', st.mem (bG + j) = 0) ∧
      ∀ addr, ¬ (bG ≤ addr ∧ addr < bG + N' * N') → st.mem addr = f3.mem addr)
    ⟨y1, hy1_ex, hy1_z, hy1_out⟩
  dsimp only [Data.comap] at hs1_z hs1_out
  have hs1_t : ∀ l : Fin 18, s1.regs (tReg r l) = u9.regs (tReg r l) := fun l ↦ by
    rw [hs1_pres (tReg r l) (fun j ↦ embedT_ne_tReg (by omega) j l)]
    simp [f3, f2, f1, (hne_ct 2 l).symm, (hne_ct 1 l).symm, (hne_ct 0 l).symm]
  -- 3. Copy Layer A into [0, a) × [a, a + n) of bG
  let pA1 := s1.set (c 0) a; let pA2 := pA1.set (c 1) n; let pA3 := pA2.set (c 2) baseA
  let pA4 := pA3.set (c 3) bG; let pA5 := pA4.set (c 4) N'; let pA6 := pA5.set (c 5) 0
  let pA7 := pA6.set (c 6) a
  have epA1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (tReg r 0))) s1 pA1 1 :=
    execCopy ((hs1_t 0).trans hu9_r.1)
  have epA2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (tReg r 1))) pA1 pA2 1 :=
    execCopy (by simp [pA1, (hne_ct 0 1).symm, hs1_t 1, hu9_r.2.1])
  have epA3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (tReg r 2))) pA2 pA3 1 :=
    execCopy (by simp [pA2, pA1, (hne_ct 1 2).symm, (hne_ct 0 2).symm, hs1_t 2, hu9_r.2.2.1])
  have epA4 : ExecWithin (B := .standard) w (.op (.copy (c 3) (tReg r 7))) pA3 pA4 1 :=
    execCopy (by simp [pA3, pA2, pA1, (hne_ct 2 7).symm, (hne_ct 1 7).symm,
      (hne_ct 0 7).symm, hs1_t 7, hu9_r.2.2.2.2.2.2.1])
  have epA5 : ExecWithin (B := .standard) w (.op (.copy (c 4) (tReg r 6))) pA4 pA5 1 :=
    execCopy (by simp [pA4, pA3, pA2, pA1, (hne_ct 3 6).symm, (hne_ct 2 6).symm,
      (hne_ct 1 6).symm, (hne_ct 0 6).symm, hs1_t 6, hu9_r.2.2.2.2.2.1])
  have epA6 : ExecWithin (B := .standard) w (.op (.copy (c 5) (tReg r 13))) pA5 pA6 1 :=
    execCopy (by simp [pA5, pA4, pA3, pA2, pA1, (hne_ct 4 13).symm,
      (hne_ct 3 13).symm, (hne_ct 2 13).symm, (hne_ct 1 13).symm, (hne_ct 0 13).symm, hs1_t 13,
      hu9_r.2.2.2.2.2.2.2.2.2.2.2.2])
  have epA7 : ExecWithin (B := .standard) w (.op (.copy (c 6) (tReg r 0))) pA6 pA7 1 :=
    execCopy (by simp [pA6, pA5, pA4, pA3, pA2, pA1, (hne_ct 5 0).symm,
      (hne_ct 4 0).symm, (hne_ct 3 0).symm, (hne_ct 2 0).symm, (hne_ct 1 0).symm, (hne_ct 0 0).symm,
      hs1_t 0, hu9_r.1])
  have hpA_ex : ExecWithin w (tightPrepLayerA r) s1 pA7 7 :=
    (epA1.seq (epA2.seq (epA3.seq (epA4.seq (epA5.seq (epA6.seq epA7)))))).mono (by omega)
  obtain ⟨y2, hy2_ex, hy2_A, hy2_out⟩ := copySubMatCode_spec (rows := a) (cols := n)
    (dstRows := N') (dstCols := N') (rowOff := 0) (colOff := a) (srcBase := baseA) (dstBase := bG)
    (by omega) (by omega) (Or.inr (by omega)) (hfit_L.of_le (by omega))
    (x := pA7.comap (embedT r 14 (by omega)))
    (by change pA7.regs (c 0) = a; simp [pA7, pA6, pA5, pA4, pA3, pA2, pA1, hne_c])
    (by change pA7.regs (c 1) = n; simp [pA7, pA6, pA5, pA4, pA3, pA2, hne_c])
    (by change pA7.regs (c 2) = baseA; simp [pA7, pA6, pA5, pA4, pA3, hne_c])
    (by change pA7.regs (c 3) = bG; simp [pA7, pA6, pA5, pA4, hne_c])
    (by change pA7.regs (c 4) = N'; simp [pA7, pA6, pA5, hne_c])
    (by change pA7.regs (c 5) = 0; simp [pA7, pA6, hne_c])
    (by change pA7.regs (c 6) = a; simp [pA7])
  obtain ⟨s2, hs2_ex, ⟨hs2_A, hs2_out⟩, hs2_pres⟩ := ExecWithin.rename_post
    (embedT_injective (r := r) (m := 14) (by omega))
    (Q := fun st ↦
      (∀ (i : Fin a) (k : Fin n),
        st.mem (bG + (0 + i.val) * N' + (a + k.val)) = pA7.mem (baseA + i.val * n + k.val)) ∧
      (∀ addr, (∀ (i : Fin a) (k : Fin n),
        addr ≠ bG + (0 + i.val) * N' + (a + k.val)) → st.mem addr = pA7.mem addr))
    ⟨y2, hy2_ex, hy2_A, hy2_out⟩
  dsimp only [Data.comap] at hs2_A hs2_out
  have hs2_t : ∀ l : Fin 18, s2.regs (tReg r l) = u9.regs (tReg r l) := fun l ↦ by
    rw [hs2_pres (tReg r l) (fun j ↦ embedT_ne_tReg (by omega) j l)]
    simp [pA7, pA6, pA5, pA4, pA3, pA2, pA1, (hne_ct 6 l).symm,
      (hne_ct 5 l).symm, (hne_ct 4 l).symm, (hne_ct 3 l).symm, (hne_ct 2 l).symm,
      (hne_ct 1 l).symm, (hne_ct 0 l).symm, hs1_t l]
  -- 4. Copy Layer B into [a, a + n) × [a + n, a + 2n) of bG
  let pB1 := s2.set (c 0) n; let pB2 := pB1.set (c 1) n; let pB3 := pB2.set (c 2) baseB
  let pB4 := pB3.set (c 3) bG; let pB5 := pB4.set (c 4) N'; let pB6 := pB5.set (c 5) a
  let pB7 := pB6.set (c 6) (a + n)
  have epB1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (tReg r 1))) s2 pB1 1 :=
    execCopy ((hs2_t 1).trans hu9_r.2.1)
  have epB2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (tReg r 1))) pB1 pB2 1 :=
    execCopy (by simp [pB1, (hne_ct 0 1).symm, hs2_t 1, hu9_r.2.1])
  have epB3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (tReg r 3))) pB2 pB3 1 :=
    execCopy (by simp [pB2, pB1, (hne_ct 1 3).symm, (hne_ct 0 3).symm, hs2_t 3,
      hu9_r.2.2.2.1])
  have epB4 : ExecWithin (B := .standard) w (.op (.copy (c 3) (tReg r 7))) pB3 pB4 1 :=
    execCopy (by simp [pB3, pB2, pB1, (hne_ct 2 7).symm, (hne_ct 1 7).symm,
      (hne_ct 0 7).symm, hs2_t 7, hu9_r.2.2.2.2.2.2.1])
  have epB5 : ExecWithin (B := .standard) w (.op (.copy (c 4) (tReg r 6))) pB4 pB5 1 :=
    execCopy (by simp [pB4, pB3, pB2, pB1, (hne_ct 3 6).symm, (hne_ct 2 6).symm,
      (hne_ct 1 6).symm, (hne_ct 0 6).symm, hs2_t 6, hu9_r.2.2.2.2.2.1])
  have epB6 : ExecWithin (B := .standard) w (.op (.copy (c 5) (tReg r 0))) pB5 pB6 1 :=
    execCopy (by simp [pB5, pB4, pB3, pB2, pB1, (hne_ct 4 0).symm,
      (hne_ct 3 0).symm, (hne_ct 2 0).symm, (hne_ct 1 0).symm, (hne_ct 0 0).symm, hs2_t 0, hu9_r.1])
  have epB7 : ExecWithin (B := .standard) w (.op (.copy (c 6) (tReg r 12))) pB6 pB7 1 :=
    execCopy (by simp [pB6, pB5, pB4, pB3, pB2, pB1, (hne_ct 5 12).symm,
      (hne_ct 4 12).symm, (hne_ct 3 12).symm, (hne_ct 2 12).symm, (hne_ct 1 12).symm,
      (hne_ct 0 12).symm, hs2_t 12, hu9_r.2.2.2.2.2.2.2.2.2.2.2.1])
  have hpB_ex : ExecWithin w (tightPrepLayerB r) s2 pB7 7 :=
    (epB1.seq (epB2.seq (epB3.seq (epB4.seq (epB5.seq (epB6.seq epB7)))))).mono (by omega)
  obtain ⟨y3, hy3_ex, hy3_B, hy3_out⟩ := copySubMatCode_spec (rows := n) (cols := n)
    (dstRows := N') (dstCols := N') (rowOff := a) (colOff := a + n)
    (srcBase := baseB) (dstBase := bG) (by omega) (by omega) (Or.inr (by omega))
    (hfit_L.of_le (by omega)) (x := pB7.comap (embedT r 14 (by omega)))
    (by change pB7.regs (c 0) = n; simp [pB7, pB6, pB5, pB4, pB3, pB2, pB1, hne_c])
    (by change pB7.regs (c 1) = n; simp [pB7, pB6, pB5, pB4, pB3, pB2, hne_c])
    (by change pB7.regs (c 2) = baseB; simp [pB7, pB6, pB5, pB4, pB3, hne_c])
    (by change pB7.regs (c 3) = bG; simp [pB7, pB6, pB5, pB4, hne_c])
    (by change pB7.regs (c 4) = N'; simp [pB7, pB6, pB5, hne_c])
    (by change pB7.regs (c 5) = a; simp [pB7, pB6, hne_c])
    (by change pB7.regs (c 6) = a + n; simp [pB7])
  obtain ⟨s3, hs3_ex, ⟨hs3_B, hs3_out⟩, hs3_pres⟩ := ExecWithin.rename_post
    (embedT_injective (r := r) (m := 14) (by omega))
    (Q := fun st ↦
      (∀ (k j : Fin n),
        st.mem (bG + (a + k.val) * N' + (a + n + j.val)) = pB7.mem (baseB + k.val * n + j.val)) ∧
      (∀ addr, (∀ (k j : Fin n),
        addr ≠ bG + (a + k.val) * N' + (a + n + j.val)) → st.mem addr = pB7.mem addr))
    ⟨y3, hy3_ex, hy3_B, hy3_out⟩
  dsimp only [Data.comap] at hs3_B hs3_out
  have hs3_t : ∀ l : Fin 18, s3.regs (tReg r l) = u9.regs (tReg r l) := fun l ↦ by
    rw [hs3_pres (tReg r l) (fun j ↦ embedT_ne_tReg (by omega) j l)]
    simp [pB7, pB6, pB5, pB4, pB3, pB2, pB1, (hne_ct 6 l).symm,
      (hne_ct 5 l).symm, (hne_ct 4 l).symm, (hne_ct 3 l).symm, (hne_ct 2 l).symm,
      (hne_ct 1 l).symm, (hne_ct 0 l).symm, hs2_t l]
  have hs3_lo : ∀ addr < baseScr, s3.mem addr = x.mem addr := fun addr hlt ↦ by
    rw [hs3_out addr (fun k j ↦ by omega)]
    change s2.mem addr = x.mem addr
    rw [hs2_out addr (fun i k ↦ by omega)]
    change s1.mem addr = x.mem addr
    rw [hs1_out addr (by omega)]
    rfl
  -- Verify s3.mem at bG matches threeLayeredDigraphFin A B
  have hs3_G : BoolMatAt (Matrix.of fun u v ↦ decide ((threeLayeredDigraphFin A B).Adj u v))
      bG s3.mem :=
    threeLayered_mem_spec A B hA_s hB_s hA hB hs1_z hs1_out hs2_A hs2_out hs3_B hs3_out
  have hbuild := hlay.seq ((ef1.seq (ef2.seq ef3)).seq (hs1_ex.seq
    (hpA_ex.seq (hs2_ex.seq (hpB_ex.seq hs3_ex)))))
  exact ⟨s3, hbuild.mono (by omega),
    ⟨(hs3_t 0).trans hu9_r.1, (hs3_t 1).trans hu9_r.2.1,
     (hs3_t 4).trans hu9_r.2.2.2.2.1, (hs3_t 6).trans hu9_r.2.2.2.2.2.1,
     (hs3_t 7).trans hu9_r.2.2.2.2.2.2.1, (hs3_t 8).trans hu9_r.2.2.2.2.2.2.2.1,
     (hs3_t 9).trans hu9_r.2.2.2.2.2.2.2.2.1, (hs3_t 10).trans hu9_r.2.2.2.2.2.2.2.2.2.1,
     (hs3_t 12).trans hu9_r.2.2.2.2.2.2.2.2.2.2.2.1⟩, hs3_G, hs3_lo⟩

/-- **Tightness of Theorem 1.1 (`main.tex:376`)**: Any deterministic, width-blind Word-RAM
multi-source reachability subroutine `msr` running in time `T(N)` on `N`-vertex DAGs with
`≤ ⌈N^σ⌉` sources yields a deterministic, width-blind Word-RAM subroutine computing the `a × n`
by `n × n` Boolean matrix product (`1 ≤ a ≤ ⌈n^σ⌉`) in `T(a + 2 * n) + 110 * n^2 + 80` Word-RAM
instructions. -/
theorem thm_multi_source_tightness {σ : ℝ} {T : ℕ → ℕ} {r a n baseA baseB baseC baseScr w : ℕ}
    (msr : MSRSubroutine σ T r) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ha1 : 1 ≤ a) (hn1 : 1 ≤ n) (ha_le : a ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (hA_s : baseA + a * n ≤ baseScr) (hB_s : baseB + n * n ≤ baseScr)
    (hC_s : baseC + a * n ≤ baseScr)
    (hfit_local : Fits w (baseScr + (a + 2 * n) * (a + 2 * n) + a + a * (a + 2 * n) +
      4 * (a + 2 * n) + 16))
    (hfit_msr : Fits w (msr.wordBound a (a + 2 * n)
      (baseScr + (a + 2 * n) * (a + 2 * n) + a + a * (a + 2 * n))))
    {x : Data (r + 32)}
    (h0 : x.regs (tReg r 0) = a) (h1 : x.regs (tReg r 1) = n)
    (h2 : x.regs (tReg r 2) = baseA) (h3 : x.regs (tReg r 3) = baseB)
    (h4 : x.regs (tReg r 4) = baseC) (h5 : x.regs (tReg r 5) = baseScr)
    (hA : BoolMatAt A baseA x.mem) (hB : BoolMatAt B baseB x.mem) :
    ∃ y : Data (r + 32),
      ExecWithin w (threeLayeredBMMCode msr) x y (T (a + 2 * n) + 110 * (n * n) + 80) ∧
      BoolMatAt (boolMatMul A B) baseC y.mem ∧
      (∀ addr, addr < baseScr → ¬ (baseC ≤ addr ∧ addr < baseC + a * n) →
        y.mem addr = x.mem addr) := by
  have hr6 := msr.hr
  have han : a ≤ n := by
    have h1' : (n : ℝ) ^ σ ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hσ1
    rw [Real.rpow_one] at h1'
    exact le_trans ha_le (Nat.ceil_le.mpr h1')
  let N' := a + n + n
  have hN'_eq : N' = a + 2 * n := by dsimp only [N']; omega
  have hN'1 : 1 ≤ N' := by omega
  have ha_le_N' : a ≤ Nat.ceil ((N' : ℝ) ^ σ) := by
    have hpow : (n : ℝ) ^ σ ≤ (N' : ℝ) ^ σ :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast (by omega : n ≤ N')) hσ0
    exact le_trans ha_le (Nat.ceil_mono hpow)
  let bG := baseScr
  let bS := bG + N' * N'
  let bR := bS + a
  let wb := bR + a * N'
  have hbG_eq : bG = baseScr := rfl
  have hbS_eq : bS = bG + N' * N' := rfl
  have hbR_eq : bR = bS + a := rfl
  have hwb_eq : wb = bR + a * N' := rfl
  have hfit_L : Fits w (wb + 4 * N' + 16) := by
    simpa [wb, bR, bS, bG, hN'_eq] using hfit_local
  let c (j : Fin 7) : Fin (r + 32) := ⟨j.val, by omega⟩
  have hne_ct : ∀ (j : Fin 7) (l : Fin 18), c j ≠ tReg r l :=
    fun j l h ↦ by have := congrArg Fin.val h; simp only [c, tReg] at this; omega
  have hne_c : ∀ {j₁ j₂ : Fin 7}, j₁ ≠ j₂ → c j₁ ≠ c j₂ :=
    fun hne h ↦ hne (Fin.ext (by simpa [c] using congrArg Fin.val h))
  obtain ⟨s3, hbuild_ex, hs3_r, hs3_G, hs3_lo⟩ := threeLayeredBuild_spec A B hA_s hB_s hfit_local
    h0 h1 h2 h3 h4 h5 hA hB
  -- 5. Write identity sources [0, ..., a - 1] to bS
  let pi1 := s3.set (c 0) a; let pi2 := pi1.set (c 1) bS
  have epi1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (tReg r 0))) s3 pi1 1 :=
    execCopy hs3_r.1
  have epi2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (tReg r 8))) pi1 pi2 1 :=
    execCopy (by simp [pi1, (hne_ct 0 8).symm, hs3_r.2.2.2.2.2.1]; rfl)
  obtain ⟨y4, hy4_ex, hy4_id, hy4_out⟩ := writeIdCode_spec (len := a) (dst := bS)
    (hfit_L.of_le (by omega)) (x := pi2.comap (embedT r 6 (by omega)))
    (by change pi2.regs (c 0) = a; simp [pi2, pi1, hne_c])
    (by change pi2.regs (c 1) = bS; simp [pi2])
  obtain ⟨s4, hs4_ex, ⟨hs4_id, hs4_out⟩, hs4_pres⟩ := ExecWithin.rename_post
    (embedT_injective (r := r) (m := 6) (by omega))
    (Q := fun st ↦ (∀ i < a, st.mem (bS + i) = i) ∧
      ∀ addr, ¬ (bS ≤ addr ∧ addr < bS + a) → st.mem addr = pi2.mem addr)
    ⟨y4, hy4_ex, hy4_id, hy4_out⟩
  dsimp only [Data.comap] at hs4_id hs4_out
  have hs4_t : ∀ l : Fin 18, s4.regs (tReg r l) = s3.regs (tReg r l) := fun l ↦ by
    rw [hs4_pres (tReg r l) (fun j ↦ embedT_ne_tReg (by omega) j l)]
    simp [pi2, pi1, (hne_ct 1 l).symm, (hne_ct 0 l).symm]
  -- 6. Invoke msr.code on threeLayeredDigraphFin A B
  let pm1 := s4.set (c 0) a; let pm2 := pm1.set (c 1) N'; let pm3 := pm2.set (c 2) bG
  let pm4 := pm3.set (c 3) bS; let pm5 := pm4.set (c 4) bR; let pm6 := pm5.set (c 5) wb
  have epm1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (tReg r 0))) s4 pm1 1 :=
    execCopy ((hs4_t 0).trans hs3_r.1)
  have epm2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (tReg r 6))) pm1 pm2 1 :=
    execCopy (by simp [pm1, (hne_ct 0 6).symm, hs4_t 6, hs3_r.2.2.2.1]; rfl)
  have epm3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (tReg r 7))) pm2 pm3 1 :=
    execCopy (by simp [pm2, pm1, (hne_ct 1 7).symm, (hne_ct 0 7).symm, hs4_t 7,
      hs3_r.2.2.2.2.1]; rfl)
  have epm4 : ExecWithin (B := .standard) w (.op (.copy (c 3) (tReg r 8))) pm3 pm4 1 :=
    execCopy (by simp [pm3, pm2, pm1, (hne_ct 2 8).symm, (hne_ct 1 8).symm,
      (hne_ct 0 8).symm, hs4_t 8, hs3_r.2.2.2.2.2.1]; rfl)
  have epm5 : ExecWithin (B := .standard) w (.op (.copy (c 4) (tReg r 9))) pm4 pm5 1 :=
    execCopy (by simp [pm4, pm3, pm2, pm1, (hne_ct 3 9).symm, (hne_ct 2 9).symm,
      (hne_ct 1 9).symm, (hne_ct 0 9).symm, hs4_t 9, hs3_r.2.2.2.2.2.2.1]; rfl)
  have epm6 : ExecWithin (B := .standard) w (.op (.copy (c 5) (tReg r 10))) pm5 pm6 1 :=
    execCopy (by simp [pm5, pm4, pm3, pm2, pm1, (hne_ct 4 10).symm,
      (hne_ct 3 10).symm, (hne_ct 2 10).symm, (hne_ct 1 10).symm, (hne_ct 0 10).symm, hs4_t 10,
      hs3_r.2.2.2.2.2.2.2.1]; rfl)
  have hpm_ex : ExecWithin w (tightPrepMSR r) s4 pm6 6 :=
    (epm1.seq (epm2.seq (epm3.seq (epm4.seq (epm5.seq epm6))))).mono (by omega)
  let S_id : Fin a → Fin N' := fun i ↦ ⟨i.val, by omega⟩
  have hpm6_G : BoolMatAt (Matrix.of fun u v ↦ decide ((threeLayeredDigraphFin A B).Adj u v))
      bG (pm6.comap (embedT r r (by omega))).mem := fun u v ↦ by
    have := fin_addr_lt u v
    have hNN'_eq : (a + n + n) * (a + n + n) = N' * N' := rfl
    change s4.mem _ = _; rw [hs4_out _ (by omega)]; exact hs3_G u v
  have hfit_msr' : Fits w (msr.wordBound a N' wb) := by
    simpa [wb, bR, bS, bG, hN'_eq] using hfit_msr
  obtain ⟨y5, hy5_ex, hy5_R, hy5_lo⟩ := msr.spec (baseG := bG) (baseS := bS) (baseR := bR)
    (wb := wb) ha1 hN'1 ha_le_N'
    (threeLayeredDigraphFin A B) (isTopoOrdered_threeLayeredDigraphFin A B) S_id
    (by omega) (by omega) (by omega) hfit_msr' (x := pm6.comap (embedT r r (by omega)))
    (by change pm6.regs (c 0) = a; simp [pm6, pm5, pm4, pm3, pm2, pm1, hne_c])
    (by change pm6.regs (c 1) = N'; simp [pm6, pm5, pm4, pm3, pm2, hne_c])
    (by change pm6.regs (c 2) = bG; simp [pm6, pm5, pm4, pm3, hne_c])
    (by change pm6.regs (c 3) = bS; simp [pm6, pm5, pm4, hne_c])
    (by change pm6.regs (c 4) = bR; simp [pm6, pm5, hne_c])
    (by change pm6.regs (c 5) = wb; simp [pm6])
    hpm6_G (fun i ↦ hs4_id i.val i.isLt)
  obtain ⟨s5, hs5_ex, ⟨hs5_R, hs5_lo⟩, hs5_pres⟩ := ExecWithin.rename_post
    (embedT_injective (r := r) (m := r) (by omega))
    (Q := fun st ↦
      BoolMatAt (Matrix.of fun i v ↦ decide (Reachable (threeLayeredDigraphFin A B) (S_id i) v))
        bR st.mem ∧
      ∀ addr, addr < wb → ¬ (bR ≤ addr ∧ addr < bR + a * N') → st.mem addr = pm6.mem addr)
    ⟨y5, hy5_ex, hy5_R, hy5_lo⟩
  dsimp only [Data.comap] at hs5_R hs5_lo
  have hs5_t : ∀ l : Fin 18, s5.regs (tReg r l) = s3.regs (tReg r l) := fun l ↦ by
    rw [hs5_pres (tReg r l) (fun j ↦ embedT_ne_tReg (by omega) j l)]
    simp [pm6, pm5, pm4, pm3, pm2, pm1, (hne_ct 5 l).symm, (hne_ct 4 l).symm,
      (hne_ct 3 l).symm, (hne_ct 2 l).symm, (hne_ct 1 l).symm, (hne_ct 0 l).symm, hs4_t l]
  -- 7. Extract C[i, j] = R[i, a + n + j] into baseC
  let px1 := s5.set (c 0) a; let px2 := px1.set (c 1) n; let px3 := px2.set (c 2) bR
  let px4 := px3.set (c 3) N'; let px5 := px4.set (c 4) (a + n); let px6 := px5.set (c 5) baseC
  have epx1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (tReg r 0))) s5 px1 1 :=
    execCopy ((hs5_t 0).trans hs3_r.1)
  have epx2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (tReg r 1))) px1 px2 1 :=
    execCopy (by simp [px1, (hne_ct 0 1).symm, hs5_t 1, hs3_r.2.1])
  have epx3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (tReg r 9))) px2 px3 1 :=
    execCopy (by simp [px2, px1, (hne_ct 1 9).symm, (hne_ct 0 9).symm, hs5_t 9,
      hs3_r.2.2.2.2.2.2.1]; rfl)
  have epx4 : ExecWithin (B := .standard) w (.op (.copy (c 3) (tReg r 6))) px3 px4 1 :=
    execCopy (by simp [px3, px2, px1, (hne_ct 2 6).symm, (hne_ct 1 6).symm,
      (hne_ct 0 6).symm, hs5_t 6, hs3_r.2.2.2.1]; rfl)
  have epx5 : ExecWithin (B := .standard) w (.op (.copy (c 4) (tReg r 12))) px4 px5 1 :=
    execCopy (by simp [px4, px3, px2, px1, (hne_ct 3 12).symm, (hne_ct 2 12).symm,
      (hne_ct 1 12).symm, (hne_ct 0 12).symm, hs5_t 12, hs3_r.2.2.2.2.2.2.2.2])
  have epx6 : ExecWithin (B := .standard) w (.op (.copy (c 5) (tReg r 4))) px5 px6 1 :=
    execCopy (by simp [px5, px4, px3, px2, px1, (hne_ct 4 4).symm,
      (hne_ct 3 4).symm, (hne_ct 2 4).symm, (hne_ct 1 4).symm, (hne_ct 0 4).symm, hs5_t 4,
      hs3_r.2.2.1])
  have hpx_ex : ExecWithin w (tightPrepExtract r) s5 px6 6 :=
    (epx1.seq (epx2.seq (epx3.seq (epx4.seq (epx5.seq epx6))))).mono (by omega)
  obtain ⟨y6, hy6_ex, hy6_C, hy6_out⟩ := extractSubMatCode_spec (rows := a) (cols := n)
    (srcCols := N') (colOff := a + n) (srcBase := bR) (dstBase := baseC) (by omega)
    (Or.inl (by omega)) (hfit_L.of_le (by omega)) (x := px6.comap (embedT r 13 (by omega)))
    (by change px6.regs (c 0) = a; simp [px6, px5, px4, px3, px2, px1, hne_c])
    (by change px6.regs (c 1) = n; simp [px6, px5, px4, px3, px2, hne_c])
    (by change px6.regs (c 2) = bR; simp [px6, px5, px4, px3, hne_c])
    (by change px6.regs (c 3) = N'; simp [px6, px5, px4, hne_c])
    (by change px6.regs (c 4) = a + n; simp [px6, px5, hne_c])
    (by change px6.regs (c 5) = baseC; simp [px6])
  obtain ⟨s6, hs6_ex, ⟨hs6_C, hs6_out⟩, _⟩ := ExecWithin.rename_post
    (embedT_injective (r := r) (m := 13) (by omega))
    (Q := fun st ↦
      (∀ (i : Fin a) (j : Fin n),
        st.mem (baseC + i.val * n + j.val) = px6.mem (bR + i.val * N' + (a + n + j.val))) ∧
      ∀ addr, ¬ (baseC ≤ addr ∧ addr < baseC + a * n) → st.mem addr = px6.mem addr)
    ⟨y6, hy6_ex, hy6_C, hy6_out⟩
  dsimp only [Data.comap] at hs6_C hs6_out
  have hs6_bmm : BoolMatAt (boolMatMul A B) baseC s6.mem := fun i j ↦ by
    rw [hs6_C i j]
    change s5.mem (bR + i.val * N' + (a + n + j.val)) = _
    let v : Fin N' := ⟨a + n + j.val, by omega⟩
    have hv : bR + i.val * N' + (a + n + j.val) = bR + i.val * N' + v.val := rfl
    rw [hv, hs5_R i v]
    simp only [boolMatrixToNat_apply, Matrix.of_apply]
    have hiff := reachable_threeLayeredDigraphFin_iff A B i j
    by_cases hbm : boolMatMul A B i j = true
    · simp [hbm, S_id, v, hiff.mpr hbm]
    · have hbf : boolMatMul A B i j = false := Bool.eq_false_iff.mpr hbm
      have hnr : ¬ Reachable (threeLayeredDigraphFin A B) (S_id i) v :=
        fun h ↦ hbm (hiff.mp h)
      simp [hbf, hnr]
  have hs6_lo : ∀ addr, addr < baseScr → ¬ (baseC ≤ addr ∧ addr < baseC + a * n) →
      s6.mem addr = x.mem addr := fun addr hlt hnotC ↦ by
    rw [hs6_out addr hnotC]
    change s5.mem addr = x.mem addr
    rw [hs5_lo addr (by omega) (by omega)]
    change s4.mem addr = x.mem addr
    rw [hs4_out addr (by omega)]
    exact hs3_lo addr hlt
  have hrun := (epi1.seq epi2).seq (hs4_ex.seq (hpm_ex.seq (hs5_ex.seq (hpx_ex.seq hs6_ex))))
  have hfull := hbuild_ex.seq hrun
  refine ⟨s6, hfull.mono ?_, hs6_bmm, hs6_lo⟩
  rw [← hN'_eq]
  have h1 : N' * N' ≤ 9 * (n * n) := by
    calc N' * N' ≤ (3 * n) * (3 * n) := Nat.mul_le_mul (by omega) (by omega)
      _ = 9 * (n * n) := by ring
  have h2 : a * n ≤ n * n := Nat.mul_le_mul_right n han
  have h3 : n ≤ n * n := Nat.le_mul_of_pos_left n hn1
  have h4 : a * (n * 7 + 12) = 7 * (a * n) + 12 * a := by ring
  have h5 : n * (n * 7 + 12) = 7 * (n * n) + 12 * n := by ring
  have h6 : a * (n * 7 + 11) = 7 * (a * n) + 11 * a := by ring
  have hNN'_eq : (a + n + n) * (a + n + n) = N' * N' := rfl
  omega

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Concrete 4-vertex general digraph with a directed 2-cycle `0 ↔ 1`, bridge `1 → 2`, and edge
`2 → 3` (non-DAG, non-trivial SCCs `{0, 1}`, `{2}`, `{3}`). -/
@[expose] def witnessGeneralAdj : Matrix (Fin 4) (Fin 4) Bool :=
  Matrix.of fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

/-- Concrete non-degenerate `MSRInstance (1 / 2)` (`a = 2, n = 4`, sources `0` and `2`). -/
@[expose] def witnessGeneralMSRInstance : MSRInstance (1 / 2) where
  a := 2
  n := 4
  ha := by omega
  hn := by omega
  ha_le := by
    have h4 : ((4 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]; norm_num
  adjMat := witnessGeneralAdj
  S := ![0, 2]

/-- Joint non-vacuity and exact reachability verification on `witnessGeneralMSRInstance`:
vertex `0` reaches itself via the 2-cycle `0 → 1 → 0` and reaches `3`, while singleton-SCC vertex
`2` does not reach itself (`¬ Reachable _ 2 2`) or `0`, and reaches `3`. -/
theorem witnessGeneralMSRInstance_nondegenerate :
    let G : Digraph (Fin 4) := witnessGeneralMSRInstance.digraph
    Reachable G 0 0 ∧ Reachable G 0 3 ∧
      ¬ Reachable G 2 2 ∧ Reachable G 2 3 ∧ ¬ Reachable G 2 0 := by
  intro G
  have h01 : G.Adj 0 1 := by simp [G, MSRInstance.digraph_adj_iff, witnessGeneralMSRInstance,
    witnessGeneralAdj]
  have h10 : G.Adj 1 0 := by simp [G, MSRInstance.digraph_adj_iff, witnessGeneralMSRInstance,
    witnessGeneralAdj]
  have h12 : G.Adj 1 2 := by simp [G, MSRInstance.digraph_adj_iff, witnessGeneralMSRInstance,
    witnessGeneralAdj]
  have h23 : G.Adj 2 3 := by simp [G, MSRInstance.digraph_adj_iff, witnessGeneralMSRInstance,
    witnessGeneralAdj]
  have hno_out3 : ∀ v : Fin 4, ¬ G.Adj 3 v := by
    intro v h
    simp [G, MSRInstance.digraph_adj_iff, witnessGeneralMSRInstance, witnessGeneralAdj] at h
  have hout2 : ∀ v : Fin 4, G.Adj 2 v → v = 3 := fun v h ↦ by
    simpa [G, MSRInstance.digraph_adj_iff, witnessGeneralMSRInstance, witnessGeneralAdj] using h
  have hreach2 : ∀ v : Fin 4, Reachable G 2 v → v = 3 := by
    intro v hr
    have hhead : ∀ x y, Relation.TransGen G.Adj x y →
        ∃ w, G.Adj x w ∧ Relation.ReflTransGen G.Adj w y := by
      intro x y hxy
      induction hxy with
      | single h => exact ⟨_, h, .refl⟩
      | tail _ h ih => obtain ⟨w, hw, hrt⟩ := ih; exact ⟨w, hw, hrt.tail h⟩
    obtain ⟨w, h2w, hrt⟩ := hhead 2 v hr
    have hw3 : w = 3 := hout2 w h2w
    subst hw3
    cases hrt with
    | refl => rfl
    | @tail b _ h₁ h₂ =>
      exfalso
      have hstep : ∀ y, Relation.ReflTransGen G.Adj 3 y → y = 3 := by
        intro y hxy
        induction hxy with
        | refl => rfl
        | tail _ h ih => exact absurd (ih ▸ h) (hno_out3 _)
      exact absurd (hstep b h₁ ▸ h₂) (hno_out3 _)
  refine ⟨Reachable.tail (Reachable.single h01) h10,
    Reachable.tail (Reachable.tail (Reachable.single h01) h12) h23,
    fun h ↦ by have := hreach2 2 h; omega,
    Reachable.single h23,
    fun h ↦ by have := hreach2 0 h; omega⟩

/-- Concrete non-degenerate `2 × 4` by `4 × 4` Boolean witness instance (`σ = 1 / 2`) with both
multi-witness and zero entries. -/
@[expose] def witnessBMMInstance : WitnessInstance (1 / 2) where
  a := 2
  n := 4
  ha := by omega
  hn := by omega
  ha_le := witnessGeneralMSRInstance.ha_le
  A := Matrix.of fun i k ↦ (i = 0 ∧ (k = 0 ∨ k = 2)) ∨ (i = 1 ∧ k = 1)
  B := Matrix.of fun k j ↦ ((k = 0 ∨ k = 2) ∧ j = 0) ∨ (k = 1 ∧ j = 3)

/-- Unconditional joint non-vacuity of `WitnessInstance` and `detWitnessMul_isWitnessMatrix`:
row 0 col 0 has two witnesses (`0` and `2`), row 1 col 3 has witness `1`, and row 0 col 3 has
zero witnesses (`none`). -/
theorem witnessBMMInstance_nondegenerate :
    let A : Matrix (Fin 2) (Fin 4) Bool := witnessBMMInstance.A
    let B : Matrix (Fin 4) (Fin 4) Bool := witnessBMMInstance.B
    IsWitnessMatrix A B (detWitnessMul A B) ∧
    boolMatMul A B 0 0 = true ∧
    boolMatMul A B 1 3 = true ∧
    boolMatMul A B 0 3 = false := by
  intro A B
  refine ⟨detWitnessMul_isWitnessMatrix A B,
    (boolMatMul_eq_true_iff A B 0 0).mpr ⟨0, by decide, by decide⟩,
    (boolMatMul_eq_true_iff A B 1 3).mpr ⟨1, by decide, by decide⟩,
    Bool.eq_false_iff.mpr fun h ↦ ?_⟩
  obtain ⟨k, hA, hB⟩ := (boolMatMul_eq_true_iff A B 0 3).mp h
  fin_cases k <;> simp [A, B, witnessBMMInstance] at hA hB

/-- Unconditional joint non-vacuity of `MSRSubroutine` and `thm_multi_source_tightness`:
`msrSubroutineOfRectMatMul (schoolbookMatMul (1 / 2))` inhabits `MSRSubroutine (1 / 2)` and feeds
directly into `threeLayeredBMMCode`. -/
theorem witnessTightness_nonvacuous :
    ∃ (T : ℕ → ℕ) (r : ℕ) (msr : MSRSubroutine (1 / 2) T r),
      (threeLayeredBMMCode msr).IsRandFree ∧ ¬ (threeLayeredBMMCode msr).ReadsWidth := by
  let msr := msrSubroutineOfRectMatMul (schoolbookMatMul (1 / 2)) (by norm_num) (by norm_num)
  exact ⟨_, _, msr, isRandFree_threeLayeredBMMCode msr, not_readsWidth_threeLayeredBMMCode msr⟩

end Papers.arxiv_2606_25612

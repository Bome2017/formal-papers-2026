module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nazmul Alam Shanto, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Permutation Matching Under Parikh Budgets: Linear-Time Detection,
   Packing, and Disjoint Selection", arXiv:2601.09577, https://arxiv.org/abs/2601.09577.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09577.WordRAM.Common

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Word-RAM Implementation and Complexity of Algorithm 2 (Theorem 4)

This module implements Algorithm 2 (`alg:mfsp`, `main.tex:442-478`) on the standard Word RAM
(`Cslib.WordRAM`), proving Theorem 4 (`thm:mfsp-time`, `main.tex:548-550`):

* **Time complexity**: `O(m + n + σ)` machine instructions unconditionally
  (`≤ 7 * σ + 9 * m + 38 * n + 40`), hence `O(n + σ)` (`≤ 7 * σ + 47 * n + 40`) whenever `m ≤ n`,
  verified via `ExecWithin.loop_potential` formalizing the two-pointer amortization argument
  (`main.tex:552-556`).
* **Space complexity**: strictly `2 * σ` words of auxiliary working memory (`sup[0..σ)` and
  `cnt[0..σ)` in `[wsBase, wsBase + 2 * σ)`) outside the 4-word output `[L⋆, ℓ⋆, r⋆ + 1]`,
  i.e. `O(σ)` space.

## Main definitions

* `Papers.arxiv_2601_09577.MfspReg`: 20-register allocation (`Fin 20`) for Algorithm 2.
* `Papers.arxiv_2601_09577.BudgetInstance.mfspOutput`: canonical 3-word output
  `[L⋆, ℓ⋆, r⋆ + 1]` (with `[0, 0, 0]` representing `(0, -1), L⋆ = 0`).
* `Papers.arxiv_2601_09577.mfspCode`, `mfspProgram`: structured and flat Word-RAM programs for
  Algorithm 2.

## Main results

* `mfspCode_exec` and `mfspProgram_computesListInTime` (Theorem 4, `thm:mfsp-time`): exact
  amortized linear instruction bound, functional agreement with `mfspRun`, and exact `2 * σ`-word
  auxiliary memory frame.
* `mfsp_time_isBigO` and `mfsp_space_isBigO`: asymptotic `Asymptotics.IsBigO` forms of Theorem 4.
-/

public section

namespace Papers.arxiv_2601_09577

open Cslib.WordRAM

namespace MfspReg

/-- Constant `0`. -/
abbrev zero : Fin 20 := 0
/-- Constant `1`. -/
abbrev one : Fin 20 := 1
/-- Alphabet size `σ`. -/
abbrev sigma : Fin 20 := 2
/-- Pattern length `m = |P|`. -/
abbrev patLen : Fin 20 := 3
/-- Text length `n = |T|`. -/
abbrev txtLen : Fin 20 := 4
/-- Base address `4` of `pat`. -/
abbrev patBase : Fin 20 := 5
/-- Base address `4 + m` of `txt`. -/
abbrev txtBase : Fin 20 := 6
/-- Base address `4 + m + n` of the supply array `sup[0..σ)`. -/
abbrev supBase : Fin 20 := 7
/-- Base address `4 + m + n + σ` of the window-count array `cnt[0..σ)`. -/
abbrev cntBase : Fin 20 := 8
/-- Outer loop index `r`. -/
abbrev rIdx : Fin 20 := 9
/-- Left pointer `ℓ`. -/
abbrev lIdx : Fin 20 := 10
/-- Violation counter `viol`. -/
abbrev viol : Fin 20 := 11
/-- Best feasible length `L⋆`. -/
abbrev bestLen : Fin 20 := 12
/-- Best start index `ℓ⋆`. -/
abbrev bestL : Fin 20 := 13
/-- Best exclusive end index `r⋆ + 1` (`0` when `L⋆ = 0`). -/
abbrev bestR1 : Fin 20 := 14
/-- Currently loaded symbol. -/
abbrev ch : Fin 20 := 15
/-- Scratch memory address. -/
abbrev addr : Fin 20 := 16
/-- Scratch count value. -/
abbrev val : Fin 20 := 17
/-- Scratch supply value. -/
abbrev supVal : Fin 20 := 18
/-- Output list base address `4 + m + n + 2 * σ`. -/
abbrev out : Fin 20 := 19

end MfspReg

open MfspReg

/-- Canonical 3-word output `[L⋆, ℓ⋆, r⋆ + 1]` of Algorithm 2 (with `0` for `r⋆ + 1` when `L⋆ = 0`,
matching `(ℓ⋆, r⋆) = (0, -1)`). -/
def BudgetInstance.mfspOutput (I : BudgetInstance) : List ℕ :=
  let st := mfspRun I.txt I.pat
  [st.bestLen, st.bestStart, if st.bestLen = 0 then 0 else st.bestEnd.toNat + 1]

/-- Word-size admissibility predicate for `mfspProgram`. -/
@[expose] def MfspFits (I : BudgetInstance) (w : ℕ) : Prop :=
  I.Valid ∧ Fits w (4 + I.pat.length + I.txt.length + 2 * I.sigma + 5)

/-- Header setup subroutine for Algorithm 2. -/
def mfspHeaderCode : Code .standard 20 :=
  ram[
    zero ← #0;
    one ← #1;
    addr ← #1;
    sigma ← *addr;
    addr ← #2;
    patLen ← *addr;
    addr ← #3;
    txtLen ← *addr;
    patBase ← #4;
    txtBase ← patBase + patLen;
    supBase ← txtBase + txtLen;
    cntBase ← supBase + sigma;
    out ← cntBase + sigma;
    rIdx ← #0
  ]

/-- Loop body zeroing `sup[rIdx]` and `cnt[rIdx]`. -/
def mfspZeroBody : Code .standard 20 :=
  ram[
    addr ← supBase + rIdx;
    *addr ← zero;
    addr ← cntBase + rIdx;
    *addr ← zero;
    rIdx ← rIdx + one
  ]

/-- Loop body incrementing `sup[pat[rIdx]]`. -/
def mfspPatBody : Code .standard 20 :=
  ram[
    addr ← patBase + rIdx;
    ch ← *addr;
    addr ← supBase + ch;
    val ← *addr;
    val ← val + one;
    *addr ← val;
    rIdx ← rIdx + one
  ]

/-- Initialization of two-pointer variables before the outer MFSP scan (`main.tex:449-450`). -/
def mfspInitVarsCode : Code .standard 20 :=
  ram[
    rIdx ← #0;
    lIdx ← #0;
    viol ← #0;
    bestLen ← #0;
    bestL ← #0;
    bestR1 ← #0
  ]

/-- Right-endpoint insertion subroutine (`main.tex:454-459`). -/
def mfspAddCode : Code .standard 20 :=
  ram[
    addr ← txtBase + rIdx;
    ch ← *addr;
    addr ← cntBase + ch;
    val ← *addr;
    addr ← supBase + ch;
    supVal ← *addr;
    if val = supVal then [
      viol ← viol + one
    ] else [
      zero ← zero
    ];
    val ← val + one;
    addr ← cntBase + ch;
    *addr ← val
  ]

/-- Inner-loop single-character shrinking body (`main.tex:462-468`). -/
def mfspShrinkBody : Code .standard 20 :=
  ram[
    addr ← txtBase + lIdx;
    ch ← *addr;
    addr ← cntBase + ch;
    val ← *addr;
    addr ← supBase + ch;
    supVal ← *addr;
    val ← val - one;
    addr ← cntBase + ch;
    *addr ← val;
    if val = supVal then [
      viol ← viol - one
    ] else [
      zero ← zero
    ];
    lIdx ← lIdx + one
  ]

/-- Inner `while viol > 0` shrinking loop (`main.tex:461-469`). -/
def mfspShrinkCode : Code .standard 20 :=
  ram[ while zero < viol do [ ⟪mfspShrinkBody⟫ ] ]

/-- Best-window update at the end of each outer-loop iteration (`main.tex:472-475`). -/
def mfspUpdateBestCode : Code .standard 20 :=
  ram[
    rIdx ← rIdx + one;
    val ← rIdx - lIdx;
    if bestLen < val then [
      bestLen ← val;
      bestL ← lIdx;
      bestR1 ← rIdx
    ] else [
      zero ← zero
    ]
  ]

/-- Output serialization subroutine writing `[3, bestLen, bestL, bestR1]` at `out`. -/
def mfspWriteOutCode : Code .standard 20 :=
  ram[
    val ← #3;
    *out ← val;
    addr ← out + one;
    *addr ← bestLen;
    addr ← addr + one;
    *addr ← bestL;
    addr ← addr + one;
    *addr ← bestR1
  ]

/-- Structured Word-RAM code for Algorithm 2 (`alg:mfsp`, `main.tex:442-478`). -/
def mfspCode : Code .standard 20 :=
  ram[
    ⟪mfspHeaderCode⟫;
    while rIdx < sigma do [ ⟪mfspZeroBody⟫ ];
    rIdx ← #0;
    while rIdx < patLen do [ ⟪mfspPatBody⟫ ];
    ⟪mfspInitVarsCode⟫;
    while rIdx < txtLen do [
      ⟪mfspAddCode⟫;
      ⟪mfspShrinkCode⟫;
      ⟪mfspUpdateBestCode⟫
    ];
    ⟪mfspWriteOutCode⟫
  ]

/-- Flat Word-RAM program for Algorithm 2 (`alg:mfsp`). -/
def mfspProgram : Program .standard 20 :=
  mfspCode.program out

/-- Fixed-register invariant for `mfspCode`. -/
private structure MfspFixedRegs (I : BudgetInstance) (x : Data 20) : Prop where
  r_zero : x.regs zero = 0
  r_one : x.regs one = 1
  r_sigma : x.regs sigma = I.sigma
  r_patLen : x.regs patLen = I.pat.length
  r_txtLen : x.regs txtLen = I.txt.length
  r_patBase : x.regs patBase = 4
  r_txtBase : x.regs txtBase = 4 + I.pat.length
  r_supBase : x.regs supBase = I.wsBase
  r_cntBase : x.regs cntBase = I.wsBase + I.sigma
  r_out : x.regs out = I.wsBase + 2 * I.sigma

private theorem MfspFixedRegs.of_eq {I : BudgetInstance} {x y : Data 20}
    (hx : MfspFixedRegs I x)
    (h : ∀ r : Fin 20, (r.val ≤ 8 ∨ r = out) → y.regs r = x.regs r) :
    MfspFixedRegs I y where
  r_zero := (h zero (Or.inl (by decide))).trans hx.r_zero
  r_one := (h one (Or.inl (by decide))).trans hx.r_one
  r_sigma := (h sigma (Or.inl (by decide))).trans hx.r_sigma
  r_patLen := (h patLen (Or.inl (by decide))).trans hx.r_patLen
  r_txtLen := (h txtLen (Or.inl (by decide))).trans hx.r_txtLen
  r_patBase := (h patBase (Or.inl (by decide))).trans hx.r_patBase
  r_txtBase := (h txtBase (Or.inl (by decide))).trans hx.r_txtBase
  r_supBase := (h supBase (Or.inl (by decide))).trans hx.r_supBase
  r_cntBase := (h cntBase (Or.inl (by decide))).trans hx.r_cntBase
  r_out := (h out (Or.inr rfl)).trans hx.r_out

private theorem MfspFixedRegs.set_mid {I : BudgetInstance} {x : Data 20} (hx : MfspFixedRegs I x)
    {r : Fin 20} (hlo : 8 < r.val) (hhi : r.val < 19) (v : ℕ) : MfspFixedRegs I (x.set r v) :=
  hx.of_eq fun s hs ↦ by
    have hne : s ≠ r := by
      intro h; subst h
      rcases hs with h1 | h2
      · omega
      · subst h2; exact absurd hhi (by decide)
    simp [Data.set_regs, Function.update_of_ne hne]

private theorem MfspFixedRegs.write {I : BudgetInstance} {x : Data 20} (hx : MfspFixedRegs I x)
    (a v : ℕ) : MfspFixedRegs I (x.write a v) :=
  hx.of_eq fun _ _ ↦ rfl

private theorem MfspFixedRegs.set_zero {I : BudgetInstance} {x : Data 20} (hx : MfspFixedRegs I x) :
    MfspFixedRegs I (x.set zero 0) :=
  hx.of_eq fun s _ ↦ by
    by_cases hs : s = zero
    · subst hs; simp [hx.r_zero]
    · simp [Data.set_regs, Function.update_of_ne hs]

/-- Exact simulation and amortized cost of `mfspShrinkCode`: runs in at most
`15 * (st'.left - st.left) + 2` instructions, simulates `mfspShrink`, and touches only
`mem[cntBase .. cntBase + σ)`. -/
private theorem mfspShrinkCode_spec {w r : ℕ} {I : BudgetInstance} (hval : I.Valid)
    (hr : r < I.txt.length)
    (hw : Fits w (4 + I.pat.length + I.txt.length + 2 * I.sigma + 5)) :
    ∀ (st : MfspState ℕ) (x : Data 20),
      st.left ≤ r + 1 →
      st.cnt = freq (subwordRange I.txt st.left (r + 1)) →
      st.viol = violCountOn I.txt.toFinset (freq I.pat) st.cnt →
      MfspFixedRegs I x →
      x.regs rIdx = r → x.regs lIdx = st.left → x.regs viol = st.viol →
      x.regs bestLen = st.bestLen → x.regs bestL = st.bestStart →
      x.regs bestR1 = (if st.bestLen = 0 then 0 else st.bestEnd.toNat + 1) →
      (∀ c < I.sigma, x.mem (I.wsBase + c) = freq I.pat c) →
      (∀ c < I.sigma, x.mem (I.wsBase + I.sigma + c) = st.cnt c) →
      (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + 2 * I.sigma) →
        x.mem a = (Data.init I.encode : Data 20).mem a) →
      let st' := mfspShrink (freq I.pat) I.txt r hr st
      ∃ y, ExecWithin w mfspShrinkCode x y (15 * (st'.left - st.left) + 2) ∧
        st.left ≤ st'.left ∧ st'.left ≤ r + 1 ∧
        st'.cnt = freq (subwordRange I.txt st'.left (r + 1)) ∧
        st'.viol = violCountOn I.txt.toFinset (freq I.pat) st'.cnt ∧
        st'.viol = 0 ∧
        st'.bestLen = st.bestLen ∧ st'.bestStart = st.bestStart ∧ st'.bestEnd = st.bestEnd ∧
        MfspFixedRegs I y ∧
        y.regs rIdx = r ∧ y.regs lIdx = st'.left ∧ y.regs viol = 0 ∧
        y.regs bestLen = st'.bestLen ∧ y.regs bestL = st'.bestStart ∧
        y.regs bestR1 = (if st'.bestLen = 0 then 0 else st'.bestEnd.toNat + 1) ∧
        (∀ c < I.sigma, y.mem (I.wsBase + c) = freq I.pat c) ∧
        (∀ c < I.sigma, y.mem (I.wsBase + I.sigma + c) = st'.cnt c) ∧
        (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + 2 * I.sigma) →
          y.mem a = (Data.init I.encode : Data 20).mem a) := by
  obtain ⟨_, htxt_v⟩ := I.valid_iff.mp hval
  intro st x
  induction hfuel : r + 1 - st.left generalizing st x with
  | zero =>
    intro hle hcnt hviol hfix hr_x hl_x hv_x hbl hbst hbr1 hsup hcnt_m hfr
    have hsub : subwordRange I.txt st.left (r + 1) = [] := subwordRange_eq_nil (by omega)
    have hcnt0 : st.cnt = fun _ ↦ 0 := by funext c; simp [hcnt, hsub]
    have hv0 : st.viol = 0 := by rw [hviol, hcnt0, violCountOn_zero]
    have hcond_fun : ¬(0 < st.viol ∧ st.left ≤ r) := by omega
    have hsh_eq : mfspShrink (freq I.pat) I.txt r hr st = st :=
      mfspShrink_of_not _ _ _ _ _ hcond_fun
    have hcond_ram : ¬(Cond.lt zero viol).Holds x := by
      simp [Cond.holds_lt, hfix.r_zero, hv_x, hv0]
    dsimp only
    rw [hsh_eq]
    unfold mfspShrinkCode
    refine ⟨x, (ExecWithin.loop_exit hcond_ram).mono (by omega), le_rfl, hle, hcnt, hviol, hv0,
      rfl, rfl, rfl, hfix, hr_x, hl_x, by rw [hv_x, hv0], hbl, hbst, hbr1, hsup, hcnt_m, hfr⟩
  | succ d ih =>
    intro hle hcnt hviol hfix hr_x hl_x hv_x hbl hbst hbr1 hsup hcnt_m hfr
    by_cases hv : 0 < st.viol
    · have hl_le : st.left ≤ r := by omega
      have hcond_fun : 0 < st.viol ∧ st.left ≤ r := ⟨hv, hl_le⟩
      let c := I.txt[st.left]'(by omega)
      have hc_lt : c < I.sigma := htxt_v c (List.getElem_mem _)
      let st₁ := mfspRemoveChar (freq I.pat) st c
      have hsh_eq : mfspShrink (freq I.pat) I.txt r hr st =
          mfspShrink (freq I.pat) I.txt r hr st₁ :=
        mfspShrink_of_pos _ _ _ _ _ hcond_fun
      have hpeel := subwordRange_shrink_left (T := I.txt) (l := st.left) (r' := r + 1)
        (by omega) (by omega)
      have hcnt_c_pos : 1 ≤ st.cnt c := by
        have hfc := congrArg (fun S ↦ freq S c) hpeel
        rw [freq_cons] at hfc; rw [hcnt, hfc]; simp [c]
      have hcnt₁ : st₁.cnt = freq (subwordRange I.txt st₁.left (r + 1)) := by
        funext a
        have hfc := congrArg (fun S ↦ freq S a) hpeel
        rw [freq_cons] at hfc
        simp only [st₁, mfspRemoveChar_cnt, mfspRemoveChar_left]
        by_cases ha : a = c
        · subst ha
          rw [Function.update_self, hcnt]
          have hfc' : freq (subwordRange I.txt st.left (r + 1)) c =
              freq (subwordRange I.txt (st.left + 1) (r + 1)) c + 1 := by
            simpa [c] using hfc
          omega
        · rw [Function.update_of_ne ha, hcnt, hfc]
          have hne : (c = a) ↔ False := ⟨fun h ↦ ha h.symm, False.elim⟩
          simp [c, hne]
      have hmemT : c ∈ I.txt.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      have hviol₁ : st₁.viol = violCountOn I.txt.toFinset (freq I.pat) st₁.cnt := by
        simp only [st₁, mfspRemoveChar_viol, mfspRemoveChar_cnt]
        rw [hviol, violCountOn_update_dec (freq I.pat) st.cnt hmemT]
      have htxt_x : Block.HoldsList (4 + I.pat.length) I.txt x.mem :=
        (init_holdsList_txt I).frame fun a ha1 ha2 ↦
          hfr a (by simp [BudgetInstance.wsBase_eq]; omega)
      have hread_c : x.mem (4 + I.pat.length + st.left) = c := htxt_x.get st.left (by omega)
      have hread_cnt : x.mem (I.wsBase + I.sigma + c) = st.cnt c := hcnt_m c hc_lt
      have hread_sup : x.mem (I.wsBase + c) = freq I.pat c := hsup c hc_lt
      have hcnt_le : st.cnt c ≤ I.txt.length := by
        rw [hcnt]
        exact (freq_le_length _ _).trans
          (by rw [subwordRange_length (by omega) (by omega)]; omega)
      have hfit_tl : Fits w (4 + I.pat.length + st.left) := hw.of_le (by omega)
      have hfit_cc : Fits w (I.wsBase + I.sigma + c) :=
        hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega)
      have hfit_sc : Fits w (I.wsBase + c) := hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega)
      have hfit_cm1 : Fits w (st.cnt c - 1) := hw.of_le (by omega)
      have hfit_l1 : Fits w (st.left + 1) := hw.of_le (by omega)
      have hviol_le : st.viol ≤ I.txt.length := by
        rw [hviol]
        exact (violCountOn_le_card _ _ _).trans (List.toFinset_card_le I.txt)
      have hfit_vm1 : Fits w (st.viol - 1) := hw.of_le (by omega)
      have hcross_iff : st.cnt c - 1 = freq I.pat c ↔
          freq I.pat c < st.cnt c ∧ st.cnt c - 1 ≤ freq I.pat c := by omega
      obtain ⟨x₁, hx₁_exec, hx₁_fix, hx₁_r, hx₁_l, hx₁_v, hx₁_bl, hx₁_bst, hx₁_br1, hx₁_mem⟩ :
          ∃ x₁, ExecWithin w mfspShrinkBody x x₁ 13 ∧
            MfspFixedRegs I x₁ ∧
            x₁.regs rIdx = r ∧ x₁.regs lIdx = st₁.left ∧ x₁.regs viol = st₁.viol ∧
            x₁.regs bestLen = st₁.bestLen ∧ x₁.regs bestL = st₁.bestStart ∧
            x₁.regs bestR1 = (if st₁.bestLen = 0 then 0 else st₁.bestEnd.toNat + 1) ∧
            x₁.mem = Function.update x.mem (I.wsBase + I.sigma + c) (st.cnt c - 1) := by
        apply WP.exists_execWithin
        unfold mfspShrinkBody
        by_cases hcr : st.cnt c - 1 = freq I.pat c
        · wram_exec [hfix.r_txtBase, hfix.r_cntBase, hfix.r_supBase, hfix.r_one, hl_x, hv_x,
            hread_c, hread_cnt, hread_sup, hcr, hfit_tl, hfit_cc, hfit_sc, hfit_cm1, hfit_vm1,
            hfit_l1]
          refine ⟨?_, by simp +decide [hr_x], by simp +decide [st₁],
            by simp +decide [st₁, mfspRemoveChar_viol, hcross_iff.mp hcr],
            by simp +decide [st₁, hbl],
            by simp +decide [st₁, hbst],
            by simp +decide [st₁, hbr1], by simp [hcr]⟩
          exact ((((((((((((hfix.set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
            _).set_mid (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid
            (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid (by decide)
            (by decide) _).set_mid (by decide) (by decide) _).write _ _).set_mid (by decide)
            (by decide) _).set_mid (by decide) (by decide) _))
        · wram_exec [hfix.r_txtBase, hfix.r_cntBase, hfix.r_supBase, hfix.r_one, hfix.r_zero,
            hl_x, hv_x, hread_c, hread_cnt, hread_sup, hcr, hfit_tl, hfit_cc, hfit_sc, hfit_cm1,
            hfit_l1]
          have hncr : ¬(freq I.pat c < st.cnt c ∧ st.cnt c - 1 ≤ freq I.pat c) :=
            fun h ↦ hcr (hcross_iff.mpr h)
          refine ⟨?_, by simp +decide [hr_x], by simp +decide [st₁],
            by rw [mfspRemoveChar_viol, ite_eq_right hncr]; simp +decide [hv_x],
            by simp +decide [st₁, hbl],
            by simp +decide [st₁, hbst],
            by simp +decide [st₁, hbr1], by simp⟩
          exact ((((((((((((hfix.set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
            _).set_mid (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid
            (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid (by decide)
            (by decide) _).set_mid (by decide) (by decide) _).write _ _).set_zero).set_mid
            (by decide) (by decide) _))
      have hst₁_left : st₁.left = st.left + 1 := mfspRemoveChar_left _ _ _
      obtain ⟨y, hy_exec, h1, h2, h3, h4, h5, h6, h7, h8, hy_fix, hy_r, hy_l, hy_v, hy_bl,
        hy_bst, hy_br1, hy_sup, hy_cnt_m, hy_fr⟩ :=
        ih st₁ x₁ (by omega) (by omega) hcnt₁ hviol₁ hx₁_fix hx₁_r hx₁_l hx₁_v hx₁_bl hx₁_bst
          hx₁_br1
          (fun a ha ↦ by rw [hx₁_mem, Function.update_of_ne (by omega)]; exact hsup a ha)
          (fun a ha ↦ by
            rw [hx₁_mem]
            simp only [st₁, mfspRemoveChar_cnt]
            by_cases hac : a = c
            · subst hac; simp
            · rw [Function.update_of_ne (by omega), Function.update_of_ne hac]; exact hcnt_m a ha)
          (fun a ha ↦ by rw [hx₁_mem, Function.update_of_ne (by omega)]; exact hfr a ha)
      have hcond_ram : (Cond.lt zero viol).Holds x := by
        simp [Cond.holds_lt, hfix.r_zero, hv_x, hv]
      dsimp only
      rw [hsh_eq]
      unfold mfspShrinkCode at hy_exec ⊢
      refine ⟨y, (ExecWithin.loop_iter hcond_ram hx₁_exec hy_exec).mono (by omega),
        by omega, h2, h3, h4, h5, h6.trans (mfspRemoveChar_bestLen _ _ _),
        h7.trans (mfspRemoveChar_bestStart _ _ _), h8.trans (mfspRemoveChar_bestEnd _ _ _),
        hy_fix, hy_r, hy_l, hy_v, hy_bl, hy_bst, hy_br1, hy_sup, hy_cnt_m, hy_fr⟩
    · have hv0 : st.viol = 0 := by omega
      have hcond_fun : ¬(0 < st.viol ∧ st.left ≤ r) := by omega
      have hsh_eq : mfspShrink (freq I.pat) I.txt r hr st = st :=
        mfspShrink_of_not _ _ _ _ _ hcond_fun
      have hcond_ram : ¬(Cond.lt zero viol).Holds x := by
        simp [Cond.holds_lt, hfix.r_zero, hv_x, hv0]
      dsimp only
      rw [hsh_eq]
      unfold mfspShrinkCode
      refine ⟨x, (ExecWithin.loop_exit hcond_ram).mono (by omega), le_rfl, hle, hcnt, hviol, hv0,
        rfl, rfl, rfl, hfix, hr_x, hl_x, by rw [hv_x, hv0], hbl, hbst, hbr1, hsup, hcnt_m, hfr⟩

/-- **Theorem 4** (`thm:mfsp-time`, `main.tex:548-550`, structured certificate):
`mfspCode` computes `I.mfspOutput` in at most `7 * σ + 9 * m + 38 * n + 40` instructions
(at most `7 * σ + 47 * n + 40` when `m ≤ n`), modifying strictly `2 * σ` working-memory words
`[wsBase, wsBase + 2 * σ)` outside the 4-word output `[out, out + 3]`. -/
theorem mfspCode_exec {w : ℕ} (I : BudgetInstance) (hfit : MfspFits I w) :
    ∃ y, ExecWithin w mfspCode (Data.init I.encode) y
        (7 * I.sigma + 9 * I.pat.length + 38 * I.txt.length + 40) ∧
      outputList y.mem (y.regs out) = I.mfspOutput ∧
      y.regs out = I.wsBase + 2 * I.sigma ∧
      Fits w (y.regs out + I.mfspOutput.length) ∧
      (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + 2 * I.sigma) →
        ¬(I.wsBase + 2 * I.sigma ≤ a ∧ a ≤ I.wsBase + 2 * I.sigma + 3) →
        y.mem a = (Data.init I.encode : Data 20).mem a) := by
  obtain ⟨hval, hw⟩ := hfit
  obtain ⟨hpat_v, htxt_v⟩ := I.valid_iff.mp hval
  unfold mfspCode
  -- Step 1: Header setup (`14` instructions).
  have hm1 : (Data.init I.encode : Data 20).mem 1 = I.sigma := init_mem_sigma I
  have hm2 : (Data.init I.encode : Data 20).mem 2 = I.pat.length := init_mem_patLen I
  have hm3 : (Data.init I.encode : Data 20).mem 3 = I.txt.length := init_mem_txtLen I
  obtain ⟨x₁, hx₁_exec, hx₁_fix, hx₁_r0, hx₁_mem⟩ :
      ∃ x₁, ExecWithin w mfspHeaderCode (Data.init I.encode) x₁ 14 ∧
        MfspFixedRegs I x₁ ∧ x₁.regs rIdx = 0 ∧ x₁.mem = (Data.init I.encode : Data 20).mem := by
    apply WP.exists_execWithin
    unfold mfspHeaderCode
    wram_exec [hm1, hm2, hm3, hw.of_le (by omega : 4 ≤ _),
      hw.of_le (by omega : 4 + I.pat.length ≤ _),
      hw.of_le (by omega : 4 + I.pat.length + I.txt.length ≤ _),
      hw.of_le (by omega : 4 + I.pat.length + I.txt.length + I.sigma ≤ _),
      hw.of_le (by omega : 4 + I.pat.length + I.txt.length + I.sigma + I.sigma ≤ _)]
    refine ⟨?_, by simp +decide, by simp⟩
    exact ⟨by simp +decide, by simp +decide, by simp +decide, by simp +decide, by simp +decide,
      by simp +decide, by simp +decide, by simp +decide [BudgetInstance.wsBase_eq],
      by simp +decide [BudgetInstance.wsBase_eq], by simp +decide [BudgetInstance.wsBase_eq]; omega⟩
  -- Step 2: Zero `sup[0..σ)` and `cnt[0..σ)` (`7 * σ + 2` instructions).
  let P1 (k : ℕ) (s : Data 20) : Prop :=
    MfspFixedRegs I s ∧
    (∀ c < k, s.mem (I.wsBase + c) = 0 ∧ s.mem (I.wsBase + I.sigma + c) = 0) ∧
    (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + 2 * I.sigma) →
      s.mem a = (Data.init I.encode : Data 20).mem a)
  obtain ⟨x₂, hx₂_exec, hx₂_P, _⟩ := ExecWithin.loop_count
    (w := w) (N := I.sigma) (T := 5) (index := rIdx) (limit := sigma) (body := mfspZeroBody) P1
    (fun s hs ↦ hs.1.r_sigma)
    (fun s hs hlt ↦ by
      set j := s.regs rIdx with hj_eq
      have hfit_s : Fits w (I.wsBase + j) := hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega)
      have hfit_c : Fits w (I.wsBase + I.sigma + j) :=
        hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega)
      have hfit_j1 : Fits w (j + 1) := hw.of_le (by omega)
      apply WP.exists_execWithin
      unfold mfspZeroBody
      wram_exec [hs.1.r_supBase, hs.1.r_cntBase, hs.1.r_zero, hs.1.r_one, ← hj_eq,
        hfit_s, hfit_c, hfit_j1]
      refine ⟨⟨?_, ?_, ?_⟩, by simp +decide⟩
      · exact ((((hs.1.set_mid (by decide) (by decide) _).write _ _).set_mid (by decide)
          (by decide) _).write _ _).set_mid (by decide) (by decide) _
      · intro c hc
        simp only [Data.set_mem, Data.write_mem]
        by_cases hcj : c = j
        · subst hcj
          rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
          exact ⟨rfl, rfl⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hs.2.1 c (by omega)
      · intro a ha
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hs.2.2 a ha)
    (x := x₁) (by rw [hx₁_r0]; exact Nat.zero_le _)
    ⟨hx₁_fix, fun _ h ↦ absurd (by rwa [hx₁_r0] at h) (Nat.not_lt_zero _),
      fun _ _ ↦ by rw [hx₁_mem]⟩
  rw [hx₁_r0, Nat.sub_zero] at hx₂_exec
  -- Step 3: Compute `sup[c] = freq(P)(c)` (`1 + 9 * m + 2` instructions).
  let x₂' := x₂.set rIdx 0
  have hx₂'_exec : ExecWithin (B := .standard) w (ram[ rIdx ← #0 ]) x₂ x₂' 1 :=
    ExecWithin.const (hw.of_le (by omega))
  let P2 (k : ℕ) (s : Data 20) : Prop :=
    k ≤ I.pat.length ∧ MfspFixedRegs I s ∧
    (∀ c < I.sigma, s.mem (I.wsBase + c) = freq (I.pat.take k) c) ∧
    (∀ c < I.sigma, s.mem (I.wsBase + I.sigma + c) = 0) ∧
    (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + 2 * I.sigma) →
      s.mem a = (Data.init I.encode : Data 20).mem a)
  obtain ⟨x₃, hx₃_exec, hx₃_P, _⟩ := ExecWithin.loop_count
    (w := w) (N := I.pat.length) (T := 7) (index := rIdx) (limit := patLen)
    (body := mfspPatBody) P2
    (fun s hs ↦ hs.2.1.r_patLen)
    (fun s hs hlt ↦ by
      obtain ⟨hk_le, hfix_s, hsup_s, hcnt_s, hfr_s⟩ := hs
      set j := s.regs rIdx with hj_eq
      have hpat_s : Block.HoldsList 4 I.pat s.mem :=
        (init_holdsList_pat I).frame fun a ha1 ha2 ↦
          hfr_s a (by simp [BudgetInstance.wsBase_eq]; omega)
      have hread_j : s.mem (4 + j) = I.pat[j]'hlt := hpat_s.get j hlt
      set c := I.pat[j]'hlt
      have hc_lt : c < I.sigma := hpat_v c (List.getElem_mem _)
      have hread_sup : s.mem (I.wsBase + c) = freq (I.pat.take j) c := hsup_s c hc_lt
      have hfreq_le : freq (I.pat.take j) c ≤ j := (freq_le_length _ _).trans (by simp)
      apply WP.exists_execWithin
      unfold mfspPatBody
      wram_exec [hfix_s.r_patBase, hfix_s.r_supBase, hfix_s.r_one, ← hj_eq, hread_j, hread_sup,
        hw.of_le (by omega : 4 + j ≤ _),
        hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega : I.wsBase + c ≤ _),
        hw.of_le (by omega : freq (I.pat.take j) c + 1 ≤ _),
        hw.of_le (by omega : j + 1 ≤ _)]
      refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by simp +decide⟩
      · exact ((((((hfix_s.set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
          _).set_mid (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid
          (by decide) (by decide) _).write _ _).set_mid (by decide) (by decide) _
      · intro a ha
        have htake : I.pat.take (j + 1) = I.pat.take j ++ [c] :=
          List.take_succ_eq_append_getElem hlt
        rw [htake, freq_append, freq_cons, freq_nil, zero_add]
        simp only [Data.set_mem, Data.write_mem]
        by_cases hac : a = c
        · subst hac; rw [Function.update_self]; simp
        · rw [Function.update_of_ne (by omega), hsup_s a ha]
          have hne : (c = a) ↔ False := ⟨fun h ↦ hac h.symm, False.elim⟩
          simp [hne]
      · intro a ha
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hcnt_s a ha
      · intro a ha
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hfr_s a ha)
    (x := x₂') (by simp +decide [x₂'])
    ⟨Nat.zero_le _, hx₂_P.1.set_mid (by decide) (by decide) _,
      fun c hc ↦ by simpa [x₂'] using (hx₂_P.2.1 c hc).1,
      fun c hc ↦ by simpa [x₂'] using (hx₂_P.2.1 c hc).2,
      fun a ha ↦ hx₂_P.2.2 a ha⟩
  have hx₂'_r0 : x₂'.regs rIdx = 0 := by simp +decide [x₂']
  rw [hx₂'_r0, Nat.sub_zero] at hx₃_exec
  -- Step 4: Initialize two-pointer variables (`6` instructions).
  obtain ⟨x₄, hx₄_exec, hx₄_fix, hx₄_r, hx₄_l, hx₄_v, hx₄_bl, hx₄_bst, hx₄_br1, hx₄_mem⟩ :
      ∃ x₄, ExecWithin w mfspInitVarsCode x₃ x₄ 6 ∧
        MfspFixedRegs I x₄ ∧ x₄.regs rIdx = 0 ∧ x₄.regs lIdx = 0 ∧ x₄.regs viol = 0 ∧
        x₄.regs bestLen = 0 ∧ x₄.regs bestL = 0 ∧ x₄.regs bestR1 = 0 ∧ x₄.mem = x₃.mem := by
    apply WP.exists_execWithin
    unfold mfspInitVarsCode
    wram_exec [hw.of_le (by omega : 0 ≤ _)]
    refine ⟨?_, by simp +decide, by simp +decide, by simp +decide, by simp +decide,
      by simp +decide, by simp +decide, by simp⟩
    exact (((((hx₃_P.2.1.set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
      _).set_mid (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid (by decide)
      (by decide) _).set_mid (by decide) (by decide) _
  -- Step 5: Outer MFSP scan (`≤ 38 * n + 2` instructions via `ExecWithin.loop_potential`).
  let Inv (s : Data 20) : Prop :=
    ∃ hk : s.regs rIdx ≤ I.txt.length,
      let st := mfspLoop (freq I.pat) I.txt (s.regs rIdx) hk
      MfspFixedRegs I s ∧
      s.regs lIdx = st.left ∧ s.regs viol = st.viol ∧
      s.regs bestLen = st.bestLen ∧ s.regs bestL = st.bestStart ∧
      s.regs bestR1 = (if st.bestLen = 0 then 0 else st.bestEnd.toNat + 1) ∧
      (∀ c < I.sigma, s.mem (I.wsBase + c) = freq I.pat c) ∧
      (∀ c < I.sigma, s.mem (I.wsBase + I.sigma + c) = st.cnt c) ∧
      (∀ a, ¬(I.wsBase ≤ a ∧ a < I.wsBase + 2 * I.sigma) →
        s.mem a = (Data.init I.encode : Data 20).mem a)
  let Φ (s : Data 20) : ℕ :=
    23 * (I.txt.length - s.regs rIdx) + 15 * (I.txt.length - s.regs lIdx)
  obtain ⟨x₅, hx₅_exec, hx₅_inv, hx₅_stop⟩ := ExecWithin.loop_potential (w := w)
    (cond := Cond.lt rIdx txtLen)
    (body := ram[ ⟪mfspAddCode⟫; ⟪mfspShrinkCode⟫; ⟪mfspUpdateBestCode⟫ ])
    Inv Φ
    (fun s hs hc ↦ by
      obtain ⟨hk, hfix_s, hl_s, hv_s, hbl_s, hbst_s, hbr1_s, hsup_s, hcnt_s, hfr_s⟩ := hs
      set r := s.regs rIdx with hr_eq
      have hr_lt : r < I.txt.length := by simpa [Cond.holds_lt, hfix_s.r_txtLen] using hc
      set st := mfspLoop (freq I.pat) I.txt r hk with hst_def
      obtain ⟨hst_le, hst_cnt, hst_veq, hst_v0, hst_z, hst_pos⟩ :=
        mfspLoop_state_props I.txt I.pat r hk
      rw [← hst_def] at hst_le hst_cnt hst_veq hst_v0
      let c := I.txt[r]'hr_lt
      have hc_lt : c < I.sigma := htxt_v c (List.getElem_mem _)
      let st₁ := mfspAddChar (freq I.pat) st c
      have htxt_s : Block.HoldsList (4 + I.pat.length) I.txt s.mem :=
        (init_holdsList_txt I).frame fun a ha1 ha2 ↦
          hfr_s a (by simp [BudgetInstance.wsBase_eq]; omega)
      have hread_c : s.mem (4 + I.pat.length + r) = c := htxt_s.get r hr_lt
      have hread_cnt : s.mem (I.wsBase + I.sigma + c) = st.cnt c := hcnt_s c hc_lt
      have hread_sup : s.mem (I.wsBase + c) = freq I.pat c := hsup_s c hc_lt
      have hcnt_le : st.cnt c ≤ r := by
        rw [hst_cnt]
        exact (freq_le_length _ _).trans
          (by rw [subwordRange_length hst_le hk]; omega)
      have hcross_iff : st.cnt c = freq I.pat c ↔
          st.cnt c ≤ freq I.pat c ∧ freq I.pat c < st.cnt c + 1 := by omega
      -- Substep 5a: `mfspAddCode` (`≤ 12` instructions).
      obtain ⟨s₁, hs₁_exec, hs₁_fix, hs₁_r, hs₁_l, hs₁_v, hs₁_bl, hs₁_bst, hs₁_br1, hs₁_mem⟩ :
          ∃ s₁, ExecWithin w mfspAddCode s s₁ 12 ∧
            MfspFixedRegs I s₁ ∧
            s₁.regs rIdx = r ∧ s₁.regs lIdx = st₁.left ∧ s₁.regs viol = st₁.viol ∧
            s₁.regs bestLen = st₁.bestLen ∧ s₁.regs bestL = st₁.bestStart ∧
            s₁.regs bestR1 = (if st₁.bestLen = 0 then 0 else st₁.bestEnd.toNat + 1) ∧
            s₁.mem = Function.update s.mem (I.wsBase + I.sigma + c) (st.cnt c + 1) := by
        apply WP.exists_execWithin
        unfold mfspAddCode
        by_cases hcr : st.cnt c = freq I.pat c
        · wram_exec [hfix_s.r_txtBase, hfix_s.r_cntBase, hfix_s.r_supBase, hfix_s.r_one, ← hr_eq,
            hv_s, hst_v0, hread_c, hread_cnt, hread_sup, hcr,
            hw.of_le (by omega : 4 + I.pat.length + r ≤ _),
            hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega : I.wsBase + I.sigma + c ≤ _),
            hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega : I.wsBase + c ≤ _),
            hw.of_le (by omega : 1 ≤ _), hw.of_le (by omega : st.cnt c + 1 ≤ _)]
          refine ⟨?_, by simp +decide [r], by simp +decide [st₁, hl_s],
            by rw [mfspAddChar_viol, ite_eq_left (hcross_iff.mp hcr), hst_v0]; simp +decide,
            by simp +decide [st₁, hbl_s],
            by simp +decide [st₁, hbst_s],
            by simp +decide [st₁, hbr1_s], by simp [hcr]⟩
          exact (((((((((hfix_s.set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
            _).set_mid (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid
            (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid (by decide)
            (by decide) _).set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
            _).write _ _
        · wram_exec [hfix_s.r_txtBase, hfix_s.r_cntBase, hfix_s.r_supBase, hfix_s.r_one, ← hr_eq,
            hfix_s.r_zero, hv_s, hst_v0, hread_c, hread_cnt, hread_sup, hcr,
            hw.of_le (by omega : 4 + I.pat.length + r ≤ _),
            hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega : I.wsBase + I.sigma + c ≤ _),
            hw.of_le (by simp [BudgetInstance.wsBase_eq]; omega : I.wsBase + c ≤ _),
            hw.of_le (by omega : st.cnt c + 1 ≤ _)]
          have hncr : ¬(st.cnt c ≤ freq I.pat c ∧ freq I.pat c < st.cnt c + 1) :=
            fun h ↦ hcr (hcross_iff.mpr h)
          refine ⟨?_, by simp +decide [r], by simp +decide [st₁, hl_s],
            by rw [mfspAddChar_viol, ite_eq_right hncr, hst_v0]; simp +decide [hv_s, hst_v0],
            by simp +decide [st₁, hbl_s],
            by simp +decide [st₁, hbst_s],
            by simp +decide [st₁, hbr1_s], by simp⟩
          exact (((((((((hfix_s.set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
            _).set_mid (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid
            (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_zero).set_mid
            (by decide) (by decide) _).set_mid (by decide) (by decide) _).write _ _
      -- Substep 5b: `mfspShrinkCode` (`≤ 15 * (st₂.left - st₁.left) + 2` instructions).
      have hst₁_cnt : st₁.cnt = freq (subwordRange I.txt st₁.left (r + 1)) := by
        funext a
        simp only [st₁, mfspAddChar_cnt, mfspAddChar_left]
        rw [subwordRange_extend_right hst_le hr_lt, freq_append, freq_cons, freq_nil, zero_add]
        by_cases ha : a = c
        · rw [ha, Function.update_self, hst_cnt]; simp [c]
        · rw [Function.update_of_ne ha, hst_cnt]
          have hne : (c = a) ↔ False := ⟨fun h ↦ ha h.symm, False.elim⟩
          simp [c, hne]
      have hmemT : c ∈ I.txt.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      have hst₁_viol : st₁.viol = violCountOn I.txt.toFinset (freq I.pat) st₁.cnt := by
        simp only [st₁, mfspAddChar_viol, mfspAddChar_cnt]
        rw [hst_veq, violCountOn_update_inc (freq I.pat) st.cnt hmemT]
      obtain ⟨s₂, hs₂_exec, hle12, hle2r, hcnt2, hveq2, hv02, hbl2, hbst2, hbend2,
        hs₂_fix, hs₂_r, hs₂_l, hs₂_v, hs₂_bl, hs₂_bst, hs₂_br1, hs₂_sup, hs₂_cnt, hs₂_fr⟩ :=
        mfspShrinkCode_spec hval hr_lt hw st₁ s₁ (by simp only [st₁, mfspAddChar_left]; omega)
          hst₁_cnt hst₁_viol hs₁_fix hs₁_r hs₁_l hs₁_v hs₁_bl hs₁_bst hs₁_br1
          (fun a ha ↦ by rw [hs₁_mem, Function.update_of_ne (by omega)]; exact hsup_s a ha)
          (fun a ha ↦ by
            rw [hs₁_mem]
            simp only [st₁, mfspAddChar_cnt]
            by_cases hac : a = c
            · subst hac; simp
            · rw [Function.update_of_ne (by omega), Function.update_of_ne hac]; exact hcnt_s a ha)
          (fun a ha ↦ by rw [hs₁_mem, Function.update_of_ne (by omega)]; exact hfr_s a ha)
      set st₂ := mfspShrink (freq I.pat) I.txt r hr_lt st₁
      -- Substep 5c: `mfspUpdateBestCode` (`≤ 6` instructions).
      let stNext := mfspLoop (freq I.pat) I.txt (r + 1) (by omega)
      have hstNext_eq : stNext =
          if st₂.bestLen < r + 1 - st₂.left then
            { st₂ with bestLen := r + 1 - st₂.left, bestStart := st₂.left, bestEnd := (r : ℤ) }
          else st₂ := mfspLoop_succ (freq I.pat) I.txt r (by omega)
      obtain ⟨z, hz_exec, hz_fix, hz_r, hz_l, hz_v, hz_bl, hz_bst, hz_br1, hz_mem⟩ :
          ∃ z, ExecWithin w mfspUpdateBestCode s₂ z 6 ∧
            MfspFixedRegs I z ∧
            z.regs rIdx = r + 1 ∧ z.regs lIdx = stNext.left ∧ z.regs viol = stNext.viol ∧
            z.regs bestLen = stNext.bestLen ∧ z.regs bestL = stNext.bestStart ∧
            z.regs bestR1 = (if stNext.bestLen = 0 then 0 else stNext.bestEnd.toNat + 1) ∧
            z.mem = s₂.mem := by
        apply WP.exists_execWithin
        unfold mfspUpdateBestCode
        by_cases himp : st₂.bestLen < r + 1 - st₂.left
        · have hstN : stNext =
              { st₂ with
                bestLen := r + 1 - st₂.left, bestStart := st₂.left, bestEnd := (r : ℤ) } := by
            rw [hstNext_eq, ite_eq_left himp]
          wram_exec [hs₂_r, hs₂_fix.r_one, hs₂_l, hs₂_bl, himp,
            hw.of_le (by omega : r + 1 ≤ _), hw.of_le (by omega : r + 1 - st₂.left ≤ _)]
          have hnz_len : r + 1 - st₂.left ≠ 0 := by omega
          refine ⟨?_, by simp +decide, by rw [hstN]; simp +decide [hs₂_l],
            by rw [hstN]; simp +decide [hs₂_v, hv02],
            by rw [hstN]; simp +decide,
            by rw [hstN]; simp +decide,
            by rw [hstN]; simp +decide [hnz_len], by simp⟩
          exact ((((hs₂_fix.set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
            _).set_mid (by decide) (by decide) _).set_mid (by decide) (by decide) _).set_mid
            (by decide) (by decide) _
        · have hstN : stNext = st₂ := by rw [hstNext_eq, ite_eq_right himp]
          wram_exec [hs₂_r, hs₂_fix.r_one, hs₂_fix.r_zero, hs₂_l, hs₂_bl, himp,
            hw.of_le (by omega : r + 1 ≤ _), hw.of_le (by omega : r + 1 - st₂.left ≤ _)]
          refine ⟨?_, by simp +decide, by rw [hstN]; simp +decide [hs₂_l],
            by rw [hstN]; simp +decide [hs₂_v, hv02],
            by rw [hstN]; simp +decide [hs₂_bl],
            by rw [hstN]; simp +decide [hs₂_bst],
            by rw [hstN]; simp +decide [hs₂_br1], by simp⟩
          exact ((hs₂_fix.set_mid (by decide) (by decide) _).set_mid (by decide) (by decide)
            _).set_zero
      refine ⟨z, 12 + ((15 * (st₂.left - st₁.left) + 2) + 6),
        hs₁_exec.seq (hs₂_exec.seq hz_exec), ?_, ?_⟩
      · refine ⟨by rw [hz_r]; omega, ?_⟩
        dsimp only
        have hst_r1 : mfspLoop (freq I.pat) I.txt (z.regs rIdx) (by rw [hz_r]; omega) = stNext := by
          simp only [stNext, hz_r]
        rw [hst_r1]
        have hcnt_next : stNext.cnt = st₂.cnt := by rw [hstNext_eq]; split_ifs <;> rfl
        refine ⟨hz_fix, hz_l, hz_v, hz_bl, hz_bst, hz_br1,
          fun a ha ↦ by rw [hz_mem]; exact hs₂_sup a ha,
          fun a ha ↦ by rw [hz_mem, hcnt_next]; exact hs₂_cnt a ha,
          fun a ha ↦ by rw [hz_mem]; exact hs₂_fr a ha⟩
      · have hl_next : z.regs lIdx = st₂.left := by
          rw [hz_l, hstNext_eq]; split_ifs <;> rfl
        have hst1_l : st₁.left = st.left := mfspAddChar_left _ _ _
        have hst2_ge : st.left ≤ st₂.left := hst1_l ▸ hle12
        have hst2_le : st₂.left ≤ I.txt.length := by omega
        simp only [Φ, hz_r, hl_next, hl_s, ← hr_eq]
        omega)
    ⟨by rw [hx₄_r]; exact Nat.zero_le _, by
      have htake : I.pat.take I.pat.length = I.pat := List.take_of_length_le le_rfl
      have hst0 : mfspLoop (freq I.pat) I.txt (x₄.regs rIdx) (by rw [hx₄_r]; exact Nat.zero_le _) =
          mfspInit := by simp [hx₄_r]
      refine ⟨hx₄_fix, by simp [hx₄_l, hst0], by simp [hx₄_v, hst0], by simp [hx₄_bl, hst0],
        by simp [hx₄_bst, hst0], by simp [hx₄_br1, hst0],
        fun c hc ↦ by rw [hx₄_mem, hx₃_P.2.2.1 c hc, htake],
        fun c hc ↦ by rw [hx₄_mem, hx₃_P.2.2.2.1 c hc]; simp [hst0],
        fun a ha ↦ by rw [hx₄_mem]; exact hx₃_P.2.2.2.2 a ha⟩⟩
  obtain ⟨hx₅_le, hx₅_fix, hx₅_l, _, hx₅_bl, hx₅_bst, hx₅_br1, _, _, hx₅_fr⟩ := hx₅_inv
  have hx₅_req : x₅.regs rIdx = I.txt.length := by
    simp only [Cond.holds_lt, hx₅_fix.r_txtLen] at hx₅_stop
    omega
  have hst_final : mfspLoop (freq I.pat) I.txt (x₅.regs rIdx) hx₅_le = mfspRun I.txt I.pat := by
    rw [mfspRun_eq_mfspLoop]
    congr 1
  rw [hst_final] at hx₅_bl hx₅_bst hx₅_br1
  -- Step 6: Write output `[3, bestLen, bestL, bestR1]` (`8` instructions).
  set outBase := I.wsBase + 2 * I.sigma
  obtain ⟨y, hy_exec, hy_out, hy_m0, hy_m1, hy_m2, hy_m3, hy_fr⟩ :
      ∃ y, ExecWithin w mfspWriteOutCode x₅ y 8 ∧
        y.regs out = outBase ∧
        y.mem outBase = 3 ∧
        y.mem (outBase + 1) = (mfspRun I.txt I.pat).bestLen ∧
        y.mem (outBase + 2) = (mfspRun I.txt I.pat).bestStart ∧
        y.mem (outBase + 3) =
          (if (mfspRun I.txt I.pat).bestLen = 0 then 0
            else (mfspRun I.txt I.pat).bestEnd.toNat + 1) ∧
        ∀ a, ¬(outBase ≤ a ∧ a ≤ outBase + 3) → y.mem a = x₅.mem a := by
    apply WP.exists_execWithin
    unfold mfspWriteOutCode
    have hf1 : Fits w (I.wsBase + 2 * I.sigma + 1) :=
      hw.of_le (by simp only [BudgetInstance.wsBase_eq]; omega)
    have hf2 : Fits w (I.wsBase + 2 * I.sigma + 1 + 1) :=
      hw.of_le (by simp only [BudgetInstance.wsBase_eq]; omega)
    have hf3 : Fits w (I.wsBase + 2 * I.sigma + 1 + 1 + 1) :=
      hw.of_le (by simp only [BudgetInstance.wsBase_eq]; omega)
    wram_exec [hx₅_fix.r_out, hx₅_fix.r_one, hx₅_bl, hx₅_bst, hx₅_br1,
      hw.of_le (by omega : 3 ≤ _), hf1, hf2, hf3]
    refine ⟨by simp +decide [hx₅_fix.r_out, outBase], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Data.write_mem, Data.set_mem, outBase]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · simp only [Data.write_mem, Data.set_mem, outBase]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · simp only [Data.write_mem, Data.set_mem, outBase]
      rw [Function.update_of_ne (by omega),
        show I.wsBase + 2 * I.sigma + 2 = I.wsBase + 2 * I.sigma + 1 + 1 by omega,
        Function.update_self]
    · simp only [Data.write_mem, Data.set_mem, outBase]
      rw [show I.wsBase + 2 * I.sigma + 3 = I.wsBase + 2 * I.sigma + 1 + 1 + 1 by omega,
        Function.update_self]
    · intro a ha
      simp only [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hΦ₀ : Φ x₄ = 38 * I.txt.length := by
    simp only [Φ, hx₄_r, hx₄_l, Nat.sub_zero]; omega
  rw [hΦ₀] at hx₅_exec
  refine ⟨y,
    (hx₁_exec.seq (hx₂_exec.seq (hx₂'_exec.seq (hx₃_exec.seq (hx₄_exec.seq
      (hx₅_exec.seq hy_exec)))))).mono (by omega),
    ?_, hy_out,
    hw.of_le (by simp [hy_out, outBase, BudgetInstance.wsBase_eq, BudgetInstance.mfspOutput]),
    fun a ha1 ha2 ↦ (hy_fr a ha2).trans (hx₅_fr a ha1)⟩
  rw [hy_out, outputList_eq_iff]
  refine ⟨by simp [hy_m0, BudgetInstance.mfspOutput], ?_⟩
  intro ⟨j, hj⟩
  have hj3 : j < 3 := by simpa [BudgetInstance.mfspOutput] using hj
  change y.mem (outBase + 1 + j) = I.mfspOutput[j]
  unfold BudgetInstance.mfspOutput
  match j with
  | 0 => simpa using hy_m1
  | 1 => simpa [show outBase + 1 + 1 = outBase + 2 by omega] using hy_m2
  | 2 => simpa [show outBase + 1 + 2 = outBase + 3 by omega] using hy_m3

/-- **Theorem 4** (`thm:mfsp-time`, `main.tex:548-550`, general `O(m + n + σ)` Word-RAM bound):
`mfspProgram` computes `I.mfspOutput` in `≤ 7 * σ + 9 * m + 38 * n + 41` instructions. -/
theorem mfspProgram_computesListInTime_general :
    mfspProgram.ComputesListInTime
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 7 * I.sigma + 9 * I.pat.length + 38 * I.txt.length + 41)
      MfspFits
      BudgetInstance.mfspOutput := by
  refine Code.computesListInTime_program mfspCode out fun I w hfit _ ↦ ?_
  obtain ⟨y, hex, hout, _, hfit_out, _⟩ := mfspCode_exec I hfit
  exact ⟨y, hex, hout, hfit_out⟩

/-- **Theorem 4** (`thm:mfsp-time`, `main.tex:548-550`, `O(n + σ)` bound under `m ≤ n`):
`mfspProgram` computes `I.mfspOutput` in `≤ 47 * n + 7 * σ + 41` instructions whenever `m ≤ n`. -/
theorem mfspProgram_computesListInTime :
    mfspProgram.ComputesListInTime
      (fun _ I ↦ I.encode)
      (fun I _ ↦ 47 * I.txt.length + 7 * I.sigma + 41)
      (fun I w ↦ MfspFits I w ∧ I.pat.length ≤ I.txt.length)
      BudgetInstance.mfspOutput := by
  refine Code.computesListInTime_program mfspCode out fun I w ⟨hfit, hmn⟩ _ ↦ ?_
  obtain ⟨y, hex, hout, _, hfit_out, _⟩ := mfspCode_exec I hfit
  exact ⟨y, hex.mono (by omega), hout, hfit_out⟩

/-- Asymptotic `O(n + σ)` time bound of Theorem 4 (`thm:mfsp-time`). -/
theorem mfsp_time_isBigO :
    (fun p : ℕ × ℕ ↦ ((47 * p.1 + 7 * p.2 + 41 : ℕ) : ℝ))
      =O[Filter.principal {p : ℕ × ℕ | 1 ≤ p.1 + p.2}]
      (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ)) :=
  isBigO_linear_add fun _ ↦ le_rfl

/-- Asymptotic `O(σ)` working-space bound of Theorem 4 (`thm:mfsp-time`, `2 * σ` words). -/
theorem mfsp_space_isBigO :
    (fun σ : ℕ ↦ ((2 * σ : ℕ) : ℝ)) =O[⊤] (fun σ : ℕ ↦ (σ : ℝ)) :=
  isBigO_linear_mul (C := 2) fun _ ↦ le_rfl

end Papers.arxiv_2601_09577

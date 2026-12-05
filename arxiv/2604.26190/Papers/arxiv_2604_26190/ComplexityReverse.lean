module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Konstantinovsky, Gur Yaari,
   "Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings", arXiv:2604.26190,
   https://arxiv.org/abs/2604.26190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Footprint
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2604_26190.ComplexityDecompose
public import Papers.arxiv_2604_26190.Image

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.OutputLowerBound
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Flashback: Word-RAM Linear Time and Space for Reconstruction

This module formalizes the reconstruction half of Theorem 5.1 (`thm:time_reverse`, `thm:space`)
of Thomas Konstantinovsky and Gur Yaari, *Flashback: A Reversible Bilateral Run-Peeling
Decomposition of Strings* (`arXiv:2604.26190`), directly on the `Cslib.WordRAM` machine model.

## Main definitions

- `reverseCode`, `reverseProgram`: uniform 15-register two-pass, two-pointer iterative Word-RAM
  program implementing `Flashback-Reverse` (`ℱ⁻¹`, Algorithms 3 & 4) in `O(1)` auxiliary space
  beyond the input token stream and the output buffer.

## Main results

- `reverseCode_exec_of_nest`, `reverseCode_exec`: exact execution of `reverseCode` on any valid
  token sequence `T` whose nesting equals `sentinelWrap s`, in at most
  `11 * |encodeTokens T| + 7 * |s| + 22` word-RAM instructions (`≤ 40 * |s| + 66` for
  `T = decompose s`).
- `reverseProgram_computesListInTime`: **Theorem 5.1 (`thm:time_reverse`, upper bound)** —
  `reverseProgram` recovers `s` from `encodeTokens (decompose s)` in at most `40 * |s| + 67`
  word-RAM instructions at every fitting word width.
- `reverseProgram_computes_valid_reverse`: **Theorem 5.1 (`thm:time_reverse`, general valid
  sequences)** — on every valid token sequence `T` (`IsValidTokenSeq T`), `reverseProgram`
  computes `reverse T` in linear time.
- `reverseProgram_linear_space`: **Theorem 5.1 (`thm:space`, reconstruction)** — every run of
  `reverseProgram` has read and write footprints of cardinality `≤ 40 * |s| + 66` and modifies
  memory exclusively within its output buffer `[M + 2, M + 4 + |s|)`.
- `reverse_lowerBound`: **Theorem 5.1 (`thm:time_reverse`, `Ω(n)` lower bound)** — any Word-RAM
  program over any basis recovering `List.replicate n 1` (`n ≥ 2`) from its encoded Flashback
  decomposition takes at least `n - 1` instructions.
-/

public section

namespace Papers.arxiv_2604_26190

open Cslib.WordRAM

/-! ### Helper lemmas on `nest` and total symbol length -/

/-- Total number of symbols across a token sequence: `∑_{τ ∈ T} |τ.symbols|`. -/
@[expose] def totalSymbols {β : Type*} (T : List (BilateralToken β)) : ℕ :=
  (T.map fun τ => τ.symbols.length).sum

@[simp]
theorem totalSymbols_nil {β : Type*} : totalSymbols ([] : List (BilateralToken β)) = 0 := rfl

@[simp]
theorem totalSymbols_cons {β : Type*} (τ : BilateralToken β) (T : List (BilateralToken β)) :
    totalSymbols (τ :: T) = τ.symbols.length + totalSymbols T := rfl

private theorem nest_cons_eq {β : Type*} (τ : BilateralToken β) (T : List (BilateralToken β)) :
    nest (τ :: T) = τ.symbols.take τ.split ++ nest T ++ τ.symbols.drop τ.split := by
  cases T with
  | nil =>
    rw [nest_singleton, nest_nil, List.append_nil, List.take_append_drop]
  | cons τ' rest => rfl

private theorem length_nest_eq_totalSymbols {β : Type*} (T : List (BilateralToken β)) :
    (nest T).length = totalSymbols T := by
  induction T with
  | nil => rfl
  | cons τ rest ih =>
    rw [nest_cons_eq, totalSymbols_cons, List.length_append, List.length_append, ih,
      List.length_take, List.length_drop]
    omega

private theorem split_le_symbols_length_of_mem_decompose {α : Type*} [DecidableEq α]
    {s : List α} {τ : BilateralToken (SentinelChar α)} (hτ : τ ∈ decompose s) :
    τ.split ≤ τ.symbols.length :=
  split_le_symbols_length_of_mem_peel hτ

/-! ### Word-RAM two-pass, two-pointer reconstruction program (`ℱ⁻¹`) -/

/-- Output base address register (`7`) for `reverseCode` and `reverseProgram`. -/
abbrev ReverseReg.out : Fin 15 := 7

private abbrev zZero : Fin 15 := 0
private abbrev zOne : Fin 15 := 1
private abbrev zTwo : Fin 15 := 2
private abbrev zM : Fin 15 := 3
private abbrev zEndIdx : Fin 15 := 4
private abbrev zIdx : Fin 15 := 5
private abbrev zTotLen : Fin 15 := 6
private abbrev zBufBase : Fin 15 := ReverseReg.out
private abbrev zL : Fin 15 := 8
private abbrev zR : Fin 15 := 9
private abbrev zTLen : Fin 15 := 10
private abbrev zSplit : Fin 15 := 11
private abbrev zDst : Fin 15 := 12
private abbrev zCnt : Fin 15 := 13
private abbrev zVal : Fin 15 := 14

private def reverseSetup : Code .standard 15 :=
  ram[
    zZero ← #0;
    zOne ← #1;
    zTwo ← #2;
    zM ← *zZero;
    zEndIdx ← zM + zOne;
    zBufBase ← zM + zTwo;
    zIdx ← zOne;
    zTotLen ← zZero
  ]

private def pass1Body : Code .standard 15 :=
  ram[
    zTLen ← *zIdx;
    zTotLen ← zTotLen + zTLen;
    zIdx ← zIdx + zTLen;
    zIdx ← zIdx + zTwo
  ]

private def pass2Init : Code .standard 15 :=
  ram[
    zIdx ← zOne;
    zL ← zBufBase;
    zR ← zBufBase + zTotLen
  ]

private def copyBlockCode (dstReg limReg : Fin 15) : Code .standard 15 :=
  .seq (.op (.copy zCnt zZero))
    (.loop (.lt zCnt limReg)
      ram[ zVal ← *zIdx; *dstReg ← zVal;
           zIdx ← zIdx + zOne; dstReg ← dstReg + zOne; zCnt ← zCnt + zOne ])

private def pass2Hdr : Code .standard 15 :=
  ram[
    zTLen ← *zIdx;
    zIdx ← zIdx + zOne;
    zSplit ← *zIdx;
    zIdx ← zIdx + zOne
  ]

private def pass2BackPrep : Code .standard 15 :=
  ram[
    zTLen ← zTLen - zSplit;
    zR ← zR - zTLen;
    zDst ← zR
  ]

private def pass2Body : Code .standard 15 :=
  .seq pass2Hdr
    (.seq (copyBlockCode zL zSplit)
      (.seq pass2BackPrep (copyBlockCode zDst zTLen)))

private def pass3Init : Code .standard 15 :=
  ram[
    zTLen ← zTotLen - zTwo;
    *zBufBase ← zTLen;
    zDst ← zBufBase + zOne;
    zCnt ← zZero
  ]

private def pass3LoopBody : Code .standard 15 :=
  ram[
    zVal ← *zDst;
    zVal ← zVal - zTwo;
    *zDst ← zVal;
    zDst ← zDst + zOne;
    zCnt ← zCnt + zOne
  ]

private def pass3Decode : Code .standard 15 :=
  .seq pass3Init (.loop (.lt zCnt zTLen) pass3LoopBody)

/-- Structured 15-register two-pass, two-pointer iterative Word-RAM program implementing
`Flashback-Reverse` (`ℱ⁻¹`, Algorithms 3 & 4), writing the reconstructed string as a
length-prefixed array at `ReverseReg.out = |input| + 2`. -/
def reverseCode : Code .standard 15 :=
  .seq reverseSetup
    (.seq (.loop (.lt zIdx zEndIdx) pass1Body)
      (.seq pass2Init
        (.seq (.loop (.lt zIdx zEndIdx) pass2Body) pass3Decode)))

/-- Uniform `Basis.standard` Word-RAM program computing `ℱ⁻¹` on encoded token streams. -/
def reverseProgram : Program .standard 15 :=
  reverseCode.program ReverseReg.out

/-! ### Correctness, linear time, and linear space proofs for `reverseProgram` -/

private structure RevConst (M : ℕ) (x : Data 15) : Prop where
  zero_eq : x.regs zZero = 0
  one_eq : x.regs zOne = 1
  two_eq : x.regs zTwo = 2
  m_eq : x.regs zM = M
  end_eq : x.regs zEndIdx = M + 1
  buf_eq : x.regs zBufBase = M + 2

private theorem pass1Loop_spec {w M : ℕ}
    (T : List (BilateralToken (SentinelChar ℕ))) (idx totAcc : ℕ) (x : Data 15)
    (hc : RevConst M x)
    (hidx : x.regs zIdx = idx) (htot : x.regs zTotLen = totAcc)
    (hend : idx + (encodeTokens T).length = M + 1)
    (hblk : Block.HoldsList idx (encodeTokens T) x.mem)
    (hfit_end : Fits w (M + 1)) (hfit_tot : Fits w (totAcc + totalSymbols T)) :
    ∃ y, ExecWithin w (.loop (.lt zIdx zEndIdx) pass1Body) x y (3 * (encodeTokens T).length + 2) ∧
      RevConst M y ∧
      y.regs zIdx = M + 1 ∧
      y.regs zTotLen = totAcc + totalSymbols T ∧
      y.mem = x.mem := by
  induction T generalizing idx totAcc x with
  | nil =>
    simp only [encodeTokens_nil, List.length_nil, Nat.add_zero] at hend
    have hstop : ¬(Cond.lt zIdx zEndIdx).Holds x := by
      simp [Cond.holds_lt, hidx, hc.end_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hc, by omega, by simpa using htot, rfl⟩
  | cons τ rest ih =>
    rw [encodeTokens_cons] at hend hblk
    obtain ⟨hτ, hrest⟩ := Block.holdsList_append_iff.mp hblk
    have hlen_τ : (encodeToken τ).length = τ.symbols.length + 2 := length_encodeToken τ
    have hlt : idx < M + 1 := by simp [List.length_append, hlen_τ] at hend; omega
    have hcond : (Cond.lt zIdx zEndIdx).Holds x := by
      simp [Cond.holds_lt, hidx, hc.end_eq, hlt]
    have hmem_idx : x.mem idx = τ.symbols.length := by
      have hg := hτ.get 0 (by simp)
      simpa [encodeToken_getElem_zero] using hg
    have hf1 : Fits w (totAcc + τ.symbols.length) := hfit_tot.of_le (by simp)
    have hf2 : Fits w (idx + τ.symbols.length) := hfit_end.of_le (by
      simp [List.length_append, hlen_τ] at hend; omega)
    have hf3 : Fits w (idx + τ.symbols.length + 2) := hfit_end.of_le (by
      simp [List.length_append, hlen_τ] at hend; omega)
    have hstep : ∃ x₁, ExecWithin w pass1Body x x₁ 4 ∧
        RevConst M x₁ ∧
        x₁.regs zIdx = idx + (encodeToken τ).length ∧
        x₁.regs zTotLen = totAcc + τ.symbols.length ∧
        x₁.mem = x.mem := by
      refine WP.exists_execWithin ?_
      unfold pass1Body
      wram_exec [hidx, hmem_idx, htot, hc.two_eq, hf1, hf2, hf3]
      exact ⟨⟨by wram_simp [hc.zero_eq], by wram_simp [hc.one_eq], by wram_simp [hc.two_eq],
        by wram_simp [hc.m_eq], by wram_simp [hc.end_eq], by wram_simp [hc.buf_eq]⟩,
        by wram_simp [hlen_τ]; omega, by wram_simp, rfl⟩
    obtain ⟨x₁, e₁, hx₁_c, hx₁_idx, hx₁_tot, hx₁_mem⟩ := hstep
    obtain ⟨y, hy, hy_c, hy_idx, hy_tot, hy_mem⟩ :=
      ih (idx + (encodeToken τ).length) (totAcc + τ.symbols.length) x₁ hx₁_c hx₁_idx hx₁_tot
        (by simp [List.length_append] at hend; omega)
        (by rw [hx₁_mem]; exact hrest)
        (by simpa [totalSymbols_cons, Nat.add_assoc] using hfit_tot)
    have htime : 4 + (3 * (encodeTokens rest).length + 2) + 2 ≤
        3 * (encodeTokens (τ :: rest)).length + 2 := by
      simp [encodeTokens_cons, List.length_append, hlen_τ]
      omega
    exact ⟨y, (ExecWithin.loop_iter hcond e₁ hy).mono htime, hy_c, hy_idx,
      by rw [hy_tot, totalSymbols_cons]; omega, hy_mem.trans hx₁_mem⟩

private theorem copyBlock_spec {w M : ℕ} (dstReg limReg : Fin 15)
    (hdst_ne_cnt : dstReg ≠ zCnt) (hdst_ne_idx : dstReg ≠ zIdx) (hdst_ne_val : dstReg ≠ zVal)
    (hlim_ne_cnt : limReg ≠ zCnt) (hlim_ne_idx : limReg ≠ zIdx) (hlim_ne_val : limReg ≠ zVal)
    (hlim_ne_dst : limReg ≠ dstReg)
    (hdst_c : dstReg ≠ zZero ∧ dstReg ≠ zOne ∧ dstReg ≠ zTwo ∧ dstReg ≠ zM ∧
      dstReg ≠ zEndIdx ∧ dstReg ≠ zBufBase)
    (src dst : ℕ) (xs : List ℕ) (x : Data 15)
    (hc : RevConst M x)
    (hidx : x.regs zIdx = src) (hdst : x.regs dstReg = dst) (hlim : x.regs limReg = xs.length)
    (hsrc_blk : Block.HoldsList src xs x.mem)
    (hdisj : src + xs.length ≤ dst)
    (hfit_src : Fits w (src + xs.length)) (hfit_dst : Fits w (dst + xs.length)) :
    ∃ y, ExecWithin w (copyBlockCode dstReg limReg) x y (7 * xs.length + 3) ∧
      RevConst M y ∧
      y.regs zIdx = src + xs.length ∧
      y.regs dstReg = dst + xs.length ∧
      Block.HoldsList dst xs y.mem ∧
      (∀ a, (a < dst ∨ dst + xs.length ≤ a) → y.mem a = x.mem a) ∧
      (∀ r : Fin 15, r ≠ zIdx → r ≠ dstReg → r ≠ zCnt → r ≠ zVal → y.regs r = x.regs r) := by
  let x₀ := x.set zCnt 0
  have e₀ : ExecWithin (B := .standard) w (.op (.copy zCnt zZero)) x x₀ 1 := by
    simpa [x₀, hc.zero_eq] using
      (ExecWithin.copy (B := .standard) (w := w) (d := zCnt) (s := zZero) (x := x))
  let P : ℕ → Data 15 → Prop := fun k d =>
    k ≤ xs.length ∧
    RevConst M d ∧
    d.regs zIdx = src + k ∧
    d.regs dstReg = dst + k ∧
    d.regs limReg = xs.length ∧
    Block.HoldsList dst (xs.take k) d.mem ∧
    (∀ a, (a < dst ∨ dst + k ≤ a) → d.mem a = x.mem a) ∧
    (∀ r : Fin 15, r ≠ zIdx → r ≠ dstReg → r ≠ zCnt → r ≠ zVal → d.regs r = x.regs r)
  have hP0 : P (x₀.regs zCnt) x₀ := by
    have hc0 : x₀.regs zCnt = 0 := Data.set_regs_self x zCnt 0
    rw [hc0]
    refine ⟨Nat.zero_le _,
      ⟨(Data.set_regs_of_ne (by decide) _).trans hc.zero_eq,
       (Data.set_regs_of_ne (by decide) _).trans hc.one_eq,
       (Data.set_regs_of_ne (by decide) _).trans hc.two_eq,
       (Data.set_regs_of_ne (by decide) _).trans hc.m_eq,
       (Data.set_regs_of_ne (by decide) _).trans hc.end_eq,
       (Data.set_regs_of_ne (by decide) _).trans hc.buf_eq⟩,
      by simp [x₀, Data.set_regs_of_ne (by decide : zIdx ≠ zCnt), hidx],
      by simp [x₀, Data.set_regs_of_ne hdst_ne_cnt, hdst],
      (Data.set_regs_of_ne hlim_ne_cnt _).trans hlim,
      by simpa using Block.holdsList_nil dst x₀.mem,
      fun _ _ => rfl,
      fun r _ _ hrc _ => Data.set_regs_of_ne hrc _⟩
  have hloop := ExecWithin.loop_count (w := w) (N := xs.length) (T := 5)
    (index := zCnt) (limit := limReg)
    (body := ram[ zVal ← *zIdx; *dstReg ← zVal;
                  zIdx ← zIdx + zOne; dstReg ← dstReg + zOne; zCnt ← zCnt + zOne ])
    P (fun d hd => hd.2.2.2.2.1) (by
      intro d hd hlt
      rcases hd with ⟨hk, hdc, hdidx, hddst, hdlim, hdblk, hdframe, hdregs⟩
      set k := d.regs zCnt
      have hmem_src : d.mem (src + k) = xs[k]'hlt := by
        rw [hdframe (src + k) (Or.inl (by omega))]
        exact hsrc_blk.get k hlt
      have hf_s : Fits w (src + k + 1) := hfit_src.of_le (by omega)
      have hf_d : Fits w (dst + k + 1) := hfit_dst.of_le (by omega)
      have hf_k : Fits w (k + 1) := hfit_src.of_le (by omega)
      have hbody : ∃ z, ExecWithin w
          (ram[ zVal ← *zIdx; *dstReg ← zVal;
                zIdx ← zIdx + zOne; dstReg ← dstReg + zOne; zCnt ← zCnt + zOne ]) d z 5 ∧
          P (k + 1) z ∧ z.regs zCnt = k + 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [hdidx, hmem_src, hddst, hdc.one_eq, hf_s, hf_d, hf_k,
          hdst_ne_idx, hdst_ne_cnt, hdst_ne_val, hdst_c.1, hdst_c.2.1, hdst_c.2.2.1,
          hdst_c.2.2.2.1, hdst_c.2.2.2.2.1, hdst_c.2.2.2.2.2]
        refine ⟨⟨by omega,
          ⟨by wram_simp [hdc.zero_eq, hdst_c.1], by wram_simp [hdc.one_eq, hdst_c.2.1],
           by wram_simp [hdc.two_eq, hdst_c.2.2.1], by wram_simp [hdc.m_eq, hdst_c.2.2.2.1],
           by wram_simp [hdc.end_eq, hdst_c.2.2.2.2.1],
           by wram_simp [hdc.buf_eq, hdst_c.2.2.2.2.2]⟩,
          by wram_simp [hdst_ne_idx.symm]; omega,
          by wram_simp [hdst_ne_cnt]; omega,
          by wram_simp [hlim_ne_cnt, hlim_ne_idx, hlim_ne_val, hlim_ne_dst, hdlim],
          ?_, ?_, ?_⟩, by wram_simp [k]⟩
        · have htake : xs.take (k + 1) = xs.take k ++ [xs[k]'hlt] :=
            List.take_succ_eq_append_getElem hlt
          rw [htake]
          have ha := hdblk.append_one (xs[k]'hlt)
          have hlen_t : (xs.take k).length = k := by simp; omega
          rw [hlen_t] at ha
          exact ha.frame fun a _ _ => by rfl
        · intro a ha
          have hne : a ≠ dst + k := by omega
          wram_simp [hne]
          exact hdframe a (by omega)
        · intro r hr1 hr2 hr3 hr4
          wram_simp [hr1, hr2, hr3, hr4, hdregs r hr1 hr2 hr3 hr4]
      exact hbody) (by simp [x₀]) hP0
  obtain ⟨y, hy, hPn, _⟩ := hloop
  have hx0_cnt : x₀.regs zCnt = 0 := Data.set_regs_self x zCnt 0
  rw [hx0_cnt, Nat.sub_zero] at hy
  rcases hPn with ⟨_, hyc, hyidx, hydst, _, hyblk, hyframe, hyregs⟩
  rw [List.take_length] at hyblk
  unfold copyBlockCode
  exact ⟨y, (e₀.seq hy).mono (by omega), hyc, hyidx, hydst, hyblk, hyframe, hyregs⟩

private theorem pass2Loop_spec {w M : ℕ}
    (T : List (BilateralToken (SentinelChar ℕ))) (idx L R : ℕ) (x : Data 15)
    (hc : RevConst M x)
    (hvalid : ∀ τ ∈ T, τ.split ≤ τ.symbols.length)
    (hidx : x.regs zIdx = idx) (hL : x.regs zL = L) (hR : x.regs zR = R)
    (hend : idx + (encodeTokens T).length = M + 1)
    (hspan : L + totalSymbols T = R)
    (hdisj : M + 1 ≤ L)
    (hblk : Block.HoldsList idx (encodeTokens T) x.mem)
    (hfit_end : Fits w (M + 1)) (hfit_R : Fits w R) :
    ∃ y, ExecWithin w (.loop (.lt zIdx zEndIdx) pass2Body) x y
        (8 * (encodeTokens T).length + 2) ∧
      RevConst M y ∧
      Block.HoldsList L ((nest T).map encodeSymbol) y.mem ∧
      (∀ a, (a < L ∨ R ≤ a) → y.mem a = x.mem a) ∧
      y.regs zTotLen = x.regs zTotLen := by
  induction T generalizing idx L R x with
  | nil =>
    simp only [encodeTokens_nil, List.length_nil, Nat.add_zero] at hend
    have hstop : ¬(Cond.lt zIdx zEndIdx).Holds x := by
      simp [Cond.holds_lt, hidx, hc.end_eq]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hc,
      Block.holdsList_nil _ _, fun _ _ => rfl, rfl⟩
  | cons τ rest ih =>
    have hsp_le : τ.split ≤ τ.symbols.length := hvalid τ List.mem_cons_self
    have hvalid_rest : ∀ τ' ∈ rest, τ'.split ≤ τ'.symbols.length :=
      fun τ' hmem => hvalid τ' (List.mem_cons_of_mem τ hmem)
    rw [encodeTokens_cons] at hend hblk
    obtain ⟨hτ, hrest⟩ := Block.holdsList_append_iff.mp hblk
    have hlen_τ : (encodeToken τ).length = τ.symbols.length + 2 := length_encodeToken τ
    have hlt : idx < M + 1 := by simp [List.length_append, hlen_τ] at hend; omega
    have hcond : (Cond.lt zIdx zEndIdx).Holds x := by
      simp [Cond.holds_lt, hidx, hc.end_eq, hlt]
    have hmem0 : x.mem idx = τ.symbols.length := by
      simpa [encodeToken_getElem_zero] using hτ.get 0 (by simp)
    have hmem1 : x.mem (idx + 1) = τ.split := by
      simpa [encodeToken_getElem_one] using hτ.get 1 (by simp)
    have hsyms_blk : Block.HoldsList (idx + 2) (τ.symbols.map encodeSymbol) x.mem := by
      rw [encodeToken_eq_cons] at hτ
      have ⟨_, hτ1⟩ := Block.holdsList_cons_iff.mp hτ
      have ⟨_, hτ2⟩ := Block.holdsList_cons_iff.mp hτ1
      simpa [Nat.add_assoc] using hτ2
    have hsplit_list : τ.symbols.map encodeSymbol =
        (τ.symbols.take τ.split).map encodeSymbol ++ (τ.symbols.drop τ.split).map encodeSymbol := by
      rw [← List.map_append, List.take_append_drop]
    rw [hsplit_list] at hsyms_blk
    obtain ⟨hfront_blk, hback_blk⟩ := Block.holdsList_append_iff.mp hsyms_blk
    have hfront_len : ((τ.symbols.take τ.split).map encodeSymbol).length = τ.split := by
      simp; omega
    have hback_len : ((τ.symbols.drop τ.split).map encodeSymbol).length =
        τ.symbols.length - τ.split := by
      simp
    rw [hfront_len] at hback_blk
    have hf_i1 : Fits w (idx + 1) := hfit_end.of_le (by
      simp [List.length_append, hlen_τ] at hend; omega)
    have hf_i2 : Fits w (idx + 2) := hfit_end.of_le (by
      simp [List.length_append, hlen_τ] at hend; omega)
    have hhdr : ∃ x₁, ExecWithin w pass2Hdr x x₁ 4 ∧
        RevConst M x₁ ∧
        x₁.regs zIdx = idx + 2 ∧ x₁.regs zTLen = τ.symbols.length ∧
        x₁.regs zSplit = τ.split ∧ x₁.regs zL = L ∧ x₁.regs zR = R ∧
        x₁.regs zTotLen = x.regs zTotLen ∧ x₁.mem = x.mem := by
      refine WP.exists_execWithin ?_
      unfold pass2Hdr
      wram_exec [hidx, hmem0, hc.one_eq, hf_i1, hmem1, hf_i2]
      exact ⟨⟨by wram_simp [hc.zero_eq], by wram_simp [hc.one_eq], by wram_simp [hc.two_eq],
        by wram_simp [hc.m_eq], by wram_simp [hc.end_eq], by wram_simp [hc.buf_eq]⟩,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp [hL], by wram_simp [hR],
        by wram_simp, rfl⟩
    obtain ⟨x₁, e₁, hx₁_c, hx₁_idx, hx₁_tl, hx₁_sp, hx₁_L, hx₁_R, hx₁_tot, hx₁_mem⟩ := hhdr
    have hidx_bound : idx + 2 + τ.symbols.length ≤ M + 1 := by
      simp [List.length_append, hlen_τ] at hend; omega
    obtain ⟨x₂, e₂, hx₂_c, hx₂_idx, hx₂_L, hx₂_front, hx₂_frame, hx₂_regs⟩ :=
      copyBlock_spec zL zSplit (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (idx + 2) L ((τ.symbols.take τ.split).map encodeSymbol) x₁ hx₁_c
        hx₁_idx hx₁_L (by rw [hx₁_sp, hfront_len]) (by rw [hx₁_mem]; exact hfront_blk)
        (by rw [hfront_len]; omega)
        (hfit_end.of_le (by rw [hfront_len]; omega))
        (hfit_R.of_le (by rw [hfront_len]; simp [totalSymbols_cons] at hspan; omega))
    rw [hfront_len] at hx₂_idx hx₂_L hx₂_frame e₂
    have hx₂_tl : x₂.regs zTLen = τ.symbols.length :=
      (hx₂_regs zTLen (by decide) (by decide) (by decide) (by decide)).trans hx₁_tl
    have hx₂_sp : x₂.regs zSplit = τ.split :=
      (hx₂_regs zSplit (by decide) (by decide) (by decide) (by decide)).trans hx₁_sp
    have hx₂_R : x₂.regs zR = R :=
      (hx₂_regs zR (by decide) (by decide) (by decide) (by decide)).trans hx₁_R
    have hx₂_tot : x₂.regs zTotLen = x.regs zTotLen :=
      (hx₂_regs zTotLen (by decide) (by decide) (by decide) (by decide)).trans hx₁_tot
    set b := τ.symbols.length - τ.split
    have hf_b : Fits w b := hfit_R.of_le (by simp [totalSymbols_cons] at hspan; omega)
    have hf_Rb : Fits w (R - b) := hfit_R.of_le (by omega)
    have hprep : ∃ x₃, ExecWithin w pass2BackPrep x₂ x₃ 3 ∧
        RevConst M x₃ ∧
        x₃.regs zIdx = idx + 2 + τ.split ∧ x₃.regs zTLen = b ∧
        x₃.regs zR = R - b ∧ x₃.regs zDst = R - b ∧ x₃.regs zL = L + τ.split ∧
        x₃.regs zTotLen = x.regs zTotLen ∧ x₃.mem = x₂.mem := by
      refine WP.exists_execWithin ?_
      unfold pass2BackPrep
      wram_exec [hx₂_tl, hx₂_sp, hx₂_R, hf_b, hf_Rb]
      exact ⟨⟨by wram_simp [hx₂_c.zero_eq], by wram_simp [hx₂_c.one_eq],
        by wram_simp [hx₂_c.two_eq], by wram_simp [hx₂_c.m_eq],
        by wram_simp [hx₂_c.end_eq], by wram_simp [hx₂_c.buf_eq]⟩,
        by wram_simp [hx₂_idx], by wram_simp [b], by wram_simp [b], by wram_simp [b],
        by wram_simp [hx₂_L], by wram_simp [hx₂_tot], rfl⟩
    obtain ⟨x₃, e₃, hx₃_c, hx₃_idx, hx₃_tl, hx₃_R, hx₃_dst, hx₃_L, hx₃_tot, hx₃_mem⟩ := hprep
    have hx₃_back_src : Block.HoldsList (idx + 2 + τ.split)
        ((τ.symbols.drop τ.split).map encodeSymbol) x₃.mem := by
      rw [hx₃_mem]
      exact hback_blk.frame fun a ha1 ha2 => by
        rw [hx₂_frame a (Or.inl (by rw [hback_len] at ha2; omega)), hx₁_mem]
    obtain ⟨x₄, e₄, hx₄_c, hx₄_idx, _, hx₄_back, hx₄_frame, hx₄_regs⟩ :=
      copyBlock_spec zDst zTLen (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (idx + 2 + τ.split) (R - b) ((τ.symbols.drop τ.split).map encodeSymbol) x₃ hx₃_c
        hx₃_idx hx₃_dst (by rw [hx₃_tl, hback_len]) hx₃_back_src
        (by rw [hback_len]; simp [totalSymbols_cons] at hspan; omega)
        (hfit_end.of_le (by rw [hback_len]; omega))
        (hfit_R.of_le (by rw [hback_len]; simp [totalSymbols_cons] at hspan; omega))
    rw [hback_len] at hx₄_idx hx₄_frame e₄
    have hx₄_L : x₄.regs zL = L + τ.split :=
      (hx₄_regs zL (by decide) (by decide) (by decide) (by decide)).trans hx₃_L
    have hx₄_R : x₄.regs zR = R - b :=
      (hx₄_regs zR (by decide) (by decide) (by decide) (by decide)).trans hx₃_R
    have hx₄_tot : x₄.regs zTotLen = x.regs zTotLen :=
      (hx₄_regs zTotLen (by decide) (by decide) (by decide) (by decide)).trans hx₃_tot
    have hx₄_idx_eq : x₄.regs zIdx = idx + (encodeToken τ).length := by
      rw [hx₄_idx, hlen_τ]; omega
    have hx₄_rest_blk : Block.HoldsList (idx + (encodeToken τ).length)
        (encodeTokens rest) x₄.mem := by
      exact hrest.frame fun a ha1 ha2 => by
        have hlt_a : a < M + 1 := by simp [List.length_append] at hend; omega
        rw [hx₄_frame a (Or.inl (by simp [totalSymbols_cons] at hspan; omega)), hx₃_mem,
          hx₂_frame a (Or.inl (by omega)), hx₁_mem]
    have e_body : ExecWithin w pass2Body x x₄ (7 * τ.symbols.length + 13) := by
      unfold pass2Body
      exact (e₁.seq (e₂.seq (e₃.seq e₄))).mono (by omega)
    obtain ⟨y, hy, hy_c, hy_mid, hy_frame, hy_tot⟩ :=
      ih (idx + (encodeToken τ).length) (L + τ.split) (R - b) x₄ hx₄_c hvalid_rest
        hx₄_idx_eq hx₄_L hx₄_R
        (by simp [List.length_append] at hend; omega)
        (by simp [totalSymbols_cons] at hspan; omega)
        (by omega) hx₄_rest_blk (hfit_R.of_le (by omega))
    have hy_front : Block.HoldsList L ((τ.symbols.take τ.split).map encodeSymbol) y.mem :=
      hx₂_front.frame fun a ha1 ha2 => by
        rw [hfront_len] at ha2
        rw [hy_frame a (Or.inl (by omega)),
          hx₄_frame a (Or.inl (by simp [totalSymbols_cons] at hspan; omega)), hx₃_mem]
    have hy_back : Block.HoldsList (R - b) ((τ.symbols.drop τ.split).map encodeSymbol) y.mem :=
      hx₄_back.frame fun a ha1 ha2 => by
        rw [hback_len] at ha2
        rw [hy_frame a (Or.inr (by omega))]
    have hy_all : Block.HoldsList L ((nest (τ :: rest)).map encodeSymbol) y.mem := by
      rw [nest_cons_eq, List.map_append, List.map_append]
      have h12 : Block.HoldsList L
          ((τ.symbols.take τ.split).map encodeSymbol ++ (nest rest).map encodeSymbol) y.mem := by
        apply hy_front.append
        rw [hfront_len]
        exact hy_mid
      apply h12.append
      have hmid_len : ((τ.symbols.take τ.split).map encodeSymbol ++
          (nest rest).map encodeSymbol).length = τ.split + totalSymbols rest := by
        rw [List.length_append, hfront_len, List.length_map, length_nest_eq_totalSymbols]
      have hpos : L + (τ.split + totalSymbols rest) = R - b := by
        simp [totalSymbols_cons] at hspan; omega
      rw [hmid_len, hpos]
      exact hy_back
    have hy_out : ∀ a, (a < L ∨ R ≤ a) → y.mem a = x.mem a := by
      intro a ha
      rw [hy_frame a (by simp [totalSymbols_cons] at hspan; omega),
        hx₄_frame a (by simp [totalSymbols_cons] at hspan; omega), hx₃_mem,
        hx₂_frame a (by simp [totalSymbols_cons] at hspan; omega), hx₁_mem]
    have htime : (7 * τ.symbols.length + 13) + (8 * (encodeTokens rest).length + 2) + 2 ≤
        8 * (encodeTokens (τ :: rest)).length + 2 := by
      simp [encodeTokens_cons, List.length_append, hlen_τ]
      omega
    exact ⟨y, (ExecWithin.loop_iter hcond e_body hy).mono htime, hy_c, hy_all, hy_out,
      hy_tot.trans hx₄_tot⟩

private theorem pass3Decode_spec {w M : ℕ} (s : List ℕ) (x : Data 15)
    (hc : RevConst M x)
    (htot : x.regs zTotLen = s.length + 2)
    (hbuf : Block.HoldsList (M + 2) ((sentinelWrap s).map encodeSymbol) x.mem)
    (hfit_end : Fits w (M + 4 + s.length))
    (hfit_sym : ∀ a ∈ s, Fits w (a + 2)) :
    ∃ y, ExecWithin w pass3Decode x y (7 * s.length + 6) ∧
      y.regs ReverseReg.out = M + 2 ∧
      outputList y.mem (M + 2) = s ∧
      (∀ a, (a < M + 2 ∨ M + 4 + s.length ≤ a) → y.mem a = x.mem a) := by
  have hf_n : Fits w s.length := hfit_end.of_le (by omega)
  have hf_b1 : Fits w (M + 3) := hfit_end.of_le (by omega)
  have hinit : ∃ x₁, ExecWithin w pass3Init x x₁ 4 ∧
      RevConst M x₁ ∧
      x₁.regs zTLen = s.length ∧ x₁.regs zDst = M + 3 ∧ x₁.regs zCnt = 0 ∧
      x₁.mem (M + 2) = s.length ∧
      Block.HoldsList (M + 3) (s.map fun a => a + 2) x₁.mem ∧
      (∀ a, a ≠ M + 2 → x₁.mem a = x.mem a) := by
    refine WP.exists_execWithin ?_
    unfold pass3Init
    wram_exec [htot, hc.two_eq, hc.buf_eq, hc.one_eq, hc.zero_eq, hf_n, hf_b1]
    refine ⟨⟨by wram_simp [hc.zero_eq], by wram_simp [hc.one_eq], by wram_simp [hc.two_eq],
      by wram_simp [hc.m_eq], by wram_simp [hc.end_eq], by wram_simp [hc.buf_eq]⟩,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_, ?_⟩
    · have hsw : (sentinelWrap s).map encodeSymbol =
          0 :: (s.map (fun a => a + 2) ++ [1]) := by
        rw [sentinelWrap_eq_cons_append]
        simp [List.map_map, Function.comp_def]
      rw [hsw] at hbuf
      obtain ⟨_, htail⟩ := Block.holdsList_cons_iff.mp hbuf
      obtain ⟨hs_blk, _⟩ := Block.holdsList_append_iff.mp htail
      exact hs_blk.frame fun a ha1 ha2 => by wram_simp
    · intro a ha
      wram_simp [ha]
  obtain ⟨x₁, e₁, hx₁_c, hx₁_tl, hx₁_dst, hx₁_cnt, hx₁_hdr, hx₁_blk, hx₁_frame⟩ := hinit
  let P : ℕ → Data 15 → Prop := fun k d =>
    k ≤ s.length ∧
    RevConst M d ∧
    d.regs zTLen = s.length ∧
    d.regs zDst = M + 3 + k ∧
    d.mem (M + 2) = s.length ∧
    Block.HoldsList (M + 3) (s.take k) d.mem ∧
    Block.HoldsList (M + 3 + k) ((s.drop k).map fun a => a + 2) d.mem ∧
    (∀ a, (a < M + 2 ∨ M + 3 + k ≤ a) → d.mem a = x₁.mem a)
  have hP0 : P (x₁.regs zCnt) x₁ := by
    rw [hx₁_cnt]
    exact ⟨Nat.zero_le _, hx₁_c, hx₁_tl, by simpa using hx₁_dst, hx₁_hdr,
      by simpa using Block.holdsList_nil (M + 3) x₁.mem,
      by simpa using hx₁_blk, fun _ _ => rfl⟩
  have hloop := ExecWithin.loop_count (w := w) (N := s.length) (T := 5)
    (index := zCnt) (limit := zTLen) (body := pass3LoopBody)
    P (fun d hd => hd.2.2.1) (by
      intro d hd hlt
      rcases hd with ⟨hk, hdc, hdtl, hddst, hdhdr, hdtake, hddrop, hdframe⟩
      set k := d.regs zCnt
      have hdrop_cons : s.drop k = s[k]'hlt :: s.drop (k + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop_cons, List.map_cons] at hddrop
      obtain ⟨hmem_k, hdrop_tail⟩ := Block.holdsList_cons_iff.mp hddrop
      have hf_sk : Fits w (s[k]'hlt) := (hfit_sym _ (List.getElem_mem hlt)).of_le (by omega)
      have hf_d : Fits w (M + 3 + k + 1) := hfit_end.of_le (by omega)
      have hf_k : Fits w (k + 1) := hfit_end.of_le (by omega)
      have hbody : ∃ z, ExecWithin w pass3LoopBody d z 5 ∧
          P (k + 1) z ∧ z.regs zCnt = k + 1 := by
        refine WP.exists_execWithin ?_
        unfold pass3LoopBody
        wram_exec [hddst, hmem_k, hdc.two_eq, hdc.one_eq, hf_sk, hf_d, hf_k]
        refine ⟨⟨by omega,
          ⟨by wram_simp [hdc.zero_eq], by wram_simp [hdc.one_eq], by wram_simp [hdc.two_eq],
           by wram_simp [hdc.m_eq], by wram_simp [hdc.end_eq], by wram_simp [hdc.buf_eq]⟩,
          by wram_simp [hdtl], by wram_simp; omega, by wram_simp [hdhdr], ?_, ?_, ?_⟩,
          by wram_simp [k]⟩
        · rw [List.take_succ_eq_append_getElem hlt]
          have ha := hdtake.append_one (s[k]'hlt)
          have hlen_t : (s.take k).length = k := by simp; omega
          rw [hlen_t] at ha
          exact ha.frame fun a _ _ => by simp
        · exact hdrop_tail.frame fun a ha1 ha2 => by wram_simp
        · intro a ha
          have hne : a ≠ M + 3 + k := by omega
          wram_simp [hne]
          exact hdframe a (by omega)
      exact hbody) (by rw [hx₁_cnt]; exact Nat.zero_le _) hP0
  obtain ⟨y, hy, hPn, _⟩ := hloop
  rw [hx₁_cnt, Nat.sub_zero] at hy
  rcases hPn with ⟨_, hyc, _, _, hyhdr, hytake, _, hyframe⟩
  rw [List.take_length] at hytake
  unfold pass3Decode
  refine ⟨y, (e₁.seq hy).mono (by omega), hyc.buf_eq,
    outputList_eq_iff.mpr ⟨hyhdr, hytake⟩, fun a ha => ?_⟩
  rw [hyframe a (by omega), hx₁_frame a (by omega)]

/-- General execution specification for `reverseCode`: on any token sequence `T` with
`∀ τ ∈ T, τ.split ≤ τ.symbols.length` and `nest T = sentinelWrap s`, `reverseCode` recovers `s`
at `ReverseReg.out = |encodeTokens T| + 2` in at most
`11 * |encodeTokens T| + 7 * |s| + 21` instructions, modifying memory exclusively within
`[|encodeTokens T| + 2, |encodeTokens T| + 4 + |s|)`. -/
theorem reverseCode_exec_of_nest (T : List (BilateralToken (SentinelChar ℕ))) (s : List ℕ) {w : ℕ}
    (hvalid : ∀ τ ∈ T, τ.split ≤ τ.symbols.length)
    (hnest : nest T = sentinelWrap s)
    (hfit_end : Fits w ((encodeTokens T).length + 4 + s.length))
    (hfit_sym : ∀ a ∈ s, Fits w (a + 2)) :
    let M := (encodeTokens T).length
    ∃ y, ExecWithin w reverseCode (Data.init (encodeTokens T)) y (11 * M + 7 * s.length + 21) ∧
      outputList y.mem (y.regs ReverseReg.out) = s ∧
      y.regs ReverseReg.out = M + 2 ∧
      Fits w (y.regs ReverseReg.out + s.length) ∧
      (∀ a, (a < M + 2 ∨ M + 4 + s.length ≤ a) →
        y.mem a = (Data.init (encodeTokens T) : Data 15).mem a) := by
  intro M
  let x : Data 15 := Data.init (encodeTokens T)
  have hm0 : x.mem 0 = M := Data.init_mem_zero (encodeTokens T)
  have hblk : Block.HoldsList 1 (encodeTokens T) x.mem := Block.holdsList_init (encodeTokens T)
  have htot_eq : totalSymbols T = s.length + 2 := by
    rw [← length_nest_eq_totalSymbols, hnest, length_sentinelWrap]
  have hf_0 : Fits w 0 := hfit_end.of_le (by omega)
  have hf_1 : Fits w 1 := hfit_end.of_le (by omega)
  have hf_2 : Fits w 2 := hfit_end.of_le (by omega)
  have hf_m1 : Fits w (M + 1) := hfit_end.of_le (by omega)
  have hf_m2 : Fits w (M + 2) := hfit_end.of_le (by omega)
  have hsetup : ∃ x₁, ExecWithin w reverseSetup x x₁ 8 ∧
      RevConst M x₁ ∧ x₁.regs zIdx = 1 ∧ x₁.regs zTotLen = 0 ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold reverseSetup
    wram_exec [x, Data.init_regs, hm0, hf_0, hf_1, hf_2, hf_m1, hf_m2]
    exact ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩,
      by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₁, e₁, hx₁_c, hx₁_idx, hx₁_tot, hx₁_mem⟩ := hsetup
  obtain ⟨x₂, e₂, hx₂_c, _, hx₂_tot, hx₂_mem⟩ :=
    pass1Loop_spec T 1 0 x₁ hx₁_c hx₁_idx hx₁_tot (by omega) (by rw [hx₁_mem]; exact hblk)
      hf_m1 (hfit_end.of_le (by rw [htot_eq]; omega))
  rw [Nat.zero_add, htot_eq] at hx₂_tot
  have hf_R : Fits w (M + 2 + (s.length + 2)) := hfit_end.of_le (by omega)
  have hp2init : ∃ x₃, ExecWithin w pass2Init x₂ x₃ 3 ∧
      RevConst M x₃ ∧ x₃.regs zIdx = 1 ∧ x₃.regs zL = M + 2 ∧
      x₃.regs zR = M + 2 + (s.length + 2) ∧ x₃.regs zTotLen = s.length + 2 ∧
      x₃.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold pass2Init
    wram_exec [hx₂_c.one_eq, hx₂_c.buf_eq, hx₂_tot, hf_R]
    exact ⟨⟨by wram_simp [hx₂_c.zero_eq], by wram_simp [hx₂_c.one_eq],
      by wram_simp [hx₂_c.two_eq], by wram_simp [hx₂_c.m_eq],
      by wram_simp [hx₂_c.end_eq], by wram_simp [hx₂_c.buf_eq]⟩,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hx₂_tot],
      hx₂_mem.trans hx₁_mem⟩
  obtain ⟨x₃, e₃, hx₃_c, hx₃_idx, hx₃_L, hx₃_R, hx₃_tot, hx₃_mem⟩ := hp2init
  obtain ⟨x₄, e₄, hx₄_c, hx₄_buf, hx₄_frame, hx₄_tot⟩ :=
    pass2Loop_spec T 1 (M + 2) (M + 2 + (s.length + 2)) x₃ hx₃_c hvalid
      hx₃_idx hx₃_L hx₃_R (by omega) (by rw [htot_eq]) (by omega)
      (by rw [hx₃_mem]; exact hblk) hf_m1 hf_R
  rw [hnest] at hx₄_buf
  rw [hx₃_tot] at hx₄_tot
  obtain ⟨y, e₅, hy_out, hy_list, hy_frame⟩ :=
    pass3Decode_spec s x₄ hx₄_c hx₄_tot hx₄_buf hfit_end hfit_sym
  unfold reverseCode
  refine ⟨y, (e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅)))).mono (by omega),
    by rw [hy_out]; exact hy_list, hy_out, hfit_end.of_le (by omega), fun a ha => ?_⟩
  rw [hy_frame a ha, hx₄_frame a (by omega), hx₃_mem]

/-- Execution specification for `reverseCode` on `encodeTokens (decompose s)`: executes within
`40 * |s| + 65` word-RAM instructions and recovers `s`. -/
theorem reverseCode_exec (s : List ℕ) {w : ℕ}
    (hfit_addr : Fits w (4 * s.length + 8)) (hfit_sym : ∀ a ∈ s, Fits w (a + 2)) :
    let M := (encodeTokens (decompose s)).length
    ∃ y, ExecWithin w reverseCode (Data.init (encodeTokens (decompose s))) y (40 * s.length + 65) ∧
      outputList y.mem (y.regs ReverseReg.out) = s ∧
      y.regs ReverseReg.out = M + 2 ∧
      Fits w (y.regs ReverseReg.out + s.length) ∧
      (∀ a, (a < M + 2 ∨ M + 4 + s.length ≤ a) →
        y.mem a = (Data.init (encodeTokens (decompose s)) : Data 15).mem a) := by
  intro M
  have hM : M ≤ 3 * s.length + 4 := length_encodeTokens_decompose_le s
  obtain ⟨y, hex, hout, hy_out, hfit, hframe⟩ :=
    reverseCode_exec_of_nest (decompose s) s
      (fun _ hτ => split_le_symbols_length_of_mem_decompose hτ)
      (nest_decompose s) (hfit_addr.of_le (by omega)) hfit_sym
  exact ⟨y, hex.mono (by omega), hout, hy_out, hfit, hframe⟩

/-- **Theorem 5.1 (`thm:time_reverse`, linear upper bound)**:
`reverseProgram` recovers `s` from `encodeTokens (decompose s)` in at most `40 * |s| + 66`
word-RAM instructions at every word width `w` with `Fits w (4 * |s| + 8)` and
`∀ a ∈ s, Fits w (a + 2)`. -/
theorem reverseProgram_computesListInTime :
    reverseProgram.ComputesListInTime (fun _ (s : List ℕ) => encodeTokens (decompose s))
      (fun s _ => 40 * s.length + 66)
      (fun s w => Fits w (4 * s.length + 8) ∧ ∀ a ∈ s, Fits w (a + 2))
      (fun s => s) :=
  reverseCode.computesListInTime_program ReverseReg.out fun s _ hw _ => by
    obtain ⟨y, hexec, hout, _, hfit, _⟩ := reverseCode_exec s hw.1 hw.2
    exact ⟨y, hexec, hout, hfit⟩

/-- **Theorem 5.1 (`thm:time_reverse`, arbitrary valid token sequences)**:
for every valid token sequence `T` (`IsValidTokenSeq T`), `reverseProgram` computes `reverse T`
within `40 * |(reverse T)| + 66` word-RAM instructions at every fitting word width. -/
theorem reverseProgram_computes_valid_reverse (T : List (BilateralToken (SentinelChar ℕ))) {w : ℕ}
    (hT : IsValidTokenSeq T)
    (hfit_addr : Fits w (4 * (reverse T).length + 8))
    (hfit_sym : ∀ a ∈ reverse T, Fits w (a + 2)) :
    ∃ n, ExecutesList w reverseProgram (.init (encodeTokens T)) (reverse T) n ∧
      n ≤ 40 * (reverse T).length + 66 := by
  have hdec : decompose (reverse T) = T := decompose_reverse_of_isValidTokenSeq hT
  have hfit_in : InputFits w (encodeTokens (decompose (reverse T))) := by
    refine ⟨hfit_addr.of_le (by have := length_encodeTokens_decompose_le (reverse T); omega),
      fun x hx => ?_⟩
    rw [mem_encodeTokens_iff] at hx
    rcases hx with ⟨τ, hτ, hxτ⟩
    rw [mem_encodeToken_iff] at hxτ
    have hlen_le : τ.symbols.length ≤ (reverse T).length + 2 := by
      have hsum := sum_length_symbols_decompose (reverse T)
      have hmem : τ.symbols.length ≤
          ((decompose (reverse T)).map fun τ' => τ'.symbols.length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
      omega
    rcases hxτ with rfl | rfl | ⟨c, hc, rfl⟩
    · exact hfit_addr.of_le (by omega)
    · have hsp := split_le_symbols_length_of_mem_decompose hτ
      exact hfit_addr.of_le (by omega)
    · cases c with
      | left => exact hfit_addr.of_le (by rw [encodeSymbol_left]; omega)
      | right => exact hfit_addr.of_le (by rw [encodeSymbol_right]; omega)
      | sym a =>
        have hmem_wrap : SentinelChar.sym a ∈ sentinelWrap (reverse T) := by
          have hmulti := multiset_symbols_decompose (reverse T)
          have hin : SentinelChar.sym a ∈ (decompose (reverse T)).flatMap BilateralToken.symbols :=
            List.mem_flatMap.mpr ⟨τ, hτ, hc⟩
          have hin_m : SentinelChar.sym a ∈
              (((decompose (reverse T)).flatMap BilateralToken.symbols : List _) : Multiset _) :=
            Multiset.mem_coe.mpr hin
          rw [hmulti] at hin_m
          exact Multiset.mem_coe.mp hin_m
        have ha_mem : a ∈ reverse T := mem_sentinelWrap_sym_iff.mp hmem_wrap
        exact hfit_sym a ha_mem
  have hrun := reverseProgram_computesListInTime (reverse T) w ⟨hfit_addr, hfit_sym⟩ hfit_in
  dsimp only at hrun
  rwa [hdec] at hrun

/-- **Theorem 5.1 (`thm:space`, reconstruction)**:
every execution of `reverseProgram` on `encodeTokens (decompose s)` halts within `40 * |s| + 66`
instructions with read and write footprints of cardinality at most `40 * |s| + 65`, modifying
memory exclusively within its output buffer `[M + 2, M + 4 + |s|)` (`O(1)` auxiliary registers,
zero scratch memory). -/
theorem reverseProgram_linear_space (s : List ℕ) {w : ℕ}
    (hfit_addr : Fits w (4 * s.length + 8)) (hfit_sym : ∀ a ∈ s, Fits w (a + 2)) :
    let M := (encodeTokens (decompose s)).length
    ∃ (t : State 15) (m v : ℕ) (R W : Finset ℕ),
      Runs w reverseProgram (.init (encodeTokens (decompose s))) t m ∧
      step w reverseProgram t = .halt v ∧
      outputList t.data.mem v = s ∧
      m ≤ 40 * s.length + 65 ∧
      R.card ≤ 40 * s.length + 65 ∧
      W.card ≤ 40 * s.length + 65 ∧
      Modifies W (Data.init (encodeTokens (decompose s)) : Data 15).mem t.data.mem ∧
      (∀ a, (a < M + 2 ∨ M + 4 + s.length ≤ a) →
        t.data.mem a = (Data.init (encodeTokens (decompose s)) : Data 15).mem a) := by
  intro M
  obtain ⟨y, ⟨m, hm, he⟩, hout, _, _, hframe⟩ := reverseCode_exec s hfit_addr hfit_sym
  let t : State 15 := ⟨reverseCode.size, y⟩
  have hruns : Runs w reverseProgram (.init (encodeTokens (decompose s))) t m :=
    he.runs (pc := 0) (p := reverseProgram) (Program.Contains.self _).append_left
  have hhalt : step w reverseProgram t = .halt (y.regs ReverseReg.out) :=
    step_halt (by simp [reverseProgram, Code.program, t])
  obtain ⟨R, W, hR, hW, hmod, _⟩ := hruns.exists_footprints
  exact ⟨t, m, y.regs ReverseReg.out, R, W, hruns, hhalt, hout, hm, hR.trans hm, hW.trans hm,
    hmod, hframe⟩

/-- **Theorem 5.1 (`thm:time_reverse`, `Ω(n)` model-independent lower bound)**:
any Word-RAM program `p` over any basis `B` recovering `List.replicate n 1` (`n ≥ 2`) from
`encodeTokens (decompose (List.replicate n 1))` must execute at least `n - 1` instructions. -/
theorem reverse_lowerBound {B : Basis} {r w n steps : ℕ} {p : Program B r} (hn : 2 ≤ n)
    (h : ExecutesList w p (.init (encodeTokens (decompose (List.replicate n 1))))
      (List.replicate n 1) steps) :
    n - 1 ≤ steps := by
  have hne : List.replicate n 1 ≠ [] := by simp; omega
  have henc : encodeTokens (decompose (List.replicate n 1)) =
      [2, 1, 0, 1, n, 0] ++ List.replicate n 3 := by
    rw [decompose_of_ne_nil hne, peel_of_leadingRunLen_eq hne (by simp)]
    simp [encodeToken_eq_cons]
  rw [henc] at h
  obtain ⟨t, m, base, hr, _, hout, _, rfl⟩ := h
  have hblk := (outputList_eq_iff.mp hout).2
  let outSet : Finset ℕ := (Finset.range n).image (fun i => base + 1 + i)
  let S : Finset ℕ := outSet \ {2, 4}
  have hout_card : outSet.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hS_card : n - 2 ≤ S.card := by
    have hle : outSet.card ≤ S.card + ({2, 4} : Finset ℕ).card := by
      have hsub : outSet ⊆ S ∪ {2, 4} := by
        intro a ha
        by_cases h24 : a ∈ ({2, 4} : Finset ℕ)
        · exact Finset.mem_union_right _ h24
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h24⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h24 : ({2, 4} : Finset ℕ).card ≤ 2 := by decide
    omega
  have hchange : ∀ a ∈ S,
      t.data.mem a ≠
        (State.init ([2, 1, 0, 1, n, 0] ++ List.replicate n 3) : State r).data.mem a := by
    intro a ha
    rw [Finset.mem_sdiff] at ha
    obtain ⟨ha_out, ha_not⟩ := ha
    rw [Finset.mem_image] at ha_out
    rcases ha_out with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    have ht_eq : t.data.mem (base + 1 + i) = 1 := by
      have hg := hblk.get i (by simp; omega)
      simpa [List.getElem_replicate] using hg
    rw [ht_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not
    set addr := base + 1 + i
    have hpos : 1 ≤ addr := by omega
    let inp : List ℕ := [2, 1, 0, 1, n, 0] ++ List.replicate n 3
    have hinit_eq : (Data.init inp : Data r).mem addr = inp[addr - 1]?.getD 0 := by
      have hsucc := Data.init_mem_succ (r := r) inp (addr - 1)
      rwa [Nat.sub_add_cancel hpos] at hsucc
    change 1 ≠ (Data.init inp : Data r).mem addr
    rw [hinit_eq]
    by_cases hlt6 : addr - 1 < 6
    · have hget : inp[addr - 1]? = ([2, 1, 0, 1, n, 0] : List ℕ)[addr - 1]? := by
        exact List.getElem?_append_left (by simpa using hlt6)
      rw [hget]
      have : addr - 1 = 0 ∨ addr - 1 = 2 ∨ addr - 1 = 4 ∨ addr - 1 = 5 := by omega
      rcases this with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]; omega
      · simp [h]
    · by_cases hlt_all : addr - 1 < 6 + n
      · have hget : inp[addr - 1]? = (List.replicate n 3)[addr - 1 - 6]? := by
          simpa [inp] using List.getElem?_append_right (l₁ := [2, 1, 0, 1, n, 0])
            (l₂ := List.replicate n 3) (by simp; omega)
        rw [hget, List.getElem?_replicate]
        have hlt_n : addr - 1 - 6 < n := by omega
        simp [hlt_n]
      · have hnone : inp[addr - 1]? = none := List.getElem?_eq_none (by simp [inp]; omega)
        simp [hnone]
  have hle_m := hr.card_changed_le S hchange
  omega

end Papers.arxiv_2604_26190

end

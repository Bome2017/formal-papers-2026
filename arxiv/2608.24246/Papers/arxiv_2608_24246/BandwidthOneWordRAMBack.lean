module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Da-Jung Cho, Szilárd Zsolt Fazekas, Max
   Wiedenhöft, "Deterministic Bandwidth of Finite Languages", arXiv:2608.24246,
   https://arxiv.org/abs/2608.24246, DOI: https://doi.org/10.4204/EPTCS.451.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24246.BandwidthOneWordRAMFwd
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-! # Word RAM Verification of Phases 4–5 (Backward Layers and Canonical Letter Sets)

Step-counted correctness and frame-preservation proofs for Phases 4–5 (`codeBack`, `codeLetters`)
of `bandwidth1Decider`.

## Main results

* `codeBack_spec`: computes backward reachability layers `Back[t, q]` for `0 ≤ t ≤ N`.
* `codeLetters_spec`: computes canonical letter sets `A[i, a]` for `0 ≤ i < N`.
-/

public section

namespace Papers.arxiv_2608_24246

open Cslib.WordRAM BW1Reg

/-! ## Structured Word RAM Code for Phases 4–5 -/

/-- Phase 4 base initialization: copy `Acc[q]` into `Back[0, q]`. -/
@[expose] def codeBackInitQ : Code .standard 27 := ram[
  rAddr ← rBAcc + rQ;
  rVal ← *rAddr;
  rAddr ← rBBack + rQ;
  *rAddr ← rVal;
  rQ ← rQ + rOne
]

/-- Phase 4 inner symbol step: if `δ(q, a) = some q'` and `Back[t, q'] = 1`, set
`Back[t + 1, q] = 1`. -/
@[expose] def codeBackA : Code .standard 27 := ram[
  rAddr ← rRow2 + rA;
  rNxt ← *rAddr;
  if rNxt < rN then [
    rAddr ← rRow1 + rNxt;
    rVal ← *rAddr;
    if rVal = rOne then [
      rTmp ← rT + rOne;
      rTmp ← rTmp * rN;
      rAddr ← rBBack + rTmp;
      rAddr ← rAddr + rQ;
      *rAddr ← rOne
    ] else [
      rTmp ← rTmp
    ]
  ] else [
    rTmp ← rTmp
  ];
  rA ← rA + rOne
]

/-- Phase 4 state step: evaluate `Back[t + 1, q]` over all symbols `a < m`. -/
@[expose] def codeBackQ : Code .standard 27 := ram[
  rTmp ← rQ * rM;
  rRow2 ← rBDelta + rTmp;
  rA ← #0;
  while rA < rM do [ ⟪codeBackA⟫ ];
  rQ ← rQ + rOne
]

/-- Phase 4 layer step: compute `Back[t + 1, ·]` from `Back[t, ·]`. -/
@[expose] def codeBackT : Code .standard 27 := ram[
  rTmp ← rT * rN;
  rRow1 ← rBBack + rTmp;
  rQ ← #0;
  while rQ < rN do [ ⟪codeBackQ⟫ ];
  rT ← rT + rOne
]

/-- Phase 4: Compute backward reachability layers `Back[t, q]` for `0 ≤ t ≤ N`. -/
@[expose] def codeBack : Code .standard 27 := ram[
  rQ ← #0;
  while rQ < rN do [ ⟪codeBackInitQ⟫ ];
  rT ← #0;
  while rT < rMaxLen do [ ⟪codeBackT⟫ ]
]

/-- Phase 5 inner symbol step: if `δ(q, a) = some q'` and `Back[N - 1 - i, q'] = 1`, mark
`A[i, a] = 1`. -/
@[expose] def codeLettersA : Code .standard 27 := ram[
  rAddr ← rRow2 + rA;
  rNxt ← *rAddr;
  if rNxt < rN then [
    rAddr ← rRow1 + rNxt;
    rVal ← *rAddr;
    if rVal = rOne then [
      rTmp ← rT * rM;
      rAddr ← rBA + rTmp;
      rAddr ← rAddr + rA;
      *rAddr ← rOne
    ] else [
      rTmp ← rTmp
    ]
  ] else [
    rTmp ← rTmp
  ];
  rA ← rA + rOne
]

/-- Phase 5 state step: if `Fwd[i, q] = 1`, scan all symbols `a < m`. -/
@[expose] def codeLettersQ : Code .standard 27 := ram[
  rTmp ← rT * rN;
  rTmp ← rBFwd + rTmp;
  rAddr ← rTmp + rQ;
  rVal ← *rAddr;
  if rVal = rOne then [
    rTmp ← rQ * rM;
    rRow2 ← rBDelta + rTmp;
    rA ← #0;
    while rA < rM do [ ⟪codeLettersA⟫ ]
  ] else [
    rTmp ← rTmp
  ];
  rQ ← rQ + rOne
]

/-- Phase 5 position step: compute `A[i, ·]` from `Fwd[i, ·]` and `Back[N - 1 - i, ·]`. -/
@[expose] def codeLettersT : Code .standard 27 := ram[
  rTmp ← rMaxLen - rOne;
  rTmp ← rTmp - rT;
  rTmp ← rTmp * rN;
  rRow1 ← rBBack + rTmp;
  rQ ← #0;
  while rQ < rN do [ ⟪codeLettersQ⟫ ];
  rT ← rT + rOne
]

/-- Phase 5: Compute canonical letter sets `A[i, a]` for `0 ≤ i < N`, `0 ≤ a < m`. -/
@[expose] def codeLetters : Code .standard 27 := ram[
  rT ← #0;
  while rT < rMaxLen do [ ⟪codeLettersT⟫ ]
]

/-! ## Phase 4: `codeBack` -/

private theorem codeBackInit_loop_spec (x : FiniteDFAInput) {w N : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hQ₀ : y₀.regs rQ = 0) (hHW₀ : y₀.regs rHasWord = 1)
    (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w (.loop (.lt rQ rN) codeBackInitQ) y₀ y (x.numStates * 8 + 2) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem (bBack x.numStates x.numSymbols)
        (bBack x.numStates x.numSymbols + x.numStates) ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      BackLayerOk x y.mem 0 := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hnn : x.numStates ≤ x.numStates * x.numStates := Nat.le_mul_self x.numStates
  let Inv (q : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem (bBack x.numStates x.numSymbols)
      (bBack x.numStates x.numSymbols + x.numStates) ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ r : Fin x.numStates, r.val < q →
      Flag (y.mem (bBack x.numStates x.numSymbols + r.val)) (r ∈ x.toPartialDFA.accept))
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates) (T := 6)
    (index := rQ) (limit := rN) (body := codeBackInitQ) Inv
    (fun y hy ↦ hy.1.n)
    (fun y hy hq ↦ by
      obtain ⟨hreg, hwr, hHW, hML, hAns, hFl⟩ := hy
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr (by simp only [bBack_eq, bI_eq]; omega)
      have hacc_q : y.mem (bAcc + y.regs rQ) = if x.accept ⟨y.regs rQ, hq⟩ then 1 else 0 :=
        hin.acc ⟨y.regs rQ, hq⟩
      have hfit1 : Fits w (bAcc + y.regs rQ) := hw_exp.of_le (by simp only [bAcc_eq]; omega)
      have hfit2 : Fits w (bBack x.numStates x.numSymbols + y.regs rQ) :=
        hw_exp.of_le (by simp only [bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit3 : Fits w (y.regs rQ + 1) := hw_exp.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold codeBackInitQ
      wram_exec [hreg.one, hreg.acc, hreg.back, hacc_q]
      refine ⟨⟨(((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
        (by decide) _).write _ _).set_of_ge (by decide) _), ?_,
        by wram_simp [hHW], by wram_simp [hML], by wram_simp [hAns], ?_⟩, by wram_simp⟩
      · wram_simp [Data.write_mem]
        exact hwr.trans (MemOnlyWrites.update (by omega))
      · intro r hr
        wram_simp [Data.write_mem]
        by_cases hrq : r.val = y.regs rQ
        · have hreq : r = ⟨y.regs rQ, hq⟩ := Fin.ext hrq
          rw [hrq, Function.update_self, hreq]
          exact flag_congr (flag_of_bool (x.accept ⟨y.regs rQ, hq⟩))
            (FiniteDFAInput.toPartialDFA_accept x _).symm
        · rw [Function.update_of_ne (by omega)]
          exact hFl r (by omega))
    (x := y₀) (by omega)
    ⟨hreg₀, MemOnlyWrites.refl _ _ _, hHW₀, hML₀, hAns₀, fun _ hr ↦ by omega⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hHW, hML, hAns, hFl⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by simp only [hQ₀, Nat.sub_zero]; omega), hreg, hwr, hHW, hML, hAns,
    fun r ↦ ?_⟩
  simpa only [Nat.zero_mul, Nat.add_zero, backLayer_zero] using hFl r r.isLt

private theorem codeBackA_loop_spec (x : FiniteDFAInput) {w N t q : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t < N) (hq : q < x.numStates)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hback₀ : BackLayerOk x y₀.mem t)
    (hzero₀ : y₀.mem (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q) = 0)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = q) (hA₀ : y₀.regs rA = 0)
    (hR1₀ : y₀.regs rRow1 = bBack x.numStates x.numSymbols + t * x.numStates)
    (hR2₀ : y₀.regs rRow2 = bDelta x.numStates + q * x.numSymbols)
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w (.loop (.lt rA rM) codeBackA) y₀ y (x.numSymbols * 18 + 2) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem
        (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q)
        (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q + 1) ∧
      y.regs rT = t ∧ y.regs rQ = q ∧
      y.regs rRow1 = bBack x.numStates x.numSymbols + t * x.numStates ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      Flag (y.mem (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q))
        (⟨q, hq⟩ ∈ backLayer x.toPartialDFA (t + 1)) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hmn : x.numSymbols ≤ x.numStates * x.numSymbols := numSymbols_le_mul x
  have hmul1 : (t + 1) * x.numStates ≤ x.numStates * x.numStates :=
    Nat.mul_le_mul_right x.numStates (by omega)
  have hdst_lt : (t + 1) * x.numStates + q < x.numStates * x.numStates :=
    mul_add_lt_mul_of_lt (by omega) hq
  let Hit (a : ℕ) : Prop :=
    ∃ (a' : Fin x.numSymbols), a'.val < a ∧ ∃ q' : Fin x.numStates,
      x.step ⟨q, hq⟩ a' = some q' ∧ q' ∈ backLayer x.toPartialDFA t
  let Inv (a : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem
      (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q)
      (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q + 1) ∧
    y.regs rT = t ∧ y.regs rQ = q ∧
    y.regs rRow1 = bBack x.numStates x.numSymbols + t * x.numStates ∧
    y.regs rRow2 = bDelta x.numStates + q * x.numSymbols ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    Flag (y.mem (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q)) (Hit a)
  have hloop := ExecWithin.loop_count (w := w) (N := x.numSymbols) (T := 16)
    (index := rA) (limit := rM) (body := codeBackA) Inv
    (fun y hy ↦ hy.1.m)
    (fun y hy ha ↦ by
      obtain ⟨hreg, hwr, hT, hQ, hR1, hR2, hHW, hML, hAns, hFl⟩ := hy
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr (by simp only [bBack_eq, bI_eq]; omega)
      have hqm : q * x.numSymbols + y.regs rA < x.numStates * x.numSymbols :=
        mul_add_lt_mul_of_lt hq ha
      have hdel : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) =
          x.encodedStep ⟨q, hq⟩ ⟨y.regs rA, ha⟩ := hin.delta ⟨q, hq⟩ ⟨y.regs rA, ha⟩
      have hfit1 : Fits w (bDelta x.numStates + q * x.numSymbols + y.regs rA) :=
        hw_exp.of_le (by simp only [bDelta_eq]; omega)
      have hfitA : Fits w (y.regs rA + 1) := hw_exp.of_le (by omega)
      have hhit_no : (¬ ∃ q' : Fin x.numStates, x.step ⟨q, hq⟩ ⟨y.regs rA, ha⟩ = some q' ∧
          q' ∈ backLayer x.toPartialDFA t) → (Hit (y.regs rA) ↔ Hit (y.regs rA + 1)) := by
        intro hno
        constructor
        · rintro ⟨a', ha', q', hs', hb'⟩; exact ⟨a', by omega, q', hs', hb'⟩
        · rintro ⟨a', ha', q', hs', hb'⟩
          by_cases hae : a'.val = y.regs rA
          · have : a' = ⟨y.regs rA, ha⟩ := Fin.ext hae
            exact absurd ⟨q', this ▸ hs', hb'⟩ hno
          · exact ⟨a', by omega, q', hs', hb'⟩
      cases hs : x.step ⟨q, hq⟩ ⟨y.regs rA, ha⟩ with
      | none =>
        have hdel' : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) = x.numStates := by
          simpa [FiniteDFAInput.encodedStep_none hs] using hdel
        have hno : ¬ ∃ r : Fin x.numStates, x.step ⟨q, hq⟩ ⟨y.regs rA, ha⟩ = some r ∧
            r ∈ backLayer x.toPartialDFA t := by
          rintro ⟨r, hsr, -⟩; rw [hs] at hsr; cases hsr
        refine WP.exists_execWithin ?_
        unfold codeBackA
        wram_exec [hreg.one, hreg.n, hreg.back, hT, hQ, hR1, hR2, hdel']
        refine ⟨⟨((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _), hwr, by wram_simp [hT], by wram_simp [hQ],
          by wram_simp [hR1], by wram_simp [hR2], by wram_simp [hHW], by wram_simp [hML],
          by wram_simp [hAns], flag_congr hFl (hhit_no hno)⟩, by wram_simp⟩
      | some q' =>
        have hdel' : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) = q'.val := by
          simpa [FiniteDFAInput.encodedStep_some hs] using hdel
        have hq'lt : q'.val < x.numStates := q'.isLt
        have htn_lt : t * x.numStates + q'.val < (t + 1) * x.numStates := by
          rw [Nat.add_one_mul]; omega
        have htnq'_lt : t * x.numStates + q'.val < x.numStates * x.numStates :=
          mul_add_lt_mul_of_lt (by omega) hq'lt
        have hmem_back : y.mem (bBack x.numStates x.numSymbols + t * x.numStates + q'.val) =
            y₀.mem (bBack x.numStates x.numSymbols + t * x.numStates + q'.val) :=
          hwr _ (by omega)
        have hfit2 : Fits w (bBack x.numStates x.numSymbols + t * x.numStates + q'.val) :=
          hw_exp.of_le (by simp only [bBack_eq, bI_eq, bFwd_eq]; omega)
        by_cases hq'b : q' ∈ backLayer x.toPartialDFA t
        · have hval1 : y.mem (bBack x.numStates x.numSymbols + t * x.numStates + q'.val) = 1 := by
            rw [hmem_back]; exact flag_eq_one (hback₀ q') hq'b
          have hfit3 : Fits w (t + 1) := hw_exp.of_le (by omega)
          have hfit4 : Fits w ((t + 1) * x.numStates) := hw_exp.of_le (by omega)
          have hfit5 : Fits w (bBack x.numStates x.numSymbols + (t + 1) * x.numStates) :=
            hw_exp.of_le (by simp only [bBack_eq, bI_eq, bFwd_eq]; omega)
          have hfit6 : Fits w (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q) :=
            hw_exp.of_le (by simp only [bBack_eq, bI_eq, bFwd_eq]; omega)
          refine WP.exists_execWithin ?_
          unfold codeBackA
          wram_exec [hreg.one, hreg.n, hreg.back, hT, hQ, hR1, hR2, hdel', hval1]
          refine ⟨⟨((((((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).write _ _).set_of_ge
            (by decide) _), ?_, by wram_simp [hT], by wram_simp [hQ], by wram_simp [hR1],
            by wram_simp [hR2], by wram_simp [hHW], by wram_simp [hML], by wram_simp [hAns],
            ?_⟩, by wram_simp⟩
          · wram_simp [Data.write_mem]
            exact hwr.trans (MemOnlyWrites.update (by omega))
          · wram_simp [Data.write_mem, Function.update_self]
            exact flag_one_of (⟨⟨y.regs rA, ha⟩, Nat.lt_succ_self _, q', hs, hq'b⟩ :
              Hit (y.regs rA + 1))
        · have hval0 : y.mem (bBack x.numStates x.numSymbols + t * x.numStates + q'.val) = 0 := by
            rw [hmem_back]; exact flag_eq_zero (hback₀ q') hq'b
          have hno : ¬ ∃ r : Fin x.numStates, x.step ⟨q, hq⟩ ⟨y.regs rA, ha⟩ = some r ∧
              r ∈ backLayer x.toPartialDFA t := by
            rintro ⟨r, hsr, hrb⟩
            rw [hs, Option.some.injEq] at hsr
            exact hq'b (hsr ▸ hrb)
          refine WP.exists_execWithin ?_
          unfold codeBackA
          wram_exec [hreg.one, hreg.n, hreg.back, hT, hQ, hR1, hR2, hdel', hval0]
          refine ⟨⟨((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _), hwr, by wram_simp [hT], by wram_simp [hQ], by wram_simp [hR1],
            by wram_simp [hR2], by wram_simp [hHW], by wram_simp [hML], by wram_simp [hAns],
            flag_congr hFl (hhit_no hno)⟩, by wram_simp⟩)
    (x := y₀) (by omega)
    ⟨hreg₀, MemOnlyWrites.refl _ _ _, hT₀, hQ₀, hR1₀, hR2₀, hHW₀, hML₀, hAns₀,
      by rw [hzero₀]; exact flag_zero_of_not fun ⟨_, ha', _⟩ ↦ by omega⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, hQ, hR1, _, hHW, hML, hAns, hFl⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by simp only [hA₀, Nat.sub_zero]; omega), hreg, hwr, hT, hQ, hR1,
    hHW, hML, hAns, flag_congr hFl ?_⟩
  rw [backLayer_succ]
  constructor
  · rintro ⟨a', -, q', hs', hb'⟩
    exact ⟨a', q', by rw [FiniteDFAInput.toPartialDFA_step]; exact hs', hb'⟩
  · rintro ⟨a', q', hs', hb'⟩
    exact ⟨a', a'.isLt, q', by rw [← FiniteDFAInput.toPartialDFA_step]; exact hs', hb'⟩

private theorem codeBackQ_loop_spec (x : FiniteDFAInput) {w N t : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t < N)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hback₀ : BackLayerOk x y₀.mem t)
    (hzero₀ : ZeroOn y₀.mem (bBack x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bBack x.numStates x.numSymbols + (t + 2) * x.numStates))
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = 0)
    (hR1₀ : y₀.regs rRow1 = bBack x.numStates x.numSymbols + t * x.numStates)
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w (.loop (.lt rQ rN) codeBackQ) y₀ y
        (x.numStates * (x.numSymbols * 18 + 10) + 2) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem
        (bBack x.numStates x.numSymbols + (t + 1) * x.numStates)
        (bBack x.numStates x.numSymbols + (t + 2) * x.numStates) ∧
      y.regs rT = t ∧ y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      BackLayerOk x y.mem (t + 1) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hstep_row : (t + 1) * x.numStates + x.numStates = (t + 2) * x.numStates := by linarith
  let Inv (q : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem
      (bBack x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bBack x.numStates x.numSymbols + (t + 2) * x.numStates) ∧
    y.regs rT = t ∧ y.regs rRow1 = bBack x.numStates x.numSymbols + t * x.numStates ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ r : Fin x.numStates, r.val < q →
      Flag (y.mem (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
        (r ∈ backLayer x.toPartialDFA (t + 1))) ∧
    ZeroOn y.mem (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + q)
      (bBack x.numStates x.numSymbols + (t + 2) * x.numStates)
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates) (T := x.numSymbols * 18 + 8)
    (index := rQ) (limit := rN) (body := codeBackQ) Inv
    (fun y hy ↦ hy.1.n)
    (fun y hy hq ↦ by
      obtain ⟨hreg, hwr, hT, hR1, hHW, hML, hAns, hFl, hZero⟩ := hy
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr (by simp only [bBack_eq, bI_eq]; omega)
      have hback_t : BackLayerOk x y.mem t := by
        intro r
        have : t * x.numStates + r.val < (t + 1) * x.numStates := by
          rw [Nat.add_one_mul]; exact Nat.add_lt_add_left r.isLt _
        rw [hwr _ (by omega)]
        exact hback₀ r
      have hzq : y.mem (bBack x.numStates x.numSymbols + (t + 1) * x.numStates + y.regs rQ) = 0 :=
        hZero _ (by omega) (by omega)
      have hqm_le : y.regs rQ * x.numSymbols ≤ x.numStates * x.numSymbols :=
        Nat.mul_le_mul_right x.numSymbols (by omega)
      have hfit1 : Fits w (y.regs rQ * x.numSymbols) := hw_exp.of_le (by omega)
      have hfit2 : Fits w (bDelta x.numStates + y.regs rQ * x.numSymbols) :=
        hw_exp.of_le (by simp only [bDelta_eq]; omega)
      have hfit3 : Fits w (y.regs rQ + 1) := hw_exp.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold codeBackQ
      wram_exec [hreg.m, hreg.delta]
      have hspec := codeBackA_loop_spec x hw hN ht hq
        (y₀ := (((y.set rTmp (y.regs rQ * x.numSymbols)).set rRow2
          (bDelta x.numStates + y.regs rQ * x.numSymbols)).set rA 0))
        (((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _)
        hin hback_t hzq (by wram_simp [hT]) (by wram_simp) (by wram_simp)
        (by wram_simp [hR1]) (by wram_simp) (by wram_simp [hHW]) (by wram_simp [hML])
        (by wram_simp [hAns])
      obtain ⟨y₁, hy₁, hreg₁, hwr₁, hT₁, hQ₁, hR1₁, hHW₁, hML₁, hAns₁, hFlq⟩ := hspec
      refine WP.of_execWithin hy₁ ?_
      wram_exec [hreg₁.one, hQ₁]
      have hwr_wide : MemOnlyWrites y.mem y₁.mem
          (bBack x.numStates x.numSymbols + (t + 1) * x.numStates)
          (bBack x.numStates x.numSymbols + (t + 2) * x.numStates) :=
        hwr₁.mono (by omega) (by omega)
      refine ⟨⟨hreg₁.set_of_ge (by decide) _, hwr.trans hwr_wide, by wram_simp [hT₁],
        by wram_simp [hR1₁], by wram_simp [hHW₁], by wram_simp [hML₁], by wram_simp [hAns₁],
        ?_, ?_⟩, by wram_simp⟩
      · intro r hr
        by_cases hrq : r.val = y.regs rQ
        · have hreq : r = ⟨y.regs rQ, hq⟩ := Fin.ext hrq
          rw [hreq]; exact hFlq
        · rw [Data.set_mem_apply, hwr₁ _ (by omega)]
          exact hFl r (by omega)
      · intro a ha1 ha2
        rw [Data.set_mem_apply, hwr₁ a (by omega)]
        exact hZero a (by omega) ha2)
    (x := y₀) (by omega)
    ⟨hreg₀, MemOnlyWrites.refl _ _ _, hT₀, hR1₀, hHW₀, hML₀, hAns₀,
      fun _ hr ↦ by omega, by rw [hQ₀, Nat.add_zero]; exact hzero₀⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, _, hHW, hML, hAns, hFl, _⟩, _⟩ := hloop
  exact ⟨y, hexec.mono (by rw [hQ₀, Nat.sub_zero]), hreg, hwr, hT,
    hHW, hML, hAns, fun r ↦ hFl r r.isLt⟩

/-- Phase 4 specification (`codeBack`): computes backward reachability layers `Back[t, q]` for
`0 ≤ t ≤ N` within `n * 8 + N * (n * (m * 18 + 10) + 10) + 8` instructions, modifying only
`[bBack, bA)`. -/
theorem codeBack_spec (x : FiniteDFAInput) {w N : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols)) (hN : N < x.numStates)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hzero₀ : ZeroOn y₀.mem (bBack x.numStates x.numSymbols) (bA x.numStates x.numSymbols))
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w codeBack y₀ y
        (x.numStates * 8 + N * (x.numStates * (x.numSymbols * 18 + 10) + 10) + 8) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem (bBack x.numStates x.numSymbols) (bA x.numStates x.numSymbols) ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      (∀ t ≤ N, BackLayerOk x y.mem t) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  refine WP.exists_execWithin ?_
  unfold codeBack
  wram_exec
  have hinit := codeBackInit_loop_spec x hw (N := N) (y₀ := y₀.set rQ 0)
    (hreg₀.set_of_ge (by decide) _) hin₀ (by wram_simp) (by wram_simp [hHW₀])
    (by wram_simp [hML₀]) (by wram_simp [hAns₀])
  obtain ⟨y₁, hy₁, hreg₁, hwr₁, hHW₁, hML₁, hAns₁, hBack0⟩ := hinit
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  have hwr₁_wide : MemOnlyWrites y₀.mem y₁.mem
      (bBack x.numStates x.numSymbols) (bA x.numStates x.numSymbols) :=
    hwr₁.mono le_rfl (by have := Nat.le_mul_self x.numStates; simp only [bA_eq]; omega)
  have hZero₁ : ZeroOn y₁.mem (bBack x.numStates x.numSymbols + x.numStates)
      (bA x.numStates x.numSymbols) :=
    hwr₁.preserves_zeroOn (fun a h1 h2 ↦ hzero₀ a (by omega) h2) (Or.inr le_rfl)
  let Inv (t : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem (bBack x.numStates x.numSymbols) (bA x.numStates x.numSymbols) ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ t' ≤ t, BackLayerOk x y.mem t') ∧
    ZeroOn y.mem (bBack x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bA x.numStates x.numSymbols)
  have hloop := ExecWithin.loop_count (w := w) (N := N)
    (T := x.numStates * (x.numSymbols * 18 + 10) + 8)
    (index := rT) (limit := rMaxLen) (body := codeBackT) Inv
    (fun y hy ↦ hy.2.2.2.1)
    (fun y hy ht ↦ by
      obtain ⟨hreg, hwr, hHW, hML, hAns, hBacks, hZero⟩ := hy
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr (by simp only [bBack_eq, bI_eq]; omega)
      have hmul_le : y.regs rT * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have hmul2_le : (y.regs rT + 2) * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have hfit1 : Fits w (y.regs rT * x.numStates) := hw_exp.of_le (by omega)
      have hfit2 : Fits w (bBack x.numStates x.numSymbols + y.regs rT * x.numStates) :=
        hw_exp.of_le (by simp only [bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit3 : Fits w (y.regs rT + 1) := hw_exp.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold codeBackT
      wram_exec [hreg.n, hreg.back]
      have hspec := codeBackQ_loop_spec x hw hN ht
        (y₀ := (((y.set rTmp (y.regs rT * x.numStates)).set rRow1
          (bBack x.numStates x.numSymbols + y.regs rT * x.numStates)).set rQ 0))
        (((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _)
        hin (hBacks (y.regs rT) le_rfl)
        (fun a h1 h2 ↦ hZero a h1 (by simp only [bA_eq]; omega))
        (by wram_simp) (by wram_simp) (by wram_simp)
        (by wram_simp [hHW]) (by wram_simp [hML]) (by wram_simp [hAns])
      obtain ⟨y₃, hy₃, hreg₃, hwr₃, hT₃, hHW₃, hML₃, hAns₃, hBack_succ⟩ := hspec
      refine WP.of_execWithin hy₃ ?_
      wram_exec [hreg₃.one, hT₃]
      have hwr₃_wide : MemOnlyWrites y.mem y₃.mem
          (bBack x.numStates x.numSymbols) (bA x.numStates x.numSymbols) :=
        hwr₃.mono (by omega) (by simp only [bA_eq]; omega)
      refine ⟨⟨hreg₃.set_of_ge (by decide) _, hwr.trans hwr₃_wide,
        by wram_simp [hHW₃], by wram_simp [hML₃], by wram_simp [hAns₃], ?_, ?_⟩, by wram_simp⟩
      · intro t' ht'
        by_cases hteq : t' = y.regs rT + 1
        · subst hteq; exact hBack_succ
        · intro r
          have hlt : t' * x.numStates + r.val < (y.regs rT + 1) * x.numStates :=
            mul_add_lt_mul_of_lt (by omega) r.isLt
          rw [Data.set_mem_apply, hwr₃ _ (by omega)]
          exact hBacks t' (by omega) r
      · intro a ha1 ha2
        have hge : bBack x.numStates x.numSymbols + (y.regs rT + 2) * x.numStates ≤ a := by
          simpa only [show y.regs rT + 1 + 1 = y.regs rT + 2 by omega] using ha1
        rw [Data.set_mem_apply, hwr₃ a (by omega)]
        exact hZero a (by
          have : (y.regs rT + 1) * x.numStates ≤ (y.regs rT + 2) * x.numStates :=
            Nat.mul_le_mul_right x.numStates (by omega)
          omega) ha2)
    (x := y₁.set rT 0) (by wram_simp; exact Nat.zero_le _)
    ⟨hreg₁.set_of_ge (by decide) _, hwr₁_wide, by wram_simp [hHW₁], by wram_simp [hML₁],
      by wram_simp [hAns₁],
      fun t' ht' ↦ by
        have : t' = 0 := by wram_simp at ht'; omega
        subst this; exact hBack0,
      by
        have htr : (y₁.set rT 0).regs rT = 0 := by wram_simp
        rw [htr, Nat.zero_add, Nat.one_mul]
        exact hZero₁⟩
  obtain ⟨y, hy, ⟨hreg, hwr, hHW, hML, hAns, hBacks, _⟩, _⟩ := hloop
  refine WP.of_execWithin hy ?_
  refine ⟨?_, hreg, hwr, hHW, hML, hAns, hBacks⟩
  have htr : (y₁.set rT 0).regs rT = 0 := by wram_simp
  rw [htr, Nat.sub_zero]
  linarith

/-! ## Phase 5: `codeLetters` -/

private theorem codeLettersA_loop_spec (x : FiniteDFAInput) {w N i q : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (hi : i < N) (hq : q < x.numStates)
    (P0 : Fin x.numSymbols → Prop)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hback₀ : BackLayerOk x y₀.mem (N - 1 - i))
    (hT₀ : y₀.regs rT = i) (hQ₀ : y₀.regs rQ = q) (hA₀ : y₀.regs rA = 0)
    (hR1₀ : y₀.regs rRow1 = bBack x.numStates x.numSymbols + (N - 1 - i) * x.numStates)
    (hR2₀ : y₀.regs rRow2 = bDelta x.numStates + q * x.numSymbols)
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1)
    (hP0 : ∀ a : Fin x.numSymbols,
      Flag (y₀.mem (bA x.numStates x.numSymbols + i * x.numSymbols + a.val)) (P0 a)) :
    ∃ y, ExecWithin w (.loop (.lt rA rM) codeLettersA) y₀ y (x.numSymbols * 18 + 2) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem
        (bA x.numStates x.numSymbols + i * x.numSymbols)
        (bA x.numStates x.numSymbols + (i + 1) * x.numSymbols) ∧
      y.regs rT = i ∧ y.regs rQ = q ∧
      y.regs rRow1 = bBack x.numStates x.numSymbols + (N - 1 - i) * x.numStates ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      (∀ a : Fin x.numSymbols,
        Flag (y.mem (bA x.numStates x.numSymbols + i * x.numSymbols + a.val))
          (P0 a ∨ ∃ q' ∈ backLayer x.toPartialDFA (N - 1 - i), x.step ⟨q, hq⟩ a = some q')) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hmn : x.numSymbols ≤ x.numStates * x.numSymbols := numSymbols_le_mul x
  have him_le : i * x.numSymbols ≤ x.numStates * x.numSymbols :=
    Nat.mul_le_mul_right x.numSymbols (by omega)
  have hstep_m : i * x.numSymbols + x.numSymbols = (i + 1) * x.numSymbols :=
    (Nat.add_one_mul i _).symm
  let Inv (a : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem
      (bA x.numStates x.numSymbols + i * x.numSymbols)
      (bA x.numStates x.numSymbols + (i + 1) * x.numSymbols) ∧
    y.regs rT = i ∧ y.regs rQ = q ∧
    y.regs rRow1 = bBack x.numStates x.numSymbols + (N - 1 - i) * x.numStates ∧
    y.regs rRow2 = bDelta x.numStates + q * x.numSymbols ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ b : Fin x.numSymbols,
      Flag (y.mem (bA x.numStates x.numSymbols + i * x.numSymbols + b.val))
        (P0 b ∨ (b.val < a ∧
          ∃ q' ∈ backLayer x.toPartialDFA (N - 1 - i), x.step ⟨q, hq⟩ b = some q')))
  have hloop := ExecWithin.loop_count (w := w) (N := x.numSymbols) (T := 16)
    (index := rA) (limit := rM) (body := codeLettersA) Inv
    (fun y hy ↦ hy.1.m)
    (fun y hy ha ↦ by
      obtain ⟨hreg, hwr, hT, hQ, hR1, hR2, hHW, hML, hAns, hFl⟩ := hy
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr (by simp only [bA_eq, bBack_eq, bI_eq]; omega)
      have hback_i : BackLayerOk x y.mem (N - 1 - i) :=
        hback₀.of_memOnlyWrites (by omega) hwr (Or.inl (by omega))
      have hqm : q * x.numSymbols + y.regs rA < x.numStates * x.numSymbols :=
        mul_add_lt_mul_of_lt hq ha
      have hima : i * x.numSymbols + y.regs rA < x.numStates * x.numSymbols :=
        mul_add_lt_mul_of_lt (by omega) ha
      have hdel : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) =
          x.encodedStep ⟨q, hq⟩ ⟨y.regs rA, ha⟩ := hin.delta ⟨q, hq⟩ ⟨y.regs rA, ha⟩
      have hfit1 : Fits w (bDelta x.numStates + q * x.numSymbols + y.regs rA) :=
        hw_exp.of_le (by simp only [bDelta_eq]; omega)
      have hfitA : Fits w (y.regs rA + 1) := hw_exp.of_le (by omega)
      cases hs : x.step ⟨q, hq⟩ ⟨y.regs rA, ha⟩ with
      | none =>
        have hdel' : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) = x.numStates := by
          simpa [FiniteDFAInput.encodedStep_none hs] using hdel
        refine WP.exists_execWithin ?_
        unfold codeLettersA
        wram_exec [hreg.one, hreg.n, hreg.m, hreg.aBase, hT, hR1, hR2, hdel']
        refine ⟨⟨((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _), hwr, by wram_simp [hT], by wram_simp [hQ],
          by wram_simp [hR1], by wram_simp [hR2], by wram_simp [hHW], by wram_simp [hML],
          by wram_simp [hAns], fun b ↦ flag_congr (hFl b) ?_⟩, by wram_simp⟩
        constructor
        · rintro (hp | ⟨hb, hex⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨by omega, hex⟩
        · rintro (hp | ⟨hb, q', hqb, hsb⟩)
          · exact Or.inl hp
          · by_cases hba : b.val = y.regs rA
            · have : b = ⟨y.regs rA, ha⟩ := Fin.ext hba
              rw [this, hs] at hsb; cases hsb
            · exact Or.inr ⟨by omega, q', hqb, hsb⟩
      | some q' =>
        have hdel' : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) = q'.val := by
          simpa [FiniteDFAInput.encodedStep_some hs] using hdel
        have hq'lt : q'.val < x.numStates := q'.isLt
        have hbn_lt : (N - 1 - i) * x.numStates + q'.val < x.numStates * x.numStates :=
          mul_add_lt_mul_of_lt (by omega) hq'lt
        have hfit2 : Fits w (bBack x.numStates x.numSymbols + (N - 1 - i) * x.numStates + q'.val) :=
          hw_exp.of_le (by simp only [bBack_eq, bI_eq, bFwd_eq]; omega)
        by_cases hq'b : q' ∈ backLayer x.toPartialDFA (N - 1 - i)
        · have hval1 : y.mem (bBack x.numStates x.numSymbols +
              (N - 1 - i) * x.numStates + q'.val) = 1 := flag_eq_one (hback_i q') hq'b
          have hfit3 : Fits w (i * x.numSymbols) := hw_exp.of_le (by omega)
          have hfit4 : Fits w (bA x.numStates x.numSymbols + i * x.numSymbols) :=
            hw_exp.of_le (by simp only [bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
          have hfit5 : Fits w (bA x.numStates x.numSymbols + i * x.numSymbols + y.regs rA) :=
            hw_exp.of_le (by simp only [bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
          refine WP.exists_execWithin ?_
          unfold codeLettersA
          wram_exec [hreg.one, hreg.n, hreg.m, hreg.aBase, hT, hR1, hR2, hdel', hval1]
          refine ⟨⟨(((((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).write _ _).set_of_ge (by decide) _), ?_,
            by wram_simp [hT], by wram_simp [hQ], by wram_simp [hR1], by wram_simp [hR2],
            by wram_simp [hHW], by wram_simp [hML], by wram_simp [hAns], ?_⟩, by wram_simp⟩
          · wram_simp [Data.write_mem]
            exact hwr.trans (MemOnlyWrites.update (by omega))
          · intro b
            wram_simp [Data.write_mem]
            by_cases hba : b.val = y.regs rA
            · have hbeq : b = ⟨y.regs rA, ha⟩ := Fin.ext hba
              rw [hba, Function.update_self, hbeq]
              exact flag_one_of (Or.inr ⟨Nat.lt_succ_self _, q', hq'b, hs⟩)
            · rw [Function.update_of_ne (by omega)]
              refine flag_congr (hFl b) ⟨?_, ?_⟩
              · rintro (hp | ⟨hb, hex⟩)
                · exact Or.inl hp
                · exact Or.inr ⟨by omega, hex⟩
              · rintro (hp | ⟨hb, hex⟩)
                · exact Or.inl hp
                · exact Or.inr ⟨by omega, hex⟩
        · have hval0 : y.mem (bBack x.numStates x.numSymbols +
              (N - 1 - i) * x.numStates + q'.val) = 0 := flag_eq_zero (hback_i q') hq'b
          refine WP.exists_execWithin ?_
          unfold codeLettersA
          wram_exec [hreg.one, hreg.n, hreg.m, hreg.aBase, hT, hR1, hR2, hdel', hval0]
          refine ⟨⟨((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _), hwr, by wram_simp [hT], by wram_simp [hQ], by wram_simp [hR1],
            by wram_simp [hR2], by wram_simp [hHW], by wram_simp [hML], by wram_simp [hAns],
            fun b ↦ flag_congr (hFl b) ?_⟩, by wram_simp⟩
          constructor
          · rintro (hp | ⟨hb, hex⟩)
            · exact Or.inl hp
            · exact Or.inr ⟨by omega, hex⟩
          · rintro (hp | ⟨hb, r, hrb, hsr⟩)
            · exact Or.inl hp
            · by_cases hba : b.val = y.regs rA
              · have : b = ⟨y.regs rA, ha⟩ := Fin.ext hba
                rw [this, hs, Option.some.injEq] at hsr
                exact absurd (hsr ▸ hrb) hq'b
              · exact Or.inr ⟨by omega, r, hrb, hsr⟩)
    (x := y₀) (by omega)
    ⟨hreg₀, MemOnlyWrites.refl _ _ _, hT₀, hQ₀, hR1₀, hR2₀, hHW₀, hML₀, hAns₀,
      fun b ↦ flag_congr (hP0 b) ⟨Or.inl, fun h ↦ h.elim id fun ⟨hb, _⟩ ↦ by omega⟩⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, hQ, hR1, _, hHW, hML, hAns, hFl⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by simp only [hA₀, Nat.sub_zero]; omega), hreg, hwr, hT, hQ, hR1,
    hHW, hML, hAns, fun b ↦ flag_congr (hFl b) ?_⟩
  constructor
  · rintro (hp | ⟨-, hex⟩)
    · exact Or.inl hp
    · exact Or.inr hex
  · rintro (hp | hex)
    · exact Or.inl hp
    · exact Or.inr ⟨b.isLt, hex⟩

private theorem codeLettersQ_loop_spec (x : FiniteDFAInput) {w N i : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (hi : i < N)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hfwd₀ : FwdLayerOk x y₀.mem i) (hback₀ : BackLayerOk x y₀.mem (N - 1 - i))
    (hzero₀ : ZeroOn y₀.mem (bA x.numStates x.numSymbols + i * x.numSymbols)
      (bA x.numStates x.numSymbols + (i + 1) * x.numSymbols))
    (hT₀ : y₀.regs rT = i) (hQ₀ : y₀.regs rQ = 0)
    (hR1₀ : y₀.regs rRow1 = bBack x.numStates x.numSymbols + (N - 1 - i) * x.numStates)
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w (.loop (.lt rQ rN) codeLettersQ) y₀ y
        (x.numStates * (x.numSymbols * 18 + 16) + 2) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem
        (bA x.numStates x.numSymbols + i * x.numSymbols)
        (bA x.numStates x.numSymbols + (i + 1) * x.numSymbols) ∧
      y.regs rT = i ∧ y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      LetterRowOk x N y.mem i := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hstep_m : i * x.numSymbols + x.numSymbols = (i + 1) * x.numSymbols :=
    (Nat.add_one_mul i _).symm
  let Inv (q : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem
      (bA x.numStates x.numSymbols + i * x.numSymbols)
      (bA x.numStates x.numSymbols + (i + 1) * x.numSymbols) ∧
    y.regs rT = i ∧
    y.regs rRow1 = bBack x.numStates x.numSymbols + (N - 1 - i) * x.numStates ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ a : Fin x.numSymbols,
      Flag (y.mem (bA x.numStates x.numSymbols + i * x.numSymbols + a.val))
        (∃ p : Fin x.numStates, p.val < q ∧ p ∈ fwdLayer x.toPartialDFA i ∧
          ∃ q' ∈ backLayer x.toPartialDFA (N - 1 - i), x.step p a = some q'))
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates) (T := x.numSymbols * 18 + 14)
    (index := rQ) (limit := rN) (body := codeLettersQ) Inv
    (fun y hy ↦ hy.1.n)
    (fun y hy hq ↦ by
      obtain ⟨hreg, hwr, hT, hR1, hHW, hML, hAns, hFl⟩ := hy
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr (by simp only [bA_eq, bBack_eq, bI_eq]; omega)
      have hfwd_i : FwdLayerOk x y.mem i :=
        hfwd₀.of_memOnlyWrites (by omega) hwr (Or.inl (by simp only [bA_eq, bBack_eq]; omega))
      have hback_i : BackLayerOk x y.mem (N - 1 - i) :=
        hback₀.of_memOnlyWrites (by omega) hwr (Or.inl (by omega))
      have hin_le : i * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have hinq_lt : i * x.numStates + y.regs rQ < x.numStates * x.numStates :=
        mul_add_lt_mul_of_lt (by omega) hq
      have hqm_le : y.regs rQ * x.numSymbols ≤ x.numStates * x.numSymbols :=
        Nat.mul_le_mul_right x.numSymbols (by omega)
      have hfit1 : Fits w (i * x.numStates) := hw_exp.of_le (by omega)
      have hfit2 : Fits w (bFwd x.numStates x.numSymbols + i * x.numStates) :=
        hw_exp.of_le (by simp only [bFwd_eq]; omega)
      have hfit3 : Fits w (bFwd x.numStates x.numSymbols + i * x.numStates + y.regs rQ) :=
        hw_exp.of_le (by simp only [bFwd_eq]; omega)
      have hfit4 : Fits w (y.regs rQ * x.numSymbols) := hw_exp.of_le (by omega)
      have hfit5 : Fits w (bDelta x.numStates + y.regs rQ * x.numSymbols) :=
        hw_exp.of_le (by simp only [bDelta_eq]; omega)
      have hfit6 : Fits w (y.regs rQ + 1) := hw_exp.of_le (by omega)
      by_cases hqin : ⟨y.regs rQ, hq⟩ ∈ fwdLayer x.toPartialDFA i
      · have hval1 : y.mem (bFwd x.numStates x.numSymbols + i * x.numStates + y.regs rQ) = 1 :=
          flag_eq_one (hfwd_i ⟨y.regs rQ, hq⟩) hqin
        refine WP.exists_execWithin ?_
        unfold codeLettersQ
        wram_exec [hreg.one, hreg.n, hreg.m, hreg.fwd, hreg.delta, hT, hval1]
        have hspec := codeLettersA_loop_spec x hw hN hi hq
          (fun a ↦ ∃ p : Fin x.numStates, p.val < y.regs rQ ∧ p ∈ fwdLayer x.toPartialDFA i ∧
            ∃ q' ∈ backLayer x.toPartialDFA (N - 1 - i), x.step p a = some q')
          (y₀ := ((((((y.set rTmp (i * x.numStates)).set rTmp
            (bFwd x.numStates x.numSymbols + i * x.numStates)).set rAddr
            (bFwd x.numStates x.numSymbols + i * x.numStates + y.regs rQ)).set rVal 1).set rTmp
            (y.regs rQ * x.numSymbols)).set rRow2
            (bDelta x.numStates + y.regs rQ * x.numSymbols)).set rA 0)
          (((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _)
          hin hback_i (by wram_simp [hT]) (by wram_simp) (by wram_simp)
          (by wram_simp [hR1]) (by wram_simp) (by wram_simp [hHW]) (by wram_simp [hML])
          (by wram_simp [hAns]) hFl
        obtain ⟨y₁, hy₁, hreg₁, hwr₁, hT₁, hQ₁, hR1₁, hHW₁, hML₁, hAns₁, hFl₁⟩ := hspec
        refine WP.of_execWithin hy₁ ?_
        wram_exec [hreg₁.one, hQ₁]
        refine ⟨⟨hreg₁.set_of_ge (by decide) _, hwr.trans hwr₁, by wram_simp [hT₁],
          by wram_simp [hR1₁], by wram_simp [hHW₁], by wram_simp [hML₁], by wram_simp [hAns₁],
          fun a ↦ flag_congr (hFl₁ a) ?_⟩, by wram_simp⟩
        constructor
        · rintro (⟨p, hp, hpf, q', hqb, hs⟩ | ⟨q', hqb, hs⟩)
          · exact ⟨p, by omega, hpf, q', hqb, hs⟩
          · exact ⟨⟨y.regs rQ, hq⟩, Nat.lt_succ_self _, hqin, q', hqb, hs⟩
        · rintro ⟨p, hp, hpf, q', hqb, hs⟩
          by_cases hpq : p.val = y.regs rQ
          · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
            exact Or.inr ⟨q', hqb, this ▸ hs⟩
          · exact Or.inl ⟨p, by omega, hpf, q', hqb, hs⟩
      · have hval0 : y.mem (bFwd x.numStates x.numSymbols + i * x.numStates + y.regs rQ) = 0 :=
          flag_eq_zero (hfwd_i ⟨y.regs rQ, hq⟩) hqin
        refine WP.exists_execWithin ?_
        unfold codeLettersQ
        wram_exec [hreg.one, hreg.n, hreg.m, hreg.fwd, hreg.delta, hT, hval0]
        refine ⟨⟨((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _),
          hwr, by wram_simp [hT], by wram_simp [hR1], by wram_simp [hHW], by wram_simp [hML],
          by wram_simp [hAns], fun a ↦ flag_congr (hFl a) ?_⟩, by wram_simp⟩
        constructor
        · rintro ⟨p, hp, hpf, q', hqb, hs⟩; exact ⟨p, by omega, hpf, q', hqb, hs⟩
        · rintro ⟨p, hp, hpf, q', hqb, hs⟩
          by_cases hpq : p.val = y.regs rQ
          · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
            exact absurd (this ▸ hpf) hqin
          · exact ⟨p, by omega, hpf, q', hqb, hs⟩)
    (x := y₀) (by omega)
    ⟨hreg₀, MemOnlyWrites.refl _ _ _, hT₀, hR1₀, hHW₀, hML₀, hAns₀,
      fun a ↦ by
        rw [hzero₀ _ (by omega) (by have := a.isLt; omega)]
        exact flag_zero_of_not fun ⟨_, hp, _⟩ ↦ by omega⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, _, hHW, hML, hAns, hFl⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by rw [hQ₀, Nat.sub_zero]), hreg, hwr, hT,
    hHW, hML, hAns, fun a ↦ flag_congr (hFl a) ?_⟩
  rw [mem_maxLenLetters_layer_iff]
  constructor
  · rintro ⟨p, -, hpf, q', hqb, hs⟩
    exact ⟨p, hpf, q', hqb, by rw [FiniteDFAInput.toPartialDFA_step]; exact hs⟩
  · rintro ⟨p, hpf, q', hqb, hs⟩
    exact ⟨p, p.isLt, hpf, q', hqb, by rw [← FiniteDFAInput.toPartialDFA_step]; exact hs⟩

/-- Phase 5 specification (`codeLetters`): computes all canonical letter sets `A[i, a]` for
`0 ≤ i < N` within `N * (n * (m * 18 + 16) + 12) + 4` instructions, modifying only `[bA, bIn)`. -/
theorem codeLetters_spec (x : FiniteDFAInput) {w N : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols)) (hN : N < x.numStates)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hfwd₀ : ∀ t < x.numStates, FwdLayerOk x y₀.mem t)
    (hback₀ : ∀ t ≤ N, BackLayerOk x y₀.mem t)
    (hzero₀ : ZeroOn y₀.mem (bA x.numStates x.numSymbols) (bIn x.numStates x.numSymbols))
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w codeLetters y₀ y
        (N * (x.numStates * (x.numSymbols * 18 + 16) + 12) + 4) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem (bA x.numStates x.numSymbols) (bIn x.numStates x.numSymbols) ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      (∀ i < N, LetterRowOk x N y.mem i) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  refine WP.exists_execWithin ?_
  unfold codeLetters
  wram_exec
  let Inv (i : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem (bA x.numStates x.numSymbols) (bIn x.numStates x.numSymbols) ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ i' < i, LetterRowOk x N y.mem i') ∧
    ZeroOn y.mem (bA x.numStates x.numSymbols + i * x.numSymbols) (bIn x.numStates x.numSymbols)
  have hloop := ExecWithin.loop_count (w := w) (N := N)
    (T := x.numStates * (x.numSymbols * 18 + 16) + 10)
    (index := rT) (limit := rMaxLen) (body := codeLettersT) Inv
    (fun y hy ↦ hy.2.2.2.1)
    (fun y hy hi ↦ by
      obtain ⟨hreg, hwr, hHW, hML, hAns, hLs, hZero⟩ := hy
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr (by simp only [bA_eq, bBack_eq, bI_eq]; omega)
      have hfwd_i : FwdLayerOk x y.mem (y.regs rT) :=
        (hfwd₀ (y.regs rT) (by omega)).of_memOnlyWrites (by omega) hwr
          (Or.inl (by simp only [bA_eq, bBack_eq]; omega))
      have hback_i : BackLayerOk x y.mem (N - 1 - y.regs rT) :=
        (hback₀ (N - 1 - y.regs rT) (by omega)).of_memOnlyWrites (by omega) hwr (Or.inl le_rfl)
      have hbn_le : (N - 1 - y.regs rT) * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have him1_le : (y.regs rT + 1) * x.numSymbols ≤ x.numStates * x.numSymbols :=
        Nat.mul_le_mul_right x.numSymbols (by omega)
      have hfit1 : Fits w (N - 1) := hw_exp.of_le (by omega)
      have hfit2 : Fits w (N - 1 - y.regs rT) := hw_exp.of_le (by omega)
      have hfit3 : Fits w ((N - 1 - y.regs rT) * x.numStates) := hw_exp.of_le (by omega)
      have hfit4 : Fits w (bBack x.numStates x.numSymbols + (N - 1 - y.regs rT) * x.numStates) :=
        hw_exp.of_le (by simp only [bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit5 : Fits w (y.regs rT + 1) := hw_exp.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold codeLettersT
      wram_exec [hreg.one, hreg.n, hreg.back, hML]
      have hspec := codeLettersQ_loop_spec x hw hN hi
        (y₀ := (((((y.set rTmp (N - 1)).set rTmp (N - 1 - y.regs rT)).set rTmp
          ((N - 1 - y.regs rT) * x.numStates)).set rRow1
          (bBack x.numStates x.numSymbols + (N - 1 - y.regs rT) * x.numStates)).set rQ 0))
        (((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _)
        hin hfwd_i hback_i
        (fun a h1 h2 ↦ hZero a h1 (by simp only [bIn_eq]; omega))
        (by wram_simp) (by wram_simp) (by wram_simp)
        (by wram_simp [hHW]) (by wram_simp [hML]) (by wram_simp [hAns])
      obtain ⟨y₂, hy₂, hreg₂, hwr₂, hT₂, hHW₂, hML₂, hAns₂, hRow⟩ := hspec
      refine WP.of_execWithin hy₂ ?_
      wram_exec [hreg₂.one, hT₂]
      have hwr₂_wide : MemOnlyWrites y.mem y₂.mem
          (bA x.numStates x.numSymbols) (bIn x.numStates x.numSymbols) :=
        hwr₂.mono (by omega) (by simp only [bIn_eq]; omega)
      refine ⟨⟨hreg₂.set_of_ge (by decide) _, hwr.trans hwr₂_wide,
        by wram_simp [hHW₂], by wram_simp [hML₂], by wram_simp [hAns₂], ?_, ?_⟩, by wram_simp⟩
      · intro i' hi'
        by_cases hieq : i' = y.regs rT
        · subst hieq; exact hRow
        · intro a
          have hlt : i' * x.numSymbols + a.val < y.regs rT * x.numSymbols :=
            mul_add_lt_mul_of_lt (by omega) a.isLt
          rw [Data.set_mem_apply, hwr₂ _ (by omega)]
          exact hLs i' (by omega) a
      · intro a ha1 ha2
        rw [Data.set_mem_apply, hwr₂ a (by omega)]
        exact hZero a (by
          have : y.regs rT * x.numSymbols ≤ (y.regs rT + 1) * x.numSymbols :=
            Nat.mul_le_mul_right x.numSymbols (by omega)
          omega) ha2)
    (x := y₀.set rT 0) (by wram_simp; exact Nat.zero_le _)
    ⟨hreg₀.set_of_ge (by decide) _, MemOnlyWrites.refl _ _ _, by wram_simp [hHW₀],
      by wram_simp [hML₀], by wram_simp [hAns₀],
      fun _ hi' ↦ by wram_simp at hi',
      by
        have htr : (y₀.set rT 0).regs rT = 0 := by wram_simp
        rw [htr, Nat.zero_mul, Nat.add_zero]
        exact hzero₀⟩
  obtain ⟨y, hy, ⟨hreg, hwr, hHW, hML, hAns, hLs, _⟩, _⟩ := hloop
  refine WP.of_execWithin hy ?_
  refine ⟨?_, hreg, hwr, hHW, hML, hAns, hLs⟩
  have htr : (y₀.set rT 0).regs rT = 0 := by wram_simp
  rw [htr, Nat.sub_zero]
  linarith

end Papers.arxiv_2608_24246

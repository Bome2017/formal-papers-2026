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

public import Papers.arxiv_2608_24246.BandwidthOneWordRAMEquiv
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-! # Word RAM Verification of Theorem `bandwidth1DFA` ($O(|Q|^3|\Sigma|)$ Decision Procedure)

Verification of Phase 7 (`codeEquivCheck`) and the complete uniform Word RAM decision theorem for
Theorem `bandwidth1DFA` (`main.tex:403-407`) of `arXiv:2608.24246`.

Given any finite-state DFA `M` on `|Q|` states and `|Σ|` symbols accepting a finite language,
`bandwidth1Decider.program BW1Reg.rAns` decides whether `L(M)` is accepted by a 1-BW-DFA within
`80 |Q|^2 |Σ| + 244 |Q|^2 + 1 ≤ 325 |Q|^2 (|Σ| + 1) ≤ 325 |Q|^3 (|Σ| + 1)` Word RAM instructions
(and `≤ 325 |Q|^3 |Σ|` whenever `|Σ| ≥ 1`), at every word size `w ≥ logWidth 3 |encode(M)|`.

## Main results

* `codeEquivCheck_spec`: step-counted correctness proof for Phase 7.
* `bandwidth1Decider_answers`: exact `Code.Answers` certificate on `FiniteDFAInput`.
* `bandwidth1Decider_decidesInTime`: `Program.DecidesInTime` certificate on `FiniteDFAInput`.
* `bandwidth1DFA_uniformDecidableInTime_quadratic`, `bandwidth1DFA_uniformDecidableInTime`,
  `bandwidth1DFA_uniformDecidableInTime_nonemptyAlphabet`: Theorem `bandwidth1DFA`
  (`main.tex:403-407`) under `Cslib.WordRAM.UniformDecidableInTimeLogWord`.
* `bandwidth1DFA_decides_ofDFA`, `bandwidth1DFA_decides_ofDAFinAcc`: direct corollaries for total
  `Mathlib.DFA` and `Cslib.Automata.DA.FinAcc` instances.
* `singleLetterInput_isBandwidthOne`, `eqPairInput_not_isBandwidthOne`: positive and negative
  non-vacuity witnesses on binary-alphabet finite-language DFAs.
-/

public section

namespace Papers.arxiv_2608_24246

open Cslib.WordRAM BW1Reg

/-! ## Structured Word RAM Code for Phase 7 and Complete Decider -/

/-- Phase 7 helper: reject (`rAns ← 0`) if `ReachOut[t, q] = 1` and `Acc[q] = 1`. -/
@[expose] def codeCheckQOut : Code .standard 27 := ram[
  rAddr ← rBOut + rRow2;
  rAddr ← rAddr + rQ;
  rNxt ← *rAddr;
  if rNxt = rOne then [
    if rVal = rOne then [
      rAns ← #0
    ] else [
      rTmp ← rTmp
    ]
  ] else [
    rTmp ← rTmp
  ]
]

/-- Phase 7 helper: reject (`rAns ← 0`) if `I[t] = 1`, `ReachIn[t, q] = 1`, and `Acc[q] = 0`. -/
@[expose] def codeCheckQIn : Code .standard 27 := ram[
  if rRow1 = rOne then [
    rAddr ← rBIn + rRow2;
    rAddr ← rAddr + rQ;
    rTmp ← *rAddr;
    if rTmp = rOne then [
      if rVal = rZero then [
        rAns ← #0
      ] else [
        rTmp ← rTmp
      ]
    ] else [
      rTmp ← rTmp
    ]
  ] else [
    rTmp ← rTmp
  ]
]

/-- Phase 7 state check: verify acceptance agreement at layer `t` and state `q`. -/
@[expose] def codeCheckQ : Code .standard 27 := ram[
  rAddr ← rBAcc + rQ;
  rVal ← *rAddr;
  ⟪codeCheckQOut⟫;
  ⟪codeCheckQIn⟫;
  rQ ← rQ + rOne
]

/-- Phase 7 layer check: check `FallOff[t]` (when `I[t] = 1`) and all states `q < n`. -/
@[expose] def codeCheckT : Code .standard 27 := ram[
  rAddr ← rBI + rT;
  rRow1 ← *rAddr;
  if rRow1 = rOne then [
    rAddr ← rBFall + rT;
    rVal ← *rAddr;
    if rVal = rOne then [
      rAns ← #0
    ] else [
      rTmp ← rTmp
    ]
  ] else [
    rTmp ← rTmp
  ];
  rRow2 ← rT * rN;
  rQ ← #0;
  while rQ < rN do [ ⟪codeCheckQ⟫ ];
  rT ← rT + rOne
]

/-- Phase 7: Verify `isBandwidthOne_iff_layeredCheck` across layers `0 ≤ t ≤ N`. -/
@[expose] def codeEquivCheck : Code .standard 27 := ram[
  rLimit ← rMaxLen + rOne;
  rT ← #0;
  while rT < rLimit do [ ⟪codeCheckT⟫ ]
]

/-- Complete structured Word RAM decider for Theorem `bandwidth1DFA` (`main.tex:403-407`):
leaves `1` in `BW1Reg.rAns` iff `L(M)` is accepted by a 1-BW-DFA, and `0` otherwise. -/
@[expose] def bandwidth1Decider : Code .standard 27 := ram[
  ⟪codeSetup⟫;
  ⟪codeFwd⟫;
  ⟪codeMaxLen⟫;
  if rHasWord = rOne then [
    ⟪codeBack⟫;
    ⟪codeLetters⟫;
    ⟪codeEquivStep⟫;
    ⟪codeEquivCheck⟫
  ] else [
    rAns ← #1
  ]
]

/-! ## Phase 7: `codeEquivCheck` -/

private theorem codeCheckQOut_spec (x : FiniteDFAInput) {w N t q : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t ≤ N) (hq : q < x.numStates) (Ok0 : Prop)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hEq₀ : EquivLayerOk x N y₀.mem t)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = q) (hR2₀ : y₀.regs rRow2 = t * x.numStates)
    (hVal₀ : y₀.regs rVal = if x.accept ⟨q, hq⟩ then 1 else 0)
    (hAns₀ : Flag (y₀.regs rAns) Ok0) :
    let A := maxLenLetters x.toPartialDFA N
    ∃ y, ExecWithin w codeCheckQOut y₀ y 10 ∧
      SetupRegs x y ∧ y.mem = y₀.mem ∧
      y.regs rT = t ∧ y.regs rQ = q ∧
      y.regs rRow1 = y₀.regs rRow1 ∧ y.regs rRow2 = t * x.numStates ∧
      y.regs rVal = (if x.accept ⟨q, hq⟩ then 1 else 0) ∧
      y.regs rLimit = y₀.regs rLimit ∧
      Flag (y.regs rAns)
        (Ok0 ∧ (⟨q, hq⟩ ∈ reachOut x.toPartialDFA A t → ⟨q, hq⟩ ∉ x.toPartialDFA.accept)) := by
  intro A
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have htn_le : t * x.numStates ≤ x.numStates * x.numStates :=
    Nat.mul_le_mul_right x.numStates (by omega)
  have htnq_lt : t * x.numStates + q < x.numStates * x.numStates :=
    mul_add_lt_mul_of_lt (by omega) hq
  have hfit1 : Fits w (bOut x.numStates x.numSymbols + t * x.numStates) :=
    hw_exp.of_le (by simp only [bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
  have hfit2 : Fits w (bOut x.numStates x.numSymbols + t * x.numStates + q) :=
    hw_exp.of_le (by simp only [bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
  by_cases hqo : ⟨q, hq⟩ ∈ reachOut x.toPartialDFA A t
  · have hmem1 : y₀.mem (bOut x.numStates x.numSymbols + t * x.numStates + q) = 1 :=
      flag_eq_one (hEq₀.2.1 ⟨q, hq⟩) hqo
    cases ha : x.accept ⟨q, hq⟩
    · have hval0 : y₀.regs rVal = 0 := by simpa [ha] using hVal₀
      refine WP.exists_execWithin ?_
      unfold codeCheckQOut
      wram_exec [hreg₀.one, hreg₀.outBase, hQ₀, hR2₀, hmem1, hval0]
      refine ⟨((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
        (by decide) _).set_of_ge (by decide) _), rfl,
        by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp, by wram_simp [hR2₀],
        by wram_simp [hVal₀, ha], by wram_simp, ?_⟩
      wram_simp
      refine flag_congr hAns₀ ⟨fun h ↦ ⟨h, fun _ hacc ↦ ?_⟩, fun h ↦ h.1⟩
      rw [FiniteDFAInput.toPartialDFA_accept, ha] at hacc; cases hacc
    · have hval1 : y₀.regs rVal = 1 := by simpa [ha] using hVal₀
      refine WP.exists_execWithin ?_
      unfold codeCheckQOut
      wram_exec [hreg₀.one, hreg₀.outBase, hQ₀, hR2₀, hmem1, hval1]
      refine ⟨((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
        (by decide) _).set_of_ge (by decide) _), rfl,
        by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp, by wram_simp [hR2₀],
        by wram_simp [hVal₀, ha], by wram_simp, ?_⟩
      wram_simp
      exact flag_zero_of_not fun ⟨_, hno⟩ ↦
        hno hqo (by rw [FiniteDFAInput.toPartialDFA_accept]; exact ha)
  · have hmem0 : y₀.mem (bOut x.numStates x.numSymbols + t * x.numStates + q) = 0 :=
      flag_eq_zero (hEq₀.2.1 ⟨q, hq⟩) hqo
    refine WP.exists_execWithin ?_
    unfold codeCheckQOut
    wram_exec [hreg₀.one, hreg₀.outBase, hQ₀, hR2₀, hmem0]
    refine ⟨((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
      (by decide) _).set_of_ge (by decide) _), rfl,
      by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp, by wram_simp [hR2₀],
      by wram_simp [hVal₀], by wram_simp, ?_⟩
    wram_simp
    exact flag_congr hAns₀ ⟨fun h ↦ ⟨h, fun h' ↦ absurd h' hqo⟩, fun h ↦ h.1⟩

private theorem codeCheckQIn_spec (x : FiniteDFAInput) {w N t q : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t ≤ N) (hq : q < x.numStates) (Ok0 : Prop)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hEq₀ : EquivLayerOk x N y₀.mem t)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = q) (hR2₀ : y₀.regs rRow2 = t * x.numStates)
    (hR1₀ : Flag (y₀.regs rRow1) (t ∈ acceptedLengths x.toPartialDFA N))
    (hVal₀ : y₀.regs rVal = if x.accept ⟨q, hq⟩ then 1 else 0)
    (hAns₀ : Flag (y₀.regs rAns) Ok0) :
    let A := maxLenLetters x.toPartialDFA N
    ∃ y, ExecWithin w codeCheckQIn y₀ y 12 ∧
      SetupRegs x y ∧ y.mem = y₀.mem ∧
      y.regs rT = t ∧ y.regs rQ = q ∧
      y.regs rRow1 = y₀.regs rRow1 ∧ y.regs rRow2 = t * x.numStates ∧
      y.regs rLimit = y₀.regs rLimit ∧
      Flag (y.regs rAns)
        (Ok0 ∧ (t ∈ acceptedLengths x.toPartialDFA N →
          ⟨q, hq⟩ ∈ reachIn x.toPartialDFA A t → ⟨q, hq⟩ ∈ x.toPartialDFA.accept)) := by
  intro A
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have htn_le : t * x.numStates ≤ x.numStates * x.numStates :=
    Nat.mul_le_mul_right x.numStates (by omega)
  have htnq_lt : t * x.numStates + q < x.numStates * x.numStates :=
    mul_add_lt_mul_of_lt (by omega) hq
  have hfit1 : Fits w (bIn x.numStates x.numSymbols + t * x.numStates) :=
    hw_exp.of_le (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
  have hfit2 : Fits w (bIn x.numStates x.numSymbols + t * x.numStates + q) :=
    hw_exp.of_le (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
  by_cases htI : t ∈ acceptedLengths x.toPartialDFA N
  · have hr1 : y₀.regs rRow1 = 1 := flag_eq_one hR1₀ htI
    by_cases hqi : ⟨q, hq⟩ ∈ reachIn x.toPartialDFA A t
    · have hmem1 : y₀.mem (bIn x.numStates x.numSymbols + t * x.numStates + q) = 1 :=
        flag_eq_one (hEq₀.1 ⟨q, hq⟩) hqi
      cases ha : x.accept ⟨q, hq⟩
      · have hval0 : y₀.regs rVal = 0 := by simpa [ha] using hVal₀
        refine WP.exists_execWithin ?_
        unfold codeCheckQIn
        wram_exec [hreg₀.zero, hreg₀.one, hreg₀.inBase, hQ₀, hR2₀, hr1, hmem1, hval0]
        refine ⟨((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _), rfl,
          by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hr1], by wram_simp [hR2₀],
          by wram_simp, ?_⟩
        wram_simp
        refine flag_zero_of_not fun ⟨_, hok⟩ ↦ ?_
        have hacc := hok htI hqi
        rw [FiniteDFAInput.toPartialDFA_accept, ha] at hacc; cases hacc
      · have hval1 : y₀.regs rVal = 1 := by simpa [ha] using hVal₀
        refine WP.exists_execWithin ?_
        unfold codeCheckQIn
        wram_exec [hreg₀.zero, hreg₀.one, hreg₀.inBase, hQ₀, hR2₀, hr1, hmem1, hval1]
        refine ⟨((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _), rfl,
          by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hr1], by wram_simp [hR2₀],
          by wram_simp, ?_⟩
        wram_simp
        exact flag_congr hAns₀
          ⟨fun h ↦ ⟨h, fun _ _ ↦ by rw [FiniteDFAInput.toPartialDFA_accept]; exact ha⟩, fun h ↦ h.1⟩
    · have hmem0 : y₀.mem (bIn x.numStates x.numSymbols + t * x.numStates + q) = 0 :=
        flag_eq_zero (hEq₀.1 ⟨q, hq⟩) hqi
      refine WP.exists_execWithin ?_
      unfold codeCheckQIn
      wram_exec [hreg₀.zero, hreg₀.one, hreg₀.inBase, hQ₀, hR2₀, hr1, hmem0]
      refine ⟨((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
        (by decide) _).set_of_ge (by decide) _), rfl,
        by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hr1], by wram_simp [hR2₀],
        by wram_simp, ?_⟩
      wram_simp
      exact flag_congr hAns₀ ⟨fun h ↦ ⟨h, fun _ h' ↦ absurd h' hqi⟩, fun h ↦ h.1⟩
  · have hr0 : y₀.regs rRow1 = 0 := flag_eq_zero hR1₀ htI
    refine WP.exists_execWithin ?_
    unfold codeCheckQIn
    wram_exec [hreg₀.one, hr0]
    refine ⟨hreg₀.set_of_ge (by decide) _, rfl,
      by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hr0], by wram_simp [hR2₀],
      by wram_simp, ?_⟩
    wram_simp
    exact flag_congr hAns₀ ⟨fun h ↦ ⟨h, fun h' _ ↦ absurd h' htI⟩, fun h ↦ h.1⟩

private theorem codeCheckQ_loop_spec (x : FiniteDFAInput) {w N t : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t ≤ N) (Ok0 : Prop)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hEq₀ : EquivLayerOk x N y₀.mem t)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = 0)
    (hR1₀ : Flag (y₀.regs rRow1) (t ∈ acceptedLengths x.toPartialDFA N))
    (hR2₀ : y₀.regs rRow2 = t * x.numStates)
    (hLim₀ : y₀.regs rLimit = N + 1)
    (hAns₀ : Flag (y₀.regs rAns) Ok0) :
    let A := maxLenLetters x.toPartialDFA N
    ∃ y, ExecWithin w (.loop (.lt rQ rN) codeCheckQ) y₀ y (x.numStates * 28 + 2) ∧
      SetupRegs x y ∧ y.mem = y₀.mem ∧
      y.regs rT = t ∧ y.regs rLimit = N + 1 ∧
      Flag (y.regs rAns)
        (Ok0 ∧
          (∀ q : Fin x.numStates, q ∈ reachOut x.toPartialDFA A t → q ∉ x.toPartialDFA.accept) ∧
          (t ∈ acceptedLengths x.toPartialDFA N →
            ∀ q : Fin x.numStates,
              q ∈ reachIn x.toPartialDFA A t → q ∈ x.toPartialDFA.accept)) := by
  intro A
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  let Inv (q : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧ y.mem = y₀.mem ∧
    y.regs rT = t ∧ y.regs rRow1 = y₀.regs rRow1 ∧ y.regs rRow2 = t * x.numStates ∧
    y.regs rLimit = N + 1 ∧
    Flag (y.regs rAns)
      (Ok0 ∧
        (∀ p : Fin x.numStates, p.val < q →
          p ∈ reachOut x.toPartialDFA A t → p ∉ x.toPartialDFA.accept) ∧
        (t ∈ acceptedLengths x.toPartialDFA N →
          ∀ p : Fin x.numStates, p.val < q →
            p ∈ reachIn x.toPartialDFA A t → p ∈ x.toPartialDFA.accept))
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates) (T := 26)
    (index := rQ) (limit := rN) (body := codeCheckQ) Inv
    (fun y hy ↦ hy.1.n)
    (fun y hy hq ↦ by
      obtain ⟨hreg, hmem, hT, hR1eq, hR2, hLim, hAns⟩ := hy
      have hacc : y.mem (bAcc + y.regs rQ) = if x.accept ⟨y.regs rQ, hq⟩ then 1 else 0 := by
        rw [hmem]; exact hin₀.acc ⟨y.regs rQ, hq⟩
      have hfit1 : Fits w (bAcc + y.regs rQ) := hw_exp.of_le (by simp only [bAcc_eq]; omega)
      have hfit2 : Fits w (y.regs rQ + 1) := hw_exp.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold codeCheckQ
      wram_exec [hreg.acc, hacc]
      let y₁ := (y.set rAddr (bAcc + y.regs rQ)).set rVal
        (if x.accept ⟨y.regs rQ, hq⟩ then 1 else 0)
      let OkCur : Prop :=
        Ok0 ∧
          (∀ p : Fin x.numStates, p.val < y.regs rQ →
            p ∈ reachOut x.toPartialDFA A t → p ∉ x.toPartialDFA.accept) ∧
          (t ∈ acceptedLengths x.toPartialDFA N →
            ∀ p : Fin x.numStates, p.val < y.regs rQ →
              p ∈ reachIn x.toPartialDFA A t → p ∈ x.toPartialDFA.accept)
      have hspec1 := codeCheckQOut_spec x hw hN ht hq OkCur (y₀ := y₁)
        ((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _)
        (by rw [show y₁.mem = y₀.mem from hmem]; exact hEq₀)
        (by wram_simp [y₁, hT]) (by wram_simp [y₁]) (by wram_simp [y₁, hR2])
        (by wram_simp [y₁]) (by wram_simp [y₁]; exact hAns)
      obtain ⟨y₂, hy₂, hreg₂, hmem₂, hT₂, hQ₂, hR1₂, hR2₂, hVal₂, hLim₂, hAns₂⟩ := hspec1
      refine WP.of_execWithin hy₂ ?_
      have hmem₂' : y₂.mem = y₀.mem := hmem₂.trans hmem
      have hR1₂' : y₂.regs rRow1 = y₀.regs rRow1 := hR1₂.trans (by wram_simp [y₁, hR1eq])
      have hLim₂' : y₂.regs rLimit = N + 1 := hLim₂.trans (by wram_simp [y₁, hLim])
      have hspec2 := codeCheckQIn_spec x hw hN ht hq
        (OkCur ∧ (⟨y.regs rQ, hq⟩ ∈ reachOut x.toPartialDFA A t →
          ⟨y.regs rQ, hq⟩ ∉ x.toPartialDFA.accept))
        (y₀ := y₂) hreg₂ (by rw [hmem₂']; exact hEq₀) hT₂ hQ₂ hR2₂
        (by rw [hR1₂']; exact hR1₀) hVal₂ hAns₂
      obtain ⟨y₃, hy₃, hreg₃, hmem₃, hT₃, hQ₃, hR1₃, hR2₃, hLim₃, hAns₃⟩ := hspec2
      refine WP.seq (WP.of_execWithin hy₃ ?_)
      wram_exec [hreg₃.one, hQ₃]
      refine ⟨⟨hreg₃.set_of_ge (by decide) _, hmem₃.trans hmem₂',
        by wram_simp [hT₃], by wram_simp [hR1₃, hR1₂'], by wram_simp [hR2₃],
        by wram_simp [hLim₃, hLim₂'], ?_⟩, by wram_simp⟩
      wram_simp
      refine flag_congr hAns₃ ⟨?_, ?_⟩
      · rintro ⟨⟨⟨hok0, hout, hin⟩, houtq⟩, hinq⟩
        refine ⟨hok0, fun p hp ↦ ?_, fun htI p hp ↦ ?_⟩
        · by_cases hpq : p.val = y.regs rQ
          · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq; exact this ▸ houtq
          · exact hout p (by omega)
        · by_cases hpq : p.val = y.regs rQ
          · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq; exact this ▸ hinq htI
          · exact hin htI p (by omega)
      · rintro ⟨hok0, hout, hin⟩
        exact ⟨⟨⟨hok0, fun p hp ↦ hout p (by omega), fun htI p hp ↦ hin htI p (by omega)⟩,
          hout ⟨y.regs rQ, hq⟩ (Nat.lt_succ_self _)⟩,
          fun htI ↦ hin htI ⟨y.regs rQ, hq⟩ (Nat.lt_succ_self _)⟩)
    (x := y₀) (by omega)
    ⟨hreg₀, rfl, hT₀, rfl, hR2₀, hLim₀,
      flag_congr hAns₀ ⟨fun h ↦ ⟨h, fun _ hp ↦ by omega, fun _ _ hp ↦ by omega⟩, fun h ↦ h.1⟩⟩
  obtain ⟨y, hexec, ⟨hreg, hmem, hT, _, _, hLim, hAns⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by rw [hQ₀, Nat.sub_zero]), hreg, hmem, hT, hLim,
    flag_congr hAns ⟨?_, ?_⟩⟩
  · rintro ⟨hok0, hout, hin⟩
    exact ⟨hok0, fun p ↦ hout p p.isLt, fun htI p ↦ hin htI p p.isLt⟩
  · rintro ⟨hok0, hout, hin⟩
    exact ⟨hok0, fun p _ ↦ hout p, fun htI p _ ↦ hin htI p⟩

/-- Phase 7 specification (`codeEquivCheck`): verifies `isBandwidthOne_iff_layeredCheck` across all
layers `0 ≤ t ≤ N` within `(N + 1) * (n * 28 + 18) + 6` instructions, leaving `1` in `rAns` iff
both layered equivalence conditions hold and `0` otherwise. -/
theorem codeEquivCheck_spec (x : FiniteDFAInput) {w N : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols)) (hN : N < x.numStates)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hIs₀ : ∀ t < x.numStates, ILayerOk x y₀.mem t)
    (hEqs₀ : ∀ t ≤ N, EquivLayerOk x N y₀.mem t)
    (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    let A := maxLenLetters x.toPartialDFA N
    ∃ y, ExecWithin w codeEquivCheck y₀ y ((N + 1) * (x.numStates * 28 + 18) + 6) ∧
      Flag (y.regs rAns)
        ((∀ t ≤ N, ∀ q : Fin x.numStates,
            q ∈ reachOut x.toPartialDFA A t → q ∉ x.toPartialDFA.accept) ∧
          (∀ t ≤ N, t ∈ acceptedLengths x.toPartialDFA N →
            ¬ fallOffIn x.toPartialDFA A t ∧
              ∀ q : Fin x.numStates, q ∈ reachIn x.toPartialDFA A t →
                q ∈ x.toPartialDFA.accept)) := by
  intro A
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hfit_N1 : Fits w (N + 1) := hw_exp.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold codeEquivCheck
  wram_exec [hreg₀.one, hML₀]
  let PrefixOk (t : ℕ) : Prop :=
    (∀ t' < t, ∀ q : Fin x.numStates,
      q ∈ reachOut x.toPartialDFA A t' → q ∉ x.toPartialDFA.accept) ∧
    (∀ t' < t, t' ∈ acceptedLengths x.toPartialDFA N →
      ¬ fallOffIn x.toPartialDFA A t' ∧
        ∀ q : Fin x.numStates, q ∈ reachIn x.toPartialDFA A t' →
          q ∈ x.toPartialDFA.accept)
  let Inv (t : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧ y.mem = y₀.mem ∧ y.regs rLimit = N + 1 ∧ Flag (y.regs rAns) (PrefixOk t)
  have hloop := ExecWithin.loop_count (w := w) (N := N + 1) (T := x.numStates * 28 + 16)
    (index := rT) (limit := rLimit) (body := codeCheckT) Inv
    (fun y hy ↦ hy.2.2.1)
    (fun y hy ht ↦ by
      obtain ⟨hreg, hmem, hLim, hAns⟩ := hy
      have ht_le : y.regs rT ≤ N := by omega
      have ht_n : y.regs rT < x.numStates := by omega
      have hmul_le : y.regs rT * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have hfit1 : Fits w (bI x.numStates x.numSymbols + y.regs rT) :=
        hw_exp.of_le (by simp only [bI_eq, bFwd_eq]; omega)
      have hfit2 : Fits w (bFall x.numStates x.numSymbols + y.regs rT) :=
        hw_exp.of_le
          (by simp only [bFall_eq, bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit3 : Fits w (y.regs rT * x.numStates) := hw_exp.of_le (by omega)
      have hfit4 : Fits w (y.regs rT + 1) := hw_exp.of_le (by omega)
      have hI_flag : Flag (y.mem (bI x.numStates x.numSymbols + y.regs rT))
          (y.regs rT ∈ acceptedLengths x.toPartialDFA N) := by
        rw [hmem]
        refine flag_congr (hIs₀ (y.regs rT) ht_n) ?_
        rw [mem_acceptedLengths_layer_iff]
        exact ⟨fun h ↦ ⟨ht_le, h⟩, fun h ↦ h.2⟩
      have hEq_t : EquivLayerOk x N y.mem (y.regs rT) := by
        rw [hmem]; exact hEqs₀ (y.regs rT) ht_le
      let StepOk : Prop :=
        PrefixOk (y.regs rT) ∧
          (y.regs rT ∈ acceptedLengths x.toPartialDFA N →
            ¬ fallOffIn x.toPartialDFA A (y.regs rT))
      have hcombine : ∀ (y₂ : Data 27) (hreg₂ : SetupRegs x y₂) (hmem₂ : y₂.mem = y₀.mem)
          (hLim₂ : y₂.regs rLimit = N + 1)
          (hAns₂ : Flag (y₂.regs rAns)
            (StepOk ∧
              (∀ q : Fin x.numStates,
                q ∈ reachOut x.toPartialDFA A (y.regs rT) → q ∉ x.toPartialDFA.accept) ∧
              (y.regs rT ∈ acceptedLengths x.toPartialDFA N →
                ∀ q : Fin x.numStates,
                  q ∈ reachIn x.toPartialDFA A (y.regs rT) → q ∈ x.toPartialDFA.accept))),
          Inv (y.regs rT + 1) (y₂.set rT (y.regs rT + 1)) := by
        intro y₂ hreg₂ hmem₂ hLim₂ hAns₂
        refine ⟨hreg₂.set_of_ge (by decide) _, hmem₂, by wram_simp [hLim₂], ?_⟩
        wram_simp
        refine flag_congr hAns₂ ⟨?_, ?_⟩
        · rintro ⟨⟨⟨hout, hin⟩, hfallt⟩, houtt, hint⟩
          refine ⟨fun t' ht' ↦ ?_, fun t' ht' ht'I ↦ ?_⟩
          · by_cases hteq : t' = y.regs rT
            · subst hteq; exact houtt
            · exact hout t' (by omega)
          · by_cases hteq : t' = y.regs rT
            · subst hteq; exact ⟨hfallt ht'I, hint ht'I⟩
            · exact hin t' (by omega) ht'I
        · rintro ⟨hout, hin⟩
          exact ⟨⟨⟨fun t' ht' ↦ hout t' (by omega), fun t' ht' ↦ hin t' (by omega)⟩,
            fun htI ↦ (hin (y.regs rT) (Nat.lt_succ_self _) htI).1⟩,
            hout (y.regs rT) (Nat.lt_succ_self _),
            fun htI ↦ (hin (y.regs rT) (Nat.lt_succ_self _) htI).2⟩
      by_cases htI : y.regs rT ∈ acceptedLengths x.toPartialDFA N
      · have hI1 : y.mem (bI x.numStates x.numSymbols + y.regs rT) = 1 := flag_eq_one hI_flag htI
        by_cases hft : fallOffIn x.toPartialDFA A (y.regs rT)
        · have hf1 : y.mem (bFall x.numStates x.numSymbols + y.regs rT) = 1 :=
            flag_eq_one hEq_t.2.2 hft
          refine WP.exists_execWithin ?_
          unfold codeCheckT
          wram_exec [hreg.one, hreg.n, hreg.iBase, hreg.fallBase, hI1, hf1]
          let y₁ := (((((((y.set rAddr (bI x.numStates x.numSymbols + y.regs rT)).set rRow1 1).set
            rAddr (bFall x.numStates x.numSymbols + y.regs rT)).set rVal 1).set rAns 0).set rRow2
            (y.regs rT * x.numStates)).set rQ 0)
          have hspec := codeCheckQ_loop_spec x hw hN ht_le StepOk (y₀ := y₁)
            (((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
              (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
              (by decide) _).set_of_ge (by decide) _)
            (by rw [show y₁.mem = y₀.mem from hmem]; exact hin₀)
            (by rw [show y₁.mem = y₀.mem from hmem]; exact hEqs₀ (y.regs rT) ht_le)
            (by wram_simp [y₁]) (by wram_simp [y₁]) (by wram_simp [y₁]; exact flag_one_of htI)
            (by wram_simp [y₁]) (by wram_simp [y₁, hLim])
            (by
              wram_simp [y₁]
              exact flag_zero_of_not fun ⟨_, hno⟩ ↦ hno htI hft)
          obtain ⟨y₂, hy₂, hreg₂, hmem₂, hT₂, hLim₂, hAns₂⟩ := hspec
          refine WP.of_execWithin hy₂ ?_
          wram_exec [hreg₂.one, hT₂]
          exact ⟨hcombine y₂ hreg₂ (hmem₂.trans hmem) hLim₂ hAns₂, by wram_simp⟩
        · have hf0 : y.mem (bFall x.numStates x.numSymbols + y.regs rT) = 0 :=
            flag_eq_zero hEq_t.2.2 hft
          refine WP.exists_execWithin ?_
          unfold codeCheckT
          wram_exec [hreg.one, hreg.n, hreg.iBase, hreg.fallBase, hI1, hf0]
          let y₁ := (((((((y.set rAddr (bI x.numStates x.numSymbols + y.regs rT)).set rRow1 1).set
            rAddr (bFall x.numStates x.numSymbols + y.regs rT)).set rVal 0).set rTmp
            (y.regs rTmp)).set rRow2 (y.regs rT * x.numStates)).set rQ 0)
          have hspec := codeCheckQ_loop_spec x hw hN ht_le StepOk (y₀ := y₁)
            (((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
              (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
              (by decide) _).set_of_ge (by decide) _)
            (by rw [show y₁.mem = y₀.mem from hmem]; exact hin₀)
            (by rw [show y₁.mem = y₀.mem from hmem]; exact hEqs₀ (y.regs rT) ht_le)
            (by wram_simp [y₁]) (by wram_simp [y₁]) (by wram_simp [y₁]; exact flag_one_of htI)
            (by wram_simp [y₁]) (by wram_simp [y₁, hLim])
            (by
              wram_simp [y₁]
              exact flag_congr hAns ⟨fun h ↦ ⟨h, fun _ ↦ hft⟩, fun h ↦ h.1⟩)
          obtain ⟨y₂, hy₂, hreg₂, hmem₂, hT₂, hLim₂, hAns₂⟩ := hspec
          refine WP.of_execWithin hy₂ ?_
          wram_exec [hreg₂.one, hT₂]
          exact ⟨hcombine y₂ hreg₂ (hmem₂.trans hmem) hLim₂ hAns₂, by wram_simp⟩
      · have hI0 : y.mem (bI x.numStates x.numSymbols + y.regs rT) = 0 := flag_eq_zero hI_flag htI
        refine WP.exists_execWithin ?_
        unfold codeCheckT
        wram_exec [hreg.one, hreg.n, hreg.iBase, hI0]
        let y₁ := (((((y.set rAddr (bI x.numStates x.numSymbols + y.regs rT)).set rRow1 0).set
          rTmp (y.regs rTmp)).set rRow2 (y.regs rT * x.numStates)).set rQ 0)
        have hspec := codeCheckQ_loop_spec x hw hN ht_le StepOk (y₀ := y₁)
          (((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _)
          (by rw [show y₁.mem = y₀.mem from hmem]; exact hin₀)
          (by rw [show y₁.mem = y₀.mem from hmem]; exact hEqs₀ (y.regs rT) ht_le)
          (by wram_simp [y₁]) (by wram_simp [y₁]) (by wram_simp [y₁]; exact flag_zero_of_not htI)
          (by wram_simp [y₁]) (by wram_simp [y₁, hLim])
          (by
            wram_simp [y₁]
            exact flag_congr hAns ⟨fun h ↦ ⟨h, fun h' ↦ absurd h' htI⟩, fun h ↦ h.1⟩)
        obtain ⟨y₂, hy₂, hreg₂, hmem₂, hT₂, hLim₂, hAns₂⟩ := hspec
        refine WP.of_execWithin hy₂ ?_
        wram_exec [hreg₂.one, hT₂]
        exact ⟨hcombine y₂ hreg₂ (hmem₂.trans hmem) hLim₂ hAns₂, by wram_simp⟩)
    (x := (y₀.set rLimit (N + 1)).set rT 0) (by wram_simp)
    ⟨(hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _, rfl, by wram_simp,
      by
        wram_simp [hAns₀]
        exact flag_one_of ⟨fun _ ht' ↦ by wram_simp at ht', fun _ ht' ↦ by wram_simp at ht'⟩⟩
  obtain ⟨y, hy, ⟨_, _, _, hAns⟩, _⟩ := hloop
  refine WP.of_execWithin hy ?_
  refine ⟨?_, flag_congr hAns ?_⟩
  · have htr : ((y₀.set rLimit (N + 1)).set rT 0).regs rT = 0 := by wram_simp
    rw [htr, Nat.sub_zero]
    linarith
  · constructor
    · rintro ⟨hout, hin⟩
      exact ⟨fun t ht ↦ hout t (by omega), fun t ht ↦ hin t (by omega)⟩
    · rintro ⟨hout, hin⟩
      exact ⟨fun t ht ↦ hout t (by omega), fun t ht ↦ hin t (by omega)⟩

/-! ## Complete Decider and Theorem `bandwidth1DFA` (`main.tex:403-407`) -/

private theorem total_time_bound_nonempty {n m N : ℕ} (hn : 1 ≤ n) (hN : N < n) :
    24 + ((n * (n * (m * 10 + 16) + 10) + 6) +
      ((n * (n * 16 + 10) + 4) +
        (((n * 8 + N * (n * (m * 18 + 10) + 10) + 8) +
          ((N * (n * (m * 18 + 16) + 12) + 4) +
            ((N * (n * (m * 34 + 14) + 18) + 4) +
              ((N + 1) * (n * 28 + 18) + 6)))) + 1))) ≤
      80 * n ^ 2 * m + 244 * n ^ 2 := by
  have h1 : 1 ≤ n * n := Nat.mul_le_mul hn hn
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  have hN_le : N ≤ n := Nat.le_of_lt hN
  have hN1_le : N + 1 ≤ n := hN
  have hNm : N * (n * m) ≤ n * n * m := by
    calc N * (n * m) = N * n * m := (Nat.mul_assoc _ _ _).symm
      _ ≤ n * n * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right n hN_le)
  have hNn : N * n ≤ n * n := Nat.mul_le_mul_right n hN_le
  have hN1n : (N + 1) * n ≤ n * n := Nat.mul_le_mul_right n hN1_le
  have hNm1 : N * (n * (m * 18 + 10) + 10) ≤ 18 * (n * n * m) + 20 * (n * n) := by
    have : N * (n * (m * 18 + 10) + 10) = 18 * (N * (n * m)) + 10 * (N * n) + 10 * N := by ring
    omega
  have hNm2 : N * (n * (m * 18 + 16) + 12) ≤ 18 * (n * n * m) + 28 * (n * n) := by
    have : N * (n * (m * 18 + 16) + 12) = 18 * (N * (n * m)) + 16 * (N * n) + 12 * N := by ring
    omega
  have hNm3 : N * (n * (m * 34 + 14) + 18) ≤ 34 * (n * n * m) + 32 * (n * n) := by
    have : N * (n * (m * 34 + 14) + 18) = 34 * (N * (n * m)) + 14 * (N * n) + 18 * N := by ring
    omega
  have hN1b : (N + 1) * (n * 28 + 18) ≤ 46 * (n * n) := by
    have : (N + 1) * (n * 28 + 18) = 28 * ((N + 1) * n) + 18 * (N + 1) := by ring
    omega
  have hF1 : n * (n * (m * 10 + 16) + 10) = 10 * (n * n * m) + 16 * (n * n) + 10 * n := by ring
  have hF2 : n * (n * 16 + 10) = 16 * (n * n) + 10 * n := by ring
  have hsq : n ^ 2 = n * n := pow_two n
  have h80 : 80 * (n * n) * m = 80 * (n * n * m) := by ring
  rw [hsq, h80, hF1, hF2]
  omega

private theorem total_time_bound_empty {n m : ℕ} (hn : 1 ≤ n) :
    24 + ((n * (n * (m * 10 + 16) + 10) + 6) +
      ((n * (n * 16 + 10) + 4) + (1 + 2))) ≤
      80 * n ^ 2 * m + 244 * n ^ 2 := by
  have h1 : 1 ≤ n * n := Nat.mul_le_mul hn hn
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  have hF1 : n * (n * (m * 10 + 16) + 10) = 10 * (n * n * m) + 16 * (n * n) + 10 * n := by ring
  have hF2 : n * (n * 16 + 10) = 16 * (n * n) + 10 * n := by ring
  have hsq : n ^ 2 = n * n := pow_two n
  have h80 : 80 * (n * n) * m = 80 * (n * n * m) := by ring
  rw [hsq, h80, hF1, hF2]
  omega

/-- **Complete Word RAM execution certificate.** On any finite-language DFA `x` and word size `w`
holding `memEnd |Q| |Σ|`, `bandwidth1Decider` leaves `1` in `BW1Reg.rAns` iff `L(x)` is accepted
by a 1-BW-DFA (and `0` otherwise), within `80 |Q|^2 |Σ| + 244 |Q|^2` instructions. -/
theorem bandwidth1Decider_answers (x : FiniteDFAInput) {w : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols)) :
    bandwidth1Decider.Answers BW1Reg.rAns w x.encode
      (IsBandwidthDFALanguage 1 x.toPartialDFA.accepts)
      (80 * x.numStates ^ 2 * x.numSymbols + 244 * x.numStates ^ 2) := by
  have hn : 1 ≤ x.numStates := x.numStates_pos
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  obtain ⟨y₁, hy₁, hreg₁, hin₁, hHW₁, hML₁, hAns₁, hFwd0, hZ_FwdIn, hIn0, hZ_InEnd⟩ :=
    codeSetup_spec x hw
  have hZ_FwdI : ZeroOn y₁.mem (bFwd x.numStates x.numSymbols + x.numStates)
      (bI x.numStates x.numSymbols) :=
    fun a h1 h2 ↦ hZ_FwdIn a h1 (by simp only [bIn_eq, bA_eq, bBack_eq]; omega)
  obtain ⟨y₂, hy₂, hreg₂, hwr₂, hHW₂, _, hAns₂, hFwds₂⟩ :=
    codeFwd_spec x hw hreg₁ hin₁ hFwd0 hZ_FwdI hHW₁ hML₁ hAns₁
  have hin₂ : InputMem x y₂.mem := hin₁.of_memOnlyWrites hwr₂ le_rfl
  have hZ_IIn₂ : ZeroOn y₂.mem (bI x.numStates x.numSymbols) (bIn x.numStates x.numSymbols) :=
    hwr₂.preserves_zeroOn (fun a h1 h2 ↦ hZ_FwdIn a (by
      have := Nat.le_mul_self x.numStates; simp only [bI_eq] at h1; omega) h2) (Or.inr le_rfl)
  have hZ_IBack₂ : ZeroOn y₂.mem (bI x.numStates x.numSymbols) (bBack x.numStates x.numSymbols) :=
    fun a h1 h2 ↦ hZ_IIn₂ a h1 (by simp only [bIn_eq, bA_eq]; omega)
  obtain ⟨y₃, hy₃, hreg₃, hwr₃, hAns₃, hIs₃, hHW₃, hMax₃⟩ :=
    codeMaxLen_spec x hw hreg₂ hin₂ hFwds₂ hZ_IBack₂ hHW₂ hAns₂
  have hwr₁₃ : MemOnlyWrites y₁.mem y₃.mem
      (bFwd x.numStates x.numSymbols) (bBack x.numStates x.numSymbols) :=
    (hwr₂.mono le_rfl (by simp only [bBack_eq]; omega)).trans
      (hwr₃.mono (by simp only [bI_eq]; omega) le_rfl)
  have hin₃ : InputMem x y₃.mem := hin₁.of_memOnlyWrites hwr₁₃ le_rfl
  have hFwds₃ : ∀ t < x.numStates, FwdLayerOk x y₃.mem t :=
    fun t ht ↦ (hFwds₂ t ht).of_memOnlyWrites ht hwr₃ (Or.inl le_rfl)
  by_cases hne : x.toPartialDFA.accepts.Nonempty
  · have hhw1 : y₃.regs rHasWord = 1 := flag_eq_one hHW₃ hne
    obtain ⟨hML_eq, hN_lt_reg⟩ := hMax₃ hne
    set N := maxWordLen x.toPartialDFA.accepts
    have hN_lt : N < x.numStates := hML_eq ▸ hN_lt_reg
    have hZ_BackA₃ : ZeroOn y₃.mem (bBack x.numStates x.numSymbols) (bA x.numStates x.numSymbols) :=
      hwr₁₃.preserves_zeroOn (fun a h1 h2 ↦ hZ_FwdIn a (by
        have := Nat.le_mul_self x.numStates; simp only [bBack_eq, bI_eq] at h1; omega)
        (by simp only [bIn_eq]; omega)) (Or.inr le_rfl)
    obtain ⟨y₄, hy₄, hreg₄, hwr₄, hHW₄, hML₄, hAns₄, hBacks₄⟩ :=
      codeBack_spec x hw hN_lt hreg₃ hin₃ hZ_BackA₃ hhw1 hML_eq hAns₃
    have hwr₁₄ : MemOnlyWrites y₁.mem y₄.mem
        (bFwd x.numStates x.numSymbols) (bA x.numStates x.numSymbols) :=
      (hwr₁₃.mono le_rfl (by simp only [bA_eq]; omega)).trans
        (hwr₄.mono (by simp only [bBack_eq, bI_eq]; omega) le_rfl)
    have hin₄ : InputMem x y₄.mem := hin₁.of_memOnlyWrites hwr₁₄ le_rfl
    have hFwds₄ : ∀ t < x.numStates, FwdLayerOk x y₄.mem t :=
      fun t ht ↦ (hFwds₃ t ht).of_memOnlyWrites ht hwr₄ (Or.inl (by simp only [bBack_eq]; omega))
    have hZ_AIn₄ : ZeroOn y₄.mem (bA x.numStates x.numSymbols) (bIn x.numStates x.numSymbols) :=
      hwr₁₄.preserves_zeroOn (fun a h1 h2 ↦ hZ_FwdIn a (by
        have := Nat.le_mul_self x.numStates; simp only [bA_eq, bBack_eq, bI_eq] at h1; omega) h2)
        (Or.inr le_rfl)
    obtain ⟨y₅, hy₅, hreg₅, hwr₅, hHW₅, hML₅, hAns₅, hLs₅⟩ :=
      codeLetters_spec x hw hN_lt hreg₄ hin₄ hFwds₄ hBacks₄ hZ_AIn₄ hHW₄ hML₄ hAns₄
    have hwr₁₅ : MemOnlyWrites y₁.mem y₅.mem
        (bFwd x.numStates x.numSymbols) (bIn x.numStates x.numSymbols) :=
      (hwr₁₄.mono le_rfl (by simp only [bIn_eq]; omega)).trans
        (hwr₅.mono (by simp only [bA_eq, bBack_eq, bI_eq]; omega) le_rfl)
    have hin₅ : InputMem x y₅.mem := hin₁.of_memOnlyWrites hwr₁₅ le_rfl
    have hEq0 : EquivLayerOk x N y₅.mem 0 := by
      refine ⟨fun q ↦ ?_, fun q ↦ ?_, ?_⟩
      · simp only [Nat.zero_mul, Nat.add_zero, reachIn_zero, Set.mem_singleton_iff]
        rw [hwr₁₅ _ (by omega)]
        exact hIn0 q
      · simp only [Nat.zero_mul, Nat.add_zero, reachOut_zero, Set.mem_empty_iff_false]
        have hge :
            bIn x.numStates x.numSymbols + x.numStates ≤
              bOut x.numStates x.numSymbols + q.val := by
          have := Nat.le_mul_self x.numStates; simp only [bOut_eq]; omega
        have hlt : bOut x.numStates x.numSymbols + q.val < memEnd x.numStates x.numSymbols := by
          have := Nat.le_mul_self x.numStates; simp only [memEnd_eq_bFall, bFall_eq]; omega
        rw [hwr₁₅ _ (by simp only [bOut_eq]; omega), hZ_InEnd _ hge hlt]
        exact flag_zero_of_not id
      · simp only [Nat.add_zero, fallOffIn_zero]
        have hge : bIn x.numStates x.numSymbols + x.numStates ≤ bFall x.numStates x.numSymbols := by
          have := Nat.le_mul_self x.numStates; simp only [bFall_eq, bOut_eq]; omega
        have hlt : bFall x.numStates x.numSymbols < memEnd x.numStates x.numSymbols := by
          simp only [memEnd_eq_bFall]; omega
        rw [hwr₁₅ _ (by simp only [bFall_eq, bOut_eq]; omega), hZ_InEnd _ hge hlt]
        exact flag_zero_of_not id
    have hZ_InOut₅ : ZeroOn y₅.mem (bIn x.numStates x.numSymbols + x.numStates)
        (bOut x.numStates x.numSymbols) :=
      hwr₁₅.preserves_zeroOn
        (fun a h1 h2 ↦ hZ_InEnd a h1 (by simp only [memEnd_eq_bFall, bFall_eq]; omega))
        (Or.inr (by omega))
    have hZ_OutFall₅ : ZeroOn y₅.mem (bOut x.numStates x.numSymbols + x.numStates)
        (bFall x.numStates x.numSymbols) :=
      hwr₁₅.preserves_zeroOn
        (fun a h1 h2 ↦ hZ_InEnd a (by
          have := Nat.le_mul_self x.numStates; simp only [bOut_eq] at h1; omega)
          (by simp only [memEnd_eq_bFall]; omega))
        (Or.inr (by simp only [bOut_eq]; omega))
    have hZ_FallEnd₅ : ZeroOn y₅.mem (bFall x.numStates x.numSymbols + 1)
        (memEnd x.numStates x.numSymbols) :=
      hwr₁₅.preserves_zeroOn
        (fun a h1 h2 ↦ hZ_InEnd a (by
          have := Nat.le_mul_self x.numStates; simp only [bFall_eq, bOut_eq] at h1; omega) h2)
        (Or.inr (by simp only [bFall_eq, bOut_eq]; omega))
    obtain ⟨y₆, hy₆, hreg₆, hwr₆, _, hML₆, hAns₆, hEqs₆⟩ :=
      codeEquivStep_spec x hw hN_lt hreg₅ hin₅ hLs₅ hEq0 hZ_InOut₅ hZ_OutFall₅ hZ_FallEnd₅
        hHW₅ hML₅ hAns₅
    have hwr₃₆ : MemOnlyWrites y₃.mem y₆.mem
        (bBack x.numStates x.numSymbols) (memEnd x.numStates x.numSymbols) :=
      ((hwr₄.mono le_rfl (by simp only [memEnd_eq_bFall, bFall_eq, bOut_eq, bIn_eq]; omega)).trans
        (hwr₅.mono (by simp only [bA_eq]; omega)
          (by simp only [memEnd_eq_bFall, bFall_eq, bOut_eq]; omega))).trans
        (hwr₆.mono (by simp only [bIn_eq, bA_eq]; omega) le_rfl)
    have hin₆ : InputMem x y₆.mem :=
      hin₃.of_memOnlyWrites hwr₃₆ (by simp only [bBack_eq, bI_eq]; omega)
    have hIs₆ : ∀ t < x.numStates, ILayerOk x y₆.mem t :=
      fun t ht ↦ (hIs₃ t ht).of_memOnlyWrites ht hwr₃₆ (Or.inl le_rfl)
    obtain ⟨y₇, hy₇, hAns₇⟩ :=
      codeEquivCheck_spec x hw hN_lt hreg₆ hin₆ hIs₆ hEqs₆ hML₆ hAns₆
    have hcond : (Cond.eq rHasWord rOne).Holds y₃ := by
      simp only [Cond.holds_eq, hhw1, hreg₃.one]
    have hbranch := ExecWithin.branch_pos (neg := .op (.const rAns 1)) hcond
      (hy₄.seq (hy₅.seq (hy₆.seq hy₇)))
    have hfull : ExecWithin w bandwidth1Decider (.init x.encode) y₇
        (80 * x.numStates ^ 2 * x.numSymbols + 244 * x.numStates ^ 2) :=
      (hy₁.seq (hy₂.seq (hy₃.seq hbranch))).mono (total_time_bound_nonempty hn hN_lt)
    refine ⟨y₇, hfull, hAns₇.1, hAns₇.2.trans ?_⟩
    have hch := isBandwidthOne_iff_layeredCheck x.toPartialDFA x.toPartialDFA_finite hne
    dsimp only at hch
    exact hch.symm
  · have hhw0 : y₃.regs rHasWord = 0 := flag_eq_zero hHW₃ hne
    have hcond : ¬ (Cond.eq rHasWord rOne).Holds y₃ := by
      simp only [Cond.holds_eq, hhw0, hreg₃.one]; omega
    have hfit1 : Fits w 1 := hw_exp.of_le (by omega)
    have hbranch := ExecWithin.branch_neg
      (pos := .seq codeBack (.seq codeLetters (.seq codeEquivStep codeEquivCheck)))
      hcond (ExecWithin.const (d := rAns) hfit1)
    have hfull : ExecWithin w bandwidth1Decider (.init x.encode) (y₃.set rAns 1)
        (80 * x.numStates ^ 2 * x.numSymbols + 244 * x.numStates ^ 2) :=
      (hy₁.seq (hy₂.seq (hy₃.seq hbranch))).mono (total_time_bound_empty hn)
    have hempty : x.toPartialDFA.accepts = (0 : Language (Fin x.numSymbols)) := by
      ext w
      simp only [Language.notMem_zero, iff_false]
      intro hwM
      exact hne ⟨w, hwM⟩
    refine ⟨y₃.set rAns 1, hfull, by wram_simp, ?_⟩
    wram_simp
    rw [hempty]
    exact ⟨fun _ ↦ isBandwidthDFALanguage_one_zero (Fin x.numSymbols), fun _ ↦ trivial⟩

/-- **Fixed-program decision certificate (`Program.DecidesInTime`)** for Theorem `bandwidth1DFA`
(`main.tex:403-407`): at every word size `w ≥ logWidth 3 x.encode.length`, the compiled program
`bandwidth1Decider.program BW1Reg.rAns` decides bandwidth-1 recognizability within
`325 |Q|^2 (|Σ| + 1)` instructions (the final `halt` included). -/
theorem bandwidth1Decider_decidesInTime :
    (bandwidth1Decider.program BW1Reg.rAns).DecidesInTime
      (fun _ (x : FiniteDFAInput) ↦ x.encode)
      {x : FiniteDFAInput | IsBandwidthDFALanguage 1 x.toPartialDFA.accepts}
      (fun x _ ↦ 325 * x.numStates ^ 2 * (x.numSymbols + 1))
      (fun x w ↦ logWidth 3 x.encode.length ≤ w) :=
  (bandwidth1Decider.decidesInTime_program
    (encode := fun _ (x : FiniteDFAInput) ↦ x.encode)
    (allowed := fun x w ↦ logWidth 3 x.encode.length ≤ w)
    (time := fun x _ ↦ 80 * x.numStates ^ 2 * x.numSymbols + 244 * x.numStates ^ 2)
    (A := {x : FiniteDFAInput | IsBandwidthDFALanguage 1 x.toPartialDFA.accepts})
    BW1Reg.rAns
    fun x _ hw _ ↦ bandwidth1Decider_answers x (x.fits_memEnd hw)).mono
    (fun x _ ↦ by
      have hn : 1 ≤ x.numStates := x.numStates_pos
      have h1 : 1 ≤ x.numStates ^ 2 := by nlinarith
      nlinarith)
    (fun _ _ h ↦ h)

/-- **Theorem `bandwidth1DFA` (`main.tex:403-407`, sharp $O(|Q|^2 |\Sigma|)$ uniform bound).**
Deciding whether a finite-language DFA `M` accepts a bandwidth-1 language is uniformly decidable
on the standard Word RAM within `325 |Q|^2 (|Σ| + 1)` instructions (hence `O(|Q|^3 |Σ|)`). -/
theorem bandwidth1DFA_uniformDecidableInTime_quadratic :
    UniformDecidableInTimeLogWord .standard
      {x : FiniteDFAInput | IsBandwidthDFALanguage 1 x.toPartialDFA.accepts}
      (fun _ x ↦ x.encode)
      (fun x ↦ x.encode.length)
      (fun x _ ↦ 325 * x.numStates ^ 2 * (x.numSymbols + 1)) :=
  ⟨3, by decide, 27, bandwidth1Decider.program BW1Reg.rAns,
    bandwidth1Decider_decidesInTime,
    inputAdmissible_of_widthIndependent FiniteDFAInput.encode
      (fun x ↦ logWidth 3 x.encode.length)⟩

/-- **Theorem `bandwidth1DFA` (`main.tex:403-407`, cubic $O(|Q|^3 (|\Sigma| + 1))$ bound).** -/
theorem bandwidth1DFA_uniformDecidableInTime :
    UniformDecidableInTimeLogWord .standard
      {x : FiniteDFAInput | IsBandwidthDFALanguage 1 x.toPartialDFA.accepts}
      (fun _ x ↦ x.encode)
      (fun x ↦ x.encode.length)
      (fun x _ ↦ 325 * x.numStates ^ 3 * (x.numSymbols + 1)) :=
  ⟨3, by decide, 27, bandwidth1Decider.program BW1Reg.rAns,
    bandwidth1Decider_decidesInTime.mono
      (fun x _ ↦ by
        have hn : 1 ≤ x.numStates := x.numStates_pos
        have hsq : x.numStates ^ 2 ≤ x.numStates ^ 3 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hn
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 325 hsq))
      (fun _ _ h ↦ h),
    inputAdmissible_of_widthIndependent FiniteDFAInput.encode
      (fun x ↦ logWidth 3 x.encode.length)⟩

/-- **Theorem `bandwidth1DFA` (`main.tex:403-407`, verbatim $O(|Q|^3 |\Sigma|)$ bound on nonempty
alphabets $|\Sigma| \ge 1$).** -/
theorem bandwidth1DFA_uniformDecidableInTime_nonemptyAlphabet :
    UniformDecidableInTimeLogWord .standard
      {x : {x : FiniteDFAInput // 0 < x.numSymbols} |
        IsBandwidthDFALanguage 1 x.1.toPartialDFA.accepts}
      (fun _ x ↦ x.1.encode)
      (fun x ↦ x.1.encode.length)
      (fun x _ ↦ 325 * x.1.numStates ^ 3 * x.1.numSymbols) := by
  refine ⟨3, by decide, 27, bandwidth1Decider.program BW1Reg.rAns, ?_,
    inputAdmissible_of_widthIndependent
      (fun (x : {x : FiniteDFAInput // 0 < x.numSymbols}) ↦ x.1.encode)
      (fun x ↦ logWidth 3 x.1.encode.length)⟩
  intro x w hw _
  have hbase := (bandwidth1Decider_answers x.1 (x.1.fits_memEnd hw)).program
  refine hbase.mono ?_
  have hn : 1 ≤ x.1.numStates := x.1.numStates_pos
  have hm : 1 ≤ x.1.numSymbols := x.2
  have h1 : 1 ≤ x.1.numStates ^ 2 := by nlinarith
  have hsq : x.1.numStates ^ 2 ≤ x.1.numStates ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hn
  have hm1 : x.1.numStates ^ 2 ≤ x.1.numStates ^ 2 * x.1.numSymbols :=
    Nat.le_mul_of_pos_right _ hm
  have hm2 : x.1.numStates ^ 2 * x.1.numSymbols ≤ x.1.numStates ^ 3 * x.1.numSymbols :=
    Nat.mul_le_mul_right _ hsq
  nlinarith

/-- Direct corollary of Theorem `bandwidth1DFA` for total `Mathlib.DFA` instances accepting finite
languages. -/
theorem bandwidth1DFA_decides_ofDFA {n m : ℕ} (M : DFA (Fin m) (Fin n))
    (hfin : M.accepts.Finite) {w : ℕ}
    (hw : logWidth 3 (FiniteDFAInput.ofDFA M hfin).encode.length ≤ w) :
    (bandwidth1Decider.program BW1Reg.rAns).Answers w (FiniteDFAInput.ofDFA M hfin).encode
      (IsBandwidthDFALanguage 1 M.accepts)
      (325 * n ^ 3 * (m + 1)) := by
  have h : (bandwidth1Decider.program BW1Reg.rAns).Answers w (FiniteDFAInput.ofDFA M hfin).encode
      (IsBandwidthDFALanguage 1 (FiniteDFAInput.ofDFA M hfin).toPartialDFA.accepts)
      (325 * n ^ 2 * (m + 1)) :=
    bandwidth1Decider_decidesInTime (FiniteDFAInput.ofDFA M hfin) w hw
      ((FiniteDFAInput.ofDFA M hfin).inputFits hw)
  have hcongr : IsBandwidthDFALanguage 1 (FiniteDFAInput.ofDFA M hfin).toPartialDFA.accepts ↔
      IsBandwidthDFALanguage 1 M.accepts := by
    rw [FiniteDFAInput.ofDFA_toPartialDFA_accepts]
    rfl
  refine (h.congr hcongr).mono ?_
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  have hsq : n ^ 2 ≤ n ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hn
  exact Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_left 325 hsq)

/-- Direct corollary of Theorem `bandwidth1DFA` for total `Cslib.Automata.DA.FinAcc` instances
accepting finite languages. -/
theorem bandwidth1DFA_decides_ofDAFinAcc {n m : ℕ}
    (M : Cslib.Automata.DA.FinAcc (Fin n) (Fin m))
    (hfin : (Cslib.Automata.Acceptor.language M).Finite) {w : ℕ}
    (hw : logWidth 3 (FiniteDFAInput.ofDAFinAcc M hfin).encode.length ≤ w) :
    (bandwidth1Decider.program BW1Reg.rAns).Answers w (FiniteDFAInput.ofDAFinAcc M hfin).encode
      (IsBandwidthDFALanguage 1 (Cslib.Automata.Acceptor.language M))
      (325 * n ^ 3 * (m + 1)) := by
  have h : (bandwidth1Decider.program BW1Reg.rAns).Answers w
      (FiniteDFAInput.ofDAFinAcc M hfin).encode
      (IsBandwidthDFALanguage 1 (FiniteDFAInput.ofDAFinAcc M hfin).toPartialDFA.accepts)
      (325 * n ^ 2 * (m + 1)) :=
    bandwidth1Decider_decidesInTime (FiniteDFAInput.ofDAFinAcc M hfin) w hw
      ((FiniteDFAInput.ofDAFinAcc M hfin).inputFits hw)
  have hcongr :
      IsBandwidthDFALanguage 1 (FiniteDFAInput.ofDAFinAcc M hfin).toPartialDFA.accepts ↔
        IsBandwidthDFALanguage 1 (Cslib.Automata.Acceptor.language M) := by
    rw [FiniteDFAInput.ofDAFinAcc_toPartialDFA_accepts]
    rfl
  refine (h.congr hcongr).mono ?_
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  have hsq : n ^ 2 ≤ n ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hn
  exact Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_left 325 hsq)

/-! ## Joint Non-Vacuity Witnesses (Positive and Negative Instances) -/

/-- Concrete 2-state, 2-symbol finite-language DFA accepting `{[0], [1]}` (bandwidth 1). -/
def singleLetterInput : FiniteDFAInput where
  numStates := 2
  numSymbols := 2
  start := 0
  accept q := q.val == 1
  step q _ := if q.val == 0 then some ⟨1, by decide⟩ else none
  start_lt := by decide
  finite_accepts := by
    let P : PartialDFA (Fin 2) (Fin 2) :=
      { step := fun q _ ↦ if q.val == 0 then some ⟨1, by decide⟩ else none
        start := ⟨0, by decide⟩
        accept := {q | (q.val == 1) = true} }
    have hsub : ∀ w : List (Fin 2), w ∈ P.accepts →
        w ∈ ({[0], [1]} : Set (List (Fin 2))) := by
      intro w hw
      obtain ⟨r, hr, hev⟩ := (P.mem_accepts w).mp hw
      cases w with
      | nil =>
        have hr0 : (⟨0, by decide⟩ : Fin 2) = r := by
          simpa [P, PartialDFA.eval_nil] using hev
        subst hr0; simp [P] at hr
      | cons a u =>
        cases u with
        | nil =>
          fin_cases a <;> simp
        | cons b v =>
          simp [P, PartialDFA.eval_cons, PartialDFA.evalFrom_cons] at hev
    exact (Set.toFinite ({[0], [1]} : Set (List (Fin 2)))).subset hsub

/-- Non-vacuity witness: `singleLetterInput` is a positive YES instance accepted by
`bandwidth1Decider` with a nonempty binary alphabet. -/
theorem singleLetterInput_isBandwidthOne :
    0 < singleLetterInput.numSymbols ∧
      IsBandwidthDFALanguage 1 singleLetterInput.toPartialDFA.accepts := by
  refine ⟨by decide, ?_⟩
  refine isBandwidthDFALanguage_iff.mpr
    ⟨singleLetterInput.numStates, singleLetterInput.toPartialDFA, ?_, rfl⟩
  refine (PartialDFA.hasBandwidth_iff _ 1).mpr
    ⟨Nat.zero_lt_one, singleLetterInput.numStates, Equiv.refl _, ?_⟩
  intro q a q' hstep
  rw [FiniteDFAInput.toPartialDFA_step] at hstep
  fin_cases q <;> fin_cases q' <;> simp [singleLetterInput] at hstep
  decide

/-- Concrete 4-state, 2-symbol finite-language DFA accepting `{[0, 0], [1, 1]}` (a non-bandwidth-1
finite language). -/
def eqPairInput : FiniteDFAInput where
  numStates := 4
  numSymbols := 2
  start := 0
  accept q := q.val == 3
  step q a :=
    if q.val == 0 then
      if a.val == 0 then some ⟨1, by decide⟩ else some ⟨2, by decide⟩
    else if q.val == 1 then
      if a.val == 0 then some ⟨3, by decide⟩ else none
    else if q.val == 2 then
      if a.val == 1 then some ⟨3, by decide⟩ else none
    else none
  start_lt := by decide
  finite_accepts := by
    let P : PartialDFA (Fin 4) (Fin 2) :=
      { step := fun q a ↦
          if q.val == 0 then
            if a.val == 0 then some ⟨1, by decide⟩ else some ⟨2, by decide⟩
          else if q.val == 1 then
            if a.val == 0 then some ⟨3, by decide⟩ else none
          else if q.val == 2 then
            if a.val == 1 then some ⟨3, by decide⟩ else none
          else none
        start := ⟨0, by decide⟩
        accept := {q | (q.val == 3) = true} }
    have hsub : ∀ w : List (Fin 2), w ∈ P.accepts →
        w ∈ ({[0, 0], [1, 1]} : Set (List (Fin 2))) := by
      intro w hw
      obtain ⟨r, hr, hev⟩ := (P.mem_accepts w).mp hw
      cases w with
      | nil =>
        have hr0 : (⟨0, by decide⟩ : Fin 4) = r := by
          simpa [P, PartialDFA.eval_nil] using hev
        subst hr0; simp [P] at hr
      | cons a u =>
        cases u with
        | nil =>
          fin_cases a
          · have hr1 : (⟨1, by decide⟩ : Fin 4) = r := by
              simpa [P, PartialDFA.eval_cons, PartialDFA.evalFrom_cons] using hev
            subst hr1; simp [P] at hr
          · have hr2 : (⟨2, by decide⟩ : Fin 4) = r := by
              simpa [P, PartialDFA.eval_cons, PartialDFA.evalFrom_cons] using hev
            subst hr2; simp [P] at hr
        | cons b v =>
          cases v with
          | nil =>
            fin_cases a <;> fin_cases b <;>
              simp [P, PartialDFA.eval_cons, PartialDFA.evalFrom_cons] at hev ⊢
          | cons c t =>
            fin_cases a <;> fin_cases b <;>
              simp [P, PartialDFA.eval_cons, PartialDFA.evalFrom_cons] at hev
    exact (Set.toFinite ({[0, 0], [1, 1]} : Set (List (Fin 2)))).subset hsub

/-- Non-vacuity witness: `eqPairInput` accepts `{[0, 0], [1, 1]}` and is a negative NO instance
rejected by `bandwidth1Decider` (since `[0, 1]` would also be forced into any positional language
containing `[0, 0]` and `[1, 1]`). -/
theorem eqPairInput_not_isBandwidthOne :
    0 < eqPairInput.numSymbols ∧
      ¬ IsBandwidthDFALanguage 1 eqPairInput.toPartialDFA.accepts := by
  refine ⟨by decide, ?_⟩
  have h00 : [⟨0, by decide⟩, ⟨0, by decide⟩] ∈ eqPairInput.toPartialDFA.accepts := by
    rw [PartialDFA.mem_accepts]
    refine ⟨⟨3, by decide⟩, by rw [FiniteDFAInput.toPartialDFA_accept]; simp [eqPairInput], ?_⟩
    simp [PartialDFA.eval_cons, PartialDFA.evalFrom_cons, FiniteDFAInput.toPartialDFA_start,
      FiniteDFAInput.toPartialDFA_step, eqPairInput]
  have h11 : [⟨1, by decide⟩, ⟨1, by decide⟩] ∈ eqPairInput.toPartialDFA.accepts := by
    rw [PartialDFA.mem_accepts]
    refine ⟨⟨3, by decide⟩, by rw [FiniteDFAInput.toPartialDFA_accept]; simp [eqPairInput], ?_⟩
    simp [PartialDFA.eval_cons, PartialDFA.evalFrom_cons, FiniteDFAInput.toPartialDFA_start,
      FiniteDFAInput.toPartialDFA_step, eqPairInput]
  have h01 : [⟨0, by decide⟩, ⟨1, by decide⟩] ∉ eqPairInput.toPartialDFA.accepts := by
    rw [PartialDFA.mem_accepts]
    rintro ⟨r, -, hev⟩
    simp [PartialDFA.eval_cons, PartialDFA.evalFrom_cons, FiniteDFAInput.toPartialDFA_start,
      FiniteDFAInput.toPartialDFA_step, eqPairInput] at hev
  intro h1
  have hne : eqPairInput.toPartialDFA.accepts.Nonempty := ⟨_, h00⟩
  have hmax : maxWordLen eqPairInput.toPartialDFA.accepts = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw, hwlen⟩ :=
        exists_mem_length_eq_maxWordLen eqPairInput.toPartialDFA_finite hne
      rw [← hwlen]
      obtain ⟨r, -, hev⟩ := (eqPairInput.toPartialDFA.mem_accepts w).mp hw
      cases w with
      | nil => simp
      | cons a u =>
        cases u with
        | nil => simp
        | cons b v =>
          cases v with
          | nil => simp
          | cons c t =>
            have hsp : a :: b :: c :: t = [a, b] ++ (c :: t) := rfl
            rw [hsp, PartialDFA.eval_append] at hev
            cases hab : eqPairInput.toPartialDFA.eval [a, b] with
            | none => simp [hab] at hev
            | some q =>
              rw [hab, Option.bind_some, PartialDFA.evalFrom_cons,
                FiniteDFAInput.toPartialDFA_step] at hev
              have hq3 : q = ⟨3, by decide⟩ := by
                fin_cases a <;> fin_cases b
                · exact Option.some.inj (by
                    simpa [PartialDFA.eval_cons, PartialDFA.evalFrom_cons,
                      FiniteDFAInput.toPartialDFA_start, FiniteDFAInput.toPartialDFA_step,
                      eqPairInput] using hab.symm)
                · simp [PartialDFA.eval_cons, PartialDFA.evalFrom_cons,
                    FiniteDFAInput.toPartialDFA_start, FiniteDFAInput.toPartialDFA_step,
                    eqPairInput] at hab
                · simp [PartialDFA.eval_cons, PartialDFA.evalFrom_cons,
                    FiniteDFAInput.toPartialDFA_start, FiniteDFAInput.toPartialDFA_step,
                    eqPairInput] at hab
                · exact Option.some.inj (by
                    simpa [PartialDFA.eval_cons, PartialDFA.evalFrom_cons,
                      FiniteDFAInput.toPartialDFA_start, FiniteDFAInput.toPartialDFA_step,
                      eqPairInput] using hab.symm)
              subst hq3
              simp [eqPairInput] at hev
    · exact le_maxWordLen_of_mem eqPairInput.toPartialDFA_finite h00
  have heq := (isBandwidthOne_iff_eq_canonical eqPairInput.toPartialDFA
    eqPairInput.toPartialDFA_finite hne).mp h1
  rw [canonicalBandwidthOneDFA_accepts, hmax] at heq
  have hA0 : (⟨0, by decide⟩ : Fin eqPairInput.numSymbols) ∈
      maxLenLetters eqPairInput.toPartialDFA 2 0 :=
    (mem_maxLenLetters_iff eqPairInput.toPartialDFA (by decide) _).mpr
      ⟨_, h00, rfl, by decide, rfl⟩
  have hA1 : (⟨1, by decide⟩ : Fin eqPairInput.numSymbols) ∈
      maxLenLetters eqPairInput.toPartialDFA 2 1 :=
    (mem_maxLenLetters_iff eqPairInput.toPartialDFA (by decide) _).mpr
      ⟨_, h11, rfl, by decide, rfl⟩
  have hpos01 : wordInPositional (maxLenLetters eqPairInput.toPartialDFA 2)
      [⟨0, by decide⟩, ⟨1, by decide⟩] := by
    have h1 : wordInPositional (maxLenLetters eqPairInput.toPartialDFA 2) [⟨0, by decide⟩] := by
      simpa using (wordInPositional_append_singleton (maxLenLetters eqPairInput.toPartialDFA 2)
        [] ⟨0, by decide⟩).mpr ⟨wordInPositional_nil _, hA0⟩
    exact (wordInPositional_append_singleton (maxLenLetters eqPairInput.toPartialDFA 2)
      [⟨0, by decide⟩] ⟨1, by decide⟩).mpr ⟨h1, hA1⟩
  have h01_mem : [⟨0, by decide⟩, ⟨1, by decide⟩] ∈
      positionalLang 2 (maxLenLetters eqPairInput.toPartialDFA 2)
        (acceptedLengths eqPairInput.toPartialDFA 2) :=
    (mem_positionalLang_iff 2 _ _ _).mpr
      ⟨le_rfl, (mem_acceptedLengths_iff eqPairInput.toPartialDFA le_rfl).mpr ⟨_, h00, rfl⟩, hpos01⟩
  exact h01 (heq.symm ▸ h01_mem)

end Papers.arxiv_2608_24246

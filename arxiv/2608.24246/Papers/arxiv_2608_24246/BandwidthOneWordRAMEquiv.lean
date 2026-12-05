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

public import Papers.arxiv_2608_24246.BandwidthOneWordRAMBack
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-! # Word RAM Verification of Phase 6 (Layered Product-Automaton Equivalence Tables)

Step-counted correctness and disjoint-write frame proof for Phase 6 (`codeEquivStep`) of
`bandwidth1Decider`, computing `ReachIn`, `ReachOut`, and `FallOff` up to layer `N`.

## Main definitions

* `EquivLayerOk`: array-realization invariant for `ReachIn`, `ReachOut`, and `FallOff` at layer `t`.
* `EquivLayerWrites`: disjoint-write frame predicate for iteration `t` of `codeEquivStep`.

## Main results

* `codeEquivStep_spec`: computes `ReachIn`, `ReachOut`, and `FallOff` for all `0 ≤ t ≤ N` within
  `N * (n * (m * 34 + 14) + 18) + 4` instructions, modifying only `[bIn, memEnd)`.
-/

public section

namespace Papers.arxiv_2608_24246

open Cslib.WordRAM BW1Reg

/-! ## Phase 6 Invariants and Helper Lemmas -/

/-- Layer `t` of `ReachIn`, `ReachOut`, and `FallOff` realizes `reachIn`, `reachOut`, and
`fallOffIn` with respect to `A = maxLenLetters x.toPartialDFA N`. -/
@[expose] def EquivLayerOk (x : FiniteDFAInput) (N : ℕ) (mem : ℕ → ℕ) (t : ℕ) : Prop :=
  let A := maxLenLetters x.toPartialDFA N
  (∀ q : Fin x.numStates,
    Flag (mem (bIn x.numStates x.numSymbols + t * x.numStates + q.val))
      (q ∈ reachIn x.toPartialDFA A t)) ∧
  (∀ q : Fin x.numStates,
    Flag (mem (bOut x.numStates x.numSymbols + t * x.numStates + q.val))
      (q ∈ reachOut x.toPartialDFA A t)) ∧
  Flag (mem (bFall x.numStates x.numSymbols + t))
    (fallOffIn x.toPartialDFA A t)

/-- Memory `m₂` agrees with `m₁` outside layer `t + 1` of `ReachIn`, `ReachOut`, and `FallOff`. -/
@[expose] def EquivLayerWrites (n m t : ℕ) (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ addr,
    ¬ (bIn n m + (t + 1) * n ≤ addr ∧ addr < bIn n m + (t + 2) * n) →
    ¬ (bOut n m + (t + 1) * n ≤ addr ∧ addr < bOut n m + (t + 2) * n) →
    addr ≠ bFall n m + (t + 1) →
    m₂ addr = m₁ addr

private theorem EquivLayerWrites.refl (n m t : ℕ) (mem : ℕ → ℕ) :
    EquivLayerWrites n m t mem mem :=
  fun _ _ _ _ ↦ rfl

private theorem EquivLayerWrites.trans {n m t : ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : EquivLayerWrites n m t m₁ m₂) (h₂ : EquivLayerWrites n m t m₂ m₃) :
    EquivLayerWrites n m t m₁ m₃ :=
  fun a h1 h2 h3 ↦ (h₂ a h1 h2 h3).trans (h₁ a h1 h2 h3)

private theorem EquivLayerWrites.to_memOnlyWrites {n m t : ℕ} {m₁ m₂ : ℕ → ℕ}
    (ht : t + 1 < n) (h : EquivLayerWrites n m t m₁ m₂) :
    MemOnlyWrites m₁ m₂ (bIn n m) (memEnd n m) := by
  have hmul : (t + 2) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  intro addr hnot
  apply h addr
  · intro hin; apply hnot; simp only [memEnd_eq_bFall, bFall_eq, bOut_eq] at *; omega
  · intro hout; apply hnot; simp only [memEnd_eq_bFall, bFall_eq, bOut_eq] at *; omega
  · intro hfall; apply hnot; simp only [memEnd_eq_bFall, bFall_eq, bOut_eq] at *; omega

private theorem EquivLayerWrites.update_in {n m t : ℕ} {mem : ℕ → ℕ} {q v : ℕ} (hq : q < n) :
    EquivLayerWrites n m t mem (Function.update mem (bIn n m + (t + 1) * n + q) v) := by
  have hstep : (t + 1) * n + n = (t + 2) * n := by linarith
  intro a h1 _ _
  refine Function.update_of_ne (fun heq ↦ h1 ?_) v mem
  rw [heq]; omega

private theorem EquivLayerWrites.update_out {n m t : ℕ} {mem : ℕ → ℕ} {q v : ℕ} (hq : q < n) :
    EquivLayerWrites n m t mem (Function.update mem (bOut n m + (t + 1) * n + q) v) := by
  have hstep : (t + 1) * n + n = (t + 2) * n := by linarith
  intro a _ h2 _
  refine Function.update_of_ne (fun heq ↦ h2 ?_) v mem
  rw [heq]; omega

private theorem EquivLayerWrites.update_fall {n m t : ℕ} {mem : ℕ → ℕ} {v : ℕ} :
    EquivLayerWrites n m t mem (Function.update mem (bFall n m + (t + 1)) v) :=
  fun _ _ _ h3 ↦ Function.update_of_ne h3 v mem

/-! ## Structured Word RAM Code for Phase 6 -/

/-- Phase 6 helper: propagate `ReachIn[t, q]` along symbol `a` into `ReachIn[t + 1]`,
`ReachOut[t + 1]`, or `FallOff[t + 1]`. -/
@[expose] def codeEquivAIn : Code .standard 27 := ram[
  if rRow1 = rOne then [
    if rVal = rOne then [
      if rNxt < rN then [
        rTmp ← rT + rOne;
        rTmp ← rTmp * rN;
        rAddr ← rBIn + rTmp;
        rAddr ← rAddr + rNxt;
        *rAddr ← rOne
      ] else [
        rTmp ← rT + rOne;
        rAddr ← rBFall + rTmp;
        *rAddr ← rOne
      ]
    ] else [
      if rNxt < rN then [
        rTmp ← rT + rOne;
        rTmp ← rTmp * rN;
        rAddr ← rBOut + rTmp;
        rAddr ← rAddr + rNxt;
        *rAddr ← rOne
      ] else [
        rTmp ← rTmp
      ]
    ]
  ] else [
    rTmp ← rTmp
  ]
]

/-- Phase 6 helper: propagate `ReachOut[t, q]` along symbol `a` into `ReachOut[t + 1]`. -/
@[expose] def codeEquivAOut : Code .standard 27 := ram[
  if rRow2 = rOne then [
    if rNxt < rN then [
      rTmp ← rT + rOne;
      rTmp ← rTmp * rN;
      rAddr ← rBOut + rTmp;
      rAddr ← rAddr + rNxt;
      *rAddr ← rOne
    ] else [
      rTmp ← rTmp
    ]
  ] else [
    rTmp ← rTmp
  ]
]

/-- Phase 6 inner symbol step: load `δ(q, a)` and `A[t, a]`, then run `codeEquivAIn` and
`codeEquivAOut`. -/
@[expose] def codeEquivA : Code .standard 27 := ram[
  rTmp ← rQ * rM;
  rAddr ← rBDelta + rTmp;
  rAddr ← rAddr + rA;
  rNxt ← *rAddr;
  rTmp ← rT * rM;
  rAddr ← rBA + rTmp;
  rAddr ← rAddr + rA;
  rVal ← *rAddr;
  ⟪codeEquivAIn⟫;
  ⟪codeEquivAOut⟫;
  rA ← rA + rOne
]

/-- Phase 6 state step: load `ReachIn[t, q]` and `ReachOut[t, q]` and expand all symbols `a`. -/
@[expose] def codeEquivQ : Code .standard 27 := ram[
  rTmp ← rT * rN;
  rAddr ← rBIn + rTmp;
  rAddr ← rAddr + rQ;
  rRow1 ← *rAddr;
  rAddr ← rBOut + rTmp;
  rAddr ← rAddr + rQ;
  rRow2 ← *rAddr;
  rA ← #0;
  while rA < rM do [ ⟪codeEquivA⟫ ];
  rQ ← rQ + rOne
]

/-- Phase 6 layer step: propagate `FallOff[t]` and compute layer `t + 1` of `ReachIn`, `ReachOut`,
and `FallOff`. -/
@[expose] def codeEquivT : Code .standard 27 := ram[
  rAddr ← rBFall + rT;
  rVal ← *rAddr;
  if rVal = rOne then [
    rTmp ← rT + rOne;
    rAddr ← rBFall + rTmp;
    *rAddr ← rOne
  ] else [
    rTmp ← rTmp
  ];
  rQ ← #0;
  while rQ < rN do [ ⟪codeEquivQ⟫ ];
  rT ← rT + rOne
]

/-- Phase 6: Compute layered equivalence tables `ReachIn`, `ReachOut`, `FallOff` up to layer `N`. -/
@[expose] def codeEquivStep : Code .standard 27 := ram[
  rT ← #0;
  while rT < rMaxLen do [ ⟪codeEquivT⟫ ]
]

/-! ## Phase 6: `codeEquivStep` -/

private theorem codeEquivAIn_spec (x : FiniteDFAInput) {w N t q a : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t < N) (hq : q < x.numStates) (ha : a < x.numSymbols)
    (PIn POut : Fin x.numStates → Prop) (PFall : Prop)
    (hInFlag : Prop) {y₀ : Data 27} (hreg₀ : SetupRegs x y₀)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = q) (hA₀ : y₀.regs rA = a)
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1)
    (hR1₀ : Flag (y₀.regs rRow1) hInFlag)
    (hNxt₀ : y₀.regs rNxt = x.encodedStep ⟨q, hq⟩ ⟨a, ha⟩)
    (hVal₀ : Flag (y₀.regs rVal) (⟨a, ha⟩ ∈ maxLenLetters x.toPartialDFA N t))
    (hIn0 : ∀ r : Fin x.numStates,
      Flag (y₀.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val)) (PIn r))
    (hOut0 : ∀ r : Fin x.numStates,
      Flag (y₀.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val)) (POut r))
    (hFall0 : Flag (y₀.mem (bFall x.numStates x.numSymbols + (t + 1))) PFall) :
    ∃ y, ExecWithin w codeEquivAIn y₀ y 12 ∧
      SetupRegs x y ∧ EquivLayerWrites x.numStates x.numSymbols t y₀.mem y.mem ∧
      y.regs rT = t ∧ y.regs rQ = q ∧ y.regs rA = a ∧
      y.regs rRow1 = y₀.regs rRow1 ∧ y.regs rRow2 = y₀.regs rRow2 ∧
      y.regs rNxt = x.encodedStep ⟨q, hq⟩ ⟨a, ha⟩ ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      (∀ r : Fin x.numStates,
        Flag (y.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
          (PIn r ∨ (hInFlag ∧ ⟨a, ha⟩ ∈ maxLenLetters x.toPartialDFA N t ∧
            x.step ⟨q, hq⟩ ⟨a, ha⟩ = some r))) ∧
      (∀ r : Fin x.numStates,
        Flag (y.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
          (POut r ∨ (hInFlag ∧ ⟨a, ha⟩ ∉ maxLenLetters x.toPartialDFA N t ∧
            x.step ⟨q, hq⟩ ⟨a, ha⟩ = some r))) ∧
      Flag (y.mem (bFall x.numStates x.numSymbols + (t + 1)))
        (PFall ∨ (hInFlag ∧ ⟨a, ha⟩ ∈ maxLenLetters x.toPartialDFA N t ∧
          x.step ⟨q, hq⟩ ⟨a, ha⟩ = none)) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hmul1 : (t + 1) * x.numStates ≤ x.numStates * x.numStates :=
    Nat.mul_le_mul_right x.numStates (by omega)
  have hfit_t1 : Fits w (t + 1) := hw_exp.of_le (by omega)
  have hfit_t1n : Fits w ((t + 1) * x.numStates) := hw_exp.of_le (by omega)
  have hfit_in : Fits w (bIn x.numStates x.numSymbols + (t + 1) * x.numStates) :=
    hw_exp.of_le (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
  have hfit_out : Fits w (bOut x.numStates x.numSymbols + (t + 1) * x.numStates) :=
    hw_exp.of_le (by simp only [bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
  have hfit_fall : Fits w (bFall x.numStates x.numSymbols + (t + 1)) :=
    hw_exp.of_le (by simp only [bFall_eq, bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
  by_cases hif : hInFlag
  · have hr1 : y₀.regs rRow1 = 1 := flag_eq_one hR1₀ hif
    by_cases haA : ⟨a, ha⟩ ∈ maxLenLetters x.toPartialDFA N t
    · have hval1 : y₀.regs rVal = 1 := flag_eq_one hVal₀ haA
      cases hs : x.step ⟨q, hq⟩ ⟨a, ha⟩ with
      | some q' =>
        have hnxt' : y₀.regs rNxt = q'.val := by
          simpa [FiniteDFAInput.encodedStep_some hs] using hNxt₀
        have hq'lt : q'.val < x.numStates := q'.isLt
        have ht1q' : (t + 1) * x.numStates + q'.val < x.numStates * x.numStates :=
          mul_add_lt_mul_of_lt (by omega) hq'lt
        have hfit_dst : Fits w (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val) :=
          hw_exp.of_le (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
        refine WP.exists_execWithin ?_
        unfold codeEquivAIn
        wram_exec [hreg₀.one, hreg₀.n, hreg₀.inBase, hT₀, hr1, hval1, hnxt']
        refine ⟨(((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).write _ _), ?_,
          by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hA₀], by wram_simp [hr1],
          by wram_simp, by wram_simp [hNxt₀], by wram_simp [hHW₀], by wram_simp [hML₀],
          by wram_simp [hAns₀], ?_, ?_, ?_⟩
        · wram_simp [Data.write_mem]
          exact EquivLayerWrites.update_in hq'lt
        · intro r
          wram_simp [Data.write_mem]
          by_cases hr : r = q'
          · subst hr
            rw [Function.update_self]
            exact flag_one_of (Or.inr ⟨hif, haA, rfl⟩)
          · have hne : bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
                bIn x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val :=
              fun h ↦ hr (Fin.ext (by omega))
            rw [Function.update_of_ne hne]
            refine flag_congr (hIn0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, hsr⟩ ↦ ?_⟩
            rw [Option.some.injEq] at hsr
            exact absurd hsr.symm hr
        · intro r
          wram_simp [Data.write_mem]
          have hne : bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
              bIn x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val := by
            simp only [bOut_eq]; omega
          rw [Function.update_of_ne hne]
          exact flag_congr (hOut0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hna, _⟩ ↦ absurd haA hna⟩
        · wram_simp [Data.write_mem]
          have hne : bFall x.numStates x.numSymbols + (t + 1) ≠
              bIn x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val := by
            simp only [bFall_eq, bOut_eq]; omega
          rw [Function.update_of_ne hne]
          exact flag_congr hFall0 ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, hsn⟩ ↦ by cases hsn⟩
      | none =>
        have hnxt' : y₀.regs rNxt = x.numStates := by
          simpa [FiniteDFAInput.encodedStep_none hs] using hNxt₀
        refine WP.exists_execWithin ?_
        unfold codeEquivAIn
        wram_exec [hreg₀.one, hreg₀.n, hreg₀.fallBase, hT₀, hr1, hval1, hnxt']
        refine ⟨(((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).write _ _), ?_,
          by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hA₀], by wram_simp [hr1],
          by wram_simp, by wram_simp [hNxt₀], by wram_simp [hHW₀], by wram_simp [hML₀],
          by wram_simp [hAns₀], ?_, ?_, ?_⟩
        · wram_simp [Data.write_mem]
          exact EquivLayerWrites.update_fall
        · intro r
          wram_simp [Data.write_mem]
          have hlt : (t + 1) * x.numStates + r.val < x.numStates * x.numStates :=
            mul_add_lt_mul_of_lt (by omega) r.isLt
          have hne : bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
              bFall x.numStates x.numSymbols + (t + 1) := by
            simp only [bFall_eq, bOut_eq]; omega
          rw [Function.update_of_ne hne]
          exact flag_congr (hIn0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, hsr⟩ ↦ by cases hsr⟩
        · intro r
          wram_simp [Data.write_mem]
          have hlt : (t + 1) * x.numStates + r.val < x.numStates * x.numStates :=
            mul_add_lt_mul_of_lt (by omega) r.isLt
          have hne : bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
              bFall x.numStates x.numSymbols + (t + 1) := by
            simp only [bFall_eq]; omega
          rw [Function.update_of_ne hne]
          exact flag_congr (hOut0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hna, _⟩ ↦ absurd haA hna⟩
        · wram_simp [Data.write_mem, Function.update_self]
          exact flag_one_of (Or.inr ⟨hif, haA⟩)
    · have hval0 : y₀.regs rVal = 0 := flag_eq_zero hVal₀ haA
      cases hs : x.step ⟨q, hq⟩ ⟨a, ha⟩ with
      | some q' =>
        have hnxt' : y₀.regs rNxt = q'.val := by
          simpa [FiniteDFAInput.encodedStep_some hs] using hNxt₀
        have hq'lt : q'.val < x.numStates := q'.isLt
        have ht1q' : (t + 1) * x.numStates + q'.val < x.numStates * x.numStates :=
          mul_add_lt_mul_of_lt (by omega) hq'lt
        have hfit_dst : Fits w (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val) :=
          hw_exp.of_le (by simp only [bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
        refine WP.exists_execWithin ?_
        unfold codeEquivAIn
        wram_exec [hreg₀.one, hreg₀.n, hreg₀.outBase, hT₀, hr1, hval0, hnxt']
        refine ⟨(((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).write _ _), ?_,
          by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hA₀], by wram_simp [hr1],
          by wram_simp, by wram_simp [hNxt₀], by wram_simp [hHW₀], by wram_simp [hML₀],
          by wram_simp [hAns₀], ?_, ?_, ?_⟩
        · wram_simp [Data.write_mem]
          exact EquivLayerWrites.update_out hq'lt
        · intro r
          wram_simp [Data.write_mem]
          have hlt : (t + 1) * x.numStates + r.val < x.numStates * x.numStates :=
            mul_add_lt_mul_of_lt (by omega) r.isLt
          have hne : bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
              bOut x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val := by
            simp only [bOut_eq]; omega
          rw [Function.update_of_ne hne]
          exact flag_congr (hIn0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, ha', _⟩ ↦ absurd ha' haA⟩
        · intro r
          wram_simp [Data.write_mem]
          by_cases hr : r = q'
          · subst hr
            rw [Function.update_self]
            exact flag_one_of (Or.inr ⟨hif, haA, rfl⟩)
          · have hne : bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
                bOut x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val :=
              fun h ↦ hr (Fin.ext (by omega))
            rw [Function.update_of_ne hne]
            refine flag_congr (hOut0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, hsr⟩ ↦ ?_⟩
            rw [Option.some.injEq] at hsr
            exact absurd hsr.symm hr
        · wram_simp [Data.write_mem]
          have hne : bFall x.numStates x.numSymbols + (t + 1) ≠
              bOut x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val := by
            simp only [bFall_eq]; omega
          rw [Function.update_of_ne hne]
          exact flag_congr hFall0 ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, ha', _⟩ ↦ absurd ha' haA⟩
      | none =>
        have hnxt' : y₀.regs rNxt = x.numStates := by
          simpa [FiniteDFAInput.encodedStep_none hs] using hNxt₀
        refine WP.exists_execWithin ?_
        unfold codeEquivAIn
        wram_exec [hreg₀.one, hreg₀.n, hT₀, hr1, hval0, hnxt']
        refine ⟨hreg₀.set_of_ge (by decide) _, EquivLayerWrites.refl _ _ _ _,
          by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hA₀], by wram_simp [hr1],
          by wram_simp, by wram_simp [hNxt₀], by wram_simp [hHW₀], by wram_simp [hML₀],
          by wram_simp [hAns₀],
          fun r ↦ flag_congr (hIn0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, ha', _⟩ ↦ absurd ha' haA⟩,
          fun r ↦ flag_congr (hOut0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, hsr⟩ ↦ by cases hsr⟩,
          flag_congr hFall0 ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, ha', _⟩ ↦ absurd ha' haA⟩⟩
  · have hr0 : y₀.regs rRow1 = 0 := flag_eq_zero hR1₀ hif
    refine WP.exists_execWithin ?_
    unfold codeEquivAIn
    wram_exec [hreg₀.one, hr0]
    refine ⟨hreg₀.set_of_ge (by decide) _, EquivLayerWrites.refl _ _ _ _,
      by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hA₀], by wram_simp [hr0],
      by wram_simp, by wram_simp [hNxt₀], by wram_simp [hHW₀], by wram_simp [hML₀],
      by wram_simp [hAns₀],
      fun r ↦ flag_congr (hIn0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _, _⟩ ↦ absurd h1 hif⟩,
      fun r ↦ flag_congr (hOut0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _, _⟩ ↦ absurd h1 hif⟩,
      flag_congr hFall0 ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _, _⟩ ↦ absurd h1 hif⟩⟩

private theorem codeEquivAOut_spec (x : FiniteDFAInput) {w N t q a : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t < N) (hq : q < x.numStates) (ha : a < x.numSymbols)
    (PIn POut : Fin x.numStates → Prop) (PFall : Prop)
    (hOutFlag : Prop) {y₀ : Data 27} (hreg₀ : SetupRegs x y₀)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = q) (hA₀ : y₀.regs rA = a)
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1)
    (hR2₀ : Flag (y₀.regs rRow2) hOutFlag)
    (hNxt₀ : y₀.regs rNxt = x.encodedStep ⟨q, hq⟩ ⟨a, ha⟩)
    (hIn0 : ∀ r : Fin x.numStates,
      Flag (y₀.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val)) (PIn r))
    (hOut0 : ∀ r : Fin x.numStates,
      Flag (y₀.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val)) (POut r))
    (hFall0 : Flag (y₀.mem (bFall x.numStates x.numSymbols + (t + 1))) PFall) :
    ∃ y, ExecWithin w codeEquivAOut y₀ y 10 ∧
      SetupRegs x y ∧ EquivLayerWrites x.numStates x.numSymbols t y₀.mem y.mem ∧
      y.regs rT = t ∧ y.regs rQ = q ∧ y.regs rA = a ∧
      y.regs rRow1 = y₀.regs rRow1 ∧ y.regs rRow2 = y₀.regs rRow2 ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      (∀ r : Fin x.numStates,
        Flag (y.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val)) (PIn r)) ∧
      (∀ r : Fin x.numStates,
        Flag (y.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
          (POut r ∨ (hOutFlag ∧ x.step ⟨q, hq⟩ ⟨a, ha⟩ = some r))) ∧
      Flag (y.mem (bFall x.numStates x.numSymbols + (t + 1))) PFall := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hmul1 : (t + 1) * x.numStates ≤ x.numStates * x.numStates :=
    Nat.mul_le_mul_right x.numStates (by omega)
  have hfit_t1 : Fits w (t + 1) := hw_exp.of_le (by omega)
  have hfit_t1n : Fits w ((t + 1) * x.numStates) := hw_exp.of_le (by omega)
  have hfit_out : Fits w (bOut x.numStates x.numSymbols + (t + 1) * x.numStates) :=
    hw_exp.of_le (by simp only [bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
  by_cases hof : hOutFlag
  · have hr2 : y₀.regs rRow2 = 1 := flag_eq_one hR2₀ hof
    cases hs : x.step ⟨q, hq⟩ ⟨a, ha⟩ with
    | some q' =>
      have hnxt' : y₀.regs rNxt = q'.val := by
        simpa [FiniteDFAInput.encodedStep_some hs] using hNxt₀
      have hq'lt : q'.val < x.numStates := q'.isLt
      have ht1q' : (t + 1) * x.numStates + q'.val < x.numStates * x.numStates :=
        mul_add_lt_mul_of_lt (by omega) hq'lt
      have hfit_dst : Fits w (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val) :=
        hw_exp.of_le (by simp only [bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      refine WP.exists_execWithin ?_
      unfold codeEquivAOut
      wram_exec [hreg₀.one, hreg₀.n, hreg₀.outBase, hT₀, hr2, hnxt']
      refine ⟨(((((hreg₀.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
        (by decide) _).set_of_ge (by decide) _).write _ _), ?_,
        by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hA₀], by wram_simp,
        by wram_simp [hr2], by wram_simp [hHW₀], by wram_simp [hML₀], by wram_simp [hAns₀],
        ?_, ?_, ?_⟩
      · wram_simp [Data.write_mem]
        exact EquivLayerWrites.update_out hq'lt
      · intro r
        wram_simp [Data.write_mem]
        have hlt : (t + 1) * x.numStates + r.val < x.numStates * x.numStates :=
          mul_add_lt_mul_of_lt (by omega) r.isLt
        have hne : bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
            bOut x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val := by
          simp only [bOut_eq]; omega
        rw [Function.update_of_ne hne]
        exact hIn0 r
      · intro r
        wram_simp [Data.write_mem]
        by_cases hr : r = q'
        · subst hr
          rw [Function.update_self]
          exact flag_one_of (Or.inr ⟨hof, rfl⟩)
        · have hne : bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val ≠
              bOut x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val :=
            fun h ↦ hr (Fin.ext (by omega))
          rw [Function.update_of_ne hne]
          refine flag_congr (hOut0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hsr⟩ ↦ ?_⟩
          rw [Option.some.injEq] at hsr
          exact absurd hsr.symm hr
      · wram_simp [Data.write_mem]
        have hne : bFall x.numStates x.numSymbols + (t + 1) ≠
            bOut x.numStates x.numSymbols + (t + 1) * x.numStates + q'.val := by
          simp only [bFall_eq]; omega
        rw [Function.update_of_ne hne]
        exact hFall0
    | none =>
      have hnxt' : y₀.regs rNxt = x.numStates := by
        simpa [FiniteDFAInput.encodedStep_none hs] using hNxt₀
      refine WP.exists_execWithin ?_
      unfold codeEquivAOut
      wram_exec [hreg₀.one, hreg₀.n, hr2, hnxt']
      refine ⟨hreg₀.set_of_ge (by decide) _, EquivLayerWrites.refl _ _ _ _,
        by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hA₀], by wram_simp,
        by wram_simp [hr2], by wram_simp [hHW₀], by wram_simp [hML₀], by wram_simp [hAns₀],
        hIn0,
        fun r ↦ flag_congr (hOut0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hsr⟩ ↦ by cases hsr⟩,
        hFall0⟩
  · have hr0 : y₀.regs rRow2 = 0 := flag_eq_zero hR2₀ hof
    refine WP.exists_execWithin ?_
    unfold codeEquivAOut
    wram_exec [hreg₀.one, hr0]
    refine ⟨hreg₀.set_of_ge (by decide) _, EquivLayerWrites.refl _ _ _ _,
      by wram_simp [hT₀], by wram_simp [hQ₀], by wram_simp [hA₀], by wram_simp,
      by wram_simp [hr0], by wram_simp [hHW₀], by wram_simp [hML₀], by wram_simp [hAns₀],
      hIn0,
      fun r ↦ flag_congr (hOut0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨h1, _⟩ ↦ absurd h1 hof⟩,
      hFall0⟩

private theorem codeEquivA_loop_spec (x : FiniteDFAInput) {w N t q : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t < N) (hq : q < x.numStates)
    (PIn0 POut0 : Fin x.numStates → Prop) (PFall0 : Prop)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hArow₀ : LetterRowOk x N y₀.mem t)
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = q) (hA₀ : y₀.regs rA = 0)
    (hR1₀ : Flag (y₀.regs rRow1)
      ((⟨q, hq⟩ : Fin x.numStates) ∈ reachIn x.toPartialDFA (maxLenLetters x.toPartialDFA N) t))
    (hR2₀ : Flag (y₀.regs rRow2)
      ((⟨q, hq⟩ : Fin x.numStates) ∈ reachOut x.toPartialDFA (maxLenLetters x.toPartialDFA N) t))
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1)
    (hIn0 : ∀ r : Fin x.numStates,
      Flag (y₀.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val)) (PIn0 r))
    (hOut0 : ∀ r : Fin x.numStates,
      Flag (y₀.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val)) (POut0 r))
    (hFall0 : Flag (y₀.mem (bFall x.numStates x.numSymbols + (t + 1))) PFall0) :
    let A := maxLenLetters x.toPartialDFA N
    let qFin : Fin x.numStates := ⟨q, hq⟩
    ∃ y, ExecWithin w (.loop (.lt rA rM) codeEquivA) y₀ y (x.numSymbols * 34 + 2) ∧
      SetupRegs x y ∧ EquivLayerWrites x.numStates x.numSymbols t y₀.mem y.mem ∧
      y.regs rT = t ∧ y.regs rQ = q ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      (∀ r : Fin x.numStates,
        Flag (y.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
          (PIn0 r ∨ (qFin ∈ reachIn x.toPartialDFA A t ∧
            ∃ a : Fin x.numSymbols, a ∈ A t ∧ x.step qFin a = some r))) ∧
      (∀ r : Fin x.numStates,
        Flag (y.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
          (POut0 r ∨
            (qFin ∈ reachIn x.toPartialDFA A t ∧
              ∃ a : Fin x.numSymbols, a ∉ A t ∧ x.step qFin a = some r) ∨
            (qFin ∈ reachOut x.toPartialDFA A t ∧
              ∃ a : Fin x.numSymbols, x.step qFin a = some r))) ∧
      Flag (y.mem (bFall x.numStates x.numSymbols + (t + 1)))
        (PFall0 ∨ (qFin ∈ reachIn x.toPartialDFA A t ∧
          ∃ a : Fin x.numSymbols, a ∈ A t ∧ x.step qFin a = none)) := by
  intro A qFin
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hmn : x.numSymbols ≤ x.numStates * x.numSymbols := numSymbols_le_mul x
  have hqm_le : q * x.numSymbols ≤ x.numStates * x.numSymbols :=
    Nat.mul_le_mul_right x.numSymbols (by omega)
  have htm_le : t * x.numSymbols ≤ x.numStates * x.numSymbols :=
    Nat.mul_le_mul_right x.numSymbols (by omega)
  let Inv (a : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧ EquivLayerWrites x.numStates x.numSymbols t y₀.mem y.mem ∧
    y.regs rT = t ∧ y.regs rQ = q ∧
    y.regs rRow1 = y₀.regs rRow1 ∧ y.regs rRow2 = y₀.regs rRow2 ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ r : Fin x.numStates,
      Flag (y.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
        (PIn0 r ∨ (qFin ∈ reachIn x.toPartialDFA A t ∧
          ∃ a' : Fin x.numSymbols, a'.val < a ∧ a' ∈ A t ∧ x.step qFin a' = some r))) ∧
    (∀ r : Fin x.numStates,
      Flag (y.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
        (POut0 r ∨
          (qFin ∈ reachIn x.toPartialDFA A t ∧
            ∃ a' : Fin x.numSymbols, a'.val < a ∧ a' ∉ A t ∧ x.step qFin a' = some r) ∨
          (qFin ∈ reachOut x.toPartialDFA A t ∧
            ∃ a' : Fin x.numSymbols, a'.val < a ∧ x.step qFin a' = some r))) ∧
    Flag (y.mem (bFall x.numStates x.numSymbols + (t + 1)))
      (PFall0 ∨ (qFin ∈ reachIn x.toPartialDFA A t ∧
        ∃ a' : Fin x.numSymbols, a'.val < a ∧ a' ∈ A t ∧ x.step qFin a' = none))
  have hloop := ExecWithin.loop_count (w := w) (N := x.numSymbols) (T := 32)
    (index := rA) (limit := rM) (body := codeEquivA) Inv
    (fun y hy ↦ hy.1.m)
    (fun y hy ha ↦ by
      obtain ⟨hreg, hwr, hT, hQ, hR1eq, hR2eq, hHW, hML, hAns, hIn, hOut, hFall⟩ := hy
      have hwr_mem : MemOnlyWrites y₀.mem y.mem
          (bIn x.numStates x.numSymbols) (memEnd x.numStates x.numSymbols) :=
        hwr.to_memOnlyWrites (by omega)
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr_mem (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq]; omega)
      have hArow : LetterRowOk x N y.mem t :=
        hArow₀.of_memOnlyWrites (by omega) hwr_mem (Or.inl le_rfl)
      have hqm : q * x.numSymbols + y.regs rA < x.numStates * x.numSymbols :=
        mul_add_lt_mul_of_lt hq ha
      have htm : t * x.numSymbols + y.regs rA < x.numStates * x.numSymbols :=
        mul_add_lt_mul_of_lt (by omega) ha
      have hdel : y.mem (bDelta x.numStates + q * x.numSymbols + y.regs rA) =
          x.encodedStep qFin ⟨y.regs rA, ha⟩ := hin.delta qFin ⟨y.regs rA, ha⟩
      have hfit1 : Fits w (q * x.numSymbols) := hw_exp.of_le (by omega)
      have hfit2 : Fits w (bDelta x.numStates + q * x.numSymbols) :=
        hw_exp.of_le (by simp only [bDelta_eq]; omega)
      have hfit3 : Fits w (bDelta x.numStates + q * x.numSymbols + y.regs rA) :=
        hw_exp.of_le (by simp only [bDelta_eq]; omega)
      have hfit4 : Fits w (t * x.numSymbols) := hw_exp.of_le (by omega)
      have hfit5 : Fits w (bA x.numStates x.numSymbols + t * x.numSymbols) :=
        hw_exp.of_le (by simp only [bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit6 : Fits w (bA x.numStates x.numSymbols + t * x.numSymbols + y.regs rA) :=
        hw_exp.of_le (by simp only [bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit7 : Fits w (y.regs rA + 1) := hw_exp.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold codeEquivA
      wram_exec [hreg.m, hreg.delta, hreg.aBase, hT, hQ, hdel]
      let y₁ := (((((((y.set rTmp (q * x.numSymbols)).set rAddr
        (bDelta x.numStates + q * x.numSymbols)).set rAddr
        (bDelta x.numStates + q * x.numSymbols + y.regs rA)).set rNxt
        (x.encodedStep qFin ⟨y.regs rA, ha⟩)).set rTmp (t * x.numSymbols)).set rAddr
        (bA x.numStates x.numSymbols + t * x.numSymbols)).set rAddr
        (bA x.numStates x.numSymbols + t * x.numSymbols + y.regs rA)).set rVal
        (y.mem (bA x.numStates x.numSymbols + t * x.numSymbols + y.regs rA))
      have hspec1 := codeEquivAIn_spec x hw hN ht hq ha
        (fun r ↦ PIn0 r ∨ (qFin ∈ reachIn x.toPartialDFA A t ∧
          ∃ a' : Fin x.numSymbols, a'.val < y.regs rA ∧ a' ∈ A t ∧ x.step qFin a' = some r))
        (fun r ↦ POut0 r ∨
          (qFin ∈ reachIn x.toPartialDFA A t ∧
            ∃ a' : Fin x.numSymbols, a'.val < y.regs rA ∧ a' ∉ A t ∧ x.step qFin a' = some r) ∨
          (qFin ∈ reachOut x.toPartialDFA A t ∧
            ∃ a' : Fin x.numSymbols, a'.val < y.regs rA ∧ x.step qFin a' = some r))
        (PFall0 ∨ (qFin ∈ reachIn x.toPartialDFA A t ∧
          ∃ a' : Fin x.numSymbols, a'.val < y.regs rA ∧ a' ∈ A t ∧ x.step qFin a' = none))
        (qFin ∈ reachIn x.toPartialDFA A t)
        (y₀ := y₁)
        ((((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _)
        (by wram_simp [y₁, hT]) (by wram_simp [y₁, hQ]) (by wram_simp [y₁])
        (by wram_simp [y₁, hHW]) (by wram_simp [y₁, hML]) (by wram_simp [y₁, hAns])
        (by wram_simp [y₁, hR1eq]; exact hR1₀) (by wram_simp [y₁]; rfl)
        (by wram_simp [y₁]; exact hArow ⟨y.regs rA, ha⟩)
        hIn hOut hFall
      obtain ⟨y₂, hy₂, hreg₂, hwr₂, hT₂, hQ₂, hA₂, hR1₂, hR2₂, hNxt₂, hHW₂, hML₂, hAns₂,
        hIn₂, hOut₂, hFall₂⟩ := hspec1
      refine WP.of_execWithin hy₂ ?_
      have hR1₂' : y₂.regs rRow1 = y₀.regs rRow1 := hR1₂.trans (by wram_simp [y₁, hR1eq])
      have hR2₂' : y₂.regs rRow2 = y₀.regs rRow2 := hR2₂.trans (by wram_simp [y₁, hR2eq])
      have hspec2 := codeEquivAOut_spec x hw hN ht hq ha
        (fun r ↦ (PIn0 r ∨ (qFin ∈ reachIn x.toPartialDFA A t ∧
          ∃ a' : Fin x.numSymbols, a'.val < y.regs rA ∧ a' ∈ A t ∧ x.step qFin a' = some r)) ∨
          (qFin ∈ reachIn x.toPartialDFA A t ∧ ⟨y.regs rA, ha⟩ ∈ A t ∧
            x.step qFin ⟨y.regs rA, ha⟩ = some r))
        (fun r ↦ (POut0 r ∨
          (qFin ∈ reachIn x.toPartialDFA A t ∧
            ∃ a' : Fin x.numSymbols, a'.val < y.regs rA ∧ a' ∉ A t ∧ x.step qFin a' = some r) ∨
          (qFin ∈ reachOut x.toPartialDFA A t ∧
            ∃ a' : Fin x.numSymbols, a'.val < y.regs rA ∧ x.step qFin a' = some r)) ∨
          (qFin ∈ reachIn x.toPartialDFA A t ∧ ⟨y.regs rA, ha⟩ ∉ A t ∧
            x.step qFin ⟨y.regs rA, ha⟩ = some r))
        ((PFall0 ∨ (qFin ∈ reachIn x.toPartialDFA A t ∧
          ∃ a' : Fin x.numSymbols, a'.val < y.regs rA ∧ a' ∈ A t ∧ x.step qFin a' = none)) ∨
          (qFin ∈ reachIn x.toPartialDFA A t ∧ ⟨y.regs rA, ha⟩ ∈ A t ∧
            x.step qFin ⟨y.regs rA, ha⟩ = none))
        (qFin ∈ reachOut x.toPartialDFA A t)
        (y₀ := y₂) hreg₂ hT₂ hQ₂ hA₂ hHW₂ hML₂ hAns₂
        (by rw [hR2₂']; exact hR2₀) hNxt₂ hIn₂ hOut₂ hFall₂
      obtain ⟨y₃, hy₃, hreg₃, hwr₃, hT₃, hQ₃, hA₃, hR1₃, hR2₃, hHW₃, hML₃, hAns₃,
        hIn₃, hOut₃, hFall₃⟩ := hspec2
      refine WP.seq (WP.of_execWithin hy₃ ?_)
      wram_exec [hreg₃.one, hA₃]
      refine ⟨⟨hreg₃.set_of_ge (by decide) _, hwr.trans (hwr₂.trans hwr₃),
        by wram_simp [hT₃], by wram_simp [hQ₃],
        by wram_simp [hR1₃, hR1₂'], by wram_simp [hR2₃, hR2₂'],
        by wram_simp [hHW₃], by wram_simp [hML₃], by wram_simp [hAns₃],
        fun r ↦ flag_congr (hIn₃ r) ?_,
        fun r ↦ flag_congr (hOut₃ r) ?_,
        flag_congr hFall₃ ?_⟩, by wram_simp⟩
      · constructor
        · rintro ((hp | ⟨hqi, a', ha', haA, hs⟩) | ⟨hqi, haA, hs⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨hqi, a', by omega, haA, hs⟩
          · exact Or.inr ⟨hqi, ⟨y.regs rA, ha⟩, Nat.lt_succ_self _, haA, hs⟩
        · rintro (hp | ⟨hqi, a', ha', haA, hs⟩)
          · exact Or.inl (Or.inl hp)
          · by_cases hae : a'.val = y.regs rA
            · have : a' = ⟨y.regs rA, ha⟩ := Fin.ext hae
              exact Or.inr ⟨hqi, this ▸ haA, this ▸ hs⟩
            · exact Or.inl (Or.inr ⟨hqi, a', by omega, haA, hs⟩)
      · constructor
        · rintro (((hp | ⟨hqi, a', ha', hna, hs⟩ | ⟨hqo, a', ha', hs⟩) | ⟨hqi, hna, hs⟩) |
            ⟨hqo, hs⟩)
          · exact Or.inl hp
          · exact Or.inr (Or.inl ⟨hqi, a', by omega, hna, hs⟩)
          · exact Or.inr (Or.inr ⟨hqo, a', by omega, hs⟩)
          · exact Or.inr (Or.inl ⟨hqi, ⟨y.regs rA, ha⟩, Nat.lt_succ_self _, hna, hs⟩)
          · exact Or.inr (Or.inr ⟨hqo, ⟨y.regs rA, ha⟩, Nat.lt_succ_self _, hs⟩)
        · rintro (hp | ⟨hqi, a', ha', hna, hs⟩ | ⟨hqo, a', ha', hs⟩)
          · exact Or.inl (Or.inl (Or.inl hp))
          · by_cases hae : a'.val = y.regs rA
            · have : a' = ⟨y.regs rA, ha⟩ := Fin.ext hae
              exact Or.inl (Or.inr ⟨hqi, this ▸ hna, this ▸ hs⟩)
            · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨hqi, a', by omega, hna, hs⟩)))
          · by_cases hae : a'.val = y.regs rA
            · have : a' = ⟨y.regs rA, ha⟩ := Fin.ext hae
              exact Or.inr ⟨hqo, this ▸ hs⟩
            · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨hqo, a', by omega, hs⟩)))
      · constructor
        · rintro ((hp | ⟨hqi, a', ha', haA, hs⟩) | ⟨hqi, haA, hs⟩)
          · exact Or.inl hp
          · exact Or.inr ⟨hqi, a', by omega, haA, hs⟩
          · exact Or.inr ⟨hqi, ⟨y.regs rA, ha⟩, Nat.lt_succ_self _, haA, hs⟩
        · rintro (hp | ⟨hqi, a', ha', haA, hs⟩)
          · exact Or.inl (Or.inl hp)
          · by_cases hae : a'.val = y.regs rA
            · have : a' = ⟨y.regs rA, ha⟩ := Fin.ext hae
              exact Or.inr ⟨hqi, this ▸ haA, this ▸ hs⟩
            · exact Or.inl (Or.inr ⟨hqi, a', by omega, haA, hs⟩))
    (x := y₀) (by omega)
    ⟨hreg₀, EquivLayerWrites.refl _ _ _ _, hT₀, hQ₀, rfl, rfl, hHW₀, hML₀, hAns₀,
      fun r ↦ flag_congr (hIn0 r) ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, ha', _⟩ ↦ by omega⟩,
      fun r ↦ flag_congr (hOut0 r)
        ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ h'.elim (fun ⟨_, _, ha', _⟩ ↦ by omega)
          (fun ⟨_, _, ha', _⟩ ↦ by omega)⟩,
      flag_congr hFall0 ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, ha', _⟩ ↦ by omega⟩⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, hQ, _, _, hHW, hML, hAns, hIn, hOut, hFall⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by rw [hA₀, Nat.sub_zero]), hreg, hwr, hT, hQ,
    hHW, hML, hAns,
    fun r ↦ flag_congr (hIn r) ?_,
    fun r ↦ flag_congr (hOut r) ?_,
    flag_congr hFall ?_⟩
  · constructor
    · rintro (hp | ⟨hqi, a', -, haA, hs⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨hqi, a', haA, hs⟩
    · rintro (hp | ⟨hqi, a', haA, hs⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨hqi, a', a'.isLt, haA, hs⟩
  · constructor
    · rintro (hp | ⟨hqi, a', -, hna, hs⟩ | ⟨hqo, a', -, hs⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨hqi, a', hna, hs⟩)
      · exact Or.inr (Or.inr ⟨hqo, a', hs⟩)
    · rintro (hp | ⟨hqi, a', hna, hs⟩ | ⟨hqo, a', hs⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨hqi, a', a'.isLt, hna, hs⟩)
      · exact Or.inr (Or.inr ⟨hqo, a', a'.isLt, hs⟩)
  · constructor
    · rintro (hp | ⟨hqi, a', -, haA, hs⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨hqi, a', haA, hs⟩
    · rintro (hp | ⟨hqi, a', haA, hs⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨hqi, a', a'.isLt, haA, hs⟩

private theorem codeEquivQ_loop_spec (x : FiniteDFAInput) {w N t : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols))
    (hN : N < x.numStates) (ht : t < N)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hArow₀ : LetterRowOk x N y₀.mem t) (hEq₀ : EquivLayerOk x N y₀.mem t)
    (hZeroIn : ZeroOn y₀.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bIn x.numStates x.numSymbols + (t + 2) * x.numStates))
    (hZeroOut : ZeroOn y₀.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bOut x.numStates x.numSymbols + (t + 2) * x.numStates))
    (hFallInit : Flag (y₀.mem (bFall x.numStates x.numSymbols + (t + 1)))
      (fallOffIn x.toPartialDFA (maxLenLetters x.toPartialDFA N) t))
    (hT₀ : y₀.regs rT = t) (hQ₀ : y₀.regs rQ = 0)
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w (.loop (.lt rQ rN) codeEquivQ) y₀ y
        (x.numStates * (x.numSymbols * 34 + 14) + 2) ∧
      SetupRegs x y ∧ EquivLayerWrites x.numStates x.numSymbols t y₀.mem y.mem ∧
      y.regs rT = t ∧ y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      EquivLayerOk x N y.mem (t + 1) := by
  set A := maxLenLetters x.toPartialDFA N
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  have hstep_row : (t + 1) * x.numStates + x.numStates = (t + 2) * x.numStates := by linarith
  have htn_le : t * x.numStates ≤ x.numStates * x.numStates :=
    Nat.mul_le_mul_right x.numStates (by omega)
  have hmul2 : (t + 2) * x.numStates ≤ x.numStates * x.numStates :=
    Nat.mul_le_mul_right x.numStates (by omega)
  let Inv (q : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧ EquivLayerWrites x.numStates x.numSymbols t y₀.mem y.mem ∧
    y.regs rT = t ∧ y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ r : Fin x.numStates,
      Flag (y.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
        (∃ p : Fin x.numStates, p.val < q ∧ p ∈ reachIn x.toPartialDFA A t ∧
          ∃ a : Fin x.numSymbols, a ∈ A t ∧ x.step p a = some r)) ∧
    (∀ r : Fin x.numStates,
      Flag (y.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates + r.val))
        ((∃ p : Fin x.numStates, p.val < q ∧ p ∈ reachOut x.toPartialDFA A t ∧
            ∃ a : Fin x.numSymbols, x.step p a = some r) ∨
          (∃ p : Fin x.numStates, p.val < q ∧ p ∈ reachIn x.toPartialDFA A t ∧
            ∃ a : Fin x.numSymbols, a ∉ A t ∧ x.step p a = some r))) ∧
    Flag (y.mem (bFall x.numStates x.numSymbols + (t + 1)))
      (fallOffIn x.toPartialDFA A t ∨
        ∃ p : Fin x.numStates, p.val < q ∧ p ∈ reachIn x.toPartialDFA A t ∧
          ∃ a : Fin x.numSymbols, a ∈ A t ∧ x.step p a = none)
  have hloop := ExecWithin.loop_count (w := w) (N := x.numStates) (T := x.numSymbols * 34 + 12)
    (index := rQ) (limit := rN) (body := codeEquivQ) Inv
    (fun y hy ↦ hy.1.n)
    (fun y hy hq ↦ by
      obtain ⟨hreg, hwr, hT, hHW, hML, hAns, hIn, hOut, hFall⟩ := hy
      have hwr_mem : MemOnlyWrites y₀.mem y.mem
          (bIn x.numStates x.numSymbols) (memEnd x.numStates x.numSymbols) :=
        hwr.to_memOnlyWrites (by omega)
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr_mem (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq]; omega)
      have hArow : LetterRowOk x N y.mem t :=
        hArow₀.of_memOnlyWrites (by omega) hwr_mem (Or.inl le_rfl)
      have htnq_lt : t * x.numStates + y.regs rQ < (t + 1) * x.numStates := by
        rw [Nat.add_one_mul]; omega
      have htnq_nn : t * x.numStates + y.regs rQ < x.numStates * x.numStates :=
        mul_add_lt_mul_of_lt (by omega) hq
      have hmem_in : y.mem (bIn x.numStates x.numSymbols + t * x.numStates + y.regs rQ) =
          y₀.mem (bIn x.numStates x.numSymbols + t * x.numStates + y.regs rQ) :=
        hwr _ (by omega) (by simp only [bOut_eq]; omega) (by simp only [bFall_eq, bOut_eq]; omega)
      have hmem_out : y.mem (bOut x.numStates x.numSymbols + t * x.numStates + y.regs rQ) =
          y₀.mem (bOut x.numStates x.numSymbols + t * x.numStates + y.regs rQ) :=
        hwr _ (by simp only [bOut_eq]; omega) (by omega) (by simp only [bFall_eq]; omega)
      have hfit1 : Fits w (t * x.numStates) := hw_exp.of_le (by omega)
      have hfit2 : Fits w (bIn x.numStates x.numSymbols + t * x.numStates) :=
        hw_exp.of_le (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit3 : Fits w (bIn x.numStates x.numSymbols + t * x.numStates + y.regs rQ) :=
        hw_exp.of_le (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit4 : Fits w (bOut x.numStates x.numSymbols + t * x.numStates) :=
        hw_exp.of_le (by simp only [bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit5 : Fits w (bOut x.numStates x.numSymbols + t * x.numStates + y.regs rQ) :=
        hw_exp.of_le (by simp only [bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit6 : Fits w (y.regs rQ + 1) := hw_exp.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold codeEquivQ
      wram_exec [hreg.n, hreg.inBase, hreg.outBase, hT]
      let y₁ := (((((((y.set rTmp (t * x.numStates)).set rAddr
        (bIn x.numStates x.numSymbols + t * x.numStates)).set rAddr
        (bIn x.numStates x.numSymbols + t * x.numStates + y.regs rQ)).set rRow1
        (y.mem (bIn x.numStates x.numSymbols + t * x.numStates + y.regs rQ))).set rAddr
        (bOut x.numStates x.numSymbols + t * x.numStates)).set rAddr
        (bOut x.numStates x.numSymbols + t * x.numStates + y.regs rQ)).set rRow2
        (y.mem (bOut x.numStates x.numSymbols + t * x.numStates + y.regs rQ))).set rA 0
      have hspec := codeEquivA_loop_spec x hw hN ht hq
        (fun r ↦ ∃ p : Fin x.numStates, p.val < y.regs rQ ∧ p ∈ reachIn x.toPartialDFA A t ∧
          ∃ a : Fin x.numSymbols, a ∈ A t ∧ x.step p a = some r)
        (fun r ↦ (∃ p : Fin x.numStates, p.val < y.regs rQ ∧ p ∈ reachOut x.toPartialDFA A t ∧
            ∃ a : Fin x.numSymbols, x.step p a = some r) ∨
          (∃ p : Fin x.numStates, p.val < y.regs rQ ∧ p ∈ reachIn x.toPartialDFA A t ∧
            ∃ a : Fin x.numSymbols, a ∉ A t ∧ x.step p a = some r))
        (fallOffIn x.toPartialDFA A t ∨
          ∃ p : Fin x.numStates, p.val < y.regs rQ ∧ p ∈ reachIn x.toPartialDFA A t ∧
            ∃ a : Fin x.numSymbols, a ∈ A t ∧ x.step p a = none)
        (y₀ := y₁)
        ((((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
          (by decide) _).set_of_ge (by decide) _).set_of_ge (by decide) _)
        hin hArow (by wram_simp [y₁, hT]) (by wram_simp [y₁]) (by wram_simp [y₁])
        (by wram_simp [y₁, hmem_in]; exact hEq₀.1 ⟨y.regs rQ, hq⟩)
        (by wram_simp [y₁, hmem_out]; exact hEq₀.2.1 ⟨y.regs rQ, hq⟩)
        (by wram_simp [y₁, hHW]) (by wram_simp [y₁, hML]) (by wram_simp [y₁, hAns])
        hIn hOut hFall
      obtain ⟨y₂, hy₂, hreg₂, hwr₂, hT₂, hQ₂, hHW₂, hML₂, hAns₂, hIn₂, hOut₂, hFall₂⟩ := hspec
      refine WP.of_execWithin hy₂ ?_
      wram_exec [hreg₂.one, hQ₂]
      refine ⟨⟨hreg₂.set_of_ge (by decide) _, hwr.trans hwr₂,
        by wram_simp [hT₂], by wram_simp [hHW₂], by wram_simp [hML₂], by wram_simp [hAns₂],
        fun r ↦ flag_congr (hIn₂ r) ?_,
        fun r ↦ flag_congr (hOut₂ r) ?_,
        flag_congr hFall₂ ?_⟩, by wram_simp⟩
      · constructor
        · rintro (⟨p, hp, hpi, a, haA, hs⟩ | ⟨hqi, a, haA, hs⟩)
          · exact ⟨p, by omega, hpi, a, haA, hs⟩
          · exact ⟨⟨y.regs rQ, hq⟩, Nat.lt_succ_self _, hqi, a, haA, hs⟩
        · rintro ⟨p, hp, hpi, a, haA, hs⟩
          by_cases hpq : p.val = y.regs rQ
          · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
            exact Or.inr ⟨this ▸ hpi, a, haA, this ▸ hs⟩
          · exact Or.inl ⟨p, by omega, hpi, a, haA, hs⟩
      · constructor
        · rintro ((⟨p, hp, hpo, a, hs⟩ | ⟨p, hp, hpi, a, hna, hs⟩) |
            ⟨hqi, a, hna, hs⟩ | ⟨hqo, a, hs⟩)
          · exact Or.inl ⟨p, by omega, hpo, a, hs⟩
          · exact Or.inr ⟨p, by omega, hpi, a, hna, hs⟩
          · exact Or.inr ⟨⟨y.regs rQ, hq⟩, Nat.lt_succ_self _, hqi, a, hna, hs⟩
          · exact Or.inl ⟨⟨y.regs rQ, hq⟩, Nat.lt_succ_self _, hqo, a, hs⟩
        · rintro (⟨p, hp, hpo, a, hs⟩ | ⟨p, hp, hpi, a, hna, hs⟩)
          · by_cases hpq : p.val = y.regs rQ
            · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
              exact Or.inr (Or.inr ⟨this ▸ hpo, a, this ▸ hs⟩)
            · exact Or.inl (Or.inl ⟨p, by omega, hpo, a, hs⟩)
          · by_cases hpq : p.val = y.regs rQ
            · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
              exact Or.inr (Or.inl ⟨this ▸ hpi, a, hna, this ▸ hs⟩)
            · exact Or.inl (Or.inr ⟨p, by omega, hpi, a, hna, hs⟩)
      · constructor
        · rintro ((hf | ⟨p, hp, hpi, a, haA, hs⟩) | ⟨hqi, a, haA, hs⟩)
          · exact Or.inl hf
          · exact Or.inr ⟨p, by omega, hpi, a, haA, hs⟩
          · exact Or.inr ⟨⟨y.regs rQ, hq⟩, Nat.lt_succ_self _, hqi, a, haA, hs⟩
        · rintro (hf | ⟨p, hp, hpi, a, haA, hs⟩)
          · exact Or.inl (Or.inl hf)
          · by_cases hpq : p.val = y.regs rQ
            · have : p = ⟨y.regs rQ, hq⟩ := Fin.ext hpq
              exact Or.inr ⟨this ▸ hpi, a, haA, this ▸ hs⟩
            · exact Or.inl (Or.inr ⟨p, by omega, hpi, a, haA, hs⟩))
    (x := y₀) (by omega)
    ⟨hreg₀, EquivLayerWrites.refl _ _ _ _, hT₀, hHW₀, hML₀, hAns₀,
      fun r ↦ by
        rw [hZeroIn _ (by omega) (by have := r.isLt; omega)]
        exact flag_zero_of_not fun ⟨_, hp, _⟩ ↦ by omega,
      fun r ↦ by
        rw [hZeroOut _ (by omega) (by have := r.isLt; omega)]
        exact flag_zero_of_not fun h ↦
          h.elim (fun ⟨_, hp, _⟩ ↦ by omega) (fun ⟨_, hp, _⟩ ↦ by omega),
      flag_congr hFallInit ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hp, _⟩ ↦ by omega⟩⟩
  obtain ⟨y, hexec, ⟨hreg, hwr, hT, hHW, hML, hAns, hIn, hOut, hFall⟩, _⟩ := hloop
  refine ⟨y, hexec.mono (by rw [hQ₀, Nat.sub_zero]), hreg, hwr, hT, hHW, hML, hAns,
    fun r ↦ flag_congr (hIn r) ?_,
    fun r ↦ flag_congr (hOut r) ?_,
    flag_congr hFall ?_⟩
  · rw [mem_reachIn_succ]
    constructor
    · rintro ⟨p, -, hpi, a, haA, hs⟩
      exact ⟨p, hpi, a, haA, by rw [FiniteDFAInput.toPartialDFA_step]; exact hs⟩
    · rintro ⟨p, hpi, a, haA, hs⟩
      exact ⟨p, p.isLt, hpi, a, haA, by rw [← FiniteDFAInput.toPartialDFA_step]; exact hs⟩
  · rw [mem_reachOut_succ]
    constructor
    · rintro (⟨p, -, hpo, a, hs⟩ | ⟨p, -, hpi, a, hna, hs⟩)
      · exact Or.inl ⟨p, hpo, a, by rw [FiniteDFAInput.toPartialDFA_step]; exact hs⟩
      · exact Or.inr ⟨p, hpi, a, hna, by rw [FiniteDFAInput.toPartialDFA_step]; exact hs⟩
    · rintro (⟨p, hpo, a, hs⟩ | ⟨p, hpi, a, hna, hs⟩)
      · exact Or.inl ⟨p, p.isLt, hpo, a, by rw [← FiniteDFAInput.toPartialDFA_step]; exact hs⟩
      · exact Or.inr ⟨p, p.isLt, hpi, a, hna, by rw [← FiniteDFAInput.toPartialDFA_step]; exact hs⟩
  · rw [fallOffIn_succ]
    constructor
    · rintro (hf | ⟨p, -, hpi, a, haA, hs⟩)
      · exact Or.inl hf
      · exact Or.inr ⟨p, hpi, a, haA, by rw [FiniteDFAInput.toPartialDFA_step]; exact hs⟩
    · rintro (hf | ⟨p, hpi, a, haA, hs⟩)
      · exact Or.inl hf
      · exact Or.inr ⟨p, p.isLt, hpi, a, haA, by rw [← FiniteDFAInput.toPartialDFA_step]; exact hs⟩

/-- Phase 6 specification (`codeEquivStep`): computes `ReachIn`, `ReachOut`, and `FallOff` for all
layers `0 ≤ t ≤ N` within `N * (n * (m * 34 + 14) + 18) + 4` instructions, modifying only
`[bIn, memEnd)`. -/
theorem codeEquivStep_spec (x : FiniteDFAInput) {w N : ℕ}
    (hw : Fits w (memEnd x.numStates x.numSymbols)) (hN : N < x.numStates)
    {y₀ : Data 27} (hreg₀ : SetupRegs x y₀) (hin₀ : InputMem x y₀.mem)
    (hArows₀ : ∀ i < N, LetterRowOk x N y₀.mem i)
    (hEq0 : EquivLayerOk x N y₀.mem 0)
    (hZeroIn0 : ZeroOn y₀.mem (bIn x.numStates x.numSymbols + x.numStates)
      (bOut x.numStates x.numSymbols))
    (hZeroOut0 : ZeroOn y₀.mem (bOut x.numStates x.numSymbols + x.numStates)
      (bFall x.numStates x.numSymbols))
    (hZeroFall0 : ZeroOn y₀.mem (bFall x.numStates x.numSymbols + 1)
      (memEnd x.numStates x.numSymbols))
    (hHW₀ : y₀.regs rHasWord = 1) (hML₀ : y₀.regs rMaxLen = N) (hAns₀ : y₀.regs rAns = 1) :
    ∃ y, ExecWithin w codeEquivStep y₀ y
        (N * (x.numStates * (x.numSymbols * 34 + 14) + 18) + 4) ∧
      SetupRegs x y ∧
      MemOnlyWrites y₀.mem y.mem (bIn x.numStates x.numSymbols)
        (memEnd x.numStates x.numSymbols) ∧
      y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
      (∀ t ≤ N, EquivLayerOk x N y.mem t) := by
  have hmem_def := memEnd_eq x.numStates x.numSymbols
  have hw_exp : Fits w (4 + 3 * x.numStates + 2 * (x.numStates * x.numSymbols) +
      4 * (x.numStates * x.numStates)) := hmem_def ▸ hw
  refine WP.exists_execWithin ?_
  unfold codeEquivStep
  wram_exec
  let Inv (t : ℕ) (y : Data 27) : Prop :=
    SetupRegs x y ∧
    MemOnlyWrites y₀.mem y.mem (bIn x.numStates x.numSymbols) (memEnd x.numStates x.numSymbols) ∧
    y.regs rHasWord = 1 ∧ y.regs rMaxLen = N ∧ y.regs rAns = 1 ∧
    (∀ t' ≤ t, EquivLayerOk x N y.mem t') ∧
    ZeroOn y.mem (bIn x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bOut x.numStates x.numSymbols) ∧
    ZeroOn y.mem (bOut x.numStates x.numSymbols + (t + 1) * x.numStates)
      (bFall x.numStates x.numSymbols) ∧
    ZeroOn y.mem (bFall x.numStates x.numSymbols + (t + 1))
      (memEnd x.numStates x.numSymbols)
  have hloop := ExecWithin.loop_count (w := w) (N := N)
    (T := x.numStates * (x.numSymbols * 34 + 14) + 16)
    (index := rT) (limit := rMaxLen) (body := codeEquivT) Inv
    (fun y hy ↦ hy.2.2.2.1)
    (fun y hy ht ↦ by
      obtain ⟨hreg, hwr, hHW, hML, hAns, hEqs, hZIn, hZOut, hZFall⟩ := hy
      have hin : InputMem x y.mem :=
        hin₀.of_memOnlyWrites hwr (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq]; omega)
      have hArow : LetterRowOk x N y.mem (y.regs rT) :=
        (hArows₀ (y.regs rT) ht).of_memOnlyWrites (by omega) hwr (Or.inl le_rfl)
      have hmul2 : (y.regs rT + 2) * x.numStates ≤ x.numStates * x.numStates :=
        Nat.mul_le_mul_right x.numStates (by omega)
      have hfit1 : Fits w (bFall x.numStates x.numSymbols + y.regs rT) :=
        hw_exp.of_le
          (by simp only [bFall_eq, bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hfit2 : Fits w (y.regs rT + 1) := hw_exp.of_le (by omega)
      have hfit3 : Fits w (bFall x.numStates x.numSymbols + (y.regs rT + 1)) :=
        hw_exp.of_le
          (by simp only [bFall_eq, bOut_eq, bIn_eq, bA_eq, bBack_eq, bI_eq, bFwd_eq]; omega)
      have hZFall_t1 : y.mem (bFall x.numStates x.numSymbols + (y.regs rT + 1)) = 0 :=
        hZFall _ le_rfl (by simp only [memEnd_eq_bFall]; omega)
      by_cases hft : fallOffIn x.toPartialDFA (maxLenLetters x.toPartialDFA N) (y.regs rT)
      · have hfv1 : y.mem (bFall x.numStates x.numSymbols + y.regs rT) = 1 :=
          flag_eq_one (hEqs (y.regs rT) le_rfl).2.2 hft
        refine WP.exists_execWithin ?_
        unfold codeEquivT
        wram_exec [hreg.one, hreg.fallBase, hfv1]
        let y₁ := (((((y.set rAddr (bFall x.numStates x.numSymbols + y.regs rT)).set rVal 1).set
          rTmp (y.regs rT + 1)).set rAddr (bFall x.numStates x.numSymbols + (y.regs rT + 1))).write
          (bFall x.numStates x.numSymbols + (y.regs rT + 1)) 1).set rQ 0
        have hwr_p : EquivLayerWrites x.numStates x.numSymbols (y.regs rT) y.mem y₁.mem := by
          change EquivLayerWrites x.numStates x.numSymbols (y.regs rT) y.mem
            (Function.update y.mem (bFall x.numStates x.numSymbols + (y.regs rT + 1)) 1)
          exact EquivLayerWrites.update_fall
        have hwr_p_mem : MemOnlyWrites y.mem y₁.mem
            (bIn x.numStates x.numSymbols) (memEnd x.numStates x.numSymbols) :=
          hwr_p.to_memOnlyWrites (by omega)
        have hspec := codeEquivQ_loop_spec x hw hN ht (y₀ := y₁)
          ((((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _).write _ _).set_of_ge (by decide) _)
          (hin.of_memOnlyWrites hwr_p_mem (by simp only [bIn_eq, bA_eq, bBack_eq, bI_eq]; omega))
          (hArow.of_memOnlyWrites (by omega) hwr_p_mem (Or.inl le_rfl))
          ⟨fun r ↦ by
              have hlt : y.regs rT * x.numStates + r.val < x.numStates * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              rw [hwr_p _ (by
                have : y.regs rT * x.numStates + r.val < (y.regs rT + 1) * x.numStates := by
                  rw [Nat.add_one_mul]; exact Nat.add_lt_add_left r.isLt _
                omega) (by simp only [bOut_eq]; omega) (by simp only [bFall_eq, bOut_eq]; omega)]
              exact (hEqs (y.regs rT) le_rfl).1 r,
            fun r ↦ by
              have hlt : y.regs rT * x.numStates + r.val < x.numStates * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              rw [hwr_p _ (by simp only [bOut_eq]; omega) (by
                have : y.regs rT * x.numStates + r.val < (y.regs rT + 1) * x.numStates := by
                  rw [Nat.add_one_mul]; exact Nat.add_lt_add_left r.isLt _
                omega) (by simp only [bFall_eq]; omega)]
              exact (hEqs (y.regs rT) le_rfl).2.1 r,
            by
              rw [hwr_p _ (by simp only [bFall_eq, bOut_eq]; omega)
                (by simp only [bFall_eq]; omega) (by omega)]
              exact (hEqs (y.regs rT) le_rfl).2.2⟩
          (fun a h1 h2 ↦ by
            rw [show y₁.mem a = Function.update y.mem
              (bFall x.numStates x.numSymbols + (y.regs rT + 1)) 1 a from rfl,
              Function.update_of_ne (by simp only [bFall_eq, bOut_eq]; omega)]
            exact hZIn a h1 (by simp only [bOut_eq]; omega))
          (fun a h1 h2 ↦ by
            rw [show y₁.mem a = Function.update y.mem
              (bFall x.numStates x.numSymbols + (y.regs rT + 1)) 1 a from rfl,
              Function.update_of_ne (by simp only [bFall_eq]; omega)]
            exact hZOut a h1 (by simp only [bFall_eq]; omega))
          (by
            change Flag (Function.update y.mem (bFall x.numStates x.numSymbols + (y.regs rT + 1)) 1
              (bFall x.numStates x.numSymbols + (y.regs rT + 1))) _
            rw [Function.update_self]
            exact flag_one_of hft)
          (by wram_simp [y₁]) (by wram_simp [y₁]) (by wram_simp [y₁, hHW])
          (by wram_simp [y₁, hML]) (by wram_simp [y₁, hAns])
        obtain ⟨y₂, hy₂, hreg₂, hwr₂, hT₂, hHW₂, hML₂, hAns₂, hEq_succ⟩ := hspec
        refine WP.of_execWithin hy₂ ?_
        wram_exec [hreg₂.one, hT₂]
        have hwr_all : EquivLayerWrites x.numStates x.numSymbols (y.regs rT) y.mem y₂.mem :=
          hwr_p.trans hwr₂
        have hwr_wide : MemOnlyWrites y.mem y₂.mem
            (bIn x.numStates x.numSymbols) (memEnd x.numStates x.numSymbols) :=
          hwr_all.to_memOnlyWrites (by omega)
        refine ⟨⟨hreg₂.set_of_ge (by decide) _, hwr.trans hwr_wide,
          by wram_simp [hHW₂], by wram_simp [hML₂], by wram_simp [hAns₂],
          ?_, ?_, ?_, ?_⟩, by wram_simp⟩
        · intro t' ht'
          by_cases hteq : t' = y.regs rT + 1
          · subst hteq; exact hEq_succ
          · refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_⟩
            · have hlt : t' * x.numStates + r.val < (y.regs rT + 1) * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              have hlt2 : t' * x.numStates + r.val < x.numStates * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              rw [Data.set_mem_apply, hwr_all _ (by omega) (by simp only [bOut_eq]; omega)
                (by simp only [bFall_eq, bOut_eq]; omega)]
              exact (hEqs t' (by omega)).1 r
            · have hlt : t' * x.numStates + r.val < (y.regs rT + 1) * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              have hlt2 : t' * x.numStates + r.val < x.numStates * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              rw [Data.set_mem_apply, hwr_all _ (by simp only [bOut_eq]; omega) (by omega)
                (by simp only [bFall_eq]; omega)]
              exact (hEqs t' (by omega)).2.1 r
            · rw [Data.set_mem_apply, hwr_all _ (by simp only [bFall_eq, bOut_eq]; omega)
                (by simp only [bFall_eq]; omega) (by omega)]
              exact (hEqs t' (by omega)).2.2
        · intro a ha1 ha2
          have hge : bIn x.numStates x.numSymbols + (y.regs rT + 2) * x.numStates ≤ a := by
            simpa only [show y.regs rT + 1 + 1 = y.regs rT + 2 by omega] using ha1
          rw [Data.set_mem_apply, hwr_all a (by omega) (by omega) (by simp only [bFall_eq]; omega)]
          exact hZIn a (by
            have : (y.regs rT + 1) * x.numStates ≤ (y.regs rT + 2) * x.numStates :=
              Nat.mul_le_mul_right x.numStates (by omega)
            omega) ha2
        · intro a ha1 ha2
          have hge : bOut x.numStates x.numSymbols + (y.regs rT + 2) * x.numStates ≤ a := by
            simpa only [show y.regs rT + 1 + 1 = y.regs rT + 2 by omega] using ha1
          rw [Data.set_mem_apply, hwr_all a
            (by simp only [bOut_eq] at hge ⊢; omega) (by omega)
            (by simp only [bFall_eq] at ha2 ⊢; omega)]
          exact hZOut a (by
            have : (y.regs rT + 1) * x.numStates ≤ (y.regs rT + 2) * x.numStates :=
              Nat.mul_le_mul_right x.numStates (by omega)
            omega) ha2
        · intro a ha1 ha2
          rw [Data.set_mem_apply, hwr_all a
            (by simp only [bFall_eq, bOut_eq] at ha1 ⊢; omega)
            (by simp only [bFall_eq] at ha1 ⊢; omega) (by omega)]
          exact hZFall a (by omega) ha2
      · have hfv0 : y.mem (bFall x.numStates x.numSymbols + y.regs rT) = 0 :=
          flag_eq_zero (hEqs (y.regs rT) le_rfl).2.2 hft
        refine WP.exists_execWithin ?_
        unfold codeEquivT
        wram_exec [hreg.one, hreg.fallBase, hfv0]
        let y₁ := (((y.set rAddr (bFall x.numStates x.numSymbols + y.regs rT)).set rVal 0).set
          rTmp (y.regs rTmp)).set rQ 0
        have hspec := codeEquivQ_loop_spec x hw hN ht (y₀ := y₁)
          ((((hreg.set_of_ge (by decide) _).set_of_ge (by decide) _).set_of_ge
            (by decide) _).set_of_ge (by decide) _)
          hin hArow (hEqs (y.regs rT) le_rfl)
          (fun a h1 h2 ↦ hZIn a h1 (by simp only [bOut_eq]; omega))
          (fun a h1 h2 ↦ hZOut a h1 (by simp only [bFall_eq]; omega))
          (by change Flag (y.mem _) _; rw [hZFall_t1]; exact flag_zero_of_not hft)
          (by wram_simp [y₁]) (by wram_simp [y₁]) (by wram_simp [y₁, hHW])
          (by wram_simp [y₁, hML]) (by wram_simp [y₁, hAns])
        obtain ⟨y₂, hy₂, hreg₂, hwr₂, hT₂, hHW₂, hML₂, hAns₂, hEq_succ⟩ := hspec
        refine WP.of_execWithin hy₂ ?_
        wram_exec [hreg₂.one, hT₂]
        have hwr_wide : MemOnlyWrites y.mem y₂.mem
            (bIn x.numStates x.numSymbols) (memEnd x.numStates x.numSymbols) :=
          hwr₂.to_memOnlyWrites (by omega)
        refine ⟨⟨hreg₂.set_of_ge (by decide) _, hwr.trans hwr_wide,
          by wram_simp [hHW₂], by wram_simp [hML₂], by wram_simp [hAns₂],
          ?_, ?_, ?_, ?_⟩, by wram_simp⟩
        · intro t' ht'
          by_cases hteq : t' = y.regs rT + 1
          · subst hteq; exact hEq_succ
          · refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_⟩
            · have hlt : t' * x.numStates + r.val < (y.regs rT + 1) * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              have hlt2 : t' * x.numStates + r.val < x.numStates * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              rw [Data.set_mem_apply, hwr₂ _ (by omega) (by simp only [bOut_eq]; omega)
                (by simp only [bFall_eq, bOut_eq]; omega)]
              exact (hEqs t' (by omega)).1 r
            · have hlt : t' * x.numStates + r.val < (y.regs rT + 1) * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              have hlt2 : t' * x.numStates + r.val < x.numStates * x.numStates :=
                mul_add_lt_mul_of_lt (by omega) r.isLt
              rw [Data.set_mem_apply, hwr₂ _ (by simp only [bOut_eq]; omega) (by omega)
                (by simp only [bFall_eq]; omega)]
              exact (hEqs t' (by omega)).2.1 r
            · rw [Data.set_mem_apply, hwr₂ _ (by simp only [bFall_eq, bOut_eq]; omega)
                (by simp only [bFall_eq]; omega) (by omega)]
              exact (hEqs t' (by omega)).2.2
        · intro a ha1 ha2
          have hge : bIn x.numStates x.numSymbols + (y.regs rT + 2) * x.numStates ≤ a := by
            simpa only [show y.regs rT + 1 + 1 = y.regs rT + 2 by omega] using ha1
          rw [Data.set_mem_apply, hwr₂ a (by omega) (by omega) (by simp only [bFall_eq]; omega)]
          exact hZIn a (by
            have : (y.regs rT + 1) * x.numStates ≤ (y.regs rT + 2) * x.numStates :=
              Nat.mul_le_mul_right x.numStates (by omega)
            omega) ha2
        · intro a ha1 ha2
          have hge : bOut x.numStates x.numSymbols + (y.regs rT + 2) * x.numStates ≤ a := by
            simpa only [show y.regs rT + 1 + 1 = y.regs rT + 2 by omega] using ha1
          rw [Data.set_mem_apply, hwr₂ a
            (by simp only [bOut_eq] at hge ⊢; omega) (by omega)
            (by simp only [bFall_eq] at ha2 ⊢; omega)]
          exact hZOut a (by
            have : (y.regs rT + 1) * x.numStates ≤ (y.regs rT + 2) * x.numStates :=
              Nat.mul_le_mul_right x.numStates (by omega)
            omega) ha2
        · intro a ha1 ha2
          rw [Data.set_mem_apply, hwr₂ a
            (by simp only [bFall_eq, bOut_eq] at ha1 ⊢; omega)
            (by simp only [bFall_eq] at ha1 ⊢; omega) (by omega)]
          exact hZFall a (by omega) ha2)
    (x := y₀.set rT 0) (by wram_simp; exact Nat.zero_le _)
    ⟨hreg₀.set_of_ge (by decide) _, MemOnlyWrites.refl _ _ _, by wram_simp [hHW₀],
      by wram_simp [hML₀], by wram_simp [hAns₀],
      fun t' ht' ↦ by
        have : t' = 0 := by wram_simp at ht'; omega
        subst this; exact hEq0,
      by
        have htr : (y₀.set rT 0).regs rT = 0 := by wram_simp
        rw [htr, Nat.zero_add, Nat.one_mul]; exact hZeroIn0,
      by
        have htr : (y₀.set rT 0).regs rT = 0 := by wram_simp
        rw [htr, Nat.zero_add, Nat.one_mul]; exact hZeroOut0,
      by
        have htr : (y₀.set rT 0).regs rT = 0 := by wram_simp
        rw [htr, Nat.zero_add]; exact hZeroFall0⟩
  obtain ⟨y, hy, ⟨hreg, hwr, hHW, hML, hAns, hEqs, _, _, _⟩, _⟩ := hloop
  refine WP.of_execWithin hy ?_
  refine ⟨?_, hreg, hwr, hHW, hML, hAns, hEqs⟩
  have htr : (y₀.set rT 0).regs rT = 0 := by wram_simp
  rw [htr, Nat.sub_zero]
  linarith

end Papers.arxiv_2608_24246

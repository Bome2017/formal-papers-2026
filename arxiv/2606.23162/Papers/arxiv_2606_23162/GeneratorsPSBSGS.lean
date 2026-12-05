module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.GeneratorsFSBounds
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
public import Papers.arxiv_2606_23162.RAMSort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BSGS Subroutines and Layout for Sublinear Generators

Implements the core handle-oracle BSGS subroutines shared by both PS-model and FS-model
`Random-Generators` (`Lemma \ref{AlgGabelian21}`):
1. Concrete register/array layout disjoint from `MonomialGroupAlgo` and `GeneratorsFSBounds`.
2. `bsgsOrderMultProg` and `bsgsIdProg`: 1D baby-step giant-step finding a positive order multiple
   `m ∈ [1, B^2]` and the identity handle `1 = x ^ m` in `O(B)` queries and `O(B * bitsB)` steps,
   with both group-correctness (`_spec`) and magma-independent (`_bounds`) theorems.

## Main definitions

* Register/array layout constants (`arrBSK`..`arrPrimes`, `regPSB`..`regT2_12`).
* `bsgsOrderMultProg`, `bsgsIdProg`.

## Main results

* `bsgsOrderMultProg_isDetFS`, `bsgsOrderMultProg_spec`, `bsgsOrderMultProg_bounds`.
* `bsgsIdProg_isDetFS`, `bsgsIdProg_spec`, `bsgsIdProg_bounds`.
-/

public section

namespace Papers.arxiv_2606_23162

/-! ### Concrete Register and Array Layout for `GeneratorsPS` -/

/-- BSGS baby-step key array (handles). -/
abbrev arrBSK : ℕ := 20
/-- BSGS baby-step value array (exponents `1..B`). -/
abbrev arrBSV : ℕ := 21
/-- Merge-sort scratch key array. -/
abbrev arrSortTK : ℕ := 22
/-- Merge-sort scratch value array. -/
abbrev arrSortTV : ℕ := 23
/-- Split-box left table key array (`S_L` handles, sorted). -/
abbrev arrSLK : ℕ := 24
/-- Split-box left table value array (`S_L` mixed-radix codes). -/
abbrev arrSLV : ℕ := 25
/-- Split-box right table key array (`S_R⁻¹` handles). -/
abbrev arrSRK : ℕ := 26
/-- Split-box right table value array (`S_R⁻¹` mixed-radix codes). -/
abbrev arrSRV : ℕ := 27
/-- Inverse generator handles for `S_R⁻¹`. -/
abbrev arrInvGen : ℕ := 28
/-- Generic mixed-radix radix array for `buildRadixTableProg`. -/
abbrev arrRad : ℕ := 29
/-- Generic mixed-radix generator-handle array for `buildRadixTableProg`. -/
abbrev arrRadGen : ℕ := 30
/-- Decoded `MonomialGroup` coordinates output by `memberHProg`. -/
abbrev arrPSCoord : ℕ := 31
/-- Prime factors of `m₁` output by `trialDivProg`. -/
abbrev arrPrimes : ℕ := 32

/-- Current BSGS parameter `B`. -/
abbrev regPSB : ℕ := 80
/-- Bit bound `bitsB` with `B < 2 ^ bitsB`. -/
abbrev regBitsB : ℕ := 81
/-- Squared bound `B ^ 2`. -/
abbrev regB2 : ℕ := 82
/-- Bit bound `bitsB2` with `B ^ 2 < 2 ^ bitsB2`. -/
abbrev regBitsB2 : ℕ := 83
/-- Current subgroup order `|H| = ∏_{i < t} K_i`. -/
abbrev regHSize : ℕ := 84
/-- Current phase index `p`. -/
abbrev regPhase : ℕ := 85
/-- Phase completion flag (`1` when done). -/
abbrev regDone : ℕ := 86
/-- Samples per stage in current phase. -/
abbrev regSamples : ℕ := 87
/-- Sample loop counter. -/
abbrev regSampleIdx : ℕ := 88
/-- Sample loop limit. -/
abbrev regSampleLim : ℕ := 89
/-- Flag set to `1` when a sample outside `H` is found. -/
abbrev regFoundNew : ℕ := 90
/-- Candidate handle drawn by sampling. -/
abbrev regCand : ℕ := 91
/-- Step/query budget guard register. -/
abbrev regPSBudget : ℕ := 92
/-- Stage loop counter. -/
abbrev regStageIdx : ℕ := 93
/-- Stage loop limit. -/
abbrev regStageLim : ℕ := 94
/-- Flag `1` if `bsgsIdProg` found `id`. -/
abbrev regGotId : ℕ := 95
/-- Output relative order `k = orderOf(x mod H)`. -/
abbrev regRelOrd : ℕ := 96
/-- Output membership flag (`1` iff `z ∈ H`). -/
abbrev regMemFound : ℕ := 97
/-- Matched left split-box code `codeL`. -/
abbrev regMemCodeL : ℕ := 98
/-- Matched right split-box code `codeR`. -/
abbrev regMemCodeR : ℕ := 99
/-- Split-box threshold `S = Nat.sqrt |H| + 1`. -/
abbrev regSplitS : ℕ := 100
/-- Split coordinate index `s < t`. -/
abbrev regSplitIdx : ℕ := 101
/-- Split divisor `d` at coordinate `s`. -/
abbrev regSplitD : ℕ := 102
/-- Split quotient count `Q_s = ⌈K_s / d⌉`. -/
abbrev regSplitQ : ℕ := 103
/-- Size `|S_L|`. -/
abbrev regLenL : ℕ := 104
/-- Size `|S_R⁻¹|`. -/
abbrev regLenR : ℕ := 105
/-- Bit bound `bitsL` with `|S_L| < 2 ^ bitsL`. -/
abbrev regBitsL : ℕ := 106
/-- Prefix product `P_{<s} = ∏_{j < s} K_j`. -/
abbrev regPrefL : ℕ := 107
/-- Number of prime factors stored in `arrPrimes`. -/
abbrev regNPrimes : ℕ := 108
/-- Order multiple `m` output by `bsgsOrderMultProg`. -/
abbrev regBsgsM : ℕ := 109

/-- Tier-1 scratch register `0` (`110..122` for sort/search/sqrt/pow). -/
abbrev regT1_0 : ℕ := 110
/-- Tier-1 scratch register `1`. -/ abbrev regT1_1 : ℕ := 111
/-- Tier-1 scratch register `2`. -/ abbrev regT1_2 : ℕ := 112
/-- Tier-1 scratch register `3`. -/ abbrev regT1_3 : ℕ := 113
/-- Tier-1 scratch register `4`. -/ abbrev regT1_4 : ℕ := 114
/-- Tier-1 scratch register `5`. -/ abbrev regT1_5 : ℕ := 115
/-- Tier-1 scratch register `6`. -/ abbrev regT1_6 : ℕ := 116
/-- Tier-1 scratch register `7`. -/ abbrev regT1_7 : ℕ := 117
/-- Tier-1 scratch register `8`. -/ abbrev regT1_8 : ℕ := 118
/-- Tier-1 scratch register `9`. -/ abbrev regT1_9 : ℕ := 119
/-- Tier-1 scratch register `10`. -/ abbrev regT1_10 : ℕ := 120
/-- Tier-1 scratch register `11`. -/ abbrev regT1_11 : ℕ := 121
/-- Tier-1 scratch register `12`. -/ abbrev regT1_12 : ℕ := 122

/-- Tier-2 scratch register `0` (`125..137` for BSGS/radix/split-box loops). -/
abbrev regT2_0 : ℕ := 125
/-- Tier-2 scratch register `1`. -/ abbrev regT2_1 : ℕ := 126
/-- Tier-2 scratch register `2`. -/ abbrev regT2_2 : ℕ := 127
/-- Tier-2 scratch register `3`. -/ abbrev regT2_3 : ℕ := 128
/-- Tier-2 scratch register `4`. -/ abbrev regT2_4 : ℕ := 129
/-- Tier-2 scratch register `5`. -/ abbrev regT2_5 : ℕ := 130
/-- Tier-2 scratch register `6`. -/ abbrev regT2_6 : ℕ := 131
/-- Tier-2 scratch register `7`. -/ abbrev regT2_7 : ℕ := 132
/-- Tier-2 scratch register `8`. -/ abbrev regT2_8 : ℕ := 133
/-- Tier-2 scratch register `9`. -/ abbrev regT2_9 : ℕ := 134
/-- Tier-2 scratch register `10`. -/ abbrev regT2_10 : ℕ := 135
/-- Tier-2 scratch register `11`. -/ abbrev regT2_11 : ℕ := 136
/-- Tier-2 scratch register `12`. -/ abbrev regT2_12 : ℕ := 137

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

private theorem ne_of_out_t1 {r t : ℕ} (hr : r < 110 ∨ r ≥ 125) (ht1 : 110 ≤ t) (ht2 : t < 125) :
    r ≠ t := by omega

/-! ### 1D Baby-Step Giant-Step Order Multiple (`bsgsOrderMultProg`) & Identity (`bsgsIdProg`) -/

private def bsgsBabyProg (regX : ℕ) : RAMStmt :=
  ramSeq
    [ .store arrBSK (.const 0) (.reg regX),
      .store arrBSV (.const 0) (.const 1),
      .assign regT2_0 (.reg regX),
      forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1))
        (ramSeq
          [ .oracleMul regT2_0 (.reg regT2_0) (.reg regX),
            .store arrBSK (.add (.reg regT2_1) (.const 1)) (.reg regT2_0),
            .store arrBSV (.add (.reg regT2_1) (.const 1)) (.add (.reg regT2_1) (.const 2)) ]) ]

private def bsgsSortProg : RAMStmt :=
  mergeSortProg arrBSK arrBSV arrSortTK arrSortTV regPSB regBitsB regT1_0 regT1_1 regT1_2 regT1_3
    regT1_4 regT1_5 regT1_6 regT1_7 regT1_8 regT1_9 regT1_10

private def bsgsGiantChk (regFound regM : ℕ) : RAMStmt :=
  .ite (.eq (.reg regFound) (.const 0))
    (.ite (.lt (.reg regT1_0) (.reg regPSB))
      (.ite (.eq (.load arrBSK (.reg regT1_0)) (.reg regT2_0))
        (ramSeq
          [ .assign regFound (.const 1),
            .assign regM (.sub (.reg regT2_4) (.load arrBSV (.reg regT1_0))) ])
        .skip)
      .skip)
    .skip

private def bsgsGiantAdv : RAMStmt :=
  .ite (.lt (.add (.reg regT2_1) (.const 1)) (.reg regPSB))
    (ramSeq
      [ .oracleMul regT2_0 (.reg regT2_0) (.reg regT2_3),
        .assign regT2_4 (.add (.reg regT2_4) (.reg regPSB)) ])
    .skip

private def bsgsGiantProg (regX regFound regM : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regT2_3 (.reg regT2_0),
      .oracleMul regT2_0 (.reg regT2_0) (.reg regX),
      .assign regT2_4 (.add (.reg regPSB) (.const 1)),
      .assign regFound (.const 0),
      .assign regM (.const 0),
      forUpProg regT2_1 regT2_2 (.reg regPSB)
        (ramSeq
          [ binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3 regT1_4,
            bsgsGiantChk regFound regM,
            bsgsGiantAdv ]) ]

/-- 1D Baby-Step Giant-Step program: given `B = s.regs regPSB ≥ 1`, `B < 2 ^ bitsB`, and handle
`regX` of `x : G`, searches for a positive order multiple `m ∈ [1, B ^ 2]` with `x ^ m = 1`,
storing `regFound ∈ {0, 1}` and `regM = m` (`≤ 2 * B` queries, `O(B * bitsB)` steps). -/
def bsgsOrderMultProg (regX regFound regM : ℕ) : RAMStmt :=
  ramSeq [ bsgsBabyProg regX, bsgsSortProg, bsgsGiantProg regX regFound regM ]

/-- `bsgsOrderMultProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem bsgsOrderMultProg_isDetFS (regX regFound regM : ℕ) :
    (bsgsOrderMultProg regX regFound regM).IsDetFS :=
  ⟨⟨trivial, trivial, trivial, forUpProg_isDetFS ⟨trivial, trivial, trivial⟩⟩,
   (mergeSortProg_isPure ..).isDetFS,
   ⟨trivial, trivial, trivial, trivial, trivial,
    forUpProg_isDetFS
      ⟨(binSearchProg_isPure ..).isDetFS,
       ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
       ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩⟩

private theorem bsgsBabyProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {regX : ℕ} (hX : regX < 110) (s₀ : RAMState) (ω₀ : O.Ω) (x : G)
    (hB : 1 ≤ s₀.regs regPSB) (hx : O.decode ω₀ (s₀.regs regX) = some x) :
    let res := (bsgsBabyProg regX).execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    O.decode res.2.1 (res.1.regs regT2_0) = some (x ^ B) ∧
    (∀ r < B, O.decode res.2.1 (res.1.arrs arrBSK r) = some (x ^ (r + 1)) ∧
      res.1.arrs arrBSV r = r + 1) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrBSK → a ≠ arrBSV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r < 110 → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ 22 * B + 20 ∧
    res.2.2.2 ≤ B - 1 := by
  set B := s₀.regs regPSB
  set s1 := ((s₀.setArr arrBSK 0 (s₀.regs regX)).setArr arrBSV 0 1).setReg regT2_0 (s₀.regs regX)
  let body : RAMStmt := ramSeq
    [ .oracleMul regT2_0 (.reg regT2_0) (.reg regX),
      .store arrBSK (.add (.reg regT2_1) (.const 1)) (.reg regT2_0),
      .store arrBSV (.add (.reg regT2_1) (.const 1)) (.add (.reg regT2_1) (.const 2)) ]
  let Inv (k : ℕ) (u : RAMState) (ω : O.Ω) : Prop :=
    O.decode ω (u.regs regT2_0) = some (x ^ (k + 1)) ∧
    (∀ r ≤ k, O.decode ω (u.arrs arrBSK r) = some (x ^ (r + 1)) ∧ u.arrs arrBSV r = r + 1) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode ω h = some g) ∧
    (∀ a, a ≠ arrBSK → a ≠ arrBSV → u.arrs a = s₀.arrs a) ∧
    (∀ r, r < 110 → u.regs r = s₀.regs r)
  have hLoop := forUpProg_detH_spec O (by decide : regT2_1 ≠ regT2_2)
    (.sub (.reg regPSB) (.const 1)) body s1 ω₀ Inv 15 1
    ⟨by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1),
        RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_2), s1,
        RAMState.setReg_regs_same, zero_add, pow_one, hx],
     fun r hr => by
       have hr0 : r = 0 := by omega
       subst hr0
       refine ⟨?_, ?_⟩
       · simp only [RAMState.setReg_arrs, s1,
           RAMState.setArr_arrs_ne_arr _ (by decide : arrBSK ≠ arrBSV),
           RAMState.setArr_arrs_same, zero_add, pow_one, hx]
       · simp only [RAMState.setReg_arrs, s1, RAMState.setArr_arrs_same],
     fun _ _ h => h,
     fun a ha1 ha2 => by
       ext j
       simp only [RAMState.setReg_arrs, s1, RAMState.setArr_arrs_ne_arr _ ha2,
         RAMState.setArr_arrs_ne_arr _ ha1],
     fun r hr => by
       simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by unfold regT2_2; omega : r ≠ regT2_2), s1,
         RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0), RAMState.setArr_regs]⟩
    (fun k u ω _ hI hL ⟨hcur, htab, hmono, harr, hreg⟩ => by
      have huX : u.regs regX = s₀.regs regX := hreg regX hX
      have hm := O.mul_spec ω (u.regs regT2_0) (s₀.regs regX) (x ^ (k + 1)) x hcur
        (hmono _ _ hx)
      set hNew := (O.mulStep ω (u.regs regT2_0) (s₀.regs regX)).1
      set ω' := (O.mulStep ω (u.regs regT2_0) (s₀.regs regX)).2
      have hbody : body.execDetH O u ω =
          (((u.setReg regT2_0 hNew).setArr arrBSK (k + 1) hNew).setArr arrBSV (k + 1) (k + 2),
           ω', (body.execDetH O u ω).2.2.1, 1) ∧ (body.execDetH O u ω).2.2.1 ≤ 15 := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_oracleMul,
          execDetH_store, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add, huX, hI,
          RAMState.setReg_regs_ne _ (by decide : regT2_1 ≠ regT2_0), RAMState.setReg_regs_same,
          RAMState.setArr_regs, hNew, ω', zero_add]
        exact ⟨trivial, by omega⟩
      rw [hbody.1]; dsimp only
      refine ⟨by simp [RAMState.setArr_regs, hI],
        by simp [RAMState.setArr_regs, hL],
        ⟨by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1),
            RAMState.setArr_regs, RAMState.setReg_regs_same]
            rw [pow_succ]; exact hm.1,
         fun r hr => by
           by_cases hrk : r = k + 1
           · subst hrk
             refine ⟨?_, ?_⟩
             · simp only [RAMState.setReg_arrs,
                 RAMState.setArr_arrs_ne_arr _ (by decide : arrBSK ≠ arrBSV),
                 RAMState.setArr_arrs_same]
               rw [pow_succ]; exact hm.1
             · simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_same]
           · refine ⟨?_, ?_⟩
             · simp only [RAMState.setReg_arrs,
                 RAMState.setArr_arrs_ne_arr _ (by decide : arrBSK ≠ arrBSV),
                 RAMState.setArr_arrs_ne_idx _ _ hrk]
               exact hm.2 _ _ (htab r (by omega)).1
             · simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_idx _ _ hrk,
                 RAMState.setArr_arrs_ne_arr _ (by decide : arrBSV ≠ arrBSK)]
               exact (htab r (by omega)).2,
         fun h g hg => hm.2 _ _ (hmono h g hg),
         fun a ha1 ha2 => by
           ext j
           simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
             RAMState.setArr_arrs_ne_arr _ ha1]
           exact congrFun (harr a ha1 ha2) j,
         fun r hr => by
           simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
             RAMState.setArr_regs,
             RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0)]
           exact hreg r hr⟩,
        hbody.2, le_rfl⟩)
  have hs1B : RAMExpr.eval s1 (.sub (.reg regPSB) (.const 1)) = B - 1 := by
    simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_sub, s1,
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_0), RAMState.setArr_regs, B]
  have hfin : Inv (B - 1)
      ((forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O s1 ω₀).1
      ((forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O s1 ω₀).2.1 := by
    simpa [hs1B] using hLoop.2.2.1
  have hcost : ((forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O s1
      ω₀).2.2.1 ≤ 3 + 6 + (B - 1) * (15 + 7) := by
    simpa [hs1B] using hLoop.2.2.2.1
  have hq : ((forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O s1
      ω₀).2.2.2 ≤ (B - 1) * 1 := by
    simpa [hs1B] using hLoop.2.2.2.2
  have hres : (bsgsBabyProg regX).execDetH O s₀ ω₀ =
      let r := (forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O s1 ω₀
      (r.1, r.2.1, 8 + r.2.2.1, r.2.2.2) := by
    simp only [bsgsBabyProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_store,
      execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const,
      RAMExpr.cost_reg, RAMState.setArr_regs, zero_add]
    change let r :=
      (forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O s1 ω₀
      (r.1, r.2.1, 3 + (3 + (2 + r.2.2.1)), r.2.2.2) = (r.1, r.2.1, 8 + r.2.2.1, r.2.2.2)
    dsimp only
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
  rw [hres]; dsimp only
  have hB1 : B - 1 + 1 = B := by omega
  refine ⟨by rw [← hB1]; exact hfin.1,
    fun r hr => hfin.2.1 r (by omega),
    hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2, by omega, by omega⟩

private theorem bsgsGiantProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {regX regFound regM : ℕ} (hX : regX < 110) (hF : regFound < 110) (hM : regM < 110)
    (hFM : regFound ≠ regM)
    (hFB : regFound ≠ regPSB) (hMB : regM ≠ regPSB)
    (hFBi : regFound ≠ regBitsB) (hMBi : regM ≠ regBitsB)
    (s2 : RAMState) (ω1 : O.Ω) (x : G)
    (hbits : s2.regs regPSB < 2 ^ (s2.regs regBitsB))
    (hcur : O.decode ω1 (s2.regs regT2_0) = some (x ^ (s2.regs regPSB)))
    (hx : O.decode ω1 (s2.regs regX) = some x)
    (hsorted : ∀ i j, i ≤ j → j < s2.regs regPSB → s2.arrs arrBSK i ≤ s2.arrs arrBSK j)
    (htab : ∀ i < s2.regs regPSB, 1 ≤ s2.arrs arrBSV i ∧ s2.arrs arrBSV i ≤ s2.regs regPSB ∧
      O.decode ω1 (s2.arrs arrBSK i) = some (x ^ (s2.arrs arrBSV i)))
    (hhas : ∀ v, 1 ≤ v → v ≤ s2.regs regPSB →
      ∃ i < s2.regs regPSB, O.decode ω1 (s2.arrs arrBSK i) = some (x ^ v) ∧
        s2.arrs arrBSV i = v) :
    let res := (bsgsGiantProg regX regFound regM).execDetH O s2 ω1
    let B := s2.regs regPSB
    let bitsB := s2.regs regBitsB
    (res.1.regs regFound = 0 ∨ res.1.regs regFound = 1) ∧
    (res.1.regs regFound = 1 →
      1 ≤ res.1.regs regM ∧ res.1.regs regM ≤ B * B ∧ x ^ (res.1.regs regM) = 1) ∧
    ((∃ q < B, ∃ v, 1 ≤ v ∧ v ≤ B ∧ x ^ ((q + 1) * B + 1) = x ^ v) →
      res.1.regs regFound = 1) ∧
    (∀ h g, O.decode ω1 h = some g → O.decode res.2.1 h = some g) ∧
    res.1.arrs = s2.arrs ∧
    (∀ r, r < 110 → r ≠ regFound → r ≠ regM → res.1.regs r = s2.regs r) ∧
    res.2.2.1 ≤ B * (35 * bitsB + 62) + 25 ∧
    res.2.2.2 ≤ B + 1 := by
  set B := s2.regs regPSB
  set bitsB := s2.regs regBitsB
  have hmInit := O.mul_spec ω1 (s2.regs regT2_0) (s2.regs regX) (x ^ B) x hcur hx
  set hInit := (O.mulStep ω1 (s2.regs regT2_0) (s2.regs regX)).1
  set ω2 := (O.mulStep ω1 (s2.regs regT2_0) (s2.regs regX)).2
  set s3 := ((((s2.setReg regT2_3 (s2.regs regT2_0)).setReg regT2_0 hInit).setReg regT2_4
    (B + 1)).setReg regFound 0).setReg regM 0
  have hs3_step : O.decode ω2 (s3.regs regT2_3) = some (x ^ B) := by
    simp only [s3, RAMState.setReg_regs_ne _ (by unfold regT2_3; omega : regT2_3 ≠ regM),
      RAMState.setReg_regs_ne _ (by unfold regT2_3; omega : regT2_3 ≠ regFound),
      RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_4),
      RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_0), RAMState.setReg_regs_same]
    exact hmInit.2 _ _ hcur
  have hs3_cur : O.decode ω2 (s3.regs regT2_0) = some (x ^ (B + 1)) := by
    simp only [s3, RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regT2_0 ≠ regM),
      RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regT2_0 ≠ regFound),
      RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_4), RAMState.setReg_regs_same,
      pow_succ]
    exact hmInit.1
  have hs3B : RAMExpr.eval s3 (.reg regPSB) = B := by
    simp only [RAMExpr.eval_reg, s3, RAMState.setReg_regs_ne _ hMB.symm,
      RAMState.setReg_regs_ne _ hFB.symm,
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_4),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_0),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_3), B]
  let gBody : RAMStmt := ramSeq
    [ binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3 regT1_4,
      bsgsGiantChk regFound regM,
      bsgsGiantAdv ]
  let GInv (k : ℕ) (u : RAMState) (ω : O.Ω) : Prop :=
    (u.regs regFound = 0 ∨ u.regs regFound = 1) ∧
    (u.regs regFound = 1 → 1 ≤ u.regs regM ∧ u.regs regM ≤ B * B ∧ x ^ (u.regs regM) = 1) ∧
    ((∃ q < k, ∃ v, 1 ≤ v ∧ v ≤ B ∧ x ^ ((q + 1) * B + 1) = x ^ v) → u.regs regFound = 1) ∧
    (k < B → u.regs regT2_4 = (k + 1) * B + 1 ∧
      O.decode ω (u.regs regT2_0) = some (x ^ ((k + 1) * B + 1))) ∧
    O.decode ω (u.regs regT2_3) = some (x ^ B) ∧
    (∀ h g, O.decode ω2 h = some g → O.decode ω h = some g) ∧
    u.arrs = s2.arrs ∧
    (∀ r, r < 110 → r ≠ regFound → r ≠ regM → u.regs r = s2.regs r)
  have hGLoop := forUpProg_detH_spec O (by decide : regT2_1 ≠ regT2_2) (.reg regPSB) gBody s3 ω2
    GInv (35 * bitsB + 55) 1
    ⟨Or.inl (by
        simp [s3, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1),
          RAMState.setReg_regs_ne _ (by unfold regT2_2; omega : regFound ≠ regT2_2), hFM]),
     fun h => by
       simp only [s3, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by unfold regT2_2; omega : regFound ≠ regT2_2),
         RAMState.setReg_regs_ne _ hFM, RAMState.setReg_regs_same] at h
       omega,
     by rintro ⟨q, hq, _⟩; omega,
     fun _ => ⟨by simp only [s3, RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_2),
         RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regT2_4 ≠ regM),
         RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regT2_4 ≠ regFound),
         RAMState.setReg_regs_same]; ring,
       by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_2)]; simpa using hs3_cur⟩,
     by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_2)]; exact hs3_step,
     fun _ _ h => h,
     by simp [s3],
     fun r hr hrf hrm => by
       simp only [s3, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by unfold regT2_2; omega : r ≠ regT2_2),
         RAMState.setReg_regs_ne _ hrm, RAMState.setReg_regs_ne _ hrf,
         RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : r ≠ regT2_4),
         RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0),
         RAMState.setReg_regs_ne _ (by unfold regT2_3; omega : r ≠ regT2_3)]⟩
    (fun k u ω hk hI hL ⟨hF01, hFSound, hFComp, hCurK, hStepK, hMonoK, hArrK, hRegK⟩ => by
      have hkB : k < B := by rw [hs3B] at hk; exact hk
      have huB : u.regs regPSB = B := hRegK regPSB (by decide) hFB.symm hMB.symm
      have huBi : u.regs regBitsB = bitsB := hRegK regBitsB (by decide) hFBi.symm hMBi.symm
      obtain ⟨huGExp, huCurD⟩ := hCurK hkB
      have hBS := binSearchProg_spec
        (by decide : List.Nodup [regPSB, regBitsB, regT2_0, regT1_0, regT1_1, regT1_2, regT1_3,
          regT1_4])
        u (by rw [huB, hArrK]; exact hsorted) (by rw [huB, huBi]; exact hbits)
      have hBSH : (binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3
          regT1_4).execDetH O u ω =
          ((binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3
            regT1_4).execPure u |>.1, ω,
           (binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3
            regT1_4).execPure u |>.2, 0) :=
        RAMStmt.execDetH_pure O (binSearchProg_isPure ..) u ω
      set uBS := (binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3
        regT1_4).execPure u |>.1
      set cBS := (binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3
        regT1_4).execPure u |>.2
      have huBS_reg : ∀ r, r < 110 ∨ r ≥ 125 → uBS.regs r = u.regs r := fun r hr =>
        hBS.2.2.2.2.2.1 r (ne_of_out_t1 hr (by decide) (by decide))
          (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
          (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
      have huBS_arr : uBS.arrs = s2.arrs := hBS.2.2.2.2.1.trans hArrK
      have hcBS : cBS ≤ 35 * bitsB + 20 := by simpa [cBS, huBi] using hBS.2.2.2.2.2.2
      have hChk : let r := (bsgsGiantChk regFound regM).execDetH O uBS ω
          r.2.1 = ω ∧ r.2.2.1 ≤ 20 ∧ r.2.2.2 = 0 ∧
          (r.1.regs regFound = 0 ∨ r.1.regs regFound = 1) ∧
          (r.1.regs regFound = 1 →
            1 ≤ r.1.regs regM ∧ r.1.regs regM ≤ B * B ∧ x ^ (r.1.regs regM) = 1) ∧
          ((∃ q < k + 1, ∃ v, 1 ≤ v ∧ v ≤ B ∧ x ^ ((q + 1) * B + 1) = x ^ v) →
            r.1.regs regFound = 1) ∧
          r.1.arrs = s2.arrs ∧
          (∀ r', r' ≠ regFound → r' ≠ regM → r.1.regs r' = uBS.regs r') := by
        have hF_eq : uBS.regs regFound = u.regs regFound := huBS_reg regFound (Or.inl hF)
        have hB_eq : uBS.regs regPSB = B := (huBS_reg regPSB (Or.inl (by decide))).trans huB
        have hCur_eq : uBS.regs regT2_0 = u.regs regT2_0 := huBS_reg regT2_0 (Or.inr (by decide))
        have hGExp_eq : uBS.regs regT2_4 = (k + 1) * B + 1 :=
          (huBS_reg regT2_4 (Or.inr (by decide))).trans huGExp
        set lo := uBS.regs regT1_0
        by_cases hF0 : u.regs regFound = 0
        · by_cases hHit : lo < B ∧ s2.arrs arrBSK lo = u.regs regT2_0
          · have hce : (bsgsGiantChk regFound regM).execDetH O uBS ω =
                ((uBS.setReg regFound 1).setReg regM (((k + 1) * B + 1) - s2.arrs arrBSV lo),
                 ω, ((bsgsGiantChk regFound regM).execDetH O uBS ω).2.2.1, 0) ∧
                ((bsgsGiantChk regFound regM).execDetH O uBS ω).2.2.1 ≤ 20 := by
              simp only [bsgsGiantChk, ramSeq_cons_cons, ramSeq_singleton, execDetH_ite,
                execDetH_seq, execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
                RAMExpr.eval_load, RAMExpr.eval_sub, RAMExpr.eval_eq, RAMExpr.eval_lt,
                RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_sub,
                RAMExpr.cost_eq, RAMExpr.cost_lt, hF_eq, hF0, ↓reduceIte, ite_one_ne_zero, hB_eq,
                hHit.1, huBS_arr, hCur_eq, hHit.2,
                RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regT2_4 ≠ regFound),
                hGExp_eq, RAMState.setReg_arrs,
                RAMState.setReg_regs_ne _ (by unfold regT1_0; omega : regT1_0 ≠ regFound), lo]
              exact ⟨trivial, by omega⟩
            rw [hce.1]; dsimp only
            obtain ⟨hv1, hvB, hvD⟩ := htab lo hHit.1
            have hvD' : O.decode ω (s2.arrs arrBSK lo) = some (x ^ (s2.arrs arrBSV lo)) :=
              hMonoK _ _ (hmInit.2 _ _ hvD)
            rw [hHit.2, huCurD] at hvD'
            have hpow_eq : x ^ ((k + 1) * B + 1) = x ^ (s2.arrs arrBSV lo) := Option.some.inj hvD'
            have hge : s2.arrs arrBSV lo ≤ (k + 1) * B + 1 := by
              have h1 : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left B (by omega)
              omega
            have hsub_pow : x ^ ((k + 1) * B + 1 - s2.arrs arrBSV lo) = 1 := by
              have h1 : x ^ ((k + 1) * B + 1 - s2.arrs arrBSV lo) * x ^ (s2.arrs arrBSV lo) =
                  1 * x ^ (s2.arrs arrBSV lo) := by
                rw [← pow_add, Nat.sub_add_cancel hge, hpow_eq, one_mul]
              exact mul_right_cancel h1
            have hB2le : (k + 1) * B + 1 - s2.arrs arrBSV lo ≤ B * B := by
              have h1 : (k + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
              omega
            have hpos : 1 ≤ (k + 1) * B + 1 - s2.arrs arrBSV lo := by
              have h1 : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left B (by omega)
              omega
            refine ⟨rfl, hce.2, rfl,
              Or.inr (by simp [RAMState.setReg_regs_ne _ hFM]),
              fun _ => ⟨by simp only [RAMState.setReg_regs_same]; exact hpos,
                by simp only [RAMState.setReg_regs_same]; exact hB2le,
                by simp only [RAMState.setReg_regs_same]; exact hsub_pow⟩,
              fun _ => by simp [RAMState.setReg_regs_ne _ hFM],
              by simp [huBS_arr],
              fun r' h1 h2 => by
                simp only [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1]⟩
          · have hce : (bsgsGiantChk regFound regM).execDetH O uBS ω =
                (uBS, ω, ((bsgsGiantChk regFound regM).execDetH O uBS ω).2.2.1, 0) ∧
                ((bsgsGiantChk regFound regM).execDetH O uBS ω).2.2.1 ≤ 20 := by
              by_cases hlt : lo < B
              · have hne : s2.arrs arrBSK lo ≠ u.regs regT2_0 := fun heq => hHit ⟨hlt, heq⟩
                simp only [bsgsGiantChk, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
                  RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.eval_lt,
                  RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq,
                  RAMExpr.cost_lt, hF_eq, hF0, ↓reduceIte, ite_one_ne_zero, hB_eq, hlt, huBS_arr,
                  hCur_eq, hne, ite_zero_ne_zero, lo]
                exact ⟨trivial, by omega⟩
              · simp only [bsgsGiantChk, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
                  RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.eval_lt,
                  RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq,
                  RAMExpr.cost_lt, hF_eq, hF0, ↓reduceIte, ite_one_ne_zero, hB_eq, hlt,
                  ite_zero_ne_zero, lo]
                exact ⟨trivial, by omega⟩
            rw [hce.1]; dsimp only
            refine ⟨rfl, hce.2, rfl, Or.inl (hF_eq.trans hF0),
              fun h => absurd (hF_eq.symm.trans h) (by omega), ?_, huBS_arr, fun _ _ _ => rfl⟩
            rintro ⟨q, hq, v, hv1, hvB, hxv⟩
            by_cases hqk : q < k
            · exact hF_eq.trans (hFComp ⟨q, hqk, v, hv1, hvB, hxv⟩)
            · have hqeq : q = k := by omega
              subst hqeq
              obtain ⟨j, hjB, hjD, _⟩ := hhas v hv1 hvB
              have hjD' : O.decode ω (s2.arrs arrBSK j) = some (x ^ ((q + 1) * B + 1)) := by
                rw [hxv]; exact hMonoK _ _ (hmInit.2 _ _ hjD)
              have hjEq : s2.arrs arrBSK j = u.regs regT2_0 :=
                O.decode_inj ω (s2.arrs arrBSK j) (u.regs regT2_0) (x ^ ((q + 1) * B + 1))
                  hjD' huCurD
              have hiff := hBS.2.2.2.1
              rw [huB, hArrK] at hiff
              exact absurd (hiff.mpr ⟨j, hjB, hjEq⟩) hHit
        · have hF1 : u.regs regFound = 1 := by omega
          have hce : (bsgsGiantChk regFound regM).execDetH O uBS ω = (uBS, ω, 4, 0) := by
            simp only [bsgsGiantChk, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
              RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.eval_lt,
              RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq,
              RAMExpr.cost_lt, hF_eq, hF1, one_ne_zero, ↓reduceIte, ite_zero_ne_zero]
          rw [hce]; dsimp only
          refine ⟨rfl, by omega, rfl, Or.inr (hF_eq.trans hF1),
            fun _ => by rw [huBS_reg regM (Or.inl hM)]; exact hFSound hF1,
            fun _ => hF_eq.trans hF1, huBS_arr, fun _ _ _ => rfl⟩
      rcases hrChk : (bsgsGiantChk regFound regM).execDetH O uBS ω with ⟨uC, ωC, cC, qC⟩
      rw [hrChk] at hChk; dsimp only at hChk
      obtain ⟨hωC, hcC, hqC, hCF01, hCFSound, hCFComp, hCArr, hCReg⟩ := hChk
      rw [hωC, hqC] at hrChk
      have hbody_split : gBody.execDetH O u ω =
          let rA := bsgsGiantAdv.execDetH O uC ω
          (rA.1, rA.2.1, cBS + (cC + rA.2.2.1), rA.2.2.2) := by
        simp only [gBody, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hBSH, hrChk, zero_add]
      rw [hbody_split]
      have huCI : uC.regs regT2_1 = k :=
        (hCReg regT2_1 (by unfold regT2_1; omega) (by unfold regT2_1; omega)).trans
          ((huBS_reg regT2_1 (Or.inr (by decide))).trans hI)
      have huCL : uC.regs regT2_2 = RAMExpr.eval s3 (.reg regPSB) :=
        (hCReg regT2_2 (by unfold regT2_2; omega) (by unfold regT2_2; omega)).trans
          ((huBS_reg regT2_2 (Or.inr (by decide))).trans hL)
      have huCB : uC.regs regPSB = B := (hCReg regPSB hFB.symm hMB.symm).trans
        ((huBS_reg regPSB (Or.inl (by decide))).trans huB)
      have huCCur : uC.regs regT2_0 = u.regs regT2_0 :=
        (hCReg regT2_0 (by unfold regT2_0; omega) (by unfold regT2_0; omega)).trans
          (huBS_reg regT2_0 (Or.inr (by decide)))
      have huCStep : uC.regs regT2_3 = u.regs regT2_3 :=
        (hCReg regT2_3 (by unfold regT2_3; omega) (by unfold regT2_3; omega)).trans
          (huBS_reg regT2_3 (Or.inr (by decide)))
      have huCGExp : uC.regs regT2_4 = (k + 1) * B + 1 :=
        (hCReg regT2_4 (by unfold regT2_4; omega) (by unfold regT2_4; omega)).trans
          ((huBS_reg regT2_4 (Or.inr (by decide))).trans huGExp)
      by_cases hnext : k + 1 < B
      · have hmA := O.mul_spec ω (u.regs regT2_0) (u.regs regT2_3) (x ^ ((k + 1) * B + 1)) (x ^ B)
          huCurD hStepK
        set hA := (O.mulStep ω (u.regs regT2_0) (u.regs regT2_3)).1
        set ωA := (O.mulStep ω (u.regs regT2_0) (u.regs regT2_3)).2
        have hAe : bsgsGiantAdv.execDetH O uC ω =
            ((uC.setReg regT2_0 hA).setReg regT2_4 ((k + 1) * B + 1 + B), ωA, 12, 1) := by
          simp only [bsgsGiantAdv, ramSeq_cons_cons, ramSeq_singleton, execDetH_ite,
            execDetH_seq, execDetH_oracleMul, execDetH_assign, RAMExpr.eval_const,
            RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_lt, RAMExpr.cost_const,
            RAMExpr.cost_reg, RAMExpr.cost_add, RAMExpr.cost_lt, huCI, huCB, hnext, ↓reduceIte,
            ite_one_ne_zero, huCCur, huCStep, hA, ωA,
            RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_0), huCGExp,
            RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_0), add_zero]
        rw [hAe]; dsimp only
        have hF_pres : ∀ v, (((uC.setReg regT2_0 hA).setReg regT2_4
            ((k + 1) * B + 1 + B)).setReg regT2_1 v).regs regFound = uC.regs regFound :=
          fun v => by
            simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1),
              RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regFound ≠ regT2_4),
              RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regFound ≠ regT2_0)]
        have hM_pres : ∀ v, (((uC.setReg regT2_0 hA).setReg regT2_4
            ((k + 1) * B + 1 + B)).setReg regT2_1 v).regs regM = uC.regs regM := fun v => by
          simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regM ≠ regT2_1),
            RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regM ≠ regT2_4),
            RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regM ≠ regT2_0)]
        refine ⟨by simp [huCI],
          by simp [huCL],
          ⟨by rw [hF_pres]; exact hCF01,
           fun h => by rw [hF_pres] at h; rw [hM_pres]; exact hCFSound h,
           fun h => by rw [hF_pres]; exact hCFComp h,
           fun _ => ⟨by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_1),
               RAMState.setReg_regs_same]; ring,
             by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1),
               RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_4),
               RAMState.setReg_regs_same]
                rw [show (k + 1 + 1) * B + 1 = (k + 1) * B + 1 + B by ring, pow_add]
                exact hmA.1⟩,
           by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_1),
               RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_4),
               RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_0), huCStep]
              exact hmA.2 _ _ hStepK,
           fun h g hg => hmA.2 _ _ (hMonoK h g hg),
           by simp [hCArr],
           fun r hr hrf hrm => by
             simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
               RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : r ≠ regT2_4),
               RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0)]
             exact (hCReg r hrf hrm).trans ((huBS_reg r (Or.inl hr)).trans (hRegK r hr hrf hrm))⟩,
          by omega, le_rfl⟩
      · have hAe : bsgsGiantAdv.execDetH O uC ω = (uC, ω, 6, 0) := by
          simp only [bsgsGiantAdv, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
            RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_lt, RAMExpr.cost_const,
            RAMExpr.cost_reg, RAMExpr.cost_add, RAMExpr.cost_lt, huCI, huCB, hnext, ↓reduceIte,
            ite_zero_ne_zero]
        rw [hAe]; dsimp only
        refine ⟨huCI, huCL,
          ⟨by rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1)]
              exact hCF01,
           fun h => by
             rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1)] at h
             rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regM ≠ regT2_1)]
             exact hCFSound h,
           fun h => by
             rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1)]
             exact hCFComp h,
           fun h => absurd h hnext,
           by rw [RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_1), huCStep]; exact hStepK,
           hMonoK, by simp [hCArr],
           fun r hr hrf hrm => by
             rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1)]
             exact (hCReg r hrf hrm).trans ((huBS_reg r (Or.inl hr)).trans (hRegK r hr hrf hrm))⟩,
          by omega, Nat.zero_le 1⟩)
  have hGFin : GInv B ((forUpProg regT2_1 regT2_2 (.reg regPSB) gBody).execDetH O s3 ω2).1
      ((forUpProg regT2_1 regT2_2 (.reg regPSB) gBody).execDetH O s3 ω2).2.1 := by
    simpa [hs3B] using hGLoop.2.2.1
  have hGCost : ((forUpProg regT2_1 regT2_2 (.reg regPSB) gBody).execDetH O s3 ω2).2.2.1 ≤
      1 + 6 + B * (35 * bitsB + 55 + 7) := by
    simpa [hs3B] using hGLoop.2.2.2.1
  have hGQ : ((forUpProg regT2_1 regT2_2 (.reg regPSB) gBody).execDetH O s3 ω2).2.2.2 ≤ B * 1 := by
    simpa [hs3B] using hGLoop.2.2.2.2
  have hGInit : (bsgsGiantProg regX regFound regM).execDetH O s2 ω1 =
      let r := (forUpProg regT2_1 regT2_2 (.reg regPSB) gBody).execDetH O s3 ω2
      (r.1, r.2.1, 13 + r.2.2.1, 1 + r.2.2.2) := by
    simp only [bsgsGiantProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_assign,
      execDetH_oracleMul, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add,
      RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_3),
      RAMState.setReg_regs_ne _ (by unfold regT2_3; omega : regX ≠ regT2_3),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_0),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_3), zero_add]
    change let r := (forUpProg regT2_1 regT2_2 (.reg regPSB) gBody).execDetH O s3 ω2
      (r.1, r.2.1, 2 + (3 + (4 + (2 + (2 + r.2.2.1)))), 1 + r.2.2.2) =
        (r.1, r.2.1, 13 + r.2.2.1, 1 + r.2.2.2)
    dsimp only
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
  rw [hGInit]; dsimp only
  obtain ⟨hF01, hFSound, hFComp, _, _, hMonoF, hArrF, hRegF⟩ := hGFin
  have hcEq : B * (35 * bitsB + 55 + 7) = B * (35 * bitsB + 62) := by ring
  exact ⟨hF01, hFSound, hFComp, fun h g hg => hMonoF _ _ (hmInit.2 _ _ hg), hArrF, hRegF,
    by omega, by omega⟩

/-- Correctness, unconditional soundness, conditional completeness (when `orderOf x ≤ B ^ 2`),
and `O(B)` query / `O(B * bitsB)` step bounds of `bsgsOrderMultProg` under any `DetHandleOracle`. -/
theorem bsgsOrderMultProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {regX regFound regM : ℕ} (hX : regX < 110) (hF : regFound < 110) (hM : regM < 110)
    (hFM : regFound ≠ regM)
    (hFB : regFound ≠ regPSB) (hMB : regM ≠ regPSB)
    (hFBi : regFound ≠ regBitsB) (hMBi : regM ≠ regBitsB)
    (s₀ : RAMState) (ω₀ : O.Ω) (x : G)
    (hB : 1 ≤ s₀.regs regPSB) (hbits : s₀.regs regPSB < 2 ^ (s₀.regs regBitsB))
    (hx : O.decode ω₀ (s₀.regs regX) = some x) :
    let res := (bsgsOrderMultProg regX regFound regM).execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    (res.1.regs regFound = 0 ∨ res.1.regs regFound = 1) ∧
    (res.1.regs regFound = 1 →
      1 ≤ res.1.regs regM ∧ res.1.regs regM ≤ B * B ∧ x ^ (res.1.regs regM) = 1) ∧
    ((1 ≤ orderOf x ∧ orderOf x ≤ B * B) → res.1.regs regFound = 1) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrBSK → a ≠ arrBSV → a ≠ arrSortTK → a ≠ arrSortTV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r < 110 → r ≠ regFound → r ≠ regM → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ bitsB * (160 * B + 100) + 120 * B + 120 ∧
    res.2.2.2 ≤ 2 * B := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  have hBaby := bsgsBabyProg_spec O hX s₀ ω₀ x hB hx
  rcases hr1 : (bsgsBabyProg regX).execDetH O s₀ ω₀ with ⟨s1, ω1, c1, q1⟩
  rw [hr1] at hBaby; dsimp only at hBaby
  obtain ⟨h1Cur, h1Tab, h1Mono, h1Arr, h1Reg, hc1, hq1⟩ := hBaby
  have hs1B : s1.regs regPSB = B := h1Reg regPSB (by decide)
  have hs1Bi : s1.regs regBitsB = bitsB := h1Reg regBitsB (by decide)
  have hs1X : s1.regs regX = s₀.regs regX := h1Reg regX hX
  have hSortPure := mergeSortProg_spec
    (by decide : List.Nodup [arrBSK, arrBSV, arrSortTK, arrSortTV])
    (by decide : List.Nodup [regPSB, regBitsB, regT1_0, regT1_1, regT1_2, regT1_3, regT1_4,
      regT1_5, regT1_6, regT1_7, regT1_8, regT1_9, regT1_10])
    s1 (by rw [hs1B, hs1Bi]; exact le_of_lt hbits)
  have hSortH : bsgsSortProg.execDetH O s1 ω1 =
      ((bsgsSortProg.execPure s1).1, ω1, (bsgsSortProg.execPure s1).2, 0) :=
    RAMStmt.execDetH_pure O (mergeSortProg_isPure ..) s1 ω1
  set s2 := (bsgsSortProg.execPure s1).1
  set c2 := (bsgsSortProg.execPure s1).2
  have hs2Reg : ∀ r, r < 110 ∨ r ≥ 125 → s2.regs r = s1.regs r := fun r hr =>
    hSortPure.2.2.2.1 r (ne_of_out_t1 hr (by decide) (by decide))
      (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
      (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
      (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
      (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
      (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
  have hs2B : s2.regs regPSB = B := (hs2Reg regPSB (Or.inl (by decide))).trans hs1B
  have hs2Bi : s2.regs regBitsB = bitsB := (hs2Reg regBitsB (Or.inl (by decide))).trans hs1Bi
  have hs2Pair : PairSetEq (s2.arrs arrBSK) (s2.arrs arrBSV) (s1.arrs arrBSK) (s1.arrs arrBSV) B
      := by simpa [s2, bsgsSortProg, hs1B] using hSortPure.2.1
  have hGiant := bsgsGiantProg_spec O hX hF hM hFM hFB hMB hFBi hMBi s2 ω1 x
    (by rw [hs2B, hs2Bi]; exact hbits)
    (by rw [hs2B, hs2Reg regT2_0 (Or.inr (by decide))]; exact h1Cur)
    (by rw [hs2Reg regX (Or.inl hX), hs1X]; exact h1Mono _ _ hx)
    (by rw [hs2B]; simpa [s2, bsgsSortProg, hs1B] using hSortPure.1)
    (fun i hi => by
      rw [hs2B] at hi ⊢
      obtain ⟨r, hr, hkr, hvr⟩ :=
        (hs2Pair (s2.arrs arrBSK i) (s2.arrs arrBSV i)).mp ⟨i, hi, rfl, rfl⟩
      rw [← hkr, ← hvr]
      have ht := h1Tab r hr
      exact ⟨by omega, by omega, by rw [ht.2]; exact ht.1⟩)
    (fun v hv1 hvB => by
      rw [hs2B] at hvB ⊢
      have ht := h1Tab (v - 1) (by omega)
      have hv1' : v - 1 + 1 = v := by omega
      rw [hv1'] at ht
      obtain ⟨i, hi, hki, hvi⟩ :=
        (hs2Pair (s1.arrs arrBSK (v - 1)) v).mpr ⟨v - 1, by omega, rfl, ht.2⟩
      exact ⟨i, hi, by rw [hki]; exact ht.1, hvi⟩)
  rcases hr3 : (bsgsGiantProg regX regFound regM).execDetH O s2 ω1 with ⟨s3, ω3, c3, q3⟩
  rw [hr3] at hGiant; dsimp only at hGiant
  rw [hs2B, hs2Bi] at hGiant
  obtain ⟨hF01, hFSound, hFComp, hMono3, hArr3, hReg3, hc3, hq3⟩ := hGiant
  have hc2 : c2 ≤ bitsB * (120 * B + 80) + 20 := by
    simpa [c2, bsgsSortProg, hs1B, hs1Bi] using hSortPure.2.2.2.2
  have hAll : (bsgsOrderMultProg regX regFound regM).execDetH O s₀ ω₀ =
      (s3, ω3, c1 + (c2 + c3), q1 + q3) := by
    simp only [bsgsOrderMultProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hr1, hSortH,
      hr3, s2, c2, zero_add]
  rw [hAll]; dsimp only
  refine ⟨hF01, hFSound, ?_,
    fun h g hg => hMono3 _ _ (h1Mono h g hg),
    fun a h1 h2 h3 h4 => (congrFun hArr3 a).trans ((hSortPure.2.2.1 a h1 h2 h3 h4).trans
      (h1Arr a h1 h2)),
    fun r hr hrf hrm => (hReg3 r hr hrf hrm).trans ((hs2Reg r (Or.inl hr)).trans (h1Reg r hr)),
    ?_, by omega⟩
  · rintro ⟨hd1, hdB⟩
    set d := orderOf x
    have hqlt : (d - 1) / B < B := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hrlt : (d - 1) % B < B := Nat.mod_lt _ (by omega)
    set q := (d - 1) / B
    set v := B - (d - 1) % B
    have hv1 : 1 ≤ v := by omega
    have hvB : v ≤ B := by omega
    have hdiv : q * B + (d - 1) % B = d - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (d - 1) B
    have hsum : (q + 1) * B + 1 = d + v := by
      have h1 : (q + 1) * B = q * B + B := by ring
      omega
    have hpow : x ^ ((q + 1) * B + 1) = x ^ v := by
      rw [hsum, pow_add, pow_orderOf_eq_one, one_mul]
    exact hFComp ⟨q, hqlt, v, hv1, hvB, hpow⟩
  · have hmul1 : B * (35 * bitsB + 62) = 35 * (B * bitsB) + 62 * B := by ring
    have hmul2 : bitsB * (120 * B + 80) = 120 * (B * bitsB) + 80 * bitsB := by ring
    have hmul3 : bitsB * (160 * B + 100) = 160 * (B * bitsB) + 100 * bitsB := by ring
    omega

private def bsgsIdTail (regX : ℕ) : RAMStmt :=
  .ite (.reg regGotId)
    (ramSeq
      [ .assign regT2_0 (.sub (.reg regBsgsM) (.const 1)),
        .assign regT2_1 (.reg regX),
        ramPowProg regT2_1 regX regT2_0 regBitsB2 regId regT1_0 regT1_1 regT1_2 regT1_3 ])
    .skip

/-- 1D BSGS identity finder: given `regX` decoding to `x : G`, `B ≥ 1`, `B < 2 ^ bitsB`,
`B ^ 2 < 2 ^ bitsB2`, finds `id = 1 ∈ G` in `regId` and sets `regGotId = 1` whenever
`1 ≤ orderOf x ≤ B ^ 2`, using `≤ 2 * B + 2 * bitsB2` queries and `O(B * bitsB + bitsB2)` steps. -/
def bsgsIdProg (regX : ℕ) : RAMStmt :=
  ramSeq [ bsgsOrderMultProg regX regGotId regBsgsM, bsgsIdTail regX ]

/-- `bsgsIdProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem bsgsIdProg_isDetFS (regX : ℕ) : (bsgsIdProg regX).IsDetFS :=
  ⟨bsgsOrderMultProg_isDetFS .., ⟨⟨trivial, trivial, ramPowProg_isDetFS ..⟩, trivial⟩⟩

/-- Correctness and `O(B)` query / `O(B * bitsB)` step bounds of `bsgsIdProg`. -/
theorem bsgsIdProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {regX : ℕ} (hX : regX < 110) (hXId : regX ≠ regId) (hXG : regX ≠ regGotId)
    (hXM : regX ≠ regBsgsM) (hXBi2 : regX ≠ regBitsB2)
    (s₀ : RAMState) (ω₀ : O.Ω) (x : G)
    (hB : 1 ≤ s₀.regs regPSB) (hbits : s₀.regs regPSB < 2 ^ (s₀.regs regBitsB))
    (hbits2 : s₀.regs regPSB * s₀.regs regPSB < 2 ^ (s₀.regs regBitsB2))
    (hx : O.decode ω₀ (s₀.regs regX) = some x) :
    let res := (bsgsIdProg regX).execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bitsB2 := s₀.regs regBitsB2
    (res.1.regs regGotId = 0 ∨ res.1.regs regGotId = 1) ∧
    (res.1.regs regGotId = 1 → O.decode res.2.1 (res.1.regs regId) = some 1) ∧
    ((1 ≤ orderOf x ∧ orderOf x ≤ B * B) → res.1.regs regGotId = 1) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrBSK → a ≠ arrBSV → a ≠ arrSortTK → a ≠ arrSortTV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r < 110 → r ≠ regId → r ≠ regGotId → r ≠ regBsgsM → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ bitsB * (160 * B + 100) + 120 * B + 40 * bitsB2 + 160 ∧
    res.2.2.2 ≤ 2 * B + 2 * bitsB2 := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bitsB2 := s₀.regs regBitsB2
  have hOM := bsgsOrderMultProg_spec O hX (by decide : regGotId < 110) (by decide : regBsgsM < 110)
    (by decide) (by decide) (by decide) (by decide) (by decide) s₀ ω₀ x hB hbits hx
  rcases hr1 : (bsgsOrderMultProg regX regGotId regBsgsM).execDetH O s₀ ω₀ with ⟨s1, ω1, c1, q1⟩
  rw [hr1] at hOM; dsimp only at hOM
  obtain ⟨hF01, hFSound, hFComp, hMono1, hArr1, hReg1, hc1, hq1⟩ := hOM
  simp only [bsgsIdProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hr1]
  by_cases hG1 : s1.regs regGotId = 1
  · obtain ⟨hm1, hmB2, hxm1⟩ := hFSound hG1
    set s2 := (s1.setReg regT2_0 (s1.regs regBsgsM - 1)).setReg regT2_1 (s1.regs regX)
    have hnodup : List.Nodup
        [regT2_1, regX, regT2_0, regBitsB2, regId, regT1_0, regT1_1, regT1_2, regT1_3] := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq]
      refine ⟨⟨by unfold regT2_1; omega, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide⟩,
        ⟨by unfold regT2_0; omega, hXBi2, hXId, by unfold regT1_0; omega, by unfold regT1_1; omega,
          by unfold regT1_2; omega, by unfold regT1_3; omega⟩,
        by decide⟩
    have hPow := ramPowProg_spec_mul O hnodup s2 ω1 x x
      (by simp only [s2, RAMState.setReg_regs_same, hReg1 regX hX hXG hXM]; exact hMono1 _ _ hx)
      (by simp only [s2, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regX ≠ regT2_1),
          RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regX ≠ regT2_0),
          hReg1 regX hX hXG hXM]; exact hMono1 _ _ hx)
      (by simp only [s2, RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1),
          RAMState.setReg_regs_same, RAMState.setReg_regs_ne _ (by decide : regBitsB2 ≠ regT2_1),
          RAMState.setReg_regs_ne _ (by decide : regBitsB2 ≠ regT2_0),
          hReg1 regBitsB2 (by decide) (by decide) (by decide)]
          change s1.regs regBsgsM - 1 < 2 ^ bitsB2
          have hlt : B * B < 2 ^ bitsB2 := hbits2
          have hle : s1.regs regBsgsM ≤ B * B := hmB2
          omega)
    rcases hrP : (ramPowProg regT2_1 regX regT2_0 regBitsB2 regId regT1_0 regT1_1 regT1_2
        regT1_3).execDetH O s2 ω1 with ⟨sP, ωP, cP, qP⟩
    rw [hrP] at hPow; dsimp only at hPow
    obtain ⟨hPId, hPMono, hPArr, hPReg, hPc, hPq⟩ := hPow
    have hs2Exp : s2.regs regT2_0 = s1.regs regBsgsM - 1 := by
      simp only [s2, RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1),
        RAMState.setReg_regs_same]
    have hs2Bi2 : s2.regs regBitsB2 = bitsB2 := by
      simp only [s2, RAMState.setReg_regs_ne _ (by decide : regBitsB2 ≠ regT2_1),
        RAMState.setReg_regs_ne _ (by decide : regBitsB2 ≠ regT2_0),
        hReg1 regBitsB2 (by decide) (by decide) (by decide), bitsB2]
    rw [hs2Exp] at hPId; rw [hs2Bi2] at hPc hPq
    have hpow1 : x * x ^ (s1.regs regBsgsM - 1) = 1 := by
      rw [← pow_succ', show s1.regs regBsgsM - 1 + 1 = s1.regs regBsgsM by omega, hxm1]
    rw [hpow1] at hPId
    have hite : (bsgsIdTail regX).execDetH O s1 ω1 = (sP, ωP, 7 + cP, qP) := by
      simp only [bsgsIdTail, execDetH_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_sub, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_sub, hG1, ne_eq,
        one_ne_zero, not_false_eq_true, ↓reduceIte, ramSeq_cons_cons, ramSeq_singleton,
        execDetH_seq, execDetH_assign,
        RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regX ≠ regT2_0), s2, hrP, zero_add]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
    rw [hite]; dsimp only
    have hsPG : sP.regs regGotId = 1 := by
      rw [hPReg regGotId (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [s2, RAMState.setReg_regs_ne _ (by decide : regGotId ≠ regT2_1),
        RAMState.setReg_regs_ne _ (by decide : regGotId ≠ regT2_0), hG1]
    refine ⟨Or.inr hsPG, fun _ => hPId, fun _ => hsPG,
      fun h g hg => hPMono _ _ (hMono1 h g hg),
      fun a h1 h2 h3 h4 => by
        rw [congrFun hPArr a]; simp only [s2, RAMState.setReg_arrs]; exact hArr1 a h1 h2 h3 h4,
      fun r hr hrId hrG hrM => by
        rw [hPReg r hrId (by unfold regT1_0; omega) (by unfold regT1_1; omega)
          (by unfold regT1_2; omega) (by unfold regT1_3; omega)]
        simp only [s2, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
          RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0)]
        exact hReg1 r hr hrG hrM,
      by dsimp only [B, bitsB, bitsB2] at *; omega,
      by dsimp only [B, bitsB, bitsB2] at *; omega⟩
  · have hG0 : s1.regs regGotId = 0 := by omega
    have hite : (bsgsIdTail regX).execDetH O s1 ω1 = (s1, ω1, 2, 0) := by
      simp only [bsgsIdTail, execDetH_ite, execDetH_skip, RAMExpr.eval_reg, RAMExpr.cost_reg,
        hG0, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [hite]; dsimp only
    refine ⟨Or.inl hG0, fun h => absurd (hG0.symm.trans h) (by omega),
      fun hord => absurd (hFComp hord) (by omega), hMono1, hArr1,
      fun r hr _ hrG hrM => hReg1 r hr hrG hrM,
      by dsimp only [B, bitsB, bitsB2] at *; omega,
      by dsimp only [B, bitsB, bitsB2] at *; omega⟩

private theorem bsgsBabyProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {regX : ℕ} (s₀ : RAMState) (ω₀ : O.Ω) (hB : 1 ≤ s₀.regs regPSB) :
    let res := (bsgsBabyProg regX).execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    (∀ r < B, res.1.arrs arrBSV r = r + 1) ∧
    (∀ a, a ≠ arrBSK → a ≠ arrBSV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, res.1.regs r = s₀.regs r) ∧ res.2.2.1 ≤ 22 * B + 20 ∧ res.2.2.2 ≤ B - 1 := by
  set B := s₀.regs regPSB
  set s1 := ((s₀.setArr arrBSK 0 (s₀.regs regX)).setArr arrBSV 0 1).setReg regT2_0 (s₀.regs regX)
  let body : RAMStmt := ramSeq
    [ .oracleMul regT2_0 (.reg regT2_0) (.reg regX),
      .store arrBSK (.add (.reg regT2_1) (.const 1)) (.reg regT2_0),
      .store arrBSV (.add (.reg regT2_1) (.const 1)) (.add (.reg regT2_1) (.const 2)) ]
  let Inv (k : ℕ) (u : RAMState) (_ : O.Ω) : Prop :=
    (∀ r ≤ k, u.arrs arrBSV r = r + 1) ∧
    (∀ a, a ≠ arrBSK → a ≠ arrBSV → u.arrs a = s₀.arrs a) ∧ (∀ r < 110, u.regs r = s₀.regs r)
  have hL := forUpProg_detH_spec O (by decide : regT2_1 ≠ regT2_2)
    (.sub (.reg regPSB) (.const 1)) body s1 ω₀ Inv 15 1
    ⟨fun r hr => by
       have hr0 : r = 0 := by omega
       subst hr0; simp [s1],
     fun a h1 h2 => by
       ext j; simp only [RAMState.setReg_arrs, s1, RAMState.setArr_arrs_ne_arr _ h2,
         RAMState.setArr_arrs_ne_arr _ h1],
     fun r hr => by
       simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by unfold regT2_2; omega : r ≠ regT2_2), s1,
         RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0), RAMState.setArr_regs]⟩
    (fun k u ω _ hI hL ⟨htab, harr, hreg⟩ => by
      set hNew := (O.mulStep ω (u.regs regT2_0) (u.regs regX)).1
      set ω' := (O.mulStep ω (u.regs regT2_0) (u.regs regX)).2
      have hst : body.execDetH O u ω =
          (((u.setReg regT2_0 hNew).setArr arrBSK (k + 1) hNew).setArr arrBSV (k + 1) (k + 2),
           ω', (body.execDetH O u ω).2.2.1, 1) ∧ (body.execDetH O u ω).2.2.1 ≤ 15 := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_oracleMul,
          execDetH_store, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add, hI,
          RAMState.setReg_regs_ne _ (by decide : regT2_1 ≠ regT2_0), RAMState.setReg_regs_same,
          RAMState.setArr_regs, hNew, ω', zero_add]
        exact ⟨trivial, by omega⟩
      rw [hst.1]; dsimp only
      refine ⟨by simp [RAMState.setArr_regs, hI],
        by simp [RAMState.setArr_regs, hL],
        ⟨fun r hr => by
           simp only [RAMState.setReg_arrs]
           by_cases hrk : r = k + 1
           · subst hrk; simp
           · rw [RAMState.setArr_arrs_ne_idx _ _ hrk,
               RAMState.setArr_arrs_ne_arr _ (by decide : arrBSV ≠ arrBSK), RAMState.setReg_arrs]
             exact htab r (by omega),
         fun a h1 h2 => by
           ext j; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ h2,
             RAMState.setArr_arrs_ne_arr _ h1]; exact congrFun (harr a h1 h2) j,
         fun r hr => by
           simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
             RAMState.setArr_regs,
             RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0)]
           exact hreg r hr⟩, hst.2, le_rfl⟩)
  have hev : RAMExpr.eval s1 (.sub (.reg regPSB) (.const 1)) = B - 1 := by
    simp [s1, B]
  rw [hev] at hL
  have hfull : (bsgsBabyProg regX).execDetH O s₀ ω₀ =
      let r := (forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O s1 ω₀
      (r.1, r.2.1, 8 + r.2.2.1, r.2.2.2) := by
    simp only [bsgsBabyProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_store,
      execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const,
      RAMExpr.cost_reg, RAMState.setArr_regs, s1, body, zero_add]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by
      let c := ((forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O
        s1 ω₀).2.2.1
      change 3 + (3 + (2 + c)) = 8 + c
      omega) rfl))
  rw [hfull]; dsimp only
  have hc :
      ((forUpProg regT2_1 regT2_2 (.sub (.reg regPSB) (.const 1)) body).execDetH O s1 ω₀).2.2.1 ≤
      3 + 6 + (B - 1) * (15 + 7) := by simpa using hL.2.2.2.1
  have hmul : (B - 1) * (15 + 7) = 22 * (B - 1) := by ring
  exact ⟨fun r hr => hL.2.2.1.1 r (by omega), hL.2.2.1.2.1, hL.2.2.1.2.2,
    by dsimp only [B] at hc hmul hB ⊢; omega, by simpa using hL.2.2.2.2⟩

private theorem bsgsGiantProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {regX regFound regM : ℕ} (hX : regX < 110) (hF : regFound < 110) (hM : regM < 110)
    (hFM : regFound ≠ regM) (hFB : regFound ≠ regPSB) (hMB : regM ≠ regPSB)
    (hFBi : regFound ≠ regBitsB) (hMBi : regM ≠ regBitsB)
    (s2 : RAMState) (ω2 : O.Ω) (hbits : s2.regs regPSB < 2 ^ s2.regs regBitsB)
    (hsort : ∀ i j, i ≤ j → j < s2.regs regPSB → s2.arrs arrBSK i ≤ s2.arrs arrBSK j)
    (hval : ∀ i < s2.regs regPSB, 1 ≤ s2.arrs arrBSV i ∧ s2.arrs arrBSV i ≤ s2.regs regPSB) :
    let res := (bsgsGiantProg regX regFound regM).execDetH O s2 ω2
    let B := s2.regs regPSB; let bitsB := s2.regs regBitsB
    (res.1.regs regFound = 0 ∨ res.1.regs regFound = 1) ∧
    (res.1.regs regFound = 1 → 1 ≤ res.1.regs regM ∧ res.1.regs regM ≤ B * B) ∧
    res.1.arrs = s2.arrs ∧ (∀ r < 110, r ≠ regFound → r ≠ regM → res.1.regs r = s2.regs r) ∧
    res.2.2.1 ≤ B * (35 * bitsB + 62) + 40 ∧ res.2.2.2 ≤ B + 1 := by
  set B := s2.regs regPSB; set bitsB := s2.regs regBitsB
  set h1 := (O.mulStep ω2 (s2.regs regT2_0) (s2.regs regX)).1
  set ω3 := (O.mulStep ω2 (s2.regs regT2_0) (s2.regs regX)).2
  set s3 := ((((s2.setReg regT2_3 (s2.regs regT2_0)).setReg regT2_0 h1).setReg regT2_4
    (B + 1)).setReg regFound 0).setReg regM 0
  let body : RAMStmt := ramSeq
    [ binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3 regT1_4,
      bsgsGiantChk regFound regM, bsgsGiantAdv ]
  let Inv (k : ℕ) (u : RAMState) (_ : O.Ω) : Prop :=
    (k < B → u.regs regT2_4 = (k + 1) * B + 1) ∧ (u.regs regFound = 0 ∨ u.regs regFound = 1) ∧
    (u.regs regFound = 1 → 1 ≤ u.regs regM ∧ u.regs regM ≤ B * B) ∧ u.arrs = s2.arrs ∧
    (∀ r < 110, r ≠ regFound → r ≠ regM → u.regs r = s2.regs r)
  have hs3B : s3.regs regPSB = B := by
    simp only [s3, B, RAMState.setReg_regs_ne _ hMB.symm, RAMState.setReg_regs_ne _ hFB.symm,
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_4),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_0),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_3)]
  have hL := forUpProg_detH_spec O (by decide : regT2_1 ≠ regT2_2) (.reg regPSB) body s3 ω3 Inv
    (35 * bitsB + 55) 1
    ⟨fun _ => by
       simp only [s3, RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_2),
         RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regT2_4 ≠ regM),
         RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regT2_4 ≠ regFound),
         RAMState.setReg_regs_same, zero_add, one_mul],
     Or.inl (by simp [s3, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1),
        RAMState.setReg_regs_ne _ (by unfold regT2_2; omega : regFound ≠ regT2_2),
        RAMState.setReg_regs_ne _ hFM]),
     fun h => by
       simp [s3, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by unfold regT2_2; omega : regFound ≠ regT2_2),
         RAMState.setReg_regs_ne _ hFM] at h,
     by simp [s3],
     fun r hr h1 h2 => by
       simp [s3, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by unfold regT2_2; omega : r ≠ regT2_2),
         RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1,
         RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : r ≠ regT2_4),
         RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0),
         RAMState.setReg_regs_ne _ (by unfold regT2_3; omega : r ≠ regT2_3)]⟩
    (fun k u ω hk hI hL ⟨huG, hu01, huSnd, huA, huR⟩ => by
      have hkB : k < B := by simpa [hs3B] using hk
      have huG' : u.regs regT2_4 = (k + 1) * B + 1 := huG hkB
      have huB : u.regs regPSB = B := huR regPSB (by decide) hFB.symm hMB.symm
      have huBi : u.regs regBitsB = bitsB := huR regBitsB (by decide) hFBi.symm hMBi.symm
      have hBSH := RAMStmt.execDetH_pure O (p := binSearchProg arrBSK regPSB regBitsB regT2_0
        regT1_0 regT1_1 regT1_2 regT1_3 regT1_4) (binSearchProg_isPure ..) u ω
      have hBS := binSearchProg_spec (arrK := arrBSK) (regLen := regPSB) (regBits := regBitsB)
        (regTarget := regT2_0) (regLo := regT1_0) (regHi := regT1_1) (regMid := regT1_2)
        (regI := regT1_3) (regILim := regT1_4) (by decide) u
        (by rw [huA, huB]; exact hsort) (by rw [huB, huBi]; exact hbits)
      set uBS := ((binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3
        regT1_4).execPure u).1
      set cBS := ((binSearchProg arrBSK regPSB regBitsB regT2_0 regT1_0 regT1_1 regT1_2 regT1_3
        regT1_4).execPure u).2
      have huBS_r : ∀ r, r < 110 ∨ r ≥ 125 → uBS.regs r = u.regs r := fun r hr =>
        hBS.2.2.2.2.2.1 r (ne_of_out_t1 hr (by decide) (by decide))
          (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
          (ne_of_out_t1 hr (by decide) (by decide)) (ne_of_out_t1 hr (by decide) (by decide))
      have huBS_a : uBS.arrs = s2.arrs := hBS.2.2.2.2.1.trans huA
      have hcBS : cBS ≤ 35 * bitsB + 20 := by simpa [cBS, huBi] using hBS.2.2.2.2.2.2
      have hChk : let r := (bsgsGiantChk regFound regM).execDetH O uBS ω
          r.2.1 = ω ∧ r.2.2.1 ≤ 20 ∧ r.2.2.2 = 0 ∧ (r.1.regs regFound = 0 ∨ r.1.regs regFound = 1) ∧
          (r.1.regs regFound = 1 → 1 ≤ r.1.regs regM ∧ r.1.regs regM ≤ B * B) ∧
          r.1.arrs = s2.arrs ∧ (∀ r', r' ≠ regFound → r' ≠ regM → r.1.regs r' = uBS.regs r') := by
        have hFe := huBS_r regFound (Or.inl hF)
        have hBe := (huBS_r regPSB (Or.inl (by decide))).trans huB
        have hGe := (huBS_r regT2_4 (Or.inr (by decide))).trans huG'; set lo := uBS.regs regT1_0
        by_cases hF0 : u.regs regFound = 0
        · by_cases hHit : lo < B ∧ s2.arrs arrBSK lo = uBS.regs regT2_0
          · have hce : (bsgsGiantChk regFound regM).execDetH O uBS ω =
                ((uBS.setReg regFound 1).setReg regM (((k + 1) * B + 1) - s2.arrs arrBSV lo),
                 ω, ((bsgsGiantChk regFound regM).execDetH O uBS ω).2.2.1, 0) ∧
                ((bsgsGiantChk regFound regM).execDetH O uBS ω).2.2.1 ≤ 20 := by
              simp only [bsgsGiantChk, ramSeq_cons_cons, ramSeq_singleton, execDetH_ite,
                execDetH_seq, execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
                RAMExpr.eval_load, RAMExpr.eval_sub, RAMExpr.eval_eq, RAMExpr.eval_lt,
                RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_sub,
                RAMExpr.cost_eq, RAMExpr.cost_lt, hFe, hF0, ↓reduceIte, ite_one_ne_zero, hBe,
                hHit.1, huBS_a, hHit.2,
                RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regT2_4 ≠ regFound), hGe,
                RAMState.setReg_arrs,
                RAMState.setReg_regs_ne _ (by unfold regT1_0; omega : regT1_0 ≠ regFound), lo]
              exact ⟨trivial, by omega⟩
            rw [hce.1]; dsimp only; obtain ⟨hv1, hvB⟩ := hval lo hHit.1
            have hB1 : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left B (by omega)
            have hB2 : (k + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
            exact ⟨rfl, hce.2, rfl, Or.inr (by simp [RAMState.setReg_regs_ne _ hFM]),
              fun _ => ⟨by simp; omega, by simp; omega⟩, by simp [huBS_a],
              fun r' h1 h2 => by simp [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1]⟩
          · have hce : (bsgsGiantChk regFound regM).execDetH O uBS ω =
                (uBS, ω, ((bsgsGiantChk regFound regM).execDetH O uBS ω).2.2.1, 0) ∧
                ((bsgsGiantChk regFound regM).execDetH O uBS ω).2.2.1 ≤ 20 := by
              by_cases hlt : lo < B
              · have hne : s2.arrs arrBSK lo ≠ uBS.regs regT2_0 := fun h => hHit ⟨hlt, h⟩
                simp only [bsgsGiantChk, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
                  RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.eval_lt,
                  RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq,
                  RAMExpr.cost_lt, hFe, hF0, ↓reduceIte, ite_one_ne_zero, hBe, hlt, huBS_a, hne,
                  ite_zero_ne_zero, lo]
                exact ⟨trivial, by omega⟩
              · simp only [bsgsGiantChk, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
                  RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.eval_lt,
                  RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq,
                  RAMExpr.cost_lt, hFe, hF0, ↓reduceIte, ite_one_ne_zero, hBe, hlt,
                  ite_zero_ne_zero, lo]
                exact ⟨trivial, by omega⟩
            rw [hce.1]; dsimp only
            exact ⟨rfl, hce.2, rfl, Or.inl (hFe.trans hF0), fun h => by omega, huBS_a,
              fun _ _ _ => rfl⟩
        · have hF1 : u.regs regFound = 1 := by omega
          have hce : (bsgsGiantChk regFound regM).execDetH O uBS ω = (uBS, ω, 4, 0) := by
            simp [bsgsGiantChk, execDetH_ite, execDetH_skip, hFe, hF1]
          rw [hce]; dsimp only
          exact ⟨rfl, by omega, rfl, Or.inr (hFe.trans hF1),
            fun _ => by rw [huBS_r regM (Or.inl hM)]; exact huSnd hF1, huBS_a, fun _ _ _ => rfl⟩
      rcases hrC : (bsgsGiantChk regFound regM).execDetH O uBS ω with ⟨uC, ωC, cC, qC⟩
      rw [hrC] at hChk; dsimp only at hChk
      obtain ⟨hωC, hcC, hqC, hC01, hCSnd, hCA, hCR⟩ := hChk
      rw [hωC] at hrC
      have huC1 : uC.regs regT2_1 = k :=
        (hCR regT2_1 (by unfold regT2_1; omega) (by unfold regT2_1; omega)).trans
          ((huBS_r regT2_1 (Or.inr (by decide))).trans hI)
      have huC2 : uC.regs regT2_2 = RAMExpr.eval s3 (.reg regPSB) :=
        (hCR regT2_2 (by unfold regT2_2; omega) (by unfold regT2_2; omega)).trans
          ((huBS_r regT2_2 (Or.inr (by decide))).trans hL)
      have huCB : uC.regs regPSB = B :=
        (hCR regPSB hFB.symm hMB.symm).trans ((huBS_r regPSB (Or.inl (by decide))).trans huB)
      have huCG : uC.regs regT2_4 = (k + 1) * B + 1 :=
        (hCR regT2_4 (by unfold regT2_4; omega) (by unfold regT2_4; omega)).trans
          ((huBS_r regT2_4 (Or.inr (by decide))).trans huG')
      have hbody : body.execDetH O u ω =
          let rA := bsgsGiantAdv.execDetH O uC ω
          (rA.1, rA.2.1, cBS + (cC + rA.2.2.1), qC + rA.2.2.2) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hBSH, hrC, uBS, cBS,
          zero_add]
      rw [hbody]; dsimp only
      by_cases hlt : k + 1 < B
      · set hN := (O.mulStep ω (uC.regs regT2_0) (uC.regs regT2_3)).1
        set ωN := (O.mulStep ω (uC.regs regT2_0) (uC.regs regT2_3)).2
        have hA : bsgsGiantAdv.execDetH O uC ω =
            ((uC.setReg regT2_0 hN).setReg regT2_4 ((k + 1) * B + 1 + B), ωN, 12, 1) := by
          simp only [bsgsGiantAdv, ramSeq_cons_cons, ramSeq_singleton, execDetH_ite,
            execDetH_seq, execDetH_oracleMul, execDetH_assign, RAMExpr.eval_const,
            RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_lt, RAMExpr.cost_const,
            RAMExpr.cost_reg, RAMExpr.cost_add, RAMExpr.cost_lt, huC1, huCB, hlt, ↓reduceIte,
            ite_one_ne_zero, RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_0),
            RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_0), huCG, hN, ωN, add_zero]
        rw [hA]; dsimp only
        refine ⟨by rw [← huC1]; simp [regT2_1, regT2_4, regT2_0],
          by rw [← huC2]; simp [regT2_2, regT2_4, regT2_0],
          ⟨fun _ => by simp [regT2_4, regT2_1]; ring,
           by simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1),
                RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regFound ≠ regT2_4),
                RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regFound ≠ regT2_0)]
              exact hC01,
           fun h => by
             simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1),
               RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regFound ≠ regT2_4),
               RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regFound ≠ regT2_0)] at h
             simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regM ≠ regT2_1),
               RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : regM ≠ regT2_4),
               RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regM ≠ regT2_0)]
             exact hCSnd h,
           by simp [hCA],
           fun r hr h1 h2 => by
             simp only [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
               RAMState.setReg_regs_ne _ (by unfold regT2_4; omega : r ≠ regT2_4),
               RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0)]
             exact (hCR r h1 h2).trans ((huBS_r r (Or.inl hr)).trans (huR r hr h1 h2))⟩,
          by omega, by omega⟩
      · have hA : bsgsGiantAdv.execDetH O uC ω = (uC, ω, 6, 0) := by
          simp only [bsgsGiantAdv, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
            RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_lt, RAMExpr.cost_const,
            RAMExpr.cost_reg, RAMExpr.cost_add, RAMExpr.cost_lt, huC1, huCB, hlt, ↓reduceIte,
            ite_zero_ne_zero]
        rw [hA]; dsimp only
        refine ⟨by simp [huC1], by simp [huC2],
          ⟨fun h => absurd h hlt,
           by rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1)]
              exact hC01,
           fun h => by
             rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regFound ≠ regT2_1)] at h
             rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : regM ≠ regT2_1)]
             exact hCSnd h,
           by simp [hCA],
           fun r hr h1 h2 => by
             rw [RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1)]
             exact (hCR r h1 h2).trans ((huBS_r r (Or.inl hr)).trans (huR r hr h1 h2))⟩,
          by omega, by omega⟩)
  have hev : RAMExpr.eval s3 (.reg regPSB) = B := hs3B
  rw [hev] at hL
  have hfull : (bsgsGiantProg regX regFound regM).execDetH O s2 ω2 =
      let r := (forUpProg regT2_1 regT2_2 (.reg regPSB) body).execDetH O s3 ω3
      (r.1, r.2.1, 13 + r.2.2.1, 1 + r.2.2.2) := by
    have hs2B : s2.regs regPSB = B := rfl
    simp only [bsgsGiantProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_assign,
      execDetH_oracleMul, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add,
      RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_3),
      RAMState.setReg_regs_ne _ (by unfold regT2_3; omega : regX ≠ regT2_3),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_0),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_3), hs2B, h1, ω3, s3, body, zero_add]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by
      change 2 + (3 + (4 + (2 + (2 +
        ((forUpProg regT2_1 regT2_2 (.reg regPSB) body).execDetH O s3 ω3).2.2.1)))) =
        13 + ((forUpProg regT2_1 regT2_2 (.reg regPSB) body).execDetH O s3 ω3).2.2.1
      omega) rfl))
  rw [hfull]; dsimp only
  have hc : ((forUpProg regT2_1 regT2_2 (.reg regPSB) body).execDetH O s3 ω3).2.2.1 ≤
      1 + 6 + B * (35 * bitsB + 55 + 7) := by simpa using hL.2.2.2.1
  have hmul : B * (35 * bitsB + 55 + 7) = B * (35 * bitsB + 62) := by ring
  have hq : ((forUpProg regT2_1 regT2_2 (.reg regPSB) body).execDetH O s3 ω3).2.2.2 ≤ B := by
    simpa using hL.2.2.2.2
  exact ⟨hL.2.2.1.2.1, hL.2.2.1.2.2.1, hL.2.2.1.2.2.2.1, hL.2.2.1.2.2.2.2,
    by dsimp only [B, bitsB] at hc hmul ⊢; omega, by dsimp only [B] at hq ⊢; omega⟩

/-- Magma-independent query, step, frame, and range bounds for `bsgsOrderMultProg`. -/
theorem bsgsOrderMultProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {regX regFound regM : ℕ} (hX : regX < 110) (hF : regFound < 110) (hM : regM < 110)
    (hFM : regFound ≠ regM) (hFB : regFound ≠ regPSB) (hMB : regM ≠ regPSB)
    (hFBi : regFound ≠ regBitsB) (hMBi : regM ≠ regBitsB)
    (s₀ : RAMState) (ω₀ : O.Ω)
    (hB : 1 ≤ s₀.regs regPSB) (hbits : s₀.regs regPSB < 2 ^ s₀.regs regBitsB) :
    let res := (bsgsOrderMultProg regX regFound regM).execDetH O s₀ ω₀
    let B := s₀.regs regPSB; let bitsB := s₀.regs regBitsB
    (res.1.regs regFound = 0 ∨ res.1.regs regFound = 1) ∧
    (res.1.regs regFound = 1 → 1 ≤ res.1.regs regM ∧ res.1.regs regM ≤ B * B) ∧
    (∀ a, a ≠ arrBSK → a ≠ arrBSV → a ≠ arrSortTK → a ≠ arrSortTV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, r ≠ regFound → r ≠ regM → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ bitsB * (160 * B + 100) + 120 * B + 100 ∧
    res.2.2.2 ≤ 2 * B := by
  set B := s₀.regs regPSB; set bitsB := s₀.regs regBitsB
  have hBaby := bsgsBabyProg_bounds O (regX := regX) s₀ ω₀ hB
  rcases hr1 : (bsgsBabyProg regX).execDetH O s₀ ω₀ with ⟨s1, ω1, c1, q1⟩
  rw [hr1] at hBaby; dsimp only at hBaby
  obtain ⟨h1V, h1Arr, h1Reg, hc1, hq1⟩ := hBaby
  have hs1B : s1.regs regPSB = B := h1Reg regPSB (by decide)
  have hs1Bi : s1.regs regBitsB = bitsB := h1Reg regBitsB (by decide)
  have hSortP := mergeSortProg_spec
    (by decide : List.Nodup [arrBSK, arrBSV, arrSortTK, arrSortTV])
    (by decide : List.Nodup [regPSB, regBitsB, regT1_0, regT1_1, regT1_2, regT1_3, regT1_4,
      regT1_5, regT1_6, regT1_7, regT1_8, regT1_9, regT1_10])
    s1 (by rw [hs1B, hs1Bi]; exact le_of_lt hbits)
  have hSortH : bsgsSortProg.execDetH O s1 ω1 =
      ((bsgsSortProg.execPure s1).1, ω1, (bsgsSortProg.execPure s1).2, 0) :=
    RAMStmt.execDetH_pure O (mergeSortProg_isPure ..) s1 ω1
  set s2 := (bsgsSortProg.execPure s1).1; set c2 := (bsgsSortProg.execPure s1).2
  have hs2Reg : ∀ r < 110, s2.regs r = s1.regs r := fun r hr =>
    hSortP.2.2.2.1 r (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
  have hs2B : s2.regs regPSB = B := (hs2Reg regPSB (by decide)).trans hs1B
  have hs2Bi : s2.regs regBitsB = bitsB := (hs2Reg regBitsB (by decide)).trans hs1Bi
  have hs2Pair : PairSetEq (s2.arrs arrBSK) (s2.arrs arrBSV) (s1.arrs arrBSK) (s1.arrs arrBSV) B
      := by simpa [s2, bsgsSortProg, hs1B] using hSortP.2.1
  have hGiant := bsgsGiantProg_bounds O hX hF hM hFM hFB hMB hFBi hMBi s2 ω1
    (by rw [hs2B, hs2Bi]; exact hbits)
    (by rw [hs2B]; simpa [s2, bsgsSortProg, hs1B] using hSortP.1)
    (fun i hi => by
      rw [hs2B] at hi ⊢
      obtain ⟨r, hr, _, hvr⟩ := (hs2Pair (s2.arrs arrBSK i) (s2.arrs arrBSV i)).mp ⟨i, hi, rfl, rfl⟩
      rw [← hvr, h1V r hr]; omega)
  rcases hr3 : (bsgsGiantProg regX regFound regM).execDetH O s2 ω1 with ⟨s3, ω3, c3, q3⟩
  rw [hr3] at hGiant; dsimp only at hGiant; rw [hs2B, hs2Bi] at hGiant
  obtain ⟨hF01, hFSnd, hArr3, hReg3, hc3, hq3⟩ := hGiant
  have hc2 : c2 ≤ bitsB * (120 * B + 80) + 20 := by
    simpa [c2, bsgsSortProg, hs1B, hs1Bi] using hSortP.2.2.2.2
  have hAll : (bsgsOrderMultProg regX regFound regM).execDetH O s₀ ω₀ =
      (s3, ω3, c1 + (c2 + c3), q1 + q3) := by
    simp only [bsgsOrderMultProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hr1, hSortH,
      hr3, s2, c2, zero_add]
  rw [hAll]; dsimp only
  refine ⟨hF01, hFSnd,
    fun a h1 h2 h3 h4 => (congrFun hArr3 a).trans ((hSortP.2.2.1 a h1 h2 h3 h4).trans
      (h1Arr a h1 h2)),
    fun r hr hrf hrm => (hReg3 r hr hrf hrm).trans ((hs2Reg r hr).trans (h1Reg r hr)),
    ?_, by dsimp only [B] at hB hq1 hq3 ⊢; omega⟩
  have hmul1 : B * (35 * bitsB + 62) = 35 * (B * bitsB) + 62 * B := by ring
  have hmul2 : bitsB * (120 * B + 80) = 120 * (B * bitsB) + 80 * bitsB := by ring
  have hmul3 : bitsB * (160 * B + 100) = 160 * (B * bitsB) + 100 * bitsB := by ring
  dsimp only [B, bitsB] at hc1 hc2 hc3 hmul1 hmul2 hmul3 ⊢; omega

/-- Magma-independent query, step, and frame bounds for `bsgsIdProg`. -/
theorem bsgsIdProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {regX : ℕ} (hX : regX < 110) (hXId : regX ≠ regId) (hXBi2 : regX ≠ regBitsB2)
    (s₀ : RAMState) (ω₀ : O.Ω)
    (hB : 1 ≤ s₀.regs regPSB) (hbits : s₀.regs regPSB < 2 ^ s₀.regs regBitsB) :
    let res := (bsgsIdProg regX).execDetH O s₀ ω₀
    let B := s₀.regs regPSB; let bitsB := s₀.regs regBitsB; let bitsB2 := s₀.regs regBitsB2
    (res.1.regs regGotId = 0 ∨ res.1.regs regGotId = 1) ∧
    (∀ a, a ≠ arrBSK → a ≠ arrBSV → a ≠ arrSortTK → a ≠ arrSortTV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, r ≠ regId → r ≠ regGotId → r ≠ regBsgsM → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ bitsB * (160 * B + 100) + 120 * B + 40 * bitsB2 + 160 ∧
    res.2.2.2 ≤ 2 * B + 2 * bitsB2 := by
  set B := s₀.regs regPSB; set bitsB := s₀.regs regBitsB; set bitsB2 := s₀.regs regBitsB2
  have hOM := bsgsOrderMultProg_bounds O hX (by decide : regGotId < 110)
    (by decide : regBsgsM < 110) (by decide) (by decide) (by decide) (by decide) (by decide)
    s₀ ω₀ hB hbits
  rcases hr1 : (bsgsOrderMultProg regX regGotId regBsgsM).execDetH O s₀ ω₀ with ⟨s1, ω1, c1, q1⟩
  rw [hr1] at hOM; dsimp only at hOM
  obtain ⟨hF01, _, hArr1, hReg1, hc1, hq1⟩ := hOM
  simp only [bsgsIdProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hr1]
  by_cases hG1 : s1.regs regGotId = 1
  · set s2 := (s1.setReg regT2_0 (s1.regs regBsgsM - 1)).setReg regT2_1 (s1.regs regX)
    have hnodup : List.Nodup
        [regT2_1, regX, regT2_0, regBitsB2, regId, regT1_0, regT1_1, regT1_2, regT1_3] := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq]
      refine ⟨⟨by unfold regT2_1; omega, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide⟩,
        ⟨by unfold regT2_0; omega, hXBi2, hXId, by unfold regT1_0; omega, by unfold regT1_1; omega,
          by unfold regT1_2; omega, by unfold regT1_3; omega⟩, by decide⟩
    have hPow := ramPowProg_bounds O hnodup s2 ω1
    rcases hrP : (ramPowProg regT2_1 regX regT2_0 regBitsB2 regId regT1_0 regT1_1 regT1_2
        regT1_3).execDetH O s2 ω1 with ⟨sP, ωP, cP, qP⟩
    rw [hrP] at hPow; dsimp only at hPow
    obtain ⟨hPArr, hPReg, hPc, hPq⟩ := hPow
    have hs2Bi2 : s2.regs regBitsB2 = bitsB2 := by
      rw [show bitsB2 = s₀.regs regBitsB2 from rfl, ← hReg1 regBitsB2 (by decide) (by decide)
        (by decide)]
      simp [s2, regBitsB2, regT2_0, regT2_1]
    rw [hs2Bi2] at hPc hPq
    have hite : (bsgsIdTail regX).execDetH O s1 ω1 = (sP, ωP, 7 + cP, qP) := by
      simp only [bsgsIdTail, execDetH_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_sub, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_sub, hG1, ne_eq,
        one_ne_zero, not_false_eq_true, ↓reduceIte, ramSeq_cons_cons, ramSeq_singleton,
        execDetH_seq, execDetH_assign,
        RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : regX ≠ regT2_0), s2, hrP, zero_add]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
    rw [hite]; dsimp only
    refine ⟨Or.inr (by
        rw [hPReg regGotId (by decide) (by decide) (by decide) (by decide) (by decide), ← hG1]
        simp [s2, regGotId, regT2_0, regT2_1]),
      fun a h1 h2 h3 h4 => by
        rw [congrFun hPArr a]; simp only [s2, RAMState.setReg_arrs]; exact hArr1 a h1 h2 h3 h4,
      fun r hr hrId hrG hrM => by
        rw [hPReg r hrId (by unfold regT1_0; omega) (by unfold regT1_1; omega)
          (by unfold regT1_2; omega) (by unfold regT1_3; omega)]
        simp only [s2, RAMState.setReg_regs_ne _ (by unfold regT2_1; omega : r ≠ regT2_1),
          RAMState.setReg_regs_ne _ (by unfold regT2_0; omega : r ≠ regT2_0)]
        exact hReg1 r hr hrG hrM,
      by dsimp only [B, bitsB, bitsB2] at *; omega,
      by dsimp only [B, bitsB, bitsB2] at *; omega⟩
  · have hG0 : s1.regs regGotId = 0 := by omega
    have hite : (bsgsIdTail regX).execDetH O s1 ω1 = (s1, ω1, 2, 0) := by
      simp only [bsgsIdTail, execDetH_ite, execDetH_skip, RAMExpr.eval_reg, RAMExpr.cost_reg,
        hG0, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [hite]; dsimp only
    exact ⟨Or.inl hG0, hArr1, fun r hr _ hrG hrM => hReg1 r hr hrG hrM,
      by dsimp only [B, bitsB, bitsB2] at *; omega, by dsimp only [B, bitsB, bitsB2] at *; omega⟩

end Papers.arxiv_2606_23162

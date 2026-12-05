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

public import Papers.arxiv_2606_23162.GeneratorsFS
public import Papers.arxiv_2606_23162.GeneratorsPSRadix
public import Papers.arxiv_2606_23162.MonomialGroupConBasis
public import Papers.arxiv_2606_23162.RAMSupport
public import Papers.arxiv_2606_23162.SubclassDeciders
public import Papers.arxiv_2606_23162.TesterCommon
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Final Decision Stage and Algorithm 1 Deterministic Prefix (`TestersOneSidedPrefix`)

Implements the shared final pure decision stage (`finalOutProg`) used by both Algorithm 1 and
Algorithm 2, together with the deterministic `Õ(n)` FS-RAM prefix (`buildCheckPsiTableProg` and
`oneSidedPrefixProg`) of Algorithm 1 (`main.tex:269-283`):

1. `finalOutProg`: invokes `conBasisProg` + `dec` only when `regTestAcc ≠ 0` (so `OSValid n` holds
   on every execution path entering `conBasisProg`).
2. `buildCheckPsiTableProg` and `oneSidedPrefixProg`: runs `generatorsFSProg n`, verifies
   `OS1`–`OS2` (`checkOSProg n`), computes the identity handle (`findIdProg n`), tabulates
   `Ψ : Γ(K, L) → Fin n` (`buildRadixTableProg`), and checks bijectivity via `arrSeen`.

## Main definitions

* `finalOutProg`, `conBasisStepBound`.
* `buildCheckPsiTableProg`, `oneSidedPrefixProg`, `oneSidedPrefixStepBound`,
  `oneSidedPrefixQueryBound`.

## Main results

* `finalOutProg_isPure`, `finalOutProg_spec_none`, `finalOutProg_spec_some`.
* `oneSidedPrefixProg_isDetFS`, `oneSidedPrefixProg_support_bounds`,
  `oneSidedPrefixProg_group_complete`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Shared Pure Final Decision Stage (`finalOutProg`) -/

/-- Final output stage shared by Algorithms 1 and 2: if `runSub = none`, copies `regTestAcc` into
`regOut`; if `runSub = some dec`, runs `conBasisProg` followed by `dec` when `regTestAcc ≠ 0` and
writes `0` to `regOut` otherwise. -/
def finalOutProg (runSub : Option RAMStmt) : RAMStmt :=
  match runSub with
  | none => .assign regOut (.reg regTestAcc)
  | some dec => .ite (.reg regTestAcc) (ramSeq [conBasisProg, dec]) (.assign regOut (.const 0))

/-- `finalOutProg` is pure whenever any provided subclass decider `dec` is pure. -/
theorem finalOutProg_isPure (runSub : Option RAMStmt)
    (hp : ∀ dec, runSub = some dec → dec.IsPure) : (finalOutProg runSub).IsPure := by
  cases runSub with
  | none => trivial
  | some dec => exact ⟨⟨conBasisProg_isPure, hp dec rfl⟩, trivial⟩

/-- Specification of `finalOutProg none`: copies `regTestAcc` to `regOut` in `2` pure steps. -/
theorem finalOutProg_spec_none (s : RAMState) :
    ((finalOutProg none).execPure s).1.regs regOut = s.regs regTestAcc ∧
    ((finalOutProg none).execPure s).2 = 2 := by
  simp [finalOutProg]

/-- Step bound for `conBasisProg` on any `OSValid n` state (`O((log n)^7)` steps). -/
@[expose]
def conBasisStepBound (n : ℕ) : ℕ :=
  3000 * (Nat.log 2 n + 1) ^ 4 * (Nat.log 2 n + 3) ^ 3 + 10

/-- Closed-form formula for `conBasisStepBound`. -/
theorem conBasisStepBound_eq (n : ℕ) :
    conBasisStepBound n = 3000 * (Nat.log 2 n + 1) ^ 4 * (Nat.log 2 n + 3) ^ 3 + 10 := rfl

/-- Specification of `finalOutProg (some dec)` for any certified subclass decider `dec` on any state
satisfying `s.regs regTestAcc ≠ 0 → OSValid n s`. -/
theorem finalOutProg_spec_some {𝒞 : AbelianClass} (h𝒞 : IsIsoClosed 𝒞)
    {dec : RAMStmt} {T : ℕ → ℕ} (hdec : IsRAMSubclassDecider 𝒞 dec T)
    (n : ℕ) (s : RAMState) (hOS : s.regs regTestAcc ≠ 0 → OSValid n s) :
    let res := (finalOutProg (some dec)).execPure s
    res.2 ≤ conBasisStepBound n + T n ∧
    (s.regs regTestAcc = 0 → res.1.regs regOut = 0) ∧
    (∀ hacc : s.regs regTestAcc ≠ 0,
      let hV := hOS hacc
      let t := s.regs regT
      let K : Fin t → ℕ := fun i => s.arrs arrK i.val
      let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
      let hK : ∀ i, 0 < K i := fun i =>
        Nat.lt_of_lt_of_le (by decide : 0 < 2) (hV.2.1 i.val i.isLt)
      (res.1.regs regOut ≠ 0 ↔ InClassGroup 𝒞 (MonomialGroup K L hK))) := by
  by_cases hacc : s.regs regTestAcc ≠ 0
  · have hV := hOS hacc
    set t := s.regs regT
    let K : Fin t → ℕ := fun i => s.arrs arrK i.val
    let L : Fin t → Fin t → ℕ := fun i j => s.arrs arrL (i.val * t + j.val)
    have hK2 : ∀ i : Fin t, 2 ≤ K i := fun i => hV.2.1 i.val i.isLt
    let hK : ∀ i : Fin t, 0 < K i := fun i => Nat.lt_of_lt_of_le (by decide : 0 < 2) (hK2 i)
    have hKL : RAMHasKL K L s := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
    have hprod : ∏ i : Fin t, K i = n := hV.toData.2.2.1
    have hCB := conBasisProg_spec K L hK2 s hKL
    dsimp only at hCB
    rw [hprod] at hCB
    set s1 := (conBasisProg.execPure s).1
    have hm2 := snfFactors_ge_two K L hK
    have hdvd := snfFactors_dvd K L hK
    have hD := hdec.spec _ (snfFactors K L hK) hm2 hdvd s1 hCB.1.1
    have hEq := snfMulEquiv K L hK
    let _ : ∀ i, NeZero (snfFactors K L hK i) := fun i => ⟨by have := hm2 i; omega⟩
    have hmProd : ∏ i, snfFactors K L hK i = n := by
      have hc := Fintype.card_congr hEq.toEquiv
      rw [card_monomialGroup, hprod, Fintype.card_pi] at hc
      have hcz : ∀ i, Fintype.card (Multiplicative (ZMod (snfFactors K L hK i))) =
          snfFactors K L hK i := fun i => by
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      simp_rw [hcz] at hc
      exact hc.symm
    rw [hmProd] at hD
    have hstep : (finalOutProg (some dec)).execPure s =
        ((dec.execPure s1).1, 1 + ((conBasisProg.execPure s).2 + (dec.execPure s1).2)) := by
      simp only [finalOutProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
        RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.cost_const, RAMExpr.cost_reg, s1]
      split_ifs with h
      · rfl
      · exact absurd hacc h
    rw [hstep]; dsimp only
    have htPow : (t + 1) ^ 4 ≤ (Nat.log 2 n + 1) ^ 4 :=
      Nat.pow_le_pow_left (by have := hV.1; omega) 4
    have hcbLe : 3000 * (t + 1) ^ 4 * (Nat.log 2 n + 3) ^ 3 ≤
        3000 * (Nat.log 2 n + 1) ^ 4 * (Nat.log 2 n + 3) ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htPow)
    refine ⟨by unfold conBasisStepBound; omega, fun h0 => absurd h0 hacc, fun _ => ?_⟩
    rw [hD.1]
    exact (inClassGroup_congr h𝒞 hEq).symm
  · have hstep : (finalOutProg (some dec)).execPure s = (s.setReg regOut 0, 3) := by
      simp only [finalOutProg, RAMStmt.execPure_assign, RAMStmt.execPure_ite, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.cost_const, RAMExpr.cost_reg, hacc, ↓reduceIte]
    rw [hstep]; dsimp only
    refine ⟨by unfold conBasisStepBound; omega, fun _ => by simp, fun h => absurd h hacc⟩

/-! ### Table Builder & Bijectivity Verifier (`buildCheckPsiTableProg`, `oneSidedPrefixProg`) -/

private def copyRadixArraysProg : RAMStmt :=
  forUpProg regOSI regOSILim (.reg regT)
    (ramSeq
      [ .store arrRad (.reg regOSI) (.load arrK (.reg regOSI)),
        .store arrRadGen (.reg regOSI) (.load arrGen (.reg regOSI)) ])

private theorem copyRadixArraysProg_isPure : copyRadixArraysProg.IsPure :=
  forUpProg_isPure ⟨trivial, trivial⟩

private theorem copyRadixArraysProg_spec (s₀ : RAMState) :
    let res := copyRadixArraysProg.execPure s₀
    let t := s₀.regs regT
    (∀ j < t, res.1.arrs arrRad j = s₀.arrs arrK j ∧
      res.1.arrs arrRadGen j = s₀.arrs arrGen j) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regOSI → r ≠ regOSILim → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 20 * t + 10 := by
  set t := s₀.regs regT
  let body : RAMStmt := ramSeq
    [ .store arrRad (.reg regOSI) (.load arrK (.reg regOSI)),
      .store arrRadGen (.reg regOSI) (.load arrGen (.reg regOSI)) ]
  let Inv (m : ℕ) (u : RAMState) : Prop :=
    (∀ j < m, u.arrs arrRad j = s₀.arrs arrK j ∧ u.arrs arrRadGen j = s₀.arrs arrGen j) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen → u.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regOSI → r ≠ regOSILim → u.regs r = s₀.regs r)
  have hL := forUpProg_spec (by decide : regOSI ≠ regOSILim) (.reg regT) body s₀ Inv 8
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => by simp,
     fun r h1 h2 => by simp [RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2]⟩
    (fun i u _ hI hL ⟨hCp, hArr, hReg⟩ => by
      have hstep : body.execPure u =
          ((u.setArr arrRad i (s₀.arrs arrK i)).setArr arrRadGen i (s₀.arrs arrGen i), 8) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_store,
          RAMStmt.execPure_seq, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.cost_reg,
          RAMExpr.cost_load, hI, RAMState.setArr_regs,
          RAMState.setArr_arrs_ne_arr _ (by decide : arrGen ≠ arrRad),
          hArr arrK (by decide) (by decide), hArr arrGen (by decide) (by decide)]
      rw [hstep]; dsimp only
      refine ⟨by simp [hI], by simp [hL],
        ⟨fun j hj => by
           simp only [RAMState.setReg_arrs]
           by_cases hje : j = i
           · subst hje
             simp [RAMState.setArr_arrs_same]
           · rw [RAMState.setArr_arrs_ne_arr _ (by decide : arrRad ≠ arrRadGen),
               RAMState.setArr_arrs_ne_idx _ _ hje, RAMState.setArr_arrs_ne_idx _ _ hje,
               RAMState.setArr_arrs_ne_arr _ (by decide : arrRadGen ≠ arrRad)]
             exact hCp j (by omega),
         fun a ha1 ha2 => by
           ext k; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
             RAMState.setArr_arrs_ne_arr _ ha1]
           exact congrFun (hArr a ha1 ha2) k,
         fun r h1 h2 => by
           simp only [RAMState.setReg_regs_ne _ h1, RAMState.setArr_regs]
           exact hReg r h1 h2⟩,
        le_rfl⟩)
  have hev : RAMExpr.eval s₀ (.reg regT) = t := rfl
  rw [hev] at hL
  have hc := hL.2.2.2; simp only [RAMExpr.cost_reg] at hc
  change (∀ j < t, ((forUpProg regOSI regOSILim (.reg regT) body).execPure s₀).1.arrs arrRad j = _ ∧
      ((forUpProg regOSI regOSILim (.reg regT) body).execPure s₀).1.arrs arrRadGen j = _) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen →
      ((forUpProg regOSI regOSILim (.reg regT) body).execPure s₀).1.arrs a = _) ∧
    (∀ r, r ≠ regOSI → r ≠ regOSILim →
      ((forUpProg regOSI regOSILim (.reg regT) body).execPure s₀).1.regs r = _) ∧
    ((forUpProg regOSI regOSILim (.reg regT) body).execPure s₀).2 ≤ 20 * t + 10
  exact ⟨hL.2.2.1.1, hL.2.2.1.2.1, hL.2.2.1.2.2, by omega⟩

private def checkBijBody (n : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regOSKi (.load arrPsi (.reg regOSI)),
      .ite (.lt (.reg regOSKi) (.const n))
        (.ite (.eq (.load arrSeen (.reg regOSKi)) (.const 0))
          (.store arrSeen (.reg regOSKi) (.const 1))
          (.assign regTestAcc (.const 0)))
        (.assign regTestAcc (.const 0)) ]

private def checkPsiBijProg (n : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regTestAcc (.const 1),
      forUpProg regOSI regOSILim (.const n) (.store arrSeen (.reg regOSI) (.const 0)),
      forUpProg regOSI regOSILim (.const n) (checkBijBody n) ]

private theorem checkPsiBijProg_isPure (n : ℕ) : (checkPsiBijProg n).IsPure :=
  ⟨trivial, forUpProg_isPure trivial, forUpProg_isPure ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩

private theorem checkPsiBijProg_spec (n : ℕ) (s₀ : RAMState) :
    let res := (checkPsiBijProg n).execPure s₀
    (res.1.regs regTestAcc = 0 ∨ res.1.regs regTestAcc = 1) ∧
    (res.1.regs regTestAcc = 1 ↔
      (∀ c < n, s₀.arrs arrPsi c < n) ∧
      (∀ c₁ < n, ∀ c₂ < n, s₀.arrs arrPsi c₁ = s₀.arrs arrPsi c₂ → c₁ = c₂)) ∧
    (∀ a, a ≠ arrSeen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regTestAcc → r ≠ regOSI → r ≠ regOSILim → r ≠ regOSKi → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 35 * n + 30 := by
  set s1 := s₀.setReg regTestAcc 1
  let zInv (m : ℕ) (u : RAMState) : Prop :=
    (∀ v < m, u.arrs arrSeen v = 0) ∧
    (∀ a, a ≠ arrSeen → u.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regOSI → r ≠ regOSILim → u.regs r = s1.regs r)
  have hZ := forUpProg_spec (by decide : regOSI ≠ regOSILim) (.const n)
    (.store arrSeen (.reg regOSI) (.const 0)) s1 zInv 4
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => by simp [s1],
     fun r h1 h2 => by simp [RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2]⟩
    (fun i u _ hI hL ⟨h0, hA, hR⟩ => by
      simp only [RAMStmt.execPure_store, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.cost_const, RAMExpr.cost_reg, hI]
      refine ⟨by simp [hI], by simp [hL],
        ⟨fun v hv => by
           simp only [RAMState.setReg_arrs]
           by_cases hve : v = i
           · subst hve; simp
           · rw [RAMState.setArr_arrs_ne_idx _ _ hve]; exact h0 v (by omega),
         fun a ha => by
           ext k; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]
           exact congrFun (hA a ha) k,
         fun r h1 h2 => by
           simp only [RAMState.setReg_regs_ne _ h1, RAMState.setArr_regs]; exact hR r h1 h2⟩,
        by omega⟩)
  set s2 := (forUpProg regOSI regOSILim (.const n)
    (.store arrSeen (.reg regOSI) (.const 0))).execPure s1
  have hzInv : zInv n s2.1 := by simpa using hZ.2.2.1
  have hzC : s2.2 ≤ 1 + 6 + n * (4 + 7) := by simpa using hZ.2.2.2
  let GoodPref (m : ℕ) : Prop :=
    (∀ c < m, s₀.arrs arrPsi c < n) ∧
    (∀ c₁ < m, ∀ c₂ < m, s₀.arrs arrPsi c₁ = s₀.arrs arrPsi c₂ → c₁ = c₂)
  let cInv (m : ℕ) (u : RAMState) : Prop :=
    (u.regs regTestAcc = 0 ∨ u.regs regTestAcc = 1) ∧
    (u.regs regTestAcc = 1 ↔ GoodPref m) ∧
    (∀ v < n, u.arrs arrSeen v = 0 ↔ ∀ c < m, s₀.arrs arrPsi c ≠ v) ∧
    (∀ a, a ≠ arrSeen → u.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regTestAcc → r ≠ regOSI → r ≠ regOSILim → r ≠ regOSKi → u.regs r = s₀.regs r)
  have hC := forUpProg_spec (by decide : regOSI ≠ regOSILim) (.const n) (checkBijBody n) s2.1 cInv
    15
    ⟨Or.inr (by
        rw [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regOSI),
          RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regOSILim),
          hzInv.2.2 regTestAcc (by decide) (by decide)]
        simp [s1]),
     ⟨fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      fun _ => by
        rw [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regOSI),
          RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regOSILim),
          hzInv.2.2 regTestAcc (by decide) (by decide)]
        simp [s1]⟩,
     fun v hv => by simp [hzInv.1 v hv],
     fun a ha => by simpa using hzInv.2.1 a ha,
     fun r h1 h2 h3 _ => by
       rw [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h3, hzInv.2.2 r h2 h3]
       simp [s1, RAMState.setReg_regs_ne _ h1]⟩
    (fun i u _ hI hL ⟨h01, hIff, hSeen, hA, hR⟩ => by
      set v := s₀.arrs arrPsi i
      have hload : u.arrs arrPsi i = v := congrFun (hA arrPsi (by decide)) i
      set u1 := u.setReg regOSKi v
      have hu1Seen : u1.arrs arrSeen v = u.arrs arrSeen v := by simp [u1]
      by_cases hv : v < n
      · by_cases hs0 : u.arrs arrSeen v = 0
        · have hstep : (checkBijBody n).execPure u = (u1.setArr arrSeen v 1, 13) := by
            simp only [checkBijBody, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
              RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq,
              RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
              RAMExpr.cost_eq, RAMExpr.cost_lt, hI, hload, hv, ↓reduceIte, ne_eq, one_ne_zero,
              not_false_eq_true, RAMState.setReg_arrs, RAMState.setReg_regs_same, hs0, u1]
          rw [hstep]; dsimp only
          have hfresh : ∀ c < i, s₀.arrs arrPsi c ≠ v := (hSeen v hv).mp hs0
          refine ⟨by simp [u1, hI], by simp [u1, hL],
            ⟨by simpa [u1] using h01,
             by
               simp only [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regOSI),
                 RAMState.setArr_regs, u1,
                 RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regOSKi), hIff]
               constructor
               · rintro ⟨hlt, hinj⟩
                 refine ⟨fun c hc => ?_, fun c₁ h1 c₂ h2 heq => ?_⟩
                 · by_cases hce : c = i
                   · subst hce; exact hv
                   · exact hlt c (by omega)
                 · by_cases h1e : c₁ = i <;> by_cases h2e : c₂ = i
                   · omega
                   · subst h1e; exact absurd heq.symm (hfresh c₂ (by omega))
                   · subst h2e; exact absurd heq (hfresh c₁ (by omega))
                   · exact hinj c₁ (by omega) c₂ (by omega) heq
               · rintro ⟨hlt, hinj⟩
                 exact ⟨fun c hc => hlt c (by omega),
                   fun c₁ h1 c₂ h2 heq => hinj c₁ (by omega) c₂ (by omega) heq⟩,
             fun w hw => by
               simp only [RAMState.setReg_arrs]
               by_cases hwe : w = v
               · subst hwe; rw [RAMState.setArr_arrs_same]
                 exact ⟨fun h => absurd h one_ne_zero,
                   fun h => absurd rfl (h i (Nat.lt_succ_self i))⟩
               · rw [RAMState.setArr_arrs_ne_idx _ _ hwe]
                 simp only [u1, RAMState.setReg_arrs, hSeen w hw]
                 exact ⟨fun h c hc => by
                     by_cases hce : c = i
                     · subst hce; exact Ne.symm hwe
                     · exact h c (by omega),
                   fun h c hc => h c (by omega)⟩,
             fun a ha => by
               ext k; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha, u1]
               exact congrFun (hA a ha) k,
             fun r h1 h2 h3 h4 => by
               simp only [RAMState.setReg_regs_ne _ h2, RAMState.setArr_regs, u1,
                 RAMState.setReg_regs_ne _ h4]
               exact hR r h1 h2 h3 h4⟩,
            by omega⟩
        · have hstep : (checkBijBody n).execPure u = (u1.setReg regTestAcc 0, 12) := by
            simp only [checkBijBody, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
              RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
              RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const,
              RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq, RAMExpr.cost_lt, hI, hload,
              hv, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, RAMState.setReg_arrs,
              RAMState.setReg_regs_same, hs0, not_true_eq_false, u1]
          rw [hstep]; dsimp only
          have hdup : ∃ c < i, s₀.arrs arrPsi c = v := by
            by_contra hno
            push Not at hno
            exact hs0 ((hSeen v hv).mpr hno)
          refine ⟨by simp [u1, hI],
            by simp [u1, hL],
            ⟨Or.inl (by simp),
             by
               simp only [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regOSI),
                 RAMState.setReg_regs_same, zero_ne_one, false_iff]
               rintro ⟨_, hinj⟩
               obtain ⟨c, hci, hcv⟩ := hdup
               have := hinj c (by omega) i (Nat.lt_succ_self i) hcv
               omega,
             fun w hw => by
               simp only [RAMState.setReg_arrs, u1, hSeen w hw]
               constructor
               · intro h c hc
                 by_cases hce : c = i
                 · subst hce
                   intro heq; subst heq
                   obtain ⟨c0, hc0, hc0v⟩ := hdup
                   exact h c0 hc0 hc0v
                 · exact h c (by omega)
               · intro h c hc; exact h c (by omega),
             fun a ha => by simpa [u1] using hA a ha,
             fun r h1 h2 h3 h4 => by
               simp only [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1, u1,
                 RAMState.setReg_regs_ne _ h4]
               exact hR r h1 h2 h3 h4⟩,
            by omega⟩
      · have hstep : (checkBijBody n).execPure u = (u1.setReg regTestAcc 0, 8) := by
          simp only [checkBijBody, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
            RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
            RAMExpr.eval_load, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
            RAMExpr.cost_load, RAMExpr.cost_lt, hI, hload, hv, ↓reduceIte, ne_eq,
            not_true_eq_false, RAMState.setReg_regs_same, u1]
        rw [hstep]; dsimp only
        refine ⟨by simp [u1, hI],
          by simp [u1, hL],
          ⟨Or.inl (by simp),
           by
             simp only [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regOSI),
               RAMState.setReg_regs_same, zero_ne_one, false_iff]
             rintro ⟨hlt, _⟩
             exact hv (hlt i (Nat.lt_succ_self i)),
           fun w hw => by
             simp only [RAMState.setReg_arrs, u1, hSeen w hw]
             constructor
             · intro h c hc
               by_cases hce : c = i
               · subst hce; omega
               · exact h c (by omega)
             · intro h c hc; exact h c (by omega),
           fun a ha => by simpa [u1] using hA a ha,
           fun r h1 h2 h3 h4 => by
             simp only [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1, u1,
               RAMState.setReg_regs_ne _ h4]
             exact hR r h1 h2 h3 h4⟩,
          by omega⟩)
  set s3 := (forUpProg regOSI regOSILim (.const n) (checkBijBody n)).execPure s2.1
  have hcInv : cInv n s3.1 := by simpa using hC.2.2.1
  have hcC : s3.2 ≤ 1 + 6 + n * (15 + 7) := by simpa using hC.2.2.2
  have hfin : (checkPsiBijProg n).execPure s₀ = (s3.1, 2 + (s2.2 + s3.2)) := rfl
  rw [hfin]; dsimp only
  exact ⟨hcInv.1, hcInv.2.1, hcInv.2.2.2.1, hcInv.2.2.2.2, by omega⟩

/-- Deterministic FS-RAM table builder and bijectivity verifier (`Algorithm 1`, steps 5–6,
`main.tex:279-283`): assumes `OSValid n s₀`, copies `(arrK, arrGen)` into `(arrRad, arrRadGen)`,
computes the identity handle via `findIdProg n`, tabulates `Ψ` via `buildRadixTableProg`, and
checks that `Ψ : Fin n → Fin n` is in-range and injective (`regTestAcc = 1`). -/
def buildCheckPsiTableProg (n : ℕ) : RAMStmt :=
  ramSeq
    [ copyRadixArraysProg,
      findIdProg n,
      .assign regId (.reg regTestId),
      buildRadixTableProg arrPsi arrPsiIdx regT regPsiLen,
      checkPsiBijProg n ]

/-- `buildCheckPsiTableProg n` is `.oracleMul`-only (`IsDetFS`). -/
theorem buildCheckPsiTableProg_isDetFS (n : ℕ) : (buildCheckPsiTableProg n).IsDetFS :=
  ⟨copyRadixArraysProg_isPure.isDetFS, findIdProg_isDetFS n, trivial,
    buildRadixTableProg_isDetFS arrPsi arrPsiIdx regT regPsiLen,
    (checkPsiBijProg_isPure n).isDetFS⟩

private theorem buildCheckPsiTableProg_detH_bounds {G : Type} {opG : G → G → G}
    (O : DetHandleOracle G opG) {n : ℕ} [NeZero n] (s₀ : RAMState) (ω₀ : O.Ω)
    (hOS : OSValid n s₀) :
    let res := (buildCheckPsiTableProg n).execDetH O s₀ ω₀
    (res.1.regs regTestAcc = 0 ∨ res.1.regs regTestAcc = 1) ∧
    (res.1.regs regTestAcc = 1 ↔
      (∀ c < n, res.1.arrs arrPsi c < n) ∧
      (∀ c₁ < n, ∀ c₂ < n, res.1.arrs arrPsi c₁ = res.1.arrs arrPsi c₂ → c₁ = c₂)) ∧
    OSValid n res.1 ∧
    res.1.regs regT = s₀.regs regT ∧
    res.1.arrs arrK = s₀.arrs arrK ∧
    res.1.arrs arrL = s₀.arrs arrL ∧
    res.1.arrs arrGen = s₀.arrs arrGen ∧
    res.2.2.1 ≤ 80 * n + 95 * Nat.log 2 n + 180 ∧
    res.2.2.2 ≤ n + 2 * (Nat.log 2 n + 1) := by
  set t := s₀.regs regT
  have htLe : t ≤ Nat.log 2 n := hOS.1
  have h1 := copyRadixArraysProg_spec s₀
  set r1 := copyRadixArraysProg.execPure s₀
  have h2_det := findIdProg_detH_bounds O (n := n) r1.1 ω₀
  rcases h2eq : (findIdProg n).execDetH O r1.1 ω₀ with ⟨s2, ω2, c2, q2⟩
  rw [h2eq] at h2_det; dsimp only at h2_det
  set s3 := s2.setReg regId (s2.regs regTestId)
  have hs3T : s3.regs regT = t := by
    rw [RAMState.setReg_regs_ne _ (by decide : regT ≠ regId),
      h2_det.2.1 regT (by decide) (Or.inl (by decide)),
      h1.2.2.1 regT (by decide) (by decide)]
  have hs3Rad : ∀ j < t, s3.arrs arrRad j = s₀.arrs arrK j := fun j hj => by
    simp only [s3, RAMState.setReg_arrs, h2_det.1]; exact (h1.1 j hj).1
  have h4 := buildRadixTableProg_bounds O (arrOutK := arrPsi) (arrOutV := arrPsiIdx)
    (regM := regT) (regLen := regPsiLen) (by decide) (by decide) (by decide) (by decide) s3 ω2
    (fun j hj => by rw [hs3T] at hj; rw [hs3Rad j hj]; have := hOS.2.1 j hj; omega)
  rcases h4eq : (buildRadixTableProg arrPsi arrPsiIdx regT regPsiLen).execDetH O s3 ω2 with
    ⟨s4, ω4, c4, q4⟩
  rw [h4eq] at h4; dsimp only at h4
  have hprod4 : ∏ j ∈ Finset.range (s3.regs regT), s3.arrs arrRad j = n := by
    rw [hs3T]
    have hcong : ∏ j ∈ Finset.range t, s3.arrs arrRad j = ∏ j ∈ Finset.range t, s₀.arrs arrK j :=
      Finset.prod_congr rfl fun j hj => hs3Rad j (Finset.mem_range.mp hj)
    rw [hcong]; exact hOS.2.2.1
  rw [hprod4, hs3T] at h4
  have h5 := checkPsiBijProg_spec n s4
  set r5 := (checkPsiBijProg n).execPure s4
  have hseq : (buildCheckPsiTableProg n).execDetH O s₀ ω₀ =
      (r5.1, ω4, r1.2 + (c2 + (2 + (c4 + r5.2))), q2 + q4) := by
    simp only [buildCheckPsiTableProg, ramSeq_cons_cons, ramSeq_singleton]
    rw [execDetH_seq, RAMStmt.execDetH_pure O copyRadixArraysProg_isPure s₀ ω₀]
    dsimp only [r1]
    rw [execDetH_seq, h2eq]; dsimp only
    rw [execDetH_seq, execDetH_assign]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
    rw [execDetH_seq, h4eq]; dsimp only
    rw [RAMStmt.execDetH_pure O (checkPsiBijProg_isPure n) s4 ω4]
    dsimp only [r5]
    simp only [add_zero, zero_add]
  rw [hseq]; dsimp only
  have hT5 : r5.1.regs regT = t := by
    rw [h5.2.2.2.1 regT (by decide) (by decide) (by decide) (by decide),
      h4.2.2.1 regT (Or.inl (by decide)) (by decide), hs3T]
  have hK5 : r5.1.arrs arrK = s₀.arrs arrK := by
    rw [h5.2.2.1 arrK (by decide), h4.2.1 arrK (by decide) (by decide)]
    simp only [s3, RAMState.setReg_arrs, h2_det.1, h1.2.1 arrK (by decide) (by decide)]
  have hL5 : r5.1.arrs arrL = s₀.arrs arrL := by
    rw [h5.2.2.1 arrL (by decide), h4.2.1 arrL (by decide) (by decide)]
    simp only [s3, RAMState.setReg_arrs, h2_det.1, h1.2.1 arrL (by decide) (by decide)]
  have hG5 : r5.1.arrs arrGen = s₀.arrs arrGen := by
    rw [h5.2.2.1 arrGen (by decide), h4.2.1 arrGen (by decide) (by decide)]
    simp only [s3, RAMState.setReg_arrs, h2_det.1, h1.2.1 arrGen (by decide) (by decide)]
  have hPsi5 : r5.1.arrs arrPsi = s4.arrs arrPsi := h5.2.2.1 arrPsi (by decide)
  have hOS5 : OSValid n r5.1 := by
    refine ⟨by rw [hT5]; exact hOS.1,
      fun i hi => by rw [hT5] at hi; rw [hK5]; exact hOS.2.1 i hi,
      by rw [hT5, hK5]; exact hOS.2.2.1,
      fun i hi j hji => by rw [hT5] at hi ⊢; rw [hL5, hK5]; exact hOS.2.2.2.1 i hi j hji,
      fun i hi j hj hij => by rw [hT5] at hi hj ⊢; rw [hL5]; exact hOS.2.2.2.2.1 i hi j hj hij,
      fun i hi => by rw [hT5] at hi; rw [hG5]; exact hOS.2.2.2.2.2 i hi⟩
  refine ⟨h5.1, ?_, hOS5, hT5, hK5, hL5, hG5, ?_, ?_⟩
  · rw [hPsi5]; exact h5.2.1
  · have hc1 : r1.2 ≤ 20 * t + 10 := h1.2.2.2
    have hc2 : c2 ≤ 35 * (Nat.log 2 n + 1) + 50 := h2_det.2.2.2.1
    have hc4 : c4 ≤ 42 * n + 35 * t + 25 := h4.2.2.2.1
    have hc5 : r5.2 ≤ 35 * n + 30 := h5.2.2.2.2
    omega
  · have hq2 : q2 ≤ 2 * (Nat.log 2 n + 1) := h2_det.2.2.2.2
    have hq4 : q4 ≤ n - 1 := h4.2.2.2.2
    omega

/-- Deterministic FS-RAM prefix of Algorithm 1 (`main.tex:269-283`): runs `generatorsFSProg n`,
checks `OS1`–`OS2` via `checkOSProg n`, and if valid builds and checks bijectivity of the full
`Ψ : Γ(K, L) → Fin n` table via `buildCheckPsiTableProg n` (else sets `regTestAcc := 0`). -/
def oneSidedPrefixProg (n : ℕ) : RAMStmt :=
  ramSeq
    [ generatorsFSProg n,
      checkOSProg n,
      .ite (.reg regOSOk) (buildCheckPsiTableProg n) (.assign regTestAcc (.const 0)) ]

/-- `oneSidedPrefixProg n` is `.oracleMul`-only (`IsDetFS`). -/
theorem oneSidedPrefixProg_isDetFS (n : ℕ) : (oneSidedPrefixProg n).IsDetFS :=
  ⟨generatorsFSProg_isDetFS n, (checkOSProg_isPure n).isDetFS,
    ⟨buildCheckPsiTableProg_isDetFS n, trivial⟩⟩

/-- Step bound for `oneSidedPrefixProg n` (`Õ(n)` steps). -/
@[expose]
def oneSidedPrefixStepBound (n : ℕ) : ℕ :=
  400 * n * (Nat.log 2 n + 3) + 80 * n + 50 * (Nat.log 2 n + 1) ^ 2 + 95 * Nat.log 2 n + 850

/-- Query bound for `oneSidedPrefixProg n` (`4 * n + 2 * (log n + 1)` queries). -/
@[expose]
def oneSidedPrefixQueryBound (n : ℕ) : ℕ :=
  4 * n + 2 * (Nat.log 2 n + 1)

/-- Universal support bounds and soundness invariants for `oneSidedPrefixProg n`. -/
theorem oneSidedPrefixProg_support_bounds {n : ℕ} [NeZero n] :
    ∀ res ∈ ((oneSidedPrefixProg n).compileFS n RAMState.empty).support,
      (res.1.regs regTestAcc = 0 ∨ res.1.regs regTestAcc = 1) ∧
      (res.1.regs regTestAcc = 1 →
        OSValid n res.1 ∧
        (∀ c < n, res.1.arrs arrPsi c < n) ∧
        (∀ c₁ < n, ∀ c₂ < n, res.1.arrs arrPsi c₁ = res.1.arrs arrPsi c₂ → c₁ = c₂)) ∧
      res.2.1 ≤ oneSidedPrefixStepBound n ∧
      res.2.2 ≤ oneSidedPrefixQueryBound n := by
  intro ⟨sf, cf, qf⟩ hres
  simp only [oneSidedPrefixProg, ramSeq_cons_cons, ramSeq_singleton] at hres
  obtain ⟨s1, c1, q1, st2, c2, q2, h1, h2, hEq1⟩ := (fsSupportModel n).of_seq _ _ _ _ hres
  simp only [Prod.mk.injEq] at hEq1; obtain ⟨rfl, rfl, rfl⟩ := hEq1
  have hGen := generatorsFSProg_support_bounds RAMState.empty (s1, c1, q1) h1
  dsimp only at hGen
  obtain ⟨s2, c2a, q2a, s3, c3, q3, h2a, h3, hEq2⟩ := (fsSupportModel n).of_seq _ _ _ _ h2
  simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl, rfl⟩ := hEq2
  simp only [fsSupportModel_mem] at h2a
  rw [RAMStmt.compileFS_pure (checkOSProg_isPure n)] at h2a
  simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at h2a
  obtain ⟨rfl, rfl, rfl⟩ := h2a
  have hOSCheck := checkOSProg_spec n s1
  rcases (fsSupportModel n).of_ite _ _ _ _ _ h3 with
    ⟨hcond, stB, cB, qB, hB, hEq3⟩ | ⟨hcond, stB, cB, qB, hB, hEq3⟩
  · simp only [Prod.mk.injEq] at hEq3; obtain ⟨rfl, rfl, rfl⟩ := hEq3
    have hOk1 : ((checkOSProg n).execPure s1).1.regs regOSOk = 1 := by
      rcases hOSCheck.1 with h0 | h1'
      · simp [h0] at hcond
      · exact h1'
    have hOS1 : OSValid n s1 := hOSCheck.2.1.mp hOk1
    have hOS2 : OSValid n ((checkOSProg n).execPure s1).1 := by
      have hT : ((checkOSProg n).execPure s1).1.regs regT = s1.regs regT :=
        hOSCheck.2.2.2.1 regT (Or.inl (by decide))
      have hArr := hOSCheck.2.2.1
      refine ⟨by rw [hT]; exact hOS1.1,
        fun i hi => by rw [hT] at hi; rw [hArr]; exact hOS1.2.1 i hi,
        by rw [hT, hArr]; exact hOS1.2.2.1,
        fun i hi j hji => by rw [hT] at hi ⊢; rw [hArr]; exact hOS1.2.2.2.1 i hi j hji,
        fun i hi j hj hij => by rw [hT] at hi hj ⊢; rw [hArr]; exact hOS1.2.2.2.2.1 i hi j hj hij,
        fun i hi => by rw [hT] at hi; rw [hArr]; exact hOS1.2.2.2.2.2 i hi⟩
    obtain ⟨tape, htape⟩ := (fsSupportModel n).of_detFS (buildCheckPsiTableProg_isDetFS n) _ _ hB
    have hTB := buildCheckPsiTableProg_detH_bounds tapeHandleOracle (n := n)
      ((checkOSProg n).execPure s1).1 tape hOS2
    rw [htape] at hTB; dsimp only at hTB
    refine ⟨hTB.1, fun hacc => ⟨hTB.2.2.1, hTB.2.1.mp hacc⟩, ?_, ?_⟩
    · simp only [RAMExpr.cost_reg, oneSidedPrefixStepBound]; omega
    · simp only [oneSidedPrefixQueryBound]; omega
  · simp only [Prod.mk.injEq] at hEq3; obtain ⟨rfl, rfl, rfl⟩ := hEq3
    simp only [fsSupportModel_mem] at hB
    rw [RAMStmt.compileFS_assign] at hB
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hB
    obtain ⟨rfl, rfl, rfl⟩ := hB
    refine ⟨Or.inl (by simp), fun h => by simp at h, ?_, ?_⟩
    · simp only [RAMExpr.cost_const, RAMExpr.cost_reg, oneSidedPrefixStepBound]; omega
    · simp only [oneSidedPrefixQueryBound]; omega

private theorem execDetFS_seq_fst_aux {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (p q : RAMStmt) (s : RAMState) :
    ((RAMStmt.seq p q).execDetFS op s).1 = (q.execDetFS op (p.execDetFS op s).1).1 := rfl

private theorem execDetFS_assign_fst_aux {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (r : ℕ) (e : RAMExpr) (s : RAMState) :
    ((RAMStmt.assign r e).execDetFS op s).1 = s.setReg r (e.eval s) := rfl

private theorem execDetFS_ite_fst_pos_aux {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {c : RAMExpr} {p q : RAMStmt} {s : RAMState} (hc : c.eval s ≠ 0) :
    ((RAMStmt.ite c p q).execDetFS op s).1 = (p.execDetFS op s).1 := by
  simp only [execDetFS_ite]; split_ifs; rfl

private theorem execDetFS_pure_fst_aux {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    {p : RAMStmt} (hp : p.IsPure) (s : RAMState) :
    (p.execDetFS op s).1 = (p.execPure s).1 := by
  have h1 := RAMStmt.execDetH_fsHandleOracle op hp.isDetFS s
  have h2 := RAMStmt.execDetH_pure (fsHandleOracle op) hp s ()
  have hf1 := congrArg Prod.fst h1
  have hf2 := congrArg Prod.fst h2
  exact hf1.symm.trans hf2

/-- Completeness of `oneSidedPrefixProg n` on every finite abelian group `(Fin n, g.mul)`. -/
theorem oneSidedPrefixProg_group_complete {n : ℕ} [NeZero n] (g : CommGroup (Fin n)) :
    let res := (oneSidedPrefixProg n).execDetFS g.mul RAMState.empty
    res.1.regs regTestAcc = 1 ∧
    OSValid n res.1 ∧
    ∃ (t : ℕ) (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (a : Fin t → Fin n)
      (hK2 : ∀ i, 2 ≤ K i)
      (hrel : ∀ i : Fin t,
        ((onGroupEquiv g).symm (a i)) ^ K i =
          ∏ j ∈ Finset.univ.filter (fun j : Fin t => j < i),
            ((onGroupEquiv g).symm (a j)) ^ L i j)
      (hprod : ∏ i : Fin t, K i = n),
      let hK : ∀ i, 0 < K i := fun i => Nat.lt_of_lt_of_le (by decide : 0 < 2) (hK2 i)
      RAMHasKL K L res.1 ∧
      Function.Bijective
        (evalHom K L hK (fun i => (onGroupEquiv g).symm (a i)) hrel) ∧
      ∀ c : Fin n,
        res.1.arrs arrPsi c.val =
          (onGroupEquiv g
            (evalHom K L hK (fun i => (onGroupEquiv g).symm (a i)) hrel
              ((monomialCodeEquiv K L hK).symm (c.cast hprod.symm)))).val := by
  obtain ⟨t, K, L, a, hK2, hrel, _, _, htLe, hprod, hLlt, hL0, hKL, hGen, hbij, _, _⟩ :=
    generatorsFSProg_spec g RAMState.empty
  let hK : ∀ i : Fin t, 0 < K i := fun i => Nat.lt_of_lt_of_le (by decide : 0 < 2) (hK2 i)
  set s1 := ((generatorsFSProg n).execDetFS g.mul RAMState.empty).1
  have hOS1 : OSValid n s1 := by
    refine ⟨by rw [hKL.1]; exact htLe,
      fun i hi => by rw [hKL.1] at hi; rw [hKL.2.1 ⟨i, hi⟩]; exact hK2 ⟨i, hi⟩,
      by
        rw [hKL.1]
        have hc : ∏ i ∈ Finset.range t, s1.arrs arrK i = ∏ i : Fin t, K i := by
          rw [← Fin.prod_univ_eq_prod_range (s1.arrs arrK) t]
          exact Finset.prod_congr rfl fun i _ => hKL.2.1 i
        rw [hc, hprod],
      fun i hi j hji => by
        rw [hKL.1] at hi ⊢
        have hj : j < t := lt_trans hji hi
        rw [hKL.2.2 ⟨i, hi⟩ ⟨j, hj⟩, hKL.2.1 ⟨j, hj⟩]; exact hLlt ⟨i, hi⟩ ⟨j, hj⟩ hji,
      fun i hi j hj hij => by
        rw [hKL.1] at hi hj ⊢
        rw [hKL.2.2 ⟨i, hi⟩ ⟨j, hj⟩]; exact hL0 ⟨i, hi⟩ ⟨j, hj⟩ hij,
      fun i hi => by
        rw [hKL.1] at hi; rw [hGen ⟨i, hi⟩]; exact (a ⟨i, hi⟩).isLt⟩
  have hOSchk := checkOSProg_spec n s1
  set s2 := ((checkOSProg n).execPure s1).1
  have hs2Ok : s2.regs regOSOk = 1 := hOSchk.2.1.mpr hOS1
  have hs2T : s2.regs regT = t :=
    (hOSchk.2.2.2.1 regT (Or.inl (by decide))).trans hKL.1
  have hs2Arr : s2.arrs = s1.arrs := hOSchk.2.2.1
  have hOS2 : OSValid n s2 := by
    refine ⟨by rw [hs2T]; exact htLe,
      fun i hi => by rw [hs2T] at hi; rw [hs2Arr, hKL.2.1 ⟨i, hi⟩]; exact hK2 ⟨i, hi⟩,
      by rw [hs2T, hs2Arr, ← hKL.1]; exact hOS1.2.2.1,
      fun i hi j hji => by
        rw [hs2T] at hi ⊢; rw [hs2Arr]
        have hi' : i < s1.regs regT := by rw [hKL.1]; exact hi
        have := hOS1.2.2.2.1 i hi' j hji; rwa [hKL.1] at this,
      fun i hi j hj hij => by
        rw [hs2T] at hi hj ⊢; rw [hs2Arr]
        have hi' : i < s1.regs regT := by rw [hKL.1]; exact hi
        have hj' : j < s1.regs regT := by rw [hKL.1]; exact hj
        have := hOS1.2.2.2.2.1 i hi' j hj' hij; rwa [hKL.1] at this,
      fun i hi => by rw [hs2T] at hi; rw [hs2Arr, hGen ⟨i, hi⟩]; exact (a ⟨i, hi⟩).isLt⟩
  have hCp := copyRadixArraysProg_spec s2
  set s3 := (copyRadixArraysProg.execPure s2).1
  have hs3T : s3.regs regT = t := (hCp.2.2.1 regT (by decide) (by decide)).trans hs2T
  have hOS3 : OSValid n s3 := by
    have hK3 : s3.arrs arrK = s2.arrs arrK := hCp.2.1 arrK (by decide) (by decide)
    have hL3 : s3.arrs arrL = s2.arrs arrL := hCp.2.1 arrL (by decide) (by decide)
    have hG3 : s3.arrs arrGen = s2.arrs arrGen := hCp.2.1 arrGen (by decide) (by decide)
    refine ⟨by rw [hs3T]; exact htLe,
      fun i hi => by rw [hs3T] at hi; rw [hK3, hs2Arr, hKL.2.1 ⟨i, hi⟩]; exact hK2 ⟨i, hi⟩,
      by rw [hs3T, hK3, ← hs2T]; exact hOS2.2.2.1,
      fun i hi j hji => by
        rw [hs3T] at hi ⊢; rw [hL3, hK3]
        have hi' : i < s2.regs regT := by rw [hs2T]; exact hi
        have := hOS2.2.2.2.1 i hi' j hji; rwa [hs2T] at this,
      fun i hi j hj hij => by
        rw [hs3T] at hi hj ⊢; rw [hL3]
        have hi' : i < s2.regs regT := by rw [hs2T]; exact hi
        have hj' : j < s2.regs regT := by rw [hs2T]; exact hj
        have := hOS2.2.2.2.2.1 i hi' j hj' hij; rwa [hs2T] at this,
      fun i hi => by rw [hs3T] at hi; rw [hG3, hs2Arr, hGen ⟨i, hi⟩]; exact (a ⟨i, hi⟩).isLt⟩
  have hIdB := findIdProg_bounds g.mul s3
  have hIdS := findIdProg_spec g s3 hOS3 (fun h0 => by
    have h0t : 0 < t := by rw [← hs3T]; exact h0
    have hG0 : s3.arrs arrGen 0 = (a ⟨0, h0t⟩).val := by
      rw [hCp.2.1 arrGen (by decide) (by decide), hs2Arr, hGen ⟨0, h0t⟩]
    have hK0 : s3.arrs arrK 0 = K ⟨0, h0t⟩ := by
      rw [hCp.2.1 arrK (by decide) (by decide), hs2Arr, hKL.2.1 ⟨0, h0t⟩]
    have hfin : (⟨s3.arrs arrGen 0, hOS3.2.2.2.2.2 0 h0⟩ : Fin n) = a ⟨0, h0t⟩ := Fin.ext hG0
    rw [hfin, hK0, hrel ⟨0, h0t⟩]
    have hemp : Finset.univ.filter (fun j : Fin t => j < ⟨0, h0t⟩) = ∅ := by
      ext j; simp [Fin.lt_def]
    rw [hemp, Finset.prod_empty])
  set s4 := ((findIdProg n).execDetFS g.mul s3).1
  set s5 := s4.setReg regId (s4.regs regTestId)
  let O : DetHandleOracle (OnGroup g) (· * ·) :=
    { Ω := (fsHandleOracle g.mul).Ω
      mulStep := (fsHandleOracle g.mul).mulStep
      decode := fun _ h => if hh : h < n then some ((onGroupEquiv g).symm ⟨h, hh⟩) else none
      decode_inj := fun _ h₁ h₂ x hx₁ hx₂ => by
        split_ifs at hx₁ hx₂ with h1 h2
        exact congrArg Fin.val
          ((onGroupEquiv g).symm.injective (Option.some.inj (hx₁.trans hx₂.symm)))
      mul_spec := fun ωm h₁ h₂ x y hx hy => by
        split_ifs at hx hy with h1 h2
        have hx' : (⟨h₁, h1⟩ : Fin n) = onGroupEquiv g x := by
          simpa using congrArg (onGroupEquiv g) (Option.some.inj hx)
        have hy' : (⟨h₂, h2⟩ : Fin n) = onGroupEquiv g y := by
          simpa using congrArg (onGroupEquiv g) (Option.some.inj hy)
        refine ⟨?_, fun _ _ h => h⟩
        have hm1 : (⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = x.val := by
          rw [← onGroupEquiv_apply, ← hx']; exact Fin.ext (Nat.mod_eq_of_lt h1)
        have hm2 : (⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = y.val := by
          rw [← onGroupEquiv_apply, ← hy']; exact Fin.ext (Nat.mod_eq_of_lt h2)
        have hstep_val : ((fsHandleOracle g.mul).mulStep ωm h₁ h₂).1 = (x * y).val.val := by
          change (g.mul ⟨h₁ % n, Nat.mod_lt _ (NeZero.pos n)⟩
            ⟨h₂ % n, Nat.mod_lt _ (NeZero.pos n)⟩).val = _
          rw [hm1, hm2]; exact congrArg Fin.val (onGroup_mul_val g x y).symm
        simp only [hstep_val, (x * y).val.isLt, ↓reduceDIte]
        exact congrArg some (by
          apply (onGroupEquiv g).injective
          simp only [Equiv.apply_symm_apply, onGroupEquiv_apply, Fin.eta]) }
  have hOeq : ∀ (p : RAMStmt) (st : RAMState) (ω' : (fsHandleOracle g.mul).Ω),
      p.execDetH (fsHandleOracle g.mul) st ω' = p.execDetH O st ω' := by
    intro p
    induction p with
    | skip => intro _ _; rfl
    | assign _ _ => intro _ _; rfl
    | store _ _ _ => intro _ _; rfl
    | seq p₁ p₂ ih₁ ih₂ =>
      intro st ω'; simp only [execDetH_seq]; rw [ih₁ st ω']; rw [ih₂]
    | ite _ p₁ p₂ ih₁ ih₂ =>
      intro st ω'; simp only [execDetH_ite]; split_ifs
      · rw [ih₁ st ω']
      · rw [ih₂ st ω']
    | whileBound _ cond body ih =>
      intro st ω'; simp only [execDetH_whileBound]
      suffices ∀ k u (ω0 : (fsHandleOracle g.mul).Ω),
          RAMStmt.execDetHLoop (fun x w => body.execDetH (fsHandleOracle g.mul) x w) cond k u ω0 =
          RAMStmt.execDetHLoop (fun x w => body.execDetH O x w) cond k u ω0 by rw [this]
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ihk =>
        intro u ω0; simp only [execDetHLoop_succ]; split_ifs
        · rw [ih u ω0]; rw [ihk]
        · rfl
    | rand _ _ => intro _ _; rfl
    | oracleSample _ => intro _ _; rfl
    | oracleMul _ _ _ => intro _ _; rfl
  let gen : ℕ → OnGroup g := fun j =>
    if hj : j < t then (onGroupEquiv g).symm (a ⟨j, hj⟩) else 1
  have hs5T : s5.regs regT = t := by
    rw [RAMState.setReg_regs_ne _ (by decide : regT ≠ regId),
      hIdB.2.1 regT (by decide) (Or.inl (by decide)), hs3T]
  have hs5Rad : ∀ (j : ℕ) (hj : j < t), s5.arrs arrRad j = K ⟨j, hj⟩ := fun j hj => by
    have hs5a : s5.arrs = s4.arrs := by simp [s5]
    rw [hs5a, hIdB.1, (hCp.1 j (by rw [hs2T]; exact hj)).1, hs2Arr, hKL.2.1 ⟨j, hj⟩]
  have hs5RadG : ∀ (j : ℕ) (hj : j < t), s5.arrs arrRadGen j = (a ⟨j, hj⟩).val := fun j hj => by
    have hs5a : s5.arrs = s4.arrs := by simp [s5]
    rw [hs5a, hIdB.1, (hCp.1 j (by rw [hs2T]; exact hj)).2, hs2Arr, hGen ⟨j, hj⟩]
  have hRad := buildRadixTableProg_spec O (arrOutK := arrPsi) (arrOutV := arrPsiIdx)
    (regM := regT) (regLen := regPsiLen) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) s5 (() : O.Ω) gen
    (by
      have h5id : s5.regs regId = (1 : OnGroup g).val.val := by simp [s5, hIdS]
      simp only [O, h5id, (1 : OnGroup g).val.isLt, ↓reduceDIte]
      exact congrArg some (by
        apply (onGroupEquiv g).injective
        simp only [Equiv.apply_symm_apply, onGroupEquiv_apply, Fin.eta]))
    (fun j hj => by rw [hs5T] at hj; rw [hs5Rad j hj]; have := hK2 ⟨j, hj⟩; omega)
    (fun j hj => by
      rw [hs5T] at hj
      simp only [O, hs5RadG j hj, (a ⟨j, hj⟩).isLt, ↓reduceDIte, gen, hj, Fin.eta])
  have hRadEq : ((buildRadixTableProg arrPsi arrPsiIdx regT regPsiLen).execDetFS g.mul s5).1 =
      ((buildRadixTableProg arrPsi arrPsiIdx regT regPsiLen).execDetH O s5 (() : O.Ω)).1 := by
    have h1 := RAMStmt.execDetH_fsHandleOracle g.mul
      (buildRadixTableProg_isDetFS arrPsi arrPsiIdx regT regPsiLen) s5
    have h2 := congrArg Prod.fst (hOeq (buildRadixTableProg arrPsi arrPsiIdx regT regPsiLen) s5 ())
    exact (congrArg Prod.fst h1).symm.trans h2
  set s6 := ((buildRadixTableProg arrPsi arrPsiIdx regT regPsiLen).execDetFS g.mul s5).1
  have hTot : ∏ j ∈ Finset.range (s5.regs regT), s5.arrs arrRad j = n := by
    rw [hs5T, ← Fin.prod_univ_eq_prod_range (s5.arrs arrRad) t]
    have hc : ∏ j : Fin t, s5.arrs arrRad j.val = ∏ j : Fin t, K j :=
      Finset.prod_congr rfl fun j _ => hs5Rad j.val j.isLt
    rw [hc, hprod]
  have hPsiVal : ∀ c : Fin n,
      s6.arrs arrPsi c.val =
        (onGroupEquiv g
          (evalHom K L hK (fun i => (onGroupEquiv g).symm (a i)) hrel
            ((monomialCodeEquiv K L hK).symm (c.cast hprod.symm)))).val := by
    intro c
    have htab := (hRad.2.1 c.val (by rw [hTot]; exact c.isLt)).1
    rw [← hRadEq] at htab
    dsimp only [O] at htab
    split_ifs at htab with hlt
    have heq := congrArg (fun x => (onGroupEquiv g x).val) (Option.some.inj htab)
    simp only [Equiv.apply_symm_apply] at heq
    rw [heq, hs5T]
    have hmr := evalHom_monomialCodeEquiv_symm K L hK (fun i => (onGroupEquiv g).symm (a i)) hrel
      (s5.arrs arrRad) gen (fun i => hs5Rad i.val i.isLt)
      (fun i => by simp [gen, i.isLt]) (c.cast hprod.symm)
    simp only [Fin.val_cast] at hmr
    rw [hmr]
  have hBij6 := checkPsiBijProg_spec n s6
  have hPsiLt : ∀ c < n, s6.arrs arrPsi c < n := fun c hc => by
    rw [hPsiVal ⟨c, hc⟩]; exact (onGroupEquiv g _).isLt
  have hPsiInj : ∀ c₁ < n, ∀ c₂ < n, s6.arrs arrPsi c₁ = s6.arrs arrPsi c₂ → c₁ = c₂ := by
    intro c₁ h1 c₂ h2 heq
    rw [hPsiVal ⟨c₁, h1⟩, hPsiVal ⟨c₂, h2⟩] at heq
    have hf := (monomialCodeEquiv K L hK).symm.injective
      (hbij.1 ((onGroupEquiv g).injective (Fin.ext heq)))
    exact congrArg Fin.val hf
  have hAcc7 : ((checkPsiBijProg n).execPure s6).1.regs regTestAcc = 1 :=
    hBij6.2.1.mpr ⟨hPsiLt, hPsiInj⟩
  have hfinSt : ((oneSidedPrefixProg n).execDetFS g.mul RAMState.empty).1 =
      ((checkPsiBijProg n).execPure s6).1 := by
    simp only [oneSidedPrefixProg, ramSeq_cons_cons, ramSeq_singleton]
    rw [execDetFS_seq_fst_aux, execDetFS_seq_fst_aux,
      execDetFS_pure_fst_aux g.mul (checkOSProg_isPure n)]
    have hc : (RAMExpr.reg regOSOk).eval s2 ≠ 0 := by simp [hs2Ok]
    rw [execDetFS_ite_fst_pos_aux g.mul hc]
    simp only [buildCheckPsiTableProg, ramSeq_cons_cons, ramSeq_singleton]
    rw [execDetFS_seq_fst_aux, execDetFS_pure_fst_aux g.mul copyRadixArraysProg_isPure,
      execDetFS_seq_fst_aux, execDetFS_seq_fst_aux, execDetFS_assign_fst_aux,
      execDetFS_seq_fst_aux, execDetFS_pure_fst_aux g.mul (checkPsiBijProg_isPure n)]
    rfl
  have hT7 : ((checkPsiBijProg n).execPure s6).1.regs regT = t := by
    rw [hBij6.2.2.2.1 regT (by decide) (by decide) (by decide) (by decide),
      hRadEq, hRad.2.2.2.2.1 regT (Or.inl (by decide)) (by decide), hs5T]
  have hK7 : ((checkPsiBijProg n).execPure s6).1.arrs arrK = s1.arrs arrK := by
    rw [hBij6.2.2.1 arrK (by decide), hRadEq, hRad.2.2.2.1 arrK (by decide) (by decide)]
    have h1 : s5.arrs arrK = s4.arrs arrK := by simp [s5]
    rw [h1, hIdB.1, hCp.2.1 arrK (by decide) (by decide), hs2Arr]
  have hL7 : ((checkPsiBijProg n).execPure s6).1.arrs arrL = s1.arrs arrL := by
    rw [hBij6.2.2.1 arrL (by decide), hRadEq, hRad.2.2.2.1 arrL (by decide) (by decide)]
    have h1 : s5.arrs arrL = s4.arrs arrL := by simp [s5]
    rw [h1, hIdB.1, hCp.2.1 arrL (by decide) (by decide), hs2Arr]
  have hG7 : ((checkPsiBijProg n).execPure s6).1.arrs arrGen = s1.arrs arrGen := by
    rw [hBij6.2.2.1 arrGen (by decide), hRadEq, hRad.2.2.2.1 arrGen (by decide) (by decide)]
    have h1 : s5.arrs arrGen = s4.arrs arrGen := by simp [s5]
    rw [h1, hIdB.1, hCp.2.1 arrGen (by decide) (by decide), hs2Arr]
  have hPsi7 : ((checkPsiBijProg n).execPure s6).1.arrs arrPsi = s6.arrs arrPsi :=
    hBij6.2.2.1 arrPsi (by decide)
  dsimp only
  rw [hfinSt]
  refine ⟨hAcc7, ?_, t, K, L, a, hK2, hrel, hprod,
    ⟨hT7, fun i => by rw [hK7]; exact hKL.2.1 i, fun i j => by rw [hL7]; exact hKL.2.2 i j⟩,
    hbij, fun c => by rw [hPsi7]; exact hPsiVal c⟩
  refine ⟨by rw [hT7]; exact htLe,
    fun i hi => by rw [hT7] at hi; rw [hK7, hKL.2.1 ⟨i, hi⟩]; exact hK2 ⟨i, hi⟩,
    by rw [hT7, hK7, ← hKL.1]; exact hOS1.2.2.1,
    fun i hi j hji => by
      rw [hT7] at hi ⊢; rw [hL7, hK7]
      have hi' : i < s1.regs regT := by rw [hKL.1]; exact hi
      have := hOS1.2.2.2.1 i hi' j hji; rwa [hKL.1] at this,
    fun i hi j hj hij => by
      rw [hT7] at hi hj ⊢; rw [hL7]
      have hi' : i < s1.regs regT := by rw [hKL.1]; exact hi
      have hj' : j < s1.regs regT := by rw [hKL.1]; exact hj
      have := hOS1.2.2.2.2.1 i hi' j hj' hij; rwa [hKL.1] at this,
    fun i hi => by rw [hT7] at hi; rw [hG7, hGen ⟨i, hi⟩]; exact (a ⟨i, hi⟩).isLt⟩

end Papers.arxiv_2606_23162

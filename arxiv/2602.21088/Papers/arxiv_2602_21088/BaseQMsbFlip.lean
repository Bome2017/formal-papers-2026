module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.BaseQEncoding
public import Papers.arxiv_2602_21088.CatalyticRAM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# Appendix A: Catalytic MSB-Flip Compilation Theorem

Compiles Appendix A's 1-bit MSB-flip register round-trip onto a genuine catalytic multi-tape
Turing machine (`ComputableInCatalyticTimeAndSpace`) working on **every** arbitrary initial
catalytic tape `cat : ℤ → Bool` in `O(log q + log m)` regular workspace and
`max (baseQBits q m) 1` catalytic bits.

## Main definitions

* `Papers.arxiv_2602_21088.BaseQUpdateQuery`, `encBaseQUpdateQuery`: valid base-`q` update
  query `(q, m, dst, c, isSub)`.

## Main results

* `Papers.arxiv_2602_21088.appendixA_msbFlip_register_update_catalytic`: genuine catalytic
  `MultiTapeTM` compilation of Appendix A's 1-bit MSB-flip trick (`cat (B - 1) ← false`,
  read `r_dst`, update `R_dst ← R_dst ± c (mod q)`, read `r_dst'`, undo, restore MSB) working
  on every arbitrary initial catalytic tape `cat : ℤ → Bool`.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Query parameters for the compiled catalytic MSB-flip register round-trip theorem. -/
structure BaseQUpdateQuery where
  /-- Base modulus `q ≥ 2`. -/
  q : ℕ
  /-- Number of registers `m ≥ 1`. -/
  m : ℕ
  /-- Target register index `dst < m`. -/
  dst : ℕ
  /-- Operand constant `c < q`. -/
  c : ℕ
  /-- Whether to subtract (`true`) or add (`false`) modulo `q`. -/
  isSub : Bool
  /-- `q ≥ 2`. -/
  hq : 2 ≤ q
  /-- `m ≥ 1`. -/
  hm : 1 ≤ m
  /-- `dst < m`. -/
  hdst : dst < m
  /-- `c < q`. -/
  hc : c < q

/-- Binary encoding of `BaseQUpdateQuery`. -/
@[expose] def encBaseQUpdateQuery : BaseQUpdateQuery ↪ List Bool where
  toFun a := encPair encNat4 encBool ((a.q, a.m, a.dst, a.c), a.isSub)
  inj' a b h := by
    have h1 := (encPair encNat4 encBool).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    rfl

/-- State of the catalytic MSB-flip round-trip machine:
`((q, B, dst, c, isSub), (stage, r0, r1, msbSaved, done), opSt)`. -/
private abbrev MsbFlipState :=
  (ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ × ℕ × Bool × Bool) × BaseQOpState

private def encMsbFlipState : MsbFlipState ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encBool))))
    (encPair (encPair encNat (encPair encNat (encPair encNat (encPair encBool encBool))))
      encBaseQOpState)

private def msbFlipInit (a : BaseQUpdateQuery) : MsbFlipState :=
  let B := powClog a.q a.m
  ((a.q, B, a.dst, a.c, a.isSub), (0, 0, 0, false, false),
    baseQOpInit a.q B 0 a.dst 0 0 false)

private def msbFlipRAM : CatalyticRAM MsbFlipState where
  init := ((2, 1, 0, 0, false), (0, 0, 0, false, true), baseQOpInit 2 1 0 0 0 0 false)
  query _ := 0
  catIdx st :=
    let (_, B, _, _, _) := st.1
    let (stage, _, _, _, done) := st.2.1
    if done then 0
    else if stage = 0 || stage = 5 then B - 1
    else baseQOpCatIdx st.2.2
  catWrite p :=
    let (st, _, cb) := p
    let (stage, _, _, msbSaved, done) := st.2.1
    if done then cb
    else if stage = 0 then false
    else if stage = 5 then msbSaved
    else baseQOpCatWrite st.2.2 cb
  next p :=
    let (st, _, cb) := p
    let (q, B, dst, c, isSub) := st.1
    let (stage, r0, r1, msbSaved, done) := st.2.1
    let opSt := st.2.2
    if done then st
    else if stage = 0 then
      ((q, B, dst, c, isSub), (1, 0, 0, cb, false), baseQOpInit q B 0 dst 0 0 false)
    else if stage = 1 then
      let op' := baseQOpStep opSt cb
      if baseQOpDone op' then
        ((q, B, dst, c, isSub), (2, baseQOpOut op', 0, msbSaved, false),
          baseQOpInit q B 1 dst 0 c isSub)
      else ((q, B, dst, c, isSub), (1, r0, r1, msbSaved, false), op')
    else if stage = 2 then
      let op' := baseQOpStep opSt cb
      if baseQOpDone op' then
        ((q, B, dst, c, isSub), (3, r0, 0, msbSaved, false),
          baseQOpInit q B 0 dst 0 0 false)
      else ((q, B, dst, c, isSub), (2, r0, r1, msbSaved, false), op')
    else if stage = 3 then
      let op' := baseQOpStep opSt cb
      if baseQOpDone op' then
        ((q, B, dst, c, isSub), (4, r0, baseQOpOut op', msbSaved, false),
          baseQOpInit q B 1 dst 0 c (!isSub))
      else ((q, B, dst, c, isSub), (3, r0, r1, msbSaved, false), op')
    else if stage = 4 then
      let op' := baseQOpStep opSt cb
      if baseQOpDone op' then
        ((q, B, dst, c, isSub), (5, r0, r1, msbSaved, false), op')
      else ((q, B, dst, c, isSub), (4, r0, r1, msbSaved, false), op')
    else
      ((q, B, dst, c, isSub), (5, r0, r1, msbSaved, true), opSt)
  emit _ := []
  halted st := st.2.1.2.2.2.2
  finish st :=
    let q := st.1.1
    let r0 := st.2.1.2.1
    let r1 := st.2.1.2.2.1
    encNat ((r1 + q - r0) % q)

/-- Helper: scale a `ComputableInSpace` bound by a constant factor. -/
private theorem inSpace_scale {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {S S' : α → ℕ} {f : α → β} (h : ComputableInSpace f encIn encB S) (C : ℕ)
    (hC : ∀ a, S a ≤ C * S' a + C) : ComputableInSpace f encIn encB S' := by
  obtain ⟨t, c, hcomp, hlen⟩ := h
  refine ⟨t, c * (C + 1), ?_, fun a => ?_⟩
  · exact hcomp.mono (fun _ => le_rfl) fun a => by
      have ha := hC a
      calc c * (S a + 1) ≤ c * (C * S' a + C + 1) := Nat.mul_le_mul_left c (by omega)
        _ ≤ c * (C + 1) * (S' a + 1) := by
          rw [mul_assoc]; apply Nat.mul_le_mul_left
          have : (C + 1) * (S' a + 1) = C * S' a + S' a + C + 1 := by ring
          omega
  · have ha := hC a
    calc (encB (f a)).length ≤ c * (S a + 1) := hlen a
      _ ≤ c * (C * S' a + C + 1) := Nat.mul_le_mul_left c (by omega)
      _ ≤ c * (C + 1) * (S' a + 1) := by
        rw [mul_assoc]; apply Nat.mul_le_mul_left
        have : (C + 1) * (S' a + 1) = C * S' a + S' a + C + 1 := by ring
        omega

/-- Helper: simulate `baseQOpRun` inside `msbFlipRAM` during stages `1..4`. -/
private theorem msbFlip_sim_op (w : List Bool) (q B dst c stage r0 r1 : ℕ)
    (isSub msbSaved : Bool) (op0 : BaseQOpState) (cat : ℤ → Bool)
    (hstage : stage = 1 ∨ stage = 2 ∨ stage = 3 ∨ stage = 4) {T : ℕ}
    (hpre : ∀ t < T, baseQOpDone (baseQOpRun op0 cat t).1 = false) :
    ∀ t < T,
      msbFlipRAM.runFrom w
        ((q, B, dst, c, isSub), (stage, r0, r1, msbSaved, false), op0) cat t =
      (((q, B, dst, c, isSub), (stage, r0, r1, msbSaved, false),
        (baseQOpRun op0 cat t).1), (baseQOpRun op0 cat t).2) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CatalyticRAM.runFrom_succ, ih (by omega)]
    have hpre_t : baseQOpDone (baseQOpRun op0 cat t).1 = false := hpre t (by omega)
    have hpre_s : baseQOpDone (baseQOpRun op0 cat (t + 1)).1 = false := hpre (t + 1) ht
    have hop_s : baseQOpRun op0 cat (t + 1) =
        (baseQOpStep (baseQOpRun op0 cat t).1
          ((baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)),
         Function.update (baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)
          (baseQOpCatWrite (baseQOpRun op0 cat t).1
            ((baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)))) := by
      rw [baseQOpRun_succ, baseQOpStepCfg_of_not_done hpre_t]
    have hst_s : baseQOpStep (baseQOpRun op0 cat t).1
        ((baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)) =
        (baseQOpRun op0 cat (t + 1)).1 := by simpa using congrArg Prod.fst hop_s.symm
    have hcat_s : Function.update (baseQOpRun op0 cat t).2
        (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ)
        (baseQOpCatWrite (baseQOpRun op0 cat t).1
          ((baseQOpRun op0 cat t).2 (baseQOpCatIdx (baseQOpRun op0 cat t).1 : ℤ))) =
        (baseQOpRun op0 cat (t + 1)).2 := by simpa using congrArg Prod.snd hop_s.symm
    rcases hstage with rfl | rfl | rfl | rfl <;>
      rw [CatalyticRAM.step_of_not_halted _ _ rfl] <;>
      simp only [msbFlipRAM, Bool.false_eq_true, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide,
        show (4 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 5 by decide,
        show (3 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 5 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
        decide_false, Bool.or_self, hst_s, hcat_s, hpre_s]

/-- Helper: extract the single-step transition of `baseQOpRun` at `T` when `T > 0`. -/
private theorem baseQOpRun_last_parts {op0 : BaseQOpState} {cat : ℤ → Bool} {T : ℕ}
    (hT : 0 < T) (hpre : baseQOpDone (baseQOpRun op0 cat (T - 1)).1 = false) :
    baseQOpStep (baseQOpRun op0 cat (T - 1)).1
      ((baseQOpRun op0 cat (T - 1)).2 (baseQOpCatIdx (baseQOpRun op0 cat (T - 1)).1 : ℤ)) =
      (baseQOpRun op0 cat T).1 ∧
    Function.update (baseQOpRun op0 cat (T - 1)).2
      (baseQOpCatIdx (baseQOpRun op0 cat (T - 1)).1 : ℤ)
      (baseQOpCatWrite (baseQOpRun op0 cat (T - 1)).1
        ((baseQOpRun op0 cat (T - 1)).2 (baseQOpCatIdx (baseQOpRun op0 cat (T - 1)).1 : ℤ))) =
      (baseQOpRun op0 cat T).2 := by
  have hopL : baseQOpRun op0 cat T =
      (baseQOpStep (baseQOpRun op0 cat (T - 1)).1
        ((baseQOpRun op0 cat (T - 1)).2 (baseQOpCatIdx (baseQOpRun op0 cat (T - 1)).1 : ℤ)),
       Function.update (baseQOpRun op0 cat (T - 1)).2
        (baseQOpCatIdx (baseQOpRun op0 cat (T - 1)).1 : ℤ)
        (baseQOpCatWrite (baseQOpRun op0 cat (T - 1)).1
          ((baseQOpRun op0 cat (T - 1)).2
            (baseQOpCatIdx (baseQOpRun op0 cat (T - 1)).1 : ℤ)))) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega, baseQOpRun_succ, baseQOpStepCfg_of_not_done hpre]
  exact ⟨by simpa using congrArg Prod.fst hopL.symm, by simpa using congrArg Prod.snd hopL.symm⟩

/-- **Appendix A Catalytic MSB-Flip Compilation Theorem**:
On **every** arbitrary initial catalytic tape `cat : ℤ → Bool`, flipping bit `baseQBits q m - 1`
to `false` forces the stored integer strictly below `q ^ m`, allowing reversible register updates
`R[dst] ← R[dst] ± c (mod q)` and restoration of the original catalytic tape identically on a
genuine catalytic multi-tape Turing machine using `O(log q + log m)` regular workspace and
`max (baseQBits q m) 1` catalytic bits. -/
theorem appendixA_msbFlip_register_update_catalytic :
    ∃ t c, ComputableInCatalyticTimeAndSpace
      (fun a : BaseQUpdateQuery => if a.isSub then (a.q - a.c) % a.q else a.c)
      encBaseQUpdateQuery encNat t
      (fun a => c * (Nat.log2 a.q + Nat.log2 a.m + 1))
      (fun a => max (baseQBits a.q a.m) 1) := by
  let S (a : BaseQUpdateQuery) : ℕ := Nat.log2 a.q + Nat.log2 a.m + 1
  have hquery : ComputableInSpace msbFlipRAM.query encMsbFlipState encNat
      fun s => (encMsbFlipState s).length := bNatConst 0
  have hcatIdx : ComputableInSpace msbFlipRAM.catIdx encMsbFlipState encNat
      fun s => (encMsbFlipState s).length := by
    have hid := inSpace_id encMsbFlipState
    have hB := fst' (snd' (fst' hid))
    have h21 := fst' (snd' hid)
    have hst := fst' h21; have hdone := snd' (snd' (snd' (snd' h21)))
    have hop := snd' (snd' hid)
    have his05 := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 || p.2)
      (budget_prod (budget_natEq hst (bNatConst 0)) (budget_natEq hst (bNatConst 5)))
    have hfull := budget_ite hdone (bNatConst 0)
      (budget_ite his05 (budget_natPred hB) (budget_baseQOpCatIdx hop))
    exact hfull.of_enc_eq fun _ => rfl
  have hcatWrite : ComputableInSpace msbFlipRAM.catWrite
      (CatalyticQueryMachine.encCatStateRead encMsbFlipState) encBool
      fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length := by
    have hs := fst encMsbFlipState (encPair (encOption encBool) encBool)
    have hcb := snd' (snd encMsbFlipState (encPair (encOption encBool) encBool))
    have h21 := fst' (snd' hs)
    have hst := fst' h21
    have hmsb := fst' (snd' (snd' (snd' h21)))
    have hdone := snd' (snd' (snd' (snd' h21)))
    have hop := snd' (snd' hs)
    have hfull := budget_ite hdone hcb
      (budget_ite (budget_natEq hst (bNatConst 0)) (bBoolConst false)
        (budget_ite (budget_natEq hst (bNatConst 5)) hmsb (budget_baseQOpCatWrite hop hcb)))
    refine hfull.of_enc_eq fun p => ?_
    rcases p with ⟨⟨⟨q, B, dst, c, isSub⟩, ⟨stage, r0, r1, msb, done⟩, opSt⟩, inp, cb⟩
    dsimp only [msbFlipRAM]
    cases done
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : stage = 0
      · simp [h0]
      · by_cases h5 : stage = 5 <;> simp [h0, h5]
    · simp
  have hnext : ComputableInSpace msbFlipRAM.next
      (CatalyticQueryMachine.encCatStateRead encMsbFlipState) encMsbFlipState
      fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length := by
    have hs := fst encMsbFlipState (encPair (encOption encBool) encBool)
    have hcb := snd' (snd encMsbFlipState (encPair (encOption encBool) encBool))
    have h1 := fst' hs; have h2 := snd' hs
    have h21 := fst' h2; have hop := snd' h2
    have hq := fst' h1; have hB := fst' (snd' h1)
    have hdst := fst' (snd' (snd' h1)); have hc := fst' (snd' (snd' (snd' h1)))
    have hsub := snd' (snd' (snd' (snd' h1)))
    have hst := fst' h21; have hr0 := fst' (snd' h21); have hr1 := fst' (snd' (snd' h21))
    have hmsb := fst' (snd' (snd' (snd' h21))); have hdone := snd' (snd' (snd' (snd' h21)))
    have hop' := budget_baseQOpStep hop hcb
    have hopDone := snd' (snd' (snd' (snd' (fst' (snd' hop')))))
    have hopOut := fst' (snd' (snd' (fst' (snd' hop'))))
    have hnsub := budget_finite (encC := encBool) (fun b : Bool => !b) hsub
    have hmk (hs' hr0' hr1' : MsbFlipState × Option Bool × Bool → ℕ)
        (hm' hd' : MsbFlipState × Option Bool × Bool → Bool)
        (hopf : MsbFlipState × Option Bool × Bool → BaseQOpState)
        (cs' : ComputableInSpace hs' (CatalyticQueryMachine.encCatStateRead encMsbFlipState) encNat
          fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length)
        (cr0' : ComputableInSpace hr0'
          (CatalyticQueryMachine.encCatStateRead encMsbFlipState) encNat
          fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length)
        (cr1' : ComputableInSpace hr1'
          (CatalyticQueryMachine.encCatStateRead encMsbFlipState) encNat
          fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length)
        (cm' : ComputableInSpace hm' (CatalyticQueryMachine.encCatStateRead encMsbFlipState) encBool
          fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length)
        (cd' : ComputableInSpace hd' (CatalyticQueryMachine.encCatStateRead encMsbFlipState) encBool
          fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length)
        (copf : ComputableInSpace hopf (CatalyticQueryMachine.encCatStateRead encMsbFlipState)
          encBaseQOpState
          fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length) :=
      budget_prod h1 (budget_prod (budget_prod cs' (budget_prod cr0' (budget_prod cr1'
        (budget_prod cm' cd')))) copf)
    have hbr0 := hmk _ _ _ _ _ _ (bNatConst 1) (bNatConst 0) (bNatConst 0) hcb (bBoolConst false)
      (budget_baseQOpInit hq hB (bNatConst 0) hdst (bNatConst 0) (bNatConst 0) (bBoolConst false))
    have hbr1D := hmk _ _ _ _ _ _ (bNatConst 2) hopOut (bNatConst 0) hmsb (bBoolConst false)
      (budget_baseQOpInit hq hB (bNatConst 1) hdst (bNatConst 0) hc hsub)
    have hbr1C := hmk _ _ _ _ _ _ (bNatConst 1) hr0 hr1 hmsb (bBoolConst false) hop'
    have hbr2D := hmk _ _ _ _ _ _ (bNatConst 3) hr0 (bNatConst 0) hmsb (bBoolConst false)
      (budget_baseQOpInit hq hB (bNatConst 0) hdst (bNatConst 0) (bNatConst 0) (bBoolConst false))
    have hbr2C := hmk _ _ _ _ _ _ (bNatConst 2) hr0 hr1 hmsb (bBoolConst false) hop'
    have hbr3D := hmk _ _ _ _ _ _ (bNatConst 4) hr0 hopOut hmsb (bBoolConst false)
      (budget_baseQOpInit hq hB (bNatConst 1) hdst (bNatConst 0) hc hnsub)
    have hbr3C := hmk _ _ _ _ _ _ (bNatConst 3) hr0 hr1 hmsb (bBoolConst false) hop'
    have hbr4D := hmk _ _ _ _ _ _ (bNatConst 5) hr0 hr1 hmsb (bBoolConst false) hop'
    have hbr4C := hmk _ _ _ _ _ _ (bNatConst 4) hr0 hr1 hmsb (bBoolConst false) hop'
    have hbr5 := hmk _ _ _ _ _ _ (bNatConst 5) hr0 hr1 hmsb (bBoolConst true) hop
    have hfull := budget_ite hdone hs
      (budget_ite (budget_natEq hst (bNatConst 0)) hbr0
        (budget_ite (budget_natEq hst (bNatConst 1)) (budget_ite hopDone hbr1D hbr1C)
          (budget_ite (budget_natEq hst (bNatConst 2)) (budget_ite hopDone hbr2D hbr2C)
            (budget_ite (budget_natEq hst (bNatConst 3)) (budget_ite hopDone hbr3D hbr3C)
              (budget_ite (budget_natEq hst (bNatConst 4))
                (budget_ite hopDone hbr4D hbr4C) hbr5)))))
    refine hfull.of_enc_eq fun p => ?_
    rcases p with ⟨⟨⟨q, B, dst, c, isSub⟩, ⟨stage, r0, r1, msb, done⟩, opSt⟩, inp, cb⟩
    dsimp only [msbFlipRAM]
    rw [baseQOpDone_eq, baseQOpOut_eq]
    cases done
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : stage = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases h1' : stage = 1
        · simp only [h1', ↓reduceIte]
          by_cases hd' : (baseQOpStep opSt cb).2.1.2.2.2.2 = true <;>
            (simp only [hd', ↓reduceIte]; rfl)
        · simp only [h1', ↓reduceIte]
          by_cases h2' : stage = 2
          · simp only [h2', ↓reduceIte]
            by_cases hd' : (baseQOpStep opSt cb).2.1.2.2.2.2 = true <;>
              (simp only [hd', ↓reduceIte]; rfl)
          · simp only [h2', ↓reduceIte]
            by_cases h3' : stage = 3
            · simp only [h3', ↓reduceIte]
              by_cases hd' : (baseQOpStep opSt cb).2.1.2.2.2.2 = true <;>
                (simp only [hd', ↓reduceIte]; rfl)
            · simp only [h3', ↓reduceIte]
              by_cases h4' : stage = 4
              · simp only [h4', ↓reduceIte]
                by_cases hd' : (baseQOpStep opSt cb).2.1.2.2.2.2 = true <;>
                  (simp only [hd', ↓reduceIte]; rfl)
              · simp [h4']
    · simp
  have hemit : ComputableInSpace msbFlipRAM.emit
      (CatalyticQueryMachine.encCatStateRead encMsbFlipState) encBits
      fun p => (CatalyticQueryMachine.encCatStateRead encMsbFlipState p).length :=
    budget_const []
  have hhalted : ComputableInSpace msbFlipRAM.halted encMsbFlipState encBool
      fun s => (encMsbFlipState s).length :=
    snd' (snd' (snd' (snd' (fst' (snd' (inSpace_id encMsbFlipState))))))
  have hfinish : ComputableInSpace msbFlipRAM.finish encMsbFlipState encBits
      fun s => (encMsbFlipState s).length := by
    have hid := inSpace_id encMsbFlipState
    have hq := fst' (fst' hid)
    have h21 := fst' (snd' hid)
    have hr0 := fst' (snd' h21); have hr1 := fst' (snd' (snd' h21))
    have hval := budget_natMod (budget_natSub (budget_natAdd hr1 hq) hr0) hq
    exact (budget_comp_linear (inSpace_id encNat) hval).of_enc_eq fun _ => rfl
  have hinit : ComputableInSpace msbFlipInit encBaseQUpdateQuery encMsbFlipState S := by
    have hraw : ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ × ℕ) × Bool =>
          let B := powClog p.1.1 p.1.2.1
          ((p.1.1, B, p.1.2.2.1, p.1.2.2.2, p.2), (0, 0, 0, false, false),
            baseQOpInit p.1.1 B 0 p.1.2.2.1 0 0 false))
        (encPair encNat4 encBool) encMsbFlipState
        fun p => (encPair encNat4 encBool p).length := by
      have h1 := fst encNat4 encBool; have hsub := snd encNat4 encBool
      have hq := fst' h1; have hm := fst' (snd' h1)
      have hdst := fst' (snd' (snd' h1)); have hc := snd' (snd' (snd' h1))
      have hB := budget_powClog hq hm
      exact budget_prod (budget_prod hq (budget_prod hB (budget_prod hdst (budget_prod hc hsub))))
        (budget_prod (budget_prod (bNatConst 0) (budget_prod (bNatConst 0)
          (budget_prod (bNatConst 0) (budget_prod (bBoolConst false) (bBoolConst false)))))
          (budget_baseQOpInit hq hB (bNatConst 0) hdst (bNatConst 0) (bNatConst 0)
            (bBoolConst false)))
    have hlin : ComputableInSpace msbFlipInit encBaseQUpdateQuery encMsbFlipState
        fun a => (encBaseQUpdateQuery a).length :=
      ComputableInSpace.of_encIn_eq
        (fun a : BaseQUpdateQuery => ((a.q, a.m, a.dst, a.c), a.isSub)) hraw (fun _ => rfl)
    refine inSpace_scale hlin 128 fun a => ?_
    have h1 := length_encNat_le_log2 (le_refl a.q)
    have h2 := length_encNat_le_log2 (le_refl a.m)
    have h3 := length_encNat_le_log2 a.hdst.le
    have h4 := length_encNat_le_log2 a.hc.le
    have hlen : (encBaseQUpdateQuery a).length ≤ 128 * S a := by
      change (encPair encNat4 encBool ((a.q, a.m, a.dst, a.c), a.isSub)).length ≤
        128 * (Nat.log2 a.q + Nat.log2 a.m + 1)
      enc_len at h1 h2 h3 h4 ⊢
    omega
  have hexec : ∀ (a : BaseQUpdateQuery) (cat : ℤ → Bool),
      let B := baseQBits a.q a.m
      ∃ T,
        msbFlipRAM.halted (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat T).1 =
          true ∧
        (∀ t < T,
          msbFlipRAM.halted (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1 =
            false ∧
          msbFlipRAM.catIdx (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1 <
            B) ∧
        (∀ t ≤ T,
          (encMsbFlipState
            (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1).length ≤
            2000000 * S a) ∧
        (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat T).2 = cat ∧
        msbFlipRAM.outputFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat T =
          encNat (if a.isSub then (a.q - a.c) % a.q else a.c) := by
    intro a cat
    rcases a with ⟨q, m, dst, c, isSub, hq, hm, hdst, hc⟩
    dsimp only
    set a : BaseQUpdateQuery := ⟨q, m, dst, c, isSub, hq, hm, hdst, hc⟩
    set w := encBaseQUpdateQuery a
    set B := baseQBits q m
    set cap := baseQFieldCap q m
    have hBpos : 1 ≤ B := baseQBits_pos hq hm
    have hB_eq : powClog q m = B := powClog_eq (Or.inl (by omega))
    have harith : q ≤ cap ∧ m ≤ cap ∧ B + 4 ≤ cap ∧
        B + (B + 1) * (2 * B + 2) + 4 ≤ cap ∧
        (B + (B + 1) * (2 * B + 2) + 4) ^ 2 * (B + (B + 1) * (2 * B + 2) + 1) + 2 ≤ cap ∧
        oddPrimeBound ((B + (B + 1) * (2 * B + 2) + 4) * (B + (B + 1) * (2 * B + 2) + 1)) ≤ cap ∧
        128 * (2 * (B + (B + 1) * (2 * B + 2)) + 4) ^ 3 ≤ cap :=
      baseQFieldCap_arith hq hm
    have hlen_of_bnd : ∀ (stage' r0' r1' : ℕ) (msb' done' : Bool) (op' : BaseQOpState),
        stage' ≤ 5 → r0' ≤ q → r1' ≤ q → BaseQOpBounded cap op' →
        (encMsbFlipState ((q, B, dst, c, isSub), (stage', r0', r1', msb', done'), op')).length ≤
          2000000 * S a := by
      intro stage' r0' r1' msb' done' op' hs' hr0' hr1' cop
      have l1 := length_encNat_mono harith.1
      have l2 := length_encNat_mono (show B ≤ cap by omega)
      have l3 := length_encNat_mono (show dst ≤ cap by omega)
      have l4 := length_encNat_mono (show c ≤ cap by omega)
      have l5 := length_encNat_mono (show stage' ≤ cap by omega)
      have l6 := length_encNat_mono (show r0' ≤ cap by omega)
      have l7 := length_encNat_mono (show r1' ≤ cap by omega)
      have lop := length_encBaseQOpState_of_bounded cop
      have lcap : (encNat cap).length ≤ 150 * (Nat.log2 q + Nat.log2 m + 1) + 250 :=
        length_encNat_le_of_le_baseQFieldCap (q := q) (m := m) le_rfl
      have hlen1 : (encMsbFlipState
          ((q, B, dst, c, isSub), (stage', r0', r1', msb', done'), op')).length ≤
          4096 * (encNat cap).length + 10000 := by
        enc_len [encMsbFlipState] at l1 l2 l3 l4 l5 l6 l7 lop ⊢
      dsimp only [S, a] at lcap hlen1 ⊢
      omega
    -- Stage 0 (1 step): clear bit `B - 1`, saving `msb := cat (B - 1)`.
    set msb := cat ((B - 1 : ℕ) : ℤ)
    set cat1 := Function.update cat ((B - 1 : ℕ) : ℤ) false
    have hx1 : catReadNat cat1 B < q ^ m := msbFlip_lt_pow hq hm cat
    set x1 := catReadNat cat1 B
    set r0 := (x1 / q ^ dst) % q
    have hr0_lt : r0 < q := Nat.mod_lt _ (by omega)
    have hst0_eq : msbFlipInit a =
        ((q, B, dst, c, isSub), (0, 0, 0, false, false), baseQOpInit q B 0 dst 0 0 false) := by
      simp [msbFlipInit, a, hB_eq]
    have hstep0 : msbFlipRAM.runFrom w (msbFlipInit a) cat 1 =
        (((q, B, dst, c, isSub), (1, 0, 0, msb, false),
          baseQOpInit q B 0 dst 0 0 false), cat1) := by
      rw [hst0_eq, CatalyticRAM.runFrom_succ, CatalyticRAM.runFrom_zero,
        CatalyticRAM.step_of_not_halted _ _ rfl]
      simp [msbFlipRAM, msb, cat1]
    -- Stage 1: read `r0 = R[dst]`.
    obtain ⟨T1, h1Done, h1Pre, h1Bnd, h1Cat, h1Out⟩ :=
      baseQOp_correct false hq hm (by omega : (0 : ℕ) ≤ 2) hdst (by omega : 0 < m)
        (by omega : 0 < q) cat1 hx1
    have h1Done' : baseQOpDone (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat1 T1).1 = true :=
      h1Done
    have h1Out' : baseQOpOut (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat1 T1).1 = r0 :=
      h1Out rfl
    have h1Cat' : (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat1 T1).2 = cat1 := by
      simpa [catWriteNat_catReadNat] using h1Cat
    have hT1_pos : 0 < T1 := by
      by_contra h0; have : T1 = 0 := by omega
      rw [this, baseQOpRun_zero, baseQOpDone_init] at h1Done'
      exact Bool.false_ne_true h1Done'
    have hsim1 := msbFlip_sim_op w q B dst c 1 0 0 isSub msb
      (baseQOpInit q B 0 dst 0 0 false) cat1 (Or.inl rfl) (fun t ht => (h1Pre t ht).1)
    have hstep1 : msbFlipRAM.runFrom w
        ((q, B, dst, c, isSub), (1, 0, 0, msb, false), baseQOpInit q B 0 dst 0 0 false) cat1 T1 =
        (((q, B, dst, c, isSub), (2, r0, 0, msb, false),
          baseQOpInit q B 1 dst 0 c isSub), cat1) := by
      rw [show T1 = (T1 - 1) + 1 by omega, CatalyticRAM.runFrom_succ, hsim1 (T1 - 1) (by omega)]
      have hpre1L : baseQOpDone (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat1 (T1 - 1)).1 =
          false := (h1Pre (T1 - 1) (by omega)).1
      obtain ⟨hstL, hcatL⟩ := baseQOpRun_last_parts hT1_pos hpre1L
      rw [CatalyticRAM.step_of_not_halted _ _ rfl]
      simp only [msbFlipRAM, Bool.false_eq_true, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 5 by decide, decide_false, Bool.or_self,
        hstL, hcatL, h1Done', h1Out', h1Cat']
    -- Stage 2: update `R[dst] ← R[dst] ± c (mod q)`.
    set x2 := baseQUpdateVal q x1 dst c isSub
    have hx2_spec := baseQUpdateVal_spec (by omega : 0 < q) hdst hx1 hc isSub
    have hx2_lt : x2 < q ^ m := hx2_spec.1
    set cat2 := catWriteNat cat1 B x2
    have hread2 : catReadNat cat2 B = x2 :=
      catReadNat_catWriteNat (lt_of_lt_of_le hx2_lt (Nat.le_pow_clog one_lt_two (q ^ m)))
    set r1 := (x2 / q ^ dst) % q
    have hr1_eq : r1 = if isSub then (r0 + q - c) % q else (r0 + c) % q := by
      have hdec := hx2_spec.2 ⟨dst, hdst⟩
      simpa [r1, r0, x2, baseQDecode_val] using congrArg Fin.val hdec
    have hr1_lt : r1 < q := Nat.mod_lt _ (by omega)
    obtain ⟨T2, h2Done, h2Pre, h2Bnd, h2Cat, _⟩ :=
      baseQOp_correct isSub hq hm (by omega : (1 : ℕ) ≤ 2) hdst (by omega : 0 < m) hc cat1 hx1
    have h2Done' : baseQOpDone (baseQOpRun (baseQOpInit q B 1 dst 0 c isSub) cat1 T2).1 = true :=
      h2Done
    have h2Cat' : (baseQOpRun (baseQOpInit q B 1 dst 0 c isSub) cat1 T2).2 = cat2 := by
      simpa [x2, cat2] using h2Cat
    have hT2_pos : 0 < T2 := by
      by_contra h0; have : T2 = 0 := by omega
      rw [this, baseQOpRun_zero, baseQOpDone_init] at h2Done'
      exact Bool.false_ne_true h2Done'
    have hsim2 := msbFlip_sim_op w q B dst c 2 r0 0 isSub msb
      (baseQOpInit q B 1 dst 0 c isSub) cat1 (Or.inr (Or.inl rfl)) (fun t ht => (h2Pre t ht).1)
    have hstep2 : msbFlipRAM.runFrom w
        ((q, B, dst, c, isSub), (2, r0, 0, msb, false), baseQOpInit q B 1 dst 0 c isSub) cat1 T2 =
        (((q, B, dst, c, isSub), (3, r0, 0, msb, false),
          baseQOpInit q B 0 dst 0 0 false), cat2) := by
      rw [show T2 = (T2 - 1) + 1 by omega, CatalyticRAM.runFrom_succ, hsim2 (T2 - 1) (by omega)]
      have hpre2L : baseQOpDone (baseQOpRun (baseQOpInit q B 1 dst 0 c isSub) cat1 (T2 - 1)).1 =
          false := (h2Pre (T2 - 1) (by omega)).1
      obtain ⟨hstL, hcatL⟩ := baseQOpRun_last_parts hT2_pos hpre2L
      rw [CatalyticRAM.step_of_not_halted _ _ rfl]
      simp only [msbFlipRAM, Bool.false_eq_true, ↓reduceIte,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 1 by decide,
        decide_false, Bool.or_self, hstL, hcatL, h2Done', h2Cat']
    -- Stage 3: read `r1 = R'[dst]`.
    obtain ⟨T3, h3Done, h3Pre, h3Bnd, h3Cat, h3Out⟩ :=
      baseQOp_correct false hq hm (by omega : (0 : ℕ) ≤ 2) hdst (by omega : 0 < m)
        (by omega : 0 < q) cat2 (by rw [hread2]; exact hx2_lt)
    have h3Done' : baseQOpDone (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat2 T3).1 = true :=
      h3Done
    have h3Out' : baseQOpOut (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat2 T3).1 = r1 := by
      have h0 : baseQOpOut (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat2 T3).1 =
          (catReadNat cat2 B / q ^ dst) % q := h3Out rfl
      rw [h0, hread2]
    have h3Cat' : (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat2 T3).2 = cat2 := by
      simpa [catWriteNat_catReadNat] using h3Cat
    have hT3_pos : 0 < T3 := by
      by_contra h0; have : T3 = 0 := by omega
      rw [this, baseQOpRun_zero, baseQOpDone_init] at h3Done'
      exact Bool.false_ne_true h3Done'
    have hsim3 := msbFlip_sim_op w q B dst c 3 r0 0 isSub msb
      (baseQOpInit q B 0 dst 0 0 false) cat2 (Or.inr (Or.inr (Or.inl rfl)))
      (fun t ht => (h3Pre t ht).1)
    have hstep3 : msbFlipRAM.runFrom w
        ((q, B, dst, c, isSub), (3, r0, 0, msb, false), baseQOpInit q B 0 dst 0 0 false) cat2 T3 =
        (((q, B, dst, c, isSub), (4, r0, r1, msb, false),
          baseQOpInit q B 1 dst 0 c (!isSub)), cat2) := by
      rw [show T3 = (T3 - 1) + 1 by omega, CatalyticRAM.runFrom_succ, hsim3 (T3 - 1) (by omega)]
      have hpre3L : baseQOpDone (baseQOpRun (baseQOpInit q B 0 dst 0 0 false) cat2 (T3 - 1)).1 =
          false := (h3Pre (T3 - 1) (by omega)).1
      obtain ⟨hstL, hcatL⟩ := baseQOpRun_last_parts hT3_pos hpre3L
      rw [CatalyticRAM.step_of_not_halted _ _ rfl]
      simp only [msbFlipRAM, Bool.false_eq_true, ↓reduceIte,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, decide_false, Bool.or_self, hstL, hcatL, h3Done', h3Out',
        h3Cat']
    -- Stage 4: undo `R[dst] ← R[dst] ∓ c (mod q)`, restoring `cat1` identically.
    have hundo_val : baseQUpdateVal q x2 dst c (!isSub) = x1 := by
      have hspec2 := baseQUpdateVal_spec (by omega : 0 < q) hdst hx2_lt hc (!isSub)
      rw [← baseQEncode_baseQDecode (by omega : 0 < q) hspec2.1,
        ← baseQEncode_baseQDecode (by omega : 0 < q) hx1]
      congr 1; funext j
      apply Fin.ext
      rw [congrArg Fin.val (hspec2.2 j)]
      have hj1 := congrArg Fin.val (hx2_spec.2 j)
      by_cases hj : j.val = dst
      · simp only [hj, ↓reduceIte] at hj1 ⊢
        rw [hj1]
        set d0 := (baseQDecode q m (by omega : 0 < q) x1 j).val
        have hd0 : d0 < q := (baseQDecode q m (by omega : 0 < q) x1 j).isLt
        cases isSub
        · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          by_cases hlt : d0 + c < q
          · rw [Nat.mod_eq_of_lt hlt, show d0 + c + q - c = d0 + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hd0]
          · have hmod : (d0 + c) % q = d0 + c - q := by
              conv_lhs => rw [show d0 + c = (d0 + c - q) + q by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show d0 + c - q + q - c = d0 by omega, Nat.mod_eq_of_lt hd0]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hle : c ≤ d0
          · have hmod : (d0 + q - c) % q = d0 - c := by
              rw [show d0 + q - c = (d0 - c) + q by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show d0 - c + c = d0 by omega, Nat.mod_eq_of_lt hd0]
          · have hmod : (d0 + q - c) % q = d0 + (q - c) := by
              rw [show d0 + q - c = d0 + (q - c) by omega, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show d0 + (q - c) + c = d0 + q by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hd0]
      · simp only [hj, ↓reduceIte] at hj1 ⊢; exact hj1
    obtain ⟨T4, h4Done, h4Pre, h4Bnd, h4Cat, _⟩ :=
      baseQOp_correct (!isSub) hq hm (by omega : (1 : ℕ) ≤ 2) hdst (by omega : 0 < m) hc
        cat2 (by rw [hread2]; exact hx2_lt)
    have h4Done' :
        baseQOpDone (baseQOpRun (baseQOpInit q B 1 dst 0 c (!isSub)) cat2 T4).1 = true := h4Done
    have h4Cat' : (baseQOpRun (baseQOpInit q B 1 dst 0 c (!isSub)) cat2 T4).2 = cat1 := by
      have h0 : (baseQOpRun (baseQOpInit q B 1 dst 0 c (!isSub)) cat2 T4).2 =
          catWriteNat cat2 B (baseQUpdateVal q (catReadNat cat2 B) dst c (!isSub)) := by
        simpa [B] using h4Cat
      rw [h0, hread2, hundo_val]
      dsimp only [cat2]
      rw [catWriteNat_catWriteNat]
      exact catWriteNat_catReadNat cat1 B
    have hT4_pos : 0 < T4 := by
      by_contra h0; have : T4 = 0 := by omega
      rw [this, baseQOpRun_zero, baseQOpDone_init] at h4Done'
      exact Bool.false_ne_true h4Done'
    have hsim4 := msbFlip_sim_op w q B dst c 4 r0 r1 isSub msb
      (baseQOpInit q B 1 dst 0 c (!isSub)) cat2 (Or.inr (Or.inr (Or.inr rfl)))
      (fun t ht => (h4Pre t ht).1)
    set op4End := (baseQOpRun (baseQOpInit q B 1 dst 0 c (!isSub)) cat2 T4).1
    have hstep4 : msbFlipRAM.runFrom w
        ((q, B, dst, c, isSub), (4, r0, r1, msb, false),
          baseQOpInit q B 1 dst 0 c (!isSub)) cat2 T4 =
        (((q, B, dst, c, isSub), (5, r0, r1, msb, false), op4End), cat1) := by
      rw [show T4 = (T4 - 1) + 1 by omega, CatalyticRAM.runFrom_succ, hsim4 (T4 - 1) (by omega)]
      have hpre4L : baseQOpDone
          (baseQOpRun (baseQOpInit q B 1 dst 0 c (!isSub)) cat2 (T4 - 1)).1 = false :=
        (h4Pre (T4 - 1) (by omega)).1
      obtain ⟨hstL, hcatL⟩ := baseQOpRun_last_parts hT4_pos hpre4L
      dsimp only [op4End] at h4Done' ⊢
      rw [CatalyticRAM.step_of_not_halted _ _ rfl]
      simp only [msbFlipRAM, Bool.false_eq_true, ↓reduceIte,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, decide_false, Bool.or_self,
        hstL, hcatL, h4Done', h4Cat']
    -- Stage 5 (1 step): restore bit `B - 1` to `msb`.
    have hcat_restore : Function.update cat1 ((B - 1 : ℕ) : ℤ) msb = cat := by
      funext idx
      by_cases h : idx = ((B - 1 : ℕ) : ℤ)
      · subst h; simp [msb]
      · simp [cat1, h]
    have hstep5 : msbFlipRAM.runFrom w
        ((q, B, dst, c, isSub), (5, r0, r1, msb, false), op4End) cat1 1 =
        (((q, B, dst, c, isSub), (5, r0, r1, msb, true), op4End), cat) := by
      rw [CatalyticRAM.runFrom_succ, CatalyticRAM.runFrom_zero,
        CatalyticRAM.step_of_not_halted _ _ rfl]
      simp [msbFlipRAM, hcat_restore]
    have hrun_add : ∀ st0 cat0 a1 a2,
        msbFlipRAM.runFrom w st0 cat0 (a1 + a2) =
          msbFlipRAM.runFrom w (msbFlipRAM.runFrom w st0 cat0 a1).1
            (msbFlipRAM.runFrom w st0 cat0 a1).2 a2 :=
      fun st0 cat0 a1 a2 => CatalyticRAM.runFrom_add msbFlipRAM w st0 cat0 a1 a2
    set t1 := 1 + T1; set t2 := t1 + T2; set t3 := t2 + T3; set t4 := t3 + T4; set Ttot := t4 + 1
    have hreach1 : msbFlipRAM.runFrom w (msbFlipInit a) cat t1 =
        (((q, B, dst, c, isSub), (2, r0, 0, msb, false),
          baseQOpInit q B 1 dst 0 c isSub), cat1) := by rw [hrun_add, hstep0]; exact hstep1
    have hreach2 : msbFlipRAM.runFrom w (msbFlipInit a) cat t2 =
        (((q, B, dst, c, isSub), (3, r0, 0, msb, false),
          baseQOpInit q B 0 dst 0 0 false), cat2) := by rw [hrun_add, hreach1]; exact hstep2
    have hreach3 : msbFlipRAM.runFrom w (msbFlipInit a) cat t3 =
        (((q, B, dst, c, isSub), (4, r0, r1, msb, false),
          baseQOpInit q B 1 dst 0 c (!isSub)), cat2) := by rw [hrun_add, hreach2]; exact hstep3
    have hreach4 : msbFlipRAM.runFrom w (msbFlipInit a) cat t4 =
        (((q, B, dst, c, isSub), (5, r0, r1, msb, false), op4End), cat1) := by
      rw [hrun_add, hreach3]; exact hstep4
    have hreach5 : msbFlipRAM.runFrom w (msbFlipInit a) cat Ttot =
        (((q, B, dst, c, isSub), (5, r0, r1, msb, true), op4End), cat) := by
      rw [hrun_add, hreach4]; exact hstep5
    have hdiff_eq : (r1 + q - r0) % q = if isSub then (q - c) % q else c := by
      rw [hr1_eq]
      cases isSub
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : r0 + c < q
        · rw [Nat.mod_eq_of_lt hlt, show r0 + c + q - r0 = c + q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hc]
        · have hmod : (r0 + c) % q = r0 + c - q := by
            conv_lhs => rw [show r0 + c = (r0 + c - q) + q by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show r0 + c - q + q - r0 = c by omega, Nat.mod_eq_of_lt hc]
      · simp only [↓reduceIte]
        by_cases hle : c ≤ r0
        · have hmod : (r0 + q - c) % q = r0 - c := by
            rw [show r0 + q - c = (r0 - c) + q by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show r0 - c + q - r0 = q - c by omega]
        · have hmod : (r0 + q - c) % q = r0 + (q - c) := by
            rw [show r0 + q - c = r0 + (q - c) by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show r0 + (q - c) + q - r0 = (q - c) + q by omega, Nat.add_mod_right]
    refine ⟨Ttot, by rw [hreach5]; rfl, fun t ht => ?_, fun t ht => ?_, by rw [hreach5], ?_⟩
    · rcases Nat.eq_zero_or_pos t with rfl | htpos
      · rw [CatalyticRAM.runFrom_zero, hst0_eq]
        exact ⟨rfl, by simp [msbFlipRAM]; omega⟩
      · by_cases hlt1 : t < t1
        · rw [show t = 1 + (t - 1) by omega, hrun_add, hstep0, hsim1 (t - 1) (by omega)]
          exact ⟨rfl, by simpa [msbFlipRAM] using (h1Pre (t - 1) (by omega)).2⟩
        · by_cases hlt2 : t < t2
          · rw [show t = t1 + (t - t1) by omega, hrun_add, hreach1, hsim2 (t - t1) (by omega)]
            exact ⟨rfl, by simpa [msbFlipRAM] using (h2Pre (t - t1) (by omega)).2⟩
          · by_cases hlt3 : t < t3
            · rw [show t = t2 + (t - t2) by omega, hrun_add, hreach2, hsim3 (t - t2) (by omega)]
              exact ⟨rfl, by simpa [msbFlipRAM] using (h3Pre (t - t2) (by omega)).2⟩
            · by_cases hlt4 : t < t4
              · rw [show t = t3 + (t - t3) by omega, hrun_add, hreach3, hsim4 (t - t3) (by omega)]
                exact ⟨rfl, by simpa [msbFlipRAM] using (h4Pre (t - t3) (by omega)).2⟩
              · have ht4 : t = t4 := by omega
                subst ht4; rw [hreach4]
                exact ⟨rfl, by simp [msbFlipRAM]; omega⟩
    · rcases Nat.eq_zero_or_pos t with rfl | htpos
      · rw [CatalyticRAM.runFrom_zero, hst0_eq]
        exact hlen_of_bnd 0 0 0 false false _ (by omega) (by omega) (by omega)
          (h1Bnd 0 (Nat.zero_le _))
      · by_cases hlt1 : t < t1
        · rw [show t = 1 + (t - 1) by omega, hrun_add, hstep0, hsim1 (t - 1) (by omega)]
          exact hlen_of_bnd 1 0 0 msb false _ (by omega) (by omega) (by omega)
            (h1Bnd (t - 1) (by omega))
        · by_cases hlt2 : t < t2
          · rw [show t = t1 + (t - t1) by omega, hrun_add, hreach1, hsim2 (t - t1) (by omega)]
            exact hlen_of_bnd 2 r0 0 msb false _ (by omega) hr0_lt.le (by omega)
              (h2Bnd (t - t1) (by omega))
          · by_cases hlt3 : t < t3
            · rw [show t = t2 + (t - t2) by omega, hrun_add, hreach2, hsim3 (t - t2) (by omega)]
              exact hlen_of_bnd 3 r0 0 msb false _ (by omega) hr0_lt.le (by omega)
                (h3Bnd (t - t2) (by omega))
            · by_cases hlt4 : t < t4
              · rw [show t = t3 + (t - t3) by omega, hrun_add, hreach3, hsim4 (t - t3) (by omega)]
                exact hlen_of_bnd 4 r0 r1 msb false _ (by omega) hr0_lt.le hr1_lt.le
                  (h4Bnd (t - t3) (by omega))
              · by_cases ht4 : t = t4
                · subst ht4; rw [hreach4]
                  exact hlen_of_bnd 5 r0 r1 msb false _ (by omega) hr0_lt.le hr1_lt.le
                    (h4Bnd T4 le_rfl)
                · have ht5 : t = Ttot := by omega
                  subst ht5; rw [hreach5]
                  exact hlen_of_bnd 5 r0 r1 msb true _ (by omega) hr0_lt.le hr1_lt.le
                    (h4Bnd T4 le_rfl)
    · rw [CatalyticRAM.outputFrom_eq_flatten_append]
      have hnil : ((List.range Ttot).map fun i =>
          let cfg := msbFlipRAM.runFrom w (msbFlipInit a) cat i
          if msbFlipRAM.halted cfg.1 then []
          else msbFlipRAM.emit (cfg.1, w[msbFlipRAM.query cfg.1]?,
            cfg.2 (msbFlipRAM.catIdx cfg.1 : ℤ))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
        simp [msbFlipRAM]
      rw [hnil, List.nil_append, hreach5]
      dsimp only [msbFlipRAM]
      rw [hdiff_eq]
  let timeOfBits (a : BaseQUpdateQuery) (bits : Fin (2 ^ baseQBits a.q a.m)) : ℕ :=
    (hexec a (catWriteNat (fun _ => false) (baseQBits a.q a.m) bits.val)).choose
  let timeBound (a : BaseQUpdateQuery) : ℕ :=
    (Finset.univ : Finset (Fin (2 ^ baseQBits a.q a.m))).sup (timeOfBits a)
  let timeCat (a : BaseQUpdateQuery) (cat : ℤ → Bool) : ℕ :=
    timeOfBits a ⟨catReadNat cat (baseQBits a.q a.m), catReadNat_lt cat _⟩
  have hagree : ∀ (a : BaseQUpdateQuery) (cat : ℤ → Bool),
      let B := baseQBits a.q a.m
      let cat' := catWriteNat (fun _ => false) B (catReadNat cat B)
      let T := timeCat a cat
      (∀ t ≤ T,
        (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1 =
          (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat' t).1 ∧
        (∀ i : ℤ, 0 ≤ i → i < B →
          (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).2 i =
            (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat' t).2 i) ∧
        (∀ i : ℤ, ¬ (0 ≤ i ∧ i < B) →
          (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).2 i = cat i)) := by
    intro a cat
    dsimp only
    set B := baseQBits a.q a.m
    set cat' := catWriteNat (fun _ => false) B (catReadNat cat B)
    set T := timeCat a cat
    have hspec := (hexec a cat').choose_spec
    intro t ht
    induction t with
    | zero =>
      refine ⟨rfl, fun i hi0 hiB => ?_, fun _ _ => rfl⟩
      simp only [CatalyticRAM.runFrom_zero, cat', catWriteNat_apply, hi0, hiB, and_self, ↓reduceIte]
      have hlt : i.toNat < B := by omega
      rw [catReadNat_testBit cat hlt]
      congr 1; omega
    | succ t ih =>
      obtain ⟨hst_eq, hin_eq, hout_eq⟩ := ih (by omega)
      have hpre' := hspec.2.1 t (by dsimp only [T, timeCat, timeOfBits] at ht; omega)
      have hnh1 : msbFlipRAM.halted
          (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1 = false := by
        rw [hst_eq]; exact hpre'.1
      have hidx_lt : msbFlipRAM.catIdx
          (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1 < B := by
        rw [hst_eq]; exact hpre'.2
      have hcb_eq : (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).2
          (msbFlipRAM.catIdx
            (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1 : ℤ) =
          (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat' t).2
            (msbFlipRAM.catIdx
              (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat' t).1 : ℤ) := by
        rw [← hst_eq]
        exact hin_eq _ (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hidx_lt)
      rw [CatalyticRAM.runFrom_succ, CatalyticRAM.runFrom_succ,
        CatalyticRAM.step_of_not_halted _ _ hnh1, CatalyticRAM.step_of_not_halted _ _ hpre'.1]
      dsimp only
      refine ⟨by rw [hcb_eq, hst_eq], fun i hi0 hiB => ?_, fun i hnot => ?_⟩
      · by_cases hi : i = (msbFlipRAM.catIdx
            (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1 : ℤ)
        · subst hi
          rw [Function.update_self, hst_eq, Function.update_self, ← hst_eq, hcb_eq, hst_eq]
        · have hi' : i ≠ (msbFlipRAM.catIdx
              (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat' t).1 : ℤ) := by
            rwa [← hst_eq]
          rw [Function.update_of_ne hi, Function.update_of_ne hi']
          exact hin_eq i hi0 hiB
      · have hne : i ≠ (msbFlipRAM.catIdx
            (msbFlipRAM.runFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat t).1 : ℤ) := by
          intro heq; apply hnot; rw [heq]
          exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hidx_lt⟩
        rw [Function.update_of_ne hne]
        exact hout_eq i hnot
  have hlog2_mul : ∀ x y : ℕ, Nat.log2 (x * y) ≤ Nat.log2 x + Nat.log2 y + 1 := by
    intro x y
    rcases Nat.eq_zero_or_pos (x * y) with h0 | hpos
    · rw [h0]; simp
    · have hlt : x * y < 2 ^ (Nat.log2 x + Nat.log2 y + 2) := by
        calc x * y < 2 ^ (Nat.log2 x + 1) * 2 ^ (Nat.log2 y + 1) :=
              Nat.mul_lt_mul'' Nat.lt_log2_self Nat.lt_log2_self
          _ = 2 ^ (Nat.log2 x + Nat.log2 y + 2) := by rw [← pow_add]; congr 1; omega
      have h := (Nat.log2_lt (by omega)).mpr hlt
      omega
  have hc0 : ∀ a : BaseQUpdateQuery,
      Nat.log2 (encBaseQUpdateQuery a).length + 1 ≤ 16 * S a ∧
      Nat.log2 (baseQBits a.q a.m) + 1 ≤ 16 * S a := by
    intro a
    have h1 := length_encNat_le_log2 (le_refl a.q)
    have h2 := length_encNat_le_log2 (le_refl a.m)
    have h3 := length_encNat_le_log2 a.hdst.le
    have h4 := length_encNat_le_log2 a.hc.le
    have hlen : (encBaseQUpdateQuery a).length ≤ 128 * S a := by
      change (encPair encNat4 encBool ((a.q, a.m, a.dst, a.c), a.isSub)).length ≤
        128 * (Nat.log2 a.q + Nat.log2 a.m + 1)
      enc_len at h1 h2 h3 h4 ⊢
    have hlog_enc : Nat.log2 (encBaseQUpdateQuery a).length + 1 ≤ 16 * S a := by
      have hle1 : Nat.log2 (encBaseQUpdateQuery a).length ≤ Nat.log2 (128 * S a) := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hlen
      have hle2 := hlog2_mul 128 (S a)
      have hle3 : Nat.log2 (S a) ≤ S a := Nat.log2_le_self (S a)
      have h128 : Nat.log2 128 = 7 := by decide
      dsimp only [S] at hle1 hle2 hle3 ⊢; omega
    have hlog_B : Nat.log2 (baseQBits a.q a.m) + 1 ≤ 16 * S a := by
      have hBle : baseQBits a.q a.m ≤ a.m * (Nat.log2 a.q + 1) := baseQBits_le a.q a.m
      have hle1 : Nat.log2 (baseQBits a.q a.m) ≤ Nat.log2 (a.m * (Nat.log2 a.q + 1)) := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hBle
      have hle2 := hlog2_mul a.m (Nat.log2 a.q + 1)
      have hle3 : Nat.log2 (Nat.log2 a.q + 1) ≤ Nat.log2 a.q + 1 :=
        Nat.log2_le_self (Nat.log2 a.q + 1)
      dsimp only [S] at hle1 hle2 hle3 ⊢; omega
    exact ⟨hlog_enc, hlog_B⟩
  obtain ⟨t, c, hcomp⟩ := msbFlipRAM.computableInCatalyticSpaceFrom
    (enc := encBaseQUpdateQuery) (encOut := encNat) (encS := encMsbFlipState)
    hquery hcatIdx hnext hcatWrite hemit hhalted hfinish
    timeCat timeBound (fun a => 16 * S a) (fun a => baseQBits a.q a.m)
    (hinit.mono_le fun a => by omega)
    (fun a cat => Finset.le_sup (f := timeOfBits a)
      (Finset.mem_univ (⟨catReadNat cat (baseQBits a.q a.m), catReadNat_lt cat _⟩ : Fin _)))
    (fun a cat => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (baseQBits a.q a.m)
        (catReadNat cat (baseQBits a.q a.m)))).choose_spec
      rw [(hagree a cat (timeCat a cat) le_rfl).1]; exact hspec.1)
    (fun a cat t ht => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (baseQBits a.q a.m)
        (catReadNat cat (baseQBits a.q a.m)))).choose_spec
      rw [(hagree a cat t ht.le).1]; exact (hspec.2.1 t ht).1)
    (fun a cat => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (baseQBits a.q a.m)
        (catReadNat cat (baseQBits a.q a.m)))).choose_spec
      obtain ⟨_, hin, hout⟩ := hagree a cat (timeCat a cat) le_rfl
      funext i
      by_cases h : 0 ≤ i ∧ i < (baseQBits a.q a.m : ℤ)
      · rw [hin i h.1 h.2, hspec.2.2.2.1]
        simp only [catWriteNat_apply, h.1, h.2, and_self, ↓reduceIte]
        have hlt : i.toNat < baseQBits a.q a.m := by omega
        rw [catReadNat_testBit cat hlt]; congr 1; omega
      · exact hout i h)
    (fun a cat => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (baseQBits a.q a.m)
        (catReadNat cat (baseQBits a.q a.m)))).choose_spec
      have hsame_out : msbFlipRAM.outputFrom (encBaseQUpdateQuery a) (msbFlipInit a) cat
          (timeCat a cat) =
          msbFlipRAM.outputFrom (encBaseQUpdateQuery a) (msbFlipInit a)
            (catWriteNat (fun _ => false) (baseQBits a.q a.m)
              (catReadNat cat (baseQBits a.q a.m))) (timeCat a cat) := by
        rw [CatalyticRAM.outputFrom_eq_flatten_append, CatalyticRAM.outputFrom_eq_flatten_append]
        congr 1
        · congr 1
          refine List.map_congr_left fun i hi => ?_
          simp [msbFlipRAM]
        · rw [(hagree a cat (timeCat a cat) le_rfl).1]
      rw [hsame_out, hspec.2.2.2.2])
    (fun a => (hc0 a).1)
    (fun a => (hc0 a).2)
    (fun a cat t ht => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (baseQBits a.q a.m)
        (catReadNat cat (baseQBits a.q a.m)))).choose_spec
      rw [(hagree a cat t ht.le).1]; exact (hspec.2.1 t ht).2)
    ⟨2000000, fun a cat t ht => by
      have hspec := (hexec a (catWriteNat (fun _ => false) (baseQBits a.q a.m)
        (catReadNat cat (baseQBits a.q a.m)))).choose_spec
      rw [(hagree a cat t ht).1]
      have hle := hspec.2.2.1 t ht
      omega⟩
  refine ⟨t, c * 16, ?_⟩
  simpa [mul_assoc, S] using hcomp

end Papers.arxiv_2602_21088
